From Coq Require Import ZArith.ZArith Sets.Ensembles Lists.List.
From compcert.lib Require Export Maps.
From CertiCoq.LambdaANF Require Import Ensembles_util map_util set_util List_util tactics.
From CertiCoq.Libraries Require Import maps_util.
Import ListNotations.
Require Import Lia.
From Hammer Require Import Hammer Tactics Reflect.

From Common Require Import Util.
From SemAnnotate Require Import LabeledANF CFABase CFAProp.

(* AAM with Store Widening *)

(* --------------------------------------------------------------- *)
(* The knobs of the abstract machine                                 *)
(* --------------------------------------------------------------- *)

(* The abstract call site of a colored call site, as seen from the unit
   wearing color `c`: one of our call sites is itself, a foreign call site is
   `l_top_elim`. *)
Definition aclabel_of (c : color) (cl : clabel) : label :=
  let (c', l) := cl in if Nat.eq_dec c' c then l else l_top_elim.

(* `approx_clabel c l cl`: the abstract call site `l` approximates the colored
   call site `cl`, as seen from the unit wearing color `c`:
   - one of our call sites is approximated by itself;
   - a foreign call site is approximated by `l_top_elim`. *)
Definition approx_clabel (c : color) (l : label) (cl : clabel) : Prop :=
  match cl with
  | (c', l') => (c' = c -> l = l') /\ (c' <> c -> l = l_top_elim)
  end.

Lemma aclabel_of_approx c cl :
  approx_clabel c (aclabel_of c cl) cl.
Proof.
  destruct cl as [c' l]; unfold aclabel_of, approx_clabel; cbn.
  destruct (Nat.eq_dec c' c); split; intros; congruence.
Qed.

(* Following "Abstracting Abstract Machines", an analysis is fixed by:
     - [atime] : abstract time (the context a piece of code runs in);
     - [addr]  : abstract value addresses, and [alloc] choosing one for a
                 variable bound in a given context;
     - [atick] : the context a callee is entered in;
     - [kaddr] : abstract continuation addresses, and [kalloc] choosing one
                 for the entry of a callee;
     - [time], [tick] : concrete time and how a call advances it;
     - [atime_of] : the abstraction of concrete time, which must commute with
                 ticking ([atime_of_tick]).

   The concrete semantics binds variables in environments, not in a store, so
   concrete time is never used to allocate: it is ghost state, carried only to
   name the abstract context each body runs in.  An instance is free to pick
   any concrete time that its abstraction can be computed from (e.g. the full,
   untruncated call string for kCFA).

   Because the checking semantics is big-step, the continuation of a call is
   never reified: at a call site it is simply the result set [R] (or the
   variable the result is bound to).  What is left of the continuation store
   is the *return* side of it: [ai_ret (kalloc ...)] is the set of values
   that may be returned to *any* continuation stored at that address.  The
   call site pulls from it ([ai_ret _ ⊆ R]) instead of the callee pushing
   into a stored continuation; this is the same flow, read backwards.

   Soundness does not depend on the choice of any of these functions: merging
   addresses can only make the store bigger.  They only govern precision (and
   finiteness, hence computability, of the analysis). *)
Module Type AAM_PARAMS.

  Parameter atime : Type.
  Parameter addr : Type.
  Parameter kaddr : Type.

  (* Address of a variable bound in a context. *)
  Parameter alloc : var -> atime -> addr.

  (* Abstract binding environment: the address each variable in scope is
     bound at.  It generalizes kCFA's [M.t acalls], where the address of [x]
     bound in [δ] is [(x, δ)]. *)
  Definition abenv := M.t addr.

  (* [atick l δ]: context entered by a call at site [l], made in context [δ].
     The unknown context calls us from the call site [l_top_elim]. *)
  Parameter atick : label -> atime -> atime.

  (* [kalloc l β δ']: continuation address for entering the body of the
     closure introduced at [l], closing over [β], in context [δ']. *)
  Parameter kalloc : label -> abenv -> atime -> kaddr.

  (* Concrete time. *)
  Parameter time : Type.

  (* [tick cl δ]: concrete time after a call at the colored site [cl], made at
     time [δ]. *)
  Parameter tick : clabel -> time -> time.

  (* [atime_of c δ]: the abstract context of concrete time [δ], as seen from
     the unit wearing color [c]. *)
  Parameter atime_of : color -> time -> atime.

  (* Initial abstract and concrete time. *)
  Parameter atime0 : atime.
  Parameter time0 : time.

  (* Abstraction commutes with ticking.  As seen from [c], a call at one of
     its own sites [(c, l)] ticks at [l], and a foreign call ticks at
     [l_top_elim]. *)
  Axiom atime_of_tick :
    forall c cl δ,
      atime_of c (tick cl δ) = atick (aclabel_of c cl) (atime_of c δ).

  (* [approx_time c δ_hat δ]: the abstract time [δ_hat] approximates the
     concrete time [δ], as seen from the unit wearing color [c]. *)
  Parameter approx_time : color -> atime -> time -> Prop.

  (* A call made at a site approximated by [l] ticks an approximation. *)
  Axiom approx_time_tick :
    forall c δ_hat δ l cl,
      approx_clabel c l cl ->
      approx_time c δ_hat δ ->
      approx_time c (atick l δ_hat) (tick cl δ).

  (* [atime_of] computes an approximation. *)
  Axiom approx_time_atime_of :
    forall c δ,
      approx_time c (atime_of c δ) δ.

  (* The initial times approximate each other. *)
  Axiom approx_time0 :
    forall c, approx_time c atime0 time0.

End AAM_PARAMS.

Module AAM (Import P : AAM_PARAMS).

(* --------------------------------------------------------------- *)
(* Binding environments                                              *)
(* --------------------------------------------------------------- *)

Definition abenv_get (β : abenv) (x : var) : option addr := M.get x β.

(* Bind [x] in context [δ]. *)
Definition abenv_set (x : var) (δ : atime) (β : abenv) : abenv :=
  M.set x (alloc x δ) β.

(* Bind every variable of [xs] in context [δ]. *)
Definition abenv_set_list (xs : list var) (δ : atime) (β : abenv) : abenv :=
  fold_right (fun x β => abenv_set x δ β) β xs.

Lemma abenv_get_set_eq x δ β :
  abenv_get (abenv_set x δ β) x = Some (alloc x δ).
Proof. unfold abenv_get, abenv_set; rewrite M.gss; reflexivity. Qed.

Lemma abenv_get_set_neq x y δ β :
  x <> y ->
  abenv_get (abenv_set x δ β) y = abenv_get β y.
Proof. intros Hxy; unfold abenv_get, abenv_set; rewrite M.gso by congruence; reflexivity. Qed.

(* --------------------------------------------------------------- *)
(* Abstract time of concrete time                                    *)
(* --------------------------------------------------------------- *)

(* Internal call: made at one of our own call sites.  Mirrors
   [acalls_of_internal] in kCFA.v. *)
Lemma atime_of_internal c l δ :
  atime_of c (tick (c, l) δ) = atick l (atime_of c δ).
Proof.
  rewrite atime_of_tick.
  change (aclabel_of c (c, l)) with (if Nat.eq_dec c c then l else l_top_elim).
  destruct (Nat.eq_dec c c) as [_ | Hneq]; [reflexivity | exfalso; apply Hneq; reflexivity].
Qed.

(* Foreign call: made at a call site of another unit.  Mirrors
   [acalls_of_external] in kCFA.v. *)
Lemma atime_of_external c c' l δ :
  c' <> c ->
  atime_of c (tick (c', l) δ) = atick l_top_elim (atime_of c δ).
Proof.
  intros Hneq.
  rewrite atime_of_tick.
  change (aclabel_of c (c', l)) with (if Nat.eq_dec c' c then l else l_top_elim).
  destruct (Nat.eq_dec c' c); [contradiction | reflexivity].
Qed.

(* Internal call: made at one of our own call sites. *)
Lemma approx_time_tick_internal c δ_hat δ l :
  approx_time c δ_hat δ ->
  approx_time c (atick l δ_hat) (tick (c, l) δ).
Proof.
  apply approx_time_tick.
  split; intros Hc; [reflexivity | exfalso; apply Hc; reflexivity].
Qed.

(* Foreign call: made at a call site of another unit. *)
Lemma approx_time_tick_external c c' δ_hat δ l :
  c' <> c ->
  approx_time c δ_hat δ ->
  approx_time c (atick l_top_elim δ_hat) (tick (c', l) δ).
Proof.
  intros Hneq.
  apply approx_time_tick.
  split; intros Hc; [contradiction | reflexivity].
Qed.

(* --------------------------------------------------------------- *)
(* Abstract values                                                   *)
(* --------------------------------------------------------------- *)

(* An abstract value is an allocation site, summarised:
     - a closure is its introduction label together with its (syntactic) code
       and the binding environment it closes over;
     - a constructor is its introduction label together with its tag and the
       *addresses* of its fields.  In ANF every field is a variable, already
       bound at an address, so the constructor simply points to those
       addresses, exactly as a closure points to its free variables through
       [β].  This replaces the per-site field set [ai_fld] of 0CFA/kCFA, and
       is field-sensitive.  The domain stays finite as long as [addr] is;
     - [AVtop] is the single abstract value standing for everything unknown.
       Its introduction label is [l_top_intro]. *)
Inductive aval : Type :=
| AVtop : aval
| AVfun : label -> var -> abenv -> list var -> exp -> aval
| AVconstr : label -> ctor_tag -> list addr -> aval.

Definition avals := Ensemble aval.

Definition label_of (av : aval) : label :=
  match av with
  | AVtop => l_top_intro
  | AVfun l _ _ _ _ => l
  | AVconstr l _ _ => l
  end.

(* The widened global value store. *)
Definition astore := addr -> avals.

(* The return / continuation store: what may be returned to a continuation stored at a continuation address. *)
Definition aret := kaddr -> avals.

(* Entry contexts, keyed by the closure's introduction label. *)
Definition actx := label -> Ensemble atime.

(* --------------------------------------------------------------- *)
(* The analysis result                                             *)
(* --------------------------------------------------------------- *)
Record analysis_result : Type :=
  mk_analysis_result {
      ai_str : astore;         (* value store                                *)
      ai_ret : aret;           (* return store                               *)
      ai_ctx : actx;           (* entry contexts                             *)
      ai_esc : avals;          (* values that may escape to the context      *)
      ai_int : ainteractions   (* statically predicted interactions          *)
    }.

(* The value set of [x] in scope [β]: read the store at [x]'s address.  An
   unbound variable denotes nothing (evaluation would get stuck on it). *)
Definition aeval (A : analysis_result) (β : abenv) (x : var) : avals :=
  fun av => exists a, abenv_get β x = Some a /\ (av \in ai_str A a).

(* --------------------------------------------------------------- *)
(* Calls                                                             *)
(* --------------------------------------------------------------- *)

(* [aapply_one A l δ β xs av R]: a call at site [l], made in context [δ] with the
   arguments [xs] read in [β], to the (known) callee [av], whose results
   flow into [R].  The callee is entered in [δ' = atick l δ]:
     - [δ'] is recorded as an entry context of [l'], so that the body is
       analysed in it (see [Acheck_fun]);
     - the closure is bound to its own name, and each argument to its
       parameter, at the addresses allocated in [δ'];
     - whatever is returned to [kalloc l' β' δ'] is returned here.
   Only callees of the call's arity are constrained: a call of any other
   arity gets stuck. This single definition replaces the four copies of the
   same conjunction in kCFA. *)
Definition aapply_one (A : analysis_result) (l : label) (δ : atime) (β : abenv)
           (xs : list var) (av : aval) (R : avals) : Prop :=
  match av with
  | AVfun l' f' β' xs' e' =>
      length xs = length xs' ->
      let δ' := atick l δ in
      (δ' \in ai_ctx A l') /\
      (av \in ai_str A (alloc f' δ')) /\
      Forall2 (fun x x' => aeval A β x \subset ai_str A (alloc x' δ')) xs xs' /\
      (ai_ret A (kalloc l' β' δ') \subset R)
  | _ => True
  end.

(* The call site [l] calls everything that reaches [f]; if that includes the
   unknown, the arguments escape, the result is unknown, and -- since [AVtop]
   also stands for our own escaped closures -- each of them may be the
   callee. *)
Definition aapply (A : analysis_result) (l : label) (δ : atime) (β : abenv)
           (f : var) (xs : list var) (R : avals) : Prop :=
  (forall av, (av \in aeval A β f) -> aapply_one A l δ β xs av R) /\
    ((AVtop \in aeval A β f) ->
     Forall (fun x => aeval A β x \subset ai_esc A) xs /\
       (AVtop \in R) /\
       (forall av, (av \in ai_esc A) -> aapply_one A l δ β xs av R)).

(* --------------------------------------------------------------- *)
(* Projections                                                       *)
(* --------------------------------------------------------------- *)

(* [aproj_one A n av T]: projecting the [n]th field out of the (known) value
   [av] flows into [T].  Only a constructor with an [n]th field is
   constrained: the field is read at its address. *)
Definition aproj_one (A : analysis_result) (n : nat) (av : aval) (T : avals) : Prop :=
  match av with
  | AVconstr _ _ avs =>
      forall a, nth_error avs n = Some a -> ai_str A a \subset T
  | _ => True
  end.

(* The projection [Eproj x l n y k] reads the [n]th field of everything that
   reaches [y], and the result flows into [T] (the value set of [x]).  If
   that includes the unknown, the field is unknown, and -- since [AVtop] also
   stands for our own escaped constructors -- each of them may be the
   projected value. *)
Definition aproj (A : analysis_result) (β : abenv) (n : nat) (y : var) (T : avals) : Prop :=
  (forall av, (av \in aeval A β y) -> aproj_one A n av T) /\
    ((AVtop \in aeval A β y) ->
     (AVtop \in T) /\
       (forall av, (av \in ai_esc A) -> aproj_one A n av T)).

(* --------------------------------------------------------------- *)
(* Escape                                                            *)
(* --------------------------------------------------------------- *)

(* What the context may do with a value we handed it.  The context calls an
   escaped closure from the call site [l_top_elim], in a context we know
   nothing about, hence the [forall δ]. *)
Definition escapes_ok (A : analysis_result) : Prop :=
  (forall av,
      (av \in ai_esc A) ->
      ((label_of av, l_top_elim) \in ai_int A)) /\
    (forall l β f xs e,
        (AVfun l f β xs e \in ai_esc A) ->
        forall δ,
          let δ' := atick l_top_elim δ in
          (δ' \in ai_ctx A l) /\
          (AVfun l f β xs e \in ai_str A (alloc f δ')) /\
          (forall x, List.In x xs -> AVtop \in ai_str A (alloc x δ')) /\
          (ai_ret A (kalloc l β δ') \subset ai_esc A)) /\
    (forall l t avs a,
        (AVconstr l t avs \in ai_esc A) ->
        List.In a avs ->
        (ai_str A a \subset ai_esc A)).

(* --------------------------------------------------------------- *)
(* Interactions at elimination sites                                 *)
(* --------------------------------------------------------------- *)

Definition aelim_fun_int (A : analysis_result) (β : abenv) (f : var) (l : label) : Prop :=
  (forall av, (av \in aeval A β f) -> ((label_of av, l) \in ai_int A)) /\
    ((AVtop \in aeval A β f) ->
     forall l' f' β' xs' e', (AVfun l' f' β' xs' e' \in ai_esc A) -> ((l', l) \in ai_int A)).

Definition aelim_constr_int (A : analysis_result) (β : abenv) (y : var) (l : label) : Prop :=
  (forall av, (av \in aeval A β y) -> ((label_of av, l) \in ai_int A)) /\
    ((AVtop \in aeval A β y) ->
     forall l' t avs, (AVconstr l' t avs \in ai_esc A) -> ((l', l) \in ai_int A)).

(* --------------------------------------------------------------- *)
(* The Abstract Semantics                                            *)
(* --------------------------------------------------------------- *)

(* [acheck A δ β e R]: [A] is acceptable for [e], run in context [δ] with the
   variables in scope bound at the addresses given by [β], and [R]
   over-approximates the values [e] may return. *)
Inductive acheck (A : analysis_result) : atime -> abenv -> exp -> avals -> Prop :=
| Acheck_ret :
  forall {δ β x R},
    (aeval A β x \subset R) ->
    acheck A δ β (Eret x) R

| Acheck_fun :
  forall {δ β f l xs e k R},
    (AVfun l f β xs e \in ai_str A (alloc f δ)) ->
    (* the body is analysed once per entry context, binding the closure's
       name and its parameters in that context, and returns to the
       continuation address of that entry *)
    (forall δ',
        (δ' \in ai_ctx A l) ->
        acheck A δ' (abenv_set_list xs δ' (abenv_set f δ' β)) e
               (ai_ret A (kalloc l β δ'))) ->
    acheck A δ (abenv_set f δ β) k R ->
    acheck A δ β (Efun f l xs e k) R

| Acheck_app :
  forall {δ β f l xs R},
    aelim_fun_int A β f l ->
    aapply A l δ β f xs R ->
    acheck A δ β (Eapp f l xs) R

| Acheck_letapp :
  forall {δ β x f l xs k R},
    aelim_fun_int A β f l ->
    (* the result is bound at [x] in the caller's context *)
    aapply A l δ β f xs (ai_str A (alloc x δ)) ->
    acheck A δ (abenv_set x δ β) k R ->
    acheck A δ β (Eletapp x f l xs k) R

| Acheck_constr :
  forall {δ β x l t ys k R},
    (* the constructor introduced here points to the addresses of its fields *)
    (forall avs, get_list ys β = Some avs ->
                 AVconstr l t avs \in ai_str A (alloc x δ)) ->
    acheck A δ (abenv_set x δ β) k R ->
    acheck A δ β (Econstr x l t ys k) R

| Acheck_proj :
  forall {δ β x l n y k R},
    aelim_constr_int A β y l ->
    (* the [n]th field flows into [x] *)
    aproj A β n y (ai_str A (alloc x δ)) ->
    acheck A δ (abenv_set x δ β) k R ->
    acheck A δ β (Eproj x l n y k) R

| Acheck_case_nil :
  forall {δ β x l R},
    aelim_constr_int A β x l ->
    acheck A δ β (Ecase x l []) R

| Acheck_case_cons :
  forall {δ β x l t e cl R},
    acheck A δ β e R ->
    acheck A δ β (Ecase x l cl) R ->
    acheck A δ β (Ecase x l ((t, e) :: cl)) R.

Hint Constructors acheck : core.

(* Checking Semantics *)

(* Tagged Value *)
Inductive ctag A : Type :=
| CTAG : analysis_result -> clabel -> A -> ctag A.

Hint Constructors ctag : core.

(* Value *)
(* A closure records, next to its captured environment `ρ`, the abstract
   binding environment `β` it was created under: the context in which each
   variable of `ρ` was bound.  This pins down the abstract value of the
   closure, `AVfun l f β xs e`. *)
(* Why `β` belongs to `cval` instead of `ctag`?
   Note a tag belongs to a value, but a binding context belongs to a binding.
   The same value can be bound in several places at once:
   - at (x, δ) in the caller and
   - at (x', atick l δ) in the callee.
   No single per-value β can describe both.
   Likewise, a constructor records the addresses `avs` its fields were bound
   at, next to the field values themselves; this pins down the abstract value
   of the constructor, `AVconstr l t avs`. *)
Inductive cval : Type :=
| CVfun : var -> abenv -> M.t (ctag cval) -> list var -> exp -> cval
| CVconstr : ctor_tag -> list addr -> list (ctag cval) -> cval.

Hint Constructors cval : core.

Definition clval := ctag cval.

Definition CTag A c l cv := CTAG cval A (c, l) cv.

(* The abstract value of a value allocated at `l`. *)
Definition aval_of (l : label) (v : cval) : aval :=
  match v with
  | CVfun f β _ xs e => AVfun l f β xs e
  | CVconstr t as_ _ => AVconstr l t as_
  end.

(* Environment *)
Definition cenv := M.t clval.

(* Result *)
Inductive cres : Type :=
| COOT
| CRes : clval -> cres.

Hint Constructors cres : core.

(* Free variables of a closure: those of its body, minus its parameters and
   its own name. *)
Definition fun_fv (f : var) (xs : list var) (e : exp) : vars :=
  fun y => (y \in occurs_free e) /\ ~ List.In y xs /\ y <> f.

(* The body of a closure only reads its parameters, its own name, and its free
   variables. *)
Lemma occurs_free_fun_fv f xs e :
  occurs_free e \subset FromList xs :|: (f |: fun_fv f xs e).
Proof.
  intros y Hy.
  destruct (in_dec M.elt_eq y xs) as [Hin | Hnin].
  - apply Union_introl; exact Hin.
  - apply Union_intror.
    destruct (M.elt_eq y f) as [-> | Hneq].
    + apply Union_introl; apply In_singleton.
    + apply Union_intror; unfold fun_fv, Ensembles.In; auto.
Qed.

Lemma fun_fv_subset f xs e Γ :
  occurs_free e \subset FromList xs :|: (f |: Γ) ->
  fun_fv f xs e \subset Γ.
Proof.
  intros HS y [Hy [Hxs Hf]].
  destruct (HS y Hy) as [y' Hy' | y' Hy'].
  - contradiction.
  - inv Hy'; [inv H; contradiction | assumption].
Qed.

(* Approximation *)
(* `approx_val av v`: the abstract value `av` over-approximates the concrete
   value `v`, with respect to the analysis result carried by the tag of `v`.
   - [AVtop] stands for everything unknown, so it approximates any value;
   - otherwise `av` must share the introduction label of `v` and approximate
     the untagged value under the tag's analysis result. *)
Inductive approx_val : aval -> clval -> Prop :=
| Approx_top :
  forall v,
    approx_val AVtop v

| Approx_TAG :
  forall A c l av v,
    label_of av = l ->
    approx_val' A av v ->
    approx_val av (CTag A c l v)

(* A closure is approximated by its own allocation site, under the abstract
   binding environment `β` it records, provided that its captured environment
   is approximated by `A` under `β` at the free variables of the closure. *)
with approx_val' : analysis_result -> aval -> cval -> Prop :=
| Approx_CVfun :
  forall A l β f ρ xs e,
    approx_env (fun_fv f xs e) A β ρ ->
    approx_val' A (AVfun l f β xs e) (CVfun f β ρ xs e)

(* A constructor is approximated by its own allocation site.  Its fields are
   approximated by the field set of that site, which the logical relation
   records for every constructor it relates. *)
| Approx_CVconstr :
  forall A l t as_ vs,
    approx_val' A (AVconstr l t as_) (CVconstr t as_ vs)

(* Every value bound in `ρ` at a variable of `Γ` is approximated by some
   abstract value in the value set of its variable, looked up under `β` as
   `aeval` does. *)
with approx_env : vars -> analysis_result -> abenv -> cenv -> Prop :=
| Approx_env :
  forall A Γ β ρ,
    (forall x v,
        (x \in Γ) ->
        ρ ! x = Some v ->
        exists av, (av \in aeval A β x) /\ approx_val av v) ->
    approx_env Γ A β ρ.

Hint Constructors approx_val : core.
Hint Constructors approx_val' : core.
Hint Constructors approx_env : core.

Scheme approx_val_mut := Induction for approx_val Sort Prop
with approx_val'_mut := Induction for approx_val' Sort Prop
with approx_env_mut := Induction for approx_env Sort Prop.

(* `v` is approximated by some abstract value in `avs`. *)
Definition approx_vals (avs : avals) (v : clval) : Prop :=
  exists av, (av \in avs) /\ approx_val av v.

Lemma approx_vals_subset {avs avs' v}:
  approx_vals avs v ->
  avs \subset avs' ->
  approx_vals avs' v.
Proof. unfold approx_vals. fcrush. Qed.

Lemma approx_vals_subset_list {A xs vs2} :
  Forall2 (fun (x : var) (v : clval) => approx_vals (A x) v) xs vs2 ->
  forall xs',
    Forall2 (fun x x' : var => A x \subset A x') xs xs' ->
    Forall2 (fun (x : var) (v1 : clval) => approx_vals (A x) v1) xs' vs2.
Proof.
  intro H.
  induction H; intros; simpl.
  - inv H; auto.
  - inv H1.
    econstructor; eauto.
    eapply approx_vals_subset; eauto.
Qed.

Lemma set_lists_approx_top {A xs vs ρ ρ'} :
  (forall x, List.In x xs -> AVtop \in A x) ->
  set_lists xs vs ρ = Some ρ' ->
  Forall2 (fun x v => approx_vals (A x) v) xs vs.
Proof.
  intros Htop.
  revert vs ρ ρ' Htop.
  induction xs as [| x xs IHxs]; intros vs ρ ρ' Htop Hset.
  - destruct vs as [| v vs]; [constructor | discriminate Hset].
  - destruct vs as [| v vs]; [discriminate Hset |].
    simpl in Hset.
    destruct (set_lists xs vs ρ) as [ρ'' |] eqn:Heq; [| discriminate Hset].
    constructor.
    + (* `AVtop` approximates every value *)
      exists AVtop; split; [apply Htop; left; reflexivity | constructor].
    + eapply IHxs; [| exact Heq].
      intros y Hy; apply Htop; right; exact Hy.
Qed.

Lemma approx_env_subset {A β Γ Γ' ρ} :
  approx_env Γ A β ρ ->
  Γ' \subset Γ ->
  approx_env Γ' A β ρ.
Proof. intros Henv Hsub; inv Henv; constructor; eauto. Qed.

Lemma approx_env_get {A β Γ ρ x v} :
  approx_env Γ A β ρ ->
  (x \in Γ) ->
  ρ ! x = Some v ->
  approx_vals (aeval A β x) v.
Proof. intros Henv Hx Hget; inv Henv; unfold approx_vals; eauto. Qed.

Lemma approx_env_get_list {A Γ β ρ} :
  approx_env Γ A β ρ ->
  forall xs vs,
    FromList xs \subset Γ ->
    get_list xs ρ = Some vs ->
    Forall2 (fun x v => approx_vals (aeval A β x) v) xs vs.
Proof.
  intros Henv xs.
  induction xs as [| x xs IHxs]; simpl; intros vs Hxs Hget.
  - inv Hget; constructor.
  - destruct (M.get x ρ) as [v |] eqn:Hx; [| discriminate Hget].
    destruct (get_list xs ρ) as [vs' |] eqn:Hxs'; [| discriminate Hget].
    inv Hget.
    constructor.
    + eapply approx_env_get; eauto.
      apply Hxs; left; reflexivity.
    + eapply IHxs; eauto.
      intros y Hy; apply Hxs; right; exact Hy.
Qed.

Lemma approx_env_set {A β Γ ρ} x δ v :
  approx_env Γ A β ρ ->
  approx_vals (ai_str A (alloc x δ)) v ->
  approx_env (x |: Γ) A (abenv_set x δ β) (M.set x v ρ).
Proof.
  intros Henv Hv.
  inv Henv.
  constructor; intros y w Hy Hget.
  destruct (M.elt_eq x y) as [<- | Hneq].
  - (* [x] is read at the address it was just bound at *)
    rewrite M.gss in Hget; inv Hget.
    destruct Hv as [av [Hav Happrox]].
    exists av; split; [| exact Happrox].
    exists (alloc x δ); split; [apply M.gss | exact Hav].
  - (* any other variable is read as before *)
    rewrite M.gso in Hget by auto.
    assert (HyΓ : y \in Γ)
      by (inv Hy; [inv H0; contradiction | assumption]).
    destruct (H y w HyΓ Hget) as [av [[a [Ha Hav]] Happrox]].
    exists av; split; [| exact Happrox].
    exists a; split; [| exact Hav].
    unfold abenv_get, abenv_set; rewrite M.gso by auto; exact Ha.
Qed.

(* The parameters [xs] are all bound in the same context [δ]. *)
Lemma approx_env_set_lists {A Γ β ρ} δ :
  approx_env Γ A β ρ ->
  forall xs vs ρ',
    Forall2 (fun x v => approx_vals (ai_str A (alloc x δ)) v) xs vs ->
    set_lists xs vs ρ = Some ρ' ->
    approx_env (FromList xs :|: Γ) A (abenv_set_list xs δ β) ρ'.
Proof.
  intros Henv xs.
  induction xs as [| x xs IHxs]; intros vs ρ' Hall Hset; simpl in Hset.
  - destruct vs as [| v vs]; [| discriminate Hset].
    inv Hset.
    eapply approx_env_subset; [exact Henv |].
    intros y Hy; inv Hy; [inv H | exact H].
  - destruct vs as [| v vs]; [discriminate Hset |].
    destruct (set_lists xs vs ρ) as [ρ'' |] eqn:Heq; [| discriminate Hset].
    inv Hset.
    inv Hall.
    change (abenv_set_list (x :: xs) δ β) with (abenv_set x δ (abenv_set_list xs δ β)).
    apply (approx_env_subset (Γ := x |: (FromList xs :|: Γ))).
    + eapply approx_env_set; eauto.
    + intros y Hy.
      inv Hy.
      * destruct H as [-> | Hin].
        -- apply Union_introl; apply In_singleton.
        -- apply Union_intror; apply Union_introl; exact Hin.
      * apply Union_intror; apply Union_intror; exact H.
Qed.

(* The fields of a constructor, read from the variables `xs`, flow into a
   value set `avs` that includes the value sets of all the variables. *)
Lemma approx_vals_fields {A β} {xs vs avs} :
  Forall2 (fun x v => approx_vals (aeval A β x) v) xs vs ->
  Forall (fun x => aeval A β x \subset avs) xs ->
  Forall (approx_vals avs) vs.
Proof.
  intros H; induction H as [| x v xs vs Hv Hvs IH]; intros Hsub; constructor.
  - destruct Hv as [av [Hin Hav]].
    exists av; split; [exact (Forall_inv Hsub av Hin) | exact Hav].
  - exact (IH (Forall_inv_tail Hsub)).
Qed.

(* A result is approximated by `R` if it is out of time, or returns a value
   approximated by some abstract value in `R`. *)
Inductive approx_res : avals -> cres -> Prop :=
| Approx_OOT :
  forall R,
    approx_res R COOT

| Approx_res :
  forall R av v,
    (av \in R) ->
    approx_val av v ->
    approx_res R (CRes v).

Hint Constructors approx_res : core.

Lemma approx_res_subset Rs Rs' r :
  approx_res Rs r ->
  Rs \subset Rs' ->
  approx_res Rs' r.
Proof. intros. inv H; fcrush. Qed.

(* Invariants for Escaped Values *)
(* A value held by the unit wearing `c` that belongs to another unit must have
   escaped from that unit with its own allocation site: an `AVtop` in
   `ai_esc` would not constrain anything. *)
Definition cescaped (c : color) (v : clval) : Prop :=
  match v with
  | CTAG _ A' (c', l) w => c' <> c -> aval_of l w \in ai_esc A'
  end.

Lemma cescaped_defining A c l v :
  cescaped c (CTag A c l v).
Proof.
  unfold cescaped; destruct v; simpl;
    intros Hneq; exfalso; apply Hneq; reflexivity.
Qed.

Definition cescaped_env (c : color) (Γ : vars) (ρ : cenv) : Prop :=
  forall x v, (x \in Γ) -> ρ ! x = Some v -> cescaped c v.

Lemma cescaped_env_subset {c Γ Γ' ρ} :
  cescaped_env c Γ ρ ->
  Γ' \subset Γ ->
  cescaped_env c Γ' ρ.
Proof. unfold cescaped_env; eauto. Qed.

Lemma cescaped_env_set {c Γ ρ} x v :
  cescaped_env c Γ ρ ->
  cescaped c v ->
  cescaped_env c (x |: Γ) (M.set x v ρ).
Proof.
  unfold cescaped_env.
  intros Hesc Hv y w Hy Hget.
  destruct (M.elt_eq x y); subst.
  - rewrite M.gss in Hget; inv Hget; exact Hv.
  - rewrite M.gso in Hget by auto.
    inv Hy; [inv H; contradiction | eauto].
Qed.

Lemma cescaped_env_get {c Γ ρ} x v :
  cescaped_env c Γ ρ ->
  (x \in Γ) ->
  ρ ! x = Some v ->
  cescaped c v.
Proof. unfold cescaped_env; eauto. Qed.

Lemma cescaped_env_get_list {c Γ ρ} :
  cescaped_env c Γ ρ ->
  forall xs vs,
    FromList xs \subset Γ ->
    get_list xs ρ = Some vs ->
    Forall (cescaped c) vs.
Proof.
  intros Hesc xs.
  induction xs as [| x xs IHxs]; simpl; intros vs Hxs Hget.
  - inv Hget; constructor.
  - destruct (M.get x ρ) as [v |] eqn:Hx; [| discriminate Hget].
    destruct (get_list xs ρ) as [vs' |] eqn:Hxs'; [| discriminate Hget].
    inv Hget.
    constructor.
    + eapply cescaped_env_get; eauto.
      apply Hxs; left; reflexivity.
    + eapply IHxs; eauto.
      intros y Hy; apply Hxs; right; exact Hy.
Qed.

Lemma cescaped_env_set_lists {c Γ ρ} :
  cescaped_env c Γ ρ ->
  forall xs vs ρ',
    Forall (cescaped c) vs ->
    set_lists xs vs ρ = Some ρ' ->
    cescaped_env c (FromList xs :|: Γ) ρ'.
Proof.
  intros Hesc xs.
  induction xs as [| x xs IHxs]; intros vs ρ' Hall Hset; simpl in Hset.
  - destruct vs as [| v vs]; [| discriminate Hset].
    inv Hset.
    eapply cescaped_env_subset; [exact Hesc |].
    intros y Hy; inv Hy; [inv H | exact H].
  - destruct vs as [| v vs]; [discriminate Hset |].
    destruct (set_lists xs vs ρ) as [ρ'' |] eqn:Heq; [| discriminate Hset].
    inv Hset.
    inv Hall.
    apply (cescaped_env_subset (Γ := x |: (FromList xs :|: Γ))).
    + apply cescaped_env_set; [eapply IHxs; eauto | eassumption].
    + intros y Hy.
      inv Hy.
      * destruct H as [-> | Hin].
        -- apply Union_introl; apply In_singleton.
        -- apply Union_intror; apply Union_introl; exact Hin.
      * apply Union_intror; apply Union_intror; exact H.
Qed.

(* Invariants for Value Flow *)
(* How a value held by the unit wearing `c` (with analysis result `A`) is
   approximated in the value set `avs`:
   - a value of the unit itself is approximated by its own allocation site,
     not merely by `AVtop` -- unless it has already *escaped*, in which case
     `AVtop` stands for it.  This is what lets its exact site reach `ai_esc A`
     when it escapes, and what makes eliminating it a (statically) known
     elimination;
   - a foreign value is approximated by `AVtop`, so that eliminating it is
     treated as an unknown elimination. *)
Definition cflows (c : color) (A : analysis_result) (avs : avals) (v : clval) : Prop :=
  match v with
  | CTAG _ _ (c', l) w =>
      (c' = c -> (* c is the defining unit *)
       (aval_of l w \in avs) \/ (* internal value *)
         ((aval_of l w \in ai_esc A) /\ (AVtop \in avs))) /\ (* unknown value *)
        (c' <> c -> AVtop \in avs) (* c is not the defining unit *)
  end.

Lemma cflows_subset {c A avs avs' v} :
  cflows c A avs v ->
  avs \subset avs' ->
  cflows c A avs' v.
Proof.
  intros Hb Hsub.
  destruct v as [A' [c' l'] w]; unfold cflows in *.
  destruct Hb as [Hown Hforeign].
  split.
  - intros Heq.
    destruct (Hown Heq) as [Hin | [Hesc Htop]].
    + left; apply Hsub; exact Hin.
    + right; split; [exact Hesc | apply Hsub; exact Htop].
  - intros Hneq; apply Hsub; exact (Hforeign Hneq).
Qed.

(* Invariants for Variable Binding *)
(* `cflows` specialised to the value set stored at address `a`. *)
Definition cstored (A : analysis_result) (c : color) (a : addr) (v : clval) : Prop :=
  cflows c A (ai_str A a) v.

(* The variable `x` is bound in `β` at an address whose value set holds `v`.
   Stronger than `cstored`: it also requires `x` to be bound. *)
Definition cbinding (A : analysis_result) (c : color) (β : abenv) (x : var) (v : clval) : Prop :=
  exists a, abenv_get β x = Some a /\ cstored A c a v.

Lemma cbinding_cstored {A c β x a v} :
  cbinding A c β x v ->
  abenv_get β x = Some a ->
  cstored A c a v.
Proof. intros [a' [Ha' H]] Ha; rewrite Ha in Ha'; inv Ha'; exact H. Qed.

Lemma cstored_cbinding {A c β x a v} :
  abenv_get β x = Some a ->
  cstored A c a v ->
  cbinding A c β x v.
Proof. intros; exists a; auto. Qed.

Definition cbinding_env (A : analysis_result) (c : color) (Γ : vars) (β : abenv) (ρ : cenv) : Prop :=
  forall x v, (x \in Γ) -> ρ ! x = Some v -> cbinding A c β x v.

Lemma cbinding_env_subset {A c Γ Γ' β ρ} :
  cbinding_env A c Γ β ρ ->
  Γ' \subset Γ ->
  cbinding_env A c Γ' β ρ.
Proof. unfold cbinding_env; eauto. Qed.

Lemma cbinding_env_set {A c Γ β ρ} x δ v :
  cbinding_env A c Γ β ρ ->
  cstored A c (alloc x δ) v ->
  cbinding_env A c (x |: Γ) (abenv_set x δ β) (M.set x v ρ).
Proof.
  unfold cbinding_env.
  intros Hex Hv y w Hy Hget.
  destruct (M.elt_eq x y); subst.
  - rewrite M.gss in Hget; inv Hget.
    exists (alloc y δ); split; [apply abenv_get_set_eq | exact Hv].
  - rewrite M.gso in Hget by congruence.
    inv Hy; [inv H; contradiction |].
    pose proof (Hex y w H Hget) as Hb.
    unfold cbinding in *; rewrite abenv_get_set_neq by congruence.
    exact Hb.
Qed.

Lemma cbinding_env_get {A c Γ β ρ} x v :
  cbinding_env A c Γ β ρ ->
  (x \in Γ) ->
  ρ ! x = Some v ->
  cbinding A c β x v.
Proof. unfold cbinding_env; eauto. Qed.

(* The address of [x] is in the value set [aeval] reads. *)
Lemma ai_str_subset_aeval A β x a :
  abenv_get β x = Some a ->
  ai_str A a \subset aeval A β x.
Proof. intros Ha av Hav; exists a; split; [exact Ha | exact Hav]. Qed.

Lemma cbinding_env_get_list {A c Γ β ρ} :
  cbinding_env A c Γ β ρ ->
  forall xs vs,
    FromList xs \subset Γ ->
    get_list xs ρ = Some vs ->
    Forall2 (cbinding A c β) xs vs.
Proof.
  intros Hloc xs.
  induction xs as [| x xs IHxs]; simpl; intros vs Hxs Hget.
  - inv Hget; constructor.
  - destruct (M.get x ρ) as [v |] eqn:Hx; [| discriminate Hget].
    destruct (get_list xs ρ) as [vs' |] eqn:Hxs'; [| discriminate Hget].
    inv Hget.
    constructor.
    + eapply cbinding_env_get; eauto.
      apply Hxs; left; reflexivity.
    + eapply IHxs; eauto.
      intros y Hy; apply Hxs; right; exact Hy.
Qed.

Lemma cbinding_env_set_lists {A c Γ β ρ} :
  cbinding_env A c Γ β ρ ->
  forall xs vs δ ρ',
    Forall2 (fun x v => cstored A c (alloc x δ) v) xs vs ->
    set_lists xs vs ρ = Some ρ' ->
    cbinding_env A c (FromList xs :|: Γ) (abenv_set_list xs δ β) ρ'.
Proof.
  intros Hloc xs.
  induction xs as [| x xs IHxs]; intros vs δ ρ' Hall Hset; simpl in Hset.
  - destruct vs as [| v vs]; [| discriminate Hset].
    inv Hset.
    eapply cbinding_env_subset; [exact Hloc |].
    intros y Hy; inv Hy; [inv H | exact H].
  - destruct vs as [| v vs]; [discriminate Hset |].
    destruct (set_lists xs vs ρ) as [ρ'' |] eqn:Heq; [| discriminate Hset].
    inv Hset.
    inv Hall.
    apply (cbinding_env_subset (Γ := x |: (FromList xs :|: Γ))).
    + apply cbinding_env_set; [eapply IHxs; eauto | eassumption].
    + intros y Hy.
      inv Hy.
      * destruct H as [-> | Hin].
        -- apply Union_introl; apply In_singleton.
        -- apply Union_intror; apply Union_introl; exact Hin.
      * apply Union_intror; apply Union_intror; exact H.
Qed.

(* `cstored` is preserved when the value flows into an address whose value
   set includes that of the original one. *)
Lemma cstored_subset {A c a a' v} :
  cstored A c a v ->
  ai_str A a \subset ai_str A a' ->
  cstored A c a' v.
Proof. apply cflows_subset. Qed.

Lemma cstored_subset_list {A c as_ as' vs} :
  Forall2 (cstored A c) as_ vs ->
  Forall2 (fun a a' => ai_str A a \subset ai_str A a') as_ as' ->
  Forall2 (cstored A c) as' vs.
Proof.
  intros Hb.
  revert as'.
  induction Hb as [| a v as_ vs Ha Hb IH]; intros as' Hsub; inv Hsub.
  - constructor.
  - constructor; [eapply cstored_subset; eauto | eapply IH; eauto].
Qed.

(* Specialised to variables read in scope `β`, since the address of a
   variable depends on the variable. *)
Lemma cbinding_aeval_subset_list {A c β xs as' vs} :
  Forall2 (cbinding A c β) xs vs ->
  Forall2 (fun x a' => aeval A β x \subset ai_str A a') xs as' ->
  Forall2 (cstored A c) as' vs.
Proof.
  intros Hb.
  revert as'.
  induction Hb as [| x v xs vs [a [Ha Hx]] Hb IH]; intros as' Hsub; inv Hsub.
  - constructor.
  - constructor; [| eapply IH; eauto].
    eapply cflows_subset; [exact Hx |].
    eapply Included_trans; [apply ai_str_subset_aeval; exact Ha | eassumption].
Qed.

Lemma cstored_cflows {A c a v} :
  cstored A c a v ->
  cflows c A (ai_str A a) v.
Proof. intros H; exact H. Qed.

Lemma cflows_cstored {A c a v} :
  cflows c A (ai_str A a) v ->
  cstored A c a v.
Proof. intros H; exact H. Qed.

Lemma cflows_fields {A c as_ vs avs} :
  Forall2 (cstored A c) as_ vs ->
  Forall (fun a => ai_str A a \subset avs) as_ ->
  Forall (cflows c A avs) vs.
Proof.
  intros H; induction H as [| a v as_ vs Hv Hvs IH]; intros Hsub; constructor.
  - eapply cflows_subset; [eapply cstored_cflows; exact Hv | exact (Forall_inv Hsub)].
  - exact (IH (Forall_inv_tail Hsub)).
Qed.

Lemma cflows_fields_aeval {A c β ys vs avs} :
  Forall2 (cbinding A c β) ys vs ->
  Forall (fun y => aeval A β y \subset avs) ys ->
  Forall (cflows c A avs) vs.
Proof.
  intros H; induction H as [| y v ys vs [a [Ha Hv]] Hvs IH]; intros Hsub; constructor.
  - eapply cflows_subset; [exact Hv |].
    eapply Included_trans; [apply ai_str_subset_aeval; exact Ha | exact (Forall_inv Hsub)].
  - exact (IH (Forall_inv_tail Hsub)).
Qed.

(* Invariants for Results *)
(* A result returned by the unit wearing `c` into the return set `Rs` keeps
   the invariants of a binding: a foreign value has escaped, and a closure of
   the unit itself is approximated in `Rs` by its own allocation site, unless
   it has escaped already.  Unlike `approx_res`, this survives `AVtop ∈ Rs`. *)
Definition cresult (c : color) (A : analysis_result) (Rs : avals) (r : cres) : Prop :=
  match r with
  | COOT => True
  | CRes v => cescaped c v /\ cflows c A Rs v
  end.

Lemma cresult_subset {c A Rs Rs' r} :
  cresult c A Rs r ->
  Rs \subset Rs' ->
  cresult c A Rs' r.
Proof.
  intros Hok Hsub.
  destruct r as [| v]; [exact I |].
  destruct Hok as [Hesc Hfl].
  split; [exact Hesc | eapply cflows_subset; eauto].
Qed.

(* A value that crosses the program boundary: a value that has escaped
   from its unit with its own allocation site. *)
Definition cboundary (cv : clval) : Prop :=
  match cv with
  | CTAG _ A (c, l) w => aval_of l w \in ai_esc A
  end.

(* A result that crosses the program boundary. *)
Definition cboundary_res (r : cres) : Prop :=
  match r with
  | COOT => True
  | CRes v => cboundary v
  end.

(* Checking Semantics based on the Collecting Semantics *)
(* This semantics dynamically validates the analysis result, `A`.
   The collected interactions are validated against `ai_int A` once, in
   `CbstepF_Step`, which covers every interaction produced underneath it,
   including the call edge added by `Cbstep_app_*` and `Cbstep_letapp_*`. *)
Inductive cbstep (A : analysis_result) (c : color) (bdr : bool) (δ : time) (β : abenv) (ρ : cenv)
  : exp -> fuel -> avals -> cres -> interactions -> Prop :=
| Cbstep_ret :
  forall {x v Rs},
    M.get x ρ = Some v ->
    cbstep A c bdr δ β ρ (Eret x) 0 Rs (CRes v) (Empty_set _)

(* The closure closes over `β`, and `f` is bound in the current context. *)
| Cbstep_fun :
  forall {f l xs e k i Rs r I},
    cbstep_fuel A c bdr δ (abenv_set f (atime_of c δ) β) (M.set f (CTag A c l (CVfun f β ρ xs e)) ρ) k i Rs r I ->
    (* The abstract value is in `A` based on the current abstract call string `(acalls_of c δ)` *)
    (* Same as: (AVfun l f β xs e \in aeval A (abenv_set f (acalls_of c δ) β) f) -> *)
    (AVfun l f β xs e \in ai_str A (alloc f (atime_of c δ))) ->
    cbstep A c bdr δ β ρ (Efun f l xs e k) i Rs r I

(* Foreign call: dynamic counterpart of the unknown-callee branch of `Acheck_app`,
   validated from both sides.  The caller (`A`) sees an unknown value being
   eliminated and its arguments escaping; the callee (`A'`) sees one of its
   escaped closures being eliminated by the context.  The call string is
   extended with the caller's site `(c, l)`, which the callee abstracts as
   `l_top_elim`: its entry context is
   `atick l_top_elim (atime_of c' δ) = atime_of c' (tick (c, l) δ)`
   (`atime_of_external`). *)
| Cbstep_app_External :
  forall Rs {A' f f' c' l l' xs ρ' β' xs' e vs ρ'' i r I},
    M.get f ρ = Some (CTag A' c' l' (CVfun f' β' ρ' xs' e)) ->
    c <> c' ->

    (* callee side: the closure has escaped and is eliminated by the context
       (the caller side, `(l_top_intro, l)`, is checked by `CbstepF_Step`) *)
    (AVfun l' f' β' xs' e \in ai_esc A') ->
    ((l', l_top_elim) \in ai_int A') ->

    (* caller side: the arguments escape to the callee's unit *)
    get_list xs ρ = Some vs ->
    Forall (cescaped c') vs ->

    (* callee side: the (unknown) arguments flow to the parameters, bound
       together with the closure itself in the entry context *)
    let δ' := (atick l_top_elim (atime_of c' δ)) in
    let β'' := (abenv_set_list xs' δ' (abenv_set f' δ' β')) in

    set_lists xs' vs (M.set f' (CTag A' c' l' (CVfun f' β' ρ' xs' e)) ρ') = Some ρ'' ->
    approx_env (occurs_free e) A' β'' ρ'' ->

    (* the body is validated against the callee's own analysis result, in the
       entry context, and returns into `ai_ret A' (l', entry context)` *)
    cbstep_fuel A' c' true (tick (c, l) δ) β'' ρ'' e i (ai_ret A' (kalloc l' β' δ')) r I ->

    cbstep A c bdr δ β ρ (Eapp f l xs) i Rs r (((c', l'), (c, l)) |: I)

(* Internal call: dynamic counterpart of the known-callee branch of
   `Acheck_app`.  The callee wears the caller's color, so it belongs to the
   same unit and is validated against the same analysis result `A`.  The body
   is entered in the context `tpush l (atime_of c δ) = atime_of c ((c, l) :: δ)`
   (`atime_of_internal`), as in `Acheck_app`. *)
| Cbstep_app_Internal :
  forall Rs { f f' l l' xs ρ' β' xs' e vs ρ'' i r I},
    M.get f ρ = Some (CTag A c l' (CVfun f' β' ρ' xs' e)) ->

    (* the callee is recorded at its entry context, and that entry context is
       recorded for its body (`Acheck_app`, known-callee branch) *)
    let δ' := (atick l (atime_of c δ)) in
    (AVfun l' f' β' xs' e \in ai_str A (alloc f' δ')) ->
    (δ' \in ai_ctx A l') ->

    (* the arguments flow to the parameters, bound in the entry context *)
    get_list xs ρ = Some vs ->
    let β'' := (abenv_set_list xs' δ' (abenv_set f' δ' β')) in
    Forall2 (fun x' v => cbinding A c β'' x' v) xs' vs ->

    (* the body returns into `ai_ret A (l', tpush l (atime_of c δ))`, keyed by
       the context the body is *entered* in, not the caller's context `δ`:
       - the body is checked statically once per entry context `δ'`, against
         `ai_ret A (l', δ')` (`Acheck_fun`), and the caller reads its result
         from `ai_ret A (l', tpush l δ)` (`Acheck_app`), so the dynamic check
         has to use the same key;
       - keying by the caller's context `δ` would merge the returns of every
         call to `l'` made from `δ`, whatever site it is made at, which is
         exactly the precision call strings are meant to keep apart;
       - the context at the point of return carries nothing new: in a
         big-step semantics, control is back in the caller at `δ`. *)
    set_lists xs' vs (M.set f' (CTag A c l' (CVfun f' β' ρ' xs' e)) ρ') = Some ρ'' ->
    cbstep_fuel A c false (tick (c, l) δ) β'' ρ'' e i (ai_ret A (kalloc l' β' δ')) r I ->

    cbstep A c bdr δ β ρ (Eapp f l xs) i Rs r (((c, l'), (c, l)) |: I)

(* Foreign call binding its result: the call is validated as in
   `Cbstep_app_External`; its result is bound at `x`, in the caller's current
   abstract context, and the continuation runs under the caller's unit. *)
| Cbstep_letapp_External_Res :
  forall {A' x f f' c' l l' xs k ρ' β' xs' e vs ρ'' i i' v Rs r I1 I2},
    M.get f ρ = Some (CTag A' c' l' (CVfun f' β' ρ' xs' e)) ->
    c <> c' ->
    (AVfun l' f' β' xs' e \in ai_esc A') ->
    ((l', l_top_elim) \in ai_int A') ->
    get_list xs ρ = Some vs ->
    Forall (cescaped c') vs ->

    (* the callee is entered in the context the unit `c'` sees a foreign
       call in (`atime_of_external`) *)
    let δ' := atick l_top_elim (atime_of c' δ) in
    let β'' := (abenv_set_list xs' δ' (abenv_set f' δ' β')) in
    set_lists xs' vs (M.set f' (CTag A' c' l' (CVfun f' β' ρ' xs' e)) ρ') = Some ρ'' ->
    approx_env (occurs_free e) A' β'' ρ'' ->
    cbstep_fuel A' c' true (tick (c, l) δ) β'' ρ'' e i (ai_ret A' (kalloc l' β' δ')) (CRes v) I1 ->

    (* the result is bound at `x` *)
    cescaped c v ->
    cstored A c (alloc x (atime_of c δ)) v ->
    cbstep_fuel A c bdr δ (abenv_set x (atime_of c δ) β) (M.set x v ρ) k i' Rs r I2 ->

    cbstep A c bdr δ β ρ (Eletapp x f l xs k) (i + i') Rs r ((((c', l'), (c, l)) |: I1) :|: I2)

| Cbstep_letapp_External_OOT :
  forall {A' x f f' c' l l' xs k ρ' β' xs' e vs ρ'' i Rs I},
    M.get f ρ = Some (CTag A' c' l' (CVfun f' β' ρ' xs' e)) ->
    c <> c' ->
    (AVfun l' f' β' xs' e \in ai_esc A') ->
    ((l', l_top_elim) \in ai_int A') ->
    get_list xs ρ = Some vs ->
    Forall (cescaped c') vs ->
    let δ' := atick l_top_elim (atime_of c' δ) in
    let β'' := (abenv_set_list xs' δ' (abenv_set f' δ' β')) in
    set_lists xs' vs (M.set f' (CTag A' c' l' (CVfun f' β' ρ' xs' e)) ρ') = Some ρ'' ->
    approx_env (occurs_free e) A' β'' ρ'' ->
    cbstep_fuel A' c' true (tick (c, l) δ) β'' ρ'' e i (ai_ret A' (kalloc l' β' δ')) COOT I ->
    cbstep A c bdr δ β ρ (Eletapp x f l xs k) i Rs COOT (((c', l'), (c, l)) |: I)

(* Internal call binding its result: as `Cbstep_app_Internal`, followed by
   the continuation. *)
| Cbstep_letapp_Internal_Res :
  forall {x f f' l l' xs k ρ' β' xs' e vs ρ'' i i' v Rs r I1 I2},
    M.get f ρ = Some (CTag A c l' (CVfun f' β' ρ' xs' e)) ->
    let δ' := atick l (atime_of c δ) in
    (AVfun l' f' β' xs' e \in ai_str A (alloc f' δ')) ->
    (δ' \in ai_ctx A l') ->
    get_list xs ρ = Some vs ->
    let β'' := (abenv_set_list xs' δ' (abenv_set f' δ' β')) in
    Forall2 (fun x' v => cbinding A c β'' x' v) xs' vs ->
    set_lists xs' vs (M.set f' (CTag A c l' (CVfun f' β' ρ' xs' e)) ρ') = Some ρ'' ->
    cbstep_fuel A c false (tick (c, l) δ) β'' ρ'' e i (ai_ret A (kalloc l' β' δ')) (CRes v) I1 ->

    (* the result is bound at `x` *)
    cescaped c v ->
    cstored A c (alloc x (atime_of c δ)) v ->
    cbstep_fuel A c bdr δ (abenv_set x (atime_of c δ) β) (M.set x v ρ) k i' Rs r I2 ->

    cbstep A c bdr δ β ρ (Eletapp x f l xs k) (i + i') Rs r ((((c, l'), (c, l)) |: I1) :|: I2)

| Cbstep_letapp_Internal_OOT :
  forall {x f f' l l' xs k ρ' β' xs' e vs ρ'' i Rs I},
    M.get f ρ = Some (CTag A c l' (CVfun f' β' ρ' xs' e)) ->
    let δ' := atick l (atime_of c δ) in
    (AVfun l' f' β' xs' e \in ai_str A (alloc f' δ')) ->
    (δ' \in ai_ctx A l') ->
    get_list xs ρ = Some vs ->
    let β'' := (abenv_set_list xs' δ' (abenv_set f' δ' β')) in
    Forall2 (fun x' v => cbinding A c β'' x' v) xs' vs ->
    set_lists xs' vs (M.set f' (CTag A c l' (CVfun f' β' ρ' xs' e)) ρ') = Some ρ'' ->
    cbstep_fuel A c false (tick (c, l) δ) β'' ρ'' e i (ai_ret A (kalloc l' β' δ')) COOT I ->
    cbstep A c bdr δ β ρ (Eletapp x f l xs k) i Rs COOT (((c, l'), (c, l)) |: I)

(* Constructor: dynamic counterpart of `Acheck_constr`.  The constructor
   records the addresses of its fields, and `x` is bound in the current
   abstract context, as for `Cbstep_fun`. *)
| Cbstep_constr :
  forall {x l t ys k as_ vs i Rs r I},
    get_list ys β = Some as_ ->
    get_list ys ρ = Some vs ->
    (AVconstr l t as_ \in ai_str A (alloc x (atime_of c δ))) ->
    cbstep_fuel A c bdr δ (abenv_set x (atime_of c δ) β)
      (M.set x (CTag A c l (CVconstr t as_ vs)) ρ) k i Rs r I ->
    cbstep A c bdr δ β ρ (Econstr x l t ys k) i Rs r I

(* Projection: eliminates the constructor held in `y`.  If the constructor is
   foreign, it is validated from the side of its own unit (`A'`) as well: it
   has escaped and is eliminated by the context.  The projected field is bound
   at `x` in the current abstract context. *)
| Cbstep_proj :
  forall {A' c' x l l' n y t as_ vs v k i Rs r I},
    M.get y ρ = Some (CTag A' c' l' (CVconstr t as_ vs)) ->
    nth_error vs n = Some v ->
    (c' <> c -> (AVconstr l' t as_ \in ai_esc A') /\ ((l', l_top_elim) \in ai_int A')) ->
    cescaped c v ->
    cstored A c (alloc x (atime_of c δ)) v ->
    cbstep_fuel A c bdr δ (abenv_set x (atime_of c δ) β) (M.set x v ρ) k i Rs r I ->
    cbstep A c bdr δ β ρ (Eproj x l n y k) i Rs r (((c', l'), (c, l)) |: I)

(* Case analysis: eliminates the constructor held in `x`, validated as for
   `Cbstep_proj`. *)
| Cbstep_case :
  forall {A' c' x l l' cl t as_ vs e i Rs r I},
    M.get x ρ = Some (CTag A' c' l' (CVconstr t as_ vs)) ->
    find_tag cl t e ->
    (c' <> c -> (AVconstr l' t as_ \in ai_esc A') /\ ((l', l_top_elim) \in ai_int A')) ->
    cbstep_fuel A c bdr δ β ρ e i Rs r I ->
    cbstep A c bdr δ β ρ (Ecase x l cl) i Rs r (((c', l'), (c, l)) |: I)

with cbstep_fuel (A : analysis_result) (c : color) (bdr : bool) (δ : time) (β : abenv) (ρ : cenv)
  : exp -> fuel -> avals -> cres -> interactions -> Prop :=
| CbstepF_OOT :
  forall {e Rs},
    cbstep_fuel A c bdr δ β ρ e 0 Rs COOT (Empty_set _)

| CbstepF_Step :
  forall {e i Rs r I},
    cbstep A c bdr δ β ρ e i Rs r I ->

    (* Approximations of outputs are valid if the input environments are properly approximated. *)
    approx_res Rs r ->
    approx_int c (ai_int A) I ->

    (* Coloring invariants are valid if the input environments are valid. *)
    cresult c A Rs r ->
    (if bdr then cboundary_res r else True) ->

    cbstep_fuel A c bdr δ β ρ e (S i) Rs r I.

Hint Constructors cbstep : core.
Hint Constructors cbstep_fuel : core.

Scheme cbstep_ind' := Minimality for cbstep Sort Prop
with cbstep_fuel_ind' := Minimality for cbstep_fuel Sort Prop.


(* Inversion Lemmas for the Checking Semantics *)
(* Note this is for an agent *)
Section CbstepInversion.

  Lemma cbstep_fuel_inv {A c bdr δ β ρ e j Rs r I} :
    cbstep_fuel A c bdr δ β ρ e j Rs r I ->
    (j = 0 /\ r = COOT /\ I = Empty_set _) \/
      (exists j',
          j = S j' /\
            cbstep A c bdr δ β ρ e j' Rs r I /\
            approx_res Rs r /\
            approx_int c (ai_int A) I /\
            cresult c A Rs r /\
            (if bdr then cboundary_res r else True)).
  Proof.
    intros H; inv H.
    - left; split; [reflexivity | split; reflexivity].
    - right; eexists; split; [reflexivity |].
      split; [assumption | split; [assumption | split; [assumption | split; assumption]]].
  Qed.

  (* A call binding a returned value.  Both kinds of call enter the body at
     `atime_of c' (tick (c, l) δ)`, the callee's abstraction of the extended
     call string (`atime_of_internal`, `atime_of_external`):
     - internal: the callee wears the caller's color, its parameters are bound
       as the caller sees them, and its body runs off the boundary;
     - foreign: the callee has escaped and is eliminated by the context, the
       arguments have escaped, and its body runs at the boundary.
     The result is bound at `x` in the caller's current context. *)
  Lemma cbstep_letapp_Res_inv {A c bdr δ β ρ x f l xs k j Rs v I} :
    cbstep A c bdr δ β ρ (Eletapp x f l xs k) j Rs (CRes v) I ->
    exists A' c' l' f' β' ρ' xs' e vs ρ'' j1 j2 v' I1 I2 bdr',
      M.get f ρ = Some (CTag A' c' l' (CVfun f' β' ρ' xs' e)) /\
        get_list xs ρ = Some vs /\
        set_lists xs' vs (M.set f' (CTag A' c' l' (CVfun f' β' ρ' xs' e)) ρ') = Some ρ'' /\
        j = j1 + j2 /\
        I = ((((c', l'), (c, l)) |: I1) :|: I2) /\
        cbstep_fuel A' c' bdr' (tick (c, l) δ)
          (abenv_set_list xs' (atime_of c' (tick (c, l) δ))
             (abenv_set f' (atime_of c' (tick (c, l) δ)) β'))
          ρ'' e j1 (ai_ret A' (kalloc l' β' (atime_of c' (tick (c, l) δ)))) (CRes v') I1 /\
        ((c' = c /\
            (AVfun l' f' β' xs' e \in ai_str A' (alloc f' (atime_of c' (tick (c, l) δ)))) /\
            (atime_of c' (tick (c, l) δ) \in ai_ctx A' l') /\
            Forall2 (fun x' v => cbinding A c
                       (abenv_set_list xs' (atime_of c' (tick (c, l) δ))
                          (abenv_set f' (atime_of c' (tick (c, l) δ)) β')) x' v) xs' vs /\
            bdr' = false) \/
           (c <> c' /\
              (AVfun l' f' β' xs' e \in ai_esc A') /\
              ((l', l_top_elim) \in ai_int A') /\
              Forall (cescaped c') vs /\
              approx_env (occurs_free e) A'
                (abenv_set_list xs' (atime_of c' (tick (c, l) δ))
                   (abenv_set f' (atime_of c' (tick (c, l) δ)) β'))
                ρ'' /\
              bdr' = true)) /\
        cescaped c v' /\
        cstored A c (alloc x (atime_of c δ)) v' /\
        cbstep_fuel A c bdr δ (abenv_set x (atime_of c δ) β) (M.set x v' ρ) k j2 Rs (CRes v) I2.
  Proof.
    intros H; inv H; zsubst.
    - (* Cbstep_letapp_External_Res *)
      match goal with
      | [Hn : c <> ?c1 |- _] => rewrite <- (atime_of_external c1 c l δ Hn) in *
      end.
      do 16 eexists.
      split; [eassumption |].
      split; [eassumption |].
      split; [eassumption |].
      split; [reflexivity |].
      split; [reflexivity |].
      split; [eassumption |].
      split.
      { right.
        split; [eassumption |].
        split; [eassumption |].
        split; [eassumption |].
        split; [eassumption |].
        split; [eassumption | reflexivity]. }
      split; [eassumption | split; eassumption].
    - (* Cbstep_letapp_Internal_Res *)
      rewrite <- (atime_of_internal c l δ) in *.
      do 16 eexists.
      split; [eassumption |].
      split; [eassumption |].
      split; [eassumption |].
      split; [reflexivity |].
      split; [reflexivity |].
      split; [eassumption |].
      split; [left; split; [reflexivity | split; [eassumption | split; [eassumption | split; [eassumption | reflexivity]]]] |].
      split; [eassumption | split; eassumption].
  Qed.

  (* A tail call returning a value: internal or foreign, as for
     `cbstep_letapp_Res_inv`, and the body returns the result itself. *)
  Lemma cbstep_app_Res_inv {A c bdr δ β ρ f l xs j Rs v I} :
    cbstep A c bdr δ β ρ (Eapp f l xs) j Rs (CRes v) I ->
    exists A' c' l' f' β' ρ' xs' e vs ρ'' I1 bdr',
      M.get f ρ = Some (CTag A' c' l' (CVfun f' β' ρ' xs' e)) /\
        get_list xs ρ = Some vs /\
        set_lists xs' vs (M.set f' (CTag A' c' l' (CVfun f' β' ρ' xs' e)) ρ') = Some ρ'' /\
        I = (((c', l'), (c, l)) |: I1) /\
        cbstep_fuel A' c' bdr' (tick (c, l) δ)
          (abenv_set_list xs' (atime_of c' (tick (c, l) δ))
             (abenv_set f' (atime_of c' (tick (c, l) δ)) β'))
          ρ'' e j (ai_ret A' (kalloc l' β' (atime_of c' (tick (c, l) δ)))) (CRes v) I1 /\
        ((c' = c /\
            (AVfun l' f' β' xs' e \in ai_str A' (alloc f' (atime_of c' (tick (c, l) δ)))) /\
            (atime_of c' (tick (c, l) δ) \in ai_ctx A' l') /\
            Forall2 (fun x' v => cbinding A c
                       (abenv_set_list xs' (atime_of c' (tick (c, l) δ))
                          (abenv_set f' (atime_of c' (tick (c, l) δ)) β')) x' v) xs' vs /\
            bdr' = false) \/
           (c <> c' /\
              (AVfun l' f' β' xs' e \in ai_esc A') /\
              ((l', l_top_elim) \in ai_int A') /\
              Forall (cescaped c') vs /\
              approx_env (occurs_free e) A'
                (abenv_set_list xs' (atime_of c' (tick (c, l) δ))
                   (abenv_set f' (atime_of c' (tick (c, l) δ)) β'))
                ρ'' /\
              bdr' = true)).
  Proof.
    intros H; inv H; zsubst.
    - (* Cbstep_app_External *)
      match goal with
      | [Hn : c <> ?c1 |- _] => rewrite <- (atime_of_external c1 c l δ Hn) in *
      end.
      do 12 eexists.
      split; [eassumption |].
      split; [eassumption |].
      split; [eassumption |].
      split; [reflexivity |].
      split; [eassumption |].
      right.
      split; [eassumption |].
      split; [eassumption |].
      split; [eassumption |].
      split; [eassumption |].
      split; [eassumption | reflexivity].
    - (* Cbstep_app_Internal *)
      rewrite <- (atime_of_internal c l δ) in *.
      do 12 eexists.
      split; [eassumption |].
      split; [eassumption |].
      split; [eassumption |].
      split; [reflexivity |].
      split; [eassumption |].
      left; split; [reflexivity | split; [eassumption | split; [eassumption | split; [eassumption | reflexivity]]]].
  Qed.

  Lemma cbstep_constr_inv {A c bdr δ β ρ x l t ys k j Rs r I} :
    cbstep A c bdr δ β ρ (Econstr x l t ys k) j Rs r I ->
    exists as_ vs,
      get_list ys β = Some as_ /\
        get_list ys ρ = Some vs /\
        (AVconstr l t as_ \in ai_str A (alloc x (atime_of c δ))) /\
        cbstep_fuel A c bdr δ (abenv_set x (atime_of c δ) β)
          (M.set x (CTag A c l (CVconstr t as_ vs)) ρ) k j Rs r I.
  Proof.
    intros H; inv H.
    do 2 eexists; split; [eassumption | split; [eassumption | split; eassumption]].
  Qed.

  Lemma cbstep_proj_inv {A c bdr δ β ρ x l n y k j Rs r I} :
    cbstep A c bdr δ β ρ (Eproj x l n y k) j Rs r I ->
    exists A' c' l' t as_ vs v I',
      M.get y ρ = Some (CTag A' c' l' (CVconstr t as_ vs)) /\
        nth_error vs n = Some v /\
        (c' <> c -> (AVconstr l' t as_ \in ai_esc A') /\ ((l', l_top_elim) \in ai_int A')) /\
        cescaped c v /\
        cstored A c (alloc x (atime_of c δ)) v /\
        cbstep_fuel A c bdr δ (abenv_set x (atime_of c δ) β) (M.set x v ρ) k j Rs r I' /\
        I = (((c', l'), (c, l)) |: I').
  Proof.
    intros H; inv H.
    do 8 eexists.
    split; [eassumption |].
    split; [eassumption |].
    split; [eassumption |].
    split; [eassumption |].
    split; [eassumption |].
    split; [eassumption | reflexivity].
  Qed.

  Lemma cbstep_case_inv {A c bdr δ β ρ x l cl j Rs r I} :
    cbstep A c bdr δ β ρ (Ecase x l cl) j Rs r I ->
    exists A' c' l' t as_ vs e I',
      M.get x ρ = Some (CTag A' c' l' (CVconstr t as_ vs)) /\
        find_tag cl t e /\
        (c' <> c -> (AVconstr l' t as_ \in ai_esc A') /\ ((l', l_top_elim) \in ai_int A')) /\
        cbstep_fuel A c bdr δ β ρ e j Rs r I' /\
        I = (((c', l'), (c, l)) |: I').
  Proof.
    intros H; inv H.
    do 8 eexists.
    split; [eassumption |].
    split; [eassumption |].
    split; [eassumption |].
    split; [eassumption | reflexivity].
  Qed.

End CbstepInversion.

Lemma cbstep_deterministic_aux v v' {A I I' c bdr δ β ρ e i i' Rs r r'}:
  cbstep A c bdr δ β ρ e i Rs r I ->
  cbstep A c bdr δ β ρ e i' Rs r' I' ->
  r = CRes v ->
  r' = CRes v' ->
  (v = v' /\ i = i' /\ I <--> I').
Proof.
  intros H.
  generalize dependent v'.
  generalize dependent r'.
  generalize dependent i'.
  generalize dependent v.
  generalize dependent I'.
  induction H using cbstep_ind' with (P := fun A c bdr δ β ρ e i Rs r I =>
                                             forall I' v i' r' v',
                                               cbstep A c bdr δ β ρ e i' Rs r' I' ->
                                               r = CRes v -> r' = CRes v' ->
                                               v = v' /\ i = i' /\ I <--> I')
                                     (P0 := fun A c bdr δ β ρ e i Rs r I =>
                                              forall I' v i' r' v',
                                                cbstep_fuel A c bdr δ β ρ e i' Rs r' I' ->
                                                r = CRes v -> r' = CRes v' ->
                                                v = v' /\ i = i' /\ I <--> I');
    intros; subst; zsubst.
  - (* Cbstep_ret *)
    inv H0; inv H1; invc; fcrush.
  - (* Cbstep_fun *)
    inv H1.
    edestruct IHcbstep; eauto; subst.
  - (* Cbstep_app_External *)
    match goal with
    | [Hn : c <> ?c1 |- _] => rewrite <- (atime_of_external c1 c l δ Hn) in *
    end.
    match goal with
    | [Hc : cbstep _ _ _ _ _ _ (Eapp _ _ _) _ _ _ _ |- _] =>
        apply cbstep_app_Res_inv in Hc;
        destruct Hc as (A2 & c2 & l2 & f2 & β2 & ρ2 & xs2 & e2 & vs2 & ρ2' & I1' & bdr2 &
                          Hget2 & Hgl2 & Hset2 & HI2 & Hbody2 & Hdis)
    end.
    invc.
    destruct Hdis as [(Heq & _) | (_ & _ & _ & _ & _ & Hbdr2)]; [exfalso; congruence |].
    subst.
    pose proof (IHcbstep _ _ _ _ _ Hbody2 eq_refl eq_refl) as [Heqv [Heqi HeqI]].
    refine (conj Heqv (conj Heqi _)).
    apply Same_set_Union_compat; [split; intros z Hz; exact Hz | exact HeqI].
  - (* Cbstep_app_Internal *)
    rewrite <- (atime_of_internal c l δ) in *.
    match goal with
    | [Hc : cbstep _ _ _ _ _ _ (Eapp _ _ _) _ _ _ _ |- _] =>
        apply cbstep_app_Res_inv in Hc;
        destruct Hc as (A2 & c2 & l2 & f2 & β2 & ρ2 & xs2 & e2 & vs2 & ρ2' & I1' & bdr2 &
                          Hget2 & Hgl2 & Hset2 & HI2 & Hbody2 & Hdis)
    end.
    invc.
    destruct Hdis as [(_ & _ & _ & _ & Hbdr2) | (Hneq & _)]; [| exfalso; congruence].
    subst.
    pose proof (IHcbstep _ _ _ _ _ Hbody2 eq_refl eq_refl) as [Heqv [Heqi HeqI]].
    refine (conj Heqv (conj Heqi _)).
    apply Same_set_Union_compat; [split; intros z Hz; exact Hz | exact HeqI].
  - (* Cbstep_letapp_External_Res *)
    match goal with
    | [Hn : c <> ?c1 |- _] => rewrite <- (atime_of_external c1 c l δ Hn) in *
    end.
    match goal with
    | [Hc : cbstep _ _ _ _ _ _ (Eletapp _ _ _ _ _) _ _ _ _ |- _] =>
        apply cbstep_letapp_Res_inv in Hc;
        destruct Hc as (A2 & c2 & l2 & f2 & β2 & ρ2 & xs2 & e2 & vs2 & ρ2' & j1 & j2 & v2 & I1' & I2' & bdr2 &
                          Hget2 & Hgl2 & Hset2 & Hj2 & HI2 & Hbody2 & Hdis & Hesc2 & Hst2 & Hk2)
    end.
    invc.
    destruct Hdis as [(Heq & _) | (_ & _ & _ & _ & _ & Hbdr2)]; [exfalso; congruence |].
    subst.
    pose proof (IHcbstep _ _ _ _ _ Hbody2 eq_refl eq_refl) as [Heqv [Heqi HeqI]]; subst.
    pose proof (IHcbstep0 _ _ _ _ _ Hk2 eq_refl eq_refl) as [Heqv0 [Heqi0 HeqI0]]; subst.
    refine (conj eq_refl (conj _ _)); [lia |].
    apply Same_set_Union_compat;
      [apply Same_set_Union_compat; [split; intros z Hz; exact Hz | exact HeqI] | exact HeqI0].
  - (* Cbstep_letapp_External_OOT *)
    congruence.
  - (* Cbstep_letapp_Internal_Res *)
    rewrite <- (atime_of_internal c l δ) in *.
    match goal with
    | [Hc : cbstep _ _ _ _ _ _ (Eletapp _ _ _ _ _) _ _ _ _ |- _] =>
        apply cbstep_letapp_Res_inv in Hc;
        destruct Hc as (A2 & c2 & l2 & f2 & β2 & ρ2 & xs2 & e2 & vs2 & ρ2' & j1 & j2 & v2 & I1' & I2' & bdr2 &
                          Hget2 & Hgl2 & Hset2 & Hj2 & HI2 & Hbody2 & Hdis & Hesc2 & Hst2 & Hk2)
    end.
    invc.
    destruct Hdis as [(_ & _ & _ & _ & Hbdr2) | (Hneq & _)]; [| exfalso; congruence].
    subst.
    pose proof (IHcbstep _ _ _ _ _ Hbody2 eq_refl eq_refl) as [Heqv [Heqi HeqI]]; subst.
    pose proof (IHcbstep0 _ _ _ _ _ Hk2 eq_refl eq_refl) as [Heqv0 [Heqi0 HeqI0]]; subst.
    refine (conj eq_refl (conj _ _)); [lia |].
    apply Same_set_Union_compat;
      [apply Same_set_Union_compat; [split; intros z Hz; exact Hz | exact HeqI] | exact HeqI0].
  - (* Cbstep_letapp_Internal_OOT *)
    congruence.
  - (* Cbstep_constr *)
    match goal with
    | [Hc : cbstep _ _ _ _ _ _ (Econstr _ _ _ _ _) _ _ _ _ |- _] =>
        apply cbstep_constr_inv in Hc;
        destruct Hc as (as2 & vs2 & Hga2 & Hgv2 & Hin2 & Hk2)
    end.
    invc.
    exact (IHcbstep _ _ _ _ _ Hk2 eq_refl eq_refl).
  - (* Cbstep_proj *)
    match goal with
    | [Hc : cbstep _ _ _ _ _ _ (Eproj _ _ _ _ _) _ _ _ _ |- _] =>
        apply cbstep_proj_inv in Hc;
        destruct Hc as (A2 & c2 & l2 & t2 & as2 & vs2 & v2 & I2' & Hget2 & Hnth2 & Hfor2 & Hesc2 & Hst2 & Hk2 & HI2)
    end.
    invc.
    subst.
    pose proof (IHcbstep _ _ _ _ _ Hk2 eq_refl eq_refl) as [Heqv [Heqi HeqI]].
    refine (conj Heqv (conj Heqi _)).
    apply Same_set_Union_compat; [split; intros z Hz; exact Hz | exact HeqI].
  - (* Cbstep_case *)
    match goal with
    | [Hc : cbstep _ _ _ _ _ _ (Ecase _ _ _) _ _ _ _ |- _] =>
        apply cbstep_case_inv in Hc;
        destruct Hc as (A2 & c2 & l2 & t2 & as2 & vs2 & e2 & I2' & Hget2 & Hft2 & Hfor2 & Hk2 & HI2)
    end.
    invc.
    match goal with
    | [H1 : find_tag ?cl ?t _, H2 : find_tag ?cl ?t _ |- _] =>
        pose proof (find_tag_deterministic H1 H2) as Heqe; subst
    end.
    subst.
    pose proof (IHcbstep _ _ _ _ _ Hk2 eq_refl eq_refl) as [Heqv [Heqi HeqI]].
    refine (conj Heqv (conj Heqi _)).
    apply Same_set_Union_compat; [split; intros z Hz; exact Hz | exact HeqI].
  - (* CbstepF_OOT *)
    fcrush.
  - (* CbstepF_Step *)
    match goal with
    | [Hf : cbstep_fuel _ _ _ _ _ _ _ _ _ _ _ |- _] =>
        apply cbstep_fuel_inv in Hf;
        destruct Hf as [(_ & Hr & _) | (j' & Hj & Hc & _)]; [congruence |]
    end.
    pose proof (IHcbstep _ _ _ _ _ Hc eq_refl eq_refl) as [Heqv [Heqi HeqI]].
    refine (conj Heqv (conj _ HeqI)); lia.
Qed.

Lemma cbstep_fuel_deterministic_aux v v' {A I I' c bdr δ β ρ e i i' Rs r r'}:
  cbstep_fuel A c bdr δ β ρ e i Rs r I ->
  cbstep_fuel A c bdr δ β ρ e i' Rs r' I' ->
  r = CRes v ->
  r' = CRes v' ->
  (v = v' /\ i = i' /\ I <--> I').
Proof.
  intros Hstep Hstep' Heqr Heqr'; subst.
  inv Hstep; inv Hstep'.
  match goal with
  | [Hcb : cbstep _ _ _ _ _ _ _ _ _ (CRes v) _,
     Hcb' : cbstep _ _ _ _ _ _ _ _ _ (CRes v') _ |- _] =>
      edestruct (cbstep_deterministic_aux v v' Hcb Hcb') as [Heqv [Heqi HeqI]];
      subst; eauto
  end.
Qed.

Theorem cbstep_deterministic v v' {A I I' c bdr δ β ρ e Rs i i'}:
  cbstep A c bdr δ β ρ e i Rs (CRes v) I ->
  cbstep A c bdr δ β ρ e i' Rs (CRes v') I' ->
  (v = v' /\ i = i' /\ I <--> I').
Proof. srun eauto using cbstep_deterministic_aux. Qed.

Theorem cbstep_fuel_deterministic v v' {A I I' c bdr δ β ρ e Rs i i'}:
  cbstep_fuel A c bdr δ β ρ e i Rs (CRes v) I ->
  cbstep_fuel A c bdr δ β ρ e i' Rs (CRes v') I' ->
  (v = v' /\ i = i' /\ I <--> I').
Proof. srun eauto using cbstep_fuel_deterministic_aux. Qed.

(* A case analysis that does not take its first branch runs as the remaining
   branches do. *)
Lemma cbstep_fuel_case_cons {A c bdr δ β ρ x l t e cl i Rs r I} :
  (forall A' as' c' l' t' vs, M.get x ρ = Some (CTag A' c' l' (CVconstr t' as' vs)) -> t <> t') ->
  cbstep_fuel A c bdr δ β ρ (Ecase x l cl) i Rs r I ->
  cbstep_fuel A c bdr δ β ρ (Ecase x l ((t, e) :: cl)) i Rs r I.
Proof.
  intros Hneq Hstep.
  inv Hstep.
  - apply CbstepF_OOT.
  - apply CbstepF_Step; try assumption.
    match goal with [Hc : cbstep _ _ _ _ _ _ (Ecase _ _ _) _ _ _ _ |- _] => inv Hc end.
    eapply Cbstep_case; eauto.
Qed.

Lemma cbstep_fuel_cboundary_res A c δ β ρ e i Rs r I :
  cbstep_fuel A c true δ β ρ e i Rs r I ->
  cboundary_res r.
Proof. intros. inv H; fcrush. Qed.

Lemma cbstep_fuel_approx_res A c bdr δ β ρ e i Rs r I :
  cbstep_fuel A c bdr δ β ρ e i Rs r I ->
  approx_res Rs r.
Proof. intros H. inv H; eauto. Qed.

Lemma cbstep_fuel_cresult A c bdr δ β ρ e i Rs r I :
  cbstep_fuel A c bdr δ β ρ e i Rs r I ->
  cresult c A Rs r.
Proof. intros Hstep. inv Hstep; [exact I | assumption]. Qed.

(* Analysis Context *)
Definition analysis_context := color -> analysis_result.

(* Every unit's analysis result must be closed under what the context may do
   with the values it hands out. *)
Definition analysis_context_escape_ok (Θ : analysis_context) : Prop :=
  forall c, escapes_ok (Θ c).

(* Well-formed Value and Environment w.r.t. an Analysis Context *)
(* Every tag occurring in a value, or in an environment, assigns to its color
   the analysis result that `Θ` prescribes for it. *)
Inductive wf_cval (Θ : analysis_context) : clval -> Prop :=
| WF_TAG :
  forall A c l v,
    Θ c = A ->
    wf_cval' Θ v ->
    wf_cval Θ (CTag A c l v)

with wf_cval' (Θ : analysis_context) : cval -> Prop :=
| WF_CVfun :
  forall f β ρ xs e,
    wf_cenv Θ ρ ->
    wf_cval' Θ (CVfun f β ρ xs e)

| WF_CVconstr_nil :
  forall t,
    wf_cval' Θ (CVconstr t [] [])

| WF_CVconstr :
  forall t v vs a as_,
    wf_cval Θ v ->
    wf_cval' Θ (CVconstr t as_ vs) ->
    wf_cval' Θ (CVconstr t (a :: as_) (v :: vs))

with wf_cenv (Θ : analysis_context) : cenv -> Prop :=
| WF_cenv :
  forall ρ,
    (forall x v, ρ ! x = Some v -> wf_cval Θ v) ->
    wf_cenv Θ ρ.

Hint Constructors wf_cval : core.
Hint Constructors wf_cval' : core.
Hint Constructors wf_cenv : core.

Scheme wf_cval_mut := Induction for wf_cval Sort Prop
with wf_cval'_mut := Induction for wf_cval' Sort Prop
with wf_cenv_mut := Induction for wf_cenv Sort Prop.

(* A result is well-formed if it is out of time, or returns a well-formed value. *)
Inductive wf_cres (Θ : analysis_context) : cres -> Prop :=
| WF_COOT :
  wf_cres Θ COOT

| WF_CRes :
  forall v,
    wf_cval Θ v ->
    wf_cres Θ (CRes v).

Hint Constructors wf_cres : core.

(* Inversion *)
Lemma wf_cval_CTag_inv {Θ A c l v} :
  wf_cval Θ (CTag A c l v) ->
  (Θ c = A) /\ wf_cval' Θ v.
Proof. intros Hwf; inv Hwf; split; eauto. Qed.

Lemma wf_cval_CVfun_inv {Θ f β ρ xs e} :
  wf_cval' Θ (CVfun f β ρ xs e) ->
  wf_cenv Θ ρ.
Proof. intros Hwf; inv Hwf; assumption. Qed.

Lemma wf_cval'_CVconstr {Θ t as_ vs} :
  Forall (wf_cval Θ) vs ->
  length as_ = length vs ->
  wf_cval' Θ (CVconstr t as_ vs).
Proof.
  intros H.
  revert as_.
  induction H; intros.
  - rewrite length_zero_iff_nil in H; subst.
    apply WF_CVconstr_nil.
  - destruct as_; simpl in *; try discriminate.
    inv H1.
    eapply WF_CVconstr; eauto.
Qed.

Lemma wf_cval'_CVconstr_inv {Θ t as_ vs} :
  wf_cval' Θ (CVconstr t as_ vs) ->
  Forall (wf_cval Θ) vs /\ length as_ = length vs.
Proof.
  revert as_.
  induction vs as [| v vs IH]; intros as_ Hwf; inv Hwf; split; fcrush.
Qed.

Lemma wf_cres_wf_cval {Θ v} :
  wf_cres Θ (CRes v) ->
  wf_cval Θ v.
Proof. intros Hwf; inv Hwf; assumption. Qed.

(* `wf_cenv` is preserved by the environment operations of the semantics *)
Lemma wf_cenv_get {Θ ρ} :
  wf_cenv Θ ρ ->
  forall x v,
    ρ ! x = Some v ->
    wf_cval Θ v.
Proof. fcrush. Qed.

Lemma wf_cenv_get_list {Θ ρ} :
  wf_cenv Θ ρ ->
  forall xs vs,
    get_list xs ρ = Some vs ->
    Forall (wf_cval Θ) vs.
Proof.
  intros Henv xs.
  induction xs as [| x xs IHxs]; simpl; intros vs Hget; fcrush.
Qed.

Lemma wf_cenv_set {Θ ρ} x v :
  wf_cenv Θ ρ ->
  wf_cval Θ v ->
  wf_cenv Θ (M.set x v ρ).
Proof.
  intros Henv Hv.
  inv Henv.
  constructor; intros y w Hget.
  destruct (M.elt_eq x y); subst.
  - rewrite M.gss in *; fcrush.
  - rewrite M.gso in *; fcrush.
Qed.

Lemma wf_cenv_set_lists {Θ} :
  forall ρ,
    wf_cenv Θ ρ ->
    forall vs xs ρ',
      Forall (wf_cval Θ) vs ->
      set_lists xs vs ρ = Some ρ' ->
      wf_cenv Θ ρ'.
Proof.
  intros ρ Henv vs.
  induction vs as [| v vs IHvs]; intros xs ρ' Hvs Hset.
  - destruct xs as [| x xs]; simpl in Hset; [| discriminate Hset].
    inv Hset; assumption.
  - destruct xs as [| x xs]; simpl in Hset; [discriminate Hset |].
    destruct (set_lists xs vs ρ) as [ρ'' |] eqn:Heqρ''; [| discriminate Hset].
    inv Hset.
    inv Hvs.
    match goal with
    | [Hv : wf_cval Θ v, Hvs' : Forall (wf_cval Θ) vs |- _] =>
        exact (wf_cenv_set x v (IHvs xs ρ'' Hvs' Heqρ'') Hv)
    end.
Qed.

(* A result returned into a return set that escapes crosses the boundary:
   - a value of the unit itself is either approximated in `Rs` by its own
     allocation site, hence in `ai_esc`, or has escaped already;
   - a foreign value has escaped from its own unit. *)
Lemma cresult_cboundary Θ c Rs r :
  wf_cres Θ r ->
  cresult c (Θ c) Rs r ->
  Rs \subset ai_esc (Θ c) ->
  cboundary_res r.
Proof.
  intros Hwf Hok Hsub.
  destruct r as [| v]; [exact I |].
  destruct v as [A' [c' l'] w].
  pose proof (wf_cval_CTag_inv (wf_cres_wf_cval Hwf)) as [HA' _].
  subst A'.
  destruct Hok as [Hesc [Hown _]].
  destruct (Nat.eq_dec c' c) as [Heq | Hneq].
  - subst c'.
    destruct (Hown eq_refl) as [Hin | [Hin _]];
      [ exact (Hsub _ Hin) | exact Hin ].
  - exact (Hesc Hneq).
Qed.

Lemma cbstep_fuel_approx_int A c bdr δ β ρ e i Rs r I :
  cbstep_fuel A c bdr δ β ρ e i Rs r I ->
  approx_int c (ai_int A) I.
Proof.
  intros H. inv H; eauto.
  eapply approx_int_empty; eauto.
Qed.


(* The callee's entry environment is well-formed, and the callee runs under
   the analysis result that `Θ` prescribes for its color. *)
Lemma wf_cenv_callee {Θ ρ f A' c' l' f' β' ρ' xs' e xs vs ρ''} :
  wf_cenv Θ ρ ->
  M.get f ρ = Some (CTag A' c' l' (CVfun f' β' ρ' xs' e)) ->
  get_list xs ρ = Some vs ->
  set_lists xs' vs (M.set f' (CTag A' c' l' (CVfun f' β' ρ' xs' e)) ρ') = Some ρ'' ->
  Θ c' = A' /\ wf_cenv Θ ρ''.
Proof.
  intros Henv Hget Hgetl Hset.
  pose proof (wf_cenv_get Henv _ _ Hget) as Hvf.
  destruct (wf_cval_CTag_inv Hvf) as [HΘ' Hvf'].
  pose proof (wf_cval_CVfun_inv Hvf') as Henv'.
  split; [exact HΘ' |].
  refine (wf_cenv_set_lists _ _ _ _ _ _ Hset);
    [ apply wf_cenv_set; [exact Henv' | exact Hvf]
    | exact (wf_cenv_get_list Henv _ _ Hgetl) ].
Qed.

(* Well-formedness does not depend on `acheck`: a foreign callee runs under its
   own analysis result, for which no `acheck` is available, so the induction
   is carried out without it. *)
Lemma cbstep_wf_cres_aux Θ :
  forall A c bdr δ β ρ e i Rs r I,
    cbstep A c bdr δ β ρ e i Rs r I ->
    Θ c = A ->
    wf_cenv Θ ρ ->
    wf_cres Θ r.
Proof.
  intros A c bdr δ β ρ e i Rs r I Hstep.
  induction Hstep using cbstep_ind' with
    (P := fun A c bdr δ β ρ e i Rs r I => Θ c = A -> wf_cenv Θ ρ -> wf_cres Θ r)
    (P0 := fun A c bdr δ β ρ e i Rs r I => Θ c = A -> wf_cenv Θ ρ -> wf_cres Θ r);
    intros HΘ Henv.
  - (* Cbstep_ret *)
    constructor.
    eapply wf_cenv_get; eauto.
  - (* Cbstep_fun: the new closure is tagged with `A = Θ c` *)
    apply IHHstep; [exact HΘ |].
    apply wf_cenv_set; [exact Henv |].
    constructor; [exact HΘ |].
    constructor; exact Henv.
  - (* Cbstep_app_External: the callee runs under its own tag `A' = Θ c'` *)
    match goal with
    | [Hget : M.get ?f ρ = Some ?vf |- _] =>
        pose proof (wf_cenv_get Henv f vf Hget) as Hvf
    end.
    destruct (wf_cval_CTag_inv Hvf) as [HΘ' Hvf'].
    pose proof (wf_cval_CVfun_inv Hvf') as Henv'.
    apply IHHstep; [exact HΘ' |].
    match goal with
    | [Hgetl : get_list _ ρ = Some _, Hset : set_lists _ _ _ = Some _ |- _] =>
        refine (wf_cenv_set_lists _ _ _ _ _ _ Hset);
        [ apply wf_cenv_set; [exact Henv' | exact Hvf]
        | exact (wf_cenv_get_list Henv _ _ Hgetl) ]
    end.
  - (* Cbstep_app_Internal: the callee runs under `A = Θ c` *)
    match goal with
    | [Hget : M.get ?f ρ = Some ?vf |- _] =>
        pose proof (wf_cenv_get Henv f vf Hget) as Hvf
    end.
    destruct (wf_cval_CTag_inv Hvf) as [HΘ' Hvf'].
    pose proof (wf_cval_CVfun_inv Hvf') as Henv'.
    apply IHHstep; [exact HΘ' |].
    match goal with
    | [Hgetl : get_list _ ρ = Some _, Hset : set_lists _ _ _ = Some _ |- _] =>
        refine (wf_cenv_set_lists _ _ _ _ _ _ Hset);
        [ apply wf_cenv_set; [exact Henv' | exact Hvf]
        | exact (wf_cenv_get_list Henv _ _ Hgetl) ]
    end.
  - (* Cbstep_letapp_External_Res: the callee runs under its own tag `A' = Θ c'`,
       then the continuation binds its (well-formed) result *)
    match goal with
    | [Hget : M.get _ ρ = Some _, Hgetl : get_list _ ρ = Some _,
       Hset : set_lists _ _ _ = Some _ |- _] =>
        destruct (wf_cenv_callee Henv Hget Hgetl Hset) as [HΘ' Henv']
    end.
    match goal with
    | [IH : _ |- _] => pose proof (IH HΘ' Henv') as Hwfv
    end.
    match goal with
    | [IH : _ |- _] => exact (IH HΘ (wf_cenv_set _ _ Henv (wf_cres_wf_cval Hwfv)))
    end.
  - (* Cbstep_letapp_External_OOT *)
    constructor.
  - (* Cbstep_letapp_Internal_Res: the callee runs under `A = Θ c` *)
    match goal with
    | [Hget : M.get _ ρ = Some _, Hgetl : get_list _ ρ = Some _,
       Hset : set_lists _ _ _ = Some _ |- _] =>
        destruct (wf_cenv_callee Henv Hget Hgetl Hset) as [HΘ' Henv']
    end.
    match goal with
    | [IH : _ |- _] => pose proof (IH HΘ' Henv') as Hwfv
    end.
    match goal with
    | [IH : _ |- _] => exact (IH HΘ (wf_cenv_set _ _ Henv (wf_cres_wf_cval Hwfv)))
    end.
  - (* Cbstep_letapp_Internal_OOT *)
    constructor.
  - (* Cbstep_constr: the new constructor is tagged with `A = Θ c` *)
    apply IHHstep; [exact HΘ |].
    apply wf_cenv_set; [exact Henv |].
    constructor; [exact HΘ |].
    apply wf_cval'_CVconstr.
    eapply wf_cenv_get_list; eauto.
    erewrite <- (get_list_length_eq ys as_); eauto.
    erewrite <- (get_list_length_eq ys vs); eauto.

  - (* Cbstep_proj: the projected field agrees with Θ *)
    apply IHHstep; [exact HΘ |].
    apply wf_cenv_set; [exact Henv |].
    match goal with
    | [Hget : M.get _ ρ = Some (CTag _ _ _ (CVconstr _ _ _)),
       Hnth : nth_error _ _ = Some _ |- _] =>
        pose proof (wf_cenv_get Henv _ _ Hget) as Hwf;
        destruct (wf_cval_CTag_inv Hwf) as [_ Hwf'];
        destruct (wf_cval'_CVconstr_inv Hwf') as [Hwf'' _];
        exact (Forall_nth_error Hnth Hwf'')
    end.
  - (* Cbstep_case *)
    apply IHHstep; [exact HΘ | exact Henv].
  - (* CbstepF_OOT *)
    constructor.
  - (* CbstepF_Step *)
    apply IHHstep; [exact HΘ | exact Henv].
Qed.

(* A returned value agrees with Θ as well. *)
Lemma cbstep_wf_cres Θ :
  forall A c bdr δ β ρ e i Rs r I,
    cbstep A c bdr δ β ρ e i Rs r I ->
    Θ c = A ->
    wf_cenv Θ ρ ->
    wf_cres Θ r.
Proof.
  intros A c bdr ρ e i Rs r I Hstep.
  eauto using cbstep_wf_cres_aux.
Qed.

Lemma cbstep_fuel_wf_cres Θ A c bdr δ β ρ e i Rs r I :
  Θ c = A ->
  wf_cenv Θ ρ ->
  cbstep_fuel A c bdr δ β ρ e i Rs r I ->
  wf_cres Θ r.
Proof.
  intros HΘ Henv Hstep.
  inv Hstep.
  - constructor.
  - eapply cbstep_wf_cres_aux; eauto.
Qed.


(* Interactions collected under a unit are approximated from the point of view
   of every *other* unit: an interaction in which another unit `c'` takes part
   is either produced by a foreign call into one of its closures, whose callee
   side is checked by `Cbstep_app_External` (resp. `Cbstep_letapp_External_*`),
   or by code of `c'` itself, which is checked by the `CbstepF_Step` of the
   nested run under `c'`.  The result is shown well-formed along the way: the
   continuation of a call binding its result runs with that result bound. *)
Lemma cbstep_wf_approx_int_handover_aux Θ :
  forall A c bdr δ β ρ e i Rs r I,
    cbstep A c bdr δ β ρ e i Rs r I ->
    Θ c = A ->
    wf_cenv Θ ρ ->
    wf_cres Θ r /\ (forall c', c' <> c -> approx_int c' (ai_int (Θ c')) I).
Proof.
  intros A c bdr δ β ρ e i Rs r I Hstep.
  induction Hstep using cbstep_ind' with
    (P := fun A c bdr δ β ρ e i Rs r I =>
            Θ c = A -> wf_cenv Θ ρ ->
            wf_cres Θ r /\ (forall c', c' <> c -> approx_int c' (ai_int (Θ c')) I))
    (P0 := fun A c bdr δ β ρ e i Rs r I =>
             Θ c = A -> wf_cenv Θ ρ ->
             wf_cres Θ r /\ (forall c', approx_int c' (ai_int (Θ c')) I));
    intros HΘ Henv.
  - (* Cbstep_ret *)
    split; [constructor; eapply wf_cenv_get; eauto | intros c' _; apply approx_int_empty].
  - (* Cbstep_fun *)
    refine (let H := IHHstep _ _ in conj (proj1 H) (fun c' _ => proj2 H c'));
      [exact HΘ |].
    apply wf_cenv_set; [exact Henv |].
    constructor; [exact HΘ |].
    constructor; exact Henv.
  - (* Cbstep_app_External: the edge is checked on the callee's side *)
    match goal with
    | [Hget : M.get _ ρ = Some _, Hgetl : get_list _ ρ = Some _,
       Hset : set_lists _ _ _ = Some _ |- _] =>
        destruct (wf_cenv_callee Henv Hget Hgetl Hset) as [HΘ' Henv']
    end.
    destruct (IHHstep HΘ' Henv') as [Hwf Hh].
    split; [exact Hwf |].
    intros c'' Hc''.
    subst.
    apply approx_int_add; [apply approx_int_singleton | exact (Hh c'')].
    + intros _ Heq; exfalso; apply Hc''; symmetry; exact Heq.
    + intros Heq _; subst c''; auto.
    + intros _ Heq; exfalso; apply Hc''; symmetry; exact Heq.
  - (* Cbstep_app_Internal: the edge does not involve other units *)
    match goal with
    | [Hget : M.get _ ρ = Some _, Hgetl : get_list _ ρ = Some _,
       Hset : set_lists _ _ _ = Some _ |- _] =>
        destruct (wf_cenv_callee Henv Hget Hgetl Hset) as [HΘ' Henv']
    end.
    destruct (IHHstep HΘ' Henv') as [Hwf Hh].
    split; [exact Hwf |].
    intros c'' Hc''.
    apply approx_int_add; [apply approx_int_singleton | exact (Hh c'')].
    + intros Heq _; exfalso; apply Hc''; symmetry; exact Heq.
    + intros Heq _; exfalso; apply Hc''; symmetry; exact Heq.
    + intros _ Heq; exfalso; apply Hc''; symmetry; exact Heq.
  - (* Cbstep_letapp_External_Res: as `Cbstep_app_External`, then the
       continuation runs with the (well-formed) result bound *)
    match goal with
    | [Hget : M.get _ ρ = Some _, Hgetl : get_list _ ρ = Some _,
       Hset : set_lists _ _ _ = Some _ |- _] =>
        destruct (wf_cenv_callee Henv Hget Hgetl Hset) as [HΘ' Henv']
    end.
    match goal with
    | [IH : _ |- _] => destruct (IH HΘ' Henv') as [Hwfv Hh1]
    end.
    match goal with
    | [IH : _ |- _] =>
        destruct (IH HΘ (wf_cenv_set _ _ Henv (wf_cres_wf_cval Hwfv))) as [Hwf Hh2]
    end.
    split; [exact Hwf |].
    intros c'' Hc''.
    subst.
    apply approx_int_union; [| exact (Hh2 c'')].
    apply approx_int_add; [apply approx_int_singleton | exact (Hh1 c'')].
    + intros _ Heq; exfalso; apply Hc''; symmetry; exact Heq.
    + intros Heq _; subst c''; auto.
    + intros _ Heq; exfalso; apply Hc''; symmetry; exact Heq.
  - (* Cbstep_letapp_External_OOT *)
    match goal with
    | [Hget : M.get _ ρ = Some _, Hgetl : get_list _ ρ = Some _,
       Hset : set_lists _ _ _ = Some _ |- _] =>
        destruct (wf_cenv_callee Henv Hget Hgetl Hset) as [HΘ' Henv']
    end.
    destruct (IHHstep HΘ' Henv') as [_ Hh].
    split; [constructor |].
    intros c'' Hc''.
    subst.
    apply approx_int_add; [apply approx_int_singleton | exact (Hh c'')].
    + intros _ Heq; exfalso; apply Hc''; symmetry; exact Heq.
    + intros Heq _; subst c''; auto.
    + intros _ Heq; exfalso; apply Hc''; symmetry; exact Heq.
  - (* Cbstep_letapp_Internal_Res: as `Cbstep_app_Internal`, then the
       continuation runs with the (well-formed) result bound *)
    match goal with
    | [Hget : M.get _ ρ = Some _, Hgetl : get_list _ ρ = Some _,
       Hset : set_lists _ _ _ = Some _ |- _] =>
        destruct (wf_cenv_callee Henv Hget Hgetl Hset) as [HΘ' Henv']
    end.
    match goal with
    | [IH : _ |- _] => destruct (IH HΘ' Henv') as [Hwfv Hh1]
    end.
    match goal with
    | [IH : _ |- _] =>
        destruct (IH HΘ (wf_cenv_set _ _ Henv (wf_cres_wf_cval Hwfv))) as [Hwf Hh2]
    end.
    split; [exact Hwf |].
    intros c'' Hc''.
    apply approx_int_union; [| exact (Hh2 c'')].
    apply approx_int_add; [apply approx_int_singleton | exact (Hh1 c'')].
    + intros Heq _; exfalso; apply Hc''; symmetry; exact Heq.
    + intros Heq _; exfalso; apply Hc''; symmetry; exact Heq.
    + intros _ Heq; exfalso; apply Hc''; symmetry; exact Heq.
  - (* Cbstep_letapp_Internal_OOT *)
    match goal with
    | [Hget : M.get _ ρ = Some _, Hgetl : get_list _ ρ = Some _,
       Hset : set_lists _ _ _ = Some _ |- _] =>
        destruct (wf_cenv_callee Henv Hget Hgetl Hset) as [HΘ' Henv']
    end.
    destruct (IHHstep HΘ' Henv') as [_ Hh].
    split; [constructor |].
    intros c'' Hc''.
    apply approx_int_add; [apply approx_int_singleton | exact (Hh c'')].
    + intros Heq _; exfalso; apply Hc''; symmetry; exact Heq.
    + intros Heq _; exfalso; apply Hc''; symmetry; exact Heq.
    + intros _ Heq; exfalso; apply Hc''; symmetry; exact Heq.
  - (* Cbstep_constr *)
    refine (let H := IHHstep _ _ in conj (proj1 H) (fun c' _ => proj2 H c'));
      [exact HΘ |].
    apply wf_cenv_set; [exact Henv |].
    constructor; [exact HΘ |].
    apply wf_cval'_CVconstr.
    eapply wf_cenv_get_list; eauto.
    erewrite <- (get_list_length_eq ys as_); eauto.
    erewrite <- (get_list_length_eq ys vs); eauto.
  - (* Cbstep_proj: the edge is checked on the side of the constructor's unit *)
    match goal with
    | [Hget : M.get _ ρ = Some (CTag ?A' ?c' ?l' (CVconstr _ _ _)),
       Hnth : nth_error _ _ = Some _,
       Hext : ?c' <> _ -> _ |- _] =>
        pose proof (wf_cenv_get Henv _ _ Hget) as Hwf;
        destruct (wf_cval_CTag_inv Hwf) as [HΘ' Hwf'];
        pose proof (Forall_nth_error Hnth (proj1 (wf_cval'_CVconstr_inv Hwf'))) as Hwfv;
        destruct (IHHstep HΘ (wf_cenv_set _ _ Henv Hwfv)) as [Hwfr Hh];
        split; [exact Hwfr |];
        intros c'' Hc'';
        apply approx_int_add;
        [ apply approx_int_singleton;
          [ intros _ Heq; exfalso; apply Hc''; symmetry; exact Heq
          | intros Heq _; subst c''; rewrite HΘ'; exact (proj2 (Hext Hc''))
          | intros _ Heq; exfalso; apply Hc''; symmetry; exact Heq ]
        | exact (Hh c'') ]
    end.
  - (* Cbstep_case: the edge is checked on the side of the constructor's unit *)
    match goal with
    | [Hget : M.get _ ρ = Some (CTag ?A' ?c' ?l' (CVconstr _ _ _)),
       Hext : ?c' <> _ -> _ |- _] =>
        pose proof (wf_cenv_get Henv _ _ Hget) as Hwf;
        destruct (wf_cval_CTag_inv Hwf) as [HΘ' _];
        destruct (IHHstep HΘ Henv) as [Hwfr Hh];
        split; [exact Hwfr |];
        intros c'' Hc'';
        apply approx_int_add;
        [ apply approx_int_singleton;
          [ intros _ Heq; exfalso; apply Hc''; symmetry; exact Heq
          | intros Heq _; subst c''; rewrite HΘ'; exact (proj2 (Hext Hc''))
          | intros _ Heq; exfalso; apply Hc''; symmetry; exact Heq ]
        | exact (Hh c'') ]
    end.
  - (* CbstepF_OOT *)
    split; [constructor | intros c'; apply approx_int_empty].
  - (* CbstepF_Step: the unit itself checks its own view *)
    destruct (IHHstep HΘ Henv) as [Hwf Hh].
    split; [exact Hwf |].
    intros c'.
    destruct (Nat.eq_dec c' c) as [Heq | Hneq].
    + subst c'; rewrite HΘ; assumption.
    + exact (Hh c' Hneq).
Qed.

Lemma cbstep_approx_int_handover_aux Θ :
  forall A c bdr δ β ρ e i Rs r I,
    cbstep A c bdr δ β ρ e i Rs r I ->
    Θ c = A ->
    wf_cenv Θ ρ ->
    forall c', c' <> c -> approx_int c' (ai_int (Θ c')) I.
Proof.
  intros A c bdr δ β ρ e i Rs r I Hstep HΘ Henv.
  exact (proj2 (cbstep_wf_approx_int_handover_aux Θ A c bdr δ β ρ e i Rs r I Hstep HΘ Henv)).
Qed.

Lemma cbstep_fuel_approx_int_handover Θ A c bdr δ β ρ e i Rs r I :
  Θ c = A ->
  wf_cenv Θ ρ ->
  cbstep_fuel A c bdr δ β ρ e i Rs r I ->
  forall c', approx_int c' (ai_int (Θ c')) I.
Proof.
  intros HΘ Henv Hstep c'.
  destruct Hstep as [e' Rs' | e' i' Rs' r' I' Hcb _ Hint].
  - apply approx_int_empty.
  - destruct (Nat.eq_dec c' c) as [Heq | Hneq].
    + fcrush.
    + eapply cbstep_approx_int_handover_aux; eauto.
Qed.

End AAM.

(* --------------------------------------------------------------- *)
(* Instances                                                         *)
(* --------------------------------------------------------------- *)

(* 0CFA: one context, one address per variable, one return set per lambda.
   (The constructor domain is the field-sensitive one above, so this is
   slightly more precise than SimpleCFA.v on projections.)  The abstraction
   forgets time entirely, so no concrete time needs to be kept either. *)
Module ZeroCFAParams <: AAM_PARAMS.
  Definition atime := unit.
  Definition addr := var.
  Definition kaddr := label.
  Definition alloc (x : var) (_ : atime) : addr := x.
  Definition abenv := M.t addr.
  Definition atick (_ : label) (_ : atime) : atime := tt.
  Definition kalloc (l : label) (_ : abenv) (_ : atime) : kaddr := l.
  Definition time := unit.
  Definition tick (_ : clabel) (_ : time) : time := tt.
  Definition atime_of (_ : color) (_ : time) : atime := tt.
  Lemma atime_of_tick c cl δ :
    atime_of c (tick cl δ) = atick (aclabel_of c cl) (atime_of c δ).
  Proof. reflexivity. Qed.
  Definition approx_time (_ : color) (_ : atime) (_ : time) : Prop := True.
  Lemma approx_time_tick c δ_hat δ l cl :
    approx_clabel c l cl -> approx_time c δ_hat δ ->
    approx_time c (atick l δ_hat) (tick cl δ).
  Proof. intros; exact I. Qed.
  Lemma approx_time_atime_of c δ : approx_time c (atime_of c δ) δ.
  Proof. exact I. Qed.
  Definition atime0 : atime := tt.
  Definition time0 : time := tt.
  Lemma approx_time0 c : approx_time c atime0 time0.
  Proof. exact I. Qed.
End ZeroCFAParams.

(* kCFA, as in kCFA.v: the context is the truncated call string, a variable
   bound in [δ] lives at [(x, δ)], and returns are keyed by [(l, δ')].
   Concrete time is the full, untruncated call string ([calls] in kCFA.v),
   and its abstraction ([acalls_of] in kCFA.v) keeps its [k] most recent call
   sites, as seen from the unit. *)
Module Type KPARAM.
  Parameter k : nat.
End KPARAM.

(* kCFA's call-string machinery, and the facts about it.  After this, nothing
   mentions [firstn k] directly. *)
Module KCalls (Import K : KPARAM).

  (* Keep the [k] most recent elements. *)
  Definition truncate {A : Type} (xs : list A) : list A := firstn k xs.

  Definition push {A : Type} (x : A) (xs : list A) : list A := x :: xs.

  (* Push, then truncate. *)
  Definition tpush {A : Type} (x : A) (xs : list A) : list A := truncate (push x xs).

  (* Abstract call strings, and concrete (untruncated) ones. *)
  Definition acalls := list label.
  Definition calls := list clabel.

  (* The abstract call string of a concrete one, as seen from the unit
     wearing color [c]. *)
  Definition acalls_of (c : color) (cs : calls) : acalls :=
    truncate (map (aclabel_of c) cs).

  (* [approx_calls c δ_hat cs]: [δ_hat] approximates, site by site, the [k]
     most recent call sites of [cs]. *)
  Definition approx_calls (c : color) (δ_hat : acalls) (cs : calls) : Prop :=
    Forall2 (approx_clabel c) δ_hat (truncate cs).

  Lemma approx_calls_nil c :
    approx_calls c [] [].
  Proof. unfold approx_calls, truncate; rewrite firstn_nil; constructor. Qed.

  (* Abstracting commutes with pushing a call site. *)
  Lemma acalls_of_tick c cl cs :
    acalls_of c (cl :: cs) = tpush (aclabel_of c cl) (acalls_of c cs).
  Proof. apply firstn_map_cons. Qed.

  (* A call made at a site approximated by [l] extends the call string. *)
  Lemma approx_calls_tick c δ_hat cs l cl :
    approx_clabel c l cl ->
    approx_calls c δ_hat cs ->
    approx_calls c (tpush l δ_hat) (cl :: cs).
  Proof.
    unfold approx_calls, tpush, push, truncate; intros Hl H.
    revert H; destruct k as [| n]; intros H; simpl.
    - constructor.
    - constructor; [exact Hl |].
      pose proof (Forall2_firstn _ n _ _ H) as H'.
      rewrite firstn_firstn, Nat.min_l in H' by lia.
      exact H'.
  Qed.

  (* [acalls_of] computes the abstract call string that [approx_calls]
     relates. *)
  Lemma approx_calls_acalls_of c cs :
    approx_calls c (acalls_of c cs) cs.
  Proof.
    unfold approx_calls, acalls_of; apply Forall2_firstn.
    induction cs as [| cl cs IH]; simpl; constructor; auto using aclabel_of_approx.
  Qed.

End KCalls.

(* kCFA, as in kCFA.v: the context is the truncated call string, a variable
   bound in [δ] lives at [(x, δ)], and returns are keyed by [(l, δ')].
   Concrete time is the full, untruncated call string ([calls] in kCFA.v),
   and its abstraction ([acalls_of] in kCFA.v) keeps its [k] most recent call
   sites, as seen from the unit. *)
Module KCFAParams (Import K : KPARAM) <: AAM_PARAMS.
  Include KCalls K.
  Definition atime := acalls.
  Definition addr := (var * atime)%type.
  Definition kaddr := (label * atime)%type.
  Definition alloc (x : var) (δ : atime) : addr := (x, δ).
  Definition abenv := M.t addr.
  Definition atick (l : label) (δ : atime) : atime := tpush l δ.
  Definition kalloc (l : label) (_ : abenv) (δ' : atime) : kaddr := (l, δ').
  Definition time := calls.
  Definition tick (cl : clabel) (δ : time) : time := cl :: δ.
  Definition atime_of (c : color) (δ : time) : atime := acalls_of c δ.
  Lemma atime_of_tick c cl δ :
    atime_of c (tick cl δ) = atick (aclabel_of c cl) (atime_of c δ).
  Proof. apply acalls_of_tick. Qed.
  Definition approx_time (c : color) (δ_hat : atime) (δ : time) : Prop :=
    approx_calls c δ_hat δ.
  Lemma approx_time_tick c δ_hat δ l cl :
    approx_clabel c l cl -> approx_time c δ_hat δ ->
    approx_time c (atick l δ_hat) (tick cl δ).
  Proof. apply approx_calls_tick. Qed.
  Lemma approx_time_atime_of c δ : approx_time c (atime_of c δ) δ.
  Proof. apply approx_calls_acalls_of. Qed.
  Definition atime0 : atime := [].
  Definition time0 : time := [].
  Lemma approx_time0 c : approx_time c atime0 time0.
  Proof. apply approx_calls_nil. Qed.
End KCFAParams.

(* kCFA with "pushdown for free" continuation addresses (Gilray et al.,
   POPL'16): the return set is keyed by the full entry configuration
   (callee, closure environment, entry context), so two closures of the same
   lambda entered in the same context no longer share a return set. *)
Module KCFAP4FParams (Import K : KPARAM) <: AAM_PARAMS.
  Include KCalls K.
  Definition atime := acalls.
  Definition addr := (var * atime)%type.
  Definition abenv := M.t addr.
  Definition kaddr := (label * abenv * atime)%type.
  Definition alloc (x : var) (δ : atime) : addr := (x, δ).
  Definition atick (l : label) (δ : atime) : atime := tpush l δ.
  Definition kalloc (l : label) (β : abenv) (δ' : atime) : kaddr := (l, β, δ').
  Definition time := calls.
  Definition tick (cl : clabel) (δ : time) : time := cl :: δ.
  Definition atime_of (c : color) (δ : time) : atime := acalls_of c δ.
  Lemma atime_of_tick c cl δ :
    atime_of c (tick cl δ) = atick (aclabel_of c cl) (atime_of c δ).
  Proof. apply acalls_of_tick. Qed.
  Definition approx_time (c : color) (δ_hat : atime) (δ : time) : Prop :=
    approx_calls c δ_hat δ.
  Lemma approx_time_tick c δ_hat δ l cl :
    approx_clabel c l cl -> approx_time c δ_hat δ ->
    approx_time c (atick l δ_hat) (tick cl δ).
  Proof. apply approx_calls_tick. Qed.
  Lemma approx_time_atime_of c δ : approx_time c (atime_of c δ) δ.
  Proof. apply approx_calls_acalls_of. Qed.
  Definition atime0 : atime := [].
  Definition time0 : time := [].
  Lemma approx_time0 c : approx_time c atime0 time0.
  Proof. apply approx_calls_nil. Qed.
End KCFAP4FParams.
