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

Definition cstored_env (A : analysis_result) (c : color) (Γ : vars) (β : abenv) (ρ : cenv) : Prop :=
  forall x v a,
    (x \in Γ) ->
    ρ ! x = Some v ->
    abenv_get β x = Some a ->
    cstored A c a v.

Lemma cstored_env_subset {A c Γ Γ' β ρ} :
  cstored_env A c Γ β ρ ->
  Γ' \subset Γ ->
  cstored_env A c Γ' β ρ.
Proof. unfold cstored_env; eauto. Qed.

Lemma cstored_env_set {A c Γ β ρ} x δ v :
  cstored_env A c Γ β ρ ->
  cstored A c (alloc x δ) v ->
  cstored_env A c (x |: Γ) (abenv_set x δ β) (M.set x v ρ).
Proof.
  unfold cstored_env.
  intros Hex Hv y w a Hy Hget Ha.
  destruct (M.elt_eq x y); subst.
  - rewrite M.gss in Hget; inv Hget.
    rewrite abenv_get_set_eq in Ha; inv Ha; exact Hv.
  - rewrite M.gso in Hget by congruence.
    rewrite abenv_get_set_neq in Ha by congruence.
    inv Hy; [inv H; contradiction | eauto].
Qed.

Lemma cstored_env_get {A c Γ β ρ} x v a :
  cstored_env A c Γ β ρ ->
  (x \in Γ) ->
  ρ ! x = Some v ->
  abenv_get β x = Some a ->
  cstored A c a v.
Proof. unfold cstored_env; eauto. Qed.

(* The address of [x] is in the value set [aeval] reads. *)
Lemma ai_str_subset_aeval A β x a :
  abenv_get β x = Some a ->
  ai_str A a \subset aeval A β x.
Proof. intros Ha av Hav; exists a; split; [exact Ha | exact Hav]. Qed.

Lemma cstored_env_get_list {A c Γ β ρ} :
  cstored_env A c Γ β ρ ->
  forall xs vs,
    FromList xs \subset Γ ->
    Forall (fun x => exists a, abenv_get β x = Some a) xs ->
    get_list xs ρ = Some vs ->
    Forall2 (fun x v => exists a, abenv_get β x = Some a /\ cstored A c a v) xs vs.
Proof.
  intros Hloc xs.
  induction xs as [| x xs IHxs]; simpl; intros vs Hxs Hb Hget.
  - inv Hget; constructor.
  - destruct (M.get x ρ) as [v |] eqn:Hx; [| discriminate Hget].
    destruct (get_list xs ρ) as [vs' |] eqn:Hxs'; [| discriminate Hget].
    inv Hget.
    destruct (Forall_inv Hb) as [a Ha].
    pose proof (Forall_inv_tail Hb) as Hb'.
    constructor.
    + exists a; split; [exact Ha |].
      eapply cstored_env_get; eauto.
      apply Hxs; left; reflexivity.
    + eapply IHxs; eauto.
      intros y Hy; apply Hxs; right; exact Hy.
Qed.

Lemma cstored_env_set_lists {A c Γ β ρ} :
  cstored_env A c Γ β ρ ->
  forall xs vs δ ρ',
    Forall2 (fun x v => cstored A c (alloc x δ) v) xs vs ->
    set_lists xs vs ρ = Some ρ' ->
    cstored_env A c (FromList xs :|: Γ) (abenv_set_list xs δ β) ρ'.
Proof.
  intros Hloc xs.
  induction xs as [| x xs IHxs]; intros vs δ ρ' Hall Hset; simpl in Hset.
  - destruct vs as [| v vs]; [| discriminate Hset].
    inv Hset.
    eapply cstored_env_subset; [exact Hloc |].
    intros y Hy; inv Hy; [inv H | exact H].
  - destruct vs as [| v vs]; [discriminate Hset |].
    destruct (set_lists xs vs ρ) as [ρ'' |] eqn:Heq; [| discriminate Hset].
    inv Hset.
    inv Hall.
    apply (cstored_env_subset (Γ := x |: (FromList xs :|: Γ))).
    + apply cstored_env_set; [eapply IHxs; eauto | eassumption].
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
Lemma cstored_aeval_subset_list {A c β xs as' vs} :
  Forall2 (fun x v => exists a, abenv_get β x = Some a /\ cstored A c a v) xs vs ->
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
  Forall2 (fun y v => exists a, abenv_get β y = Some a /\ cstored A c a v) ys vs ->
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
