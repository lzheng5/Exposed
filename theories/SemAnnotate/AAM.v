From Coq Require Import ZArith.ZArith Sets.Ensembles Lists.List.
From compcert.lib Require Export Maps.
From CertiCoq.LambdaANF Require Import Ensembles_util map_util set_util List_util tactics.
From CertiCoq.Libraries Require Import maps_util.
Import ListNotations.
Require Import Lia.
From Hammer Require Import Hammer Tactics Reflect.

From Common Require Import Util Prim.
From SemAnnotate Require Import LabeledANF CFABase CFAProp.

(* AAM with Store Widening *)

(* --------------------------------------------------------------- *)
(* The knobs of the abstract machine                                 *)
(* --------------------------------------------------------------- *)

(* Following "Abstracting Abstract Machines", an analysis is fixed by:
     - [atime] : abstract time (the context a piece of code runs in);
     - [addr]  : abstract value addresses, and [alloc] choosing one for a
                 variable bound in a given context;
     - [atick] : the context a callee is entered in;
     - [kaddr] : abstract continuation addresses, and [kalloc] choosing one
                 for the entry of a callee;
     - [time], [tick] : concrete time and how a call advances it;
     - [atime_of] : the abstraction of concrete time, which must commute with
                 ticking ([atime_of_tick]) and send the initial concrete time
                 to the initial abstract time ([atime_of_time0]).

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
   finiteness, hence computability, of the analysis). Primitive operators and
   their abstract domain are supplied independently by [PRIM_PARAMS]. *)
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

  (* The initial concrete time abstracts to the initial abstract time, from
     the view of every unit. *)
  Axiom atime_of_time0 :
    forall c, atime_of c time0 = atime0.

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

(* Primitive abstraction is independent of time and allocation. [None] in
   an abstract operand list is an unknown value of any shape, not just an
   unknown base value. *)
Definition approx_pshape {B V} (approx_pval : B -> V -> Prop)
    (a : option (pshape B)) (s : pshape V) : Prop :=
  match a, s with
  | None, _ => True
  | Some (SBase b), SBase n => approx_pval b n
  | Some (SConstr t k), SConstr t' k' => t = t' /\ k = k'
  | Some (SFun k), SFun k' => k = k'
  | _, _ => False
  end.

Definition approx_pout {B V F} (approx_pval : B -> V -> Prop)
    (a : pout B F) (o : pout V F) : Prop :=
  match a, o with
  | PBase b, PBase n => approx_pval b n
  | PArg j, PArg j' => j = j'
  | PErr f, PErr f' => f = f'
  | PConstr0 t, PConstr0 t' => t = t'
  | _, _ => False
  end.

Module Type PRIM_PARAMS.
  Parameter signature : PrimSig.
  #[local] Existing Instance signature.
  Parameter semantics : @PrimSem signature.
  #[local] Existing Instance semantics.

  Parameter apval : Type.
  Parameter aptop : apval.
  Parameter approx_pval : apval -> pval -> Prop.
  Axiom approx_pval_top : forall n, approx_pval aptop n.

  (* Return an abstract base value, a nullary constructor tag, an operand
     index, or an error. Keeping operand indices lets the framework preserve
     the full abstract value and its label without exposing closures. *)
  Parameter apsem : prim -> list (option (pshape apval)) -> Ensemble (pout apval perr).

  Axiom apsem_sound :
    forall p avs vs,
      Forall2 (approx_pshape approx_pval) avs vs ->
      exists o, (o \in apsem p avs) /\ approx_pout approx_pval o (psem p vs).

End PRIM_PARAMS.

Module AAM (Import P : AAM_PARAMS) (Import Q : PRIM_PARAMS).

#[local] Existing Instance Q.signature.
#[local] Existing Instance Q.semantics.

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

(* Every variable of [xs] is bound at [alloc x δ] by [abenv_set_list xs δ]. *)
Lemma abenv_get_set_list_in x xs δ β :
  In x xs ->
  abenv_get (abenv_set_list xs δ β) x = Some (alloc x δ).
Proof.
  induction xs as [| y xs IH]; intros Hin; [contradiction |].
  change (abenv_set_list (y :: xs) δ β) with (abenv_set y δ (abenv_set_list xs δ β)).
  destruct (M.elt_eq y x) as [-> | Hneq].
  - apply abenv_get_set_eq.
  - rewrite abenv_get_set_neq by exact Hneq.
    apply IH; destruct Hin as [-> | Hin]; [contradiction | exact Hin].
Qed.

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
     - a base value is an introduction label and an element of [apval];
     - [AVtop] is the single abstract value standing for everything unknown.
       Its introduction label is [l_top_intro]. *)
Inductive aval : Type :=
| AVtop : aval
| AVfun : label -> var -> abenv -> list var -> exp -> aval
| AVconstr : label -> ctor_tag -> list addr -> aval
| AVbase : label -> apval -> aval.

Definition avals := Ensemble aval.

Definition label_of (av : aval) : label :=
  match av with
  | AVtop => l_top_intro
  | AVfun l _ _ _ _ => l
  | AVconstr l _ _ => l
  | AVbase l _ => l
  end.

Definition ashape (av : aval) : option (pshape apval) :=
  match av with
  | AVtop => None
  | AVfun _ _ _ xs _ => Some (SFun (length xs))
  | AVconstr _ t as_ => Some (SConstr t (length as_))
  | AVbase _ b => Some (SBase b)
  end.

Definition afailures := Ensemble (label * perr)%type.

(* Lift outcomes back to tagged abstract values. An error is recorded at
   the elimination site; fresh results get the introduction label. Nullary
   constructors have no field addresses. *)
Definition aprim (li le : label) (p : prim) (avs : list aval) : avals * afailures :=
  let outs := apsem p (map ashape avs) in
  (fun av =>
     (exists b, av = AVbase li b /\ (PBase b \in outs)) \/
     (exists j, nth_error avs j = Some av /\ (PArg j \in outs)) \/
     (exists t, av = AVconstr li t [] /\ (PConstr0 t \in outs)),
   fun err => exists fl, err = (le, fl) /\ (PErr fl \in outs)).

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
      ai_int : ainteractions;  (* statically predicted interactions          *)
      ai_err : afailures       (* errors raised at sites of this unit        *)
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

(* Primitives can consume any kind of value. An unknown operand may also
   stand for one of this component's escaped values. *)
Definition aelim_prim_int (A : analysis_result) (β : abenv) (y : var) (l : label) : Prop :=
  (forall av, (av \in aeval A β y) -> ((label_of av, l) \in ai_int A)) /\
  ((AVtop \in aeval A β y) ->
   forall av, (av \in ai_esc A) -> ((label_of av, l) \in ai_int A)).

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
    acheck A δ β (Ecase x l ((t, e) :: cl)) R

| Acheck_prim :
  forall {δ β x li le p ys k R},
    Forall (fun y => aelim_prim_int A β y le) ys ->
    (forall avs, Forall2 (fun y av => av \in aeval A β y) ys avs ->
      let '(vs, errs) := aprim li le p avs in
      vs \subset ai_str A (alloc x δ) /\ errs \subset ai_err A) ->
    acheck A δ (abenv_set x δ β) k R ->
    acheck A δ β (Eprim x li le p ys k) R.

Hint Constructors acheck : core.

Lemma acheck_prim_inv {A δ β x li le p ys k R} :
  acheck A δ β (Eprim x li le p ys k) R ->
  Forall (fun y => aelim_prim_int A β y le) ys /\
  (forall avs, Forall2 (fun y av => av \in aeval A β y) ys avs ->
    fst (aprim li le p avs) \subset ai_str A (alloc x δ) /\
    snd (aprim li le p avs) \subset ai_err A) /\
  acheck A δ (abenv_set x δ β) k R.
Proof. intros H; inv H; simpl in *; auto. Qed.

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
| CVconstr : ctor_tag -> list addr -> list (ctag cval) -> cval
| CVbase : pval -> cval.

Hint Constructors cval : core.

Definition clval := ctag cval.

Definition CTag A c l cv := CTAG cval A (c, l) cv.

(* [avs] represents the value at its own introduction site. For bases a
   witness may use any sound refinement, so widening a base does not require
   the analysis to also store an exact or canonical abstract value. *)
Definition aval_of (l : label) (v : cval) (avs : avals) : Prop :=
  match v with
  | CVfun f β _ xs e => AVfun l f β xs e \in avs
  | CVconstr t as_ _ => AVconstr l t as_ \in avs
  | CVbase n => exists b, (AVbase l b \in avs) /\ approx_pval b n
  end.

Lemma aval_of_subset l v avs avs' :
  aval_of l v avs -> avs \subset avs' -> aval_of l v avs'.
Proof.
  destruct v; simpl; intros H Hsub; try (apply Hsub; exact H).
  destruct H as [b [Hin Happrox]]; exists b; auto.
Qed.

Definition cshape (v : clval) : pshape pval :=
  match v with
  | CTAG _ _ _ (CVfun _ _ _ xs _) => SFun (length xs)
  | CTAG _ _ _ (CVconstr t _ vs) => SConstr t (length vs)
  | CTAG _ _ _ (CVbase n) => SBase n
  end.

(* Same operator semantics as LabeledANF, lifting the result into the
   colored semantics. In particular PArg retains the operand's full tag. *)
Definition cpstep (A : analysis_result) (c : color) (li : label)
    (p : prim) (vs : list clval) : option (clval + perr) :=
  match psem p (map cshape vs) with
  | PBase n => Some (inl (CTag A c li (CVbase n)))
  | PArg j => option_map inl (nth_error vs j)
  | PErr fl => Some (inr fl)
  | PConstr0 t => Some (inl (CTag A c li (CVconstr t [] [])))
  end.

(* Environment *)
Definition cenv := M.t clval.

(* Result *)
Inductive cres : Type :=
| COOT
| CRes : clval -> cres
| CErr : clabel -> perr -> cres.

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

| Approx_CVbase :
  forall A l b n,
    approx_pval b n ->
    approx_val' A (AVbase l b) (CVbase n)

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

(* Only returned values are constrained by [R]. Error predictions are
   checked separately in [cresult], never in a value store. *)
Inductive approx_res : avals -> cres -> Prop :=
| Approx_OOT :
  forall R,
    approx_res R COOT

| Approx_res :
  forall R av v,
    (av \in R) ->
    approx_val av v ->
    approx_res R (CRes v)

| Approx_err :
  forall R site fl,
    approx_res R (CErr site fl).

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
  | CTAG _ A' (c', l) w => c' <> c -> aval_of l w (ai_esc A')
  end.

Lemma cescaped_defining A c l v :
  cescaped c (CTag A c l v).
Proof.
  unfold cescaped; destruct v; simpl;
    intros Hneq; exfalso; apply Hneq; reflexivity.
Qed.

Lemma cpstep_cescaped {A c li p vs v} :
  Forall (cescaped c) vs ->
  cpstep A c li p vs = Some (inl v) ->
  cescaped c v.
Proof.
  intros Hvs Hp; unfold cpstep in Hp.
  destruct (psem p (map cshape vs)) as [n | j | fl | t].
  - inversion Hp; apply cescaped_defining.
  - destruct (nth_error vs j) as [v'|] eqn:Hnth; inversion Hp; subst.
    exact (Forall_nth_error Hnth Hvs).
  - discriminate.
  - inversion Hp; apply cescaped_defining.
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
Definition cflows (A : analysis_result) (c : color) (avs : avals) (v : clval) : Prop :=
  match v with
  | CTAG _ _ (c', l) w =>
      (c' = c -> (* c is the defining unit *)
       aval_of l w avs \/ (* internal value *)
         (aval_of l w (ai_esc A) /\ (AVtop \in avs))) /\ (* unknown value *)
        (c' <> c -> AVtop \in avs) (* c is not the defining unit *)
  end.

Lemma cflows_subset {A c avs avs' v} :
  cflows A c avs v ->
  avs \subset avs' ->
  cflows A c avs' v.
Proof.
  intros Hb Hsub.
  destruct v as [A' [c' l'] w]; unfold cflows in *.
  destruct Hb as [Hown Hforeign].
  split.
  - intros Heq.
    destruct (Hown Heq) as [Hin | [Hesc Htop]].
    + left; eapply aval_of_subset; eauto.
    + right; split; [exact Hesc | apply Hsub; exact Htop].
  - intros Hneq; apply Hsub; exact (Hforeign Hneq).
Qed.

(* Invariants for Variable Binding *)
(* `cflows` specialised to the value set stored at address `a`. *)
Definition cstored (A : analysis_result) (c : color) (a : addr) (v : clval) : Prop :=
  cflows A c (ai_str A a) v.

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

(* Values bound to the parameters [xs] in [abenv_set_list xs0 δ β], with
   [xs ⊆ xs0], are stored at [alloc x δ]. *)
Lemma cbinding_set_list_cstored {A c δ β xs0} :
  forall xs vs,
    Forall2 (cbinding A c (abenv_set_list xs0 δ β)) xs vs ->
    (forall x, In x xs -> In x xs0) ->
    Forall2 (fun x v => cstored A c (alloc x δ) v) xs vs.
Proof.
  intros xs vs H.
  induction H as [| x v xs vs Hx _ IH]; intros Hin; constructor.
  - destruct Hx as [a [Ha Hst]].
    rewrite (abenv_get_set_list_in x xs0 δ β (Hin x (in_eq x xs))) in Ha.
    inv Ha; exact Hst.
  - apply IH; intros y Hy; apply Hin; apply in_cons; exact Hy.
Qed.

(* A value of the unit itself is stored at `a` as soon as its own allocation
   site is in the value set of `a`. *)
Lemma cstored_self {A c a l w} :
  aval_of l w (ai_str A a) ->
  cstored A c a (CTag A c l w).
Proof.
  intros H; unfold cstored, cflows, CTag; simpl.
  split; [intros _; left; exact H | intros Hneq; exfalso; apply Hneq; reflexivity].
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

(* The arguments [vs] are bound at the variables [xs] of the caller, and the
   value set of each [x] flows into the parameter [x'] stored at
   [alloc x' δ].  Then the arguments are bound at the parameters [xs'] of the
   callee, in any scope that binds [xs'] in [δ] (e.g. the callee's entry
   scope [abenv_set_list xs' δ _]). *)
Lemma cbinding_aeval_subset_list {A c β δ xs xs' vs} L β0 :
  Forall2 (cbinding A c β) xs vs ->
  Forall2 (fun x x' => aeval A β x \subset ai_str A (alloc x' δ)) xs xs' ->
  (forall x', List.In x' xs' -> List.In x' L) ->
  Forall2 (cbinding A c (abenv_set_list L δ β0)) xs' vs.
Proof.
  intros Hb.
  revert xs'.
  induction Hb as [| x v xs vs Hx Hb IH]; intros xs' Hsub Hin;
    inversion Hsub as [| ? x' ? xs'' Hs Hsub']; subst.
  - constructor.
  - constructor.
    + exists (alloc x' δ); split.
      * apply abenv_get_set_list_in; apply Hin; left; reflexivity.
      * destruct Hx as [a [Ha Hst]].
        eapply cstored_subset; [exact Hst |].
        eapply Included_trans; [apply ai_str_subset_aeval; exact Ha | exact Hs].
    + apply IH; [exact Hsub' | intros y Hy; apply Hin; right; exact Hy].
Qed.

Lemma cstored_cflows {A c a v} :
  cstored A c a v ->
  cflows A c (ai_str A a) v.
Proof. intros H; exact H. Qed.

Lemma cflows_cstored {A c a v} :
  cflows A c (ai_str A a) v ->
  cstored A c a v.
Proof. intros H; exact H. Qed.

Lemma cbinding_cflows {c A x β v} :
  cbinding A c β x v ->
  cflows A c (aeval A β x) v.
Proof.
  unfold cbinding. intros [a [Ha Hstr]].
  eapply cstored_cflows in Hstr.
  eapply cflows_subset; eauto.
  eapply ai_str_subset_aeval; eauto.
Qed.

Lemma cflows_fields {A c as_ vs avs} :
  Forall2 (cstored A c) as_ vs ->
  Forall (fun a => ai_str A a \subset avs) as_ ->
  Forall (cflows A c avs) vs.
Proof.
  intros H; induction H as [| a v as_ vs Hv Hvs IH]; intros Hsub; constructor.
  - eapply cflows_subset; [eapply cstored_cflows; exact Hv | exact (Forall_inv Hsub)].
  - exact (IH (Forall_inv_tail Hsub)).
Qed.

Lemma cflows_fields_aeval {A c β ys vs avs} :
  Forall2 (cbinding A c β) ys vs ->
  Forall (fun y => aeval A β y \subset avs) ys ->
  Forall (cflows A c avs) vs.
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
  | CRes v => cescaped c v /\ cflows A c Rs v
  | CErr (c', le) fl => c' = c -> (le, fl) \in ai_err A
  end.

Lemma cresult_subset {c A Rs Rs' r} :
  cresult c A Rs r ->
  Rs \subset Rs' ->
  cresult c A Rs' r.
Proof.
  intros Hok Hsub.
  destruct r as [| v | [c' le] fl]; simpl in *; try exact Hok.
  destruct Hok as [Hesc Hfl]; split; [exact Hesc | eapply cflows_subset; eauto].
Qed.

(* A value that crosses the program boundary: a value that has escaped
   from its unit with its own allocation site. *)
Definition cboundary (cv : clval) : Prop :=
  match cv with
  | CTAG _ A (_, l) w => aval_of l w (ai_esc A)
  end.

(* A result that crosses the program boundary. *)
Definition cboundary_res (r : cres) : Prop :=
  match r with
  | COOT => True
  | CRes v => cboundary v
  | CErr _ _ => True
  end.

(* Every operand is eliminated at [le], including when the primitive
   raises an error. For a foreign operand the defining unit must also
   predict the escape and the elimination by its context. *)
Definition prim_int (c : color) (le : label) (vs : list clval) : interactions :=
  fun edge => exists A site v,
    List.In (CTAG cval A site v) vs /\ edge = (site, (c, le)).

Definition cpval (c : color) (v : clval) : Prop :=
  match v with
  | CTAG _ A (c', l) w =>
      c' <> c -> aval_of l w (ai_esc A) /\ ((l, l_top_elim) \in ai_int A)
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
    Forall2 (cbinding A c β'') xs' vs ->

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
    Forall2 (cbinding A c β'') xs' vs ->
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
    Forall2 (cbinding A c β'') xs' vs ->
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

| Cbstep_prim :
  forall {x li le p ys k vs v i Rs r I},
    get_list ys ρ = Some vs ->
    Forall (cpval c) vs ->
    cpstep A c li p vs = Some (inl v) ->
    cescaped c v ->
    cstored A c (alloc x (atime_of c δ)) v ->
    cbstep_fuel A c bdr δ (abenv_set x (atime_of c δ) β) (M.set x v ρ) k i Rs r I ->
    cbstep A c bdr δ β ρ (Eprim x li le p ys k) i Rs r (prim_int c le vs :|: I)

| Cbstep_prim_err :
  forall {x li le p ys k vs fl Rs},
    get_list ys ρ = Some vs ->
    Forall (cpval c) vs ->
    cpstep A c li p vs = Some (inr fl) ->
    ((le, fl) \in ai_err A) ->
    cbstep A c bdr δ β ρ (Eprim x li le p ys k) 0 Rs (CErr (c, le) fl) (prim_int c le vs)

(* A non-tail call propagates the callee's error, including its original
   color and site, without running the continuation. *)
| Cbstep_letapp_External_Err :
  forall {A' x f f' c' l l' xs k ρ' β' xs' e vs ρ'' i Rs I site fl},
    M.get f ρ = Some (CTag A' c' l' (CVfun f' β' ρ' xs' e)) ->
    c <> c' ->
    (AVfun l' f' β' xs' e \in ai_esc A') ->
    ((l', l_top_elim) \in ai_int A') ->
    get_list xs ρ = Some vs ->
    Forall (cescaped c') vs ->
    let δ' := atick l_top_elim (atime_of c' δ) in
    let β'' := abenv_set_list xs' δ' (abenv_set f' δ' β') in
    set_lists xs' vs (M.set f' (CTag A' c' l' (CVfun f' β' ρ' xs' e)) ρ') = Some ρ'' ->
    approx_env (occurs_free e) A' β'' ρ'' ->
    cbstep_fuel A' c' true (tick (c, l) δ) β'' ρ'' e i (ai_ret A' (kalloc l' β' δ')) (CErr site fl) I ->
    cbstep A c bdr δ β ρ (Eletapp x f l xs k) i Rs (CErr site fl) (((c', l'), (c, l)) |: I)

| Cbstep_letapp_Internal_Err :
  forall {x f f' l l' xs k ρ' β' xs' e vs ρ'' i Rs I site fl},
    M.get f ρ = Some (CTag A c l' (CVfun f' β' ρ' xs' e)) ->
    let δ' := atick l (atime_of c δ) in
    (AVfun l' f' β' xs' e \in ai_str A (alloc f' δ')) ->
    (δ' \in ai_ctx A l') ->
    get_list xs ρ = Some vs ->
    let β'' := abenv_set_list xs' δ' (abenv_set f' δ' β') in
    Forall2 (cbinding A c β'') xs' vs ->
    set_lists xs' vs (M.set f' (CTag A c l' (CVfun f' β' ρ' xs' e)) ρ') = Some ρ'' ->
    cbstep_fuel A c false (tick (c, l) δ) β'' ρ'' e i (ai_ret A (kalloc l' β' δ')) (CErr site fl) I ->
    cbstep A c bdr δ β ρ (Eletapp x f l xs k) i Rs (CErr site fl) (((c, l'), (c, l)) |: I)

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
(* Note this is for an agent to use *)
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
  - (* Cbstep_prim *)
    match goal with
    | [Hc : cbstep _ _ _ _ _ _ (Eprim _ _ _ _ _ _) _ _ (CRes _) _ |- _] => inv Hc
    end.
    all: invc.
    all: try solve [congruence].
    match goal with
    | [Hk : cbstep_fuel _ _ _ _ _ _ _ _ _ (CRes v') _ |- _] =>
      destruct (IHcbstep _ _ _ _ _ Hk eq_refl eq_refl) as [Hv [Hi HI]]
    end.
    refine (conj Hv (conj Hi _)).
    apply Same_set_Union_compat; [split; intros z Hz; exact Hz | exact HI].
  - (* Cbstep_prim_err *) discriminate.
  - (* Cbstep_letapp_External_Err *) discriminate.
  - (* Cbstep_letapp_Internal_Err *) discriminate.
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

| WF_CVbase :
  forall n, wf_cval' Θ (CVbase n)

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

(* An error is validated against the analysis of its original site, even
   after it has propagated across a component boundary. *)
Inductive wf_cres (Θ : analysis_context) : cres -> Prop :=
| WF_COOT :
  wf_cres Θ COOT

| WF_CRes :
  forall v,
    wf_cval Θ v ->
    wf_cres Θ (CRes v)

| WF_CErr :
  forall c le fl,
    ((le, fl) \in ai_err (Θ c)) ->
    wf_cres Θ (CErr (c, le) fl).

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

Lemma aval_of_witness {Θ A c l w avs} :
  wf_cval' Θ w ->
  aval_of l w avs ->
  exists av,
    (av \in avs) /\ label_of av = l /\
    approx_pshape approx_pval (ashape av) (cshape (CTag A c l w)) /\
    (forall T, (av \in T) -> aval_of l w T).
Proof.
  intros Hwf Hin; destruct w as [f β ρ xs e | t as_ vs | n]; simpl in Hin.
  - exists (AVfun l f β xs e); simpl; auto.
  - exists (AVconstr l t as_); simpl.
    pose proof (proj2 (wf_cval'_CVconstr_inv Hwf)) as Hlen.
    auto.
  - destruct Hin as [b [Hb Happrox]].
    exists (AVbase l b); simpl; repeat split; auto.
    intros T HT; exists b; auto.
Qed.

(* [prim_arg A c av v]: the abstract operand [av] stands for the concrete
   operand [v].

   Its shape approximates [v]'s (all [apsem] sees), and for any
   abstract set [R] containing [av], [v] flows in [R]. [R] is meant to be the
   primitive's return set: if the primitive returns this operand unchanged
   ([PArg j]), [av] is in [R], so the concrete result [v] flows in [R].
   [R] is quantified because the return set is not known when the operand
   witnesses are chosen. *)
Definition prim_arg A c (av : aval) (v : clval) : Prop :=
  approx_pshape approx_pval (ashape av) (cshape v) /\
  forall R, (av \in R) -> cflows A c R v.

Lemma cflows_prim_arg {Θ A c avs v} :
  wf_cval Θ v ->
  cflows A c avs v ->
  exists av, (av \in avs) /\ prim_arg A c av v.
Proof.
  destruct v as [A' [c' l] w]; intros Hwf [Hown Hforeign].
  destruct (Nat.eq_dec c' c) as [-> | Hneq].
  - destruct (Hown eq_refl) as [Hlocal | [Hesc Htop]].
    + destruct (aval_of_witness (A := A') (c := c) (proj2 (wf_cval_CTag_inv Hwf)) Hlocal)
        as [av [Hin [_ [Hshape Hcopy]]]].
      exists av; split; [exact Hin |].
      split; [exact Hshape | intros R HT; simpl; split].
      * intros _; left; apply Hcopy; exact HT.
      * intros Hneq; contradiction.
    + exists AVtop; split; [exact Htop |].
      split; [exact I | intros R HT; simpl; split].
      * intros _; right; auto.
      * intros Hneq; contradiction.
  - exists AVtop; split; [exact (Hforeign Hneq) |].
    split; [exact I | intros R HT; simpl; split].
    + intros Heq; contradiction.
    + intros _; exact HT.
Qed.

Lemma prim_args_witness {Θ A c β ys vs} :
  Forall2 (cbinding A c β) ys vs ->
  Forall (wf_cval Θ) vs ->
  exists avs,
    Forall2 (fun y av => av \in aeval A β y) ys avs /\
    Forall2 (prim_arg A c) avs vs.
Proof.
  intros Hbind; induction Hbind as [| y v ys vs Hbind Hbinds IH]; intros Hwf.
  - exists []; split; constructor.
  - destruct (cflows_prim_arg (Forall_inv Hwf) (cbinding_cflows Hbind))
      as [av [Hin Harg]].
    destruct (IH (Forall_inv_tail Hwf)) as [avs [Hins Hargs]].
    exists (av :: avs); split; constructor; assumption.
Qed.

Lemma prim_operands_escape {Θ c vs} :
  analysis_context_escape_ok Θ ->
  Forall (wf_cval Θ) vs ->
  Forall (cescaped c) vs ->
  Forall (cpval c) vs.
Proof.
  intros Hesc Hwf Hforeign.
  rewrite Forall_forall in *.
  intros [A [c' l] w] Hin Hneq.
  pose proof (Hwf _ Hin) as Hv.
  destruct (wf_cval_CTag_inv Hv) as [HA Hval].
  pose proof (Hforeign _ Hin Hneq) as Hsite.
  split; [exact Hsite |].
  destruct (aval_of_witness (A := A) (c := c') Hval Hsite) as [av [Hav [Hlabel _]]].
  destruct (Hesc c') as [Hint _].
  rewrite HA in Hint; rewrite <- Hlabel; apply Hint; exact Hav.
Qed.

Lemma prim_int_here {Θ A c β ys vs le} :
  Forall (wf_cval Θ) vs ->
  Forall2 (cbinding A c β) ys vs ->
  Forall (fun y => aelim_prim_int A β y le) ys ->
  approx_int c (ai_int A) (prim_int c le vs).
Proof.
  intros Hwf Hbind Helim.
  assert (Hpred : Forall (fun v =>
    match v with
    | CTAG _ _ (c', l) _ =>
        (c' = c -> (l, le) \in ai_int A) /\
        (c' <> c -> (l_top_intro, le) \in ai_int A)
    end) vs).
  { revert Hwf Helim.
    induction Hbind as [| y v ys vs Hbind Hbinds IH]; intros Hwf Helim; constructor.
    - destruct v as [A' [c' l] w].
      destruct (Forall_inv Helim) as [Hlocal Hescaped].
      destruct (cbinding_cflows Hbind) as [Hown Hother].
      pose proof (proj2 (wf_cval_CTag_inv (Forall_inv Hwf))) as Hw.
      split.
      + intros Heq; destruct (Hown Heq) as [Hsite | [Hsite Htop]].
        * destruct (aval_of_witness (A := A') (c := c') Hw Hsite) as [av [Hin [Hl _]]].
          rewrite <- Hl; apply Hlocal; exact Hin.
        * destruct (aval_of_witness (A := A') (c := c') Hw Hsite) as [av [Hin [Hl _]]].
          rewrite <- Hl; apply Hescaped; assumption.
      + intros Hneq; exact (Hlocal AVtop (Hother Hneq)).
    - eapply IH; eauto.
      eapply Forall_inv_tail; eauto.
      inv Helim; eauto. }
  rewrite Forall_forall in Hpred.
  intros c1 l1 c2 l2 [A' [[cv lv] [w [Hin Heq]]]].
  inversion Heq; subst.
  destruct (Hpred _ Hin) as [Hlocal Hforeign].
  split.
  - intros Heq' _; exact (Hlocal Heq').
  - split.
    + intros _ Hneq; contradiction.
    + intros Hneq _; exact (Hforeign Hneq).
Qed.

Lemma prim_args_shapes {A c avs vs} :
  Forall2 (prim_arg A c) avs vs ->
  Forall2 (approx_pshape approx_pval) (map ashape avs) (map cshape vs).
Proof.
  intros H; induction H as [| av v avs vs [Hshape Hcopy] Hargs IH];
    simpl; constructor; assumption.
Qed.

Lemma aprim_res_sound {A c li le p avs vs v} :
  Forall2 (prim_arg A c) avs vs ->
  cpstep A c li p vs = Some (inl v) ->
  cflows A c (fst (aprim li le p avs)) v.
Proof.
  intros Hargs Hstep.
  destruct (@apsem_sound p _ _ (prim_args_shapes Hargs)) as [out [Hin Hout]].
  unfold cpstep in Hstep.
  destruct (psem p (map cshape vs)) as [n | j | fl | t].
  - destruct out as [b | j' | fl' | t']; simpl in Hout; try contradiction.
    inversion Hstep; subst v; simpl; split.
    + intros _; left; exists b; split; [| exact Hout].
      left; exists b; auto.
    + intros Hneq; contradiction.
  - destruct out as [b | j' | fl' | t']; simpl in Hout; try contradiction.
    subst j'.
    destruct (nth_error vs j) as [v'|] eqn:Hnth; inversion Hstep; subst v'.
    assert (Hrev : Forall2 (fun v av => prim_arg A c av v) vs avs).
    { clear - Hargs. induction Hargs; constructor; assumption. }
    destruct (Forall2_nth_error Hnth Hrev) as [av [Hav [_ Hcopy]]].
    apply Hcopy; right; left; exists j; auto.
  - discriminate.
  - destruct out as [b | j' | fl' | t']; simpl in Hout; try contradiction.
    subst t'. inversion Hstep; subst v; simpl; split.
    + intros _; left. right; right; exists t; auto.
    + intros Hneq; contradiction.
Qed.

Lemma aprim_err_sound {A c li le p avs vs fl} :
  Forall2 (prim_arg A c) avs vs ->
  cpstep A c li p vs = Some (inr fl) ->
  (le, fl) \in snd (aprim li le p avs).
Proof.
  intros Hargs Hstep.
  destruct (@apsem_sound p _ _ (prim_args_shapes Hargs)) as [out [Hin Hout]].
  unfold cpstep in Hstep.
  destruct (psem p (map cshape vs)) as [n | j | fl' | t].
  - discriminate.
  - destruct (nth_error vs j); discriminate.
  - inversion Hstep; subst fl'.
    destruct out as [b | j | fl' | t']; simpl in Hout; try contradiction.
    subst fl'; exists fl; auto.
  - discriminate.
Qed.

Lemma wf_cres_wf_cval {Θ v} :
  wf_cres Θ (CRes v) ->
  wf_cval Θ v.
Proof. intros Hwf; inv Hwf; assumption. Qed.

Lemma wf_cres_error {Θ c le fl} :
  wf_cres Θ (CErr (c, le) fl) -> (le, fl) \in ai_err (Θ c).
Proof. intros Hwf; inv Hwf; assumption. Qed.

Lemma wf_cres_cresult_error {Θ c Rs site fl} :
  wf_cres Θ (CErr site fl) -> cresult c (Θ c) Rs (CErr site fl).
Proof.
  destruct site as [c' le]; simpl; intros Hwf <-.
  exact (wf_cres_error Hwf).
Qed.

Lemma cpstep_wf_cval {Θ A c li p vs v} :
  Θ c = A ->
  Forall (wf_cval Θ) vs ->
  cpstep A c li p vs = Some (inl v) ->
  wf_cval Θ v.
Proof.
  intros HΘ Hvs Hp; unfold cpstep in Hp.
  destruct (psem p (map cshape vs)) as [n | j | fl | t].
  - inversion Hp; subst v; constructor; [exact HΘ | constructor].
  - destruct (nth_error vs j) as [v'|] eqn:Hnth; inversion Hp; subst.
    exact (Forall_nth_error Hnth Hvs).
  - discriminate.
  - inversion Hp; subst v; constructor; [exact HΘ | constructor].
Qed.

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
  destruct r as [| v | site fl]; try exact I.
  destruct v as [A' [c' l'] w].
  pose proof (wf_cval_CTag_inv (wf_cres_wf_cval Hwf)) as [HA' _].
  subst A'.
  destruct Hok as [Hesc [Hown _]].
  destruct (Nat.eq_dec c' c) as [Heq | Hneq].
  - subst c'.
    destruct (Hown eq_refl) as [Hin | [Hin _]];
      [ eapply aval_of_subset; eassumption | exact Hin ].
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
  - (* Cbstep_prim *)
    apply IHHstep; [exact HΘ |].
    apply wf_cenv_set; [exact Henv |].
    eapply (@cpstep_wf_cval _ _ _ li p vs v); eauto using wf_cenv_get_list.
  - (* Cbstep_prim_err *)
    constructor; rewrite HΘ; assumption.
  - (* Cbstep_letapp_External_Err *)
    match goal with
    | [Hget : M.get _ ρ = Some _, Hgetl : get_list _ ρ = Some _,
       Hset : set_lists _ _ _ = Some _ |- _] =>
        destruct (wf_cenv_callee Henv Hget Hgetl Hset) as [HΘ' Henv']
    end.
    exact (IHHstep HΘ' Henv').
  - (* Cbstep_letapp_Internal_Err *)
    match goal with
    | [Hget : M.get _ ρ = Some _, Hgetl : get_list _ ρ = Some _,
       Hset : set_lists _ _ _ = Some _ |- _] =>
        destruct (wf_cenv_callee Henv Hget Hgetl Hset) as [HΘ' Henv']
    end.
    exact (IHHstep HΘ' Henv').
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
Lemma prim_int_handover {Θ c le vs} :
  Forall (wf_cval Θ) vs ->
  Forall (cpval c) vs ->
  forall c', c' <> c -> approx_int c' (ai_int (Θ c')) (prim_int c le vs).
Proof.
  intros Hwf Hoperands c' Hneq.
  intros c1 l1 c2 l2 [A [[cv lv] [w [Hin Heq]]]].
  inversion Heq; subst.
  rewrite Forall_forall in Hwf, Hoperands.
  pose proof (Hwf _ Hin) as Hv.
  pose proof (Hoperands _ Hin) as Hoperand.
  destruct (wf_cval_CTag_inv Hv) as [HA _].
  split.
  - intros _ Heq'; fcrush.
  - split.
    + intros -> _. rewrite HA. exact (proj2 (Hoperand Hneq)).
    + intros _ Heq'; fcrush.
Qed.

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
  - (* Cbstep_prim *)
    assert (Hvs : Forall (wf_cval Θ) vs) by (eapply wf_cenv_get_list; eauto).
    assert (Hv : wf_cval Θ v) by (eapply cpstep_wf_cval; eauto).
    destruct (IHHstep HΘ (wf_cenv_set _ _ Henv Hv)) as [Hwf Hh].
    split; [exact Hwf | intros c' Hneq].
    apply approx_int_union; [eapply prim_int_handover; eauto | apply Hh].
  - (* Cbstep_prim_err *)
    split.
    + constructor; rewrite HΘ; assumption.
    + eapply prim_int_handover; eauto using wf_cenv_get_list.
  - (* Cbstep_letapp_External_Err *)
    match goal with
    | [Hget : M.get _ ρ = Some _, Hgetl : get_list _ ρ = Some _,
       Hset : set_lists _ _ _ = Some _ |- _] =>
        destruct (wf_cenv_callee Henv Hget Hgetl Hset) as [HΘ' Henv']
    end.
    destruct (IHHstep HΘ' Henv') as [Hwf Hh].
    split; [exact Hwf | intros c'' Hc''].
    apply approx_int_add; [apply approx_int_singleton | apply Hh].
    + intros _ Heq; exfalso; apply Hc''; symmetry; exact Heq.
    + intros Heq _; subst c''; rewrite HΘ'; assumption.
    + intros _ Heq; exfalso; apply Hc''; symmetry; exact Heq.
  - (* Cbstep_letapp_Internal_Err *)
    match goal with
    | [Hget : M.get _ ρ = Some _, Hgetl : get_list _ ρ = Some _,
       Hset : set_lists _ _ _ = Some _ |- _] =>
        destruct (wf_cenv_callee Henv Hget Hgetl Hset) as [HΘ' Henv']
    end.
    destruct (IHHstep HΘ' Henv') as [Hwf Hh].
    split; [exact Hwf | intros c'' Hc''].
    apply approx_int_add; [apply approx_int_singleton | apply Hh].
    + intros Heq _; exfalso; apply Hc''; symmetry; exact Heq.
    + intros Heq _; exfalso; apply Hc''; symmetry; exact Heq.
    + intros _ Heq; exfalso; apply Hc''; symmetry; exact Heq.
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

(* Cross-semantics Logical Relations *)
Section LRBase.

  Variable θ : analysis_context.
  Hypothesis θ_escape_ok : analysis_context_escape_ok θ.

  Definition R' (P : nat -> wval -> clval -> Prop) (i : nat) (r1 : res) (r2 : cres) :=
    match r1, r2 with
    | OOT, COOT => True
    | Res v1, CRes v2 => P i v1 v2
    | Err fl1, CErr site fl2 => fl1 = fl2 /\ wf_cres θ (CErr site fl2)
    | _, _ => False
    end.

  Definition E' (P : nat -> wval -> clval -> Prop) (A : analysis_result) (c : color) (bdr : bool) (i : nat) (ρ1 : env) (δ : time) (β2 : abenv) (ρ2 : cenv) (e : exp) (Rs : avals) : Prop :=
    forall j1 r1,
      j1 <= i ->
      bstep_fuel ρ1 e j1 r1 ->
      exists j2 r2 I2,
        cbstep_fuel A c bdr δ β2 ρ2 e j2 Rs r2 I2 /\
          R' P (i - j1) r1 r2.


  Fixpoint V (i : nat) (wv : wval) (cv : clval) {struct i} : Prop :=
    wf_val wv /\
      wf_cval θ cv /\
      match wv, cv with
      | TAG _ l1 v1, CTAG _ A2 (c2, l2) v2 =>
          l1 = l2 /\
            match v1, v2 with
            | Vconstr t1 vs1, CVconstr t2 as2 vs2 =>
                t1 = t2 /\
                  length vs1 = length vs2 /\

                  (* the fields invariants, w.r.t. the abstract store of the defining unit *)
                  Forall2 (fun a v => approx_vals (ai_str A2 a) v) as2 vs2 /\
                  Forall (cescaped c2) vs2 /\
                  Forall2 (cstored A2 c2) as2 vs2 /\

                  match i with
                  | 0 => True
                  | S i0 => Forall2 (V i0) vs1 vs2
                  end

            | Vfun f1 ρ1 xs1 e1, CVfun f2 β2 ρ2 xs2 e2 =>
                f1 = f2 /\ xs1 = xs2 /\ e1 = e2 /\

                  (* the closure environment invariants, at its free variables *)
                  approx_env (fun_fv f2 xs2 e2) A2 β2 ρ2 /\
                  cescaped_env c2 (fun_fv f2 xs2 e2) ρ2 /\
                  cbinding_env A2 c2 (fun_fv f2 xs2 e2) β2 ρ2 /\

                  match i with
                  | 0 => True
                  | S i0 =>
                      forall (δ : time) j c l vs1 vs2 ρ3 ρ4,
                        j <= i0 ->
                        Forall2 (V (i0 - (i0 - j))) vs1 vs2 ->
                        set_lists xs1 vs1 (M.set f1 (Tag l1 (Vfun f1 ρ1 xs1 e1)) ρ1) = Some ρ3 ->
                        set_lists xs2 vs2 (M.set f2 (CTag A2 c2 l2 (CVfun f2 β2 ρ2 xs2 e2)) ρ2) = Some ρ4 ->

                        (* construct new concrete and abstract callee context with respect to [c2] *)
                        let δ' := tick (c, l) δ in
                        let δ_hat := atime_of c2 δ' in
                        let β'' := (abenv_set_list xs2 δ_hat (abenv_set f2 δ_hat β2)) in

                        (* Invariants for the closure itself (depending on the callee context) *)
                        (* 1. abstract closure is recorded at the *callee* context in the *defining unit* instead of the *defining context*

                              note when the body runs, f2 is bound in abenv_set_list xs2 δ_hat (M.set f2 δ_hat β2),
                              so every lookup of f2 inside the body should use the key (f2, δ_hat) *)
                        (AVfun l2 f2 β2 xs2 e2 \in ai_str A2 (alloc f2 δ_hat)) ->

                        (* 2. the abstract callee context is recorded *)
                        (δ_hat \in ai_ctx A2 l2) ->

                        (* 3. foreign call: the closure has escaped its unit, so the call
                              crosses the program boundary (`bdr = negb (c2 =? c)` below) *)
                        (c2 <> c -> AVfun l2 f2 β2 xs2 e2 \in ai_esc A2) ->

                        (* Invariants for the arguments: escaped values and variable bindings *)
                        Forall (cescaped c2) vs2 ->
                        Forall2 (cbinding A2 c2 β'') xs2 vs2 ->

                        E' V A2 c2 (negb (c2 =? c)) (i0 - (i0 - j)) ρ3
                          δ' β'' ρ4 e1 (ai_ret A2 (kalloc l2 β2 δ_hat))
                  end

            | Vbase n1, CVbase n2 => n1 = n2

            | _, _ => False
            end
      end.

  Definition R := (R' V).

  Definition E := (E' V).

  Lemma V_shapes {i vs1 vs2} :
    Forall2 (V i) vs1 vs2 -> map wshape vs1 = map cshape vs2.
  Proof.
    intros H; induction H as [| [l1 w1] [A2 [c2 l2] w2] vs1 vs2 HV Hvs IH];
      simpl; [reflexivity | f_equal; [| exact IH]].
    destruct i; simpl in HV; destruct HV as [_ [_ [_ HV]]];
      destruct w1, w2; simpl in *; try contradiction;
      f_equal; fcrush.
  Qed.

  Lemma cpstep_V {i c li p vs1 vs2 o} :
    Forall2 (V i) vs1 vs2 ->
    pstep li p vs1 = Some o ->
    match o with
    | inl v1 => exists v2, cpstep (θ c) c li p vs2 = Some (inl v2) /\ V i v1 v2
    | inr fl => cpstep (θ c) c li p vs2 = Some (inr fl)
    end.
  Proof.
    intros Hvs Hp.
    unfold pstep in Hp; unfold cpstep; rewrite <- (V_shapes Hvs).
    destruct (psem p (map wshape vs1)) as [n | j | fl | t].
    - inversion Hp; subst o.
      exists (CTag (θ c) c li (CVbase n)); split; [reflexivity |].
      destruct i; simpl; refine (conj _ (conj _ (conj eq_refl eq_refl))).
      all: constructor; try reflexivity; constructor.
    - destruct (nth_error vs1 j) as [v1|] eqn:Hnth; inversion Hp; subst o.
      destruct (Forall2_nth_error Hnth Hvs) as [v2 [Hnth2 HV]].
      rewrite Hnth2; exists v2; auto.
    - inversion Hp; reflexivity.
    - inversion Hp; subst o.
      exists (CTag (θ c) c li (CVconstr t [] [])); split; [reflexivity |].
      destruct i; simpl.
      all: split; [constructor; constructor |].
      all: split; [constructor; [reflexivity | constructor] |].
      all: repeat split; constructor.
  Qed.

  (* Lemmas about [wf_cval], [wf_cres], and [wf_cenv] *)
  Lemma V_wf_val_l {i v1 v2}:
    V i v1 v2 ->
    wf_val v1.
  Proof. intros; destruct i; simpl in *; fcrush. Qed.

  Lemma V_wf_val_Forall_l {i vs1 vs2} :
    Forall2 (V i) vs1 vs2 ->
    Forall wf_val vs1.
  Proof. intros H. induction H; eauto using V_wf_val_l. Qed.

  Lemma V_wf_res_l {i v1 v2}:
    V i v1 v2 ->
    wf_res (Res v1).
  Proof. intros HV; constructor; eapply V_wf_val_l; exact HV. Qed.

  Lemma R_wf_res_l {i r1 r2} :
    R i r1 r2 ->
    wf_res r1.
  Proof.
    destruct r1, r2; unfold R, R'; intros; try contradiction;
      constructor; eauto using V_wf_val_l.
  Qed.

  Lemma V_wf_cval_r {i v1 v2}:
    V i v1 v2 ->
    wf_cval θ v2.
  Proof. intros; destruct i; simpl in *; fcrush. Qed.

  Lemma V_wf_cval_Forall_r {i vs1 vs2} :
    Forall2 (V i) vs1 vs2 ->
    Forall (wf_cval θ) vs2.
  Proof. intros H. induction H; eauto using V_wf_cval_r. Qed.

  Lemma V_wf_cres_r {i v1 v2}:
    V i v1 v2 ->
    wf_cres θ (CRes v2).
  Proof. intros; eauto using V_wf_cval_r; eauto. Qed.

  Lemma R_wf_cres_r {i r1 r2} :
    R i r1 r2 -> wf_cres θ r2.
  Proof.
    destruct r1, r2; unfold R, R'; intros; try contradiction;
      try solve [eauto using V_wf_cres_r]; tauto.
  Qed.

  (* Inversion Lemmas *)
  Lemma R_res_inv_l i v1 r2 :
    R i (Res v1) r2 ->
    exists v2, r2 = CRes v2 /\ V i v1 v2.
  Proof. intros. fcrush. Qed.

  Lemma R_res_inv_l_V v1 r2 :
    (forall k, R k (Res v1) r2) ->
    exists v2, r2 = CRes v2 /\ (forall k, V k v1 v2).
  Proof. intros. hauto. Qed.

  (* Environment Relation *)
  (* Relates the environments of the unit wearing `c`, whose variables are
     bound in the contexts recorded by `β2`: besides the pointwise value
     relation, the target environment is approximated by the abstract
     store of `θ c` under `β2`, every foreign value in it has escaped,
     and every value is stored at the address `β2` records for its variable. *)
  Definition G c i Γ1 ρ1 β2 ρ2 :=
    wf_env Γ1 ρ1 /\
      wf_cenv θ ρ2 /\
      approx_env Γ1 (θ c) β2 ρ2 /\
      cescaped_env c Γ1 ρ2 /\
      cbinding_env (θ c) c Γ1 β2 ρ2 /\
      forall x,
        (x \in Γ1) ->
        exists v1 v2,
          M.get x ρ1 = Some v1 /\
            M.get x ρ2 = Some v2 /\
            V i v1 v2.

  (* Environment Lemmas *)
  Lemma G_subset Γ1 Γ2 {c i ρ1 β2 ρ2}:
    G c i Γ1 ρ1 β2 ρ2 ->
    Γ2 \subset Γ1 ->
    G c i Γ2 ρ1 β2 ρ2.
  Proof.
    unfold G.
    intros [Hwf1 [Hwf2 [Happ [Hesc [Hbind HG]]]]] Hsub.
    split; [| split; [| split; [| split; [| split]]]].
    - eapply wf_env_subset; eauto.
    - exact Hwf2.
    - eapply approx_env_subset; eauto.
    - eapply cescaped_env_subset; eauto.
    - eapply cbinding_env_subset; eauto.
    - intros x Hx; apply HG; apply Hsub; exact Hx.
  Qed.

  Lemma G_wf_env_l {c i Γ1 ρ1 β2 ρ2}:
    G c i Γ1 ρ1 β2 ρ2 ->
    wf_env Γ1 ρ1.
  Proof. unfold G. fcrush. Qed.

  Lemma G_wf_cenv_r {c i Γ1 ρ1 β2 ρ2}:
    G c i Γ1 ρ1 β2 ρ2 ->
    wf_cenv θ ρ2.
  Proof. unfold G. fcrush. Qed.

  Lemma G_approx_env {c i Γ1 ρ1 β2 ρ2}:
    G c i Γ1 ρ1 β2 ρ2 ->
    approx_env Γ1 (θ c) β2 ρ2.
  Proof. unfold G. intros [_ [_ [Haenv _]]]. exact Haenv. Qed.

  Lemma G_cescaped_env {c i Γ1 ρ1 β2 ρ2}:
    G c i Γ1 ρ1 β2 ρ2 ->
    cescaped_env c Γ1 ρ2.
  Proof. unfold G. intros [_ [_ [_ [Hesc _]]]]. exact Hesc. Qed.

  Lemma G_cbinding_env {c i Γ1 ρ1 β2 ρ2}:
    G c i Γ1 ρ1 β2 ρ2 ->
    cbinding_env (θ c) c Γ1 β2 ρ2.
  Proof. unfold G. intros [_ [_ [_ [_ [Hbind _]]]]]. exact Hbind. Qed.

  Lemma G_get {c Γ1 i ρ1 β2 ρ2}:
    G c i Γ1 ρ1 β2 ρ2 ->
    forall x v1,
      (x \in Γ1) ->
      M.get x ρ1 = Some v1 ->
      exists v2,
        M.get x ρ2 = Some v2 /\
          V i v1 v2.
  Proof.
    unfold G.
    intros.
    destruct H as [Hwf [Href [Haenv [Hesc [Hbind HG]]]]].
    edestruct HG as [v1' [v2 [Heqv1 [Heqv2 HV]]]]; eauto; invc.
    fcrush.
  Qed.

  Lemma G_get_list {c i Γ1 ρ1 β2 ρ2} :
    G c i Γ1 ρ1 β2 ρ2 ->
    forall xs vs1,
      (FromList xs) \subset Γ1 ->
      get_list xs ρ1 = Some vs1 ->
      exists vs2,
        get_list xs ρ2 = Some vs2 /\
          Forall2 (V i) vs1 vs2.
  Proof.
    intros HG xs.
    induction xs; simpl; intros.
    - fcrush.
    - destruct (ρ1 ! a) eqn:Heq1; try discriminate.
      destruct (get_list xs ρ1) eqn:Heq3; try discriminate.
      inv H0.
      unfold Ensembles.Included, Ensembles.In in *.
      edestruct (G_get HG) as [v2 [Heqv2 HV]]; eauto.
      eapply (H a); fcrush.
      edestruct IHxs as [vs2 [Heqvs2 Vvs]]; eauto; fcrush.
  Qed.

  (* Binding `x` in context `δ` on both sides: `x` lives at `alloc x δ`. *)
  Lemma G_set {c i Γ1 ρ1 β2 ρ2}:
    G c i Γ1 ρ1 β2 ρ2 ->
    forall {x δ v1 v2},
      V i v1 v2 ->
      approx_vals (ai_str (θ c) (alloc x δ)) v2 ->
      cescaped c v2 ->
      cstored (θ c) c (alloc x δ) v2 ->
      G c i (x |: Γ1) (M.set x v1 ρ1) (abenv_set x δ β2) (M.set x v2 ρ2).
  Proof.
    unfold G.
    intros HG x δ v1 v2 HV Happ Hesc Hbind.
    destruct HG as [Hwf1 [Hwf2 [Haenv [Hescs [Hbinds HG]]]]].
    split.
    eapply wf_env_set; eauto.
    eapply V_wf_val_l; eauto.

    split.
    eapply wf_cenv_set; eauto.
    eapply V_wf_cval_r; eauto.

    split.
    eapply approx_env_set; eauto.

    split.
    eapply cescaped_env_set; eauto.

    split.
    eapply cbinding_env_set; eauto.

    intros y Hy.
    destruct (M.elt_eq y x); subst.
    - repeat rewrite M.gss in *.
      fcrush.
    - repeat (rewrite M.gso in *; auto).
      fcrush.
  Qed.

  (* Binding a variable that is not in [Γ1] on the source side only
   preserves the environment relation. *)
  Lemma G_set_unused {c i Γ1 ρ1 β2 ρ2} y v :
    G c i Γ1 ρ1 β2 ρ2 ->
    ~ (y \in Γ1) ->
    wf_val v ->
    G c i Γ1 (M.set y v ρ1) β2 ρ2.
  Proof.
    unfold G.
    intros HG Hy Hv.
    destruct HG as [Hwf1 [Hwf2 [Haenv [Hesc [Hbind HGv]]]]].
    split; [| split; [| split; [| split; [| split ]]]].
    - eapply wf_env_subset.
      + eapply wf_env_set; eassumption.
      + unfold Ensembles.Included, Ensembles.In.
        intros z Hz. right. assumption.
    - exact Hwf2.
    - exact Haenv.
    - exact Hesc.
    - exact Hbind.
    - intros z Hz.
      destruct (HGv z Hz) as [v1 [v2 [Hg1 [Hg2 HV]]]].
      exists v1, v2.
      rewrite M.gso by (intros Heq; subst; contradiction).
      split; [ exact Hg1 | split; [ exact Hg2 | exact HV ] ].
  Qed.

  (* Binding the variables `xs`, all in the same context `δ`, on both sides. *)
  Lemma G_set_lists {c i Γ1 ρ1 β2 ρ2}:
    G c i Γ1 ρ1 β2 ρ2 ->
    forall {xs δ vs1 vs2 ρ3 ρ4},
      Forall2 (V i) vs1 vs2 ->
      Forall2 (fun x v => approx_vals (ai_str (θ c) (alloc x δ)) v) xs vs2 ->
      Forall (cescaped c) vs2 ->
      Forall2 (fun x v => cstored (θ c) c (alloc x δ) v) xs vs2 ->
      set_lists xs vs1 ρ1 = Some ρ3 ->
      set_lists xs vs2 ρ2 = Some ρ4 ->
      G c i (FromList xs :|: Γ1) ρ3 (abenv_set_list xs δ β2) ρ4.
  Proof.
    intros HG xs.
    induction xs as [| x xs IHxs];
      intros δ vs1 vs2 ρ3 ρ4 HVs Happ Hesc Hbind Hset1 Hset2;
      simpl in Hset1, Hset2.
    - destruct vs1; try discriminate.
      destruct vs2; try discriminate.
      simpl in Hset1, Hset2.
      inv Hset1; inv Hset2.
      change (abenv_set_list [] δ β2) with β2.
      eapply G_subset; [exact HG |].
      intros y Hy; inv Hy; [inv H | exact H].
    - destruct vs1 as [| v1 vs1]; try discriminate.
      destruct vs2 as [| v2 vs2]; try discriminate.
      simpl in Hset1, Hset2.
      destruct (set_lists xs vs1 ρ1) as [ρ1' |] eqn:Heq1; try discriminate.
      destruct (set_lists xs vs2 ρ2) as [ρ2' |] eqn:Heq2; try discriminate.
      inv Hset1; inv Hset2.
      inv HVs; inv Happ; inv Hesc; inv Hbind.
      change (abenv_set_list (x :: xs) δ β2) with (abenv_set x δ (abenv_set_list xs δ β2)).
      eapply G_subset with (Γ1 := (x |: (FromList xs :|: Γ1))).
      + eapply G_set; eauto.
      + intros y Hy.
        inv Hy.
        * destruct H as [-> | Hin].
          -- apply Union_introl; apply In_singleton.
          -- apply Union_intror; apply Union_introl; exact Hin.
        * apply Union_intror; apply Union_intror; exact H.
  Qed.

  (* Monotonicity Lemmas *)
  Lemma V_mono_Forall_aux :
    forall i j (V : nat -> wval -> clval -> Prop) vs1 vs2,
      (forall k : nat,
          k < S i ->
          forall (j : nat) v1 v2, V k v1 v2 -> j <= k -> V j v1 v2) ->
      Forall2 (V i) vs1 vs2 ->
      j <= i ->
      Forall2 (V j) vs1 vs2.
  Proof.
    intros.
    revert vs2 H0.
    induction vs1; intros; inv H0; auto.
    rename l' into vs2.
    constructor; auto.
    eapply H; eauto; lia.
  Qed.

  Lemma V_mono i :
    forall {j v1 v2},
      V i v1 v2 ->
      j <= i ->
      V j v1 v2.
  Proof.
    induction i as [i IH] using lt_wf_rec; intros j v1 v2 HV Hj.
    destruct (Nat.eq_dec j i) as [-> | Hneq]; [exact HV |].
    destruct i as [| i]; [lia |].
    destruct v1 as [l1 w1]; destruct v2 as [A2 [c2 l2] w2].
    simpl in HV.
    destruct HV as [Hwf1 [Hwf2 [Hl HV]]].
    destruct w1 as [f1 ρ1 xs1 e1 | t1 vs1 | n1];
      destruct w2 as [f2 β2 ρ2 xs2 e2 | t2 as2 vs2 | n2];
      simpl in HV; try contradiction;
      destruct j as [| j]; simpl;
      refine (conj Hwf1 (conj Hwf2 (conj Hl _))); try exact HV.
    - (* closure, down to 0 *)
      destruct HV as [Hf [Hxs [He [Haenv [Hesc [Hbind _]]]]]].
      exact (conj Hf (conj Hxs (conj He (conj Haenv (conj Hesc (conj Hbind I)))))).
    - (* closure *)
      destruct HV as [Hf [Hxs [He [Haenv [Hesc [Hbind HV]]]]]].
      refine (conj Hf (conj Hxs (conj He (conj Haenv (conj Hesc (conj Hbind _)))))).
      intros δ j0 c l vs1 vs2 ρ3 ρ4 Hj0.
      rewrite (normalize_step j j0 Hj0).
      specialize (HV δ j0 c l vs1 vs2 ρ3 ρ4 ltac:(lia)).
      rewrite (normalize_step i j0 ltac:(lia)) in HV.
      exact HV.
    - (* constructor, down to 0 *)
      destruct HV as [Ht [Hlen [Happ [Hesc [Hfl _]]]]].
      exact (conj Ht (conj Hlen (conj Happ (conj Hesc (conj Hfl I))))).
    - (* constructor *)
      destruct HV as [Ht [Hlen [Happ [Hesc [Hfl HVs]]]]].
      refine (conj Ht (conj Hlen (conj Happ (conj Hesc (conj Hfl _))))).
      eapply V_mono_Forall_aux; [exact IH | exact HVs | lia].
  Qed.

  Lemma V_mono_Forall {vs1 vs2} i j :
    Forall2 (V i) vs1 vs2 ->
    j <= i ->
    Forall2 (V j) vs1 vs2.
  Proof.
    intros H.
    revert j.
    induction H; simpl; intros; auto.
    constructor; eauto.
    eapply V_mono; eauto.
  Qed.

  (* Approximation Lemmas *)
  (* A related value is approximated by its own allocation site: a closure
     carries the approximation of its captured environment, under the binding
     environment it records. *)
  Lemma V_approx_val_self {i v1 A2 c2 l2 w2 avs} :
    V i v1 (CTag A2 c2 l2 w2) ->
    aval_of l2 w2 avs ->
    approx_vals avs (CTag A2 c2 l2 w2).
  Proof.
    intros HV Hsite.
    destruct w2 as [f2 β2 ρ2 xs2 e2 | t2 as2 vs2 | n2]; simpl in Hsite.
    - exists (AVfun l2 f2 β2 xs2 e2); split; [exact Hsite |].
      apply Approx_TAG; [reflexivity | constructor].
      destruct v1 as [l1 [f1 ρ1 xs1 e1 | t1 vs1 | n1]];
        destruct i; simpl in HV; destruct HV as [_ [_ [_ H]]]; try contradiction;
        destruct H as [_ [_ [_ [Haenv _]]]]; exact Haenv.
    - exists (AVconstr l2 t2 as2); split; [exact Hsite |].
      apply Approx_TAG; [reflexivity | constructor].
    - destruct Hsite as [b [Hin Happrox]].
      exists (AVbase l2 b); split; [exact Hin |].
      apply Approx_TAG; [reflexivity | constructor; exact Happrox].
  Qed.

  (* A related value that flows into `avs` is approximated in `avs`: either by
     its own allocation site, or by `AVtop`. *)
  Lemma V_cflows_approx_vals {i v1 v2 A c avs} :
    V i v1 v2 ->
    cflows A c avs v2 ->
    approx_vals avs v2.
  Proof.
    intros HV Hfl.
    destruct v2 as [A2 [c2 l2] w2].
    unfold cflows in Hfl; destruct Hfl as [Hown Hforeign].
    destruct (Nat.eq_dec c2 c) as [Heq | Hneq].
    - destruct (Hown Heq) as [Hin | [_ Htop]].
      + eapply V_approx_val_self; eassumption.
      + exists AVtop; split; [exact Htop | constructor].
    - exists AVtop; split; [exact (Hforeign Hneq) | constructor].
  Qed.

  (* Values stored at the addresses `alloc x δ` are approximated there. *)
  Lemma V_cstored_approx_vals_list {i c A δ xs vs1 vs2} :
    Forall2 (V i) vs1 vs2 ->
    Forall2 (fun x v => cstored A c (alloc x δ) v) xs vs2 ->
    Forall2 (fun x v => approx_vals (ai_str A (alloc x δ)) v) xs vs2.
  Proof.
    intros HVs Hb.
    revert vs1 HVs.
    induction Hb as [| x v xs vs Hx Hb IH]; intros vs1 HVs; [constructor |].
    inv HVs.
    constructor; [eapply V_cflows_approx_vals; [eassumption | exact Hx] | eapply IH; eauto].
  Qed.

  (* Values bound in `β` are approximated by the value sets `aeval` reads. *)
  Lemma V_cbinding_approx_vals_list {i c A β xs vs1 vs2} :
    Forall2 (V i) vs1 vs2 ->
    Forall2 (cbinding A c β) xs vs2 ->
    Forall2 (fun x v => approx_vals (aeval A β x) v) xs vs2.
  Proof.
    intros HVs Hb.
    revert vs1 HVs.
    induction Hb as [| x v xs vs Hx Hb IH]; intros vs1 HVs; [constructor |].
    inv HVs.
    constructor; [| eapply IH; eauto].
    destruct Hx as [a [Ha Hst]].
    eapply approx_vals_subset;
      [eapply V_cflows_approx_vals; [eassumption | exact Hst]
      | eapply ai_str_subset_aeval; exact Ha].
  Qed.

  (* Constructor Lemmas *)
  Lemma Vconstr_V {i c l t as_ vs1 vs2} :
    Forall2 (V i) vs1 vs2 ->
    Forall2 (fun a v => approx_vals (ai_str (θ c) a) v) as_ vs2 ->
    Forall (cescaped c) vs2 ->
    Forall2 (cstored (θ c) c) as_ vs2 ->
    V i (Tag l (Vconstr t vs1)) (CTag (θ c) c l (CVconstr t as_ vs2)).
  Proof.
    intros HVs Happ Hesc Hst.
    assert (Hwf1 : wf_val (Tag l (Vconstr t vs1)))
      by (apply wf_val_Vconstr; eapply V_wf_val_Forall_l; eauto).
    assert (Hlena : length as_ = length vs2) by (eapply Forall2_length; eauto).
    assert (Hwf2 : wf_cval θ (CTag (θ c) c l (CVconstr t as_ vs2)))
      by (apply WF_TAG; [reflexivity | apply wf_cval'_CVconstr; [eapply V_wf_cval_Forall_r; eauto | exact Hlena]]).
    assert (Hlen : length vs1 = length vs2) by (eapply Forall2_length; eauto).
    destruct i as [| i]; simpl.
    - exact (conj Hwf1 (conj Hwf2 (conj eq_refl (conj eq_refl (conj Hlen (conj Happ (conj Hesc (conj Hst I)))))))).
    - refine (conj Hwf1 (conj Hwf2 (conj eq_refl (conj eq_refl (conj Hlen (conj Happ (conj Hesc (conj Hst _)))))))).
      eapply V_mono_Forall; [exact HVs | lia].
  Qed.

  Lemma V_Vconstr_inv {i l t vs1 v2} :
    V i (Tag l (Vconstr t vs1)) v2 ->
    exists c2 as2 vs2,
      v2 = CTag (θ c2) c2 l (CVconstr t as2 vs2) /\
        Forall2 (fun a v => approx_vals (ai_str (θ c2) a) v) as2 vs2 /\
        Forall (cescaped c2) vs2 /\
        Forall2 (cstored (θ c2) c2) as2 vs2 /\
        match i with
        | 0 => True
        | S i0 => Forall2 (V i0) vs1 vs2
        end.
  Proof.
    intros HV.
    destruct v2 as [A2 [c2 l2] w2].
    pose proof (V_wf_cval_r HV) as Hwf.
    destruct (wf_cval_CTag_inv Hwf) as [HA2 _]; subst A2.
    destruct i as [| i]; simpl in HV;
      destruct HV as [_ [_ [Hl HV]]]; subst l2;
      destruct w2 as [f2 β2 ρ2 xs2 e2 | t2 as2 vs2 | n2]; simpl in HV; try contradiction;
      destruct HV as [Ht [_ [Happ [Hesc [Hst HVs]]]]]; subst t2;
      exact (ex_intro _ c2 (ex_intro _ as2 (ex_intro _ vs2 (conj eq_refl (conj Happ (conj Hesc (conj Hst HVs))))))).
  Qed.

  Lemma R_mono {r1 r2} i j :
    R i r1 r2 ->
    j <= i ->
    R j r1 r2.
  Proof.
    destruct r1, r2; unfold R, R'; intros; try assumption; try contradiction.
    eapply V_mono; eauto.
  Qed.

  Lemma E_mono {A Rs c bdr ρ1 δ β2 ρ2 e} i j:
    E A c bdr i ρ1 δ β2 ρ2 e Rs ->
    j <= i ->
    E A c bdr j ρ1 δ β2 ρ2 e Rs.
  Proof.
    unfold E, R, E', R'.
    intros.
    destruct (H j1 r1) as [j2 [r2 [I2 [Hr2 HR]]]]; auto; try lia.
    exists j2, r2, I2; split; eauto.
    apply R_mono with (i - j1); try lia; auto.
  Qed.

  Lemma G_mono {c Γ1 ρ1 β2 ρ2} i j:
    G c i Γ1 ρ1 β2 ρ2 ->
    j <= i ->
    G c j Γ1 ρ1 β2 ρ2.
  Proof.
    unfold G.
    intros.
    destruct H as [Hwf1 [Hwf2 [Haenv [Hesc [Hbind HG]]]]].
    repeat (split; auto); intros.
    edestruct HG as [v1 [v2 [Heqv1 [Heqv2 HV]]]]; eauto; invc.
    eexists; repeat (split; eauto).
    eauto using V_mono.
  Qed.

End LRBase.

Section Compat.

  (* Compatibility Lemmas *)

  (* `Rs` is quantified inside as function bodies are checked against other return sets.
     `δ` is the concrete call string and `β` the abstract binding environment
     of the run; the analysis is checked at the abstraction of `δ` seen from
     the unit `c`, under the same `β` that relates the environments. *)
  Definition well_annotated A c Γ e : Prop :=
    escapes_ok A /\
    forall θ (bdr : bool) (δ : time) (β : abenv) Rs,
      θ c = A ->
      analysis_context_escape_ok θ ->
      acheck A (atime_of c δ) β e Rs ->
      (if bdr then (Rs \subset (ai_esc A)) else True) ->
      forall i ρ1 ρ2,
        G θ c i Γ ρ1 β ρ2 -> (* note θ is constrained by the environment as well *)
        E θ A c bdr i ρ1 δ β ρ2 e Rs.

  Lemma ret_compat A c Γ x :
    escapes_ok A ->
    (x \in Γ) ->
    well_annotated A c Γ (Eret x).
  Proof.
    unfold well_annotated, E, E', R, R'.
    intros HescA Hx.
    split; [exact HescA |].
    intros θ bdr δ β Rs Heqθ Hescθ Hack Hbdr i ρ1 ρ2 HG j1 r1 Hj1 Hstep.
    subst A.
    inv Hstep.
    - (* out of fuel *)
      exists 0, COOT, (Empty_set _); split; [constructor | exact I].
    - match goal with
      | [Hb : bstep _ (Eret _) _ _ |- _] => inv Hb
      end.
      inv Hack.
      match goal with
      | [Hsub : aeval _ _ _ \subset Rs |- _] => rename Hsub into Hret
      end.
      match goal with
      | [Hget1 : M.get x ρ1 = Some ?v1 |- _] =>
          destruct (G_get _ HG x v1 Hx Hget1) as [v2 [Hget2 HV]]
      end.
      pose proof (wf_cenv_get (G_wf_cenv_r _ HG) _ _ Hget2) as Hwf.
      pose proof (approx_env_get (G_approx_env _ HG) Hx Hget2) as Happ2.
      pose proof (cescaped_env_get _ _ (G_cescaped_env _ HG) Hx Hget2) as Hesc2.
      pose proof (cbinding_env_get _ _ (G_cbinding_env _ HG) Hx Hget2) as Hbind2.
      assert (Hcres : cresult c (θ c) Rs (CRes v2))
        by exact (conj Hesc2 (cflows_subset (cbinding_cflows Hbind2) Hret)).

      exists 1, (CRes v2), (Empty_set _); split.
      + apply CbstepF_Step.
        * apply Cbstep_ret; exact Hget2.
        * destruct Happ2 as [av [Hav Happrox]].
          econstructor; [exact (Hret _ Hav) | exact Happrox].
        * apply approx_int_empty.
        * exact Hcres.
        * destruct bdr; [| exact I].
          eapply cresult_cboundary; [constructor; exact Hwf | exact Hcres | exact Hbdr].
      + simpl.
        eapply V_mono; [exact HV | lia].
  Qed.

  Lemma Vfun_V θ Γ f l A c xs e β :
    occurs_free e \subset FromList xs :|: (f |: Γ) ->
    θ c = A ->
    analysis_context_escape_ok θ ->
    well_annotated A c (FromList xs :|: (f |: Γ)) e ->
    (forall δ',
        (δ' \in ai_ctx A l) ->
        acheck A δ' (abenv_set_list xs δ' (abenv_set f δ' β)) e (ai_ret A (kalloc l β δ'))) ->
    forall {i ρ1 ρ2},
      wf_val (Tag l (Vfun f ρ1 xs e)) ->
      wf_cval θ (CTag A c l (CVfun f β ρ2 xs e)) ->
      G θ c i Γ ρ1 β ρ2 ->
      V θ i (Tag l (Vfun f ρ1 xs e)) (CTag A c l (CVfun f β ρ2 xs e)).
  Proof.
    unfold well_annotated.
    intros HS Hθ Hesc [_ He] Hack i.
    induction i; simpl; subst; intros; auto;
      (* the closure environment invariants, at the free variables of the closure *)
      assert (Haenv : approx_env (fun_fv f xs e) (θ c) β ρ2)
        by (eapply approx_env_subset; [eapply G_approx_env; eauto | eapply fun_fv_subset; eauto]);
      assert (Hesc_env : cescaped_env c (fun_fv f xs e) ρ2)
        by (eapply cescaped_env_subset; [eapply G_cescaped_env; eauto | eapply fun_fv_subset; eauto]);
      assert (Hloc_env : cbinding_env (θ c) c (fun_fv f xs e) β ρ2)
        by (eapply cbinding_env_subset; [eapply G_cbinding_env; eauto | eapply fun_fv_subset; eauto]);
      repeat (split; auto);
      intros; (repeat split; auto).

    eapply (He _ _ _ _ _ eq_refl Hesc) with (i := (i - (i - j))) (ρ1 :=  ρ3) (ρ2 := ρ4); eauto.
    - (* a foreign call crosses the boundary: the closure has escaped, so its
         returns escape too *)
      match goal with
      | |- context [negb (c =? ?c')] =>
          destruct (Nat.eqb_spec c c') as [_ | Hneq]; simpl; [exact I |];
          match goal with
          | [Hfesc : c <> c' -> _ |- _] => specialize (Hfesc Hneq)
          end
      end.
      destruct (Hesc c) as [_ [Hres _]].
      rewrite atime_of_tick.
      fcrush.
    - eapply G_subset; eauto.
      eapply G_set_lists; eauto.
      eapply G_set; eauto.
      + apply G_mono with (S i); eauto; lia.
      + apply V_mono with i; try lia.
        eapply IHi; eauto.
        apply G_mono with (S i); eauto; lia.
      + unfold approx_vals.
        exists (AVfun l f β xs e); split; auto.
      + eauto using cescaped_defining.
      + eapply cstored_self; eassumption.
      + (* the parameters are stored at `alloc x δ_hat`, hence approximated there *)
        eapply V_cstored_approx_vals_list; eauto.
        eapply cbinding_set_list_cstored; eauto.
      + eapply cbinding_set_list_cstored; eauto.
      + eapply Included_refl; eauto.
  Qed.

  Lemma fun_compat A c Γ e k f l xs :
    occurs_free e \subset FromList xs :|: (f |: Γ) ->
    well_annotated A c (FromList xs :|: (f |: Γ)) e ->
    well_annotated A c (f |: Γ) k ->
    well_annotated A c Γ (Efun f l xs e k).
  Proof.
    intros HS He [_ Hk].
    split; [exact (proj1 He) |].
    unfold E, E'.
    intros θ bdr δ β Rs Hθ Hescθ Hack Hbdr i ρ1 ρ2 HG j r Hj Hstep.
    subst A.
    destruct (bstep_fuel_inv Hstep) as [[-> ->] | [j' [-> Hfun]]].
    - exists 0, COOT, (Empty_set _); split; [constructor | exact I].
    - assert (Hsite : AVfun l f β xs e \in ai_str (θ c) (alloc f (atime_of c δ)))
        by (inv Hack; assumption).
      assert (Hbody : forall δ', (δ' \in ai_ctx (θ c) l) ->
        acheck (θ c) δ' (abenv_set_list xs δ' (abenv_set f δ' β)) e
          (ai_ret (θ c) (kalloc l β δ'))) by (inv Hack; assumption).
      assert (Hackk : acheck (θ c) (atime_of c δ) (abenv_set f (atime_of c δ) β) k Rs)
        by (inv Hack; assumption).
      assert (Hstepk : bstep_fuel (M.set f (Tag l (Vfun f ρ1 xs e)) ρ1) k j' r)
        by (inv Hfun; assumption).
      assert (HV : V θ i (Tag l (Vfun f ρ1 xs e)) (CTag (θ c) c l (CVfun f β ρ2 xs e))).
      { eapply Vfun_V; try eassumption; try reflexivity.
        - constructor; eapply WF_Vfun; [eapply G_wf_env_l; eassumption | exact HS].
        - constructor; [reflexivity | constructor; eapply G_wf_cenv_r; eassumption]. }
      assert (Hstored : cstored (θ c) c (alloc f (atime_of c δ)) (CTag (θ c) c l (CVfun f β ρ2 xs e)))
        by (apply cstored_self; exact Hsite).
      pose proof (V_cflows_approx_vals θ HV Hstored) as Happ.
      pose proof (G_set θ HG HV Happ (cescaped_defining _ _ _ _) Hstored) as HGk.
      apply (G_mono θ i (i - 1)) in HGk; [| lia].
      pose proof (Hk θ bdr δ _ Rs eq_refl Hescθ Hackk Hbdr _ _ _ HGk) as HEk.
      destruct (HEk j' r ltac:(lia) Hstepk) as [j2 [r2 [I2 [Hstep2 HR]]]].
      exists (S j2), r2, I2; split.
      + apply CbstepF_Step.
        * apply Cbstep_fun; assumption.
        * eapply cbstep_fuel_approx_res; eassumption.
        * eapply cbstep_fuel_approx_int; eassumption.
        * eapply cbstep_fuel_cresult; eassumption.
        * destruct bdr; [eapply cbstep_fuel_cboundary_res; eassumption | exact I].
      + replace (i - S j') with (i - 1 - j') by lia; exact HR.
  Qed.

  (* A value that the unit `c` hands over to another unit `c1`, through a
     variable whose value set escapes, has escaped from its own unit:
     - if it belongs to `c1`, there is nothing to show;
     - if it belongs to `c`, its exact site is in the value set of the
       variable, hence in `ai_esc (θ c)`, unless it had escaped already;
     - if it belongs to a third unit, it had escaped already. *)
  Lemma cescaped_handover {θ c avs v} :
    wf_cval θ v ->
    cescaped c v ->
    cflows (θ c) c avs v ->
    approx_vals avs v ->
    avs \subset ai_esc (θ c) ->
    forall c1, cescaped c1 v.
  Proof.
    intros Hwf Hesc Hfl Happrox Hsub c1.
    destruct v as [A' [c' l'] w].
    pose proof (wf_cval_CTag_inv Hwf) as [HA' _]; subst.
    destruct (Nat.eq_dec c' c1) as [Heq1 | Hneq1].
    - (* c1 is the defining unit *)
      subst c'.
      eauto using cescaped_defining.
    - destruct (Nat.eq_dec c' c) as [Heqc | Hneqc].
      + (* c is the defining unit: the value flows through `avs`, which escapes *)
        subst c'.
        unfold cescaped; intros _.
        unfold cflows in Hfl.
        destruct Hfl as [Hown _].
        destruct (Hown eq_refl) as [Hin | [Hin _]].
        * eapply aval_of_subset; eassumption.
        * exact Hin.
      + (* the value belongs to a third unit: it had escaped already *)
        unfold cescaped in *; intros _.
        exact (Hesc Hneqc).
  Qed.

  Lemma cescaped_handover_list {θ c c1 Γ β ρ xs vs} :
    wf_cenv θ ρ ->
    cescaped_env c Γ ρ ->
    cbinding_env (θ c) c Γ β ρ ->
    approx_env Γ (θ c) β ρ ->
    FromList xs \subset Γ ->
    Forall (fun x => aeval (θ c) β x \subset ai_esc (θ c)) xs ->
    get_list xs ρ = Some vs ->
    Forall (cescaped c1) vs.
  Proof.
    intros Hwf Hesc Hbind Happrox HΓ Hsub.
    revert vs HΓ.
    induction Hsub as [| x xs Hxsub Hsub IH]; simpl; intros vs HΓ Hget.
    - inv Hget; constructor.
    - destruct (M.get x ρ) as [v |] eqn:Hx; [| discriminate Hget].
      destruct (get_list xs ρ) as [vs' |] eqn:Hxs; [| discriminate Hget].
      inv Hget.
      assert (HxΓ : x \in Γ) by (apply HΓ; left; reflexivity).
      constructor.
      + eapply (@cescaped_handover _ c).
        * eapply wf_cenv_get; [exact Hwf | exact Hx].
        * eapply cescaped_env_get; [exact Hesc | exact HxΓ | exact Hx].
        * eapply cbinding_cflows; eauto.
        * eapply approx_env_get; [exact Happrox | exact HxΓ | exact Hx].
        * exact Hxsub.
      + eapply IH; eauto.
        intros y Hy; apply HΓ; right; exact Hy.
  Qed.

  Lemma G_cescaped_handover_list {θ c c1 i Γ ρ1 β2 ρ2 xs vs} :
    G θ c i Γ ρ1 β2 ρ2 ->
    FromList xs \subset Γ ->
    Forall (fun x => aeval (θ c) β2 x \subset ai_esc (θ c)) xs ->
    get_list xs ρ2 = Some vs ->
    Forall (cescaped c1) vs.
  Proof.
    intros HG.
    eapply cescaped_handover_list;
      [ eapply G_wf_cenv_r | eapply G_cescaped_env
      | eapply G_cbinding_env | eapply G_approx_env ]; eauto.
  Qed.

  (* `cbinding_handover` over an arbitrary value set `avs` holding `AVtop`. *)
  Lemma cflows_handover {θ c c1 avs v} :
    c1 <> c ->
    wf_cval θ v ->
    cescaped c v ->
    AVtop \in avs ->
    cflows (θ c1) c1 avs v.
  Proof.
    intros Hneq Hwf Hesc Htop.
    destruct v as [A' [c' l'] w].
    pose proof (wf_cval_CTag_inv Hwf) as [HA' _].
    subst A'.
    unfold cflows, cescaped in *.
    split.
    - intros Heq; subst c'.
      right; split; [apply Hesc; exact Hneq | exact Htop].
    - intros _; exact Htop.
  Qed.

  Lemma cstored_handover {θ c c1 a v} :
    c1 <> c ->
    wf_cval θ v ->
    cescaped c v ->
    AVtop \in ai_str (θ c1) a ->
    cstored (θ c1) c1 a v.
  Proof.
    intros Hneq Hwf Hesc Htop.
    eapply cflows_cstored; eauto.
    eapply cflows_handover; eauto.
  Qed.

  (* A value handed over by the unit `c` to another unit `c1`, at a parameter
     whose value set contains `AVtop`, is bound as `cbinding` requires:
     - a closure of `c1` itself comes back from the context, so it has escaped
       from `c1` and `AVtop` stands for it at the parameter;
     - any other value is foreign to `c1`, hence approximated by `AVtop`. *)
  Lemma cbinding_handover {θ a c c1 x β v} :
    c1 <> c ->
    wf_cval θ v ->
    cescaped c v ->
    abenv_get β x = Some a ->
    AVtop \in ai_str (θ c1) a ->
    cbinding (θ c1) c1 β x v.
  Proof.
    intros Hneq Hwf Hesc Habenv Htop.
    unfold cbinding.
    eexists; split; eauto.
    eapply cstored_handover; eauto.
  Qed.

  (* The parameters [xs] are read in the callee's scope
     [abenv_set_list xs δ β], where each of them is bound in the entry
     context [δ]; this is the form `escapes_ok` provides. *)
  Lemma cbinding_handover_list {θ c c1 xs vs δ β} :
    c1 <> c ->
    Forall (wf_cval θ) vs ->
    Forall (cescaped c) vs ->
    (forall x,
        List.In x xs ->
        AVtop \in ai_str (θ c1) (alloc x δ)) ->
    (forall x,
        List.In x xs ->
        abenv_get β x = Some (alloc x δ)) ->
    length xs = length vs ->
    Forall2 (cbinding (θ c1) c1 β) xs vs.
  Proof.
    intros Hneq Hwf Hesc Htop Hbeta Hlen.
    revert vs Hwf Hesc Htop Hbeta Hlen.
    induction xs as [| x xs IH]; intros vs Hwf Hesc Htop Hbeta Hlen; simpl in Hlen.
    - destruct vs as [| v vs]; [constructor | discriminate Hlen].
    - destruct vs as [| v vs]; [discriminate Hlen |].
      inv Hwf; inv Hesc.
      constructor.
      + eapply cbinding_handover; eauto.
        eapply Hbeta; eauto.
        eapply in_eq; eauto.
        eapply Htop; eauto.
        eapply in_eq; eauto.
      + eapply IH; eauto; intros.
        apply Htop; eauto. right; auto.
        apply Hbeta; eauto. right; auto.
  Qed.

  (* A result returned by the unit `c` into an escaping return set `Rs1` is
     handed over to the unit `c1`, which receives it into `Rs` as an unknown
     value (`AVtop ∈ Rs`). *)
  Lemma cresult_handover {θ c c1 Rs1 Rs r} :
    c1 <> c ->
    wf_cres θ r ->
    approx_res Rs1 r ->
    cresult c (θ c) Rs1 r ->
    Rs1 \subset ai_esc (θ c) ->
    AVtop \in Rs ->
    cresult c1 (θ c1) Rs r.
  Proof.
    intros Hneq Hwf Happrox Hok Hsub Htop.
    destruct r as [| v | site fl].
    - exact I.
    - pose proof (wf_cres_wf_cval Hwf) as Hwfv.
      destruct Hok as [Hesc Hfl].
      assert (Happrox_v : approx_vals Rs1 v)
        by (inv Happrox; eexists; split; eauto).
      split.
      + exact (cescaped_handover Hwfv Hesc Hfl Happrox_v Hsub c1).
      + exact (cflows_handover Hneq Hwfv Hesc Htop).
    - apply wf_cres_cresult_error; exact Hwf.
  Qed.

  Lemma app_compat A Γ xs f l c :
    escapes_ok A ->
    (f \in Γ) ->
    (FromList xs \subset Γ) ->
    well_annotated A c Γ (Eapp f l xs).
  Proof.
    unfold well_annotated, E, E'.
    intros HescA Hf Hxs.
    split; [exact HescA |].
    intross θ bdr δ β Rs Heqθ Hescθ Hack Hbdr; simpl.

    inv H1.
    - fcrush.
    -
      inv Hack; inv H2.
      unfold aapply, aapply_one in H9.
      destruct H9 as [Hint Hext].

      edestruct (G_get _ H f) as [fv2 [Heqfv2 HV]]; eauto.
      destruct i.
      inv H0.
      pose proof HV as HV'.
      destruct fv2; destruct c1; destruct c2; simpl in HV; invc.
      2 : { fcrush. }
      2 : { fcrush. }
      destruct HV as [Hwf1 [Hwf2 [Heql [Heqf [Heqxs [Heqe [Haenv [Hesc_t [Hloc_t HV]]]]]]]]]; subst; invc.

      rename a into A0.
      rename a0 into β0.
      rename l1 into xs0.

      edestruct (G_get_list _ H xs vs) as [vs2 [Heqvs2 Vvs]]; eauto; invc.

      rename v into v0.
      destruct (set_lists_length3 (M.set v0 (CTag A0 c1 l0 (CVfun v0 β0 t xs0 e0)) t) xs0 vs2) as [ρ4 Heqρ4].
      unfold clval in *.
      rewrite (set_lists_length_eq _ _ _ _ H11); auto.
      eapply Forall2_length; eauto.

      (* the call has the callee's arity *)
      assert (Hlen_call : length xs = length xs0).
      { unfold var in *.
        rewrite (get_list_length_eq _ _ _ Heqvs2); symmetry.
        exact (set_lists_length_eq _ _ _ _ Heqρ4). }

      pose proof (approx_env_get (G_approx_env _ H) Hf Heqfv2) as Happ2.
      pose proof (cescaped_env_get _ _ (G_cescaped_env _ H) Hf Heqfv2) as Hesc2.
      pose proof (cbinding_env_get _ _ (G_cbinding_env _ H) Hf Heqfv2) as Hbind2.

      assert (Hcbinding_xs : Forall2 (cbinding (θ c) c β) xs vs2).
      { eapply cbinding_env_get_list; [eapply G_cbinding_env; eauto | exact Hxs | exact Heqvs2]. }

      unfold cbinding, aval_of in Hbind2.
      destruct Hbind2 as [af [Haf Hbind2]].
      unfold cstored, cflows in Hbind2.

      (* the callee is recorded at its entry context, and that entry context is
         recorded for its body: from the static check of the call site for a
         known callee, and from `escapes_ok` for an escaped one *)
      assert (Hentry : (AVfun l0 v0 β0 xs0 e0 \in ai_str A0 (alloc v0 (atime_of c1 (tick (c, l) δ)))) /\
                       (atime_of c1 (tick (c, l) δ) \in ai_ctx A0 l0)).
      { pose proof Hwf2 as Hwf'; inv Hwf'.

        destruct (Nat.eq_dec c1 c) as [Heqc | Hneqc]; subst.
        + destruct Hbind2 as [Hbind2 _].
          destruct (Hbind2 eq_refl).
          * simpl in H1.
            edestruct (Hint (AVfun l0 v0 β0 xs0 e0)) as [Hctx [Henv _]]; eauto.
            eapply ai_str_subset_aeval; eauto.
            rewrite atime_of_internal; split; assumption.
          * destruct H1 as [Hesc Htop].
            simpl in Hesc.
            edestruct Hext as [_ [_ Hfun_esc]]; eauto.
            eapply ai_str_subset_aeval; eauto.
            edestruct (Hfun_esc (AVfun l0 v0 β0 xs0 e0)) as [Hctx [Henv _]]; eauto.
            rewrite atime_of_internal; split; assumption.
        + unfold cbinding, cflows in Hbind2.
          destruct Hbind2 as [_ Hbind2].
          specialize (Hbind2 Hneqc).

          unfold cescaped in Hesc2.
          specialize (Hesc2 Hneqc).
          simpl in Hesc2.

          (* foreign call: the closure has escaped from its unit [c1], so by
             [escapes_ok (θ c1)] it is recorded at every entry context *)
          unfold analysis_context_escape_ok, escapes_ok in Hescθ.
          destruct (Hescθ c1) as [_ [Hesc_fun _]].
          rewrite atime_of_external in *; try lia.
          destruct (Hesc_fun _ _ _ _ _ Hesc2 (atime_of c1 δ)) as [Hctx [Henv _]].
          split; auto.
      }
      destruct Hentry as [Hsite Hctx].

      (* Induction Step *)
      assert (HE : E θ A0 c1 (negb (c1 =? c)) (i - (i - i)) ρ'' (tick (c, l) δ) (abenv_set_list xs0 (atime_of c1 (tick (c, l) δ)) (abenv_set v0 (atime_of c1 (tick (c, l) δ)) β0)) ρ4 e0 (ai_ret A0 (kalloc l0 β0 (atime_of c1 (tick (c, l) δ))))).
      {
        eapply (HV _ i c _ vs vs2); eauto.
        - apply V_mono_Forall with (S i); auto; lia.

        - destruct (Nat.eq_dec c1 c) as [Heqc | Hneqc].
          + (* internal call *)
            subst c1.
            eapply cescaped_env_get_list; [eapply G_cescaped_env; eauto | exact Hxs | exact Heqvs2].
          + (* foreign call: the caller approximates the callee by `AVtop`, so its arguments escape *)
            destruct Hbind2 as [_ Htop].
            specialize (Htop Hneqc).

            assert (Htop' : Ensembles.In aval (aeval (θ c) β f) AVtop) by (eapply ai_str_subset_aeval; eauto).
            destruct (Hext Htop') as [Hargs _].
            eapply G_cescaped_handover_list; eauto.

        - destruct (Nat.eq_dec c1 c) as [Heqc | Hneqc]; subst.
          + pose proof Hwf2 as Hwf'; inv Hwf'.

            destruct Hbind2 as [Hfown _].

            destruct (Hfown eq_refl) as [Hin | [Hesc Htop]].
            * edestruct (Hint (AVfun l0 v0 β0 xs0 e0)) as [_ [_ [Hsub _]]]; eauto.
              simpl in Hin.
              eapply ai_str_subset_aeval; eauto.
              rewrite atime_of_internal.
              eapply (cbinding_aeval_subset_list xs0); eauto.
            * assert (Htop' : Ensembles.In aval (aeval (θ c) β f) AVtop) by (eapply ai_str_subset_aeval; eauto).
              destruct (Hext Htop') as [_ [_ Hesc_fun]].
              destruct (Hesc_fun _ Hesc Hlen_call) as [_ [_ [Hsub _]]].
              rewrite atime_of_internal.
              eapply (cbinding_aeval_subset_list xs0); eauto.

          + destruct Hbind2 as [_ Hforeign].
            specialize (Hforeign Hneqc).

            assert (Htop' : Ensembles.In aval (aeval (θ c) β f) AVtop) by (eapply ai_str_subset_aeval; eauto).
            destruct (Hext Htop') as [Hargs [HRs Hesc_fun]].
            (* the parameters belong to the callee's unit: its closure has
               escaped, so by `escapes_ok` every parameter holds `AVtop` *)
            pose proof (wf_cval_CTag_inv Hwf2) as [HA0 _].
            subst A0.

            assert (Hfesc : AVfun l0 v0 β0 xs0 e0 \in ai_esc (θ c1)).
            { unfold cescaped, aval_of in Hesc2.
              exact (Hesc2 Hneqc). }

            unfold analysis_context_escape_ok, escapes_ok in Hescθ.
            destruct (Hescθ c1) as [_ [Hesc_ok _]].
            specialize (Hesc_ok _ _ _ _ _ Hfesc).

            rewrite atime_of_external in *; eauto.
            (* every parameter holds `AVtop` in the callee's scope, where it is
               bound in the entry context *)
            destruct (Hesc_ok (atime_of c1 δ)) as [_ [_ [Hparams _]]].

            eapply (cbinding_handover_list Hneqc); eauto.
            * eapply wf_cenv_get_list; eauto.
              eapply G_wf_cenv_r; eauto.
            * eapply cescaped_env_get_list; eauto.
              eapply G_cescaped_env; eauto.
            * intros x Hin.
              specialize (Hparams _ Hin).
              rewrite abenv_get_set_list_in; auto.
            * eapply set_lists_length_eq; eauto.
      }

      apply (E_mono θ _ i) in HE; try lia.
      unfold E, E' in HE.
      destruct (HE c0 r1) as [j2 [r2 [I2 [He0 Rr]]]]; try lia; auto.
      inv Hwf2.
      destruct (Nat.eq_dec c1 c); subst.
      + (* internal module *)
        assert (Hb : negb (c =? c) = false) by (hauto use: Nat.eqb_eq unfold: negb, color).
        rewrite Hb in He0.

        exists (S j2), r2, (((c, l0), (c, l)) |: I2); split; eauto.

        pose proof (approx_env_get_list (G_approx_env _ H) _ _ Hxs Heqvs2) as Happrox_xs.

        unfold cbinding, cflows, aval_of in Hbind2.
        destruct Hbind2 as [Hown _].
        specialize (Hown eq_refl).

        (* the arguments are bound at the parameters *)
        assert (Hbind_params :
                 Forall2 (cbinding (θ c) c
                            (abenv_set_list xs0 (atick l (atime_of c δ))
                               (abenv_set v0 (atick l (atime_of c δ)) β0))) xs0 vs2).
        { destruct Hown as [Hin | [Hesc Htop]].
          - edestruct (Hint (AVfun l0 v0 β0 xs0 e0)) as [_ [_ [Hparas _]]]; eauto.
            eapply ai_str_subset_aeval; eauto.
            eapply (cbinding_aeval_subset_list xs0); eauto.
          - assert (Htop' : Ensembles.In aval (aeval (θ c) β f) AVtop) by (eapply ai_str_subset_aeval; eauto).
            destruct (Hext Htop') as [_ [_ Hesc_fun]].
            destruct (Hesc_fun _ Hesc Hlen_call) as [_ [_ [Hparas _]]].
            eapply (cbinding_aeval_subset_list xs0); eauto. }

        (* what the callee may return can be returned from this call site *)
        assert (Hret : ai_ret (θ c) (kalloc l0 β0 (atick l (atime_of c δ))) \subset Rs).
        { destruct Hown as [Hin | [Hesc Htop]].
          - edestruct (Hint (AVfun l0 v0 β0 xs0 e0)) as [_ [_ [_ Hsub]]]; eauto.
            eapply ai_str_subset_aeval; eauto.
          - assert (Htop' : Ensembles.In aval (aeval (θ c) β f) AVtop) by (eapply ai_str_subset_aeval; eauto).
            destruct (Hext Htop') as [_ [_ Hesc_fun]].
            destruct (Hesc_fun _ Hesc Hlen_call) as [_ [_ [_ Hsub]]]; auto. }

        assert (Hok : cresult c (θ c) Rs r2).
        {
          eapply cresult_subset; eauto.
          rewrite <- atime_of_internal in *.
          eapply cbstep_fuel_cresult; eauto.
        }

        rewrite atime_of_internal in *.
        econstructor; eauto.
        * assert (approx_res (ai_ret (θ c) (kalloc l0 β0 (atick l (atime_of c δ)))) r2) by eauto using cbstep_fuel_approx_res.
          eapply approx_res_subset; eauto.

        * assert (HI2 : approx_int c (ai_int (θ c)) I2) by eauto using cbstep_fuel_approx_int.
          apply approx_int_add_internal; [| exact HI2].
          unfold aelim_fun_int in H8.
          destruct Hown as [Hin | [Hesc Htop]].
          -- destruct H8 as [HI _].
             eapply (HI (AVfun l0 v0 β0 xs0 e0)); eauto.
             eapply ai_str_subset_aeval; eauto.
          -- destruct H8 as [_ HEx].
             assert (Htop' : Ensembles.In aval (aeval (θ c) β f) AVtop) by (eapply ai_str_subset_aeval; eauto).
             eapply (HEx Htop'); eauto.

        * (* the result crosses the boundary if `Rs` escapes *)
          destruct bdr; [| exact I].
          eapply (cresult_cboundary θ c Rs);
            [ eapply R_wf_cres_r; eauto
            | exact Hok
            | assumption ].

      + (* foreign module *)
        assert (Hb : negb (c1 =? c) = true).
        {
          hauto lq: on use: Nat.eqb_neq, Nat.eqb_sym unfold: negb, color.
        }
        rewrite Hb in He0.

        exists (S j2), r2, (((c1, l0), (c, l)) |: I2); split; eauto.
        assert (Hafv : (AVfun l0 v0 β0 xs0 e0) \in (ai_esc (θ c1))).
        {
          pose proof (cescaped_env_get f _ (G_cescaped_env _ H) Hf Heqfv2) as Hf_esc.
          unfold cescaped, aval_of in Hf_esc; eauto.
        }

        unfold cbinding, cflows, aval_of in Hbind2.
        destruct Hbind2 as [_ Hforeign].
        specialize (Hforeign n).

        (* the callee returns into `ai_ret (θ c1) l0`, which escapes from
           `c1`, and the caller receives the result as unknown *)
        assert (Hwf_r2 : wf_cres θ r2).
        { eapply R_wf_cres_r; eauto. }
        assert (Hok : cresult c (θ c) Rs r2).
        { destruct (Hescθ c1) as [_ [Hesc_ok _]].
          destruct (Hesc_ok _ _ _ _ _ Hafv (atime_of c1 δ)) as [_ [_ [_ Hret_esc]]].
          assert (Htop' : Ensembles.In aval (aeval (θ c) β f) AVtop) by (eapply ai_str_subset_aeval; eauto).
          destruct (Hext Htop') as [_ [HRs _]].

          eapply (cresult_handover
                    (Rs1 := ai_ret (θ c1) (kalloc l0 β0 (atime_of c1 (tick (c, l) δ))))
                    (not_eq_sym n)); eauto.
          eapply cbstep_fuel_approx_res; eauto.
          eapply cbstep_fuel_cresult; eauto.
          rewrite atime_of_external; auto.
        }

        econstructor; eauto.
        * eapply Cbstep_app_External; eauto.
          -- first [ sfirstorder
                   | destruct (Hescθ c1) as [Helim _]; exact (Helim _ Hafv) ].

          -- assert (Htop' : Ensembles.In aval (aeval (θ c) β f) AVtop) by (eapply ai_str_subset_aeval; eauto).
             destruct (Hext Htop') as [Hargs _].
             eapply G_cescaped_handover_list; eauto.

          -- eapply approx_env_subset; [| apply occurs_free_fun_fv].

            (* the callee's environment, at the free variables of its body *)
             assert (Happrox : approx_env (v0 |: fun_fv v0 xs0 e0) (θ c1)
                                          (abenv_set v0 (atick l_top_elim (atime_of c1 δ)) β0)
                                          (M.set v0 (CTag (θ c1) c1 l0 (CVfun v0 β0 t xs0 e0)) t)).
             {
               apply approx_env_set; eauto.
               (* the closure is approximated by its own site, recorded at [v0] *)
               eapply V_approx_val_self; [exact HV' |].
               destruct (Hescθ c1) as [_ [Hesc_ok _]].
               destruct (Hesc_ok _ _ _ _ _ Hafv (atime_of c1 δ))
                 as [_ [Hsite_top _]]; exact Hsite_top.
             }
             eapply (approx_env_set_lists _ Happrox xs0 vs2); [| exact Heqρ4].
             eapply set_lists_approx_top; eauto.

             intros.
             destruct (Hescθ c1) as [_ [Hesc_ok _]].
             edestruct Hesc_ok with (δ := (atime_of c1 δ)) as [_ [_ [Harg _]]]; eauto.
          -- rewrite atime_of_external in *; auto.

        * (* the result of a foreign call is unknown to the caller: `AVtop ∈ Rs` *)
          assert (Htop' : Ensembles.In aval (aeval (θ c) β f) AVtop) by (eapply ai_str_subset_aeval; eauto).
          destruct (Hext Htop') as [_ [HRs _]].
          destruct r2 as [| v2 | site fl].
          -- apply Approx_OOT.
          -- eapply Approx_res; [exact HRs | constructor].
          -- apply Approx_err.

        * assert (Hltop : (l_top_intro, l) \in (ai_int (θ c))).
          {
            unfold aelim_fun_int in H8.
            destruct H8 as [HI _].
            assert (Htop' : Ensembles.In aval (aeval (θ c) β f) AVtop) by (eapply ai_str_subset_aeval; eauto).
            eapply (HI _ Htop'); eauto.
          }

          apply approx_int_add.
          -- apply approx_int_singleton.
             ++ intros Heq _; exfalso; exact (n Heq).
             ++ intros Heq _; exfalso; exact (n Heq).
             ++ intros _ _; exact Hltop.
          -- (* the interactions collected by the callee, as seen by our unit *)
            eapply cbstep_fuel_approx_int_handover; eauto.
            destruct (wf_cenv_callee (G_wf_cenv_r _ H) Heqfv2 Heqvs2 Heqρ4) as [HΘ1 Henv4]; eauto.

        * (* the result crosses the boundary if `Rs` escapes *)
          destruct bdr; [| exact I].
          eapply (cresult_cboundary θ c Rs);
            [ exact Hwf_r2
            | exact Hok
            | assumption ].
  Qed.

  Lemma prim_compat A c Γ x li le p ys k :
    FromList ys \subset Γ ->
    well_annotated A c (x |: Γ) k ->
    well_annotated A c Γ (Eprim x li le p ys k).
  Proof.
    intros Hys [HescA Hk].
    split; [exact HescA |].
    unfold E, E'.
    intros θ bdr δ β Rs Hθ Hescθ Hack Hbdr i ρ1 ρ2 HG j r Hj Hstep.
    subst A.
    destruct (bstep_fuel_inv Hstep) as [[-> ->] | [j' [-> Hprim]]].
    - exists 0, COOT, (Empty_set _); split; [constructor | exact I].
    - destruct (acheck_prim_inv Hack) as [Helim [Hout Hackk]].
      destruct (bstep_prim_inv Hprim) as [vs1 [Hget1 Hrun]].
      destruct (G_get_list θ HG ys vs1 Hys Hget1) as [vs2 [Hget2 HVs]].
      assert (Hwf : Forall (wf_cval θ) vs2) by (eapply V_wf_cval_Forall_r; eauto).
      assert (Hbind : Forall2 (cbinding (θ c) c β) ys vs2).
      { eapply cbinding_env_get_list; [eapply G_cbinding_env; eauto | exact Hys | exact Hget2]. }
      assert (Hesc : Forall (cescaped c) vs2).
      { eapply cescaped_env_get_list; [eapply G_cescaped_env; eauto | exact Hys | exact Hget2]. }
      pose proof (prim_operands_escape Hescθ Hwf Hesc) as Hoperands.
      pose proof (prim_int_here Hwf Hbind Helim) as Hint.
      destruct (prim_args_witness Hbind Hwf) as [avs [Hin Hargs]].
      destruct (Hout _ Hin) as [Hvals Herrs].
      destruct Hrun as [[v1 [Hp Hstepk]] | [fl [Hp [-> ->]]]].
      + destruct (cpstep_V θ (c := c) HVs Hp) as [v2 [Hcp HV]].
        pose proof (cflows_subset (aprim_res_sound Hargs Hcp) Hvals) as Hstored.
        pose proof (cpstep_cescaped Hesc Hcp) as Hescaped.
        pose proof (V_cflows_approx_vals θ HV Hstored) as Happ.
        pose proof (G_set θ HG HV Happ Hescaped Hstored) as HGk.
        apply (G_mono θ i (i - 1)) in HGk; [| lia].
        pose proof (Hk θ bdr δ _ Rs eq_refl Hescθ Hackk Hbdr _ _ _ HGk) as HEk.
        destruct (HEk j' r ltac:(lia) Hstepk) as [j2 [r2 [I2 [Hstep2 HR]]]].
        exists (S j2), r2, (prim_int c le vs2 :|: I2); split.
        * apply CbstepF_Step.
          -- eapply Cbstep_prim; eassumption.
          -- eapply cbstep_fuel_approx_res; eassumption.
          -- apply approx_int_union; [exact Hint | eapply cbstep_fuel_approx_int; eassumption].
          -- eapply cbstep_fuel_cresult; eassumption.
          -- destruct bdr; [eapply cbstep_fuel_cboundary_res; eassumption | exact I].
        * replace (i - S j') with (i - 1 - j') by lia; exact HR.
      + pose proof (cpstep_V θ (c := c) HVs Hp) as Hcp.
        pose proof (Herrs _ (aprim_err_sound Hargs Hcp)) as Herr.
        exists 1, (CErr (c, le) fl), (prim_int c le vs2); split.
        * apply CbstepF_Step.
          -- eapply Cbstep_prim_err; eassumption.
          -- constructor.
          -- exact Hint.
          -- simpl; intros _; exact Herr.
          -- destruct bdr; exact I.
        * split; [reflexivity | constructor; exact Herr].
  Qed.

  Lemma fundamental_property {A c Γ e}:
    escapes_ok A ->
    well_scoped Γ e ->
    well_annotated A c Γ e.
  Proof.
    intros HescA H.
    induction H; intros.
    - eapply ret_compat; eauto.
    - eapply fun_compat; eauto.
      eapply well_scoped_inv; eauto.
    - eapply app_compat; eauto.
    (* AI work *)
    - (* eapply letapp_compat; eauto. *)
      admit.
    - (* eapply constr_compat; eauto. *)
      admit.
    - (* eapply proj_compat; eauto. *)
      admit.
    - eapply prim_compat; eauto.
    - (* eapply case_nil_compat; eauto. *)
      admit.
    - (* eapply case_cons_compat; eauto.*)
      admit.
  Admitted.

End Compat.

(* Top Level *)
(* The top-level consists of two phases: coloring and running. *)

(* Top-level Compilation Unit & Linking *)
(* This is what an analysis should annotate the compilation unit with *)
Inductive cexp : Type :=
| CEunit : analysis_result -> avals -> exp -> cexp
| CElink : var -> cexp -> cexp -> cexp.

Hint Constructors cexp : core.

(* Linking *)
Definition clink x e1 e2 : cexp := CElink x e1 e2.

(* `A` is the analysis result of one of the units of `ce`. *)
Inductive has_unit : cexp -> analysis_result -> Prop :=
| Has_unit_unit :
  forall A Rs e,
    has_unit (CEunit A Rs e) A

| Has_unit_link1 :
  forall x ce1 ce2 A,
    has_unit ce1 A ->
    has_unit (CElink x ce1 ce2) A

| Has_unit_link2 :
  forall x ce1 ce2 A,
    has_unit ce2 A ->
    has_unit (CElink x ce1 ce2) A.

Hint Constructors has_unit : core.

Inductive occurs_free_top : cexp -> vars :=
| Free_cexp :
  forall e A Rs x,
    occurs_free e x ->
    occurs_free_top (CEunit A Rs e) x

| Free_clink1 :
  forall v x e1 e2,
    occurs_free_top e1 x ->
    occurs_free_top (CElink v e1 e2) x

| Free_clink2 :
  forall v x e1 e2,
    v <> x ->
    occurs_free_top e2 x ->
    occurs_free_top (CElink v e1 e2) x.

Hint Constructors occurs_free_top : core.

Lemma occurs_free_top_cexp A Rs e :
  (occurs_free_top (CEunit A Rs e)) <--> (occurs_free e).
Proof. split; unfold Ensembles.Included, Ensembles.In; fcrush. Qed.

(* Phase 1: Coloring *)
(* Colored Linking Tree *)
(* The result of the preprocessing step.  A `cexp` is colorless: a unit only
   declares the internal labels it claims.  Colors are artificial names handed
   out once, at link time, so that the *dynamic* semantics can tell two units
   apart; nothing in a unit's own source mentions them. *)
Inductive ccexp : Type :=
| CCunit : color -> analysis_result -> avals -> exp -> ccexp
| CClink : var -> ccexp -> ccexp -> ccexp.

Hint Constructors ccexp : core.

(* `coloring c1 ce c2 cce` hands the colors `c1, c1+1, ..., c2-1` to the units
   of `ce`, left to right.  The counter is the whole point: it makes the
   assignment *injective*, which is exactly what `interaction_sound` leans on
   when it concludes, from two labels sharing a color, that they are governed
   by one and the same internal set. *)
Inductive coloring : color -> cexp -> color -> ccexp -> Prop :=
| Coloring_unit :
  forall c A Rs e,
    coloring c (CEunit A Rs e) (S c) (CCunit c A Rs e)

| Coloring_link :
  forall c1 c2 c3 x e1 e2 cce1 cce2,
    coloring c1 e1 c2 cce1 ->
    coloring c2 e2 c3 cce2 ->
    coloring c1 (CElink x e1 e2) c3 (CClink x cce1 cce2).

Hint Constructors coloring : core.

(* `(c, A)` is one of the units of `cce`. *)
Inductive has_cunit : ccexp -> color -> analysis_result -> Prop :=
| Has_cunit_unit :
  forall A Rs c e,
    has_cunit (CCunit c A Rs e) c A

| Has_cunit_link1 :
  forall x cce1 cce2 c A,
    has_cunit cce1 c A ->
    has_cunit (CClink x cce1 cce2) c A

| Has_cunit_link2 :
  forall x cce1 cce2 c A,
    has_cunit cce2 c A ->
    has_cunit (CClink x cce1 cce2) c A.

Hint Constructors has_cunit : core.

Lemma coloring_mono {c1 ce c2 cce} :
  coloring c1 ce c2 cce ->
  c1 <= c2.
Proof. intros Hcol; induction Hcol; lia. Qed.

Lemma coloring_range {c1 ce c2 cce} :
  coloring c1 ce c2 cce ->
  forall c A, has_cunit cce c A -> c1 <= c < c2.
Proof.
  intros Hcol.
  induction Hcol as [c A e | c1 c2 c3 x e1 e2 cce1 cce2 Hc1 IH1 Hc2 IH2];
    intros c0 A0 Hunit.
  - inv Hunit; lia.
  - inv Hunit.
    + match goal with
      | [Hu : has_cunit cce1 c0 A0 |- _] => destruct (IH1 c0 A0 Hu) as [Hlo Hhi]
      end.
      pose proof (coloring_mono Hc2) as Hm; lia.
    + match goal with
      | [Hu : has_cunit cce2 c0 A0 |- _] => destruct (IH2 c0 A0 Hu) as [Hlo Hhi]
      end.
      pose proof (coloring_mono Hc1) as Hm; lia.
Qed.

(* Distinct units get distinct colors, so a color names at most one unit. *)
Lemma coloring_unique {c1 ce c2 cce} :
  coloring c1 ce c2 cce ->
  forall c A A',
    has_cunit cce c A ->
    has_cunit cce c A' ->
    A = A'.
Proof.
  intros Hcol.
  induction Hcol as [c A e | c1 c2 c3 x e1 e2 cce1 cce2 Hc1 IH1 Hc2 IH2];
    intros c0 A0 A0' Hu Hu'.
  - inv Hu; inv Hu'; reflexivity.
  - inv Hu; inv Hu'.
    + match goal with
      | [Ha : has_cunit cce1 c0 A0, Hb : has_cunit cce1 c0 A0' |- _] =>
          exact (IH1 c0 A0 A0' Ha Hb)
      end.
    + exfalso.
      match goal with
      | [Ha : has_cunit cce1 c0 A0, Hb : has_cunit cce2 c0 A0' |- _] =>
          destruct (coloring_range Hc1 c0 A0 Ha) as [Hlo Hhi];
          destruct (coloring_range Hc2 c0 A0' Hb) as [Hlo' Hhi']
      end; lia.
    + exfalso.
      match goal with
      | [Ha : has_cunit cce2 c0 A0, Hb : has_cunit cce1 c0 A0' |- _] =>
          destruct (coloring_range Hc2 c0 A0 Ha) as [Hlo Hhi];
          destruct (coloring_range Hc1 c0 A0' Hb) as [Hlo' Hhi']
      end; lia.
    + match goal with
      | [Ha : has_cunit cce2 c0 A0, Hb : has_cunit cce2 c0 A0' |- _] =>
          exact (IH2 c0 A0 A0' Ha Hb)
      end.
Qed.

(* `Θ` agrees with the coloring of `cce`. *)
Definition analysis_context_of (Θ : analysis_context) (cce : ccexp) : Prop :=
  forall c A, has_cunit cce c A -> A = Θ c.

(* Every colorless unit tree can be colored, starting from any color. *)
Lemma coloring_exists c1 ce :
  exists c2 cce, coloring c1 ce c2 cce.
Proof.
  revert c1.
  induction ce as [A Rs e | x ce1 IH1 ce2 IH2]; intros c1.
  - exists (S c1), (CCunit c1 A Rs e); constructor.
  - destruct (IH1 c1) as [c2 [cce1 Hc1]].
    destruct (IH2 c2) as [c3 [cce2 Hc2]].
    exists c3, (CClink x cce1 cce2); econstructor; eassumption.
Qed.

Lemma cexp_has_unit ce :
  exists A, has_unit ce A.
Proof.
  induction ce as [A Rs e | x ce1 IH1 ce2 IH2].
  - exists A; constructor.
  - destruct IH1 as [A HA]; exists A; apply Has_unit_link1; exact HA.
Qed.

(* A context agreeing with the coloring, falling back to `d` on colors that
   name no unit. *)
Lemma coloring_context {c1 ce c2 cce} :
  coloring c1 ce c2 cce ->
  forall d,
    escapes_ok d ->
    (forall A, has_unit ce A -> escapes_ok A) ->
    exists θ,
      analysis_context_of θ cce /\
      analysis_context_escape_ok θ.
Proof.
  intros Hcol.
  induction Hcol as [c A Rs e | c1 c2 c3 x e1 e2 cce1 cce2 Hc1 IH1 Hc2 IH2];
    intros d Hd Hesc.
  - exists (fun c' => if Nat.eqb c' c then A else d); split.
    + intros c' A' Hu; inv Hu.
      cbn beta; rewrite Nat.eqb_refl; reflexivity.
    + intros c'; cbn beta.
      destruct (Nat.eqb c' c); [apply Hesc; constructor | exact Hd].
  - destruct (IH1 d Hd (fun A HA => Hesc A (Has_unit_link1 x e1 e2 A HA)))
      as [θ1 [Hof1 Hok1]].
    destruct (IH2 d Hd (fun A HA => Hesc A (Has_unit_link2 x e1 e2 A HA)))
      as [θ2 [Hof2 Hok2]].
    exists (fun c' => if Nat.ltb c' c2 then θ1 c' else θ2 c'); split.
    + intros c' A' Hu; inv Hu; cbn beta.
      * match goal with
        | [Hu1 : has_cunit cce1 c' A' |- _] =>
            destruct (coloring_range Hc1 c' A' Hu1) as [_ Hhi];
            destruct (Nat.ltb c' c2) eqn:Hb;
            [exact (Hof1 c' A' Hu1)
            | exfalso; pose proof (proj1 (Nat.ltb_ge c' c2) Hb); lia]
        end.
      * match goal with
        | [Hu2 : has_cunit cce2 c' A' |- _] =>
            destruct (coloring_range Hc2 c' A' Hu2) as [Hlo _];
            destruct (Nat.ltb c' c2) eqn:Hb;
            [exfalso; pose proof (proj1 (Nat.ltb_lt c' c2) Hb); lia
            | exact (Hof2 c' A' Hu2)]
        end.
    + intros c'; cbn beta.
      destruct (Nat.ltb c' c2); [apply Hok1 | apply Hok2].
Qed.

Lemma coloring_closed ce :
  occurs_free_top ce \subset (Empty_set _) ->
  (forall A, has_unit ce A -> escapes_ok A) ->
  exists cce c1 c2 θ,
    coloring c1 ce c2 cce /\
    analysis_context_of θ cce /\
    analysis_context_escape_ok θ.
Proof.
  intros Hclose Hesc.
  destruct (coloring_exists 0 ce) as [c2 [cce Hcol]].
  destruct (cexp_has_unit ce) as [d Hd].
  destruct (coloring_context Hcol d (Hesc d Hd) Hesc) as [θ [Hof Hok]].
  exists cce, 0, c2, θ; auto.
Qed.

(* A value crossing the boundary has escaped, whoever holds it. *)
Lemma cboundary_cescaped {c v} :
  cboundary v ->
  cescaped c v.
Proof.
  intros Htop.
  destruct v as [A' [c' l'] w].
  unfold cboundary in Htop.
  unfold cescaped; intros _; exact Htop.
Qed.

Lemma cboundary_cescaped_list {c vs} :
  Forall cboundary vs ->
  Forall (cescaped c) vs.
Proof. intros H; induction H; constructor; eauto using cboundary_cescaped. Qed.

(* A value crossing the boundary is bound as `cbinding` requires at a
     variable holding `AVtop`: foreign values are stood for by `AVtop`, and the
     unit's own values coming back have escaped. *)
Lemma cboundary_cbinding {θ c x β v} :
  wf_cval θ v ->
  cboundary v ->
  (AVtop \in aeval (θ c) β x) ->
  cbinding (θ c) c β x v.
Proof.
  intros Hwf Hesc Hx.
  destruct v as [A' [c' l'] w].
  pose proof (wf_cval_CTag_inv Hwf) as [HA' _].
  subst A'.
  unfold cboundary in Hesc.
  unfold aeval, Ensembles.In in Hx.
  destruct Hx as [Ha [Hgeta Htop']].
  unfold cbinding, cstored, cflows.
  eexists; split; eauto.
  split.
  - intros Heq; subst c'.
    right; split; [exact Hesc | exact Htop'].
  - intros _; exact Htop'.
Qed.

Lemma cboundary_cbinding_list {θ c xs vs β} :
  Forall (wf_cval θ) vs ->
  Forall cboundary vs ->
  (forall x, List.In x xs -> AVtop \in aeval (θ c) β x) ->
  length xs = length vs ->
  Forall2 (cbinding (θ c) c β) xs vs.
Proof.
  intros Hwf Htop Hx Hset.
  revert vs Hwf Htop Hx Hset.
  induction xs as [| x xs IH]; intros vs Hwf Htop Hx Hset; simpl in Hset.
  - destruct vs as [| v vs]; [constructor | discriminate Hset].
  - destruct vs as [| v vs]; [discriminate Hset |].
    inv Hwf; inv Htop.
    constructor.
    + apply cboundary_cbinding; [assumption | assumption | apply Hx; left; reflexivity].
    + inv Hset.
      eapply IH; eauto.
      intros y Hy; apply Hx; right; exact Hy.
Qed.

(* Top-level Checking Semantics for the *Colored* Top-level Expression *)
(* The colors are already in the tree, so the top-level semantics does not
   mention `Θ` at all: it just runs each unit at the color preprocessing gave
   it, and unions the interactions the units record.
   `Θ` reappears only in the theorems, through `analysis_context_of`. *)
(* Note that linking is not a call event, so no call string is threaded through the
   top level: every unit runs in the empty concrete call string, and in the
   empty abstract binding environment. *)
Inductive cbstep_top (ρ : cenv) : ccexp -> fuel -> cres -> interactions -> Prop :=
| CbstepT_link_Res :
  forall {x cce1 cce2 i1 i2 A c l v r I1 I2},
    cbstep_top_fuel ρ cce1 i1 (CRes (CTag A c l v)) I1 ->
    cbstep_top_fuel (M.set x (CTag A c l v) ρ) cce2 i2 r I2 ->
    cbstep_top ρ (CClink x cce1 cce2) (S (i1 + i2)) r (I1 :|: I2)

| CbstepT_link_OOT :
  forall {x cce1 cce2 i I1},
    cbstep_top_fuel ρ cce1 i COOT I1 ->
    cbstep_top ρ (CClink x cce1 cce2) (S i) COOT I1

| CbstepT_link_Err :
  forall {x cce1 cce2 i I1 site fl},
    cbstep_top_fuel ρ cce1 i (CErr site fl) I1 ->
    cbstep_top ρ (CClink x cce1 cce2) (S i) (CErr site fl) I1

with cbstep_top_fuel (ρ : cenv) : ccexp -> fuel -> cres -> interactions -> Prop :=
| CbstepTF_unit :
  forall {A c e i Rs r I},
    cbstep_fuel A c true time0 (M.empty _) ρ e i Rs r I ->
    cbstep_top_fuel ρ (CCunit c A Rs e) i r I

| CbstepTF_link_OOT :
  forall {x cce1 cce2},
    cbstep_top_fuel ρ (CClink x cce1 cce2) 0 COOT (Empty_set _)

| CbstepTF_link_Step :
  forall {x cce1 cce2 i r I},
    cbstep_top ρ (CClink x cce1 cce2) i r I ->
    cbstep_top_fuel ρ (CClink x cce1 cce2) (S i) r I.

Hint Constructors cbstep_top : core.
Hint Constructors cbstep_top_fuel : core.

Scheme cbstep_top_ind' := Minimality for cbstep_top Sort Prop
with cbstep_top_fuel_ind' := Minimality for cbstep_top_fuel Sort Prop.

(* The step-index is aligned between the two semantics. *)
Lemma cbstep_fuel_cbstep_top_fuel A I c ρ e j Rs r:
  cbstep_fuel A c true time0 (M.empty _) ρ e j Rs r I ->
  cbstep_top_fuel ρ (CCunit c A Rs e) j r I.
Proof. intros; eauto. Qed.

Lemma cbstep_top_fuel_cbstep_fuel A Rs c ρ e j r I:
  cbstep_top_fuel ρ (CCunit c A Rs e) j r I ->
  cbstep_fuel A c true time0 (M.empty _) ρ e j Rs r I.
Proof. intros H. fcrush. Qed.

(* The top-level semantics returns at most one value. *)
Lemma cbstep_top_fuel_deterministic_aux :
  forall ρ cce i r I,
    cbstep_top_fuel ρ cce i r I ->
    forall i' r' I' v v',
      cbstep_top_fuel ρ cce i' r' I' ->
      r = CRes v ->
      r' = CRes v' ->
      (v = v' /\ i = i' /\ I <--> I').
Proof.
  intros ρ cce i r I Hstep.
  induction Hstep as
    [ ρ x cce1 cce2 i1 i2 A c l v r I1 I2 Hs1 IH1 Hs2 IH2
    | ρ x cce1 cce2 i I1 Hs1 IH1
    | ρ x cce1 cce2 i I1 site fl Hs1 IH1
    | ρ A c e i Rs r I Hs
    | ρ x cce1 cce2
    | ρ x cce1 cce2 i r I Htop IHtop ]
    using cbstep_top_fuel_ind'
    with (P := fun ρ cce i r I =>
                 forall i' r' I' v v',
                   cbstep_top ρ cce i' r' I' ->
                   r = CRes v -> r' = CRes v' ->
                   (v = v' /\ i = i' /\ I <--> I'))
         (P0 := fun ρ cce i r I =>
                  forall i' r' I' v v',
                    cbstep_top_fuel ρ cce i' r' I' ->
                    r = CRes v -> r' = CRes v' ->
                    (v = v' /\ i = i' /\ I <--> I'));
    intros i' r' I' v1 v1' Hs' Hr Hr'; subst.

  - (* CbstepT_link_Res: both runs bind the same value, then run the second
       component in the same environment *)
    inversion Hs' as [ x' a b j1 j2 A' c' l' v' r'' J1 J2 Hs1' Hs2'
                     | x' a b j J Hf
                     | x' a b j J site fl Hf ]; subst.
    destruct (IH1 _ _ _ _ _ Hs1' eq_refl eq_refl) as [Heq1 [Hi1 HI1]].
    unfold CTag in Heq1; inversion Heq1; subst.
    destruct (IH2 _ _ _ _ _ Hs2' eq_refl eq_refl) as [Hv [Hi2 HI2]].
    split; [exact Hv | split].
    + subst; reflexivity.
    + apply Same_set_Union_compat; assumption.

  - (* CbstepT_link_OOT: no value is returned *)
    discriminate.

  - (* CbstepT_link_Err: no value is returned *)
    discriminate.

  - (* CbstepTF_unit *)
    inversion Hs' as [ A' c' e' j' Rs' r'' I'' Hx | x' a b | x' a b j' r'' I'' Hnew ];
      subst.
    exact (cbstep_fuel_deterministic v1 v1' Hs Hx).

  - (* CbstepTF_link_OOT: no value is returned *)
    discriminate.

  - (* CbstepTF_link_Step *)
    inversion Hs' as [ A' c' e' j' Rs' r'' I'' Hx | x' a b | x' a b j' r'' I'' Hnew ];
      subst.
    destruct (IHtop _ _ _ _ _ Hnew eq_refl eq_refl) as [Hv [Hi HI]].
    split; [exact Hv | split; [f_equal; exact Hi | exact HI]].
Qed.

Theorem cbstep_top_fuel_deterministic v v' {ρ cce i i' I I'} :
  cbstep_top_fuel ρ cce i (CRes v) I ->
  cbstep_top_fuel ρ cce i' (CRes v') I' ->
  (v = v' /\ i = i' /\ I <--> I').
Proof.
  intros H H'.
  exact (cbstep_top_fuel_deterministic_aux ρ cce i (CRes v) I H i' (CRes v') I' v v' H' eq_refl eq_refl).
Qed.

(* Every result of the top-level semantics crosses the program boundary. *)
Lemma cbstep_top_cboundary_res :
  forall ρ cce i r I,
    cbstep_top ρ cce i r I ->
    cboundary_res r.
Proof.
  intros ρ cce i r I Hstep.
  induction Hstep using cbstep_top_ind'
    with (P := fun ρ cce i r I => cboundary_res r)
         (P0 := fun ρ cce i r I => cboundary_res r);
    simpl; auto.
  eapply cbstep_fuel_cboundary_res; eauto.
Qed.

Lemma cbstep_top_fuel_cboundary_res ρ cce i r I :
  cbstep_top_fuel ρ cce i r I ->
  cboundary_res r.
Proof.
  intros Hstep.
  inv Hstep; simpl; eauto using cbstep_top_cboundary_res, cbstep_fuel_cboundary_res.
Qed.

(* `analysis_context_of` reads off a single unit, and restricts to subtrees. *)
Lemma analysis_context_of_unit {Θ Rs A c e} :
  analysis_context_of Θ (CCunit c A Rs e) ->
  A = Θ c.
Proof. intros HΘ; exact (HΘ c A (Has_cunit_unit A Rs c e)). Qed.

Lemma analysis_context_of_link1 {Θ x cce1 cce2} :
  analysis_context_of Θ (CClink x cce1 cce2) ->
  analysis_context_of Θ cce1.
Proof.
  intros HΘ c A Hunit.
  exact (HΘ c A (Has_cunit_link1 x cce1 cce2 c A Hunit)).
Qed.

Lemma analysis_context_of_link2 {Θ x cce1 cce2} :
  analysis_context_of Θ (CClink x cce1 cce2) ->
  analysis_context_of Θ cce2.
Proof.
  intros HΘ c A Hunit.
  exact (HΘ c A (Has_cunit_link2 x cce1 cce2 c A Hunit)).
Qed.

(* A value returned by a linked program agrees with Θ. *)
Lemma cbstep_top_wf_cres Θ :
  forall ρ cce i r I,
    cbstep_top ρ cce i r I ->
    analysis_context_of Θ cce ->
    wf_cenv Θ ρ ->
    wf_cres Θ r.
Proof.
  intros ρ cce i r I Hstep.
  induction Hstep as
    [ ρ x cce1 cce2 i1 i2 A c l v r I1 I2 Hfuel1 IH1 Hfuel2 IH2
    | ρ x cce1 cce2 i I1 Hfuel1 IH1
    | ρ x cce1 cce2 i I1 site fl Hfuel1 IH1
    | ρ A c e i Rs r I Hfuel
    | ρ x cce1 cce2
    | ρ x cce1 cce2 i r I Htop IHtop ]
    using cbstep_top_ind'
    with (P := fun ρ cce i r I =>
                 analysis_context_of Θ cce ->
                 wf_cenv Θ ρ ->
                 wf_cres Θ r)
         (P0 := fun ρ cce i r I =>
                  analysis_context_of Θ cce ->
                  wf_cenv Θ ρ ->
                  wf_cres Θ r).

  - (* CbstepT_link_Res: the linked value agrees with Θ, so the second unit
       still runs in a Θ-consistent environment *)
    intros HΘ Hρ.
    pose proof (wf_cres_wf_cval (IH1 (analysis_context_of_link1 HΘ) Hρ))
      as Hclo.
    pose proof (wf_cenv_set x (CTag A c l v) Hρ Hclo) as Hρx.
    exact (IH2 (analysis_context_of_link2 HΘ) Hρx).

  - (* CbstepT_link_OOT: no value is returned *)
    intros HΘ Hρ.
    apply WF_COOT.

  - (* CbstepT_link_Err: only the first unit ran *)
    intros HΘ Hρ.
    exact (IH1 (analysis_context_of_link1 HΘ) Hρ).

  - (* CbstepTF_unit *)
    intros HΘ Hρ.
    pose proof (analysis_context_of_unit HΘ) as Han.
    eapply (cbstep_fuel_wf_cres Θ A c true _ _ ρ e i Rs r I); eauto.

  - (* CbstepTF_link_OOT: no value is returned *)
    intros HΘ Hρ.
    apply WF_COOT.

  - (* CbstepTF_link_Step *)
    intros HΘ Hρ.
    exact (IHtop HΘ Hρ).
Qed.

Lemma cbstep_top_fuel_wf_cres Θ ρ cce i r I :
  analysis_context_of Θ cce ->
  wf_cenv Θ ρ ->
  cbstep_top_fuel ρ cce i r I ->
  wf_cres Θ r.
Proof.
  intros HΘ Hρ Hstep.
  inv Hstep.
  - pose proof (analysis_context_of_unit HΘ) as Hana.
    eapply (cbstep_fuel_wf_cres Θ A); eauto.
  - apply WF_COOT.
  - match goal with
    | [Hs : cbstep_top _ _ _ _ _ |- _] =>
        exact (cbstep_top_wf_cres Θ _ _ _ _ _ Hs HΘ Hρ)
    end.
Qed.

Corollary cbstep_top_fuel_error_predicted Θ ρ cce i c le fl I :
  analysis_context_of Θ cce ->
  wf_cenv Θ ρ ->
  cbstep_top_fuel ρ cce i (CErr (c, le) fl) I ->
  (le, fl) \in ai_err (Θ c).
Proof. intros; eapply wf_cres_error, cbstep_top_fuel_wf_cres; eassumption. Qed.

(* Top-level Closure Property *)
(* Each unit of the linked program respects *every* unit's internal set: the
   per-unit theorem applies at each `CCunit`, and linking only unions what the
   two sides recorded.  *)
Lemma cbstep_top_approx_int Θ :
  forall ρ cce i r I,
    cbstep_top ρ cce i r I ->
    analysis_context_of Θ cce ->
    wf_cenv Θ ρ ->
    forall c0, approx_int c0 (ai_int (Θ c0)) I.
Proof.
  intros ρ cce i r I Hstep.
  induction Hstep as
    [ ρ x cce1 cce2 i1 i2 A c l v r I1 I2 Hfuel1 IH1 Hfuel2 IH2
    | ρ x cce1 cce2 i I1 Hfuel1 IH1
    | ρ x cce1 cce2 i I1 site fl Hfuel1 IH1
    | ρ A c e i Rs r I Hfuel
    | ρ x cce1 cce2
    | ρ x cce1 cce2 i r I Htop IHtop ]
    using cbstep_top_ind'
    with (P := fun ρ cce i r I =>
                 analysis_context_of Θ cce ->
                 wf_cenv Θ ρ ->
                 forall c0, approx_int c0 (ai_int (Θ c0)) I)
         (P0 := fun ρ cce i r I =>
                  analysis_context_of Θ cce ->
                  wf_cenv Θ ρ ->
                  forall c0, approx_int c0 (ai_int (Θ c0)) I).

  -
    (* CbstepT_link_Res *)
    intros HΘ Hρ c0.
    pose proof (analysis_context_of_link1 HΘ) as HΘ1.
    pose proof (analysis_context_of_link2 HΘ) as HΘ2.
    pose proof (wf_cres_wf_cval
                  (cbstep_top_fuel_wf_cres Θ ρ cce1 i1 _ I1 HΘ1 Hρ Hfuel1))
      as Hclo.
    pose proof (wf_cenv_set x (CTag A c l v) Hρ Hclo) as Hρx.
    eapply approx_int_union; eauto.

  - (* CbstepT_link_OOT: only the first unit ran *)
    intros HΘ Hρ c0.
    exact (IH1 (analysis_context_of_link1 HΘ) Hρ c0).

  - (* CbstepT_link_Err: only the first unit ran *)
    intros HΘ Hρ c0.
    exact (IH1 (analysis_context_of_link1 HΘ) Hρ c0).

  - (* CbstepTF_unit: hand off to the per-unit theorem *)
    intros HΘ Hρ c0.
    pose proof (analysis_context_of_unit HΘ) as Han.
    symmetry in Han.
    eapply cbstep_fuel_approx_int_handover; eauto.

  - (* CbstepTF_link_OOT: nothing is recorded *)
    intros HΘ Hρ c0.
    apply approx_int_empty.

  - (* CbstepTF_link_Step *)
    intros HΘ Hρ c0.
    exact (IHtop HΘ Hρ c0).
Qed.

Lemma cbstep_top_fuel_approx_int Θ ρ cce i r I :
  cbstep_top_fuel ρ cce i r I ->
  analysis_context_of Θ cce ->
  wf_cenv Θ ρ ->
  forall c0, approx_int c0 (ai_int (Θ c0)) I.
Proof.
  intros Hstep HΘ Hρ c0.
  inv Hstep.
  - pose proof (analysis_context_of_unit HΘ) as Han.
    symmetry in Han.
    eapply cbstep_fuel_approx_int_handover; eauto.
  - apply approx_int_empty.
  - eapply cbstep_top_approx_int; eauto.
Qed.

Lemma cbstep_fuel_closed A c bdr δ β ρ e i Rs r I :
  cbstep_fuel A c bdr δ β ρ e i Rs r I ->
  internals_closed (ainternals_of (ai_int A)) c I.
Proof.
  intros.
  inv H.
  - eapply internals_closed_empty; eauto.
  - eapply approx_int_closed; eauto.
Qed.

Lemma cbstep_top_respect Θ :
  forall ρ cce i r I,
    cbstep_top ρ cce i r I ->
    analysis_context_of Θ cce ->
    wf_cenv Θ ρ ->
    forall c0, interactions_respect (ainternals_of (ai_int (Θ c0))) c0 I.
Proof. intros; eauto using approx_int_respect, cbstep_top_approx_int. Qed.

Lemma cbstep_top_fuel_respect Θ ρ cce i r I :
  cbstep_top_fuel ρ cce i r I ->
  analysis_context_of Θ cce ->
  wf_cenv Θ ρ ->
  forall c0, interactions_respect (ainternals_of (ai_int (Θ c0))) c0 I.
Proof. intros; eauto using approx_int_respect, cbstep_top_fuel_approx_int. Qed.

Section LRTop.

  (* Cross-language Logical Relations *)

  Variable θ : analysis_context.
  Hypothesis θ_escape_ok : analysis_context_escape_ok θ.

  Definition E_top' (P : nat -> wval -> clval -> Prop) (i : nat) (ρ1 : env) (e1 : exp) (ρ2 : cenv) (e2 : ccexp) : Prop :=
    forall j1 r1,
      j1 <= i ->
      bstep_fuel ρ1 e1 j1 r1 ->
      exists j2 r2 I2,
        cbstep_top_fuel ρ2 e2 j2 r2 I2 /\
        R' θ P (i - j1) r1 r2.

  (* Related values that cross the program boundary. *)
  Definition V_top i v1 v2 := V θ i v1 v2 /\ cboundary v2.

  Definition R_top := R' θ V_top.
  Definition E_top := E_top' V_top.

  Lemma V_V_top i v1 v2 :
    cboundary v2 ->
    (V θ i v1 v2 <-> V_top i v1 v2).
  Proof. unfold V_top; tauto. Qed.

  Lemma R_R_top :
    forall i r1 r2,
      cboundary_res r2 ->
      (R θ i r1 r2 <-> R_top i r1 r2).
  Proof.
    unfold R, R_top, R', cboundary_res.
    intros.
    split; destruct r1; destruct r2; try contradiction;
      intros; eauto;
      eapply V_V_top; eauto.
  Qed.

  Lemma E_E_top c A Rs i ρ1 ρ2 e :
    E θ A c true i ρ1 time0 (M.empty _) ρ2 e Rs ->
    E_top i ρ1 e ρ2 (CCunit c A Rs e).
  Proof.
    unfold E, E_top, E', E_top'.
    intros.
    edestruct H as [j2 [r2 [I2 [Hcbstep HR]]]]; eauto.
    exists j2, r2, I2; split; eauto.
    eapply R_R_top; eauto.
    eapply cbstep_fuel_cboundary_res; eauto.
  Qed.

  Lemma E_top_E c A Rs i ρ1 ρ2 e :
    E_top i ρ1 e ρ2 (CCunit c A Rs e) ->
    E θ A c true i ρ1 time0 (M.empty _) ρ2 e Rs.
  Proof.
    unfold E, E_top, E', E_top'.
    intros.
    edestruct H as [j2 [r2 [I2 [Hcbstep HR]]]]; eauto.
    exists j2, r2, I2; split; eauto.
    eapply cbstep_top_fuel_cbstep_fuel; eauto.
    eapply R_R_top; eauto.
    eapply cbstep_top_fuel_cboundary_res; eauto.
  Qed.

  Definition G_top i Γ1 ρ1 ρ2 :=
    wf_env Γ1 ρ1 /\
      wf_cenv θ ρ2 /\
      forall x,
        (x \in Γ1) ->
        exists v1 v2,
          M.get x ρ1 = Some v1 /\
            M.get x ρ2 = Some v2 /\
            V_top i v1 v2.

  Definition imports_unknown (A : analysis_result) (Γ : vars) : Prop :=
    forall x,
      (x \in Γ) ->
      AVtop \in aeval A (M.empty _) x.

  Lemma G_top_G {i Γ1 ρ1 ρ2} :
    G_top i Γ1 ρ1 ρ2 ->
    forall c,
      imports_unknown (θ c) Γ1 ->
      G θ c i Γ1 ρ1 (M.empty _) ρ2.
  Proof.
    unfold G_top, G, imports_unknown.
    intros [Hwf1 [Hwf2 HG]] c Htop.
    split; [exact Hwf1 | split; [exact Hwf2 | split; [| split; [| split]]]].
    - constructor; intros x v Hx Hget.
      exists AVtop; split; [apply Htop; exact Hx | constructor].
    - intros x v Hx Hget.
      destruct (HG x Hx) as [v1 [v2 [Hg1 [Hg2 [_ HB]]]]].
      rewrite Hg2 in Hget; inv Hget.
      apply cboundary_cescaped; exact HB.
    - intros x v Hx Hget.
      destruct (HG x Hx) as [v1 [v2 [Hg1 [Hg2 [HV HB]]]]].
      rewrite Hg2 in Hget; inv Hget.
      apply cboundary_cbinding;
        [eapply V_wf_cval_r; eauto | exact HB | apply Htop; exact Hx].
    - intros x Hx.
      destruct (HG x Hx) as [v1 [v2 [Hg1 [Hg2 [HV HB]]]]].
      exists v1, v2; auto.
  Qed.

  Lemma G_top_wf_env_l i Γ1 ρ1 ρ2 :
    G_top i Γ1 ρ1 ρ2 ->
    wf_env Γ1 ρ1.
  Proof. unfold G_top. intros; tauto. Qed.

  Lemma G_top_wf_cenv_r i Γ1 ρ1 ρ2 :
    G_top i Γ1 ρ1 ρ2 ->
    wf_cenv θ ρ2.
  Proof. unfold G_top. intros; tauto. Qed.

  Lemma G_top_subset i Γ1 ρ1 Γ2 ρ2 :
    G_top i Γ1 ρ1 ρ2 ->
    Γ2 \subset Γ1 ->
    G_top i Γ2 ρ1 ρ2.
  Proof.
    unfold G_top.
    intros [Hwf1 [Hwf2 HG]] Hsub.
    split; [eapply wf_env_subset; eauto | split; [exact Hwf2 |]].
    intros x Hx; apply HG; apply Hsub; exact Hx.
  Qed.

  (* Top-level Monotonicity Lemmas *)
  Lemma V_top_mono i :
    forall {j v1 v2},
      V_top i v1 v2 ->
      j <= i ->
      V_top j v1 v2.
  Proof.
    intros.
    eapply V_V_top; eauto.
    fcrush.
    eapply V_mono; eauto.
    eapply V_V_top; eauto.
    fcrush.
  Qed.

  Lemma V_top_mono_Forall {vs1 vs2} i j :
    Forall2 (V_top i) vs1 vs2 ->
    j <= i ->
    Forall2 (V_top j) vs1 vs2.
  Proof.
    intros H.
    revert j.
    induction H; simpl; intros; auto.
    constructor; eauto.
    eapply V_top_mono; eauto.
  Qed.

  Lemma R_top_mono {r1 r2} i j :
    R_top i r1 r2 ->
    j <= i ->
    R_top j r1 r2.
  Proof.
    destruct r1, r2; unfold R_top, R'; intros; try assumption; try contradiction.
    eapply V_top_mono; eauto.
  Qed.

  Lemma E_top_mono {ρ1 ρ2 e1 e2} i j:
    E_top i ρ1 e1 ρ2 e2 ->
    j <= i ->
    E_top j ρ1 e1 ρ2 e2.
  Proof.
    unfold E_top, E_top'.
    intros.
    destruct (H j1 r1) as [j2 [r2 [I2 [Hr2 HR]]]]; auto; try lia.
    exists j2, r2, I2; split; eauto.
    apply R_top_mono with (i - j1); try lia; auto.
  Qed.

  Lemma G_top_mono {Γ1 ρ1 ρ2} i j:
    G_top i Γ1 ρ1 ρ2 ->
    j <= i ->
    G_top j Γ1 ρ1 ρ2.
  Proof.
    unfold G_top.
    intros [Hwf1 [Hwf2 HG]] Hj.
    split; [exact Hwf1 | split; [exact Hwf2 |]].
    intros x Hx.
    destruct (HG x Hx) as [v1 [v2 [Hg1 [Hg2 HV]]]].
    exists v1, v2.
    split; [exact Hg1 | split; [exact Hg2 | eapply V_top_mono; eauto]].
  Qed.

End LRTop.

Section Top.
  (* Top Level Relation and Theorem *)

  Definition trans_correct_top e ce :=
    (occurs_free_top ce) \subset (occurs_free e) /\
      (forall A, has_unit ce A -> escapes_ok A) /\
      forall θ cce c1 c2,
        coloring c1 ce c2 cce ->
        analysis_context_of θ cce ->
        analysis_context_escape_ok θ ->
        forall i ρ1 ρ2,
          G_top θ i (occurs_free e) ρ1 ρ2 ->
          E_top θ i ρ1 e ρ2 cce.

  Lemma trans_correct_top_subset e ce :
    trans_correct_top e ce ->
    (occurs_free_top ce) \subset (occurs_free e).
  Proof. unfold trans_correct_top. fcrush. Qed.

  Theorem top A e Rs :
    acheck A atime0 (M.empty _) e Rs ->
    escapes_ok A ->
    Rs \subset (ai_esc A) ->
    imports_unknown A (occurs_free e) ->
    trans_correct_top e (CEunit A Rs e).
  Proof.
    unfold trans_correct_top, imports_unknown.
    intros Hack Hesc Hsub Himp; intros.
    split; [| split]; intros.
    apply occurs_free_top_cexp; eauto.
    { (* the only unit is `A` *)
      inv H; exact Hesc. }
    inv H.

    assert (Hwa : well_annotated A c1 (occurs_free e) e).
    {
      eapply fundamental_property; eauto.
      unfold analysis_context_escape_ok.
      eapply well_scoped_intro; eauto.
      fcrush.
    }

    eapply E_E_top; eauto.
    eapply (proj2 Hwa); eauto.

    - unfold analysis_context_of in *.
      symmetry.
      eapply H0; eauto.
    - rewrite atime_of_time0; exact Hack.
    - eapply G_top_G; eauto.
      intros y Hy.
      rewrite <- (H0 c1 A (Has_cunit_unit A Rs c1 e)).
      apply Himp; exact Hy.
  Qed.

End Top.

Section Adequacy.

  (* Note that adequacy applies for the colored semantics and objects. *)

  Theorem adequacy e ce:
    trans_correct_top e ce ->
    forall θ cce c1 c2,
      coloring c1 ce c2 cce ->
      analysis_context_of θ cce ->
      analysis_context_escape_ok θ ->
      forall ρ1 ρ2,
        (forall k, G_top θ k (occurs_free e) ρ1 ρ2) ->
        forall j1 r1,
          bstep_fuel ρ1 e j1 r1 ->
          exists j2 r2 I2,
            cbstep_top_fuel ρ2 cce j2 r2 I2 /\
              (forall k, R_top θ k r1 r2).
  Proof.
    intros [HS [Hunits HT]] θ cce c1 c2 Hcol Hθ Hesc ρ1 ρ2 HG j1 r1 Hstep.

    (* the run of the target, from the relation at index `j1` *)
    assert (HE : E_top θ j1 ρ1 e ρ2 cce) by (eapply HT; eauto).
    destruct (HE j1 r1 ltac:(lia) Hstep) as [j2 [r2 [I2 [Hstep2 HR]]]].
    exists j2, r2, I2; split; [exact Hstep2 |].

    (* the results are related at every index `k`, from the relation at
       index `j1 + k` and the determinism of the target *)
    intros k.
    assert (HE' : E_top θ (j1 + k) ρ1 e ρ2 cce) by (eapply HT; eauto).
    destruct (HE' j1 r1 ltac:(lia) Hstep) as [j2' [r2' [I2' [Hstep2' HR']]]].
    unfold R_top.
    destruct r1 as [| v1 | fl1], r2 as [| v2 | site2 fl2], r2' as [| v2' | site2' fl2'];
      cbn in HR, HR' |- *; try contradiction; auto.
    replace (j1 + k - j1) with k in HR' by lia.
    rewrite (proj1 (cbstep_top_fuel_deterministic v2 v2' Hstep2 Hstep2')).
    exact HR'.
  Qed.

  Theorem adequacy_closed e ce :
    trans_correct_top e ce ->
    occurs_free e \subset (Empty_set _) ->
    forall θ cce c1 c2,
      coloring c1 ce c2 cce ->
      analysis_context_of θ cce ->
      analysis_context_escape_ok θ ->
      forall j1 r1,
        bstep_fuel (M.empty _) e j1 r1 ->
        exists j2 r2 I2,
          cbstep_top_fuel (M.empty _) cce j2 r2 I2 /\
            (forall k, R_top θ k r1 r2).
  Proof.
    intros Htc Hclosed θ cce c1 c2 Hcol Hθ Hesc j1 r1 Hstep.
    eapply adequacy; eauto.

    (* the empty environments are related at every index *)
    intros k.
    split; [| split].
    - constructor.
      + intros x v Hget; rewrite M.gempty in Hget; discriminate.
      + intros x Hx; apply Hclosed in Hx; inv Hx.
    - constructor.
      intros x v Hget; rewrite M.gempty in Hget; discriminate.
    - intros x Hx; apply Hclosed in Hx; inv Hx.
  Qed.

  Theorem adequacy2 e ce:
    trans_correct_top e ce ->

    exists θ cce c1 c2,
      coloring c1 ce c2 cce /\
      analysis_context_of θ cce /\
      analysis_context_escape_ok θ /\

      forall ρ1 ρ2,
        (forall k, G_top θ k (occurs_free e) ρ1 ρ2) ->

        forall j1 r1,
          bstep_fuel ρ1 e j1 r1 ->

          exists j2 r2 I2,
            cbstep_top_fuel ρ2 cce j2 r2 I2 /\
              (forall k, R_top θ k r1 r2).
  Proof.
    intros Htc.
    pose proof (proj1 (proj2 Htc)) as Hunits.

    (* color `ce`, and pick a context agreeing with the coloring *)
    destruct (coloring_exists 0 ce) as [c2 [cce Hcol]].
    destruct (cexp_has_unit ce) as [d Hd].
    destruct (coloring_context Hcol d (Hunits d Hd) Hunits) as [θ [Hθ Hesc]].
    exists θ, cce, 0, c2.
    split; [exact Hcol | split; [exact Hθ | split; [exact Hesc |]]].

    intros ρ1 ρ2 HG j1 r1 Hstep.
    eapply adequacy; eassumption.
  Qed.

  Theorem adequacy_closed2 e ce :
    trans_correct_top e ce ->
    occurs_free e \subset (Empty_set _) ->

    exists θ cce c1 c2,
      coloring c1 ce c2 cce /\
      analysis_context_of θ cce /\
      analysis_context_escape_ok θ /\

      forall j1 r1,
        bstep_fuel (M.empty _) e j1 r1 ->

        exists j2 r2 I2,
          cbstep_top_fuel (M.empty _) cce j2 r2 I2 /\
            (forall k, R_top θ k r1 r2).
  Proof.
    intros Htc Hclosed.
    destruct (adequacy2 e ce Htc)
      as [θ [cce [c1 [c2 [Hcol [Hθ [Hesc Hrun]]]]]]].
    exists θ, cce, c1, c2.
    split; [exact Hcol | split; [exact Hθ | split; [exact Hesc |]]].

    intros j1 r1 Hstep.
    eapply Hrun; [| exact Hstep].

    (* the empty environments are related at every index *)
    intros k.
    split; [| split].
    - constructor.
      + intros x v Hget; rewrite M.gempty in Hget; discriminate.
      + intros x Hx; apply Hclosed in Hx; inv Hx.
    - constructor.
      intros x v Hget; rewrite M.gempty in Hget; discriminate.
    - intros x Hx; apply Hclosed in Hx; inv Hx.
  Qed.

End Adequacy.

Section BehaviorRefinement.

  (* Behavioral Refinement *)
  Inductive val_ref : wval -> clval -> Prop :=
  | Ref_TAG :
    forall l v1 A c v2,
      val_ref' v1 v2 ->
      val_ref (Tag l v1) (CTag A c l v2)

  with val_ref' : val -> cval -> Prop :=
  | Ref_Vfun :
    forall f ρ1 xs e β2 ρ2,
      val_ref' (Vfun f ρ1 xs e) (CVfun f β2 ρ2 xs e)

  | Ref_Vconstr_nil :
    forall t,
      val_ref' (Vconstr t []) (CVconstr t [] [])

  | Ref_Vconstr_cons :
    forall t v1 v2 a2 as2 vs1 vs2,
      val_ref v1 v2 ->
      val_ref' (Vconstr t vs1) (CVconstr t as2 vs2) ->
      val_ref' (Vconstr t (v1 :: vs1)) (CVconstr t (a2 :: as2) (v2 :: vs2))

  | Ref_Vbase :
    forall n, val_ref' (Vbase n) (CVbase n).

  Hint Constructors val_ref : core.
  Hint Constructors val_ref' : core.

  Scheme val_ref_mut := Induction for val_ref Sort Prop
  with val_ref'_mut := Induction for val_ref' Sort Prop.

  Lemma val_ref_Vconstr t l A c vs1 as2 vs2 :
    Forall2 val_ref vs1 vs2 ->
    length as2 = length vs2 ->
    val_ref (Tag l (Vconstr t vs1)) (CTag A c l (CVconstr t as2 vs2)).
  Proof.
    intros Hvs Hlen.
    apply Ref_TAG.
    revert as2 Hlen.
    induction Hvs as [| v1 v2 vs1' vs2' Hv Hvs' IHvs'];
      intros as2 Hlen.
    - destruct as2; [apply Ref_Vconstr_nil | discriminate].
    - destruct as2 as [| a2 as2']; [discriminate |].
      simpl in Hlen; injection Hlen as Hlen.
      apply Ref_Vconstr_cons; [exact Hv | apply IHvs'; exact Hlen].
  Qed.

  (* Related values agree on their shape: labels, code, and constructor tags. *)
  Lemma V_val_ref_aux {θ v1} :
    wf_val v1 ->
    forall v2, (forall i, V θ i v1 v2) -> val_ref v1 v2.
  Proof.
    intros Hwf.
    refine (wf_val_mut
              (fun v1 _ => forall v2, (forall i, V θ i v1 v2) -> val_ref v1 v2)
              (fun w _ =>
                 forall t vs1,
                   w = Vconstr t vs1 ->
                   forall vs2,
                     (forall i, Forall2 (V θ i) vs1 vs2) ->
                     Forall2 val_ref vs1 vs2)
              (fun _ _ _ => True)
              _ _ _ _ _ _ v1 Hwf).
    - (* WF_TAG *)
      intros l w Hw IHw.
      cbv beta in IHw.
      intros v2 HV.
      destruct v2 as [A2 [c2 l2] w2].
      pose proof (HV 0) as HV0; simpl in HV0.
      destruct HV0 as [_ [_ [<- HV0]]].
      destruct w as [f1 ρ1 xs1 e1 | t1 vs1 | n1];
        destruct w2 as [f2 β2 ρ2 xs2 e2 | t2 as2 vs2 | n2];
        simpl in HV0; try contradiction.
      + destruct HV0 as [<- [<- [<- _]]].
        apply Ref_TAG; apply Ref_Vfun.
      + destruct HV0 as [<- [_ [Happ _]]].
        eapply val_ref_Vconstr; eauto.
        apply (IHw t1 vs1 eq_refl).
        intros i.
        destruct (V_Vconstr_inv θ (HV (S i))) as [c' [as2' [vs2' [Heq [_ [_ [_ HVs]]]]]]].
        unfold CTag in Heq; inversion Heq; subst; auto.
        eapply Forall2_length; eauto.
      + subst n2; apply Ref_TAG; apply Ref_Vbase.
    - (* WF_Vfun *)
      intros f ρ xs e Γ Hρ IHρ Hfv.
      intros t vs1 Heq; discriminate Heq.
    - (* WF_Vconstr_nil *)
      intros t.
      intros t' vs1 Heq vs2 HVs.
      injection Heq as <- <-.
      destruct vs2 as [| v2 vs2']; [constructor |].
      specialize (HVs 0).
      inv HVs.
    - (* WF_Vconstr *)
      intros t v vs Hv IHv Hvs IHvs.
      cbv beta in IHv, IHvs.
      intros t' vs1 Heq vs2 HVs.
      injection Heq as <- <-.
      destruct vs2 as [| v2 vs2'].
      + specialize (HVs 0).
        inv HVs.
      + constructor.
        * apply IHv; intros i.
          pose proof (HVs i) as HVi; inversion HVi; assumption.
        * apply (IHvs t vs eq_refl); intros i.
          pose proof (HVs i) as HVi; inversion HVi; assumption.
    - (* WF_Vbase *)
      intros n.
      intros t vs1 Heq; discriminate Heq.
    - (* WF_env *)
      intros Γ ρ Hget IHget Hdom.
      exact I.
  Qed.

  Theorem V_val_ref {θ v1 v2} :
    (forall i, V θ i v1 v2) ->
    val_ref v1 v2.
  Proof.
    intros H.
    eapply V_val_ref_aux; [eapply V_wf_val_l; exact (H 0) | exact H].
  Qed.

  Theorem V_top_val_ref {θ v1 v2} :
    (forall i, V_top θ i v1 v2) ->
    val_ref v1 v2.
  Proof.
    intros H.
    apply (@V_val_ref θ).
    intros i; exact (proj1 (H i)).
  Qed.

End BehaviorRefinement.

Section Linking.
  (* Linking Preservation *)

  (* Retain the first component's derivation when its error aborts a link. *)
  Lemma bstep_link_origin {ρ f x e1 e2 j r} :
    bstep_fuel ρ (link f x e1 e2) j r ->
    let ρf := M.set f (Tag l0 (Vfun f ρ [] e1)) ρ in
    r = OOT \/
    (exists ca fl, j = S (S ca) /\ r = Err fl /\ bstep_fuel ρf e1 ca (Err fl)) \/
    (exists ca cb v, j = S (S (ca + cb)) /\
      bstep_fuel ρf e1 ca (Res v) /\ bstep_fuel (M.set x v ρf) e2 cb r).
  Proof.
    intros Hstep; unfold link in Hstep.
    inv Hstep; [left; reflexivity |].
    match goal with [Hb : bstep _ (Efun _ _ _ _ _) _ _ |- _] => inv Hb end.
    match goal with [Hb : bstep_fuel _ (Eletapp _ _ _ _ _) _ _ |- _] => inv Hb end;
      [left; reflexivity |].
    match goal with [Hb : bstep _ (Eletapp _ _ _ _ _) _ _ |- _] => inv Hb end.
    - right; right.
      rewrite M.gss in *.
      repeat (simpl in *; match goal with [H : Some _ = Some _ |- _] => inv H end).
      do 3 eexists; split; [reflexivity | split; eassumption].
    - left; reflexivity.
    - right; left.
      rewrite M.gss in *.
      repeat (simpl in *; match goal with [H : Some _ = Some _ |- _] => inv H end).
      do 2 eexists; split; [reflexivity | split; [reflexivity | eassumption]].
  Qed.

  Lemma coloring_link_inv {c1 x e1 e2 c3 cce} :
    coloring c1 (CElink x e1 e2) c3 cce ->
    exists c2 cce1 cce2,
      cce = CClink x cce1 cce2 /\
        coloring c1 e1 c2 cce1 /\
        coloring c2 e2 c3 cce2.
  Proof.
    intros Hcol.
    inv Hcol.
    do 3 eexists; split; [reflexivity | split; eassumption].
  Qed.

  Lemma coloring_has_unit {c1 ce c2 cce} :
    coloring c1 ce c2 cce ->
    forall c A, has_cunit cce c A -> has_unit ce A.
  Proof.
    intros Hcol.
    induction Hcol as [c A Rs e | c1 c2 c3 x e1 e2 cce1 cce2 Hc1 IH1 Hc2 IH2];
      intros c0 A0 Hu.
    - inv Hu.
      apply Has_unit_unit.
    - inv Hu.
      + apply Has_unit_link1; eapply IH1; eassumption.
      + apply Has_unit_link2; eapply IH2; eassumption.
  Qed.

  (* Every color handed out by the coloring names a unit. *)
  Lemma coloring_surj {c1 ce c2 cce} :
    coloring c1 ce c2 cce ->
    forall c, c1 <= c < c2 -> exists A, has_cunit cce c A.
  Proof.
    intros Hcol.
    induction Hcol as [c A Rs e | c1 c2 c3 x e1 e2 cce1 cce2 Hc1 IH1 Hc2 IH2];
      intros c0 Hc0.
    - exists A.
      assert (Heq : c0 = c) by lia.
      subst c0.
      apply Has_cunit_unit.
    - destruct (Nat.lt_ge_cases c0 c2) as [Hlt | Hge].
      + assert (Hc0' : c1 <= c0 < c2) by lia.
        destruct (IH1 c0 Hc0') as [A HA].
        exists A; apply Has_cunit_link1; exact HA.
      + assert (Hc0' : c2 <= c0 < c3) by lia.
        destruct (IH2 c0 Hc0') as [A HA].
        exists A; apply Has_cunit_link2; exact HA.
  Qed.

  (* The environment relation for the first component: the closure `f` is
   unused. *)
  Lemma G_top_link1 θ i f x e1 e2 ρ1 ρ2 :
    ~ (f \in occurs_free e1) ->
    G_top θ i (occurs_free (link f x e1 e2)) ρ1 ρ2 ->
    G_top θ i (occurs_free e1) (M.set f (Tag l0 (Vfun f ρ1 [] e1)) ρ1) ρ2.
  Proof.
    intros Hf [Hwf1 [Hwf2 HG]].
    refine (conj _ (conj Hwf2 _)).
    - eapply wf_env_subset; [exact (link_wf_env_fun Hwf1 Hf) |].
      intros y Hy.
      apply Union_intror.
      apply link_free_e1; assumption.
    - intros y Hy.
      destruct (HG y (link_free_e1 f x e1 e2 Hf y Hy)) as [w1 [w2 [Hget1 [Hget2 HVw]]]].
      exists w1, w2.
      split; [| split; [exact Hget2 | exact HVw]].
      rewrite M.gso by (intros Heq; subst y; contradiction).
      exact Hget1.
  Qed.

  (* The environment relation for the second component: the result of the
   first component, which crosses the boundary, is bound to `x`. *)
  Lemma G_top_link2 θ i j f x e1 e2 ρ1 ρ2 v1 v2 :
    j <= i ->
    ~ (f \in occurs_free e1) ->
    ~ (f \in occurs_free e2) ->
    G_top θ i (occurs_free (link f x e1 e2)) ρ1 ρ2 ->
    V_top θ j v1 v2 ->
    G_top θ j (occurs_free e2)
      (M.set x v1 (M.set f (Tag l0 (Vfun f ρ1 [] e1)) ρ1))
      (M.set x v2 ρ2).
  Proof.
    intros Hj Hf1 Hf [Hwf1 [Hwf2 HG]] [HV HB].
    assert (Hwfv1 : wf_val v1) by (eapply V_wf_val_l; eauto).
    assert (Hwfv2 : wf_cval θ v2) by (eapply V_wf_cval_r; eauto).
    refine (conj _ (conj _ _)).
    - eapply wf_env_subset.
      + eapply wf_env_set; [exact (link_wf_env_fun Hwf1 Hf1) | exact Hwfv1].
      + intros y Hy.
        destruct (M.elt_eq x y) as [Hxy | Hxy].
        * subst y; apply Union_introl; apply In_singleton.
        * apply Union_intror; apply Union_intror.
          apply link_free_e2; assumption.
    - apply wf_cenv_set; [exact Hwf2 | exact Hwfv2].
    - intros y Hy.
      destruct (M.elt_eq x y) as [Hxy | Hxy].
      + subst y.
        exists v1, v2.
        rewrite !M.gss.
        exact (conj eq_refl (conj eq_refl (conj HV HB))).
      + destruct (HG y (link_free_e2 f x e1 e2 Hf y Hy Hxy)) as [w1 [w2 [Hget1 [Hget2 HVw]]]].
        exists w1, w2.
        split; [| split].
        * rewrite M.gso by (intros Heq; subst y; contradiction).
          rewrite M.gso by (intros Heq; subst y; contradiction).
          exact Hget1.
        * rewrite M.gso by (intros Heq; subst y; contradiction).
          exact Hget2.
        * eapply V_top_mono; [exact HVw | exact Hj].
  Qed.

  Theorem preserves_linking f x e1 e1' e2 e2' :
    f <> x ->
    ~ (f \in occurs_free e1) ->
    ~ (f \in occurs_free e2) ->
    trans_correct_top e1 e1' ->
    trans_correct_top e2 e2' ->
    trans_correct_top (link f x e1 e2) (clink x e1' e2').
  Proof.
    intros Hfx Hf1 Hf2 [Hfree1 [Hunits1 He1]] [Hfree2 [Hunits2 He2]].
    split; [| split].
    - intros y Hy.
      unfold Ensembles.In, clink in Hy.
      inv Hy.
      + apply link_free_e1; [exact Hf1 | apply Hfree1; assumption].
      + apply link_free_e2; [exact Hf2 | apply Hfree2; assumption | assumption].
    - (* the units of a link are those of its components *)
      intros A Hu.
      unfold clink in Hu.
      inv Hu; [apply Hunits1 | apply Hunits2]; assumption.
    - intros θ cce c1 c3 Hcol Hθ Hesc_ok i ρ1 ρ2 HG.
      destruct (coloring_link_inv Hcol) as [c2 [cce1 [cce2 [Heq [Hcol1 Hcol2]]]]].
      subst cce.
      pose proof (analysis_context_of_link1 Hθ) as Hθ1.
      pose proof (analysis_context_of_link2 Hθ) as Hθ2.
      unfold E_top, E_top'.
      intros j1 r1 Hj1 Hstep.
      destruct (bstep_link_origin Hstep) as
        [HOOT | [[ca [fl [-> [-> Hs1]]]] | [ca [cb [v [Heqj [Hs1 Hs2]]]]]]].
      + (* out of time: so is the linked program, right away *)
        subst r1.
        exists 0, COOT, (Empty_set _).
        split; [apply CbstepTF_link_OOT | exact I].
      + (* The first unit raises an error, and the second unit never runs. *)
        pose proof (He1 θ cce1 c1 c2 Hcol1 Hθ1 Hesc_ok i _ ρ2
                      (G_top_link1 θ i f x e1 e2 ρ1 ρ2 Hf1 HG)) as HE1.
        destruct (HE1 ca (Err fl) ltac:(lia) Hs1) as [j2 [r2 [I2 [Hc1 HR1]]]].
        destruct r2 as [| v2 | site fl']; try solve [destruct HR1].
        exists (S (S j2)), (CErr site fl'), I2; split.
        * apply CbstepTF_link_Step; eapply CbstepT_link_Err; exact Hc1.
        * exact HR1.
      + subst j1.
        (* run the first component *)
        pose proof (He1 θ cce1 c1 c2 Hcol1 Hθ1 Hesc_ok i _ ρ2
                      (G_top_link1 θ i f x e1 e2 ρ1 ρ2 Hf1 HG)) as HE1.
        destruct (HE1 ca (Res v) ltac:(lia) Hs1) as [j2 [r2 [I2 [Hc1 HR1]]]].
        destruct r2 as [| v2 | site fl]; try solve [destruct HR1].
        (* run the second component with its result bound to `x` *)
        pose proof (G_top_link2 θ i (i - ca) f x e1 e2 ρ1 ρ2 v v2
                      ltac:(lia) Hf1 Hf2 HG HR1) as HG2.
        pose proof (He2 θ cce2 c2 c3 Hcol2 Hθ2 Hesc_ok (i - ca) _ _ HG2) as HE2.
        destruct (HE2 cb r1 ltac:(lia) Hs2) as [j3 [r3 [I3 [Hc2 HR2]]]].
        destruct v2 as [A [c l] w].
        exists (S (S (j2 + j3))), r3, (I2 :|: I3).
        split.
        * apply CbstepTF_link_Step.
          eapply CbstepT_link_Res; [exact Hc1 | exact Hc2].
        * apply (R_top_mono θ (i - ca - cb)); [exact HR2 | lia].
  Qed.

End Linking.

End AAM.

(* --------------------------------------------------------------- *)
(* Instances                                                         *)
(* --------------------------------------------------------------- *)

(* Pair with any allocation policy for analyses without primitive syntax. *)
Module NoPrimParams <: PRIM_PARAMS.
  Definition signature : PrimSig := NoPrim.signature.
  #[local] Existing Instance signature.

  Definition semantics : @PrimSem signature := NoPrim.semantics.
  #[local] Existing Instance semantics.

  Definition apval := unit.
  Definition aptop : apval := tt.
  Definition approx_pval (_ : apval) (_ : pval) : Prop := True.
  Lemma approx_pval_top n : approx_pval aptop n.
  Proof. exact I. Qed.

  Definition apsem (_ : prim) (_ : list (option (pshape apval))) : Ensemble (pout apval perr) :=
    Empty_set _.
  Lemma apsem_sound p avs vs :
    Forall2 (approx_pshape approx_pval) avs vs ->
    exists o, (o \in apsem p avs) /\ approx_pout approx_pval o (psem p vs).
  Proof. destruct p. Qed.
End NoPrimParams.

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
  Lemma atime_of_time0 c : atime_of c time0 = atime0.
  Proof. reflexivity. Qed.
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

  Lemma acalls_of_nil c :
    acalls_of c [] = [].
  Proof. unfold acalls_of, truncate; rewrite firstn_nil; reflexivity. Qed.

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
  Lemma atime_of_time0 c : atime_of c time0 = atime0.
  Proof. apply acalls_of_nil. Qed.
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
  Lemma atime_of_time0 c : atime_of c time0 = atime0.
  Proof. apply acalls_of_nil. Qed.
  Lemma approx_time0 c : approx_time c atime0 time0.
  Proof. apply approx_calls_nil. Qed.
End KCFAP4FParams.
