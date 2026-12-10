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

(* Following "Abstracting Abstract Machines", an analysis is fixed by:
     - [time]  : abstract time (the context a piece of code runs in);
     - [addr]  : abstract value addresses, and [alloc] choosing one for a
                 variable bound in a given context;
     - [tick]  : the context a callee is entered in;
     - [kaddr] : abstract continuation addresses, and [kalloc] choosing one
                 for the entry of a callee.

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

  Parameter time : Type.
  Parameter addr : Type.
  Parameter kaddr : Type.

  (* Address of a variable bound in a context. *)
  Parameter alloc : var -> time -> addr.

  (* Abstract binding environment: the address each variable in scope is
     bound at.  It generalizes kCFA's [M.t acalls], where the address of [x]
     bound in [δ] is [(x, δ)]. *)
  Definition abenv := M.t addr.

  (* [tick l δ l' β']: context entered by a call at site [l], made in context
     [δ], to a closure introduced at [l'] closing over [β'].  The unknown
     context calls us from the call site [l_top_elim]. *)
  Parameter tick : label -> time -> label -> abenv -> time.

  (* [kalloc l β δ']: continuation address for entering the body of the
     closure introduced at [l], closing over [β], in context [δ']. *)
  Parameter kalloc : label -> abenv -> time -> kaddr.

End AAM_PARAMS.

Module AAM (Import P : AAM_PARAMS).

(* --------------------------------------------------------------- *)
(* Binding environments                                              *)
(* --------------------------------------------------------------- *)

Definition abenv_get (β : abenv) (x : var) : option addr := M.get x β.

(* Bind [x] in context [δ]. *)
Definition abenv_set (x : var) (δ : time) (β : abenv) : abenv :=
  M.set x (alloc x δ) β.

(* Bind every variable of [xs] in context [δ]. *)
Definition abenv_set_list (xs : list var) (δ : time) (β : abenv) : abenv :=
  fold_right (fun x β => abenv_set x δ β) β xs.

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

(* The (widened, global) value store. *)
Definition astore := addr -> avals.

(* The return store: what may be returned to a continuation stored at a
   continuation address. *)
Definition aret := kaddr -> avals.

(* Entry contexts, keyed by the closure's introduction label. *)
Definition actx := label -> Ensemble time.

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
   flow into [R].  The callee is entered in [δ' = tick l δ l' β']:
     - [δ'] is recorded as an entry context of [l'], so that the body is
       analysed in it (see [Acheck_fun]);
     - the closure is bound to its own name, and each argument to its
       parameter, at the addresses allocated in [δ'];
     - whatever is returned to [kalloc l' β' δ'] is returned here.
   Only callees of the call's arity are constrained: a call of any other
   arity gets stuck. This single definition replaces the four copies of the
   same conjunction in kCFA. *)
Definition aapply_one (A : analysis_result) (l : label) (δ : time) (β : abenv)
           (xs : list var) (av : aval) (R : avals) : Prop :=
  match av with
  | AVfun l' f' β' xs' e' =>
      length xs = length xs' ->
      let δ' := tick l δ l' β' in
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
Definition aapply (A : analysis_result) (l : label) (δ : time) (β : abenv)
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
  | AVconstr _ _ as_ =>
      forall a, nth_error as_ n = Some a -> ai_str A a \subset T
  | _ => True
  end.

(* The projection [Eproj x l n y k] reads the [n]th field of everything that
   reaches [y], and the result flows into [T] (the value set of [x]).  If
   that includes the unknown, the field is unknown, and -- since [AVtop] also
   stands for our own escaped constructors -- each of them may be the
   projected value. *)
Definition aproj (A : analysis_result) (β : abenv) (n : nat) (y : var)
           (T : avals) : Prop :=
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
          let δ' := tick l_top_elim δ l β in
          (δ' \in ai_ctx A l) /\
          (AVfun l f β xs e \in ai_str A (alloc f δ')) /\
          (forall x, List.In x xs -> AVtop \in ai_str A (alloc x δ')) /\
          (ai_ret A (kalloc l β δ') \subset ai_esc A)) /\
    (forall l t as_ a,
        (AVconstr l t as_ \in ai_esc A) ->
        List.In a as_ ->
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
     forall l' t as_, (AVconstr l' t as_ \in ai_esc A) -> ((l', l) \in ai_int A)).

(* --------------------------------------------------------------- *)
(* The Abstract Semantics                                            *)
(* --------------------------------------------------------------- *)

(* [acheck A δ β e R]: [A] is acceptable for [e], run in context [δ] with the
   variables in scope bound at the addresses given by [β], and [R]
   over-approximates the values [e] may return. *)
Inductive acheck (A : analysis_result) : time -> abenv -> exp -> avals -> Prop :=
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
    (forall as_, get_list ys β = Some as_ ->
                 AVconstr l t as_ \in ai_str A (alloc x δ)) ->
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

End AAM.

(* --------------------------------------------------------------- *)
(* Instances                                                         *)
(* --------------------------------------------------------------- *)

(* 0CFA: one context, one address per variable, one return set per lambda.
   (The constructor domain is the field-sensitive one above, so this is
   slightly more precise than SimpleCFA.v on projections.) *)
Module ZeroCFAParams <: AAM_PARAMS.
  Definition time := unit.
  Definition addr := var.
  Definition kaddr := label.
  Definition alloc (x : var) (_ : time) : addr := x.
  Definition abenv := M.t addr.
  Definition tick (_ : label) (_ : time) (_ : label) (_ : abenv) : time := tt.
  Definition kalloc (l : label) (_ : abenv) (_ : time) : kaddr := l.
End ZeroCFAParams.

(* kCFA, as in kCFA.v: the context is the truncated call string, a variable
   bound in [δ] lives at [(x, δ)], and returns are keyed by [(l, δ')]. *)
Module Type KPARAM.
  Parameter k : nat.
End KPARAM.

Module KCFAParams (K : KPARAM) <: AAM_PARAMS.
  Definition time := list label.
  Definition addr := (var * time)%type.
  Definition kaddr := (label * time)%type.
  Definition alloc (x : var) (δ : time) : addr := (x, δ).
  Definition abenv := M.t addr.
  Definition tick (l : label) (δ : time) (_ : label) (_ : abenv) : time :=
    firstn K.k (l :: δ).
  Definition kalloc (l : label) (_ : abenv) (δ' : time) : kaddr := (l, δ').
End KCFAParams.

(* kCFA with "pushdown for free" continuation addresses (Gilray et al.,
   POPL'16): the return set is keyed by the full entry configuration
   (callee, closure environment, entry context), so two closures of the same
   lambda entered in the same context no longer share a return set. *)
Module KCFAP4FParams (K : KPARAM) <: AAM_PARAMS.
  Definition time := list label.
  Definition addr := (var * time)%type.
  Definition abenv := M.t addr.
  Definition kaddr := (label * abenv * time)%type.
  Definition alloc (x : var) (δ : time) : addr := (x, δ).
  Definition tick (l : label) (δ : time) (_ : label) (_ : abenv) : time :=
    firstn K.k (l :: δ).
  Definition kalloc (l : label) (β : abenv) (δ' : time) : kaddr := (l, β, δ').
End KCFAP4FParams.
