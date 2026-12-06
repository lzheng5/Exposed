From Coq Require Import ZArith.ZArith Sets.Ensembles Lists.List.
From compcert.lib Require Export Maps.
From CertiCoq.LambdaANF Require Import Ensembles_util map_util set_util List_util tactics.
From CertiCoq.Libraries Require Import maps_util.
Import ListNotations.
Require Import Lia.
From Hammer Require Import Hammer Tactics Reflect.

From Common Require Import Util.
From SemAnnotate Require Import LabeledANF CFABase CFAProp.

(* kCFA *)
(* Please note that everything related to the analysis is *static*. *)

(* Precision of the CFA *)
Parameter k : nat.

(* Keep only the [k] most recent call sites. *)
Definition truncate {A : Type} (xs : list A) := firstn k xs.

Lemma truncate_empty {A} :
  @truncate A [] = [].
Proof. unfold truncate. destruct k; auto. Qed.

(* Extend a call string with a call site, most recent first. *)
Definition push {A : Type} (x : A) (xs : list A) : list A := x :: xs.

(* The context entered by a call made at site [l] from context [δ]:
   [push] followed by [truncate]. *)
Definition tpush {A : Type} (x : A) (xs : list A) : list A := truncate (push x xs).

(* --------------------------------------------------------------- *)
(* Contexts                                                          *)
(* --------------------------------------------------------------- *)

(* Abstract call String, most recent call site first.
   Note the abstract call string is always truncated, which uses `tpush`. *)
Definition acalls := list label.

(* Abstract binding environment: the context in which each variable in scope
     was bound.  It is the abstraction of a concrete environment [ρ], and is
     kept as a [M.t] so that it can be read off [ρ] by [M.map]. *)
Definition abenv := M.t acalls.

Definition abenv_get (β : abenv) (x : var) : acalls :=
  match M.get x β with
  | Some δ => δ
  | None => []
  end.

Definition abenv_set (x : var) (δ : acalls) (β : abenv) : abenv :=
  M.set x δ β.

(* Bind every variable of [xs] in context [δ]. *)
Definition abenv_set_list (xs : list var) (δ : acalls) (β : abenv) : abenv :=
  fold_right (fun x β => abenv_set x δ β) β xs.

Lemma abenv_get_set_eq x δ β :
  abenv_get (abenv_set x δ β) x = δ.
Proof. unfold abenv_get, abenv_set; rewrite M.gss; reflexivity. Qed.

Lemma abenv_get_set_neq x y δ β :
  x <> y ->
  abenv_get (abenv_set x δ β) y = abenv_get β y.
Proof. intros Hxy; unfold abenv_get, abenv_set; rewrite M.gso by congruence; reflexivity. Qed.

(* Every variable of [xs] is bound in context [δ] by [abenv_set_list xs δ]. *)
Lemma abenv_get_set_list_In x xs δ β :
  List.In x xs ->
  abenv_get (abenv_set_list xs δ β) x = δ.
Proof.
  unfold abenv_set_list.
  induction xs as [| y xs IH]; intros Hin; cbn [fold_right]; [destruct Hin |].
  destruct (M.elt_eq y x) as [-> | Hneq].
  - apply abenv_get_set_eq.
  - rewrite abenv_get_set_neq by exact Hneq.
    apply IH.
    destruct Hin as [Heq | Hin']; [contradiction | exact Hin'].
Qed.

(* --------------------------------------------------------------- *)
(* Abstract values                                                   *)
(* --------------------------------------------------------------- *)

(* An abstract value is an allocation site, summarised:
     - a closure is its introduction label together with its (syntactic) code
       and the binding environment it closes over -- the latter says in which
       context each free variable of the body has to be looked up;
     - a constructor is its introduction label together with its tag -- its
       fields are read back through the field set [ai_fld] of that label,
       which is what makes the domain finite;
     - [AVtop] is the single abstract value standing for everything unknown:
       any foreign value, and any of our values that has escaped to the
       context.  Its introduction clabel is [l_top_intro]. *)
Inductive aval : Type :=
| AVtop : aval
| AVfun : label -> var -> abenv -> list var -> exp -> aval
| AVconstr : label -> ctor_tag -> aval.

Definition avals := Ensemble aval.

Definition label_of (av : aval) : label :=
  match av with
  | AVtop => l_top_intro
  | AVfun l _ _ _ _ => l
  | AVconstr l _ => l
  end.

(* Abstract environment (store): one value set per variable and the context it
     was bound in (polyvariant). *)
Definition aenv := (var * acalls) -> avals.

(* Abstract return sets, keyed by the closure's introduction label and the
     context its body is entered in. *)
Definition aret := (label * acalls) -> avals.

(* Abstract field sets, keyed by the constructor's introduction label: every
     field of every constructor allocated at a site is collected in [afld] at
     that site (field- and context-insensitive; the field values themselves
     still carry their binding environments). *)
Definition afld := label -> avals.

(* Abstract entry contexts, keyed by the closure's introduction label: every
     context in which the body may be entered. *)
Definition actx := label -> Ensemble acalls.

(* --------------------------------------------------------------- *)
(* The analysis result                                             *)
(* --------------------------------------------------------------- *)
Record analysis_result : Type :=
  mk_analysis_result {
      ai_env : aenv;           (* value sets                                 *)
      ai_ret : aret;           (* return sets                                *)
      ai_fld : afld;           (* field sets                                 *)
      ai_ctx : actx;           (* entry contexts                             *)
      ai_esc : avals;          (* values that may escape to the context      *)
      ai_int : ainteractions   (* statically predicted interactions          *)
    }.

(* The value set of [x] in scope [β]: look [x] up at the context it was bound in. *)
Definition aeval (A : analysis_result) (β : abenv) (x : var) : avals :=
  ai_env A (x, abenv_get β x).

(* What the context may do with a value we handed it.  [ai_esc] has to be closed
     under this: the context can eliminate an escaped value, call an escaped
     closure with arbitrary (hence unknown) arguments and keep whatever it
     returns, and project out of an escaped constructor.  The context may call
     an escaped closure from any call site and any call string, so its body has
     to be entered in every context [δ]. *)
Definition escapes_ok (A : analysis_result) : Prop :=
  (forall av,
      (av \in ai_esc A) ->
      ((label_of av, l_top_elim) \in ai_int A)) /\
    (forall l β f xs e,
        (AVfun l f β xs e \in ai_esc A) ->
        forall δ,
          (δ \in ai_ctx A l) /\
          (AVfun l f β xs e \in ai_env A (f, δ)) /\
          (forall x, List.In x xs -> (AVtop \in aeval A (abenv_set_list xs δ (M.set f δ β)) x)) /\ (* [AVtop] only flows into the variable under [δ] *)
          (ai_ret A (l, δ) \subset ai_esc A)) /\
    (forall l t,
        (AVconstr l t \in ai_esc A) ->
        (ai_fld A l \subset ai_esc A)).

(* --------------------------------------------------------------- *)
(* The Abstract Semantics                                            *)
(* --------------------------------------------------------------- *)

(* Interactions at Elimination Sites *)
(* The call site `l` eliminates everything that reaches `f`; since `AVtop`
   also stands for our own escaped closures, it eliminates each of them as
   well. *)
Definition aelim_fun_int (A : analysis_result) (β : abenv) (f : var) (l : label) : Prop :=
  (forall av, (av \in aeval A β f) -> ((label_of av, l) \in ai_int A)) /\
    ((AVtop \in aeval A β f) ->
     forall l' f' β' xs' e', (AVfun l' f' β' xs' e' \in ai_esc A) -> ((l', l) \in ai_int A)).

(* The elimination site `l` of a constructor held in `y` (by a projection or
   a case) eliminates everything that reaches `y`; since `AVtop` also stands
   for our own escaped constructors, it eliminates each of them as well. *)
Definition aelim_constr_int (A : analysis_result) (β : abenv) (y : var) (l : label) : Prop :=
  (forall av, (av \in aeval A β y) -> ((label_of av, l) \in ai_int A)) /\
    ((AVtop \in aeval A β y) ->
     forall l' t, (AVconstr l' t \in ai_esc A) -> ((l', l) \in ai_int A)).

(* [acheck A δ β e R] reads: the analysis result [A] is acceptable
     for [e], analysed in context [δ] with the variables in scope bound as
     described by [β], and [R] over-approximates the values [e] may return.
     This is the "abstract semantics": a declarative
     constraint system rather than a fixpoint computation, so any solver that
     produces an [analysis_result] may be plugged in and checked against it. *)
Inductive acheck (A : analysis_result) : acalls -> abenv -> exp -> avals -> Prop :=
| Acheck_ret :
  forall {δ β x R},
    (aeval A β x \subset R) ->
    acheck A δ β (Eret x) R

| Acheck_fun :
  forall {δ β f l xs e k R},
    (* the closure introduced here, closing over [β], flows into [f] *)
    (AVfun l f β xs e \in ai_env A (f, δ)) ->
    (* its body is analysed here, once per context it may be entered in, and
       returns into [ai_ret A (l, δ')] *)
    (forall δ',
        (δ' \in ai_ctx A l) ->
        acheck A δ' (abenv_set_list xs δ' (M.set f δ' β)) e (ai_ret A (l, δ'))) ->
    acheck A δ (M.set f δ β) k R ->
    acheck A δ β (Efun f l xs e k) R

| Acheck_app :
  forall {δ β f l xs R},
    (* the call site l eliminates everything that reaches [f] *)
    aelim_fun_int A β f l ->

    (* internal call: the callee is entered in context [tpush l δ]; arguments
       flow to parameters, results flow out.  Only callees of the call's arity
       are constrained: a call of any other arity gets stuck (`set_lists`
       fails), so it never needs a flow *)
    (forall l' f' β' xs' e',
        (AVfun l' f' β' xs' e' \in aeval A β f) ->
        length xs = length xs' ->
          (tpush l δ \in ai_ctx A l') /\
          (AVfun l' f' β' xs' e' \in ai_env A (f', tpush l δ)) /\
          Forall2 (fun x x' => aeval A β x \subset ai_env A (x', tpush l δ)) xs xs' /\
          (ai_ret A (l', tpush l δ) \subset R)) ->

    (* unknown callee: the arguments escape and the result is unknown; since
       `AVtop` also stands for our own escaped closures, the callee may be any
       of them, which is then called as a known callee *)
    ((AVtop \in aeval A β f) ->
       Forall (fun x => aeval A β x \subset ai_esc A) xs /\ (* each argument can escape *)
       (AVtop \in R) /\ (* result is unknown *)
       (forall l' f' β' xs' e',
           (AVfun l' f' β' xs' e' \in ai_esc A) ->
             length xs = length xs' ->
             (tpush l δ \in ai_ctx A l') /\
             (AVfun l' f' β' xs' e' \in ai_env A (f', tpush l δ)) /\
             Forall2 (fun x x' => aeval A β x \subset ai_env A (x', tpush l δ)) xs xs' /\ (* call the escaping function with the current arguments *)
             (ai_ret A (l', tpush l δ) \subset R))) -> (* what each escaping function may return can also be returned from this callsite *)

    acheck A δ β (Eapp f l xs) R

(* A call whose result is bound at [x]: checked as `Acheck_app`, except that
   the result flows into [x], bound in the caller's context [δ], rather than
   into [R]. *)
| Acheck_letapp :
  forall {δ β x f l xs k R},
    aelim_fun_int A β f l ->
    (forall l' f' β' xs' e',
        (AVfun l' f' β' xs' e' \in aeval A β f) ->
        length xs = length xs' ->
          (tpush l δ \in ai_ctx A l') /\
          (AVfun l' f' β' xs' e' \in ai_env A (f', tpush l δ)) /\
          Forall2 (fun y y' => aeval A β y \subset ai_env A (y', tpush l δ)) xs xs' /\
          (ai_ret A (l', tpush l δ) \subset ai_env A (x, δ))) ->
    ((AVtop \in aeval A β f) ->
       Forall (fun y => aeval A β y \subset ai_esc A) xs /\
       (AVtop \in ai_env A (x, δ)) /\
       (forall l' f' β' xs' e',
           (AVfun l' f' β' xs' e' \in ai_esc A) ->
             length xs = length xs' ->
             (tpush l δ \in ai_ctx A l') /\
             (AVfun l' f' β' xs' e' \in ai_env A (f', tpush l δ)) /\
             Forall2 (fun y y' => aeval A β y \subset ai_env A (y', tpush l δ)) xs xs' /\
             (ai_ret A (l', tpush l δ) \subset ai_env A (x, δ)))) ->
    acheck A δ (M.set x δ β) k R ->
    acheck A δ β (Eletapp x f l xs k) R

| Acheck_constr :
  forall {δ β x l t ys k R},
    (* the constructor introduced here flows into [x], bound in context [δ] *)
    (AVconstr l t \in ai_env A (x, δ)) ->
    (* its fields, each read at the context it was bound in, flow into the
       (context-insensitive) field set of its site *)
    Forall (fun y => aeval A β y \subset ai_fld A l) ys ->
    acheck A δ (M.set x δ β) k R ->
    acheck A δ β (Econstr x l t ys k) R

| Acheck_proj :
  forall {δ β x l n y k R},
    aelim_constr_int A β y l ->
    (* internal constructor: its fields flow into [x], bound in context [δ] *)
    (forall l' t, (AVconstr l' t \in aeval A β y) -> ai_fld A l' \subset ai_env A (x, δ)) ->
    (* unknown constructor: the field is unknown; since `AVtop` also stands for
       our own escaped constructors, their fields flow into [x] as well *)
    ((AVtop \in aeval A β y) ->
       (AVtop \in ai_env A (x, δ)) /\
         (forall l' t, (AVconstr l' t \in ai_esc A) -> ai_fld A l' \subset ai_env A (x, δ))) ->
    acheck A δ (M.set x δ β) k R ->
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

Lemma acheck_letapp_inv {A δ β x f l xs k R} :
  acheck A δ β (Eletapp x f l xs k) R ->
  aelim_fun_int A β f l /\
    (forall l' f' β' xs' e',
        (AVfun l' f' β' xs' e' \in aeval A β f) ->
        length xs = length xs' ->
          (tpush l δ \in ai_ctx A l') /\
          (AVfun l' f' β' xs' e' \in ai_env A (f', tpush l δ)) /\
          Forall2 (fun y y' => aeval A β y \subset ai_env A (y', tpush l δ)) xs xs' /\
          (ai_ret A (l', tpush l δ) \subset ai_env A (x, δ))) /\
    ((AVtop \in aeval A β f) ->
       Forall (fun y => aeval A β y \subset ai_esc A) xs /\
       (AVtop \in ai_env A (x, δ)) /\
       (forall l' f' β' xs' e',
           (AVfun l' f' β' xs' e' \in ai_esc A) ->
             length xs = length xs' ->
             (tpush l δ \in ai_ctx A l') /\
             (AVfun l' f' β' xs' e' \in ai_env A (f', tpush l δ)) /\
             Forall2 (fun y y' => aeval A β y \subset ai_env A (y', tpush l δ)) xs xs' /\
             (ai_ret A (l', tpush l δ) \subset ai_env A (x, δ)))) /\
    acheck A δ (M.set x δ β) k R.
Proof.
  intros H; inv H.
  split; [assumption | split; [assumption | split; assumption]].
Qed.

Lemma acheck_constr_inv {A δ β x l t ys k R} :
  acheck A δ β (Econstr x l t ys k) R ->
  (AVconstr l t \in ai_env A (x, δ)) /\
    Forall (fun y => aeval A β y \subset ai_fld A l) ys /\
    acheck A δ (M.set x δ β) k R.
Proof. intros H; inv H; split; [assumption | split; assumption]. Qed.

Lemma acheck_proj_inv {A δ β x l n y k R} :
  acheck A δ β (Eproj x l n y k) R ->
  aelim_constr_int A β y l /\
    (forall l' t, (AVconstr l' t \in aeval A β y) -> ai_fld A l' \subset ai_env A (x, δ)) /\
    ((AVtop \in aeval A β y) ->
       (AVtop \in ai_env A (x, δ)) /\
         (forall l' t, (AVconstr l' t \in ai_esc A) -> ai_fld A l' \subset ai_env A (x, δ))) /\
    acheck A δ (M.set x δ β) k R.
Proof.
  intros H; inv H.
  split; [assumption | split; [assumption | split; assumption]].
Qed.

Lemma acheck_case_aelim_constr_int {A δ β x l cl R} :
  acheck A δ β (Ecase x l cl) R ->
  aelim_constr_int A β x l.
Proof.
  induction cl as [| [t e] cl IH]; intros Hack; inv Hack.
  - assumption.
  - apply IH; assumption.
Qed.

Lemma acheck_case_cons_inv {A δ β x l t e cl R} :
  acheck A δ β (Ecase x l ((t, e) :: cl)) R ->
  acheck A δ β e R /\ acheck A δ β (Ecase x l cl) R.
Proof. intros H; inv H; split; assumption. Qed.

(* Checking Semantics With Respect to Colored Label Pair Set *)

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
   - at (x', tpush l δ) in the callee.
   No single per-value β can describe both. *)
Inductive cval : Type :=
| CVfun : var -> abenv -> M.t (ctag cval) -> list var -> exp -> cval
| CVconstr : ctor_tag -> list (ctag cval) -> cval.

Hint Constructors cval : core.

Definition clval := ctag cval.

Definition CTag A c l cv := CTAG cval A (c, l) cv.

(* The abstract value of a value allocated at `l`. *)
Definition aval_of (l : label) (v : cval) : aval :=
  match v with
  | CVfun f β _ xs e => AVfun l f β xs e
  | CVconstr t _ => AVconstr l t
  end.

(* Environment *)
Definition cenv := M.t clval.

(* Result *)
Inductive cres : Type :=
| COOT
| CRes : clval -> cres.

Hint Constructors cres : core.

(* Concrete call strings
   Note the concrete call strings are always untruncated, which uses `push`. *)
Definition calls := list clabel.

(* The abstract call site of a colored call site, as seen from the unit
   wearing color `c`: one of our call sites is itself, a foreign call site is
   `l_top_elim`. *)
Definition aclabel_of (c : color) (cl : clabel) : label :=
  let (c', l) := cl in if Nat.eq_dec c' c then l else l_top_elim.

(* The abstract call string of a concrete one, as seen from the unit wearing
   color `c`: its [k] most recent call sites, abstracted. *)
Definition acalls_of (c : color) (cs : calls) : acalls :=
  truncate (map (aclabel_of c) cs).

(* Abstracting commutes with pushing a call site. *)
Lemma acalls_of_cons c cl cs :
  acalls_of c (cl :: cs) = tpush (aclabel_of c cl) (acalls_of c cs).
Proof.
  unfold acalls_of, tpush, push, truncate; cbn [map].
  destruct k as [| n]; [reflexivity |].
  cbn [firstn]; f_equal.
  (* [cbn] unfolds the inner [firstn (S n) _] into a [match]; it is still
     convertible to [firstn (S n) _], so close the goal up to conversion *)
  assert (H : firstn n (firstn (S n) (map (aclabel_of c) cs)) = firstn n (map (aclabel_of c) cs))
    by (rewrite firstn_firstn, Nat.min_l by lia; reflexivity).
  exact (eq_sym H).
Qed.

(* Internal call: made at one of our own call sites. *)
Lemma acalls_of_internal c l cs :
  acalls_of c ((c, l) :: cs) = tpush l (acalls_of c cs).
Proof.
  rewrite acalls_of_cons.
  change (aclabel_of c (c, l)) with (if Nat.eq_dec c c then l else l_top_elim).
  destruct (Nat.eq_dec c c) as [_ | Hneq]; [reflexivity | exfalso; apply Hneq; reflexivity].
Qed.

(* Foreign call: made at a call site of another unit. *)
Lemma acalls_of_external c c' l cs :
  c' <> c ->
  acalls_of c ((c', l) :: cs) = tpush l_top_elim (acalls_of c cs).
Proof.
  intros Hneq.
  rewrite acalls_of_cons.
  change (aclabel_of c (c', l)) with (if Nat.eq_dec c' c then l else l_top_elim).
  destruct (Nat.eq_dec c' c); [contradiction | reflexivity].
Qed.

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
    approx_env (fun_fv f xs e) (ai_env A) β ρ ->
    approx_val' A (AVfun l f β xs e) (CVfun f β ρ xs e)

(* A constructor is approximated by its own allocation site.  Its fields are
   approximated by the field set of that site, which the logical relation
   records for every constructor it relates. *)
| Approx_CVconstr :
  forall A l t vs,
    approx_val' A (AVconstr l t) (CVconstr t vs)

(* Every value bound in `ρ` at a variable of `Γ` is approximated by some
   abstract value in the value set of its variable, looked up under `β` as
   `aeval` does. *)
with approx_env : vars -> aenv -> abenv -> cenv -> Prop :=
| Approx_env :
  forall AE Γ β ρ,
    (forall x v,
        (x \in Γ) ->
        ρ ! x = Some v ->
        exists av, (av \in AE (x, abenv_get β x)) /\ approx_val av v) ->
    approx_env Γ AE β ρ.

Hint Constructors approx_val : core.
Hint Constructors approx_val' : core.
Hint Constructors approx_env : core.

Scheme approx_val_mut := Induction for approx_val Sort Prop
with approx_val'_mut := Induction for approx_val' Sort Prop
with approx_env_mut := Induction for approx_env Sort Prop.

(* `v` is approximated by some abstract value in `avs`. *)
Definition approx_vals (avs : avals) (v : clval) : Prop :=
  exists av, (av \in avs) /\ approx_val av v.

Lemma approx_vals_subset {AE x' v} {x : var}:
  approx_vals (AE x) v ->
  (AE x) \subset (AE x') ->
  approx_vals (AE x') v.
Proof. unfold approx_vals. fcrush. Qed.

Lemma approx_vals_subset_list {AE xs vs2} :
  Forall2 (fun (x : var) (v : clval) => approx_vals (AE x) v) xs vs2 ->
  forall xs',
    Forall2 (fun x x' : var => AE x \subset AE x') xs xs' ->
    Forall2 (fun (x : var) (v1 : clval) => approx_vals (AE x) v1) xs' vs2.
Proof.
  intro H.
  induction H; intros; simpl.
  - inv H; auto.
  - inv H1.
    constructor; auto.
    eapply approx_vals_subset; eauto.
Qed.

Lemma set_lists_approx_top {AE xs vs ρ ρ'} :
  (forall x, List.In x xs -> AVtop \in AE x) ->
  set_lists xs vs ρ = Some ρ' ->
  Forall2 (fun x v => approx_vals (AE x) v) xs vs.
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

Lemma approx_env_subset {AE β Γ Γ' ρ} :
  approx_env Γ AE β ρ ->
  Γ' \subset Γ ->
  approx_env Γ' AE β ρ.
Proof. intros Henv Hsub; inv Henv; constructor; eauto. Qed.

Lemma approx_env_get {AE β Γ ρ x v} :
  approx_env Γ AE β ρ ->
  (x \in Γ) ->
  ρ ! x = Some v ->
  approx_vals (AE (x, (abenv_get β x))) v.
Proof. intros Henv Hx Hget; inv Henv; unfold approx_vals; eauto. Qed.

Lemma approx_env_get_list {AE Γ β ρ} :
  approx_env Γ AE β ρ ->
  forall xs vs,
    FromList xs \subset Γ ->
    get_list xs ρ = Some vs ->
    Forall2 (fun x v => approx_vals (AE (x, abenv_get β x)) v) xs vs.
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

Lemma approx_env_set {AE β Γ ρ} x δ v :
  approx_env Γ AE β ρ ->
  approx_vals (AE (x, δ)) v ->
  approx_env (x |: Γ) AE (abenv_set x δ β) (M.set x v ρ).
Proof.
  intros Henv Hv.
  inv Henv.
  constructor; intros y w Hy Hget.
  destruct (M.elt_eq x y); subst.
  - rewrite M.gss in Hget; inv Hget.
    rewrite abenv_get_set_eq.
    exact Hv.
  - rewrite M.gso in Hget by auto.
    rewrite abenv_get_set_neq by auto.
    inv Hy; [inv H0; contradiction | eauto].
Qed.

(* The parameters [xs] are all bound in the same context [δ]. *)
Lemma approx_env_set_lists {AE Γ β ρ} δ :
  approx_env Γ AE β ρ ->
  forall xs vs ρ',
    Forall2 (fun x v => approx_vals (AE (x, δ)) v) xs vs ->
    set_lists xs vs ρ = Some ρ' ->
    approx_env (FromList xs :|: Γ) AE (abenv_set_list xs δ β) ρ'.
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
    + apply approx_env_set; [eapply IHxs; eauto | eassumption].
    + intros y Hy.
      inv Hy.
      * destruct H as [-> | Hin].
        -- apply Union_introl; apply In_singleton.
        -- apply Union_intror; apply Union_introl; exact Hin.
      * apply Union_intror; apply Union_intror; exact H.
Qed.

(* The fields of a constructor, read from the variables `xs`, flow into a
   value set `avs` that includes the value sets of all the variables. *)
Lemma approx_vals_fields {AE : afld} {xs vs avs} :
  Forall2 (fun x v => approx_vals (AE x) v) xs vs ->
  Forall (fun x => AE x \subset avs) xs ->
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

(* `approx_clabel c l cl`: the abstract call site `l` approximates the
   colored call site `cl`, as seen from the unit wearing color `c`:
   - one of our call sites is approximated by itself;
   - a foreign call site is approximated by `l_top_elim`, as for interactions. *)
Definition approx_clabel (c : color) (l : label) (cl : clabel) : Prop :=
  match cl with
  | (c', l') => (c' = c -> l = l') /\ (c' <> c -> l = l_top_elim)
  end.

(* `approx_calls c δ cs`: the abstract call string `δ` approximates the
   concrete call string `cs`, as seen from the unit wearing color `c`: `δ`
   approximates, site by site, the [k] most recent call sites of `cs`. *)
Definition approx_calls (c : color) (δ : acalls) (cs : calls) : Prop :=
  Forall2 (approx_clabel c) δ (truncate cs).

Lemma Forall2_firstn {A B} (R : A -> B -> Prop) n xs ys :
  Forall2 R xs ys ->
  Forall2 R (firstn n xs) (firstn n ys).
Proof.
  intros H; revert n.
  induction H; intros [| n]; simpl; constructor; auto.
Qed.

Lemma approx_calls_nil c :
  approx_calls c [] [].
Proof. unfold approx_calls, truncate. destruct k; auto. Qed.

(* A call made at a site approximated by `l` extends the call string. *)
Lemma approx_calls_push {c δ cs} l cl :
  approx_clabel c l cl ->
  approx_calls c δ cs ->
  approx_calls c (tpush l δ) (cl :: cs).
Proof.
  unfold approx_calls, tpush, push, truncate.
  intros Hl H.
  (* [simpl] only the goal: in [H], [firstn (S n) cs] has to stay folded for
     [firstn_firstn] to apply *)
  revert H; destruct k as [| n]; intros H; simpl.
  - constructor.
  - constructor; [exact Hl |].
    pose proof (Forall2_firstn _ n _ _ H) as H'.
    rewrite firstn_firstn in H'.
    rewrite Nat.min_l in H' by lia.
    exact H'.
Qed.

(* Internal call: made at one of our own call sites. *)
Lemma approx_calls_push_internal {c δ cs} l :
  approx_calls c δ cs ->
  approx_calls c (tpush l δ) ((c, l) :: cs).
Proof.
  apply approx_calls_push.
  split; intros Hc; [reflexivity | exfalso; apply Hc; reflexivity].
Qed.

(* Foreign call: made at a call site of another unit. *)
Lemma approx_calls_push_external {c δ cs} c' l :
  c' <> c ->
  approx_calls c δ cs ->
  approx_calls c (tpush l_top_elim δ) ((c', l) :: cs).
Proof.
  intros Hneq.
  apply approx_calls_push.
  split; intros Hc; [contradiction | reflexivity].
Qed.

Lemma aclabel_of_approx c cl :
  approx_clabel c (aclabel_of c cl) cl.
Proof.
  destruct cl as [c' l]; unfold aclabel_of, approx_clabel; cbn.
  destruct (Nat.eq_dec c' c); split; intros; congruence.
Qed.

(* `acalls_of` computes the abstract call string that `approx_calls` relates. *)
Lemma approx_calls_acalls_of c cs :
  approx_calls c (acalls_of c cs) cs.
Proof.
  unfold approx_calls, acalls_of, truncate.
  apply Forall2_firstn.
  induction cs as [| cl cs IH]; simpl; constructor; auto.
  apply aclabel_of_approx.
Qed.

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
(* `cflows` specialised to the value set of variable `x`. *)
(* TODO: refactoring the param order *)
Definition cbinding (c : color) (A : analysis_result) (x : var) (δ : acalls) (v : clval) : Prop :=
  cflows c A (ai_env A (x, δ)) v.

Definition cbinding_env (c : color) (A : analysis_result) (Γ : vars) (β : abenv) (ρ : cenv) : Prop :=
  forall x v, (x \in Γ) -> ρ ! x = Some v -> cbinding c A x (abenv_get β x) v.

Lemma cbinding_env_subset {c A Γ Γ' β ρ} :
  cbinding_env c A Γ β ρ ->
  Γ' \subset Γ ->
  cbinding_env c A Γ' β ρ.
Proof. unfold cbinding_env; eauto. Qed.

Lemma cbinding_env_set {c A Γ β ρ} x δ v :
  cbinding_env c A Γ β ρ ->
  cbinding c A x δ v ->
  cbinding_env c A (x |: Γ) (abenv_set x δ β) (M.set x v ρ).
Proof.
  unfold cbinding_env.
  intros Hex Hv y w Hy Hget.
  destruct (M.elt_eq x y); subst.
  - rewrite M.gss in Hget; inv Hget.
    rewrite abenv_get_set_eq; auto.
  - rewrite M.gso in Hget by auto.
    inv Hy; [inv H; contradiction | eauto].
    rewrite abenv_get_set_neq; auto.
Qed.

Lemma cbinding_env_get {c A Γ β ρ} x v :
  cbinding_env c A Γ β ρ ->
  (x \in Γ) ->
  ρ ! x = Some v ->
  cbinding c A x (abenv_get β x) v.
Proof. unfold cbinding_env; eauto. Qed.

Lemma cbinding_env_get_list {c A Γ β ρ} :
  cbinding_env c A Γ β ρ ->
  forall xs vs,
    FromList xs \subset Γ ->
    get_list xs ρ = Some vs ->
    Forall2 (fun x v => cbinding c A x (abenv_get β x) v) xs vs.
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

Lemma cbinding_env_set_lists {c A Γ β ρ} :
  cbinding_env c A Γ β ρ ->
  forall xs vs δ ρ',
    Forall2 (fun x v => cbinding c A x δ v) xs vs ->
    set_lists xs vs ρ = Some ρ' ->
    cbinding_env c A (FromList xs :|: Γ) (abenv_set_list xs δ β) ρ'.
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

(* `cbinding` is preserved when the value flows into a variable whose value
   set includes that of the original one. *)
Lemma cbinding_subset {c A x δ δ' x' v} :
  cbinding c A x δ v ->
  ai_env A (x, δ) \subset ai_env A (x', δ') ->
  cbinding c A x' δ' v.
Proof. apply cflows_subset. Qed.

Lemma cbinding_subset_list {c A δ δ' xs xs' vs} :
  Forall2 (fun x v => cbinding c A x δ v) xs vs ->
  Forall2 (fun x x' => ai_env A (x, δ) \subset ai_env A (x', δ')) xs xs' ->
  Forall2 (fun x' v => cbinding c A x' δ' v) xs' vs.
Proof.
  intros Hb.
  revert xs'.
  induction Hb as [| x v xs vs Hx Hb IH]; intros xs' Hsub; inv Hsub.
  - constructor.
  - constructor; [eapply cbinding_subset; eauto | eapply IH; eauto].
Qed.

(* Need to specialise cbinding_subset_list since δ may depend on x *)
Lemma cbinding_aeval_subset_list {c A β δ xs xs' vs} :
  Forall2 (fun x v => cbinding c A x (abenv_get β x) v) xs vs ->
  Forall2 (fun x x' => aeval A β x \subset ai_env A (x', δ)) xs xs' ->
  Forall2 (fun x' v => cbinding c A x' δ v) xs' vs.
Proof.
  intros Hb.
  revert xs'.
  induction Hb as [| x v xs vs Hx Hb IH]; intros xs' Hsub; inv Hsub.
  - constructor.
  - constructor; [| eapply IH; eauto].
    eapply cflows_subset; [exact Hx | eassumption].
Qed.

Lemma cbinding_cflows {c A x δ v} :
  cbinding c A x δ v ->
  cflows c A (ai_env A (x, δ)) v.
Proof. intros H; exact H. Qed.

Lemma cflows_cbinding {c A x δ v} :
  cflows c A (ai_env A (x, δ)) v ->
  cbinding c A x δ v.
Proof. intros H; exact H. Qed.

Lemma cflows_fields {c A δ xs vs avs} :
  Forall2 (fun x v => cbinding c A x δ v) xs vs ->
  Forall (fun x => ai_env A (x, δ) \subset avs) xs ->
  Forall (cflows c A avs) vs.
Proof.
  intros H; induction H as [| x v xs vs Hv Hvs IH]; intros Hsub; constructor.
  - eapply cflows_subset; [eapply cbinding_cflows; exact Hv | exact (Forall_inv Hsub)].
  - exact (IH (Forall_inv_tail Hsub)).
Qed.

(* Fields read in scope `β`, each at the context it was bound in. *)
Lemma approx_vals_fields_aeval {A β ys vs avs} :
  Forall2 (fun y v => approx_vals (ai_env A (y, abenv_get β y)) v) ys vs ->
  Forall (fun y => aeval A β y \subset avs) ys ->
  Forall (approx_vals avs) vs.
Proof.
  intros H; induction H as [| y v ys vs Hv Hvs IH]; intros Hsub; constructor.
  - destruct Hv as [av [Hin Hav]].
    exists av; split; [exact (Forall_inv Hsub av Hin) | exact Hav].
  - exact (IH (Forall_inv_tail Hsub)).
Qed.

Lemma cflows_fields_aeval {c A β ys vs avs} :
  Forall2 (fun y v => cbinding c A y (abenv_get β y) v) ys vs ->
  Forall (fun y => aeval A β y \subset avs) ys ->
  Forall (cflows c A avs) vs.
Proof.
  intros H; induction H as [| y v ys vs Hv Hvs IH]; intros Hsub; constructor.
  - eapply cflows_subset; [eapply cbinding_cflows; exact Hv | exact (Forall_inv Hsub)].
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
Inductive cbstep (A : analysis_result) (c : color) (bdr : bool) (δ : calls) (β : abenv) (ρ : cenv)
  : exp -> fuel -> avals -> cres -> interactions -> Prop :=
| Cbstep_ret :
  forall {x v Rs},
    M.get x ρ = Some v ->
    cbstep A c bdr δ β ρ (Eret x) 0 Rs (CRes v) (Empty_set _)

(* The closure closes over `β`, and `f` is bound in the current context. *)
| Cbstep_fun :
  forall {f l xs e k i Rs r I},
    cbstep_fuel A c bdr δ (abenv_set f (acalls_of c δ) β) (M.set f (CTag A c l (CVfun f β ρ xs e)) ρ) k i Rs r I ->
    (* The abstract value is in `A` based on the current abstract call string `(acalls_of c δ)` *)
    (* Same as: (AVfun l f β xs e \in aeval A (abenv_set f (acalls_of c δ) β) f) -> *)
    (AVfun l f β xs e \in ai_env A (f, acalls_of c δ)) ->
    cbstep A c bdr δ β ρ (Efun f l xs e k) i Rs r I

(* Foreign call: dynamic counterpart of the unknown-callee branch of `Acheck_app`,
   validated from both sides.  The caller (`A`) sees an unknown value being
   eliminated and its arguments escaping; the callee (`A'`) sees one of its
   escaped closures being eliminated by the context.  The call string is
   extended with the caller's site `(c, l)`, which the callee abstracts as
   `l_top_elim`: its entry context is
   `tpush l_top_elim (acalls_of c' δ) = acalls_of c' ((c, l) :: δ)`
   (`acalls_of_external`). *)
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
    set_lists xs' vs (M.set f' (CTag A' c' l' (CVfun f' β' ρ' xs' e)) ρ') = Some ρ'' ->
    approx_env (occurs_free e) (ai_env A')
      (abenv_set_list xs' (tpush l_top_elim (acalls_of c' δ))
         (abenv_set f' (tpush l_top_elim (acalls_of c' δ)) β'))
      ρ'' ->

    (* the body is validated against the callee's own analysis result, in the
       entry context, and returns into `ai_ret A' (l', entry context)` *)
    cbstep_fuel A' c' true (push (c, l) δ)
      (abenv_set_list xs' (tpush l_top_elim (acalls_of c' δ))
         (abenv_set f' (tpush l_top_elim (acalls_of c' δ)) β'))
      ρ'' e i (ai_ret A' (l', tpush l_top_elim (acalls_of c' δ))) r I ->

    cbstep A c bdr δ β ρ (Eapp f l xs) i Rs r (((c', l'), (c, l)) |: I)

(* Internal call: dynamic counterpart of the known-callee branch of
   `Acheck_app`.  The callee wears the caller's color, so it belongs to the
   same unit and is validated against the same analysis result `A`.  The body
   is entered in the context `tpush l (acalls_of c δ) = acalls_of c ((c, l) :: δ)`
   (`acalls_of_internal`), as in `Acheck_app`. *)
| Cbstep_app_Internal :
  forall Rs { f f' l l' xs ρ' β' xs' e vs ρ'' i r I},
    M.get f ρ = Some (CTag A c l' (CVfun f' β' ρ' xs' e)) ->

    (* the callee is recorded at its entry context, and that entry context is
       recorded for its body (`Acheck_app`, known-callee branch) *)
    (AVfun l' f' β' xs' e \in ai_env A (f', tpush l (acalls_of c δ))) ->
    (tpush l (acalls_of c δ) \in ai_ctx A l') ->

    (* the arguments flow to the parameters, bound in the entry context *)
    get_list xs ρ = Some vs ->
    Forall2 (fun x' v => cbinding c A x' (tpush l (acalls_of c δ)) v) xs' vs ->
    set_lists xs' vs (M.set f' (CTag A c l' (CVfun f' β' ρ' xs' e)) ρ') = Some ρ'' ->

    (* the body returns into `ai_ret A (l', tpush l (acalls_of c δ))`, keyed by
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
    cbstep_fuel A c false (push (c, l) δ)
      (abenv_set_list xs' (tpush l (acalls_of c δ))
         (abenv_set f' (tpush l (acalls_of c δ)) β'))
      ρ'' e i (ai_ret A (l', tpush l (acalls_of c δ))) r I ->

    cbstep A c bdr δ β ρ (Eapp f l xs) i Rs r (((c, l'), (c, l)) |: I)

(* Foreign call binding its result: the call is validated as in
   `Cbstep_app_External`; its result is bound at `x`, in the caller's current
   abstract context, as `Cbstep_proj` binds a field, and the continuation runs
   under the caller's unit. *)
| Cbstep_letapp_External_Res :
  forall {A' x f f' c' l l' xs k ρ' β' xs' e vs ρ'' i i' v Rs r I1 I2},
    M.get f ρ = Some (CTag A' c' l' (CVfun f' β' ρ' xs' e)) ->
    c <> c' ->
    (AVfun l' f' β' xs' e \in ai_esc A') ->
    ((l', l_top_elim) \in ai_int A') ->
    get_list xs ρ = Some vs ->
    Forall (cescaped c') vs ->
    set_lists xs' vs (M.set f' (CTag A' c' l' (CVfun f' β' ρ' xs' e)) ρ') = Some ρ'' ->
    approx_env (occurs_free e) (ai_env A')
      (abenv_set_list xs' (tpush l_top_elim (acalls_of c' δ))
         (abenv_set f' (tpush l_top_elim (acalls_of c' δ)) β'))
      ρ'' ->
    cbstep_fuel A' c' true (push (c, l) δ)
      (abenv_set_list xs' (tpush l_top_elim (acalls_of c' δ))
         (abenv_set f' (tpush l_top_elim (acalls_of c' δ)) β'))
      ρ'' e i (ai_ret A' (l', tpush l_top_elim (acalls_of c' δ))) (CRes v) I1 ->

    (* the result is bound at `x` *)
    cescaped c v ->
    cbinding c A x (acalls_of c δ) v ->
    cbstep_fuel A c bdr δ (abenv_set x (acalls_of c δ) β) (M.set x v ρ) k i' Rs r I2 ->

    cbstep A c bdr δ β ρ (Eletapp x f l xs k) (i + i') Rs r ((((c', l'), (c, l)) |: I1) :|: I2)

| Cbstep_letapp_External_OOT :
  forall {A' x f f' c' l l' xs k ρ' β' xs' e vs ρ'' i Rs I},
    M.get f ρ = Some (CTag A' c' l' (CVfun f' β' ρ' xs' e)) ->
    c <> c' ->
    (AVfun l' f' β' xs' e \in ai_esc A') ->
    ((l', l_top_elim) \in ai_int A') ->
    get_list xs ρ = Some vs ->
    Forall (cescaped c') vs ->
    set_lists xs' vs (M.set f' (CTag A' c' l' (CVfun f' β' ρ' xs' e)) ρ') = Some ρ'' ->
    approx_env (occurs_free e) (ai_env A')
      (abenv_set_list xs' (tpush l_top_elim (acalls_of c' δ))
         (abenv_set f' (tpush l_top_elim (acalls_of c' δ)) β'))
      ρ'' ->
    cbstep_fuel A' c' true (push (c, l) δ)
      (abenv_set_list xs' (tpush l_top_elim (acalls_of c' δ))
         (abenv_set f' (tpush l_top_elim (acalls_of c' δ)) β'))
      ρ'' e i (ai_ret A' (l', tpush l_top_elim (acalls_of c' δ))) COOT I ->
    cbstep A c bdr δ β ρ (Eletapp x f l xs k) i Rs COOT (((c', l'), (c, l)) |: I)

(* Internal call binding its result: as `Cbstep_app_Internal`, followed by
   the continuation. *)
| Cbstep_letapp_Internal_Res :
  forall {x f f' l l' xs k ρ' β' xs' e vs ρ'' i i' v Rs r I1 I2},
    M.get f ρ = Some (CTag A c l' (CVfun f' β' ρ' xs' e)) ->

    (* the callee is recorded at its entry context, and that entry context is
       recorded for its body (`Acheck_app`, known-callee branch) *)
    (AVfun l' f' β' xs' e \in ai_env A (f', tpush l (acalls_of c δ))) ->
    (tpush l (acalls_of c δ) \in ai_ctx A l') ->

    get_list xs ρ = Some vs ->
    Forall2 (fun x' v => cbinding c A x' (tpush l (acalls_of c δ)) v) xs' vs ->
    set_lists xs' vs (M.set f' (CTag A c l' (CVfun f' β' ρ' xs' e)) ρ') = Some ρ'' ->
    cbstep_fuel A c false (push (c, l) δ)
      (abenv_set_list xs' (tpush l (acalls_of c δ))
         (abenv_set f' (tpush l (acalls_of c δ)) β'))
      ρ'' e i (ai_ret A (l', tpush l (acalls_of c δ))) (CRes v) I1 ->

    (* the result is bound at `x` *)
    cescaped c v ->
    cbinding c A x (acalls_of c δ) v ->
    cbstep_fuel A c bdr δ (abenv_set x (acalls_of c δ) β) (M.set x v ρ) k i' Rs r I2 ->

    cbstep A c bdr δ β ρ (Eletapp x f l xs k) (i + i') Rs r ((((c, l'), (c, l)) |: I1) :|: I2)

| Cbstep_letapp_Internal_OOT :
  forall {x f f' l l' xs k ρ' β' xs' e vs ρ'' i Rs I},
    M.get f ρ = Some (CTag A c l' (CVfun f' β' ρ' xs' e)) ->

    (* the callee is recorded at its entry context, and that entry context is
       recorded for its body (`Acheck_app`, known-callee branch) *)
    (AVfun l' f' β' xs' e \in ai_env A (f', tpush l (acalls_of c δ))) ->
    (tpush l (acalls_of c δ) \in ai_ctx A l') ->
    get_list xs ρ = Some vs ->
    Forall2 (fun x' v => cbinding c A x' (tpush l (acalls_of c δ)) v) xs' vs ->
    set_lists xs' vs (M.set f' (CTag A c l' (CVfun f' β' ρ' xs' e)) ρ') = Some ρ'' ->
    cbstep_fuel A c false (push (c, l) δ)
      (abenv_set_list xs' (tpush l (acalls_of c δ))
         (abenv_set f' (tpush l (acalls_of c δ)) β'))
      ρ'' e i (ai_ret A (l', tpush l (acalls_of c δ))) COOT I ->
    cbstep A c bdr δ β ρ (Eletapp x f l xs k) i Rs COOT (((c, l'), (c, l)) |: I)

(* Constructor: dynamic counterpart of `Acheck_constr`.  As for `Cbstep_fun`,
   `x` is bound in the current abstract context `acalls_of c δ`. *)
| Cbstep_constr :
  forall {x l t ys k vs i Rs r I},
    get_list ys ρ = Some vs ->
    (* the fields flow into the field set of the site *)
    Forall (cflows c A (ai_fld A l)) vs ->
    cbstep_fuel A c bdr δ (abenv_set x (acalls_of c δ) β) (M.set x (CTag A c l (CVconstr t vs)) ρ) k i Rs r I ->
    (AVconstr l t \in ai_env A (x, acalls_of c δ)) ->
    cbstep A c bdr δ β ρ (Econstr x l t ys k) i Rs r I

(* Projection: eliminates the constructor held in `y`.  If the constructor is
   foreign, it is validated from the side of its own unit (`A'`) as well: it
   has escaped and is eliminated by the context.  The projected field is bound
   at `x` in the current abstract context. *)
| Cbstep_proj :
  forall {A' c' x l l' n y t vs v k i Rs r I},
    M.get y ρ = Some (CTag A' c' l' (CVconstr t vs)) ->
    nth_error vs n = Some v ->
    (c' <> c -> (AVconstr l' t \in ai_esc A') /\ ((l', l_top_elim) \in ai_int A')) ->
    cescaped c v ->
    cbinding c A x (acalls_of c δ) v ->
    cbstep_fuel A c bdr δ (abenv_set x (acalls_of c δ) β) (M.set x v ρ) k i Rs r I ->
    cbstep A c bdr δ β ρ (Eproj x l n y k) i Rs r (((c', l'), (c, l)) |: I)

(* Case analysis: eliminates the constructor held in `x`, validated as for
   `Cbstep_proj`. *)
| Cbstep_case :
  forall {A' c' x l l' cl t vs e i Rs r I},
    M.get x ρ = Some (CTag A' c' l' (CVconstr t vs)) ->
    find_tag cl t e ->
    (c' <> c -> (AVconstr l' t \in ai_esc A') /\ ((l', l_top_elim) \in ai_int A')) ->
    cbstep_fuel A c bdr δ β ρ e i Rs r I ->
    cbstep A c bdr δ β ρ (Ecase x l cl) i Rs r (((c', l'), (c, l)) |: I)

with cbstep_fuel (A : analysis_result) (c : color) (bdr : bool) (δ : calls) (β : abenv) (ρ : cenv)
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
    intros; subst.
  - inv H0; inv H1; invc; fcrush.
  - inv H1.
    edestruct IHcbstep; eauto; subst.
  - inv H8; invc.
    edestruct IHcbstep as [Heqv [Heqi HeqI]]; eauto; subst;
      hauto lq: on use: Extensionality_Ensembles unfold: Same_set, Included, interactions.
    fcrush.
  - match goal with [Hc : cbstep _ _ _ _ _ _ (Eapp _ _ _) _ _ _ _ |- _] => inv Hc end; invc.
    fcrush.
    edestruct IHcbstep as [Heqv [Heqi HeqI]]; eauto; subst;
      hauto lq: on use: Extensionality_Ensembles unfold: Same_set, Included, interactions.
  - inv H11; invc.
    + edestruct (IHcbstep I0 v i0 (CRes v1)) as [Heqv [Heqi HeqI]]; eauto; subst.
      edestruct (IHcbstep0 I3 v0 i'1 (CRes v') v') as [Heqv0 [Heqi0 HeqI0]]; eauto; subst.
      (repeat (split; eauto; try lia));
      hauto use: Extensionality_Ensembles unfold: Same_set, Included, interactions.
    + fcrush.
  - (* Cbstep_letapp_External_OOT *)
    congruence.
  - (* Cbstep_letapp_Internal_Res *)
    match goal with [Hc : cbstep _ _ _ _ _ _ (Eletapp _ _ _ _ _) _ _ _ _ |- _] => inv Hc end; invc.
    + fcrush.
    + edestruct (IHcbstep I0 v i0 (CRes v1)) as [Heqv [Heqi HeqI]]; eauto; subst.
      edestruct (IHcbstep0 I3 v0 i'1 (CRes v') v') as [Heqv0 [Heqi0 HeqI0]]; eauto; subst.
      (repeat (split; eauto; try lia));
      hauto use: Extensionality_Ensembles unfold: Same_set, Included, interactions.
  - (* Cbstep_letapp_Internal_OOT *)
    congruence.
  - (* Cbstep_constr *)
    match goal with [Hc : cbstep _ _ _ _ _ _ (Econstr _ _ _ _ _) _ _ _ _ |- _] => inv Hc end.
    match goal with
    | [H1 : get_list ?ys ?ρ = Some _, H2 : get_list ?ys ?ρ = Some _ |- _] =>
        rewrite H1 in H2; inv H2
    end.
    edestruct IHcbstep as [Heqv [Heqi HeqI]]; eauto.
  - (* Cbstep_proj *)
    match goal with [Hc : cbstep _ _ _ _ _ _ (Eproj _ _ _ _ _) _ _ _ _ |- _] => inv Hc end.
    match goal with
    | [H1 : M.get ?y ?ρ = Some _, H2 : M.get ?y ?ρ = Some _ |- _] =>
        rewrite H1 in H2; unfold CTag in H2; inv H2
    end.
    match goal with
    | [H1 : nth_error ?vs ?n = Some _, H2 : nth_error ?vs ?n = Some _ |- _] =>
        rewrite H1 in H2; inv H2
    end.
    edestruct IHcbstep as [Heqv [Heqi HeqI]]; eauto; subst.
    split; [reflexivity | split; [reflexivity |]].
    apply Same_set_Union_compat; [split; intros z Hz; exact Hz | exact HeqI].
  - (* Cbstep_case *)
    match goal with [Hc : cbstep _ _ _ _ _ _ (Ecase _ _ _) _ _ _ _ |- _] => inv Hc end.
    match goal with
    | [H1 : M.get ?x ?ρ = Some _, H2 : M.get ?x ?ρ = Some _ |- _] =>
        rewrite H1 in H2; unfold CTag in H2; inv H2
    end.
    match goal with
    | [H1 : find_tag ?cl ?t _, H2 : find_tag ?cl ?t _ |- _] =>
        pose proof (find_tag_deterministic H1 H2) as Heqe; subst
    end.
    edestruct IHcbstep as [Heqv [Heqi HeqI]]; eauto; subst.
    split; [reflexivity | split; [reflexivity |]].
    apply Same_set_Union_compat; [split; intros z Hz; exact Hz | exact HeqI].
  - fcrush.
  - match goal with [Hf : cbstep_fuel _ _ _ _ _ _ _ _ _ _ _ |- _] => inv Hf end;
      edestruct IHcbstep as [Heqv [Heqi HeqI]]; eauto.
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
  (forall A' c' l' t' vs, M.get x ρ = Some (CTag A' c' l' (CVconstr t' vs)) -> t <> t') ->
  cbstep_fuel A c bdr δ β ρ (Ecase x l cl) i Rs r I ->
  cbstep_fuel A c bdr δ β ρ (Ecase x l ((t, e) :: cl)) i Rs r I.
Proof.
  intros Hneq Hstep.
  inv Hstep.
  - apply CbstepF_OOT.
  - apply CbstepF_Step; try assumption.
    match goal with [Hc : cbstep _ _ _ _ _ _ (Ecase _ _ _) _ _ _ _ |- _] => inv Hc end.
    match goal with
    | [Hget : M.get x ρ = Some (CTag _ _ _ (CVconstr ?t' _)),
       Hft : find_tag cl ?t' _ |- _] =>
        eapply Cbstep_case;
        [ exact Hget
        | apply find_tag_tl; [exact Hft | exact (Hneq _ _ _ _ _ Hget)]
        | assumption
        | assumption ]
    end.
Qed.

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
     `acalls_of c' (push (c, l) δ)`, the callee's abstraction of the extended
     call string (`acalls_of_internal`, `acalls_of_external`):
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
        cbstep_fuel A' c' bdr' (push (c, l) δ)
          (abenv_set_list xs' (acalls_of c' (push (c, l) δ))
             (abenv_set f' (acalls_of c' (push (c, l) δ)) β'))
          ρ'' e j1 (ai_ret A' (l', acalls_of c' (push (c, l) δ))) (CRes v') I1 /\
        ((c' = c /\
            (AVfun l' f' β' xs' e \in ai_env A' (f', acalls_of c' (push (c, l) δ))) /\
            (acalls_of c' (push (c, l) δ) \in ai_ctx A' l') /\
            Forall2 (fun x' v => cbinding c A x' (acalls_of c' (push (c, l) δ)) v) xs' vs /\
            bdr' = false) \/
           (c <> c' /\
              (AVfun l' f' β' xs' e \in ai_esc A') /\
              ((l', l_top_elim) \in ai_int A') /\
              Forall (cescaped c') vs /\
              approx_env (occurs_free e) (ai_env A')
                (abenv_set_list xs' (acalls_of c' (push (c, l) δ))
                   (abenv_set f' (acalls_of c' (push (c, l) δ)) β'))
                ρ'' /\
              bdr' = true)) /\
        cescaped c v' /\
        cbinding c A x (acalls_of c δ) v' /\
        cbstep_fuel A c bdr δ (abenv_set x (acalls_of c δ) β) (M.set x v' ρ) k j2 Rs (CRes v) I2.
  Proof.
    intros H; inv H.
    - (* Cbstep_letapp_External_Res *)
      match goal with
      | [Hn : c <> ?c1 |- _] => rewrite <- (acalls_of_external c1 c l δ Hn) in *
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
      rewrite <- (acalls_of_internal c l δ) in *.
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
        cbstep_fuel A' c' bdr' (push (c, l) δ)
          (abenv_set_list xs' (acalls_of c' (push (c, l) δ))
             (abenv_set f' (acalls_of c' (push (c, l) δ)) β'))
          ρ'' e j (ai_ret A' (l', acalls_of c' (push (c, l) δ))) (CRes v) I1 /\
        ((c' = c /\
            (AVfun l' f' β' xs' e \in ai_env A' (f', acalls_of c' (push (c, l) δ))) /\
            (acalls_of c' (push (c, l) δ) \in ai_ctx A' l') /\
            Forall2 (fun x' v => cbinding c A x' (acalls_of c' (push (c, l) δ)) v) xs' vs /\
            bdr' = false) \/
           (c <> c' /\
              (AVfun l' f' β' xs' e \in ai_esc A') /\
              ((l', l_top_elim) \in ai_int A') /\
              Forall (cescaped c') vs /\
              approx_env (occurs_free e) (ai_env A')
                (abenv_set_list xs' (acalls_of c' (push (c, l) δ))
                   (abenv_set f' (acalls_of c' (push (c, l) δ)) β'))
                ρ'' /\
              bdr' = true)).
  Proof.
    intros H; inv H.
    - (* Cbstep_app_External *)
      match goal with
      | [Hn : c <> ?c1 |- _] => rewrite <- (acalls_of_external c1 c l δ Hn) in *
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
      rewrite <- (acalls_of_internal c l δ) in *.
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
    exists vs,
      get_list ys ρ = Some vs /\
        Forall (cflows c A (ai_fld A l)) vs /\
        cbstep_fuel A c bdr δ (abenv_set x (acalls_of c δ) β)
          (M.set x (CTag A c l (CVconstr t vs)) ρ) k j Rs r I /\
        (AVconstr l t \in ai_env A (x, acalls_of c δ)).
  Proof.
    intros H; inv H.
    eexists; split; [eassumption | split; [eassumption | split; eassumption]].
  Qed.

  Lemma cbstep_proj_inv {A c bdr δ β ρ x l n y k j Rs r I} :
    cbstep A c bdr δ β ρ (Eproj x l n y k) j Rs r I ->
    exists A' c' l' t vs v I',
      M.get y ρ = Some (CTag A' c' l' (CVconstr t vs)) /\
        nth_error vs n = Some v /\
        (c' <> c -> (AVconstr l' t \in ai_esc A') /\ ((l', l_top_elim) \in ai_int A')) /\
        cescaped c v /\
        cbinding c A x (acalls_of c δ) v /\
        cbstep_fuel A c bdr δ (abenv_set x (acalls_of c δ) β) (M.set x v ρ) k j Rs r I' /\
        I = (((c', l'), (c, l)) |: I').
  Proof.
    intros H; inv H.
    do 7 eexists.
    split; [eassumption |].
    split; [eassumption |].
    split; [eassumption |].
    split; [eassumption |].
    split; [eassumption |].
    split; [eassumption | reflexivity].
  Qed.

  Lemma cbstep_case_inv {A c bdr δ β ρ x l cl j Rs r I} :
    cbstep A c bdr δ β ρ (Ecase x l cl) j Rs r I ->
    exists A' c' l' t vs e I',
      M.get x ρ = Some (CTag A' c' l' (CVconstr t vs)) /\
        find_tag cl t e /\
        (c' <> c -> (AVconstr l' t \in ai_esc A') /\ ((l', l_top_elim) \in ai_int A')) /\
        cbstep_fuel A c bdr δ β ρ e j Rs r I' /\
        I = (((c', l'), (c, l)) |: I').
  Proof.
    intros H; inv H.
    do 7 eexists.
    split; [eassumption |].
    split; [eassumption |].
    split; [eassumption |].
    split; [eassumption | reflexivity].
  Qed.

End CbstepInversion.

Lemma cbstep_fuel_cboundary_res A c δ β ρ e i Rs r I :
  cbstep_fuel A c true δ β ρ e i Rs r I ->
  cboundary_res r.
Proof. intros. inv H; fcrush. Qed.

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
    wf_cval' Θ (CVconstr t [])

| WF_CVconstr :
  forall t v vs,
    wf_cval Θ v ->
    wf_cval' Θ (CVconstr t vs) ->
    wf_cval' Θ (CVconstr t (v :: vs))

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

Lemma wf_cval'_CVconstr {Θ t vs} :
  Forall (wf_cval Θ) vs ->
  wf_cval' Θ (CVconstr t vs).
Proof.
  intros H; induction H.
  - apply WF_CVconstr_nil.
  - apply WF_CVconstr; assumption.
Qed.

Lemma wf_cval'_CVconstr_inv {Θ t vs} :
  wf_cval' Θ (CVconstr t vs) ->
  Forall (wf_cval Θ) vs.
Proof.
  induction vs as [| v vs IH]; intros Hwf; [constructor |].
  inv Hwf.
  constructor; [assumption | apply IH; assumption].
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

Lemma cbstep_fuel_approx_res A c bdr δ β ρ e i Rs r I :
  cbstep_fuel A c bdr δ β ρ e i Rs r I ->
  approx_res Rs r.
Proof. intros H. inv H; eauto. Qed.

Lemma cbstep_fuel_cresult A c bdr δ β ρ e i Rs r I :
  cbstep_fuel A c bdr δ β ρ e i Rs r I ->
  cresult c A Rs r.
Proof. intros Hstep. inv Hstep; [exact I | assumption]. Qed.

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
    match goal with
    | [Hgl : get_list _ ρ = Some _ |- _] => exact (wf_cenv_get_list Henv _ _ Hgl)
    end.
  - (* Cbstep_proj: the projected field agrees with Θ *)
    apply IHHstep; [exact HΘ |].
    apply wf_cenv_set; [exact Henv |].
    match goal with
    | [Hget : M.get _ ρ = Some (CTag _ _ _ (CVconstr _ _)),
       Hnth : nth_error _ _ = Some _ |- _] =>
        pose proof (wf_cenv_get Henv _ _ Hget) as Hwf;
        destruct (wf_cval_CTag_inv Hwf) as [_ Hwf'];
        exact (Forall_nth_error Hnth (wf_cval'_CVconstr_inv Hwf'))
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
    match goal with
    | [Hgl : get_list _ ρ = Some _ |- _] => exact (wf_cenv_get_list Henv _ _ Hgl)
    end.
  - (* Cbstep_proj: the edge is checked on the side of the constructor's unit *)
    match goal with
    | [Hget : M.get _ ρ = Some (CTag ?A' ?c' ?l' (CVconstr _ _)),
       Hnth : nth_error _ _ = Some _,
       Hext : ?c' <> _ -> _ |- _] =>
        pose proof (wf_cenv_get Henv _ _ Hget) as Hwf;
        destruct (wf_cval_CTag_inv Hwf) as [HΘ' Hwf'];
        pose proof (Forall_nth_error Hnth (wf_cval'_CVconstr_inv Hwf')) as Hwfv;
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
    | [Hget : M.get _ ρ = Some (CTag ?A' ?c' ?l' (CVconstr _ _)),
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

(* Cross-semantics Logical Relations *)
Section LRBase.

  Variable θ : analysis_context.
  Hypothesis θ_escape_ok : analysis_context_escape_ok θ.

  Definition R' (P : nat -> wval -> clval -> Prop) (i : nat) (r1 : res) (r2 : cres) :=
    match r1, r2 with
    | OOT, COOT => True
    | Res v1, CRes v2 => P i v1 v2
    | _, _ => False
    end.

  Definition E' (P : nat -> wval -> clval -> Prop) (A : analysis_result) (c : color) (bdr : bool) (i : nat) (ρ1 : env) (δ : calls) (β2 : abenv) (ρ2 : cenv) (e : exp) (Rs : avals) : Prop :=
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
            | Vconstr t1 vs1, CVconstr t2 vs2 =>
                t1 = t2 /\
                  length vs1 = length vs2 /\

                  (* the fields invariants, w.r.t. the defining unit *)
                  Forall (approx_vals (ai_fld A2 l2)) vs2 /\
                  Forall (cescaped c2) vs2 /\
                  Forall (cflows c2 A2 (ai_fld A2 l2)) vs2 /\

                  match i with
                  | 0 => True
                  | S i0 => Forall2 (V i0) vs1 vs2
                  end

            | Vfun f1 ρ1 xs1 e1, CVfun f2 β2 ρ2 xs2 e2 =>
                f1 = f2 /\ xs1 = xs2 /\ e1 = e2 /\

                  (* the closure environment invariants, at its free variables *)
                  approx_env (fun_fv f2 xs2 e2) (ai_env A2) β2 ρ2 /\
                  cescaped_env c2 (fun_fv f2 xs2 e2) ρ2 /\
                  cbinding_env c2 A2 (fun_fv f2 xs2 e2) β2 ρ2 /\

                  match i with
                  | 0 => True
                  | S i0 =>
                      forall (δ : calls) j c l vs1 vs2 ρ3 ρ4,
                        j <= i0 ->
                        Forall2 (V (i0 - (i0 - j))) vs1 vs2 ->
                        set_lists xs1 vs1 (M.set f1 (Tag l1 (Vfun f1 ρ1 xs1 e1)) ρ1) = Some ρ3 ->
                        set_lists xs2 vs2 (M.set f2 (CTag A2 c2 l2 (CVfun f2 β2 ρ2 xs2 e2)) ρ2) = Some ρ4 ->

                        (* construct new concrete and abstract callee context with respect to [c2] *)
                        let δ' := push (c, l) δ in
                        let δ_hat := acalls_of c2 δ' in

                        (* Invariants for the closure itself (depending on the callee context) *)
                        (* 1. abstract closure is recorded at the *callee* context in the *defining unit* instead of the *defining context*

                              note when the body runs, f2 is bound in abenv_set_list xs2 δ_hat (M.set f2 δ_hat β2),
                              so every lookup of f2 inside the body should use the key (f2, δ_hat) *)
                        (AVfun l2 f2 β2 xs2 e2 \in ai_env A2 (f2, δ_hat)) ->

                        (* 2. the abstract callee context is recorded *)
                        (δ_hat \in ai_ctx A2 l2) ->

                        (* 3. foreign call: the closure has escaped its unit, so the call
                              crosses the program boundary (`bdr = negb (c2 =? c)` below) *)
                        (c2 <> c -> AVfun l2 f2 β2 xs2 e2 \in ai_esc A2) ->

                        (* Invariants for the arguments: escaped values and variable bindings *)
                        Forall (cescaped c2) vs2 ->
                        Forall2 (fun x v => cbinding c2 A2 x δ_hat v) xs2 vs2 ->

                        E' V A2 c2 (negb (c2 =? c)) (i0 - (i0 - j)) ρ3
                          δ' (abenv_set_list xs2 δ_hat (M.set f2 δ_hat β2))
                          ρ4 e1 (ai_ret A2 (l2, δ_hat))
                  end

            | _, _ => False
            end
      end.

  Definition R := (R' V).

  Definition E := (E' V).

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
  Proof. intros; eauto using V_wf_val_l; eauto. Qed.

  Lemma R_wf_res_l {i r1 r2} :
    R i r1 r2 ->
    wf_res r1.
  Proof.
    unfold R.
    intros.
    destruct r1; destruct r2; try contradiction;
      eauto using V_wf_val_l.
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
    R i r1 r2 ->
    wf_cres θ r2.
  Proof.
    unfold R.
    intros.
    destruct r1; destruct r2; try contradiction;
      eauto using V_wf_cval_r.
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
     environment of `θ c` under `β2`, every foreign value in it has escaped,
     and every closure of the unit itself is approximated by its own
     allocation site. *)
  Definition G c i Γ1 ρ1 β2 ρ2 :=
    wf_env Γ1 ρ1 /\
      wf_cenv θ ρ2 /\
      approx_env Γ1 (ai_env (θ c)) β2 ρ2 /\
      cescaped_env c Γ1 ρ2 /\
      cbinding_env c (θ c) Γ1 β2 ρ2 /\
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
    approx_env Γ1 (ai_env (θ c)) β2 ρ2.
  Proof. unfold G. intros [_ [_ [Haenv _]]]. exact Haenv. Qed.

  Lemma G_cescaped_env {c i Γ1 ρ1 β2 ρ2}:
    G c i Γ1 ρ1 β2 ρ2 ->
    cescaped_env c Γ1 ρ2.
  Proof. unfold G. intros [_ [_ [_ [Hesc _]]]]. exact Hesc. Qed.

  Lemma G_cbinding_env {c i Γ1 ρ1 β2 ρ2}:
    G c i Γ1 ρ1 β2 ρ2 ->
    cbinding_env c (θ c) Γ1 β2 ρ2.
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

  (* Binding `x` in context `δ` on both sides. *)
  Lemma G_set {c i Γ1 ρ1 β2 ρ2}:
    G c i Γ1 ρ1 β2 ρ2 ->
    forall {x δ v1 v2},
      V i v1 v2 ->
      approx_vals (ai_env (θ c) (x, δ)) v2 ->
      cescaped c v2 ->
      cbinding c (θ c) x δ v2 ->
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
      Forall2 (fun x v => approx_vals (ai_env (θ c) (x, δ)) v) xs vs2 ->
      Forall (cescaped c) vs2 ->
      Forall2 (fun x v => cbinding c (θ c) x δ v) xs vs2 ->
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
    destruct w1 as [f1 ρ1 xs1 e1 | t1 vs1];
      destruct w2 as [f2 β2 ρ2 xs2 e2 | t2 vs2];
      simpl in HV; try contradiction;
      destruct j as [| j]; simpl;
      refine (conj Hwf1 (conj Hwf2 (conj Hl _))).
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
  Lemma V_approx_val_self {i v1 A2 c2 l2 w2} :
    V i v1 (CTag A2 c2 l2 w2) ->
    approx_val (aval_of l2 w2) (CTag A2 c2 l2 w2).
  Proof.
    intros HV.
    apply Approx_TAG; [destruct w2; reflexivity |].
    destruct v1 as [l1 w1].
    unfold CTag in HV.
    destruct i as [| i]; simpl in HV; destruct HV as [_ [_ [_ HV]]];
      destruct w1 as [f1 ρ1 xs1 e1 | t1 vs1];
      destruct w2 as [f2 β2 ρ2 xs2 e2 | t2 vs2];
      simpl in HV; try contradiction; simpl; constructor;
      destruct HV as [_ [_ [_ [Haenv _]]]]; exact Haenv.
  Qed.

  (* A related value that flows into `avs` is approximated in `avs`: either by
     its own allocation site, or by `AVtop`. *)
  Lemma V_cflows_approx_vals {i v1 v2 c A avs} :
    V i v1 v2 ->
    cflows c A avs v2 ->
    approx_vals avs v2.
  Proof.
    intros HV Hfl.
    destruct v2 as [A2 [c2 l2] w2].
    unfold cflows in Hfl; destruct Hfl as [Hown Hforeign].
    destruct (Nat.eq_dec c2 c) as [Heq | Hneq].
    - destruct (Hown Heq) as [Hin | [_ Htop]].
      + exists (aval_of l2 w2); split; [exact Hin | exact (V_approx_val_self HV)].
      + exists AVtop; split; [exact Htop | constructor].
    - exists AVtop; split; [exact (Hforeign Hneq) | constructor].
  Qed.

  Lemma V_cbinding_approx_vals_list {i c A δ xs vs1 vs2} :
    Forall2 (V i) vs1 vs2 ->
    Forall2 (fun x v => cbinding c A x δ v) xs vs2 ->
    Forall2 (fun x v => approx_vals (ai_env A (x, δ)) v) xs vs2.
  Proof.
    intros HVs Hb.
    revert vs1 HVs.
    induction Hb as [| x v xs vs Hx Hb IH]; intros vs1 HVs; [constructor |].
    inv HVs.
    constructor; [eapply V_cflows_approx_vals; [eassumption | exact Hx] | eapply IH; eauto].
  Qed.

  (* Constructor Lemmas *)
  Lemma Vconstr_V {i c l t vs1 vs2} :
    Forall2 (V i) vs1 vs2 ->
    Forall (approx_vals (ai_fld (θ c) l)) vs2 ->
    Forall (cescaped c) vs2 ->
    Forall (cflows c (θ c) (ai_fld (θ c) l)) vs2 ->
    V i (Tag l (Vconstr t vs1)) (CTag (θ c) c l (CVconstr t vs2)).
  Proof.
    intros HVs Happ Hesc Hfl.
    assert (Hwf1 : wf_val (Tag l (Vconstr t vs1)))
      by (apply wf_val_Vconstr; eapply V_wf_val_Forall_l; eauto).
    assert (Hwf2 : wf_cval θ (CTag (θ c) c l (CVconstr t vs2)))
      by (apply WF_TAG; [reflexivity | apply wf_cval'_CVconstr; eapply V_wf_cval_Forall_r; eauto]).
    assert (Hlen : length vs1 = length vs2) by (eapply Forall2_length; eauto).
    destruct i as [| i]; simpl.
    - exact (conj Hwf1 (conj Hwf2 (conj eq_refl (conj eq_refl (conj Hlen (conj Happ (conj Hesc (conj Hfl I)))))))).
    - refine (conj Hwf1 (conj Hwf2 (conj eq_refl (conj eq_refl (conj Hlen (conj Happ (conj Hesc (conj Hfl _)))))))).
      eapply V_mono_Forall; [exact HVs | lia].
  Qed.

  Lemma V_Vconstr_inv {i l t vs1 v2} :
    V i (Tag l (Vconstr t vs1)) v2 ->
    exists c2 vs2,
      v2 = CTag (θ c2) c2 l (CVconstr t vs2) /\
        Forall (approx_vals (ai_fld (θ c2) l)) vs2 /\
        Forall (cescaped c2) vs2 /\
        Forall (cflows c2 (θ c2) (ai_fld (θ c2) l)) vs2 /\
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
      destruct w2 as [f2 β2 ρ2 xs2 e2 | t2 vs2]; simpl in HV; try contradiction;
      destruct HV as [Ht [_ [Happ [Hesc [Hfl HVs]]]]]; subst t2;
      exact (ex_intro _ c2 (ex_intro _ vs2 (conj eq_refl (conj Happ (conj Hesc (conj Hfl HVs)))))).
  Qed.

  Lemma R_mono {r1 r2} i j :
    R i r1 r2 ->
    j <= i ->
    R j r1 r2.
  Proof.
    unfold R.
    intros.
    destruct r1; auto.
    destruct r2; auto.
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
    forall θ (bdr : bool) (δ : calls) (β : abenv) Rs,
      θ c = A ->
      analysis_context_escape_ok θ ->
      acheck A (acalls_of c δ) β e Rs ->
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
        acheck A δ' (abenv_set_list xs δ' (M.set f δ' β)) e (ai_ret A (l, δ'))) ->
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
      assert (Haenv : approx_env (fun_fv f xs e) (ai_env (θ c)) β ρ2)
        by (eapply approx_env_subset; [eapply G_approx_env; eauto | eapply fun_fv_subset; eauto]);
      assert (Hesc_env : cescaped_env c (fun_fv f xs e) ρ2)
        by (eapply cescaped_env_subset; [eapply G_cescaped_env; eauto | eapply fun_fv_subset; eauto]);
      assert (Hloc_env : cbinding_env c (θ c) (fun_fv f xs e) β ρ2)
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
      + unfold cbinding, cflows, aval_of; simpl.
        split; intros; fcrush.
      + eapply V_cbinding_approx_vals_list; eauto.
      + eapply Included_refl; eauto.
  Qed.

  Lemma fun_compat A c Γ e k f l xs :
    occurs_free e \subset FromList xs :|: (f |: Γ) ->
    well_annotated A c (FromList xs :|: (f |: Γ)) e ->
    well_annotated A c (f |: Γ) k ->
    well_annotated A c Γ (Efun f l xs e k).
  Proof.
    unfold well_annotated.
    intros HS He Hk.
    pose proof (proj1 He) as HescA.
    destruct Hk as [_ Hk].
    split; [exact HescA |].
    unfold E, E' in *.
    intros θ bdr δ β Rs Heqθ Hescθ Hack Hbdr; intros.

    inv H1.
    - fcrush.
    - destruct r1.
      fcrush.
      assert (Hwfρ1 : wf_env Γ ρ1) by eauto using G_wf_env_l.
      assert (Hwfρ2 : wf_cenv θ ρ2) by eauto using G_wf_cenv_r.
      inv Hack; inv H2.
      assert (Happrox : approx_vals (ai_env (θ c) (f, acalls_of c δ)) (CTag (θ c) c l (CVfun f β ρ2 xs e))).
      {
        unfold approx_vals.
        exists (AVfun l f β xs e); split; [sfirstorder |].
        constructor; [reflexivity |].
        constructor.
        (* the captured environment, at the free variables of the closure *)
        eapply approx_env_subset; [eapply G_approx_env; eauto | eapply fun_fv_subset; eauto].
      }

      edestruct (Hk _ bdr _ _ Rs eq_refl Hescθ H12 Hbdr (i - 1) (M.set f (Tag l (Vfun f ρ1 xs e)) ρ1) (M.set f (CTag (θ c) c l (CVfun f β ρ2 xs e)) ρ2)) with (j1 := c0) (r1 := (Res w)) as [j2 [r2 [I2 [Hk2 Rr]]]]; eauto; try lia.
      + eapply G_subset.
        eapply G_set; eauto.
        eapply G_mono with i; eauto; lia.
        * eapply Vfun_V; eauto.
          apply G_mono with i; eauto; lia.
        * eauto using cescaped_defining.
        * unfold cbinding, cflows, aval_of; simpl.
          split; intros; fcrush.
        * apply Included_refl.
      + edestruct R_res_inv_l as [w2 [Heqw2 HV]]; eauto; subst.
        exists (S j2), (CRes w2), I2; split; eauto.
        econstructor; eauto.
        eapply cbstep_fuel_approx_res; eauto.
        eapply cbstep_fuel_approx_int; eauto.
        eapply cbstep_fuel_cresult; eauto.
        destruct bdr; [eapply cbstep_fuel_cboundary_res; eauto | exact I].
        eapply R_mono; eauto; lia.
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
    cflows c (θ c) avs v ->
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
        * exact (Hsub _ Hin).
        * exact Hin.
      + (* the value belongs to a third unit: it had escaped already *)
        unfold cescaped in *; intros _.
        exact (Hesc Hneqc).
  Qed.

  Lemma cescaped_handover_list {θ c c1 Γ β ρ xs vs} :
    wf_cenv θ ρ ->
    cescaped_env c Γ ρ ->
    cbinding_env c (θ c) Γ β ρ ->
    approx_env Γ (ai_env (θ c)) β ρ ->
    FromList xs \subset Γ ->
    Forall (fun x => ai_env (θ c) (x, (abenv_get β x)) \subset ai_esc (θ c)) xs ->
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
        * eapply cbinding_env_get; [exact Hbind | exact HxΓ | exact Hx].
        * eapply approx_env_get; [exact Happrox | exact HxΓ | exact Hx].
        * exact Hxsub.
      + eapply IH; eauto.
        intros y Hy; apply HΓ; right; exact Hy.
  Qed.

  Lemma G_cescaped_handover_list {θ c c1 i Γ ρ1 β2 ρ2 xs vs} :
    G θ c i Γ ρ1 β2 ρ2 ->
    FromList xs \subset Γ ->
    Forall (fun x => ai_env (θ c) (x, abenv_get β2 x) \subset ai_esc (θ c)) xs ->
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
    cflows c1 (θ c1) avs v.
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

  (* A value handed over by the unit `c` to another unit `c1`, at a parameter
     whose value set contains `AVtop`, is bound as `cbinding` requires:
     - a closure of `c1` itself comes back from the context, so it has escaped
       from `c1` and `AVtop` stands for it at the parameter;
     - any other value is foreign to `c1`, hence approximated by `AVtop`. *)
  Lemma cbinding_handover {θ c c1 x δ v} :
    c1 <> c ->
    wf_cval θ v ->
    cescaped c v ->
    AVtop \in ai_env (θ c1) (x, δ) ->
    cbinding c1 (θ c1) x δ v.
  Proof.
    intros Hneq Hwf Hesc Htop.
    eapply cflows_cbinding; eauto.
    eapply cflows_handover; eauto.
  Qed.

  (* The parameters [xs] are read in the callee's scope
     [abenv_set_list xs δ β], where each of them is bound in the entry
     context [δ]; this is the form `escapes_ok` provides. *)
  Lemma cbinding_handover_list {θ c c1 xs vs δ β ρ ρ'} :
    c1 <> c ->
    Forall (wf_cval θ) vs ->
    Forall (cescaped c) vs ->
    (forall x, List.In x xs -> AVtop \in aeval (θ c1) (abenv_set_list xs δ β) x) ->
    set_lists xs vs ρ = Some ρ' ->
    Forall2 (fun x v => cbinding c1 (θ c1) x δ v) xs vs.
  Proof.
    intros Hneq Hwf Hesc Hparams Hset.
    (* each parameter is looked up at the entry context [δ] *)
    assert (Htop : forall x, List.In x xs -> AVtop \in ai_env (θ c1) (x, δ))
      by (intros x Hx; pose proof (Hparams x Hx) as Hx_top; unfold aeval in Hx_top;
          rewrite (abenv_get_set_list_In x xs δ β Hx) in Hx_top; exact Hx_top).
    clear Hparams.
    revert vs ρ' Hwf Hesc Htop Hset.
    induction xs as [| x xs IH]; intros vs ρ' Hwf Hesc Htop Hset; simpl in Hset.
    - destruct vs as [| v vs]; [constructor | discriminate Hset].
    - destruct vs as [| v vs]; [discriminate Hset |].
      destruct (set_lists xs vs ρ) as [ρ'' |] eqn:Heq; [| discriminate Hset].
      inv Hwf; inv Hesc.
      constructor.
      + eapply cbinding_handover;
          [exact Hneq | assumption | assumption | apply Htop; left; reflexivity].
      + eapply IH; [eassumption | eassumption | | exact Heq].
        intros y Hy; apply Htop; right; exact Hy.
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
    destruct r as [| v]; [exact I |].
    pose proof (wf_cres_wf_cval Hwf) as Hwfv.
    destruct Hok as [Hesc Hfl].
    assert (Happrox_v : approx_vals Rs1 v)
      by (inv Happrox; eexists; split; eauto).
    split.
    - exact (cescaped_handover Hwfv Hesc Hfl Happrox_v Hsub c1).
    - exact (cflows_handover Hneq Hwfv Hesc Htop).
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
    - destruct r1.
      fcrush.
      inv Hack; inv H2.
      edestruct (G_get _ H f) as [fv2 [Heqfv2 HV]]; eauto.
      destruct i.
      inv H0.
      rename w into v.
      pose proof HV as HV'.
      destruct fv2; destruct c1; destruct c2; simpl in HV; invc.
      2 : { fcrush. }
      destruct HV as [Hwf1 [Hwf2 [Heql [Heqf [Heqxs [Heqe [Haenv [Hesc_t [Hloc_t HV]]]]]]]]]; subst; invc.

      rename a into A0.
      rename a0 into β0.
      rename l1 into xs0.

      edestruct (G_get_list _ H xs vs) as [vs2 [Heqvs2 Vvs]]; eauto; invc.

      destruct (set_lists_length3 (M.set v0 (CTag A0 c1 l0 (CVfun v0 β0 t xs0 e0)) t) xs0 vs2) as [ρ4 Heqρ4].
      unfold clval in *.
      rewrite (set_lists_length_eq _ _ _ _ H12); auto.
      eapply Forall2_length; eauto.

      (* the call has the callee's arity *)
      assert (Hlen_call : length xs = length xs0).
      { unfold var in *.
        rewrite (get_list_length_eq _ _ _ Heqvs2); symmetry.
        exact (set_lists_length_eq _ _ _ _ Heqρ4). }

      pose proof (approx_env_get (G_approx_env _ H) Hf Heqfv2) as Happ2.
      pose proof (cescaped_env_get _ _ (G_cescaped_env _ H) Hf Heqfv2) as Hesc2.
      pose proof (cbinding_env_get _ _ (G_cbinding_env _ H) Hf Heqfv2) as Hbind2.

      assert (Hcbinding_xs : Forall2 (fun x v => cbinding c (θ c) x (abenv_get β x) v) xs vs2).
      { eapply cbinding_env_get_list; [eapply G_cbinding_env; eauto | exact Hxs | exact Heqvs2]. }

      rename H9 into Hint.
      rename H10 into Hext.

      (* the callee is recorded at its entry context, and that entry context is
         recorded for its body: from the static check of the call site for a
         known callee, and from `escapes_ok` for an escaped one *)
      assert (Hentry : (AVfun l0 v0 β0 xs0 e0 \in ai_env A0 (v0, acalls_of c1 (push (c, l) δ))) /\
                       (acalls_of c1 (push (c, l) δ) \in ai_ctx A0 l0)).
      { pose proof Hwf2 as Hwf'; inv Hwf'.
        destruct (Nat.eq_dec c1 c) as [Heqc | Hneqc]; subst.
        + unfold cbinding, cflows in Hbind2.
          destruct Hbind2 as [Hbind2 _].
          destruct (Hbind2 eq_refl).
          * simpl in H1.
            edestruct (Hint l0 v0) as [Hctx [Henv _]]; eauto.
            rewrite acalls_of_internal; split; assumption.
          * destruct H1 as [Hesc Htop].
            simpl in Hesc.
            edestruct Hext as [_ [_ Hfun_esc]]; eauto.
            edestruct (Hfun_esc l0 v0) as [Hctx [Henv _]]; eauto.
            rewrite acalls_of_internal; split; assumption.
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
          destruct (Hesc_fun _ _ _ _ _ Hesc2 (acalls_of c1 (push (c, l) δ))) as [Hctx [Henv _]].
          split; assumption. }
      destruct Hentry as [Hsite Hctx].

      assert (HE : E θ A0 c1 (negb (c1 =? c)) (i - (i - i)) ρ'' (push (c, l) δ) (abenv_set_list xs0 (acalls_of c1 (push (c, l) δ)) (M.set v0 (acalls_of c1 (push (c, l) δ)) β0)) ρ4 e0 (ai_ret A0 (l0, acalls_of c1 (push (c, l) δ)))).
      {
        eapply (HV _ i c _ vs vs2); eauto.
        - apply V_mono_Forall with (S i); auto; lia.

        - destruct (Nat.eq_dec c1 c) as [Heqc | Hneqc].
          + (* internal call *)
            subst c1.
            eapply cescaped_env_get_list; [eapply G_cescaped_env; eauto | exact Hxs | exact Heqvs2].
          + (* foreign call: the caller approximates the callee by `AVtop`, so its arguments escape *)
            unfold cbinding, cflows, aval_of in Hbind2.
            destruct Hbind2 as [_ Htop].
            specialize (Htop Hneqc).

            destruct (Hext Htop) as [Hargs _].
            eapply G_cescaped_handover_list; eauto.

        - destruct (Nat.eq_dec c1 c) as [Heqc | Hneqc]; subst.
          + pose proof Hwf2 as Hwf'; inv Hwf'.

            unfold cbinding, cflows, aval_of in Hbind2.
            destruct Hbind2 as [Hfown _].

            destruct (Hfown eq_refl) as [Hin | [Hesc Htop]].
            * edestruct Hint as [_ [_ [Hsub _]]]; eauto.
              rewrite acalls_of_internal.
              eapply cbinding_aeval_subset_list; eauto.
            * destruct (Hext Htop) as [_ [_ Hesc_fun]].
              destruct (Hesc_fun _ _ _ _ _ Hesc Hlen_call) as [_ [_ [Hsub _]]].
              rewrite acalls_of_internal.
              eapply cbinding_aeval_subset_list; eauto.

          + unfold cbinding, cflows, aval_of in Hbind2.
            destruct Hbind2 as [_ Hforeign].
            specialize (Hforeign Hneqc).

            destruct (Hext Hforeign) as [Hargs [HRs Hesc_fun]].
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

            (* every parameter holds `AVtop` in the callee's scope, where it is
               bound in the entry context *)
            destruct (Hesc_ok (acalls_of c1 (push (c, l) δ))) as [_ [_ [Hparams _]]].
            eapply (cbinding_handover_list Hneqc);
              [ eapply wf_cenv_get_list; [eapply G_wf_cenv_r; eauto | exact Heqvs2]
              | eapply cescaped_env_get_list; [eapply G_cescaped_env; eauto | exact Hxs | exact Heqvs2]
              | exact Hparams
              | exact Heqρ4 ].
      }

      apply (E_mono θ _ i) in HE; try lia.
      unfold E, E' in HE.
      destruct (HE c0 (Res v)) as [j2 [r2 [I2 [He0 Rr]]]]; try lia; auto.
      edestruct R_res_inv_l as [v2 [Heqv2 HVv]]; eauto; subst.
      inv Hwf2.
      destruct (Nat.eq_dec c1 c); subst.
      + (* internal module *)
        assert (Hb : negb (c =? c) = false) by (hauto use: Nat.eqb_eq unfold: negb, color).
        rewrite Hb in He0.

        exists (S j2), (CRes v2), (((c, l0), (c, l)) |: I2); split; eauto.

        pose proof (approx_env_get_list (G_approx_env _ H) _ _ Hxs Heqvs2) as Happrox_xs.

        unfold cbinding, cflows, aval_of in Hbind2.
        destruct Hbind2 as [Hown _].
        specialize (Hown eq_refl).

        (* the arguments are bound at the parameters *)
        assert (Hbind_params : Forall2 (fun (x : var) (v : clval) =>
                                          cbinding c (θ c) x (tpush l (acalls_of c δ)) v) xs0 vs2).
        { destruct Hown as [Hin | [Hesc Htop]].
          - edestruct (Hint _ _ _ _ _ Hin Hlen_call) as [_ [_ [Hparas _]]]; eauto.
            eapply cbinding_aeval_subset_list; eauto.
          - destruct (Hext Htop) as [_ [_ Hesc_fun]].
            destruct (Hesc_fun _ _ _ _ _ Hesc Hlen_call) as [_ [_ [Hparas _]]].
            eapply cbinding_aeval_subset_list; eauto. }

        (* what the callee may return can be returned from this call site *)
        assert (Hret : ai_ret (θ c) (l0, (tpush l (acalls_of c δ))) \subset Rs).
        { destruct Hown as [Hin | [Hesc Htop]].
          - destruct (Hint _ _ _ _ _ Hin Hlen_call) as [_ [_ [_ Hsub]]]; auto.
          - destruct (Hext Htop) as [_ [_ Hesc_fun]].
            destruct (Hesc_fun _ _ _ _ _ Hesc Hlen_call) as [_ [_ [_ Hsub]]]; auto. }

        assert (Hok : cresult c (θ c) Rs (CRes v2)).
        {
          eapply cresult_subset; eauto.
          rewrite <- acalls_of_internal in *.
          eapply cbstep_fuel_cresult; eauto.
        }

        rewrite acalls_of_internal in *.
        econstructor; eauto.
        * assert (approx_res (ai_ret (θ c) (l0, tpush l (acalls_of c δ))) (CRes v2)) by eauto using cbstep_fuel_approx_res.
          eapply approx_res_subset; eauto.

        * assert (HI2 : approx_int c (ai_int (θ c)) I2) by eauto using cbstep_fuel_approx_int.
          apply approx_int_add_internal; [| exact HI2].
          unfold aelim_fun_int in H7.
          destruct Hown as [Hin | [Hesc Htop]].
          -- exact (proj1 H7 _ Hin).
          -- exact (proj2 H7 Htop _ _ _ _ _ Hesc).

        * (* the result crosses the boundary if `Rs` escapes *)
          destruct bdr; [| exact I].
          eapply (cresult_cboundary θ c Rs);
            [ eapply V_wf_cres_r; eauto
            | exact Hok
            | assumption ].

      + (* foreign module *)
        assert (Hb : negb (c1 =? c) = true) by fcrush.
        rewrite Hb in He0.

        exists (S j2), (CRes v2), (((c1, l0), (c, l)) |: I2); split; eauto.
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
        assert (Hok : cresult c (θ c) Rs (CRes v2)).
        { destruct (Hescθ c1) as [_ [Hesc_ok _]].
          destruct (Hesc_ok _ _ _ _ _ Hafv (acalls_of c1 (push (c, l) δ))) as [_ [_ [_ Hret_esc]]].
          destruct (Hext Hforeign) as [_ [HRs _]].

          eapply (cresult_handover
                    (Rs1 := ai_ret (θ c1) (l0, acalls_of c1 (push (c, l) δ)))
                    (not_eq_sym n));
            [ eapply V_wf_cres_r; eauto
            | exact (cbstep_fuel_approx_res _ _ _ _ _ _ _ _ _ _ _ He0)
            | exact (cbstep_fuel_cresult _ _ _ _ _ _ _ _ _ _ _ He0)
            | exact Hret_esc
            | exact HRs ].
        }

        econstructor; eauto.
        * eapply Cbstep_app_External; eauto.
          -- first [ sfirstorder
                   | destruct (Hescθ c1) as [Helim _]; exact (Helim _ Hafv) ].

          -- destruct (Hext Hforeign) as [Hargs _].
             eapply G_cescaped_handover_list; eauto.

          -- eapply approx_env_subset; [| apply occurs_free_fun_fv].

            (* the callee's environment, at the free variables of its body *)
             assert (Happrox : approx_env (v0 |: fun_fv v0 xs0 e0) (ai_env (θ c1))
                                          (abenv_set v0 (tpush l_top_elim (acalls_of c1 δ)) β0)
                                          (M.set v0 (CTag (θ c1) c1 l0 (CVfun v0 β0 t xs0 e0)) t)).
             {
               apply approx_env_set; eauto.
               (* the closure is approximated by its own site, recorded at [v0] *)
               exists (AVfun l0 v0 β0 xs0 e0); split.
               - destruct (Hescθ c1) as [_ [Hesc_ok _]].
                 destruct (Hesc_ok _ _ _ _ _ Hafv (tpush l_top_elim (acalls_of c1 δ)))
                   as [_ [Hsite_top _]]; auto.
               - exact (V_approx_val_self θ HV').
             }
             eapply (approx_env_set_lists _ Happrox xs0 vs2); [| exact Heqρ4].
             eapply set_lists_approx_top; eauto.

             intros.
             destruct (Hescθ c1) as [_ [Hesc_ok _]].
             edestruct Hesc_ok with (δ := tpush l_top_elim (acalls_of c1 δ)) as [_ [_ [Harg _]]]; eauto.
             unfold aeval in Harg.
             specialize (Harg x H1).
             erewrite abenv_get_set_list_In in Harg; eauto.

          -- rewrite acalls_of_external in *; auto.

        * (* the result of a foreign call is unknown to the caller: `AVtop ∈ Rs` *)
          destruct (Hext Hforeign) as [_ [HRs _]].
          econstructor; [exact HRs | constructor].

        * assert (Hltop : (l_top_intro, l) \in (ai_int (θ c))) by exact (proj1 H7 AVtop Hforeign).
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
            [ eapply V_wf_cres_r; eauto
            | exact Hok
            | assumption ].
  Qed.

  (* A call binding its result at `x` runs the call exactly as `Eapp` does,
     with the result flowing into `ai_env (θ c) (x, acalls_of c δ)` instead of
     the return set.  So the call itself is handled by `app_compat` (at
     `bdr = false`: the result is bound, not returned), and the derivation it
     produces for `Eapp` is taken apart to build the one for `Eletapp`. *)
  Lemma letapp_compat A c Γ x f l xs k :
    escapes_ok A ->
    (f \in Γ) ->
    (FromList xs \subset Γ) ->
    well_annotated A c (x |: Γ) k ->
    well_annotated A c Γ (Eletapp x f l xs k).
  Proof.
    unfold well_annotated.
    intros HescA Hf Hxs [_ Hk].
    split; [exact HescA |].
    intros θ bdr δ β Rs Heqθ Hescθ Hack Hbdr i ρ1 ρ2 HG.
    subst A.
    destruct (acheck_letapp_inv Hack) as [Haelim [Hknown [Hunknown Hack_k]]].

    (* the call, checked as an `Eapp` whose result flows into `x` *)
    assert (Hack_app : acheck (θ c) (acalls_of c δ) β (Eapp f l xs)
                         (ai_env (θ c) (x, acalls_of c δ)))
      by (constructor; assumption).
    destruct (app_compat (θ c) Γ xs f l c HescA Hf Hxs) as [_ Happ].
    pose proof (Happ θ false δ β (ai_env (θ c) (x, acalls_of c δ)) eq_refl Hescθ Hack_app I i ρ1 ρ2 HG)
      as HEapp.
    clear Happ.

    unfold E, E' in *.
    intros j1 r1 Hj1 Hstep.
    destruct r1 as [| v1].
    - exists 0, COOT, (Empty_set _); split; [apply CbstepF_OOT | exact I].
    - destruct (bstep_fuel_inv Hstep) as [[_ Heq] | [n1 [-> Hb]]]; [discriminate Heq |].
      destruct (bstep_letapp_inv Hb)
        as [w' [f' [ρ1' [xs' [e [vs1 [ρ3 [Hget1 [Hgl1 [Hset1 Hrun]]]]]]]]]].
      destruct Hrun as [[n2 [n3 [v [-> [Hrun1 Hrun_k]]]]] | [Heq _]]; [| discriminate Heq].

      (* the call, run as an `Eapp` *)
      assert (Hcall_src : bstep_fuel ρ1 (Eapp f l xs) (S n2) (Res v))
        by (apply BStepF_Step; eapply BStep_app; eauto).
      destruct (HEapp (S n2) (Res v) ltac:(lia) Hcall_src) as [j2 [r2 [I2 [Hcall_fuel HR2]]]].
      destruct r2 as [| v2]; [exact (False_ind _ HR2) |].
      assert (HVv : V θ (i - S n2) v v2) by exact HR2.
      pose proof (cbstep_fuel_approx_res _ _ _ _ _ _ _ _ _ _ _ Hcall_fuel) as Happ_v.
      pose proof (cbstep_fuel_cresult _ _ _ _ _ _ _ _ _ _ _ Hcall_fuel) as Hok_v.
      pose proof (cbstep_fuel_approx_int _ _ _ _ _ _ _ _ _ _ _ Hcall_fuel) as Hint_call.

      (* its result is bound at `x`, in the current abstract context *)
      destruct Hok_v as [Hesc_v Hfl_v].
      pose proof (cflows_cbinding Hfl_v) as Hbind_x.
      assert (Happ_x : approx_vals (ai_env (θ c) (x, acalls_of c δ)) v2)
        by (inv Happ_v; eexists; split; eauto).
      assert (HG' : G θ c (i - S n2) (x |: Γ) (M.set x v ρ1)
                      (abenv_set x (acalls_of c δ) β) (M.set x v2 ρ2)).
      { eapply G_set;
          [ eapply G_mono; [exact HG | lia]
          | exact HVv | exact Happ_x | exact Hesc_v | exact Hbind_x ]. }

      (* the continuation *)
      destruct (Hk θ bdr δ (M.set x (acalls_of c δ) β) Rs eq_refl Hescθ Hack_k Hbdr
                   (i - S n2) _ _ HG' n3 (Res v1) ltac:(lia) Hrun_k)
        as [j3 [r3 [I3 [Hrun3 HR]]]].
      assert (Hrun3' : cbstep_fuel (θ c) c bdr δ (abenv_set x (acalls_of c δ) β)
                         (M.set x v2 ρ2) k j3 Rs r3 I3)
        by exact Hrun3.

      (* take the `Eapp` derivation apart *)
      inv Hcall_fuel.
      match goal with
      | [Hc : cbstep _ _ _ _ _ _ (Eapp _ _ _) _ _ _ _ |- _] => rename Hc into Hcall
      end.
      match type of Hcall with
      | cbstep _ _ _ _ _ _ _ ?jj _ _ _ => exists (S (jj + j3)), r3, (I2 :|: I3)
      end.
      split.
      + apply CbstepF_Step.
        * inv Hcall;
            [ eapply Cbstep_letapp_External_Res
            | eapply Cbstep_letapp_Internal_Res ]; eauto.
        * eapply cbstep_fuel_approx_res; eauto.
        * apply approx_int_union; [exact Hint_call | eapply cbstep_fuel_approx_int; eauto].
        * eapply cbstep_fuel_cresult; eauto.
        * destruct bdr; [eapply cbstep_fuel_cboundary_res; eauto | exact I].
      + eapply R_mono; [exact HR | lia].
  Qed.

  (* Eliminating a related constructor, held by the unit `c` in `y` (bound in
     scope `β`), at the site `l` is predicted by the analysis of `c`:
     - an internal constructor is approximated at `y` by its own allocation
       site, or has escaped and is stood for by `AVtop`;
     - a foreign constructor is stood for by `AVtop`, and has escaped from its
       own unit, which then sees it eliminated by the context. *)
  Lemma V_elim_constr {θ c i v1 β y l A' c' l' t vs} :
    analysis_context_escape_ok θ ->
    V θ i v1 (CTag A' c' l' (CVconstr t vs)) ->
    cescaped c (CTag A' c' l' (CVconstr t vs)) ->
    cbinding c (θ c) y (abenv_get β y) (CTag A' c' l' (CVconstr t vs)) ->
    aelim_constr_int (θ c) β y l ->
    approx_int c (ai_int (θ c)) [set ((c', l'), (c, l))] /\
      (c' <> c -> (AVconstr l' t \in ai_esc A') /\ ((l', l_top_elim) \in ai_int A')).
  Proof.
    intros Hescθ HV He Hb [Helim Htop].
    destruct (wf_cval_CTag_inv (V_wf_cval_r _ HV)) as [HA' _]; subst A'.
    unfold cbinding, cflows, aval_of in Hb; unfold cescaped, aval_of in He; simpl in Hb, He.
    destruct Hb as [Hown Hforeign].
    split.
    - apply approx_int_singleton.
      + intros Heq _; subst c'.
        destruct (Hown eq_refl) as [Hin | [Hesc Hy_top]].
        * exact (Helim _ Hin).
        * exact (Htop Hy_top _ _ Hesc).
      + intros _ Hneq; exfalso; apply Hneq; reflexivity.
      + intros Hneq _.
        exact (Helim _ (Hforeign Hneq)).
    - intros Hneq.
      pose proof (He Hneq) as Hsite.
      split; [exact Hsite |].
      destruct (Hescθ c') as [Helim' _].
      exact (Helim' _ Hsite).
  Qed.

  Lemma constr_compat A c Γ x l t ys k :
    escapes_ok A ->
    (FromList ys \subset Γ) ->
    well_annotated A c (x |: Γ) k ->
    well_annotated A c Γ (Econstr x l t ys k).
  Proof.
    unfold well_annotated.
    intros HescA Hys [_ Hk].
    split; [exact HescA |].
    intros θ bdr δ β Rs Heqθ Hescθ Hack Hbdr i ρ1 ρ2 HG.
    subst A.
    destruct (acheck_constr_inv Hack) as [Hx [Hfld Hack_k]].
    unfold E, E' in *.
    intros j1 r1 Hj1 Hstep.
    destruct (bstep_fuel_inv Hstep) as [[-> ->] | [n1 [-> Hb]]].
    - exists 0, COOT, (Empty_set _); split; [apply CbstepF_OOT | exact I].
    - destruct (bstep_constr_inv Hb) as [vs1 [Hgl1 Hstep1]].
      destruct (G_get_list _ HG ys vs1 Hys Hgl1) as [vs2 [Hgl2 HVs]].
      pose proof (approx_env_get_list (G_approx_env _ HG) _ _ Hys Hgl2) as Happ_ys.
      pose proof (cescaped_env_get_list (G_cescaped_env _ HG) _ _ Hys Hgl2) as Hesc_vs.
      pose proof (cbinding_env_get_list (G_cbinding_env _ HG) _ _ Hys Hgl2) as Hbind_ys.
      (* the fields, each read at the context it was bound in, flow into the
         field set of the site *)
      pose proof (approx_vals_fields_aeval Happ_ys Hfld) as Happ_f.
      pose proof (cflows_fields_aeval Hbind_ys Hfld) as Hfl_f.

      (* the new constructor is related at the remaining index *)
      assert (HV : V θ (i - 1) (Tag l (Vconstr t vs1)) (CTag (θ c) c l (CVconstr t vs2))).
      { apply Vconstr_V.
        - eapply V_mono_Forall; [exact HVs | lia].
        - exact Happ_f.
        - exact Hesc_vs.
        - exact Hfl_f. }

      (* [x] is bound in the current abstract context *)
      assert (HG' : G θ c (i - 1) (x |: Γ)
                      (M.set x (Tag l (Vconstr t vs1)) ρ1)
                      (abenv_set x (acalls_of c δ) β)
                      (M.set x (CTag (θ c) c l (CVconstr t vs2)) ρ2)).
      { eapply G_set.
        - eapply G_mono; [exact HG | lia].
        - exact HV.
        - unfold approx_vals.
          exists (AVconstr l t); split; [exact Hx |].
          apply Approx_TAG; [reflexivity | apply Approx_CVconstr].
        - apply cescaped_defining.
        - unfold cbinding, cflows, aval_of; simpl.
          split; [intros _; left; exact Hx | intros Hneq; exfalso; apply Hneq; reflexivity]. }

      destruct (Hk θ bdr δ (M.set x (acalls_of c δ) β) Rs eq_refl Hescθ Hack_k Hbdr
                   (i - 1) _ _ HG' n1 r1 ltac:(lia) Hstep1)
        as [j2 [r2 [I2 [Hrun HR]]]].
      exists (S j2), r2, I2; split.
      + apply CbstepF_Step.
        * eapply Cbstep_constr; [exact Hgl2 | exact Hfl_f | exact Hrun | exact Hx].
        * eapply cbstep_fuel_approx_res; eauto.
        * eapply cbstep_fuel_approx_int; eauto.
        * eapply cbstep_fuel_cresult; eauto.
        * destruct bdr; [eapply cbstep_fuel_cboundary_res; eauto | exact I].
      + eapply R_mono; [exact HR | lia].
  Qed.

  Lemma proj_compat A c Γ x l n y k :
    escapes_ok A ->
    (y \in Γ) ->
    well_annotated A c (x |: Γ) k ->
    well_annotated A c Γ (Eproj x l n y k).
  Proof.
    unfold well_annotated.
    intros HescA Hy [_ Hk].
    split; [exact HescA |].
    intros θ bdr δ β Rs Heqθ Hescθ Hack Hbdr i ρ1 ρ2 HG.
    subst A.
    destruct (acheck_proj_inv Hack) as [Haelim [Hfld [Htopx Hack_k]]].
    unfold E, E' in *.
    intros j1 r1 Hj1 Hstep.
    destruct (bstep_fuel_inv Hstep) as [[-> ->] | [n1 [-> Hb]]].
    - exists 0, COOT, (Empty_set _); split; [apply CbstepF_OOT | exact I].
    - destruct (bstep_proj_inv Hb) as [w [t [vs1 [v1 [Hgety1 [Hnth1 Hstep1]]]]]].
      destruct i as [| i]; [lia |].
      destruct (G_get _ HG y _ Hy Hgety1) as [v2y [Hgety2 HVy]].
      destruct (V_Vconstr_inv _ HVy) as [c' [vs2 [-> [Happf [Hescf [Hflf HVs]]]]]].
      simpl in HVs.
      pose proof (cescaped_env_get y _ (G_cescaped_env _ HG) Hy Hgety2) as Hesc_y.
      pose proof (cbinding_env_get y _ (G_cbinding_env _ HG) Hy Hgety2) as Hb_y.
      destruct (V_elim_constr Hescθ HVy Hesc_y Hb_y Haelim) as [Hint_y Hsem_y].
      destruct (Forall2_nth_error Hnth1 HVs) as [v2 [Hnth2 HV]].
      pose proof (Forall_nth_error Hnth2 Happf) as Happ_v.
      pose proof (Forall_nth_error Hnth2 Hescf) as Hesc_v.
      pose proof (Forall_nth_error Hnth2 Hflf) as Hfl_v.
      pose proof (V_wf_cval_r _ HV) as Hwf_v.

      (* the projected field is bound at `x`, in the current abstract context,
         as the environment relation requires *)
      assert (Hbind : approx_vals (ai_env (θ c) (x, acalls_of c δ)) v2 /\
                        cescaped c v2 /\
                        cbinding c (θ c) x (acalls_of c δ) v2).
      { unfold cbinding, cflows, aval_of in Hb_y; simpl in Hb_y.
        destruct Hb_y as [Hown Hforeign].
        destruct (Nat.eq_dec c' c) as [Heqc | Hneqc].
        - (* internal: the fields flow from the field set of the site into `x` *)
          subst c'.
          assert (Hsub : ai_fld (θ c) w \subset ai_env (θ c) (x, acalls_of c δ)).
          { destruct (Hown eq_refl) as [Hin | [Hesc Htop]].
            - exact (Hfld _ _ Hin).
            - exact (proj2 (Htopx Htop) _ _ Hesc). }
          split; [| split].
          + unfold approx_vals in *.
            destruct Happ_v as [av [Hav Hap]].
            exists av; split; [apply Hsub; exact Hav | exact Hap].
          + exact Hesc_v.
          + apply cflows_cbinding.
            eapply cflows_subset; [exact Hfl_v | exact Hsub].
        - (* foreign: the constructor has escaped, and so have its fields *)
          pose proof (Hforeign Hneqc) as Htop_y.
          destruct (Htopx Htop_y) as [Htop_x _].
          destruct (Hsem_y Hneqc) as [Hsite _].
          destruct (Hescθ c') as [_ [_ Hesc_constr]].
          pose proof (Hesc_constr _ _ Hsite) as Hfld_esc.
          split; [| split].
          + unfold approx_vals.
            exists AVtop; split; [exact Htop_x | constructor].
          + exact (cescaped_handover Hwf_v Hesc_v Hfl_v Happ_v Hfld_esc c).
          + exact (cbinding_handover (not_eq_sym Hneqc) Hwf_v Hesc_v Htop_x). }
      destruct Hbind as [Happ_x [Hesc_x Hbind_x]].

      assert (HG' : G θ c i (x |: Γ) (M.set x v1 ρ1)
                      (abenv_set x (acalls_of c δ) β) (M.set x v2 ρ2)).
      { eapply G_set;
          [ eapply G_mono; [exact HG | lia]
          | exact HV | exact Happ_x | exact Hesc_x | exact Hbind_x ]. }

      destruct (Hk θ bdr δ (M.set x (acalls_of c δ) β) Rs eq_refl Hescθ Hack_k Hbdr
                   i _ _ HG' n1 r1 ltac:(lia) Hstep1)
        as [j2 [r2 [I2 [Hrun HR]]]].
      exists (S j2), r2, (((c', w), (c, l)) |: I2); split.
      + apply CbstepF_Step.
        * eapply Cbstep_proj;
          [exact Hgety2 | exact Hnth2 | exact Hsem_y | exact Hesc_x | exact Hbind_x | exact Hrun].
        * eapply cbstep_fuel_approx_res; eauto.
        * apply approx_int_add; [exact Hint_y | eapply cbstep_fuel_approx_int; eauto].
        * eapply cbstep_fuel_cresult; eauto.
        * destruct bdr; [eapply cbstep_fuel_cboundary_res; eauto | exact I].
      + eapply R_mono; [exact HR | lia].
  Qed.

  Lemma case_nil_compat A c Γ x l :
    escapes_ok A ->
    well_annotated A c Γ (Ecase x l []).
  Proof.
    unfold well_annotated.
    intros HescA.
    split; [exact HescA |].
    intros θ bdr δ β Rs Heqθ Hescθ Hack Hbdr i ρ1 ρ2 HG.
    unfold E, E'.
    intros j1 r1 Hj1 Hstep.
    destruct (bstep_fuel_inv Hstep) as [[-> ->] | [n1 [-> Hb]]].
    - exists 0, COOT, (Empty_set _); split; [apply CbstepF_OOT | exact I].
    - destruct (bstep_case_inv Hb) as [w [t' [vs1 [e' [_ [Hft _]]]]]].
      inv Hft.
  Qed.

  Lemma case_cons_compat A c Γ x l t e cl :
    escapes_ok A ->
    (x \in Γ) ->
    well_annotated A c Γ e ->
    well_annotated A c Γ (Ecase x l cl) ->
    well_annotated A c Γ (Ecase x l ((t, e) :: cl)).
  Proof.
    unfold well_annotated.
    intros HescA Hx [_ He] [_ Hcl].
    split; [exact HescA |].
    intros θ bdr δ β Rs Heqθ Hescθ Hack Hbdr i ρ1 ρ2 HG.
    subst A.
    pose proof (acheck_case_aelim_constr_int Hack) as Haelim.
    destruct (acheck_case_cons_inv Hack) as [Hack_e Hack_cl].
    unfold E, E' in *.
    intros j1 r1 Hj1 Hstep.
    destruct (bstep_fuel_inv Hstep) as [[-> ->] | [n1 [-> Hb]]].
    - exists 0, COOT, (Empty_set _); split; [apply CbstepF_OOT | exact I].
    - destruct (bstep_case_inv Hb) as [w [t' [vs1 [e' [Hgetx1 [Hft Hstep1]]]]]].
      destruct (G_get _ HG x _ Hx Hgetx1) as [v2x [Hgetx2 HVx]].
      destruct (V_Vconstr_inv _ HVx) as [c' [vs2 [-> _]]].
      destruct (find_tag_cons_inv Hft) as [[-> ->] | [Hft' Hneq]].
      + (* the first branch is taken *)
        pose proof (cescaped_env_get x _ (G_cescaped_env _ HG) Hx Hgetx2) as Hesc_x.
        pose proof (cbinding_env_get x _ (G_cbinding_env _ HG) Hx Hgetx2) as Hb_x.
        destruct (V_elim_constr Hescθ HVx Hesc_x Hb_x Haelim) as [Hint_x Hsem_x].
        destruct (He θ bdr δ β Rs eq_refl Hescθ Hack_e Hbdr i ρ1 ρ2 HG n1 r1 ltac:(lia) Hstep1)
          as [j2 [r2 [I2 [Hrun HR]]]].
        exists (S j2), r2, (((c', w), (c, l)) |: I2); split.
        * apply CbstepF_Step.
          -- eapply Cbstep_case; [exact Hgetx2 | apply find_tag_hd | exact Hsem_x | exact Hrun].
          -- eapply cbstep_fuel_approx_res; eauto.
          -- apply approx_int_add; [exact Hint_x | eapply cbstep_fuel_approx_int; eauto].
          -- eapply cbstep_fuel_cresult; eauto.
          -- destruct bdr; [eapply cbstep_fuel_cboundary_res; eauto | exact I].
        * eapply R_mono; [exact HR | lia].
      + (* a later branch is taken: run as the remaining branches do *)
        assert (Hstep' : bstep_fuel ρ1 (Ecase x l cl) (S n1) r1)
          by (apply BStepF_Step; eapply BStep_case; eauto).
        destruct (Hcl θ bdr δ β Rs eq_refl Hescθ Hack_cl Hbdr i ρ1 ρ2 HG (S n1) r1 Hj1 Hstep')
          as [j2 [r2 [I2 [Hrun HR]]]].
        exists j2, r2, I2; split; [| exact HR].
        eapply cbstep_fuel_case_cons; [| exact Hrun].
        intros A'' c'' l'' t'' vs'' Hget2.
        unfold clval in *.
        invc; eauto.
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
    - eapply letapp_compat; eauto.
    - eapply constr_compat; eauto.
    - eapply proj_compat; eauto.
    - eapply case_nil_compat; eauto.
    - eapply case_cons_compat; eauto.
  Qed.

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
Lemma cboundary_cbinding {θ c x δ v} :
  wf_cval θ v ->
  cboundary v ->
  (AVtop \in ai_env (θ c) (x, δ)) ->
  cbinding c (θ c) x δ v.
Proof.
  intros Hwf Htop Hx.
  destruct v as [A' [c' l'] w].
  pose proof (wf_cval_CTag_inv Hwf) as [HA' _].
  subst A'.
  unfold cboundary in Htop.
  unfold cbinding, cflows; split.
  - intros Heq; subst c'.
    right; split; [exact Htop | exact Hx].
  - intros _; exact Hx.
Qed.

Lemma cboundary_cbinding_list {θ c xs vs δ ρ ρ'} :
  Forall (wf_cval θ) vs ->
  Forall cboundary vs ->
  (forall x, List.In x xs -> AVtop \in ai_env (θ c) (x, δ)) ->
  set_lists xs vs ρ = Some ρ' ->
  Forall2 (fun x v => cbinding c (θ c) x δ v) xs vs.
Proof.
  intros Hwf Htop Hx Hset.
  revert vs ρ' Hwf Htop Hx Hset.
  induction xs as [| x xs IH]; intros vs ρ' Hwf Htop Hx Hset; simpl in Hset.
  - destruct vs as [| v vs]; [constructor | discriminate Hset].
  - destruct vs as [| v vs]; [discriminate Hset |].
    destruct (set_lists xs vs ρ) as [ρ'' |] eqn:Heq; [| discriminate Hset].
    inv Hwf; inv Htop.
    constructor.
    + apply cboundary_cbinding; [assumption | assumption | apply Hx; left; reflexivity].
    + eapply IH; [eassumption | eassumption | | exact Heq].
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

with cbstep_top_fuel (ρ : cenv) : ccexp -> fuel -> cres -> interactions -> Prop :=
| CbstepTF_unit :
  forall {A c e i Rs r I},
    cbstep_fuel A c true [] (M.empty _) ρ e i Rs r I ->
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
  cbstep_fuel A c true [] (M.empty _) ρ e j Rs r I ->
  cbstep_top_fuel ρ (CCunit c A Rs e) j r I.
Proof. intros; eauto. Qed.

Lemma cbstep_top_fuel_cbstep_fuel A Rs c ρ e j r I:
  cbstep_top_fuel ρ (CCunit c A Rs e) j r I ->
  cbstep_fuel A c true [] (M.empty _) ρ e j Rs r I.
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
                     | x' a b j J Hf ]; subst.
    destruct (IH1 _ _ _ _ _ Hs1' eq_refl eq_refl) as [Heq1 [Hi1 HI1]].
    unfold CTag in Heq1; inversion Heq1; subst.
    destruct (IH2 _ _ _ _ _ Hs2' eq_refl eq_refl) as [Hv [Hi2 HI2]].
    split; [exact Hv | split].
    + subst; reflexivity.
    + apply Same_set_Union_compat; assumption.

  - (* CbstepT_link_OOT: no value is returned *)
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
    [ ρ x cce1 cce2 i1 i2 A c l v r I1 I2 Hfuel1 IH1 Hforeign Hfuel2
    | ρ x cce1 cce2 i I1 Hfuel1 IH1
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
    exact (Hfuel2 (analysis_context_of_link2 HΘ) Hρx).

  - (* CbstepT_link_OOT: no value is returned *)
    intros HΘ Hρ.
    apply WF_COOT.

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
    [ ρ x cce1 cce2 i1 i2 A c l v r I1 I2 Hfuel1 IH1 Hforeign Hfuel2
    | ρ x cce1 cce2 i I1 Hfuel1 IH1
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
        R' P (i - j1) r1 r2.

  (* Related values that cross the program boundary. *)
  Definition V_top i v1 v2 := V θ i v1 v2 /\ cboundary v2.

  Definition R_top := R' V_top.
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
    E θ A c true i ρ1 [] (M.empty _) ρ2 e Rs ->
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
    E θ A c true i ρ1 [] (M.empty _) ρ2 e Rs.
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
      AVtop \in ai_env A (x, []).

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
    unfold R.
    intros.
    destruct r1; auto.
    destruct r2; auto.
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
    acheck A [] (M.empty _) e Rs ->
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
    - unfold acalls_of; simpl.
      rewrite truncate_empty; auto.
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
    destruct r1 as [| v1], r2 as [| v2], r2' as [| v2'];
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
      val_ref' (Vconstr t []) (CVconstr t [])

  | Ref_Vconstr_cons :
    forall t v1 v2 vs1 vs2,
      val_ref v1 v2 ->
      val_ref' (Vconstr t vs1) (CVconstr t vs2) ->
      val_ref' (Vconstr t (v1 :: vs1)) (CVconstr t (v2 :: vs2)).

  Hint Constructors val_ref : core.
  Hint Constructors val_ref' : core.

  Scheme val_ref_mut := Induction for val_ref Sort Prop
  with val_ref'_mut := Induction for val_ref' Sort Prop.

  Lemma val_ref_Vconstr t l A c vs1 vs2 :
    Forall2 val_ref vs1 vs2 ->
    val_ref (Tag l (Vconstr t vs1)) (CTag A c l (CVconstr t vs2)).
  Proof.
    intros Hvs.
    apply Ref_TAG.
    induction Hvs as [| v1 v2 vs1' vs2' Hv Hvs' IHvs'].
    - apply Ref_Vconstr_nil.
    - apply Ref_Vconstr_cons; assumption.
  Qed.

  (* Related values agree on their shape: labels, code, and constructor tags. *)
  Lemma V_val_ref_aux {θ v1} :
    wf_val v1 ->
    forall v2, (forall i, V θ i v1 v2) -> val_ref v1 v2.
  Proof.
    intros Hwf.
    induction Hwf as [l w Hw IHw
                     | f ρ xs e Γ Hρ IHρ Hfv
                     | t
                     | t v vs Hv IHv Hvs IHvs
                     | Γ ρ Hget IHget Hdom]
      using wf_val_mut
      with (P0 := fun w _ =>
                    forall t vs1,
                      w = Vconstr t vs1 ->
                      forall vs2,
                        (forall i, Forall2 (V θ i) vs1 vs2) ->
                        Forall2 val_ref vs1 vs2)
           (P1 := fun _ _ _ => True).
    - (* WF_TAG *)
      intros v2 HV.
      destruct v2 as [A2 [c2 l2] w2].
      pose proof (HV 0) as HV0; simpl in HV0.
      destruct HV0 as [_ [_ [<- HV0]]].
      destruct w as [f1 ρ1 xs1 e1 | t1 vs1];
        destruct w2 as [f2 ρ2 xs2 e2 | t2 vs2];
        simpl in HV0; try contradiction.
      + destruct HV0 as [<- [<- [<- _]]].
        apply Ref_TAG; apply Ref_Vfun.
      + destruct HV0 as [<- _].
        apply val_ref_Vconstr.
        apply (IHw t1 vs1 eq_refl).
        intros i.
        destruct (V_Vconstr_inv θ (HV (S i))) as [c' [vs2' [Heq [_ [_ [_ HVs]]]]]].
        unfold CTag in Heq; inversion Heq; subst.
        exact HVs.
    - (* WF_Vfun *)
      intros t vs1 Heq; discriminate Heq.
    - (* WF_Vconstr_nil *)
      intros t' vs1 Heq vs2 HVs.
      injection Heq as <- <-.
      destruct vs2 as [| v2 vs2']; [constructor |].
      specialize (HVs 0); fcrush.
    - (* WF_Vconstr *)
      intros t' vs1 Heq vs2 HVs.
      injection Heq as <- <-.
      destruct vs2 as [| v2 vs2'].
      + specialize (HVs 0); fcrush.
      + constructor.
        * apply IHv; intros i.
          pose proof (HVs i) as HVi; inversion HVi; assumption.
        * apply (IHvs t vs eq_refl); intros i.
          pose proof (HVs i) as HVi; inversion HVi; assumption.
    - (* WF_env *)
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
      destruct (bstep_link_inv Hstep) as [HOOT | [ca [cb [v [Heqj [Hs1 Hs2]]]]]].
      + (* out of time: so is the linked program, right away *)
        subst r1.
        exists 0, COOT, (Empty_set _).
        split; [apply CbstepTF_link_OOT | exact I].
      + subst j1.
        (* run the first component *)
        pose proof (He1 θ cce1 c1 c2 Hcol1 Hθ1 Hesc_ok i _ ρ2
                      (G_top_link1 θ i f x e1 e2 ρ1 ρ2 Hf1 HG)) as HE1.
        destruct (HE1 ca (Res v) ltac:(lia) Hs1) as [j2 [r2 [I2 [Hc1 HR1]]]].
        destruct r2 as [| v2]; [destruct HR1 |].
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
