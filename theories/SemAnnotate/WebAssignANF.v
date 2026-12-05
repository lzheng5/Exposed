From Coq Require Import ZArith.ZArith Sets.Ensembles Lists.List.
From compcert.lib Require Export Maps.
From CertiCoq.LambdaANF Require Import Ensembles_util map_util set_util List_util tactics.
From CertiCoq.Libraries Require Import maps_util.
Import ListNotations.
Require Import Lia.
From Hammer Require Import Hammer Tactics Reflect.

From Common Require Import Util.
From SemAnnotate Require Import LabeledANF CFABase.
From LambdaWeb Require Import Base.

(* The Web Map Checking Semantics *)
(* Everything here is independent of the CFA that produced the web maps: the
   web-annotated values, the checking semantics w.r.t. a web map, and the
   top-level (linked) programs.  The CFA-specific parts (exposed labels, web
   strategies, and the logical relation with a CFA's checking semantics) live
   in, e.g., `SimpleWebAssign.v`. *)

Definition web_map := M.t web.

(* Web Map Context *)
Definition web_map_context := color -> web_map.

(* Tagged Value *)
Inductive ctag A : Type :=
| CTAG : web_map -> label -> A -> ctag A.

Hint Constructors ctag : core.

(* Value *)
Inductive cval : Type :=
| CVfun : var -> M.t (ctag cval) -> list var -> exp -> cval
| CVconstr : ctor_tag -> list (ctag cval) -> cval.

Hint Constructors cval : core.

Definition clval := ctag cval.

Definition CTag W l cv := CTAG cval W l cv.

(* Environment *)
Definition cenv := M.t clval.

(* Result *)
Inductive cres : Type :=
| COOT
| CRes : clval -> cres.

Hint Constructors cres : core.

Inductive to_exposed : clval -> Prop :=
| ToExp_cfun :
  forall W l w f ρ xs e,
    W ! l = Some w ->
    (w \in Exposed) ->
    to_exposed (CTag W l (CVfun f ρ xs e))

| ToExp_cconstr :
  forall W l w c vs,
    W ! l = Some w ->
    (w \in Exposed) ->
    Forall to_exposed vs ->
    to_exposed (CTag W l (CVconstr c vs)).

Hint Constructors to_exposed : core.

(* Exposed Result *)
Inductive to_exposed_cres : cres -> Prop :=
| ToExp_OOT :
  to_exposed_cres COOT

| Exp_Res :
  forall wv,
    to_exposed wv ->
    to_exposed_cres (CRes wv).

Hint Constructors to_exposed_cres : core.

(* Well-formed Value and Environment *)
Inductive wf_cval : clval -> Prop :=
| WF_TAG :
  forall W l w v,
    W ! l = Some w ->
    (w \in Exposed -> to_exposed (CTag W l v)) ->
    wf_cval' v ->
    wf_cval (CTag W l v)

with wf_cval' : cval -> Prop :=
| WF_CVfun:
  forall f ρ xs e,
    wf_cenv ρ ->
    wf_cval' (CVfun f ρ xs e)

| WF_CVconstr_nil :
  forall c,
    wf_cval' (CVconstr c [])

| WF_CVconstr :
  forall c v vs,
    wf_cval v ->
    wf_cval' (CVconstr c vs) ->
    wf_cval' (CVconstr c (v :: vs))

with wf_cenv : cenv -> Prop :=
| WF_cenv :
  forall ρ,
    (forall x v, ρ ! x = Some v -> wf_cval v) ->
    wf_cenv ρ.

Hint Constructors wf_cval : core.
Hint Constructors wf_cval' : core.
Hint Constructors wf_cenv : core.

Scheme wf_cval_mut := Induction for wf_cval Sort Prop
with wf_cval'_mut := Induction for wf_cval' Sort Prop
with wf_cenv_mut := Induction for wf_cenv Sort Prop.

(* Well-formed Result *)
Inductive wf_cres : cres -> Prop :=
| WF_COOT :
  wf_cres COOT

| WF_CRes :
  forall v,
    wf_cval v ->
    wf_cres (CRes v).

Hint Constructors wf_cres : core.

(* Checking Semantics With Respect To Web Map, `W` *)
(* `W` is a valid web assignment mapping with respect to the checking big-step semantics *)
Inductive cbstep (W : web_map) (ex : bool) (ρ : cenv) : exp -> fuel -> cres -> Prop :=
| Cbstep_ret :
  forall {x v},
    M.get x ρ = Some v ->
    cbstep W ex ρ (Eret x) 0 (CRes v)

| Cbstep_fun :
  forall {f l w xs e k c r},
    W ! l = Some w ->
    cbstep_fuel W ex (M.set f (CTag W l (CVfun f ρ xs e)) ρ) k c r ->
    cbstep W ex ρ (Efun f l xs e k) c r

| Cbstep_app :
  forall {W' f f' l l' w xs ρ' xs' e vs ρ'' c r},
    M.get f ρ = Some (CTag W' l' (CVfun f' ρ' xs' e)) ->
    get_list xs ρ = Some vs ->
    set_lists xs' vs (M.set f' (CTag W' l' (CVfun f' ρ' xs' e)) ρ') = Some ρ'' ->
    W ! l = Some w -> (* W controls caller *)
    W' ! l' = Some w -> (* W' controls callee *)
    (w \in Exposed -> Forall to_exposed vs /\ to_exposed_cres r) -> (* Doesn't matter which W as long as `vs` and `r` are mapped to exposed web ids. *)
    cbstep_fuel W' (exposedb w) ρ'' e c r ->
    cbstep W ex ρ (Eapp f l xs) c r

| Cbstep_letapp_Res :
  forall {W' x f f' l l' w xs k ρ' xs' e vs ρ'' c c' v r},
    M.get f ρ = Some (CTag W' l' (CVfun f' ρ' xs' e)) ->
    get_list xs ρ = Some vs ->
    set_lists xs' vs (M.set f' (CTag W' l' (CVfun f' ρ' xs' e)) ρ') = Some ρ'' ->
    W ! l = Some w ->
    W' ! l' = Some w ->
    cbstep_fuel W' (exposedb w) ρ'' e c (CRes v) ->
    cbstep_fuel W ex (M.set x v ρ) k c' r ->
    (w \in Exposed -> Forall to_exposed vs /\ to_exposed v) ->
    cbstep W ex ρ (Eletapp x f l xs k) (c + c') r

| Cbstep_letapp_OOT :
  forall {W' x f f' l l' w xs k ρ' xs' e vs ρ'' c},
    M.get f ρ = Some (CTag W' l' (CVfun f' ρ' xs' e)) ->
    get_list xs ρ = Some vs ->
    set_lists xs' vs (M.set f' (CTag W' l' (CVfun f' ρ' xs' e)) ρ') = Some ρ'' ->
    W ! l = Some w ->
    W' ! l' = Some w ->
    cbstep_fuel W' (exposedb w) ρ'' e c COOT ->
    (w \in Exposed -> Forall to_exposed vs) ->
    cbstep W ex ρ (Eletapp x f l xs k) c COOT

| Cbstep_constr :
  forall {x l w t xs e r vs c},
    get_list xs ρ = Some vs ->
    W ! l = Some w ->
    (w \in Exposed -> Forall to_exposed vs) ->
    cbstep_fuel W ex (M.set x (CTag W l (CVconstr t vs)) ρ) e c r ->
    cbstep W ex ρ (Econstr x l t xs e) c r

| Cbstep_proj :
  forall {W' x l l' w t i y e c r v vs},
    M.get y ρ = Some (CTag W' l' (CVconstr t vs)) ->
    nth_error vs i = Some v ->
    W ! l = Some w ->
    W' ! l' = Some w ->
    cbstep_fuel W ex (M.set x v ρ) e c r ->
    cbstep W ex ρ (Eproj x l i y e) c r

| Cbstep_case :
  forall {W' x l l' w cl t e r c vs},
    M.get x ρ = Some (CTag W' l' (CVconstr t vs)) ->
    find_tag cl t e ->
    W ! l = Some w ->
    W' ! l' = Some w ->
    cbstep_fuel W ex ρ e c r ->
    cbstep W ex ρ (Ecase x l cl) c r

with cbstep_fuel (W : web_map) (ex : bool) (ρ : cenv) : exp -> fuel -> cres -> Prop :=
| CbstepF_OOT :
  forall {e},
    cbstep_fuel W ex ρ e 0 COOT

| CbstepF_Step :
  forall {e c r},
    cbstep W ex ρ e c r ->
    (if ex then to_exposed_cres r else True) ->
    cbstep_fuel W ex ρ e (S c) r.

Hint Constructors cbstep : core.
Hint Constructors cbstep_fuel : core.

Scheme cbstep_ind' := Minimality for cbstep Sort Prop
with cbstep_fuel_ind' := Minimality for cbstep_fuel Sort Prop.

Lemma cbstep_deterministic_aux v v' {W ex ρ e c c' r r'}:
  cbstep W ex ρ e c r ->
  cbstep W ex ρ e c' r' ->
  r = CRes v ->
  r' = CRes v' ->
  (v = v' /\ c = c').
Proof.
  intros H.
  generalize dependent v'.
  generalize dependent r'.
  generalize dependent c'.
  generalize dependent v.
  induction H using cbstep_ind' with (P := fun W ex ρ e c r =>
                                             forall v c' r' v',
                                               cbstep W ex ρ e c' r' ->
                                               r = CRes v -> r' = CRes v' ->
                                               v = v' /\ c = c')
                                     (P0 := fun W ex ρ e c r =>
                                              forall v c' r' v',
                                                cbstep_fuel W ex ρ e c' r' ->
                                                r = CRes v -> r' = CRes v' ->
                                                v = v' /\ c = c');
    intros; subst.
  - inv H0; inv H1; invc; auto.
  - inv H1.
    edestruct IHcbstep; eauto.
  - inv H6; invc.
    edestruct IHcbstep; eauto.
  - inv H7; invc.
    edestruct IHcbstep; eauto.
    subst.
    edestruct IHcbstep0; eauto.
  - inv H7.
  - inv H3; invc.
    edestruct IHcbstep; eauto.
  - inv H4; invc.
    edestruct IHcbstep; eauto.
  - inv H4; invc.
    destruct (find_tag_deterministic H0 H9); subst.
    edestruct IHcbstep; eauto.
  - inv H0.
  - destruct ex; inv H1;
      edestruct IHcbstep; eauto.
Qed.

Lemma cbstep_fuel_deterministic_aux v v' {W ex ρ e c c' r r'}:
  cbstep_fuel W ex ρ e c r ->
  cbstep_fuel W ex ρ e c' r' ->
  r = CRes v ->
  r' = CRes v' ->
  (v = v' /\ c = c').
Proof.
  intros.
  inv H; inv H0; try discriminate.
  edestruct (cbstep_deterministic_aux v v' H3 H); eauto.
Qed.

Theorem cbstep_deterministic v v' {W ex ρ e c c'}:
  cbstep W ex ρ e c (CRes v) ->
  cbstep W ex ρ e c' (CRes v') ->
  (v = v' /\ c = c').
Proof. srun eauto using cbstep_deterministic_aux. Qed.

Theorem cbstep_fuel_deterministic v v' {W ex ρ e c c'}:
  cbstep_fuel W ex ρ e c (CRes v) ->
  cbstep_fuel W ex ρ e c' (CRes v') ->
  (v = v' /\ c = c').
Proof. srun eauto using cbstep_fuel_deterministic_aux. Qed.

Lemma cbstep_lt_Res_not_OOT_aux W ex ρ e c r v :
  cbstep W ex ρ e c r ->
  r = CRes v ->
  forall c0,
    c <= c0 ->
    ~ (cbstep W ex ρ e c0 COOT).
Proof.
  intros.
  generalize dependent c0.
  generalize dependent v.
  induction H using cbstep_ind' with
    (P := fun W ex ρ e c r =>
            forall v,
              r = CRes v ->
              forall c0,
                c <= c0 ->
                ~ cbstep W ex ρ e c0 COOT)
    (P0 := fun W ex ρ e c r =>
             forall v,
               r = CRes v ->
               forall c0,
                 c <= c0 ->
                 ~ cbstep_fuel W ex ρ e c0 COOT);
    intros; intro Hc.
  - (* Cbstep_ret: 1 premise (M.get), equality = H0 *)
    inv H0. inv Hc.
  - (* Cbstep_fun: 2 premises (W!l, cbstep_fuel+IH), equality = H1 *)
    inv H1. inv Hc.
    eapply IHcbstep; eauto.
  - (* Cbstep_app: 7 premises (M.get,get_list,set_lists,W!l,W'!l',Exposed,cbstep_fuel+IH), equality = H6 *)
    inv H6. inv Hc; invc.
    eapply IHcbstep; eauto.
  - (* Cbstep_letapp_Res: 8 premises (...,cbstep_fuel+IH,cbstep_fuel+IH0,Exposed), equality = H7 *)
    inv H7.
    inv Hc; invc.
    2 : { eapply IHcbstep with (c0 := c0); eauto; lia. }
    assert (Hcv : v = v1 /\ c = c1).
    { eapply cbstep_fuel_deterministic; eauto. }
    inv Hcv.
    eapply IHcbstep0 with (c0 := c'0); eauto; lia.
  - (* Cbstep_letapp_OOT: r = COOT, equality = H6 → contradiction *)
    inv H6.
  - (* Cbstep_constr: 4 premises (get_list,W!l,Exposed,cbstep_fuel+IH), equality = H3 *)
    inv H3. inv Hc; invc.
    eapply IHcbstep; eauto.
  - (* Cbstep_proj: 5 premises (M.get,nth_error,W!l,W'!l',cbstep_fuel+IH), equality = H4 *)
    inv H4. inv Hc; invc.
    eapply IHcbstep; eauto.
  - (* Cbstep_case: 5 premises (M.get,find_tag,W!l,W'!l',cbstep_fuel+IH), equality = H4 *)
    inv H4. inv Hc; invc.
    assert (He : e = e0). { eapply find_tag_deterministic; eauto. }
    inv He.
    eapply IHcbstep; eauto.
  - (* CbstepF_OOT: 0 premises, r = COOT, equality = H → contradiction *)
    inv H.
  - (* CbstepF_Step: 2 premises (cbstep+IH, exposed), equality = H1, ineq = H2 *)
    inv H1. inv Hc. inv H2.
    eapply IHcbstep with (c0 := c1); eauto; lia.
Qed.

Lemma cbstep_lt_Res_not_OOT W ex ρ e c v :
  cbstep W ex ρ e c (CRes v) ->
  forall c0,
    c <= c0 ->
    ~ (cbstep W ex ρ e c0 COOT).
Proof. eauto using cbstep_lt_Res_not_OOT_aux. Qed.

Lemma cbstep_fuel_lt_Res_not_OOT W ex ρ e c v :
  cbstep_fuel W ex ρ e c (CRes v) ->
  forall c0,
    c <= c0 ->
    ~ (cbstep_fuel W ex ρ e c0 COOT).
Proof.
  intros.
  inv H.
  intro Hc.
  inv Hc.
  inv H0.
  eapply cbstep_lt_Res_not_OOT with (c0 := c); eauto; lia.
Qed.

Lemma cbstep_fuel_to_exposed_cres W ρ e k r :
  cbstep_fuel W true ρ e k r ->
  to_exposed_cres r.
Proof.
  intro H.
  induction H; eauto.
Qed.

(* A value returned by a body run under an exposed web is exposed. *)
Lemma cbstep_fuel_exposed_to_exposed {W ρ e k w v} :
  w \in Exposed ->
  cbstep_fuel W (exposedb w) ρ e k (CRes v) ->
  to_exposed v.
Proof.
  intros Hw Hstep.
  assert (Hb : exposedb w = true)
    by (destruct (exposed_reflect w); [reflexivity | contradiction]).
  rewrite Hb in Hstep.
  pose proof (cbstep_fuel_to_exposed_cres _ _ _ _ _ Hstep) as Hx.
  inv Hx; assumption.
Qed.

(* Lemmas about [wf_val] and [wf_env] *)
Lemma wf_cenv_get ρ :
  wf_cenv ρ ->
  forall x v,
    ρ ! x = Some v ->
    wf_cval v.
Proof. fcrush. Qed.

Lemma wf_cenv_get_list ρ :
  wf_cenv ρ ->
  forall xs vs,
    get_list xs ρ = Some vs ->
    Forall wf_cval vs.
Proof.
  intros Henv xs.
  induction xs; simpl; intros; fcrush.
Qed.

Lemma wf_cenv_set ρ x v :
  wf_cenv ρ ->
  wf_cval v ->
  wf_cenv (M.set x v ρ).
Proof.
  intros.
  inv H.
  constructor; intros.
  destruct (M.elt_eq x x0); subst.
  - rewrite M.gss in *; fcrush.
  - rewrite M.gso in *; fcrush.
Qed.

Lemma wf_cenv_set_lists :
  forall ρ,
    wf_cenv ρ ->
    forall vs xs ρ',
      Forall wf_cval vs ->
      set_lists xs vs ρ = Some ρ' ->
      wf_cenv ρ'.
Proof.
  intros ρ Henv vs.
  induction vs; simpl; intros.
  - specialize (set_lists_length_eq _ _ _ _ H0); intros.
    rewrite length_zero_iff_nil in H1; inv H1.
    inv H0; auto.
  - destruct xs; inv H0.
    destruct (set_lists xs vs ρ) eqn:Heq1; try discriminate.
    inv H2.
    inv H.
    rename e into x0.
    constructor; intros.
    destruct (M.elt_eq x0 x); subst.
    + rewrite M.gss in *; fcrush.
    + rewrite M.gso in *; fcrush.
Qed.

Lemma wf_cval_CVconstr W c l w vs :
  Forall wf_cval vs ->
  W ! l = Some w ->
  (w \in Exposed -> Forall to_exposed vs) ->
  wf_cval (CTag W l (CVconstr c vs)).
Proof.
  intros H.
  induction H; simpl; auto; intros.
  fcrush.

  assert (Hwf : wf_cval (CTag W l (CVconstr c l0))).
  {
    eapply IHForall; eauto.
    fcrush.
  }

  inv Hwf; invc; eauto.
Qed.

Lemma wf_cval_CVconstr_inv {W w l c vs} :
  wf_cval (CTag W l (CVconstr c vs)) ->
  W ! l = Some w ->
  (Forall wf_cval vs /\ (w \in Exposed -> Forall to_exposed vs)).
Proof.
  intros.
  remember (CTag W l (CVconstr c vs)) as v.
  revert c vs Heqv.
  induction H using wf_cval_mut with (P0 := fun v wf =>
                                              forall c vs,
                                                v = (CVconstr c vs) ->
                                                Forall wf_cval vs)
                                     (P1 := fun ρ wf => True);
    intros; eauto.
  - inv Heqv; invc.
    split; eauto; intros.
    fcrush.
  - fcrush.
  - fcrush.
  - fcrush.
Qed.

Lemma cbstep_wf_res W ex ρ e c r :
  wf_cenv ρ ->
  cbstep W ex ρ e c r ->
  wf_cres r.
Proof.
  intros Hw H.
  induction H using cbstep_ind' with
    (P0 := fun W ex ρ e c r => wf_cenv ρ -> wf_cres r);
    intros; auto.

  - (* Cbstep_ret *)
    constructor.
    eapply wf_cenv_get; eauto.

  - (* Cbstep_fun *)
    apply IHcbstep.
    eapply wf_cenv_set; eauto.

  - (* Cbstep_app *)
    assert (Hwfclo : wf_cval (CTag W' l' (CVfun f' ρ' xs' e))).
    { eapply wf_cenv_get; eauto. }
    assert (Hwfρ' : wf_cenv ρ').
    { inv Hwfclo.
      match goal with [Hv : wf_cval' _ |- _] => inv Hv end; auto. }
    assert (Hwfvs : Forall wf_cval vs).
    { eapply wf_cenv_get_list. apply Hw. eassumption. }
    assert (Hwfρf : wf_cenv (M.set f' (CTag W' l' (CVfun f' ρ' xs' e)) ρ')).
    { eapply wf_cenv_set; eauto. }
    apply IHcbstep.
    eapply wf_cenv_set_lists
      with (ρ := M.set f' (CTag W' l' (CVfun f' ρ' xs' e)) ρ'); eauto.

  - (* Cbstep_letapp_Res *)
    assert (Hwfclo : wf_cval (CTag W' l' (CVfun f' ρ' xs' e))).
    { eapply wf_cenv_get; eauto. }
    assert (Hwfρ' : wf_cenv ρ').
    { inv Hwfclo.
      match goal with [Hv : wf_cval' _ |- _] => inv Hv end; auto. }
    assert (Hwfvs : Forall wf_cval vs).
    { eapply wf_cenv_get_list. apply Hw. eassumption. }
    assert (Hwfρf : wf_cenv (M.set f' (CTag W' l' (CVfun f' ρ' xs' e)) ρ')).
    { eapply wf_cenv_set; eauto. }
    assert (Hwfρ'' : wf_cenv ρ'').
    { eapply wf_cenv_set_lists
        with (ρ := M.set f' (CTag W' l' (CVfun f' ρ' xs' e)) ρ'); eauto. }
    assert (Hwfres : wf_cres (CRes v)) by (apply IHcbstep; auto).
    inv Hwfres.
    apply IHcbstep0.
    eapply wf_cenv_set; eauto.

  - (* Cbstep_constr *)
    apply IHcbstep.
    eapply wf_cenv_set; eauto.
    eapply wf_cval_CVconstr; eauto.
    eapply wf_cenv_get_list; eauto.

  - (* Cbstep_proj *)
    apply IHcbstep.
    eapply wf_cenv_set; eauto.
    assert (Hwfvc : wf_cval (CTag W' l' (CVconstr t vs))).
    { eapply wf_cenv_get; eauto. }
    destruct (wf_cval_CVconstr_inv Hwfvc H2) as [Hwfvs _].
    eapply Forall_nth_error; eauto.
Qed.

Lemma cbstep_fuel_wf_res W ex ρ e c r :
  wf_cenv ρ ->
  cbstep_fuel W ex ρ e c r ->
  wf_cres r.
Proof.
  intros.
  inv H0; eauto using cbstep_wf_res.
Qed.

(* A case analysis that does not take its first branch runs as the remaining
   branches do. *)
Lemma cbstep_fuel_case_cons {W ex ρ x l t e cl i r} :
  (forall l' W' t' vs, M.get x ρ = Some (CTag W' l' (CVconstr t' vs)) -> t <> t') ->
  cbstep_fuel W ex ρ (Ecase x l cl) i r ->
  cbstep_fuel W ex ρ (Ecase x l ((t, e) :: cl)) i r.
Proof.
  intros Hneq Hstep.
  inv Hstep.
  - apply CbstepF_OOT.
  - apply CbstepF_Step; [| assumption].
    match goal with [Hc : cbstep _ _ _ (Ecase _ _ _) _ _ |- _] => inv Hc end.
    match goal with
    | [Hget : M.get x ρ = Some (CTag _ _ (CVconstr ?t' _)),
       Hft : find_tag cl ?t' _ |- _] =>
        eapply Cbstep_case;
        [ exact Hget
        | apply find_tag_tl; [exact Hft | exact (Hneq _ _ _ _ Hget)]
        | eassumption
        | eassumption
        | eassumption ]
    end.
Qed.

(* Top-level Compilation Unit & Linking *)
(* This is what an analysis should annotate the compilation unit with *)
Inductive cexp : Type :=
| CEunit : web_map -> exp -> cexp
| CElink : var -> cexp -> cexp -> cexp.

Hint Constructors cexp : core.

(* Linking *)
Definition clink x e1 e2 : cexp := CElink x e1 e2.

(* `A` is the analysis result of one of the units of `ce`. *)
Inductive has_unit : cexp -> web_map -> Prop :=
| Has_unit_unit :
  forall W e,
    has_unit (CEunit W e) W

| Has_unit_link1 :
  forall x ce1 ce2 W,
    has_unit ce1 W ->
    has_unit (CElink x ce1 ce2) W

| Has_unit_link2 :
  forall x ce1 ce2 W,
    has_unit ce2 W ->
    has_unit (CElink x ce1 ce2) W.

Hint Constructors has_unit : core.

Inductive occurs_free_top : cexp -> vars :=
| Free_cexp :
  forall e W x,
    occurs_free e x ->
    occurs_free_top (CEunit W e) x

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

Lemma occurs_free_top_cexp W e :
  (occurs_free_top (CEunit W e)) <--> (occurs_free e).
Proof. split; unfold Ensembles.Included, Ensembles.In; fcrush. Qed.

(* Top-level Checking Semantics for the *Colored* Top-level Expression *)
(* The colors are already in the tree, so the top-level semantics does not
   mention `Θ` at all: it just runs each unit at the color preprocessing gave
   it, and unions the interactions the units record.
   `Θ` reappears only in the theorems, through `analysis_context_of`. *)
Inductive cbstep_top (ρ : cenv) : cexp -> fuel -> cres -> Prop :=
| CbstepT_link_Res :
  forall {x ce1 ce2 i1 i2 W l v r},
    cbstep_top_fuel ρ ce1 i1 (CRes (CTag W l v)) ->
    cbstep_top_fuel (M.set x (CTag W l v) ρ) ce2 i2 r ->
    cbstep_top ρ (CElink x ce1 ce2) (S (i1 + i2)) r

| CbstepT_link_OOT :
  forall {x ce1 ce2 i},
    cbstep_top_fuel ρ ce1 i COOT ->
    cbstep_top ρ (CElink x ce1 ce2) (S i) COOT

with cbstep_top_fuel (ρ : cenv) : cexp -> fuel -> cres -> Prop :=
| CbstepTF_unit :
  forall {W e i r},
    cbstep_fuel W true ρ e i r ->
    cbstep_top_fuel ρ (CEunit W e) i r

| CbstepTF_link_OOT :
  forall {x ce1 ce2},
    cbstep_top_fuel ρ (CElink x ce1 ce2) 0 COOT

| CbstepTF_link_Step :
  forall {x ce1 ce2 i r},
    cbstep_top ρ (CElink x ce1 ce2) i r ->
    cbstep_top_fuel ρ (CElink x ce1 ce2) (S i) r.

Hint Constructors cbstep_top : core.
Hint Constructors cbstep_top_fuel : core.

Scheme cbstep_top_ind' := Minimality for cbstep_top Sort Prop
with cbstep_top_fuel_ind' := Minimality for cbstep_top_fuel Sort Prop.

(* The step-index is aligned between the two semantics. *)
Lemma cbstep_fuel_cbstep_top_fuel W ρ e j r:
  cbstep_fuel W true ρ e j r ->
  cbstep_top_fuel ρ (CEunit W e) j r.
Proof. intros; eauto. Qed.

Lemma cbstep_top_fuel_cbstep_fuel W ρ e j r:
  cbstep_top_fuel ρ (CEunit W e) j r ->
  cbstep_fuel W true ρ e j r.
Proof. intros H. fcrush. Qed.

(* Every compilation unit is run exposed, so the result of any (possibly
   linked) top-level expression is always exposed. *)
Lemma cbstep_top_fuel_to_exposed_cres ρ ce j r :
  cbstep_top_fuel ρ ce j r ->
  to_exposed_cres r.
Proof.
  intros H.
  induction H using cbstep_top_fuel_ind' with
    (P := fun ρ ce i r => to_exposed_cres r)
    (P0 := fun ρ ce i r => to_exposed_cres r);
    eauto using cbstep_fuel_to_exposed_cres.
Qed.

(* A value returned by a (possibly linked) top-level expression is well-formed. *)
Lemma cbstep_top_wf_cres :
  forall ρ ce i r,
    cbstep_top ρ ce i r ->
    wf_cenv ρ ->
    wf_cres r.
Proof.
  intros ρ ce i r Hstep.
  induction Hstep as
    [ ρ x ce1 ce2 i1 i2 W l v r Hfuel1 IH1 Hfuel2 IH2
    | ρ x ce1 ce2 i Hfuel1 IH1
    | ρ W e i r Hfuel
    | ρ x ce1 ce2
    | ρ x ce1 ce2 i r Htop IHtop ]
    using cbstep_top_ind'
    with (P := fun ρ ce i r => wf_cenv ρ -> wf_cres r)
         (P0 := fun ρ ce i r => wf_cenv ρ -> wf_cres r).

  - (* CbstepT_link_Res: the linked value is well-formed, so the second unit
       still runs in a well-formed environment *)
    intros Hρ.
    assert (Hv : wf_cval (CTag W l v)) by (specialize (IH1 Hρ); inv IH1; assumption).
    exact (IH2 (wf_cenv_set ρ x (CTag W l v) Hρ Hv)).

  - (* CbstepT_link_OOT: no value is returned *)
    intros _; apply WF_COOT.

  - (* CbstepTF_unit *)
    intros Hρ.
    eapply cbstep_fuel_wf_res; eauto.

  - (* CbstepTF_link_OOT: no value is returned *)
    intros _; apply WF_COOT.

  - (* CbstepTF_link_Step *)
    intros Hρ.
    exact (IHtop Hρ).
Qed.

Lemma cbstep_top_fuel_wf_cres ρ ce i r :
  wf_cenv ρ ->
  cbstep_top_fuel ρ ce i r ->
  wf_cres r.
Proof.
  intros Hρ Hstep.
  inv Hstep.
  - eapply cbstep_fuel_wf_res; eauto.
  - apply WF_COOT.
  - match goal with
    | [Hs : cbstep_top _ _ _ _ |- _] =>
        exact (cbstep_top_wf_cres _ _ _ _ Hs Hρ)
    end.
Qed.

(* The top-level semantics returns at most one value. *)
Lemma cbstep_top_fuel_deterministic_aux :
  forall ρ ce i r,
    cbstep_top_fuel ρ ce i r ->
    forall i' r' v v',
      cbstep_top_fuel ρ ce i' r' ->
      r = CRes v ->
      r' = CRes v' ->
      (v = v' /\ i = i').
Proof.
  intros ρ ce i r Hstep.
  induction Hstep as
    [ ρ x ce1 ce2 i1 i2 W l v r Hs1 IH1 Hs2 IH2
    | ρ x ce1 ce2 i Hs1 IH1
    | ρ W e i r Hs
    | ρ x ce1 ce2
    | ρ x ce1 ce2 i r Htop IHtop ]
    using cbstep_top_fuel_ind'
    with (P := fun ρ ce i r =>
                 forall i' r' v v',
                   cbstep_top ρ ce i' r' ->
                   r = CRes v -> r' = CRes v' ->
                   (v = v' /\ i = i'))
         (P0 := fun ρ ce i r =>
                  forall i' r' v v',
                    cbstep_top_fuel ρ ce i' r' ->
                    r = CRes v -> r' = CRes v' ->
                    (v = v' /\ i = i'));
    intros i' r' v1 v1' Hs' Hr Hr'; subst.

  - (* CbstepT_link_Res: both runs bind the same value, then run the second
       component in the same environment *)
    inversion Hs' as [ x' a b j1 j2 W' l' v' r'' Hs1' Hs2'
                     | x' a b j Hf ]; subst.
    destruct (IH1 _ _ _ _ Hs1' eq_refl eq_refl) as [Heq1 Hi1].
    unfold CTag in Heq1; inversion Heq1; subst.
    destruct (IH2 _ _ _ _ Hs2' eq_refl eq_refl) as [Hv Hi2].
    split; [exact Hv | subst; reflexivity].

  - (* CbstepT_link_OOT: no value is returned *)
    discriminate.

  - (* CbstepTF_unit *)
    inversion Hs' as [ W' e' j' r'' Hx | x' a b | x' a b j' r'' Hnew ]; subst.
    exact (cbstep_fuel_deterministic v1 v1' Hs Hx).

  - (* CbstepTF_link_OOT: no value is returned *)
    discriminate.

  - (* CbstepTF_link_Step *)
    inversion Hs' as [ W' e' j' r'' Hx | x' a b | x' a b j' r'' Hnew ]; subst.
    destruct (IHtop _ _ _ _ Hnew eq_refl eq_refl) as [Hv Hi].
    split; [exact Hv | f_equal; exact Hi].
Qed.

Theorem cbstep_top_fuel_deterministic v v' {ρ ce i i'} :
  cbstep_top_fuel ρ ce i (CRes v) ->
  cbstep_top_fuel ρ ce i' (CRes v') ->
  (v = v' /\ i = i').
Proof.
  intros H H'.
  exact (cbstep_top_fuel_deterministic_aux ρ ce i (CRes v) H i' (CRes v') v v' H' eq_refl eq_refl).
Qed.
