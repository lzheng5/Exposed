From Coq Require Import ZArith.ZArith Sets.Ensembles Lists.List.
From compcert.lib Require Export Maps.
From CertiCoq.LambdaANF Require Import Ensembles_util map_util set_util List_util tactics.
From CertiCoq.Libraries Require Import maps_util.
Import ListNotations.
Require Import Lia.
From Hammer Require Import Hammer Tactics Reflect.

From Common Require Import Util.
From SemAnnotate Require Import LabeledANF WebAssignANF SimpleWebAssign.
From LambdaWeb Require Import ANF.

Module AS := LabeledANF.
Module Aw := SimpleWebAssign.
Module Wa := WebAssignANF.
Module AT := LambdaWeb.ANF.

(* Checking Semantics -> Web Semantics *)

(* Specification *)
Inductive trans (W : web_map) (Γ : vars) : AS.exp -> AT.exp -> Prop :=
| Trans_ret :
  forall {x},
    (x \in Γ) ->
    trans W Γ (AS.Eret x) (AT.Eret x)

| Trans_fun :
  forall {l w f xs e0 k0 e1 k1 },
    W ! l = Some w ->
    trans W (FromList xs :|: (f |: Γ)) e0 e1 ->
    trans W (f |: Γ) k0 k1 ->
    trans W Γ (AS.Efun f l xs e0 k0) (AT.Efun f w xs e1 k1)

| Trans_app :
  forall {f xs l w},
    W ! l = Some w ->
    (f \in Γ) ->
    (FromList xs \subset Γ) ->
    trans W Γ (AS.Eapp f l xs) (AT.Eapp f w xs)

| Trans_letapp :
  forall {x f xs k0 k1 l w},
    W ! l = Some w ->
    (f \in Γ) ->
    (FromList xs \subset Γ) ->
    trans W (x |: Γ) k0 k1 ->
    trans W Γ (AS.Eletapp x f l xs k0) (AT.Eletapp x f w xs k1)

| Trans_constr :
  forall {x t xs k0 k1 l w},
    W ! l = Some w ->
    (FromList xs \subset Γ) ->
    trans W (x |: Γ) k0 k1 ->
    trans W Γ (AS.Econstr x l t xs k0) (AT.Econstr x w t xs k1)

| Trans_proj :
  forall {x y k0 k1 n l w},
    W ! l = Some w ->
    (y \in Γ) ->
    trans W (x |: Γ) k0 k1 ->
    trans W Γ (AS.Eproj x l n y k0) (AT.Eproj x w n y k1)

| Trans_case_nil :
  forall {l w x},
    W ! l = Some w ->
    (x \in Γ) ->
    trans W Γ (AS.Ecase x l []) (AT.Ecase x w [])

| Trans_case_cons :
  forall {x l w e0 e1 t cl0 cl1},
    W ! l = Some w ->
    (x \in Γ) ->
    trans W Γ e0 e1 ->
    trans W Γ (AS.Ecase x l cl0) (AT.Ecase x w cl1) ->
    trans W Γ (AS.Ecase x l ((t, e0) :: cl0)) (AT.Ecase x w ((t, e1) :: cl1)).

Hint Constructors trans : core.

Lemma trans_exp_inv {W Γ e e'} :
  trans W Γ e e' ->
  (AT.occurs_free e') \subset (AS.occurs_free e).
Proof.
  unfold Ensembles.Included, Ensembles.In.
  intros H.
  induction H; simpl; intros; auto.
  - inv H0; auto.
  - inv H2; auto.
  - inv H2; auto.
  - inv H3; auto.
  - inv H2; auto.
  - inv H2; auto.
  - inv H1; auto.
  - inv H3; auto.
Qed.

(* Cross-language Logical Relations *)
Definition R' (P : nat -> clval -> AT.wval -> Prop) (i : nat) (r1 : cres) (r2 : AT.res) :=
  match r1, r2 with
  | COOT, AT.OOT => True
  | CRes v1, AT.Res v2 => P i v1 v2
  | _, _ => False
  end.

Definition E' (P : nat -> clval -> AT.wval -> Prop) (W : web_map) (ex : bool) (i : nat) (ρ1 : cenv) (e1 : AS.exp) (ρ2 : AT.env) (e2 : AT.exp) : Prop :=
  forall j1 r1,
    j1 <= i ->
    cbstep_fuel W ex ρ1 e1 j1 r1 ->
    exists j2 r2,
      AT.bstep_fuel ex ρ2 e2 j2 r2 /\
        R' P (i - j1) r1 r2.

Fixpoint V (i : nat) (cv : clval) (wv : AT.wval) {struct i} : Prop :=
  wf_cval cv /\
    wf_val wv /\
    match cv, wv with
    | CTAG _ W l1 v1, AT.TAG _ w2 v2 =>
        W ! l1 = Some w2 /\
          (w2 \in Exposed -> exposed wv) /\
          match v1, v2 with
          | CVconstr c1 vs1, AT.Vconstr c2 vs2 =>
              c1 = c2 /\
                length vs1 = length vs2 /\
                match i with
                | 0 => True
                | S i0 => Forall2 (V i0) vs1 vs2
                end

          | CVfun f1 ρ1 xs1 e1, AT.Vfun f2 ρ2 xs2 e2 =>
              length xs1 = length xs2 /\
                match i with
                | 0 => True
                | S i0 =>
                    forall j vs1 vs2 ρ3 ρ4,
                      j <= i0 ->
                      (w2 \in Exposed -> Forall exposed vs2) ->
                      Forall2 (V (i0 - (i0 - j))) vs1 vs2 ->
                      set_lists xs1 vs1 (M.set f1 (CTag W l1 (CVfun f1 ρ1 xs1 e1)) ρ1) = Some ρ3 ->
                      set_lists xs2 vs2 (M.set f2 (AT.Tag w2 (AT.Vfun f2 ρ2 xs2 e2)) ρ2) = Some ρ4 ->
                      E' V W (exposedb w2) (i0 - (i0 - j)) ρ3 e1 ρ4 e2
                end

          | _, _ => False
          end
    end.

Definition R := (R' V).

Definition E := (E' V).

(* Lemmas about [wf_cval], [wf_cres], and [wf_cenv] *)
Lemma V_wf_cval_l {i v1 v2}:
  V i v1 v2 ->
  wf_cval v1.
Proof. intros; destruct i; simpl in *; fcrush. Qed.

Lemma V_wf_cval_Forall_l {i vs1 vs2} :
  Forall2 (V i) vs1 vs2 ->
  Forall wf_cval vs1.
Proof. intros H. induction H; eauto using V_wf_cval_l. Qed.

Lemma V_wf_cres_l {i v1 v2}:
  V i v1 v2 ->
  wf_cres (CRes v1).
Proof. intros; eauto using V_wf_cval_l. Qed.

Lemma R_wf_cres_l {i r1 r2} :
  R i r1 r2 ->
  wf_cres r1.
Proof.
  unfold R, R'.
  intros.
  destruct r1; destruct r2; try contradiction;
    eauto using V_wf_cval_l.
Qed.

Lemma V_wf_val_r {i v1 v2}:
  V i v1 v2 ->
  wf_val v2.
Proof. intros; destruct i; simpl in *; fcrush. Qed.

Lemma V_wf_val_Forall_r {i vs1 vs2} :
  Forall2 (V i) vs1 vs2 ->
  Forall wf_val vs2.
Proof. intros H. induction H; eauto using V_wf_val_r. Qed.

Lemma V_wf_res_r {i v1 v2}:
  V i v1 v2 ->
  wf_res (AT.Res v2).
Proof. intros; eauto using V_wf_val_r; eauto. Qed.

Lemma R_wf_res_r {i r1 r2} :
  R i r1 r2 ->
  wf_res r2.
Proof.
  unfold R.
  intros.
  destruct r1; destruct r2; try contradiction;
    eauto using V_wf_val_r.
Qed.

(* Inversion Lemmas *)
Lemma R_res_inv_l i v1 r2 :
  R i (CRes v1) r2 ->
  exists v2, r2 = AT.Res v2 /\ V i v1 v2.
Proof. intros. fcrush. Qed.

Lemma R_res_inv_l_V v1 r2 :
  (forall k, R k (CRes v1) r2) ->
  exists v2, r2 = AT.Res v2 /\ (forall k, V k v1 v2).
Proof. intros. hauto. Qed.

(* Exposed Lemmas *)
Lemma V_exposed v1 {i v2} :
  V i v1 v2 ->
  to_exposed v1 ->
  exposed v2.
Proof.
  intros.
  destruct v1; destruct v2;
    destruct i; try contradiction; auto;
    simpl in *;
    rename w into W;
    destruct H as [Hv1 [Hv2 [HW [Hex _]]]]; subst;
    inv H0; invc; eauto.
Qed.

Lemma V_exposed_Forall : forall {i vs1 vs2},
    Forall2 (V i) vs1 vs2 ->
    Forall to_exposed vs1 ->
    Forall exposed vs2.
Proof.
  intros.
  induction H; intros; auto.
  inv H0.
  eauto using V_exposed.
Qed.

Lemma V_exposed_res : forall {i v1 v2},
    V i v1 v2 ->
    to_exposed_cres (CRes v1) ->
    exposed_res (AT.Res v2).
Proof.
  intros.
  inv H0.
  constructor.
  eapply V_exposed; eauto.
Qed.

Lemma R_exposed : forall {i r1 r2},
    R i r1 r2 ->
    to_exposed_cres r1 ->
    exposed_res r2.
Proof.
  unfold R.
  intros.
  destruct r1;
    destruct r2;
    try contradiction; auto.
  eapply V_exposed_res; eauto.
Qed.

(* Environment Relation *)
Definition G i Γ1 ρ1 Γ2 ρ2 :=
  wf_cenv ρ1 /\
  wf_env ρ2 /\
    forall x,
      (x \in Γ1) ->
      forall v1,
        M.get x ρ1 = Some v1 ->
        ((x \in Γ2) ->
         exists v2,
           M.get x ρ2 = Some v2 /\
             V i v1 v2).

(* Environment Lemmas *)
Lemma G_subset Γ1 Γ2 {i ρ1 Γ3 ρ2 Γ4}:
  G i Γ1 ρ1 Γ2 ρ2 ->
  Γ3 \subset Γ1 ->
  Γ4 \subset Γ2 ->
  G i Γ3 ρ1 Γ4 ρ2.
Proof. unfold G. fcrush. Qed.

Lemma G_wf_cenv_l {i Γ1 ρ1 Γ2 ρ2}:
  G i Γ1 ρ1 Γ2 ρ2 ->
  wf_cenv ρ1.
Proof. unfold G. fcrush. Qed.

Lemma G_wf_env_r {i Γ1 ρ1 Γ2 ρ2}:
  G i Γ1 ρ1 Γ2 ρ2 ->
  wf_env ρ2.
Proof. unfold G. fcrush. Qed.

Lemma G_get {Γ1 Γ2 i ρ1 ρ2}:
  G i Γ1 ρ1 Γ2 ρ2 ->
  forall x v1,
    (x \in Γ1) ->
    (x \in Γ2) ->
    M.get x ρ1 = Some v1 ->
    exists v2,
      M.get x ρ2 = Some v2 /\
        V i v1 v2.
Proof. unfold G. fcrush. Qed.

Lemma G_get_list {i Γ1 ρ1 Γ2 ρ2} :
  G i Γ1 ρ1 Γ2 ρ2 ->
  forall xs vs1,
    (FromList xs) \subset Γ1 ->
    (FromList xs) \subset Γ2 ->
    get_list xs ρ1 = Some vs1 ->
    exists vs2,
      get_list xs ρ2 = Some vs2 /\
        Forall2 (V i) vs1 vs2.
Proof.
  intros HG xs.
  induction xs; simpl; intros.
  - inv H1; eauto.
  - destruct (ρ1 ! a) eqn:Heq1; try discriminate.
    destruct (get_list xs ρ1) eqn:Heq3; try discriminate.
    inv H1.
    unfold Ensembles.Included, Ensembles.In in *.
    edestruct (G_get HG) as [v2 [Heqv2 HV]]; eauto.
    eapply (H a).
    apply in_eq.
    apply H0.
    apply in_eq.
    edestruct IHxs as [vs2 [Heqvs2 Vvs]]; eauto.
    + intros.
      apply H.
      apply in_cons; auto.
    + intros.
      apply H0.
      apply in_cons; auto.
    + rewrite Heqvs2.
      exists (v2 :: vs2); split; auto.
      rewrite Heqv2; auto.
Qed.

Lemma G_set {i Γ1 ρ1 Γ2 ρ2}:
  G i Γ1 ρ1 Γ2 ρ2 ->
  forall {x v1 v2},
    V i v1 v2 ->
    G i (x |: Γ1) (M.set x v1 ρ1) (x |: Γ2) (M.set x v2 ρ2).
Proof.
  unfold G.
  intro HG.
  pose proof HG as HG'.
  intros.

  destruct HG as [Hwf [Hwfv HG]].
  split.
  eapply wf_cenv_set; eauto.
  eapply V_wf_cval_l; eauto.

  split.
  eapply wf_env_set; eauto.
  eapply V_wf_val_r; eauto.

  intros.
  destruct (M.elt_eq x0 x); subst.
  - repeat rewrite M.gss in *.
    fcrush.
  - rewrite M.gso in *; auto.
    eapply G_get; eauto; fcrush.
Qed.

Lemma G_set_lists {i Γ1 ρ1 Γ2 ρ2}:
  G i Γ1 ρ1 Γ2 ρ2 ->
  forall {xs vs1 vs2 ρ3 ρ4},
    Forall2 (V i) vs1 vs2 ->
    set_lists xs vs1 ρ1 = Some ρ3 ->
    set_lists xs vs2 ρ2 = Some ρ4 ->
    G i (FromList xs :|: Γ1) ρ3 (FromList xs :|: Γ2) ρ4.
Proof.
  intros HG xs.
  induction xs; simpl; intros.
  - destruct vs1; try discriminate.
    destruct vs2; try discriminate.
    inv H0; inv H1.
    eapply G_subset; eauto; normalize_sets;
      rewrite Union_Empty_set_neut_l; eauto;
      apply Included_refl.
  - destruct vs1; try discriminate.
    destruct vs2; try discriminate.
    destruct (set_lists xs vs1 ρ1) eqn:Heq1; try discriminate.
    destruct (set_lists xs vs2 ρ2) eqn:Heq2; try discriminate.
    inv H; inv H0; inv H1.
    eapply G_subset with (Γ1 := (a |: (FromList xs :|: Γ1))) (Γ2 := (a |: (FromList xs :|: Γ2))); eauto;
      try (normalize_sets;
           rewrite Union_assoc;
           apply Included_refl).
    eapply G_set; eauto.
Qed.

(* Monotonicity Lemmas *)
Lemma V_mono_Forall_aux :
  forall i j (V : nat -> clval -> AT.wval -> Prop) vs1 vs2,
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
  induction i using lt_wf_rec; intros.
  destruct v1; destruct v2.
  destruct i; simpl in H0;
    destruct j; simpl; intros;
    rename w into W;
    destruct H0 as [Hwf [Hwfv [Heql [Hex HV]]]]; subst.
  - destruct v; destruct c; fcrush.
  - fcrush.
  - repeat (split; auto).
    destruct c; destruct v; try contradiction.
    + destruct HV.
      fcrush.
    + destruct HV as [Hc [Hlen HV]]; subst.
      fcrush.
  - repeat (split; auto).
    destruct c; destruct v; try contradiction.
    + destruct HV as [Hlen HV]; subst.
      repeat (split; eauto); intros.
      specialize (HV j0 vs1 vs2 ρ3 ρ4).
      rewrite normalize_step in *; try lia.
      apply HV; eauto; lia.
    + destruct HV as [Heqc [Hlen HV]]; subst.
      repeat (split; eauto).
      eapply V_mono_Forall_aux; eauto; lia.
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

Lemma E_mono {W ex ρ1 ρ2 e1 e2} i j:
  E W ex i ρ1 e1 ρ2 e2 ->
  j <= i ->
  E W ex j ρ1 e1 ρ2 e2.
Proof.
  unfold E, R, E', R'.
  intros.
  destruct (H j1 r1) as [j2 [r2 [Hr2 HR]]]; auto; try lia.
  exists j2, r2; split; eauto.
  apply R_mono with (i - j1); try lia; auto.
Qed.

Lemma G_mono {Γ1 Γ2 ρ1 ρ2} i j:
  G i Γ1 ρ1 Γ2 ρ2 ->
  j <= i ->
  G j Γ1 ρ1 Γ2 ρ2.
Proof.
  unfold G.
  intros.
  destruct H as [Hwf [Hwf2 HG]].
  repeat (split; auto); intros.
  edestruct HG as [v2 [Heqv2 HV]]; eauto.
  eexists; repeat (split; eauto).
  eauto using V_mono.
Qed.

(* Constructor values *)
Lemma V_constr W l w t vs1 vs2 i :
  W ! l = Some w ->
  (w \in Exposed -> Forall to_exposed vs1) ->
  Forall2 (V i) vs1 vs2 ->
  V i (CTag W l (CVconstr t vs1)) (AT.Tag w (AT.Vconstr t vs2)).
Proof.
  intros HWl Hex HV.
  pose proof (V_wf_cval_Forall_l HV) as Hwfl.
  pose proof (V_wf_val_Forall_r HV) as Hwfr.
  pose proof (Forall2_length _ _ _ HV) as Hlen.
  assert (Hex2 : w \in Exposed -> Forall exposed vs2).
  { intros Hw. eapply V_exposed_Forall; [exact HV | exact (Hex Hw)]. }
  destruct i as [ | i0]; simpl;
    (split; [ eapply wf_cval_CVconstr; eauto
            | split; [ apply AT.wf_val_Vconstr; auto
                     | split; [ exact HWl
                              | split; [ intros Hw; constructor; auto
                                       | split; [ reflexivity
                                                | split; [ exact Hlen
                                                         | first [ exact I
                                                                 | (eapply V_mono_Forall; [ exact HV | lia ]) ] ] ] ] ] ] ]).
Qed.

Lemma V_constr_inv {i W l t vs v2} :
  V (S i) (CTag W l (CVconstr t vs)) v2 ->
  exists w vs2,
    v2 = AT.Tag w (AT.Vconstr t vs2) /\
    W ! l = Some w /\
    Forall2 (V i) vs vs2.
Proof.
  intros HV.
  destruct v2 as [w2 vv2].
  destruct vv2 as [f2 ρ2 xs2 e2 | t2 vs2]; simpl in HV;
    destruct HV as [Hwfc [Hwfv [Hl [Hex HV]]]]; try contradiction.
  destruct HV as [Heqt [Hlen HVs]]; subst.
  exists w2, vs2.
  split; [ reflexivity | split; [ exact Hl | exact HVs ] ].
Qed.

(* Adding a non-matching clause to a [case] on the target side *)
Lemma bstep_fuel_case_cons_tl ex ρ x w t e cl j r vs w' t' :
  AT.bstep_fuel ex ρ (AT.Ecase x w cl) j r ->
  M.get x ρ = Some (AT.Tag w' (AT.Vconstr t' vs)) ->
  t <> t' ->
  AT.bstep_fuel ex ρ (AT.Ecase x w ((t, e) :: cl)) j r.
Proof.
  intros Hb Hget Hne.
  inversion Hb as [ | e0 c r0 Hs Hex ]; subst.
  - constructor.
  - inversion Hs as [ | | | | | | | x1 w1 cl1 t1 e1 r1 c1 vs1 Hget1 Hfind Hbody ]; subst.
    rewrite Hget in Hget1.
    inversion Hget1; subst.
    apply AT.BStepF_Step; [ | assumption ].
    eapply AT.BStep_case; [ exact Hget | | exact Hbody ].
    apply find_tag_tl; assumption.
Qed.

(* Compatibility Lemmas *)
Definition trans_correct W Γ e1 e2 :=
  forall ex i ρ1 ρ2,
    G i Γ ρ1 (AT.occurs_free e2) ρ2 ->
    E W ex i ρ1 e1 ρ2 e2.

Lemma ret_compat W Γ x :
  (x \in Γ) ->
  trans_correct W Γ (AS.Eret x) (AT.Eret x).
Proof.
  unfold trans_correct, E, E', R, R', Ensembles.Included, Ensembles.In.
  intros; simpl.

  inv H2.
  - exists 0, AT.OOT; split; auto.
  - inv H3.
    edestruct (G_get H0) as [v2 [Heqv2 HV]]; eauto.
    exists (S 0), (AT.Res v2); split; eauto.
    econstructor; eauto.
    destruct ex; auto.
    eapply V_exposed_res; eauto.
    eapply V_mono; eauto; lia.
Qed.

Lemma Vfun_V W Γ1 f l w xs e1 e2  :
  W ! l = Some w ->
  trans_correct W (FromList xs :|: (f |: Γ1)) e1 e2 ->
  forall {i Γ2 ρ1 ρ2},
    wf_cval (CTag W l (CVfun f ρ1 xs e1)) ->
    wf_val (AT.Tag w (AT.Vfun f ρ2 xs e2)) ->
    G i Γ1 ρ1 Γ2 ρ2 ->
    AT.occurs_free e2 \subset (FromList xs :|: (f |: Γ2)) ->
    V i (CTag W l (CVfun f ρ1 xs e1)) (AT.Tag w (AT.Vfun f ρ2 xs e2)).
Proof.
  unfold well_annotated.
  intros HW He i.
  induction i; simpl; intros; auto;
    repeat (split; auto);
    intros; (repeat split; auto).
  apply (He _ (i - (i - j)) ρ3 ρ4); auto.
  eapply G_subset with (Γ2 := (FromList xs :|: (f |: Γ2))); eauto.
  eapply G_set_lists; eauto.
  eapply G_set; eauto.
  + eapply G_mono with (S i); eauto; lia.
  + apply V_mono with i; try lia.
    eapply IHi with (Γ2 := Γ2); eauto.
    apply G_mono with (S i); eauto; lia.
  + apply Included_refl.
Qed.

Lemma fun_compat W Γ e1 e2 k1 k2 f l w xs :
  W ! l = Some w ->
  trans_correct W (FromList xs :|: (f |: Γ)) e1 e2 ->
  trans_correct W (f |: Γ) k1 k2 ->
  trans_correct W Γ (AS.Efun f l xs e1 k1) (AT.Efun f w xs e2 k2).
Proof.
  unfold trans_correct, E, E'.
  intros HWl He Hk.
  intros.
  assert (Hcwf : wf_cenv ρ1) by eauto using G_wf_cenv_l.
  assert (Hwf : wf_env ρ2) by eauto using G_wf_env_r.

  inv H1.
  - exists 0, AT.OOT; split; simpl; eauto.
  - inv H2; invc.
    edestruct (Hk ex (i - 1) (M.set f (CTag W l (CVfun f ρ1 xs e1)) ρ1) (M.set f (AT.Tag w0 (AT.Vfun f ρ2 xs e2)) ρ2)) with (j1 := c) (r1 := r1) as [j2 [r2 [Hk2 Rr]]]; eauto; try lia.
    + eapply G_subset with (Γ2 := (f |: AT.occurs_free (AT.Efun f w0 xs e2 k2))).
      eapply G_set; eauto.
      eapply G_mono with i; eauto; lia.
      * eapply Vfun_V; eauto.
        -- apply G_mono with i; eauto; lia.
        -- apply AT.free_fun_e_subset.
      * apply Included_refl.
      * apply AT.free_fun_k_subset.
    + exists (S j2), r2; split; auto.
      * econstructor; simpl; eauto.
        destruct ex; simpl in *; auto.
        destruct r2; fcrush.
      * eapply R_mono; eauto; lia.
Qed.

Lemma app_compat W Γ xs f l w :
  (W ! l = Some w) ->
  (f \in Γ) ->
  (FromList xs \subset Γ) ->
  trans_correct W Γ (AS.Eapp f l xs) (AT.Eapp f w xs).
Proof.
  unfold trans_correct, E, E'.
  intros HW Hf Hxs.
  intros; simpl.
  assert (Hcwfρ : wf_cenv ρ1) by eauto using G_wf_cenv_l.
  assert (Hwfρ : wf_env ρ2) by eauto using G_wf_env_r.

  inv H1.
  - exists 0, AT.OOT; split; simpl; auto.
  - inv H2; invc.
    edestruct (G_get H f) as [fv2 [Heqfv2 HV]]; eauto.
    destruct i.
    inv H0.
    destruct fv2; simpl in HV; invc;
      destruct HV as [Hcwf [Hwf [Hw [Hex HV]]]]; subst; invc;
      destruct v; try contradiction.
    destruct HV as [Hlen HV].

    edestruct (G_get_list H xs vs) as [vs2 [Heqvs2 Vvs]]; eauto; invc.
    eapply AT.free_app_xs_subset; eauto.

    destruct (set_lists_length3 (M.set v (AT.Tag w (AT.Vfun v t l0 e0)) t) l0 vs2) as [ρ4 Heqρ4].
    unfold clval in *.
    unfold wval in *.
    rewrite <- (Forall2_length _ _ _ Vvs).
    rewrite <- (set_lists_length_eq _ _ _ _ H8); auto.

    assert (HE : E W' (exposedb w) (i - (i - i)) ρ'' e ρ4 e0).
    {
      eapply (HV i vs vs2); eauto.
      intros.
      destruct H13; auto.
      eapply V_exposed_Forall; eauto.
      apply V_mono_Forall with (S i); auto; lia.
    }
    apply (E_mono _ i) in HE; try lia.
    unfold E, E' in HE.
    destruct (HE c r1) as [j2 [r2 [He0 Rr]]]; try lia; auto.
    exists (S j2), r2; split; eauto.
    econstructor; eauto.
    econstructor; eauto.
    intros.
    destruct H13; auto.
    split.
    eapply V_exposed_Forall; eauto.
    eapply R_exposed; eauto.
    destruct ex; auto.
    eapply R_exposed; eauto.
Qed.

Lemma case_nil_compat W Γ x l w :
  W ! l = Some w ->
  (x \in Γ) ->
  trans_correct W Γ (AS.Ecase x l []) (AT.Ecase x w []).
Proof.
  unfold trans_correct, E, E'.
  intros HWl Hx.
  intros; simpl.
  inv H1; fcrush.
Qed.

Lemma case_cons_compat W Γ x l w t e0 e1 cl0 cl1 :
  W ! l = Some w ->
  (x \in Γ) ->
  trans_correct W Γ e0 e1 ->
  trans_correct W Γ (AS.Ecase x l cl0) (AT.Ecase x w cl1) ->
  trans_correct W Γ (AS.Ecase x l ((t, e0) :: cl0)) (AT.Ecase x w ((t, e1) :: cl1)).
Proof.
  intros HWl Hx He Hcl.
  unfold trans_correct, E, E' in *.
  intros ex i ρ1 ρ2 HG j1 r1 Hj1 Hstep.
  inv Hstep.
  - exists 0, AT.OOT; split; simpl; auto.
  - match goal with [H : cbstep _ _ _ _ _ _ |- _] => rename H into Hcb end.
    inversion Hcb as [ | | | | | | | W' x0 l0 l' w0 cl' t0 ee r c0 vs Hget Hfind HWl0 HWl' Hcont ];
      subst.
    assert (Hww : w0 = w) by congruence.
    subst w0.
    destruct i as [ | i0].
    { exfalso; lia. }
    destruct (G_get HG x _ Hx (AT.Free_case1 x w ((t, e1) :: cl1)) Hget) as [v2 [Hget2 HV]].
    destruct (V_constr_inv HV) as [w2 [vs2 [Heq2 [Hl2 HVs]]]].
    subst v2.
    assert (Hww2 : w2 = w) by congruence.
    subst w2.
    inversion Hfind as [ c1 e' l1 | c1 e' l1 c2 e2 Hfind' Hne ]; subst.
    + (* matching clause is the head *)
      assert (HGh : G (S i0) Γ ρ1 (AT.occurs_free e1) ρ2).
      { eapply G_subset with (Γ1 := Γ);
          [ exact HG | apply Included_refl | apply AT.free_case_hd_subset ]. }
      assert (Hlec : c <= S i0) by lia.
      destruct (He ex (S i0) ρ1 ρ2 HGh c _ Hlec Hcont) as [j3 [r3 [He2 HRe]]].
      exists (S j3), r3; split.
      * apply AT.BStepF_Step.
        -- eapply AT.BStep_case; eauto.
        -- destruct ex; auto.
           eapply R_exposed; eauto.
      * eapply (R_mono (S i0 - c)); [ exact HRe | lia ].
    + (* matching clause is in the tail *)
      assert (HGt : G (S i0) Γ ρ1 (AT.occurs_free (AT.Ecase x w cl1)) ρ2).
      { eapply G_subset with (Γ1 := Γ);
          [ exact HG | apply Included_refl | apply AT.free_case_tl_subset ]. }
      assert (Htail : cbstep_fuel W ex ρ1 (AS.Ecase x l cl0) (S c) r1).
      { apply CbstepF_Step.
        - eapply Cbstep_case; eauto.
        - assumption. }
      destruct (Hcl ex (S i0) ρ1 ρ2 HGt (S c) r1 Hj1 Htail) as [j3 [r3 [Hcl2 HRc]]].
      exists j3, r3; split.
      * eapply bstep_fuel_case_cons_tl; [ exact Hcl2 | exact Hget2 | exact Hne ].
      * exact HRc.
Qed.

Lemma proj_compat W Γ k0 k1 x y n l w :
  W ! l = Some w ->
  (y \in Γ) ->
  trans_correct W (x |: Γ) k0 k1 ->
  trans_correct W Γ (AS.Eproj x l n y k0) (AT.Eproj x w n y k1).
Proof.
  intros HWl Hy Hk.
  unfold trans_correct, E, E' in *.
  intros ex i ρ1 ρ2 HG j1 r1 Hj1 Hstep.
  inv Hstep.
  - exists 0, AT.OOT; split; simpl; auto.
  - match goal with [H : cbstep _ _ _ _ _ _ |- _] => rename H into Hcb end.
    inversion Hcb as [ | | | | | | W' x0 l0 l' w0 t0 n0 y0 kk c0 r v vs Hget Hnth HWl0 HWl' Hcont | ];
      subst.
    assert (Hww : w0 = w) by congruence.
    subst w0.
    destruct i as [ | i0].
    { exfalso; lia. }
    destruct (G_get HG y _ Hy (AT.Free_proj1 y x w n k1) Hget) as [v2 [Hget2 HV]].
    destruct (V_constr_inv HV) as [w2 [vs2 [Heq2 [Hl2 HVs]]]].
    subst v2.
    assert (Hww2 : w2 = w) by congruence.
    subst w2.
    destruct (Forall2_nth_error Hnth HVs) as [v' [Hnth2 HVv]].
    assert (HG0 : G i0 Γ ρ1 (AT.occurs_free (AT.Eproj x w n y k1)) ρ2).
    { eapply (G_mono (S i0) i0); [ exact HG | lia ]. }
    assert (HGk : G i0 (x |: Γ) (M.set x v ρ1) (AT.occurs_free k1) (M.set x v' ρ2)).
    { eapply G_subset with (Γ1 := x |: Γ) (Γ2 := x |: AT.occurs_free (AT.Eproj x w n y k1));
        [ exact (G_set HG0 HVv) | apply Included_refl | apply AT.free_proj_k_subset ]. }
    assert (Hlec : c <= i0) by lia.
    destruct (Hk ex i0 _ _ HGk c _ Hlec Hcont) as [j3 [r3 [Hk2 HRk]]].
    exists (S j3), r3; split.
    + apply AT.BStepF_Step.
      * eapply AT.BStep_proj; eauto.
      * destruct ex; auto.
        eapply R_exposed; eauto.
    + eapply (R_mono (i0 - c)); [ exact HRk | lia ].
Qed.

Lemma constr_compat W Γ k0 k1 x t xs l w :
  W ! l = Some w ->
  (FromList xs \subset Γ) ->
  trans_correct W (x |: Γ) k0 k1 ->
  trans_correct W Γ (AS.Econstr x l t xs k0) (AT.Econstr x w t xs k1).
Proof.
  intros HWl Hxs Hk.
  unfold trans_correct, E, E' in *.
  intros ex i ρ1 ρ2 HG j1 r1 Hj1 Hstep.
  inv Hstep.
  - exists 0, AT.OOT; split; simpl; auto.
  - match goal with [H : cbstep _ _ _ _ _ _ |- _] => rename H into Hcb end.
    inversion Hcb as [ | | | | | x0 l0 w0 t0 xs0 kk r vs c0 Hgl HWl0 Hexv Hcont | | ];
      subst.
    assert (Hww : w0 = w) by congruence.
    subst w0.
    destruct (G_get_list HG xs vs Hxs (AT.free_constr_xs_subset x w t xs k1) Hgl)
      as [vs2 [Hgl2 HVs]].
    assert (Hexv2 : w \in Exposed -> Forall exposed vs2).
    { intros Hw. eapply V_exposed_Forall; [ exact HVs | exact (Hexv Hw) ]. }
    assert (HVc : V i (CTag W l (CVconstr t vs)) (AT.Tag w (AT.Vconstr t vs2))).
    { eapply V_constr; eauto. }
    assert (HGk : G i (x |: Γ) (M.set x (CTag W l (CVconstr t vs)) ρ1) (AT.occurs_free k1)
                    (M.set x (AT.Tag w (AT.Vconstr t vs2)) ρ2)).
    { eapply G_subset with (Γ1 := x |: Γ) (Γ2 := x |: AT.occurs_free (AT.Econstr x w t xs k1));
        [ exact (G_set HG HVc) | apply Included_refl | apply AT.free_constr_k_subset ]. }
    assert (Hlec : c <= i) by lia.
    destruct (Hk ex i _ _ HGk c _ Hlec Hcont) as [j3 [r3 [Hk2 HRk]]].
    exists (S j3), r3; split.
    + apply AT.BStepF_Step.
      * eapply AT.BStep_constr; eauto.
      * destruct ex; auto.
        eapply R_exposed; eauto.
    + eapply (R_mono (i - c)); [ exact HRk | lia ].
Qed.

(* [letapp] is an [app] followed by the continuation *)
Lemma letapp_compat W Γ k0 k1 x f xs l w :
  W ! l = Some w ->
  (f \in Γ) ->
  (FromList xs \subset Γ) ->
  trans_correct W (x |: Γ) k0 k1 ->
  trans_correct W Γ (AS.Eletapp x f l xs k0) (AT.Eletapp x f w xs k1).
Proof.
  intros HWl Hf Hxs Hk.
  pose proof (app_compat W Γ xs f l w HWl Hf Hxs) as Ha.
  unfold trans_correct, E, E' in *.
  intros ex i ρ1 ρ2 HG j1 r1 Hj1 Hstep.
  assert (HGa : G i Γ ρ1 (AT.occurs_free (AT.Eapp f w xs)) ρ2).
  { eapply G_subset with (Γ1 := Γ) (Γ2 := AT.occurs_free (AT.Eletapp x f w xs k1));
      [ exact HG | apply Included_refl | apply AT.free_app_letapp ]. }
  inv Hstep.
  - exists 0, AT.OOT; split; simpl; auto.
  - match goal with [H : cbstep _ _ _ _ _ _ |- _] => rename H into Hcb end.
    inversion Hcb as [ | | |
                       W' x0 f0 f' l0 l' w0 xs0 kk ρ' xs' e vs ρ'' c0 c' v r
                         Hgf Hgl Hset HWl0 HWl' Hcal Hcont Hexv
                     | W' x0 f0 f' l0 l' w0 xs0 kk ρ' xs' e vs ρ'' c0
                         Hgf Hgl Hset HWl0 HWl' Hcal Hexvs
                     | | | ];
      subst.
    + (* the callee returns a value *)
      assert (Hww : w0 = w) by congruence.
      subst w0.
      assert (Hexv' : w \in Exposed -> Forall to_exposed vs /\ to_exposed_cres (CRes v)).
      { intros Hw. destruct (Hexv Hw) as [Hvs Hv]. split; auto. }
      assert (Happ : cbstep_fuel W (exposedb w) ρ1 (AS.Eapp f l xs) (S c0) (CRes v)).
      { apply CbstepF_Step.
        - eapply Cbstep_app; eauto.
        - destruct (exposed_reflect w) as [Hw | Hnw].
          + exact (proj2 (Hexv' Hw)).
          + exact I. }
      assert (Hle : S c0 <= i) by lia.
      destruct (Ha (exposedb w) i ρ1 ρ2 HGa (S c0) (CRes v) Hle Happ) as [j2 [r2 [Hr1 HR]]].
      destruct r2 as [ | v2]; unfold R, R' in HR; simpl in HR; try contradiction.
      inversion Hr1 as [ | e2 c2 r2' Hb Hexr2 ]; subst.
      inversion Hb as [ | | f2 f2' w2 xs2 ρ2a xs2' e2' vs2 ρ2'' c2' r2'' Hgf2 Hgl2 Hset2 Hcal2 Hexa
                      | | | | | ];
        subst.
      assert (Hexa' : w \in Exposed -> Forall exposed vs2 /\ exposed v2).
      { intros Hw. destruct (Hexa Hw) as [Hvs Hr]. split; [ exact Hvs | ].
        inversion Hr; subst; auto. }
      assert (HG0 : G (i - S c0) Γ ρ1 (AT.occurs_free (AT.Eletapp x f w xs k1)) ρ2).
      { eapply (G_mono i (i - S c0)); [ exact HG | lia ]. }
      assert (HGk : G (i - S c0) (x |: Γ) (M.set x v ρ1) (AT.occurs_free k1) (M.set x v2 ρ2)).
      { eapply G_subset with (Γ1 := x |: Γ)
                             (Γ2 := x |: AT.occurs_free (AT.Eletapp x f w xs k1));
          [ exact (G_set HG0 HR) | apply Included_refl | apply AT.free_letapp_k_subset ]. }
      assert (Hlec : c' <= i - S c0) by lia.
      destruct (Hk ex (i - S c0) _ _ HGk c' _ Hlec Hcont) as [j3 [r3 [Hk2 HRk]]].
      exists (S (c2 + j3)), r3; split.
      * apply AT.BStepF_Step.
        -- eapply AT.BStep_letapp_Res; eauto.
        -- destruct ex; auto.
           eapply R_exposed; eauto.
      * eapply (R_mono (i - S c0 - c')); [ exact HRk | lia ].
    + (* the callee runs out of fuel *)
      assert (Hww : w0 = w) by congruence.
      subst w0.
      assert (Hexv' : w \in Exposed -> Forall to_exposed vs /\ to_exposed_cres COOT).
      { intros Hw. split; auto. }
      assert (Happ : cbstep_fuel W (exposedb w) ρ1 (AS.Eapp f l xs) (S c) COOT).
      { apply CbstepF_Step.
        - eapply Cbstep_app; eauto.
        - destruct (exposed_reflect w); auto. }
      destruct (Ha (exposedb w) i ρ1 ρ2 HGa (S c) COOT Hj1 Happ) as [j2 [r2 [Hr1 HR]]].
      destruct r2 as [ | v2]; unfold R, R' in HR; simpl in HR; try contradiction.
      inversion Hr1 as [ | e2 c2 r2' Hb Hexr2 ]; subst.
      * exists 0, AT.OOT; split; [ constructor | exact I ].
      * inversion Hb as [ | | f2 f2' w2 xs2 ρ2a xs2' e2' vs2 ρ2'' c2' r2'' Hgf2 Hgl2 Hset2 Hcal2 Hexa
                        | | | | | ];
          subst.
        assert (Hexa' : w \in Exposed -> Forall exposed vs2).
        { intros Hw. exact (proj1 (Hexa Hw)). }
        exists (S c2), AT.OOT; split.
        -- apply AT.BStepF_Step.
           ++ eapply AT.BStep_letapp_OOT; eauto.
           ++ destruct ex; auto.
        -- exact I.
Qed.

(* Fundamental Property *)
Lemma fundamental_property {W Γ e1 e2}:
  trans W Γ e1 e2 -> trans_correct W Γ e1 e2.
Proof.
  intros.
  induction H; intros.
  - eapply ret_compat; eauto.
  - eapply fun_compat; eauto.
  - eapply app_compat; eauto.
  - eapply letapp_compat; eauto.
  - eapply constr_compat; eauto.
  - eapply proj_compat; eauto.
  - eapply case_nil_compat; eauto.
  - eapply case_cons_compat; eauto.
Qed.

(* Top Level *)

Definition E_top' (P : nat -> clval -> AT.wval -> Prop) (i : nat) (ρ1 : cenv) (e1 : cexp) (ρ2 : AT.env) (e2 : AT.exp) : Prop :=
  forall j1 r1,
    j1 <= i ->
    cbstep_top_fuel ρ1 e1 j1 r1 ->
    exists j2 r2,
      AT.bstep_fuel true ρ2 e2 j2 r2 /\
        R' P (i - j1) r1 r2.

Fixpoint V_top (i : nat) (cv : clval) (wv : AT.wval) {struct i} : Prop :=
  wf_cval cv /\
    wf_val wv /\
    exposed wv /\
    match cv, wv with
    | CTAG _ W l1 v1, AT.TAG _ w v2 =>
          W ! l1 = Some w /\
          match v1, v2 with
          | CVconstr c1 vs1, AT.Vconstr c2 vs2 =>
              c1 = c2 /\
                length vs1 = length vs2 /\
                match i with
                | 0 => True
                | S i0 => Forall2 (V_top i0) vs1 vs2
                end

          | CVfun f1 ρ1 xs1 e1, AT.Vfun f2 ρ2 xs2 e2 =>
              length xs1 = length xs2 /\
                match i with
                | 0 => True
                | S i0 =>
                    forall j vs1 vs2 ρ3 ρ4,
                      j <= i0 ->
                      Forall exposed vs2 ->
                      Forall2 (V_top (i0 - (i0 - j))) vs1 vs2 ->
                      set_lists xs1 vs1 (M.set f1 (CTag W l1 (CVfun f1 ρ1 xs1 e1)) ρ1) = Some ρ3 ->
                      set_lists xs2 vs2 (M.set f2 (AT.Tag w (AT.Vfun f2 ρ2 xs2 e2)) ρ2) = Some ρ4 ->
                      E_top' V_top (i0 - (i0 - j)) ρ3 (CEunit W e1) ρ4 e2
                end

          | _, _ => False
          end
    end.

Lemma V_V_top_Forall :
  forall i,
    (forall m : nat,
        m < S i ->
        forall v1 v2,
          exposed v2 ->
          V m v1 v2 <-> V_top m v1 v2) ->
    forall j vs1 vs2,
      j <= i ->
      Forall exposed vs2 ->
      Forall2 (V j) vs1 vs2 <-> Forall2 (V_top j) vs1 vs2.
Proof.
  intros.
  revert vs1 j H0.
  induction H1; simpl; intros.
  - split; intros; inv H1; auto.
  - split; intros; inv H3; constructor; auto;
      solve [ eapply H; try lia; eauto |
              eapply IHForall; eauto ].
Qed.

Lemma V_V_top :
  forall i v1 v2,
    exposed v2 ->
    (V i v1 v2 <-> V_top i v1 v2).
Proof.
  intro i.
  induction i using lt_wf_rec; intros.
  split; intros.
  - destruct i; simpl in *.
    + destruct v1; destruct v2.
      destruct v; destruct c; try firstorder.
    + destruct v1; destruct v2.
      destruct v; destruct c; try firstorder;
        rename w into W.
      * destruct H1 as [Hwf [Hwf2 [HW [Hex [Hlen HV]]]]]; subst.
        repeat (split; eauto); intros.

        assert (HEV : E' V W (exposedb w0) (i - (i - j)) ρ3 e0 ρ4 e).
        {
          eapply HV; eauto.
          eapply V_V_top_Forall; eauto; try lia.
        }
        unfold E_top', E' in *; intros.
        inv H0; invc.
        destruct (exposed_reflect w0); try contradiction.
        edestruct HEV as [j2 [r2 [Hstep HR]]]; eauto.
        eapply cbstep_top_fuel_cbstep_fuel; eauto.

        eexists; eexists; split; eauto.
        unfold R' in *.
        destruct r1; destruct r2; auto.
        eapply H; eauto; try lia.
        eapply AT.bstep_fuel_exposed_inv in Hstep; eauto; fcrush.
      * eapply V_V_top_Forall; fcrush.
  - destruct i; simpl in *;
      destruct H1 as [Hwf [Hwf2 [Hex HV]]].
    + destruct v1; destruct v2.
      destruct v; destruct c; try firstorder; subst; invc.
    + destruct v1; destruct v2.
      destruct v; destruct c; try firstorder; subst; invc.
      * inv Hex.
        rename w into W.
        destruct HV as [HW [Hlen HV]].
        repeat (split; eauto); intros.

        inv H0; invc.
        assert (HEV : E_top' V_top (i - (i - j)) ρ3 (CEunit W e0) ρ4 e).
        {
          eapply (HV _ vs1 vs2); eauto.
          eapply V_V_top_Forall; eauto; try lia.
        }
        unfold E_top', E' in *; intros.
        destruct (exposed_reflect w0); try contradiction.
        edestruct HEV as [j2 [r2 [Hstep HR]]]; eauto.

        eexists; eexists; split; eauto.
        unfold R' in *.
        destruct r1; destruct r2; auto.
        eapply H; eauto; try lia.
        eapply AT.bstep_fuel_exposed_inv in Hstep; eauto; fcrush.
      * inv Hex.
        eapply V_V_top_Forall; eauto.
Qed.

Definition R_top := (R' V_top).

Lemma R_R_top :
  forall i r1 r2,
    exposed_res r2 ->
    (R i r1 r2 <-> R_top i r1 r2).
Proof.
  unfold R, R_top, R'.
  intros.
  split; destruct r1; destruct r2; try contradiction;
    inv H; intros; eauto;
    eapply V_V_top; eauto.
Qed.

Definition E_top := (E_top' V_top).

Lemma E_E_top W i ρ1 ρ2 e1 e2 :
  E W true i ρ1 e1 ρ2 e2 ->
  E_top i ρ1 (CEunit W e1) ρ2 e2.
Proof.
  unfold E, E_top, E', E_top'.
  intros.
  edestruct H as [j2 [r2 [Hcbstep HR]]]; eauto.
  eapply Wa.cbstep_top_fuel_cbstep_fuel; eauto.
  eexists; eexists; split; eauto.
  eapply R_R_top; eauto.
  eapply AT.bstep_fuel_exposed_inv; eauto.
Qed.

(* Top-level Lemmas about [wf_val], [wf_res], and [wf_env] *)
Lemma V_top_wf_cval_l {i v1 v2}:
  V_top i v1 v2 ->
  wf_cval v1.
Proof.
  intros HV.
  destruct i; simpl in *; fcrush.
Qed.

Lemma V_top_wf_cval_Forall_l {i vs1 vs2} :
  Forall2 (V_top i) vs1 vs2 ->
  Forall wf_cval vs1.
Proof.
  intros.
  induction H; auto.
  constructor; auto.
  eapply V_top_wf_cval_l; eauto.
Qed.

Lemma V_top_wf_cres_l {i v1 v2}:
  V_top i v1 v2 ->
  wf_cres (CRes v1).
Proof.
  intros HV.
  constructor.
  eapply V_top_wf_cval_l; eauto.
Qed.

Lemma V_top_exposed_l {i v1 v2}:
  V_top i v1 v2 ->
  to_exposed v1.
Proof.
  intros.
  destruct i; destruct v2;
    simpl in *; fcrush.
Qed.

Lemma V_top_exposed_Forall_l {i vs1 vs2} :
  Forall2 (V_top i) vs1 vs2 ->
  Forall to_exposed vs1.
Proof.
  intros.
  induction H; auto.
  constructor; auto.
  eapply V_top_exposed_l; eauto.
Qed.

Lemma R_top_wf_cres_l {i r1 r2} :
  R_top i r1 r2 ->
  wf_cres r1.
Proof.
  unfold R.
  intros.
  destruct r1; destruct r2; try contradiction; auto.
  constructor.
  eapply V_top_wf_cval_l; eauto.
Qed.

Lemma V_top_wf_val_r {i v1 v2}:
  V_top i v1 v2 ->
  wf_val v2.
Proof.
  intros HV.
  destruct i; simpl in *; fcrush.
Qed.

Lemma V_top_wf_val_Forall_r {i vs1 vs2} :
  Forall2 (V_top i) vs1 vs2 ->
  Forall wf_val vs2.
Proof.
  intros.
  induction H; auto.
  constructor; auto.
  eapply V_top_wf_val_r; eauto.
Qed.

Lemma V_top_wf_res_r {i v1 v2}:
  V_top i v1 v2 ->
  wf_res (Res v2).
Proof.
  intros HV.
  constructor.
  eapply V_top_wf_val_r; eauto.
Qed.

Lemma V_top_exposed_r {i v1 v2}:
  V_top i v1 v2 ->
  exposed v2.
Proof.
  intros.
  destruct i; destruct v2;
    simpl in *; fcrush.
Qed.

Lemma V_top_exposed_Forall_r {i vs1 vs2} :
  Forall2 (V_top i) vs1 vs2 ->
  Forall exposed vs2.
Proof.
  intros.
  induction H; auto.
  constructor; auto.
  eapply V_top_exposed_r; eauto.
Qed.

Lemma R_top_wf_res_l {i r1 r2} :
  R_top i r1 r2 ->
  wf_res r2.
Proof.
  unfold R.
  intros.
  destruct r1; destruct r2; try contradiction; auto.
  constructor.
  eapply V_top_wf_val_r; eauto.
Qed.

(* Top-level Inversion Lemmas *)
Lemma R_top_res_inv_l i v1 r2 :
  R_top i (CRes v1) r2 ->
  exists v2, r2 = AT.Res v2 /\ V_top i v1 v2.
Proof.
  intros.
  destruct r2; simpl in *; try contradiction.
  eexists; split; eauto.
Qed.

Lemma R_top_res_inv_l_V v1 r2 :
  (forall k, R_top k (CRes v1) r2) ->
  exists v2, r2 = AT.Res v2 /\ (forall k, V_top k v1 v2).
Proof. intros. hauto. Qed.

Definition G_top i Γ1 ρ1 ρ2 :=
  wf_cenv ρ1 /\
    wf_env ρ2 /\
    forall x,
      (x \in Γ1) ->
      exists v1 v2,
        M.get x ρ1 = Some v1 /\
          M.get x ρ2 = Some v2 /\
          exposed v2 /\
          V_top i v1 v2.

Lemma G_top_wf_cenv_l i Γ1 ρ1 ρ2 :
  G_top i Γ1 ρ1 ρ2 ->
  wf_cenv ρ1.
Proof. unfold G_top. intros; tauto. Qed.

Lemma G_top_wf_env_r i Γ1 ρ1 ρ2 :
  G_top i Γ1 ρ1 ρ2 ->
  wf_env ρ2.
Proof. unfold G_top. intros; tauto. Qed.

Lemma G_top_subset i Γ1 ρ1 Γ2 ρ2 :
  G_top i Γ1 ρ1 ρ2 ->
  Γ2 \subset Γ1 ->
  G_top i Γ2 ρ1 ρ2.
Proof.
  unfold G_top.
  intros.
  destruct H as [Hwf [Href HG]].
  repeat (split; auto).
Qed.

(* G_top is stronger than G *)
Lemma G_top_G :
  forall {i Γ1 Γ2 ρ1 ρ2},
    G_top i Γ1 ρ1 ρ2 ->
    G i Γ1 ρ1 Γ2 ρ2.
Proof.
  unfold G_top, G.
  intros.
  destruct H as [Hwf [Href HG]].
  unfold Ensembles.Included, Ensembles.In, Dom_map in *.
  repeat (split; auto); intros.
  edestruct HG as [v1' [v2 [Heqv1 [Heqv2 [Hex HV]]]]]; eauto; invc.
  eexists; split; eauto.
  eapply V_V_top; eauto.
Qed.

Lemma G_G_top i Γ1 ρ1 Γ2 ρ2 :
  G i Γ1 ρ1 Γ2 ρ2 ->
  Γ2 \subset Γ1 ->
  G_top i Γ1 ρ1 ρ2.
Proof.
  unfold G, G_top.
  intros.
  destruct H as [Hwf1 [Hwf2 HG]].
  repeat (split; auto); intros.
Abort.

(* Top-level Monotonicity Lemmas *)
Lemma V_top_mono i :
  forall {j v1 v2},
    V_top i v1 v2 ->
    j <= i ->
    V_top j v1 v2.
Proof.
  induction i using lt_wf_rec; intros.
  destruct v1; destruct v2.
  destruct i; simpl in H0;
    destruct j; simpl; intros;
    destruct H0 as [Hv1 [Hv2 [Hex [Hw HV]]]]; subst.
  - repeat (split; auto).
  - inv H1.
  - repeat (split; auto).
    destruct c; destruct v; fcrush.
  - repeat (split; auto).
    destruct c; destruct v; try contradiction.
    + destruct HV as [Hlen HV]; subst.
      repeat split; auto; intros.
      inv Hex.
      specialize (HV j0 vs1 vs2 ρ3 ρ4).
      rewrite normalize_step in *; try lia.
      apply HV; eauto; lia.
    + destruct HV as [Heqc [Hlen HV]]; subst.
      repeat split; auto.
      eapply V_mono_Forall_aux; eauto; lia.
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
  destruct (H j1 r1) as [j2 [r2 [Hr2 HR]]]; auto; try lia.
  exists j2, r2; split; eauto.
  apply R_top_mono with (i - j1); try lia; auto.
Qed.

Lemma G_top_mono {Γ1 ρ1 ρ2} i j:
  G_top i Γ1 ρ1 ρ2 ->
  j <= i ->
  G_top j Γ1 ρ1 ρ2.
Proof.
  unfold G_top.
  intros.
  destruct H as [Hwf1 [Hwf2 HG]].
  repeat (split; auto); intros.
  edestruct HG as [v1 [v2 [Heqv1 [Heqv2 [Hex HV]]]]]; eauto.
  eexists; eexists; repeat (split; eauto).
  apply V_top_mono with i; eauto.
Qed.

(* Top-level Environment Lemmas *)
Lemma G_top_get {Γ1 i ρ1 ρ2}:
  G_top i Γ1 ρ1 ρ2 ->
  forall x v1,
    (x \in Γ1) ->
    M.get x ρ1 = Some v1 ->
    exists v2,
      M.get x ρ2 = Some v2 /\
        V_top i v1 v2.
Proof.
  unfold G.
  intros.
  destruct H as [Hwf [Href HG]].
  edestruct HG as [v1' [v2 [Heqv1 [Heqv2 HV]]]]; eauto; invc.
  fcrush.
Qed.

Lemma G_top_get_list {i Γ1 ρ1 ρ2} :
  G_top i Γ1 ρ1 ρ2 ->
  forall xs vs1,
    (FromList xs) \subset Γ1 ->
    get_list xs ρ1 = Some vs1 ->
    exists vs2,
      get_list xs ρ2 = Some vs2 /\
        Forall2 (V_top i) vs1 vs2.
Proof.
  intros HG xs.
  induction xs; simpl; intros.
  - fcrush.
  - destruct (ρ1 ! a) eqn:Heq1; try discriminate.
    destruct (get_list xs ρ1) eqn:Heq3; try discriminate.
    inv H0.
    unfold Ensembles.Included, Ensembles.In in *.
    edestruct (G_top_get HG) as [v2 [Heqv2 HV]]; eauto.
    eapply (H a); fcrush.
    edestruct IHxs as [vs2 [Heqvs2 Vvs]]; eauto; fcrush.
Qed.

Lemma G_top_set {i Γ1 ρ1 ρ2}:
  G_top i Γ1 ρ1 ρ2 ->
  forall {x v1 v2},
    V_top i v1 v2 ->
    G_top i (x |: Γ1) (M.set x v1 ρ1) (M.set x v2 ρ2).
Proof.
  unfold G.
  intro HG.
  pose proof HG as HG'.
  intros.

  destruct HG as [Hwf1 [Hwf2 HG]].
  split.
  eapply wf_cenv_set; eauto.
  eapply V_top_wf_cval_l; eauto.

  split.
  eapply wf_env_set; eauto.
  eapply V_top_wf_val_r; eauto.

  intros.
  destruct (M.elt_eq x0 x); subst.
  - repeat rewrite M.gss.
    eexists; eexists; repeat split; eauto.
    eapply V_top_exposed_r; eauto.
  - repeat (rewrite M.gso; auto).
    assert (x0 \in Γ1) by fcrush.
    edestruct (HG x0) as [v1' [v2' [Heqv1' [Heqv2' HV]]]]; eauto.
Qed.

Lemma G_top_set_lists {i Γ1 ρ1 ρ2}:
  G_top i Γ1 ρ1 ρ2 ->
  forall {xs vs1 vs2 ρ3 ρ4},
    Forall2 (V_top i) vs1 vs2 ->
    set_lists xs vs1 ρ1 = Some ρ3 ->
    set_lists xs vs2 ρ2 = Some ρ4 ->
    G_top i (FromList xs :|: Γ1) ρ3 ρ4.
Proof.
  intros HG xs.
  induction xs; simpl; intros.
  - destruct vs1; try discriminate.
    destruct vs2; try discriminate.
    inv H0; inv H1.
    eapply G_top_subset; eauto; normalize_sets;
      rewrite Union_Empty_set_neut_l; eauto;
      apply Included_refl.
  - destruct vs1; try discriminate.
    destruct vs2; try discriminate.
    destruct (set_lists xs vs1 ρ1) eqn:Heq1; try discriminate.
    destruct (set_lists xs vs2 ρ2) eqn:Heq2; try discriminate.
    inv H; inv H0; inv H1.
    eapply G_top_subset with (Γ1 := (a |: (FromList xs :|: Γ1))); eauto;
      try (normalize_sets;
           rewrite Union_assoc;
           apply Included_refl).
    eapply G_top_set; eauto.
Qed.

Definition trans_correct_top etop etop' :=
  AT.occurs_free etop' \subset Wa.occurs_free_top etop /\
  forall i ρ1 ρ2,
    G_top i (Wa.occurs_free_top etop) ρ1 ρ2 ->
    E_top i ρ1 etop ρ2 etop'.

Lemma trans_correct_top_subset e1 e2 :
  trans_correct_top e1 e2 ->
  AT.occurs_free e2 \subset Wa.occurs_free_top e1.
Proof. unfold trans_correct_top. fcrush. Qed.

Lemma trans_correct_trans_correct_top W e1 e2 :
  AT.occurs_free e2 \subset AS.occurs_free e1 ->
  trans_correct W (AS.occurs_free e1) e1 e2 ->
  trans_correct_top (Wa.CEunit W e1) e2.
Proof.
  unfold trans_correct, trans_correct_top.
  intros.
  split.
  - eapply Included_trans; eauto.
    eapply Wa.occurs_free_top_cexp; eauto.
  - intros.
    eapply E_E_top; eauto.
    eapply H0; eauto.
    eapply G_top_G; eauto.
    eapply G_top_subset; eauto.
    eapply Wa.occurs_free_top_cexp; eauto.
Qed.

Theorem top W etop etop':
  trans W (AS.occurs_free etop) etop etop' ->
  trans_correct_top (Wa.CEunit W etop) etop'.
Proof.
  intros H; intros.
  eauto using fundamental_property, trans_correct_trans_correct_top, trans_exp_inv.
Qed.

(* Adequacy *)
Theorem adequacy e1 e2 :
  trans_correct_top e1 e2 ->
  forall ρ1 ρ2,
    (forall k, G_top k (Wa.occurs_free_top e1) ρ1 ρ2) ->
    forall j1 r1,
      cbstep_top_fuel ρ1 e1 j1 r1 ->
      exists j2 r2,
        AT.bstep_fuel true ρ2 e2 j2 r2 /\
          (forall k, R_top k r1 r2).
Proof.
  intros [HS HT] ρ1 ρ2 HG j1 r1 Hstep.

  (* the run of the target, from the relation at index `j1` *)
  assert (HE : E_top j1 ρ1 e1 ρ2 e2) by (eapply HT; eauto).
  destruct (HE j1 r1 ltac:(lia) Hstep) as [j2 [r2 [Hstep2 HR]]].
  exists j2, r2; split; [exact Hstep2 |].

  (* the results are related at every index `k`, from the relation at
     index `j1 + k` and the determinism of the target *)
  intros k.
  assert (HE' : E_top (j1 + k) ρ1 e1 ρ2 e2) by (eapply HT; eauto).
  destruct (HE' j1 r1 ltac:(lia) Hstep) as [j2' [r2' [Hstep2' HR']]].
  unfold R_top.
  destruct r1 as [| v1], r2 as [| v2], r2' as [| v2'];
    cbn in HR, HR' |- *; try contradiction; auto.
  replace (j1 + k - j1) with k in HR' by lia.
  destruct (AT.bstep_fuel_deterministic v2 v2' Hstep2 Hstep2' eq_refl eq_refl) as [-> _].
  exact HR'.
Qed.

Section BehaviorRefinement.

  (* Behavioral Refinement *)
  Inductive val_ref : Wa.clval -> AT.wval -> Prop :=
  | Ref_TAG :
    forall l W w v1 v2,
      W ! l = Some w ->
      (w \in Exposed) ->
      val_ref' v1 v2 ->
      val_ref (Wa.CTag W l v1) (AT.Tag w v2)

  with val_ref' : Wa.cval -> AT.val -> Prop :=
  | Ref_Vfun :
    forall f1 ρ1 xs1 e1 f2 ρ2 xs2 e2,
      val_ref' (Wa.CVfun f1 ρ1 xs1 e1) (AT.Vfun f2 ρ2 xs2 e2)

  | Ref_Vconstr_nil :
    forall c,
      val_ref' (Wa.CVconstr c []) (AT.Vconstr c [])

  | Ref_Vconstr_cons :
    forall c v1 v2 vs1 vs2,
      val_ref v1 v2 ->
      val_ref' (Wa.CVconstr c vs1) (AT.Vconstr c vs2) ->
      val_ref' (Wa.CVconstr c (v1 :: vs1)) (AT.Vconstr c (v2 :: vs2)).

  Hint Constructors val_ref : core.
  Hint Constructors val_ref' : core.

  Scheme val_ref_mut := Induction for val_ref Sort Prop
  with val_ref'_mut := Induction for val_ref' Sort Prop.

  Lemma val_ref_Vconstr c l W w vs1 vs2 :
    W ! l = Some w ->
    w \in Exposed ->
    Forall2 val_ref vs1 vs2 ->
    val_ref (Wa.CTag W l (Wa.CVconstr c vs1)) (AT.Tag w (AT.Vconstr c vs2)).
  Proof.
    intros Hl Hw Hvs.
    apply Ref_TAG; [exact Hl | exact Hw |].
    induction Hvs as [| v1 v2 vs1' vs2' Hv Hvs' IHvs'].
    - apply Ref_Vconstr_nil.
    - apply Ref_Vconstr_cons; assumption.
  Qed.

  Lemma exposed_Tag_inv {w v} :
    exposed (AT.Tag w v) ->
    w \in Exposed.
  Proof.
    intros Hex.
    inversion Hex as [w' f ρ xs e Hw' | w' c vs Hw' Hvs]; subst; assumption.
  Qed.

  Lemma V_top_val_ref_aux {v1 v2} :
    Wa.wf_cval v1 ->
    (forall i, V_top i v1 v2) ->
    val_ref v1 v2.
  Proof.
    intros Hwf HV.
    revert v2 HV.
    induction Hwf as [W l w v Hl Hto Hwf' IHwf'
                     | f ρ xs e Hρ IHρ
                     | c
                     | c v vs Hv IHv Hvs IHvs
                     | ρ Hρ IHρ]
      using Wa.wf_cval_mut
      with (P0 := fun cv _ =>
                    forall c vs1,
                      cv = Wa.CVconstr c vs1 ->
                      forall vs2,
                        (forall i, Forall2 (V_top i) vs1 vs2) ->
                        Forall2 val_ref vs1 vs2)
           (P1 := fun _ _ => True).
    - (* WF_TAG *)
      intros v2 HV.
      destruct v2 as [w' v2'].
      pose proof (HV 0) as HV0; simpl in HV0.
      destruct HV0 as [_ [_ [Hex [Hl' HV0]]]].
      pose proof (exposed_Tag_inv Hex) as Hw'.
      destruct v as [f1 ρ1 xs1 e1 | c1 vs1];
        destruct v2' as [f2 ρ2 xs2 e2 | c2 vs2];
        simpl in HV0; try contradiction.
      + apply Ref_TAG; [exact Hl' | exact Hw' | apply Ref_Vfun].
      + destruct HV0 as [<- _].
        apply val_ref_Vconstr; [exact Hl' | exact Hw' |].
        apply (IHwf' c1 vs1 eq_refl).
        intros i.
        specialize (HV (S i)); simpl in HV.
        destruct HV as [_ [_ [_ [_ [_ [_ HVs]]]]]].
        exact HVs.
    - (* WF_CVfun *)
      intros c vs1 Heq.
      discriminate Heq.
    - (* WF_CVconstr_nil *)
      intros c' vs1 Heq vs2 HVs.
      injection Heq as <- <-.
      destruct vs2 as [| v2 vs2'].
      + constructor.
      + pose proof (HVs 0) as Hlen.
        apply Forall2_length in Hlen.
        discriminate Hlen.
    - (* WF_CVconstr *)
      intros c' vs1 Heq vs2 HVs.
      injection Heq as <- <-.
      destruct vs2 as [| v2 vs2'].
      + pose proof (HVs 0) as Hlen.
        apply Forall2_length in Hlen.
        discriminate Hlen.
      + apply Forall2_cons.
        * apply IHv.
          intros i.
          pose proof (HVs i) as HVi.
          inversion HVi as [| x y l l' Hxy Hll]; subst.
          exact Hxy.
        * apply (IHvs c vs eq_refl).
          intros i.
          pose proof (HVs i) as HVi.
          inversion HVi as [| x y l l' Hxy Hll]; subst.
          exact Hll.
    - (* WF_cenv *)
      exact I.
  Qed.

  Theorem V_top_val_ref {v1 v2} :
    (forall i, V_top i v1 v2) ->
    val_ref v1 v2.
  Proof.
    intros H.
    eapply V_top_val_ref_aux; eauto.
    specialize (H 0).
    eapply V_wf_cval_l; eauto.
    eapply V_V_top; eauto.
    eapply V_top_exposed_r; eauto.
  Qed.

End BehaviorRefinement.

(* Linking Preservation *)

Lemma preserves_linking f w x e1 e2 e1' e2' :
  (w \in Exposed) ->
  f <> x ->
  ~ (f \in Wa.occurs_free_top e1) ->
  ~ (f \in Wa.occurs_free_top e2) ->
  trans_correct_top e1 e1' ->
  trans_correct_top e2 e2' ->
  trans_correct_top (Wa.clink x e1 e2) (AT.link f w x e1' e2').
Proof.
  unfold Wa.clink, AT.link.
  intros Hw Hfx Hf1 Hf2 Htr1 Htr2.
  unfold trans_correct_top in *.
  destruct Htr1 as [HFV1 HE1].
  destruct Htr2 as [HFV2 HE2].
  split; intros.
  unfold Ensembles.Included, Ensembles.In in *.
  sauto lq: on.

  unfold E_top, E_top' in *; intros.
  inv H1.
  fcrush.

  inv H7.
  2 : { fcrush. }

  rename H into HG.
  rename H6 into Hstep_e1.
  rename H8 into Hstep_e2.
  pose proof HG as HG'.
  destruct HG' as [Hwfρ1 [Hwfρ2 HGfn]].

  set (clos := AT.Tag w (AT.Vfun f ρ2 [] e1')).
  assert (Hwfclos : wf_val clos).
  { subst clos. constructor; auto. }
  assert (Hwfρ2' : wf_env (M.set f clos ρ2)) by (apply wf_env_set; auto).

  assert (HG1 : G_top i (Wa.occurs_free_top e1) ρ1
                        (M.set f clos ρ2)).
  { unfold G_top; repeat (split; auto).
    - intros y Hy.
      edestruct (HGfn y) as [v1y [v2y [Hρ1y [Hρ2y [Hexv2y HVy]]]]];
        [apply Free_clink1; auto|].
      exists v1y, v2y; repeat (split; auto).
      rewrite M.gso; auto. intro Heq; subst y; contradiction. }

  edestruct (HE1 i ρ1 (M.set f clos ρ2) HG1 i1 (CRes (CTag W l v)))
    as [j_e1 [r1' [Hb_e1 HR_e1]]]; [lia|auto|].
  destruct r1' as [|v']; simpl in HR_e1; [contradiction|].

  assert (Hwfv : wf_cval (CTag W l v)).
  { assert (Hwfres : wf_cres (CRes (CTag W l v)))
      by (eapply Wa.cbstep_top_fuel_wf_cres; eauto).
    inv Hwfres; auto. }

  (* G_top for stepping e2 *)
  assert (HG2 : G_top (i - S i1) (Wa.occurs_free_top e2) (M.set x (CTag W l v) ρ1)
                     (M.set x v' (M.set f clos ρ2))).
  { unfold G_top.
    split.
    apply wf_cenv_set; auto.

    split.
    apply wf_env_set; auto.
    eapply V_top_wf_val_r; eauto.

    intros y Hy.
    destruct (M.elt_eq y x); subst.
    + exists (CTag W l v), v'.
        rewrite !M.gss; repeat (split; auto).
        * eapply V_top_exposed_r; eauto.
        * eapply V_top_mono; eauto; lia.
      + assert (Hyf : y <> f) by (intro; subst; contradiction).
        edestruct (HGfn y) as [v1y [v2y [Hρ1y [Hρ2y [Hexv2y HVy]]]]];
          [apply Free_clink2; auto|].
        exists v1y, v2y; repeat (split; auto).
        * rewrite M.gso; auto.
        * rewrite M.gso; auto. rewrite M.gso; auto.
        * eapply V_top_mono; eauto; lia. }

  edestruct (HE2 (i - S i1) (M.set x (CTag W l v) ρ1)
                 (M.set x v' (M.set f clos ρ2)) HG2 i2 r1)
    as [j_e2 [r2 [Hb_e2 HR_e2]]]; [lia|auto|].

  assert (Hexbw : exposedb w = true)
    by (destruct (exposed_reflect w); auto; contradiction).

  assert (Hexr2 : exposed_res r2).
  { unfold R' in HR_e2.
     destruct r1; destruct r2; try contradiction; constructor.
     eapply V_top_exposed_r; eauto.  }

  exists (S (S (j_e1 + j_e2))), r2.
  split.
  - apply BStepF_Step; [|auto].
    eapply BStep_fun.
    apply BStepF_Step; [|auto].
    eapply BStep_letapp_Res with (vs := []) (ρ'' := M.set f clos ρ2).
    + rewrite M.gss; subst clos; reflexivity.
    + reflexivity.
    + reflexivity.
    + rewrite Hexbw; eauto.
    + intros _; split; [constructor|].
      eapply V_top_exposed_r; eauto.
    + auto.
  - eapply R_top_mono; eauto; lia.
Qed.
