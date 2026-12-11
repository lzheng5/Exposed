From Coq Require Import ZArith.ZArith Sets.Ensembles Lists.List.
From CertiCoq.Libraries Require Import maps_util.
From CertiCoq.LambdaANF Require Import Ensembles_util map_util tactics.
Require Import Lia.

Tactic Notation "intross" ident_list(xs) :=
  intros xs; intros.

(* The generalized version that reqduires both arguments *)
Ltac rewrite_by t T :=
  let H := fresh "Hrewrite" in
  assert (H : t) by T;
  rewrite H in *;
  clear H.

(* The standard version that defaults to lia *)
Ltac rewrite_math t :=
  rewrite_by t lia.

Ltac invc :=
  repeat match goal with
  (* 1. Rewrite between different names for the same term *)
  | H1 : ?f = ?C ?x,
    H2 : ?f = ?C ?y |- _ =>
      rewrite H1 in H2; inversion H2; clear H2; subst

  (* 2. Enhanced: Invert any equality of the same constructor (any arity) *)
  | H : ?lhs = ?rhs |- _ =>
      (* Check if both sides are applications of the same constructor *)
      first [
        injection H as ?; subst; clear H
        | discriminate H (* Handle different constructors *)
      ]
  end.

Lemma normalize_step : forall i j, j <= i -> i - (i - j) = j.
Proof. intros; lia. Qed.

Lemma Forall2_nth_error {A B P i vs vs'} {v : A}:
  nth_error vs i = Some v ->
  Forall2 P vs vs' ->
  exists (v' : B),
    nth_error vs' i = Some v' /\
    P v v'.
Proof.
  intros.
  revert i v H.
  induction H0; simpl; intros.
  - apply nth_error_In in H.
    inv H.
  - destruct i; simpl in *; eauto.
    inv H1.
    eexists; split; eauto.
Qed.

Lemma Forall_nth_error {A P i vs} {v : A}:
  nth_error vs i = Some v ->
  Forall P vs ->
  P v.
Proof.
  intros.
  revert i v H.
  induction H0; simpl; intros.
  - apply nth_error_In in H.
    inv H.
  - destruct i; simpl in *; eauto.
    inv H1; auto.
Qed.

Lemma Forall_monotonic {A} (R R' : A -> Prop) (l : list A):
  (forall x, R x -> R' x) ->
  Forall R l ->
  Forall R' l.
Proof.
  intros H.
  induction l as [| x xs IHxs ]; intros Hall.
  - inv Hall; eauto.
  - inv Hall. constructor; eauto.
Qed.

Lemma Disjoint_FromList_cons_l {A} : forall {xs a S},
  Disjoint A (FromList (a :: xs)) S ->
  Disjoint A (FromList xs) S.
Proof.
  intros.
  inv H; constructor; intros x Hc.
  apply (H0 x).
  unfold Ensembles.In, FromList in *.
  inv Hc.
  constructor; auto.
  unfold Ensembles.In.
  apply in_cons; auto.
Qed.

Lemma Disjoint_FromList_cons_inv {A} :
  forall {xs a S},
    Disjoint A (FromList (a :: xs)) S ->
    (~ a \in S) /\ Disjoint A (FromList xs) S.
Proof.
  intros; split.
  - intro Hc.
    inv H.
    apply (H0 a).
    constructor; auto.
    apply in_eq.
  - eapply Disjoint_FromList_cons_l; eauto.
Qed.

Lemma Disjoint_FromList_cons_r {A} : forall {xs a S},
  ~ (In a xs) ->
  Disjoint A (FromList xs) S ->
  Disjoint A (FromList xs) (a |: S).
Proof.
  intros.
  inv H0; constructor; intros x Hc.
  inv Hc.
  inv H2.
  - inv H3.
    unfold Ensembles.In, FromList in *.
    contradiction.
  - apply (H1 x).
    constructor; unfold Ensembles.In, FromList in *; auto.
Qed.

Lemma not_In_cons_Union {A a xs Γ} {x : A}:
  (x \in (FromList (a :: xs) :|: Γ)) ->
  a <> x ->
  (x \in (FromList xs :|: Γ)).
Proof.
  intros.
  inv H.
  - inv H1; try contradiction.
    apply Union_introl; auto.
  - apply Union_intror; auto.
Qed.


Lemma set_lists_In {A} :
  forall {xs vs x ρ ρ'},
    In x xs ->
    @set_lists A xs vs ρ = Some ρ' ->
    exists v, In v vs /\ M.get x ρ' = Some v.
Proof.
  intros xs.
  induction xs; simpl; intros; try contradiction.
  destruct vs; try discriminate.
  destruct (set_lists xs vs ρ) eqn:Heq1; try discriminate.
  inv H0.
  inv H; subst.
  - rewrite M.gss in *; auto.
    eexists; split; eauto.
    apply in_eq.
  - edestruct IHxs as [v [Hin Heqv]]; eauto.
    destruct (M.elt_eq a x); subst.
    + rewrite M.gss in *; auto.
      eexists; split; eauto.
      apply in_eq.
    + rewrite M.gso in *; auto.
      eexists; split; eauto.
      apply in_cons; auto.
Qed.

Lemma set_lists_In2 {A} :
  forall {xs vs x ρ1 ρ2 ρ3 ρ4},
    In x xs ->
    @set_lists A xs vs ρ1 = Some ρ2 ->
    @set_lists A xs vs ρ3 = Some ρ4 ->
    exists v, In v vs /\ M.get x ρ2 = Some v /\ M.get x ρ4 = Some v.
Proof.
  intros xs.
  induction xs; simpl; intros; try contradiction.
  destruct vs; try discriminate.
  destruct (set_lists xs vs ρ1) eqn:Heq1; try discriminate.
  destruct (set_lists xs vs ρ3) eqn:Heq2; try discriminate.
  inv H0; inv H1.
  inv H; subst.
  - rewrite M.gss in *; auto.
    rewrite M.gss in *; auto.
    eexists; repeat (split; eauto).
    apply in_eq.
  - edestruct IHxs with (ρ2 := t) (ρ4 := t0) as [v [Hin [Heqv1 Heqv2]]]; eauto.
    destruct (M.elt_eq a x); subst.
    + rewrite M.gss in *; auto.
      rewrite M.gss in *; auto.
      eexists; repeat (split; eauto).
      apply in_eq.
    + rewrite M.gso in *; auto.
      rewrite M.gso in *; auto.
      eexists; repeat (split; eauto).
      apply in_cons; auto.
Qed.

Lemma get_set_eq {A} x ρ (v : A) :
  M.get x ρ = Some v ->
  M.set x v ρ = ρ.
Proof.
  intros.
  apply M.extensionality; intros.
  destruct (M.elt_eq x i); subst.
  - rewrite M.gss; auto.
  - rewrite M.gso; auto.
Qed.

Lemma set_set {A} x y {v : A} {u : A} {ρ} :
  x <> y ->
  M.set x v (M.set y u ρ) = M.set y u (M.set x v ρ).
Proof.
  intros.
  apply M.extensionality.
  intros.
  destruct (var_dec x i); subst.
  - rewrite M.gss; auto.
    destruct (var_dec y i); subst;
      try contradiction.
    rewrite M.gso; auto.
    rewrite M.gss; auto.
  - rewrite M.gso; auto.
    destruct (var_dec y i); subst.
    + repeat rewrite M.gss; auto.
    + repeat (rewrite M.gso; auto).
Qed.

Lemma set_set_eq {A} x {v : A} {u : A} {ρ} :
  M.set x v (M.set x u ρ) = M.set x v ρ.
Proof.
  apply M.extensionality.
  intros.
  destruct (var_dec x i); subst.
  - repeat rewrite M.gss; auto.
  - repeat (rewrite M.gso; auto).
Qed.

Lemma set_lists_set {A} :
  forall {xs vs} x v {ρ1 ρ2},
    ~ In x xs ->
    @set_lists A xs vs ρ1 = Some ρ2 ->
    set_lists xs vs (M.set x v ρ1) = Some (M.set x v ρ2).
Proof.
  intro xs.
  induction xs; simpl; intros;
    destruct vs; try discriminate.
  - inv H0; auto.
  - destruct (set_lists xs vs ρ1) eqn:Heq1; try discriminate.
    inv H0.
    assert (~ In x xs) by (intros Hc; apply H; right; auto).
    assert (a <> x) by (intros Hc; apply H; left; auto).
    erewrite IHxs; eauto.
    f_equal.
    eapply set_set; eauto.
Qed.

Lemma set_lists_set_inv {A} :
  forall {xs vs x v ρ1 ρ2},
    @set_lists A xs vs (M.set x v ρ1) = Some ρ2 ->
    ~ In x xs ->
    exists ρ3,
      @set_lists A xs vs ρ1 = Some ρ3 /\
      ρ2 = (M.set x v ρ3).
Proof.
  intros xs.
  induction xs; simpl; intros.
  - destruct vs; try discriminate.
    inv H.
    eexists; split; eauto.
  - destruct vs; try discriminate.
    destruct (set_lists xs vs (M.set x v ρ1)) eqn:Heq; try discriminate.
    inv H.
    edestruct IHxs as [ρ3 [Heqr3 Heqr2]]; eauto; subst.
    rewrite Heqr3.
    eexists; split; eauto.
    rewrite set_set; auto.
Qed.

Lemma FromList_cons_assoc {A} {x : A} l Γ:
  FromList (x :: l) :|: Γ \subset x |: (FromList l :|: Γ).
Proof.
  unfold Ensembles.Included, Ensembles.In, FromList.
  intros.
  inv H.
  + inv H0.
    apply Union_introl; auto.
    apply Union_intror; auto.
  + apply Union_intror.
    apply Union_intror; auto.
Qed.

Lemma NoDup_list_norepet:
  forall {A} (l:list A), NoDup l <-> Coqlib.list_norepet l.
Proof.
  intros.
  induction l; split; intro; auto.
  constructor. constructor.
  inv H; constructor; eauto.
  apply  IHl. auto.
  inv H; constructor; auto.
  apply IHl. auto.
Qed.

Lemma keys_NoDup {A} (m : M.t A) :
  NoDup (List.map fst (M.elements m)).
Proof.
  apply NoDup_list_norepet.
  apply M.elements_keys_norepet.
Qed.

Lemma Setminus_Included_Union_l {A} {s1 : Ensemble A} {s2 s3} :
  Decidable s2 ->
  s1 \\ s2 \subset s3 ->
  s1 \subset (s2 :|: s3).
Proof.
  intros.
  unfold Ensembles.Included, Ensembles.In, Ensembles.Setminus in *.
  intros.
  inv X.
  destruct (Dec x).
  - apply Union_introl; auto.
  - apply Union_intror.
    eapply H; eauto.
Qed.

Lemma not_Dom_map_eq {A} (sig:M.t A) x :
  M.get x sig = None <-> ~ Dom_map sig x.
Proof.
  split.
  - unfold Dom_map.
    intro. intro Hc.
    inv Hc.
    rewrite H0 in H; inv H.
  - eapply map_util.not_Dom_map_eq; eauto.
Qed.

Lemma Dom_map_eq {A} (sig:M.t A) x :
  (exists y, M.get x sig = Some y) <-> Dom_map sig x.
Proof.
  unfold Dom_map.
  split; intros [y Hy]; eauto.
Qed.

Section RelationUtil.

  Lemma V_mono_Forall_aux (A1 A2 : Type) :
    forall i j (V : nat -> A1 -> A2 -> Prop) vs1 vs2,
      (forall k : nat,
          k < S i ->
          forall (j : nat) (v1 : A1) (v2 : A2), V k v1 v2 -> j <= k -> V j v1 v2) ->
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

  Lemma V_mono_Forall_mono (A1 A2 : Type) (V : nat -> A1 -> A2 -> Prop) :
    (forall i j v1 v2, V i v1 v2 -> j <= i -> V j v1 v2) ->
    forall i j {vs1 vs2},
      Forall2 (V i) vs1 vs2 ->
      j <= i ->
      Forall2 (V j) vs1 vs2.
  Proof.
    intros V_mono. intros.
    revert j H0.
    induction H; simpl; intros; auto.
    constructor; eauto.
  Qed.

End RelationUtil.

Lemma Forall2_firstn {A B} (R : A -> B -> Prop) n xs ys :
  Forall2 R xs ys ->
  Forall2 R (firstn n xs) (firstn n ys).
Proof.
  intros H; revert n.
  induction H; intros [| n]; simpl; constructor; auto.
Qed.

(* Abstracting commutes with pushing, for every [n]. *)
Lemma firstn_map_cons {A B} (f : A -> B) n a xs :
  firstn n (map f (a :: xs)) = firstn n (f a :: firstn n (map f xs)).
Proof.
  destruct n as [| n]; [reflexivity |].
  rewrite map_cons, !firstn_cons, firstn_firstn, Nat.min_l by lia.
  reflexivity.
Qed.

(* Unfold the local definitions introduced by `let`, so that rewriting and `eassumption` see through them. *)
Ltac zsubst :=
  repeat match goal with
         | [ H := _ |- _ ] => subst H
         end.
