From Coq Require Import Arith.PeanoNat Lists.List Sets.Ensembles.
From Common Require Import Prim.
From SemAnnotate Require Import AAM LabeledANF.

Import ListNotations.

Module NatParityDomain.

(* Zero needs its own class: evenness alone cannot decide [IsZero]. *)
Inductive nat_class := Zero | PositiveEven | Odd.

Definition classify_nat (n : nat) : nat_class :=
  match n with
  | 0 => Zero
  | S _ => if Nat.even n then PositiveEven else Odd
  end.

Definition nat_rep (k : nat_class) : nat :=
  match k with Zero => 0 | PositiveEven => 2 | Odd => 1 end.

Definition class_even (k : nat_class) : bool :=
  match k with Odd => false | _ => true end.

Definition class_zero (k : nat_class) : bool :=
  match k with Zero => true | _ => false end.

Lemma even_from_class n : Nat.even n = class_even (classify_nat n).
Proof.
  destruct n as [|n]; [reflexivity|].
  unfold classify_nat. destruct (Nat.even (S n)); reflexivity.
Qed.

Lemma zero_from_class n : Nat.eqb n 0 = class_zero (classify_nat n).
Proof.
  destruct n as [|n]; [reflexivity|].
  unfold classify_nat. destruct (Nat.even (S n)); reflexivity.
Qed.

Lemma classify_ext n m :
  Nat.eqb n 0 = Nat.eqb m 0 ->
  Nat.even n = Nat.even m ->
  classify_nat n = classify_nat m.
Proof.
  destruct n as [|n], m as [|m]; intros Hzero Heven; try discriminate.
  - reflexivity.
  - unfold classify_nat. now rewrite Heven.
Qed.

Lemma classify_rep n : classify_nat (nat_rep (classify_nat n)) = classify_nat n.
Proof. destruct (classify_nat n); reflexivity. Qed.

Lemma test_by_class t n m :
  classify_nat n = classify_nat m ->
  NatSyntax.test_nat t n = NatSyntax.test_nat t m.
Proof.
  intros H. destruct t; cbn [NatSyntax.test_nat].
  - now rewrite !even_from_class, H.
  - now rewrite !even_from_class, H.
  - now rewrite !zero_from_class, H.
Qed.

Lemma add_eqb_zero n m : Nat.eqb (n + m) 0 = andb (Nat.eqb n 0) (Nat.eqb m 0).
Proof. destruct n, m; reflexivity. Qed.

Lemma add_by_class n n' m m' :
  classify_nat n = classify_nat n' ->
  classify_nat m = classify_nat m' ->
  classify_nat (n + m) = classify_nat (n' + m').
Proof.
  intros Hn Hm. apply classify_ext.
  - now rewrite !add_eqb_zero, !zero_from_class, Hn, Hm.
  - now rewrite !Nat.even_add, !even_from_class, Hn, Hm.
Qed.

Inductive base :=
| ANat : nat_class -> base
| ATop : base.

Definition abstract_base (v : NatSyntax.value) : base :=
  match v with
  | NatSyntax.VNat n => ANat (classify_nat n)
  end.

Definition approx_pval (b : base) (v : NatSyntax.value) : Prop :=
  b = abstract_base v \/ b = ATop.

Lemma approx_pval_top v : approx_pval ATop v.
Proof. now right. Qed.

(* One representative per base class. Arithmetic and natural-number
   monitors reject all non-base shapes, including boolean constructors, so
   one closure represents them all as inputs to these operations.
   [Some (SBase ATop)] can be any base value; [None] can also be non-base. *)
Definition all_base_reps : list (pshape NatSyntax.value) :=
  [SBase (NatSyntax.VNat 0); SBase (NatSyntax.VNat 2); SBase (NatSyntax.VNat 1)].

Definition base_reps (b : base) : list (pshape NatSyntax.value) :=
  match b with
  | ANat k => [SBase (NatSyntax.VNat (nat_rep k))]
  | ATop => all_base_reps
  end.

Definition representatives (a : option (pshape base)) : list (pshape NatSyntax.value) :=
  match a with
  | None => all_base_reps ++ [SFun 0]
  | Some (SBase b) => base_reps b
  | Some _ => [SFun 0]
  end.

Definition normalize_base (v : NatSyntax.value) : NatSyntax.value :=
  match v with
  | NatSyntax.VNat n => NatSyntax.VNat (nat_rep (classify_nat n))
  end.

Definition normalize_shape (s : pshape NatSyntax.value) : pshape NatSyntax.value :=
  match s with
  | SBase v => SBase (normalize_base v)
  | _ => SFun 0
  end.

Lemma base_rep_covered b v :
  approx_pval b v ->
  List.In (SBase (normalize_base v)) (base_reps b).
Proof.
  intros [-> | ->].
  - destruct v; left; reflexivity.
  - destruct v as [n]; cbn [normalize_base].
    destruct (classify_nat n); simpl; auto.
Qed.

Lemma shape_rep_covered a s :
  approx_pshape approx_pval a s ->
  List.In (normalize_shape s) (representatives a).
Proof.
  destruct a as [[b | t k | k] |].
  - destruct s as [v | t' k' | k']; cbn [approx_pshape]; intros H; try contradiction.
    exact (base_rep_covered b v H).
  - destruct s; cbn [approx_pshape]; intros H; try contradiction.
    now left.
  - destruct s; cbn [approx_pshape]; intros H; try contradiction.
    now left.
  - intros _. destruct s; cbn [representatives normalize_shape]; apply in_or_app.
    + left. now apply base_rep_covered, approx_pval_top.
    + right. now left.
    + right. now left.
Qed.

Definition abstract_out {F} (o : pout NatSyntax.value F) : pout base F :=
  match o with
  | PBase v => PBase (abstract_base v)
  | PArg j => PArg j
  | PErr f => PErr f
  | PConstr0 t => PConstr0 t
  end.

Lemma abstract_out_sound {F} (o : pout NatSyntax.value F) :
  approx_pout approx_pval (abstract_out o) o.
Proof. destruct o; try reflexivity; now left. Qed.

(* Evaluate on a finite set of representative tuples, then classify the
   answers. Each client proves that normalization preserves its outcomes. *)
Definition transfer {P F} (eval : P -> list (pshape NatSyntax.value) -> pout NatSyntax.value F)
    (p : P) (avs : list (option (pshape base))) : Ensemble (pout base F) :=
  fun ao => exists reps,
    Forall2 (fun a s => List.In s (representatives a)) avs reps /\
    ao = abstract_out (eval p reps).

Lemma transfer_sound {P F}
    (eval : P -> list (pshape NatSyntax.value) -> pout NatSyntax.value F)
    (Hnorm : forall p vs,
      abstract_out (eval p (map normalize_shape vs)) = abstract_out (eval p vs))
    p avs vs :
  Forall2 (approx_pshape approx_pval) avs vs ->
  exists ao, transfer eval p avs ao /\ approx_pout approx_pval ao (eval p vs).
Proof.
  intros H.
  exists (abstract_out (eval p vs)); split.
  - exists (map normalize_shape vs); split.
    + induction H as [|a s avs vs Ha Hvs IH]; cbn [map].
      * constructor.
      * constructor; [now apply shape_rep_covered | exact IH].
    + symmetry. apply Hnorm.
  - apply abstract_out_sound.
Qed.

End NatParityDomain.

Module NatParityParams (BT : BOOL_TAGS) <: PRIM_PARAMS.
  Module Nat := NatPrim BT.
  Import NatParityDomain.

  Lemma eval_arith_normalize p vs :
    abstract_out (Nat.eval p (map normalize_shape vs)) =
    abstract_out (Nat.eval p vs).
  Proof.
    destruct p as [n | t |].
    - destruct vs; reflexivity.
    - destruct vs as [|s [|s' vs]]; try reflexivity.
      all: destruct s as [[n] | tag k | k]; try reflexivity.
      cbn [map normalize_shape normalize_base Nat.eval abstract_out abstract_base].
      now rewrite (test_by_class t _ _ (classify_rep n)).
    - destruct vs as [|s [|s' [|s'' vs]]]; try reflexivity.
      all: destruct s as [[n] | tag k | k]; try reflexivity.
      all: destruct s' as [[m] | tag' k' | k']; try reflexivity.
      cbn [map normalize_shape normalize_base Nat.eval abstract_out abstract_base].
      now rewrite (add_by_class _ _ _ _ (classify_rep n) (classify_rep m)).
  Qed.

  Definition signature := Nat.signature.
  Definition semantics : @PrimSem signature := Nat.semantics.
  Definition apval := NatParityDomain.base.
  Definition aptop := NatParityDomain.ATop.
  Definition approx_pval := NatParityDomain.approx_pval.
  Definition approx_pval_top := NatParityDomain.approx_pval_top.
  Definition apsem := NatParityDomain.transfer Nat.eval.

  Lemma apsem_sound p avs vs :
    Forall2 (approx_pshape approx_pval) avs vs ->
    exists o, apsem p avs o /\ approx_pout approx_pval o (@psem signature semantics p vs).
  Proof.
    exact (NatParityDomain.transfer_sound Nat.eval eval_arith_normalize p avs vs).
  Qed.

  Example even_zero_abstract :
    apsem Nat.IsEven [Some (SBase (ANat Zero))] (PConstr0 BT.tag_true).
  Proof.
    exists [SBase (Nat.VNat 0)]; split; [|reflexivity].
    constructor; [now left | constructor].
  Qed.

  #[local] Existing Instance signature.
  #[local] Existing Instance semantics.

  Example even_zero_takes_true_branch (ρ : env) x y lx li le lc :
    M.get x ρ = Some (Tag lx (Vbase (Nat.VNat 0))) ->
    bstep ρ
      (Eprim y li le Nat.IsEven [x]
        (Ecase y lc [(BT.tag_true, Eret y); (BT.tag_false, Eret x)]))
      2 (Res (Tag li (Vconstr BT.tag_true []))).
  Proof.
    intros Hx.
    eapply BStep_prim with (vs := [Tag lx (Vbase (Nat.VNat 0))])
      (v := Tag li (Vconstr BT.tag_true [])).
    - simpl. now rewrite Hx.
    - reflexivity.
    - apply BStepF_Step.
      eapply BStep_case with (t := BT.tag_true) (vs := []) (w' := li).
      + apply M.gss.
      + constructor.
      + apply BStepF_Step. apply BStep_ret. apply M.gss.
  Qed.
End NatParityParams.
