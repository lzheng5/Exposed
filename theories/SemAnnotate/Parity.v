From Coq Require Import Arith.PeanoNat Lists.List Sets.Ensembles.
From Common Require Import Prim.
From SemAnnotate Require Import AAM.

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
  NatPrim.test_nat t n = NatPrim.test_nat t m.
Proof.
  intros H. destruct t; cbn [NatPrim.test_nat].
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
| ABool : bool -> base
| ATop : base.

Definition abstract_base (v : NatPrim.value) : base :=
  match v with
  | NatPrim.VNat n => ANat (classify_nat n)
  | NatPrim.VBool b => ABool b
  end.

Definition approx_pval (b : base) (v : NatPrim.value) : Prop :=
  b = abstract_base v \/ b = ATop.

Lemma approx_pval_top v : approx_pval ATop v.
Proof. now right. Qed.

(* One representative per base class. These primitives cannot distinguish
   non-base shapes except to reject them, so one closure represents them all.
   [Some (SBase ATop)] can be any base value; [None] can also be non-base. *)
Definition all_base_reps : list (pshape NatPrim.value) :=
  [SBase (NatPrim.VNat 0); SBase (NatPrim.VNat 2); SBase (NatPrim.VNat 1);
   SBase (NatPrim.VBool false); SBase (NatPrim.VBool true)].

Definition base_reps (b : base) : list (pshape NatPrim.value) :=
  match b with
  | ANat k => [SBase (NatPrim.VNat (nat_rep k))]
  | ABool v => [SBase (NatPrim.VBool v)]
  | ATop => all_base_reps
  end.

Definition representatives (a : option (pshape base)) : list (pshape NatPrim.value) :=
  match a with
  | None => all_base_reps ++ [SFun 0]
  | Some (SBase b) => base_reps b
  | Some _ => [SFun 0]
  end.

Definition normalize_base (v : NatPrim.value) : NatPrim.value :=
  match v with
  | NatPrim.VNat n => NatPrim.VNat (nat_rep (classify_nat n))
  | NatPrim.VBool b => NatPrim.VBool b
  end.

Definition normalize_shape (s : pshape NatPrim.value) : pshape NatPrim.value :=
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
  - destruct v as [n | b]; cbn [normalize_base].
    + destruct (classify_nat n); simpl; auto 6.
    + destruct b; simpl; auto 6.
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

Definition abstract_out {F} (o : pout NatPrim.value F) : pout base F :=
  match o with
  | PBase v => PBase (abstract_base v)
  | PArg j => PArg j
  | PErr f => PErr f
  end.

Lemma abstract_out_sound {F} (o : pout NatPrim.value F) :
  approx_pout approx_pval (abstract_out o) o.
Proof. destruct o; [now left | reflexivity | reflexivity]. Qed.

(* Evaluate on a finite set of representative tuples, then classify the
   answers. Each client proves that normalization preserves its outcomes. *)
Definition transfer {P F} (eval : P -> list (pshape NatPrim.value) -> pout NatPrim.value F)
    (p : P) (avs : list (option (pshape base))) : Ensemble (pout base F) :=
  fun ao => exists reps,
    Forall2 (fun a s => List.In s (representatives a)) avs reps /\
    ao = abstract_out (eval p reps).

Lemma transfer_sound {P F}
    (eval : P -> list (pshape NatPrim.value) -> pout NatPrim.value F)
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

Lemma eval_arith_normalize p vs :
  abstract_out (NatPrim.eval p (map normalize_shape vs)) =
  abstract_out (NatPrim.eval p vs).
Proof.
  destruct p as [n | t |].
  - destruct vs; reflexivity.
  - destruct vs as [|s [|s' vs]]; try reflexivity.
    all: destruct s as [[n | b] | tag k | k]; try reflexivity.
    cbn [map normalize_shape normalize_base NatPrim.eval abstract_out abstract_base].
    now rewrite (test_by_class t _ _ (classify_rep n)).
  - destruct vs as [|s [|s' [|s'' vs]]]; try reflexivity.
    all: destruct s as [[n | b] | tag k | k]; try reflexivity.
    all: destruct s' as [[m | b'] | tag' k' | k']; try reflexivity.
    cbn [map normalize_shape normalize_base NatPrim.eval abstract_out abstract_base].
    now rewrite (add_by_class _ _ _ _ (classify_rep n) (classify_rep m)).
Qed.

End NatParityDomain.

Module NatParityParams <: PRIM_PARAMS.
  Definition signature := NatPrim.signature.
  Definition semantics : @PrimSem signature := NatPrim.semantics.
  Definition apval := NatParityDomain.base.
  Definition aptop := NatParityDomain.ATop.
  Definition approx_pval := NatParityDomain.approx_pval.
  Definition approx_pval_top := NatParityDomain.approx_pval_top.
  Definition apsem := NatParityDomain.transfer NatPrim.eval.

  Lemma apsem_sound p avs vs :
    Forall2 (approx_pshape approx_pval) avs vs ->
    exists o, apsem p avs o /\ approx_pout approx_pval o (@psem signature semantics p vs).
  Proof.
    exact (NatParityDomain.transfer_sound NatPrim.eval
      NatParityDomain.eval_arith_normalize p avs vs).
  Qed.
End NatParityParams.
