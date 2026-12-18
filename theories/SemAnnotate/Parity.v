From Coq Require Import Arith.PeanoNat Bool.Bool Lists.List Sets.Ensembles.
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

Definition class_even (k : nat_class) : bool :=
  match k with Odd => false | _ => true end.

Definition class_zero (k : nat_class) : bool :=
  match k with Zero => true | _ => false end.

Definition test_class (t : NatSyntax.test) (k : nat_class) : bool :=
  match t with
  | NatSyntax.Even => class_even k
  | NatSyntax.Odd => negb (class_even k)
  | NatSyntax.Zero => class_zero k
  end.

Definition add_class (k l : nat_class) : nat_class :=
  match k, l with
  | Zero, _ => l
  | _, Zero => k
  | PositiveEven, PositiveEven | Odd, Odd => PositiveEven
  | _, _ => Odd
  end.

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

Lemma class_ext k l :
  class_zero k = class_zero l ->
  class_even k = class_even l ->
  k = l.
Proof.
  destruct k, l; intros Hzero Heven; try discriminate; reflexivity.
Qed.

Lemma test_class_correct t n :
  test_class t (classify_nat n) = NatSyntax.test_nat t n.
Proof.
  destruct t; cbn [test_class NatSyntax.test_nat].
  - now rewrite <- even_from_class.
  - now rewrite <- even_from_class.
  - now rewrite <- zero_from_class.
Qed.

Lemma add_eqb_zero n m : Nat.eqb (n + m) 0 = andb (Nat.eqb n 0) (Nat.eqb m 0).
Proof. destruct n, m; reflexivity. Qed.

Lemma class_zero_add k l :
  class_zero (add_class k l) = andb (class_zero k) (class_zero l).
Proof. destruct k, l; reflexivity. Qed.

Lemma class_even_add k l :
  class_even (add_class k l) = Bool.eqb (class_even k) (class_even l).
Proof. destruct k, l; reflexivity. Qed.

Lemma classify_add n m :
  classify_nat (n + m) = add_class (classify_nat n) (classify_nat m).
Proof.
  apply class_ext.
  - rewrite class_zero_add, <- !zero_from_class. apply add_eqb_zero.
  - rewrite class_even_add, <- !even_from_class. apply Nat.even_add.
Qed.

Lemma classify_positive n : classify_nat (S n) <> Zero.
Proof. unfold classify_nat. destruct (Nat.even (S n)); discriminate. Qed.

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

(* With a positive divisor, a zero numerator is exact. For a nonzero
   numerator, parity alone does not determine the quotient's class. *)
Definition div_class (k : nat_class) : base :=
  match k with Zero => ANat Zero | _ => ATop end.

Lemma div_class_sound n d :
  approx_pval (div_class (classify_nat n)) (NatSyntax.VNat (Nat.div n (S d))).
Proof.
  destruct n as [|n].
  - rewrite Nat.div_0_l by discriminate. now left.
  - destruct (classify_nat (S n)) eqn:Hn; try apply approx_pval_top.
    exfalso; exact (classify_positive n Hn).
Qed.

Definition classify_shape (s : pshape NatSyntax.value) : option nat_class :=
  match s with
  | SBase (NatSyntax.VNat n) => Some (classify_nat n)
  | _ => None
  end.

Definition all_nat_classes : list (option nat_class) :=
  [Some Zero; Some PositiveEven; Some Odd].

(* In the input shape [None] is unknown; in the returned choices [None]
   means definitely not a natural. [SBase ATop] needs no such alternative. *)
Definition operand_classes (a : option (pshape base)) : list (option nat_class) :=
  match a with
  | None => None :: all_nat_classes
  | Some (SBase (ANat k)) => [Some k]
  | Some (SBase ATop) => all_nat_classes
  | Some _ => [None]
  end.

Lemma all_nat_classes_complete k : List.In (Some k) all_nat_classes.
Proof. destruct k; [now left | right; now left | right; right; now left]. Qed.

Lemma operand_classes_sound a s :
  approx_pshape approx_pval a s ->
  List.In (classify_shape s) (operand_classes a).
Proof.
  destruct a as [[b | t k | k] |], s as [[n] | t' k' | k'];
    cbn [approx_pshape classify_shape operand_classes]; intros H;
    try contradiction; try (now left).
  - cbn [approx_pval abstract_base] in H. destruct H as [-> | ->].
    + now left.
    + apply all_nat_classes_complete.
  - right. apply all_nat_classes_complete.
Qed.

(* Lift direct evaluation on class tuples to a set of possible outcomes. *)
Definition transfer {P F} (aeval : P -> list (option nat_class) -> pout base F)
    (p : P) (avs : list (option (pshape base))) : Ensemble (pout base F) :=
  fun ao => exists ks,
    Forall2 (fun a k => List.In k (operand_classes a)) avs ks /\
    ao = aeval p ks.

Lemma transfer_sound {P F}
    (eval : P -> list (pshape NatSyntax.value) -> pout NatSyntax.value F)
    (aeval : P -> list (option nat_class) -> pout base F)
    (Hclass : forall p vs,
      approx_pout approx_pval (aeval p (map classify_shape vs)) (eval p vs))
    p avs vs :
  Forall2 (approx_pshape approx_pval) avs vs ->
  exists ao, transfer aeval p avs ao /\ approx_pout approx_pval ao (eval p vs).
Proof.
  intros H.
  exists (aeval p (map classify_shape vs)); split.
  - exists (map classify_shape vs); split.
    + induction H as [|a s avs vs Ha Hvs IH]; cbn [map].
      * constructor.
      * constructor; [now apply operand_classes_sound | exact IH].
    + reflexivity.
  - apply Hclass.
Qed.

End NatParityDomain.

Module NatParityParams (BT : BOOL_TAGS) <: PRIM_PARAMS.
  Module Nat := NatPrim BT.
  Import NatParityDomain.

  Definition aeval_div (k l : nat_class) : pout base Nat.error :=
    match l with
    | Zero => PErr Nat.DivisionByZero
    | _ => PBase (div_class k)
    end.

  Lemma aeval_div_sound n d :
    approx_pout approx_pval (aeval_div (classify_nat n) (classify_nat d)) (Nat.eval_div n d).
  Proof.
    destruct d as [|d]; [reflexivity |].
    destruct (classify_nat (S d)) eqn:Hd.
    - exfalso; exact (classify_positive d Hd).
    - exact (div_class_sound n d).
    - exact (div_class_sound n d).
  Qed.

  Definition aeval (p : Nat.op) (ks : list (option nat_class)) : pout base Nat.error :=
    match p, ks with
    | Nat.Lit n, [] => PBase (ANat (classify_nat n))
    | Nat.Test t, [Some k] => Nat.pout_of_bool (test_class t k)
    | Nat.Add, [Some k; Some l] => PBase (ANat (add_class k l))
    | Nat.Div, [Some k; Some l] => aeval_div k l
    | _, _ => PErr Nat.BadNatOperands
    end.

  Lemma aeval_classify p vs :
    approx_pout approx_pval (aeval p (map classify_shape vs)) (Nat.eval p vs).
  Proof.
    destruct p as [n | t | | ].
    - destruct vs; [now left | reflexivity].
    - destruct vs as [|s [|s' vs]]; try reflexivity.
      all: destruct s as [[n] | tag k | k]; try reflexivity.
      cbn [map classify_shape aeval Nat.eval Nat.pout_of_bool approx_pout].
      now rewrite test_class_correct.
    - destruct vs as [|s [|s' [|s'' vs]]]; try reflexivity.
      all: destruct s as [[n] | tag k | k]; try reflexivity.
      all: destruct s' as [[m] | tag' k' | k']; try reflexivity.
      cbn [map classify_shape aeval Nat.eval approx_pout].
      left; cbn [abstract_base]; now rewrite classify_add.
    - destruct vs as [|s [|s' [|s'' vs]]]; try reflexivity.
      all: destruct s as [[n] | tag k | k]; try reflexivity.
      all: destruct s' as [[d] | tag' k' | k']; try reflexivity.
      exact (aeval_div_sound n d).
  Qed.

  Definition signature := Nat.signature.
  Definition semantics : @PrimSem signature := Nat.semantics.
  Definition apval := NatParityDomain.base.
  Definition aptop := NatParityDomain.ATop.
  Definition approx_pval := NatParityDomain.approx_pval.
  Definition approx_pval_top := NatParityDomain.approx_pval_top.
  Definition apsem := NatParityDomain.transfer aeval.

  Lemma apsem_sound p avs vs :
    Forall2 (approx_pshape approx_pval) avs vs ->
    exists o, apsem p avs o /\ approx_pout approx_pval o (@psem signature semantics p vs).
  Proof.
    exact (NatParityDomain.transfer_sound Nat.eval aeval aeval_classify p avs vs).
  Qed.

  Example even_zero_abstract :
    apsem Nat.IsEven [Some (SBase (ANat Zero))] (PConstr0 BT.tag_true).
  Proof.
    exists [Some Zero]; split; [|reflexivity].
    constructor; [now left | constructor].
  Qed.

  Example odd_plus_odd_abstract :
    aeval Nat.Add [Some Odd; Some Odd] = PBase (ANat PositiveEven).
  Proof. reflexivity. Qed.

  Example zero_div_positive_abstract :
    aeval Nat.Div [Some Zero; Some PositiveEven] = PBase (ANat Zero).
  Proof. reflexivity. Qed.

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
