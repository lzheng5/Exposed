From Coq Require Import Lists.List.
From Common Require Import Prim.
From SemAnnotate Require Import AAM Parity.

Import ListNotations.

Module FirstOrderContractParams (BT : BOOL_TAGS) <: PRIM_PARAMS.
  Module Contract := ContractPrim BT.
  Module Nat := Contract.Nat.
  Module Arithmetic := NatParityParams BT.
  Import NatParityDomain.

  Definition accepts_class (c : Contract.flat) (k : nat_class) : bool :=
    match c with
    | Contract.IsNat => true
    | Contract.Satisfies t => test_class t k
    end.

  Lemma accepts_class_correct c n :
    accepts_class c (classify_nat n) = Contract.accepts c n.
  Proof.
    destruct c; cbn [accepts_class Contract.accepts].
    - reflexivity.
    - apply test_class_correct.
  Qed.

  Definition aeval (p : Contract.op) (ks : list (option nat_class)) : pout base Contract.error :=
    match p with
    | Contract.Arith a who => Contract.lift_arith who (Arithmetic.aeval a ks)
    | Contract.Mon c who =>
        match ks with
        | [Some k] =>
            if accepts_class c k then PBase (ANat k) else PErr (Contract.Blame who)
        | [_] => PErr (Contract.Blame who)
        | _ => PErr Contract.BadOperands
        end
    end.

  Lemma lift_arith_sound who ao o :
    approx_pout approx_pval ao o ->
    approx_pout approx_pval (Contract.lift_arith who ao) (Contract.lift_arith who o).
  Proof.
    destruct ao as [b | j | fa | t], o as [v | j' | fc | t'];
      cbn [approx_pout]; intros H; try contradiction.
    - exact H.
    - exact H.
    - subst fc. destruct fa; reflexivity.
    - exact H.
  Qed.

  Lemma aeval_classify p vs :
    approx_pout approx_pval (aeval p (map classify_shape vs)) (Contract.eval p vs).
  Proof.
    destruct p as [a who | c who].
    - cbn [aeval Contract.eval].
      apply lift_arith_sound. exact (Arithmetic.aeval_classify a vs).
    - destruct vs as [|s [|s' vs]]; try reflexivity.
      all: destruct s as [[n] | tag k | k]; try reflexivity.
      cbn [map classify_shape aeval Contract.eval].
      rewrite accepts_class_correct.
      destruct (Contract.accepts c n); [now left | reflexivity].
  Qed.

  Definition signature := Contract.signature.
  Definition semantics : @PrimSem signature := Contract.semantics.
  Definition apval := NatParityDomain.base.
  Definition aptop := NatParityDomain.ATop.
  Definition approx_pval := NatParityDomain.approx_pval.
  Definition approx_pval_top := NatParityDomain.approx_pval_top.
  Definition apsem := NatParityDomain.transfer aeval.

  Lemma apsem_sound p avs vs :
    Forall2 (approx_pshape approx_pval) avs vs ->
    exists o, apsem p avs o /\ approx_pout approx_pval o (@psem signature semantics p vs).
  Proof.
    exact (NatParityDomain.transfer_sound Contract.eval aeval aeval_classify p avs vs).
  Qed.

  Example even_monitor_on_unknown who :
    let op := Contract.Mon (Contract.Satisfies Nat.Even) who in
    apsem op [None] (PErr (Contract.Blame who)) /\
    apsem op [None] (PBase (ANat Zero)) /\
    apsem op [None] (PBase (ANat PositiveEven)).
  Proof.
    split; [|split].
    - exists [Some Odd]; split; [|reflexivity].
      constructor; [right; apply all_nat_classes_complete | constructor].
    - exists [Some Zero]; split; [|reflexivity].
      constructor; [right; apply all_nat_classes_complete | constructor].
    - exists [Some PositiveEven]; split; [|reflexivity].
      constructor; [right; apply all_nat_classes_complete | constructor].
  Qed.

  Example nat_monitor_on_unknown who :
    apsem (Contract.Mon Contract.IsNat who) [None] (PErr (Contract.Blame who)).
  Proof.
    exists [None]; split; [|reflexivity].
    constructor; [now left | constructor].
  Qed.

  Example div_by_zero_blames who :
    Contract.eval (Contract.Div who) [SBase (Nat.VNat 7); SBase (Nat.VNat 0)] =
    PErr (Contract.Blame who).
  Proof. reflexivity. Qed.

  Example div_by_positive_succeeds who :
    Contract.eval (Contract.Div who) [SBase (Nat.VNat 7); SBase (Nat.VNat 2)] =
    PBase (Nat.VNat 3).
  Proof. reflexivity. Qed.

  Example div_by_unknown_nat who :
    let args := [Some (SBase (ANat Odd)); Some (SBase ATop)] in
    apsem (Contract.Div who) args (PErr (Contract.Blame who)) /\
    apsem (Contract.Div who) args (PBase ATop).
  Proof.
    split.
    - exists [Some Odd; Some Zero]; split; [|reflexivity].
      constructor; [now left |].
      constructor; [apply all_nat_classes_complete | constructor].
    - exists [Some Odd; Some PositiveEven]; split; [|reflexivity].
      constructor; [now left |].
      constructor; [apply all_nat_classes_complete | constructor].
  Qed.
End FirstOrderContractParams.
