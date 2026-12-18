From Coq Require Import Lists.List.
From Common Require Import Prim.
From SemAnnotate Require Import AAM Parity.

Import ListNotations.

Module FirstOrderContractParams (BT : BOOL_TAGS) <: PRIM_PARAMS.
  Module Contract := ContractPrim BT.
  Module Nat := Contract.Nat.
  Module Arithmetic := NatParityParams BT.
  Import NatParityDomain.

  Lemma accepts_by_class c n m :
    classify_nat n = classify_nat m ->
    Contract.accepts c n = Contract.accepts c m.
  Proof.
    intros H. destruct c; cbn [Contract.accepts].
    - reflexivity.
    - now apply test_by_class.
  Qed.

  Lemma abstract_out_lift_arith o :
    abstract_out (Contract.lift_arith o) = Contract.lift_arith (abstract_out o).
  Proof. destruct o; reflexivity. Qed.

  Lemma eval_contract_normalize p vs :
    abstract_out (Contract.eval p (map normalize_shape vs)) =
    abstract_out (Contract.eval p vs).
  Proof.
    destruct p as [a | c q].
    - cbn [Contract.eval].
      rewrite !abstract_out_lift_arith.
      exact (f_equal (@Contract.lift_arith base) (Arithmetic.eval_arith_normalize a vs)).
    - destruct vs as [|s [|s' vs]]; try reflexivity.
      all: destruct s as [[n] | tag k | k]; try reflexivity.
      cbn [map normalize_shape normalize_base Contract.eval].
      rewrite (accepts_by_class c _ _ (classify_rep n)).
      destruct (Contract.accepts c n); cbn [abstract_out abstract_base].
      + now rewrite classify_rep.
      + reflexivity.
  Qed.

  Definition signature := Contract.signature.
  Definition semantics : @PrimSem signature := Contract.semantics.
  Definition apval := NatParityDomain.base.
  Definition aptop := NatParityDomain.ATop.
  Definition approx_pval := NatParityDomain.approx_pval.
  Definition approx_pval_top := NatParityDomain.approx_pval_top.
  Definition apsem := NatParityDomain.transfer Contract.eval.

  Lemma apsem_sound p avs vs :
    Forall2 (approx_pshape approx_pval) avs vs ->
    exists o, apsem p avs o /\ approx_pout approx_pval o (@psem signature semantics p vs).
  Proof.
    exact (NatParityDomain.transfer_sound Contract.eval
      eval_contract_normalize p avs vs).
  Qed.

  Example even_monitor_on_unknown q :
    let op := Contract.Mon (Contract.Satisfies Nat.Even) q in
    apsem op [None] (PErr (Contract.Blame q)) /\
    apsem op [None] (PBase (ANat Zero)) /\
    apsem op [None] (PBase (ANat PositiveEven)).
  Proof.
    split; [|split].
    - exists [SBase (Nat.VNat 1)]; split; [|reflexivity].
      constructor; [right; right; now left | constructor].
    - exists [SBase (Nat.VNat 0)]; split; [|reflexivity].
      constructor; [now left | constructor].
    - exists [SBase (Nat.VNat 2)]; split; [|reflexivity].
      constructor; [right; now left | constructor].
  Qed.
End FirstOrderContractParams.
