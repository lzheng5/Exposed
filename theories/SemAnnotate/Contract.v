From Coq Require Import Lists.List.
From Common Require Import Prim.
From SemAnnotate Require Import AAM Parity.

Import ListNotations.

Module FirstOrderContractParams <: PRIM_PARAMS.
  Import NatParityDomain.

  Lemma accepts_by_class c n m :
    classify_nat n = classify_nat m ->
    ContractPrim.accepts c n = ContractPrim.accepts c m.
  Proof.
    intros H. destruct c; cbn [ContractPrim.accepts].
    - reflexivity.
    - now apply test_by_class.
  Qed.

  Lemma abstract_out_lift_arith o :
    abstract_out (ContractPrim.lift_arith o) = ContractPrim.lift_arith (abstract_out o).
  Proof. destruct o; reflexivity. Qed.

  Lemma eval_contract_normalize p vs :
    abstract_out (ContractPrim.eval p (map normalize_shape vs)) =
    abstract_out (ContractPrim.eval p vs).
  Proof.
    destruct p as [a | c q].
    - cbn [ContractPrim.eval].
      now rewrite !abstract_out_lift_arith, eval_arith_normalize.
    - destruct vs as [|s [|s' vs]]; try reflexivity.
      all: destruct s as [[n | b] | tag k | k]; try reflexivity.
      cbn [map normalize_shape normalize_base ContractPrim.eval].
      rewrite (accepts_by_class c _ _ (classify_rep n)).
      destruct (ContractPrim.accepts c n); cbn [abstract_out abstract_base].
      + now rewrite classify_rep.
      + reflexivity.
  Qed.

  Definition signature := ContractPrim.signature.
  Definition semantics : @PrimSem signature := ContractPrim.semantics.
  Definition apval := NatParityDomain.base.
  Definition aptop := NatParityDomain.ATop.
  Definition approx_pval := NatParityDomain.approx_pval.
  Definition approx_pval_top := NatParityDomain.approx_pval_top.
  Definition apsem := NatParityDomain.transfer ContractPrim.eval.

  Lemma apsem_sound p avs vs :
    Forall2 (approx_pshape approx_pval) avs vs ->
    exists o, apsem p avs o /\ approx_pout approx_pval o (@psem signature semantics p vs).
  Proof.
    exact (NatParityDomain.transfer_sound ContractPrim.eval
      eval_contract_normalize p avs vs).
  Qed.
End FirstOrderContractParams.

Example even_monitor_on_unknown q :
  let op := ContractPrim.Mon (ContractPrim.Satisfies NatPrim.Even) q in
  FirstOrderContractParams.apsem op [None] (PErr (ContractPrim.Blame q)) /\
  FirstOrderContractParams.apsem op [None] (PBase (NatParityDomain.ANat NatParityDomain.Zero)) /\
  FirstOrderContractParams.apsem op [None] (PBase (NatParityDomain.ANat NatParityDomain.PositiveEven)).
Proof.
  split; [|split].
  - exists [SBase (NatPrim.VNat 1)]; split; [|reflexivity].
    constructor; [right; right; now left | constructor].
  - exists [SBase (NatPrim.VNat 0)]; split; [|reflexivity].
    constructor; [now left | constructor].
  - exists [SBase (NatPrim.VNat 2)]; split; [|reflexivity].
    constructor; [right; now left | constructor].
Qed.
