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
    | Contract.Arith a => Contract.lift_arith (Arithmetic.aeval a ks)
    | Contract.Mon c who =>
        match ks with
        | [Some k] =>
            if accepts_class c k then PBase (ANat k) else PErr (Contract.Blame who)
        | [_] => PErr (Contract.Blame who)
        | _ => PErr Contract.BadOperands
        end
    end.

  Lemma abstract_out_lift_arith o :
    abstract_out (Contract.lift_arith o) = Contract.lift_arith (abstract_out o).
  Proof. destruct o; reflexivity. Qed.

  Lemma aeval_classify p vs :
    aeval p (map classify_shape vs) =
    abstract_out (Contract.eval p vs).
  Proof.
    destruct p as [a | c who].
    - cbn [aeval Contract.eval].
      rewrite abstract_out_lift_arith.
      exact (f_equal (@Contract.lift_arith base) (Arithmetic.aeval_classify a vs)).
    - destruct vs as [|s [|s' vs]]; try reflexivity.
      all: destruct s as [[n] | tag k | k]; try reflexivity.
      cbn [map classify_shape aeval Contract.eval].
      rewrite accepts_class_correct.
      destruct (Contract.accepts c n); reflexivity.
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
End FirstOrderContractParams.
