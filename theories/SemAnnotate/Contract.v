From Coq Require Import Lists.List PArith.BinPos Sets.Ensembles.
From Common Require Import Prim.
From SemAnnotate Require Import AAM.

Import ListNotations.

Module FirstOrderContractParams (BT : BOOL_TAGS) <: PRIM_PARAMS.
  Module Contract := ContractPrim BT.
  Module Nat := Contract.Nat.

  (* Naturals and contracts are tracked exactly. [ANatTop] is any natural,
     [ATop] is any base value. *)
  Inductive base :=
  | ANat (n : nat)
  | ANatTop
  | AContract (c : Contract.contract)
  | ATop.

  Definition approx_pval (b : base) (v : Contract.value) : Prop :=
    match b, v with
    | ANat m, Contract.VNat n => m = n
    | AContract c, Contract.VContract d => c = d
    | ANatTop, Contract.VNat _ | ATop, _ => True
    | _, _ => False
    end.

  Definition abstract_out (o : pout Contract.value Contract.error) : pout base Contract.error :=
    match o with
    | PBase (Contract.VNat n) => PBase (ANat n)
    | PBase (Contract.VContract c) => PBase (AContract c)
    | PArg j => PArg j
    | PErr f => PErr f
    | PConstr0 t => PConstr0 t
    end.

  Lemma abstract_out_sound o : approx_pout approx_pval (abstract_out o) o.
  Proof. destruct o as [[n | c] | j | f | t]; reflexivity. Qed.

  Definition signature := Contract.signature.
  Definition semantics : @PrimSem signature := Contract.semantics.
  Definition apval := base.
  Definition aptop := ATop.
  Lemma approx_pval_top v : approx_pval aptop v.
  Proof. destruct v; exact I. Qed.

  (* The outcomes over every operand list the abstract operands describe. *)
  Definition apsem (p : Contract.op) (avs : list (option (pshape apval)))
      : Ensemble (pout apval Contract.error) :=
    fun ao => exists vs,
      Forall2 (approx_pshape approx_pval) avs vs /\ ao = abstract_out (Contract.eval p vs).

  Lemma apsem_sound p avs vs :
    Forall2 (approx_pshape approx_pval) avs vs ->
    exists o, apsem p avs o /\ approx_pout approx_pval o (@psem signature semantics p vs).
  Proof.
    intros H. exists (abstract_out (Contract.eval p vs)); split.
    - now exists vs.
    - apply abstract_out_sound.
  Qed.

  Example even_monitor_on_unknown who :
    let c := Contract.CSatisfies Nat.Even in
    let args := [Some (SBase (AContract c)); None] in
    apsem (Contract.Mon who) args (PErr (Contract.Blame who)) /\
    apsem (Contract.Mon who) args (PBase (ANat 0)) /\
    apsem (Contract.Mon who) args (PBase (ANat 2)).
  Proof.
    split; [|split].
    - exists [SBase (Contract.VContract (Contract.CSatisfies Nat.Even)); SBase (Contract.VNat 1)].
      split; [repeat constructor | reflexivity].
    - exists [SBase (Contract.VContract (Contract.CSatisfies Nat.Even)); SBase (Contract.VNat 0)].
      split; [repeat constructor | reflexivity].
    - exists [SBase (Contract.VContract (Contract.CSatisfies Nat.Even)); SBase (Contract.VNat 2)].
      split; [repeat constructor | reflexivity].
  Qed.

  Example unknown_contract_can_pass_or_blame who :
    let args := [None; Some (SBase (ANat 0))] in
    apsem (Contract.Mon who) args (PBase (ANat 0)) /\
    apsem (Contract.Mon who) args (PErr (Contract.Blame who)).
  Proof.
    split.
    - exists [SBase (Contract.VContract Contract.CNat); SBase (Contract.VNat 0)].
      split; [repeat constructor | reflexivity].
    - exists [SBase (Contract.VContract (Contract.CSatisfies Nat.Odd)); SBase (Contract.VNat 0)].
      split; [repeat constructor | reflexivity].
  Qed.

  Example tag_contract_returns_constructor_unchanged t who :
    Contract.eval (Contract.Mon who)
      [SBase (Contract.VContract (Contract.CTag t 2)); SConstr t 2] = PArg 1.
  Proof.
    cbn [Contract.eval Contract.accepts].
    now rewrite Pos.eqb_refl.
  Qed.

  Example arity_contract_blames_wrong_arity who :
    Contract.eval (Contract.Mon who)
      [SBase (Contract.VContract (Contract.CArity 1)); SFun 2] =
    PErr (Contract.Blame who).
  Proof. reflexivity. Qed.

  Example contract_is_not_arithmetic_operand who :
    Contract.eval (Contract.Arith Nat.Add who)
      [SBase (Contract.VContract Contract.CNat); SBase (Contract.VNat 1)] =
    PErr Contract.BadOperands.
  Proof. reflexivity. Qed.

  Example div_by_zero_blames who :
    Contract.eval (Contract.Div who) [SBase (Contract.VNat 7); SBase (Contract.VNat 0)] =
    PErr (Contract.Blame who).
  Proof. reflexivity. Qed.

  Example div_by_unknown_nat who :
    let args := [Some (SBase (ANat 7)); Some (SBase ANatTop)] in
    apsem (Contract.Div who) args (PErr (Contract.Blame who)) /\
    apsem (Contract.Div who) args (PBase (ANat 3)).
  Proof.
    split.
    - exists [SBase (Contract.VNat 7); SBase (Contract.VNat 0)].
      split; [repeat constructor | reflexivity].
    - exists [SBase (Contract.VNat 7); SBase (Contract.VNat 2)].
      split; [repeat constructor | reflexivity].
  Qed.
End FirstOrderContractParams.
