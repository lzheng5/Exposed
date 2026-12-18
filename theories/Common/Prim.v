From Coq Require Import Lists.List.
From Coq Require Import Arith.PeanoNat.
From Coq Require Import PArith.BinPos.

From Common Require Import Base.

Import ListNotations.

(* Primitives *)

(* The language is parameterized by
   - [PrimSig] : the types [prim] (operators), [pval] (base values) and
                 [perr] (failure payloads, e.g. blame);
   - [PrimSem] : the meaning of each operator, [psem].

   Both are type classes so that the parameters are found by instance
   resolution, not unification: inside a Section with
     Context `{Σ : PrimSig} `{PS : @PrimSem Σ}.
   a bare [exp], [val], [res] or [Eapp f xs] elaborates without annotations,
   even when no argument mentions a [prim] (e.g. [occurs_free (Eapp f xs)]).
   The classes are shared by every language that has primitives (LambdaANF,
   LabeledANF, ...), hence they live in Common.
   [exp] and [val] depend only on [Σ]; [bstep] also depends on [PS].

   As a standard practice, primitives should only be first-order.

   A primitive only sees the *shape* of its operands: a base value in full, a
   constructor value's tag and arity, a closure's arity. It answers with a
   fresh base value, a nullary constructor, one of its operands unchanged,
   or a failure. A nullary constructor has no fields to allocate. Because
   related values have the same shape, every instance is automatically
   compatible with the logical relation (see [pstep_V] in Refl.v).

   No higher-order primitives. [psem] is a pure function on shapes: it can test
   that an operand is a closure (and its arity), or return it unchanged, but it
   cannot call it. Calling is a language form ([Eapp] / [Eletapp]), with its own
   fuel accounting and its own compatibility proof. The shape restriction is
   also forced by the logical relation: [V] relates closures only by their
   behavior (and arity), so a primitive that inspected a closure's environment
   or body would break [pstep_V]. Anything that must call a function (e.g. a
   guard for a higher-order contract) is a special language form, not a
   primitive. *)

Inductive pshape (pval : Type) : Type :=
| SBase : pval -> pshape pval
| SConstr : ctor_tag -> nat -> pshape pval
| SFun : nat -> pshape pval.

Arguments SBase {pval} _.
Arguments SConstr {pval} _ _.
Arguments SFun {pval} _.

Inductive pout (pval perr : Type) : Type :=
| PBase : pval -> pout pval perr     (* a fresh base value *)
| PArg : nat -> pout pval perr         (* the j-th operand, unchanged *)
| PErr : perr -> pout pval perr     (* failure *)
| PConstr0 : ctor_tag -> pout pval perr.

Arguments PBase {pval perr} _.
Arguments PArg {pval perr} _.
Arguments PErr {pval perr} _.
Arguments PConstr0 {pval perr} _.

Class PrimSig :=
  { prim : Type;
    pval : Type;
    perr : Type }.

Class PrimSem `{Σ : PrimSig} :=
  { psem : prim -> list (pshape pval) -> pout pval perr }.

Module NoPrim.

(* The trivial instance: a language without primitives. Usable with any
   language parameterized by [PrimSig] / [PrimSem] (LambdaANF, LabeledANF, ...)
   and by the analyses over them. *)
Definition signature : PrimSig :=
  {| prim := Datatypes.Empty_set;
     pval := Datatypes.Empty_set;
     perr := Datatypes.Empty_set |}.

Definition semantics : @PrimSem signature :=
  {| psem := fun (p : @prim signature) _ => match (p : Datatypes.Empty_set) with end |}.

End NoPrim.

(* Use the same pair throughout a linked program. The frontend reserves the
   tags for booleans; distinctness here only distinguishes true from false. *)
Module Type BOOL_TAGS.
  Parameter tag_true : ctor_tag.
  Parameter tag_false : ctor_tag.
  Axiom tag_bool_distinct : tag_true <> tag_false.
End BOOL_TAGS.

Module BoolCodec (BT : BOOL_TAGS).

Definition tag_of_bool (b : bool) : ctor_tag :=
  if b then BT.tag_true else BT.tag_false.

Definition pout_of_bool {V F} (b : bool) : pout V F :=
  PConstr0 (tag_of_bool b).

Definition bool_of_pshape {V} (s : pshape V) : option bool :=
  match s with
  | SConstr t 0 =>
      if Pos.eqb t BT.tag_true then Some true
      else if Pos.eqb t BT.tag_false then Some false
      else None
  | _ => None
  end.

Lemma bool_of_pshape_tag {V} b :
  @bool_of_pshape V (SConstr (tag_of_bool b) 0) = Some b.
Proof.
  assert (Hneq : Pos.eqb BT.tag_false BT.tag_true = false).
  { apply Pos.eqb_neq. intro H. apply BT.tag_bool_distinct. now symmetry. }
  destruct b; cbn [tag_of_bool bool_of_pshape].
  - now rewrite Pos.eqb_refl.
  - now rewrite Hneq, Pos.eqb_refl.
Qed.

End BoolCodec.

(* The syntax and base values do not depend on the encoding of booleans.
   The arithmetic and contract packages can thus share these types. *)
Module NatSyntax.

Inductive value := VNat : nat -> value.

Inductive test := Even | Odd | Zero.

Definition test_nat (t : test) (n : nat) : bool :=
  match t with
  | Even => Nat.even n
  | Odd => negb (Nat.even n)
  | Zero => Nat.eqb n 0
  end.

Inductive op :=
| Lit : nat -> op
| Test : test -> op
| Add : op
| Div : op.

Definition IsEven := Test Even.
Definition IsOdd := Test Odd.
Definition IsZero := Test Zero.

Inductive error := BadNatOperands | DivisionByZero.

End NatSyntax.

Module NatPrim (BT : BOOL_TAGS).
Include NatSyntax.
Include BoolCodec BT.

(* Guard zero explicitly: Coq's [Nat.div] is total. *)
Definition eval_div (n d : nat) : pout NatSyntax.value NatSyntax.error :=
  match d with
  | 0 => PErr NatSyntax.DivisionByZero
  | S _ => PBase (NatSyntax.VNat (Nat.div n d))
  end.

Definition eval (p : NatSyntax.op) (vs : list (pshape NatSyntax.value))
    : pout NatSyntax.value NatSyntax.error :=
  match p, vs with
  | NatSyntax.Lit n, [] => PBase (NatSyntax.VNat n)
  | NatSyntax.Test t, [SBase (NatSyntax.VNat n)] => pout_of_bool (NatSyntax.test_nat t n)
  | NatSyntax.Add, [SBase (NatSyntax.VNat n); SBase (NatSyntax.VNat m)] =>
      PBase (NatSyntax.VNat (n + m))
  | NatSyntax.Div, [SBase (NatSyntax.VNat n); SBase (NatSyntax.VNat d)] =>
      eval_div n d
  | _, _ => PErr NatSyntax.BadNatOperands
  end.

Definition signature : PrimSig :=
  {| prim := NatSyntax.op; pval := NatSyntax.value; perr := NatSyntax.error |}.

(* Need to refine surface types to the underlying type *)
Definition semantics : @PrimSem signature.
Proof. refine {| psem := _ |}. cbn [prim pval perr signature]. exact eval. Defined.

End NatPrim.

Module ContractPrim (BT : BOOL_TAGS).
Module Nat := NatPrim BT.

(* A party can name a component, but need not be the owner of the monitor.
   The semantics of [Eprim] attaches the monitor's elimination site to an
   error; it is not part of this label-independent payload. *)
Definition party := nat.

(* First-order contracts, as first-class data. Each form inspects only the
   shape of its operand. Booleans are nullary constructors, so [CBool] is a
   shape test, not a base-value test. *)
Inductive contract :=
| CAny                                  (* accepts anything *)
| CNat                                  (* a natural *)
| CBool                                 (* a boolean constructor *)
| CSatisfies (t : Nat.test)             (* a natural passing [t] *)
| CArity (n : nat)                      (* a closure of arity [n] *)
| CTag (tag : ctor_tag) (arity : nat)   (* a constructor, tag and arity *)
| CAnd (l r : contract)
| COr (l r : contract)
| CNot (c : contract).

(* Contracts are base values, next to naturals. *)
Inductive value :=
| VNat : nat -> value
| VContract : contract -> value.

(* [who] is used when arithmetic reports division by zero. [Mon who] takes
   [contract; target]. *)
Inductive op :=
| Arith (a : Nat.op) (who : party)
| Lit (c : contract)
| Mon (who : party).

Definition Div (who : party) : op := Arith Nat.Div who.

Inductive error :=
| BadOperands : error
| Blame (who : party).

Fixpoint accepts (c : contract) (s : pshape value) : bool :=
  match c with
  | CAny => true
  | CNat => match s with SBase (VNat _) => true | _ => false end
  | CBool => match Nat.bool_of_pshape s with Some _ => true | None => false end
  | CSatisfies t =>
      match s with SBase (VNat n) => Nat.test_nat t n | _ => false end
  | CArity n =>
      match s with SFun m => PeanoNat.Nat.eqb n m | _ => false end
  | CTag t n =>
      match s with
      | SConstr t' m => andb (Pos.eqb t t') (PeanoNat.Nat.eqb n m)
      | _ => false
      end
  | CAnd l r => andb (accepts l s) (accepts r s)
  | COr l r => orb (accepts l s) (accepts r s)
  | CNot c => negb (accepts c s)
  end.

(* Arithmetic sees a contract operand as a non-natural shape. *)
Definition arith_shape (s : pshape value) : pshape Nat.value :=
  match s with
  | SBase (VNat n) => SBase (Nat.VNat n)
  | SBase (VContract _) => SFun 0
  | SConstr t k => SConstr t k
  | SFun k => SFun k
  end.

Definition of_nat (v : Nat.value) : value :=
  match v with Nat.VNat n => VNat n end.

Definition lift_arith {B V} (lift : B -> V) (who : party)
    (o : pout B Nat.error) : pout V error :=
  match o with
  | PBase b => PBase (lift b)
  | PArg j => PArg j
  | PErr Nat.BadNatOperands => PErr BadOperands
  | PErr Nat.DivisionByZero => PErr (Blame who)
  | PConstr0 t => PConstr0 t
  end.

Definition eval (p : op) (vs : list (pshape value)) : pout value error :=
  match p, vs with
  | Arith a who, _ =>
      lift_arith of_nat who (Nat.eval a (map arith_shape vs))
  | Lit c, [] => PBase (VContract c)
  | Mon who, [SBase (VContract c); s] =>
      if accepts c s then
        (* Copy a passing base value at the monitor's introduction site so
           the analysis can refine it even if the operand was [AVtop].
           Return anything else unchanged. *)
        match s with SBase v => PBase v | _ => PArg 1 end
      else PErr (Blame who)
  | _, _ => PErr BadOperands
  end.

Definition signature : PrimSig :=
  {| prim := op; pval := value; perr := error |}.
Definition semantics : @PrimSem signature.
Proof. refine {| psem := _ |}. cbn [prim pval perr signature]. exact eval. Defined.

End ContractPrim.
