From Coq Require Import Lists.List.
From Coq Require Import Arith.PeanoNat.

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
   fresh base value, one of its operands unchanged (identity-like primitives,
   e.g. a monitor on success), or a failure. Because related values have the
   same shape, every instance is automatically compatible with the logical
   relation (see [pstep_V] in Refl.v), with no per-instance obligation.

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
| PErr : perr -> pout pval perr.   (* failure *)

Arguments PBase {pval perr} _.
Arguments PArg {pval perr} _.
Arguments PErr {pval perr} _.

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

Module NatPrim.

Inductive value :=
| VNat : nat -> value
| VBool : bool -> value.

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
| Add : op.

Definition IsEven := Test Even.
Definition IsOdd := Test Odd.
Definition IsZero := Test Zero.

Inductive error := BadOperands.

Definition eval (p : op) (vs : list (pshape value)) : pout value error :=
  match p, vs with
  | Lit n, [] => PBase (VNat n)
  | Test t, [SBase (VNat n)] => PBase (VBool (test_nat t n))
  | Add, [SBase (VNat n); SBase (VNat m)] => PBase (VNat (n + m))
  | _, _ => PErr BadOperands
  end.

Definition signature : PrimSig := {| prim := op; pval := value; perr := error |}.
Definition semantics : @PrimSem signature := {| psem := eval |}.

End NatPrim.

Module ContractPrim.

(* A party can name a component, but need not be the owner of the monitor.
   The semantics of [Eprim] attaches the monitor's elimination site to an
   error; it is not part of this label-independent payload. *)
Definition party := nat.

Inductive flat :=
| IsNat : flat
| Satisfies : NatPrim.test -> flat.

Inductive op :=
| Arith : NatPrim.op -> op
| Mon : flat -> party -> op.

Inductive error :=
| BadOperands : error
| Blame : party -> error.

Definition accepts (c : flat) (n : nat) : bool :=
  match c with
  | IsNat => true
  | Satisfies t => NatPrim.test_nat t n
  end.

Definition lift_arith {B} (o : pout B NatPrim.error) : pout B error :=
  match o with
  | PBase b => PBase b
  | PArg j => PArg j
  | PErr _ => PErr BadOperands
  end.

Definition eval (p : op) (vs : list (pshape NatPrim.value)) : pout NatPrim.value error :=
  match p with
  | Arith a => lift_arith (NatPrim.eval a vs)
  | Mon c q =>
      match vs with
      | [SBase (NatPrim.VNat n)] =>
          (* Copy the passing natural at the monitor's introduction site so
             the analysis can refine it even if the operand was [AVtop]. *)
          if accepts c n then PBase (NatPrim.VNat n) else PErr (Blame q)
      | [_] => PErr (Blame q)
      | _ => PErr BadOperands
      end
  end.

Definition signature : PrimSig :=
  {| prim := op; pval := NatPrim.value; perr := error |}.
Definition semantics : @PrimSem signature := {| psem := eval |}.

End ContractPrim.
