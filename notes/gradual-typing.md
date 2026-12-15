# Primitives, Observations, and First-Order Contracts on the AAM Framework

Plan for extending the analysis framework in
`theories/SemAnnotate/AAM.v` with:

- abstraction over **primitive operations** (`Eprim`);
- a general **observation framework** (generalizing today's interactions);

and for three instances of the result: web assignment, an even/odd analysis,
and blame soundness for first-order contracts. All three share one source
language and one framework; nothing is duplicated.

## Goal

Soundness theorems stated **compositionally with respect to linking**: the
analysis of a component is checked against an arbitrary context (`AVtop`,
`ai_esc`, `escapes_ok`), so its predictions hold under every linking, not just
for one closed program.

The target client is **blame soundness** for first-order contracts: blame
raised at a monitor site owned by a component is predicted by that
component's analysis.

Out of scope for now (see [Later](#later)):
- higher-order contracts (guards);
- SCV's tricks for trimming spurious results (summarization, path-sensitive
  refinement of the store);
- an SMT / solver oracle.

## Settled design decisions

- **Two independent parameters.** The framework varies along two axes:
  - *primitive values and operations*: what the analysis computes with
    (`even + odd = odd`);
  - *observations*: events at labelled sites that the client theorem is
    about, and that the store does not capture.
- **One language, one framework.** Web assignment, even/odd and first-order
  contracts are all instances. The language is extended once, with a generic
  `Eprim` form; per-client content lives in the parameters.
- **Blame is an event, not a value.** Concretely it ends the run, as a result
  next to `CRes` and `COOT`. Abstractly it is only an entry in the observation
  set. There is no `AVBlame`: an abstract blame value would flow into stores,
  continuations and `ai_esc`, where a concrete blame never goes, and every
  rule would have to filter it out.
- **First-order contracts need no separate language.** A flat monitor is a
  primitive that may fail with blame. Guards, contract values and two-party
  blame are only needed for higher-order contracts.

| Instance              | Primitive values | Observation                         |
|-----------------------|------------------|-------------------------------------|
| Web assignment        | none             | eliminations `(l_intro, l_elim)`    |
| Even/odd              | parity lattice   | none                                |
| First-order contracts | shared lattice   | failures: blame `(m, q)`            |

## What is reused unchanged

- The AAM parameters `AAM_PARAMS`: `time`, `addr`, `kaddr`, `alloc`, `tick`,
  `kalloc`, and the 0CFA / kCFA / pushdown-for-free instances.
- The widened global value store (`ai_str`) and the return store (`ai_ret`).
- `aapply` / `aproj` and the open-world treatment of the unknown context:
  `AVtop`, `ai_esc`, and the value-flow part of `escapes_ok`.
- Constructor and function values (`AVconstr`, `AVfun`).
- Labels as call-site / introduction / elimination identifiers. They also
  identify monitor sites.

`ai_int` is purely an output. Value-flow soundness rests on `ai_str`,
`ai_ret`, `ai_esc` and the escape part of `escapes_ok`; the `CTAG` case of
`approx_val` uses `ai_esc`, not `ai_int`. The uses of `ai_int` are all
interaction-specific: the `l_top_elim` clause of `escapes_ok`, the side
conditions at application and case/projection sites, the `ai_int` premises of
the foreign-call and foreign-constructor rules of `cbstep`, `approx_int`, and
the handover lemmas. They become the interaction instance of the observation
parameter. (Checked by reading the uses, not yet by removing them.)

## Step 1: `Eprim` and the primitive parameter

Add one generic form `Eprim x l op ys k` to `LabeledANF`: apply operator `op`
to the operands `ys` at site `l`, bind the result to `x`, continue with `k`.
Literals are operators with no operands. It has the same shape as `Econstr` /
`Eproj`, so `acheck` and `cbstep` each get one generic rule, plus a failure
rule, rather than one rule per operator. Every induction over `exp`, `acheck`
and `cbstep` gains one case, close to the existing `Econstr` / `Eproj` cases.

The parameter (working name `PRIM_PARAMS`) supplies:

- `op`, the operators;
- `bval`, abstract base values with a top element, and
  `γ : bval → Z → Prop` (`γ top` = every integer);
- a concrete semantics `op_sem : op → list cval → Ok v | Fail f`;
- an abstract semantics `aop : label → op → list aval → avals × failures`,
  giving the possible values and the possible failures;
- soundness: if the abstract operands approximate the concrete ones, then
  `aop` covers the concrete outcome (value via `approx_val`, failure via the
  failure set).

Changes to the framework:

- `aval` gains `AVbase : label → bval → aval`. Base values are tagged with
  their introduction site (the `Eprim` that produced them), so the interaction
  instance can say which site introduced a value a later primitive
  eliminates. Instances that don't care ignore the label. The relation keeps
  one shape: `approx_val' A (AVbase l b) (CVint n) := γ b n`.
- `cval` gains integers; `cres` gains a failure result `CFail f`.
- **Open world.** Operands from outside the component are `AVtop`; `aop`
  must handle them (an arithmetic operator on `AVtop` yields `bval` top and
  may fail). The foreign-value validation of `Cbstep_proj`
  (`c' <> c -> … ∈ ai_esc A'`) carries over to operands.
- **Infinite-height domains are free.** `acheck` checks a result rather than
  computing a fixpoint, so soundness never needs widening. Intervals and
  constant propagation are sibling instances of parity.

Every proof that destructs `aval` is touched once.

## Step 2: Observation parameter

Observations are generated by two kinds of event:

- **eliminations**: a rule consumes a value (application, case, projection,
  each operand of a primitive), carrying the value's introduction label and
  the elimination site;
- **failures**: a primitive fails at its site.

The parameter (working name `OBS_PARAMS`) supplies:

- an observation type and the abstract observation set in
  `analysis_result` (the generalization of `ai_int`);
- what each kind of event records;
- how a concrete observation is approximated;
- which component owns an observation, for linking: the color of the site
  where the event happened (`c` in `approx_int c` today).

The theorem has the same shape for every instance: every event a component's
code produces at a site it owns is in that component's predicted set.

Order: prove even/odd first with a fixed empty observation, then factor the
parameter out once there are concrete instances side by side. Factoring
reshapes the existing interaction proofs into the interaction instance.

## Step 3: Even/odd

The minimum the paper needs: show how primitives are abstracted.

- `bval`: `⊥ | Even | Odd | Int | ⊤`, or a product with integer-ness if it
  is shared with contracts (Step 4).
- Abstract arithmetic: `even + odd = odd`, `x + 1` flips parity, and so on,
  each with its soundness obligation.
- Observation: empty. The client theorem is store soundness:
  `approx_vals (ai_str A (alloc x δ)) v`.
- Open question: whether a primitive applied to a non-integer is predicted as
  a failure or excluded by assumption.

Optional extension: **dead-branch elimination**, with an observation recording
which branches of an `even?` test can be taken.

## Step 4: First-order contracts

### Monitors

A monitor is a primitive: `Eprim x m (Mon c q) [y] k`.

- `c` is a built-in flat contract (`int?`, `even?`, …) and is a static
  argument of the operator, so contracts are not values.
- `q` is the party to blame. One party is enough: the `(pos, neg)` pair only
  exists so that arrow contracts can swap parties on the domain, and a flat
  check only ever blames whoever supplied the value.
- The monitor site is the `Eprim` label `m`.
- Concretely: if `y`'s value satisfies `c`, bind `x` to it and continue;
  otherwise fail with `CFail (m, q)`.

### Contracts on functions

A function contract with flat domain and range (`int? → int?`) compiles into
flat monitors placed in the **provider's** code:

```
fun f x =
  let x' = mon[int?, blame caller] x in
  let r  = <body with x'> in
  let r' = mon[int?, blame f] r in
  r'
```

The checks run on every call to `f`, wherever `f` has flowed, so the source
language stays fully higher-order and functions flow freely. The range check
is the `let` after an `Eletapp` and uses the existing return-store machinery;
the only cost is that a contracted call is not a tail call.

What is not expressible: contracts that put a function contract on an
argument or result, such as `(int? → int?) → int?`. Those need guards.

### Why no other mechanisms

- **Guards** delay checks on a value whose behavior is only visible when it is
  called. Flat predicates are decided immediately, and function contracts are
  compiled to fixed places.
- **A range-check continuation** is only needed when applying a guard. Here
  the range check is ordinary ANF code.
- **Contract values** and an `arrow` constructor are unnecessary: `c` is
  static syntax and arrow contracts are compiled away.

### Abstract monitors and refinement

`aop (Mon c q)` on an abstract operand:

- passes only, if every concrete value it stands for satisfies `c`;
- blames `(m, q)` only, if none does;
- does both otherwise, which is always the case for `AVtop`.

On the pass branch it returns the **refined** value when the lattice can
express `c`: `aop (Mon int? q) [AVtop]` passes with an integer abstract value
and blames `(m, q)`. `x` lives at its own address, so the refinement stays on
that path. Sharing one lattice between even/odd and contracts (integer-ness,
parity, top) makes this available.

This fixes the precision problem of a refinement-free analysis. For
`f : int? → int?`, `f x = x + 1`:
1. the entry check refines `x` to an integer;
2. so `+` yields an integer;
3. so the range check provably passes, and no blame on `f` is predicted.

### Calling unknown functions

Calling `AVtop` may raise blame at a monitor inside the context. That blame is
owned by the context's monitor, and the context's analysis predicts it. Our
analysis only has to allow that the call might not return, which an
over-approximation of the returned values already does (as with OOT).

## Step 5: Blame soundness

Blame is the failure observation: the abstract set is
`ai_blame : Ensemble (label * party)`, pairs of (monitor site, blamed party).
`approx_res` gets a case: if `m` is owned by our color, a result
`CFail (m, q)` requires `(m, q) ∈ ai_blame A`.

**Per component.** If `acheck A δ β e R` and `escapes_ok A` hold, and `e`,
linked with any context, raises `blame m q` at a monitor site `m` owned by
`e`, then `(m, q) ∈ ai_blame A`.

**Linking.** If the components have disjoint labels, then blame raised in
`C₁ ⋈ C₂` is covered by `ai_blame A₁ ∪ ai_blame A₂`: blame raised at monitor
site `m` is predicted by the analysis of the component that contains `m`.

Both follow from the generic observation theorem of Step 2.

### Reading the result

- Every monitor sits in a known component: all checks of an export's contract
  are inside the exporter. The analysis that predicts a blame is the one for
  the component that **owns the monitor**, which may not be the blamed party.
  A bad argument passed into `C₁`'s exported `f` is caught by `C₁`'s domain
  check, and only `C₁`'s analysis sees it.
- "`C₁` is never blamed" therefore means: no `(m, C₁)` appears in the union
  of the analyses.
- Blame on the unknown context is expected and is not a loss of precision.
  The useful verdicts are of the form "the known component is never blamed".

## Open questions

- How many proofs in `AAM.v` destruct `exp` directly rather than going
  through `acheck` / `cbstep`. This is the real cost of adding `Eprim`.
- Whether primitive failure on ill-typed operands (`+` on a closure) and
  blame share one failure result with different payloads, or stay distinct
  ("blamed" vs "went wrong").

## Later

- **Higher-order contracts.** Needs a separate language and a fork of the
  framework, made from a stable point:
  - contracts as values, with an `arrow` constructor;
  - two blame parties, swapped on the domain check;
  - guarded closures (`AVguard`: contract, monitor label, parties): a new
    function value, with a guarded-application case in `aapply` /
    `aapply_one` and an `escapes_ok` clause for an escaping guard;
  - a continuation for the range check of a guarded tail call;
  - a check of how the foreign-call rules of `cbstep` interact with a guard
    coming from another component;
  - flat predicates written as user code, which must go through the call
    machinery.
- **Summarization** (SCV-style input/output summaries), which restructures
  the store; easier in a forked copy.
- An SMT-style oracle: `prove : refinement → contract → {Proved, Refuted,
  Unknown}`.
- **Erasing monitors**: a monitor whose `(m, q)` pairs are absent from
  `ai_blame` can be removed. This needs a separate argument that its check is
  otherwise unobservable (it terminates and has no effects).
- Dead-branch elimination for even/odd (Step 3).
