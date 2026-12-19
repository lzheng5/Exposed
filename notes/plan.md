# Primitives, Observations, and First-Order Contracts on the AAM Framework

Plan for extending the analysis framework in
`theories/SemAnnotate/AAM.v` with:

- abstraction over **primitive operations** (`Eprim`);
- a general **observation framework** (generalizing today's interactions);

and for four instances of the result: web assignment, an even/odd analysis,
may-alias analysis, and blame soundness for first-order contracts. All share
one source language and one framework; nothing is duplicated.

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
- **One language, one framework.** Web assignment, even/odd, may-alias and
  first-order contracts are all instances. The language is extended once, with a generic
  `Eprim` form; per-client content lives in the parameters.
- **`prim` is abstract, so `exp` depends on it.** Each instance has its own
  operator type. This is handled with Section `Context` parameters in the
  language files (`exp` takes `prim`, `bstep` takes `pstep`), not with a
  functor over the language. Only `AAM` is a functor, and it receives the
  primitive parameters together in one module type (see Step 1).
- **`Eprim` carries two labels (two webs)**, one for eliminating the operands
  and one for introducing the result.
- **Each language has its own `pstep`**, over its own tagged values
  (`LabeledANF`, `LambdaWeb`, `AAM`'s `cbstep`), with compatibility
  obligations between the versions that proofs relate.
- **Blame is an event, not a value.** Concretely it ends the run, as a result
  next to `CRes` and `COOT`. Abstractly it is only an entry in the observation
  set. There is no `AVBlame`: an abstract blame value would flow into stores,
  continuations and `ai_esc`, where a concrete blame never goes, and every
  rule would have to filter it out.
- **First-order contracts need no separate language.** A flat monitor is a
  primitive that may fail with blame. First-order contracts are base values.
  Guards and two-party blame are only needed for higher-order contracts.
- **No higher-order primitives.** A primitive never calls a function. Calling
  is a language form (`Eapp` / `Eletapp`), with its own fuel accounting and
  compatibility proof. Anything that must call a function, such as a guard
  for a higher-order contract, is a special language form, not a primitive.
- **Primitives see only the shape of their operands** (decided for `LambdaANF`,
  see [Status](#status-lambdaanf)): the whole of a base value, the tag and
  arity of a constructor value, and the arity of a closure. A primitive returns a fresh base
  value, a nullary constructor, one of its operands unchanged, or a failure. This is forced by the
  logical relation: `V` relates closures only by their behavior (and arity),
  so a primitive that looked inside a closure would not respect `V`. In
  return, compatibility with `V` is a theorem (`pstep_V`) rather than a
  per-instance obligation.
- **`SConstr` must not expose fields.** In `LambdaANF/Refl.v`, `V 0`
  relates constructors with equal tags and arities even when their fields
  differ (for example `Box 0` and `Box 1`). At `V (S i)` the fields are
  related at `i`, not at `S i`. If `psem` saw field shapes, it could
  distinguish the two boxes at index zero, which breaks `V_shape`, and with
  it `pstep_V`, which runs the same primitive on both sides. `Eproj`
  consumes a step before the program uses a field. Keeping the primitive
  view shallow also avoids walking nested values to check an outer header.
  This is a logical-relation and cost-accounting choice, not a Coq
  positivity restriction. A contract on constructor fields would have to be
  checked by ordinary code (`Eproj` plus a call), not by a primitive.
- **Boolean results use nullary constructors.** `IsEven`, `IsOdd`, and
  `IsZero` return `PConstr0`, so ordinary `Ecase` can branch on them. `BOOL_TAGS`
  supplies distinct true and false tags. Use the same tag module throughout a
  linked program and reserve those tags for booleans. A nullary result has no
  constructor fields to allocate.

| Instance              | `prim`                         | Abstract values | Observation                      |
|-----------------------|--------------------------------|-----------------|----------------------------------|
| Web assignment        | `Empty_set`                    | none            | eliminations `(l_intro, l_elim)` |
| Even/odd              | numerals, `add1`, …            | parity lattice  | none                             |
| May-alias             | `Empty_set`                    | none            | none (derived query on `ai_str`) |
| First-order contracts | numerals, arithmetic, `Lit c`, `Mon q` | exact nat/contract | failures: blame `(m, q)`         |

Web assignment uses `Empty_set` rather than `unit`: `Eprim` then has no terms,
and its cases are vacuous, instead of one operator with no meaning.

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

Add one generic form `Eprim x l_i l_e p ys k` to `LabeledANF` (and
`Eprim x w_i w_e p ys k` to `LambdaWeb`): apply operator `p` to the operands
`ys`, bind the result to `x`, continue with `k`. It has the same shape as
`Econstr` / `Eproj`, so `acheck` and `cbstep` each get one generic rule, plus a
failure rule, rather than one rule per operator. Every induction over `exp`,
`acheck` and `cbstep` gains one case, close to the existing `Econstr` /
`Eproj` cases.

### Two labels (two webs)

Every existing form plays one role: `Econstr` / `Efun` introduce, `Eapp` /
`Eproj` / `Ecase` eliminate. A primitive does both: it eliminates its operands
and introduces its result.

- `l_e` is where every operand is eliminated: interactions
  `(label_of v, l_e)`. In `LambdaWeb`, each operand must be tagged `w_e`, as
  `BStep_proj` / `BStep_case` / `BStep_app` match the value's tag against the
  site's web.
- `l_i` tags the result: `AVbase l_i b`, `Tag w_i (Vbase n)`.

With a single label, the site would be both an elimination node and an
introduction node, and web assignment would merge the operands' web with the
result's web (for `x + y`, an unboxed operand would force an unboxed result).

All operands share `l_e`, which puts operands from different webs into one
web. That is right when the operator needs one representation for all its
operands. A list of elimination labels, one per operand, is the finer option
if ever needed. Both labels must be fresh: `has_label` and `unique_label`
count both.

**There is no purely eliminating primitive.** Without effects, a primitive
must hand something back, so its result is always introduced. The other
direction does occur: a literal has no operands, so `l_e` is vacuous. A
vacuous label (an unconstrained web in `LambdaWeb`) costs nothing.

**Identity-like primitives** (a monitor on success) return their operand. If
the rule retagged the result, the operand's tag `w_e` would silently become
`w_i`, a representation change that `LambdaWeb` has no coercion for. The
language's `pstep` therefore either returns the operand unchanged, tag and
all (so `l_i` / `w_i` is vacuous for that primitive), or requires
`w_e = w_i`. Returning the operand unchanged is cleaner: it adds no constraint
for web assignment.

### A separate `pstep` per language

Each language takes its own concrete semantics for primitives, over its own
tagged values:

| Development      | Tagged value           | `pstep` over        |
|------------------|------------------------|---------------------|
| `LabeledANF`     | `TAG label val`        | `list wval`         |
| `LambdaWeb`      | `TAG web val`          | `list wval`         |
| `AAM` (`cbstep`) | `CTAG A (c, l) cval`   | `list clval`        |

Taking tagged values lets `pstep`:
- inspect any operand, not only base values (`Mon int?` must fail on a
  closure);
- return an operand unchanged, keeping its tag (identity-like primitives);
- build a fresh base value or a nullary constructor tagged at the introduction site.

A `Context` can be declared partway through a Section, after the value
inductive, so `pstep : label → prim → list wval → …` (a web instead of a
label in `LambdaWeb`: the introduction tag for a fresh result) is legal;
closing the Section makes it depend on `prim` and `pval` automatically.

The cost is one compatibility obligation per pair of semantics that are
related by a proof:
- `AAM`'s `pstep` and `LabeledANF`'s `pstep` agree after erasing the
  analysis-result tags (wherever `cbstep` is related to `bstep`);
- `LambdaWeb`'s `pstep` and `LabeledANF`'s `pstep` agree under the
  label-to-web assignment (for the web-assignment equivalence).

For each instance these should be direct, since the three versions differ
only in the tags they carry.

### How the parameters are passed

Because `prim` is abstract, `exp` depends on it, and so does everything that
mentions `exp`. Two layers:

- **Language files** (`LabeledANF`, `LambdaWeb`, `Label`, `WebAssignANF`, …):
  the parameters are type classes, brought into each Section with
  `` Context `{Σ : PrimSig} `{PS : @PrimSem Σ}. `` `PrimSig` bundles the types
  (`prim`, `pval`, `pfail`); `PrimSem` gives `psem`. `exp` and `val` depend
  only on `Σ`, and `bstep` also depends on `PS`. Section variables do not
  cross files, so each file repeats that one `Context` line. The change is
  mechanical but touches every file. This refactoring is wanted independently
  of this plan.
  - *Why type classes, not plain implicit `Context {prim pval pfail : Type}`:*
    with plain implicits, `prim` is found only by unification, which fails on
    terms that mention no `prim`, such as `occurs_free (Eapp f xs)` ("cannot
    infer the implicit parameter prim"). Every file would then need local
    notations (`Local Notation exp := (@exp prim)`, …) plus type ascriptions.
    With classes, instance resolution picks up the Section's `Σ`, so no
    notations or ascriptions are needed.
  - One instance in scope at a time. That is enough as long as the languages
    a proof relates share the same `Σ`.
- **`AAM`**: still the only functor. It takes a second module argument,
  `Module AAM (Import P : AAM_PARAMS) (Import Q : PRIM_PARAMS)`, and works
  over `exp Q.prim`. `prim` and `aprim` cannot be split between a Context
  parameter and the module types, since the type of `aprim` mentions `prim`
  and a module type cannot refer to a Section variable. The soundness
  obligation relates `AAM`'s `pstep` and `aprim`, so they live in the same
  place.

`PRIM_PARAMS` supplies:

- `prim`, the operators;
- `pval`, concrete base values (integers, for the instances here), and
  `apval`, abstract base values with a top element `aptop`, with
  `approx_pval : apval → pval → Prop` (`approx_pval aptop` covers every base value);
- `AAM`'s concrete semantics, over `cbstep`'s tagged values:
  `pstep : label → prim → list clval → Ok v | Fail f` (the label is `l_i`,
  for tagging a fresh result);
- an abstract semantics `aprim : label → prim → list aval → avals × failures`,
  giving the possible values and the possible failures;
- soundness: if the abstract operands approximate the concrete ones, then
  `aprim` covers the concrete outcome (value via `approx_val`, failure via
  the failure set).

Each instance is a small module implementing `PRIM_PARAMS`, followed by
`Module A := AAM P Q`. Applying a functor does not re-check proofs. For web
assignment (`prim := Empty_set`), every `pstep` and `aprim` is an elimination
of the empty type. An instance that does not care about an operator says
explicitly what happens (normally "returns `top`" or "fails"); a default
module keeps instances short.

Use `<:` for the module types so the definitions inside stay visible. Fall
back to a Section `Context` record inside the functor body (a Section inside a
Module is allowed) if stacking functor arguments becomes awkward.

### Changes to the framework

- `aval` gains `AVbase : label → apval → aval`, tagged with the introduction
  label `l_i`, so the interaction instance can say which site introduced a
  value a later primitive eliminates. Instances that don't care ignore the
  label. The relation keeps one shape:
  `approx_val' A (AVbase l b) (CVbase n) := approx_pval b n`.
- `cval` (and `val` in the language files) gains base values
  `CVbase : pval → cval`; `cres` gains a failure result `CFail f`.
- For an operand returned unchanged, the abstract result must approximate
  the operand's actual tagged value, so `aprim` returns the operand's
  abstract value set.
- **Open world.** Operands from outside the component are `AVtop`; `aprim`
  must handle them (an arithmetic operator on `AVtop` yields `aptop` and
  may fail). The foreign-value validation of `Cbstep_proj`
  (`c' <> c -> … ∈ ai_esc A'`) carries over to operands.
- **Infinite-height domains are free.** `acheck` checks a result rather than
  computing a fixpoint, so soundness never needs widening. Intervals and
  constant propagation are sibling instances of parity.

Every proof that destructs `aval` is touched once.

### Status: LambdaANF

`theories/LambdaANF/ANF.v` and `Refl.v` have `Eprim` (written, not yet
checked in Coq). This is the unlabelled language, so `Eprim x p ys k` carries
no labels.

- `PrimSem` supplies `psem : prim → list (pshape pval) → pout pval perr`,
  where `pshape` is `SBase n | SConstr c arity | SFun arity` and `pout` is
  `PBase n | PArg j | PErr f | PConstr0 t`. `pstep` is derived from it:
  `PArg j` returns operand `j` unchanged, and `PConstr0 t` makes a constructor
  with tag `t` and no fields.
- `val` gains `Vbase`, `res` gains `Fail`. A call whose body fails propagates
  the failure (`BStep_letapp_Fail`).
- Value relation: `Vbase n1 ~ Vbase n2` iff `n1 = n2`, and `Fail f1 ~ Fail f2`
  iff `f1 = f2`. Related values have the same shape (`V_shape`), so
  `pstep_V` and `prim_compat` hold for every instance.
- Not decided yet: whether the labelled languages and `AAM` derive their
  `pstep` from the same shared `psem`. Doing so would make the cross-language
  compatibility obligations above (nearly) free.
- Downstream `LambdaANF` / `TrivialAnnotate` files are not updated yet.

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

- `apval`: `⊥ | Even | Odd | Int | ⊤`, or a product with integer-ness if it
  is shared with contracts (Step 4).
- Abstract arithmetic: `even + odd = odd`, `x + 1` flips parity, and so on,
  each with its soundness obligation.
- Observation: empty. The client theorem is store soundness:
  `approx_vals (ai_str A (alloc x δ)) v`.
- Open question: whether a primitive applied to a non-integer is predicted as
  a failure or excluded by assumption.

Optional extension: **dead-branch elimination**, with an observation recording
which branches of an `even?` test can be taken.

## Step 3b: May-alias

A client of the existing store result. It needs no primitives
(`prim := Empty_set`) and no observation, so it does not wait for Step 2.

Aliasing arises from value flow alone: arguments to parameters, results to
`let` binders, constructor fields to `Eproj`. Values in `ai_str` already carry
their introduction label, so the pairs are a derived query, not an observation:

```
may_alias A x y :=
     labels(ai_str(addr x)) ∩ labels(ai_str(addr y)) ≠ ∅
  ∨ (AVtop ∈ ai_str(addr x) ∧ escaped_or_top y)
  ∨ (AVtop ∈ ai_str(addr y) ∧ escaped_or_top x)
```

`escaped_or_top y` means `y` holds `AVtop` or one of its labels is in
`ai_esc`. The last two clauses are the open-world part: a context value may be
any value we escaped, or another context value. Granularity is allocation-site
(per `(addr, label)` under kCFA).

- **Soundness.** If x and y concretely hold values with the same tag
  `(c, l)`, then `may_alias A x y`. The useful form is the contrapositive:
  if the query says no, the values come from different sites, hence are
  different allocations. This needs no dynamic identity in `cbstep`: the
  claim is about tags, and the imprecision (same-site allocations) costs
  precision, not soundness. It is a corollary of `approx_val` plus the
  `AVtop` / `ai_esc` handling.
- **Only the may direction.** "Provably distinct" is the direction clients
  need, and it comes from may-alias. Must-alias is not needed (see
  [Later](#later)).
- The language is pure, so aliasing is not semantically observable. The
  theorem is about sharing of introduction sites, not about a heap.

## Step 4: First-order contracts

### Monitors

A monitor is a primitive: `Eprim x l_i m (Mon q) [c; y] k`.

- `c` is a variable holding a first-class flat contract (`int?`, `even?`, …).
  It is a base value, introduced by the primitive `Lit c`. Contracts are
  first-order data, so a primitive may inspect them.
- `q` is the party to blame. One party is enough: the `(pos, neg)` pair only
  exists so that arrow contracts can swap parties on the domain, and a flat
  check only ever blames whoever supplied the value.
- The monitor site is the elimination label `m` (where the operand is
  checked); blame at `m` is owned by the component containing the `Eprim`.
- Concretely: if `y`'s value satisfies `c`, bind `x` to it and continue;
  otherwise fail with `CFail (m, q)`.
- On success, `pstep` returns a non-base operand unchanged (tag and all), and
  returns a fresh copy tagged at `l_i` for a base operand (see below).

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
- **An `arrow` contract value** is unnecessary: arrow contracts are compiled
  away into flat monitors.

### Abstract monitors and refinement

`aprim (Mon q)` on an abstract contract `c` and target:

- passes only, if every concrete value it stands for satisfies `c`;
- blames `(m, q)` only, if none does;
- does both otherwise, which is always the case for `AVtop`.

On the pass branch it returns the **refined** value when the lattice can
express `c`: `aprim (Mon int? q) [AVtop]` passes with an integer abstract value
and blames `(m, q)`. `x` lives at its own address, so the refinement stays on
that path.

This is why a passing monitor copies a base operand rather than returning it
unchanged. An operand returned unchanged keeps its tag, so its abstract value
must approximate that tag: for an operand from the context that is `AVtop`,
and the refinement would be lost. A fresh copy tagged at `l_i` can be
approximated by the refined `AVbase l_i int`. Copying an integer is
unobservable, so nothing is lost concretely. The contract domain is
independent of parity: it tracks a natural exactly (`ANat n`), any natural
(`ANatTop`), an exact contract, or top.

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

### Optional: monitor erasure

A simple transformation on top of the blame result: if `(m, q) ∉ ai_blame A`
for a monitor site `m` of the component (for every `q` the site can blame),
the monitor can never fail, so replace it by its operand. This follows
directly from the analysis. Remaining proof obligations:
- the check is otherwise unobservable (it terminates, no effects);
- a passing monitor copies a base operand (Step 4), so the replacement
  changes only the introduction label, which must not matter to the
  web assignment / interaction results of the transformed program.

It only removes monitors whose operand is already known to pass. Repeated
checks of an unrefined operand are not handled (see Later).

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
- **Path-sensitive refinement / abstract counting.** After
  `x = mon[c] y` passes, `y` itself is known to satisfy `c`, but the widened,
  flow-insensitive store keeps `ai_str(y)` unrefined (only the fresh copy `x`
  is refined). Fixing this also enables erasing a repeated monitor on `y`.
  Two routes:
  - a per-abstract-state refinement overlay (SCV's refinement of the abstract
    heap), which gives up part of the widened store, so best in a forked copy
    together with summarization;
  - narrowing an address in the shared store, which is a strong update and is
    sound only for a singleton address: abstract counting.
  Must-alias is not a separate analysis here: it follows from counting
  (both addresses singletons plus evidence they hold the same value), and
  within one function body the overlay route needs neither.
- Dead-branch elimination for even/odd (Step 3).
