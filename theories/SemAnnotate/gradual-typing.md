# Gradual Typing / Soft Contract Verification on the AAM Framework

Plan for a case study: blame soundness for a contract language, built on the
analysis framework in `AAM.v`. An even/odd analysis comes first, as a simpler
warm-up client.

## Goal

A basic soft-contract analysis whose soundness theorem is **blame soundness**,
stated **compositionally with respect to linking**: the analysis of a
component is checked against an arbitrary context (`AVtop`, `ai_esc`,
`escapes_ok`), so its predictions hold under every linking, not just for one
closed program.

Neither client (even/odd, gradual typing) needs web assignment, so neither
needs the introduction/elimination interactions (`ai_int`).

Out of scope for now:
- SCV's tricks for trimming spurious results (summarization, path-sensitive
  refinement of the store);
- an SMT / solver oracle.

Both can be added later as new instances of the same framework.

## Two independent parameters

The framework varies along two axes:

- **Abstract values**: what the analysis computes with. Transfer functions
  run on them (`even + odd = odd`).
- **Observations**: what the analysis reports about events at labelled sites
  that the store does not capture. The current development observes
  interactions `(l_intro, l_elim)` for web assignment.

| Client         | Observation                     | Abstract base values |
|----------------|---------------------------------|----------------------|
| Web assignment | `(l_intro, l_elim)` interactions | trivial              |
| Even/odd       | none                            | parity               |
| Gradual typing | blame `(m, p)`                  | contract refinements |

Parity is a value-domain question, not an observation. Recording "this
variable receives an even integer" as an observation would require the
operands' parity at the primitive's site anyway, so the lattice would still
have to live in `aval`. For even/odd the client theorem is just store
soundness (`approx_vals (ai_str A (alloc x δ)) v`), with no observation.

Each client needs exactly one kind of observation, so observations are a
functor parameter rather than a sum type such as `Interact | Blame`.

## What is reused unchanged

- The AAM parameters `AAM_PARAMS`: `time`, `addr`, `kaddr`, `alloc`, `tick`,
  `kalloc`, and the 0CFA / kCFA / pushdown-for-free instances.
- The widened global value store (`ai_str`) and the return store (`ai_ret`).
- `aapply` / `aproj` and the open-world treatment of the unknown context:
  `AVtop`, `ai_esc`, `escapes_ok` (its value-flow part).
- Constructor and function values (`AVconstr`, `AVfun`). Only primitive values
  are generalized, except for the guarded closures of Step 5.
- Labels as call-site / introduction / elimination identifiers. They also
  identify monitor sites.

`ai_int` turns out to be purely an output. Value-flow soundness rests on
`ai_str`, `ai_ret`, `ai_esc` and the escape part of `escapes_ok`; the `CTAG`
case of `approx_val` uses `ai_esc`, not `ai_int`. The uses of `ai_int` are all
interaction-specific: the `l_top_elim` clause of `escapes_ok`, the side
conditions at application and case/projection sites, the `ai_int` premises of
the foreign-call and foreign-constructor rules of `cbstep`, `approx_int`, and
the handover lemmas. They become the interaction instance of the observation
parameter. (Checked by reading the uses, not yet by removing them.)

## Step 1: Integers and primitives

Extend `LabeledANF` with integer literals and primitive operations. The
current `exp` has only functions and constructors, and a Peano encoding does
not help: field-sensitive `AVconstr` points to field addresses and cannot
summarize "this chain has even length".

The language with integers and contracts (Step 4) is developed separately as
the next step.

## Step 2: Parametric abstract base values (even/odd)

Make the `AAM` functor take a module (working name `AVAL_PARAMS`):

- `bval`, an abstract base value with a top element;
- `γ : bval → Z → Prop`, with `γ top` = every integer;
- abstract primitives, each with a soundness obligation: if `γ b₁ n₁` and
  `γ b₂ n₂` then `γ (prim♯ b₁ b₂) (prim n₁ n₂)`.

`aval` gains `AVbase : bval → aval` alongside `AVtop`, `AVfun`, `AVconstr`.

- **No tags on integers.** Without web assignment an integer needs no
  introduction label: `approx_val (AVbase b) (CVint n) := γ b n`, whichever
  component produced it. Tags would only matter for interactions (a primitive
  site eliminates its operands and introduces its result).
- **Open world.** An integer from the context is `AVtop`; a primitive applied
  to `AVtop` yields `bval` top. Decide what a primitive on a non-integer does
  (stuck, an error outcome, or excluded by assumption). Gradual typing faces
  the same question.
- **Infinite-height domains are free.** `acheck` checks a result rather than
  computing a fixpoint, so soundness never needs widening. Intervals and
  constant propagation are sibling instances of parity.

Do this refactor before the CFA proofs grow further: every proof that
destructs `aval` has to be touched once. Add the `AVtop` refinement of Step 5
in the same pass to avoid touching them twice.

First instance: parity, with the empty observation.

## Step 3: Observation parameter

Factor the observation out of the framework (working name `OBS_PARAMS`):

- an observation type, and the abstract observation set in
  `analysis_result` (the generalization of `ai_int`);
- the abstract-side obligation at each site (what `acheck` and `escapes_ok`
  must include);
- how a concrete observation is approximated;
- which component owns an observation, for linking (`c` in `approx_int c`
  today; the monitor site's color for blame).

Instances:

- **Interactions**: the current development.
- **Empty**: even/odd; the client theorem is store soundness.
- **Blame**: gradual typing (Step 6).

Order: prove even/odd first with a fixed empty observation, then factor the
parameter out once there are two concrete instances side by side. Factoring
reshapes the interaction proofs, which are already done, into the interaction
instance.

## Step 4: Source language with primitive monitors

Extend the language of Step 1 with contracts and monitors as **primitive**
forms rather than a wrapper encoding, so that the proofs are directly about
contracts and do not go through a translation.

- Contracts: flat contracts (predicates, written as ANF code) and arrow
  contracts `c → d`.
- A monitor form `mon x l c (pos, neg) y k`: binds `x` to `y` guarded by `c`,
  at monitor site `l`, with blame parties `pos` / `neg`.
- A blame outcome `blame l p`: monitor site `l` blames party `p`.
- Concrete semantics: flat checks run the predicate; arrow monitors produce a
  guarded closure, and applying it checks the domain (swapping the parties)
  and then the range.
- The annotated semantics records blame as its observation; interactions are
  not needed.

## Step 5: Contract refinements and guarded closures

- `AVAL_PARAMS` gains a refinement on opaque values: `AVtop` becomes "unknown,
  known to satisfy `ρ`". Refinements may apply to values that turn out to be
  functions, not only integers.
- `AVguard`: a guarded closure carrying its contract, its monitor label, and
  its two blame parties. This is a new **function** value, so here the
  function side is touched after all: `aapply` / `aapply_one` need a
  guarded-application case, and `escapes_ok` a clause for an escaping guard.
- New `acheck` rules for monitors, flat checks, guarded application, and
  `blame`.

The labels that matter are syntactic monitor sites `m`, and the monitor label
carried by a guard (applying it must blame at the right `m`). They come from
the syntax and the guard value, not from tagging data.

### Instances

1. **Trivial (baseline).** No refinements. Every check on `AVtop` may fail.
   - Sound, and it already covers checks on known values, because flat
     predicates are ANF code that `acheck` evaluates abstractly.
   - Too imprecise for escaped functions. Their parameters are `AVtop`, so
     after the domain check passes the argument is still plain `AVtop`, and the
     range check may spuriously blame the component itself (for example
     `f : int? → int?`, `f x = x + 1`).
   - CFA is this instance (with the interaction observation), and the existing
     CFA proofs should carry over.

2. **Syntactic refinement (first non-trivial instance).** No solver.
   - A refinement is a set of contracts known to hold.
   - When a monitor's check of `c` passes, bind the checked value to a fresh
     ANF binder holding `AVtop` refined with `{c}`. The fresh address keeps the
     refinement out of other paths in the widened store.
   - The "prover" is membership: checking `c` against a value whose refinement
     contains `c` always passes.
   - Primitives propagate refinements where this is easy (`+` on two `int?`
     values gives `int?`) and otherwise fall back to plain `AVtop`.
   - Sound because a refinement only ever records a check that actually
     passed.

## Step 6: Blame soundness

Blame is the observation instance: its abstract set is
`ai_blame : Ensemble (label * party)`, pairs of (monitor site, blamed party).

**Per component.** If `acheck A δ β e R` and `escapes_ok A` hold, and `e`,
linked with any context, raises `blame m p` at a monitor site `m` owned by
`e`, then `(m, p) ∈ ai_blame A`.

**Linking.** If the components have disjoint labels, then blame raised in
`C₁ ⋈ C₂` is covered by `ai_blame A₁ ∪ ai_blame A₂`: blame raised at monitor
site `m` is predicted by the analysis of the component that contains `m`.
Ownership goes through the color of the monitor site, as interactions go
through the color of their labels today.

The proof should follow the existing interaction proof, now as a generic
proof over the observation parameter.

### Reading the result

- The analysis that predicts a blame is the one for the component that
  **owns the monitor**, which may not be the blamed party. For example, a bad
  argument passed into `C₁`'s exported `f : c → d` is caught by `C₁`'s
  monitor, and only `C₁`'s analysis sees that check.
- "`C₁` is never blamed" therefore means: no `(m, C₁)` appears in the union
  of the analyses. If the context imports `C₁`'s values under its own
  contracts, it sees them as `AVtop` and must allow blame on `C₁`.
- Blame on the unknown context is expected and is not a loss of precision.
  The useful verdicts are of the form "the known component is never blamed".

## Later

- An SMT-style oracle: a new `AVAL_PARAMS` instance with
  `prove : refinement → contract → {Proved, Refuted, Unknown}`.
- SCV-style summarization and path sensitivity to cut further spurious blame.
- Erasing casts: a monitor whose `(m, p)` pairs are absent from `ai_blame` for
  every party can be removed, which gives the gradual-typing payoff. This
  needs a separate argument that the monitor's checks are otherwise
  unobservable (they terminate and have no effects).
