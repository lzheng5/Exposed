# Gradual Typing / Soft Contract Verification on the AAM Framework

Plan for a case study: blame soundness for a contract language, built on the
analysis framework in `AAM.v`.

## Goal

A basic soft-contract analysis whose soundness theorem is **blame soundness**,
stated **compositionally with respect to linking**: the analysis of a
component is checked against an arbitrary context (`AVtop`, `ai_esc`,
`escapes_ok`), so its predictions hold under every linking, not just for one
closed program.

Out of scope for now:
- SCV's tricks for trimming spurious results (summarization, path-sensitive
  refinement of the store);
- an SMT / solver oracle.

Both can be added later as new instances of the same framework.

## What is reused unchanged

- The AAM parameters `AAM_PARAMS`: `time`, `addr`, `kaddr`, `alloc`, `tick`,
  `kalloc`, and the 0CFA / kCFA / pushdown-for-free instances.
- The widened global value store (`ai_str`) and the return store (`ai_ret`).
- `aapply` / `aproj` and the open-world treatment of the unknown context:
  `AVtop`, `ai_esc`, `escapes_ok`.
- Labels as call-site / introduction / elimination identifiers. They also
  identify monitor sites.

## Step 1: Source language with primitive monitors

Extend `LabeledANF` with contracts and monitors as **primitive** forms rather
than a wrapper encoding, so that the proofs are directly about contracts and
do not go through a translation.

- Contracts: flat contracts (predicates, written as ANF code) and arrow
  contracts `c → d`.
- A monitor form `mon x l c (pos, neg) y k`: binds `x` to `y` guarded by `c`,
  at monitor site `l`, with blame parties `pos` / `neg`.
- A blame outcome `blame l p`: monitor site `l` blames party `p`.
- Concrete semantics: flat checks run the predicate; arrow monitors produce a
  guarded closure, and applying it checks the domain (swapping the parties)
  and then the range.
- Extend the annotated semantics with a blame outcome alongside the existing
  interactions.

## Step 2: Parametric abstract value domain

Make the `AAM` functor take a second module (working name `AVAL_PARAMS`) that
supplies a refinement component for abstract values.

- `aval` gains:
  - a refinement on opaque values: `AVtop` becomes "unknown, known to satisfy
    `ρ`";
  - `AVguard`: a guarded closure carrying its contract, its monitor label, and
    its two blame parties.
- `analysis_result` gains `ai_blame : Ensemble (label * party)`, which records
  pairs of (monitor site, blamed party).
- New `acheck` rules for monitors, flat checks, guarded application, and
  `blame`.

Do this refactor before the CFA proofs grow further: every proof that
destructs `aval` has to be touched once.

### Instances

1. **Trivial (baseline).** No refinements. Every check on `AVtop` may fail.
   - Sound, and it already covers checks on known values, because flat
     predicates are ANF code that `acheck` evaluates abstractly.
   - Too imprecise for escaped functions. Their parameters are `AVtop`, so
     after the domain check passes the argument is still plain `AVtop`, and the
     range check may spuriously blame the component itself (for example
     `f : int? → int?`, `f x = x + 1`).
   - CFA is this instance, and the existing CFA proofs should carry over.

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

## Step 3: Blame soundness

**Per component.** If `acheck A δ β e R` and `escapes_ok A` hold, and `e`,
linked with any context, raises `blame m p` at a monitor site `m` owned by
`e`, then `(m, p) ∈ ai_blame A`.

**Linking.** If the components have disjoint labels, then blame raised in
`C₁ ⋈ C₂` is covered by `ai_blame A₁ ∪ ai_blame A₂`: blame raised at monitor
site `m` is predicted by the analysis of the component that contains `m`.

The proof should follow the existing interaction proof (`ai_int`). Blame is
one more kind of interaction observed at a monitor site.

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
