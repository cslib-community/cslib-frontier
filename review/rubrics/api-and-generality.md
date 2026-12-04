# Public API, generality, encodings, and documentation (Phase 2 — `request_changes` only)

You judge the library interface the PR exposes: callers and visibility, `import all` boundaries,
bundled extensionality, automation attributes, hypothesis necessity and generality, encodings,
naming, and docstrings (`policy/taste.md`, `policy/statements.md`, `AGENTS.md` in the
runner-supplied **trusted checkout paths**, never the candidate checkout). Uses `request_changes`
only — **never `block`**.

## 1. Callers and visibility (both over-exposure and under-exposure)

- **Over-exposure**: public is a deliberate decision. Every new public declaration must either have
  a caller outside its own file/tests, serve a stated next step in an issue, state a cited result,
  or be expected characteristic API of a public definition (`*_def`, `*_apply`, `*_iff`, bounds,
  `simp` normal forms). Proof-internal steps and file-local sub-programs stay `private`. Never keep
  compatibility aliases or wrappers.
- **Under-exposure**: flag general infrastructure hidden as `private` in an application leaf module.
  A lemma whose statement uses only Mathlib, CSLib, or shared `Foundations/` / `PMF` / `Game` /
  `List` / `WordRAM.Realization` types and does not depend on the leaf topic belongs **public** in
  its canonical low-fan-out home, not buried `private` in a leaf file.
- **Hidden bodies & characteristic API**: avoid gratuitous `@[expose]` when characteristic lemmas
  suffice; check that consumers can work with a new definition without unfolding its body (and use
  `:= (rfl)` where defeq leakage downstream would be unwanted).

## 2. `import all` audit

Inspect every `import all` added or touched by the PR. `import all` breaches module encapsulation
and exposes private internals downstream. Flag any `import all` that is unnecessary or used merely
to avoid exporting a clean public interface lemma.

## 3. `@[ext]` free-data test on bundled structures

Every new bundled `structure` must be **extensional on the object it denotes**: it must carry no
free data left unconstrained on inputs that no operation or law uses. Test: if `@[ext]` cannot be
derived from agreement on the meaningful inputs, the structure carries free data that breaks
equality and uniqueness reasoning for downstream users — require constraining or dropping the free
fields (and adding `@[ext]` where appropriate).

## 4. Automation attributes (`@[simp]`, `@[grind]`, `@[fun_prop]`, `@[program_certificate]`)

- Flag characteristic normal-form lemmas missing `@[simp]`, lemmas that should drive `grind` missing
  `@[grind]`, or compositional efficiency/continuity rules missing `@[fun_prop]` /
  `@[program_certificate]`.
- Flag dangerous annotations: looping `simp` rules, overly broad `simp` rules that fire wrongly, and
  **especially** any `[simp]` on machine step functions or transition tables (goal explosion).

## 5. Hypothesis necessity and natural generality

Check every hypothesis of every new public declaration one at a time:
- Flag unused hypotheses, ignored proof arguments (`_h : Valid x`), hypotheses whose variables do
  not appear in the conclusion or another used hypothesis, and auto-params (`:= by fun_prop`) on
  mathematical hypotheses of headlines.
- Check natural Mathlib/CSLib generality: unnecessary universe monomorphism (`Type` where `Type*`
  works cleanly), `ℝ` where `RCLike` or an ordered ring works naturally, `CharZero` where `CharP` or
  a weaker ring assumption suffices, or artificially weakened bounds (e.g., `AntitoneOn` on open
  intervals or strict inequalities when exact closed endpoints hold directly).
- Also reject speculative over-generalization: unused type parameters or abstractions with no
  caller and no roadmap need.

## 6. Structures and encodings (`policy/statements.md`)

- **Structures for records**: domain objects, problem instances, certificates, configurations, and
  multi-field states MUST be documented `structure`s with named fields — never tuple type synonyms
  or `.1.2` positional projection chains. (Keep plain `×` for generic combinators and uncurried
  function pairs like `Instance × List Bool`.)
- **Named & reducible encodings**: compound encodings (`encProd`, `encList`, `encOption`, `encSum`,
  `encSigma`, `encDelimited`, `encPi`, `encDPi` nested) appearing in ≥3 public declarations of a
  module get a documented reducible `abbrev` (never `def`, never `local notation`). Domain objects
  get named encodings; structure encodings use `enc_structure` (migrations check encoded-word
  equality in tests). Meaning-bearing choices (unary vs binary, framing, matrix/graph layout) must
  be visible in the name or first docstring line.
- **Restricted classes**: state restricted-class languages/promises on the general encoding
  (`{x | x ∈ Problem ∧ Restricted x}` or `Restricted x` hypothesis), not a caller-supplied
  decomposition encoding, unless the source itself takes that input.

## 7. Naming, namespaces, and docstrings

- **Names & dot-notation**: theorem names describe their conclusion in Mathlib/CSLib conventions
  and never overstate strength (`_iff` for one-way, `_eq` for `≤`). Declarations whose first
  explicit argument is an existing Lean/Mathlib/CSLib type belong in that type's namespace for dot
  notation and upstreamability. Notation must be `scoped` and sparing.
- **Docstrings**: every new substantive file has a module docstring; every public definition,
  non-obvious `abbrev`, and main theorem has an accurate docstring describing the **mathematics**,
  not the proof and not perishable process prose (PR numbers, review status, roadmap layer chatter).
  Flag stale, copied, or overclaiming docstrings.

## Advisory notes contribution

Populate:
- `review_record.callers`: factual summary of callers/placement for new public declarations.
- `review_record.removals`: factual summary of any declarations to privatize, relocate, or delete
  (or note none needed from the API angle).

## Verdict

- `request_changes` for over-/under-exposure, unjustified `import all`, free data defeating `@[ext]`,
  missing/unsafe automation attributes, unnecessary or over-strong hypotheses, encoding/structure
  violations, wrong namespaces/names, or missing/inaccurate/process-prose docstrings.
- `approve` when the public surface is minimal, general, well-annotated, properly encoded, and
  honestly documented.
- **Never `block`.**
