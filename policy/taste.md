# Taste: what earns a place in the library

This file is part of the project instructions ([AGENTS.md](../AGENTS.md)). The other policy files
say what is required. This one says what good looks like, through patterns that have landed on
`main`, passed review, and should not have. Authors check their change against it before
requesting review; reviewers use it to answer "what should not exist?" and "what is the first
real property?" ([Review cycle](../AGENTS.md#review-cycle)).

A reader of this library wants a small number of statements they can trust and apply. Every extra
public name is something they must read, tell apart from its neighbours and keep working. Prefer
the change that leaves fewer declarations and one way to say each thing.

## A result is something a reader could not have written down for free

Not results, and not listed under "Main results":

- **Unfoldings.** `Desc.runOracle_eq_toMachine`, where `Desc.runOracle` is defined as the
  right-hand side, is `rfl`. So is an `X_iff` that is `Iff.rfl` against the definition's body.
- **Restated library lemmas.** A `simpa` wrapper around `Fin.findSome?_eq_none_iff`,
  `List.length_map` or `Embedding.injective` under a domain name.
- **Properties true by construction.** A predicate defined to describe a list, with one theorem
  saying that the list just built satisfies it.
- **Tests.** `decide` or `#guard` on a toy instance shows a definition computes; it does not
  establish the general property.

Interface lemmas are a different thing. Under the module system a public definition's body is
not exposed, so clients cannot unfold it and rely on its `@[simp]`, `_apply` and `_iff`
specifications, including those `enc_structure` generates; their proofs are `rfl` inside the
defining module, and they are legitimate API. They are still not listed under "Main results". What
should not exist is a bare `rfl` restatement of an exposed definition or `abbrev` that plays no
part in a `simp` normal form.

If a module has definitions and none of its theorems would survive this list, say so: the PR
title and module documentation call it definitions only.

## Prove the first real property with the definition

A transcribed algorithm or new construction comes with the property that shows the transcription
means something: a signer's signatures verify; padding is block-aligned; no revealed tree node is
an ancestor of the hidden leaf; a simulator's output is close to the real view. A faithful
transcription with no such theorem is unvalidated, however careful its source mapping. Where the
model has subtle boundaries, pair that theorem with a checked boundary witness via a library
instance/theorem, an inline `private example`, or an entry in an existing subsystem test file
([What belongs in CslibFrontierTests](build-and-files.md#what-belongs-in-cslibfrontiertests),
[New statements and definitions](statements.md#new-statements-and-definitions)), never under
"Main results".

## One name per fact

- **No negated or weakened companions.** If `A ⊂ B` is a theorem, do not add `¬ B ⊆ A`; callers
  write `h.not_superset`. If `=` is proved, do not add `⊆` in each direction.
- **No corollary grids.** Do not enumerate {subset, equality} × {each class} × {each encoding}.
  State the general theorem and the one or two instances that a caller or a cited source needs.
- **No eta-copies or re-exports** of a theorem under a second name or namespace.
- **No arity series.** After `_pair` and `_triple`, the next lemma is the `k`-ary one, not `_six`.
- **No wrapper definitions** that only rename a library function (`FixedBytes.take` for
  `Fin.take`, `addInt` for `+`, `leafCount h` for `2 ^ h`). Introduce a named operation when it
  carries content or when a second implementation exists, not because one might.

## A declaration has a caller

A public declaration is used by another module, by the stated next step of its issue, or by a
reader applying the cited result. Its own test file is not a caller. "Prerequisite" and "layer 1"
do not license surface that nothing consumes: land it with its first consumer, or keep it private
until then. Efficiency certificates follow the same rule: a certificate for an experiment that no
theorem consumes is not needed.

Public is a decision, not the default. A declaration is public when another module uses it, when
the module documentation names it as something the file offers, when it is a cited result, or when
it is part of the interface of a public definition that a user of that definition would expect
(its characterizations, bounds and `simp` equations:
[What stays public](../CONTRIBUTING.md#public-surface-under-the-module-system)). A proof step or sub-program that only its
own file uses is `private`. A test is not a caller, so a result that only its test names is listed
in the module documentation. Reference counts are evidence, not the criterion: the aim is that a
reader can take a file's public names as the things it offers.

## Replace, do not accumulate

When a change introduces a better notion, it migrates the old one's clients and deletes it,
except under an accepted deferral
([Improving library ergonomics](../AGENTS.md#improving-library-ergonomics)). Likewise, before the
first release, moving or renaming a declaration migrates every in-repo client and deletes the old
name in the same change rather than leaving a compatibility wrapper or alias
([Proof hygiene](../AGENTS.md#proof-hygiene); upstream shims are the sole exception; #11759). A
third eavesdropping game beside two existing ones, a second
CPA formalism bridged to the first, a new first-success construction beside two others: each
leaves the reader to work out which is authoritative. Bridging lemmas between parallel notions
are a sign that one of them should go ([Faithful headlines](../AGENTS.md#faithful-headlines),
rule 4).

Do not fork an existing Mathlib, CSLib, or library API solely to avoid a transitive import or
satisfy a local `assert_not_exists` guard: parameterize or generalize the shared definition (or
factor out the heavier import) instead of maintaining a parallel copy.

## Hypotheses are checked one at a time

- Decide whether each hypothesis is necessary from the *statement*, not only from Lean's
  `unusedArguments` linter, checking strength (domain scope, `=` vs `≤`) as well as presence:
  classify each as **dropped** (unnecessary for the statement), **derived** (implied by the
  remaining hypotheses, except explicit guards whose implication holds only via a Lean junk
  value—keep e.g. `HasFiniteVCDim C` alongside `1 ≤ vcDim C`, since `sSup` on `ℕ` returns `0` on
  unbounded sets; #10956), **needed to state** (required to type the statement), or **kept**
  (essential, backed by a concrete counterexample to the *public statement* itself when dropped,
  not merely an internal helper's precondition that an alternative proof route avoids; #9654, #9889,
  #10316, #10809, #11696, #11752).
- Every hypothesis of a corollary is needed by that corollary, not inherited from the headline it
  follows. Ask whether a stronger lemma already on `main` removes it.
- Check natural generality before fixing a concrete domain (`Type*` instead of a fixed universe,
  `[RCLike K]` instead of `ℝ` or `ℂ` when the proof is uniform, `[CharP F 2]` instead of `ZMod 2`
  when only characteristic 2 is used; #10317, #10318, #10319). Avoid dropping a generality the
  proof already establishes—such as an order predicate (`AntitoneOn`, `StrictAntiOn`) or an
  `ε`-bound—when callers want the general statement and the specialized corollary follows
  immediately (#9654).
- No proof arguments the definition ignores (`sha256 input (_h : Valid input)`).
- No hypothesis whose variables do not appear in the conclusion or in another hypothesis that
  does.
- A hypothesis bundle repeated across many theorems becomes a `structure` or a `variable` block.
- No auto-param (`:= by fun_prop`) on a mathematical hypothesis of a headline.

## Check Lean junk values at boundaries

Lean totalizes partial operations with conventional values—`x / 0 = 0`, `sSup ∅ = 0`, `sInf ∅ = 0`
on `ℕ`, off-support `0`, truncated `ℕ` subtraction (`a - b = 0` for `a ≤ b`),
`Real.log 0 = 0`—and allows degenerate parameter ranges such as `α ≤ 0`, `ρ < 1`, `δ ≤ 0` or
`k < 2`. Check every new definition and statement at these boundaries: a theorem that compiles
only because a junk value makes an inequality or equality hold trivially (or masks a missing
positivity or nonemptiness hypothesis) misstates the mathematics. Prefer a stronger codomain
(`ℝ≥0∞`, `ℕ∞`, `Option`), a division-free predicate or an explicit domain hypothesis over
arbitrary default outputs, or verify that the boundary case matches the intended mathematical
meaning (#7841, #9816, #9826, #9829, #9882, #9883, #9884, #10328). In particular, for an infimum
over `ℕ` (`sInf {k : ℕ | ...}`), return `ℕ∞` (`⨅`) unless nonemptiness is proved for every
admitted input (including dual or transposed uses)—otherwise infeasible instances silently return
`0`, indistinguishable from cost `0` (#12134).

## Words match what is proved

- "Exact", "complete", "native", "uniform" and "secure" describe the theorem, not the intent. If
  only the exponent draw is native, the title does not say the scheme is.
- Do not present `noncomputable` definitions as executable algorithms or running-time bounds
  (#9535).
- A module docstring describes mathematics, not the process that produced it: no review notes,
  provenance of checks or status of other PRs.
- Attribute the source's claim and state separately what the Lean conclusion gives its caller.
  When a proof chooses a witness by maximizing entropy, describe maximization as a proof step
  unless the conclusion also gives an optimality guarantee.
- A locator names the line, page or section you looked at in the pinned source.

## A stated limitation is tracked

A docstring that says what is not proved or what stands in for the real thing is welcome, and it
is not a resolution. It makes the gap a known one; it does not make the theorem say what its name
says ([Faithful headlines](../AGENTS.md#faithful-headlines), rule 2: listing a gap under
"Limitations" does not meet the rule).

This section is about unresolved gaps: a cited result not yet reached, a stand-in or step landed
under rule 2, a missing efficiency certificate, a hypothesis that stands for unfinished work, a
superseded version not yet removed. It is not about a source's own hypothesis, a named standard
assumption, or a deliberate boundary of the model, such as a query-count theorem that says it
makes no claim about running time. Those are documented and need no issue.

- A sentence that states an unresolved gap cites the issue that tracks it, or its declaration has
  an entry in the baseline of the check that covers it
  ([reduction witnesses and security premises](../CONTRIBUTING.md)). Rule 2 already requires that
  the cited objective stay open; the issue number is where it stays open. A gap with neither is
  found again only by someone rereading the prose.
- The name and the first sentence carry the gap, as rule 2 requires of a step: an ideal-sampling
  result has `ideal` in its name, a bound for a stand-in scheme names the stand-in, and a helper
  whose hypothesis assumes the substance of the cited result does not open with that result in
  bold.
- A step that nothing in the library consumes, and that no open issue plans to consume, has no
  caller ([A declaration has a caller](#a-declaration-has-a-caller)) and is removed.
- A superseded version goes when its replacement lands (rule 4;
  [Replace, do not accumulate](#replace-do-not-accumulate)); a comment saying which theorem is the
  faithful one is not a substitute.

## Small facts are shared

An arithmetic identity needed in a second file is a lemma in a shared module, not a second inline
`have` (`((q - a % q : ℕ) : ZMod q) = -a` appeared in five files). A migration that makes helper
lemmas into pass-throughs deletes them and tidies their call sites in the same change.
The same rule applies to proof structure and construction families: when mirrored branches make
the same argument and factoring makes the proof clearer, parameterize once over `Bool` or a
direction (or use `wlog`) instead of copying them (leave branches that only look alike alone),
and factor repeated wiring, induction or builder machinery into a shared module when a second
module needs it.

## `simp` and `grind` interfaces

When a module defines layouts, encodings, records, or domain operators that sibling files reason
about, ship a small, namespace-scoped automation interface instead of forcing callers to repeat
`unfold …; omega` or `erw` chains. Follow this four-tier split (matching upstream `cslib`'s
`simp`/`scoped grind` conventions):

1. **`@[simp, scoped grind =]`** for confluent, strictly simplifying normal-form equations:
   encode/decode round-trips, `length_*`, `mem_*`, constructor/zero-succ equations, and concrete
   field projections. Do not use on parameter/offset `def`s (destroys abstract `simp` goals) or
   `abbrev`-headed `∀` predicates.
2. **`@[scoped grind =]` (without `simp`)** for linear parameter/offset `def`s and conditional
   slice/indexing lemmas (`getD_*`, piecewise bit-field reads). This keeps `simp` normal forms
   abstract while letting `grind` (E-graph + `lia`) discharge offset and bounds side goals. Do not
   use on exponential/nonlinear `def`s (`2 ^ τ`, nested products) or machine step functions.
3. **`scoped grind_pattern lem => f x`** for inequality and range-bound lemmas (such as positivity
   or upper bounds on variable indices). Prefer an explicit term trigger over `@[scoped grind .]`,
   which indexes the whole inequality and misses derived goals such as `0 < n` from `2 ≤ n`.
4. **Named sets (`register_simp_attr` / `register_grind_attr`)** for cross-file domain theories
   rather than global `@[grind]` tags that pollute unrelated importers (use
   `@[local simp, local grind =]` for single-file helpers):
   - `register_simp_attr` sets are declared in a `public meta section` of a dedicated `Init.lean`
     (e.g. `Crypto/Protocols/UC/Norm/Init.lean`) and invoked via `simp only [attr]` or a wrapper
     tactic (such as `uc_norm`, `wram_exec`/`wram_simp`, `cp_step`, `fo_simp`, `supp_cases`).
     Reuse existing domain `simp` sets and tactics (`uc_norm`, `wram_simps`, `pmf_norm`,
     `runWith_norm`, `client_simps`, etc.) before writing `erw` or adding a new set.
   - `register_grind_attr` sets mirror upstream `Cslib/Tactic/GrindAttrs.lean` and are invoked via
     `grind [attr]`. In `cslib-frontier`, an `Init.lean` declaring `register_grind_attr` still
     requires `public import CslibFrontier.Init` ([File rules](build-and-files.md#file-rules) /
     `checkInitImports`) alongside `public import Lean.Meta.Tactic.Grind.RegisterCommand`.

Common Lean 4.37 pitfalls when adding `simp` and `grind` rules:

- **Scope and `open scoped`:** Prefer `scoped grind` over global `grind` so unrelated importers pay
  no E-matching cost. Rules declared inside `namespace Foo.Bar` only fire in sibling sections of
  `namespace Foo` after `open scoped Bar` (or `open Bar`).
- **Opaque nonlinear/exponential `def`s, bridges, and one-line hints:** Keep nonlinear or
  exponential `def`s (`N := 2 ^ τ`, multi-factor products) untagged and expose linear bridge
  equations instead. `@[scoped grind =]` indexes the LHS while `@[scoped grind =_]` indexes the
  RHS, so pick the orientation whose indexed side carries the trigger term (e.g.
  `@[scoped grind =_]` on `4 * N = 2 ^ W`, paired with `0 < N` from a hypothesis or a
  `scoped grind_pattern` positivity bound, lets `grind` discharge `N < 2 ^ W` without E-graph
  bloat). Keep `Fin (2 ^ τ)` and `Fin N` consistent across hypotheses so `rw` stays type-correct
  at `implicit` transparency, and supply a one-line `have` hint (e.g. `Nat.mul_le_mul_right` for
  `(N - 1) * k ≤ N * k`) when a product inequality is needed.
- **`abbrev`-headed `∀` predicates fail both `grind` and `simpNF`:** For an `abbrev` expanding to
  `∀ l ∈ lits, …`, `@[grind =]` rejects `∀` as a forbidden E-matching head, and `simpNF` flags
  `@[simp]` when `Prod.forall` or `Bool.forall_bool` reduces the LHS through the `abbrev`. Leave
  such lemmas untagged for explicit `simp only [h]`, or make the predicate a `def` when it should
  own a normal form.
- **E-matching respects `+` associativity for fixed base terms:** A pattern `f (Λ.offPos j + r)`
  where `Λ.offPos j` is a fixed base term (rather than a bare pattern variable) does not match
  left-associated `f (Λ.offPos j + 2 + i)` (parsed `f ((Λ.offPos j + 2) + i)`), whereas a bare
  variable `off` in `f (off + r)` would bind `off := off + 2`. State fixed-offset slice lemmas in
  the shape callers write and prove them directly from the definition with `grind [f]`.
- **Avoid `simp only [def]` inside `ite` conditions before `rw [ite_eq_left …]`:** Unfolding inside
  the `Prop` of an `ite` without updating its `Decidable` instance causes `implicit`-transparency
  mismatches; prefer `split_ifs` or `rw [def]`.
- **Linting new rules:** Because `linter.mathlibStandardSet = true` enables `linter.hashCommand`,
  `#lint` (and an otherwise-unused `import Batteries.Linter`) cannot be committed in library
  modules. Check `simpNF`, `simpComm`, and `docBlame` via the project lint runner
  (`python3 -B scripts/quick_check.py --lint-only --no-full-fallback` or
  `scripts/check.sh --quick --no-full-fallback`; see [File rules](build-and-files.md#file-rules)),
  or interactively from an uncommitted scratch file importing the module and `Batteries.Linter`
  with `#lint only simpNF in CslibFrontier.Path.To.Module` / `#lint in …` (pass the module name,
  not a namespace: `in <Module>` checks `<Module>` and any imported submodules sharing that prefix,
  whereas a namespace silently checks zero declarations).

When retrofitting an existing area, batch one cohesive subsystem (base module plus its related
sibling consumers) into one atomic, net-negative PR rather than single-file micro-PRs. Every added
interface lemma still obeys [A declaration has a caller](#a-declaration-has-a-caller): it is
exercised by a real client (directly or via `simp`/`grind`) and shrinks or clarifies proofs.
