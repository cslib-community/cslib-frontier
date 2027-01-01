# Trap card: Specifications, Lean junk values, and parsers

Load this card from trusted `main` when authoring or reviewing specifications or parsers under
`CslibFrontier/GameTheory/`, `CslibFrontier/Privacy/`, `CslibFrontier/MachineLearning/`,
`CslibFrontier/Probability/`, `CslibFrontier/Computability/Distributed/`, or
`CslibFrontier/Logics/Propositional/` (including CLI proof checkers). Read alongside
[policy/taste.md](../../../policy/taste.md#check-lean-junk-values-at-boundaries) and
[policy/statements.md](../../../policy/statements.md#new-statements-and-definitions).

## Mathlib total-function and measure-theoretic traps

1. **Unguarded Bochner and interval integrals (`integral_undef = 0`):** Every public `: Prop`
   specification (such as BIC, IR, budget balance, expected utility, or social welfare) using `∫`
   or `∫ z in a..b` must require `Integrable` / `IntervalIntegrable` (or work on a finite sum /
   `PMF` / `ℝ≥0∞` `lintegral`). Without an integrability guard, a non-integrable mechanism
   evaluates to `0` and can satisfy incentive or budget constraints vacuously.
2. **Empty-set and unbounded extrema (`sInf`, `sSup`, `iInf`, `iSup`):** In `ℕ` and `ℝ`, `sInf ∅ = 0`
   and `sSup ∅ = 0`, and unbounded sets default to `0`. Require explicit `Nonempty` and
   `BddBelow`/`BddAbove` guards, or value extrema in `ℕ∞`, `ℝ≥0∞`, `WithTop`, `WithBot`, or
   `EReal`.
3. **Division, `Real.log`, `Real.sqrt`, `ENNReal.toReal`, and `derivWithin`:**
   - Guard `/ m`, `/ T`, `/ capacity` with `0 < m` (since `x / 0 = 0`).
   - Guard `Real.log x` with `0 < x` and `Real.sqrt x` with `0 ≤ x` where sign matters.
   - Guard `ENNReal.toReal` and `μ.real` with `≠ ⊤`, `IsFiniteMeasure`, or `IsProbabilityMeasure`
     (since `(⊤ : ℝ≥0∞).toReal = 0`).
   - Guard `derivWithin` / `deriv` in KKT or first-order optimality predicates with
     `DifferentiableWithinAt` / `HasDerivWithinAt` (otherwise non-differentiable functions give
     derivative `0` and trivially pass stationarity).
4. **Truncating `Nat` subtraction in quorum and threshold bounds:** Expressions like
   `Fintype.card P - f ≤ ...` collapse to `0 ≤ ...` when `f ≥ Fintype.card P`, admitting empty
   quorums. Require `f < Fintype.card P` (or `3 * f < Fintype.card P`) or rewrite additively.
5. **Empty-domain vacuity and closed witnesses:** Check `Fin 0`, empty index types (missing
   `[Nonempty ι]` / `[NeZero m]`), degenerate budgets (`δ ≥ 1` in DP, Rényi order `α ≤ 1`, zCDP
   `ρ ≤ 0`), and confirm test witnesses are closed and non-degenerate.

## Parser, proof-checker, and CLI frontend traps

6. **Silent drops and malformed-input acceptance:** In CNF/LRAT/VeriPB/netlist/wire parsers and
   checkers, check for silent truncation of trailing bytes or lines, ignored comments or bad
   tokens, mismatched scope closers, out-of-range pointer or label indices coerced to a default
   value, unvalidated CLI flags, and unresolved variable names.
7. **Negative tests for malformed inputs:** Pair parser and verifier definitions with concrete
   rejecting witnesses exercising malformed tokens, trailing garbage, out-of-range indices, and
   mismatched delimiters.
