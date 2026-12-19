/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.MinorCompressor
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Campaign
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PrimalDual
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.SubspaceDecision
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.SupportRecovery
public import CslibFrontier.Init
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# End-to-End Strongly Polynomial Rational Linear Programming

This module wires together the three algorithmic engines of [OpenAI2026StronglyPolynomialLP]
into unconditional end-to-end rational linear programming solvers with fixed dimension-only
polynomial query bounds:

1. **Computable LLL-backed online minor compression** (`MinorCompressor.matrixMinorRequest`,
   Theorem 1.4), unified onto `Cslib.Algorithms.LatticeReduction.lll`.
2. **Recursive extremal-price sign recovery** (`PriceGame.Campaign.referenceStrategy`,
   Theorem 1.3), achieving worst-case query height `(n + R.size + 1) ^ 1510`.
3. **Restartable calibrated subspace decision, `(m + 1)`-query witness recovery, and two-call
   primal–dual optimization** (`SubspaceDecision`, `SupportRecovery.solveLP`,
   `PrimalDual.optimize`, Proposition 2.1 and Section 2).

## Main Definitions and Results

- `subspaceLearner`, `subspaceLearner_height`, `subspaceLearner_correct`: canonical price-game
  decision tree calibrated to `2 * minorCostMagnitude n` with height at most
  `subspaceQueryClock n`.
- `stronglyPolySubspaceDecision`, `stronglyPolySubspaceDecision_correct`,
  `stronglyPolySubspaceRun_minorCalls`: unconditional marked-coordinate subspace decision on
  complementary full-row-rank rational matrices `(D, E)` using at most
  `subspaceMinorCallsPolynomial.eval n` minor requests.
- `stronglyPolyPresentationDecision`, `stronglyPolyPresentationDecision_correct`,
  `stronglyPolyPresentationMinorCalls_le`: presentation-level marked-coordinate subspace oracle.
- `stronglyPolyFeasibility`, `stronglyPolyFeasibility_spec`: computable rational LP feasibility
  solver making exact `m + 1` subspace queries and at most
  `(m + 1) * subspaceMinorCallsPolynomial.eval (m + 1)` total minor requests, returning either a
  primal feasible point `A *ᵥ x ≤ b` or a normalized sparse Farkas certificate
  `SparseCertificate A b y ∧ b ⬝ᵥ y = -1`.
- `stronglyPolyOptimization`, `stronglyPolyOptimization_calls_le_two`: two-feasibility-call
  rational LP optimization solver returning a verified `OptimizationReply A b c` (sparse
  infeasibility certificate, certified optimal primal–dual pair, or feasible base point with
  unit-gain recession ray).

## Scope Note

This development proves the complete mathematical and algorithmic theorems of Sections 1–7 of
[OpenAI2026StronglyPolynomialLP] (including computable rational LP feasibility and optimization
with fixed dimension-only polynomial query complexity). Low-level BitRAM/BitStack bytecode
compilation into `RAM.Program` is out of scope here and tracked separately.

## References

- [OpenAI2026StronglyPolynomialLP]
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open Matrix Submodule

section SubspaceEngine

/-- Canonical recursive extremal-price decision tree calibrated for `n`-dimensional subspace
decision at cost magnitude `2 * minorCostMagnitude n`. -/
@[expose] def subspaceLearner {n : ℕ} (anchor : Fin n) : PriceGame.Tree n :=
  PriceGame.Campaign.referenceStrategy (2 * minorCostMagnitude n)
    (PriceGame.Campaign.rounds n (2 * minorCostMagnitude n)) anchor

/-- The public input size at cost range `2 * minorCostMagnitude n` equals
`n + onlineMinorBitFormula n + 3`. -/
theorem campaignInputSize_minorCostMagnitude (n : ℕ) :
    PriceGame.Campaign.inputSize n (2 * minorCostMagnitude n) =
      n + onlineMinorBitFormula n + 3 := by
  rw [PriceGame.Campaign.inputSize_eq, twice_minorCostMagnitude_size]
  omega

/-- Worst-case price-query height of `subspaceLearner` never exceeds `subspaceQueryClock n`. -/
theorem subspaceLearner_height {n : ℕ} (anchor : Fin n) :
    (subspaceLearner anchor).height ≤ subspaceQueryClock n := by
  simpa only [subspaceLearner, subspaceQueryClock, campaignInputSize_minorCostMagnitude] using
    PriceGame.Campaign.recursive_query_bound (2 * minorCostMagnitude n) anchor

/-- `subspaceLearner` unconditionally recovers the hidden sign of every admissible extremal-price
instance at cost range `2 * minorCostMagnitude n`. -/
theorem subspaceLearner_correct {n : ℕ} {anchor : Fin n}
    (h : PriceGame.Hidden n (2 * minorCostMagnitude n) anchor) :
    PriceGame.Tree.Correct h (subspaceLearner anchor) := by
  have hpos : 0 < 2 * minorCostMagnitude n := by
    have h1 : 0 < minorCostMagnitude n := by
      rw [minorCostMagnitude]
      exact Nat.two_pow_pos _
    omega
  exact PriceGame.Campaign.recover_sign h hpos

/-- Unconditional restartable subspace-decision trace on complementary rational matrices `(D, E)`
using the computable LLL-backed minor compressor and `subspaceLearner`. -/
@[expose] def stronglyPolySubspaceRun {r s n : ℕ}
    (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ) (anchor : Fin n) :=
  subspaceDecisionRun D E (matrixMinorRequest D E 0) (subspaceQueryClock n)
    (subspaceLearner anchor)

/-- Unconditional marked-coordinate subspace decision on complementary rational matrices
`(D, E)`. -/
@[expose] def stronglyPolySubspaceDecision {r s n : ℕ}
    (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ) (anchor : Fin n) : Bool :=
  subspaceDecision D E (matrixMinorRequest D E 0) (subspaceQueryClock n) (subspaceLearner anchor)

/-- **Proposition 2.1 (unconditional calibrated subspace decision)**: on full-row-rank orthogonal
complementary rational matrices `(D, E)` with `r + s = n`, `stronglyPolySubspaceDecision` decides
whether `span ℚ (Set.range D.row)` contains a nonnegative vector strictly positive at `anchor`. -/
theorem stronglyPolySubspaceDecision_correct {r s n : ℕ}
    (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (hD : LinearIndependent ℚ D.row) (hE : LinearIndependent ℚ E.row) (hDE : D * Eᵀ = 0)
    (hsize : r + s = n) (anchor : Fin n) :
    stronglyPolySubspaceDecision D E anchor = true ↔
      ∃ x ∈ span ℚ (Set.range D.row), 0 ≤ x ∧ 0 < x anchor :=
  subspaceDecision_correct D E hD hE hDE hsize anchor (minorCostMagnitude n)
    (by rw [minorCostMagnitude]; exact Nat.one_le_two_pow)
    (matrixMinorRequest D E 0) (matrixMinorRequest_subspaceRequestCorrect D E 0 hsize)
    (subspaceQueryClock n) (subspaceLearner anchor) (subspaceLearner_height anchor)
    (fun h => subspaceLearner_correct h)

/-- Dimension-only polynomial bound on total minor-compression requests made during
`stronglyPolySubspaceRun D E anchor`. -/
theorem stronglyPolySubspaceRun_minorCalls {r s n : ℕ}
    (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (hD : LinearIndependent ℚ D.row) (hE : LinearIndependent ℚ E.row) (hDE : D * Eᵀ = 0)
    (hsize : r + s = n) (anchor : Fin n) :
    priceLogMinorCalls (matrixMinorRequest D E 0)
      (fun q : PriceGame.Query n => geometricLabel D E q.prices q.index) ∅
      (stronglyPolySubspaceRun D E anchor).log ≤
        subspaceMinorCallsPolynomial.eval n := by
  have hcalls := subspaceDecisionRun_minorCalls D E hD hE hDE hsize anchor (minorCostMagnitude n)
    (by rw [minorCostMagnitude]; exact Nat.one_le_two_pow)
    (matrixMinorRequest D E 0) (matrixMinorRequest_subspaceRequestCorrect D E 0 hsize)
    (subspaceQueryClock n) (subspaceLearner anchor) (subspaceLearner_height anchor)
    (fun h => subspaceLearner_correct h)
  exact hcalls.trans (subspaceMinorCalls_bound r n (by omega))

/-- Presentation-level subspace-decision trace obtained by extracting complementary bases `(D, E)`
via exact elimination and running `stronglyPolySubspaceRun`. -/
@[expose] def stronglyPolyPresentationRun {n : ℕ} (anchor : Fin n) (u : Presentation ℚ n) :=
  let D := Presentation.basisRows u.generatorMatrix
  let E := Presentation.basisRows u.dualGeneratorMatrix
  stronglyPolySubspaceRun D E anchor

/-- Total physical minor-compression requests issued while deciding presentation `u` at `anchor`. -/
@[expose] def stronglyPolyPresentationMinorCalls {n : ℕ} (anchor : Fin n)
    (u : Presentation ℚ n) : ℕ :=
  let D := Presentation.basisRows u.generatorMatrix
  let E := Presentation.basisRows u.dualGeneratorMatrix
  priceLogMinorCalls (matrixMinorRequest D E 0)
    (fun q : PriceGame.Query n => geometricLabel D E q.prices q.index) ∅
    (stronglyPolyPresentationRun anchor u).log

/-- Presentation-level marked-coordinate subspace decision oracle wiring exact kernel basis
extraction, computable LLL minor compression, and recursive extremal-price sign recovery. -/
@[expose] def stronglyPolyPresentationDecision {n : ℕ} (anchor : Fin n)
    (u : Presentation ℚ n) : Bool :=
  presentationSubspaceDecision (fun D E => matrixMinorRequest D E 0)
    (subspaceQueryClock n) (subspaceLearner anchor) u

/-- Exactness of `stronglyPolyPresentationDecision` on every rational subspace presentation `u`. -/
theorem stronglyPolyPresentationDecision_correct {n : ℕ} (anchor : Fin n)
    (u : Presentation ℚ n) :
    stronglyPolyPresentationDecision anchor u = true ↔
      ∃ x ∈ u.denote, 0 ≤ x ∧ 0 < x anchor :=
  presentationSubspaceDecision_correct anchor (minorCostMagnitude n)
    (by rw [minorCostMagnitude]; exact Nat.one_le_two_pow)
    (fun D E => matrixMinorRequest D E 0)
    (fun D E hsum => matrixMinorRequest_subspaceRequestCorrect D E 0 hsum)
    (subspaceQueryClock n) (subspaceLearner anchor) (subspaceLearner_height anchor)
    (fun h => subspaceLearner_correct h) u

/-- Every presentation-level subspace query issues at most `subspaceMinorCallsPolynomial.eval n`
minor-compression requests, independent of input bit-lengths. -/
theorem stronglyPolyPresentationMinorCalls_le {n : ℕ} (anchor : Fin n)
    (u : Presentation ℚ n) :
    stronglyPolyPresentationMinorCalls anchor u ≤ subspaceMinorCallsPolynomial.eval n := by
  obtain ⟨hD, hE, hDE, hsum, _⟩ := u.complementary_basis_spec
  exact stronglyPolySubspaceRun_minorCalls _ _ hD hE hDE hsum anchor

end SubspaceEngine

section FeasibilityAndOptimization

/-- Computable strongly polynomial rational LP feasibility solver: instantiates
`SupportRecovery.solveLP` with `stronglyPolyPresentationDecision 0`. -/
@[expose] def stronglyPolyFeasibility {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) : LPResult ℚ m d :=
  solveLP (stronglyPolyPresentationDecision 0) A b

/-- **End-to-end rational LP feasibility with dimension-only polynomial query complexity**:
`stronglyPolyFeasibility A b` makes exact `m + 1` subspace queries, issues at most
`(m + 1) * subspaceMinorCallsPolynomial.eval (m + 1)` total minor-compression requests across the
entire solve (independent of bit-lengths of `A` and `b`), and returns either a verified primal
point `A *ᵥ x ≤ b` or a normalized sparse Farkas certificate
`SparseCertificate A b y ∧ b ⬝ᵥ y = -1`. -/
theorem stronglyPolyFeasibility_spec {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) :
    let r := stronglyPolyFeasibility A b
    r.queries.length = m + 1 ∧
    (r.queries.map (stronglyPolyPresentationMinorCalls 0)).sum ≤
      (m + 1) * subspaceMinorCallsPolynomial.eval (m + 1) ∧
    ((∃ x, r.value = some (.inl x) ∧ A *ᵥ x ≤ b) ∨
      ∃ y, r.value = some (.inr y) ∧ SparseCertificate A b y ∧ b ⬝ᵥ y = -1) := by
  have hspec := solveLP_spec (stronglyPolyPresentationDecision 0) A b
    (stronglyPolyPresentationDecision_correct 0)
  have hlen : (stronglyPolyFeasibility A b).queries.length = m + 1 := hspec.1
  have hminor :
      ((stronglyPolyFeasibility A b).queries.map (stronglyPolyPresentationMinorCalls 0)).sum ≤
        (m + 1) * subspaceMinorCallsPolynomial.eval (m + 1) := by
    have hsum := List.sum_le_length_nsmul
      ((stronglyPolyFeasibility A b).queries.map (stronglyPolyPresentationMinorCalls 0))
      (subspaceMinorCallsPolynomial.eval (m + 1)) (by
        intro k hk
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hk
        exact stronglyPolyPresentationMinorCalls_le 0 u)
    simpa only [List.length_map, hlen, smul_eq_mul] using hsum
  refine ⟨hlen, hminor, ?_⟩
  rcases hspec.2 with ⟨x, hx, hAx⟩ | ⟨y, hy, hy0, hAy, hby, hcard⟩
  · exact Or.inl ⟨x, hx, hAx⟩
  · exact Or.inr ⟨y, hy, ⟨hy0, hAy, hby.trans_lt (by norm_num), hcard⟩, hby⟩

private theorem feasibility_value_inl {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (x : Fin d → ℚ)
    (hx : (stronglyPolyFeasibility A b).value = some (.inl x)) : A *ᵥ x ≤ b := by
  rcases (stronglyPolyFeasibility_spec A b).2.2 with ⟨x', hx', hAx'⟩ | ⟨y', hy', _⟩
  · have heq : x' = x := Sum.inl.inj (Option.some.inj (hx'.symm.trans hx))
    exact heq ▸ hAx'
  · exact False.elim (by cases hy'.symm.trans hx)

private theorem feasibility_value_inr {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (y : Fin m → ℚ)
    (hy : (stronglyPolyFeasibility A b).value = some (.inr y)) : SparseCertificate A b y := by
  rcases (stronglyPolyFeasibility_spec A b).2.2 with ⟨x', hx', _⟩ | ⟨y', hy', hcert, _⟩
  · exact False.elim (by cases hx'.symm.trans hy)
  · have heq : y' = y := Sum.inr.inj (Option.some.inj (hy'.symm.trans hy))
    exact heq ▸ hcert

private theorem feasibility_value_ne_none {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (hnone : (stronglyPolyFeasibility A b).value = none) : False := by
  rcases (stronglyPolyFeasibility_spec A b).2.2 with ⟨_, hx, _⟩ | ⟨_, hy, _⟩
  · cases hx.symm.trans hnone
  · cases hy.symm.trans hnone

/-- Verified `FeasibilityReply` wrapper around `stronglyPolyFeasibility` on `Fin m × Fin d`. -/
def stronglyPolyFeasibilityReplyFin {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) : FeasibilityReply A b :=
  match hval : (stronglyPolyFeasibility A b).value with
  | some (.inl x) => .feasible x (feasibility_value_inl A b x hval)
  | some (.inr y) => .infeasible y (feasibility_value_inr A b y hval)
  | none => False.elim (feasibility_value_ne_none A b hval)

private theorem submatrix_mulVec_le {R C : Type} [Fintype R] [Fintype C]
    (eR : R ≃ Fin (Fintype.card R)) (eC : C ≃ Fin (Fintype.card C))
    (A : Matrix R C ℚ) (b : R → ℚ) (x' : Fin (Fintype.card C) → ℚ)
    (hx : A.submatrix eR.symm eC.symm *ᵥ x' ≤ b ∘ eR.symm) :
    A *ᵥ (x' ∘ eC) ≤ b := by
  intro i
  have hi := hx (eR i)
  have hmul : (A.submatrix eR.symm eC.symm *ᵥ x') (eR i) = (A *ᵥ (x' ∘ eC)) i := by
    simp only [mulVec, dotProduct, submatrix_apply, Equiv.symm_apply_apply, Function.comp_apply]
    exact Fintype.sum_equiv eC.symm _ _ fun j => by simp
  simpa only [hmul, Function.comp_apply, Equiv.symm_apply_apply] using hi

private theorem submatrix_sparseCertificate {R C : Type} [Fintype R] [Fintype C]
    (eR : R ≃ Fin (Fintype.card R)) (eC : C ≃ Fin (Fintype.card C))
    (A : Matrix R C ℚ) (b : R → ℚ) (y' : Fin (Fintype.card R) → ℚ)
    (hy : SparseCertificate (A.submatrix eR.symm eC.symm) (b ∘ eR.symm) y') :
    SparseCertificate A b (y' ∘ eR) := by
  refine ⟨fun i => hy.nonnegative (eR i), ?_, ?_, ?_⟩
  · ext j
    have hj := congrFun hy.annihilates (eC j)
    have hmul : ((A.submatrix eR.symm eC.symm)ᵀ *ᵥ y') (eC j) = (Aᵀ *ᵥ (y' ∘ eR)) j := by
      simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, Equiv.symm_apply_apply,
        Function.comp_apply]
      exact Fintype.sum_equiv eR.symm _ _ fun i => by simp
    simpa only [hmul, Pi.zero_apply] using hj
  · have hdot : (b ∘ eR.symm) ⬝ᵥ y' = b ⬝ᵥ (y' ∘ eR) := by
      simp only [dotProduct, Function.comp_apply]
      exact Fintype.sum_equiv eR.symm _ _ fun i => by simp
    exact hdot ▸ hy.negative
  · have hcard : (Finset.univ.filter fun i : R => (y' ∘ eR) i ≠ 0).card =
        (Finset.univ.filter fun i : Fin (Fintype.card R) => y' i ≠ 0).card :=
      Finset.card_bij (fun i _ => eR i)
        (fun i hi => by simpa using hi)
        (fun _ _ _ _ h => eR.injective h)
        (fun j hj => ⟨eR.symm j, by simpa using hj, by simp⟩)
    have hrank : (A.submatrix eR.symm eC.symm).rank = A.rank :=
      Matrix.rank_submatrix A eR.symm eC.symm
    simpa only [hcard, hrank] using hy.sparse

/-- Polymorphic verified `FeasibilityReply` solver over arbitrary finite index types, obtained by
reindexing onto `stronglyPolyFeasibilityReplyFin` via `Fintype.equivFin`. -/
noncomputable def stronglyPolyFeasibilityReply {R C : Type} [Fintype R] [Fintype C]
    (A : Matrix R C ℚ) (b : R → ℚ) : FeasibilityReply A b :=
  let eR := Fintype.equivFin R
  let eC := Fintype.equivFin C
  match stronglyPolyFeasibilityReplyFin (A.submatrix eR.symm eC.symm) (b ∘ eR.symm) with
  | .feasible x' hx' => .feasible (x' ∘ eC) (submatrix_mulVec_le eR eC A b x' hx')
  | .infeasible y' hy' => .infeasible (y' ∘ eR) (submatrix_sparseCertificate eR eC A b y' hy')

/-- End-to-end two-feasibility-call strongly polynomial rational LP optimizer for
`max {c ⬝ᵥ x | A *ᵥ x ≤ b}`. -/
noncomputable def stronglyPolyOptimization {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (c : Fin d → ℚ) :
    OptimizationReply A b c × ℕ :=
  (optimize A b c).run stronglyPolyFeasibilityReply

/-- **End-to-end rational LP optimization with at most 2 strongly polynomial feasibility calls**:
`stronglyPolyOptimization A b c` returns a verified `OptimizationReply A b c` using at most `2`
feasibility queries. -/
theorem stronglyPolyOptimization_calls_le_two {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (c : Fin d → ℚ) :
    (stronglyPolyOptimization A b c).2 ≤ 2 :=
  optimize_calls_le_two A b c stronglyPolyFeasibilityReply

/-- Explicit dimension-only minor-call upper bound on the joint primal–dual feasibility call used
by `stronglyPolyOptimization A b c`: `jointMatrix A b c` has `2 * m + 2 * d + 1` rows. -/
theorem jointMatrix_card_rows (m d : ℕ) :
    Fintype.card (Fin m ⊕ Fin m ⊕ Fin d ⊕ Fin d ⊕ Unit) = 2 * m + 2 * d + 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]
  omega

end FeasibilityAndOptimization

section NonVacuityChecks

/-- Non-vacuity check: `lllShortSelector` produces a valid bounded integer witness on `ℚ²`. -/
private example :
    let res := lllShortSelector 10 (![1 / 2, 1 / 3] : Fin 2 → ℚ)
    0 < res.1 ∧ res.1 ≤ searchDenominator 2 10 ^ 3 := by
  have h := lllShortSelector_correct (p := 2) (M := 10) (by decide) (by decide)
    (![1 / 2, 1 / 3] : Fin 2 → ℚ)
  exact ⟨h.1, h.2.1⟩

/-- Non-vacuity check: `stronglyPolySubspaceDecision` returns `true` on the complementary orthogonal
lines `D = !![1, 1]` and `E = !![1, -1]` in `ℚ²`. -/
private example :
    stronglyPolySubspaceDecision (!![(1 : ℚ), 1]) (!![(1 : ℚ), -1]) 0 = true := by
  have hD : LinearIndependent ℚ (!![(1 : ℚ), 1]).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    fin_cases i
    simpa [Fin.sum_univ_one] using h0
  have hE : LinearIndependent ℚ (!![(1 : ℚ), -1]).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    fin_cases i
    simpa [Fin.sum_univ_one] using h0
  have hDE : (!![(1 : ℚ), 1]) * (!![(1 : ℚ), -1])ᵀ = 0 := by
    ext i j
    fin_cases i; fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [stronglyPolySubspaceDecision_correct _ _ hD hE hDE rfl 0]
  refine ⟨![1, 1], Submodule.subset_span ⟨0, ?_⟩, ?_, by norm_num⟩
  · ext j; fin_cases j <;> rfl
  · intro j; fin_cases j <;> norm_num

/-- Non-vacuity check: `stronglyPolyFeasibility` returns a verified primal point on the feasible
rational system `x ≤ 2, -x ≤ 0`. -/
private example :
    let A : Matrix (Fin 2) (Fin 1) ℚ := !![1; -1]
    let b : Fin 2 → ℚ := ![2, 0]
    (stronglyPolyFeasibility A b).queries.length = 3 ∧
      ∃ x, (stronglyPolyFeasibility A b).value = some (.inl x) ∧ A *ᵥ x ≤ b := by
  let A : Matrix (Fin 2) (Fin 1) ℚ := !![1; -1]
  let b : Fin 2 → ℚ := ![2, 0]
  obtain ⟨hlen, _, hres⟩ := stronglyPolyFeasibility_spec A b
  refine ⟨hlen, ?_⟩
  rcases hres with hfeas | ⟨y, _, hy, _⟩
  · exact hfeas
  · exfalso
    have hx : A *ᵥ (![1] : Fin 1 → ℚ) ≤ b := by
      intro i; fin_cases i <;> norm_num [A, b, mulVec, dotProduct]
    have hle := weak_duality_transpose hx hy.nonnegative hy.annihilates
    rw [zero_dotProduct] at hle
    linarith [hy.negative]

/-- Non-vacuity check: `stronglyPolyFeasibility` returns a normalized sparse Farkas certificate on
the infeasible rational system `x ≤ -1, -x ≤ 0`. -/
private example :
    let A : Matrix (Fin 2) (Fin 1) ℚ := !![1; -1]
    let b : Fin 2 → ℚ := ![-1, 0]
    ∃ y, (stronglyPolyFeasibility A b).value = some (.inr y) ∧
      SparseCertificate A b y ∧ b ⬝ᵥ y = -1 := by
  let A : Matrix (Fin 2) (Fin 1) ℚ := !![1; -1]
  let b : Fin 2 → ℚ := ![-1, 0]
  obtain ⟨_, _, hres⟩ := stronglyPolyFeasibility_spec A b
  rcases hres with ⟨x, _, hAx⟩ | hinf
  · exfalso
    have h0 := hAx 0
    have h1 := hAx 1
    simp only [A, b, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith
  · exact hinf

/-- Non-vacuity check: `stronglyPolyOptimization` certifies the exact optimal value `2` on
`max x` subject to `0 ≤ x ≤ 2` in at most `2` feasibility calls. -/
private example :
    (stronglyPolyOptimization (!![1; -1] : Matrix (Fin 2) (Fin 1) ℚ) ![2, 0] ![1]).2 ≤ 2 ∧
    (match (stronglyPolyOptimization (!![1; -1] : Matrix (Fin 2) (Fin 1) ℚ) ![2, 0] ![1]).1 with
      | .optimal _ _ val _ _ _ _ _ _ _ => val = 2
      | _ => False) := by
  refine ⟨stronglyPolyOptimization_calls_le_two _ _ _, ?_⟩
  generalize (stronglyPolyOptimization (!![1; -1] : Matrix (Fin 2) (Fin 1) ℚ) ![2, 0] ![1]).1 = res
  cases res with
  | infeasible y hy =>
    exfalso
    have hx : (!![1; -1] : Matrix (Fin 2) (Fin 1) ℚ) *ᵥ ![2] ≤ ![2, 0] := by
      intro i; fin_cases i <;> norm_num [mulVec, dotProduct]
    have hle := weak_duality_transpose hx hy.nonnegative hy.annihilates
    rw [zero_dotProduct] at hle
    linarith [hy.negative]
  | optimal x _ val hx _ _ hcx _ hmax _ =>
    have hge : 2 ≤ val := by
      have h2 : (!![1; -1] : Matrix (Fin 2) (Fin 1) ℚ) *ᵥ ![2] ≤ ![2, 0] := by
        intro i; fin_cases i <;> norm_num [mulVec, dotProduct]
      simpa [dotProduct] using hmax ![2] h2
    have hle : val ≤ 2 := by
      have h0 := hx 0
      simp only [mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero] at h0
      have hc : (![1] : Fin 1 → ℚ) ⬝ᵥ x = x 0 := by simp [dotProduct]
      linarith
    linarith
  | unbounded _ v _ hray hgain =>
    exfalso
    have h0 := hray 0
    simp only [mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Pi.zero_apply] at h0
    have hc : (![1] : Fin 1 → ℚ) ⬝ᵥ v = v 0 := by simp [dotProduct]
    linarith

/-- Non-vacuity check: `stronglyPolyOptimization` certifies infeasibility on `x ≤ -1, -x ≤ 0`. -/
private example :
    match (stronglyPolyOptimization (!![1; -1] : Matrix (Fin 2) (Fin 1) ℚ) ![-1, 0] ![1]).1 with
    | .infeasible _ _ => True
    | _ => False := by
  generalize (stronglyPolyOptimization (!![1; -1] : Matrix (Fin 2) (Fin 1) ℚ) ![-1, 0] ![1]).1 = res
  cases res with
  | infeasible _ _ => trivial
  | optimal _ _ _ hx _ _ _ _ _ _ =>
    exfalso
    have h0 := hx 0
    have h1 := hx 1
    simp only [mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith
  | unbounded _ _ hx₀ _ _ =>
    exfalso
    have h0 := hx₀ 0
    have h1 := hx₀ 1
    simp only [mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith

/-- Non-vacuity check: `stronglyPolyOptimization` certifies unboundedness on `max x` s.t.
`-x ≤ 0`. -/
private example :
    match (stronglyPolyOptimization (!![-1] : Matrix (Fin 1) (Fin 1) ℚ) ![0] ![1]).1 with
    | .unbounded _ _ _ _ _ => True
    | _ => False := by
  generalize (stronglyPolyOptimization (!![-1] : Matrix (Fin 1) (Fin 1) ℚ) ![0] ![1]).1 = res
  cases res with
  | infeasible y hy =>
    exfalso
    have hx : (!![-1] : Matrix (Fin 1) (Fin 1) ℚ) *ᵥ ![0] ≤ ![0] := by
      intro i; fin_cases i; norm_num [mulVec, dotProduct]
    have hle := weak_duality_transpose hx hy.nonnegative hy.annihilates
    rw [zero_dotProduct] at hle
    linarith [hy.negative]
  | optimal _ _ val _ _ _ _ _ hmax _ =>
    exfalso
    have hx : (!![-1] : Matrix (Fin 1) (Fin 1) ℚ) *ᵥ ![max 0 (val + 1)] ≤ ![0] := by
      intro i; fin_cases i
      simp only [mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_fin_one, neg_mul, one_mul]
      linarith [le_max_left (0 : ℚ) (val + 1)]
    have hge := hmax ![max 0 (val + 1)] hx
    simp only [dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, one_mul] at hge
    linarith [le_max_right (0 : ℚ) (val + 1)]
  | unbounded _ _ _ _ _ => trivial

end NonVacuityChecks

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
