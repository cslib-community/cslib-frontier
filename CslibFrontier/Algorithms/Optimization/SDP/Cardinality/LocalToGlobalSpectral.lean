/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Order
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local-to-global spectral correlation and low-rank vector approximation

Formalizes the spectral local-to-global correlation theory and iterative column-subset low-rank
vector approximation of [BarakRaghavendraSteurer2011, Sections 4, 6, and 7, pp. 10, 16--19]:

- Threshold rank `thresholdRank hA τ` of a real symmetric matrix `A`, with antitone monotonicity,
  diagonal spectrum evaluation, and spectral bound `|λ_i| ≤ M` when every row has `L¹` norm `≤ M`
  (in particular `|λ_i| ≤ 1` for symmetric row-stochastic normalized adjacency matrices).
- Master PSD trace local-to-global inequality (`sq_max_zero_trace_mul_sub_le` and vector form
  `sq_max_zero_edgeCorr_sub_le`), yielding sharp forms of **BRS11 Lemma 6.1** (p. 16) and
  **BRS11 Lemma 4.1** (pp. 10, 16), together with the converse **Lemma 6.2** (p. 17) and the
  PSD matrix equivalence **Remark 6.3** (p. 17).
- **BRS11 Section 7** column-subset low-rank approximation: **Lemma 7.2** (p. 17), general
  antitone projector **Theorem 7.3** (p. 19), and span-orthogonal **Theorem 7.1** (pp. 17--18).

Note on primary-source corrections against `arXiv:1104.4680v1`:
- In Lemma 6.1 (p. 16), the Cauchy-Schwarz step omits the square on `q = ∑_{r ≤ m'} p_r`
  (`q² ≤ m' ∑ p_r² ≤ m' / m`), so the sharp threshold-rank lower bound is `(1 - 1 / C)² * m`
  rather than `(1 - 1 / C) * m` (refuted on the 5-vertex clique with self-loops at `C = 2`,
  `ε = 2 / 5`, `m = 5 / 2`), and correspondingly Lemma 4.1 holds with the sharp quadratic rate
  `ρ² / (4 * thresholdRank hA (ρ / 2))` rather than `Ω(ρ) / thresholdRank`.
- In Theorem 7.1 (p. 18), `weightedSqDirCorr` is not monotone under orthogonal projection
  (counterexample `v₁ = (√3 / 2, 1 / 2)`, `v₂ = (√3 / 2, -1 / 2)` projected onto the first axis),
  and Theorem 7.3 (p. 19) requires the orthogonal subspaces `W U` to be antitone in `U`; stopping
  at the minimum over `⌊1 / ε⌋ + 1` telescoping steps of Lemma 7.2 avoids the false monotonicity
  claim and yields the exact cardinality bound `|U| ≤ 1 / ε`.

## Main definitions

* `Cslib.Algorithms.Optimization.SDP.Cardinality.thresholdRank`: count of eigenvalues `≥ τ` of a
  real symmetric matrix.
* `Cslib.Algorithms.Optimization.SDP.Cardinality.avgNormSq`, `edgeCorr`, `globalSqCorr`,
  `globalAbsCorr`: average squared norm, graph-weighted local correlation, and global squared /
  absolute correlation of a vector family.
* `Cslib.Algorithms.Optimization.SDP.Cardinality.unitDir`, `weightedSqDirCorr`: unit direction
  (totalized to `0` at `0`) and Section 7 weighted squared directional correlation.

## Main results

* `Cslib.Algorithms.Optimization.SDP.Cardinality.abs_eigenvalues_le_of_rowAbsSum_le`:
  every eigenvalue of a symmetric matrix with row `L¹` sums `≤ M` satisfies `|λ_k| ≤ M`.
* `Cslib.Algorithms.Optimization.SDP.Cardinality.sq_max_zero_trace_mul_sub_le`,
  `sq_max_zero_edgeCorr_sub_le`: master division-free local-to-global spectral inequality.
* `Cslib.Algorithms.Optimization.SDP.Cardinality.thresholdRank_ge_of_local_global_corr`:
  BRS11 Lemma 6.1 (sharp `(1 - 1 / C)² * m` bound).
* `Cslib.Algorithms.Optimization.SDP.Cardinality.globalSqCorr_ge_of_edgeCorr`,
  `globalAbsCorr_ge_of_edgeCorr`: BRS11 Lemma 4.1 (sharp `ρ²` bound).
* `Cslib.Algorithms.Optimization.SDP.Cardinality.exists_vectors_of_le_thresholdRank`:
  BRS11 Lemma 6.2 (spectral converse).
* `Cslib.Algorithms.Optimization.SDP.Cardinality.exists_vectors_iff_exists_posSemidef`:
  BRS11 Remark 6.3 (PSD matrix characterization).
* `Cslib.Algorithms.Optimization.SDP.Cardinality.exists_unitDir_proj_avgNormSq_le`:
  BRS11 Lemma 7.2 (one-step directional norm drop).
* `Cslib.Algorithms.Optimization.SDP.Cardinality.exists_subset_proj_weightedSqDirCorr_le`,
  `exists_subset_orthSpan_weightedSqDirCorr_le`: BRS11 Theorems 7.3 and 7.1.

## References

* [B. Barak, P. Raghavendra, D. Steurer, *Rounding Semidefinite Programming Hierarchies via Global
  Correlation*][BarakRaghavendraSteurer2011], Sections 4, 6, and 7 (pp. 10, 16--19).

Built atop `CslibFrontier` foundations by Samuel Schlesinger and Abdulrahman Diaa
(`Foundations.LinearAlgebra.Matrix.Spectral`).
-/

public section

open Finset Matrix
open scoped RealInnerProductSpace BigOperators

namespace Cslib.Algorithms.Optimization.SDP.Cardinality

/-! ### Threshold rank and normalized adjacency spectrum -/

section ThresholdRank

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `τ`-threshold rank of a real symmetric matrix `A`: the number of eigenvalues `≥ τ`
[BarakRaghavendraSteurer2011, Section 1.1, p. 2; Section 6, p. 16]. -/
noncomputable def thresholdRank {A : Matrix V V ℝ} (hA : A.IsHermitian) (τ : ℝ) : ℕ :=
  (univ.filter fun i : V => τ ≤ hA.eigenvalues i).card

/-- Definitional formula for `thresholdRank`. -/
theorem thresholdRank_def {A : Matrix V V ℝ} (hA : A.IsHermitian) (τ : ℝ) :
    thresholdRank hA τ = (univ.filter fun i : V => τ ≤ hA.eigenvalues i).card := by rfl

/-- Threshold rank is at most the matrix dimension. -/
theorem thresholdRank_le_card {A : Matrix V V ℝ} (hA : A.IsHermitian) (τ : ℝ) :
    thresholdRank hA τ ≤ Fintype.card V :=
  (card_filter_le _ _).trans_eq card_univ

scoped grind_pattern thresholdRank_le_card => thresholdRank hA τ

/-- Threshold rank is antitone in the threshold `τ`. -/
theorem thresholdRank_antitone {A : Matrix V V ℝ} (hA : A.IsHermitian) {τ₁ τ₂ : ℝ}
    (h : τ₁ ≤ τ₂) : thresholdRank hA τ₂ ≤ thresholdRank hA τ₁ :=
  card_le_card fun _ hi => mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hi).2⟩

/-- If every eigenvalue is at least `τ`, then `thresholdRank hA τ = Fintype.card V`. -/
theorem thresholdRank_eq_card_of_le {A : Matrix V V ℝ} (hA : A.IsHermitian) {τ : ℝ}
    (h : ∀ i : V, τ ≤ hA.eigenvalues i) : thresholdRank hA τ = Fintype.card V := by
  rw [thresholdRank_def, filter_true_of_mem fun i _ => h i, card_univ]

/-- If every eigenvalue is strictly below `τ`, then `thresholdRank hA τ = 0`. -/
theorem thresholdRank_eq_zero_of_lt {A : Matrix V V ℝ} (hA : A.IsHermitian) {τ : ℝ}
    (h : ∀ i : V, hA.eigenvalues i < τ) : thresholdRank hA τ = 0 := by
  rw [thresholdRank_def, card_eq_zero, filter_eq_empty_iff]
  exact fun i _ => not_le.mpr (h i)

/-- The threshold rank of a real diagonal matrix counts diagonal entries `≥ τ`. -/
theorem thresholdRank_diagonal (d : V → ℝ) (τ : ℝ) :
    thresholdRank (Matrix.isHermitian_diagonal d) τ = (univ.filter fun i : V => τ ≤ d i).card := by
  have hA := Matrix.isHermitian_diagonal d
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hUU : Uᵀ * U = 1 :=
    Cslib.ForMathlib.Matrix.IsHermitian.eigenvectorUnitary_transpose_mul_self hA
  have hcp : (Matrix.diagonal d).charpoly = (Matrix.diagonal hA.eigenvalues).charpoly := by
    calc (Matrix.diagonal d).charpoly
        = (U * Matrix.diagonal hA.eigenvalues * Uᵀ).charpoly := by
          rw [← Cslib.ForMathlib.Matrix.IsHermitian.eq_mul_diagonal_mul_transpose hA]
      _ = (Uᵀ * (U * Matrix.diagonal hA.eigenvalues)).charpoly := Matrix.charpoly_mul_comm ..
      _ = (Matrix.diagonal hA.eigenvalues).charpoly := by
          rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal] at hcp
  have hroots : univ.val.map d = univ.val.map hA.eigenvalues := by
    have hr := congrArg Polynomial.roots hcp
    simpa [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ =>
      Polynomial.X_sub_C_ne_zero _), Polynomial.roots_X_sub_C] using hr
  have hfilt := congrArg (fun m : Multiset ℝ => (m.filter (τ ≤ ·)).card) hroots
  simpa only [thresholdRank_def, Finset.card_def, Finset.filter_val, Multiset.filter_map,
    Multiset.card_map, Function.comp_def] using hfilt.symm

/-- Every eigenvalue of a real symmetric matrix with row `L¹` norms at most `M` satisfies
`|λ_k| ≤ M` [BarakRaghavendraSteurer2011, Section 6, p. 16] (specializing to `[-1, 1]` at `M = 1`
for symmetric row-stochastic matrices). -/
theorem abs_eigenvalues_le_of_rowAbsSum_le {A : Matrix V V ℝ} (hA : A.IsHermitian) {M : ℝ}
    (hrow : ∀ i : V, ∑ j : V, |A i j| ≤ M) (k : V) :
    |hA.eigenvalues k| ≤ M := by
  let u : V → ℝ := ⇑(hA.eigenvectorBasis k)
  have hu_ne : u ≠ 0 := by
    intro h0
    have hnorm := hA.eigenvectorBasis.orthonormal.1 k
    have hzero : ‖hA.eigenvectorBasis k‖ = 0 := by
      rw [EuclideanSpace.norm_eq]
      simp [u, h0]
    linarith
  have : Nonempty V := ⟨k⟩
  obtain ⟨i₀, _, hi₀⟩ := exists_max_image univ (fun i => |u i|) univ_nonempty
  have hi₀_pos : 0 < |u i₀| := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu_ne
    exact (abs_pos.mpr hj).trans_le (hi₀ j (mem_univ j))
  have heig : (A *ᵥ u) i₀ = hA.eigenvalues k * u i₀ := by
    simpa [u] using congrFun (hA.mulVec_eigenvectorBasis k) i₀
  have hbound : |hA.eigenvalues k| * |u i₀| ≤ M * |u i₀| := by
    calc |hA.eigenvalues k| * |u i₀|
        = |hA.eigenvalues k * u i₀| := (abs_mul ..).symm
      _ = |∑ j : V, A i₀ j * u j| := by rw [← heig]; rfl
      _ ≤ ∑ j : V, |A i₀ j * u j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : V, |A i₀ j| * |u i₀| := sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hi₀ j (mem_univ j)) (abs_nonneg _)
      _ = (∑ j : V, |A i₀ j|) * |u i₀| := (sum_mul ..).symm
      _ ≤ M * |u i₀| := mul_le_mul_of_nonneg_right (hrow i₀) hi₀_pos.le
  exact le_of_mul_le_mul_right hbound hi₀_pos

end ThresholdRank

/-! ### Vector correlation functionals -/

section VectorCorrelation

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E]

/-- Uniform average squared norm `E_{i ∈ V}[‖v_i‖²]`. -/
noncomputable def avgNormSq (v : V → E) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖v i‖ ^ 2

/-- Definitional formula for `avgNormSq`. -/
theorem avgNormSq_def (v : V → E) :
    avgNormSq v = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖v i‖ ^ 2 := by rfl

/-- `avgNormSq` is always nonnegative. -/
theorem avgNormSq_nonneg (v : V → E) : 0 ≤ avgNormSq v :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _)

scoped grind_pattern avgNormSq_nonneg => avgNormSq v

/-- Unit-ball vectors have `avgNormSq v ≤ 1`. -/
theorem avgNormSq_le_one_of_norm_le_one {v : V → E} (h : ∀ i : V, ‖v i‖ ≤ 1) :
    avgNormSq v ≤ 1 := by
  by_cases hV : Fintype.card V = 0
  · simp [avgNormSq, hV]
  · have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    rw [avgNormSq, inv_mul_le_iff₀ hpos, mul_one]
    exact (sum_le_sum (g := fun _ : V => (1 : ℝ)) fun i _ => by
      nlinarith [h i, norm_nonneg (v i)]).trans_eq (by simp)

variable [InnerProductSpace ℝ E]

/-- Graph-weighted local correlation `E_{ij ∼ A}[⟪v_i, v_j⟫] = |V|⁻¹ ∑_{i, j} A_{ij} ⟪v_i, v_j⟫`.
-/
noncomputable def edgeCorr (A : Matrix V V ℝ) (v : V → E) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V, A i j * ⟪v i, v j⟫

/-- Definitional formula for `edgeCorr`. -/
theorem edgeCorr_def (A : Matrix V V ℝ) (v : V → E) :
    edgeCorr A v = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V, A i j * ⟪v i, v j⟫ := by rfl

/-- Global squared correlation `E_{i, j ∈ V}[⟪v_i, v_j⟫²]`. -/
noncomputable def globalSqCorr (v : V → E) : ℝ :=
  ((Fintype.card V : ℝ) ^ 2)⁻¹ * ∑ i : V, ∑ j : V, ⟪v i, v j⟫ ^ 2

/-- Definitional formula for `globalSqCorr`. -/
theorem globalSqCorr_def (v : V → E) :
    globalSqCorr v = ((Fintype.card V : ℝ) ^ 2)⁻¹ * ∑ i : V, ∑ j : V, ⟪v i, v j⟫ ^ 2 := by rfl

/-- `globalSqCorr` is always nonnegative. -/
theorem globalSqCorr_nonneg (v : V → E) : 0 ≤ globalSqCorr v :=
  mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

scoped grind_pattern globalSqCorr_nonneg => globalSqCorr v

/-- Global absolute correlation `E_{i, j ∈ V}[|⟪v_i, v_j⟫|]`. -/
noncomputable def globalAbsCorr (v : V → E) : ℝ :=
  ((Fintype.card V : ℝ) ^ 2)⁻¹ * ∑ i : V, ∑ j : V, |⟪v i, v j⟫|

/-- Definitional formula for `globalAbsCorr`. -/
theorem globalAbsCorr_def (v : V → E) :
    globalAbsCorr v = ((Fintype.card V : ℝ) ^ 2)⁻¹ * ∑ i : V, ∑ j : V, |⟪v i, v j⟫| := by rfl

/-- `globalAbsCorr` is always nonnegative. -/
theorem globalAbsCorr_nonneg (v : V → E) : 0 ≤ globalAbsCorr v :=
  mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

scoped grind_pattern globalAbsCorr_nonneg => globalAbsCorr v

/-- For unit-ball vectors, `globalSqCorr v ≤ globalAbsCorr v`. -/
theorem globalSqCorr_le_globalAbsCorr {v : V → E} (h : ∀ i : V, ‖v i‖ ≤ 1) :
    globalSqCorr v ≤ globalAbsCorr v := by
  rw [globalSqCorr, globalAbsCorr]
  refine mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) (inv_nonneg.mpr (sq_nonneg _))
  have habs : |⟪v i, v j⟫| ≤ 1 :=
    (abs_real_inner_le_norm (v i) (v j)).trans (by nlinarith [h i, h j, norm_nonneg (v i)])
  rw [← sq_abs]
  nlinarith [abs_nonneg ⟪v i, v j⟫]

end VectorCorrelation

/-! ### Local-to-global spectral correlation (BRS11 Lemmas 6.1, 4.1, 6.2, Remark 6.3) -/

section LocalToGlobal

section ScaledGram

variable {V : Type*} [Fintype V]

private theorem trace_mul_self_ge_sum_diag_sq {Y : Matrix V V ℝ} (hY : Y.IsHermitian) :
    ∑ r : V, Y r r ^ 2 ≤ (Y * Y).trace := by
  have hsym (r s : V) : Y s r = Y r s := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hY.eq r) s
  rw [Matrix.trace]
  refine sum_le_sum fun r _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact (show Y r r ^ 2 = Y r r * Y r r by ring).trans_le <|
    single_le_sum (f := fun s => Y r s * Y s r)
      (fun s _ => by rw [hsym r s]; exact mul_self_nonneg _) (mem_univ r)

private noncomputable def scaledGram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : V → E) : Matrix V V ℝ :=
  (Fintype.card V : ℝ)⁻¹ • Matrix.gram ℝ v

private theorem scaledGram_posSemidef {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : V → E) : (scaledGram v).PosSemidef :=
  (Matrix.posSemidef_gram (𝕜 := ℝ) v).smul (inv_nonneg.mpr (Nat.cast_nonneg _))

private theorem scaledGram_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : V → E) : (scaledGram v).trace = avgNormSq v := by
  rw [scaledGram, Matrix.trace_smul, smul_eq_mul, avgNormSq, Matrix.trace]
  exact congrArg _ (sum_congr rfl fun i _ => by
    rw [Matrix.diag_apply, Matrix.gram_apply, real_inner_self_eq_norm_sq])

private theorem scaledGram_trace_mul_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : V → E) :
    (scaledGram v * scaledGram v).trace = globalSqCorr v := by
  rw [scaledGram, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
    ← mul_inv, ← sq, globalSqCorr, Matrix.trace]
  exact congrArg _ (sum_congr rfl fun i _ => by
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact sum_congr rfl fun j _ => by
      rw [Matrix.gram_apply, Matrix.gram_apply, real_inner_comm (v j) (v i), sq])

private theorem trace_mul_scaledGram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Matrix V V ℝ) (v : V → E) :
    (A * scaledGram v).trace = edgeCorr A v := by
  rw [scaledGram, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, edgeCorr, Matrix.trace]
  exact congrArg _ (sum_congr rfl fun i _ => by
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact sum_congr rfl fun j _ => by rw [Matrix.gram_apply, real_inner_comm (v j) (v i)])

/-- **BRS11 Remark 6.3** [BarakRaghavendraSteurer2011, p. 17]: existence of vectors with
`edgeCorr A v ≥ 1 - ε`, `globalSqCorr v ≤ 1 / m`, and `avgNormSq v = 1` is equivalent to
existence of a PSD matrix `X` with `Tr(A X) ≥ 1 - ε`, `Tr(X²) ≤ 1 / m`, and `Tr(X) = 1`. -/
theorem exists_vectors_iff_exists_posSemidef (A : Matrix V V ℝ) (ε m : ℝ) :
    (∃ v : V → EuclideanSpace ℝ V,
      1 - ε ≤ edgeCorr A v ∧ globalSqCorr v ≤ 1 / m ∧ avgNormSq v = 1) ↔
    (∃ X : Matrix V V ℝ,
      X.PosSemidef ∧ 1 - ε ≤ (A * X).trace ∧ (X * X).trace ≤ 1 / m ∧ X.trace = 1) := by
  refine ⟨fun ⟨v, h1, h2, h3⟩ =>
    ⟨scaledGram v, scaledGram_posSemidef v,
      (trace_mul_scaledGram A v).symm ▸ h1,
      (scaledGram_trace_mul_self v).symm ▸ h2,
      (scaledGram_trace v).trans h3⟩, fun ⟨X, hX, h1, h2, h3⟩ => ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Matrix.trace] at h3
  · have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    obtain ⟨v, hv⟩ := (hX.smul hVpos.le).exists_gram_vectors (Equiv.refl V)
    have hsg : scaledGram v = X := by
      ext i j
      simp only [scaledGram, Matrix.smul_apply, Matrix.gram_apply, smul_eq_mul, hv i j,
        inv_mul_cancel_left₀ hVpos.ne']
    exact ⟨v, by rwa [← trace_mul_scaledGram, hsg], by rwa [← scaledGram_trace_mul_self, hsg],
      by rwa [← scaledGram_trace, hsg]⟩

end ScaledGram

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Master PSD trace local-to-global spectral inequality: for symmetric `A` with eigenvalues
`≤ 1`, PSD `X`, and any threshold `τ : ℝ`,
`(max 0 (Tr(A X) - τ Tr(X)))² ≤ (1 - τ)² * thresholdRank hA τ * Tr(X²)`. -/
theorem sq_max_zero_trace_mul_sub_le {A X : Matrix V V ℝ} (hA : A.IsHermitian)
    (heig : ∀ i : V, hA.eigenvalues i ≤ 1) (hX : X.PosSemidef) (τ : ℝ) :
    max 0 ((A * X).trace - τ * X.trace) ^ 2 ≤
      (1 - τ) ^ 2 * (thresholdRank hA τ : ℝ) * (X * X).trace := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let Y : Matrix V V ℝ := Uᵀ * X * U
  have hY : Y.PosSemidef := by
    simpa [Y, Matrix.conjTranspose_eq_transpose_of_trivial] using hX.conjTranspose_mul_mul_same U
  have hUt : (Uᵀ)ᴴ * Uᵀ = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Cslib.ForMathlib.Matrix.IsHermitian.eigenvectorUnitary_mul_transpose_self hA
  have hYeq : Y = Uᵀ * X * (Uᵀ)ᴴ := by
    simp only [Y, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have htrY : Y.trace = X.trace := hYeq ▸ Matrix.trace_isometry_mul_conjTranspose hUt X
  have htrY2 : (Y * Y).trace = (X * X).trace := by
    rw [hYeq, Matrix.isometry_mul_conjTranspose_mul hUt,
      Matrix.trace_isometry_mul_conjTranspose hUt]
  have htrAX : (A * X).trace = ∑ r : V, hA.eigenvalues r * Y r r := by
    conv_lhs => rw [Cslib.ForMathlib.Matrix.IsHermitian.eq_mul_diagonal_mul_transpose hA]
    rw [show (U * Matrix.diagonal hA.eigenvalues * Uᵀ * X).trace =
        (Matrix.diagonal hA.eigenvalues * Y).trace by
      simp only [Y, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm U]
      simp only [Matrix.mul_assoc]]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  have hp_nonneg (r : V) : 0 ≤ Y r r := hY.diag_nonneg
  let S := univ.filter fun r : V => τ ≤ hA.eigenvalues r
  set q := ∑ r ∈ S, Y r r
  have hlin : (A * X).trace - τ * X.trace ≤ (1 - τ) * q := by
    rw [htrAX, ← htrY, Matrix.trace, mul_sum, ← sum_sub_distrib, ← sum_filter_add_sum_filter_not
      univ (fun r : V => τ ≤ hA.eigenvalues r)]
    simp only [Matrix.diag_apply]
    have h1 : ∑ r ∈ S, (hA.eigenvalues r * Y r r - τ * Y r r) ≤ (1 - τ) * q := by
      rw [mul_sum]
      exact sum_le_sum fun r _ => by nlinarith [heig r, hp_nonneg r]
    have h2 : ∑ r ∈ univ.filter (fun r : V => ¬ τ ≤ hA.eigenvalues r),
        (hA.eigenvalues r * Y r r - τ * Y r r) ≤ 0 :=
      sum_nonpos fun r hr => by nlinarith [not_le.mp (mem_filter.mp hr).2, hp_nonneg r]
    linarith
  have hcs : q ^ 2 ≤ (thresholdRank hA τ : ℝ) * (X * X).trace := by
    calc q ^ 2 = (∑ r ∈ S, (1 : ℝ) * Y r r) ^ 2 := by simp [q]
      _ ≤ (∑ _ ∈ S, (1 : ℝ) ^ 2) * ∑ r ∈ S, Y r r ^ 2 := sum_mul_sq_le_sq_mul_sq S _ _
      _ ≤ (thresholdRank hA τ : ℝ) * ∑ r : V, Y r r ^ 2 := by
          simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, thresholdRank_def, S]
          exact mul_le_mul_of_nonneg_left
            (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (Nat.cast_nonneg _)
      _ ≤ (thresholdRank hA τ : ℝ) * (X * X).trace := by
          rw [← htrY2]
          exact mul_le_mul_of_nonneg_left (trace_mul_self_ge_sum_diag_sq hY.isHermitian)
            (Nat.cast_nonneg _)
  have hmax : max 0 ((A * X).trace - τ * X.trace) ≤ (1 - τ) * q :=
    max_le ((sum_nonneg fun r hr =>
      mul_nonneg (sub_nonneg.mpr ((mem_filter.mp hr).2.trans (heig r))) (hp_nonneg r)).trans_eq
        (mul_sum S (fun r => Y r r) (1 - τ)).symm) hlin
  calc max 0 ((A * X).trace - τ * X.trace) ^ 2
      ≤ ((1 - τ) * q) ^ 2 := pow_le_pow_left₀ (le_max_left _ _) hmax 2
    _ = (1 - τ) ^ 2 * q ^ 2 := mul_pow ..
    _ ≤ (1 - τ) ^ 2 * ((thresholdRank hA τ : ℝ) * (X * X).trace) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (1 - τ) ^ 2 * (thresholdRank hA τ : ℝ) * (X * X).trace := by ring

/-- Vector form of the master local-to-global spectral inequality: for symmetric `A` with
eigenvalues `≤ 1`, any vector family `v`, and any threshold `τ : ℝ`,
`(max 0 (edgeCorr A v - τ * avgNormSq v))² ≤ (1 - τ)² * thresholdRank hA τ * globalSqCorr v`. -/
theorem sq_max_zero_edgeCorr_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (heig : ∀ i : V, hA.eigenvalues i ≤ 1)
    (v : V → E) (τ : ℝ) :
    max 0 (edgeCorr A v - τ * avgNormSq v) ^ 2 ≤
      (1 - τ) ^ 2 * (thresholdRank hA τ : ℝ) * globalSqCorr v := by
  have h := sq_max_zero_trace_mul_sub_le hA heig (scaledGram_posSemidef v) τ
  rwa [trace_mul_scaledGram, scaledGram_trace, scaledGram_trace_mul_self] at h

/-- **BRS11 Lemma 6.1** (sharp corrected bound) [BarakRaghavendraSteurer2011, p. 16]:
if `edgeCorr A v ≥ 1 - ε`, `globalSqCorr v ≤ 1 / m`, and `avgNormSq v = 1`, then for every
`C ≥ 1`, `thresholdRank hA (1 - C * ε) ≥ (1 - 1 / C)² * m`.
(Corrects the dropped square in the Cauchy–Schwarz step of `arXiv:1104.4680v1`, p. 16.) -/
theorem thresholdRank_ge_of_local_global_corr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (heig : ∀ i : V, hA.eigenvalues i ≤ 1) (v : V → E) {ε m C : ℝ} (hC : 1 ≤ C)
    (hnorm : avgNormSq v = 1) (hlocal : 1 - ε ≤ edgeCorr A v) (hglobal : globalSqCorr v ≤ 1 / m) :
    (1 - 1 / C) ^ 2 * m ≤ (thresholdRank hA (1 - C * ε) : ℝ) := by
  by_cases hm : m ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hm).trans (Nat.cast_nonneg _)
  push Not at hm
  have h1 := sq_max_zero_edgeCorr_sub_le hA heig v 1
  simp only [sub_self, zero_pow two_ne_zero, zero_mul, one_mul, hnorm] at h1
  have hε0 : 0 ≤ ε := by
    linarith [sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _)), le_max_right 0 (edgeCorr A v - 1)]
  rcases eq_or_lt_of_le hC with rfl | hClt
  · simp
  rcases eq_or_lt_of_le hε0 with rfl | hεpos
  · let s := univ.filter fun i : V => hA.eigenvalues i < 1
    let δ : ℝ := if hs : s.Nonempty then (1 - s.sup' hs hA.eigenvalues) / 2 else 1
    have hδ : 0 < δ := by
      dsimp only [δ]
      split_ifs with hs
      · linarith [(Finset.sup'_lt_iff hs).mpr fun i hi => (mem_filter.mp hi).2]
      · exact zero_lt_one
    have htr : thresholdRank hA (1 - δ) = thresholdRank hA 1 := by
      refine congrArg Finset.card (Finset.filter_congr fun i _ => ⟨fun hi => ?_, fun hi => by
        linarith⟩)
      by_contra hlt
      have his : i ∈ s := mem_filter.mpr ⟨mem_univ i, not_le.mp hlt⟩
      have hs : s.Nonempty := ⟨i, his⟩
      have hsup := Finset.le_sup' hA.eigenvalues his
      have hsup1 : s.sup' hs hA.eigenvalues < 1 :=
        (Finset.sup'_lt_iff hs).mpr fun j hj => (mem_filter.mp hj).2
      simp only [δ, hs, ↓reduceDIte] at hi
      linarith
    have hmaster := (sq_max_zero_edgeCorr_sub_le hA heig v (1 - δ)).trans
      (mul_le_mul_of_nonneg_left hglobal (by positivity))
    rw [hnorm, mul_one, htr, show 1 - (1 - δ) = δ by ring, mul_one_div,
      le_div_iff₀ hm] at hmaster
    have hgap : δ ^ 2 ≤ max 0 (edgeCorr A v - (1 - δ)) ^ 2 :=
      pow_le_pow_left₀ hδ.le ((show δ ≤ edgeCorr A v - (1 - δ) by linarith).trans
        (le_max_right _ _)) 2
    have hm_le : m ≤ (thresholdRank hA 1 : ℝ) := by
      nlinarith [sq_pos_of_pos hδ, mul_le_mul_of_nonneg_right hgap hm.le]
    have h1C : (1 - 1 / C) ^ 2 ≤ 1 := by
      nlinarith [div_nonneg zero_le_one (zero_le_one.trans hC),
        div_le_one_of_le₀ hC (zero_le_one.trans hC)]
    simpa only [mul_zero, sub_zero] using
      (mul_le_mul_of_nonneg_right h1C hm.le).trans (by rwa [one_mul])
  · have hmaster := (sq_max_zero_edgeCorr_sub_le hA heig v (1 - C * ε)).trans
      (mul_le_mul_of_nonneg_left hglobal (by positivity))
    rw [hnorm, mul_one, show 1 - (1 - C * ε) = C * ε by ring, mul_one_div,
      le_div_iff₀ hm] at hmaster
    have hgap : ((C - 1) * ε) ^ 2 ≤ max 0 (edgeCorr A v - (1 - C * ε)) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) ((show (C - 1) * ε ≤ edgeCorr A v - (1 - C * ε) by
        linarith).trans (le_max_right _ _)) 2
    have hCe : 0 < (C * ε) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hgap hm.le,
      show ((C - 1) * ε) ^ 2 * m = (1 - 1 / C) ^ 2 * m * (C * ε) ^ 2 by
        field_simp [show C ≠ 0 by linarith]]

/-- **BRS11 Lemma 4.1** (`L²` form, sharp `ρ²` rate) [BarakRaghavendraSteurer2011, pp. 10, 16]:
if `avgNormSq v ≤ 1` and `edgeCorr A v ≥ ρ > 0`, then `thresholdRank hA (ρ / 2) > 0` and
`globalSqCorr v ≥ ρ² / (4 * thresholdRank hA (ρ / 2))`. -/
theorem globalSqCorr_ge_of_edgeCorr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (heig : ∀ i : V, hA.eigenvalues i ≤ 1)
    (v : V → E) {ρ : ℝ} (hρ : 0 < ρ) (hnorm : avgNormSq v ≤ 1) (hlocal : ρ ≤ edgeCorr A v) :
    0 < thresholdRank hA (ρ / 2) ∧
      ρ ^ 2 / (4 * (thresholdRank hA (ρ / 2) : ℝ)) ≤ globalSqCorr v := by
  have hρ_le : ρ ≤ 1 := by
    have h1 := sq_max_zero_edgeCorr_sub_le hA heig v 1
    simp only [sub_self, zero_pow two_ne_zero, zero_mul] at h1
    have h0 : max 0 (edgeCorr A v - 1 * avgNormSq v) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
    linarith [le_max_right 0 (edgeCorr A v - 1 * avgNormSq v)]
  have hmaster := sq_max_zero_edgeCorr_sub_le hA heig v (ρ / 2)
  have hgap : ρ / 2 ≤ max 0 (edgeCorr A v - ρ / 2 * avgNormSq v) :=
    (show ρ / 2 ≤ edgeCorr A v - ρ / 2 * avgNormSq v by nlinarith).trans (le_max_right _ _)
  have hbound : (ρ / 2) ^ 2 ≤ (thresholdRank hA (ρ / 2) : ℝ) * globalSqCorr v := by
    calc (ρ / 2) ^ 2
        ≤ max 0 (edgeCorr A v - ρ / 2 * avgNormSq v) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hgap 2
      _ ≤ (1 - ρ / 2) ^ 2 * (thresholdRank hA (ρ / 2) : ℝ) * globalSqCorr v := hmaster
      _ ≤ 1 * (thresholdRank hA (ρ / 2) : ℝ) * globalSqCorr v := by
          have h1m : (1 - ρ / 2) ^ 2 ≤ 1 := by nlinarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1m (Nat.cast_nonneg _)) (globalSqCorr_nonneg v)
      _ = (thresholdRank hA (ρ / 2) : ℝ) * globalSqCorr v := by ring
  have hrpos : 0 < thresholdRank hA (ρ / 2) := by
    by_contra h0
    have h0' : thresholdRank hA (ρ / 2) = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', Nat.cast_zero, zero_mul] at hbound
    nlinarith
  refine ⟨hrpos, ?_⟩
  have hr : (0 : ℝ) < thresholdRank hA (ρ / 2) := Nat.cast_pos.mpr hrpos
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **BRS11 Lemma 4.1** (`L¹` form, sharp `ρ²` rate) [BarakRaghavendraSteurer2011, pp. 10, 16]:
for unit-ball vectors with `edgeCorr A v ≥ ρ > 0`,
`globalAbsCorr v ≥ ρ² / (4 * thresholdRank hA (ρ / 2))`. -/
theorem globalAbsCorr_ge_of_edgeCorr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (heig : ∀ i : V, hA.eigenvalues i ≤ 1)
    (v : V → E) {ρ : ℝ} (hρ : 0 < ρ) (hball : ∀ i : V, ‖v i‖ ≤ 1) (hlocal : ρ ≤ edgeCorr A v) :
    ρ ^ 2 / (4 * (thresholdRank hA (ρ / 2) : ℝ)) ≤ globalAbsCorr v :=
  (globalSqCorr_ge_of_edgeCorr hA heig v hρ (avgNormSq_le_one_of_norm_le_one hball) hlocal).2.trans
    (globalSqCorr_le_globalAbsCorr hball)

private theorem eigenvectorBasis_quad_form {A : Matrix V V ℝ} (hA : A.IsHermitian) (k : V) :
    ∑ i : V, ∑ j : V,
        A i j * ((hA.eigenvectorBasis k) i * (hA.eigenvectorBasis k) j) =
      hA.eigenvalues k := by
  have hmul (i : V) : ∑ j : V, A i j * (hA.eigenvectorBasis k) j =
      hA.eigenvalues k * (hA.eigenvectorBasis k) i := by
    simpa [Matrix.mulVec, dotProduct] using congrFun (hA.mulVec_eigenvectorBasis k) i
  have hnorm : ∑ i : V, (hA.eigenvectorBasis k) i * (hA.eigenvectorBasis k) i = 1 := by
    have h : ⟪hA.eigenvectorBasis k, hA.eigenvectorBasis k⟫ = 1 := by
      rw [orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal k k, ite_eq_left rfl]
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using h
  calc ∑ i : V, ∑ j : V, A i j * ((hA.eigenvectorBasis k) i * (hA.eigenvectorBasis k) j)
      = ∑ i : V, (hA.eigenvectorBasis k) i * ∑ j : V, A i j * (hA.eigenvectorBasis k) j :=
        sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ = hA.eigenvalues k * ∑ i : V, (hA.eigenvectorBasis k) i * (hA.eigenvectorBasis k) i := by
        simp_rw [hmul, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ = hA.eigenvalues k := by rw [hnorm, mul_one]

omit [DecidableEq V] in
private theorem sum_sum_sq_orth_eq_card {m : ℕ} (f : Fin m → V → ℝ)
    (horth : ∀ r s : Fin m, ∑ i : V, f r i * f s i = if r = s then 1 else 0) :
    ∑ i : V, ∑ j : V, (∑ r : Fin m, f r i * f r j) ^ 2 = (m : ℝ) := by
  have hstep (i j : V) : (∑ r : Fin m, f r i * f r j) ^ 2 =
      ∑ r : Fin m, ∑ s : Fin m, (f r i * f s i) * (f r j * f s j) := by
    simp_rw [sq, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [hstep]
  rw [sum_congr rfl fun _ _ => sum_comm, sum_comm,
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm, sum_congr rfl fun _ _ => sum_comm]
  simp_rw [← sum_mul_sum, horth]
  simp

/-- **BRS11 Lemma 6.2** (converse to Lemma 6.1) [BarakRaghavendraSteurer2011, p. 17]:
if `thresholdRank hA (1 - ε) ≥ m > 0`, there exist `v : V → EuclideanSpace ℝ (Fin m)` with
`edgeCorr A v ≥ 1 - ε`, `globalSqCorr v = 1 / m`, and `avgNormSq v = 1`. -/
theorem exists_vectors_of_le_thresholdRank {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {ε : ℝ} {m : ℕ} (hm : 0 < m) (hrank : m ≤ thresholdRank hA (1 - ε)) :
    ∃ v : V → EuclideanSpace ℝ (Fin m),
      1 - ε ≤ edgeCorr A v ∧ globalSqCorr v = 1 / (m : ℝ) ∧ avgNormSq v = 1 := by
  let S := univ.filter fun k : V => 1 - ε ≤ hA.eigenvalues k
  have hS : m ≤ S.card := hrank
  obtain ⟨T, hTS, hTm⟩ := exists_subset_card_eq hS
  let idx : Fin m ≃ ↥T := (Fintype.equivFinOfCardEq (by simp [hTm])).symm
  have hVpos : (0 : ℝ) < Fintype.card V :=
    Nat.cast_pos.mpr (hm.trans_le (hrank.trans (thresholdRank_le_card hA (1 - ε))))
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let f : Fin m → V → ℝ := fun r i => (hA.eigenvectorBasis (idx r).val) i
  let c : ℝ := Real.sqrt ((Fintype.card V : ℝ) / (m : ℝ))
  have hc2 : c ^ 2 = (Fintype.card V : ℝ) / (m : ℝ) := Real.sq_sqrt (by positivity)
  let v : V → EuclideanSpace ℝ (Fin m) := fun i => WithLp.toLp 2 fun r : Fin m => c * f r i
  have hinner (i j : V) :
      ⟪v i, v j⟫ = ((Fintype.card V : ℝ) / (m : ℝ)) * ∑ r : Fin m, f r i * f r j := by
    rw [PiLp.inner_apply, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    simp only [v, RCLike.inner_apply, conj_trivial]
    rw [← hc2]; ring
  have horth (r s : Fin m) : ∑ i : V, f r i * f s i = if r = s then 1 else 0 := by
    have h := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal (idx r).val (idx s).val
    simpa [f, PiLp.inner_apply, mul_comm, Subtype.ext_iff, idx.injective.eq_iff] using h
  refine ⟨v, ?_, ?_, ?_⟩
  · have hedge : edgeCorr A v = (m : ℝ)⁻¹ * ∑ r : Fin m, hA.eigenvalues (idx r).val := by
      have hsum : ∑ i : V, ∑ j : V, A i j * ∑ r : Fin m, f r i * f r j =
          ∑ r : Fin m, hA.eigenvalues (idx r).val := by
        calc ∑ i : V, ∑ j : V, A i j * ∑ r : Fin m, f r i * f r j
            = ∑ i : V, ∑ j : V, ∑ r : Fin m, A i j * (f r i * f r j) :=
              sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_sum ..
          _ = ∑ i : V, ∑ r : Fin m, ∑ j : V, A i j * (f r i * f r j) :=
              sum_congr rfl fun _ _ => sum_comm
          _ = ∑ r : Fin m, ∑ i : V, ∑ j : V, A i j * (f r i * f r j) := sum_comm
          _ = ∑ r : Fin m, hA.eigenvalues (idx r).val :=
              sum_congr rfl fun r _ => eigenvectorBasis_quad_form hA (idx r).val
      rw [edgeCorr]
      simp_rw [hinner, ← mul_assoc, mul_comm (A _ _), mul_assoc, ← mul_sum, hsum]
      field_simp [hVpos.ne', hmpos.ne']
    rw [hedge, inv_mul_eq_div, le_div_iff₀ hmpos]
    exact (by simp; ring : (1 - ε) * (m : ℝ) = ∑ _ : Fin m, (1 - ε)).trans_le <|
      sum_le_sum fun r _ => (mem_filter.mp (hTS (idx r).property)).2
  · rw [globalSqCorr]
    simp_rw [hinner, mul_pow, ← mul_sum, sum_sum_sq_orth_eq_card f horth]
    field_simp [hVpos.ne', hmpos.ne']
  · rw [avgNormSq]
    simp_rw [← real_inner_self_eq_norm_sq, hinner, ← mul_sum]
    rw [sum_comm]
    simp only [horth, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hVpos.ne', hmpos.ne']

end LocalToGlobal

/-! ### Column-subset low-rank vector approximation (BRS11 Section 7) -/

section LowRankApprox

variable {E : Type*} [NormedAddCommGroup E]

/-- Unit vector in the direction of `x` (totalized to `0` at `x = 0`). -/
noncomputable def unitDir [NormedSpace ℝ E] (x : E) : E := (‖x‖)⁻¹ • x

/-- Definitional formula for `unitDir`. -/
theorem unitDir_def [NormedSpace ℝ E] (x : E) : unitDir x = (‖x‖)⁻¹ • x := by rfl

/-- The unit direction of `0` is `0`. -/
@[simp, scoped grind =] theorem unitDir_zero [NormedSpace ℝ E] : unitDir (0 : E) = 0 := by
  simp [unitDir]

/-- Every nonzero vector has unit-norm `unitDir`. -/
theorem norm_unitDir_of_ne_zero [NormedSpace ℝ E] {x : E} (hx : x ≠ 0) : ‖unitDir x‖ = 1 := by
  rw [unitDir, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Every vector has `‖unitDir x‖ ≤ 1`. -/
theorem norm_unitDir_le_one [NormedSpace ℝ E] (x : E) : ‖unitDir x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [norm_unitDir_of_ne_zero hx]

scoped grind_pattern norm_unitDir_le_one => unitDir x

/-- Unconditional directional inner-product identity:
`⟪x, unitDir y⟫² = ‖x‖² * ⟪unitDir x, unitDir y⟫²`. -/
theorem sq_inner_unitDir_eq [InnerProductSpace ℝ E] (x y : E) :
    ⟪x, unitDir y⟫ ^ 2 = ‖x‖ ^ 2 * ⟪unitDir x, unitDir y⟫ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    conv_rhs => rw [unitDir_def x]
    rw [inner_smul_left, starRingEnd_apply, star_trivial, mul_pow, inv_pow,
      mul_inv_cancel_left₀ (pow_ne_zero 2 hnx)]

/-- BRS11 Section 7 weighted squared directional correlation
`E_{i, j ∈ V}[‖v_i‖ ‖v_j‖ ⟪v̄_i, v̄_j⟫²]`. -/
noncomputable def weightedSqDirCorr {V : Type*} [Fintype V] [InnerProductSpace ℝ E]
    (v : V → E) : ℝ :=
  ((Fintype.card V : ℝ) ^ 2)⁻¹ *
    ∑ i : V, ∑ j : V, ‖v i‖ * ‖v j‖ * ⟪unitDir (v i), unitDir (v j)⟫ ^ 2

/-- Definitional formula for `weightedSqDirCorr`. -/
theorem weightedSqDirCorr_def {V : Type*} [Fintype V] [InnerProductSpace ℝ E] (v : V → E) :
    weightedSqDirCorr v =
      ((Fintype.card V : ℝ) ^ 2)⁻¹ *
        ∑ i : V, ∑ j : V, ‖v i‖ * ‖v j‖ * ⟪unitDir (v i), unitDir (v j)⟫ ^ 2 := by rfl

/-- `weightedSqDirCorr` is always nonnegative. -/
theorem weightedSqDirCorr_nonneg {V : Type*} [Fintype V] [InnerProductSpace ℝ E] (v : V → E) :
    0 ≤ weightedSqDirCorr v :=
  mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)

scoped grind_pattern weightedSqDirCorr_nonneg => weightedSqDirCorr v

private theorem norm_sub_inner_unitDir_sq [InnerProductSpace ℝ E] (x y : E) :
    ‖x - ⟪x, unitDir y⟫ • unitDir y‖ ^ 2 = ‖x‖ ^ 2 - ‖x‖ ^ 2 * ⟪unitDir x, unitDir y⟫ ^ 2 := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      norm_unitDir_of_ne_zero hy, mul_one, sq_abs, ← sq_inner_unitDir_eq]
    ring

/-- **BRS11 Lemma 7.2** [BarakRaghavendraSteurer2011, p. 17]: there exists an index `j ∈ V` whose
unit direction `u = unitDir (v j)` reduces `avgNormSq` by at least `weightedSqDirCorr v`. -/
theorem exists_unitDir_proj_avgNormSq_le {V : Type*} [Fintype V] [Nonempty V]
    [InnerProductSpace ℝ E] (v : V → E) :
    ∃ j : V,
      avgNormSq (fun i => v i - ⟪v i, unitDir (v j)⟫ • unitDir (v j)) ≤
        avgNormSq v - weightedSqDirCorr v := by
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have havg : (Fintype.card V : ℝ)⁻¹ * ∑ j : V,
        avgNormSq (fun i => v i - ⟪v i, unitDir (v j)⟫ • unitDir (v j)) ≤
      avgNormSq v - weightedSqDirCorr v := by
    simp_rw [avgNormSq, norm_sub_inner_unitDir_sq, sum_sub_distrib, mul_sub, sum_sub_distrib,
      sum_const, card_univ, nsmul_eq_mul, mul_sub, ← mul_sum, ← mul_assoc,
      inv_mul_cancel₀ hVpos.ne', one_mul, ← mul_inv, ← sq]
    rw [sub_le_sub_iff_left, weightedSqDirCorr]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
    have hsym : ∑ j : V, ∑ i : V, ‖v i‖ ^ 2 * ⟪unitDir (v i), unitDir (v j)⟫ ^ 2 =
        ∑ i : V, ∑ j : V, ‖v j‖ ^ 2 * ⟪unitDir (v i), unitDir (v j)⟫ ^ 2 :=
      sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [real_inner_comm]
    have h2 : 2 * ∑ j : V, ∑ i : V, ‖v i‖ ^ 2 * ⟪unitDir (v i), unitDir (v j)⟫ ^ 2 =
        ∑ i : V, ∑ j : V, (‖v i‖ ^ 2 + ‖v j‖ ^ 2) * ⟪unitDir (v i), unitDir (v j)⟫ ^ 2 := by
      rw [two_mul]
      conv_lhs => arg 1; rw [sum_comm]
      rw [hsym, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
    have hle : 2 * ∑ i : V, ∑ j : V, ‖v i‖ * ‖v j‖ * ⟪unitDir (v i), unitDir (v j)⟫ ^ 2 ≤
        ∑ i : V, ∑ j : V, (‖v i‖ ^ 2 + ‖v j‖ ^ 2) * ⟪unitDir (v i), unitDir (v j)⟫ ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      exact sum_le_sum fun j _ => by
        nlinarith [sq_nonneg (‖v i‖ - ‖v j‖), sq_nonneg ⟪unitDir (v i), unitDir (v j)⟫]
    linarith
  by_contra hall
  push Not at hall
  have hlt : (Fintype.card V : ℝ) * (avgNormSq v - weightedSqDirCorr v) <
      ∑ j : V, avgNormSq (fun i => v i - ⟪v i, unitDir (v j)⟫ • unitDir (v j)) := by
    have h := sum_lt_sum_of_nonempty (univ_nonempty (α := V)) fun j _ => hall j
    simpa only [sum_const, card_univ, nsmul_eq_mul] using h
  rw [inv_mul_le_iff₀ hVpos] at havg
  linarith

private theorem norm_starProjection_insert_le [InnerProductSpace ℝ E]
    {W₁ W₂ : Submodule ℝ E} [W₁.HasOrthogonalProjection] [W₂.HasOrthogonalProjection]
    (hle : W₂ ≤ W₁) {x y : E} (hy : y ∈ W₂ᗮ) :
    ‖W₂.starProjection x‖ ^ 2 ≤
      ‖W₁.starProjection x -
        ⟪W₁.starProjection x, unitDir (W₁.starProjection y)⟫ •
          unitDir (W₁.starProjection y)‖ ^ 2 := by
  let p := W₂.starProjection x
  let wx := W₁.starProjection x
  let u := unitDir (W₁.starProjection y)
  let q := wx - ⟪wx, u⟫ • u
  have hsub_orth : wx - p ∈ W₂ᗮ := by
    simpa [sub_sub_sub_cancel_left] using W₂ᗮ.sub_mem (W₂.sub_starProjection_mem_orthogonal x)
      (Submodule.orthogonal_le hle (W₁.sub_starProjection_mem_orthogonal x))
  have hu_orth : u ∈ W₂ᗮ := W₂ᗮ.smul_mem _ <| by
    simpa using W₂ᗮ.sub_mem hy
      (Submodule.orthogonal_le hle (W₁.sub_starProjection_mem_orthogonal y))
  have horth : ⟪p, q - p⟫ = 0 := by
    rw [show q - p = (wx - p) - ⟪wx, u⟫ • u from sub_right_comm .., inner_sub_right,
      inner_smul_right, hsub_orth p (W₂.starProjection_apply_mem x),
      hu_orth p (W₂.starProjection_apply_mem x), mul_zero, sub_zero]
  have hpyth : ‖q‖ ^ 2 = ‖p‖ ^ 2 + ‖q - p‖ ^ 2 := by
    conv_lhs => rw [← add_sub_cancel p q]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  nlinarith [sq_nonneg ‖q - p‖]

/-- **BRS11 Theorem 7.3** [BarakRaghavendraSteurer2011, p. 19]: given vectors with `avgNormSq v ≤ 1`
and an antitone family of orthogonal-projection subspaces `W U` orthogonal to `v '' U`, for every
`ε > 0` there exists `U : Finset V` with `|U| ≤ 1 / ε` and
`weightedSqDirCorr (fun i => (W U).starProjection (v i)) ≤ ε`. -/
theorem exists_subset_proj_weightedSqDirCorr_le {V : Type*} [Fintype V]
    [InnerProductSpace ℝ E] (v : V → E) (hnorm : avgNormSq v ≤ 1)
    (W : Finset V → Submodule ℝ E) [∀ U, (W U).HasOrthogonalProjection]
    (hanti : ∀ {U₁ U₂ : Finset V}, U₁ ⊆ U₂ → W U₂ ≤ W U₁)
    (horth : ∀ (U : Finset V), ∀ j ∈ U, v j ∈ (W U)ᗮ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Finset V, (U.card : ℝ) ≤ 1 / ε ∧
      weightedSqDirCorr (fun i => (W U).starProjection (v i)) ≤ ε := by
  classical
  by_cases hV : Nonempty V
  · let w (U : Finset V) (i : V) : E := (W U).starProjection (v i)
    have hstep (U : Finset V) : ∃ j : V,
        avgNormSq (w (insert j U)) ≤ avgNormSq (w U) - weightedSqDirCorr (w U) := by
      obtain ⟨j, hj⟩ := exists_unitDir_proj_avgNormSq_le (w U)
      refine ⟨j, (?_ : avgNormSq (w (insert j U)) ≤ _).trans hj⟩
      rw [avgNormSq, avgNormSq]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
      exact norm_starProjection_insert_le (hanti (subset_insert j U))
        (horth (insert j U) j (mem_insert_self j U))
    let seq : ℕ → Finset V :=
      Nat.rec ∅ fun _ U => insert (Classical.choose (hstep U)) U
    have hcard : ∀ t : ℕ, (seq t).card ≤ t := by
      intro t; induction t with
      | zero => simp [seq]
      | succ t ih => exact (card_insert_le _ _).trans (Nat.succ_le_succ ih)
    have hdrop (t : ℕ) :
        weightedSqDirCorr (w (seq t)) ≤ avgNormSq (w (seq t)) - avgNormSq (w (seq (t + 1))) := by
      linarith [Classical.choose_spec (hstep (seq t))]
    have h0 : avgNormSq (w (seq 0)) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg _))).trans hnorm
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((W (seq 0)).norm_starProjection_apply_le (v i)) 2
    let k : ℕ := Nat.floor (1 / ε)
    have hex : ∃ t : Fin (k + 1), weightedSqDirCorr (w (seq t.val)) ≤ ε := by
      by_contra hall
      push Not at hall
      have hsum_gt : ((k + 1 : ℕ) : ℝ) * ε <
          ∑ t ∈ range (k + 1), weightedSqDirCorr (w (seq t)) := by
        have h := sum_lt_sum_of_nonempty (s := range (k + 1)) (f := fun _ => ε)
          (g := fun t => weightedSqDirCorr (w (seq t)))
          ⟨0, mem_range.mpr (Nat.succ_pos k)⟩ fun t ht => hall ⟨t, mem_range.mp ht⟩
        simpa only [sum_const, card_range, nsmul_eq_mul] using h
      have htele : ∑ t ∈ range (k + 1), weightedSqDirCorr (w (seq t)) ≤ 1 := by
        calc ∑ t ∈ range (k + 1), weightedSqDirCorr (w (seq t))
            ≤ ∑ t ∈ range (k + 1), (avgNormSq (w (seq t)) - avgNormSq (w (seq (t + 1)))) :=
              sum_le_sum fun t _ => hdrop t
          _ = avgNormSq (w (seq 0)) - avgNormSq (w (seq (k + 1))) :=
              sum_range_sub' (fun t => avgNormSq (w (seq t))) (k + 1)
          _ ≤ 1 := by linarith [h0, avgNormSq_nonneg (w (seq (k + 1)))]
      have hlt : 1 < ((k + 1 : ℕ) : ℝ) * ε := by
        have hfl := Nat.lt_floor_add_one (1 / ε)
        rw [div_lt_iff₀ hε] at hfl
        simpa [k, Nat.cast_add, Nat.cast_one] using hfl
      linarith
    obtain ⟨t, ht⟩ := hex
    exact ⟨seq t.val,
      (Nat.cast_le.mpr ((hcard t.val).trans (Nat.lt_succ_iff.mp t.isLt))).trans
        (Nat.floor_le (by positivity)), ht⟩
  · refine ⟨∅, by simp only [card_empty, CharP.cast_eq_zero]; positivity, ?_⟩
    have h0 : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hV)
    simp [weightedSqDirCorr, h0, hε.le]

/-- **BRS11 Theorem 7.1** [BarakRaghavendraSteurer2011, pp. 17--18]: for any vectors `v : V → E`
with `avgNormSq v ≤ 1` and `ε > 0`, there exists `U : Finset V` with `|U| ≤ 1 / ε` such that the
projections `w_i = Q_U v_i` orthogonal to `span(v '' U)` satisfy `weightedSqDirCorr w ≤ ε`. -/
theorem exists_subset_orthSpan_weightedSqDirCorr_le {V : Type*} [Fintype V]
    [InnerProductSpace ℝ E] (v : V → E) (hnorm : avgNormSq v ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Finset V, (U.card : ℝ) ≤ 1 / ε ∧
      let K := Submodule.span ℝ (v '' (U : Set V))
      have : FiniteDimensional ℝ K :=
        FiniteDimensional.span_of_finite ℝ ((U.finite_toSet).image v)
      weightedSqDirCorr (fun i => v i - K.starProjection (v i)) ≤ ε := by
  let K (U : Finset V) : Submodule ℝ E := Submodule.span ℝ (v '' (U : Set V))
  have hfd (U : Finset V) : FiniteDimensional ℝ (K U) :=
    FiniteDimensional.span_of_finite ℝ ((U.finite_toSet).image v)
  have hprojK (U : Finset V) : (K U).HasOrthogonalProjection :=
    have := hfd U; inferInstance
  have hprojW (U : Finset V) : ((K U)ᗮ).HasOrthogonalProjection :=
    have := hprojK U; inferInstance
  obtain ⟨U, hUcard, hUw⟩ := exists_subset_proj_weightedSqDirCorr_le v hnorm (fun U => (K U)ᗮ)
    (fun hsub =>
      Submodule.orthogonal_le (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub))))
    (fun U j hj => Submodule.le_orthogonal_orthogonal _
      (Submodule.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩))
    hε
  refine ⟨U, hUcard, ?_⟩
  have heq : (fun i => v i - (K U).starProjection (v i)) =
      (fun i => (K U)ᗮ.starProjection (v i)) := funext fun i => by
    have := (K U).starProjection_add_starProjection_orthogonal (v i)
    exact (eq_sub_of_add_eq' this).symm
  dsimp only
  rw [show (fun i => v i - (Submodule.span ℝ (v '' (U : Set V))).starProjection (v i)) =
      (fun i => (K U)ᗮ.starProjection (v i)) from heq]
  exact hUw

end LowRankApprox

/-! ### Inline boundary and non-vacuity witnesses -/

private example :
    let d : Fin 2 → ℝ := ![(1 : ℝ), 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
    let hA : A.IsHermitian := Matrix.isHermitian_diagonal d
    thresholdRank hA (1 / 2) = 1 ∧
      ∀ (v : Fin 2 → EuclideanSpace ℝ (Fin 2)),
        (∀ i, ‖v i‖ ≤ 1) → (1 / 2 : ℝ) ≤ edgeCorr A v →
          (1 / 2 : ℝ) ^ 2 / (4 * (thresholdRank hA (1 / 4) : ℝ)) ≤ globalAbsCorr v := by
  let d : Fin 2 → ℝ := ![(1 : ℝ), 0]
  have heig : ∀ i : Fin 2, (Matrix.isHermitian_diagonal d).eigenvalues i ≤ 1 := fun i =>
    (le_abs_self _).trans <| abs_eigenvalues_le_of_rowAbsSum_le (Matrix.isHermitian_diagonal d)
      (fun r => by fin_cases r <;> simp [d, Fin.sum_univ_two]) i
  refine ⟨?_, fun v hv hloc => by
    have hq : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
    rw [← hq]
    exact globalAbsCorr_ge_of_edgeCorr (Matrix.isHermitian_diagonal d) heig v
      (by norm_num) hv hloc⟩
  rw [thresholdRank_diagonal]
  have hset : (univ.filter fun i : Fin 2 => (1 / 2 : ℝ) ≤ d i) = {0} := by
    ext i
    fin_cases i <;> simp [d]
    norm_num
  rw [hset, card_singleton]

private example :
    let d : Fin 5 → ℝ := ![(1 : ℝ), 0, 0, 0, 0]
    let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal d
    let X : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![3 / 5, 1 / 10, 1 / 10, 1 / 10, 1 / 10]
    let hA : A.IsHermitian := Matrix.isHermitian_diagonal d
    X.PosSemidef ∧ (A * X).trace = 1 - 2 / 5 ∧ (X * X).trace = 1 / (5 / 2 : ℝ) ∧ X.trace = 1 ∧
      (thresholdRank hA (1 - 2 * (2 / 5)) : ℝ) = 1 ∧
      ((1 - 1 / (2 : ℝ)) ^ 2 * (5 / 2 : ℝ) ≤ (thresholdRank hA (1 - 2 * (2 / 5)) : ℝ)) ∧
      ((thresholdRank hA (1 - 2 * (2 / 5)) : ℝ) < (1 - 1 / (2 : ℝ)) * (5 / 2 : ℝ)) := by
  let d : Fin 5 → ℝ := ![(1 : ℝ), 0, 0, 0, 0]
  have htr : thresholdRank (Matrix.isHermitian_diagonal d) (1 - 2 * (2 / 5)) = 1 := by
    rw [thresholdRank_diagonal]
    have hset : (univ.filter fun i : Fin 5 => (1 - 2 * (2 / 5) : ℝ) ≤ d i) = {0} := by
      ext i; fin_cases i <;> (simp [d]; norm_num)
    rw [hset, card_singleton]
  refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun i => by fin_cases i <;> norm_num,
    by simp [Matrix.trace, Fin.sum_univ_five]; norm_num,
    by simp [Matrix.trace, Fin.sum_univ_five]; norm_num,
    by simp [Matrix.trace, Fin.sum_univ_five]; norm_num,
    by exact_mod_cast htr, by rw [htr]; norm_num, by rw [htr]; norm_num⟩

end Cslib.Algorithms.Optimization.SDP.Cardinality
