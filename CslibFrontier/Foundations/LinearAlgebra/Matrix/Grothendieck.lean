/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Foundations.Probability.Gaussian.Sheppard
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Grothendieck's inequality, Krivine's constant, and cut-norm equivalence

This file proves Grothendieck's inequality [Grothendieck1953] with Krivine's explicit constant
`K_Kriv = π / (2 * log (1 + √2))` [Krivine1979] and the Alon–Naor cut-norm equivalence
[AlonNaor2006, §3, Lemma 3.1]:

1. **Krivine's finite-dimensional sine-lift (`Matrix.exists_krivine_sine_lift`):**
   Setting `c = log (1 + √2)` (so `sinh c = 1`), the two entire functions
   `f₊(t) = (sinh (c * t) + sin (c * t)) / 2` and `f₋(t) = (sinh (c * t) - sin (c * t)) / 2`
   have nonnegative Taylor coefficients. Applying the Schur product theorem
   (`Matrix.PosSemidef.hadamard`) and passing to the limit shows that `f₊` and `f₋` preserve
   positive semidefiniteness entrywise on any finite Gram matrix `G`. Factoring the resulting PSD
   matrices via the real spectral theorem yields finite-dimensional unit vectors `X i, Y j` in
   `EuclideanSpace ℝ ((m ⊕ n) ⊕ (m ⊕ n))` satisfying `⟪X i, Y j⟫ = sin (c * ⟪u i, v j⟫)` for any
   unit vectors `u i, v j` in an arbitrary real inner product space `H`.

2. **Grothendieck's inequality with Krivine's constant (`Matrix.grothendieck_inequality`):**
   Lifting general unit-ball vectors (`‖u i‖ ≤ 1`, `‖v j‖ ≤ 1`) to unit vectors in
   `WithLp 2 (WithLp 2 (H × ℝ) × ℝ)` via two orthogonal coordinates, applying the Krivine
   sine-lift, and rounding by a single standard Gaussian vector via Sheppard's exact formula
   (`ProbabilityTheory.measureReal_stdGaussian_zero_mem_uIoc_eq_arccos`) gives
   `|∑ i, ∑ j, A i j * ⟪u i, v j⟫| ≤ krivineConstant * A.inftyToOneNorm`.

3. **Alon–Naor cut-norm equivalence (`Matrix.cutNorm_le_inftyToOneNorm`,
   `Matrix.inftyToOneNorm_le_four_mul_cutNorm`,
   `Matrix.abs_sum_inner_le_four_mul_krivineConstant_cutNorm`):**
   Every real matrix `A` satisfies `A.cutNorm ≤ A.inftyToOneNorm ≤ 4 * A.cutNorm`, yielding the
   cut-norm SDP bound `|∑ i, ∑ j, A i j * ⟪u i, v j⟫| ≤ 4 * krivineConstant * A.cutNorm`.

4. **CHSH lower bound (`Matrix.sqrt_two_le_of_grothendieck`,
   `Matrix.sqrt_two_le_krivineConstant`):** evaluating the `2 × 2` CHSH matrix `[[1, 1], [1, -1]]`
   with Tsirelson's optimal unit vectors [Cirelson1980] certifies that *every* valid Grothendieck
   constant `K` satisfies `√2 ≤ K` (and in particular `√2 ≤ krivineConstant`).

## Scope

* Real finite matrices `Matrix m n ℝ` and real inner product spaces `H`.
* Proves Krivine's explicit upper bound `π / (2 * log (1 + √2))` rather than the non-explicit
  Braverman–Makarychev–Makarychev–Naor strict improvement.

## Main definitions

* `Matrix.krivineConstant`: Krivine's constant `π / (2 * log (1 + √2))`.
* `Matrix.inftyToOneNorm`: the `ℓ∞ → ℓ₁` bilinear norm
  `max_{σ, τ ∈ {±1}} |∑ i, ∑ j, A i j σ i τ j|`.
* `Matrix.cutNorm`: the cut-norm `max_{S, T} |∑ i ∈ S, ∑ j ∈ T, A i j|`.

## Main results

* `Matrix.exists_krivine_sine_lift`: Krivine's finite-dimensional sine-lift for unit vectors.
* `Matrix.grothendieck_inequality`: Grothendieck's inequality with Krivine's constant for all
  unit-ball vectors in any real inner product space.
* `Matrix.cutNorm_le_inftyToOneNorm`, `Matrix.inftyToOneNorm_le_four_mul_cutNorm`: exact factor-4
  equivalence between `cutNorm` and `inftyToOneNorm`.
* `Matrix.abs_sum_inner_le_four_mul_krivineConstant_cutNorm`: cut-norm Grothendieck bound.
* `Matrix.sqrt_two_le_of_grothendieck`, `Matrix.sqrt_two_le_krivineConstant`: universal CHSH lower
  bound `√2 ≤ K` for every valid Grothendieck constant (and hence `√2 ≤ krivineConstant`).

## References

* [A. Grothendieck, *Résumé de la théorie métrique des produits tensoriels
  topologiques*][Grothendieck1953]
* [J.-L. Krivine, *Constantes de Grothendieck et fonctions de type positif sur les
  sphères*][Krivine1979]
* [N. Alon and A. Naor, *Approximating the Cut-Norm via Grothendieck's Inequality*][AlonNaor2006]
* [W. F. Sheppard, *On the application of the theory of error to cases of normal distribution
  and normal correlation*][Sheppard1899]
* [B. S. Cirel'son, *Quantum generalizations of Bell's inequality*][Cirelson1980]
-/

public section

namespace Matrix

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace Interval Topology

/-! ### Krivine's constant and matrix bilinear norms -/

section Defs

/-- Krivine's constant `π / (2 * log (1 + √2))` [Krivine1979]. -/
noncomputable def krivineConstant : ℝ :=
  Real.pi / (2 * Real.log (1 + √2))

/-- Definitional formula for `krivineConstant`. -/
theorem krivineConstant_eq : krivineConstant = Real.pi / (2 * Real.log (1 + √2)) := by rfl

private theorem log_one_add_sqrt_two_pos : 0 < Real.log (1 + √2) :=
  Real.log_pos (by linarith [Real.sqrt_pos.mpr zero_lt_two])

private theorem log_one_add_sqrt_two_lt_pi_div_two : Real.log (1 + √2) < Real.pi / 2 := by
  have h1 : Real.log (1 + √2) ≤ √2 := by
    have hpos : (0 : ℝ) < 1 + √2 := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  have h2 : √2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  linarith [Real.pi_gt_three]

private theorem sinh_log_one_add_sqrt_two : Real.sinh (Real.log (1 + √2)) = 1 := by
  have hpos : (0 : ℝ) < 1 + √2 := by positivity
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hpos]
  have hinv : (1 + √2)⁻¹ = √2 - 1 := by
    have hmul : (1 + √2) * (√2 - 1) = 1 := by
      have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
      nlinarith
    exact inv_eq_of_mul_eq_one_right hmul
  rw [hinv]
  ring

/-- Krivine's constant is strictly positive. -/
theorem krivineConstant_pos : 0 < krivineConstant :=
  div_pos Real.pi_pos (mul_pos zero_lt_two log_one_add_sqrt_two_pos)

/-- The `ℓ∞ → ℓ₁` bilinear norm of a real matrix:
`max_{σ ∈ {±1}^m, τ ∈ {±1}^n} |∑ i, ∑ j, A i j * σ i * τ j|`. -/
noncomputable def inftyToOneNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  sSup (Set.range fun p : (m → Bool) × (n → Bool) =>
    |∑ i, ∑ j, A i j * (if p.1 i then (1 : ℝ) else -1) * (if p.2 j then (1 : ℝ) else -1)|)

/-- The cut-norm of a real matrix [AlonNaor2006, §1]:
`max_{S ⊆ m, T ⊆ n} |∑ i ∈ S, ∑ j ∈ T, A i j|`. -/
noncomputable def cutNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  sSup (Set.range fun p : (m → Bool) × (n → Bool) =>
    |∑ i ∈ Finset.univ.filter (fun i => p.1 i = true),
      ∑ j ∈ Finset.univ.filter (fun j => p.2 j = true), A i j|)

/-- Every `±1`-valued bilinear evaluation is bounded by `inftyToOneNorm`. -/
theorem abs_sum_sign_le_inftyToOneNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (σ : m → Bool) (τ : n → Bool) :
    |∑ i, ∑ j, A i j * (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1)| ≤
      A.inftyToOneNorm :=
  le_csSup (Set.finite_range _).bddAbove ⟨(σ, τ), rfl⟩

/-- Characterization of upper bounds on `inftyToOneNorm`. -/
theorem inftyToOneNorm_le_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) {C : ℝ} :
    A.inftyToOneNorm ≤ C ↔
      ∀ (σ : m → Bool) (τ : n → Bool),
        |∑ i, ∑ j, A i j * (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1)| ≤ C := by
  refine ⟨fun h σ τ => (abs_sum_sign_le_inftyToOneNorm A σ τ).trans h, fun h => ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨σ, τ⟩, rfl⟩
  exact h σ τ

/-- `inftyToOneNorm` is nonnegative. -/
theorem inftyToOneNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ A.inftyToOneNorm :=
  (abs_nonneg _).trans (abs_sum_sign_le_inftyToOneNorm A (fun _ => false) (fun _ => false))

/-- Every submatrix sum is bounded in absolute value by `cutNorm`. -/
theorem abs_sum_le_cutNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (S : Finset m) (T : Finset n) :
    |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ A.cutNorm := by
  classical
  let σ : m → Bool := fun i => decide (i ∈ S)
  let τ : n → Bool := fun j => decide (j ∈ T)
  have hS : Finset.univ.filter (fun i => σ i = true) = S := by
    ext i; simp [σ]
  have hT : Finset.univ.filter (fun j => τ j = true) = T := by
    ext j; simp [τ]
  have hle : |∑ i ∈ Finset.univ.filter (fun i => σ i = true),
      ∑ j ∈ Finset.univ.filter (fun j => τ j = true), A i j| ≤ A.cutNorm :=
    le_csSup (Set.finite_range _).bddAbove ⟨(σ, τ), rfl⟩
  rwa [hS, hT] at hle

/-- Characterization of upper bounds on `cutNorm`. -/
theorem cutNorm_le_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) {C : ℝ} :
    A.cutNorm ≤ C ↔ ∀ (S : Finset m) (T : Finset n), |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ C := by
  refine ⟨fun h S T => (abs_sum_le_cutNorm A S T).trans h, fun h => ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨σ, τ⟩, rfl⟩
  exact h _ _

/-- `cutNorm` is nonnegative. -/
theorem cutNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ A.cutNorm :=
  (abs_nonneg _).trans (abs_sum_le_cutNorm A ∅ ∅)

end Defs

/-! ### Krivine's finite-dimensional sine-lift -/

section KrivineLift

/-- Entrywise `k`-th Hadamard power of a real matrix `G` (for `k ≥ 1`). -/
private def hadamardPow {ι : Type*} (G : Matrix ι ι ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => G i j ^ k

/-- Every positive Hadamard power `G^{\circ (k + 1)}` of a PSD matrix is PSD, by induction using
Mathlib's Schur product theorem `Matrix.PosSemidef.hadamard`. -/
private theorem posSemidef_hadamardPow_succ {ι : Type*} {G : Matrix ι ι ℝ}
    (hG : G.PosSemidef) : ∀ k : ℕ, (hadamardPow G (k + 1)).PosSemidef
  | 0 => by
    have heq : hadamardPow G 1 = G := by ext i j; simp [hadamardPow]
    rwa [heq]
  | k + 1 => by
    have heq : hadamardPow G (k + 2) = hadamardPow G (k + 1) ⊙ G := by
      ext i j; simp [hadamardPow, Matrix.hadamard_apply, pow_succ]
    rw [heq]
    exact (posSemidef_hadamardPow_succ hG k).hadamard hG

/-- Entrywise application of an odd power series with nonnegative coefficients preserves positive
semidefiniteness. -/
private theorem posSemidef_of_hasSum_odd {ι : Type*} [Finite ι] {G : Matrix ι ι ℝ}
    (hG : G.PosSemidef) {f : ℝ → ℝ} {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hsum : ∀ t : ℝ, HasSum (fun k => a k * t ^ (2 * k + 1)) (f t)) :
    (Matrix.of fun i j => f (G i j)).PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsym : (Matrix.of fun i j => f (G i j)).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    have hij : G j i = G i j := by
      have h := congrFun (congrFun hG.isHermitian.eq i) j
      simpa [Matrix.conjTranspose_apply, star_trivial] using h
    rw [hij]
  refine ⟨hsym, fun v => ?_⟩
  let partialMat : ℕ → Matrix ι ι ℝ := fun K =>
    ∑ k ∈ Finset.range K, a k • hadamardPow G (2 * k + 1)
  have hpart_nonneg : ∀ K : ℕ, 0 ≤ star v ⬝ᵥ (partialMat K *ᵥ v) := fun K => by
    have hpsd : (partialMat K).PosSemidef := by
      induction K with
      | zero => simpa [partialMat] using Matrix.PosSemidef.zero
      | succ K ih =>
        have hstep : partialMat (K + 1) = partialMat K + a K • hadamardPow G (2 * K + 1) := by
          simp [partialMat, Finset.sum_range_succ]
        rw [hstep]
        exact ih.add ((posSemidef_hadamardPow_succ hG (2 * K)).smul (ha K))
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
  have htend_entry : ∀ p : ι × ι,
      Tendsto (fun K => v p.1 * v p.2 * ∑ k ∈ Finset.range K, a k * G p.1 p.2 ^ (2 * k + 1))
        atTop (𝓝 (v p.1 * v p.2 * f (G p.1 p.2))) :=
    fun p => (hsum (G p.1 p.2)).tendsto_sum_nat.const_mul (v p.1 * v p.2)
  have htend : Tendsto (fun K => star v ⬝ᵥ (partialMat K *ᵥ v)) atTop
      (𝓝 (star v ⬝ᵥ ((Matrix.of fun i j => f (G i j)) *ᵥ v))) := by
    have hrew : ∀ K : ℕ, star v ⬝ᵥ (partialMat K *ᵥ v) =
        ∑ p : ι × ι, v p.1 * v p.2 * ∑ k ∈ Finset.range K, a k * G p.1 p.2 ^ (2 * k + 1) := by
      intro K
      rw [Fintype.sum_prod_type]
      simp only [dotProduct, star_trivial, Matrix.mulVec, partialMat, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, hadamardPow, Matrix.of_apply, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => by ring
    have hlim_eq : star v ⬝ᵥ ((Matrix.of fun i j => f (G i j)) *ᵥ v) =
        ∑ p : ι × ι, v p.1 * v p.2 * f (G p.1 p.2) := by
      rw [Fintype.sum_prod_type]
      simp only [dotProduct, star_trivial, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hrew, hlim_eq]
    exact tendsto_finsetSum Finset.univ fun p _ => htend_entry p
  exact ge_of_tendsto' htend hpart_nonneg

/-- Real PSD Gram factorization via the spectral theorem: every `M : Matrix ι ι ℝ` with
`M.PosSemidef` satisfies `M = B * Bᵀ` for some `B : Matrix ι ι ℝ`. -/
private theorem exists_mul_transpose_self_of_posSemidef {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) : ∃ B : Matrix ι ι ℝ, ∀ i j, ∑ k, B i k * B j k = M i j := by
  classical
  have hH : M.IsHermitian := hM.isHermitian
  let ev : ι → ℝ := hH.eigenvalues
  let U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  let B : Matrix ι ι ℝ := Matrix.of fun i k => U i k * √(ev k)
  refine ⟨B, fun i j => ?_⟩
  have hspec := congrFun (congrFun hH.spectral_theorem i) j
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial,
    Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] at hspec
  rw [hspec]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hinner : ∑ x : ι, U i x * (if x = k then ev x else 0) = U i k * ev k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ k)).elim
  change B i k * B j k = (∑ x : ι, U i x * (if x = k then ev x else 0)) * U j k
  rw [hinner]
  have hev0 : 0 ≤ ev k := hM.eigenvalues_nonneg k
  have hsq : √(ev k) * √(ev k) = ev k := Real.mul_self_sqrt hev0
  simp only [B, Matrix.of_apply]
  calc U i k * √(ev k) * (U j k * √(ev k))
      = U i k * (√(ev k) * √(ev k)) * U j k := by ring
    _ = U i k * ev k * U j k := by rw [hsq]

/-- **Krivine's finite-dimensional sine-lift** [Krivine1979]: for any unit vectors `u i` (`i : m`)
and `v j` (`j : n`) in a real inner product space `H`, there exist unit vectors `X i, Y j` in
`EuclideanSpace ℝ ((m ⊕ n) ⊕ (m ⊕ n))` such that
`⟪X i, Y j⟫ = sin (log (1 + √2) * ⟪u i, v j⟫)` for all `i, j`. -/
theorem exists_krivine_sine_lift {m n : Type*} [Fintype m] [Fintype n]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : m → H) (v : n → H) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    ∃ (X : m → EuclideanSpace ℝ ((m ⊕ n) ⊕ (m ⊕ n)))
      (Y : n → EuclideanSpace ℝ ((m ⊕ n) ⊕ (m ⊕ n))),
      (∀ i, ‖X i‖ = 1) ∧ (∀ j, ‖Y j‖ = 1) ∧
      ∀ i j, ⟪X i, Y j⟫ = Real.sin (Real.log (1 + √2) * ⟪u i, v j⟫) := by
  classical
  set c : ℝ := Real.log (1 + √2)
  have hc_pos : 0 < c := log_one_add_sqrt_two_pos
  let w : m ⊕ n → H := Sum.elim u v
  let G : Matrix (m ⊕ n) (m ⊕ n) ℝ := Matrix.gram ℝ w
  have hG_psd : G.PosSemidef := Matrix.posSemidef_gram ℝ w
  have hG_diag : ∀ a : m ⊕ n, G a a = 1 := fun a => by
    cases a with
    | inl i => simp [G, w, hu i]
    | inr j => simp [G, w, hv j]
  let fSign : ℝ → ℝ → ℝ := fun s t => (Real.sinh (c * t) + s * Real.sin (c * t)) / 2
  let aSign : ℝ → ℕ → ℝ := fun s k =>
    ((1 + s * (-1 : ℝ) ^ k) / 2) * c ^ (2 * k + 1) / (2 * k + 1).factorial
  have hSign_psd : ∀ s : ℝ, s = 1 ∨ s = -1 →
      (Matrix.of fun a b => fSign s (G a b)).PosSemidef := fun s hs => by
    refine posSemidef_of_hasSum_odd hG_psd (a := aSign s) (fun k => ?_) (fun t => ?_)
    · have h1 : (0 : ℝ) ≤ 1 + s * (-1 : ℝ) ^ k := by
        rcases hs with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ k with h | h <;> linarith
      dsimp only [aSign]; positivity
    · have h := ((Real.hasSum_sinh (c * t)).add ((Real.hasSum_sin (c * t)).mul_left s)).div_const 2
      refine h.congr_fun fun k => ?_
      dsimp only [aSign]
      rw [mul_pow]
      ring
  obtain ⟨Bp, hBp⟩ := exists_mul_transpose_self_of_posSemidef (hSign_psd 1 (Or.inl rfl))
  obtain ⟨Bm, hBm⟩ := exists_mul_transpose_self_of_posSemidef (hSign_psd (-1) (Or.inr rfl))
  let mkVec : (m ⊕ n) → ℝ → EuclideanSpace ℝ ((m ⊕ n) ⊕ (m ⊕ n)) := fun a s =>
    WithLp.toLp 2 (Sum.elim (fun k => Bp a k) (fun k => s * Bm a k))
  have hsinh1 : Real.sinh (c * 1) = 1 := by simpa [c] using sinh_log_one_add_sqrt_two
  have hmk_norm : ∀ a (s : ℝ), s ^ 2 = 1 → ‖mkVec a s‖ = 1 := fun a s hs => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]
    simp only [mkVec, Real.norm_eq_abs, sq_abs, mul_pow, hs, one_mul, Sum.elim_inl, Sum.elim_inr]
    simp_rw [sq]
    rw [hBp a a, hBm a a]
    simp only [Matrix.of_apply, hG_diag, fSign]
    linarith
  refine ⟨fun i => mkVec (Sum.inl i) 1, fun j => mkVec (Sum.inr j) (-1),
    fun i => hmk_norm _ 1 (by norm_num), fun j => hmk_norm _ (-1) (by norm_num), fun i j => ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, mkVec]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul, Finset.sum_neg_distrib]
  have h1 : ∑ k, Bp (Sum.inr j) k * Bp (Sum.inl i) k =
      fSign 1 (G (Sum.inl i) (Sum.inr j)) := by
    simpa [mul_comm] using hBp (Sum.inl i) (Sum.inr j)
  have h2 : ∑ k, Bm (Sum.inr j) k * Bm (Sum.inl i) k =
      fSign (-1) (G (Sum.inl i) (Sum.inr j)) := by
    simpa [mul_comm] using hBm (Sum.inl i) (Sum.inr j)
  rw [h1, h2]
  simp only [fSign, G, Matrix.gram_apply, w, Sum.elim_inl, Sum.elim_inr]
  ring

end KrivineLift

/-! ### Grothendieck's inequality via Sheppard Gaussian rounding -/

section Grothendieck

/-- Pointwise sign product of `⟪x, g⟫` and `⟪y, g⟫` written in terms of the threshold-crossing
indicator `0 ∈ Ι ⟪x, g⟫ ⟪y, g⟫`. -/
private theorem sign_mul_sign_eq_sub_two_indicator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y g : E) :
    (if 0 ≤ ⟪x, g⟫ then (1 : ℝ) else -1) * (if 0 ≤ ⟪y, g⟫ then (1 : ℝ) else -1) =
      1 - 2 * {g : E | (0 : ℝ) ∈ Ι ⟪x, g⟫ ⟪y, g⟫}.indicator (fun _ => (1 : ℝ)) g := by
  by_cases ha : 0 ≤ ⟪x, g⟫ <;> by_cases hb : 0 ≤ ⟪y, g⟫
  · have h : g ∉ {g : E | (0 : ℝ) ∈ Ι ⟪x, g⟫ ⟪y, g⟫} := by
      simp only [Set.mem_ofPred_eq, Set.mem_uIoc, not_or, not_and]
      exact ⟨fun h => (not_lt.mpr ha h).elim, fun h => (not_lt.mpr hb h).elim⟩
    simp [ha, hb, Set.indicator_of_notMem h]
  · have h : g ∈ {g : E | (0 : ℝ) ∈ Ι ⟪x, g⟫ ⟪y, g⟫} :=
      Set.mem_uIoc.mpr (Or.inr ⟨not_le.mp hb, ha⟩)
    simp [ha, hb, Set.indicator_of_mem h]; norm_num
  · have h : g ∈ {g : E | (0 : ℝ) ∈ Ι ⟪x, g⟫ ⟪y, g⟫} :=
      Set.mem_uIoc.mpr (Or.inl ⟨not_le.mp ha, hb⟩)
    simp [ha, hb, Set.indicator_of_mem h]; norm_num
  · have h : g ∉ {g : E | (0 : ℝ) ∈ Ι ⟪x, g⟫ ⟪y, g⟫} := by
      simp only [Set.mem_ofPred_eq, Set.mem_uIoc, not_or, not_and]
      exact ⟨fun _ => hb, fun _ => ha⟩
    simp [ha, hb, Set.indicator_of_notMem h]

/-- Integrability of the Gaussian sign product `(if 0 ≤ ⟪x, g⟫ then 1 else -1) * ...`. -/
private theorem integrable_sign_mul_sign_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (x y : E) :
    Integrable (fun g : E =>
      (if 0 ≤ ⟪x, g⟫ then (1 : ℝ) else -1) * (if 0 ≤ ⟪y, g⟫ then (1 : ℝ) else -1))
      (stdGaussian E) := by
  have hS : MeasurableSet {g : E | (0 : ℝ) ∈ Ι ⟪x, g⟫ ⟪y, g⟫} :=
    measurableSet_setOf_mem_uIoc (by fun_prop) (by fun_prop) 0
  have heq : (fun g : E =>
      (if 0 ≤ ⟪x, g⟫ then (1 : ℝ) else -1) * (if 0 ≤ ⟪y, g⟫ then (1 : ℝ) else -1)) =
      fun g => 1 - 2 * {g : E | (0 : ℝ) ∈ Ι ⟪x, g⟫ ⟪y, g⟫}.indicator (fun _ => (1 : ℝ)) g :=
    funext (sign_mul_sign_eq_sub_two_indicator x y)
  rw [heq]
  exact (integrable_const (1 : ℝ)).sub (((integrable_const (1 : ℝ)).indicator hS).const_mul 2)

/-- Expectation form of Sheppard's formula: for unit vectors `x, y` in a finite-dimensional real
inner product space `E`, the sign correlation of `⟪x, g⟫` and `⟪y, g⟫` under `stdGaussian E`
equals `(2 / π) * arcsin ⟪x, y⟫`. -/
private theorem integral_sign_mul_sign_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∫ g : E, (if 0 ≤ ⟪x, g⟫ then (1 : ℝ) else -1) * (if 0 ≤ ⟪y, g⟫ then (1 : ℝ) else -1)
      ∂stdGaussian E = (2 / Real.pi) * Real.arcsin ⟪x, y⟫ := by
  have hS : MeasurableSet {g : E | (0 : ℝ) ∈ Ι ⟪x, g⟫ ⟪y, g⟫} :=
    measurableSet_setOf_mem_uIoc (by fun_prop) (by fun_prop) 0
  simp_rw [sign_mul_sign_eq_sub_two_indicator x y]
  rw [integral_sub (integrable_const 1)
      (((integrable_const (1 : ℝ)).indicator hS).const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_indicator_const _ hS, smul_eq_mul, mul_one,
    measureReal_stdGaussian_zero_mem_uIoc_eq_arccos hx hy, Real.arccos_eq_pi_div_two_sub_arcsin]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Grothendieck's inequality for unit vectors, via Krivine's sine-lift and Sheppard's formula. -/
private theorem grothendieck_inequality_unit {m n : Type*} [Fintype m] [Fintype n]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Matrix m n ℝ) (u : m → H) (v : n → H) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    |∑ i, ∑ j, A i j * ⟪u i, v j⟫| ≤ krivineConstant * A.inftyToOneNorm := by
  classical
  obtain ⟨X, Y, hX, hY, hXY⟩ := exists_krivine_sine_lift u v hu hv
  let E := EuclideanSpace ℝ ((m ⊕ n) ⊕ (m ⊕ n))
  let μ : Measure E := stdGaussian E
  set c : ℝ := Real.log (1 + √2)
  have hc_pos : 0 < c := log_one_add_sqrt_two_pos
  have hc_lt : c < Real.pi / 2 := log_one_add_sqrt_two_lt_pi_div_two
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  let σ : E → m → Bool := fun g i => decide (0 ≤ ⟪X i, g⟫)
  let τ : E → n → Bool := fun g j => decide (0 ≤ ⟪Y j, g⟫)
  have hint_pair : ∀ i j, Integrable (fun g : E => A i j * sgn (σ g i) * sgn (τ g j)) μ :=
    fun i j => by
      simpa only [mul_assoc, sgn, σ, τ, decide_eq_true_eq, μ] using
        (integrable_sign_mul_sign_stdGaussian (X i) (Y j)).const_mul (A i j)
  have hshep : ∀ i j, ∫ g : E, sgn (σ g i) * sgn (τ g j) ∂μ = (2 * c / Real.pi) * ⟪u i, v j⟫ := by
    intro i j
    have hcorr : ∫ g : E, sgn (σ g i) * sgn (τ g j) ∂μ =
        (2 / Real.pi) * Real.arcsin ⟪X i, Y j⟫ := by
      simpa [sgn, σ, τ, μ] using integral_sign_mul_sign_stdGaussian (hX i) (hY j)
    have habs : |c * ⟪u i, v j⟫| ≤ c := by
      rw [abs_mul, abs_of_pos hc_pos]
      exact mul_le_of_le_one_right hc_pos.le
        (by simpa [hu i, hv j] using abs_real_inner_le_norm (u i) (v j))
    rw [hcorr, hXY i j, Real.arcsin_sin (by linarith [(abs_le.mp habs).1])
      (by linarith [(abs_le.mp habs).2])]
    ring
  let F : E → ℝ := fun g => ∑ i : m, ∑ j : n, A i j * sgn (σ g i) * sgn (τ g j)
  have hint_inner : ∀ i : m,
      Integrable (fun g : E => ∑ j : n, A i j * sgn (σ g i) * sgn (τ g j)) μ :=
    fun i => integrable_finsetSum Finset.univ fun j _ => hint_pair i j
  have hint_F : Integrable F μ := integrable_finsetSum Finset.univ fun i _ => hint_inner i
  have hint_F_eq : ∫ g : E, F g ∂μ = (2 * c / Real.pi) * ∑ i, ∑ j, A i j * ⟪u i, v j⟫ := by
    calc ∫ g : E, F g ∂μ
        = ∑ i : m, ∫ g : E, (∑ j : n, A i j * sgn (σ g i) * sgn (τ g j)) ∂μ :=
          integral_finsetSum Finset.univ fun i _ => hint_inner i
      _ = ∑ i : m, ∑ j : n, ∫ g : E, A i j * sgn (σ g i) * sgn (τ g j) ∂μ :=
          Finset.sum_congr rfl fun i _ =>
            integral_finsetSum Finset.univ fun j _ => hint_pair i j
      _ = ∑ i : m, ∑ j : n, A i j * ((2 * c / Real.pi) * ⟪u i, v j⟫) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp_rw [mul_assoc]
          rw [integral_const_mul, hshep i j]
      _ = (2 * c / Real.pi) * ∑ i, ∑ j, A i j * ⟪u i, v j⟫ := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hle_norm : |∫ g : E, F g ∂μ| ≤ A.inftyToOneNorm := by
    calc |∫ g : E, F g ∂μ|
        ≤ ∫ g : E, |F g| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _g : E, A.inftyToOneNorm ∂μ :=
          integral_mono hint_F.abs (integrable_const _) fun g =>
            abs_sum_sign_le_inftyToOneNorm A (σ g) (τ g)
      _ = A.inftyToOneNorm := by rw [integral_const, probReal_univ, one_smul]
  rw [hint_F_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * c / Real.pi)] at hle_norm
  rw [krivineConstant_eq, ← inv_div]
  have hmul := mul_le_mul_of_nonneg_left hle_norm
    (inv_nonneg.mpr (by positivity : 0 ≤ 2 * c / Real.pi))
  rwa [inv_mul_cancel_left₀ (by positivity : (2 * c / Real.pi) ≠ 0)] at hmul

/-- **Grothendieck's inequality with Krivine's constant** [Grothendieck1953] [Krivine1979]:
for any finite real matrix `A : Matrix m n ℝ`, any real inner product space `H`, and any vectors
`u : m → H` and `v : n → H` in the closed unit ball (`‖u i‖ ≤ 1`, `‖v j‖ ≤ 1`),
`|∑ i, ∑ j, A i j * ⟪u i, v j⟫| ≤ krivineConstant * A.inftyToOneNorm`. -/
theorem grothendieck_inequality {m n : Type*} [Fintype m] [Fintype n]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Matrix m n ℝ) (u : m → H) (v : n → H) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |∑ i, ∑ j, A i j * ⟪u i, v j⟫| ≤ krivineConstant * A.inftyToOneNorm := by
  let H' := WithLp 2 (WithLp 2 (H × ℝ) × ℝ)
  let u' : m → H' := fun i => WithLp.toLp 2 (WithLp.toLp 2 (u i, √(1 - ‖u i‖ ^ 2)), 0)
  let v' : n → H' := fun j => WithLp.toLp 2 (WithLp.toLp 2 (v j, 0), √(1 - ‖v j‖ ^ 2))
  have hpad : ∀ (x : H), ‖x‖ ≤ 1 → ‖x‖ ^ 2 + ‖√(1 - ‖x‖ ^ 2)‖ ^ 2 = 1 := fun x hx => by
    have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x, hx]
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.mpr hsq)]
    ring
  have hu' : ∀ i, ‖u' i‖ = 1 := fun i => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    dsimp only [u']
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖u i‖ ^ 2 + ‖√(1 - ‖u i‖ ^ 2)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = 1
    rw [hpad (u i) (hu i), norm_zero]; ring
  have hv' : ∀ j, ‖v' j‖ = 1 := fun j => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    dsimp only [v']
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖v j‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖√(1 - ‖v j‖ ^ 2)‖ ^ 2 = 1
    rw [norm_zero]; linarith [hpad (v j) (hv j)]
  have hinner : ∀ i j, ⟪u' i, v' j⟫ = ⟪u i, v j⟫ := fun i j => by
    dsimp only [u', v']
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp
  simpa [hinner] using grothendieck_inequality_unit A u' v' hu' hv'

end Grothendieck

/-! ### Alon–Naor cut-norm equivalence and CHSH lower bound -/

section CutNorm

/-- **Lower cut-norm comparison** [AlonNaor2006, §3, Lemma 3.1]: `A.cutNorm ≤ A.inftyToOneNorm`. -/
theorem cutNorm_le_inftyToOneNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    A.cutNorm ≤ A.inftyToOneNorm := by
  classical
  rw [cutNorm_le_iff]
  intro S T
  let σ : m → Bool := fun i => decide (i ∈ S)
  let τ : n → Bool := fun j => decide (j ∈ T)
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  have h4 : 4 * ∑ i ∈ S, ∑ j ∈ T, A i j =
      (∑ i, ∑ j, A i j * sgn true * sgn true) +
      (∑ i, ∑ j, A i j * sgn true * sgn (τ j)) +
      (∑ i, ∑ j, A i j * sgn (σ i) * sgn true) +
      (∑ i, ∑ j, A i j * sgn (σ i) * sgn (τ j)) := by
    have hsum : ∀ i : m, ∀ j : n,
        (if i ∈ S ∧ j ∈ T then (4 : ℝ) * A i j else 0) =
          A i j * sgn true * sgn true + A i j * sgn true * sgn (τ j) +
          A i j * sgn (σ i) * sgn true + A i j * sgn (σ i) * sgn (τ j) := fun i j => by
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ T <;>
        · simp only [σ, τ, sgn, hi, hj, decide_true, decide_false, and_true, and_false,
            Bool.false_eq_true, ↓reduceIte]
          ring
    have hlhs : 4 * ∑ i ∈ S, ∑ j ∈ T, A i j =
        ∑ i : m, ∑ j : n, if i ∈ S ∧ j ∈ T then (4 : ℝ) * A i j else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ T)]
        · exact Finset.sum_congr rfl fun j hj => by simp [hi, hj]
        · intro j _ hj; simp [hj]
      · intro i _ hi
        exact Finset.sum_eq_zero fun j _ => by simp [hi]
    rw [hlhs]
    simp_rw [hsum, Finset.sum_add_distrib]
  have h1 := abs_sum_sign_le_inftyToOneNorm A (fun _ => true) (fun _ => true)
  have h2 := abs_sum_sign_le_inftyToOneNorm A (fun _ => true) τ
  have h3 := abs_sum_sign_le_inftyToOneNorm A σ (fun _ => true)
  have h4' := abs_sum_sign_le_inftyToOneNorm A σ τ
  have habs : 4 * |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ 4 * A.inftyToOneNorm := by
    rw [show 4 * |∑ i ∈ S, ∑ j ∈ T, A i j| = |4 * ∑ i ∈ S, ∑ j ∈ T, A i j| by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)], h4]
    have ht1 := abs_add_le
      ((∑ i, ∑ j, A i j * sgn true * sgn true) + (∑ i, ∑ j, A i j * sgn true * sgn (τ j)) +
        (∑ i, ∑ j, A i j * sgn (σ i) * sgn true))
      (∑ i, ∑ j, A i j * sgn (σ i) * sgn (τ j))
    have ht2 := abs_add_le
      ((∑ i, ∑ j, A i j * sgn true * sgn true) + (∑ i, ∑ j, A i j * sgn true * sgn (τ j)))
      (∑ i, ∑ j, A i j * sgn (σ i) * sgn true)
    have ht3 := abs_add_le
      (∑ i, ∑ j, A i j * sgn true * sgn true) (∑ i, ∑ j, A i j * sgn true * sgn (τ j))
    linarith
  linarith

/-- **Upper cut-norm comparison** [AlonNaor2006, §3, Lemma 3.1]:
`A.inftyToOneNorm ≤ 4 * A.cutNorm`. -/
theorem inftyToOneNorm_le_four_mul_cutNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : A.inftyToOneNorm ≤ 4 * A.cutNorm := by
  rw [inftyToOneNorm_le_iff]
  intro σ τ
  let Spos : Finset m := Finset.univ.filter fun i => σ i = true
  let Sneg : Finset m := Finset.univ.filter fun i => σ i = false
  let Tpos : Finset n := Finset.univ.filter fun j => τ j = true
  let Tneg : Finset n := Finset.univ.filter fun j => τ j = false
  have hsplit_inner : ∀ i : m,
      ∑ j : n, A i j * (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) =
        (if σ i then (1 : ℝ) else -1) * ((∑ j ∈ Tpos, A i j) - ∑ j ∈ Tneg, A i j) := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => τ j = true)]
    have hTneg : Finset.univ.filter (fun j : n => ¬ τ j = true) = Tneg := by
      ext j; simp [Tneg]
    rw [hTneg]
    have hpos : ∑ j ∈ Tpos, A i j * (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) =
        (if σ i then (1 : ℝ) else -1) * ∑ j ∈ Tpos, A i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [(Finset.mem_filter.mp hj).2, mul_comm]
    have hneg : ∑ j ∈ Tneg, A i j * (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) =
        -((if σ i then (1 : ℝ) else -1) * ∑ j ∈ Tneg, A i j) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [(Finset.mem_filter.mp hj).2]
    rw [hpos, hneg]; ring
  have hsplit : ∑ i : m, ∑ j : n,
      A i j * (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) =
      (∑ i ∈ Spos, ∑ j ∈ Tpos, A i j) - (∑ i ∈ Spos, ∑ j ∈ Tneg, A i j) -
      (∑ i ∈ Sneg, ∑ j ∈ Tpos, A i j) + (∑ i ∈ Sneg, ∑ j ∈ Tneg, A i j) := by
    simp_rw [hsplit_inner]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => σ i = true)]
    have hSneg : Finset.univ.filter (fun i : m => ¬ σ i = true) = Sneg := by
      ext i; simp [Sneg]
    rw [hSneg]
    have hpos : ∑ i ∈ Spos,
        (if σ i then (1 : ℝ) else -1) * ((∑ j ∈ Tpos, A i j) - ∑ j ∈ Tneg, A i j) =
        (∑ i ∈ Spos, ∑ j ∈ Tpos, A i j) - ∑ i ∈ Spos, ∑ j ∈ Tneg, A i j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
    have hneg : ∑ i ∈ Sneg,
        (if σ i then (1 : ℝ) else -1) * ((∑ j ∈ Tpos, A i j) - ∑ j ∈ Tneg, A i j) =
        (∑ i ∈ Sneg, ∑ j ∈ Tneg, A i j) - ∑ i ∈ Sneg, ∑ j ∈ Tpos, A i j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
    rw [hpos, hneg]; ring
  rw [hsplit]
  have h1 := abs_sum_le_cutNorm A Spos Tpos
  have h2 := abs_sum_le_cutNorm A Spos Tneg
  have h3 := abs_sum_le_cutNorm A Sneg Tpos
  have h4 := abs_sum_le_cutNorm A Sneg Tneg
  have ht1 := abs_add_le
    ((∑ i ∈ Spos, ∑ j ∈ Tpos, A i j) - (∑ i ∈ Spos, ∑ j ∈ Tneg, A i j) -
      (∑ i ∈ Sneg, ∑ j ∈ Tpos, A i j))
    (∑ i ∈ Sneg, ∑ j ∈ Tneg, A i j)
  have ht2 := abs_sub
    ((∑ i ∈ Spos, ∑ j ∈ Tpos, A i j) - (∑ i ∈ Spos, ∑ j ∈ Tneg, A i j))
    (∑ i ∈ Sneg, ∑ j ∈ Tpos, A i j)
  have ht3 := abs_sub (∑ i ∈ Spos, ∑ j ∈ Tpos, A i j) (∑ i ∈ Spos, ∑ j ∈ Tneg, A i j)
  linarith

/-- **Cut-norm Grothendieck SDP bound** [AlonNaor2006, §3–§4]: for any finite real matrix `A` and
unit-ball vectors `u i, v j` in any real inner product space `H`,
`|∑ i, ∑ j, A i j * ⟪u i, v j⟫| ≤ 4 * krivineConstant * A.cutNorm`. -/
theorem abs_sum_inner_le_four_mul_krivineConstant_cutNorm {m n : Type*} [Fintype m] [Fintype n]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Matrix m n ℝ) (u : m → H) (v : n → H) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |∑ i, ∑ j, A i j * ⟪u i, v j⟫| ≤ 4 * krivineConstant * A.cutNorm := by
  calc |∑ i, ∑ j, A i j * ⟪u i, v j⟫|
      ≤ krivineConstant * A.inftyToOneNorm := grothendieck_inequality A u v hu hv
    _ ≤ krivineConstant * (4 * A.cutNorm) :=
        mul_le_mul_of_nonneg_left (inftyToOneNorm_le_four_mul_cutNorm A) krivineConstant_pos.le
    _ = 4 * krivineConstant * A.cutNorm := by ring

/-- **Universal CHSH lower bound on the real Grothendieck constant** [Cirelson1980] [Krivine1979]:
evaluating the `2 × 2` CHSH matrix `[[1, 1], [1, -1]]` with Tsirelson's optimal unit vectors shows
that any constant `K : ℝ` valid for Grothendieck's inequality on `2 × 2` real matrices in
`EuclideanSpace ℝ (Fin 2)` satisfies `√2 ≤ K`. -/
theorem sqrt_two_le_of_grothendieck {K : ℝ}
    (hK : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, ‖u i‖ ≤ 1) → (∀ j, ‖v j‖ ≤ 1) →
      |∑ i, ∑ j, A i j * ⟪u i, v j⟫| ≤ K * A.inftyToOneNorm) :
    √2 ≤ K := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 1 then (-1 : ℝ) else 1
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1] ]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![(√2)⁻¹, (√2)⁻¹], WithLp.toLp 2 ![(√2)⁻¹, -(√2)⁻¹] ]
  have hsq2 : (√2 : ℝ)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]
  have hu : ∀ i, ‖u i‖ ≤ 1 := fun i => by
    fin_cases i <;>
    · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
      simp [u, Fin.sum_univ_two]
  have hv : ∀ j, ‖v j‖ ≤ 1 := fun j => by
    fin_cases j <;>
    · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
      simp only [v, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      norm_num [hsq2]
  have hval : ∑ i, ∑ j, A i j * ⟪u i, v j⟫ = 2 * √2 := by
    simp only [Fin.sum_univ_two, A, u, v, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.isValue, zero_ne_one, false_and, ↓reduceIte, and_false, and_self]
    have h4 : 4 * (√2 : ℝ)⁻¹ = 2 * √2 := by
      have hne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hmul : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp
      linarith
    linarith
  have hnorm_le : A.inftyToOneNorm ≤ 2 := by
    rw [inftyToOneNorm_le_iff]
    intro σ τ
    simp only [Fin.sum_univ_two, A, Matrix.of_apply, Fin.isValue, zero_ne_one,
      false_and, ↓reduceIte, and_false, and_self]
    cases σ 0 <;> cases σ 1 <;> cases τ 0 <;> cases τ 1 <;> norm_num
  have hnorm_ge : 2 ≤ A.inftyToOneNorm := by
    have h := abs_sum_sign_le_inftyToOneNorm A (fun _ => true) (fun j => decide (j = 0))
    simp only [Fin.sum_univ_two, A, Matrix.of_apply, Fin.isValue, zero_ne_one, false_and,
      ↓reduceIte, and_false, and_self, decide_true, one_ne_zero, decide_false,
      Bool.false_eq_true] at h
    norm_num at h
    exact h
  have hnorm_eq : A.inftyToOneNorm = 2 := le_antisymm hnorm_le hnorm_ge
  have hG := hK A u v hu hv
  rw [hval, hnorm_eq, abs_of_pos (by positivity : 0 < 2 * √2)] at hG
  linarith

/-- **CHSH lower bound on Krivine's constant** [Cirelson1980] [Krivine1979]: specializing
`sqrt_two_le_of_grothendieck` to `grothendieck_inequality` certifies `√2 ≤ krivineConstant`. -/
theorem sqrt_two_le_krivineConstant : √2 ≤ krivineConstant :=
  sqrt_two_le_of_grothendieck fun A u v hu hv => grothendieck_inequality A u v hu hv

end CutNorm

end Matrix
