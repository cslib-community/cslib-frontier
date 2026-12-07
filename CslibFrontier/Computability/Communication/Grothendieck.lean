/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri, Sam Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Grothendieck
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticForm
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CutRank
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Computability.Communication.InnerProductRank
import CslibFrontier.Computability.Communication.QuadFormSignRank
import CslibFrontier.Probability.PMF
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factorization Norm (`γ₂`), Margin Complexity, and Grothendieck Lower Bounds

Develops the factorization norm `γ₂` (`HasFactorNorm`, `gamma2Norm`) and margin complexity
(`marginComplexity`) for real matrices and two-party Boolean functions following
[LinialShraibman2009], together with:

1. Finite-dimensional Hilbert-space projection (`HasFactorNorm.of_innerProductSpace`, valid at
   `d = 0`, `Empty`, and `B = 0`) and closure under rank-one matrices, scaling, negation,
   addition, finite sums, transposition, submatrices, and Hadamard products.
2. Deterministic and public-coin communication upper bounds:
   `Protocol.hasFactorNorm_sqrt_leafCount` (`γ₂(signMatrix ℝ p.run) ≤ √(p.leafCount)`) and
   `PublicCoin.Solves.two_mul_mul_marginComplexity_le` (`2 * γ * mc(f) ≤ √(2 ^ c)`).
3. Grothendieck–discrepancy inequality following [LinialShraibman2009] via
   `Matrix.abs_sum_inner_le_four_mul_krivineConstant_cutNorm` (combining [Krivine1979]'s
   constant with [AlonNaor2006]'s factor-4 cut-norm bound) and
   `cutNorm_weighted_signMatrix_eq_discrepancy`.
4. Division-free bilinear and `L2Operator` (`‖M‖`) spectral lower bounds for `HasFactorNorm`,
   `gamma2Norm`, `marginComplexity`, and `ε`-approximations (valid uniformly at `0`, `Empty`,
   `d = 0`, and `B = 0`).
5. Unconditional instantiations for Hadamard matrices (`Matrix.IsHadamard`), mod-2 inner product
   `IP_n` (`dotProduct`), and quadratic forms `BitString.quadForm Q` across arbitrary cuts
   `(X, Xᶜ)`.
6. Unbounded-fanin `THR_W ∘ (Rank-1)` gates (`RealThrOfRankOneGate`, `IntThrOfRankOneGate`) with
   discrepancy, `IP_n`, and quadratic-form cut-rank lower bounds on their `ℓ₁` weight.

The primary text of [LinialShraibman2009] was not consulted for theorem-level locators; the
statements below are presented as self-contained formalizations in this library's exact models.

## Main definitions

- `Cslib.Communication.HasFactorNorm`: factorization-norm certificate `γ₂(F) ≤ B`.
- `Cslib.Communication.gamma2Norm`: the `γ₂` factorization norm `sInf {B | HasFactorNorm B F}`.
- `Cslib.Communication.marginComplexity`: margin complexity `mc(f)` of a Boolean function.
- `Cslib.Communication.RealThrOfRankOneGate`: real-weight `THR_W ∘ (Rank-1)` gate with margin.
- `Cslib.Communication.IntThrOfRankOneGate`: integer-weight `THR_W ∘ (Rank-1)` gate.

## Main results

- `Cslib.Communication.HasFactorNorm.of_innerProductSpace`
- `Cslib.Communication.Protocol.hasFactorNorm_sqrt_leafCount`
- `Cslib.Communication.PublicCoin.Solves.exists_hasFactorNorm`
- `Cslib.Communication.PublicCoin.Solves.two_mul_mul_marginComplexity_le`
- `Cslib.Communication.cutNorm_weighted_signMatrix_eq_discrepancy`
- `Cslib.Communication.margin_le_four_mul_krivineConstant_mul_discrepancy`
- `Cslib.Communication.one_le_four_mul_krivineConstant_mul_marginComplexity_mul_discrepancy`
- `Cslib.Communication.HasFactorNorm.mul_sqrt_card_le_l2_opNorm`
- `Cslib.Communication.sqrt_card_le_marginComplexity_mul_l2_opNorm`
- `Cslib.Communication.sqrt_two_pow_le_marginComplexity_dotProduct`
- `Cslib.Communication.PublicCoin.Solves.two_mul_mul_sqrt_two_pow_le_of_dotProduct`
- `Cslib.Communication.sqrt_two_pow_cutRank_le_marginComplexity_quadForm`
- `Cslib.Communication.IntThrOfRankOneGate.two_pow_le_weightL1_sq_dotProduct`
- `Cslib.Communication.IntThrOfRankOneGate.two_pow_cutRank_le_weightL1_sq_quadForm`

## References

- [A. Grothendieck, *Résumé de la théorie métrique des produits tensoriels
  topologiques*][Grothendieck1953]
- [J.-L. Krivine, *Constantes de Grothendieck et fonctions de type positif sur les
  sphères*][Krivine1979]
- [N. Alon and A. Naor, *Approximating the Cut-Norm via Grothendieck's Inequality*][AlonNaor2006]
- [N. Linial and A. Shraibman, *Lower Bounds in Communication Complexity Based on Factorization
  Norms*][LinialShraibman2009]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Cslib.Communication

open scoped BigOperators RealInnerProductSpace Matrix Matrix.Norms.L2Operator Pointwise
open Cslib

public section

/-! ### Section 1: `HasFactorNorm`, Dimension Reduction, and Closure Properties -/

/-- Factorization norm certificate `γ₂(F) ≤ B`: `0 ≤ B` and `F x y = ⟪u x, v y⟫`
for vectors `u : X → EuclideanSpace ℝ (Fin d)` with `‖u x‖ ≤ 1` and
`v : Y → EuclideanSpace ℝ (Fin d)` with `‖v y‖ ≤ B`. -/
@[expose] def HasFactorNorm {X Y : Type*} (B : ℝ) (F : Matrix X Y ℝ) : Prop :=
  0 ≤ B ∧
    ∃ (d : ℕ) (u : X → EuclideanSpace ℝ (Fin d)) (v : Y → EuclideanSpace ℝ (Fin d)),
      (∀ x : X, ‖u x‖ ≤ 1) ∧
      (∀ y : Y, ‖v y‖ ≤ B) ∧
      ∀ (x : X) (y : Y), F x y = @inner ℝ _ _ (u x) (v y)

theorem HasFactorNorm.nonneg {X Y : Type*} {B : ℝ} {F : Matrix X Y ℝ}
    (h : HasFactorNorm B F) : 0 ≤ B :=
  h.1

theorem HasFactorNorm.mono {X Y : Type*} {B B' : ℝ} {F : Matrix X Y ℝ}
    (h : HasFactorNorm B F) (hBB' : B ≤ B') : HasFactorNorm B' F := by
  rcases h with ⟨hB, d, u, v, hu, hv, hF⟩
  exact ⟨hB.trans hBB', d, u, v, hu, fun y => (hv y).trans hBB', hF⟩

theorem HasFactorNorm.abs_apply_le {X Y : Type*} {B : ℝ} {F : Matrix X Y ℝ}
    (h : HasFactorNorm B F) (x : X) (y : Y) : |F x y| ≤ B := by
  rcases h with ⟨_, d, u, v, hu, hv, hF⟩
  rw [hF x y]
  calc |@inner ℝ _ _ (u x) (v y)|
      ≤ ‖u x‖ * ‖v y‖ := abs_real_inner_le_norm (u x) (v y)
    _ ≤ 1 * B := mul_le_mul (hu x) (hv y) (norm_nonneg _) zero_le_one
    _ = B := one_mul B

theorem HasFactorNorm.eq_zero_of_bound_zero {X Y : Type*} {F : Matrix X Y ℝ}
    (h : HasFactorNorm 0 F) : F = 0 := by
  ext x y
  exact abs_nonpos_iff.mp (h.abs_apply_le x y)

/-- The zero matrix has factorization norm `0` (witnessed in dimension `d = 0`). -/
theorem HasFactorNorm.zero {X Y : Type*} : HasFactorNorm 0 (0 : Matrix X Y ℝ) := by
  refine ⟨le_rfl, 0, fun _ => 0, fun _ => 0, fun _ => ?_, fun _ => ?_, fun _ _ => ?_⟩
  · simp only [norm_zero, zero_le_one]
  · simp only [norm_zero, le_rfl]
  · simp only [Matrix.zero_apply, inner_zero_left]

/-- Any factorization `F x y = ⟪u x, v y⟫` in an arbitrary real inner product space `H`
with `Finite X` projects cleanly into `EuclideanSpace ℝ (Fin d)` (including `d = 0`, `Empty`,
and `B = 0`) without increasing the factorization bound `B`. -/
theorem HasFactorNorm.of_innerProductSpace {X Y : Type*} [Finite X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : ℝ} {F : Matrix X Y ℝ} (hB : 0 ≤ B)
    (u : X → H) (v : Y → H)
    (hu : ∀ x : X, ‖u x‖ ≤ 1) (hv : ∀ y : Y, ‖v y‖ ≤ B)
    (hF : ∀ (x : X) (y : Y), F x y = inner ℝ (u x) (v y)) :
    HasFactorNorm B F := by
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range u)
  have hfin : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
  let : FiniteDimensional ℝ S := hfin
  let : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  let e : S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ S)) :=
    (stdOrthonormalBasis ℝ S).repr
  have huS : ∀ x : X, u x ∈ S := fun x => Submodule.subset_span ⟨x, rfl⟩
  let u' : X → EuclideanSpace ℝ (Fin (Module.finrank ℝ S)) := fun x => e ⟨u x, huS x⟩
  let v' : Y → EuclideanSpace ℝ (Fin (Module.finrank ℝ S)) :=
    fun y => e (S.orthogonalProjectionOnto (v y))
  refine ⟨hB, Module.finrank ℝ S, u', v', ?_, ?_, ?_⟩
  · intro x
    change ‖e ⟨u x, huS x⟩‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact hu x
  · intro y
    change ‖e (S.orthogonalProjectionOnto (v y))‖ ≤ B
    rw [LinearIsometryEquiv.norm_map]
    exact (S.norm_orthogonalProjectionOnto_apply_le (v y)).trans (hv y)
  · intro x y
    rw [hF x y]
    change inner ℝ (u x) (v y) = inner ℝ (e ⟨u x, huS x⟩) (e (S.orthogonalProjectionOnto (v y)))
    rw [LinearIsometryEquiv.inner_map_map]
    have hproj : (S.orthogonalProjectionOnto (v y) : H) = S.starProjection (v y) :=
      S.coe_orthogonalProjectionOnto_apply (v y)
    have horth : v y - (S.orthogonalProjectionOnto (v y) : H) ∈ Sᗮ := by
      rw [hproj]
      have hmem := (Sᗮ.orthogonalProjectionOnto (v y)).property
      rw [S.orthogonalProjectionOnto_orthogonal (v y)] at hmem
      exact hmem
    have hzero : inner ℝ (u x) (v y - (S.orthogonalProjectionOnto (v y) : H)) = 0 :=
      (Submodule.mem_orthogonal S _).mp horth (u x) (huS x)
    rw [inner_sub_right] at hzero
    exact sub_eq_zero.mp hzero

/-- Symmetric transposition of `HasFactorNorm`: swapping rows and columns preserves `B`. -/
theorem HasFactorNorm.transpose {X Y : Type*} {B : ℝ} {F : Matrix X Y ℝ}
    (h : HasFactorNorm B F) : HasFactorNorm B Fᵀ := by
  rcases h with ⟨hB, d, u, v, hu, hv, hF⟩
  by_cases hB0 : B = 0
  · subst hB0
    have hF0 : F = 0 := HasFactorNorm.eq_zero_of_bound_zero ⟨le_rfl, d, u, v, hu, hv, hF⟩
    rw [hF0, Matrix.transpose_zero]
    exact HasFactorNorm.zero
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    refine ⟨hB, d, fun y => B⁻¹ • v y, fun x => B • u x, ?_, ?_, ?_⟩
    · intro y
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hBpos]
      calc B⁻¹ * ‖v y‖ ≤ B⁻¹ * B := mul_le_mul_of_nonneg_left (hv y) (inv_nonneg.mpr hB)
        _ = 1 := inv_mul_cancel₀ hB0
    · intro x
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hBpos]
      calc B * ‖u x‖ ≤ B * 1 := mul_le_mul_of_nonneg_left (hu x) hB
        _ = B := mul_one B
    · intro y x
      rw [Matrix.transpose_apply, hF x y, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      rw [real_inner_comm, ← mul_assoc, inv_mul_cancel₀ hB0, one_mul]

/-- Every matrix on finite index types admits a finite factorization norm certificate. -/
theorem exists_hasFactorNorm {X Y : Type*} [Finite X] [Finite Y]
    (F : Matrix X Y ℝ) : ∃ B : ℝ, HasFactorNorm B F := by
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let u : X → EuclideanSpace ℝ (Fin (Fintype.card X)) :=
    fun x => WithLp.toLp 2 (fun i : Fin (Fintype.card X) => if i = e x then (1 : ℝ) else 0)
  let v : Y → EuclideanSpace ℝ (Fin (Fintype.card X)) :=
    fun y => WithLp.toLp 2 (fun i : Fin (Fintype.card X) => F (e.symm i) y)
  let B : ℝ := ∑ y : Y, ‖v y‖
  refine ⟨B, Finset.sum_nonneg fun y _ => norm_nonneg (v y), Fintype.card X, u, v, ?_, ?_, ?_⟩
  · intro x
    have hsq : ‖u x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ i : Fin (Fintype.card X), ‖if i = e x then (1 : ℝ) else 0‖ ^ 2 = 1
      simp only [apply_ite norm, norm_one, norm_zero, apply_ite (· ^ 2), one_pow,
        zero_pow (by norm_num : 2 ≠ 0), Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    nlinarith [norm_nonneg (u x)]
  · intro y
    exact Finset.single_le_sum (fun y' _ => norm_nonneg (v y')) (Finset.mem_univ y)
  · intro x y
    change F x y = inner ℝ (u x) (v y)
    rw [PiLp.inner_apply]
    change F x y = ∑ i : Fin (Fintype.card X),
      inner ℝ (if i = e x then (1 : ℝ) else 0) (F (e.symm i) y)
    have hterm : ∀ i : Fin (Fintype.card X),
        inner ℝ (if i = e x then (1 : ℝ) else 0) (F (e.symm i) y) =
          if i = e x then F (e.symm i) y else 0 := by
      intro i
      split_ifs
      · simp only [RCLike.inner_apply, conj_trivial, mul_one]
      · simp only [inner_zero_left]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply]

/-- Norm of a 1-dimensional Euclidean vector `WithLp.toLp 2 (fun _ : Fin 1 => c)` equals `|c|`. -/
private theorem norm_toLp_fin_one (c : ℝ) :
    ‖(WithLp.toLp 2 (fun _ : Fin 1 => c) : EuclideanSpace ℝ (Fin 1))‖ = |c| := by
  have hsq : ‖(WithLp.toLp 2 (fun _ : Fin 1 => c) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = |c| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs]
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 => c) : EuclideanSpace ℝ (Fin 1)),
    abs_nonneg c]

/-- Any rank-one matrix `(x, y) ↦ a x * b y` with `|a x| ≤ A` and `|b y| ≤ B` has
factorization norm at most `A * B`. -/
theorem HasFactorNorm.rankOne {X Y : Type*} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (a : X → ℝ) (b : Y → ℝ) (ha : ∀ x : X, |a x| ≤ A) (hb : ∀ y : Y, |b y| ≤ B) :
    HasFactorNorm (A * B) (Matrix.of fun x y => a x * b y) := by
  by_cases hA0 : A = 0
  · subst hA0
    have h0 : Matrix.of (fun x y => a x * b y) = 0 := by
      ext x y
      have hax : a x = 0 := abs_nonpos_iff.mp (ha x)
      simp only [Matrix.of_apply, hax, zero_mul, Matrix.zero_apply]
    rw [zero_mul, h0]
    exact HasFactorNorm.zero
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    refine ⟨mul_nonneg hA hB, 1,
      fun x => WithLp.toLp 2 (fun _ : Fin 1 => a x / A),
      fun y => WithLp.toLp 2 (fun _ : Fin 1 => A * b y), ?_, ?_, ?_⟩
    · intro x
      rw [norm_toLp_fin_one, abs_div, abs_of_pos hApos]
      exact (div_le_one hApos).mpr (ha x)
    · intro y
      rw [norm_toLp_fin_one, abs_mul, abs_of_pos hApos]
      exact mul_le_mul_of_nonneg_left (hb y) hA
    · intro x y
      rw [Matrix.of_apply, PiLp.inner_apply]
      simp only [Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
      field_simp [hA0]

/-- Unit-bounded rank-one matrices have factorization norm at most `1`. -/
theorem HasFactorNorm.rankOne_unit {X Y : Type*}
    (a : X → ℝ) (b : Y → ℝ) (ha : ∀ x : X, |a x| ≤ 1) (hb : ∀ y : Y, |b y| ≤ 1) :
    HasFactorNorm 1 (Matrix.of fun x y => a x * b y) := by
  simpa only [one_mul] using HasFactorNorm.rankOne zero_le_one zero_le_one a b ha hb

/-- Constant matrices have factorization norm at most `|c|`. -/
theorem HasFactorNorm.const {X Y : Type*} (c : ℝ) :
    HasFactorNorm |c| (Matrix.of fun (_ : X) (_ : Y) => c) := by
  have h := HasFactorNorm.rankOne zero_le_one (abs_nonneg c)
    (fun _ : X => (1 : ℝ)) (fun _ : Y => c)
    (fun _ => by norm_num) (fun _ => le_rfl)
  simpa only [one_mul] using h

/-- Scalar multiplication scales the factorization norm bound by `|c|`. -/
theorem HasFactorNorm.smul {X Y : Type*} {B : ℝ} {F : Matrix X Y ℝ}
    (c : ℝ) (h : HasFactorNorm B F) : HasFactorNorm (|c| * B) (c • F) := by
  rcases h with ⟨hB, d, u, v, hu, hv, hF⟩
  refine ⟨mul_nonneg (abs_nonneg c) hB, d, u, fun y => c • v y, hu, ?_, ?_⟩
  · intro y
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv y) (abs_nonneg c)
  · intro x y
    rw [Matrix.smul_apply, smul_eq_mul, hF x y, inner_smul_right]

/-- Negation preserves the factorization norm bound. -/
theorem HasFactorNorm.neg {X Y : Type*} {B : ℝ} {F : Matrix X Y ℝ}
    (h : HasFactorNorm B F) : HasFactorNorm B (-F) := by
  have h1 := h.smul (-1 : ℝ)
  simpa only [abs_neg, abs_one, one_mul, neg_one_smul] using h1

/-- Submatrix restriction preserves the factorization norm bound. -/
theorem HasFactorNorm.submatrix {X Y X' Y' : Type*} {B : ℝ} {F : Matrix X Y ℝ}
    (h : HasFactorNorm B F) (g : X' → X) (k : Y' → Y) :
    HasFactorNorm B (F.submatrix g k) := by
  rcases h with ⟨hB, d, u, v, hu, hv, hF⟩
  exact ⟨hB, d, fun x => u (g x), fun y => v (k y), fun x => hu (g x), fun y => hv (k y),
    fun x y => hF (g x) (k y)⟩

/-- Direct-sum concatenation of two Euclidean vectors in `Fin (d₁ + d₂)`. -/
private def appendVec {d₁ d₂ : ℕ}
    (a : EuclideanSpace ℝ (Fin d₁)) (b : EuclideanSpace ℝ (Fin d₂)) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  WithLp.toLp 2 (Fin.append a.ofLp b.ofLp)

private theorem norm_sq_appendVec {d₁ d₂ : ℕ}
    (a : EuclideanSpace ℝ (Fin d₁)) (b : EuclideanSpace ℝ (Fin d₂)) :
    ‖appendVec a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  change ∑ i : Fin (d₁ + d₂), ‖Fin.append a.ofLp b.ofLp i‖ ^ 2 =
    (∑ i : Fin d₁, ‖a.ofLp i‖ ^ 2) + ∑ j : Fin d₂, ‖b.ofLp j‖ ^ 2
  rw [Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by simp only [Fin.append_left]
  · exact Finset.sum_congr rfl fun j _ => by simp only [Fin.append_right]

private theorem inner_appendVec {d₁ d₂ : ℕ}
    (a₁ : EuclideanSpace ℝ (Fin d₁)) (b₁ : EuclideanSpace ℝ (Fin d₂))
    (a₂ : EuclideanSpace ℝ (Fin d₁)) (b₂ : EuclideanSpace ℝ (Fin d₂)) :
    inner ℝ (appendVec a₁ b₁) (appendVec a₂ b₂) = inner ℝ a₁ a₂ + inner ℝ b₁ b₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  change ∑ i : Fin (d₁ + d₂), inner ℝ (Fin.append a₁.ofLp b₁.ofLp i)
      (Fin.append a₂.ofLp b₂.ofLp i) =
    (∑ i : Fin d₁, inner ℝ (a₁.ofLp i) (a₂.ofLp i)) +
      ∑ j : Fin d₂, inner ℝ (b₁.ofLp j) (b₂.ofLp j)
  rw [Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by simp only [Fin.append_left]
  · exact Finset.sum_congr rfl fun j _ => by simp only [Fin.append_right]

private theorem norm_le_of_sq_le {E : Type*} [SeminormedAddCommGroup E]
    {v : E} {B : ℝ} (hB : 0 ≤ B) (hsq : ‖v‖ ^ 2 ≤ B ^ 2) : ‖v‖ ≤ B := by
  nlinarith [norm_nonneg v]

/-- Per-summand norm-square bound for the weighted direct-sum construction in
`HasFactorNorm.add`. -/
private theorem add_scale_norm_sq_le {E : Type*} [SeminormedAddCommGroup E]
    {B S : ℝ} {v : E} (hB : 0 ≤ B) (hS : 0 < S) (hv : ‖v‖ ≤ B) :
    (if B = 0 then (0 : ℝ) else Real.sqrt (S / B)) ^ 2 * ‖v‖ ^ 2 ≤ S * B := by
  by_cases hBz : B = 0
  · simp only [hBz, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, mul_zero, le_rfl]
  · simp only [hBz, ↓reduceIte, Real.sq_sqrt (div_nonneg hS.le hB)]
    have hvsq : ‖v‖ ^ 2 ≤ B ^ 2 := by nlinarith [hv, norm_nonneg v]
    calc S / B * ‖v‖ ^ 2
        ≤ S / B * B ^ 2 := mul_le_mul_of_nonneg_left hvsq (div_nonneg hS.le hB)
      _ = S * B := by field_simp [hBz]

/-- Per-summand inner-product cancellation for the weighted direct-sum construction in
`HasFactorNorm.add`. -/
private theorem add_scale_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B S : ℝ} (u v : E) (hB : 0 ≤ B) (hS : 0 < S) (hv : ‖v‖ ≤ B) :
    inner ℝ (Real.sqrt (B / S) • u)
      ((if B = 0 then (0 : ℝ) else Real.sqrt (S / B)) • v) = inner ℝ u v := by
  rw [inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  by_cases hBz : B = 0
  · have hv0 : v = 0 := norm_le_zero_iff.mp (hBz ▸ hv)
    simp only [hv0, inner_zero_right, mul_zero]
  · simp only [hBz, ↓reduceIte]
    rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg hB hS.le)]
    have hprod : B / S * (S / B) = 1 := by field_simp [hBz, hS.ne']
    rw [hprod, Real.sqrt_one, one_mul]

/-- Subadditivity of `HasFactorNorm` (via optimally weighted direct sum in `ℝ^{d₁ + d₂}`). -/
theorem HasFactorNorm.add {X Y : Type*} {B₁ B₂ : ℝ} {F₁ F₂ : Matrix X Y ℝ}
    (h₁ : HasFactorNorm B₁ F₁) (h₂ : HasFactorNorm B₂ F₂) :
    HasFactorNorm (B₁ + B₂) (F₁ + F₂) := by
  by_cases hsum0 : B₁ + B₂ = 0
  · have h1z : B₁ = 0 := by linarith [h₁.nonneg, h₂.nonneg]
    have h2z : B₂ = 0 := by linarith [h₁.nonneg, h₂.nonneg]
    have hF1z : F₁ = 0 := HasFactorNorm.eq_zero_of_bound_zero (h1z ▸ h₁)
    have hF2z : F₂ = 0 := HasFactorNorm.eq_zero_of_bound_zero (h2z ▸ h₂)
    rw [hsum0, hF1z, hF2z, add_zero]
    exact HasFactorNorm.zero
  · rcases h₁ with ⟨hB₁, d₁, u₁, v₁, hu₁, hv₁, hF₁⟩
    rcases h₂ with ⟨hB₂, d₂, u₂, v₂, hu₂, hv₂, hF₂⟩
    have hS : 0 < B₁ + B₂ := lt_of_le_of_ne (add_nonneg hB₁ hB₂) (Ne.symm hsum0)
    let t₁ : ℝ := Real.sqrt (B₁ / (B₁ + B₂))
    let t₂ : ℝ := Real.sqrt (B₂ / (B₁ + B₂))
    let s₁ : ℝ := if B₁ = 0 then 0 else Real.sqrt ((B₁ + B₂) / B₁)
    let s₂ : ℝ := if B₂ = 0 then 0 else Real.sqrt ((B₁ + B₂) / B₂)
    refine ⟨hS.le, d₁ + d₂,
      fun x => appendVec (t₁ • u₁ x) (t₂ • u₂ x),
      fun y => appendVec (s₁ • v₁ y) (s₂ • v₂ y), ?_, ?_, ?_⟩
    · intro x
      refine norm_le_of_sq_le zero_le_one ?_
      rw [norm_sq_appendVec, norm_smul, norm_smul, mul_pow, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        Real.sq_sqrt (div_nonneg hB₁ hS.le), Real.sq_sqrt (div_nonneg hB₂ hS.le)]
      have h1 : ‖u₁ x‖ ^ 2 ≤ 1 := by nlinarith [hu₁ x, norm_nonneg (u₁ x)]
      have h2 : ‖u₂ x‖ ^ 2 ≤ 1 := by nlinarith [hu₂ x, norm_nonneg (u₂ x)]
      calc B₁ / (B₁ + B₂) * ‖u₁ x‖ ^ 2 + B₂ / (B₁ + B₂) * ‖u₂ x‖ ^ 2
          ≤ B₁ / (B₁ + B₂) * 1 + B₂ / (B₁ + B₂) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (div_nonneg hB₁ hS.le))
              (mul_le_mul_of_nonneg_left h2 (div_nonneg hB₂ hS.le))
        _ = 1 ^ 2 := by field_simp [hsum0]
    · intro y
      refine norm_le_of_sq_le hS.le ?_
      rw [norm_sq_appendVec, norm_smul, norm_smul, mul_pow, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      linarith [add_scale_norm_sq_le hB₁ hS (hv₁ y), add_scale_norm_sq_le hB₂ hS (hv₂ y)]
    · intro x y
      rw [Matrix.add_apply, hF₁ x y, hF₂ x y, inner_appendVec,
        add_scale_inner_eq (u₁ x) (v₁ y) hB₁ hS (hv₁ y),
        add_scale_inner_eq (u₂ x) (v₂ y) hB₂ hS (hv₂ y)]

/-- Difference of two factorized matrices satisfies the triangle inequality. -/
theorem HasFactorNorm.sub {X Y : Type*} {B₁ B₂ : ℝ} {F₁ F₂ : Matrix X Y ℝ}
    (h₁ : HasFactorNorm B₁ F₁) (h₂ : HasFactorNorm B₂ F₂) :
    HasFactorNorm (B₁ + B₂) (F₁ - F₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Finite sums of factorized matrices satisfy the triangle inequality. -/
theorem HasFactorNorm.finset_sum {X Y ι : Type*} (s : Finset ι)
    (B : ι → ℝ) (F : ι → Matrix X Y ℝ)
    (h : ∀ i ∈ s, HasFactorNorm (B i) (F i)) :
    HasFactorNorm (∑ i ∈ s, B i) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact HasFactorNorm.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Tensor (Kronecker) product of two Euclidean vectors in `Fin (d₁ * d₂)`. -/
private def kronVec {d₁ d₂ : ℕ}
    (a : EuclideanSpace ℝ (Fin d₁)) (b : EuclideanSpace ℝ (Fin d₂)) :
    EuclideanSpace ℝ (Fin (d₁ * d₂)) :=
  WithLp.toLp 2 (fun p : Fin (d₁ * d₂) =>
    a (finProdFinEquiv.symm p).1 * b (finProdFinEquiv.symm p).2)

private theorem norm_sq_kronVec {d₁ d₂ : ℕ}
    (a : EuclideanSpace ℝ (Fin d₁)) (b : EuclideanSpace ℝ (Fin d₂)) :
    ‖kronVec a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  change ∑ p : Fin (d₁ * d₂),
      ‖a (finProdFinEquiv.symm p).1 * b (finProdFinEquiv.symm p).2‖ ^ 2 =
    (∑ i : Fin d₁, ‖a i‖ ^ 2) * ∑ j : Fin d₂, ‖b j‖ ^ 2
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Equiv.symm_apply_apply, norm_mul, mul_pow]

/-- Hadamard (entrywise) product of factorized matrices multiplies the factorization bounds. -/
theorem HasFactorNorm.hadamard {X Y : Type*} {B₁ B₂ : ℝ} {F₁ F₂ : Matrix X Y ℝ}
    (h₁ : HasFactorNorm B₁ F₁) (h₂ : HasFactorNorm B₂ F₂) :
    HasFactorNorm (B₁ * B₂) (Matrix.of fun x y => F₁ x y * F₂ x y) := by
  rcases h₁ with ⟨hB₁, d₁, u₁, v₁, hu₁, hv₁, hF₁⟩
  rcases h₂ with ⟨hB₂, d₂, u₂, v₂, hu₂, hv₂, hF₂⟩
  refine ⟨mul_nonneg hB₁ hB₂, d₁ * d₂,
    fun x => kronVec (u₁ x) (u₂ x), fun y => kronVec (v₁ y) (v₂ y), ?_, ?_, ?_⟩
  · intro x
    refine norm_le_of_sq_le zero_le_one ?_
    rw [norm_sq_kronVec]
    have h1 : ‖u₁ x‖ ^ 2 ≤ 1 := by nlinarith [hu₁ x, norm_nonneg (u₁ x)]
    have h2 : ‖u₂ x‖ ^ 2 ≤ 1 := by nlinarith [hu₂ x, norm_nonneg (u₂ x)]
    nlinarith [sq_nonneg ‖u₁ x‖, sq_nonneg ‖u₂ x‖]
  · intro y
    refine norm_le_of_sq_le (mul_nonneg hB₁ hB₂) ?_
    rw [norm_sq_kronVec, mul_pow]
    exact mul_le_mul (by nlinarith [hv₁ y, norm_nonneg (v₁ y)])
      (by nlinarith [hv₂ y, norm_nonneg (v₂ y)]) (sq_nonneg _) (sq_nonneg _)
  · intro x y
    rw [Matrix.of_apply, hF₁ x y, hF₂ x y, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
    change (∑ i : Fin d₁, inner ℝ (u₁ x i) (v₁ y i)) *
        (∑ j : Fin d₂, inner ℝ (u₂ x j) (v₂ y j)) =
      ∑ p : Fin (d₁ * d₂),
        inner ℝ (u₁ x (finProdFinEquiv.symm p).1 * u₂ x (finProdFinEquiv.symm p).2)
          (v₁ y (finProdFinEquiv.symm p).1 * v₂ y (finProdFinEquiv.symm p).2)
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.symm_apply_apply, RCLike.inner_apply, conj_trivial]
    ring

/-! ### Section 2: `gamma2Norm` and `marginComplexity` -/

/-- The `γ₂` factorization norm of a real matrix `F`: infimum of all valid `HasFactorNorm`
bounds `B`. -/
@[expose] noncomputable def gamma2Norm {X Y : Type*} (F : Matrix X Y ℝ) : ℝ :=
  sInf {B : ℝ | HasFactorNorm B F}

theorem gamma2Norm_nonneg {X Y : Type*} (F : Matrix X Y ℝ) : 0 ≤ gamma2Norm F :=
  Real.sInf_nonneg fun _ h => h.nonneg

theorem gamma2Norm_le {X Y : Type*} {B : ℝ} {F : Matrix X Y ℝ}
    (h : HasFactorNorm B F) : gamma2Norm F ≤ B :=
  csInf_le ⟨0, fun _ h' => h'.nonneg⟩ h

theorem le_gamma2Norm {X Y : Type*} {C : ℝ} {F : Matrix X Y ℝ}
    (hne : ∃ B : ℝ, HasFactorNorm B F) (hC : ∀ B : ℝ, HasFactorNorm B F → C ≤ B) :
    C ≤ gamma2Norm F :=
  le_csInf hne hC

theorem gamma2Norm_zero {X Y : Type*} : gamma2Norm (0 : Matrix X Y ℝ) = 0 :=
  le_antisymm (gamma2Norm_le HasFactorNorm.zero) (gamma2Norm_nonneg _)

theorem abs_apply_le_gamma2Norm {X Y : Type*} {F : Matrix X Y ℝ}
    (hne : ∃ B : ℝ, HasFactorNorm B F) (x : X) (y : Y) : |F x y| ≤ gamma2Norm F :=
  le_gamma2Norm hne fun _ h => h.abs_apply_le x y

theorem gamma2Norm_neg {X Y : Type*} (F : Matrix X Y ℝ) : gamma2Norm (-F) = gamma2Norm F := by
  have hset : {B : ℝ | HasFactorNorm B (-F)} = {B : ℝ | HasFactorNorm B F} := by
    ext B
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => by simpa only [neg_neg] using h.neg, HasFactorNorm.neg⟩
  simp only [gamma2Norm, hset]

theorem gamma2Norm_transpose {X Y : Type*} (F : Matrix X Y ℝ) :
    gamma2Norm Fᵀ = gamma2Norm F := by
  have hset : {B : ℝ | HasFactorNorm B Fᵀ} = {B : ℝ | HasFactorNorm B F} := by
    ext B
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => by simpa only [Matrix.transpose_transpose] using h.transpose,
      HasFactorNorm.transpose⟩
  simp only [gamma2Norm, hset]

theorem gamma2Norm_smul {X Y : Type*} (c : ℝ) (F : Matrix X Y ℝ) :
    gamma2Norm (c • F) = |c| * gamma2Norm F := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, gamma2Norm_zero, abs_zero, zero_mul]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hset : {B : ℝ | HasFactorNorm B (c • F)} =
        (|c| : ℝ) • {B : ℝ | HasFactorNorm B F} := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
      constructor
      · intro h
        refine ⟨|c|⁻¹ * B, ?_, by field_simp [hc_pos.ne']⟩
        have h' := h.smul c⁻¹
        rw [inv_smul_smul₀ hc, abs_inv] at h'
        exact h'
      · rintro ⟨B', hB', rfl⟩
        exact hB'.smul c
    rw [gamma2Norm, hset, Real.sInf_smul_of_nonneg (abs_nonneg c) {B : ℝ | HasFactorNorm B F}]
    rfl

theorem gamma2Norm_add_le {X Y : Type*} {F₁ F₂ : Matrix X Y ℝ}
    (h₁ : ∃ B : ℝ, HasFactorNorm B F₁) (h₂ : ∃ B : ℝ, HasFactorNorm B F₂) :
    gamma2Norm (F₁ + F₂) ≤ gamma2Norm F₁ + gamma2Norm F₂ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hne1 : ({B : ℝ | HasFactorNorm B F₁}).Nonempty := h₁
  have hne2 : ({B : ℝ | HasFactorNorm B F₂}).Nonempty := h₂
  rcases exists_lt_of_csInf_lt hne1 (by linarith : gamma2Norm F₁ < gamma2Norm F₁ + ε / 2) with
    ⟨B₁, hB₁, hB₁_lt⟩
  rcases exists_lt_of_csInf_lt hne2 (by linarith : gamma2Norm F₂ < gamma2Norm F₂ + ε / 2) with
    ⟨B₂, hB₂, hB₂_lt⟩
  calc gamma2Norm (F₁ + F₂)
      ≤ B₁ + B₂ := gamma2Norm_le (hB₁.add hB₂)
    _ ≤ gamma2Norm F₁ + gamma2Norm F₂ + ε := by linarith

theorem gamma2Norm_submatrix_le {X Y X' Y' : Type*} {F : Matrix X Y ℝ}
    (hne : ∃ B : ℝ, HasFactorNorm B F) (g : X' → X) (k : Y' → Y) :
    gamma2Norm (F.submatrix g k) ≤ gamma2Norm F :=
  le_gamma2Norm hne fun _ h => gamma2Norm_le (h.submatrix g k)

theorem gamma2Norm_hadamard_le {X Y : Type*} {F₁ F₂ : Matrix X Y ℝ}
    (h₁ : ∃ B : ℝ, HasFactorNorm B F₁) (h₂ : ∃ B : ℝ, HasFactorNorm B F₂) :
    gamma2Norm (Matrix.of fun x y => F₁ x y * F₂ x y) ≤ gamma2Norm F₁ * gamma2Norm F₂ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set M := gamma2Norm F₁ + gamma2Norm F₂ + 1
  have hM_pos : 0 < M := by linarith [gamma2Norm_nonneg F₁, gamma2Norm_nonneg F₂]
  set δ := min 1 (ε / M)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hM_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδM : δ * M ≤ ε := (le_div_iff₀ hM_pos).mp (min_le_right _ _)
  have hne1 : ({B : ℝ | HasFactorNorm B F₁}).Nonempty := h₁
  have hne2 : ({B : ℝ | HasFactorNorm B F₂}).Nonempty := h₂
  rcases exists_lt_of_csInf_lt hne1 (by linarith : gamma2Norm F₁ < gamma2Norm F₁ + δ) with
    ⟨B₁, hB₁, hB₁_lt⟩
  rcases exists_lt_of_csInf_lt hne2 (by linarith : gamma2Norm F₂ < gamma2Norm F₂ + δ) with
    ⟨B₂, hB₂, hB₂_lt⟩
  have hmul : B₁ * B₂ ≤ (gamma2Norm F₁ + δ) * (gamma2Norm F₂ + δ) :=
    mul_le_mul hB₁_lt.le hB₂_lt.le hB₂.nonneg (by linarith [gamma2Norm_nonneg F₁])
  calc gamma2Norm (Matrix.of fun x y => F₁ x y * F₂ x y)
      ≤ B₁ * B₂ := gamma2Norm_le (hB₁.hadamard hB₂)
    _ ≤ (gamma2Norm F₁ + δ) * (gamma2Norm F₂ + δ) := hmul
    _ = gamma2Norm F₁ * gamma2Norm F₂ + δ * (gamma2Norm F₁ + gamma2Norm F₂ + δ) := by ring
    _ ≤ gamma2Norm F₁ * gamma2Norm F₂ + δ * M := by nlinarith
    _ ≤ gamma2Norm F₁ * gamma2Norm F₂ + ε := by linarith

theorem gamma2Norm_finset_sum_le {X Y ι : Type*} (s : Finset ι) (F : ι → Matrix X Y ℝ)
    (h : ∀ i ∈ s, ∃ B : ℝ, HasFactorNorm B (F i)) :
    gamma2Norm (∑ i ∈ s, F i) ≤ ∑ i ∈ s, gamma2Norm (F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, gamma2Norm_zero, le_rfl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsum_ex : ∃ B : ℝ, HasFactorNorm B (∑ i ∈ s, F i) := by
      have hchoose : ∀ i ∈ s, ∃ B : ℝ, HasFactorNorm B (F i) :=
        fun i hi => h i (Finset.mem_insert_of_mem hi)
      choose B hB using hchoose
      exact ⟨∑ i ∈ s.attach, B i.val i.property, by
        rw [← Finset.sum_attach s F]
        exact HasFactorNorm.finset_sum s.attach (fun i => B i.val i.property) (fun i => F i.val)
          fun i _ => hB i.val i.property⟩
    exact (gamma2Norm_add_le (h a (Finset.mem_insert_self a s)) hsum_ex).trans
      (add_le_add le_rfl (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- The margin complexity `mc(f)` of a two-party Boolean function `f : X → Y → Bool`:
infimum of factorization bounds `B` over all matrices `F` achieving unit margin
`1 ≤ F x y * signMatrix ℝ f x y` on every input `(x, y)`. -/
@[expose] noncomputable def marginComplexity {X Y : Type*} (f : X → Y → Bool) : ℝ :=
  sInf {B : ℝ | ∃ F : Matrix X Y ℝ,
    HasFactorNorm B F ∧ ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y}

theorem marginComplexity_nonneg {X Y : Type*} (f : X → Y → Bool) :
    0 ≤ marginComplexity f :=
  Real.sInf_nonneg fun _ ⟨_, h, _⟩ => h.nonneg

theorem marginComplexity_le {X Y : Type*} {B : ℝ} {F : Matrix X Y ℝ} {f : X → Y → Bool}
    (hF : HasFactorNorm B F)
    (hmargin : ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y) :
    marginComplexity f ≤ B :=
  csInf_le ⟨0, fun _ ⟨_, h, _⟩ => h.nonneg⟩ ⟨F, hF, hmargin⟩

/-- Division-free margin bound: `α * marginComplexity f ≤ B` whenever `HasFactorNorm B F` and
`F` achieves margin `α` on `f` (valid uniformly for all `α : ℝ`). -/
theorem mul_marginComplexity_le_of_margin {X Y : Type*} {B α : ℝ} {F : Matrix X Y ℝ}
    {f : X → Y → Bool} (hF : HasFactorNorm B F)
    (hmargin : ∀ (x : X) (y : Y), α ≤ F x y * signMatrix ℝ f x y) :
    α * marginComplexity f ≤ B := by
  by_cases hα : 0 < α
  · have hscaled : HasFactorNorm (B / α) (α⁻¹ • F) := by
      have h := hF.smul α⁻¹
      rwa [abs_inv, abs_of_pos hα, inv_mul_eq_div] at h
    have hmc : marginComplexity f ≤ B / α := marginComplexity_le hscaled fun x y => by
      rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
      have hle := mul_le_mul_of_nonneg_left (hmargin x y) (inv_nonneg.mpr hα.le)
      rwa [inv_mul_cancel₀ hα.ne'] at hle
    exact mul_comm α _ ▸ (le_div_iff₀ hα).mp hmc
  · exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hα) (marginComplexity_nonneg f)).trans
      hF.nonneg

theorem marginComplexity_le_gamma2Norm {X Y : Type*}
    {f : X → Y → Bool} {F : Matrix X Y ℝ}
    (hne : ∃ B : ℝ, HasFactorNorm B F)
    (hmargin : ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y) :
    marginComplexity f ≤ gamma2Norm F :=
  le_gamma2Norm hne fun _ hB => marginComplexity_le hB hmargin

theorem marginComplexity_le_gamma2Norm_signMatrix {X Y : Type*} {f : X → Y → Bool}
    (hne : ∃ B : ℝ, HasFactorNorm B (signMatrix ℝ f)) :
    marginComplexity f ≤ gamma2Norm (signMatrix ℝ f) :=
  marginComplexity_le_gamma2Norm hne fun x y => by
    rw [signMatrix_apply]
    cases f x y <;> norm_num

theorem exists_unitMargin {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y → Bool) :
    ∃ (B : ℝ) (F : Matrix X Y ℝ),
      HasFactorNorm B F ∧ ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y := by
  rcases exists_hasFactorNorm (signMatrix ℝ f) with ⟨B, hB⟩
  refine ⟨B, signMatrix ℝ f, hB, fun x y => ?_⟩
  rw [signMatrix_apply]
  cases f x y <;> norm_num

theorem marginComplexity_eq_sInf_gamma2Norm {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y → Bool) :
    marginComplexity f =
      sInf {B : ℝ | ∃ F : Matrix X Y ℝ,
        B = gamma2Norm F ∧ ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y} := by
  have hne₂ : {B : ℝ | ∃ F : Matrix X Y ℝ,
      B = gamma2Norm F ∧ ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y}.Nonempty := by
    rcases exists_unitMargin f with ⟨_, F, _, hm⟩
    exact ⟨gamma2Norm F, F, rfl, hm⟩
  have hbdd₂ : BddBelow {B : ℝ | ∃ F : Matrix X Y ℝ,
      B = gamma2Norm F ∧ ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y} :=
    ⟨0, fun _ ⟨F, hF, _⟩ => hF ▸ gamma2Norm_nonneg F⟩
  apply le_antisymm
  · refine le_csInf hne₂ fun B ⟨F, hF, hm⟩ => ?_
    rw [hF]
    exact marginComplexity_le_gamma2Norm (exists_hasFactorNorm F) hm
  · rcases exists_unitMargin f with ⟨B₀, F₀, hF₀, hm₀⟩
    refine le_csInf ⟨B₀, F₀, hF₀, hm₀⟩ fun B ⟨F, hF, hm⟩ => ?_
    exact (csInf_le hbdd₂ ⟨F, rfl, hm⟩).trans (gamma2Norm_le hF)

theorem le_marginComplexity {X Y : Type*} {C : ℝ} {f : X → Y → Bool}
    (hne : ∃ (B : ℝ) (F : Matrix X Y ℝ),
      HasFactorNorm B F ∧ ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y)
    (hC : ∀ (B : ℝ) (F : Matrix X Y ℝ), HasFactorNorm B F →
      (∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y) → C ≤ B) :
    C ≤ marginComplexity f := by
  rcases hne with ⟨B₀, F₀, hF₀, hm₀⟩
  exact le_csInf ⟨B₀, F₀, hF₀, hm₀⟩ fun B ⟨F, hF, hm⟩ => hC B F hF hm

theorem one_le_marginComplexity {X Y : Type*} [Nonempty X] [Nonempty Y] {f : X → Y → Bool}
    (hne : ∃ (B : ℝ) (F : Matrix X Y ℝ),
      HasFactorNorm B F ∧ ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y) :
    1 ≤ marginComplexity f := by
  refine le_marginComplexity hne fun B F hF hm => ?_
  rcases ‹Nonempty X› with ⟨x⟩
  rcases ‹Nonempty Y› with ⟨y⟩
  have hs : |signMatrix ℝ f x y| = 1 := by
    rw [signMatrix_apply]
    cases f x y <;> norm_num
  have hle : F x y * signMatrix ℝ f x y ≤ |F x y| := by
    calc F x y * signMatrix ℝ f x y
        ≤ |F x y * signMatrix ℝ f x y| := le_abs_self _
      _ = |F x y| * |signMatrix ℝ f x y| := abs_mul _ _
      _ = |F x y| := by rw [hs, mul_one]
  exact (hm x y).trans (hle.trans (hF.abs_apply_le x y))

theorem marginComplexity_swap {X Y : Type*} (f : X → Y → Bool) :
    marginComplexity (fun y x => f x y) = marginComplexity f := by
  have hset :
      {B : ℝ | ∃ F : Matrix Y X ℝ,
        HasFactorNorm B F ∧ ∀ (y : Y) (x : X), 1 ≤ F y x * signMatrix ℝ (fun y x => f x y) y x} =
      {B : ℝ | ∃ F : Matrix X Y ℝ,
        HasFactorNorm B F ∧ ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y} := by
    ext B
    constructor
    · rintro ⟨F, hF, hm⟩
      exact ⟨Fᵀ, hF.transpose, fun x y => by
        rw [Matrix.transpose_apply]
        simpa only [signMatrix_apply] using hm y x⟩
    · rintro ⟨F, hF, hm⟩
      exact ⟨Fᵀ, hF.transpose, fun y x => by
        rw [Matrix.transpose_apply]
        simpa only [signMatrix_apply] using hm x y⟩
  simp only [marginComplexity, hset]

theorem marginComplexity_not {X Y : Type*} (f : X → Y → Bool) :
    marginComplexity (fun x y => !(f x y)) = marginComplexity f := by
  have hsign : ∀ (x : X) (y : Y),
      signMatrix ℝ (fun x y => !(f x y)) x y = -signMatrix ℝ f x y := fun x y => by
    simp only [signMatrix_apply]
    cases f x y <;> norm_num
  have hset :
      {B : ℝ | ∃ F : Matrix X Y ℝ,
        HasFactorNorm B F ∧
          ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ (fun x y => !(f x y)) x y} =
      {B : ℝ | ∃ F : Matrix X Y ℝ,
        HasFactorNorm B F ∧ ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y} := by
    ext B
    constructor
    · rintro ⟨F, hF, hm⟩
      refine ⟨-F, hF.neg, fun x y => ?_⟩
      have h := hm x y
      rw [hsign] at h
      simpa only [Matrix.neg_apply, neg_mul, mul_neg, neg_neg] using h
    · rintro ⟨F, hF, hm⟩
      refine ⟨-F, hF.neg, fun x y => ?_⟩
      rw [hsign, Matrix.neg_apply, neg_mul, mul_neg, neg_neg]
      exact hm x y
  simp only [marginComplexity, hset]

theorem marginComplexity_comp_le {X Y X' Y' : Type*} {f : X → Y → Bool}
    (hne : ∃ (B : ℝ) (F : Matrix X Y ℝ),
      HasFactorNorm B F ∧ ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y)
    (g : X' → X) (k : Y' → Y) :
    marginComplexity (fun x y => f (g x) (k y)) ≤ marginComplexity f :=
  le_marginComplexity hne fun _ _ hF hm =>
    marginComplexity_le (hF.submatrix g k) fun x y => by
      simpa only [Matrix.submatrix_apply, signMatrix_apply] using hm (g x) (k y)

/-! ### Section 3: Deterministic and Public-Coin Communication Upper Bounds -/

/-- Alice-step factorization glue: branching on `send x` sums the leaf counts inside `√·`. -/
private theorem hasFactorNorm_protocol_alice {X Y : Type*}
    (send : X → Bool) {p₀ p₁ : Protocol X Y Bool}
    (ih₀ : HasFactorNorm (Real.sqrt (p₀.leafCount : ℝ)) (signMatrix ℝ p₀.run))
    (ih₁ : HasFactorNorm (Real.sqrt (p₁.leafCount : ℝ)) (signMatrix ℝ p₁.run)) :
    HasFactorNorm (Real.sqrt ((Protocol.alice send p₀ p₁).leafCount : ℝ))
      (signMatrix ℝ (Protocol.alice send p₀ p₁).run) := by
  rcases ih₀ with ⟨_, d₀, u₀, v₀, hu₀, hv₀, hinner₀⟩
  rcases ih₁ with ⟨_, d₁, u₁, v₁, hu₁, hv₁, hinner₁⟩
  refine ⟨Real.sqrt_nonneg _, d₀ + d₁,
    fun x => if send x then appendVec 0 (u₁ x) else appendVec (u₀ x) 0,
    fun y => appendVec (v₀ y) (v₁ y), ?_, ?_, ?_⟩
  · intro x
    refine norm_le_of_sq_le zero_le_one ?_
    cases h : send x
    · simp only [h, Bool.false_eq_true, ↓reduceIte, norm_sq_appendVec, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_pow]
      nlinarith [hu₀ x, norm_nonneg (u₀ x)]
    · simp only [h, ↓reduceIte, norm_sq_appendVec, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, one_pow]
      nlinarith [hu₁ x, norm_nonneg (u₁ x)]
  · intro y
    refine norm_le_of_sq_le (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (Nat.cast_nonneg _), Protocol.leafCount_alice, Nat.cast_add,
      norm_sq_appendVec]
    have h0 : ‖v₀ y‖ ^ 2 ≤ (p₀.leafCount : ℝ) := by
      nlinarith [hv₀ y, norm_nonneg (v₀ y), Real.sq_sqrt (Nat.cast_nonneg p₀.leafCount)]
    have h1 : ‖v₁ y‖ ^ 2 ≤ (p₁.leafCount : ℝ) := by
      nlinarith [hv₁ y, norm_nonneg (v₁ y), Real.sq_sqrt (Nat.cast_nonneg p₁.leafCount)]
    linarith
  · intro x y
    cases h : send x
    · simp only [signMatrix_apply, Protocol.run_alice, h, Bool.cond_false, Bool.false_eq_true,
        ↓reduceIte, inner_appendVec, inner_zero_left, add_zero]
      simpa only [signMatrix_apply] using hinner₀ x y
    · simp only [signMatrix_apply, Protocol.run_alice, h, Bool.cond_true, ↓reduceIte,
        inner_appendVec, inner_zero_left, zero_add]
      simpa only [signMatrix_apply] using hinner₁ x y

/-- Helper for rescaled norm bound in the Bob branch of `Protocol.hasFactorNorm_sqrt_leafCount`. -/
private theorem inv_sqrt_ratio_mul_norm_sq_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {L₀ L : ℝ} {v : E} (hL₀ : 0 < L₀) (hL : 0 < L)
    (hv : ‖v‖ ≤ Real.sqrt L₀) :
    ‖(Real.sqrt (L₀ / L))⁻¹ • v‖ ^ 2 ≤ L := by
  have hc_pos : 0 < Real.sqrt (L₀ / L) := Real.sqrt_pos.mpr (div_pos hL₀ hL)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos), mul_pow, inv_pow,
    Real.sq_sqrt (div_nonneg hL₀.le hL.le), inv_div]
  have hv_sq : ‖v‖ ^ 2 ≤ L₀ := by nlinarith [hv, norm_nonneg v, Real.sq_sqrt hL₀.le]
  calc L / L₀ * ‖v‖ ^ 2
      ≤ L / L₀ * L₀ := mul_le_mul_of_nonneg_left hv_sq (div_nonneg hL.le hL₀.le)
    _ = L := div_mul_cancel₀ L hL₀.ne'

/-- Bob-step factorization glue: symmetric to `hasFactorNorm_protocol_alice` via rescaling. -/
private theorem hasFactorNorm_protocol_bob {X Y : Type*}
    (send : Y → Bool) {p₀ p₁ : Protocol X Y Bool}
    (ih₀ : HasFactorNorm (Real.sqrt (p₀.leafCount : ℝ)) (signMatrix ℝ p₀.run))
    (ih₁ : HasFactorNorm (Real.sqrt (p₁.leafCount : ℝ)) (signMatrix ℝ p₁.run)) :
    HasFactorNorm (Real.sqrt ((Protocol.bob send p₀ p₁).leafCount : ℝ))
      (signMatrix ℝ (Protocol.bob send p₀ p₁).run) := by
  rcases ih₀ with ⟨_, d₀, u₀, v₀, hu₀, hv₀, hinner₀⟩
  rcases ih₁ with ⟨_, d₁, u₁, v₁, hu₁, hv₁, hinner₁⟩
  set L₀ : ℝ := (p₀.leafCount : ℝ)
  set L₁ : ℝ := (p₁.leafCount : ℝ)
  set L : ℝ := L₀ + L₁
  have hL₀ : 0 < L₀ := Nat.cast_pos.mpr (Protocol.leafCount_pos p₀)
  have hL₁ : 0 < L₁ := Nat.cast_pos.mpr (Protocol.leafCount_pos p₁)
  have hL : 0 < L := add_pos hL₀ hL₁
  set c₀ : ℝ := Real.sqrt (L₀ / L)
  set c₁ : ℝ := Real.sqrt (L₁ / L)
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (div_pos hL₀ hL)
  have hc₁ : 0 < c₁ := Real.sqrt_pos.mpr (div_pos hL₁ hL)
  refine ⟨Real.sqrt_nonneg _, d₀ + d₁,
    fun x => appendVec (c₀ • u₀ x) (c₁ • u₁ x),
    fun y => if send y then appendVec 0 (c₁⁻¹ • v₁ y) else appendVec (c₀⁻¹ • v₀ y) 0,
    ?_, ?_, ?_⟩
  · intro x
    refine norm_le_of_sq_le zero_le_one ?_
    rw [norm_sq_appendVec, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hc₀, abs_of_pos hc₁, mul_pow, mul_pow,
      Real.sq_sqrt (div_nonneg hL₀.le hL.le), Real.sq_sqrt (div_nonneg hL₁.le hL.le)]
    have hu₀_sq : ‖u₀ x‖ ^ 2 ≤ 1 := by nlinarith [hu₀ x, norm_nonneg (u₀ x)]
    have hu₁_sq : ‖u₁ x‖ ^ 2 ≤ 1 := by nlinarith [hu₁ x, norm_nonneg (u₁ x)]
    have h0 : L₀ / L * ‖u₀ x‖ ^ 2 ≤ L₀ / L := by
      nlinarith [div_nonneg hL₀.le hL.le]
    have h1 : L₁ / L * ‖u₁ x‖ ^ 2 ≤ L₁ / L := by
      nlinarith [div_nonneg hL₁.le hL.le]
    have hsum : L₀ / L + L₁ / L = 1 := by rw [← add_div, div_self hL.ne']
    linarith
  · intro y
    refine norm_le_of_sq_le (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (Nat.cast_nonneg _), Protocol.leafCount_bob, Nat.cast_add]
    change ‖if send y then appendVec 0 (c₁⁻¹ • v₁ y) else appendVec (c₀⁻¹ • v₀ y) 0‖ ^ 2 ≤ L
    cases send y
    · simp only [Bool.false_eq_true, ↓reduceIte, norm_sq_appendVec, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact inv_sqrt_ratio_mul_norm_sq_le hL₀ hL (hv₀ y)
    · simp only [↓reduceIte, norm_sq_appendVec, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add]
      exact inv_sqrt_ratio_mul_norm_sq_le hL₁ hL (hv₁ y)
  · intro x y
    cases h : send y
    · simp only [signMatrix_apply, Protocol.run_bob, h, Bool.cond_false, Bool.false_eq_true,
        ↓reduceIte, inner_appendVec, inner_zero_right, add_zero, inner_smul_left,
        inner_smul_right, conj_trivial]
      rw [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul]
      simpa only [signMatrix_apply] using hinner₀ x y
    · simp only [signMatrix_apply, Protocol.run_bob, h, Bool.cond_true, ↓reduceIte,
        inner_appendVec, inner_zero_right, zero_add, inner_smul_left,
        inner_smul_right, conj_trivial]
      rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul]
      simpa only [signMatrix_apply] using hinner₁ x y

/-- Every deterministic Boolean communication protocol `p` has factorization norm at most
`√(p.leafCount)`. -/
theorem Protocol.hasFactorNorm_sqrt_leafCount {X Y : Type*} (p : Protocol X Y Bool) :
    HasFactorNorm (Real.sqrt (p.leafCount : ℝ)) (signMatrix ℝ p.run) := by
  induction p with
  | output b =>
    refine ⟨Real.sqrt_nonneg _, 1, fun _ => WithLp.toLp 2 (fun _ => (1 : ℝ)),
      fun _ => WithLp.toLp 2 (fun _ => if b then (-1 : ℝ) else 1), ?_, ?_, ?_⟩
    · intro _
      rw [norm_toLp_fin_one, abs_one]
    · intro _
      rw [norm_toLp_fin_one, Protocol.leafCount_output, Nat.cast_one, Real.sqrt_one]
      cases b <;> norm_num
    · intro x y
      simp only [signMatrix_apply, Protocol.run_output, PiLp.inner_apply,
        Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, mul_one]
      rfl
  | alice send p₀ p₁ ih₀ ih₁ => exact hasFactorNorm_protocol_alice send ih₀ ih₁
  | bob send p₀ p₁ ih₀ ih₁ => exact hasFactorNorm_protocol_bob send ih₀ ih₁

/-- Depth-based factorization norm upper bound for a deterministic Boolean protocol. -/
theorem Protocol.hasFactorNorm_sqrt_two_pow_depth {X Y : Type*} (p : Protocol X Y Bool) :
    HasFactorNorm (Real.sqrt ((2 : ℝ) ^ p.depth)) (signMatrix ℝ p.run) := by
  refine (Protocol.hasFactorNorm_sqrt_leafCount p).mono (Real.sqrt_le_sqrt ?_)
  have hle : (p.leafCount : ℝ) ≤ ((2 ^ p.depth : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Protocol.leafCount_le_two_pow_depth p)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hle

/-- Every deterministic Boolean protocol `p` satisfies
`γ₂(signMatrix ℝ p.run) ≤ √(p.leafCount)`. -/
theorem Protocol.gamma2Norm_signMatrix_le_sqrt_leafCount {X Y : Type*} (p : Protocol X Y Bool) :
    gamma2Norm (signMatrix ℝ p.run) ≤ Real.sqrt (p.leafCount : ℝ) :=
  gamma2Norm_le (Protocol.hasFactorNorm_sqrt_leafCount p)

/-- Norm-square formula for the weighted direct-sum vector in
`hasFactorNorm_fintype_convexCombo`. -/
private theorem norm_sq_weightedSigmaVec {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (e : ((i : ι) × Fin (d i)) ≃ Fin (Fintype.card ((i : ι) × Fin (d i))))
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (f : ∀ i : ι, EuclideanSpace ℝ (Fin (d i))) :
    ‖(WithLp.toLp 2 fun k =>
        Real.sqrt (w (e.symm k).fst) * (f (e.symm k).fst).ofLp (e.symm k).snd :
      EuclideanSpace ℝ (Fin (Fintype.card ((i : ι) × Fin (d i)))))‖ ^ 2 =
      ∑ i : ι, w i * ‖f i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hcomp := Equiv.sum_comp e.symm
    (fun p : (i : ι) × Fin (d i) => ‖Real.sqrt (w p.fst) * (f p.fst).ofLp p.snd‖ ^ 2)
  change (∑ k, ‖Real.sqrt (w (e.symm k).fst) * (f (e.symm k).fst).ofLp (e.symm k).snd‖ ^ 2) = _
  rw [hcomp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_mul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw i)]

/-- Finite convex combination closure of `HasFactorNorm` at a uniform bound `B ≥ 0`. -/
private theorem hasFactorNorm_fintype_convexCombo {ι X Y : Type*} [Fintype ι]
    {w : ι → ℝ} {F : ι → Matrix X Y ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hF : ∀ i, w i ≠ 0 → HasFactorNorm B (F i)) :
    HasFactorNorm B (fun x y => ∑ i, w i * F i x y) := by
  have hex : ∀ i : ι,
      ∃ (d : ℕ) (u : X → EuclideanSpace ℝ (Fin d)) (v : Y → EuclideanSpace ℝ (Fin d)),
        (∀ x : X, ‖u x‖ ≤ 1) ∧ (∀ y : Y, ‖v y‖ ≤ B) ∧
        (w i ≠ 0 → ∀ (x : X) (y : Y), F i x y = @inner ℝ _ _ (u x) (v y)) := by
    intro i
    by_cases hwi : w i = 0
    · exact ⟨0, fun _ => 0, fun _ => 0, fun _ => by simp only [norm_zero, zero_le_one],
        fun _ => by simp only [norm_zero, hB], fun hne => absurd hwi hne⟩
    · rcases hF i hwi with ⟨_, d, u, v, hu, hv, hinner⟩
      exact ⟨d, u, v, hu, hv, fun _ => hinner⟩
  choose d u v hu hv hinner using hex
  let e : ((i : ι) × Fin (d i)) ≃ Fin (Fintype.card ((i : ι) × Fin (d i))) :=
    Fintype.equivFin ((i : ι) × Fin (d i))
  let U : X → EuclideanSpace ℝ (Fin (Fintype.card ((i : ι) × Fin (d i)))) :=
    fun x => WithLp.toLp 2 fun k =>
      Real.sqrt (w (e.symm k).fst) * (u (e.symm k).fst x).ofLp (e.symm k).snd
  let V : Y → EuclideanSpace ℝ (Fin (Fintype.card ((i : ι) × Fin (d i)))) :=
    fun y => WithLp.toLp 2 fun k =>
      Real.sqrt (w (e.symm k).fst) * (v (e.symm k).fst y).ofLp (e.symm k).snd
  refine ⟨hB, Fintype.card ((i : ι) × Fin (d i)), U, V, ?_, ?_, ?_⟩
  · intro x
    refine norm_le_of_sq_le zero_le_one ?_
    rw [norm_sq_weightedSigmaVec e hw_nonneg (fun i => u i x), one_pow]
    calc ∑ i : ι, w i * ‖u i x‖ ^ 2
        ≤ ∑ i : ι, w i * 1 := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (by nlinarith [hu i x, norm_nonneg (u i x)]) (hw_nonneg i)
      _ = 1 := by simp only [mul_one, hw_sum]
  · intro y
    refine norm_le_of_sq_le hB ?_
    rw [norm_sq_weightedSigmaVec e hw_nonneg (fun i => v i y)]
    calc ∑ i : ι, w i * ‖v i y‖ ^ 2
        ≤ ∑ i : ι, w i * B ^ 2 := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (by nlinarith [hv i y, norm_nonneg (v i y)]) (hw_nonneg i)
      _ = B ^ 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
  · intro x y
    rw [PiLp.inner_apply]
    have hcomp := Equiv.sum_comp e.symm fun p : (i : ι) × Fin (d i) =>
      @inner ℝ _ _ (Real.sqrt (w p.fst) * (u p.fst x).ofLp p.snd)
        (Real.sqrt (w p.fst) * (v p.fst y).ofLp p.snd)
    change _ = ∑ k, @inner ℝ _ _ (Real.sqrt (w (e.symm k).fst) * (u (e.symm k).fst x).ofLp
      (e.symm k).snd) (Real.sqrt (w (e.symm k).fst) * (v (e.symm k).fst y).ofLp (e.symm k).snd)
    rw [hcomp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner_i :
        (∑ j : Fin (d i), @inner ℝ _ _ (Real.sqrt (w i) * (u i x).ofLp j)
            (Real.sqrt (w i) * (v i y).ofLp j)) = w i * @inner ℝ _ _ (u i x) (v i y) := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [RCLike.inner_apply, conj_trivial]
      have hsq := Real.mul_self_sqrt (hw_nonneg i)
      calc Real.sqrt (w i) * (v i y).ofLp j * (Real.sqrt (w i) * (u i x).ofLp j)
          = (Real.sqrt (w i) * Real.sqrt (w i)) * ((v i y).ofLp j * (u i x).ofLp j) := by ring
        _ = w i * ((v i y).ofLp j * (u i x).ofLp j) := by rw [hsq]
    rw [hinner_i]
    by_cases hwi : w i = 0
    · simp only [hwi, zero_mul]
    · rw [hinner i hwi x y]

/-- Pushing a `PublicCoin` protocol forward along `Protocol.run` preserves error mass. -/
private theorem map_run_error_sum {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (μ : PublicCoin X Y Bool) (f : X → Y → Bool) (x : X) (y : Y) :
    (∑ g ∈ Finset.univ.filter (fun g : X → Y → Bool => f x y ≠ g x y),
        (PMF.map Protocol.run μ g).toReal) =
      μ.errorProb (fun x y b => f x y = b) x y := by
  let s : Finset (X → Y → Bool) := Finset.univ.filter (fun g : X → Y → Bool => f x y ≠ g x y)
  have hne_top : ∀ g ∈ s, PMF.map Protocol.run μ g ≠ ⊤ := fun g _ => PMF.apply_ne_top _ g
  rw [← ENNReal.toReal_sum hne_top]
  congr 1
  simp only [PMF.map_apply]
  have hswap : ∀ (t : Finset (X → Y → Bool)) (F : (X → Y → Bool) → Protocol X Y Bool → ENNReal),
      (∑ g ∈ t, ∑' p : Protocol X Y Bool, F g p) =
        ∑' p : Protocol X Y Bool, ∑ g ∈ t, F g p := by
    intro t F
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, tsum_zero]
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat, ih, ← Summable.tsum_add
        CompleteLattice.summable CompleteLattice.summable]
      exact tsum_congr fun p => (Finset.sum_insert (f := fun g => F g p) hat).symm
  rw [hswap s, PMF.toOuterMeasure_apply]
  refine tsum_congr fun p => ?_
  by_cases hp : p.run ∈ s
  · have hmem : p ∈ {p : Protocol X Y Bool | ¬ f x y = p.run x y} := by
      simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] using hp
    rw [Set.indicator_of_mem hmem]
    refine (Finset.sum_eq_single p.run (fun g _ hne => by simp only [hne, ↓reduceIte])
      (fun h => absurd hp h)).trans (by simp only [↓reduceIte])
  · have hnotmem : p ∉ {p : Protocol X Y Bool | ¬ f x y = p.run x y} := by
      simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] using hp
    rw [Set.indicator_of_notMem hnotmem]
    exact Finset.sum_eq_zero fun g hg => by
      have hne : g ≠ p.run := fun heq => hp (heq ▸ hg)
      simp only [hne, ↓reduceIte]

/-- Correlation identity expressing the signed expectation of a randomized protocol's output as
`1 - 2 * errorProb`. -/
private theorem sum_map_run_signMatrix_mul_eq {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (μ : PublicCoin X Y Bool) (f : X → Y → Bool) (x : X) (y : Y) :
    (∑ g : X → Y → Bool, (PMF.map Protocol.run μ g).toReal * signMatrix ℝ g x y) *
        signMatrix ℝ f x y =
      1 - 2 * μ.errorProb (fun x y b => f x y = b) x y := by
  let w : (X → Y → Bool) → ℝ := fun g => (PMF.map Protocol.run μ g).toReal
  have hw_sum : ∑ g : X → Y → Bool, w g = 1 := Cslib.Probability.PMF.sum_toReal _
  have hsign_prod : ∀ g : X → Y → Bool,
      signMatrix ℝ g x y * signMatrix ℝ f x y = if f x y = g x y then (1 : ℝ) else -1 :=
    fun g => by simp only [signMatrix_apply]; cases f x y <;> cases g x y <;> norm_num
  rw [Finset.sum_mul]
  have hterm :
      (∑ g : X → Y → Bool, w g * signMatrix ℝ g x y * signMatrix ℝ f x y) =
        ∑ g : X → Y → Bool, (w g - if f x y ≠ g x y then 2 * w g else 0) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mul_assoc, hsign_prod g]
    by_cases hfg : f x y = g x y
    · simp only [hfg, ↓reduceIte, ne_eq, not_true_eq_false, mul_one, sub_zero]
    · simp only [hfg, ↓reduceIte, ne_eq, not_false_eq_true]
      ring
  rw [hterm, Finset.sum_sub_distrib, hw_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    ← Finset.mul_sum, map_run_error_sum]

/-- Every depth-`≤ c` public-coin protocol solving `f : X → Y → Bool` with error `≤ 1 / 2 - γ`
on finite domains `X, Y` produces a matrix `F` with factorization norm `≤ √(2 ^ c)` and
pointwise sign margin `2 * γ` on `f`. -/
theorem PublicCoin.Solves.exists_hasFactorNorm {X Y : Type*} [Finite X] [Finite Y]
    {f : X → Y → Bool} {μ : PublicCoin X Y Bool} {γ : ℝ} {c : ℕ}
    (hsolves : μ.Solves (1 / 2 - γ) (fun x y b => f x y = b) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    ∃ F : Matrix X Y ℝ,
      HasFactorNorm (Real.sqrt ((2 : ℝ) ^ c)) F ∧
      ∀ (x : X) (y : Y), 2 * γ ≤ F x y * signMatrix ℝ f x y := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  let ν : PMF (X → Y → Bool) := PMF.map Protocol.run μ
  refine ⟨fun x y => ∑ g : X → Y → Bool, (ν g).toReal * signMatrix ℝ g x y, ?_, ?_⟩
  · refine hasFactorNorm_fintype_convexCombo (Real.sqrt_nonneg _)
      (fun _ => ENNReal.toReal_nonneg) (Cslib.Probability.PMF.sum_toReal ν) ?_
    intro g hwg
    have hg_supp : g ∈ ν.support := (PMF.mem_support_iff ν g).mpr fun h0 =>
      hwg (by simp only [h0, ENNReal.toReal_zero])
    obtain ⟨p, hp_supp, hp_run⟩ := (PMF.mem_support_map_iff Protocol.run μ g).mp hg_supp
    have hp_depth : p.depth ≤ c := Nat.cast_le.mp <|
      (le_iSup₂ (f := fun (q : Protocol X Y Bool) (_ : q ∈ μ.support) => (q.depth : ℕ∞)) p
        hp_supp).trans hdepth
    rw [← hp_run]
    exact (Protocol.hasFactorNorm_sqrt_two_pow_depth p).mono
      (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp_depth))
  · intro x y
    rw [sum_map_run_signMatrix_mul_eq μ f x y]
    have herr_le : μ.errorProb (fun x y b => f x y = b) x y ≤ 1 / 2 - γ :=
      hsolves x (Set.mem_univ x) y (Set.mem_univ y)
    linarith

/-- Margin-complexity lower bound for public-coin protocols: any depth-`≤ c` public-coin protocol
solving `f : X → Y → Bool` with error `≤ 1 / 2 - γ` satisfies
`2 * γ * marginComplexity f ≤ √(2 ^ c)`. -/
theorem PublicCoin.Solves.two_mul_mul_marginComplexity_le {X Y : Type*} [Finite X] [Finite Y]
    {f : X → Y → Bool} {μ : PublicCoin X Y Bool} {γ : ℝ} {c : ℕ}
    (hsolves : μ.Solves (1 / 2 - γ) (fun x y b => f x y = b) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    2 * γ * marginComplexity f ≤ Real.sqrt ((2 : ℝ) ^ c) := by
  obtain ⟨F, hF, hmargin⟩ := PublicCoin.Solves.exists_hasFactorNorm hsolves hdepth
  exact mul_marginComplexity_le_of_margin hF hmargin

/-! ### Section 4: Grothendieck–Discrepancy Inequality ([LinialShraibman2009]) -/

/-- The matrix cut norm of the distribution-weighted sign matrix
`M x y = (ν (x, y)).toReal * signMatrix ℝ f x y` equals the canonical communication discrepancy
`Cslib.Communication.discrepancy ν f`. -/
theorem cutNorm_weighted_signMatrix_eq_discrepancy {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) :
    Matrix.cutNorm (Matrix.of fun x y => (ν (x, y)).toReal * signMatrix ℝ f x y) =
      discrepancy ν f := by
  apply le_antisymm
  · rw [Matrix.cutNorm_le_iff]
    intro S T
    simpa only [Matrix.of_apply, signMatrix_apply_eq_signVal] using abs_sum_le_discrepancy ν f S T
  · rcases exists_abs_sum_eq_discrepancy ν f with ⟨S, T, hST⟩
    rw [← hST]
    simpa only [Matrix.of_apply, signMatrix_apply_eq_signVal] using Matrix.abs_sum_le_cutNorm
      (Matrix.of fun x y => (ν (x, y)).toReal * signMatrix ℝ f x y) S T

/-- Grothendieck cut-norm inner-product bound for a factorized matrix `F`:
`|∑ x, ∑ y, A x y * F x y| ≤ 4 * Matrix.krivineConstant * B * A.cutNorm`. -/
private theorem abs_sum_mul_le_four_mul_krivineConstant_cutNorm {X Y : Type*}
    [Fintype X] [Fintype Y] {B : ℝ} {F : Matrix X Y ℝ} (A : Matrix X Y ℝ)
    (hF : HasFactorNorm B F) :
    |∑ x : X, ∑ y : Y, A x y * F x y| ≤ 4 * Matrix.krivineConstant * B * A.cutNorm := by
  rcases hF with ⟨hB0, d, u, v, hu, hv, hinner⟩
  rcases eq_or_lt_of_le hB0 with rfl | hBpos
  · have hzero : ∑ x : X, ∑ y : Y, A x y * F x y = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      have hv0 : v y = 0 := norm_le_zero_iff.mp (hv y)
      rw [hinner x y, hv0, inner_zero_right, mul_zero]
    simp only [hzero, abs_zero, mul_zero, zero_mul, le_rfl]
  · let v' : Y → EuclideanSpace ℝ (Fin d) := fun y => B⁻¹ • v y
    have hv' : ∀ y : Y, ‖v' y‖ ≤ 1 := fun y => by
      dsimp only [v']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hBpos)]
      calc B⁻¹ * ‖v y‖ ≤ B⁻¹ * B := mul_le_mul_of_nonneg_left (hv y) (inv_nonneg.mpr hB0)
        _ = 1 := inv_mul_cancel₀ hBpos.ne'
    have hscale : ∑ x : X, ∑ y : Y, A x y * F x y =
        B * ∑ x : X, ∑ y : Y, A x y * @inner ℝ _ _ (u x) (v' y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hvy : v y = B • v' y := by
        dsimp only [v']
        rw [smul_smul, mul_inv_cancel₀ hBpos.ne', one_smul]
      rw [hinner x y, hvy, inner_smul_right]
      ring
    rw [hscale, abs_mul, abs_of_pos hBpos]
    calc B * |∑ x : X, ∑ y : Y, A x y * @inner ℝ _ _ (u x) (v' y)|
        ≤ B * (4 * Matrix.krivineConstant * A.cutNorm) :=
          mul_le_mul_of_nonneg_left
            (Matrix.abs_sum_inner_le_four_mul_krivineConstant_cutNorm A u v' hu hv') hB0
      _ = 4 * Matrix.krivineConstant * B * A.cutNorm := by ring

/-- **Grothendieck–Discrepancy Inequality** (following [LinialShraibman2009]; here
`4 * Matrix.krivineConstant` combines Krivine's constant [Krivine1979] with Alon–Naor's
factor-4 cut-norm bound [AlonNaor2006] via
`Matrix.abs_sum_inner_le_four_mul_krivineConstant_cutNorm`):
if `HasFactorNorm B F` and `F` achieves margin `α` on `f`
(`∀ x y, α ≤ F x y * signMatrix ℝ f x y`), then for every distribution `ν : PMF (X × Y)`,
`α ≤ 4 * Matrix.krivineConstant * B * discrepancy ν f`. -/
theorem margin_le_four_mul_krivineConstant_mul_discrepancy
    {X Y : Type*} [Finite X] [Finite Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) (F : Matrix X Y ℝ) (B α : ℝ)
    (hF : HasFactorNorm B F)
    (hmargin : ∀ x y, α ≤ F x y * signMatrix ℝ f x y) :
    α ≤ 4 * Matrix.krivineConstant * B * discrepancy ν f := by
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  let A : Matrix X Y ℝ := Matrix.of fun x y => (ν (x, y)).toReal * signMatrix ℝ f x y
  have hsum_one : ∑ x : X, ∑ y : Y, (ν (x, y)).toReal = 1 := by
    rw [← Fintype.sum_prod_type']
    exact Cslib.Probability.PMF.sum_toReal ν
  have hsum_le : α ≤ ∑ x : X, ∑ y : Y, A x y * F x y := by
    have h1 : α = ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * α := by
      calc α = 1 * α := (one_mul α).symm
        _ = (∑ x : X, ∑ y : Y, (ν (x, y)).toReal) * α := by rw [hsum_one]
        _ = ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * α := by simp only [Finset.sum_mul]
    rw [h1]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have hmul := mul_le_mul_of_nonneg_left (hmargin x y) (ENNReal.toReal_nonneg (a := ν (x, y)))
    refine hmul.trans_eq ?_
    simp only [A, Matrix.of_apply]
    ring
  calc α ≤ ∑ x : X, ∑ y : Y, A x y * F x y := hsum_le
    _ ≤ |∑ x : X, ∑ y : Y, A x y * F x y| := le_abs_self _
    _ ≤ 4 * Matrix.krivineConstant * B * A.cutNorm :=
        abs_sum_mul_le_four_mul_krivineConstant_cutNorm A hF
    _ = 4 * Matrix.krivineConstant * B * discrepancy ν f := by
        rw [cutNorm_weighted_signMatrix_eq_discrepancy ν f]

/-- Infimum form of Linial–Shraibman in terms of `gamma2Norm F`. -/
theorem margin_le_four_mul_krivineConstant_mul_gamma2Norm_mul_discrepancy
    {X Y : Type*} [Finite X] [Finite Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) (F : Matrix X Y ℝ) (α : ℝ)
    (hmargin : ∀ x y, α ≤ F x y * signMatrix ℝ f x y) :
    α ≤ 4 * Matrix.krivineConstant * gamma2Norm F * discrepancy ν f := by
  have hne := exists_hasFactorNorm F
  have hK : 0 < Matrix.krivineConstant := Matrix.krivineConstant_pos
  rcases eq_or_lt_of_le (discrepancy_nonneg (ν := ν) (f := f)) with hdisc0 | hdisc_pos
  · rcases hne with ⟨B₀, hB₀⟩
    have h0 := margin_le_four_mul_krivineConstant_mul_discrepancy ν f F B₀ α hB₀ hmargin
    rw [← hdisc0, mul_zero] at h0 ⊢
    exact h0
  · have hc_pos : 0 < 4 * Matrix.krivineConstant * discrepancy ν f := by positivity
    have hdiv : α / (4 * Matrix.krivineConstant * discrepancy ν f) ≤ gamma2Norm F := by
      refine le_csInf hne fun B hB => (div_le_iff₀ hc_pos).mpr ?_
      linarith [margin_le_four_mul_krivineConstant_mul_discrepancy ν f F B α hB hmargin]
    linarith [(div_le_iff₀ hc_pos).mp hdiv]

/-- **Discrepancy–Margin Complexity Lower Bound** (following [LinialShraibman2009], combining
[Krivine1979] and [AlonNaor2006]): for every Boolean function `f : X → Y → Bool` on finite
`X, Y` and every distribution `ν : PMF (X × Y)`,
`1 ≤ 4 * Matrix.krivineConstant * marginComplexity f * discrepancy ν f`. -/
theorem one_le_four_mul_krivineConstant_mul_marginComplexity_mul_discrepancy
    {X Y : Type*} [Finite X] [Finite Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) :
    1 ≤ 4 * Matrix.krivineConstant * marginComplexity f * discrepancy ν f := by
  have hne : {B : ℝ | ∃ F : Matrix X Y ℝ, HasFactorNorm B F ∧
      ∀ x y, 1 ≤ F x y * signMatrix ℝ f x y}.Nonempty := by
    rcases exists_unitMargin f with ⟨B, F, hF, hm⟩
    exact ⟨B, F, hF, hm⟩
  have hK : 0 < Matrix.krivineConstant := Matrix.krivineConstant_pos
  rcases eq_or_lt_of_le (discrepancy_nonneg (ν := ν) (f := f)) with hdisc0 | hdisc_pos
  · rcases hne with ⟨B₀, F₀, hF₀, hm₀⟩
    have h0 := margin_le_four_mul_krivineConstant_mul_discrepancy ν f F₀ B₀ 1 hF₀ hm₀
    rw [← hdisc0, mul_zero] at h0
    linarith
  · have hc_pos : 0 < 4 * Matrix.krivineConstant * discrepancy ν f := by positivity
    have hdiv : 1 / (4 * Matrix.krivineConstant * discrepancy ν f) ≤ marginComplexity f := by
      refine le_csInf hne fun B ⟨F, hF, hm⟩ => (div_le_iff₀ hc_pos).mpr ?_
      linarith [margin_le_four_mul_krivineConstant_mul_discrepancy ν f F B 1 hF hm]
    linarith [(div_le_iff₀ hc_pos).mp hdiv]

/-- Inverse form of Linial–Shraibman:
`1 / (4 * Matrix.krivineConstant * discrepancy ν f) ≤ marginComplexity f`. -/
theorem inv_four_mul_krivineConstant_mul_discrepancy_le_marginComplexity
    {X Y : Type*} [Finite X] [Finite Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) :
    1 / (4 * Matrix.krivineConstant * discrepancy ν f) ≤ marginComplexity f := by
  have hK : 0 < Matrix.krivineConstant := Matrix.krivineConstant_pos
  have h1 := one_le_four_mul_krivineConstant_mul_marginComplexity_mul_discrepancy ν f
  have hdisc : 0 < discrepancy ν f := by
    rcases eq_or_lt_of_le (discrepancy_nonneg (ν := ν) (f := f)) with h0 | hpos
    · rw [← h0, mul_zero] at h1
      linarith
    · exact hpos
  have hc_pos : 0 < 4 * Matrix.krivineConstant * discrepancy ν f := by positivity
  rw [div_le_iff₀ hc_pos]
  linarith

/-! ### Section 5: Division-Free Bilinear and `L2Operator` Spectral Lower Bounds -/

/-- Sum of squared coordinate `ℓ²` norms equals the sum of squared vector norms. -/
private theorem sum_sq_sqrt_sum_ofLp_sq {X : Type*} [Fintype X] {d : ℕ}
    (u : X → EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin d, (Real.sqrt (∑ x : X, (u x).ofLp k ^ 2)) ^ 2 = ∑ x : X, ‖u x‖ ^ 2 := by
  calc ∑ k : Fin d, (Real.sqrt (∑ x : X, (u x).ofLp k ^ 2)) ^ 2
      = ∑ k : Fin d, ∑ x : X, (u x).ofLp k ^ 2 :=
        Finset.sum_congr rfl fun k _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = ∑ x : X, ∑ k : Fin d, (u x).ofLp k ^ 2 := Finset.sum_comm
    _ = ∑ x : X, ‖u x‖ ^ 2 := Finset.sum_congr rfl fun x _ => by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]

/-- **Division-free bilinear spectral factorization bound**: if `HasFactorNorm B F` and `M`
satisfies the bilinear spectral bound with constant `lam ≥ 0`, then
`|∑ x, ∑ y, F x y * M x y| ≤ B * √(|X| * |Y|) * lam`.
Valid uniformly at `0`, `Empty`, `d = 0`, and `B = 0`. -/
theorem HasFactorNorm.abs_sum_mul_le_of_bilinear
    {X Y : Type*} [Fintype X] [Fintype Y]
    {B lam : ℝ} {F M : Matrix X Y ℝ}
    (hF : HasFactorNorm B F) (hlam : 0 ≤ lam)
    (hspec : ∀ (p : X → ℝ) (q : Y → ℝ),
      |∑ x : X, ∑ y : Y, p x * M x y * q y| ≤
        lam * Real.sqrt (∑ x : X, p x ^ 2) * Real.sqrt (∑ y : Y, q y ^ 2)) :
    |∑ x : X, ∑ y : Y, F x y * M x y| ≤
      B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * lam := by
  rcases hF with ⟨hB0, d, u, v, hu, hv, hinner⟩
  have hdecomp : ∑ x : X, ∑ y : Y, F x y * M x y =
      ∑ k : Fin d, ∑ x : X, ∑ y : Y, (u x).ofLp k * M x y * (v y).ofLp k := by
    have h1 : ∑ x : X, ∑ y : Y, F x y * M x y =
        ∑ x : X, ∑ y : Y, ∑ k : Fin d, (u x).ofLp k * M x y * (v y).ofLp k := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hinner x y, PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ((v y).ofLp k * (u x).ofLp k) * M x y = (u x).ofLp k * M x y * (v y).ofLp k
      ring
    rw [h1]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  have hspec_sum :
      ∑ k : Fin d, |∑ x : X, ∑ y : Y, (u x).ofLp k * M x y * (v y).ofLp k| ≤
        lam * ∑ k : Fin d,
          Real.sqrt (∑ x : X, (u x).ofLp k ^ 2) * Real.sqrt (∑ y : Y, (v y).ofLp k ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    linarith [hspec (fun x => (u x).ofLp k) (fun y => (v y).ofLp k)]
  have hu_sum : ∑ k : Fin d, (Real.sqrt (∑ x : X, (u x).ofLp k ^ 2)) ^ 2 ≤
      (Fintype.card X : ℝ) := by
    rw [sum_sq_sqrt_sum_ofLp_sq]
    calc ∑ x : X, ‖u x‖ ^ 2 ≤ ∑ _x : X, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => by nlinarith [hu x, norm_nonneg (u x)]
      _ = (Fintype.card X : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hv_sum : ∑ k : Fin d, (Real.sqrt (∑ y : Y, (v y).ofLp k ^ 2)) ^ 2 ≤
      (Fintype.card Y : ℝ) * B ^ 2 := by
    rw [sum_sq_sqrt_sum_ofLp_sq]
    calc ∑ y : Y, ‖v y‖ ^ 2 ≤ ∑ _y : Y, B ^ 2 :=
          Finset.sum_le_sum fun y _ => by nlinarith [hv y, norm_nonneg (v y)]
      _ = (Fintype.card Y : ℝ) * B ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsqrt_prod :
      Real.sqrt (∑ k : Fin d, (Real.sqrt (∑ x : X, (u x).ofLp k ^ 2)) ^ 2) *
        Real.sqrt (∑ k : Fin d, (Real.sqrt (∑ y : Y, (v y).ofLp k ^ 2)) ^ 2) ≤
      B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    have hmul := mul_le_mul (Real.sqrt_le_sqrt hu_sum) (Real.sqrt_le_sqrt hv_sum)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hrhs : Real.sqrt (Fintype.card X : ℝ) * Real.sqrt ((Fintype.card Y : ℝ) * B ^ 2) =
        B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB0, Real.sqrt_mul (Nat.cast_nonneg _)]
      ring
    linarith
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun k : Fin d => Real.sqrt (∑ x : X, (u x).ofLp k ^ 2))
    (fun k : Fin d => Real.sqrt (∑ y : Y, (v y).ofLp k ^ 2))
  rw [hdecomp]
  calc |∑ k : Fin d, ∑ x : X, ∑ y : Y, (u x).ofLp k * M x y * (v y).ofLp k|
      ≤ ∑ k : Fin d, |∑ x : X, ∑ y : Y, (u x).ofLp k * M x y * (v y).ofLp k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ lam * (B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
        hspec_sum.trans (mul_le_mul_of_nonneg_left (hcs.trans hsqrt_prod) hlam)
    _ = B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * lam := by ring

/-- **Division-free bilinear margin spectral lower bound**:
if `HasFactorNorm B F`, `∀ x y, α ≤ F x y * M x y`, and `M` satisfies the bilinear
spectral bound with constant `lam ≥ 0`, then `α * √(|X| * |Y|) ≤ B * lam`. -/
theorem HasFactorNorm.mul_sqrt_card_le_of_bilinear
    {X Y : Type*} [Fintype X] [Fintype Y]
    {B α lam : ℝ} {F M : Matrix X Y ℝ}
    (hF : HasFactorNorm B F) (hlam : 0 ≤ lam)
    (hspec : ∀ (p : X → ℝ) (q : Y → ℝ),
      |∑ x : X, ∑ y : Y, p x * M x y * q y| ≤
        lam * Real.sqrt (∑ x : X, p x ^ 2) * Real.sqrt (∑ y : Y, q y ^ 2))
    (hmargin : ∀ (x : X) (y : Y), α ≤ F x y * M x y) :
    α * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ B * lam := by
  by_cases hα : 0 ≤ α
  · have hN_nonneg : (0 : ℝ) ≤ (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    by_cases hN0 : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) = 0
    · rw [hN0, Real.sqrt_zero, mul_zero]
      exact mul_nonneg hF.nonneg hlam
    · have hsqrt_pos : 0 < Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne hN_nonneg (Ne.symm hN0))
      have hlower :
          α * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
            |∑ x : X, ∑ y : Y, F x y * M x y| := by
        calc α * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
            = ∑ _x : X, ∑ _y : Y, α := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
          _ ≤ ∑ x : X, ∑ y : Y, F x y * M x y :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hmargin x y
          _ ≤ |∑ x : X, ∑ y : Y, F x y * M x y| := le_abs_self _
      have hupper := hF.abs_sum_mul_le_of_bilinear hlam hspec
      have hsq := Real.mul_self_sqrt hN_nonneg
      exact le_of_mul_le_mul_right (by nlinarith [hlower, hupper, hsq, hα]) hsqrt_pos
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hα) (Real.sqrt_nonneg _)).trans
      (mul_nonneg hF.nonneg hlam)

/-- Margin bilinear spectral lower bound in terms of `gamma2Norm F`. -/
private theorem mul_sqrt_card_le_gamma2Norm_mul_of_bilinear
    {X Y : Type*} [Fintype X] [Fintype Y]
    {α lam : ℝ} (F M : Matrix X Y ℝ) (hlam : 0 ≤ lam)
    (hspec : ∀ (p : X → ℝ) (q : Y → ℝ),
      |∑ x : X, ∑ y : Y, p x * M x y * q y| ≤
        lam * Real.sqrt (∑ x : X, p x ^ 2) * Real.sqrt (∑ y : Y, q y ^ 2))
    (hmargin : ∀ (x : X) (y : Y), α ≤ F x y * M x y) :
    α * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ gamma2Norm F * lam := by
  by_cases hlam0 : lam = 0
  · rcases exists_hasFactorNorm F with ⟨B, hB⟩
    have h := hB.mul_sqrt_card_le_of_bilinear hlam hspec hmargin
    rw [hlam0, mul_zero] at h ⊢
    exact h
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
    have hdiv :
        α * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / lam ≤ gamma2Norm F :=
      le_csInf (exists_hasFactorNorm F) fun _ hB =>
        (div_le_iff₀ hlam_pos).mpr (hB.mul_sqrt_card_le_of_bilinear hlam hspec hmargin)
    exact (div_le_iff₀ hlam_pos).mp hdiv

/-- Bilinear spectral lower bound for `marginComplexity f`. -/
private theorem sqrt_card_le_marginComplexity_mul_of_bilinear
    {X Y : Type*} [Fintype X] [Fintype Y]
    {lam : ℝ} (f : X → Y → Bool) (hlam : 0 ≤ lam)
    (hspec : ∀ (p : X → ℝ) (q : Y → ℝ),
      |∑ x : X, ∑ y : Y, p x * signMatrix ℝ f x y * q y| ≤
        lam * Real.sqrt (∑ x : X, p x ^ 2) * Real.sqrt (∑ y : Y, q y ^ 2)) :
    Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ marginComplexity f * lam := by
  by_cases hlam0 : lam = 0
  · rcases exists_unitMargin f with ⟨B, F, hF, hm⟩
    have h := hF.mul_sqrt_card_le_of_bilinear hlam hspec hm
    rw [one_mul, hlam0, mul_zero] at h
    rwa [hlam0, mul_zero]
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
    have hdiv :
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / lam ≤ marginComplexity f :=
      le_marginComplexity (exists_unitMargin f) fun _ _ hF hm =>
        (div_le_iff₀ hlam_pos).mpr (by simpa only [one_mul] using
          hF.mul_sqrt_card_le_of_bilinear hlam hspec hm)
    exact (div_le_iff₀ hlam_pos).mp hdiv

/-- Uniform `ε`-approximation to `signMatrix ℝ f` implies margin at least `1 - ε`. -/
theorem one_sub_le_mul_signMatrix_of_abs_sub_le
    {X Y : Type*} {ε : ℝ} {f : X → Y → Bool} {F : Matrix X Y ℝ}
    (happrox : ∀ (x : X) (y : Y), |F x y - signMatrix ℝ f x y| ≤ ε)
    (x : X) (y : Y) :
    1 - ε ≤ F x y * signMatrix ℝ f x y := by
  have h := happrox x y
  rw [signMatrix_apply] at h ⊢
  cases hf : f x y
  · rw [hf, abs_le] at h
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h ⊢
    linarith
  · rw [hf, abs_le] at h
    simp only [↓reduceIte, mul_neg, mul_one] at h ⊢
    linarith

/-- **Division-free spectral factorization bound (`L2Operator` norm)**:
`|∑ x, ∑ y, F x y * M x y| ≤ B * √(|X| * |Y|) * ‖M‖`.
Valid uniformly at `0`, `Empty`, `d = 0`, and `B = 0`. -/
theorem HasFactorNorm.abs_sum_mul_le_l2_opNorm
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {B : ℝ} {F M : Matrix X Y ℝ}
    (hF : HasFactorNorm B F) :
    |∑ x : X, ∑ y : Y, F x y * M x y| ≤
      B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * ‖M‖ :=
  hF.abs_sum_mul_le_of_bilinear (norm_nonneg M) (Matrix.abs_sum_mul_le_l2_opNorm M)

/-- **Division-free margin spectral lower bound (`L2Operator` norm)**:
`HasFactorNorm B F → (∀ x y, α ≤ F x y * M x y) → α * √(|X| * |Y|) ≤ B * ‖M‖`. -/
theorem HasFactorNorm.mul_sqrt_card_le_l2_opNorm
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {B α : ℝ} {F M : Matrix X Y ℝ}
    (hF : HasFactorNorm B F)
    (hmargin : ∀ (x : X) (y : Y), α ≤ F x y * M x y) :
    α * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ B * ‖M‖ :=
  hF.mul_sqrt_card_le_of_bilinear (norm_nonneg M) (Matrix.abs_sum_mul_le_l2_opNorm M) hmargin

/-- `gamma2Norm` margin spectral lower bound (`L2Operator` norm):
`α * √(|X| * |Y|) ≤ gamma2Norm F * ‖M‖`. -/
theorem mul_sqrt_card_le_gamma2Norm_mul_l2_opNorm
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {α : ℝ} (F M : Matrix X Y ℝ)
    (hmargin : ∀ (x : X) (y : Y), α ≤ F x y * M x y) :
    α * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ gamma2Norm F * ‖M‖ :=
  mul_sqrt_card_le_gamma2Norm_mul_of_bilinear F M (norm_nonneg M)
    (Matrix.abs_sum_mul_le_l2_opNorm M) hmargin

/-- `marginComplexity` spectral lower bound (`L2Operator` norm):
`√(|X| * |Y|) ≤ marginComplexity f * ‖signMatrix ℝ f‖`. -/
theorem sqrt_card_le_marginComplexity_mul_l2_opNorm
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y → Bool) :
    Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      marginComplexity f * ‖signMatrix ℝ f‖ :=
  sqrt_card_le_marginComplexity_mul_of_bilinear f (norm_nonneg (signMatrix ℝ f))
    (Matrix.abs_sum_mul_le_l2_opNorm (signMatrix ℝ f))

/-- `gamma2Norm` `L2Operator` spectral lower bound for `ε`-approximating matrices:
`(1 - ε) * √(|X| * |Y|) ≤ gamma2Norm F * ‖signMatrix ℝ f‖`. -/
theorem approx_mul_sqrt_card_le_gamma2Norm_mul_l2_opNorm
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {ε : ℝ} (f : X → Y → Bool) (F : Matrix X Y ℝ)
    (happrox : ∀ (x : X) (y : Y), |F x y - signMatrix ℝ f x y| ≤ ε) :
    (1 - ε) * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      gamma2Norm F * ‖signMatrix ℝ f‖ :=
  mul_sqrt_card_le_gamma2Norm_mul_l2_opNorm F (signMatrix ℝ f)
    (one_sub_le_mul_signMatrix_of_abs_sub_le happrox)

/-! ### Section 6: Hadamard, Inner Product (`IP_n`), and Quadratic-Form Cut-Rank Bounds -/

/-- Every real Hadamard matrix `H : Matrix X X ℝ` has `L2Operator` norm at most `√|X|`. -/
theorem l2_opNorm_le_sqrt_card_of_isHadamard {X : Type*} [Fintype X] [DecidableEq X]
    {H : Matrix X X ℝ} (hH : H.IsHadamard) :
    ‖H‖ ≤ Real.sqrt (Fintype.card X : ℝ) := by
  have hsq : ‖H‖ * ‖H‖ = ‖H.conjTranspose * H‖ := (Matrix.l2_opNorm_conjTranspose_mul_self H).symm
  rw [hH.conjTranspose_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)] at hsq
  have h1 : ‖(1 : Matrix X X ℝ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    have hx : (Matrix.toEuclideanLin (1 : Matrix X X ℝ)) x = x := by
      ext i
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.one_mulVec]
    rw [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', hx, one_mul]
  have hle : ‖H‖ ^ 2 ≤ (Real.sqrt (Fintype.card X : ℝ)) ^ 2 := by
    rw [sq, hsq, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc (Fintype.card X : ℝ) * ‖(1 : Matrix X X ℝ)‖
        ≤ (Fintype.card X : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = (Fintype.card X : ℝ) := mul_one _
  nlinarith [norm_nonneg H, Real.sqrt_nonneg (Fintype.card X : ℝ)]

/-- One-sided factorization-norm lower bound against any real Hadamard matrix `H`:
`α * √|X| ≤ B`. -/
theorem HasFactorNorm.mul_sqrt_card_le_of_isHadamard {X : Type*} [Fintype X] [DecidableEq X]
    {B α : ℝ} {F H : Matrix X X ℝ}
    (hH : H.IsHadamard) (hF : HasFactorNorm B F)
    (hmargin : ∀ (x y : X), α ≤ F x y * H x y) :
    α * Real.sqrt (Fintype.card X : ℝ) ≤ B := by
  by_cases hX0 : Fintype.card X = 0
  · rw [hX0, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    exact hF.nonneg
  · have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX0)
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card X : ℝ) := Real.sqrt_pos.mpr hXpos
    have hspec := hF.mul_sqrt_card_le_l2_opNorm hmargin
    rw [Real.sqrt_mul_self hXpos.le] at hspec
    have hmul : (α * Real.sqrt (Fintype.card X : ℝ)) * Real.sqrt (Fintype.card X : ℝ) ≤
        B * Real.sqrt (Fintype.card X : ℝ) := by
      calc (α * Real.sqrt (Fintype.card X : ℝ)) * Real.sqrt (Fintype.card X : ℝ)
          = α * (Real.sqrt (Fintype.card X : ℝ) * Real.sqrt (Fintype.card X : ℝ)) := by ring
        _ = α * (Fintype.card X : ℝ) := by rw [Real.mul_self_sqrt hXpos.le]
        _ ≤ B * ‖H‖ := hspec
        _ ≤ B * Real.sqrt (Fintype.card X : ℝ) :=
            mul_le_mul_of_nonneg_left (l2_opNorm_le_sqrt_card_of_isHadamard hH) hF.nonneg
    exact le_of_mul_le_mul_right hmul hsqrt_pos

/-- One-sided `gamma2Norm` lower bound against any real Hadamard matrix `H`:
`α * √|X| ≤ gamma2Norm F`. -/
theorem mul_sqrt_card_le_gamma2Norm_of_isHadamard {X : Type*} [Fintype X] [DecidableEq X]
    {α : ℝ} (F : Matrix X X ℝ) {H : Matrix X X ℝ}
    (hH : H.IsHadamard) (hmargin : ∀ (x y : X), α ≤ F x y * H x y) :
    α * Real.sqrt (Fintype.card X : ℝ) ≤ gamma2Norm F :=
  le_csInf (exists_hasFactorNorm F) fun _ hB => hB.mul_sqrt_card_le_of_isHadamard hH hmargin

/-- One-sided `marginComplexity` lower bound for any Boolean function with a Hadamard sign matrix:
`√|X| ≤ marginComplexity f`. -/
theorem sqrt_card_le_marginComplexity_of_isHadamard {X : Type*} [Fintype X] [DecidableEq X]
    {f : X → X → Bool} (hH : (signMatrix ℝ f).IsHadamard) :
    Real.sqrt (Fintype.card X : ℝ) ≤ marginComplexity f := by
  refine le_marginComplexity (exists_unitMargin f) fun _ _ hF hm => ?_
  simpa only [one_mul] using hF.mul_sqrt_card_le_of_isHadamard hH hm

/-- One-sided factorization-norm lower bound for canonical mod-2 inner product `IP_n`
(`dotProduct`): `α * √(2 ^ |ι|) ≤ B`. -/
theorem HasFactorNorm.mul_sqrt_two_pow_le_of_dotProduct {ι : Type*} [Fintype ι]
    {B α : ℝ} {F : Matrix (ι → Bool) (ι → Bool) ℝ}
    (hF : HasFactorNorm B F)
    (hmargin : ∀ (x y : ι → Bool), α ≤ F x y * signMatrix ℝ (fun a b => a ⬝ᵥ b) x y) :
    α * Real.sqrt ((2 : ℝ) ^ Fintype.card ι) ≤ B := by
  classical
  have h := hF.mul_sqrt_card_le_of_isHadamard (isHadamard_signMatrix_dotProduct (ι := ι) ℝ) hmargin
  have hcard : (Fintype.card (ι → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_bool]
    push_cast
    rfl
  rwa [hcard] at h

/-- One-sided `gamma2Norm` lower bound for canonical mod-2 inner product `IP_n`:
`α * √(2 ^ |ι|) ≤ gamma2Norm F`. -/
theorem mul_sqrt_two_pow_le_gamma2Norm_of_dotProduct {ι : Type*} [Fintype ι]
    {α : ℝ} (F : Matrix (ι → Bool) (ι → Bool) ℝ)
    (hmargin : ∀ (x y : ι → Bool), α ≤ F x y * signMatrix ℝ (fun a b => a ⬝ᵥ b) x y) :
    α * Real.sqrt ((2 : ℝ) ^ Fintype.card ι) ≤ gamma2Norm F :=
  le_csInf (exists_hasFactorNorm F) fun _ hB => hB.mul_sqrt_two_pow_le_of_dotProduct hmargin

/-- One-sided `marginComplexity` lower bound for canonical mod-2 inner product `IP_n`:
`√(2 ^ |ι|) ≤ marginComplexity (fun x y => x ⬝ᵥ y)`. -/
theorem sqrt_two_pow_le_marginComplexity_dotProduct {ι : Type*} [Fintype ι] :
    Real.sqrt ((2 : ℝ) ^ Fintype.card ι) ≤
      marginComplexity (fun x y : ι → Bool => x ⬝ᵥ y) := by
  classical
  have h := sqrt_card_le_marginComplexity_of_isHadamard
    (isHadamard_signMatrix_dotProduct (ι := ι) ℝ)
  have hcard : (Fintype.card (ι → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_bool]
    push_cast
    rfl
  rwa [hcard] at h

/-- `ε`-approximation `gamma2Norm` lower bound for canonical mod-2 inner product `IP_n`:
`(1 - ε) * √(2 ^ |ι|) ≤ gamma2Norm F`. -/
theorem approx_mul_sqrt_two_pow_le_gamma2Norm_dotProduct {ι : Type*} [Fintype ι]
    {ε : ℝ} (F : Matrix (ι → Bool) (ι → Bool) ℝ)
    (happrox : ∀ (x y : ι → Bool), |F x y - signMatrix ℝ (fun a b => a ⬝ᵥ b) x y| ≤ ε) :
    (1 - ε) * Real.sqrt ((2 : ℝ) ^ Fintype.card ι) ≤ gamma2Norm F :=
  mul_sqrt_two_pow_le_gamma2Norm_of_dotProduct F
    (one_sub_le_mul_signMatrix_of_abs_sub_le happrox)

/-- Public-coin randomized communication lower bound for `IP_n` (`dotProduct`):
any depth-`≤ c` public-coin protocol solving `x ⬝ᵥ y` with error `≤ 1 / 2 - γ` satisfies
`2 * γ * √(2 ^ |ι|) ≤ √(2 ^ c)`. -/
theorem PublicCoin.Solves.two_mul_mul_sqrt_two_pow_le_of_dotProduct {ι : Type*} [Fintype ι]
    {μ : PublicCoin (ι → Bool) (ι → Bool) Bool} {γ : ℝ} {c : ℕ}
    (hsolves : μ.Solves (1 / 2 - γ) (fun x y b => (x ⬝ᵥ y) = b) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    2 * γ * Real.sqrt ((2 : ℝ) ^ Fintype.card ι) ≤ Real.sqrt ((2 : ℝ) ^ c) := by
  obtain ⟨F, hF, hmargin⟩ := PublicCoin.Solves.exists_hasFactorNorm hsolves hdepth
  exact hF.mul_sqrt_two_pow_le_of_dotProduct hmargin

open scoped Classical in
/-- One-sided factorization-norm lower bound for a `GF(2)` quadratic form `BitString.quadForm Q`
across an arbitrary cut `(X, Xᶜ)`: `α * √(2 ^ (Q + Qᵀ).cutRank X) ≤ B`. -/
theorem HasFactorNorm.mul_sqrt_two_pow_cutRank_le_of_quadForm {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    {B α : ℝ} {F : Matrix (↥X → Bool) (↥Xᶜ → Bool) ℝ}
    (hF : HasFactorNorm B F)
    (hmargin : ∀ (a : ↥X → Bool) (b : ↥Xᶜ → Bool),
      α ≤ F a b * signMatrix ℝ (fun a' b' =>
        BitString.quadForm Q
          ((Equiv.piEquivPiSubtypeProd (fun x => x ∈ X) fun _ => Bool).symm (a', b'))) a b) :
    α * Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X) ≤ B := by
  have hspec := hF.mul_sqrt_card_le_of_bilinear
    (Real.sqrt_nonneg _) (abs_sum_mul_signMatrix_quadForm_le Q X) hmargin
  have hcard_prod :
      (Fintype.card (↥X → Bool) : ℝ) * (Fintype.card (↥Xᶜ → Bool) : ℝ) =
        (2 : ℝ) ^ Fintype.card ι := by
    have hcongr :
        Fintype.card ((↥X → Bool) × (↥Xᶜ → Bool)) = Fintype.card (ι → Bool) :=
      Fintype.card_congr (Equiv.piEquivPiSubtypeProd (fun x => x ∈ X) fun _ => Bool).symm
    have heq : Fintype.card (↥X → Bool) * Fintype.card (↥Xᶜ → Bool) = 2 ^ Fintype.card ι := by
      rw [← Fintype.card_prod, hcongr, Fintype.card_fun, Fintype.card_bool]
    exact_mod_cast heq
  rw [hcard_prod, Real.sqrt_div (by positivity)] at hspec
  have hsqrt_n_pos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ Fintype.card ι) := by positivity
  have hsqrt_r_pos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X) := by positivity
  have hmul :
      (α * Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X)) * Real.sqrt ((2 : ℝ) ^ Fintype.card ι) ≤
        B * Real.sqrt ((2 : ℝ) ^ Fintype.card ι) := by
    have h1 := mul_le_mul_of_nonneg_right hspec hsqrt_r_pos.le
    have hcancel :
        B * (Real.sqrt ((2 : ℝ) ^ Fintype.card ι) /
            Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X)) *
          Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X) =
        B * Real.sqrt ((2 : ℝ) ^ Fintype.card ι) := by
      rw [mul_assoc, div_mul_cancel₀ _ hsqrt_r_pos.ne']
    linarith
  exact le_of_mul_le_mul_right hmul hsqrt_n_pos

open scoped Classical in
/-- One-sided `marginComplexity` lower bound for `BitString.quadForm Q` across cut `(X, Xᶜ)`:
`√(2 ^ (Q + Qᵀ).cutRank X) ≤ marginComplexity fQ`. -/
theorem sqrt_two_pow_cutRank_le_marginComplexity_quadForm {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι) :
    Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X) ≤
      marginComplexity (fun (a : ↥X → Bool) (b : ↥Xᶜ → Bool) =>
        BitString.quadForm Q
          ((Equiv.piEquivPiSubtypeProd (fun x => x ∈ X) fun _ => Bool).symm (a, b))) := by
  refine le_marginComplexity (exists_unitMargin _) fun _ _ hF hm => ?_
  simpa only [one_mul] using hF.mul_sqrt_two_pow_cutRank_le_of_quadForm Q X hm

open scoped Classical in
/-- Public-coin randomized communication lower bound for `BitString.quadForm Q` across cut
`(X, Xᶜ)`: `2 * γ * √(2 ^ (Q + Qᵀ).cutRank X) ≤ √(2 ^ c)`. -/
theorem PublicCoin.Solves.two_mul_mul_sqrt_two_pow_cutRank_le_of_quadForm {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    {μ : PublicCoin (↥X → Bool) (↥Xᶜ → Bool) Bool} {γ : ℝ} {c : ℕ}
    (hsolves : μ.Solves (1 / 2 - γ) (fun a b out =>
      BitString.quadForm Q
        ((Equiv.piEquivPiSubtypeProd (fun x => x ∈ X) fun _ => Bool).symm (a, b)) = out)
      Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    2 * γ * Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X) ≤ Real.sqrt ((2 : ℝ) ^ c) := by
  obtain ⟨F, hF, hmargin⟩ := PublicCoin.Solves.exists_hasFactorNorm hsolves hdepth
  exact hF.mul_sqrt_two_pow_cutRank_le_of_quadForm Q X hmargin

/-! ### Section 7: Unbounded-Fanin `THR_W ∘ (Rank-1)` Gates and Lower Bounds -/

/-- Any weighted sum of rank-1 Boolean indicator matrices
`(x, y) ↦ ∑ k, if a k x && b k y then c k else 0`
admits a factorization with norm at most `∑ k, |c k|`. -/
theorem hasFactorNorm_sum_rankOne {X Y : Type*} {m : ℕ}
    (c : Fin m → ℝ) (a : Fin m → X → Bool) (b : Fin m → Y → Bool) :
    HasFactorNorm (∑ k : Fin m, |c k|)
      (Matrix.of fun x y => ∑ k : Fin m, if a k x && b k y then c k else 0) := by
  have hterm : ∀ k : Fin m,
      HasFactorNorm |c k| (Matrix.of fun x y => if a k x && b k y then c k else 0) := by
    intro k
    have h := HasFactorNorm.rankOne zero_le_one (abs_nonneg (c k))
      (fun x : X => if a k x then (1 : ℝ) else 0)
      (fun y : Y => if b k y then c k else 0)
      (fun x => by cases a k x <;> norm_num)
      (fun y => by cases b k y <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_zero,
        abs_nonneg, le_rfl])
    have heq : Matrix.of (fun x y => (if a k x then (1 : ℝ) else 0) * (if b k y then c k else 0)) =
        Matrix.of (fun x y => if a k x && b k y then c k else 0) := by
      ext x y
      simp only [Matrix.of_apply]
      cases a k x <;> cases b k y <;> simp
    simpa only [one_mul, heq] using h
  have hsum := HasFactorNorm.finset_sum Finset.univ (fun k => |c k|)
    (fun k => Matrix.of fun x y => if a k x && b k y then c k else 0) (fun k _ => hterm k)
  have hM : (∑ k : Fin m, Matrix.of fun x y => if a k x && b k y then c k else 0) =
      Matrix.of fun x y => ∑ k : Fin m, if a k x && b k y then c k else 0 := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.of_apply]
  rwa [hM] at hsum

/-- Any affine combination of rank-1 Boolean indicator matrices
`(x, y) ↦ c₀ + ∑ k, if a k x && b k y then c k else 0`
admits a factorization with norm at most `|c₀| + ∑ k, |c k|`. -/
theorem hasFactorNorm_rankOneLinearComb {X Y : Type*} {m : ℕ}
    (c₀ : ℝ) (c : Fin m → ℝ) (a : Fin m → X → Bool) (b : Fin m → Y → Bool) :
    HasFactorNorm (|c₀| + ∑ k : Fin m, |c k|)
      (Matrix.of fun x y =>
        c₀ + ∑ k : Fin m, if a k x && b k y then c k else 0) := by
  have h := (HasFactorNorm.const (X := X) (Y := Y) c₀).add (hasFactorNorm_sum_rankOne c a b)
  have hM : (Matrix.of fun (_ : X) (_ : Y) => c₀) +
      (Matrix.of fun x y => ∑ k : Fin m, if a k x && b k y then c k else 0) =
      Matrix.of fun x y => c₀ + ∑ k : Fin m, if a k x && b k y then c k else 0 := by
    ext x y
    rfl
  rwa [hM] at h

/-- An unbounded-fanin real-weight threshold gate over rank-1 Boolean functions
`(x, y) ↦ a k x && b k y`. -/
structure RealThrOfRankOneGate (X Y : Type*) where
  /-- Number of rank-1 terms feeding into the threshold gate. -/
  fanin : ℕ
  /-- Real weights on the rank-1 terms. -/
  w : Fin fanin → ℝ
  /-- Real threshold. -/
  θ : ℝ
  /-- Alice-side Boolean indicators of the rank-1 terms. -/
  a : Fin fanin → X → Bool
  /-- Bob-side Boolean indicators of the rank-1 terms. -/
  b : Fin fanin → Y → Bool

namespace RealThrOfRankOneGate

/-- Raw real weighted sum evaluated by `g` on `(x, y)`. -/
@[expose] def weightedSum {X Y : Type*} (g : RealThrOfRankOneGate X Y) (x : X) (y : Y) : ℝ :=
  ∑ k : Fin g.fanin, if g.a k x && g.b k y then g.w k else 0

open scoped Classical in
/-- Boolean function computed by `g`: `true` iff `θ ≤ weightedSum x y`. -/
@[expose] noncomputable def eval {X Y : Type*} (g : RealThrOfRankOneGate X Y)
    (x : X) (y : Y) : Bool :=
  decide (g.θ ≤ g.weightedSum x y)

/-- Total `ℓ₁` weight `|θ| + ∑_k |w_k|` governing the factorization norm of `g`. -/
@[expose] def weightL1 {X Y : Type*} (g : RealThrOfRankOneGate X Y) : ℝ :=
  |g.θ| + ∑ k : Fin g.fanin, |g.w k|

/-- Explicit margin matrix `(x, y) ↦ θ - weightedSum x y`. -/
@[expose] def marginMatrix {X Y : Type*} (g : RealThrOfRankOneGate X Y) : Matrix X Y ℝ :=
  Matrix.of fun x y => g.θ - g.weightedSum x y

/-- `g` has margin `α` if `α ≤ (θ - weightedSum x y) * signMatrix ℝ g.eval x y` everywhere. -/
@[expose] def HasMargin {X Y : Type*} (g : RealThrOfRankOneGate X Y) (α : ℝ) : Prop :=
  ∀ (x : X) (y : Y), α ≤ g.marginMatrix x y * signMatrix ℝ g.eval x y

/-- Margin `α` is equivalent to `weightedSum x y - θ ≥ α` on `true` inputs and
`θ - weightedSum x y ≥ α` on `false` inputs. -/
theorem hasMargin_iff {X Y : Type*} (g : RealThrOfRankOneGate X Y) (α : ℝ) :
    g.HasMargin α ↔
      ∀ (x : X) (y : Y),
        (g.θ ≤ g.weightedSum x y → α ≤ g.weightedSum x y - g.θ) ∧
        (g.weightedSum x y < g.θ → α ≤ g.θ - g.weightedSum x y) := by
  classical
  have hprod : ∀ x y, g.marginMatrix x y * signMatrix ℝ g.eval x y =
      if g.θ ≤ g.weightedSum x y then g.weightedSum x y - g.θ else g.θ - g.weightedSum x y := by
    intro x y
    rw [marginMatrix, Matrix.of_apply, signMatrix_apply]
    dsimp only [eval]
    by_cases h : g.θ ≤ g.weightedSum x y
    · simp only [h, decide_true, ↓reduceIte]
      ring
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, mul_one]
  constructor
  · intro h x y
    have hxy := h x y
    rw [hprod] at hxy
    exact ⟨fun hge => by simpa only [hge, ↓reduceIte] using hxy,
      fun hlt => by simpa only [not_le.mpr hlt, ↓reduceIte] using hxy⟩
  · intro h x y
    rw [hprod]
    split_ifs with hge
    · exact (h x y).1 hge
    · exact (h x y).2 (lt_of_not_ge hge)

/-- Explicit factorization norm bound `γ₂(g.marginMatrix) ≤ g.weightL1`. -/
theorem hasFactorNorm_marginMatrix {X Y : Type*} (g : RealThrOfRankOneGate X Y) :
    HasFactorNorm g.weightL1 g.marginMatrix := by
  have hbase := hasFactorNorm_rankOneLinearComb g.θ (fun k => -g.w k) g.a g.b
  have hB : |g.θ| + ∑ k : Fin g.fanin, |-g.w k| = g.weightL1 := by
    dsimp only [weightL1]
    congr 1
    exact Finset.sum_congr rfl fun k _ => abs_neg (g.w k)
  have hM :
      Matrix.of (fun x y => g.θ + ∑ k : Fin g.fanin, if g.a k x && g.b k y then -g.w k else 0) =
        g.marginMatrix := by
    ext x y
    simp only [Matrix.of_apply, marginMatrix, weightedSum]
    have hsum :
        (∑ k : Fin g.fanin, if g.a k x && g.b k y then -g.w k else 0) =
          -(∑ k : Fin g.fanin, if g.a k x && g.b k y then g.w k else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      cases g.a k x && g.b k y <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_zero]
    rw [hsum]
    ring
  rwa [hB, hM] at hbase

/-- Unconditional discrepancy lower bound for a real-weight `THR_W ∘ (Rank-1)` gate with
margin `α`: `α ≤ 4 * K_G * g.weightL1 * discrepancy ν g.eval`. -/
theorem margin_le_four_mul_krivineConstant_mul_weightL1_mul_discrepancy
    {X Y : Type*} [Finite X] [Finite Y]
    (ν : PMF (X × Y)) (g : RealThrOfRankOneGate X Y) {α : ℝ} (hα : g.HasMargin α) :
    α ≤ 4 * Matrix.krivineConstant * g.weightL1 * discrepancy ν g.eval :=
  margin_le_four_mul_krivineConstant_mul_discrepancy ν g.eval g.marginMatrix g.weightL1 α
    g.hasFactorNorm_marginMatrix hα

/-- Unconditional one-sided `IP_n` lower bound for a real-weight `THR_W ∘ (Rank-1)` gate with
margin `α`: `α * √(2 ^ |ι|) ≤ g.weightL1`. -/
theorem margin_mul_sqrt_two_pow_le_weightL1_dotProduct
    {ι : Type*} [Fintype ι] (g : RealThrOfRankOneGate (ι → Bool) (ι → Bool))
    {α : ℝ} (hα : g.HasMargin α)
    (hcomp : ∀ (x y : ι → Bool), g.eval x y = (x ⬝ᵥ y)) :
    α * Real.sqrt ((2 : ℝ) ^ Fintype.card ι) ≤ g.weightL1 :=
  g.hasFactorNorm_marginMatrix.mul_sqrt_two_pow_le_of_dotProduct fun x y => by
    simpa only [signMatrix_apply, hcomp x y] using hα x y

open scoped Classical in
/-- Unconditional one-sided cut-rank lower bound for a real-weight `THR_W ∘ (Rank-1)` gate with
margin `α` computing `BitString.quadForm Q` across a cut `(X, Xᶜ)`. -/
theorem margin_mul_sqrt_two_pow_cutRank_le_weightL1_quadForm
    {ι : Type*} [Fintype ι] (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (g : RealThrOfRankOneGate (↥X → Bool) (↥Xᶜ → Bool))
    {α : ℝ} (hα : g.HasMargin α)
    (hcomp : ∀ (a : ↥X → Bool) (b : ↥Xᶜ → Bool),
      g.eval a b =
        BitString.quadForm Q
          ((Equiv.piEquivPiSubtypeProd (fun x => x ∈ X) fun _ => Bool).symm (a, b))) :
    α * Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X) ≤ g.weightL1 :=
  g.hasFactorNorm_marginMatrix.mul_sqrt_two_pow_cutRank_le_of_quadForm Q X fun a b => by
    simpa only [signMatrix_apply, hcomp a b] using hα a b

end RealThrOfRankOneGate

/-- An unbounded-fanin integer-weight threshold gate over rank-1 Boolean functions
`(x, y) ↦ a k x && b k y`. -/
structure IntThrOfRankOneGate (X Y : Type*) where
  /-- Number of rank-1 terms feeding into the threshold gate. -/
  fanin : ℕ
  /-- Integer weights on the rank-1 terms. -/
  w : Fin fanin → ℤ
  /-- Integer threshold. -/
  θ : ℤ
  /-- Alice-side Boolean indicators of the rank-1 terms. -/
  a : Fin fanin → X → Bool
  /-- Bob-side Boolean indicators of the rank-1 terms. -/
  b : Fin fanin → Y → Bool

namespace IntThrOfRankOneGate

/-- Raw integer weighted sum evaluated by `g` on `(x, y)`. -/
@[expose] def weightedSum {X Y : Type*} (g : IntThrOfRankOneGate X Y) (x : X) (y : Y) : ℤ :=
  ∑ k : Fin g.fanin, if g.a k x && g.b k y then g.w k else 0

/-- Boolean function computed by `g`: `true` iff `θ ≤ weightedSum x y`. -/
@[expose] def eval {X Y : Type*} (g : IntThrOfRankOneGate X Y) (x : X) (y : Y) : Bool :=
  decide (g.θ ≤ g.weightedSum x y)

/-- Total `ℓ₁` weight `|2θ - 1| + 2 ∑_k |w_k|` governing the margin-1 factorization norm of `g`. -/
@[expose] def weightL1 {X Y : Type*} (g : IntThrOfRankOneGate X Y) : ℕ :=
  (2 * g.θ - 1).natAbs + 2 * ∑ k : Fin g.fanin, (g.w k).natAbs

/-- Explicit real matrix achieving uniform margin `≥ 1` against `signMatrix ℝ g.eval`. -/
@[expose] def marginMatrix {X Y : Type*} (g : IntThrOfRankOneGate X Y) : Matrix X Y ℝ :=
  Matrix.of fun x y =>
    ((2 * g.θ - 1 : ℤ) : ℝ) -
      2 * ∑ k : Fin g.fanin, if g.a k x && g.b k y then (g.w k : ℝ) else 0

/-- Embed an integer-weight gate into a real-weight gate via `w ↦ 2 * w`, `θ ↦ 2 * θ - 1`. -/
private def toReal {X Y : Type*} (g : IntThrOfRankOneGate X Y) : RealThrOfRankOneGate X Y where
  fanin := g.fanin
  w := fun k => 2 * (g.w k : ℝ)
  θ := ((2 * g.θ - 1 : ℤ) : ℝ)
  a := g.a
  b := g.b

private theorem toReal_weightedSum {X Y : Type*} (g : IntThrOfRankOneGate X Y) (x : X) (y : Y) :
    g.toReal.weightedSum x y = ((2 * g.weightedSum x y : ℤ) : ℝ) := by
  dsimp only [RealThrOfRankOneGate.weightedSum, weightedSum, toReal]
  rw [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases g.a k x && g.b k y <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, mul_zero]

private theorem toReal_eval {X Y : Type*} (g : IntThrOfRankOneGate X Y) (x : X) (y : Y) :
    g.toReal.eval x y = g.eval x y := by
  classical
  dsimp only [RealThrOfRankOneGate.eval, eval]
  rw [g.toReal_weightedSum x y]
  change decide (((2 * g.θ - 1 : ℤ) : ℝ) ≤ ((2 * g.weightedSum x y : ℤ) : ℝ)) =
    decide (g.θ ≤ g.weightedSum x y)
  have hiff : (((2 * g.θ - 1 : ℤ) : ℝ) ≤ ((2 * g.weightedSum x y : ℤ) : ℝ)) ↔
      g.θ ≤ g.weightedSum x y := by
    rw [Int.cast_le]
    omega
  simp only [hiff]

private theorem toReal_weightL1 {X Y : Type*} (g : IntThrOfRankOneGate X Y) :
    g.toReal.weightL1 = (g.weightL1 : ℝ) := by
  dsimp only [RealThrOfRankOneGate.weightL1, weightL1, toReal]
  have h0 : |((2 * g.θ - 1 : ℤ) : ℝ)| = ((2 * g.θ - 1).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hsum : (∑ k : Fin g.fanin, |2 * (g.w k : ℝ)|) =
      2 * ∑ k : Fin g.fanin, ((g.w k).natAbs : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h0, hsum]
  push_cast
  rfl

private theorem toReal_marginMatrix {X Y : Type*} (g : IntThrOfRankOneGate X Y) :
    g.toReal.marginMatrix = g.marginMatrix := by
  ext x y
  change ((2 * g.θ - 1 : ℤ) : ℝ) -
      (∑ k : Fin g.fanin, if g.a k x && g.b k y then 2 * (g.w k : ℝ) else 0) =
    ((2 * g.θ - 1 : ℤ) : ℝ) -
      2 * ∑ k : Fin g.fanin, if g.a k x && g.b k y then (g.w k : ℝ) else 0
  have hsum : (∑ k : Fin g.fanin, if g.a k x && g.b k y then 2 * (g.w k : ℝ) else 0) =
      2 * ∑ k : Fin g.fanin, if g.a k x && g.b k y then (g.w k : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases g.a k x && g.b k y <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
  rw [hsum]

/-- `g.marginMatrix` achieves uniform margin at least `1` on `signMatrix ℝ g.eval`. -/
theorem one_le_marginMatrix_mul_signMatrix {X Y : Type*} (g : IntThrOfRankOneGate X Y)
    (x : X) (y : Y) :
    1 ≤ g.marginMatrix x y * signMatrix ℝ g.eval x y := by
  have hev : g.toReal.eval = g.eval := funext fun a => funext fun b => g.toReal_eval a b
  rw [← g.toReal_marginMatrix, ← hev]
  refine (g.toReal.hasMargin_iff 1).mpr (fun x' y' => ?_) x y
  rw [g.toReal_weightedSum x' y']
  change ((((2 * g.θ - 1 : ℤ) : ℝ) ≤ ((2 * g.weightedSum x' y' : ℤ) : ℝ)) →
      1 ≤ ((2 * g.weightedSum x' y' : ℤ) : ℝ) - ((2 * g.θ - 1 : ℤ) : ℝ)) ∧
    ((((2 * g.weightedSum x' y' : ℤ) : ℝ) < ((2 * g.θ - 1 : ℤ) : ℝ)) →
      1 ≤ ((2 * g.θ - 1 : ℤ) : ℝ) - ((2 * g.weightedSum x' y' : ℤ) : ℝ))
  constructor
  · intro h
    have hi : 2 * g.θ - 1 ≤ 2 * g.weightedSum x' y' := by exact_mod_cast h
    have h1 : (1 : ℤ) ≤ 2 * g.weightedSum x' y' - (2 * g.θ - 1) := by omega
    exact_mod_cast h1
  · intro h
    have hi : 2 * g.weightedSum x' y' < 2 * g.θ - 1 := by exact_mod_cast h
    have h1 : (1 : ℤ) ≤ (2 * g.θ - 1) - 2 * g.weightedSum x' y' := by omega
    exact_mod_cast h1

private theorem toReal_hasMargin_one {X Y : Type*} (g : IntThrOfRankOneGate X Y) :
    g.toReal.HasMargin 1 := fun x y => by
  have hev : g.toReal.eval = g.eval := funext fun a => funext fun b => g.toReal_eval a b
  rw [g.toReal_marginMatrix, hev]
  exact g.one_le_marginMatrix_mul_signMatrix x y

/-- Explicit factorization norm bound `γ₂(g.marginMatrix) ≤ g.weightL1`. -/
theorem hasFactorNorm_marginMatrix {X Y : Type*} (g : IntThrOfRankOneGate X Y) :
    HasFactorNorm (g.weightL1 : ℝ) g.marginMatrix := by
  rw [← g.toReal_weightL1, ← g.toReal_marginMatrix]
  exact g.toReal.hasFactorNorm_marginMatrix

/-- Unconditional discrepancy lower bound for any integer-weight `THR_W ∘ (Rank-1)` gate:
`1 ≤ 4 * K_G * g.weightL1 * discrepancy ν g.eval`. -/
theorem one_le_four_mul_krivineConstant_mul_weightL1_mul_discrepancy
    {X Y : Type*} [Finite X] [Finite Y]
    (ν : PMF (X × Y)) (g : IntThrOfRankOneGate X Y) :
    1 ≤ 4 * Matrix.krivineConstant * (g.weightL1 : ℝ) * discrepancy ν g.eval := by
  have hev : g.toReal.eval = g.eval := funext fun x => funext fun y => g.toReal_eval x y
  rw [← g.toReal_weightL1, ← hev]
  exact g.toReal.margin_le_four_mul_krivineConstant_mul_weightL1_mul_discrepancy ν
    g.toReal_hasMargin_one

/-- Unconditional one-sided `IP_n` lower bound for any integer-weight `THR_W ∘ (Rank-1)` gate
computing `x ⬝ᵥ y` on `ι → Bool`: `2 ^ |ι| ≤ g.weightL1 ^ 2`. -/
theorem two_pow_le_weightL1_sq_dotProduct
    {ι : Type*} [Fintype ι] (g : IntThrOfRankOneGate (ι → Bool) (ι → Bool))
    (hcomp : ∀ (x y : ι → Bool), g.eval x y = (x ⬝ᵥ y)) :
    2 ^ Fintype.card ι ≤ g.weightL1 ^ 2 := by
  have hreal := g.toReal.margin_mul_sqrt_two_pow_le_weightL1_dotProduct g.toReal_hasMargin_one
    (fun x y => (g.toReal_eval x y).trans (hcomp x y))
  rw [one_mul, g.toReal_weightL1] at hreal
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hreal 2
  rw [Real.sq_sqrt (by positivity)] at h2
  exact_mod_cast h2

open scoped Classical in
/-- Unconditional one-sided cut-rank lower bound for any integer-weight `THR_W ∘ (Rank-1)` gate
computing `BitString.quadForm Q` across a cut `(X, Xᶜ)`. -/
theorem two_pow_cutRank_le_weightL1_sq_quadForm
    {ι : Type*} [Fintype ι] (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (g : IntThrOfRankOneGate (↥X → Bool) (↥Xᶜ → Bool))
    (hcomp : ∀ (a : ↥X → Bool) (b : ↥Xᶜ → Bool),
      g.eval a b =
        BitString.quadForm Q
          ((Equiv.piEquivPiSubtypeProd (fun x => x ∈ X) fun _ => Bool).symm (a, b))) :
    2 ^ (Q + Qᵀ).cutRank X ≤ g.weightL1 ^ 2 := by
  have hreal := g.toReal.margin_mul_sqrt_two_pow_cutRank_le_weightL1_quadForm Q X
    g.toReal_hasMargin_one (fun a b => (g.toReal_eval a b).trans (hcomp a b))
  rw [one_mul, g.toReal_weightL1] at hreal
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hreal 2
  rw [Real.sq_sqrt (by positivity)] at h2
  exact_mod_cast h2

end IntThrOfRankOneGate

end

end Cslib.Communication
