/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.SignRank
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Computability.Communication.Forster
import CslibFrontier.Foundations.LinearAlgebra.Matrix.IsotropicPosition
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean Sphere Grid Covering and Approximate Isotropic Unit Vectors

Provides the two geometric ingredients for the one-sided sparse Forster sign-rank bound in
`CslibFrontier.Computability.Communication.SignRankMarginSeparation.SparseForster`:

1. **Euclidean sphere grid covering (`gridColor`, `norm_sub_le_of_gridColor_eq`):** partitions
   `[-1, 1] ^ r` into `m₀ ^ r` axis-aligned cells so that unit vectors sharing a cell have
   Euclidean distance at most `ε` whenever `2 √r ≤ ε m₀`.
2. **Approximate isotropic unit vectors (`exists_isotropic_unit_vectors`):** given a Boolean matrix
   `f : X → Y → Bool`, transforms a minimal-rank sign-representation `U * V` in general position via
   approximate isotropic weights (`Matrix.exists_isotropic_weights`) and spectral square-root
   factors of `A = ∑ x, p x • U' x (U' x)ᵀ` into unit vectors `a x, b y ∈ ℝ^r` (`r ≤ signRank f`)
   with `signMatrix ℝ f x y * ⟪a x, b y⟫ > 0` and column spread
   `1 / (signRank f / |X| + δ) ≤ ∑ x, ⟪a x, b y⟫ ^ 2`.

## Main definitions

* `Cslib.Communication.gridColor`: grid coloring of `EuclideanSpace ℝ (Fin r)` into
  `Fin r → Fin m₀` cells.

## Main results

* `Cslib.Communication.norm_sub_le_of_gridColor_eq`: Euclidean distance bound on unit vectors
  sharing a `gridColor` cell.
* `Cslib.Communication.exists_isotropic_unit_vectors`: approximate isotropic unit-vector
  representation in dimension at most `signRank f`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Matrix
open scoped BigOperators RealInnerProductSpace

public section

namespace Cslib.Communication

/-! ### Section 1: Euclidean Sphere Grid Covering -/

/-- Assign a real coordinate `t ∈ [-1, 1]` to one of `m₀` equal-width buckets on `[-1, 1]`. -/
private noncomputable def coordBucket (m₀ : ℕ) (hm₀ : 0 < m₀) (t : ℝ) : Fin m₀ :=
  ⟨min (m₀ - 1) (Nat.floor (((t + 1) / 2) * (m₀ : ℝ))), by omega⟩

/-- For `t ∈ [-1, 1]`, the rescaled coordinate `((t + 1) / 2) * m₀` lies in `[k, k + 1]` where
`k = (coordBucket m₀ hm₀ t).val`. -/
private theorem coordBucket_bounds {m₀ : ℕ} (hm₀ : 0 < m₀) {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    ((coordBucket m₀ hm₀ t).val : ℝ) ≤ ((t + 1) / 2) * (m₀ : ℝ) ∧
      ((t + 1) / 2) * (m₀ : ℝ) ≤ ((coordBucket m₀ hm₀ t).val : ℝ) + 1 := by
  set x : ℝ := ((t + 1) / 2) * (m₀ : ℝ)
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.2 hm₀
  have hx0 : 0 ≤ x := by
    have : 0 ≤ (t + 1) / 2 := by linarith
    positivity
  have hxm : x ≤ (m₀ : ℝ) := by
    have h1 : (t + 1) / 2 ≤ 1 := by linarith
    calc x = ((t + 1) / 2) * (m₀ : ℝ) := rfl
      _ ≤ 1 * (m₀ : ℝ) := mul_le_mul_of_nonneg_right h1 hm₀_pos.le
      _ = (m₀ : ℝ) := one_mul _
  dsimp only [coordBucket]
  by_cases hlt : Nat.floor x < m₀ - 1
  · rw [Nat.min_eq_right (le_of_lt hlt)]
    exact ⟨Nat.floor_le hx0, (Nat.lt_floor_add_one x).le⟩
  · have hge : m₀ - 1 ≤ Nat.floor x := le_of_not_gt hlt
    rw [Nat.min_eq_left hge]
    have hcast : ((m₀ - 1 : ℕ) : ℝ) + 1 = (m₀ : ℝ) := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hm₀), Nat.cast_one]
      ring
    refine ⟨?_, by linarith⟩
    have h1 : ((m₀ - 1 : ℕ) : ℝ) ≤ (Nat.floor x : ℝ) := Nat.cast_le.2 hge
    exact h1.trans (Nat.floor_le hx0)

/-- Two coordinates in `[-1, 1]` sharing a `coordBucket` are within `2 / m₀`. -/
private theorem abs_sub_le_of_coordBucket_eq {m₀ : ℕ} (hm₀ : 0 < m₀) {t s : ℝ}
    (ht1 : -1 ≤ t) (ht2 : t ≤ 1) (hs1 : -1 ≤ s) (hs2 : s ≤ 1)
    (heq : coordBucket m₀ hm₀ t = coordBucket m₀ hm₀ s) :
    |t - s| ≤ 2 / (m₀ : ℝ) := by
  have ht := coordBucket_bounds hm₀ ht1 ht2
  have hs := coordBucket_bounds hm₀ hs1 hs2
  rw [heq] at ht
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.2 hm₀
  have hdiff : |((t + 1) / 2) * (m₀ : ℝ) - ((s + 1) / 2) * (m₀ : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hfactor : ((t + 1) / 2) * (m₀ : ℝ) - ((s + 1) / 2) * (m₀ : ℝ) =
      (t - s) * ((m₀ : ℝ) / 2) := by ring
  rw [hfactor, abs_mul, abs_of_pos (div_pos hm₀_pos two_pos)] at hdiff
  rw [le_div_iff₀ hm₀_pos]
  linarith

/-- Grid coloring of `EuclideanSpace ℝ (Fin r)` into `Fin r → Fin m₀` cells. -/
noncomputable def gridColor {r m₀ : ℕ} (hm₀ : 0 < m₀)
    (u : EuclideanSpace ℝ (Fin r)) : Fin r → Fin m₀ :=
  fun i => coordBucket m₀ hm₀ (u i)

/-- Every coordinate of a unit vector in `EuclideanSpace ℝ (Fin r)` lies in `[-1, 1]`. -/
private theorem abs_coord_le_one_of_norm_eq_one {r : ℕ} {u : EuclideanSpace ℝ (Fin r)}
    (hu : ‖u‖ = 1) (i : Fin r) : |u i| ≤ 1 := by
  have hle : ‖u i‖ ≤ ‖u‖ := PiLp.norm_apply_le u i
  rwa [hu, Real.norm_eq_abs] at hle

/-- Two unit vectors in `EuclideanSpace ℝ (Fin r)` sharing a `gridColor` cell are at Euclidean
distance at most `ε`, provided `2 * √r ≤ ε * m₀`. -/
theorem norm_sub_le_of_gridColor_eq {r m₀ : ℕ} (hm₀ : 0 < m₀) {ε : ℝ} (hε : 0 < ε)
    (hm₀_ge : 2 * √(r : ℝ) ≤ ε * (m₀ : ℝ))
    {u v : EuclideanSpace ℝ (Fin r)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (heq : gridColor hm₀ u = gridColor hm₀ v) :
    ‖u - v‖ ≤ ε := by
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.2 hm₀
  have hsq : ‖u - v‖ ^ 2 ≤ ε ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin r, ‖(u - v) i‖ ^ 2 ≤ (2 / (m₀ : ℝ)) ^ 2 := by
      intro i
      have hui := abs_le.1 (abs_coord_le_one_of_norm_eq_one hu i)
      have hvi := abs_le.1 (abs_coord_le_one_of_norm_eq_one hv i)
      have habs := abs_sub_le_of_coordBucket_eq hm₀ hui.1 hui.2 hvi.1 hvi.2 (congrFun heq i)
      have hsub : ‖(u - v) i‖ = |u i - v i| := by
        simp only [PiLp.sub_apply, Real.norm_eq_abs]
      rw [hsub]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc ∑ i : Fin r, ‖(u - v) i‖ ^ 2
        ≤ ∑ _i : Fin r, (2 / (m₀ : ℝ)) ^ 2 := sum_le_sum fun i _ => hcoord i
      _ = (r : ℝ) * (2 / (m₀ : ℝ)) ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ε ^ 2 := by
          have hsq' : (2 * √(r : ℝ)) ^ 2 ≤ (ε * (m₀ : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hm₀_ge 2
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r), mul_pow] at hsq'
          rw [div_pow, mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hm₀_pos)]
          linarith
  exact (sq_le_sq₀ (norm_nonneg (u - v)) hε.le).1 hsq

/-! ### Section 2: Approximate Isotropic Unit Vectors -/

/-- Algebraic product identity
`(diagonal α * Qᵀ)ᵀ * (diagonal β * Qᵀ) = Q * diagonal (α * β) * Qᵀ`. -/
private theorem transpose_diagonal_mul_transpose_mul_diagonal {d : ℕ}
    (α β : Fin d → ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    (diagonal α * Qᵀ)ᵀ * (diagonal β * Qᵀ) = Q * diagonal (fun i => α i * β i) * Qᵀ := by
  simp only [transpose_mul, transpose_transpose, diagonal_transpose]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal α), diagonal_mul_diagonal,
    ← Matrix.mul_assoc]

/-- Spectral square-root factors `S, T` of a positive-definite real matrix `A`:
`Sᵀ * T = 1`, `Sᵀ * S = A`, and `Tᵀ * T = A⁻¹`. -/
private theorem exists_isotropic_factors {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hApd : A.PosDef) :
    ∃ S T : Matrix (Fin d) (Fin d) ℝ,
      Sᵀ * T = 1 ∧ Sᵀ * S = A ∧ Tᵀ * T = A⁻¹ := by
  have hBA : A⁻¹ * A = 1 := nonsing_inv_mul A hApd.det_pos.ne'.isUnit
  let Q : Matrix (Fin d) (Fin d) ℝ :=
    (hApd.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let lam : Fin d → ℝ := hApd.isHermitian.eigenvalues
  have hlam_pos : ∀ i, 0 < lam i := fun i => hApd.eigenvalues_pos i
  have hQ_star : star Q = Qᵀ := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hQQT : Q * Qᵀ = 1 := by
    rw [← hQ_star]
    exact Unitary.coe_mul_star_self hApd.isHermitian.eigenvectorUnitary
  have hQTQ : Qᵀ * Q = 1 := by
    rw [← hQ_star]
    exact Unitary.coe_star_mul_self hApd.isHermitian.eigenvectorUnitary
  have hA_spec : A = Q * diagonal lam * Qᵀ := by
    have hspec := hApd.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    simpa only [Q, lam, hQ_star, RCLike.ofReal_real_eq_id, Function.id_comp] using hspec
  let S : Matrix (Fin d) (Fin d) ℝ := diagonal (fun i => √(lam i)) * Qᵀ
  let T : Matrix (Fin d) (Fin d) ℝ := diagonal (fun i => (√(lam i))⁻¹) * Qᵀ
  refine ⟨S, T, ?_, ?_, ?_⟩
  · rw [transpose_diagonal_mul_transpose_mul_diagonal]
    have hdiag : (fun i => √(lam i) * (√(lam i))⁻¹) = fun _ => (1 : ℝ) := by
      ext i
      exact mul_inv_cancel₀ (Real.sqrt_pos.2 (hlam_pos i)).ne'
    rw [hdiag, diagonal_one, Matrix.mul_one, hQQT]
  · rw [transpose_diagonal_mul_transpose_mul_diagonal]
    have hdiag : (fun i => √(lam i) * √(lam i)) = lam := by
      ext i
      exact Real.mul_self_sqrt (hlam_pos i).le
    rw [hdiag, ← hA_spec]
  · have hTT_eq : Tᵀ * T = Q * diagonal (fun i => (lam i)⁻¹) * Qᵀ := by
      rw [transpose_diagonal_mul_transpose_mul_diagonal]
      have hdiag : (fun i => (√(lam i))⁻¹ * (√(lam i))⁻¹) = fun i => (lam i)⁻¹ := by
        ext i
        rw [← mul_inv, Real.mul_self_sqrt (hlam_pos i).le]
      rw [hdiag]
    have hATT : A * (Tᵀ * T) = 1 := by
      rw [hA_spec, hTT_eq]
      calc (Q * diagonal lam * Qᵀ) * (Q * diagonal (fun i => (lam i)⁻¹) * Qᵀ)
          = Q * diagonal lam * (Qᵀ * Q) * diagonal (fun i => (lam i)⁻¹) * Qᵀ := by
            simp only [Matrix.mul_assoc]
        _ = Q * (diagonal lam * diagonal (fun i => (lam i)⁻¹)) * Qᵀ := by
            rw [hQTQ, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = Q * 1 * Qᵀ := by
            rw [diagonal_mul_diagonal]
            have hdiag : (fun i => lam i * (lam i)⁻¹) = fun _ => (1 : ℝ) := by
              ext i
              exact mul_inv_cancel₀ (hlam_pos i).ne'
            rw [hdiag, diagonal_one]
        _ = 1 := by rw [Matrix.mul_one, hQQT]
    calc Tᵀ * T = (A⁻¹ * A) * (Tᵀ * T) := by rw [hBA, Matrix.one_mul]
      _ = A⁻¹ * (A * (Tᵀ * T)) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ := by rw [hATT, Matrix.mul_one]

/-- Inner product of `WithLp.toLp 2` embeddings equals the dot product. -/
private theorem inner_toLp_eq_dotProduct {d : ℕ} (u w : Fin d → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 w⟫ = u ⬝ᵥ w := by
  rw [PiLp.inner_apply, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Normalization of `WithLp.toLp 2 ((√val)⁻¹ • (M *ᵥ u))` given
`u ⬝ᵥ ((Mᵀ * M) *ᵥ u) = val > 0`. -/
private theorem norm_toLp_smul_mulVec_eq_one {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) {val : ℝ} (hval : 0 < val) (hquad : u ⬝ᵥ ((Mᵀ * M) *ᵥ u) = val) :
    ‖WithLp.toLp 2 ((√val)⁻¹ • (M *ᵥ u))‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 ((√val)⁻¹ • (M *ᵥ u))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
      dotProduct_comm, hquad, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hval.le,
      inv_mul_cancel₀ hval.ne']
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa only [one_pow] using hsq)

/-- **Approximate isotropic unit vectors for a sign-representation.**
For any `f : X → Y → Bool` on nonempty finite sets and any `δ > 0`, there exist a dimension
`r ≤ signRank f` and unit vectors `a : X → EuclideanSpace ℝ (Fin r)` and
`b : Y → EuclideanSpace ℝ (Fin r)` whose inner products agree in sign with `signMatrix ℝ f` and
satisfy `1 / (signRank f / |X| + δ) ≤ ∑ x, ⟪a x, b y⟫ ^ 2` for every `y`. -/
theorem exists_isotropic_unit_vectors {X Y : Type*} [Fintype X] [Finite Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r : ℕ), r ≤ signRank f ∧
      ∃ (a : X → EuclideanSpace ℝ (Fin r)) (b : Y → EuclideanSpace ℝ (Fin r)),
        (∀ x, ‖a x‖ = 1) ∧ (∀ y, ‖b y‖ = 1) ∧
        (∀ x y, 0 < signMatrix ℝ f x y * ⟪a x, b y⟫) ∧
        (∀ y, 1 / ((signRank f : ℝ) / Fintype.card X + δ) ≤ ∑ x : X, ⟪a x, b y⟫ ^ 2) := by
  classical
  have := Fintype.ofFinite Y
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  set d := signRank f
  have hdm : d ≤ Fintype.card X := signRank_le_card_left f
  obtain ⟨U, V, hUV⟩ := exists_mul_signRepresents f
  obtain ⟨U', hgen, hU'V⟩ := exists_generalPosition_of_mul U V (signMatrix ℝ f) hUV
  obtain ⟨p, hp, hApd, hlev⟩ := Matrix.exists_isotropic_weights U' hgen hdm hδ
  set R : ℝ := (d : ℝ) / Fintype.card X + δ
  have hR0 : 0 < R := by positivity
  set A : Matrix (Fin d) (Fin d) ℝ := ∑ x, p x • vecMulVec (U' x) (U' x)
  obtain ⟨S, T, hST, hSS, hTT⟩ := exists_isotropic_factors hApd
  let v : Y → Fin d → ℝ := fun y j => V j y
  have hUv : ∀ x y, (U' * V) x y = U' x ⬝ᵥ v y := fun _ _ => rfl
  set g : X → ℝ := fun x => U' x ⬝ᵥ (A⁻¹ *ᵥ U' x)
  set h : Y → ℝ := fun y => v y ⬝ᵥ (A *ᵥ v y)
  have hU0 : ∀ x, U' x ≠ 0 := fun x h0 => by simpa [hUv, h0] using hU'V x y₀
  have hv0 : ∀ y, v y ≠ 0 := fun y h0 => by simpa [hUv, h0] using hU'V x₀ y
  have hg0 : ∀ x, 0 < g x := fun x => by simpa using hApd.inv.dotProduct_mulVec_pos (hU0 x)
  have hh0 : ∀ y, 0 < h y := fun y => by simpa using hApd.dotProduct_mulVec_pos (hv0 y)
  let a : X → EuclideanSpace ℝ (Fin d) := fun x => WithLp.toLp 2 ((√(g x))⁻¹ • (T *ᵥ U' x))
  let b : Y → EuclideanSpace ℝ (Fin d) := fun y => WithLp.toLp 2 ((√(h y))⁻¹ • (S *ᵥ v y))
  have hab : ∀ x y, ⟪a x, b y⟫ = (U' x ⬝ᵥ v y) / (√(g x) * √(h y)) := by
    intro x y
    rw [inner_toLp_eq_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hST, one_mulVec, div_eq_mul_inv,
      mul_inv]
    ring
  refine ⟨d, le_rfl, a, b,
    fun x => norm_toLp_smul_mulVec_eq_one T (U' x) (hg0 x) (by rw [hTT]),
    fun y => norm_toLp_smul_mulVec_eq_one S (v y) (hh0 y) (by rw [hSS]),
    fun x y => by
      rw [hab, mul_div_assoc']
      exact div_pos (hU'V x y) (mul_pos (Real.sqrt_pos.2 (hg0 x)) (Real.sqrt_pos.2 (hh0 y))),
    fun y => ?_⟩
  have hterm : ∀ x, p x * (U' x ⬝ᵥ v y) ^ 2 / (R * h y) ≤ ⟪a x, b y⟫ ^ 2 := by
    intro x
    rw [hab, div_pow, mul_pow, Real.sq_sqrt (hg0 x).le, Real.sq_sqrt (hh0 y).le,
      div_le_div_iff₀ (mul_pos hR0 (hh0 y)) (mul_pos (hg0 x) (hh0 y))]
    calc p x * (U' x ⬝ᵥ v y) ^ 2 * (g x * h y)
        = (p x * g x) * ((U' x ⬝ᵥ v y) ^ 2 * h y) := by ring
      _ ≤ R * ((U' x ⬝ᵥ v y) ^ 2 * h y) :=
          mul_le_mul_of_nonneg_right (hlev x) (mul_nonneg (sq_nonneg _) (hh0 y).le)
      _ = (U' x ⬝ᵥ v y) ^ 2 * (R * h y) := by ring
  have hsum : ∑ x, p x * (U' x ⬝ᵥ v y) ^ 2 = h y := by
    change _ = v y ⬝ᵥ (A *ᵥ v y)
    rw [Matrix.dotProduct_sum_smul_vecMulVec_mulVec univ p U']
    exact sum_congr rfl fun x _ => by ring
  calc 1 / R = ∑ x, p x * (U' x ⬝ᵥ v y) ^ 2 / (R * h y) := by
        rw [← sum_div, hsum, mul_comm R, ← div_div, div_self (hh0 y).ne']
    _ ≤ ∑ x, ⟪a x, b y⟫ ^ 2 := sum_le_sum fun x _ => hterm x

end Cslib.Communication
