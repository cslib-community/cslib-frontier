/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
public import Mathlib.LinearAlgebra.Matrix.PosDef
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Analysis.Convex.PolyhedralKKT
import CslibFrontier.Foundations.LinearAlgebra.Matrix.IsotropicPosition
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-dimensional Loewner–John maximum-volume ellipsoid and trace-leverage bounds

For a centrally symmetric, compact, convex body `K ⊆ ℝᵈ` with nonempty interior, Fritz John's
theorem (1948) establishes the existence and uniqueness of a maximum-volume origin-centered
ellipsoid `E(A, 0) ⊆ K`, together with the rounding inclusion `K ⊆ √d • E(A, 0)` (see
[GrotschelLovaszSchrijver1988]). We give an elementary finite-dimensional proof using compactness
in `Matrix (Fin d) (Fin d) ℝ`, a single-rank radial-stretch variation (avoiding Banach-space
machinery), and spectral AM–GM for uniqueness.

Specializing to a symmetric polytope `K_φ = {v | ∀ x, |φ x ⬝ᵥ v| ≤ 1}` defined by a spanning
finite feature map `φ : X → Fin d → ℝ`, Jacobi's determinant derivative and
`LinearMap.exists_kkt_of_forall_tight_le` yield nonnegative John weights `w : X → ℝ` supported on
contact points (`φ x ⬝ᵥ (A *ᵥ φ x) = 1`) such that `gramMatrix φ w = A⁻¹`, `∑ x, w x = d`, and
every leverage score satisfies `leverageScore φ w x ≤ 1`. When `0 < d`, normalizing `μ = d⁻¹ • w`
yields a probability distribution with uniform leverage bound `leverageScore φ μ x ≤ d` everywhere,
matching the exact Foster / trace-leverage identity `∑ x, μ x * leverageScore φ μ x = d` and Markov
peeling bound `∑_{L ≥ t} μ ≤ d / t` (see [Forster2002], [AlonMoranYehudayoff2016]).

## Main definitions

* `Matrix.gramMatrix`: weighted Gram matrix `∑ x, μ x • vecMulVec (φ x) (φ x)` on any finite
  coordinate type `ι`.
* `Matrix.leverageScore`: leverage score `φ x ⬝ᵥ ((gramMatrix φ μ)⁻¹ *ᵥ φ x)`.

## Main results

* `Matrix.exists_johnEllipsoid_symm`: existence, volume maximality, and `√d`-rounding of the
  Loewner–John ellipsoid for any closed convex symmetric body `K ⊆ ℝᵈ` with `B(0, r) ⊆ K ⊆ B(0, R)`.
* `Matrix.johnEllipsoid_unique`: uniqueness of the maximum-volume origin-centered ellipsoid in `K`.
* `Matrix.sq_dotProduct_le_leverageScore_mul`: pointwise leverage inequality
  `(c ⬝ᵥ φ x) ^ 2 ≤ leverageScore φ μ x * (c ⬝ᵥ (gramMatrix φ μ *ᵥ c))`.
* `Matrix.sum_mul_leverageScore_eq_card`: exact trace-leverage identity
  `∑ x, μ x * leverageScore φ μ x = Fintype.card ι`.
* `Matrix.sum_filter_ge_le_div_of_leverageScore`: Markov trace-leverage tail bound.
* `Matrix.exists_johnWeights_of_spanning`: John KKT decomposition `gramMatrix φ w = A⁻¹` with
  complementary slackness, `∑ x, w x = d`, and `leverageScore φ w x ≤ 1`.
* `Matrix.exists_johnProb_leverageScore_le`: probability measure `μ` with
  `leverageScore φ μ x ≤ d` everywhere.
* `Matrix.leverageScore_convexComb_le`: monotonicity under positive-weight `ε`-smoothing.

## References

* [N. Alon, S. Moran and A. Yehudayoff, *Sign rank versus VC dimension*][AlonMoranYehudayoff2016]
* [J. Forster, *A linear lower bound on the unbounded error probabilistic communication
  complexity*][Forster2002]
* [M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*][GrotschelLovaszSchrijver1988]
-/

set_option autoImplicit false

public section

namespace Matrix

open Finset MeasureTheory Set
open scoped BigOperators MatrixOrder

section LoewnerJohn

variable {d : ℕ}

/-- Linear maps `B : ℝᵈ → ℝᵈ` sending the closed Euclidean unit ball into `K`. -/
private def admissibleLinearMaps (K : Set (Fin d → ℝ)) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {M | ∀ u : Fin d → ℝ, u ⬝ᵥ u ≤ 1 → M *ᵥ u ∈ K}

private lemma isClosed_admissibleLinearMaps {K : Set (Fin d → ℝ)} (hK : IsClosed K) :
    IsClosed (admissibleLinearMaps K) := by
  have hEq : admissibleLinearMaps K =
      ⋂ u : {u : Fin d → ℝ // u ⬝ᵥ u ≤ 1},
        (fun M : Matrix (Fin d) (Fin d) ℝ => M *ᵥ u.val) ⁻¹' K := by
    ext M
    simp only [admissibleLinearMaps, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      Subtype.forall]
  rw [hEq]
  exact isClosed_iInter fun _ => hK.preimage (continuous_id.matrix_mulVec continuous_const)

private lemma isCompact_admissibleLinearMaps {K : Set (Fin d → ℝ)} (hK : IsClosed K)
    {R₀ : ℝ} (hK_bdd : ∀ x ∈ K, x ⬝ᵥ x ≤ R₀ ^ 2) :
    IsCompact (admissibleLinearMaps K) := by
  refine IsCompact.of_isClosed_subset
    (IsCompact.matrix (isCompact_Icc (a := -|R₀|) (b := |R₀|)))
    (isClosed_admissibleLinearMaps hK) ?_
  intro M hM
  rw [Set.mem_matrix]
  intro i j
  have hu : (Pi.single j (1 : ℝ) : Fin d → ℝ) ⬝ᵥ Pi.single j 1 ≤ 1 := by
    simp only [dotProduct_single, mul_one, Pi.single_eq_same, le_refl]
  have hcol : (M *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single j 1) ≤ R₀ ^ 2 :=
    hK_bdd _ (hM _ hu)
  have hMcol : ∀ k : Fin d, (M *ᵥ Pi.single j (1 : ℝ)) k = M k j := fun k => by
    simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum : ∑ k : Fin d, (M k j) ^ 2 ≤ R₀ ^ 2 := by
    simpa only [dotProduct, hMcol, ← sq] using hcol
  have hsq : (M i j) ^ 2 ≤ R₀ ^ 2 :=
    (single_le_sum (fun k _ => sq_nonneg (M k j)) (Finset.mem_univ i)).trans hsum
  exact Set.mem_Icc.mpr (abs_le.mp (sq_le_sq.mp (by simpa only [sq_abs] using hsq)))

private lemma exists_maxDet_admissibleLinearMap {K : Set (Fin d → ℝ)} (hK_closed : IsClosed K)
    {r R₀ : ℝ} (hr : 0 < r) (hK_ball : ∀ u : Fin d → ℝ, u ⬝ᵥ u ≤ 1 → r • u ∈ K)
    (hK_bdd : ∀ x ∈ K, x ⬝ᵥ x ≤ R₀ ^ 2) :
    ∃ B ∈ admissibleLinearMaps K,
      0 < B.det ∧ ∀ M ∈ admissibleLinearMaps K, M.det ≤ B.det := by
  have hr_mem : r • (1 : Matrix (Fin d) (Fin d) ℝ) ∈ admissibleLinearMaps K := by
    intro u hu
    simpa only [smul_mulVec, one_mulVec] using hK_ball u hu
  have hne : (admissibleLinearMaps K).Nonempty := ⟨r • 1, hr_mem⟩
  obtain ⟨B, hB_mem, hB_max⟩ := (isCompact_admissibleLinearMaps hK_closed hK_bdd).exists_isMaxOn hne
    continuous_id.matrix_det.continuousOn
  have hdet_pos : 0 < B.det := by
    have hr_det : 0 < (r • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
      rw [det_smul, det_one, mul_one, Fintype.card_fin]
      exact pow_pos hr d
    exact lt_of_lt_of_le hr_det (hB_max hr_mem)
  exact ⟨B, hB_mem, hdet_pos, fun M hM => hB_max hM⟩

private lemma posDef_mul_transpose_of_isUnit {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : IsUnit B.det) : (B * Bᵀ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · ext i j
    simp only [conjTranspose_apply, star_trivial, Matrix.mul_apply, transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · have hBT : IsUnit Bᵀ.det := by rwa [det_transpose]
    have hne : Bᵀ *ᵥ v ≠ 0 := fun h => hv (eq_zero_of_mulVec_eq_zero hBT.ne_zero h)
    have hpos : 0 < (Bᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ v) := by
      simpa only [star_trivial] using dotProduct_self_star_pos_iff.mpr hne
    have heq : star v ⬝ᵥ ((B * Bᵀ) *ᵥ v) = (Bᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ v) := by
      rw [star_trivial, ← mulVec_mulVec, ← dotProduct_transpose_mulVec, dotProduct_comm]
    rwa [heq]

private lemma inv_mul_transpose_eq {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsUnit B.det) :
    (B * Bᵀ)⁻¹ = (B⁻¹)ᵀ * B⁻¹ := by
  refine inv_eq_left_inv ?_
  calc
    ((B⁻¹)ᵀ * B⁻¹) * (B * Bᵀ)
      = (B⁻¹)ᵀ * ((B⁻¹ * B) * Bᵀ) := by simp only [Matrix.mul_assoc]
    _ = (B⁻¹)ᵀ * Bᵀ := by rw [nonsing_inv_mul _ hB, Matrix.one_mul]
    _ = (B * B⁻¹)ᵀ := by rw [← transpose_mul]
    _ = 1 := by rw [mul_nonsing_inv _ hB, transpose_one]

private lemma mem_ellipsoid_mul_transpose_iff {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : IsUnit B.det) (x : Fin d → ℝ) :
    x ∈ ellipsoid (B * Bᵀ) 0 ↔ ∃ u : Fin d → ℝ, u ⬝ᵥ u ≤ 1 ∧ B *ᵥ u = x := by
  have hinv_eq := inv_mul_transpose_eq hB
  constructor
  · intro hx
    rw [mem_ellipsoid, sub_zero, hinv_eq] at hx
    refine ⟨B⁻¹ *ᵥ x, ?_, ?_⟩
    · have hdot : (B⁻¹ *ᵥ x) ⬝ᵥ (B⁻¹ *ᵥ x) = x ⬝ᵥ (((B⁻¹)ᵀ * B⁻¹) *ᵥ x) := by
        rw [← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
      rwa [hdot]
    · rw [mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec]
  · rintro ⟨u, hu, rfl⟩
    rw [mem_ellipsoid, sub_zero, hinv_eq]
    have hBu : B⁻¹ *ᵥ (B *ᵥ u) = u := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec]
    have hdot : (B *ᵥ u) ⬝ᵥ (((B⁻¹)ᵀ * B⁻¹) *ᵥ (B *ᵥ u)) = u ⬝ᵥ u := by
      rw [← mulVec_mulVec, hBu, dotProduct_transpose_mulVec, dotProduct_comm, hBu]
    rwa [hdot]

private lemma cfc_sqrt_posDef {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef := by
  have hSn : 0 ≤ CFC.sqrt A := CFC.sqrt_nonneg A
  have hSdet : (CFC.sqrt A).det = Real.sqrt A.det := by simpa using hA.posSemidef.det_sqrt
  have hSdet0 : (CFC.sqrt A).det ≠ 0 := by
    rw [hSdet]; exact (Real.sqrt_pos.mpr hA.det_pos).ne'
  exact (Matrix.nonneg_iff_posSemidef.mp hSn).posDef_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr hSdet0.isUnit)

private lemma rankOneStretch_det_eq {d : ℕ} (hd : 1 ≤ d) {z : Fin d → ℝ}
    {a c : ℝ} (hR2 : z ⬝ᵥ z ≠ 0) (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ) + ((a - c) / (z ⬝ᵥ z)) • vecMulVec z z).det =
      c ^ (d - 1) * a := by
  have hfac : c • (1 : Matrix (Fin d) (Fin d) ℝ) + ((a - c) / (z ⬝ᵥ z)) • vecMulVec z z =
      c • ((1 : Matrix (Fin d) (Fin d) ℝ) + ((a - c) / ((z ⬝ᵥ z) * c)) • vecMulVec z z) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hc]
  rw [hfac, det_smul, det_add_smul_vecMulVec (by simp), Fintype.card_fin, det_one, one_mul,
    inv_one, one_mulVec]
  have hbracket : 1 + (a - c) / ((z ⬝ᵥ z) * c) * (z ⬝ᵥ z) = a / c := by
    field_simp [hR2, hc]; ring
  rw [hbracket]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp only [Nat.succ_sub_one, pow_succ']
  field_simp [hc]

private lemma rankOneStretch_params {d : ℕ} (hd : 1 ≤ d) {R2 : ℝ} (hR2 : (d : ℝ) < R2) :
    let δ := (R2 - d) / (2 * d)
    let a := Real.sqrt (1 + δ)
    let c := Real.sqrt ((R2 - a ^ 2) / (R2 - 1))
    1 < R2 ∧ 0 < δ ∧ δ < R2 - 1 ∧ a ^ 2 = 1 + δ ∧ 1 < a ∧ a ^ 2 < R2 ∧
      c ^ 2 = (R2 - a ^ 2) / (R2 - 1) ∧ 0 < c := by
  intro δ a c
  have hR2_gt1 : 1 < R2 := lt_of_le_of_lt (by exact_mod_cast hd) hR2
  have hδ_pos : 0 < δ := by dsimp [δ]; exact div_pos (sub_pos.mpr hR2) (by positivity)
  have hδ_lt : δ < R2 - 1 := by
    dsimp [δ]
    have h1 : (R2 - d) / (2 * d) ≤ (R2 - d) / 2 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hR2.le) (by positivity)
        (by nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd])
    have h2 : (R2 - d) / 2 < R2 - d := half_lt_self (sub_pos.mpr hR2)
    linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
  have ha2 : a ^ 2 = 1 + δ := Real.sq_sqrt (by positivity)
  have ha_gt1 : 1 < a := Real.lt_sqrt_of_sq_lt (by linarith)
  have haR : a ^ 2 < R2 := by linarith
  have hc2 : c ^ 2 = (R2 - a ^ 2) / (R2 - 1) :=
    Real.sq_sqrt (div_nonneg (by linarith) (sub_nonneg.mpr hR2_gt1.le))
  have hc_pos : 0 < c :=
    Real.sqrt_pos.mpr (div_pos (by linarith) (sub_pos.mpr hR2_gt1))
  exact ⟨hR2_gt1, hδ_pos, hδ_lt, ha2, ha_gt1, haR, hc2, hc_pos⟩

private lemma rankOneStretch_det_gt_one {d : ℕ} (hd : 1 ≤ d) {z : Fin d → ℝ}
    (hR2 : (d : ℝ) < z ⬝ᵥ z) :
    let R2 := z ⬝ᵥ z
    let δ := (R2 - d) / (2 * d)
    let a := Real.sqrt (1 + δ)
    let c := Real.sqrt ((R2 - a ^ 2) / (R2 - 1))
    1 < (c • (1 : Matrix (Fin d) (Fin d) ℝ) + ((a - c) / R2) • vecMulVec z z).det := by
  intro R2 δ a c
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨hR2_gt1, hδ_pos, hδ_lt, ha2, ha_gt1, -, hc2, hc_pos⟩ := rankOneStretch_params hd hR2
  rw [rankOneStretch_det_eq hd (by linarith : R2 ≠ 0) hc_pos.ne']
  have hsq_gt1 : 1 < (c ^ (d - 1) * a) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm (d - 1) 2, pow_mul, hc2, ha2]
    have hbern : 1 - ((d - 1 : ℕ) : ℝ) * (δ / (R2 - 1)) ≤ (1 - δ / (R2 - 1)) ^ (d - 1) := by
      have harg : -2 ≤ -(δ / (R2 - 1)) := by
        have hlt1 : δ / (R2 - 1) < 1 := (div_lt_one (sub_pos.mpr hR2_gt1)).mpr hδ_lt
        linarith
      simpa only [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow harg (d - 1)
    have hne : R2 - 1 ≠ 0 := sub_ne_zero.mpr hR2_gt1.ne'
    have hfrac : (R2 - (1 + δ)) / (R2 - 1) = 1 - δ / (R2 - 1) := by field_simp; ring
    rw [hfrac]
    have hlin_gt : 1 < (1 - ((d - 1 : ℕ) : ℝ) * (δ / (R2 - 1))) * (1 + δ) := by
      have hdm : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
      have hdm_lt : ((d : ℝ) - 1) * δ < R2 - d := by
        have hmul : ((d : ℝ) - 1) * δ < d * δ :=
          mul_lt_mul_of_pos_right (by linarith) hδ_pos
        have hhalf : (d : ℝ) * δ = (R2 - d) / 2 := by dsimp [δ]; field_simp [hd_pos.ne']
        linarith [half_lt_self (sub_pos.mpr hR2)]
      have hnum : 0 < δ * ((R2 - d) - ((d : ℝ) - 1) * δ) := mul_pos hδ_pos (sub_pos.mpr hdm_lt)
      rw [hdm, ← sub_pos, show (1 - ((d : ℝ) - 1) * (δ / (R2 - 1))) * (1 + δ) - 1 =
          δ * ((R2 - d) - ((d : ℝ) - 1) * δ) / (R2 - 1) by field_simp; ring]
      exact div_pos hnum (sub_pos.mpr hR2_gt1)
    exact lt_of_lt_of_le hlin_gt (mul_le_mul_of_nonneg_right hbern (by positivity))
  have hpos : 0 < c ^ (d - 1) * a := mul_pos (pow_pos hc_pos _) (by linarith)
  nlinarith

private lemma rankOneStretch_norm_le_one_of_le {a c R2 s p : ℝ}
    (hR2_gt1 : 1 < R2) (ha1 : 1 < a) (haR : a ^ 2 < R2)
    (hc2 : c ^ 2 = (R2 - a ^ 2) / (R2 - 1)) (hs0 : 0 ≤ s) (hp : p ≤ 1 - s ^ 2)
    (hcut : a * s ≤ 1 / Real.sqrt R2) :
    c ^ 2 * p + (a * s) ^ 2 ≤ 1 := by
  have hrZ_sq : Real.sqrt R2 ^ 2 = R2 := Real.sq_sqrt (by linarith)
  have ha2_gt1 : 1 < a ^ 2 := by nlinarith
  have hc_le : c ^ 2 ≤ a ^ 2 := by
    rw [hc2, div_le_iff₀ (sub_pos.mpr hR2_gt1)]; nlinarith
  have hc_nn : 0 ≤ c ^ 2 := by rw [hc2]; exact div_nonneg (by linarith) (by linarith)
  have hs_bound : s ^ 2 ≤ 1 / (a ^ 2 * R2) := by
    have hsq : (a * s) ^ 2 ≤ (1 / Real.sqrt R2) ^ 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ a) hs0, hcut]
    have hpos_a2 : 0 < a ^ 2 := by positivity
    calc s ^ 2 = (a * s) ^ 2 / a ^ 2 := by field_simp [hpos_a2.ne']
      _ ≤ (1 / Real.sqrt R2) ^ 2 / a ^ 2 := div_le_div_of_nonneg_right hsq hpos_a2.le
      _ = 1 / (a ^ 2 * R2) := by rw [one_div, inv_pow, hrZ_sq]; field_simp
  calc c ^ 2 * p + (a * s) ^ 2
      ≤ c ^ 2 * (1 - s ^ 2) + a ^ 2 * s ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hp hc_nn]
    _ = c ^ 2 + (a ^ 2 - c ^ 2) * s ^ 2 := by ring
    _ ≤ c ^ 2 + (a ^ 2 - c ^ 2) * (1 / (a ^ 2 * R2)) := by
        linarith [mul_le_mul_of_nonneg_left hs_bound (sub_nonneg.mpr hc_le)]
    _ = 1 - (a ^ 2 - 1) ^ 2 / (a ^ 2 * (R2 - 1)) := by
        rw [hc2]; field_simp [show (0 : ℝ) < a ^ 2 by positivity,
          show R2 - 1 ≠ 0 by linarith]; ring
    _ ≤ 1 := by
        have hpos : 0 ≤ (a ^ 2 - 1) ^ 2 / (a ^ 2 * (R2 - 1)) :=
          div_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (by linarith))
        linarith

private lemma rankOneStretch_conv_quad_le {a c R2 s p : ℝ}
    (hR2_gt1 : 1 < R2) (haR : a ^ 2 < R2)
    (hc2 : c ^ 2 = (R2 - a ^ 2) / (R2 - 1)) (hp : p ≤ 1 - s ^ 2) :
    let rZ := Real.sqrt R2
    let θ := (rZ * (a * s) - 1) / (R2 - 1)
    c ^ 2 * p + (a * s - θ * rZ) ^ 2 ≤ (1 - θ) ^ 2 := by
  intro rZ θ
  have hrZ_sq : rZ ^ 2 = R2 := Real.sq_sqrt (by linarith)
  have hc_nn : 0 ≤ c ^ 2 := by rw [hc2]; exact div_nonneg (by linarith) (by linarith)
  have hθ_ident : (1 - θ) ^ 2 - (a * s - θ * rZ) ^ 2 = (rZ - a * s) ^ 2 / (R2 - 1) := by
    dsimp [θ]
    rw [← hrZ_sq]
    field_simp [show rZ ^ 2 - 1 ≠ 0 by linarith [hrZ_sq]]
    ring
  have hcs_ident : (R2 - a ^ 2) * (1 - s ^ 2) ≤ (rZ - a * s) ^ 2 := by
    have hid : (rZ - a * s) ^ 2 - (R2 - a ^ 2) * (1 - s ^ 2) = (rZ * s - a) ^ 2 := by
      nlinarith [hrZ_sq]
    linarith [sq_nonneg (rZ * s - a)]
  calc c ^ 2 * p + (a * s - θ * rZ) ^ 2
      ≤ c ^ 2 * (1 - s ^ 2) + (a * s - θ * rZ) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hp hc_nn]
    _ = (R2 - a ^ 2) * (1 - s ^ 2) / (R2 - 1) + (a * s - θ * rZ) ^ 2 := by rw [hc2]; ring
    _ ≤ (rZ - a * s) ^ 2 / (R2 - 1) + (a * s - θ * rZ) ^ 2 := by
        linarith [div_le_div_of_nonneg_right hcs_ident (sub_nonneg.mpr hR2_gt1.le)]
    _ = (1 - θ) ^ 2 := by linarith [hθ_ident]

private lemma rankOneStretch_mulVec_mem_conv {d : ℕ} {z u : Fin d → ℝ}
    {a c R2 : ℝ} (hR2_eq : z ⬝ᵥ z = R2) (hR2_gt1 : 1 < R2) (ha1 : 1 < a) (haR : a ^ 2 < R2)
    (hc2 : c ^ 2 = (R2 - a ^ 2) / (R2 - 1)) (hu : u ⬝ᵥ u ≤ 1) (hzu : 0 ≤ z ⬝ᵥ u) :
    let M : Matrix (Fin d) (Fin d) ℝ :=
      c • (1 : Matrix (Fin d) (Fin d) ℝ) + ((a - c) / R2) • vecMulVec z z
    (M *ᵥ u) ⬝ᵥ (M *ᵥ u) ≤ 1 ∨
      ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ v : Fin d → ℝ,
        v ⬝ᵥ v ≤ 1 ∧ M *ᵥ u = (1 - θ) • v + θ • z := by
  intro M
  set rZ := Real.sqrt R2
  have hrZ_pos : 0 < rZ := Real.sqrt_pos.mpr (by linarith)
  have hrZ_sq : rZ ^ 2 = R2 := Real.sq_sqrt (by linarith)
  have ha_lt_rZ : a < rZ := Real.lt_sqrt_of_sq_lt haR
  set s := (z ⬝ᵥ u) / rZ
  have hs0 : 0 ≤ s := div_nonneg hzu hrZ_pos.le
  set uPerp := u - (s / rZ) • z
  have huPerp_dot_z : uPerp ⬝ᵥ z = 0 := by
    simp only [uPerp, sub_dotProduct, smul_dotProduct, smul_eq_mul, s, dotProduct_comm z u,
      hR2_eq, ← hrZ_sq]
    field_simp [hrZ_pos.ne']
    ring
  have huPerp_sq : uPerp ⬝ᵥ uPerp + s ^ 2 = u ⬝ᵥ u := by
    calc uPerp ⬝ᵥ uPerp + s ^ 2
        = uPerp ⬝ᵥ uPerp + ((s / rZ) • z) ⬝ᵥ ((s / rZ) • z) := by
          simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hR2_eq, ← hrZ_sq]
          field_simp [hrZ_pos.ne']
      _ = (uPerp + (s / rZ) • z) ⬝ᵥ (uPerp + (s / rZ) • z) := by
          simp only [add_dotProduct, dotProduct_add, huPerp_dot_z, dotProduct_comm z uPerp,
            smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_zero, add_zero, zero_add]
      _ = u ⬝ᵥ u := by simp only [uPerp, sub_add_cancel]
  have hs_le1 : s ^ 2 ≤ 1 := by
    linarith [show 0 ≤ uPerp ⬝ᵥ uPerp by
      simpa only [star_trivial] using dotProduct_self_star_nonneg uPerp]
  have hs1 : s ≤ 1 := by nlinarith
  have hMu : M *ᵥ u = c • uPerp + ((a * s) / rZ) • z := by
    simp only [M, add_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      uPerp, smul_sub, smul_smul, s]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hrZ_sq]
    field_simp [hrZ_pos.ne']
    ring
  by_cases hcut : a * s ≤ 1 / rZ
  · left
    have hMu_sq : (M *ᵥ u) ⬝ᵥ (M *ᵥ u) = c ^ 2 * (uPerp ⬝ᵥ uPerp) + (a * s) ^ 2 := by
      rw [hMu]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, huPerp_dot_z, dotProduct_comm z uPerp, hR2_eq, ← hrZ_sq]
      field_simp [hrZ_pos.ne']
      ring
    rw [hMu_sq]
    exact rankOneStretch_norm_le_one_of_le hR2_gt1 ha1 haR hc2 hs0 (by linarith) hcut
  · right
    push Not at hcut
    set θ : ℝ := (rZ * (a * s) - 1) / (R2 - 1)
    have hθ0 : 0 ≤ θ := div_nonneg (by
      have h1 : 1 < a * s * rZ := (div_lt_iff₀ hrZ_pos).mp hcut
      linarith) (sub_nonneg.mpr hR2_gt1.le)
    have hθ1 : θ < 1 := (div_lt_one (sub_pos.mpr hR2_gt1)).mpr (by
      have h2 : a * s < rZ := by nlinarith
      nlinarith [hrZ_sq])
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
    refine ⟨θ, ⟨hθ0, hθ1⟩, (1 - θ)⁻¹ • (M *ᵥ u - θ • z), ?_, ?_⟩
    · have hdiff_sq : (M *ᵥ u - θ • z) ⬝ᵥ (M *ᵥ u - θ • z) =
          c ^ 2 * (uPerp ⬝ᵥ uPerp) + (a * s - θ * rZ) ^ 2 := by
        rw [hMu]
        simp only [add_sub_assoc, ← sub_smul, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, huPerp_dot_z, dotProduct_comm z uPerp,
          hR2_eq, ← hrZ_sq]
        field_simp [hrZ_pos.ne']
        ring
      have hsub_le : (M *ᵥ u - θ • z) ⬝ᵥ (M *ᵥ u - θ • z) ≤ (1 - θ) ^ 2 := by
        rw [hdiff_sq]
        exact rankOneStretch_conv_quad_le hR2_gt1 haR hc2 (by linarith)
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      calc (1 - θ)⁻¹ * ((1 - θ)⁻¹ * ((M *ᵥ u - θ • z) ⬝ᵥ (M *ᵥ u - θ • z)))
          ≤ (1 - θ)⁻¹ * ((1 - θ)⁻¹ * (1 - θ) ^ 2) := by gcongr
        _ = 1 := by field_simp [h1θ_pos.ne']
    · rw [smul_smul, mul_inv_cancel₀ h1θ_pos.ne', one_smul, sub_add_cancel]

private lemma stretch_mem_admissible {K : Set (Fin d → ℝ)}
    (hK_conv : Convex ℝ K) (hK_symm : ∀ y ∈ K, -y ∈ K)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB_mem : B ∈ admissibleLinearMaps K) (hB_unit : IsUnit B.det)
    {x : Fin d → ℝ} (hxK : x ∈ K) (hd : 1 ≤ d)
    (hgt : (d : ℝ) < (B⁻¹ *ᵥ x) ⬝ᵥ (B⁻¹ *ᵥ x)) :
    let z := B⁻¹ *ᵥ x
    let R2 := z ⬝ᵥ z
    let δ := (R2 - d) / (2 * d)
    let a := Real.sqrt (1 + δ)
    let c := Real.sqrt ((R2 - a ^ 2) / (R2 - 1))
    let M : Matrix (Fin d) (Fin d) ℝ :=
      c • (1 : Matrix (Fin d) (Fin d) ℝ) + ((a - c) / R2) • vecMulVec z z
    B * M ∈ admissibleLinearMaps K := by
  intro z R2 δ a c M u hu
  obtain ⟨hR2_gt1, -, -, -, ha1, haR, hc2, -⟩ := rankOneStretch_params hd hgt
  have hBz : B *ᵥ z = x := by
    simp only [z, mulVec_mulVec, mul_nonsing_inv _ hB_unit, one_mulVec]
  have hhalf : ∀ u' : Fin d → ℝ, u' ⬝ᵥ u' ≤ 1 → 0 ≤ z ⬝ᵥ u' → B *ᵥ (M *ᵥ u') ∈ K := by
    intro u' hu' hzu'
    rcases rankOneStretch_mulVec_mem_conv rfl hR2_gt1 ha1 haR hc2 hu' hzu' with hball |
      ⟨θ, hθ, v, hv, hcomb⟩
    · exact hB_mem _ hball
    · rw [hcomb, mulVec_add, mulVec_smul, mulVec_smul, hBz]
      exact hK_conv (hB_mem v hv) hxK (sub_nonneg.mpr hθ.2.le) hθ.1 (by ring)
  rw [← mulVec_mulVec]
  by_cases hzu : 0 ≤ z ⬝ᵥ u
  · exact hhalf u hu hzu
  · have hneg := hhalf (-u) (by simpa only [neg_dotProduct, dotProduct_neg, neg_neg] using hu)
      (by rw [dotProduct_neg]; linarith)
    have hEq : B *ᵥ (M *ᵥ u) = -(B *ᵥ (M *ᵥ (-u))) := by
      rw [mulVec_neg, mulVec_neg, neg_neg]
    rw [hEq]
    exact hK_symm _ hneg

/-- **Loewner–John maximum-volume ellipsoid theorem (symmetric body)**: for any closed, convex,
centrally symmetric set `K ⊆ ℝᵈ` containing a ball `B(0, r)` (`0 < r`) and contained in a ball
`B(0, R₀)`, there exists a positive definite matrix `A : Matrix (Fin d) (Fin d) ℝ` such that
`ellipsoid A 0 ⊆ K`, `ellipsoid A 0` has maximum Lebesgue volume among all positive definite
origin-centered ellipsoids contained in `K`, and `K ⊆ √d • ellipsoid A 0`, expressed equivalently
as `x ⬝ᵥ (A⁻¹ *ᵥ x) ≤ d` for every `x ∈ K` [GrotschelLovaszSchrijver1988]. -/
theorem exists_johnEllipsoid_symm {K : Set (Fin d → ℝ)}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    {r R₀ : ℝ} (hr : 0 < r) (hK_ball : ∀ u : Fin d → ℝ, u ⬝ᵥ u ≤ 1 → r • u ∈ K)
    (hK_bdd : ∀ x ∈ K, x ⬝ᵥ x ≤ R₀ ^ 2) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ,
      A.PosDef ∧
      ellipsoid A 0 ⊆ K ∧
      (∀ B : Matrix (Fin d) (Fin d) ℝ, B.PosDef → ellipsoid B 0 ⊆ K →
        volume (ellipsoid B 0) ≤ volume (ellipsoid A 0) ∧ B.det ≤ A.det) ∧
      (∀ x ∈ K, x ⬝ᵥ (A⁻¹ *ᵥ x) ≤ d) := by
  obtain ⟨B, hB_mem, hB_det, hB_max⟩ :=
    exists_maxDet_admissibleLinearMap hK_closed hr hK_ball hK_bdd
  have hB_unit : IsUnit B.det := hB_det.ne'.isUnit
  set A : Matrix (Fin d) (Fin d) ℝ := B * Bᵀ
  have hA_pd : A.PosDef := posDef_mul_transpose_of_isUnit hB_unit
  have hA_sub : ellipsoid A 0 ⊆ K := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := (mem_ellipsoid_mul_transpose_iff hB_unit x).mp hx
    exact hB_mem u hu
  have hA_det : A.det = B.det ^ 2 := by
    simp only [A, det_mul, det_transpose, sq]
  refine ⟨A, hA_pd, hA_sub, ?_, ?_⟩
  · intro C hC_pd hC_sub
    set S := CFC.sqrt C
    have hS_pd : S.PosDef := cfc_sqrt_posDef hC_pd
    have hS_mem : S ∈ admissibleLinearMaps K := fun u hu => by
      have hS_unit : IsUnit S.det := hS_pd.det_pos.ne'.isUnit
      have hSS : S * Sᵀ = C := by
        rw [hS_pd.isHermitian.isSymm.eq]
        exact CFC.sqrt_mul_sqrt_self C hC_pd.posSemidef.nonneg
      refine hC_sub ?_
      rw [← hSS]
      exact (mem_ellipsoid_mul_transpose_iff hS_unit (S *ᵥ u)).mpr ⟨u, hu, rfl⟩
    have hS_det_le : S.det ≤ B.det := hB_max S hS_mem
    have hS_det_sq : C.det = S.det ^ 2 := by
      have hSdet : S.det = Real.sqrt C.det := by simpa using hC_pd.posSemidef.det_sqrt
      rw [hSdet, Real.sq_sqrt hC_pd.det_pos.le]
    have hC_det_le : C.det ≤ A.det := by
      rw [hS_det_sq, hA_det]
      exact sq_le_sq.mpr (by rw [abs_of_pos hS_pd.det_pos, abs_of_pos hB_det]; exact hS_det_le)
    refine ⟨?_, hC_det_le⟩
    rw [volume_ellipsoid hC_pd, volume_ellipsoid hA_pd]
    gcongr
  · intro x hx
    have hdot_eq : x ⬝ᵥ (A⁻¹ *ᵥ x) = (B⁻¹ *ᵥ x) ⬝ᵥ (B⁻¹ *ᵥ x) := by
      rw [inv_mul_transpose_eq hB_unit, ← mulVec_mulVec, dotProduct_transpose_mulVec,
        dotProduct_comm]
    rw [hdot_eq]
    by_contra! hgt
    have hd : 1 ≤ d := by
      by_contra! hd0
      have hd_zero : d = 0 := by omega
      subst hd_zero
      have hz0 : ((B⁻¹ *ᵥ x) ⬝ᵥ (B⁻¹ *ᵥ x)) = 0 := by
        simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty]
      linarith
    set z := B⁻¹ *ᵥ x
    set R2 := z ⬝ᵥ z
    set δ := (R2 - d) / (2 * d)
    set a := Real.sqrt (1 + δ)
    set c := Real.sqrt ((R2 - a ^ 2) / (R2 - 1))
    set M := c • (1 : Matrix (Fin d) (Fin d) ℝ) + ((a - c) / R2) • vecMulVec z z
    have hBM_mem : B * M ∈ admissibleLinearMaps K :=
      stretch_mem_admissible hK_conv hK_symm hB_mem hB_unit hx hd hgt
    have hM_gt : 1 < M.det := rankOneStretch_det_gt_one hd hgt
    have hBM_gt : B.det < (B * M).det := by
      rw [det_mul]; exact lt_mul_of_one_lt_right hB_det hM_gt
    exact hBM_gt.not_ge (hB_max (B * M) hBM_mem)

private lemma eq_one_of_posDef_det_one_and_mid_det_le {X : Matrix (Fin d) (Fin d) ℝ}
    (hX_pd : X.PosDef) (hX_det : X.det = 1) (hmid_det_le : ((1 / 2 : ℝ) • (1 + X)).det ≤ 1) :
    X = 1 := by
  let U : Matrix (Fin d) (Fin d) ℝ := ↑hX_pd.isHermitian.eigenvectorUnitary
  let lam : Fin d → ℝ := hX_pd.isHermitian.eigenvalues
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hX_pd.isHermitian.eigenvectorUnitary
  have hU_det : U.det * (star U).det = 1 := by rw [← det_mul, hU_mul, det_one]
  have hspec : X = U * diagonal lam * star U := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Function.id_comp] using hX_pd.isHermitian.spectral_theorem
  have hmid_spec : (1 / 2 : ℝ) • (1 + X) = U * diagonal (fun i => (1 + lam i) / 2) * star U := by
    have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) = U * diagonal (fun _ => 1) * star U := by
      simp only [diagonal_one, Matrix.mul_one, hU_mul]
    have hdiag_mid : (1 / 2 : ℝ) • (diagonal (fun _ : Fin d => (1 : ℝ)) + diagonal lam) =
        diagonal (fun i => (1 + lam i) / 2) := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, diagonal_apply, smul_eq_mul]
      split_ifs <;> ring
    calc (1 / 2 : ℝ) • (1 + X)
        = (1 / 2 : ℝ) • (U * diagonal (fun _ => 1) * star U + U * diagonal lam * star U) := by
          rw [← h1, ← hspec]
      _ = U * ((1 / 2 : ℝ) • (diagonal (fun _ => 1) + diagonal lam)) * star U := by
          rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.smul_mul, ← Matrix.mul_smul]
      _ = U * diagonal (fun i => (1 + lam i) / 2) * star U := by rw [hdiag_mid]
  have hmid_le : ∏ i : Fin d, (1 + lam i) / 2 ≤ 1 := by
    have hdet : ((1 / 2 : ℝ) • (1 + X)).det = ∏ i : Fin d, (1 + lam i) / 2 := by
      rw [hmid_spec, det_mul, det_mul, mul_right_comm, hU_det, one_mul, det_diagonal]
    linarith
  have hlam_pos : ∀ i, 0 < lam i := hX_pd.eigenvalues_pos
  have hsqrt_le : ∀ i, Real.sqrt (lam i) ≤ (1 + lam i) / 2 := fun i => by
    have hsq : 0 ≤ (1 - Real.sqrt (lam i)) ^ 2 := sq_nonneg _
    have hrt : Real.sqrt (lam i) ^ 2 = lam i := Real.sq_sqrt (hlam_pos i).le
    linarith
  have hprod_sqrt : ∏ i : Fin d, Real.sqrt (lam i) = 1 := by
    rw [← Real.sqrt_prod _ (fun i _ => (hlam_pos i).le)]
    have hprod_lam : ∏ i : Fin d, lam i = 1 := by
      have := hX_det
      rw [hspec, det_mul, det_mul, mul_right_comm, hU_det, one_mul, det_diagonal] at this
      exact this
    rw [hprod_lam, Real.sqrt_one]
  have hlam_eq : ∀ i, lam i = 1 := fun i => by
    by_contra hne
    have hlt : Real.sqrt (lam i) < (1 + lam i) / 2 := by
      have hrt : Real.sqrt (lam i) ^ 2 = lam i := Real.sq_sqrt (hlam_pos i).le
      have hne1 : Real.sqrt (lam i) ≠ 1 := fun h => hne (by rw [← hrt, h, one_pow])
      have hsq : 0 < (1 - Real.sqrt (lam i)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne1.symm)
      linarith
    have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase i, Real.sqrt (lam j) :=
      Finset.prod_pos fun j _ => Real.sqrt_pos.mpr (hlam_pos j)
    have hrest_le : ∏ j ∈ Finset.univ.erase i, Real.sqrt (lam j) ≤
        ∏ j ∈ Finset.univ.erase i, (1 + lam j) / 2 := by
      gcongr with j _
      exact hsqrt_le j
    have hprod_lt : ∏ j : Fin d, Real.sqrt (lam j) < ∏ j : Fin d, (1 + lam j) / 2 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      calc Real.sqrt (lam i) * ∏ j ∈ Finset.univ.erase i, Real.sqrt (lam j)
          < ((1 + lam i) / 2) * ∏ j ∈ Finset.univ.erase i, Real.sqrt (lam j) :=
            mul_lt_mul_of_pos_right hlt hrest_pos
        _ ≤ ((1 + lam i) / 2) * ∏ j ∈ Finset.univ.erase i, (1 + lam j) / 2 :=
            mul_le_mul_of_nonneg_left hrest_le (by linarith [Real.sqrt_nonneg (lam i)])
    linarith
  rw [hspec, show lam = fun _ => 1 from funext hlam_eq, diagonal_one, Matrix.mul_one, hU_mul]

private lemma eq_of_posDef_det_eq_and_mid_det_le {B₁ B₂ : Matrix (Fin d) (Fin d) ℝ}
    (hB₁_pd : B₁.PosDef) (hB₂_pd : B₂.PosDef) (hB_det_eq : B₁.det = B₂.det)
    (hM_det_le : ((1 / 2 : ℝ) • (B₁ + B₂)).det ≤ B₁.det) : B₁ = B₂ := by
  set S := CFC.sqrt B₁
  have hS_pd : S.PosDef := cfc_sqrt_posDef hB₁_pd
  have hS_sq : S * S = B₁ := CFC.sqrt_mul_sqrt_self B₁ hB₁_pd.posSemidef.nonneg
  have hS_unit : IsUnit S.det := hS_pd.det_pos.ne'.isUnit
  have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := by
    rw [transpose_nonsing_inv, hS_pd.isHermitian.isSymm.eq]
  set X : Matrix (Fin d) (Fin d) ℝ := S⁻¹ * B₂ * S⁻¹
  have hSinv_inj : Function.Injective S⁻¹.mulVec := fun u v h => by
    have := congrArg (S *ᵥ ·) h
    simpa only [mulVec_mulVec, mul_nonsing_inv _ hS_unit, one_mulVec] using this
  have hX_pd : X.PosDef := by
    have h1 : X = (S⁻¹)ᴴ * B₂ * S⁻¹ := by
      rw [conjTranspose_eq_transpose_of_trivial, hSinv_symm]
    rw [h1]
    exact hB₂_pd.conjTranspose_mul_mul_same hSinv_inj
  have hX_det : X.det = 1 := by
    rw [det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv',
      show S.det⁻¹ * B₂.det * S.det⁻¹ = B₂.det / (S.det * S.det) by ring,
      ← det_mul, hS_sq, ← hB_det_eq, div_self hB₁_pd.det_pos.ne']
  have hconj_M : S⁻¹ * ((1 / 2 : ℝ) • (B₁ + B₂)) * S⁻¹ = (1 / 2 : ℝ) • (1 + X) := by
    have hB₁_eq : S⁻¹ * B₁ * S⁻¹ = 1 := by
      rw [← hS_sq, show S⁻¹ * (S * S) * S⁻¹ = (S⁻¹ * S) * (S * S⁻¹) by
        simp only [Matrix.mul_assoc], nonsing_inv_mul _ hS_unit, mul_nonsing_inv _ hS_unit,
        Matrix.one_mul]
    calc S⁻¹ * ((1 / 2 : ℝ) • (B₁ + B₂)) * S⁻¹
        = (1 / 2 : ℝ) • (S⁻¹ * B₁ * S⁻¹ + S⁻¹ * B₂ * S⁻¹) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
      _ = (1 / 2 : ℝ) • (1 + X) := by rw [hB₁_eq]
  have hmid_le : ((1 / 2 : ℝ) • (1 + X)).det ≤ 1 := by
    rw [← hconj_M, det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv',
      show S.det⁻¹ * ((1 / 2 : ℝ) • (B₁ + B₂)).det * S.det⁻¹ =
        ((1 / 2 : ℝ) • (B₁ + B₂)).det / (S.det * S.det) by ring, ← det_mul, hS_sq]
    exact (div_le_one hB₁_pd.det_pos).mpr hM_det_le
  have hX_one : X = 1 := eq_one_of_posDef_det_one_and_mid_det_le hX_pd hX_det hmid_le
  have h2 : S * X * S = B₂ := by
    rw [show S * X * S = (S * S⁻¹) * B₂ * (S⁻¹ * S) by simp only [X, Matrix.mul_assoc],
      mul_nonsing_inv _ hS_unit, nonsing_inv_mul _ hS_unit, Matrix.one_mul, Matrix.mul_one]
  rw [← hS_sq, ← h2, hX_one, Matrix.mul_one]

/-- Uniqueness of the maximum-volume origin-centered ellipsoid in a convex body `K`: any two
positive definite matrices `A₁, A₂` whose ellipsoids lie in `K` and achieve equal maximal
determinant must coincide (`A₁ = A₂`). -/
theorem johnEllipsoid_unique {K : Set (Fin d → ℝ)} (hK_conv : Convex ℝ K)
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℝ} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    (hsub₁ : ellipsoid A₁ 0 ⊆ K) (hsub₂ : ellipsoid A₂ 0 ⊆ K)
    (hmax : ∀ B : Matrix (Fin d) (Fin d) ℝ, B.PosDef → ellipsoid B 0 ⊆ K →
      B.det ≤ A₁.det)
    (heq : A₂.det = A₁.det) : A₁ = A₂ := by
  set B₁ := CFC.sqrt A₁
  set B₂ := CFC.sqrt A₂
  have hB₁_pd : B₁.PosDef := cfc_sqrt_posDef hA₁
  have hB₂_pd : B₂.PosDef := cfc_sqrt_posDef hA₂
  have hB₁_sq : B₁ * B₁ = A₁ := CFC.sqrt_mul_sqrt_self A₁ hA₁.posSemidef.nonneg
  have hB₂_sq : B₂ * B₂ = A₂ := CFC.sqrt_mul_sqrt_self A₂ hA₂.posSemidef.nonneg
  have hB₁_det : B₁.det = Real.sqrt A₁.det := by simpa using hA₁.posSemidef.det_sqrt
  have hB₂_det : B₂.det = Real.sqrt A₂.det := by simpa using hA₂.posSemidef.det_sqrt
  have hB_det_eq : B₁.det = B₂.det := by rw [hB₁_det, hB₂_det, heq]
  set M : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • (B₁ + B₂)
  have hM_pd : M.PosDef := (hB₁_pd.add hB₂_pd).smul (by norm_num)
  have hM_sub : ellipsoid (M * M) 0 ⊆ K := fun x hx => by
    have hM_symm : M * Mᵀ = M * M := by rw [hM_pd.isHermitian.isSymm.eq]
    have hM_unit : IsUnit M.det := hM_pd.det_pos.ne'.isUnit
    rw [← hM_symm] at hx
    obtain ⟨u, hu, rfl⟩ := (mem_ellipsoid_mul_transpose_iff hM_unit x).mp hx
    have h1 : B₁ *ᵥ u ∈ K := by
      refine hsub₁ ?_
      have hB₁_symm : B₁ * B₁ᵀ = A₁ := by rw [hB₁_pd.isHermitian.isSymm.eq, hB₁_sq]
      rw [← hB₁_symm]
      exact (mem_ellipsoid_mul_transpose_iff hB₁_pd.det_pos.ne'.isUnit (B₁ *ᵥ u)).mpr ⟨u, hu, rfl⟩
    have h2 : B₂ *ᵥ u ∈ K := by
      refine hsub₂ ?_
      have hB₂_symm : B₂ * B₂ᵀ = A₂ := by rw [hB₂_pd.isHermitian.isSymm.eq, hB₂_sq]
      rw [← hB₂_symm]
      exact (mem_ellipsoid_mul_transpose_iff hB₂_pd.det_pos.ne'.isUnit (B₂ *ᵥ u)).mpr ⟨u, hu, rfl⟩
    simpa only [M, smul_mulVec, add_mulVec, smul_add] using
      hK_conv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hM_det_le : M.det ≤ B₁.det := by
    have hMM_le := hmax (M * M) (by
      simpa only [hM_pd.isHermitian.isSymm.eq] using
        posDef_mul_transpose_of_isUnit hM_pd.det_pos.ne'.isUnit) hM_sub
    rw [det_mul, ← hB₁_sq, det_mul, ← sq, ← sq] at hMM_le
    nlinarith [hM_pd.det_pos, hB₁_pd.det_pos]
  have hB_eq : B₁ = B₂ := eq_of_posDef_det_eq_and_mid_det_le hB₁_pd hB₂_pd hB_det_eq hM_det_le
  rw [← hB₁_sq, ← hB₂_sq, hB_eq]

end LoewnerJohn

section TraceLeverage

variable {X ι : Type*} [Fintype X]

/-- Weighted feature Gram matrix `∑ x, μ x • φ(x) φ(x)ᵀ` over a finite coordinate type `ι`. -/
@[expose] noncomputable def gramMatrix (φ : X → ι → ℝ) (μ : X → ℝ) : Matrix ι ι ℝ :=
  ∑ x : X, μ x • vecMulVec (φ x) (φ x)

/-- Unweighted leverage score `φ(x)ᵀ G(μ)⁻¹ φ(x)` at `x : X`. -/
@[expose] noncomputable def leverageScore [Fintype ι] [DecidableEq ι]
    (φ : X → ι → ℝ) (μ : X → ℝ) (x : X) : ℝ :=
  φ x ⬝ᵥ ((gramMatrix φ μ)⁻¹ *ᵥ φ x)

theorem gramMatrix_apply (φ : X → ι → ℝ) (μ : X → ℝ) (i j : ι) :
    gramMatrix φ μ i j = ∑ x : X, μ x * φ x i * φ x j := by
  simp only [gramMatrix, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    mul_assoc]

theorem gramMatrix_isHermitian (φ : X → ι → ℝ) (μ : X → ℝ) :
    (gramMatrix φ μ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, gramMatrix_apply]
  exact sum_congr rfl fun x _ => by ring

theorem gramMatrix_posSemidef (φ : X → ι → ℝ) {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) :
    (gramMatrix φ μ).PosSemidef := by
  refine posSemidef_sum Finset.univ fun x _ => ?_
  simpa using (posSemidef_vecMulVec_self_star (φ x)).smul (hμ x)

theorem gramMatrix_posDef_of_spanning [Fintype ι] (φ : X → ι → ℝ) {μ : X → ℝ} (hμ : ∀ x, 0 < μ x)
    (hspan : ∀ v : ι → ℝ, (∀ x, φ x ⬝ᵥ v = 0) → v = 0) :
    (gramMatrix φ μ).PosDef :=
  posDef_sum_smul_vecMulVec Finset.univ μ (fun x _ => hμ x) φ fun v hv =>
    hspan v fun x => hv x (Finset.mem_univ x)

theorem dotProduct_gramMatrix_mulVec [Fintype ι] (φ : X → ι → ℝ) (μ : X → ℝ) (c : ι → ℝ) :
    c ⬝ᵥ (gramMatrix φ μ *ᵥ c) = ∑ x : X, μ x * (c ⬝ᵥ φ x) ^ 2 := by
  rw [gramMatrix, dotProduct_sum_smul_vecMulVec_mulVec]
  exact sum_congr rfl fun x _ => by rw [dotProduct_comm (φ x) c]; ring

theorem leverageScore_nonneg [Fintype ι] [DecidableEq ι] {φ : X → ι → ℝ} {μ : X → ℝ}
    (hG : (gramMatrix φ μ).PosDef) (x : X) : 0 ≤ leverageScore φ μ x := by
  simpa only [leverageScore, star_trivial] using hG.inv.posSemidef.dotProduct_mulVec_nonneg (φ x)

/-- **Pointwise leverage inequality**: for every vector `c : ι → ℝ` and point `x : X`,
`(c ⬝ᵥ φ x) ^ 2 ≤ leverageScore φ μ x * (c ⬝ᵥ (gramMatrix φ μ *ᵥ c))`. -/
theorem sq_dotProduct_le_leverageScore_mul [Fintype ι] [DecidableEq ι] {φ : X → ι → ℝ} {μ : X → ℝ}
    (hG : (gramMatrix φ μ).PosDef) (c : ι → ℝ) (x : X) :
    (c ⬝ᵥ φ x) ^ 2 ≤ leverageScore φ μ x * (c ⬝ᵥ (gramMatrix φ μ *ᵥ c)) := by
  have hcs := hG.inv.star_dotProduct_mulVec_mul_le (gramMatrix φ μ *ᵥ c) (φ x)
  have hunit : IsUnit (gramMatrix φ μ).det := hG.det_pos.ne'.isUnit
  have hGG : (gramMatrix φ μ) * (gramMatrix φ μ)⁻¹ = 1 :=
    mul_nonsing_inv _ hunit
  have hinvG : (gramMatrix φ μ)⁻¹ * gramMatrix φ μ = 1 :=
    nonsing_inv_mul _ hunit
  have h1 : (gramMatrix φ μ *ᵥ c) ⬝ᵥ ((gramMatrix φ μ)⁻¹ *ᵥ φ x) = c ⬝ᵥ φ x := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, hG.isHermitian.isSymm.eq, mulVec_mulVec,
      hGG, one_mulVec]
  have h2 : (gramMatrix φ μ *ᵥ c) ⬝ᵥ ((gramMatrix φ μ)⁻¹ *ᵥ (gramMatrix φ μ *ᵥ c)) =
      c ⬝ᵥ (gramMatrix φ μ *ᵥ c) := by
    rw [mulVec_mulVec, hinvG, one_mulVec, dotProduct_comm]
  simp only [star_trivial, h1, h2] at hcs
  rw [sq]
  exact hcs.trans_eq (mul_comm _ _)

/-- **Exact trace-leverage identity**: whenever `gramMatrix φ μ` is invertible, the `μ`-weighted
sum of leverage scores equals `Fintype.card ι`. -/
theorem sum_mul_leverageScore_eq_card [Fintype ι] [DecidableEq ι] {φ : X → ι → ℝ} {μ : X → ℝ}
    (hG : IsUnit (gramMatrix φ μ).det) :
    ∑ x : X, μ x * leverageScore φ μ x = Fintype.card ι := by
  have hterm : ∀ x : X, μ x * leverageScore φ μ x =
      (μ x • (vecMulVec (φ x) (φ x) * (gramMatrix φ μ)⁻¹)).trace := fun x => by
    rw [trace_smul, smul_eq_mul]
    congr 1
    simp only [leverageScore, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply,
      dotProduct, mulVec]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  calc
    ∑ x : X, μ x * leverageScore φ μ x
      = (∑ x : X, μ x • (vecMulVec (φ x) (φ x) * (gramMatrix φ μ)⁻¹)).trace := by
        simp only [hterm, trace_sum]
    _ = ((gramMatrix φ μ) * (gramMatrix φ μ)⁻¹).trace := by
        simp only [gramMatrix, Matrix.sum_mul, Matrix.smul_mul]
    _ = (1 : Matrix ι ι ℝ).trace := by rw [mul_nonsing_inv _ hG]
    _ = Fintype.card ι := by simp only [trace_one]

/-- **Trace-leverage Markov tail bound**: for any nonnegative weight function `μ` with positive
definite Gram matrix and threshold `t > 0`, the total `μ`-mass on `{x | t ≤ leverageScore φ μ x}`
is at most `Fintype.card ι / t`. -/
theorem sum_filter_ge_le_div_of_leverageScore [Fintype ι] [DecidableEq ι] {φ : X → ι → ℝ}
    {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hG : (gramMatrix φ μ).PosDef) {t : ℝ} (ht : 0 < t) :
    ∑ x ∈ Finset.univ.filter (fun x => t ≤ leverageScore φ μ x), μ x ≤
      (Fintype.card ι : ℝ) / t := by
  classical
  have htr := sum_mul_leverageScore_eq_card hG.det_pos.ne'.isUnit
  have hle : t * ∑ x ∈ Finset.univ.filter (fun x => t ≤ leverageScore φ μ x), μ x ≤
      Fintype.card ι := by
    calc
      t * ∑ x ∈ Finset.univ.filter (fun x => t ≤ leverageScore φ μ x), μ x
        = ∑ x ∈ Finset.univ.filter (fun x => t ≤ leverageScore φ μ x), μ x * t := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => t ≤ leverageScore φ μ x),
            μ x * leverageScore φ μ x := by
          refine sum_le_sum fun x hx => ?_
          exact mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 (hμ x)
      _ ≤ ∑ x : X, μ x * leverageScore φ μ x := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => ?_
          exact mul_nonneg (hμ x) (leverageScore_nonneg hG x)
      _ = Fintype.card ι := htr
  exact (le_div_iff₀ ht).mpr (by linarith)

end TraceLeverage

section JohnWeights

private lemma hasDerivAt_det_one_add_smul {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun t : ℝ => ((1 : Matrix (Fin d) (Fin d) ℝ) + t • M).det) M.trace 0 := by
  have hdet_eq : ∀ t : ℝ, ((1 : Matrix (Fin d) (Fin d) ℝ) + t • M).det =
      ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) *
        ∏ i : Fin d, ((if σ i = i then (1 : ℝ) else 0) + t * M (σ i) i) := fun t => by
    simp only [det_apply, Units.smul_def, zsmul_eq_mul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
  simp_rw [hdet_eq]
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      HasDerivAt (fun t : ℝ => (Equiv.Perm.sign σ : ℝ) *
        ∏ i : Fin d, ((if σ i = i then (1 : ℝ) else 0) + t * M (σ i) i))
        (if σ = 1 then M.trace else 0) 0 := by
    intro σ
    have hfac : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        HasDerivAt (fun t : ℝ => (if σ i = i then (1 : ℝ) else 0) + t * M (σ i) i)
          (M (σ i) i) 0 := fun i _ => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (M (σ i) i)).const_add
        (if σ i = i then (1 : ℝ) else 0)
    have hprod := (HasDerivAt.fun_finsetProd hfac).const_mul (Equiv.Perm.sign σ : ℝ)
    convert hprod using 1
    by_cases hσ : σ = 1
    · subst hσ
      simp only [ite_true, map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply,
        zero_mul, add_zero, smul_eq_mul, Finset.prod_const_one, Matrix.trace, Matrix.diag]
    · simp only [hσ, ite_false]
      obtain ⟨a, ha⟩ : ∃ a : Fin d, σ a ≠ a := by
        by_contra! hall
        exact hσ (Equiv.Perm.ext hall)
      have hzero : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          (∏ j ∈ Finset.univ.erase i,
            ((if σ j = j then (1 : ℝ) else 0) + 0 * M (σ j) j)) = 0 := by
        intro i _
        have hj : ∃ j ∈ Finset.univ.erase i, σ j ≠ j := by
          by_cases hia : a = i
          · subst hia
            exact ⟨σ a, mem_erase.mpr ⟨ha, Finset.mem_univ _⟩, fun h => ha (σ.injective h)⟩
          · exact ⟨a, mem_erase.mpr ⟨hia, Finset.mem_univ _⟩, ha⟩
        obtain ⟨j, hj_mem, hj_ne⟩ := hj
        refine prod_eq_zero hj_mem ?_
        simp only [hj_ne, ite_false, zero_mul, add_zero]
      simp only [smul_eq_mul]
      rw [sum_congr rfl fun i hi => by rw [hzero i hi, zero_mul], sum_const_zero, mul_zero]
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin d))))
    fun σ _ => hterm σ
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hsum

private lemma hasDerivAt_det_add_smul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A.det) (H : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun t : ℝ => (A + t • H).det) (A.det * (A⁻¹ * H).trace) 0 := by
  have hEq : (fun t : ℝ => (A + t • H).det) =
      fun t : ℝ => A.det * ((1 : Matrix (Fin d) (Fin d) ℝ) + t • (A⁻¹ * H)).det := by
    ext t
    rw [← det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hA, Matrix.one_mul]
  rw [hEq]
  exact (hasDerivAt_det_one_add_smul (A⁻¹ * H)).const_mul A.det

private lemma posDef_quad_lower_bound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    ∃ m > 0, ∀ v : Fin d → ℝ, m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, one_pos, fun v => by simp [dotProduct]⟩
  · let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let U : Matrix (Fin d) (Fin d) ℝ := ↑hA.isHermitian.eigenvectorUnitary
    let lam : Fin d → ℝ := hA.isHermitian.eigenvalues
    have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
    have hU_trans : (star U)ᵀ = U := by
      ext i j; simp only [transpose_apply, star_eq_conjTranspose, conjTranspose_apply, star_trivial]
    have hspec : A = U * diagonal lam * star U := by
      simpa only [U, lam, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
        Function.id_comp] using hA.isHermitian.spectral_theorem
    set m := Finset.univ.inf' Finset.univ_nonempty lam
    have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ =>
      hA.eigenvalues_pos i
    refine ⟨m, hm_pos, fun v => ?_⟩
    set y := star U *ᵥ v
    have hvy : v ⬝ᵥ (A *ᵥ v) = ∑ k, lam k * (y k) ^ 2 := by
      calc
        v ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (U *ᵥ (diagonal lam *ᵥ y)) := by
          rw [hspec, Matrix.mul_assoc]; simp only [y, mulVec_mulVec]
        _ = y ⬝ᵥ (diagonal lam *ᵥ y) := by
          rw [dotProduct_mulVec, ← hU_trans, vecMul_transpose]
        _ = ∑ k, lam k * (y k) ^ 2 := by
          simp only [dotProduct, mulVec_diagonal]; exact sum_congr rfl fun _ _ => by ring
    have hy_sq : ∑ k, (y k) ^ 2 = v ⬝ᵥ v := by
      calc
        ∑ k, (y k) ^ 2 = y ⬝ᵥ y := by simp only [dotProduct, sq]
        _ = v ⬝ᵥ (U *ᵥ (star U *ᵥ v)) := by
          simp only [y]; rw [← vecMul_transpose, hU_trans, ← dotProduct_mulVec]
        _ = v ⬝ᵥ v := by rw [mulVec_mulVec, hU_mul, one_mulVec]
    rw [hvy, ← hy_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ k)) (sq_nonneg _)

private lemma posDef_add_smul_eventually {d : ℕ} {A H : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hH : Hᵀ = H) :
    ∀ᶠ t in nhds (0 : ℝ), (A + t • H).PosDef := by
  obtain ⟨m, hm_pos, hm_lb⟩ := posDef_quad_lower_bound hA
  set C : ℝ := ∑ i : Fin d, ∑ j : Fin d, |H i j|
  have hH_ub : ∀ v : Fin d → ℝ, |v ⬝ᵥ (H *ᵥ v)| ≤ C * (v ⬝ᵥ v) := fun v => by
    calc
      |v ⬝ᵥ (H *ᵥ v)| = |∑ i, ∑ j, v i * H i j * v j| := by
        simp only [dotProduct, mulVec, Finset.mul_sum]; congr 1
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i, ∑ j, |v i * H i j * v j| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, |H i j| * (v ⬝ᵥ v) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        have hvi : (v i) ^ 2 ≤ v ⬝ᵥ v := by
          simpa only [dotProduct, ← sq] using
            single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ i)
        have hvj : (v j) ^ 2 ≤ v ⬝ᵥ v := by
          simpa only [dotProduct, ← sq] using
            single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)
        have hvivj : |v i| * |v j| ≤ v ⬝ᵥ v := by
          nlinarith [abs_nonneg (v i), abs_nonneg (v j), sq_abs (v i), sq_abs (v j)]
        calc
          |v i * H i j * v j| = |H i j| * (|v i| * |v j|) := by
            rw [abs_mul, abs_mul]; ring
          _ ≤ |H i j| * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_left hvivj (abs_nonneg _)
      _ = C * (v ⬝ᵥ v) := by simp only [C, ← Finset.sum_mul]
  have hball : Metric.ball (0 : ℝ) (m / (C + 1)) ∈ nhds (0 : ℝ) :=
    Metric.ball_mem_nhds 0 (div_pos hm_pos (by positivity))
  refine Filter.mem_of_superset hball fun t ht => ?_
  have ht_abs : |t| < m / (C + 1) := by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · rw [IsHermitian, conjTranspose_add, conjTranspose_smul, star_trivial,
      hA.isHermitian.eq, conjTranspose_eq_transpose_of_trivial, hH]
  · have hvv : 0 < v ⬝ᵥ v := dotProduct_self_star_pos_iff.mpr hv
    have hHt : |t * (v ⬝ᵥ (H *ᵥ v))| ≤ |t| * C * (v ⬝ᵥ v) := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hH_ub v) (abs_nonneg t)
    have hlt : |t| * C < m := by
      have hC_nn : 0 ≤ C := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
      have h1 : |t| * C ≤ |t| * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
      have h2 : |t| * (C + 1) < m := (lt_div_iff₀ (by positivity)).mp ht_abs
      linarith
    have hneg : -(|t| * C * (v ⬝ᵥ v)) ≤ t * (v ⬝ᵥ (H *ᵥ v)) := (abs_le.mp hHt).1
    have hquad : v ⬝ᵥ ((A + t • H) *ᵥ v) = v ⬝ᵥ (A *ᵥ v) + t * (v ⬝ᵥ (H *ᵥ v)) := by
      simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [star_trivial, hquad]
    nlinarith [hm_lb v]

private lemma mem_ellipsoid_polytope_iff {X : Type*} {d : ℕ}
    (φ : X → Fin d → ℝ) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    ellipsoid A 0 ⊆ {v | ∀ x : X, |φ x ⬝ᵥ v| ≤ 1} ↔ ∀ x : X, φ x ⬝ᵥ (A *ᵥ φ x) ≤ 1 := by
  have hunit : IsUnit A.det := hA.det_pos.ne'.isUnit
  have hAAinv : A * A⁻¹ = 1 := mul_nonsing_inv _ hunit
  constructor
  · intro hsub x
    set s := φ x ⬝ᵥ (A *ᵥ φ x)
    have hs_nn : 0 ≤ s := by
      simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg _
    rcases hs_nn.eq_or_lt with hs0 | hs_pos
    · linarith
    · set v := (Real.sqrt s)⁻¹ • (A *ᵥ φ x)
      have hv_ell : v ∈ ellipsoid A 0 := by
        rw [mem_ellipsoid, sub_zero]
        have hAv : A⁻¹ *ᵥ v = (Real.sqrt s)⁻¹ • φ x := by
          simp only [v, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec]
        rw [hAv]
        simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [dotProduct_comm (A *ᵥ φ x) (φ x)]
        change (Real.sqrt s)⁻¹ * ((Real.sqrt s)⁻¹ * s) ≤ 1
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hs_pos.le, inv_mul_cancel₀ hs_pos.ne']
      have hv_mem := hsub hv_ell x
      have hdot : φ x ⬝ᵥ v = Real.sqrt s := by
        simp only [v, dotProduct_smul, smul_eq_mul]
        calc (Real.sqrt s)⁻¹ * s
            = (Real.sqrt s)⁻¹ * (Real.sqrt s * Real.sqrt s) := by rw [Real.mul_self_sqrt hs_pos.le]
          _ = Real.sqrt s := by
              rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hs_pos).ne', one_mul]
      rw [hdot, abs_of_pos (Real.sqrt_pos.mpr hs_pos)] at hv_mem
      have hsq : Real.sqrt s ^ 2 ≤ 1 ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos (Real.sqrt_pos.mpr hs_pos), abs_one]; exact hv_mem)
      rwa [Real.sq_sqrt hs_pos.le, one_pow] at hsq
  · intro hle v hv x
    rw [mem_ellipsoid, sub_zero] at hv
    have hcs := hA.inv.star_dotProduct_mulVec_mul_le (A *ᵥ φ x) v
    have h1 : (A *ᵥ φ x) ⬝ᵥ (A⁻¹ *ᵥ v) = φ x ⬝ᵥ v := by
      rw [dotProduct_comm, ← dotProduct_transpose_mulVec, hA.isHermitian.isSymm.eq, mulVec_mulVec,
        hAAinv, one_mulVec]
    have h2 : (A *ᵥ φ x) ⬝ᵥ (A⁻¹ *ᵥ (A *ᵥ φ x)) = φ x ⬝ᵥ (A *ᵥ φ x) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec, dotProduct_comm]
    simp only [star_trivial, h1, h2] at hcs
    have hv_nn : 0 ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) := by
      simpa only [star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg v
    have hsq : (φ x ⬝ᵥ v) ^ 2 ≤ 1 := by
      rw [sq]
      exact hcs.trans (by nlinarith [hle x, hv, hv_nn])
    have habs : |φ x ⬝ᵥ v| ^ 2 ≤ 1 ^ 2 := by simpa only [sq_abs, one_pow] using hsq
    nlinarith [abs_nonneg (φ x ⬝ᵥ v)]

private lemma johnPolytope_exists_ellipsoid {X : Type*} [Finite X] {d : ℕ}
    (φ : X → Fin d → ℝ) (hspan : ∀ v : Fin d → ℝ, (∀ x, φ x ⬝ᵥ v = 0) → v = 0) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ,
      A.PosDef ∧
      (∀ x, φ x ⬝ᵥ (A *ᵥ φ x) ≤ 1) ∧
      (∀ B : Matrix (Fin d) (Fin d) ℝ, B.PosDef →
        (∀ x, φ x ⬝ᵥ (B *ᵥ φ x) ≤ 1) → B.det ≤ A.det) := by
  have := Fintype.ofFinite X
  let K : Set (Fin d → ℝ) := {v | ∀ x : X, |φ x ⬝ᵥ v| ≤ 1}
  have hK_closed : IsClosed K := by
    have hEq : K = ⋂ x : X, {v : Fin d → ℝ | |φ x ⬝ᵥ v| ≤ 1} := by
      ext v; simp only [K, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hEq]
    exact isClosed_iInter fun x =>
      isClosed_le (continuous_const.dotProduct continuous_id).abs continuous_const
  have hK_conv : Convex ℝ K := fun v₁ hv₁ v₂ hv₂ a b ha hb hab x => by
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    calc
      |a * (φ x ⬝ᵥ v₁) + b * (φ x ⬝ᵥ v₂)|
        ≤ |a * (φ x ⬝ᵥ v₁)| + |b * (φ x ⬝ᵥ v₂)| := abs_add_le _ _
      _ = a * |φ x ⬝ᵥ v₁| + b * |φ x ⬝ᵥ v₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr; exacts [hv₁ x, hv₂ x]
      _ = 1 := by linarith
  have hK_symm : ∀ v ∈ K, -v ∈ K := fun v hv x => by
    simpa only [dotProduct_neg, abs_neg] using hv x
  set r := (1 + ∑ x : X, Real.sqrt (φ x ⬝ᵥ φ x))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by positivity)
  have hK_ball : ∀ u : Fin d → ℝ, u ⬝ᵥ u ≤ 1 → r • u ∈ K := fun u hu x => by
    have hnn : 0 ≤ φ x ⬝ᵥ φ x := by
      simpa only [star_trivial] using dotProduct_self_star_nonneg (φ x)
    have hcs : (φ x ⬝ᵥ u) ^ 2 ≤ (φ x ⬝ᵥ φ x) * (u ⬝ᵥ u) := by
      simpa only [dotProduct, ← sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (φ x) u
    have hnorm : |φ x ⬝ᵥ u| ≤ Real.sqrt (φ x ⬝ᵥ φ x) := by
      have hsq : |φ x ⬝ᵥ u| ^ 2 ≤ Real.sqrt (φ x ⬝ᵥ φ x) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt hnn]
        exact hcs.trans (mul_le_of_le_one_right hnn hu)
      nlinarith [abs_nonneg (φ x ⬝ᵥ u), Real.sqrt_nonneg (φ x ⬝ᵥ φ x)]
    have hsum : Real.sqrt (φ x ⬝ᵥ φ x) ≤ 1 + ∑ y : X, Real.sqrt (φ y ⬝ᵥ φ y) :=
      le_add_of_nonneg_of_le zero_le_one
        (single_le_sum (fun y _ => Real.sqrt_nonneg (φ y ⬝ᵥ φ y)) (Finset.mem_univ x))
    rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos hr_pos]
    exact (mul_le_mul_of_nonneg_left (hnorm.trans hsum) hr_pos.le).trans_eq
      (inv_mul_cancel₀ (by positivity))
  have hG1 : (gramMatrix φ (fun _ => 1)).PosDef :=
    gramMatrix_posDef_of_spanning φ (fun _ => one_pos) hspan
  obtain ⟨m, hm_pos, hm_lb⟩ := posDef_quad_lower_bound hG1
  set R₀ := Real.sqrt ((Fintype.card X : ℝ) / m)
  have hK_bdd : ∀ v ∈ K, v ⬝ᵥ v ≤ R₀ ^ 2 := fun v hv => by
    rw [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hm_pos.le), le_div_iff₀ hm_pos, mul_comm]
    refine (hm_lb v).trans ?_
    rw [dotProduct_gramMatrix_mulVec]
    have hterm : ∀ x : X, (1 : ℝ) * (v ⬝ᵥ φ x) ^ 2 ≤ 1 := fun x => by
      have habs : |φ x ⬝ᵥ v| ^ 2 ≤ 1 ^ 2 := by
        have := hv x
        nlinarith [abs_nonneg (φ x ⬝ᵥ v)]
      rw [one_mul, dotProduct_comm, ← sq_abs]
      linarith [habs]
    calc
      ∑ x : X, (1 : ℝ) * (v ⬝ᵥ φ x) ^ 2 ≤ ∑ _x : X, (1 : ℝ) :=
        sum_le_sum fun x _ => hterm x
      _ = Fintype.card X := by simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  obtain ⟨A, hA_pd, hA_sub, hA_max, _⟩ :=
    exists_johnEllipsoid_symm hK_closed hK_conv hK_symm hr_pos hK_ball hK_bdd
  exact ⟨A, hA_pd, (mem_ellipsoid_polytope_iff φ hA_pd).mp hA_sub, fun B hB_pd hB_poly =>
    (hA_max B hB_pd ((mem_ellipsoid_polytope_iff φ hB_pd).mpr hB_poly)).2⟩

private noncomputable def symmQuadMap {X : Type*} {d : ℕ} (φ : X → Fin d → ℝ) :
    (Fin d × Fin d → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun M x := φ x ⬝ᵥ (((1 / 2 : ℝ) • (Matrix.of (Function.curry M) +
    (Matrix.of (Function.curry M))ᵀ)) *ᵥ φ x)
  map_add' M₁ M₂ := by
    ext x
    have h1 : Matrix.of (Function.curry (M₁ + M₂)) =
        Matrix.of (Function.curry M₁) + Matrix.of (Function.curry M₂) := rfl
    rw [h1, transpose_add]
    simp only [Pi.add_apply, add_add_add_comm, smul_add, add_mulVec, dotProduct_add]
  map_smul' c M := by
    ext x
    have h1 : Matrix.of (Function.curry (c • M)) = c • Matrix.of (Function.curry M) := rfl
    rw [h1, transpose_smul, ← smul_add, smul_smul, mul_comm (1 / 2 : ℝ) c, ← smul_smul]
    simp only [Pi.smul_apply, RingHom.id_apply, smul_mulVec, dotProduct_smul, smul_eq_mul]

private lemma symmQuadMap_single {X : Type*} {d : ℕ} (φ : X → Fin d → ℝ)
    (i j : Fin d) (x : X) :
    symmQuadMap φ (fun p => if p = (i, j) then 1 else 0) x = φ x i * φ x j := by
  let E : Fin d × Fin d → ℝ := fun p => if p = (i, j) then 1 else 0
  have hME : Matrix.of (Function.curry E) = Matrix.single i j (1 : ℝ) := by
    ext a b
    simp only [Matrix.of_apply, Function.curry_apply, E, Matrix.single_apply, Prod.ext_iff]
    by_cases ha : i = a <;> by_cases hb : j = b
    · subst ha hb; simp
    · subst ha; simp [hb, Ne.symm hb]
    · subst hb; simp [ha, Ne.symm ha]
    · simp [ha, Ne.symm ha]
  have hsingle : ∀ a b : Fin d,
      φ x ⬝ᵥ (Matrix.single a b (1 : ℝ) *ᵥ φ x) = φ x a * φ x b := fun a b => by
    have hmv : ∀ r : Fin d, (Matrix.single a b (1 : ℝ) *ᵥ φ x) r =
        if r = a then φ x b else 0 := fun r => by
      simp only [mulVec, dotProduct, Matrix.single_apply]
      by_cases hr : r = a
      · subst hr
        simp only [↓reduceIte, true_and]
        calc ∑ c : Fin d, (if b = c then (1 : ℝ) else 0) * φ x c
            = ∑ c : Fin d, if c = b then φ x c else 0 :=
              Finset.sum_congr rfl fun c _ => by
                by_cases hc : c = b
                · subst hc; simp
                · simp [hc, Ne.symm hc]
          _ = φ x b := by simp
      · simp only [hr, ↓reduceIte]
        exact Finset.sum_eq_zero fun c _ => by simp [Ne.symm hr]
    simp only [dotProduct, hmv, mul_ite, mul_zero, sum_ite_eq', Finset.mem_univ, ite_true]
  change φ x ⬝ᵥ (((1 / 2 : ℝ) • (Matrix.of (Function.curry E) +
    (Matrix.of (Function.curry E))ᵀ)) *ᵥ φ x) = φ x i * φ x j
  rw [hME, transpose_single, smul_mulVec, dotProduct_smul, smul_eq_mul, add_mulVec, dotProduct_add,
    hsingle i j, hsingle j i]
  ring

private lemma symmQuadMap_of_posDef {X : Type*} {d : ℕ} (φ : X → Fin d → ℝ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA_pd : A.PosDef) (x : X) :
    symmQuadMap φ (fun p => A p.1 p.2) x = φ x ⬝ᵥ (A *ᵥ φ x) := by
  have hAsymm : Matrix.of (Function.curry (fun p : Fin d × Fin d => A p.1 p.2)) = A := rfl
  have hH : (1 / 2 : ℝ) • (A + Aᵀ) = A := by
    rw [hA_pd.isHermitian.isSymm.eq, ← two_smul ℝ A, smul_smul]; norm_num
  simp only [symmQuadMap, LinearMap.coe_mk, AddHom.coe_mk, hAsymm, hH]

private lemma johnPolytope_kkt_gradient {X : Type*} [Finite X] {d : ℕ}
    (φ : X → Fin d → ℝ) {A : Matrix (Fin d) (Fin d) ℝ} (hA_pd : A.PosDef)
    (hA_poly : ∀ x, φ x ⬝ᵥ (A *ᵥ φ x) ≤ 1)
    (hA_max : ∀ B : Matrix (Fin d) (Fin d) ℝ, B.PosDef →
      (∀ x, φ x ⬝ᵥ (B *ᵥ φ x) ≤ 1) → B.det ≤ A.det) :
    ∀ dir : Fin d × Fin d → ℝ,
      (∀ x, symmQuadMap φ (fun p => A p.1 p.2) x = 1 → symmQuadMap φ dir x ≤ 0) →
      (fun p => A⁻¹ p.2 p.1) ⬝ᵥ dir ≤ 0 := by
  intro dir hdir
  set H : Matrix (Fin d) (Fin d) ℝ :=
    (1 / 2 : ℝ) • (Matrix.of (Function.curry dir) + (Matrix.of (Function.curry dir))ᵀ)
  have hH_symm : Hᵀ = H := by
    ext i j; simp only [H, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hH_tight : ∀ x, φ x ⬝ᵥ (A *ᵥ φ x) = 1 → φ x ⬝ᵥ (H *ᵥ φ x) ≤ 0 := fun x hx => by
    have := hdir x (by rw [symmQuadMap_of_posDef φ hA_pd]; exact hx)
    simpa only [symmQuadMap, LinearMap.coe_mk, AddHom.coe_mk, H] using this
  have hev_pd : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0), (A + t • H).PosDef :=
    nhdsWithin_le_nhds (posDef_add_smul_eventually hA_pd hH_symm)
  have hev_poly : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0),
      ∀ x : X, φ x ⬝ᵥ ((A + t • H) *ᵥ φ x) ≤ 1 :=
    Filter.eventually_all.mpr fun x => by
      have hlin : (fun t : ℝ => φ x ⬝ᵥ ((A + t • H) *ᵥ φ x)) =
          fun t => φ x ⬝ᵥ (A *ᵥ φ x) + t * (φ x ⬝ᵥ (H *ᵥ φ x)) := by
        ext t; simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [show (fun t : ℝ => φ x ⬝ᵥ ((A + t • H) *ᵥ φ x) ≤ 1) =
          (fun t : ℝ => φ x ⬝ᵥ (A *ᵥ φ x) + t * (φ x ⬝ᵥ (H *ᵥ φ x)) ≤ 1) from
        congrArg (fun f => fun t => f t ≤ 1) hlin]
      exact eventually_add_mul_le_nhdsGE (hA_poly x) (hH_tight x)
  have hev_le : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0), (A + t • H).det ≤ (A + (0 : ℝ) • H).det :=
    (hev_pd.and hev_poly).mono fun t ⟨ht_pd, ht_poly⟩ => by
      simpa only [zero_smul, add_zero] using hA_max (A + t • H) ht_pd ht_poly
  have hder := (hasDerivAt_det_add_smul hA_pd.det_pos.ne'.isUnit H).hasDerivWithinAt
    (s := Set.Ici 0)
  have hnonpos := hasDerivWithinAt_nonpos_of_eventually_le hder hev_le
  have htr_eq : (A⁻¹ * H).trace = (fun p : Fin d × Fin d => A⁻¹ p.2 p.1) ⬝ᵥ dir := by
    have hAinv_symm : (A⁻¹)ᵀ = A⁻¹ := hA_pd.inv.isHermitian.isSymm.eq
    calc
      (A⁻¹ * H).trace
        = (1 / 2 : ℝ) * (∑ i, ∑ j, A⁻¹ i j * dir (j, i) + ∑ i, ∑ j, A⁻¹ i j * dir (i, j)) := by
          rw [show H = (1 / 2 : ℝ) • (Matrix.of (Function.curry dir) +
            (Matrix.of (Function.curry dir))ᵀ) from rfl, Matrix.mul_smul, Matrix.trace_smul,
            smul_eq_mul, Matrix.mul_add, Matrix.trace_add]
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.of_apply, Function.curry_apply]
      _ = (1 / 2 : ℝ) * (∑ i, ∑ j, A⁻¹ j i * dir (i, j) + ∑ i, ∑ j, A⁻¹ j i * dir (i, j)) := by
          congr 1; congr 1
          · rw [Finset.sum_comm]
          · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
              rw [← transpose_apply A⁻¹ j i, hAinv_symm]
      _ = ∑ p : Fin d × Fin d, A⁻¹ p.2 p.1 * dir p := by
          rw [← two_mul, ← mul_assoc, one_div_mul_cancel (by norm_num), one_mul,
            Fintype.sum_prod_type]
      _ = (fun p : Fin d × Fin d => A⁻¹ p.2 p.1) ⬝ᵥ dir := rfl
  rw [htr_eq] at hnonpos
  exact nonpos_of_mul_nonpos_right hnonpos hA_pd.det_pos

/-- **John ellipsoid KKT weights & trace-leverage duality**: for any spanning finite feature family
`φ : X → Fin d → ℝ`, there exist a positive definite shape `A : Matrix (Fin d) (Fin d) ℝ` of
maximum-volume ellipsoid inside `{v | ∀ x, |φ x ⬝ᵥ v| ≤ 1}` and nonnegative contact weights
`w : X → ℝ` satisfying complementary slackness `w x * (φ x ⬝ᵥ (A *ᵥ φ x) - 1) = 0`, the exact
John decomposition `gramMatrix φ w = A⁻¹`, total mass `∑ x, w x = d`, and universal leverage
bound `leverageScore φ w x ≤ 1`. -/
theorem exists_johnWeights_of_spanning {X : Type*} [Fintype X] {d : ℕ}
    (φ : X → Fin d → ℝ) (hspan : ∀ v : Fin d → ℝ, (∀ x, φ x ⬝ᵥ v = 0) → v = 0) :
    ∃ (A : Matrix (Fin d) (Fin d) ℝ) (w : X → ℝ),
      A.PosDef ∧
      (∀ x, φ x ⬝ᵥ (A *ᵥ φ x) ≤ 1) ∧
      (∀ x, 0 ≤ w x) ∧
      (∀ x, w x * (φ x ⬝ᵥ (A *ᵥ φ x) - 1) = 0) ∧
      gramMatrix φ w = A⁻¹ ∧
      (∑ x, w x = (d : ℝ)) ∧
      (gramMatrix φ w).PosDef ∧
      (∀ x, leverageScore φ w x ≤ 1) := by
  classical
  obtain ⟨A, hA_pd, hA_poly, hA_max⟩ := johnPolytope_exists_ellipsoid φ hspan
  have hKKT := johnPolytope_kkt_gradient φ hA_pd hA_poly hA_max
  obtain ⟨w, hw0, hw_cs, hw_eq⟩ := (symmQuadMap φ).exists_kkt_of_forall_tight_le hKKT
  have hw_cs' : ∀ x, w x * (φ x ⬝ᵥ (A *ᵥ φ x) - 1) = 0 := fun x => by
    simpa only [symmQuadMap_of_posDef φ hA_pd] using hw_cs x
  have hgram_eq : gramMatrix φ w = A⁻¹ := by
    ext i j
    have hE_test := hw_eq (fun p => if p = (i, j) then 1 else 0)
    have hRHS : (fun p : Fin d × Fin d => A⁻¹ p.2 p.1) ⬝ᵥ
        (fun p => if p = (i, j) then 1 else 0) = A⁻¹ j i := by
      simp only [dotProduct, mul_ite, mul_one, mul_zero, sum_ite_eq', Finset.mem_univ, ite_true]
    have hLHS : w ⬝ᵥ symmQuadMap φ (fun p => if p = (i, j) then 1 else 0) =
        gramMatrix φ w i j := by
      simp only [dotProduct, symmQuadMap_single, gramMatrix_apply, mul_assoc]
    rw [hLHS, hRHS, ← transpose_apply A⁻¹ i j, hA_pd.inv.isHermitian.isSymm.eq] at hE_test
    exact hE_test
  have hG_pd : (gramMatrix φ w).PosDef := by
    rw [hgram_eq]; exact hA_pd.inv
  have hinv_back : (gramMatrix φ w)⁻¹ = A := by
    rw [hgram_eq, nonsing_inv_nonsing_inv A hA_pd.det_pos.ne'.isUnit]
  have hsum_w : ∑ x : X, w x = (d : ℝ) := by
    have htr : ∑ x : X, w x * leverageScore φ w x = (d : ℝ) := by
      simpa only [Fintype.card_fin] using sum_mul_leverageScore_eq_card hG_pd.det_pos.ne'.isUnit
    have heq_term : ∀ x, w x * leverageScore φ w x = w x := fun x => by
      have h1 : w x * φ x ⬝ᵥ (A *ᵥ φ x) = w x := by linarith [hw_cs' x]
      simpa only [leverageScore, hinv_back] using h1
    simpa only [heq_term] using htr
  have hlev_le : ∀ x, leverageScore φ w x ≤ 1 := fun x => by
    simpa only [leverageScore, hinv_back] using hA_poly x
  exact ⟨A, w, hA_pd, hA_poly, hw0, hw_cs', hgram_eq, hsum_w, hG_pd, hlev_le⟩

/-- **John probability measure with uniform leverage bound `≤ d`**: normalizing `μ = d⁻¹ • w` gives
a probability distribution (`0 ≤ μ`, `∑ x, μ x = 1`) with `(gramMatrix φ μ).PosDef`,
`leverageScore φ μ x ≤ d` for every `x : X`, and `∑ x, μ x * leverageScore φ μ x = d`. -/
theorem exists_johnProb_leverageScore_le {X : Type*} [Fintype X] {d : ℕ} (hd : 0 < d)
    (φ : X → Fin d → ℝ) (hspan : ∀ v : Fin d → ℝ, (∀ x, φ x ⬝ᵥ v = 0) → v = 0) :
    ∃ μ : X → ℝ,
      (∀ x, 0 ≤ μ x) ∧
      (∑ x, μ x = 1) ∧
      (gramMatrix φ μ).PosDef ∧
      (∀ x, leverageScore φ μ x ≤ (d : ℝ)) ∧
      (∑ x, μ x * leverageScore φ μ x = (d : ℝ)) := by
  obtain ⟨A, w, -, -, hw0, -, -, hw_sum, hw_pd, hlev_w⟩ :=
    exists_johnWeights_of_spanning φ hspan
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set μ : X → ℝ := fun x => (d : ℝ)⁻¹ * w x
  have hgram_eq : gramMatrix φ μ = (d : ℝ)⁻¹ • gramMatrix φ w := by
    ext i j
    simp only [gramMatrix_apply, Matrix.smul_apply, smul_eq_mul, μ, mul_assoc, ← Finset.mul_sum]
  have hμ_pd : (gramMatrix φ μ).PosDef := by
    rw [hgram_eq]; exact hw_pd.smul (inv_pos.mpr hd_pos)
  have hμ_inv : (gramMatrix φ μ)⁻¹ = (d : ℝ) • (gramMatrix φ w)⁻¹ := by
    rw [hgram_eq]
    refine inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hd_pos.ne', one_smul,
      nonsing_inv_mul _ hw_pd.det_pos.ne'.isUnit]
  refine ⟨μ, fun x => mul_nonneg (inv_nonneg.mpr hd_pos.le) (hw0 x), ?_, hμ_pd, ?_, ?_⟩
  · simp only [μ, ← Finset.mul_sum, hw_sum, inv_mul_cancel₀ hd_pos.ne']
  · intro x
    have hlev : leverageScore φ μ x = (d : ℝ) * leverageScore φ w x := by
      simp only [leverageScore, hμ_inv, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hlev]
    exact mul_le_of_le_one_right hd_pos.le (hlev_w x)
  · simpa only [Fintype.card_fin] using sum_mul_leverageScore_eq_card hμ_pd.det_pos.ne'.isUnit

/-- **Convex-combination smoothing preserves bounded leverage**: for any `0 ≤ ε < 1`, nonnegative
`ν₀ : X → ℝ`, and `μ : X → ℝ` with `(gramMatrix φ μ).PosDef`, the smoothed weight
`μ_ε = (1 - ε) • μ + ε • ν₀` has positive definite Gram matrix and obeys
`leverageScore φ μ_ε x ≤ (1 - ε)⁻¹ * leverageScore φ μ x`. -/
theorem leverageScore_convexComb_le {X : Type*} [Fintype X] {d : ℕ} (φ : X → Fin d → ℝ)
    {μ ν₀ : X → ℝ} (hν : ∀ x, 0 ≤ ν₀ x)
    (hG : (gramMatrix φ μ).PosDef) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (x : X) :
    let με := (1 - ε) • μ + ε • ν₀
    (gramMatrix φ με).PosDef ∧
      leverageScore φ με x ≤ (1 - ε)⁻¹ * leverageScore φ μ x := by
  intro με
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hadd : gramMatrix φ με = (1 - ε) • gramMatrix φ μ + ε • gramMatrix φ ν₀ := by
    ext i j
    simp only [gramMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, με,
      Pi.add_apply, Pi.smul_apply]
    simp only [add_mul, Finset.sum_add_distrib]
    have hs1 : ∑ y : X, (1 - ε) * μ y * φ y i * φ y j =
        (1 - ε) * ∑ y : X, μ y * φ y i * φ y j := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun y _ => by ring
    have hs2 : ∑ y : X, ε * ν₀ y * φ y i * φ y j =
        ε * ∑ y : X, ν₀ y * φ y i * φ y j := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [hs1, hs2]
  have hpsd : (ε • gramMatrix φ ν₀).PosSemidef := (gramMatrix_posSemidef φ hν).smul hε0
  have hGε_pd : (gramMatrix φ με).PosDef := by
    rw [hadd]; exact (hG.smul h1ε).add_posSemidef hpsd
  refine ⟨hGε_pd, ?_⟩
  set P := (1 - ε) • gramMatrix φ μ
  set Q := gramMatrix φ με
  have hP_pd : P.PosDef := hG.smul h1ε
  have hP_unit : IsUnit P.det := hP_pd.det_pos.ne'.isUnit
  have hQ_unit : IsUnit Q.det := hGε_pd.det_pos.ne'.isUnit
  have hPQ : ∀ v : Fin d → ℝ, v ⬝ᵥ (P *ᵥ v) ≤ v ⬝ᵥ (Q *ᵥ v) := fun v => by
    have hnn : 0 ≤ v ⬝ᵥ ((ε • gramMatrix φ ν₀) *ᵥ v) := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
    have hqv : v ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (P *ᵥ v) + v ⬝ᵥ ((ε • gramMatrix φ ν₀) *ᵥ v) := by
      rw [show Q = P + ε • gramMatrix φ ν₀ from hadd, add_mulVec, dotProduct_add]
    linarith
  set y := φ x
  set v := Q⁻¹ *ᵥ y
  have hcs := hP_pd.star_dotProduct_mulVec_mul_le (P⁻¹ *ᵥ y) v
  have h1 : (P⁻¹ *ᵥ y) ⬝ᵥ (P *ᵥ v) = y ⬝ᵥ (Q⁻¹ *ᵥ y) := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, hP_pd.inv.isHermitian.isSymm.eq,
      mulVec_mulVec, nonsing_inv_mul _ hP_unit, one_mulVec]
  have h2 : (P⁻¹ *ᵥ y) ⬝ᵥ (P *ᵥ (P⁻¹ *ᵥ y)) = y ⬝ᵥ (P⁻¹ *ᵥ y) := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hP_unit, one_mulVec, dotProduct_comm]
  have h3 : v ⬝ᵥ (P *ᵥ v) ≤ y ⬝ᵥ (Q⁻¹ *ᵥ y) := by
    refine (hPQ v).trans_eq ?_
    simp only [v, mulVec_mulVec, mul_nonsing_inv _ hQ_unit, one_mulVec, dotProduct_comm]
  have hq_nn : 0 ≤ y ⬝ᵥ (Q⁻¹ *ᵥ y) := by
    simpa only [star_trivial] using hGε_pd.inv.posSemidef.dotProduct_mulVec_nonneg y
  have hp_nn : 0 ≤ y ⬝ᵥ (P⁻¹ *ᵥ y) := by
    simpa only [star_trivial] using hP_pd.inv.posSemidef.dotProduct_mulVec_nonneg y
  simp only [star_trivial, h1, h2] at hcs
  have hle_inv : y ⬝ᵥ (Q⁻¹ *ᵥ y) ≤ y ⬝ᵥ (P⁻¹ *ᵥ y) := by
    rcases hq_nn.eq_or_lt with hq0 | hq_pos
    · rwa [← hq0]
    · have hmul : (y ⬝ᵥ (Q⁻¹ *ᵥ y)) ^ 2 ≤ (y ⬝ᵥ (P⁻¹ *ᵥ y)) * (y ⬝ᵥ (Q⁻¹ *ᵥ y)) := by
        rw [sq]
        exact hcs.trans (mul_le_mul_of_nonneg_left h3 hp_nn)
      nlinarith
  have hPinv : P⁻¹ = (1 - ε)⁻¹ • (gramMatrix φ μ)⁻¹ := by
    refine inv_eq_left_inv ?_
    simp only [P, smul_mul_smul_comm, inv_mul_cancel₀ h1ε.ne', one_smul,
      nonsing_inv_mul _ hG.det_pos.ne'.isUnit]
  simpa only [leverageScore, Q, y, hPinv, smul_mulVec, dotProduct_smul, smul_eq_mul] using hle_inv

end JohnWeights

end Matrix
