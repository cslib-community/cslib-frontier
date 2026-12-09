/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product-Phase Bilinear Correlation and Dyadic Circumscribed Polygon Convexity

Defines the product-phase bilinear correlation functional `productPhaseBilinear` (`I(z, w; M)`),
its angular form `productPhaseBilinearAngle` (`I(α, β; M)`), and supremum `productPhaseLambda`
(`Λ(M)`), and proves circumscribed polygon convexity and multilinear dominance:

1. **General 2D support-function containment (`mem_convexHull_of_support_gt_one`)** and
   **coordinate-wise multilinear dominance (`productPhaseLambda_le_max_of_unitDisk_subset`)**:
   whenever a finite vertex set `V ⊆ ℂ` has the closed unit disk inside its convex hull,
   `Λ(M) ≤ max_{z, w ∈ V^k} ‖I(z, w; M)‖`.
2. **Regular circumscribed `L`-gon (`L ≥ 12`)**: any `1 / (4 L²)`-perturbation of the scaled
   regular `L`-gon `idealRegularVertex L` covers the closed unit disk, has modulus at most
   `exp(12 / L²)`, and dominates `Λ(M)`.
3. **Explicit integer-division dyadic stereographic polygon (`L ≥ 20`)**:
   `stereographicDyadicInt L` produces `4 * (L / 4) ≤ L` Gaussian integers divided by
   `D = 2 ^ (2 * Nat.clog 2 L + 4)` whose convex hull contains the closed unit disk and whose
   vertices satisfy `‖v‖ ≤ exp(12 / L²)`, avoiding transcendental approximations in executable
   algorithms.

## Main definitions

* `Cslib.Circuits.Boolean.ProductPhaseBilinear.zmod2Sign`: real sign `(-1) ^ b` for `b : ZMod 2`.
* `Cslib.Circuits.Boolean.ProductPhaseBilinear.productPhaseBilinear`: multilinear form
  `I(z, w; M)`.
* `Cslib.Circuits.Boolean.ProductPhaseBilinear.productPhaseBilinearAngle`: angular evaluation
  `I(e^{i α}, e^{i β}; M)`.
* `Cslib.Circuits.Boolean.ProductPhaseBilinear.productPhaseLambda`: supremum `Λ(M)`.
* `Cslib.Circuits.Boolean.ProductPhaseBilinear.idealRegularVertex`: scaled regular `L`-gon vertex.
* `Cslib.Circuits.Boolean.ProductPhaseBilinear.dyadicPrecision`,
  `Cslib.Circuits.Boolean.ProductPhaseBilinear.dyadicScale`,
  `Cslib.Circuits.Boolean.ProductPhaseBilinear.stereographicQuadPair`,
  `Cslib.Circuits.Boolean.ProductPhaseBilinear.stereographicDyadicInt`,
  `Cslib.Circuits.Boolean.ProductPhaseBilinear.stereographicDyadicVertex`: explicit dyadic
  Gaussian-rational circumscribed polygon of size `4 * (L / 4) ≤ L`.

## Main results

* `Cslib.Circuits.Boolean.ProductPhaseBilinear.productPhaseLambda_le_one`,
  `Cslib.Circuits.Boolean.ProductPhaseBilinear.norm_productPhaseBilinearAngle_le_lambda`:
  basic properties of `Λ(M)`.
* `Cslib.Circuits.Boolean.ProductPhaseBilinear.mem_convexHull_of_support_gt_one`:
  closed unit disk containment from a uniform support-function margin `> 1`.
* `Cslib.Circuits.Boolean.ProductPhaseBilinear.productPhaseLambda_le_max_of_unitDisk_subset`:
  multilinear dominance over any finite vertex set whose convex hull covers the unit disk.
* `Cslib.Circuits.Boolean.ProductPhaseBilinear.norm_le_one_mem_convexHull_regular`,
  `Cslib.Circuits.Boolean.ProductPhaseBilinear.norm_regular_vertex_le_exp`,
  `Cslib.Circuits.Boolean.ProductPhaseBilinear.productPhaseLambda_le_max_regular`:
  regular `L`-gon convexity, modulus bound, and multilinear dominance for `L ≥ 12`.
* `Cslib.Circuits.Boolean.ProductPhaseBilinear.norm_le_one_mem_convexHull_stereographic`,
  `Cslib.Circuits.Boolean.ProductPhaseBilinear.norm_stereographic_vertex_le_exp`,
  `Cslib.Circuits.Boolean.ProductPhaseBilinear.productPhaseLambda_le_max_stereographic`:
  explicit dyadic stereographic polygon convexity, modulus bound, and multilinear dominance for
  `L ≥ 20`.
-/

public section

namespace Cslib.Circuits.Boolean.ProductPhaseBilinear

open Finset Matrix

/-! ### 1. Product-phase bilinear correlation `I(z, w; M)` and `Λ(M)` -/

/-- Real sign `(-1) ^ b` of `b : ZMod 2` (`0 ↦ 1`, `1 ↦ -1`). -/
@[expose] def zmod2Sign (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

private theorem zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp] theorem zmod2Sign_zero : zmod2Sign 0 = 1 := rfl

@[simp] theorem zmod2Sign_one : zmod2Sign 1 = -1 := by
  simp [zmod2Sign]

theorem abs_zmod2Sign (b : ZMod 2) : |zmod2Sign b| = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num [zmod2Sign_zero, zmod2Sign_one]

theorem zmod2Sign_add (a b : ZMod 2) : zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · have h : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h]; norm_num

theorem zmod2Sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    zmod2Sign (∑ i ∈ s, f i) = ∏ i ∈ s, zmod2Sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zmod2Sign_add, ih]

/-- Multilinear product-phase bilinear correlation
`I(z, w; M) = 4^(-k) * ∑ x y, (∏ i, w_i^{x_i}) * (∏ j, z_j^{y_j}) * (-1)^{xᵀ M y}`. -/
@[expose] noncomputable def productPhaseBilinear {k : ℕ} (z w : Fin k → ℂ)
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) : ℂ :=
  ((4 : ℂ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 2, ∑ y : Fin k → ZMod 2,
    (∏ i : Fin k, w i ^ (x i).val) * (∏ j : Fin k, z j ^ (y j).val) *
      ((zmod2Sign (dotProduct x (M.mulVec y)) : ℝ) : ℂ)

/-- Angular product-phase bilinear correlation `I(e^{i α}, e^{i β}; M)`. -/
@[expose] noncomputable def productPhaseBilinearAngle {k : ℕ} (α β : Fin k → ℝ)
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) : ℂ :=
  productPhaseBilinear (fun j => Complex.exp ((α j : ℂ) * Complex.I))
    (fun i => Complex.exp ((β i : ℂ) * Complex.I)) M

/-- Supremum product-phase bilinear correlation `Λ(M) = sup_{α, β ∈ ℝ^k} ‖I(α, β; M)‖`. -/
@[expose] noncomputable def productPhaseLambda {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 2)) : ℝ :=
  sSup (Set.range fun p : (Fin k → ℝ) × (Fin k → ℝ) =>
    ‖productPhaseBilinearAngle p.1 p.2 M‖)

theorem norm_productPhaseBilinear_le_prod {k : ℕ} {z w : Fin k → ℂ} {B : ℝ}
    (hz : ∀ j, ‖z j‖ ≤ B) (hw : ∀ i, ‖w i‖ ≤ B) (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    ‖productPhaseBilinear z w M‖ ≤ max 1 B ^ (2 * k) := by
  unfold productPhaseBilinear
  have hB1 : 1 ≤ max 1 B := le_max_left 1 B
  have hpow (c : ℂ) (hc : ‖c‖ ≤ B) (b : ZMod 2) : ‖c ^ b.val‖ ≤ max 1 B := by
    rw [norm_pow]
    rcases zmod2_eq_zero_or_one b with rfl | rfl
    · rw [ZMod.val_zero, pow_zero]; exact hB1
    · rw [ZMod.val_one, pow_one]; exact hc.trans (le_max_right 1 B)
  have hterm (x y : Fin k → ZMod 2) :
      ‖(∏ i : Fin k, w i ^ (x i).val) * (∏ j : Fin k, z j ^ (y j).val) *
        ((zmod2Sign (dotProduct x (M.mulVec y)) : ℝ) : ℂ)‖ ≤ max 1 B ^ (2 * k) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_zmod2Sign, mul_one,
      norm_prod, norm_prod]
    have h1 : ∏ i : Fin k, ‖w i ^ (x i).val‖ ≤ max 1 B ^ k :=
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hpow (w i) (hw i) (x i)).trans_eq
        (by simp)
    have h2 : ∏ j : Fin k, ‖z j ^ (y j).val‖ ≤ max 1 B ^ k :=
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hpow (z j) (hz j) (y j)).trans_eq
        (by simp)
    calc (∏ i, ‖w i ^ (x i).val‖) * (∏ j, ‖z j ^ (y j).val‖)
        ≤ max 1 B ^ k * max 1 B ^ k := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = max 1 B ^ (2 * k) := by rw [← pow_add, two_mul]
  rw [norm_mul, norm_inv, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
  have hsum : ‖∑ x : Fin k → ZMod 2, ∑ y : Fin k → ZMod 2,
      (∏ i : Fin k, w i ^ (x i).val) * (∏ j : Fin k, z j ^ (y j).val) *
        ((zmod2Sign (dotProduct x (M.mulVec y)) : ℝ) : ℂ)‖ ≤
      (4 : ℝ) ^ k * max 1 B ^ (2 * k) := by
    calc _ ≤ ∑ x : Fin k → ZMod 2, ∑ y : Fin k → ZMod 2, max 1 B ^ (2 * k) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => hterm _ _))
      _ = (4 : ℝ) ^ k * max 1 B ^ (2 * k) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [← mul_assoc, ← mul_pow]; norm_num
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  calc ((4 : ℝ) ^ k)⁻¹ * _ ≤ ((4 : ℝ) ^ k)⁻¹ * ((4 : ℝ) ^ k * max 1 B ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = max 1 B ^ (2 * k) := inv_mul_cancel_left₀ h4pos.ne' _

theorem norm_productPhaseBilinearAngle_le_one {k : ℕ} (α β : Fin k → ℝ)
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    ‖productPhaseBilinearAngle α β M‖ ≤ 1 := by
  have h := norm_productPhaseBilinear_le_prod (B := 1)
    (fun j => (Complex.norm_exp_ofReal_mul_I (α j)).le)
    (fun i => (Complex.norm_exp_ofReal_mul_I (β i)).le) M
  simpa only [productPhaseBilinearAngle, max_self, one_pow] using h

private theorem bddAbove_productPhaseAngle {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    BddAbove (Set.range fun p : (Fin k → ℝ) × (Fin k → ℝ) =>
      ‖productPhaseBilinearAngle p.1 p.2 M‖) :=
  ⟨1, by rintro _ ⟨⟨α, β⟩, rfl⟩; exact norm_productPhaseBilinearAngle_le_one α β M⟩

theorem norm_productPhaseBilinearAngle_le_lambda {k : ℕ} (α β : Fin k → ℝ)
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    ‖productPhaseBilinearAngle α β M‖ ≤ productPhaseLambda M :=
  le_csSup (bddAbove_productPhaseAngle M) ⟨(α, β), rfl⟩

theorem productPhaseLambda_nonneg {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    0 ≤ productPhaseLambda M :=
  (norm_nonneg _).trans (norm_productPhaseBilinearAngle_le_lambda 0 0 M)

theorem productPhaseLambda_le_one {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    productPhaseLambda M ≤ 1 :=
  csSup_le (Set.range_nonempty _)
    (by rintro _ ⟨⟨α, β⟩, rfl⟩; exact norm_productPhaseBilinearAngle_le_one α β M)

/-! ### 2. General 2D support-function convex hull containment & multilinear dominance -/

private theorem normSq_sub_smul (a b : ℂ) (t : ℝ) :
    Complex.normSq (a - (t : ℂ) * b) =
      Complex.normSq a - 2 * t * (starRingEnd ℂ a * b).re + t ^ 2 * Complex.normSq b := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem re_conj_sub_le_zero_of_isMinOn {K : Set ℂ} (hconv : Convex ℝ K) {ζ p : ℂ}
    (hp : p ∈ K) (hmin : IsMinOn (fun q : ℂ => Complex.normSq (ζ - q)) K p) {q : ℂ}
    (hq : q ∈ K) : (starRingEnd ℂ (ζ - p) * (q - p)).re ≤ 0 := by
  by_contra hlt
  push Not at hlt
  set a : ℂ := ζ - p
  set b : ℂ := q - p
  set d : ℝ := (starRingEnd ℂ a * b).re
  set t : ℝ := min 1 (d / (Complex.normSq b + 1))
  have hnb : 0 ≤ Complex.normSq b := Complex.normSq_nonneg b
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos hlt (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htd : t * (Complex.normSq b + 1) ≤ d :=
    (le_div_iff₀ (by linarith : 0 < Complex.normSq b + 1)).mp (min_le_right _ _)
  have hmem : (1 - t) • p + t • q ∈ K := hconv hp hq (by linarith) ht0.le (by ring)
  have hle : Complex.normSq a ≤ Complex.normSq (ζ - ((1 - t) • p + t • q)) := hmin hmem
  have hsub : ζ - ((1 - t) • p + t • q) = a - (t : ℂ) * b := by
    simp only [Complex.real_smul, a, b]; push_cast; ring
  rw [hsub, normSq_sub_smul] at hle
  have ht2 : t ^ 2 * Complex.normSq b ≤ t * d := by nlinarith
  nlinarith

/-- **2D support-function containment**: if a nonempty finite set `S : Finset ℂ` has support
function strictly greater than `1` in every unit direction `ω` (`‖ω‖ = 1`), then the closed unit
disk `{ζ : ℂ | ‖ζ‖ ≤ 1}` is contained in `convexHull ℝ (S : Set ℂ)`. -/
theorem mem_convexHull_of_support_gt_one {S : Finset ℂ} (hS : S.Nonempty)
    (hsupp : ∀ ω : ℂ, ‖ω‖ = 1 → ∃ v ∈ S, (1 : ℝ) < (starRingEnd ℂ ω * v).re)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : ζ ∈ convexHull ℝ (S : Set ℂ) := by
  by_contra hnot
  set K : Set ℂ := convexHull ℝ (S : Set ℂ)
  have hK_comp : IsCompact K := Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet
  have hK_ne : K.Nonempty := convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr hS)
  have hcont : ContinuousOn (fun q : ℂ => Complex.normSq (ζ - q)) K :=
    (Complex.continuous_normSq.comp (continuous_const.sub continuous_id)).continuousOn
  obtain ⟨p, hpK, hpmin⟩ := hK_comp.exists_isMinOn hK_ne hcont
  have hne : ζ - p ≠ 0 := sub_ne_zero.mpr fun h => hnot (h ▸ hpK)
  have hnorm_pos : 0 < ‖ζ - p‖ := norm_pos_iff.mpr hne
  set ω : ℂ := ((‖ζ - p‖⁻¹ : ℝ) : ℂ) * (ζ - p)
  have hω : ‖ω‖ = 1 := by
    simp only [ω, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
  obtain ⟨v, hvS, hv_gt⟩ := hsupp ω hω
  have hvar := re_conj_sub_le_zero_of_isMinOn (convex_convexHull ℝ _) hpK hpmin
    (subset_convexHull ℝ (S : Set ℂ) hvS)
  have hω_sub : (starRingEnd ℂ ω * (v - p)).re ≤ 0 := by
    have hscale : starRingEnd ℂ ω * (v - p) =
        ((‖ζ - p‖⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (ζ - p) * (v - p)) := by
      simp only [ω, map_mul, Complex.conj_ofReal, mul_assoc]
    rw [hscale, Complex.re_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnorm_pos.le) hvar
  have hω_ζp : (starRingEnd ℂ ω * (ζ - p)).re = ‖ζ - p‖ := by
    have h1 : starRingEnd ℂ ω * (ζ - p) =
        ((‖ζ - p‖⁻¹ : ℝ) : ℂ) * ((‖ζ - p‖ ^ 2 : ℝ) : ℂ) := by
      simp only [ω, map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul', Complex.ofReal_pow]
    rw [h1, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp [hnorm_pos.ne']
  have hω_ζ : (starRingEnd ℂ ω * ζ).re ≤ 1 := by
    calc (starRingEnd ℂ ω * ζ).re ≤ ‖starRingEnd ℂ ω * ζ‖ := Complex.re_le_norm _
      _ = ‖ω‖ * ‖ζ‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ 1 := by rw [hω, one_mul]; exact hζ
  have hsplit1 : (starRingEnd ℂ ω * (v - p)).re =
      (starRingEnd ℂ ω * v).re - (starRingEnd ℂ ω * p).re := by rw [mul_sub, Complex.sub_re]
  have hsplit2 : (starRingEnd ℂ ω * (ζ - p)).re =
      (starRingEnd ℂ ω * ζ).re - (starRingEnd ℂ ω * p).re := by rw [mul_sub, Complex.sub_re]
  linarith

private theorem norm_affine_le_max_of_mem_convexHull {S : Finset ℂ} (hS : S.Nonempty)
    (A B : ℂ) {ζ : ℂ} (hζ : ζ ∈ convexHull ℝ (S : Set ℂ)) :
    ∃ v ∈ S, ‖A + B * ζ‖ ≤ ‖A + B * v‖ := by
  rw [Finset.convexHull_eq] at hζ
  obtain ⟨w, hw0, hw1, rfl⟩ := hζ
  obtain ⟨v₀, hv₀S, hv₀max⟩ := S.exists_max_image (fun v => ‖A + B * v‖) hS
  refine ⟨v₀, hv₀S, ?_⟩
  have hlin : A + B * S.centerMass w id = ∑ v ∈ S, (w v : ℂ) * (A + B * v) := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, Finset.mul_sum]
    have hA : A = ∑ v ∈ S, (w v : ℂ) * A := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_mul]
    conv_lhs => rw [hA]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [id, Complex.real_smul]; ring
  calc ‖A + B * S.centerMass w id‖
      = ‖∑ v ∈ S, (w v : ℂ) * (A + B * v)‖ := by rw [hlin]
    _ ≤ ∑ v ∈ S, ‖(w v : ℂ) * (A + B * v)‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ S, w v * ‖A + B * v₀‖ := Finset.sum_le_sum fun v hv => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 v hv)]
        exact mul_le_mul_of_nonneg_left (hv₀max v hv) (hw0 v hv)
    _ = ‖A + B * v₀‖ := by rw [← Finset.sum_mul, hw1, one_mul]

private theorem productPhaseBilinear_affine_left {k : ℕ} (z w : Fin k → ℂ)
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) (j₀ : Fin k) :
    ∃ A B : ℂ, ∀ c : ℂ, productPhaseBilinear (Function.update z j₀ c) w M = A + B * c := by
  let term (x y : Fin k → ZMod 2) (c : ℂ) : ℂ :=
    (∏ i : Fin k, w i ^ (x i).val) * (∏ j ∈ univ.erase j₀, z j ^ (y j).val) *
      c ^ (y j₀).val * ((zmod2Sign (dotProduct x (M.mulVec y)) : ℝ) : ℂ)
  refine ⟨((4 : ℂ) ^ k)⁻¹ * ∑ x, ∑ y with y j₀ = 0, term x y 1,
    ((4 : ℂ) ^ k)⁻¹ * ∑ x, ∑ y with y j₀ = 1, term x y 1, fun c => ?_⟩
  unfold productPhaseBilinear
  rw [mul_assoc (((4 : ℂ) ^ k)⁻¹), ← mul_add]
  congr 1
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsplit : ∑ y : Fin k → ZMod 2,
      (∏ i : Fin k, w i ^ (x i).val) * (∏ j : Fin k, Function.update z j₀ c j ^ (y j).val) *
        ((zmod2Sign (dotProduct x (M.mulVec y)) : ℝ) : ℂ) =
      (∑ y with y j₀ = 0, term x y c) + (∑ y with y j₀ = 1, term x y c) := by
    have heq (y : Fin k → ZMod 2) :
        (∏ i : Fin k, w i ^ (x i).val) * (∏ j : Fin k, Function.update z j₀ c j ^ (y j).val) *
          ((zmod2Sign (dotProduct x (M.mulVec y)) : ℝ) : ℂ) = term x y c := by
      dsimp only [term]
      have hprod : ∏ j : Fin k, Function.update z j₀ c j ^ (y j).val =
          c ^ (y j₀).val * ∏ j ∈ univ.erase j₀, z j ^ (y j).val := by
        rw [← Finset.mul_prod_erase univ _ (mem_univ j₀), Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
      rw [hprod]; ring
    simp_rw [heq]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun y : Fin k → ZMod 2 => y j₀ = 0)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y; simp only [mem_filter, mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (y j₀) with h | h <;> simp [h]
  rw [hsplit, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun y hy => ?_
    simp only [term, (mem_filter.mp hy).2, ZMod.val_zero, pow_zero]
  · refine Finset.sum_congr rfl fun y hy => ?_
    simp only [term, (mem_filter.mp hy).2, ZMod.val_one, pow_one, mul_one]; ring

private theorem productPhaseBilinear_transpose {k : ℕ} (z w : Fin k → ℂ)
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    productPhaseBilinear w z Mᵀ = productPhaseBilinear z w M := by
  unfold productPhaseBilinear
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hdp : dotProduct y (Mᵀ.mulVec x) = dotProduct x (M.mulVec y) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [hdp]; ring

private theorem multilinear_replace_left {k : ℕ} {S : Finset ℂ} (hS : S.Nonempty)
    (hcov : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ζ ∈ convexHull ℝ (S : Set ℂ))
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) (w : Fin k → ℂ) :
    ∀ (m : ℕ), m ≤ k → ∀ (z : Fin k → ℂ),
      (∀ j : Fin k, ‖z j‖ ≤ 1) →
      ∃ z' : Fin k → ℂ, (∀ j : Fin k, j.val < m → z' j ∈ S) ∧
        (∀ j : Fin k, m ≤ j.val → z' j = z j) ∧
        ‖productPhaseBilinear z w M‖ ≤ ‖productPhaseBilinear z' w M‖
  | 0, _, z, _ => ⟨z, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl, le_rfl⟩
  | m + 1, hm, z, hz => by
    obtain ⟨z₁, hz₁S, hz₁eq, hle₁⟩ := multilinear_replace_left hS hcov M w m (by omega) z hz
    let j₀ : Fin k := ⟨m, hm⟩
    obtain ⟨A, B, hAB⟩ := productPhaseBilinear_affine_left z₁ w M j₀
    have hz₁j₀ : z₁ j₀ = z j₀ := hz₁eq j₀ le_rfl
    obtain ⟨v, hvS, hvle⟩ := norm_affine_le_max_of_mem_convexHull hS A B
      (hcov (z₁ j₀) (hz₁j₀ ▸ hz j₀))
    refine ⟨Function.update z₁ j₀ v, fun j hj => ?_, fun j hj => ?_, ?_⟩
    · by_cases hjm : j = j₀
      · subst hjm; simpa using hvS
      · rw [Function.update_of_ne hjm]
        exact hz₁S j (by have : j.val ≠ m := fun h => hjm (Fin.ext h); omega)
    · have hne : j ≠ j₀ := fun h => by
        have hv : j.val = m := congrArg Fin.val h
        omega
      rw [Function.update_of_ne hne, hz₁eq j (by omega)]
    · calc ‖productPhaseBilinear z w M‖ ≤ ‖productPhaseBilinear z₁ w M‖ := hle₁
        _ = ‖A + B * z₁ j₀‖ := by rw [← hAB (z₁ j₀), Function.update_eq_self]
        _ ≤ ‖A + B * v‖ := hvle
        _ = ‖productPhaseBilinear (Function.update z₁ j₀ v) w M‖ := by rw [hAB v]

/-- **Multilinear dominance**: if `S : Finset ℂ` is nonempty and its convex hull contains the
closed unit disk, then for every `M : Matrix (Fin k) (Fin k) (ZMod 2)` there exist vertices
`z, w : Fin k → ℂ` with entries in `S` such that `Λ(M) ≤ ‖I(z, w; M)‖`. -/
theorem productPhaseLambda_le_max_of_unitDisk_subset {k : ℕ} {S : Finset ℂ} (hS : S.Nonempty)
    (hcov : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ζ ∈ convexHull ℝ (S : Set ℂ))
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    ∃ z w : Fin k → ℂ, (∀ j, z j ∈ S) ∧ (∀ i, w i ∈ S) ∧
      productPhaseLambda M ≤ ‖productPhaseBilinear z w M‖ := by
  let P : Finset ((Fin k → ℂ) × (Fin k → ℂ)) :=
    Fintype.piFinset (fun _ : Fin k => S) ×ˢ Fintype.piFinset (fun _ : Fin k => S)
  have hPne : P.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hS
    exact ⟨(fun _ => v₀, fun _ => v₀),
      mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun _ => hv₀,
        Fintype.mem_piFinset.mpr fun _ => hv₀⟩⟩
  obtain ⟨⟨z₀, w₀⟩, hzw₀, hmax⟩ :=
    P.exists_max_image (fun p => ‖productPhaseBilinear p.1 p.2 M‖) hPne
  have hzw₀_mem := mem_product.mp hzw₀
  refine ⟨z₀, w₀, Fintype.mem_piFinset.mp hzw₀_mem.1, Fintype.mem_piFinset.mp hzw₀_mem.2, ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨α, β⟩, rfl⟩
  obtain ⟨z', hz'S, _, hle1⟩ := multilinear_replace_left hS hcov M
    (fun i => Complex.exp ((β i : ℂ) * Complex.I)) k le_rfl
    (fun j => Complex.exp ((α j : ℂ) * Complex.I))
    (fun j => (Complex.norm_exp_ofReal_mul_I (α j)).le)
  obtain ⟨w', hw'S, _, hle2⟩ := multilinear_replace_left hS hcov Mᵀ z' k le_rfl
    (fun i => Complex.exp ((β i : ℂ) * Complex.I))
    (fun i => (Complex.norm_exp_ofReal_mul_I (β i)).le)
  rw [productPhaseBilinear_transpose, productPhaseBilinear_transpose] at hle2
  have hmem : (z', w') ∈ P :=
    mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => hz'S j j.isLt,
      Fintype.mem_piFinset.mpr fun i => hw'S i i.isLt⟩
  exact (hle1.trans hle2).trans (hmax (z', w') hmem)

/-! ### 3. Regular circumscribed `L`-gon (`L ≥ 12`) -/

/-- Ideal scaled regular `L`-gon vertex `u_j = (1 + 1 / L²) * exp(2πi j / L) / cos(π / L)`. -/
@[expose] noncomputable def idealRegularVertex (L : ℕ) (j : Fin L) : ℂ :=
  (((1 + 1 / (L : ℝ) ^ 2) / Real.cos (Real.pi / L) : ℝ) : ℂ) *
    Complex.exp (((2 * Real.pi * (j.val : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I)

private theorem cos_pi_div_pos {L : ℕ} (hL : 12 ≤ L) : 0 < Real.cos (Real.pi / L) := by
  have hLpos : (0 : ℝ) < L := by positivity
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have : 0 < Real.pi / L := div_pos Real.pi_pos hLpos; linarith [Real.pi_pos]
  · rw [div_lt_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 2)]
    have hL2 : (2 : ℝ) < L := by exact_mod_cast (by omega : 2 < L)
    nlinarith [Real.pi_pos]

private theorem exists_angle_close_regular {L : ℕ} (hL : 12 ≤ L) (θ : ℝ) :
    ∃ (j : Fin L) (m : ℤ),
      |2 * Real.pi * (j.val : ℝ) / L - (θ + 2 * Real.pi * m)| ≤ Real.pi / L := by
  have hLpos : (0 : ℝ) < L := by positivity
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set x : ℝ := θ * L / (2 * Real.pi)
  set n : ℤ := round x
  have hnx : |(n : ℝ) - x| ≤ 1 / 2 := by
    have := abs_sub_round x; rwa [abs_sub_comm] at this
  set r : ℤ := n % (L : ℤ)
  set q : ℤ := n / (L : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg n (by omega)
  have hrL : r < (L : ℤ) := Int.emod_lt_of_pos n (by omega)
  have hn_eq : n = r + (L : ℤ) * q := (Int.emod_add_mul_ediv n (L : ℤ)).symm
  refine ⟨⟨r.toNat, by omega⟩, -q, ?_⟩
  have hrcast : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr0
  rw [hrcast]
  have hdiff : 2 * Real.pi * (r : ℝ) / L - (θ + 2 * Real.pi * ((-q : ℤ) : ℝ)) =
      (2 * Real.pi / L) * ((n : ℝ) - x) := by
    have hncast : (n : ℝ) = (r : ℝ) + (L : ℝ) * (q : ℝ) := by exact_mod_cast hn_eq
    push_cast [x]; rw [hncast]; field_simp [hLpos.ne', Real.pi_pos.ne']; ring
  rw [hdiff, abs_mul, abs_of_pos (div_pos h2pi hLpos)]
  calc 2 * Real.pi / L * |(n : ℝ) - x| ≤ 2 * Real.pi / L * (1 / 2) :=
        mul_le_mul_of_nonneg_left hnx (by positivity)
    _ = Real.pi / L := by ring

/-- **Unit-disk containment (regular `L`-gon)**: any `1 / (4 L²)`-perturbation of the scaled
regular `L`-gon (`L ≥ 12`) covers the closed unit disk in its convex hull. -/
theorem norm_le_one_mem_convexHull_regular {L : ℕ} (hL : 12 ≤ L) {v : Fin L → ℂ}
    (hv : ∀ j : Fin L, ‖v j - idealRegularVertex L j‖ ≤ 1 / (4 * (L : ℝ) ^ 2))
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : ζ ∈ convexHull ℝ (Finset.univ.image v : Set ℂ) := by
  have hLpos : (0 : ℝ) < L := by positivity
  have hcos_pos := cos_pi_div_pos hL
  refine mem_convexHull_of_support_gt_one
    ((Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩).image v) (fun ω hω => ?_) hζ
  have hω_eq : ω = Complex.exp ((Complex.arg ω : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I ω; rw [hω, Complex.ofReal_one, one_mul] at this
    exact this.symm
  obtain ⟨j, m, hclose⟩ := exists_angle_close_regular hL (Complex.arg ω)
  refine ⟨v j, Finset.mem_image_of_mem v (mem_univ j), ?_⟩
  have hu : 1 + 1 / (L : ℝ) ^ 2 ≤ (starRingEnd ℂ ω * idealRegularVertex L j).re := by
    have hexp : starRingEnd ℂ ω *
        Complex.exp (((2 * Real.pi * (j.val : ℝ) / L : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * (j.val : ℝ) / L - (Complex.arg ω + 2 * Real.pi * m) : ℝ) : ℂ) *
          Complex.I) := by
      conv_lhs => rw [hω_eq]
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      have hper : Complex.exp (((-(2 * Real.pi * m) : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [show ((-(2 * Real.pi * m) : ℝ) : ℂ) * Complex.I =
            ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I (-m)
      rw [← mul_one (Complex.exp _), ← hper, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hre : (starRingEnd ℂ ω * idealRegularVertex L j).re =
        (1 + 1 / (L : ℝ) ^ 2) / Real.cos (Real.pi / L) *
          Real.cos (2 * Real.pi * (j.val : ℝ) / L - (Complex.arg ω + 2 * Real.pi * m)) := by
      unfold idealRegularVertex
      rw [mul_left_comm, Complex.re_ofReal_mul, hexp, Complex.exp_ofReal_mul_I_re]
    rw [hre]
    have hcos_le : Real.cos (Real.pi / L) ≤
        Real.cos (2 * Real.pi * (j.val : ℝ) / L - (Complex.arg ω + 2 * Real.pi * m)) := by
      have hpiL : Real.pi / L ≤ Real.pi :=
        div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ L))
      rw [← Real.cos_abs (2 * Real.pi * (j.val : ℝ) / L - (Complex.arg ω + 2 * Real.pi * m))]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, hclose.trans hpiL⟩ ⟨by positivity, hpiL⟩ hclose
    have h1 : 1 ≤ Real.cos (2 * Real.pi * (j.val : ℝ) / L - (Complex.arg ω + 2 * Real.pi * m)) /
        Real.cos (Real.pi / L) := (one_le_div hcos_pos).mpr hcos_le
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact le_mul_of_one_le_right (by positivity) h1
  have hpert : |(starRingEnd ℂ ω * (v j - idealRegularVertex L j)).re| ≤
      1 / (4 * (L : ℝ) ^ 2) := by
    calc |(starRingEnd ℂ ω * (v j - idealRegularVertex L j)).re|
        ≤ ‖starRingEnd ℂ ω * (v j - idealRegularVertex L j)‖ := Complex.abs_re_le_norm _
      _ = ‖v j - idealRegularVertex L j‖ := by rw [norm_mul, Complex.norm_conj, hω, one_mul]
      _ ≤ 1 / (4 * (L : ℝ) ^ 2) := hv j
  have hsplit : (starRingEnd ℂ ω * v j).re =
      (starRingEnd ℂ ω * idealRegularVertex L j).re +
        (starRingEnd ℂ ω * (v j - idealRegularVertex L j)).re := by
    rw [← Complex.add_re, ← mul_add, add_sub_cancel]
  have hlow := (abs_le.mp hpert).1
  have hq : 1 / (4 * (L : ℝ) ^ 2) = (1 / 4) * (1 / (L : ℝ) ^ 2) := by ring
  have hinv_pos : (0 : ℝ) < 1 / (L : ℝ) ^ 2 := by positivity
  linarith

/-- **Vertex modulus bound (regular `L`-gon)**: every `1 / (4 L²)`-perturbation of the scaled
regular `L`-gon (`L ≥ 12`) has modulus at most `exp(12 / L²)`. -/
theorem norm_regular_vertex_le_exp {L : ℕ} (hL : 12 ≤ L) {v : Fin L → ℂ}
    (hv : ∀ j : Fin L, ‖v j - idealRegularVertex L j‖ ≤ 1 / (4 * (L : ℝ) ^ 2)) (j : Fin L) :
    ‖v j‖ ≤ Real.exp (12 / (L : ℝ) ^ 2) := by
  have hLpos : (0 : ℝ) < L := by positivity
  have hL12 : (12 : ℝ) ≤ L := by exact_mod_cast hL
  set φ : ℝ := Real.pi / L
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hφ_le : φ ≤ 3.15 / 12 := by
    dsimp only [φ]; rw [div_le_div_iff₀ hLpos (by norm_num)]; nlinarith
  have hcos_inv : (Real.cos φ)⁻¹ ≤ Real.exp (φ ^ 2) := by
    have h1 : 1 - φ ^ 2 / 2 ≤ Real.cos φ := Real.one_sub_sq_div_two_le_cos
    have h2 : 0 < 1 - φ ^ 2 / 2 := by nlinarith [div_pos Real.pi_pos hLpos]
    have h3 : 1 ≤ (1 - φ ^ 2 / 2) * Real.exp (φ ^ 2) := by
      have hφ2 : φ ^ 2 ≤ 1 := by nlinarith [div_pos Real.pi_pos hLpos]
      have hmul : 1 ≤ (1 - φ ^ 2 / 2) * (1 + φ ^ 2) := by nlinarith [sq_nonneg φ]
      exact hmul.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (φ ^ 2)]) h2.le)
    exact (inv_anti₀ h2 h1).trans ((inv_le_iff_one_le_mul₀' h2).mpr h3)
  have hu_norm : ‖idealRegularVertex L j‖ = (1 + 1 / (L : ℝ) ^ 2) / Real.cos φ := by
    unfold idealRegularVertex
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (by positivity) (cos_pi_div_pos hL))]
  have htri : ‖v j‖ ≤ ‖idealRegularVertex L j‖ + 1 / (4 * (L : ℝ) ^ 2) := by
    have h1 := norm_add_le (idealRegularVertex L j) (v j - idealRegularVertex L j)
    rw [add_sub_cancel] at h1; linarith [hv j]
  have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
  have hu_exp : ‖idealRegularVertex L j‖ ≤ Real.exp ((1 + Real.pi ^ 2) / (L : ℝ) ^ 2) := by
    rw [hu_norm, div_eq_mul_inv]
    calc (1 + 1 / (L : ℝ) ^ 2) * (Real.cos φ)⁻¹
        ≤ Real.exp (1 / (L : ℝ) ^ 2) * Real.exp (φ ^ 2) :=
          mul_le_mul (by linarith [Real.add_one_le_exp (1 / (L : ℝ) ^ 2)]) hcos_inv
            (inv_nonneg.mpr (cos_pi_div_pos hL).le) (Real.exp_pos _).le
      _ = Real.exp ((1 + Real.pi ^ 2) / (L : ℝ) ^ 2) := by
          rw [← Real.exp_add]; congr 1; dsimp only [φ]; field_simp [hLpos.ne']
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((1 + Real.pi ^ 2) / (L : ℝ) ^ 2) :=
    Real.one_le_exp (by positivity)
  have hq_nn : (0 : ℝ) ≤ 1 / (4 * (L : ℝ) ^ 2) := by positivity
  calc ‖v j‖ ≤ Real.exp ((1 + Real.pi ^ 2) / (L : ℝ) ^ 2) + 1 / (4 * (L : ℝ) ^ 2) := by linarith
    _ ≤ Real.exp ((1 + Real.pi ^ 2) / (L : ℝ) ^ 2) * (1 + 1 / (4 * (L : ℝ) ^ 2)) := by nlinarith
    _ ≤ Real.exp ((1 + Real.pi ^ 2) / (L : ℝ) ^ 2) * Real.exp (1 / (4 * (L : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 / (4 * (L : ℝ) ^ 2))])
          (Real.exp_pos _).le
    _ = Real.exp ((1 + Real.pi ^ 2 + 1 / 4) / (L : ℝ) ^ 2) := by
        rw [← Real.exp_add]; congr 1; field_simp [hLpos.ne']
    _ ≤ Real.exp (12 / (L : ℝ) ^ 2) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- **Multilinear dominance (regular `L`-gon)**: multilinear dominance over any
`1 / (4 L²)`-perturbation of the regular `L`-gon (`L ≥ 12`). -/
theorem productPhaseLambda_le_max_regular {L k : ℕ} (hL : 12 ≤ L) {v : Fin L → ℂ}
    (hv : ∀ j : Fin L, ‖v j - idealRegularVertex L j‖ ≤ 1 / (4 * (L : ℝ) ^ 2))
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    ∃ z w : Fin k → Fin L,
      productPhaseLambda M ≤ ‖productPhaseBilinear (fun j => v (z j)) (fun i => v (w i)) M‖ := by
  obtain ⟨z', w', hz', hw', hle⟩ := productPhaseLambda_le_max_of_unitDisk_subset
    ((Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩).image v)
    (fun ζ hζ => norm_le_one_mem_convexHull_regular hL hv hζ) M
  choose z hz using fun j => Finset.mem_image.mp (hz' j)
  choose w hw using fun i => Finset.mem_image.mp (hw' i)
  refine ⟨z, w, ?_⟩
  have hzeq : (fun j => v (z j)) = z' := funext fun j => (hz j).2
  have hweq : (fun i => v (w i)) = w' := funext fun i => (hw i).2
  rwa [hzeq, hweq]

/-! ### 4. Explicit integer-division dyadic stereographic polygon (`L ≥ 20`) -/

/-- Dyadic bit precision `b = 2 * Nat.clog 2 L + 4`. -/
@[expose] def dyadicPrecision (L : ℕ) : ℕ :=
  2 * Nat.clog 2 L + 4

/-- Dyadic denominator `D = 2 ^ dyadicPrecision L`. -/
@[expose] def dyadicScale (L : ℕ) : ℕ :=
  2 ^ dyadicPrecision L

/-- First-quadrant tangent intersection vertex `(hx, hy)` in `ℕ × ℕ`, scaled by `D = dyadicScale L`
and inflated by `1 + 1 / L²` via pure natural-number floor division. -/
@[expose] def stereographicQuadPair (L j : ℕ) : ℕ × ℕ :=
  let m := L / 4
  let D := dyadicScale L
  let den := L ^ 2 * (m ^ 2 + j * (j + 1))
  (D * (L ^ 2 + 1) * (m ^ 2 - j * (j + 1)) / den,
   D * (L ^ 2 + 1) * (m * (2 * j + 1)) / den)

/-- Explicit Gaussian-integer coordinates `(re, im) ∈ ℤ × ℤ` of vertex `idx < 4 * (L / 4)` of the
dyadic circumscribed polygon (rotated across the four quadrants by `1, i, -1, -i`). -/
@[expose] def stereographicDyadicInt (L : ℕ) (idx : Fin (4 * (L / 4))) : ℤ × ℤ :=
  let m := L / 4
  let q := idx.val / m
  let j := idx.val % m
  let p := stereographicQuadPair L j
  match q with
  | 0 => (p.1, p.2)
  | 1 => (-(p.2 : ℤ), p.1)
  | 2 => (-(p.1 : ℤ), -(p.2 : ℤ))
  | _ => (p.2, -(p.1 : ℤ))

/-- Complex dyadic vertex `(re + i * im) / dyadicScale L`. -/
@[expose] noncomputable def stereographicDyadicVertex (L : ℕ) (idx : Fin (4 * (L / 4))) : ℂ :=
  let p := stereographicDyadicInt L idx
  (((p.1 : ℝ) / (dyadicScale L : ℝ)) : ℂ) +
    (((p.2 : ℝ) / (dyadicScale L : ℝ)) : ℂ) * Complex.I

private theorem sixteen_mul_sq_le_dyadicScale (L : ℕ) : 16 * L ^ 2 ≤ dyadicScale L := by
  unfold dyadicScale dyadicPrecision
  rw [pow_add, show 2 ^ 4 = 16 by decide, mul_comm _ 16, mul_comm 2, pow_mul]
  exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two L) 2)

private theorem stereographic_exact_dot {m jn : ℕ} (hm : 0 < m)
    {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1)
    (ha : (jn : ℝ) / m ≤ s / (1 + c)) (hb : s / (1 + c) ≤ ((jn + 1 : ℕ) : ℝ) / m) :
    let a : ℝ := (jn : ℝ) / m
    let b : ℝ := ((jn + 1 : ℕ) : ℝ) / m
    1 ≤ c * ((1 - a * b) / (1 + a * b)) + s * ((a + b) / (1 + a * b)) := by
  intro a b
  set t : ℝ := s / (1 + c)
  have hc_eq : c = (1 - t ^ 2) / (1 + t ^ 2) := by
    dsimp only [t]; field_simp [show 1 + c ≠ 0 by linarith]; nlinarith
  have hs_eq : s = 2 * t / (1 + t ^ 2) := by
    dsimp only [t]; field_simp [show 1 + c ≠ 0 by linarith]; nlinarith
  have hab_nn : 0 ≤ a * b := by dsimp only [a, b]; positivity
  have hden1 : 0 < 1 + t ^ 2 := by positivity
  have hden2 : 0 < 1 + a * b := by linarith
  rw [hc_eq, hs_eq]
  have hid : (1 - t ^ 2) / (1 + t ^ 2) * ((1 - a * b) / (1 + a * b)) +
      2 * t / (1 + t ^ 2) * ((a + b) / (1 + a * b)) =
      1 + 2 * (t - a) * (b - t) / ((1 + t ^ 2) * (1 + a * b)) := by
    field_simp [hden1.ne', hden2.ne']; ring
  rw [hid]
  have hnn : 0 ≤ 2 * (t - a) * (b - t) / ((1 + t ^ 2) * (1 + a * b)) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
      (mul_pos hden1 hden2).le
  linarith

private theorem stereographic_floor_ge {L jn : ℕ} (hL : 20 ≤ L) (hjn : jn < L / 4) :
    let m : ℕ := L / 4
    let a : ℝ := (jn : ℝ) / m
    let b : ℝ := ((jn + 1 : ℕ) : ℝ) / m
    (1 + 1 / (L : ℝ) ^ 2) * ((1 - a * b) / (1 + a * b)) - 1 / (dyadicScale L : ℝ) ≤
      ((stereographicQuadPair L jn).1 : ℝ) / (dyadicScale L : ℝ) ∧
    (1 + 1 / (L : ℝ) ^ 2) * ((a + b) / (1 + a * b)) - 1 / (dyadicScale L : ℝ) ≤
      ((stereographicQuadPair L jn).2 : ℝ) / (dyadicScale L : ℝ) := by
  intro m a b
  have hm5 : 5 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hL_pos : (0 : ℝ) < L := by positivity
  have hD_pos : (0 : ℝ) < dyadicScale L := by unfold dyadicScale; positivity
  have hj_sq : jn * (jn + 1) ≤ m ^ 2 := by have : jn + 1 ≤ m := hjn; nlinarith
  let den : ℕ := L ^ 2 * (m ^ 2 + jn * (jn + 1))
  have hden_pos : (0 : ℝ) < den := by dsimp only [den]; positivity
  have hfloor (num : ℕ) : (num : ℝ) / ((den : ℝ) * (dyadicScale L : ℝ)) -
      1 / (dyadicScale L : ℝ) ≤ ((num / den : ℕ) : ℝ) / (dyadicScale L : ℝ) := by
    have hrem : num < (num / den + 1) * den := by
      have h1 := Nat.div_add_mod num den
      have h2 := Nat.mod_lt num (by dsimp only [den]; positivity : 0 < den)
      nlinarith
    have hrem_r : (num : ℝ) ≤ (((num / den : ℕ) : ℝ) + 1) * (den : ℝ) := by exact_mod_cast hrem.le
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ (mul_pos hden_pos hD_pos) hD_pos]
    nlinarith
  have hsub_cast : ((m ^ 2 - jn * (jn + 1) : ℕ) : ℝ) = (m : ℝ) ^ 2 - (jn : ℝ) * ((jn : ℝ) + 1) := by
    rw [Nat.cast_sub hj_sq]; push_cast; ring
  have hden_ne : (m : ℝ) ^ 2 + (jn : ℝ) * ((jn : ℝ) + 1) ≠ 0 := by positivity
  have hux : (1 + 1 / (L : ℝ) ^ 2) * ((1 - a * b) / (1 + a * b)) =
      ((dyadicScale L * (L ^ 2 + 1) * (m ^ 2 - jn * (jn + 1)) : ℕ) : ℝ) /
        ((den : ℝ) * (dyadicScale L : ℝ)) := by
    dsimp only [den, a, b]; rw [Nat.cast_mul, Nat.cast_mul, hsub_cast]; push_cast
    field_simp [hL_pos.ne', hm_pos.ne', hD_pos.ne', hden_ne]
  have huy : (1 + 1 / (L : ℝ) ^ 2) * ((a + b) / (1 + a * b)) =
      ((dyadicScale L * (L ^ 2 + 1) * (m * (2 * jn + 1)) : ℕ) : ℝ) /
        ((den : ℝ) * (dyadicScale L : ℝ)) := by
    dsimp only [den, a, b]; push_cast
    field_simp [hL_pos.ne', hm_pos.ne', hD_pos.ne', hden_ne]; ring
  rw [hux, huy]
  exact ⟨hfloor _, hfloor _⟩

private theorem stereographic_first_quadrant_support {L : ℕ} (hL : 20 ≤ L) {c s : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ j : Fin (L / 4),
      (1 : ℝ) < c * ((stereographicQuadPair L j.val).1 : ℝ) / (dyadicScale L : ℝ) +
        s * ((stereographicQuadPair L j.val).2 : ℝ) / (dyadicScale L : ℝ) := by
  let m : ℕ := L / 4
  have hm5 : 5 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hD_pos : (0 : ℝ) < dyadicScale L := by unfold dyadicScale; positivity
  have hD_ge : 16 * (L : ℝ) ^ 2 ≤ (dyadicScale L : ℝ) := by
    exact_mod_cast sixteen_mul_sq_le_dyadicScale L
  set t : ℝ := s / (1 + c)
  have ht0 : 0 ≤ t := div_nonneg hs (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by nlinarith)
  set jn : ℕ := min (m - 1) ⌊(m : ℝ) * t⌋₊
  have hjn_lt : jn < m := by omega
  refine ⟨⟨jn, hjn_lt⟩, ?_⟩
  have ha : (jn : ℝ) / m ≤ t := by
    rw [div_le_iff₀ hm_pos, mul_comm]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg hm_pos.le ht0))
  have hb : t ≤ ((jn + 1 : ℕ) : ℝ) / m := by
    rw [le_div_iff₀ hm_pos, mul_comm]
    by_cases hfl : m - 1 ≤ ⌊(m : ℝ) * t⌋₊
    · have : jn = m - 1 := min_eq_left hfl
      have hm1 : ((jn + 1 : ℕ) : ℝ) = m := by exact_mod_cast (by omega : jn + 1 = m)
      rw [hm1]; nlinarith
    · have : jn = ⌊(m : ℝ) * t⌋₊ := min_eq_right (by omega)
      rw [this, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one ((m : ℝ) * t)).le
  have hdot := stereographic_exact_dot (by omega) hc hs hcs ha hb
  obtain ⟨hpx, hpy⟩ := stereographic_floor_ge hL hjn_lt
  have hcs_le : c + s ≤ 2 := by nlinarith [sq_nonneg (c - s)]
  have herr : (c + s) / (dyadicScale L : ℝ) < 1 / (L : ℝ) ^ 2 := by
    rw [div_lt_div_iff₀ hD_pos (by positivity)]; nlinarith
  have h1 := mul_le_mul_of_nonneg_left hpx hc
  have h2 := mul_le_mul_of_nonneg_left hpy hs
  rw [mul_div_assoc, mul_div_assoc]
  have hscale : 1 + 1 / (L : ℝ) ^ 2 ≤
      c * ((1 + 1 / (L : ℝ) ^ 2) *
        ((1 - (jn : ℝ) / (L / 4 : ℕ) * (((jn + 1 : ℕ) : ℝ) / (L / 4 : ℕ))) /
          (1 + (jn : ℝ) / (L / 4 : ℕ) * (((jn + 1 : ℕ) : ℝ) / (L / 4 : ℕ))))) +
      s * ((1 + 1 / (L : ℝ) ^ 2) *
        (((jn : ℝ) / (L / 4 : ℕ) + ((jn + 1 : ℕ) : ℝ) / (L / 4 : ℕ)) /
          (1 + (jn : ℝ) / (L / 4 : ℕ) * (((jn + 1 : ℕ) : ℝ) / (L / 4 : ℕ))))) := by
    have hfac : ∀ u v : ℝ, c * ((1 + 1 / (L : ℝ) ^ 2) * u) + s * ((1 + 1 / (L : ℝ) ^ 2) * v) =
        (1 + 1 / (L : ℝ) ^ 2) * (c * u + s * v) := fun u v => by ring
    rw [hfac]; exact le_mul_of_one_le_right (by positivity) hdot
  have hcsD : c * (1 / (dyadicScale L : ℝ)) + s * (1 / (dyadicScale L : ℝ)) =
      (c + s) / (dyadicScale L : ℝ) := by ring
  dsimp only
  linarith

/-- **Explicit dyadic stereographic polygon containment (`L ≥ 20`)**: the convex hull of
`stereographicDyadicVertex L` contains the closed unit disk `{ζ : ℂ | ‖ζ‖ ≤ 1}`. -/
theorem norm_le_one_mem_convexHull_stereographic {L : ℕ} (hL : 20 ≤ L) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ζ ∈ convexHull ℝ (Finset.univ.image (stereographicDyadicVertex L) : Set ℂ) := by
  let m : ℕ := L / 4
  have hm_pos : 0 < m := by omega
  refine mem_convexHull_of_support_gt_one
    ((Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩).image _) (fun ω hω => ?_) hζ
  have hnormSq : ω.re ^ 2 + ω.im ^ 2 = 1 := by
    have h1 := Complex.sq_norm ω; rw [hω, one_pow, Complex.normSq_apply] at h1; nlinarith
  have hquad : ∃ (q : Fin 4) (c s : ℝ), 0 ≤ c ∧ 0 ≤ s ∧ c ^ 2 + s ^ 2 = 1 ∧
      ∀ (a b : ℝ),
        (starRingEnd ℂ ω *
          (((match q.val with
            | 0 => (a, b) | 1 => (-b, a) | 2 => (-a, -b) | _ => (b, -a)).1 : ℂ) +
           ((match q.val with
            | 0 => (a, b) | 1 => (-b, a) | 2 => (-a, -b) | _ => (b, -a)).2 : ℂ) * Complex.I)).re =
          c * a + s * b := by
    by_cases hre : 0 ≤ ω.re <;> by_cases him : 0 ≤ ω.im
    · exact ⟨⟨0, by decide⟩, ω.re, ω.im, hre, him, hnormSq, fun a b => by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]⟩
    · exact ⟨⟨3, by decide⟩, -ω.im, ω.re, by linarith, hre, by nlinarith, fun a b => by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring⟩
    · exact ⟨⟨1, by decide⟩, ω.im, -ω.re, him, by linarith, by nlinarith, fun a b => by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring⟩
    · exact ⟨⟨2, by decide⟩, -ω.re, -ω.im, by linarith, by linarith, by nlinarith, fun a b => by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring⟩
  obtain ⟨q, c, s, hc, hs, hcs, hrot⟩ := hquad
  obtain ⟨j, hgt⟩ := stereographic_first_quadrant_support hL hc hs hcs
  have hidx_lt : q.val * m + j.val < 4 * (L / 4) := by
    dsimp only [m]
    have hq3 : q.val ≤ 3 := Nat.le_of_lt_succ q.isLt
    have hj_lt : j.val < L / 4 := j.isLt
    nlinarith
  let idx : Fin (4 * (L / 4)) := ⟨q.val * m + j.val, hidx_lt⟩
  refine ⟨stereographicDyadicVertex L idx, Finset.mem_image_of_mem _ (mem_univ idx), ?_⟩
  have hq_eq : idx.val / m = q.val := by
    dsimp only [idx]
    rw [mul_comm q.val m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt j.isLt, add_zero]
  have hj_eq : idx.val % m = j.val := by
    dsimp only [idx]; rw [mul_comm q.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hval : (starRingEnd ℂ ω * stereographicDyadicVertex L idx).re =
      c * ((stereographicQuadPair L j.val).1 : ℝ) / (dyadicScale L : ℝ) +
        s * ((stereographicQuadPair L j.val).2 : ℝ) / (dyadicScale L : ℝ) := by
    have hspec := hrot (((stereographicQuadPair L j.val).1 : ℝ) / (dyadicScale L : ℝ))
      (((stereographicQuadPair L j.val).2 : ℝ) / (dyadicScale L : ℝ))
    rw [mul_div_assoc, mul_div_assoc, ← hspec]
    congr 2
    unfold stereographicDyadicVertex stereographicDyadicInt
    dsimp only
    rw [show idx.val / (L / 4) = q.val from hq_eq, show idx.val % (L / 4) = j.val from hj_eq]
    fin_cases q <;> simp [neg_div]
  linarith

private theorem stereographic_params_pos {L j : ℕ} (hL : 20 ≤ L) (hj : j < L / 4) :
    (0 : ℝ) < (L / 4 : ℕ) ∧ (0 : ℝ) < L ∧ (0 : ℝ) < dyadicScale L ∧
      j * (j + 1) ≤ (L / 4) ^ 2 ∧
      (0 : ℝ) < (L ^ 2 * ((L / 4) ^ 2 + j * (j + 1)) : ℕ) := by
  have hm5 : 5 ≤ L / 4 := by omega
  have hj_sq : j * (j + 1) ≤ (L / 4) ^ 2 := by have : j + 1 ≤ L / 4 := hj; nlinarith
  exact ⟨by positivity, by positivity, by unfold dyadicScale; positivity, hj_sq, by positivity⟩

private theorem norm_sq_stereographic_quad_le {L j : ℕ} (hL : 20 ≤ L) (hj : j < L / 4) :
    (((stereographicQuadPair L j).1 : ℝ) / (dyadicScale L : ℝ)) ^ 2 +
      (((stereographicQuadPair L j).2 : ℝ) / (dyadicScale L : ℝ)) ^ 2 ≤
      (1 + 1 / (L : ℝ) ^ 2) ^ 2 * (1 + 1 / ((L / 4 : ℕ) : ℝ) ^ 2) := by
  let m : ℕ := L / 4
  obtain ⟨hm_pos, hL_pos, hD_pos, hj_sq, hden_pos⟩ := stereographic_params_pos hL hj
  let den : ℕ := L ^ 2 * (m ^ 2 + j * (j + 1))
  have hdiv_le (num : ℕ) : ((num / den : ℕ) : ℝ) / (dyadicScale L : ℝ) ≤
      (num : ℝ) / ((den : ℝ) * (dyadicScale L : ℝ)) := by
    rw [div_le_div_iff₀ hD_pos (mul_pos hden_pos hD_pos)]
    have h1 : ((num / den : ℕ) : ℝ) * (den : ℝ) ≤ (num : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self num den
    nlinarith
  have hx_le := hdiv_le (dyadicScale L * (L ^ 2 + 1) * (m ^ 2 - j * (j + 1)))
  have hy_le := hdiv_le (dyadicScale L * (L ^ 2 + 1) * (m * (2 * j + 1)))
  have hsq1 : (((stereographicQuadPair L j).1 : ℝ) / (dyadicScale L : ℝ)) ^ 2 +
      (((stereographicQuadPair L j).2 : ℝ) / (dyadicScale L : ℝ)) ^ 2 ≤
      (((dyadicScale L * (L ^ 2 + 1) * (m ^ 2 - j * (j + 1)) : ℕ) : ℝ) /
        ((den : ℝ) * (dyadicScale L : ℝ))) ^ 2 +
      (((dyadicScale L * (L ^ 2 + 1) * (m * (2 * j + 1)) : ℕ) : ℝ) /
        ((den : ℝ) * (dyadicScale L : ℝ))) ^ 2 :=
    add_le_add (pow_le_pow_left₀ (by positivity) hx_le 2)
      (pow_le_pow_left₀ (by positivity) hy_le 2)
  refine hsq1.trans ?_
  have hsub_cast : ((m ^ 2 - j * (j + 1) : ℕ) : ℝ) = (m : ℝ) ^ 2 - (j : ℝ) * ((j : ℝ) + 1) := by
    rw [Nat.cast_sub hj_sq]; push_cast; ring
  have hden_ne : (m : ℝ) ^ 2 + (j : ℝ) * ((j : ℝ) + 1) ≠ 0 := by positivity
  have halg : (((dyadicScale L * (L ^ 2 + 1) * (m ^ 2 - j * (j + 1)) : ℕ) : ℝ) /
        ((den : ℝ) * (dyadicScale L : ℝ))) ^ 2 +
      (((dyadicScale L * (L ^ 2 + 1) * (m * (2 * j + 1)) : ℕ) : ℝ) /
        ((den : ℝ) * (dyadicScale L : ℝ))) ^ 2 =
      (1 + 1 / (L : ℝ) ^ 2) ^ 2 *
        (1 + (m : ℝ) ^ 2 / ((m : ℝ) ^ 2 + (j : ℝ) * ((j : ℝ) + 1)) ^ 2) := by
    dsimp only [den]; rw [Nat.cast_mul, Nat.cast_mul, hsub_cast]; push_cast
    field_simp [hL_pos.ne', hm_pos.ne', hD_pos.ne', hden_ne]; ring
  rw [halg]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hfrac : (m : ℝ) ^ 2 / ((m : ℝ) ^ 2 + (j : ℝ) * ((j : ℝ) + 1)) ^ 2 ≤ 1 / (m : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hjj : (0 : ℝ) ≤ (j : ℝ) * ((j : ℝ) + 1) := by positivity
    nlinarith
  linarith

/-- **Explicit dyadic stereographic modulus bound (`L ≥ 20`)**: every vertex has modulus at most
`exp(12 / L²)`. -/
theorem norm_stereographic_vertex_le_exp {L : ℕ} (hL : 20 ≤ L) (idx : Fin (4 * (L / 4))) :
    ‖stereographicDyadicVertex L idx‖ ≤ Real.exp (12 / (L : ℝ) ^ 2) := by
  let m : ℕ := L / 4
  have hm5 : 5 ≤ m := by omega
  let j : ℕ := idx.val % m
  have hj_lt : j < m := Nat.mod_lt _ (by omega)
  have hnorm_sq : ‖stereographicDyadicVertex L idx‖ ^ 2 =
      (((stereographicQuadPair L j).1 : ℝ) / (dyadicScale L : ℝ)) ^ 2 +
        (((stereographicQuadPair L j).2 : ℝ) / (dyadicScale L : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold stereographicDyadicVertex stereographicDyadicInt
    dsimp only
    have hidx_lt : idx.val < m * 4 := by
      have h := idx.isLt
      change idx.val < (L / 4) * 4
      omega
    have hq_lt : idx.val / m < 4 := Nat.div_lt_of_lt_mul hidx_lt
    generalize hq_def : idx.val / m = q at hq_lt ⊢
    have hq4 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases hq4 with rfl | rfl | rfl | rfl <;> simp [neg_div, j] <;> ring
  have hL2_le : (L : ℝ) ^ 2 ≤ 22 * (m : ℝ) ^ 2 := by
    have hLm : (L : ℝ) ≤ 4 * (m : ℝ) + 3 := by exact_mod_cast (by omega : L ≤ 4 * m + 3)
    have hm5r : (5 : ℝ) ≤ m := by exact_mod_cast hm5
    nlinarith
  have hexp_sq : ‖stereographicDyadicVertex L idx‖ ^ 2 ≤ Real.exp (12 / (L : ℝ) ^ 2) ^ 2 := by
    calc ‖stereographicDyadicVertex L idx‖ ^ 2
        ≤ (1 + 1 / (L : ℝ) ^ 2) ^ 2 * (1 + 1 / (m : ℝ) ^ 2) :=
          hnorm_sq ▸ norm_sq_stereographic_quad_le hL hj_lt
      _ ≤ Real.exp (1 / (L : ℝ) ^ 2) ^ 2 * Real.exp (1 / (m : ℝ) ^ 2) := by
          gcongr <;> linarith [Real.add_one_le_exp (1 / (L : ℝ) ^ 2),
            Real.add_one_le_exp (1 / (m : ℝ) ^ 2)]
      _ = Real.exp (2 / (L : ℝ) ^ 2 + 1 / (m : ℝ) ^ 2) := by
          rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (24 / (L : ℝ) ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have h1m : 1 / (m : ℝ) ^ 2 ≤ 22 / (L : ℝ) ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
          have h24 : 24 / (L : ℝ) ^ 2 = 2 / (L : ℝ) ^ 2 + 22 / (L : ℝ) ^ 2 := by ring
          linarith
      _ = Real.exp (12 / (L : ℝ) ^ 2) ^ 2 := by
          rw [sq (Real.exp _), ← Real.exp_add]; congr 1; ring
  exact le_of_sq_le_sq hexp_sq (Real.exp_pos _).le

/-- **Multilinear dominance over the explicit dyadic stereographic polygon (`L ≥ 20`)**. -/
theorem productPhaseLambda_le_max_stereographic {L k : ℕ} (hL : 20 ≤ L)
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    ∃ z w : Fin k → Fin (4 * (L / 4)),
      productPhaseLambda M ≤
        ‖productPhaseBilinear (fun j => stereographicDyadicVertex L (z j))
          (fun i => stereographicDyadicVertex L (w i)) M‖ := by
  obtain ⟨z', w', hz', hw', hle⟩ := productPhaseLambda_le_max_of_unitDisk_subset
    ((Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩).image (stereographicDyadicVertex L))
    (fun ζ hζ => norm_le_one_mem_convexHull_stereographic hL hζ) M
  choose z hz using fun j => Finset.mem_image.mp (hz' j)
  choose w hw using fun i => Finset.mem_image.mp (hw' i)
  refine ⟨z, w, ?_⟩
  have hzeq : (fun j => stereographicDyadicVertex L (z j)) = z' := funext fun j => (hz j).2
  have hweq : (fun i => stereographicDyadicVertex L (w i)) = w' := funext fun i => (hw i).2
  rwa [hzeq, hweq]

end Cslib.Circuits.Boolean.ProductPhaseBilinear
