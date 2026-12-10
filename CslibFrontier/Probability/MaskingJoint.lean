/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two leakage domains whose views have secret-independent marginals

A secret `s` determines a joint law `P s` of the views `(u, v)` of two leakage *domains* (finite
sets `U` and `V`; for instance the share registers of the two domains of a masked circuit). The
domains leak independently given their views: view `u` with density `f u`, view `v` with density
`g v`, so the leakage has density `p_s = ∑ (u, v), P s (u, v) · f u ⊗ g v`
(`Cslib.Probability.jointDensity`). The hypothesis is **domain-level first-order security**: the
marginal laws `π₀` of `u` and `π₁` of `v` are the same for every secret; only the joint law
depends on it. Masking over a finite group (`Probability/MaskingChiSquare`) is the case
`P x (r, s) = |G|⁻¹ [s = x - r]`, with uniform marginals.

**The bound.** The difference `Δ = P s - P s'` has zero marginals, so the terms of the means
`f̄ = ∑ u, π₀ u · f u` and `ḡ` cancel and `p_s - p_{s'} = ∑ Δ (u, v) (f u - f̄)(g v - ḡ)`. The
weighted Cauchy–Schwarz inequality with `|Δ| ≤ P s + P s'`, whose marginals are `2 π₀` and
`2 π₁`, gives `(p_s - p_{s'})² ≤ 4 V_f V_g`, where `V_f = ∑ u, π₀ u (f u - f̄)²` is the variance of
the domain's leakage density over its view (`Cslib.Probability.sq_jointDensity_sub_le`). Given a
positive lower bound `F ⊗ H ≤ p_{s'}`, the second moment of the density of `s` with respect to
that of `s'` is then at most `1 + 4 (∫ V_f / F)(∫ V_g / H)`
(`Cslib.Probability.integral_sq_div_jointDensity_le`): a chi-square divergence of the order of
the product of the two domains' signal-to-noise ratios.

The argument is ours; it is the two-domain case of the noise-amplification principle behind masking
proofs in the noisy leakage model (independent leakage of the shares), stated here only through
the marginal condition, which is what a domain-oriented masked circuit is designed to meet.

## Main definitions

* `Cslib.Probability.jointDensity`: the leakage density of two domains with a joint view law.
* `Cslib.Probability.weightedVariance`: the variance of a family of densities over a view law.

## Main results

* `Cslib.Probability.sq_jointDensity_sub_le`: `(p_s - p_{s'})² ≤ 4 V_f V_g`.
* `Cslib.Probability.integral_sq_div_jointDensity_le`: the order-2 moment from a lower bound.
-/

public section

namespace Cslib.Probability

open MeasureTheory

variable {U V X Y : Type*} [Fintype U] [Fintype V]

/-- **The leakage density of two domains.** The views `(u, v)` have the joint law `P`; given
them, domain 0 leaks with density `f u` and domain 1 with density `g v`, independently. -/
@[expose] noncomputable def jointDensity (P : U × V → ℝ) (f : U → X → ℝ) (g : V → Y → ℝ)
    (z : X × Y) : ℝ :=
  ∑ w, P w * (f w.1 z.1 * g w.2 z.2)

/-- **The variance of a family of densities** `u ↦ f u y` over a view law `π`:
`∑ u, π u (f u y - f̄ y)²` with the mean `f̄ = ∑ u, π u · f u`. -/
@[expose] noncomputable def weightedVariance (π : U → ℝ) (f : U → X → ℝ) (y : X) : ℝ :=
  ∑ u, π u * (f u y - ∑ u', π u' * f u' y) ^ 2

/-- **Weighted Cauchy–Schwarz** with signed weights: `(∑ c a b)² ≤ (∑ |c| a²) (∑ |c| b²)`. -/
theorem sq_sum_mul_mul_le {κ : Type*} (s : Finset κ) (c a b : κ → ℝ) :
    (∑ k ∈ s, c k * (a k * b k)) ^ 2 ≤ (∑ k ∈ s, |c k| * a k ^ 2) * ∑ k ∈ s, |c k| * b k ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun k => √|c k| * |a k|)
    fun k => √|c k| * |b k|
  have h2 (k : κ) (x : ℝ) : (√|c k| * |x|) ^ 2 = |c k| * x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
  have h3 (k : κ) : √|c k| * |a k| * (√|c k| * |b k|) = |c k * (a k * b k)| := by
    rw [show √|c k| * |a k| * (√|c k| * |b k|) = (√|c k| * √|c k|) * (|a k| * |b k|) by ring,
      Real.mul_self_sqrt (abs_nonneg _), abs_mul, abs_mul]
  simp only [h2, h3] at hcs
  calc (∑ k ∈ s, c k * (a k * b k)) ^ 2 = |∑ k ∈ s, c k * (a k * b k)| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ k ∈ s, |c k * (a k * b k)|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2
    _ ≤ _ := hcs

variable {P P' : U × V → ℝ} {π₀ : U → ℝ} {π₁ : V → ℝ}

/-- A nonnegative joint weight with marginals `π₀` and `π₁` bounds a weighted sum of squares of a
function of the first view by the `π₀`-sum. -/
private theorem sum_mul_sq_fst (h₀ : ∀ u, ∑ v, P (u, v) = π₀ u) (α : U → ℝ) :
    ∑ w, P w * α w.1 ^ 2 = ∑ u, π₀ u * α u ^ 2 := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun u _ => by rw [← h₀ u, Finset.sum_mul]

private theorem sum_mul_sq_snd (h₁ : ∀ v, ∑ u, P (u, v) = π₁ v) (β : V → ℝ) :
    ∑ w, P w * β w.2 ^ 2 = ∑ v, π₁ v * β v ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => by rw [← h₁ v, Finset.sum_mul]

/-- **The difference of two joint densities** with the same view marginals is bounded by the
domains' variances: `(p_s - p_{s'})² ≤ 4 V_f · V_g`. -/
theorem sq_jointDensity_sub_le (hP : ∀ w, 0 ≤ P w) (hP' : ∀ w, 0 ≤ P' w)
    (h₀ : ∀ u, ∑ v, P (u, v) = π₀ u) (h₀' : ∀ u, ∑ v, P' (u, v) = π₀ u)
    (h₁ : ∀ v, ∑ u, P (u, v) = π₁ v) (h₁' : ∀ v, ∑ u, P' (u, v) = π₁ v)
    (f : U → X → ℝ) (g : V → Y → ℝ) (z : X × Y) :
    (jointDensity P f g z - jointDensity P' f g z) ^ 2 ≤
      4 * weightedVariance π₀ f z.1 * weightedVariance π₁ g z.2 := by
  set fb := ∑ u, π₀ u * f u z.1
  set gb := ∑ v, π₁ v * g v z.2
  set α : U → ℝ := fun u => f u z.1 - fb
  set β : V → ℝ := fun v => g v z.2 - gb
  set Δ : U × V → ℝ := fun w => P w - P' w
  have hΔ₀ (u : U) : ∑ v, Δ (u, v) = 0 := by
    simp only [Δ, Finset.sum_sub_distrib, h₀, h₀', sub_self]
  have hΔ₁ (v : V) : ∑ u, Δ (u, v) = 0 := by
    simp only [Δ, Finset.sum_sub_distrib, h₁, h₁', sub_self]
  have hβ : ∑ w, Δ w * β w.2 = 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [← Finset.sum_mul, hΔ₁, zero_mul, Finset.sum_const_zero]
  have hα : ∑ w, Δ w * α w.1 = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_mul, hΔ₀, zero_mul, Finset.sum_const_zero]
  have h1 : ∑ w, Δ w = 0 := by
    rw [Fintype.sum_prod_type]; simp only [hΔ₀, Finset.sum_const_zero]
  have hD : jointDensity P f g z - jointDensity P' f g z = ∑ w, Δ w * (α w.1 * β w.2) := by
    have e (w : U × V) : P w * (f w.1 z.1 * g w.2 z.2) - P' w * (f w.1 z.1 * g w.2 z.2) =
        Δ w * (α w.1 * β w.2) + fb * (Δ w * β w.2) + gb * (Δ w * α w.1) + fb * gb * Δ w := by
      simp only [Δ, α, β]; ring
    rw [jointDensity, jointDensity, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun w _ => e w,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, hβ, hα, h1]
    ring
  have habs (w : U × V) : |Δ w| ≤ P w + P' w := by
    simp only [Δ]; rw [abs_le]; constructor <;> linarith [hP w, hP' w]
  have hA : ∑ w, |Δ w| * α w.1 ^ 2 ≤ 2 * weightedVariance π₀ f z.1 := by
    calc ∑ w, |Δ w| * α w.1 ^ 2 ≤ ∑ w, (P w * α w.1 ^ 2 + P' w * α w.1 ^ 2) :=
          Finset.sum_le_sum fun w _ => by nlinarith [habs w, sq_nonneg (α w.1)]
      _ = 2 * weightedVariance π₀ f z.1 := by
          rw [Finset.sum_add_distrib, sum_mul_sq_fst h₀, sum_mul_sq_fst h₀']
          simp only [weightedVariance, α, fb]; ring
  have hB : ∑ w, |Δ w| * β w.2 ^ 2 ≤ 2 * weightedVariance π₁ g z.2 := by
    calc ∑ w, |Δ w| * β w.2 ^ 2 ≤ ∑ w, (P w * β w.2 ^ 2 + P' w * β w.2 ^ 2) :=
          Finset.sum_le_sum fun w _ => by nlinarith [habs w, sq_nonneg (β w.2)]
      _ = 2 * weightedVariance π₁ g z.2 := by
          rw [Finset.sum_add_distrib, sum_mul_sq_snd h₁, sum_mul_sq_snd h₁']
          simp only [weightedVariance, β, gb]; ring
  have hA0 : 0 ≤ ∑ w, |Δ w| * α w.1 ^ 2 := Finset.sum_nonneg fun w _ => by positivity
  have hB0 : 0 ≤ ∑ w, |Δ w| * β w.2 ^ 2 := Finset.sum_nonneg fun w _ => by positivity
  rw [hD]
  calc (∑ w, Δ w * (α w.1 * β w.2)) ^ 2
      ≤ (∑ w, |Δ w| * α w.1 ^ 2) * ∑ w, |Δ w| * β w.2 ^ 2 := sq_sum_mul_mul_le _ _ _ _
    _ ≤ (2 * weightedVariance π₀ f z.1) * (2 * weightedVariance π₁ g z.2) :=
        mul_le_mul hA hB hB0 (hA0.trans hA)
    _ = 4 * weightedVariance π₀ f z.1 * weightedVariance π₁ g z.2 := by ring

variable [MeasurableSpace X] [MeasurableSpace Y] {ρ₁ : Measure X} {ρ₂ : Measure Y}
  [SigmaFinite ρ₁] [SigmaFinite ρ₂] {f : U → X → ℝ} {g : V → Y → ℝ}

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem jointDensity_nonneg (hP : ∀ w, 0 ≤ P w) (hf0 : ∀ u, 0 ≤ f u) (hg0 : ∀ v, 0 ≤ g v) :
    0 ≤ jointDensity P f g := fun _ =>
  Finset.sum_nonneg fun w _ => mul_nonneg (hP w) (mul_nonneg (hf0 _ _) (hg0 _ _))

omit [SigmaFinite ρ₁] [SigmaFinite ρ₂] in
/-- The joint density is integrable when the domain densities are. -/
theorem integrable_jointDensity (hf : ∀ u, Integrable (f u) ρ₁) (hg : ∀ v, Integrable (g v) ρ₂) :
    Integrable (jointDensity P f g) (ρ₁.prod ρ₂) :=
  integrable_finsetSum _ fun w _ => ((hf w.1).mul_prod (hg w.2)).const_mul _

/-- The joint density has integral `1` when the domain densities do and `P` has total mass `1`. -/
theorem integral_jointDensity (hf : ∀ u, Integrable (f u) ρ₁) (hg : ∀ v, Integrable (g v) ρ₂)
    (hf1 : ∀ u, ∫ y, f u y ∂ρ₁ = 1) (hg1 : ∀ v, ∫ z, g v z ∂ρ₂ = 1) (hP1 : ∑ w, P w = 1) :
    ∫ z, jointDensity P f g z ∂(ρ₁.prod ρ₂) = 1 := by
  simp only [jointDensity]
  rw [integral_finsetSum _ fun w _ => ((hf w.1).mul_prod (hg w.2)).const_mul _]
  simp only [integral_const_mul, integral_prod_mul, hf1, hg1, mul_one, hP1]

/-- **The Rényi order-2 moment of two domains.** Let `P` and `P'` be view laws with the same
marginals `π₀` (of total mass `1`) and `π₁`, let the domain densities be probability densities,
and let `F ⊗ H` be a positive lower bound of the joint density of `P'`. Then the second moment of
the density of `P` with respect to that of `P'` is at most `1 + 4 (∫ V_f / F)(∫ V_g / H)`. -/
theorem integral_sq_div_jointDensity_le (hP : ∀ w, 0 ≤ P w) (hP' : ∀ w, 0 ≤ P' w)
    (h₀ : ∀ u, ∑ v, P (u, v) = π₀ u) (h₀' : ∀ u, ∑ v, P' (u, v) = π₀ u)
    (h₁ : ∀ v, ∑ u, P (u, v) = π₁ v) (h₁' : ∀ v, ∑ u, P' (u, v) = π₁ v) (hπ : ∑ u, π₀ u = 1)
    (hf0 : ∀ u, 0 ≤ f u) (hg0 : ∀ v, 0 ≤ g v)
    (hf : ∀ u, Integrable (f u) ρ₁) (hg : ∀ v, Integrable (g v) ρ₂)
    (hf1 : ∀ u, ∫ y, f u y ∂ρ₁ = 1) (hg1 : ∀ v, ∫ z, g v z ∂ρ₂ = 1) {F : X → ℝ} {H : Y → ℝ}
    (hF : ∀ y, 0 < F y) (hH : ∀ z, 0 < H z)
    (hFi : Integrable (fun y => weightedVariance π₀ f y / F y) ρ₁)
    (hHi : Integrable (fun z => weightedVariance π₁ g z / H z) ρ₂)
    (hlow : ∀ z : X × Y, F z.1 * H z.2 ≤ jointDensity P' f g z) :
    Integrable (fun z => jointDensity P f g z ^ 2 / jointDensity P' f g z) (ρ₁.prod ρ₂) ∧
      ∫ z, jointDensity P f g z ^ 2 / jointDensity P' f g z ∂(ρ₁.prod ρ₂) ≤
        1 + 4 * (∫ y, weightedVariance π₀ f y / F y ∂ρ₁) *
          ∫ z, weightedVariance π₁ g z / H z ∂ρ₂ := by
  have hmass (Q : U × V → ℝ) (hQ : ∀ u, ∑ v, Q (u, v) = π₀ u) : ∑ w, Q w = 1 := by
    rw [Fintype.sum_prod_type]; simp only [hQ, hπ]
  set p := jointDensity P f g
  set q := jointDensity P' f g
  have hp := integrable_jointDensity (P := P) (ρ₁ := ρ₁) (ρ₂ := ρ₂) hf hg
  have hq := integrable_jointDensity (P := P') (ρ₁ := ρ₁) (ρ₂ := ρ₂) hf hg
  have hB : Integrable (fun z : X × Y =>
      4 * (weightedVariance π₀ f z.1 / F z.1 * (weightedVariance π₁ g z.2 / H z.2)) + 2 * p z -
        q z) (ρ₁.prod ρ₂) := (((hFi.mul_prod hHi).const_mul 4).add (hp.const_mul 2)).sub hq
  have hpt (z : X × Y) : p z ^ 2 / q z ≤
      4 * (weightedVariance π₀ f z.1 / F z.1 * (weightedVariance π₁ g z.2 / H z.2)) + 2 * p z -
        q z := by
    have hFH : 0 < F z.1 * H z.2 := mul_pos (hF _) (hH _)
    have hq0 : 0 < q z := hFH.trans_le (hlow z)
    have h1 : p z ^ 2 / q z = (p z - q z) ^ 2 / q z + 2 * p z - q z := by
      field_simp; ring
    have h2 : (p z - q z) ^ 2 / q z ≤ (p z - q z) ^ 2 / (F z.1 * H z.2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hFH (hlow z)
    have h3 : (p z - q z) ^ 2 / (F z.1 * H z.2) ≤
        4 * (weightedVariance π₀ f z.1 / F z.1 * (weightedVariance π₁ g z.2 / H z.2)) := by
      rw [div_mul_div_comm, mul_div_assoc', div_le_div_iff_of_pos_right hFH, ← mul_assoc]
      exact sq_jointDensity_sub_le hP hP' h₀ h₀' h₁ h₁' f g z
    linarith
  have hm : AEStronglyMeasurable (fun z => p z ^ 2 / q z) (ρ₁.prod ρ₂) :=
    ((hp.1.aemeasurable.pow_const 2).div hq.1.aemeasurable).aestronglyMeasurable
  have hI : Integrable (fun z => p z ^ 2 / q z) (ρ₁.prod ρ₂) :=
    hB.mono' hm (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _)
        (jointDensity_nonneg hP' hf0 hg0 z))]
      exact hpt z)
  refine ⟨hI, (integral_mono hI hB hpt).trans_eq ?_⟩
  rw [integral_sub (f := fun z : X × Y =>
      4 * (weightedVariance π₀ f z.1 / F z.1 * (weightedVariance π₁ g z.2 / H z.2)) + 2 * p z)
      (((hFi.mul_prod hHi).const_mul 4).add (hp.const_mul 2)) hq,
    integral_add (f := fun z : X × Y =>
      4 * (weightedVariance π₀ f z.1 / F z.1 * (weightedVariance π₁ g z.2 / H z.2)))
      ((hFi.mul_prod hHi).const_mul 4) (hp.const_mul 2), integral_const_mul,
    integral_const_mul, integral_prod_mul (fun y => weightedVariance π₀ f y / F y)
      (fun z => weightedVariance π₁ g z / H z),
    integral_jointDensity hf hg hf1 hg1 (hmass P h₀), integral_jointDensity hf hg hf1 hg1
      (hmass P' h₀')]
  ring

end Cslib.Probability
