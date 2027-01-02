/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.Rademacher.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import CslibFrontier.Foundations.Analysis.ChernoffParameter
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpExpect
import CslibFrontier.Foundations.Data.BitString.FlipExpect
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Probability.BitString.Massart
import CslibFrontier.Probability.BitString.Rademacher
import CslibFrontier.Probability.ChangeOfMeasure
import Mathlib.Analysis.Convex.Strong.Basic
import Mathlib.Probability.Moments.Basic

/-!
# Rademacher averages under convex penalties

For a fixed sample, the change-of-measure inequality controls the supremum over all
posterior laws at once. Averaging the exponential over signs before integrating against
the prior leaves a scalar Rademacher sum for each parameter [PolyanskiyWu2025, Remark 4.6].
For finite data spaces, `Cslib.MachineLearning.rademacherComplexity_le` transfers the
sample-wise bound to every sampling PMF. The integral form below applies to arbitrary
measurable data spaces when the empirical complexity is almost everywhere measurable.

The generalization in [PolyanskiyWu2025, Remark 4.6] needs a lower normalization and
a norm controlling the evaluations. Index by the sublevel set of a nonnegative penalty
`G`. For a 1-strongly convex penalty take the midpoint of two indices and their distance
`d`. The midpoint penalty falls below their average by at least `d² / 8`.
Affine evaluations of dual norm at most `M` differ by at most `M d`.

We require only this midpoint property, so indices need no ambient vector space.
Averaging over opposite signs removes one coordinate at the cost of its quadratic bound.
-/

open MeasureTheory InformationTheory Finset Real Cslib.BitString
open scoped BigOperators

namespace Cslib.MachineLearning

private theorem optimizePenalty {ι : Type*} {m : ℕ} (hm : 0 < m) (a : ι → Fin m → ℝ)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (key : ∀ t : ℝ, 0 < t → (𝔼 σ : Fin m → Bool, ⨆ j, ∑ i, a j i * signVal (σ i)) ≤
      C / t + t * (m * M ^ 2 / 2)) : rademacherAverage a ≤ M * √(2 * C / m) := by
  rw [rademacherAverage_eq_expect_ciSup_sum_div]
  refine (div_le_div_of_nonneg_right
    (Cslib.ForMathlib.Real.le_two_mul_sqrt_of_forall_le hC (by positivity) key)
    (Nat.cast_nonneg m)).trans_eq ?_
  have hm' : (0 : ℝ) < m := by positivity
  rw [show C * (m * M ^ 2 / 2) = (M * m / 2) ^ 2 * (2 * C / m) by field_simp,
    sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
  field_simp

/-- Empirical Rademacher complexity of mixtures in a KL ball of radius `C` nats.
The bound is uniform in the sample, with arbitrary measurable parameter space and
no cardinality restriction on the function class [PolyanskiyWu2025, Remark 4.6]. -/
public theorem empiricalRademacherComplexity_le_of_klDiv {Θ Z : Type*} [MeasurableSpace Θ]
    (Q : Measure Θ) [IsProbabilityMeasure Q] {f : Θ → Z → ℝ} {M C : ℝ}
    (hf : ∀ z, Measurable fun θ => f θ z) (hM : 0 ≤ M) (hb : ∀ θ z, |f θ z| ≤ M)
    (hC : 0 ≤ C) {m : ℕ} (hm : 0 < m) (S : Fin m → Z) :
    empiricalRademacherComplexity
      {g | ∃ P : Measure Θ, IsProbabilityMeasure P ∧ klDiv P Q ≤ ENNReal.ofReal C ∧
        ∀ z, g z = ∫ θ, f θ z ∂P} S ≤ M * √(2 * C / m) := by
  let F : Set (Z → ℝ) := {g | ∃ P : Measure Θ, IsProbabilityMeasure P ∧
    klDiv P Q ≤ ENNReal.ofReal C ∧ ∀ z, g z = ∫ θ, f θ z ∂P}
  have : Nonempty F := ⟨⟨_, Q, inferInstance, by simp, fun _ => rfl⟩⟩
  let Y (σ : Fin m → Bool) (θ : Θ) := ∑ i, f θ (S i) * signVal (σ i)
  let A (σ : Fin m → Bool) := ⨆ g : F, ∑ i, g.val (S i) * signVal (σ i)
  have key (t : ℝ) (ht : 0 < t) :
      (𝔼 σ, A σ) ≤ C / t + t * (m * M ^ 2 / 2) := by
    let L (σ : Fin m → Bool) (θ : Θ) := exp (t * Y σ θ)
    have hi (σ) : Integrable (L σ) Q := by
      have hmeas : Measurable (Y σ) :=
        Finset.measurable_fun_sum _ fun i _ => (hf (S i)).mul_const _
      refine ProbabilityTheory.integrable_exp_mul_of_mem_Icc
        (a := -(m * M)) (b := m * M) hmeas.aemeasurable (ae_of_all _ fun θ => ?_)
      apply abs_le.mp
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa [abs_mul] using (Finset.sum_le_sum (s := univ) fun i _ => hb θ (S i))
    have hpoint (σ) : exp (t * A σ) ≤ exp C * ∫ θ, L σ θ ∂Q := by
      rw [← exp_log (integral_exp_pos (hi σ)), ← exp_add, exp_le_exp]
      refine (le_div_iff₀' ht).mp (ciSup_le ?_)
      rintro ⟨g, P, hp, hk, hg⟩
      apply (le_div_iff₀' ht).mpr
      have hterm (i) : Integrable (fun θ => f θ (S i) * signVal (σ i)) P :=
        (Integrable.of_bound (hf (S i)).aestronglyMeasurable M
          (ae_of_all _ fun θ => by simpa using hb θ (S i))).mul_const _
      have hy : Integrable (Y σ) P := integrable_finsetSum _ fun i _ => hterm i
      have hu := Probability.integral_le_toReal_klDiv_add_log_integral_exp
        (hk.trans_lt ENNReal.ofReal_lt_top).ne (hy.const_mul t) (hi σ)
      rw [integral_const_mul, show (∫ θ, Y σ θ ∂P) = ∑ i, g (S i) * signVal (σ i) by
        unfold Y
        rw [integral_finsetSum _ fun i _ => hterm i]
        simp only [hg, integral_mul_const]] at hu
      exact hu.trans (add_le_add_left (ENNReal.toReal_le_of_le_ofReal hC hk) _)
    have hmean : (𝔼 σ, ∫ θ, L σ θ ∂Q) ≤ exp (t ^ 2 * (m * M ^ 2) / 2) := by
      rw [Fintype.expect_eq_sum_div_card, ← integral_finsetSum _ (fun σ _ => hi σ),
        ← integral_div]
      refine (integral_mono ((integrable_finsetSum _ (fun σ _ => hi σ)).div_const _)
        (integrable_const (exp (t ^ 2 * (m * M ^ 2) / 2))) ?_).trans_eq (by simp)
      intro θ
      dsimp only
      rw [← Fintype.expect_eq_sum_div_card]
      refine (expect_exp_mul_sum_mul_signVal_le (fun i => f θ (S i)) t).trans ?_
      gcongr
      simpa using (Finset.sum_le_sum (s := univ) fun i _ =>
        sq_le_sq.mpr ((hb θ (S i)).trans (le_abs_self M)))
    have hu : exp (t * 𝔼 σ, A σ) ≤ exp (C + t ^ 2 * (m * M ^ 2) / 2) := by
      rw [mul_expect, exp_add]
      refine (Cslib.ForMathlib.Real.exp_expect_le _).trans ?_
      refine (Finset.expect_le_expect fun σ _ => hpoint σ).trans ?_
      rw [← mul_expect]
      exact mul_le_mul_of_nonneg_left hmean (exp_pos _).le
    rw [exp_le_exp] at hu
    rw [← sub_le_iff_le_add, le_div_iff₀ ht]
    linear_combination hu
  rw [empiricalRademacherComplexity_def]
  exact optimizePenalty hm (fun g : F => fun i => g.val (S i)) hC hM key

-- Arbitrary data spaces also admit a population bound whenever the empirical
-- supremum is measurable. The sampling law need not be a product.
private example {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (Q : Measure Θ) [IsProbabilityMeasure Q] {f : Θ → Z → ℝ} {M C : ℝ}
    (hf : ∀ z, Measurable fun θ => f θ z) (hM : 0 ≤ M) (hb : ∀ θ z, |f θ z| ≤ M)
    (hC : 0 ≤ C) {m : ℕ} (hm : 0 < m) (D : Measure (Fin m → Z)) [IsProbabilityMeasure D] :
    let F : Set (Z → ℝ) := {g | ∃ P : Measure Θ, IsProbabilityMeasure P ∧
      klDiv P Q ≤ ENNReal.ofReal C ∧ ∀ z, g z = ∫ θ, f θ z ∂P}
    let R := fun S : Fin m → Z => empiricalRademacherComplexity F S
    AEMeasurable R D → Integrable R D ∧ (∫ S, R S ∂D) ≤ M * √(2 * C / m) := by
  intro F R hR
  have hne : F.Nonempty := ⟨_, Q, inferInstance, by simp, fun _ => rfl⟩
  have hF : ∀ g ∈ F, ∀ z, |g z| ≤ M := by
    rintro g ⟨P, hP, _, h⟩ z
    rw [h, ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun θ =>
      show ‖f θ z‖ ≤ M by simpa using hb θ z)).trans (by simp)
  have hle (S) : R S ≤ M * √(2 * C / m) :=
    empiricalRademacherComplexity_le_of_klDiv Q hf hM hb hC hm S
  have hi : Integrable R D := Integrable.of_bound hR.aestronglyMeasurable _ (ae_of_all _ fun S =>
    (Real.norm_of_nonneg (empiricalRademacherComplexity_nonneg hne hF S)).le.trans (hle S))
  exact ⟨hi, (integral_mono hi (integrable_const _) hle).trans (by simp)⟩

/-- Rademacher bound for a normalized, strongly convex penalty in midpoint form
[PolyanskiyWu2025, Remark 4.6]. A modulus other than one can be absorbed into the
distance and the Lipschitz constant. -/
public theorem rademacherAverage_le_of_midpoint {ι : Type*} [Nonempty ι] {m : ℕ}
    (hm : 0 < m) (a : ι → Fin m → ℝ) (G : ι → ℝ) {C M B : ℝ}
    (hG : ∀ j, G j ∈ Set.Icc 0 C) (ha : ∀ j i, |a j i| ≤ B) (hM : 0 ≤ M)
    (hmid : ∀ j k, ∃ l d, d ^ 2 ≤ 4 * (G j + G k - 2 * G l) ∧
      ∀ i, 2 * a l i = a j i + a k i ∧ |a j i - a k i| ≤ M * d) :
    rademacherAverage a ≤ M * √(2 * C / m) := by
  have hC : 0 ≤ C := (hG (Classical.arbitrary ι)).1.trans (hG _).2
  have key (t : ℝ) (ht : 0 < t) :
      (𝔼 σ : Fin m → Bool, ⨆ j, ∑ i, a j i * signVal (σ i)) ≤ C / t + t * (m * M ^ 2 / 2) := by
    let u (s : Finset (Fin m)) (σ : Fin m → Bool) (j : ι) :=
      (∑ i ∈ s, a j i * signVal (σ i)) - G j / t
    let V (s) (σ) := ⨆ j, u s σ j
    have hv (s σ j) : u s σ j ≤ V s σ := by
      refine le_ciSup ⟨s.card * B, ?_⟩ j
      rintro _ ⟨k, rfl⟩
      refine (sub_le_self _ (div_nonneg (hG k).1 ht.le)).trans ?_
      simpa using (sum_le_sum (s := s) fun i _ =>
        (le_abs_self (a k i * signVal (σ i))).trans
          (show _ ≤ B by simpa [abs_mul] using ha k i))
    have bound (s : Finset (Fin m)) : (𝔼 σ, V s σ) ≤ s.card * (t * M ^ 2 / 2) := by
      induction s using Finset.induction_on with
      | empty =>
        rw [card_empty, Nat.cast_zero, zero_mul]
        apply expect_le univ_nonempty
        intro σ _
        exact ciSup_le fun j => by simpa [u] using div_nonneg (hG j).1 ht.le
      | @insert i s hi ih =>
        have step (σ : Fin m → Bool) :
            V (insert i s) σ + V (insert i s) (Function.update σ i (!σ i)) ≤
              2 * V s σ + t * M ^ 2 := by
          apply le_sub_iff_add_le.mp
          apply ciSup_le
          intro j
          apply le_sub_iff_add_le'.mpr
          apply le_sub_iff_add_le.mp
          apply ciSup_le
          intro k
          obtain ⟨l, d, hd, hl⟩ := hmid j k
          have hsum : 2 * ∑ r ∈ s, a l r * signVal (σ r) =
              (∑ r ∈ s, a j r * signVal (σ r)) + ∑ r ∈ s, a k r * signVal (σ r) := by
            rw [mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun r _ => by rw [← mul_assoc, (hl r).1, add_mul]
          have hsign : (a j i - a k i) * signVal (σ i) ≤ M * d :=
            (le_abs_self _).trans (by rw [abs_mul, abs_signVal, mul_one]; exact (hl i).2)
          have hcost : (a j i - a k i) * signVal (σ i) ≤
              (G j + G k - 2 * G l) / t + t * M ^ 2 := by
            refine hsign.trans ?_
            rw [← sub_le_iff_le_add, le_div_iff₀ ht]
            nlinarith [sq_nonneg (d - 2 * t * M)]
          have hflip := sum_apply_update_of_notMem hi (fun r b => a k r * signVal b) σ (!σ i)
          have hprev := hv s σ l
          unfold u at hprev ⊢
          rw [sum_insert hi, sum_insert hi, hflip, Function.update_self, signVal_not]
          rw [sub_div, add_div, mul_div_assoc] at hcost
          linarith
        have he := expect_le_expect (s := univ) fun σ _ => step σ
        rw [expect_add_distrib, expect_update_not, expect_add_distrib, ← mul_expect,
          expect_const univ_nonempty] at he
        rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
        linarith
    have h := bound univ
    rw [card_univ, Fintype.card_fin] at h
    refine le_trans ?_ (add_le_add_right (show (𝔼 σ, V univ σ) ≤ t * (m * M ^ 2 / 2)
      from h.trans_eq (by ring)) (C / t))
    rw [← expect_const (univ_nonempty (α := Fin m → Bool)) (C / t), ← expect_add_distrib]
    exact expect_le_expect fun σ _ => ciSup_le fun j => by
      have hj := hv univ σ j
      unfold u at hj
      linarith [div_le_div_of_nonneg_right (hG j).2 ht.le]
  exact optimizePenalty hm a hC hM key

-- On two outcomes the signed mean parametrizes the simplex by [-1,1]. Subtracting
-- a constant preserves strong convexity but puts the whole simplex in the zero sublevel.
private example :
    let G := fun x : ℝ => (x ^ 2 - 1) / 2
    StrongConvexOn (Set.Icc (-1) 1) 1 G ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, G x ≤ 0) ∧
    0 < rademacherAverage (fun x : Set.Icc (-1 : ℝ) 1 => fun _ : Fin 1 => x.val) := by
  refine ⟨⟨convex_Icc _ _, ?_⟩, ?_, ?_⟩
  · intro x _ y _ a b _ _ hab
    rw [show b = 1 - a by linarith, Real.norm_eq_abs]
    simp only [smul_eq_mul, sq_abs]
    exact le_of_eq (by ring)
  · intro x hx
    nlinarith [hx.1, hx.2]
  · rw [rademacherAverage_def]
    refine lt_of_lt_of_le zero_lt_one (Finset.le_expect univ_nonempty fun σ _ => ?_)
    have hb := bddAbove_range_expect_signVal_mul
      (fun x : Set.Icc (-1 : ℝ) 1 => fun _ : Fin 1 => x.val)
      (B := 1) (fun x _ => abs_le.mpr x.property) σ
    refine le_ciSup_of_le hb ⟨signVal (σ 0), abs_le.mp (abs_signVal _).le⟩ ?_
    simp [← sq, ← sq_abs (signVal (σ 0))]

end Cslib.MachineLearning
