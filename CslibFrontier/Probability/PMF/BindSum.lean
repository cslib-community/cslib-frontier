/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Pointwise finite-sum and scaled-additive `PMF.bind` bounds

Small `ℝ≥0∞` reduction-bound helpers for comparing a `PMF.bind` outcome against scaled or finite-sum
combinations of alternative continuations, together with a double-`Fin` uniform guessing inequality.

## Main results

* `Cslib.Probability.PMF.bind_apply_le_add_sum`: pointwise union bound across one primary
  continuation plus a finite family of continuations.
* `Cslib.Probability.PMF.bind_apply_le_mul_add`: pointwise scaled additive bound
  `μ.bind f b ≤ c * μ.bind g₁ b + μ.bind g₂ b`.
* `Cslib.Probability.PMF.tsum_double_fin_guard_le`: uniform guessing inequality over a pair of
  finite indices `(i : Fin k, j : Fin m)` with guarded outcomes.
* `Cslib.Probability.PMF.one_le_sum_fin_pair_ite`: single-term lower bound for a guarded double
  finite sum of indicator point masses.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- Pointwise `PMF.bind` union-bound step: if `f a b ≤ g a b + ∑ u, h u a b` for all `a`, then
`(μ.bind f) b ≤ (μ.bind g) b + ∑ u, (μ.bind (h u)) b`. -/
theorem bind_apply_le_add_sum {α β ι : Type*} [Fintype ι] (μ : PMF α) (f g : α → PMF β)
    (h : ι → α → PMF β) (b : β)
    (hle : ∀ a, f a b ≤ g a b + ∑ u : ι, h u a b) :
    (μ.bind f) b ≤ (μ.bind g) b + ∑ u : ι, (μ.bind (h u)) b := by
  simp only [PMF.bind_apply]
  rw [← Summable.tsum_finsetSum (s := Finset.univ) (f := fun u a => μ a * h u a b)
      (fun _ _ => CompleteLattice.summable), ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  simp_rw [← Finset.mul_sum, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hle a) zero_le

/-- Pointwise scaled additive `PMF.bind` bound: if `f a b ≤ c * g₁ a b + g₂ a b` for all `a`, then
`(μ.bind f) b ≤ c * (μ.bind g₁) b + (μ.bind g₂) b`. -/
theorem bind_apply_le_mul_add {α β : Type*} (μ : PMF α) (c : ℝ≥0∞) (f g₁ g₂ : α → PMF β) (b : β)
    (hle : ∀ a, f a b ≤ c * g₁ a b + g₂ a b) :
    (μ.bind f) b ≤ c * (μ.bind g₁) b + (μ.bind g₂) b := by
  simp only [PMF.bind_apply]
  rw [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  rw [← mul_assoc, mul_comm c (μ a), mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hle a) zero_le

/-- Uniform guessing inequality for a pair `(i : Fin k, j : Fin m)` with guarded outcomes. -/
theorem tsum_double_fin_guard_le {α : Type} {k m : ℕ} [Nonempty (Fin k)] [Nonempty (Fin m)]
    (dist : PMF α) (guard : Fin k → Fin m → Prop) [∀ i j, Decidable (guard i j)]
    (hit : Fin k → Fin m → α → Bool) (fallback : Fin k → Fin m → Bool) :
    ∑' r, dist r *
        ∑ i : Fin k, ∑ j : Fin m,
          (if guard i j then (PMF.pure (hit i j r)) true else 0) ≤
      ((k : ℝ≥0∞) * (m : ℝ≥0∞)) *
        ((PMF.uniformOfFintype (Fin k)).bind fun i =>
          (PMF.uniformOfFintype (Fin m)).bind fun j =>
            if guard i j then dist.bind fun r => PMF.pure (hit i j r)
            else PMF.pure (fallback i j)) true := by
  have hrhs :
      ((k : ℝ≥0∞) * (m : ℝ≥0∞)) *
        ((PMF.uniformOfFintype (Fin k)).bind fun i =>
          (PMF.uniformOfFintype (Fin m)).bind fun j =>
            if guard i j then dist.bind fun r => PMF.pure (hit i j r)
            else PMF.pure (fallback i j)) true =
      ∑ i : Fin k, ∑ j : Fin m,
        (if guard i j then dist.bind fun r => PMF.pure (hit i j r)
          else PMF.pure (fallback i j)) true := by
    have hk := card_mul_uniformOfFintype_bind_apply (α := Fin k)
      (fun i => (PMF.uniformOfFintype (Fin m)).bind fun j =>
        if guard i j then dist.bind fun r => PMF.pure (hit i j r) else PMF.pure (fallback i j))
      true
    simp only [Fintype.card_fin] at hk
    rw [mul_comm (k : ℝ≥0∞) (m : ℝ≥0∞), mul_assoc, hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm := card_mul_uniformOfFintype_bind_apply (α := Fin m)
      (fun j => if guard i j then dist.bind fun r => PMF.pure (hit i j r)
        else PMF.pure (fallback i j)) true
    simpa only [Fintype.card_fin] using hm
  rw [hrhs]
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hguard : guard i j
  · simp only [hguard, ↓reduceIte, PMF.bind_apply, le_refl]
  · simp only [hguard, ↓reduceIte, mul_zero, tsum_zero, zero_le]

/-- Single-term lower bound for a guarded double `Fin` sum of Boolean point masses. -/
theorem one_le_sum_fin_pair_ite {k m : ℕ} {guard : Fin k → Fin m → Prop}
    [∀ i j, Decidable (guard i j)] {hit : Fin k → Fin m → Bool} {i₀ : Fin k} {j₀ : Fin m}
    (hg : guard i₀ j₀) (hh : hit i₀ j₀ = true) :
    (1 : ℝ≥0∞) ≤ ∑ i : Fin k, ∑ j : Fin m,
      if guard i j then (PMF.pure (hit i j)) true else 0 := by
  calc (1 : ℝ≥0∞) = (if guard i₀ j₀ then (PMF.pure (hit i₀ j₀)) true else 0) := by
        simp only [hg, hh, ↓reduceIte, PMF.pure_apply_self]
    _ ≤ ∑ j : Fin m, if guard i₀ j then (PMF.pure (hit i₀ j)) true else 0 :=
        Finset.single_le_sum (f := fun j => if guard i₀ j then (PMF.pure (hit i₀ j)) true else 0)
          (fun _ _ => zero_le) (Finset.mem_univ j₀)
    _ ≤ _ :=
        Finset.single_le_sum
          (f := fun i => ∑ j : Fin m, if guard i j then (PMF.pure (hit i j)) true else 0)
          (fun _ _ => zero_le) (Finset.mem_univ i₀)

end Cslib.Probability.PMF
