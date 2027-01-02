/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.InteractiveTesting.Bias
public import CslibFrontier.Probability.InteractiveTesting.Reflection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Averaging controlled scores under a change of measure

For a fixed nonnegative starting score, compare the fair expectation of a controlled
reflected walk to a downward excursion under the biased law. The terminal sum from
the density cancels the same sum in Lindley's recursion. The remaining loss is at
most the exponential of one step, regardless of the horizon.

## Main results

* `scoreMean_bounds` gives a lower bound for every bounded control and a matching
  upper bound for the outward control, up to a single step.
* `scaled_score_bounds` includes the initial exponential factor for a window of
  previously observed signs and takes the infimum over a class of controls.
* `window_score_ratio` also averages over the initial independent fair signs.
-/

public section

namespace Cslib.Probability.InteractiveTesting

open scoped BigOperators

noncomputable section

variable {n : ℕ} {p r : ℝ}

/-- Increments under a control `v`. The constant control `1` moves outward. -/
@[expose] def controlledSteps (p : ℝ) (s : Fin n → Bool) (v : Fin n → ℝ) : List ℝ :=
  List.ofFn fun i => centeringDrift p * v i + if s i then halfLogOdds p else -halfLogOdds p

/-- Mean exponential cost of the controlled absolute score under fair signs. -/
@[expose] def scoreMean (p r : ℝ) (v : (Fin n → Bool) → Fin n → ℝ) : ℝ :=
  𝔼 s, Real.exp (-absoluteScore r (controlledSteps p s (v s)))

/-- Exponential cost of the larger of the starting score and the downward excursion
of the centered walk, averaged under the biased law. -/
@[expose] def excursionMean (p r : ℝ) (n : ℕ) : ℝ :=
  ∑ s : Fin n → Bool, signMass p s *
    Real.exp (-max r (downwardExcursion (List.ofFn fun i => centeredStep p (s i))))

private theorem step_bounds (hd : 0 ≤ halfLogOdds p) (hg : 0 ≤ centeringDrift p)
    (s : Fin n → Bool) (v : Fin n → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    List.Forall₂ (fun x z => -(halfLogOdds p + centeringDrift p) ≤ x ∧ x ≤ z)
      (controlledSteps p s v) (List.ofFn fun i => centeredStep p (s i)) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [controlledSteps], ?_⟩
  intro j hj _
  have hj' : j < n := by simpa only [controlledSteps, List.length_ofFn] using hj
  have h := abs_le.mp (hv ⟨j, hj'⟩)
  have h₁ := mul_le_mul_of_nonneg_left h.1 hg
  have h₂ := mul_le_mul_of_nonneg_left h.2 hg
  have h₃ : -halfLogOdds p ≤ (if s ⟨j, hj'⟩ then halfLogOdds p else -halfLogOdds p) := by
    split
    · exact neg_le_self hd
    · exact le_rfl
  simp only [controlledSteps, List.get_eq_getElem, List.getElem_ofFn, centeredStep]
  constructor <;> linarith only [h₁, h₂, h₃]

/-- Arbitrary bounded controls satisfy the lower bound, even if they can depend on
the entire sign vector. The upper bound uses only the constant outward control. -/
theorem scoreMean_bounds (hp : 1 / 2 ≤ p) (hp' : p < 1) (hr : 0 ≤ r)
    (v : (Fin n → Bool) → Fin n → ℝ) (hv : ∀ s i, |v s i| ≤ 1) :
    let base := Real.exp ((coinCost p - centeringDrift p) * n) * excursionMean p r n
    Real.exp (-(halfLogOdds p + centeringDrift p)) * base ≤ scoreMean p r v ∧
      scoreMean (n := n) p r 1 ≤ base := by
  have hp₀ : 0 < p := by linarith
  have hq : 1 - p ≤ p := by linarith
  have hd : 0 ≤ halfLogOdds p :=
    div_nonneg (Real.log_nonneg ((one_le_div (sub_pos.mpr hp')).mpr hq)) (by norm_num)
  have hg : 0 ≤ centeringDrift p := mul_nonneg (sub_nonneg.mpr hq) hd
  have hpath (s : Fin n → Bool) := exp_absoluteScore_bounds hr (add_nonneg hd hg)
    (step_bounds hd hg s (v s) (hv s))
  dsimp only [scoreMean, excursionMean]
  rw [expect_exp_neg_eq_biased hp₀ hp', expect_exp_neg_eq_biased hp₀ hp', mul_left_comm]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (signMass_pos hp₀ hp' s).le
    simpa only [List.sum_ofFn] using (hpath s).1
  · apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply Finset.sum_le_sum
    intro s _
    apply mul_le_mul_of_nonneg_left _ (signMass_pos hp₀ hp' s).le
    simpa only [List.sum_ofFn, Pi.one_apply, controlledSteps, centeredStep, mul_one] using
      (hpath s).2

/-- For `w` initial signals and `n` later signs, the deterministic factor simplifies
to `exp (-2 * (n + w) * g - w * C)`. This holds pointwise in the initial score
for every class of bounded controls containing the outward control. -/
theorem scaled_score_bounds (hp : 1 / 2 ≤ p) (hp' : p < 1) (hr : 0 ≤ r)
    (w : ℕ) (A : Set ((Fin n → Bool) → Fin n → ℝ)) (hone : 1 ∈ A)
    (hA : ∀ v ∈ A, ∀ s i, |v s i| ≤ 1) :
    let factor := Real.exp (-((n : ℝ) + w) * (coinCost p + centeringDrift p) -
      w * centeringDrift p)
    let lower := Real.exp (-(halfLogOdds p + centeringDrift p))
    let base := Real.exp (-2 * ((n : ℝ) + w) * centeringDrift p - w * coinCost p) *
      excursionMean p r n
    lower * base ≤ factor * sInf (scoreMean p r '' A) ∧
      factor * sInf (scoreMean p r '' A) ≤ base := by
  intro factor lower base
  let m := Real.exp ((coinCost p - centeringDrift p) * n) * excursionMean p r n
  have hb : lower * m ∈ lowerBounds (scoreMean p r '' A) := by
    rintro _ ⟨v, hv, rfl⟩
    exact (scoreMean_bounds hp hp' hr v (hA v hv)).1
  have h₁ := le_csInf (Set.image_nonempty.mpr ⟨1, hone⟩) hb
  have h₂ : sInf (scoreMean p r '' A) ≤ m :=
    (csInf_le ⟨_, hb⟩ (Set.mem_image_of_mem _ hone)).trans
      (scoreMean_bounds hp hp' hr 1 (hA 1 hone)).2
  have hbase : base = factor * m := by
    dsimp only [base, factor, m]
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  have hf : 0 ≤ factor := (Real.exp_pos _).le
  rw [hbase, mul_left_comm]
  exact ⟨mul_le_mul_of_nonneg_left h₁ hf, mul_le_mul_of_nonneg_left h₂ hf⟩

/-- Average over the initial `w` fair signs, then use the biased excursion for
the remaining `n` signs. The normalized cost is bounded independently of both
lengths. The control class may, for example, consist of predictable sign choices. -/
theorem window_score_ratio (hp : 1 / 2 ≤ p) (hp' : p < 1) (w : ℕ)
    (A : Set ((Fin n → Bool) → Fin n → ℝ)) (hone : 1 ∈ A)
    (hA : ∀ v ∈ A, ∀ s i, |v s i| ≤ 1) :
    let initial := fun x : Fin w → Bool => |∑ i, if x i then halfLogOdds p else -halfLogOdds p|
    let cost := Real.exp (-((n : ℝ) + w) * (coinCost p + centeringDrift p) -
      w * centeringDrift p) * 𝔼 x, sInf (scoreMean p (initial x) '' A)
    let base := Real.exp (-2 * ((n : ℝ) + w) * centeringDrift p - w * coinCost p) *
      𝔼 x, excursionMean p (initial x) n
    cost / base ∈ Set.Icc (Real.exp (-(halfLogOdds p + centeringDrift p))) 1 := by
  intro initial cost base
  have hp₀ : 0 < p := by linarith
  have hbase : 0 < base := by
    apply mul_pos (Real.exp_pos _)
    apply Finset.expect_pos _ Finset.univ_nonempty
    intro x _
    exact Finset.sum_pos (fun s _ => mul_pos (signMass_pos hp₀ hp' s)
      (Real.exp_pos _)) Finset.univ_nonempty
  have hb (x : Fin w → Bool) := scaled_score_bounds hp hp'
    (show 0 ≤ initial x from abs_nonneg _) w A hone hA
  rw [Set.mem_Icc, le_div_iff₀ hbase, div_le_iff₀ hbase, one_mul]
  simp only [cost, base, Finset.mul_expect]
  exact ⟨Finset.expect_le_expect fun x _ => (hb x).1,
    Finset.expect_le_expect fun x _ => (hb x).2⟩

end

end Cslib.Probability.InteractiveTesting
