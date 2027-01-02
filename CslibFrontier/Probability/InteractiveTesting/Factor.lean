/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.InteractiveTesting.OneSided

/-!
# A serial policy for one-sided tests

Choosing the larger charge on each label ensures that the larger of the two cumulative
charges is at least half the best unrestricted charge. Cauchy–Schwarz transfers this
pathwise inequality to a bound on the sum of testing errors.

## Main results

* `largerCharge_isSerial` shows that the policy needs only the current label.
* `errorSum_largerCharge_sq_le` compares this one policy with every unrestricted policy.
-/

public section

namespace Cslib.Probability.InteractiveTesting

open scoped BigOperators

variable {ι : Type*} {n : ℕ}

/-- Choose the larger of the two charges, taking the left branch on a tie. -/
@[expose] noncomputable def largerCharge (x y : ι → ℝ) (s : Fin n → ι) (i : Fin n) : Bool :=
  decide (y (s i) ≤ x (s i))

/-- The larger-charge policy uses no future labels. -/
theorem largerCharge_isSerial (x y : ι → ℝ) :
    IsSerial (largerCharge (n := n) x y) := by
  intro s t i h
  simp only [largerCharge, h i le_rfl]

/-- Maximizing the charge at each step maximizes the sum of both cumulative charges. -/
private theorem sum_le_largerCharge (x y : ι → ℝ) (s : Fin n → ι) (a : Fin n → Bool) :
    leftSum x s a + rightSum y s a ≤
      leftSum x s (largerCharge x y s) + rightSum y s (largerCharge x y s) := by
  unfold leftSum rightSum
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : y (s i) ≤ x (s i)
  · cases a i <;> simp [largerCharge, h]
  · cases a i <;> simp [largerCharge, h, (lt_of_not_ge h).le]

/-- Even after seeing all the labels, a policy can at most double the larger charge. -/
private theorem max_le_largerCharge_add {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (s : Fin n → ι) (a : Fin n → Bool) :
    max (leftSum x s a) (rightSum y s a) ≤
      let m := max (leftSum x s (largerCharge x y s)) (rightSum y s (largerCharge x y s))
      m + m := by
  have hl : 0 ≤ leftSum x s a :=
    Finset.sum_nonneg fun i _ => ite_nonneg (hx (s i)) le_rfl
  have hr : 0 ≤ rightSum y s a :=
    Finset.sum_nonneg fun i _ => ite_nonneg le_rfl (hy (s i))
  exact (max_le (le_add_of_nonneg_right hr) (le_add_of_nonneg_left hl)).trans
    ((sum_le_largerCharge x y s a).trans (add_le_add (le_max_left _ _) (le_max_right _ _)))

private theorem expect_sq_le_expect_sq {α : Type*} [Fintype α] (f : α → ℝ) :
    (𝔼 i, f i) ^ 2 ≤ 𝔼 i, f i ^ 2 := by
  by_cases h : (Finset.univ : Finset α).Nonempty
  · simpa only [mul_one, one_pow, Finset.expect_const h] using
      Finset.expect_mul_sq_le_sq_mul_sq Finset.univ f (fun _ => (1 : ℝ))
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- The square of a fixed serial policy's error sum bounds every unrestricted error
sum from below, uniformly in the number of launches. -/
theorem errorSum_largerCharge_sq_le [Fintype ι] {B : ℝ} (hB : 0 ≤ B)
    {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (π : (Fin n → ι) → Fin n → Bool) :
    errorSum B x y (largerCharge (n := n) x y) ^ 2 ≤ errorSum B x y π := by
  unfold errorSum
  refine (expect_sq_le_expect_sq _).trans ?_
  apply Finset.expect_le_expect
  intro s _
  rw [pow_two, ← Real.exp_add, ← mul_add, Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left (max_le_largerCharge_add hx hy s (π s)) (neg_nonpos.mpr hB)

end Cslib.Probability.InteractiveTesting
