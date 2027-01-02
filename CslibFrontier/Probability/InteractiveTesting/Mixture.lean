/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Hiding path-dependent choices of plans

One fixed prior on ideal plans must serve every environment. A tilted law, used
only to prove a lower bound, may instead pick its plan separately at each leaf.
It suffices to pay the negative log prior of that plan on the ideal side. In
particular the plan need not be recoverable from an ideal execution.

## Main results

* `le_overlap_mixture` allows unequal prior masses.
* `le_overlap_grid` pays one log cardinality per block for a uniform grid of plans.

These are finite transcript inequalities for nonnegative weights. Only the auxiliary
law has to be normalized. An external error weight can be absorbed into the ideal laws.
-/

public section

namespace Cslib.Probability.InteractiveTesting

open Finset
open scoped BigOperators

variable {I X : Type*} [Fintype I] [Fintype X]

private theorem mul_exp_le_of_log_div {t p K : ℝ} (ht : 0 < t) (hp : 0 < p)
    (h : Real.log (t / p) ≤ K) : t * Real.exp (-K) ≤ p := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact (div_le_iff₀ hp).mp ((Real.log_le_iff_le_exp (div_pos ht hp)).mp h)

/-- A witness plan at each positive leaf gives an overlap bound for the *same*
mixture on all leaves. Charge the log prior only on the ideal side. In particular
the hypotheses never take logarithms off the support of the auxiliary law. -/
theorem le_overlap_mixture {t p : X → ℝ} {q : I → X → ℝ} {π : I → ℝ} {K : ℝ}
    (ht : ∑ x, t x = 1) (hp : ∀ x, 0 ≤ p x) (hq : ∀ i x, 0 ≤ q i x)
    (hπ : ∀ i, 0 ≤ π i)
    (h : ∀ x, 0 < t x → 0 < p x ∧ Real.log (t x / p x) ≤ K ∧
      ∃ i, 0 < π i ∧ 0 < q i x ∧ Real.log (t x / q i x) - Real.log (π i) ≤ K) :
    Real.exp (-K) ≤ ∑ x, min (p x) (∑ i, π i * q i x) := by
  calc
    _ = ∑ x, t x * Real.exp (-K) := by rw [← sum_mul, ht, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun x _ => ?_
      have hn (i : I) (_ : i ∈ univ) := mul_nonneg (hπ i) (hq i x)
      rcases le_or_gt (t x) 0 with hx | hx
      · exact (mul_nonpos_of_nonpos_of_nonneg hx (Real.exp_pos _).le).trans
          (le_min (hp x) (sum_nonneg hn))
      obtain ⟨hpx, hl, i, hi, hix, hr⟩ := h x hx
      refine le_min (mul_exp_le_of_log_div hx hpx hl)
        (le_trans ?_ (single_le_sum hn (mem_univ i)))
      apply mul_exp_le_of_log_div hx (mul_pos hi hix)
      rw [mul_comm, ← div_div, Real.log_div (div_pos hx hix).ne' hi.ne']
      exact hr

/-- With a uniform prior on one grid index per block, the loss is at most the
number of blocks times the log of the grid size. A different witness sequence
may certify each path. -/
theorem le_overlap_grid {G : Type*} [Fintype G] [Nonempty G] {B : ℕ}
    {t p : X → ℝ} {q : (Fin B → G) → X → ℝ} {K : ℝ}
    (ht : ∑ x, t x = 1) (hp : ∀ x, 0 ≤ p x) (hq : ∀ i x, 0 ≤ q i x)
    (h : ∀ x, 0 < t x → ∃ i, 0 < p x ∧ 0 < q i x ∧
      max (Real.log (t x / p x)) (Real.log (t x / q i x)) ≤ K) :
    Real.exp (-(K + B * Real.log (Fintype.card G))) ≤
      ∑ x, min (p x) (𝔼 i, q i x) := by
  let π := ((Fintype.card (Fin B → G) : ℝ))⁻¹
  have hπ : 0 < π := inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]
  apply le_overlap_mixture (π := fun _ => π) ht hp hq (fun _ => hπ.le)
  intro x hx
  obtain ⟨i, hpx, hix, he⟩ := h x hx
  have hcard : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  refine ⟨hpx, (max_le_iff.mp he).1.trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hcard))), i, hπ, hix, ?_⟩
  simp only [π, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_inv,
    Real.log_pow, sub_neg_eq_add]
  exact add_le_add_left (max_le_iff.mp he).2 _

end Cslib.Probability.InteractiveTesting
