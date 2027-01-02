/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Init
public import CslibFrontier.Probability.InteractiveTesting.Regret
public import CslibFrontier.Probability.InteractiveTesting.Mixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simulating rounded choices with a fixed prior

Index the costs by time block and session. The weight certified for a session
is frozen at its launch. The online comparison charges the current block's
weight instead. Only sessions carried across block boundaries can contribute
to the difference. Bounding their number by `w` charges at most `w * A` per
block, where `A` bounds a single session's cost difference within a block.

## Main results

* `sum_blocks_le` converts the per-session certificates to a block estimate.
* `le_overlap_blocks` combines it with rounded online weights and a fixed
  uniform prior, without requiring a plan selected from the observed transcript.

This is the finite accounting step. The protocol-specific obligations include
constructing the auxiliary law and decomposing both log ratios into block costs.
-/

public section

namespace Cslib.Probability.InteractiveTesting

open Finset
open scoped BigOperators

variable {S : Type*} [Fintype S]

private theorem cost_le_of_old {x y a b A : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hxy : |x - y| ≤ A) :
    a * x + (1 - a) * y ≤ b * x + (1 - b) * y + A := by
  have h : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  have h' := mul_le_mul_of_nonneg_right h (abs_nonneg (x - y))
  rw [← abs_mul, one_mul] at h'
  linarith only [(le_abs_self _).trans (h'.trans hxy)]

/-- The two weightings of the costs agree on fresh sessions. They can also agree
on older sessions, so a bound on the number of exceptions suffices. -/
theorem sum_blocks_le {X Y : ℕ → S → ℝ} {a : ℕ → ℝ} {launch : S → ℕ}
    {B w : ℕ} {A F : ℝ} (hA : 0 ≤ A) (ha : ∀ j, a j ∈ Set.Icc (0 : ℝ) 1)
    (old : ℕ → Finset S) (hw : ∀ j < B, (old j).card ≤ w)
    (hcost : ∀ j < B, ∀ s, |X j s - Y j s| ≤ A)
    (hfresh : ∀ j < B, ∀ s ∉ old j, launch s = j ∨ X j s = Y j s)
    (hbudget : ∀ s, ∑ j ∈ range B,
      (a (launch s) * X j s + (1 - a (launch s)) * Y j s) ≤ F) :
    (∑ j ∈ range B, (a j * (∑ s, X j s) + (1 - a j) * ∑ s, Y j s)) ≤
      Fintype.card S * F + B * (w * A) := by
  classical
  let f := fun j s => a (launch s) * X j s + (1 - a (launch s)) * Y j s
  have step (j : ℕ) (hj : j ∈ range B) :
      a j * (∑ s, X j s) + (1 - a j) * (∑ s, Y j s) ≤ (∑ s, f j s) + w * A := by
    have hj' := mem_range.mp hj
    have herr : (∑ s : S, if s ∈ old j then A else 0) ≤ w * A := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw j hj') hA
    apply le_trans _ (add_le_add_right herr _)
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    by_cases hs : s ∈ old j
    · rw [ite_eq_left hs]
      exact cost_le_of_old (ha j) (ha _) (hcost j hj' s)
    rw [ite_eq_right hs, add_zero]
    unfold f
    rcases hfresh j hj' s hs with h | h
    · rw [h]
    · rw [h]
      exact le_of_eq (by ring)
  apply le_trans (sum_le_sum step)
  rw [sum_add_distrib, sum_comm, sum_const, card_range, nsmul_eq_mul]
  have hsum := sum_le_card_nsmul univ (fun s => ∑ j ∈ range B, f j s) F (fun s _ => hbudget s)
  rw [card_univ, nsmul_eq_mul] at hsum
  exact add_le_add_left hsum _

/-- Given a decomposition of two path log ratios into block costs, compare the
real law with the uniform mixture over the fixed plans. The auxiliary law can
choose a different witness at every positive leaf. The discrepancy bound `R`
is on the sum over time, while `D` bounds each block separately. -/
theorem le_overlap_blocks {G Ω : Type*} [Fintype G] [Nonempty G] [Fintype Ω]
    {B w : ℕ} {A D F R ε : ℝ} {t p : Ω → ℝ} {q : (Fin B → G) → Ω → ℝ}
    (ht : ∑ x, t x = 1) (hp : ∀ x, 0 ≤ p x) (hq : ∀ i x, 0 ≤ q i x)
    (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (h : ∀ x, 0 < t x → ∃ (i : Fin B → G) (X Y : ℕ → S → ℝ)
        (a : ℕ → ℝ) (launch : S → ℕ) (old : ℕ → Finset S),
      let L := fun j => ∑ s, X j s
      let U := fun j => ∑ s, Y j s
      let z := blockProposal L U (1 / (D * √(B : ℝ)))
      0 < p x ∧ 0 < q i x ∧
      Real.log (t x / p x) = ∑ j ∈ range B, L j ∧
      Real.log (t x / q i x) = ∑ j ∈ range B, U j ∧
      (∀ j, a j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j < B, |(Set.projIcc 0 1 zero_le_one (z j) : ℝ) - a j| ≤ ε) ∧
      (∀ j < B, |L j - U j| ≤ D) ∧ (∑ j ∈ range B, |L j - U j|) ≤ R ∧
      (∀ j < B, (old j).card ≤ w) ∧
      (∀ j < B, ∀ s, |X j s - Y j s| ≤ A) ∧
      (∀ j < B, ∀ s ∉ old j, launch s = j ∨ X j s = Y j s) ∧
      (∀ s, ∑ j ∈ range B,
        (a (launch s) * X j s + (1 - a (launch s)) * Y j s) ≤ F)) :
    Real.exp (-(Fintype.card S * F + B * (w * A) + 5 / 8 * D * √(B : ℝ) +
      ε * R + B * Real.log (Fintype.card G))) ≤ ∑ x, min (p x) (𝔼 i, q i x) := by
  apply le_overlap_grid ht hp hq
  intro x hx
  obtain ⟨i, X, Y, a, launch, old, hpx, hix, hl, hr, ha, hround, hD, hR,
    hw, hcost, hfresh, hbudget⟩ := h x hx
  refine ⟨i, hpx, hix, ?_⟩
  rw [hl, hr]
  have hs := sum_blocks_le hA ha old hw hcost hfresh hbudget
  apply le_trans (max_sum_le_rounded _ _ a B hD hround)
  exact add_le_add (add_le_add_left hs _) (mul_le_mul_of_nonneg_left hR hε)

end Cslib.Probability.InteractiveTesting
