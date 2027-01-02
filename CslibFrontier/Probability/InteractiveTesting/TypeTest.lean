/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Probability.InteractiveTesting.Projection

/-!
# A serial test against history-dependent laws

Each letter can encode a private plan and its observed reply. A competitor can
choose a new law after any strict prefix. If the target frequencies are `w`,
use the same maximizer `p` of the mean log likelihood against every such law.
The score product then has mean at most one. On the chosen type it is constant.

## Main result

* `typeTest_le` bounds the total path weight of any set of
  strings with the prescribed empirical law. Expressing that law by its action
  on test functions also handles zero frequencies and an empty horizon.
-/

public section

namespace Cslib.Probability.InteractiveTesting

open Finset

variable {X : Type*} [Fintype X] {n : ℕ}

/-- A possibly different row of nonnegative weights after each prefix, with row
sums at most one, induces path weights of total mass at most one. -/
private theorem sum_prod_causal_le_one {f : (Fin n → X) → Fin n → X → ℝ}
    (hf : ∀ s i x, 0 ≤ f s i x)
    (hpast : ∀ s t i, (∀ j < i, s j = t j) → f s i = f t i)
    (hsum : ∀ s i, ∑ x, f s i x ≤ 1) :
    ∑ s : Fin n → X, (∏ i, f s i (s i)) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases isEmpty_or_nonempty X with hempty | hnonempty
    · simp
    let s₀ := fun _ : Fin (n + 1) => Classical.arbitrary X
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => X)), Fintype.sum_prod_type]
    apply le_trans _ (hsum s₀ 0)
    refine sum_le_sum fun x _ => ?_
    let g := fun (s : Fin n → X) (i : Fin n) => f (Fin.cons x s) i.succ
    have hc : ∀ s t i, (∀ j < i, s j = t j) → g s i = g t i := by
      intro s t i h
      apply hpast
      intro j hj
      cases j using Fin.cases with
      | zero => simp
      | succ j => simpa only [Fin.cons_succ] using h j (Fin.succ_lt_succ_iff.mp hj)
    have htail := ih (f := g) (fun _ _ _ => hf _ _ _) hc (fun _ _ => hsum _ _)
    have hhead (s : Fin n → X) : f (Fin.cons x s) 0 = f s₀ 0 :=
      hpast _ _ _ fun j hj => (Fin.not_lt_zero j hj).elim
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hhead,
      ← mul_sum]
    exact mul_le_of_le_one_right (hf _ _ _) htail

private theorem score_prod_eq {w p : X → ℝ} {s : Fin n → X} (hw : ∀ x, 0 ≤ w x)
    (hp : ∀ x, 0 < w x → 0 < p x)
    (h : ∀ f : X → ℝ, ∑ i, f (s i) = n * ∑ x, w x * f x) :
    (∏ i, w (s i) / p (s i)) = Real.exp (n * ∑ x, w x * Real.log (w x / p x)) := by
  classical
  have hs (i : Fin n) : 0 < w (s i) := by
    by_contra! hi
    have he := h (fun x => if x = s i then 1 else 0)
    have hem : ∀ ⦃x : Fin n⦄, ¬s x = s i := by simpa [le_antisymm hi (hw _)] using he
    exact hem (x := i) rfl
  rw [← h (fun x => Real.log (w x / p x)), Real.exp_sum]
  exact prod_congr rfl fun i _ => (Real.exp_log (div_pos (hs i) (hp _ (hs i)))).symm

/-- Any set of paths with empirical law `w` has total weight at most the exponential
of minus the sample size times the empirical log-score mean. The competing row `q`
may depend arbitrarily on previous letters. Only the segment from `p` toward each
such row is needed. When all rows of `q` are normalized, the weight is the ideal
acceptance probability for the serial type test. -/
theorem typeTest_le {w p : X → ℝ} {q : (Fin n → X) → Fin n → X → ℝ}
    (hw : ∀ x, 0 ≤ w x) (h₁ : ∑ x, w x = 1) (hp : ∀ x, 0 < w x → 0 < p x)
    (hq : ∀ s i x, 0 ≤ q s i x)
    (hpast : ∀ s t i, (∀ j < i, s j = t j) → q s i = q t i)
    (hopt : ∀ s i (t : ℝ), 0 < t → t ≤ 1 / 2 →
      ∑ x, w x * Real.log ((1 - t) * p x + t * q s i x) ≤ ∑ x, w x * Real.log (p x))
    (E : Finset (Fin n → X))
    (he : ∀ s ∈ E, ∀ f : X → ℝ, ∑ i, f (s i) = n * ∑ x, w x * f x) :
    ∑ s ∈ E, (∏ i, q s i (s i)) ≤ Real.exp (-(n * ∑ x, w x * Real.log (w x / p x))) := by
  let g := fun x => w x / p x
  have hg (x : X) : 0 ≤ g x := by
    rcases (hw x).eq_or_lt with h | h
    · simp [g, ← h]
    exact (div_pos h (hp x h)).le
  let f := fun s i x => q s i x * g x
  have hf (s i x) : 0 ≤ f s i x := mul_nonneg (hq s i x) (hg x)
  have hsum := sum_prod_causal_le_one hf (fun s t i h => by simp only [f, hpast s t i h])
    (fun s i => sum_mul_score_le_one hw h₁ hp (hq s i) (hopt s i))
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _), sum_mul]
  refine le_trans ?_ hsum
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ E)
    (fun s _ _ => prod_nonneg fun i _ => hf s i (s i)))
  refine sum_le_sum fun s hs => ?_
  simp only [f, prod_mul_distrib, g, score_prod_eq hw hp (he s hs), le_refl]

end Cslib.Probability.InteractiveTesting
