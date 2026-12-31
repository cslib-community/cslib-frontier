/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Computability.DecisionTree.Composition
import CslibFrontier.Computability.QueryComplexity.Randomized.ZeroError
import Mathlib.Geometry.Convex.ConvexSpace.Module
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A binary gate with fixed directional child evaluators

At an AND (respectively OR), finish the first child before querying the second, and skip the
second if the first is false (respectively true). The two child distributions are fixed, not
chosen according to the order coin. This is the local step of [Saks–Wigderson, §III, Lemma 3.1
and Theorem 3.2][SaksWigderson1986], also stated in Amano, *On Directional vs. General Randomized
Decision Tree Complexity for Read-Once Formulas*, CJTCS 2011, Theorem 3.1.

The gate lemma requires that each pair of child-output budgets is jointly attained on an input.
For read-once formulas this is a separate support-gluing step. There is no claim of optimality
over unrestricted decision trees.
-/

namespace Cslib.QueryComplexity

open Convexity
open scoped BigOperators

private def gateValue (stop u v : Bool) : Bool :=
  cond stop (u || v) (u && v)

private theorem gateValue_eq (stop u v : Bool) :
    gateValue stop u v = if u = stop then stop else v := by
  cases stop <;> cases u <;> cases v <;> rfl

private theorem gateValue_comm (stop u v : Bool) :
    gateValue stop u v = gateValue stop v u := by
  cases stop <;> cases u <;> cases v <;> rfl

private def runFirst {ι : Type*} (stop : Bool) (l r : DecisionTree ι Bool) : DecisionTree ι Bool :=
  l.bind fun b => if b = stop then .leaf stop else r

private theorem eval_runFirst {ι : Type*} (stop : Bool) (l r : DecisionTree ι Bool) (x : ι → Bool) :
    (runFirst stop l r).eval x = gateValue stop (l.eval x) (r.eval x) := by
  simp only [runFirst, DecisionTree.eval_bind, gateValue_eq]
  split <;> simp_all

private theorem cost_runFirst {ι : Type*} (stop : Bool) (l r : DecisionTree ι Bool) (x : ι → Bool) :
    ((runFirst stop l r).cost x : ℝ) =
      (l.cost x : ℝ) + if l.eval x = stop then 0 else (r.cost x : ℝ) := by
  simp only [runFirst, DecisionTree.cost, DecisionTree.weightedCost_bind, Nat.cast_add]
  split <;> simp_all

/-- Independently draw the two fixed child trees and use `p` as the probability of left first. -/
private noncomputable def gateMix {ι : Type*} (stop : Bool) (p : Set.Icc (0 : ℝ) 1)
    (L R : RandomizedDecisionTree ι Bool) : RandomizedDecisionTree ι Bool :=
  L.iConvexComb fun l => R.iConvexComb fun r =>
    convexCombPair (p : ℝ) (1 - p) p.property.1 (sub_nonneg.mpr p.property.2) (by ring)
      (.single (runFirst stop l r)) (.single (runFirst stop r l))

private theorem average_gateMix {ι : Type*} (stop : Bool) (p : Set.Icc (0 : ℝ) 1)
    (L R : RandomizedDecisionTree ι Bool) (k : DecisionTree ι Bool → ℝ) :
    (gateMix stop p L R).iConvexComb k =
      L.iConvexComb fun l => R.iConvexComb fun r =>
        (p : ℝ) * k (runFirst stop l r) + (1 - p) * k (runFirst stop r l) := by
  let F := StdSimplex.affineMapMk (R := ℝ) k
  change F (gateMix stop p L R) = _
  simp only [gateMix, F.isAffineMap.map_iConvexComb, Function.comp_def,
    F.isAffineMap.map_convexCombPair, convexCombPair_eq_sum, smul_eq_mul, F,
    StdSimplex.affineMapMk_single]

private theorem gateMix_computes {ι : Type*} (stop : Bool) (p : Set.Icc (0 : ℝ) 1)
    {L R : RandomizedDecisionTree ι Bool} {f g : (ι → Bool) → Bool}
    (hL : L.Computes 0 f) (hR : R.Computes 0 g) :
    (gateMix stop p L R).Computes 0 (fun x => gateValue stop (f x) (g x)) := by
  intro x
  let k := fun (t : DecisionTree ι Bool) =>
    if t.eval x = gateValue stop (f x) (g x) then (0 : ℝ) else 1
  have hk : (gateMix stop p L R).iConvexComb k =
      (gateMix stop p L R).errorProb (fun x => gateValue stop (f x) (g x)) x := by
    simp only [iConvexComb_eq_sum, smul_eq_mul, RandomizedDecisionTree.errorProb_eq_sum, k]
  rw [← hk, average_gateMix]
  apply le_of_eq
  calc
    _ = L.iConvexComb (fun _ => (0 : ℝ)) := by
      refine iConvexComb_congr rfl fun l hl => ?_
      calc
        _ = R.iConvexComb (fun _ => (0 : ℝ)) := by
          refine iConvexComb_congr rfl fun r hr => ?_
          have hl' := (RandomizedDecisionTree.computes_zero_iff.mp hL l
            (Finsupp.mem_support_iff.mpr hl)) x
          have hr' := (RandomizedDecisionTree.computes_zero_iff.mp hR r
            (Finsupp.mem_support_iff.mpr hr)) x
          have hcomm := gateValue_comm stop (g x) (f x)
          simp [k, eval_runFirst, hl', hr', hcomm]
        _ = 0 := iConvexComb_const R 0
    _ = 0 := iConvexComb_const L 0

private theorem average_mul_add {α : Type*} (w : StdSimplex ℝ α) (u : α → ℝ) (a b : ℝ) :
    w.iConvexComb (fun i => a * u i + b) = a * w.iConvexComb u + b := by
  have htotal : ∑ i ∈ w.weights.support, w.weights i = 1 := w.total
  simp only [iConvexComb_eq_sum, smul_eq_mul, Finsupp.sum, mul_add, Finset.sum_add_distrib,
    mul_left_comm _ a, ← Finset.mul_sum, ← Finset.sum_mul, htotal, one_mul]

/-- A child is visited unless the other child is tried first and returns the stopping value. -/
private theorem expectedCost_gateMix {ι : Type*} (stop : Bool) (p : Set.Icc (0 : ℝ) 1)
    {L R : RandomizedDecisionTree ι Bool} {f g : (ι → Bool) → Bool}
    (hL : L.Computes 0 f) (hR : R.Computes 0 g) (x : ι → Bool) :
    (gateMix stop p L R).expectedCost x =
      (if g x = stop then (p : ℝ) else 1) * L.expectedCost x +
      (if f x = stop then 1 - (p : ℝ) else 1) * R.expectedCost x := by
  let a := if g x = stop then (p : ℝ) else 1
  let b := if f x = stop then 1 - (p : ℝ) else 1
  let cost := fun t : DecisionTree ι Bool => (t.cost x : ℝ)
  have avg (w : RandomizedDecisionTree ι Bool) : w.iConvexComb cost = w.expectedCost x := by
    simp only [iConvexComb_eq_sum, smul_eq_mul, RandomizedDecisionTree.expectedCost_eq_sum, cost]
  rw [← avg, average_gateMix]
  have h :
      (L.iConvexComb fun l => R.iConvexComb fun r =>
        (p : ℝ) * cost (runFirst stop l r) + (1 - p) * cost (runFirst stop r l)) =
      L.iConvexComb fun l => R.iConvexComb fun r => b * cost r + a * cost l := by
    refine iConvexComb_congr rfl fun l hl => iConvexComb_congr rfl fun r hr => ?_
    have hl' := (RandomizedDecisionTree.computes_zero_iff.mp hL l
      (Finsupp.mem_support_iff.mpr hl)) x
    have hr' := (RandomizedDecisionTree.computes_zero_iff.mp hR r
      (Finsupp.mem_support_iff.mpr hr)) x
    dsimp only [cost, a, b]
    rw [cost_runFirst, cost_runFirst, hl', hr']
    split_ifs <;> ring
  rw [h]
  simp only [average_mul_add, avg]
  change L.iConvexComb (fun l => b * R.expectedCost x + a * cost l) = _
  simp only [add_comm (b * R.expectedCost x), average_mul_add, avg, a, b]

private noncomputable def splitPoint (a b c d : ℝ) : Set.Icc (0 : ℝ) 1 :=
  Set.projIcc 0 1 zero_le_one ((a + d - b) / (c + d))

private noncomputable def shortBudget (a b c d : ℝ) : ℝ :=
  max (max a b) ((a * c + b * d + c * d) / (c + d))

private theorem shortBudget_le {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : 0 < c + d) (p : Set.Icc (0 : ℝ) 1) :
    shortBudget a b c d ≤ max (a + (1 - (p : ℝ)) * d) (b + (p : ℝ) * c) := by
  unfold shortBudget
  refine max_le (max_le ?_ ?_) ?_
  · exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr p.property.2) hd)).trans
      (le_max_left ..)
  · exact (le_add_of_nonneg_right (mul_nonneg p.property.1 hc)).trans (le_max_right ..)
  · apply (div_le_iff₀ hcd).2
    calc
      a * c + b * d + c * d = (a + (1 - (p : ℝ)) * d) * c + (b + (p : ℝ) * c) * d := by ring
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) hc)
          (mul_le_mul_of_nonneg_right (le_max_right ..) hd)

private theorem splitPoint_optimal {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : 0 < c + d) :
    let p : ℝ := splitPoint a b c d
    max (a + (1 - p) * d) (b + p * c) = shortBudget a b c d := by
  let q := (a + d - b) / (c + d)
  let m := (a * c + b * d + c * d) / (c + d)
  have hl : a + (1 - q) * d = m := by
    dsimp only [q, m]
    field_simp [hcd.ne']
    ring
  have hr : b + q * c = m := by
    dsimp only [q, m]
    field_simp [hcd.ne']
    ring
  have ha : a ≤ shortBudget a b c d := (le_max_left ..).trans (le_max_left ..)
  have hb : b ≤ shortBudget a b c d := (le_max_right ..).trans (le_max_left ..)
  have hm : m ≤ shortBudget a b c d := le_max_right ..
  refine le_antisymm ?_ (shortBudget_le hc hd hcd _)
  change max (a + (1 - ((Set.projIcc 0 1 zero_le_one q : Set.Icc (0 : ℝ) 1) : ℝ)) * d)
    (b + (Set.projIcc 0 1 zero_le_one q : ℝ) * c) ≤ shortBudget a b c d
  by_cases h0 : q ≤ 0
  · rw [Set.projIcc_of_le_left zero_le_one h0]
    change max (a + (1 - 0) * d) (b + 0 * c) ≤ shortBudget a b c d
    refine max_le ?_ (by simpa only [zero_mul, add_zero] using hb)
    exact (add_le_add (le_refl a) (mul_le_mul_of_nonneg_right (sub_le_sub_left h0 1) hd)).trans
      (hl.le.trans hm)
  by_cases h1 : 1 ≤ q
  · rw [Set.projIcc_of_right_le zero_le_one h1]
    change max (a + (1 - 1) * d) (b + 1 * c) ≤ shortBudget a b c d
    refine max_le (by simpa only [sub_self, zero_mul, add_zero] using ha) ?_
    exact (add_le_add (le_refl b) (mul_le_mul_of_nonneg_right h1 hc)).trans (hr.le.trans hm)
  · rw [Set.projIcc_of_mem zero_le_one ⟨le_of_not_ge h0, le_of_not_ge h1⟩]
    exact max_le (hl.le.trans hm) (hr.le.trans hm)

/-- The two conditioned budgets at a fixed left-first probability. -/
private noncomputable def gateBudget (stop : Bool) (p : Set.Icc (0 : ℝ) 1) (A B : Bool → ℝ)
    (v : Bool) : ℝ :=
  if v = stop then max (A stop + (1 - (p : ℝ)) * B (!stop)) (B stop + (p : ℝ) * A (!stop))
  else A (!stop) + B (!stop)

private theorem gateMix_greatest {ι : Type*} (stop : Bool) (p : Set.Icc (0 : ℝ) 1)
    {L R : RandomizedDecisionTree ι Bool} {f g : (ι → Bool) → Bool} (A B : Bool → ℝ)
    (hL : L.Computes 0 f) (hR : R.Computes 0 g)
    (hA : ∀ x, L.expectedCost x ≤ A (f x)) (hB : ∀ x, R.expectedCost x ≤ B (g x))
    (attains : ∀ u v, ∃ x, f x = u ∧ g x = v ∧ L.expectedCost x = A u ∧ R.expectedCost x = B v)
    (z : Bool) :
    IsGreatest ((gateMix stop p L R).expectedCost '' {x | gateValue stop (f x) (g x) = z})
      (gateBudget stop p A B z) := by
  have hA0 u : 0 ≤ A u := by
    obtain ⟨x, _, _, h, _⟩ := attains u stop
    exact h ▸ RandomizedDecisionTree.expectedCost_nonneg
  have hB0 v : 0 ≤ B v := by
    obtain ⟨x, _, _, _, h⟩ := attains stop v
    exact h ▸ RandomizedDecisionTree.expectedCost_nonneg
  have hp0 := p.property.1
  have hp1 := p.property.2
  constructor
  · by_cases hz : z = stop
    · subst z
      rw [gateBudget, ite_eq_left rfl]
      rcases le_total (A stop + (1 - (p : ℝ)) * B (!stop)) (B stop + (p : ℝ) * A (!stop))
        with h | h
      · obtain ⟨x, hl, hr, hla, hrb⟩ := attains (!stop) stop
        refine ⟨x, ?_, ?_⟩
        · simp [gateValue_eq, hl, hr]
        · rw [expectedCost_gateMix stop p hL hR x, hl, hr, hla, hrb, max_eq_right h]
          simp [add_comm]
      · obtain ⟨x, hl, hr, hla, hrb⟩ := attains stop (!stop)
        refine ⟨x, ?_, ?_⟩
        · simp [gateValue_eq, hl]
        · rw [expectedCost_gateMix stop p hL hR x, hl, hr, hla, hrb, max_eq_left h]
          simp
    · obtain ⟨x, hl, hr, hla, hrb⟩ := attains (!stop) (!stop)
      refine ⟨x, ?_, ?_⟩
      · simp [gateValue_eq, hl, hr, Bool.eq_not_of_ne hz]
      · rw [expectedCost_gateMix stop p hL hR x, hl, hr, hla, hrb, gateBudget, ite_eq_right hz]
        simp
  · rintro _ ⟨x, hx, rfl⟩
    change gateValue stop (f x) (g x) = z at hx
    rw [← hx, expectedCost_gateMix stop p hL hR x]
    have h₁ := hA x
    have h₂ := hB x
    by_cases hl : f x = stop <;> by_cases hr : g x = stop
    · rw [hl] at h₁
      rw [hr] at h₂
      simp only [gateValue_eq, hl, hr, gateBudget, ite_true]
      calc
        _ ≤ (p : ℝ) * A stop + (1 - (p : ℝ)) * B stop :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ hp0)
            (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hp1))
        _ ≤ max (A stop) (B stop) := by
          calc
            _ ≤ (p : ℝ) * max (A stop) (B stop) + (1 - (p : ℝ)) * max (A stop) (B stop) :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) hp0)
                (mul_le_mul_of_nonneg_left (le_max_right ..) (sub_nonneg.mpr hp1))
            _ = _ := by ring
        _ ≤ _ := max_le
          ((le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp1) (hB0 _))).trans
            (le_max_left ..))
          ((le_add_of_nonneg_right (mul_nonneg hp0 (hA0 _))).trans (le_max_right ..))
    · rw [hl] at h₁
      rw [Bool.eq_not_of_ne hr] at h₂
      simp only [gateValue_eq, hl, gateBudget, ite_true, ite_eq_right hr, one_mul]
      exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hp1))).trans
        (le_max_left ..)
    · rw [Bool.eq_not_of_ne hl] at h₁
      rw [hr] at h₂
      simp only [gateValue_eq, ite_eq_right hl, hr, gateBudget, ite_true, one_mul]
      simpa only [add_comm] using
        (add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ hp0)).trans
          (le_max_right (A stop + (1 - (p : ℝ)) * B (!stop)) _)
    · rw [Bool.eq_not_of_ne hl] at h₁
      rw [Bool.eq_not_of_ne hr] at h₂
      simp only [gateValue_eq, gateBudget, ite_eq_right hl, ite_eq_right hr, one_mul]
      exact add_le_add h₁ h₂

/-- The same clamped probability attains both conditioned optima among order coins for these
fixed child evaluators. The output that does not short-circuit always costs the sum. -/
private theorem gateMix_optimal {ι : Type*} (stop : Bool)
    {L R : RandomizedDecisionTree ι Bool} {f g : (ι → Bool) → Bool} (A B : Bool → ℝ)
    (hL : L.Computes 0 f) (hR : R.Computes 0 g)
    (hA : ∀ x, L.expectedCost x ≤ A (f x)) (hB : ∀ x, R.expectedCost x ≤ B (g x))
    (attains : ∀ u v, ∃ x, f x = u ∧ g x = v ∧ L.expectedCost x = A u ∧ R.expectedCost x = B v)
    (hpos : 0 < A (!stop) + B (!stop)) :
    let p := splitPoint (A stop) (B stop) (A (!stop)) (B (!stop))
    let budget := fun z => if z = stop then shortBudget (A stop) (B stop) (A (!stop)) (B (!stop))
      else A (!stop) + B (!stop)
    (gateMix stop p L R).Computes 0 (fun x => gateValue stop (f x) (g x)) ∧
      (∀ z, IsGreatest ((gateMix stop p L R).expectedCost '' {x | gateValue stop (f x) (g x) = z})
        (budget z)) ∧
      ∀ (q : Set.Icc (0 : ℝ) 1) z, ∃ x, gateValue stop (f x) (g x) = z ∧
        budget z ≤ (gateMix stop q L R).expectedCost x := by
  have hc : 0 ≤ A (!stop) := by
    obtain ⟨x, _, _, h, _⟩ := attains (!stop) stop
    exact h ▸ RandomizedDecisionTree.expectedCost_nonneg
  have hd : 0 ≤ B (!stop) := by
    obtain ⟨x, _, _, _, h⟩ := attains stop (!stop)
    exact h ▸ RandomizedDecisionTree.expectedCost_nonneg
  dsimp only
  refine ⟨gateMix_computes _ _ hL hR, fun z => ?_, fun q z => ?_⟩
  · have heq : gateBudget stop (splitPoint (A stop) (B stop) (A (!stop)) (B (!stop))) A B z =
        (if z = stop then shortBudget (A stop) (B stop) (A (!stop)) (B (!stop))
          else A (!stop) + B (!stop)) := by
      simp only [gateBudget, splitPoint_optimal hc hd hpos]
    rw [← heq]
    exact gateMix_greatest stop _ A B hL hR hA hB attains z
  · obtain ⟨x, hx, h⟩ := (gateMix_greatest stop q A B hL hR hA hB attains z).1
    refine ⟨x, hx, ?_⟩
    rw [h, gateBudget]
    split_ifs
    · exact shortBudget_le hc hd hpos q
    · exact le_rfl

-- A leaf against a balanced four-leaf OR: the unconstrained crossing is negative,
-- so the larger child should always go first.
private example :
    let A : Bool → ℝ := fun _ => 1
    let B : Bool → ℝ := fun v => cond v (5 / 2) 4
    let p := splitPoint 1 4 1 (5 / 2)
    (p : ℝ) = 0 ∧ gateBudget false p A B false = 4 ∧ gateBudget false p A B true = 7 / 2 := by
  norm_num [splitPoint, Set.coe_projIcc, gateBudget, max_def, min_def]

end Cslib.QueryComplexity
