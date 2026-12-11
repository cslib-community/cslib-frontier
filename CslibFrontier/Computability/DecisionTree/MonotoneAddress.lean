/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.MonotoneRelevance
public import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Computability.DecisionTree.Symmetric
import Mathlib.Data.Sum.Basic

/-!
# The sharp last-level bound for monotone decision trees

Read `k` address bits. Below weight `k / 2` output false, above it output true, and at
weight `k / 2` read a distinct data bit for each address. Two comparable addresses on
that layer coincide, so the choice among data bits preserves monotonicity.

This variant of Wegener’s addressing construction in [Wellens, §5, p. 17][Wellens2022]
uses the lower middle layer for every `k`. Identifying all data bits with one fresh bit
gives a threshold on `k + 1` variables, proving that the depth is optimal.
Combining it with the original bound
`Cslib.DecisionTree.card_le_choose_of_notMem_allQueries_truncate` at `b = 0` gives the exact
maximum number of relevant coordinates absent from the first `k` levels at depth `k + 1`.

## Main results

* `Cslib.DecisionTree.exists_monotone_address` attains the middle binomial coefficient
  for the number of relevant coordinates absent from the first `k` levels.
* `Cslib.DecisionTree.isGreatest_card_relevant_notMem_allQueries_truncate` gives the exact maximum.

## References

* [J. Wellens, *Relationships between the number of inputs and other complexity measures
  of Boolean functions*][Wellens2022]
-/

public section

namespace Cslib.DecisionTree

open BitString Finset Function

private theorem allQueries_truncate_graft_length {ι β : Type*} [DecidableEq ι] (l : List ι)
    (f : (ι → Bool) → DecisionTree ι β) (a : ι → Bool) :
    ((graft l f a).truncate l.length).allQueries = l.toFinset := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih => simp [graft, ih]

private def finishAddress {k : ℕ} (a : BitString k) :
    DecisionTree (Fin k ⊕ ↥(weightLayer k (k / 2))) Bool :=
  if h : weight a = k / 2 then
    node (.inr ⟨a, mem_weightLayer.mpr h⟩) (leaf false) (leaf true)
  else leaf (decide (k / 2 < weight a))

-- Identifying all data variables cannot increase depth. It yields a threshold,
-- which is evasive even though the threshold need not be a strict majority.
private theorem address_lower (k : ℕ) (t : DecisionTree (Fin k ⊕ ↥(weightLayer k (k / 2))) Bool)
    (he : ∀ x, t.eval x = (finishAddress (x ∘ Sum.inl)).eval x) :
    k + 1 ≤ complexity t.eval := by
  let e : (Fin k ⊕ ↥(weightLayer k (k / 2))) → Fin (k + 1) := Sum.elim Fin.succ (fun _ => 0)
  obtain ⟨u, hu, hd⟩ := exists_computes_depth_eq_complexity t.eval
  have h : (u.mapQueries e).Computes (threshold (k + 1) (k / 2 + 1)) := by
    intro x
    rw [eval_mapQueries, hu, he, threshold_apply, weight_cons_succ]
    change (finishAddress (fun i : Fin k => x i.succ)).eval (x ∘ e) = _
    unfold finishAddress
    split
    · rename_i hw
      rw [hw]
      change cond (x 0) true false = _
      cases x 0 <;> simp
    · rename_i hw
      rw [eval_leaf]
      cases x 0 <;> simp only [Bool.toNat_false, Bool.toNat_true, decide_eq_decide] <;> omega
  have hm := complexity_le_iff.mpr ⟨u.mapQueries e, h, (depth_mapQueries _ _).trans_le hd.le⟩
  rwa [complexity_threshold (by omega) (by omega)] at hm

private theorem address_relevant (k : ℕ)
    (t : DecisionTree (Fin k ⊕ ↥(weightLayer k (k / 2))) Bool)
    (he : ∀ x, t.eval x = (finishAddress (x ∘ Sum.inl)).eval x) :
    ∀ i, ∃ x, t.eval (update x i (!x i)) ≠ t.eval x := by
  rintro (i | ⟨a, ha⟩)
  · -- On a middle-layer address, set the data bits to the address bit to be flipped.
    obtain ⟨a, ha⟩ := weightLayer_nonempty (Nat.div_le_self k 2)
    have hw := mem_weightLayer.mp ha
    refine ⟨Sum.elim a (fun _ => a i), ?_⟩
    rw [he, he, Sum.update_elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inl]
    simp only [Sum.elim_inl]
    cases hi : a i
    · simp only [finishAddress, dite_eq_left hw, eval_node, Sum.elim_inr, Bool.not_false]
      simp only [weight_update_true hi, hw, dite_eq_right (Nat.succ_ne_self _),
        eval_leaf, decide_eq_true (Nat.lt_succ_self _)]
      decide
    · have hlt : weight (update a i false) < k / 2 := by
        have := weight_update_false hi
        omega
      simp only [finishAddress, dite_eq_left hw, eval_node, Sum.elim_inr, Bool.not_true,
        dite_eq_right hlt.ne, eval_leaf, decide_eq_false hlt.not_gt]
      decide
  · refine ⟨Sum.elim a (fun _ => false), ?_⟩
    rw [he, he, Sum.update_elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inl]
    simp only [finishAddress, dite_eq_left (mem_weightLayer.mp ha), eval_node, Sum.elim_inr,
      eval_leaf, update_self]
    decide

/-- A monotone function of decision-tree complexity `k + 1` with `k` address bits and a data bit for
each address of weight `k / 2`. All coordinates are relevant. Exactly `k.choose (k / 2)`
of them are absent from the first `k` levels. -/
theorem exists_monotone_address (k : ℕ) :
    let ι := Fin k ⊕ ↥(weightLayer k (k / 2))
    ∃ t : DecisionTree ι Bool, t.depth ≤ k + 1 ∧ complexity t.eval = k + 1 ∧ Monotone t.eval ∧
      Fintype.card ι = k + k.choose (k / 2) ∧
      #(univ \ (t.truncate k).allQueries) = k.choose (k / 2) ∧
      ∀ i, ∃ x, t.eval (update x i (!x i)) ≠ t.eval x := by
  intro ι
  let L : List ι := (univ.map Embedding.inl).toList
  let t := graft L (fun x => finishAddress (x ∘ Sum.inl)) (fun _ => false)
  have hL : L.length = k := by simp [L]
  have he (x : ι → Bool) : t.eval x = (finishAddress (x ∘ Sum.inl)).eval x := by
    have hm (i : Fin k) : (Sum.inl i : ι) ∈ L :=
      mem_toList.mpr (mem_map_of_mem Embedding.inl (mem_univ i))
    simp [t, eval_graft, comp_def, hm]
  have hc : Fintype.card ι = k + k.choose (k / 2) := by
    simp only [ι, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, card_weightLayer]
  have hd : t.depth ≤ k + 1 := by
    refine (depth_graft_le _ _ _ (d := 1) fun x => ?_).trans_eq (by rw [hL])
    unfold finishAddress
    split <;> simp
  have heq := le_antisymm (complexity_le_iff.mpr ⟨t, fun _ => rfl, hd⟩)
    (address_lower k t he)
  refine ⟨t, hd, heq, ?_, hc, ?_, ?_⟩
  · intro x y hxy
    have ha : x ∘ Sum.inl ≤ y ∘ Sum.inl := fun i => hxy (.inl i)
    rw [he, he]
    rcases (monotone_weight ha).eq_or_lt with h | h
    · rw [eq_of_le_of_weight_eq ha h]
      unfold finishAddress
      split
      · rename_i hw
        simpa using hxy (.inr ⟨y ∘ Sum.inl, mem_weightLayer.mpr hw⟩)
      · exact le_rfl
    · rcases lt_or_ge (weight (x ∘ Sum.inl)) (k / 2) with hx | hx
      · simp [finishAddress, hx.ne, hx.not_gt]
      · have hy := hx.trans_lt h
        simp [finishAddress, hy.ne', hy]
  · have hq : (t.truncate L.length).allQueries = L.toFinset :=
      allQueries_truncate_graft_length L _ _
    rw [hL] at hq
    rw [hq, card_sdiff_of_subset (subset_univ _), card_univ, hc]
    simp [L]
  · exact address_relevant k t he

/-- The largest possible number of relevant variables first queried at the final level
of a depth-`k + 1` monotone decision tree, over all coordinate types. -/
theorem isGreatest_card_relevant_notMem_allQueries_truncate (k : ℕ) :
    IsGreatest {n : ℕ | ∃ (ι : Type) (_ : DecidableEq ι)
      (t : DecisionTree ι Bool) (s : Finset ι),
        t.depth ≤ k + 1 ∧ Monotone t.eval ∧ #s = n ∧ (∀ i ∈ s, i ∉ (t.truncate k).allQueries) ∧
          (∀ i ∈ s, ∃ x, t.eval (update x i (!x i)) ≠ t.eval x)}
    (k.choose (k / 2)) := by
  constructor
  · obtain ⟨t, hd, _, hm, _, hc, hr⟩ := exists_monotone_address k
    exact ⟨_, _, t, univ \ (t.truncate k).allQueries, hd, hm, hc, fun i hi => (mem_sdiff.mp hi).2,
      fun i _ => hr i⟩
  · rintro n ⟨ι, d, t, s, hd, hm, rfl, hl, hr⟩
    simpa using card_le_choose_of_notMem_allQueries_truncate (k := k) (b := 0)
      hm (t := t) (fun _ => rfl) hd hl hr

end Cslib.DecisionTree
