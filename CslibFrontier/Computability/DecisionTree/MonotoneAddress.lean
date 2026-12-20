/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Truncate
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Computability.DecisionTree.MonotoneRelevance
import CslibFrontier.Computability.DecisionTree.Symmetric

/-!
# The sharp last-level bound for monotone decision trees

Read `k` address bits. Below weight `k / 2` output false, above it output true, and at
weight `k / 2` read a distinct data bit for each address. Two comparable addresses on
that layer coincide, so the choice among data bits preserves monotonicity.

This variant of Wegener's addressing construction in [Wellens, §5, p. 17][Wellens2022]
uses the lower middle layer for every `k`. Identifying all data bits with one fresh bit
gives a threshold on `k + 1` variables, proving that the depth is optimal.
Combining it with the original bound
`Cslib.DecisionTree.card_le_choose_of_notMem_allQueries_truncate` at `b = 0` gives the exact
maximum number of relevant coordinates absent from the first `k` levels at depth `k + 1`.

## Main results

* `Cslib.DecisionTree.exists_monotone_address`: constructs a monotone Boolean function on
  `k + k.choose (k / 2)` variables of exact decision-tree complexity `k + 1` in which every
  variable is relevant and `k.choose (k / 2)` are absent from the first `k` levels.
* `Cslib.DecisionTree.isGreatest_card_relevant_notMem_allQueries_truncate`: gives the exact maximum
  number of relevant coordinates absent from the first `k` levels at depth `k + 1`.

## References

* [J. Wellens, *Relationships between the number of inputs and other complexity measures
  of Boolean functions*][Wellens2022]
-/

public section

namespace Cslib.DecisionTree

open BitString Finset Function

private def finishAddress {k : ℕ} (a : BitString k) :
    DecisionTree (Fin k ⊕ ↥(weightLayer k (k / 2))) Bool :=
  if h : weight a = k / 2 then
    node (.inr ⟨a, mem_weightLayer.mpr h⟩) (leaf false) (leaf true)
  else leaf (decide (k / 2 < weight a))

private theorem eval_finishAddress {k : ℕ} (a : BitString k)
    (x : (Fin k ⊕ ↥(weightLayer k (k / 2))) → Bool) :
    (finishAddress a).eval x =
      if h : weight a = k / 2 then x (.inr ⟨a, mem_weightLayer.mpr h⟩)
      else decide (k / 2 < weight a) := by
  unfold finishAddress
  split <;> simp

-- Identifying all data variables cannot increase depth. It yields a threshold,
-- which is evasive even though the threshold need not be a strict majority.
private theorem address_lower {k : ℕ} {κ : Type*} [Finite κ]
    (e : (Fin k ⊕ ↥(weightLayer k (k / 2))) ≃ κ) (t : DecisionTree κ Bool)
    (he : ∀ y, t.eval y = (finishAddress (y ∘ e ∘ Sum.inl)).eval (y ∘ e)) :
    k + 1 ≤ complexity t.eval := by
  let q : κ → Fin (k + 1) := Sum.elim Fin.succ (fun _ => 0) ∘ e.symm
  obtain ⟨u, hu, hd⟩ := exists_computes_depth_eq_complexity t.eval
  have h : (u.mapQueries q).Computes (threshold (k + 1) (k / 2 + 1)) := by
    intro x
    have hcomp : (x ∘ q) ∘ e = x ∘ Sum.elim Fin.succ (fun _ => 0) := by
      funext i
      simp [q]
    rw [eval_mapQueries, hu, he, ← comp_assoc (x ∘ q), hcomp, eval_finishAddress,
      threshold_apply, weight_cons_succ]
    change (if h : weight (fun i : Fin k => x i.succ) = k / 2 then x 0
      else decide (k / 2 < weight (fun i : Fin k => x i.succ))) = _
    apply Bool.eq_iff_iff.mpr
    split <;> cases x 0 <;>
      simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, false_iff, true_iff,
        decide_eq_true_eq] <;>
      omega
  have hm := complexity_le_iff.mpr ⟨u.mapQueries q, h, (depth_mapQueries _ _).trans_le hd.le⟩
  rwa [complexity_threshold (by omega) (by omega)] at hm

private theorem address_relevant {k : ℕ} {κ : Type*} [DecidableEq κ]
    (e : (Fin k ⊕ ↥(weightLayer k (k / 2))) ≃ κ) (t : DecisionTree κ Bool)
    (he : ∀ y, t.eval y = (finishAddress (y ∘ e ∘ Sum.inl)).eval (y ∘ e)) :
    ∀ j, ∃ y, t.eval (update y j (!y j)) ≠ t.eval y := by
  intro j
  obtain ⟨i, rfl⟩ := e.surjective j
  suffices ∃ x, (finishAddress (update x i (!x i) ∘ Sum.inl)).eval (update x i (!x i)) ≠
      (finishAddress (x ∘ Sum.inl)).eval x by
    obtain ⟨x, hx⟩ := this
    refine ⟨x ∘ e.symm, ?_⟩
    rw [he, he, ← comp_assoc _ e Sum.inl, ← comp_assoc _ e Sum.inl]
    simpa [update_comp_eq_of_injective _ e.injective, comp_assoc] using hx
  rcases i with i | ⟨a, ha⟩
  · -- On a middle-layer address, set the data bits to the address bit to be flipped.
    obtain ⟨a, ha⟩ := weightLayer_nonempty (Nat.div_le_self k 2)
    have hw := mem_weightLayer.mp ha
    refine ⟨Sum.elim a (fun _ => a i), ?_⟩
    rw [Sum.update_elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inl, eval_finishAddress,
      eval_finishAddress, dite_eq_left hw]
    cases hi : a i
    · simp [weight_update_true hi, hw, hi]
    · have hlt : weight (update a i false) < k / 2 := by
        have := weight_update_false hi
        omega
      simp [hlt.ne, hlt.not_gt, hi]
  · refine ⟨Sum.elim a (fun _ => false), ?_⟩
    rw [Sum.update_elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inl, eval_finishAddress,
      eval_finishAddress, dite_eq_left (mem_weightLayer.mp ha),
      dite_eq_left (mem_weightLayer.mp ha)]
    simp

/-- A monotone Boolean function on `k + k.choose (k / 2)` variables of exact decision-tree
complexity `k + 1`. Every coordinate is relevant, and `k.choose (k / 2)` of them are absent
from the first `k` levels of a witnessing depth-`k + 1` tree. -/
theorem exists_monotone_address (k : ℕ) :
    ∃ t : DecisionTree (Fin (k + k.choose (k / 2))) Bool,
      t.depth ≤ k + 1 ∧ complexity t.eval = k + 1 ∧ Monotone t.eval ∧
      #(univ \ (t.truncate k).allQueries) = k.choose (k / 2) ∧
      ∀ i, ∃ x, t.eval (update x i (!x i)) ≠ t.eval x := by
  let ι := Fin k ⊕ ↥(weightLayer k (k / 2))
  have hc : Fintype.card ι = k + k.choose (k / 2) := by
    simp only [ι, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, card_weightLayer]
  let e : ι ≃ Fin (k + k.choose (k / 2)) := Fintype.equivFinOfCardEq hc
  let L : List (Fin (k + k.choose (k / 2))) := (univ.map (Embedding.inl.trans e.toEmbedding)).toList
  let t := graft L (fun y => (finishAddress (y ∘ e ∘ Sum.inl)).mapQueries e) (fun _ => false)
  have hL : L.length = k := by simp [L]
  have he (y : Fin (k + k.choose (k / 2)) → Bool) :
      t.eval y = (finishAddress (y ∘ e ∘ Sum.inl)).eval (y ∘ e) := by
    have hfun : (fun j => if j ∈ L then y j else false) ∘ e ∘ Sum.inl = y ∘ e ∘ Sum.inl := by
      funext i
      exact ite_eq_left (mem_toList.mpr
        (mem_map_of_mem (Embedding.inl.trans e.toEmbedding) (mem_univ i)))
    rw [eval_graft, eval_mapQueries, hfun]
  have hd : t.depth ≤ k + 1 := by
    refine (depth_graft_le _ _ _ (d := 1) fun y => (depth_mapQueries _ _).trans_le ?_).trans_eq
      (by rw [hL])
    unfold finishAddress
    split <;> simp
  have heq := le_antisymm (complexity_le_iff.mpr ⟨t, fun _ => rfl, hd⟩) (address_lower e t he)
  refine ⟨t, hd, heq, ?_, ?_, address_relevant e t he⟩
  · intro x y hxy
    have ha : x ∘ e ∘ Sum.inl ≤ y ∘ e ∘ Sum.inl := fun i => hxy (e (.inl i))
    rw [he, he, eval_finishAddress, eval_finishAddress]
    rcases (monotone_weight ha).eq_or_lt with h | h
    · rw [eq_of_le_of_weight_eq ha h]
      split
      · exact hxy (e (.inr ⟨y ∘ e ∘ Sum.inl, mem_weightLayer.mpr ‹_›⟩))
      · exact le_rfl
    · rcases lt_or_ge (weight (x ∘ e ∘ Sum.inl)) (k / 2) with hx | hx
      · simp [hx.ne, hx.not_gt]
      · have hy := hx.trans_lt h
        simp [hy.ne', hy]
  · have hq : (t.truncate L.length).allQueries = L.toFinset :=
      allQueries_truncate_graft_length L _ _
    rw [hL] at hq
    rw [hq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    simp [L]

/-- The largest possible number of relevant variables first queried at the final level
of a depth-`k + 1` monotone decision tree, over all coordinate types. -/
theorem isGreatest_card_relevant_notMem_allQueries_truncate (k : ℕ) :
    IsGreatest {n : ℕ | ∃ (ι : Type) (_ : DecidableEq ι)
      (t : DecisionTree ι Bool) (s : Finset ι),
        t.depth ≤ k + 1 ∧ Monotone t.eval ∧ #s = n ∧ (∀ i ∈ s, i ∉ (t.truncate k).allQueries) ∧
          (∀ i ∈ s, ∃ x, t.eval (update x i (!x i)) ≠ t.eval x)}
    (k.choose (k / 2)) := by
  constructor
  · obtain ⟨t, hd, _, hm, hc, hr⟩ := exists_monotone_address k
    exact ⟨_, _, t, univ \ (t.truncate k).allQueries, hd, hm, hc, fun i hi => (mem_sdiff.mp hi).2,
      fun i _ => hr i⟩
  · rintro n ⟨ι, d, t, s, hd, hm, rfl, hl, hr⟩
    simpa using card_le_choose_of_notMem_allQueries_truncate (k := k) (b := 0)
      hm (t := t) (fun _ => rfl) hd hl hr

end Cslib.DecisionTree
