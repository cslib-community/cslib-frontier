/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin

/-!
# Counting cuts of a chain in the Boolean cube

Assign each coordinate a label in `Fin N`. Raising a common threshold turns all coordinates
with the same label on together. This file gives an original counting argument for an event
that can be forced at one threshold by setting the bits of a block.

## Main definitions

* `Cslib.BitString.chainCut` selects the coordinates whose labels lie below the threshold.

## Main results

* `Cslib.BitString.le_card_filter_chainCut` bounds the number of successful labelings from
  below when every admissible labeling outside the block admits a successful completion.
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- The bit at `i` turns on when the threshold `a` passes the label `z i`. -/
@[expose] def chainCut (z : ι → Fin N) (a : ℕ) : ι → Bool :=
  fun i => decide ((z i).val < a)

/-- Suppose the labels in `T` are unrestricted and each cut from the box `D` can be made to
satisfy `W` by changing only the bits in `T`. If at least `l` labels give each bit value,
every admissible labeling outside `T` contributes at least `l ^ #T` successful labelings. -/
theorem le_card_filter_chainCut (a l : ℕ) (hl : l ≤ a) (hu : a + l ≤ N)
    (T : Finset ι) (D : ι → Finset (Fin N)) (hD : ∀ i ∈ T, D i = univ)
    (W : (ι → Bool) → Prop) [DecidablePred W]
    (hw : ∀ z : ι → Fin N, (∀ i, z i ∈ D i) →
      ∃ y, (∀ i, i ∉ T → y i = chainCut z a i) ∧ W y) :
    (∏ i ∈ univ \ T, #(D i)) * l ^ #T ≤
      #{z : ι → Fin N | (∀ i, z i ∈ D i) ∧ W (chainCut z a)} := by
  let B (i : ι) := {x ∈ D i | i ∈ T → x.val < l}
  have hB : #(Fintype.piFinset B) = (∏ i ∈ univ \ T, #(D i)) * l ^ #T := by
    rw [Fintype.card_piFinset, ← prod_sdiff (subset_univ T), ← prod_const]
    refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun i hi => ?_)
    · simp [B, (mem_sdiff.mp hi).2]
    · simp [B, hi, hD i hi, Fin.card_filter_val_lt, min_eq_right (show l ≤ N by omega)]
  -- Fold the upper interval back onto the lower one in the block.
  let fold (w : ι → Fin N) (i : ι) : Fin N :=
    if i ∈ T ∧ a ≤ (w i).val then ⟨(w i).val - a, by omega⟩ else w i
  rw [← hB]
  apply card_le_card_of_surjOn fold
  intro z hz
  simp only [mem_coe, Fintype.mem_piFinset, B, mem_filter, forall_and] at hz
  obtain ⟨hzD, hzT⟩ := hz
  obtain ⟨y, hy, hW⟩ := hw z hzD
  -- Encode the desired bit by choosing between two disjoint intervals of length `l`.
  let w (i : ι) : Fin N :=
    if h : i ∈ T ∧ y i = false then
      ⟨a + (z i).val, lt_of_lt_of_le (Nat.add_lt_add_left (hzT i h.1) a) hu⟩
    else z i
  have h (i : ι) : w i ∈ D i ∧ chainCut w a i = y i ∧ fold w i = z i := by
    by_cases hi : i ∈ T
    · have hlt := lt_of_lt_of_le (hzT i hi) hl
      cases hbit : y i <;> simp [w, fold, chainCut, hD i hi, hi, hbit, hlt, hlt.not_ge]
    · simp [w, fold, chainCut, hi, hy i hi, hzD i]
  simp only [forall_and, ← funext_iff] at h
  obtain ⟨hwD, hcut, hfold⟩ := h
  exact ⟨w, mem_filter.mpr ⟨mem_univ _, hwD, hcut.symm ▸ hW⟩, hfold⟩

end Cslib.BitString
