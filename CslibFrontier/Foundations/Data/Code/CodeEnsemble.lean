/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Linear

/-!
# Ensembles of linear codes with bounded multiplicity

An *ensemble* is a finite indexed family of linear codes, so that equal codes are counted with
multiplicity. If every nonzero word lies in at most `L` of the codes, then a union bound over the
nonzero words of a Hamming ball limits the number of codes with small minimum distance. An
ensemble with more members than that contains a code of large minimum distance. The Wozencraft,
shortened cyclic and Goppa ensembles are instances, with `L` small compared with the size of the
ensemble, and so each attains the Gilbert–Varshamov bound.

## Main results

* `Cslib.Code.card_filter_minDist_lt_le_of_multiplicity_le` bounds the number of codes with
  minimum distance below a threshold.
* `Cslib.Code.exists_le_minDist_of_multiplicity_le` extracts a code with large minimum distance.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Proposition 12.6, p. 376; Problems 12.10(6) and
  12.11(5), pp. 388–390][Roth2006]
-/

public section

namespace Cslib.Code

open Finset

variable {σ ι F : Type*} [Fintype ι] [DecidableEq ι] [Ring F] [Fintype F] [DecidableEq F]
  {S : Finset σ} {C : σ → Submodule F (ι → F)} {L : ℕ}

open Classical in
/-- If every nonzero word lies in at most `L` codes of an ensemble, then at most `L * (V - 1)` of
the codes have minimum distance less than `d`, where `V` is the volume of the Hamming ball of
radius `d - 1`. For `d = 0` the radius truncates to zero and both sides vanish. -/
theorem card_filter_minDist_lt_le_of_multiplicity_le
    (hL : ∀ w : ι → F, w ≠ 0 → #{s ∈ S | w ∈ C s} ≤ L) (d : ℕ) :
    #{s ∈ S | minDist (C s : Set (ι → F)) < (d : ℕ∞)} ≤
      L * (#{w : ι → F | hammingNorm w ≤ d - 1} - 1) := by
  let ball : Finset (ι → F) := {w : ι → F | hammingNorm w ≤ d - 1}
  have hz : 0 ∈ ball := by simp [ball]
  rw [mul_comm, ← card_erase_of_mem hz]
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul (ball.erase 0)
    (fun w => {s ∈ S | w ∈ C s}) _ fun w hw => hL w (mem_erase.mp hw).1)
  intro s hs
  obtain ⟨hsS, h⟩ := mem_filter.mp hs
  rw [← not_le, le_minDist_iff_hammingNorm] at h
  push Not at h
  obtain ⟨w, hw, hw0, hwd⟩ := h
  exact mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hw0, mem_filter.mpr
    ⟨mem_univ _, Nat.le_sub_one_of_lt (Nat.cast_lt.mp hwd)⟩⟩, mem_filter.mpr ⟨hsS, hw⟩⟩

open Classical in
/-- If every nonzero word lies in at most `L` codes of an ensemble with more than `L * (V - 1)`
members, where `V` is the volume of the Hamming ball of radius `d - 1`, then some code in the
ensemble has minimum distance at least `d`. -/
theorem exists_le_minDist_of_multiplicity_le
    (hL : ∀ w : ι → F, w ≠ 0 → #{s ∈ S | w ∈ C s} ≤ L) {d : ℕ}
    (hS : L * (#{w : ι → F | hammingNorm w ≤ d - 1} - 1) < #S) :
    ∃ s ∈ S, (d : ℕ∞) ≤ minDist (C s : Set (ι → F)) := by
  by_contra! h
  refine ((card_filter_minDist_lt_le_of_multiplicity_le hL d).trans_lt hS).ne ?_
  rw [filter_true_of_mem h]

end Cslib.Code
