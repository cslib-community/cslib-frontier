/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.ClampedRow

/-!
# Compressed rows as short lists

A compressed row is constant outside a short list of positions. The threshold and the new default
of a compression use ranks of the full row. Ranks of the listed positions, combined with
the old default, give the same quantities.

The positions are named by candidates from a finite type, for example the addresses of a program.

## Main definitions

* `Cslib.RowCompression.Lists`: an injective list containing every nondefault position. Listed
  positions may themselves have the default value.

## Main results

* `Cslib.RowCompression.Lists.threshold_eq`, `Cslib.RowCompression.Lists.newDefault_eq`,
  `Cslib.RowCompression.Lists.firstRank_eq`: the order statistics from a list.
* `Cslib.RowCompression.Lists.update`: a list of the compressed row from the retained candidates.
* `Cslib.RowCompression.Lists.clamp`: the list of a clamped row.

## References

* [OpenAI2026LogSpace], revision `7ef5c0cc`, Section 8.2, pp. 44–45, and Section 8.5,
  p. 50. The default copies in the rank computation are represented by taking the maximum
  with the stored default. Clamping preserves the default at omitted positions.
-/

public section

namespace Cslib.RowCompression

open Finset

variable {ι C : Type*}

/-- The candidates `R`, at the positions `pt`, list the row `w` with the default `z` on `s`:
different candidates have different positions in `s`, and outside of these positions the row is the
default. -/
structure Lists (s : Finset ι) (z : ℝ) (w : ι → Fin 2 → ℝ) (R : Finset C) (pt : C → ι) :
    Prop where
  inj : Set.InjOn pt R
  mem : ∀ c ∈ R, pt c ∈ s
  cover : ∀ y, (∀ c ∈ R, pt c ≠ y) → w y = defaultEntry z

namespace Lists

variable {s : Finset ι} {z ρ : ℝ} {w : ι → Fin 2 → ℝ} {R : Finset C} {pt : C → ι} {n k K : ℕ}

/-- The order statistics of a row function, from a list. -/
theorem max_kthLargest (h : Lists s z w R pt) (hz : 0 ≤ z) (hk : 0 < k) {f : (Fin 2 → ℝ) → ℝ}
    (hf : f (defaultEntry z) ≤ z) : max z (kthLargest k s fun y => f (w y)) =
      max z (kthLargest k R fun c => f (w (pt c))) := by
  classical
  refine eq_of_forall_lt_iff fun t => ?_
  rw [lt_max_iff, lt_max_iff]
  refine or_congr_right' fun ht => ?_
  push Not at ht
  rw [lt_kthLargest_iff hk (hz.trans ht), lt_kthLargest_iff hk (hz.trans ht)]
  have hcard : #{c ∈ R | t < f (w (pt c))} = #{y ∈ s | t < f (w y)} := by
    refine card_bij (fun c _ => pt c) (fun c hc => ?_) (fun c hc c' hc' he => ?_) fun y hy => ?_
    · obtain ⟨hc, ht⟩ := mem_filter.1 hc
      exact mem_filter.2 ⟨h.mem c hc, ht⟩
    · exact h.inj (mem_filter.1 hc).1 (mem_filter.1 hc').1 he
    · obtain ⟨hy, hty⟩ := mem_filter.1 hy
      by_contra hne
      push Not at hne
      have hd := h.cover y fun c hc he => hne c (mem_filter.2 ⟨hc, by rw [he]; exact hty⟩) he
      rw [hd] at hty
      linarith
  rw [hcard]

/-- Compute the compression threshold using the listed positions and the old default. -/
theorem threshold_eq (h : Lists s z w R pt) (hz : 0 ≤ z) (hn : 0 < n) : threshold s n ρ z w =
    max z (max ρ (kthLargest n R fun c => entrySize (w (pt c)))) := by
  rw [threshold, max_left_comm, h.max_kthLargest hz hn (by rw [entrySize_defaultEntry hz]),
    max_left_comm]

/-- Compute the new default using the listed positions for the first-signal rank. -/
theorem newDefault_eq (h : Lists s z w R pt) (hz : 0 ≤ z) (hK : 0 < K) :
    newDefault s n K ρ z w = max (threshold s n ρ z w)
      (min (max z (kthLargest K R fun c => w (pt c) 0)) (3 * threshold s n ρ z w)) := by
  rw [newDefault, h.max_kthLargest (f := fun v => v 0) hz hK (by simp [defaultEntry])]

/-- Compute the first-signal rank of the row using the listed positions and the default. -/
theorem firstRank_eq (h : Lists s z w R pt) (hz : 0 ≤ z) (hK : 0 < K) :
    firstRank s K z w = max z (kthLargest K R fun c => w (pt c) 0) := by
  rw [firstRank, h.max_kthLargest (f := fun v => v 0) hz hK (by simp [defaultEntry])]

/-- Keeping every listed position of size above twice the threshold gives a list of the compressed
row. -/
theorem update (h : Lists s z w R pt) (hz : 0 ≤ z) {R' : Finset C} (hR : R' ⊆ R)
    (hkeep : ∀ c ∈ R, 2 * threshold s n ρ z w < entrySize (w (pt c)) → c ∈ R') :
    Lists s (newDefault s n K ρ z w) (RowCompression.update s n K ρ z w) R' pt where
  inj := h.inj.mono hR
  mem c hc := h.mem c (hR hc)
  cover y hy := by
    refine update_eq_default_of_size_le ?_
    by_cases hl : ∃ c ∈ R, pt c = y
    · obtain ⟨c, hc, rfl⟩ := hl
      by_contra hlt
      exact hy c (hkeep c hc (not_le.1 hlt)) rfl
    · push Not at hl
      rw [h.cover y hl, entrySize_defaultEntry hz]
      linarith [le_threshold (s := s) (n := n) (ρ := ρ) (z := z) (w := w),
        threshold_nonneg (s := s) (n := n) (ρ := ρ) (z := z) (w := w)]

/-- The list of a clamped row. -/
theorem clamp {a : State ι} (h : Lists s a.defaultValue a.row R pt) (hz : 0 ≤ a.defaultValue)
    {B : ℝ} (hB : 0 ≤ B) : Lists s (clampState B a).defaultValue (clampState B a).row R pt where
  inj := h.inj
  mem := h.mem
  cover y hy := clampState_row_eq_default hB hz (h.cover y hy)

end Lists

end Cslib.RowCompression
