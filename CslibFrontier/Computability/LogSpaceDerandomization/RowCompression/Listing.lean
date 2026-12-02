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
of a compression are order statistics of the whole row, but those of the listed positions, together
with the old default, are the same. So a compression is computed from a list, and any list that
contains the positions of size above twice the threshold is a list of the compressed row.

The positions are named by candidates from a finite type, for example the addresses of a program.

## Main definitions

* `Cslib.RowCompression.Lists`: a list of the positions at which a row is not the default.

## Main results

* `Cslib.RowCompression.Lists.threshold_eq`, `Cslib.RowCompression.Lists.newDefault_eq`,
  `Cslib.RowCompression.Lists.firstRank_eq`: the order statistics from a list.
* `Cslib.RowCompression.Lists.add`: the list of a row with an increment.
* `Cslib.RowCompression.Lists.update`: the list of a compressed row.
* `Cslib.RowCompression.Lists.clamp`: the list of a clamped row.

## References

* [OpenAI2026LogSpace], revision `7ef5c0cc`, Section 8.2, pp. 44–45, and Section 8.5,
  p. 50. The default copies in the rank computation are represented by taking the maximum
  with the stored default. The update receives an injective list of real positions containing
  every entry above twice the threshold. Clamping preserves the default at omitted positions.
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

/-- **The list of a row with an increment.** New candidates are listed if they are at new
positions. -/
theorem add (h : Lists s z w R pt) {E : Type*} {T : Finset E} {pt' : E → ι} {Δ : ι → Fin 2 → ℝ}
    (hinj : Set.InjOn pt' T) (hmem : ∀ e ∈ T, pt' e ∈ s) (hnew : ∀ e ∈ T, ∀ c ∈ R, pt c ≠ pt' e)
    (hΔ : ∀ y, (∀ c ∈ R, pt c ≠ y) → (∀ e ∈ T, pt' e ≠ y) → Δ y = 0) :
    Lists s z (w + Δ) (R.disjSum T) (Sum.elim pt pt') where
  inj := by
    rintro (c | e) hc (c' | e') hc' he
    · exact congrArg _ (h.inj (inl_mem_disjSum.1 hc) (inl_mem_disjSum.1 hc') he)
    · exact absurd he (hnew _ (inr_mem_disjSum.1 hc') _ (inl_mem_disjSum.1 hc))
    · exact absurd he.symm (hnew _ (inr_mem_disjSum.1 hc) _ (inl_mem_disjSum.1 hc'))
    · exact congrArg _ (hinj (inr_mem_disjSum.1 hc) (inr_mem_disjSum.1 hc') he)
  mem := by
    rintro (c | e) hc
    · exact h.mem _ (inl_mem_disjSum.1 hc)
    · exact hmem _ (inr_mem_disjSum.1 hc)
  cover y hy := by
    have h₁ : ∀ c ∈ R, pt c ≠ y := fun c hc => hy (.inl c) (inl_mem_disjSum.2 hc)
    have h₂ : ∀ e ∈ T, pt' e ≠ y := fun e he => hy (.inr e) (inr_mem_disjSum.2 he)
    rw [Pi.add_apply, h.cover y h₁, hΔ y h₁ h₂, add_zero]

/-- **The list of a compressed row**: it is enough to keep the candidates of size above twice the
threshold. -/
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

/-- A list of candidates of size above the threshold is shorter than the rank of the threshold. -/
theorem card_lt (h : Lists s z w R pt) (hn : 0 < n)
    (hkeep : ∀ c ∈ R, threshold s n ρ z w < entrySize (w (pt c))) : #R < n := by
  classical
  refine (card_le_card_of_injOn pt (fun c hc => ?_) h.inj).trans_lt
    (card_candidates_lt (s := s) (ρ := ρ) (z := z) (w := w) hn)
  exact mem_coe.2 (mem_filter.2 ⟨h.mem c hc, hkeep c hc⟩)

/-- The list of a clamped row. -/
theorem clamp {a : State ι} (h : Lists s a.defaultValue a.row R pt) (hz : 0 ≤ a.defaultValue)
    {B : ℝ} (hB : 0 ≤ B) : Lists s (clampState B a).defaultValue (clampState B a).row R pt where
  inj := h.inj
  mem := h.mem
  cover y hy := clampState_row_eq_default hB hz (h.cover y hy)

/-- The candidates may be renamed. -/
theorem rename (h : Lists s z w R pt) {E : Type*} {T : Finset E} {f : E → C}
    (hf : Set.BijOn f T R) : Lists s z w T (pt ∘ f) where
  inj := h.inj.comp hf.injOn hf.mapsTo
  mem e he := h.mem _ (hf.mapsTo he)
  cover y hy := h.cover y fun c hc hcy => by
    obtain ⟨e, he, rfl⟩ := hf.surjOn hc
    exact hy e he hcy

/-- The empty list of the zero row. -/
theorem empty : Lists s 0 (0 : ι → Fin 2 → ℝ) (∅ : Finset C) pt where
  inj := by simp
  mem := by simp
  cover y _ := by
    funext ν
    simp [defaultEntry]

end Lists

end Cslib.RowCompression
