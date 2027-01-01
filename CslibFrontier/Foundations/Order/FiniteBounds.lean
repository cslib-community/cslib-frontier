/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Finset/Max.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# A common point between finite mixed bounds

A finite family of lower and upper bounds has a common point when every lower bound is
compatible with every upper bound. Each endpoint can be open or closed. A strict endpoint on
either side makes the corresponding pairwise compatibility strict; when two extremal endpoints
coincide, pairwise compatibility therefore forces both endpoints to be closed.

The empty-family cases use the absence of endpoints in a linearly ordered field. This statement is
the common order-theoretic step behind matrix Fourier–Motzkin elimination and the executable
rational Fourier–Motzkin procedure.
-/

public section

namespace Cslib.ForMathlib.Finset

open scoped Classical in
/-- Choose a point satisfying finite lower and upper bounds, each individually strict or weak.

Pairwise compatibility must be strict exactly when at least one of the two endpoints is strict.
The statement includes empty lower or upper families. -/
theorem exists_between_of_pairwise_mixed {α β K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (L : Finset α) (U : Finset β) (lo : α → K) (hi : β → K)
    (lowerStrict : α → Bool) (upperStrict : β → Bool)
    (hpair : ∀ l ∈ L, ∀ u ∈ U,
      if lowerStrict l || upperStrict u then lo l < hi u else lo l ≤ hi u) :
    ∃ x, (∀ l ∈ L, if lowerStrict l then lo l < x else lo l ≤ x) ∧
      ∀ u ∈ U, if upperStrict u then x < hi u else x ≤ hi u := by
  have of_lt {s : Bool} {a b : K} (h : a < b) : if s then a < b else a ≤ b := by
    cases s <;> simp only [if_false, if_true, h, h.le]
  by_cases hL : L.Nonempty
  · obtain ⟨l₀, hl₀L, hl₀_max⟩ := Finset.exists_max_image L lo hL
    by_cases hU : U.Nonempty
    · obtain ⟨u₀, hu₀U, hu₀_min⟩ := Finset.exists_min_image U hi hU
      by_cases hlt : lo l₀ < hi u₀
      · refine ⟨(lo l₀ + hi u₀) / 2, fun l hl => of_lt ?_,
          fun u hu => of_lt ?_⟩
        · linarith [hl₀_max l hl]
        · linarith [hu₀_min u hu]
      · have hle : lo l₀ ≤ hi u₀ := by
          have hp := hpair l₀ hl₀L u₀ hu₀U
          cases hs : lowerStrict l₀ || upperStrict u₀
          · simpa only [hs, if_false] using hp
          · exact (by simpa only [hs, if_true] using hp).le
        have heq : lo l₀ = hi u₀ := le_antisymm hle (not_lt.mp hlt)
        refine ⟨lo l₀, fun l hl => ?_, fun u hu => ?_⟩
        · cases hls : lowerStrict l
          · simpa only [hls, if_false] using hl₀_max l hl
          · have hp := hpair l hl u₀ hu₀U
            simpa only [hls, Bool.true_or, if_true, heq] using hp
        · cases hus : upperStrict u
          · simpa only [hus, if_false] using heq.le.trans (hu₀_min u hu)
          · have hp := hpair l₀ hl₀L u hu
            simpa only [hus, Bool.or_true, if_true] using hp
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      refine ⟨lo l₀ + 1, fun l hl => of_lt (by linarith [hl₀_max l hl]),
        fun u hu => (Finset.notMem_empty u (hU ▸ hu)).elim⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hL
    by_cases hU : U.Nonempty
    · obtain ⟨u₀, hu₀U, hu₀_min⟩ := Finset.exists_min_image U hi hU
      refine ⟨hi u₀ - 1, fun l hl => (Finset.notMem_empty l (hL ▸ hl)).elim,
        fun u hu => of_lt (by linarith [hu₀_min u hu])⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      exact ⟨0, fun l hl => (Finset.notMem_empty l (hL ▸ hl)).elim,
        fun u hu => (Finset.notMem_empty u (hU ▸ hu)).elim⟩

end Cslib.ForMathlib.Finset
