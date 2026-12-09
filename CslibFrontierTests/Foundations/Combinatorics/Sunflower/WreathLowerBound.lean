/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.Sunflower.WreathLowerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for hemi-icosahedron wreath lower bounds

Verifies non-vacuity witnesses at `k = 1` (`w = 3`, `10` and `20` sets), `k = 2` (`w = 9`,
`10,000` and `20,000` sets, spread `20000 ^ (1 / 9) > 3`), and `k = 3` (`w = 27`, simultaneously
pairwise intersecting and `3`-sunflower-free with spread `> 3`), plus sharpness witnesses.
-/

namespace CslibFrontierTests.Sunflower.WreathLowerBound

open Finset Cslib Cslib.Sunflower

/-! ### 1. Base designs (`hemiIcosahedron` and `doubleHemi`) -/

/-- `hemiIcosahedron` has `10` triples, is pairwise intersecting, `2`-spread, and
`3`-sunflower-free. -/
example :
    #hemiIcosahedron = 10 ∧
      (∀ s ∈ hemiIcosahedron, #s = 3) ∧
      PairwiseIntersecting hemiIcosahedron ∧
      IsSpread (2 : ℝ) hemiIcosahedron ∧
      ¬ ContainsSunflower 3 hemiIcosahedron :=
  ⟨card_hemiIcosahedron, card_of_mem_hemiIcosahedron, pairwiseIntersecting_hemiIcosahedron,
    isSpread_two_hemiIcosahedron, not_containsSunflower_three_hemiIcosahedron⟩

/-- `doubleHemi` has `20` triples on `Fin 12` without a `3`-sunflower (`f(3, 3) = 20`). -/
example :
    #doubleHemi = 20 ∧
      (∀ s ∈ doubleHemi, #s = 3) ∧
      ¬ ContainsSunflower 3 doubleHemi :=
  ⟨card_doubleHemi, fun _ hs => card_of_mem_doubleHemi hs, not_containsSunflower_three_doubleHemi⟩

/-! ### 2. Concrete non-vacuity witnesses at `k = 1`, `k = 2`, and `k = 3` -/

/-- `k = 1` (`w = 3`): `hemiWreath10 1` has `10` sets of size `3` on `6` vertices, is pairwise
intersecting, `3`-sunflower-free, and `2`-spread (since `hemiWreathSpread 0 = 2`). -/
example :
    Fintype.card (HemiVert 1) = 6 ∧
      #(hemiWreath10 1) = 10 ∧
      (∀ s ∈ hemiWreath10 1, #s = 3) ∧
      PairwiseIntersecting (hemiWreath10 1) ∧
      ¬ ContainsSunflower 3 (hemiWreath10 1) ∧
      IsSpread (2 : ℝ) (hemiWreath10 1) := by
  have hsp : IsSpread (2 : ℝ) (hemiWreath10 1) := by
    have h := isSpread_hemiWreath10 (k := 1) (by decide)
    have h2 : hemiWreathSpread 0 = 2 := by
      have hpow := hemiWreathSpread_pow 0
      simpa using hpow
    simpa [h2] using h
  exact ⟨by rw [card_hemiVert]; norm_num, by rw [card_hemiWreath10]; norm_num,
    fun _ hs => (card_of_mem_hemiWreath10 1 hs).trans (by norm_num),
    pairwiseIntersecting_hemiWreath10 1,
    not_containsSunflower_three_hemiWreath10 1, hsp⟩

/-- `k = 1` (`w = 3`): `hemiWreath20 1` has `20` sets of size `3` on `12` vertices, is
`3`-sunflower-free, and has exact spread `20 ^ (1 / 3)`. -/
example :
    Fintype.card (DoubleHemiVert 1) = 12 ∧
      #(hemiWreath20 1) = 20 ∧
      (∀ s ∈ hemiWreath20 1, #s = 3) ∧
      ¬ ContainsSunflower 3 (hemiWreath20 1) ∧
      IsSpread (hemiWreathSpread 1) (hemiWreath20 1) :=
  ⟨by rw [card_doubleHemiVert (by norm_num)]; norm_num,
    by rw [card_hemiWreath20 (by norm_num)]; norm_num,
    fun _ hs => (card_of_mem_hemiWreath20 (by norm_num) hs).trans (by norm_num),
    not_containsSunflower_three_hemiWreath20 1, isSpread_hemiWreath20 (by norm_num)⟩

/-- `k = 2` (`w = 9`): `hemiWreath10 2` has `10,000` sets of size `9` on `36` vertices, is
simultaneously pairwise intersecting and `3`-sunflower-free, with exact spread `20 ^ (1 / 3)`. -/
example :
    Fintype.card (HemiVert 2) = 36 ∧
      #(hemiWreath10 2) = 10000 ∧
      (∀ s ∈ hemiWreath10 2, #s = 9) ∧
      PairwiseIntersecting (hemiWreath10 2) ∧
      ¬ ContainsSunflower 3 (hemiWreath10 2) ∧
      IsSpread (hemiWreathSpread 1) (hemiWreath10 2) :=
  ⟨by rw [card_hemiVert]; norm_num, by rw [card_hemiWreath10]; norm_num,
    fun _ hs => (card_of_mem_hemiWreath10 2 hs).trans (by norm_num),
    pairwiseIntersecting_hemiWreath10 2,
    not_containsSunflower_three_hemiWreath10 2, isSpread_hemiWreath10 (k := 2) (by norm_num)⟩

/-- `k = 2` (`w = 9`): `hemiWreath20 2` has `20,000` sets of size `9` on `72` vertices, is
`3`-sunflower-free, and has exact spread `20000 ^ (1 / 9) > 3` (strictly beating
`graphFamily`'s `κ = 2` for `p = 3`). -/
example :
    Fintype.card (DoubleHemiVert 2) = 72 ∧
      #(hemiWreath20 2) = 20000 ∧
      (∀ s ∈ hemiWreath20 2, #s = 9) ∧
      ¬ ContainsSunflower 3 (hemiWreath20 2) ∧
      IsSpread (hemiWreathSpread 2) (hemiWreath20 2) ∧
      (3 : ℝ) < hemiWreathSpread 2 :=
  ⟨by rw [card_doubleHemiVert (by norm_num)]; norm_num,
    by rw [card_hemiWreath20 (by norm_num)]; norm_num,
    fun _ hs => (card_of_mem_hemiWreath20 (by norm_num) hs).trans (by norm_num),
    not_containsSunflower_three_hemiWreath20 2, isSpread_hemiWreath20 (by norm_num),
    three_lt_hemiWreathSpread_two⟩

/-- `k = 3` (`w = 27`): `hemiWreath10 3` is simultaneously pairwise intersecting (`p = 2`) and
`3`-sunflower-free (`p = 3`) with exact spread `20000 ^ (1 / 9) > 3`. -/
example :
    #(hemiWreath10 3) = 10 ^ 13 ∧
      (∀ s ∈ hemiWreath10 3, #s = 27) ∧
      PairwiseIntersecting (hemiWreath10 3) ∧
      ¬ ContainsSunflower 3 (hemiWreath10 3) ∧
      IsSpread (3 : ℝ) (hemiWreath10 3) :=
  ⟨by rw [card_hemiWreath10]; norm_num,
    fun _ hs => (card_of_mem_hemiWreath10 3 hs).trans (by norm_num),
    pairwiseIntersecting_hemiWreath10 3, not_containsSunflower_three_hemiWreath10 3,
    (isSpread_hemiWreath10 (k := 3) (by norm_num)).mono (by norm_num)
      three_lt_hemiWreathSpread_two.le⟩

/-- Sharpness witnesses: `hemiWreath10 1` is not `3`-spread (exact spread is `2`), and
`hemiWreath20 2` is not `4`-spread (exact spread is `< √10 < 4`). -/
example : ¬ IsSpread (3 : ℝ) (hemiWreath10 1) ∧ ¬ IsSpread (4 : ℝ) (hemiWreath20 2) := by
  have h0 : hemiWreathSpread 0 < 3 := by
    have hpow := hemiWreathSpread_pow 0
    have h2 : hemiWreathSpread 0 = 2 := by simpa using hpow
    linarith
  have h2 : hemiWreathSpread 2 < 4 := by
    have hsq := hemiWreathSpread_sq_le_ten 2
    nlinarith [hemiWreathSpread_pos 2]
  exact ⟨not_isSpread_hemiWreath10_of_lt (k := 1) (by decide) h0,
    not_isSpread_hemiWreath20_of_lt (k := 2) (by decide) h2⟩

end CslibFrontierTests.Sunflower.WreathLowerBound
