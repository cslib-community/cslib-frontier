/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic

/-!
# Focused boundary checks for strengthened `HoffmanSingletonMooreAndFriendship` theorems

Exercises the four strengthened graph theorems on their newly admitted boundaries under
`assert_not_exists Real`: unconditional `simp` of `mooreBound` at zero, positive, and symbolic
degree; `card_le_sq_add_one_of_forall_edist_le_two` at `k = 0` and `k = 7`;
`IsStronglyRegular.scott_krein_bounds` without `1 ≤ d`; and `isStronglyRegular_paleySRGGraph`
without `5 ≤ Fintype.card F`.
-/

assert_not_exists Real

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.MooreAndPaleyBoundaries

open Cslib.Combinatorics.MooreAndFriendship

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem card_zmod5_mod4 : Fintype.card (ZMod 5) % 4 = 1 := by
  rw [ZMod.card 5]

example : mooreBound 0 2 = 1 := by
  simp

example : mooreBound 7 2 = 50 := by
  simp

example (k : ℕ) : mooreBound k 2 = k ^ 2 + 1 := by
  simp

example : Fintype.card (Fin 1) ≤ 0 ^ 2 + 1 :=
  card_le_sq_add_one_of_forall_edist_le_two (⊥ : SimpleGraph (Fin 1)) (k := 0) (0 : Fin 1)
    (fun v => by simp)
    (fun v => by
      have hv : v = 0 := Subsingleton.elim v 0
      subst hv
      simp)

example : Fintype.card HoffmanSingletonVertex ≤ 7 ^ 2 + 1 := by
  obtain ⟨hmoore, _, _, hdiam⟩ := isMooreGraphGirthFive_hoffmanSingletonGraph
  exact card_le_sq_add_one_of_forall_edist_le_two hoffmanSingletonGraph
    (.inl (0, 0)) (fun v => (hmoore.regular v).le) (hdiam (.inl (0, 0)))

example :
    let r : ℤ := ((0 : ℤ) - (1 : ℤ) + (5 : ℤ)) / 2
    let s : ℤ := ((0 : ℤ) - (1 : ℤ) - (5 : ℤ)) / 2
    2 * r = (0 : ℤ) - (1 : ℤ) + (5 : ℤ) ∧
      2 * s = (0 : ℤ) - (1 : ℤ) - (5 : ℤ) ∧
      (r + 1) * ((7 : ℤ) + r + 2 * r * s) ≤ ((7 : ℤ) + r) * (s + 1) ^ 2 ∧
      (s + 1) * ((7 : ℤ) + s + 2 * r * s) ≤ ((7 : ℤ) + s) * (r + 1) ^ 2 :=
  isMooreGraphGirthFive_hoffmanSingletonGraph.right.left.scott_krein_bounds
    (by decide) (by decide) (by decide) (d := 5) (by decide)

example : IsStronglyRegular (paleySRGGraph (ZMod 5) card_zmod5_mod4) 5 2 0 1 := by
  have hP5 := isStronglyRegular_paleySRGGraph (ZMod 5) card_zmod5_mod4
  rwa [ZMod.card 5] at hP5

end CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.MooreAndPaleyBoundaries
