/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.BurmesterDesmedt
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Burmester–Desmedt group key agreement

Exercises `Cslib.Crypto.Protocols.BurmesterDesmedt` over `ZMod 7` and `ZMod 11` for
`n = 2, 3, 4, 5`: exhaustive multi-party key agreement, `round2OfPub` consistency, `n = 2` and
`n = 3` formulas, exact single-participant `PMF` uniformity (`(7 : ℝ≥0∞)⁻¹` and `(11 : ℝ≥0∞)⁻¹`),
and negative boundaries (`n = 4` neighbor-sum cancellation `r 1 + r 3 = 0`, corrupted round-2
broadcast breaking agreement, and degenerate `g = 0`).
-/

public section

namespace CslibFrontierTests.Crypto.BurmesterDesmedt

open Cslib.Crypto.Protocols.BurmesterDesmedt
open Cslib.Probability
open scoped ENNReal

/-- Proof that `7` is prime. -/
theorem prime7 : Nat.Prime 7 := by norm_num

/-- Proof that `11` is prime. -/
theorem prime11 : Nat.Prime 11 := by norm_num

/-- Nonzero generator in `ZMod 7`. -/
@[expose] def g7 : ZMod 7 := 2

/-- Nonzero generator in `ZMod 11`. -/
@[expose] def g11 : ZMod 11 := 3

/-- Two-party secret shares over `ZMod 7`. -/
@[expose] def r2Mod7 : ZMod 2 → ZMod 7 := ![3, 5]

/-- Three-party secret shares over `ZMod 7`. -/
@[expose] def r3Mod7 : ZMod 3 → ZMod 7 := ![1, 4, 6]

/-- Four-party secret shares over `ZMod 7`. -/
@[expose] def r4Mod7 : ZMod 4 → ZMod 7 := ![2, 5, 1, 3]

/-- Five-party secret shares over `ZMod 11`. -/
@[expose] def r5Mod11 : ZMod 5 → ZMod 11 := ![1, 3, 7, 2, 9]

/-- Even-ring (`n = 4`) cancellation shares over `ZMod 7` satisfying `r 1 + r 3 = 0`. -/
@[expose] def r4CancelMod7 : ZMod 4 → ZMod 7 := ![4, 2, 6, 5]

/-- Modified cancellation shares replacing `r 2` with `1`. -/
@[expose] def r4CancelAltMod7 : ZMod 4 → ZMod 7 := Function.update r4CancelMod7 2 1

/-- Corrupted round-2 broadcast table for `r4Mod7` shifting `X 1` by `1`. -/
@[expose] def badX4Mod7 : ZMod 4 → ZMod 7 :=
  Function.update (round2Broadcast g7 r4Mod7) 1 (round2Broadcast g7 r4Mod7 1 + 1)

/-- Executable `decide` checks over `ZMod 7` and `ZMod 11` for `n = 2, 3, 4, 5`: round-2
consistency and exhaustive agreement across all parties on `groupKey`. -/
example :
    (∀ i : ZMod 2,
        round2OfPub r2Mod7 (round1Pub g7 r2Mod7) i = round2Broadcast g7 r2Mod7 i ∧
        deriveKey r2Mod7 (round1Pub g7 r2Mod7) (round2Broadcast g7 r2Mod7) i =
          groupKey g7 r2Mod7) ∧
      groupKey g7 r2Mod7 = (2 * (3 * 5)) • g7 ∧
      (∀ i : ZMod 3,
        round2OfPub r3Mod7 (round1Pub g7 r3Mod7) i = round2Broadcast g7 r3Mod7 i ∧
        deriveKey r3Mod7 (round1Pub g7 r3Mod7) (round2Broadcast g7 r3Mod7) i =
          groupKey g7 r3Mod7) ∧
      groupKey g7 r3Mod7 = (1 * 4 + 4 * 6 + 6 * 1) • g7 ∧
      (∀ i : ZMod 4,
        round2OfPub r4Mod7 (round1Pub g7 r4Mod7) i = round2Broadcast g7 r4Mod7 i ∧
        deriveKey r4Mod7 (round1Pub g7 r4Mod7) (round2Broadcast g7 r4Mod7) i =
          groupKey g7 r4Mod7) ∧
      (∀ i : ZMod 5,
        round2OfPub r5Mod11 (round1Pub g11 r5Mod11) i = round2Broadcast g11 r5Mod11 i ∧
        deriveKey r5Mod11 (round1Pub g11 r5Mod11) (round2Broadcast g11 r5Mod11) i =
          groupKey g11 r5Mod11) := by
  decide

section ProbabilisticTests

local instance : Fact (Nat.Prime 7) := ⟨prime7⟩
local instance : Fact (Nat.Prime 11) := ⟨prime11⟩

/-- Exact `PMF` key uniformity over `ZMod 7` (`n = 2` and `n = 4`) and `ZMod 11` (`n = 5`). -/
theorem groupKey_pmf_uniform_witnesses :
    groupKeyUpdateDist g7 r2Mod7 0 = PMF.uniformOfFintype (ZMod 7) ∧
      groupKeyUpdateDist g7 r2Mod7 0 2 = (7 : ℝ≥0∞)⁻¹ ∧
      groupKeyUpdateDist g7 r4Mod7 2 = PMF.uniformOfFintype (ZMod 7) ∧
      groupKeyUpdateDist g7 r4Mod7 2 4 = (7 : ℝ≥0∞)⁻¹ ∧
      groupKeyUpdateDist g11 r5Mod11 1 = PMF.uniformOfFintype (ZMod 11) ∧
      groupKeyUpdateDist g11 r5Mod11 1 6 = (11 : ℝ≥0∞)⁻¹ := by
  have hg7 : g7 ≠ 0 := by decide
  have hg11 : g11 ≠ 0 := by decide
  have hr2 : r2Mod7 (0 - 1) + r2Mod7 (0 + 1) ≠ 0 := by decide
  have hr4 : r4Mod7 (2 - 1) + r4Mod7 (2 + 1) ≠ 0 := by decide
  have hr5 : r5Mod11 (1 - 1) + r5Mod11 (1 + 1) ≠ 0 := by decide
  have hu2 : groupKeyUpdateDist g7 r2Mod7 0 = PMF.uniformOfFintype (ZMod 7) :=
    map_groupKey_update_uniform (ZMod.card 7) hg7 (by decide) r2Mod7 0 hr2
  have hu4 : groupKeyUpdateDist g7 r4Mod7 2 = PMF.uniformOfFintype (ZMod 7) :=
    map_groupKey_update_uniform (ZMod.card 7) hg7 (by decide) r4Mod7 2 hr4
  have hu5 : groupKeyUpdateDist g11 r5Mod11 1 = PMF.uniformOfFintype (ZMod 11) :=
    map_groupKey_update_uniform (ZMod.card 11) hg11 (by decide) r5Mod11 1 hr5
  refine ⟨hu2, ?_, hu4, ?_, hu5, ?_⟩
  · rw [hu2, PMF.uniformOfFintype_apply, ZMod.card]
    norm_num
  · rw [hu4, PMF.uniformOfFintype_apply, ZMod.card]
    norm_num
  · rw [hu5, PMF.uniformOfFintype_apply, ZMod.card]
    norm_num

end ProbabilisticTests

/-- Negative boundaries over `ZMod 7`: even-ring (`n = 4`) neighbor-sum cancellation making
`groupKey` independent of `r 2`, round-2 broadcast corruption at `X 1` breaking agreement between
parties `0` and `1`, and `g = 0` generator collapse. -/
example :
    r4CancelMod7 1 + r4CancelMod7 3 = 0 ∧
      r4CancelMod7 2 ≠ r4CancelAltMod7 2 ∧
      (∀ s : ZMod 7,
        groupKey g7 (Function.update r4CancelMod7 2 s) = groupKey g7 r4CancelMod7) ∧
      groupKey g7 r4CancelMod7 = groupKey g7 r4CancelAltMod7 ∧
      deriveKey r4Mod7 (round1Pub g7 r4Mod7) badX4Mod7 0 = groupKey g7 r4Mod7 + 3 ∧
      deriveKey r4Mod7 (round1Pub g7 r4Mod7) badX4Mod7 1 = groupKey g7 r4Mod7 ∧
      deriveKey r4Mod7 (round1Pub g7 r4Mod7) badX4Mod7 0 ≠
        deriveKey r4Mod7 (round1Pub g7 r4Mod7) badX4Mod7 1 ∧
      groupKey (0 : ZMod 7) r4Mod7 = 0 := by
  decide

/-- Theorem-level check of `deriveKey_update_succ_ne`, `groupKey_update_cancel`, `deriveKey_two`,
`deriveKey_three`, `deriveKey_honest_eq`, `round2OfPub_round1Pub`, and
`groupKey_zero_generator`. -/
theorem negative_boundaries_zmod7 :
    deriveKey r4Mod7 (round1Pub g7 r4Mod7) badX4Mod7 0 ≠
        deriveKey r4Mod7 (round1Pub g7 r4Mod7) badX4Mod7 1 ∧
      groupKey g7 (Function.update r4CancelMod7 2 1) =
        groupKey g7 (Function.update r4CancelMod7 2 0) ∧
      deriveKey r2Mod7 (round1Pub g7 r2Mod7) (round2Broadcast g7 r2Mod7) 1 =
        (2 * (r2Mod7 0 * r2Mod7 1)) • g7 ∧
      deriveKey r3Mod7 (round1Pub g7 r3Mod7) (round2Broadcast g7 r3Mod7) 2 =
        (r3Mod7 0 * r3Mod7 1 + r3Mod7 1 * r3Mod7 2 + r3Mod7 2 * r3Mod7 0) • g7 ∧
      deriveKey r5Mod11 (round1Pub g11 r5Mod11) (round2Broadcast g11 r5Mod11) 1 =
        deriveKey r5Mod11 (round1Pub g11 r5Mod11) (round2Broadcast g11 r5Mod11) 4 ∧
      round2OfPub r4Mod7 (round1Pub g7 r4Mod7) 2 = round2Broadcast g7 r4Mod7 2 ∧
      groupKey (0 : ZMod 7) r4Mod7 = 0 := by
  have hδ : ((4 - 1 : ℕ) : ZMod 7) • (1 : ZMod 7) ≠ 0 := by decide
  have hc : r4CancelMod7 (2 - 1) + r4CancelMod7 (2 + 1) = 0 := by decide
  exact ⟨deriveKey_update_succ_ne g7 r4Mod7 0 hδ,
    groupKey_update_cancel (by decide) g7 r4CancelMod7 2 hc 1,
    deriveKey_two g7 r2Mod7 1, deriveKey_three g7 r3Mod7 2,
    deriveKey_honest_eq g11 r5Mod11 1 4,
    round2OfPub_round1Pub g7 r4Mod7 2, groupKey_zero_generator r4Mod7⟩

end CslibFrontierTests.Crypto.BurmesterDesmedt
