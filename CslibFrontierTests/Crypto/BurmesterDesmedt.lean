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

Exercises `Cslib.Crypto.Protocols.BurmesterDesmedt` over `ZMod 7` for `n = 2, 3, 4` and over
`ZMod 11` for `n = 5`: exhaustive multi-party key agreement and the concrete `n = 2` and `n = 3`
keys, non-vacuity of the hypotheses of `map_groupKey_update_uniform` (`n = 2`, where both
neighbors coincide, and `n = 4`), and negative boundaries (`n = 4` neighbor-sum cancellation
`r 1 + r 3 = 0`, a corrupted round-2 broadcast breaking agreement, and degenerate `g = 0`).
-/

public section

namespace CslibFrontierTests.Crypto.BurmesterDesmedt

open Cslib.Crypto.Protocols.BurmesterDesmedt
open Cslib.Probability

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Nonzero generator in `ZMod 7`. -/
private def g7 : ZMod 7 := 2

/-- Nonzero generator in `ZMod 11`. -/
private def g11 : ZMod 11 := 3

/-- Two-party secret shares over `ZMod 7`. -/
private def r2Mod7 : ZMod 2 → ZMod 7 := ![3, 5]

/-- Three-party secret shares over `ZMod 7`. -/
private def r3Mod7 : ZMod 3 → ZMod 7 := ![1, 4, 6]

/-- Four-party secret shares over `ZMod 7`. -/
private def r4Mod7 : ZMod 4 → ZMod 7 := ![2, 5, 1, 3]

/-- Five-party secret shares over `ZMod 11`. -/
private def r5Mod11 : ZMod 5 → ZMod 11 := ![1, 3, 7, 2, 9]

/-- Even-ring (`n = 4`) cancellation shares over `ZMod 7` satisfying `r 1 + r 3 = 0`. -/
private def r4CancelMod7 : ZMod 4 → ZMod 7 := ![4, 2, 6, 5]

/-- Modified cancellation shares replacing `r 2` with `1`. -/
private def r4CancelAltMod7 : ZMod 4 → ZMod 7 := Function.update r4CancelMod7 2 1

/-- Corrupted round-2 broadcast table for `r4Mod7` shifting `X 1` by `1`. -/
private def badX4Mod7 : ZMod 4 → ZMod 7 :=
  Function.update (round2OfPub r4Mod7 (round1Pub g7 r4Mod7)) 1
    (round2OfPub r4Mod7 (round1Pub g7 r4Mod7) 1 + 1)

/-- Executable `decide` checks over `ZMod 7` and `ZMod 11` for `n = 2, 3, 4, 5`: exhaustive
agreement across all parties on `groupKey`, and the concrete `n = 2` and `n = 3` keys. -/
example :
    (∀ i : ZMod 2,
        deriveKey r2Mod7 (round1Pub g7 r2Mod7) (round2OfPub r2Mod7 (round1Pub g7 r2Mod7)) i =
          groupKey g7 r2Mod7) ∧
      groupKey g7 r2Mod7 = (2 * (3 * 5)) • g7 ∧
      (∀ i : ZMod 3,
        deriveKey r3Mod7 (round1Pub g7 r3Mod7) (round2OfPub r3Mod7 (round1Pub g7 r3Mod7)) i =
          groupKey g7 r3Mod7) ∧
      groupKey g7 r3Mod7 = (1 * 4 + 4 * 6 + 6 * 1) • g7 ∧
      (∀ i : ZMod 4,
        deriveKey r4Mod7 (round1Pub g7 r4Mod7) (round2OfPub r4Mod7 (round1Pub g7 r4Mod7)) i =
          groupKey g7 r4Mod7) ∧
      (∀ i : ZMod 5,
        deriveKey r5Mod11 (round1Pub g11 r5Mod11) (round2OfPub r5Mod11 (round1Pub g11 r5Mod11))
          i = groupKey g11 r5Mod11) := by
  decide

/-- The hypotheses of `map_groupKey_update_uniform` hold for `n = 2` (party `0`, where both
neighbors are party `1`) and for `n = 4` (party `2`) over `ZMod 7`. -/
example :
    groupKeyUpdateDist g7 r2Mod7 0 = PMF.uniformOfFintype (ZMod 7) ∧
      groupKeyUpdateDist g7 r4Mod7 2 = PMF.uniformOfFintype (ZMod 7) :=
  ⟨map_groupKey_update_uniform (ZMod.card 7) (by decide) (by decide) r2Mod7 0 (by decide),
    map_groupKey_update_uniform (ZMod.card 7) (by decide) (by decide) r4Mod7 2 (by decide)⟩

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

end CslibFrontierTests.Crypto.BurmesterDesmedt
