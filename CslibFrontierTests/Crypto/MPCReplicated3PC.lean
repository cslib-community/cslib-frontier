/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.Replicated3PC
public import Mathlib.Data.ZMod.Basic

/-!
# Concrete Tests for 3-Party 1-Private Replicated Secret Sharing and 1-Round Multiplication

Concrete `decide` evaluations over the prime field `ZMod 7` and the composite zero-divisor ring
`ZMod 8` (`6 * 4 = 0 : ZMod 8`), together with a concrete `evalWith` execution check and one
non-vacuity instantiation of `perfectSemiHonestPrivateLeWithSetup_rss3Mul` over `ZMod 8`.
-/

public section

namespace CslibFrontierTests.Crypto.MPCReplicated3PC

open Cslib Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Replicated3PC

/-- Concrete `RSS3Share (ZMod 7)` of secret `3 + 5 + 4 = 5 : ZMod 7`. -/
def shareA7 : RSS3Share (ZMod 7) := ![3, 5, 4]

/-- Concrete `RSS3Share (ZMod 7)` of secret `2 + 6 + 3 = 4 : ZMod 7`. -/
def shareB7 : RSS3Share (ZMod 7) := ![2, 6, 3]

/-- Concrete zero-sharing `α7 : Fin 3 → ZMod 7` with `4 + 1 + 2 = 0 : ZMod 7`. -/
def zero7 : Fin 3 → ZMod 7 := ![4, 1, 2]

/-- Concrete `RSS3Share (ZMod 8)` of secret `5 + 6 + 3 = 6 : ZMod 8` (a zero-divisor in
`ZMod 8`, since `6 * 4 = 0`). -/
def shareA8 : RSS3Share (ZMod 8) := ![5, 6, 3]

/-- Concrete `RSS3Share (ZMod 8)` of secret `3 + 7 + 2 = 4 : ZMod 8` (another zero-divisor in
`ZMod 8`, with product `6 * 4 = 0 : ZMod 8`). -/
def shareB8 : RSS3Share (ZMod 8) := ![3, 7, 2]

/-- Concrete `RSS3Share (ZMod 8)` of secret `5 + 1 + 1 = 7 : ZMod 8` (product
`6 * 7 = 2 : ZMod 8`). -/
def shareC8 : RSS3Share (ZMod 8) := ![5, 1, 1]

/-- Concrete zero-sharing `α8 : Fin 3 → ZMod 8` with `3 + 7 + 6 = 0 : ZMod 8`. -/
def zero8 : Fin 3 → ZMod 8 := ![3, 7, 6]

example : reconstruct shareA7 = (5 : ZMod 7) := by decide

example : reconstruct shareB7 = (4 : ZMod 7) := by decide

example : zero7 0 + zero7 1 + zero7 2 = (0 : ZMod 7) := by decide

example : reconstruct shareA8 = (6 : ZMod 8) := by decide

example : reconstruct shareB8 = (4 : ZMod 8) := by decide

example : reconstruct shareC8 = (7 : ZMod 8) := by decide

example : zero8 0 + zero8 1 + zero8 2 = (0 : ZMod 8) := by decide

example : reconstruct (shareA8 + shareB8) = (2 : ZMod 8) := by decide

example : reconstruct ((3 : ZMod 8) • shareA8) = (2 : ZMod 8) := by decide

example : reconstruct (addConst shareA8 (5 : ZMod 8)) = (3 : ZMod 8) := by decide

example :
    reconstructTwo 1 2 (partyHold shareA8 1) (partyHold shareA8 2) = (6 : ZMod 8) := by decide

example :
    reconstructTwo 0 2 (partyHold shareA8 0) (partyHold shareA8 2) = (6 : ZMod 8) := by decide

example : reconstruct (rss3MulLocal shareA7 shareB7 zero7) = (6 : ZMod 7) := by decide

example : reconstruct (rss3MulLocal shareA8 shareB8 zero8) = (0 : ZMod 8) := by decide

example : reconstruct (rss3MulLocal shareA8 shareC8 zero8) = (2 : ZMod 8) := by decide

/-- End-to-end execution of `rss3MulProtocol (ZMod 8)` on `(shareA8, shareC8, zero8)`: the
supported output tuple reconstructs `6 * 7 = 2 : ZMod 8` and matches each party's held pair. -/
example :
    ∃ res ∈ ((rss3MulProtocol (ZMod 8)).evalWith noOracleWorld
        (fun i => ⟨partyHold shareA8 i, partyHold shareC8 i, zero8 i⟩)).support,
      res.snd = (fun i => partyHold (rss3MulLocal shareA8 shareC8 zero8) i) ∧
        reconstruct (rss3MulLocal shareA8 shareC8 zero8) = (2 : ZMod 8) := by
  obtain ⟨res, hres⟩ :=
    PMF.support_nonempty ((rss3MulProtocol (ZMod 8)).evalWith noOracleWorld
      (fun i => ⟨partyHold shareA8 i, partyHold shareC8 i, zero8 i⟩))
  refine ⟨res, hres, ?_⟩
  have hout := output_rss3MulProtocol (by decide) hres
  refine ⟨hout.left, ?_⟩
  rw [hout.right]
  decide

/-- Non-vacuity instantiation of exact 1-private semi-honest simulation over composite ring
`ZMod 8` on singleton coalition `{1}`. -/
example :
    let I : Finset (Fin 3) := {1}
    ProbComp.eval
        (idealJoint (rss3MulFunctionality (ZMod 8)) I (rss3MulSetupSim (ZMod 8) I)
          (fun i => ⟨partyHold shareA8 i, partyHold shareC8 i⟩)) =
      (ProbComp.eval (rss3ZeroSetup (ZMod 8) (shareA8, shareC8))).bind
        ((rss3MulProtocol (ZMod 8)).realJoint noOracleWorld I) :=
  perfectSemiHonestPrivateLeWithSetup_rss3Mul (ZMod 8) {1} (by decide) shareA8 shareC8

end CslibFrontierTests.Crypto.MPCReplicated3PC
