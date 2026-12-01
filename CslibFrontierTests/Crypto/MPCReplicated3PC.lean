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

Non-vacuous concrete evaluations and end-to-end protocol instantiations exercising
`CslibFrontier.Crypto.Protocols.MPC.Replicated3PC` over BOTH:
- the prime field `ZMod 7`, and
- the non-field composite ring `ZMod 8` (which has zero-divisors `2 * 4 = 0 : ZMod 8` so Shamir
  Lagrange interpolation fails, whereas 3-party replicated secret sharing and 1-round
  multiplication operate identically over any `CommRing R`).

1. **Concrete shares, linearity, and 2-of-3 reconstruction (`ZMod 7` and `ZMod 8`):**
   additive/scalar/constant-addition homomorphisms and explicit reconstruction from any two
   parties' held pairs `{0, 1}`, `{1, 2}`, and `{0, 2}`.
2. **Exact 1-privacy & correlated zero-sharing (`ZMod 7` and `ZMod 8`):**
   marginal uniformity of `partyHold x i` under `rss3ShareDist s` and cyclic pair uniformity of
   `zeroShare3Dist`.
3. **1-round 3PC multiplication correctness & 1-private simulation (`ZMod 7` and `ZMod 8`):**
   master ring multiplication identity `reconstruct_rss3MulLocal`, end-to-end execution of
   `rss3MulProtocol`, conditional message uniformity `eval_rss3MulCondView_eq_sim`, and exact
   joint view-and-output simulation `perfectSemiHonestPrivateLeWithSetup_rss3Mul` for singleton
   coalitions `{0}`, `{1}`, `{2}` and empty coalition `∅`.
-/

public section

namespace CslibFrontierTests.Crypto.MPCReplicated3PC

open Cslib Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Replicated3PC

/-! ### 1. Concrete shares, linearity, and 2-of-3 reconstruction over `ZMod 7` and `ZMod 8` -/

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

/-- Zero-divisor witness in `ZMod 8`: `6 ≠ 0` and `4 ≠ 0` yet `6 * 4 = 0`. -/
example : (6 : ZMod 8) ≠ 0 ∧ (4 : ZMod 8) ≠ 0 ∧ (6 : ZMod 8) * 4 = 0 := by decide

/-- Linearity of `reconstruct` over `ZMod 8`. -/
example : reconstruct (shareA8 + shareB8) = (2 : ZMod 8) := by
  rw [reconstruct_add]
  decide

example : reconstruct ((3 : ZMod 8) • shareA8) = (2 : ZMod 8) := by
  rw [reconstruct_smul]
  decide

example : reconstruct (addConst shareA8 (5 : ZMod 8)) = (3 : ZMod 8) := by
  rw [reconstruct_addConst]
  decide

/-- 2-of-3 reconstruction over `ZMod 7` from pairs `{0, 1}` and `{2, 0}`. -/
example :
    reconstructTwo 0 1 (partyHold shareA7 0) (partyHold shareA7 1) = (5 : ZMod 7) :=
  reconstructTwo_partyHold shareA7 (by decide)

example :
    reconstructTwo 2 0 (partyHold shareA7 2) (partyHold shareA7 0) = (5 : ZMod 7) :=
  reconstructTwo_partyHold shareA7 (by decide)

/-- 2-of-3 reconstruction over composite ring `ZMod 8` from `{1, 2}` and `{0, 2}`. -/
example :
    reconstructTwo 1 2 (partyHold shareA8 1) (partyHold shareA8 2) = (6 : ZMod 8) :=
  reconstructTwo_partyHold shareA8 (by decide)

example :
    reconstructTwo 0 2 (partyHold shareA8 0) (partyHold shareA8 2) = (6 : ZMod 8) :=
  reconstructTwo_partyHold shareA8 (by decide)

/-! ### 2. Exact 1-privacy and correlated zero-sharing over `ZMod 7` and `ZMod 8` -/

example (s : ZMod 7) (i : Fin 3) :
    (ProbComp.eval (rss3ShareDist s)).map (fun x => partyHold x i) =
      PMF.uniformOfFintype (ZMod 7 × ZMod 7) :=
  eval_partyHold_rss3ShareDist s i

example (s : ZMod 8) (i : Fin 3) :
    (ProbComp.eval (rss3ShareDist s)).map (fun x => partyHold x i) =
      PMF.uniformOfFintype (ZMod 8 × ZMod 8) :=
  eval_partyHold_rss3ShareDist s i

example (i : Fin 3) :
    (ProbComp.eval (zeroShare3Dist (ZMod 8))).map (fun α => (α i, α (i + 1))) =
      PMF.uniformOfFintype (ZMod 8 × ZMod 8) :=
  eval_pair_zeroShare3Dist i

/-! ### 3. 1-round 3PC multiplication correctness & 1-private simulation -/

/-- Master multiplication identity over `ZMod 7`: `5 * 4 = 6 : ZMod 7`. -/
example : reconstruct (rss3MulLocal shareA7 shareB7 zero7) = (6 : ZMod 7) := by
  rw [reconstruct_rss3MulLocal (by decide)]
  decide

/-- Master multiplication identity over composite ring `ZMod 8` for zero-divisors:
`6 * 4 = 0 : ZMod 8`. -/
example : reconstruct (rss3MulLocal shareA8 shareB8 zero8) = (0 : ZMod 8) := by
  rw [reconstruct_rss3MulLocal (by decide)]
  decide

/-- Master multiplication identity over composite ring `ZMod 8`: `6 * 7 = 2 : ZMod 8`. -/
example : reconstruct (rss3MulLocal shareA8 shareC8 zero8) = (2 : ZMod 8) := by
  rw [reconstruct_rss3MulLocal (by decide)]
  decide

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

/-- Conditional incoming-message uniformity and simulation for party `1` over `ZMod 8`. -/
example (α₁ : ZMod 8) :
    ((PMF.uniformOfFintype (ZMod 8)).map fun α₂ =>
        let z := rss3MulLocal shareA8 shareC8 (zeroShareFromTwo 1 α₁ α₂)
        (z 2, z)) =
      ((PMF.uniformOfFintype (ZMod 8)).map fun z₂ =>
        let z₁ := rss3MulLocalOfHold (partyHold shareA8 1) (partyHold shareC8 1) α₁
        (z₂, mkRSS3ShareFromTwo 1 (reconstruct shareA8 * reconstruct shareC8) z₁ z₂)) :=
  eval_rss3MulCondView_eq_sim shareA8 shareC8 1 α₁

/-- Exact 1-private joint view-and-output simulation over `ZMod 7` on coalition `{0}`. -/
example :
    let I : Finset (Fin 3) := {0}
    ProbComp.eval
        (idealJoint (rss3MulFunctionality (ZMod 7)) I (rss3MulSetupSim (ZMod 7) I)
          (fun i => ⟨partyHold shareA7 i, partyHold shareB7 i⟩)) =
      (ProbComp.eval (rss3ZeroSetup (ZMod 7) (shareA7, shareB7))).bind
        ((rss3MulProtocol (ZMod 7)).realJoint noOracleWorld I) :=
  perfectSemiHonestPrivateLeWithSetup_rss3Mul (ZMod 7) {0} (by decide) shareA7 shareB7

/-- Exact 1-private joint view-and-output simulation over composite ring `ZMod 8` on singleton
coalitions `{0}`, `{1}`, `{2}` and empty coalition `∅`. -/
example :
    let I : Finset (Fin 3) := {1}
    ProbComp.eval
        (idealJoint (rss3MulFunctionality (ZMod 8)) I (rss3MulSetupSim (ZMod 8) I)
          (fun i => ⟨partyHold shareA8 i, partyHold shareC8 i⟩)) =
      (ProbComp.eval (rss3ZeroSetup (ZMod 8) (shareA8, shareC8))).bind
        ((rss3MulProtocol (ZMod 8)).realJoint noOracleWorld I) :=
  perfectSemiHonestPrivateLeWithSetup_rss3Mul (ZMod 8) {1} (by decide) shareA8 shareC8

example :
    let I : Finset (Fin 3) := {2}
    ProbComp.eval
        (idealJoint (rss3MulFunctionality (ZMod 8)) I (rss3MulSetupSim (ZMod 8) I)
          (fun i => ⟨partyHold shareA8 i, partyHold shareC8 i⟩)) =
      (ProbComp.eval (rss3ZeroSetup (ZMod 8) (shareA8, shareC8))).bind
        ((rss3MulProtocol (ZMod 8)).realJoint noOracleWorld I) :=
  perfectSemiHonestPrivateLeWithSetup_rss3Mul (ZMod 8) {2} (by decide) shareA8 shareC8

example :
    let I : Finset (Fin 3) := ∅
    ProbComp.eval
        (idealJoint (rss3MulFunctionality (ZMod 8)) I (rss3MulSetupSim (ZMod 8) I)
          (fun i => ⟨partyHold shareA8 i, partyHold shareC8 i⟩)) =
      (ProbComp.eval (rss3ZeroSetup (ZMod 8) (shareA8, shareC8))).bind
        ((rss3MulProtocol (ZMod 8)).realJoint noOracleWorld I) :=
  perfectSemiHonestPrivateLeWithSetup_rss3Mul (ZMod 8) ∅ (by decide) shareA8 shareC8

end CslibFrontierTests.Crypto.MPCReplicated3PC
