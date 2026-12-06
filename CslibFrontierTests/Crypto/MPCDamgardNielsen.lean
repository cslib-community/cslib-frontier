/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.DamgardNielsen
public import Mathlib.Algebra.Field.ZMod

/-!
# Concrete Tests for Damgård–Nielsen Double-Sharing and 1-Round Multiplication

Non-vacuous concrete witnesses over `ZMod 7` (`n = 3, t = 1`), plus an explicit mismatched
double-sharing corruption boundary witness (`3 ≠ 6` in `ZMod 7`).
-/

public section

namespace CslibFrontierTests.Crypto.DamgardNielsen

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.DamgardNielsen
open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.SecretSharing.Shamir

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Concrete `ZMod 7` (`n = 3, t = 1`) non-vacuity witnesses -/

/-- Canonical 3-party degree-1 Shamir parameters over `ZMod 7`. -/
def params3 : Params (ZMod 7) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 7)
  point_injective := by decide
  point_nonzero := by decide

theorem h2t3 : 2 * params3.threshold < 3 := by decide
theorem h2t1_3 : 2 * params3.threshold + 1 = 3 := by decide

/-- Explicit dealt `(1, 2)` double-sharing of secret `5 : ZMod 7`. -/
noncomputable def ds3 : DealtDoubleShare params3 ((Fintype.card_fin 3).symm ▸ h2t3) where
  secret := 5
  randT := ![3]
  rand2T := ![2, 4]

example : Shamir.Polynomial.reconstruct params3.point (degTShares ds3.deal) = 5 :=
  ds3.reconstruct_degT_deal

example : Shamir.Polynomial.reconstruct params3.point (deg2TShares ds3.deal) = 5 :=
  ds3.reconstruct_deg2T_deal

example :
    PerfectSemiHonestPrivate (dn07MulProtocol params3) (doubleShareWorld params3 h2t3)
      (dn07MulFunctionality params3) (dn07MulSim params3 h2t3) :=
  perfectSemiHonestPrivate_dn07Mul params3 h2t3 h2t1_3

/-! ### 2. Negative mismatched double-sharing corruption witness -/

/-- Degree-1 randomness vectors for `ZMod 7` multiplication `4 * 5 = 6`. -/
noncomputable def rA3 : Randomness params3 := ![2]
/-- Second input degree-1 randomness vector for `ZMod 7` multiplication `4 * 5 = 6`. -/
noncomputable def rB3 : Randomness params3 := ![6]

/-- Concrete failure when a corrupted double-sharing mismatches its secrets (`rT = 5 ≠ 1 = r2T`):
DN07 multiplication reconstructs `a * b + (5 - 1) = 6 + 4 = 3 ≠ 6` in `ZMod 7`. -/
example :
    let rT : Randomness params3 := ![3]
    let r2T : Randomness (doubleParams params3 ((Fintype.card_fin 3).symm ▸ h2t3)) := ![2, 4]
    let badDS (i : Fin 3) : DoubleShare (ZMod 7) :=
      ⟨Shamir.share params3 rT 5 i,
       Shamir.share (doubleParams params3 ((Fintype.card_fin 3).symm ▸ h2t3)) r2T 1 i⟩
    let xy (i : Fin 3) : ZMod 7 × ZMod 7 :=
      (Shamir.share params3 rA3 4 i, Shamir.share params3 rB3 5 i)
    let msgs : Fin 3 → ZMod 7 := fun j => dn07MulStep (xy j) (badDS j).deg2T
    let out : Fin 3 → ZMod 7 := fun i => dn07MulFinish params3 msgs (badDS i).degT
    Shamir.Polynomial.reconstruct params3.point out = (3 : ZMod 7) ∧
      Shamir.Polynomial.reconstruct params3.point out ≠ (4 * 5 : ZMod 7) := by
  intro rT r2T badDS xy msgs out
  have hmul : ∀ j : Fin 3, (xy j).fst * (xy j).snd =
      Shamir.share (doubleParams params3 ((Fintype.card_fin 3).symm ▸ h2t3))
        (Shamir.mulTailCoeffs 4 rA3 5 rB3) (4 * 5 : ZMod 7) j := fun j =>
    (Shamir.eval_sharingPolynomial_mul params3 rA3 rB3 4 5 j).symm
  have hmsgs : msgs = fun j =>
      Shamir.share (doubleParams params3 ((Fintype.card_fin 3).symm ▸ h2t3))
        (Shamir.mulTailCoeffs 4 rA3 5 rB3 - r2T) ((4 * 5 : ZMod 7) - 1) j := by
    ext j
    simp only [msgs, dn07MulStep, badDS, hmul j]
    exact (Shamir.share_sub (doubleParams params3 ((Fintype.card_fin 3).symm ▸ h2t3))
      (Shamir.mulTailCoeffs 4 rA3 5 rB3) r2T (4 * 5 : ZMod 7) 1 j).symm
  have hrecMsgs : Shamir.Polynomial.reconstruct params3.point msgs = (4 * 5 : ZMod 7) - 1 := by
    rw [hmsgs]
    exact Shamir.Polynomial.reconstruct_share_eq_secret
      (doubleParams params3 ((Fintype.card_fin 3).symm ▸ h2t3)) _ _
  have hout : out = fun i =>
      Shamir.share params3 rT (((4 * 5 : ZMod 7) - 1) + 5) i := by
    ext i
    dsimp only [out, dn07MulFinish, badDS]
    rw [hrecMsgs, add_comm, ← Shamir.share_add_const, add_comm 5]
  rw [hout, Shamir.Polynomial.reconstruct_share_eq_secret]
  constructor <;> decide

end CslibFrontierTests.Crypto.DamgardNielsen
