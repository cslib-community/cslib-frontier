/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.ICSignature
import CslibFrontier.Crypto.Protocols.MPC.InputConsistency
import CslibFrontier.Crypto.Protocols.MPC.Sacrifice
import Mathlib.Tactic.NormNum

/-!
# Tests for Beaver triple sacrificing, IC signatures, and two-party input consistency

Concrete evaluations, boundary checks, and negative witnesses for:
1. `CslibFrontier.Crypto.Protocols.MPC.Sacrifice` over `ZMod 7`: unique accepting challenges for
   corrupted triples (`t = 0` against a valid auxiliary triple vs `t = 3` against a corrupted one,
   batch `k = 2`), and 3-party SPDZ `AuthShare` lifting (`authSacrificeTau`) with nonzero
   `delta = 2` preserving `Valid 5` and reconstructing `secret = 0`.
2. `CslibFrontier.Crypto.Protocols.MPC.ICSignature` (absorbed from `MPCICSignature`): `ZMod 7`
   verification and unit-key forgery dichotomy (`1 / 6` vs `0` in `icForgeUnitsGame`), and
   `ZMod 17` dishonest-dealer check (`dealerCheckAccept` at `d = 15` vs `d = 1`; caught with
   probability `16 / 17` in `dealerCheckGame`).
3. `CslibFrontier.Crypto.Protocols.MPC.InputConsistency` (absorbed from `MPCInputConsistency`):
   `δ = 0` vs `δ = 1` shift attack in `ZMod 5`, characteristic-2 collapse in `ZMod 2`, two-party
   SPDZ MAC tampering detection vs valid shift repair (`mkAuthShare2` / `tamperParty`), and
   `LinearCombAuthVec2 (ZMod 5) 3` validity and `tamper1` rejection.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCSacrifice

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Beaver
open Cslib.Crypto.Protocols.MPC.ICSignature Cslib.Crypto.Protocols.MPC.InputConsistency
open Cslib.Crypto.Protocols.MPC.SPDZ Cslib.Crypto.Protocols.MPC.Sacrifice
open scoped ENNReal NNReal

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-! ### 1. Beaver triple sacrificing and 3-party SPDZ lifting over `ZMod 7` -/

example :
    (Finset.univ.filter fun t : ZMod 7 => tau t 3 5 2 2 4 1 = 0) = {0} ∧
    (Finset.univ.filter fun t : ZMod 7 => tau t 3 5 2 2 4 4 = 0) = {3} ∧
    (Finset.univ.filter fun t : Fin 2 → ZMod 7 =>
      ∀ j : Fin 2, tau (t j) 3 5 2 (![2, 2] j) (![4, 4] j) (![1, 4] j) = 0).card = 1 := by
  decide

private def authCandA : AuthShare 7 3 := ⟨0, ![1, 1, 1], ![2, 3, 3]⟩
private def authCandB : AuthShare 7 3 := ⟨0, ![2, 2, 1], ![1, 2, 1]⟩
private def authCandC : AuthShare 7 3 := ⟨2, ![3, 3, 2], ![0, 0, 1]⟩
private def authSacF : AuthShare 7 3 := ⟨0, ![1, 1, 0], ![1, 1, 1]⟩
private def authSacG : AuthShare 7 3 := ⟨0, ![1, 2, 1], ![3, 2, 1]⟩
private def authSacH : AuthShare 7 3 := ⟨0, ![4, 2, 2], ![2, 2, 1]⟩

example :
    let t : ZMod 7 := 4
    let sRho := t • authCandA - authSacF
    let sSigma := authCandB - authSacG
    let sTau := authSacrificeTau t sRho.secret sSigma.secret authCandC authSacF authSacG authSacH
    sTau.Valid 5 ∧ sTau.secret = 0 :=
  ⟨valid_authSacrificeTau 4 _ _ (by decide) (by decide) (by decide) (by decide),
    by rw [secret_authSacrificeTau_eq]; decide⟩

/-! ### 2. Information-checking signatures (`ZMod 7` forgery and `ZMod 17` dealer check) -/

example :
    let sig : Signature 7 := ⟨3, 5⟩
    let chk : CheckVec 7 := ⟨2, 3 + 5 * 2⟩
    let forgedDiff : Signature 7 := ⟨1, 4⟩
    let forgedSame : Signature 7 := ⟨1, 5⟩
    chk.Verify sig ∧ (⟨5, 3 + 5 * 5⟩ : CheckVec 7).Verify forgedDiff ∧ ¬ chk.Verify forgedDiff ∧
      (ProbComp.eval (icForgeUnitsGame 7 sig forgedDiff)) true = (6 : ℝ≥0∞)⁻¹ ∧
      (ProbComp.eval (icForgeUnitsGame 7 sig forgedSame)) true = 0 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rw [eval_icForgeUnitsGame_eq (q := 7) (sig := ⟨3, 5⟩) (sig' := ⟨1, 4⟩) (by decide)]
    simp only [show ((4 : ZMod 7) = 5 ↔ False) by decide, ↓reduceIte]; norm_num
  · simpa only [↓reduceIte] using
      eval_icForgeUnitsGame_eq (q := 7) (sig := ⟨3, 5⟩) (sig' := ⟨1, 5⟩) (by decide)

example :
    let sig : Signature 17 := ⟨3, 5⟩
    let chkCheat : CheckVec 17 := ⟨4, 1⟩
    let aux : Signature 17 := ⟨2, 3⟩
    dealerCheckAccept sig aux chkCheat 4 15 = true ∧
      dealerCheckAccept sig aux chkCheat 4 1 = false ∧
      ((ProbComp.eval (dealerCheckGame 17 sig aux chkCheat 4)) false).toReal = 16 / 17 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [probability_dealerCheckGame_caught (q := 17) ⟨3, 5⟩ ⟨2, 3⟩ ⟨4, 1⟩ 4 (by decide)]; norm_num

/-! ### 3. Two-party input consistency: shift attack (`ZMod 5`), char-2 collapse, and MAC repair -/

example :
    let s0 : AdditiveShare2 (ZMod 5) := ⟨3, 2⟩
    let s1 : AdditiveShare2 (ZMod 5) := ⟨4, 2⟩
    evalShiftedBitCheck s0 0 = 0 ∧ evalShiftedBitCheck s1 0 = 0 ∧
      evalShiftedBitCheck s0 1 = 0 ∧ evalShiftedBitCheck s1 1 = 2 ∧
      evalShiftedBitCheck (⟨1, 1⟩ : AdditiveShare2 (ZMod 2)) 1 = 0 ∧
      evalShiftedBitCheck (⟨1, 0⟩ : AdditiveShare2 (ZMod 2)) 1 = 0 ∧
      ¬ ((mkAuthShare2 (q := 5) 3 1 2 1).tamperParty 1 1 2).Valid 3 ∧
      ((mkAuthShare2 (q := 5) 3 1 2 1).tamperParty 1 1 3).Valid 3 := by decide

example :
    let v : LinearCombAuthVec2 (ZMod 5) 3 := ⟨![⟨2, 4⟩, ⟨1, 2⟩, ⟨4, 3⟩], ⟨1, 2⟩⟩
    v.IsValidFor ![2, 1, 4] ∧ ¬ (v.tamper1 ![0, 1, 0] 0).IsValidFor ![2, 1, 4] := by
  constructor <;>
    dsimp [LinearCombAuthVec2.IsValidFor, LinearCombAuthVec2.tamper1, LinearCombAuthVec2.macTag,
      LinearCombAuthVec2.secretVec, AdditiveShare2.shiftShare1, AdditiveShare2.reconstruct] <;>
    decide

end CslibFrontierTests.Crypto.MPCSacrifice
