/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.InputConsistency
import CslibFrontier.Crypto.Protocols.MPC.Sacrifice

/-!
# Tests for Beaver triple sacrificing and two-party input consistency

Concrete evaluations, boundary checks, and negative witnesses for:
1. `CslibFrontier.Crypto.Protocols.MPC.Sacrifice` over `ZMod 7`: unique accepting challenges for
   corrupted triples (`t = 0` against a valid auxiliary triple vs `t = 3` against a corrupted one,
   batch `k = 2`), and 3-party SPDZ `AuthShare` lifting (`authSacrificeTau`) with nonzero
   `delta = 2` preserving `Valid 5` and reconstructing `secret = 0`.
2. `CslibFrontier.Crypto.Protocols.MPC.InputConsistency` (absorbed from `MPCInputConsistency`):
   `δ = 0` vs `δ = 1` shift attack in `ZMod 5`, characteristic-2 collapse in `ZMod 2`, two-party
   SPDZ MAC tampering detection vs valid shift repair (`mkAuthShare2` / `tamperParty`), and
   `LinearCombAuthVec2 (ZMod 5) 3` validity and `tamper1` rejection.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCSacrifice

open Cslib Cslib.Crypto
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Beaver
open Cslib.Crypto.Protocols.MPC.InputConsistency
open Cslib.Crypto.Protocols.MPC.SPDZ Cslib.Crypto.Protocols.MPC.Sacrifice

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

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

/-- External `module` clients can unfold all five probabilistic sacrificing soundness, opening,
and transcript simulation games in `MPC/Sacrifice.lean` directly by definitional equality. -/
example (q k : ℕ) [NeZero q] (a b c f g h t : ZMod q) (fs gs hs : Fin k → ZMod q) :
    (sacrificeCheckGame q a b c f g h =
        (do
          let t' ← ProbComp.uniform (ZMod q)
          return decide (tau t' a b c f g h = 0))) ∧
      (sacrificeBatchCheckGame q k a b c fs gs hs =
        (do
          let t' ← ProbComp.uniform (Fin k → ZMod q)
          return decide (∀ j : Fin k, tau (t' j) a b c (fs j) (gs j) (hs j) = 0))) ∧
      (sacrificeOpeningGame q a b t =
        (do
          let fg ← ProbComp.uniform (ZMod q × ZMod q)
          return (rho t a fg.fst, b - fg.snd))) ∧
      (sacrificeTranscriptGame q a b c t =
        (do
          let fg ← ProbComp.uniform (ZMod q × ZMod q)
          let h' := fg.fst * fg.snd
          return ((rho t a fg.fst, b - fg.snd), tau t a b c fg.fst fg.snd h'))) ∧
      (sacrificeTranscriptSim q =
        (do
          let rs ← ProbComp.uniform (ZMod q × ZMod q)
          return (rs, 0))) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### 2. Two-party input consistency: shift attack (`ZMod 5`), char-2 collapse, and MAC repair -/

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
