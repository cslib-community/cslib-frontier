/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH

/-!
# Tests for Plain-Model Fair-Coin `PrimeOrderGroupFamily` DDH-GMW

External-module non-vacuity and concrete round-count witnesses for
`CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH` on a 2-party AND circuit and a 2-party randomized
AND circuit over any `PrimeOrderGroupFamily` `F`:

* Corrupted receiver `I = {1}` has `9` receiver-corrupted and `0` sender-corrupted OT rounds on the
  2-party AND circuit (`27` and `0` on the randomized circuit), instantiating
  `advantage_gmwDDHOTProb_le` and `advantage_gmwDDHOTProbRandomized_le`.
* Corrupted sender `I = {0}` has `0` receiver-corrupted and `9` sender-corrupted OT rounds on the
  2-party AND circuit, instantiating the unconditional statistical bound
  `advantage_gmwDDHOTProb_of_receiverRounds_empty` (`≤ 9 * (2 / 2 ^ nSec)`) and
  `negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty`.
* Empty coalition `I = ∅` instantiates `advantage_gmwDDHOTProb_empty` (`= 0`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Probability Cslib.Circuits Cslib.Crypto.Protocols.MPC
open scoped NNReal

private def twoPartyAndCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 1
  program := Program.empty.gate ⟨Boolean.Op.and, fun j => Wire.input j⟩
  outputs := fun _ => Wire.gate 0

private def twoPartyMaskCircuit : Circuit Boolean.signature (2 * 1 + 1) (2 * 1) where
  size := 1
  program := Program.empty.gate
    ⟨Boolean.Op.and,
      Fin.cases (Wire.input (⟨0, by decide⟩ : Fin (2 * 1 + 1)))
        (fun _ => Wire.input (⟨2, by decide⟩ : Fin (2 * 1 + 1)))⟩
  outputs := fun _ => Wire.gate 0

/-- Concrete witness for deterministic fair-coin DDH-GMW on `twoPartyAndCircuit` across all three
nontrivial regimes: `I = {1}` (`9` receiver rounds, `0` sender rounds), `I = {0}` (`0` receiver
rounds, `9` sender rounds, unconditional `9 * (2 / 2 ^ nSec)` bound and `Negligible`), and `I = ∅`
(exact `0` advantage). -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (nSec : ℕ)
    (x : (nSec : ℕ) → F.Desc → (i : Fin 2) → BitString 1) :
    (receiverOracleRounds ({1} : Finset (Fin 2)) (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card =
        9 ∧
    (senderOracleRounds ({0} : Finset (Fin 2)) (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card =
        9 ∧
    (∀ D₁, setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbProtocol F nSec d 2 1 1 twoPartyAndCircuit) (fun _ => noOracleWorld)
        (fun _ => .ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) {1}
        (fun d => gmwDDHOTProbSim F nSec d 2 1 1 twoPartyAndCircuit {1}) (x nSec) (D₁ nSec) ≤
      (∑ j ∈ receiverOracleRounds {1} (gmwOT12Schedule 2 1 1 twoPartyAndCircuit),
        Game.advantage
          (F.ddhRealGame setup (F.roundEnvToDDHDistinguisher
            (ddhOTProbRoundEnvProg F
              (fun d => gmwGroupOTProtocol (F.generator d) 2 1 1 twoPartyAndCircuit)
              {1} x D₁ j)) nSec)
          (F.ddhRandomGame setup (F.roundEnvToDDHDistinguisher
            (ddhOTProbRoundEnvProg F
              (fun d => gmwGroupOTProtocol (F.generator d) 2 1 1 twoPartyAndCircuit)
              {1} x D₁ j)) nSec)) +
        (9 : ℝ≥0) * (14 / 2 ^ nSec)) ∧
    (∀ D₀ : ℕ → _,
      setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbProtocol F nSec d 2 1 1 twoPartyAndCircuit) (fun _ => noOracleWorld)
        (fun _ => .ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) {0}
        (fun d => gmwDDHOTProbSim F nSec d 2 1 1 twoPartyAndCircuit {0}) (x nSec) (D₀ nSec) ≤
          (9 : ℝ≥0) * (2 / 2 ^ nSec) ∧
      Negligible fun k =>
        setupSemiHonestAdvantage (setup k)
          (fun d => gmwDDHOTProbProtocol F k d 2 1 1 twoPartyAndCircuit) (fun _ => noOracleWorld)
          (fun _ => .ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) {0}
          (fun d => gmwDDHOTProbSim F k d 2 1 1 twoPartyAndCircuit {0}) (x k) (D₀ k)) ∧
    (∀ Dₑ, setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbProtocol F nSec d 2 1 1 twoPartyAndCircuit) (fun _ => noOracleWorld)
        (fun _ => .ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) ∅
        (fun d => gmwDDHOTProbSim F nSec d 2 1 1 twoPartyAndCircuit ∅) (x nSec) Dₑ = 0) := by
  have hrecv1 : (receiverOracleRounds ({1} : Finset (Fin 2))
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card = 9 := by decide
  have hsend1 : (senderOracleRounds ({1} : Finset (Fin 2))
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card = 0 := by decide
  have hrecv0 : receiverOracleRounds ({0} : Finset (Fin 2))
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit) = ∅ := by decide
  have hsend0 : (senderOracleRounds ({0} : Finset (Fin 2))
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card = 9 := by decide
  refine ⟨hrecv1, hsend0, fun D₁ => ?_, fun D₀ => ⟨?_, ?_⟩,
    advantage_gmwDDHOTProb_empty F (setup nSec) nSec 2 1 1 twoPartyAndCircuit (x nSec)⟩
  · simpa only [hrecv1, hsend1, Nat.cast_zero, zero_mul, add_zero, Nat.cast_ofNat] using
      advantage_gmwDDHOTProb_le F setup nSec 2 1 1 twoPartyAndCircuit {1} x D₁
  · simpa only [hsend0, Nat.cast_ofNat] using
      advantage_gmwDDHOTProb_of_receiverRounds_empty F (setup nSec) nSec 2 1 1 twoPartyAndCircuit
        {0} hrecv0 (x nSec) (D₀ nSec)
  · exact negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty F setup 2 1 1
      twoPartyAndCircuit {0} hrecv0 x D₀

/-- Concrete non-triviality (`< 1`) witness at admitted security parameters `nSec = 5` (`I = {0}`,
pointwise `PMF.pure d`, statistical bound `9 * (2 / 2 ^ 5) = 18 / 32 < 1`) and `nSec = 7`
(`I = {1}`, statistical slack `9 * (14 / 2 ^ 7) = 126 / 128 < 1`). -/
example (F : PrimeOrderGroupFamily) (d : F.Desc) (x : F.Desc → (i : Fin 2) → BitString 1) :
    (∀ D, setupSemiHonestAdvantage (PMF.pure d)
        (fun d' => gmwDDHOTProbProtocol F 5 d' 2 1 1 twoPartyAndCircuit) (fun _ => noOracleWorld)
        (fun _ => .ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) {0}
        (fun d' => gmwDDHOTProbSim F 5 d' 2 1 1 twoPartyAndCircuit {0}) x D ≤
      (9 : ℝ≥0) * (2 / 2 ^ 5)) ∧
    (9 : ℝ≥0) * (2 / 2 ^ 5) < 1 ∧
    (9 : ℝ≥0) * (14 / 2 ^ 7) < 1 := by
  have hrecv0 : receiverOracleRounds ({0} : Finset (Fin 2))
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit) = ∅ := by decide
  have hsend0 : (senderOracleRounds ({0} : Finset (Fin 2))
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit)).card = 9 := by decide
  refine ⟨fun D => ?_, by norm_num, by norm_num⟩
  simpa only [hsend0, Nat.cast_ofNat] using
    advantage_gmwDDHOTProb_of_receiverRounds_empty F (PMF.pure d) 5 2 1 1 twoPartyAndCircuit {0}
      hrecv0 x D

/-- Concrete witness for randomized fair-coin DDH-GMW on `twoPartyMaskCircuit` at proper coalition
`I = {1}` (`27` receiver rounds, `0` sender rounds). -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (nSec : ℕ)
    (x : (nSec : ℕ) → F.Desc → (i : Fin 2) → BitString 1) :
    let sc₀ := gmwOT12Schedule 2 (1 + 1) 1 (twoPartyMaskCircuit.comp (xorPreludeCircuit 2 1 1))
    (receiverOracleRounds ({1} : Finset (Fin 2)) sc₀).card = 27 ∧
    (senderOracleRounds ({1} : Finset (Fin 2)) sc₀).card = 0 ∧
    ∀ D, setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbRandomizedProtocol F nSec d 2 1 1 1 twoPartyMaskCircuit)
        (fun _ => noOracleWorld)
        (fun _ => randomizedCircuitFunctionality 2 1 1 1 twoPartyMaskCircuit) {1}
        (fun d => gmwDDHOTProbRandomizedSim F nSec d 2 1 1 1 twoPartyMaskCircuit {1})
        (x nSec) (D nSec) ≤
      (∑ j ∈ receiverOracleRounds {1} sc₀,
        Game.advantage
          (F.ddhRealGame setup (F.roundEnvToDDHDistinguisher
            (ddhOTProbRoundEnvProg F
              (fun d => gmwGroupOTRandomizedProtocol (F.generator d) 2 1 1 1 twoPartyMaskCircuit)
              {1} x D j)) nSec)
          (F.ddhRandomGame setup (F.roundEnvToDDHDistinguisher
            (ddhOTProbRoundEnvProg F
              (fun d => gmwGroupOTRandomizedProtocol (F.generator d) 2 1 1 1 twoPartyMaskCircuit)
              {1} x D j)) nSec)) +
        (27 : ℝ≥0) * (14 / 2 ^ nSec) := by
  intro sc₀
  have hI : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have hrecv : (receiverOracleRounds ({1} : Finset (Fin 2)) sc₀).card = 27 := by decide
  have hsend : (senderOracleRounds ({1} : Finset (Fin 2)) sc₀).card = 0 := by decide
  refine ⟨hrecv, hsend, fun D => ?_⟩
  simpa only [sc₀, hrecv, hsend, Nat.cast_zero, zero_mul, add_zero, Nat.cast_ofNat] using
    advantage_gmwDDHOTProbRandomized_le F setup nSec 2 1 1 1 twoPartyMaskCircuit hI x D
