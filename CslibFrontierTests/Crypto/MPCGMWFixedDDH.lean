/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.GMW.FixedDDH

/-!
# Tests for Plain-Model Fixed-Group DDH-GMW

External-module non-vacuity witnesses for `CslibFrontier.Crypto.Protocols.MPC.GMW.FixedDDH`,
instantiating `gmwDDHOTProtocol` and `gmwDDHOTRandomizedProtocol` over `G = ZMod 5`, `q = 5`,
`g = 1` on concrete 2-party Boolean circuits against corrupted-receiver coalition `I = {1}`
(with explicit nonzero `receiverOracleRounds` counts `9` and `27`), plus verifying exact
empty-coalition zero advantage.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Cslib.Circuits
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

/-- Deterministic 2-party AND circuit over `ZMod 5` for corrupted-receiver coalition `I = {1}`:
explicit nonzero `receiverOracleRounds` count `9`, exact single-distinguisher DDH hybrid equality
(`9 * ddhAdvantage`), and per-round sum bound. -/
example (x : (i : Fin 2) → BitString 1) :
    (receiverOracleRounds {1} (gmwGroupOTSchedule (ZMod 5) 2 1 1 twoPartyAndCircuit)).card = 9 ∧
    ∀ D,
      semiHonestAdvantage (gmwDDHOTProtocol (1 : ZMod 5) 5 2 1 1 twoPartyAndCircuit) noOracleWorld
          (.ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) {1}
          (gmwDDHOTSim (1 : ZMod 5) 5 2 1 1 twoPartyAndCircuit {1}) x D =
        (9 : ℝ≥0) * ddhAdvantage 5 (1 : ZMod 5)
          (fixedDDHOTHybridDistinguisher (1 : ZMod 5) 5
            (gmwGroupOTProtocol (1 : ZMod 5) 2 1 1 twoPartyAndCircuit) {1} x D) ∧
        semiHonestAdvantage (gmwDDHOTProtocol (1 : ZMod 5) 5 2 1 1 twoPartyAndCircuit) noOracleWorld
          (.ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) {1}
          (gmwDDHOTSim (1 : ZMod 5) 5 2 1 1 twoPartyAndCircuit {1}) x D ≤
        ∑ j ∈ receiverOracleRounds {1} (gmwGroupOTSchedule (ZMod 5) 2 1 1 twoPartyAndCircuit),
          ddhAdvantage 5 (1 : ZMod 5) (roundEnvToFixedDDHDistinguisher (1 : ZMod 5) 5
            (fixedDDHOTRoundEnvProg (1 : ZMod 5) 5
              (gmwGroupOTProtocol (1 : ZMod 5) 2 1 1 twoPartyAndCircuit) {1} x D j)) := by
  have hg : (1 : ZMod 5) ≠ 0 := by decide
  have hgen : ∀ y : ZMod 5, ∃ k : ZMod 5, k • (1 : ZMod 5) = y := fun y => ⟨y, by simp⟩
  have hrounds : (gmwOT12Schedule 2 1 1 twoPartyAndCircuit).oracleRounds = 9 := by
    rw [oracleRounds_gmwOT12Schedule]
    decide
  refine ⟨by decide, fun D => ⟨?_, semiHonestAdvantage_gmwDDHOT_le_sum (1 : ZMod 5) 5 hg hgen 2 1 1
    twoPartyAndCircuit {1} x D⟩⟩
  simpa only [hrounds, Nat.cast_ofNat] using
    semiHonestAdvantage_gmwDDHOT_eq_mul_ddhAdvantage (1 : ZMod 5) 5 hg hgen 2 1 1
      twoPartyAndCircuit {1} x D

/-- Boundary witness: for `I = ∅`, no OT round has sub-coalition `{1}`, so
`semiHonestAdvantage_gmwDDHOT_le_sum` yields exact zero advantage for every distinguisher. -/
example (x : (i : Fin 2) → BitString 1) :
    ∀ D,
      semiHonestAdvantage (gmwDDHOTProtocol (1 : ZMod 5) 5 2 1 1 twoPartyAndCircuit) noOracleWorld
          (.ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) ∅
          (gmwDDHOTSim (1 : ZMod 5) 5 2 1 1 twoPartyAndCircuit ∅) x D = 0 := by
  intro D
  have hg : (1 : ZMod 5) ≠ 0 := by decide
  have hgen : ∀ y : ZMod 5, ∃ k : ZMod 5, k • (1 : ZMod 5) = y := fun y => ⟨y, by simp⟩
  have hle := semiHonestAdvantage_gmwDDHOT_le_sum (1 : ZMod 5) 5 hg hgen 2 1 1
    twoPartyAndCircuit ∅ x D
  have hempty : receiverOracleRounds ∅ (gmwGroupOTSchedule (ZMod 5) 2 1 1 twoPartyAndCircuit) = ∅ :=
    by decide
  rw [hempty, Finset.sum_empty] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- Randomized 2-party circuit over `ZMod 5` for corrupted-receiver proper coalition `I = {1}`:
explicit nonzero `receiverOracleRounds` count `27` and exact single-distinguisher DDH hybrid
equality (`27 * ddhAdvantage`). -/
example (x : (i : Fin 2) → BitString 1) :
    (receiverOracleRounds {1} (gmwGroupOTSchedule (ZMod 5) 2 (1 + 1) 1
        (twoPartyMaskCircuit.comp (xorPreludeCircuit 2 1 1)))).card = 27 ∧
    ∀ D,
      semiHonestAdvantage (gmwDDHOTRandomizedProtocol (1 : ZMod 5) 5 2 1 1 1 twoPartyMaskCircuit)
          noOracleWorld (randomizedCircuitFunctionality 2 1 1 1 twoPartyMaskCircuit) {1}
          (gmwDDHOTRandomizedSim (1 : ZMod 5) 5 2 1 1 1 twoPartyMaskCircuit {1}) x D =
        (27 : ℝ≥0) * ddhAdvantage 5 (1 : ZMod 5)
          (fixedDDHOTHybridDistinguisher (1 : ZMod 5) 5
            (gmwGroupOTRandomizedProtocol (1 : ZMod 5) 2 1 1 1 twoPartyMaskCircuit) {1} x D) := by
  have hg : (1 : ZMod 5) ≠ 0 := by decide
  have hgen : ∀ y : ZMod 5, ∃ k : ZMod 5, k • (1 : ZMod 5) = y := fun y => ⟨y, by simp⟩
  have hrounds :
      (gmwOT12Schedule 2 (1 + 1) 1
        (twoPartyMaskCircuit.comp (xorPreludeCircuit 2 1 1))).oracleRounds = 27 := by
    rw [oracleRounds_gmwOT12Schedule]
    decide
  refine ⟨by decide, fun D => ?_⟩
  simpa only [hrounds, Nat.cast_ofNat] using
    semiHonestAdvantage_gmwDDHOTRandomized_eq_mul_ddhAdvantage (1 : ZMod 5) 5 hg hgen
      2 1 1 1 twoPartyMaskCircuit (by decide) x D
