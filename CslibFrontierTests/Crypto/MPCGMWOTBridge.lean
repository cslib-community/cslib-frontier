/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.Advantage
import CslibFrontier.Crypto.Protocols.MPC.GMW.OTBridge
import Mathlib.Data.ZMod.Basic

/-!
# Tests for $\mathrm{OT}_1^2$-Hybrid and Group-OT-Hybrid GMW Bridge

External-module non-vacuity and concrete round-count witnesses for
`CslibFrontier.Crypto.Protocols.MPC.GMW.OTBridge`, covering:
- domain-embedding OT (`mappedOT`) on a non-Boolean split injection `Fin 3 ↪ Fin 5`,
- deterministic 2-party AND circuit under both `gmwOT12Protocol` and `gmwGroupOTProtocol` over
  `ZMod 5` (with exact OT call count `9`), and
- randomized 2-party coin-AND circuit under `gmwOT12RandomizedProtocol` and
  `gmwGroupOTRandomizedProtocol` for proper coalitions (`I ≠ Finset.univ`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Cslib.Circuits

/-- Concrete 2-party Boolean AND circuit (`m = 2, n = 1, k = 1`): both parties receive
`x 0 0 && x 1 0`. -/
private def twoPartyAndCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 1
  program := Program.empty.gate ⟨Boolean.Op.and, fun j => Wire.input j⟩
  outputs := fun _ => Wire.gate 0

/-- Concrete randomized 2-party circuit (`m = 2, coins = 1, n = 1, k = 1`): both parties receive
`x 0 0 && r`. -/
private def twoPartyMaskCircuit : Circuit Boolean.signature (2 * 1 + 1) (2 * 1) where
  size := 1
  program := Program.empty.gate
    ⟨Boolean.Op.and,
      Fin.cases (Wire.input (⟨0, by decide⟩ : Fin (2 * 1 + 1)))
        (fun _ => Wire.input (⟨2, by decide⟩ : Fin (2 * 1 + 1)))⟩
  outputs := fun _ => Wire.gate 0

/-- Non-Boolean domain-embedding OT witness: `Fin 3 ↪ Fin 5` via `Fin.castLE`. -/
example (I : Finset (Fin 2)) (x : (i : Fin 2) → OTIn (Fin 3) i)
    (D : ((i : I) → PartyView (OTIn (Fin 3)) (fun _ => Unit)
      (seqBatchOTSchedule 1 (Fin 5)) i) × ((i : Fin 2) → OTOut (Fin 3) i) → ProbComp Bool) :
    let enc : Fin 3 → Fin 5 := Fin.castLE (by decide)
    let dec : Fin 5 → Fin 3 := fun y => if h : y.val < 3 then ⟨y.val, h⟩ else 0
    semiHonestAdvantage (mappedOT enc dec) (otWorld (Fin 5)) (otFunctionality (Fin 3)) I
      (mappedOTSim enc I) x D = 0 := by
  intro enc dec
  have hinv : Function.LeftInverse dec enc := fun a => by
    simp [enc, dec, a.isLt]
  have _ := evalWith_mappedOT enc dec hinv x
  exact (perfectSemiHonestPrivate_mappedOT enc dec hinv).semiHonestAdvantage_eq_zero I x D

/-- External-module transparency check: `bitOTOfGroupOT` and `bitOTOfGroupOTSim` unfold to
`mappedOT (bitToGroup g) (groupToBit g)` and `mappedOTSim (bitToGroup g)` without `import all`. -/
example (g : ZMod 5) (I : Finset (Fin 2)) :
    bitOTOfGroupOT g = mappedOT (bitToGroup g) (groupToBit g) ∧
      bitOTOfGroupOTSim g I = mappedOTSim (bitToGroup g) I :=
  ⟨rfl, rfl⟩

/-- Deterministic 2-party AND circuit: zero distinguishing advantage under both `gmwOT12Protocol`
and `gmwGroupOTProtocol (2 : ZMod 5)`, with exact OT call count `9` (3 OT₁² calls for the AND gate
plus 6 for the 2 output share refreshes). -/
example (I : Finset (Fin 2)) (x : (i : Fin 2) → BitString 1)
    (D₁ : ((i : I) → PartyView (fun _ => BitString 1) _
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit) i) × ((i : Fin 2) → BitString 1) →
      ProbComp Bool)
    (D₂ : ((i : I) → PartyView (fun _ => BitString 1) _
      (gmwGroupOTSchedule (ZMod 5) 2 1 1 twoPartyAndCircuit) i) × ((i : Fin 2) → BitString 1) →
      ProbComp Bool) :
    semiHonestAdvantage (gmwOT12Protocol 2 1 1 twoPartyAndCircuit) (otWorld Bool)
        (.ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) I
        (gmwOT12Sim 2 1 1 twoPartyAndCircuit I) x D₁ = 0 ∧
      semiHonestAdvantage (gmwGroupOTProtocol (2 : ZMod 5) 2 1 1 twoPartyAndCircuit)
        (otWorld (ZMod 5)) (.ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) I
        (gmwGroupOTSim (2 : ZMod 5) 2 1 1 twoPartyAndCircuit I) x D₂ = 0 ∧
      (gmwOT12Schedule 2 1 1 twoPartyAndCircuit).oracleRounds = 9 ∧
      (gmwGroupOTSchedule (ZMod 5) 2 1 1 twoPartyAndCircuit).oracleRounds = 9 := by
  have hg : (2 : ZMod 5) ≠ 0 := by decide
  have h12 : (gmwOT12Schedule 2 1 1 twoPartyAndCircuit).oracleRounds = 9 := by
    rw [oracleRounds_gmwOT12Schedule]
    decide
  exact ⟨(perfectSemiHonestPrivate_gmwOT12 2 1 1 twoPartyAndCircuit).semiHonestAdvantage_eq_zero
      I x D₁,
    (perfectSemiHonestPrivate_gmwGroupOT hg 2 1 1 twoPartyAndCircuit).semiHonestAdvantage_eq_zero
      I x D₂,
    h12,
    (oracleRounds_gmwGroupOTSchedule (ZMod 5) 2 1 1 twoPartyAndCircuit).trans h12⟩

/-- Randomized 2-party circuit: proper-coalition (`I = {0}`) exact real-vs-ideal equivalence under
both `gmwOT12RandomizedProtocol` and `gmwGroupOTRandomizedProtocol (2 : ZMod 5)`. -/
example (x : (i : Fin 2) → BitString 1) :
    ProbComp.eval (idealJoint (randomizedCircuitFunctionality 2 1 1 1 twoPartyMaskCircuit)
        ({0} : Finset (Fin 2)) (gmwOT12RandomizedSim 2 1 1 1 twoPartyMaskCircuit {0}) x) =
      (gmwOT12RandomizedProtocol 2 1 1 1 twoPartyMaskCircuit).realJoint (otWorld Bool) {0} x ∧
      ProbComp.eval (idealJoint (randomizedCircuitFunctionality 2 1 1 1 twoPartyMaskCircuit)
        ({0} : Finset (Fin 2))
        (gmwGroupOTRandomizedSim (2 : ZMod 5) 2 1 1 1 twoPartyMaskCircuit {0}) x) =
      (gmwGroupOTRandomizedProtocol (2 : ZMod 5) 2 1 1 1 twoPartyMaskCircuit).realJoint
        (otWorld (ZMod 5)) {0} x := by
  have hg : (2 : ZMod 5) ≠ 0 := by decide
  have hne : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
  exact ⟨perfectSemiHonestPrivateProper_gmwOT12Randomized 2 1 1 1 twoPartyMaskCircuit {0} hne x,
    perfectSemiHonestPrivateProper_gmwGroupOTRandomized hg 2 1 1 1 twoPartyMaskCircuit {0} hne x⟩
