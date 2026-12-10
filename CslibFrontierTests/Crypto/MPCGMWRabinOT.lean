/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.GMW.RabinOT

/-!
# Tests for Fixed-Circuit Statistical Semi-Honest GMW over Rabin OT

External-module non-vacuity, concrete `< 1` regime, and exact Rabin-OT round-count witnesses for
`CslibFrontier.Crypto.Protocols.MPC.GMW.RabinOT` on a deterministic 2-party AND circuit and a
randomized 2-party coin-AND circuit (no `import all`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCGMWRabinOT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Cslib.Circuits

/-- Concrete 2-party Boolean AND circuit (`m = 2, n = 1, out = 1`). -/
def twoPartyAndCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 1
  program := Program.empty.gate ⟨Boolean.Op.and, fun j => Wire.input j⟩
  outputs := fun _ => Wire.gate 0

/-- Concrete randomized 2-party circuit (`m = 2, coins = 1, n = 1, out = 1`): `x 0 0 && r`. -/
def twoPartyMaskCircuit : Circuit Boolean.signature (2 * 1 + 1) (2 * 1) where
  size := 1
  program := Program.empty.gate
    ⟨Boolean.Op.and,
      Fin.cases (Wire.input (⟨0, by decide⟩ : Fin (2 * 1 + 1)))
        (fun _ => Wire.input (⟨2, by decide⟩ : Fin (2 * 1 + 1)))⟩
  outputs := fun _ => Wire.gate 0

/-- Concrete non-trivial `< 1` regime and exact Rabin-OT call count for the deterministic 2-party
AND circuit at `k = 36`: `gmwOT12Schedule` makes `9` bit-OT calls, `gmwRabinOTSchedule` makes
`3 * 36 * 9 = 972` Rabin-OT calls, and the distinguishing advantage is strictly below `1` against
every coalition `I`, input pair `x`, and unbounded distinguisher `D`. -/
example (I : Finset (Fin 2)) (x : (i : Fin 2) → BitString 1)
    (D : ((i : I) → PartyView (fun _ => BitString 1)
      (Schedule.ComposedCoins (fun _ => CrepeauCoins 36) _
        (gmwOT12Schedule 2 1 1 twoPartyAndCircuit))
      (gmwRabinOTSchedule 2 1 1 36 twoPartyAndCircuit) i) × ((i : Fin 2) → BitString 1) →
      ProbComp Bool) :
    (semiHonestAdvantage (gmwRabinOTProtocol 2 1 1 36 twoPartyAndCircuit) rabinOTWorld
        (Functionality.ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) I
        (gmwRabinOTSim 2 1 1 36 twoPartyAndCircuit I) x D : ℝ) < 1 ∧
      (gmwRabinOTSchedule 2 1 1 36 twoPartyAndCircuit).oracleRounds = 972 := by
  have hot : (gmwOT12Schedule 2 1 1 twoPartyAndCircuit).oracleRounds = 9 := by
    rw [oracleRounds_gmwOT12Schedule]
    rfl
  have hlt : (9 : ℝ) * (2 * Real.exp (-((36 : ℕ) : ℝ) / 6)) < 1 := by
    have h2 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
    have h6 : (27 : ℝ) < Real.exp 6 := by
      have hpow : (Real.exp 2) ^ 3 = Real.exp 6 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      nlinarith [sq_nonneg (Real.exp 2 - 3), Real.exp_pos 2]
    have he : Real.exp (-((36 : ℕ) : ℝ) / 6) = (Real.exp 6)⁻¹ := by
      rw [← Real.exp_neg]
      norm_num
    rw [he, ← mul_assoc, mul_inv_lt_iff₀ (Real.exp_pos 6)]
    linarith
  refine ⟨(semiHonestAdvantage_gmwRabinOT_le 2 1 1 36 twoPartyAndCircuit I x D).trans_lt ?_, ?_⟩
  · simpa only [hot, Nat.cast_ofNat] using hlt
  · rw [oracleRounds_gmwRabinOTSchedule, hot]

/-- Asymptotic negligibility witness on the deterministic 2-party AND circuit. -/
example (I : Finset (Fin 2)) (x : ℕ → (i : Fin 2) → BitString 1)
    (D : (k : ℕ) → ((i : I) → PartyView (fun _ => BitString 1)
      (Schedule.ComposedCoins (fun _ => CrepeauCoins k) _
        (gmwOT12Schedule 2 1 1 twoPartyAndCircuit))
      (gmwRabinOTSchedule 2 1 1 k twoPartyAndCircuit) i) × ((i : Fin 2) → BitString 1) →
      ProbComp Bool) :
    Negligible fun k =>
      semiHonestAdvantage (gmwRabinOTProtocol 2 1 1 k twoPartyAndCircuit) rabinOTWorld
        (Functionality.ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) I
        (gmwRabinOTSim 2 1 1 k twoPartyAndCircuit I) (x k) (D k) :=
  negligible_semiHonestAdvantage_gmwRabinOT 2 1 1 twoPartyAndCircuit I x D

/-- Non-vacuity witness for the randomized 2-party coin-AND circuit against the proper coalition
`{0}`. -/
example (x : ℕ → (i : Fin 2) → BitString 1)
    (D : (k : ℕ) → ((i : ({0} : Finset (Fin 2))) → PartyView (fun _ => BitString 1)
      (Schedule.ComposedCoins (fun _ => CrepeauCoins k) _
        (gmwOT12Schedule 2 (1 + 1) 1 (twoPartyMaskCircuit.comp (xorPreludeCircuit 2 1 1))))
      (gmwRabinOTSchedule 2 (1 + 1) 1 k
        (twoPartyMaskCircuit.comp (xorPreludeCircuit 2 1 1))) i) ×
      ((i : Fin 2) → BitString 1) → ProbComp Bool) :
    Negligible fun k =>
      semiHonestAdvantage (gmwRabinOTRandomizedProtocol 2 1 1 1 k twoPartyMaskCircuit) rabinOTWorld
        (randomizedCircuitFunctionality 2 1 1 1 twoPartyMaskCircuit) {0}
        (gmwRabinOTRandomizedSim 2 1 1 1 k twoPartyMaskCircuit {0}) (x k) (D k) :=
  negligible_semiHonestAdvantage_gmwRabinOTRandomized 2 1 1 1 twoPartyMaskCircuit {0}
    (by decide) x D

end CslibFrontierTests.Crypto.MPCGMWRabinOT
