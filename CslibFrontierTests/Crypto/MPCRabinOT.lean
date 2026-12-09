/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.RabinOT.FromOT
import CslibFrontier.Crypto.Protocols.MPC.RabinOT.ToOT

/-!
# Tests for Rabin OT and Equivalence with 1-out-of-2 OT

Non-vacuity, regime (`< 1` at `k = 18`), and round-count witnesses for
`CslibFrontier.Crypto.Protocols.MPC.RabinOT`,
`CslibFrontier.Crypto.Protocols.MPC.RabinOT.FromOT`, and
`CslibFrontier.Crypto.Protocols.MPC.RabinOT.ToOT`, using ordinary module imports (no `import all`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto.Protocols.MPC

/-- One-call reduction (`Option Bool`): zero distinguishing advantage and exact correctness on
sender bit `true`. -/
example (I : Finset (Fin 2)) (D : _ → ProbComp Bool) :
    semiHonestAdvantage otToRabinProtocol (otWorld (Option Bool)) rabinOTFunctionality I
          (otToRabinSim I) (Fin.cases true fun _ => ()) D = 0 ∧
      (otToRabinProtocol.evalWith (otWorld (Option Bool)) (Fin.cases true fun _ => ())).map
          Prod.snd = ProbComp.eval (rabinOTFunctionality (Fin.cases true fun _ => ())) :=
  ⟨perfectSemiHonestPrivate_otToRabin.semiHonestAdvantage_eq_zero I _ D,
    map_snd_evalWith_otToRabin _⟩

/-- Two-call reduction (`Bool`): zero distinguishing advantage and exact correctness on sender bit
`false`. -/
example (I : Finset (Fin 2)) (D : _ → ProbComp Bool) :
    semiHonestAdvantage otBoolToRabinProtocol (otWorld Bool) rabinOTFunctionality I
          (otBoolToRabinSim I) (Fin.cases false fun _ => ()) D = 0 ∧
      (otBoolToRabinProtocol.evalWith (otWorld Bool) (Fin.cases false fun _ => ())).map
          Prod.snd = ProbComp.eval (rabinOTFunctionality (Fin.cases false fun _ => ())) :=
  ⟨perfectSemiHonestPrivate_otBoolToRabin.semiHonestAdvantage_eq_zero I _ D,
    map_snd_evalWith_otBoolToRabin _⟩

/-- Non-trivial regime witness for `RabinOT.ToOT`: at `k = 18` (`54` Rabin transfers),
`2 * exp (-3) < 1`, so every coalition's distinguishing advantage and the output error are
strictly below `1`. -/
example (I : Finset (Fin 2)) (x : (s : Fin 2) → (otSpec Bool).Query () s)
    (D : ((i : I) → PartyView ((otSpec Bool).Query ()) (CrepeauCoins 18)
      (crepeauOTSchedule 18) i) × ((i : Fin 2) → (otSpec Bool).Answer () i) → ProbComp Bool) :
    (semiHonestAdvantage (crepeauOTProtocol 18) rabinOTWorld (otWorld Bool ()) I
        (crepeauOTSim 18 I) x D : ℝ) < 1 ∧
      (((crepeauOTProtocol 18).evalWith rabinOTWorld x).toOuterMeasure
        {r | r.2 ≠ otOutputs x}).toReal < 1 ∧
      (crepeauOTSchedule 18).oracleRounds = 54 := by
  have hlt : 2 * Real.exp (-((18 : ℕ) : ℝ) / 6) < 1 := by
    have h3 : (3 : ℝ) + 1 < Real.exp 3 := Real.add_one_lt_exp (by norm_num)
    have he : Real.exp (-((18 : ℕ) : ℝ) / 6) = (Real.exp 3)⁻¹ := by
      rw [← Real.exp_neg]
      norm_num
    rw [he, mul_inv_lt_iff₀ (Real.exp_pos 3)]
    linarith
  exact ⟨(semiHonestAdvantage_crepeauOT_le 18 I x D).trans_lt hlt,
    (crepeauOT_output_error_le 18 x).trans_lt hlt,
    oracleRounds_crepeauOTSchedule 18⟩
