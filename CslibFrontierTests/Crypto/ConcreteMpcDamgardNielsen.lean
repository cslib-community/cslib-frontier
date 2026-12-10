/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.MPC.DamgardNielsenConcrete
import Mathlib.Algebra.Field.ZMod

/-!
# Concrete Security Tests for Damgård–Nielsen MPC

Standalone instantiations of all concrete bounds and sharp threshold-violation separations from
`CslibFrontier.Crypto.Protocols.MPC.DamgardNielsenConcrete` over `ZMod 7` (`m = 3, t = 1`) and
`ZMod 5` (`m = 2, t = 1`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteMpcDamgardNielsen

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.DamgardNielsen
open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal

section ConcreteZMod7AndZMod5

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def params3 : Shamir.Params (ZMod 7) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 7)
  point_injective := by decide
  point_nonzero := by decide

private theorem h2t3 : 2 * params3.threshold < 3 := by decide
private theorem h2t1_3 : 2 * params3.threshold + 1 = 3 := by decide
private theorem h2_5 : (2 : ZMod 5) ≠ 0 := by decide

private def smallCoalition : Finset (Fin 3) := {0}
private theorem hSmall : smallCoalition.card ≤ params3.threshold := by decide

private def authCoalition : Finset (Fin 3) := {0, 1}
private theorem hAuth : Shamir.authorized params3 authCoalition := by
  simp only [Shamir.authorized, params3, authCoalition]
  decide

private noncomputable def corruptShare3 :
    DealtDoubleShare params3 ((Fintype.card_fin 3).symm ▸ h2t3) where
  secret := 5
  randT := fun _ => 3
  rand2T := fun i => if i.val = 0 then 2 else 4

private noncomputable def constGuesser7 :
    (smallCoalition → DoubleShare (ZMod 7)) → ProbComp (ZMod 7) :=
  fun _ => pure 0

private noncomputable def constBatchGuesser7 :
    (Fin 2 → smallCoalition → DoubleShare (ZMod 7)) → ProbComp (ZMod 7) :=
  fun _ => pure 0

private def anyFProd : ℕ → Unit →
    (∀ _ : ℕ, ZMod 7 × (smallCoalition → DoubleShare (ZMod 7)) → ProbComp Bool) → Prop :=
  fun _ _ _ => True
private def anyGuess : ℕ → Unit →
    (∀ _ : ℕ, (smallCoalition → DoubleShare (ZMod 7)) → ProbComp (ZMod 7)) → Prop :=
  fun _ _ _ => True
private def anyBatchView : ℕ → Unit →
    (∀ _ : ℕ, (Fin 2 → Fin 3 → DoubleShare (ZMod 7)) → ProbComp Bool) → Prop :=
  fun _ _ _ => True
private def anyBatchJoint : ℕ → Unit →
    (∀ _ : ℕ, (Fin 2 → ZMod 7) × (Fin 2 → smallCoalition → DoubleShare (ZMod 7)) →
      ProbComp Bool) → Prop :=
  fun _ _ _ => True
private def anyBatchGuess : ℕ → Unit →
    (∀ _ : ℕ, (Fin 2 → smallCoalition → DoubleShare (ZMod 7)) → ProbComp (ZMod 7)) → Prop :=
  fun _ _ _ => True
private def anyMulJoint (I : Finset (Fin 3)) : ℕ → Unit →
    (∀ _ : ℕ, ((i : I) → PartyView (fun _ => ZMod 7 × ZMod 7) (fun _ => Unit)
      (dn07MulSchedule (ZMod 7) 3) i) × (Fin 3 → ZMod 7) → ProbComp Bool) → Prop :=
  fun _ _ _ => True
private def anyAuthFProd : ℕ → Unit →
    (∀ _ : ℕ, ZMod 7 × (authCoalition → DoubleShare (ZMod 7)) → ProbComp Bool) → Prop :=
  fun _ _ _ => True
private def anyAuthGuess : ℕ → Unit →
    (∀ _ : ℕ, (authCoalition → DoubleShare (ZMod 7)) → ProbComp (ZMod 7)) → Prop :=
  fun _ _ _ => True
private def anyTrueUnit : ℕ → Unit → Unit → Prop := fun _ _ _ => True

example : (dn07MulSchedule (ZMod 7) 3).length = 10 := dn07MulSchedule_length (ZMod 7) 3

example (W : MultiOracleWorld (doubleShareSpec (ZMod 7) 3)) (xy : Fin 3 → ZMod 7 × ZMod 7) :
    (dn07MulProtocol params3).evalWith W xy =
      (ProbComp.eval (W () (fun _ => ()))).map fun ans =>
        let msgs : Fin 3 → ZMod 7 := fun j => dn07MulStep (xy j) (ans j).deg2T
        (fun i => oracleBroadcastView (spec := doubleShareSpec (ZMod 7) 3) () i (xy i)
          (ans i) msgs,
         fun i => dn07MulFinish params3 msgs (ans i).degT) :=
  evalWith_dn07MulProtocol params3 W xy

example :
    Game.IndistinguishableWithin
      (doubleShareRealJointGame (fun _ => params3) (fun _ => by simpa using h2t3)
        (fun _ => smallCoalition))
      (doubleShareIdealJointGame (fun _ => smallCoalition)
        (doubleShareUniformSim (fun _ => smallCoalition)))
      anyFProd (fun _ _ => 0) :=
  sampleDoubleShare_indistinguishableWithin (fun _ => params3) (fun _ => by simpa using h2t3)
    (fun _ => smallCoalition) (fun _ => hSmall) anyFProd

example :
    Game.succProbability
      (doubleShareGuessGame (fun _ => params3) (fun _ => by simpa using h2t3)
        (fun _ => smallCoalition) (fun _ => constGuesser7) 0) = (7 : ℝ≥0)⁻¹ := by
  simpa using succProbability_doubleShareGuessGame_eq_inv
    (fun _ => params3) (fun _ => by simpa using h2t3) (fun _ => smallCoalition)
    (fun _ => constGuesser7) 0 hSmall

example :
    Game.SuccWithin
      (doubleShareGuessGame (fun _ => params3) (fun _ => by simpa using h2t3)
        (fun _ => smallCoalition))
      anyGuess (fun _ _ => (7 : ℝ≥0)⁻¹) := by
  simpa using doubleShareGuess_succWithin
    (fun _ => params3) (fun _ => by simpa using h2t3) (fun _ => smallCoalition)
    (fun _ => hSmall) anyGuess

example :
    ¬ Game.SuccWithin
      (doubleShareGuessGame (fun _ => params3) (fun _ => by simpa using h2t3)
        (fun _ => smallCoalition))
      anyGuess (fun _ _ => (1 / 10 : ℝ≥0)) :=
  not_doubleShareGuess_succWithin_lt
    (fun _ => params3) (fun _ => by simpa using h2t3) (fun _ => smallCoalition)
    anyGuess (fun _ _ => (1 / 10 : ℝ≥0)) 0 () hSmall (fun _ => constGuesser7) trivial (by
      rw [← NNReal.coe_lt_coe]
      push_cast
      norm_num)

example :
    Game.IndistinguishableWithin
      (fun D κ =>
        ((dealWithCorrupt params3 h2t3 smallCoalition (fun _ => corruptShare3)).eval.map
          (vandermondeExtract params3)).bind fun sh => (D κ sh).eval)
      (fun D κ =>
        (sampleDoubleShareBatch params3 h2t3 (3 - params3.threshold)).eval.bind
          fun sh => (D κ sh).eval)
      anyBatchView (fun _ _ => 0) :=
  vandermondeExtract_indistinguishableWithin
    (fun _ => params3) (fun _ => h2t3) (fun _ => smallCoalition) (fun _ => hSmall)
    (fun _ _ => corruptShare3) anyBatchView

example :
    Game.IndistinguishableWithin
      (sampleDoubleShareBatchRealJointGame (fun _ => params3) (fun _ => h2t3) (fun _ => 2)
        (fun _ => smallCoalition))
      (sampleDoubleShareBatchUniformJointGame (F := fun _ => ZMod 7) (m := fun _ => 3)
        (fun _ => 2) (fun _ => smallCoalition))
      anyBatchJoint (fun _ _ => 0) :=
  sampleDoubleShareBatch_indistinguishableWithin
    (fun _ => params3) (fun _ => h2t3) (fun _ => 2) (fun _ => smallCoalition) (fun _ => hSmall)
    anyBatchJoint

example :
    Game.succProbability
      (batchDoubleShareCoordGuessGame (fun _ => params3) (fun _ => h2t3) (fun _ => 2)
        (fun _ => (0 : Fin 2)) (fun _ => smallCoalition) (fun _ => constBatchGuesser7) 0) =
      (7 : ℝ≥0)⁻¹ := by
  simpa using succProbability_batchDoubleShareCoordGuessGame_eq_inv
    (fun _ => params3) (fun _ => h2t3) (fun _ => 2) (fun _ => (0 : Fin 2))
    (fun _ => smallCoalition) (fun _ => constBatchGuesser7) 0 hSmall

example :
    Game.SuccWithin
      (batchDoubleShareCoordGuessGame (fun _ => params3) (fun _ => h2t3) (fun _ => 2)
        (fun _ => (0 : Fin 2)) (fun _ => smallCoalition))
      anyBatchGuess (fun _ _ => (7 : ℝ≥0)⁻¹) := by
  simpa using batchDoubleShareCoordGuess_succWithin
    (fun _ => params3) (fun _ => h2t3) (fun _ => 2) (fun _ => (0 : Fin 2))
    (fun _ => smallCoalition) (fun _ => hSmall) anyBatchGuess

example :
    Game.succProbability
      (vandermondeExtractCoordGuessGame (fun _ => params3) (fun _ => h2t3)
        (fun _ => smallCoalition) (fun _ _ => corruptShare3) (fun _ => (0 : Fin 2))
        (fun _ => constBatchGuesser7) 0) = (7 : ℝ≥0)⁻¹ := by
  simpa using succProbability_vandermondeExtractCoordGuessGame_eq_inv
    (fun _ => params3) (fun _ => h2t3) (fun _ => smallCoalition) (fun _ _ => corruptShare3)
    (fun _ => (0 : Fin 2)) (fun _ => constBatchGuesser7) 0 hSmall

example :
    Game.SuccWithin
      (vandermondeExtractCoordGuessGame (fun _ => params3) (fun _ => h2t3)
        (fun _ => smallCoalition) (fun _ _ => corruptShare3) (fun _ => (0 : Fin 2)))
      anyBatchGuess (fun _ _ => (7 : ℝ≥0)⁻¹) := by
  simpa using vandermondeExtractCoordGuess_succWithin
    (fun _ => params3) (fun _ => h2t3) (fun _ => smallCoalition) (fun _ => hSmall)
    (fun _ _ => corruptShare3) (fun _ => (0 : Fin 2)) anyBatchGuess

example :
    ¬ Game.SuccWithin
      (vandermondeExtractCoordGuessGame (fun _ => params3) (fun _ => h2t3)
        (fun _ => smallCoalition) (fun _ _ => corruptShare3) (fun _ => (0 : Fin 2)))
      anyBatchGuess (fun _ _ => (1 / 10 : ℝ≥0)) :=
  not_vandermondeExtractCoordGuess_succWithin_lt
    (fun _ => params3) (fun _ => h2t3) (fun _ => smallCoalition) (fun _ _ => corruptShare3)
    (fun _ => (0 : Fin 2)) anyBatchGuess (fun _ _ => (1 / 10 : ℝ≥0)) 0 () hSmall
    (fun _ => constBatchGuesser7) trivial (by
      rw [← NNReal.coe_lt_coe]
      push_cast
      norm_num)

example (r₁ r₂ : Shamir.Randomness params3) (a b : ZMod 7) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ProbComp.eval (idealJoint (dn07MulFunctionality params3) smallCoalition
          (dn07MulSim params3 h2t3 smallCoalition) (fun j =>
            (Shamir.share params3 r₁ a j, Shamir.share params3 r₂ b j)) >>= D κ))
      (fun D κ =>
        ((dn07MulProtocol params3).realJoint (doubleShareWorld params3 h2t3) smallCoalition
          fun j => (Shamir.share params3 r₁ a j, Shamir.share params3 r₂ b j)).bind
          fun res => (D κ res).eval)
      (anyMulJoint smallCoalition) (fun _ _ => 0) :=
  dn07Mul_of_shares_indistinguishableWithin
    (fun _ => params3) (fun _ => h2t3) (fun _ => smallCoalition) (fun _ => r₁) (fun _ => r₂)
    (fun _ => a) (fun _ => b) (anyMulJoint smallCoalition)

example (xy : Fin 3 → ZMod 7 × ZMod 7) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ProbComp.eval (idealJoint (dn07MulFunctionality params3) smallCoalition
          (dn07MulSim params3 h2t3 smallCoalition) xy >>= D κ))
      (fun D κ =>
        ((dn07MulProtocol params3).realJoint (doubleShareWorld params3 h2t3) smallCoalition
          xy).bind fun res => (D κ res).eval)
      (anyMulJoint smallCoalition) (fun _ _ => 0) :=
  dn07Mul_indistinguishableWithin
    (fun _ => params3) (fun _ => h2t3) (fun _ => h2t1_3) (fun _ => smallCoalition)
    (fun _ => xy) (anyMulJoint smallCoalition)

noncomputable example : PMF (Fin 3 → ZMod 7) := dn07MulOutputDist params3 (2 * 3)

example :
    Game.IndistinguishableWithin
      (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => smallCoalition)
        (fun _ => 0) (fun _ => 0))
      (dn07MulSharedInputOutputSimGame (fun _ => params3) (fun _ => smallCoalition)
        (fun _ => dn07MulSharedInputSim params3 h2t3 smallCoalition) (fun _ => 0) (fun _ => 0))
      (anyMulJoint smallCoalition) (fun _ _ => 0) :=
  dn07MulSharedInput_sim_indistinguishableWithin
    (fun _ => params3) (fun _ => h2t3) (fun _ => smallCoalition) (fun _ => hSmall)
    (fun _ => 0) (fun _ => 0) (anyMulJoint smallCoalition)

example :
    Game.IndistinguishableWithin
      (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => smallCoalition)
        (fun _ => 0) (fun _ => 0))
      (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => smallCoalition)
        (fun _ => 0) (fun _ => 1))
      (anyMulJoint smallCoalition) (fun _ _ => 0) :=
  dn07MulSharedInput_indistinguishableWithin
    (fun _ => params3) (fun _ => h2t3) (fun _ => smallCoalition) (fun _ => hSmall)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => by decide)
    (anyMulJoint smallCoalition)

example (r₁ r₂ : Shamir.Randomness params3) :
    Game.SuccWithin
      (fun _ κ => dn07MulReconFailureGame (fun _ => params3) (fun _ => h2t3)
        (fun _ => r₁) (fun _ => r₂) (fun _ => 4) (fun _ => 5) κ)
      anyTrueUnit (fun _ _ => 0) :=
  dn07MulReconFailure_succWithin
    (fun _ => params3) (fun _ => h2t3) (fun _ => r₁) (fun _ => r₂)
    (fun _ => 4) (fun _ => 5) anyTrueUnit

example :
    Game.succProbability
      (doubleShareGuessGame (fun _ => params3) (fun _ => by simpa using h2t3)
        (fun _ => authCoalition)
        (fun _ => doubleShareReconstructGuesser params3 authCoalition) 0) = 1 :=
  succProbability_doubleShareGuessGame_reconstruct_eq_one
    (fun _ => params3) (fun _ => by simpa using h2t3) (fun _ => authCoalition) 0 hAuth

example :
    ¬ Game.SuccWithin
      (doubleShareGuessGame (fun _ => params3) (fun _ => by simpa using h2t3)
        (fun _ => authCoalition))
      anyAuthGuess (fun _ _ => (9 / 10 : ℝ≥0)) :=
  not_doubleShareGuess_succWithin_of_authorized
    (fun _ => params3) (fun _ => by simpa using h2t3) (fun _ => authCoalition)
    anyAuthGuess (fun _ _ => (9 / 10 : ℝ≥0)) 0 () hAuth trivial (by
      rw [← NNReal.coe_lt_coe]
      push_cast
      norm_num)

example (S : ProbComp (authCoalition → DoubleShare (ZMod 7))) :
    Game.advantage
      (doubleShareRealJointGame (fun _ => params3) (fun _ => by simpa using h2t3)
        (fun _ => authCoalition) (fun _ => doubleShareJointReconstructTest params3 authCoalition) 0)
      (doubleShareIdealJointGame (fun _ => authCoalition) (fun _ => S)
        (fun _ => doubleShareJointReconstructTest params3 authCoalition) 0) =
      1 - (7 : ℝ≥0)⁻¹ := by
  simpa using advantage_doubleShareJoint_reconstruct_of_authorized
    (fun _ => params3) (fun _ => by simpa using h2t3) (fun _ => authCoalition)
    (fun _ => S) 0 hAuth

example (S : ProbComp (authCoalition → DoubleShare (ZMod 7))) :
    ¬ Game.IndistinguishableWithin
      (doubleShareRealJointGame (fun _ => params3) (fun _ => by simpa using h2t3)
        (fun _ => authCoalition))
      (doubleShareIdealJointGame (fun _ => authCoalition) (fun _ => S))
      anyAuthFProd (fun _ _ => (4 / 5 : ℝ≥0)) :=
  not_doubleShareSim_indistinguishableWithin_of_authorized
    (fun _ => params3) (fun _ => by simpa using h2t3) (fun _ => authCoalition) (fun _ => S)
    anyAuthFProd (fun _ _ => (4 / 5 : ℝ≥0)) 0 () hAuth trivial (by
      rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by
        rw [← NNReal.coe_le_coe]
        push_cast
        norm_num)]
      push_cast
      norm_num)

example :
    Game.advantage
      (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => authCoalition)
        (fun _ => 0) (fun _ => 0) (fun _ => dn07MulInput2ReconstructTest params3 authCoalition 0) 0)
      (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => authCoalition)
        (fun _ => 0) (fun _ => 1)
        (fun _ => dn07MulInput2ReconstructTest params3 authCoalition 0) 0) = 1 :=
  advantage_dn07MulSharedInputReal_eq_one
    (fun _ => params3) (fun _ => h2t3) (fun _ => authCoalition)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) 0 hAuth (by decide)

example :
    ¬ Game.IndistinguishableWithin
      (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => authCoalition)
        (fun _ => 0) (fun _ => 0))
      (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => authCoalition)
        (fun _ => 0) (fun _ => 1))
      (anyMulJoint authCoalition) (fun _ _ => (9 / 10 : ℝ≥0)) :=
  not_dn07MulSharedInputReal_indistinguishableWithin_of_authorized
    (fun _ => params3) (fun _ => h2t3) (fun _ => authCoalition)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1)
    (anyMulJoint authCoalition) (fun _ _ => (9 / 10 : ℝ≥0)) 0 () hAuth (by decide) trivial (by
      rw [← NNReal.coe_lt_coe]
      push_cast
      norm_num)

example
    (S : (Fin 3 → ZMod 7) → ProbComp ((i : authCoalition) → PartyView (fun _ => ZMod 7 × ZMod 7)
      (fun _ => Unit) (dn07MulSchedule (ZMod 7) 3) i)) :
    ¬ (Game.IndistinguishableWithin
        (dn07MulSharedInputOutputSimGame (fun _ => params3) (fun _ => authCoalition) (fun _ => S)
          (fun _ => 0) (fun _ => 0))
        (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => authCoalition)
          (fun _ => 0) (fun _ => 0))
        (anyMulJoint authCoalition) (fun _ _ => (2 / 5 : ℝ≥0)) ∧
      Game.IndistinguishableWithin
        (dn07MulSharedInputOutputSimGame (fun _ => params3) (fun _ => authCoalition) (fun _ => S)
          (fun _ => 0) (fun _ => 1))
        (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => authCoalition)
          (fun _ => 0) (fun _ => 1))
        (anyMulJoint authCoalition) (fun _ _ => (2 / 5 : ℝ≥0))) :=
  not_dn07MulSharedInput_indistinguishableWithin_of_authorized
    (fun _ => params3) (fun _ => h2t3) (fun _ => authCoalition) (fun _ => S)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1)
    (anyMulJoint authCoalition) (fun _ _ => (2 / 5 : ℝ≥0)) 0 () hAuth (by decide) (by decide)
    trivial (by
      rw [← NNReal.coe_lt_coe]
      push_cast
      norm_num)

example : Shamir.Params (ZMod 5) (Fin 2) := paramsTwoOne (ZMod 5) h2_5

example : MultiOracleWorld (doubleShareSpec (ZMod 5) 2) := zeroDoubleShareWorld (ZMod 5)

example : Game.succProbability (dn07MulTwoOneFailureGame (F := fun _ => ZMod 5) (fun _ => h2_5) 0) =
    1 :=
  succProbability_dn07MulTwoOneFailureGame_eq_one (fun _ => h2_5) 0

example :
    ¬ Game.SuccWithin (fun _ κ => dn07MulTwoOneFailureGame (F := fun _ => ZMod 5) (fun _ => h2_5) κ)
      anyTrueUnit (fun _ _ => (9 / 10 : ℝ≥0)) :=
  not_dn07MulTwoOneFailure_succWithin_lt (fun _ => h2_5) anyTrueUnit (fun _ _ => (9 / 10 : ℝ≥0))
    0 () trivial (by
      rw [← NNReal.coe_lt_coe]
      push_cast
      norm_num)

end ConcreteZMod7AndZMod5

end CslibFrontierTests.Crypto.ConcreteMpcDamgardNielsen
