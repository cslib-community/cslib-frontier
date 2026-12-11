/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Crypto.Protocols.MPC.DamgardNielsenConcrete
import Mathlib.Algebra.Field.ZMod

/-!
# Checked Concrete Security Tests for Damgård–Nielsen MPC

Exercises all concrete bounds, protocol evaluations, and sharp threshold-violation separations from
`CslibFrontier.Crypto.Protocols.MPC.DamgardNielsenConcrete` over `ZMod 7` (`m = 3, t = 1`) and
`ZMod 5` (`m = 2, t = 1`) with genuine finite-domain Turing-machine halting-time predicates
(`WithinViewTime` built on `ComputesInTimeOn`, paired with `0`-step negative admissibility
witnesses) and non-vacuous step-budget predicates (`positiveSteps`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteMpcDamgardNielsen

open Cslib Cslib.Crypto Cslib.Crypto.Game Cslib.Probability
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.DamgardNielsen
open Cslib.Crypto.Protocols.SecretSharing
open Turing.MultiTapeTM
open scoped NNReal

section ConcreteZMod7AndZMod5

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private instance {m : ℕ} {spec : MultiOracleSpec} {In Coins : Fin m → Type}
    {sc : Schedule m spec} {i : Fin m} [Finite (In i)] [Finite (Coins i)]
    [Finite (sc.Received i)] : Finite (PartyView In Coins sc i) :=
  Finite.of_equiv (In i × Coins i × sc.Received i)
    { toFun := fun ⟨x, c, r⟩ => ⟨x, c, r⟩
      invFun := fun ⟨x, c, r⟩ => ⟨x, c, r⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

private theorem finite_schedule_received {m : ℕ} {spec : MultiOracleSpec} :
    ∀ (sc : Schedule m spec) (i : Fin m), (∀ r ∈ sc, Finite (r.Received i)) →
      Finite (Schedule.Received sc i)
  | [], _, _ => by dsimp only [Schedule.Received]; infer_instance
  | r :: sc, i, h =>
    haveI := h r (by simp)
    haveI := finite_schedule_received sc i fun r' hr' => h r' (by simp [hr'])
    inferInstanceAs (Finite (r.Received i × Schedule.Received sc i))

private theorem nonempty_schedule_received {m : ℕ} {spec : MultiOracleSpec} :
    ∀ (sc : Schedule m spec) (i : Fin m), (∀ r ∈ sc, Nonempty (r.Received i)) →
      Nonempty (Schedule.Received sc i)
  | [], _, _ => ⟨()⟩
  | r :: sc, i, h =>
    ⟨⟨Classical.choice (h r (by simp)),
      Classical.choice (nonempty_schedule_received sc i fun r' hr' => h r' (by simp [hr']))⟩⟩

private instance {I : Finset (Fin 3)} {i : I} :
    Finite ((dn07MulSchedule (ZMod 7) 3).Received i.val) :=
  finite_schedule_received (dn07MulSchedule (ZMod 7) 3) i.val fun r hr => by
    simp only [dn07MulSchedule, List.mem_cons, allToAllSchedule, msgSchedule, List.mem_map] at hr
    rcases hr with rfl | ⟨_, _, rfl⟩
    · dsimp only [Round.Received]; infer_instance
    · dsimp only [Round.Received]; infer_instance

private def WithinViewTime {V Out : Type} (encIn : V ↪ List Bool) (encOut : Out ↪ List Bool)
    (n t : ℕ) (adv : ℕ → V → ProbComp Out) : Prop :=
  ∃ T : ℕ → ℕ, T n ≤ t ∧ ∀ κ, ComputesInTimeOn encIn encOut (fun _ => T κ) (adv κ)

private theorem withinViewTime_of_finite {V Out : Type} [Finite V]
    (encIn : V ↪ List Bool) (encOut : Out ↪ List Bool)
    (adv : ℕ → V → ProbComp Out) (f : V → Out) (h : ∀ κ v, adv κ v = pure (f v)) :
    ∃ c : ℕ, ∀ κ, WithinViewTime encIn encOut κ c adv := by
  obtain ⟨c, hc⟩ := computableInTimeAndSpace_of_finite (encIn := encIn) (encOut := encOut) f
  exact ⟨c, fun _ => ⟨fun _ => c, le_rfl, fun κ =>
    hc.computesInTimeOn.congr fun v => congrArg ProbComp.eval (h κ v).symm⟩⟩

private theorem not_withinViewTime_zero_bool {V : Type} (encIn : V ↪ List Bool)
    (adv : ℕ → V → ProbComp Bool) (v₀ : V) :
    ¬ WithinViewTime encIn encBool 0 0 adv := by
  rintro ⟨T, hT, hcomp⟩
  have hnonempty := ((adv 0 v₀).eval.support_nonempty)
  obtain ⟨b, hb⟩ := hnonempty
  have hlen := (hcomp 0).length_le v₀ hb
  have henc : (encBool b).length = 1 := by
    cases b <;> rfl
  omega

private def positiveSteps : ℕ → ℕ → Unit → Prop :=
  fun κ t _ => κ < t

private theorem positiveSteps_nonvacuous :
    positiveSteps 0 1 () ∧ ¬ positiveSteps 0 0 () := by
  simp [positiveSteps]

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

private noncomputable def zeroWorld3 : MultiOracleWorld (doubleShareSpec (ZMod 7) 3) :=
  fun _ _ => pure fun _ => ⟨0, 0⟩

/-! ### 1. Schedule length, protocol evaluation, and output distribution -/

private theorem schedule_and_eval_concrete :
    (dn07MulSchedule (ZMod 7) 3).length = 10 ∧
      Shamir.share params3 0 (2 * 3) ∈ (dn07MulOutputDist params3 (2 * 3)).support ∧
      ∀ r₁ r₂ : Shamir.Randomness params3, ∀ a b : ZMod 7,
        ((dn07MulProtocol params3).evalWith zeroWorld3 fun j =>
          (Shamir.share params3 r₁ a j, Shamir.share params3 r₂ b j)).map
            (fun res => Shamir.Polynomial.reconstruct params3.point res.2) =
          PMF.pure (a * b) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using dn07MulSchedule_length (ZMod 7) 3
  · rw [dn07MulOutputDist, PMF.mem_support_map_iff]
    exact ⟨0, by simp, rfl⟩
  · intro r₁ r₂ a b
    rw [evalWith_dn07MulProtocol]
    simp only [zeroWorld3, ProbComp.eval_pure, PMF.pure_map]
    congr 1
    have hmul :
        (fun j : Fin 3 =>
          dn07MulStep (Shamir.share params3 r₁ a j, Shamir.share params3 r₂ b j) (0 : ZMod 7)) =
          fun j => Shamir.share (doubleParams params3 ((Fintype.card_fin 3).symm ▸ h2t3))
            (Shamir.mulTailCoeffs a r₁ b r₂) (a * b) j := funext fun j => by
      simp only [dn07MulStep, sub_zero, Shamir.share]
      exact (Shamir.eval_sharingPolynomial_mul params3 r₁ r₂ a b j).symm
    have hrec :
        Shamir.Polynomial.reconstruct params3.point
          (fun j : Fin 3 =>
            dn07MulStep (Shamir.share params3 r₁ a j, Shamir.share params3 r₂ b j) 0) =
          a * b := by
      rw [hmul]
      exact Shamir.Polynomial.reconstruct_share_eq_secret
        (doubleParams params3 ((Fintype.card_fin 3).symm ▸ h2t3))
        (Shamir.mulTailCoeffs a r₁ b r₂) (a * b)
    have hout :
        (fun i : Fin 3 =>
          dn07MulFinish params3
            (fun j =>
              dn07MulStep (Shamir.share params3 r₁ a j, Shamir.share params3 r₂ b j) 0) 0) =
          fun i => Shamir.share params3 0 (a * b) i := funext fun i => by
      rw [dn07MulFinish, hrec]
      simp [Shamir.share, Shamir.Polynomial.sharingPolynomial_eval]
    rw [hout]
    exact Shamir.Polynomial.reconstruct_share_eq_secret params3 0 (a * b)

/-! ### 2. Single double-sharing security and tight guessing bound -/

private theorem single_doubleShare_tm_bounds :
    Game.IndistinguishableWithin
      (doubleShareRealJointGame (fun _ => params3) (fun _ => by simpa using h2t3)
        (fun _ => smallCoalition))
      (doubleShareIdealJointGame (fun _ => smallCoalition)
        (doubleShareUniformSim (fun _ => smallCoalition)))
      (WithinViewTime
        (encFinite (ZMod 7 × (smallCoalition → DoubleShare (ZMod 7)))) encBool)
      (fun _ _ => 0) ∧
      Game.SuccWithin
        (doubleShareGuessGame (fun _ => params3) (fun _ => by simpa using h2t3)
          (fun _ => smallCoalition))
        (WithinViewTime (encFinite (smallCoalition → DoubleShare (ZMod 7))) (encFinite (ZMod 7)))
        (fun _ _ => (7 : ℝ≥0)⁻¹) ∧
      ¬ Game.SuccWithin
          (doubleShareGuessGame (fun _ => params3) (fun _ => by simpa using h2t3)
            (fun _ => smallCoalition))
          (WithinViewTime (encFinite (smallCoalition → DoubleShare (ZMod 7)))
            (encFinite (ZMod 7)))
          (fun _ _ => (1 / 10 : ℝ≥0)) := by
  refine ⟨sampleDoubleShare_indistinguishableWithin _ _ _ (fun _ => hSmall) _, ?_, ?_⟩
  · simpa using doubleShareGuess_succWithin (fun _ => params3) (fun _ => by simpa using h2t3)
      (fun _ => smallCoalition) (fun _ => hSmall)
      (WithinViewTime (encFinite (smallCoalition → DoubleShare (ZMod 7))) (encFinite (ZMod 7)))
  · obtain ⟨c, hc⟩ := withinViewTime_of_finite
      (encFinite (smallCoalition → DoubleShare (ZMod 7))) (encFinite (ZMod 7))
      (fun _ => constGuesser7) (fun _ => (0 : ZMod 7)) (fun _ _ => rfl)
    refine Game.SuccWithin.not_of_lt 0 c (fun _ => constGuesser7) (hc 0) ?_
    rw [show Game.succProbability
        (doubleShareGuessGame (fun _ => params3) (fun _ => by simpa using h2t3)
          (fun _ => smallCoalition) (fun _ => constGuesser7) 0) = (7 : ℝ≥0)⁻¹ by
      simpa using succProbability_doubleShareGuessGame_eq_inv
        (fun _ => params3) (fun _ => by simpa using h2t3) (fun _ => smallCoalition)
        (fun _ => constGuesser7) 0 hSmall]
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num

/-! ### 3. Vandermonde extraction and batched double-sharing security -/

private theorem batch_and_vandermonde_tm_bounds :
    Game.IndistinguishableWithin
      (fun D κ =>
        ((dealWithCorrupt params3 h2t3 smallCoalition (fun _ => corruptShare3)).eval.map
          (vandermondeExtract params3)).bind fun sh => (D κ sh).eval)
      (fun D κ =>
        (sampleDoubleShareBatch params3 h2t3 (3 - params3.threshold)).eval.bind
          fun sh => (D κ sh).eval)
      (WithinViewTime (encFinite (Fin 2 → Fin 3 → DoubleShare (ZMod 7))) encBool)
      (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (sampleDoubleShareBatchRealJointGame (fun _ => params3) (fun _ => h2t3) (fun _ => 2)
          (fun _ => smallCoalition))
        (sampleDoubleShareBatchUniformJointGame (F := fun _ => ZMod 7) (m := fun _ => 3)
          (fun _ => 2) (fun _ => smallCoalition))
        (WithinViewTime
          (encFinite ((Fin 2 → ZMod 7) × (Fin 2 → smallCoalition → DoubleShare (ZMod 7))))
          encBool)
        (fun _ _ => 0) ∧
      Game.SuccWithin
        (batchDoubleShareCoordGuessGame (fun _ => params3) (fun _ => h2t3) (fun _ => 2)
          (fun _ => (0 : Fin 2)) (fun _ => smallCoalition))
        (WithinViewTime (encFinite (Fin 2 → smallCoalition → DoubleShare (ZMod 7)))
          (encFinite (ZMod 7)))
        (fun _ _ => (7 : ℝ≥0)⁻¹) ∧
      Game.SuccWithin
        (vandermondeExtractCoordGuessGame (fun _ => params3) (fun _ => h2t3)
          (fun _ => smallCoalition) (fun _ _ => corruptShare3) (fun _ => (0 : Fin 2)))
        (WithinViewTime (encFinite (Fin 2 → smallCoalition → DoubleShare (ZMod 7)))
          (encFinite (ZMod 7)))
        (fun _ _ => (7 : ℝ≥0)⁻¹) ∧
      Game.succProbability
          (batchDoubleShareCoordGuessGame (fun _ => params3) (fun _ => h2t3) (fun _ => 2)
            (fun _ => (0 : Fin 2)) (fun _ => smallCoalition) (fun _ => constBatchGuesser7) 0) =
          (7 : ℝ≥0)⁻¹ ∧
        ¬ Game.SuccWithin
            (vandermondeExtractCoordGuessGame (fun _ => params3) (fun _ => h2t3)
              (fun _ => smallCoalition) (fun _ _ => corruptShare3) (fun _ => (0 : Fin 2)))
            (WithinViewTime (encFinite (Fin 2 → smallCoalition → DoubleShare (ZMod 7)))
              (encFinite (ZMod 7)))
            (fun _ _ => (1 / 10 : ℝ≥0)) := by
  refine ⟨vandermondeExtract_indistinguishableWithin (fun _ => params3) (fun _ => h2t3)
      (fun _ => smallCoalition) (fun _ => hSmall) (fun _ _ => corruptShare3) _,
    sampleDoubleShareBatch_indistinguishableWithin (fun _ => params3) (fun _ => h2t3) (fun _ => 2)
      (fun _ => smallCoalition) (fun _ => hSmall) _,
    ?_, ?_, ?_⟩
  · simpa using batchDoubleShareCoordGuess_succWithin (fun _ => params3) (fun _ => h2t3)
      (fun _ => 2) (fun _ => (0 : Fin 2)) (fun _ => smallCoalition) (fun _ => hSmall) _
  · simpa using vandermondeExtractCoordGuess_succWithin (fun _ => params3) (fun _ => h2t3)
      (fun _ => smallCoalition) (fun _ => hSmall) (fun _ _ => corruptShare3) (fun _ => (0 : Fin 2))
      _
  · obtain ⟨c, hc⟩ := withinViewTime_of_finite
      (encFinite (Fin 2 → smallCoalition → DoubleShare (ZMod 7))) (encFinite (ZMod 7))
      (fun _ => constBatchGuesser7) (fun _ => (0 : ZMod 7)) (fun _ _ => rfl)
    refine ⟨?_, Game.SuccWithin.not_of_lt 0 c (fun _ => constBatchGuesser7) (hc 0) ?_⟩
    · simpa using succProbability_batchDoubleShareCoordGuessGame_eq_inv
        (fun _ => params3) (fun _ => h2t3) (fun _ => 2) (fun _ => (0 : Fin 2))
        (fun _ => smallCoalition) (fun _ => constBatchGuesser7) 0 hSmall
    · rw [show Game.succProbability
          (vandermondeExtractCoordGuessGame (fun _ => params3) (fun _ => h2t3)
            (fun _ => smallCoalition) (fun _ _ => corruptShare3) (fun _ => (0 : Fin 2))
            (fun _ => constBatchGuesser7) 0) = (7 : ℝ≥0)⁻¹ by
        simpa using succProbability_vandermondeExtractCoordGuessGame_eq_inv
          (fun _ => params3) (fun _ => h2t3) (fun _ => smallCoalition) (fun _ _ => corruptShare3)
          (fun _ => (0 : Fin 2)) (fun _ => constBatchGuesser7) 0 hSmall]
      rw [← NNReal.coe_lt_coe]
      push_cast
      norm_num

/-! ### 4. DN07 multiplication security and reconstruction correctness -/

private abbrev MulJointView (I : Finset (Fin 3)) : Type :=
  ((i : I) → PartyView (fun _ => ZMod 7 × ZMod 7) (fun _ => Unit)
    (dn07MulSchedule (ZMod 7) 3) i) × (Fin 3 → ZMod 7)

private theorem dn07Mul_tm_privacy_and_correctness
    (r₁ r₂ : Shamir.Randomness params3) (a b : ZMod 7) (xy : Fin 3 → ZMod 7 × ZMod 7) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ProbComp.eval (idealJoint (dn07MulFunctionality params3) smallCoalition
          (dn07MulSim params3 h2t3 smallCoalition) (fun j =>
            (Shamir.share params3 r₁ a j, Shamir.share params3 r₂ b j)) >>= D κ))
      (fun D κ =>
        ((dn07MulProtocol params3).realJoint (doubleShareWorld params3 h2t3) smallCoalition
          fun j => (Shamir.share params3 r₁ a j, Shamir.share params3 r₂ b j)).bind
          fun res => (D κ res).eval)
      (WithinViewTime (encFinite (MulJointView smallCoalition)) encBool) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (fun D κ =>
        ProbComp.eval (idealJoint (dn07MulFunctionality params3) smallCoalition
          (dn07MulSim params3 h2t3 smallCoalition) xy >>= D κ))
      (fun D κ =>
        ((dn07MulProtocol params3).realJoint (doubleShareWorld params3 h2t3) smallCoalition
          xy).bind fun res => (D κ res).eval)
      (WithinViewTime (encFinite (MulJointView smallCoalition)) encBool) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => smallCoalition)
        (fun _ => 2) (fun _ => 3))
      (dn07MulSharedInputOutputSimGame (fun _ => params3) (fun _ => smallCoalition)
        (fun _ => dn07MulSharedInputSim params3 h2t3 smallCoalition) (fun _ => 2) (fun _ => 3))
      (WithinViewTime (encFinite (MulJointView smallCoalition)) encBool) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => smallCoalition)
        (fun _ => 2) (fun _ => 3))
      (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => smallCoalition)
        (fun _ => 6) (fun _ => 1))
      (WithinViewTime (encFinite (MulJointView smallCoalition)) encBool) (fun _ _ => 0) ∧
    Game.SuccWithin
      (fun _ κ => dn07MulReconFailureGame (fun _ => params3) (fun _ => h2t3)
        (fun _ => r₁) (fun _ => r₂) (fun _ => 4) (fun _ => 5) κ)
      positiveSteps (fun _ _ => 0) :=
  ⟨dn07Mul_of_shares_indistinguishableWithin (fun _ => params3) (fun _ => h2t3)
      (fun _ => smallCoalition) (fun _ => r₁) (fun _ => r₂) (fun _ => a) (fun _ => b) _,
    dn07Mul_indistinguishableWithin (fun _ => params3) (fun _ => h2t3) (fun _ => h2t1_3)
      (fun _ => smallCoalition) (fun _ => xy) _,
    dn07MulSharedInput_sim_indistinguishableWithin (fun _ => params3) (fun _ => h2t3)
      (fun _ => smallCoalition) (fun _ => hSmall) (fun _ => 2) (fun _ => 3) _,
    dn07MulSharedInput_indistinguishableWithin (fun _ => params3) (fun _ => h2t3)
      (fun _ => smallCoalition) (fun _ => hSmall) (fun _ => 2) (fun _ => 3) (fun _ => 6)
      (fun _ => 1) (fun _ => by decide) _,
    dn07MulReconFailure_succWithin (fun _ => params3) (fun _ => h2t3) (fun _ => r₁) (fun _ => r₂)
      (fun _ => 4) (fun _ => 5) positiveSteps⟩

/-! ### 5. Sharp above-threshold separations (`I.card = t + 1`) and `2 * t ≥ m` witness -/

private theorem authorized_doubleShare_tm_separations
    (S : ProbComp (authCoalition → DoubleShare (ZMod 7))) :
    ¬ WithinViewTime (encFinite (ZMod 7 × (authCoalition → DoubleShare (ZMod 7)))) encBool 0 0
        (fun _ => doubleShareJointReconstructTest params3 authCoalition) ∧
      ¬ Game.SuccWithin
          (doubleShareGuessGame (fun _ => params3) (fun _ => by simpa using h2t3)
            (fun _ => authCoalition))
          (WithinViewTime (encFinite (authCoalition → DoubleShare (ZMod 7)))
            (encFinite (ZMod 7)))
          (fun _ _ => (9 / 10 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
          (doubleShareRealJointGame (fun _ => params3) (fun _ => by simpa using h2t3)
            (fun _ => authCoalition))
          (doubleShareIdealJointGame (fun _ => authCoalition) (fun _ => S))
          (WithinViewTime (encFinite (ZMod 7 × (authCoalition → DoubleShare (ZMod 7)))) encBool)
          (fun _ _ => (4 / 5 : ℝ≥0)) := by
  classical
  obtain ⟨c₁, hc₁⟩ := withinViewTime_of_finite
    (encFinite (authCoalition → DoubleShare (ZMod 7))) (encFinite (ZMod 7))
    (fun _ => doubleShareReconstructGuesser params3 authCoalition)
    (fun v => Shamir.reconstruct params3 authCoalition fun i => (v i).degT)
    (fun _ _ => rfl)
  obtain ⟨c₂, hc₂⟩ := withinViewTime_of_finite
    (encFinite (ZMod 7 × (authCoalition → DoubleShare (ZMod 7)))) encBool
    (fun _ => doubleShareJointReconstructTest params3 authCoalition)
    (fun (secret, v) =>
      decide (Shamir.reconstruct params3 authCoalition (fun i => (v i).degT) = secret))
    (fun _ _ => rfl)
  refine ⟨not_withinViewTime_zero_bool
      (encFinite (ZMod 7 × (authCoalition → DoubleShare (ZMod 7))))
      (fun _ => doubleShareJointReconstructTest params3 authCoalition) (0, fun _ => 0),
    Game.SuccWithin.not_of_lt 0 c₁ _ (hc₁ 0) ?_,
    Game.IndistinguishableWithin.not_of_lt 0 c₂ _ (hc₂ 0) ?_⟩
  · rw [succProbability_doubleShareGuessGame_reconstruct_eq_one
      (fun _ => params3) (fun _ => by simpa using h2t3) (fun _ => authCoalition) 0 hAuth]
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  · rw [show Game.advantage
        (doubleShareRealJointGame (fun _ => params3) (fun _ => by simpa using h2t3)
          (fun _ => authCoalition)
          (fun _ => doubleShareJointReconstructTest params3 authCoalition) 0)
        (doubleShareIdealJointGame (fun _ => authCoalition) (fun _ => S)
          (fun _ => doubleShareJointReconstructTest params3 authCoalition) 0) =
        1 - (7 : ℝ≥0)⁻¹ by
      simpa using advantage_doubleShareJoint_reconstruct_of_authorized
        (fun _ => params3) (fun _ => by simpa using h2t3) (fun _ => authCoalition)
        (fun _ => S) 0 hAuth]
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by
      rw [← NNReal.coe_le_coe]
      push_cast
      norm_num)]
    push_cast
    norm_num

private theorem authorized_dn07Mul_tm_impossibility
    (S : (Fin 3 → ZMod 7) → ProbComp ((i : authCoalition) → PartyView (fun _ => ZMod 7 × ZMod 7)
      (fun _ => Unit) (dn07MulSchedule (ZMod 7) 3) i)) :
    ¬ WithinViewTime (encFinite (MulJointView authCoalition)) encBool 0 0
          (fun _ => dn07MulInput2ReconstructTest params3 authCoalition 0) ∧
      ¬ Game.IndistinguishableWithin
          (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => authCoalition)
            (fun _ => 0) (fun _ => 0))
          (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => authCoalition)
            (fun _ => 0) (fun _ => 1))
          (WithinViewTime (encFinite (MulJointView authCoalition)) encBool)
          (fun _ _ => (9 / 10 : ℝ≥0)) ∧
      ¬ (Game.IndistinguishableWithin
          (dn07MulSharedInputOutputSimGame (fun _ => params3) (fun _ => authCoalition) (fun _ => S)
            (fun _ => 0) (fun _ => 0))
          (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => authCoalition)
            (fun _ => 0) (fun _ => 0))
          (WithinViewTime (encFinite (MulJointView authCoalition)) encBool)
          (fun _ _ => (2 / 5 : ℝ≥0)) ∧
        Game.IndistinguishableWithin
          (dn07MulSharedInputOutputSimGame (fun _ => params3) (fun _ => authCoalition) (fun _ => S)
            (fun _ => 0) (fun _ => 1))
          (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => authCoalition)
            (fun _ => 0) (fun _ => 1))
          (WithinViewTime (encFinite (MulJointView authCoalition)) encBool)
          (fun _ _ => (2 / 5 : ℝ≥0))) := by
  classical
  obtain ⟨c, hc⟩ := withinViewTime_of_finite
    (encFinite (MulJointView authCoalition)) encBool
    (fun _ => dn07MulInput2ReconstructTest params3 authCoalition 0)
    (fun res => decide (Shamir.reconstruct params3 authCoalition (fun i => (res.1 i).input.2) = 0))
    (fun _ _ => rfl)
  let hneRecv : ∀ i : authCoalition,
      Nonempty ((dn07MulSchedule (ZMod 7) 3).Received i.val) := fun i =>
    nonempty_schedule_received (dn07MulSchedule (ZMod 7) 3) i.val fun r hr => by
      simp only [dn07MulSchedule, List.mem_cons, allToAllSchedule, msgSchedule, List.mem_map] at hr
      rcases hr with rfl | ⟨_, _, rfl⟩
      · dsimp only [Round.Received]; exact ⟨fun _ _ => 0⟩
      · dsimp only [Round.Received]; exact ⟨fun _ => 0⟩
  let dummyView : MulJointView authCoalition :=
    (fun i => ⟨(0, 0), (), Classical.choice (hneRecv i)⟩, fun _ => 0)
  have hadv := advantage_dn07MulSharedInputReal_eq_one
    (fun _ => params3) (fun _ => h2t3) (fun _ => authCoalition)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) 0 hAuth (by decide)
  refine ⟨not_withinViewTime_zero_bool (encFinite (MulJointView authCoalition))
      (fun _ => dn07MulInput2ReconstructTest params3 authCoalition 0) dummyView,
    Game.IndistinguishableWithin.not_of_lt 0 c _ (hc 0) ?_,
    Game.IndistinguishableWithin.not_of_agreeing_ideal_lt 0 c _ (hc 0) ?_ ?_⟩
  · rw [hadv]
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  · simp [dn07MulSharedInputOutputSimGame]
  · rw [hadv]
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num

private theorem dn07Mul_twoOne_concrete_failure :
    let p := paramsTwoOne (ZMod 5) h2_5
    p.point 0 = 1 ∧ p.point 1 = 2 ∧ ¬ 2 * p.threshold < 2 ∧
      ((dn07MulProtocol p).evalWith (zeroDoubleShareWorld (ZMod 5)) fun j =>
        (Shamir.share p (fun _ => 1) 1 j, Shamir.share p (fun _ => 1) 1 j)).map
          (fun res => Shamir.Polynomial.reconstruct p.point res.2) =
        PMF.pure (4 : ZMod 5) ∧
      ¬ Game.SuccWithin
          (fun _ κ => dn07MulTwoOneFailureGame (F := fun _ => ZMod 5) (fun _ => h2_5) κ)
          positiveSteps (fun _ _ => (9 / 10 : ℝ≥0)) := by
  let p := paramsTwoOne (ZMod 5) h2_5
  refine ⟨rfl, rfl, by decide, ?_, ?_⟩
  · rw [evalWith_dn07MulProtocol]
    simp only [zeroDoubleShareWorld, ProbComp.eval_pure, PMF.pure_map]
    congr 1
    have htail : ∀ (c x : ZMod 5),
        Polynomial.eval x (Shamir.Polynomial.tailPolynomial 1 (fun _ : Fin 1 => c)) = c := by
      intro c x
      have hdeg : (Shamir.Polynomial.tailPolynomial 1 (fun _ : Fin 1 => c)).degree ≤ 0 := by
        have hlt := Shamir.Polynomial.tailPolynomial_degree_lt 1 (fun _ : Fin 1 => c)
        cases hd : (Shamir.Polynomial.tailPolynomial 1 (fun _ : Fin 1 => c)).degree with
        | bot => exact bot_le
        | coe d =>
          rw [hd] at hlt
          exact WithBot.coe_le_coe.mpr (Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp hlt) |>.le)
      rw [Polynomial.eq_C_of_degree_le_zero hdeg, Polynomial.eval_C,
        Shamir.Polynomial.tailPolynomial_coeff 1 _ ⟨0, by decide⟩]
    have hmsgs :
        (fun j : Fin 2 =>
          dn07MulStep
            (Shamir.share p (fun _ => 1) 1 j, Shamir.share p (fun _ => 1) 1 j) 0) =
          fun j => Shamir.share p (fun _ : Fin 1 => (0 : ZMod 5)) (4 : ZMod 5) j := by
      ext j
      fin_cases j
      · simp only [dn07MulStep, Shamir.share, Shamir.Polynomial.sharingPolynomial_eval,
          htail, p, paramsTwoOne, ↓reduceIte]
        decide
      · simp only [dn07MulStep, Shamir.share, Shamir.Polynomial.sharingPolynomial_eval,
          htail, p, paramsTwoOne, Nat.one_ne_zero, ↓reduceIte]
        decide
    have hrecMsgs :
        Shamir.Polynomial.reconstruct p.point
          (fun j : Fin 2 =>
            dn07MulStep
              (Shamir.share p (fun _ => 1) 1 j, Shamir.share p (fun _ => 1) 1 j) 0) =
          (4 : ZMod 5) := by
      rw [hmsgs]
      exact Shamir.Polynomial.reconstruct_share_eq_secret p (fun _ : Fin 1 => (0 : ZMod 5)) 4
    have hout :
        (fun i : Fin 2 =>
          dn07MulFinish p
            (fun j : Fin 2 =>
              dn07MulStep
                (Shamir.share p (fun _ => 1) 1 j, Shamir.share p (fun _ => 1) 1 j) 0) 0) =
          fun i => Shamir.share p 0 (4 : ZMod 5) i := by
      ext i
      rw [dn07MulFinish, hrecMsgs]
      simp [Shamir.share, Shamir.Polynomial.sharingPolynomial_eval]
    rw [hout]
    exact Shamir.Polynomial.reconstruct_share_eq_secret p 0 4
  · exact Game.SuccWithin.not_of_lt 0 1 () positiveSteps_nonvacuous.1 (by
      rw [succProbability_dn07MulTwoOneFailureGame_eq_one (fun _ => h2_5) 0]
      rw [← NNReal.coe_lt_coe]
      push_cast
      norm_num)

end ConcreteZMod7AndZMod5

end CslibFrontierTests.Crypto.ConcreteMpcDamgardNielsen
