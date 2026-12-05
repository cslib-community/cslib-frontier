/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.BeaverSquaring.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.DaBit.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.OTCombiner.Concrete

/-!
# Checked concrete security and attack witnesses for OT combiners, `daBit`, and Beaver squaring

Finite instantiations with zero refutable assumptions exercising:
- `CslibFrontier/Crypto/Protocols/MPC/OTCombiner/Concrete.lean`: `0`-error privacy and
  input-indistinguishability of `robust23OTBatchProtocol` under a single `.bothLeaky` fault over
  `ZMod 2` and `ZMod 7`, concrete impossibility lifts for `rcOfSCProtocol`,
  `senderBatchOTCombiner`, and `scOfRCProtocol`, and exact `1`-advantage oracle leakage attacks;
- `CslibFrontier/Crypto/Protocols/MPC/DaBit/Concrete.lean`: `0`-error `b2aProtocol` privacy and
  correctness over `ZMod 5` (`m = 3`), `daBit`/`edaBit` share uniformity, `ZMod 16` power-of-two
  masking, `2⁻ˢ` statistical hiding over `ZMod 17`, and exact `1` (no-slack) and `1 / 2` (tight)
  range-attack refutations over `ZMod 5`;
- `CslibFrontier/Crypto/Protocols/MPC/BeaverSquaring/Concrete.lean`: `0`-error
  `beaverSquareProtocol` privacy and correctness over `ZMod 5`, `2 / 7` squaring-sacrifice soundness
  and sharpness over `ZMod 7`, `0`-error `randBitOfSquare` uniformity vs `1 / 2` root-leakage and
  constant-bit attacks, and `1 / 7` SPDZ MAC-forgery soundness vs `1`-probability leaked-`alpha`
  forgery.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.ConcreteMpcCombinerDaBitSquaring

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.BeaverSquaring Cslib.Crypto.Protocols.MPC.SPDZ
open scoped NNReal

/-! ### 1. OT Combiners (`ZMod 2`, `ZMod 7`, `Fin 3`) -/

/-- Concrete `0`-error `Game.IndistinguishableWithin` privacy for `robust23OTBatchProtocol` over
`ZMod 7` (`k = 2`) with a `.bothLeaky` fault at `idx : Fin 3`. -/
theorem ot_robust23_concrete_privacy_zmod7 (idx : Fin 3) :
    let mode : Fin 3 → OTLeakage := fun j => if j = idx then .bothLeaky else .ideal
    ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ I), ∀ I x,
      Game.IndistinguishableWithin
        (otJointIdealGame (batchOTFunctionality 2 (ZMod 7)) I (S I) x)
        (otJointRealGame (robust23OTBatchProtocol 2 (ZMod 7)) (otBehaviorWorld 2 (ZMod 7) mode) I x)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro mode
  refine indistinguishableWithin_robust23OTBatchProtocol 2 (ZMod 7) mode ?_
    (fun _ (_ : ℕ) (_ : Unit) _ => True)
  intro i j hij
  by_cases hi : i = idx <;> by_cases hj : j = idx
  · exact absurd (hi.trans hj.symm) hij
  · exact Or.inr (by simp [mode, hj])
  · exact Or.inl (by simp [mode, hi])
  · exact Or.inl (by simp [mode, hi])

/-- Real-vs-real `0`-error input privacy for `robust23OTBatchProtocol` over `ZMod 2` (`k = 1`,
corrupt receiver `{1}`): changing the unchosen sender message `true` preserves `0`-error
indistinguishability. -/
theorem ot_robust23_input_indistinguishable_zmod2 :
    let mode : Fin 3 → OTLeakage := fun j => if j = 0 then .bothLeaky else .ideal
    let x₀ : (i : Fin 2) → (batchOTSpec 1 (ZMod 2)).Query () i :=
      Fin.cases (fun _ _ => (0 : ZMod 2)) (fun _ _ => false)
    let x₁ : (i : Fin 2) → (batchOTSpec 1 (ZMod 2)).Query () i :=
      Fin.cases (fun _ b => if b then (1 : ZMod 2) else 0) (fun _ _ => false)
    Game.IndistinguishableWithin
      (otJointRealGame (robust23OTBatchProtocol 1 (ZMod 2)) (otBehaviorWorld 1 (ZMod 2) mode)
        ({1} : Finset (Fin 2)) x₀)
      (otJointRealGame (robust23OTBatchProtocol 1 (ZMod 2)) (otBehaviorWorld 1 (ZMod 2) mode)
        ({1} : Finset (Fin 2)) x₁)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro mode x₀ x₁
  refine inputIndistinguishableWithin_robust23OTBatchProtocol 1 (ZMod 2) mode
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [mode])
    ({1} : Finset (Fin 2)) (fun _ _ _ => True) ?_ ?_
  · funext ⟨i, hi⟩
    have hi1 : i = 1 := by simpa using hi
    subst hi1
    rfl
  · funext s
    fin_cases s <;> rfl

/-- Concrete impossibility lifts and `1`-advantage oracle leakage separations over `ZMod 2`. -/
theorem ot_impossibility_and_leaky_oracle_witnesses :
    (¬ ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ I), ∀ I x,
      Game.IndistinguishableWithin
        (otJointIdealGame (batchOTFunctionality 1 (ZMod 2)) I (S I) x)
        (otJointRealGame (rcOfSCProtocol 1 (ZMod 2))
          (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) I x)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0)) ∧
    (¬ ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ I), ∀ I x,
      Game.IndistinguishableWithin
        (otJointIdealGame (batchOTFunctionality 1 (ZMod 2)) I (S I) x)
        (otJointRealGame (senderBatchOTCombiner Bool false true 1 (ZMod 2))
          (otBehaviorWorld 1 (ZMod 2) (fun _ => .senderLeaky)) I x)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0)) ∧
    (¬ ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ I), ∀ I x,
      Game.IndistinguishableWithin
        (otJointIdealGame (batchOTFunctionality 1 (ZMod 2)) I (S I) x)
        (otJointRealGame (scOfRCProtocol 1 (ZMod 2))
          (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) I x)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0)) ∧
    (¬ Game.IndistinguishableWithin
      (candidateOTChoiceBitGame .receiverLeaky false)
      (candidateOTChoiceBitGame .receiverLeaky true)
      (fun _ (_ : Unit) D => D = leakyChoiceDistinguisher) (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    (¬ Game.IndistinguishableWithin
      (candidateOTSenderTableGame .senderLeaky 0)
      (candidateOTSenderTableGame .senderLeaky 1)
      (fun _ (_ : Unit) D => D = leakySenderTableDistinguisher) (fun _ _ => (1 / 2 : ℝ≥0))) :=
  ⟨not_indistinguishableWithin_rcOfSCProtocol (fun _ _ (_ : Unit) _ => True)
     fun I a => ⟨0, (), trivial⟩,
   not_indistinguishableWithin_senderBatchOTCombiner (fun _ => .senderLeaky) rfl rfl
     (fun _ _ (_ : Unit) _ => True) fun I a => ⟨0, (), trivial⟩,
   not_indistinguishableWithin_scOfRCProtocol (fun _ _ (_ : Unit) _ => True)
     fun I a => ⟨0, (), trivial⟩,
   not_candidateOTChoiceBitGame_indistinguishableWithin (mode := .receiverLeaky) rfl
     (n := 0) (r := ()) rfl (by norm_num),
   not_candidateOTSenderTableGame_indistinguishableWithin (mode := .senderLeaky) rfl
     (n := 0) (r := ()) rfl (by norm_num)⟩

/-! ### 2. `daBit` and `edaBit` (`ZMod 5`, `ZMod 16`, `ZMod 17`) -/

/-- Concrete `B2A` `0`-error privacy, share uniformity, exact `ZMod 16` masking, `2⁻²` statistical
hiding over `ZMod 17`, and exact range attacks over `ZMod 5`. -/
theorem dabit_and_edabit_concrete_witnesses :
    (∀ (x : Fin 3 → ZMod 2),
      Game.IndistinguishableWithin (b2aJointIdealGame 5 3 ({0, 1} : Finset (Fin 3)) x)
        (b2aJointRealGame 5 3 ({0, 1} : Finset (Fin 3)) x)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin (b2aWrongSumGame 5 3 x) (fun _ (_ : Unit) _ => True) (fun _ _ => 0)) ∧
    Game.SuccWithin
      (b2aAuthShareBadGame 5 3 (2 : ZMod 5) true false ⟨0, fun _ => 0, fun _ => 0⟩)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin (daBitSharesRealGame 5 3 ({0, 1} : Finset (Fin 3)))
      (daBitSharesIdealGame 5 3 ({0, 1} : Finset (Fin 3)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin (edaBitSharesRealGame 17 2 3 ({0, 1} : Finset (Fin 3)))
      (edaBitSharesIdealGame 17 2 3 ({0, 1} : Finset (Fin 3)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin (edaBitMaskPowTwoRealGame 4 (5 : ZMod 16))
      (edaBitMaskPowTwoIdealGame 4) (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin (edaBitMaskRealGame 17 (1 + 2) 1) (edaBitMaskZeroGame 17 (1 + 2))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹ ^ 2) ∧
    (¬ Game.IndistinguishableWithin (edaBitMaskRealGame 5 1 2) (edaBitMaskZeroGame 5 1)
      (fun _ (_ : Unit) D => D = floodRangeDistinguisher 5 1) (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    (¬ Game.IndistinguishableWithin (edaBitMaskRealGame 5 1 1) (edaBitMaskZeroGame 5 1)
      (fun _ (_ : Unit) D => D = floodRangeDistinguisher 5 1) (fun _ _ => (1 / 3 : ℝ≥0))) := by
  have hI : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  refine ⟨fun x => ⟨indistinguishableWithin_b2aProtocol 5 3 ({0, 1} : Finset (Fin 3)) hI
      (fun _ (_ : Unit) _ => True) x,
    succWithin_b2aWrongSumGame 5 3 x (fun _ (_ : Unit) _ => True)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine succWithin_b2aAuthShareBadGame (q := 5) (m := 3) (alpha := 2) true false ?_ ?_ _
    · simp [AuthShare.Valid, AuthShare.secret, AuthShare.macSum]
    · simp [AuthShare.secret]
  · exact indistinguishableWithin_daBitShares 5 3 ({0, 1} : Finset (Fin 3)) hI _
  · exact indistinguishableWithin_edaBitShares 17 2 3 ({0, 1} : Finset (Fin 3)) hI _
  · exact indistinguishableWithin_edaBitMaskPowTwo 4 5 _
  · exact indistinguishableWithin_edaBitMask_inv_pow (q := 17) (k := 1) (s := 2) (x := 1)
      (by decide) _
  · exact not_edaBitMask_indistinguishableWithin_noSlack (q := 5) (len := 1) (x := 2)
      (by decide) (by decide) (n := 0) (r := ()) rfl (by norm_num)
  · exact not_edaBitMask_indistinguishableWithin_tight (q := 5) (len := 1) (x := 1)
      (by decide) (by decide) (n := 0) (r := ()) rfl (by norm_num)

/-! ### 3. Beaver Squaring, Sacrifice, `randBitOfSquare`, and SPDZ MAC Forgery (`ZMod 5`, `ZMod 7`)
-/

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete `beaverSquareProtocol` (`ZMod 5`), squaring sacrifice (`ZMod 7`), `randBitOfSquare`
uniformity vs `1 / 2` attacks, and `1 / 7` MAC-forgery soundness vs leaked-key `1` attack. -/
theorem beaver_squaring_and_spdz_concrete_witnesses :
    (∀ (x : Fin 3 → ZMod 5),
      Game.IndistinguishableWithin (beaverSquareJointIdealGame 5 3 ({0} : Finset (Fin 3)) x)
        (beaverSquareJointRealGame 5 3 ({0} : Finset (Fin 3)) x)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin (beaverSquareWrongSumGame 5 3 x) (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (maskedSquareOpeningRealGame 5 3 x)
        (maskedSquareOpeningIdealGame 5) (fun _ (_ : Unit) _ => True) (fun _ _ => 0)) ∧
    Game.IndistinguishableWithin (squareSharesRealGame 5 3 ({0} : Finset (Fin 3)))
      (squareSharesIdealGame 5 3 ({0} : Finset (Fin 3)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.SuccWithin (squareSacrificeCheatGame 7 (1 : ZMod 7) (2 : ZMod 7))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 2 / 7) ∧
    (¬ Game.SuccWithin (squareSacrificeTestGame 7 1 1)
      (fun _ (_ : Unit) A => A = ()) (fun _ _ => (1 / 7 : ℝ≥0))) ∧
    Game.IndistinguishableWithin (unitSquareAndRandBitRealGame 7)
      (unitSquareAndRandBitIdealGame 7) (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin (randBitOfSquareRealGame 7)
      (randBitOfSquareIdealGame 7) (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    (¬ Game.IndistinguishableWithin (randBitRootLeakRealGame 7) (randBitRootLeakIdealGame 7)
      (fun _ (_ : Unit) D => D = randBitRootLeakDistinguisher 7) (fun _ _ => (1 / 4 : ℝ≥0))) ∧
    (¬ Game.IndistinguishableWithin (randBitConstOneGame 7) (randBitOfSquareIdealGame 7)
      (fun _ (_ : Unit) D => D = randBitConstBitDistinguisher 7) (fun _ _ => (1 / 4 : ℝ≥0))) ∧
    Game.SuccWithin (randBitAuthShareBadGame 7 3 3 2 0 ⟨0, fun _ => 0, fun _ => 0⟩)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.SuccWithin (spdzMacForgeGame 7) (fun _ (_ : Unit) _ => True) (fun _ _ => (7 : ℝ≥0)⁻¹) ∧
    (¬ Game.SuccWithin (spdzMacForgeGame 7)
      (fun _ (_ : Unit) F => F = constMacForger 7 1 0) (fun _ _ => (1 / 8 : ℝ≥0))) ∧
    (¬ Game.SuccWithin
      (spdzLeakedAlphaForgeGame (fun _ => (⟨0, fun _ => 0, fun _ => 0⟩ : AuthShare 7 3)) 0)
      (fun _ (_ : Unit) F => F = knownAlphaMacForger 7) (fun _ _ => (1 / 2 : ℝ≥0))) := by
  have hI : ({0} : Finset (Fin 3)) ≠ Finset.univ := by decide
  refine ⟨fun x => ⟨indistinguishableWithin_beaverSquareProtocol 5 3 ({0} : Finset (Fin 3)) hI
      (fun _ (_ : Unit) _ => True) x,
    succWithin_beaverSquareWrongSumGame 5 3 x (fun _ (_ : Unit) _ => True),
    indistinguishableWithin_maskedSquareOpening 5 3 x (fun _ (_ : Unit) _ => True)⟩,
    indistinguishableWithin_squareShares 5 3 ({0} : Finset (Fin 3)) hI _,
    succWithin_squareSacrificeCheatGame (q := 7) (by decide) 2 _,
    not_squareSacrificeTest_succWithin_lt (q := 7) (by decide) (n := 0) (r := ()) rfl
      (by norm_num),
    indistinguishableWithin_unitSquareAndRandBit (q := 7) (by decide) _,
    indistinguishableWithin_randBitOfSquare (q := 7) (by decide) _,
    not_randBitRootLeak_indistinguishableWithin (q := 7) (n := 0) (r := ()) rfl (by norm_num),
    not_randBitConstBit_indistinguishableWithin (q := 7) (n := 0) (r := ()) rfl (by norm_num),
    ?_,
    succWithin_spdzMacForgeGame (q := 7) _,
    not_spdzMacForge_succWithin_lt (q := 7) (n := 0) (r := ()) rfl (by norm_num),
    ?_⟩
  · refine succWithin_randBitAuthShareBadGame (q := 7) (m := 3) (alpha := 3) (c := 2) (u := 0)
      ?_ ?_ _
    · simp [AuthShare.Valid, AuthShare.secret, AuthShare.macSum]
    · simp [AuthShare.secret]
  · refine not_spdzLeakedAlphaForge_succWithin (q := 7) (m := 3)
      (fun _ => ⟨0, fun _ => 0, fun _ => 0⟩) ?_ 0 (n := 0) (r := ()) rfl (by norm_num)
    intro alpha
    simp [AuthShare.Valid, AuthShare.secret, AuthShare.macSum]

end CslibFrontierTests.Crypto.ConcreteMpcCombinerDaBitSquaring
