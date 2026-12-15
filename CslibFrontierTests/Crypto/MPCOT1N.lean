/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.MPC.GMW.FixedDDH
import CslibFrontier.Crypto.Protocols.MPC.OT1N
import CslibFrontier.Crypto.Protocols.MPC.OT1N.Concrete
import CslibFrontier.Crypto.Protocols.MPC.OTCombiner
import CslibFrontier.Crypto.Protocols.MPC.OTMultiplication
import CslibFrontier.Crypto.Protocols.MPC.OTPrecomputation
import CslibFrontier.Crypto.Protocols.MPC.SharedMul
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for OT-based MPC building blocks

Concrete evaluations and negative boundary witnesses for:
1. 1-out-of-`N` OT (`OT1N`) compatibility with `ot14Spec`/`ot14World` and branch-split checks.
2. `(2, 3)`-robust OT combiners (`AtMostOneFaulty` boundaries and leaky combiner failure).
3. Random-OT precomputation (`randomOTWorld` coupling and wrong-pad recovery failures).
4. OT-based multiplication (`otBitWidth`, truncated-width failure, Gilboa identity over primes and
   composite `ZMod 8`).
5. Fixed-group DDH-GMW concrete `receiverOracleRounds` counts (`9`, `27`, and empty coalition).
6. Concrete perturbation, Rabin-OT, plain-model DDH-OT compilation, and sharpness/necessity
   separations for `bcrOT1NProtocol`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCOT1N

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability

/-! ### 1. 1-out-of-`N` OT (`OT1N`) compatibility and branch splits -/

example : ot1NSpec 4 Bool = ot14Spec ∧ @ot1NAnswer 4 Bool = ot14Answer ∧
    ot1NWorld 4 Bool = ot14World ∧ ot1NFunctionality 4 Bool = ot14World () :=
  ⟨rfl, rfl, rfl, rfl⟩

example :
    let m : Fin 3 → ZMod 5 := ![2, 4, 1]
    let r : Fin 1 → ZMod 5 := ![3]
    bcrSenderQuery 0 m r = (2, 3) ∧ bcrSenderQuery 1 m r = (2, 4) ∧
      bcrReceiverOutput 0 (bcrReceiverRealAns m 0 r) = 2 ∧
      bcrReceiverOutput 1 (bcrReceiverRealAns m 1 r) = 4 ∧
      bcrReceiverOutput 2 (bcrReceiverRealAns m 2 r) = 1 ∧
      bcrReceiverOutput 0 (bcrReceiverRealAns (![true, false] : Fin 2 → Bool) 0 Fin.elim0) = true ∧
      bcrReceiverOutput 1 (bcrReceiverRealAns (![true, false] : Fin 2 → Bool) 1 Fin.elim0) =
        false := by decide

/-! ### 2. OT Combiners: `AtMostOneFaulty` and leakage boundaries -/

example (idx : Fin 3) :
    let mode : Fin 3 → OTLeakage := fun j => if j = idx then .bothLeaky else .ideal
    AtMostOneFaulty mode ∧
      (∃ S, PerfectSemiHonestPrivate (robust23OTBatchProtocol 2 (ZMod 7))
        (otBehaviorWorld 2 (ZMod 7) mode) (batchOTFunctionality 2 (ZMod 7)) S) := by
  intro mode
  have hfault : AtMostOneFaulty mode := fun i j hij => by
    fin_cases idx <;> fin_cases i <;> fin_cases j <;> simp [mode] at hij ⊢
  exact ⟨hfault, perfectSemiHonestPrivate_robust23OTBatchProtocol 2 (ZMod 7) mode hfault⟩

example :
    (¬ AtMostOneFaulty (Fin.cases .receiverLeaky (Fin.cases .bothLeaky (fun _ => .ideal)))) ∧
    (¬ AtMostOneFaulty (fun _ : Fin 3 => .senderLeaky)) ∧
    scLeakage .ideal .receiverLeaky = .receiverLeaky ∧
    rcLeakage .ideal .senderLeaky = .ideal ∧
    (¬ ∃ S, PerfectSemiHonestPrivate (senderBatchOTCombiner Bool false true 1 (ZMod 2))
      (otBehaviorWorld 1 (ZMod 2) (fun _ => .senderLeaky))
      (batchOTFunctionality 1 (ZMod 2)) S) ∧
    (¬ ∃ S, PerfectSemiHonestPrivate (senderBatchOTCombiner Bool false true 1 (ZMod 2))
      (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .bothLeaky else .senderLeaky))
      (batchOTFunctionality 1 (ZMod 2)) S) := by
  refine ⟨fun h => ?_, fun h => ?_, by decide, by decide,
    senderBatchOTCombiner_leaks_to_corrupt_receiver (fun _ => .senderLeaky) rfl rfl,
    senderBatchOTCombiner_leaks_to_corrupt_receiver
      (fun b => if b then .bothLeaky else .senderLeaky) rfl rfl⟩
  · have h01 := h 0 1 (by decide)
    change OTLeakage.receiverLeaky = .ideal ∨ OTLeakage.bothLeaky = .ideal at h01
    revert h01; decide
  · have h01 := h 0 1 (by decide); simp at h01

/-! ### 3. Random-OT precomputation coupling and wrong-pad boundaries -/

private def sampleM7 : Fin 2 → Bool → ZMod 7
  | ⟨0, _⟩, bit => if bit then 5 else 2
  | ⟨1, _⟩, bit => if bit then 6 else 1

private def sampleR7 : Fin 2 → Bool → ZMod 7
  | ⟨0, _⟩, bit => if bit then 4 else 3
  | ⟨1, _⟩, bit => if bit then 2 else 5

private def sampleC7 : Fin 2 → Bool := fun j => decide (j = 0)
private def sampleB7 : Fin 2 → Bool := fun _ => true

example :
    let w := ProbComp.eval (randomOTWorld 2 (ZMod 7) () (fun _ => ()))
    randomOTAnswer sampleR7 sampleB7 ∈ w.support ∧
      ∀ ans ∈ w.support, ans 0 = sampleR7 → (ans 1).fst = sampleB7 →
        ((ans 1).snd ≠ fun j => ans 0 j (!(ans 1).fst j)) ∧
          let u := otPrecompMaskPayload sampleM7 (ans 0)
            (otPrecompMaskChoice sampleC7 (ans 1).fst)
          otPrecompRecover u sampleC7 (ans 1).snd 0 = (5 : ZMod 7) ∧
            otPrecompRecover u sampleC7 (ans 1).snd 1 = (1 : ZMod 7) := by
  intro w; dsimp only [w]; rw [eval_randomOTWorld, randomOTDist]
  refine ⟨(PMF.mem_support_map_iff _ _ _).mpr
    ⟨(sampleR7, sampleB7), PMF.mem_support_uniformOfFintype _, rfl⟩, ?_⟩
  intro ans hans h0 h1
  obtain ⟨⟨r, b⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hans
  have hr : r = sampleR7 := by simpa [randomOTAnswer] using h0
  have hb : b = sampleB7 := by simpa [randomOTAnswer] using h1
  subst hr hb
  refine ⟨fun heq => ?_, by decide, by decide⟩
  have h0' : (randomOTAnswer sampleR7 sampleB7 1).snd 0 =
      sampleR7 0 (!(randomOTAnswer sampleR7 sampleB7 1).fst 0) := congrFun heq 0
  revert h0'; decide

example :
    let u := otPrecompMaskPayload sampleM7 sampleR7 (otPrecompMaskChoice sampleC7 sampleB7)
    otPrecompRecover u sampleC7 (fun _ => 0) 0 = (2 : ZMod 7) ∧
      otPrecompRecover u sampleC7 (fun _ => 0) 0 ≠ sampleM7 0 (sampleC7 0) ∧
      otPrecompRecover u sampleC7 (fun j => sampleR7 j (!sampleB7 j)) 0 = (6 : ZMod 7) ∧
      otPrecompRecover u sampleC7 (fun j => sampleR7 j (!sampleB7 j)) 0 ≠
        sampleM7 0 (sampleC7 0) := by decide

/-! ### 4. OT multiplication bit-width boundaries and Gilboa identity -/

example : otBitWidth 7 = 3 ∧ otBitWidth 17 = 5 ∧ otBitWidth 8 = 3 ∧
    (∀ bits : BitString 2, ((BitString.equivFin 2 bits : ℕ) : ZMod 7) ≠ (5 : ZMod 7)) ∧
    (let m7 : Fin 3 → ZMod 7 := ![2, 6, 1]
     let t := fun i => otMul2SenderPairs (4 : ZMod 7) m7 i (zmodToBits (5 : ZMod 7) i)
     (∑ i : Fin 3, m7 i) + (∑ i : Fin 3, t i) = (6 : ZMod 7)) ∧
    (let m8 : Fin 3 → ZMod 8 := ![1, 5, 3]
     let t := fun i => otMul2SenderPairs (4 : ZMod 8) m8 i (zmodToBits (6 : ZMod 8) i)
     (∑ i : Fin 3, m8 i) + (∑ i : Fin 3, t i) = (0 : ZMod 8)) := by decide

-- External `module` transparency check: Section-2 functionalities/protocols/simulators and
-- `shareMulFromOTSim`/`tripleFromOTMulSim` unfold cleanly without `import all`.
example (x : Fin 2 → ZMod 7) :
    otMul2Functionality 7 x = ProbComp.sampleAdditiveShares 2 (x 0 * x 1) ∧
    (∀ res ∈ ((otMul2Protocol 7).evalWith (batchOTWorld (otBitWidth 7) (ZMod 7)) x).support,
      res.2 0 + res.2 1 = x 0 * x 1) ∧
    (shareMulFromOTSim 7 ∅ (fun i => (Finset.notMem_empty _ i.property).elim)
        (fun i => (Finset.notMem_empty _ i.property).elim) =
      pure (fun i : (∅ : Finset (Fin 2)) => (Finset.notMem_empty _ i.property).elim)) ∧
    (ProbComp.eval
        (tripleFromOTMulSim 7 ∅ (fun i => (Finset.notMem_empty _ i.property).elim)
          (fun i => (Finset.notMem_empty _ i.property).elim)) =
      PMF.pure (fun i : (∅ : Finset (Fin 2)) => (Finset.notMem_empty _ i.property).elim)) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro res hres
    have hpriv := congrArg (PMF.map Prod.snd)
      (perfectSemiHonestPrivate_otMul2 7 (by decide) ∅ x)
    have hmem : res.2 ∈ (((otMul2Protocol 7).realJoint
        (batchOTWorld (otBitWidth 7) (ZMod 7)) ∅ x).map Prod.snd).support := by
      rw [Protocol.realJoint, PMF.map_comp, PMF.mem_support_map_iff]
      exact ⟨res, hres, rfl⟩
    rw [← hpriv] at hmem
    simp only [idealJoint, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map, PMF.bind_const, PMF.bind_pure, otMul2Functionality,
      ProbComp.mem_support_sampleAdditiveShares_iff, Fin.sum_univ_two] at hmem
    exact hmem
  · simp only [shareMulFromOTSim, Finset.notMem_empty, ↓reduceDIte]
    congr
    funext i
    exact (Finset.notMem_empty _ i.property).elim
  · simp only [tripleFromOTMulSim, shareMulFromOTSim, Finset.notMem_empty, ↓reduceDIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    congr
    funext i
    exact (Finset.notMem_empty _ i.property).elim

/-! ### 5. Fixed-group DDH-GMW concrete `receiverOracleRounds` counts -/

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

example :
    (receiverOracleRounds {1} (gmwGroupOTSchedule (ZMod 5) 2 1 1 twoPartyAndCircuit)).card = 9 ∧
    (receiverOracleRounds ∅ (gmwGroupOTSchedule (ZMod 5) 2 1 1 twoPartyAndCircuit)) = ∅ ∧
    (receiverOracleRounds {1} (gmwGroupOTSchedule (ZMod 5) 2 (1 + 1) 1
      (twoPartyMaskCircuit.comp (xorPreludeCircuit 2 1 1)))).card = 27 := by decide

/-! ### 6. Concrete perturbation, Rabin-OT, DDH-OT compilation, and separations -/

open scoped NNReal ENNReal

example :
    let W : ℕ → MultiOracleWorld (otSpec Bool) := fun _ => otBiasedWorld (1 / 16)
    let x : ℕ → (i : Fin 2) → (ot1NSpec 4 Bool).Query () i := fun _ => bcrZeroGenInput 2
    let D : ℕ → ((i : ({1} : Finset (Fin 2))) → PartyView ((ot1NSpec 4 Bool).Query ())
        (BCRCoins 2 Bool) (seqBatchOTSchedule 3 Bool) i) ×
        ((i : Fin 2) → (ot1NSpec 4 Bool).Answer () i) → ProbComp Bool :=
      fun _ => bcrBiasedWorldDist 2 {1}
    Game.advantage
        (bcrOT1NIdealGame (fun _ => 2) (fun _ => Bool) {1} x D 0)
        (bcrOT1NRealGame (fun _ => 2) (fun _ => Bool) W {1} x D 0) ≤
      3 * Real.toNNReal ((1 / 16 : ℚ) : ℝ) ∧
      ((3 * Real.toNNReal ((1 / 16 : ℚ) : ℝ) : ℝ≥0) : ℝ) < 1 := by
  intro W x D
  refine ⟨?_, ?_⟩
  · have h := bcrOT1N_worldPerturbation_indistinguishableWithin (fun _ => 2) (fun _ => Bool) W
      (fun _ => Real.toNNReal ((1 / 16 : ℚ) : ℝ))
      (fun _ => closeTo_otWorld_otBiasedWorld (by norm_num) (by norm_num))
      {1} x (fun _ (_ : Unit) _ => True)
    exact h 0 () D trivial
  · rw [NNReal.coe_mul, Real.coe_toNNReal _ (by norm_num)]
    norm_num

example :
    (Schedule.compose (fun _ => crepeauOTSchedule 18)
        (seqBatchOTSchedule (2 + 1) Bool)).oracleRounds = 162 ∧
      let x : ℕ → (i : Fin 2) → (ot1NSpec 4 Bool).Query () i := fun _ => bcrZeroGenInput 2
      let D : (n : ℕ) → ((i : ({1} : Finset (Fin 2))) → PartyView ((ot1NSpec 4 Bool).Query ())
          (Schedule.ComposedCoins (fun _ => CrepeauCoins 18) (BCRCoins 2 Bool)
            (seqBatchOTSchedule 3 Bool))
          (Schedule.compose (fun _ => crepeauOTSchedule 18)
            (seqBatchOTSchedule 3 Bool)) i) ×
          ((i : Fin 2) → (ot1NSpec 4 Bool).Answer () i) → ProbComp Bool :=
        fun _ r => pure (r.2 1)
      Game.advantage
          (bcrOT1NComposeIdealGame (fun _ => 2) (fun _ => Bool)
            (fun _ => crepeauOTSim 18) {1} x D 0)
          (bcrOT1NComposeRealGame (fun _ => 2) (fun _ => Bool) (fun _ => rabinOTWorld)
            (fun _ => crepeauOTProtocol 18) {1} x D 0) ≤
        3 * Real.toNNReal (2 * Real.exp (-(18 : ℝ) / 6)) ∧
      ((3 * Real.toNNReal (2 * Real.exp (-(18 : ℝ) / 6)) : ℝ≥0) : ℝ) < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [oracleRounds_bcrOT1NRabinOTSchedule]
  · exact bcrOT1NRabinOT_indistinguishableWithin (fun _ => 2) (fun _ => 18) {1}
      (fun _ => bcrZeroGenInput 2) (fun _ (_ : Unit) _ => True) 0 ()
      (fun _ r => pure (r.2 1)) trivial
  · have hexp1 : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hexp3 : (8 : ℝ) < Real.exp 3 := by
      have hpow : (2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr
      have h3 : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      linarith
    have hpos : 0 < Real.exp 3 := Real.exp_pos 3
    rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (by positivity)]
    have hneg : -(18 : ℝ) / 6 = -3 := by norm_num
    rw [hneg, Real.exp_neg]
    have hlt : 6 * (Real.exp 3)⁻¹ < 6 * (8 : ℝ)⁻¹ := by
      gcongr
    linarith

example :
    Negligible fun r =>
      semiHonestAdvantage (bcrOT1NRabinOTProtocol 2 r) rabinOTWorld (ot1NFunctionality 4 Bool)
        {1} (bcrOT1NRabinOTSim 2 r {1}) (bcrZeroGenInput 2) (fun r => pure (r.2 1)) :=
  negligible_bcrOT1NRabinOT_advantage 2 {1} (bcrZeroGenInput 2) (fun _ r => pure (r.2 1))

example :
    Game.IndistinguishableWithin
      (bcrOT1NComposeIdealGame (fun _ => 2) (fun _ => Bool)
        (fun _ => bitOTOfGroupOTSim (1 : ZMod 5)) {1} (fun _ => bcrZeroGenInput 2))
      (bcrOT1NComposeRealGame (fun _ => 2) (fun _ => Bool) (fun _ => otWorld (ZMod 5))
        (fun _ => bitOTOfGroupOT (1 : ZMod 5)) {1} (fun _ => bcrZeroGenInput 2))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  have h := bcrOT1NCompose_indistinguishableWithin_of_statistical (fun _ => 2) (fun _ => Bool)
    (fun _ => otWorld (ZMod 5)) (fun _ => bitOTOfGroupOT (1 : ZMod 5))
    (fun _ => bitOTOfGroupOTSim (1 : ZMod 5)) {1} (fun _ => bcrZeroGenInput 2) (fun _ => 0)
    (fun _ J q d =>
      (perfectSemiHonestPrivate_bitOTOfGroupOT
        (by decide : (1 : ZMod 5) ≠ 0)).semiHonestAdvantage_eq_zero J q d |>.le)
    (fun _ (_ : Unit) _ => True)
  simpa using h

example :
    let εDDH : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0 := fun n _ => 2 / 2 ^ n
    let B : Probability.ControlTime.ControlProfile := ⟨1, 1, fun n => n⟩
    ((bcrOT1NDDHConcreteBound {1} 2 εDDH 8 B : ℝ≥0) : ℝ) < 1 / 4 ∧
      ((bcrOT1NDDHConcreteBound {0} 2 εDDH 4 B : ℝ≥0) : ℝ) < 1 / 2 ∧
      bcrOT1NDDHConcreteBound ∅ 2 εDDH 0 B = 0 ∧
      bcrOT1NDDHConcreteBound Finset.univ 2 εDDH 0 B = 0 := by
  intro εDDH B
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [bcrOT1NDDHConcreteBound]
  · norm_num [bcrOT1NDDHConcreteBound]
  · have hne1 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
    have hne0 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
    simp [bcrOT1NDDHConcreteBound, hne1, hne0]
  · have hne1 : (Finset.univ : Finset (Fin 2)) ≠ {1} := by decide
    have hne0 : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
    simp [bcrOT1NDDHConcreteBound, hne1, hne0]

example :
    let setup : ℕ → PMF PrimeFieldGroups.PrimeDesc := fun _ => PMF.pure ⟨5, by decide⟩
    let x : ℕ → PrimeFieldGroups.PrimeDesc → (i : Fin 2) → (ot1NSpec 4 Bool).Query () i :=
      fun _ _ => bcrZeroGenInput 2
    Game.IndistinguishableWithin
        (gmwSetupIdealGame setup {0}
          (fun nSec d => bcrOT1NDDHProbSim PrimeFieldGroups.primeFields nSec d 2 {0})
          (fun _ => ot1NFunctionality 4 Bool) x)
        (gmwSetupRealGame setup
          (fun nSec d => bcrOT1NDDHProbProtocol PrimeFieldGroups.primeFields nSec d 2)
          (fun _ => noOracleWorld) {0} x)
        (fun _ (_ : Unit) _ => True) (fun nSec _ => (3 : ℝ≥0) * (2 / 2 ^ nSec)) ∧
      ((3 * (2 / 2 ^ 4 : ℝ≥0) : ℝ≥0) : ℝ) < 1 / 2 ∧
      Negligible (fun nSec =>
        setupSemiHonestAdvantage (setup nSec)
          (fun d => bcrOT1NDDHProbProtocol PrimeFieldGroups.primeFields nSec d 2)
          (fun _ => noOracleWorld) (fun _ => ot1NFunctionality 4 Bool) {0}
          (fun d => bcrOT1NDDHProbSim PrimeFieldGroups.primeFields nSec d 2 {0})
          (x nSec) (fun _ r => pure (r.2 1))) ∧
      Game.IndistinguishableWithin
        (gmwSetupIdealGame setup ∅
          (fun nSec d => bcrOT1NDDHProbSim PrimeFieldGroups.primeFields nSec d 2 ∅)
          (fun _ => ot1NFunctionality 4 Bool) x)
        (gmwSetupRealGame setup
          (fun nSec d => bcrOT1NDDHProbProtocol PrimeFieldGroups.primeFields nSec d 2)
          (fun _ => noOracleWorld) ∅ x)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (gmwSetupIdealGame setup Finset.univ
          (fun nSec d => bcrOT1NDDHProbSim PrimeFieldGroups.primeFields nSec d 2 Finset.univ)
          (fun _ => ot1NFunctionality 4 Bool) x)
        (gmwSetupRealGame setup
          (fun nSec d => bcrOT1NDDHProbProtocol PrimeFieldGroups.primeFields nSec d 2)
          (fun _ => noOracleWorld) Finset.univ x)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using bcrOT1NDDHProb_sender_indistinguishableWithin PrimeFieldGroups.primeFields
      (fun _ => PMF.pure ⟨5, by decide⟩) 2 (fun _ _ => bcrZeroGenInput 2)
      (fun _ (_ : Unit) _ => True)
  · norm_num
  · exact negligible_bcrOT1NDDHProb_sender PrimeFieldGroups.primeFields
      (fun _ => PMF.pure ⟨5, by decide⟩) 2 (fun _ _ => bcrZeroGenInput 2)
      (fun _ _ r => pure (r.2 1))
  · exact bcrOT1NDDHProb_trivialCoalition_indistinguishableWithin PrimeFieldGroups.primeFields
      (fun _ => PMF.pure ⟨5, by decide⟩) 2 (Or.inl rfl) (fun _ _ => bcrZeroGenInput 2)
      (fun _ (_ : Unit) _ => True)
  · exact bcrOT1NDDHProb_trivialCoalition_indistinguishableWithin PrimeFieldGroups.primeFields
      (fun _ => PMF.pure ⟨5, by decide⟩) 2 (Or.inr rfl) (fun _ _ => bcrZeroGenInput 2)
      (fun _ (_ : Unit) _ => True)

example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {εDDH : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHControl εDDH)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => εDDH n b) :
    (∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (gmwSetupIdealGame setup {1} (fun nSec d => bcrOT1NDDHProbSim F nSec d 2 {1})
          (fun _ => ot1NFunctionality 4 Bool) (fun _ _ => bcrZeroGenInput 2))
        (gmwSetupRealGame setup (fun nSec d => bcrOT1NDDHProbProtocol F nSec d 2)
          (fun _ => noOracleWorld) {1} (fun _ _ => bcrZeroGenInput 2))
        (WithinOT1NDDHControl F 2 {1})
        (fun nSec B => bcrOT1NDDHConcreteBound {1} 2 εDDH nSec
          (Probability.ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B))) ∧
    Negligible (fun nSec =>
      setupSemiHonestAdvantage (setup nSec) (fun d => bcrOT1NDDHProbProtocol F nSec d 2)
        (fun _ => noOracleWorld) (fun _ => ot1NFunctionality 4 Bool) {1}
        (fun d => bcrOT1NDDHProbSim F nSec d 2 {1}) (fun _ => bcrZeroGenInput 2)
        (fun _ r => pure (r.2 1))) ∧
    (F.DDH setup → Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec) (fun d => bcrOT1NDDHProbProtocol F nSec d 2)
        (fun _ => noOracleWorld) (fun _ => ot1NFunctionality 4 Bool) {1}
        (fun d => bcrOT1NDDHProbSim F nSec d 2 {1}) (fun _ => bcrZeroGenInput 2)
        (fun _ r => pure (r.2 1))) := by
  have hx : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : ℕ × F.Desc => bcrZeroGenInput 2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary F.encDesc)
      (Turing.MultiTapeTM.encDPi (bcrOT1NInEnc 2)) :=
    Turing.MultiTapeTM.ComputableInPolyTime.const _
  have hout := (encDDHOTComposedGuessInput_outputs_polyTime (F := F) (fun _ => bcrOT1NInEnc 2)
    (fun _ => encUnitComposedCoins (sc₀ := seqBatchOTSchedule 3 Bool) (bcrOT1NCoinsEnc 2))
    (fun _ => bcrOT1NOutEnc 2)
    (fun d => Schedule.OuterMessageEncodings.compose
      (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ())
      (seqBatchOTSchedule 3 Bool) (bcrOT1NOuterMsgEnc 2))
    {1} .id').of_enc_eq (encD := Turing.MultiTapeTM.encDPi (bcrOT1NOutEnc 2))
    (g := fun y => y.outputs) fun _ => rfl
  have _ : Turing.MultiTapeTM.ComputableInPolyTime (fun y => y.outputs 1)
      (encDDHOTComposedGuessInput (F := F) (fun _ => bcrOT1NInEnc 2)
        (fun _ => encUnitComposedCoins (sc₀ := seqBatchOTSchedule 3 Bool) (bcrOT1NCoinsEnc 2))
        (fun _ => bcrOT1NOutEnc 2)
        (fun d => Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ())
          (seqBatchOTSchedule 3 Bool) (bcrOT1NOuterMsgEnc 2))
        {1})
      Turing.MultiTapeTM.encBool :=
    (Turing.MultiTapeTM.ComputableInPolyTime.dpi_apply (bcrOT1NOutEnc 2) 1).comp hout
  have hD : IsPPTOn
      (encDDHOTComposedGuessInput (F := F) (fun _ => bcrOT1NInEnc 2)
        (fun _ => encUnitComposedCoins (sc₀ := seqBatchOTSchedule 3 Bool) (bcrOT1NCoinsEnc 2))
        (fun _ => bcrOT1NOutEnc 2)
        (fun d => Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ())
          (seqBatchOTSchedule 3 Bool) (bcrOT1NOuterMsgEnc 2))
        {1})
      Turing.MultiTapeTM.encBool (fun y => pure (y.outputs 1)) := by
    realize_ppt
  refine ⟨bcrOT1NDDHProb_of_ddhControlWithin hDDH 2 {1} hx,
    bcrOT1NDDHProb_negligible_of_ddhControlWithin hDDH hneg 2 {1} hx hD,
    fun h => bcrOT1NDDHProb_negligible_of_ddh h 2 {1} hx hD⟩

example :
    ¬ Game.IndistinguishableWithin
        (PrimeFieldGroups.primeFields.ddhRealGame fun _ => PMF.pure ⟨5, by decide⟩)
        (PrimeFieldGroups.primeFields.ddhRandomGame fun _ => PMF.pure ⟨5, by decide⟩)
        PrimeFieldGroups.primeFields.WithinDDHControl (fun _ _ => (1 / 6 : ℝ≥0)) :=
  not_ddhControlWithin_pure PrimeFieldGroups.primeFields ⟨5, by decide⟩
    fun _ _ => ⟨0, by norm_num⟩

example :
    ¬ ∃ (S : CoalitionSimulator (seqBatchOTSchedule 3 (ZMod 2))
        ((ot1NSpec 4 (ZMod 2)).Query ()) (BCRCoins 2 (ZMod 2))
        ((ot1NSpec 4 (ZMod 2)).Answer ()) {1}),
      ∀ x, Game.IndistinguishableWithin
        (composeOuterIdealGame (fun _ => ot1NFunctionality 4 (ZMod 2)) (fun _ => {1})
          (fun _ => S) (fun _ => x))
        (composeOuterRealGame (fun _ => bcrZeroMaskOT1NProtocol 2 (ZMod 2))
          (fun _ => otWorld (ZMod 2)) (fun _ => {1}) (fun _ => x))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) :=
  not_bcrZeroMaskOT1N_indistinguishableWithin 1 (ZMod 2) (by decide : (1 : ZMod 2) ≠ 0)
    (fun _ (_ : Unit) _ => True) (ε := fun _ _ => (1 / 4 : ℝ≥0)) (n₀ := 0) (r₀ := ())
    trivial (by norm_num)

example :
    (∀ S, semiHonestAdvantage
      ((bcrOT1NProtocol 2 Bool).compose fun _ => bitOTOfGroupOT (0 : ZMod 5))
      (otWorld (ZMod 5)) (ot1NFunctionality 4 Bool) {1} S (bcrZeroGenInput 2)
      (bcrZeroGenDist 2 {1}) = 1) ∧
    ¬ ∃ (S : CoalitionSimulator
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (ZMod 5)) (seqBatchOTSchedule 3 Bool))
        ((ot1NSpec 4 Bool).Query ())
        (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins 2 Bool) (seqBatchOTSchedule 3 Bool))
        ((ot1NSpec 4 Bool).Answer ()) {1}),
      Game.IndistinguishableWithin
        (composeOuterIdealGame (fun _ => ot1NFunctionality 4 Bool) (fun _ => {1})
          (fun _ => S) (fun _ => bcrZeroGenInput 2))
        (composeOuterRealGame (fun _ => (bcrOT1NProtocol 2 Bool).compose fun _ => bitOTOfGroupOT 0)
          (fun _ => otWorld (ZMod 5)) (fun _ => {1}) (fun _ => bcrZeroGenInput 2))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨fun S => advantage_bcrOT1N_bitOTOfGroupOT_zero_eq_one 2 {1} S,
    not_bcrOT1N_bitOTOfGroupOT_zero_indistinguishableWithin 2 {1}
      (fun _ (_ : Unit) _ => True) (ε := fun _ _ => (1 / 2 : ℝ≥0)) (n₀ := 0) (r₀ := ())
      trivial (by norm_num)⟩

example :
    (∀ S, semiHonestAdvantage (bcrOT1NProtocol 0 Bool) (otBiasedWorld (1 / 4))
      (ot1NFunctionality 2 Bool) {1} S (bcrZeroGenInput 0)
      (bcrBiasedWorldDist 0 {1}) = Real.toNNReal ((1 / 4 : ℚ) : ℝ)) ∧
    ¬ ∃ (S : CoalitionSimulator (seqBatchOTSchedule 1 Bool) ((ot1NSpec 2 Bool).Query ())
        (BCRCoins 0 Bool) ((ot1NSpec 2 Bool).Answer ()) {1}),
      Game.IndistinguishableWithin
        (composeOuterIdealGame (fun _ => ot1NFunctionality 2 Bool) (fun _ => {1})
          (fun _ => S) (fun _ => bcrZeroGenInput 0))
        (bcrOT1NRealGame (fun _ => 0) (fun _ => Bool) (fun _ => otBiasedWorld (1 / 4)) {1}
          (fun _ => bcrZeroGenInput 0))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 8 : ℝ≥0)) :=
  ⟨fun S => advantage_bcrOT1N_otBiasedWorld_eq 0 {1} S (by norm_num) (by norm_num),
    not_bcrOT1N_otBiasedWorld_indistinguishableWithin_of_lt {1} (by norm_num) (by norm_num)
      (fun _ (_ : Unit) _ => True) (ε := fun _ _ => (1 / 8 : ℝ≥0)) (n₀ := 0) (r₀ := ())
      trivial (by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by norm_num)]; norm_num)⟩

end CslibFrontierTests.Crypto.MPCOT1N
