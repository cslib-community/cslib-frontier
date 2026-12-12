/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.GMW.FixedDDH
import CslibFrontier.Crypto.Protocols.MPC.OT1N
import CslibFrontier.Crypto.Protocols.MPC.OTCombiner
import CslibFrontier.Crypto.Protocols.MPC.OTMultiplication
import CslibFrontier.Crypto.Protocols.MPC.OTPrecomputation
import CslibFrontier.Crypto.Protocols.MPC.SharedMul
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Data.ZMod.Basic

/-!
# Tests for OT-based MPC building blocks

Concrete evaluations and negative boundary witnesses for:
1. 1-out-of-`N` OT (`OT1N`) compatibility with `ot14Spec`/`ot14World` and branch-split checks.
2. `(2, 3)`-robust OT combiners (`AtMostOneFaulty` boundaries and leaky combiner failure).
3. Random-OT precomputation (`randomOTWorld` coupling and wrong-pad recovery failures).
4. OT-based multiplication (`otBitWidth`, truncated-width failure, Gilboa identity over primes and
   composite `ZMod 8`).
5. Fixed-group DDH-GMW concrete `receiverOracleRounds` counts (`9`, `27`, and empty coalition).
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

end CslibFrontierTests.Crypto.MPCOT1N
