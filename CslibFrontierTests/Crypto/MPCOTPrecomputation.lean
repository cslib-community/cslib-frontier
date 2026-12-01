/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.OTPrecomputation
public import Mathlib.Data.ZMod.Basic

/-!
# Tests for `CslibFrontier.Crypto.Protocols.MPC.OTPrecomputation`

Concrete unit tests instantiating Beaver's Random-OT → Chosen-OT (`otPrecompProtocol`) over
`ZMod 7` (`k = 2`), `ZMod 17` (`k = 1`), and `ZMod 2` (`k = 3`), Random-COT → Chosen-COT
(`cotPrecompProtocol`) over `ZMod 7` (`k = 2`), marginal uniformity and 4-coalition
`PerfectSemiHonestPrivate` witnesses, plus negative witnesses where dropping the mask `b` or pad `r`
leaks private inputs.
-/

public section

namespace CslibFrontierTests.Crypto.MPCOTPrecomputation

open Cslib
open Cslib.Crypto.Protocols.MPC
open Cslib.Probability

/-! ### 1. Random-OT to Chosen-OT (`ZMod 7`, `ZMod 17`, `ZMod 2`) -/

def sampleM7 : Fin 2 → Bool → ZMod 7 :=
  fun j bit =>
    match j with
    | ⟨0, _⟩ => if bit then 5 else 2
    | ⟨1, _⟩ => if bit then 6 else 1

def sampleR7 : Fin 2 → Bool → ZMod 7 :=
  fun j bit =>
    match j with
    | ⟨0, _⟩ => if bit then 4 else 3
    | ⟨1, _⟩ => if bit then 2 else 5

def sampleC7 : Fin 2 → Bool := fun j => if j = 0 then true else false

def sampleB7 : Fin 2 → Bool := fun _ => true

theorem otPrecomp_zmod7_correct :
    otPrecompRecover
      (otPrecompMaskPayload sampleM7 sampleR7 (otPrecompMaskChoice sampleC7 sampleB7))
      sampleC7 (fun j => sampleR7 j (sampleB7 j)) =
        fun j => sampleM7 j (sampleC7 j) := by
  decide

theorem otPrecomp_zmod7_eval_vals :
    otPrecompRecover
        (otPrecompMaskPayload sampleM7 sampleR7 (otPrecompMaskChoice sampleC7 sampleB7))
        sampleC7 (fun j => sampleR7 j (sampleB7 j)) 0 = (5 : ZMod 7) ∧
      otPrecompRecover
        (otPrecompMaskPayload sampleM7 sampleR7 (otPrecompMaskChoice sampleC7 sampleB7))
        sampleC7 (fun j => sampleR7 j (sampleB7 j)) 1 = (1 : ZMod 7) := by
  decide

theorem otPrecomp_zmod17_correct :
    let m : Fin 1 → Bool → ZMod 17 := fun _ bit => if bit then 13 else 4
    let r : Fin 1 → Bool → ZMod 17 := fun _ bit => if bit then 11 else 9
    let c : Fin 1 → Bool := fun _ => false
    let b : Fin 1 → Bool := fun _ => true
    otPrecompRecover (otPrecompMaskPayload m r (otPrecompMaskChoice c b)) c
        (fun j => r j (b j)) 0 = (4 : ZMod 17) := by
  decide

theorem otPrecomp_zmod2_correct :
    let m : Fin 3 → Bool → ZMod 2 := fun j bit => if bit then (j.val : ZMod 2) else 1
    let r : Fin 3 → Bool → ZMod 2 := fun j _ => (j.val : ZMod 2)
    let c : Fin 3 → Bool := fun j => decide (j.val = 1)
    let b : Fin 3 → Bool := fun j => decide (j.val ≠ 0)
    otPrecompRecover (otPrecompMaskPayload m r (otPrecompMaskChoice c b)) c
        (fun j => r j (b j)) = fun j => m j (c j) := by
  decide

theorem otPrecomp_privacy_witnesses (I : Finset (Fin 2)) :
    (∀ x : (i : Fin 2) → (batchOTSpec 2 (ZMod 7)).Query () i,
      ProbComp.eval (idealJoint (batchOTFunctionality 2 (ZMod 7)) I (otPrecompSim 2 (ZMod 7) I) x) =
        (otPrecompProtocol 2 (ZMod 7)).realJoint (randomOTWorld 2 (ZMod 7)) I x) ∧
    (∀ x : (i : Fin 2) → (batchOTSpec 1 (ZMod 17)).Query () i,
      ProbComp.eval (idealJoint (batchOTFunctionality 1 (ZMod 17)) I
          (otPrecompSim 1 (ZMod 17) I) x) =
        (otPrecompProtocol 1 (ZMod 17)).realJoint (randomOTWorld 1 (ZMod 17)) I x) ∧
    (∀ x : (i : Fin 2) → (batchOTSpec 3 (ZMod 2)).Query () i,
      ProbComp.eval (idealJoint (batchOTFunctionality 3 (ZMod 2)) I (otPrecompSim 3 (ZMod 2) I) x) =
        (otPrecompProtocol 3 (ZMod 2)).realJoint (randomOTWorld 3 (ZMod 2)) I x) := by
  refine ⟨perfectSemiHonestPrivate_otPrecomp 2 (ZMod 7) I,
    perfectSemiHonestPrivate_otPrecomp 1 (ZMod 17) I,
    perfectSemiHonestPrivate_otPrecomp 3 (ZMod 2) I⟩

theorem randomOT_marginal_uniformity_witness :
    (ProbComp.eval (randomOTSampler 2 (ZMod 7))).map (fun ans => ans 0) =
        PMF.uniformOfFintype (Fin 2 → Bool → ZMod 7) ∧
      (ProbComp.eval (randomOTSampler 2 (ZMod 7))).map (fun ans => ans 1) =
        PMF.uniformOfFintype ((Fin 2 → Bool) × (Fin 2 → ZMod 7)) :=
  ⟨eval_randomOTSampler_slot0 2 (ZMod 7), eval_randomOTSampler_slot1 2 (ZMod 7)⟩

/-! ### 2. Random-COT to Chosen-OT over `ZMod 7` (`k = 2`) -/

def sampleDelta7 : Fin 2 → ZMod 7 := fun j => if j = 0 then 3 else 5

def sampleQ7 : Fin 2 → ZMod 7 := fun j => if j = 0 then 4 else 2

theorem cotPrecomp_zmod7_all_bits (c b : Fin 2 → Bool) :
    cotPrecompReceiverOut
        (fun j => sampleQ7 j + if b j then sampleDelta7 j else 0)
        (otPrecompMaskChoice c b) =
      fun j =>
        cotPrecompSenderOut sampleDelta7 sampleQ7 (otPrecompMaskChoice c b) j +
          if c j then sampleDelta7 j else 0 :=
  cotPrecomp_correct_algebra sampleDelta7 sampleQ7 c b

theorem cotPrecomp_zmod7_flip_witness :
    let c : Fin 2 → Bool := fun j => j = 0
    let b : Fin 2 → Bool := fun j => j = 1
    let d := otPrecompMaskChoice c b
    let w : Fin 2 → ZMod 7 := fun j => sampleQ7 j + if b j then sampleDelta7 j else 0
    cotPrecompSenderOut sampleDelta7 sampleQ7 d 0 = (0 : ZMod 7) ∧
      cotPrecompReceiverOut w d 0 = (3 : ZMod 7) ∧
      cotPrecompSenderOut sampleDelta7 sampleQ7 d 1 = (0 : ZMod 7) ∧
      cotPrecompReceiverOut w d 1 = (0 : ZMod 7) := by
  decide

theorem cotPrecomp_zmod7_privacy (I : Finset (Fin 2))
    (x : (i : Fin 2) → COTInput 2 (ZMod 7) i) :
    ProbComp.eval (idealJoint (chosenCOTFunctionality 2 (ZMod 7)) I
        (cotPrecompSim 2 (ZMod 7) I) x) =
      (cotPrecompProtocol 2 (ZMod 7)).realJoint (cotWorld 2 (ZMod 7)) I x :=
  perfectSemiHonestPrivate_cotPrecomp 2 (ZMod 7) I x

/-! ### 3. Negative Mask-Drop Witnesses -/

theorem unmasked_choice_leaks :
    let c₀ : Fin 2 → Bool := fun _ => false
    let c₁ : Fin 2 → Bool := fun _ => true
    let zeroMask : Fin 2 → Bool := fun _ => false
    otPrecompMaskChoice c₀ zeroMask ≠ otPrecompMaskChoice c₁ zeroMask := by
  decide

theorem unpadded_payload_leaks_unchosen_message :
    let c : Fin 1 → Bool := fun _ => false
    let d : Fin 1 → Bool := fun _ => false
    let zeroPad : Fin 1 → Bool → ZMod 7 := fun _ _ => 0
    let m₀ : Fin 1 → Bool → ZMod 7 := fun _ bit => if bit then 1 else 5
    let m₁ : Fin 1 → Bool → ZMod 7 := fun _ bit => if bit then 4 else 5
    m₀ 0 (c 0) = m₁ 0 (c 0) ∧
      otPrecompMaskPayload m₀ zeroPad d ≠ otPrecompMaskPayload m₁ zeroPad d := by
  decide

end CslibFrontierTests.Crypto.MPCOTPrecomputation
