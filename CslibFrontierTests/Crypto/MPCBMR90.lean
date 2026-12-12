/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module

-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.BMR90
public import Cslib.Computability.Circuit.Boolean.Basic

/-!
# Tests for `CslibFrontier.Crypto.Protocols.MPC.BMR90`
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.MPCBMR90

open Cslib.Circuits
open Cslib.Crypto.Protocols.MPC

/-- Non-constant toy PRF over `ZMod 2^2` used for executable `bmr90Eval` kernel tests. -/
def toyPRF {nIn nOut s : ℕ} {τ : Circuit.Topology nIn nOut s} (n : ℕ) :
    BMR90PRF n 2 τ :=
  fun key inp idx =>
    let gBit : ZMod 2 := if inp.slot.fst.fst.val % 2 = 0 then 1 else 0
    let cBit : ZMod 2 := if inp.slot.fst.snd inp.slot.snd then 1 else 0
    let aBit : ZMod 2 := if inp.slot.snd.val = 0 then 0 else 1
    let tBit : ZMod 2 := match inp.target with
      | none => 1
      | some j => if j.val = idx.val then 0 else 1
    let kIdx : Fin 2 := ⟨(idx.val + inp.slot.snd.val) % 2, Nat.mod_lt _ (by decide)⟩
    key kIdx + gBit + cBit + aBit + tBit

/-- Non-zero wire seeds varying across parties, wires, and colours. -/
def toySeeds (n nIn s : ℕ) : BMR90WireSeeds n 2 nIn s :=
  fun p idx =>
    let (i, w, c) := p
    let wBit : ZMod 2 := if w.toNat % 2 = idx.val then 1 else 0
    let iBit : ZMod 2 := if i.val = idx.val then 1 else 0
    let cBit : ZMod 2 := if c then 1 else 0
    wBit + iBit + cBit + 1

/-- Non-trivial wire mask shares varying across parties and wires. -/
def toyMasks (n nIn s : ℕ) : BMR90MaskShares n nIn s :=
  fun i w => xor (decide (i.val = 0)) (decide (w.toNat % 2 = 1))

/-- Non-zero garbled-table filler rows used in `bmr90SimViewOf` evaluation tests. -/
def toyFiller {nIn nOut s : ℕ} (τ : Circuit.Topology nIn nOut s) (n : ℕ) :
    BMR90Table τ n 2 :=
  fun r =>
    { keys := fun j idx => if (r.fst.val + j.val + idx.val) % 2 = 0 then 1 else 0
      bit := if decide (∃ arg, r.snd arg) then 1 else 0 }

/-- Witness circuit computing `(x 0 && x 1) || !(x 2)` over `Boolean.signature`. -/
def bmr90WitnessCircuit : Circuit Boolean.signature 3 1 :=
  ⟨((Program.empty.gate ⟨Boolean.Op.and, ![Wire.input 0, Wire.input 1]⟩).gate
      ⟨Boolean.Op.not, ![Wire.input 2]⟩).gate
      ⟨Boolean.Op.or, ![Wire.gate 0, Wire.gate 1]⟩,
    ![Wire.gate 2]⟩

/-- Evaluation predicate checking `bmr90Eval` on `bmr90WitnessCircuit` at input `x`. -/
abbrev bmr90WitnessEvalOk (x : Fin 3 → Bool) : Prop :=
  let table := bmr90GarbleTable bmr90WitnessCircuit (toyPRF 3)
    Boolean.interpretation (toySeeds 3 3 3) (toyMasks 3 3 3)
  let inLabels (i : Fin 3) :=
    (bmr90ActiveKey bmr90WitnessCircuit Boolean.interpretation
       (toySeeds 3 3 3) (toyMasks 3 3 3) x (.input i),
     bmr90ActiveBit bmr90WitnessCircuit Boolean.interpretation
       (toyMasks 3 3 3) x (.input i))
  let outMasks (o : Fin 1) :=
    bmr90TotalMask (toyMasks 3 3 3) (bmr90WitnessCircuit.outputs o)
  bmr90Eval bmr90WitnessCircuit.topology (toyPRF 3) table inLabels outMasks =
    ![(x 0 && x 1) || !(x 2)]

/-- Exhaustive kernel `decide` check for `bmr90Eval` over all 8 inputs to `(x 0 && x 1) || !(x 2)`,
together with concrete `false` and `true` witnesses. -/
example :
    (∀ x : Fin 3 → Bool, bmr90WitnessEvalOk x) ∧
      bmr90WitnessCircuit.eval Boolean.interpretation ![true, false, true] = ![false] ∧
      bmr90WitnessCircuit.eval Boolean.interpretation ![true, true, true] = ![true] := by
  have hAll : ∀ b0 b1 b2 : Bool, bmr90WitnessEvalOk ![b0, b1, b2] := by decide
  refine ⟨fun x => ?_, by decide, by decide⟩
  rw [show x = ![x 0, x 1, x 2] from funext fun ⟨i, hi⟩ => match i, hi with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl]
  exact hAll (x 0) (x 1) (x 2)

/-- Proper-coalition simulator view evaluation check (`I = {0, 1}` in `Fin 3`, honest `2 ∉ I`)
covering both `y = ![false]` and `y = ![true]`. -/
example :
    let I : Finset (Fin 3) := {0, 1}
    let z : BMR90WireBits 3 3 := fun w => decide (w.toNat % 2 = 1)
    let cK : (i : I) → Wire 3 3 → Bool → BMR90Key 2 :=
      fun i w c => toySeeds 3 3 3 (i.val, w, c)
    let cM : (i : I) → Wire 3 3 → Bool := fun i w => toyMasks 3 3 3 i.val w
    let hK : (j : {j : Fin 3 // j ∉ I}) → Wire 3 3 → BMR90Key 2 :=
      fun j w => toySeeds 3 3 3 (j.val, w, z w)
    let R := toyFiller bmr90WitnessCircuit.topology 3
    let vFalse := bmr90SimViewOf bmr90WitnessCircuit.topology (toyPRF 3) I ![false] cK cM hK z R
    let vTrue := bmr90SimViewOf bmr90WitnessCircuit.topology (toyPRF 3) I ![true] cK cM hK z R
    (2 : Fin 3) ∉ I ∧
      bmr90Eval bmr90WitnessCircuit.topology (toyPRF 3)
        vFalse.table vFalse.inLabels vFalse.outMasks = ![false] ∧
      bmr90Eval bmr90WitnessCircuit.topology (toyPRF 3)
        vTrue.table vTrue.inLabels vTrue.outMasks = ![true] := by
  decide

/-- Concrete `BMR90PRFInput` cardinality check on `bmr90WitnessCircuit`:
`(4 * 2 + 2 * 1 + 4 * 2) * 4 = 72`. -/
example : Fintype.card (BMR90PRFInput bmr90WitnessCircuit.topology 3) = 72 := by
  decide

/-- Same-wire fan-out boundary circuit: binary `.and` gate with `left = right = .input 0`. -/
def bmr90SameWireCircuit : Circuit Boolean.signature 1 1 :=
  ⟨Program.empty.gate ⟨Boolean.Op.and, ![Wire.input 0, Wire.input 0]⟩, ![Wire.gate 0]⟩

example :
    (∀ x : Fin 1 → Bool,
      let table := bmr90GarbleTable bmr90SameWireCircuit (toyPRF 3)
        Boolean.interpretation (toySeeds 3 1 1) (toyMasks 3 1 1)
      let inLabels (i : Fin 1) :=
        (bmr90ActiveKey bmr90SameWireCircuit Boolean.interpretation
           (toySeeds 3 1 1) (toyMasks 3 1 1) x (.input i),
         bmr90ActiveBit bmr90SameWireCircuit Boolean.interpretation
           (toyMasks 3 1 1) x (.input i))
      let outMasks (o : Fin 1) :=
        bmr90TotalMask (toyMasks 3 1 1) (bmr90SameWireCircuit.outputs o)
      bmr90Eval bmr90SameWireCircuit.topology (toyPRF 3) table inLabels outMasks = ![x 0]) ∧
      ({ slot := ⟨⟨(0 : Fin 1), fun _ => false⟩, (0 : Fin 2)⟩, target := some 0 } :
        BMR90PRFInput bmr90SameWireCircuit.topology 3) ≠
      { slot := ⟨⟨(0 : Fin 1), fun _ => false⟩, (1 : Fin 2)⟩, target := some 0 } ∧
      toyPRF (τ := bmr90SameWireCircuit.topology) 3 (fun _ => 1)
        { slot := ⟨⟨(0 : Fin 1), fun _ => false⟩, (0 : Fin 2)⟩, target := some 0 } ≠
      toyPRF (τ := bmr90SameWireCircuit.topology) 3 (fun _ => 1)
        { slot := ⟨⟨(0 : Fin 1), fun _ => false⟩, (1 : Fin 2)⟩, target := some 0 } := by
  refine ⟨by decide, fun h => ?_, by decide⟩
  exact absurd (congrArg (fun p => p.slot.snd.val) h) (by decide)

/-- Zero-gate pass-through circuit boundary (`outputs 0 = .input 0`). -/
def bmr90PassThroughCircuit : Circuit Boolean.signature 1 1 :=
  Circuit.wiring Boolean.signature id

example :
    (∀ x : Fin 1 → Bool,
      let table := bmr90GarbleTable bmr90PassThroughCircuit (toyPRF 3)
        Boolean.interpretation (toySeeds 3 1 0) (toyMasks 3 1 0)
      let inLabels (i : Fin 1) :=
        (bmr90ActiveKey bmr90PassThroughCircuit Boolean.interpretation
           (toySeeds 3 1 0) (toyMasks 3 1 0) x (.input i),
         bmr90ActiveBit bmr90PassThroughCircuit Boolean.interpretation
           (toyMasks 3 1 0) x (.input i))
      let outMasks (o : Fin 1) :=
        bmr90TotalMask (toyMasks 3 1 0) (bmr90PassThroughCircuit.outputs o)
      bmr90Eval bmr90PassThroughCircuit.topology (toyPRF 3) table inLabels outMasks = ![x 0]) ∧
      (∀ y : Fin 1 → Bool,
        let I : Finset (Fin 3) := {0, 1}
        let z : BMR90WireBits 1 0 := fun _ => true
        let cK : (i : I) → Wire 1 0 → Bool → BMR90Key 2 :=
          fun i w c => toySeeds 3 1 0 (i.val, w, c)
        let cM : (i : I) → Wire 1 0 → Bool := fun i w => toyMasks 3 1 0 i.val w
        let hK : (j : {j : Fin 3 // j ∉ I}) → Wire 1 0 → BMR90Key 2 :=
          fun j w => toySeeds 3 1 0 (j.val, w, z w)
        let R := toyFiller bmr90PassThroughCircuit.topology 3
        let v := bmr90SimViewOf bmr90PassThroughCircuit.topology (toyPRF 3) I y cK cM hK z R
        bmr90Eval bmr90PassThroughCircuit.topology (toyPRF 3)
          v.table v.inLabels v.outMasks = y) := by
  decide

end CslibFrontierTests.Crypto.MPCBMR90
