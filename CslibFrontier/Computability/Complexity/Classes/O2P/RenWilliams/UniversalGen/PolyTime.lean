/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.UniversalGen.Code
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Computability of `rwGenCode`

This module proves that the universal De Morgan truth-table generator code `(n, N) ↦ rwGenCode n N`
is computable in polynomial time when `(n, N)` is given in unary (`encProd encUnary encUnary`) and
the circuit code is output in standard binary-wire `encCode` format.

## Main results

* `Cslib.Complexity.RenWilliams.computableInPolyTime_rwGenCode`: polynomial-time computability of
  `(n, N) ↦ rwGenCode n N`.

## Implementation notes

Every scalar layout formula and block list builder of `rwGenCode` is certified using the
repository's `polytime` tactic, converting wire indices from unary to binary via `unary_to_binary`
only at gate emission.
-/

public section

namespace Cslib.Complexity.RenWilliams

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Unary wire-layout arithmetic certificates -/

private theorem rwGateBudget_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwGateBudget p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [rwGateBudget]

private theorem rwNumWires_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwNumWires p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  have _ := rwGateBudget_pt
  polytime [rwNumWires]

private theorem rwNumEqSlots_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwNumEqSlots p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  have _ := rwGateBudget_pt
  polytime [rwNumEqSlots]

private theorem rwEvalBase_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwEvalBase p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  have _ := rwNumEqSlots_pt
  have _ := rwNumWires_pt
  polytime [rwEvalBase, rwEqBase]

private theorem rwGateBlockLen_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwGateBlockLen p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  have _ := rwNumWires_pt
  polytime [rwGateBlockLen]

private theorem rwIdxBlockLen_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwIdxBlockLen p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  have _ := rwGateBudget_pt
  have _ := rwGateBlockLen_pt
  have _ := rwNumWires_pt
  polytime [rwIdxBlockLen]

private theorem rwIdxStart_pt :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => rwIdxStart p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encUnary) encUnary := by
  have _ := rwEvalBase_pt
  have _ := rwIdxBlockLen_pt
  polytime [rwIdxStart]

private theorem rwOutWire_pt :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => rwOutWire p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encUnary) encUnary := by
  have _ := rwIdxStart_pt
  have _ := rwIdxBlockLen_pt
  polytime [rwOutWire]

private theorem rwValWire_pt :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => rwValWire p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encUnary := by
  have _ := rwIdxStart_pt.comp (fst (encProd (encProd encUnary encUnary) encUnary) encUnary)
  have _ := rwGateBlockLen_pt.comp
    (fst (encProd (encProd encUnary encUnary) encUnary) encUnary).fst'
  polytime [rwValWire]

private theorem rwEqWire_pt :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => rwEqWire p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encUnary := by
  have _ := rwNumWires_pt.comp
    (fst (encProd (encProd encUnary encUnary) encUnary) encUnary).fst'
  polytime [rwEqWire, rwEqBase]

private theorem rwSlotBitBase_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwSlotBitBase p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [rwSlotBitBase]

/-! ### 2. Gate-block list builder certificates -/

section GateCombinators

variable {α : Type} {encIn : α ↪ List Bool}

private theorem mkGate_pt (op : Op) {xs : α → List ℕ}
    (hxs : ComputableInPolyTime xs encIn (encList encNat)) :
    ComputableInPolyTime (fun a => (op, xs a)) encIn encGate :=
  ((const op).prod hxs).of_enc_eq fun _ => rfl

private theorem rwMuxGates_pt {s sel lo hi : α → ℕ}
    (hs : ComputableInPolyTime s encIn encNat) (hsel : ComputableInPolyTime sel encIn encNat)
    (hlo : ComputableInPolyTime lo encIn encNat) (hhi : ComputableInPolyTime hi encIn encNat) :
    ComputableInPolyTime (fun a => rwMuxGates (s a) (sel a) (lo a) (hi a))
      encIn (encList encGate) := by
  have _ := binary_add' hs (const 1)
  have _ := binary_add' hs (const 2)
  unfold rwMuxGates
  exact cons' (mkGate_pt .not (by polytime))
    (cons' (mkGate_pt .and (by polytime))
      (cons' (mkGate_pt .and (by polytime))
        (cons' (mkGate_pt .or (by polytime)) (const []))))

private theorem rwOpGates_pt {st op0 op1 op2 vA vB : α → ℕ}
    (hst : ComputableInPolyTime st encIn encNat) (h0 : ComputableInPolyTime op0 encIn encNat)
    (h1 : ComputableInPolyTime op1 encIn encNat) (h2 : ComputableInPolyTime op2 encIn encNat)
    (hvA : ComputableInPolyTime vA encIn encNat) (hvB : ComputableInPolyTime vB encIn encNat) :
    ComputableInPolyTime (fun a => rwOpGates (st a) (op0 a) (op1 a) (op2 a) (vA a) (vB a))
      encIn (encList encGate) := by
  unfold rwOpGates
  exact listAppend' (listAppend' (listAppend'
    (cons' (mkGate_pt .not (by polytime))
      (cons' (mkGate_pt .and (by polytime))
        (cons' (mkGate_pt .or (by polytime)) (const []))))
    (rwMuxGates_pt (binary_add' hst (const 3)) h0 hst (binary_add' hst (const 1))))
    (rwMuxGates_pt (binary_add' hst (const 7)) h1 h0 (binary_add' hst (const 6))))
    (rwMuxGates_pt (binary_add' hst (const 11)) h2 (binary_add' hst (const 10))
      (binary_add' hst (const 2)))

end GateCombinators

private theorem rwEqGates_pt :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => rwEqGates q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary)) encUnary)
      (encList encGate) := by
  unfold rwEqGates
  refine mapWithInput (by polytime) ?_
  have hprev : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
        if p.2 = 0 then rwConstTrue p.1.1.1.1 else p.1.1.2.1 + p.2 - 1)
      (encProd (encProd (encProd (encProd encUnary encUnary)
        (encProd encUnary encUnary)) encUnary) encUnary) encNat :=
    unary_to_binary.comp (by polytime [rwConstTrue])
  have hlit : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
        rwInLit p.1.1.1.1 (p.1.1.2.2 + p.2) (p.1.2.testBit p.2))
      (encProd (encProd (encProd (encProd encUnary encUnary)
        (encProd encUnary encUnary)) encUnary) encUnary) encNat := by
    have _ : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => p.1.2.testBit p.2)
        (encProd (encProd (encProd (encProd encUnary encUnary)
          (encProd encUnary encUnary)) encUnary) encUnary) encBool :=
      binary_testBit (unary_to_binary.comp (by polytime)) (by polytime)
    unfold rwInLit
    exact unary_to_binary.comp (by polytime)
  exact mkGate_pt Op.and (by polytime)

private theorem rwSelectGates_pt :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        rwSelectGates q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
      (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))
        (encProd encUnary encUnary))
      (encList encGate) := by
  have _ := rwNumWires_pt
  unfold rwSelectGates
  refine flatMapWithInput (by polytime) ?_
  have hp1 := fst (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))
    (encProd encUnary encUnary)) encUnary
  have hu := snd (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))
    (encProd encUnary encUnary)) encUnary
  have heqW := unary_to_binary.comp
    (rwEqWire_pt.comp ((hp1.fst'.fst'.prod hp1.fst'.snd'.snd').prod hu))
  have _ := rwValWire_pt.comp ((hp1.fst'.fst'.prod hp1.fst'.snd'.fst').prod hu)
  have hwVal : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
        if p.2 < p.1.2.1 then rwValWire p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.2
        else rwConstFalse p.1.1.1.2)
      (encProd (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))
        (encProd encUnary encUnary)) encUnary) encNat :=
    unary_to_binary.comp (by polytime [rwConstFalse])
  have hprevO : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
        if p.2 = 0 then rwConstFalse p.1.1.1.2 else p.1.2.2 + 2 * (p.2 - 1) + 1)
      (encProd (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))
        (encProd encUnary encUnary)) encUnary) encNat :=
    unary_to_binary.comp (by polytime [rwConstFalse])
  have handW : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => p.1.2.2 + 2 * p.2)
      (encProd (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))
        (encProd encUnary encUnary)) encUnary) encNat :=
    unary_to_binary.comp (by polytime)
  exact cons' (mkGate_pt Op.and (by polytime))
    (cons' (mkGate_pt Op.or (by polytime)) (const []))

private theorem rwEqBlock_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwEqBlock p.1 p.2)
      (encProd encUnary encUnary) (encList encGate) := by
  have _ := rwNumEqSlots_pt
  have _ := rwNumWires_pt
  have _ := rwSlotBitBase_pt
  have _ := rwEqGates_pt
  unfold rwEqBlock
  refine flatMapWithInput (by polytime) ?_
  refine flatMapWithInput (by polytime) ?_
  polytime [rwEqBase]

private theorem rwSimGateGates_pt :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => rwSimGateGates q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary)
      (encList encGate) := by
  have hp1 := fst (encProd (encProd encUnary encUnary) encUnary) encUnary
  have _ := rwNumWires_pt.comp hp1.fst'
  have _ := rwGateBlockLen_pt.comp hp1.fst'
  have _ := rwIdxStart_pt.comp hp1
  have _ := rwSelectGates_pt
  -- Certify both one-hot wire selectors and the 15-gate opcode evaluator.
  have hselA : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        rwSelectGates q.1.1.1 q.1.1.2 q.1.2 (1 + 2 * q.2) (q.1.1.1 + q.2)
          (rwIdxStart q.1.1.1 q.1.1.2 q.1.2 + q.1.1.1 + q.2 * rwGateBlockLen q.1.1.1 q.1.1.2))
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) (encList encGate) := by
    polytime
  have hselB : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        rwSelectGates q.1.1.1 q.1.1.2 q.1.2 (2 + 2 * q.2) (q.1.1.1 + q.2)
          (rwIdxStart q.1.1.1 q.1.1.2 q.1.2 + q.1.1.1 + q.2 * rwGateBlockLen q.1.1.1 q.1.1.2 +
            2 * rwNumWires q.1.1.1 q.1.1.2))
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) (encList encGate) := by
    polytime
  have hbase : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 + q.2 * (3 + 2 * q.1.1.1))
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encUnary := by
    polytime
  have hop := rwOpGates_pt
    (unary_to_binary.comp (by polytime : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        rwIdxStart q.1.1.1 q.1.1.2 q.1.2 + q.1.1.1 + q.2 * rwGateBlockLen q.1.1.1 q.1.1.2 +
          4 * rwNumWires q.1.1.1 q.1.1.2)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encUnary))
    (unary_to_binary.comp hbase)
    (unary_to_binary.comp (by polytime : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 + q.2 * (3 + 2 * q.1.1.1) + 1)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encUnary))
    (unary_to_binary.comp (by polytime : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 + q.2 * (3 + 2 * q.1.1.1) + 2)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encUnary))
    (unary_to_binary.comp (by polytime : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        rwIdxStart q.1.1.1 q.1.1.2 q.1.2 + q.1.1.1 + q.2 * rwGateBlockLen q.1.1.1 q.1.1.2 +
          2 * rwNumWires q.1.1.1 q.1.1.2 - 1)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encUnary))
    (unary_to_binary.comp (by polytime : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        rwIdxStart q.1.1.1 q.1.1.2 q.1.2 + q.1.1.1 + q.2 * rwGateBlockLen q.1.1.1 q.1.1.2 +
          4 * rwNumWires q.1.1.1 q.1.1.2 - 1)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encUnary))
  unfold rwSimGateGates
  exact listAppend' (listAppend' hselA hselB) hop

private theorem rwIdxGates_pt :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => rwIdxGates q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encUnary) (encList encGate) := by
  have _ := rwGateBudget_pt
  have _ := rwGateBlockLen_pt
  have _ := rwNumWires_pt
  have _ := rwIdxStart_pt
  have _ := rwSelectGates_pt
  have _ := rwSimGateGates_pt
  -- Constant input-bit initialization gates for `idx`.
  have hinit : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ =>
      (List.range q.1.1).map fun r => (Op.const (q.2.testBit r), ([] : List ℕ)))
      (encProd (encProd encUnary encUnary) encUnary) (encList encGate) := by
    refine mapWithInput (by polytime) ?_
    have htb : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.1.2.testBit r.2)
        (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encBool :=
      binary_testBit (unary_to_binary.comp (by polytime)) (by polytime)
    have hop : ComputableInPolyTime
        (fun r : ((ℕ × ℕ) × ℕ) × ℕ => Op.const (r.1.2.testBit r.2))
        (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encOp :=
      (ite' (encMid := encOp) htb (const (Op.const true)) (const (Op.const false))).of_enc_eq
        fun r => by cases r.1.2.testBit r.2 <;> simp
    exact (hop.prod (const [])).of_enc_eq fun _ => rfl
  -- Simulated gate sequence followed by the output-pointer selector.
  have hsim : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ =>
      (List.range (rwGateBudget q.1.1 q.1.2)).flatMap fun t => rwSimGateGates q.1.1 q.1.2 q.2 t)
      (encProd (encProd encUnary encUnary) encUnary) (encList encGate) :=
    flatMapWithInput (by polytime) rwSimGateGates_pt
  have houtS : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ =>
      rwSelectGates q.1.1 q.1.2 q.2 0 (rwNumWires q.1.1 q.1.2)
        (rwIdxStart q.1.1 q.1.2 q.2 + q.1.1 +
          rwGateBudget q.1.1 q.1.2 * rwGateBlockLen q.1.1 q.1.2))
      (encProd (encProd encUnary encUnary) encUnary) (encList encGate) := by
    polytime
  unfold rwIdxGates
  exact listAppend' (listAppend' hinit hsim) houtS

/-! ### 3. End-to-end polynomial-time computability of `rwGenCode` -/

/-- `(n, N) ↦ rwGenCode n N` is computable in polynomial time from unary inputs `(n, N)`. -/
theorem computableInPolyTime_rwGenCode :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwGenCode p.1 p.2)
      (encProd encUnary encUnary) encCode := by
  have _ := rwEqBlock_pt
  have _ := rwIdxGates_pt
  have _ := rwOutWire_pt
  have hconst : ComputableInPolyTime (fun _ : ℕ × ℕ => rwConstBlock)
      (encProd encUnary encUnary) (encList encGate) := const _
  have hneg : ComputableInPolyTime (fun p : ℕ × ℕ => rwNegBlock p.2)
      (encProd encUnary encUnary) (encList encGate) :=
    mapWithInput (by polytime)
      (mkGate_pt Op.not (cons' (unary_to_binary.comp (by polytime)) (const [])))
  have heval : ComputableInPolyTime (fun p : ℕ × ℕ => rwEvalBlock p.1 p.2)
      (encProd encUnary encUnary) (encList encGate) :=
    flatMapWithInput (by polytime) rwIdxGates_pt
  have houts : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (2 * p.2)).map fun idx => rwOutWire p.1 p.2 idx)
      (encProd encUnary encUnary) (encList encNat) :=
    mapWithInput (by polytime) (unary_to_binary.comp rwOutWire_pt)
  unfold rwGenCode
  exact ((listAppend' (listAppend' (listAppend' hconst hneg) rwEqBlock_pt) heval).prod
    houts).of_enc_eq fun _ => rfl

end Cslib.Complexity.RenWilliams
