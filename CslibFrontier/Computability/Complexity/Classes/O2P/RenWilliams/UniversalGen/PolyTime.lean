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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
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

Multi-argument gate-block domains are represented as private unary-encoded structures via
`enc_structure`, and every scalar wire-layout formula is certified polymorphically as a local
`fun_prop` rule so `polytime` discharges block builders without nested `encProd` projections,
converting wire indices from unary to binary via `unary_to_binary` only at gate emission.
-/

public section

namespace Cslib.Complexity.RenWilliams

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Structured unary input domains -/

/-- Unary parameters `(n, N)` for `rwGenCode n N`. -/
private structure RWGenIn where
  /-- Input length `n`. -/
  n : ℕ
  /-- Half-table size `N`. -/
  N : ℕ

private enc_structure encRWGenIn : RWGenIn where
  n : encUnary, N : encUnary

-- Encoded words unchanged relative to `encProd encUnary encUnary`.
private example (q : RWGenIn) : encRWGenIn q = encProd encUnary encUnary (q.n, q.N) := rfl

/-- Unary parameters `(n, N, slot)` for one pointer-slot slice of `rwEqBlock`. -/
private structure RWSlotIn where
  /-- Input length `n`. -/
  n : ℕ
  /-- Half-table size `N`. -/
  N : ℕ
  /-- Wire-pointer equality slot `slot`. -/
  slot : ℕ

private enc_structure encRWSlotIn : RWSlotIn where
  n : encUnary, N : encUnary, slot : encUnary

/-- Unary parameters `(n, N, idx)` for one input assignment evaluation block `rwIdxGates`. -/
private structure RWIdxIn where
  /-- Input length `n`. -/
  n : ℕ
  /-- Half-table size `N`. -/
  N : ℕ
  /-- Truth-table input assignment index `idx`. -/
  idx : ℕ

private enc_structure encRWIdxIn : RWIdxIn where
  n : encUnary, N : encUnary, idx : encUnary

/-! ### 2. Polymorphic unary wire-layout and gate-combinator certificates -/

section LayoutAndGateCombinators

variable {α : Type} {encIn : α ↪ List Bool}

private theorem toBin {f : α → ℕ} (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime f encIn encNat :=
  unary_to_binary.comp hf

private theorem testBit_pt {x i : α → ℕ}
    (hx : ComputableInPolyTime x encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun a => (x a).testBit (i a)) encIn encBool :=
  binary_testBit (toBin hx) hi

attribute [local fun_prop] testBit_pt

private theorem rwGateBudget_pt {n N : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary) :
    ComputableInPolyTime (fun a => rwGateBudget (n a) (N a)) encIn encUnary := by
  polytime [rwGateBudget]

attribute [local fun_prop] rwGateBudget_pt

private theorem rwNumWires_pt {n N : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary) :
    ComputableInPolyTime (fun a => rwNumWires (n a) (N a)) encIn encUnary := by
  polytime [rwNumWires]

attribute [local fun_prop] rwNumWires_pt

private theorem rwNumEqSlots_pt {n N : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary) :
    ComputableInPolyTime (fun a => rwNumEqSlots (n a) (N a)) encIn encUnary := by
  polytime [rwNumEqSlots]

attribute [local fun_prop] rwNumEqSlots_pt

private theorem rwEvalBase_pt {n N : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary) :
    ComputableInPolyTime (fun a => rwEvalBase (n a) (N a)) encIn encUnary := by
  polytime [rwEvalBase, rwEqBase]

attribute [local fun_prop] rwEvalBase_pt

private theorem rwGateBlockLen_pt {n N : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary) :
    ComputableInPolyTime (fun a => rwGateBlockLen (n a) (N a)) encIn encUnary := by
  polytime [rwGateBlockLen]

attribute [local fun_prop] rwGateBlockLen_pt

private theorem rwIdxBlockLen_pt {n N : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary) :
    ComputableInPolyTime (fun a => rwIdxBlockLen (n a) (N a)) encIn encUnary := by
  polytime [rwIdxBlockLen]

attribute [local fun_prop] rwIdxBlockLen_pt

private theorem rwIdxStart_pt {n N idx : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun a => rwIdxStart (n a) (N a) (idx a)) encIn encUnary := by
  polytime [rwIdxStart]

attribute [local fun_prop] rwIdxStart_pt

private theorem rwOutWire_pt {n N idx : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun a => rwOutWire (n a) (N a) (idx a)) encIn encUnary := by
  polytime [rwOutWire]

private theorem rwValWire_pt {n N idx u : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encUnary) (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun a => rwValWire (n a) (N a) (idx a) (u a)) encIn encUnary := by
  polytime [rwValWire]

attribute [local fun_prop] rwValWire_pt

private theorem rwEqWire_pt {n N slot u : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary)
    (hslot : ComputableInPolyTime slot encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun a => rwEqWire (n a) (N a) (slot a) (u a)) encIn encUnary := by
  polytime [rwEqWire, rwEqBase]

attribute [local fun_prop] rwEqWire_pt

private theorem rwSlotBitBase_pt {n slot : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hslot : ComputableInPolyTime slot encIn encUnary) :
    ComputableInPolyTime (fun a => rwSlotBitBase (n a) (slot a)) encIn encUnary := by
  polytime [rwSlotBitBase]

private theorem mkGate_pt (op : Op) {xs : α → List ℕ}
    (hxs : ComputableInPolyTime xs encIn (encList encNat)) :
    ComputableInPolyTime (fun a => (op, xs a)) encIn encGate :=
  ((const op).prod hxs).of_enc_eq fun _ => rfl

private theorem mkGate1_pt (op : Op) {x : α → ℕ}
    (hx : ComputableInPolyTime x encIn encNat) :
    ComputableInPolyTime (fun a => (op, [x a])) encIn encGate :=
  mkGate_pt op (cons' hx (const []))

private theorem mkGate2_pt (op : Op) {x y : α → ℕ}
    (hx : ComputableInPolyTime x encIn encNat) (hy : ComputableInPolyTime y encIn encNat) :
    ComputableInPolyTime (fun a => (op, [x a, y a])) encIn encGate :=
  mkGate_pt op (cons' hx (cons' hy (const [])))

private theorem rwMuxGates_pt {s sel lo hi : α → ℕ}
    (hs : ComputableInPolyTime s encIn encNat) (hsel : ComputableInPolyTime sel encIn encNat)
    (hlo : ComputableInPolyTime lo encIn encNat) (hhi : ComputableInPolyTime hi encIn encNat) :
    ComputableInPolyTime (fun a => rwMuxGates (s a) (sel a) (lo a) (hi a))
      encIn (encList encGate) :=
  cons' (mkGate1_pt .not hsel)
    (cons' (mkGate2_pt .and hs hlo)
      (cons' (mkGate2_pt .and hsel hhi)
        (cons' (mkGate2_pt .or (binary_add' hs (const 1)) (binary_add' hs (const 2))) (const []))))

private theorem rwOpGates_pt {st op0 op1 op2 vA vB : α → ℕ}
    (hst : ComputableInPolyTime st encIn encUnary) (h0 : ComputableInPolyTime op0 encIn encUnary)
    (h1 : ComputableInPolyTime op1 encIn encUnary) (h2 : ComputableInPolyTime op2 encIn encUnary)
    (hvA : ComputableInPolyTime vA encIn encUnary) (hvB : ComputableInPolyTime vB encIn encUnary) :
    ComputableInPolyTime (fun a => rwOpGates (st a) (op0 a) (op1 a) (op2 a) (vA a) (vB a))
      encIn (encList encGate) := by
  have hstB := toBin hst
  have h0B := toBin h0
  have hvAB := toBin hvA
  have hvBB := toBin hvB
  exact listAppend' (listAppend' (listAppend'
    (cons' (mkGate1_pt .not hvAB)
      (cons' (mkGate2_pt .and hvAB hvBB) (cons' (mkGate2_pt .or hvAB hvBB) (const []))))
    (rwMuxGates_pt (binary_add' hstB (const 3)) h0B hstB (binary_add' hstB (const 1))))
    (rwMuxGates_pt (binary_add' hstB (const 7)) (toBin h1) h0B (binary_add' hstB (const 6))))
    (rwMuxGates_pt (binary_add' hstB (const 11)) (toBin h2) (binary_add' hstB (const 10))
      (binary_add' hstB (const 2)))

private theorem rwEqGates_pt {N n start base u : α → ℕ}
    (hN : ComputableInPolyTime N encIn encUnary) (hn : ComputableInPolyTime n encIn encUnary)
    (hstart : ComputableInPolyTime start encIn encUnary)
    (hbase : ComputableInPolyTime base encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun a => rwEqGates (N a) (n a) (start a) (base a) (u a))
      encIn (encList encGate) := by
  unfold rwEqGates
  refine mapWithInput (by polytime) ?_
  exact mkGate2_pt .and (toBin (by polytime [rwConstTrue])) (toBin (by polytime [rwInLit]))

private theorem rwSelectGates_pt {n N idx slot limit start : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hslot : ComputableInPolyTime slot encIn encUnary)
    (hlimit : ComputableInPolyTime limit encIn encUnary)
    (hstart : ComputableInPolyTime start encIn encUnary) :
    ComputableInPolyTime
      (fun a => rwSelectGates (n a) (N a) (idx a) (slot a) (limit a) (start a))
      encIn (encList encGate) := by
  unfold rwSelectGates
  refine flatMapWithInput (by polytime) ?_
  exact cons' (mkGate2_pt .and (toBin (by polytime)) (toBin (by polytime [rwConstFalse])))
    (cons' (mkGate2_pt .or (toBin (by polytime [rwConstFalse])) (toBin (by polytime))) (const []))

end LayoutAndGateCombinators

attribute [local fun_prop] testBit_pt rwGateBudget_pt rwNumWires_pt rwNumEqSlots_pt rwEvalBase_pt
  rwGateBlockLen_pt rwIdxBlockLen_pt rwIdxStart_pt rwOutWire_pt rwValWire_pt rwEqWire_pt
  rwSlotBitBase_pt rwOpGates_pt rwEqGates_pt rwSelectGates_pt

/-! ### 3. Gate-block builder certificates over structured domains -/

private theorem rwEqBlock_pt :
    ComputableInPolyTime (fun q : RWGenIn => rwEqBlock q.n q.N)
      encRWGenIn (encList encGate) := by
  unfold rwEqBlock
  refine flatMapWithInput (by polytime) ?_
  exact flatMapWith (encP := encRWSlotIn) (encA := encUnary)
    (f := fun r : RWSlotIn × ℕ =>
      rwEqGates r.1.N r.1.n (rwEqBase r.1.N + (r.1.slot * rwNumWires r.1.n r.1.N + r.2) * r.1.n)
        (rwSlotBitBase r.1.n r.1.slot) r.2)
    (par := fun p : RWGenIn × ℕ => RWSlotIn.mk p.1.n p.1.N p.2)
    (by polytime [rwEqBase]) (by polytime) (by polytime)

private theorem rwSimGateGates_pt :
    ComputableInPolyTime (fun p : RWIdxIn × ℕ => rwSimGateGates p.1.n p.1.N p.1.idx p.2)
      (encProd encRWIdxIn encUnary) (encList encGate) := by
  polytime [rwSimGateGates]

private theorem rwIdxGates_pt :
    ComputableInPolyTime (fun q : RWIdxIn => rwIdxGates q.n q.N q.idx)
      encRWIdxIn (encList encGate) := by
  have hinit : ComputableInPolyTime
      (fun q : RWIdxIn => (List.range q.n).map fun r => (Op.const (q.idx.testBit r), ([] : List ℕ)))
      encRWIdxIn (encList encGate) := by
    refine mapWithInput (by polytime) ?_
    have hop : ComputableInPolyTime (fun r : RWIdxIn × ℕ => Op.const (r.1.idx.testBit r.2))
        (encProd encRWIdxIn encUnary) encOp :=
      (ite' (encMid := encOp) (testBit_pt (encRWIdxIn_idx_polyTime (fst _ _)) (snd _ _))
        (const (.const true)) (const (.const false))).of_enc_eq
        fun r => by cases r.1.idx.testBit r.2 <;> simp
    exact (hop.prod (const [])).of_enc_eq fun _ => rfl
  unfold rwIdxGates
  exact listAppend' (listAppend' hinit (flatMapWithInput (by polytime) rwSimGateGates_pt))
    (by polytime)

/-! ### 4. End-to-end polynomial-time computability of `rwGenCode` -/

private theorem rwGenCode_in_pt :
    ComputableInPolyTime (fun q : RWGenIn => rwGenCode q.n q.N) encRWGenIn encCode := by
  have hneg : ComputableInPolyTime (fun q : RWGenIn => rwNegBlock q.N)
      encRWGenIn (encList encGate) :=
    mapWithInput (by polytime) (mkGate1_pt .not (toBin (snd encRWGenIn encUnary)))
  have heval : ComputableInPolyTime (fun q : RWGenIn => rwEvalBlock q.n q.N)
      encRWGenIn (encList encGate) := by
    unfold rwEvalBlock
    exact flatMapWithInput (by polytime)
      (ComputableInPolyTime.comp' (f := fun r : RWIdxIn => rwIdxGates r.n r.N r.idx)
        (g := fun p : RWGenIn × ℕ => RWIdxIn.mk p.1.n p.1.N p.2)
        rwIdxGates_pt (by polytime))
  have houts : ComputableInPolyTime
      (fun q : RWGenIn => (List.range (2 * q.N)).map fun idx => rwOutWire q.n q.N idx)
      encRWGenIn (encList encNat) :=
    mapWithInput (by polytime) (toBin (by polytime))
  unfold rwGenCode
  exact ((listAppend' (listAppend' (listAppend' (const _) hneg) rwEqBlock_pt) heval).prod
    houts).of_enc_eq fun _ => rfl

/-- `(n, N) ↦ rwGenCode n N` is computable in polynomial time from unary inputs `(n, N)`. -/
theorem computableInPolyTime_rwGenCode :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwGenCode p.1 p.2)
      (encProd encUnary encUnary) encCode :=
  ComputableInPolyTime.comp' (f := fun q : RWGenIn => rwGenCode q.n q.N)
    (g := fun p : ℕ × ℕ => RWGenIn.mk p.1 p.2)
    rwGenCode_in_pt encRWGenIn_mk_deg.computableInPolyTime

end Cslib.Complexity.RenWilliams
