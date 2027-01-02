/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Gain
import CslibFrontier.Computability.Complexity.Problems.MaxCut.Gate
import CslibFrontier.Computability.Complexity.Problems.MaxCut.MonitorTail
import CslibFrontier.Computability.Complexity.Problems.MaxCut.Tier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Indexed gate and monitor edges for one circuit copy

Emit one weighted graph from forward-order gate rows. Each detector's gain
comes from its own gate arms and monitor chain block.
-/

public section

namespace Cslib.Complexity.MaxCut

/-- Address of a local vertex slot. Slots below 64 of distinct `(copy, index)`
owners are disjoint; indices start one block after the global references. -/
def gateSlot (copy : Bool) (index slot : ℕ) : ℕ :=
  128 * (index + 1) + 64 * copy.toNat + slot

open Turing.MultiTapeTM ComputableInPolyTime in
/-- A local slot uses a computed copy bit and a binary owner index. -/
private theorem gateSlotWithCopy_polyTime {α : Type} {enc : α ↪ List Bool}
    {copy : α → Bool} {index : α → ℕ} (slot : ℕ)
    (hc : ComputableInPolyTime copy enc encBool) (hi : ComputableInPolyTime index enc encNat) :
    ComputableInPolyTime (fun x => gateSlot (copy x) (index x) slot) enc encNat := by
  have hcopy : ComputableInPolyTime (fun x => 64 * (copy x).toNat) enc encNat := by
    have h : ComputableInPolyTime (fun x => if copy x then 64 else 0) enc encNat :=
      hc.ite (const 64) (const 0)
    refine h.of_enc_eq ?_
    intro x
    cases copy x <;> rfl
  exact binary_add' (binary_add' (binary_mul' (const 128) (binary_add' hi (const 1)))
    hcopy) (const slot)

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The binary address of a computed index in a fixed circuit copy. -/
theorem gateSlot_polyTime {α : Type} {enc : α ↪ List Bool} {index : α → ℕ}
    (copy : Bool) (slot : ℕ) (hi : ComputableInPolyTime index enc encNat) :
    ComputableInPolyTime (fun x => gateSlot copy (index x) slot) enc encNat :=
  gateSlotWithCopy_polyTime slot (const copy) hi

/-- Local slots lie beyond all global labels. -/
theorem gateSlot_ge (copy : Bool) (index slot : ℕ) : 128 ≤ gateSlot copy index slot := by
  unfold gateSlot
  omega

/-- Local slots and global labels are disjoint. -/
theorem gateSlot_ne_of_lt (copy : Bool) (index slot : ℕ) {v : ℕ} (hv : v < 128) :
    gateSlot copy index slot ≠ v :=
  Nat.ne_of_gt (hv.trans_le (gateSlot_ge copy index slot))

/-- Under the slot bound, a label determines its circuit copy, owner index,
and slot. -/
theorem gateSlot_eq_iff {copy other : Bool} {i j s t : ℕ} (hs : s < 64) (ht : t < 64) :
    gateSlot copy i s = gateSlot other j t ↔ copy = other ∧ i = j ∧ s = t := by
  constructor
  · intro h
    cases copy <;> cases other <;> dsimp [gateSlot] at h <;>
      first
      | exact ⟨rfl, by omega, by omega⟩
      | exfalso; omega
  · rintro ⟨rfl, rfl, rfl⟩
    rfl
/-- The shared wire label for a circuit address, including pins and gates. -/
def cutWire (copy : Bool) (address : ℕ) : ℕ :=
  gateSlot copy address 0

/-- Wires occupy slot zero in their owner block. -/
theorem cutWire_eq_gateSlot (copy : Bool) (address : ℕ) :
    cutWire copy address = gateSlot copy address 0 := by
  simp only [cutWire]

/-- The label of a `y` monitor in the selected copy. -/
private def cutY (copy : Bool) (index : ℕ) : ℕ :=
  gateSlot copy index 1

/-- A `y` monitor uses slot 1 of its copy and index. -/
private theorem cutY_eq_gateSlot (copy : Bool) (index : ℕ) :
    cutY copy index = gateSlot copy index 1 := by
  rfl
/-- The label of a `z` monitor in the selected copy. -/
private def cutZ (copy : Bool) (index : ℕ) : ℕ :=
  gateSlot copy index 2

/-- A `z` monitor uses slot 2 of its copy and index. -/
private theorem cutZ_eq_gateSlot (copy : Bool) (index : ℕ) :
    cutZ copy index = gateSlot copy index 2 := by
  rfl
/-- The addresses and remaining depth of one gate row in a circuit copy.
`level` is zero for the last row and increases toward the primary inputs. -/
structure GateLayout where
  /-- The circuit copy. -/
  copy : Bool
  /-- Circuit address of the gate output. -/
  output : ℕ
  /-- Circuit address of the first operand. -/
  left : ℕ
  /-- Circuit address of the second operand. -/
  right : ℕ
  /-- Number of rows after this one. -/
  level : ℕ

open Turing.MultiTapeTM in
/-- The copy bit followed by binary wire addresses and a unary monitor level. -/
private enc_structure encGateLayout : GateLayout where
  copy : encBool, output : encNat, left : encNat, right : encNat, level : encUnary

private def GateLayout.upperAux (g : GateLayout) (first : Bool) (i : ℕ) : ℕ :=
  gateSlot g.copy g.output ((if first then 3 else 10) + i)

/-- A gate's upper-arm ports. Its operands, gate, monitor, and references
use shared addresses; the seven extra vertices are private to the arm. -/
private def GateLayout.upperLabel (g : GateLayout) (first : Bool) : InputArmVertex → ℕ
  | .input => cutWire g.copy (if first then g.left else g.right)
  | .gate => cutWire g.copy g.output
  | .monitor => cutZ g.copy (2 * g.level + if first then 3 else 2)
  | .zero => 0
  | .one => 1
  | .alpha => g.upperAux first 0
  | .beta => g.upperAux first 1
  | .gamma => g.upperAux first 2
  | .u1 => g.upperAux first 3
  | .u2 => g.upperAux first 4
  | .u3 => g.upperAux first 5
  | .u4 => g.upperAux first 6

private def GateLayout.lowerAux (g : GateLayout) (i : ℕ) : ℕ :=
  gateSlot g.copy g.output (17 + i)

/-- A gate's lower-arm ports and its twelve private auxiliary vertices. -/
private def GateLayout.lowerLabel (g : GateLayout) : LowerArmVertex → ℕ
  | .left => cutWire g.copy g.left
  | .right => cutWire g.copy g.right
  | .gate => cutWire g.copy g.output
  | .monitor => cutY g.copy (2 * g.level + 2)
  | .zero => 0
  | .one => 1
  | .leftSigma => g.lowerAux 0
  | .rightSigma => g.lowerAux 1
  | .leftTau => g.lowerAux 2
  | .rightTau => g.lowerAux 3
  | .leftDelta => g.lowerAux 4
  | .rightDelta => g.lowerAux 5
  | .beta => g.lowerAux 6
  | .gamma => g.lowerAux 7
  | .u9 => g.lowerAux 8
  | .u10 => g.lowerAux 9
  | .u11 => g.lowerAux 10
  | .u12 => g.lowerAux 11
/-- Assign wire addresses and monitor levels to forward-order predecessor rows. -/
def gateLayouts (copy : Bool) (firstWire : ℕ) (rows : List (ℕ × ℕ)) : List GateLayout :=
  rows.mapIdx fun j row => ⟨copy, firstWire + j, row.1, row.2, rows.length - 1 - j⟩

/-- A gate's address is its row index offset by the first gate address,
and its level counts the rows that follow it. -/
theorem mem_gateLayouts_iff {copy : Bool} {firstWire : ℕ} {rows : List (ℕ × ℕ)}
    {g : GateLayout} : g ∈ gateLayouts copy firstWire rows ↔
      ∃ j : Fin rows.length,
        g = ⟨copy, firstWire + j, rows[j].1, rows[j].2, rows.length - 1 - j⟩ := by
  rw [gateLayouts, List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, hjg⟩
    have hidx : j < rows.length := by simpa only [List.length_mapIdx] using hj
    rw [List.getElem_mapIdx] at hjg
    exact ⟨⟨j, hidx⟩, hjg.symm⟩
  · rintro ⟨j, rfl⟩
    refine ⟨j, ?_, ?_⟩
    · simpa only [List.length_mapIdx] using j.isLt
    · rw [List.getElem_mapIdx]
      rfl

/-- Distinct row indices emit distinct gate layouts. -/
theorem gateLayouts_nodup (copy : Bool) (firstWire : ℕ) (rows : List (ℕ × ℕ)) :
    (gateLayouts copy firstWire rows).Nodup := by
  rw [gateLayouts, List.nodup_iff_injective_getElem]
  intro i j hij
  dsimp only at hij
  rw [List.getElem_mapIdx, List.getElem_mapIdx] at hij
  exact Fin.ext (Nat.add_left_cancel (congrArg GateLayout.output hij))

/-- In a fixed copy, one monitor-block level identifies one gate row. -/
private theorem GateLayout.eq_of_level_eq {copy : Bool} {firstWire : ℕ} {rows : List (ℕ × ℕ)}
    {g h : GateLayout} (hg : g ∈ gateLayouts copy firstWire rows)
    (hh : h ∈ gateLayouts copy firstWire rows) (he : g.level = h.level) : g = h := by
  obtain ⟨j, rfl⟩ := mem_gateLayouts_iff.mp hg
  obtain ⟨k, rfl⟩ := mem_gateLayouts_iff.mp hh
  have hj := j.isLt
  have hk := k.isLt
  dsimp only at he
  have hjk : j = k := Fin.ext (by omega)
  subst k
  rfl
/-- All three gate arms in the proportions of Figure 4, including the
three edges to the monitor chain. -/
def GateLayout.armEdges (g : GateLayout) : List WeightedEdge :=
  scaleWeights (2 ^ (10 * g.level + 14)) (inputArmEdges (g.upperLabel true)) ++
    scaleWeights (2 ^ (10 * g.level + 8)) (inputArmEdges (g.upperLabel false)) ++
    scaleWeights (2 ^ (10 * g.level + 10)) (lowerArmEdges g.lowerLabel)

/-- The chain links and reference edges for this gate's monitor block.
The edge out of the report belongs to the next block or the report tail. -/
def GateLayout.chainEdges (g : GateLayout) : List WeightedEdge :=
  let i := 2 * g.level
  let w := 2 ^ (4 * g.level + 5)
  let y := cutY g.copy
  let z := cutZ g.copy
  [⟨y (i + 3), z (i + 3), 16 * w⟩, ⟨z (i + 3), y (i + 2), 8 * w⟩,
    ⟨y (i + 2), z (i + 2), 4 * w⟩, ⟨z (i + 2), y (i + 1), 2 * w⟩,
    ⟨z (i + 3), 0, 2 ^ (10 * g.level + 14) + 8 * w⟩,
    ⟨y (i + 2), 1, 2 ^ (10 * g.level + 10) + 4 * w⟩,
    ⟨z (i + 2), 0, 2 ^ (10 * g.level + 8) + 2 * w⟩,
    ⟨y (i + 1), 1, w⟩]

/-- Extra reference links at the head of a copy's monitor chain.
Its outgoing link of weight `2^(4 * rows + 5)` is supplied by the first
block, or by the report tail in the empty circuit. -/
private def monitorHeadEdges (copy : Bool) (rows : ℕ) : List WeightedEdge :=
  let head := cutY copy (2 * rows + 1)
  let w := 2 ^ (4 * rows + 5)
  [⟨head, 0, 2 * w⟩, ⟨head, 1, w⟩]

/-- The selector at the end of the copy's own monitor chain. -/
def cutSelector (copy : Bool) : ℕ := 2 + 2 * copy.toNat

/-- The two selectors occupy global labels 2 and 4. -/
theorem cutSelector_eq (copy : Bool) : cutSelector copy = 2 + 2 * copy.toNat := by
  simp only [cutSelector]

/-- The vertices of the bottom pair and its already allocated boundary ports. -/
private def cutTailLabel (copy : Bool) : MonitorTailVertex → ℕ
  | .previous => cutZ copy 1
  | .y => cutY copy 0
  | .z => cutZ copy 0
  | .ownSelector => cutSelector copy
  | .otherSelector => cutSelector (!copy)
  | .zero => 0
  | .one => 1

/-- The end of a monitor chain, including the selector-balancing links. -/
private def cutMonitorTailEdges (copy : Bool) : List WeightedEdge :=
  [⟨cutY copy 1, cutZ copy 1, 32⟩, ⟨cutZ copy 1, 0, 16⟩] ++
    monitorTailEdges (cutTailLabel copy) ++
    [⟨cutSelector copy, 0, 8⟩, ⟨cutSelector (!copy), 1, 2⟩]

/-- The shared-weight tier of gate and monitor edges of one circuit copy.
The head, block boundaries, and report tail are joined without repeating
any occurrence of a chain link. -/
def cutGateMonitorEdges (copy : Bool) (firstWire : ℕ) (rows : List (ℕ × ℕ)) :
    List WeightedEdge :=
  monitorHeadEdges copy rows.length ++
    (gateLayouts copy firstWire rows).flatMap (fun g => g.armEdges ++ g.chainEdges) ++
    cutMonitorTailEdges copy

section

open Turing.MultiTapeTM ComputableInPolyTime

private theorem upperEdges_polyTime {α : Type} {enc : α ↪ List Bool}
    {label : α → InputArmVertex → ℕ}
    (hl : ∀ v, ComputableInPolyTime (fun x => label x v) enc encNat) :
    ComputableInPolyTime (fun x => inputArmEdges (label x)) enc (encList encWeightedEdge) := by
  dsimp only [inputArmEdges]
  repeat' first
    | apply cons'
    | exact encWeightedEdge_mk_polyTime (hl _) (hl _) (const _)
    | exact const []

private theorem lowerEdges_polyTime {α : Type} {enc : α ↪ List Bool}
    {label : α → LowerArmVertex → ℕ}
    (hl : ∀ v, ComputableInPolyTime (fun x => label x v) enc encNat) :
    ComputableInPolyTime (fun x => lowerArmEdges (label x)) enc (encList encWeightedEdge) := by
  dsimp only [lowerArmEdges]
  repeat' first
    | apply cons'
    | exact encWeightedEdge_mk_polyTime (hl _) (hl _) (const _)
    | exact const []

/-- Computing an upper port uses the gate's binary addresses and unary monitor level. -/
private theorem GateLayout.upperLabel_polyTime {α : Type} {enc : α ↪ List Bool}
    {g : α → GateLayout} (hg : ComputableInPolyTime g enc encGateLayout)
    (first : Bool) (v : InputArmVertex) :
    ComputableInPolyTime (fun x => (g x).upperLabel first v) enc encNat := by
  have hc := encGateLayout_copy_polyTime hg
  have ho := encGateLayout_output_polyTime hg
  have hl := encGateLayout_left_polyTime hg
  have hr := encGateLayout_right_polyTime hg
  have hk := encGateLayout_level_polyTime hg
  cases first <;> cases v <;>
    simp only [GateLayout.upperLabel, GateLayout.upperAux,
      cutWire_eq_gateSlot, cutZ_eq_gateSlot, ↓reduceIte] <;>
    first
    | exact gateSlotWithCopy_polyTime _ hc ho
    | exact gateSlotWithCopy_polyTime 0 hc hl
    | exact gateSlotWithCopy_polyTime 0 hc hr
    | exact gateSlotWithCopy_polyTime 2 hc
        (unary_to_binary.comp (unary_add' (unary_mul' (const 2) hk) (const _)))
    | exact const _

/-- Computing a lower port uses the gate's binary addresses and unary monitor level. -/
private theorem GateLayout.lowerLabel_polyTime {α : Type} {enc : α ↪ List Bool}
    {g : α → GateLayout} (hg : ComputableInPolyTime g enc encGateLayout) (v : LowerArmVertex) :
    ComputableInPolyTime (fun x => (g x).lowerLabel v) enc encNat := by
  have hc := encGateLayout_copy_polyTime hg
  have ho := encGateLayout_output_polyTime hg
  have hl := encGateLayout_left_polyTime hg
  have hr := encGateLayout_right_polyTime hg
  have hk := encGateLayout_level_polyTime hg
  cases v <;> simp only [GateLayout.lowerLabel, GateLayout.lowerAux,
      cutWire_eq_gateSlot, cutY_eq_gateSlot] <;>
    first
    | exact gateSlotWithCopy_polyTime _ hc ho
    | exact gateSlotWithCopy_polyTime 0 hc hl
    | exact gateSlotWithCopy_polyTime 0 hc hr
    | exact gateSlotWithCopy_polyTime 1 hc
        (unary_to_binary.comp (unary_add' (unary_mul' (const 2) hk) (const _)))
    | exact const _

private theorem gateBlock_polyTime {α : Type} {enc : α ↪ List Bool}
    {gate : α → GateLayout} (hg : ComputableInPolyTime gate enc encGateLayout) :
    ComputableInPolyTime (fun x => (gate x).armEdges ++ (gate x).chainEdges)
      enc (encList encWeightedEdge) := by
  have hk := encGateLayout_level_polyTime hg
  apply listAppend'
  · have hu := GateLayout.upperLabel_polyTime hg
    have hd := GateLayout.lowerLabel_polyTime hg
    have hs (a : ℕ) := binary_two_pow.comp (unary_add' (unary_mul' (const 10) hk) (const a))
    exact listAppend'
      (listAppend' (scaleWeights_polyTime (hs 14) (upperEdges_polyTime (hu true)))
        (scaleWeights_polyTime (hs 8) (upperEdges_polyTime (hu false))))
      (scaleWeights_polyTime (hs 10) (lowerEdges_polyTime hd))
  · have hi (a : ℕ) := unary_to_binary.comp (unary_add' (unary_mul' (const 2) hk) (const a))
    have hc := encGateLayout_copy_polyTime hg
    have hy (a : ℕ) := gateSlotWithCopy_polyTime 1 hc (hi a)
    have hz (a : ℕ) := gateSlotWithCopy_polyTime 2 hc (hi a)
    have hw := binary_two_pow.comp (unary_add' (unary_mul' (const 4) hk) (const 5))
    have hmul (a : ℕ) := binary_mul' (const a) hw
    have hs (a : ℕ) := binary_two_pow.comp (unary_add' (unary_mul' (const 10) hk) (const a))
    have hsum (a b : ℕ) := binary_add' (hs a) (hmul b)
    simp only [GateLayout.chainEdges, cutY_eq_gateSlot, cutZ_eq_gateSlot]
    repeat' first
      | apply cons'
      | exact encWeightedEdge_mk_polyTime (hy _) (hz _) (hmul _)
      | exact encWeightedEdge_mk_polyTime (hz _) (hy _) (hmul _)
      | exact encWeightedEdge_mk_polyTime (hy _) (const _) (hsum _ _)
      | exact encWeightedEdge_mk_polyTime (hz _) (const _) (hsum _ _)
      | exact encWeightedEdge_mk_polyTime (hy _) (const _) hw
      | exact const []

/-- The forward list of gate layouts is computed from the indexed rows. -/
private theorem gateLayouts_polyTime {α : Type} {enc : α ↪ List Bool}
    {first : α → ℕ} {rows : α → List (ℕ × ℕ)} (copy : Bool)
    (hf : ComputableInPolyTime first enc encNat)
    (hr : ComputableInPolyTime rows enc (encList (encProd encNat encNat))) :
    ComputableInPolyTime (fun x => gateLayouts copy (first x) (rows x))
      enc (encList encGateLayout) := by
  let e := encProd (encProd encNat encNat) encUnary
  let emit (x : α) (p : (ℕ × ℕ) × ℕ) : GateLayout :=
    ⟨copy, first x + p.2, p.1.1, p.1.2, (rows x).length - 1 - p.2⟩
  have hx := fst enc e
  have hentry := snd enc e
  have hi := (snd (encProd encNat encNat) encUnary).comp hentry
  have hrow := (fst (encProd encNat encNat) encUnary).comp hentry
  have hemit : ComputableInPolyTime (fun p : α × ((ℕ × ℕ) × ℕ) => emit p.1 p.2)
      (encProd enc e) encGateLayout :=
    encGateLayout_mk_polyTime (const copy)
      (binary_add' (hf.comp hx) (unary_to_binary.comp hi))
      ((fst encNat encNat).comp hrow) ((snd encNat encNat).comp hrow)
      (unary_sub' (unary_sub' ((length_list' hr).comp hx) (const 1)) hi)
  simpa only [gateLayouts, List.mapIdx_eq_zipIdx_map, Function.comp_apply, emit] using
    mapWithInput (f := emit) ((zipIdx (encProd encNat encNat)).comp hr) hemit

/-- Emit the head, one block per row, and the fixed tail in polynomial time.
Wire labels are binary; row counts are unary before exponentiation. -/
theorem cutGateMonitorEdges_polyTime {α : Type} {enc : α ↪ List Bool}
    {first : α → ℕ} {rows : α → List (ℕ × ℕ)} (copy : Bool)
    (hf : ComputableInPolyTime first enc encNat)
    (hr : ComputableInPolyTime rows enc (encList (encProd encNat encNat))) :
    ComputableInPolyTime (fun x => cutGateMonitorEdges copy (first x) (rows x))
      enc (encList encWeightedEdge) := by
  have hn := length_list' hr
  have hblocks := flatMapWithInput (f := fun (_ : α) (g : GateLayout) => g.armEdges ++ g.chainEdges)
    (gateLayouts_polyTime copy hf hr) (gateBlock_polyTime (snd enc encGateLayout))
  have hhead : ComputableInPolyTime (fun x => monitorHeadEdges copy (rows x).length)
      enc (encList encWeightedEdge) := by
    have hy := gateSlot_polyTime copy 1
      (unary_to_binary.comp (unary_add' (unary_mul' (const 2) hn) (const 1)))
    have hw := binary_two_pow.comp (unary_add' (unary_mul' (const 4) hn) (const 5))
    simpa only [monitorHeadEdges, cutY_eq_gateSlot, Function.comp_apply] using
      (encWeightedEdge_mk_polyTime hy (const 0) (binary_mul' (const 2) hw)).cons'
        ((encWeightedEdge_mk_polyTime hy (const 1) hw).cons' (const []))
  simpa only [cutGateMonitorEdges] using
      listAppend' (listAppend' hhead hblocks) (const (cutMonitorTailEdges copy))

end

private theorem endpoints_append (E F : List WeightedEdge) :
    endpoints (E ++ F) = endpoints E ++ endpoints F :=
  List.flatMap_append
private theorem GateLayout.monitorOwner_of_mem (g : GateLayout) (copy : Bool)
    {i slot : ℕ} (hslot : slot = 1 ∨ slot = 2)
    (hm : gateSlot copy i slot ∈ endpoints (g.armEdges ++ g.chainEdges)) :
    copy = g.copy ∧ (i = 2 * g.level + 3 ∨ i = 2 * g.level + 2 ∨
      (slot = 1 ∧ i = 2 * g.level + 1)) := by
  have hEq (j t : ℕ) (ht : t < 64) :
      gateSlot copy i slot = gateSlot g.copy j t ↔ copy = g.copy ∧ i = j ∧ slot = t :=
    gateSlot_eq_iff (by omega) ht
  have hlow (v : ℕ) (hv : v < 128) : gateSlot copy i slot ≠ v :=
    gateSlot_ne_of_lt copy i slot hv
  simp only [GateLayout.armEdges, endpoints_append, endpoints_scaleWeights,
    List.mem_append] at hm
  rcases hslot with rfl | rfl <;>
    simp (disch := decide) [endpoints, inputArmEdges, lowerArmEdges, GateLayout.upperLabel,
      GateLayout.lowerLabel, GateLayout.upperAux, GateLayout.lowerAux, GateLayout.chainEdges,
      cutWire, cutY, cutZ, hEq, hlow] at hm <;> tauto
/-- Each of a gate's three interior monitors receives ordinary gain only
from that gate's own arm and chain edges. -/
theorem cutGateMonitorEdges_gain_at_detector (g : GateLayout) (other : Bool)
    (firstWire : ℕ) (rows : List (ℕ × ℕ)) (side : ℕ → Bool)
    (hg : g ∈ gateLayouts g.copy firstWire rows) {i slot : ℕ}
    (hi : (slot = 2 ∧ i = 2 * g.level + 3) ∨
      ((slot = 1 ∨ slot = 2) ∧ i = 2 * g.level + 2)) :
    let v := gateSlot g.copy i slot
    vertexGain (cutGateMonitorEdges other firstWire rows) side v =
      if g.copy = other then vertexGain (g.armEdges ++ g.chainEdges) side v else 0 := by
  dsimp only
  let v := gateSlot g.copy i slot
  have hs : slot = 1 ∨ slot = 2 := by omega
  have hlo : 1 < i := by omega
  have hEq (b : Bool) (j t : ℕ) (ht : t < 64) :
      v = gateSlot b j t ↔ g.copy = b ∧ i = j ∧ slot = t :=
    gateSlot_eq_iff (by omega) ht
  have hlow (w : ℕ) (hw : w < 128) : v ≠ w :=
    gateSlot_ne_of_lt g.copy i slot hw
  have hsel (b : Bool) : v ≠ cutSelector b := by
    apply hlow
    cases b <;> decide
  have hh : v ∉ endpoints (monitorHeadEdges other rows.length) := by
    simp (disch := decide) [monitorHeadEdges, endpoints, cutY, hEq, hlow]
    omega
  have ht : v ∉ endpoints (cutMonitorTailEdges other) := by
    simp (disch := decide) [cutMonitorTailEdges, monitorTailEdges, cutTailLabel, endpoints,
      cutY, cutZ, hEq, hlow, hsel]
    omega
  rw [cutGateMonitorEdges, vertexGain_append, vertexGain_append,
    vertexGain_eq_zero_of_not_mem_endpoints hh side,
    vertexGain_eq_zero_of_not_mem_endpoints ht side, zero_add, add_zero]
  have owner (h : GateLayout) (hm : h ∈ gateLayouts other firstWire rows)
      (hv : v ∈ endpoints (h.armEdges ++ h.chainEdges)) : g.copy = other ∧ h.level = g.level := by
    have hn := h.monitorOwner_of_mem g.copy hs hv
    have hc : h.copy = other := by
      obtain ⟨_, rfl⟩ := mem_gateLayouts_iff.mp hm
      rfl
    exact ⟨hn.1.trans hc, by omega⟩
  by_cases hcopy : g.copy = other
  · subst other
    rw [ite_eq_left rfl]
    apply vertexGain_flatMap_eq_of_zero _ _ _ (gateLayouts_nodup _ _ _) hg
    intro h hm hn
    apply vertexGain_eq_zero_of_not_mem_endpoints _ side
    exact fun hv => hn (GateLayout.eq_of_level_eq hm hg (owner h hm hv).2)
  · rw [ite_eq_right hcopy]
    apply vertexGain_eq_zero_of_not_mem_endpoints _ side
    rw [endpoints, List.flatMap_assoc]
    intro hm
    obtain ⟨h, hmem, hv⟩ := List.mem_flatMap.mp hm
    exact hcopy (owner h hmem hv).1
private def countLink (edges : List WeightedEdge) (u v weight : ℕ) : ℕ :=
  edges.countP fun e => (e.u == u) && (e.v == v) && (e.weight == weight)

private example :
    let edges := cutGateMonitorEdges false 2 [(0, 1)]
    let gate : GateLayout := ⟨false, 2, 0, 1, 0⟩
    countLink edges (gate.upperLabel true .gamma) (cutZ false 3) (2 ^ 14) = 1 ∧
    countLink edges (cutY false 3) (cutZ false 3) 512 = 1 ∧
    countLink edges (cutZ false 2) (cutY false 1) 64 = 1 := by decide

private example :
    let edges := cutGateMonitorEdges true 2 []
    countLink edges (cutY true 1) 1 32 = 1 ∧
    countLink edges (cutY true 1) (cutZ true 1) 32 = 1 := by decide

private example :
    let detector := cutZ false 3
    vertexGain (cutGateMonitorEdges false 2 [(0, 1)]) (fun _ => false) detector = 33792 ∧
    vertexGain (cutGateMonitorEdges true 2 [(0, 1)]) (fun _ => false) detector = 0 := by
  decide

private example :
    let missing : GateLayout := ⟨false, 2, 0, 1, 0⟩
    let detector := cutZ false 3
    vertexGain (cutGateMonitorEdges false 2 []) (fun _ => false) detector = 0 ∧
      vertexGain (missing.armEdges ++ missing.chainEdges) (fun _ => false) detector =
        33792 := by
  decide

private example :
    let last : GateLayout := ⟨false, 3, 0, 1, 0⟩
    let boundary := cutY false 3
    vertexGain (cutGateMonitorEdges false 2 [(0, 1), (0, 1)]) (fun _ => false) boundary =
        2048 ∧
      vertexGain (last.armEdges ++ last.chainEdges) (fun _ => false) boundary = 512 := by
  decide

private example :
    let first := cutGateMonitorEdges false 2 []
    let second := cutGateMonitorEdges true 2 []
    let side : ℕ → Bool := fun _ => false
    vertexGain (first ++ second) side 2 = 20 ∧
      vertexGain first side 2 = 16 ∧ vertexGain second side 2 = 4 := by
  decide

private theorem not_mem_endpoints_gateBlock_of_ne (g : GateLayout) {v : ℕ}
    (hslot : ∀ j s, s < 29 → v ≠ gateSlot g.copy j s)
    (hz : v ≠ 0) (ho : v ≠ 1) :
    v ∉ endpoints (g.armEdges ++ g.chainEdges) := by
  simp only [GateLayout.armEdges, endpoints_append, endpoints_scaleWeights, List.mem_append,
    not_or]
  simp (disch := decide) [endpoints, inputArmEdges, lowerArmEdges, GateLayout.upperLabel,
    GateLayout.lowerLabel, GateLayout.upperAux, GateLayout.lowerAux, GateLayout.chainEdges,
    cutWire, cutY, cutZ, hslot, hz, ho]

private theorem not_mem_endpoints_cutGateMonitorEdges_of_ne {v : ℕ}
    (other : Bool) (firstWire : ℕ) (rows : List (ℕ × ℕ))
    (hslot : ∀ j s, s < 29 → v ≠ gateSlot other j s)
    (hz : v ≠ 0) (ho : v ≠ 1) (hsel : ∀ b, v ≠ cutSelector b) :
    v ∉ endpoints (cutGateMonitorEdges other firstWire rows) := by
  simp only [cutGateMonitorEdges, endpoints_append, List.mem_append, not_or]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp (disch := decide) [monitorHeadEdges, endpoints, cutY, hslot, hz, ho]
  · rw [endpoints, List.flatMap_assoc]
    intro hm
    obtain ⟨g, hg, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨_, rfl⟩ := mem_gateLayouts_iff.mp hg
    exact not_mem_endpoints_gateBlock_of_ne _ hslot hz ho hm
  · simp (disch := decide) [cutMonitorTailEdges, monitorTailEdges, cutTailLabel,
      endpoints, cutY, cutZ, hslot, hz, ho, hsel]

/-- A valid slot has no endpoints in the other copy's gate tier. -/
theorem slot_not_mem_cutGateMonitorEdges_other (copy other : Bool)
    (firstWire : ℕ) (rows : List (ℕ × ℕ)) (i slot : ℕ) (hs : slot < 64)
    (hne : copy ≠ other) :
    gateSlot copy i slot ∉ endpoints (cutGateMonitorEdges other firstWire rows) := by
  apply not_mem_endpoints_cutGateMonitorEdges_of_ne other firstWire rows
  · intro j s ht he
    exact hne ((gateSlot_eq_iff hs (by omega)).mp he).1
  · exact gateSlot_ne_of_lt copy i slot (by decide : 0 < 128)
  · exact gateSlot_ne_of_lt copy i slot (by decide : 1 < 128)
  · intro b
    apply gateSlot_ne_of_lt
    cases b <;> decide

private example :
    let first := cutGateMonitorEdges false 2 []
    let second := cutGateMonitorEdges true 2 []
    let side : ℕ → Bool := fun _ => false
    let v := gateSlot false 0 65
    v ∈ endpoints second ∧ gateSlot true 0 1 ∈ endpoints second ∧
      vertexGain (first ++ second) side v = 32 ∧ vertexGain first side v = 0 := by
  decide

end Cslib.Complexity.MaxCut
