/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectedLayout
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGuessTape
public import CslibFrontier.Computability.WordRAM.CheckedChoice

/-!
# Guard the physical slot writer by payload admission

The low bank decides whether the raw payload names a child. On rejection the
guard skips all writes. On acceptance the high bank chooses the cheaper layout
and emits the six fields for each child arc.

## Main results

* `after_admission` preserves the admission bit and bounds the running time on
  both branches. Only the scratch table and the output records may change.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingSlots

open WordRAM Geometry SixPartyLayout ShrinkVertexStep

/-- One zero register, ten layout registers and the slot writer. -/
abbrev bankSize := 1 + 10 + 3 + 78

/-- The high bank computes its own layout from the admitted width table. -/
@[expose] def install (j out : ℕ) : Code .exact bankSize :=
  NativeSelectedSlots.code (Code.followedBy (.skip : Code .exact 1) NativeLayout.code)
    (Fin.natAdd 1 NativeLayout.result) (2 ^ j) out

/-- The fixed register arguments of layout selection and both slot orientations. -/
@[expose] def start (n j r out wb table dst : ℕ) (mem : ℕ → ℕ) : Data bankSize :=
  let base : Data 1 := ⟨![0], mem⟩
  let m := bundleCount n j r * (3 * quarter (2 ^ j))
  let args : Fin 10 → ℕ := ![wb, m, 0, 0, 0, 0, 0, 0, 0, 0]
  NativeSelectedSlots.initial (Data.banks base args) n j r out wb table dst

variable {K I : Type} [CommSemiring K] {S : ShrinkGrid K} {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} (N : A.Network K)
  {B : I → Level (n * 2 ^ tagBits (2 ^ j)) out r} (placement : (i : I) → ShrinkVertexStep A (B i))

/-- Number of physical motif rows. -/
abbrev count (n j r : ℕ) := bundleCount n j r * (3 * quarter (2 ^ j))

/-- Number of child arc records, independent of orientation. -/
abbrev arcs (n j r out : ℕ) := (n * 2 ^ tagBits (2 ^ j)) * out * 2 ^ r

/-- A witness for the weighted child includes its selected layout and exact physical
payload, along with the packed network from which the native slot fields are read. -/
structure Child (idx : S.GuessIndex (count n j r) I) (i : I) where
  /-- The term whose slot widths are installed. -/
  term : (placement i).geometry.PackedTerm ((placement i).inputNetwork N) (placement i).layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))
  /-- The selected grid witnesses. -/
  grid : S.SelectedGridTerm ((placement i).inputNetwork N) term
  /-- The chosen orientation minimizes the score. -/
  selected : (placement i).layout = cheaperLayout term.width
  /-- Row demands and payloads agree with the physical order. -/
  physical : ∀ t, let a := (placement i).motifAt t
    term.order.demandAt ((placement i).inputNetwork N).width a = idx.demand t ∧
      ∀ e, ((grid.choice a).val e).val =
        (idx.rows i t).val (supplyOrder.symm e)

/-- Result register of the layout pass. -/
abbrev layoutReg : Fin bankSize :=
  Fin.castAdd 78 (Fin.castAdd 3 (Fin.natAdd 1 NativeLayout.result))

/-- Each six-word record occupies its position in the selected layout. -/
@[expose] def records {idx : S.GuessIndex (count n j r) I} {i : I}
    (child : Child N placement idx i) (dst : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ a (c : Fin 6), mem (dst + ((placement i).slotRow.symm a).val * 6 + c.val) =
    NativeSlotRecord.fields (placement i) child.term.width a c

/-- Run a slot pass only for an admitted payload. Rejection leaves the entire
post-admission memory intact. -/
theorem after_admission {k w ticks R wb table dst : ℕ} {p : Code .exact k} {x y : Data k}
    (result : Fin k) (idx : S.GuessIndex (count n j r) I) (words : PayloadTape (count n j r))
    (children : ∀ i, Child N placement idx i)
    (run : ExecWithin w p x y ticks)
    (answer : y.regs result = ((PayloadCodec.ofIndex idx).read words).isSome.toNat)
    (tape : ∀ (i : Fin (count n j r)) (c : Fin 8),
      let u := gridCopies (idx.demand i) S.resolution S.power
      y.mem (wb + i.val * 8 + c.val) = u * S.power +
        if words i c ≤ u * (S.shape (idx.direction i)).bound then words i c else 0)
    (bounded : ∀ e, N.width e ≤ R) (before : wb + count n j r * 8 ≤ table)
    (scratch : table + 16 ≤ dst) (room : Fits w (dst + arcs n j r out * 6))
    (degree : Fits w out)
    (scores : Fits w (count n j r * (41 * ((R + 1) * S.fieldFactor) ^ 2))) :
    let decoded := (PayloadCodec.ofIndex idx).read words
    let regs := (start n j r out wb table dst x.mem).regs
    ∃ z, ExecWithin w (CheckedChoice.writer p result (install j out) 0)
        (Data.banks x regs) z
        (ticks + (if decoded.isSome then 51 * count n j r + 106 * arcs n j r out + 66 else 2)) ∧
      z.regs (result.castAdd bankSize) = decoded.isSome.toNat ∧
      (decoded = none → z.mem = y.mem) ∧
      (∀ i, decoded = some i → records N placement (children i) dst z.mem ∧
        z.regs (Fin.natAdd k layoutReg) = (placement i).layout.toNat) ∧
      ∀ a, (a < table ∨ table + 16 ≤ a) → (a < dst ∨ dst + arcs n j r out * 6 ≤ a) →
        z.mem a = y.mem a := by
  intro decoded regs
  let u := 51 * count n j r + 106 * arcs n j r out + 65
  let frame (mem : ℕ → ℕ) := ∀ a, (a < table ∨ table + 16 ≤ a) →
    (a < dst ∨ dst + arcs n j r out * 6 ≤ a) → mem a = y.mem a
  let P (i : I) (v : Data bankSize) := (records N placement (children i) dst v.mem ∧
    v.regs layoutReg = (placement i).layout.toNat) ∧ frame v.mem
  obtain ⟨z, both, bit, rejected, success⟩ := CheckedChoice.exec_writer (q := install j out)
    (u := u) result 0 regs run rfl decoded answer P (by
      intro i hi
      let c := children i
      let initial : Data 1 := ⟨![0], y.mem⟩
      have idle : ExecWithin w (.skip : Code .exact 1) initial initial 0 := ⟨0, le_rfl, .skip⟩
      have matchRows := (PayloadCodec.ofIndex_read_eq_some idx words i).mp hi
      have size := slotRow_count n j r out (placement i).layout
      change _ = arcs n j r out at size
      obtain ⟨last, build, data, outside, picked, _⟩ := NativeSelectedSlots.accepted_exec
        (placement i) N c.term c.grid c.selected bounded idx i words matchRows c.physical idle
        tape before scratch (size.symm ▸ room) degree scores
      rw [size, Nat.zero_add] at build
      exact ⟨last, build, ⟨data, picked⟩, by simpa only [size] using outside⟩)
  refine ⟨z, both, bit, fun h => congrArg Data.mem (rejected h), fun i hi => (success i hi).1, ?_⟩
  cases h : decoded with
  | none => exact fun a _ _ => congrArg (fun v => v.mem a) (rejected h)
  | some i => exact (success i h).2

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingSlots
