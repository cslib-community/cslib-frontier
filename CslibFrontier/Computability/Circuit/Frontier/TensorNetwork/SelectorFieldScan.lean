/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors
public import CslibFrontier.Computability.WordRAM.PackedFieldScan

/-!
# Physical offsets of selector and payload slices

The fixed bit-field reader works directly on the six-party supply tape. It reads
a width-dependent source slice after the selector header or a target slice in the order
used by the local map. The target tape stores the field extended by zeros or
truncated to the aggregate capacity, just as in `targetSlices`. Only the cells of the selected
slice must agree with the encoded tape.

## Main results

* `exec_slice` and `exec_target` give the numeric values of individual fields.
* `write_slice` and `write_target` write the numeric source and target values to memory.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativePayload

open Cslib.WordRAM Cslib.Packing

/-- Read one selected source slice at its exact physical offset after the shared header. -/
theorem exec_slice {w u s n : ℕ} (base : ℕ) (mem : ℕ → ℕ) (field : SelectorField u s n)
    (width : Fin u → ℕ) (hTotal : (∑ i, width i) = n) (i : Fin u)
    (hSpace : Fits w (base + u * s + offset width id i + width i)) (hWidth : width i ≤ w)
    (hRead : ∀ j : Fin (width i), mem (base + u * s + offset width id i + j.val) =
      (field.bits ⟨offset width id i + j.val,
        (Nat.add_lt_add_left j.isLt _).trans_le
          ((offset_add_le_sum width id i).trans_eq hTotal)⟩).toNat) :
    ∃ y, ExecWithin w PackedFieldScan.code
        (PackedFieldScan.initial (base + u * s + offset width id i) (width i) mem) y
        (11 * width i + 2) ∧ y.mem = mem ∧
      y.regs PackedFieldScan.value =
        (BitString.equivFin (width i) (sliceAtWidth width hTotal field.bits i)).val ∧
      y.regs PackedFieldScan.verdict = 1 := by
  apply PackedFieldScan.exec_encoded _ _ _ hSpace hWidth
  intro j
  rw [sliceAtWidth_apply]
  exact hRead j

/-- Read one target slice from the physical demand tape after extension or truncation. -/
theorem exec_target {w u : ℕ} (baseAddr : ℕ) (mem : ℕ → ℕ) (old target : Demand → ℕ)
    (x : TargetFields old)
    (v : Party) (i : Fin u)
    (hSpace : Fits w (baseAddr + offset (fun _ : Fin u => targetWidth target v) id i +
      targetWidth target v))
    (hWidth : targetWidth target v ≤ w)
    (hRead : let width : Fin u → ℕ := fun _ => targetWidth target v
      ∀ j : Fin (width i), mem (baseAddr + offset width id i + j.val) =
        (BitString.zeroExtend (d' := ∑ k, width k) (x v) ⟨offset width id i + j.val,
          (Nat.add_lt_add_left j.isLt _).trans_le (offset_add_le_sum width id i)⟩).toNat) :
    let width : Fin u → ℕ := fun _ => targetWidth target v
    ∃ y, ExecWithin w PackedFieldScan.code
        (PackedFieldScan.initial (baseAddr + offset width id i) (width i) mem) y
        (11 * width i + 2) ∧ y.mem = mem ∧
      y.regs PackedFieldScan.value = (BitString.equivFin (width i)
        (targetSlices old target x v i)).val ∧ y.regs PackedFieldScan.verdict = 1 := by
  intro width
  apply PackedFieldScan.exec_encoded (baseAddr + offset width id i) mem _ hSpace hWidth
  intro j
  rw [targetSlices, sliceFields_apply]
  exact hRead j

/-- Read one actual width-selected field and write the corresponding numeric source coordinate. -/
theorem write_slice {w u s n : ℕ} (base dest : ℕ) (mem : ℕ → ℕ)
    (field : SelectorField u s n) (width : Fin u → ℕ) (hTotal : (∑ i, width i) = n) (i : Fin u)
    (hSpace : Fits w (base + u * s + offset width id i + width i)) (hWidth : width i ≤ w)
    (hRead : ∀ j : Fin (width i), mem (base + u * s + offset width id i + j.val) =
      (field.bits ⟨offset width id i + j.val,
        (Nat.add_lt_add_left j.isLt _).trans_le
          ((offset_add_le_sum width id i).trans_eq hTotal)⟩).toNat) :
    ∃ y, ExecWithin w PackedFieldScan.writeCode
      (PackedFieldScan.writeInitial (base + u * s + offset width id i) (width i) dest mem) y
      (11 * width i + 3) ∧
      y.mem = Function.update mem dest
        (BitString.equivFin (width i) (sliceAtWidth width hTotal field.bits i)).val := by
  obtain ⟨y, hy, hm, hv, _⟩ := exec_slice base mem field width hTotal i hSpace hWidth hRead
  exact PackedFieldScan.write_of_exec ⟨y, hy, hm, hv⟩

/-- Write the numeric exterior coordinate from the resized demand field. -/
theorem write_target {w u : ℕ} (baseAddr dest : ℕ) (mem : ℕ → ℕ) (old target : Demand → ℕ)
    (x : TargetFields old)
    (v : Party) (i : Fin u)
    (hSpace : Fits w (baseAddr + offset (fun _ : Fin u => targetWidth target v) id i +
      targetWidth target v))
    (hWidth : targetWidth target v ≤ w)
    (hRead : let width : Fin u → ℕ := fun _ => targetWidth target v
      ∀ j : Fin (width i), mem (baseAddr + offset width id i + j.val) =
        (BitString.zeroExtend (d' := ∑ k, width k) (x v) ⟨offset width id i + j.val,
          (Nat.add_lt_add_left j.isLt _).trans_le (offset_add_le_sum width id i)⟩).toNat) :
    let width : Fin u → ℕ := fun _ => targetWidth target v
    ∃ y, ExecWithin w PackedFieldScan.writeCode
      (PackedFieldScan.writeInitial (baseAddr + offset width id i) (width i) dest mem) y
      (11 * width i + 3) ∧
      y.mem = Function.update mem dest
        (BitString.equivFin (width i) (targetSlices old target x v i)).val := by
  intro width
  obtain ⟨y, hy, hm, hv, _⟩ := exec_target baseAddr mem old target x v i hSpace hWidth hRead
  exact PackedFieldScan.write_of_exec ⟨y, hy, hm, hv⟩

end Cslib.Circuits.Frontier.SixPartyLayout.NativePayload

end
