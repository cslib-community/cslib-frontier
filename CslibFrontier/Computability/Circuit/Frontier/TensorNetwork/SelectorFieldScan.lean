/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors
public import CslibFrontier.Computability.WordRAM.PackedFieldScan
public import CslibFrontier.Foundations.Combinatorics.Packing.PrefixSum

/-!
# Physical offsets of selector and payload slices

The fixed bit-field reader works directly on the six-party supply tape. It reads
a width-dependent source slice after the selector header or a target slice in the order
used by the local map. The target tape stores the field extended by zeros or
truncated to the aggregate capacity, just as in `targetSlices`.

## Main results

* `exec_slice` and `exec_target` give the numeric values of individual fields.
* `write_slice` and `write_target` write the numeric source and target values to memory.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativePayload

open Cslib.WordRAM Cslib.Packing

/-- Source bit `j` of copy `i` lives exactly this far after the start of the payload. -/
theorem sliceAtWidth_apply {u n : ℕ} (width : Fin u → ℕ) (h : (∑ i, width i) = n)
    (bits : BitString n) (i : Fin u) (j : Fin (width i)) :
    (sliceAtWidth width h bits i j) = bits ⟨offset width id i + j.val, by
      have hi := offset_add_le_sum width id i
      omega⟩ := by
  subst n
  change bits (finSigmaFinEquiv (n := width) ⟨i, j⟩) = _
  rw [← pack_id_eq_finSigmaFinEquiv]
  exact congrArg bits (Fin.ext (val_pack_apply _ ⟨i, j⟩))

/-- Read one selected source slice at its exact physical offset after the shared header. -/
theorem exec_slice {w u s n : ℕ} (base : ℕ) (mem : ℕ → ℕ) (field : SelectorField u s n)
    (width : Fin u → ℕ) (hTotal : (∑ i, width i) = n) (i : Fin u)
    (hSpace : Fits w (base + u * s + offset width id i + width i)) (hWidth : width i ≤ w)
    (hRead : ∀ j : Fin (u * s + n),
      mem (base + j.val) = (SelectorField.equivBits u s n field j).toNat) :
    ∃ y, ExecWithin w PackedFieldScan.code
        (PackedFieldScan.initial (base + u * s + offset width id i) (width i) mem) y
        (11 * width i + 2) ∧ y.mem = mem ∧
      y.regs PackedFieldScan.value =
        (BitString.equivFin (width i) (sliceAtWidth width hTotal field.bits i)).val ∧
      y.regs PackedFieldScan.verdict = 1 := by
  have he := (offset_add_le_sum width id i).trans_eq hTotal
  apply PackedFieldScan.exec_encoded (base + u * s + offset width id i) mem _
    hSpace hWidth
  intro j
  rw [sliceAtWidth_apply]
  let pos : Fin n := ⟨offset width id i + j.val, by omega⟩
  have hm := hRead (finSumFinEquiv (.inr pos))
  simp only [SelectorField.equivBits, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Sum.elim_inr] at hm
  simpa only [finSumFinEquiv_apply_right, Fin.val_natAdd, pos, Nat.add_assoc] using hm

/-- Read one target slice from the physical demand tape after extension or truncation. -/
theorem exec_target {w u : ℕ} (baseAddr : ℕ) (mem : ℕ → ℕ) (old target : Demand → ℕ)
    (x : TargetFields old)
    (v : Party) (i : Fin u)
    (hSpace : Fits w (baseAddr + offset (fun _ : Fin u => targetWidth target v) id i +
      targetWidth target v))
    (hWidth : targetWidth target v ≤ w)
    (hRead : ∀ j : Fin (∑ _i : Fin u, targetWidth target v),
      mem (baseAddr + j.val) = (BitString.zeroExtend (x v) j).toNat) :
    let width : Fin u → ℕ := fun _ => targetWidth target v
    ∃ y, ExecWithin w PackedFieldScan.code
        (PackedFieldScan.initial (baseAddr + offset width id i) (width i) mem) y
        (11 * width i + 2) ∧ y.mem = mem ∧
      y.regs PackedFieldScan.value = (BitString.equivFin (width i)
        (targetSlices old target x v i)).val ∧ y.regs PackedFieldScan.verdict = 1 := by
  intro width
  apply PackedFieldScan.exec_encoded (baseAddr + offset width id i) mem _ hSpace hWidth
  intro j
  have hm := hRead (finSigmaFinEquiv (n := width) ⟨i, j⟩)
  rw [← pack_id_eq_finSigmaFinEquiv, val_pack_apply, pack_id_eq_finSigmaFinEquiv] at hm
  rw [Nat.add_assoc]
  exact hm

/-- Read one actual width-selected field and write the corresponding numeric source coordinate. -/
theorem write_slice {w u s n : ℕ} (base dest : ℕ) (mem : ℕ → ℕ)
    (field : SelectorField u s n) (width : Fin u → ℕ) (hTotal : (∑ i, width i) = n) (i : Fin u)
    (hSpace : Fits w (base + u * s + offset width id i + width i)) (hWidth : width i ≤ w)
    (hRead : ∀ j : Fin (u * s + n),
      mem (base + j.val) = (SelectorField.equivBits u s n field j).toNat) :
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
    (hRead : ∀ j : Fin (∑ _i : Fin u, targetWidth target v),
      mem (baseAddr + j.val) = (BitString.zeroExtend (x v) j).toNat) :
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
