/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkBasePlacement
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeFreeLabel
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Selecting and storing a tag offset in the directed base sweep

After the row builder fills scratch memory with forbidden tags, the sweep passes its
address to a seven-register search bank. It stores the selected tag at the current vertex
and advances the cursor. The row builder can reuse all its other registers except the
temporary address register.

## Main results

* `NativeStepLabels.storeOffset_exec` identifies the stored word with the canonical
  offset and gives the register and memory frames for the next visit.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativeStepLabels

open BitString (zmodEquivFin)
open WordRAM

private abbrev inputs : Fin 16 → Fin 23 := Fin.castAdd 7
private abbrev search : Fin 7 → Fin 23 := Fin.natAdd 16
private abbrev cursor : Fin 23 := inputs 0
private abbrev offsetReg : Fin 23 := inputs 5
private abbrev addr : Fin 23 := inputs 10
private abbrev scratch : Fin 23 := inputs 13
private abbrev one : Fin 23 := inputs 15
private abbrev searchBase : Fin 23 := search 0
private abbrev value : Fin 23 := search NativeFreeLabel.result

private def save : Code .exact 23 :=
  ram_exact[addr ← offsetReg + cursor; *addr ← value; cursor ← cursor + one]

/-- Read the forbidden row pointed to by register 13, store the offset in the array
based at register 5 and advance the vertex in register 0. Register 15 holds one. -/
def storeOffset (k len : ℕ) : Code .exact 23 :=
  .seq (.op (.copy searchBase scratch))
    (.seq ((NativeFreeLabel.code (2 ^ k) len).rename search) save)

/-- Complete one visit after the forbidden row has been computed. Only the selected
offset cell changes in memory. Of the first sixteen registers only the cursor and
temporary address may change. The row may have repeated entries. -/
theorem storeOffset_exec {m d k w base len dst : ℕ} (perm : Equiv.Perm (Fin m × Fin d))
    (shift : Fin m × Fin d → Fin k → ZMod 2)
    (cap : 2 * d * ((d + 1) + (d + 1) ^ 2) < 2 ^ k) (v : Fin m) (x : Data 23)
    (idx : x.regs 0 = v.val) (out : x.regs 5 = dst) (row : x.regs 13 = base)
    (unit : x.regs 15 = 1) (room : Fits w (base + len)) (size : Fits w (2 ^ k))
    (target : Fits w (dst + v.val)) (next : Fits w (v.val + 1)) :
    let before := fun u => if u < v then baseOffset perm shift cap u else 0
    let bad := tagForbidden (incidences perm) (incidenceShift perm shift) (localShift shift)
      v before
    (∀ t, t ∈ bad ↔ ∃ i < len, x.mem (base + i) = (zmodEquivFin k t).val) →
    ∃ y, ExecWithin w (storeOffset k len) x y ((6 * len + 4) * 2 ^ k + 7) ∧
      y.regs 0 = v.val + 1 ∧
      y.mem = Function.update x.mem (dst + v.val)
        (zmodEquivFin k (baseOffset perm shift cap v)).val ∧
      ∀ i : Fin 16, i ≠ 0 → i ≠ 10 → y.regs (Fin.castAdd 7 i) = x.regs (Fin.castAdd 7 i) := by
  intro before bad stored
  let := tagWordOrder k
  let b := x.set searchBase (x.regs scratch)
  have prep : ExecWithin (B := .exact) w (.op (.copy searchBase scratch)) x b 1 :=
    ExecWithin.copy
  have select := NativeFreeLabel.visit_exec (tagWordOrderIso k) (fun _ => 0)
    (tagForbidden (incidences perm) (incidenceShift perm shift) (localShift shift))
    (tagForbidden_card _ _ _ (baseOffset_capacity cap)) v (b.comap search) row room size stored
  obtain ⟨c, rc, ⟨cmem, result⟩, external⟩ :=
    ExecWithin.rename_post (Fin.natAdd_injective 7 16) select
  have keep (i : Fin 16) : c.regs (inputs i) = x.regs (inputs i) := by
    have ne (q : Fin 7) : search q ≠ inputs i := (Fin.castAdd_ne_natAdd i q).symm
    rw [external _ ne]
    wram_simp [b, (ne 0).symm]
  have cv : c.regs cursor = v.val := (keep 0).trans idx
  have off : c.regs offsetReg = dst := (keep 5).trans out
  have inc : c.regs one = 1 := (keep 15).trans unit
  let tag := (zmodEquivFin k (baseOffset perm shift cap v)).val
  have word : c.regs value = tag := result
  let y := ((c.set addr (dst + v.val)).write (dst + v.val) tag).set cursor (v.val + 1)
  have write : ExecWithin w save c y 3 := by
    apply WP.execWithin
    wram_exec [save, off, cv, inc, word, target, next]
    rfl
  refine ⟨y, (prep.seq (rc.seq write)).mono (by omega), rfl, ?_, ?_⟩
  · have cm : c.mem = x.mem := cmem
    exact congrArg (fun mem => Function.update mem (dst + v.val) tag) cm
  · intro i hi hj
    have ne : inputs i ≠ cursor := (Fin.castAdd_injective 16 7).ne hi
    have na : inputs i ≠ addr := (Fin.castAdd_injective 16 7).ne hj
    exact (show y.regs (inputs i) = c.regs (inputs i) by wram_simp [y, ne, na]).trans (keep i)

end Cslib.Circuits.Frontier.ShrinkPacking.NativeStepLabels
