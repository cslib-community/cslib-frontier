/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable.CatalogueWrite
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Complete native shared-catalogue scan

The actual outer loop visits every directory slot once. Its digit scans and all
directory/record stores are charged; the compact count is Mathlib's count of the
computed eligibility predicate. Dirty memory outside the written prefixes survives.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable

open Cslib.WordRAM

/-- Persistent scalar contents used by the native catalogue loop, with no run or cost fields. -/
structure CatalogueParameters (L H D R : ℕ) (x : Data registers) : Prop where
  /-- Original depth. -/
  levels : x.regs Reg.levels = L
  /-- Computed P0/star limit. -/
  height : x.regs Reg.height = H
  /-- Computed decimal capacity. -/
  span : x.regs Reg.span = 10 ^ L
  /-- Caller directory base. -/
  directory : x.regs Reg.directory = D
  /-- Computed compact-record base. -/
  records : x.regs Reg.records = R
  /-- Computed complete slot count. -/
  slots : x.regs Reg.slots = (H + 1) * 10 ^ L
  /-- Scalar one. -/
  one : x.regs Reg.one = 1
  /-- Scalar radix. -/
  ten : x.regs Reg.ten = 10
  /-- Scalar P0 digit. -/
  nine : x.regs Reg.nine = 9
  /-- Scalar record width. -/
  three : x.regs Reg.three = 3
  /-- Scalar zero outside signed arithmetic. -/
  nil : x.regs Reg.nil = 0

/-- Scalar registers changed by a complete catalogue iteration. -/
@[expose] def CatalogueLocal (i : Fin registers) : Prop := InspectLocal i ∨ WriteLocal i

instance (i : Fin registers) : Decidable (CatalogueLocal i) :=
  inferInstanceAs (Decidable (InspectLocal i ∨ WriteLocal i))

/-- Compose the complete native digit scan with the real compact stores. -/
theorem exec_catalogueStep {w L H D R s : ℕ} (x : Data registers)
    (hx : CatalogueParameters L H D R x) (hs : x.regs Reg.slot = s)
    (hc : x.regs Reg.count = Nat.count (Eligible L H) s)
    (hslt : s < (H + 1) * 10 ^ L)
    (hfit : Fits w (D + R + 6 * ((H + 1) * 10 ^ L) + 10 ^ L + L + 12)) :
    ∃ y, ExecWithin w catalogueStep x y (11 * L + 26) ∧
      y.mem = catalogueWrite L H D R s x.mem ∧ y.regs Reg.slot = s + 1 ∧
      y.regs Reg.count = Nat.count (Eligible L H) (s + 1) ∧
      CatalogueParameters L H D R y ∧
      (∀ i, ¬CatalogueLocal i → y.regs i = x.regs i) := by
  refine WP.exists_execWithin ?_
  unfold catalogueStep
  wram_call (exec_inspect x ..) [hx.levels, hx.span, hx.one, hx.ten, hx.nine]
    with u ⟨he, hcode, hpop, hstride, hmem, hframe⟩
  wram_call (exec_writeSlot u ..) [hx.height, hx.directory, hx.records, hx.one, hx.three, hx.nil]
    with y ⟨hym, hys, hyc, hyf⟩
  exact ⟨by omega, hmem ▸ hym, hys, hyc, by regs_frame,
    fun i hi => (hyf i (mt Or.inr hi)).trans (hframe i (mt Or.inl hi))⟩

/-- The actual scan fills every directory word and emits every eligible compact record once. -/
theorem exec_catalogueLoop {w L H D R : ℕ} (x : Data registers)
    (hx : CatalogueParameters L H D R x)
    (hslot : x.regs Reg.slot = 0) (hcount : x.regs Reg.count = 0)
    (hsep : D + (H + 1) * 10 ^ L ≤ R)
    (hfit : Fits w (D + R + 6 * ((H + 1) * 10 ^ L) + 10 ^ L + L + 12)) :
    ∃ y, ExecWithin w (.loop (.lt Reg.slot Reg.slots) catalogueStep) x y
        ((11 * L + 28) * ((H + 1) * 10 ^ L) + 2) ∧
      CatalogueParameters L H D R y ∧ y.regs Reg.slot = (H + 1) * 10 ^ L ∧
      y.regs Reg.count = Nat.count (Eligible L H) ((H + 1) * 10 ^ L) ∧
      CataloguePrefix L H D R ((H + 1) * 10 ^ L) x.mem y.mem := by
  let S := (H + 1) * 10 ^ L
  let P (j : ℕ) (y : Data registers) : Prop :=
    CatalogueParameters L H D R y ∧
      y.regs Reg.count = Nat.count (Eligible L H) j ∧
      CataloguePrefix L H D R j x.mem y.mem
  wram_loop_count P limit S cost (11 * L + 26) [hslot, hx.slots]
  · exact ⟨hx, by simp [hcount], CataloguePrefix.zero L H D R x.mem⟩
  · intro s hlt v m hs ⟨hp, hc, hprefix⟩
    refine WP.of_spec (exec_catalogueStep _ hp (by wram_simp [hs]) (by wram_simp [hc]) hlt hfit) ?_
    rintro z ⟨hzm, hzs, hzc, hzp, -⟩
    exact ⟨le_rfl, hzs, hzp, hzc, by simpa only [hzm, Data.havoc_mem] using hprefix.step hlt hsep⟩
  · rintro v m hdone ⟨hp, hc, hprefix⟩
    exact ⟨by dsimp only [S]; nlinarith, hp, hdone, hc, hprefix⟩

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable
