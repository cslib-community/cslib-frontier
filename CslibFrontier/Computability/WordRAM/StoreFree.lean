/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.BoundedExec

/-!
# Store-free structured word-RAM programs

This module defines `IsStoreFreeOp` and `IsStoreFreeCode`, weaker siblings of `IsRegOnlyOp` and
`IsRegOnlyCode` (`CslibFrontier.Computability.WordRAM.BoundedExec`) that forbid `Op.store` but allow
`Op.load` and `Code.rand`. They identify single-memory gadgets whose frontier-bounded executions
lift onto read-only decoupled address-space ports without any `canWrite` capability.

## Main definitions

* `Cslib.WordRAM.IsStoreFreeOp`, `Cslib.WordRAM.IsStoreFreeCode`: syntactic absence of `Op.store`
  with decidability instances.

## Main results

* `Cslib.WordRAM.IsRegOnlyCode.isStoreFree`: every register-only program is store-free.
* `Cslib.WordRAM.IsStoreFreeCode.rename`: register renaming preserves store-freedom.
-/

public section

namespace Cslib.WordRAM

variable {B : Basis} {r r' : ℕ}

/-- Whether a data instruction is not a memory `store`. -/
@[expose] def IsStoreFreeOp : Op B r → Prop
  | .store _ _ => False
  | .const _ _ | .copy _ _ | .alu _ _ _ | .load _ _ => True

/-- Decidability of `IsStoreFreeOp`. -/
instance decidableIsStoreFreeOp (o : Op B r) : Decidable (IsStoreFreeOp o) :=
  match o with
  | .store _ _ => isFalse id
  | .const _ _ | .copy _ _ | .alu _ _ _ | .load _ _ => isTrue trivial

/-- Whether every data instruction in structured `Code B r` is store-free (`load` and `rand` are
permitted). -/
@[expose] def IsStoreFreeCode : Code B r → Prop
  | .skip | .rand _ _ => True
  | .op o => IsStoreFreeOp o
  | .seq c₁ c₂ | .branch _ c₁ c₂ => IsStoreFreeCode c₁ ∧ IsStoreFreeCode c₂
  | .loop _ body | .loopUntil _ body => IsStoreFreeCode body

/-- Decidability of `IsStoreFreeCode`. -/
instance decidableIsStoreFreeCode : (c : Code B r) → Decidable (IsStoreFreeCode c)
  | .skip | .rand _ _ => isTrue trivial
  | .op o => inferInstanceAs (Decidable (IsStoreFreeOp o))
  | .seq c₁ c₂ | .branch _ c₁ c₂ =>
    have := decidableIsStoreFreeCode c₁
    have := decidableIsStoreFreeCode c₂
    inferInstanceAs (Decidable (_ ∧ _))
  | .loop _ body | .loopUntil _ body => decidableIsStoreFreeCode body

/-- Every register-only program is store-free. -/
theorem IsRegOnlyCode.isStoreFree {c : Code B r} (h : IsRegOnlyCode c) : IsStoreFreeCode c := by
  induction c with
  | skip | rand => trivial
  | op o => cases o <;> simp_all [IsRegOnlyCode, IsRegOnlyOp, IsStoreFreeCode, IsStoreFreeOp]
  | seq _ _ iha ihb | branch _ _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | loop _ _ ih | loopUntil _ _ ih => exact ih h

/-- Renaming registers preserves `IsStoreFreeCode`. -/
theorem IsStoreFreeCode.rename (f : Fin r → Fin r') {c : Code B r}
    (h : IsStoreFreeCode c) : IsStoreFreeCode (c.rename f) := by
  induction c with
  | skip | rand => trivial
  | op o => cases o <;> exact h
  | seq _ _ iha ihb | branch _ _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | loop _ _ ih | loopUntil _ _ ih => exact ih h

end Cslib.WordRAM

end
