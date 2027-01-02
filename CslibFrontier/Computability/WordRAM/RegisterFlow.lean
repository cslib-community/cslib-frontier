/-
Copyright (c) 2027 Christian Reitwiessner, Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Structured
public import Mathlib.Data.Fintype.Basic

/-!
# Registers read before their first write

An oversized scratch word is harmless if the program replaces it before reading it.
It may even survive a call: the loop that uses the register might run zero times.

## Main definitions

* `Code.regFlow` collects possible inputs and definite writes, treating both outcomes
  of every test as possible. In `i ← i + j`, `i` is both an input and a definite write.

## Main results

* `Code.regFlow_rename` transports both sets to a caller's register bank.
* `ExecWithin.fits_of_inputs` bounds memory and every changed or definitely written register
  without assuming that unused scratch registers hold words.
-/

public section

namespace Cslib.WordRAM

variable {B : Basis} {r s w : ℕ}

/-- A register summary of a block, independent of the initial state and word size. -/
structure RegisterFlow (r : ℕ) where
  /-- Registers that some syntactic path reads before writing. -/
  inputs : Finset (Fin r)
  /-- Registers that every syntactic path writes. -/
  writes : Finset (Fin r)

-- The derived instance transports along equalities of finite sets, which need not be
-- definitional. Decide the two equalities independently so `decide +kernel` can reduce.
instance : DecidableEq (RegisterFlow r) := fun x y =>
  decidable_of_iff (x.inputs = y.inputs ∧ x.writes = y.writes) (by cases x; cases y; simp)

/-- A prior write supplies a later read only if it happens on every path. In particular,
neither kind of loop guarantees a write, and the first test precedes the body. -/
@[expose] def Code.regFlow : Code B r → RegisterFlow r
  | .skip => ⟨∅, ∅⟩
  | .op (.const d _) => ⟨∅, {d}⟩
  | .op (.copy d i) | .op (.load d i) | .rand d i => ⟨{i}, {d}⟩
  | .op (.alu _ d args) => ⟨Finset.univ.image args, {d}⟩
  | .op (.store a i) => ⟨{a, i}, ∅⟩
  | .seq p q =>
    ⟨p.regFlow.inputs ∪ (q.regFlow.inputs \ p.regFlow.writes),
      p.regFlow.writes ∪ q.regFlow.writes⟩
  | .branch t p q =>
    ⟨guardRegs t ∪ (p.regFlow.inputs ∪ q.regFlow.inputs), p.regFlow.writes ∩ q.regFlow.writes⟩
  | .loop t p | .loopUntil t p => ⟨guardRegs t ∪ p.regFlow.inputs, ∅⟩
where
  /-- Both operands of a comparison are read, whichever branch is taken. -/
  guardRegs : Cond r → Finset (Fin r)
    | .eq i j | .lt i j => {i, j}

/-- Renaming without aliasing preserves which registers need an initial value and which
are definitely written. With aliasing a write to one register could hide a read of another. -/
theorem Code.regFlow_rename {f : Fin r → Fin s} (hf : Function.Injective f) (c : Code B r) :
    (c.rename f).regFlow = ⟨c.regFlow.inputs.image f, c.regFlow.writes.image f⟩ := by
  unfold Code.rename
  induction c using Code.induct with
  | skip => simp [Cslib.Program.Code.map, regFlow]
  | op o =>
    cases o <;> simp [Cslib.Program.Code.map, GenericOp.rename, Op.rename, regFlow,
      Finset.image_image]
  | rand => simp [Cslib.Program.Code.map, GenericOp.rename, regFlow]
  | seq _ _ ih₁ ih₂ =>
    simp only [Cslib.Program.Code.map, regFlow, ih₁, ih₂, Finset.image_union,
      Finset.image_sdiff _ _ hf]
  | branch t _ _ ih₁ ih₂ =>
    cases t <;> simp [Cslib.Program.Code.map, regFlow, regFlow.guardRegs, Cond.rename,
      ih₁, ih₂, Finset.image_union, Finset.image_inter _ _ hf]
  | loop t _ ih | loopUntil t _ ih =>
    cases t <;> simp [Cslib.Program.Code.map, regFlow, regFlow.guardRegs, Cond.rename, ih]

private theorem fits_set {x : Data r} {d : Fin r} {v : ℕ} (hv : Fits w v) (i : Fin r) :
    Fits w ((x.set d v).regs i) ∨
      (i ∉ ({d} : Finset (Fin r)) ∧ (x.set d v).regs i = x.regs i) := by
  by_cases hi : i = d
  · left
    simpa [hi] using hv
  · right
    simp [hi, Function.update_of_ne]

/-- In a successful run, only the initial contents of the input registers need to fit.
Memory remains word-sized. Any oversized register still holds its original value and
cannot be among the registers written on every path. -/
theorem ExecWithin.fits_of_inputs {T : ℕ} {c : Code B r} {x y : Data r}
    (h : ExecWithin w c x y T) (hm : ∀ a, Fits w (x.mem a))
    (hr : ∀ i ∈ c.regFlow.inputs, Fits w (x.regs i)) :
    (∀ a, Fits w (y.mem a)) ∧ ∀ i, Fits w (y.regs i) ∨
      (i ∉ c.regFlow.writes ∧ y.regs i = x.regs i) := by
  obtain ⟨_, -, he⟩ := h
  induction he with
  | skip | loop_exit | loopUntil_exit =>
    exact ⟨hm, fun i => .inr ⟨Finset.notMem_empty i, rfl⟩⟩
  | op ho =>
    rename_i o x y
    cases o with
    | const =>
      obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp ho
      exact ⟨hm, fits_set hv⟩
    | alu =>
      obtain ⟨_, -, hv, rfl⟩ := Op.eval_alu_eq_some.mp ho
      exact ⟨hm, fits_set hv⟩
    | copy d i =>
      cases ho
      exact ⟨hm, fits_set (hr i (Finset.mem_singleton_self _))⟩
    | load d a =>
      cases ho
      exact ⟨hm, fits_set (hm _)⟩
    | store a i =>
      cases ho
      refine ⟨fun b => ?_, fun j => .inr ⟨Finset.notMem_empty j, rfl⟩⟩
      by_cases hb : b = x.regs a
      · simpa [hb] using hr i (by simp [Code.regFlow])
      · simpa [Function.update_of_ne hb] using hm b
  | seq _ _ ihp ihq =>
    simp only [Code.regFlow, Finset.mem_union, Finset.mem_sdiff] at hr ⊢
    obtain ⟨hp, hp'⟩ := ihp hm fun i hi => hr i (.inl hi)
    obtain ⟨hq, hq'⟩ := ihq hp fun i hi =>
      (hp' i).elim id fun ⟨hn, he⟩ => he.symm ▸ hr i (.inr ⟨hi, hn⟩)
    exact ⟨hq, fun i => by specialize hp' i; specialize hq' i; grind⟩
  | branch_pos _ _ ih | branch_neg _ _ ih =>
    simp only [Code.regFlow, Finset.mem_union, Finset.mem_inter] at hr ⊢
    obtain ⟨hp, hp'⟩ := ih hm (by grind)
    exact ⟨hp, fun i => by specialize hp' i; grind⟩
  | loop_iter _ _ _ ihb ihl | loopUntil_iter _ _ _ ihb ihl =>
    obtain ⟨hb, hb'⟩ := ihb hm fun i hi => hr i (Finset.mem_union_right _ hi)
    obtain ⟨hl, hl'⟩ := ihl hb fun i hi =>
      (hb' i).elim id fun ⟨_, he⟩ => he.symm ▸ hr i hi
    exact ⟨hl, fun i => by specialize hb' i; specialize hl' i; grind⟩

-- A possible write does not suffice: skipping the loop sends the old scratch value to memory.
private example :
    let c : Code .exact 2 := .seq (.loop (.lt 0 0) (.op (.const 1 0))) (.op (.store 0 1))
    let x : Data 2 := ⟨![0, 32], fun _ => 0⟩
    1 ∈ c.regFlow.inputs ∧ ∃ y, Exec 5 c x y 3 ∧ ¬Fits 5 (y.mem 0) := by
  intro c x
  exact ⟨by decide +revert, x.write 0 32, Exec.of_eval (fuel := 0) rfl, by decide +revert⟩

end Cslib.WordRAM
