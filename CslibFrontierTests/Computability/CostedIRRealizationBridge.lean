/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.CostedIR.WordRAM.Realize
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic

/-!
# Tests for `CostedIR` Uniform Realization Contracts and `Memory.Prog` Bridge

Verifies:
1. Lifting an arena-allocating `Memory.Prog` certified automatically by `by realize` (`.exact`)
   into `CostedIR.UniformOpsRealization` via `UniformOpsRealization.ofRealizesExact` and executing
   the resulting width-uniform deterministic `Code .standard` routine on concrete bounded `Data r`
   with distinct initialized input registers at a word width justified by `R.spaceFactor`.
2. `ValMapValid` on empty maps (`ValMapValid.mEmpty`), map-free values (`ValMapValid.of_mapFree`),
   a concrete singleton AVL map preserved across a frontier write (`ValMapValid.frame`), and
   rejection of a nonempty map at the null root `0`.
-/

open Cslib Cslib.Computability.CostedIR Cslib.DataStructure Cslib.WordRAM
  Cslib.WordRAM.Realization

/-! ## 1. `by realize` → `UniformOpsRealization.ofRealizesExact` → Concrete Bounded Execution -/

/-- An arena-allocating `Memory.Prog` certified by `by realize` lifts through
`UniformOpsRealization.ofRealizesExact` to a deterministic, width-blind `UniformOpsRealization`
that executes on actual bounded `Data r` with distinct initialized registers (`argReg = 5`,
`hpReg = 2`, `oneReg = 1`) at a width justified by `R.spaceFactor` and returns `6`. -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let O_inc : OpSig Empty :=
      { Op := Unit, dom := fun _ => .nat, cod := fun _ => .nat, cost := fun _ => 1 }
    let OI_inc : OpsInterp S₀ O_inc := { eval := fun _ n => n + 1 }
    let BRep : ∀ w, BaseRepr S₀ w := fun _ =>
      { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
        unique := fun {b} => b.elim }
    ∃ (r : ℕ), Nonempty { R : UniformOpsRealization OI_inc BRep r //
      (R.code ()).IsRandFree ∧ ¬(R.code ()).ReadsWidth ∧
      let w := max 8 (RAM.bitLength (2 + R.spaceFactor * 2))
      let x : Data r := {
        regs := fun j =>
          if j = R.argReg then 5 else if j = R.hpReg then 2 else if j = R.oneReg then 1 else 0
        mem := fun _ => 0 }
      x.Bounded w ∧ x.regs R.argReg = 5 ∧ x.regs R.hpReg = 2 ∧ x.regs R.oneReg = 1 ∧
      ∃ y, ExecWithin w (R.code ()) x y (R.timeFactor * 2) ∧
        PrefixFrame 2 2 (y.regs R.hpReg) x.mem y.mem ∧
        y.regs R.hpReg ≤ 2 + R.spaceFactor * 2 ∧
        y.regs R.resReg = 6 } := by
  intro S₀ O_inc OI_inc BRep
  let prog : Unit → ℕ → Memory.Prog ℕ := fun _ d => do
    let p ← Memory.allocDirty 1
    Memory.write p (d + 1)
    Memory.read p
  let safe : Unit → ℕ → ℕ → Memory.State → Prop := fun _ w d s =>
    Fits w (d + 1) ∧ Fits w (s.frontier + 1)
  have hreal : ∀ o : O_inc.Op, Realizes .exact (prog o)
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
      (safe o) (fun _ _ => 0) := fun _ => by
    realize
    · exact h.2.of_le (by omega)
    · exact h.1
  have hU : ∃ r, Nonempty (UniformOpsRealization OI_inc BRep r) := by
    refine UniformOpsRealization.ofRealizesExact OI_inc BRep prog safe (fun _ _ _ => 0) 4 1 hreal ?_
    intro w _ s ptr a W _ _ haFits hW ⟨hptr, _⟩ hSp
    subst hptr
    have hbit : RAM.bitLength (ptr + 1) ≤ W + 1 :=
      (RAM.bitLength_add_le_max ptr 1).trans (by
        have hle : RAM.bitLength ptr ≤ W := haFits
        have hge : 1 ≤ RAM.bitLength ptr := RAM.one_le_bitLength ptr
        have h1 : RAM.bitLength 1 = 1 := rfl
        omega)
    have hfitA1 : Fits w (ptr + 1) := fits_of_bitLength_le (hbit.trans hW)
    have hfitF1 : Fits w (s.frontier + 1) := hSp.of_le (by omega)
    simp only [prog, memoryCost, Memory.spec, Memory.allocDirty, Memory.write, Memory.read,
      StateTransitionSpec.totalCost, StateTransitionSpec.clientHistory,
      StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      StateTransitionSpec.runClient, StateTransitionSpec.ofFn, StateTransitionSpec.ValidHistory,
      Memory.charge, Memory.step, Memory.valid, PFunctor.FreeM.lift, Bind.bind,
      PFunctor.FreeM.bind, Pure.pure, O_inc, OI_inc, Function.update_self]
    exact ⟨⟨hfitA1, hfitF1⟩, ⟨hfitF1, ⟨Nat.lt_succ_self _, hfitA1⟩, Nat.lt_succ_self _, trivial⟩,
      by omega, ⟨le_rfl, Nat.le_succ _, fun _ ha => Function.update_of_ne (by omega) _ _⟩,
      by omega, ⟨rfl, hfitA1⟩⟩
  obtain ⟨r, ⟨R⟩⟩ := hU
  let w := max 8 (RAM.bitLength (2 + R.spaceFactor * 2))
  let x : Data r := {
    regs := fun j =>
      if j = R.argReg then 5 else if j = R.hpReg then 2 else if j = R.oneReg then 1 else 0
    mem := fun _ => 0 }
  have hnd := R.inputRegs_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have harg : x.regs R.argReg = 5 := by simp [x]
  have hhp : x.regs R.hpReg = 2 := by simp [x, Ne.symm hnd.1.1]
  have hone : x.regs R.oneReg = 1 := by simp [x, Ne.symm hnd.1.2, Ne.symm hnd.2.1]
  have hSp : Fits w (x.regs R.hpReg + R.spaceFactor * 2) := by
    rw [hhp]; exact fits_of_bitLength_le (le_max_right _ _)
  have hw8 : 8 ≤ w := le_max_left _ _
  have hfit5 : Fits w 5 := (by decide : Fits 8 5).mono hw8
  have hbdd : x.Bounded w := by
    refine ⟨fun j => ?_, fun _ => fits_zero w⟩
    simp only [x]
    split_ifs
    · exact hfit5
    · exact hfit5.of_le (by omega)
    · exact hfit5.of_le (by omega)
    · exact fits_zero w
  have hval5 : (O_inc.dom ()).Fits S₀ 3 (5 : ℕ) := by change RAM.bitLength 5 ≤ 3; decide
  obtain ⟨y, hy, hext, hsp, hres⟩ :=
    R.exec w () x 5 3 hbdd (by omega) hone hval5 (by simp only [O_inc]; omega) ⟨harg, hfit5⟩ hSp
  exact ⟨r, ⟨⟨R, R.isRandFree (), R.not_readsWidth (), hbdd, harg, hhp, hone, y, hy,
    by simpa only [hhp] using hext, by simpa only [hhp, O_inc] using hsp, hres.1⟩⟩⟩

/-! ## 2. `ValMapValid`: Empty Maps, Map-Free Values, Frontier Framing, and Null Rejection -/

/-- Exercises `ValMapValid` on both sides:
- `ValMapValid.mEmpty` on the empty map `[]` at `0` and `ValMapValid.of_mapFree` on a map-free list,
- a concrete singleton map `[(7, 42)]` stored at address `1` preserved by `ValMapValid.frame`
  across a write at the frontier `hp = 7`, and
- rejection of the nonempty singleton map at the null root `0`. -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let O₀ : OpSig Empty :=
      { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }
    let OI₀ : OpsInterp S₀ O₀ := { eval := fun o => o.elim }
    let BRep : BaseRepr S₀ 8 :=
      { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
        unique := fun {b} => b.elim }
    let keyOrd : (k : Ty Empty) → Option (MapKeyOrd O₀ k) := fun
      | .nat => some (MapKeyOrd.nat O₀)
      | _ => none
    let mem := writeWords (fun _ => 0) 1 ![7, 42, 0, 0, 1, 1]
    let mem' := Function.update mem 7 99
    ValMapValid OI₀ keyOrd BRep 1 (fun _ => 0) (.map 4 .nat .nat) [] 0 ∧
      ValMapValid OI₀ keyOrd BRep 1 (fun _ => 0) (.list (.prod .nat .bool)) [(1, true)] 0 ∧
      ValMapValid OI₀ keyOrd BRep 7 mem (.map 4 .nat .nat) [(7, 42)] 1 ∧
      ValMapValid OI₀ keyOrd BRep 8 mem' (.map 4 .nat .nat) [(7, 42)] 1 ∧
      ¬ValMapValid OI₀ keyOrd BRep 7 mem (.map 4 .nat .nat) [(7, 42)] 0 := by
  intro S₀ O₀ OI₀ BRep keyOrd mem mem'
  let t : MapAVL ℕ ℕ := .node (7, 42) 1 .nil .nil
  have hvalid : MapAVL.Valid (v := .nat) OI₀ (MapKeyOrd.nat O₀).ltE t :=
    ⟨⟨trivial, trivial, by simp, by simp⟩,
      ⟨rfl, trivial, trivial⟩, ⟨by decide, by decide, trivial, trivial⟩⟩
  have hrepT : MapAVL.Rep 8 7 mem (ValRep BRep 7 mem .nat) (ValRep BRep 7 mem .nat) t 1 :=
    .node (by omega) (by omega) (by decide) (by decide) (by decide) rfl
      (Block.realizes_writeWords (fun _ => 0) 1 ![7, 42, 0, 0, 1, 1])
      ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ .nil .nil
  have hval1 : ValMapValid OI₀ keyOrd BRep 7 mem (.map 4 .nat .nat) [(7, 42)] 1 :=
    ⟨MapKeyOrd.nat O₀, rfl, t, hvalid, by decide, hrepT, rfl⟩
  have hrep1 : ValRep BRep 7 mem (.map 4 .nat .nat) [(7, 42)] 1 :=
    ⟨by decide, List.pairwise_singleton _ _, 1, t, hrepT, rfl, rfl⟩
  have hext : PrefixFrame 7 7 8 mem mem' :=
    ⟨le_rfl, by omega, fun a ha => Function.update_of_ne (by omega) _ _⟩
  refine ⟨ValMapValid.mEmpty (ko := MapKeyOrd.nat O₀) rfl,
    ValMapValid.of_mapFree (t := .list (.prod .nat .bool)) rfl [(1, true)] 0,
    hval1, ValMapValid.frame hext hrep1 hval1, ?_⟩
  rintro ⟨_, _, t₀, _, _, htRep, hlist⟩
  cases htRep with
  | nil => cases hlist
  | node hpos => omega
