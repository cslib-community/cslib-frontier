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
   the resulting width-uniform deterministic `Code .standard` routine on a concrete input.
2. `ValMapValid.mEmpty`, `ValMapValid.of_mapFree`, and `ValMapValid.frame` witnessing both
   empty-map AVL validity and map-free triviality.
-/

open Cslib Cslib.Computability.CostedIR Cslib.DataStructure Cslib.WordRAM
  Cslib.WordRAM.Realization

/-! ## 1. `by realize` → `UniformOpsRealization.ofRealizesExact` → Concrete Execution -/

/-- An arena-allocating `Memory.Prog` certified by `by realize` lifts through
`UniformOpsRealization.ofRealizesExact` to a deterministic, width-blind `UniformOpsRealization`
that executes on input `5` at width `8` and returns `6`. -/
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
      ∀ x : Data r, x.Bounded 8 → 1 ≤ x.regs R.hpReg →
        Fits 8 (x.regs R.hpReg + R.spaceFactor * 2) →
        x.regs R.oneReg = 1 → x.regs R.argReg = 5 →
        ∃ y, ExecWithin 8 (R.code ()) x y (R.timeFactor * 2) ∧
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
    intro w _ s ptr a W _ hpos haFits hW haRep hSp
    obtain ⟨hptr, _⟩ := haRep
    subst hptr
    have hbit : RAM.bitLength (ptr + 1) ≤ W + 1 :=
      (RAM.bitLength_add_le_max ptr 1).trans (by
        have h1 : RAM.bitLength 1 = 1 := rfl
        have hle : RAM.bitLength ptr ≤ W := haFits
        have hge : 1 ≤ RAM.bitLength ptr := RAM.one_le_bitLength ptr
        omega)
    have hfitA1 : Fits w (ptr + 1) := fits_of_bitLength_le (hbit.trans hW)
    have hfitF1 : Fits w (s.frontier + 1) := hSp.of_le (by omega)
    refine ⟨⟨hfitA1, hfitF1⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [prog, Memory.spec, Memory.allocDirty, Memory.write, Memory.read,
        StateTransitionSpec.clientHistory, StateTransitionSpec.runClient, StateTransitionSpec.ofFn,
        StateTransitionSpec.ValidHistory, PFunctor.FreeM.lift, Bind.bind, PFunctor.FreeM.bind,
        Pure.pure, Memory.step, Memory.valid]
      exact ⟨hfitF1, ⟨Nat.lt_succ_self _, hfitA1⟩, Nat.lt_succ_self _, trivial⟩
    · simp only [prog, memoryCost, Memory.spec, Memory.allocDirty, Memory.write, Memory.read,
        StateTransitionSpec.totalCost, StateTransitionSpec.clientHistory,
        StateTransitionSpec.runClient, StateTransitionSpec.ofFn, Memory.charge, Memory.step,
        PFunctor.FreeM.lift, Bind.bind, PFunctor.FreeM.bind, Pure.pure, O_inc]
      omega
    · refine ⟨le_rfl, ?_, fun addr haddr => ?_⟩
      · simp only [prog, Memory.spec, Memory.allocDirty, Memory.write, Memory.read,
          StateTransitionSpec.clientState, StateTransitionSpec.runClient, StateTransitionSpec.ofFn,
          PFunctor.FreeM.lift, Bind.bind, PFunctor.FreeM.bind, Pure.pure, Memory.step]
        exact Nat.le_succ _
      · simp only [prog, Memory.spec, Memory.allocDirty, Memory.write, Memory.read,
          StateTransitionSpec.clientState, StateTransitionSpec.runClient, StateTransitionSpec.ofFn,
          PFunctor.FreeM.lift, Bind.bind, PFunctor.FreeM.bind, Pure.pure, Memory.step]
        exact Function.update_of_ne (by omega) _ _
    · simp only [prog, Memory.spec, Memory.allocDirty, Memory.write, Memory.read,
        StateTransitionSpec.clientState, StateTransitionSpec.runClient, StateTransitionSpec.ofFn,
        PFunctor.FreeM.lift, Bind.bind, PFunctor.FreeM.bind, Pure.pure, Memory.step, O_inc]
      omega
    · simp only [prog, Memory.spec, Memory.allocDirty, Memory.write, Memory.read,
        StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
        StateTransitionSpec.runClient, StateTransitionSpec.ofFn, PFunctor.FreeM.lift,
        Bind.bind, PFunctor.FreeM.bind, Pure.pure, Memory.step, OI_inc, Function.update_self]
      exact ⟨rfl, hfitA1⟩
  obtain ⟨r, ⟨R⟩⟩ := hU
  refine ⟨r, ⟨⟨R, R.isRandFree (), R.not_readsWidth (), fun x hbdd hpos hSp hone harg => ?_⟩⟩⟩
  have hfit5 : (O_inc.dom ()).Fits S₀ 3 (5 : ℕ) := by change RAM.bitLength 5 ≤ 3; decide
  have hrep5 : ValRep (BRep 8) (x.regs R.hpReg) x.mem (O_inc.dom ()) (5 : ℕ) (x.regs R.argReg) :=
    ⟨harg, by decide⟩
  obtain ⟨y, hy, -, -, hres⟩ :=
    R.exec 8 () x 5 3 hbdd hpos hone hfit5 (by decide) hrep5 hSp
  exact ⟨y, hy, hres.1⟩

/-! ## 2. `ValMapValid` on Empty Maps and Map-Free Values -/

/-- `ValMapValid.mEmpty` witnesses `MapAVL.Valid` and `MapAVL.Rep` on the empty map `[]` at `0`,
and `ValMapValid.of_mapFree` discharges map-free composite values automatically. -/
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
    ValMapValid OI₀ keyOrd BRep 1 (fun _ => 0) (.map 4 .nat .nat) [] 0 ∧
      ValMapValid OI₀ keyOrd BRep 1 (fun _ => 0) (.list (.prod .nat .bool)) [(1, true)] 0 := by
  intro S₀ O₀ OI₀ BRep keyOrd
  exact ⟨ValMapValid.mEmpty (ko := MapKeyOrd.nat O₀) rfl,
    ValMapValid.of_mapFree (t := .list (.prod .nat .bool)) rfl [(1, true)] 0⟩
