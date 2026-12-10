/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.DyadicParameters
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.PrimeSelection.Program
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CountPrime.Program
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime.Program
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Host.Slow
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CodeSize
import CslibFrontier.Computability.WordRAM.FlatEndpoint
import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Actual parameter-selecting native ExactTriangle code and basic stages

One fixed 640-register program consumes the host ABI (raw `n, F, AB, BC, AC, workspace` in
registers 0–5) and returns a raw Boolean in register 6 while restoring 0–5. The dyadic parameter
block occupies 144–159, the prime selector occupies the low 160, and the callable fixed-prime
solver retains its 640-register bank. Below the fast-geometry threshold, the computed flag
dispatches to the exhaustive small-input solver.

## Main definitions

* `ParameterSelecting.program`: complete parameter-selecting Exact Triangle program, built from
  `save`, `parameters`, `fast`, `slow`, and `restore`.
* `ParameterSelecting.parameterBank`, `ParameterSelecting.selectorBank`,
  `ParameterSelecting.slowBank`: disjoint component register embeddings.

## Main results

* `ParameterSelecting.parameters_preserves`, `ParameterSelecting.program_not_readsWidth`,
  `ParameterSelecting.program_fixed`: bank preservation, width-independence, and code size.
* `ParameterSelecting.exec_parameters`, `ParameterSelecting.exec_save`,
  `ParameterSelecting.exec_restore`, `ParameterSelecting.exec_selectArguments`,
  `ParameterSelecting.exec_slowArguments`, `ParameterSelecting.exec_slow`: stage execution rules
  for argument transport, parameter computation, and the exhaustive small-input branch.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.ParameterSelecting

open Cslib.WordRAM

namespace Reg
/-- Original raw side length, restored on return. -/
abbrev side : Fin 640 := 0
/-- Original raw positive magnitude bound, restored on return. -/
abbrev bound : Fin 640 := 1
/-- Original canonical-signed AB pointer, restored on return. -/
abbrev ab : Fin 640 := 2
/-- Original canonical-signed BC pointer, restored on return. -/
abbrev bc : Fin 640 := 3
/-- Original canonical-signed AC pointer, restored on return. -/
abbrev ac : Fin 640 := 4
/-- Original dirty workspace boundary, restored on return. -/
abbrev free : Fin 640 := 5
/-- Raw original-weight ET Boolean. -/
abbrev result : Fin 640 := 6
/-- Saved original magnitude bound; both selector and callable solver preserve it. -/
abbrev savedBound : Fin 640 := 143
end Reg

/-- Actual disjoint placement of the complete16-register parameter code. -/
@[expose] def parameterBank (i : Fin 16) : Fin 640 := ⟨144 + i.val, by omega⟩

/-- The complete concrete selector occupies the low160 registers. -/
@[expose] def selectorBank : Fin 160 → Fin 640 := Fin.castLE (by decide)

/-- The existing exhaustive program occupies the low24 registers. -/
@[expose] def slowBank : Fin 24 → Fin 640 := Fin.castLE (by decide)

/-- Save all original host arguments and deliver n to the real parameter block. -/
@[expose] def save : Code .standard 640 :=
  let n := CallableFixedPrime.Reg.n
  let a := CallableFixedPrime.Reg.ab
  let b := CallableFixedPrime.Reg.bc
  let c := CallableFixedPrime.Reg.ac
  let free := CallableFixedPrime.Reg.base
  let prime := CallableFixedPrime.Reg.prime
  let input := parameterBank DyadicParameters.Reg.side
  ram[ Reg.savedBound ← Reg.bound; n ← Reg.side; a ← Reg.ab; b ← Reg.bc;
    c ← Reg.ac; free ← Reg.free; input ← Reg.side; prime ← #0 ]

/-- The entire actual parameter computation, not a supplied exponent or geometry flag. -/
@[expose] def parameters : Code .standard 640 := DyadicParameters.program.rename parameterBank

/-- Preserve actual D,g and deliver original arrays to the actual selector. -/
@[expose] def selectArguments : Code .standard 640 :=
  let dimension := CallableFixedPrime.Reg.dimension
  let groups := CallableFixedPrime.Reg.groups
  let computedD := parameterBank DyadicParameters.Reg.window
  let computedG := parameterBank DyadicParameters.Reg.groups
  let n := CallableFixedPrime.Reg.n
  let a := CallableFixedPrime.Reg.ab
  let b := CallableFixedPrime.Reg.bc
  let c := CallableFixedPrime.Reg.ac
  let free := CallableFixedPrime.Reg.base
  let side := selectorBank PrimeSelection.Reg.side
  let window := selectorBank PrimeSelection.Reg.window
  let ab := selectorBank PrimeSelection.Reg.inputAB
  let bc := selectorBank PrimeSelection.Reg.inputBC
  let ac := selectorBank PrimeSelection.Reg.inputAC
  let scratch := selectorBank PrimeSelection.Reg.scratch
  ram[ dimension ← computedD; groups ← computedG; side ← n; window ← dimension;
    ab ← a; bc ← b; ac ← c; scratch ← free ]

/-- Complete native prime enumeration and actual cyclic-Strassen counting. -/
@[expose] def selectPrime : Code .standard 640 :=
  (PrimeSelection.program CountPrime.program).rename selectorBank

/-- Deliver the actual selected prime to the actual complete callable solver. -/
@[expose] def solve : Code .standard 640 :=
  let p := CallableFixedPrime.Reg.prime
  let chosen := selectorBank PrimeSelection.Reg.best
  .seq (ram[ p ← chosen ]) CallableFixedPrime.program

/-- Deliver original arguments to the existing small-input exhaustive block. -/
@[expose] def slowArguments : Code .standard 640 := ram[
  Reg.side ← CallableFixedPrime.Reg.n; Reg.bound ← Reg.savedBound;
  Reg.ab ← CallableFixedPrime.Reg.ab; Reg.bc ← CallableFixedPrime.Reg.bc;
  Reg.ac ← CallableFixedPrime.Reg.ac; Reg.free ← CallableFixedPrime.Reg.base ]

/-- Real exhaustive small-input solving, including raw result transfer. -/
@[expose] def slow : Code .standard 640 :=
  .seq slowArguments (.seq (ThreeSum.Host.Slow.program.rename slowBank)
    (ram[ CallableFixedPrime.Reg.found ← Reg.result ]))

/-- Actual selector delivery, complete selection and complete fixed-prime solving. -/
@[expose] def fast : Code .standard 640 := .seq selectArguments (.seq selectPrime solve)

/-- Restore every original host argument and deliver the actual raw Boolean. -/
@[expose] def restore : Code .standard 640 := ram[
  Reg.side ← CallableFixedPrime.Reg.n; Reg.bound ← Reg.savedBound;
  Reg.ab ← CallableFixedPrime.Reg.ab; Reg.bc ← CallableFixedPrime.Reg.bc;
  Reg.ac ← CallableFixedPrime.Reg.ac; Reg.free ← CallableFixedPrime.Reg.base;
  Reg.result ← CallableFixedPrime.Reg.found ]

/-- One finite runtime program computes parameters/prime and decides original ExactTriangle.
The fast flag is read before the selected-prime delivery overwrites its initial zero argument. -/
@[expose] def program : Code .standard 640 :=
  let flag := parameterBank DyadicParameters.Reg.fast
  .seq save (.seq parameters
    (.seq (.branch (.lt CallableFixedPrime.Reg.prime flag) fast slow) restore))

/-- The actual16-register parameter placement is injective. -/
theorem parameterBank_injective : Function.Injective parameterBank := fun _ _ h => by
  have := congrArg Fin.val h
  dsimp only [parameterBank] at this
  exact Fin.ext (by omega)

/-- The full actual selector bank is embedded without aliasing. -/
theorem selectorBank_injective : Function.Injective selectorBank :=
  fun _ _ h => Fin.ext (congrArg (fun k : Fin 640 => k.val) h)

/-- The full actual exhaustive bank is embedded without aliasing. -/
theorem slowBank_injective : Function.Injective slowBank :=
  fun _ _ h => Fin.ext (congrArg (fun k : Fin 640 => k.val) h)

/-- Parameters preserve the complete original protocol and all high saved arguments. -/
theorem parameters_preserves (j : Fin 640) (hj : j.val < 144 ∨ 160 ≤ j.val) :
    parameters.Preserves j :=
  DyadicParameters.program.preserves_rename_of_offset parameterBank (fun _ => rfl) j hj

/-- The assembled program cannot inspect physical width. -/
theorem program_not_readsWidth : ¬program.ReadsWidth := by
  have hp : ¬parameters.ReadsWidth := by
    rw [parameters, Code.readsWidth_rename]
    exact Code.not_readsWidth_of_program DyadicParameters.program_fixed.2
  have hc : ¬CountPrime.program.ReadsWidth :=
    (not_or.1 (Code.not_readsWidth_of_program CountPrime.program_fixed.2)).2
  have hs : ¬selectPrime.ReadsWidth := by
    simpa only [selectPrime, Code.readsWidth_rename] using PrimeSelection.not_readsWidth hc
  have hb : ¬(ThreeSum.Host.Slow.program.rename slowBank).ReadsWidth := by
    rw [Code.readsWidth_rename]
    exact ThreeSum.Host.Slow.callee.not_readsWidth
  simpa only [program, fast, solve, slow, save, selectArguments, slowArguments, restore,
    Code.ReadsWidth, CallableFixedPrime.program_not_readsWidth, hp, hs, hb,
    Op.ReadsWidth, false_or, or_false, Op.bin] using (show ¬False by decide)

/-- The complete parameter/selection/fast/slow composition is one fixed finite native program. -/
theorem program_fixed : (program.program Reg.result).length ≤ 434000 ∧
    ¬(program.program Reg.result).ReadsWidth := by
  refine ⟨?_, Code.not_readsWidth_program program_not_readsWidth _⟩
  have hp := DyadicParameters.program_fixed.1
  have hs := CountPrime.program_fixed.1
  have hc := CallableFixedPrime.program_fixed.1
  rw [Code.length_program] at hp hs hc ⊢
  have hle : CountPrime.program.size ≤ CountPrime.entryProgram.size := by
    rw [show CountPrime.entryProgram = .seq CountPrime.input CountPrime.program from rfl,
      Code.size_seq]
    exact Nat.le_add_left _ _
  have hslow : ThreeSum.Host.Slow.program.size ≤ 128 := by decide +kernel
  have htotal : program.size = save.size +
      (parameters.size + ((slow.size + fast.size + 2) + restore.size)) := by
    rw [show program = .seq save (.seq parameters
      (.seq (.branch (.lt CallableFixedPrime.Reg.prime (parameterBank DyadicParameters.Reg.fast))
        fast slow) restore)) from rfl,
      Code.size_seq, Code.size_seq, Code.size_seq, Code.size_branch]
  have hfast : fast.size =
      selectArguments.size + (selectPrime.size + (1 + CallableFixedPrime.program.size)) := by
    rw [show fast = .seq selectArguments (.seq selectPrime solve) from rfl,
      show solve = .seq (.op (.copy CallableFixedPrime.Reg.prime
        (selectorBank PrimeSelection.Reg.best))) CallableFixedPrime.program from rfl,
      Code.size_seq, Code.size_seq, Code.size_seq, Code.size_op]
  have hsmall : slow.size = slowArguments.size + (ThreeSum.Host.Slow.program.size + 1) := by
    rw [show slow = .seq slowArguments (.seq (ThreeSum.Host.Slow.program.rename slowBank)
      (.op (.copy CallableFixedPrime.Reg.found Reg.result))) from rfl,
      Code.size_seq, Code.size_seq, Code.size_rename, Code.size_op]
  have hselect : selectPrime.size = CountPrime.program.size + 50 := by
    simpa only [selectPrime, Code.size_rename] using PrimeSelection.program_size CountPrime.program
  have hparam : parameters.size = DyadicParameters.program.size := Code.size_rename _ _
  rw [htotal, hfast, hsmall, hparam, hselect, show save.size = 8 from rfl,
    show selectArguments.size = 8 from rfl, show slowArguments.size = 6 from rfl,
    show restore.size = 7 from rfl]
  omega

section

open Cslib.Algorithms.ExactTriangle

/-- Execute all actual parameter instructions above the selector, preserving original arguments. -/
theorem exec_parameters {W n : ℕ} (x : Data 640)
    (hn : x.regs (parameterBank DyadicParameters.Reg.side) = n)
    (hfit : Fits W (DyadicParameters.wordBudget n)) :
    ∃ y, ExecWithin W parameters x y (DyadicParameters.timeBound n) ∧
      y.regs (parameterBank DyadicParameters.Reg.side) = n ∧
      y.regs (parameterBank DyadicParameters.Reg.blocks) = ParameterChoice.blocks n ∧
      y.regs (parameterBank DyadicParameters.Reg.level) = ParameterChoice.level n ∧
      y.regs (parameterBank DyadicParameters.Reg.window) = ParameterChoice.window n ∧
      y.regs (parameterBank DyadicParameters.Reg.groups) = ParameterChoice.groups n ∧
      y.regs (parameterBank DyadicParameters.Reg.tensorDepth) = ParameterChoice.tensorDepth n ∧
      y.regs (parameterBank DyadicParameters.Reg.fast) =
        (if 0 < ParameterChoice.blocks n then 1 else 0) ∧
      y.mem = x.mem ∧
      ∀ j : Fin 640, j.val < 144 ∨ 160 ≤ j.val → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨yn, yb, yl, yd, yg, yL, yf, ym⟩, -⟩ :=
    ExecWithin.rename_post parameterBank_injective
      (DyadicParameters.exec (x.comap parameterBank) hn hfit)
  exact ⟨y, hy, yn, yb, yl, yd, yg, yL, yf, ym,
    fun j hj => hy.regs_eq (parameters_preserves j hj)⟩

end

private theorem save_preserves_low : ∀ j : Fin 640, j.val < 143 → save.Preserves j := by
  decide +kernel

private theorem restore_preserves_high : ∀ j : Fin 640, 7 ≤ j.val → restore.Preserves j := by
  decide +kernel

/-- Eight actual instructions save the original protocol and seed the real parameter input. -/
theorem exec_save {W : ℕ} (x : Data 640) (h0 : Fits W 0) :
    ∃ y, ExecWithin W save x y 8 ∧ y.mem = x.mem ∧
      y.regs Reg.savedBound = x.regs Reg.bound ∧
      y.regs CallableFixedPrime.Reg.n = x.regs Reg.side ∧
      y.regs CallableFixedPrime.Reg.ab = x.regs Reg.ab ∧
      y.regs CallableFixedPrime.Reg.bc = x.regs Reg.bc ∧
      y.regs CallableFixedPrime.Reg.ac = x.regs Reg.ac ∧
      y.regs CallableFixedPrime.Reg.base = x.regs Reg.free ∧
      y.regs (parameterBank DyadicParameters.Reg.side) = x.regs Reg.side ∧
      y.regs CallableFixedPrime.Reg.prime = 0 ∧
      ∀ j : Fin 640, j.val < 143 → y.regs j = x.regs j := by
  let _ := h0
  refine WP.exists_execWithin_preserves (fun j hj => save_preserves_low j hj) ?_
  wram_exec [save]
  intro hpres
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, hpres⟩

/-- Seven actual copies return the raw verdict and restore the six original host arguments. -/
theorem exec_restore {W : ℕ} (x : Data 640) :
    ∃ y, ExecWithin W restore x y 7 ∧ y.mem = x.mem ∧
      y.regs Reg.side = x.regs CallableFixedPrime.Reg.n ∧
      y.regs Reg.bound = x.regs Reg.savedBound ∧
      y.regs Reg.ab = x.regs CallableFixedPrime.Reg.ab ∧
      y.regs Reg.bc = x.regs CallableFixedPrime.Reg.bc ∧
      y.regs Reg.ac = x.regs CallableFixedPrime.Reg.ac ∧
      y.regs Reg.free = x.regs CallableFixedPrime.Reg.base ∧
      y.regs Reg.result = x.regs CallableFixedPrime.Reg.found ∧
      ∀ j : Fin 640, 7 ≤ j.val → y.regs j = x.regs j := by
  refine WP.exists_execWithin_preserves (fun j hj => restore_preserves_high j hj) ?_
  wram_exec [restore]
  intro hpres
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, hpres⟩

private theorem selectArguments_preserves : ∀ j : Fin 640,
    143 ≤ j.val → j ≠ CallableFixedPrime.Reg.dimension → j ≠ CallableFixedPrime.Reg.groups →
      selectArguments.Preserves j := by decide +kernel

private theorem slowArguments_preserves : ∀ j : Fin 640,
    6 ≤ j.val → slowArguments.Preserves j := by decide +kernel

/-- Deliver computed D,g and the original source pointers to the actual selector in eight copies. -/
theorem exec_selectArguments {W : ℕ} (x : Data 640) :
    ∃ y, ExecWithin W selectArguments x y 8 ∧ y.mem = x.mem ∧
      y.regs CallableFixedPrime.Reg.dimension =
        x.regs (parameterBank DyadicParameters.Reg.window) ∧
      y.regs CallableFixedPrime.Reg.groups = x.regs (parameterBank DyadicParameters.Reg.groups) ∧
      y.regs (selectorBank PrimeSelection.Reg.side) = x.regs CallableFixedPrime.Reg.n ∧
      y.regs (selectorBank PrimeSelection.Reg.window) =
        x.regs (parameterBank DyadicParameters.Reg.window) ∧
      y.regs (selectorBank PrimeSelection.Reg.inputAB) = x.regs CallableFixedPrime.Reg.ab ∧
      y.regs (selectorBank PrimeSelection.Reg.inputBC) = x.regs CallableFixedPrime.Reg.bc ∧
      y.regs (selectorBank PrimeSelection.Reg.inputAC) = x.regs CallableFixedPrime.Reg.ac ∧
      y.regs (selectorBank PrimeSelection.Reg.scratch) = x.regs CallableFixedPrime.Reg.base ∧
      ∀ j : Fin 640, 143 ≤ j.val → j ≠ CallableFixedPrime.Reg.dimension →
        j ≠ CallableFixedPrime.Reg.groups → y.regs j = x.regs j := by
  refine WP.exists_execWithin_preserves
    (P := fun j : Fin 640 =>
      143 ≤ j.val ∧ j ≠ CallableFixedPrime.Reg.dimension ∧ j ≠ CallableFixedPrime.Reg.groups)
    (fun j hj => selectArguments_preserves j hj.1 hj.2.1 hj.2.2) ?_
  wram_exec [selectArguments]
  intro hpres
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    fun j hj hd hg => hpres j ⟨hj, hd, hg⟩⟩

/-- Deliver the unchanged original six-word host protocol before the real exhaustive call. -/
theorem exec_slowArguments {W : ℕ} (x : Data 640) :
    ∃ y, ExecWithin W slowArguments x y 6 ∧ y.mem = x.mem ∧
      y.regs Reg.side = x.regs CallableFixedPrime.Reg.n ∧
      y.regs Reg.bound = x.regs Reg.savedBound ∧
      y.regs Reg.ab = x.regs CallableFixedPrime.Reg.ab ∧
      y.regs Reg.bc = x.regs CallableFixedPrime.Reg.bc ∧
      y.regs Reg.ac = x.regs CallableFixedPrime.Reg.ac ∧
      y.regs Reg.free = x.regs CallableFixedPrime.Reg.base ∧
      ∀ j : Fin 640, 6 ≤ j.val → y.regs j = x.regs j := by
  refine WP.exists_execWithin_preserves (fun j hj => slowArguments_preserves j hj) ?_
  wram_exec [slowArguments]
  intro hpres
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, hpres⟩

section

open Cslib.Algorithms.ExactTriangle

/-- Real small-input solving from the saved original arguments, with arbitrary old registers
and aliased matrices. This execution rule also applies to zero vertices or zero weight bound. -/
theorem exec_slow {W n F b : ℕ} (x : Data 640) (A B C : Fin n → Fin n → ℤ)
    (hn : x.regs CallableFixedPrime.Reg.n = n)
    (hAB : x.regs CallableFixedPrime.Reg.ab + n * n ≤ b)
    (hBC : x.regs CallableFixedPrime.Reg.bc + n * n ≤ b)
    (hAC : x.regs CallableFixedPrime.Reg.ac + n * n ≤ b)
    (hfit : Fits W (b + n * (n * n) + 6 * F + 10))
    (hmA : ∀ i j, x.mem (x.regs CallableFixedPrime.Reg.ab + i.val * n + j.val) =
      Signed.encode (A i j))
    (hmB : ∀ i j, x.mem (x.regs CallableFixedPrime.Reg.bc + i.val * n + j.val) =
      Signed.encode (B i j))
    (hmC : ∀ i j, x.mem (x.regs CallableFixedPrime.Reg.ac + i.val * n + j.val) =
      Signed.encode (C i j))
    (hA : ∀ i j, |A i j| ≤ (F : ℤ)) (hB : ∀ i j, |B i j| ≤ (F : ℤ))
    (hC : ∀ i j, |C i j| ≤ (F : ℤ)) :
    ∃ y, ExecWithin W slow x y (39 * (n * (n * n)) + 16) ∧
      y.regs CallableFixedPrime.Reg.found ≤ 1 ∧
      (y.regs CallableFixedPrime.Reg.found = 1 ↔ HasZeroTriangle A B C) ∧ y.mem = x.mem ∧
      ∀ j : Fin 640, 24 ≤ j.val → j ≠ CallableFixedPrime.Reg.found → y.regs j = x.regs j := by
  obtain ⟨a, ha, am, an, _, aAB, aBC, aAC, ab, ar⟩ := exec_slowArguments (W := W) x
  obtain ⟨z', solve, ⟨zbool, ziff, zm⟩, frame⟩ :=
    ExecWithin.rename_post slowBank_injective (ThreeSum.Host.Slow.exec_at A B C
      (a.comap slowBank) (an.trans hn) aAB aBC aAC hAB hBC hAC hfit
      (fun i j => (congrFun am _).trans (hmA i j))
      (fun i j => (congrFun am _).trans (hmB i j))
      (fun i j => (congrFun am _).trans (hmC i j)) hA hB hC)
  let y := z'.set CallableFixedPrime.Reg.found (z'.regs Reg.result)
  have copy : ExecWithin (B := .standard) W
      (ram[ CallableFixedPrime.Reg.found ← Reg.result ]) z' y 1 := ExecWithin.copy
  have he : ExecWithin W slow x y (39 * (n * (n * n)) + 16) := by
    exact (ha.seq (solve.seq copy)).mono (le_of_eq (by ring))
  refine ⟨y, he, zbool, ziff, zm.trans am, ?_⟩
  · intro j hj hneq
    have outside : ∀ i, slowBank i ≠ j := by
      intro i hi
      have hv := congrArg Fin.val hi
      have := i.isLt
      change i.val = j.val at hv
      omega
    exact (show y.regs j = z'.regs j from Function.update_of_ne hneq _ _).trans
      ((frame j outside).trans (ar j (by omega)))

end

end Cslib.Algorithms.WordRAM.ExactTriangle.ParameterSelecting
