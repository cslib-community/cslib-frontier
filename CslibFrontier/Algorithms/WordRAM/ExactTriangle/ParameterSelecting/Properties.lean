/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.ParameterSelecting.Program
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime.Properties

/-!
# Fixed banks and native code properties of the assembled solver

All three actual component banks are embedded injectively. Parameter and selector calls retain
saved original data above their bank; the complete callable solver retains its existing low160
and original-argument frames. Register transport does not relocate a memory address implicitly.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.ParameterSelecting

open Cslib.WordRAM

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

private theorem not_readsWidth_of_ops {B r} {c : Code B r}
    (hops : ∀ o ∈ c.ops, ¬((flatMachine 0 B r).op o).ReadsWidth) : ¬c.ReadsWidth := by
  induction c using Code.induct with
  | skip | rand _ _ => exact id
  | op o =>
    exact fun hr =>
      hops (Sum.inl o) (List.mem_singleton.2 rfl)
        (by simpa [flatMachine, Instr.ReadsWidth, Code.ReadsWidth] using hr)
  | seq _ _ ih₁ ih₂ | branch _ _ _ ih₁ ih₂ =>
    rintro (hr | hr)
    · exact ih₁ (fun o ho => hops o (List.mem_append.2 (.inl ho))) hr
    · exact ih₂ (fun o ho => hops o (List.mem_append.2 (.inr ho))) hr
  | loop _ _ ih | loopUntil _ _ ih => exact ih hops

private theorem not_readsWidth_of_program {B r} {c : Code B r} {out : Fin r}
    (h : ¬(c.program out).ReadsWidth) : ¬c.ReadsWidth :=
  not_readsWidth_of_ops <|
    (Cslib.Program.Code.forall_mem_assemble_iff (flatMachine 0 B r) c 0
      (fun i => ¬i.ReadsWidth) (fun _ => id) (fun _ _ => id)).1
      (fun i hi hr => h ⟨i, List.mem_append.2 (.inl hi), hr⟩)

/-- The assembled program cannot inspect physical width. -/
theorem program_not_readsWidth : ¬program.ReadsWidth := by
  have hp : ¬parameters.ReadsWidth := by
    rw [parameters, Code.readsWidth_rename]
    exact not_readsWidth_of_program DyadicParameters.program_fixed.2
  have hc : ¬CountPrime.program.ReadsWidth :=
    (not_or.1 (not_readsWidth_of_program CountPrime.program_fixed.2)).2
  have hs : ¬selectPrime.ReadsWidth := by
    simpa only [selectPrime, Code.readsWidth_rename] using PrimeSelection.not_readsWidth hc
  have hb : ¬(ThreeSum.Host.Slow.program.rename slowBank).ReadsWidth := by
    rw [Code.readsWidth_rename]
    exact ThreeSum.Host.Slow.callee.not_readsWidth
  simpa only [program, fast, solve, slow, save, selectArguments, slowArguments, restore,
    Code.ReadsWidth, CallableFixedPrime.program_not_readsWidth, hp, hs, hb,
    Op.ReadsWidth, false_or, or_false, Op.bin] using (show ¬False by decide)

private theorem length_program {B r} (c : Code B r) (out : Fin r) :
    (c.program out).length = c.size + 1 := by
  simp only [Code.program, List.length_append, Code.length_assemble, List.length_singleton]

private theorem size_op {B r} (o : Op B r) : (Code.op o).size = 1 := rfl

private theorem size_seq {B r} (a b : Code B r) : (Code.seq a b).size = a.size + b.size := rfl

private theorem size_branch {B r} (c : Cond r) (a b : Code B r) :
    (Code.branch c a b).size = b.size + a.size + 2 := rfl

/-- The complete parameter/selection/fast/slow composition is one fixed finite native program. -/
theorem program_fixed : (program.program Reg.result).length ≤ 434000 ∧
    ¬(program.program Reg.result).ReadsWidth := by
  refine ⟨?_, Code.not_readsWidth_program program_not_readsWidth _⟩
  have hp := DyadicParameters.program_fixed.1
  have hs := CountPrime.program_fixed.1
  have hc := CallableFixedPrime.program_fixed.1
  rw [length_program] at hp hs hc ⊢
  have hle : CountPrime.program.size ≤ CountPrime.entryProgram.size := by
    rw [show CountPrime.entryProgram = .seq CountPrime.input CountPrime.program from rfl, size_seq]
    exact Nat.le_add_left _ _
  have hslow : ThreeSum.Host.Slow.program.size ≤ 128 := by decide +kernel
  have htotal : program.size = save.size +
      (parameters.size + ((slow.size + fast.size + 2) + restore.size)) := by
    rw [show program = .seq save (.seq parameters
      (.seq (.branch (.lt CallableFixedPrime.Reg.prime (parameterBank DyadicParameters.Reg.fast))
        fast slow) restore)) from rfl, size_seq, size_seq, size_seq, size_branch]
  have hfast : fast.size =
      selectArguments.size + (selectPrime.size + (1 + CallableFixedPrime.program.size)) := by
    rw [show fast = .seq selectArguments (.seq selectPrime solve) from rfl,
      show solve = .seq (.op (.copy CallableFixedPrime.Reg.prime
        (selectorBank PrimeSelection.Reg.best))) CallableFixedPrime.program from rfl,
      size_seq, size_seq, size_seq, size_op]
  have hsmall : slow.size = slowArguments.size + (ThreeSum.Host.Slow.program.size + 1) := by
    rw [show slow = .seq slowArguments (.seq (ThreeSum.Host.Slow.program.rename slowBank)
      (.op (.copy CallableFixedPrime.Reg.found Reg.result))) from rfl,
      size_seq, size_seq, Code.size_rename, size_op]
  have hselect : selectPrime.size = CountPrime.program.size + 50 := by
    simpa only [selectPrime, Code.size_rename] using PrimeSelection.program_size CountPrime.program
  have hparam : parameters.size = DyadicParameters.program.size := Code.size_rename _ _
  rw [htotal, hfast, hsmall, hparam, hselect, show save.size = 8 from rfl,
    show selectArguments.size = 8 from rfl, show slowArguments.size = 6 from rfl,
    show restore.size = 7 from rfl]
  omega

end Cslib.Algorithms.WordRAM.ExactTriangle.ParameterSelecting
