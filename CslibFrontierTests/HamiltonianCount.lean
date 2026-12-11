/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Algorithms.Lean.TSP.HamiltonianCount
public import CslibFrontier.Algorithms.WordRAM.HamiltonianCount
meta import CslibFrontier.Algorithms.WordRAM.HamiltonianCount
public import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Computability.WordRAM.Structured.FastEval
meta import CslibFrontier.Computability.WordRAM.Structured.FastEval

/-!
# Worked inclusion–exclusion Hamiltonian-path counting examples

These checked examples exercise both the pure Karp–Bax specification
(`Cslib.Algorithms.Lean.TSP.countHamPaths`, `decideHamPath`) using `decide +kernel` and the
explicit computable standard-basis Word-RAM programs
(`Cslib.Algorithms.WordRAM.HamiltonianCount.program` and `decideProgram`), both via formal
`Executes`/`Cslib.WordRAM.run` certificates and via direct compiled execution with
`Cslib.WordRAM.run` and `Program.runFast`:

1. A directed path `0 → 1 → 2` on `Fin 3` (`count = 1`, `decide = 1`).
2. A directed branching graph `0 → 1, 0 → 2` on `Fin 3` with no Hamiltonian path (`count = 0`,
   `decide = 0`).
3. A directed cycle `0 → 1 → 2 → 0` on `Fin 3` (`count = 3`, `decide = 1`) and complete loopless
   directed graphs on `Fin 3` (`3! = 6`) and `Fin 4` (`4! = 24`).
4. A 4-vertex diamond digraph (`0 → 1, 0 → 2, 1 ↔ 2, 1 → 3, 2 → 3`) with `2` Hamiltonian paths.
5. Edge and boundary cases: `0`- and `1`-vertex digraphs (including a `1`-vertex self-loop), a
   `2`-vertex digraph with self-loops only (`0 → 0, 1 → 1`, where inclusion–exclusion cancels
   nonzero walks to `0`), an asymmetric `2`-vertex single arc (`0 → 1`, `count = 1`), width-blind
   execution agreement across widths `12` and `64`, and a too-narrow width fault boundary (`w = 2`).
-/

public section

set_option linter.hashCommand false

namespace CslibFrontierTests.HamiltonianCount

open Cslib.Algorithms.Lean.TSP
open Cslib.Algorithms.WordRAM.HamiltonianCount
open Cslib.WordRAM

private theorem executes_count (I : Instance) (w : ℕ) (hfit : I.FitsWidth w)
    {c : ℕ} (hc : (hamPaths I.adj).card = c) :
    ∃ steps ≤ countTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n),
      Executes w program (.init I.encode) c steps ∧
        Cslib.WordRAM.run w program (countTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n))
            (.init I.encode) = some (c, steps) := by
  obtain ⟨steps, hexec, hbound⟩ := computesInTime_program I w hfit (I.inputFits hfit)
  have hexec' : Executes w program (.init I.encode) c steps := hc ▸ hexec
  exact ⟨steps, hbound, hexec', run_mono hexec'.run_eq hbound⟩

private theorem executes_decide (I : Instance) (w : ℕ) (hfit : I.FitsWidth w)
    {b : ℕ} (hb : (if (hamPaths I.adj).Nonempty then 1 else 0) = b) :
    ∃ steps ≤ decideTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n),
      Executes w decideProgram (.init I.encode) b steps ∧
        Cslib.WordRAM.run w decideProgram (decideTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n))
            (.init I.encode) = some (b, steps) := by
  obtain ⟨steps, hexec, hbound⟩ := computesInTime_decideProgram I w hfit (I.inputFits hfit)
  have hexec' : Executes w decideProgram (.init I.encode) b steps := hb ▸ hexec
  exact ⟨steps, hbound, hexec', run_mono hexec'.run_eq hbound⟩

private def checkRun (I : Instance) (w expectedCount : ℕ) : Bool :=
  let budgetCount := countTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n)
  let budgetDecide := decideTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n)
  let expectedDecide := if 0 < expectedCount then 1 else 0
  match Cslib.WordRAM.run w program budgetCount (.init I.encode),
      Cslib.WordRAM.run w decideProgram budgetDecide (.init I.encode) with
  | some (c, tc), some (d, td) =>
      decide (c = expectedCount ∧ tc ≤ budgetCount ∧ d = expectedDecide ∧ td ≤ budgetDecide)
  | _, _ => false

private def checkRunFast (I : Instance) (w expectedCount : ℕ) : Bool :=
  let budgetCount := countTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n)
  let budgetDecide := decideTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n)
  let expectedDecide := if 0 < expectedCount then 1 else 0
  match Program.runFast w budgetCount program I.encode,
      Program.runFast w budgetDecide decideProgram I.encode with
  | some (c, tc), some (d, td) =>
      decide (c = expectedCount ∧ tc ≤ budgetCount ∧ d = expectedDecide ∧ td ≤ budgetDecide)
  | _, _ => false

example : ¬ program.ReadsWidth := not_readsWidth_program
example : ¬ decideProgram.ReadsWidth := not_readsWidth_decideProgram
#guard countRegs == 20
#guard decideRegs == 20
#guard program.length > 0
#guard decideProgram.length > program.length

/-! ### 1. A directed path on three vertices -/

/-- The directed path `0 → 1 → 2` on `Fin 3`. -/
def path3 : Fin 3 → Fin 3 → Bool :=
  ![![false, true, false], ![false, false, true], ![false, false, false]]

/-- Word-RAM instance for `path3`. -/
abbrev path3Inst : Instance := ⟨3, path3⟩

example : countHamPaths path3 = 1 := by decide +kernel
example : (hamPaths path3).card = 1 := by
  rw [card_hamPaths_eq_toNat_countHamPaths]
  decide +kernel
example : decideHamPath path3 = true := by decide +kernel
example : (hamPaths path3).Nonempty := (decideHamPath_eq_true_iff path3).1 (by decide +kernel)

example : path3Inst.encode = [3, 0, 1, 0, 0, 0, 1, 0, 0, 0] := by decide +kernel
#guard checkRun path3Inst 12 1
example : ∃ steps ≤ countTimeFactor * ((3 ^ 3 + 1) * 2 ^ 3),
    Executes 12 program (.init path3Inst.encode) 1 steps ∧
      Cslib.WordRAM.run 12 program (countTimeFactor * ((3 ^ 3 + 1) * 2 ^ 3))
          (.init path3Inst.encode) = some (1, steps) :=
  executes_count path3Inst 12 (by decide +kernel)
    (by rw [card_hamPaths_eq_toNat_countHamPaths]; decide +kernel)
example : ∃ steps ≤ decideTimeFactor * ((3 ^ 3 + 1) * 2 ^ 3),
    Executes 12 decideProgram (.init path3Inst.encode) 1 steps ∧
      Cslib.WordRAM.run 12 decideProgram (decideTimeFactor * ((3 ^ 3 + 1) * 2 ^ 3))
          (.init path3Inst.encode) = some (1, steps) :=
  executes_decide path3Inst 12 (by decide +kernel) (by
    have hne : (hamPaths path3).Nonempty :=
      (decideHamPath_eq_true_iff path3).1 (by decide +kernel)
    simp [hne])

/-! ### 2. A digraph on three vertices without a Hamiltonian path -/

/-- Out-branching `0 → 1` and `0 → 2` with no arcs between `1` and `2`. -/
def noHam3 : Fin 3 → Fin 3 → Bool :=
  ![![false, true, true], ![false, false, false], ![false, false, false]]

/-- Word-RAM instance for `noHam3`. -/
abbrev noHam3Inst : Instance := ⟨3, noHam3⟩

example : countHamPaths noHam3 = 0 := by decide +kernel
example : decideHamPath noHam3 = false := by decide +kernel
example : ¬ (hamPaths noHam3).Nonempty := fun h => by
  have := (decideHamPath_eq_true_iff noHam3).2 h
  revert this
  decide +kernel

#guard checkRun noHam3Inst 12 0
example : ∃ steps ≤ countTimeFactor * ((3 ^ 3 + 1) * 2 ^ 3),
    Executes 12 program (.init noHam3Inst.encode) 0 steps ∧
      Cslib.WordRAM.run 12 program (countTimeFactor * ((3 ^ 3 + 1) * 2 ^ 3))
          (.init noHam3Inst.encode) = some (0, steps) :=
  executes_count noHam3Inst 12 (by decide +kernel)
    (by rw [card_hamPaths_eq_toNat_countHamPaths]; decide +kernel)
example : ∃ steps ≤ decideTimeFactor * ((3 ^ 3 + 1) * 2 ^ 3),
    Executes 12 decideProgram (.init noHam3Inst.encode) 0 steps ∧
      Cslib.WordRAM.run 12 decideProgram (decideTimeFactor * ((3 ^ 3 + 1) * 2 ^ 3))
          (.init noHam3Inst.encode) = some (0, steps) :=
  executes_decide noHam3Inst 12 (by decide +kernel) (by
    have hne : ¬ (hamPaths noHam3).Nonempty := fun h => by
      have := (decideHamPath_eq_true_iff noHam3).2 h
      revert this
      decide +kernel
    simp [hne])

/-! ### 3. Directed cycle `C₃` and complete loopless directed graphs `K₃`, `K₄` -/

/-- Directed 3-cycle `0 → 1 → 2 → 0` with `3` Hamiltonian paths (one per starting vertex). -/
def cycle3 : Fin 3 → Fin 3 → Bool :=
  ![![false, true, false], ![false, false, true], ![true, false, false]]

/-- Word-RAM instance for `cycle3`. -/
abbrev cycle3Inst : Instance := ⟨3, cycle3⟩

example : countHamPaths cycle3 = 3 := by decide +kernel
#guard checkRun cycle3Inst 12 3

/-- Complete loopless directed graph on `Fin n`: an arc between every pair of distinct vertices. -/
def completeDigraph (n : ℕ) (u v : Fin n) : Bool := u != v

/-- Word-RAM instance for `K₃`. -/
abbrev k3Inst : Instance := ⟨3, completeDigraph 3⟩

/-- Word-RAM instance for `K₄`. -/
abbrev k4Inst : Instance := ⟨4, completeDigraph 4⟩

example : countHamPaths (completeDigraph 3) = 6 := by decide +kernel
example : (hamPaths (completeDigraph 3)).card = 6 := by
  rw [card_hamPaths_eq_toNat_countHamPaths]
  decide +kernel
#guard checkRun k3Inst 12 6
example : ∃ steps ≤ countTimeFactor * ((3 ^ 3 + 1) * 2 ^ 3),
    Executes 12 program (.init k3Inst.encode) 6 steps ∧
      Cslib.WordRAM.run 12 program (countTimeFactor * ((3 ^ 3 + 1) * 2 ^ 3))
          (.init k3Inst.encode) = some (6, steps) :=
  executes_count k3Inst 12 (by decide +kernel)
    (by rw [card_hamPaths_eq_toNat_countHamPaths]; decide +kernel)
example : ∃ steps ≤ decideTimeFactor * ((3 ^ 3 + 1) * 2 ^ 3),
    Executes 12 decideProgram (.init k3Inst.encode) 1 steps ∧
      Cslib.WordRAM.run 12 decideProgram (decideTimeFactor * ((3 ^ 3 + 1) * 2 ^ 3))
          (.init k3Inst.encode) = some (1, steps) :=
  executes_decide k3Inst 12 (by decide +kernel) (by
    have hne : (hamPaths (completeDigraph 3)).Nonempty :=
      (decideHamPath_eq_true_iff (completeDigraph 3)).1 (by decide +kernel)
    simp [hne])

example : countHamPaths (completeDigraph 4) = 24 := by decide +kernel
example : (hamPaths (completeDigraph 4)).card = 24 := by
  rw [card_hamPaths_eq_toNat_countHamPaths]
  decide +kernel
#guard checkRunFast k4Inst 16 24

/-! ### 4. A 4-vertex diamond digraph with two Hamiltonian paths -/

/-- `0` reaches `1` and `2`, `1` and `2` have arcs both ways, and both reach `3`: the two
Hamiltonian paths are `0 → 1 → 2 → 3` and `0 → 2 → 1 → 3`. -/
def diamond4 : Fin 4 → Fin 4 → Bool :=
  ![![false, true, true, false],
    ![false, false, true, true],
    ![false, true, false, true],
    ![false, false, false, false]]

/-- Word-RAM instance for `diamond4`. -/
abbrev diamond4Inst : Instance := ⟨4, diamond4⟩

example : countHamPaths diamond4 = 2 := by decide +kernel
example : (hamPaths diamond4).card = 2 := by
  rw [card_hamPaths_eq_toNat_countHamPaths]
  decide +kernel
example : decideHamPath diamond4 = true := by decide +kernel
#guard checkRunFast diamond4Inst 16 2
example : ∃ steps ≤ countTimeFactor * ((4 ^ 3 + 1) * 2 ^ 4),
    Executes 16 program (.init diamond4Inst.encode) 2 steps ∧
      Cslib.WordRAM.run 16 program (countTimeFactor * ((4 ^ 3 + 1) * 2 ^ 4))
          (.init diamond4Inst.encode) = some (2, steps) :=
  executes_count diamond4Inst 16 (by decide +kernel)
    (by rw [card_hamPaths_eq_toNat_countHamPaths]; decide +kernel)
example : ∃ steps ≤ decideTimeFactor * ((4 ^ 3 + 1) * 2 ^ 4),
    Executes 16 decideProgram (.init diamond4Inst.encode) 1 steps ∧
      Cslib.WordRAM.run 16 decideProgram (decideTimeFactor * ((4 ^ 3 + 1) * 2 ^ 4))
          (.init diamond4Inst.encode) = some (1, steps) :=
  executes_decide diamond4Inst 16 (by decide +kernel) (by
    have hne : (hamPaths diamond4).Nonempty :=
      (decideHamPath_eq_true_iff diamond4).1 (by decide +kernel)
    simp [hne])

/-! ### 5. Edge and boundary cases (`n = 0, 1, 2`, self-loops, asymmetry, width boundaries) -/

/-- Empty digraph on `0` vertices. -/
abbrev empty0Inst : Instance := ⟨0, fun _ _ => false⟩

/-- Loopless digraph on `1` vertex. -/
abbrev one1Inst : Instance := ⟨1, fun _ _ => false⟩

/-- Digraph on `1` vertex with a self-loop. -/
abbrev oneLoopInst : Instance := ⟨1, fun _ _ => true⟩

/-- Digraph on `2` vertices with self-loops `0 → 0`, `1 → 1` only: nonzero walks cancel under
inclusion–exclusion to `0` Hamiltonian paths. -/
def selfLoops2 : Fin 2 → Fin 2 → Bool :=
  ![![true, false], ![false, true]]

/-- Word-RAM instance for `selfLoops2`. -/
abbrev selfLoops2Inst : Instance := ⟨2, selfLoops2⟩

/-- Asymmetric `2`-vertex digraph with a single directed arc `0 → 1` (`count = 1`). -/
def edge2 : Fin 2 → Fin 2 → Bool :=
  ![![false, true], ![false, false]]

/-- Word-RAM instance for `edge2`. -/
abbrev edge2Inst : Instance := ⟨2, edge2⟩

example : countHamPaths (n := 0) (fun _ _ => false) = 1 := by decide +kernel
example : countHamPaths (n := 1) (fun _ _ => false) = 1 := by decide +kernel
example : countHamPaths (n := 1) (fun _ _ => true) = 1 := by decide +kernel
example : countHamPaths selfLoops2 = 0 := by decide +kernel
example : countHamPaths edge2 = 1 := by decide +kernel

#guard checkRun empty0Inst 7 1
#guard checkRun one1Inst 7 1
#guard checkRun oneLoopInst 7 1
#guard checkRun selfLoops2Inst 10 0
#guard checkRun edge2Inst 10 1

-- Width-blindness execution agreement across word widths `12` and `64`, and width-overflow fault
-- boundary at `w = 2` (where `I.encode` / intermediate counts do not fit `2 ^ 2 = 4`).
#guard Cslib.WordRAM.run 12 program (countTimeFactor * ((3 ^ 3 + 1) * 2 ^ 3))
    (.init path3Inst.encode) ==
  Cslib.WordRAM.run 64 program (countTimeFactor * ((3 ^ 3 + 1) * 2 ^ 3))
    (.init path3Inst.encode)
#guard Cslib.WordRAM.run 12 decideProgram (decideTimeFactor * ((3 ^ 3 + 1) * 2 ^ 3))
    (.init noHam3Inst.encode) ==
  Cslib.WordRAM.run 64 decideProgram (decideTimeFactor * ((3 ^ 3 + 1) * 2 ^ 3))
    (.init noHam3Inst.encode)
#guard (Cslib.WordRAM.run 2 program (countTimeFactor * ((3 ^ 3 + 1) * 2 ^ 3))
    (.init path3Inst.encode)).isNone
#guard (Cslib.WordRAM.run 2 decideProgram (decideTimeFactor * ((3 ^ 3 + 1) * 2 ^ 3))
    (.init path3Inst.encode)).isNone

example : ∃ steps ≤ countTimeFactor * ((0 ^ 3 + 1) * 2 ^ 0),
    Executes 7 program (.init empty0Inst.encode) 1 steps ∧
      Cslib.WordRAM.run 7 program (countTimeFactor * ((0 ^ 3 + 1) * 2 ^ 0))
          (.init empty0Inst.encode) = some (1, steps) :=
  executes_count empty0Inst 7 (by decide +kernel)
    (by rw [card_hamPaths_eq_toNat_countHamPaths]; decide +kernel)
example : ∃ steps ≤ decideTimeFactor * ((0 ^ 3 + 1) * 2 ^ 0),
    Executes 7 decideProgram (.init empty0Inst.encode) 1 steps ∧
      Cslib.WordRAM.run 7 decideProgram (decideTimeFactor * ((0 ^ 3 + 1) * 2 ^ 0))
          (.init empty0Inst.encode) = some (1, steps) :=
  executes_decide empty0Inst 7 (by decide +kernel) (by
    have hne : (hamPaths empty0Inst.adj).Nonempty :=
      (decideHamPath_eq_true_iff empty0Inst.adj).1 (by decide +kernel)
    simp [hne])

example : ∃ steps ≤ countTimeFactor * ((1 ^ 3 + 1) * 2 ^ 1),
    Executes 7 program (.init one1Inst.encode) 1 steps ∧
      Cslib.WordRAM.run 7 program (countTimeFactor * ((1 ^ 3 + 1) * 2 ^ 1))
          (.init one1Inst.encode) = some (1, steps) :=
  executes_count one1Inst 7 (by decide +kernel)
    (by rw [card_hamPaths_eq_toNat_countHamPaths]; decide +kernel)
example : ∃ steps ≤ decideTimeFactor * ((1 ^ 3 + 1) * 2 ^ 1),
    Executes 7 decideProgram (.init one1Inst.encode) 1 steps ∧
      Cslib.WordRAM.run 7 decideProgram (decideTimeFactor * ((1 ^ 3 + 1) * 2 ^ 1))
          (.init one1Inst.encode) = some (1, steps) :=
  executes_decide one1Inst 7 (by decide +kernel) (by
    have hne : (hamPaths one1Inst.adj).Nonempty :=
      (decideHamPath_eq_true_iff one1Inst.adj).1 (by decide +kernel)
    simp [hne])

example : ∃ steps ≤ countTimeFactor * ((1 ^ 3 + 1) * 2 ^ 1),
    Executes 7 program (.init oneLoopInst.encode) 1 steps ∧
      Cslib.WordRAM.run 7 program (countTimeFactor * ((1 ^ 3 + 1) * 2 ^ 1))
          (.init oneLoopInst.encode) = some (1, steps) :=
  executes_count oneLoopInst 7 (by decide +kernel)
    (by rw [card_hamPaths_eq_toNat_countHamPaths]; decide +kernel)
example : ∃ steps ≤ decideTimeFactor * ((1 ^ 3 + 1) * 2 ^ 1),
    Executes 7 decideProgram (.init oneLoopInst.encode) 1 steps ∧
      Cslib.WordRAM.run 7 decideProgram (decideTimeFactor * ((1 ^ 3 + 1) * 2 ^ 1))
          (.init oneLoopInst.encode) = some (1, steps) :=
  executes_decide oneLoopInst 7 (by decide +kernel) (by
    have hne : (hamPaths oneLoopInst.adj).Nonempty :=
      (decideHamPath_eq_true_iff oneLoopInst.adj).1 (by decide +kernel)
    simp [hne])

end CslibFrontierTests.HamiltonianCount
