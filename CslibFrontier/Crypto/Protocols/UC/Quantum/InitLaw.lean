/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Machine
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.CouplingInequality

/-!
# Two machines that differ only in their initial law

A closed machine runs a program by sampling its initial state and running the program against the
hosted machine from it (`QMachine.run_eq_bind`). So two machines `{ M with init := init₁ }` and
`{ M with init := init₂ }`, with the same activations, put probabilities on every event that differ
by at most the statistical distance of the two initial laws (`QMachine.closeTo_run_withInit`,
`QMachine.abs_sub_run_withInit_le_of_closeTo`). If both initial laws are images of one law `μ` by
two maps `f₁` and `f₂`, that distance is at most the probability that the maps differ
(`Cslib.Probability.PMF.closeTo_map_map`, used in `QMachine.abs_sub_run_withInit_map_le`).

## Main results

* `QMachine.closeTo_run_withInit`: the runs are as close as the initial laws.
* `QMachine.abs_sub_run_withInit_le_of_closeTo`: the same, on the real probability of an event.
* `QMachine.abs_sub_run_withInit_map_le`: initial laws `μ.map f₁` and `μ.map f₂` give runs within
  the probability that `f₁` and `f₂` differ.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open Cslib.Probability (CloseTo)
open scoped ENNReal

variable {O : Type} {ιE : Type} {LE : ιE → Type} {E : ιE → Type} {WZ : Type} [Wires WZ] [Wires O]
  {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

namespace QMachine

/-- The machines `{ M with init := init₁ }` and `{ M with init := init₂ }` run every program, from
every state of its wires, as close as their initial laws. -/
theorem closeTo_run_withInit
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) (init₁ init₂ : ProbComp M.State)
    {ε : ℝ≥0∞} (h : CloseTo init₁.eval init₂.eval ε) (Z : ProbOracleComp (QPorts WZ LE E) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    CloseTo (({ M with init := init₁ } :
        QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E).run Z ρ)
      (({ M with init := init₂ } :
        QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E).run Z ρ) ε := by
  rw [QMachine.run_eq_bind, QMachine.run_eq_bind]
  exact h.bind_left _

/-- **On events**: with initial laws within a real `ε ≥ 0`, the probabilities of every event
differ by at most `ε`. -/
theorem abs_sub_run_withInit_le_of_closeTo
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) (init₁ init₂ : ProbComp M.State)
    {ε : ℝ} (hε : 0 ≤ ε) (h : CloseTo init₁.eval init₂.eval (ENNReal.ofReal ε))
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (S : Set α) :
    |((({ M with init := init₁ } :
        QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E).run Z ρ).toOuterMeasure
          S).toReal -
      ((({ M with init := init₂ } :
        QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E).run Z ρ).toOuterMeasure
          S).toReal| ≤ ε :=
  (closeTo_run_withInit M init₁ init₂ h Z ρ).abs_toReal_sub_le hε S

/-- **For two images of one law**: if `init₁.eval = μ.map f₁` and `init₂.eval = μ.map f₂`, the
probabilities of every event differ by at most the probability under `μ` that `f₁` and `f₂`
differ. -/
theorem abs_sub_run_withInit_map_le
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) {Ξ : Type} (μ : PMF Ξ)
    (f₁ f₂ : Ξ → M.State) (init₁ init₂ : ProbComp M.State) (h₁ : init₁.eval = μ.map f₁)
    (h₂ : init₂.eval = μ.map f₂) (Z : ProbOracleComp (QPorts WZ LE E) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |((({ M with init := init₁ } :
        QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E).run Z ρ).toOuterMeasure
          S).toReal -
      ((({ M with init := init₂ } :
        QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E).run Z ρ).toOuterMeasure
          S).toReal| ≤ (μ.toOuterMeasure {x | f₁ x ≠ f₂ x}).toReal := by
  have hne : μ.toOuterMeasure {x | f₁ x ≠ f₂ x} ≠ ⊤ :=
    Cslib.Probability.PMF.toOuterMeasure_ne_top μ _
  refine abs_sub_run_withInit_le_of_closeTo M init₁ init₂ ENNReal.toReal_nonneg ?_ Z ρ S
  rw [h₁, h₂, ENNReal.ofReal_toReal hne]
  exact Cslib.Probability.PMF.closeTo_map_map μ f₁ f₂

end QMachine

end Cslib.Crypto.Protocols.UC.Quantum
