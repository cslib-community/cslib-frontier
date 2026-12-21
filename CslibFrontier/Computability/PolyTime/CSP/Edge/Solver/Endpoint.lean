/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.CSP.Edge.Solver.Program
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.PolyTime.CSP.Edge.Solver.Agreement
import CslibFrontier.Computability.PolyTime.CSP.Edge.Solver.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Foundations.Data.List.EraseDups
import CslibFrontier.Tactic.OptionMatch

/-!
# Complete explicit-table even edge-CSP native P endpoint

For every raw `CSP Table ℕ`, the native decision routine accepts exactly the satisfiable actual
edge instances with canonical nonempty even delta-matroid local relations. Model membership is
checked internally by explicit stored-row pairs and coordinates. The runtime certificate has no
input-validity hypothesis and uses the complete framed `encCSP encTable encNat` input, with
binary arities/names, actual stored rows and every frame. The optimizer returns an actual
minimum-defect occurrence labeling; the solver returns a satisfying occurrence buffer.

This is the explicit-table edge layer of Theorem 21 of [KazdaKolmogorovRolinek2018],
arXiv:1602.03124v6, printed p. 8, implemented by Algorithm 1, Theorem 24 (printed p. 11),
Section 5.3 and Lemmas 31, 34–35, 37, 40–45. Constraint scopes are positional lists without
repetitions, each actual name occurs twice in distinct constraints, and duplicate constraints
and rows are retained. Empty and true nullary instances are included; false/empty relations
and malformed raw inputs are rejected by the decision problem's model guard. This is a
guarded total decision problem rather than a promise endpoint. The Lean representation,
framed-bit accounting and list-funded native compiler bookkeeping are original.

The planar reductions, hardness and dichotomy conclusions are separate endpoints.
-/

public section

namespace Cslib.Complexity.CSP.EdgeSolver

open Cslib.Logic.PL Cslib.Logic.PL.CSP Turing.MultiTapeTM
open scoped Cslib.Complexity.CSP.EdgeAugmenting

namespace Program

private theorem iterate_stopped (F : CSP Table ℕ) (bits : List Bool) (n : ℕ) :
    (optimizeStep F)^[n] ⟨bits, true⟩ = ⟨bits, true⟩ :=
  Function.iterate_fixed rfl n

/-- The finite outer loop has exactly the mathematical solver's output at every round count.
The stopped bit only avoids repeated fresh searches after an exhausted optimum. -/
theorem iterate_eq (F : CSP Table ℕ) (f : OccurrenceLabeling F Bool)
    (hF : EdgeInstance F) (hf : ValidLabeling Table.sem f)
    (hM : EdgeInstance.EvenConstraints Table.sem F) (rounds : ℕ) :
    ((optimizeStep F)^[rounds] ⟨buffer f, false⟩).labels =
      buffer (Solver.optimizeAux F rounds f) := by
  induction rounds generalizing f with
  | zero => rfl
  | succ rounds ih =>
    rw [Function.iterate_succ_apply]
    have hi := Solver.improve_spec (F.contractionMeasure + 1) F f (by omega) hF hf hM
    cases he : Solver.improve (F.contractionMeasure + 1) F f with
    | none =>
      simp only [optimizeStep, Bool.false_eq_true, ↓reduceIte,
        improve_eq_source F f hF hf hM, he, Option.map_none, iterate_stopped,
        Solver.optimizeAux]
    | some g =>
      rw [he] at hi
      simp only [optimizeStep, Bool.false_eq_true, ↓reduceIte,
        improve_eq_source F f hF hf hM, he, Option.map_some, Solver.optimizeAux]
      exact ih g hi.1

/-- Exact agreement of the guarded finite optimizer with the proved mathematical optimizer.
This equation holds on all raw explicit-table inputs; the model guard is inside both sides. -/
theorem optimize_eq (F : CSP Table ℕ) : optimize F = EdgeSolver.optimize F := by
  by_cases hm : checkModel F = true
  · have hmodel := checkModel_sound F hm
    simp only [optimize, EdgeSolver.optimize, hm, ↓reduceIte]
    rw [iterate_eq F (initial F) hmodel.1 (initial_valid F hm) hmodel.2]
    simp only [List.length_eraseDups, numVars, Solver.optimize, buffer]
  · simp [optimize, EdgeSolver.optimize, hm]

/-- The native-search stack returns an actual minimum-defect finite occurrence buffer. -/
theorem optimize_spec (F : CSP Table ℕ) (h : checkModel F = true) :
    ∃ bits, optimize F = some bits ∧ bits.length = (incidenceList F).length ∧
      IsOptimalLabeling Table.sem (EdgeAugmenting.labeling F bits) := by
  obtain ⟨bits, hb, ho⟩ := EdgeSolver.optimize_spec F h
  exact ⟨bits, (optimize_eq F).trans hb, EdgeSolver.optimize_width F hb, ho⟩

/-- Exact decision agreement on every raw input, including false or malformed nullaries. -/
theorem decideSAT_eq (F : CSP Table ℕ) : decideSAT F = EdgeSolver.decideSAT F := by
  unfold decideSAT EdgeSolver.decideSAT EdgeSolver.solve
  rw [optimize_eq]
  cases EdgeSolver.optimize F with
  | none => rfl
  | some bits =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.any_some]
    cases F.vars.any (EdgeAugmenting.inconsistent F bits) <;> rfl

/-- Complete guarded SAT correctness in the actual edge model. Every model check and every
optimization step is executed internally; there is no validity premise on this endpoint. -/
theorem decideSAT_eq_true (F : CSP Table ℕ) : decideSAT F = true ↔
    EdgeInstance F ∧ EdgeInstance.EvenConstraints Table.sem F ∧ F.Satisfiable Table.sem := by
  rw [decideSAT_eq, EdgeSolver.decideSAT_eq_true, checkModel_eq_true, and_assoc]

end Program

/-- The ordinary guarded decision problem on complete raw explicit-table CSP inputs. -/
@[expose] def evenEdgeSAT : Set (CSP Table ℕ) :=
  {F | EdgeInstance F ∧ EdgeInstance.EvenConstraints Table.sem F ∧ F.Satisfiable Table.sem}

/-- The actual semantic optimizer is implemented by the certified native finite stack. -/
@[scoped fun_prop] theorem computableInPolyTime_optimize : ComputableInPolyTime optimize
    (encCSP encTable encNat) (encSilentOption (encList encBool)) :=
  Program.computableInPolyTime_optimize.of_enc_eq fun F => by rw [Program.optimize_eq]

/-- The actual solver, including every model and consistency guard, is ordinary native
polynomial-time on every complete raw framed input. -/
@[scoped fun_prop] theorem computableInPolyTime_solve : ComputableInPolyTime solve
    (encCSP encTable encNat) (encSilentOption (encList encBool)) := by
  unfold solve
  option_match_to_elim
  fun_prop

/-- The actual semantic decision routine is ordinary native polynomial-time on all raw input. -/
@[scoped fun_prop] theorem computableInPolyTime_decideSAT : ComputableInPolyTime decideSAT
    (encCSP encTable encNat) encBool :=
  computableInPolyTime_solve.optionIsSome

/-- Every returned solver buffer is an actual valid optimal zero-defect labeling, of exact
original occurrence width. The successful call supplies every model and consistency check. -/
theorem solve_spec (F : CSP Table ℕ) {bits : List Bool} (h : solve F = some bits) :
    checkModel F = true ∧ bits.length = (incidenceList F).length ∧
      IsOptimalLabeling Table.sem (EdgeAugmenting.labeling F bits) ∧
        (defects (EdgeAugmenting.labeling F bits)).card = 0 := by
  unfold solve at h
  cases ho : optimize F with
  | none =>
    simp only [ho, Option.bind_eq_bind, Option.bind_none] at h
    contradiction
  | some out =>
    simp only [ho, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    next => contradiction
    next hc =>
      cases Option.some.inj h
      have hs := optimize_result_spec F ho
      exact ⟨hs.1, hs.2.1, hs.2.2,
        (no_inconsistent_iff F bits).mp (Bool.eq_false_iff.mpr hc)⟩

/-- SAT iff the total native full-model decision routine accepts, on every raw input. -/
theorem decideSAT_eq_true_full (F : CSP Table ℕ) : decideSAT F = true ↔ F ∈ evenEdgeSAT := by
  rw [← Program.decideSAT_eq, Program.decideSAT_eq_true]
  rfl

/-- Ordinary native polynomial-time decidability of the actual complete guarded edge problem.
No model, comparison labeling, optimizer, lifter, rank or runtime certificate is input. -/
theorem evenEdgeSAT_mem_P : evenEdgeSAT ∈ P (encCSP encTable encNat) :=
  ⟨Program.decideSAT, Program.computableInPolyTime_decideSAT,
    fun F => (Program.decideSAT_eq_true F).symm⟩

end Cslib.Complexity.CSP.EdgeSolver
