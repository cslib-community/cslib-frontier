/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Oracle.SelfReduction
import CslibFrontier.Computability.Complexity.Classes.Oracle.WitnessBit
import CslibFrontier.Computability.Complexity.Classes.PH.Closure
import CslibFrontier.Computability.Complexity.Classes.PP.Time
import CslibFrontier.Computability.Complexity.Classes.PP.TruthTable
import CslibFrontier.Computability.Probabilistic.PPT.Clock
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Oracle complexity, PH splitter, PP strictness, and PP truth-table tests

Concrete witnesses for SAT oracle self-reduction and witness bits, PH alternating-block
splitting, strict-majority boundary behavior in `PPTIME`, and `PP` truth-table reductions with
Newman's rational approximant.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OracleComplexity

open Cslib Cslib.Complexity Cslib.Complexity.SAT Cslib.Logic.PL Cslib.Probability
open Turing Turing.MultiTapeTM
open scoped ENNReal

/-! ### SAT oracle self-reduction and witness bits -/

private def satFormula : CNF ℕ := [[(0, true)], [(1, false), (0, true)]]

example : satFormula.vars = [0, 1, 0] ∧
    (searchStep (fun _ => true) satFormula)^[satFormula.vars.length] [] =
      [(0, true), (1, true), (0, true)] ∧
    searchQuery satFormula [(0, true)] = satFormula ++ [[(0, true)]] ++ [[(1, true)]] :=
  ⟨rfl, rfl, rfl⟩

open Classical in
example : verifier (satFormula,
    search (fun ψ => decide (encCNF ψ ∈ encCNF '' SAT)) satFormula) = true := by
  refine (verifier_search_image satFormula).mpr ⟨fun _ => true, ?_⟩
  decide

private def unitFormula : CNF ℕ := [[(0, true)], [(1, false)]]

example : witnessBit (unitFormula, 0) = true ∧ witnessBit (unitFormula, 1) = false := by
  have hsat : unitFormula ∈ SAT := ⟨fun v => decide (v = 0), by decide⟩
  simpa [unitFormula, CNF.eval, Clause.eval, Literal.eval] using eval_witnessBit hsat

/-! ### PH alternating-block splitting -/

example :
    splitAlternatingBlocks [(1, 2), (0, 1), (2, 0)]
      [true, false, true, false, false, true] =
      ([true, false, true], [false, true, false]) ∧
    splitAlternatingBlocks [(0, 0), (0, 0)] [true] = ([], []) := by
  decide

example :
    Alternation true [2]
      (fun w => (splitAlternatingBlocks [(1, 1)] w).1 = [true] ∧
        (splitAlternatingBlocks [(1, 1)] w).2 = [false]) :=
  (alternation_splitAlternatingBlocks [(1, 1)] true
    (fun u => u = [true]) (fun v => v = [false])).mpr
    ⟨⟨[true], rfl, rfl⟩, ⟨[false], rfl, rfl⟩⟩

/-! ### PP strict-majority boundary -/

-- A halting fair-coin machine with acceptance probability `1 / 2` decides `∅`, not `Set.univ`.
example : ∃ (k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State)
    (t : List Bool → ℕ), machine.DecidesByMajorityInTime encBits ∅ t ∧
      ¬ machine.DecidesByMajorityInTime encBits Set.univ t := by
  have hcoin : IsPPTOn encBits encBool (fun _ => ProbComp.uniform Bool) := by fun_prop
  obtain ⟨k, State, hfinite, machine, c, d, heval, hhalt⟩ := hcoin.exists_halting_machine
  have hhalf (w : List Bool) :
      ProbComp.eval (machine.runClosed (c * ((encBits w).length + 1) ^ d) (encBits w)) [true] =
        1 / 2 := by
    rw [← heval w]
    simp [PMF.map_apply, encBool_apply]
  refine ⟨k, State, hfinite, machine, fun w => c * ((encBits w).length + 1) ^ d,
    fun w => ⟨hhalt w, ?_⟩, fun h => ?_⟩
  · rw [hhalf]
    simp
  · have := ((h []).2.mp (Set.mem_univ _))
    rw [hhalf] at this
    exact lt_irrefl _ this

/-! ### PP truth-table reduction and Newman polynomial -/

private def headTrue : Set (List Bool) := {w | w.getD 0 false = true}
private def ttCount (w : List Bool) : ℕ := w.length
private def ttQuery (x : List Bool × ℕ) : List Bool := x.1.drop x.2
private def ttCombine (x : List Bool × List Bool) : Bool :=
  x.2.getD 0 false ^^ x.2.getD 1 false

private def ttLanguage : Set (List Bool) :=
  {w | ttCombine (w, truthTableAnswers (ttQuery ⁻¹' headTrue) ttCount w) = true}

example : [true, false] ∈ ttLanguage ∧ [true, true] ∉ ttLanguage := by
  simp [ttLanguage, truthTableAnswers, ttCount, ttQuery, headTrue, ttCombine]

example : PolyTimeTruthTableReducible encBits encBits ttLanguage headTrue :=
  ⟨ttCount, ttQuery, ttCombine,
    ⟨by unfold ttCount; fun_prop, by unfold ttQuery; fun_prop, by unfold ttCombine; fun_prop⟩,
    fun _ => Iff.rfl⟩

example : newmanPoly 1 2 = 12 ∧ 2 * |newmanPoly 1 (-2)| ≤ 12 := by
  have hval : newmanPoly 1 2 = 12 := by decide
  exact ⟨hval, hval ▸ two_mul_abs_newmanPoly_neg_le (by omega) (by omega)⟩

end CslibFrontierTests.OracleComplexity
