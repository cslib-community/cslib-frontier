/-
Copyright (c) 2026 Samuel Schlesinger, András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, András Z. Salamon
-/

import CslibFrontier.Computability.Complexity.Classes.SharpP.Combinators
import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
import CslibFrontier.Logics.Propositional.ClauseSet.Satisfiable

/-! Concrete verifier combinator, `ExactThreeSAT` padding, and `ClauseSet.Satisfiable` tests. -/

namespace CslibFrontierTests.ClassClosure

open Cslib Cslib.Complexity Cslib.Logic.PL

/-! ### Verifier combinators -/

/-- Reading the first bit and ignoring two more: `1 * 2 ^ 2` accepted strings of length `3`. -/
example : acceptCount (andVerifier (fun _ : Unit => 1) (fun x => x.2.headD false) fun _ => true)
    () (1 + 2) = 4 := by
  rw [acceptCount_andVerifier_true]
  decide

/-- Two strings of length `2` start with `true`, one is all `false`: three choices in total. -/
example : acceptCount (selectVerifier (allFalseVerifier : Unit × List Bool → Bool)
    fun x => x.2.headD false) () (2 + 1) = 3 := by
  rw [acceptCount_selectVerifier, acceptCount_allFalseVerifier]
  decide

/-- With no bits, a verifier accepts the empty string or nothing. -/
example : acceptCount (fun x : Unit × List Bool => x.2.isEmpty) () 0 = 1 := by
  rw [acceptCount_zero]
  rfl

/-- Reading two bits and accepting when either is `true`: only `false, false` is rejected, so
three of the four strings are accepted. -/
example : acceptCount (orVerifier (fun _ : Unit => 1) (fun x => x.2.headD false)
    fun x => x.2.headD false) () (1 + 1) = 3 := by
  have h := acceptCount_orVerifier (fun _ : Unit => 1) (fun x => x.2.headD false)
    (fun x => x.2.headD false) () 1
  have h₁ : acceptCount (fun x : Unit × List Bool => !x.2.headD false) () 1 = 1 := by decide
  rw [h₁] at h
  omega

/-! ### Exact 3SAT -/

example : ExactThreeSAT.padClause [(0, true)] = [(0, true), (0, true), (0, true)] := by decide

example : ExactThreeSAT.padClause [(0, true), (1, false)] = [(0, true), (1, false), (0, true)] := by
  decide

/-- A satisfiable formula with one clause of three literals, one of them repeated. -/
example : [[(0, true), (1, false), (0, true)]] ∈ ExactThreeSAT :=
  ⟨by decide, fun _ => true, by decide⟩

example : toExactThreeSAT [[(0, true)], [(1, false), (2, true)]] =
    [[(0, true), (0, true), (0, true)], [(1, false), (2, true), (1, false)]] := by
  decide

/-- The formula `x₀ ∧ ¬x₀` has no clause wider than three, so its padding is unsatisfiable too. -/
example : toExactThreeSAT [[(0, true)], [(0, false)]] ∉ ExactThreeSAT := by
  rw [mem_ExactThreeSAT_toExactThreeSAT_iff]
  rintro ⟨-, σ, h⟩
  cases hσ : σ 0 <;> simp [hσ] at h

end CslibFrontierTests.ClassClosure

namespace CslibFrontierTests.ClauseSetSatisfiable

open Cslib.Logic.PL

/-- `(x₀ ∨ x₁) ∧ ¬x₀`, satisfied only by `x₀ = false`, `x₁ = true`. -/
private def ψ : ClauseSet (Fin 2) := {{(0, true), (1, true)}, {(0, false)}}

/-- `x₀ ∧ ¬x₀`. -/
private def φ : ClauseSet (Fin 2) := {{(0, true)}, {(0, false)}}

example : ψ.Satisfiable := by decide

example : ¬φ.Satisfiable := by decide

-- The satisfying assignment, and a non-satisfying one.
example : ψ.Sat (fun i => i == 1) ∧ ¬ψ.Sat fun _ => true := by decide

-- Adding the clause `¬x₁` leaves no satisfying assignment.
example : ¬(ψ ∪ {{(1, false)}}).Satisfiable := by decide

-- `sat_insert_iff` splits off the inserted clause: the only satisfying assignment of `ψ` falsifies
-- `¬x₁`.
example : ¬(insert {(1, false)} ψ).Sat fun i => i == 1 := by
  simp only [ClauseSet.sat_insert_iff, not_and]
  decide

-- An injective relabelling preserves satisfiability, by the lemma and by evaluation.
example : (ψ.relabel (Fin.succ : Fin 2 → Fin 3)).Satisfiable :=
  (ClauseSet.satisfiable_relabel (Fin.succ_injective 2) ψ).mpr (by decide)

example : (ψ.relabel (Fin.succ : Fin 2 → Fin 3)).Satisfiable := by decide

-- Identifying `x₀` and `x₁` turns `ψ` into `y ∧ ¬y`: injectivity is needed.
example : ¬(ψ.relabel fun _ : Fin 2 => (0 : Fin 1)).Satisfiable := by decide

-- The assignment `σ` satisfies the relabelled set exactly when `σ ∘ f` satisfies `ψ`.
example : (ψ.relabel (Fin.succ : Fin 2 → Fin 3)).Sat fun i => i != 1 :=
  (ClauseSet.sat_relabel_iff _ ψ _).mpr (by decide)

example : ψ.toCNF.Satisfiable := (ClauseSet.satisfiable_toCNF_iff ψ).mpr (by decide)

example : ¬φ.toCNF.Satisfiable := by
  rw [ClauseSet.satisfiable_toCNF_iff]
  decide

-- A formula listing the clauses of `φ` is unsatisfiable, and so is its clause set again.
example : ¬φ.toCNF.toClauseSet.Satisfiable := by
  rw [CNF.satisfiable_toClauseSet_iff, ClauseSet.satisfiable_toCNF_iff]
  decide

end CslibFrontierTests.ClauseSetSatisfiable
