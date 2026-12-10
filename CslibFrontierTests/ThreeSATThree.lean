/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Logics.Propositional.CNF.Compact.ModelCount
import CslibFrontier.Logics.Propositional.CNF.ThreeCNF
import CslibFrontier.Logics.Propositional.CNF.ThreeCNF.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# 3CNF clause splitting and 3SAT-3 occurrence, counting, and size tests

Concrete tests for `Clause.split3`, `CNF.to3CNF` `fun_prop` synthesis, `toThreeSATThree`
occurrence splitting, exact `#3SAT-3` model counts, and size bounds on huge binary labels.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ThreeSATThree

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### 3CNF clause splitting and polynomial-time synthesis -/

example :
    Clause.split3 (fun j => Sum.inr (0, j)) 0
        ([(Sum.inl 0, true), (Sum.inl 1, true), (Sum.inl 2, false), (Sum.inl 3, true),
          (Sum.inl 4, true)] : Clause (ℕ ⊕ (ℕ × ℕ))) =
      [[(Sum.inl 0, true), (Sum.inl 1, true), (Sum.inr (0, 0), true)],
        [(Sum.inr (0, 0), false), (Sum.inl 2, false), (Sum.inr (0, 1), true)],
        [(Sum.inr (0, 1), false), (Sum.inl 3, true), (Sum.inl 4, true)]] ∧
    Clause.split3 (fun j => Sum.inr (0, j)) 0
        ([(Sum.inl 0, true), (Sum.inl 1, false)] : Clause (ℕ ⊕ (ℕ × ℕ))) =
      [[(Sum.inl 0, true), (Sum.inl 1, false)]] ∧
    CNF.to3CNF ([] : CNF ℕ) = [] ∧
    CNF.to3CNF ([[]] : CNF ℕ) = [[]] ∧
    Clause.split3 (fun i : ℕ => i + 100) 7 [(0, true), (1, false), (2, true), (3, false)] =
      [[(0, true), (1, false), (107, true)], [(107, false), (2, true), (3, false)]] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example (empty : Empty ↪ List Bool) :
    ComputableInPolyTime (CNF.to3CNF (V := ℕ))
      (encList (encList (encProd encNat encBool)))
      (encList (encList (encProd (encSum encNat (encProd encUnary encUnary)) encBool))) ∧
    ComputableInPolyTime (CNF.to3CNF (V := Empty))
      (encList (encList (encProd empty encBool)))
      (encList (encList (encProd (encSum empty (encProd encUnary encUnary)) encBool))) :=
  ⟨by fun_prop, by fun_prop⟩

section Captured

variable {W Input : Type} (input : Input ↪ List Bool) (enc : W ↪ List Bool)
  (fresh : Input → ℕ → W) (index : Input → ℕ) (clause : Input → Clause W)
  (hclause : ComputableInPolyTime clause input (encList (encProd enc encBool)))
  (hindex : ComputableInPolyTime index input encUnary)
  (hfresh : ComputableInPolyTime (fun p : Input × ℕ => fresh p.1 p.2)
    (encProd input encUnary) enc)

example : ComputableInPolyTime
    (fun x => Clause.split3 (fresh x) (index x) (clause x))
    input (encList (encList (encProd enc encBool))) := by
  fail_if_success (clear hclause; fun_prop)
  fail_if_success (clear hindex; fun_prop)
  fail_if_success (clear hfresh; fun_prop)
  fun_prop

end Captured

example {V Input : Type} (enc : V ↪ List Bool) (input : Input ↪ List Bool)
    (formula : Input → CNF V)
    (hformula : ComputableInPolyTime formula input (encList (encList (encProd enc encBool)))) :
    ComputableInPolyTime (fun x => let φ := formula x; φ.to3CNF)
      input (encList (encList (encProd (encSum enc (encProd encUnary encUnary)) encBool))) := by
  fail_if_success (clear hformula; fun_prop)
  fun_prop

/-! ### 3SAT-3 occurrence splitting, exact model counting, and size bounds -/

private def repeated : CNF ℕ := [[(0, true), (0, true), (0, true)], [(0, true)]]

example :
    repeated.vars.count 0 = 4 ∧
    repeated.toThreeOccurrence.length = 6 ∧
    repeated.toThreeOccurrence.vars.length = 12 ∧
    repeated.toThreeOccurrence.numVars = 4 ∧
    repeated ∉ ThreeSATThree ∧
    toThreeSATThree repeated ∈ ThreeSATThree ∧
    (toThreeSATThree []).Satisfiable ∧
    ¬ (toThreeSATThree [[]]).Satisfiable ∧
    toThreeSATThree [[(7, true), (7, true), (7, true), (7, true)]] = [[]] ∧
    toThreeSATThree [[(0, true)], [(0, false)]] ∉ ThreeSATThree ∧
    toThreeSATThree [[(2 ^ 100, true)]] ∈ ThreeSATThree ∧
    (CNF.implicationCycle [0, 1, 2]).eval (fun v => v == 1) = false ∧
    (CNF.implicationCycle [0, 1, 2]).eval (fun _ => false) = true ∧
    (CNF.implicationCycle [0]).vars.count 0 = 2 ∧
    (CNF.implicationCycle ([] : List ℕ)).eval (fun _ => true) = true := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_,
    ⟨fun _ => false, rfl⟩, ?_, by decide, ?_, ?_, by decide, by decide, by decide, rfl⟩
  · intro h
    have := h.2.1 0
    change 4 ≤ 3 at this
    omega
  · rw [mem_ThreeSATThree_toThreeSATThree_iff]
    refine ⟨?_, ⟨fun _ => true, by decide⟩⟩
    intro c hc
    simp only [repeated, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  · intro h
    have := (CNF.satisfiable_relabel ThreeSATThree.numberCopy_injective _).1 h
    have := (CNF.satisfiable_toThreeOccurrence ([[]] : CNF ℕ)).1 this
    simp [CNF.Satisfiable] at this
  · rw [mem_ThreeSATThree_toThreeSATThree_iff]
    rintro ⟨_, σ, hσ⟩
    cases hv : σ 0 <;> simp [CNF.eval, Clause.eval, Literal.eval, hv] at hσ
  · rw [mem_ThreeSATThree_toThreeSATThree_iff]
    exact ⟨by simp, ⟨fun _ => true, by simp [Literal.eval]⟩⟩

example :
    (toThreeSATThree []).modelCount = 1 ∧
    (toThreeSATThree [[]]).modelCount = 0 ∧
    (toThreeSATThree [[(0, true), (1, true)], [(0, true), (1, true)]]).modelCount = 3 ∧
    (CNF.toThreeOccurrence [[(0, true), (0, false), (0, true), (0, false)]]).modelCount = 2 ∧
    (toThreeSATThree [[(0, true), (0, false), (0, true), (0, false)]]).modelCount = 0 ∧
    SharpThreeSAT [[(0, true), (0, false), (0, true), (0, false)]] = 0 ∧
    SharpThreeSAT repeated = 1 ∧
    SharpThreeSATThree repeated = 0 ∧
    SharpThreeSATThree (toThreeSATThree repeated) = 1 ∧
    CNF.modelCount (CNF.relabel (fun _ => 0) ([[(0, true), (1, true)]] : CNF ℕ)) = 1 ∧
    CNF.compact ([[(1000000, true), (1000000, true), (7, true)]] : CNF ℕ) =
      [[(0, true), (0, true), (2, true)]] ∧
    CNF.modelCount (CNF.compact ([[(1000000, true), (1000000, true), (7, true)]] : CNF ℕ)) = 3 :=
  ⟨by rw [modelCount_toThreeSATThree _ (by simp)]; decide,
   by rw [modelCount_toThreeSATThree _ (by simp)]; decide,
   by rw [modelCount_toThreeSATThree _ (by simp)]; decide,
   by rw [CNF.modelCount_toThreeOccurrence]; decide,
   by decide, by decide, by decide, by decide,
   by rw [sharpThreeSATThree_toThreeSATThree]; decide,
   by decide, by decide, by rw [CNF.modelCount_compact]; decide⟩

private def hugeUnit : CNF ℕ := [[(2 ^ 128, true)]]
private def invalidWidth : CNF ℕ :=
  [[(2 ^ 128, true), (0, false), (2 ^ 128, true), (1, false)]]

example :
    (toThreeSATThree []).numVars + (toThreeSATThree []).length +
      (toThreeSATThree []).vars.length + 1 = 1 ∧
    (toThreeSATThree [[]]).numVars + (toThreeSATThree [[]]).length +
      (toThreeSATThree [[]]).vars.length + 1 = 2 ∧
    (toThreeSATThree hugeUnit).numVars = 1 ∧
    (toThreeSATThree hugeUnit).numVars + (toThreeSATThree hugeUnit).length +
      (toThreeSATThree hugeUnit).vars.length + 1 = 7 ∧
    (toThreeSATThree hugeUnit).vars.count (ThreeSATThree.numberCopy (2 ^ 128, 0, 0)) = 3 ∧
    toThreeSATThree invalidWidth = [[]] ∧
    (toThreeSATThree invalidWidth).numVars + (toThreeSATThree invalidWidth).length +
      (toThreeSATThree invalidWidth).vars.length + 1 = 2 := by
  decide +kernel

end CslibFrontierTests.ThreeSATThree
