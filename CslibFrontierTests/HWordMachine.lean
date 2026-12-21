/-
Copyright (c) 2026 Xuyang Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuyang Peng
-/

import CslibFrontier.Computability.Complexity.Problems.NCL.HWord.Problem
import CslibFrontier.Computability.Complexity.Problems.NCL.HWord.RewriteEquivalence
import CslibFrontier.Computability.Complexity.Problems.NCL.HWord.RewriteReduction
import CslibFrontier.Computability.Complexity.Problems.NCL.HWord.RewriteTable
import CslibFrontier.Computability.Complexity.Problems.NCL.HWord.TM0Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A two-cell computation, its symmetric rewriting path, and an incorrect write target. -/

namespace CslibFrontierTests.HWordMachine

open Turing.TM0Window Cslib.Complexity.NCL.TM0Window StateTransition

private def machine : Turing.TM0.Machine Bool (Fin 3) := fun q _ =>
  if q = 0 then some (1, .move .right)
  else if q = 1 then some (2, .write true) else none

private def initial : Cfg Bool (Fin 3) := ⟨0, false, [], [false]⟩
private def moved : Cfg Bool (Fin 3) := ⟨1, false, [false], []⟩
private def final : Cfg Bool (Fin 3) := ⟨2, true, [false], []⟩

private def moveLeft : Turing.TM0.Machine Bool (Fin 1) :=
  fun _ _ => some (0, .move .left)

-- The finite window stops at its boundary even when the native instruction requests a move.
example : step moveLeft (⟨0, false, [], []⟩ : Cfg Bool (Fin 1)) = none := rfl

example : moveLeft 0 false = some (0, .move .left) := rfl

example : Reaches (step machine) initial final := by
  have h : Reaches (step machine) initial moved := .single (by rfl)
  exact h.tail (by rfl)

example : Relation.ReflTransGen (Cslib.PostCorrespondence.Rewrites (Rules.SymmetricRule machine))
    (Rules.word (.stable initial)) (Rules.word (.stable final)) := by
  apply (Rules.symmetric_reaches_halted_iff machine initial final (by decide +kernel)).mpr
  have h : Reaches (step machine) initial moved := .single (by rfl)
  exact h.tail (by rfl)

example : ¬Cslib.PostCorrespondence.Rewrites (Rules.Rule machine) (Rules.word (.stable moved))
    (Rules.word (.stable (⟨2, false, [false], []⟩ : Cfg Bool (Fin 3)))) := by
  rw [Rules.rewrites_word_iff]
  simp [Phases.step, step, machine, moved, Rules.word, Rules.frame]

end CslibFrontierTests.HWordMachine

namespace CslibFrontierTests.HWordReduction

/-! Standard reduction and total-input boundary cases, including an empty source alphabet. -/

open Cslib.Complexity.NCL HWord.RewriteGadget

private def emptyRules : Fin 0 → Rule 0 := Fin.elim0

example : toHWord (r := 0) (HWord.Instance.mk [] []) ∈
    HWord.language (compatibility emptyRules) :=
  (toHWord_mem_iff emptyRules _).mpr .refl

private def singletonRules : Fin 0 → Rule 1 := Fin.elim0

example : toHWord (r := 0) (HWord.Instance.mk [] [0]) ∉
    HWord.language (compatibility singletonRules) := by
  intro h
  have hlen := source_path_length singletonRules ((toHWord_mem_iff singletonRules _).mp h)
  simp at hlen

private def forward : Digraph (Fin 2) := ⟨fun a b => a = 0 ∧ b = 1⟩

private instance : DecidableRel forward.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

example : HWord.Legal forward (id : Fin 2 → Fin 2) := by decide +kernel

-- Reflexive reachability still checks the initial word's directed compatibility.
example : HWord.Instance.mk
    (List.ofFn (fun i : Fin 2 => (1 : Fin 2) - i))
    (List.ofFn (fun i : Fin 2 => (1 : Fin 2) - i)) ∉ HWord.language forward := by
  rw [HWord.language_ofFn]
  rintro ⟨h, _⟩
  exact (by decide +kernel : ¬HWord.Legal forward (fun i : Fin 2 => (1 : Fin 2) - i)) h

end CslibFrontierTests.HWordReduction

/-! Rule directions, an unreachable singleton, and a noncanonical two-coordinate move. -/

open Cslib.Complexity.NCL
open HWord.RewriteGadget Cslib.PostCorrespondence

namespace CslibFrontierTests.RewriteEquivalence

private def rules : Fin 2 → Rule 2 :=
  ![⟨0, 0, 0, 1, Or.inl rfl⟩, ⟨0, 0, 1, 0, Or.inr rfl⟩]

private theorem source_move : Rewrites (RuleSet rules) [0, 0] [1, 0] :=
  ⟨[], (rules 1).domino, [], ⟨1, Or.inl rfl⟩, rfl, rfl⟩

example : HWord.Reachable (compatibility rules) (word ![0, 0]) (word ![1, 0]) :=
  (word_reachable_iff rules (by decide) _ _).mpr (.single source_move)

example : HWord.Reachable (compatibility rules) (word ![1, 0]) (word ![0, 0]) :=
  (word_reachable_iff rules (by decide) _ _).mpr (.single (symm source_move))

private theorem no_singleton_rewrite (a : Fin 2) (t : List (Fin 2)) :
    ¬Rewrites (RuleSet rules) [a] t := by
  rintro ⟨before, domino, after, ⟨i, hd | hd⟩, hs, _⟩
  all_goals
    subst domino
    have h := congrArg List.length hs
    simp only [List.length_cons, List.length_nil, List.length_append, Rule.domino,
      Rule.reverse] at h
    omega

example : ¬HWord.Reachable (compatibility rules)
    (word (fun _ : Fin 1 => (0 : Fin 2))) (word (fun _ : Fin 1 => 1)) := by
  intro h
  have hs := (word_reachable_iff rules (by decide) _ _).mp h
  have he := (Relation.reflTransGen_iff_eq (no_singleton_rewrite 0)).mp hs
  simp [List.ofFn_succ] at he

private noncomputable def marked (a b : Fin 2) : Fin 7 → Fin (Fintype.card (Symbol 2 2)) :=
  code ∘ ![.start, .pair none (some 0), .marker 0, .pair (some a) (some b),
    .marker 1, .pair (some 0) none, .finish]

private theorem marked_legal (a b : Fin 2) : HWord.Legal (compatibility rules) (marked a b) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals
    apply (compatibility_adj rules _ _).mpr
    fin_cases a <;> fin_cases b <;> simp [Compatible, rules]

private theorem marked_step : HWord.Step (compatibility rules) (marked 0 0) (marked 1 1) := by
  refine ⟨marked_legal 0 0, marked_legal 1 1, 3, ?_, ?_⟩
  · intro h
    have he := code.injective h
    simp at he
  · intro j hj
    fin_cases j <;> simp_all [marked]

example : Relation.RelatesWithinSteps (Rewrites (RuleSet rules))
    (List.ofFn (readout rules (marked 0 0) (marked_legal 0 0)))
    (List.ofFn (readout rules (marked 1 1) (marked_legal 1 1))) 2 := by
  apply step_readout rules marked_step
  · simp [marked]
  · simp [marked]

end CslibFrontierTests.RewriteEquivalence

/-! Finite-table compilation, both rule directions, and the standard finite-map PT interface. -/

open Cslib.Complexity.NCL HWord.RewriteGadget Cslib.PostCorrespondence

namespace CslibFrontierTests.RewriteTable

private def rules (d : Domino Bool) : Prop := d = ⟨[false, false], [true, false]⟩

private theorem rules_finite : {d | rules d}.Finite :=
  Set.finite_singleton _

private theorem rules_shape (d : Domino Bool) (hd : rules d) :
    ∃ a b c e, d.top = [a, b] ∧ d.bottom = [c, e] ∧ (a = c ∨ b = e) := by
  cases hd
  exact ⟨false, false, true, false, rfl, rfl, Or.inr rfl⟩

private noncomputable def table : RuleTable rules :=
  RuleTable.ofFinite rules rules_finite rules_shape

example : Relation.ReflTransGen (Rewrites (RuleSet table.entries))
    ([false, false].map (Fintype.equivFin Bool)) ([true, false].map (Fintype.equivFin Bool)) :=
  (table.reachable_iff _ _).mp (.single
    ⟨[], ⟨[false, false], [true, false]⟩, [], Or.inl rfl, rfl, rfl⟩)

example : Relation.ReflTransGen (Rewrites (RuleSet table.entries))
    ([true, false].map (Fintype.equivFin Bool)) ([false, false].map (Fintype.equivFin Bool)) :=
  (table.reachable_iff _ _).mp (.single
    ⟨[], ⟨[true, false], [false, false]⟩, [], Or.inr rfl, rfl, rfl⟩)

open _root_.Turing.MultiTapeTM

example : ComputableInPolyTime (List.map (Fintype.equivFin Bool))
    (encList (encFinite Bool)) (HWord.encWord (Fintype.card Bool)) :=
  (ComputableInPolyTime.of_finite _).map

end CslibFrontierTests.RewriteTable
