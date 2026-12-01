/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import CslibFrontier.Foundations.Computability.GrowingGrammar

open Cslib

private def emptyGrammar : GrowingGrammar Bool where
  NT := Unit
  finiteNT := inferInstance
  initial := ()
  rules := [⟨[Symbol.nonterminal ()], []⟩]
  hasNonterminal := by
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact ⟨(), List.mem_cons_self⟩
  initial_notMem := by
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact List.not_mem_nil
  grows := by
    intro d hd hne
    obtain rfl := List.mem_singleton.mp hd
    exact (hne rfl).elim

/-- The rule from the start symbol to the empty word is permitted, hitting the `max 1 0 = 1`
step bound. -/
public theorem gcsl_contains_emptyWordLanguage : ∃ L ∈ GCSL Bool, [] ∈ L := by
  refine ⟨emptyGrammar.language, ⟨emptyGrammar, rfl⟩, ?_⟩
  exact emptyGrammar.mem_language_iff_relatesWithinSteps.mpr
    (Relation.RelatesWithinSteps.single ⟨[], _, [], List.mem_cons_self, rfl, rfl⟩)

private def growGrammar : GrowingGrammar Bool where
  NT := Bool
  finiteNT := inferInstance
  initial := false
  rules := [
    ⟨[Symbol.nonterminal false], [Symbol.nonterminal true]⟩,
    ⟨[Symbol.nonterminal true], [Symbol.nonterminal true, Symbol.terminal true]⟩,
    ⟨[Symbol.nonterminal true, Symbol.terminal true],
      [Symbol.terminal false, Symbol.terminal true, Symbol.terminal true]⟩]
  hasNonterminal := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl)
    · exact ⟨false, List.mem_cons_self⟩
    · exact ⟨true, List.mem_cons_self⟩
    · exact ⟨true, List.mem_cons_self⟩
  initial_notMem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) <;> decide
  grows := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) h
    · exact (h rfl).elim
    · decide
    · decide

/-- A start rewrite followed by two strictly growing non-start rewrites (including a two-symbol
context-sensitive rule) derives a three-letter word. -/
example : [false, true, true] ∈ growGrammar.language := by
  have step1 : growGrammar.Produces [Symbol.nonterminal false] [Symbol.nonterminal true] :=
    ⟨[], _, [], List.mem_cons_self, rfl, rfl⟩
  have step2 : growGrammar.Produces [Symbol.nonterminal true]
      [Symbol.nonterminal true, Symbol.terminal true] :=
    ⟨[], _, [], List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩
  have step3 : growGrammar.Produces [Symbol.nonterminal true, Symbol.terminal true]
      [Symbol.terminal false, Symbol.terminal true, Symbol.terminal true] :=
    ⟨[], _, [], List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, rfl⟩
  have tail2 : Relation.RelatesInSteps growGrammar.Produces [Symbol.nonterminal true]
      [Symbol.terminal false, Symbol.terminal true, Symbol.terminal true] 2 :=
    (Relation.RelatesInSteps.single step2).tail _ _ _ _ step3
  have full3 : Relation.RelatesInSteps growGrammar.Produces [Symbol.nonterminal false]
      [Symbol.terminal false, Symbol.terminal true, Symbol.terminal true] 3 :=
    tail2.head _ _ _ _ step1
  exact growGrammar.mem_language_iff_relatesWithinSteps.mpr ⟨3, le_rfl, full3⟩
