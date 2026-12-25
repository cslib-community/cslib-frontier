/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.PostCorrespondence.ContextFree.Ambiguity
public import CslibFrontier.Computability.PostCorrespondence.ContextFree.Universality

/-!
# Context-free grammars of PCP instances: worked examples

The definition of ambiguity is checked on two grammars over one letter: `S → S S | a` is ambiguous,
because `aaa` has a left-branching and a right-branching parse tree, and `S → a S | ε` is not. The
grammars of a solvable and of an unsolvable PCP instance illustrate both directions of the
reductions: the solution of the first one gives a word with two parse trees that is missing from
the universality grammar.
-/

@[expose] public section

namespace CslibFrontierTests.PostCorrespondenceCFG

open _root_.ContextFreeGrammar Cslib.ForMathlib.ContextFreeGrammar
open Cslib.PostCorrespondence Cslib.PostCorrespondence.ContextFree

/-! ### Ambiguous and unambiguous grammars -/

/-- The grammar `S → S S | a`. -/
def doubling : ContextFreeGrammar Unit where
  NT := Unit
  initial := ()
  rules := {⟨(), [.nonterminal (), .nonterminal ()]⟩, ⟨(), [.terminal ()]⟩}

/-- The parse tree of `a`. -/
def one : ParseTree doubling (.nonterminal ()) [()] :=
  .node (rhs := [.terminal ()]) (Finset.mem_insert_of_mem (α := ContextFreeRule Unit Unit)
    (Finset.mem_singleton_self _))
    (.cons (.leaf ()) .nil)

/-- The parse tree `S → S S` with the given subtrees. -/
def branch {u v : List Unit} (t : ParseTree doubling (.nonterminal ()) u)
    (t' : ParseTree doubling (.nonterminal ()) v) :
    ParseTree doubling (.nonterminal ()) (u ++ (v ++ [])) :=
  .node (rhs := [.nonterminal (), .nonterminal ()])
    (Finset.mem_insert_self (α := ContextFreeRule Unit Unit) _ _)
    (.cons t (.cons t' .nil))

/-- The word below the first child of the root. -/
def firstYield {s : Symbol Unit doubling.NT} {w : List Unit} :
    ParseTree doubling s w → List Unit
  | .leaf _ => []
  | .node _ .nil => []
  | .node _ (.cons (u := u) _ _) => u

/-- `S → S S | a` is ambiguous: `aaa` parses as `(aa)a` and as `a(aa)`. -/
theorem isAmbiguous_doubling : IsAmbiguous doubling :=
  ⟨[(), (), ()], branch (branch one one) one, branch one (branch one one),
    fun h => by
      have : [(), ()] = [()] := congrArg firstYield h
      simp at this⟩

/-- The grammar `S → a S | ε`. -/
def rightLinear : ContextFreeGrammar Unit where
  NT := Unit
  initial := ()
  rules := {⟨(), [.terminal (), .nonterminal ()]⟩, ⟨(), []⟩}

/-- `S → a S | ε` is unambiguous: the length of the word determines the parse tree. -/
theorem not_isAmbiguous_rightLinear : ¬IsAmbiguous rightLinear := by
  have hmem : ∀ {rhs}, ⟨(), rhs⟩ ∈ rightLinear.rules →
      rhs = [.terminal (), .nonterminal ()] ∨ rhs = [] := fun h =>
    ((Finset.mem_insert (α := ContextFreeRule Unit Unit)).mp h).imp
      (congrArg ContextFreeRule.output) fun h =>
        congrArg ContextFreeRule.output (Finset.mem_singleton.mp h)
  have hdisj : ∀ {w}, ParseForest rightLinear [.terminal (), .nonterminal ()] w →
      ParseForest rightLinear [] w → False := by
    intro w f f'
    obtain ⟨u, v, h, t, -⟩ := parseForest_exists_eq_cons f
    rw [eq_singleton_of_parseTree t, eq_of_parseForest_map_terminal (v := []) f'] at h
    simp at h
  refine not_isAmbiguous_iff.mpr fun w => ?_
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  refine subsingleton_parseTree (fun rhs rhs' hr hr' ⟨f⟩ ⟨f'⟩ => ?_) fun rhs hr => ?_
  · obtain rfl | rfl := hmem hr <;> obtain rfl | rfl := hmem hr'
    · rfl
    · exact (hdisj f f').elim
    · exact (hdisj f' f).elim
    · rfl
  · obtain rfl | rfl := hmem hr
    · exact subsingleton_parseForest_linear (u := [()]) (v := []) fun x hx =>
        ih x.length (by simp [← hn, hx]) x rfl
    · exact subsingleton_parseForest_map_terminal [] w

/-! ### A solvable instance -/

/-- The dominoes `1 / 11` and `0 1 / 0`. -/
def solvableInstance : List (Domino Bool) :=
  [⟨[true], [true, true]⟩, ⟨[true, false], [false]⟩]

/-- The match `1 10 / 11 0`. -/
theorem solvable_solvableInstance : Solvable solvableInstance :=
  ⟨solvableInstance, by decide, by decide, by decide⟩

/-- The word of the match: the codes `1` and `01` of the indices `0` and `1`, the separator, and the
reversal of `110`. -/
def matchWord : List (Option Bool) :=
  [some true, some false, some true, none, some false, some true, some true]

/-- Both grammars generate the word of the match. -/
theorem matchWord_mem :
    matchWord ∈ (topGrammar solvableInstance).toGrammar.language ∧
      matchWord ∈ (bottomGrammar solvableInstance).toGrammar.language := by
  rw [language_topGrammar, language_bottomGrammar]
  exact ⟨⟨[0, 1], by decide, by decide, by decide⟩, ⟨[0, 1], by decide, by decide, by decide⟩⟩

example : IsAmbiguous (ambiguityGrammar solvableInstance).toGrammar :=
  (isAmbiguous_ambiguityGrammar_iff _).mpr solvable_solvableInstance

example : matchWord ∉ (universalityGrammar solvableInstance).toGrammar.language := by
  rw [language_universalityGrammar]
  exact fun h => h matchWord_mem

/-! ### Instances without a match -/

/-- The domino `11 / 1`. -/
def unsolvableInstance : List (Domino Bool) := [⟨[true, true], [true]⟩]

theorem not_solvable_unsolvableInstance : ¬Solvable unsolvableInstance :=
  not_solvable_of_length_lt (by decide)

example : ¬IsAmbiguous (ambiguityGrammar unsolvableInstance).toGrammar :=
  (isAmbiguous_ambiguityGrammar_iff _).not.mpr not_solvable_unsolvableInstance

example : (universalityGrammar unsolvableInstance).toGrammar.language = ⊤ :=
  (language_universalityGrammar_eq_top_iff _).mpr not_solvable_unsolvableInstance

/-- The instance without dominoes: the universality grammar still generates every word. -/
example : (universalityGrammar []).toGrammar.language = ⊤ :=
  (language_universalityGrammar_eq_top_iff _).mpr (not_solvable_of_length_lt (by simp))

end CslibFrontierTests.PostCorrespondenceCFG
