/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PostCorrespondence.ContextFree.Basic
public import CslibFrontier.Foundations.Computability.ContextFreeParseTree
import CslibFrontier.Computability.PostCorrespondence.Undecidable

/-!
# Undecidability of ambiguity for context-free grammars

A context-free grammar is *ambiguous* when some terminal word has two distinct parse trees rooted at
the initial nonterminal (`Cslib.ForMathlib.ContextFreeGrammar.IsAmbiguous`), where parse trees are
those of `ContextFreeGrammar.ParseTree`.

For a PCP instance `P`, the *ambiguity grammar* has the start rules `0 → 1` and `0 → 2`, where `1`
and `2` carry the rules of the top grammar and of the bottom grammar of
`CslibFrontier.Computability.PostCorrespondence.ContextFree.Basic`. Both of these grammars are
unambiguous: the index codes at the front of a word determine every rule of a parse tree. A word has
two parse trees in the ambiguity grammar exactly when it is generated from both `1` and `2`, that
is, when it encodes a solution of `P`. So ambiguity of context-free grammars is undecidable
([Hopcroft2006]).

## Main definitions

* `Cslib.ForMathlib.ContextFreeGrammar.IsAmbiguous`: some word has two distinct parse trees.
* `Cslib.PostCorrespondence.ContextFree.ambiguityGrammar`: the ambiguity grammar.

## Main results

* `Cslib.ForMathlib.ContextFreeGrammar.not_isAmbiguous_iff`: a grammar is unambiguous iff every
  word has at most one parse tree.
* `Cslib.PostCorrespondence.ContextFree.not_isAmbiguous_topGrammar`,
  `Cslib.PostCorrespondence.ContextFree.not_isAmbiguous_bottomGrammar`: the top and the bottom
  grammar are unambiguous.
* `Cslib.PostCorrespondence.ContextFree.isAmbiguous_ambiguityGrammar_iff`: the ambiguity grammar is
  ambiguous iff the PCP instance is solvable.
* `Cslib.PostCorrespondence.ContextFree.solvable_manyOneReducible_isAmbiguous`,
  `Cslib.PostCorrespondence.ContextFree.not_computablePred_isAmbiguous`: PCP many-one reduces to
  ambiguity, which is therefore undecidable.

## References

* [J. E. Hopcroft, R. Motwani, J. D. Ullman, *Introduction to Automata Theory, Languages, and
  Computation*][Hopcroft2006]
-/

@[expose] public section

/-! ### Ambiguous grammars -/

namespace Cslib.ForMathlib.ContextFreeGrammar

open _root_.ContextFreeGrammar

universe u

variable {T : Type u} {g : ContextFreeGrammar T}

/-- A context-free grammar is ambiguous when some terminal word has two distinct parse trees rooted
at the initial nonterminal. -/
def IsAmbiguous (g : ContextFreeGrammar T) : Prop :=
  ∃ (w : List T) (t t' : ParseTree g (.nonterminal g.initial) w), t ≠ t'

/-- A grammar is unambiguous iff every word has at most one parse tree. -/
theorem not_isAmbiguous_iff :
    ¬IsAmbiguous g ↔ ∀ w, Subsingleton (ParseTree g (.nonterminal g.initial) w) := by
  simp only [IsAmbiguous, not_exists, not_not, subsingleton_iff, ne_eq]

/-- The right-hand side of the rule applied at the root of a parse tree, empty for a leaf. -/
def rootRhs {s : Symbol T g.NT} {w : List T} : ParseTree g s w → List (Symbol T g.NT)
  | .leaf _ => []
  | .node (rhs := rhs) _ _ => rhs

/-- A nonterminal has at most one parse tree for `w` if at most one of its right-hand sides has a
parse forest for `w` and that forest is unique. -/
theorem subsingleton_parseTree {A : g.NT} {w : List T}
    (hrule : ∀ rhs rhs', ⟨A, rhs⟩ ∈ g.rules → ⟨A, rhs'⟩ ∈ g.rules →
      Nonempty (ParseForest g rhs w) → Nonempty (ParseForest g rhs' w) → rhs = rhs')
    (hforest : ∀ rhs, ⟨A, rhs⟩ ∈ g.rules → Subsingleton (ParseForest g rhs w)) :
    Subsingleton (ParseTree g (.nonterminal A) w) := by
  refine ⟨fun t t' => ?_⟩
  cases t with
  | node hr c =>
  cases t' with
  | node hr' c' =>
  obtain rfl := hrule _ _ hr hr' ⟨c⟩ ⟨c'⟩
  have := hforest _ hr
  rw [Subsingleton.elim c c']

/-- A parse forest for `s :: α` consists of a parse tree for `s` and a parse forest for `α`. -/
theorem parseForest_exists_eq_cons {s : Symbol T g.NT} {α : List (Symbol T g.NT)} {w : List T}
    (f : ParseForest g (s :: α) w) :
    ∃ (u v : List T) (h : u ++ v = w) (t : ParseTree g s u) (f' : ParseForest g α v),
      f = h ▸ .cons t f' := by
  cases f with
  | cons t f' => exact ⟨_, _, rfl, t, f', rfl⟩

/-- Parse forests for `s :: α` are unique if the word splits uniquely and both parts have unique
parses. -/
theorem subsingleton_parseForest_cons {s : Symbol T g.NT} {α : List (Symbol T g.NT)} {w : List T}
    (hsplit : ∀ u v u' v', u ++ v = w → u' ++ v' = w → Nonempty (ParseTree g s u) →
      Nonempty (ParseTree g s u') → Nonempty (ParseForest g α v) →
      Nonempty (ParseForest g α v') → u = u')
    (hs : ∀ u v, u ++ v = w → Nonempty (ParseForest g α v) → Subsingleton (ParseTree g s u))
    (hα : ∀ u v, u ++ v = w → Nonempty (ParseTree g s u) → Subsingleton (ParseForest g α v)) :
    Subsingleton (ParseForest g (s :: α) w) := by
  refine ⟨fun f f' => ?_⟩
  obtain ⟨u, v, h, t, c, rfl⟩ := parseForest_exists_eq_cons f
  obtain ⟨u', v', h', t', c', rfl⟩ := parseForest_exists_eq_cons f'
  obtain rfl := hsplit u v u' v' h h' ⟨t⟩ ⟨t'⟩ ⟨c⟩ ⟨c'⟩
  obtain rfl := List.append_cancel_left (h.trans h'.symm)
  have := hs u v h ⟨c⟩
  have := hα u v h ⟨t⟩
  rw [Subsingleton.elim t t', Subsingleton.elim c c']

/-- The only word of a parse tree for the terminal `a` is `[a]`. -/
theorem eq_singleton_of_parseTree {a : T} {w : List T} (t : ParseTree g (.terminal a) w) :
    w = [a] := by
  cases t
  rfl

instance subsingleton_parseTree_terminal (a : T) (w : List T) :
    Subsingleton (ParseTree g (.terminal a) w) := by
  refine ⟨fun t t' => ?_⟩
  cases t
  cases t'
  rfl

/-- The only word of a parse forest for the terminals `v` is `v`. -/
theorem eq_of_parseForest_map_terminal {v w : List T}
    (f : ParseForest g (v.map .terminal) w) : w = v :=
  List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj)
    (derives_map_terminal_iff.mp f.derives)

/-- A parse forest for a word of terminals is unique. -/
theorem subsingleton_parseForest_map_terminal (v w : List T) :
    Subsingleton (ParseForest g (v.map .terminal) w) := by
  induction v generalizing w with
  | nil =>
    refine ⟨fun f f' => ?_⟩
    cases f
    cases f'
    rfl
  | cons a v ih =>
    exact subsingleton_parseForest_cons
      (fun _ _ _ _ _ _ ⟨t⟩ ⟨t'⟩ _ _ => (eq_singleton_of_parseTree t).trans
        (eq_singleton_of_parseTree t').symm)
      (fun _ _ _ _ => inferInstance) fun _ v' _ _ => ih v'

/-- Parse forests for `u B v` with terminal words `u`, `v` are unique if the parse trees for `B`
are. -/
theorem subsingleton_parseForest_linear {B : g.NT} {u v w : List T}
    (hB : ∀ x, w = u ++ x ++ v → Subsingleton (ParseTree g (.nonterminal B) x)) :
    Subsingleton (ParseForest g (u.map .terminal ++ .nonterminal B :: v.map .terminal) w) := by
  induction u generalizing w with
  | nil =>
    refine subsingleton_parseForest_cons ?_ ?_ fun _ v' _ _ =>
      subsingleton_parseForest_map_terminal v v'
    · rintro x y x' y' h h' - - ⟨f⟩ ⟨f'⟩
      rw [eq_of_parseForest_map_terminal f] at h
      rw [eq_of_parseForest_map_terminal f'] at h'
      exact List.append_cancel_right (h.trans h'.symm)
    · rintro x y h ⟨f⟩
      exact hB x (by rw [← h, eq_of_parseForest_map_terminal f]; rfl)
  | cons a u ih =>
    refine subsingleton_parseForest_cons
      (fun _ _ _ _ _ _ ⟨t⟩ ⟨t'⟩ _ _ => (eq_singleton_of_parseTree t).trans
        (eq_singleton_of_parseTree t').symm)
      (fun _ _ _ _ => inferInstance) ?_
    rintro x y h ⟨t⟩
    refine ih fun z hz => hB z ?_
    rw [← h, hz, eq_singleton_of_parseTree t]
    rfl

end Cslib.ForMathlib.ContextFreeGrammar

namespace Cslib.PostCorrespondence.ContextFree

open Cslib.Language Cslib.ForMathlib _root_.ContextFreeGrammar
open Cslib.ForMathlib.ContextFreeGrammar

variable {side : Domino Bool → List Bool} {P : List (Domino Bool)}

/-! ### The top and the bottom grammar are unambiguous -/

/-- The rules `nestRules k side P` are determined by the words that they contribute to: two
right-hand sides that derive the same word are equal. -/
private theorem output_eq_of_mem_nestRules {G : ListGrammar (Option Bool)} {k : ℕ}
    (hG : ∀ r, r.input = k → (r ∈ G.rules ↔ r ∈ nestRules k side P)) {w : List (Option Bool)}
    {r r' : ContextFreeRule (Option Bool) ℕ} (hr : r ∈ nestRules k side P)
    (hr' : r' ∈ nestRules k side P) (h : G.toGrammar.Derives r.output (w.map .terminal))
    (h' : G.toGrammar.Derives r'.output (w.map .terminal)) : r = r' := by
  have hne : ∀ {x y z : List (Option Bool)}, Gen G k x → x ++ y ≠ none :: z := by
    intro x y z hx
    obtain ⟨_ | ⟨i, is⟩, his, -, rfl⟩ := (gen_iff_mem_matchLanguage hG).mp hx
    · exact absurd rfl his
    · simpa only [nestWord, List.append_assoc] using indexCode_append_ne_none_cons
  obtain ⟨i, -, rfl | rfl⟩ := mem_nestRules_iff.mp hr <;>
    obtain ⟨j, -, rfl | rfl⟩ := mem_nestRules_iff.mp hr'
  · obtain ⟨x, rfl, -⟩ := derives_linRule.mp h
    obtain ⟨y, hy, -⟩ := derives_linRule.mp h'
    rw [List.append_assoc, List.append_assoc] at hy
    rw [(indexCode_append_inj hy).1]
  · obtain ⟨x, rfl, hx⟩ := derives_linRule.mp h
    have hy := (List.append_assoc _ _ _).symm.trans (derives_termRule.mp h')
    exact absurd (indexCode_append_inj hy).2 (hne hx)
  · obtain ⟨x, rfl, hx⟩ := derives_linRule.mp h'
    have hy := (List.append_assoc _ _ _).symm.trans (derives_termRule.mp h)
    exact absurd (indexCode_append_inj hy).2 (hne hx)
  · rw [(indexCode_append_inj ((derives_termRule.mp h).symm.trans (derives_termRule.mp h'))).1]

/-- In a grammar whose rules for `k` are `nestRules k side P`, every word has at most one parse tree
rooted at `k`. -/
theorem subsingleton_parseTree_of_nestRules {G : ListGrammar (Option Bool)} {k : ℕ}
    (hG : ∀ r, r.input = k → (r ∈ G.rules ↔ r ∈ nestRules k side P)) (w : List (Option Bool)) :
    Subsingleton (ParseTree G.toGrammar (.nonterminal k) w) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  have hmem : ∀ {rhs}, (⟨k, rhs⟩ : ContextFreeRule (Option Bool) ℕ) ∈ G.toGrammar.rules →
      ⟨k, rhs⟩ ∈ nestRules k side P := fun h => (hG _ rfl).mp (mem_rules_toGrammar.mp h)
  refine subsingleton_parseTree (fun rhs rhs' hr hr' ⟨f⟩ ⟨f'⟩ => ?_) fun rhs hr => ?_
  · exact congrArg ContextFreeRule.output
      (output_eq_of_mem_nestRules hG (hmem hr) (hmem hr') f.derives f'.derives)
  · obtain ⟨i, -, h | h⟩ := mem_nestRules_iff.mp (hmem hr) <;>
      obtain rfl := congrArg ContextFreeRule.output h
    · refine subsingleton_parseForest_linear fun x hx => ih x.length ?_ x rfl
      simp [← hn, hx, indexCode]
      omega
    · exact subsingleton_parseForest_map_terminal _ w

/-- The top grammar is unambiguous. -/
theorem not_isAmbiguous_topGrammar (P : List (Domino Bool)) :
    ¬IsAmbiguous (topGrammar P).toGrammar :=
  not_isAmbiguous_iff.mpr (subsingleton_parseTree_of_nestRules fun _ _ => Iff.rfl)

/-- The bottom grammar is unambiguous. -/
theorem not_isAmbiguous_bottomGrammar (P : List (Domino Bool)) :
    ¬IsAmbiguous (bottomGrammar P).toGrammar :=
  not_isAmbiguous_iff.mpr (subsingleton_parseTree_of_nestRules fun _ _ => Iff.rfl)

/-! ### The ambiguity grammar -/

/-- The union of the top grammar and the bottom grammar, with the start rules `0 → 1` and
`0 → 2`. -/
def ambiguityGrammar (P : List (Domino Bool)) : ListGrammar (Option Bool) :=
  ⟨0, linRule 0 [] 1 [] :: linRule 0 [] 2 [] ::
    (nestRules 1 Domino.top P ++ nestRules 2 Domino.bottom P)⟩

theorem mem_rules_ambiguityGrammar_one {r : ContextFreeRule (Option Bool) ℕ} (hr : r.input = 1) :
    r ∈ (ambiguityGrammar P).rules ↔ r ∈ nestRules 1 Domino.top P := by
  have h2 : r ∉ nestRules 2 Domino.bottom P := fun h => by
    simp [input_of_mem_nestRules h] at hr
  have h0 : ∀ B, r ≠ linRule 0 [] B [] := by rintro B rfl; simp [linRule] at hr
  simp [ambiguityGrammar, h2, h0]

theorem mem_rules_ambiguityGrammar_two {r : ContextFreeRule (Option Bool) ℕ} (hr : r.input = 2) :
    r ∈ (ambiguityGrammar P).rules ↔ r ∈ nestRules 2 Domino.bottom P := by
  have h1 : r ∉ nestRules 1 Domino.top P := fun h => by
    simp [input_of_mem_nestRules h] at hr
  have h0 : ∀ B, r ≠ linRule 0 [] B [] := by rintro B rfl; simp [linRule] at hr
  simp [ambiguityGrammar, h1, h0]

theorem mem_rules_ambiguityGrammar_zero {r : ContextFreeRule (Option Bool) ℕ} (hr : r.input = 0) :
    r ∈ (ambiguityGrammar P).rules ↔ r = linRule 0 [] 1 [] ∨ r = linRule 0 [] 2 [] := by
  have h1 : r ∉ nestRules 1 Domino.top P := fun h => by
    simp [input_of_mem_nestRules h] at hr
  have h2 : r ∉ nestRules 2 Domino.bottom P := fun h => by
    simp [input_of_mem_nestRules h] at hr
  simp [ambiguityGrammar, h1, h2]

private theorem gen_of_derives_linRule_nil {G : ListGrammar (Option Bool)} {A B : ℕ}
    {w : List (Option Bool)}
    (h : G.toGrammar.Derives (linRule A [] B []).output (w.map .terminal)) : Gen G B w := by
  obtain ⟨x, rfl, hx⟩ := derives_linRule.mp h
  simpa using hx

/-- If no word is generated by both parts, then every word has at most one parse tree. -/
private theorem subsingleton_parseTree_ambiguityGrammar (hP : ¬Solvable P)
    (w : List (Option Bool)) :
    Subsingleton (ParseTree (ambiguityGrammar P).toGrammar (.nonterminal (0 : ℕ)) w) := by
  have hmem : ∀ {rhs}, (⟨0, rhs⟩ : ContextFreeRule (Option Bool) ℕ) ∈
      (ambiguityGrammar P).toGrammar.rules →
      (⟨0, rhs⟩ : ContextFreeRule (Option Bool) ℕ) = linRule 0 [] 1 [] ∨
        (⟨0, rhs⟩ : ContextFreeRule (Option Bool) ℕ) = linRule 0 [] 2 [] := fun h =>
    (mem_rules_ambiguityGrammar_zero rfl).mp (mem_rules_toGrammar.mp h)
  have hdisj : Gen (ambiguityGrammar P) 1 w → Gen (ambiguityGrammar P) 2 w → False :=
    fun h₁ h₂ => hP ((exists_mem_matchLanguage_iff_solvable P).mp
      ⟨w, (gen_iff_mem_matchLanguage fun _ => mem_rules_ambiguityGrammar_one).mp h₁,
        (gen_iff_mem_matchLanguage fun _ => mem_rules_ambiguityGrammar_two).mp h₂⟩)
  refine subsingleton_parseTree (fun rhs rhs' hr hr' ⟨f⟩ ⟨f'⟩ => ?_) fun rhs hr => ?_
  · rcases hmem hr with h | h <;> rcases hmem hr' with h' | h' <;>
      obtain rfl := congrArg ContextFreeRule.output h <;>
      obtain rfl := congrArg ContextFreeRule.output h'
    · rfl
    · exact (hdisj (gen_of_derives_linRule_nil f.derives)
        (gen_of_derives_linRule_nil f'.derives)).elim
    · exact (hdisj (gen_of_derives_linRule_nil f'.derives)
        (gen_of_derives_linRule_nil f.derives)).elim
    · rfl
  · rcases hmem hr with h | h <;> obtain rfl := congrArg ContextFreeRule.output h
    · exact subsingleton_parseForest_linear fun x _ =>
        subsingleton_parseTree_of_nestRules (fun _ => mem_rules_ambiguityGrammar_one) x
    · exact subsingleton_parseForest_linear fun x _ =>
        subsingleton_parseTree_of_nestRules (fun _ => mem_rules_ambiguityGrammar_two) x

/-- The ambiguity grammar is ambiguous iff the PCP instance is solvable. -/
theorem isAmbiguous_ambiguityGrammar_iff (P : List (Domino Bool)) :
    IsAmbiguous (ambiguityGrammar P).toGrammar ↔ Solvable P := by
  constructor
  · intro h
    by_contra hP
    exact not_isAmbiguous_iff.mpr (subsingleton_parseTree_ambiguityGrammar hP) h
  · intro hP
    obtain ⟨w, h₁, h₂⟩ := (exists_mem_matchLanguage_iff_solvable P).mpr hP
    have hrule : ∀ B : ℕ, B = 1 ∨ B = 2 →
        linRule 0 [] B [] ∈ (ambiguityGrammar P).toGrammar.rules := by
      rintro B (rfl | rfl) <;> exact mem_rules_toGrammar.mpr (by simp [ambiguityGrammar])
    have hforest : ∀ B : ℕ, Gen (ambiguityGrammar P) B w → Nonempty
        (ParseForest (ambiguityGrammar P).toGrammar (linRule 0 [] B []).output w) := fun B hB =>
      nonempty_parseForest_iff_derives.mpr (derives_linRule.mpr ⟨w, by simp, hB⟩)
    obtain ⟨f₁⟩ := hforest 1
      ((gen_iff_mem_matchLanguage fun _ => mem_rules_ambiguityGrammar_one).mpr h₁)
    obtain ⟨f₂⟩ := hforest 2
      ((gen_iff_mem_matchLanguage fun _ => mem_rules_ambiguityGrammar_two).mpr h₂)
    refine ⟨w, .node (hrule 1 (.inl rfl)) f₁, .node (hrule 2 (.inr rfl)) f₂, fun h => ?_⟩
    exact absurd (congrArg rootRhs h) (by simp [rootRhs])

/-! ### Undecidability -/

theorem primrec_ambiguityGrammar : Primrec ambiguityGrammar :=
  ListGrammar.primrec₂_mk.comp (Primrec.const 0)
    (Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp (Primrec.const _)
      (Primrec.list_append.comp (primrec_nestRules 1 Domino.primrec_top)
        (primrec_nestRules 2 Domino.primrec_bottom))))

/-- PCP over `Bool` many-one reduces to ambiguity of context-free grammars over a three-letter
alphabet. -/
theorem solvable_manyOneReducible_isAmbiguous :
    (Solvable : List (Domino Bool) → Prop) ≤₀
      fun G : ListGrammar (Option Bool) => IsAmbiguous G.toGrammar :=
  ⟨ambiguityGrammar, primrec_ambiguityGrammar.to_comp,
    fun P => (isAmbiguous_ambiguityGrammar_iff P).symm⟩

/-- It is undecidable whether a context-free grammar is ambiguous. -/
theorem not_computablePred_isAmbiguous :
    ¬ComputablePred fun G : ListGrammar (Option Bool) => IsAmbiguous G.toGrammar :=
  fun h => not_computablePred_solvable_bool
    (ComputablePred.computable_of_manyOneReducible solvable_manyOneReducible_isAmbiguous h)

end Cslib.PostCorrespondence.ContextFree
