/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Tree.Basic
public import CslibFrontier.Computability.Automata.Tree.Term
public import Mathlib.Logic.Relation
import CslibFrontier.Computability.Automata.Tree.Yield

/-!
# Regular Tree Grammars and Recognizable Tree Languages

This module formalizes regular tree grammars over finite ranked alphabets and proves their
equivalence with finite bottom-up tree automata
[ComonEtAl2008, §2.1, pp. 51–54; GecsegSteinby1997]:

* **Production rules and regular tree grammars** (`RegularTreeRule`, `RegularTreeGrammar`):
  building on `RTreeTerm` and `RTreeTerm.OccursIn` from
  `CslibFrontier.Computability.Automata.Tree.Term`, defines production rules `X → r` with arbitrary
  right-hand sides `r : RTreeTerm A NT`, single-step rewriting (`RegularTreeRule.Rewrites`,
  `RegularTreeGrammar.Produces`), multi-step derivations (`RegularTreeGrammar.Derives`), and
  generated ground tree languages (`RegularTreeGrammar.language`)
  [ComonEtAl2008, §2.1, pp. 51–52; GecsegSteinby1997]. Nullary terminal symbols (`A.rank f = 0`)
  and nonproductive nonterminals are supported without restriction.
* **Structural derivation decomposition** (`RegularTreeGrammar.produces_var_iff`,
  `RegularTreeGrammar.derives_var_iff`, `RegularTreeGrammar.derives_node_iff`,
  `RegularTreeGrammar.derives_ofRTree_iff`,
  `RegularTreeGrammar.IsNormalForm.derives_var_ofRTree_iff`): independent child derivation
  factorization and exact single-rule decomposition for normal-form grammars.
* **Productive nonterminals and pruning** (`RegularTreeGrammar.IsProductive`,
  `RegularTreeGrammar.exists_derives_ofRTree_iff`,
  `RegularTreeGrammar.pruneNonproductive`, `RegularTreeGrammar.language_pruneNonproductive`):
  dropping all rules that reference nonproductive nonterminals (Step 1 of
  [ComonEtAl2008, §2.1.1, Proposition 2.1.3, p. 53]) preserves both the generated tree language and
  normal form while leaving only rules whose left-hand side and occurring right-hand variables are
  all productive.
* **Equivalence with finite bottom-up tree automata** (`NFTA.toRegularTreeGrammar`,
  `RegularTreeGrammar.toNFTA`, `isRegular_iff_exists_regularTreeGrammar`,
  `isRegular_iff_exists_normalForm_regularTreeGrammar`): every bottom-up `NFTA` translates
  computably into a normal-form regular tree grammar with the same language, and every general
  regular tree grammar translates (via its finite subterm pool) into a bottom-up `NFTA` with the
  same language, establishing that recognizable ranked-tree languages coincide with those generated
  by general and by normal-form regular tree grammars
  [ComonEtAl2008, §2.1.1–2.1.2, Proposition 2.1.4 & Theorem 2.1.5, pp. 53–54; GecsegSteinby1997].

## Source-to-Lean model mapping

* **Single ranked alphabet** ([ComonEtAl2008, §2.1, pp. 51–54]): Ground terms `T(F)` over a finite
  ranked alphabet `F` are `RTree A` (`A : RankedAlphabet.{u}`), sentential trees `T(F ∪ N)` with
  arity-`0` nonterminals `N` are `RTreeTerm A G.NT` (from
  `CslibFrontier.Computability.Automata.Tree.Term`), and recognizability `IsRegular` is bottom-up
  `TreeAutomaton` / `NFTA` acceptance (`isRegular_iff_exists_nfta`; equivalent to top-down
  `TopDownNFTA` acceptance in [ComonEtAl2008, §1.6, Theorem 1.6.1, p. 38]). Derivations use the
  reflexive-transitive closure `G.Derives` (`→_G*`), which coincides with transitive closure
  (`→_G+` in [ComonEtAl2008, §2.1, p. 52]) on ground-tree targets because
  `RTreeTerm.ofRTree t ≠ .var X`.
* **Separate terminal leaf alphabet** ([GecsegSteinby1997]): Gécseg & Steinby's `(Σ, X)`-trees
  `T_Σ(X)` separate a ranked signature `Σ` (with its own nullary symbols `Σ₀`) from a disjoint
  finite terminal leaf alphabet `X`. As formalized in
  `CslibFrontier.Computability.Automata.Tree.Yield`, `T_Σ(X)` is modeled without forking `RTree` as
  `RTree (A.withLeaves X)` (with independent universe levels for `A` and `X`), tagging signature
  symbols as `Sum.inl f` (nullary ones yield `[]` under `RTree.yield`) and rank-`0` terminal leaves
  as `Sum.inr x` (yielding `[x]`). Every definition and theorem in `Basic.lean`, `Term.lean`, and
  this module is universe-polymorphic over `A : RankedAlphabet.{u}` and therefore applies directly
  to both `A.withLeaves X` and leaf-free `A` (recovered up to `A.Symbol ⊕ PEmpty ≃ A.Symbol` when
  `X = PEmpty`).

## Main definitions

* `Cslib.Automata.Tree.RegularTreeRule`, `Cslib.Automata.Tree.RegularTreeRule.Rewrites`,
  `Cslib.Automata.Tree.RegularTreeRule.IsNormalForm`: production rules, single-position rewriting,
  and normal form `X → f(Y₁, …, Yₖ)`.
* `Cslib.Automata.Tree.RegularTreeGrammar`, `Cslib.Automata.Tree.RegularTreeGrammar.Produces`,
  `Cslib.Automata.Tree.RegularTreeGrammar.Derives`,
  `Cslib.Automata.Tree.RegularTreeGrammar.language`,
  `Cslib.Automata.Tree.RegularTreeGrammar.IsNormalForm`,
  `Cslib.Automata.Tree.RegularTreeGrammar.IsProductive`: regular tree grammars, derivations,
  normal form, and productivity.
* `Cslib.Automata.Tree.RegularTreeGrammar.pruneNonproductive`: classical restriction removing rules
  with nonproductive nonterminals.
* `Cslib.Automata.Tree.NFTA.toRegularTreeGrammar`,
  `Cslib.Automata.Tree.RegularTreeGrammar.toNFTA`: bidirectional translations between bottom-up
  `NFTA`s and regular tree grammars.

## Main results

* `Cslib.Automata.Tree.RegularTreeGrammar.derives_node_iff`,
  `Cslib.Automata.Tree.RegularTreeGrammar.derives_var_iff`,
  `Cslib.Automata.Tree.RegularTreeGrammar.IsNormalForm.derives_var_ofRTree_iff`: structural
  decomposition of regular tree grammar derivations.
* `Cslib.Automata.Tree.RegularTreeGrammar.exists_derives_ofRTree_iff`,
  `Cslib.Automata.Tree.RegularTreeGrammar.language_pruneNonproductive`,
  `Cslib.Automata.Tree.RegularTreeGrammar.pruneNonproductive_rules_productive`: language- and
  normal-form-preserving elimination of rules involving nonproductive nonterminals.
* `Cslib.Automata.Tree.NFTA.language_toRegularTreeGrammar`,
  `Cslib.Automata.Tree.RegularTreeGrammar.language_toNFTA`: correctness of the automaton-grammar
  translations.
* `Cslib.Automata.Tree.isRegular_iff_exists_regularTreeGrammar`: a ranked-tree language is
  recognizable iff it is generated by a regular tree grammar
  [ComonEtAl2008, §2.1.2, Theorem 2.1.5, p. 54; GecsegSteinby1997].
* `Cslib.Automata.Tree.isRegular_iff_exists_normalForm_regularTreeGrammar`: equivalence with
  normal-form regular tree grammars
  [ComonEtAl2008, §2.1.1–2.1.2, Proposition 2.1.4 & Theorem 2.1.5, pp. 53–54; GecsegSteinby1997].

## References

* [H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison, M. Tommasi,
  *Tree Automata Techniques and Applications*, §2.1, pp. 51–54][ComonEtAl2008]
* [F. Gécseg and M. Steinby, *Tree Languages*, Handbook of Formal Languages, Vol. 3,
  Ch. 1][GecsegSteinby1997]
-/

public section

universe u v

namespace Cslib.Automata.Tree

/-! ### Production Rules and Regular Tree Grammars -/

/-- A production rule `lhs → rhs` of a regular tree grammar over `A` with nonterminals `NT`
[GecsegSteinby1997, ComonEtAl2008]. The right-hand side `rhs` may be any sentential tree over
terminal symbols from `A` (including nullary symbols) and nonterminals from `NT`. -/
structure RegularTreeRule (A : RankedAlphabet.{u}) (NT : Type v) : Type (max u v) where
  /-- The left-hand side nonterminal being rewritten. -/
  lhs : NT
  /-- The right-hand side sentential tree. -/
  rhs : RTreeTerm A NT
deriving DecidableEq

namespace RegularTreeRule

variable {A : RankedAlphabet.{u}} {NT : Type v}

/-- One-step rewriting of a sentential tree by a rule `r`, replacing a single occurrence of `r.lhs`
with `r.rhs` [GecsegSteinby1997, ComonEtAl2008]. -/
inductive Rewrites (r : RegularTreeRule A NT) : RTreeTerm A NT → RTreeTerm A NT → Prop
  /-- Rewrite the root nonterminal `r.lhs` to `r.rhs`. -/
  | root : Rewrites r (.var r.lhs) r.rhs
  /-- Rewrite inside a single child `i` of a terminal node `f`, leaving all other children
  unchanged. -/
  | child (f : A.Symbol) (children : Fin (A.rank f) → RTreeTerm A NT) (i : Fin (A.rank f))
      (t' : RTreeTerm A NT) (h : Rewrites r (children i) t') :
      Rewrites r (.node f children) (.node f (Function.update children i t'))

/-- A regular tree rule is in *normal form* (normalized in [ComonEtAl2008, §2.1.1, pp. 53–54]) if
its right-hand side has the form `f(Y₁, …, Yₖ)` for a terminal symbol `f` and nonterminals
`Y₁, …, Yₖ` (including nullary rules `X → c` when `A.rank c = 0`). -/
@[expose] def IsNormalForm (r : RegularTreeRule A NT) : Prop :=
  ∃ (f : A.Symbol) (ys : Fin (A.rank f) → NT), r.rhs = .node f fun i => .var (ys i)

/-- Every variable occurring in `r.rhs` also occurs in the result of rewriting by `r`. -/
private theorem occursIn_of_rewrites {r : RegularTreeRule A NT} {u v : RTreeTerm A NT}
    (h : r.Rewrites u v) {X : NT} (hX : r.rhs.OccursIn X) : v.OccursIn X := by
  induction h with
  | root => exact hX
  | child f children i t' _ ih =>
    exact .node f (Function.update children i t') i (by simpa [Function.update_self] using ih)

end RegularTreeRule

/-- A regular tree grammar `G = (NT, A, rules, initial)` over a finite ranked alphabet `A`
[ComonEtAl2008, §2.1, pp. 51–52; GecsegSteinby1997]. Nonterminals are nullary symbols rewritten by
finitely many rules `X → r` with arbitrary right-hand side trees `r : RTreeTerm A NT`. -/
structure RegularTreeGrammar (A : RankedAlphabet.{u}) : Type (max u 1) where
  /-- The finite type of nonterminal symbols. -/
  NT : Type
  [fintypeNT : Fintype NT]
  [decEqNT : DecidableEq NT]
  /-- The initial (start) nonterminal symbol. -/
  initial : NT
  /-- The finite set of production rules. -/
  rules : Finset (RegularTreeRule A NT)

attribute [instance] RegularTreeGrammar.fintypeNT RegularTreeGrammar.decEqNT

namespace RegularTreeGrammar

variable {A : RankedAlphabet.{u}}

/-- Single-step derivation `u ⇒_G v` of a regular tree grammar `G`. -/
@[expose] def Produces (G : RegularTreeGrammar A) (u v : RTreeTerm A G.NT) : Prop :=
  ∃ r ∈ G.rules, r.Rewrites u v

/-- Multi-step derivation `u ⇒_G* v` (reflexive transitive closure of `G.Produces`). -/
abbrev Derives (G : RegularTreeGrammar A) :
    RTreeTerm A G.NT → RTreeTerm A G.NT → Prop :=
  Relation.ReflTransGen G.Produces

/-- The ranked-tree language generated by `G`: all ground trees over `A` derivable from
`G.initial` [ComonEtAl2008, §2.1, p. 52; GecsegSteinby1997]. -/
@[expose] def language (G : RegularTreeGrammar A) : Set (RTree A) :=
  {t | G.Derives (.var G.initial) (RTreeTerm.ofRTree t)}

@[simp] theorem mem_language_iff (G : RegularTreeGrammar A) (t : RTree A) :
    t ∈ G.language ↔ G.Derives (.var G.initial) (RTreeTerm.ofRTree t) := Iff.rfl

/-- A regular tree grammar is in *normal form* (normalized in [ComonEtAl2008, §2.1.1, pp. 53–54])
if every production rule has right-hand side of the form `f(Y₁, …, Yₖ)` with `f : A.Symbol` and
`Yᵢ : G.NT`. -/
@[expose] def IsNormalForm (G : RegularTreeGrammar A) : Prop :=
  ∀ r ∈ G.rules, r.IsNormalForm

/-- A nonterminal `X` of `G` is *productive* (generating) if it derives at least one ground ranked
tree over `A`. -/
@[expose] def IsProductive (G : RegularTreeGrammar A) (X : G.NT) : Prop :=
  ∃ t : RTree A, G.Derives (.var X) (RTreeTerm.ofRTree t)

/-! ### Structural Derivation Lemmas -/

/-- A single nonterminal rewrites in one step to `v` iff `v` is the right-hand side of a rule with
left-hand side `X`. -/
theorem produces_var_iff (G : RegularTreeGrammar A) (X : G.NT) (v : RTreeTerm A G.NT) :
    G.Produces (.var X) v ↔ ∃ r ∈ G.rules, r.lhs = X ∧ v = r.rhs := by
  constructor
  · rintro ⟨r, hr, hrw⟩
    cases hrw
    exact ⟨r, hr, rfl, rfl⟩
  · rintro ⟨r, hr, rfl, rfl⟩
    exact ⟨r, hr, .root⟩

/-- A single nonterminal `X` derives `u` iff `u = .var X` or some rule for `X` has a right-hand
side deriving `u`. -/
theorem derives_var_iff (G : RegularTreeGrammar A) (X : G.NT) (u : RTreeTerm A G.NT) :
    G.Derives (.var X) u ↔ u = .var X ∨ ∃ r ∈ G.rules, r.lhs = X ∧ G.Derives r.rhs u := by
  rw [Derives, Relation.reflTransGen_iff_eq_or_transGen]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun ⟨r, hr, hX, hu⟩ => ?_⟩
  · rcases Relation.TransGen.head'_iff.mp h with ⟨v, hv, hvu⟩
    obtain ⟨r, hr, hX, rfl⟩ := (G.produces_var_iff X v).mp hv
    exact ⟨r, hr, hX, hvu⟩
  · exact Relation.TransGen.head' ((G.produces_var_iff X r.rhs).mpr ⟨r, hr, hX, rfl⟩) hu

/-- Congruence of single-step derivations inside a single child `i` of a terminal node. -/
theorem Produces.child {G : RegularTreeGrammar A} (f : A.Symbol)
    (children : Fin (A.rank f) → RTreeTerm A G.NT) (i : Fin (A.rank f))
    {t' : RTreeTerm A G.NT} (h : G.Produces (children i) t') :
    G.Produces (.node f children) (.node f (Function.update children i t')) := by
  rcases h with ⟨r, hr, hrw⟩
  exact ⟨r, hr, .child f children i t' hrw⟩

/-- Congruence of multi-step derivations inside a single child `i` of a terminal node. -/
theorem Derives.child {G : RegularTreeGrammar A} (f : A.Symbol)
    (children : Fin (A.rank f) → RTreeTerm A G.NT) (i : Fin (A.rank f))
    {t' : RTreeTerm A G.NT} (h : G.Derives (children i) t') :
    G.Derives (.node f children) (.node f (Function.update children i t')) := by
  induction h with
  | refl =>
    simpa [Function.update_eq_self] using Relation.ReflTransGen.refl
  | tail _ hp ih =>
    refine ih.tail ?_
    have hupd := Produces.child f (Function.update children i _) i
      (by simpa [Function.update_self] using hp)
    simpa [Function.update_idem] using hupd

/-- Congruence of multi-step derivations across all children of a terminal node `f` (including
nullary symbols where `A.rank f = 0`). -/
theorem Derives.node {G : RegularTreeGrammar A} (f : A.Symbol)
    {c₁ c₂ : Fin (A.rank f) → RTreeTerm A G.NT} (h : ∀ i, G.Derives (c₁ i) (c₂ i)) :
    G.Derives (.node f c₁) (.node f c₂) := by
  let w (k : ℕ) (i : Fin (A.rank f)) : RTreeTerm A G.NT := if i.val < k then c₂ i else c₁ i
  have hstep : ∀ k ≤ A.rank f, G.Derives (.node f c₁) (.node f (w k)) := by
    intro k hk
    induction k with
    | zero => exact .refl
    | succ k ih =>
      refine (ih (Nat.le_of_succ_le hk)).trans ?_
      let idx : Fin (A.rank f) := ⟨k, hk⟩
      have hchild : G.Derives (w k idx) (c₂ idx) := by
        simpa [w, idx] using h idx
      have heq : Function.update (w k) idx (c₂ idx) = w (k + 1) := by
        ext i
        by_cases hi : i = idx
        · subst hi
          simp [w, idx]
        · have hne : i.val ≠ k := fun hval => hi (Fin.ext hval)
          have hiff : i.val < k + 1 ↔ i.val < k := by omega
          simp [Function.update_of_ne hi, w, hiff]
      simpa only [heq] using Derives.child f (w k) idx hchild
  have hend : w (A.rank f) = c₂ := funext fun i => ite_eq_left i.isLt
  simpa only [hend] using hstep (A.rank f) le_rfl

/-- A terminal-headed sentential tree `.node f c₁` derives `u` iff `u = .node f c₂` with each
child `c₁ i` independently deriving `c₂ i`. For nullary symbols (`A.rank f = 0`), this specializes
to `u = .node f c₁`. -/
theorem derives_node_iff (G : RegularTreeGrammar A) (f : A.Symbol)
    (c₁ : Fin (A.rank f) → RTreeTerm A G.NT) (u : RTreeTerm A G.NT) :
    G.Derives (.node f c₁) u ↔
      ∃ c₂ : Fin (A.rank f) → RTreeTerm A G.NT,
        (∀ i, G.Derives (c₁ i) (c₂ i)) ∧ u = .node f c₂ := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨c₁, fun _ => .refl, rfl⟩
    | tail _ hp ih =>
      rcases ih with ⟨c₂, hc₂, rfl⟩
      rcases hp with ⟨r, hr, hrw⟩
      cases hrw with
      | child _ _ i t' hrw' =>
        refine ⟨Function.update c₂ i t', fun j => ?_, rfl⟩
        by_cases hj : j = i
        · subst hj
          simpa [Function.update_self] using (hc₂ j).tail ⟨r, hr, hrw'⟩
        · simpa [Function.update_of_ne hj] using hc₂ j
  · rintro ⟨c₂, hc₂, rfl⟩
    exact Derives.node f hc₂

/-- A ground tree derives only itself. -/
theorem derives_ofRTree_iff (G : RegularTreeGrammar A) (t : RTree A) (u : RTreeTerm A G.NT) :
    G.Derives (RTreeTerm.ofRTree t) u ↔ u = RTreeTerm.ofRTree t := by
  constructor
  · intro h
    induction t generalizing u with
    | node f children ih =>
      simp only [RTreeTerm.ofRTree_node] at h ⊢
      rcases (G.derives_node_iff f _ u).mp h with ⟨c₂, hc₂, rfl⟩
      congr 1
      exact funext fun i => ih i (c₂ i) (hc₂ i)
  · rintro rfl
    exact .refl

/-- Exact inductive decomposition of ground-tree derivations in a normal-form regular tree grammar:
`X` derives `f(t₁, …, tₖ)` iff there is a normal-form rule `X → f(Y₁, …, Yₖ)` such that each `Yᵢ`
derives `tᵢ` (including `k = 0` for nullary symbols). -/
theorem IsNormalForm.derives_var_ofRTree_iff {G : RegularTreeGrammar A}
    (hG : G.IsNormalForm) (X : G.NT) (f : A.Symbol) (children : Fin (A.rank f) → RTree A) :
    G.Derives (.var X) (RTreeTerm.ofRTree (.node f children)) ↔
      ∃ ys : Fin (A.rank f) → G.NT,
        ⟨X, .node f fun i => .var (ys i)⟩ ∈ G.rules ∧
          ∀ i, G.Derives (.var (ys i)) (RTreeTerm.ofRTree (children i)) := by
  rw [G.derives_var_iff]
  constructor
  · rintro (h | ⟨r, hr, rfl, hder⟩)
    · exact (RTreeTerm.ofRTree_ne_var (.node f children) X h).elim
    · rcases hG r hr with ⟨f', ys, hrhs⟩
      rw [hrhs, G.derives_node_iff] at hder
      rcases hder with ⟨c₂, hc₂, heq⟩
      simp only [RTreeTerm.ofRTree_node] at heq
      obtain ⟨rfl, hc⟩ := RTreeTerm.node.inj heq
      refine ⟨ys, ?_, fun i => ?_⟩
      · cases r
        simp only at hrhs
        subst hrhs
        exact hr
      · have hci : c₂ i = RTreeTerm.ofRTree (children i) :=
          (congrFun (eq_of_heq hc) i).symm
        simpa only [hci] using hc₂ i
  · rintro ⟨ys, hmem, hchildren⟩
    exact .inr ⟨⟨X, .node f fun i => .var (ys i)⟩, hmem, rfl, Derives.node f hchildren⟩

/-! ### Productive Nonterminals and Pruning -/

/-- A sentential tree derives some ground tree if and only if every nonterminal occurring in it is
productive. -/
theorem exists_derives_ofRTree_iff (G : RegularTreeGrammar A) (u : RTreeTerm A G.NT) :
    (∃ t : RTree A, G.Derives u (RTreeTerm.ofRTree t)) ↔
      ∀ X, u.OccursIn X → G.IsProductive X := by
  induction u with
  | var X =>
    simp only [RTreeTerm.occursIn_var_iff, forall_eq]
    rfl
  | node f children ih =>
    constructor
    · rintro ⟨t, ht⟩ X hX
      cases hX with
      | node _ _ i hi =>
        rcases (G.derives_node_iff f children _).mp ht with ⟨c₂, hc₂, heq⟩
        cases t with
        | node f' tchildren =>
          simp only [RTreeTerm.ofRTree_node] at heq
          obtain ⟨rfl, hc⟩ := RTreeTerm.node.inj heq
          have hci : c₂ i = RTreeTerm.ofRTree (tchildren i) :=
            (congrFun (eq_of_heq hc) i).symm
          exact (ih i).mp ⟨tchildren i, hci ▸ hc₂ i⟩ X hi
    · intro h
      have hch : ∀ i, ∃ t : RTree A, G.Derives (children i) (RTreeTerm.ofRTree t) :=
        fun i => (ih i).mpr fun X hX => h X (.node f children i hX)
      choose ts hts using hch
      exact ⟨.node f ts, Derives.node f hts⟩

open Classical in
/-- Classical restriction of `G` removing all rules whose right-hand side contains a nonproductive
nonterminal (Step 1 of [ComonEtAl2008, §2.1.1, Proposition 2.1.3, p. 53]). Every remaining rule has
a productive left-hand side and only productive variables occurring in its right-hand side. -/
@[expose] noncomputable def pruneNonproductive (G : RegularTreeGrammar A) :
    RegularTreeGrammar A where
  NT := G.NT
  initial := G.initial
  rules := G.rules.filter fun r => ∀ X, r.rhs.OccursIn X → G.IsProductive X

/-- The rules of `G.pruneNonproductive` form a subset of `G.rules`. -/
theorem pruneNonproductive_rules_subset (G : RegularTreeGrammar A) :
    G.pruneNonproductive.rules ⊆ G.rules := by
  classical
  exact Finset.filter_subset _ _

/-- Pruning rules with nonproductive nonterminals preserves normal form. -/
theorem pruneNonproductive_isNormalForm {G : RegularTreeGrammar A} (hG : G.IsNormalForm) :
    G.pruneNonproductive.IsNormalForm :=
  fun r hr => hG r (G.pruneNonproductive_rules_subset hr)

/-- Ground-tree derivations in `G.pruneNonproductive` coincide with those in `G`. -/
theorem derives_pruneNonproductive_ofRTree_iff (G : RegularTreeGrammar A)
    (u : RTreeTerm A G.NT) (t : RTree A) :
    G.pruneNonproductive.Derives u (RTreeTerm.ofRTree t) ↔ G.Derives u (RTreeTerm.ofRTree t) := by
  constructor
  · intro h
    have hmono : ∀ v, G.pruneNonproductive.Derives u v → G.Derives u v := by
      intro v hv
      induction hv with
      | refl => exact .refl
      | tail _ hp ih =>
        rcases hp with ⟨r, hr, hrw⟩
        exact ih.tail ⟨r, G.pruneNonproductive_rules_subset hr, hrw⟩
    exact hmono _ h
  · intro h
    refine Relation.ReflTransGen.head_induction_on h .refl fun hab hbt ih => ?_
    rcases hab with ⟨r, hr, hrw⟩
    have hv := (G.exists_derives_ofRTree_iff _).mp ⟨t, hbt⟩
    have hrhs : ∀ X, r.rhs.OccursIn X → G.IsProductive X :=
      fun X hX => hv X (RegularTreeRule.occursIn_of_rewrites hrw hX)
    have hr' : r ∈ G.pruneNonproductive.rules := by
      classical
      exact Finset.mem_filter.mpr ⟨hr, hrhs⟩
    exact Relation.ReflTransGen.head ⟨r, hr', hrw⟩ ih

/-- Pruning rules with nonproductive nonterminals preserves the generated tree language. -/
@[simp] theorem language_pruneNonproductive (G : RegularTreeGrammar A) :
    G.pruneNonproductive.language = G.language :=
  Set.ext fun t => G.derives_pruneNonproductive_ofRTree_iff (.var G.initial) t

/-- Every rule retained in `G.pruneNonproductive` has a productive left-hand side and only
productive nonterminals occurring in its right-hand side (with respect to `G.pruneNonproductive`
itself). -/
theorem pruneNonproductive_rules_productive (G : RegularTreeGrammar A)
    {r : RegularTreeRule A G.NT} (hr : r ∈ G.pruneNonproductive.rules) :
    G.pruneNonproductive.IsProductive r.lhs ∧
      ∀ X, r.rhs.OccursIn X → G.pruneNonproductive.IsProductive X := by
  have hprod_iff : ∀ X, G.pruneNonproductive.IsProductive X ↔ G.IsProductive X := fun X =>
    exists_congr fun t => G.derives_pruneNonproductive_ofRTree_iff (.var X) t
  have hmem : r ∈ G.rules ∧ ∀ X, r.rhs.OccursIn X → G.IsProductive X := by
    classical
    exact Finset.mem_filter.mp hr
  obtain ⟨t, ht⟩ := (G.exists_derives_ofRTree_iff _).mpr hmem.2
  have hlhs : G.IsProductive r.lhs :=
    ⟨t, Relation.ReflTransGen.head ⟨r, hmem.1, .root⟩ ht⟩
  exact ⟨(hprod_iff r.lhs).mpr hlhs, fun X hX => (hprod_iff X).mpr (hmem.2 X hX)⟩

end RegularTreeGrammar

/-! ### Bottom-Up `NFTA` to Normal-Form Regular Tree Grammar -/

namespace NFTA

variable {A : RankedAlphabet.{u}}

/-- Computable translation from a bottom-up nondeterministic finite tree automaton `N` to an
equivalent normal-form regular tree grammar over `A` (direct bottom-up counterpart of the
equivalence in [ComonEtAl2008, §2.1.2, Theorem 2.1.5, p. 54; GecsegSteinby1997]).

The nonterminals are `Option N.State`, where `none` is a fresh start symbol and `some q` represents
automaton state `q`. For each transition `q ∈ N.delta f qs`, the grammar adds the normal-form rule
`some q → f(some (qs 0), …, some (qs (k - 1)))`, and additionally duplicates it with left-hand side
`none` whenever `q ∈ N.accept`. This avoids unit/chain rules and handles empty `N.accept`,
unreachable states (nonproductive nonterminals), and nullary symbols (`A.rank f = 0`) uniformly. -/
@[expose] def toRegularTreeGrammar (N : NFTA A) : RegularTreeGrammar A where
  NT := Option N.State
  initial := none
  rules :=
    (Finset.univ.biUnion fun f : A.Symbol =>
      Finset.univ.biUnion fun qs : Fin (A.rank f) → N.State =>
        (N.delta f qs).image fun q =>
          ⟨some q, .node f fun i => .var (some (qs i))⟩) ∪
    (Finset.univ.biUnion fun f : A.Symbol =>
      Finset.univ.biUnion fun qs : Fin (A.rank f) → N.State =>
        ((N.delta f qs).filter (· ∈ N.accept)).image fun _ =>
          ⟨none, .node f fun i => .var (some (qs i))⟩)

private theorem mem_toRegularTreeGrammar_rules_iff (N : NFTA A)
    (r : RegularTreeRule A (Option N.State)) :
    r ∈ N.toRegularTreeGrammar.rules ↔
      (∃ (f : A.Symbol) (qs : Fin (A.rank f) → N.State) (q : N.State),
        q ∈ N.delta f qs ∧ r = ⟨some q, .node f fun i => .var (some (qs i))⟩) ∨
      (∃ (f : A.Symbol) (qs : Fin (A.rank f) → N.State) (q : N.State),
        q ∈ N.delta f qs ∧ q ∈ N.accept ∧ r = ⟨none, .node f fun i => .var (some (qs i))⟩) := by
  refine Finset.mem_union.trans (or_congr ?_ ?_)
  · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨f, qs, q, hq, rfl⟩
      exact ⟨f, qs, q, hq, rfl⟩
    · rintro ⟨f, qs, q, hq, rfl⟩
      exact ⟨f, qs, q, hq, rfl⟩
  · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨f, qs, q, ⟨hq, hacc⟩, rfl⟩
      exact ⟨f, qs, q, hq, hacc, rfl⟩
    · rintro ⟨f, qs, q, hq, hacc, rfl⟩
      exact ⟨f, qs, q, ⟨hq, hacc⟩, rfl⟩

/-- The regular tree grammar constructed from an `NFTA` is in normal form. -/
theorem toRegularTreeGrammar_isNormalForm (N : NFTA A) :
    N.toRegularTreeGrammar.IsNormalForm := by
  intro r hr
  rcases (N.mem_toRegularTreeGrammar_rules_iff r).mp hr with
    ⟨f, qs, _, _, rfl⟩ | ⟨f, qs, _, _, _, rfl⟩
  · exact ⟨f, fun i => some (qs i), rfl⟩
  · exact ⟨f, fun i => some (qs i), rfl⟩

private theorem derives_toRegularTreeGrammar_some_iff (N : NFTA A) (t : RTree A) (q : N.State) :
    N.toRegularTreeGrammar.Derives (.var (some q)) (RTreeTerm.ofRTree t) ↔ N.Reaches t q := by
  induction t generalizing q with
  | node f children ih =>
    refine (N.toRegularTreeGrammar_isNormalForm.derives_var_ofRTree_iff
      (X := (some q : N.toRegularTreeGrammar.NT)) f children).trans ?_
    constructor
    · rintro ⟨ys, hmem, hchildren⟩
      rcases (N.mem_toRegularTreeGrammar_rules_iff _).mp hmem with
        ⟨f', qs, q', hstep, heq⟩ | ⟨_, _, _, _, _, heq⟩
      · obtain ⟨hlhs, hrhs⟩ := RegularTreeRule.mk.inj heq
        obtain rfl := Option.some.inj hlhs
        obtain ⟨rfl, hc⟩ := RTreeTerm.node.inj hrhs
        have hys : ∀ i, ys i = some (qs i) := fun i =>
          RTreeTerm.var.inj (congrFun (eq_of_heq hc) i)
        exact .node f children qs q (fun i => (ih i (qs i)).mp (hys i ▸ hchildren i)) hstep
      · exact absurd (RegularTreeRule.mk.inj heq).1 (Option.some_ne_none _)
    · intro hreach
      cases hreach with
      | node _ _ qs _ hchildren hstep =>
        refine ⟨fun i => some (qs i), ?_, fun i => (ih i (qs i)).mpr (hchildren i)⟩
        exact (N.mem_toRegularTreeGrammar_rules_iff _).mpr (.inl ⟨f, qs, q, hstep, rfl⟩)

/-- `N.toRegularTreeGrammar` generates the exact same ranked-tree language as `N`. -/
@[simp] theorem language_toRegularTreeGrammar (N : NFTA A) :
    N.toRegularTreeGrammar.language = N.language := by
  ext t
  cases t with
  | node f children =>
    simp only [RegularTreeGrammar.mem_language_iff, NFTA.mem_language_iff]
    refine (N.toRegularTreeGrammar_isNormalForm.derives_var_ofRTree_iff
      N.toRegularTreeGrammar.initial f children).trans ?_
    constructor
    · rintro ⟨ys, hmem, hchildren⟩
      rcases (N.mem_toRegularTreeGrammar_rules_iff _).mp hmem with
        ⟨_, _, _, _, heq⟩ | ⟨f', qs, q, hstep, hacc, heq⟩
      · exact absurd
          (show (none : Option N.State) = some _ from (RegularTreeRule.mk.inj heq).1).symm
          (Option.some_ne_none _)
      · obtain ⟨_, hrhs⟩ := RegularTreeRule.mk.inj heq
        obtain ⟨rfl, hc⟩ := RTreeTerm.node.inj hrhs
        have hys : ∀ i, ys i = some (qs i) := fun i =>
          RTreeTerm.var.inj (congrFun (eq_of_heq hc) i)
        exact ⟨q, hacc, .node f children qs q
          (fun i => (N.derives_toRegularTreeGrammar_some_iff (children i) (qs i)).mp
            (hys i ▸ hchildren i))
          hstep⟩
    · rintro ⟨q, hacc, hreach⟩
      cases hreach with
      | node _ _ qs _ hchildren hstep =>
        refine ⟨fun i => some (qs i), ?_, fun i =>
          (N.derives_toRegularTreeGrammar_some_iff (children i) (qs i)).mpr (hchildren i)⟩
        exact (N.mem_toRegularTreeGrammar_rules_iff _).mpr (.inr ⟨f, qs, q, hstep, hacc, rfl⟩)

end NFTA

/-! ### General Regular Tree Grammar to Bottom-Up `NFTA` -/

namespace RegularTreeGrammar

variable {A : RankedAlphabet.{u}}

/-- Finite set of all subterms of a sentential tree. -/
private def subterms {NT : Type v} [DecidableEq NT] :
    RTreeTerm A NT → Finset (RTreeTerm A NT)
  | .var X => {.var X}
  | .node f children =>
    insert (.node f children) (Finset.univ.biUnion fun i => subterms (children i))

private theorem self_mem_subterms {NT : Type v} [DecidableEq NT] (u : RTreeTerm A NT) :
    u ∈ subterms u := by
  cases u with
  | var X => exact Finset.mem_singleton_self _
  | node f children => exact Finset.mem_insert_self _ _

private theorem child_mem_subterms {NT : Type v} [DecidableEq NT]
    {u : RTreeTerm A NT} {f : A.Symbol} {children : Fin (A.rank f) → RTreeTerm A NT}
    (h : .node f children ∈ subterms u) (i : Fin (A.rank f)) :
    children i ∈ subterms u := by
  induction u with
  | var X =>
    simp only [subterms, Finset.mem_singleton] at h
    cases h
  | node f' args ih =>
    simp only [subterms, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and] at h ⊢
    rcases h with heq | ⟨j, hj⟩
    · cases heq
      exact .inr ⟨i, self_mem_subterms (children i)⟩
    · exact .inr ⟨j, ih j hj⟩

/-- Finite subterm pool of a regular tree grammar: all nonterminal leaves together with every
subterm of every rule right-hand side. -/
private def subtermPool (G : RegularTreeGrammar A) : Finset (RTreeTerm A G.NT) :=
  (Finset.univ.image RTreeTerm.var) ∪ G.rules.biUnion fun r => subterms r.rhs

private theorem var_mem_subtermPool (G : RegularTreeGrammar A) (X : G.NT) :
    (.var X : RTreeTerm A G.NT) ∈ subtermPool G :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ X))

private theorem rhs_mem_subtermPool (G : RegularTreeGrammar A)
    {r : RegularTreeRule A G.NT} (hr : r ∈ G.rules) :
    r.rhs ∈ subtermPool G :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, self_mem_subterms r.rhs⟩)

private theorem child_mem_subtermPool (G : RegularTreeGrammar A)
    {f : A.Symbol} {children : Fin (A.rank f) → RTreeTerm A G.NT}
    (h : .node f children ∈ subtermPool G) (i : Fin (A.rank f)) :
    children i ∈ subtermPool G := by
  rcases Finset.mem_union.mp h with hvar | hsub
  · rcases Finset.mem_image.mp hvar with ⟨_, _, heq⟩
    cases heq
  · rcases Finset.mem_biUnion.mp hsub with ⟨r, hr, hmem⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, child_mem_subterms hmem i⟩)

private noncomputable def subtermEquiv (G : RegularTreeGrammar A) :
    {s : RTreeTerm A G.NT // s ∈ subtermPool G} ≃
      Fin (Fintype.card {s : RTreeTerm A G.NT // s ∈ subtermPool G}) :=
  Fintype.equivFin _

open Classical in
/-- Classical translation from a general regular tree grammar `G` (with arbitrary right-hand sides,
chain rules, nullary symbols, and possibly nonproductive nonterminals) to a bottom-up `NFTA` over
`A` (direct bottom-up counterpart of the equivalence in
[ComonEtAl2008, §2.1.2, Theorem 2.1.5, p. 54; GecsegSteinby1997]).

The finite state space indexes the subterm pool of `G` (all nonterminals and all subterms of rule
right-hand sides). A state `q` (representing a subterm `s`) belongs to `delta f qs` when `G`
derives `.node f (fun i => sᵢ)` from `s`. -/
noncomputable def toNFTA (G : RegularTreeGrammar A) : NFTA A where
  State := Fin (Fintype.card {s : RTreeTerm A G.NT // s ∈ subtermPool G})
  delta f qs :=
    Finset.univ.filter fun q =>
      G.Derives ((subtermEquiv G).symm q).val (.node f fun i => ((subtermEquiv G).symm (qs i)).val)
  accept := {subtermEquiv G ⟨.var G.initial, var_mem_subtermPool G G.initial⟩}

private theorem mem_toNFTA_delta_iff (G : RegularTreeGrammar A) (f : A.Symbol)
    (qs : Fin (A.rank f) → G.toNFTA.State) (q : G.toNFTA.State) :
    q ∈ G.toNFTA.delta f qs ↔
      G.Derives ((subtermEquiv G).symm q).val
        (.node f fun i => ((subtermEquiv G).symm (qs i)).val) := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

private theorem exists_subterm_factor (G : RegularTreeGrammar A) (f : A.Symbol)
    (children : Fin (A.rank f) → RTree A) {u : RTreeTerm A G.NT}
    (hu : u ∈ subtermPool G)
    (h : G.Derives u (RTreeTerm.ofRTree (.node f children))) :
    ∃ qs : Fin (A.rank f) → {s : RTreeTerm A G.NT // s ∈ subtermPool G},
      G.Derives u (.node f fun i => (qs i).val) ∧
        ∀ i, G.Derives (qs i).val (RTreeTerm.ofRTree (children i)) := by
  refine Relation.ReflTransGen.head_induction_on (motive := fun a _ =>
    a ∈ subtermPool G →
      ∃ qs : Fin (A.rank f) → {s : RTreeTerm A G.NT // s ∈ subtermPool G},
        G.Derives a (.node f fun i => (qs i).val) ∧
          ∀ i, G.Derives (qs i).val (RTreeTerm.ofRTree (children i))) h ?_ ?_ hu
  · intro hmem
    refine ⟨fun i => ⟨RTreeTerm.ofRTree (children i), child_mem_subtermPool G hmem i⟩,
      .refl, fun _ => .refl⟩
  · intro a b hab hbt ih ha
    cases a with
    | var X =>
      obtain ⟨r, hr, rfl, rfl⟩ := (G.produces_var_iff X b).mp hab
      obtain ⟨qs, hqs, hch⟩ := ih (rhs_mem_subtermPool G hr)
      exact ⟨qs, Relation.ReflTransGen.head hab hqs, hch⟩
    | node f' args =>
      have hnode : G.Derives (.node f' args) (RTreeTerm.ofRTree (.node f children)) :=
        Relation.ReflTransGen.head hab hbt
      rcases (G.derives_node_iff f' args _).mp hnode with ⟨c₂, hc₂, heq⟩
      simp only [RTreeTerm.ofRTree_node] at heq
      obtain ⟨rfl, hc⟩ := RTreeTerm.node.inj heq
      refine ⟨fun i => ⟨args i, child_mem_subtermPool G ha i⟩, .refl, fun i => ?_⟩
      have hci : c₂ i = RTreeTerm.ofRTree (children i) :=
        (congrFun (eq_of_heq hc) i).symm
      simpa only [hci] using hc₂ i

private theorem reaches_toNFTA_iff (G : RegularTreeGrammar A) (t : RTree A)
    (q : G.toNFTA.State) :
    G.toNFTA.Reaches t q ↔ G.Derives ((subtermEquiv G).symm q).val (RTreeTerm.ofRTree t) := by
  constructor
  · intro h
    induction h with
    | node f children qs q _ hstep ih =>
      have hder := (G.mem_toNFTA_delta_iff f qs q).mp hstep
      exact hder.trans (Derives.node f ih)
  · intro h
    induction t generalizing q with
    | node f children ih =>
      have hu : ((subtermEquiv G).symm q).val ∈ subtermPool G := ((subtermEquiv G).symm q).property
      obtain ⟨qs, hqs, hch⟩ := G.exists_subterm_factor f children hu h
      let qs' : Fin (A.rank f) → G.toNFTA.State := fun i => subtermEquiv G (qs i)
      refine .node f children qs' q (fun i => ih i (qs' i) (by simpa [qs'] using hch i)) ?_
      exact (G.mem_toNFTA_delta_iff f qs' q).mpr (by simpa [qs'] using hqs)

/-- `G.toNFTA` recognizes the exact same ranked-tree language as `G`. -/
@[simp] theorem language_toNFTA (G : RegularTreeGrammar A) :
    G.toNFTA.language = G.language := by
  ext t
  simp only [NFTA.mem_language_iff, RegularTreeGrammar.mem_language_iff]
  let q0 : G.toNFTA.State := subtermEquiv G ⟨.var G.initial, var_mem_subtermPool G G.initial⟩
  constructor
  · rintro ⟨q, hq, hreach⟩
    have hq' : q = q0 := Finset.mem_singleton.mp hq
    subst hq'
    simpa [q0] using (G.reaches_toNFTA_iff t q0).mp hreach
  · intro hder
    refine ⟨q0, Finset.mem_singleton_self q0, ?_⟩
    exact (G.reaches_toNFTA_iff t q0).mpr (by simpa [q0] using hder)

end RegularTreeGrammar

/-! ### Equivalence of Recognizable Tree Languages and Regular Tree Grammars -/

/-- **Equivalence of finite bottom-up tree automata and regular tree grammars**
[ComonEtAl2008, §2.1.2, Theorem 2.1.5, p. 54; GecsegSteinby1997]: a ranked-tree language `L` over a
finite ranked alphabet `A` is regular (recognizable by a deterministic or nondeterministic
bottom-up finite tree automaton) if and only if it is generated by some regular tree grammar `G`
over `A`. -/
theorem isRegular_iff_exists_regularTreeGrammar {A : RankedAlphabet.{u}} (L : Set (RTree A)) :
    IsRegular L ↔ ∃ G : RegularTreeGrammar A, G.language = L := by
  rw [isRegular_iff_exists_nfta]
  exact ⟨fun ⟨N, hN⟩ => ⟨N.toRegularTreeGrammar, N.language_toRegularTreeGrammar.trans hN⟩,
    fun ⟨G, hG⟩ => ⟨G.toNFTA, G.language_toNFTA.trans hG⟩⟩

/-- **Normal-form characterization of recognizable tree languages**
[ComonEtAl2008, §2.1.1–2.1.2, Proposition 2.1.4 & Theorem 2.1.5, pp. 53–54; GecsegSteinby1997]: a
ranked-tree language `L` over a finite ranked alphabet `A` is regular if and only if it is
generated by some regular tree grammar in normal form (every rule has shape `X → f(Y₁, …, Yₖ)`,
including nullary rules `X → c`). -/
theorem isRegular_iff_exists_normalForm_regularTreeGrammar {A : RankedAlphabet.{u}}
    (L : Set (RTree A)) :
    IsRegular L ↔ ∃ G : RegularTreeGrammar A, G.IsNormalForm ∧ G.language = L := by
  rw [isRegular_iff_exists_nfta]
  exact ⟨fun ⟨N, hN⟩ =>
      ⟨N.toRegularTreeGrammar, N.toRegularTreeGrammar_isNormalForm,
        N.language_toRegularTreeGrammar.trans hN⟩,
    fun ⟨G, _, hG⟩ => ⟨G.toNFTA, G.language_toNFTA.trans hG⟩⟩

/-! ### Boundary Witnesses: Nullary Symbols and Nonproductive Nonterminals -/

-- Witness 1: A ranked alphabet with nullary constants (`0`, `1`), a unary symbol (`2`), and a
-- binary symbol (`3`), with a non-normal-form grammar combining a deep rule, a chain rule, a
-- nullary rule, and a nonproductive cyclic nonterminal (`U → u(U)`, `S → f(a, U)`).
private example :
    let A : RankedAlphabet :=
      { Symbol := Fin 4
        rank := fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 }
    let aTerm : RTreeTerm A (Fin 4) := .node 0 Fin.elim0
    let bTerm : RTreeTerm A (Fin 4) := .node 1 Fin.elim0
    let uTerm (t : RTreeTerm A (Fin 4)) : RTreeTerm A (Fin 4) := .node 2 fun _ => t
    let fTerm (l r : RTreeTerm A (Fin 4)) : RTreeTerm A (Fin 4) := .node 3 ![l, r]
    let G : RegularTreeGrammar A :=
      { NT := Fin 4
        initial := 0
        rules :=
          { ⟨0, fTerm (uTerm aTerm) (.var 1)⟩,
            ⟨1, .var 2⟩,
            ⟨2, bTerm⟩,
            ⟨0, fTerm aTerm (.var 3)⟩,
            ⟨3, uTerm (.var 3)⟩ } }
    let aTree : RTree A := .node 0 Fin.elim0
    let bTree : RTree A := .node 1 Fin.elim0
    let goodTree : RTree A := .node 3 ![.node 2 fun _ => aTree, bTree]
    let badTree : RTree A := .node 3 ![aTree, aTree]
    goodTree ∈ G.language ∧ badTree ∉ G.language ∧ ¬ G.IsProductive 3 := by
  intro A aTerm bTerm uTerm fTerm G aTree bTree goodTree badTree
  have hU : ¬ G.IsProductive 3 := by
    rintro ⟨t, ht⟩
    induction t with
    | node f children ih =>
      rcases (G.derives_var_iff 3 _).mp ht with h | ⟨r, hr, h3, hder⟩
      · exact RTreeTerm.ofRTree_ne_var _ 3 h
      · simp only [G, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact absurd h3 (by decide)
        · exact absurd h3 (by decide)
        · exact absurd h3 (by decide)
        · exact absurd h3 (by decide)
        · rcases (G.derives_node_iff 2 _ _).mp hder with ⟨c₂, hc₂, heq⟩
          obtain ⟨rfl, hc⟩ := RTreeTerm.node.inj heq
          exact ih 0 ((congrFun (eq_of_heq hc) 0).symm ▸ hc₂ 0)
  refine ⟨?_, ?_, hU⟩
  · have hS : G.Produces (.var 0) (fTerm (uTerm aTerm) (.var 1)) :=
      ⟨⟨0, fTerm (uTerm aTerm) (.var 1)⟩, by simp [G], .root⟩
    have hXb : G.Derives (.var 1) (RTreeTerm.ofRTree bTree) := by
      have hb : bTerm = RTreeTerm.ofRTree bTree :=
        congrArg (RTreeTerm.node (1 : A.Symbol)) (funext fun i => Fin.elim0 i)
      exact hb ▸ Relation.ReflTransGen.head ⟨⟨1, .var 2⟩, by simp [G], .root⟩
        (Relation.ReflTransGen.single ⟨⟨2, bTerm⟩, by simp [G], .root⟩)
    have hchild : G.Derives (fTerm (uTerm aTerm) (.var 1)) (RTreeTerm.ofRTree goodTree) := by
      have heq : RTreeTerm.ofRTree goodTree =
          .node (3 : A.Symbol) ![uTerm aTerm, RTreeTerm.ofRTree bTree] := by
        refine congrArg (RTreeTerm.node (3 : A.Symbol)) (funext fun i => ?_)
        match i with
        | ⟨0, _⟩ =>
          exact congrArg (RTreeTerm.node (2 : A.Symbol))
            (funext fun _ => congrArg (RTreeTerm.node (0 : A.Symbol)) (funext fun j => Fin.elim0 j))
        | ⟨1, _⟩ => rfl
      rw [heq]
      refine RegularTreeGrammar.Derives.node (3 : A.Symbol) fun i => ?_
      match i with
      | ⟨0, _⟩ => exact .refl
      | ⟨1, _⟩ => exact hXb
    exact Relation.ReflTransGen.head hS hchild
  · intro hbad
    rcases (G.derives_var_iff 0 _).mp hbad with h | ⟨r, hr, h0, hder⟩
    · exact RTreeTerm.ofRTree_ne_var _ 0 h
    · simp only [G, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rcases (G.derives_node_iff 3 _ _).mp hder with ⟨c₂, hc₂, heq⟩
        have hc0 : c₂ 0 = RTreeTerm.ofRTree aTree :=
          (congrFun (eq_of_heq (RTreeTerm.node.inj heq).2) 0).symm
        rcases (G.derives_node_iff 2 _ _).mp (hc0 ▸ hc₂ 0) with ⟨_, _, heq2⟩
        exact absurd (RTreeTerm.node.inj heq2).1 (by decide)
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · rcases (G.derives_node_iff 3 _ _).mp hder with ⟨c₂, hc₂, heq⟩
        have hc1 : c₂ 1 = RTreeTerm.ofRTree aTree :=
          (congrFun (eq_of_heq (RTreeTerm.node.inj heq).2) 1).symm
        exact hU ⟨aTree, hc1 ▸ hc₂ 1⟩
      · exact absurd h0 (by decide)

-- Witness 2: Over a ranked alphabet with no nullary symbols, no ground ranked trees exist, so
-- every nonterminal is nonproductive and every grammar generates `∅`.
private example :
    let A : RankedAlphabet :=
      { Symbol := Unit
        rank := fun _ => 1 }
    let G : RegularTreeGrammar A :=
      { NT := Unit
        initial := ()
        rules := {⟨(), .node () fun _ => .var ()⟩} }
    G.language = ∅ ∧ ¬ G.IsProductive () := by
  intro A G
  have hempty : ∀ t : RTree A, False := fun t => by
    induction t with
    | node f children ih => exact ih ⟨0, Nat.zero_lt_one⟩
  exact ⟨Set.eq_empty_of_forall_notMem fun t _ => hempty t, fun ⟨t, _⟩ => hempty t⟩

-- Witness 3: Tagged signature-plus-leaf alphabet `A.withLeaves Bool` (from `Tree/Yield.lean`)
-- separating a nullary signature symbol `Sum.inl 0` (rank 0, contributing `[]` to `RTree.yield`)
-- from terminal leaves `Sum.inr false` / `Sum.inr true` (contributing `[false]` / `[true]`),
-- exercising `RegularTreeGrammar` and `isRegular_iff_exists_normalForm_regularTreeGrammar` on
-- `A.withLeaves Bool`.
private example :
    let A : RankedAlphabet :=
      { Symbol := Fin 2
        rank := fun | 0 => 0 | 1 => 2 }
    let AX : RankedAlphabet := A.withLeaves Bool
    let nullTree : RTree AX := .node (.inl 0) Fin.elim0
    let leafF : RTree AX := .node (.inr false) Fin.elim0
    let leafT : RTree AX := .node (.inr true) Fin.elim0
    let mixedTree : RTree AX := .node (.inl 1) ![.node (.inl 1) ![leafF, nullTree], leafT]
    let G : RegularTreeGrammar AX :=
      { NT := Fin 5
        initial := 0
        rules :=
          { ⟨0, .node (.inl 1) ![.var 1, .var 4]⟩,
            ⟨1, .node (.inl 1) ![.var 2, .var 3]⟩,
            ⟨2, .node (.inr false) Fin.elim0⟩,
            ⟨3, .node (.inl 0) Fin.elim0⟩,
            ⟨4, .node (.inr true) Fin.elim0⟩ } }
    ((.inl 0 : AX.Symbol) ≠ .inr false) ∧
      nullTree.yield = [] ∧ leafF.yield = [false] ∧
      mixedTree.yield = [false, true] ∧
      mixedTree ∈ G.language ∧ G.IsNormalForm ∧ IsRegular G.language := by
  intro A AX nullTree leafF leafT mixedTree G
  have hNF : G.IsNormalForm := by
    intro r hr
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨.inl 1, ![1, 4], congrArg (RTreeTerm.node (A := AX) (.inl 1))
        (funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)⟩
    · exact ⟨.inl 1, ![2, 3], congrArg (RTreeTerm.node (A := AX) (.inl 1))
        (funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)⟩
    · exact ⟨.inr false, Fin.elim0, congrArg (RTreeTerm.node (A := AX) (.inr false))
        (funext fun i => Fin.elim0 i)⟩
    · exact ⟨.inl 0, Fin.elim0, congrArg (RTreeTerm.node (A := AX) (.inl 0))
        (funext fun i => Fin.elim0 i)⟩
    · exact ⟨.inr true, Fin.elim0, congrArg (RTreeTerm.node (A := AX) (.inr true))
        (funext fun i => Fin.elim0 i)⟩
  have hmem : mixedTree ∈ G.language := by
    have h2 : G.Derives (.var 2) (RTreeTerm.ofRTree leafF) := by
      have h : (RTreeTerm.ofRTree leafF : RTreeTerm AX G.NT) = .node (.inr false) Fin.elim0 :=
        congrArg (RTreeTerm.node (A := AX) (α := G.NT) (.inr false)) (funext fun i => Fin.elim0 i)
      exact h ▸ Relation.ReflTransGen.single ⟨⟨2, .node (.inr false) Fin.elim0⟩, by simp [G], .root⟩
    have h3 : G.Derives (.var 3) (RTreeTerm.ofRTree nullTree) := by
      have h : (RTreeTerm.ofRTree nullTree : RTreeTerm AX G.NT) = .node (.inl 0) Fin.elim0 :=
        congrArg (RTreeTerm.node (A := AX) (α := G.NT) (.inl 0)) (funext fun i => Fin.elim0 i)
      exact h ▸ Relation.ReflTransGen.single ⟨⟨3, .node (.inl 0) Fin.elim0⟩, by simp [G], .root⟩
    have h4 : G.Derives (.var 4) (RTreeTerm.ofRTree leafT) := by
      have h : (RTreeTerm.ofRTree leafT : RTreeTerm AX G.NT) = .node (.inr true) Fin.elim0 :=
        congrArg (RTreeTerm.node (A := AX) (α := G.NT) (.inr true)) (funext fun i => Fin.elim0 i)
      exact h ▸ Relation.ReflTransGen.single ⟨⟨4, .node (.inr true) Fin.elim0⟩, by simp [G], .root⟩
    have h1 : G.Derives (.var 1) (RTreeTerm.ofRTree (.node (.inl 1) ![leafF, nullTree])) := by
      refine Relation.ReflTransGen.head
        ⟨⟨1, .node (.inl 1) ![.var 2, .var 3]⟩, by simp [G], .root⟩ ?_
      refine RegularTreeGrammar.Derives.node (A := AX) (.inl 1) fun i => ?_
      match i with
      | ⟨0, _⟩ => exact h2
      | ⟨1, _⟩ => exact h3
    refine Relation.ReflTransGen.head
      ⟨⟨0, .node (.inl 1) ![.var 1, .var 4]⟩, by simp [G], .root⟩ ?_
    refine RegularTreeGrammar.Derives.node (A := AX) (.inl 1) fun i => ?_
    match i with
    | ⟨0, _⟩ => exact h1
    | ⟨1, _⟩ => exact h4
  exact ⟨Sum.inl_ne_inr, RTree.yield_nullary (f := (0 : A.Symbol)) rfl Fin.elim0, rfl, rfl,
    hmem, hNF, (isRegular_iff_exists_normalForm_regularTreeGrammar G.language).mpr ⟨G, hNF, rfl⟩⟩

end Cslib.Automata.Tree
