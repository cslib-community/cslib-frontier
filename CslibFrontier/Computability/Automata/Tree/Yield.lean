/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Tree.Basic
public import CslibFrontier.Foundations.Computability.ContextFreeGrammar
public import Mathlib.Data.Fintype.Sum

/-!
# Context-Free Languages as Yields of Recognizable Tree Languages

This module formalizes the characterization of context-free word languages as yields of
recognizable (regular) ranked-tree languages from Gécseg and Steinby, *Tree Languages*
(*Handbook of Formal Languages*, Vol. 3, Ch. 1, §14, Propositions 14.2–14.3, p. 33)
[GecsegSteinby1997] (cf. Comon et al., *Tree Automata Techniques and Applications*
[ComonEtAl2008]):

* **`ΣX`-trees and yields** (`RankedAlphabet.withLeaves`, `RTree.yield`, `yieldLanguage`):
  extends a finite ranked alphabet `A` by a disjoint finite frontier (leaf) alphabet `T` of
  rank `0` (`A.Symbol ⊕ T`). Following [GecsegSteinby1997, §14], frontier leaves `Sum.inr a`
  yield `[a]`, internal nodes `Sum.inl f` concatenate their children's yields left to right, and
  nullary operator symbols `Sum.inl c` (`A.rank c = 0`) yield the empty word `[]` (`ε`). Without
  nullary operator symbols, every tree has a nonempty yield (`RTree.yield_ne_nil_of_pos_rank`).
* **Recognizable tree languages have context-free yields** (`NFTA.toCFG`, `NFTA.language_toCFG`,
  `IsRegular.isContextFree_yieldLanguage`; Proposition 14.3): a computable translation from any
  bottom-up `NFTA` over `A.withLeaves T` to a Mathlib `ContextFreeGrammar T` generating the exact
  yield language, turning nullary operator transitions into `ε`-rules.
* **Production trees and context-free derivations** (`ruleAlphabet`, `IsDerivationTree`,
  `derivationTrees`, `derives_iff_exists_isDerivationTree`, `yieldLanguage_derivationTrees`,
  `isRegular_derivationTrees`): indexes the ranked operator alphabet by the rules of a
  `ContextFreeGrammar T` (each rule `r` has rank `r.output.length`, so `ε`-rules are nullary
  operator symbols), proves both directions between `IsDerivationTree` and Mathlib's
  `ContextFreeGrammar.Derives`, and recognizes `derivationTrees g` with a bottom-up deterministic
  `TreeAutomaton` (even when `g.NT` is infinite, by restricting states to active nonterminals).
  The inversion lemmas `isDerivationTree_leaf_iff` and `isDerivationTree_rule_iff` expose the
  deterministic top-down transition structure of Proposition 14.2; the explicit top-down
  deterministic automaton refinement is left separate so this module does not duplicate top-down
  automaton definitions.
* **Aggregate characterization** (`isContextFree_iff_exists_isRegular_yield`; Propositions
  14.2–14.3): a language `L : Language T` over a finite alphabet `T` is context-free if and only
  if it is the yield of a regular tree language over `A.withLeaves T` for some finite ranked
  alphabet `A`.

## Main definitions

* `Cslib.Automata.Tree.RankedAlphabet.withLeaves`: extend a finite ranked alphabet by a disjoint
  finite frontier alphabet of rank `0`.
* `Cslib.Automata.Tree.RTree.yield`, `Cslib.Automata.Tree.yieldLanguage`: the frontier word of a
  `ΣX`-tree and the yield language of a tree language.
* `Cslib.Automata.Tree.NFTA.toCFG`: computable context-free grammar generating the yield language
  of a bottom-up nondeterministic finite tree automaton.
* `Cslib.Automata.Tree.ruleAlphabet`, `Cslib.Automata.Tree.IsDerivationTree`,
  `Cslib.Automata.Tree.derivationTrees`: production-tree ranked alphabet, inductive derivation-tree
  relation, and derivation-tree language of a Mathlib `ContextFreeGrammar`.

## Main results

* `Cslib.Automata.Tree.RTree.yield_nullary`, `Cslib.Automata.Tree.RTree.yield_ne_nil_of_pos_rank`:
  nullary operator symbols yield `[]`, whereas nullary-free ranked alphabets only produce nonempty
  yields.
* `Cslib.Automata.Tree.NFTA.language_toCFG`,
  `Cslib.Automata.Tree.IsRegular.isContextFree_yieldLanguage`: the yield of every regular tree
  language is context-free ([GecsegSteinby1997, §14, Proposition 14.3]).
* `Cslib.Automata.Tree.derives_iff_exists_isDerivationTree`,
  `Cslib.Automata.Tree.yieldLanguage_derivationTrees`,
  `Cslib.Automata.Tree.isRegular_derivationTrees`: exact bridge between CFG derivations and
  derivation trees, and recognizability of the derivation-tree language
  ([GecsegSteinby1997, §14, Proposition 14.2]).
* `Cslib.Automata.Tree.isContextFree_iff_exists_isRegular_yield`: a language over a finite
  alphabet is context-free if and only if it is the yield of a recognizable tree language
  ([GecsegSteinby1997, §14, Propositions 14.2–14.3]).

## References

* [F. Gécseg and M. Steinby, *Tree Languages*, in *Handbook of Formal Languages*, Vol. 3:
  *Beyond Words*, Ch. 1, §14, Propositions 14.2–14.3, p. 33][GecsegSteinby1997]
* [H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison, and
  M. Tommasi, *Tree Automata Techniques and Applications*][ComonEtAl2008]
-/

public section

universe u v

namespace Cslib.Automata.Tree

/-! ### `ΣX`-Trees and the Yield Mapping -/

/-- Extend a finite ranked alphabet `A` by a disjoint finite frontier (leaf) alphabet `T` whose
symbols have rank `0`, representing Gécseg and Steinby's `ΣX`-trees `T_Σ(X)`
[GecsegSteinby1997]. Using `A.Symbol ⊕ T` keeps nullary operator symbols in `A` (which yield `[]`)
distinct from frontier leaves in `T` (which yield singleton words). -/
abbrev RankedAlphabet.withLeaves (A : RankedAlphabet.{v}) (T : Type u)
    [Fintype T] [DecidableEq T] : RankedAlphabet.{max v u} where
  Symbol := A.Symbol ⊕ T
  rank
    | .inl f => A.rank f
    | .inr _ => 0

/-- The yield (frontier word) of a `ΣX`-tree `t : RTree (A.withLeaves T)`
[GecsegSteinby1997, §14]:
- a frontier leaf `Sum.inr a` (`a : T`) yields `[a]`;
- an operator node `Sum.inl f` yields the left-to-right concatenation of its children's yields,
  so a nullary operator symbol (`A.rank f = 0`) yields the empty word `[]` (`ε`). -/
@[expose] def RTree.yield {A : RankedAlphabet.{v}} {T : Type u} [Fintype T] [DecidableEq T] :
    RTree (A.withLeaves T) → List T
  | .node (Sum.inr a) _ => [a]
  | .node (Sum.inl _) children => (List.ofFn fun i => (children i).yield).flatten

@[simp] theorem RTree.yield_leaf {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] (a : T) (children : Fin 0 → RTree (A.withLeaves T)) :
    (RTree.node (A := A.withLeaves T) (Sum.inr a) children).yield = [a] := rfl

@[simp] theorem RTree.yield_node {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] (f : A.Symbol)
    (children : Fin (A.rank f) → RTree (A.withLeaves T)) :
    (RTree.node (A := A.withLeaves T) (Sum.inl f) children).yield =
      (List.ofFn fun i => (children i).yield).flatten := rfl

/-- Every nullary operator symbol (`A.rank f = 0`) contributes the empty word `[]` (`ε`) to the
yield [GecsegSteinby1997, §14]. -/
theorem RTree.yield_nullary {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] {f : A.Symbol} (hf : A.rank f = 0)
    (children : Fin (A.rank f) → RTree (A.withLeaves T)) :
    (RTree.node (A := A.withLeaves T) (Sum.inl f) children).yield = [] := by
  rw [yield_node]
  have hnil : (List.ofFn fun i => (children i).yield) = [] :=
    List.eq_nil_of_length_eq_zero (by simp [hf])
  rw [hnil, List.flatten_nil]

/-- If a ranked alphabet `A` has no nullary symbols (`0 < A.rank f` for all `f`), then every
`ΣX`-tree over `A` and `T` has a nonempty yield. -/
theorem RTree.yield_ne_nil_of_pos_rank {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] (hpos : ∀ f : A.Symbol, 0 < A.rank f)
    (t : RTree (A.withLeaves T)) : t.yield ≠ [] := by
  induction t with
  | node s children ih =>
    cases s with
    | inr a => simp
    | inl f =>
      intro h
      have h0 : (children ⟨0, hpos f⟩).yield ∈ List.ofFn fun i => (children i).yield :=
        List.mem_ofFn.mpr ⟨⟨0, hpos f⟩, rfl⟩
      exact ih ⟨0, hpos f⟩ (List.flatten_eq_nil_iff.mp h _ h0)

/-- The word language obtained by taking the yields of all trees in `K`
[GecsegSteinby1997, §14]. -/
@[expose] def yieldLanguage {A : RankedAlphabet.{v}} {T : Type u} [Fintype T] [DecidableEq T]
    (K : Set (RTree (A.withLeaves T))) : Language T :=
  RTree.yield '' K

@[simp] theorem mem_yieldLanguage_iff {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] {K : Set (RTree (A.withLeaves T))} {w : List T} :
    w ∈ yieldLanguage K ↔ ∃ t ∈ K, t.yield = w := Iff.rfl

/-! ### Recognizable Tree Languages Have Context-Free Yields (Proposition 14.3) -/

private theorem derives_ofFn_flatten {T : Type u} {g : ContextFreeGrammar T} :
    ∀ {n : ℕ} (s : Fin n → Symbol T g.NT) (ws : Fin n → List T),
      (∀ i, g.Derives [s i] ((ws i).map .terminal)) →
      g.Derives (List.ofFn s) ((List.ofFn ws).flatten.map .terminal)
  | 0, _, _, _ => by simp [ContextFreeGrammar.Derives.refl]
  | _ + 1, s, ws, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.map_append]
    exact ContextFreeGrammar.Derives.append (u := [s 0]) (v := List.ofFn fun i => s i.succ)
      (h 0) (derives_ofFn_flatten (fun i => s i.succ) (fun i => ws i.succ) fun i => h i.succ)

/-- Computable context-free grammar whose generated language is `yieldLanguage N.language`
[GecsegSteinby1997, §14, Proposition 14.3].
The nonterminals are `Option N.State` with fresh start symbol `none`, start rules
`none → [some q]` for `q ∈ N.accept`, leaf rules `some q → [a]` for `q ∈ N.delta (.inr a) _`, and
operator rules `some q → some (qs 0) ⋯ some (qs (k - 1))` for `q ∈ N.delta (.inl f) qs` (which
become `ε`-rules `some q → []` when `A.rank f = 0`). -/
abbrev NFTA.toCFG {A : RankedAlphabet.{v}} {T : Type u} [Fintype T] [DecidableEq T]
    (N : NFTA (A.withLeaves T)) : ContextFreeGrammar T where
  NT := Option N.State
  initial := none
  rules :=
    (N.accept.image fun q => ⟨none, [.nonterminal (some q)]⟩) ∪
    (Finset.univ.biUnion fun a : T =>
      (N.delta (Sum.inr a) Fin.elim0).image fun q => ⟨some q, [.terminal a]⟩) ∪
    (Finset.univ.biUnion fun f : A.Symbol =>
      Finset.univ.biUnion fun qs : Fin (A.rank f) → N.State =>
        (N.delta (Sum.inl f) qs).image fun q =>
          ⟨some q, List.ofFn fun i => .nonterminal (some (qs i))⟩)

private theorem NFTA.mem_toCFG_rules_iff {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] (N : NFTA (A.withLeaves T))
    (r : ContextFreeRule T (Option N.State)) :
    r ∈ N.toCFG.rules ↔
      (∃ q ∈ N.accept, r = ⟨none, [.nonterminal (some q)]⟩) ∨
      (∃ (a : T) (q : N.State), q ∈ N.delta (Sum.inr a) Fin.elim0 ∧
        r = ⟨some q, [.terminal a]⟩) ∨
      (∃ (f : A.Symbol) (qs : Fin (A.rank f) → N.State) (q : N.State),
        q ∈ N.delta (Sum.inl f) qs ∧
        r = ⟨some q, List.ofFn fun i => .nonterminal (some (qs i))⟩) := by
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
    true_and, or_assoc]
  refine or_congr (exists_congr fun _ => and_congr_right fun _ => eq_comm)
    (or_congr (exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => eq_comm)
      (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr_right fun _ => eq_comm))

private theorem NFTA.derives_toCFG_of_reaches {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] (N : NFTA (A.withLeaves T)) {t : RTree (A.withLeaves T)}
    {q : N.State} (h : N.Reaches t q) :
    N.toCFG.Derives [.nonterminal (some q)] (t.yield.map .terminal) := by
  induction h with
  | node s children qs q _ hstep ih =>
    cases s with
    | inr a =>
      have hqs : qs = Fin.elim0 := funext fun i => i.elim0
      have hr : ⟨some q, [.terminal a]⟩ ∈ N.toCFG.rules :=
        (N.mem_toCFG_rules_iff _).mpr (.inr (.inl ⟨a, q, hqs ▸ hstep, rfl⟩))
      exact (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩).single
    | inl f =>
      let r : ContextFreeRule T (Option N.State) :=
        ⟨some q, List.ofFn fun i => .nonterminal (some (qs i))⟩
      have hr : r ∈ N.toCFG.rules :=
        (N.mem_toCFG_rules_iff _).mpr (.inr (.inr ⟨f, qs, q, hstep, rfl⟩))
      have hprod : N.toCFG.Produces [.nonterminal (some q)] r.output :=
        ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨r, hr, rfl, rfl⟩
      exact hprod.trans_derives (derives_ofFn_flatten _ (fun i => (children i).yield) ih)

private inductive NFTA.SententialRealizes {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] (N : NFTA (A.withLeaves T)) :
    List (Symbol T (Option N.State)) → List T → Prop
  | nil : SententialRealizes N [] []
  | terminal (a : T) {u : List (Symbol T (Option N.State))} {w : List T} :
      SententialRealizes N u w → SententialRealizes N (.terminal a :: u) (a :: w)
  | state (q : N.State) (t : RTree (A.withLeaves T)) (ht : N.Reaches t q)
      {u : List (Symbol T (Option N.State))} {w : List T} :
      SententialRealizes N u w →
      SententialRealizes N (.nonterminal (some q) :: u) (t.yield ++ w)

private theorem NFTA.SententialRealizes.of_map_terminal {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] {N : NFTA (A.withLeaves T)} (w : List T) :
    N.SententialRealizes (w.map .terminal) w := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact .terminal a ih

private theorem NFTA.SententialRealizes.append {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] {N : NFTA (A.withLeaves T)}
    {u₁ u₂ : List (Symbol T (Option N.State))} {w₁ w₂ : List T}
    (h₁ : N.SententialRealizes u₁ w₁) (h₂ : N.SententialRealizes u₂ w₂) :
    N.SententialRealizes (u₁ ++ u₂) (w₁ ++ w₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | terminal a _ ih => exact .terminal a ih
  | state q t ht _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .state q t ht ih

private theorem NFTA.SententialRealizes.append_inv {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] {N : NFTA (A.withLeaves T)}
    {u₁ u₂ : List (Symbol T (Option N.State))} {w : List T}
    (h : N.SententialRealizes (u₁ ++ u₂) w) :
    ∃ w₁ w₂, w = w₁ ++ w₂ ∧ N.SententialRealizes u₁ w₁ ∧ N.SententialRealizes u₂ w₂ := by
  induction u₁ generalizing w with
  | nil => exact ⟨[], w, rfl, .nil, h⟩
  | cons s u₁ ih =>
    cases h with
    | terminal a h' =>
      obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := ih h'
      exact ⟨a :: w₁, w₂, rfl, .terminal a h₁, h₂⟩
    | state q t ht h' =>
      obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := ih h'
      exact ⟨t.yield ++ w₁, w₂, (List.append_assoc _ _ _).symm, .state q t ht h₁, h₂⟩

private theorem NFTA.SententialRealizes.of_ofFn {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] {N : NFTA (A.withLeaves T)} :
    ∀ {n : ℕ} {qs : Fin n → N.State} {w : List T},
      N.SententialRealizes (List.ofFn fun i => .nonterminal (some (qs i))) w →
      ∃ ch : Fin n → RTree (A.withLeaves T),
        (∀ i, N.Reaches (ch i) (qs i)) ∧ (List.ofFn fun i => (ch i).yield).flatten = w
  | 0, _, _, h => by
    cases h
    exact ⟨Fin.elim0, fun i => i.elim0, rfl⟩
  | _ + 1, qs, w, h => by
    rw [List.ofFn_succ] at h
    cases h with
    | state _ t ht htail =>
      obtain ⟨ch, hch, hflat⟩ := of_ofFn htail
      refine ⟨Fin.cases t ch, Fin.cases ht hch, ?_⟩
      simp [List.ofFn_succ, hflat]

private theorem NFTA.sententialRealizes_of_derives {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] (N : NFTA (A.withLeaves T))
    {u : List (Symbol T (Option N.State))} {w : List T}
    (hno : ∀ s ∈ u, s ≠ .nonterminal none)
    (hder : N.toCFG.Derives u (w.map .terminal)) :
    N.SententialRealizes u w := by
  induction hder using Relation.ReflTransGen.head_induction_on with
  | refl => exact .of_map_terminal w
  | head hp _ ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    have hr_ne : r.input ≠ none := fun hnone =>
      hno (.nonterminal r.input) (by simp) (congrArg Symbol.nonterminal hnone)
    have hno_out : ∀ s ∈ r.output, s ≠ .nonterminal none := by
      rcases (N.mem_toCFG_rules_iff r).mp hr with
        ⟨s, _, rfl⟩ | ⟨a, s, _, rfl⟩ | ⟨f, qs, s, _, rfl⟩
      · exact absurd rfl hr_ne
      · intro sym hsym
        rcases List.mem_singleton.mp hsym with rfl
        simp
      · intro sym hsym
        rcases List.mem_ofFn.mp hsym with ⟨i, rfl⟩
        simp
    have hno' : ∀ s ∈ p ++ r.output ++ q, s ≠ .nonterminal none := by
      intro s hs
      simp only [List.mem_append] at hs
      rcases hs with (hs | hs) | hs
      · exact hno s (List.mem_append_left _ (List.mem_append_left _ hs))
      · exact hno_out s hs
      · exact hno s (List.mem_append_right _ hs)
    obtain ⟨w₁₂, w₃, rfl, h₁₂, hq_r⟩ := (ih hno').append_inv
    obtain ⟨w₁, w₂, rfl, hp_r, hr_r⟩ := h₁₂.append_inv
    have htree : ∃ q₀ : N.State, r.input = some q₀ ∧
        ∃ t : RTree (A.withLeaves T), N.Reaches t q₀ ∧ t.yield = w₂ := by
      rcases (N.mem_toCFG_rules_iff r).mp hr with
        ⟨s, _, rfl⟩ | ⟨a, s, hstep, rfl⟩ | ⟨f, qs, s, hstep, rfl⟩
      · exact absurd rfl hr_ne
      · cases hr_r with
        | terminal _ hnil =>
          cases hnil
          exact ⟨s, rfl, .node (Sum.inr a) Fin.elim0,
            .node (Sum.inr a) Fin.elim0 Fin.elim0 s (fun i => i.elim0) hstep, rfl⟩
      · obtain ⟨ch, hch, hflat⟩ := hr_r.of_ofFn
        have hreach : N.Reaches (.node (Sum.inl f) ch) s :=
          @NFTA.Reaches.node _ N (Sum.inl f) ch qs s hch hstep
        exact ⟨s, rfl, .node (Sum.inl f) ch, hreach, hflat⟩
    obtain ⟨q₀, hq₀, t, ht, rfl⟩ := htree
    rw [hq₀, List.append_assoc, List.append_assoc, List.singleton_append]
    exact hp_r.append (.state q₀ t ht hq_r)

/-- **Proposition 14.3 (automaton form)** [GecsegSteinby1997, Vol. III, Ch. 1, §14, p. 33]:
the context-free grammar `N.toCFG` generates the exact yield language of `N`. -/
@[simp] theorem NFTA.language_toCFG {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] (N : NFTA (A.withLeaves T)) :
    N.toCFG.language = yieldLanguage N.language := by
  ext w
  rw [ContextFreeGrammar.mem_language_iff, mem_yieldLanguage_iff]
  constructor
  · intro hder
    rcases ContextFreeGrammar.derives_nonterminal_iff.mp hder with hEq | ⟨r, hr, hinput, htail⟩
    · cases w <;> simp at hEq
    · rcases (N.mem_toCFG_rules_iff r).mp hr with
        ⟨q, hq, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · have hreal := N.sententialRealizes_of_derives (by simp) htail
        cases hreal with
        | state _ t ht hnil =>
          cases hnil
          exact ⟨t, ⟨q, hq, ht⟩, by simp⟩
      · cases hinput
      · cases hinput
  · rintro ⟨t, ⟨q, hq, ht⟩, rfl⟩
    have hr : ⟨none, [.nonterminal (some q)]⟩ ∈ N.toCFG.rules :=
      (N.mem_toCFG_rules_iff _).mpr (.inl ⟨q, hq, rfl⟩)
    have hprod : N.toCFG.Produces [.nonterminal none] [.nonterminal (some q)] :=
      ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩
    exact hprod.trans_derives (N.derives_toCFG_of_reaches ht)

/-- **Proposition 14.3** [GecsegSteinby1997, Vol. III, Ch. 1, §14, p. 33]:
the yield of every recognizable (regular) tree language over a finite ranked alphabet `A` and
finite frontier alphabet `T` is a context-free word language. -/
theorem IsRegular.isContextFree_yieldLanguage {A : RankedAlphabet.{v}} {T : Type u}
    [Fintype T] [DecidableEq T] {K : Set (RTree (A.withLeaves T))} (hK : IsRegular K) :
    (yieldLanguage K).IsContextFree := by
  rcases (isRegular_iff_exists_nfta K).mp hK with ⟨N, rfl⟩
  exact ⟨N.toCFG, N.language_toCFG⟩

/-! ### Production Trees, CFG Derivations, and Proposition 14.2 -/

/-- The finite ranked alphabet of productions of a context-free grammar `g`, where each rule
`r ∈ g.rules` has rank `r.output.length` (so `ε`-rules are nullary operator symbols of rank `0`)
[GecsegSteinby1997, §14]. -/
abbrev ruleAlphabet {T : Type u} [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] : RankedAlphabet.{u} where
  Symbol := { r // r ∈ g.rules }
  rank r := r.val.output.length

/-- `IsDerivationTree g s t` holds when `t : RTree ((ruleAlphabet g).withLeaves T)` is a valid
production (derivation) tree of `g` rooted at the grammar symbol `s : Symbol T g.NT`:
- a terminal symbol `.terminal a` is witnessed by the frontier leaf `.node (Sum.inr a) _`;
- a nonterminal symbol `.nonterminal A` is witnessed by a production node `.node (Sum.inl r) ch`
  with `r.val.input = A` whose `i`-th child is a derivation tree for `r.val.output[i]` (with `0`
  children when `r` is an `ε`-rule). -/
inductive IsDerivationTree {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    Symbol T g.NT → RTree ((ruleAlphabet g).withLeaves T) → Prop
  /-- A frontier leaf `a` is a derivation tree for `.terminal a`. -/
  | terminal (a : T) (children : Fin 0 → RTree ((ruleAlphabet g).withLeaves T)) :
      IsDerivationTree g (.terminal a) (.node (Sum.inr a) children)
  /-- A rule node `r` with child derivation trees matching `r.output` is a derivation tree for
  `.nonterminal r.input`. -/
  | rule (r : { r // r ∈ g.rules })
      (children : Fin r.val.output.length → RTree ((ruleAlphabet g).withLeaves T))
      (hchildren : ∀ i : Fin r.val.output.length,
        IsDerivationTree g r.val.output[i] (children i)) :
      IsDerivationTree g (.nonterminal r.val.input) (.node (Sum.inl r) children)

@[simp] theorem isDerivationTree_leaf_iff {T : Type u} [Fintype T] [DecidableEq T]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {s : Symbol T g.NT} {a : T}
    {children : Fin 0 → RTree ((ruleAlphabet g).withLeaves T)} :
    IsDerivationTree g s (.node (Sum.inr a) children) ↔ s = .terminal a :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .terminal a children⟩

@[simp] theorem isDerivationTree_rule_iff {T : Type u} [Fintype T] [DecidableEq T]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {s : Symbol T g.NT}
    {r : { r // r ∈ g.rules }}
    {children : Fin r.val.output.length → RTree ((ruleAlphabet g).withLeaves T)} :
    IsDerivationTree g s (.node (Sum.inl r) children) ↔
      s = .nonterminal r.val.input ∧
        ∀ i : Fin r.val.output.length, IsDerivationTree g r.val.output[i] (children i) :=
  ⟨fun h => by cases h with | rule _ _ hch => exact ⟨rfl, hch⟩,
    fun ⟨hs, hch⟩ => hs ▸ .rule r children hch⟩

/-- Every derivation tree for `s` yields a terminal word derivable from `[s]` in `g`. -/
theorem IsDerivationTree.derives {T : Type u} [Fintype T] [DecidableEq T]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {s : Symbol T g.NT}
    {t : RTree ((ruleAlphabet g).withLeaves T)} (ht : IsDerivationTree g s t) :
    g.Derives [s] (t.yield.map .terminal) := by
  induction ht with
  | terminal a _ => exact .refl _
  | rule r children _ ih =>
    have hprod : g.Produces [.nonterminal r.val.input] r.val.output :=
      ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨r.val, r.property, rfl, rfl⟩
    have hch := derives_ofFn_flatten (fun i : Fin r.val.output.length => r.val.output[i])
      (fun i => (children i).yield) ih
    have hofFn : (List.ofFn fun i : Fin r.val.output.length => r.val.output[i]) = r.val.output := by
      refine List.ext_getElem (by simp) fun i h₁ _ => by simp
    rw [hofFn] at hch
    exact hprod.trans_derives hch

private inductive DerivationForest {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    List (Symbol T g.NT) → List T → Prop
  | nil : DerivationForest g [] []
  | cons {s : Symbol T g.NT} {t : RTree ((ruleAlphabet g).withLeaves T)}
      (ht : IsDerivationTree g s t) {u : List (Symbol T g.NT)} {w : List T} :
      DerivationForest g u w → DerivationForest g (s :: u) (t.yield ++ w)

private theorem DerivationForest.of_map_terminal {T : Type u} [Fintype T] [DecidableEq T]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] (w : List T) :
    DerivationForest g (w.map .terminal) w := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact .cons (.terminal a Fin.elim0) ih

private theorem DerivationForest.append {T : Type u} [Fintype T] [DecidableEq T]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {u₁ u₂ : List (Symbol T g.NT)}
    {w₁ w₂ : List T} (h₁ : DerivationForest g u₁ w₁) (h₂ : DerivationForest g u₂ w₂) :
    DerivationForest g (u₁ ++ u₂) (w₁ ++ w₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons ht _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .cons ht ih

private theorem DerivationForest.append_inv {T : Type u} [Fintype T] [DecidableEq T]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {u₁ u₂ : List (Symbol T g.NT)} {w : List T}
    (h : DerivationForest g (u₁ ++ u₂) w) :
    ∃ w₁ w₂, w = w₁ ++ w₂ ∧ DerivationForest g u₁ w₁ ∧ DerivationForest g u₂ w₂ := by
  induction u₁ generalizing w with
  | nil => exact ⟨[], w, rfl, .nil, h⟩
  | cons s u₁ ih =>
    cases h with
    | cons ht h' =>
      obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := ih h'
      exact ⟨_ ++ w₁, w₂, (List.append_assoc _ _ _).symm, .cons ht h₁, h₂⟩

private theorem DerivationForest.to_fin {T : Type u} [Fintype T] [DecidableEq T]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {u : List (Symbol T g.NT)} {w : List T}
    (h : DerivationForest g u w) :
    ∃ ch : Fin u.length → RTree ((ruleAlphabet g).withLeaves T),
      (∀ i : Fin u.length, IsDerivationTree g u[i] (ch i)) ∧
      (List.ofFn fun i => (ch i).yield).flatten = w := by
  induction h with
  | nil => exact ⟨Fin.elim0, fun i => i.elim0, rfl⟩
  | cons ht _ ih =>
    obtain ⟨ch, hch, hflat⟩ := ih
    refine ⟨Fin.cases _ ch, Fin.cases ht hch, ?_⟩
    simp [List.ofFn_succ, hflat]

private theorem DerivationForest.of_derives {T : Type u} [Fintype T] [DecidableEq T]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {u : List (Symbol T g.NT)} {w : List T}
    (h : g.Derives u (w.map .terminal)) :
    DerivationForest g u w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .of_map_terminal w
  | head hp _ ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    obtain ⟨w₁₂, w₃, rfl, h₁₂, hq_f⟩ := ih.append_inv
    obtain ⟨w₁, w₂, rfl, hp_f, hr_f⟩ := h₁₂.append_inv
    obtain ⟨ch, hch, hflat⟩ := hr_f.to_fin
    have ht : IsDerivationTree g (.nonterminal r.input) (.node (Sum.inl ⟨r, hr⟩) ch) :=
      .rule ⟨r, hr⟩ ch hch
    have hy : (RTree.node (A := (ruleAlphabet g).withLeaves T) (Sum.inl ⟨r, hr⟩) ch).yield = w₂ :=
      hflat
    rw [List.append_assoc, List.append_assoc, List.singleton_append, ← hy]
    exact hp_f.append (.cons ht hq_f)

/-- **Production-tree and CFG derivation bridge**: a symbol `s` derives a terminal word `w` in `g`
if and only if there exists a derivation tree for `s` whose yield is `w` (uniformly covering
terminal leaves, internal rules, unit rules, and `ε`-rules). -/
theorem derives_iff_exists_isDerivationTree {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] (s : Symbol T g.NT) (w : List T) :
    g.Derives [s] (w.map .terminal) ↔
      ∃ t : RTree ((ruleAlphabet g).withLeaves T), IsDerivationTree g s t ∧ t.yield = w := by
  constructor
  · intro h
    cases DerivationForest.of_derives h with
    | cons ht hnil =>
      cases hnil
      exact ⟨_, ht, by simp⟩
  · rintro ⟨t, ht, rfl⟩
    exact ht.derives

/-- The tree language of derivation trees of `g` rooted at `g.initial`
[GecsegSteinby1997, §14]. -/
@[expose] def derivationTrees {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    Set (RTree ((ruleAlphabet g).withLeaves T)) :=
  { t | IsDerivationTree g (.nonterminal g.initial) t }

/-- The yield of `derivationTrees g` is `g.language` [GecsegSteinby1997, §14]. -/
@[simp] theorem yieldLanguage_derivationTrees {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    yieldLanguage (derivationTrees g) = g.language := by
  ext w
  simp [ContextFreeGrammar.mem_language_iff, derives_iff_exists_isDerivationTree,
    derivationTrees]

/-- **Recognizability of derivation trees** [GecsegSteinby1997, §14, Proposition 14.2]:
the set of derivation trees of any context-free grammar `g` over a finite alphabet `T` is a
regular (recognizable) tree language, witnessed directly by a bottom-up deterministic finite tree
automaton whose states track active nonterminals and terminals of `g` (without requiring `g.NT` to
be finite). -/
theorem isRegular_derivationTrees {T : Type u} [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    IsRegular (derivationTrees g) := by
  classical
  let symSet : Finset (Symbol T g.NT) :=
    insert (.nonterminal g.initial)
      ((Finset.univ.image Symbol.terminal) ∪
        g.rules.biUnion fun r => insert (.nonterminal r.input) r.output.toFinset)
  have hinit : Symbol.nonterminal g.initial ∈ symSet := Finset.mem_insert_self _ _
  have hterm (a : T) : Symbol.terminal a ∈ symSet :=
    Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have hinput {r} (hr : r ∈ g.rules) : Symbol.nonterminal r.input ∈ symSet :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_self _ _⟩))
  have hout {r} (hr : r ∈ g.rules) {s} (hs : s ∈ r.output) : s ∈ symSet :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_of_mem (List.mem_toFinset.mpr hs)⟩))
  let e : { s // s ∈ symSet } ≃ Fin (Fintype.card { s // s ∈ symSet }) := Fintype.equivFin _
  let enc (s : Symbol T g.NT) : Option (Fin (Fintype.card { s // s ∈ symSet })) :=
    if hs : s ∈ symSet then some (e ⟨s, hs⟩) else none
  have henc_inj (s₁ s₂ : Symbol T g.NT) (hEq : enc s₁ = enc s₂) (hne : enc s₁ ≠ none) :
      s₁ = s₂ := by
    simp only [enc] at hEq hne
    split_ifs at hEq hne
    · exact congrArg Subtype.val (e.injective (Option.some.inj hEq))
    · exact (hne rfl).elim
  let M : TreeAutomaton ((ruleAlphabet g).withLeaves T) :=
    { State := Option (Fin (Fintype.card { s // s ∈ symSet }))
      delta := fun sym qs =>
        match sym with
        | .inr a => enc (.terminal a)
        | .inl r =>
            if ∀ i : Fin r.val.output.length, qs i = enc r.val.output[i] then
              enc (.nonterminal r.val.input)
            else none
      accept := { enc (.nonterminal g.initial) } }
  have heval (t : RTree ((ruleAlphabet g).withLeaves T)) (s : Symbol T g.NT) (hs : enc s ≠ none) :
      M.eval t = enc s ↔ IsDerivationTree g s t := by
    induction t generalizing s with
    | node sym children ih =>
      cases sym with
      | inr a =>
        change enc (.terminal a) = enc s ↔ IsDerivationTree g s (.node (Sum.inr a) children)
        rw [isDerivationTree_leaf_iff]
        exact ⟨fun h => (henc_inj _ _ h (by simp [enc, hterm a])).symm, fun h => h ▸ rfl⟩
      | inl r =>
        have hch_iff (i : Fin r.val.output.length) :
            M.eval (children i) = enc r.val.output[i] ↔
              IsDerivationTree g r.val.output[i] (children i) :=
          ih i r.val.output[i] (by simp [enc, hout r.property (List.getElem_mem i.isLt)])
        simp only [TreeAutomaton.eval_node, M]
        rw [isDerivationTree_rule_iff]
        split_ifs with hcond
        · exact ⟨fun h => ⟨(henc_inj _ _ h (by simp [enc, hinput r.property])).symm,
            fun i => (hch_iff i).mp (hcond i)⟩, fun ⟨h, _⟩ => h ▸ rfl⟩
        · exact ⟨fun h => absurd h.symm hs,
            fun ⟨_, hch⟩ => absurd (fun i => (hch_iff i).mpr (hch i)) hcond⟩
  refine ⟨M, Set.ext fun t => ?_⟩
  change M.eval t ∈ ({ enc (.nonterminal g.initial) } : Finset _) ↔
    IsDerivationTree g (.nonterminal g.initial) t
  rw [Finset.mem_singleton]
  exact heval t (.nonterminal g.initial) (by simp [enc, hinit])

/-- **Proposition 14.2** [GecsegSteinby1997, Vol. III, Ch. 1, §14, p. 33]:
every context-free language over a finite alphabet `T` is the yield of a recognizable (regular)
tree language over `A.withLeaves T` for some finite ranked alphabet `A`. -/
theorem exists_isRegular_yieldLanguage_of_isContextFree {T : Type u} [Fintype T] [DecidableEq T]
    {L : Language T} (hL : L.IsContextFree) :
    ∃ (A : RankedAlphabet.{u}) (K : Set (RTree (A.withLeaves T))),
      IsRegular K ∧ yieldLanguage K = L := by
  classical
  rcases hL with ⟨g, rfl⟩
  exact ⟨ruleAlphabet g, derivationTrees g, isRegular_derivationTrees g,
    yieldLanguage_derivationTrees g⟩

/-- **Context-free languages as yields of recognizable tree languages**
[GecsegSteinby1997, Vol. III, Ch. 1, §14, Propositions 14.2–14.3, p. 33]:
a word language `L : Language T` over a finite alphabet `T` is context-free if and only if it is
the yield of some recognizable (regular) `ΣX`-tree language over `A.withLeaves T` for a finite
ranked alphabet `A`. -/
theorem isContextFree_iff_exists_isRegular_yield {T : Type u} [Fintype T] [DecidableEq T]
    (L : Language T) :
    L.IsContextFree ↔
      ∃ (A : RankedAlphabet.{u}) (K : Set (RTree (A.withLeaves T))),
        IsRegular K ∧ yieldLanguage K = L :=
  ⟨exists_isRegular_yieldLanguage_of_isContextFree,
    fun ⟨_, _, hK, hEq⟩ => hEq ▸ hK.isContextFree_yieldLanguage⟩

/-! ### Boundary Witnesses -/

-- Witness 1: nullary operator symbol vs frontier leaf, plus binary combination.
private example :
    let A : RankedAlphabet.{0} := { Symbol := Bool, rank := fun b => if b then 2 else 0 }
    let c : RTree (A.withLeaves Bool) := .node (Sum.inl false) Fin.elim0
    let a : RTree (A.withLeaves Bool) := .node (Sum.inr true) Fin.elim0
    let t : RTree (A.withLeaves Bool) := .node (Sum.inl true) ![a, c]
    c.yield = [] ∧ a.yield = [true] ∧ t.yield = [true] := by
  refine ⟨rfl, rfl, rfl⟩

-- Witness 2: `{[]}` over the empty terminal alphabet `Empty` IS the yield of a regular tree
-- language (via a nullary operator symbol), whereas nullary-free alphabets never yield `[]`.
private example :
    (∃ (A : RankedAlphabet.{0}) (K : Set (RTree (A.withLeaves Empty))),
      IsRegular K ∧ yieldLanguage K = ({[]} : Language Empty)) ∧
    (∀ (A : RankedAlphabet.{0}) (_ : ∀ f : A.Symbol, 0 < A.rank f)
      (K : Set (RTree (A.withLeaves Empty))), [] ∉ yieldLanguage K) := by
  refine ⟨?_, fun A hpos K ⟨t, _, ht⟩ => RTree.yield_ne_nil_of_pos_rank hpos t ht⟩
  refine (isContextFree_iff_exists_isRegular_yield ({[]} : Language Empty)).mp ?_
  refine ⟨⟨Unit, (), {⟨(), []⟩}⟩, Language.ext fun w => ?_⟩
  rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff]
  change (_ ∨ _) ↔ w = []
  constructor
  · rintro (h | ⟨r, hr, _, hd⟩)
    · cases w <;> simp at h
    · obtain rfl := Finset.mem_singleton.mp hr
      have hnil := (ContextFreeGrammar.derives_map_terminal_iff (w := [])).mp hd
      exact List.map_eq_nil_iff.mp hnil
  · rintro rfl
    exact .inr ⟨⟨(), []⟩, Finset.mem_singleton_self _, rfl, .refl _⟩

-- Witness 3: CFG with `S → a S b | ε` accepts `[]` and `[true, false]` via `derivationTrees`
-- and rejects `[false, true]`.
private example :
    let g : ContextFreeGrammar Bool :=
      { NT := Unit
        initial := ()
        rules := {⟨(), []⟩, ⟨(), [.terminal true, .nonterminal (), .terminal false]⟩} }
    [] ∈ yieldLanguage (derivationTrees g) ∧
    [true, false] ∈ yieldLanguage (derivationTrees g) ∧
    [false, true] ∉ yieldLanguage (derivationTrees g) := by
  intro g
  rw [yieldLanguage_derivationTrees]
  refine ⟨?_, ?_, ?_⟩
  · rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff]
    exact .inr ⟨⟨(), []⟩, by simp [g], rfl, .refl _⟩
  · rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff]
    refine .inr ⟨⟨(), [.terminal true, .nonterminal (), .terminal false]⟩,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl, ?_⟩
    have hε : g.Derives [.nonterminal ()] [] :=
      ((ContextFreeGrammar.produces_nonterminal_iff (g := g)).mpr
        ⟨⟨(), []⟩, Finset.mem_insert_self _ _, rfl, rfl⟩).single
    exact (hε.append_left [.terminal true]).append_right [.terminal false]
  · intro h
    rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff] at h
    rcases h with h | ⟨r, hr, _, hd⟩
    · simp at h
    · simp only [g, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · have hnil := (ContextFreeGrammar.derives_map_terminal_iff (w := [])).mp hd
        simp at hnil
      · obtain ⟨x, y, hx, -, hxy⟩ :=
          (show g.Derives ([.terminal true] ++ [.nonterminal (), .terminal false]) _
            from hd).append_split
        have hx' := (ContextFreeGrammar.derives_map_terminal_iff (w := [true])).mp hx
        simp only [hx', List.map_cons, List.cons_append, List.cons.injEq,
          Symbol.terminal.injEq] at hxy
        exact Bool.false_ne_true hxy.1

-- Witness 4: concrete `NFTA` accepting a nullary symbol (yield `[]`) and leaf `true` (yield
-- `[true]`), verified through `NFTA.language_toCFG`.
private example :
    let A : RankedAlphabet.{0} := { Symbol := Unit, rank := fun _ => 0 }
    let N : NFTA (A.withLeaves Bool) :=
      { State := Unit
        delta := fun sym _ =>
          match sym with
          | .inl () => {()}
          | .inr true => {()}
          | .inr false => ∅
        accept := {()} }
    [] ∈ N.toCFG.language ∧ [true] ∈ N.toCFG.language ∧ [false] ∉ N.toCFG.language := by
  intro A N
  rw [NFTA.language_toCFG]
  refine ⟨⟨.node (Sum.inl ()) Fin.elim0, ⟨(), Finset.mem_singleton_self _,
      @NFTA.Reaches.node _ N (Sum.inl ()) Fin.elim0 Fin.elim0 () (fun i => i.elim0)
        (Finset.mem_singleton_self _)⟩, rfl⟩,
    ⟨.node (Sum.inr true) Fin.elim0, ⟨(), Finset.mem_singleton_self _,
      @NFTA.Reaches.node _ N (Sum.inr true) Fin.elim0 Fin.elim0 () (fun i => i.elim0)
        (Finset.mem_singleton_self _)⟩, rfl⟩, ?_⟩
  rintro ⟨t, ⟨q, _, hreach⟩, hy⟩
  cases hreach with
  | node s children qs _ _ hstep =>
    cases s with
    | inl u =>
      cases u
      simp at hy
    | inr b => cases b <;> simp_all [N]

end Cslib.Automata.Tree
