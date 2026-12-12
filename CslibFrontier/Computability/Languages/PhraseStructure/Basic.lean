/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ControlledGrammar.Basic
public import CslibFrontier.Computability.Languages.PhraseStructure.Rewriting

/-!
# Phrase-structure and context-sensitive grammars

Extends the canonical `Cslib.Language.PhraseStructureGrammar` from
`CslibFrontier.Computability.Languages.ControlledGrammar.Basic` with the classical
Chomsky-hierarchy grammar classes and transformations from Mateescu and Salomaa,
*Aspects of Classical Language Theory* [MateescuSalomaa1997]:

* **Context-sensitive (type 1) grammars** (`IsContextSensitive`): rules `α X β → α u β` with
  `u ≠ []`, plus an optional rule `S → []` provided the start symbol `S` occurs on no right-hand
  side.
* **Length-increasing (monotonous) grammars** (`IsMonotonous`): rules `u → v` with `|u| ≤ |v|`,
  with the same `S → []` convention.
* **Kuroda normal form** (`IsKurodaNormalForm`): rules of the forms `A → a`, `A → B C`, and
  `A B → C D`.

Together with the embeddings `ContextFreeGrammar.toPhraseStructureGrammar` and
`Cslib.GrowingGrammar.toPhraseStructureGrammar` from `ControlledGrammar.Basic`, this establishes
`CF ⊆ L₀` and `GCSL ⊆ Monotonous ⊆ L₀`.

## Main definitions

* `Symbol.equivSum`: equivalence between `Symbol T N` and `T ⊕ N`.
* `Cslib.Language.PhraseStructureGrammar.IsContextSensitiveRule`,
  `Cslib.Language.PhraseStructureGrammar.IsContextSensitive`,
  `Cslib.Language.PhraseStructureGrammar.IsMonotonous`,
  `Cslib.Language.PhraseStructureGrammar.IsKurodaRule`,
  `Cslib.Language.PhraseStructureGrammar.IsKurodaNormalForm`: type-1, monotonous, and Kuroda
  predicates.
* `Cslib.Language.PhraseStructureGrammar.usedTerminals`,
  `Cslib.Language.PhraseStructureGrammar.usedNonterminals`: finite sets of terminals and
  nonterminals occurring in a grammar.
* `Language.IsType0`, `Language.IsContextSensitive`, `Language.IsMonotonous`:
  the corresponding language families.
* `Cslib.Language.PhraseStructureGrammar.startSeparated`,
  `Cslib.Language.PhraseStructureGrammar.withoutNil`,
  `Cslib.Language.PhraseStructureGrammar.addNilRule`,
  `Cslib.Language.PhraseStructureGrammar.terminalSeparated`,
  `Cslib.Language.PhraseStructureGrammar.reverse`,
  `Cslib.Language.PhraseStructureGrammar.union`: standard language-preserving grammar
  transformations.

## Main results

* `Language.IsContextFree.isType0`: every context-free language is type 0.
* `Cslib.GrowingGrammar.toPhraseStructureGrammar_isMonotonous`: every growing grammar is
  monotonous with the same language.
* `Cslib.Language.PhraseStructureGrammar.IsContextSensitive.isMonotonous`: every context-sensitive
  grammar is monotonous.
* `Cslib.Language.PhraseStructureGrammar.language_startSeparated`,
  `Cslib.Language.PhraseStructureGrammar.language_terminalSeparated`,
  `Cslib.Language.PhraseStructureGrammar.language_reverse`,
  `Cslib.Language.PhraseStructureGrammar.language_union`: language preservation for start
  separation, terminal separation, reversal, and disjoint union.
* `Language.IsType0.add`, `Language.IsContextSensitive.add`: closure under union.

## References

* [A. Mateescu and A. Salomaa, *Aspects of Classical Language Theory*, Handbook of Formal
  Languages, Vol. 1, Chapter 4, pp. 175–251][MateescuSalomaa1997]
-/

public section

/-- Equivalence between `Symbol T N` and `T ⊕ N`. -/
@[expose] def Symbol.equivSum {T N : Type*} : Symbol T N ≃ T ⊕ N where
  toFun
    | .terminal a => .inl a
    | .nonterminal n => .inr n
  invFun
    | .inl a => .terminal a
    | .inr n => .nonterminal n
  left_inv s := by cases s <;> rfl
  right_inv x := by cases x <;> rfl

namespace Cslib.Language.PhraseStructureGrammar

open Cslib.PostCorrespondence Relation

variable {T : Type*} (G : PhraseStructureGrammar T)

theorem derives_append_left {u v : List (Symbol T G.NT)} (h : G.Derives u v)
    (w : List (Symbol T G.NT)) : G.Derives (w ++ u) (w ++ v) :=
  reflTransGen_rewrites_append_left h w

theorem derives_append_right {u v : List (Symbol T G.NT)} (h : G.Derives u v)
    (w : List (Symbol T G.NT)) : G.Derives (u ++ w) (v ++ w) :=
  reflTransGen_rewrites_append_right h w

/-! ### Type-1, monotonous, and Kuroda predicates -/

/-- A rule is context-sensitive when it rewrites a single nonterminal `X` to a nonempty word `u`
inside matching left and right contexts `α` and `β` [MateescuSalomaa1997]. -/
@[expose] def IsContextSensitiveRule {NT : Type*} (d : Domino (Symbol T NT)) : Prop :=
  ∃ (α β u : List (Symbol T NT)) (X : NT),
    u ≠ [] ∧ d.top = α ++ [Symbol.nonterminal X] ++ β ∧ d.bottom = α ++ u ++ β

/-- A grammar is context-sensitive (type 1) if every rule is context-sensitive, except possibly
`S → []`, in which case the start symbol `S` occurs on no right-hand side [MateescuSalomaa1997]. -/
@[expose] def IsContextSensitive : Prop :=
  (∀ d ∈ G.rules, IsContextSensitiveRule d ∨ d = ⟨[Symbol.nonterminal G.initial], []⟩) ∧
  (⟨[Symbol.nonterminal G.initial], []⟩ ∈ G.rules →
    ∀ d ∈ G.rules, Symbol.nonterminal G.initial ∉ d.bottom)

/-- A grammar is length-increasing (monotonous) if every rule satisfies `|u| ≤ |v|`, except possibly
`S → []`, in which case the start symbol `S` occurs on no right-hand side [MateescuSalomaa1997]. -/
@[expose] def IsMonotonous : Prop :=
  (∀ d ∈ G.rules, d.top.length ≤ d.bottom.length ∨ d = ⟨[Symbol.nonterminal G.initial], []⟩) ∧
  (⟨[Symbol.nonterminal G.initial], []⟩ ∈ G.rules →
    ∀ d ∈ G.rules, Symbol.nonterminal G.initial ∉ d.bottom)

/-- A rule is in Kuroda normal form if it has the form `A → a`, `A → B C`, or `A B → C D`
[MateescuSalomaa1997]. -/
@[expose] def IsKurodaRule {NT : Type*} (d : Domino (Symbol T NT)) : Prop :=
  (∃ A a, d = ⟨[Symbol.nonterminal A], [Symbol.terminal a]⟩) ∨
  (∃ A B C, d = ⟨[Symbol.nonterminal A], [Symbol.nonterminal B, Symbol.nonterminal C]⟩) ∨
  (∃ A B C D,
    d = ⟨[Symbol.nonterminal A, Symbol.nonterminal B],
      [Symbol.nonterminal C, Symbol.nonterminal D]⟩)

/-- A grammar is in Kuroda normal form if every rule is in Kuroda normal form
[MateescuSalomaa1997]. -/
@[expose] def IsKurodaNormalForm : Prop :=
  ∀ d ∈ G.rules, IsKurodaRule d

/-- Every context-sensitive rule is length-nondecreasing. -/
theorem IsContextSensitiveRule.length_le {NT : Type*} {d : Domino (Symbol T NT)}
    (h : IsContextSensitiveRule d) : d.top.length ≤ d.bottom.length := by
  obtain ⟨α, β, u, X, hu, htop, hbot⟩ := h
  have hpos := List.length_pos_iff.mpr hu
  rw [htop, hbot]
  simp only [List.length_append, List.length_singleton]
  omega

/-- Mapping nonterminals preserves context-sensitive rules. -/
theorem IsContextSensitiveRule.mapNT {NT₁ NT₂ : Type*} {d : Domino (Symbol T NT₁)}
    (h : IsContextSensitiveRule d) (f : NT₁ → NT₂) :
    IsContextSensitiveRule (d.map (Symbol.mapNT f)) := by
  obtain ⟨α, β, u, X, hu, htop, hbot⟩ := h
  exact ⟨α.map (Symbol.mapNT f), β.map (Symbol.mapNT f), u.map (Symbol.mapNT f), f X,
    by simp [hu], by simp [Domino.map, htop], by simp [Domino.map, hbot]⟩

/-- Every context-sensitive grammar is monotonous. -/
theorem IsContextSensitive.isMonotonous {G : PhraseStructureGrammar T}
    (h : G.IsContextSensitive) : G.IsMonotonous :=
  ⟨fun d hd => (h.1 d hd).imp IsContextSensitiveRule.length_le id, h.2⟩

/-- Every grammar in Kuroda normal form is monotonous and has no erasing rules. -/
theorem IsKurodaNormalForm.length_le {G : PhraseStructureGrammar T}
    (h : G.IsKurodaNormalForm) {d : Domino (Symbol T G.NT)} (hd : d ∈ G.rules) :
    d.top.length ≤ d.bottom.length := by
  rcases h d hd with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp

theorem IsKurodaNormalForm.isMonotonous {G : PhraseStructureGrammar T}
    (h : G.IsKurodaNormalForm) : G.IsMonotonous :=
  ⟨fun d hd => .inl (h.length_le hd), fun hmem => by
    have := h.length_le hmem
    simp at this⟩

/-- A grammar whose rules are all length-nondecreasing cannot derive the empty word. -/
theorem nil_notMem_language_of_length_le
    (hlen : ∀ d ∈ G.rules, d.top.length ≤ d.bottom.length) : [] ∉ G.language := by
  have hmono : ∀ u v, G.Produces u v → u.length ≤ v.length := by
    rintro u v ⟨p, d, s, hd, rfl, rfl⟩
    have := hlen d hd
    simp only [List.length_append]
    omega
  intro hmem
  have hle : ∀ u v, G.Derives u v → u.length ≤ v.length := by
    intro u v huv
    induction huv with
    | refl => exact le_refl _
    | tail _ hstep ih => exact ih.trans (hmono _ _ hstep)
  have h0 := hle _ _ hmem
  simp at h0

/-! ### Used terminals and nonterminals -/

/-- The finite set of terminal symbols occurring in a grammar's rules. -/
@[expose] def usedTerminals [DecidableEq T] : Finset T :=
  G.rules.biUnion fun d =>
    ((d.top ++ d.bottom).filterMap fun s =>
      match s with | .terminal a => some a | .nonterminal _ => none).toFinset

/-- The finite set of nonterminals occurring in a grammar (including its start symbol). -/
@[expose] def usedNonterminals [DecidableEq G.NT] : Finset G.NT :=
  insert G.initial <|
    G.rules.biUnion fun d =>
      ((d.top ++ d.bottom).filterMap fun s =>
        match s with | .nonterminal n => some n | .terminal _ => none).toFinset

theorem mem_usedTerminals_of_rule_top [DecidableEq T] {d : Domino (Symbol T G.NT)}
    (hd : d ∈ G.rules) {a : T} (ha : Symbol.terminal a ∈ d.top) : a ∈ G.usedTerminals := by
  simp only [usedTerminals, Finset.mem_biUnion, List.mem_toFinset, List.mem_filterMap]
  exact ⟨d, hd, .terminal a, List.mem_append_left _ ha, rfl⟩

theorem mem_usedTerminals_of_rule_bottom [DecidableEq T] {d : Domino (Symbol T G.NT)}
    (hd : d ∈ G.rules) {a : T} (ha : Symbol.terminal a ∈ d.bottom) : a ∈ G.usedTerminals := by
  simp only [usedTerminals, Finset.mem_biUnion, List.mem_toFinset, List.mem_filterMap]
  exact ⟨d, hd, .terminal a, List.mem_append_right _ ha, rfl⟩

theorem mem_usedNonterminals_initial [DecidableEq G.NT] : G.initial ∈ G.usedNonterminals :=
  Finset.mem_insert_self _ _

theorem mem_usedNonterminals_of_rule_top [DecidableEq G.NT] {d : Domino (Symbol T G.NT)}
    (hd : d ∈ G.rules) {n : G.NT} (hn : Symbol.nonterminal n ∈ d.top) :
    n ∈ G.usedNonterminals := by
  simp only [usedNonterminals, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset,
    List.mem_filterMap]
  exact .inr ⟨d, hd, .nonterminal n, List.mem_append_left _ hn, rfl⟩

theorem mem_usedNonterminals_of_rule_bottom [DecidableEq G.NT] {d : Domino (Symbol T G.NT)}
    (hd : d ∈ G.rules) {n : G.NT} (hn : Symbol.nonterminal n ∈ d.bottom) :
    n ∈ G.usedNonterminals := by
  simp only [usedNonterminals, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset,
    List.mem_filterMap]
  exact .inr ⟨d, hd, .nonterminal n, List.mem_append_right _ hn, rfl⟩

theorem derives_usedTerminals [DecidableEq T] {u : List (Symbol T G.NT)}
    (h : G.Derives [Symbol.nonterminal G.initial] u) :
    ∀ a, Symbol.terminal a ∈ u → a ∈ G.usedTerminals := by
  induction h with
  | refl =>
    intro a ha
    simp at ha
  | tail _ hstep ih =>
    obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
    intro a ha
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact ih a (by simp [ha])
    · exact G.mem_usedTerminals_of_rule_bottom hd ha
    · exact ih a (by simp [ha])

theorem derives_usedNonterminals [DecidableEq G.NT] {u : List (Symbol T G.NT)}
    (h : G.Derives [Symbol.nonterminal G.initial] u) :
    ∀ n, Symbol.nonterminal n ∈ u → n ∈ G.usedNonterminals := by
  induction h with
  | refl =>
    intro n hn
    obtain rfl := Symbol.nonterminal.inj (List.mem_singleton.mp hn)
    exact G.mem_usedNonterminals_initial
  | tail _ hstep ih =>
    obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
    intro n hn
    simp only [List.mem_append] at hn
    rcases hn with (hn | hn) | hn
    · exact ih n (by simp [hn])
    · exact G.mem_usedNonterminals_of_rule_bottom hd hn
    · exact ih n (by simp [hn])

/-- Every phrase-structure grammar has an equivalent grammar with a finite nonterminal type
(preserving monotony). -/
theorem exists_finiteNT_equiv (G : PhraseStructureGrammar T) :
    ∃ G' : PhraseStructureGrammar T,
      Finite G'.NT ∧ G'.language = G.language ∧ (G.IsMonotonous → G'.IsMonotonous) := by
  classical
  let subNT := {n : G.NT // n ∈ G.usedNonterminals}
  let lift : Symbol T subNT → Symbol T G.NT := Symbol.mapNT Subtype.val
  let restrictSym (s : Symbol T G.NT) : Symbol T subNT :=
    match s with
    | .terminal a => .terminal a
    | .nonterminal n =>
      if h : n ∈ G.usedNonterminals then .nonterminal ⟨n, h⟩
      else .nonterminal ⟨G.initial, G.mem_usedNonterminals_initial⟩
  have hlift_rest : ∀ d ∈ G.rules, (d.map restrictSym).map lift = d := by
    intro d hd
    have hl : ∀ {l : List (Symbol T G.NT)},
        (∀ n, Symbol.nonterminal n ∈ l → n ∈ G.usedNonterminals) →
        (l.map restrictSym).map lift = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons s l ih =>
        rw [List.map_cons, List.map_cons, ih fun n hn => hl n (List.mem_cons_of_mem _ hn)]
        cases s with
        | terminal a => rfl
        | nonterminal n => simp [restrictSym, lift, hl n List.mem_cons_self]
    cases d with
    | mk t b =>
      simp only [Domino.map, Domino.mk.injEq]
      exact ⟨hl fun n hn => G.mem_usedNonterminals_of_rule_top hd hn,
        hl fun n hn => G.mem_usedNonterminals_of_rule_bottom hd hn⟩
  let G' : PhraseStructureGrammar T :=
    { NT := subNT
      initial := ⟨G.initial, G.mem_usedNonterminals_initial⟩
      rules := G.rules.image (Domino.map restrictSym)
      hasNonterminal := by
        intro d hd
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨n, hn⟩ := G.hasNonterminal e he
        exact ⟨⟨n, G.mem_usedNonterminals_of_rule_top he hn⟩,
          List.mem_map.mpr ⟨.nonterminal n, hn, by
            simp [restrictSym, G.mem_usedNonterminals_of_rule_top he hn]⟩⟩ }
  have hrules_map : (fun e => ∃ d, d ∈ G'.rules ∧ e = d.map lift) = (· ∈ G.rules) := by
    funext e
    simp only [G', Finset.mem_image, eq_iff_iff]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      rwa [hlift_rest d hd]
    · intro he
      exact ⟨e.map restrictSym, ⟨e, he, rfl⟩, (hlift_rest e he).symm⟩
  refine ⟨G', inferInstance, ?_, ?_⟩
  · ext w
    have hmap := reflTransGen_rewrites_map_iff (R := (· ∈ G'.rules))
      (Symbol.mapNT_injective Subtype.val_injective)
      (u := [Symbol.nonterminal G'.initial]) (v := w.map Symbol.terminal)
    rw [hrules_map] at hmap
    simpa only [mem_language_iff, Derives, Produces, lift, Symbol.map_mapNT_terminal,
      List.map_singleton, Symbol.mapNT_nonterminal] using hmap.symm
  · intro hmono
    refine ⟨fun d hd => ?_, fun hnil d hd => ?_⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      rcases hmono.1 e he with hlen | rfl
      · exact .inl (by simpa using hlen)
      · exact .inr (by simp [Domino.map, restrictSym, G', G.mem_usedNonterminals_initial])
    · obtain ⟨e₀, he₀, heq₀⟩ := Finset.mem_image.mp hnil
      have he₀_eq : e₀ = ⟨[Symbol.nonterminal G.initial], []⟩ := by
        have := congrArg (Domino.map lift) heq₀
        rw [hlift_rest e₀ he₀] at this
        simpa [Domino.map, lift, G'] using this
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      intro hmem
      obtain ⟨s, hs, hs_eq⟩ := List.mem_map.mp hmem
      cases s with
      | terminal _ => simp [restrictSym] at hs_eq
      | nonterminal n =>
        have hn := G.mem_usedNonterminals_of_rule_bottom he hs
        simp only [restrictSym, hn, ↓reduceDIte, Symbol.nonterminal.injEq] at hs_eq
        have hneq : n = G.initial := congrArg Subtype.val hs_eq
        exact hmono.2 (he₀_eq ▸ he₀) e he (hneq ▸ hs)

/-! ### Shared branch-isolation and first-step helpers -/

private theorem eq_singleton_of_rewrites_singleton {α : Type*} {a : α} {p t s : List α}
    (ht : t ≠ []) (heq : [a] = p ++ t ++ s) : p = [] ∧ t = [a] ∧ s = [] := by
  have hlen := congrArg List.length heq
  have hpos := List.length_pos_iff.mpr ht
  simp only [List.length_append, List.length_singleton] at hlen
  have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
  have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
  subst hp
  subst hs
  simp only [List.nil_append, List.append_nil] at heq
  exact ⟨rfl, heq.symm, rfl⟩

private theorem derives_mapNT_iff_of_isolated {G G' : PhraseStructureGrammar T}
    {f : G.NT → G'.NT} (hf : Function.Injective f)
    (hmem : ∀ d ∈ G.rules, d.map (Symbol.mapNT f) ∈ G'.rules)
    (hisol : ∀ d ∈ G'.rules,
      (∃ e ∈ G.rules, d = e.map (Symbol.mapNT f)) ∨
        ∃ n : G'.NT, Symbol.nonterminal n ∈ d.top ∧ n ∉ Set.range f)
    (u v : List (Symbol T G.NT)) :
    G'.Derives (u.map (Symbol.mapNT f)) (v.map (Symbol.mapNT f)) ↔ G.Derives u v := by
  constructor
  · intro h
    have hsub : ReflTransGen (Rewrites fun e => ∃ d, d ∈ G.rules ∧ e = d.map (Symbol.mapNT f))
        (u.map (Symbol.mapNT f)) (v.map (Symbol.mapNT f)) := by
      suffices ∀ a b, G'.Derives a b → (∀ s ∈ a, s ∈ Set.range (Symbol.mapNT (T := T) f)) →
          ReflTransGen (Rewrites fun e => ∃ d, d ∈ G.rules ∧ e = d.map (Symbol.mapNT f)) a b from
        this _ _ h fun s hs => by
          obtain ⟨x, -, rfl⟩ := List.mem_map.mp hs
          exact ⟨x, rfl⟩
      intro a b hab ha
      induction hab using ReflTransGen.head_induction_on with
      | refl => exact .refl
      | head hstep _ ih =>
        obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
        rcases hisol d hd with ⟨e, he, rfl⟩ | ⟨n, hn, hnotf⟩
        · refine ReflTransGen.head ⟨p, e.map (Symbol.mapNT f), s, ⟨e, he, rfl⟩, rfl, rfl⟩ (ih ?_)
          intro y hy
          simp only [List.mem_append] at hy
          rcases hy with (hy | hy) | hy
          · exact ha y (by simp [hy])
          · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
            exact ⟨z, rfl⟩
          · exact ha y (by simp [hy])
        · exact absurd (ha _ (by simp [hn])) (Symbol.nonterminal_notMem_range_mapNT hnotf)
    exact (reflTransGen_rewrites_map_iff (Symbol.mapNT_injective hf)).mp hsub
  · exact reflTransGen_rewrites_map (Symbol.mapNT f) hmem

/-! ### Start separation -/

/-- Grammar with a fresh start symbol `none` and initial rule `none → some G.initial`. The new
start symbol occurs on no right-hand side. -/
noncomputable abbrev startSeparated : PhraseStructureGrammar T where
  NT := Option G.NT
  initial := none
  rules := open scoped Classical in
    insert ⟨[Symbol.nonterminal none], [Symbol.nonterminal (some G.initial)]⟩
      (G.rules.image (Domino.map (Symbol.mapNT some)))
  hasNonterminal := by
    classical
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact ⟨none, List.mem_cons_self⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨n, hn⟩ := G.hasNonterminal e he
      exact ⟨some n, List.mem_map_of_mem hn⟩

private theorem mem_startSeparated_rules {d : Domino (Symbol T (Option G.NT))} :
    d ∈ G.startSeparated.rules ↔
      d = ⟨[Symbol.nonterminal none], [Symbol.nonterminal (some G.initial)]⟩ ∨
        ∃ e ∈ G.rules, d = e.map (Symbol.mapNT some) := by
  classical
  change d ∈ insert _ (G.rules.image _) ↔ _
  simp only [Finset.mem_insert, Finset.mem_image, eq_comm]

theorem startSeparated_initial_notMem_bottom :
    ∀ d ∈ G.startSeparated.rules, Symbol.nonterminal G.startSeparated.initial ∉ d.bottom := by
  intro d hd
  rcases G.mem_startSeparated_rules.mp hd with rfl | ⟨e, -, rfl⟩
  · simp
  · intro hmem
    obtain ⟨s, -, hs⟩ := List.mem_map.mp hmem
    cases s <;> simp at hs

theorem language_startSeparated : G.startSeparated.language = G.language := by
  have hlift := derives_mapNT_iff_of_isolated (G := G) (G' := G.startSeparated)
    (f := some) (Option.some_injective _)
    (fun d hd => G.mem_startSeparated_rules.mpr (.inr ⟨d, hd, rfl⟩))
    (fun d hd => by
      rcases G.mem_startSeparated_rules.mp hd with rfl | ⟨e, he, rfl⟩
      · exact .inr ⟨none, List.mem_cons_self, by simp⟩
      · exact .inl ⟨e, he, rfl⟩)
  ext w
  constructor
  · intro h
    rcases ReflTransGen.cases_head h with heq | ⟨u, ⟨p, d, s, hd, heq, rfl⟩, hrest⟩
    · cases w <;> simp at heq
    · obtain ⟨_, hn⟩ := G.startSeparated.hasNonterminal d hd
      obtain ⟨rfl, htop, rfl⟩ := eq_singleton_of_rewrites_singleton (List.ne_nil_of_mem hn) heq
      rcases G.mem_startSeparated_rules.mp hd with rfl | ⟨e, he, rfl⟩
      · simp only [List.nil_append, List.append_nil] at hrest
        rw [← Symbol.map_mapNT_terminal some w] at hrest
        exact (hlift [Symbol.nonterminal G.initial] (w.map Symbol.terminal)).mp hrest
      · obtain ⟨m, hm⟩ := G.hasNonterminal e he
        have : Symbol.nonterminal (some m) ∈
            ([Symbol.nonterminal none] : List (Symbol T (Option G.NT))) :=
          htop ▸ List.mem_map.mpr ⟨.nonterminal m, hm, rfl⟩
        simp at this
  · intro h
    refine ReflTransGen.head ⟨[], _, [], G.mem_startSeparated_rules.mpr (.inl rfl), rfl, rfl⟩ ?_
    rw [← Symbol.map_mapNT_terminal some w]
    exact (hlift [Symbol.nonterminal G.initial] (w.map Symbol.terminal)).mpr h

theorem IsMonotonous.startSeparated {G : PhraseStructureGrammar T} (h : G.IsMonotonous)
    (hnoNil : ⟨[Symbol.nonterminal G.initial], []⟩ ∉ G.rules) :
    G.startSeparated.IsMonotonous := by
  refine ⟨fun d hd => ?_, fun _ => G.startSeparated_initial_notMem_bottom⟩
  rcases G.mem_startSeparated_rules.mp hd with rfl | ⟨e, he, rfl⟩
  · exact .inl (le_refl _)
  · rcases h.1 e he with hlen | rfl
    · exact .inl (by simp [hlen])
    · exact absurd he hnoNil

theorem IsContextSensitive.startSeparated {G : PhraseStructureGrammar T} (h : G.IsContextSensitive)
    (hnoNil : ⟨[Symbol.nonterminal G.initial], []⟩ ∉ G.rules) :
    G.startSeparated.IsContextSensitive := by
  refine ⟨fun d hd => ?_, fun _ => G.startSeparated_initial_notMem_bottom⟩
  rcases G.mem_startSeparated_rules.mp hd with rfl | ⟨e, he, rfl⟩
  · exact .inl ⟨[], [], [Symbol.nonterminal (some G.initial)], none, by simp, rfl, rfl⟩
  · rcases h.1 e he with hcs | rfl
    · exact .inl (hcs.mapNT some)
    · exact absurd he hnoNil

/-! ### Removing and adding `S → []` -/

/-- Removing `S → []` from a monotonous grammar removes `[]` from its language and yields a
grammar with no erasing rules. -/
noncomputable abbrev withoutNil : PhraseStructureGrammar T where
  NT := G.NT
  initial := G.initial
  rules := open scoped Classical in G.rules.erase ⟨[Symbol.nonterminal G.initial], []⟩
  hasNonterminal := by
    classical
    intro d hd
    exact G.hasNonterminal d (Finset.mem_of_mem_erase hd)

theorem mem_withoutNil_rules {d : Domino (Symbol T G.NT)} :
    d ∈ G.withoutNil.rules ↔ d ∈ G.rules ∧ d ≠ ⟨[Symbol.nonterminal G.initial], []⟩ := by
  classical
  change d ∈ G.rules.erase _ ↔ _
  simp [and_comm]

theorem withoutNil_length_le {G : PhraseStructureGrammar T} (h : G.IsMonotonous) :
    ∀ d ∈ G.withoutNil.rules, d.top.length ≤ d.bottom.length := by
  intro d hd
  obtain ⟨hmem, hne⟩ := G.mem_withoutNil_rules.mp hd
  exact (h.1 d hmem).resolve_right hne

theorem language_withoutNil {G : PhraseStructureGrammar T} (h : G.IsMonotonous) :
    G.withoutNil.language = G.language \ {[]} := by
  ext w
  constructor
  · intro hw
    have hsub : G.Derives [Symbol.nonterminal G.initial] (w.map Symbol.terminal) :=
      reflTransGen_rewrites_mono (fun d hd => (G.mem_withoutNil_rules.mp hd).1) hw
    refine ⟨hsub, ?_⟩
    intro hnil
    change w = [] at hnil
    subst hnil
    exact G.withoutNil.nil_notMem_language_of_length_le (withoutNil_length_le h) hw
  · rintro ⟨hw, hne⟩
    have hwne : w ≠ [] := fun h0 => hne h0
    by_cases hhas : ⟨[Symbol.nonterminal G.initial], []⟩ ∈ G.rules
    · suffices ∀ u v, G.Derives u v → Symbol.nonterminal G.initial ∉ u → G.withoutNil.Derives u v by
        rcases ReflTransGen.cases_head hw with heq | ⟨u, ⟨p, d, s, hd, heq, rfl⟩, hrest⟩
        · cases w <;> simp at heq
        · obtain ⟨_, hn⟩ := G.hasNonterminal d hd
          obtain ⟨rfl, _, rfl⟩ := eq_singleton_of_rewrites_singleton (List.ne_nil_of_mem hn) heq
          by_cases hnil : d = ⟨[Symbol.nonterminal G.initial], []⟩
          · subst hnil
            have hmap := (G.derives_map_terminal_iff (w := [])).mp hrest
            rw [List.map_nil] at hmap
            exact absurd (List.map_eq_nil_iff.mp hmap) hwne
          · exact ReflTransGen.head ⟨[], d, [], G.mem_withoutNil_rules.mpr ⟨hd, hnil⟩, heq, rfl⟩
              (this _ _ hrest (by simpa using h.2 hhas d hd))
      intro u v huv hu
      induction huv using ReflTransGen.head_induction_on with
      | refl => exact .refl
      | head hstep _ ih =>
        obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
        have hne' : d ≠ ⟨[Symbol.nonterminal G.initial], []⟩ := fun h0 => by
          subst h0
          exact hu (by simp)
        have hu' : Symbol.nonterminal G.initial ∉ p ++ d.bottom ++ s := by
          simp only [List.mem_append, not_or] at hu ⊢
          exact ⟨⟨hu.1.1, h.2 hhas d hd⟩, hu.2⟩
        exact ReflTransGen.head ⟨p, d, s, G.mem_withoutNil_rules.mpr ⟨hd, hne'⟩, rfl, rfl⟩ (ih hu')
    · exact reflTransGen_rewrites_mono
        (fun e he => G.mem_withoutNil_rules.mpr ⟨he, fun h0 => hhas (h0 ▸ he)⟩) hw

/-- Add the erasing rule `G.initial → []` to a grammar whose start symbol occurs on no right-hand
side. -/
noncomputable abbrev addNilRule : PhraseStructureGrammar T where
  NT := G.NT
  initial := G.initial
  rules := open scoped Classical in insert ⟨[Symbol.nonterminal G.initial], []⟩ G.rules
  hasNonterminal := by
    classical
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact ⟨G.initial, List.mem_cons_self⟩
    · exact G.hasNonterminal d hd

private theorem mem_addNilRule_rules {d : Domino (Symbol T G.NT)} :
    d ∈ G.addNilRule.rules ↔ d = ⟨[Symbol.nonterminal G.initial], []⟩ ∨ d ∈ G.rules := by
  classical
  change d ∈ insert _ G.rules ↔ _
  exact Finset.mem_insert

theorem language_addNilRule (hno : ∀ d ∈ G.rules, Symbol.nonterminal G.initial ∉ d.bottom) :
    G.addNilRule.language = insert [] G.language := by
  ext w
  constructor
  · intro h
    rcases ReflTransGen.cases_head h with heq | ⟨u, ⟨p, d, s, hd, heq, rfl⟩, hrest⟩
    · cases w <;> simp at heq
    · obtain ⟨_, hn⟩ := G.addNilRule.hasNonterminal d hd
      obtain ⟨rfl, _, rfl⟩ := eq_singleton_of_rewrites_singleton (List.ne_nil_of_mem hn) heq
      rcases G.mem_addNilRule_rules.mp hd with rfl | hd
      · have hnil := (G.addNilRule.derives_map_terminal_iff (w := [])).mp hrest
        rw [List.map_nil] at hnil
        exact .inl (List.map_eq_nil_iff.mp hnil)
      · right
        suffices ∀ u v, G.addNilRule.Derives u v → Symbol.nonterminal G.initial ∉ u →
            G.Derives u v from
          ReflTransGen.head ⟨[], d, [], hd, heq, rfl⟩ (this _ _ hrest (by simpa using hno d hd))
        intro u v huv hu
        induction huv using ReflTransGen.head_induction_on with
        | refl => exact .refl
        | head hst _ ih =>
          obtain ⟨p', d', s', hd', rfl, rfl⟩ := hst
          rcases G.mem_addNilRule_rules.mp hd' with rfl | hd'
          · exact absurd (by simp) hu
          · have hu' : Symbol.nonterminal G.initial ∉ p' ++ d'.bottom ++ s' := by
              simp only [List.mem_append, not_or] at hu ⊢
              exact ⟨⟨hu.1.1, hno d' hd'⟩, hu.2⟩
            exact ReflTransGen.head ⟨p', d', s', hd', rfl, rfl⟩ (ih hu')
  · rintro (rfl | hw)
    · exact ReflTransGen.single ⟨[], _, [], G.mem_addNilRule_rules.mpr (.inl rfl), rfl, rfl⟩
    · exact reflTransGen_rewrites_mono (fun _ hd => G.mem_addNilRule_rules.mpr (.inr hd)) hw

theorem IsContextSensitive.addNilRule {G : PhraseStructureGrammar T}
    (h : G.IsContextSensitive) (hno : ∀ d ∈ G.rules, Symbol.nonterminal G.initial ∉ d.bottom) :
    G.addNilRule.IsContextSensitive := by
  refine ⟨fun d hd => ?_, fun _ d hd => ?_⟩
  · rcases G.mem_addNilRule_rules.mp hd with rfl | hd
    · exact .inr rfl
    · exact h.1 d hd
  · rcases G.mem_addNilRule_rules.mp hd with rfl | hd
    · exact List.not_mem_nil
    · exact hno d hd

/-! ### Terminal separation -/

open Classical in
private abbrev TermSepNT (G : PhraseStructureGrammar T) : Type :=
  G.NT ⊕ Fin G.usedTerminals.card

open Classical in
private noncomputable def sepSym (G : PhraseStructureGrammar T) :
    Symbol T G.NT → Symbol T (TermSepNT G)
  | .nonterminal n => .nonterminal (.inl n)
  | .terminal a =>
    if h : a ∈ G.usedTerminals then .nonterminal (.inr (G.usedTerminals.equivFin ⟨a, h⟩))
    else .terminal a

open Classical in
private noncomputable def unsepSym (G : PhraseStructureGrammar T) :
    Symbol T (TermSepNT G) → Symbol T G.NT
  | .terminal a => .terminal a
  | .nonterminal (.inl n) => .nonterminal n
  | .nonterminal (.inr i) => .terminal (G.usedTerminals.equivFin.symm i).val

private theorem unsepSym_sepSym (G : PhraseStructureGrammar T) (s : Symbol T G.NT) :
    G.unsepSym (G.sepSym s) = s := by
  classical
  cases s with
  | nonterminal _ => rfl
  | terminal a =>
    simp only [sepSym]
    split_ifs with h
    · simp [unsepSym]
    · rfl

open Classical in
/-- Terminal-separated grammar: every original rule becomes purely nonterminal (on all terminals
appearing in `G.rules`), accompanied by one rule `T_a → a` per used terminal `a`. -/
noncomputable def terminalSeparated (G : PhraseStructureGrammar T) : PhraseStructureGrammar T where
  NT := TermSepNT G
  initial := .inl G.initial
  rules := G.rules.image (Domino.map G.sepSym) ∪
    (Finset.univ : Finset (Fin G.usedTerminals.card)).image fun i =>
      ⟨[Symbol.nonterminal (.inr i)], [Symbol.terminal (G.usedTerminals.equivFin.symm i).val]⟩
  hasNonterminal := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨n, hn⟩ := G.hasNonterminal e he
      exact ⟨.inl n, List.mem_map_of_mem hn⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨.inr i, List.mem_cons_self⟩

open Classical in
private theorem mem_terminalSeparated_rules (G : PhraseStructureGrammar T)
    {d : Domino (Symbol T (TermSepNT G))} :
    d ∈ G.terminalSeparated.rules ↔
      (∃ e ∈ G.rules, d = e.map G.sepSym) ∨
        ∃ i : Fin G.usedTerminals.card,
          d = ⟨[Symbol.nonterminal (.inr i)],
            [Symbol.terminal (G.usedTerminals.equivFin.symm i).val]⟩ := by
  change d ∈ G.rules.image (Domino.map G.sepSym) ∪ Finset.univ.image _ ↔ _
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

theorem terminalSeparated_rules_pure (G : PhraseStructureGrammar T)
    {d : Domino (Symbol T G.terminalSeparated.NT)} (hd : d ∈ G.terminalSeparated.rules) :
    (∃ A a, d = ⟨[Symbol.nonterminal A], [Symbol.terminal a]⟩) ∨
      ((∀ s ∈ d.top, ∃ n, s = Symbol.nonterminal n) ∧
        (∀ s ∈ d.bottom, ∃ n, s = Symbol.nonterminal n)) := by
  dsimp only [terminalSeparated] at d hd ⊢
  rcases G.mem_terminalSeparated_rules.mp hd with ⟨e, he, rfl⟩ | ⟨i, rfl⟩
  · right
    constructor
    · intro s hs
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
      cases x with
      | nonterminal n => exact ⟨.inl n, rfl⟩
      | terminal a =>
        open Classical in
        have ha := G.mem_usedTerminals_of_rule_top he hx
        exact open Classical in ⟨.inr (G.usedTerminals.equivFin ⟨a, ha⟩), by simp [sepSym, ha]⟩
    · intro s hs
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
      cases x with
      | nonterminal n => exact ⟨.inl n, rfl⟩
      | terminal a =>
        open Classical in
        have ha := G.mem_usedTerminals_of_rule_bottom he hx
        exact open Classical in ⟨.inr (G.usedTerminals.equivFin ⟨a, ha⟩), by simp [sepSym, ha]⟩
  · exact .inl ⟨.inr i, (open Classical in (G.usedTerminals.equivFin.symm i).val), rfl⟩

theorem terminalSeparated_length_le (G : PhraseStructureGrammar T)
    (hlen : ∀ d ∈ G.rules, d.top.length ≤ d.bottom.length) :
    ∀ d ∈ G.terminalSeparated.rules, d.top.length ≤ d.bottom.length := by
  intro d hd
  dsimp only [terminalSeparated] at d hd ⊢
  rcases G.mem_terminalSeparated_rules.mp hd with ⟨e, he, rfl⟩ | ⟨i, rfl⟩
  · simpa only [Domino.map_top, Domino.map_bottom, List.length_map] using hlen e he
  · exact le_refl 1

theorem language_terminalSeparated (G : PhraseStructureGrammar T) :
    G.terminalSeparated.language = G.language := by
  classical
  let G' : PhraseStructureGrammar T :=
    { NT := TermSepNT G
      initial := .inl G.initial
      rules := G.rules.image (Domino.map G.sepSym) ∪
        (Finset.univ : Finset (Fin G.usedTerminals.card)).image fun i =>
          ⟨[Symbol.nonterminal (.inr i)], [Symbol.terminal (G.usedTerminals.equivFin.symm i).val]⟩
      hasNonterminal := G.terminalSeparated.hasNonterminal }
  change G'.language = G.language
  ext w
  constructor
  · intro h
    suffices ∀ v, G'.Derives [Symbol.nonterminal (.inl G.initial)] v →
        G.Derives [Symbol.nonterminal G.initial] (v.map G.unsepSym) by
      simpa [List.map_map, Function.comp_def, unsepSym] using this (w.map Symbol.terminal) h
    intro v hv
    induction hv with
    | refl => exact .refl
    | tail _ hstep ih =>
      obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
      rcases G.mem_terminalSeparated_rules.mp hd with ⟨e, he, rfl⟩ | ⟨i, rfl⟩
      · have htop : (e.top.map G.sepSym).map G.unsepSym = e.top := by
          simp [List.map_map, Function.comp_def, G.unsepSym_sepSym]
        have hbot : (e.bottom.map G.sepSym).map G.unsepSym = e.bottom := by
          simp [List.map_map, Function.comp_def, G.unsepSym_sepSym]
        exact ih.tail ⟨p.map G.unsepSym, e, s.map G.unsepSym, he,
          by simp [htop], by simp [hbot]⟩
      · simpa [unsepSym] using ih
  · intro h
    have h1 : G'.Derives
        ([Symbol.nonterminal G.initial].map G.sepSym) ((w.map Symbol.terminal).map G.sepSym) :=
      reflTransGen_rewrites_map G.sepSym
        (fun d hd => G.mem_terminalSeparated_rules.mpr (.inl ⟨d, hd, rfl⟩)) h
    have h2 : G'.Derives ((w.map Symbol.terminal).map G.sepSym) (w.map Symbol.terminal) := by
      clear h h1
      induction w with
      | nil => exact .refl
      | cons a w ih =>
        simp only [List.map_cons, sepSym]
        split_ifs with ha
        · let i := G.usedTerminals.equivFin ⟨a, ha⟩
          refine ReflTransGen.head ⟨[], ⟨[Symbol.nonterminal (.inr i)], [Symbol.terminal a]⟩,
            (w.map Symbol.terminal).map G.sepSym,
            G.mem_terminalSeparated_rules.mpr (.inr ⟨i, by simp [i]⟩), rfl, rfl⟩ ?_
          simpa only [Derives, List.nil_append, List.singleton_append] using
            G'.derives_append_left ih [Symbol.terminal a]
        · exact G'.derives_append_left ih [Symbol.terminal a]
    exact h1.trans h2

/-! ### Grammar reversal (mirror image) -/

/-- Reverse both sides of every production rule. -/
noncomputable abbrev reverse : PhraseStructureGrammar T where
  NT := G.NT
  initial := G.initial
  rules := open scoped Classical in G.rules.image Domino.reverse
  hasNonterminal := by
    classical
    intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨n, hn⟩ := G.hasNonterminal e he
    exact ⟨n, List.mem_reverse.mpr hn⟩

private theorem mem_reverse_rules {d : Domino (Symbol T G.NT)} :
    d ∈ G.reverse.rules ↔ ∃ e ∈ G.rules, d = e.reverse := by
  classical
  change d ∈ G.rules.image Domino.reverse ↔ _
  simp only [Finset.mem_image, eq_comm]

theorem language_reverse : G.reverse.language = G.language.reverse := by
  ext w
  change G.reverse.Derives [Symbol.nonterminal G.initial] (w.map Symbol.terminal) ↔
    G.Derives [Symbol.nonterminal G.initial] (w.reverse.map Symbol.terminal)
  have hrules : (fun e : Domino (Symbol T G.NT) => e ∈ G.reverse.rules) =
      (fun e => e.reverse ∈ G.rules) := by
    funext e
    rw [eq_iff_iff, G.mem_reverse_rules]
    exact ⟨fun ⟨d, hd, hde⟩ => by simpa [hde] using hd, fun h => ⟨e.reverse, h, by simp⟩⟩
  have hrev := reflTransGen_rewrites_reverse_iff (R := (· ∈ G.rules))
    (u := [Symbol.nonterminal G.initial]) (v := w.reverse.map Symbol.terminal)
  simpa only [Produces, Derives, hrules, List.reverse_singleton, ← List.map_reverse,
    List.reverse_reverse] using hrev

private theorem mem_reverse_nil_iff {G : PhraseStructureGrammar T} :
    ⟨[Symbol.nonterminal G.initial], []⟩ ∈ G.reverse.rules ↔
      ⟨[Symbol.nonterminal G.initial], []⟩ ∈ G.rules := by
  rw [mem_reverse_rules]
  constructor
  · rintro ⟨e, he, heq⟩
    have hrev := congrArg Domino.reverse heq
    rw [Domino.reverse_reverse] at hrev
    simp only [Domino.reverse, List.reverse_singleton, List.reverse_nil] at hrev
    exact hrev ▸ he
  · intro h
    exact ⟨_, h, by simp [Domino.reverse]⟩

theorem IsMonotonous.reverse {G : PhraseStructureGrammar T} (h : G.IsMonotonous) :
    G.reverse.IsMonotonous := by
  refine ⟨fun d hd => ?_, fun hnil d hd => ?_⟩
  · obtain ⟨e, he, rfl⟩ := G.mem_reverse_rules.mp hd
    rcases h.1 e he with hlen | rfl
    · exact .inl (by simpa using hlen)
    · exact .inr (by simp [Domino.reverse])
  · obtain ⟨e, he, rfl⟩ := G.mem_reverse_rules.mp hd
    simpa [Domino.reverse] using h.2 (mem_reverse_nil_iff.mp hnil) e he

theorem IsContextSensitive.reverse {G : PhraseStructureGrammar T} (h : G.IsContextSensitive) :
    G.reverse.IsContextSensitive := by
  refine ⟨fun d hd => ?_, fun hnil d hd => ?_⟩
  · obtain ⟨e, he, rfl⟩ := G.mem_reverse_rules.mp hd
    rcases h.1 e he with ⟨α, β, u, X, hu, htop, hbot⟩ | rfl
    · exact .inl ⟨β.reverse, α.reverse, u.reverse, X, by simpa using hu,
        by simp [Domino.reverse, htop, List.append_assoc],
        by simp [Domino.reverse, hbot, List.append_assoc]⟩
    · exact .inr (by simp [Domino.reverse])
  · obtain ⟨e, he, rfl⟩ := G.mem_reverse_rules.mp hd
    simpa [Domino.reverse] using h.2 (mem_reverse_nil_iff.mp hnil) e he

/-! ### Disjoint union of grammars -/

/-- Disjoint union of two grammars with a fresh start symbol `none`. -/
noncomputable abbrev union (G₁ G₂ : PhraseStructureGrammar T) : PhraseStructureGrammar T where
  NT := Option (G₁.NT ⊕ G₂.NT)
  initial := none
  rules := open scoped Classical in
    insert ⟨[Symbol.nonterminal none], [Symbol.nonterminal (some (.inl G₁.initial))]⟩ <|
    insert ⟨[Symbol.nonterminal none], [Symbol.nonterminal (some (.inr G₂.initial))]⟩ <|
      G₁.rules.image (Domino.map (Symbol.mapNT (some ∘ Sum.inl))) ∪
      G₂.rules.image (Domino.map (Symbol.mapNT (some ∘ Sum.inr)))
  hasNonterminal := by
    classical
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact ⟨none, List.mem_cons_self⟩
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact ⟨none, List.mem_cons_self⟩
      · rcases Finset.mem_union.mp hd with hd | hd
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
          obtain ⟨n, hn⟩ := G₁.hasNonterminal e he
          exact ⟨some (.inl n), List.mem_map_of_mem hn⟩
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
          obtain ⟨n, hn⟩ := G₂.hasNonterminal e he
          exact ⟨some (.inr n), List.mem_map_of_mem hn⟩

private theorem mem_union_rules {G₁ G₂ : PhraseStructureGrammar T}
    {d : Domino (Symbol T (Option (G₁.NT ⊕ G₂.NT)))} :
    d ∈ (G₁.union G₂).rules ↔
      d = ⟨[Symbol.nonterminal none], [Symbol.nonterminal (some (.inl G₁.initial))]⟩ ∨
      d = ⟨[Symbol.nonterminal none], [Symbol.nonterminal (some (.inr G₂.initial))]⟩ ∨
      (∃ e ∈ G₁.rules, d = e.map (Symbol.mapNT (some ∘ Sum.inl))) ∨
      (∃ e ∈ G₂.rules, d = e.map (Symbol.mapNT (some ∘ Sum.inr))) := by
  classical
  change d ∈ insert _ (insert _ (G₁.rules.image _ ∪ G₂.rules.image _)) ↔ _
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, eq_comm]

theorem union_initial_notMem_bottom (G₁ G₂ : PhraseStructureGrammar T) :
    ∀ d ∈ (G₁.union G₂).rules, Symbol.nonterminal (G₁.union G₂).initial ∉ d.bottom := by
  intro d hd
  rcases mem_union_rules.mp hd with rfl | rfl | ⟨e, -, rfl⟩ | ⟨e, -, rfl⟩
  · simp
  · simp
  · intro hmem
    obtain ⟨s, -, hs⟩ := List.mem_map.mp hmem
    cases s <;> simp at hs
  · intro hmem
    obtain ⟨s, -, hs⟩ := List.mem_map.mp hmem
    cases s <;> simp at hs

theorem language_union (G₁ G₂ : PhraseStructureGrammar T) :
    (G₁.union G₂).language = G₁.language + G₂.language := by
  let fL : G₁.NT → Option (G₁.NT ⊕ G₂.NT) := some ∘ Sum.inl
  let fR : G₂.NT → Option (G₁.NT ⊕ G₂.NT) := some ∘ Sum.inr
  have hL := derives_mapNT_iff_of_isolated (G := G₁) (G' := G₁.union G₂) (f := fL)
    ((Option.some_injective _).comp Sum.inl_injective)
    (fun d hd => mem_union_rules.mpr (.inr (.inr (.inl ⟨d, hd, rfl⟩))))
    (fun d hd => by
      rcases mem_union_rules.mp hd with rfl | rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact .inr ⟨none, List.mem_cons_self, by simp [fL]⟩
      · exact .inr ⟨none, List.mem_cons_self, by simp [fL]⟩
      · exact .inl ⟨e, he, rfl⟩
      · obtain ⟨n, hn⟩ := G₂.hasNonterminal e he
        exact .inr ⟨some (.inr n), List.mem_map.mpr ⟨.nonterminal n, hn, rfl⟩, by simp [fL]⟩)
  have hR := derives_mapNT_iff_of_isolated (G := G₂) (G' := G₁.union G₂) (f := fR)
    ((Option.some_injective _).comp Sum.inr_injective)
    (fun d hd => mem_union_rules.mpr (.inr (.inr (.inr ⟨d, hd, rfl⟩))))
    (fun d hd => by
      rcases mem_union_rules.mp hd with rfl | rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact .inr ⟨none, List.mem_cons_self, by simp [fR]⟩
      · exact .inr ⟨none, List.mem_cons_self, by simp [fR]⟩
      · obtain ⟨n, hn⟩ := G₁.hasNonterminal e he
        exact .inr ⟨some (.inl n), List.mem_map.mpr ⟨.nonterminal n, hn, rfl⟩, by simp [fR]⟩
      · exact .inl ⟨e, he, rfl⟩)
  ext w
  constructor
  · intro h
    rcases ReflTransGen.cases_head h with heq | ⟨u, ⟨p, d, s, hd, heq, rfl⟩, hrest⟩
    · cases w <;> simp at heq
    · obtain ⟨_, hn⟩ := (G₁.union G₂).hasNonterminal d hd
      obtain ⟨rfl, htop, rfl⟩ := eq_singleton_of_rewrites_singleton (List.ne_nil_of_mem hn) heq
      rcases mem_union_rules.mp hd with rfl | rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · rw [List.nil_append, List.append_nil, ← Symbol.map_mapNT_terminal fL w] at hrest
        exact .inl ((hL [.nonterminal G₁.initial] (w.map .terminal)).mp hrest)
      · rw [List.nil_append, List.append_nil, ← Symbol.map_mapNT_terminal fR w] at hrest
        exact .inr ((hR [.nonterminal G₂.initial] (w.map .terminal)).mp hrest)
      · obtain ⟨m, hm⟩ := G₁.hasNonterminal e he
        have : Symbol.nonterminal (fL m) ∈
            ([Symbol.nonterminal none] : List (Symbol T (Option (G₁.NT ⊕ G₂.NT)))) :=
          htop ▸ List.mem_map.mpr ⟨.nonterminal m, hm, rfl⟩
        simp [fL] at this
      · obtain ⟨m, hm⟩ := G₂.hasNonterminal e he
        have : Symbol.nonterminal (fR m) ∈
            ([Symbol.nonterminal none] : List (Symbol T (Option (G₁.NT ⊕ G₂.NT)))) :=
          htop ▸ List.mem_map.mpr ⟨.nonterminal m, hm, rfl⟩
        simp [fR] at this
  · rintro (hw | hw)
    · refine ReflTransGen.head ⟨[], _, [], mem_union_rules.mpr (.inl rfl), rfl, rfl⟩ ?_
      rw [← Symbol.map_mapNT_terminal fL w]
      exact (hL [.nonterminal G₁.initial] (w.map .terminal)).mpr hw
    · refine ReflTransGen.head ⟨[], _, [], mem_union_rules.mpr (.inr (.inl rfl)), rfl, rfl⟩ ?_
      rw [← Symbol.map_mapNT_terminal fR w]
      exact (hR [.nonterminal G₂.initial] (w.map .terminal)).mpr hw

theorem IsContextSensitive.union {G₁ G₂ : PhraseStructureGrammar T}
    (h₁ : G₁.IsContextSensitive) (h₂ : G₂.IsContextSensitive)
    (hno₁ : ⟨[Symbol.nonterminal G₁.initial], []⟩ ∉ G₁.rules)
    (hno₂ : ⟨[Symbol.nonterminal G₂.initial], []⟩ ∉ G₂.rules) :
    (G₁.union G₂).IsContextSensitive := by
  refine ⟨fun d hd => ?_, fun _ => G₁.union_initial_notMem_bottom G₂⟩
  rcases mem_union_rules.mp hd with rfl | rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · exact .inl ⟨[], [], [Symbol.nonterminal (some (.inl G₁.initial))], none, by simp, rfl, rfl⟩
  · exact .inl ⟨[], [], [Symbol.nonterminal (some (.inr G₂.initial))], none, by simp, rfl, rfl⟩
  · exact .inl (((h₁.1 e he).resolve_right (fun h0 => hno₁ (h0 ▸ he))).mapNT (some ∘ Sum.inl))
  · exact .inl (((h₂.1 e he).resolve_right (fun h0 => hno₂ (h0 ▸ he))).mapNT (some ∘ Sum.inr))

end Cslib.Language.PhraseStructureGrammar

/-! ### Language classes and Chomsky hierarchy embeddings -/

namespace Language

open Cslib.Language

variable {T : Type*}

/-- A language is type 0 (phrase-structure) if it is generated by some phrase-structure grammar
[MateescuSalomaa1997]. -/
@[expose] def IsType0 (L : Language T) : Prop :=
  ∃ G : PhraseStructureGrammar T, G.language = L

/-- A language is context-sensitive (type 1) if it is generated by some context-sensitive grammar
[MateescuSalomaa1997]. -/
@[expose] def IsContextSensitive (L : Language T) : Prop :=
  ∃ G : PhraseStructureGrammar T, G.IsContextSensitive ∧ G.language = L

/-- A language is monotonous (length-increasing) if it is generated by some length-increasing
grammar [MateescuSalomaa1997]. -/
@[expose] def IsMonotonous (L : Language T) : Prop :=
  ∃ G : PhraseStructureGrammar T, G.IsMonotonous ∧ G.language = L

theorem IsContextSensitive.isMonotonous {L : Language T} (h : L.IsContextSensitive) :
    L.IsMonotonous :=
  let ⟨G, hG, hL⟩ := h
  ⟨G, hG.isMonotonous, hL⟩

theorem IsMonotonous.isType0 {L : Language T} (h : L.IsMonotonous) : L.IsType0 :=
  let ⟨G, _, hL⟩ := h
  ⟨G, hL⟩

theorem IsContextSensitive.isType0 {L : Language T} (h : L.IsContextSensitive) : L.IsType0 :=
  h.isMonotonous.isType0

theorem IsType0.reverse {L : Language T} (h : L.IsType0) : L.reverse.IsType0 :=
  let ⟨G, hL⟩ := h
  ⟨G.reverse, hL ▸ G.language_reverse⟩

theorem IsMonotonous.reverse {L : Language T} (h : L.IsMonotonous) : L.reverse.IsMonotonous :=
  let ⟨G, hG, hL⟩ := h
  ⟨G.reverse, hG.reverse, hL ▸ G.language_reverse⟩

theorem IsContextSensitive.reverse {L : Language T} (h : L.IsContextSensitive) :
    L.reverse.IsContextSensitive :=
  let ⟨G, hG, hL⟩ := h
  ⟨G.reverse, hG.reverse, hL ▸ G.language_reverse⟩

theorem IsType0.add {L₁ L₂ : Language T} (h₁ : L₁.IsType0) (h₂ : L₂.IsType0) :
    (L₁ + L₂).IsType0 := by
  obtain ⟨G₁, rfl⟩ := h₁
  obtain ⟨G₂, rfl⟩ := h₂
  exact ⟨G₁.union G₂, G₁.language_union G₂⟩

theorem IsContextSensitive.add {L₁ L₂ : Language T}
    (h₁ : L₁.IsContextSensitive) (h₂ : L₂.IsContextSensitive) :
    (L₁ + L₂).IsContextSensitive := by
  obtain ⟨G₁, hG₁, rfl⟩ := h₁
  obtain ⟨G₂, hG₂, rfl⟩ := h₂
  have hcs (G : PhraseStructureGrammar T) (hG : G.IsContextSensitive) :
      G.withoutNil.IsContextSensitive ∧
        ⟨[Symbol.nonterminal G.withoutNil.initial], []⟩ ∉ G.withoutNil.rules := by
    refine ⟨⟨fun d hd => ?_, fun hnil => ((G.mem_withoutNil_rules.mp hnil).2 rfl).elim⟩,
      fun hnil => (G.mem_withoutNil_rules.mp hnil).2 rfl⟩
    obtain ⟨hmem, hne⟩ := G.mem_withoutNil_rules.mp hd
    exact .inl ((hG.1 d hmem).resolve_right hne)
  obtain ⟨hcs₁, hno₁⟩ := hcs G₁ hG₁
  obtain ⟨hcs₂, hno₂⟩ := hcs G₂ hG₂
  have hu := hcs₁.union hcs₂ hno₁ hno₂
  have hlu : (G₁.withoutNil.union G₂.withoutNil).language = (G₁.language + G₂.language) \ {[]} := by
    rw [PhraseStructureGrammar.language_union,
      PhraseStructureGrammar.language_withoutNil hG₁.isMonotonous,
      PhraseStructureGrammar.language_withoutNil hG₂.isMonotonous]
    ext w
    change (w ∈ G₁.language ∧ w ≠ []) ∨ (w ∈ G₂.language ∧ w ≠ []) ↔
      (w ∈ G₁.language ∨ w ∈ G₂.language) ∧ w ≠ []
    tauto
  by_cases hnil : ([] : List T) ∈ G₁.language + G₂.language
  · refine ⟨(G₁.withoutNil.union G₂.withoutNil).addNilRule,
      hu.addNilRule (G₁.withoutNil.union_initial_notMem_bottom G₂.withoutNil), ?_⟩
    rw [(G₁.withoutNil.union G₂.withoutNil).language_addNilRule
      (G₁.withoutNil.union_initial_notMem_bottom G₂.withoutNil), hlu]
    ext w
    change w = [] ∨ (w ∈ G₁.language + G₂.language ∧ w ≠ []) ↔ w ∈ G₁.language + G₂.language
    by_cases hw : w = [] <;> simp [hw, hnil]
  · refine ⟨G₁.withoutNil.union G₂.withoutNil, hu, ?_⟩
    rw [hlu]
    ext w
    exact ⟨fun hw => hw.1, fun hw => ⟨hw, fun h0 => hnil (h0 ▸ hw)⟩⟩

/-- Every context-free language is type 0 (phrase-structure) [MateescuSalomaa1997]. -/
theorem IsContextFree.isType0 {L : Language T} (h : L.IsContextFree) : L.IsType0 :=
  let ⟨g, hg⟩ := h
  ⟨g.toPhraseStructureGrammar, hg ▸ g.toPhraseStructureGrammar_language⟩

end Language

/-! ### Bridge from `GrowingGrammar` -/

namespace Cslib

/-- Every growing context-sensitive grammar is monotonous. -/
theorem GrowingGrammar.toPhraseStructureGrammar_isMonotonous {T : Type*} (G : GrowingGrammar T) :
    G.toPhraseStructureGrammar.IsMonotonous := by
  classical
  refine ⟨fun d hd => ?_, fun _ d hd => G.initial_notMem d (List.mem_toFinset.mp hd)⟩
  have hd' : d ∈ G.rules := List.mem_toFinset.mp hd
  by_cases htop : d.top = [Symbol.nonterminal G.initial]
  · by_cases hbot : d.bottom = []
    · exact .inr (by cases d; simp_all)
    · left
      have hpos := List.length_pos_iff.mpr hbot
      simp only [htop, List.length_singleton]
      omega
  · exact .inl (Nat.le_of_lt (G.grows d hd' htop))

/-- Every growing context-sensitive language is monotonous. -/
theorem isMonotonous_of_mem_gcsl {T : Type*} {L : Language T} (h : L ∈ GCSL T) :
    L.IsMonotonous :=
  let ⟨G, hG⟩ := h
  ⟨G.toPhraseStructureGrammar, G.toPhraseStructureGrammar_isMonotonous,
    G.toPhraseStructureGrammar_language.trans hG⟩

end Cslib
