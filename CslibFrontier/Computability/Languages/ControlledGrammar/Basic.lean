/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Semantics.LTS.Relation
public import CslibFrontier.Foundations.Computability.GrowingGrammar
public import CslibFrontier.Foundations.Computability.WordRewrite
public import Mathlib.Computability.ContextFreeGrammar

/-!
# Labeled derivation steps for grammars with controlled derivations

This module provides the shared foundation for regulated rewriting
[Dassow, Păun, and Salomaa, Section 2][DassowPaunSalomaa1997] over Chomsky phrase-structure
grammars and Mathlib's `ContextFreeGrammar`:

* `Cslib.Language.PhraseStructureGrammar`: finite phrase-structure (Chomsky type-0) grammars over
  `Cslib.PostCorrespondence.Domino (Symbol T NT)`, with faithful embeddings from both Mathlib's
  `ContextFreeGrammar` and Frontier's `Cslib.GrowingGrammar`.
* `Cslib.Language.LabeledGrammar`: a grammar equipped with a finite label alphabet `Label` indexing
  its rules.
* `Cslib.Language.LabeledGrammar.acLTS`: the labeled transition system (`Cslib.LTS`) of single
  derivation steps with appearance-checking set `F : Set G.Label`. A label `ℓ` either rewrites a
  matching occurrence of `(G.rule ℓ).top`, or—when `ℓ ∈ F` and `(G.rule ℓ).top` does not occur as
  an infix of the current sentential form—leaves the word unchanged.
* `Cslib.Language.LabeledGrammar.controlledLanguage`: the terminal language generated along
  control words belonging to an arbitrary control language `C : Language G.Label`.

When the control language is unconstrained (`C = ⊤`) and appearance checking is disabled
(`F = ∅`), multistep transitions in `G.acLTS ∅` reduce via `Cslib.LTS.reflTransGen_unlabelledTr_iff`
to the underlying phrase-structure derivation relation, and for a `ContextFreeGrammar` to Mathlib's
`ContextFreeGrammar.Derives` and `ContextFreeGrammar.language`.

Control regimes that restrict rule sequences (`RegularControl`), context conditions on sentential
forms (`RandomContext`), and parallel rule applications (`Parallel`) are developed in separate
sibling modules.

## Main definitions

* `Symbol.mapNT`: functorial lifting of nonterminals on `Symbol T N`.
* `ContextFreeRule.toDomino`, `Cslib.PostCorrespondence.Domino.IsContextFree`: embedding
  context-free rules into `Domino` rules and recognizing context-free rules.
* `Cslib.Language.PhraseStructureGrammar`: phrase-structure (type-0) grammars.
* `Cslib.Language.LabeledGrammar`, `Cslib.Language.LabeledGrammar.acLTS`,
  `Cslib.Language.LabeledGrammar.ControlledDerives`,
  `Cslib.Language.LabeledGrammar.controlledLanguage`: labeled derivation steps and controlled
  languages.

## Main results

* `ContextFreeGrammar.toPhraseStructureGrammar_language`: phrase-structure embedding preserves
  `ContextFreeGrammar.language`.
* `Cslib.GrowingGrammar.toPhraseStructureGrammar_language`: phrase-structure embedding preserves
  `Cslib.GrowingGrammar.language`.
* `Cslib.Language.LabeledGrammar.controlledDerives_top_empty_iff`,
  `Cslib.Language.LabeledGrammar.controlledLanguage_top_empty`: unconstrained controlled derivation
  without appearance checking coincides with the underlying grammar's derivation and language.
* `ContextFreeGrammar.toLabeledGrammar_controlledLanguage_top_empty`: unconstrained labeled
  derivation of a `ContextFreeGrammar` reproduces `ContextFreeGrammar.language`.

## References

* [J. Dassow and G. Păun, *Regulated Rewriting in Formal Language Theory*][DassowPaun1989]
* [J. Dassow, G. Păun, and A. Salomaa, *Grammars with Controlled Derivations*, Handbook of Formal
  Languages, Vol. 2, Ch. 3, pp. 101–154][DassowPaunSalomaa1997]
-/

public section

open Cslib Cslib.PostCorrespondence

variable {T N N₁ N₂ : Type*}

/-! ### Symbol lifting and context-free dominoes -/

namespace Symbol

/-- Lift a map on nonterminals to `Symbol T N`, leaving terminals unchanged. -/
@[expose] def mapNT (f : N₁ → N₂) : Symbol T N₁ → Symbol T N₂
  | .terminal a => .terminal a
  | .nonterminal A => .nonterminal (f A)

@[simp] theorem mapNT_terminal (f : N₁ → N₂) (a : T) :
    mapNT f (.terminal a) = .terminal a := rfl

@[simp] theorem mapNT_nonterminal (f : N₁ → N₂) (A : N₁) :
    mapNT (T := T) f (.nonterminal A) = .nonterminal (f A) := rfl

theorem mapNT_injective {f : N₁ → N₂} (hf : Function.Injective f) :
    Function.Injective (mapNT (T := T) f) := by
  rintro (a | A) (b | B) h
  · exact congrArg Symbol.terminal (Symbol.terminal.inj h)
  · cases h
  · cases h
  · exact congrArg Symbol.nonterminal (hf (Symbol.nonterminal.inj h))

theorem map_mapNT_terminal (f : N₁ → N₂) (w : List T) :
    (w.map Symbol.terminal).map (mapNT f) = w.map Symbol.terminal := by
  simp [List.map_map, Function.comp_def, mapNT]

theorem nonterminal_notMem_range_mapNT {f : N₁ → N₂} {B : N₂} (hB : B ∉ Set.range f) :
    Symbol.nonterminal (T := T) B ∉ Set.range (mapNT f) := by
  rintro ⟨a | A, h⟩
  · cases h
  · exact hB ⟨A, Symbol.nonterminal.inj h⟩

end Symbol

namespace Cslib.PostCorrespondence.Domino

/-- A rewrite rule over `Symbol T N` is context-free when its left-hand side is a single
nonterminal. -/
@[expose] def IsContextFree (d : Domino (Symbol T N)) : Prop :=
  ∃ A : N, d.top = [.nonterminal A]

theorem IsContextFree.ne_nil {d : Domino (Symbol T N)} (h : d.IsContextFree) :
    d.top ≠ [] := by
  obtain ⟨A, hA⟩ := h
  simp [hA]

theorem IsContextFree.hasNonterminal {d : Domino (Symbol T N)} (h : d.IsContextFree) :
    ∃ A : N, Symbol.nonterminal A ∈ d.top := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, by simp [hA]⟩

theorem IsContextFree.mapNT {d : Domino (Symbol T N₁)} (h : d.IsContextFree)
    (f : N₁ → N₂) : (d.map (Symbol.mapNT f)).IsContextFree := by
  obtain ⟨A, hA⟩ := h
  exact ⟨f A, by simp [Domino.map, hA]⟩

/-- A `Domino` whose left-hand side contains a nonterminal cannot rewrite a terminal word. -/
theorem not_rewrites_map_terminal {d : Domino (Symbol T N)}
    (hd : ∃ n : N, Symbol.nonterminal n ∈ d.top) {w : List T} {v : List (Symbol T N)} :
    ¬ d.Rewrites (w.map Symbol.terminal) v := by
  rintro ⟨p, s, hu, -⟩
  obtain ⟨n, hn⟩ := hd
  have hmem : Symbol.nonterminal n ∈ w.map Symbol.terminal := by
    rw [hu]
    simp [hn]
  simp at hmem

/-- A `Domino` whose left-hand side contains a nonterminal is not an infix of a terminal word. -/
theorem not_isInfix_map_terminal {d : Domino (Symbol T N)}
    (hd : ∃ n : N, Symbol.nonterminal n ∈ d.top) (w : List T) :
    ¬ d.top.IsInfix (w.map Symbol.terminal) := by
  rw [← Domino.exists_rewrites_iff_isInfix]
  rintro ⟨v, hv⟩
  exact not_rewrites_map_terminal hd hv

end Cslib.PostCorrespondence.Domino

namespace ContextFreeRule

/-- View a Mathlib `ContextFreeRule` as a `Domino` over `Symbol T N`. -/
@[expose] def toDomino (r : ContextFreeRule T N) : Domino (Symbol T N) :=
  ⟨[.nonterminal r.input], r.output⟩

@[simp] theorem toDomino_top (r : ContextFreeRule T N) :
    r.toDomino.top = [.nonterminal r.input] := rfl

@[simp] theorem toDomino_bottom (r : ContextFreeRule T N) :
    r.toDomino.bottom = r.output := rfl

/-- Single-step rewriting by `r.toDomino` coincides with `ContextFreeRule.Rewrites`. -/
theorem toDomino_rewrites_iff (r : ContextFreeRule T N) {u v : List (Symbol T N)} :
    r.toDomino.Rewrites u v ↔ r.Rewrites u v := by
  rw [Domino.Rewrites, ContextFreeRule.rewrites_iff]
  rfl

/-- `r.toDomino` is applicable to `u` iff `r.input` occurs in `u`. -/
theorem toDomino_isInfix_iff (r : ContextFreeRule T N) {u : List (Symbol T N)} :
    r.toDomino.top.IsInfix u ↔ Symbol.nonterminal r.input ∈ u :=
  List.singleton_infix_iff _ _

theorem toDomino_isContextFree (r : ContextFreeRule T N) :
    r.toDomino.IsContextFree :=
  ⟨r.input, rfl⟩

end ContextFreeRule

/-! ### Phrase-structure (Chomsky type-0) grammars -/

namespace Cslib.Language

/-- A phrase-structure (Chomsky type-0) grammar over terminal alphabet `T`, reusing
`Cslib.PostCorrespondence.Domino` for string-rewriting rules. Every left-hand side contains at
least one nonterminal. -/
structure PhraseStructureGrammar (T : Type*) where
  /-- The nonterminal alphabet. -/
  NT : Type
  /-- The start nonterminal. -/
  initial : NT
  /-- The finite set of rewriting rules. -/
  rules : Finset (Domino (Symbol T NT))
  /-- Every rule's left-hand side contains at least one nonterminal. -/
  hasNonterminal : ∀ d ∈ rules, ∃ n : NT, Symbol.nonterminal n ∈ d.top

namespace PhraseStructureGrammar

variable (G : PhraseStructureGrammar T)

/-- One rewriting step of a phrase-structure grammar. -/
@[expose] def Produces : List (Symbol T G.NT) → List (Symbol T G.NT) → Prop :=
  Rewrites (· ∈ G.rules)

/-- Multi-step derivation in a phrase-structure grammar. -/
abbrev Derives : List (Symbol T G.NT) → List (Symbol T G.NT) → Prop :=
  Relation.ReflTransGen G.Produces

/-- The language generated by a phrase-structure grammar. -/
@[expose] def language : _root_.Language T :=
  {w | G.Derives [.nonterminal G.initial] (w.map Symbol.terminal)}

@[simp] theorem mem_language_iff (w : List T) :
    w ∈ G.language ↔ G.Derives [.nonterminal G.initial] (w.map Symbol.terminal) :=
  Iff.rfl

/-- A word of terminals derives only itself in a phrase-structure grammar. -/
theorem derives_map_terminal_iff {w : List T} {v : List (Symbol T G.NT)} :
    G.Derives (w.map Symbol.terminal) v ↔ v = w.map Symbol.terminal := by
  refine ⟨fun h => ?_, fun h => h ▸ .refl⟩
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hp _ =>
    obtain ⟨d, hd, hrew⟩ := rewrites_iff_exists_domino.mp hp
    exact (Domino.not_rewrites_map_terminal (G.hasNonterminal d hd) hrew).elim

end PhraseStructureGrammar

/-! ### Labeled grammars and labeled derivation LTS -/

/-- A phrase-structure grammar with a finite alphabet of rule labels
[Dassow, Păun, and Salomaa, Section 2][DassowPaunSalomaa1997]. Distinct labels may map to the
same underlying rewrite rule. -/
structure LabeledGrammar (T : Type*) where
  /-- The nonterminal alphabet. -/
  NT : Type
  /-- The start nonterminal. -/
  initial : NT
  /-- The alphabet of rule labels. -/
  Label : Type
  /-- The label alphabet is finite. -/
  finiteLabel : Finite Label
  /-- The rewrite rule attached to each label. -/
  rule : Label → Domino (Symbol T NT)
  /-- Every rule's left-hand side contains at least one nonterminal. -/
  hasNonterminal : ∀ ℓ, ∃ n : NT, Symbol.nonterminal n ∈ (rule ℓ).top

namespace LabeledGrammar

variable (G : LabeledGrammar T)

/-- A labeled grammar is context-free when every labeled rule has a single nonterminal on its
left-hand side. -/
@[expose] def IsContextFree : Prop :=
  ∀ ℓ, (G.rule ℓ).IsContextFree

open Classical in
/-- The underlying unlabeled phrase-structure grammar obtained by forgetting rule labels. -/
noncomputable abbrev toPhraseStructureGrammar : PhraseStructureGrammar T where
  NT := G.NT
  initial := G.initial
  rules := @Finset.image G.Label _ (Classical.decEq _) G.rule
    (@Finset.univ G.Label (@Fintype.ofFinite G.Label G.finiteLabel))
  hasNonterminal := by
    intro d hd
    obtain ⟨ℓ, -, hℓ⟩ :=
      (@Finset.mem_image G.Label _ (Classical.decEq _) G.rule
        (@Finset.univ G.Label (@Fintype.ofFinite G.Label G.finiteLabel)) d).mp hd
    exact hℓ ▸ G.hasNonterminal ℓ

theorem mem_toPhraseStructureGrammar_rules {d : Domino (Symbol T G.NT)} :
    d ∈ G.toPhraseStructureGrammar.rules ↔ ∃ ℓ, G.rule ℓ = d := by
  change d ∈ @Finset.image G.Label _ (Classical.decEq _) G.rule
    (@Finset.univ G.Label (@Fintype.ofFinite G.Label G.finiteLabel)) ↔ _
  rw [@Finset.mem_image G.Label _ (Classical.decEq _) G.rule
    (@Finset.univ G.Label (@Fintype.ofFinite G.Label G.finiteLabel)) d]
  simp only [Finset.mem_univ, true_and]

/-- The labeled transition system of single derivation steps with appearance-checking set
`F : Set G.Label`. A rule labeled `ℓ` either applies normally or, if `ℓ ∈ F` and its left-hand
side does not occur in the current sentential form, is skipped without modifying the word. -/
@[expose] def acLTS (F : Set G.Label) : LTS (List (Symbol T G.NT)) G.Label where
  Tr u ℓ v := (G.rule ℓ).Rewrites u v ∨ (ℓ ∈ F ∧ ¬ (G.rule ℓ).top.IsInfix u ∧ v = u)

/-- Plain labeled derivation steps without appearance checking (`F = ∅`). -/
abbrev lts : LTS (List (Symbol T G.NT)) G.Label :=
  G.acLTS ∅

@[simp] theorem lts_tr_iff (u v : List (Symbol T G.NT)) (ℓ : G.Label) :
    G.lts.Tr u ℓ v ↔ (G.rule ℓ).Rewrites u v := by
  simp [lts, acLTS]

/-- `G.ControlledDerives C F u v` holds when `u` derives `v` along some control word `π ∈ C` using
appearance-checking set `F`. -/
@[expose] def ControlledDerives (C : _root_.Language G.Label) (F : Set G.Label)
    (u v : List (Symbol T G.NT)) : Prop :=
  ∃ π ∈ C, (G.acLTS F).MTr u π v

/-- The language generated by `G` under control language `C` and appearance-checking set `F`. -/
@[expose] def controlledLanguage (C : _root_.Language G.Label) (F : Set G.Label) :
    _root_.Language T :=
  {w | G.ControlledDerives C F [.nonterminal G.initial] (w.map Symbol.terminal)}

@[simp] theorem mem_controlledLanguage_iff (C : _root_.Language G.Label) (F : Set G.Label)
    (w : List T) :
    w ∈ G.controlledLanguage C F ↔
      G.ControlledDerives C F [.nonterminal G.initial] (w.map Symbol.terminal) :=
  Iff.rfl

/-- Enlarging the appearance-checking set preserves multistep transitions. -/
theorem acLTS_mtr_mono {F₁ F₂ : Set G.Label} (hF : F₁ ⊆ F₂) {u v : List (Symbol T G.NT)}
    {π : List G.Label} (h : (G.acLTS F₁).MTr u π v) : (G.acLTS F₂).MTr u π v := by
  induction h with
  | refl => exact .refl
  | stepL htr _ ih =>
    refine .stepL ?_ ih
    rcases htr with hrew | ⟨hmem, hni, rfl⟩
    · exact Or.inl hrew
    · exact Or.inr ⟨hF hmem, hni, rfl⟩

/-- Controlled languages are monotone in both the control language and the appearance-checking
set. -/
theorem controlledLanguage_mono {C₁ C₂ : _root_.Language G.Label} {F₁ F₂ : Set G.Label}
    (hC : C₁ ≤ C₂) (hF : F₁ ⊆ F₂) :
    G.controlledLanguage C₁ F₁ ≤ G.controlledLanguage C₂ F₂ := by
  rintro w ⟨π, hπ, hmtr⟩
  exact ⟨π, hC hπ, G.acLTS_mtr_mono hF hmtr⟩

/-- Forgetting labels from `G.lts` recovers the one-step relation of
`G.toPhraseStructureGrammar`. -/
theorem lts_unlabelledTr_iff (u v : List (Symbol T G.NT)) :
    G.lts.UnlabelledTr u v ↔ G.toPhraseStructureGrammar.Produces u v := by
  rw [LTS.UnlabelledTr, PhraseStructureGrammar.Produces, rewrites_iff_exists_domino]
  constructor
  · rintro ⟨ℓ, htr⟩
    exact ⟨G.rule ℓ, G.mem_toPhraseStructureGrammar_rules.mpr ⟨ℓ, rfl⟩,
      (G.lts_tr_iff u v ℓ).mp htr⟩
  · rintro ⟨d, hd, hrew⟩
    obtain ⟨ℓ, rfl⟩ := G.mem_toPhraseStructureGrammar_rules.mp hd
    exact ⟨ℓ, (G.lts_tr_iff u v ℓ).mpr hrew⟩

/-- Unconstrained controlled derivation (`C = ⊤`, `F = ∅`) coincides with the underlying
phrase-structure derivation relation. -/
theorem controlledDerives_top_empty_iff (u v : List (Symbol T G.NT)) :
    G.ControlledDerives ⊤ ∅ u v ↔ G.toPhraseStructureGrammar.Derives u v := by
  have hrel : G.lts.UnlabelledTr = G.toPhraseStructureGrammar.Produces := by
    funext x y
    exact propext (G.lts_unlabelledTr_iff x y)
  change (∃ π ∈ (⊤ : _root_.Language G.Label), G.lts.MTr u π v) ↔
    Relation.ReflTransGen G.toPhraseStructureGrammar.Produces u v
  rw [← hrel, LTS.reflTransGen_unlabelledTr_iff]
  constructor
  · rintro ⟨π, -, hmtr⟩
    exact ⟨π, hmtr⟩
  · rintro ⟨π, hmtr⟩
    exact ⟨π, trivial, hmtr⟩

/-- Unconstrained control without appearance checking reduces to the underlying phrase-structure
grammar's language. -/
@[simp] theorem controlledLanguage_top_empty :
    G.controlledLanguage ⊤ ∅ = G.toPhraseStructureGrammar.language := by
  ext w
  exact G.controlledDerives_top_empty_iff _ _

end LabeledGrammar

/-- Equip a `PhraseStructureGrammar` with canonical finite rule labels `Fin G.rules.card`. -/
noncomputable abbrev PhraseStructureGrammar.toLabeledGrammar
    (G : PhraseStructureGrammar T) : LabeledGrammar T where
  NT := G.NT
  initial := G.initial
  Label := Fin G.rules.card
  finiteLabel := inferInstance
  rule ℓ := (G.rules.equivFin.symm ℓ).val
  hasNonterminal ℓ := G.hasNonterminal _ (G.rules.equivFin.symm ℓ).property

@[simp] theorem PhraseStructureGrammar.toLabeledGrammar_toPhraseStructureGrammar
    (G : PhraseStructureGrammar T) :
    G.toLabeledGrammar.toPhraseStructureGrammar = G := by
  cases G with
  | mk NT initial rules hasNT =>
    simp only [PhraseStructureGrammar.mk.injEq, heq_eq_eq, true_and]
    ext d
    change d ∈ (PhraseStructureGrammar.mk NT initial rules
      hasNT).toLabeledGrammar.toPhraseStructureGrammar.rules ↔ d ∈ rules
    rw [LabeledGrammar.mem_toPhraseStructureGrammar_rules]
    constructor
    · rintro ⟨ℓ, rfl⟩
      exact (rules.equivFin.symm ℓ).property
    · intro hd
      exact ⟨rules.equivFin ⟨d, hd⟩, by simp⟩

/-- Unconstrained labeled derivation on a `PhraseStructureGrammar` recovers its original
language. -/
@[simp] theorem PhraseStructureGrammar.toLabeledGrammar_controlledLanguage_top_empty
    (G : PhraseStructureGrammar T) :
    G.toLabeledGrammar.controlledLanguage ⊤ ∅ = G.language := by
  rw [LabeledGrammar.controlledLanguage_top_empty,
    G.toLabeledGrammar_toPhraseStructureGrammar]

end Cslib.Language

/-! ### Embeddings of `ContextFreeGrammar` and `GrowingGrammar` -/

namespace ContextFreeGrammar

open Cslib.Language

open Classical in
/-- Embed a Mathlib `ContextFreeGrammar` as a `PhraseStructureGrammar`. -/
noncomputable abbrev toPhraseStructureGrammar (g : ContextFreeGrammar T) :
    PhraseStructureGrammar T where
  NT := g.NT
  initial := g.initial
  rules := g.rules.image ContextFreeRule.toDomino
  hasNonterminal := by
    intro d hd
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hd
    exact ⟨r.input, List.mem_singleton_self _⟩

@[simp] theorem toPhraseStructureGrammar_produces_iff (g : ContextFreeGrammar T)
    {u v : List (Symbol T g.NT)} :
    g.toPhraseStructureGrammar.Produces u v ↔ g.Produces u v := by
  classical
  rw [PhraseStructureGrammar.Produces, rewrites_iff_exists_domino, ContextFreeGrammar.Produces]
  constructor
  · rintro ⟨d, hd, hrew⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd
    exact ⟨r, hr, (ContextFreeRule.toDomino_rewrites_iff r).mp hrew⟩
  · rintro ⟨r, hr, hrew⟩
    exact ⟨r.toDomino, Finset.mem_image_of_mem _ hr,
      (ContextFreeRule.toDomino_rewrites_iff r).mpr hrew⟩

theorem toPhraseStructureGrammar_derives_iff (g : ContextFreeGrammar T)
    {u v : List (Symbol T g.NT)} :
    g.toPhraseStructureGrammar.Derives u v ↔ g.Derives u v := by
  have h : g.toPhraseStructureGrammar.Produces = g.Produces := by
    funext u v
    exact propext (g.toPhraseStructureGrammar_produces_iff)
  simp only [PhraseStructureGrammar.Derives, ContextFreeGrammar.Derives, h]

/-- The phrase-structure embedding preserves `ContextFreeGrammar.language`. -/
@[simp] theorem toPhraseStructureGrammar_language (g : ContextFreeGrammar T) :
    g.toPhraseStructureGrammar.language = g.language := by
  ext w
  exact g.toPhraseStructureGrammar_derives_iff

/-- Equip a Mathlib `ContextFreeGrammar` with canonical finite rule labels `Fin g.rules.card`. -/
noncomputable abbrev toLabeledGrammar (g : ContextFreeGrammar T) : LabeledGrammar T where
  NT := g.NT
  initial := g.initial
  Label := Fin g.rules.card
  finiteLabel := inferInstance
  rule ℓ := (g.rules.equivFin.symm ℓ).val.toDomino
  hasNonterminal ℓ := ⟨(g.rules.equivFin.symm ℓ).val.input, List.mem_singleton_self _⟩

theorem toLabeledGrammar_isContextFree (g : ContextFreeGrammar T) :
    g.toLabeledGrammar.IsContextFree :=
  fun ℓ => (g.rules.equivFin.symm ℓ).val.toDomino_isContextFree

@[simp] theorem toLabeledGrammar_toPhraseStructureGrammar (g : ContextFreeGrammar T) :
    g.toLabeledGrammar.toPhraseStructureGrammar = g.toPhraseStructureGrammar := by
  classical
  simp only [PhraseStructureGrammar.mk.injEq, heq_eq_eq, true_and]
  ext d
  change d ∈ g.toLabeledGrammar.toPhraseStructureGrammar.rules ↔
    d ∈ g.toPhraseStructureGrammar.rules
  rw [LabeledGrammar.mem_toPhraseStructureGrammar_rules, Finset.mem_image]
  constructor
  · rintro ⟨ℓ, rfl⟩
    exact ⟨(g.rules.equivFin.symm ℓ).val, (g.rules.equivFin.symm ℓ).property, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨g.rules.equivFin ⟨r, hr⟩, by simp⟩

/-- Unconstrained labeled derivation on a Mathlib `ContextFreeGrammar` reduces to
`ContextFreeGrammar.language`. -/
@[simp] theorem toLabeledGrammar_controlledLanguage_top_empty (g : ContextFreeGrammar T) :
    g.toLabeledGrammar.controlledLanguage ⊤ ∅ = g.language := by
  rw [LabeledGrammar.controlledLanguage_top_empty,
    g.toLabeledGrammar_toPhraseStructureGrammar,
    g.toPhraseStructureGrammar_language]

end ContextFreeGrammar

namespace Cslib.GrowingGrammar

open Cslib.Language

open Classical in
/-- Embed a `Cslib.GrowingGrammar` as a `PhraseStructureGrammar`. -/
noncomputable abbrev toPhraseStructureGrammar (G : GrowingGrammar T) :
    PhraseStructureGrammar T where
  NT := G.NT
  initial := G.initial
  rules := G.rules.toFinset
  hasNonterminal := by
    intro d hd
    exact G.hasNonterminal d (List.mem_toFinset.mp hd)

@[simp] theorem toPhraseStructureGrammar_produces_iff (G : GrowingGrammar T)
    {u v : List (Symbol T G.NT)} :
    G.toPhraseStructureGrammar.Produces u v ↔ G.Produces u v := by
  classical
  simp [PhraseStructureGrammar.Produces, GrowingGrammar.Produces, rewrites_iff_exists_domino]

/-- The phrase-structure embedding preserves `Cslib.GrowingGrammar.language`. -/
@[simp] theorem toPhraseStructureGrammar_language (G : GrowingGrammar T) :
    G.toPhraseStructureGrammar.language = G.language := by
  have h : G.toPhraseStructureGrammar.Produces = G.Produces := by
    funext u v
    exact propext (G.toPhraseStructureGrammar_produces_iff)
  ext w
  change G.toPhraseStructureGrammar.Derives _ _ ↔ _
  simp only [PhraseStructureGrammar.Derives, GrowingGrammar.language, h]
  rfl

end Cslib.GrowingGrammar
