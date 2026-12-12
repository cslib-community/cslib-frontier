/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.Language

/-!
# Parsing systems and parsing schemata

Deductive parsing systems and parsing schemata in the framework of Sikkel and Nijholt
[SikkelNijholt1997] [Sikkel1997]. A parsing system (`ParsingSystem`) specifies a set of input
hypotheses and a set of deduction steps `antecedents ⊢ consequent` over an item domain; its
valid items are given inductively by `ParsingSystem.Derivable`. A parsing schema (`ParsingSchema`)
maps each input word `w` to a parsing system together with a predicate of final (accepting) items,
recognizing the language `ParsingSchema.language`.

Schema transformations transfer soundness and completeness across parsers:

* **Filtering** (`ParsingSystem.IsFiltering`): every hypothesis of `P'` is a hypothesis of `P` and
  every deduction step of `P'` is admissible in `P`, so `P'` derives a subset of `P`'s valid items.
  This captures the top-down filtering step from bottom-up Earley to Earley.
* **Simulation / refinement** (`ParsingSystem.Simulates`): a relation `R` maps hypotheses and
  deduction steps of `P₁` into derivable items of `P₂`, transferring derivability and recognized
  languages from `P₁` to `P₂`. This captures the step refinement from CYK to bottom-up Earley.

## Main definitions

* `Cslib.Algorithms.Lean.Parsing.DeductionStep`: an inference step `antecedents ⊢ consequent`.
* `Cslib.Algorithms.Lean.Parsing.ParsingSystem`: hypotheses and deduction steps over an item type,
  with inductive closure `ParsingSystem.Derivable`.
* `Cslib.Algorithms.Lean.Parsing.ParsingSystem.IsFiltering`: admissibility of one parsing system
  inside another on the same item domain.
* `Cslib.Algorithms.Lean.Parsing.ParsingSystem.Simulates`: relational refinement of one parsing
  system by another across item domains.
* `Cslib.Algorithms.Lean.Parsing.ParsingSchema`: word-indexed family of parsing systems with final
  items, recognition predicate `ParsingSchema.Recognizes`, and `ParsingSchema.language`.

## Main results

* `Cslib.Algorithms.Lean.Parsing.ParsingSystem.IsFiltering.derivable`: filtering preserves
  derivability into the unfiltered system.
* `Cslib.Algorithms.Lean.Parsing.ParsingSystem.Simulates.derivable`: relational simulation
  transports derivability across item domains.
* `Cslib.Algorithms.Lean.Parsing.ParsingSchema.language_le_of_filtering` and
  `Cslib.Algorithms.Lean.Parsing.ParsingSchema.language_le_of_simulates`: language inclusions
  induced by filtering and simulation.

## References

* [K. Sikkel and A. Nijholt, *Parsing of Context-Free Languages*, Handbook of Formal Languages,
  Vol. 2, Ch. 2, pp. 61–100][SikkelNijholt1997]
* [K. Sikkel, *Parsing Schemata*][Sikkel1997]
-/

public section

namespace Cslib.Algorithms.Lean.Parsing

/-- A single deduction step `antecedents ⊢ consequent` in a parsing system. -/
structure DeductionStep (Item : Type*) where
  /-- Antecedent items required to fire the rule. -/
  antecedents : List Item
  /-- Consequent item deduced when every antecedent is derivable. -/
  consequent : Item

/-- A deductive parsing system over an item domain `Item`: input hypotheses and deduction steps. -/
structure ParsingSystem (Item : Type*) where
  /-- Initial hypotheses (typically encoding the input word). -/
  hypotheses : Set Item
  /-- Deduction steps available in the system. -/
  steps : Set (DeductionStep Item)

namespace ParsingSystem

variable {Item Item₁ Item₂ : Type*}

/-- Deductive closure of a parsing system: hypotheses and items obtained by firing deduction steps
whose antecedents are already derivable. -/
inductive Derivable (P : ParsingSystem Item) : Item → Prop
  /-- Every hypothesis is derivable. -/
  | hyp {x : Item} (hx : x ∈ P.hypotheses) : Derivable P x
  /-- If every antecedent of a deduction step is derivable, its consequent is derivable. -/
  | deduce {s : DeductionStep Item} (hs : s ∈ P.steps)
      (hants : ∀ a ∈ s.antecedents, Derivable P a) : Derivable P s.consequent

/-- `P'` is a filtering of `P` when every hypothesis of `P'` is a hypothesis of `P` and every
deduction step of `P'` is admissible in `P`. -/
@[expose] def IsFiltering (P' P : ParsingSystem Item) : Prop :=
  P'.hypotheses ⊆ P.hypotheses ∧
    ∀ s ∈ P'.steps, (∀ a ∈ s.antecedents, P.Derivable a) → P.Derivable s.consequent

/-- Every item derivable in a filtering `P'` is derivable in the unfiltered system `P`. -/
theorem IsFiltering.derivable {P' P : ParsingSystem Item} (hf : P'.IsFiltering P) {x : Item}
    (hx : P'.Derivable x) : P.Derivable x := by
  induction hx with
  | hyp h => exact .hyp (hf.1 h)
  | deduce hs _ ih => exact hf.2 _ hs ih

/-- `P₂` simulates (refines) `P₁` along a relation `R` when every hypothesis of `P₁` relates to a
derivable item of `P₂` and every deduction step of `P₁` preserves `R`-related derivability into
`P₂`. -/
@[expose] def Simulates (R : Item₁ → Item₂ → Prop) (P₂ : ParsingSystem Item₂)
    (P₁ : ParsingSystem Item₁) : Prop :=
  (∀ h ∈ P₁.hypotheses, ∃ y, R h y ∧ P₂.Derivable y) ∧
    ∀ s ∈ P₁.steps, (∀ a ∈ s.antecedents, ∃ y, R a y ∧ P₂.Derivable y) →
      ∃ z, R s.consequent z ∧ P₂.Derivable z

/-- Every item derivable in `P₁` has an `R`-related derivable item in any simulating system `P₂`. -/
theorem Simulates.derivable {R : Item₁ → Item₂ → Prop} {P₂ : ParsingSystem Item₂}
    {P₁ : ParsingSystem Item₁} (hsim : P₂.Simulates R P₁) {x : Item₁} (hx : P₁.Derivable x) :
    ∃ y, R x y ∧ P₂.Derivable y := by
  induction hx with
  | hyp h => exact hsim.1 _ h
  | deduce hs _ ih => exact hsim.2 _ hs ih

end ParsingSystem

/-- A parsing schema over terminal alphabet `T` and item domain `Item`: a word-indexed family of
parsing systems together with a predicate of accepting (final) items. -/
structure ParsingSchema (T Item : Type*) where
  /-- The parsing system instantiated on an input word `w`. -/
  system : List T → ParsingSystem Item
  /-- Final (accepting) items for an input word `w`. -/
  isFinal : List T → Item → Prop

namespace ParsingSchema

variable {T Item Item₁ Item₂ : Type*}

/-- A parsing schema recognizes `w` when its system on `w` derives a final item. -/
@[expose] def Recognizes (S : ParsingSchema T Item) (w : List T) : Prop :=
  ∃ x, S.isFinal w x ∧ (S.system w).Derivable x

/-- The language recognized by a parsing schema. -/
@[expose] def language (S : ParsingSchema T Item) : Language T :=
  { w | S.Recognizes w }

/-- Filtering preserves soundness: if `S'` filters `S` on every word and preserves final items,
then `S'.language ≤ S.language`. -/
theorem language_le_of_filtering {S' S : ParsingSchema T Item}
    (hf : ∀ w, (S'.system w).IsFiltering (S.system w))
    (hfin : ∀ w x, S'.isFinal w x → S.isFinal w x) : S'.language ≤ S.language :=
  fun w ⟨x, hx, hd⟩ => ⟨x, hfin w x hx, (hf w).derivable hd⟩

/-- Simulation preserves completeness: if `S₂` simulates `S₁` along `R` on every word and `R` maps
final items of `S₁` to final items of `S₂`, then `S₁.language ≤ S₂.language`. -/
theorem language_le_of_simulates {S₁ : ParsingSchema T Item₁} {S₂ : ParsingSchema T Item₂}
    (R : List T → Item₁ → Item₂ → Prop)
    (hsim : ∀ w, (S₂.system w).Simulates (R w) (S₁.system w))
    (hfin : ∀ w x y, S₁.isFinal w x → R w x y → S₂.isFinal w y) :
    S₁.language ≤ S₂.language := fun w ⟨x, hx, hd⟩ =>
  let ⟨y, hxy, hy⟩ := (hsim w).derivable hd
  ⟨y, hfin w x y hx hxy, hy⟩

end ParsingSchema

end Cslib.Algorithms.Lean.Parsing
