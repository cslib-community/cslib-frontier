/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Set.Operations

/-!
# One simulator across hidden parameters

The row for a parameter lists its valid simulators. A disclosure may select a simulator
by a label, before execution starts. For a difunctional relation any two rows that
intersect are equal. Thus each disclosed label needs just one reference row.

## Main results

* `Difunctional.uniform_iff` allows different local witnesses for each comparison.
* `Difunctional.withRelease_iff` calculates exactly which initial disclosures suffice.

## References

Difunctionality is classical. See Backhouse and Oliveira,
[On difunctions, (24)](https://people.cs.nott.ac.uk/psarb2/MPC/OnDifunctions.pdf#page=7).
The applications here concern strategies for statistical disclosures and UC executions.
-/

public section

namespace Cslib.Crypto.Simulation

variable {W S L : Type*} {works : W → S → Prop}

/-- One simulator must work for every choice of a hidden parameter. -/
@[expose] def Uniform (works : W → S → Prop) : Prop :=
  ∃ s, ∀ w, works w s

/-- Preselect a strategy for each attainable label, before the execution starts.
No efficiency claim is made for computing the label or selecting a strategy. -/
@[expose] def WithRelease (works : W → S → Prop) (label : W → L) : Prop :=
  ∃ choose : Set.range label → S, ∀ w, works w (choose (Set.rangeFactorization label w))

/-- Any three corners of a rectangle of valid simulations imply the fourth. -/
@[expose] def Difunctional (works : W → S → Prop) : Prop :=
  ∀ ⦃x y s t⦄, works x s → works y s → works x t → works y t

/-- For any reference parameter, a joint simulator for each pair with that
reference suffices. In particular any simulator for the reference then works. -/
theorem Difunctional.uniform_iff (h : Difunctional works) (a : W) :
    Uniform works ↔ ∀ w, ∃ s, works a s ∧ works w s := by
  constructor
  · rintro ⟨s, hs⟩ w
    exact ⟨s, hs a, hs w⟩
  · intro hpair
    obtain ⟨t, ht, _⟩ := hpair a
    refine ⟨t, fun w => ?_⟩
    obtain ⟨s, ha, hw⟩ := hpair w
    exact h ha hw ht

/-- If every parameter is simulatable separately, equality of the sets of valid
simulators is the coarsest sufficient disclosure. Each attainable label needs
only one representative. -/
theorem Difunctional.withRelease_iff (h : Difunctional works)
    (possible : ∀ w, ∃ s, works w s) (label : W → L) :
    WithRelease works label ↔ ∀ x y, label x = label y → works x = works y := by
  constructor
  · rintro ⟨f, hf⟩ x y e
    have eq : Set.rangeFactorization label x = Set.rangeFactorization label y := Subtype.ext e
    have hy : works y (f (Set.rangeFactorization label x)) := eq.symm ▸ hf y
    exact funext fun _ => propext ⟨h (hf x) hy, h hy (hf x)⟩
  · intro he
    choose f hf using possible
    refine ⟨f ∘ Set.rangeSplitting label, fun w => ?_⟩
    have e := Set.apply_rangeSplitting label (Set.rangeFactorization label w)
    exact he _ w e ▸ hf _

end Cslib.Crypto.Simulation
