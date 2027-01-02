/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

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

/-- Preselect a strategy by the disclosed label. This is a family of strategies,
with no claim that computing the label or selecting its strategy is efficient. -/
@[expose] def WithRelease (works : W → S → Prop) (label : W → L) : Prop :=
  ∃ choose : L → S, ∀ w, works w (choose (label w))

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
simulators is the coarsest sufficient disclosure. Empty label fibers can use the
strategy for any fixed parameter. -/
theorem Difunctional.withRelease_iff [Nonempty W] (h : Difunctional works)
    (possible : ∀ w, ∃ s, works w s) (label : W → L) :
    WithRelease works label ↔ ∀ x y, label x = label y → works x = works y := by
  constructor
  · rintro ⟨f, hf⟩ x y e
    have hy : works y (f (label x)) := e.symm ▸ hf y
    exact funext fun _ => propext ⟨h (hf x) hy, h hy (hf x)⟩
  · intro he
    choose f hf using possible
    classical
    let rep (l : L) := if h : ∃ w, label w = l then h.choose else Classical.arbitrary W
    refine ⟨f ∘ rep, fun w => ?_⟩
    have e : label (rep (label w)) = label w := by
      have hw : ∃ x, label x = label w := ⟨w, rfl⟩
      simp only [rep, dite_eq_left hw, hw.choose_spec]
    exact he _ _ e ▸ hf (rep (label w))

end Cslib.Crypto.Simulation
