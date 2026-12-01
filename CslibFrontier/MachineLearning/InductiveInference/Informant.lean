/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.OmegaSequence.Init
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Identification in the limit from informant

An *informant* for a language `L ⊆ α` presents every string of `α`, each with its membership bit
for `L`; unlike a text it supplies negative data. Gold [Gold1967] contrasted the two: from
informant, every countable class of languages is identifiable, by *identification by
enumeration*: conjecture the first language in an enumeration of the class that agrees with all
data so far. Each wrong language earlier in the enumeration differs from the target at some
string, which the informant eventually presents with its bit, and the target itself never
disagrees. Together with Gold's theorem for texts
(`Cslib.MachineLearning.InductiveInference.not_identifiable_of_finite_subsets`) this shows that
the obstruction to learning from text is the lack of negative data, not the size of the class.

## Main definitions

* `Cslib.MachineLearning.InductiveInference.Informant`,
  `Cslib.MachineLearning.InductiveInference.Informant.IsFor`: an ω-sequence of strings with
  membership bits, and the condition that it is a complete and correct presentation of `L`.
* `Cslib.MachineLearning.InductiveInference.InformantLearner`: a map from finite sequences of
  labelled strings to conjectured languages.
* `Cslib.MachineLearning.InductiveInference.IdentifiesFromInformant`,
  `Cslib.MachineLearning.InductiveInference.IdentifiableFromInformant`: identification in the
  limit from informant, of one language and of a class.

## Main results

* `Cslib.MachineLearning.InductiveInference.identifiableFromInformant_of_countable`: every
  countable class of languages is identifiable from informant.

## Implementation notes

As for texts, learners are arbitrary functions conjecturing languages (the ineffective model).
Gold's informants present the words over a finite alphabet with their bits [Gold1967, §2]; here
the strings form an arbitrary type, and the result needs no countability of it (a type with an
informant is countable anyway, since an informant enumerates it).

## References

* [Gold1967]
-/

public section

open Filter Set Cslib

namespace Cslib.MachineLearning.InductiveInference

variable {α : Type*}

/-- An **informant** presents strings together with membership bits. -/
abbrev Informant (α : Type*) := ωSequence (α × Bool)

/-- `i` is an informant **for** `L`: every string is presented, and each with its correct
membership bit for `L`. -/
@[expose] def Informant.IsFor (i : Informant α) (L : Set α) : Prop :=
  (∀ x, ∃ n, (i n).fst = x) ∧ ∀ n, ((i n).snd = true ↔ (i n).fst ∈ L)

/-- A learner from informant conjectures a language from each finite sequence of labelled
strings. -/
abbrev InformantLearner (α : Type*) := List (α × Bool) → Set α

/-- `φ` **identifies** `L` **in the limit from informant** when on every informant for `L` its
conjectures are eventually `L`. -/
@[expose] def IdentifiesFromInformant (φ : InformantLearner α) (L : Set α) : Prop :=
  ∀ i : Informant α, i.IsFor L → ∀ᶠ n in atTop, φ (i.take n) = L

/-- A class of languages is **identifiable in the limit from informant** when one learner
identifies each of its languages from informant. -/
@[expose] def IdentifiableFromInformant (𝓛 : Set (Set α)) : Prop :=
  ∃ φ : InformantLearner α, ∀ L ∈ 𝓛, IdentifiesFromInformant φ L

/-- Every countable class of languages is identifiable in the limit from informant
[Gold1967, §8, "Language identifiability", p. 460], by identification by enumeration: conjecture
the first language of an enumeration of the class that agrees with every labelled string
presented so far. Gold: "If information presentation is by informant, then [...] any countable
class of languages is ineffectively identifiable in the limit using identification by
enumeration."

Deviations from the source: learners conjecture languages rather than names (§2, pp. 450–451),
and strings form an arbitrary type rather than the words over a finite alphabet. The informant is
Gold's arbitrary informant (§2, p. 450), which presents every string, with its membership, at
least once. -/
theorem identifiableFromInformant_of_countable {𝓛 : Set (Set α)} (hc : 𝓛.Countable) :
    IdentifiableFromInformant 𝓛 := by
  classical
  rcases 𝓛.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ ∅, by simp⟩
  obtain ⟨A, rfl⟩ := hc.exists_eq_range hne
  let C : ℕ → List (α × Bool) → Prop := fun j σ ↦ ∀ p ∈ σ, (p.snd = true ↔ p.fst ∈ A j)
  refine ⟨fun σ ↦ if h : ∃ j, C j σ then A (Nat.find h) else ∅, ?_⟩
  rintro L ⟨z', rfl⟩ i ⟨hall, hbit⟩
  have hz : ∃ z, A z = A z' := ⟨z', rfl⟩
  have hAz : A (Nat.find hz) = A z' := Nat.find_spec hz
  have hC : ∀ n, C (Nat.find hz) (i.take n) := fun n p hp ↦ by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    rw [ωSequence.take_get, hAz]
    exact hbit k
  have h₂ : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (Nat.find hz), ¬C j (i.take n) := by
    refine (Finset.eventually_all _).mpr fun j hj ↦ ?_
    have hne : A j ≠ A z' := Nat.find_min hz (Finset.mem_range.mp hj)
    obtain ⟨x, hx⟩ : ∃ x, ¬(x ∈ A z' ↔ x ∈ A j) :=
      not_forall.mp fun h ↦ hne (Set.ext fun x ↦ (h x).symm)
    obtain ⟨k, hk⟩ := hall x
    filter_upwards [eventually_gt_atTop k] with n hn hCj
    have hmem : i k ∈ i.take n := List.mem_of_getElem? (ωSequence.getElem?_take hn)
    exact hx (hk ▸ (hbit k).symm.trans (hCj _ hmem))
  filter_upwards [h₂] with n hn
  have hex : ∃ j, C j (i.take n) := ⟨_, hC n⟩
  have hfind : Nat.find hex = Nat.find hz :=
    (Nat.find_eq_iff hex).mpr ⟨hC n, fun j hj ↦ hn j (Finset.mem_range.mpr hj)⟩
  simp only [hex, ↓reduceDIte, hfind, hAz]

end Cslib.MachineLearning.InductiveInference
