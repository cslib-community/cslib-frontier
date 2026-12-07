/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Reduction.BoundedOracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure

/-!
# Bounded-error probabilistic polynomial time relative to an oracle

`Cslib.Complexity.BPP` with its verifier computable in polynomial time relative to an oracle, as
`Cslib.Complexity.PWithOracle` relativizes `P`: the oracle is a language, or a function that answers
each requested word with a word.

## Main definitions

* `Cslib.Complexity.BPPWithOracle`: `BPP` relative to an oracle language.
* `Cslib.Complexity.BPPWithWordOracle`: `BPP` with replies that are words.

## Main results

* `Cslib.Complexity.BPP_subset_BPPWithOracle`,
  `Cslib.Complexity.PWithOracle_subset_BPPWithOracle`: `BPP` and relative `P` lie inside relative
  `BPP`.
* `Cslib.Complexity.BPPWithWordOracle_subset_BPPWithOracle`: a word oracle computable in polynomial
  time relative to a language gives nothing beyond that language.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Sections 3.4
  and 7.1.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type}

/-- The problems decided with bounded error by polynomial-time machines with oracle `A` reading
polynomially long random strings: `Cslib.Complexity.BPP` with `ComputableInPolyTime` replaced by
`ComputableInPolyTimeWithOracle A`. -/
@[expose] def BPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTimeWithOracle A V (encProd enc encBits) encBool ∧
      DecidesWithBoundedError enc p V L}

theorem mem_BPPWithOracle {A : Set (List Bool)} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ BPPWithOracle A enc ↔ ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTimeWithOracle A V (encProd enc encBits) encBool ∧
        DecidesWithBoundedError enc p V L :=
  Iff.rfl

/-- Every problem in `BPP` is in `BPP` relative to every oracle. -/
theorem BPP_subset_BPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    BPP enc ⊆ BPPWithOracle A enc := fun _ ⟨p, V, hV, h⟩ =>
  ⟨p, V, hV.computableInPolyTimeWithOracle A, h⟩

/-- `P` relative to an oracle lies inside `BPP` relative to the same oracle: a decider ignores the
empty random string. -/
theorem PWithOracle_subset_BPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ BPPWithOracle A enc := fun L ⟨f, hf, h⟩ => by
  refine ⟨0, fun aw => f aw.1, hf.preprocess (ComputableInPolyTime.fst enc encBits),
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · simp [BoundedErrorAt, (h a).mp ha]
  · simp [BoundedErrorAt, Bool.eq_false_iff.mpr (mt (h a).mpr ha)]

/-- The problems decided with bounded error by verifiers computable in polynomial time when each
request is answered by the word that the function `W` assigns to the requested word:
`Cslib.Complexity.BPPWithOracle` with replies that are words rather than single bits. -/
@[expose] def BPPWithWordOracle (W : List Bool → List Bool) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (v : α × List Bool → Bool),
    {x | v x = true} ∈ PWithWordOracle W (encProd enc encBits) ∧
      DecidesWithBoundedError enc p v L}

/-- A word oracle that is computable in polynomial time relative to the oracle language `A` gives
nothing beyond bounded-error polynomial time relative to `A`. -/
theorem BPPWithWordOracle_subset_BPPWithOracle {A : Set (List Bool)} {W : List Bool → List Bool}
    (hW : ComputableInPolyTimeWithOracle A W encBits encBits) (enc : α ↪ List Bool) :
    BPPWithWordOracle W enc ⊆ BPPWithOracle A enc := by
  rintro L ⟨p, v, hv, hL⟩
  obtain ⟨f, hf, h⟩ := PWithWordOracle_subset_PWithOracle hW _ hv
  have e : f = v := funext fun x => Bool.eq_iff_iff.mpr (h x).symm
  exact ⟨p, v, e ▸ hf, hL⟩

end Cslib.Complexity
