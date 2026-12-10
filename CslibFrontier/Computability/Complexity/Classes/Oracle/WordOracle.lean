/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution

/-!
# Polynomial time with a word oracle

Library infrastructure generalizing `Cslib.Complexity.PWithOracle` and
`Cslib.Complexity.NPWithOracle` from one-bit language oracles to word oracles
`V : List Bool → List Bool`, whose replies may be arbitrary bit strings.

When `V` is computable in polynomial time relative to an oracle language `A`, stateless open
substitution (`Cslib.Probability.IsOraclePPTOn.interpret_preprocess_open`) replaces each call to
`V` by the `A`-oracle program computing `V`, without needing a separate reply-length cap. Hence
`PWithWordOracle V enc ⊆ PWithOracle A enc` and `NPWithWordOracle V enc ⊆ NPWithOracle A enc`.

## Main definitions

* `Cslib.Complexity.PWithWordOracle`: polynomial time with replies that are words.
* `Cslib.Complexity.NPWithWordOracle`: nondeterministic polynomial time with replies that are words.

## Main results

* `Cslib.Complexity.ComputableInPolyTimeWithOracle.of_wordOracle`: a word oracle computable in
  polynomial time relative to an oracle language can be replaced by that language.
* `Cslib.Complexity.PWithWordOracle_subset_PWithOracle`,
  `Cslib.Complexity.NPWithWordOracle_subset_NPWithOracle`: `P` and `NP` with a word oracle
  computable in polynomial time relative to `A` lie inside `P^A` and `NP^A`.
-/

public section

namespace Cslib.Complexity

open Probability Turing.MultiTapeTM

/-- **Replacing a word oracle by an oracle language.** Let the function `V` on words be computable
in polynomial time relative to the oracle language `A`. Then what a strict oracle-PPT program
computes with its requests answered by `V` is computable in polynomial time relative to `A`: each
request is answered by running the program for `V` against `A`. The replies of `V` may be long
words; `Cslib.Complexity.ComputableInPolyTimeWithOracle.of_mem_PWithOracle` is the case of
one-bit replies for Boolean outputs. -/
theorem ComputableInPolyTimeWithOracle.of_wordOracle {α β : Type} {A : Set (List Bool)}
    {V : List Bool → List Bool} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (hV : ComputableInPolyTimeWithOracle A V encBits encBits)
    {program : α → WordQueryComp Unit β}
    (hprogram : IsOraclePPTOn input output
      fun a => OracleComp.interpret ProbOracleComp.query (program a)) :
    ComputableInPolyTimeWithOracle A
      (fun a => OracleComp.interpret (m := Id) (fun q => V q.2) (program a)) input output := by
  obtain ⟨inner, hinner, hinner_eq⟩ := hV
  refine ⟨fun a => OracleComp.interpret (fun q => inner q.2) (program a), ?_, fun a => ?_⟩
  · have hhandler : IsOraclePPTOn (encStatelessHandlerCall input encUnit) encBits
        fun p : α × (Unit × List Bool) =>
          OracleComp.interpret ProbOracleComp.query (inner p.2.2) :=
      hinner.preprocess ((ComputableInPolyTime.snd encUnit encBits).comp (.snd input _))
    simpa only [id, OracleComp.interpret_interpret, ProbOracleComp.interpret_query] using
      hprogram.interpret_preprocess_open (operationEncoding := encUnit)
        (handler := fun _ q => OracleComp.interpret ProbOracleComp.query (inner q.2))
        (prepare := id) .id' hhandler
  · simp only [OracleComp.interpret_interpret, hinner_eq]

/-- The problems decidable in polynomial time when each request is answered by the word that the
function `V` assigns to the requested word: `Cslib.Complexity.PWithOracle` with replies that are
words rather than single bits. -/
@[expose]
def PWithWordOracle {α : Type} (V : List Bool → List Bool) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ program : α → WordQueryComp Unit Bool,
    IsOraclePPTOn enc encBool (fun a => OracleComp.interpret ProbOracleComp.query (program a)) ∧
      ∀ a, a ∈ L ↔ OracleComp.interpret (m := Id) (fun q => V q.2) (program a) = true}

/-- A word oracle that is computable in polynomial time relative to the oracle language `A` gives
nothing beyond polynomial time relative to `A`. -/
theorem PWithWordOracle_subset_PWithOracle {α : Type} {A : Set (List Bool)}
    {V : List Bool → List Bool} (hV : ComputableInPolyTimeWithOracle A V encBits encBits)
    (enc : α ↪ List Bool) : PWithWordOracle V enc ⊆ PWithOracle A enc := by
  rintro L ⟨program, hprogram, hL⟩
  exact ⟨_, .of_wordOracle hV hprogram, hL⟩

/-- The problems with verifiers decidable in polynomial time when each request is answered by the
word that the function `V` assigns to the requested word, and polynomially long certificates:
`Cslib.Complexity.NPWithOracle` with replies that are words rather than single bits. -/
@[expose]
def NPWithWordOracle {α : Type} (V : List Bool → List Bool) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (v : α × List Bool → Bool),
    {x | v x = true} ∈ PWithWordOracle V (encProd enc encBits) ∧ IsVerifier enc p v L}

/-- A word oracle that is computable in polynomial time relative to the oracle language `A` gives
nothing beyond nondeterministic polynomial time relative to `A`. -/
theorem NPWithWordOracle_subset_NPWithOracle {α : Type} {A : Set (List Bool)}
    {V : List Bool → List Bool} (hV : ComputableInPolyTimeWithOracle A V encBits encBits)
    (enc : α ↪ List Bool) : NPWithWordOracle V enc ⊆ NPWithOracle A enc := by
  rintro L ⟨p, v, hv, hL⟩
  obtain ⟨f, hf, h⟩ := PWithWordOracle_subset_PWithOracle hV _ hv
  have e : f = v := funext fun x => Bool.eq_iff_iff.mpr (h x).symm
  exact ⟨p, v, e ▸ hf, hL⟩

end Cslib.Complexity
