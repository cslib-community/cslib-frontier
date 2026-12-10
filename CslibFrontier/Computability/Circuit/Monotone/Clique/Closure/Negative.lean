/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.Clique.Closure.Approximator
public import CslibFrontier.Computability.Circuit.Monotone.Clique.Negative

/-!
# Negative errors of closed clique approximators

On the complete multipartite graph of a colouring `c` with `g` colours, a set of vertices has all
edges inside exactly when `c` is injective on it. Constants and conjunctions make no negative
errors; only closing the union at a disjunction does. One closure step adds a set `W` implied by
`r` members `V i` of the family, and errs on `c` only when `c` is injective on `W` but on none of
the `V i`. Equal members would lie inside `W`, so the `V i` are distinct, and they meet only inside
`W`: they form a sunflower with core `W`, except that they need only meet inside the core. So one
step errs on at most `(l ^ 2) ^ r * g ^ (n - r)` colourings
(`Cslib.Circuits.Monotone.Negative.card_sunflowerBad_le`), the counting form of
[Alon and Boppana, Lemma 3.6][AlonBoppana1987].

The closure takes at most as many steps as there are sets of at most `l` vertices
(`Cslib.ImplicationClosure.card_filter_closure_le`). Alon and Boppana bound the number of steps of
their closure algorithm more sharply, by `2 r ^ l` (their Lemma 3.5), but note that the cruder bound
suffices.

## Main definitions

* `Cslib.Circuits.Monotone.Closure.Negative.errorCap`,
  `Cslib.Circuits.Monotone.Closure.Negative.exceptions`: the per-gate negative error cap and the
  negative exceptions of a gate.
* `Cslib.Circuits.Monotone.Closure.Negative.scheme`: the approximation scheme on multipartite
  graphs.

## Main results

* `Cslib.Circuits.Monotone.Closure.Negative.card_stepExceptions_closure_le`: the negative errors of
  closing a family.

## References

* [N. Alon, R. B. Boppana, *The monotone circuit complexity of Boolean functions*][AlonBoppana1987]
-/

@[expose] public section

open Cslib.BitString.Graph

namespace Cslib.Circuits.Monotone.Closure.Negative

open Cslib.Circuits.Clique Finset Cslib.ImplicationClosure
open Cslib.Circuits.Monotone.ClosedApproximator
open Cslib.Circuits.Monotone.Negative (stepExceptions mem_stepExceptions card_sunflowerBad_le
  pluckErrorCap)

variable {n g r l : ℕ}

/-- One closure step makes at most `pluckErrorCap n g r l` negative errors. -/
theorem card_stepExceptions_le_of_step {F G : Finset (Finset (Fin n))} (hF : F ⊆ smallSets n l)
    (h : Step r (smallSets n l) F G) :
    (stepExceptions g F G).card ≤ pluckErrorCap n g r l := by
  classical
  obtain ⟨W, -, ⟨-, ⟨V₀, hV₀, hV₀W⟩ | ⟨-, V, hV, hVW⟩⟩, rfl⟩ := h
  · refine (card_eq_zero.2 (eq_empty_of_forall_notMem fun c hc => ?_)).trans_le (Nat.zero_le _)
    obtain ⟨⟨t, ht, hct⟩, hF'⟩ := mem_stepExceptions.1 hc
    rcases mem_insert.1 ht with rfl | ht
    · exact hF' ⟨V₀, hV₀, hct.mono hV₀W⟩
    · exact hF' ⟨t, ht, hct⟩
  · have hexc (c) (hc : c ∈ stepExceptions g F (insert W F)) :
        Set.InjOn c W ∧ ∀ i, ¬Set.InjOn c (V i) := by
      obtain ⟨⟨t, ht, hct⟩, hF'⟩ := mem_stepExceptions.1 hc
      rcases mem_insert.1 ht with rfl | ht
      · exact ⟨contains_ofColoring_iff.1 hct,
          fun i hi => hF' ⟨V i, hV i, contains_ofColoring_iff.2 hi⟩⟩
      · exact absurd ⟨t, ht, hct⟩ hF'
    by_cases hinj : Function.Injective V
    · refine (card_le_card fun c hc => ?_).trans (card_sunflowerBad_le (S := univ.image V)
        (K := W) ?_ ?_ fun s hs => ?_)
      · obtain ⟨hcW, hcV⟩ := hexc c hc
        refine mem_filter.2 ⟨mem_univ _, hcW, fun s hs => ?_⟩
        obtain ⟨i, -, rfl⟩ := mem_image.1 hs
        exact hcV i
      · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      · rintro s hs t ht hst
        obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hs)
        obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 ht)
        exact hVW i j fun hij => hst (hij ▸ rfl)
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hs
        exact mem_smallSets.1 (hF (hV i))
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hij, hne⟩ := hinj
      have hViW : V i ⊆ W := by simpa [← hij] using hVW i j hne
      refine (card_eq_zero.2 (eq_empty_of_forall_notMem fun c hc => ?_)).trans_le (Nat.zero_le _)
      obtain ⟨hcW, hcV⟩ := hexc c hc
      exact hcV i (hcW.mono hViW)

/-- The number of negative errors charged to any gate. -/
def errorCap (n g r l : ℕ) : ℕ :=
  (smallSets n l).card * pluckErrorCap n g r l

/-- Closing a family of sets of at most `l` vertices makes at most `errorCap n g r l` negative
errors. -/
theorem card_stepExceptions_closure_le {F : Finset (Finset (Fin n))} (hF : F ⊆ smallSets n l) :
    (stepExceptions g F (closure r (smallSets n l) F)).card ≤ errorCap n g r l :=
  card_filter_closure_le (q := fun H c => Accepts H (ofColoring c)) hF
    fun hG hGH => card_stepExceptions_le_of_step hG hGH

/-- The negative errors of a gate: for a disjunction, those of closing the union of its arguments'
families. -/
noncomputable def exceptions (g : ℕ) :
    (op : Op) → (Fin (signature.Arity op) → Approximator n r l) → Finset (Coloring n g)
  | .or, A => stepExceptions g ((A 0).terms ∪ (A 1).terms)
      (closure r (smallSets n l) ((A 0).terms ∪ (A 1).terms))
  | _, _ => ∅

/-- Away from its exceptions, a gate is negatively correct on multipartite graphs. -/
theorem gate_correct (op : Op) (A : Fin (signature.Arity op) → Approximator n r l)
    (c : Coloring n g) (hc : c ∉ exceptions g op A) :
    (ClosedApproximator.interpretation op A).decode (Contains (ofColoring c)) ≤
      Monotone.interpretation op fun i => (A i).decode (Contains (ofColoring c)) := by
  cases op with
  | const b =>
    rw [interpretation_const, decode_interpretation_const empty_mem_smallSets
      (contains_of_card_le_one _ (by simp))]
  | and => exact decode_interpretation_and_le A _
  | or =>
    exact decode_interpretation_or_le A fun h =>
      not_not.1 fun hG => hc (mem_stepExceptions.2 ⟨h, hG⟩)

/-- **Negative errors.** The approximation scheme on the complete multipartite graphs of colourings
with `g` colours: the approximate value is at most the exact one away from the errors of closing at
disjunctions. -/
noncomputable def scheme (hl : 2 ≤ l) :
    Approximation.Scheme Monotone.interpretation
      (ClosedApproximator.interpretation (r := r) (P := smallSets n l))
      (fun (A : Approximator n r l) (c : Coloring n g) => A.decode (Contains (ofColoring c)))
      ofColoring Approximator.input where
  relation u v := v ≤ u
  relation_trans h h' := h'.trans h
  map_relation op _ _ h := interpretation_mono op h
  errorCost _ := errorCap n g r l
  exceptions := exceptions g
  input_correct c i := by rw [Approximator.decode_input hl]
  gate_correct := gate_correct
  exceptions_card_le op A := by
    cases op with
    | or =>
      exact card_stepExceptions_closure_le
        (union_subset (A 0).subset_ambient (A 1).subset_ambient)
    | const | and => simp [exceptions]

end Cslib.Circuits.Monotone.Closure.Negative
