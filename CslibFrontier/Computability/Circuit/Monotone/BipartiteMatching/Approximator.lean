/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.BipartiteMatching
public import CslibFrontier.Computability.Circuit.Monotone.ClosedApproximator

/-!
# Matching approximators

Razborov's method of approximations for bipartite perfect matching [Razborov1985a] replaces the
value of every gate of a monotone circuit by an *approximator*: an `r`-closed subfamily of the
matchings with at most `s` edges (`Cslib.Circuits.BipartiteMatching.Razborov.matchings`),
instantiated from `Cslib.Circuits.Monotone.ClosedApproximator` and decoded against
`BipartiteMatching.Contains` [Jukna, Section 9.11][Jukna2012].

An input variable is approximated by the principal upset of its singleton edge
(`Approximator.input`), and the monotone basis uses
`Cslib.Circuits.Monotone.ClosedApproximator.interpretation`. Only conjunctions make errors on graphs
with a perfect matching and only disjunctions on graphs without one; these errors are counted in
`CslibFrontier/Computability/Circuit/Monotone/BipartiteMatching/Positive.lean` and
`CslibFrontier/Computability/Circuit/Monotone/BipartiteMatching/Negative.lean`.

## Main definitions

* `Cslib.Circuits.BipartiteMatching.Razborov.Accepts`: a family of edge sets accepts an input.
* `Cslib.Circuits.BipartiteMatching.Razborov.matchings`: the matchings with at most `s` edges.
* `Cslib.Circuits.BipartiteMatching.Razborov.Approximator`,
  `Cslib.Circuits.BipartiteMatching.Razborov.Approximator.input`: matching approximators and input
  approximators.

## Main results

* `Cslib.Circuits.BipartiteMatching.Razborov.Approximator.decode_input`: input approximators are
  exact when `1 ≤ s`.
* `Cslib.Circuits.BipartiteMatching.Razborov.Approximator.card_minimals_le`: an approximator has
  at most `(r - 1) ^ s` minimal matchings.

## References

* [A. A. Razborov, *Lower bounds on monotone complexity of the logical permanent*][Razborov1985a]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Section 9.11][Jukna2012]
-/

@[expose] public section

namespace Cslib.Circuits.BipartiteMatching

open Finset Cslib.ImplicationClosure
open Cslib.Circuits.Monotone (ClosedApproximator)

variable {n r s : ℕ}

namespace Razborov

/-- A family of edge sets accepts an input when the input contains one of them. -/
def Accepts (F : Finset (Finset (Fin n × Fin n))) (x : BitString (n * n)) : Prop :=
  ∃ W ∈ F, Contains x W

/-- Whether a family of edge sets accepts an input is decidable. -/
instance (F : Finset (Finset (Fin n × Fin n))) (x : BitString (n * n)) :
    Decidable (Accepts F x) :=
  inferInstanceAs (Decidable (∃ W ∈ F, Contains x W))

/-- The matchings with at most `s` edges: the ambient family of the approximators. -/
def matchings (n s : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  univ.filter fun E => IsMatching E ∧ E.card ≤ s

/-- An edge set is among the `matchings n s` when it is a matching with at most `s` edges. -/
@[simp] theorem mem_matchings {E : Finset (Fin n × Fin n)} :
    E ∈ matchings n s ↔ IsMatching E ∧ E.card ≤ s := by
  simp [matchings]

/-- The matchings with at most `s` edges are closed under subsets. -/
theorem mem_matchings_of_subset {E F : Finset (Fin n × Fin n)} (hE : E ∈ matchings n s)
    (hFE : F ⊆ E) : F ∈ matchings n s :=
  mem_matchings.2 ⟨(mem_matchings.1 hE).1.mono hFE, (card_le_card hFE).trans (mem_matchings.1 hE).2⟩

/-- The empty matching lies in `matchings n s`. -/
theorem empty_mem_matchings : (∅ : Finset (Fin n × Fin n)) ∈ matchings n s :=
  mem_matchings.2 ⟨fun _ h => absurd h (notMem_empty _), by simp⟩

/-! ### Approximators -/

/-- An approximator: an `r`-closed family of matchings with at most `s` edges. -/
abbrev Approximator (n r s : ℕ) : Type :=
  ClosedApproximator r (matchings n s)

namespace Approximator

/-- The members of an approximator are matchings. -/
theorem isMatching_of_mem (A : Approximator n r s) {E : Finset (Fin n × Fin n)}
    (hE : E ∈ A.terms) : IsMatching E :=
  (mem_matchings.1 (A.subset_ambient hE)).1

/-- The members of an approximator have at most `s` edges. -/
theorem card_le_of_mem (A : Approximator n r s) {E : Finset (Fin n × Fin n)}
    (hE : E ∈ A.terms) : E.card ≤ s :=
  (mem_matchings.1 (A.subset_ambient hE)).2

/-- **Minimal matchings of an approximator.** For `r ≥ 2`, an approximator has at most
`(r - 1) ^ s` minimal matchings, by the Alon–Boppana family bound
(`Cslib.card_le_pow_of_isImplicationMinimal`) [AlonBoppana1987]. -/
theorem card_minimals_le (hr : 2 ≤ r) (A : Approximator n r s) :
    (minimals A.terms).card ≤ (r - 1) ^ s :=
  ImplicationClosure.card_minimals_le hr (fun _ hE _ hFE => mem_matchings_of_subset hE hFE)
    A.subset_ambient A.isClosed fun _ => card_le_of_mem A

/-- The approximator of an input variable: the matchings with at most `s` edges through its
edge. -/
def input (i : Fin (n * n)) : Approximator n r s :=
  ClosedApproximator.principal r (matchings n s) {finProdFinEquiv.symm i}

/-- When `1 ≤ s`, the input approximator `input i` decodes under `Contains x` to `x i`. -/
theorem decode_input (hs : 1 ≤ s) (i : Fin (n * n)) (x : BitString (n * n)) :
    (input i : Approximator n r s).decode (Contains x) = x i := by
  have hi : ({finProdFinEquiv.symm i} : Finset (Fin n × Fin n)) ∈ matchings n s :=
    mem_matchings.2 ⟨isMatching_singleton _, by simpa using hs⟩
  rw [Bool.eq_iff_iff, input, ClosedApproximator.decode_principal_eq_true hi
    fun hUV hV => hV.mono hUV]
  simp only [Contains, mem_singleton, forall_eq, graph, Equiv.apply_symm_apply]

end Approximator

end Razborov

end Cslib.Circuits.BipartiteMatching
