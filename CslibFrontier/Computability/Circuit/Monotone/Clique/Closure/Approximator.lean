/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Clique
public import CslibFrontier.Computability.Circuit.Monotone.ClosedApproximator
import CslibFrontier.Computability.Circuit.Monotone.Clique.Approximator

/-!
# Closed clique approximators

Alon and Boppana sharpen Razborov's method of approximations by replacing sunflower plucking with
`r`-fold implication closure [Alon and Boppana, Section 3][AlonBoppana1987]. Here the ambient family
is `smallSets n l`, the sets of at most `l` vertices of `Fin n`, and a closed clique approximator is
simply `Cslib.Circuits.Monotone.ClosedApproximator r (smallSets n l)`.

An input variable is approximated by the principal upset of its edge
(`Approximator.input`). On arbitrary graphs (and in particular on the negative multipartite test
inputs), an approximator is decoded against `Clique.Contains x`; on positive `k`-set samples `c`, it
is decoded directly against subset containment `(· ⊆ c)`, which agrees with `ofFinset c` on every
edge and avoids a separate singleton-to-empty closure rule. The Alon–Boppana bound on minimal sets
of size at most `j` is `Cslib.ImplicationClosure.card_filter_minimals_le`.

## Main definitions

* `Cslib.Circuits.Monotone.Closure.smallSets`: the sets of at most `l` vertices.
* `Cslib.Circuits.Monotone.Closure.Approximator`: `r`-closed subfamilies of `smallSets n l`.
* `Cslib.Circuits.Monotone.Closure.Approximator.input`: the principal approximator of an edge.

## Main results

* `Cslib.Circuits.Monotone.Closure.Approximator.decode_input`,
  `Cslib.Circuits.Monotone.Closure.Approximator.decode_input_subset`: input approximators are exact
  for both graph-edge containment and `k`-set containment when `2 ≤ l`.

## References

* [N. Alon, R. B. Boppana, *The monotone circuit complexity of Boolean functions*][AlonBoppana1987]
-/

public section

open Cslib.BitString.Graph

namespace Cslib.Circuits.Monotone.Closure

open Cslib.Circuits.Clique Finset

variable {n r l : ℕ}

/-- The sets of at most `l` vertices. -/
@[expose] def smallSets (n l : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter (·.card ≤ l)

/-- A vertex set lies in `smallSets n l` if and only if it has at most `l` vertices. -/
@[simp] theorem mem_smallSets {s : Finset (Fin n)} : s ∈ smallSets n l ↔ s.card ≤ l := by
  simp [smallSets]

/-- `smallSets n l` is closed under subsets. -/
theorem mem_smallSets_of_subset {s t : Finset (Fin n)} (ht : t ∈ smallSets n l) (hst : s ⊆ t) :
    s ∈ smallSets n l :=
  mem_smallSets.2 ((card_le_card hst).trans (mem_smallSets.1 ht))

/-- The empty vertex set lies in `smallSets n l`. -/
theorem empty_mem_smallSets : (∅ : Finset (Fin n)) ∈ smallSets n l :=
  mem_smallSets.2 (by simp)

/-- A closed clique approximator: an `r`-closed family of sets of at most `l` vertices. -/
abbrev Approximator (n r l : ℕ) : Type :=
  ClosedApproximator r (smallSets n l)

namespace Approximator

private theorem edge_mem_smallSets (hl : 2 ≤ l) (i : Fin (edgeCount n)) :
    ((edgeEquiv n).symm i).val.toFinset ∈ smallSets n l := by
  rw [mem_smallSets, Sym2.card_toFinset_of_not_isDiag _ ((edgeEquiv n).symm i).property]
  exact hl

/-- The approximator of an input variable: the sets of at most `l` vertices containing its edge. -/
noncomputable def input (i : Fin (edgeCount n)) : Approximator n r l :=
  ClosedApproximator.principal r (smallSets n l) ((edgeEquiv n).symm i).val.toFinset

/-- When `2 ≤ l`, the input approximator `input i` decodes under `Contains x` to `x i`. -/
theorem decode_input (hl : 2 ≤ l) (i : Fin (edgeCount n)) (x : Fin (edgeCount n) → Bool) :
    (input i : Approximator n r l).decode (Contains x) = x i := by
  rw [Bool.eq_iff_iff, input, ClosedApproximator.decode_principal_eq_true
    (edge_mem_smallSets hl i) Contains.mono, contains_toFinset_iff, Equiv.apply_symm_apply]

/-- When `2 ≤ l`, the input approximator `input i` decodes under `(· ⊆ c)` to `ofFinset c i`. -/
theorem decode_input_subset (hl : 2 ≤ l) (i : Fin (edgeCount n)) (c : Finset (Fin n)) :
    (input i : Approximator n r l).decode (· ⊆ c) = ofFinset c i := by
  rw [Bool.eq_iff_iff, input, ClosedApproximator.decode_principal_eq_true
    (edge_mem_smallSets hl i) (fun hUV hV => hUV.trans hV), ofFinset, decide_eq_true_iff]

end Approximator

end Cslib.Circuits.Monotone.Closure
