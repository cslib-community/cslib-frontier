/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Algebra/Polynomial/Roots.lean)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Root-counting bounds for univariate polynomials

Finite-set root-counting, multiplicity-sum, and non-vanishing bounds for univariate polynomials over
an integral domain, bridging Mathlib's multiset bound `Polynomial.card_roots'` to `Finset` goals.

## Main results

* `Polynomial.card_roots_toFinset_le`: `#p.roots.toFinset ≤ p.natDegree`.
* `Polynomial.card_le_natDegree_of_forall_eval_eq_zero`: a nonzero polynomial vanishing on a finite
  set `s` satisfies `#s ≤ p.natDegree`.
* `Polynomial.card_le_natDegree_of_injOn_eval_eq_zero`: injective-image version of the above.
* `Polynomial.card_filter_eval_eq_zero_le`: `#(s.filter fun x => p.eval x = 0) ≤ p.natDegree`.
* `Polynomial.exists_mem_eval_ne_zero_of_natDegree_lt`: a nonzero polynomial of degree strictly
  less than `#s` is nonzero at some point of `s`.
* `Cslib.ForMathlib.Polynomial.sum_rootMultiplicity_le_natDegree`:
  `∑ a ∈ s, p.rootMultiplicity a ≤ p.natDegree`.
* `Cslib.ForMathlib.Polynomial.exists_eval_ne_zero_of_natDegree_lt_card`: a nonzero polynomial of
  degree strictly less than `ENat.card R` is nonzero at some point of `R`.
-/

public section

namespace Polynomial

open scoped Finset

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The number of distinct roots of a polynomial over an integral domain is at most its
`natDegree`. -/
theorem card_roots_toFinset_le [DecidableEq R] (p : R[X]) :
    #p.roots.toFinset ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans (card_roots' p)

/-- A nonzero polynomial over an integral domain vanishes on a finite set of cardinality at most its
`natDegree`. -/
theorem card_le_natDegree_of_forall_eval_eq_zero {p : R[X]} (hp : p ≠ 0) {s : Finset R}
    (h : ∀ x ∈ s, p.eval x = 0) : #s ≤ p.natDegree :=
  card_le_degree_of_subset_roots fun x hx => (mem_roots hp).2 (h x hx)

/-- If a nonzero polynomial over an integral domain vanishes at the image of `s` under a map
injective on `s`, then `#s ≤ p.natDegree`. -/
theorem card_le_natDegree_of_injOn_eval_eq_zero {ι : Type*} {p : R[X]} (hp : p ≠ 0)
    {s : Finset ι} {f : ι → R} (hf : Set.InjOn f s) (h : ∀ i ∈ s, p.eval (f i) = 0) :
    #s ≤ p.natDegree := by
  classical
  rw [← Finset.card_image_of_injOn hf]
  exact card_le_natDegree_of_forall_eval_eq_zero hp fun _ hy =>
    let ⟨i, hi, hy'⟩ := Finset.mem_image.mp hy
    hy' ▸ h i hi

/-- A nonzero polynomial over an integral domain has at most `p.natDegree` roots in any finite
set `s`. -/
theorem card_filter_eval_eq_zero_le {p : R[X]} [DecidablePred fun x => p.eval x = 0] (hp : p ≠ 0)
    (s : Finset R) : #(s.filter fun x => p.eval x = 0) ≤ p.natDegree :=
  card_le_natDegree_of_forall_eval_eq_zero hp fun _ hx => (Finset.mem_filter.mp hx).2

/-- A nonzero polynomial over an integral domain of degree strictly less than `#s` is nonzero at
some point of `s`. -/
theorem exists_mem_eval_ne_zero_of_natDegree_lt {p : R[X]} (hp : p ≠ 0) {s : Finset R}
    (h : p.natDegree < #s) : ∃ x ∈ s, p.eval x ≠ 0 := by
  by_contra! hall
  exact hp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p s hall h)

end Polynomial

namespace Cslib.ForMathlib.Polynomial

open _root_.Polynomial
open scoped Finset

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The sum of root multiplicities of a polynomial over an integral domain across any finite set is
at most its `natDegree`. -/
theorem sum_rootMultiplicity_le_natDegree (p : R[X]) (s : Finset R) :
    ∑ a ∈ s, p.rootMultiplicity a ≤ p.natDegree := by
  classical
  simp only [← count_roots]
  calc ∑ a ∈ s, p.roots.count a
      ≤ ∑ a ∈ s ∪ p.roots.toFinset, p.roots.count a :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = p.roots.card := Multiset.sum_count_eq_card fun a ha =>
        Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha)
    _ ≤ p.natDegree := card_roots' p

/-- A nonzero polynomial over an integral domain `R` of degree strictly less than `ENat.card R`
does not vanish everywhere on `R`. -/
theorem exists_eval_ne_zero_of_natDegree_lt_card {p : R[X]} (hp : p ≠ 0)
    (hcard : (p.natDegree : ℕ∞) < ENat.card R) : ∃ x : R, p.eval x ≠ 0 :=
  _root_.Polynomial.exists_eval_ne_zero_of_natDegree_lt_card p hp
    (Cardinal.natCast_lt_toENat.mp hcard)

end Cslib.ForMathlib.Polynomial
