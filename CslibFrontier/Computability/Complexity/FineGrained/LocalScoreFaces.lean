/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Logic.Function.DependsOn

/-!
# Local scores on faces of a product

A face table takes as input all coordinates except one. A score is a sum of local functions
with specified scopes. Squaring scores separately allows the scopes of different scores to
cover all coordinates together. Only pairs within one score must miss a coordinate.

## Main results

* `Cslib.Complexity.exists_sum_sq_eq_sum_faces` assigns each ordered pair to one face and
  bounds each table by the same expansion with absolute values.
* `Cslib.Complexity.exists_count_zeros_eq_sum_face_products` counts joint zeros
  as a disjoint sum of products of Boolean face indicators. Each score can read arbitrary
  context outside its own set of private coordinates.

These are original finite identities.
-/

public section

namespace Cslib.Complexity

open Finset

variable {ι E : Type*} [Fintype ι] [Fintype E] {X : ι → Type*} {J : E → Type*}
  [∀ e, Fintype (J e)]

/-- A sum of squares splits over faces when each pair of scopes in the same score, including
a repeated scope, misses some coordinate. The absolute bound holds before any cancellation. -/
theorem exists_sum_sq_eq_sum_faces {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    (A : ∀ e, J e → (∀ i, X i) → R) (scope : ∀ e, J e → Set ι)
    (hA : ∀ e j, DependsOn (A e j) (scope e j))
    (hmiss : ∀ e j k, ∃ i, i ∉ scope e j ∪ scope e k) :
    ∃ B : ∀ i : ι, (∀ t : ↑({i}ᶜ : Set ι), X t) → R, ∀ x : ∀ i, X i,
      (∑ e, (∑ j, A e j x) ^ 2) = ∑ i, B i (fun t => x t) ∧
      ∀ i, |B i (fun t => x t)| ≤ ∑ e, (∑ j, |A e j x|) ^ 2 := by
  classical
  choose face hface using hmiss
  let F (i : ι) (x : ∀ i, X i) :=
    ∑ e, ∑ j, ∑ k, if face e j k = i then A e j x * A e k x else 0
  have hF (i : ι) : DependsOn (F i) {i}ᶜ := by
    intro x y hxy
    refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    split
    next h =>
      subst i
      have hlocal (l : J e) (hl : scope e l ⊆ scope e j ∪ scope e k) : A e l x = A e l y :=
        hA e l fun t ht => hxy t fun heq => hface e j k (Set.mem_singleton_iff.mp heq ▸ hl ht)
      rw [hlocal j Set.subset_union_left, hlocal k Set.subset_union_right]
    next => rfl
  choose B hB using fun i => dependsOn_iff_exists_comp.mp (hF i)
  refine ⟨B, fun x => ?_⟩
  have hBx (i) : B i (fun t => x t) = F i x := congrFun (hB i).symm x
  simp only [hBx, F, pow_two, sum_mul_sum]
  constructor
  · rw [sum_comm (s := (univ : Finset ι))]
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_comm_cycle (u := (univ : Finset ι))]
    simp
  · intro i
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e _ => ?_)
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => ?_)
    rw [← abs_mul]
    split
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg _

/-- The same face tables count common zeros on every finite set of assignments. In score
`e`, a summand may inspect all coordinates outside `P e` and strictly fewer than half inside.
Thus `2 * d + 1` private coordinates suffice for summands using at most `d` of them. There is
no disjointness requirement on the `P e`. The magnitude budget `M` bounds the range of face
values that must be tried. For a fixed input only its own tuple of values can contribute. -/
theorem exists_count_zeros_eq_sum_face_products [DecidableEq ι]
    (A : ∀ e, J e → (∀ i, X i) → ℤ) (P : E → Finset ι)
    (hlocal : ∀ e j, ∃ s : Finset ι, 2 * #s < #(P e) ∧
      DependsOn (A e j) ((s : Set ι) ∪ (P e : Set ι)ᶜ))
    (M : ℤ) (hM : ∀ x, (∑ e, (∑ j, |A e j x|) ^ 2) ≤ M) :
    ∃ B : ∀ i : ι, (∀ t : ↑({i}ᶜ : Set ι), X t) → ℤ, ∀ D : Finset (∀ i, X i),
      #{x ∈ D | ∀ e, ∑ j, A e j x = 0} =
        ∑ v ∈ Fintype.piFinset (fun _ : ι => Icc (-M) M) with ∑ i, v i = 0,
          ∑ x ∈ D, ∏ i, if B i (fun t => x t) = v i then 1 else 0 := by
  choose S hcard hA using hlocal
  have hmiss (e) (j k : J e) : ∃ i, i ∉ ((S e j : Set ι) ∪ (P e : Set ι)ᶜ) ∪
      ((S e k : Set ι) ∪ (P e : Set ι)ᶜ) := by
    have hlt : #(S e j ∪ S e k) < #(P e) := by
      have hj := hcard e j
      have hk := hcard e k
      exact (card_union_le ..).trans_lt (by omega)
    obtain ⟨i, hi, h⟩ := exists_mem_notMem_of_card_lt_card hlt
    exact ⟨i, by simpa [hi] using h⟩
  obtain ⟨B, hB⟩ := exists_sum_sq_eq_sum_faces A _ hA hmiss
  refine ⟨B, fun D => ?_⟩
  rw [card_eq_sum_ones, sum_filter, sum_comm (t := D)]
  refine sum_congr rfl fun x _ => ?_
  let b (i : ι) := B i (fun t => x t)
  have hb : b ∈ Fintype.piFinset (fun _ : ι => Icc (-M) M) :=
    Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (abs_le.mp (((hB x).2 i).trans (hM x)))
  have hz : (∑ i, b i) = 0 ↔ ∀ e, ∑ j, A e j x = 0 := by
    rw [show ∑ i, b i = _ from (hB x).1.symm]
    simp [sum_sq_eq_zero_iff]
  have hp (v : ι → ℤ) : (∏ i, if B i (fun t => x t) = v i then (1 : ℕ) else 0) =
      if b = v then 1 else 0 := by
    simp [Fintype.prod_boole, funext_iff, b]
  simp only [hp, sum_ite_eq, mem_filter, hb, true_and, hz]

end Cslib.Complexity
