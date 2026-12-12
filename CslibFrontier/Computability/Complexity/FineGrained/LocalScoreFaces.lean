/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork
public import Mathlib.Data.Int.Interval
public import Mathlib.Logic.Function.DependsOn
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Counting common zeros by face tables and triangle contractions

A face table reads all coordinates except one. Each integer score is a sum of local
functions with specified scopes. Squaring the scores separately allows the scopes
of different scores to cover every coordinate together. Only pairs within one score
must miss a coordinate. For example, each score may have its own set of private
coordinates, with each summand reading strictly fewer than half of them and arbitrary
context outside that set. The private sets may overlap.

## Main definitions

* `Cslib.Complexity.triangleFiber` forms a triangle tensor network whose vertices test
  the pair constraints and the prescribed values of the three face tables.

## Main results

* `Cslib.Complexity.exists_count_zeros_eq_sum_face_products` counts common zeros on
  any finite domain by a disjoint sum of products of face indicators. The same tables
  work on every domain. A bound on the total absolute mass of the expansion at solutions
  suffices to restrict the sum to zero-sum tuples in a bounded region.
* `Cslib.Complexity.exists_count_zeros_eq_sum_triangle_contractions` reduces the
  three-coordinate case with arbitrary pairwise constraints to a sum of contractions
  of triangles with zero-one tensors.

These are original finite counting identities.
-/

public section

namespace Cslib.Complexity

open Finset Cslib.Circuits.Frontier

variable {ι E : Type*} [Fintype ι] [Fintype E] {X : ι → Type*} {J : E → Type*}
  [∀ e, Fintype (J e)]

/-- A sum of squares splits over faces when each pair of scopes in the same score, including
a repeated scope, misses some coordinate. The absolute bound holds before any cancellation. -/
private theorem exists_sum_sq_eq_sum_faces {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    (A : ∀ e, J e → (∀ i, X i) → R) (scope : ∀ e, J e → Set ι)
    (hA : ∀ e j, DependsOn (A e j) (scope e j))
    (hmiss : ∀ e j k, ∃ i, i ∉ scope e j ∪ scope e k) :
    ∃ B : ∀ i : ι, (∀ t : ↑({i}ᶜ : Set ι), X t) → R, ∀ x : ∀ i, X i,
      (∑ e, (∑ j, A e j x) ^ 2) = ∑ i, B i (fun t => x t) ∧
      (∑ i, |B i (fun t => x t)|) ≤ ∑ e, (∑ j, |A e j x|) ^ 2 := by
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
  have expand (φ : R → R) (hφ : φ 0 = 0) :
      (∑ i : ι, ∑ e, ∑ j, ∑ k, φ (if face e j k = i then A e j x * A e k x else 0)) =
        ∑ e, ∑ j, ∑ k, φ (A e j x * A e k x) := by
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_comm_cycle (u := (univ : Finset ι))]
    simp [apply_ite φ, hφ]
  refine ⟨(expand id rfl).symm, ?_⟩
  simp only [← abs_mul]
  rw [← expand abs abs_zero]
  refine sum_le_sum fun i _ => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e _ => ?_)
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => abs_sum_le_sum_abs ..)

/-- Count common zeros by testing one tuple of face values at a time. The budget is
required only at solutions in the chosen domain. The absolute mass is at most `M`, and
since the tuple sums to zero each coordinate has magnitude at most `M / 2`. -/
theorem exists_count_zeros_eq_sum_face_products [DecidableEq ι]
    (A : ∀ e, J e → (∀ i, X i) → ℤ) (scope : ∀ e, J e → Set ι)
    (hA : ∀ e j, DependsOn (A e j) (scope e j))
    (hmiss : ∀ e j k, ∃ i, i ∉ scope e j ∪ scope e k) :
    ∃ B : ∀ i : ι, (∀ t : ↑({i}ᶜ : Set ι), X t) → ℤ, ∀ (D : Finset (∀ i, X i)) (M : ℤ),
      (∀ x ∈ D, (∀ e, ∑ j, A e j x = 0) → (∑ e, (∑ j, |A e j x|) ^ 2) ≤ M) →
      #{x ∈ D | ∀ e, ∑ j, A e j x = 0} =
        ∑ v ∈ Fintype.piFinset (fun _ : ι => Icc (-(M / 2)) (M / 2)) with
            (∑ i, v i) = 0 ∧ (∑ i, |v i|) ≤ M,
          ∑ x ∈ D, ∏ i, if B i (fun t => x t) = v i then 1 else 0 := by
  obtain ⟨B, hB⟩ := exists_sum_sq_eq_sum_faces A scope hA hmiss
  refine ⟨B, fun D M hM => ?_⟩
  rw [card_eq_sum_ones, sum_filter, sum_comm (t := D)]
  refine sum_congr rfl fun x hx => ?_
  let b (i : ι) := B i (fun t => x t)
  have hz : (∑ i, b i) = 0 ↔ ∀ e, ∑ j, A e j x = 0 := by
    rw [show ∑ i, b i = _ from (hB x).1.symm]
    simp [sum_sq_eq_zero_iff]
  have hp (v : ι → ℤ) : (∏ i, if B i (fun t => x t) = v i then (1 : ℕ) else 0) =
      if b = v then 1 else 0 := by
    simp [Fintype.prod_boole, funext_iff, b]
  simp only [hp, sum_ite_eq, mem_filter, hz]
  refine if_congr ?_ rfl rfl
  refine ⟨fun h => ?_, fun h => h.2.1⟩
  have hmass : (∑ i, |b i|) ≤ M := (hB x).2.trans (hM x hx h)
  refine ⟨Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (abs_le.mp ?_), h, hmass⟩
  have hrest : (∑ k ∈ univ.erase i, b k) = -b i :=
    eq_neg_of_add_eq_zero_left ((sum_erase_add _ b (mem_univ i)).trans (hz.mpr h))
  have hle := abs_sum_le_sum_abs b (univ.erase i)
  rw [hrest, abs_neg] at hle
  rw [← sum_erase_add _ (fun k => |b k|) (mem_univ i)] at hmass
  omega

/-- A triangle with edge `i` opposite vertex `i`. Each tensor reads its two incident
edges and tests both a pair constraint and a prescribed value of the corresponding table. -/
@[expose] def triangleFiber {U : Type*}
    (B : ∀ i : Fin 3, (↑({i}ᶜ : Set (Fin 3)) → U) → ℤ)
    (P : ∀ i : Fin 3, (↑({i}ᶜ : Set (Fin 3)) → U) → Bool) (v : Fin 3 → ℤ) :
    TensorNetwork ℕ U (Fin 3) (Fin 3) where
  src e := e + 1
  tgt e := e + 2
  tensor i x := if P i (fun t => x t) ∧ B i (fun t => x t) = v i then 1 else 0
  tensor_congr i x y h := by
    have htri : ∀ e i : Fin 3, e ≠ i → e + 1 = i ∨ e + 2 = i := by decide
    have he : (fun t : ↑({i}ᶜ : Set (Fin 3)) => x t) =
        (fun t : ↑({i}ᶜ : Set (Fin 3)) => y t) :=
      funext fun t => h t (htri t i t.property)
    rw [he]

/-- With three input blocks, count the joint zeros satisfying arbitrary pair constraints
by contracting one zero-one triangle for each candidate tuple. Choosing the constraints
after the tables allows the same reduction to answer every such query. -/
theorem exists_count_zeros_eq_sum_triangle_contractions {U : Type*} [Fintype U]
    (A : ∀ e, J e → (Fin 3 → U) → ℤ) (scope : ∀ e, J e → Set (Fin 3))
    (hA : ∀ e j, DependsOn (A e j) (scope e j))
    (hmiss : ∀ e j k, ∃ i, i ∉ scope e j ∪ scope e k) :
    ∃ B : ∀ i : Fin 3, (↑({i}ᶜ : Set (Fin 3)) → U) → ℤ,
      ∀ (P : ∀ i : Fin 3, (↑({i}ᶜ : Set (Fin 3)) → U) → Bool) (M : ℤ),
      (∀ x : Fin 3 → U, (∀ i, P i (fun t => x t)) → (∀ e, ∑ j, A e j x = 0) →
        (∑ e, (∑ j, |A e j x|) ^ 2) ≤ M) →
      #{x : Fin 3 → U | (∀ i, P i (fun t => x t)) ∧ ∀ e, ∑ j, A e j x = 0} =
        ∑ v ∈ Fintype.piFinset (fun _ : Fin 3 => Icc (-(M / 2)) (M / 2)) with
            (∑ i, v i) = 0 ∧ (∑ i, |v i|) ≤ M,
          (triangleFiber B P v).contraction := by
  obtain ⟨B, hB⟩ := exists_count_zeros_eq_sum_face_products (X := fun _ => U) A scope hA hmiss
  refine ⟨B, fun P M hM => ?_⟩
  have hc := hB {x : Fin 3 → U | ∀ i, P i (fun t => x t)} M
    (fun x hx => hM x (mem_filter.mp hx).2)
  rw [filter_filter] at hc
  rw [hc]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_filter, TensorNetwork.contraction]
  refine sum_congr rfl fun x _ => ?_
  simp only [triangleFiber, Fintype.prod_boole, forall_and]
  rw [ite_and]
  congr 2

end Cslib.Complexity
