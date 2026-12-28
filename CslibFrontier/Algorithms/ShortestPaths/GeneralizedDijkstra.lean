/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.QuasiInverse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Abel

/-!
# The generalized Dijkstra algorithm in selective dioids

Let `S` be an idempotent semiring whose canonical order is a partial order
(`CanonicallyOrderedAdd`) and in which `1` is the largest element. Gondran and Minoux
([GondranMinoux2008], Chapter 4, §4.3) show that the least solution `b A*` of the row system
`z = z A + b` can be computed greedily: the component of `b` that is largest is already final,
and removing that index leaves a system of the same kind. Over `(ℝ≥0 ∪ {+∞}, min, +)`, where
`0` is the largest element of the canonical order, this is Dijkstra's algorithm.

Indices that have been settled are handled by masking: `dijkstraMask T A` zeroes the rows and
columns of `A` indexed by `T`, so those components of the system are fixed to their right-hand
side. In such a dioid every matrix is stable at `card V - 1` (Theorem 1 of the same chapter,
through `Cslib.Algorithms.ShortestPaths.one_add_pow_eq_of_cycleAbsorbed`), so no existence
hypothesis is needed. Mathlib's `MinTropical R` carries the order dual to its canonical one and is
not an instance of the hypotheses here.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.dijkstraMask`: `A` with the rows and columns in `T` set to `0`.
* `Cslib.Algorithms.ShortestPaths.dijkstraRelax`: settle `u` and relax its out-arcs,
  `b j ↦ b j + b u * A u j` for the unsettled `j`.
* `Cslib.Algorithms.ShortestPaths.generalizedDijkstra`: settle a largest unsettled component,
  relax, and repeat until every index is settled ([GondranMinoux2008], Chapter 4, Algorithm 3).

## Main results

* `Cslib.Algorithms.ShortestPaths.vecMul_partialStar_apply_eq_of_le`: a largest component of `b`
  is final, `(b A*) u = b u` ([GondranMinoux2008], Chapter 4, Theorem 6).
* `Cslib.Algorithms.ShortestPaths.vecMul_partialStar_dijkstraRelax`: settling a largest
  component and relaxing leaves the least solution unchanged (the reduction in the proof of
  Theorem 6).
* `Cslib.Algorithms.ShortestPaths.generalizedDijkstra_eq`: the algorithm returns `b A*`, the
  least solution of `z = z A + b`.

## References

* [M. Gondran, M. Minoux, *Graphs, Dioids and Semirings*][GondranMinoux2008]
-/

public section

open Finset Matrix

namespace Cslib.Algorithms.ShortestPaths

variable {V S : Type*}

/-! ### Order facts in idempotent canonically ordered semirings -/

section Order

variable [Semiring S] [PartialOrder S] [CanonicallyOrderedAdd S]

private theorem add_eq_right_of_le [IsAddIdempotent S] {a x : S} (h : a ≤ x) : a + x = x := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  rw [← add_assoc, IsAddIdempotent.add_idem]

private theorem add_le_of_le_of_le [IsAddIdempotent S] {a b x : S} (ha : a ≤ x) (hb : b ≤ x) :
    a + b ≤ x := by
  have : a + b + x = x := by rw [add_assoc, add_eq_right_of_le hb, add_eq_right_of_le ha]
  rw [← this]
  exact le_self_add

private theorem sum_le_of_forall_le [IsAddIdempotent S] {ι : Type*} {s : Finset ι} {f : ι → S}
    {x : S} (h : ∀ i ∈ s, f i ≤ x) : ∑ i ∈ s, f i ≤ x :=
  Finset.sum_induction f (· ≤ x) (fun _ _ => add_le_of_le_of_le) zero_le h

private theorem le_sum_of_mem {ι : Type*} {s : Finset ι} {f : ι → S} {i : ι}
    (hi : i ∈ s) : f i ≤ ∑ j ∈ s, f j := by
  classical
  rw [← add_sum_erase s f hi]
  exact le_self_add

private theorem mul_le_mul_of_le_left' {a b : S} (c : S) (h : a ≤ b) : c * a ≤ c * b := by
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  rw [mul_add]
  exact le_self_add

private theorem mul_le_of_le_one {a b : S} (hb : b ≤ 1) : a * b ≤ a := by
  simpa using mul_le_mul_of_le_left' a hb

end Order

/-! ### Least pre-fixed points -/

section PreFixed

variable [Fintype V] [Semiring S] [PartialOrder S] [CanonicallyOrderedAdd S]

private theorem vecMul_apply_le_vecMul_apply [IsAddIdempotent S] {x y : V → S} (M : Matrix V V S)
    (h : ∀ i, x i ≤ y i) (j : V) : (x ᵥ* M) j ≤ (y ᵥ* M) j := by
  simp only [vecMul, dotProduct]
  refine sum_le_of_forall_le fun i _ => ?_
  obtain ⟨d, hd⟩ := exists_add_of_le (h i)
  calc x i * M i j ≤ x i * M i j + d * M i j := le_self_add
    _ = y i * M i j := by rw [hd, add_mul]
    _ ≤ _ := le_sum_of_mem (f := fun i => y i * M i j) (mem_univ i)

/-- `b ≤ b A⁽ᵏ⁾`, entrywise. -/
theorem le_vecMul_partialStar_apply [DecidableEq V] (M : Matrix V V S) (b : V → S) (k : ℕ)
    (j : V) :
    b j ≤ (b ᵥ* partialStar M k) j := by
  cases k with
  | zero => simp
  | succ k =>
    rw [partialStar_succ', vecMul_add, vecMul_one, Pi.add_apply]
    exact le_self_add

/-- **Least pre-fixed point.** In an idempotent canonically ordered semiring, every `z` with
`z A + b ≤ z` lies above each `b A⁽ᵏ⁾`. -/
theorem vecMul_partialStar_apply_le [DecidableEq V] [IsAddIdempotent S] {M : Matrix V V S}
    {b z : V → S} (hz : ∀ j, (z ᵥ* M) j + b j ≤ z j) (k : ℕ) (j : V) :
    (b ᵥ* partialStar M k) j ≤ z j := by
  induction k generalizing j with
  | zero => simpa using le_add_self.trans (hz j)
  | succ k ih =>
    rw [partialStar_succ', vecMul_add, vecMul_one, ← vecMul_vecMul, Pi.add_apply, add_comm]
    exact (add_le_of_le_of_le
      ((vecMul_apply_le_vecMul_apply M ih j).trans le_self_add) le_add_self).trans (hz j)

end PreFixed

/-! ### Dioids in which `1` is the largest element -/

section TopOne

variable [Semiring S] [PartialOrder S] [CanonicallyOrderedAdd S] [IsAddIdempotent S]

/-- When `1` is the largest element, every matrix absorbs its circuits. -/
theorem cycleAbsorbed_of_le_one {V : Type*} (hone : ∀ a : S, a ≤ 1) (M : Matrix V V S) :
    CycleAbsorbed M := fun _ _ _ => by
  rw [add_comm]
  exact add_eq_right_of_le (hone _)

variable [Fintype V] [DecidableEq V]

/-- When `1` is the largest element, every matrix is stable at `card V - 1`
([GondranMinoux2008], Chapter 4, Theorem 1). -/
theorem partialStar_succ_card_sub_one (hone : ∀ a : S, a ≤ 1) (M : Matrix V V S) :
    partialStar M (Fintype.card V - 1 + 1) = partialStar M (Fintype.card V - 1) := by
  rw [partialStar_eq_one_add_pow, partialStar_eq_one_add_pow,
    one_add_pow_eq_of_cycleAbsorbed (cycleAbsorbed_of_le_one hone M) (Nat.le_succ _)]

/-- `A` with the rows and columns indexed by the settled set `T` replaced by `0`. -/
@[expose] def dijkstraMask (T : Finset V) (A : Matrix V V S) : Matrix V V S :=
  Matrix.of fun i j => if i ∈ T ∨ j ∈ T then 0 else A i j

omit [Fintype V] [PartialOrder S] [CanonicallyOrderedAdd S] [IsAddIdempotent S] in
theorem dijkstraMask_apply (T : Finset V) (A : Matrix V V S) (i j : V) :
    dijkstraMask T A i j = if i ∈ T ∨ j ∈ T then 0 else A i j := rfl

omit [PartialOrder S] [CanonicallyOrderedAdd S] [IsAddIdempotent S] in
/-- A settled row of `A⁽ᵏ⁾` is a row of the identity. -/
theorem partialStar_dijkstraMask_apply_of_mem {T : Finset V} (A : Matrix V V S) {i : V}
    (hi : i ∈ T) (k : ℕ) (j : V) :
    partialStar (dijkstraMask T A) k i j = (1 : Matrix V V S) i j := by
  cases k with
  | zero => simp
  | succ k =>
    rw [partialStar_succ, Matrix.add_apply, Matrix.mul_apply,
      sum_eq_zero fun l _ => by simp [dijkstraMask_apply, hi], add_zero]

omit [PartialOrder S] [CanonicallyOrderedAdd S] [IsAddIdempotent S] in
/-- A settled column receives nothing. -/
theorem vecMul_dijkstraMask_apply_of_mem {T : Finset V} (A : Matrix V V S) (z : V → S) {j : V}
    (hj : j ∈ T) : (z ᵥ* dijkstraMask T A) j = 0 := by
  simp [vecMul, dotProduct, dijkstraMask_apply, hj]

/-- The stable value solves its system: `b A* = (b A*) A + b`. -/
private theorem vecMul_star_eq (hone : ∀ a : S, a ≤ 1) (M : Matrix V V S) (b : V → S) :
    b ᵥ* partialStar M (Fintype.card V - 1) =
      (b ᵥ* partialStar M (Fintype.card V - 1)) ᵥ* M + b := by
  conv_lhs => rw [partialStar_eq_one_add_mul_self (partialStar_succ_card_sub_one hone M)]
  rw [vecMul_add, vecMul_one, vecMul_vecMul, add_comm]

/-- **A largest component is final** ([GondranMinoux2008], Chapter 4, Theorem 6). If `1` is the
largest element and `u` is unsettled with `b i ≤ b u` for every unsettled `i`, then
`(b A⁽ᵏ⁾) u = b u` for the system with settled set `T`. -/
theorem vecMul_partialStar_apply_eq_of_le (hone : ∀ a : S, a ≤ 1) {T : Finset V}
    (A : Matrix V V S) {b : V → S} {u : V} (hu : u ∉ T) (hb : ∀ i ∉ T, b i ≤ b u)
    (k : ℕ) :
    (b ᵥ* partialStar (dijkstraMask T A) k) u = b u := by
  refine le_antisymm ?_ (le_vecMul_partialStar_apply _ b k u)
  simp only [vecMul, dotProduct]
  refine sum_le_of_forall_le fun i _ => ?_
  by_cases hi : i ∈ T
  · rw [partialStar_dijkstraMask_apply_of_mem A hi,
      Matrix.one_apply_ne (by rintro rfl; exact hu hi),
      mul_zero]
    exact zero_le
  · exact (mul_le_of_le_one (hone _)).trans (hb i hi)

/-- Settle `u` and relax its out-arcs: `b j ↦ b j + b u * A u j` for the indices `j` that stay
unsettled. -/
@[expose] def dijkstraRelax (T : Finset V) (A : Matrix V V S) (b : V → S) (u : V) : V → S :=
  fun j => if j ∈ insert u T then b j else b j + b u * A u j

omit [PartialOrder S] [CanonicallyOrderedAdd S] [IsAddIdempotent S] in
private theorem vecMul_dijkstraMask_insert_add {T : Finset V} (A : Matrix V V S) (z : V → S)
    {u j : V} (hu : u ∉ T) (hj : j ∉ insert u T) :
    (z ᵥ* dijkstraMask T A) j = (z ᵥ* dijkstraMask (insert u T) A) j + z u * A u j := by
  have hjT : j ∉ T := fun h => hj (mem_insert_of_mem h)
  simp only [vecMul, dotProduct, dijkstraMask_apply, mem_insert, hj, hjT, or_false]
  rw [← add_sum_erase _ _ (mem_univ u), ← add_sum_erase _ _ (mem_univ u), add_comm (_ * _)]
  simp only [hu, true_or, ↓reduceIte, mul_zero, zero_add]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  simp [(mem_erase.mp hi).1]

private theorem dijkstra_reduction_le (hone : ∀ a : S, a ≤ 1) {T : Finset V} (A : Matrix V V S)
    {b : V → S} {u : V} (hu : u ∉ T) (hb : ∀ i ∉ T, b i ≤ b u) (j : V) :
    (dijkstraRelax T A b u ᵥ* partialStar (dijkstraMask (insert u T) A)
        (Fintype.card V - 1)) j ≤
      (b ᵥ* partialStar (dijkstraMask T A) (Fintype.card V - 1)) j := by
  set z := b ᵥ* partialStar (dijkstraMask T A) (Fintype.card V - 1) with hzdef
  have hz : ∀ j, z j = (z ᵥ* dijkstraMask T A) j + b j := fun j =>
    congrFun (vecMul_star_eq hone (dijkstraMask T A) b) j
  have hzu : z u = b u := vecMul_partialStar_apply_eq_of_le hone A hu hb _
  refine vecMul_partialStar_apply_le (fun j => ?_) _ j
  by_cases hj : j ∈ insert u T
  · rw [vecMul_dijkstraMask_apply_of_mem A z hj, zero_add]
    simpa [dijkstraRelax, hj] using le_vecMul_partialStar_apply (dijkstraMask T A) b _ j
  · have hjT : j ∉ T := fun h => hj (mem_insert_of_mem h)
    have hsum : (z ᵥ* dijkstraMask T A) j ≤ z j := by
      rw [hz j]
      exact le_self_add
    rw [vecMul_dijkstraMask_insert_add A z hu hj] at hsum
    simp only [dijkstraRelax, hj, ↓reduceIte]
    rw [← add_assoc]
    refine add_le_of_le_of_le (add_le_of_le_of_le (le_self_add.trans hsum)
      (le_vecMul_partialStar_apply _ b _ j)) ?_
    rw [← hzu]
    exact le_add_self.trans hsum

private theorem dijkstra_reduction_ge (hone : ∀ a : S, a ≤ 1) {T : Finset V} (A : Matrix V V S)
    {b : V → S} {u : V} (hu : u ∉ T) (hb : ∀ i ∉ T, b i ≤ b u) (j : V) :
    (b ᵥ* partialStar (dijkstraMask T A) (Fintype.card V - 1)) j ≤
      (dijkstraRelax T A b u ᵥ* partialStar (dijkstraMask (insert u T) A)
        (Fintype.card V - 1)) j := by
  set b' := dijkstraRelax T A b u
  set P' := partialStar (dijkstraMask (insert u T) A) (Fintype.card V - 1)
  set w := b' ᵥ* P'
  have hw : ∀ j, w j = (w ᵥ* dijkstraMask (insert u T) A) j + b' j := fun j =>
    congrFun (vecMul_star_eq hone (dijkstraMask (insert u T) A) b') j
  have hwT : ∀ i ∈ insert u T, w i = b i := fun i hi => by
    rw [hw i, vecMul_dijkstraMask_apply_of_mem A _ hi, zero_add]
    simp [b', dijkstraRelax, hi]
  have hb' : ∀ l ∉ insert u T, b' l ≤ b u := fun l hl => by
    simp only [b', dijkstraRelax, hl, ↓reduceIte]
    exact add_le_of_le_of_le (hb l fun h => hl (mem_insert_of_mem h))
      (mul_le_of_le_one (hone _))
  have hwle : ∀ i ∉ T, w i ≤ b u := fun i hi => by
    by_cases hiu : i = u
    · rw [hiu, hwT u (mem_insert_self u T)]
    · have hi' : i ∉ insert u T := by simp [hiu, hi]
      change (b' ᵥ* P') i ≤ b u
      simp only [vecMul, dotProduct]
      refine sum_le_of_forall_le fun l _ => ?_
      by_cases hl : l ∈ insert u T
      · rw [show P' l i = (1 : Matrix V V S) l i from
          partialStar_dijkstraMask_apply_of_mem A hl _ i,
          Matrix.one_apply_ne (by rintro rfl; exact hi' hl), mul_zero]
        exact zero_le
      · exact (mul_le_of_le_one (hone _)).trans (hb' l hl)
  refine vecMul_partialStar_apply_le (fun j => ?_) _ j
  by_cases hjT : j ∈ T
  · rw [vecMul_dijkstraMask_apply_of_mem A w hjT, zero_add, hwT j (mem_insert_of_mem hjT)]
  by_cases hju : j = u
  · subst hju
    rw [hwT j (mem_insert_self j T)]
    simp only [vecMul, dotProduct]
    refine add_le_of_le_of_le (sum_le_of_forall_le fun i _ => ?_) le_rfl
    by_cases hi : i ∈ T
    · simp [dijkstraMask_apply, hi]
    · exact (mul_le_of_le_one (hone _)).trans (hwle i hi)
  · have hj : j ∉ insert u T := by simp [hju, hjT]
    rw [vecMul_dijkstraMask_insert_add A w hu hj, hwT u (mem_insert_self u T)]
    rw [hw j]
    simp only [b', dijkstraRelax, hj, ↓reduceIte]
    calc (w ᵥ* dijkstraMask (insert u T) A) j + b u * A u j + b j
        = (w ᵥ* dijkstraMask (insert u T) A) j + (b j + b u * A u j) := by abel
      _ ≤ _ := le_rfl

/-- **Reduction step** (proof of [GondranMinoux2008], Chapter 4, Theorem 6): settling a largest
unsettled component `u` and relaxing its out-arcs leaves the least solution unchanged. -/
theorem vecMul_partialStar_dijkstraRelax (hone : ∀ a : S, a ≤ 1) {T : Finset V}
    (A : Matrix V V S) {b : V → S} {u : V} (hu : u ∉ T) (hb : ∀ i ∉ T, b i ≤ b u) :
    dijkstraRelax T A b u ᵥ* partialStar (dijkstraMask (insert u T) A) (Fintype.card V - 1) =
      b ᵥ* partialStar (dijkstraMask T A) (Fintype.card V - 1) :=
  funext fun j => le_antisymm (dijkstra_reduction_le hone A hu hb j)
    (dijkstra_reduction_ge hone A hu hb j)

end TopOne

/-! ### The algorithm -/

section Algorithm

variable [Fintype V] [DecidableEq V] [Semiring S] [LinearOrder S] [CanonicallyOrderedAdd S]
  [IsAddIdempotent S]

/-- One pass of the generalized Dijkstra algorithm on the settled set `T` with current labels
`b`: if some index is unsettled, settle one with the largest label, relax, and continue
([GondranMinoux2008], Chapter 4, Algorithm 3). -/
noncomputable def dijkstraFrom (A : Matrix V V S) (T : Finset V) (b : V → S) : V → S :=
  if h : (univ \ T).Nonempty then
    have hex := exists_max_image (univ \ T) b h
    dijkstraFrom A (insert hex.choose T) (dijkstraRelax T A b hex.choose)
  else b
termination_by (univ \ T).card
decreasing_by
  refine card_lt_card ((ssubset_iff_of_subset
    (sdiff_subset_sdiff le_rfl (subset_insert _ _))).2 ⟨hex.choose, hex.choose_spec.1, ?_⟩)
  simp

/-- The generalized Dijkstra algorithm, started with nothing settled. -/
noncomputable def generalizedDijkstra (A : Matrix V V S) (b : V → S) : V → S :=
  dijkstraFrom A ∅ b

omit [LinearOrder S] [CanonicallyOrderedAdd S] [IsAddIdempotent S] in
private theorem partialStar_zero_matrix (k : ℕ) : partialStar (0 : Matrix V V S) k = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [partialStar_succ, zero_mul, add_zero]

/-- Running the algorithm from settled set `T` returns the least solution of the masked system. -/
theorem dijkstraFrom_eq (hone : ∀ a : S, a ≤ 1) (A : Matrix V V S) (T : Finset V)
    (b : V → S) :
    dijkstraFrom A T b = b ᵥ* partialStar (dijkstraMask T A) (Fintype.card V - 1) := by
  induction T, b using dijkstraFrom.induct A with
  | case1 T b h hex ih =>
    rw [dijkstraFrom]
    simp only [h, ↓reduceDIte]
    rw [ih]
    have hu := mem_sdiff.mp hex.choose_spec.1
    exact vecMul_partialStar_dijkstraRelax hone A hu.2
      fun i hi => hex.choose_spec.2 i (mem_sdiff.mpr ⟨mem_univ i, hi⟩)
  | case2 T b h =>
    rw [dijkstraFrom]
    simp only [h, ↓reduceDIte]
    have hT : T = univ := by
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
      exact eq_univ_of_forall fun i => h (mem_univ i)
    have hmask : dijkstraMask T A = 0 := by
      ext i j
      simp [dijkstraMask_apply, hT]
    rw [hmask, partialStar_zero_matrix, vecMul_one]

/-- **Correctness of the generalized Dijkstra algorithm** ([GondranMinoux2008], Chapter 4,
Theorem 6 and Algorithm 3): in an idempotent semiring whose canonical order is total and has `1`
as its largest element, the algorithm returns `b A*`, the least solution of `z = z A + b`
(`Cslib.Algorithms.ShortestPaths.mul_partialStar_isLeast`). Taking `b` the `i`-th unit row gives
the `i`-th row of `A*`. -/
theorem generalizedDijkstra_eq (hone : ∀ a : S, a ≤ 1) (A : Matrix V V S) (b : V → S) :
    generalizedDijkstra A b = b ᵥ* partialStar A (Fintype.card V - 1) := by
  rw [generalizedDijkstra, dijkstraFrom_eq hone,
    show dijkstraMask ∅ A = A from by ext i j; simp [dijkstraMask_apply]]

/-- The Dijkstra output solves `z = z A + b` and lies below every solution. -/
theorem generalizedDijkstra_isLeast (hone : ∀ a : S, a ≤ 1) (A : Matrix V V S) (b : V → S) :
    generalizedDijkstra A b = generalizedDijkstra A b ᵥ* A + b ∧
      ∀ z : V → S, z = z ᵥ* A + b → ∀ j, generalizedDijkstra A b j ≤ z j := by
  rw [generalizedDijkstra_eq hone]
  refine ⟨vecMul_star_eq hone A b, fun z hz j => ?_⟩
  exact vecMul_partialStar_apply_le (fun j => (congrFun hz j).ge) _ j

end Algorithm

end Cslib.Algorithms.ShortestPaths
