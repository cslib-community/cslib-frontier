/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Nondeterministic.PartitionCover
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Local bounds for unambiguous communication of inequality

In a partition of the off-diagonal entries of an `m × m` matrix into rectangles, let
`A i` and `B j` be the sets of rectangles containing row `i` and column `j`, respectively.
Then `#(A i ∩ B j)` is zero on the diagonal and one everywhere else. Conversely, any
such **1-cross intersecting** set pair system gives a partition, one rectangle per witness.

Write `a` and `b` for upper bounds on the sizes of these two sets. They measure the local
cost to each party. King, Magnan and Palmer proved `log m ≤ √(a b)`
[KingMagnanPalmer2026, Theorem 1, p. 2]. Here we prove the stronger bound

`log m ≤ ((1 + log (5/2)) / 2) √(a b)`.

In particular, for `a = b = n`, we get `m ≤ (√(5e/2))^n`, where `√(5e/2) < 2.607 < e`.
This finite bound answers [KingMagnanPalmer2026, Problem 6, p. 5] affirmatively.

## Proof idea

Give the inputs nonnegative masses `p i`, with total `M`, and put `q i = √(p i)`.
For a rectangle `L × R` let `x = √(p(L) p(R))`. At scale `t > 0`, project orthogonally onto
the span of `q` and the vectors `q|L` for rectangles with `x > 5t/4`. For this projection `P`,
the sum of `2 qᵢ qⱼ Pᵢⱼ / t - Pᵢⱼ²` is `2M/t - rank P`.

The key saving comes from the disjoint sides. Reflection `2P - I` is an isometry, so
`2 ⟪P(q|L), q|R⟫ ≤ x`. On a large rectangle the inner product vanishes, and we charge
one dimension for it. On every other rectangle, completing the square gives cost
`(x/t)²` up to `x/t = 1/2` and `x/t - 1/4` thereafter. The latter reaches one at `5/4`.
Integrating from zero to `M` gives `(1 + log (5/2)) x - x²/M`. The quadratic terms
cancel exactly against the diagonal contributions because the rectangles partition
the off-diagonal entries. This yields a weighted entropy bound and then a Kraft inequality.

## Main results

The following are original results.

* `IsPartitionCover.entropy_le_of_ne`: a weighted lower bound on the sum of the geometric
  means of rectangle side masses.
* `sum_exp_le_one_of_one_cross`: a Kraft inequality with reciprocal costs per witness.
* `card_le_exp_of_one_cross`: the asymmetric bound for arbitrary finite sets of witnesses
  on each input, even in an infinite ambient type.
* `IsPartitionCover.card_le_pow_of_ne_submatrix`: the local bound on the order of any
  forced inequality submatrix of a relation.

## References

* [D. King, V. Magnan and C. Palmer, *1-cross intersecting set pair systems are small*]
  [KingMagnanPalmer2026], arXiv:2609.23891v1, Theorem 1 and Problem 6.
-/

public section

namespace Cslib.Communication.Nondeterministic

open Finset Real
open scoped InnerProductSpace

variable {X κ : Type*} [Fintype X]

/-! ### Integrals of the diagonal and rectangle costs -/

open Set (EqOn notMem_uIcc_of_lt uIoo uIoo_of_le)
open intervalIntegral

private noncomputable def diagonalCost (p t : ℝ) : ℝ :=
  if t < p then 1 else 2 * (p / t) - (p / t) ^ 2

private noncomputable def rectangleCost (x t : ℝ) : ℝ :=
  if 5 * t < 4 * x then 1 else if t < 2 * x then x / t - 1 / 4 else (x / t) ^ 2

private theorem integral_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    IntervalIntegrable (fun t => c / t) MeasureTheory.volume a b ∧
      (∫ t in a..b, c / t) = c * Real.log (b / a) := by
  have hn := notMem_uIcc_of_lt ha hb
  refine ⟨(continuousOn_const.div continuousOn_id
    (fun _ h => ne_of_mem_of_not_mem h hn)).intervalIntegrable, ?_⟩
  rw [← integral_inv_of_pos ha hb, ← intervalIntegral.integral_const_mul]
  simp [div_eq_mul_inv]

private theorem integral_ratio_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    IntervalIntegrable (fun t => (c / t) ^ 2) MeasureTheory.volume a b ∧
      (∫ t in a..b, (c / t) ^ 2) = c ^ 2 / a - c ^ 2 / b := by
  have hn := notMem_uIcc_of_lt ha hb
  refine ⟨((continuousOn_const.div continuousOn_id
    (fun _ h => ne_of_mem_of_not_mem h hn)).pow 2).intervalIntegrable, ?_⟩
  have h := integral_zpow (n := -2) (Or.inr ⟨by norm_num, hn⟩)
  norm_num [zpow_neg] at h
  simp_rw [div_pow, div_eq_mul_inv, intervalIntegral.integral_const_mul, h]
  ring

private theorem integral_diagonalCost {p M : ℝ} (hp : 0 ≤ p) (hle : p ≤ M) :
    IntervalIntegrable (diagonalCost p) MeasureTheory.volume 0 M ∧
      (∫ t in (0 : ℝ)..M, diagonalCost p t) =
        2 * p * (Real.log M - Real.log p) + p ^ 2 / M := by
  rcases hp.eq_or_lt with rfl | hp
  · have h : EqOn (diagonalCost 0) (fun _ => 0) (uIoo 0 M) := by
      rw [uIoo_of_le hle]
      exact fun t ht => by simp [diagonalCost, ht.1.not_gt]
    rw [intervalIntegrable_congr_uIoo h, integral_congr_uIoo h]
    simp
  have hM := hp.trans_le hle
  obtain ⟨hi, hi'⟩ := integral_ratio hp hM p
  obtain ⟨hs, hs'⟩ := integral_ratio_sq hp hM p
  have h₁ : EqOn (diagonalCost p) (fun _ => 1) (uIoo 0 p) := by
    rw [uIoo_of_le hp.le]
    exact fun _ ht => ite_eq_left ht.2
  have h₂ : EqOn (diagonalCost p) (fun t => 2 * (p / t) - (p / t) ^ 2) (uIoo p M) := by
    rw [uIoo_of_le hle]
    exact fun _ ht => ite_eq_right ht.1.not_gt
  have hleft := intervalIntegrable_const.congr_uIoo (μ := MeasureTheory.volume) h₁.symm
  have hright := ((hi.const_mul 2).sub hs).congr_uIoo h₂.symm
  refine ⟨hleft.trans hright, ?_⟩
  rw [← integral_add_adjacent_intervals hleft hright, integral_congr_uIoo h₁,
    integral_congr_uIoo h₂, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_sub (hi.const_mul 2) hs,
    intervalIntegral.integral_const_mul, hi', hs', Real.log_div hM.ne' hp.ne']
  field_simp
  ring

private theorem integral_rectangleCost {x M : ℝ} (hx : 0 ≤ x) (hle : 2 * x ≤ M) :
    IntervalIntegrable (rectangleCost x) MeasureTheory.volume 0 M ∧
      (∫ t in (0 : ℝ)..M, rectangleCost x t) =
        (1 + Real.log (5 / 2)) * x - x ^ 2 / M := by
  rcases hx.eq_or_lt with rfl | hx
  · have h : EqOn (rectangleCost 0) (fun _ => 0) (uIoo 0 M) := by
      rw [uIoo_of_le (by simpa using hle)]
      intro t ht
      simp [rectangleCost, ht.1.not_gt, (mul_pos (by norm_num : (0 : ℝ) < 5) ht.1).not_gt]
    rw [intervalIntegrable_congr_uIoo h, integral_congr_uIoo h]
    simp
  have ha : 0 < 4 * x / 5 := by positivity
  have hb : 0 < 2 * x := by positivity
  obtain ⟨hi, hi'⟩ := integral_ratio ha hb x
  obtain ⟨hs, hs'⟩ := integral_ratio_sq hb (hb.trans_le hle) x
  have h₁ : EqOn (rectangleCost x) (fun _ => 1) (uIoo 0 (4 * x / 5)) := by
    rw [uIoo_of_le ha.le]
    exact fun _ ht => ite_eq_left (by linarith [ht.2])
  have h₂ : EqOn (rectangleCost x) (fun t => x / t - 1 / 4) (uIoo (4 * x / 5) (2 * x)) := by
    rw [uIoo_of_le (by linarith : 4 * x / 5 ≤ 2 * x)]
    intro t ht
    rw [rectangleCost, ite_eq_right (by linarith [ht.1]), ite_eq_left ht.2]
  have h₃ : EqOn (rectangleCost x) (fun t => (x / t) ^ 2) (uIoo (2 * x) M) := by
    rw [uIoo_of_le hle]
    intro t ht
    rw [rectangleCost, ite_eq_right (by linarith [ht.1]), ite_eq_right ht.1.not_gt]
  have hleft := intervalIntegrable_const.congr_uIoo (μ := MeasureTheory.volume) h₁.symm
  have hmid := (hi.sub intervalIntegrable_const).congr_uIoo h₂.symm
  have hright := hs.congr_uIoo h₃.symm
  have hratio : 2 * x / (4 * x / 5) = 5 / 2 := by
    field_simp
    norm_num
  refine ⟨(hleft.trans hmid).trans hright, ?_⟩
  rw [← integral_add_adjacent_intervals (hleft.trans hmid) hright,
    ← integral_add_adjacent_intervals hleft hmid, integral_congr_uIoo h₁,
    integral_congr_uIoo h₂, integral_congr_uIoo h₃, intervalIntegral.integral_const,
    smul_eq_mul,
    intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, hi', hs', hratio]
  field_simp
  ring

/-! ### A projection at a single scale -/

private noncomputable def massVector (p : X → ℝ) (s : Finset X) : EuclideanSpace ℝ X :=
  ∑ i ∈ s, √(p i) • EuclideanSpace.basisFun X ℝ i

private theorem norm_massVector {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (s : Finset X) :
    ‖massVector p s‖ = √(∑ i ∈ s, p i) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, massVector,
    (EuclideanSpace.basisFun X ℝ).orthonormal.inner_sum]
  simp [Real.mul_self_sqrt (hp _)]

private theorem inner_massVector_disjoint {s u : Finset X} (h : Disjoint s u) (p : X → ℝ) :
    ⟪massVector p s, massVector p u⟫_ℝ = 0 := by
  classical
  simp only [massVector, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun X ℝ).orthonormal]
  exact sum_eq_zero fun i hi => by simp [disjoint_left.mp h.symm hi]

private noncomputable def entry (U : Submodule ℝ (EuclideanSpace ℝ X)) (i j : X) : ℝ :=
  ⟪U.starProjection (EuclideanSpace.basisFun X ℝ i), EuclideanSpace.basisFun X ℝ j⟫_ℝ

private theorem weighted_entry_sum (U : Submodule ℝ (EuclideanSpace ℝ X))
    (p : X → ℝ) (s u : Finset X) :
    ∑ i ∈ s, ∑ j ∈ u, (√(p i) * √(p j)) * entry U i j =
      ⟪U.starProjection (massVector p s), massVector p u⟫_ℝ := by
  rw [sum_comm]
  simp only [massVector, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, entry, mul_assoc, mul_left_comm]

private theorem sum_sq_entry (U : Submodule ℝ (EuclideanSpace ℝ X)) :
    ∑ i, ∑ j, (entry U i j) ^ 2 = (Module.finrank ℝ U : ℝ) := by
  have h : LinearMap.IsProj U U.starProjection.toLinearMap :=
    ⟨U.starProjection_apply_mem, fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  rw [← h.trace, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun X ℝ)]
  refine sum_congr rfl fun i _ => ?_
  simp only [entry, OrthonormalBasis.sum_sq_inner_left, ContinuousLinearMap.coe_coe]
  rw [real_inner_comm]
  exact (U.re_inner_starProjection_eq_normSq _).symm

-- Reflecting in U bounds every off-diagonal compression of the projection.
private theorem twice_inner_projection_le (U : Submodule ℝ (EuclideanSpace ℝ X))
    (v w : EuclideanSpace ℝ X) :
    2 * ⟪U.starProjection v, w⟫_ℝ - ⟪v, w⟫_ℝ ≤ ‖v‖ * ‖w‖ := by
  have h := real_inner_le_norm (U.reflection v) w
  rw [LinearIsometryEquiv.norm_map, Submodule.reflection_apply, inner_sub_left, two_smul,
    inner_add_left, ← two_mul] at h
  exact h

private theorem diagonal_entry_bound (U : Submodule ℝ (EuclideanSpace ℝ X))
    (i : X) {p t : ℝ} (ht : 0 < t) :
    diagonalCost p t + (2 / t * (p * entry U i i) - (entry U i i) ^ 2) ≤ 2 / t * p := by
  have h := twice_inner_projection_le U (EuclideanSpace.basisFun X ℝ i)
    (EuclideanSpace.basisFun X ℝ i)
  rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun X ℝ).orthonormal.1] at h
  have hi : entry U i i ≤ 1 := by
    unfold entry
    linarith
  simp only [diagonalCost, div_eq_mul_inv]
  split
  · next htp =>
      have he := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr ((one_le_div ht).mpr htp.le))
      rw [div_eq_mul_inv] at he
      linarith [sq_nonneg (1 - entry U i i)]
  · linarith [sq_nonneg (p * t⁻¹ - entry U i i)]

-- Completing the square at slope b gives the two branches of the small-rectangle cost.
omit [Fintype X] in
private theorem rectangle_bound (s u : Finset X) (a P : X → X → ℝ)
    {x t : ℝ} (ht : 0 < t) (hx : (∑ i ∈ s, ∑ j ∈ u, a i j ^ 2) = x ^ 2)
    (hhalf : 2 * (∑ i ∈ s, ∑ j ∈ u, a i j * P i j) ≤ x)
    (hbig : 5 * t < 4 * x → (∑ i ∈ s, ∑ j ∈ u, a i j * P i j) = 0) :
    (if 5 * t < 4 * x then (1 : ℝ) else 0) +
      (∑ i ∈ s, ∑ j ∈ u, (2 / t * (a i j * P i j) - P i j ^ 2)) ≤ rectangleCost x t := by
  have h (b : ℝ) :
      (∑ i ∈ s, ∑ j ∈ u, (2 / t * (a i j * P i j) - P i j ^ 2)) ≤
        (2 / t - 2 * b) * (∑ i ∈ s, ∑ j ∈ u, a i j * P i j) + b ^ 2 * x ^ 2 := by
    rw [← hx]
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
      linarith [sq_nonneg (P i j - b * a i j)]
  unfold rectangleCost
  split
  · next hb =>
      have hzero := h 0
      rw [hbig hb] at hzero
      linarith
  rw [zero_add]
  split
  · next htx =>
      have hxpos : 0 < x := by linarith
      have hle : 0 ≤ 2 / t - 2 * (1 / (2 * x)) := by
        field_simp
        linarith
      refine (h (1 / (2 * x))).trans ?_
      calc
        _ ≤ (2 / t - 2 * (1 / (2 * x))) * (x / 2) + (1 / (2 * x)) ^ 2 * x ^ 2 :=
          add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) hle) _
        _ = _ := by
          field_simp
          ring
  · refine (h (1 / t)).trans_eq ?_
    ring

omit [Fintype X] in
private theorem rectangle_mass_sq {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (s u : Finset X) :
    (∑ i ∈ s, ∑ j ∈ u, (√(p i) * √(p j)) ^ 2) =
      (√(∑ i ∈ s, p i) * √(∑ j ∈ u, p j)) ^ 2 := by
  simp only [mul_pow, Real.sq_sqrt (hp _), Real.sq_sqrt (sum_nonneg fun _ _ => hp _),
    ← mul_sum, ← sum_mul]

private theorem rectangle_projection_bound {p : X → ℝ} (hp : ∀ i, 0 ≤ p i)
    (U : Submodule ℝ (EuclideanSpace ℝ X)) {s u : Finset X} (hd : Disjoint s u)
    {x t : ℝ} (ht : 0 < t) (hx : x = √(∑ i ∈ s, p i) * √(∑ j ∈ u, p j))
    (hbig : 5 * t < 4 * x → massVector p s ∈ U) :
    (if 5 * t < 4 * x then (1 : ℝ) else 0) +
      (∑ i ∈ s, ∑ j ∈ u, (2 / t * (√(p i) * √(p j) * entry U i j) - entry U i j ^ 2)) ≤
        rectangleCost x t := by
  subst x
  apply rectangle_bound s u (fun i j => √(p i) * √(p j)) (entry U) ht (rectangle_mass_sq hp s u)
  · have h := twice_inner_projection_le U (massVector p s) (massVector p u)
    rw [inner_massVector_disjoint hd, sub_zero, norm_massVector hp, norm_massVector hp] at h
    rwa [weighted_entry_sum]
  · intro h
    rw [weighted_entry_sum, Submodule.starProjection_eq_self_iff.mpr (hbig h),
      inner_massVector_disjoint hd]

section Partition

variable [DecidableEq X] {C : κ → Set X × Set X}

open Classical in
private theorem disjoint_sides (hC : IsPartitionCover false
    (fun i j b => equality i j = b) Set.univ Set.univ C) (w : κ) :
    Disjoint (C w).1.toFinset (C w).2.toFinset := by
  refine disjoint_left.mpr fun i hi hj => ?_
  have h := hC.1 w i (Set.mem_univ i) (Set.mem_toFinset.mp hi)
    i (Set.mem_univ i) (Set.mem_toFinset.mp hj)
  simp [equality] at h

variable [Fintype κ]

open Classical in
private theorem sum_partition (hC : IsPartitionCover false
    (fun i j b => equality i j = b) Set.univ Set.univ C) (f : X → X → ℝ) :
    ∑ i, ∑ j, f i j = ∑ i, f i i +
      ∑ w, ∑ i ∈ (C w).1.toFinset, ∑ j ∈ (C w).2.toFinset, f i j := by
  classical
  have h (i j : X) : f i j = (if i = j then f i j else 0) +
      ∑ w, if i ∈ (C w).1 ∧ j ∈ (C w).2 then f i j else 0 := by
    by_cases hij : i = j
    · subst j
      have hn (w : κ) : ¬ (i ∈ (C w).1 ∧ i ∈ (C w).2) := fun hi =>
        disjoint_left.mp (disjoint_sides hC w) (Set.mem_toFinset.mpr hi.1)
          (Set.mem_toFinset.mpr hi.2)
      simp [hn]
    obtain ⟨w, hw, hu⟩ := hC.2 i (Set.mem_univ i) j (Set.mem_univ j) (by simp [equality, hij])
    rw [ite_eq_right hij, zero_add, sum_eq_single_of_mem w (mem_univ w), ite_eq_left hw]
    exact fun v _ hv => ite_eq_right fun h' => hv (hu v h')
  calc
    _ = ∑ i, ∑ j, ((if i = j then f i j else 0) +
        ∑ w, if i ∈ (C w).1 ∧ j ∈ (C w).2 then f i j else 0) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => h i j
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
      congr 1
      rw [sum_comm_cycle]
      refine sum_congr rfl fun w _ => ?_
      rw [← Set.filter_mem_univ_eq_toFinset, ← Set.filter_mem_univ_eq_toFinset, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ (C w).1 <;> simp [hi, sum_filter]

-- The projection fixes the whole mass vector and the left vectors of all large rectangles.
open Classical in
private theorem cost_at_scale (hC : IsPartitionCover false
    (fun i j b => equality i j = b) Set.univ Set.univ C)
    {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) {x : κ → ℝ}
    (hx : ∀ w, x w = √(∑ i ∈ (C w).1.toFinset, p i) * √(∑ j ∈ (C w).2.toFinset, p j))
    {t : ℝ} (ht : 0 < t) :
    ∑ i, diagonalCost (p i) t ≤ 1 + ∑ w, rectangleCost (x w) t := by
  classical
  let large := univ.filter fun w => 5 * t < 4 * x w
  let V := insert (massVector p univ) (large.image fun w => massVector p (C w).1.toFinset)
  let U := Submodule.span ℝ (V : Set (EuclideanSpace ℝ X))
  have hdim : (Module.finrank ℝ U : ℝ) ≤
      (∑ w, if 5 * t < 4 * x w then (1 : ℝ) else 0) + 1 := by
    have h : Module.finrank ℝ U ≤ large.card + 1 :=
      (finrank_span_finset_le_card V).trans ((card_insert_le _ _).trans
        (Nat.add_le_add_right card_image_le 1))
    simp only [large, card_filter] at h
    exact_mod_cast h
  have hfix : U.starProjection (massVector p univ) = massVector p univ :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (mem_insert_self ..))
  let f (i j : X) := 2 / t * (√(p i) * √(p j) * entry U i j) - entry U i j ^ 2
  have htotal : ∑ i, ∑ j, f i j = 2 / t * (∑ i, p i) - Module.finrank ℝ U := by
    simp only [f, sum_sub_distrib, ← mul_sum, weighted_entry_sum, sum_sq_entry, hfix,
      real_inner_self_eq_norm_sq, norm_massVector hp, Real.sq_sqrt (sum_nonneg fun _ _ => hp _)]
  have hdiag : ∑ i, (diagonalCost (p i) t + f i i) ≤ ∑ i, 2 / t * p i := by
    refine sum_le_sum fun i _ => ?_
    simpa only [f, Real.mul_self_sqrt (hp i)] using diagonal_entry_bound U i (p := p i) ht
  have hoff : ∑ w, ((if 5 * t < 4 * x w then (1 : ℝ) else 0) +
      ∑ i ∈ (C w).1.toFinset, ∑ j ∈ (C w).2.toFinset, f i j) ≤
        ∑ w, rectangleCost (x w) t := by
    refine sum_le_sum fun w _ =>
      rectangle_projection_bound hp U (disjoint_sides hC w) ht (hx w) fun hw => ?_
    exact Submodule.subset_span (mem_insert_of_mem (mem_image_of_mem _
      (show w ∈ large from mem_filter.mpr ⟨mem_univ w, hw⟩)))
  rw [sum_partition hC] at htotal
  rw [sum_add_distrib, ← mul_sum] at hdiag
  rw [sum_add_distrib] at hoff
  linarith only [htotal, hdim, hdiag, hoff]

/-! ### Integrating the projection inequality -/

omit [DecidableEq X] in
private theorem integrated_cost {p : X → ℝ} {x : κ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hp : ∀ i, 0 ≤ p i) (hpM : ∀ i, p i ≤ M)
    (hx : ∀ w, 0 ≤ x w) (hxM : ∀ w, 2 * x w ≤ M)
    (harea : M ^ 2 = (∑ i, p i ^ 2) + ∑ w, x w ^ 2)
    (h : ∀ t, 0 < t → ∑ i, diagonalCost (p i) t ≤ 1 + ∑ w, rectangleCost (x w) t) :
    2 * (∑ i, p i * (Real.log M - Real.log (p i))) ≤
      (1 + Real.log (5 / 2)) * ∑ w, x w := by
  have hd := fun i => integral_diagonalCost (hp i) (hpM i)
  have hr := fun w => integral_rectangleCost (hx w) (hxM w)
  have hdi : IntervalIntegrable (fun t => ∑ i, diagonalCost (p i) t)
      MeasureTheory.volume 0 M := by
    simpa only [sum_fn] using
      IntervalIntegrable.sum univ (f := fun i => diagonalCost (p i)) fun i _ => (hd i).1
  have hri : IntervalIntegrable (fun t => ∑ w, rectangleCost (x w) t)
      MeasureTheory.volume 0 M := by
    simpa only [sum_fn] using
      IntervalIntegrable.sum univ (f := fun w => rectangleCost (x w)) fun w _ => (hr w).1
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo hM hdi
    ((intervalIntegrable_const (c := (1 : ℝ))).add hri) fun t ht => h t ht.1
  rw [intervalIntegral.integral_add intervalIntegrable_const hri,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    integral_finsetSum (f := fun i => diagonalCost (p i)) (fun i _ => (hd i).1),
    integral_finsetSum (f := fun w => rectangleCost (x w)) (fun w _ => (hr w).1)] at hi
  simp only [fun i => (hd i).2, fun w => (hr w).2, sum_add_distrib, sum_sub_distrib,
    ← sum_div, mul_assoc, ← mul_sum] at hi
  have hdiv : (∑ i, p i ^ 2) / M + (∑ w, x w ^ 2) / M = M := by
    rw [← add_div, ← harea, sq, mul_self_div_self]
  linarith only [hi, hdiv]

open Classical in
private theorem partition_area (hC : IsPartitionCover false
    (fun i j b => equality i j = b) Set.univ Set.univ C)
    {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i) ^ 2 = (∑ i, p i ^ 2) +
      ∑ w, (√(∑ i ∈ (C w).1.toFinset, p i) * √(∑ j ∈ (C w).2.toFinset, p j)) ^ 2 := by
  have h := sum_partition hC (fun i j => (√(p i) * √(p j)) ^ 2)
  rw [rectangle_mass_sq hp univ univ, Real.mul_self_sqrt (sum_nonneg fun _ _ => hp _)] at h
  simpa only [Real.mul_self_sqrt (hp _), rectangle_mass_sq hp] using h

open Classical in
/-- Weighted entropy lower bound on the sum of the geometric means of the side masses
in an unambiguous cover of inequality. Masses may be zero and need not sum to one. -/
theorem IsPartitionCover.entropy_le_of_ne (hC : IsPartitionCover false
    (fun i j b => equality i j = b) Set.univ Set.univ C)
    {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) :
    2 * (∑ i, p i * (Real.log (∑ j, p j) - Real.log (p i))) ≤
      (1 + Real.log (5 / 2)) *
        ∑ w, √(∑ i ∈ (C w).1.toFinset, p i) * √(∑ j ∈ (C w).2.toFinset, p j) := by
  refine integrated_cost (sum_nonneg fun _ _ => hp _) hp
    (fun i => single_le_sum (f := p) (fun j _ => hp j) (mem_univ i))
    (fun _ => by positivity) ?_ (partition_area hC hp) (fun _ ht =>
      cost_at_scale hC hp (fun _ => rfl) ht)
  intro w
  have h := sum_le_univ_sum_of_nonneg (s := (C w).1.toFinset ∪ (C w).2.toFinset) hp
  rw [sum_union (disjoint_sides hC w)] at h
  apply le_trans _ h
  have ha := sum_nonneg (s := (C w).1.toFinset) fun i _ => hp i
  have hb := sum_nonneg (s := (C w).2.toFinset) fun i _ => hp i
  exact two_mul_le_add_of_sq_le_mul ha hb (by rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb])

end Partition

/-! ### Local witness costs -/

-- Count the incidences of the set system by witness and by input.
open Classical in
private theorem sum_incidence [DecidableEq κ] {s : Finset κ} {A : X → Finset κ}
    (hs : ∀ i, A i ⊆ s) (p : X → ℝ) (r : κ → ℝ) :
    ∑ w : s, (∑ i ∈ {i | w.val ∈ A i}.toFinset, p i) * r w =
      ∑ i, p i * (∑ w ∈ A i, r w) := by
  classical
  rw [sum_coe_sort s (fun w => (∑ i ∈ {i | w ∈ A i}.toFinset, p i) * r w)]
  simp only [← Set.filter_mem_univ_eq_toFinset, Set.mem_ofPred_eq, sum_mul, sum_filter, mul_sum,
    ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hs i)]

private theorem weighted_sqrt_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) :
    2 * (√a * √b) ≤ a * r + b * r⁻¹ := by
  apply two_mul_le_add_of_sq_le_mul (by positivity) (by positivity)
  rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_mul_mul_comm a r, mul_inv_cancel₀ hr.ne',
    mul_one]

section SetPairs

variable [DecidableEq κ] [DecidableEq X] {A B : X → Finset κ}

private theorem weighted_one_cross (h : ∀ i j, (A i ∩ B j).card = if i = j then 0 else 1)
    {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) {r : κ → ℝ} (hr : ∀ w, 0 < r w) :
    4 * (∑ i, p i * (Real.log (∑ j, p j) - Real.log (p i))) ≤
      (1 + Real.log (5 / 2)) *
        ∑ i, p i * ((∑ w ∈ A i, r w) + ∑ w ∈ B i, (r w)⁻¹) := by
  classical
  let s := univ.biUnion fun i => A i ∪ B i
  have hs (i : X) : A i ∪ B i ⊆ s :=
    subset_biUnion_of_mem (fun j => A j ∪ B j) (mem_univ i)
  have ha (i : X) := subset_union_left.trans (hs i)
  have hb (i : X) := subset_union_right.trans (hs i)
  let C (w : s) : Set X × Set X := ({i | w.val ∈ A i}, {j | w.val ∈ B j})
  have hC : IsPartitionCover false (fun i j b => equality i j = b) Set.univ Set.univ C := by
    constructor
    · intro w i _ hi j _ hj
      have hij : i ≠ j := by
        rintro rfl
        have hx : (A i ∩ B i).card = 0 := by simp [h]
        exact (card_pos.mpr ⟨w.val, mem_inter.mpr ⟨hi, hj⟩⟩).ne' hx
      simp [equality, hij]
    intro i _ j _ hij
    have hne : i ≠ j := by simpa [equality] using hij
    obtain ⟨w, hw⟩ := card_eq_one.mp ((h i j).trans (ite_eq_right hne))
    have hw' := mem_inter.mp (hw.symm ▸ mem_singleton_self w : w ∈ A i ∩ B j)
    refine ⟨⟨w, ha i hw'.1⟩, hw', fun v hv => Subtype.ext ?_⟩
    exact mem_singleton.mp (hw ▸ (mem_inter.mpr hv : v.val ∈ A i ∩ B j))
  have hc := add_nonneg zero_le_one (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 2))
  have he := hC.entropy_le_of_ne hp
  have hu := sum_le_sum (s := univ) fun w _ =>
    weighted_sqrt_le (sum_nonneg (s := (C w).1.toFinset) fun i _ => hp i)
      (sum_nonneg (s := (C w).2.toFinset) fun j _ => hp j) (hr w.val)
  rw [← mul_sum, sum_add_distrib, sum_incidence ha p r,
    sum_incidence hb p (fun w => (r w)⁻¹)] at hu
  simp only [← sum_add_distrib, ← mul_add] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hc)
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc, mul_left_comm (1 + Real.log (5 / 2))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [C, ← Set.filter_mem_univ_eq_toFinset, Set.mem_ofPred_eq] using he

/-- A Kraft inequality for 1-cross intersecting set pairs. Each witness may be assigned
any positive cost on Alice's side, with its reciprocal charged on Bob's side. -/
theorem sum_exp_le_one_of_one_cross
    (h : ∀ i j, (A i ∩ B j).card = if i = j then 0 else 1)
    {r : κ → ℝ} (hr : ∀ w, 0 < r w) :
    ∑ i, Real.exp (-((1 + Real.log (5 / 2)) / 4) *
      ((∑ w ∈ A i, r w) + ∑ w ∈ B i, (r w)⁻¹)) ≤ 1 := by
  let L (i : X) := (∑ w ∈ A i, r w) + ∑ w ∈ B i, (r w)⁻¹
  let p (i : X) := Real.exp (-((1 + Real.log (5 / 2)) / 4) * L i)
  change ∑ i, p i ≤ 1
  by_contra! hgt
  have ht := weighted_one_cross h (p := p) (fun _ => (Real.exp_pos _).le) hr
  have hlog (i : X) : 4 * (p i * (Real.log (∑ j, p j) - Real.log (p i))) =
      4 * Real.log (∑ j, p j) * p i + (1 + Real.log (5 / 2)) * (p i * L i) := by
    rw [show Real.log (p i) = _ from Real.log_exp (-((1 + Real.log (5 / 2)) / 4) * L i)]
    ring
  rw [mul_sum] at ht
  simp only [hlog, sum_add_distrib, ← mul_sum] at ht
  have hpos := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (Real.log_pos hgt))
    (zero_lt_one.trans hgt)
  exact (not_le_of_gt (lt_add_of_pos_left _ hpos)) ht

/-- A 1-cross intersecting set pair system with local bounds `a` and `b` has at most
`exp ((1 + log (5/2)) / 2 * √(a b))` pairs. The exponent coefficient is strictly below one.
This is an original improvement on [KingMagnanPalmer2026, Theorem 1, p. 2]. -/
theorem card_le_exp_of_one_cross {a b : ℕ}
    (h : ∀ i j, (A i ∩ B j).card = if i = j then 0 else 1)
    (ha : ∀ i, (A i).card ≤ a) (hb : ∀ i, (B i).card ≤ b) :
    (Fintype.card X : ℝ) ≤ Real.exp ((1 + Real.log (5 / 2)) / 2 * √((a : ℝ) * b)) := by
  have hc := add_nonneg zero_le_one (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 2))
  by_cases hX : Fintype.card X ≤ 1
  · exact (show (Fintype.card X : ℝ) ≤ 1 by exact_mod_cast hX).trans
      (Real.one_le_exp_iff.mpr (by positivity))
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp (lt_of_not_ge hX)
  have hone := (h i j).trans (ite_eq_right hij)
  have ha' : (0 : ℝ) < a := by
    exact_mod_cast (show 0 < a from (zero_lt_one.trans_le
      (hone.ge.trans (card_le_card inter_subset_left))).trans_le (ha i))
  have hb' : (0 : ℝ) < b := by
    exact_mod_cast (show 0 < b from (zero_lt_one.trans_le
      (hone.ge.trans (card_le_card inter_subset_right))).trans_le (hb j))
  let r := √(b : ℝ) / √(a : ℝ)
  have hr : 0 < r := by
    unfold r
    positivity
  have he := sum_exp_le_one_of_one_cross h (r := fun _ => r) (fun _ => hr)
  let d := (1 + Real.log (5 / 2)) / 2 * √((a : ℝ) * b)
  have hm : (Fintype.card X : ℝ) * Real.exp (-d) ≤ 1 := by
    refine le_trans ?_ he
    rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun k _ => Real.exp_le_exp.mpr ?_
    have hbound : ((A k).card : ℝ) * r + ((B k).card : ℝ) * r⁻¹ ≤
        2 * √((a : ℝ) * b) := by
      refine (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ha k)) hr.le)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb k)) (inv_nonneg.mpr hr.le))).trans_eq ?_
      rw [Real.sqrt_mul ha'.le]
      unfold r
      field_simp
      rw [Real.sq_sqrt ha'.le, Real.sq_sqrt hb'.le]
      ring
    simp only [sum_const, nsmul_eq_mul]
    unfold d
    linarith only [mul_le_mul_of_nonneg_left hbound hc]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul] at hm
  exact hm

end SetPairs

open Classical in
/-- A partition cover of a relation containing a forced inequality submatrix. If each
selected row and each selected column occurs in at most `n` rectangles, the order of the
submatrix is at most `2.607 ^ n`. Only the selected inputs incur a local bound. -/
theorem IsPartitionCover.card_le_pow_of_ne_submatrix [Fintype κ] {Y Z : Type*}
    {R : Y → Z → Bool → Prop} {z : Bool} {S : Set Y} {T : Set Z}
    {C : κ → Set Y × Set Z} (hC : IsPartitionCover z R S T C)
    {x : X → S} {y : X → T}
    (hd : ∀ i, ¬R (x i) (y i) z) (ho : ∀ i j, i ≠ j → ¬R (x i) (y j) (!z))
    {n : ℕ} (ha : ∀ i, (univ.filter fun w => (x i).val ∈ (C w).1).card ≤ n)
    (hb : ∀ j, (univ.filter fun w => (y j).val ∈ (C w).2).card ≤ n) :
    (Fintype.card X : ℝ) ≤ (2.607 : ℝ) ^ n := by
  classical
  let A i := univ.filter fun w => (x i).val ∈ (C w).1
  let B j := univ.filter fun w => (y j).val ∈ (C w).2
  have h (i j : X) : (A i ∩ B j).card = if i = j then 0 else 1 := by
    split
    · next hij =>
        subst j
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨hi, hj⟩ := mem_inter.mp hw
        exact hd i (hC.1 w _ (x i).prop (mem_filter.mp hi).2 _ (y i).prop (mem_filter.mp hj).2)
    · next hij =>
        rw [card_eq_one_iff_existsUnique]
        simpa [A, B] using hC.2 _ (x i).prop _ (y j).prop (ho i j hij)
  have hbase : Real.exp ((1 + Real.log (5 / 2)) / 2) ≤ 2.607 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 5 / 2)]
    linarith [Real.exp_one_lt_d9]
  refine (card_le_exp_of_one_cross h ha hb).trans ?_
  rw [Real.sqrt_mul_self (Nat.cast_nonneg _), mul_comm, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hbase n

end Cslib.Communication.Nondeterministic
