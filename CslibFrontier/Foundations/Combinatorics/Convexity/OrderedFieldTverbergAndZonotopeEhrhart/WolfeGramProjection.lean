/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.Defs.LinearOrder

import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordered-Field Gram Projection, Wolfe Simplex, and Kirchberger Primitives

Purely algebraic, zero-`Real` (`assert_not_exists Real`) convex-geometry infrastructure over an
arbitrary linearly ordered field `K` (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`):
indexed convex hulls, rational Gram-matrix affine projection, the origin case of Wolfe's (1976)
minimum squared-distance simplex theorem, strict hyperplane separation via disjoint convex hulls,
and unit-sharpness of Kirchberger's `d + 1` threshold.

## Main definitions

* `Cslib.Combinatorics.OrderedFieldConvexity.InIndexedHull`: membership in the convex hull of an
  indexed finite family over `K^d`.
* `Cslib.Combinatorics.OrderedFieldConvexity.StrictlySeparated`: strict affine hyperplane
  separation between finite subsets of `K^d`.
* `Cslib.Combinatorics.OrderedFieldConvexity.sqNorm`: algebraic squared Euclidean norm
  `dotProduct x x` over `K^d` (requiring no square roots or completeness).

## Main results

* `Cslib.Combinatorics.OrderedFieldConvexity.exists_simplex_min_sqDist_origin`: origin case of
  Wolfe's minimum squared-distance simplex theorem over every ordered field `K`.
* `Cslib.Combinatorics.OrderedFieldConvexity.strictlySeparated_iff_disjoint_hull`: equivalence of
  disjoint convex hulls and strict hyperplane separation for finite subsets of `K^d`.
* `Cslib.Combinatorics.OrderedFieldConvexity.exists_not_strictlySeparated_with_all_sub_d_add_one`:
  unit-sharpness of Kirchberger's `d + 2` threshold at `d + 1` for every `d ≥ 1`.

## Implementation notes

All projection and optimization arguments stay strictly inside the base ordered field `K` by
minimizing `sqNorm x = dotProduct x x` over the finitely many affinely independent faces whose
orthogonal Gram-matrix projection weights are nonnegative (`IsFeasibleAffineProj`), avoiding
topological compactness, square roots, and `Real`.

## References

* C. Carathéodory, *Über den Variabilitätsbereich der Koeffizienten von Potenzreihen*, Math. Ann.
  64:95–115, 1907.
* P. Kirchberger, *Über Tschebyschefsche Annäherungsmethoden*, Math. Ann. 57:509–540, 1903
  [Kirchberger1903].
* P. Wolfe, *Finding the nearest point in a polytope*, Math. Programming 11:128–149, 1976
  [Wolfe1976].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.OrderedFieldConvexity

open Finset

universe u

section OrderedFieldBasics

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d : ℕ}

/-- Membership in the convex hull of an indexed finite family `p : ι → Fin d → K` over `A`. -/
@[expose] def InIndexedHull {ι : Type*} (p : ι → Fin d → K) (A : Finset ι)
    (x : Fin d → K) : Prop :=
  ∃ w : ι → K, (∀ i ∈ A, 0 ≤ w i) ∧ (∑ i ∈ A, w i = 1) ∧ x = ∑ i ∈ A, w i • p i

/-- A convex combination of elements in `S` belongs to `convexHull K S`. -/
theorem sum_smul_mem_convexHull {ι : Type*} {S : Set (Fin d → K)}
    {t : Finset ι} {p : ι → Fin d → K} {w : ι → K}
    (hp : ∀ i ∈ t, p i ∈ S) (hw : ∀ i ∈ t, 0 ≤ w i) (hsum : ∑ i ∈ t, w i = 1) :
    (∑ i ∈ t, w i • p i) ∈ convexHull K S := by
  rw [← t.centerMass_eq_of_sum_1 p hsum]
  have hpos : (0 : K) < ∑ i ∈ t, w i := by
    rw [hsum]
    exact zero_lt_one
  exact t.centerMass_mem_convexHull hw hpos hp

/-- A convex combination of a hull point `q` and a vertex `v i₀` remains in the indexed hull. -/
theorem inIndexedHull_lineSegment {k : ℕ} {v : Fin k → Fin d → K} {q : Fin d → K}
    {i₀ : Fin k} {t : K} (hq : InIndexedHull v univ q) (ht_nn : 0 ≤ t) (ht_le : t ≤ 1) :
    InIndexedHull v univ ((1 - t) • q + t • v i₀) := by
  obtain ⟨w, hw_nn, hw_sum, hq_eq⟩ := hq
  refine ⟨fun i => (1 - t) * w i + if i = i₀ then t else 0, fun i _ => ?_, ?_, ?_⟩
  · have h1 : 0 ≤ (1 - t) * w i := mul_nonneg (by linarith) (hw_nn i (Finset.mem_univ i))
    dsimp only
    split_ifs <;> linarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, mul_one,
      Finset.sum_ite_eq' univ i₀ (fun _ => t)]
    simp
  · rw [hq_eq]
    simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi
      simp [hi]
    · intro h
      exact absurd (Finset.mem_univ _) h

end OrderedFieldBasics

section SqNormAndDotProduct

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d : ℕ}

/-- Algebraic squared Euclidean norm `⟨x, x⟩` over an arbitrary ordered field `K`. -/
@[expose] def sqNorm (x : Fin d → K) : K := dotProduct x x

/-- The squared norm `sqNorm x` is nonnegative over any ordered field. -/
private theorem sqNorm_nonneg (x : Fin d → K) : 0 ≤ sqNorm x := by
  unfold sqNorm dotProduct
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg (x j)

/-- A vector has zero squared norm if and only if it is the zero vector. -/
private theorem sqNorm_eq_zero_iff {x : Fin d → K} : sqNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold sqNorm dotProduct at h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (x j)).mp h
    funext j
    exact mul_self_eq_zero.mp (hall j (Finset.mem_univ j))
  · rintro rfl
    simp [sqNorm]

/-- Every nonzero vector has strictly positive squared norm. -/
theorem sqNorm_pos_of_ne_zero {x : Fin d → K} (hx : x ≠ 0) : 0 < sqNorm x :=
  lt_of_le_of_ne (sqNorm_nonneg x) (fun h => hx (sqNorm_eq_zero_iff.mp h.symm))

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Quadratic expansion of `sqNorm (q + t • u)`. -/
private theorem sqNorm_add_smul (q u : Fin d → K) (t : K) :
    sqNorm (q + t • u) = sqNorm q + 2 * t * dotProduct q u + t * t * sqNorm u := by
  sum_ring [sqNorm, dotProduct, Pi.add_apply, Pi.smul_apply]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Quadratic expansion of `sqNorm (a + b)`. -/
private theorem sqNorm_add_eq (a b : Fin d → K) :
    sqNorm (a + b) = sqNorm a + 2 * dotProduct a b + sqNorm b := by
  have h := sqNorm_add_smul a b 1
  simpa using h

end SqNormAndDotProduct

/-! ### Wolfe's Rational Gram-Matrix Affine Projection and Minimum-Norm Simplex -/

section WolfeGramProjection

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d : ℕ}

private def AffIndep {k : ℕ} (v : Fin k → Fin d → K) (S : Finset (Fin k)) : Prop :=
  ∀ c : Fin k → K, (∑ i ∈ S, c i = 0) → (∑ i ∈ S, c i • v i = 0) → ∀ i ∈ S, c i = 0

/-- A nonempty affinely independent face `S` with nonnegative affine-projection weights `α`
whose barycenter is orthogonal to every edge `v i - v j` of `S`. -/
private structure IsFeasibleAffineProj {k : ℕ} (v : Fin k → Fin d → K)
    (S : Finset (Fin k)) (α : Fin k → K) : Prop where
  nonempty : S.Nonempty
  affIndep : AffIndep v S
  weights_nonneg : ∀ i ∈ S, 0 ≤ α i
  weights_sum : ∑ i ∈ S, α i = 1
  orth : ∀ i ∈ S, ∀ j ∈ S, dotProduct (∑ l ∈ S, α l • v l) (v i - v j) = 0

/-- Extending weights `c` on `S.erase s₀` to `S` with prescribed total sum `s`. -/
private def affineExt {k : ℕ} (S : Finset (Fin k)) (s₀ : Fin k)
    (c : ↥(S.erase s₀) → K) (s : K) : Fin k → K := fun i =>
  if h : i ∈ S.erase s₀ then c ⟨i, h⟩ else if i = s₀ then s - ∑ a : ↥(S.erase s₀), c a else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem gramMatrix_sqNorm_eq {ι : Type*} [Fintype ι] (u : ι → Fin d → K) (c : ι → K) :
    sqNorm (∑ a : ι, c a • u a) =
      dotProduct c ((Matrix.of fun a b : ι => dotProduct (u a) (u b)).mulVec c) := by
  sum_ring [sqNorm, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem affine_ext_sum_and_vec {k : ℕ} (v : Fin k → Fin d → K)
    {S : Finset (Fin k)} {s₀ : Fin k} (hs₀ : s₀ ∈ S) (c : ↥(S.erase s₀) → K) (s : K) :
    (∑ i ∈ S, affineExt S s₀ c s i = s) ∧
      (∑ i ∈ S, affineExt S s₀ c s i • v i =
        s • v s₀ + ∑ a : ↥(S.erase s₀), c a • (v a.val - v s₀)) := by
  let T : Finset (Fin k) := S.erase s₀
  have h0 : affineExt S s₀ c s s₀ = s - ∑ a : T, c a := by simp [affineExt, T]
  have hsum : ∑ i ∈ S, affineExt S s₀ c s i = s := by
    rw [← Finset.add_sum_erase S (affineExt S s₀ c s) hs₀]
    have hT : ∑ i ∈ T, affineExt S s₀ c s i = ∑ a : T, c a := by
      rw [← Finset.sum_attach T (affineExt S s₀ c s)]
      exact Finset.sum_congr rfl fun a _ => by simp [affineExt, T, a.property]
    change affineExt S s₀ c s s₀ + ∑ i ∈ T, affineExt S s₀ c s i = s
    rw [h0, hT, sub_add_cancel]
  have hvec : ∑ i ∈ S, affineExt S s₀ c s i • v i =
      s • v s₀ + ∑ a : T, c a • (v a.val - v s₀) := by
    rw [← Finset.add_sum_erase S (fun i => affineExt S s₀ c s i • v i) hs₀]
    have hT : ∑ i ∈ T, affineExt S s₀ c s i • v i = ∑ a : T, c a • v a.val := by
      rw [← Finset.sum_attach T (fun i => affineExt S s₀ c s i • v i)]
      exact Finset.sum_congr rfl fun a _ => by simp [affineExt, T, a.property]
    change affineExt S s₀ c s s₀ • v s₀ + ∑ i ∈ T, affineExt S s₀ c s i • v i = _
    funext j
    sum_ring [h0, hT, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
  exact ⟨hsum, hvec⟩

private theorem gramMatrix_mulVecLin_injective {k : ℕ} (v : Fin k → Fin d → K)
    {S : Finset (Fin k)} {s₀ : Fin k} (hs₀ : s₀ ∈ S) (haff : AffIndep v S) :
    Function.Injective
      (Matrix.of fun a b : ↥(S.erase s₀) =>
        dotProduct (v a.val - v s₀) (v b.val - v s₀)).mulVecLin := by
  let T : Finset (Fin k) := S.erase s₀
  let u : T → Fin d → K := fun a => v a.val - v s₀
  let G : Matrix T T K := Matrix.of fun a b => dotProduct (u a) (u b)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  have hGc : G.mulVec c = 0 := LinearMap.mem_ker.mp hc
  have hdot0 : dotProduct c (G.mulVec c) = 0 := by rw [hGc, dotProduct_zero]
  have hu0 : ∑ a : T, c a • u a = 0 :=
    sqNorm_eq_zero_iff.mp ((gramMatrix_sqNorm_eq u c).trans hdot0)
  obtain ⟨hsum_c, hvec_c⟩ := affine_ext_sum_and_vec v hs₀ c 0
  rw [zero_smul, zero_add] at hvec_c
  change ∑ i ∈ S, affineExt S s₀ c 0 i • v i = ∑ a : T, c a • u a at hvec_c
  rw [hu0] at hvec_c
  funext a
  have hzero := haff (affineExt S s₀ c 0) hsum_c hvec_c a.val (Finset.mem_of_mem_erase a.property)
  simpa [affineExt, T, a.property] using hzero

private theorem exists_affine_proj {k : ℕ} (v : Fin k → Fin d → K) {S : Finset (Fin k)}
    (hSne : S.Nonempty) (haff : AffIndep v S) :
    ∃ α : Fin k → K, (∑ i ∈ S, α i = 1) ∧
      ∀ i ∈ S, ∀ j ∈ S, dotProduct (∑ l ∈ S, α l • v l) (v i - v j) = 0 := by
  -- Choose a base vertex `s₀ ∈ S` and solve the Gram system on the edge directions `v a - v s₀`.
  let s₀ : Fin k := S.min' hSne
  have hs₀ : s₀ ∈ S := S.min'_mem hSne
  let T : Finset (Fin k) := S.erase s₀
  let u : T → Fin d → K := fun a => v a.val - v s₀
  let G : Matrix T T K := Matrix.of fun a b => dotProduct (u a) (u b)
  have hGsurj : Function.Surjective G.mulVecLin :=
    LinearMap.injective_iff_surjective.mp (gramMatrix_mulVecLin_injective v hs₀ haff)
  obtain ⟨αT, hαT⟩ := hGsurj fun a : T => -dotProduct (u a) (v s₀)
  let α : Fin k → K := affineExt S s₀ αT 1
  obtain ⟨hsum_α, hq_eq⟩ := affine_ext_sum_and_vec v hs₀ αT 1
  rw [one_smul] at hq_eq
  -- Verify orthogonality against all edges `v i - v s₀`, then deduce all pairs `v i - v j`.
  have horth_s₀ : ∀ i ∈ S, dotProduct (∑ l ∈ S, α l • v l) (v i - v s₀) = 0 := by
    intro i hi
    by_cases his : i = s₀
    · subst his
      simp [sub_self]
    · have hiT : i ∈ T := Finset.mem_erase.mpr ⟨his, hi⟩
      rw [hq_eq, dotProduct_comm]
      change dotProduct (u ⟨i, hiT⟩) (v s₀ + ∑ a : T, αT a • u a) = 0
      rw [dotProduct_add, dotProduct_sum]
      have hrow := congrFun hαT ⟨i, hiT⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, G, Matrix.of_apply] at hrow
      have hterm : ∑ a : T, dotProduct (u ⟨i, hiT⟩) (αT a • u a) =
          ∑ a : T, dotProduct (u ⟨i, hiT⟩) (u a) * αT a :=
        Finset.sum_congr rfl fun a _ => by rw [dotProduct_smul, smul_eq_mul, mul_comm]
      rw [hterm]
      change dotProduct (u ⟨i, hiT⟩) (v s₀) +
        ∑ a : T, (∑ j : Fin d, u ⟨i, hiT⟩ j * u a j) * αT a = 0
      rw [hrow]
      exact add_neg_cancel (dotProduct (u ⟨i, hiT⟩) (v s₀))
  refine ⟨α, hsum_α, fun i hi j hj => ?_⟩
  have hsub : v i - v j = (v i - v s₀) - (v j - v s₀) := by abel
  rw [hsub, dotProduct_sub, horth_s₀ i hi, horth_s₀ j hj, sub_self]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem pythagoras_of_affine_proj {k : ℕ} {v : Fin k → Fin d → K} {S : Finset (Fin k)}
    {α β : Fin k → K} (hsum_α : ∑ i ∈ S, α i = 1) (hsum_β : ∑ i ∈ S, β i = 1)
    (horth : ∀ i ∈ S, ∀ j ∈ S, dotProduct (∑ l ∈ S, α l • v l) (v i - v j) = 0) :
    dotProduct (∑ l ∈ S, α l • v l) ((∑ l ∈ S, β l • v l) - (∑ l ∈ S, α l • v l)) = 0 ∧
      sqNorm (∑ l ∈ S, β l • v l) =
        sqNorm (∑ l ∈ S, α l • v l) +
          sqNorm ((∑ l ∈ S, β l • v l) - (∑ l ∈ S, α l • v l)) := by
  set q := ∑ l ∈ S, α l • v l
  set y := ∑ l ∈ S, β l • v l
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_α
    exact zero_ne_one hsum_α
  obtain ⟨s₀, hs₀⟩ := hSne
  have hy_sub : y - q = ∑ i ∈ S, (β i - α i) • (v i - v s₀) := by
    funext t
    simp only [y, q, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : ∑ i ∈ S, (β i - α i) * (v i t - v s₀ t) =
        (∑ i ∈ S, β i * v i t - ∑ i ∈ S, α i * v i t) -
          (∑ i ∈ S, β i - ∑ i ∈ S, α i) * v s₀ t := by
      sum_ring
    rw [h1, hsum_β, hsum_α, sub_self, zero_mul, sub_zero]
  have hdot : dotProduct q (y - q) = 0 := by
    rw [hy_sub, dotProduct_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [dotProduct_smul, smul_eq_mul, horth i hi s₀ hs₀, mul_zero]
  refine ⟨hdot, ?_⟩
  have hsplit : y = q + (y - q) := by abel
  conv_lhs => rw [hsplit]
  rw [sqNorm_add_eq, hdot, mul_zero, add_zero]

/-- Carathéodory ratio-test weight elimination: given a nontrivial affine dependence `c` on `U`
and nonnegative convex weights `β` on `U`, subtracting a nonnegative multiple of `c` zeroes some
coordinate `i₀ ∈ U` while preserving nonnegativity, sum `1`, and the barycenter. -/
theorem exists_caratheodory_drop {k : ℕ} {v : Fin k → Fin d → K} {U : Finset (Fin k)}
    {β c : Fin k → K} (hβ_nn : ∀ i ∈ U, 0 ≤ β i) (hβ_sum : ∑ i ∈ U, β i = 1)
    (hc_sum : ∑ i ∈ U, c i = 0) (hc_vec : ∑ i ∈ U, c i • v i = 0)
    (hc_ne : ∃ i ∈ U, c i ≠ 0) :
    ∃ (i₀ : Fin k) (β' : Fin k → K), i₀ ∈ U ∧ β' i₀ = 0 ∧
      (∀ i ∈ U, 0 ≤ β' i) ∧ (∑ i ∈ U, β' i = 1) ∧
      (∑ i ∈ U, β' i • v i = ∑ i ∈ U, β i • v i) := by
  let P : Finset (Fin k) := U.filter fun i => 0 < c i
  have hPne : P.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle0 : ∀ i ∈ U, c i ≤ 0 := fun i hiU => by
      by_contra hgt
      push Not at hgt
      have : i ∈ P := Finset.mem_filter.mpr ⟨hiU, hgt⟩
      rw [hemp] at this
      exact Finset.notMem_empty _ this
    have hneg0 : ∑ i ∈ U, (-c i) = 0 := by rw [Finset.sum_neg_distrib, hc_sum, neg_zero]
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => neg_nonneg.mpr (hle0 i hi)).mp hneg0
    obtain ⟨i₁, hi₁U, hci₁⟩ := hc_ne
    exact hci₁ (neg_eq_zero.mp (hall0 i₁ hi₁U))
  -- Take the minimum ratio `β i / c i` over positive-coefficient indices `P`.
  obtain ⟨i₀, hi₀P, hmin⟩ := Finset.exists_min_image P (fun i => β i / c i) hPne
  have hi₀U : i₀ ∈ U := (Finset.mem_filter.mp hi₀P).left
  have hci₀ : 0 < c i₀ := (Finset.mem_filter.mp hi₀P).right
  let t : K := β i₀ / c i₀
  have ht_nn : 0 ≤ t := div_nonneg (hβ_nn i₀ hi₀U) hci₀.le
  let β' : Fin k → K := fun i => β i - t * c i
  refine ⟨i₀, β', hi₀U, ?_, ?_, ?_, ?_⟩
  · dsimp only [β', t]
    rw [div_mul_cancel₀ _ hci₀.ne', sub_self]
  · intro i hiU
    dsimp only [β']
    by_cases hci : 0 < c i
    · have hle : t ≤ β i / c i := hmin i (Finset.mem_filter.mpr ⟨hiU, hci⟩)
      linarith [(le_div_iff₀ hci).mp hle]
    · push Not at hci
      linarith [hβ_nn i hiU, mul_nonpos_of_nonneg_of_nonpos ht_nn hci]
  · dsimp only [β']
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc_sum, mul_zero, sub_zero, hβ_sum]
  · dsimp only [β']
    have hsub : ∑ i ∈ U, (β i - t * c i) • v i =
        (∑ i ∈ U, β i • v i) - t • ∑ i ∈ U, c i • v i := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
    rw [hsub, hc_vec, smul_zero, sub_zero]

/-- Wolfe face-projection step: if the affine projection weights `α` on `U` have a negative entry,
moving from feasible weights `β` toward `α` hits a proper face `U.erase i₀` with no larger squared
norm. -/
private theorem exists_wolfe_face_step {k : ℕ} {v : Fin k → Fin d → K} {U : Finset (Fin k)}
    {β α : Fin k → K} (hβ_nn : ∀ i ∈ U, 0 ≤ β i) (hβ_sum : ∑ i ∈ U, β i = 1)
    (hα_sum : ∑ i ∈ U, α i = 1)
    (hα_orth : ∀ i ∈ U, ∀ j ∈ U, dotProduct (∑ l ∈ U, α l • v l) (v i - v j) = 0)
    (hneg : ∃ i ∈ U, α i < 0) :
    ∃ (i₀ : Fin k) (x' : Fin d → K), i₀ ∈ U ∧ InIndexedHull v (U.erase i₀) x' ∧
      sqNorm x' ≤ sqNorm (∑ i ∈ U, β i • v i) := by
  let N : Finset (Fin k) := U.filter fun i => α i < 0
  have hNne : N.Nonempty := by
    obtain ⟨i, hiU, hαi⟩ := hneg
    exact ⟨i, Finset.mem_filter.mpr ⟨hiU, hαi⟩⟩
  -- Find the largest step `lam ∈ [0, 1)` along `β → α` that stays nonnegative on `U`.
  obtain ⟨i₀, hi₀N, hmin⟩ := Finset.exists_min_image N (fun i => β i / (β i - α i)) hNne
  have hi₀U : i₀ ∈ U := (Finset.mem_filter.mp hi₀N).left
  have hαi₀ : α i₀ < 0 := (Finset.mem_filter.mp hi₀N).right
  have hdenom_pos : 0 < β i₀ - α i₀ := by linarith [hβ_nn i₀ hi₀U]
  let lam : K := β i₀ / (β i₀ - α i₀)
  have hlam_nn : 0 ≤ lam := div_nonneg (hβ_nn i₀ hi₀U) hdenom_pos.le
  have hlam_lt1 : lam < 1 := (div_lt_one hdenom_pos).mpr (by linarith)
  let β' : Fin k → K := fun i => (1 - lam) * β i + lam * α i
  have hβ'_i₀ : β' i₀ = 0 := by
    dsimp only [β', lam]
    field_simp [hdenom_pos.ne']
    ring
  have hβ'_nn : ∀ i ∈ U, 0 ≤ β' i := by
    intro i hiU
    dsimp only [β']
    by_cases hαi : α i < 0
    · have hdi : 0 < β i - α i := by linarith [hβ_nn i hiU]
      have hle : lam ≤ β i / (β i - α i) := hmin i (Finset.mem_filter.mpr ⟨hiU, hαi⟩)
      have hmul : lam * (β i - α i) ≤ β i := (le_div_iff₀ hdi).mp hle
      linarith
    · push Not at hαi
      exact add_nonneg (mul_nonneg (by linarith) (hβ_nn i hiU)) (mul_nonneg hlam_nn hαi)
  have hβ'_sum : ∑ i ∈ U.erase i₀, β' i = 1 := by
    have hfull : ∑ i ∈ U, β' i = 1 := by
      dsimp only [β']
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hβ_sum, hα_sum]
      ring
    have h1 := Finset.add_sum_erase U β' hi₀U
    rw [hβ'_i₀, zero_add] at h1
    exact h1.trans hfull
  let x' : Fin d → K := ∑ i ∈ U.erase i₀, β' i • v i
  have hx'_eq : x' = (1 - lam) • (∑ i ∈ U, β i • v i) + lam • (∑ i ∈ U, α i • v i) := by
    have hfull : ∑ i ∈ U, β' i • v i =
        (1 - lam) • (∑ i ∈ U, β i • v i) + lam • (∑ i ∈ U, α i • v i) := by
      dsimp only [β']
      simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    have h1 := Finset.add_sum_erase U (fun i => β' i • v i) hi₀U
    rw [hβ'_i₀, zero_smul, zero_add] at h1
    exact h1.trans hfull
  refine ⟨i₀, x', hi₀U,
    ⟨β', fun i hi => hβ'_nn i (Finset.mem_of_mem_erase hi), hβ'_sum, rfl⟩, ?_⟩
  -- Use Pythagoras on the affine projection `qU` to show `sqNorm x' ≤ sqNorm xU`.
  let qU := ∑ i ∈ U, α i • v i
  let xU := ∑ i ∈ U, β i • v i
  have hpyth := pythagoras_of_affine_proj hα_sum hβ_sum hα_orth
  have hdiff : x' = qU + (1 - lam) • (xU - qU) := by
    rw [hx'_eq]
    funext t
    simp only [qU, xU, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hdiff, sqNorm_add_smul, hpyth.left, mul_zero, add_zero]
  have h1m_le : (1 - lam) * (1 - lam) ≤ 1 := by
    have h1 : 0 ≤ 1 - lam := by linarith
    have h2 : 1 - lam ≤ 1 := by linarith
    calc (1 - lam) * (1 - lam) ≤ 1 * 1 := mul_le_mul h2 h2 h1 (by norm_num)
      _ = 1 := one_mul 1
  have hmul_le : (1 - lam) * (1 - lam) * sqNorm (xU - qU) ≤ 1 * sqNorm (xU - qU) :=
    mul_le_mul_of_nonneg_right h1m_le (sqNorm_nonneg _)
  rw [one_mul] at hmul_le
  linarith [hpyth.right]

private theorem exists_feasible_affIndep_le_sqNorm {k : ℕ} (v : Fin k → Fin d → K) :
    ∀ m : ℕ, ∀ (U : Finset (Fin k)) (x : Fin d → K), U.card ≤ m → InIndexedHull v U x →
      ∃ (S : Finset (Fin k)) (α : Fin k → K),
        IsFeasibleAffineProj v S α ∧ sqNorm (∑ l ∈ S, α l • v l) ≤ sqNorm x := by
  intro m
  induction m with
  | zero =>
    intro U x hU hx
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
    obtain ⟨w, _, hsum, _⟩ := hx
    rw [hU0, Finset.sum_empty] at hsum
    exact absurd hsum zero_ne_one
  | succ m ih =>
    intro U x hU hx
    obtain ⟨β, hβ_nn, hβ_sum, rfl⟩ := hx
    have hUne : U.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hβ_sum
      exact zero_ne_one hβ_sum
    by_cases haff : AffIndep v U
    · -- Affinely independent case: either the Gram projection is feasible, or step to a face.
      obtain ⟨α, hα_sum, hα_orth⟩ := exists_affine_proj v hUne haff
      by_cases hfeas : ∀ i ∈ U, 0 ≤ α i
      · refine ⟨U, α, ⟨hUne, haff, hfeas, hα_sum, hα_orth⟩, ?_⟩
        have hpyth := (pythagoras_of_affine_proj hα_sum hβ_sum hα_orth).right
        linarith [sqNorm_nonneg ((∑ i ∈ U, β i • v i) - (∑ i ∈ U, α i • v i))]
      · push Not at hfeas
        obtain ⟨i₀, x', hi₀U, hx'_hull, hsq_le⟩ :=
          exists_wolfe_face_step hβ_nn hβ_sum hα_sum hα_orth hfeas
        have hcard_lt : (U.erase i₀).card ≤ m := by
          rw [Finset.card_erase_of_mem hi₀U]
          omega
        obtain ⟨S, αS, hSproj, hSsq⟩ := ih (U.erase i₀) x' hcard_lt hx'_hull
        exact ⟨S, αS, hSproj, hSsq.trans hsq_le⟩
    · -- Affinely dependent case: drop one vertex by Carathéodory ratio test and recurse.
      simp only [AffIndep, not_forall] at haff
      obtain ⟨c, hc_sum, hc_vec, i₁, hi₁U, hci₁⟩ := haff
      obtain ⟨i₀, β', hi₀U, hβ'_i₀, hβ'_nn, hβ'_sum, hβ'_vec⟩ :=
        exists_caratheodory_drop hβ_nn hβ_sum hc_sum hc_vec ⟨i₁, hi₁U, hci₁⟩
      have hβ'_sum' : ∑ i ∈ U.erase i₀, β' i = 1 := by
        have h1 := Finset.add_sum_erase U β' hi₀U
        rw [hβ'_i₀, zero_add] at h1
        exact h1.trans hβ'_sum
      have hβ'_vec' : ∑ i ∈ U, β i • v i = ∑ i ∈ U.erase i₀, β' i • v i := by
        have h1 := Finset.add_sum_erase U (fun i => β' i • v i) hi₀U
        rw [hβ'_i₀, zero_smul, zero_add] at h1
        exact (h1.trans hβ'_vec).symm
      have hcard_lt : (U.erase i₀).card ≤ m := by
        rw [Finset.card_erase_of_mem hi₀U]
        omega
      rw [hβ'_vec']
      exact ih (U.erase i₀) (∑ i ∈ U.erase i₀, β' i • v i) hcard_lt
        ⟨β', fun i hi => hβ'_nn i (Finset.mem_of_mem_erase hi), hβ'_sum', rfl⟩

/-- Rational line-search descent: whenever `dotProduct q w < sqNorm q`, some convex combination
`(1 - t) • q + t • w` with `t ∈ (0, 1 / 2]` has strictly smaller squared norm than `q`. -/
theorem exists_lineSearch_sqNorm_lt {q w : Fin d → K} (hlt : dotProduct q w < sqNorm q) :
    ∃ t : K, 0 < t ∧ t ≤ (1 : K) / 2 ∧ sqNorm ((1 - t) • q + t • w) < sqNorm q := by
  have hne : w - q ≠ 0 := fun h => by
    have heq : w = q := sub_eq_zero.mp h
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hD_pos : 0 < sqNorm (w - q) := sqNorm_pos_of_ne_zero hne
  let Δ : K := sqNorm q - dotProduct q w
  have hΔ_pos : 0 < Δ := sub_pos.mpr hlt
  let t₀ : K := min ((1 : K) / 2) (Δ / sqNorm (w - q))
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (div_pos hΔ_pos hD_pos)
  refine ⟨t₀, ht₀_pos, min_le_left _ _, ?_⟩
  have hdot_diff : dotProduct q (w - q) = -Δ := by
    rw [dotProduct_sub]
    dsimp only [Δ, sqNorm]
    ring
  have hx_eq : (1 - t₀) • q + t₀ • w = q + t₀ • (w - q) := by
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hx_eq, sqNorm_add_smul, hdot_diff]
  have hmul : t₀ * sqNorm (w - q) ≤ Δ := (le_div_iff₀ hD_pos).mp (min_le_right _ _)
  have hmul2 : t₀ * t₀ * sqNorm (w - q) ≤ t₀ * Δ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hmul ht₀_pos.le
  linarith [mul_pos ht₀_pos hΔ_pos]

/-- Origin case (`p = 0`) of Wolfe's rational Gram-matrix minimum squared-distance simplex theorem.
-/
theorem exists_simplex_min_sqDist_origin {k : ℕ} (hk : 1 ≤ k) (v' : Fin k → Fin d → K) :
    ∃ q' : Fin d → K, InIndexedHull v' univ q' ∧
      ∀ i : Fin k, sqNorm q' ≤ dotProduct q' (v' i) := by
  let P (S : Finset (Fin k)) : Prop := ∃ α : Fin k → K, IsFeasibleAffineProj v' S α
  let _ : DecidablePred P := Classical.decPred P
  let F : Finset (Finset (Fin k)) := univ.filter P
  -- Any singleton vertex gives a feasible affinely independent face, so `F` is nonempty.
  have hFne : F.Nonempty := by
    let i₀ : Fin k := ⟨0, hk⟩
    refine ⟨{i₀}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => 1,
      ⟨Finset.singleton_nonempty i₀, ?_, fun _ _ => zero_le_one, by simp, ?_⟩⟩⟩
    · intro c hsum _ i hi
      rw [Finset.mem_singleton.mp hi]
      simpa using hsum
    · intro i hi j hj
      rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj, sub_self, dotProduct_zero]
  let qOf (S : Finset (Fin k)) : Fin d → K :=
    if h : P S then ∑ l ∈ S, (Classical.choose h) l • v' l else 0
  -- The affine projection point on a feasible face `S` is uniquely determined by orthogonality.
  have hqOf_unique : ∀ {S : Finset (Fin k)} (h : P S) (α : Fin k → K),
      (∑ i ∈ S, α i = 1) →
      (∀ i ∈ S, ∀ j ∈ S, dotProduct (∑ l ∈ S, α l • v' l) (v' i - v' j) = 0) →
      ∑ l ∈ S, α l • v' l = qOf S := by
    intro S h α hα_sum hα_orth
    have hspec : IsFeasibleAffineProj v' S (Classical.choose h) := Classical.choose_spec h
    have hqS : qOf S = ∑ l ∈ S, Classical.choose h l • v' l := dite_eq_left h
    rw [hqS]
    have hp1 := pythagoras_of_affine_proj hα_sum hspec.weights_sum hα_orth
    have hp2 := pythagoras_of_affine_proj hspec.weights_sum hα_sum hspec.orth
    have hdiff0 :
        sqNorm ((∑ l ∈ S, α l • v' l) - (∑ l ∈ S, Classical.choose h l • v' l)) = 0 := by
      linarith [hp1.right, hp2.right,
        sqNorm_nonneg ((∑ l ∈ S, Classical.choose h l • v' l) - (∑ l ∈ S, α l • v' l)),
        sqNorm_nonneg ((∑ l ∈ S, α l • v' l) - (∑ l ∈ S, Classical.choose h l • v' l))]
    exact sub_eq_zero.mp (sqNorm_eq_zero_iff.mp hdiff0)
  -- Pick a face `S₀ ∈ F` minimizing `sqNorm (qOf S)` over all feasible faces.
  obtain ⟨S₀, hS₀F, hS₀min⟩ := Finset.exists_min_image F (fun S => sqNorm (qOf S)) hFne
  have hPS₀ : P S₀ := (Finset.mem_filter.mp hS₀F).right
  have hspec₀ : IsFeasibleAffineProj v' S₀ (Classical.choose hPS₀) := Classical.choose_spec hPS₀
  let α₀ := Classical.choose hPS₀
  let q₀ := qOf S₀
  have hq₀_eq : q₀ = ∑ l ∈ S₀, α₀ l • v' l := dite_eq_left hPS₀
  have hq₀_hull : InIndexedHull v' univ q₀ := by
    refine ⟨fun i => if i ∈ S₀ then α₀ i else 0, fun i _ => ?_, ?_, ?_⟩
    · dsimp only
      split_ifs with hi
      · exact hspec₀.weights_nonneg i hi
      · exact le_rfl
    · rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact hspec₀.weights_sum
    · rw [hq₀_eq]
      have hfilt : (univ.filter fun i => i ∈ S₀) = S₀ := by
        ext i
        simp
      have hsub : ∑ i : Fin k, (if i ∈ S₀ then α₀ i else 0) • v' i =
          ∑ i : Fin k, if i ∈ S₀ then α₀ i • v' i else 0 :=
        Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      rw [hsub, ← Finset.sum_filter, hfilt]
  -- If some vertex `v' i` violated the variational inequality, line search + reduction beats `S₀`.
  refine ⟨q₀, hq₀_hull, fun i => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨t₀, ht₀_pos, ht₀_le, hx₀_sq⟩ := exists_lineSearch_sqNorm_lt hlt
  have hx₀_hull : InIndexedHull v' univ ((1 - t₀) • q₀ + t₀ • v' i) :=
    inIndexedHull_lineSegment hq₀_hull ht₀_pos.le (by linarith)
  obtain ⟨S₁, α₁, hS₁proj, hS₁sq⟩ :=
    exists_feasible_affIndep_le_sqNorm v' k univ ((1 - t₀) • q₀ + t₀ • v' i) (by simp) hx₀_hull
  have hPS₁ : P S₁ := ⟨α₁, hS₁proj⟩
  rw [hqOf_unique hPS₁ α₁ hS₁proj.weights_sum hS₁proj.orth] at hS₁sq
  have hmin_le : sqNorm q₀ ≤ sqNorm (qOf S₁) :=
    hS₀min S₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPS₁⟩)
  linarith

end WolfeGramProjection

/-! ### Kirchberger Strict Separation Primitives and `d + 1` Sharpness -/

section KirchbergerPrimitives

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d : ℕ}

/-- Strict affine hyperplane separation between finite point sets `A, B : Finset (Fin d → K)`. -/
@[expose] def StrictlySeparated (A B : Finset (Fin d → K)) : Prop :=
  ∃ (a : Fin d → K) (γ : K),
    (∀ x ∈ A, dotProduct a x < γ) ∧ (∀ y ∈ B, γ < dotProduct a y)

/-- Open half-spaces `{z | dotProduct a z < γ}` are convex over every linearly ordered field. -/
private theorem convex_dotProduct_lt (a : Fin d → K) (γ : K) :
    Convex K {z : Fin d → K | dotProduct a z < γ} := by
  intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rcases lt_or_eq_of_le ht₁ with ht₁' | rfl
  · have h1 : t₁ * dotProduct a x < t₁ * γ := mul_lt_mul_of_pos_left hx ht₁'
    have h2 : t₂ * dotProduct a y ≤ t₂ * γ := mul_le_mul_of_nonneg_left hy.le ht₂
    have hγ : t₁ * γ + t₂ * γ = γ := by rw [← add_mul, hsum, one_mul]
    linarith
  · have ht₂' : t₂ = 1 := by linarith
    rw [ht₂', zero_mul, one_mul, zero_add]
    exact hy

/-- Disjointness of convex hulls of finite sets in `K^d` is equivalent to strict hyperplane
separation. -/
theorem strictlySeparated_iff_disjoint_hull (A B : Finset (Fin d → K)) :
    Disjoint (convexHull K (A : Set (Fin d → K))) (convexHull K (B : Set (Fin d → K))) ↔
      StrictlySeparated A B := by
  constructor
  · intro hdisj
    by_cases hA : A = ∅
    · subst hA
      exact ⟨0, -1, fun _ h => absurd h (Finset.notMem_empty _), fun y _ => by simp⟩
    · by_cases hB : B = ∅
      · subst hB
        exact ⟨0, 1, fun x _ => by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
      · -- Apply Wolfe's theorem to the Minkowski difference set `B - A`.
        have hAne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hA
        have hBne : B.Nonempty := Finset.ne_empty_iff_nonempty.mp hB
        let P := A ×ˢ B
        have hPne : P.Nonempty := hAne.product hBne
        let k := P.card
        have hk : 1 ≤ k := Finset.Nonempty.card_pos hPne
        let e : Fin k ≃ P := (Fintype.equivFinOfCardEq (by simp [k])).symm
        let v : Fin k → Fin d → K := fun i => (e i).val.snd - (e i).val.fst
        obtain ⟨q, ⟨w, hw_nn, hw_sum, hq_eq⟩, hvar⟩ := exists_simplex_min_sqDist_origin hk v
        have hq_ne : q ≠ 0 := by
          intro hq0
          let zA : Fin d → K := ∑ i : Fin k, w i • (e i).val.fst
          let zB : Fin d → K := ∑ i : Fin k, w i • (e i).val.snd
          have hzA : zA ∈ convexHull K (A : Set (Fin d → K)) :=
            sum_smul_mem_convexHull (fun i _ => (Finset.mem_product.mp (e i).property).left)
              hw_nn hw_sum
          have hzB : zB ∈ convexHull K (B : Set (Fin d → K)) :=
            sum_smul_mem_convexHull (fun i _ => (Finset.mem_product.mp (e i).property).right)
              hw_nn hw_sum
          have heq : zB - zA = q := by
            rw [hq_eq]
            dsimp only [zA, zB, v]
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
          have hz_eq : zA = zB := (sub_eq_zero.mp (heq.trans hq0)).symm
          exact Set.disjoint_left.mp hdisj hzA (hz_eq ▸ hzB)
        -- The nonzero minimum-norm vector `q` strictly separates `A` and `B` with gap `sqNorm q`.
        have hq_pos : 0 < sqNorm q := sqNorm_pos_of_ne_zero hq_ne
        have hsep_pair : ∀ x ∈ A, ∀ y ∈ B, dotProduct q x + sqNorm q ≤ dotProduct q y := by
          intro x hx y hy
          let i : Fin k := e.symm ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩⟩
          have hei : (e i).val = (x, y) := congrArg Subtype.val (e.apply_symm_apply _)
          have hvi := hvar i
          simp only [v, hei] at hvi
          rw [dotProduct_sub] at hvi
          linarith
        obtain ⟨x₀, hx₀, hmaxA⟩ := Finset.exists_max_image A (fun x => dotProduct q x) hAne
        obtain ⟨y₀, hy₀, hminB⟩ := Finset.exists_min_image B (fun y => dotProduct q y) hBne
        let γ : K := (dotProduct q x₀ + dotProduct q y₀) / 2
        have hgap : dotProduct q x₀ + sqNorm q ≤ dotProduct q y₀ := hsep_pair x₀ hx₀ y₀ hy₀
        refine ⟨q, γ, fun x hx => ?_, fun y hy => ?_⟩
        · have hxle := hmaxA x hx
          dsimp only [γ]
          linarith
        · have hyle := hminB y hy
          dsimp only [γ]
          linarith
  · -- Conversely, strict separating half-spaces are convex and disjoint.
    rintro ⟨a, γ, hA, hB⟩
    have hconvA : Convex K {z : Fin d → K | dotProduct a z < γ} := convex_dotProduct_lt a γ
    have hconvB : Convex K {z : Fin d → K | γ < dotProduct a z} := by
      have hset : {z : Fin d → K | γ < dotProduct a z} =
          {z : Fin d → K | dotProduct (-a) z < -γ} := by
        ext z
        simp only [Set.mem_ofPred_eq, neg_dotProduct]
        exact ⟨fun h => neg_lt_neg h, fun h => lt_of_neg_lt_neg h⟩
      rw [hset]
      exact convex_dotProduct_lt (-a) (-γ)
    rw [Set.disjoint_left]
    intro z hzA hzB
    have hlt : dotProduct a z < γ := convexHull_min (fun x hx => hA x hx) hconvA hzA
    have hgt : γ < dotProduct a z := convexHull_min (fun y hy => hB y hy) hconvB hzB
    linarith

/-- The `d + 1` vertices of the standard `d`-simplex in `K^d`: standard basis vectors for
`k < d`, and the origin `0` for `k = d`. -/
private def stdSimplexVertex (K : Type u) [Field K] {d : ℕ} (k : Fin (d + 1)) : Fin d → K :=
  if k.val < d then fun j => if j.val = k.val then 1 else 0 else 0

/-- Barycenter `(1/(d+1), …, 1/(d+1))` of the standard `d`-simplex in `K^d`. -/
private def stdSimplexBarycenter (K : Type u) [Field K] (d : ℕ) : Fin d → K :=
  fun _ => (1 : K) / ((d + 1 : ℕ) : K)

/-- Standard `d`-simplex vertices and their barycenter: the `d + 1` vertices are distinct, the
barycenter lies in their convex hull, and the barycenter is not itself a vertex (`d ≥ 1`). -/
private theorem stdSimplex_barycenter_spec (K : Type u) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (stdSimplexVertex K (d := d)) ∧
      stdSimplexBarycenter K d ∈
        convexHull K ((univ.image (stdSimplexVertex K (d := d)) : Finset (Fin d → K)) : Set _) ∧
      stdSimplexBarycenter K d ∉
        (univ.image (stdSimplexVertex K (d := d)) : Finset (Fin d → K)) := by
  have hd1_pos : (0 : K) < ((d + 1 : ℕ) : K) := Nat.cast_pos.mpr (by omega)
  have he_inj : Function.Injective (stdSimplexVertex K (d := d)) := by
    intro k₁ k₂ h
    by_cases h1 : k₁.val < d <;> by_cases h2 : k₂.val < d
    · have hc := congrFun h ⟨k₁.val, h1⟩
      simp only [stdSimplexVertex, h1, h2, ↓reduceIte] at hc
      split_ifs at hc with heq
      · exact Fin.ext heq
      · exact absurd hc one_ne_zero
    · have hc := congrFun h ⟨k₁.val, h1⟩
      simp only [stdSimplexVertex, h1, h2, ↓reduceIte, Pi.zero_apply] at hc
      exact absurd hc one_ne_zero
    · have hc := congrFun h ⟨k₂.val, h2⟩
      simp only [stdSimplexVertex, h1, h2, ↓reduceIte, Pi.zero_apply] at hc
      exact absurd hc.symm one_ne_zero
    · exact Fin.ext (by omega)
  have hbary_in : stdSimplexBarycenter K d ∈
      convexHull K ((univ.image (stdSimplexVertex K (d := d)) : Finset (Fin d → K)) : Set _) := by
    have hbary_eq : stdSimplexBarycenter K d =
        ∑ i : Fin (d + 1), ((1 : K) / ((d + 1 : ℕ) : K)) • stdSimplexVertex K i := by
      funext j
      simp only [stdSimplexBarycenter, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (Fin.castSucc j)]
      · simp [stdSimplexVertex, j.isLt]
      · intro k _ hkj
        dsimp only [stdSimplexVertex]
        split_ifs with hkd
        · dsimp only
          split_ifs with hjk
          · exact absurd (Fin.ext hjk.symm) hkj
          · simp
        · simp
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hbary_eq]
    refine sum_smul_mem_convexHull
      (fun i _ => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      (fun _ _ => div_nonneg zero_le_one hd1_pos.le) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hd1_pos.ne']
  have hbary_notA : stdSimplexBarycenter K d ∉
      (univ.image (stdSimplexVertex K (d := d)) : Finset (Fin d → K)) := by
    intro hmem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    by_cases hkd : k.val < d
    · have hval := congrFun hk ⟨k.val, hkd⟩
      simp only [stdSimplexVertex, hkd, ↓reduceIte, stdSimplexBarycenter] at hval
      have hlt : (1 : K) / ((d + 1 : ℕ) : K) < 1 := by
        rw [div_lt_one hd1_pos]
        have : (1 : ℕ) < d + 1 := by omega
        exact_mod_cast this
      linarith
    · have hval := congrFun hk ⟨0, hd⟩
      simp only [stdSimplexVertex, hkd, ↓reduceIte, Pi.zero_apply, stdSimplexBarycenter] at hval
      exact (div_pos zero_lt_one hd1_pos).ne hval
  exact ⟨he_inj, hbary_in, hbary_notA⟩

/-- Unit-sharpness of Kirchberger's threshold at `d + 1` for every `d ≥ 1`. -/
theorem exists_not_strictlySeparated_with_all_sub_d_add_one (K : Type u) [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {d : ℕ} (hd : 1 ≤ d) :
    ∃ A B : Finset (Fin d → K), ¬ StrictlySeparated A B ∧
      ∀ S ⊆ A ∪ B, S.card ≤ d + 1 → StrictlySeparated (A ∩ S) (B ∩ S) := by
  let e : Fin (d + 1) → Fin d → K := stdSimplexVertex K
  let bary : Fin d → K := stdSimplexBarycenter K d
  have hd1_pos : (0 : K) < ((d + 1 : ℕ) : K) := Nat.cast_pos.mpr (by omega)
  obtain ⟨he_inj, hbary_in, hbary_notA⟩ := stdSimplex_barycenter_spec K hd
  let A : Finset (Fin d → K) := univ.image e
  let B : Finset (Fin d → K) := {bary}
  -- The barycenter lies in `convexHull K A`, so `A` and `{bary}` are not strictly separated.
  have hnot_sep : ¬ StrictlySeparated A B :=
    (strictlySeparated_iff_disjoint_hull A B).not.mp fun h =>
      Set.disjoint_left.mp h hbary_in
        (subset_convexHull K _ (Finset.mem_coe.mpr (Finset.mem_singleton_self bary)))
  have hAcard : A.card = d + 1 := by rw [Finset.card_image_of_injective _ he_inj, Finset.card_fin]
  refine ⟨A, B, hnot_sep, fun S _ hScard => ?_⟩
  by_cases hbS : bary ∈ S
  · -- Since `|S| ≤ d + 1` and `bary ∈ S \ A`, some simplex vertex `e k₀` is omitted from `S`.
    have hAnS : ¬ A ⊆ S := by
      intro hsub
      have hbary_notA' : bary ∉ A := hbary_notA
      finset_card [hbary_notA']
    obtain ⟨x₀, hx₀A, hx₀_notS⟩ := Finset.not_subset.mp hAnS
    obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp hx₀A
    by_cases hk₀ : k₀.val < d
    · -- Missing coordinate vertex `j₀`: separate by coordinate `j₀`.
      let j₀ : Fin d := ⟨k₀.val, hk₀⟩
      refine ⟨fun j => if j = j₀ then 1 else 0, (1 : K) / ((2 * (d + 1) : ℕ) : K), ?_, ?_⟩
      · intro x hx
        obtain ⟨hxA, hxS⟩ := Finset.mem_inter.mp hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxA
        have hkne : k ≠ k₀ := fun h => hx₀_notS (h ▸ hxS)
        have hdot0 : dotProduct (fun j : Fin d => if j = j₀ then (1 : K) else 0) (e k) = 0 := by
          rw [dotProduct, Finset.sum_eq_single j₀]
          · simp only [↓reduceIte, one_mul, e, stdSimplexVertex]
            split_ifs with hkd
            · dsimp only
              split_ifs with hjk
              · exact absurd (Fin.ext hjk.symm) hkne
              · rfl
            · rfl
          · intro j _ hj
            simp [hj]
          · intro h
            exact absurd (Finset.mem_univ j₀) h
        rw [hdot0]
        exact div_pos zero_lt_one (Nat.cast_pos.mpr (by omega))
      · intro y hy
        have hyb : y = bary := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).left
        subst hyb
        have hdotb : dotProduct (fun j : Fin d => if j = j₀ then (1 : K) else 0) bary =
            (1 : K) / ((d + 1 : ℕ) : K) := by
          rw [dotProduct, Finset.sum_eq_single j₀]
          · simp [bary, stdSimplexBarycenter]
          · intro j _ hj
            simp [hj]
          · intro h
            exact absurd (Finset.mem_univ j₀) h
        rw [hdotb]
        have h2pos : (0 : K) < ((2 * (d + 1) : ℕ) : K) := Nat.cast_pos.mpr (by omega)
        rw [div_lt_div_iff₀ h2pos hd1_pos, one_mul, one_mul]
        have : d + 1 < 2 * (d + 1) := by omega
        exact_mod_cast this
    · -- Missing origin vertex `k₀ = d`: separate by negative coordinate sum `⟨-1, ·⟩`.
      refine ⟨fun _ => -1, -((d : K) + 1 / 2) / ((d + 1 : ℕ) : K), ?_, ?_⟩
      · intro x hx
        obtain ⟨hxA, hxS⟩ := Finset.mem_inter.mp hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxA
        have hkd : k.val < d := by
          by_contra hge
          have hkeq : k = k₀ := Fin.ext (by omega)
          exact hx₀_notS (hkeq ▸ hxS)
        have hdot : dotProduct (fun _ : Fin d => (-1 : K)) (e k) = -1 := by
          rw [dotProduct, Finset.sum_eq_single ⟨k.val, hkd⟩]
          · simp [e, stdSimplexVertex, hkd]
          · intro j _ hj
            simp only [e, stdSimplexVertex, hkd, ↓reduceIte]
            split_ifs with hjk
            · exact absurd (Fin.ext hjk) hj
            · simp
          · intro h
            exact absurd (Finset.mem_univ _) h
        rw [hdot, lt_div_iff₀ hd1_pos]
        cast_linarith
      · intro y hy
        have hyb : y = bary := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).left
        subst hyb
        have hdot : dotProduct (fun _ : Fin d => (-1 : K)) bary =
            -(d : K) / ((d + 1 : ℕ) : K) := by
          rw [dotProduct]
          simp only [bary, stdSimplexBarycenter, neg_one_mul]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        rw [hdot, div_lt_div_iff₀ hd1_pos hd1_pos]
        nlinarith
  · -- If `bary ∉ S`, then `B ∩ S = ∅` and separation is trivial.
    have hBemp : B ∩ S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      have hyb : y = bary := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).left
      exact hbS (hyb ▸ (Finset.mem_inter.mp hy).right)
    rw [hBemp]
    exact ⟨0, 1, fun _ _ => by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩

end KirchbergerPrimitives

end Cslib.Combinatorics.OrderedFieldConvexity
