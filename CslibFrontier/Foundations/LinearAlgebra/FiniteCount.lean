/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/LinearAlgebra/FiniteDimensional/Card.lean)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite Counting for Linear Maps, Hyperplanes, and Matrices

Cardinality and rank–nullity corollaries for finite additive homomorphisms, linear maps over
finite division rings, dot-product hyperplanes, and rectangular matrices.

## Main results

* `AddMonoidHom.card_filter_eq_mul_card_of_surjective`: each fiber of a surjective additive
  homomorphism `f : G →+ H` satisfies `#{x | f x = y} * |H| = |G|`.
* `LinearMap.card_filter_eq_card_ker`: each nonempty fiber `{u | f u = y}` of a linear map has
  cardinality `|ker f|`.
* `LinearMap.card_ker_eq_pow_sub_finrank`: over a finite division ring `K`,
  `|ker f| = |K| ^ (finrank K U - finrank K (range f))`.
* `LinearMap.finrank_ker_eq_sub_one_of_ne_zero`: a nonzero linear functional `f : U →ₗ[K] K`
  has kernel dimension `finrank K U - 1`.
* `LinearMap.exists_ne_zero_map_eq_zero_of_card_lt`: a linear map `(n → K) →ₗ[K] (m → K)` with
  `|m| < |n|` has a nonzero kernel vector.
* `Finset.card_filter_dotProduct_eq_mul_card` and `Finset.card_filter_dotProduct_eq`: for nonzero
  `v : ι → K` over a finite division ring, `#{x | x ⬝ᵥ v = c} * |K| = |K| ^ |ι|` and
  `#{x | x ⬝ᵥ v = c} = |K| ^ (|ι| - 1)`.
* `Matrix.rank_add_finrank_ker_mulVecLin`: `A.rank + finrank K (ker A.mulVecLin) = |n|`.
* `Matrix.exists_vecMul_eq_zero_of_rank_lt`: a matrix with `A.rank < |m|` has a nonzero left
  kernel vector.
-/

public section

open scoped Finset

namespace AddMonoidHom

/-- Every fiber of a surjective additive homomorphism `f : G →+ H` between finite types satisfies
`#{x : G | f x = y} * |H| = |G|`. -/
theorem card_filter_eq_mul_card_of_surjective {G H F : Type*} [AddGroup G] [Fintype G]
    [AddMonoid H] [Fintype H] [DecidableEq H] [FunLike F G H] [AddMonoidHomClass F G H]
    (f : F) (hf : Function.Surjective f) (y : H) :
    #{x : G | f x = y} * Fintype.card H = Fintype.card G := by
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G))
    (t := Finset.univ) (f := f) fun _ _ => Finset.mem_univ _
  simp only [Finset.card_univ] at hsum
  rw [hsum, Finset.sum_congr rfl fun z _ =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf z) (hf y),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

end AddMonoidHom

namespace LinearMap

/-- Every nonempty fiber `{u : U | f u = y}` of a linear map `f : U →ₗ[R] W` on a finite domain has
the same cardinality as `LinearMap.ker f`. -/
theorem card_filter_eq_card_ker {R U W : Type*} [Semiring R] [AddCommGroup U] [Module R U]
    [Fintype U] [AddCommMonoid W] [Module R W] [DecidableEq W]
    (f : U →ₗ[R] W) [Fintype (LinearMap.ker f)] {y : W} (hy : y ∈ Set.range f) :
    #{u : U | f u = y} = Fintype.card (LinearMap.ker f) := by
  rw [AddMonoidHom.card_fiber_eq_of_mem_range f hy ⟨0, map_zero f⟩, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => LinearMap.mem_ker.symm)

/-- Over a finite division ring `K`, the kernel of `f : U →ₗ[K] V` has cardinality
`|K| ^ (finrank K U - finrank K (range f))`. -/
theorem card_ker_eq_pow_sub_finrank {K U V : Type*} [DivisionRing K] [Fintype K]
    [AddCommGroup U] [Module K U] [Module.Finite K U] [AddCommGroup V] [Module K V]
    (f : U →ₗ[K] V) [Fintype (LinearMap.ker f)] :
    Fintype.card (LinearMap.ker f) =
      Fintype.card K ^ (Module.finrank K U - Module.finrank K (LinearMap.range f)) := by
  have hrn := f.finrank_range_add_finrank_ker
  rw [Module.card_eq_pow_finrank (K := K), show Module.finrank K (LinearMap.ker f) =
    Module.finrank K U - Module.finrank K (LinearMap.range f) by omega]

/-- A nonzero linear functional `f : U →ₗ[K] K` on a finite-dimensional space over a division ring
has kernel of dimension `finrank K U - 1`. -/
theorem finrank_ker_eq_sub_one_of_ne_zero {K U : Type*} [DivisionRing K] [AddCommGroup U]
    [Module K U] [Module.Finite K U] {f : U →ₗ[K] K} (hf : f ≠ 0) :
    Module.finrank K (LinearMap.ker f) = Module.finrank K U - 1 := by
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  have hsurj : Function.Surjective f := fun a =>
    ⟨(a * (f v)⁻¹) • v, by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]⟩
  have hrn := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrn
  omega

/-- A linear map `(n → K) →ₗ[K] (m → K)` with fewer target coordinates than source coordinates has
a nonzero kernel vector. -/
theorem exists_ne_zero_map_eq_zero_of_card_lt {K m n : Type*} [DivisionRing K]
    [Fintype m] [Fintype n] (f : (n → K) →ₗ[K] (m → K))
    (h : Fintype.card m < Fintype.card n) :
    ∃ v : n → K, v ≠ 0 ∧ f v = 0 := by
  have hker : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card])
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hker
  exact ⟨v, hv0, hv⟩

end LinearMap

namespace Finset

/-- For a nonzero vector `v : ι → K` over a finite division ring and any `c : K`,
`#{x : ι → K | x ⬝ᵥ v = c} * |K| = |K| ^ |ι|`. -/
theorem card_filter_dotProduct_eq_mul_card {ι K : Type*} [DivisionRing K] [Fintype K]
    [DecidableEq K] [Fintype ι] [DecidableEq ι] {v : ι → K} (hv : v ≠ 0) (c : K) :
    #{x : ι → K | x ⬝ᵥ v = c} * Fintype.card K = Fintype.card K ^ Fintype.card ι := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  let f : (ι → K) →+ K :=
    { toFun := fun x => x ⬝ᵥ v
      map_zero' := zero_dotProduct v
      map_add' := fun x y => add_dotProduct x y v }
  have hsurj : Function.Surjective f := fun b =>
    ⟨Pi.single i₀ (b * (v i₀)⁻¹), by
      simp [f, single_dotProduct, mul_assoc, inv_mul_cancel₀ hi₀]⟩
  simpa [f, Fintype.card_fun] using AddMonoidHom.card_filter_eq_mul_card_of_surjective f hsurj c

/-- For a nonzero vector `v : ι → K` over a finite division ring and any `c : K`, the affine
hyperplane `{x : ι → K | x ⬝ᵥ v = c}` has cardinality `|K| ^ (|ι| - 1)`. -/
theorem card_filter_dotProduct_eq {ι K : Type*} [DivisionRing K] [Fintype K]
    [DecidableEq K] [Fintype ι] [DecidableEq ι] {v : ι → K} (hv : v ≠ 0) (c : K) :
    #{x : ι → K | x ⬝ᵥ v = c} = Fintype.card K ^ (Fintype.card ι - 1) := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hv
  have hmul := card_filter_dotProduct_eq_mul_card hv c
  rw [← Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i₀⟩), pow_succ] at hmul
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos hmul

end Finset

namespace Matrix

/-- Rank–nullity for a matrix over a field: `A.rank + finrank K (ker A.mulVecLin) = |n|`. -/
theorem rank_add_finrank_ker_mulVecLin {m n K : Type*} [Field K] [Fintype n]
    (A : Matrix m n K) :
    A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) = Fintype.card n := by
  simpa only [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] using
    A.mulVecLin.finrank_range_add_finrank_ker

/-- A matrix over a field with rank strictly smaller than its number of rows has a nonzero left
kernel vector. -/
theorem exists_vecMul_eq_zero_of_rank_lt {m n K : Type*} [Field K] [Fintype m] [Finite n]
    (A : Matrix m n K) (h : A.rank < Fintype.card m) :
    ∃ c : m → K, c ≠ 0 ∧ c ᵥ* A = 0 := by
  have hker : 0 < Module.finrank K (LinearMap.ker Aᵀ.mulVecLin) := by
    have hrn := rank_add_finrank_ker_mulVecLin Aᵀ
    rw [Matrix.rank_transpose] at hrn
    omega
  obtain ⟨c, hc⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hker
  exact ⟨c.val, fun h0 => hc (Subtype.ext h0), by
    simpa [Matrix.mulVec_transpose] using LinearMap.mem_ker.1 c.property⟩

end Matrix
