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
import Mathlib.LinearAlgebra.Dual.Lemmas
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
* `LinearMap.exists_ne_zero_map_eq_zero_of_card_lt`: a linear map `(n → K) →ₗ[K] (m → K)` over a
  ring with `StrongRankCondition` and `|m| < |n|` has a nonzero kernel vector.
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

/-- A linear map `(n → K) →ₗ[K] (m → K)` over a ring satisfying the strong rank condition with
fewer target coordinates than source coordinates has a nonzero kernel vector. -/
theorem exists_ne_zero_map_eq_zero_of_card_lt {K m n : Type*} [Ring K] [StrongRankCondition K]
    [Fintype m] [Fintype n] (f : (n → K) →ₗ[K] (m → K))
    (h : Fintype.card m < Fintype.card n) :
    ∃ v : n → K, v ≠ 0 ∧ f v = 0 := by
  by_contra! hall
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun v hv =>
    by_contra fun hv0 => hall v hv0 hv
  exact h.not_ge (card_le_of_injective K f hinj)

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
theorem exists_vecMul_eq_zero_of_rank_lt {m n K : Type*} [Field K] [Fintype m]
    (A : Matrix m n K) (h : A.rank < Fintype.card m) :
    ∃ c : m → K, c ≠ 0 ∧ c ᵥ* A = 0 := by
  classical
  set W : Submodule K (m → K) := Submodule.span K (Set.range A.col)
  have hlt : W < ⊤ := lt_top_iff_ne_top.2 fun htop => by
    have hcard : A.rank = Fintype.card m := by
      rw [← Matrix.finrank_span_range_col, ← show W = Submodule.span K (Set.range A.col) from rfl,
        htop, finrank_top, Module.finrank_fintype_fun_eq_card]
    omega
  obtain ⟨φ, hφ, hmap⟩ := W.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  let c : m → K := fun i => φ fun j => if i = j then 1 else 0
  have heval (v : m → K) : φ v = c ⬝ᵥ v := by
    conv_lhs => rw [pi_eq_sum_univ v]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, mul_comm, c]
  refine ⟨c, fun hc => hφ (LinearMap.ext fun v => ?_), ?_⟩
  · rw [heval, hc, zero_dotProduct]
    rfl
  · ext j
    rw [Pi.zero_apply, vecMul, ← heval]
    exact (Submodule.mem_bot K).1
      (hmap ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, rfl⟩))

end Matrix
