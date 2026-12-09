/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Coordinate tensors of multilinear forms

Evaluating a multilinear form on lists of local vectors gives a party tensor. The coefficients
of those vectors in local bases witness a restriction of the coordinate tensor in those bases.
-/

public section

open Module

namespace Cslib.PartyTensor

variable {K : Type*} [CommSemiring K]

/-- The coordinate tensor of a multilinear form on lists of local input vectors. -/
@[expose] def multilinearTensor {ι : Type} {X : ι → Type*} [∀ i, AddCommMonoid (X i)]
    [∀ i, Module K (X i)] {α : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (F : MultilinearMap (RingHom.id K) X K) (a : ∀ i, α i → X i) : PartyTensor K ι where
  Index := α
  entry x := F fun i => a i (x i)

/-- Evaluating a multilinear form on local lists restricts its tensor in local bases. -/
theorem multilinearTensor_le_basis {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, AddCommMonoid (X i)] [∀ i, Module K (X i)] {α β : ι → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (F : MultilinearMap (RingHom.id K) X K) (a : ∀ i, α i → X i) (b : ∀ i, Basis (β i) K (X i)) :
    multilinearTensor F a ≤ multilinearTensor F (fun i => b i) := by
  refine ⟨fun i u v => (b i).repr (a i u) v, fun x => ?_⟩
  change F (fun i => a i (x i)) = ∑ z : ∀ i, β i,
    (∏ i, (b i).repr (a i (x i)) (z i)) * F (fun i => b i (z i))
  calc
    _ = F (fun i => ∑ j, (b i).repr (a i (x i)) j • b i j) := by simp only [Basis.sum_repr]
    _ = _ := by rw [F.map_sum]; simp only [F.map_smul_univ, RingHom.id_apply, smul_eq_mul]

end Cslib.PartyTensor
