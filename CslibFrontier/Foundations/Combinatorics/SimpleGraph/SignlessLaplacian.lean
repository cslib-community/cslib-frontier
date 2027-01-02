/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SignedIncidence
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.OrientedIncidence
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Incidence matrices of oriented graphs and the signless Laplacian

An *orientation* of a graph `G` chooses, for every edge, which endpoint comes first. It is given
here by functions `s t` from the edges to the vertices with `s(s e, t e) = e`. The column at `e` of
the oriented incidence matrix `Cslib.ForMathlib.Matrix.signedIncidence R s t` has `1` at `s e` and
`-1` at `t e`. For every orientation the Gram
matrix of the rows is the Laplacian `D - A`, and for the unoriented incidence matrix it is the
signless Laplacian `D + A`. The two quadratic forms are sums over the edges of `(x u - x v) ^ 2`
and `(x u + x v) ^ 2`.

Mathlib's incidence matrix has the vertices as rows and all unordered pairs as columns, so it is
the transpose of the matrix in [Roth2006], §13.1, with zero columns added.

## Main results

* `Cslib.ForMathlib.SimpleGraph.signedIncidence_mul_transpose` and
  `Cslib.ForMathlib.SimpleGraph.incMatrix_mul_transpose_eq_degMatrix_add_adjMatrix`:
  [Roth2006], Lemma 13.2.
* `Cslib.ForMathlib.SimpleGraph.dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset` and
  `Cslib.ForMathlib.SimpleGraph.dotProduct_degMatrix_add_adjMatrix_mulVec`:
  [Roth2006], Corollary 13.3.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
-/

public section

open Finset Matrix SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V R : Type*} [DecidableEq V] (G : SimpleGraph V)

variable [Fintype V] [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- A sum over the ordered pairs of adjacent vertices counts every edge in both directions. -/
theorem sum_sum_ite_adj_eq_sum_edgeFinset [Fintype G.edgeSet] [AddCommMonoid R]
    (F : Sym2 V → R) :
    (∑ u, ∑ v, if G.Adj u v then F s(u, v) else 0) = 2 • ∑ e ∈ G.edgeFinset, F e := by
  classical
  have h : (∑ u, ∑ v, if G.Adj u v then F s(u, v) else 0) = ∑ d : G.Dart, F d.edge := by
    rw [← Fintype.sum_prod_type' (f := fun u v => if G.Adj u v then F s(u, v) else 0),
      ← sum_filter]
    refine (sum_bij' (fun d _ => d.toProd) (fun p hp => ⟨p, (mem_filter.1 hp).2⟩)
      (by simp) (by simp) (by simp) (by simp) (fun d _ => rfl)).symm
  rw [h, ← sum_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge) (t := G.edgeFinset)
    (by simp), smul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [sum_congr rfl (g := fun _ => F e) fun d hd => by rw [(mem_filter.1 hd).2], sum_const,
    G.dart_edge_fiber_card e (by simpa using he)]

/-- **[Roth2006], Lemma 13.2 (signless part)**: the unoriented incidence matrix has Gram matrix
`D + A`. -/
theorem incMatrix_mul_transpose_eq_degMatrix_add_adjMatrix [Semiring R] :
    G.incMatrix R * (G.incMatrix R)ᵀ = G.degMatrix R + G.adjMatrix R := by
  ext u v
  rw [incMatrix_mul_transpose]
  by_cases h : u = v <;> simp [degMatrix, h]

/-- **[Roth2006], Lemma 13.2 (Laplacian part)**: for every orientation, the oriented incidence
matrix has Gram matrix `D - A`. -/
theorem signedIncidence_mul_transpose [Ring R] {s t : G.edgeSet → V}
    (hst : ∀ e, s(s e, t e) = (e : Sym2 V)) :
    Matrix.signedIncidence R s t * (Matrix.signedIncidence R s t)ᵀ = G.lapMatrix R := by
  have hentry (u v : V) (e : G.edgeSet) :
      Matrix.signedIncidence R s t u e * Matrix.signedIncidence R s t v e =
        ((orientedIncMatrix G u e * orientedIncMatrix G v e : ℤ) : R) := by
    have he : s(s e, t e) = s((e : Sym2 V).out.1, (e : Sym2 V).out.2) := by
      rw [hst]; exact (Quot.out_eq (e : Sym2 V)).symm
    simp only [Matrix.signedIncidence, Matrix.of_apply, orientedIncMatrix_apply]
    rcases Sym2.eq_iff.1 he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;> push_cast
    · rfl
    · noncomm_ring
  ext u v
  have h := congrArg (Int.cast : ℤ → R) (congrFun₂ (orientedIncMatrix_mul_transpose (G := G)) u v)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, ← hentry] at h ⊢
  rw [h]
  simp only [lapMatrix, degMatrix, Matrix.sub_apply, Matrix.diagonal_apply, adjMatrix_apply]
  push_cast
  rfl

/-- **[Roth2006], Corollary 13.3, for `D - A`**: the quadratic form of the Laplacian is the sum
over the edges of the squared differences. -/
theorem dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset (x : V → ℝ) :
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = ∑ e ∈ G.edgeFinset,
      e.lift ⟨fun u v => (x u - x v) ^ 2, fun u v => by ring⟩ := by
  have h := G.lapMatrix_toLinearMap₂' ℝ x
  have h' := sum_sum_ite_adj_eq_sum_edgeFinset G
    (Sym2.lift ⟨fun u v => (x u - x v) ^ 2, fun u v => by ring⟩)
  simp only [Sym2.lift_mk] at h'
  rw [toLinearMap₂'_apply'] at h
  rw [h, h', two_smul]
  ring

/-- **[Roth2006], Corollary 13.3, for `D + A`**: the quadratic form of the signless Laplacian is
the sum over the edges of the squared sums. -/
theorem dotProduct_degMatrix_add_adjMatrix_mulVec (x : V → ℝ) :
    x ⬝ᵥ ((G.degMatrix ℝ + G.adjMatrix ℝ) *ᵥ x) = ∑ e ∈ G.edgeFinset,
      e.lift ⟨fun u v => (x u + x v) ^ 2, fun u v => by ring⟩ := by
  have h := dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset G x
  have h₁ := sum_sum_ite_adj_eq_sum_edgeFinset G
    (Sym2.lift ⟨fun u v => x u * x v, fun u v => mul_comm _ _⟩)
  simp only [Sym2.lift_mk] at h₁
  have h₂ : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ u, ∑ v, if G.Adj u v then x u * x v else 0 := by
    rw [dotProduct_mulVec_adjMatrix]
  have h₃ : ∑ e ∈ G.edgeFinset, e.lift ⟨fun u v => (x u + x v) ^ 2, fun u v => by ring⟩ =
      ∑ e ∈ G.edgeFinset, e.lift ⟨fun u v => (x u - x v) ^ 2, fun u v => by ring⟩ +
        4 * ∑ e ∈ G.edgeFinset, e.lift ⟨fun u v => x u * x v, fun u v => mul_comm _ _⟩ := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    induction e with | mk u v => simp only [Sym2.lift_mk]; ring
  rw [h₃, ← h, lapMatrix, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, h₂, h₁, two_smul]
  ring

end Cslib.ForMathlib.SimpleGraph
