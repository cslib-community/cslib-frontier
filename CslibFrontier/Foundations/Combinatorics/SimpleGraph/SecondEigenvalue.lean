/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Cheeger
public import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.SignlessLaplacian
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyInterlacing

/-!
# The second eigenvalue of a regular simple graph

Let `G` be an `n`-regular simple graph on a finite vertex set `V`, and let
`λ₁ ≥ λ₂ ≥ ⋯` be the eigenvalues of its real adjacency matrix. This module proves that `λ₁ = n`,
that all eigenvalues have absolute value at most `n`, and that in a connected graph only `λ₁`, and
the last eigenvalue when `G` is bipartite, have absolute value `n`. The ratio `λ₂ / n`
(`Cslib.ForMathlib.SimpleGraph.secondEigenvalueRatio`) controls the number of edges that leave a
set of vertices.

The eigenvalues are `Matrix.IsHermitian.eigenvalues₀`, which are listed in decreasing order from
index `0`, so `λ₂` has index `1`. The ratio agrees with the second eigenvalue of the walk operator
of a rotation map of `G` (`Cslib.ForMathlib.SimpleGraph.secondEigenvalueRatio_eq`), and the edge
bounds are those of `CslibFrontier.Foundations.Combinatorics.Expander.Mixing`.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.secondEigenvalueRatio`: the number `λ₂ / n`.
* `Cslib.ForMathlib.SimpleGraph.IsExpander`: every set of vertices has a large edge cut.

## Main results

* `Cslib.ForMathlib.Matrix.IsHermitian.dotProduct_mulVec_le_eigenvalues₀_one`:
  [Roth2006], Lemma 13.6.
* `Cslib.ForMathlib.SimpleGraph.adjMatrix_eigenvalues₀_zero`,
  `Cslib.ForMathlib.SimpleGraph.adjMatrix_eigenvalues₀_of_isBipartite` and
  `Cslib.ForMathlib.SimpleGraph.abs_adjMatrix_eigenvalues₀_lt`: [Roth2006], Proposition 13.4.
* `Cslib.ForMathlib.SimpleGraph.isGreatest_abs_adjMatrix_eigenvalues₀`: [Roth2006],
  Corollary 13.5.
* `Cslib.ForMathlib.SimpleGraph.le_card_interedges_compl`: [Roth2006], Theorem 13.7.
* `Cslib.ForMathlib.SimpleGraph.isExpander_of_le`: [Roth2006], Corollary 13.8.
* `Cslib.ForMathlib.SimpleGraph.IsExpander.card_interedges_self_le` and
  `Cslib.ForMathlib.SimpleGraph.card_interedges_self_le`: [Roth2006], Lemma 13.9 and
  Corollary 13.10.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
-/

public section

open Finset Matrix SimpleGraph

namespace Cslib.ForMathlib

/-! ### The two largest eigenvalues of a symmetric matrix -/

namespace Matrix.IsHermitian

variable {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}

private theorem re_inner_eq (y : EuclideanSpace ℝ m) :
    RCLike.re (inner ℝ y (toEuclideanLin A y)) = y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, dotProduct_comm]

omit [DecidableEq m] in
private theorem norm_sq_eq (y : EuclideanSpace ℝ m) : ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
  exact sum_congr rfl fun _ _ => sq _

omit [DecidableEq m] in
private theorem dotProduct_self_nonneg' (y : m → ℝ) : 0 ≤ y ⬝ᵥ y :=
  sum_nonneg fun _ _ => mul_self_nonneg _

omit [DecidableEq m] in
private theorem dotProduct_self_pos {y : m → ℝ} (hy : y ≠ 0) : 0 < y ⬝ᵥ y :=
  (dotProduct_self_nonneg' y).lt_of_ne' (dotProduct_self_eq_zero.not.2 hy)

/-- A symmetric real matrix has an orthonormal family of eigenvectors for its eigenvalues in
decreasing order. -/
theorem exists_eigenvectors_eigenvalues₀ (hA : A.IsHermitian) :
    ∃ b : Fin (Fintype.card m) → m → ℝ, (∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0) ∧
      ∀ i, A *ᵥ b i = hA.eigenvalues₀ i • b i := by
  let e : Fin (Fintype.card m) ≃ m := Fintype.equivOfCardEq (Fintype.card_fin _)
  refine ⟨fun i => (hA.eigenvectorBasis (e i)).ofLp, fun i j => ?_, fun i => ?_⟩
  · have := orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal (e j) (e i)
    simpa [EuclideanSpace.inner_eq_star_dotProduct, eq_comm] using this
  · rw [hA.mulVec_eigenvectorBasis, _root_.Matrix.IsHermitian.eigenvalues]
    simp only [e, Equiv.symm_apply_apply]

/-- The quadratic form of a symmetric matrix is at most the largest eigenvalue times the squared
norm. -/
theorem dotProduct_mulVec_le_eigenvalues₀_zero [Nonempty m] (hA : A.IsHermitian) (y : m → ℝ) :
    y ⬝ᵥ (A *ᵥ y) ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (y ⬝ᵥ y) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hy' : WithLp.toLp 2 y ≠ 0 := by simpa using hy
  obtain ⟨v, hv, hv0, h⟩ := exists_ne_zero_re_inner_le_eigenvalues₀ hA ⟨0, Fintype.card_pos⟩
    (W := ℝ ∙ WithLp.toLp 2 y) (by rw [finrank_span_singleton hy'])
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  have hc : c ≠ 0 := by rintro rfl; simp at hv0
  rw [re_inner_eq, norm_sq_eq] at h
  simp only [WithLp.ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
  have hc2 : 0 < c * c := mul_self_pos.2 hc
  nlinarith

variable [Nontrivial m]

/-- **[Roth2006], Lemma 13.6**: on the vectors orthogonal to an eigenvector of the largest
eigenvalue, the quadratic form of a symmetric matrix is at most the second largest eigenvalue times
the squared norm. -/
theorem dotProduct_mulVec_le_eigenvalues₀_one (hA : A.IsHermitian) {x y : m → ℝ} (hx : x ≠ 0)
    (hAx : A *ᵥ x = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • x) (hxy : y ⬝ᵥ x = 0) :
    y ⬝ᵥ (A *ᵥ y) ≤ hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ * (y ⬝ᵥ y) := by
  have hle : hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    hA.eigenvalues₀_antitone (Fin.mk_le_mk.2 zero_le_one)
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq]; exact dotProduct_mulVec_le_eigenvalues₀_zero hA y
  by_contra! hcon
  have hy : y ≠ 0 := by rintro rfl; simp at hcon
  have hxx := dotProduct_self_pos hx
  have hyy := dotProduct_self_pos hy
  have hli : LinearIndependent ℝ ![WithLp.toLp 2 x, WithLp.toLp 2 y] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have hab' : a • x + b • y = 0 := by simpa using congrArg WithLp.ofLp hab
    have h₁ := congrArg (· ⬝ᵥ x) hab'
    have h₂ := congrArg (· ⬝ᵥ y) hab'
    simp only [add_dotProduct, smul_dotProduct, hxy, dotProduct_comm x y, smul_eq_mul, mul_zero,
      add_zero, zero_add, zero_dotProduct, mul_eq_zero] at h₁ h₂
    exact ⟨h₁.resolve_right hxx.ne', h₂.resolve_right hyy.ne'⟩
  obtain ⟨v, hv, hv0, h⟩ := exists_ne_zero_re_inner_le_eigenvalues₀ hA ⟨1, Fintype.one_lt_card⟩
    (W := Submodule.span ℝ (Set.range ![WithLp.toLp 2 x, WithLp.toLp 2 y]))
    (by rw [finrank_span_eq_card hli]; simp)
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair] at hv
  obtain ⟨a, b, rfl⟩ := hv
  have hsymm : x ⬝ᵥ (A *ᵥ y) = 0 := by
    have hT : Aᵀ = A := (conjTranspose_eq_transpose_of_trivial A).symm.trans hA
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, hAx, smul_dotProduct, dotProduct_comm, hxy,
      smul_zero]
  rw [re_inner_eq, norm_sq_eq] at h
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add, mulVec_smul, hAx, dotProduct_add,
    add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, hxy, dotProduct_comm x y, hsymm,
    mul_zero, add_zero, zero_add] at h
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hab
    exact hv0 (by simp [hab.1, hab.2])
  have ha := mul_nonneg (mul_self_nonneg a) (mul_nonneg (sub_nonneg.2 hlt.le) hxx.le)
  have hb := mul_nonneg (mul_self_nonneg b) (sub_nonneg.2 hcon.le)
  rcases hab with hab | hab
  · have := mul_pos (mul_self_pos.2 hab) (mul_pos (sub_pos.2 hlt) hxx)
    nlinarith
  · have := mul_pos (mul_self_pos.2 hab) (sub_pos.2 hcon)
    nlinarith

/-- The second largest eigenvalue is the least bound for the quadratic form on the unit vectors
orthogonal to an eigenvector of the largest eigenvalue. -/
theorem eigenvalues₀_one_le_iff (hA : A.IsHermitian) {x : m → ℝ} (hx : x ≠ 0)
    (hAx : A *ᵥ x = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • x) {μ : ℝ} :
    hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ ≤ μ ↔
      ∀ y : m → ℝ, y ⬝ᵥ x = 0 → y ⬝ᵥ (A *ᵥ y) ≤ μ * (y ⬝ᵥ y) := by
  refine ⟨fun h y hy => (dotProduct_mulVec_le_eigenvalues₀_one hA hx hAx hy).trans
    (mul_le_mul_of_nonneg_right h (dotProduct_self_nonneg' y)), fun h => ?_⟩
  have hx' : WithLp.toLp 2 x ≠ (0 : EuclideanSpace ℝ m) := by simpa using hx
  have hdim : Module.finrank ℝ (ℝ ∙ (WithLp.toLp 2 x : EuclideanSpace ℝ m))ᗮ =
      Fintype.card m - 1 := by
    have h₁ := Submodule.finrank_add_finrank_orthogonal
      (ℝ ∙ (WithLp.toLp 2 x : EuclideanSpace ℝ m))
    rw [finrank_span_singleton hx', finrank_euclideanSpace] at h₁
    omega
  obtain ⟨v, hv, hv0, h'⟩ := exists_ne_zero_eigenvalues₀_le_re_inner hA
    ⟨1, Fintype.one_lt_card⟩ hdim.ge
  rw [re_inner_eq, norm_sq_eq] at h'
  have hvx : v.ofLp ⬝ᵥ x = 0 := by
    have := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using this
  have hvv : 0 < v.ofLp ⬝ᵥ v.ofLp := dotProduct_self_pos (by simpa using hv0)
  exact le_of_mul_le_mul_right (h'.trans (h _ hvx)) hvv

end Matrix.IsHermitian

/-! ### Regular graphs -/

namespace SimpleGraph

section Connected

variable {V : Type*} {G : SimpleGraph V}

/-- If the products `x u * y u` do not change along the edges of a connected graph and `x`, `y` are
orthogonal, then all these products vanish. -/
private theorem eq_zero_of_forall_adj_mul_eq [Fintype V] (hconn : G.Connected) {x y : V → ℝ}
    (hxy : x ⬝ᵥ y = 0) (h : ∀ u v, G.Adj u v → x u * y u = x v * y v) (u : V) :
    x u * y u = 0 := by
  have hconst (v : V) : x v * y v = x u * y u := by
    obtain ⟨w⟩ := hconn.preconnected v u
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (h _ _ hadj).trans ih
  have : Nonempty V := ⟨u⟩
  rw [dotProduct, sum_congr rfl fun v _ => hconst v, sum_const, nsmul_eq_mul] at hxy
  exact (mul_eq_zero.1 hxy).resolve_left (by simp)

private theorem eq_zero_of_forall_adj_abs_eq (hconn : G.Connected) {x : V → ℝ}
    (h : ∀ u v, G.Adj u v → |x u| = |x v|) {u : V} (hu : x u = 0) : x = 0 := by
  funext v
  obtain ⟨w⟩ := hconn.preconnected v u
  rw [Pi.zero_apply, ← abs_eq_zero]
  induction w with
  | nil => simpa using hu
  | cons hadj _ ih => exact (h _ _ hadj).trans (ih hu)

/-- The sum of the degrees in the subgraph induced on `S` is the number of ordered adjacent pairs
in `S`. -/
theorem sum_degree_induce_eq [DecidableRel G.Adj] (S : Finset V) :
    ∑ u : S, (G.induce (S : Set V)).degree u = #(G.interedges S S) := by
  rw [SimpleGraph.interedges, Rel.interedges, card_filter, sum_product, ← sum_coe_sort S]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_coe_sort S, ← card_filter, ← card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp

end Connected

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}

private theorem lapMatrix_eq [DecidableEq V] (hG : G.IsRegularOfDegree n) :
    G.lapMatrix ℝ = (n : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by
  rw [lapMatrix, hG.degMatrix_eq ℝ]
  ext u v; simp [Matrix.natCast_apply, Matrix.one_apply]

private theorem dotProduct_lapMatrix [DecidableEq V] (hG : G.IsRegularOfDegree n) (x : V → ℝ) :
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = n * (x ⬝ᵥ x) - x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  rw [lapMatrix_eq hG, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul]

private theorem dotProduct_signless [DecidableEq V] (hG : G.IsRegularOfDegree n) (x : V → ℝ) :
    x ⬝ᵥ ((G.degMatrix ℝ + G.adjMatrix ℝ) *ᵥ x) =
      n * (x ⬝ᵥ x) + x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  rw [show G.degMatrix ℝ = (n : ℝ) • (1 : Matrix V V ℝ) from by
      rw [hG.degMatrix_eq ℝ]; ext u v; simp [Matrix.natCast_apply, Matrix.one_apply],
    add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

/-- The quadratic form of the adjacency matrix of an `n`-regular graph is at most `n` times the
squared norm. -/
theorem dotProduct_adjMatrix_mulVec_le (hG : G.IsRegularOfDegree n) (x : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ n * (x ⬝ᵥ x) := by
  classical
  have h := dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset G x
  rw [dotProduct_lapMatrix hG] at h
  have : 0 ≤ ∑ e ∈ G.edgeFinset, e.lift ⟨fun u v => (x u - x v) ^ 2, fun u v => by ring⟩ :=
    sum_nonneg fun e _ => by induction e with | mk u v => exact sq_nonneg _
  linarith

/-- The quadratic form of the adjacency matrix of an `n`-regular graph is at least `-n` times the
squared norm. -/
theorem neg_le_dotProduct_adjMatrix_mulVec (hG : G.IsRegularOfDegree n) (x : V → ℝ) :
    -n * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  classical
  have h := dotProduct_degMatrix_add_adjMatrix_mulVec G x
  rw [dotProduct_signless hG] at h
  have : 0 ≤ ∑ e ∈ G.edgeFinset, e.lift ⟨fun u v => (x u + x v) ^ 2, fun u v => by ring⟩ :=
    sum_nonneg fun e _ => by induction e with | mk u v => exact sq_nonneg _
  linarith

/-- The eigenvectors of an `n`-regular graph for the eigenvalue `n` are the vectors that are
constant along edges. -/
theorem adjMatrix_mulVec_eq_smul_iff (hG : G.IsRegularOfDegree n) {x : V → ℝ} :
    G.adjMatrix ℝ *ᵥ x = (n : ℝ) • x ↔ ∀ u v, G.Adj u v → x u = x v := by
  classical
  rw [← lapMatrix_mulVec_eq_zero_iff_forall_adj, lapMatrix_eq hG, sub_mulVec, smul_mulVec,
    one_mulVec, sub_eq_zero, eq_comm]

/-- The eigenvectors of an `n`-regular graph for the eigenvalue `-n` are the vectors that change
sign along edges. -/
theorem adjMatrix_mulVec_eq_neg_smul_iff (hG : G.IsRegularOfDegree n) {x : V → ℝ} :
    G.adjMatrix ℝ *ᵥ x = (-n : ℝ) • x ↔ ∀ u v, G.Adj u v → x u = -x v := by
  classical
  refine ⟨fun hx u v huv => ?_, fun h => ?_⟩
  · have h := dotProduct_degMatrix_add_adjMatrix_mulVec G x
    rw [dotProduct_signless hG, hx, dotProduct_smul, smul_eq_mul, neg_mul, add_neg_cancel,
      eq_comm, sum_eq_zero_iff_of_nonneg fun e _ => by
        induction e with | mk u v => exact sq_nonneg _] at h
    have := h s(u, v) (by simpa using huv)
    simp only [Sym2.lift_mk] at this
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  · ext u
    rw [adjMatrix_mulVec_apply, sum_congr rfl (g := fun _ => -x u) fun v hv => by
      rw [h u v ((G.mem_neighborFinset _ _).1 hv), neg_neg], sum_const,
      card_neighborFinset_eq_degree, hG u]
    simp

/-- The all-one vector is an eigenvector of an `n`-regular graph for the eigenvalue `n`. -/
theorem adjMatrix_mulVec_one (hG : G.IsRegularOfDegree n) :
    G.adjMatrix ℝ *ᵥ 1 = (n : ℝ) • 1 :=
  (adjMatrix_mulVec_eq_smul_iff hG).2 fun _ _ _ => rfl

/-- In a connected `n`-regular graph two orthogonal eigenvectors for the eigenvalue `n`, or two for
the eigenvalue `-n`, are not both nonzero. -/
private theorem eq_zero_or_eq_zero (hG : G.IsRegularOfDegree n) (hconn : G.Connected)
    {x y : V → ℝ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hx : G.adjMatrix ℝ *ᵥ x = (ε * n) • x) (hy : G.adjMatrix ℝ *ᵥ y = (ε * n) • y)
    (hxy : x ⬝ᵥ y = 0) : x = 0 ∨ y = 0 := by
  have key (z : V → ℝ) (hz : G.adjMatrix ℝ *ᵥ z = (ε * n) • z) (u v : V) (huv : G.Adj u v) :
      z u = ε * z v := by
    rcases hε with rfl | rfl
    · rw [one_mul] at hz ⊢
      exact (adjMatrix_mulVec_eq_smul_iff hG).1 hz u v huv
    · rw [neg_one_mul] at hz ⊢
      exact (adjMatrix_mulVec_eq_neg_smul_iff hG).1 hz u v huv
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have habs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨u⟩ := hconn.nonempty
  have h0 := eq_zero_of_forall_adj_mul_eq hconn hxy (fun u v huv => by
    rw [key x hx u v huv, key y hy u v huv, mul_mul_mul_comm, hεε, one_mul]) u
  refine (mul_eq_zero.1 h0).imp ?_ ?_ <;>
  · refine fun h => eq_zero_of_forall_adj_abs_eq hconn (fun u v huv => ?_) h
    first
      | rw [key x hx u v huv, abs_mul, habs, one_mul]
      | rw [key y hy u v huv, abs_mul, habs, one_mul]

variable [DecidableEq V]

/-- All adjacency eigenvalues of an `n`-regular graph have absolute value at most `n`
([Roth2006], Problem 13.14, part 2). -/
theorem abs_adjMatrix_eigenvalues₀_le (hG : G.IsRegularOfDegree n) (i : Fin (Fintype.card V)) :
    |(G.isHermitian_adjMatrix ℝ).eigenvalues₀ i| ≤ n := by
  obtain ⟨b, hb, hA⟩ :=
    Matrix.IsHermitian.exists_eigenvectors_eigenvalues₀ (G.isHermitian_adjMatrix ℝ)
  have h₁ := dotProduct_adjMatrix_mulVec_le hG (b i)
  have h₂ := neg_le_dotProduct_adjMatrix_mulVec hG (b i)
  rw [hA, dotProduct_smul, hb, ite_eq_left rfl, smul_eq_mul, mul_one, mul_one] at h₁ h₂
  exact abs_le.2 ⟨h₂, h₁⟩

/-- **[Roth2006], Proposition 13.4, part (i)**: the largest adjacency eigenvalue of an `n`-regular
graph is `n`. The all-one vector is an eigenvector for it by `adjMatrix_mulVec_one`. -/
theorem adjMatrix_eigenvalues₀_zero [Nonempty V] (hG : G.IsRegularOfDegree n) :
    (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = n := by
  refine le_antisymm ((le_abs_self _).trans (abs_adjMatrix_eigenvalues₀_le hG _)) ?_
  have h := Matrix.IsHermitian.dotProduct_mulVec_le_eigenvalues₀_zero
    (G.isHermitian_adjMatrix ℝ) 1
  rw [adjMatrix_mulVec_one hG, dotProduct_smul, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h (by simp [Fintype.card_pos])

/-- **[Roth2006], Corollary 13.5**: the largest absolute value of an adjacency eigenvalue of an
`n`-regular graph, connected or not, is `n`. -/
theorem isGreatest_abs_adjMatrix_eigenvalues₀ [Nonempty V] (hG : G.IsRegularOfDegree n) :
    IsGreatest (Set.range fun i => |(G.isHermitian_adjMatrix ℝ).eigenvalues₀ i|) n :=
  ⟨⟨⟨0, Fintype.card_pos⟩, by simp only [adjMatrix_eigenvalues₀_zero hG, Nat.abs_cast]⟩, by
    rintro _ ⟨i, rfl⟩
    exact abs_adjMatrix_eigenvalues₀_le hG i⟩

private theorem ne_of_ne (hG : G.IsRegularOfDegree n) (hconn : G.Connected)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {i j : Fin (Fintype.card V)} (hij : i ≠ j)
    (hi : (G.isHermitian_adjMatrix ℝ).eigenvalues₀ i = ε * n) :
    (G.isHermitian_adjMatrix ℝ).eigenvalues₀ j ≠ ε * n := by
  intro hj
  obtain ⟨b, hb, hA⟩ :=
    Matrix.IsHermitian.exists_eigenvectors_eigenvalues₀ (G.isHermitian_adjMatrix ℝ)
  rcases eq_zero_or_eq_zero hG hconn hε (hi ▸ hA i) (hj ▸ hA j) (by rw [hb, ite_eq_right hij])
    with h | h
  · simpa [h] using hb i i
  · simpa [h] using hb j j

/-- In a connected `n`-regular graph only the first adjacency eigenvalue equals `n`. -/
theorem adjMatrix_eigenvalues₀_lt (hG : G.IsRegularOfDegree n) (hconn : G.Connected)
    {i : Fin (Fintype.card V)} (hi : 0 < (i : ℕ)) :
    (G.isHermitian_adjMatrix ℝ).eigenvalues₀ i < n := by
  have := hconn.nonempty
  refine lt_of_le_of_ne ((le_abs_self _).trans (abs_adjMatrix_eigenvalues₀_le hG _)) ?_
  simpa using ne_of_ne hG hconn (.inl rfl) (i := ⟨0, Fintype.card_pos⟩) (j := i)
    (fun h => hi.ne (congrArg Fin.val h)) (by rw [adjMatrix_eigenvalues₀_zero hG, one_mul])

/-- **[Roth2006], Proposition 13.4, part (ii), last eigenvalue**: the least adjacency eigenvalue of
a bipartite `n`-regular graph is `-n`. Connectedness is not needed. -/
theorem adjMatrix_eigenvalues₀_of_isBipartite [Nonempty V] (hG : G.IsRegularOfDegree n)
    (hbip : G.IsBipartite) :
    (G.isHermitian_adjMatrix ℝ).eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = -n := by
  refine le_antisymm ?_ (neg_le_of_abs_le (abs_adjMatrix_eigenvalues₀_le hG _))
  obtain ⟨c⟩ := hbip
  let x : V → ℝ := fun v => if c v = 0 then 1 else -1
  have hx : G.adjMatrix ℝ *ᵥ x = (-n : ℝ) • x := (adjMatrix_mulVec_eq_neg_smul_iff hG).2
    fun u v huv => by
      have h := c.valid huv
      have : c u = 0 ∧ c v = 1 ∨ c u = 1 ∧ c v = 0 := by omega
      rcases this with h | h <;> simp [x, h.1, h.2]
  have hxx (v : V) : x v * x v = 1 := by simp only [x]; split_ifs <;> norm_num
  have hx0 : WithLp.toLp 2 x ≠ (0 : EuclideanSpace ℝ V) := fun h => by
    obtain ⟨v⟩ := ‹Nonempty V›
    have : x v = 0 := congrFun (congrArg WithLp.ofLp h) v
    simpa [this] using hxx v
  obtain ⟨v, hv, hv0, h⟩ := Matrix.IsHermitian.exists_ne_zero_eigenvalues₀_le_re_inner
    (G.isHermitian_adjMatrix ℝ) ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    (W := ℝ ∙ WithLp.toLp 2 x) (by
      rw [finrank_span_singleton hx0]
      have := Fintype.card_pos (α := V)
      simp only
      omega)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
  have ha : a ≠ 0 := by rintro rfl; simp at hv0
  rw [Matrix.IsHermitian.re_inner_eq, Matrix.IsHermitian.norm_sq_eq] at h
  simp only [WithLp.ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hx] at h
  have hpos : 0 < a * (a * (x ⬝ᵥ x)) := by
    rw [← mul_assoc, dotProduct, sum_congr rfl fun v _ => hxx v]
    have := mul_self_pos.2 ha
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
    have : (0 : ℝ) < Fintype.card V := mod_cast Fintype.card_pos
    positivity
  refine le_of_mul_le_mul_right ?_ hpos
  linarith

/-- **[Roth2006], Proposition 13.4, parts (ii) and (iii)**: in a connected `n`-regular graph every
adjacency eigenvalue other than the first, and other than the last if the graph is bipartite, has
absolute value less than `n`. -/
theorem abs_adjMatrix_eigenvalues₀_lt (hG : G.IsRegularOfDegree n) (hconn : G.Connected)
    {i : Fin (Fintype.card V)} (hi : 0 < (i : ℕ))
    (hlast : G.IsBipartite → (i : ℕ) + 1 < Fintype.card V) :
    |(G.isHermitian_adjMatrix ℝ).eigenvalues₀ i| < n := by
  have := hconn.nonempty
  refine abs_lt.2 ⟨?_, adjMatrix_eigenvalues₀_lt hG hconn hi⟩
  refine lt_of_le_of_ne (neg_le_of_abs_le (abs_adjMatrix_eigenvalues₀_le hG _)) fun h => ?_
  by_cases hbip : G.IsBipartite
  · refine ne_of_ne hG hconn (.inr rfl)
      (i := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩) (j := i)
      (fun h => ?_) (by rw [adjMatrix_eigenvalues₀_of_isBipartite hG hbip, neg_one_mul])
      (by rw [← h, neg_one_mul])
    have := congrArg Fin.val h
    have := hlast hbip
    simp only at *
    omega
  · obtain ⟨b, hb, hA⟩ :=
      Matrix.IsHermitian.exists_eigenvectors_eigenvalues₀ (G.isHermitian_adjMatrix ℝ)
    have hneg := (adjMatrix_mulVec_eq_neg_smul_iff hG).1 (h ▸ hA i)
    have hne (v : V) : b i v ≠ 0 := fun hv => by
      have := eq_zero_of_forall_adj_abs_eq hconn
        (fun u w huw => by rw [hneg u w huw, abs_neg]) hv
      simpa [this] using hb i i
    refine hbip ⟨Coloring.mk (fun v => if 0 < b i v then 0 else 1) fun {u v} huv => ?_⟩
    have h₁ := hneg u v huv
    have h₂ := hne v
    rcases lt_or_gt_of_ne h₂ with h₃ | h₃
    · simp [h₁, h₃, h₃.not_gt]
    · simp [h₁, h₃, h₃.not_gt]

/-! ### The second eigenvalue and edge cuts -/

section SecondEigenvalue

variable [Nontrivial V]

variable (G n) in
/-- The ratio `λ₂ / n` between the second largest adjacency eigenvalue and the degree `n`. It is
denoted by `γ` with the graph as index in [Roth2006], §13.2, p. 402. -/
@[expose] noncomputable def secondEigenvalueRatio : ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ / n

/-- The second eigenvalue ratio of an `n`-regular graph is the least bound for the quadratic form
of the adjacency matrix, divided by `n`, on the unit vectors with sum zero. -/
theorem secondEigenvalueRatio_le_iff (hG : G.IsRegularOfDegree n) (hn : 0 < n) {μ : ℝ} :
    secondEigenvalueRatio G n ≤ μ ↔ ∀ y : V → ℝ, ∑ v, y v = 0 →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ μ * n * (y ⬝ᵥ y) := by
  rw [secondEigenvalueRatio, div_le_iff₀ (by positivity),
    Matrix.IsHermitian.eigenvalues₀_one_le_iff (x := 1) _ one_ne_zero (by
      rw [adjMatrix_mulVec_one hG, adjMatrix_eigenvalues₀_zero hG])]
  simp only [dotProduct_one]

/-- The quadratic form of the adjacency matrix on the vectors with sum zero. -/
theorem dotProduct_adjMatrix_mulVec_le_secondEigenvalueRatio (hG : G.IsRegularOfDegree n)
    (hn : 0 < n) {y : V → ℝ} (hy : ∑ v, y v = 0) :
    y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ secondEigenvalueRatio G n * n * (y ⬝ᵥ y) :=
  (secondEigenvalueRatio_le_iff hG hn).1 le_rfl y hy

theorem secondEigenvalueRatio_le_one (hG : G.IsRegularOfDegree n) (hn : 0 < n) :
    secondEigenvalueRatio G n ≤ 1 :=
  (secondEigenvalueRatio_le_iff hG hn).2 fun y _ => by
    simpa using dotProduct_adjMatrix_mulVec_le hG y

/-- The second eigenvalue ratio is the second eigenvalue of the walk operator of any simple rotation
map that presents the graph. -/
theorem secondEigenvalueRatio_eq {D : Type*} [Fintype D] [Nonempty D] {R : RotationMap V D}
    [DecidableRel R.toSimpleGraph.Adj] (hR : R.IsSimple) :
    secondEigenvalueRatio R.toSimpleGraph (Fintype.card D) = R.secondEigenvalue := by
  have hD : (0 : ℝ) < Fintype.card D := mod_cast Fintype.card_pos
  have hV : (0 : ℝ) < Fintype.card V := mod_cast Fintype.card_pos
  refine eq_of_forall_ge_iff fun μ => ?_
  rw [secondEigenvalueRatio_le_iff (hR.isRegularOfDegree) Fintype.card_pos,
    RotationMap.secondEigenvalue_le_iff]
  refine forall_congr' fun y => ?_
  simp only [Fintype.expect_eq_sum_div_card, div_eq_zero_iff, hV.ne', or_false]
  refine imp_congr_right fun _ => ?_
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hV]
  have h : y ⬝ᵥ (R.toSimpleGraph.adjMatrix ℝ *ᵥ y) =
      Fintype.card D * ∑ v, y v * R.walk y v := by
    rw [dotProduct, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [hR.walk_apply_eq_sum_neighborFinset, adjMatrix_mulVec_apply]
    field_simp
  rw [h, mul_right_comm, mul_comm _ (Fintype.card D : ℝ), mul_le_mul_iff_right₀ hD]
  simp only [dotProduct, pow_two]

/-- **[Roth2006], Theorem 13.7**: in an `n`-regular graph, at least
`(1 - λ₂ / n) * n * |S| * (1 - |S| / |V|)` edges leave the set `S`. The ordered pairs in
`G.interedges S Sᶜ` correspond to the edges of the cut. -/
theorem le_card_interedges_compl (hG : G.IsRegularOfDegree n) (hn : 0 < n) (S : Finset V) :
    (1 - secondEigenvalueRatio G n) * n * #S * (1 - #S / Fintype.card V) ≤
      #(G.interedges S Sᶜ) := by
  obtain ⟨R, hR, rfl⟩ := RotationMap.exists_isSimple_toSimpleGraph_eq hG
  have : NeZero n := ⟨hn.ne'⟩
  have h := R.le_card_interedges_compl_of_expect_mul_walk_le
    (fun f hf => R.expect_mul_walk_le_secondEigenvalue_mul hf) S
  have hr := secondEigenvalueRatio_eq hR
  rw [Fintype.card_fin] at hr h
  have hV : (0 : ℝ) < Fintype.card V := mod_cast Fintype.card_pos
  rw [hR.card_interedges]
  refine le_of_eq_of_le ?_ h
  rw [← hr, card_compl, Nat.cast_sub (card_le_univ _)]
  field_simp

end SecondEigenvalue

variable (G n) in
/-- An `n`-regular graph is an `(n, ξ)`-expander if at least `ξ * n * |S| * (1 - |S| / |V|)` edges
leave every set `S` of vertices ([Roth2006], §13.3, equation (13.8)). -/
structure IsExpander (ξ : ℝ) : Prop where
  /-- The graph is `n`-regular. -/
  isRegularOfDegree : G.IsRegularOfDegree n
  /-- Every set of vertices has a large edge cut. -/
  le_card_interedges_compl (S : Finset V) :
    ξ * n * #S * (1 - #S / Fintype.card V) ≤ #(G.interedges S Sᶜ)

/-- **[Roth2006], Corollary 13.8**: an `n`-regular graph is an `(n, ξ)`-expander for
`ξ ≤ 1 - λ₂ / n`. -/
theorem isExpander_of_le [Nontrivial V] (hG : G.IsRegularOfDegree n) (hn : 0 < n) {ξ : ℝ}
    (hξ : ξ ≤ 1 - secondEigenvalueRatio G n) : IsExpander G n ξ := by
  refine ⟨hG, fun S => le_trans ?_ (le_card_interedges_compl hG hn S)⟩
  have hV : (0 : ℝ) < Fintype.card V := mod_cast Fintype.card_pos
  have : (0 : ℝ) ≤ 1 - #S / Fintype.card V := by
    rw [sub_nonneg, div_le_one hV]; exact_mod_cast card_le_univ S
  gcongr

/-- Twice the number of edges with both endpoints in `S` is the number of ordered adjacent pairs
in `S`. -/
theorem two_mul_card_filter_edgeFinset_eq [Fintype G.edgeSet] (S : Finset V) :
    2 * #{e ∈ G.edgeFinset | ∀ v ∈ e, v ∈ S} = #(G.interedges S S) := by
  have h := sum_sum_ite_adj_eq_sum_edgeFinset G
    (fun e : Sym2 V => if ∀ v ∈ e, v ∈ S then 1 else 0)
  rw [card_filter, ← smul_eq_mul, ← h, SimpleGraph.interedges, Rel.interedges, card_filter,
    sum_product, ← sum_subset (subset_univ S)]
  · refine sum_congr rfl fun u hu => ?_
    rw [← sum_subset (subset_univ S)]
    · exact sum_congr rfl fun v hv => by simp [hu, hv]
    · intro v _ hv; simp [hv]
  · intro u _ hu; simp [hu]

/-- **[Roth2006], Lemma 13.9**: in an `(n, ξ)`-expander, the average degree of the subgraph induced
on a nonempty set `S` of size `σ |V|` is at most `(ξ σ + 1 - ξ) n`. The average degree is written
with the ordered adjacent pairs in `S`; see `sum_degree_induce_eq` and
`two_mul_card_filter_edgeFinset_eq`. -/
theorem IsExpander.card_interedges_self_le {ξ : ℝ} (hG : IsExpander G n ξ) {S : Finset V}
    (hS : S.Nonempty) :
    (#(G.interedges S S) : ℝ) / #S ≤ (ξ * (#S / Fintype.card V) + 1 - ξ) * n := by
  have hS' : (0 : ℝ) < #S := mod_cast hS.card_pos
  have h := hG.le_card_interedges_compl S
  have hdeg : #(G.interedges S S) + #(G.interedges S Sᶜ) = n * #S := by
    rw [← Nat.cast_inj (R := ℕ)]
    have : ∀ T : Finset V, #(G.interedges S T) = ∑ u ∈ S, #{v ∈ T | G.Adj u v} := fun T => by
      rw [SimpleGraph.interedges, Rel.interedges, card_filter, sum_product]
      exact sum_congr rfl fun u _ => (card_filter _ _).symm
    rw [this, this, ← sum_add_distrib, sum_congr rfl (g := fun _ => n) fun u _ => by
      rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union,
        union_compl, ← hG.isRegularOfDegree u, ← card_neighborFinset_eq_degree]
      congr 1; ext v; simp, sum_const, smul_eq_mul, mul_comm]
  have hdeg' : (#(G.interedges S S) : ℝ) + #(G.interedges S Sᶜ) = n * #S := mod_cast hdeg
  rw [div_le_iff₀ hS']
  linarith

/-- **[Roth2006], Corollary 13.10**: in an `n`-regular graph, the average degree of the subgraph
induced on a nonempty set `S` of size `σ |V|` is at most `((1 - λ₂ / n) σ + λ₂ / n) n`. -/
theorem card_interedges_self_le [Nontrivial V] (hG : G.IsRegularOfDegree n) (hn : 0 < n)
    {S : Finset V} (hS : S.Nonempty) :
    (#(G.interedges S S) : ℝ) / #S ≤ ((1 - secondEigenvalueRatio G n) * (#S / Fintype.card V) +
      secondEigenvalueRatio G n) * n := by
  have h := (isExpander_of_le hG hn le_rfl).card_interedges_self_le hS
  convert h using 2
  ring

end SimpleGraph

end Cslib.ForMathlib
