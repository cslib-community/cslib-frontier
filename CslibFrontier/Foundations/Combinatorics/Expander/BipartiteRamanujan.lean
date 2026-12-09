/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
public import CslibFrontier.Foundations.Combinatorics.Expander.BipartiteRotation
public import CslibFrontier.Foundations.Combinatorics.Expander.GodsilAndStrictRamanujan
public import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Variance
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite `d`-Regular Ramanujan Spectral-Gap Interface (`λ₂ ≤ 2 √(d - 1)`)

This module provides a unified spectral-gap interface for `d`-regular bipartite Ramanujan graphs
connecting:

1. **`SimpleGraph` adjacency Rayleigh/eigenvalue bounds (`Cslib.Ramanujan.IsRamanujanBipartite`,
   `Cslib.InterlacingFamilies.IsStrictRamanujanBipartite`)**:
   - Trivial bipartition eigenmodes `1` (`+d`) and `χ` (`-d`), balanced bipartition parts
     (`card_color_eq_of_isRegularOfDegree`), and bipartite spectral reflection
     `A (χ • f) = -χ • (A f)` (`adjMatrix_mulVec_bipartitionSign_mul`).
   - Equivalence between the two-vector orthogonal Rayleigh bound
     `|f ⬝ᵥ (A *ᵥ f)| ≤ 2 √(d - 1) ‖f‖²` (`f ⊥ {1, χ}`, independent of coloring via
     `abs_dotProduct_adjMatrix_le_of_isRamanujanBipartite`), the one-sided mean-zero Rayleigh bound
     `f ⬝ᵥ (A *ᵥ f) ≤ 2 √(d - 1) ‖f‖²` (`∑ f = 0`,
     `isRamanujanBipartite_iff_forall_sum_eq_zero_rayleigh_le`), the `ℓ²` operator-norm bound
     `‖A *ᵥ f‖₂ ≤ 2 √(d - 1) ‖f‖₂` on `{1, χ}⊥`
     (`rayleigh_nontrivial_le_iff_adjMatrix_mulVec_sq_le`), and nontrivial eigenvalue bounds
     (`abs_eigenvalue_le_of_isRamanujanBipartite`).
2. **`BipartiteRotationMap` spectral-gap interface (`Cslib.BipartiteRamanujan.IsRamanujan`)**:
   - Exact identification `B.toRotationMap.secondEigenvalue = B.nontrivialSingularValue` for all
     nontrivial regular bipartite multigraphs
     (`secondEigenvalue_toRotationMap_eq_nontrivialSingularValue`, and `≤` unconditionally),
     equating the normalized second eigenvalue `λ₂(B.toRotationMap)` with
     the second singular value `σ₂(B)` [HooryLinialWigderson2006, §2.4].
   - Normalized Ramanujan predicate `IsRamanujan B`
     (`B.nontrivialSingularValue ≤ 2 √(|D| - 1) / |D|`),
     bipartite expander mixing lemma, Cheeger cut bound, and Kahale-style bipartite vertex expansion
     (`mul_card_neighbors_ge_of_isRamanujan`) [Kahale1995].
3. **Exact `SimpleGraph` ↔ `BipartiteRotationMap` conversion (`bipartiteRotationOfColoring`)**:
   - Converts any `d`-regular bipartite simple graph `(G, c)` into a simple `BipartiteRotationMap`
     over `{v // c v = true}` and `{v // c v = false}`, proving
     `IsRamanujanBipartite G d ↔ Nonempty (G.Coloring Bool) ∧ R.secondEigenvalue ≤ 2 √(d - 1) / d`
     (`isRamanujanBipartite_iff_secondEigenvalue_le`) and lifting
     `exists_strict_bipartite_ramanujan_family` [MarcusSpielmanSrivastava2015] to an infinite family
     of connected simple `BipartiteRotationMap`s with `σ₂ = λ₂ < 2 √(d - 1) / d`
     (`exists_strict_bipartiteRotation_ramanujan_family`).

## Main definitions

* `Cslib.BipartiteRamanujan.IsRamanujan`: normalized spectral-gap Ramanujan property
  `B.nontrivialSingularValue ≤ 2 √(|D| - 1) / |D|` for a `BipartiteRotationMap`.
* `Cslib.BipartiteRamanujan.bipartiteRotationOfColoring`: explicit `BipartiteRotationMap` of a
  `d`-regular bipartite simple graph from a `Bool`-coloring.
* `Cslib.BipartiteRamanujan.coloringEquiv`: partition equivalence from a `Bool`-coloring.
* `Cslib.BipartiteRamanujan.reindexBipartite`: vertex reindexing for `BipartiteRotationMap`.

## Main results

* `Cslib.BipartiteRamanujan.secondEigenvalue_toRotationMap_le_nontrivialSingularValue`,
  `Cslib.BipartiteRamanujan.secondEigenvalue_toRotationMap_eq_nontrivialSingularValue`:
  `λ₂(B.toRotationMap) = σ₂(B)` on nontrivial bipartite regular multigraphs.
* `Cslib.BipartiteRamanujan.isRamanujanBipartite_iff_forall_sum_eq_zero_rayleigh_le`,
  `Cslib.BipartiteRamanujan.rayleigh_nontrivial_le_iff_adjMatrix_mulVec_sq_le`: equivalent mean-zero
  Rayleigh and `ℓ²` operator-norm formulations of `IsRamanujanBipartite`.
* `Cslib.BipartiteRamanujan.isRamanujanBipartite_iff_secondEigenvalue_le`,
  `Cslib.BipartiteRamanujan.isRamanujan_bipartiteRotationOfColoring`,
  `Cslib.BipartiteRamanujan.secondEigenvalue_walkEuclidean_le_of_isRamanujanBipartite`: equivalence
  with `RotationMap.secondEigenvalue ≤ 2 √(d - 1) / d`, coloring-independent `IsRamanujan`
  transfer, and `walkEuclidean.eigenvalues` at index `1`.
* `Cslib.BipartiteRamanujan.abs_card_interedges_sub_le_of_isRamanujanBipartite`,
  `Cslib.BipartiteRamanujan.mul_card_neighbors_ge_of_isRamanujanBipartite`: bipartite EML and
  Kahale bipartite vertex expansion directly on `IsRamanujanBipartite`.
* `Cslib.BipartiteRamanujan.exists_strict_bipartiteRotation_ramanujan_family`: infinite family of
  connected simple `BipartiteRotationMap`s satisfying `σ₂ = λ₂ < 2 √(d - 1) / d` for `d ≥ 3`.

## References

* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their applications*]
  [HooryLinialWigderson2006]
* [N. Kahale, *Eigenvalues and expansion of regular graphs*][Kahale1995]
* [A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing Families I: Bipartite Ramanujan
  Graphs of All Degrees*][MarcusSpielmanSrivastava2015]
-/

public section

namespace Cslib.BipartiteRamanujan

open Finset Matrix Cslib.RotationMap Cslib.BipartiteRotationMap
open scoped BigOperators RealInnerProductSpace

/-! ### Section 1: Bipartite Simple-Graph Spectral Symmetry and Eigenmodes -/

section SimpleGraphModes

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The all-ones vector is an eigenvector of `G.adjMatrix ℝ` with eigenvalue `d` whenever `G` is
`d`-regular. -/
theorem adjMatrix_mulVec_const {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.adjMatrix ℝ *ᵥ (fun _ => (1 : ℝ)) = (d : ℝ) • (fun _ => 1) := by
  ext u
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul,
    mul_one, Finset.sum_boole]
  have hdeg : (Finset.univ.filter fun v : V => G.Adj u v).card = d := by
    rw [← hreg u, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
  rw [hdeg]

/-- Summing `G.adjMatrix ℝ *ᵥ f` over all vertices multiplies `∑ v, f v` by `d`. -/
theorem sum_adjMatrix_mulVec {d : ℕ} (hreg : G.IsRegularOfDegree d) (f : V → ℝ) :
    ∑ u : V, (G.adjMatrix ℝ *ᵥ f) u = (d : ℝ) * ∑ v : V, f v := by
  have hrow : ∀ v : V, (∑ u : V, if G.Adj v u then (1 : ℝ) else 0) = (d : ℝ) := fun v => by
    have h := congrFun (adjMatrix_mulVec_const G hreg) v
    simpa only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, mul_one,
      Pi.smul_apply, smul_eq_mul] using h
  calc ∑ u : V, (G.adjMatrix ℝ *ᵥ f) u
      = ∑ v : V, f v * ∑ u : V, (if G.Adj v u then (1 : ℝ) else 0) := by
        simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by simp only [G.adj_comm u v]; ring
    _ = (d : ℝ) * ∑ v : V, f v := by
        simp_rw [hrow, ← Finset.sum_mul]
        ring

/-- Bipartite spectral reflection: multiplying `f` by the bipartition sign `χ(v) = ±1` flips the
sign of `G.adjMatrix ℝ *ᵥ` pointwise. -/
theorem adjMatrix_mulVec_bipartitionSign_mul (c : G.Coloring Bool) (f : V → ℝ) (u : V) :
    (G.adjMatrix ℝ *ᵥ fun v => (if c v then (1 : ℝ) else -1) * f v) u =
      -(if c u then (1 : ℝ) else -1) * (G.adjMatrix ℝ *ᵥ f) u := by
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : G.Adj u v
  · have hne := c.valid huv
    cases hcu : c u <;> cases hcv : c v <;> simp_all
  · simp only [huv, ↓reduceIte, zero_mul, mul_zero]

/-- Multiplying `f` by the bipartition sign `χ(v) = ±1` negates the Rayleigh quadratic form
`f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)`. -/
theorem bipartitionSign_mul_dotProduct_adjMatrix_mulVec (c : G.Coloring Bool) (f : V → ℝ) :
    (fun v => (if c v then (1 : ℝ) else -1) * f v) ⬝ᵥ
        (G.adjMatrix ℝ *ᵥ fun v => (if c v then (1 : ℝ) else -1) * f v) =
      -(f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)) := by
  simp only [dotProduct]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [adjMatrix_mulVec_bipartitionSign_mul]
  cases c u <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring

/-- The subspace orthogonal to `{1, χ}` is invariant under `G.adjMatrix ℝ`: pairing `A *ᵥ f` with
the bipartition sign `χ` multiplies `∑ χ v * f v` by `-d`. -/
theorem sum_bipartitionSign_mul_adjMatrix_mulVec {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (c : G.Coloring Bool) (f : V → ℝ) :
    ∑ u : V, (if c u then (1 : ℝ) else -1) * (G.adjMatrix ℝ *ᵥ f) u =
      -(d : ℝ) * ∑ v : V, (if c v then (1 : ℝ) else -1) * f v := by
  have hterm : ∀ u : V,
      (if c u then (1 : ℝ) else -1) * (G.adjMatrix ℝ *ᵥ f) u =
        -((G.adjMatrix ℝ *ᵥ fun v => (if c v then (1 : ℝ) else -1) * f v) u) := fun u => by
    rw [adjMatrix_mulVec_bipartitionSign_mul]
    cases c u <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring
  simp_rw [hterm, Finset.sum_neg_distrib, sum_adjMatrix_mulVec G hreg]
  ring

/-- The bipartition sign vector `χ(v) = ±1` is an eigenvector of `G.adjMatrix ℝ` with eigenvalue
`-d`. -/
theorem adjMatrix_mulVec_bipartitionSign {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (c : G.Coloring Bool) :
    G.adjMatrix ℝ *ᵥ (fun v => if c v then (1 : ℝ) else -1) =
      (-(d : ℝ)) • (fun v => if c v then (1 : ℝ) else -1) := by
  ext u
  have h1 := adjMatrix_mulVec_bipartitionSign_mul G c (fun _ => 1) u
  have h2 := congrFun (adjMatrix_mulVec_const G hreg) u
  simp only [mul_one] at h1
  simp only [Pi.smul_apply, smul_eq_mul] at h2 ⊢
  rw [h1, h2]
  ring

end SimpleGraphModes

/-! ### Section 2: `BipartiteRotationMap` Spectral-Gap Interface (`λ₂ = σ₂`) -/

section BipartiteRotationGap

variable {L R D : Type*} [Fintype L] [Fintype R] [Fintype D]

private theorem expect_sum_eq_half_add (hLR : Fintype.card L = Fintype.card R)
    (hL : 0 < Fintype.card L) (h : L ⊕ R → ℝ) :
    𝔼 x : L ⊕ R, h x = (𝔼 u : L, h (.inl u) + 𝔼 v : R, h (.inr v)) / 2 := by
  have hRpos : (0 : ℝ) < Fintype.card R := by exact_mod_cast hLR ▸ hL
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_sum_type, Fintype.card_sum,
    Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hLR]
  push_cast
  field_simp
  ring

private theorem expect_mul_toRotationMap_walk [Nonempty D] (B : BipartiteRotationMap L R D)
    (hL : 0 < Fintype.card L) (f : L ⊕ R → ℝ) :
    𝔼 x : L ⊕ R, f x * B.toRotationMap.walk f x =
      𝔼 u : L, f (.inl u) * B.walkLeft (fun v => f (.inr v)) u := by
  let fL : L → ℝ := fun u => f (.inl u)
  let fR : R → ℝ := fun v => f (.inr v)
  have hf_elim : f = Sum.elim fL fR := funext fun x => by cases x <;> rfl
  rw [expect_sum_eq_half_add B.card_left_eq_card_right hL
    (fun x => f x * B.toRotationMap.walk f x)]
  have hL' : ∀ u : L, B.toRotationMap.walk f (.inl u) = B.walkLeft fR u := fun u => by
    conv_lhs => rw [hf_elim, B.toRotationMap_walk_sumElim fL fR]
    rfl
  have hR' : ∀ v : R, B.toRotationMap.walk f (.inr v) = B.walkRight fL v := fun v => by
    conv_lhs => rw [hf_elim, B.toRotationMap_walk_sumElim fL fR]
    rfl
  simp_rw [hL', hR']
  change (𝔼 u : L, fL u * B.walkLeft fR u + 𝔼 v : R, fR v * B.walkRight fL v) / 2 = _
  have hadj : 𝔼 v : R, fR v * B.walkRight fL v = 𝔼 u : L, fL u * B.walkLeft fR u := by
    rw [B.expect_mul_walkLeft fL fR]
    exact expect_congr rfl fun v _ => mul_comm _ _
  rw [hadj]
  ring

private theorem abs_expect_mul_walkLeft_le_avg_sq [Nonempty D] (B : BipartiteRotationMap L R D)
    {gL : L → ℝ} {gR : R → ℝ} (hgL : 𝔼 u : L, gL u = 0) (hgR : 𝔼 v : R, gR v = 0) :
    |𝔼 u : L, gL u * B.walkLeft gR u| ≤
      B.nontrivialSingularValue * ((𝔼 u : L, gL u ^ 2 + 𝔼 v : R, gR v ^ 2) / 2) := by
  have hcs : |𝔼 u : L, gL u * B.walkLeft gR u| ≤
      B.nontrivialSingularValue * √(𝔼 u : L, gL u ^ 2) * √(𝔼 v : R, gR v ^ 2) := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg
      (mul_nonneg B.nontrivialSingularValue_nonneg (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    calc (𝔼 u : L, gL u * B.walkLeft gR u) ^ 2
        ≤ B.nontrivialSingularValue ^ 2 * (𝔼 u : L, gL u ^ 2) * (𝔼 v : R, gR v ^ 2) :=
          B.expect_mul_walkLeft_sq_le hgL hgR
      _ = (B.nontrivialSingularValue * √(𝔼 u : L, gL u ^ 2) * √(𝔼 v : R, gR v ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
  have hamgm : √(𝔼 u : L, gL u ^ 2) * √(𝔼 v : R, gR v ^ 2) ≤
      (𝔼 u : L, gL u ^ 2 + 𝔼 v : R, gR v ^ 2) / 2 := by
    have hsq := sq_nonneg (√(𝔼 u : L, gL u ^ 2) - √(𝔼 v : R, gR v ^ 2))
    rw [sub_sq, Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)] at hsq
    linarith
  exact hcs.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hamgm B.nontrivialSingularValue_nonneg)

private theorem expect_mul_walk_le_nontrivialSingularValue_sum [Nonempty D]
    (B : BipartiteRotationMap L R D) (hL : 0 < Fintype.card L) {f : L ⊕ R → ℝ}
    (hf : 𝔼 x : L ⊕ R, f x = 0) :
    𝔼 x : L ⊕ R, f x * B.toRotationMap.walk f x ≤
      B.nontrivialSingularValue * 𝔼 x : L ⊕ R, f x ^ 2 := by
  have hLR := B.card_left_eq_card_right
  have : Nonempty L := Fintype.card_pos_iff.1 hL
  have : Nonempty R := Fintype.card_pos_iff.1 (hLR ▸ hL)
  let fL : L → ℝ := fun u => f (.inl u)
  let fR : R → ℝ := fun v => f (.inr v)
  have hf_half : 𝔼 u : L, fL u + 𝔼 v : R, fR v = 0 := by
    have h0 := expect_sum_eq_half_add hLR hL f
    rw [hf] at h0; linarith
  let a : ℝ := 𝔼 u : L, fL u
  have haR : 𝔼 v : R, fR v = -a := by linarith
  let gL : L → ℝ := fun u => fL u - a
  let gR : R → ℝ := fun v => fR v + a
  have hgL : 𝔼 u : L, gL u = 0 := Fintype.expect_balance fL
  have hgR : 𝔼 v : R, gR v = 0 := by
    change 𝔼 v : R, (fR v + a) = 0
    rw [expect_add_distrib, haR, Fintype.expect_const]
    ring
  have hfL_sq : 𝔼 u : L, fL u ^ 2 = 𝔼 u : L, gL u ^ 2 + a ^ 2 := by
    have hsub : 𝔼 u : L, gL u ^ 2 = 𝔼 u : L, fL u ^ 2 - a ^ 2 := Fintype.expect_sub_expect_sq fL
    linarith
  have hfR_sq : 𝔼 v : R, fR v ^ 2 = 𝔼 v : R, gR v ^ 2 + a ^ 2 := by
    have hsub : 𝔼 v : R, (fR v - 𝔼 w : R, fR w) ^ 2 = 𝔼 v : R, fR v ^ 2 - (𝔼 v : R, fR v) ^ 2 :=
      Fintype.expect_sub_expect_sq fR
    simp_rw [haR, sub_neg_eq_add, neg_sq] at hsub
    linarith
  have hf_sq : 𝔼 x : L ⊕ R, f x ^ 2 = (𝔼 u : L, gL u ^ 2 + 𝔼 v : R, gR v ^ 2) / 2 + a ^ 2 := by
    rw [expect_sum_eq_half_add hLR hL (fun x => f x ^ 2)]
    change (𝔼 u : L, fL u ^ 2 + 𝔼 v : R, fR v ^ 2) / 2 = _
    rw [hfL_sq, hfR_sq]; ring
  have hcenter : 𝔼 u : L, fL u * B.walkLeft fR u = 𝔼 u : L, gL u * B.walkLeft gR u - a ^ 2 := by
    have hfR_sub : fR = gR - fun _ => a := funext fun v => by
      simp only [Pi.sub_apply, gR]; ring
    have hw_sub : ∀ u : L, B.walkLeft fR u = B.walkLeft gR u - a := fun u => by
      rw [hfR_sub, map_sub, Pi.sub_apply, B.walkLeft_const]
    have hexp_w : 𝔼 u : L, B.walkLeft gR u = 0 := B.expect_walkLeft_eq_zero hgR
    calc 𝔼 u : L, fL u * B.walkLeft fR u
        = 𝔼 u : L, (gL u + a) * (B.walkLeft gR u - a) :=
          expect_congr rfl fun u _ => by rw [hw_sub]; dsimp only [gL]; ring
      _ = 𝔼 u : L, (gL u * B.walkLeft gR u - a * gL u + a * B.walkLeft gR u - a ^ 2) :=
          expect_congr rfl fun u _ => by ring
      _ = (𝔼 u : L, gL u * B.walkLeft gR u - a * 𝔼 u : L, gL u +
            a * 𝔼 u : L, B.walkLeft gR u) - 𝔼 u : L, a ^ 2 := by
          rw [expect_sub_distrib, expect_add_distrib, expect_sub_distrib,
            ← mul_expect, ← mul_expect]
      _ = 𝔼 u : L, gL u * B.walkLeft gR u - a ^ 2 := by
          rw [hgL, hexp_w, Fintype.expect_const]; ring
  have hmain := (le_abs_self _).trans (abs_expect_mul_walkLeft_le_avg_sq B hgL hgR)
  have ha2 : -a ^ 2 ≤ B.nontrivialSingularValue * a ^ 2 := by
    have hnn := mul_nonneg B.nontrivialSingularValue_nonneg (sq_nonneg a)
    linarith [sq_nonneg a]
  rw [expect_mul_toRotationMap_walk B hL f]
  change 𝔼 u : L, fL u * B.walkLeft fR u ≤ _
  rw [hcenter, hf_sq, mul_add]
  linarith

/-- On every regular bipartite multigraph, the second largest eigenvalue of `B.toRotationMap` is at
most its normalized nontrivial singular value: `λ₂(B.toRotationMap) ≤ σ₂(B)`. -/
theorem secondEigenvalue_toRotationMap_le_nontrivialSingularValue [Nonempty D]
    (B : BipartiteRotationMap L R D) :
    B.toRotationMap.secondEigenvalue ≤ B.nontrivialSingularValue := by
  rcases subsingleton_or_nontrivial (L ⊕ R) with hsub | hnt
  · rw [B.toRotationMap.secondEigenvalue_eq_zero_of_subsingleton]
    exact B.nontrivialSingularValue_nonneg
  have hLR : Fintype.card L = Fintype.card R := B.card_left_eq_card_right
  have hL : 0 < Fintype.card L := by
    by_contra hL0
    have hL_eq : Fintype.card L = 0 := by omega
    have : IsEmpty L := Fintype.card_eq_zero_iff.1 hL_eq
    have : IsEmpty R := Fintype.card_eq_zero_iff.1 (hLR ▸ hL_eq)
    obtain ⟨u | v⟩ := hnt.to_nonempty
    · exact IsEmpty.false u
    · exact IsEmpty.false v
  exact B.toRotationMap.secondEigenvalue_le_iff.2 fun _ hf =>
    expect_mul_walk_le_nontrivialSingularValue_sum B hL hf

private theorem secondEigenvalue_toRotationMap_nonneg [Nonempty D] [Nontrivial L]
    (B : BipartiteRotationMap L R D) :
    0 ≤ B.toRotationMap.secondEigenvalue := by
  classical
  have hLR := B.card_left_eq_card_right
  have hL : 0 < Fintype.card L := Fintype.card_pos
  obtain ⟨u₁, u₂, hu⟩ := exists_pair_ne L
  let gL : L → ℝ := Pi.single u₁ (1 : ℝ) - Pi.single u₂ (1 : ℝ)
  let f : L ⊕ R → ℝ := Sum.elim gL 0
  have hf0 : f ≠ 0 := fun h => by
    have h1 : f (.inl u₁) = 0 := congrFun h (.inl u₁)
    have h2 : f (.inl u₁) = 1 := by
      simp only [f, gL, Sum.elim_inl, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hu,
        sub_zero]
    exact one_ne_zero (h2.symm.trans h1)
  have hgL_exp : 𝔼 u : L, gL u = 0 := by
    simp [gL, expect_sub_distrib, Fintype.expect_eq_sum_div_card]
  have hf_exp : 𝔼 x : L ⊕ R, f x = 0 := by
    rw [expect_sum_eq_half_add hLR hL]
    change (𝔼 u : L, gL u + 𝔼 v : R, (0 : ℝ)) / 2 = 0
    rw [hgL_exp, expect_const_zero, add_zero, zero_div]
  have hf_walk : 𝔼 x : L ⊕ R, f x * B.toRotationMap.walk f x = 0 := by
    rw [expect_mul_toRotationMap_walk B hL f]
    have h0 : (fun v : R => f (.inr v)) = 0 := rfl
    have hw : B.walkLeft (fun v => f (.inr v)) = 0 := by rw [h0, map_zero]
    simp only [hw, Pi.zero_apply, mul_zero, expect_const_zero]
  have hbd := B.toRotationMap.expect_mul_walk_le_secondEigenvalue_mul hf_exp
  rw [hf_walk] at hbd
  exact nonneg_of_mul_nonneg_left hbd (Fintype.expect_sq_pos hf0)

private theorem expect_walkLeft_sq_le_of_mul_walk_le [Nonempty D]
    (B : BipartiteRotationMap L R D) (hL : 0 < Fintype.card L) {μ : ℝ} (hμ : 0 ≤ μ)
    (hbound : ∀ f : L ⊕ R → ℝ,
      (𝔼 u : L, f (.inl u) = 0) → (𝔼 v : R, f (.inr v) = 0) →
      𝔼 x : L ⊕ R, f x * B.toRotationMap.walk f x ≤ μ * 𝔼 x : L ⊕ R, f x ^ 2) :
    B.nontrivialSingularValue ≤ μ := by
  have hLR := B.card_left_eq_card_right
  refine (B.nontrivialSingularValue_le_iff hμ).2 fun g hg => ?_
  have hw_nn : 0 ≤ 𝔼 u : L, B.walkLeft g u ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  rcases hw_nn.eq_or_lt with hw0 | hw_pos
  · rw [← hw0]; exact mul_nonneg (sq_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _)
  have hg_ne : g ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hw_pos
    simp only [Pi.zero_apply, zero_pow two_ne_zero, expect_const_zero] at hw_pos
    exact lt_irrefl 0 hw_pos
  have hg_pos : 0 < 𝔼 v : R, g v ^ 2 := Fintype.expect_sq_pos hg_ne
  let t : ℝ := Real.sqrt ((𝔼 u : L, B.walkLeft g u ^ 2) / (𝔼 v : R, g v ^ 2))
  have ht_sq : t ^ 2 * 𝔼 v : R, g v ^ 2 = 𝔼 u : L, B.walkLeft g u ^ 2 := by
    dsimp only [t]
    rw [Real.sq_sqrt (div_nonneg hw_pos.le hg_pos.le), div_mul_cancel₀ _ hg_pos.ne']
  let f : L ⊕ R → ℝ := Sum.elim (B.walkLeft g) (t • g)
  have hfL : 𝔼 u : L, f (.inl u) = 0 := B.expect_walkLeft_eq_zero hg
  have hfR : 𝔼 v : R, f (.inr v) = 0 := by
    change 𝔼 v : R, t * g v = 0
    rw [← mul_expect, hg, mul_zero]
  have hf_sq : 𝔼 x : L ⊕ R, f x ^ 2 = 𝔼 u : L, B.walkLeft g u ^ 2 := by
    rw [expect_sum_eq_half_add hLR hL (fun x => f x ^ 2)]
    change (𝔼 u : L, B.walkLeft g u ^ 2 + 𝔼 v : R, (t * g v) ^ 2) / 2 = _
    have hsm : 𝔼 v : R, (t * g v) ^ 2 = t ^ 2 * 𝔼 v : R, g v ^ 2 := by
      simp_rw [mul_pow, ← mul_expect]
    rw [hsm, ht_sq]; ring
  have hf_walk : 𝔼 x : L ⊕ R, f x * B.toRotationMap.walk f x = t * 𝔼 u : L, B.walkLeft g u ^ 2 := by
    rw [expect_mul_toRotationMap_walk B hL f]
    have hL' : ∀ u : L, f (.inl u) = B.walkLeft g u := fun _ => rfl
    have hR' : (fun v : R => f (.inr v)) = t • g := rfl
    simp_rw [hL']
    rw [hR', map_smul, mul_expect]
    exact expect_congr rfl fun u _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hbd := hbound f hfL hfR
  rw [hf_walk, hf_sq] at hbd
  have ht_le : t ≤ μ := le_of_mul_le_mul_right hbd hw_pos
  have hsq_le := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht_le 2
  rw [Real.sq_sqrt (div_nonneg hw_pos.le hg_pos.le), div_le_iff₀ hg_pos] at hsq_le
  exact hsq_le

private theorem nontrivialSingularValue_le_secondEigenvalue_toRotationMap [Nonempty D]
    [Nontrivial L] (B : BipartiteRotationMap L R D) :
    B.nontrivialSingularValue ≤ B.toRotationMap.secondEigenvalue :=
  expect_walkLeft_sq_le_of_mul_walk_le B Fintype.card_pos
    (secondEigenvalue_toRotationMap_nonneg B)
    (fun f hfL hfR => B.toRotationMap.expect_mul_walk_le_secondEigenvalue_mul (by
      rw [expect_sum_eq_half_add B.card_left_eq_card_right Fintype.card_pos, hfL, hfR]; ring))

/-- On every nontrivial (`2 ≤ |L|`) regular bipartite multigraph, the second eigenvalue of
`B.toRotationMap` equals the normalized nontrivial singular value:
`λ₂(B.toRotationMap) = σ₂(B)`. -/
theorem secondEigenvalue_toRotationMap_eq_nontrivialSingularValue [Nonempty D] [Nontrivial L]
    (B : BipartiteRotationMap L R D) :
    B.toRotationMap.secondEigenvalue = B.nontrivialSingularValue :=
  le_antisymm (secondEigenvalue_toRotationMap_le_nontrivialSingularValue B)
    (nontrivialSingularValue_le_secondEigenvalue_toRotationMap B)

/-- A `|D|`-regular bipartite multigraph `B` satisfies the **Ramanujan spectral-gap bound**
(`IsRamanujan B`) if its normalized nontrivial singular value satisfies
`σ₂(B) ≤ 2 √(|D| - 1) / |D|`. -/
@[expose]
def IsRamanujan (B : BipartiteRotationMap L R D) : Prop :=
  B.nontrivialSingularValue ≤ 2 * Real.sqrt ((Fintype.card D : ℝ) - 1) / (Fintype.card D : ℝ)

/-- On nontrivial (`2 ≤ |L|`) regular bipartite multigraphs, `IsRamanujan B` is equivalent to
`λ₂(B.toRotationMap) ≤ 2 √(|D| - 1) / |D|`. -/
theorem isRamanujan_iff_secondEigenvalue_le [Nonempty D] [Nontrivial L]
    (B : BipartiteRotationMap L R D) :
    IsRamanujan B ↔
      B.toRotationMap.secondEigenvalue ≤
        2 * Real.sqrt ((Fintype.card D : ℝ) - 1) / (Fintype.card D : ℝ) := by
  rw [IsRamanujan, secondEigenvalue_toRotationMap_eq_nontrivialSingularValue]

/-- Every `IsRamanujan` bipartite multigraph satisfies
`λ₂(B.toRotationMap) ≤ 2 √(|D| - 1) / |D|` and hence spectral gap
`1 - λ₂(B.toRotationMap) ≥ 1 - 2 √(|D| - 1) / |D|`. -/
theorem secondEigenvalue_toRotationMap_le_of_isRamanujan [Nonempty D]
    {B : BipartiteRotationMap L R D} (hB : IsRamanujan B) :
    B.toRotationMap.secondEigenvalue ≤
      2 * Real.sqrt ((Fintype.card D : ℝ) - 1) / (Fintype.card D : ℝ) :=
  (secondEigenvalue_toRotationMap_le_nontrivialSingularValue B).trans hB

/-- Bipartite double cover of a regular multigraph `G` is Ramanujan iff
`λ(G) ≤ 2 √(|D| - 1) / |D|`. -/
theorem isRamanujan_doubleCover_iff {V : Type*} [Fintype V] [Nonempty D] (G : RotationMap V D) :
    IsRamanujan G.doubleCover ↔
      G.spectralExpansion ≤ 2 * Real.sqrt ((Fintype.card D : ℝ) - 1) / (Fintype.card D : ℝ) := by
  rw [IsRamanujan, nontrivialSingularValue_doubleCover]

private theorem nontrivialSingularValue_mul_card_le_of_isRamanujan [Nonempty D]
    {B : BipartiteRotationMap L R D} (hB : IsRamanujan B) :
    B.nontrivialSingularValue * Fintype.card D ≤
      2 * Real.sqrt ((Fintype.card D : ℝ) - 1) := by
  have hd : (0 : ℝ) < Fintype.card D := Nat.cast_pos.2 Fintype.card_pos
  have := mul_le_mul_of_nonneg_right hB hd.le
  rwa [div_mul_cancel₀ _ hd.ne'] at this

/-- Bipartite expander mixing lemma for `IsRamanujan B` (sharper complement form). -/
theorem abs_card_interedges_sub_le_of_isRamanujan [DecidableEq L] [DecidableEq R] [Nonempty D]
    {B : BipartiteRotationMap L R D} (hB : IsRamanujan B) (U : Finset L) (W : Finset R) :
    |(#(B.interedges U W) : ℝ) - Fintype.card D * #U * #W / Fintype.card L| ≤
      2 * Real.sqrt ((Fintype.card D : ℝ) - 1) * √((#U : ℝ) * #Uᶜ * #W * #Wᶜ) /
        Fintype.card L := by
  refine (B.abs_card_interedges_sub_le U W).trans ?_
  have hmul := nontrivialSingularValue_mul_card_le_of_isRamanujan hB
  gcongr

/-- Bipartite expander mixing lemma for `IsRamanujan B` (`√(|U| |W|)` form). -/
theorem abs_card_interedges_sub_le_mul_sqrt_of_isRamanujan [DecidableEq R] [Nonempty D]
    {B : BipartiteRotationMap L R D} (hB : IsRamanujan B) (U : Finset L) (W : Finset R) :
    |(#(B.interedges U W) : ℝ) - Fintype.card D * #U * #W / Fintype.card L| ≤
      2 * Real.sqrt ((Fintype.card D : ℝ) - 1) * √((#U : ℝ) * #W) := by
  refine (B.abs_card_interedges_sub_le_mul_sqrt U W).trans ?_
  have hmul := nontrivialSingularValue_mul_card_le_of_isRamanujan hB
  gcongr

/-- **Cheeger edge expansion for Ramanujan bipartite multigraphs:** at least
`(|D| - 2 √(|D| - 1)) |S| / 2` edges leave any vertex subset `S` of at most half the vertices. -/
theorem card_interedges_compl_ge_of_isRamanujan [DecidableEq L] [DecidableEq R] [Nonempty D]
    {B : BipartiteRotationMap L R D} (hB : IsRamanujan B) {S : Finset (L ⊕ R)}
    (hS : 2 * #S ≤ Fintype.card (L ⊕ R)) :
    ((Fintype.card D : ℝ) - 2 * Real.sqrt ((Fintype.card D : ℝ) - 1)) * #S / 2 ≤
      #(B.toRotationMap.interedges S Sᶜ) := by
  rcases isEmpty_or_nonempty (L ⊕ R) with hE | hNE
  · simp [Subsingleton.elim S ∅]
  have hn : (0 : ℝ) < Fintype.card (L ⊕ R) := Nat.cast_pos.2 Fintype.card_pos
  have hc : (Fintype.card (L ⊕ R) : ℝ) ≤ 2 * #Sᶜ := by
    have := Finset.card_compl_add_card S
    exact_mod_cast (show Fintype.card (L ⊕ R) ≤ 2 * #Sᶜ by omega)
  have hcheeg := B.toRotationMap.le_card_interedges_compl_of_expect_mul_walk_le
    (fun _ hf => B.toRotationMap.expect_mul_walk_le_secondEigenvalue_mul hf) S
  have hlam := secondEigenvalue_toRotationMap_le_of_isRamanujan hB
  have hd : (0 : ℝ) < Fintype.card D := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ((Fintype.card D : ℝ) - 2 * Real.sqrt ((Fintype.card D : ℝ) - 1)) ≤
      (1 - B.toRotationMap.secondEigenvalue) * Fintype.card D := by
    have hmul := mul_le_mul_of_nonneg_right (sub_le_sub_left hlam 1) hd.le
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hd.ne'] at hmul
    exact hmul
  have hgap_nn : 0 ≤ (Fintype.card D : ℝ) - 2 * Real.sqrt ((Fintype.card D : ℝ) - 1) := by
    have hd1 : (1 : ℝ) ≤ Fintype.card D := Nat.one_le_cast.2 Fintype.card_pos
    have h4d : 4 * ((Fintype.card D : ℝ) - 1) ≤ (Fintype.card D : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((Fintype.card D : ℝ) - 2)]
    have hsq : (2 * Real.sqrt ((Fintype.card D : ℝ) - 1)) ^ 2 ≤ (Fintype.card D : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      linarith
    nlinarith [Real.sqrt_nonneg ((Fintype.card D : ℝ) - 1)]
  have h1_nn : 0 ≤ (1 - B.toRotationMap.secondEigenvalue) * Fintype.card D := by linarith
  have hB_nn : 0 ≤ (1 - B.toRotationMap.secondEigenvalue) * Fintype.card D * #S :=
    mul_nonneg h1_nn (Nat.cast_nonneg _)
  calc ((Fintype.card D : ℝ) - 2 * Real.sqrt ((Fintype.card D : ℝ) - 1)) * #S / 2
      = ((Fintype.card D : ℝ) - 2 * Real.sqrt ((Fintype.card D : ℝ) - 1)) * #S *
          Fintype.card (L ⊕ R) / (2 * Fintype.card (L ⊕ R)) := by field_simp
    _ ≤ (1 - B.toRotationMap.secondEigenvalue) * Fintype.card D * #S *
          Fintype.card (L ⊕ R) / (2 * Fintype.card (L ⊕ R)) := by gcongr
    _ ≤ (1 - B.toRotationMap.secondEigenvalue) * Fintype.card D * #S *
          (2 * #Sᶜ) / (2 * Fintype.card (L ⊕ R)) := by gcongr
    _ = (1 - B.toRotationMap.secondEigenvalue) * Fintype.card D * #S * #Sᶜ /
          Fintype.card (L ⊕ R) := by ring
    _ ≤ #(B.toRotationMap.interedges S Sᶜ) := hcheeg

/-- **Kahale bipartite vertex expansion** [Kahale1995] from a singular-value bound `σ₂(B) ≤ lam`:
for any left subset `S` and its neighborhood `N(S) ⊆ R`,
`|S| |L| ≤ (lam² (|L| - |S|) + |S|) |N(S)|`. -/
theorem mul_card_neighbors_ge_of_nontrivialSingularValue_le [DecidableEq R]
    [Nonempty D] (B : BipartiteRotationMap L R D) {lam : ℝ}
    (hlam : B.nontrivialSingularValue ≤ lam) (S : Finset L) :
    (#S : ℝ) * Fintype.card L ≤
      (lam ^ 2 * ((Fintype.card L : ℝ) - #S) + #S) *
        #(Cslib.Bipartite.neighbors (fun u v => ∃ i, B.neighborRight u i = v) S) := by
  classical
  let T := Cslib.Bipartite.neighbors (fun u v => ∃ i, B.neighborRight u i = v) S
  have hS_le : (#S : ℝ) ≤ Fintype.card L := Nat.cast_le.2 (Finset.card_le_univ S)
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero]
    positivity
  have hSpos : (0 : ℝ) < #S := Nat.cast_pos.2 hSne.card_pos
  have hLpos : (0 : ℝ) < Fintype.card L := Nat.cast_pos.2 (Finset.card_pos.2
    ⟨hSne.choose, Finset.mem_univ _⟩)
  have hLR : Fintype.card L = Fintype.card R := B.card_left_eq_card_right
  have hTc : (#Tᶜ : ℝ) = Fintype.card L - #T := by
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, Finset.card_compl_add_card, hLR]
  have hSc : (#Sᶜ : ℝ) = Fintype.card L - #S := by
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, Finset.card_compl_add_card]
  rcases (Finset.card_le_univ T).eq_or_lt with hTfull | hTlt
  · have hTeq : (#T : ℝ) = Fintype.card L := by exact_mod_cast hTfull.trans hLR.symm
    rw [hTeq]
    nlinarith [mul_nonneg (sq_nonneg lam) (sub_nonneg.2 hS_le)]
  have hTc_pos : 0 < (#Tᶜ : ℝ) := by
    rw [hTc, show (Fintype.card L : ℝ) = Fintype.card R by exact_mod_cast hLR]
    linarith [show (#T : ℝ) < Fintype.card R by exact_mod_cast hTlt]
  have hedge : (#(B.interedges S T) : ℝ) = Fintype.card D * #S := by
    have hsub : B.interedges S T = S ×ˢ univ := by
      ext ⟨u, i⟩
      simp only [B.mem_interedges, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨And.left, fun hu => ⟨hu, Cslib.Bipartite.mem_neighbors.2 ⟨u, hu, i, rfl⟩⟩⟩
    rw [hsub, Finset.card_product, Finset.card_univ, Nat.cast_mul]; ring
  have hd_pos : (0 : ℝ) < Fintype.card D := Nat.cast_pos.2 Fintype.card_pos
  have h1 : Fintype.card D * #S * (#Tᶜ : ℝ) / Fintype.card L ≤
      lam * Fintype.card D * √((#S : ℝ) * #Sᶜ * #T * #Tᶜ) / Fintype.card L := by
    have hleft : (#(B.interedges S T) : ℝ) - Fintype.card D * #S * #T / Fintype.card L =
        Fintype.card D * #S * (#Tᶜ : ℝ) / Fintype.card L := by
      rw [hedge, hTc]; field_simp
    rw [← hleft]
    calc _ ≤ |(#(B.interedges S T) : ℝ) - Fintype.card D * #S * #T / Fintype.card L| :=
          le_abs_self _
      _ ≤ B.nontrivialSingularValue * Fintype.card D * √((#S : ℝ) * #Sᶜ * #T * #Tᶜ) /
            Fintype.card L := B.abs_card_interedges_sub_le S T
      _ ≤ _ := by gcongr
  have h2 : (#S : ℝ) * (#Tᶜ : ℝ) ≤ lam * √((#S : ℝ) * #Sᶜ * #T * #Tᶜ) := by
    have hmul := mul_le_mul_of_nonneg_right h1 hLpos.le
    rw [div_mul_cancel₀ _ hLpos.ne', div_mul_cancel₀ _ hLpos.ne'] at hmul
    nlinarith
  have hsq := pow_le_pow_left₀ (mul_nonneg hSpos.le hTc_pos.le) h2 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hcancel : (#S : ℝ) * #Tᶜ ≤ lam ^ 2 * #Sᶜ * #T := by nlinarith [mul_pos hSpos hTc_pos]
  rw [hTc, hSc] at hcancel
  nlinarith

/-- **Kahale bipartite vertex expansion for Ramanujan multigraphs:**
`|D|² |S| |L| ≤ (4 (|D| - 1) (|L| - |S|) + |D|² |S|) |N(S)|`. -/
theorem mul_card_neighbors_ge_of_isRamanujan [DecidableEq R] [Nonempty D]
    {B : BipartiteRotationMap L R D} (hB : IsRamanujan B) (S : Finset L) :
    (Fintype.card D : ℝ) ^ 2 * #S * Fintype.card L ≤
      (4 * ((Fintype.card D : ℝ) - 1) * ((Fintype.card L : ℝ) - #S) +
        (Fintype.card D : ℝ) ^ 2 * #S) *
        #(Cslib.Bipartite.neighbors (fun u v => ∃ i, B.neighborRight u i = v) S) := by
  have hd : (0 : ℝ) < Fintype.card D := Nat.cast_pos.2 Fintype.card_pos
  have hd1 : (0 : ℝ) ≤ (Fintype.card D : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Fintype.card D := Nat.one_le_cast.2 Fintype.card_pos
    linarith
  have hbase := mul_card_neighbors_ge_of_nontrivialSingularValue_le B hB S
  have hmul := mul_le_mul_of_nonneg_left hbase (sq_nonneg (Fintype.card D : ℝ))
  have hlam_sq :
      (2 * Real.sqrt ((Fintype.card D : ℝ) - 1) / (Fintype.card D : ℝ)) ^ 2 *
          (Fintype.card D : ℝ) ^ 2 =
        4 * ((Fintype.card D : ℝ) - 1) := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hd.ne'), mul_pow, Real.sq_sqrt hd1]
    ring
  nlinarith [show (Fintype.card D : ℝ) ^ 2 *
      ((2 * Real.sqrt ((Fintype.card D : ℝ) - 1) / (Fintype.card D : ℝ)) ^ 2 *
        ((Fintype.card L : ℝ) - #S) + #S) =
      4 * ((Fintype.card D : ℝ) - 1) * ((Fintype.card L : ℝ) - #S) +
        (Fintype.card D : ℝ) ^ 2 * #S by linear_combination ((Fintype.card L : ℝ) - #S) * hlam_sq]

end BipartiteRotationGap

/-! ### Section 3: `SimpleGraph` ↔ `BipartiteRotationMap` Bridge and Spectral Equivalences -/

section SimpleGraphBridge

variable {V : Type*} [Fintype V]

private noncomputable def neighborEquiv (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (u : V) : Fin d ≃ G.neighborFinset u :=
  (Finset.equivFinOfCardEq (by rw [G.card_neighborFinset_eq_degree, hreg u])).symm

/-- Build the `Fin d`-regular `BipartiteRotationMap` between color classes `{v // c v = true}` and
`{v // c v = false}` of a `d`-regular bipartite simple graph `(G, c)`. -/
noncomputable def bipartiteRotationOfColoring (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (c : G.Coloring Bool) :
    BipartiteRotationMap {v : V // c v = true} {v : V // c v = false} (Fin d) :=
  let e := neighborEquiv G hreg
  let key (x y : V) (hx : x = y) (z : V) (hz : z ∈ G.neighborFinset x) :
      (e x).symm ⟨z, hz⟩ = (e y).symm ⟨z, hx ▸ hz⟩ := by
    subst hx; rfl
  { toRight :=
      { toFun := fun ⟨u, i⟩ =>
          let w := (e u.val i).val
          have hadj : G.Adj u.val w := (G.mem_neighborFinset u.val w).1 (e u.val i).property
          have hcw : c w = false :=
            Bool.eq_false_iff.2 fun hw => c.valid hadj (u.property.trans hw.symm)
          have hu_mem : u.val ∈ G.neighborFinset w :=
            (G.mem_neighborFinset w u.val).2 ((G.adj_comm u.val w).1 hadj)
          (⟨w, hcw⟩, (e w).symm ⟨u.val, hu_mem⟩)
        invFun := fun ⟨v, j⟩ =>
          let u := (e v.val j).val
          have hadj : G.Adj v.val u := (G.mem_neighborFinset v.val u).1 (e v.val j).property
          have hcu : c u = true := by
            have hne := c.valid hadj
            rw [v.property] at hne
            cases hu : c u with
            | false => rw [hu] at hne; exact absurd rfl hne
            | true => rfl
          have hv_mem : v.val ∈ G.neighborFinset u :=
            (G.mem_neighborFinset u v.val).2 ((G.adj_comm v.val u).1 hadj)
          (⟨u, hcu⟩, (e u).symm ⟨v.val, hv_mem⟩)
        left_inv := fun ⟨u, i⟩ => by
          dsimp only
          have hu' := congrArg (Subtype.val : G.neighborFinset (e u.val i).val → V)
            ((e (e u.val i).val).apply_symm_apply
              ⟨u.val, (G.mem_neighborFinset _ _).2 ((G.adj_comm u.val _).1
                ((G.mem_neighborFinset u.val _).1 (e u.val i).property))⟩)
          dsimp only at hu'
          refine Prod.ext (Subtype.ext hu') ?_
          rw [key _ u.val hu']
          exact (e u.val).symm_apply_apply i
        right_inv := fun ⟨v, j⟩ => by
          dsimp only
          have hv' := congrArg (Subtype.val : G.neighborFinset (e v.val j).val → V)
            ((e (e v.val j).val).apply_symm_apply
              ⟨v.val, (G.mem_neighborFinset _ _).2 ((G.adj_comm v.val _).1
                ((G.mem_neighborFinset v.val _).1 (e v.val j).property))⟩)
          dsimp only at hv'
          refine Prod.ext (Subtype.ext hv') ?_
          rw [key _ v.val hv']
          exact (e v.val).symm_apply_apply j } }

private theorem bipartiteRotationOfColoring_neighborRight_val (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (c : G.Coloring Bool)
    (u : {v : V // c v = true}) (i : Fin d) :
    ((bipartiteRotationOfColoring G hreg c).neighborRight u i).val =
      (neighborEquiv G hreg u.val i).val :=
  rfl

private theorem bipartiteRotationOfColoring_neighborLeft_val (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (c : G.Coloring Bool)
    (v : {v : V // c v = false}) (j : Fin d) :
    ((bipartiteRotationOfColoring G hreg c).neighborLeft v j).val =
      (neighborEquiv G hreg v.val j).val :=
  rfl

/-- The symmetric rotation map underlying `bipartiteRotationOfColoring G hreg c` is simple (has no
self-loops or parallel edges). -/
theorem toRotationMap_isSimple_bipartiteRotationOfColoring (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (c : G.Coloring Bool) :
    (bipartiteRotationOfColoring G hreg c).toRotationMap.IsSimple := by
  refine ⟨fun x i => ?_, fun x i j h => ?_⟩
  · rcases x with u | v <;> simp [RotationMap.neighbor, BipartiteRotationMap.toRotationMap]
  · rcases x with u | v
    · simp only [RotationMap.neighbor, BipartiteRotationMap.toRotationMap, Sum.inr.injEq] at h
      have hval : (neighborEquiv G hreg u.val i).val = (neighborEquiv G hreg u.val j).val := by
        change ((bipartiteRotationOfColoring G hreg c).neighborRight u i).val =
          ((bipartiteRotationOfColoring G hreg c).neighborRight u j).val
        exact congrArg (fun z : {v : V // c v = false} => z.val) h
      exact (neighborEquiv G hreg u.val).injective (Subtype.ext hval)
    · simp only [RotationMap.neighbor, BipartiteRotationMap.toRotationMap, Sum.inl.injEq] at h
      have hval : (neighborEquiv G hreg v.val i).val = (neighborEquiv G hreg v.val j).val := by
        change ((bipartiteRotationOfColoring G hreg c).neighborLeft v i).val =
          ((bipartiteRotationOfColoring G hreg c).neighborLeft v j).val
        exact congrArg (fun z : {v : V // c v = true} => z.val) h
      exact (neighborEquiv G hreg v.val).injective (Subtype.ext hval)

/-- Every `d`-regular (`1 ≤ d`) bipartite simple graph has equal-sized color classes. -/
theorem card_color_eq_of_isRegularOfDegree (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) (c : G.Coloring Bool) :
    Fintype.card {v : V // c v = true} = Fintype.card {v : V // c v = false} :=
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  (bipartiteRotationOfColoring G hreg c).card_left_eq_card_right

/-- Vertex equivalence partitioning `V` into the two color classes of `c`. -/
@[expose]
def coloringEquiv {G : SimpleGraph V} (c : G.Coloring Bool) :
    V ≃ {v : V // c v = true} ⊕ {v : V // c v = false} where
  toFun v := if h : c v = true then .inl ⟨v, h⟩ else .inr ⟨v, Bool.eq_false_iff.2 h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv v := by by_cases h : c v = true <;> simp [h]
  right_inv x := by rcases x with ⟨v, hv⟩ | ⟨v, hv⟩ <;> simp [hv]

/-- `G` is graph-isomorphic to `(bipartiteRotationOfColoring G hreg c).toRotationMap.toSimpleGraph`.
-/
@[expose]
def bipartiteRotationOfColoringIso (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (c : G.Coloring Bool) :
    G ≃g (bipartiteRotationOfColoring G hreg c).toRotationMap.toSimpleGraph where
  toEquiv := coloringEquiv c
  map_rel_iff' {u v} := by
    let B := bipartiteRotationOfColoring G hreg c
    change B.toRotationMap.toSimpleGraph.Adj (coloringEquiv c u) (coloringEquiv c v) ↔ G.Adj u v
    constructor
    · rintro ⟨_, i, hi⟩
      by_cases hu : c u = true <;> by_cases hv : c v = true
      · simp only [coloringEquiv, Equiv.coe_fn_mk, hu, hv, ↓reduceDIte,
          RotationMap.neighbor, BipartiteRotationMap.toRotationMap, reduceCtorEq] at hi
      · simp only [coloringEquiv, Equiv.coe_fn_mk, hu, hv, Bool.false_eq_true, ↓reduceDIte,
          RotationMap.neighbor, BipartiteRotationMap.toRotationMap, Sum.inr.injEq] at hi
        have hval : (B.neighborRight ⟨u, hu⟩ i).val = v :=
          congrArg (fun x : {w : V // c w = false} => x.val) hi
        rw [bipartiteRotationOfColoring_neighborRight_val] at hval
        rw [← hval]
        exact (G.mem_neighborFinset u _).1 (neighborEquiv G hreg u i).property
      · simp only [coloringEquiv, Equiv.coe_fn_mk, hu, hv, Bool.false_eq_true, ↓reduceDIte,
          RotationMap.neighbor, BipartiteRotationMap.toRotationMap, Sum.inl.injEq] at hi
        have hval : (B.neighborLeft ⟨u, Bool.eq_false_iff.2 hu⟩ i).val = v :=
          congrArg (fun x : {w : V // c w = true} => x.val) hi
        rw [bipartiteRotationOfColoring_neighborLeft_val] at hval
        rw [← hval]
        exact (G.mem_neighborFinset u _).1 (neighborEquiv G hreg u i).property
      · simp only [coloringEquiv, Equiv.coe_fn_mk, hu, hv, Bool.false_eq_true, ↓reduceDIte,
          RotationMap.neighbor, BipartiteRotationMap.toRotationMap, reduceCtorEq] at hi
    · intro huv
      refine ⟨fun h => G.ne_of_adj huv ((coloringEquiv c).injective h), ?_⟩
      let i := (neighborEquiv G hreg u).symm ⟨v, (G.mem_neighborFinset u v).2 huv⟩
      refine ⟨i, ?_⟩
      have happly : (neighborEquiv G hreg u i).val = v :=
        congrArg (Subtype.val : G.neighborFinset u → V)
          ((neighborEquiv G hreg u).apply_symm_apply _)
      by_cases hu : c u = true
      · have hcv : c v = false :=
          Bool.eq_false_iff.2 fun hv => c.valid huv (hu.trans hv.symm)
        have hv : ¬ c v = true := by simp [hcv]
        simp only [coloringEquiv, Equiv.coe_fn_mk, hu, hv, Bool.false_eq_true, ↓reduceDIte,
          RotationMap.neighbor, BipartiteRotationMap.toRotationMap, Sum.inr.injEq]
        refine Subtype.ext ?_
        change (B.neighborRight ⟨u, hu⟩ i).val = v
        rwa [bipartiteRotationOfColoring_neighborRight_val]
      · have hcu : c u = false := Bool.eq_false_iff.2 hu
        have hv : c v = true := by
          have hne := c.valid huv
          rw [hcu] at hne
          cases h : c v with
          | false => rw [h] at hne; exact absurd rfl hne
          | true => rfl
        simp only [coloringEquiv, Equiv.coe_fn_mk, hu, hv, Bool.false_eq_true, ↓reduceDIte,
          RotationMap.neighbor, BipartiteRotationMap.toRotationMap, Sum.inl.injEq]
        refine Subtype.ext ?_
        change (B.neighborLeft ⟨u, hcu⟩ i).val = v
        rwa [bipartiteRotationOfColoring_neighborLeft_val]

private theorem adjMatrix_mulVec_coloringEquiv [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (c : G.Coloring Bool)
    (f : V → ℝ) (u : V) :
    (G.adjMatrix ℝ *ᵥ f) u =
      ((bipartiteRotationOfColoring G hreg c).toRotationMap.toSimpleGraph.adjMatrix ℝ *ᵥ
        (f ∘ (coloringEquiv c).symm)) (coloringEquiv c u) := by
  let iso := bipartiteRotationOfColoringIso G hreg c
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Function.comp_apply]
  refine Fintype.sum_equiv iso.toEquiv
    (fun v => (if G.Adj u v then (1 : ℝ) else 0) * f v)
    (fun y => (if (bipartiteRotationOfColoring G hreg c).toRotationMap.toSimpleGraph.Adj (iso u) y
      then (1 : ℝ) else 0) * f (iso.symm y))
    fun v => ?_
  simp only [RelIso.coe_fn_toEquiv, RelIso.symm_apply_apply]
  rw [if_congr iso.map_rel_iff.symm rfl rfl]

private theorem dotProduct_adjMatrix_bipartiteRotation (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) (c : G.Coloring Bool) (f : V → ℝ) :
    f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) =
      (d : ℝ) * (Fintype.card V : ℝ) *
        𝔼 x : {v : V // c v = true} ⊕ {v : V // c v = false},
          (f ∘ (coloringEquiv c).symm) x *
            (bipartiteRotationOfColoring G hreg c).toRotationMap.walk
              (f ∘ (coloringEquiv c).symm) x := by
  classical
  let B := bipartiteRotationOfColoring G hreg c
  let e := coloringEquiv c
  have hS := toRotationMap_isSimple_bipartiteRotationOfColoring G hreg c
  have hwalk := hS.walk_eq_smul_adjMatrix_mulVec (f ∘ e.symm)
  have hcardD : Fintype.card (Fin d) = d := Fintype.card_fin d
  have hcardV : Fintype.card ({v : V // c v = true} ⊕ {v : V // c v = false}) = Fintype.card V :=
    (Fintype.card_congr e).symm
  have hdot : f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) =
      (f ∘ e.symm) ⬝ᵥ (B.toRotationMap.toSimpleGraph.adjMatrix ℝ *ᵥ (f ∘ e.symm)) := by
    unfold dotProduct
    refine Fintype.sum_equiv e
      (fun u => f u * (G.adjMatrix ℝ *ᵥ f) u)
      (fun x => (f ∘ e.symm) x * (B.toRotationMap.toSimpleGraph.adjMatrix ℝ *ᵥ (f ∘ e.symm)) x)
      fun u => ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [adjMatrix_mulVec_coloringEquiv G hreg c f u]
  rw [hdot, Fintype.expect_eq_sum_div_card, hcardV, hwalk]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hVpos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hV0
    simp only [Finset.univ_eq_empty, dotProduct, Finset.sum_empty, hV0, Nat.cast_zero,
      mul_zero, zero_mul]
  have hVne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hVpos.ne'
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, hcardD]
  have hsum :
      (∑ x, (f ∘ e.symm) x * ((d : ℝ)⁻¹ *
        (B.toRotationMap.toSimpleGraph.adjMatrix ℝ *ᵥ (f ∘ e.symm)) x)) =
      (d : ℝ)⁻¹ * ∑ x, (f ∘ e.symm) x *
        (B.toRotationMap.toSimpleGraph.adjMatrix ℝ *ᵥ (f ∘ e.symm)) x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]
  field_simp

private theorem dotProduct_self_eq_card_mul_expect_coloringEquiv (G : SimpleGraph V)
    (c : G.Coloring Bool) (f : V → ℝ) :
    f ⬝ᵥ f = (Fintype.card V : ℝ) *
      𝔼 x : {v : V // c v = true} ⊕ {v : V // c v = false},
        (f ∘ (coloringEquiv c).symm) x ^ 2 := by
  let e := coloringEquiv c
  have hsum : f ⬝ᵥ f = ∑ x, (f ∘ e.symm) x ^ 2 := by
    unfold dotProduct
    exact Fintype.sum_equiv e (fun v => f v * f v) (fun x => (f ∘ e.symm) x ^ 2) fun v => by
      simp [sq]
  rw [hsum, ← Fintype.card_mul_expect (fun x => (f ∘ e.symm) x ^ 2), ← Fintype.card_congr e]

private theorem dotProduct_adjMatrix_le_of_nontrivialSingularValue_le (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    (c : G.Coloring Bool) {μ : ℝ}
    (hB : (bipartiteRotationOfColoring G hreg c).nontrivialSingularValue ≤ μ)
    {f : V → ℝ} (hf1 : ∑ v : V, f v = 0)
    (hf2 : ∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0) :
    |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ (d : ℝ) * μ * (f ⬝ᵥ f) := by
  let B := bipartiteRotationOfColoring G hreg c
  let e := coloringEquiv c
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hL_eq : Fintype.card {v : V // c v = true} = Fintype.card {v : V // c v = false} :=
    B.card_left_eq_card_right
  have hV_eq : 2 * Fintype.card {v : V // c v = true} = Fintype.card V := by
    have h1 := Fintype.card_congr e
    rw [Fintype.card_sum, ← hL_eq, ← two_mul] at h1
    exact h1.symm
  rcases (Fintype.card V).eq_zero_or_pos with hV0 | hVpos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hV0
    simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty, abs_zero, mul_zero, le_refl]
  have hLpos : 0 < Fintype.card {v : V // c v = true} := by omega
  let f' := f ∘ e.symm
  let fL : {v : V // c v = true} → ℝ := fun u => f' (.inl u)
  let fR : {v : V // c v = false} → ℝ := fun v => f' (.inr v)
  have hsum_add : (∑ u, fL u) + (∑ v, fR v) = 0 := by
    rw [← Fintype.sum_sum_type (f := f')]
    exact (Fintype.sum_equiv e.symm f' f fun _ => rfl).trans hf1
  have hsum_sub : (∑ u, fL u) - (∑ v, fR v) = 0 := by
    have hsplit : (∑ u, fL u) - (∑ v, fR v) =
        ∑ x, (Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1)) x * f' x := by
      rw [Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      simp [fL, fR]
    rw [hsplit]
    refine (Fintype.sum_equiv e.symm
      (fun x => Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) x * f' x)
      (fun v => (if c v then (1 : ℝ) else -1) * f v) fun x => ?_).trans hf2
    rcases x with ⟨u, hu⟩ | ⟨v, hv⟩
    · simp [e, coloringEquiv, f', hu]
    · simp [e, coloringEquiv, f', hv]
  have hfL : 𝔼 u, fL u = 0 := by
    rw [Fintype.expect_eq_sum_div_card, show ∑ u, fL u = 0 by linarith, zero_div]
  have hfR : 𝔼 v, fR v = 0 := by
    rw [Fintype.expect_eq_sum_div_card, show ∑ v, fR v = 0 by linarith, zero_div]
  have habs : |𝔼 u, fL u * B.walkLeft fR u| ≤ μ * 𝔼 x, f' x ^ 2 := by
    rw [expect_sum_eq_half_add hL_eq hLpos (fun x => f' x ^ 2)]
    exact (abs_expect_mul_walkLeft_le_avg_sq B hfL hfR).trans (by
      exact mul_le_mul_of_nonneg_right hB (by positivity))
  have hdot_sq := dotProduct_self_eq_card_mul_expect_coloringEquiv G c f
  rw [dotProduct_adjMatrix_bipartiteRotation G hd hreg c f,
    expect_mul_toRotationMap_walk B hLpos f', abs_mul, abs_of_nonneg (by positivity)]
  calc (d : ℝ) * (Fintype.card V : ℝ) * |𝔼 u, fL u * B.walkLeft fR u|
      ≤ (d : ℝ) * (Fintype.card V : ℝ) * (μ * 𝔼 x, f' x ^ 2) := by gcongr
    _ = (d : ℝ) * μ * (f ⬝ᵥ f) := by rw [hdot_sq]; ring

private theorem nontrivialSingularValue_le_of_dotProduct_adjMatrix_le (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    (c : G.Coloring Bool) {μ : ℝ} (hμ : 0 ≤ μ)
    (hquad : ∀ f : V → ℝ, (∑ v : V, f v = 0) →
      (∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0) →
      |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ (d : ℝ) * μ * (f ⬝ᵥ f)) :
    (bipartiteRotationOfColoring G hreg c).nontrivialSingularValue ≤ μ := by
  let B := bipartiteRotationOfColoring G hreg c
  let e := coloringEquiv c
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hL_eq := B.card_left_eq_card_right
  rcases (Fintype.card {v : V // c v = true}).eq_zero_or_pos with hL0 | hLpos
  · refine (B.nontrivialSingularValue_le_iff hμ).2 fun g _ => ?_
    have : IsEmpty {v : V // c v = true} := Fintype.card_eq_zero_iff.1 hL0
    simp only [univ_eq_empty, expect_empty]
    positivity
  have hVpos : 0 < Fintype.card V := by
    have h1 := Fintype.card_congr e; rw [Fintype.card_sum] at h1; omega
  refine expect_walkLeft_sq_le_of_mul_walk_le B hLpos hμ fun f' hfL hfR => ?_
  let f : V → ℝ := f' ∘ e
  have hsumL : ∑ u, f' (.inl u) = 0 := by
    rw [Fintype.expect_eq_sum_div_card] at hfL
    exact (div_eq_zero_iff.1 hfL).resolve_right (Nat.cast_ne_zero.2 hLpos.ne')
  have hsumR : ∑ v, f' (.inr v) = 0 := by
    rw [Fintype.expect_eq_sum_div_card] at hfR
    exact (div_eq_zero_iff.1 hfR).resolve_right (Nat.cast_ne_zero.2 (hL_eq ▸ hLpos).ne')
  have hf1 : ∑ v : V, f v = 0 := by
    rw [Fintype.sum_equiv e f f' fun _ => rfl, Fintype.sum_sum_type, hsumL, hsumR, add_zero]
  have hf2 : ∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0 := by
    rw [← Fintype.sum_equiv e.symm
      (fun x => Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) x * f' x)
      (fun v => (if c v then (1 : ℝ) else -1) * f v) fun x => by
        rcases x with ⟨u, hu⟩ | ⟨v, hv⟩
        · simp [e, coloringEquiv, f, hu]
        · simp [e, coloringEquiv, f, hv]]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul, Finset.sum_neg_distrib,
      hsumL, hsumR, neg_zero, add_zero]
  have hf_comp : f ∘ e.symm = f' := funext fun x => by simp [f]
  have hbd := (le_abs_self _).trans (hquad f hf1 hf2)
  rw [dotProduct_adjMatrix_bipartiteRotation G hd hreg c f,
    dotProduct_self_eq_card_mul_expect_coloringEquiv G c f, hf_comp] at hbd
  have hfac : 0 < (d : ℝ) * (Fintype.card V : ℝ) := mul_pos hd_pos (Nat.cast_pos.2 hVpos)
  nlinarith

/-- The nontrivial singular value of `bipartiteRotationOfColoring G hreg c` is at most `μ ≥ 0`
iff `|f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ d * μ * (f ⬝ᵥ f)` on `{1, χ}⊥`. -/
theorem nontrivialSingularValue_bipartiteRotationOfColoring_le_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    (c : G.Coloring Bool) {μ : ℝ} (hμ : 0 ≤ μ) :
    (bipartiteRotationOfColoring G hreg c).nontrivialSingularValue ≤ μ ↔
      ∀ f : V → ℝ,
        (∑ v : V, f v = 0) →
        (∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0) →
        |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ (d : ℝ) * μ * (f ⬝ᵥ f) :=
  ⟨dotProduct_adjMatrix_le_of_nontrivialSingularValue_le G hd hreg c,
   nontrivialSingularValue_le_of_dotProduct_adjMatrix_le G hd hreg c hμ⟩

private theorem dotProduct_adjMatrix_mulVec_comm (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V → ℝ) : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, SimpleGraph.adjMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
    rw [if_congr (G.adj_comm u v) rfl rfl]; ring

/-- One-sided Rayleigh bound on all mean-zero vectors (`∑ v, f v = 0`) for any `d`-regular (`1 ≤ d`)
bipartite Ramanujan simple graph. -/
theorem rayleigh_le_of_isRamanujanBipartite (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : 1 ≤ d) (hR : Cslib.Ramanujan.IsRamanujanBipartite G d) {f : V → ℝ}
    (hf : ∑ v : V, f v = 0) :
    f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) ≤ 2 * Real.sqrt ((d : ℝ) - 1) * (f ⬝ᵥ f) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, le_refl]
  obtain ⟨hreg, c, hquad⟩ := hR
  let χ : V → ℝ := fun v => if c v then (1 : ℝ) else -1
  have hχ_sq : χ ⬝ᵥ χ = (Fintype.card V : ℝ) := by
    unfold dotProduct χ
    have h1 : ∀ v : V, (if c v then (1 : ℝ) else -1) * (if c v then (1 : ℝ) else -1) = 1 :=
      fun v => by cases c v <;> norm_num
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hχ_pos : 0 < χ ⬝ᵥ χ := by rw [hχ_sq]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hχ_sum : ∑ v : V, χ v = 0 := by
    rw [← Fintype.sum_equiv (coloringEquiv c).symm (Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1)) χ
      fun x => by
        rcases x with ⟨u, hu⟩ | ⟨v, hv⟩
        · simp [coloringEquiv, χ, hu]
        · simp [coloringEquiv, χ, hv]]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, mul_neg, card_color_eq_of_isRegularOfDegree G hd hreg c, add_neg_cancel]
  have hχ_eig : G.adjMatrix ℝ *ᵥ χ = (-(d : ℝ)) • χ := adjMatrix_mulVec_bipartitionSign G hreg c
  set α : ℝ := (χ ⬝ᵥ f) / (χ ⬝ᵥ χ)
  let g : V → ℝ := f - α • χ
  have hg1 : ∑ v : V, g v = 0 := by
    simp only [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hf, hχ_sum, mul_zero, sub_zero]
  have hg2 : ∑ v : V, χ v * g v = 0 := by
    change χ ⬝ᵥ g = 0
    dsimp only [g]; rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    dsimp only [α]; field_simp [hχ_pos.ne']; ring
  have hg2_dot : χ ⬝ᵥ g = 0 := hg2
  have hfg_norm : f ⬝ᵥ f = g ⬝ᵥ g + α ^ 2 * (χ ⬝ᵥ χ) := by
    conv_lhs => rw [show f = g + α • χ from (sub_add_cancel f (α • χ)).symm]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm g χ, hg2_dot]
    ring
  have hfg_qf : f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) =
      g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) - (d : ℝ) * α ^ 2 * (χ ⬝ᵥ χ) := by
    conv_lhs => rw [show f = g + α • χ from (sub_add_cancel f (α • χ)).symm]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hχ_eig, add_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      smul_dotProduct, smul_dotProduct, dotProduct_adjMatrix_mulVec_comm G χ g, hχ_eig,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm g χ, hg2_dot]
    ring
  have hqg := (le_abs_self _).trans (hquad g hg1 hg2)
  have hgg_le : g ⬝ᵥ g ≤ f ⬝ᵥ f := by nlinarith [sq_nonneg α, hχ_pos]
  nlinarith [Real.sqrt_nonneg ((d : ℝ) - 1), sq_nonneg α, hχ_pos]

private theorem abs_dotProduct_adjMatrix_le_of_forall_rayleigh_le (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.Coloring Bool) {B : ℝ}
    (hbound : ∀ f : V → ℝ, (∑ v : V, f v = 0) → f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) ≤ B * (f ⬝ᵥ f))
    {f : V → ℝ} (hf1 : ∑ v : V, f v = 0)
    (hf2 : ∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0) :
    |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ B * (f ⬝ᵥ f) := by
  refine abs_le.2 ⟨?_, hbound f hf1⟩
  let g : V → ℝ := fun v => (if c v then (1 : ℝ) else -1) * f v
  have hgn : g ⬝ᵥ g = f ⬝ᵥ f := by
    simp only [dotProduct, g]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases c v <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring
  have hneg := hbound g hf2
  rw [bipartitionSign_mul_dotProduct_adjMatrix_mulVec G c f, hgn] at hneg
  linarith

/-- Every `2`-coloring `c` of a `d`-regular (`1 ≤ d`) bipartite Ramanujan simple graph satisfies
the two-vector orthogonal Rayleigh bound `|f ⬝ᵥ (A *ᵥ f)| ≤ 2 √(d - 1) (f ⬝ᵥ f)` on
`{1, χ_c}⊥` (independent of which coloring witnessed `IsRamanujanBipartite`). -/
theorem abs_dotProduct_adjMatrix_le_of_isRamanujanBipartite (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hR : Cslib.Ramanujan.IsRamanujanBipartite G d) (c : G.Coloring Bool) {f : V → ℝ}
    (hf1 : ∑ v : V, f v = 0)
    (hf2 : ∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0) :
    |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ 2 * Real.sqrt ((d : ℝ) - 1) * (f ⬝ᵥ f) :=
  abs_dotProduct_adjMatrix_le_of_forall_rayleigh_le G c
    (fun _ hf => rayleigh_le_of_isRamanujanBipartite G hd hR hf) hf1 hf2

/-- **Characterization of bipartite Ramanujan graphs by mean-zero Rayleigh quotient:** a
`d`-regular (`1 ≤ d`) simple graph is bipartite Ramanujan iff it is `2`-colorable and every
mean-zero vector satisfies `f ⬝ᵥ (A *ᵥ f) ≤ 2 √(d - 1) (f ⬝ᵥ f)`. -/
theorem isRamanujanBipartite_iff_forall_sum_eq_zero_rayleigh_le (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) :
    Cslib.Ramanujan.IsRamanujanBipartite G d ↔
      G.IsRegularOfDegree d ∧ Nonempty (G.Coloring Bool) ∧
        ∀ f : V → ℝ, (∑ v : V, f v = 0) →
          f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) ≤ 2 * Real.sqrt ((d : ℝ) - 1) * (f ⬝ᵥ f) :=
  ⟨fun hR => ⟨hR.1, ⟨hR.2.choose⟩, fun _ hf => rayleigh_le_of_isRamanujanBipartite G hd hR hf⟩,
   fun ⟨hreg, ⟨c⟩, hbound⟩ =>
     ⟨hreg, c, fun _ hf1 hf2 =>
       abs_dotProduct_adjMatrix_le_of_forall_rayleigh_le G c hbound hf1 hf2⟩⟩

private theorem adjMatrix_mulVec_sq_le_of_rayleigh (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (c : G.Coloring Bool) {B : ℝ}
    (hquad : ∀ f : V → ℝ, (∑ v : V, f v = 0) →
      (∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0) →
      |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ B * (f ⬝ᵥ f))
    {f : V → ℝ} (hf1 : ∑ v : V, f v = 0)
    (hf2 : ∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0) :
    (G.adjMatrix ℝ *ᵥ f) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) ≤ B ^ 2 * (f ⬝ᵥ f) := by
  let g := G.adjMatrix ℝ *ᵥ f
  have hg1 : ∑ u : V, g u = 0 := by rw [sum_adjMatrix_mulVec G hreg f, hf1, mul_zero]
  have hg2 : ∑ u : V, (if c u then (1 : ℝ) else -1) * g u = 0 := by
    rw [sum_bipartitionSign_mul_adjMatrix_mulVec G hreg c f, hf2, mul_zero]
  have hgg_nn : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hff_nn : 0 ≤ f ⬝ᵥ f := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rcases hgg_nn.eq_or_lt with hgg0 | hgg_pos
  · rw [← hgg0]; exact mul_nonneg (sq_nonneg _) hff_nn
  rcases hff_nn.eq_or_lt with hff0 | hff_pos
  · have hf0 : f = 0 := funext fun v => mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      (fun w _ => mul_self_nonneg (f w))).1 hff0.symm v (Finset.mem_univ v))
    simp [g, hf0] at hgg_pos
  let s : ℝ := √(√(g ⬝ᵥ g) / √(f ⬝ᵥ f))
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = √(g ⬝ᵥ g) / √(f ⬝ᵥ f) := Real.sq_sqrt (by positivity)
  have hlin : ∀ a b : ℝ, (∑ v, (a • g + b • f) v = 0) ∧
      (∑ v, (if c v then (1 : ℝ) else -1) * (a • g + b • f) v = 0) := fun a b => by
    refine ⟨by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hg1, hf1, mul_zero, add_zero], ?_⟩
    have hsplit : ∀ v, (if c v then (1 : ℝ) else -1) * (a • g + b • f) v =
        a * ((if c v then (1 : ℝ) else -1) * g v) + b * ((if c v then (1 : ℝ) else -1) * f v) :=
      fun v => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hg2, hf2, mul_zero, add_zero]
  let p := s⁻¹ • g + s • f; let m := s⁻¹ • g + (-s) • f
  have hpol : p ⬝ᵥ (G.adjMatrix ℝ *ᵥ p) - m ⬝ᵥ (G.adjMatrix ℝ *ᵥ m) = 4 * (g ⬝ᵥ g) := by
    simp only [p, m, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [show f ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) = g ⬝ᵥ g from dotProduct_adjMatrix_mulVec_comm G f g]
    field_simp [hs_pos.ne']; ring
  have hnorm_sum : p ⬝ᵥ p + m ⬝ᵥ m = 2 * ((s ^ 2)⁻¹ * (g ⬝ᵥ g) + s ^ 2 * (f ⬝ᵥ f)) := by
    simp only [p, m, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm f g]
    ring
  have h4 : 4 * (g ⬝ᵥ g) ≤ B * (4 * √(g ⬝ᵥ g) * √(f ⬝ᵥ f)) := by
    have hsimp : 2 * ((s ^ 2)⁻¹ * (g ⬝ᵥ g) + s ^ 2 * (f ⬝ᵥ f)) = 4 * √(g ⬝ᵥ g) * √(f ⬝ᵥ f) := by
      rw [hs_sq, inv_div]
      field_simp [(Real.sqrt_pos.2 hgg_pos).ne', (Real.sqrt_pos.2 hff_pos).ne']
      rw [Real.sq_sqrt hgg_nn, Real.sq_sqrt hff_nn]; ring
    calc 4 * (g ⬝ᵥ g) = p ⬝ᵥ (G.adjMatrix ℝ *ᵥ p) - m ⬝ᵥ (G.adjMatrix ℝ *ᵥ m) := hpol.symm
      _ ≤ B * (p ⬝ᵥ p + m ⬝ᵥ m) := by
          linarith [(le_abs_self _).trans (hquad p (hlin s⁻¹ s).1 (hlin s⁻¹ s).2),
            (neg_le_abs _).trans (hquad m (hlin s⁻¹ (-s)).1 (hlin s⁻¹ (-s)).2)]
      _ = B * (4 * √(g ⬝ᵥ g) * √(f ⬝ᵥ f)) := by rw [hnorm_sum, hsimp]
  have hrt : √(g ⬝ᵥ g) ≤ B * √(f ⬝ᵥ f) := by
    nlinarith [Real.mul_self_sqrt hgg_nn, Real.sqrt_pos.2 hgg_pos]
  simpa only [mul_pow, Real.sq_sqrt hgg_nn, Real.sq_sqrt hff_nn] using
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2

/-- **Operator-norm equivalence on `{1, χ}⊥`:** for any `d`-regular bipartite graph `(G, c)` and
`B ≥ 0`, the nontrivial Rayleigh bound `|f ⬝ᵥ (A *ᵥ f)| ≤ B ‖f‖²` is equivalent to the `ℓ²`
operator-norm bound `‖A *ᵥ f‖₂² ≤ B² ‖f‖₂²` on `{1, χ}⊥`. -/
theorem rayleigh_nontrivial_le_iff_adjMatrix_mulVec_sq_le (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (c : G.Coloring Bool)
    {B : ℝ} (hB : 0 ≤ B) :
    (∀ f : V → ℝ,
        (∑ v : V, f v = 0) →
        (∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0) →
        |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ B * (f ⬝ᵥ f)) ↔
      (∀ f : V → ℝ,
        (∑ v : V, f v = 0) →
        (∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0) →
        (G.adjMatrix ℝ *ᵥ f) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) ≤ B ^ 2 * (f ⬝ᵥ f)) := by
  refine ⟨fun hquad f hf1 hf2 => adjMatrix_mulVec_sq_le_of_rayleigh G hreg c hquad hf1 hf2,
    fun hnorm f hf1 hf2 => ?_⟩
  have hcs_abs :
      |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤
        √(f ⬝ᵥ f) * √((G.adjMatrix ℝ *ᵥ f) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)) := by
    have hsq_eq : ∀ v : V → ℝ, ∑ i, v i ^ 2 = v ⬝ᵥ v := fun v =>
      Finset.sum_congr rfl fun _ _ => sq _
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f (G.adjMatrix ℝ *ᵥ f)
    have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (-f) (G.adjMatrix ℝ *ᵥ f)
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_sq] at h2
    rw [hsq_eq, hsq_eq] at h1 h2
    change f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) ≤ _ at h1
    change -(f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)) ≤ _ at h2
    exact abs_le.2 ⟨by linarith, h1⟩
  have hrt : √((G.adjMatrix ℝ *ᵥ f) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)) ≤ B * √(f ⬝ᵥ f) := by
    refine (Real.sqrt_le_sqrt (hnorm f hf1 hf2)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
  calc |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)|
      ≤ √(f ⬝ᵥ f) * (B * √(f ⬝ᵥ f)) :=
        hcs_abs.trans (mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _))
    _ = B * (√(f ⬝ᵥ f) * √(f ⬝ᵥ f)) := by ring
    _ = B * (f ⬝ᵥ f) := by
        unfold dotProduct
        rw [Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)]

/-- Squared `ℓ²` operator-norm bound `‖A *ᵥ f‖₂² ≤ 4 (d - 1) ‖f‖₂²` on `{1, χ_c}⊥` for any
`2`-coloring `c` of a `d`-regular (`1 ≤ d`) bipartite Ramanujan graph. -/
theorem norm_sq_adjMatrix_mulVec_le_of_isRamanujanBipartite (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hR : Cslib.Ramanujan.IsRamanujanBipartite G d)
    (c : G.Coloring Bool) {f : V → ℝ}
    (hf1 : ∑ v : V, f v = 0)
    (hf2 : ∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0) :
    (G.adjMatrix ℝ *ᵥ f) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) ≤ 4 * ((d : ℝ) - 1) * (f ⬝ᵥ f) := by
  have hle := ((rayleigh_nontrivial_le_iff_adjMatrix_mulVec_sq_le G hR.1 c
    (by positivity : 0 ≤ 2 * Real.sqrt ((d : ℝ) - 1))).1
      (fun g hg1 hg2 => abs_dotProduct_adjMatrix_le_of_isRamanujanBipartite G hd hR c hg1 hg2))
    f hf1 hf2
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd; linarith
  have hsq : (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 = 4 * ((d : ℝ) - 1) := by
    rw [mul_pow, Real.sq_sqrt hd1]; ring
  rwa [hsq] at hle

/-- Every nontrivial eigenvalue `μ` (on a nonzero eigenvector orthogonal to `{1, χ_c}`) of a
`d`-regular bipartite Ramanujan graph satisfies `|μ| ≤ 2 √(d - 1)`. -/
theorem abs_eigenvalue_le_of_isRamanujanBipartite (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hR : Cslib.Ramanujan.IsRamanujanBipartite G d) (c : G.Coloring Bool)
    {f : V → ℝ} {μ : ℝ} (hf0 : f ≠ 0)
    (hf1 : ∑ v : V, f v = 0)
    (hf2 : ∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0)
    (heig : G.adjMatrix ℝ *ᵥ f = μ • f) :
    |μ| ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : G.adjMatrix ℝ *ᵥ f = 0 := by
      ext u
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun v _ => ?_
      have hna : ¬ G.Adj u v := fun huv => by
        have hpos : 0 < G.degree u := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.2 ⟨v, (G.mem_neighborFinset u v).2 huv⟩
        have h0 := hR.1 u
        omega
      simp only [hna, ↓reduceIte, zero_mul]
    rw [hzero] at heig
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.1 hf0
    have hμ0 : μ = 0 := (mul_eq_zero.1 (congrFun heig.symm v₀)).resolve_right hv₀
    rw [hμ0, abs_zero]
    positivity
  · have hbd := abs_dotProduct_adjMatrix_le_of_isRamanujanBipartite G hd hR c hf1 hf2
    rw [heig, dotProduct_smul, smul_eq_mul, abs_mul] at hbd
    have hff_pos : 0 < f ⬝ᵥ f := by
      obtain ⟨v₀, hv₀⟩ := Function.ne_iff.1 hf0
      refine Finset.sum_pos' (fun v _ => mul_self_nonneg (f v))
        ⟨v₀, Finset.mem_univ v₀, mul_self_pos.2 hv₀⟩
    rw [abs_of_pos hff_pos] at hbd
    exact le_of_mul_le_mul_right hbd hff_pos

private theorem adjMatrix_eq_of_toSimpleGraph_eq {V D : Type*}
    {R : RotationMap V D} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hR_eq : R.toSimpleGraph = G) [DecidableRel R.toSimpleGraph.Adj] :
    R.toSimpleGraph.adjMatrix ℝ = G.adjMatrix ℝ := by
  ext u v
  simp only [SimpleGraph.adjMatrix_apply, hR_eq]

private theorem forall_rayleigh_le_iff_secondEigenvalue_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (R : RotationMap V (Fin d)) (hR_simp : R.IsSimple)
    (hR_eq : R.toSimpleGraph = G) :
    (∀ f : V → ℝ, (∑ v : V, f v = 0) →
      f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) ≤ 2 * Real.sqrt ((d : ℝ) - 1) * (f ⬝ᵥ f)) ↔
    R.secondEigenvalue ≤ 2 * Real.sqrt ((d : ℝ) - 1) / (d : ℝ) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hwalk_eq : ∀ f : V → ℝ,
      𝔼 v : V, f v * R.walk f v =
        (f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)) / ((d : ℝ) * (Fintype.card V : ℝ)) := fun f => by
    rw [Fintype.expect_eq_sum_div_card, hR_simp.walk_eq_smul_adjMatrix_mulVec,
      adjMatrix_eq_of_toSimpleGraph_eq hR_eq, Fintype.card_fin]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hmul : (∑ v, f v * ((d : ℝ)⁻¹ * (G.adjMatrix ℝ *ᵥ f) v)) =
        (d : ℝ)⁻¹ * (f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)) := by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
    rw [hmul, div_eq_inv_mul, div_eq_inv_mul]; ring
  constructor
  · intro hbound
    rcases subsingleton_or_nontrivial V with hsub | hnt
    · rw [R.secondEigenvalue_eq_zero_of_subsingleton]; positivity
    refine R.secondEigenvalue_le_iff.2 fun f hf => ?_
    have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
    have hfsum : ∑ v : V, f v = 0 := by
      rw [Fintype.expect_eq_sum_div_card] at hf
      exact (div_eq_zero_iff.1 hf).resolve_right hVpos.ne'
    have hq := hbound f hfsum
    have hff : ∑ i, f i ^ 2 = f ⬝ᵥ f := Finset.sum_congr rfl fun _ _ => sq _
    rw [hwalk_eq f, Fintype.expect_eq_sum_div_card, hff]
    rw [div_le_iff₀ (mul_pos hd_pos hVpos)]
    calc f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) ≤ 2 * Real.sqrt ((d : ℝ) - 1) * (f ⬝ᵥ f) := hq
      _ = (2 * Real.sqrt ((d : ℝ) - 1) / (d : ℝ)) * ((f ⬝ᵥ f) / (Fintype.card V : ℝ)) *
            ((d : ℝ) * (Fintype.card V : ℝ)) := by field_simp
  · intro hlam f hfsum
    rcases (Fintype.card V).eq_zero_or_pos with hV0 | hVpos
    · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hV0
      simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, le_refl]
    have hVposR : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 hVpos
    have hf : 𝔼 v : V, f v = 0 := by rw [Fintype.expect_eq_sum_div_card, hfsum, zero_div]
    have hbd := (R.expect_mul_walk_le_secondEigenvalue_mul hf).trans
      (mul_le_mul_of_nonneg_right hlam (expect_nonneg fun _ _ => sq_nonneg _))
    have hff : ∑ i, f i ^ 2 = f ⬝ᵥ f := Finset.sum_congr rfl fun _ _ => sq _
    rw [hwalk_eq f, Fintype.expect_eq_sum_div_card, hff] at hbd
    have hmul := mul_le_mul_of_nonneg_right hbd (mul_pos hd_pos hVposR).le
    rw [div_mul_cancel₀ _ (mul_pos hd_pos hVposR).ne'] at hmul
    calc f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)
        ≤ (2 * Real.sqrt ((d : ℝ) - 1) / (d : ℝ)) * ((f ⬝ᵥ f) / (Fintype.card V : ℝ)) *
            ((d : ℝ) * (Fintype.card V : ℝ)) := hmul
      _ = 2 * Real.sqrt ((d : ℝ) - 1) * (f ⬝ᵥ f) := by field_simp

/-- **Normalized `RotationMap` Ramanujan spectral-gap equivalence (`λ₂ ≤ 2 √(d - 1) / d`):**
for any simple `RotationMap V (Fin d)` (`1 ≤ d`) whose simple graph is `G`, `G` is bipartite
Ramanujan iff `G` admits a `2`-coloring and `R.secondEigenvalue ≤ 2 √(d - 1) / d`. -/
theorem isRamanujanBipartite_iff_secondEigenvalue_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (R : RotationMap V (Fin d)) (hR_simp : R.IsSimple)
    (hR_eq : R.toSimpleGraph = G) :
    Cslib.Ramanujan.IsRamanujanBipartite G d ↔
      Nonempty (G.Coloring Bool) ∧
        R.secondEigenvalue ≤ 2 * Real.sqrt ((d : ℝ) - 1) / (d : ℝ) := by
  have hreg : G.IsRegularOfDegree d := by
    classical
    have h1 : R.toSimpleGraph.IsRegularOfDegree (Fintype.card (Fin d)) := hR_simp.isRegularOfDegree
    rw [Fintype.card_fin] at h1
    intro v
    rw [← h1 v, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w
    simp only [SimpleGraph.mem_neighborFinset, hR_eq]
  rw [isRamanujanBipartite_iff_forall_sum_eq_zero_rayleigh_le G hd,
    forall_rayleigh_le_iff_secondEigenvalue_le G hd R hR_simp hR_eq]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hreg, h.1, h.2⟩⟩

/-- Every `d`-regular (`1 ≤ d`) bipartite Ramanujan simple graph presented by a simple
`RotationMap V (Fin d)` has second largest `walkEuclidean` eigenvalue (index `1`) at most
`2 √(d - 1) / d`. -/
theorem secondEigenvalue_walkEuclidean_le_of_isRamanujanBipartite (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hR : Cslib.Ramanujan.IsRamanujanBipartite G d)
    (R : RotationMap V (Fin d)) (hR_simp : R.IsSimple) (hR_eq : R.toSimpleGraph = G)
    {m : ℕ} (hm : Module.finrank ℝ (EuclideanSpace ℝ V) = m) (hm1 : 1 < m) :
    R.isSymmetric_walkEuclidean.eigenvalues hm ⟨1, hm1⟩ ≤
      2 * Real.sqrt ((d : ℝ) - 1) / (d : ℝ) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [← R.secondEigenvalue_eq_walkEuclidean_eigenvalues_one hm hm1]
  exact ((isRamanujanBipartite_iff_secondEigenvalue_le G hd R hR_simp hR_eq).1 hR).2

/-- For any `2`-coloring `c` of a `d`-regular (`1 ≤ d`) bipartite Ramanujan simple graph `G`,
the induced `bipartiteRotationOfColoring G hR.1 c` satisfies `IsRamanujan`. -/
theorem isRamanujan_bipartiteRotationOfColoring (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hR : Cslib.Ramanujan.IsRamanujanBipartite G d) (c : G.Coloring Bool) :
    IsRamanujan (bipartiteRotationOfColoring G hR.1 c) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  rw [IsRamanujan, Fintype.card_fin,
    nontrivialSingularValue_bipartiteRotationOfColoring_le_iff G hd hR.1 c (by positivity)]
  intro f hf1 hf2
  rw [mul_div_cancel₀ _ hd_pos.ne']
  exact abs_dotProduct_adjMatrix_le_of_isRamanujanBipartite G hd hR c hf1 hf2

/-- `Cslib.Ramanujan.IsRamanujanBipartite G d` (`1 ≤ d`) holds iff `G` admits a `2`-coloring `c`
whose `bipartiteRotationOfColoring G hreg c` satisfies `IsRamanujan`. -/
theorem isRamanujanBipartite_iff_exists_bipartiteRotation_isRamanujan (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) :
    Cslib.Ramanujan.IsRamanujanBipartite G d ↔
      ∃ c : G.Coloring Bool, IsRamanujan (bipartiteRotationOfColoring G hreg c) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  constructor
  · intro hR
    exact ⟨hR.2.choose, isRamanujan_bipartiteRotationOfColoring G hd hR hR.2.choose⟩
  · rintro ⟨c, hB⟩
    refine ⟨hreg, c, ?_⟩
    rw [IsRamanujan, Fintype.card_fin,
      nontrivialSingularValue_bipartiteRotationOfColoring_le_iff G hd hreg c (by positivity)] at hB
    intro f hf1 hf2
    have hbd := hB f hf1 hf2
    rwa [mul_div_cancel₀ _ hd_pos.ne'] at hbd

/-- Any simple `BipartiteRotationMap L R (Fin d)` (`1 ≤ d`) satisfying `IsRamanujan B` induces a
`Cslib.Ramanujan.IsRamanujanBipartite` simple graph `B.toRotationMap.toSimpleGraph`. -/
theorem isRamanujanBipartite_toSimpleGraph_of_isRamanujan {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {d : ℕ} (hd : 1 ≤ d) (B : BipartiteRotationMap L R (Fin d))
    (hB_simp : B.toRotationMap.IsSimple) (hB : IsRamanujan B) :
    Cslib.Ramanujan.IsRamanujanBipartite B.toRotationMap.toSimpleGraph d := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let c : B.toRotationMap.toSimpleGraph.Coloring Bool :=
    SimpleGraph.Coloring.mk (Sum.elim (fun _ => true) (fun _ => false)) fun {x y} hxy => by
      obtain ⟨_, i, hi⟩ := hxy
      rcases x with u | v <;> rcases y with u' | v' <;>
        simp only [RotationMap.neighbor, BipartiteRotationMap.toRotationMap,
          Sum.elim_inl, Sum.elim_inr] at hi ⊢
      · cases hi
      · decide
      · decide
      · cases hi
  rw [isRamanujanBipartite_iff_secondEigenvalue_le B.toRotationMap.toSimpleGraph hd B.toRotationMap
    hB_simp rfl]
  refine ⟨⟨c⟩, ?_⟩
  simpa only [Fintype.card_fin] using secondEigenvalue_toRotationMap_le_of_isRamanujan hB

end SimpleGraphBridge

/-! ### Section 4: Bipartite Expander Mixing & Vertex Expansion on `IsRamanujanBipartite` -/

section RamanujanMixingAndExpansion

private theorem card_finset_subtype_eq {V : Type*} {S : Finset V} {p : V → Prop}
    [DecidablePred p] (hS : ∀ v ∈ S, p v) : #(S.subtype p) = #S :=
  Finset.card_bij (fun x _ => x.val) (fun _ hx => Finset.mem_subtype.1 hx)
    (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hS v hv⟩, Finset.mem_subtype.2 hv, rfl⟩)

private theorem card_interedges_bipartiteRotationOfColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (c : G.Coloring Bool) (U W : Finset V) (hU : ∀ u ∈ U, c u = true) :
    #((bipartiteRotationOfColoring G hreg c).interedges (U.subtype fun v => c v = true)
        (W.subtype fun v => c v = false)) = #(G.interedges U W) := by
  let B := bipartiteRotationOfColoring G hreg c
  refine Finset.card_bij (fun p _ => (p.1.val, (B.neighborRight p.1 p.2).val))
    (fun ⟨u, i⟩ hp => ?_) (fun ⟨u₁, i₁⟩ _ ⟨u₂, i₂⟩ _ h => ?_) (fun ⟨u, v⟩ huv => ?_)
  · rw [B.mem_interedges] at hp
    rw [G.mem_interedges_iff]
    refine ⟨Finset.mem_subtype.1 hp.1, Finset.mem_subtype.1 hp.2, ?_⟩
    change G.Adj u.val (B.neighborRight u i).val
    rw [bipartiteRotationOfColoring_neighborRight_val]
    exact (G.mem_neighborFinset u.val _).1 (neighborEquiv G hreg u.val i).property
  · simp only [Prod.mk.injEq] at h
    have hu : u₁ = u₂ := Subtype.ext h.1
    subst hu
    have hval : (neighborEquiv G hreg u₁.val i₁).val = (neighborEquiv G hreg u₁.val i₂).val := by
      rw [← bipartiteRotationOfColoring_neighborRight_val G hreg c u₁ i₁,
        ← bipartiteRotationOfColoring_neighborRight_val G hreg c u₁ i₂]
      exact h.2
    exact congrArg (u₁, ·) ((neighborEquiv G hreg u₁.val).injective (Subtype.ext hval))
  · rw [G.mem_interedges_iff] at huv
    let u' : {v : V // c v = true} := ⟨u, hU u huv.1⟩
    let i := (neighborEquiv G hreg u).symm ⟨v, (G.mem_neighborFinset u v).2 huv.2.2⟩
    have heq : (B.neighborRight u' i).val = v :=
      (bipartiteRotationOfColoring_neighborRight_val G hreg c u' i).trans
        (congrArg (Subtype.val : G.neighborFinset u → V)
          ((neighborEquiv G hreg u).apply_symm_apply _))
    refine ⟨(u', i), B.mem_interedges.2 ⟨Finset.mem_subtype.2 huv.1, Finset.mem_subtype.2 ?_⟩, ?_⟩
    · simpa only [heq] using huv.2.1
    · exact Prod.ext rfl heq

/-- **Bipartite expander mixing lemma** directly for `Cslib.Ramanujan.IsRamanujanBipartite` on
vertex subsets `U ⊆ {v | c v = true}` and `W ⊆ {v | c v = false}` (with side size
`N = |{v | c v = true}| = |V| / 2`), for any `2`-coloring `c`. -/
theorem abs_card_interedges_sub_le_of_isRamanujanBipartite {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hR : Cslib.Ramanujan.IsRamanujanBipartite G d) (c : G.Coloring Bool)
    (U W : Finset V) (hU : ∀ u ∈ U, c u = true) (hW : ∀ w ∈ W, c w = false) :
    |(#(G.interedges U W) : ℝ) -
        (d : ℝ) * #U * #W / Fintype.card {v : V // c v = true}| ≤
      2 * Real.sqrt ((d : ℝ) - 1) * √((#U : ℝ) * #W) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hB := isRamanujan_bipartiteRotationOfColoring G hd hR c
  let _ : DecidableEq V := Classical.decEq V
  have hem := abs_card_interedges_sub_le_mul_sqrt_of_isRamanujan hB
    (U.subtype fun v => c v = true) (W.subtype fun v => c v = false)
  rw [card_interedges_bipartiteRotationOfColoring G hR.1 c U W hU,
    card_finset_subtype_eq hU, card_finset_subtype_eq hW, Fintype.card_fin] at hem
  exact hem

/-- **Kahale bipartite vertex expansion** directly for `Cslib.Ramanujan.IsRamanujanBipartite` on
a subset `S ⊆ {v | c v = true}` (`N = |{v | c v = true}|`), for any `2`-coloring `c`. -/
theorem mul_card_neighbors_ge_of_isRamanujanBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hR : Cslib.Ramanujan.IsRamanujanBipartite G d) (c : G.Coloring Bool)
    (S : Finset V) (hS : ∀ u ∈ S, c u = true) :
    (d : ℝ) ^ 2 * #S * Fintype.card {v : V // c v = true} ≤
      (4 * ((d : ℝ) - 1) * (Fintype.card {v : V // c v = true} - #S) + (d : ℝ) ^ 2 * #S) *
        #(S.biUnion fun u => G.neighborFinset u) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let B := bipartiteRotationOfColoring G hR.1 c
  have hB : IsRamanujan B := isRamanujan_bipartiteRotationOfColoring G hd hR c
  have hbase := mul_card_neighbors_ge_of_isRamanujan hB (S.subtype fun v => c v = true)
  have hN_card :
      #(Cslib.Bipartite.neighbors (fun u v => ∃ i, B.neighborRight u i = v)
        (S.subtype fun v => c v = true)) = #(S.biUnion fun u => G.neighborFinset u) := by
    refine Finset.card_bij (fun v _ => v.val) (fun v hv => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun w hw => ?_)
    · obtain ⟨u, hu, i, hi⟩ := Cslib.Bipartite.mem_neighbors.1 hv
      refine Finset.mem_biUnion.2 ⟨u.val, Finset.mem_subtype.1 hu, ?_⟩
      have hval : (neighborEquiv G hR.1 u.val i).val = v.val := by
        rw [← hi]
        exact (bipartiteRotationOfColoring_neighborRight_val G hR.1 c u i).symm
      rw [← hval]
      exact (neighborEquiv G hR.1 u.val i).property
    · obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.1 hw
      have hcw : c w = false :=
        Bool.eq_false_iff.2 fun hw' =>
          c.valid ((G.mem_neighborFinset u w).1 hwu) ((hS u hu).trans hw'.symm)
      let u' : {v : V // c v = true} := ⟨u, hS u hu⟩
      let i := (neighborEquiv G hR.1 u).symm ⟨w, hwu⟩
      refine ⟨⟨w, hcw⟩, Cslib.Bipartite.mem_neighbors.2 ⟨u', Finset.mem_subtype.2 hu, i, ?_⟩, rfl⟩
      refine Subtype.ext ?_
      exact (bipartiteRotationOfColoring_neighborRight_val G hR.1 c u' i).trans
        (congrArg (Subtype.val : G.neighborFinset u → V)
          ((neighborEquiv G hR.1 u).apply_symm_apply _))
  rw [card_finset_subtype_eq hS, Fintype.card_fin] at hbase
  convert hbase using 3
  convert hN_card.symm

end RamanujanMixingAndExpansion

/-! ### Section 5: Strict Ramanujan Bridge and Infinite `BipartiteRotationMap` Family -/

section StrictAndInfiniteFamilies

/-- Reindex the left and right vertex types of a `BipartiteRotationMap` along explicit
equivalences. -/
@[expose]
def reindexBipartite {L R L' R' D : Type*} (B : BipartiteRotationMap L R D)
    (eL : L ≃ L') (eR : R ≃ R') : BipartiteRotationMap L' R' D where
  toRight := ((eL.prodCongr (Equiv.refl D)).symm.trans B.toRight).trans
    (eR.prodCongr (Equiv.refl D))

/-- Reindexing preserves `nontrivialSingularValue`. -/
theorem nontrivialSingularValue_reindexBipartite {L R L' R' D : Type*} [Fintype L] [Fintype R]
    [Fintype L'] [Fintype R'] [Fintype D] [Nonempty D] (B : BipartiteRotationMap L R D)
    (eL : L ≃ L') (eR : R ≃ R') :
    (reindexBipartite B eL eR).nontrivialSingularValue = B.nontrivialSingularValue := by
  have hwalk : ∀ (g : R' → ℝ) (u' : L'),
      (reindexBipartite B eL eR).walkLeft g u' = B.walkLeft (g ∘ eR) (eL.symm u') := fun _ _ => rfl
  refine le_antisymm ?_ ?_
  · refine (nontrivialSingularValue_le_iff B.nontrivialSingularValue_nonneg).2 fun g hg => ?_
    have hg' : 𝔼 v : R, (g ∘ eR) v = 0 :=
      (Fintype.expect_equiv eR (fun v => (g ∘ eR) v) g fun _ => rfl).trans hg
    have hbd := B.expect_walkLeft_sq_le hg'
    simp_rw [hwalk]
    rw [Fintype.expect_equiv eL.symm _ (fun u => B.walkLeft (g ∘ eR) u ^ 2) fun _ => rfl,
      ← Fintype.expect_equiv eR (fun v => (g ∘ eR) v ^ 2) (fun v => g v ^ 2) fun _ => rfl]
    exact hbd
  · refine (nontrivialSingularValue_le_iff
        (reindexBipartite B eL eR).nontrivialSingularValue_nonneg).2 fun g hg => ?_
    have hg' : 𝔼 v : R', (g ∘ eR.symm) v = 0 :=
      (Fintype.expect_equiv eR.symm (fun v => (g ∘ eR.symm) v) g fun _ => rfl).trans hg
    have hbd := (reindexBipartite B eL eR).expect_walkLeft_sq_le hg'
    simp_rw [hwalk] at hbd
    have hcomp : (g ∘ eR.symm) ∘ eR = g := funext fun v => by simp only [Function.comp_apply,
      Equiv.symm_apply_apply]
    rw [hcomp] at hbd
    rw [Fintype.expect_equiv eL (fun u => B.walkLeft g u ^ 2)
      (fun u' => B.walkLeft g (eL.symm u') ^ 2) fun u => by simp only [Equiv.symm_apply_apply],
      Fintype.expect_equiv eR (fun v => g v ^ 2) (fun v' => (g ∘ eR.symm) v' ^ 2) fun v => by
        simp only [Function.comp_apply, Equiv.symm_apply_apply]]
    exact hbd

/-- Reindexing preserves simplicity of the underlying symmetric `RotationMap`. -/
theorem toRotationMap_isSimple_reindexBipartite {L R L' R' D : Type*}
    {B : BipartiteRotationMap L R D} (hB : B.toRotationMap.IsSimple)
    (eL : L ≃ L') (eR : R ≃ R') :
    (reindexBipartite B eL eR).toRotationMap.IsSimple := by
  refine ⟨fun x i => ?_, fun x i j h => ?_⟩
  · rcases x with u' | v' <;> simp [RotationMap.neighbor, BipartiteRotationMap.toRotationMap]
  · rcases x with u' | v'
    · simp only [RotationMap.neighbor, BipartiteRotationMap.toRotationMap, reindexBipartite,
        Equiv.trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
        Prod.map_apply, Sum.inr.injEq] at h
      exact hB.neighbor_injective (.inl (eL.symm u')) (congrArg Sum.inr (eR.injective h))
    · simp only [RotationMap.neighbor, BipartiteRotationMap.toRotationMap, reindexBipartite,
        Equiv.symm_trans, Equiv.symm_symm, Equiv.trans_apply, Equiv.prodCongr_symm,
        Equiv.prodCongr_apply, Equiv.refl_symm, Prod.map_apply, Sum.inl.injEq] at h
      exact hB.neighbor_injective (.inr (eR.symm v')) (congrArg Sum.inl (eL.injective h))

/-- Reindexing preserves connectedness of `toRotationMap.toSimpleGraph`. -/
theorem toSimpleGraph_connected_reindexBipartite {L R L' R' D : Type*}
    {B : BipartiteRotationMap L R D} (eL : L ≃ L') (eR : R ≃ R')
    (hconn : B.toRotationMap.toSimpleGraph.Connected) :
    (reindexBipartite B eL eR).toRotationMap.toSimpleGraph.Connected := by
  let e : L ⊕ R ≃ L' ⊕ R' := eL.sumCongr eR
  refine hconn.map ⟨e, ?_⟩ e.surjective
  rintro x y ⟨hne, i, hi⟩
  refine ⟨fun h => hne (e.injective h), i, ?_⟩
  rcases x with u | v <;> rcases y with u' | v'
  · simp only [RotationMap.neighbor, BipartiteRotationMap.toRotationMap, reduceCtorEq] at hi
  · simp only [e, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, RotationMap.neighbor,
      BipartiteRotationMap.toRotationMap, reindexBipartite, Equiv.trans_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Prod.map_apply,
      Equiv.symm_apply_apply, Sum.inr.injEq] at hi ⊢
    exact congrArg eR hi
  · simp only [e, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, RotationMap.neighbor,
      BipartiteRotationMap.toRotationMap, reindexBipartite, Equiv.symm_trans, Equiv.symm_symm,
      Equiv.trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
      Prod.map_apply, Equiv.symm_apply_apply, Sum.inl.injEq] at hi ⊢
    exact congrArg eL hi
  · simp only [RotationMap.neighbor, BipartiteRotationMap.toRotationMap, reduceCtorEq] at hi

/-- Strict `< 2 √(d - 1) / d` singular-value and second-eigenvalue bridge from
`Cslib.InterlacingFamilies.IsStrictRamanujanBipartite`. -/
theorem strict_spectral_bound_of_isStrictRamanujanBipartite {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hS : Cslib.InterlacingFamilies.IsStrictRamanujanBipartite G d) :
    ∃ (c : G.Coloring Bool),
      (bipartiteRotationOfColoring G hS.1 c).nontrivialSingularValue <
        2 * Real.sqrt ((d : ℝ) - 1) / (d : ℝ) ∧
      (bipartiteRotationOfColoring G hS.1 c).toRotationMap.secondEigenvalue <
        2 * Real.sqrt ((d : ℝ) - 1) / (d : ℝ) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨hreg, c, γ, hγ0, hγ_lt, hquad⟩ := hS
  refine ⟨c, ?_⟩
  have hB : (bipartiteRotationOfColoring G hreg c).nontrivialSingularValue ≤ γ / (d : ℝ) := by
    rw [nontrivialSingularValue_bipartiteRotationOfColoring_le_iff G hd hreg c
      (div_nonneg hγ0 hd_pos.le)]
    intro f hf1 hf2
    rw [mul_div_cancel₀ _ hd_pos.ne']
    exact hquad f hf1 hf2
  have h1 : (bipartiteRotationOfColoring G hreg c).nontrivialSingularValue <
      2 * Real.sqrt ((d : ℝ) - 1) / (d : ℝ) :=
    hB.trans_lt (div_lt_div_of_pos_right hγ_lt hd_pos)
  exact ⟨h1, (secondEigenvalue_toRotationMap_le_nontrivialSingularValue _).trans_lt h1⟩

/-- **Infinite family of connected simple bipartite `d`-regular strict Ramanujan rotation maps:**
for every `d ≥ 3` and every `k : ℕ`, there exists
`B : BipartiteRotationMap (Fin (d * 2 ^ k)) (Fin (d * 2 ^ k)) (Fin d)`
whose underlying graph is simple and connected and which satisfies `IsRamanujan B`,
`σ₂(B) < 2 √(d - 1) / d`, and `λ₂(B.toRotationMap) < 2 √(d - 1) / d`. -/
theorem exists_strict_bipartiteRotation_ramanujan_family {d : ℕ} (hd3 : 3 ≤ d) (k : ℕ) :
    ∃ B : BipartiteRotationMap (Fin (d * 2 ^ k)) (Fin (d * 2 ^ k)) (Fin d),
      B.toRotationMap.IsSimple ∧
      B.toRotationMap.toSimpleGraph.Connected ∧
      IsRamanujan B ∧
      B.nontrivialSingularValue < 2 * Real.sqrt ((d : ℝ) - 1) / (d : ℝ) ∧
      B.toRotationMap.secondEigenvalue < 2 * Real.sqrt ((d : ℝ) - 1) / (d : ℝ) := by
  obtain ⟨G, hdec, hconn, hstrict, _⟩ :=
    Cslib.InterlacingFamilies.exists_strict_bipartite_ramanujan_family hd3 k
  let _ : DecidableRel G.Adj := hdec
  have hd1 : 1 ≤ d := by omega
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
  obtain ⟨c, hσ_lt, _⟩ := strict_spectral_bound_of_isStrictRamanujanBipartite G hd1 hstrict
  let B₀ := bipartiteRotationOfColoring G hstrict.1 c
  have hcardL_eq_R := card_color_eq_of_isRegularOfDegree G hd1 hstrict.1 c
  have hcard_sum : Fintype.card {v // c v = true} + Fintype.card {v // c v = false} =
      2 ^ (k + 1) * d := by
    rw [← Fintype.card_sum, Fintype.card_congr (coloringEquiv c).symm, Fintype.card_fin]
  have hcardL : Fintype.card {v // c v = true} = d * 2 ^ k := by
    have hpow : 2 ^ (k + 1) * d = 2 * (d * 2 ^ k) := by rw [pow_succ]; ring
    omega
  have hcardR : Fintype.card {v // c v = false} = d * 2 ^ k := hcardL_eq_R.symm.trans hcardL
  let eL := Fintype.equivFinOfCardEq hcardL
  let eR := Fintype.equivFinOfCardEq hcardR
  let B := reindexBipartite B₀ eL eR
  have hσ_B : B.nontrivialSingularValue < 2 * Real.sqrt ((d : ℝ) - 1) / (d : ℝ) := by
    rwa [nontrivialSingularValue_reindexBipartite]
  refine ⟨B,
    toRotationMap_isSimple_reindexBipartite
      (toRotationMap_isSimple_bipartiteRotationOfColoring G hstrict.1 c) eL eR,
    toSimpleGraph_connected_reindexBipartite eL eR
      ((bipartiteRotationOfColoringIso G hstrict.1 c).connected_iff.1 hconn),
    ?_, hσ_B, (secondEigenvalue_toRotationMap_le_nontrivialSingularValue B).trans_lt hσ_B⟩
  rw [IsRamanujan, Fintype.card_fin]
  exact hσ_B.le

end StrictAndInfiniteFamilies

end Cslib.BipartiteRamanujan
