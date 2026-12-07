/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import CslibFrontier.Foundations.Algebra.Polynomial.InterlacingFamilies
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Interlacing families and bipartite Ramanujan graphs of all degrees

This module formalizes Marcus, Spielman, and Srivastava's proof of the existence of infinite
families of `d`-regular bipartite Ramanujan graphs for every degree `d ≥ 3`
[Marcus, Spielman, and Srivastava][MarcusSpielmanSrivastava2015], together with its
three algebraic pillars:

1. **Convex real-rooted max-root principle (`exists_roots_le_of_convex_splits`)**
   [MarcusSpielmanSrivastava2015]: if `p₀, p₁ ∈ ℝ[X]` are monic of the
   same degree `n` and every convex combination `C (1 - t) * p₀ + C t * p₁` (`t ∈ [0, 1]`) splits
   over `ℝ`, then for any `t₀ ∈ [0, 1]` and upper bound `B`, if all roots of
   `(1 - t₀) • p₀ + t₀ • p₁` are `≤ B`, then either all roots of `p₀` or all roots of `p₁` are
   `≤ B`.
2. **Godsil–Gutman expected characteristic polynomial
   (`expected_charpoly_signedAdj_eq_matchingPoly`)** [GodsilGutman1981] and
   **Heilmann–Lieb matching-polynomial bound (`matchingPoly_pos_of_two_mul_sqrt_lt`)**
   [HeilmannLieb1972]: the uniform average of `det(x I - A_s)` over all edge signings
   `s : E(G) → Bool` equals the matching polynomial `matchingPoly G`, and for any graph of maximum
   degree `≤ d` (`2 ≤ d`), `matchingPoly G` has no real roots strictly above `2 √(d - 1)`.
3. **Real-stable mixed characteristic polynomials and Ramanujan 2-lifts
   (`exists_signing_charpoly_roots_le`, `exists_bipartite_ramanujan_family`)**
   [MarcusSpielmanSrivastava2015]: using determinantal real stability,
   preservation under `(1 + c ∂/∂u)`, and the rank-1 mixed-characteristic identity, every
   `d`-regular simple graph (`2 ≤ d`) admits a signing `s` with all eigenvalues of `A_s` in
   `(-∞, 2 √(d - 1)]` (and in `[-2 √(d - 1), 2 √(d - 1)]` when `G` is bipartite). Iterating
   2-lifts starting from `K_{d, d}` produces, for every `d ≥ 3` and every `k : ℕ`, a `d`-regular
   bipartite Ramanujan simple graph on `2 ^ (k + 1) * d` vertices.

## Scope

This module proves existence of infinite families of bipartite `d`-regular Ramanujan simple graphs
for all `d ≥ 3` via iterated 2-lifts (`|V_k| = 2 ^ (k + 1) * d`), formulated with the sharp
bipartite Rayleigh-quotient Ramanujan condition (`IsRamanujanBipartite G d`, which certifies both
`|μ| ≤ 2 √(d - 1)` on the orthogonal complement of the two trivial bipartition eigenvectors and
simplicity of `± d` / connectedness for `d ≥ 3`). Non-bipartite Ramanujan graphs and polynomial-time
algorithms for finding the signing `s` are outside the scope of this file.

## Main definitions

* `Cslib.Ramanujan.matchingPoly`: the matching polynomial `∑_M (-1)^|M| X^{|V| - 2|M|}` of a
  finite simple graph.
* `Cslib.Ramanujan.signedAdjMatrix`: the signed adjacency matrix `A_s` of a simple graph under an
  edge signing `s : Sym2 V → Bool` (`false ↦ +1`, `true ↦ -1`).
* `Cslib.Ramanujan.twoLift`: the 2-lift `G_s` of a simple graph `G` on `V × Fin 2` determined by an
  edge signing `s`.
* `Cslib.Ramanujan.IsRamanujanBipartite`: a `d`-regular bipartite simple graph whose adjacency
  quadratic form satisfies `|f ⬝ᵥ (A *ᵥ f)| ≤ 2 √(d - 1) * (f ⬝ᵥ f)` on the orthogonal complement
  of the two trivial bipartition eigenvectors `1` and `(-1)^{c(v)}`.

## Main results

* `Cslib.Ramanujan.exists_roots_le_of_convex_splits`: convex real-rooted max-root principle.
* `Cslib.Ramanujan.expected_charpoly_signedAdj_eq_matchingPoly`: Godsil–Gutman theorem.
* `Cslib.Ramanujan.matchingPoly_pos_of_two_mul_sqrt_le` and `matchingPoly_pos_of_two_mul_sqrt_lt`:
  strict (`x ≥ 2 √(d - 1)`) and open (`x > 2 √(d - 1)`) Heilmann–Lieb matching-polynomial bounds.
* `Cslib.Ramanujan.weighted_signedAdj_charpoly_roots_card`: regularity-free real-rootedness of
  product-weighted signed adjacency characteristic polynomials.
* `Cslib.Ramanujan.exists_signing_charpoly_roots_le`: existence of an edge signing with all
  characteristic roots `≤ 2 √(d - 1)`.
* `Cslib.Ramanujan.isRamanujanBipartite_twoLift`, `connected_of_isRamanujanBipartite`, and
  `exists_bipartite_ramanujan_family`: Marcus–Spielman–Srivastava Theorem 1.1.

## Shared matching-polynomial and 2-lift spectral helpers

* `Cslib.Ramanujan.matchingsFinset`, `mem_matchingsFinset`, `image_map_mem_matchingsFinset`,
  `matchingPoly_congr_iso`, `matchingPoly_eq_sub_sum`
* `Cslib.Ramanujan.signedAdjMatrix_isSymm`, `neg_mem_roots_signedAdj_of_coloring`,
  `exists_strict_quad_bound_of_charpoly_roots_lt`, `twoLift_bipartite_rayleigh_bound`

## References

* [C. D. Godsil and I. Gutman, *On the Theory of the Matching Polynomial*][GodsilGutman1981]
* [O. J. Heilmann and E. H. Lieb, *Theory of Monomer-Dimer Systems*][HeilmannLieb1972]
* [A. W. Marcus, D. A. Spielman, and N. Srivastava, *Interlacing Families I: Bipartite
  Ramanujan Graphs of All Degrees*][MarcusSpielmanSrivastava2015]
-/

namespace Cslib.Ramanujan

open Matrix Polynomial Finset
open scoped BigOperators

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The matching polynomial `μ_G(X) = ∑_M (-1)^|M| X^{|V| - 2|M|}` summed over all matchings
(pairwise vertex-disjoint edge subsets) `M ⊆ G.edgeFinset`. -/
@[expose] public noncomputable def matchingPoly (G : SimpleGraph V) [DecidableRel G.Adj] :
    Polynomial ℝ :=
  ∑ M ∈ G.edgeFinset.powerset.filter (fun M =>
      ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂)),
    ((-1 : ℝ) ^ M.card) • Polynomial.X ^ (Fintype.card V - 2 * M.card)

/-- The signed adjacency matrix `A_s` of a simple graph `G` under an edge signing
`s : Sym2 V → Bool`, assigning `+1` when `s s(u, v) = false` and `-1` when `s s(u, v) = true`. -/
@[expose] public def signedAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Sym2 V → Bool) : Matrix V V ℝ :=
  Matrix.of fun u v => if G.Adj u v then (if s s(u, v) then (-1 : ℝ) else 1) else 0

/-- The 2-lift `G_s` of a simple graph `G` on `V × Fin 2` determined by an edge signing
`s : Sym2 V → Bool`: positive edges (`false`) lift in parallel and negative edges (`true`) cross
between the two fibers. -/
@[expose] public def twoLift (G : SimpleGraph V) (s : Sym2 V → Bool) : SimpleGraph (V × Fin 2) where
  Adj p q := G.Adj p.1 q.1 ∧ (if s s(p.1, q.1) then p.2 ≠ q.2 else p.2 = q.2)
  symm.symm p q h := by
    refine ⟨(G.adj_comm p.1 q.1).mp h.1, ?_⟩
    rw [Sym2.eq_swap]
    split_ifs at h ⊢
    · exact h.2.symm
    · exact h.2.symm
  loopless.irrefl p h := G.loopless.irrefl p.1 h.1

/-- A `d`-regular bipartite simple graph `G` is **Ramanujan** (`IsRamanujanBipartite G d`) if it
is `d`-regular and admits a 2-coloring `c : G.Coloring Bool` such that every vector `f : V → ℝ`
orthogonal to both trivial bipartition eigenvectors (`∑ v, f v = 0` and
`∑ v, (if c v then 1 else -1) * f v = 0`) satisfies
`|f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ 2 √(d - 1) * (f ⬝ᵥ f)`. -/
@[expose] public def IsRamanujanBipartite (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  G.IsRegularOfDegree d ∧
  ∃ c : G.Coloring Bool,
    ∀ f : V → ℝ,
      (∑ v : V, f v = 0) →
      (∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0) →
      |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ 2 * Real.sqrt ((d : ℝ) - 1) * (f ⬝ᵥ f)

end Definitions

/-! ### Section 1: Convex Real-Rooted Max-Root Principle -/

section ConvexRealRooted

/-- **Convex real-rooted max-root principle**
[Marcus, Spielman, and Srivastava][MarcusSpielmanSrivastava2015]:
if `p₀, p₁ ∈ ℝ[X]` are monic of the same degree `n` and every convex combination
`C (1 - t) * p₀ + C t * p₁` (`t ∈ [0, 1]`) splits over `ℝ` (`roots.card = n`), then for any
`t₀ ∈ [0, 1]` and upper bound `B`, if every root of `(1 - t₀) • p₀ + t₀ • p₁` is `≤ B`, then
either every root of `p₀` is `≤ B` or every root of `p₁` is `≤ B`. -/
public theorem exists_roots_le_of_convex_splits {n : ℕ} {p₀ p₁ : Polynomial ℝ} {B : ℝ}
    (hm₀ : p₀.Monic) (hm₁ : p₁.Monic)
    (hd₀ : p₀.natDegree = n) (hd₁ : p₁.natDegree = n)
    (hsplit : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).roots.card = n)
    {t₀ : ℝ} (ht₀0 : 0 ≤ t₀) (ht₀1 : t₀ ≤ 1)
    (hB : ∀ r ∈ (Polynomial.C (1 - t₀) * p₀ + Polynomial.C t₀ * p₁).roots, r ≤ B) :
    (∀ r ∈ p₀.roots, r ≤ B) ∨ (∀ r ∈ p₁.roots, r ≤ B) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · left
    intro r hr
    have h0 : p₀.roots.card = 0 := by simpa using hsplit 0 le_rfl zero_le_one
    exact absurd (Multiset.card_eq_zero.mp h0 ▸ hr) (Multiset.notMem_zero r)
  · let ps : Fin 2 → Polynomial ℝ := ![p₀, p₁]
    have hdeg : ∀ i, (ps i).natDegree = n := fun i => by fin_cases i <;> assumption
    have hcomb_monic_deg (t : ℝ) :
        (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).Monic ∧
        (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).natDegree = n := by
      have hle : (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).natDegree ≤ n :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_C_mul_le _ _).trans hd₀.le)
            ((Polynomial.natDegree_C_mul_le _ _).trans hd₁.le))
      have hcn : (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).coeff n = 1 := by
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          ← hd₀, hm₀.coeff_natDegree, hd₀, ← hd₁, hm₁.coeff_natDegree]
        ring
      have hdeg_eq : (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).natDegree = n :=
        le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hcn]; exact one_ne_zero))
      exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcn], hdeg_eq⟩
    have hci : Cslib.InterlacingFamilies.HasCommonInterlacer ps :=
      (Cslib.InterlacingFamilies.hasCommonInterlacer_iff_convex_isRealRooted ps hdeg).2
        fun α hα hsum => by
          have hs : 0 < α 0 + α 1 := by simpa [Fin.sum_univ_two] using hsum
          let t := α 1 / (α 0 + α 1)
          have ht0 : 0 ≤ t := div_nonneg (hα 1) hs.le
          have ht1 : t ≤ 1 := (div_le_one hs).2 (by linarith [hα 0])
          have heq : Polynomial.C (∑ i, α i)⁻¹ * ∑ i, Polynomial.C (α i) * ps i =
              Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁ := by
            simp only [Fin.sum_univ_two, ps, Matrix.cons_val_zero, Matrix.cons_val_one,
              mul_add, ← mul_assoc, ← map_mul]
            have h0 : (α 0 + α 1)⁻¹ * α 0 = 1 - t := by
              dsimp only [t]
              rw [eq_sub_iff_add_eq, div_eq_inv_mul, ← mul_add, inv_mul_cancel₀ hs.ne']
            have h1 : (α 0 + α 1)⁻¹ * α 1 = t := by
              dsimp only [t]
              rw [div_eq_inv_mul]
            rw [h0, h1]
          rw [heq]
          exact ⟨(hcomb_monic_deg t).1, (hsplit t ht0 ht1).trans (hcomb_monic_deg t).2.symm⟩
    have hα0 : ∀ i : Fin 2, 0 ≤ (![1 - t₀, t₀] : Fin 2 → ℝ) i := fun i => by
      fin_cases i <;> dsimp <;> linarith
    have hα_sum : ∑ i : Fin 2, (![1 - t₀, t₀] : Fin 2 → ℝ) i = 1 := by simp [Fin.sum_univ_two]
    obtain ⟨⟨i, -, hi_le⟩, -⟩ :=
      Cslib.InterlacingFamilies.exists_orderedRoot_le_and_ge_of_hasCommonInterlacer hci hdeg
        hα0 hα_sum (k := n - 1) (by omega)
    have hsum_eq : ∑ j : Fin 2, Polynomial.C ((![1 - t₀, t₀] : Fin 2 → ℝ) j) * ps j =
        Polynomial.C (1 - t₀) * p₀ + Polynomial.C t₀ * p₁ := by
      simp [Fin.sum_univ_two, ps]
    rw [hsum_eq] at hi_le
    have hroot_mem : Cslib.InterlacingFamilies.orderedRoot
        (Polynomial.C (1 - t₀) * p₀ + Polynomial.C t₀ * p₁) (n - 1) ∈
        (Polynomial.C (1 - t₀) * p₀ + Polynomial.C t₀ * p₁).roots :=
      Cslib.InterlacingFamilies.mem_roots_orderedRoot
        ⟨(hcomb_monic_deg t₀).1, (hsplit t₀ ht₀0 ht₀1).trans (hcomb_monic_deg t₀).2.symm⟩
        (by rw [(hcomb_monic_deg t₀).2]; omega)
    have hmax_le_B : Cslib.InterlacingFamilies.orderedRoot (ps i) (n - 1) ≤ B :=
      hi_le.trans (hB _ hroot_mem)
    have hreal_i : Cslib.InterlacingFamilies.IsRealRooted (ps i) := by
      fin_cases i
      · exact ⟨hm₀, by simpa [ps, hd₀] using hsplit 0 le_rfl zero_le_one⟩
      · exact ⟨hm₁, by simpa [ps, hd₁] using hsplit 1 zero_le_one le_rfl⟩
    have hmax_eq : Cslib.InterlacingFamilies.maxRoot (ps i) =
        Cslib.InterlacingFamilies.orderedRoot (ps i) (n - 1) := by
      simpa [hdeg i] using
        (Cslib.InterlacingFamilies.mem_roots_minRoot_and_maxRoot hreal_i
          (by rw [hdeg i]; omega)).2.2.2
    have hall : ∀ r ∈ (ps i).roots, r ≤ B := fun r hr =>
      (Cslib.InterlacingFamilies.minRoot_le_and_le_maxRoot hr).2.trans (hmax_eq ▸ hmax_le_B)
    fin_cases i
    · exact Or.inl hall
    · exact Or.inr hall

end ConvexRealRooted

/-! ### Section 2: Multivariate Real Stability & Rank-1 Mixed Characteristic Polynomials -/

section RealStability

/-- A real multivariate polynomial is **real-stable** if it has no zeros with all coordinates in
the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
private def IsRealStable {ι : Type*} (P : MvPolynomial ι ℝ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.aeval z P ≠ 0

/-- A real rank-1 outer product `u uᵀ` gives a nonnegative real quadratic form on `ℂ^V`. -/
private theorem rankOne_hermitian_form {V : Type*} [Fintype V] (u : V → ℝ) (v : V → ℂ) :
    let w : ℂ := ∑ a : V, (u a : ℂ) * v a
    star v ⬝ᵥ (Matrix.vecMulVec (fun a => (u a : ℂ)) (fun a => (u a : ℂ)) *ᵥ v) =
      (Complex.normSq w : ℂ) := by
  intro w
  rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, w,
    map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Determinantal real stability of `w I - diag(d₀) + ∑_i c_i z_{k_i} u_i u_iᵀ` for arbitrary real
diagonal `d₀ : V → ℝ` and nonnegative weights `c_i ≥ 0`. -/
private theorem isRealStable_det_diag_sub_add_rankOne {V ι κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] (d₀ : V → ℝ) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (u : ι → V → ℝ)
    (k : ι → Option κ) :
    let M : Matrix V V (MvPolynomial (Option κ) ℝ) :=
      (MvPolynomial.X none : MvPolynomial (Option κ) ℝ) •
        (1 : Matrix V V (MvPolynomial (Option κ) ℝ)) -
      (Matrix.diagonal d₀).map MvPolynomial.C +
      ∑ i : ι, (MvPolynomial.C (c i) * MvPolynomial.X (k i) : MvPolynomial (Option κ) ℝ) •
        Matrix.vecMulVec (fun a => (MvPolynomial.C (u i a) : MvPolynomial (Option κ) ℝ))
          (fun a => (MvPolynomial.C (u i a) : MvPolynomial (Option κ) ℝ))
    IsRealStable M.det := by
  intro M z hz hzero
  have hdet : (M.map (MvPolynomial.aeval z)).det = 0 := by
    change ((MvPolynomial.aeval z).toRingHom.mapMatrix M).det = 0
    rwa [← RingHom.map_det]
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hMmap : M.map (MvPolynomial.aeval z) =
      z none • (1 : Matrix V V ℂ) -
      Matrix.diagonal (fun a => (d₀ a : ℂ)) +
      ∑ i : ι, ((c i : ℂ) * z (k i)) •
        Matrix.vecMulVec (fun a => (u i a : ℂ)) (fun a => (u i a : ℂ)) := by
    ext a b
    simp only [M, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, map_add, map_sub, map_sum, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Complex.coe_algebraMap]
    congr 1
    congr 1 <;> (split_ifs <;> simp)
  have hqf : star v ⬝ᵥ ((M.map (MvPolynomial.aeval z)) *ᵥ v) =
      z none * (∑ a : V, (Complex.normSq (v a) : ℂ)) -
      (∑ a : V, (d₀ a * Complex.normSq (v a) : ℂ)) +
      ∑ i : ι, (c i : ℂ) * z (k i) * (Complex.normSq (∑ a : V, (u i a : ℂ) * v a) : ℂ) := by
    rw [hMmap, Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
      dotProduct_sum]
    congr 1
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      · simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_left_comm, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, rankOne_hermitian_form]
  have him_zero : (star v ⬝ᵥ ((M.map (MvPolynomial.aeval z)) *ᵥ v)).im = 0 := by
    rw [hv_ker, dotProduct_zero, Complex.zero_im]
  rw [hqf, Complex.add_im, Complex.sub_im, Complex.im_sum, Complex.im_sum] at him_zero
  have hnorm_sum_im : (∑ a : V, (Complex.normSq (v a) : ℂ)).im = 0 := by
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun _ _ => Complex.ofReal_im _
  have hnorm_sum_pos : 0 < (∑ a : V, (Complex.normSq (v a) : ℂ)).re := by
    rw [Complex.re_sum]
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hv_ne
    exact Finset.sum_pos' (fun a _ => by rw [Complex.ofReal_re]; exact Complex.normSq_nonneg _)
      ⟨a₀, Finset.mem_univ _, by rw [Complex.ofReal_re]; exact Complex.normSq_pos.mpr ha₀⟩
  have hdiag0 : (∑ a : V, ((d₀ a : ℂ) * (Complex.normSq (v a) : ℂ)).im) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [← Complex.ofReal_mul, Complex.ofReal_im]
  have hmain_pos : 0 < (z none * ∑ a : V, (Complex.normSq (v a) : ℂ)).im := by
    rw [Complex.mul_im, hnorm_sum_im, mul_zero, zero_add]
    exact mul_pos (hz none) hnorm_sum_pos
  have htail_nn : 0 ≤ ∑ i : ι,
      ((c i : ℂ) * z (k i) * (Complex.normSq (∑ a : V, (u i a : ℂ) * v a) : ℂ)).im := by
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add, Complex.ofReal_re,
      Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero]
    exact mul_nonneg (mul_nonneg (hc i) (hz (k i)).le) (Complex.normSq_nonneg _)
  linarith

/-- Logarithmic derivative of a product of linear factors `∏ r ∈ s, (X - C r)`. -/
private theorem eval_derivative_prod_X_sub_C {𝕜 : Type*} [Field 𝕜] (s : Multiset 𝕜) (w : 𝕜)
    (hw : ∀ r ∈ s, w ≠ r) :
    (Polynomial.derivative (s.map fun r => Polynomial.X - Polynomial.C r).prod).eval w /
      (s.map fun r => Polynomial.X - Polynomial.C r).prod.eval w =
      (s.map fun r => (w - r)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have hwa : w - a ≠ 0 := sub_ne_zero.mpr (hw a (Multiset.mem_cons_self a t))
    have hwt : ∀ r ∈ t, w ≠ r := fun r hr => hw r (Multiset.mem_cons_of_mem hr)
    have hprod_ne : (t.map fun r => Polynomial.X - Polynomial.C r).prod.eval w ≠ 0 := by
      rw [Polynomial.eval_multiset_prod]
      intro h0
      obtain ⟨q, hq, hq0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hq0
      exact sub_ne_zero.mpr (hwt r hr) hq0
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, add_div, mul_div_mul_left _ _ hwa, div_mul_cancel_right₀ hprod_ne,
      ih hwt]

/-- Evaluation of the univariate slice `g(w) = P(z[k ↦ w])` and its derivative equals `aeval` of
`P` and `pderiv k P`. -/
private theorem slice_eval_and_deriv {ι : Type*} [DecidableEq ι] (P : MvPolynomial ι ℝ)
    (z : ι → ℂ) (k : ι) :
    let g : Polynomial ℂ := MvPolynomial.aeval
      (Function.update (fun j => Polynomial.C (z j)) k Polynomial.X) P
    (∀ w : ℂ, g.eval w = MvPolynomial.aeval (Function.update z k w) P) ∧
      g.derivative.eval (z k) = MvPolynomial.aeval z (MvPolynomial.pderiv k P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨fun w => by simp, ?_⟩
    simp
  | add p q ihp ihq =>
    refine ⟨fun w => by simp [ihp.1 w, ihq.1 w], ?_⟩
    simp [ihp.2, ihq.2]
  | mul_X p j ihp =>
    have hbase : (MvPolynomial.aeval (Function.update (fun i => Polynomial.C (z i)) k Polynomial.X)
        p).eval (z k) = MvPolynomial.aeval z p := by
      simpa [Function.update_eq_self] using ihp.1 (z k)
    refine ⟨fun w => ?_, ?_⟩
    · by_cases hjk : j = k
      · subst hjk; simp [ihp.1 w]
      · simp [ihp.1 w, hjk]
    · by_cases hjk : j = k
      · subst hjk
        simp only [map_mul, MvPolynomial.aeval_X, Function.update_self, Polynomial.derivative_mul,
          Polynomial.derivative_X, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_X, ihp.2, hbase, Derivation.leibniz, MvPolynomial.pderiv_X_self,
          smul_eq_mul, map_add]
        ring
      · simp only [map_mul, MvPolynomial.aeval_X, Function.update_of_ne hjk,
          Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero,
          Polynomial.eval_mul, Polynomial.eval_C, ihp.2, Derivation.leibniz,
          MvPolynomial.pderiv_X_of_ne hjk, smul_eq_mul, mul_zero, zero_add]
        ring

/-- Differential operator `(1 + c ∂/∂z_k)` preserves real stability for every `c : ℝ`
[Marcus, Spielman, and Srivastava][MarcusSpielmanSrivastava2015]. -/
private theorem isRealStable_add_mul_pderiv {ι : Type*}
    {P : MvPolynomial ι ℝ} (hP : IsRealStable P) (k : ι) (c : ℝ) :
    IsRealStable (P + MvPolynomial.C c * MvPolynomial.pderiv k P) := by
  classical
  intro z hz
  let g : Polynomial ℂ := MvPolynomial.aeval
    (Function.update (fun j => Polynomial.C (z j)) k Polynomial.X) P
  obtain ⟨hg_eval, hg_deriv⟩ := slice_eval_and_deriv P z k
  have hg_zk : g.eval (z k) = MvPolynomial.aeval z P := by
    simpa [Function.update_eq_self] using hg_eval (z k)
  have hval : MvPolynomial.aeval z (P + MvPolynomial.C c * MvPolynomial.pderiv k P) =
      g.eval (z k) + (c : ℂ) * g.derivative.eval (z k) := by
    rw [map_add, map_mul, MvPolynomial.aeval_C, Complex.coe_algebraMap, ← hg_zk, ← hg_deriv]
  rw [hval]
  have hgz_ne : g.eval (z k) ≠ 0 := hg_zk.symm ▸ hP z hz
  by_cases hc : c = 0
  · subst hc; simpa using hgz_ne
  · have hg_ne : g ≠ 0 := fun h => hgz_ne (by simp [h])
    have hroots_im : ∀ r ∈ g.roots, r.im ≤ 0 := by
      intro r hr
      by_contra hpos
      push Not at hpos
      have hroot : g.eval r = 0 := (Polynomial.mem_roots hg_ne).mp hr
      rw [hg_eval r] at hroot
      refine hP (Function.update z k r) (fun j => ?_) hroot
      by_cases hjk : j = k
      · subst hjk; simpa using hpos
      · simpa [hjk] using hz j
    have hfac : Polynomial.C g.leadingCoeff *
        (g.roots.map fun r => Polynomial.X - Polynomial.C r).prod = g :=
      Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits g))
    by_cases hrc : g.roots = 0
    · have hg_const : g = Polynomial.C g.leadingCoeff := by
        simpa [hrc] using hfac.symm
      rw [hg_const, Polynomial.derivative_C, Polynomial.eval_zero, mul_zero, add_zero]
      rw [← hg_const]; exact hgz_ne
    · have hne_r : ∀ r ∈ g.roots, z k ≠ r := fun r hr heq => by
        have := hroots_im r hr; linarith [hz k, congrArg Complex.im heq]
      have hlog : g.derivative.eval (z k) / g.eval (z k) =
          (g.roots.map fun r => (z k - r)⁻¹).sum := by
        have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
        have hderiv : g.derivative.eval (z k) = g.leadingCoeff *
            (Polynomial.derivative (g.roots.map fun r => Polynomial.X - Polynomial.C r).prod).eval
              (z k) := by
          conv_lhs => rw [← hfac]
          simp [Polynomial.derivative_mul]
        have hev : g.eval (z k) = g.leadingCoeff *
            (g.roots.map fun r => Polynomial.X - Polynomial.C r).prod.eval (z k) := by
          conv_lhs => rw [← hfac]
          simp
        rw [hderiv, hev, mul_div_mul_left _ _ hlc]
        exact eval_derivative_prod_X_sub_C g.roots (z k) hne_r
      have him_neg : (g.derivative.eval (z k) / g.eval (z k)).im < 0 := by
        have him_sum : ∀ m : Multiset ℂ, m.sum.im = (m.map Complex.im).sum := fun m => by
          induction m using Multiset.induction_on with
          | empty => simp
          | cons a t ih => simp [ih]
        rw [hlog, him_sum]
        obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hrc
        have hterm_neg : ∀ r ∈ g.roots, ((z k - r)⁻¹).im < 0 := by
          intro r hr
          rw [Complex.inv_im, Complex.sub_im]
          have hnum : 0 < (z k).im - r.im := by linarith [hz k, hroots_im r hr]
          have hden : 0 < Complex.normSq (z k - r) :=
            Complex.normSq_pos.mpr (sub_ne_zero.mpr (hne_r r hr))
          exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
        have hsum_neg : (g.roots.map fun r => ((z k - r)⁻¹).im).sum < 0 := by
          obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hr₀
          rw [ht, Multiset.map_cons, Multiset.sum_cons]
          have ht_le : (t.map fun r => ((z k - r)⁻¹).im).sum ≤ 0 := by
            have hneg : 0 ≤ (t.map fun r => -((z k - r)⁻¹).im).sum :=
              Multiset.sum_nonneg fun y hy => by
                obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
                linarith [hterm_neg r (ht ▸ Multiset.mem_cons_of_mem hr)]
            have hmap : (t.map fun r => -((z k - r)⁻¹).im).sum =
                -((t.map fun r => ((z k - r)⁻¹).im).sum) := by
              clear hneg ht
              induction t using Multiset.induction_on with
              | empty => simp
              | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
            linarith
          linarith [hterm_neg r₀ hr₀]
        simpa [Multiset.map_map] using hsum_neg
      intro hsum0
      have hdiv0 : (1 : ℂ) + (c : ℂ) * (g.derivative.eval (z k) / g.eval (z k)) = 0 := by
        have := congrArg (· / g.eval (z k)) hsum0
        rw [zero_div, add_div, div_self hgz_ne, mul_div_assoc] at this
        exact this
      have him0 := congrArg Complex.im hdiv0
      simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_im,
        Complex.ofReal_re, zero_mul, add_zero, Complex.zero_im] at him0
      exact mul_ne_zero hc him_neg.ne him0

/-- Hurwitz-type root-limit lemma for monic polynomials: if a sequence `qseq : ℕ → ℂ[X]` of monic
degree-`n` polynomials with all roots in `{z : ℂ | z.im ≤ 0}` converges coefficientwise to a real
polynomial `q₀ : ℝ[X]` (mapped to `ℂ`), then `q₀` splits completely over `ℝ`
(`q₀.roots.card = n`). -/
private theorem roots_card_eq_of_tendsto_coeff_im_nonpos {n : ℕ} {qseq : ℕ → Polynomial ℂ}
    {q₀ : Polynomial ℝ} (hqseq_mon : ∀ k, (qseq k).Monic ∧ (qseq k).natDegree = n)
    (hq₀_deg : (q₀.map (algebraMap ℝ ℂ)).natDegree = n)
    (hqseq_im : ∀ k, ∀ r ∈ (qseq k).roots, r.im ≤ 0)
    (hqseq_coeff_tend : ∀ d : ℕ,
      Filter.Tendsto (fun k : ℕ => (qseq k).coeff d) Filter.atTop
        (nhds ((q₀.map (algebraMap ℝ ℂ)).coeff d))) :
    q₀.roots.card = n := by
  have hqseq_tend_eval (x : ℂ) :
      Filter.Tendsto (fun k : ℕ => (qseq k).eval x) Filter.atTop
        (nhds ((q₀.map (algebraMap ℝ ℂ)).eval x)) := by
    have hsum_k (k : ℕ) : (qseq k).eval x = ∑ d ∈ Finset.range (n + 1), (qseq k).coeff d * x ^ d :=
      Polynomial.eval_eq_sum_range' (p := qseq k) (n := n + 1) (by rw [(hqseq_mon k).2]; omega) x
    simp_rw [hsum_k]
    rw [Polynomial.eval_eq_sum_range' (p := q₀.map (algebraMap ℝ ℂ)) (n := n + 1)
      (by rw [hq₀_deg]; omega) x]
    exact tendsto_finsetSum _ fun d _ => (hqseq_coeff_tend d).mul_const (x ^ d)
  have hR_coeff (d : ℕ) : ∃ B : NNReal, ∀ k : ℕ, ‖(qseq k).coeff d‖₊ ≤ B := by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hqseq_coeff_tend d)).subset_closedBall 0
    exact ⟨⟨max C 0, le_max_right _ _⟩, fun k => by
      change ‖(qseq k).coeff d‖ ≤ max C 0
      exact (mem_closedBall_zero_iff.mp (hC ⟨k, rfl⟩)).trans (le_max_left _ _)⟩
  choose B hBbound using hR_coeff
  let R : NNReal := (Finset.range n).sup B + 1
  have hroots_seq (k : ℕ) : ∃ f : Fin n → ℂ,
      (∀ i, (f i).im ≤ 0) ∧ (∀ i, ‖f i‖ ≤ R) ∧
      qseq k = ∏ i : Fin n, (Polynomial.X - Polynomial.C (f i)) := by
    have hcard : (qseq k).roots.card = n :=
      (hqseq_mon k).2 ▸ Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits (qseq k))
    let f : Fin n → ℂ := fun i =>
      (qseq k).roots.toList[i.val]'(by rw [Multiset.length_toList]; omega)
    have hms : Multiset.ofList (List.ofFn f) = (qseq k).roots := by
      have hlist : List.ofFn f = (qseq k).roots.toList :=
        List.ext_getElem (by simp [hcard]) fun _ _ _ => by simp [f]
      rw [hlist, Multiset.coe_toList]
    have hf_mem (i : Fin n) : f i ∈ (qseq k).roots :=
      hms ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    refine ⟨f, fun i => hqseq_im k (f i) (hf_mem i), fun i => ?_, ?_⟩
    · have hlt := Polynomial.IsRoot.norm_lt_cauchyBound (hqseq_mon k).1.ne_zero
        ((Polynomial.mem_roots (hqseq_mon k).1.ne_zero).mp (hf_mem i))
      have hcb : (qseq k).cauchyBound ≤ R := by
        simp only [Polynomial.cauchyBound, (hqseq_mon k).1.leadingCoeff, nnNorm_one, div_one,
          (hqseq_mon k).2, R, add_le_add_iff_right]
        exact Finset.sup_le fun d hd => (hBbound d k).trans (Finset.le_sup hd)
      exact_mod_cast hlt.le.trans hcb
    · have hfac := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
        (hqseq_mon k).1 (hcard.trans (hqseq_mon k).2.symm)
      rw [← hfac, ← hms, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.ofFn_eq_map,
        ← Fin.prod_univ_def]
      rfl
  choose f hf_im hf_norm hf_prod using hroots_seq
  obtain ⟨g, -, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_univ_pi fun _ : Fin n => isCompact_closedBall (0 : ℂ) R).tendsto_subseq
      (fun k i _ => by simpa [Metric.mem_closedBall, dist_zero_right] using hf_norm k i)
  have hg_im_le (i : Fin n) : (g i).im ≤ 0 :=
    le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp
      ((tendsto_pi_nhds.mp hφ_tend) i)) (Filter.Eventually.of_forall fun k => hf_im (φ k) i)
  have hq₀_facC : q₀.map (algebraMap ℝ ℂ) = ∏ i : Fin n, (Polynomial.X - Polynomial.C (g i)) := by
    refine Polynomial.funext fun x => tendsto_nhds_unique
      ((hqseq_tend_eval x).comp hφ_mono.tendsto_atTop) ?_
    have hprod : Filter.Tendsto (fun k : ℕ => ∏ i : Fin n, (x - f (φ k) i)) Filter.atTop
        (nhds (∏ i : Fin n, (x - g i))) :=
      tendsto_finsetProd Finset.univ fun i _ =>
        (tendsto_const_nhds (x := x)).sub ((tendsto_pi_nhds.mp hφ_tend) i)
    simpa [Function.comp_def, hf_prod, Polynomial.eval_prod] using hprod
  have hg_im_zero (i : Fin n) : (g i).im = 0 := by
    have hroot : (q₀.map (algebraMap ℝ ℂ)).eval (g i) = 0 := by
      rw [hq₀_facC, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hconj : (q₀.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ (g i)) = 0 := by
      have hhom := Polynomial.hom_eval₂ q₀ (algebraMap ℝ ℂ) (starRingEnd ℂ) (g i)
      have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ :=
        RingHom.ext fun _ => by simp
      rw [Polynomial.eval_map, ← hcomp, ← hhom, ← Polynomial.eval_map, hroot, map_zero]
    rw [hq₀_facC, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hconj
    obtain ⟨j, -, hj⟩ := hconj
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
    have hge : 0 ≤ (g i).im := by
      have := hg_im_le j
      rw [← hj, Complex.conj_im] at this
      linarith
    exact le_antisymm (hg_im_le i) hge
  have hq₀_facR : q₀ = ∏ i : Fin n, (Polynomial.X - Polynomial.C (g i).re) := by
    refine Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective ?_
    rw [hq₀_facC, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]
    congr 2
    exact Complex.ext (by simp) (by simp [hg_im_zero i])
  rw [hq₀_facR, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
  simp [Polynomial.roots_X_sub_C]

/-- Evaluating all auxiliary variables `some i` of a real-stable polynomial `Q` at `0` yields a
real-rooted univariate polynomial (via `roots_card_eq_of_tendsto_coeff_im_nonpos`). -/
private theorem splits_of_isRealStable_eval_zero {ι : Type*}
    {Q : MvPolynomial (Option ι) ℝ} (hQ : IsRealStable Q) {n : ℕ}
    (hmon : ∀ w_aux : ι → ℂ,
      let q : Polynomial ℂ := MvPolynomial.aeval (R := ℝ)
        (Option.elim' Polynomial.X (fun i => Polynomial.C (w_aux i))) Q
      q.Monic ∧ q.natDegree = n) :
    let q₀ : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C
      (Option.elim' Polynomial.X (fun _ => 0)) Q
    q₀.roots.card = n := by
  intro q₀
  have hI_tend : Filter.Tendsto (fun k : ℕ => Complex.I / ((k : ℂ) + 1)) Filter.atTop (nhds 0) := by
    have hre : Filter.Tendsto (fun k : ℕ => (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ))
        Filter.atTop (nhds ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have hmul := (tendsto_const_nhds (x := Complex.I)).mul hre
    simp only [mul_zero, Complex.ofReal_zero] at hmul
    refine hmul.congr fun k => ?_
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_natCast]
    ring
  have hq₀_map : q₀.map (algebraMap ℝ ℂ) =
      MvPolynomial.aeval (R := ℝ)
        (Option.elim' Polynomial.X (fun _ : ι => (0 : Polynomial ℂ))) Q := by
    change (Polynomial.mapAlgHom (Algebra.ofId ℝ ℂ))
      (MvPolynomial.aeval (Option.elim' Polynomial.X (fun _ : ι => (0 : Polynomial ℝ))) Q) = _
    rw [← AlgHom.comp_apply]
    exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun j => by cases j <;> simp) Q
  let qseq : ℕ → Polynomial ℂ := fun k =>
    MvPolynomial.aeval (R := ℝ)
      (Option.elim' Polynomial.X (fun _ : ι => Polynomial.C (Complex.I / ((k : ℂ) + 1)))) Q
  have hqseq_mon (k : ℕ) : (qseq k).Monic ∧ (qseq k).natDegree = n :=
    hmon (fun _ => Complex.I / ((k : ℂ) + 1))
  have hq₀_deg : (q₀.map (algebraMap ℝ ℂ)).natDegree = n := by
    have h0 := (hmon (fun _ => 0)).2
    simp only [Polynomial.C_0] at h0
    rw [hq₀_map, h0]
  have hqseq_im : ∀ k, ∀ r ∈ (qseq k).roots, r.im ≤ 0 := fun k r hr => by
    by_contra hpos
    push Not at hpos
    have hroot : (qseq k).eval r = 0 := (Polynomial.mem_roots (hqseq_mon k).1.ne_zero).mp hr
    have heval : (qseq k).eval r =
        MvPolynomial.aeval (R := ℝ)
          (Option.elim' r (fun _ : ι => Complex.I / ((k : ℂ) + 1))) Q := by
      change (Polynomial.aeval r).restrictScalars ℝ (qseq k) = _
      rw [← AlgHom.comp_apply]
      exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun j => by cases j <;> simp) Q
    rw [heval] at hroot
    refine hQ (Option.elim' r (fun _ => Complex.I / ((k : ℂ) + 1))) (fun j => ?_) hroot
    cases j with
    | none => exact hpos
    | some _ =>
      have hdiv : (Complex.I / ((k : ℂ) + 1)).im = 1 / ((k : ℝ) + 1) := by
        rw [show (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im,
          Complex.I_im]
      simp only [Option.elim'_some, hdiv]
      positivity
  have hqseq_coeff_tend : ∀ d : ℕ,
      Filter.Tendsto (fun k : ℕ => (qseq k).coeff d) Filter.atTop
        (nhds ((q₀.map (algebraMap ℝ ℂ)).coeff d)) := by
    rw [hq₀_map]
    have hP : ∀ P : MvPolynomial (Option ι) ℝ, ∀ d : ℕ,
        Filter.Tendsto (fun k : ℕ => (MvPolynomial.aeval (R := ℝ)
          (Option.elim' Polynomial.X
            (fun _ : ι => Polynomial.C (Complex.I / ((k : ℂ) + 1)))) P).coeff d)
          Filter.atTop
          (nhds ((MvPolynomial.aeval (R := ℝ)
            (Option.elim' Polynomial.X (fun _ : ι => (0 : Polynomial ℂ))) P).coeff d)) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C _ => intro d; simp
      | add _ _ ihp ihq => intro d; simpa [Polynomial.coeff_add] using (ihp d).add (ihq d)
      | mul_X _ j ihp =>
        intro d
        cases j with
        | none =>
          cases d with
          | zero => simp
          | succ d' => simpa [Polynomial.coeff_mul_X] using ihp d'
        | some _ => simpa [Polynomial.coeff_mul_C] using (ihp d).mul hI_tend
    exact hP Q
  exact roots_card_eq_of_tendsto_coeff_im_nonpos hqseq_mon hq₀_deg hqseq_im hqseq_coeff_tend

/-- Exact expansion of the `k`-th coefficient of `det(M + X • D)` over any commutative ring `R`. -/
private theorem coeff_det_add_X_smul {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M D : Matrix V V R) (k : ℕ) :
    (M.map Polynomial.C + (Polynomial.X : Polynomial R) • D.map Polynomial.C).det.coeff k =
      ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
        ∑ σ : Equiv.Perm V,
          (Equiv.Perm.sign σ : R) * (∏ i ∈ S, D (σ i) i) * (∏ i ∈ Sᶜ, M (σ i) i) := by
  rw [Matrix.det_apply]
  change (Polynomial.lcoeff R k) (∑ σ : Equiv.Perm V, _) = _
  rw [map_sum]
  have hterm : ∀ σ : Equiv.Perm V,
      ((Equiv.Perm.sign σ • ∏ i : V,
        (M.map Polynomial.C +
          (Polynomial.X : Polynomial R) • D.map Polynomial.C) (σ i) i).coeff k) =
      ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
        (Equiv.Perm.sign σ : R) * (∏ i ∈ S, D (σ i) i) * (∏ i ∈ Sᶜ, M (σ i) i) := by
    intro σ
    have hprod : ∏ i : V,
          (M.map Polynomial.C + (Polynomial.X : Polynomial R) • D.map Polynomial.C) (σ i) i =
        ∑ S ∈ (Finset.univ : Finset V).powerset,
          Polynomial.X ^ S.card *
            Polynomial.C ((∏ i ∈ S, D (σ i) i) * (∏ i ∈ Sᶜ, M (σ i) i)) := by
      have h1 : ∏ i : V,
            (M.map Polynomial.C + (Polynomial.X : Polynomial R) • D.map Polynomial.C) (σ i) i =
          ∏ i : V, (Polynomial.X * Polynomial.C (D (σ i) i) + Polynomial.C (M (σ i) i)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, add_comm]
      rw [h1, Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, map_mul, map_prod, map_prod, mul_assoc]
      rfl
    rw [hprod, Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
    have hsum : (∑ S ∈ (Finset.univ : Finset V).powerset,
        Polynomial.X ^ S.card *
          Polynomial.C ((∏ i ∈ S, D (σ i) i) * (∏ i ∈ Sᶜ, M (σ i) i))).coeff k =
        ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
          (∏ i ∈ S, D (σ i) i) * (∏ i ∈ Sᶜ, M (σ i) i) := by
      change (Polynomial.lcoeff R k) _ = _
      rw [map_sum, Finset.powersetCard_eq_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      change (Polynomial.X ^ S.card * Polynomial.C _).coeff k = _
      rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
      by_cases hS : S.card = k
      · simp [hS]
      · simp [hS, Ne.symm hS]
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  change ∑ σ : Equiv.Perm V,
    (Equiv.Perm.sign σ • ∏ i : V,
      (M.map Polynomial.C + (Polynomial.X : Polynomial R) • D.map Polynomial.C) (σ i) i).coeff k = _
  simp_rw [hterm]
  exact Finset.sum_comm

/-- For any rank-1 matrix `vecMulVec a b` over a ring where `2` is non-zero-divisor (e.g., an
`ℝ`-algebra), every coefficient of `det(M + X • a bᵀ)` of degree `k ≥ 2` vanishes. -/
private theorem coeff_det_add_X_smul_rankOne_eq_zero {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℝ R] (M : Matrix V V R) (a b : V → R) {k : ℕ} (hk : 2 ≤ k) :
    (M.map Polynomial.C +
      (Polynomial.X : Polynomial R) • (Matrix.vecMulVec a b).map Polynomial.C).det.coeff k =
      0 := by
  rw [coeff_det_add_X_smul]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hcard : 1 < S.card := by
    have := (Finset.mem_powersetCard.mp hS).2
    omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hcard
  let τ : Equiv.Perm V := Equiv.swap i₁ i₂
  have hneg : ∑ σ : Equiv.Perm V,
      (Equiv.Perm.sign σ : R) * (∏ i ∈ S, Matrix.vecMulVec a b (σ i) i) *
        (∏ i ∈ Sᶜ, M (σ i) i) =
      -(∑ σ : Equiv.Perm V,
        (Equiv.Perm.sign σ : R) * (∏ i ∈ S, Matrix.vecMulVec a b (σ i) i) *
          (∏ i ∈ Sᶜ, M (σ i) i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
    have hsgn : (Equiv.Perm.sign (σ * τ) : R) = -(Equiv.Perm.sign σ : R) := by
      rw [map_mul, Equiv.Perm.sign_swap hne]
      simp
    have hprodS : ∏ i ∈ S, Matrix.vecMulVec a b ((σ * τ) i) i =
        ∏ i ∈ S, Matrix.vecMulVec a b (σ i) i := by
      have hτS : ∀ i ∈ S, τ i ∈ S := fun i hi => by
        by_cases h1 : i = i₁
        · subst h1
          simpa [τ] using hi₂
        · by_cases h2 : i = i₂
          · subst h2
            simpa [τ] using hi₁
          · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp only [Matrix.vecMulVec_apply, Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_bij (fun i _ => τ i) hτS (fun _ _ _ _ h => τ.injective h)
        (fun j hj => ⟨τ j, hτS j hj, by simp [τ]⟩) (fun _ _ => rfl)
    have hprodC : ∏ i ∈ Sᶜ, M ((σ * τ) i) i = ∏ i ∈ Sᶜ, M (σ i) i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hiS : i ∉ S := Finset.mem_compl.mp hi
      have h1 : i ≠ i₁ := fun h => hiS (h ▸ hi₁)
      have h2 : i ≠ i₂ := fun h => hiS (h ▸ hi₂)
      simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
    change (Equiv.Perm.sign σ : R) * (∏ i ∈ S, Matrix.vecMulVec a b (σ i) i) *
      (∏ i ∈ Sᶜ, M (σ i) i) =
      -((Equiv.Perm.sign (σ * τ) : R) * (∏ i ∈ S, Matrix.vecMulVec a b ((σ * τ) i) i) *
        (∏ i ∈ Sᶜ, M ((σ * τ) i) i))
    rw [hsgn, hprodS, hprodC]
    ring
  set T : R := ∑ σ : Equiv.Perm V,
    (Equiv.Perm.sign σ : R) * (∏ i ∈ S, Matrix.vecMulVec a b (σ i) i) *
      (∏ i ∈ Sᶜ, M (σ i) i)
  have h2 : algebraMap ℝ R 2 * T = 0 := by
    have h2eq : algebraMap ℝ R 2 = (1 : R) + 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]
    rw [h2eq, add_mul, one_mul]
    calc T + T = T + -T := by rw [← hneg]
      _ = 0 := add_neg_cancel T
  have hinv : algebraMap ℝ R (2⁻¹ : ℝ) * algebraMap ℝ R 2 = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), map_one]
  calc T = 1 * T := (one_mul T).symm
    _ = algebraMap ℝ R (2⁻¹ : ℝ) * (algebraMap ℝ R 2 * T) := by rw [← hinv, mul_assoc]
    _ = 0 := by rw [h2, mul_zero]

private theorem coeff_zero_det_add_X_smul {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M B : Matrix V V R) :
    (M.map Polynomial.C +
      (Polynomial.X : Polynomial R) • B.map Polynomial.C).det.coeff 0 = M.det := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change Polynomial.evalRingHom 0 _ = M.det
  rw [RingHom.map_det]
  congr 1; ext i j; simp

/-- Rank-1 matrix determinant identity: `(M + a bᵀ).det = M.det + [X¹] det(M + X • a bᵀ)`. -/
private theorem det_add_rankOne_eq {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℝ R] (M : Matrix V V R) (a b : V → R) :
    (M + Matrix.vecMulVec a b).det =
      M.det +
        (M.map Polynomial.C +
          (Polynomial.X : Polynomial R) • (Matrix.vecMulVec a b).map Polynomial.C).det.coeff 1 := by
  let P : Polynomial R :=
    (M.map Polynomial.C +
      (Polynomial.X : Polynomial R) • (Matrix.vecMulVec a b).map Polynomial.C).det
  have hP0 : P.coeff 0 = M.det := coeff_zero_det_add_X_smul M (Matrix.vecMulVec a b)
  have hP1 : P.eval 1 = (M + Matrix.vecMulVec a b).det := by
    change Polynomial.evalRingHom 1 P = _
    rw [show P = _ from rfl, RingHom.map_det]
    congr 1; ext i j; simp
  have hdeg : P.natDegree < 2 := by
    by_contra hge
    push Not at hge
    have hlc : P.coeff P.natDegree ≠ 0 := by
      intro hz
      have hP0' : P = 0 := Polynomial.leadingCoeff_eq_zero.mp hz
      rw [hP0'] at hge
      simp at hge
    exact hlc (coeff_det_add_X_smul_rankOne_eq_zero M a b hge)
  rw [← hP1, Polynomial.eval_eq_sum_range' hdeg]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    mul_one, pow_one, hP0, P]

/-- Key rank-1 mixed-characteristic step: for any two rank-1 matrices `B₁ = a₁ b₁ᵀ` and
`B₂ = a₂ b₂ᵀ` and `t : R`, the `0`-th plus `1`-st coefficients of
`det(M + X • ((1 - t) • B₁ + t • B₂))` equal `(1 - t) * (M + B₁).det + t * (M + B₂).det`. -/
private theorem coeff0_add_coeff1_det_convex_rankOne {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℝ R] (M : Matrix V V R) (a₁ b₁ a₂ b₂ : V → R) (t : R) :
    let B₁ := Matrix.vecMulVec a₁ b₁
    let B₂ := Matrix.vecMulVec a₂ b₂
    let P := (M.map Polynomial.C +
      (Polynomial.X : Polynomial R) • (((1 - t) • B₁ + t • B₂).map Polynomial.C)).det
    P.coeff 0 + P.coeff 1 = (1 - t) * (M + B₁).det + t * (M + B₂).det := by
  intro B₁ B₂ P
  have hP0 : P.coeff 0 = M.det := coeff_zero_det_add_X_smul M ((1 - t) • B₁ + t • B₂)
  have hlin : P.coeff 1 =
      (1 - t) * (M.map Polynomial.C +
        (Polynomial.X : Polynomial R) • B₁.map Polynomial.C).det.coeff 1 +
      t * (M.map Polynomial.C +
        (Polynomial.X : Polynomial R) • B₂.map Polynomial.C).det.coeff 1 := by
    simp only [P, coeff_det_add_X_smul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Finset.prod_singleton, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hP0, hlin, det_add_rankOne_eq M a₁ b₁, det_add_rankOne_eq M a₂ b₂]
  ring

/-- Rank-1 edge vector associated to an edge `e ∈ G.edgeFinset` and sign `b : Bool`
(`false ↦ e_u - e_v`, `true ↦ e_u + e_v`). -/
private noncomputable def edgeVec {V : Type*} [DecidableEq V] (e : Sym2 V) (b : Bool) :
    V → ℝ :=
  if b then Pi.single e.out.fst 1 + Pi.single e.out.snd 1
  else Pi.single e.out.fst 1 - Pi.single e.out.snd 1

/-- Rank-1 edge matrix `(edgeVec e b)(edgeVec e b)ᵀ`. -/
private noncomputable def edgeMat {V : Type*} [DecidableEq V] (e : Sym2 V) (b : Bool) :
    Matrix V V ℝ :=
  Matrix.vecMulVec (edgeVec e b) (edgeVec e b)

/-- Regularity-free edge-Laplacian identity: summing the signed rank-1 edge matrices of any simple
graph `G` yields `diag(deg G) - signedAdjMatrix G s`. -/
private theorem sum_edgeMat_eq_degDiag_sub_signedAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sym2 V → Bool) :
    ∑ e : {e : Sym2 V // e ∈ G.edgeFinset}, edgeMat e.val (s e.val) =
      Matrix.diagonal (fun v => (G.degree v : ℝ)) - signedAdjMatrix G s := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    signedAdjMatrix, Matrix.of_apply, edgeMat, Matrix.vecMulVec_apply]
  have hout : ∀ e : {e : Sym2 V // e ∈ G.edgeFinset}, s(e.val.out.fst, e.val.out.snd) = e.val ∧
      e.val.out.fst ≠ e.val.out.snd := by
    intro e
    have hmem : e.val ∈ G.edgeSet := G.mem_edgeFinset.mp e.property
    have hmk : s(e.val.out.fst, e.val.out.snd) = e.val := Quot.out_eq e.val
    refine ⟨hmk, ?_⟩
    rw [← hmk] at hmem
    exact G.ne_of_adj hmem
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, G.loopless.irrefl, sub_zero]
    have hterm : ∀ e : {e : Sym2 V // e ∈ G.edgeFinset},
        edgeVec e.val (s e.val) x * edgeVec e.val (s e.val) x = if x ∈ e.val then (1 : ℝ) else 0 :=
            by
      intro e
      obtain ⟨hmk, hne⟩ := hout e
      have hmem : x ∈ e.val ↔ x = e.val.out.fst ∨ x = e.val.out.snd := by
        conv_lhs => rw [← hmk]
        exact Sym2.mem_iff
      by_cases hx1 : x = e.val.out.fst
      · have hxe : x ∈ e.val := hmem.mpr (Or.inl hx1)
        simp only [hxe, ↓reduceIte]
        cases s e.val <;> simp [edgeVec, hx1, Pi.add_apply, Pi.sub_apply, hne]
      · by_cases hx2 : x = e.val.out.snd
        · have hxe : x ∈ e.val := hmem.mpr (Or.inr hx2)
          simp only [hxe, ↓reduceIte]
          cases s e.val <;> simp [edgeVec, hx2, Pi.add_apply, Pi.sub_apply, Ne.symm hne]
        · have hxe : x ∉ e.val := fun h => (hmem.mp h).elim hx1 hx2
          simp only [hxe, ↓reduceIte]
          cases s e.val <;> simp [edgeVec, Pi.add_apply, Pi.sub_apply, hx1, hx2]
    simp_rw [hterm]
    rw [Finset.sum_coe_sort G.edgeFinset (fun e => if x ∈ e then (1 : ℝ) else 0),
      Finset.sum_boole]
    have hcard : (G.edgeFinset.filter fun e => x ∈ e).card = G.degree x := by
      rw [← G.card_incidenceFinset_eq_degree x]
      congr 1; ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_incidenceFinset, G.mem_edgeFinset]
      exact Iff.rfl
    rw [hcard]
  · simp only [hxy, ↓reduceIte, zero_sub]
    have hterm : ∀ e : {e : Sym2 V // e ∈ G.edgeFinset},
        edgeVec e.val (s e.val) x * edgeVec e.val (s e.val) y =
          if e.val = s(x, y) then -(if s s(x, y) then (-1 : ℝ) else 1) else 0 := by
      intro e
      obtain ⟨hmk, hne⟩ := hout e
      have heq_iff : e.val = s(x, y) ↔
          (x = e.val.out.fst ∧ y = e.val.out.snd) ∨ (x = e.val.out.snd ∧ y = e.val.out.fst) := by
        conv_lhs => rw [← hmk]
        rw [Sym2.eq_iff]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨h1.symm, h2.symm⟩
          · exact Or.inr ⟨h2.symm, h1.symm⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨h1.symm, h2.symm⟩
          · exact Or.inr ⟨h2.symm, h1.symm⟩
      by_cases heq : e.val = s(x, y)
      · simp only [heq, ↓reduceIte]
        rcases heq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [← heq]
          cases s e.val <;> simp [edgeVec, Pi.add_apply, Pi.sub_apply, hxy, Ne.symm hxy]
        · rw [← heq]
          cases s e.val <;> simp [edgeVec, Pi.add_apply, Pi.sub_apply, hxy, Ne.symm hxy]
      · simp only [heq, ↓reduceIte]
        have hnot := mt heq_iff.mpr heq
        push Not at hnot
        have h1 : x ≠ e.val.out.fst ∨ y ≠ e.val.out.snd := by
          by_contra hc; push Not at hc; exact hnot.left hc.left hc.right
        have h2 : x ≠ e.val.out.snd ∨ y ≠ e.val.out.fst := by
          by_contra hc; push Not at hc; exact hnot.right hc.left hc.right
        by_cases hx1 : x = e.val.out.fst
        · subst hx1
          have hy2 : y ≠ e.val.out.snd := h1.resolve_left (not_not.mpr rfl)
          cases s e.val <;> simp [edgeVec, Pi.add_apply, Pi.sub_apply, hne, hy2, Ne.symm hxy]
        · by_cases hx2 : x = e.val.out.snd
          · subst hx2
            have hy1 : y ≠ e.val.out.fst := h2.resolve_left (not_not.mpr rfl)
            cases s e.val <;>
              simp [edgeVec, Pi.add_apply, Pi.sub_apply, Ne.symm hne, hy1, Ne.symm hxy]
          · cases s e.val <;> simp [edgeVec, Pi.add_apply, Pi.sub_apply, hx1, hx2]
    simp_rw [hterm]
    rw [Finset.sum_coe_sort G.edgeFinset
      (fun e => if e = s(x, y) then -(if s s(x, y) then (-1 : ℝ) else 1) else 0)]
    by_cases hadj : G.Adj x y
    · have hmem : s(x, y) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
      rw [Finset.sum_ite_eq' G.edgeFinset s(x, y)]
      simp only [hmem, hadj, ↓reduceIte]
    · have hmem : s(x, y) ∉ G.edgeFinset := fun h => hadj (G.mem_edgeFinset.mp h)
      rw [Finset.sum_ite_eq' G.edgeFinset s(x, y)]
      simp only [hmem, hadj, ↓reduceIte, neg_zero]

/-- Convex combination of the two rank-one edge matrices for a single edge. -/
private noncomputable def mixedCmat {V E : Type*} [DecidableEq V]
    (edge : E → Sym2 V) (t : E → ℝ) (e : E) : Matrix V V ℝ :=
  (1 - t e) • edgeMat (edge e) false + t e • edgeMat (edge e) true

/-- Base matrix `X_none · I - diag(d₀) + ∑ e, X_{some e} · mixedCmat e` for the mixed
characteristic polynomial construction. -/
private noncomputable def mixedBaseMat {V E : Type*} [Fintype E] [DecidableEq V]
    (d₀ : V → ℝ) (edge : E → Sym2 V) (t : E → ℝ) : Matrix V V (MvPolynomial (Option E) ℝ) :=
  (MvPolynomial.X none : MvPolynomial (Option E) ℝ) •
      (1 : Matrix V V (MvPolynomial (Option E) ℝ)) -
    (Matrix.diagonal d₀).map MvPolynomial.C +
    ∑ e : E, (MvPolynomial.X (some e) : MvPolynomial (Option E) ℝ) •
      (mixedCmat edge t e).map MvPolynomial.C

/-- Single differential operator `P ↦ P + ∂/∂X_{some e} P`. -/
private noncomputable def mixedStepOp {E : Type*} (e : E)
    (P : MvPolynomial (Option E) ℝ) : MvPolynomial (Option E) ℝ :=
  P + MvPolynomial.pderiv (some e) P

private lemma not_lt_succ_of_not_lt_of_ne {E : Type*} [Fintype E]
    (eEquiv : Fin (Fintype.card E) ≃ E) {j : ℕ} (hj : j < Fintype.card E) {e : E}
    (hlt : ¬((eEquiv.symm e).val < j)) (hne : e ≠ eEquiv ⟨j, hj⟩) :
    ¬((eEquiv.symm e).val < j + 1) := by
  intro h1
  have hval : (eEquiv.symm e).val = j := by omega
  exact hne (by
    have hfin : eEquiv.symm e = ⟨j, hj⟩ := Fin.ext hval
    simpa using congrArg eEquiv hfin)

/-- Iterated application of `1 + ∂/∂X_{some e}` over the first `k` edges. -/
private noncomputable def mixedPiter {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (d₀ : V → ℝ) (edge : E → Sym2 V)
    (eEquiv : Fin (Fintype.card E) ≃ E) (t : E → ℝ) : ℕ → MvPolynomial (Option E) ℝ
  | 0 => (mixedBaseMat d₀ edge t).det
  | j + 1 =>
    if h : j < Fintype.card E then
      mixedStepOp (eEquiv ⟨j, h⟩) (mixedPiter d₀ edge eEquiv t j)
    else mixedPiter d₀ edge eEquiv t j

/-- Algebra endomorphism zeroing the first `k` edge variables `eEquiv 0, ..., eEquiv (k - 1)`. -/
private noncomputable def mixedZeroPre {E : Type*} [Fintype E]
    (eEquiv : Fin (Fintype.card E) ≃ E) (k : ℕ) :
    MvPolynomial (Option E) ℝ →ₐ[ℝ] MvPolynomial (Option E) ℝ :=
  MvPolynomial.aeval fun v => match v with
    | none => MvPolynomial.X none
    | some e => if (eEquiv.symm e).val < k then 0 else MvPolynomial.X (some e)

/-- Partially-evaluated matrix after resolving the first `k` edges to signs `s : Fin k → Bool`. -/
private noncomputable def mixedPartialMat {V E : Type*} [Fintype E] [DecidableEq V]
    (d₀ : V → ℝ) (edge : E → Sym2 V) (eEquiv : Fin (Fintype.card E) ≃ E) (t : E → ℝ)
    {k : ℕ} (hk : k ≤ Fintype.card E) (s : Fin k → Bool) :
    Matrix V V (MvPolynomial (Option E) ℝ) :=
  (MvPolynomial.X none : MvPolynomial (Option E) ℝ) •
      (1 : Matrix V V (MvPolynomial (Option E) ℝ)) -
    (Matrix.diagonal d₀).map MvPolynomial.C +
    (∑ i : Fin k, (edgeMat (edge (eEquiv ⟨i.val, by omega⟩)) (s i)).map MvPolynomial.C) +
    (∑ e : E, if (eEquiv.symm e).val < k then 0
      else (MvPolynomial.X (some e) : MvPolynomial (Option E) ℝ) •
        (mixedCmat edge t e).map MvPolynomial.C)

private lemma mixedPiter_isRealStable {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (d₀ : V → ℝ) (edge : E → Sym2 V)
    (eEquiv : Fin (Fintype.card E) ≃ E) (t : E → ℝ)
    (ht0 : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (k : ℕ) :
    IsRealStable (mixedPiter d₀ edge eEquiv t k) := by
  induction k with
  | zero =>
    let idx_c : E × Bool → ℝ := fun p => if p.2 then t p.1 else 1 - t p.1
    let idx_u : E × Bool → V → ℝ := fun p => edgeVec (edge p.1) p.2
    let idx_k : E × Bool → Option E := fun p => some p.1
    have hc_nn : ∀ p : E × Bool, 0 ≤ idx_c p := fun ⟨e, b⟩ => by
      cases b
      · exact sub_nonneg.mpr (ht1 e)
      · exact ht0 e
    have hM₀_eq : mixedBaseMat d₀ edge t =
        (MvPolynomial.X none : MvPolynomial (Option E) ℝ) •
            (1 : Matrix V V (MvPolynomial (Option E) ℝ)) -
          (Matrix.diagonal d₀).map MvPolynomial.C +
        ∑ p : E × Bool, (MvPolynomial.C (idx_c p) * MvPolynomial.X (idx_k p) :
            MvPolynomial (Option E) ℝ) •
          Matrix.vecMulVec (fun a => (MvPolynomial.C (idx_u p a) : MvPolynomial (Option E) ℝ))
            (fun a => (MvPolynomial.C (idx_u p a) : MvPolynomial (Option E) ℝ)) := by
      apply Matrix.ext
      intro a b
      simp only [mixedBaseMat, mixedCmat, edgeMat, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool, idx_c, idx_u, idx_k, map_add,
        map_mul]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [ite_true, Bool.false_eq_true, ite_false, map_sub, map_one]
      ring
    change IsRealStable (mixedBaseMat d₀ edge t).det
    rw [hM₀_eq]
    exact isRealStable_det_diag_sub_add_rankOne d₀ idx_c hc_nn idx_u idx_k
  | succ j ih =>
    simp only [mixedPiter]
    split_ifs with hj
    · simpa [mixedStepOp] using
        isRealStable_add_mul_pderiv ih (some (eEquiv ⟨j, hj⟩)) 1
    · exact ih

/-- Partial differentiation with respect to an auxiliary variable `some e` commutes with taking the
`r`-th polynomial coefficient in the main variable `none` under `MvPolynomial.optionEquivLeft`. -/
private theorem optionEquivLeft_pderiv_coeff {E : Type*} (e : E)
    (P : MvPolynomial (Option E) ℝ) (r : ℕ) :
    ((MvPolynomial.optionEquivLeft ℝ E) (MvPolynomial.pderiv (some e) P)).coeff r =
      MvPolynomial.pderiv e (((MvPolynomial.optionEquivLeft ℝ E) P).coeff r) := by
  classical
  let toPoly : MvPolynomial (Option E) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial E ℝ) :=
    MvPolynomial.optionEquivLeft ℝ E
  change (toPoly (MvPolynomial.pderiv (some e) P)).coeff r =
    MvPolynomial.pderiv e ((toPoly P).coeff r)
  induction P using MvPolynomial.induction_on generalizing r with
  | C a =>
    have hc : toPoly (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
      simp [toPoly]
    rw [MvPolynomial.pderiv_C, map_zero, Polynomial.coeff_zero, hc, Polynomial.coeff_C]
    split_ifs <;> simp
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.coeff_add, ihp r, ihq r]
  | mul_X p j ihp =>
    cases j with
    | none =>
      have hX : toPoly (MvPolynomial.X (none : Option E)) = Polynomial.X := by
        simp [toPoly]
      rw [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (Option.some_ne_none e).symm,
        smul_zero, zero_add, smul_eq_mul, mul_comm, map_mul, map_mul, hX]
      cases r with
      | zero => simp
      | succ r' => simp [Polynomial.coeff_mul_X, ihp r']
    | some e' =>
      have hX : toPoly (MvPolynomial.X (some e')) = Polynomial.C (MvPolynomial.X e') := by
        simp [toPoly]
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul, hX,
        Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, ihp r,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      by_cases hee' : e = e'
      · subst hee'
        have h1 : toPoly (MvPolynomial.pderiv (some e) (MvPolynomial.X (some e))) = 1 := by
          simp [toPoly]
        rw [h1, mul_one, MvPolynomial.pderiv_X_self, mul_one]
      · have h0 : MvPolynomial.pderiv (some e) (MvPolynomial.X (some e') :
            MvPolynomial (Option E) ℝ) = 0 :=
          MvPolynomial.pderiv_X_of_ne (fun h => hee' (Option.some.inj h).symm)
        rw [h0, map_zero, mul_zero, Polynomial.coeff_zero, zero_add,
          MvPolynomial.pderiv_X_of_ne (Ne.symm hee'), mul_zero, zero_add]

private lemma mixedPiter_monic_deg {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (d₀ : V → ℝ) (edge : E → Sym2 V)
    (eEquiv : Fin (Fintype.card E) ≃ E) (t : E → ℝ) (k : ℕ) :
    ((MvPolynomial.optionEquivLeft ℝ E) (mixedPiter d₀ edge eEquiv t k)).Monic ∧
      ((MvPolynomial.optionEquivLeft ℝ E) (mixedPiter d₀ edge eEquiv t k)).natDegree =
        Fintype.card V := by
  let toPoly : MvPolynomial (Option E) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial E ℝ) :=
    MvPolynomial.optionEquivLeft ℝ E
  change (toPoly (mixedPiter d₀ edge eEquiv t k)).Monic ∧
    (toPoly (mixedPiter d₀ edge eEquiv t k)).natDegree = Fintype.card V
  induction k with
  | zero =>
    let A : Matrix V V (MvPolynomial E ℝ) :=
      (Matrix.diagonal d₀).map MvPolynomial.C -
        ∑ e : E, (MvPolynomial.X e : MvPolynomial E ℝ) • (mixedCmat edge t e).map MvPolynomial.C
    have htoP₀ : toPoly (mixedBaseMat d₀ edge t).det = A.charpoly := by
      rw [Matrix.charpoly, Matrix.charmatrix]
      change toPoly.toRingHom (mixedBaseMat d₀ edge t).det = _
      rw [RingHom.map_det toPoly.toRingHom (mixedBaseMat d₀ edge t)]
      congr 1
      apply Matrix.ext
      intro a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, mixedBaseMat, A, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, map_add, map_sub, map_sum, map_mul,
        toPoly]
      split_ifs <;> simp [sub_eq_add_neg, add_assoc, add_comm]
    change (toPoly (mixedBaseMat d₀ edge t).det).Monic ∧
      (toPoly (mixedBaseMat d₀ edge t).det).natDegree = Fintype.card V
    rw [htoP₀]
    exact ⟨A.charpoly_monic, A.charpoly_natDegree_eq_dim⟩
  | succ j ih =>
    obtain ⟨hmon, hdeg⟩ := ih
    simp only [mixedPiter]
    split_ifs with hj
    · have hdeg_le : (toPoly (mixedStepOp (eEquiv ⟨j, hj⟩)
          (mixedPiter d₀ edge eEquiv t j))).natDegree ≤ Fintype.card V := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr => ?_
        have hr0 : (toPoly (mixedPiter d₀ edge eEquiv t j)).coeff r = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hr)
        simp only [mixedStepOp, map_add, Polynomial.coeff_add]
        rw [show (toPoly (MvPolynomial.pderiv (some (eEquiv ⟨j, hj⟩))
              (mixedPiter d₀ edge eEquiv t j))).coeff r =
            MvPolynomial.pderiv (eEquiv ⟨j, hj⟩)
              ((toPoly (mixedPiter d₀ edge eEquiv t j)).coeff r) from
            optionEquivLeft_pderiv_coeff _ _ _, hr0, map_zero, add_zero]
      have hcoeff_n : (toPoly (mixedStepOp (eEquiv ⟨j, hj⟩)
          (mixedPiter d₀ edge eEquiv t j))).coeff (Fintype.card V) = 1 := by
        have h1 : (toPoly (mixedPiter d₀ edge eEquiv t j)).coeff (Fintype.card V) = 1 := by
          rw [← hdeg]; exact hmon.coeff_natDegree
        simp only [mixedStepOp, map_add, Polynomial.coeff_add]
        rw [show (toPoly (MvPolynomial.pderiv (some (eEquiv ⟨j, hj⟩))
              (mixedPiter d₀ edge eEquiv t j))).coeff (Fintype.card V) =
            MvPolynomial.pderiv (eEquiv ⟨j, hj⟩)
              ((toPoly (mixedPiter d₀ edge eEquiv t j)).coeff (Fintype.card V)) from
            optionEquivLeft_pderiv_coeff _ _ _, h1, Derivation.map_one_eq_zero, add_zero]
      have hdeg_ge : Fintype.card V ≤ (toPoly (mixedStepOp (eEquiv ⟨j, hj⟩)
          (mixedPiter d₀ edge eEquiv t j))).natDegree :=
        Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_n]; exact one_ne_zero)
      have hdeg' := le_antisymm hdeg_le hdeg_ge
      refine ⟨?_, hdeg'⟩
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg', hcoeff_n]
    · exact ⟨hmon, hdeg⟩

private lemma mixedZeroPre_step {E : Type*} [Fintype E] [DecidableEq E]
    (eEquiv : Fin (Fintype.card E) ≃ E) {k : ℕ} (hk : k < Fintype.card E)
    (P : MvPolynomial (Option E) ℝ) :
    mixedZeroPre eEquiv (k + 1) (mixedStepOp (eEquiv ⟨k, hk⟩) P) =
      let Q := mixedZeroPre eEquiv k P
      let evk := MvPolynomial.aeval (R := ℝ) (Function.update (fun v => MvPolynomial.X v)
        (some (eEquiv ⟨k, hk⟩)) (0 : MvPolynomial (Option E) ℝ))
      evk (Q + MvPolynomial.pderiv (some (eEquiv ⟨k, hk⟩)) Q) := by
  let ek := eEquiv ⟨k, hk⟩
  let evk := MvPolynomial.aeval (R := ℝ) (Function.update (fun v => MvPolynomial.X v)
    (some ek) (0 : MvPolynomial (Option E) ℝ))
  have hcomp : mixedZeroPre eEquiv (k + 1) = evk.comp (mixedZeroPre eEquiv k) := by
    apply MvPolynomial.algHom_ext
    intro v
    cases v with
    | none => simp [mixedZeroPre, evk, ek]
    | some e =>
      simp only [mixedZeroPre, AlgHom.comp_apply, MvPolynomial.aeval_X]
      by_cases hlt : (eEquiv.symm e).val < k
      · have hlt1 : (eEquiv.symm e).val < k + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt1]
      · by_cases heq : (eEquiv.symm e).val = k
        · have hlt1 : (eEquiv.symm e).val < k + 1 := by omega
          have he : e = ek := by
            have hfin : eEquiv.symm e = ⟨k, hk⟩ := Fin.ext heq
            simpa [ek] using congrArg eEquiv hfin
          simp only [hlt1, hlt, ↓reduceIte]
          simp [evk, he]
        · have hlt1 : ¬((eEquiv.symm e).val < k + 1) := by omega
          have hne : some e ≠ some ek := by
            intro h
            have he : e = ek := Option.some.inj h
            exact heq (by simp [he, ek])
          simp only [hlt1, hlt, ↓reduceIte]
          simp [evk, hne]
  have hcomm_pderiv : ∀ R : MvPolynomial (Option E) ℝ,
      mixedZeroPre eEquiv k (MvPolynomial.pderiv (some ek) R) =
        MvPolynomial.pderiv (some ek) (mixedZeroPre eEquiv k R) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p q ihp ihq => simp [ihp, ihq]
    | mul_X p j ihp =>
      rw [Derivation.leibniz, map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, map_mul, map_mul, ihp]
      cases j with
      | none =>
        simp [mixedZeroPre, MvPolynomial.pderiv_X_of_ne (Option.some_ne_none ek).symm]
      | some e =>
        by_cases he : e = ek
        · subst he
          have hnotlt : ¬((eEquiv.symm ek).val < k) := by simp [ek]
          simp [mixedZeroPre, hnotlt]
        · have hne : some e ≠ some ek := fun h => he (Option.some.inj h)
          by_cases hlt : (eEquiv.symm e).val < k
          · simp [mixedZeroPre, hlt, MvPolynomial.pderiv_X_of_ne hne]
          · simp [mixedZeroPre, hlt, MvPolynomial.pderiv_X_of_ne hne]
  change mixedZeroPre eEquiv (k + 1) (P + MvPolynomial.pderiv (some ek) P) =
    evk (mixedZeroPre eEquiv k P + MvPolynomial.pderiv (some ek) (mixedZeroPre eEquiv k P))
  rw [hcomp, AlgHom.comp_apply, map_add, hcomm_pderiv]

private lemma mixedZeroPre_det_step {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (d₀ : V → ℝ) (edge : E → Sym2 V)
    (eEquiv : Fin (Fintype.card E) ≃ E) (t : E → ℝ) {j : ℕ} (hj : j < Fintype.card E)
    (s : Fin j → Bool) :
    let ej : E := eEquiv ⟨j, hj⟩
    let evj := MvPolynomial.aeval (R := ℝ) (Function.update (fun v => MvPolynomial.X v)
      (some ej) (0 : MvPolynomial (Option E) ℝ))
    let Ms : Matrix V V (MvPolynomial (Option E) ℝ) :=
      (MvPolynomial.X none : MvPolynomial (Option E) ℝ) •
          (1 : Matrix V V (MvPolynomial (Option E) ℝ)) -
        (Matrix.diagonal d₀).map MvPolynomial.C +
      (∑ i : Fin j, (edgeMat (edge (eEquiv ⟨i.val, by omega⟩)) (s i)).map MvPolynomial.C) +
      (∑ e : E, if (eEquiv.symm e).val < j + 1 then 0
        else (MvPolynomial.X (some e) : MvPolynomial (Option E) ℝ) •
          (mixedCmat edge t e).map MvPolynomial.C)
    evj (mixedPartialMat d₀ edge eEquiv t (Nat.le_of_lt hj) s).det +
      evj (MvPolynomial.pderiv (some ej)
        (mixedPartialMat d₀ edge eEquiv t (Nat.le_of_lt hj) s).det) =
      MvPolynomial.C (1 - t ej) * (Ms + (edgeMat (edge ej) false).map MvPolynomial.C).det +
      MvPolynomial.C (t ej) * (Ms + (edgeMat (edge ej) true).map MvPolynomial.C).det := by
  intro ej evj Ms
  let liftj : MvPolynomial (Option E) ℝ →ₐ[ℝ] Polynomial (MvPolynomial (Option E) ℝ) :=
    MvPolynomial.aeval (Function.update (fun v => Polynomial.C (MvPolynomial.X v))
      (some ej) Polynomial.X)
  have hlift_coeff : ∀ P : MvPolynomial (Option E) ℝ,
      (liftj P).coeff 0 = evj P ∧
      (liftj P).coeff 1 = evj (MvPolynomial.pderiv (some ej) P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [liftj, evj]
    | add p q ihp ihq => simp [ihp.1, ihq.1, ihp.2, ihq.2]
    | mul_X p v ihp =>
      by_cases hv : v = some ej
      · subst hv
        refine ⟨by simp [liftj, evj], ?_⟩
        simp [liftj, ihp.1, Derivation.leibniz, evj]
      · have hmul : liftj (p * MvPolynomial.X v) =
            liftj p * Polynomial.C (MvPolynomial.X v) := by simp [liftj, hv]
        refine ⟨by simp [hmul, ihp.1, evj, hv], ?_⟩
        rw [hmul, Polynomial.coeff_mul_C, ihp.2, Derivation.leibniz,
          MvPolynomial.pderiv_X_of_ne hv, smul_zero, zero_add, smul_eq_mul, map_mul]
        simp [evj, hv, mul_comm]
  have hA_split : mixedPartialMat d₀ edge eEquiv t (Nat.le_of_lt hj) s = Ms +
      (MvPolynomial.X (some ej) : MvPolynomial (Option E) ℝ) •
        (mixedCmat edge t ej).map MvPolynomial.C := by
    dsimp only [mixedPartialMat, Ms]
    conv_rhs => rw [add_assoc]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ej),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ej)]
    have hlt_ej : ¬ (eEquiv.symm ej).val < j := by simp [ej]
    have hlt1_ej : (eEquiv.symm ej).val < j + 1 := by simp [ej]
    simp only [hlt_ej, hlt1_ej, ↓reduceIte, zero_add]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    by_cases hlt : (eEquiv.symm e).val < j
    · simp [hlt, Nat.lt_succ_of_lt hlt]
    · simp [hlt, not_lt_succ_of_not_lt_of_ne eEquiv hj hlt (Finset.mem_erase.mp he).1]
  have hMs_free : liftj.toRingHom.mapMatrix Ms = Ms.map Polynomial.C := by
    apply Matrix.ext
    intro a b
    change liftj (Ms a b) = Polynomial.C (Ms a b)
    simp only [Ms, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.map_apply, smul_eq_mul, map_add, map_sub, map_sum, map_mul]
    have hX0 : liftj (MvPolynomial.X (none : Option E)) = Polynomial.C (MvPolynomial.X none) := by
      simp [liftj, (Option.some_ne_none ej).symm]
    have hC (r : ℝ) : liftj (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by simp [liftj]
    simp only [hX0, hC, apply_ite liftj, apply_ite Polynomial.C, map_one, map_zero]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hlt : (eEquiv.symm e).val < j + 1
    · simp [hlt]
    · have hne : some e ≠ some ej := fun h => hlt (by rw [Option.some.inj h]; simp [ej])
      simp [hlt, liftj, hne]
  let Bsum : Matrix V V (MvPolynomial (Option E) ℝ) :=
    ((1 - MvPolynomial.C (t ej)) : MvPolynomial (Option E) ℝ) •
      (edgeMat (edge ej) false).map (MvPolynomial.C (σ := Option E)) +
    (MvPolynomial.C (t ej) : MvPolynomial (Option E) ℝ) •
      (edgeMat (edge ej) true).map (MvPolynomial.C (σ := Option E))
  have hlift_det : liftj (mixedPartialMat d₀ edge eEquiv t (Nat.le_of_lt hj) s).det =
      (Ms.map Polynomial.C +
        (Polynomial.X : Polynomial (MvPolynomial (Option E) ℝ)) •
          Bsum.map Polynomial.C).det := by
    change liftj.toRingHom (mixedPartialMat d₀ edge eEquiv t (Nat.le_of_lt hj) s).det = _
    rw [RingHom.map_det liftj.toRingHom, hA_split, map_add, hMs_free]
    congr 2
    apply Matrix.ext
    intro a b
    change liftj (((MvPolynomial.X (some ej) : MvPolynomial (Option E) ℝ) •
      (mixedCmat edge t ej).map MvPolynomial.C) a b) =
      ((Polynomial.X : Polynomial (MvPolynomial (Option E) ℝ)) • Bsum.map Polynomial.C) a b
    have halg (r : ℝ) : algebraMap ℝ (Polynomial (MvPolynomial (Option E) ℝ)) r =
        Polynomial.C (MvPolynomial.C r) := rfl
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, mixedCmat, Bsum,
      smul_eq_mul, map_mul, map_add, map_sub, liftj, MvPolynomial.aeval_X,
      Function.update_self, MvPolynomial.aeval_C, halg, map_one]
  rw [← (hlift_coeff _).1, ← (hlift_coeff _).2, hlift_det]
  have hbm (b : Bool) : (edgeMat (edge ej) b).map (MvPolynomial.C (σ := Option E)) =
      Matrix.vecMulVec (fun a => MvPolynomial.C (edgeVec (edge ej) b a))
        (fun a => MvPolynomial.C (edgeVec (edge ej) b a)) :=
    Matrix.ext fun _ _ => by simp [edgeMat, Matrix.vecMulVec_apply]
  simpa only [Bsum, ← hbm, map_sub, map_one] using coeff0_add_coeff1_det_convex_rankOne Ms
    (fun a => MvPolynomial.C (edgeVec (edge ej) false a))
    (fun a => MvPolynomial.C (edgeVec (edge ej) false a))
    (fun a => MvPolynomial.C (edgeVec (edge ej) true a))
    (fun a => MvPolynomial.C (edgeVec (edge ej) true a))
    (MvPolynomial.C (t ej))

private lemma mixedZeroPre_Piter_eq {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (d₀ : V → ℝ) (edge : E → Sym2 V)
    (eEquiv : Fin (Fintype.card E) ≃ E) (t : E → ℝ) {k : ℕ} (hk : k ≤ Fintype.card E) :
    mixedZeroPre eEquiv k (mixedPiter d₀ edge eEquiv t k) =
      ∑ s : Fin k → Bool,
        MvPolynomial.C (∏ i : Fin k, if s i then t (eEquiv ⟨i.val, by omega⟩)
            else 1 - t (eEquiv ⟨i.val, by omega⟩)) *
          (mixedPartialMat d₀ edge eEquiv t hk s).det := by
  induction k with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, map_one, one_mul, mixedPiter]
    change (mixedZeroPre eEquiv 0).toRingHom (mixedBaseMat d₀ edge t).det = _
    rw [RingHom.map_det (mixedZeroPre eEquiv 0).toRingHom]
    congr 1; apply Matrix.ext; intro a b
    change mixedZeroPre eEquiv 0 (mixedBaseMat d₀ edge t a b) = _
    simp only [mixedBaseMat, mixedPartialMat, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      Nat.not_lt_zero, ↓reduceIte, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.one_apply, Matrix.map_apply, smul_eq_mul, map_add, map_sub,
      map_sum, map_mul]
    congr 1
    · congr 1
      · split_ifs <;> simp [mixedZeroPre]
      · simp [mixedZeroPre]
    · refine Finset.sum_congr rfl fun e _ => ?_
      simp [mixedZeroPre]
  | succ j ih =>
    have hj : j < Fintype.card E := hk
    have hsucc : mixedPiter d₀ edge eEquiv t (j + 1) =
        mixedStepOp (eEquiv ⟨j, hj⟩) (mixedPiter d₀ edge eEquiv t j) := by
      simp only [mixedPiter, hj, ↓reduceDIte]
    rw [hsucc, mixedZeroPre_step eEquiv hj, ih (Nat.le_of_lt hj)]
    let ej : E := eEquiv ⟨j, hj⟩
    let evj := MvPolynomial.aeval (R := ℝ) (Function.update (fun v => MvPolynomial.X v)
      (some ej) (0 : MvPolynomial (Option E) ℝ))
    change evj ((∑ s : Fin j → Bool, _) +
      MvPolynomial.pderiv (some ej) (∑ s : Fin j → Bool, _)) = _
    rw [map_add, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
    have hterm_simp : ∀ (c : ℝ) (P : MvPolynomial (Option E) ℝ),
        evj (MvPolynomial.C c * P) + evj (MvPolynomial.pderiv (some ej) (MvPolynomial.C c * P)) =
          MvPolynomial.C c * (evj P + evj (MvPolynomial.pderiv (some ej) P)) := by
      intro c P
      rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul,
        map_mul, map_mul]
      simp only [evj, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      ring
    simp_rw [hterm_simp]
    let eSnoc : (Fin j → Bool) × Bool ≃ (Fin (j + 1) → Bool) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun s => (Fin.init s, s (Fin.last j))
        left_inv := fun ⟨s, b⟩ => Prod.ext (by ext i; simp [Fin.init]) (by simp)
        right_inv := fun s => by ext i; cases i using Fin.lastCases <;> simp [Fin.init] }
    let F : (Fin (j + 1) → Bool) → MvPolynomial (Option E) ℝ := fun s =>
      MvPolynomial.C (∏ i : Fin (j + 1),
          if s i then t (eEquiv ⟨i.val, by omega⟩) else 1 - t (eEquiv ⟨i.val, by omega⟩)) *
        (mixedPartialMat d₀ edge eEquiv t hk s).det
    change _ = ∑ s : Fin (j + 1) → Bool, F s
    rw [← Fintype.sum_equiv eSnoc (fun p => F (eSnoc p)) F fun _ => rfl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mixedZeroPre_det_step d₀ edge eEquiv t hj s, Fintype.sum_bool, mul_add]
    have hfn : ∀ b : Bool, F (eSnoc (s, b)) =
        MvPolynomial.C (∏ i : Fin j,
            if s i then t (eEquiv ⟨i.val, by omega⟩) else 1 - t (eEquiv ⟨i.val, by omega⟩)) *
          (MvPolynomial.C (if b then t ej else 1 - t ej) *
            (((MvPolynomial.X none : MvPolynomial (Option E) ℝ) •
                  (1 : Matrix V V (MvPolynomial (Option E) ℝ)) -
                (Matrix.diagonal d₀).map MvPolynomial.C +
              (∑ i : Fin j,
                (edgeMat (edge (eEquiv ⟨i.val, by omega⟩)) (s i)).map MvPolynomial.C) +
              (∑ e : E, if (eEquiv.symm e).val < j + 1 then 0
                else (MvPolynomial.X (some e) : MvPolynomial (Option E) ℝ) •
                  (mixedCmat edge t e).map MvPolynomial.C)) +
              (edgeMat (edge ej) b).map MvPolynomial.C).det) := by
      intro b
      dsimp only [F, eSnoc, Equiv.coe_fn_mk, mixedPartialMat]
      rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, map_mul,
        mul_assoc]
      congr 2
      congr 1
      abel
    simp only [hfn, Bool.false_eq_true, ↓reduceIte]
    ring

/-- **Weighted signed-adjacency characteristic polynomial splits over `ℝ`**
[Marcus, Spielman, and Srivastava][MarcusSpielmanSrivastava2015]:
for any finite simple graph `G` (without regularity assumptions) and any edge probability vector
`t : E → [0, 1]`, the product-weighted expectation of `(signedAdjMatrix G s).charpoly` over all
signings `s : E → Bool` is monic of degree `|V|` and splits completely over `ℝ`. -/
public theorem weighted_signedAdj_charpoly_roots_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : {e : Sym2 V // e ∈ G.edgeFinset} → ℝ) (ht0 : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) :
    let E := {e : Sym2 V // e ∈ G.edgeFinset}
    let extSign : (E → Bool) → Sym2 V → Bool := fun s e =>
      if h : e ∈ G.edgeFinset then s ⟨e, h⟩ else false
    let Q : Polynomial ℝ :=
      ∑ s : E → Bool,
        Polynomial.C (∏ e : E, if s e then t e else 1 - t e) *
          (signedAdjMatrix G (extSign s)).charpoly
    Q.Monic ∧ Q.natDegree = Fintype.card V ∧ Q.roots.card = Fintype.card V := by
  intro E extSign Q
  let m := Fintype.card E
  let eEquiv : Fin m ≃ E := (Fintype.equivFin E).symm
  let edge : E → Sym2 V := Subtype.val
  let d₀ : V → ℝ := fun v => (G.degree v : ℝ)
  let Pfinal := mixedPiter d₀ edge eEquiv t m
  let evAux (w_aux : E → ℂ) : MvPolynomial (Option E) ℝ →ₐ[ℝ] Polynomial ℂ :=
    MvPolynomial.aeval (Option.elim' Polynomial.X (fun e => Polynomial.C (w_aux e)))
  have hcoeff_none (w_aux : E → ℂ) :
      (evAux w_aux Pfinal).Monic ∧ (evAux w_aux Pfinal).natDegree = Fintype.card V := by
    have hmap : evAux w_aux Pfinal =
        ((MvPolynomial.optionEquivLeft ℝ E) Pfinal).map
          (MvPolynomial.aeval (R := ℝ) w_aux).toRingHom := by
      change evAux w_aux Pfinal =
        ((Polynomial.mapAlgHom (MvPolynomial.aeval (R := ℝ) w_aux)).comp
          (MvPolynomial.optionEquivLeft ℝ E).toAlgHom) Pfinal
      exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun j => by cases j <;> simp [evAux]) Pfinal
    obtain ⟨hmon, hdeg⟩ := mixedPiter_monic_deg d₀ edge eEquiv t m
    rw [hmap]
    exact ⟨hmon.map _, by rw [hmon.natDegree_map, hdeg]⟩
  let evFinal : MvPolynomial (Option E) ℝ →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval (Option.elim' Polynomial.X (fun _ : E => (0 : Polynomial ℝ)))
  let q₀ : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C
    (Option.elim' Polynomial.X (fun _ : E => (0 : Polynomial ℝ))) Pfinal
  have hq₀_roots : q₀.roots.card = Fintype.card V :=
    splits_of_isRealStable_eval_zero
      (mixedPiter_isRealStable d₀ edge eEquiv t ht0 ht1 m) hcoeff_none
  have hq₀_eq : q₀ = Q := by
    have hzero_eval : q₀ = evFinal (mixedZeroPre eEquiv m Pfinal) := by
      change evFinal Pfinal = (evFinal.comp (mixedZeroPre eEquiv m)) Pfinal
      exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun j => by
        cases j with
        | none => simp [evFinal, mixedZeroPre]
        | some e => simp [evFinal, mixedZeroPre, (eEquiv.symm e).isLt]) Pfinal
    rw [hzero_eval, mixedZeroPre_Piter_eq d₀ edge eEquiv t (le_refl m)]
    dsimp only [Q]
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.arrowCongr eEquiv (Equiv.refl Bool)) _ _ fun s => ?_
    rw [map_mul]
    congr 1
    · simp only [evFinal, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
      exact congrArg Polynomial.C (Fintype.prod_equiv eEquiv _ _ fun _ => by simp)
    · change evFinal.toRingHom _ = _
      rw [RingHom.map_det evFinal.toRingHom, Matrix.charpoly, Matrix.charmatrix]
      congr 1
      apply Matrix.ext
      intro a b
      let sE : E → Bool := (Equiv.arrowCongr eEquiv (Equiv.refl Bool)) s
      have hsum_e : ∑ i : Fin m, edgeMat (edge (eEquiv i)) (s i) =
          Matrix.diagonal d₀ - signedAdjMatrix G (extSign sE) := by
        have hreidx : ∑ i : Fin m, edgeMat (edge (eEquiv i)) (s i) =
            ∑ e : E, edgeMat e.val (extSign sE e.val) :=
          Fintype.sum_equiv eEquiv _ _ fun i => by
            simp only [edge, extSign, sE, (eEquiv i).property, ↓reduceDIte, Subtype.eta,
              Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, Equiv.symm_apply_apply]
        exact hreidx.trans (sum_edgeMat_eq_degDiag_sub_signedAdj G _)
      have hsum_ab := congrArg (fun M : Matrix V V ℝ => M a b) hsum_e
      simp only [Matrix.sum_apply, Matrix.sub_apply] at hsum_ab
      change evFinal _ = _
      simp only [mixedPartialMat, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, smul_eq_mul, map_add, map_sub,
        map_sum, map_mul]
      have hzero_tail : ∑ e : E, evFinal ((if (eEquiv.symm e).val < m then 0
            else (MvPolynomial.X (some e) : MvPolynomial (Option E) ℝ) •
              (mixedCmat edge t e).map MvPolynomial.C) a b) = 0 :=
        Finset.sum_eq_zero fun e _ => by simp [(eEquiv.symm e).isLt]
      have hev_sum : (∑ i : Fin m, evFinal (MvPolynomial.C
            (edgeMat (edge (eEquiv ⟨i.val, i.isLt⟩)) (s i) a b))) =
          Polynomial.C (Matrix.diagonal d₀ a b - signedAdjMatrix G (extSign sE) a b) := by
        simp only [evFinal, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, ← map_sum]
        exact congrArg Polynomial.C hsum_ab
      rw [hzero_tail, add_zero, hev_sum]
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, evFinal, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Polynomial.algebraMap_eq, Option.elim'_none, map_sub]
      split_ifs <;> simp only [map_one, map_zero] <;> ring
  have hq₀_mon_deg : q₀.Monic ∧ q₀.natDegree = Fintype.card V := by
    obtain ⟨hmon, hdeg⟩ := hcoeff_none (fun _ => 0)
    have hmap : evAux (fun _ => 0) Pfinal = q₀.map (algebraMap ℝ ℂ) := by
      change evAux (fun _ => 0) Pfinal =
        ((Polynomial.mapAlgHom (Algebra.ofId ℝ ℂ)).comp evFinal) Pfinal
      exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun j => by
        cases j <;> simp [evAux, evFinal]) Pfinal
    rw [hmap] at hmon hdeg
    have hmonR : q₀.Monic := by
      rw [Polynomial.Monic]
      apply Complex.ofReal_injective
      have h1 := hmon.leadingCoeff
      rw [Polynomial.leadingCoeff_map_of_injective Complex.ofReal_injective] at h1
      simpa using h1
    exact ⟨hmonR, by rwa [hmonR.natDegree_map] at hdeg⟩
  rw [← hq₀_eq]
  exact ⟨hq₀_mon_deg.1, hq₀_mon_deg.2, hq₀_roots⟩

end RealStability

/-! ### Section 3: Godsil–Gutman Theorem and Heilmann–Lieb Root Bound -/

section MatchingPolynomial

/-- Predicate expressing that `M : Finset (Sym2 V)` is a matching of `G`. -/
private def IsMatching {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂)

private instance {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidablePred (IsMatching G) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Finset of all matchings of `G`. -/
@[expose] public def matchingsFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) :=
  G.edgeFinset.powerset.filter (fun M =>
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂))

/-- Membership characterization for `matchingsFinset G`. -/
public theorem mem_matchingsFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {M : Finset (Sym2 V)} :
    M ∈ matchingsFinset G ↔
      M ⊆ G.edgeFinset ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂) := by
  simp [matchingsFinset]

private lemma isMatching_image_map {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (f : V₁ → V₂) (hf_inj : Function.Injective f)
    (hf_adj : ∀ {a b}, G₁.Adj a b → G₂.Adj (f a) (f b))
    {M : Finset (Sym2 V₁)} (hM : IsMatching G₁ M) :
    IsMatching G₂ (M.image (Sym2.map f)) := by
  obtain ⟨hsub, hdisj⟩ := hM
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    have hadj := SimpleGraph.mem_edgeFinset.mp (hsub he')
    rw [← Sym2.mk_fst_out_snd_out e'] at hadj ⊢
    exact SimpleGraph.mem_edgeFinset.mpr (hf_adj hadj)
  · intro e₁ he₁ e₂ he₂ hne w ⟨hw1, hw2⟩
    obtain ⟨e₁', he₁', rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨e₂', he₂', rfl⟩ := Finset.mem_image.mp he₂
    obtain ⟨w₁, hw₁, rfl⟩ := Sym2.mem_map.mp hw1
    obtain ⟨w₂, hw₂, hw2eq⟩ := Sym2.mem_map.mp hw2
    have hw12 : w₁ = w₂ := hf_inj hw2eq.symm
    subst hw12
    exact hdisj _ he₁' _ he₂' (fun h => hne (congrArg (Sym2.map f) h)) w₁ ⟨hw₁, hw₂⟩

/-- Pushing a matching in `matchingsFinset G₁` forward along an injective adjacency-preserving
vertex map lands in `matchingsFinset G₂`. -/
public theorem image_map_mem_matchingsFinset {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (f : V₁ → V₂) (hf_inj : Function.Injective f)
    (hf_adj : ∀ {a b}, G₁.Adj a b → G₂.Adj (f a) (f b))
    {M : Finset (Sym2 V₁)} (hM : M ∈ matchingsFinset G₁) :
    M.image (Sym2.map f) ∈ matchingsFinset G₂ :=
  (mem_matchingsFinset G₂).mpr
    (isMatching_image_map f hf_inj hf_adj ((mem_matchingsFinset G₁).mp hM))

private lemma isMatching_filter_preimage {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (f : V₁ → V₂) (hf_inj : Function.Injective f) {M : Finset (Sym2 V₂)} (hM : IsMatching G₂ M) :
    IsMatching G₁ (G₁.edgeFinset.filter fun e' => Sym2.map f e' ∈ M) := by
  refine ⟨Finset.filter_subset _ _, fun e₁' he₁' e₂' he₂' hne w ⟨hw1, hw2⟩ => ?_⟩
  have hm1 := (Finset.mem_filter.mp he₁').2
  have hm2 := (Finset.mem_filter.mp he₂').2
  have hne' : Sym2.map f e₁' ≠ Sym2.map f e₂' := fun h => hne (Sym2.map.injective hf_inj h)
  exact hM.2 _ hm1 _ hm2 hne' (f w) ⟨Sym2.mem_map.mpr ⟨w, hw1, rfl⟩, Sym2.mem_map.mpr ⟨w, hw2, rfl⟩⟩

/-- Sign of an involution `σ : Equiv.Perm V` equals `(-1) ^ k` where `k` is the number of
unordered `2`-cycles `{v, σ v}` (`σ v ≠ v`). -/
private theorem sign_involution_eq_neg_one_pow {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (hinv : ∀ v, σ (σ v) = v) :
    let pairs : Finset (Sym2 V) :=
      (Finset.univ.filter fun v : V => σ v ≠ v).image fun v => s(v, σ v)
    (Equiv.Perm.sign σ : ℝ) = (-1 : ℝ) ^ pairs.card ∧
      2 * pairs.card = (Finset.univ.filter fun v : V => σ v ≠ v).card := by
  classical
  set n := (Finset.univ.filter fun v : V => σ v ≠ v).card with hn_def
  induction h : n using Nat.strong_induction_on generalizing σ with
  | ind m ih =>
    by_cases hm : m = 0
    · subst hm
      have hfix : ∀ v, σ v = v := fun v => by
        by_contra hne
        have : 0 < (Finset.univ.filter fun v : V => σ v ≠ v).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
        omega
      have hσ1 : σ = 1 := Equiv.ext hfix
      subst hσ1
      simp
    · obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp
        (by omega : 0 < (Finset.univ.filter fun v : V => σ v ≠ v).card)
      have hv₀_ne : σ v₀ ≠ v₀ := (Finset.mem_filter.mp hv₀).2
      let u₀ := σ v₀
      have hu₀_ne : σ u₀ ≠ u₀ := by
        rw [show σ u₀ = v₀ from hinv v₀]
        exact hv₀_ne.symm
      let σ' : Equiv.Perm V := Equiv.swap v₀ u₀ * σ
      have hstep : ∀ v, v ≠ v₀ → v ≠ u₀ → σ' v = σ v := fun v h1 h2 =>
        Equiv.swap_apply_of_ne_of_ne (fun heq => h2 (by rw [← hinv v, heq]))
          (fun heq => h1 (by rw [← hinv v, heq, hinv v₀]))
      have hinv' : ∀ v, σ' (σ' v) = v := fun v => by
        by_cases h1 : v = v₀
        · subst h1
          simp [σ', u₀]
        · by_cases h2 : v = u₀
          · subst h2
            simp [σ', u₀, hinv v₀]
          · rw [hstep v h1 h2]
            change Equiv.swap v₀ u₀ (σ (σ v)) = v
            rw [hinv v, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hfilt' : Finset.univ.filter (fun v : V => σ' v ≠ v) =
          ((Finset.univ.filter (fun v : V => σ v ≠ v)).erase v₀).erase u₀ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases h1 : v = v₀
        · subst h1
          simp [σ', u₀]
        · by_cases h2 : v = u₀
          · subst h2
            simp [σ', u₀, hinv v₀]
          · simp [h1, h2, hstep v h1 h2]
      have hu₀_mem : u₀ ∈ (Finset.univ.filter (fun v : V => σ v ≠ v)).erase v₀ :=
        Finset.mem_erase.mpr ⟨hv₀_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀_ne⟩⟩
      have hcard' : (Finset.univ.filter fun v : V => σ' v ≠ v).card + 2 = m := by
        have hpos1 : 0 < ((Finset.univ.filter fun v : V => σ v ≠ v).erase v₀).card :=
          Finset.card_pos.mpr ⟨u₀, hu₀_mem⟩
        rw [hfilt', ← h]
        finset_card
      obtain ⟨hsgn', h2c'⟩ := ih (Finset.univ.filter fun v : V => σ' v ≠ v).card
        (by omega) σ' hinv' rfl rfl
      have hpairs_eq : ((Finset.univ.filter fun v : V => σ v ≠ v).image fun v => s(v, σ v)) =
          insert s(v₀, u₀)
            ((Finset.univ.filter fun v : V => σ' v ≠ v).image fun v => s(v, σ' v)) := by
        ext e
        simp only [Finset.mem_image, Finset.mem_insert, hfilt', Finset.mem_erase,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨v, hv, rfl⟩
          by_cases h1 : v = v₀
          · subst h1
            exact Or.inl rfl
          · by_cases h2 : v = u₀
            · subst h2
              exact Or.inl (by rw [show σ u₀ = v₀ from hinv v₀, Sym2.eq_swap])
            · exact Or.inr ⟨v, ⟨h2, h1, hv⟩, by rw [hstep v h1 h2]⟩
        · rintro (rfl | ⟨v, ⟨h2, h1, hv⟩, rfl⟩)
          · exact ⟨v₀, hv₀_ne, rfl⟩
          · exact ⟨v, hv, by rw [hstep v h1 h2]⟩
      have hnotmem : s(v₀, u₀) ∉
          ((Finset.univ.filter fun v : V => σ' v ≠ v).image fun v => s(v, σ' v)) := by
        intro hmem
        obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hmem
        rw [hfilt', Finset.mem_erase, Finset.mem_erase] at hv
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hv.2.1 rfl
        · exact hv.1 rfl
      have hcard_p : ((Finset.univ.filter fun v : V => σ v ≠ v).image fun v => s(v, σ v)).card =
          ((Finset.univ.filter fun v : V => σ' v ≠ v).image fun v => s(v, σ' v)).card + 1 := by
        rw [hpairs_eq, Finset.card_insert_of_notMem hnotmem]
      refine ⟨?_, by omega⟩
      have hσ_eq : σ = Equiv.swap v₀ u₀ * σ' := by simp [σ', ← mul_assoc]
      rw [hcard_p, pow_succ]
      conv_lhs => rw [hσ_eq]
      rw [map_mul, Equiv.Perm.sign_swap hv₀_ne.symm, Units.val_mul, Int.cast_mul, hsgn']
      simp [mul_comm]

/-- For a graph-supported involution `σ`, every edge signing gives the same Leibniz product
`X ^ (|V| - 2 |M|)`, so the sum over all `2 ^ |E|` edge signings is
`2 ^ |E| * X ^ (|V| - 2 |M|)`. -/
private theorem sum_charmatrix_prod_of_inv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {σ : Equiv.Perm V}
    (hinv : ∀ v, σ (σ v) = v) (hadj : ∀ v, σ v ≠ v → G.Adj (σ v) v) :
    let E := {e : Sym2 V // e ∈ G.edgeFinset}
    let extSign : (E → Bool) → Sym2 V → Bool := fun s e =>
      if h : e ∈ G.edgeFinset then s ⟨e, h⟩ else false
    let M : Finset (Sym2 V) := (Finset.univ.filter fun v : V => σ v ≠ v).image fun v => s(v, σ v)
    ∑ s : E → Bool, ∏ v : V, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v =
      Polynomial.C ((2 : ℝ) ^ G.edgeFinset.card) *
        Polynomial.X ^ (Fintype.card V - 2 * M.card) := by
  classical
  intro E extSign M
  have hprod_eq (s : E → Bool) :
      ∏ v : V, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v =
        Polynomial.X ^ (Fintype.card V - 2 * M.card) := by
    let Sfix := Finset.univ.filter fun v : V => σ v = v
    let Smov := Finset.univ.filter fun v : V => σ v ≠ v
    have hdisj : Disjoint Sfix Smov := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hsplit : (Finset.univ : Finset V) = Sfix ∪ Smov := by
      ext v
      simp [Sfix, Smov, em]
    have hfix : ∏ v ∈ Sfix, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v =
        Polynomial.X ^ (Fintype.card V - 2 * M.card) := by
      have hterm : ∀ v ∈ Sfix, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v = Polynomial.X :=
        fun v hv => by simp [Matrix.charmatrix, (Finset.mem_filter.mp hv).2, signedAdjMatrix]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
      congr 1
      have h2c : 2 * M.card = Smov.card := (sign_involution_eq_neg_one_pow σ hinv).2
      have htot : Sfix.card + Smov.card = Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hsplit, Finset.card_univ]
      omega
    have hmov : ∏ v ∈ Smov, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v = 1 := by
      have hsq : ∀ v ∈ Smov, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v =
          Polynomial.C (if extSign s s(σ v, v) then (1 : ℝ) else -1) := fun v hv => by
        have hne : σ v ≠ v := (Finset.mem_filter.mp hv).2
        have ha : G.Adj (σ v) v := hadj v hne
        simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hne, ↓reduceIte,
          zero_sub, signedAdjMatrix, Matrix.of_apply, ha]
        cases extSign s s(σ v, v) <;> simp [Bool.false_eq_true, map_neg, map_one]
      rw [Finset.prod_congr rfl hsq, ← Finset.prod_fiberwise_of_maps_to
        (g := fun v => s(v, σ v)) (t := M) (fun v hv => Finset.mem_image_of_mem _ hv)]
      refine Finset.prod_eq_one fun e he => ?_
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
      have hne_u : σ u ≠ u := (Finset.mem_filter.mp hu).2
      have hfib : Smov.filter (fun v => s(v, σ v) = s(u, σ u)) = {u, σ u} := by
        ext v
        simp only [Smov, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hne_u, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨by rw [hinv u]; exact hne_u.symm, Or.inr ⟨rfl, hinv u⟩⟩
      rw [hfib, Finset.prod_pair hne_u.symm, hinv u, Sym2.eq_swap]
      cases extSign s s(u, σ u) <;> simp
    rw [hsplit, Finset.prod_union hdisj, hfix, hmov, mul_one]
  simp_rw [hprod_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, nsmul_eq_mul, map_pow]
  simp [Polynomial.C_ofNat]

/-- For any permutation `σ` that is not a graph-supported involution, the sum of its Leibniz
characteristic-matrix products over all edge signings cancels to `0`. -/
private theorem sum_charmatrix_prod_eq_zero_of_not_inv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {σ : Equiv.Perm V}
    (hnot : ¬ ((∀ v, σ (σ v) = v) ∧ (∀ v, σ v ≠ v → G.Adj (σ v) v))) :
    let E := {e : Sym2 V // e ∈ G.edgeFinset}
    let extSign : (E → Bool) → Sym2 V → Bool := fun s e =>
      if h : e ∈ G.edgeFinset then s ⟨e, h⟩ else false
    ∑ s : E → Bool, ∏ v : V, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v = 0 := by
  classical
  intro E extSign
  by_cases hadj : ∀ v, σ v ≠ v → G.Adj (σ v) v
  · obtain ⟨v₀, hv₀⟩ : ∃ v, σ (σ v) ≠ v := by
      by_contra hall
      push Not at hall
      exact hnot ⟨hall, hadj⟩
    have hv₀_ne : σ v₀ ≠ v₀ := fun h => hv₀ (by rw [h, h])
    have hadj₀ : G.Adj (σ v₀) v₀ := hadj v₀ hv₀_ne
    let e₀ : E := ⟨s(σ v₀, v₀), G.mem_edgeFinset.mpr hadj₀⟩
    let flip : (E → Bool) ≃ (E → Bool) :=
      { toFun := fun s => Function.update s e₀ (! s e₀)
        invFun := fun s => Function.update s e₀ (! s e₀)
        left_inv := fun s => by ext e; by_cases h : e = e₀ <;> simp [h]
        right_inv := fun s => by ext e; by_cases h : e = e₀ <;> simp [h] }
    set T : Polynomial ℝ :=
      ∑ s : E → Bool, ∏ v : V, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v
    have hneg : T = -T := by
      dsimp only [T]
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv flip _ _ fun s => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
      have hfac₀ : (signedAdjMatrix G (extSign (flip s))).charmatrix (σ v₀) v₀ =
          -((signedAdjMatrix G (extSign s)).charmatrix (σ v₀) v₀) := by
        have hmem : s(σ v₀, v₀) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj₀
        simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hv₀_ne, ↓reduceIte,
          zero_sub, signedAdjMatrix, Matrix.of_apply, hadj₀, extSign, hmem, ↓reduceDIte, flip,
          e₀, Equiv.coe_fn_mk, Function.update_self]
        cases s ⟨s(σ v₀, v₀), hmem⟩ <;> simp [Bool.false_eq_true, map_neg, map_one]
      have hrest : ∀ v ∈ Finset.univ.erase v₀,
          (signedAdjMatrix G (extSign (flip s))).charmatrix (σ v) v =
          (signedAdjMatrix G (extSign s)).charmatrix (σ v) v := fun v hv => by
        have hv_ne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
        by_cases hfix : σ v = v
        · simp [Matrix.charmatrix, hfix, signedAdjMatrix]
        · simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
            Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hfix, ↓reduceIte,
            zero_sub, signedAdjMatrix, Matrix.of_apply]
          by_cases ha : G.Adj (σ v) v
          · have hmem : s(σ v, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr ha
            have hne_e : (⟨s(σ v, v), hmem⟩ : E) ≠ e₀ := fun heq => by
              have hsym := congrArg Subtype.val heq
              rw [Sym2.eq_iff] at hsym
              rcases hsym with ⟨_, hv'⟩ | ⟨h1, h2⟩
              · exact hv_ne hv'
              · exact hv₀ (h2 ▸ h1)
            simp only [ha, ↓reduceIte, extSign, hmem, ↓reduceDIte, flip, Equiv.coe_fn_mk,
              Function.update_of_ne hne_e]
          · simp only [ha, ↓reduceIte]
      rw [hfac₀, Finset.prod_congr rfl hrest]
      ring
    have h2 : (2 : Polynomial ℝ) * T = 0 := by
      rw [two_mul]
      calc T + T = T + -T := by rw [← hneg]
        _ = 0 := add_neg_cancel T
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · push Not at hadj
    obtain ⟨v₀, hv₀_ne, hna⟩ := hadj
    exact Finset.sum_eq_zero fun s _ => Finset.prod_eq_zero (Finset.mem_univ v₀)
      (by simp [Matrix.charmatrix, hv₀_ne, signedAdjMatrix, hna])

/-- Canonical bijection between graph-supported involutions of `V` and matchings in
`matchingsFinset G`, transporting any matching-dependent sum. -/
private theorem sum_graphInvolution_eq_sum_matchingsFinset {V α : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid α] (G : SimpleGraph V) [DecidableRel G.Adj] (g : Finset (Sym2 V) → α) :
    let isValid : Equiv.Perm V → Prop := fun σ =>
      (∀ v, σ (σ v) = v) ∧ (∀ v, σ v ≠ v → G.Adj (σ v) v)
    let toMatch (σ : Equiv.Perm V) : Finset (Sym2 V) :=
      (Finset.univ.filter fun v : V => σ v ≠ v).image fun v => s(v, σ v)
    ∑ σ ∈ Finset.univ.filter isValid, g (toMatch σ) = ∑ M ∈ matchingsFinset G, g M := by
  classical
  intro isValid toMatch
  let mkFun (M : Finset (Sym2 V)) (v : V) : V :=
    if h : ∃ u : V, s(v, u) ∈ M then h.choose else v
  have hmk_edge {M : Finset (Sym2 V)} (hM : M ∈ matchingsFinset G) {v u : V}
      (hvu : s(v, u) ∈ M) : mkFun M v = u := by
    have hex : ∃ w, s(v, w) ∈ M := ⟨u, hvu⟩
    simp only [mkFun, hex, ↓reduceDIte]
    by_contra hne
    have he_ne : s(v, hex.choose) ≠ s(v, u) := fun heq => by
      rw [Sym2.eq_iff] at heq
      exact heq.elim (fun h => hne h.2) (fun h => hne (h.2.trans h.1))
    exact ((mem_matchingsFinset G).mp hM).2 _ hex.choose_spec _ hvu he_ne v
      ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  have hmk_inv {M : Finset (Sym2 V)} (hM : M ∈ matchingsFinset G) (v : V) :
      mkFun M (mkFun M v) = v := by
    by_cases hex : ∃ u, s(v, u) ∈ M
    · obtain ⟨u, hu⟩ := hex
      rw [hmk_edge hM hu]
      exact hmk_edge hM (Sym2.eq_swap ▸ hu)
    · simp [mkFun, hex]
  have htoMatch_mem {σ : Equiv.Perm V} (hσ : isValid σ) : toMatch σ ∈ matchingsFinset G := by
    obtain ⟨hinv, hadj⟩ := hσ
    rw [mem_matchingsFinset]
    refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne v ⟨hv1, hv2⟩ => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
      exact G.mem_edgeFinset.mpr ((G.adj_comm _ _).mp (hadj v (Finset.mem_filter.mp hv).2))
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he₂
      rw [Sym2.mem_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · exact hne (by rw [h])
      · exact hne (by rw [h, hinv b, Sym2.eq_swap])
      · exact hne (by rw [← h, hinv a, Sym2.eq_swap])
      · exact hne (by rw [show a = b by rw [← hinv a, h, hinv b]])
  let ofMatch (M : Finset (Sym2 V)) : Equiv.Perm V :=
    if hM : M ∈ matchingsFinset G then
      { toFun := mkFun M, invFun := mkFun M, left_inv := hmk_inv hM, right_inv := hmk_inv hM }
    else 1
  refine Finset.sum_nbij' toMatch ofMatch (fun _ hσ => htoMatch_mem (Finset.mem_filter.mp hσ).2)
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro M hM
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => ?_, fun v hne => ?_⟩
    · simp only [ofMatch, hM, ↓reduceDIte, Equiv.coe_fn_mk, hmk_inv hM]
    · simp only [ofMatch, hM, ↓reduceDIte, Equiv.coe_fn_mk] at hne ⊢
      by_cases hex : ∃ u, s(v, u) ∈ M
      · obtain ⟨u, hu⟩ := hex
        rw [hmk_edge hM hu]
        exact (G.adj_comm _ _).mp (G.mem_edgeFinset.mp (((mem_matchingsFinset G).mp hM).1 hu))
      · exact absurd (by simp [mkFun, hex]) hne
  · intro σ hσ
    have hval := (Finset.mem_filter.mp hσ).2
    have hmem := htoMatch_mem hval
    ext v
    simp only [ofMatch, hmem, ↓reduceDIte, Equiv.coe_fn_mk]
    by_cases hv : σ v = v
    · have hno : ¬ ∃ u, s(v, u) ∈ toMatch σ := by
        rintro ⟨u, hu⟩
        obtain ⟨w, hw, hsym⟩ := Finset.mem_image.mp hu
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨rfl, _⟩ | ⟨_, h2⟩
        · exact (Finset.mem_filter.mp hw).2 hv
        · exact (Finset.mem_filter.mp hw).2 (by rw [← h2, hval.1 w] at hv; exact hv.symm)
      simp [mkFun, hno, hv]
    · exact hmk_edge hmem
        (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
  · intro M hM
    ext e
    simp only [toMatch, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, ofMatch,
      hM, ↓reduceDIte, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨v, hne, rfl⟩
      by_cases hex : ∃ u, s(v, u) ∈ M
      · obtain ⟨u, hu⟩ := hex
        rwa [hmk_edge hM hu]
      · exact absurd (by simp [mkFun, hex]) hne
    · intro he
      have hadj := G.mem_edgeFinset.mp (((mem_matchingsFinset G).mp hM).1 he)
      have hmk := Sym2.mk_fst_out_snd_out e
      have hne : e.out.1 ≠ e.out.2 := by rw [← hmk] at hadj; exact G.ne_of_adj hadj
      have hmem : s(e.out.1, e.out.2) ∈ M := hmk.symm ▸ he
      exact ⟨e.out.1, by rw [hmk_edge hM hmem]; exact hne.symm, by rw [hmk_edge hM hmem, hmk]⟩

/-- **Godsil–Gutman theorem** [Godsil and Gutman][GodsilGutman1981]:
the uniform expectation of `(signedAdjMatrix G s).charpoly` over all edge signings
`s : G.edgeFinset → Bool` equals `matchingPoly G`. -/
public theorem expected_charpoly_signedAdj_eq_matchingPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Polynomial.C ((1 / 2 : ℝ) ^ G.edgeFinset.card) *
      ∑ s : {e : Sym2 V // e ∈ G.edgeFinset} → Bool,
        (signedAdjMatrix G (fun e => if h : e ∈ G.edgeFinset then s ⟨e, h⟩ else false)).charpoly =
      matchingPoly G := by
  classical
  let E := {e : Sym2 V // e ∈ G.edgeFinset}
  let extSign : (E → Bool) → Sym2 V → Bool := fun s e =>
    if h : e ∈ G.edgeFinset then s ⟨e, h⟩ else false
  let isValidInv : Equiv.Perm V → Prop := fun σ =>
    (∀ v, σ (σ v) = v) ∧ (∀ v, σ v ≠ v → G.Adj (σ v) v)
  have hexpand : ∑ s : E → Bool, (signedAdjMatrix G (extSign s)).charpoly =
      ∑ σ : Equiv.Perm V,
        Polynomial.C (Equiv.Perm.sign σ : ℝ) *
          ∑ s : E → Bool, ∏ v : V, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v := by
    have hch (s : E → Bool) : (signedAdjMatrix G (extSign s)).charpoly =
        ∑ σ : Equiv.Perm V, Polynomial.C (Equiv.Perm.sign σ : ℝ) *
          ∏ v : V, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v := by
      rw [Matrix.charpoly, Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ => by
        rw [Units.smul_def, zsmul_eq_mul, Polynomial.C_eq_algebraMap, map_intCast]
    simp_rw [hch]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
  rw [hexpand, ← Finset.sum_filter_add_sum_filter_not Finset.univ isValidInv]
  have hzero : ∑ σ ∈ Finset.univ.filter (fun σ => ¬ isValidInv σ),
      Polynomial.C (Equiv.Perm.sign σ : ℝ) *
        ∑ s : E → Bool, ∏ v : V, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v = 0 :=
    Finset.sum_eq_zero fun σ hσ => by
      rw [sum_charmatrix_prod_eq_zero_of_not_inv G (Finset.mem_filter.mp hσ).2, mul_zero]
  rw [hzero, add_zero, Finset.mul_sum]
  change _ = ∑ M ∈ matchingsFinset G, _
  rw [← sum_graphInvolution_eq_sum_matchingsFinset G
    (fun M => ((-1 : ℝ) ^ M.card) • Polynomial.X ^ (Fintype.card V - 2 * M.card))]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  obtain ⟨hinv, hadj⟩ := (Finset.mem_filter.mp hσ).2
  rw [sum_charmatrix_prod_of_inv G hinv hadj, (sign_involution_eq_neg_one_pow σ hinv).1]
  have hpow : Polynomial.C ((1 / 2 : ℝ) ^ G.edgeFinset.card) *
      Polynomial.C ((2 : ℝ) ^ G.edgeFinset.card) = 1 := by
    rw [← map_mul, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, map_one]
  calc Polynomial.C ((1 / 2 : ℝ) ^ G.edgeFinset.card) *
        (Polynomial.C ((-1 : ℝ) ^ _) *
          (Polynomial.C ((2 : ℝ) ^ G.edgeFinset.card) * Polynomial.X ^ _))
      = (Polynomial.C ((1 / 2 : ℝ) ^ G.edgeFinset.card) *
          Polynomial.C ((2 : ℝ) ^ G.edgeFinset.card)) *
        (Polynomial.C ((-1 : ℝ) ^ _) * Polynomial.X ^ _) := by ring
    _ = ((-1 : ℝ) ^ _) • Polynomial.X ^ _ := by rw [hpow, one_mul, Polynomial.C_mul']

/-- Every matching of a finite simple graph `G` covers `2 * M.card` distinct vertices, so
`2 * M.card ≤ Fintype.card V`. -/
private theorem two_mul_card_le_of_mem_matchingsFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : M ∈ matchingsFinset G) :
    2 * M.card ≤ Fintype.card V := by
  obtain ⟨hsub, hdisj⟩ := (mem_matchingsFinset G).mp hM
  have hsum_v : ∑ e ∈ M, e.toFinset.card = 2 * M.card := by
    have h2 : ∀ e ∈ M, e.toFinset.card = 2 := fun e he => by
      have hadj := SimpleGraph.mem_edgeFinset.mp (hsub he)
      rw [← Sym2.mk_fst_out_snd_out e] at hadj ⊢
      exact Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet hadj)
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hsum_v, ← Finset.card_biUnion fun e₁ he₁ e₂ he₂ hne =>
    Finset.disjoint_left.mpr fun w hw1 hw2 =>
      hdisj e₁ he₁ e₂ he₂ hne w ⟨Sym2.mem_toFinset.mp hw1, Sym2.mem_toFinset.mp hw2⟩]
  exact Finset.card_le_univ _

/-- Bijection between matchings of an induced subgraph `G.induce S` and matchings of `G` whose
edges all have both endpoints in `S`. -/
private theorem sum_matchingsFinset_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)]
    {α : Type*} [AddCommMonoid α] (g : Finset (Sym2 V) → α) :
    ∑ M ∈ (matchingsFinset G).filter (fun M => ∀ e ∈ M, ∀ w ∈ e, w ∈ S), g M =
      ∑ M ∈ matchingsFinset (G.induce S), g (M.image (Sym2.map Subtype.val)) := by
  classical
  let emb : S ↪ V := Function.Embedding.subtype _
  refine (Finset.sum_bij (fun M _ => M.image (Sym2.map emb)) ?_ ?_ ?_ (fun _ _ => rfl)).symm
  · intro M hM
    refine Finset.mem_filter.mpr
      ⟨(mem_matchingsFinset G).mpr
        (isMatching_image_map emb emb.injective (fun h => h) ((mem_matchingsFinset _).mp hM)),
      fun e he w hw => ?_⟩
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨w', _, rfl⟩ := Sym2.mem_map.mp hw
    exact w'.property
  · intro M₁ _ M₂ _ heq
    exact Finset.image_injective (Sym2.map.injective emb.injective) heq
  · intro M hM
    obtain ⟨hM_m, hinS⟩ := Finset.mem_filter.mp hM
    obtain ⟨hsub, hdisj⟩ := (mem_matchingsFinset G).mp hM_m
    let M' := (G.induce S).edgeFinset.filter fun e' => Sym2.map emb e' ∈ M
    refine ⟨M', (mem_matchingsFinset _).mpr
      (isMatching_filter_preimage emb emb.injective ⟨hsub, hdisj⟩), ?_⟩
    ext e
    simp only [Finset.mem_image, M', Finset.mem_filter]
    constructor
    · rintro ⟨e', ⟨_, hm⟩, rfl⟩
      exact hm
    · intro heM
      have hmk := Sym2.mk_fst_out_snd_out e
      have h1 : e.out.1 ∈ S := hinS e heM e.out.1 (Sym2.out_fst_mem e)
      have h2 : e.out.2 ∈ S := hinS e heM e.out.2 (Sym2.out_snd_mem e)
      let e' : Sym2 S := s(⟨e.out.1, h1⟩, ⟨e.out.2, h2⟩)
      have hmap : Sym2.map emb e' = e := hmk
      have hadj : (G.induce S).Adj ⟨e.out.1, h1⟩ ⟨e.out.2, h2⟩ := by
        have := G.mem_edgeFinset.mp (hsub heM)
        rwa [← hmk] at this
      exact ⟨e', ⟨SimpleGraph.mem_edgeFinset.mpr hadj, hmap.symm ▸ heM⟩, hmap⟩

/-- Vertex-deletion recurrence for the matching polynomial:
`μ_G(X) = X * μ_{G - v}(X) - ∑_{u ~ v} μ_{G - v - u}(X)`. -/
public theorem matchingPoly_eq_sub_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    matchingPoly G =
      Polynomial.X * matchingPoly (G.induce {w : V | w ≠ v}) -
      ∑ u ∈ G.neighborFinset v, matchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u}) := by
  classical
  let S₁ : Set V := {w : V | w ≠ v}
  let M_avoid := (matchingsFinset G).filter fun M => ∀ e ∈ M, ∀ w ∈ e, w ∈ S₁
  let M_hit (u : V) := (matchingsFinset G).filter fun M => s(v, u) ∈ M
  have hpart : matchingsFinset G = M_avoid ∪ (G.neighborFinset v).biUnion M_hit := by
    ext M
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, M_avoid, M_hit, S₁,
      Set.mem_ofPred_eq]
    refine ⟨fun hM => ?_, fun h => h.elim (·.1) (fun ⟨_, _, hM, _⟩ => hM)⟩
    by_cases hav : ∀ e ∈ M, ∀ w ∈ e, w ≠ v
    · exact Or.inl ⟨hM, hav⟩
    · right
      push Not at hav
      obtain ⟨e, heM, _, hwe, rfl⟩ := hav
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hwe
      exact ⟨u, (SimpleGraph.mem_neighborFinset G _ _).mpr
        (G.mem_edgeFinset.mp (((mem_matchingsFinset G).mp hM).1 heM)), hM, heM⟩
  have hdisj_top : Disjoint M_avoid ((G.neighborFinset v).biUnion M_hit) :=
    Finset.disjoint_left.mpr fun M h1 h2 =>
      let ⟨u, _, hMu⟩ := Finset.mem_biUnion.mp h2
      (Finset.mem_filter.mp h1).2 s(v, u) (Finset.mem_filter.mp hMu).2 v (Sym2.mem_mk_left v u) rfl
  have hdisj_u : (G.neighborFinset v : Set V).PairwiseDisjoint M_hit := fun u₁ _ u₂ _ hne =>
    Finset.disjoint_left.mpr fun M h1 h2 => by
      have he_ne : s(v, u₁) ≠ s(v, u₂) := fun heq =>
        (Sym2.eq_iff.mp heq).elim (fun h => hne h.2) (fun h => hne (h.2.trans h.1))
      exact ((mem_matchingsFinset G).mp (Finset.mem_filter.mp h1).1).2 _
        (Finset.mem_filter.mp h1).2 _ (Finset.mem_filter.mp h2).2 he_ne v
        ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  rw [matchingPoly, show G.edgeFinset.powerset.filter _ = matchingsFinset G from rfl, hpart,
    Finset.sum_union hdisj_top, Finset.sum_biUnion hdisj_u, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · rw [show M_avoid = (matchingsFinset G).filter _ from rfl, sum_matchingsFinset_induce G S₁,
      matchingPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    have hcard_sub : Fintype.card S₁ = Fintype.card V - 1 := by
      rw [Fintype.card_subtype, show (Finset.univ.filter fun w : V => w ∈ S₁) =
        Finset.univ.erase v from Finset.filter_ne' _ _,
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have h2le : 2 * M.card ≤ Fintype.card S₁ := by
      convert two_mul_card_le_of_mem_matchingsFinset hM
    have hv_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    rw [Finset.card_image_of_injective M (Sym2.map.injective Subtype.val_injective), mul_smul_comm,
      ← pow_succ' Polynomial.X]
    congr 2
    convert (by omega : Fintype.card V - 2 * M.card = Fintype.card S₁ - 2 * M.card + 1)
  · refine Finset.sum_congr rfl fun u hu => ?_
    have huv : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
    have hne_vu : v ≠ u := G.ne_of_adj huv
    let S₂ : Set V := {w : V | w ≠ v ∧ w ≠ u}
    let M_sub := (matchingsFinset G).filter fun M => ∀ e ∈ M, ∀ w ∈ e, w ∈ S₂
    have hnot (M : Finset (Sym2 V)) (hM : M ∈ M_sub) : s(v, u) ∉ M := fun h =>
      ((Finset.mem_filter.mp hM).2 s(v, u) h v (Sym2.mem_mk_left _ _)).1 rfl
    trans ∑ M ∈ M_sub,
        ((-1 : ℝ) ^ (M.card + 1)) • Polynomial.X ^ (Fintype.card V - 2 * (M.card + 1))
    · refine (Finset.sum_nbij' (fun M => insert s(v, u) M) (fun M => M.erase s(v, u)) ?_ ?_
        (fun M hM => Finset.erase_insert (hnot M hM))
        (fun M hM => Finset.insert_erase (Finset.mem_filter.mp hM).2)
        (fun M hM => by rw [Finset.card_insert_of_notMem (hnot M hM)])).symm
      · intro M hM
        obtain ⟨hsub, hdisj⟩ := (mem_matchingsFinset G).mp (Finset.mem_filter.mp hM).1
        have hav := (Finset.mem_filter.mp hM).2
        refine Finset.mem_filter.mpr ⟨(mem_matchingsFinset G).mpr
          ⟨Finset.insert_subset (G.mem_edgeFinset.mpr huv) hsub, fun e₁ h1 e₂ h2 hne w hw => ?_⟩,
          Finset.mem_insert_self _ _⟩
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
        rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact hne rfl
        · exact (Sym2.mem_iff.mp hw.1).elim (hav _ h2' _ hw.2).1 (hav _ h2' _ hw.2).2
        · exact (Sym2.mem_iff.mp hw.2).elim (hav _ h1' _ hw.1).1 (hav _ h1' _ hw.1).2
        · exact hdisj _ h1' _ h2' hne w hw
      · intro M hM
        obtain ⟨hsub, hdisj⟩ := (mem_matchingsFinset G).mp (Finset.mem_filter.mp hM).1
        have hvu_in := (Finset.mem_filter.mp hM).2
        refine Finset.mem_filter.mpr ⟨(mem_matchingsFinset G).mpr
          ⟨(Finset.erase_subset _ _).trans hsub, fun e₁ h1 e₂ h2 =>
            hdisj e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2)⟩,
          fun e he w hw =>
            ⟨fun hv => hdisj e (Finset.mem_erase.mp he).2 _ hvu_in (Finset.mem_erase.mp he).1
              v ⟨hv ▸ hw, Sym2.mem_mk_left _ _⟩,
             fun hu' => hdisj e (Finset.mem_erase.mp he).2 _ hvu_in (Finset.mem_erase.mp he).1
              u ⟨hu' ▸ hw, Sym2.mem_mk_right _ _⟩⟩⟩
    · rw [show M_sub = (matchingsFinset G).filter _ from rfl, sum_matchingsFinset_induce G S₂,
        matchingPoly, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun M _ => ?_
      have hcard_sub : Fintype.card S₂ = Fintype.card V - 2 := by
        rw [Fintype.card_subtype, show (Finset.univ.filter fun w : V => w ∈ S₂) =
          (Finset.univ.erase v).erase u from Finset.ext fun w => by simp [S₂, and_comm],
          ← Finset.card_univ]
        have := Finset.mem_erase.mpr ⟨hne_vu.symm, Finset.mem_univ u⟩
        have := Finset.mem_univ v
        finset_card
      rw [Finset.card_image_of_injective M (Sym2.map.injective Subtype.val_injective), pow_succ,
        mul_neg_one, neg_smul,
        show Fintype.card V - 2 * (M.card + 1) = Fintype.card S₂ - 2 * M.card by omega]

/-- Isomorphic finite simple graphs have the same matching polynomial. -/
public theorem matchingPoly_congr_iso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    matchingPoly G₁ = matchingPoly G₂ := by
  simp only [matchingPoly]
  change ∑ M ∈ matchingsFinset G₁, _ = ∑ M ∈ matchingsFinset G₂, _
  refine Finset.sum_bij (fun M _ => M.image (Sym2.map e)) ?_ ?_ ?_ ?_
  · intro M hM
    exact image_map_mem_matchingsFinset e e.injective (fun h => e.map_rel_iff.mpr h) hM
  · intro M₁ _ M₂ _ heq
    exact Finset.image_injective (Sym2.map.injective e.injective) heq
  · intro M hM
    refine ⟨M.image (Sym2.map e.symm),
      image_map_mem_matchingsFinset e.symm e.symm.injective
        (fun h => e.symm.map_rel_iff.mpr h) hM, ?_⟩
    rw [Finset.image_image]
    have hid : (Sym2.map e ∘ Sym2.map e.symm) = id := by
      funext s; induction s using Sym2.ind; simp
    simp [hid]
  · intro M _
    rw [Finset.card_image_of_injective M (Sym2.map.injective e.injective),
      Fintype.card_congr e.toEquiv]

/-- Inductive core of the Heilmann–Lieb matching-polynomial root bound
[Heilmann and Lieb][HeilmannLieb1972]: for `2 ≤ d` and `x ≥ 2 √(d - 1)`,
every graph `G` of max degree `≤ d` satisfies `0 < μ_G(x)`, and for every vertex `v` of degree
`≤ d - 1`, `√(d - 1) * μ_{G - v}(x) < μ_G(x)`. -/
private theorem heilmannLieb_ind {d : ℕ} (hd2 : 2 ≤ d) {x : ℝ}
    (hx : 2 * Real.sqrt ((d : ℝ) - 1) ≤ x) :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → (∀ v : V, G.degree v ≤ d) →
      0 < (matchingPoly G).eval x ∧
      (∀ v : V, G.degree v ≤ d - 1 →
        Real.sqrt ((d : ℝ) - 1) * (matchingPoly (G.induce {w : V | w ≠ v})).eval x <
          (matchingPoly G).eval x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ _ G _ hcard hdeg
    set α := Real.sqrt ((d : ℝ) - 1)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (by cast_linarith)
    have hα_sq : α * α = (d : ℝ) - 1 := Real.mul_self_sqrt (by cast_linarith)
    have hstep (v : V) (c : ℝ) (hc : c ≤ x - (G.degree v : ℝ) / α) (hcx : c < x) :
        0 < (matchingPoly (G.induce {w : V | w ≠ v})).eval x ∧
        c * (matchingPoly (G.induce {w : V | w ≠ v})).eval x < (matchingPoly G).eval x := by
      let V₁ := {w : V // w ≠ v}
      let G₁ := G.induce {w : V | w ≠ v}
      have hcard₁_lt : Fintype.card V₁ < m := by
        have hpos : 0 < m := hcard ▸ Fintype.card_pos_iff.mpr ⟨v⟩
        rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ, hcard]
        omega
      have hnb_sub (w : V₁) : (G₁.neighborFinset w).image Subtype.val ⊆ G.neighborFinset w.val :=
        fun z hz => by
          obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
          exact (SimpleGraph.mem_neighborFinset G _ _).mpr
            ((SimpleGraph.mem_neighborFinset G₁ _ _).mp hz')
      have hdeg₁ : ∀ w : V₁, G₁.degree w ≤ d := fun w => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← Finset.card_image_of_injective _ Subtype.val_injective]
        exact (Finset.card_le_card (hnb_sub w)).trans
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg w.val)
      obtain ⟨hpos₁, hratio₁⟩ := ih (Fintype.card V₁) hcard₁_lt G₁ rfl hdeg₁
      have hrec : (matchingPoly G).eval x =
          x * (matchingPoly G₁).eval x -
            ∑ u ∈ G.neighborFinset v,
              (matchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u})).eval x := by
        rw [matchingPoly_eq_sub_sum G v, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_X]
        congr 1
        exact map_sum (Polynomial.evalRingHom x) _ _
      have hterm : ∀ u ∈ G.neighborFinset v,
          (matchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u})).eval x <
            (1 / α) * (matchingPoly G₁).eval x := fun u hu => by
        have huv : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
        let u₁ : V₁ := ⟨u, (G.ne_of_adj huv).symm⟩
        have hu₁_deg : G₁.degree u₁ ≤ d - 1 := by
          have hlt : G₁.degree u₁ < G.degree u := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree,
              ← SimpleGraph.card_neighborFinset_eq_degree,
              ← Finset.card_image_of_injective _ Subtype.val_injective]
            refine Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨hnb_sub u₁, fun heq => ?_⟩)
            obtain ⟨z', _, hz'⟩ := Finset.mem_image.mp
              (heq.symm ▸ (SimpleGraph.mem_neighborFinset G u v).mpr huv.symm)
            exact z'.property hz'
          have := hdeg u
          omega
        let eIso : G.induce {w : V | w ≠ v ∧ w ≠ u} ≃g G₁.induce {w₁ : V₁ | w₁ ≠ u₁} :=
          { toFun := fun w =>
              ⟨⟨w.val, w.property.1⟩, fun h => w.property.2 (congrArg Subtype.val h)⟩
            invFun := fun w => ⟨w.val.val, w.val.property, fun h => w.property (Subtype.ext h)⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
        rw [matchingPoly_congr_iso eIso, one_div, inv_mul_eq_div, lt_div_iff₀ hα_pos, mul_comm]
        exact hratio₁ u₁ hu₁_deg
      have hsum_eq : ∑ _u ∈ G.neighborFinset v, (1 / α) * (matchingPoly G₁).eval x =
          ((G.degree v : ℝ) / α) * (matchingPoly G₁).eval x := by
        rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
        ring
      refine ⟨hpos₁, ?_⟩
      by_cases hne : (G.neighborFinset v).Nonempty
      · have hsum_lt := (Finset.sum_lt_sum_of_nonempty hne hterm).trans_eq hsum_eq
        have hmul := mul_le_mul_of_nonneg_right hc hpos₁.le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, sub_zero] at hrec
        rw [hrec]
        exact mul_lt_mul_of_pos_right hcx hpos₁
    refine ⟨?_, fun v hv => ?_⟩
    · by_cases hempty : IsEmpty V
      · have hm0 : matchingsFinset G = {∅} := Finset.ext fun M => by
          simp only [mem_matchingsFinset, Finset.mem_singleton]
          exact ⟨fun _ => Finset.ext fun e => (IsEmpty.false (Quot.out e).1).elim,
            by rintro rfl; exact ⟨Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim⟩⟩
        rw [matchingPoly, show G.edgeFinset.powerset.filter _ = matchingsFinset G from rfl, hm0,
          Finset.sum_singleton, Finset.card_empty, Fintype.card_eq_zero]
        simp
      · obtain ⟨v₀⟩ := not_isEmpty_iff.mp hempty
        have hd_le : (G.degree v₀ : ℝ) / α ≤ 2 * α :=
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hdeg v₀)) hα_pos.le).trans
            ((div_le_iff₀ hα_pos).mpr (by rw [mul_assoc, hα_sq]; cast_linarith))
        simpa using (hstep v₀ 0 (by linarith) (by linarith)).2
    · have hv_le : (G.degree v : ℝ) / α ≤ α := by
        have : G.degree v + 1 ≤ d := by omega
        exact (div_le_div_of_nonneg_right (by cast_linarith) hα_pos.le).trans_eq
          ((div_eq_iff hα_pos.ne').mpr hα_sq.symm)
      exact (hstep v α (by linarith) (by linarith)).2

/-- **Strict Heilmann–Lieb matching-polynomial root bound**
[Heilmann and Lieb][HeilmannLieb1972]: for every `2 ≤ d`, every finite simple graph
`G` of maximum degree at most `d`, and every `x ≥ 2 √(d - 1)`, `(matchingPoly G).eval x > 0`. -/
public theorem matchingPoly_pos_of_two_mul_sqrt_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d) {x : ℝ} (hx : 2 * Real.sqrt ((d : ℝ) - 1) ≤ x) :
    0 < (matchingPoly G).eval x :=
  (heilmannLieb_ind hd2 hx (Fintype.card V) G rfl hdeg).1

/-- **Heilmann–Lieb matching-polynomial root bound**
[Heilmann and Lieb][HeilmannLieb1972]: for every `2 ≤ d`, every finite simple graph
`G` of maximum degree at most `d`, and every `x > 2 √(d - 1)`, `(matchingPoly G).eval x > 0`. -/
public theorem matchingPoly_pos_of_two_mul_sqrt_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d) {x : ℝ} (hx : 2 * Real.sqrt ((d : ℝ) - 1) < x) :
    0 < (matchingPoly G).eval x :=
  matchingPoly_pos_of_two_mul_sqrt_le G hd2 hdeg hx.le

/-- Every real root of the matching polynomial of a graph of maximum degree at most `d` (`2 ≤ d`)
is at most `2 √(d - 1)`. -/
private theorem matchingPoly_roots_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d) :
    ∀ r ∈ (matchingPoly G).roots, r ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
  intro r hr
  by_contra hgt
  push Not at hgt
  have hpos := matchingPoly_pos_of_two_mul_sqrt_lt G hd2 hdeg hgt
  have hzero : (matchingPoly G).eval r = 0 := Polynomial.isRoot_of_mem_roots hr
  linarith

end MatchingPolynomial

/-! ### Section 4: Interlacing Signing Theorem, Ramanujan 2-Lifts, and Infinite Families -/

section RamanujanFamilies

/-- **Marcus–Spielman–Srivastava signing theorem**
[Marcus, Spielman, and Srivastava][MarcusSpielmanSrivastava2015]:
every `d`-regular simple graph (`2 ≤ d`) admits an edge signing `s : Sym2 V → Bool` such that
every real root of `(signedAdjMatrix G s).charpoly` is at most `2 √(d - 1)`. -/
public theorem exists_signing_charpoly_roots_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d)
    (hd : G.IsRegularOfDegree d) :
    ∃ s : Sym2 V → Bool,
      ∀ r ∈ (signedAdjMatrix G s).charpoly.roots, r ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
  classical
  let E := {e : Sym2 V // e ∈ G.edgeFinset}
  let eEquiv : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let extSign (s : E → Bool) (e : Sym2 V) : Bool :=
    if h : e ∈ G.edgeFinset then s ⟨e, h⟩ else false
  let W (t : E → ℝ) : Polynomial ℝ :=
    ∑ s : E → Bool, Polynomial.C (∏ e : E, if s e then t e else 1 - t e) *
      (signedAdjMatrix G (extSign s)).charpoly
  let B : ℝ := 2 * Real.sqrt ((d : ℝ) - 1)
  have hW_update (t : E → ℝ) (ej : E) (τ : ℝ) :
      W (Function.update t ej τ) =
        Polynomial.C (1 - τ) * W (Function.update t ej 0) +
        Polynomial.C τ * W (Function.update t ej 1) := by
    simp only [W, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← map_mul, ← map_mul, ← map_add]
    congr 2
    have hrest (r : ℝ) : ∀ e ∈ Finset.univ.erase ej,
        (if s e then Function.update t ej r e else 1 - Function.update t ej r e) =
          if s e then Function.update t ej τ e else 1 - Function.update t ej τ e :=
      fun e he => by simp [Function.update_of_ne (Finset.mem_erase.mp he).1]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ej),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ej),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ej),
      Finset.prod_congr rfl (hrest 0), Finset.prod_congr rfl (hrest 1)]
    simp only [Function.update_self]
    cases s ej <;> simp
  have hwalk : ∀ k : ℕ, k ≤ Fintype.card E →
      ∃ t : E → ℝ, (∀ e, if (eEquiv.symm e).val < k then t e = 0 ∨ t e = 1 else t e = 1 / 2) ∧
        ∀ r ∈ (W t).roots, r ≤ B := by
    intro k
    induction k with
    | zero =>
      refine fun _ => ⟨fun _ => 1 / 2, fun _ => by simp, ?_⟩
      have hprod (s : E → Bool) : (∏ e : E, if s e then (1 / 2 : ℝ) else 1 - 1 / 2) =
          (1 / 2 : ℝ) ^ G.edgeFinset.card := by
        simp_rw [show ∀ e : E, (if s e then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 from
          fun e => by cases s e <;> norm_num]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      rw [show W (fun _ => 1 / 2) = matchingPoly G by
        simpa only [W, hprod, ← Finset.mul_sum] using expected_charpoly_signedAdj_eq_matchingPoly G]
      exact matchingPoly_roots_le G hd2 fun v => (hd v).le
    | succ j ih =>
      intro hj
      obtain ⟨t, ht, ht_B⟩ := ih (Nat.le_of_lt hj)
      let ej : E := eEquiv ⟨j, hj⟩
      have ht_unit (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (e : E) :
          0 ≤ Function.update t ej τ e ∧ Function.update t ej τ e ≤ 1 := by
        by_cases he : e = ej
        · exact he ▸ by simpa using And.intro h0 h1
        · rw [Function.update_of_ne he]
          have hte := ht e
          split_ifs at hte
          · rcases hte with h | h <;> exact ⟨by linarith, by linarith⟩
          · exact ⟨by linarith, by linarith⟩
      have hcard_upd (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :=
        weighted_signedAdj_charpoly_roots_card G (Function.update t ej τ)
          (fun e => (ht_unit τ h0 h1 e).1) (fun e => (ht_unit τ h0 h1 e).2)
      have hstep_ok (b : ℝ) (hb : b = 0 ∨ b = 1)
          (hB : ∀ r ∈ (W (Function.update t ej b)).roots, r ≤ B) :
          ∃ t' : E → ℝ, (∀ e, if (eEquiv.symm e).val < j + 1 then t' e = 0 ∨ t' e = 1
            else t' e = 1 / 2) ∧ ∀ r ∈ (W t').roots, r ≤ B :=
        ⟨Function.update t ej b, fun e => by
          by_cases he : e = ej
          · subst he
            simp [ej, hb]
          · rw [Function.update_of_ne he]
            have hne : (eEquiv.symm e).val ≠ j := fun h => he (by
              simpa [ej] using congrArg eEquiv (Fin.ext (b := ⟨j, hj⟩) h))
            have hte := ht e
            split_ifs at hte ⊢ <;> first | exact hte | omega, hB⟩
      have htej : t ej = 1 / 2 := by simpa [ej] using ht ej
      exact (exists_roots_le_of_convex_splits (hcard_upd 0 le_rfl zero_le_one).1
        (hcard_upd 1 zero_le_one le_rfl).1 (hcard_upd 0 le_rfl zero_le_one).2.1
        (hcard_upd 1 zero_le_one le_rfl).2.1
        (fun τ h0 h1 => by rw [← hW_update t ej τ]; exact (hcard_upd τ h0 h1).2.2)
        (t₀ := 1 / 2) (by norm_num) (by norm_num) (by
          rw [← hW_update t ej (1 / 2), Function.update_eq_self_iff.mpr htej.symm]
          exact ht_B)).elim (hstep_ok 0 (Or.inl rfl)) (hstep_ok 1 (Or.inr rfl))
  obtain ⟨t, ht, ht_B⟩ := hwalk (Fintype.card E) le_rfl
  have ht_bin (e : E) : t e = 0 ∨ t e = 1 := by simpa [(eEquiv.symm e).isLt] using ht e
  let s₀ : E → Bool := fun e => decide (t e = 1)
  refine ⟨extSign s₀, ?_⟩
  rw [← show W t = (signedAdjMatrix G (extSign s₀)).charpoly by
    simp only [W]
    rw [Finset.sum_eq_single_of_mem s₀ (Finset.mem_univ _)]
    · rw [Finset.prod_eq_one fun e _ => by
        rcases ht_bin e with h | h <;> simp [s₀, h], map_one, one_mul]
    · intro s _ hne
      obtain ⟨e, he⟩ := Function.ne_iff.mp hne
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (by
        rcases ht_bin e with h | h <;> cases hs : s e <;> simp_all [s₀]),
        map_zero, zero_mul]]
  exact ht_B

/-- The signed adjacency matrix of any simple graph is symmetric (`IsSymm`). -/
public theorem signedAdjMatrix_isSymm {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sym2 V → Bool) :
    (signedAdjMatrix G s).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, signedAdjMatrix, Matrix.of_apply]
  by_cases h : G.Adj v u
  · have h' : G.Adj u v := (G.adj_comm v u).mp h
    simp [h, h', Sym2.eq_swap]
  · have h' : ¬ G.Adj u v := fun hc => h ((G.adj_comm u v).mp hc)
    simp [h, h']

/-- The signed adjacency matrix of any simple graph is real symmetric (`IsHermitian`). -/
private theorem signedAdjMatrix_isHermitian {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sym2 V → Bool) :
    (signedAdjMatrix G s).IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (signedAdjMatrix_isSymm G s).eq

/-- For any bipartite graph (`c : G.Coloring Bool`), the signed adjacency matrix `A_s` satisfies
`D * A_s * D = -A_s` for the bipartition sign matrix `D = diag(±1)`. -/
private theorem signedAdjMatrix_conj_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sym2 V → Bool) (c : G.Coloring Bool) :
    let D : Matrix V V ℝ := Matrix.diagonal fun v => if c v then (1 : ℝ) else -1
    D * signedAdjMatrix G s * D = -signedAdjMatrix G s := by
  intro D
  ext u v
  simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, signedAdjMatrix,
    Matrix.of_apply]
  by_cases hadj : G.Adj u v
  · have hne : c u ≠ c v := c.valid hadj
    simp only [hadj, ↓reduceIte]
    cases hcu : c u <;> cases hcv : c v <;> simp_all
    cases s s(u, v) <;> simp
  · simp [hadj]

/-- Evaluating the characteristic polynomial of a real matrix `A` at `μ` gives `det(μ I - A)`. -/
private theorem eval_charpoly_eq_det_scalar_sub {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (μ : ℝ) :
    A.charpoly.eval μ = (Matrix.scalar V μ - A).det := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  change Polynomial.evalRingHom μ _ = _
  rw [RingHom.map_det]
  congr 1; apply Matrix.ext; intro u v
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, map_sub]
  by_cases huv : u = v <;> simp [huv]

/-- For any bipartite graph (`c : G.Coloring Bool`), the characteristic polynomial roots of
`signedAdjMatrix G s` are symmetric about `0`: if `r` is a root, so is `-r`. -/
public theorem neg_mem_roots_signedAdj_of_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sym2 V → Bool) (c : G.Coloring Bool)
    {r : ℝ} (hr : r ∈ (signedAdjMatrix G s).charpoly.roots) :
    -r ∈ (signedAdjMatrix G s).charpoly.roots := by
  let D : Matrix V V ℝ := Matrix.diagonal fun v => if c v then (1 : ℝ) else -1
  have hconj := signedAdjMatrix_conj_bipartite G s c
  have hroot : (signedAdjMatrix G s).charpoly.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
  have hdet : (Matrix.scalar V r - signedAdjMatrix G s).det = 0 := by
    rw [← eval_charpoly_eq_det_scalar_sub]; exact hroot
  have hdet_neg : (Matrix.scalar V (-r) - signedAdjMatrix G s).det = 0 := by
    have hmat : D * (-(Matrix.scalar V r - signedAdjMatrix G s)) * D =
        Matrix.scalar V (-r) - signedAdjMatrix G s := by
      rw [neg_sub, Matrix.mul_sub, Matrix.sub_mul, hconj]
      have hDsc : D * Matrix.scalar V r * D = Matrix.scalar V r := by
        ext u v
        simp only [D, Matrix.mul_diagonal, Matrix.scalar_apply, Matrix.diagonal_apply]
        by_cases huv : u = v
        · subst huv; cases c u <;> simp
        · simp [huv]
      rw [hDsc]
      ext u v
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
      by_cases huv : u = v <;> simp [huv, sub_eq_add_neg, add_comm]
    rw [← hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_neg, hdet, mul_zero, mul_zero, zero_mul]
  rw [Polynomial.mem_roots (signedAdjMatrix G s).charpoly_monic.ne_zero, Polynomial.IsRoot,
    eval_charpoly_eq_det_scalar_sub]
  exact hdet_neg

/-- Every spectral-theorem eigenvalue of a real symmetric matrix `A` is a root of `A.charpoly`. -/
private theorem eigenvalue_mem_charpoly_roots {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : V) :
    hA.eigenvalues i ∈ A.charpoly.roots := by
  let b := hA.eigenvectorBasis
  rw [Polynomial.mem_roots A.charpoly_monic.ne_zero]
  have heig : A *ᵥ (b i).ofLp = (hA.eigenvalues i) • (b i).ofLp := hA.mulVec_eigenvectorBasis i
  have hker : (Matrix.scalar V (hA.eigenvalues i) - A) *ᵥ (b i).ofLp = 0 := by
    ext v
    simp [Matrix.sub_mulVec, Matrix.scalar_apply, heig]
  have hv_ne : (b i).ofLp ≠ 0 := by
    intro h0
    have hn : ‖b i‖ = 1 := b.orthonormal.1 i
    have hb0 : b i = 0 := by ext v; exact congrFun h0 v
    rw [hb0, norm_zero] at hn
    exact zero_ne_one hn
  have hdet : (Matrix.scalar V (hA.eigenvalues i) - A).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨(b i).ofLp, hv_ne, hker⟩
  exact (eval_charpoly_eq_det_scalar_sub A (hA.eigenvalues i)).trans hdet

/-- For a real symmetric matrix `A` whose eigenvalues all satisfy `|hA.eigenvalues i| ≤ B`,
the quadratic form satisfies `|f ⬝ᵥ (A *ᵥ f)| ≤ B * (f ⬝ᵥ f)` for every `f : V → ℝ`. -/
private theorem abs_dotProduct_mulVec_le_of_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {B : ℝ}
    (hval_le : ∀ i : V, |hA.eigenvalues i| ≤ B) (f : V → ℝ) :
    |f ⬝ᵥ (A *ᵥ f)| ≤ B * (f ⬝ᵥ f) := by
  let b := hA.eigenvectorBasis
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 f
  let coeff : V → ℝ := fun i => @inner ℝ _ _ (b i) x
  have hx_eq : x = ∑ i : V, coeff i • b i := (b.sum_repr' x).symm
  have hf_eq : f = ∑ i : V, coeff i • (b i).ofLp := by
    ext v
    have := congrArg (fun y : EuclideanSpace ℝ V => y.ofLp v) hx_eq
    simpa [x] using this
  have horth : ∀ i j : V, (b i).ofLp ⬝ᵥ (b j).ofLp = if i = j then 1 else 0 := by
    intro i j
    have h1 : @inner ℝ _ _ (b i) (b j) = (b i).ofLp ⬝ᵥ (b j).ofLp := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [← h1]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    · simp only [hij, ↓reduceIte]
      exact b.orthonormal.2 hij
  have hnorm_eq : f ⬝ᵥ f = ∑ i : V, (coeff i) ^ 2 := by
    conv_lhs => rw [hf_eq]
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, horth]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  have hquad_eq : f ⬝ᵥ (A *ᵥ f) = ∑ i : V, hA.eigenvalues i * (coeff i) ^ 2 := by
    have hAb : ∀ i : V, A *ᵥ (b i).ofLp = hA.eigenvalues i • (b i).ofLp :=
      fun i => hA.mulVec_eigenvectorBasis i
    conv_lhs => rw [hf_eq]
    rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [hAb, dotProduct_smul, smul_eq_mul, horth]
    simp [sq, mul_comm, mul_left_comm]
  rw [hquad_eq, hnorm_eq, Finset.mul_sum]
  calc |∑ i : V, hA.eigenvalues i * coeff i ^ 2|
      ≤ ∑ i : V, |hA.eigenvalues i * coeff i ^ 2| :=
        Finset.abs_sum_le_sum_abs (fun i => hA.eigenvalues i * coeff i ^ 2) Finset.univ
    _ = ∑ i : V, |hA.eigenvalues i| * coeff i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg (coeff i))]
    _ ≤ ∑ i : V, B * coeff i ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hval_le i) (sq_nonneg _)

/-- For a real symmetric matrix `A` whose eigenvalues all satisfy `|λ| ≤ B`, the quadratic form
satisfies `|f ⬝ᵥ (A *ᵥ f)| ≤ B * (f ⬝ᵥ f)` for every `f : V → ℝ`. -/
private theorem abs_dotProduct_mulVec_le_of_charpoly_roots {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {B : ℝ}
    (hroots : ∀ r ∈ A.charpoly.roots, |r| ≤ B) (f : V → ℝ) :
    |f ⬝ᵥ (A *ᵥ f)| ≤ B * (f ⬝ᵥ f) :=
  abs_dotProduct_mulVec_le_of_eigenvalues hA
    (fun i => hroots (hA.eigenvalues i) (eigenvalue_mem_charpoly_roots hA i)) f

/-- On nonempty `V`, if every root of the characteristic polynomial of a real symmetric matrix `A`
satisfies `|r| < B`, then there exists `0 ≤ γ < B` bounding `|f ⬝ᵥ (A *ᵥ f)| ≤ γ * (f ⬝ᵥ f)` for
every `f : V → ℝ`. -/
public theorem exists_strict_quad_bound_of_charpoly_roots_lt {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsSymm) {B : ℝ}
    (hroots : ∀ r ∈ A.charpoly.roots, |r| < B) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < B ∧ ∀ f : V → ℝ, |f ⬝ᵥ (A *ᵥ f)| ≤ γ * (f ⬝ᵥ f) := by
  have hH : A.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  let γ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : V => |hH.eigenvalues i|
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hγ_nn : 0 ≤ γ :=
    (abs_nonneg (hH.eigenvalues v₀)).trans
      (Finset.le_sup' (fun i : V => |hH.eigenvalues i|) (Finset.mem_univ v₀))
  have hγ_lt : γ < B :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ =>
      hroots (hH.eigenvalues i) (eigenvalue_mem_charpoly_roots hH i)
  exact ⟨γ, hγ_nn, hγ_lt, abs_dotProduct_mulVec_le_of_eigenvalues hH
    fun i => Finset.le_sup' (fun j : V => |hH.eigenvalues j|) (Finset.mem_univ i)⟩

/-- Parameterized 2-lift bipartite Rayleigh-bound transfer: if `G` is `d`-regular with 2-coloring
`c` and nontrivial Rayleigh bound `B`, and `s : Sym2 V → Bool` is an edge signing whose signed
adjacency quadratic form is bounded by `B` everywhere, then `twoLift G s` is `d`-regular with a
lifted 2-coloring and the same nontrivial Rayleigh bound `B`. -/
public theorem twoLift_bipartite_rayleigh_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (c : G.Coloring Bool) {B : ℝ}
    (hquad : ∀ f : V → ℝ,
      (∑ v : V, f v = 0) →
      (∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0) →
      |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ B * (f ⬝ᵥ f))
    (s : Sym2 V → Bool)
    (hAs_bound : ∀ g : V → ℝ, |g ⬝ᵥ (signedAdjMatrix G s *ᵥ g)| ≤ B * (g ⬝ᵥ g)) :
    ∀ [DecidableRel (twoLift G s).Adj],
      (twoLift G s).IsRegularOfDegree d ∧
      ∃ c_lift : (twoLift G s).Coloring Bool,
        ∀ f : V × Fin 2 → ℝ,
          (∑ p : V × Fin 2, f p = 0) →
          (∑ p : V × Fin 2, (if c_lift p then (1 : ℝ) else -1) * f p = 0) →
          |f ⬝ᵥ ((twoLift G s).adjMatrix ℝ *ᵥ f)| ≤ B * (f ⬝ᵥ f) := by
  classical
  intro _
  have hreg_lift : (twoLift G s).IsRegularOfDegree d := by
    intro ⟨u, a⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hreg u,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨v, b⟩ hv
      exact (SimpleGraph.mem_neighborFinset G u v).mpr
        (((SimpleGraph.mem_neighborFinset (twoLift G s) (u, a) (v, b)).mp hv).1)
    · intro ⟨v₁, b₁⟩ h1 ⟨v₂, b₂⟩ h2 heq
      dsimp only at heq
      subst heq
      have ha1 := ((SimpleGraph.mem_neighborFinset (twoLift G s) (u, a) (v₁, b₁)).mp h1).2
      have ha2 := ((SimpleGraph.mem_neighborFinset (twoLift G s) (u, a) (v₁, b₂)).mp h2).2
      refine Prod.ext rfl ?_
      split_ifs at ha1 ha2
      · fin_cases a <;> fin_cases b₁ <;> fin_cases b₂ <;> simp_all
      · exact ha1.symm.trans ha2
    · intro v hv
      have hadj : G.Adj u v := (SimpleGraph.mem_neighborFinset G u v).mp hv
      refine ⟨(v, if s s(u, v) then 1 - a else a), ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      refine ⟨hadj, ?_⟩
      split_ifs with hs_uv
      · fin_cases a <;> simp
      · rfl
  let c_lift : (twoLift G s).Coloring Bool :=
    SimpleGraph.Coloring.mk (fun p => c p.1) fun h => c.valid h.1
  refine ⟨hreg_lift, c_lift, ?_⟩
  intro f hf1 hf2
  let fpos : V → ℝ := fun u => f (u, 0) + f (u, 1)
  let fneg : V → ℝ := fun u => f (u, 0) - f (u, 1)
  have hfpos1 : ∑ u : V, fpos u = 0 := by
    simpa [fpos, Fintype.sum_prod_type, Fin.sum_univ_two] using hf1
  have hfpos2 : ∑ u : V, (if c u then (1 : ℝ) else -1) * fpos u = 0 := by
    have hc_app : ∀ p : V × Fin 2, c_lift p = c p.1 := fun _ => rfl
    have h := hf2
    simp_rw [hc_app] at h
    rw [Fintype.sum_prod_type] at h
    simp only [Fin.sum_univ_two] at h
    simpa [fpos, mul_add] using h
  have hparseval : 2 * (f ⬝ᵥ f) = fpos ⬝ᵥ fpos + fneg ⬝ᵥ fneg := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum,
      ← Finset.sum_add_distrib, fpos, fneg]
    refine Finset.sum_congr rfl fun u _ => by ring
  have hquad_split : 2 * (f ⬝ᵥ ((twoLift G s).adjMatrix ℝ *ᵥ f)) =
      fpos ⬝ᵥ (G.adjMatrix ℝ *ᵥ fpos) + fneg ⬝ᵥ (signedAdjMatrix G s *ᵥ fneg) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Finset.mul_sum, ← Finset.sum_add_distrib, SimpleGraph.adjMatrix_apply,
      signedAdjMatrix, Matrix.of_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj u v
    · cases hs_uv : s s(u, v) <;>
        simp only [twoLift, hadj, hs_uv, ↓reduceIte, Bool.false_eq_true, fpos, fneg, ne_eq,
          Fin.isValue, zero_ne_one, one_ne_zero, not_false_eq_true, not_true_eq_false,
          and_true, and_false] <;>
        ring
    · simp [twoLift, hadj]
  have h1 : |fpos ⬝ᵥ (G.adjMatrix ℝ *ᵥ fpos)| ≤ B * (fpos ⬝ᵥ fpos) := hquad fpos hfpos1 hfpos2
  have h2 : |fneg ⬝ᵥ (signedAdjMatrix G s *ᵥ fneg)| ≤ B * (fneg ⬝ᵥ fneg) := hAs_bound fneg
  have htot : 2 * |f ⬝ᵥ ((twoLift G s).adjMatrix ℝ *ᵥ f)| ≤ 2 * (B * (f ⬝ᵥ f)) := by
    calc 2 * |f ⬝ᵥ ((twoLift G s).adjMatrix ℝ *ᵥ f)|
        = |2 * (f ⬝ᵥ ((twoLift G s).adjMatrix ℝ *ᵥ f))| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = |fpos ⬝ᵥ (G.adjMatrix ℝ *ᵥ fpos) + fneg ⬝ᵥ (signedAdjMatrix G s *ᵥ fneg)| := by
          rw [hquad_split]
      _ ≤ |fpos ⬝ᵥ (G.adjMatrix ℝ *ᵥ fpos)| + |fneg ⬝ᵥ (signedAdjMatrix G s *ᵥ fneg)| :=
          abs_add_le _ _
      _ ≤ B * (fpos ⬝ᵥ fpos) + B * (fneg ⬝ᵥ fneg) := add_le_add h1 h2
      _ = B * (2 * (f ⬝ᵥ f)) := by rw [← mul_add, ← hparseval]
      _ = 2 * (B * (f ⬝ᵥ f)) := by ring
  linarith

/-- **Ramanujan 2-lift preservation**
[Marcus, Spielman, and Srivastava][MarcusSpielmanSrivastava2015]:
if `G` is a `d`-regular bipartite Ramanujan graph (`2 ≤ d`), then there exists an edge signing
`s : Sym2 V → Bool` such that its 2-lift `twoLift G s` is also `d`-regular bipartite Ramanujan. -/
public theorem isRamanujanBipartite_twoLift {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d)
    (hR : IsRamanujanBipartite G d) :
    ∃ s : Sym2 V → Bool, ∀ [DecidableRel (twoLift G s).Adj],
      IsRamanujanBipartite (twoLift G s) d := by
  classical
  obtain ⟨hreg, c, hquad⟩ := hR
  obtain ⟨s, hs⟩ := exists_signing_charpoly_roots_le G hd2 hreg
  refine ⟨s, fun {_} => ?_⟩
  have habs_roots : ∀ r ∈ (signedAdjMatrix G s).charpoly.roots,
      |r| ≤ 2 * Real.sqrt ((d : ℝ) - 1) := fun r hr =>
    abs_le.mpr ⟨by linarith [hs (-r) (neg_mem_roots_signedAdj_of_coloring G s c hr)], hs r hr⟩
  exact twoLift_bipartite_rayleigh_bound G hreg c hquad s
    (abs_dotProduct_mulVec_le_of_charpoly_roots (signedAdjMatrix_isHermitian G s) habs_roots)

/-- Any `d`-regular bipartite Ramanujan graph with `3 ≤ d` on a nonempty vertex set is connected
(since `2 √(d - 1) < d`, a second connected component would yield a balanced eigenvector of
eigenvalue `d`). -/
public theorem connected_of_isRamanujanBipartite {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd3 : 3 ≤ d)
    (hR : IsRamanujanBipartite G d) : G.Connected := by
  classical
  obtain ⟨hreg, c, hquad⟩ := hR
  refine SimpleGraph.Connected.mk fun u₀ v₀ => ?_
  by_contra hnot
  let C : Finset V := Finset.univ.filter fun w => G.Reachable u₀ w
  have hu₀_in : u₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hCc_pos : 0 < Cᶜ.card :=
    Finset.card_pos.mpr ⟨v₀, Finset.mem_compl.mpr fun h => hnot (Finset.mem_filter.mp h).2⟩
  have hclosed : ∀ u v : V, G.Adj u v → (u ∈ C ↔ v ∈ C) := fun u v huv => by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.trans huv.reachable, fun h => h.trans huv.symm.reachable⟩
  have hbal : ∀ S : Finset V, (∀ u v, G.Adj u v → (u ∈ S ↔ v ∈ S)) →
      ∑ v ∈ S, (if c v then (1 : ℝ) else -1) = 0 := fun S hS => by
    have hside (b : Bool) : d * (S.filter fun v => c v = b).card =
        ∑ u ∈ S.filter (fun v => c v = b),
          ∑ v ∈ S.filter (fun v => c v = !b), if G.Adj u v then 1 else 0 := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨huS, hub⟩ := Finset.mem_filter.mp hu
      rw [← hreg u, ← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole]
      congr 1
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      refine ⟨fun huv => ⟨⟨(hS u v huv).mp huS, ?_⟩, huv⟩, fun h => h.2⟩
      have hne := c.valid huv
      rw [hub] at hne
      cases b <;> cases h : c v <;> simp_all
    have hcount : d * (S.filter fun v => c v = true).card =
        d * (S.filter fun v => c v = false).card := by
      have h1 := hside true
      have h2 := hside false
      simp only [Bool.not_true, Bool.not_false] at h1 h2
      rw [h1, h2, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [G.adj_comm]
    have hcard_eq := Nat.eq_of_mul_eq_mul_left (by omega) hcount
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      show S.filter (fun v => ¬ c v = true) = S.filter (fun v => c v = false) by ext v; simp,
      hcard_eq]
    ring
  let f : V → ℝ := fun v => if v ∈ C then (Cᶜ.card : ℝ) else -(C.card : ℝ)
  have hf1 : ∑ v : V, f v = 0 := by
    have h1 : ∑ v ∈ C, f v = (C.card : ℝ) * (Cᶜ.card : ℝ) := by
      rw [Finset.sum_congr rfl fun v hv => show f v = (Cᶜ.card : ℝ) by simp [f, hv],
        Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ v ∈ Cᶜ, f v = -((Cᶜ.card : ℝ) * (C.card : ℝ)) := by
      rw [Finset.sum_congr rfl fun v hv =>
          show f v = -(C.card : ℝ) by simp [f, Finset.mem_compl.mp hv],
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [← Finset.sum_add_sum_compl C f, h1, h2]
    ring
  have hf2 : ∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0 := by
    rw [← Finset.sum_add_sum_compl C]
    have h1 : ∑ v ∈ C, (if c v then (1 : ℝ) else -1) * f v =
        (Cᶜ.card : ℝ) * ∑ v ∈ C, (if c v then (1 : ℝ) else -1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv => by simp [f, hv, mul_comm]
    have h2 : ∑ v ∈ Cᶜ, (if c v then (1 : ℝ) else -1) * f v =
        -(C.card : ℝ) * ∑ v ∈ Cᶜ, (if c v then (1 : ℝ) else -1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv => by simp [f, Finset.mem_compl.mp hv, mul_comm]
    rw [h1, h2, hbal C hclosed,
      hbal Cᶜ (fun u v huv => by simp [Finset.mem_compl, hclosed u v huv]), mul_zero, mul_zero,
      add_zero]
  have heig : G.adjMatrix ℝ *ᵥ f = (d : ℝ) • f := by
    ext u
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul]
    have hterm (v : V) : (if G.Adj u v then (1 : ℝ) else 0) * f v =
        if G.Adj u v then f u else 0 := by
      by_cases huv : G.Adj u v
      · simp [huv, f, hclosed u v huv]
      · simp [huv]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter fun v => G.Adj u v).card = d by
        rw [← hreg u, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1
        ext v
        simp [SimpleGraph.mem_neighborFinset]]
  have hnorm_pos : 0 < f ⬝ᵥ f :=
    Finset.sum_pos' (fun v _ => mul_self_nonneg _)
      ⟨u₀, Finset.mem_univ _, by simp only [f, hu₀_in, ↓reduceIte]; positivity⟩
  have hbound := hquad f hf1 hf2
  rw [heig, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d),
    abs_of_pos hnorm_pos] at hbound
  have hd_le : (d : ℝ) ≤ 2 * Real.sqrt ((d : ℝ) - 1) := le_of_mul_le_mul_right hbound hnorm_pos
  have hsq : (d : ℝ) ^ 2 ≤ (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 := by
    nlinarith [Real.sqrt_nonneg ((d : ℝ) - 1)]
  rw [mul_pow, Real.sq_sqrt (by cast_linarith)] at hsq
  cast_nlinarith

/-- Complete bipartite graph `K_{d, d}` on `Fin d ⊕ Fin d`. -/
private def completeBipartite (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) where
  Adj u v := (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  symm.symm _ _ h := h.symm.imp (fun ⟨h1, h2⟩ => ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => ⟨h2, h1⟩)
  loopless.irrefl u h := by cases u <;> simp at h

private instance (d : ℕ) : DecidableRel (completeBipartite d).Adj :=
  fun u v => inferInstanceAs (Decidable ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)))

/-- `K_{d, d}` is `d`-regular bipartite Ramanujan for every `d : ℕ`. -/
private theorem isRamanujanBipartite_completeBipartite (d : ℕ) :
    IsRamanujanBipartite (completeBipartite d) d := by
  have hreg : (completeBipartite d).IsRegularOfDegree d := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    cases u with
    | inl i =>
      have hnb : (completeBipartite d).neighborFinset (Sum.inl i) =
          Finset.univ.image Sum.inr := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
        cases v <;> simp [completeBipartite]
      rw [hnb, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
        Fintype.card_fin]
    | inr i =>
      have hnb : (completeBipartite d).neighborFinset (Sum.inr i) =
          Finset.univ.image Sum.inl := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
        cases v <;> simp [completeBipartite]
      rw [hnb, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
        Fintype.card_fin]
  let c : (completeBipartite d).Coloring Bool :=
    SimpleGraph.Coloring.mk Sum.isLeft fun {u v} h => by
      cases u <;> cases v <;> simp [completeBipartite] at h ⊢
  refine ⟨hreg, c, ?_⟩
  intro f hf1 hf2
  have hsumL : ∑ i : Fin d, f (Sum.inl i) = 0 := by
    have h1 : (∑ i : Fin d, f (Sum.inl i)) + (∑ i : Fin d, f (Sum.inr i)) = 0 := by
      simpa [Fintype.sum_sum_type] using hf1
    have h2 : (∑ i : Fin d, f (Sum.inl i)) - (∑ i : Fin d, f (Sum.inr i)) = 0 := by
      have hc_app : ∀ u : Fin d ⊕ Fin d, c u = u.isLeft := fun _ => rfl
      have h := hf2
      simp_rw [hc_app] at h
      rw [Fintype.sum_sum_type] at h
      simp only [Sum.isLeft_inl, Sum.isLeft_inr, ↓reduceIte, Bool.false_eq_true, one_mul,
        neg_one_mul, Finset.sum_neg_distrib] at h
      linarith
    linarith
  have hsumR : ∑ i : Fin d, f (Sum.inr i) = 0 := by
    have h1 : (∑ i : Fin d, f (Sum.inl i)) + (∑ i : Fin d, f (Sum.inr i)) = 0 := by
      simpa [Fintype.sum_sum_type] using hf1
    linarith
  have hzero : (completeBipartite d).adjMatrix ℝ *ᵥ f = 0 := by
    ext u
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.zero_apply,
      Fintype.sum_sum_type]
    cases u with
    | inl i => simpa [completeBipartite] using hsumR
    | inr i => simpa [completeBipartite] using hsumL
  rw [hzero, dotProduct_zero, abs_zero]
  have hfn : 0 ≤ f ⬝ᵥ f := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact mul_nonneg (by positivity) hfn

/-- Transport `IsRamanujanBipartite` along a vertex bijection `e : V ≃ W`. -/
private theorem isRamanujanBipartite_map {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ W)
    {d : ℕ} (hR : IsRamanujanBipartite G d) :
    ∀ [DecidableRel (G.map e.toEmbedding).Adj], IsRamanujanBipartite (G.map e.toEmbedding) d := by
  classical
  intro _
  obtain ⟨hreg, c, hquad⟩ := hR
  have hadj_iff : ∀ u v : W, (G.map e.toEmbedding).Adj u v ↔ G.Adj (e.symm u) (e.symm v) := by
    intro u v
    simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩; simpa using hab
    · intro h; exact ⟨e.symm u, e.symm v, h, e.apply_symm_apply u, e.apply_symm_apply v⟩
  have hreg' : (G.map e.toEmbedding).IsRegularOfDegree d := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hreg (e.symm w),
      ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
    · intro x hx
      exact (SimpleGraph.mem_neighborFinset G _ _).mpr
        ((hadj_iff w x).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hx))
    · intro _ _ _ _ h; exact e.symm.injective h
    · intro x hx
      refine ⟨e x, (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((hadj_iff w (e x)).mpr (by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hx)),
        e.symm_apply_apply x⟩
  let c' : (G.map e.toEmbedding).Coloring Bool :=
    SimpleGraph.Coloring.mk (fun w => c (e.symm w)) fun h => c.valid ((hadj_iff _ _).mp h)
  refine ⟨hreg', c', ?_⟩
  intro f hf1 hf2
  let g : V → ℝ := f ∘ e
  have hg1 : ∑ v : V, g v = 0 := by
    rw [Fintype.sum_equiv e g f fun _ => rfl]; exact hf1
  have hg2 : ∑ v : V, (if c v then (1 : ℝ) else -1) * g v = 0 := by
    rw [Fintype.sum_equiv e (fun v => (if c v then (1 : ℝ) else -1) * g v)
      (fun w => (if c' w then (1 : ℝ) else -1) * f w) fun v => by
        change (if c v then (1 : ℝ) else -1) * f (e v) =
          (if c (e.symm (e v)) then (1 : ℝ) else -1) * f (e v)
        simp]
    exact hf2
  have hnorm : f ⬝ᵥ f = g ⬝ᵥ g :=
    (Fintype.sum_equiv e (fun v => g v * g v) (fun w => f w * f w) fun _ => rfl).symm
  have hqf : f ⬝ᵥ ((G.map e.toEmbedding).adjMatrix ℝ *ᵥ f) = g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) := by
    refine (Fintype.sum_equiv e _ _ fun v => ?_).symm
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, g, Function.comp_apply]
    congr 1
    refine Fintype.sum_equiv e _ _ fun v' => ?_
    have hiff : (G.map e.toEmbedding).Adj (e v) (e v') ↔ G.Adj v v' := by
      simpa using hadj_iff (e v) (e v')
    simp only [hiff]
  rw [hqf, hnorm]
  exact hquad g hg1 hg2

/-- **Marcus–Spielman–Srivastava Ramanujan existence theorem**
[Marcus, Spielman, and Srivastava][MarcusSpielmanSrivastava2015]:
for every degree `d ≥ 3` and every `k : ℕ`, there exists a connected, `d`-regular bipartite
Ramanujan simple graph `G` on `2 ^ (k + 1) * d` vertices. -/
public theorem exists_bipartite_ramanujan_family {d : ℕ} (hd3 : 3 ≤ d) (k : ℕ) :
    ∃ (G : SimpleGraph (Fin (2 ^ (k + 1) * d))) (_ : DecidableRel G.Adj),
      G.Connected ∧ IsRamanujanBipartite G d := by
  classical
  -- Build the `k`-th iterated 2-lift on `Fin (2 ^ (k + 1) * d)` by induction on `k`
  have hiter : ∀ k : ℕ, ∃ (G : SimpleGraph (Fin (2 ^ (k + 1) * d))) (_ : DecidableRel G.Adj),
      IsRamanujanBipartite G d := by
    intro k
    induction k with
    | zero =>
      have hcard : Fintype.card (Fin d ⊕ Fin d) = 2 ^ (0 + 1) * d := by
        simp [Fintype.card_sum, two_mul]
      let e : (Fin d ⊕ Fin d) ≃ Fin (2 ^ (0 + 1) * d) :=
        (Fintype.equivFin _).trans (finCongr hcard)
      refine ⟨(completeBipartite d).map e.toEmbedding, inferInstance,
        isRamanujanBipartite_map (completeBipartite d) e
          (isRamanujanBipartite_completeBipartite d)⟩
    | succ j ih =>
      obtain ⟨G, _, hR⟩ := ih
      obtain ⟨s, hs⟩ := isRamanujanBipartite_twoLift G (by omega) hR
      have hcard : Fintype.card (Fin (2 ^ (j + 1) * d) × Fin 2) = 2 ^ (j + 2) * d := by
        simp [Fintype.card_prod, pow_succ]
        ring
      let e : (Fin (2 ^ (j + 1) * d) × Fin 2) ≃ Fin (2 ^ (j + 2) * d) :=
        (Fintype.equivFin _).trans (finCongr hcard)
      refine ⟨(twoLift G s).map e.toEmbedding, inferInstance,
        isRamanujanBipartite_map (twoLift G s) e (hs)⟩
  obtain ⟨G, _, hR⟩ := hiter k
  have : Nonempty (Fin (2 ^ (k + 1) * d)) :=
    Fin.pos_iff_nonempty.mp (mul_pos (pow_pos (by norm_num) _) (by omega))
  exact ⟨G, inferInstance, connected_of_isRamanujanBipartite G hd3 hR, hR⟩

end RamanujanFamilies

end Cslib.Ramanujan

