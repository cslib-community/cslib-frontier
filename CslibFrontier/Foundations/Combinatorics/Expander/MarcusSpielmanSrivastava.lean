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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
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
[Marcus, Spielman, and Srivastava, Theorem 1.1][MarcusSpielmanSrivastava2015], together with its
three algebraic pillars:

1. **Convex real-rooted max-root principle (`exists_roots_le_of_convex_splits`)**
   [MarcusSpielmanSrivastava2015, Lemma 4.2 and Theorem 4.4]: if `p₀, p₁ ∈ ℝ[X]` are monic of the
   same degree `n` and every convex combination `C (1 - t) * p₀ + C t * p₁` (`t ∈ [0, 1]`) splits
   over `ℝ`, then for any `t₀ ∈ [0, 1]` and upper bound `B`, if all roots of
   `(1 - t₀) • p₀ + t₀ • p₁` are `≤ B`, then either all roots of `p₀` or all roots of `p₁` are
   `≤ B`.
2. **Godsil–Gutman expected characteristic polynomial
   (`expected_charpoly_signedAdj_eq_matchingPoly`)** [GodsilGutman1981, Theorem 2.2] and
   **Heilmann–Lieb matching-polynomial bound (`matchingPoly_pos_of_two_mul_sqrt_lt`)**
   [HeilmannLieb1972, Theorem 4.3]: the uniform average of `det(x I - A_s)` over all edge signings
   `s : E(G) → Bool` equals the matching polynomial `matchingPoly G`, and for any graph of maximum
   degree `≤ d` (`2 ≤ d`), `matchingPoly G` has no real roots strictly above `2 √(d - 1)`.
3. **Real-stable mixed characteristic polynomials and Ramanujan 2-lifts
   (`exists_signing_charpoly_roots_le`, `exists_bipartite_ramanujan_family`)**
   [MarcusSpielmanSrivastava2015, Sections 3–5 and Theorem 1.1]: using determinantal real stability,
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

/-- Cauchy's elementary root bound: every root `z` of a monic polynomial `p` over a normed field
satisfies `‖z‖ ≤ 1 + ∑_{i < deg p} ‖p.coeff i‖`. -/
private theorem norm_le_one_add_sum_coeff_of_isRoot {𝕜 : Type*} [NormedField 𝕜]
    {p : Polynomial 𝕜} (hp : p.Monic) {z : 𝕜} (hz : p.IsRoot z) :
    ‖z‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  by_cases h1 : ‖z‖ ≤ 1
  · have hnonneg : 0 ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  · push Not at h1
    have hpos : 0 < ‖z‖ := by linarith
    have heval : p.eval z = 0 := hz
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at heval
    have hpow : z ^ p.natDegree = -(∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i) :=
      eq_neg_of_add_eq_zero_right heval
    have hdeg_pos : 1 ≤ p.natDegree := by
      by_contra h0
      have hd0 : p.natDegree = 0 := by omega
      rw [hd0, pow_zero, Finset.range_zero, Finset.sum_empty, neg_zero] at hpow
      exact one_ne_zero hpow
    have hbound : ‖z‖ ^ p.natDegree ≤
        (∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖) * ‖z‖ ^ (p.natDegree - 1) := by
      calc ‖z‖ ^ p.natDegree = ‖z ^ p.natDegree‖ := (norm_pow z _).symm
        _ = ‖∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i‖ := by rw [hpow, norm_neg]
        _ ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i * z ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ * ‖z‖ ^ (p.natDegree - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_pow]
          have hi' : i ≤ p.natDegree - 1 := by
            have := Finset.mem_range.mp hi
            omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le hi') (norm_nonneg _)
        _ = (∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖) * ‖z‖ ^ (p.natDegree - 1) :=
          (Finset.sum_mul _ _ _).symm
    have hpow_split : ‖z‖ ^ p.natDegree = ‖z‖ * ‖z‖ ^ (p.natDegree - 1) := by
      conv_lhs => rw [show p.natDegree = (p.natDegree - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow_split] at hbound
    have hpow_pos : 0 < ‖z‖ ^ (p.natDegree - 1) := pow_pos hpos _
    have hle : ‖z‖ ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ :=
      le_of_mul_le_mul_right hbound hpow_pos
    linarith

/-- Sorting a multiset of size `n` in `ℝ` produces a nondecreasing `Fin n → ℝ` whose image
multiset equals the original multiset. -/
private theorem exists_sorted_roots {s : Multiset ℝ} {n : ℕ} (hcard : s.card = n) :
    ∃ f : Fin n → ℝ, Monotone f ∧ Multiset.ofList (List.ofFn f) = s := by
  let L : List ℝ := s.sort (· ≤ ·)
  have hlen : L.length = n := by
    rw [Multiset.length_sort, hcard]
  have hsorted : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort s (· ≤ ·)
  let f : Fin n → ℝ := fun i => L[i.val]'(by omega)
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsorted i.val j.val (by omega) (by omega) hlt
  · have hlist : List.ofFn f = L := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        simp [f]
    rw [hlist]
    exact Multiset.sort_eq s (· ≤ ·)

/-- For a monic real polynomial `p` of degree `n` with `p.roots.card = n`, `p` factors as
`∏ i : Fin n, (X - C (f i))` for a unique nondecreasing root vector `f : Fin n → ℝ`. -/
private theorem monic_eq_prod_sorted_roots {p : Polynomial ℝ} {n : ℕ}
    (hm : p.Monic) (hd : p.natDegree = n) (hcard : p.roots.card = n) :
    ∃ f : Fin n → ℝ, Monotone f ∧ Multiset.ofList (List.ofFn f) = p.roots ∧
      p = ∏ i : Fin n, (Polynomial.X - Polynomial.C (f i)) := by
  obtain ⟨f, hmono, hms⟩ := exists_sorted_roots hcard
  refine ⟨f, hmono, hms, ?_⟩
  have hfac := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (hcard.trans hd.symm)
  rw [← hfac, ← hms, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.ofFn_eq_map,
    ← Fin.prod_univ_def]
  rfl

/-- If `f_k : Fin n → 𝕜` converges pointwise to `f`, then `∏ i, (X - C (f_k i))` evaluates
pointwise to `∏ i, (X - C (f i))` at every `x : 𝕜`. -/
private theorem tendsto_eval_prod_X_sub_C {𝕜 : Type*} [NormedField 𝕜] {n : ℕ}
    {f : ℕ → Fin n → 𝕜} {g : Fin n → 𝕜} (htend : Filter.Tendsto f Filter.atTop (nhds g)) (x : 𝕜) :
    Filter.Tendsto (fun k => (∏ i : Fin n, (Polynomial.X - Polynomial.C (f k i))).eval x)
      Filter.atTop (nhds ((∏ i : Fin n, (Polynomial.X - Polynomial.C (g i))).eval x)) := by
  have hterm : ∀ i : Fin n, Filter.Tendsto (fun k => x - f k i) Filter.atTop (nhds (x - g i)) :=
    fun i => tendsto_const_nhds.sub ((tendsto_pi_nhds.mp htend) i)
  have hprod : ∀ s : Finset (Fin n),
      Filter.Tendsto (fun k => ∏ i ∈ s, (x - f k i)) Filter.atTop (nhds (∏ i ∈ s, (x - g i))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hterm a).mul ih
  simpa [Polynomial.eval_prod] using hprod Finset.univ

/-- Monic convex combination `C (1 - t) * p₀ + C t * p₁` of two monic degree-`n` polynomials is
monic of degree `n`. -/
private theorem convex_monic_and_natDegree {p₀ p₁ : Polynomial ℝ} {n : ℕ}
    (hm₀ : p₀.Monic) (hm₁ : p₁.Monic) (hd₀ : p₀.natDegree = n) (hd₁ : p₁.natDegree = n)
    (t : ℝ) :
    (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).Monic ∧
    (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).natDegree = n := by
  have hdeg_le : (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).natDegree ≤ n := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hd₀.le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hd₁.le
  have hcoeff_n : (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).coeff n = 1 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      ← hd₀, hm₀.coeff_natDegree, hd₀, ← hd₁, hm₁.coeff_natDegree]
    ring
  have hdeg_ge : n ≤ (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_n]; exact one_ne_zero)
  have hdeg : (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).natDegree = n :=
    le_antisymm hdeg_le hdeg_ge
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_n]

/-- A real polynomial vanishing at all real points is zero. -/
private theorem eq_of_eval_eq_real {p q : Polynomial ℝ} (h : ∀ x : ℝ, p.eval x = q.eval x) :
    p = q := by
  apply Polynomial.funext
  exact h

/-- Continuity of the maximum root `M(t)` of a convex family
`p_t = C (1 - t) * p₀ + C t * p₁` of
monic degree-`n` (`1 ≤ n`) real-rooted polynomials on `[0, 1]`. -/
private theorem continuousOn_maxRoot_convex {p₀ p₁ : Polynomial ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hm₀ : p₀.Monic) (hm₁ : p₁.Monic) (hd₀ : p₀.natDegree = n) (hd₁ : p₁.natDegree = n)
    (hsplit : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).roots.card = n)
    (M : ℝ → ℝ)
    (hM_mem : ∀ t, 0 ≤ t → t ≤ 1 → M t ∈ (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).roots)
    (hM_max : ∀ t, 0 ≤ t → t ≤ 1 →
      ∀ r ∈ (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).roots, r ≤ M t) :
    ContinuousOn M (Set.Icc (0 : ℝ) 1) := by
  have hR : ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ r ∈ (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).roots, |r| ≤ R := by
    let R := 1 + ∑ i ∈ Finset.range n, (|p₀.coeff i| + |p₁.coeff i|)
    refine ⟨R, by positivity, fun t ht r hr => ?_⟩
    obtain ⟨hmt, hdt⟩ := convex_monic_and_natDegree hm₀ hm₁ hd₀ hd₁ t
    have hroot : (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).IsRoot r :=
      (Polynomial.mem_roots hmt.ne_zero).mp hr
    have hcb := norm_le_one_add_sum_coeff_of_isRoot hmt hroot
    rw [hdt] at hcb
    refine hcb.trans ?_
    simp only [R, Real.norm_eq_abs, add_le_add_iff_left]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    calc |(1 - t) * p₀.coeff i + t * p₁.coeff i|
        ≤ |(1 - t) * p₀.coeff i| + |t * p₁.coeff i| := abs_add_le _ _
      _ = (1 - t) * |p₀.coeff i| + t * |p₁.coeff i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
      _ ≤ 1 * |p₀.coeff i| + 1 * |p₁.coeff i| := by
        have h1 : (1 - t) * |p₀.coeff i| ≤ 1 * |p₀.coeff i| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        have h2 : t * |p₁.coeff i| ≤ 1 * |p₁.coeff i| :=
          mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
        linarith
      _ = |p₀.coeff i| + |p₁.coeff i| := by ring
  obtain ⟨R, hR0, hRbound⟩ := hR
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  by_contra hnot
  push Not at hnot
  have hseq : ∀ k : ℕ, ∃ s ∈ Set.Icc (0 : ℝ) 1,
      dist s t < 1 / ((k : ℝ) + 1) ∧ ε ≤ dist (M s) (M t) := fun k =>
    hnot (1 / ((k : ℝ) + 1)) (by positivity)
  choose s hs_mem hs_dist hs_far using hseq
  have hs_tend : Filter.Tendsto s Filter.atTop (nhds t) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
    refine ⟨K, fun k hk => ?_⟩
    have h1 : (1 : ℝ) / ((k : ℝ) + 1) < δ := by
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hkpos]
      have hK' : 1 / δ < (k : ℝ) + 1 := lt_of_lt_of_le hK (by exact_mod_cast (by omega : K ≤ k + 1))
      have := (div_lt_iff₀ hδ).mp hK'
      linarith
    exact (hs_dist k).trans h1
  have hroots_seq : ∀ k : ℕ, ∃ f : Fin n → ℝ, Monotone f ∧
      Multiset.ofList (List.ofFn f) =
        (Polynomial.C (1 - s k) * p₀ + Polynomial.C (s k) * p₁).roots ∧
      Polynomial.C (1 - s k) * p₀ + Polynomial.C (s k) * p₁ =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (f i)) := fun k => by
    obtain ⟨hmk, hdk⟩ := convex_monic_and_natDegree hm₀ hm₁ hd₀ hd₁ (s k)
    exact monic_eq_prod_sorted_roots hmk hdk (hsplit (s k) (hs_mem k).1 (hs_mem k).2)
  choose f hf_mono hf_ms hf_prod using hroots_seq
  have hf_mem : ∀ k : ℕ, f k ∈ Set.pi Set.univ fun _ : Fin n => Set.Icc (-R) R := by
    intro k i _
    have hri : f k i ∈ (Polynomial.C (1 - s k) * p₀ + Polynomial.C (s k) * p₁).roots := by
      rw [← hf_ms k]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    exact abs_le.mp (hRbound (s k) (hs_mem k) (f k i) hri)
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (-R) R) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨g, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hf_mem
  have hg_mono : Monotone g := by
    intro i j hij
    exact le_of_tendsto_of_tendsto ((tendsto_pi_nhds.mp hφ_tend) i)
      ((tendsto_pi_nhds.mp hφ_tend) j) (Filter.Eventually.of_forall fun k => hf_mono (φ k) hij)
  have hpoly_eq : Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁ =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (g i)) := by
    apply eq_of_eval_eq_real
    intro x
    have hlhs : Filter.Tendsto
        (fun k => (Polynomial.C (1 - s (φ k)) * p₀ + Polynomial.C (s (φ k)) * p₁).eval x)
        Filter.atTop (nhds ((Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).eval x)) := by
      have hsφ : Filter.Tendsto (s ∘ φ) Filter.atTop (nhds t) :=
        hs_tend.comp hφ_mono.tendsto_atTop
      have h1 : Filter.Tendsto (fun k => (1 - s (φ k)) * p₀.eval x + s (φ k) * p₁.eval x)
          Filter.atTop (nhds ((1 - t) * p₀.eval x + t * p₁.eval x)) :=
        ((tendsto_const_nhds.sub hsφ).mul tendsto_const_nhds).add (hsφ.mul tendsto_const_nhds)
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using h1
    have hrhs : Filter.Tendsto
        (fun k => (∏ i : Fin n, (Polynomial.X - Polynomial.C (f (φ k) i))).eval x)
        Filter.atTop (nhds ((∏ i : Fin n, (Polynomial.X - Polynomial.C (g i))).eval x)) :=
      tendsto_eval_prod_X_sub_C hφ_tend x
    have heq_fn :
        (fun k => (Polynomial.C (1 - s (φ k)) * p₀ + Polynomial.C (s (φ k)) * p₁).eval x) =
        (fun k => (∏ i : Fin n, (Polynomial.X - Polynomial.C (f (φ k) i))).eval x) := by
      ext k; rw [hf_prod (φ k)]
    rw [heq_fn] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hlast : ∀ k, M (s (φ k)) = f (φ k) ⟨n - 1, by omega⟩ := by
    intro k
    have hmem_last : f (φ k) ⟨n - 1, by omega⟩ ∈
        (Polynomial.C (1 - s (φ k)) * p₀ + Polynomial.C (s (φ k)) * p₁).roots := by
      rw [← hf_ms (φ k)]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨⟨n - 1, by omega⟩, rfl⟩)
    have hle1 : f (φ k) ⟨n - 1, by omega⟩ ≤ M (s (φ k)) :=
      hM_max (s (φ k)) (hs_mem (φ k)).1 (hs_mem (φ k)).2 _ hmem_last
    have hmem_M := hM_mem (s (φ k)) (hs_mem (φ k)).1 (hs_mem (φ k)).2
    rw [← hf_ms (φ k)] at hmem_M
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hmem_M)
    have hle2 : M (s (φ k)) ≤ f (φ k) ⟨n - 1, by omega⟩ := by
      rw [← hj]
      exact hf_mono (φ k) (Fin.mk_le_mk.mpr (by omega))
    exact le_antisymm hle2 hle1
  have hMt : M t = g ⟨n - 1, by omega⟩ := by
    obtain ⟨hmt, hdt⟩ := convex_monic_and_natDegree hm₀ hm₁ hd₀ hd₁ t
    have hroots_g : (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).roots =
        Multiset.ofList (List.ofFn g) := by
      rw [hpoly_eq]
      have hnz : (∏ i : Fin n, (Polynomial.X - Polynomial.C (g i))) ≠ 0 := by
        rw [← hpoly_eq]; exact hmt.ne_zero
      rw [Polynomial.roots_prod _ _ hnz]
      simp [Polynomial.roots_X_sub_C]
    have hmem_last : g ⟨n - 1, by omega⟩ ∈
        (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).roots := by
      rw [hroots_g]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨⟨n - 1, by omega⟩, rfl⟩)
    have hle1 : g ⟨n - 1, by omega⟩ ≤ M t := hM_max t ht.1 ht.2 _ hmem_last
    have hmem_M := hM_mem t ht.1 ht.2
    rw [hroots_g] at hmem_M
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hmem_M)
    have hle2 : M t ≤ g ⟨n - 1, by omega⟩ := by
      rw [← hj]; exact hg_mono (Fin.mk_le_mk.mpr (by omega))
    exact le_antisymm hle2 hle1
  have hM_tend : Filter.Tendsto (fun k => M (s (φ k))) Filter.atTop (nhds (M t)) := by
    simp only [hlast, hMt]
    exact (tendsto_pi_nhds.mp hφ_tend) ⟨n - 1, by omega⟩
  rw [Metric.tendsto_atTop] at hM_tend
  obtain ⟨K, hK⟩ := hM_tend ε hε
  linarith [hK K le_rfl, hs_far (φ K)]

/-- **Convex real-rooted max-root principle**
[Marcus, Spielman, and Srivastava, Lemma 4.2 and Theorem 4.4][MarcusSpielmanSrivastava2015]:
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
  induction n generalizing p₀ p₁ t₀ with
  | zero =>
    left
    intro r hr
    have h0 : p₀.roots.card = 0 := by simpa using hsplit 0 le_rfl zero_le_one
    exact absurd (Multiset.card_eq_zero.mp h0 ▸ hr) (Multiset.notMem_zero r)
  | succ m ih =>
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨r₀, hr₀_mem, hr₀_gt⟩, ⟨r₁, hr₁_mem, hr₁_gt⟩⟩ := hboth
    let M : ℝ → ℝ := fun t =>
      if ht : 0 ≤ t ∧ t ≤ 1 then
        have hne : (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).roots.toFinset.Nonempty := by
          have hcard := hsplit t ht.1 ht.2
          have hne_ms : (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).roots ≠ 0 := by
            intro hz; rw [hz] at hcard; simp at hcard
          obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne_ms
          exact ⟨a, Multiset.mem_toFinset.mpr ha⟩
        (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).roots.toFinset.max' hne
      else 0
    have hM_mem : ∀ t, 0 ≤ t → t ≤ 1 →
        M t ∈ (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).roots := by
      intro t ht0 ht1
      simp only [M, And.intro ht0 ht1]
      exact Multiset.mem_toFinset.mp (Finset.max'_mem _ _)
    have hM_max : ∀ t, 0 ≤ t → t ≤ 1 →
        ∀ r ∈ (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).roots, r ≤ M t := by
      intro t ht0 ht1 r hr
      simp only [M, And.intro ht0 ht1]
      exact Finset.le_max' _ r (Multiset.mem_toFinset.mpr hr)
    have hcont : ContinuousOn M (Set.Icc (0 : ℝ) 1) :=
      continuousOn_maxRoot_convex (Nat.succ_pos m) hm₀ hm₁ hd₀ hd₁ hsplit M hM_mem hM_max
    obtain ⟨t_star, ht_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨(0 : ℝ), Set.left_mem_Icc.mpr zero_le_one⟩ hcont
    set x_star := M t_star
    have hx_le_B : x_star ≤ B := by
      have h1 : x_star ≤ M t₀ := ht_min ⟨ht₀0, ht₀1⟩
      exact h1.trans (hB (M t₀) (hM_mem t₀ ht₀0 ht₀1))
    have hx_lt_M0 : x_star < M 0 := by
      have hr0_le : r₀ ≤ M 0 := hM_max 0 le_rfl zero_le_one r₀ (by simpa using hr₀_mem)
      linarith
    have hx_lt_M1 : x_star < M 1 := by
      have hr1_le : r₁ ≤ M 1 := hM_max 1 zero_le_one le_rfl r₁ (by simpa using hr₁_mem)
      linarith
    have ht_pos : 0 < t_star := lt_of_le_of_ne ht_mem.1 (by rintro rfl; linarith)
    have ht_lt1 : t_star < 1 := lt_of_le_of_ne ht_mem.2 (by rintro rfl; linarith)
    have hpt_eval :
        (Polynomial.C (1 - t_star) * p₀ + Polynomial.C t_star * p₁).eval x_star = 0 := by
      obtain ⟨hmt, _⟩ := convex_monic_and_natDegree hm₀ hm₁ hd₀ hd₁ t_star
      exact (Polynomial.mem_roots hmt.ne_zero).mp (hM_mem t_star ht_mem.1 ht_mem.2)
    have hpt_comb : (1 - t_star) * p₀.eval x_star + t_star * p₁.eval x_star = 0 := by
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using hpt_eval
    by_cases hdiff : p₀.eval x_star = p₁.eval x_star
    · -- Both `p₀` and `p₁` vanish at `x_star`: factor out `(X - C x_star)` and invoke IH.
      have hp0_zero : p₀.eval x_star = 0 := by
        rw [hdiff] at hpt_comb; linarith
      have hp1_zero : p₁.eval x_star = 0 := hdiff.symm.trans hp0_zero
      obtain ⟨q₀, hq₀⟩ := Polynomial.dvd_iff_isRoot.mpr hp0_zero
      obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hp1_zero
      have hlin : (Polynomial.X - Polynomial.C x_star).Monic := Polynomial.monic_X_sub_C x_star
      have hlin_deg : (Polynomial.X - Polynomial.C x_star).natDegree = 1 :=
        Polynomial.natDegree_X_sub_C x_star
      have hmq₀ : q₀.Monic := by
        have h := hm₀; rw [hq₀] at h
        exact Polynomial.Monic.of_mul_monic_left hlin h
      have hmq₁ : q₁.Monic := by
        have h := hm₁; rw [hq₁] at h
        exact Polynomial.Monic.of_mul_monic_left hlin h
      have hdq₀ : q₀.natDegree = m := by
        have h := hd₀; rw [hq₀, Polynomial.natDegree_mul hlin.ne_zero hmq₀.ne_zero, hlin_deg] at h
        omega
      have hdq₁ : q₁.natDegree = m := by
        have h := hd₁; rw [hq₁, Polynomial.natDegree_mul hlin.ne_zero hmq₁.ne_zero, hlin_deg] at h
        omega
      have hfac_t : ∀ t : ℝ, Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁ =
          (Polynomial.X - Polynomial.C x_star) *
            (Polynomial.C (1 - t) * q₀ + Polynomial.C t * q₁) := fun t => by
        rw [hq₀, hq₁, mul_add, mul_left_comm (Polynomial.X - Polynomial.C x_star),
          mul_left_comm (Polynomial.X - Polynomial.C x_star)]
      have hsplit_q : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          (Polynomial.C (1 - t) * q₀ + Polynomial.C t * q₁).roots.card = m := by
        intro t ht0 ht1
        obtain ⟨hmq, _⟩ := convex_monic_and_natDegree hmq₀ hmq₁ hdq₀ hdq₁ t
        have hmul_ne : (Polynomial.X - Polynomial.C x_star) *
            (Polynomial.C (1 - t) * q₀ + Polynomial.C t * q₁) ≠ 0 :=
          mul_ne_zero hlin.ne_zero hmq.ne_zero
        have hcard := hsplit t ht0 ht1
        rw [hfac_t t, Polynomial.roots_mul hmul_ne, Multiset.card_add, Polynomial.roots_X_sub_C,
          Multiset.card_singleton] at hcard
        omega
      have hBq :
          ∀ r ∈ (Polynomial.C (1 - t_star) * q₀ + Polynomial.C t_star * q₁).roots, r ≤ B := by
        intro r hr
        obtain ⟨hmq, _⟩ := convex_monic_and_natDegree hmq₀ hmq₁ hdq₀ hdq₁ t_star
        have hmul_ne : (Polynomial.X - Polynomial.C x_star) *
            (Polynomial.C (1 - t_star) * q₀ + Polynomial.C t_star * q₁) ≠ 0 :=
          mul_ne_zero hlin.ne_zero hmq.ne_zero
        have hr_mem : r ∈ (Polynomial.C (1 - t_star) * p₀ + Polynomial.C t_star * p₁).roots := by
          rw [hfac_t t_star, Polynomial.roots_mul hmul_ne]
          exact Multiset.mem_add.mpr (Or.inr hr)
        exact (hM_max t_star ht_mem.1 ht_mem.2 r hr_mem).trans hx_le_B
      have hcontra : ∀ {p q : Polynomial ℝ} {r : ℝ},
          p = (Polynomial.X - Polynomial.C x_star) * q → q.Monic → r ∈ p.roots →
          B < r → (∀ y ∈ q.roots, y ≤ B) → False := by
        intro p q r hp hmq hr hBr hqB
        have hmem : r ∈ ((Polynomial.X - Polynomial.C x_star) * q).roots := hp ▸ hr
        rw [Polynomial.roots_mul (mul_ne_zero hlin.ne_zero hmq.ne_zero), Multiset.mem_add,
          Polynomial.roots_X_sub_C, Multiset.mem_singleton] at hmem
        have hrq : r ∈ q.roots := hmem.resolve_left (by linarith)
        linarith [hqB r hrq]
      rcases ih hmq₀ hmq₁ hdq₀ hdq₁ hsplit_q (t₀ := t_star) ht_mem.1 ht_mem.2 hBq with hle0 | hle1
      · exact hcontra hq₀ hmq₀ hr₀_mem hr₀_gt hle0
      · exact hcontra hq₁ hmq₁ hr₁_mem hr₁_gt hle1
    · -- `p₀.eval x_star ≠ p₁.eval x_star`: perturb toward the positive side!
      have hpt_nonneg : ∀ x : ℝ, x_star ≤ x →
          0 ≤ (Polynomial.C (1 - t_star) * p₀ + Polynomial.C t_star * p₁).eval x := by
        intro x hx
        obtain ⟨hmt, hdt⟩ := convex_monic_and_natDegree hm₀ hm₁ hd₀ hd₁ t_star
        have hfac := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmt
          ((hsplit t_star ht_mem.1 ht_mem.2).trans hdt.symm)
        rw [← hfac, Polynomial.eval_multiset_prod]
        refine Multiset.prod_nonneg fun y hy => ?_
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hy
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        linarith [hM_max t_star ht_mem.1 ht_mem.2 r hr]
      have hperturb : ∀ (dir : ℝ) (s_fn : ℝ → ℝ)
          (hdir_pos : 0 < (p₀.eval x_star - p₁.eval x_star) * dir)
          (hbound : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
            s_fn δ ∈ Set.Icc (0 : ℝ) 1 ∧
            ∀ x, (Polynomial.C (1 - s_fn δ) * p₀ + Polynomial.C (s_fn δ) * p₁).eval x =
              (Polynomial.C (1 - t_star) * p₀ + Polynomial.C t_star * p₁).eval x +
                δ * ((p₀.eval x - p₁.eval x) * dir))
          (htend_s : Filter.Tendsto s_fn (nhdsWithin 0 (Set.Ioi 0)) (nhds t_star)), False := by
        intro dir s_fn hdir_pos ⟨δ₀, hδ₀, hs_prop⟩ htend_s
        have hcont_g : Continuous (fun x => (p₀.eval x - p₁.eval x) * dir) :=
          (p₀.continuous.sub p₁.continuous).mul continuous_const
        obtain ⟨η, hη, hη_pos⟩ := Metric.continuousAt_iff.mp hcont_g.continuousAt
          ((p₀.eval x_star - p₁.eval x_star) * dir / 2) (by linarith)
        have hcont_M_at : ContinuousWithinAt M (Set.Icc (0 : ℝ) 1) t_star := hcont t_star ht_mem
        obtain ⟨ρ, hρ, hρ_M⟩ := Metric.continuousWithinAt_iff.mp hcont_M_at η hη
        have htend_at := Metric.tendsto_nhdsWithin_nhds.mp htend_s ρ hρ
        obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := htend_at
        let δ := min (δ₀ / 2) (δ₁ / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        have hδ_lt0 : δ < δ₀ := (min_le_left _ _).trans_lt (by linarith)
        have hδ_lt1 : δ < δ₁ := (min_le_right _ _).trans_lt (by linarith)
        obtain ⟨hs_in, hs_eval⟩ := hs_prop δ hδ_pos hδ_lt0
        have hs_dist : dist (s_fn δ) t_star < ρ := by
          apply hδ₁_prop hδ_pos
          rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
          exact hδ_lt1
        have hM_dist : dist (M (s_fn δ)) x_star < η := hρ_M hs_in hs_dist
        have hM_ge : x_star ≤ M (s_fn δ) := ht_min hs_in
        have hg_pos : 0 < (p₀.eval (M (s_fn δ)) - p₁.eval (M (s_fn δ))) * dir := by
          have h := hη_pos hM_dist
          rw [Real.dist_eq, abs_lt] at h
          linarith
        have hval_pos : 0 < (Polynomial.C (1 - s_fn δ) * p₀ +
            Polynomial.C (s_fn δ) * p₁).eval (M (s_fn δ)) := by
          rw [hs_eval]
          have h1 := hpt_nonneg (M (s_fn δ)) hM_ge
          have h2 : 0 < δ * ((p₀.eval (M (s_fn δ)) - p₁.eval (M (s_fn δ))) * dir) :=
            mul_pos hδ_pos hg_pos
          linarith
        have hval_zero : (Polynomial.C (1 - s_fn δ) * p₀ +
            Polynomial.C (s_fn δ) * p₁).eval (M (s_fn δ)) = 0 := by
          obtain ⟨hms, _⟩ := convex_monic_and_natDegree hm₀ hm₁ hd₀ hd₁ (s_fn δ)
          exact (Polynomial.mem_roots hms.ne_zero).mp (hM_mem (s_fn δ) hs_in.1 hs_in.2)
        linarith
      rcases lt_or_gt_of_ne hdiff with hlt | hgt
      · exact hperturb (-1) (fun δ => t_star + δ) (by linarith)
          ⟨1 - t_star, by linarith, fun δ hδ0 hδ1 => ⟨⟨by linarith, by linarith⟩, fun x => by
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring⟩⟩
          (by
            have h : Filter.Tendsto (fun δ : ℝ => t_star + δ)
                (nhdsWithin 0 (Set.Ioi 0)) (nhds (t_star + 0)) :=
              tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id)
            simpa using h)
      · exact hperturb 1 (fun δ => t_star - δ) (by linarith)
          ⟨t_star, ht_pos, fun δ hδ0 hδ1 => ⟨⟨by linarith, by linarith⟩, fun x => by
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring⟩⟩
          (by
            have h : Filter.Tendsto (fun δ : ℝ => t_star - δ)
                (nhdsWithin 0 (Set.Ioi 0)) (nhds (t_star - 0)) :=
              tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id)
            simpa using h)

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
    congr 1; congr 1 <;> (split_ifs <;> simp)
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
[Marcus, Spielman, and Srivastava, Section 5][MarcusSpielmanSrivastava2015]. -/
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

/-- Evaluating all auxiliary variables `some i` of a real-stable polynomial `Q` at `0` yields a
real-rooted univariate polynomial (via Bolzano–Weierstrass on Cauchy's root ball). -/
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
    have hgen : ∀ P : MvPolynomial (Option ι) ℝ,
        (MvPolynomial.eval₂ Polynomial.C (Option.elim' Polynomial.X (fun _ => 0)) P).map
          (algebraMap ℝ ℂ) =
        MvPolynomial.aeval (R := ℝ)
          (Option.elim' Polynomial.X (fun _ : ι => (0 : Polynomial ℂ))) P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q ihp ihq => simp [ihp, ihq]
      | mul_X p j ihp => cases j <;> simp [ihp]
    exact hgen Q
  let qseq : ℕ → Polynomial ℂ := fun k =>
    MvPolynomial.aeval (R := ℝ)
      (Option.elim' Polynomial.X (fun _ : ι => Polynomial.C (Complex.I / ((k : ℂ) + 1)))) Q
  have hqseq_mon : ∀ k, (qseq k).Monic ∧ (qseq k).natDegree = n := fun k =>
    hmon (fun _ => Complex.I / ((k : ℂ) + 1))
  have hqseq_im : ∀ k, ∀ r ∈ (qseq k).roots, r.im ≤ 0 := by
    intro k r hr
    by_contra hpos
    push Not at hpos
    have hroot : (qseq k).eval r = 0 := (Polynomial.mem_roots (hqseq_mon k).1.ne_zero).mp hr
    have heval : (qseq k).eval r =
        MvPolynomial.aeval (R := ℝ)
          (Option.elim' r (fun _ : ι => Complex.I / ((k : ℂ) + 1))) Q := by
      have hgen : ∀ P : MvPolynomial (Option ι) ℝ,
          (MvPolynomial.aeval (R := ℝ)
            (Option.elim' Polynomial.X
              (fun _ : ι => Polynomial.C (Complex.I / ((k : ℂ) + 1)))) P).eval
            r =
          MvPolynomial.aeval (R := ℝ)
            (Option.elim' r (fun _ : ι => Complex.I / ((k : ℂ) + 1))) P := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C a => simp
        | add p q ihp ihq => simp [ihp, ihq]
        | mul_X p j ihp => cases j <;> simp [ihp]
      exact hgen Q
    rw [heval] at hroot
    refine hQ (Option.elim' r (fun _ => Complex.I / ((k : ℂ) + 1))) (fun j => ?_) hroot
    cases j with
    | none => exact hpos
    | some i =>
      have hdiv : (Complex.I / ((k : ℂ) + 1)).im = 1 / ((k : ℝ) + 1) := by
        rw [show (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im,
          Complex.I_im]
      simp only [Option.elim'_some, hdiv]
      positivity
  have hqseq_coeff_tend : ∀ d : ℕ,
      Filter.Tendsto (fun k : ℕ => (qseq k).coeff d) Filter.atTop
        (nhds ((q₀.map (algebraMap ℝ ℂ)).coeff d)) := by
    have hP_coeff : ∀ P : MvPolynomial (Option ι) ℝ, ∀ d : ℕ,
        Filter.Tendsto (fun k : ℕ => (MvPolynomial.aeval (R := ℝ)
          (Option.elim' Polynomial.X
            (fun _ : ι => Polynomial.C (Complex.I / ((k : ℂ) + 1)))) P).coeff d)
          Filter.atTop
          (nhds ((MvPolynomial.aeval (R := ℝ)
            (Option.elim' Polynomial.X (fun _ : ι => (0 : Polynomial ℂ))) P).coeff d)) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a =>
        intro d; simp
      | add p q ihp ihq =>
        intro d; simpa [Polynomial.coeff_add] using (ihp d).add (ihq d)
      | mul_X p j ihp =>
        intro d
        cases j with
        | none =>
          cases d with
          | zero => simp
          | succ d' => simpa [Polynomial.coeff_mul_X] using ihp d'
        | some i =>
          simpa [Polynomial.coeff_mul_C] using (ihp d).mul hI_tend
    rw [hq₀_map]
    exact hP_coeff Q
  have hqseq_tend_eval : ∀ x : ℂ,
      Filter.Tendsto (fun k : ℕ => (qseq k).eval x) Filter.atTop
        (nhds ((q₀.map (algebraMap ℝ ℂ)).eval x)) := by
    intro x
    have hdeg0 : (q₀.map (algebraMap ℝ ℂ)).natDegree < n + 1 := by
      have h0 := (hmon (fun _ => 0)).2
      simp only [Polynomial.C_0] at h0
      rw [hq₀_map, h0]
      omega
    have hsum_k : ∀ k, (qseq k).eval x = ∑ d ∈ Finset.range (n + 1), (qseq k).coeff d * x ^ d :=
      fun k => Polynomial.eval_eq_sum_range' (by rw [(hqseq_mon k).2]; omega) x
    simp_rw [hsum_k]
    rw [Polynomial.eval_eq_sum_range' hdeg0 x]
    have hsum_tend : ∀ m : ℕ,
        Filter.Tendsto (fun k => ∑ d ∈ Finset.range m, (qseq k).coeff d * x ^ d) Filter.atTop
          (nhds (∑ d ∈ Finset.range m, (q₀.map (algebraMap ℝ ℂ)).coeff d * x ^ d)) := by
      intro m
      induction m with
      | zero => simp
      | succ r ih =>
        simpa [Finset.sum_range_succ] using ih.add ((hqseq_coeff_tend r).mul_const (x ^ r))
    exact hsum_tend (n + 1)
  -- Uniform root bound across all `k`
  have hR_coeff : ∀ d : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ‖(qseq k).coeff d‖ ≤ B := by
    intro d
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hqseq_coeff_tend d) 1 zero_lt_one
    let B : ℝ := max (‖(q₀.map (algebraMap ℝ ℂ)).coeff d‖ + 1)
      ((Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
        (fun m => ‖(qseq m).coeff d‖))
    refine ⟨B, le_trans (by positivity) (le_max_left _ _), fun k => ?_⟩
    by_cases hk : k < K + 1
    · exact (Finset.le_sup' (fun m => ‖(qseq m).coeff d‖) (Finset.mem_range.mpr hk)).trans
        (le_max_right _ _)
    · have hkK : K ≤ k := by omega
      have hdist := hK k hkK
      rw [dist_eq_norm] at hdist
      have htri : ‖(qseq k).coeff d‖ ≤ ‖(q₀.map (algebraMap ℝ ℂ)).coeff d‖ + 1 := by
        have := norm_sub_norm_le ((qseq k).coeff d) ((q₀.map (algebraMap ℝ ℂ)).coeff d)
        linarith
      exact htri.trans (le_max_left _ _)
  choose B hB0 hBbound using hR_coeff
  let R : ℝ := 1 + ∑ d ∈ Finset.range n, B d
  have hroots_seq : ∀ k : ℕ, ∃ f : Fin n → ℂ,
      (∀ i, (f i).im ≤ 0) ∧ (∀ i, ‖f i‖ ≤ R) ∧
      qseq k = ∏ i : Fin n, (Polynomial.X - Polynomial.C (f i)) := by
    intro k
    have hcard : (qseq k).roots.card = n := by
      rw [← (hqseq_mon k).2]
      exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits (qseq k))
    let L : List ℂ := (qseq k).roots.toList
    have hlen : L.length = n := by rw [Multiset.length_toList, hcard]
    let f : Fin n → ℂ := fun i => L[i.val]'(by omega)
    have hms : Multiset.ofList (List.ofFn f) = (qseq k).roots := by
      have hlist : List.ofFn f = L := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i _ _; simp [f]
      rw [hlist]
      exact Multiset.coe_toList _
    have hf_mem : ∀ i, f i ∈ (qseq k).roots := fun i => by
      rw [← hms]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    refine ⟨f, fun i => hqseq_im k (f i) (hf_mem i), fun i => ?_, ?_⟩
    · have hroot : (qseq k).IsRoot (f i) :=
        (Polynomial.mem_roots (hqseq_mon k).1.ne_zero).mp (hf_mem i)
      have hcb := norm_le_one_add_sum_coeff_of_isRoot (hqseq_mon k).1 hroot
      rw [(hqseq_mon k).2] at hcb
      exact hcb.trans (by
        simp only [R, add_le_add_iff_left]
        exact Finset.sum_le_sum fun d _ => hBbound d k)
    · have hfac := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
        (hqseq_mon k).1 (hcard.trans (hqseq_mon k).2.symm)
      rw [← hfac, ← hms, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.ofFn_eq_map,
        ← Fin.prod_univ_def]
      rfl
  choose f hf_im hf_norm hf_prod using hroots_seq
  have hf_ball : ∀ k : ℕ, f k ∈ Set.pi Set.univ fun _ : Fin n => Metric.closedBall (0 : ℂ) R := by
    intro k i _
    simpa [Metric.mem_closedBall, dist_zero_right] using hf_norm k i
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin n => Metric.closedBall (0 : ℂ) R) :=
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) R
  obtain ⟨g, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hf_ball
  have hg_im_le : ∀ i, (g i).im ≤ 0 := by
    intro i
    exact le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp
      ((tendsto_pi_nhds.mp hφ_tend) i)) (Filter.Eventually.of_forall fun k => hf_im (φ k) i)
  have hq₀_facC : q₀.map (algebraMap ℝ ℂ) = ∏ i : Fin n, (Polynomial.X - Polynomial.C (g i)) := by
    apply Polynomial.funext
    intro x
    have hlhs : Filter.Tendsto (fun k => (qseq (φ k)).eval x) Filter.atTop
        (nhds ((q₀.map (algebraMap ℝ ℂ)).eval x)) :=
      (hqseq_tend_eval x).comp hφ_mono.tendsto_atTop
    have hrhs := tendsto_eval_prod_X_sub_C hφ_tend x
    have heq : (fun k => (qseq (φ k)).eval x) =
        (fun k => (∏ i : Fin n, (Polynomial.X - Polynomial.C (f (φ k) i))).eval x) := by
      ext k; rw [hf_prod (φ k)]
    rw [heq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hg_im_zero : ∀ i, (g i).im = 0 := by
    intro i
    have hroot : (q₀.map (algebraMap ℝ ℂ)).eval (g i) = 0 := by
      rw [hq₀_facC, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hconj_root : (q₀.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ (g i)) = 0 := by
      have h1 : (q₀.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ (g i)) =
          starRingEnd ℂ ((q₀.map (algebraMap ℝ ℂ)).eval (g i)) := by
        rw [Polynomial.eval_map, Polynomial.eval_map]
        have hcomp_ring : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
          ext r; simp
        have hhom := Polynomial.hom_eval₂ q₀ (algebraMap ℝ ℂ) (starRingEnd ℂ) (g i)
        rw [hcomp_ring] at hhom
        exact hhom.symm
      rw [h1, hroot, map_zero]
    rw [hq₀_facC, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hconj_root
    obtain ⟨j, -, hj⟩ := hconj_root
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
    have him_ge : 0 ≤ (g i).im := by
      have h := hg_im_le j
      rw [← hj, Complex.conj_im] at h
      linarith
    exact le_antisymm (hg_im_le i) him_ge
  have hq₀_facR : q₀ = ∏ i : Fin n, (Polynomial.X - Polynomial.C (g i).re) := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    rw [hq₀_facC, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]
    congr 2
    exact Complex.ext (by simp) (by simp [hg_im_zero i])
  rw [hq₀_facR]
  have hnz : (∏ i : Fin n, (Polynomial.X - Polynomial.C (g i).re)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_prod _ _ hnz]
  simp [Polynomial.roots_X_sub_C]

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
      simp only [Matrix.vecMulVec_apply, Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_bij (fun i _ => τ i) (fun i hi => ?_) (fun _ _ _ _ h => τ.injective h)
        (fun j hj => ⟨τ j, ?_, by simp [τ]⟩) (fun i _ => rfl)
      · by_cases h1 : i = i₁
        · subst h1; simpa [τ] using hi₂
        · by_cases h2 : i = i₂
          · subst h2; simpa [τ] using hi₁
          · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
      · by_cases h1 : j = i₁
        · subst h1; simpa [τ] using hi₂
        · by_cases h2 : j = i₂
          · subst h2; simpa [τ] using hi₁
          · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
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
        have h0 : (liftj (p * MvPolynomial.X (some ej))).coeff 0 = 0 := by simp [liftj]
        have h1 : (liftj (p * MvPolynomial.X (some ej))).coeff 1 = evj p := by
          simp [liftj, ihp.1]
        refine ⟨by rw [h0]; simp [evj], ?_⟩
        rw [h1, Derivation.leibniz, MvPolynomial.pderiv_X_self, smul_eq_mul, smul_eq_mul,
          map_add, map_mul, map_mul]
        simp [evj]
      · have hmul : liftj (p * MvPolynomial.X v) =
            liftj p * Polynomial.C (MvPolynomial.X v) := by
          simp [liftj, hv]
        refine ⟨by rw [hmul, Polynomial.coeff_mul_C, ihp.1]; simp [evj, hv], ?_⟩
        rw [hmul, Polynomial.coeff_mul_C, ihp.2, Derivation.leibniz,
          MvPolynomial.pderiv_X_of_ne hv, smul_zero, zero_add, smul_eq_mul, map_mul]
        simp [evj, hv, mul_comm]
  have hA_split : mixedPartialMat d₀ edge eEquiv t (Nat.le_of_lt hj) s = Ms +
      (MvPolynomial.X (some ej) : MvPolynomial (Option E) ℝ) •
        (mixedCmat edge t ej).map MvPolynomial.C := by
    dsimp only [mixedPartialMat, Ms]
    conv_rhs => rw [add_assoc]
    congr 1
    have hsplit_sum : ∀ e : E,
        (if (eEquiv.symm e).val < j then (0 : Matrix V V (MvPolynomial (Option E) ℝ))
          else (MvPolynomial.X (some e) : MvPolynomial (Option E) ℝ) •
            (mixedCmat edge t e).map MvPolynomial.C) =
        (if (eEquiv.symm e).val < j + 1 then (0 : Matrix V V (MvPolynomial (Option E) ℝ))
          else (MvPolynomial.X (some e) : MvPolynomial (Option E) ℝ) •
            (mixedCmat edge t e).map MvPolynomial.C) +
        (if e = ej then (MvPolynomial.X (some ej) : MvPolynomial (Option E) ℝ) •
            (mixedCmat edge t ej).map MvPolynomial.C
          else 0) := by
      intro e
      by_cases hlt : (eEquiv.symm e).val < j
      · have hlt1 : (eEquiv.symm e).val < j + 1 := Nat.lt_succ_of_lt hlt
        have hne : e ≠ ej := fun h => by subst h; simp [ej] at hlt
        simp [hlt, hlt1, hne]
      · by_cases heq : e = ej
        · subst heq
          have hlt1 : (eEquiv.symm ej).val < j + 1 := by simp [ej]
          simp [hlt, hlt1]
        · have hlt1 : ¬((eEquiv.symm e).val < j + 1) :=
            not_lt_succ_of_not_lt_of_ne eEquiv hj hlt heq
          simp [hlt, hlt1, heq]
    rw [Finset.sum_congr rfl fun e _ => hsplit_sum e, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ ej]
    simp
  have hMs_free : liftj.toRingHom.mapMatrix Ms = Ms.map Polynomial.C := by
    apply Matrix.ext
    intro a b
    have hMs_el : ∀ e : E, ¬((eEquiv.symm e).val < j + 1) → some e ≠ some ej := by
      intro e hnot hEq
      have he : e = ej := Option.some.inj hEq
      subst he
      exact hnot (by simp [ej])
    have hlift_none : liftj (MvPolynomial.X none) = Polynomial.C (MvPolynomial.X none) := by
      simp [liftj, (Option.some_ne_none ej).symm]
    have hlift_C : ∀ r : ℝ,
        liftj (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := fun r => by
      simp [liftj]
    change liftj (Ms a b) = Polynomial.C (Ms a b)
    simp only [Ms, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.map_apply, smul_eq_mul, map_add, map_sub, map_sum, map_mul]
    congr 1
    · congr 1
      · congr 1
        · split_ifs <;> simp [hlift_none]
        · exact hlift_C _
      · refine Finset.sum_congr rfl fun i _ => ?_
        exact hlift_C _
    · refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hlt : (eEquiv.symm e).val < j + 1
      · simp [hlt]
      · simp only [hlt, ↓reduceIte, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          map_mul, hlift_C]
        congr 1
        simp [liftj, hMs_el e hlt]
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
    rw [RingHom.map_det liftj.toRingHom]
    congr 1
    rw [hA_split, map_add, hMs_free]
    congr 1
    apply Matrix.ext
    intro a b
    change liftj (((MvPolynomial.X (some ej) : MvPolynomial (Option E) ℝ) •
      (mixedCmat edge t ej).map MvPolynomial.C) a b) =
      ((Polynomial.X : Polynomial (MvPolynomial (Option E) ℝ)) •
        Bsum.map Polynomial.C) a b
    have halg : ∀ r : ℝ,
        algebraMap ℝ (Polynomial (MvPolynomial (Option E) ℝ)) r =
          Polynomial.C (MvPolynomial.C r) := fun _ => rfl
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, mixedCmat, Bsum,
      smul_eq_mul, map_mul, map_add, map_sub, liftj, MvPolynomial.aeval_X,
      Function.update_self, MvPolynomial.aeval_C, halg, map_one]
  rw [← (hlift_coeff _).1, ← (hlift_coeff _).2, hlift_det]
  have hbm : ∀ b : Bool, (edgeMat (edge ej) b).map (MvPolynomial.C (σ := Option E)) =
      Matrix.vecMulVec (fun a => MvPolynomial.C (edgeVec (edge ej) b a))
        (fun a => MvPolynomial.C (edgeVec (edge ej) b a)) := fun b => by
    apply Matrix.ext; intro a c; simp [edgeMat, Matrix.vecMulVec_apply]
  have hstep := coeff0_add_coeff1_det_convex_rankOne Ms
    (fun a => MvPolynomial.C (edgeVec (edge ej) false a))
    (fun a => MvPolynomial.C (edgeVec (edge ej) false a))
    (fun a => MvPolynomial.C (edgeVec (edge ej) true a))
    (fun a => MvPolynomial.C (edgeVec (edge ej) true a))
    (MvPolynomial.C (t ej))
  simpa only [Bsum, ← hbm, map_sub, map_one] using hstep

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
[Marcus, Spielman, and Srivastava, Section 5][MarcusSpielmanSrivastava2015]:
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
  let evAux : (E → ℂ) → MvPolynomial (Option E) ℝ →+* Polynomial ℂ := fun w_aux =>
    (MvPolynomial.aeval (R := ℝ)
      (Option.elim' Polynomial.X (fun e => Polynomial.C (w_aux e)))).toRingHom
  have hcoeff_none : ∀ (w_aux : E → ℂ),
      (evAux w_aux Pfinal).Monic ∧ (evAux w_aux Pfinal).natDegree = Fintype.card V := by
    intro w_aux
    have hmap : evAux w_aux Pfinal =
        ((MvPolynomial.optionEquivLeft ℝ E) Pfinal).map
          (MvPolynomial.aeval (R := ℝ) w_aux).toRingHom := by
      have hgen : ∀ P : MvPolynomial (Option E) ℝ,
          evAux w_aux P =
            ((MvPolynomial.optionEquivLeft ℝ E) P).map
              (MvPolynomial.aeval (R := ℝ) w_aux).toRingHom := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C a => simp [evAux]
        | add p q ihp ihq => simp [ihp, ihq]
        | mul_X p j ihp =>
          rw [map_mul, map_mul, Polynomial.map_mul, ihp]
          cases j <;> simp [evAux]
      exact hgen _
    obtain ⟨hmon, hdeg⟩ := mixedPiter_monic_deg d₀ edge eEquiv t m
    rw [hmap]
    exact ⟨hmon.map _, by rw [hmon.natDegree_map, hdeg]⟩
  let q₀ : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C
    (Option.elim' Polynomial.X (fun _ : E => (0 : Polynomial ℝ))) Pfinal
  have hq₀_roots : q₀.roots.card = Fintype.card V :=
    splits_of_isRealStable_eval_zero
      (mixedPiter_isRealStable d₀ edge eEquiv t ht0 ht1 m) hcoeff_none
  have hq₀_eq : q₀ = Q := by
    have hzero_eval : q₀ = MvPolynomial.eval₂ Polynomial.C
        (Option.elim' Polynomial.X (fun _ : E => (0 : Polynomial ℝ)))
        (mixedZeroPre eEquiv m Pfinal) := by
      have hgen : ∀ P : MvPolynomial (Option E) ℝ,
          MvPolynomial.eval₂ Polynomial.C
            (Option.elim' Polynomial.X (fun _ : E => (0 : Polynomial ℝ))) P =
          MvPolynomial.eval₂ Polynomial.C
            (Option.elim' Polynomial.X (fun _ : E => (0 : Polynomial ℝ)))
            (mixedZeroPre eEquiv m P) := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C a => simp [mixedZeroPre]
        | add p q ihp ihq => simp [ihp, ihq]
        | mul_X p v ihp =>
          cases v with
          | none => simp [mixedZeroPre, ihp]
          | some e =>
            have hlt : (eEquiv.symm e).val < m := (eEquiv.symm e).isLt
            simp [mixedZeroPre, hlt, ihp]
      exact hgen _
    rw [hzero_eval, mixedZeroPre_Piter_eq d₀ edge eEquiv t (le_refl m)]
    let evFinal : MvPolynomial (Option E) ℝ →+* Polynomial ℝ :=
      MvPolynomial.eval₂Hom Polynomial.C (Option.elim' Polynomial.X (fun _ : E => 0))
    change evFinal _ = Q
    dsimp only [Q]
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.arrowCongr eEquiv (Equiv.refl Bool)) _ _ fun s => ?_
    rw [map_mul]
    congr 1
    · simp only [evFinal, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      congr 1
      refine Fintype.prod_equiv eEquiv _ _ fun i => ?_
      simp
    · rw [RingHom.map_det evFinal, Matrix.charpoly, Matrix.charmatrix]
      congr 1; apply Matrix.ext; intro a b
      let sE : E → Bool := (Equiv.arrowCongr eEquiv (Equiv.refl Bool)) s
      have hsum_e : ∑ i : Fin m, edgeMat (edge (eEquiv i)) (s i) =
          Matrix.diagonal d₀ - signedAdjMatrix G (extSign sE) := by
        have hreidx : ∑ i : Fin m, edgeMat (edge (eEquiv i)) (s i) =
            ∑ e : E, edgeMat e.val (extSign sE e.val) := by
          refine Fintype.sum_equiv eEquiv _ _ fun i => ?_
          simp only [edge, extSign, sE, (eEquiv i).property, ↓reduceDIte, Subtype.eta,
            Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, Equiv.symm_apply_apply]
        rw [hreidx]
        exact sum_edgeMat_eq_degDiag_sub_signedAdj G _
      have hsum_ab := congrArg (fun M : Matrix V V ℝ => M a b) hsum_e
      simp only [Matrix.sum_apply, Matrix.sub_apply] at hsum_ab
      change evFinal _ = _
      simp only [mixedPartialMat, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, smul_eq_mul, map_add, map_sub,
        map_sum, map_mul]
      have hzero_tail : ∑ e : E,
          evFinal ((if (eEquiv.symm e).val < m then (0 : Matrix V V (MvPolynomial (Option E) ℝ))
            else (MvPolynomial.X (some e) : MvPolynomial (Option E) ℝ) •
              (mixedCmat edge t e).map MvPolynomial.C) a b) = 0 := by
        refine Finset.sum_eq_zero fun e _ => ?_
        simp [(eEquiv.symm e).isLt]
      rw [hzero_tail, add_zero]
      have hev_sum : (∑ i : Fin m, evFinal (MvPolynomial.C (edgeMat (edge (eEquiv ⟨i.val,
            i.isLt⟩)) (s i) a b))) =
          Polynomial.C (Matrix.diagonal d₀ a b - signedAdjMatrix G (extSign sE) a b) := by
        simp only [evFinal, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
        rw [← map_sum]
        exact congrArg Polynomial.C hsum_ab
      rw [hev_sum]
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, evFinal, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
        MvPolynomial.eval₂_C, Option.elim'_none, map_sub]
      change (Polynomial.X : Polynomial ℝ) *
          (MvPolynomial.eval₂ Polynomial.C (Option.elim' Polynomial.X fun _ => 0)
            (if a = b then 1 else 0)) -
          Polynomial.C (if a = b then d₀ a else 0) +
          (Polynomial.C (if a = b then d₀ a else 0) -
            Polynomial.C (signedAdjMatrix G (extSign sE) a b)) =
        (if a = b then Polynomial.X else 0) - Polynomial.C (signedAdjMatrix G (extSign sE) a b)
      split_ifs <;> simp only [MvPolynomial.eval₂_one, MvPolynomial.eval₂_zero] <;> ring
  have hq₀_mon_deg : q₀.Monic ∧ q₀.natDegree = Fintype.card V := by
    obtain ⟨hmon, hdeg⟩ := hcoeff_none (fun _ => 0)
    have hmap : evAux (fun _ => 0) Pfinal = q₀.map (algebraMap ℝ ℂ) := by
      have hgen : ∀ P : MvPolynomial (Option E) ℝ,
          evAux (fun _ => 0) P =
            (MvPolynomial.eval₂ Polynomial.C
              (Option.elim' Polynomial.X (fun _ : E => 0)) P).map (algebraMap ℝ ℂ) := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C a => simp [evAux]
        | add p q ihp ihq => simp [ihp, ihq]
        | mul_X p j ihp =>
          rw [map_mul, MvPolynomial.eval₂_mul, Polynomial.map_mul, ihp]
          cases j <;> simp [evAux]
      exact hgen _
    rw [hmap] at hmon hdeg
    have hmonR : q₀.Monic := by
      rw [Polynomial.Monic]
      apply Complex.ofReal_injective
      have h1 := hmon.leadingCoeff
      rw [Polynomial.leadingCoeff_map_of_injective Complex.ofReal_injective] at h1
      simpa using h1
    refine ⟨hmonR, ?_⟩
    rwa [hmonR.natDegree_map] at hdeg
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
      have hfix : ∀ v, σ v = v := by
        intro v
        by_contra hne
        have hpos : 0 < (Finset.univ.filter fun v : V => σ v ≠ v).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
        omega
      have hσ1 : σ = 1 := Equiv.ext hfix
      subst hσ1
      simp
    · have hpos : 0 < (Finset.univ.filter fun v : V => σ v ≠ v).card := by omega
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos
      have hv₀_ne : σ v₀ ≠ v₀ := (Finset.mem_filter.mp hv₀).2
      let u₀ := σ v₀
      have hu₀_ne : σ u₀ ≠ u₀ := by
        rw [show σ u₀ = v₀ from hinv v₀]
        exact hv₀_ne.symm
      let σ' : Equiv.Perm V := Equiv.swap v₀ u₀ * σ
      have hinv' : ∀ v, σ' (σ' v) = v := by
        intro v
        by_cases h1 : v = v₀
        · subst h1; simp [σ', u₀]
        · by_cases h2 : v = u₀
          · subst h2; simp [σ', u₀, hinv v₀]
          · have hσ1 : σ v ≠ v₀ := fun heq => h2 (by rw [← hinv v, heq])
            have hσ2 : σ v ≠ u₀ := fun heq => h1 (by rw [← hinv v, heq, hinv v₀])
            have hstep : σ' v = σ v := by
              change Equiv.swap v₀ u₀ (σ v) = σ v
              exact Equiv.swap_apply_of_ne_of_ne hσ1 hσ2
            have hstep2 : σ' (σ v) = v := by
              change Equiv.swap v₀ u₀ (σ (σ v)) = v
              rw [hinv v]
              exact Equiv.swap_apply_of_ne_of_ne h1 h2
            rw [hstep, hstep2]
      have hfilt' : Finset.univ.filter (fun v : V => σ' v ≠ v) =
          ((Finset.univ.filter (fun v : V => σ v ≠ v)).erase v₀).erase u₀ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases h1 : v = v₀
        · subst h1; simp [σ', u₀]
        · by_cases h2 : v = u₀
          · subst h2; simp [σ', u₀, hinv v₀]
          · have hσ1 : σ v ≠ v₀ := fun heq => h2 (by rw [← hinv v, heq])
            have hσ2 : σ v ≠ u₀ := fun heq => h1 (by rw [← hinv v, heq, hinv v₀])
            have hstep : σ' v = σ v := by
              change Equiv.swap v₀ u₀ (σ v) = σ v
              exact Equiv.swap_apply_of_ne_of_ne hσ1 hσ2
            simp [h1, h2, hstep]
      have hcard' : (Finset.univ.filter fun v : V => σ' v ≠ v).card + 2 = m := by
        have hu₀_mem : u₀ ∈ (Finset.univ.filter (fun v : V => σ v ≠ v)).erase v₀ :=
          Finset.mem_erase.mpr ⟨hv₀_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀_ne⟩⟩
        rw [hfilt', Finset.card_erase_of_mem hu₀_mem, Finset.card_erase_of_mem hv₀]
        have hge2 : 2 ≤ (Finset.univ.filter fun v : V => σ v ≠ v).card := by
          have hsub : ({v₀, u₀} : Finset V) ⊆ Finset.univ.filter fun v : V => σ v ≠ v := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hv₀
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀_ne⟩
          have h2 := Finset.card_le_card hsub
          rwa [Finset.card_pair hv₀_ne.symm] at h2
        omega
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
          · subst h1; left; rfl
          · by_cases h2 : v = u₀
            · subst h2; left; rw [show σ u₀ = v₀ from hinv v₀, Sym2.eq_swap]
            · right
              have hσ1 : σ v ≠ v₀ := fun heq => h2 (by rw [← hinv v, heq])
              have hσ2 : σ v ≠ u₀ := fun heq => h1 (by rw [← hinv v, heq, hinv v₀])
              have hstep : σ' v = σ v := by
                change Equiv.swap v₀ u₀ (σ v) = σ v
                exact Equiv.swap_apply_of_ne_of_ne hσ1 hσ2
              exact ⟨v, ⟨h2, h1, hv⟩, by rw [hstep]⟩
        · rintro (rfl | ⟨v, ⟨h2, h1, hv⟩, rfl⟩)
          · exact ⟨v₀, hv₀_ne, rfl⟩
          · have hσ1 : σ v ≠ v₀ := fun heq => h2 (by rw [← hinv v, heq])
            have hσ2 : σ v ≠ u₀ := fun heq => h1 (by rw [← hinv v, heq, hinv v₀])
            have hstep : σ' v = σ v := by
              change Equiv.swap v₀ u₀ (σ v) = σ v
              exact Equiv.swap_apply_of_ne_of_ne hσ1 hσ2
            exact ⟨v, hv, by rw [hstep]⟩
      have hnotmem : s(v₀, u₀) ∉
          ((Finset.univ.filter fun v : V => σ' v ≠ v).image fun v => s(v, σ' v)) := by
        intro hmem
        obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hmem
        rw [hfilt'] at hv
        have h1 : v ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        have h2 : v ≠ u₀ := (Finset.mem_erase.mp hv).1
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact h1 rfl
        · exact h2 rfl
      have hcard_p : ((Finset.univ.filter fun v : V => σ v ≠ v).image fun v => s(v, σ v)).card =
          ((Finset.univ.filter fun v : V => σ' v ≠ v).image fun v => s(v, σ' v)).card + 1 := by
        rw [hpairs_eq, Finset.card_insert_of_notMem hnotmem]
      refine ⟨?_, by omega⟩
      have hσ_eq : σ = Equiv.swap v₀ u₀ * σ' := by
        simp [σ', ← mul_assoc]
      rw [hcard_p, pow_succ]
      conv_lhs => rw [hσ_eq]
      rw [map_mul, Equiv.Perm.sign_swap hv₀_ne.symm, Units.val_mul, Int.cast_mul, hsgn']
      simp [mul_comm]

/-- **Godsil–Gutman theorem** [Godsil and Gutman, Theorem 2.2][GodsilGutman1981]:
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
  -- Expand each characteristic polynomial by Leibniz formula and interchange sums
  have hexpand : ∑ s : E → Bool, (signedAdjMatrix G (extSign s)).charpoly =
      ∑ σ : Equiv.Perm V,
        Polynomial.C (Equiv.Perm.sign σ : ℝ) *
          ∑ s : E → Bool,
            ∏ v : V, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v := by
    have hch : ∀ s : E → Bool, (signedAdjMatrix G (extSign s)).charpoly =
        ∑ σ : Equiv.Perm V,
          Polynomial.C (Equiv.Perm.sign σ : ℝ) *
            ∏ v : V, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v := fun s => by
      rw [Matrix.charpoly, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul, Polynomial.C_eq_algebraMap, map_intCast]
    simp_rw [hch]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
  -- Evaluate the inner sum over `s : E → Bool` for each permutation `σ`
  let isValidInv : Equiv.Perm V → Prop := fun σ =>
    (∀ v, σ (σ v) = v) ∧ (∀ v, σ v ≠ v → G.Adj (σ v) v)
  have hinner_zero : ∀ σ : Equiv.Perm V, ¬ isValidInv σ →
      ∑ s : E → Bool, ∏ v : V, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v = 0 := by
    intro σ hnot
    by_cases hadj : ∀ v, σ v ≠ v → G.Adj (σ v) v
    · have hnotinv : ∃ v, σ (σ v) ≠ v := by
        by_contra hall; push Not at hall; exact hnot ⟨hall, hadj⟩
      obtain ⟨v₀, hv₀⟩ := hnotinv
      have hv₀_ne : σ v₀ ≠ v₀ := fun h => hv₀ (by rw [h, h])
      have hadj₀ : G.Adj (σ v₀) v₀ := hadj v₀ hv₀_ne
      let e₀ : E := ⟨s(σ v₀, v₀), G.mem_edgeFinset.mpr hadj₀⟩
      let flip : (E → Bool) ≃ (E → Bool) :=
        { toFun := fun s => Function.update s e₀ (! s e₀)
          invFun := fun s => Function.update s e₀ (! s e₀)
          left_inv := fun s => by ext e; by_cases h : e = e₀ <;> simp [h]
          right_inv := fun s => by ext e; by_cases h : e = e₀ <;> simp [h] }
      have hneg : ∑ s : E → Bool,
            ∏ v : V, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v =
          -(∑ s : E → Bool,
            ∏ v : V, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v) := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv flip _ _ fun s => ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
        have hfac₀ : (signedAdjMatrix G (extSign (flip s))).charmatrix (σ v₀) v₀ =
            -((signedAdjMatrix G (extSign s)).charmatrix (σ v₀) v₀) := by
          have hmem : s(σ v₀, v₀) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj₀
          have hflip_eq : extSign (flip s) s(σ v₀, v₀) = ! s e₀ := by
            change (if h : s(σ v₀, v₀) ∈ G.edgeFinset then (flip s) ⟨s(σ v₀, v₀), h⟩ else false) = _
            simp only [hmem, ↓reduceDIte, flip, e₀, Equiv.coe_fn_mk, Function.update_self]
          have hs_eq : extSign s s(σ v₀, v₀) = s e₀ := by
            change (if h : s(σ v₀, v₀) ∈ G.edgeFinset then s ⟨s(σ v₀, v₀), h⟩ else false) = _
            simp only [hmem, ↓reduceDIte, e₀]
          simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
            Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hv₀_ne, ↓reduceIte,
            zero_sub, signedAdjMatrix, Matrix.of_apply, hadj₀, hflip_eq, hs_eq]
          cases s e₀ <;> simp [Bool.false_eq_true, map_neg, map_one]
        have hfac_rest : ∀ v ∈ Finset.univ.erase v₀,
            (signedAdjMatrix G (extSign (flip s))).charmatrix (σ v) v =
            (signedAdjMatrix G (extSign s)).charmatrix (σ v) v := by
          intro v hv
          have hv_ne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
          by_cases hfix : σ v = v
          · simp [Matrix.charmatrix, hfix, signedAdjMatrix]
          · simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
              Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hfix, ↓reduceIte,
              zero_sub, signedAdjMatrix, Matrix.of_apply]
            by_cases ha : G.Adj (σ v) v
            · have hmem : s(σ v, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr ha
              have hne_e : (⟨s(σ v, v), hmem⟩ : E) ≠ e₀ := by
                intro heq
                have hsym : s(σ v, v) = s(σ v₀, v₀) := congrArg Subtype.val heq
                rw [Sym2.eq_iff] at hsym
                rcases hsym with ⟨_, hv'⟩ | ⟨h1, h2⟩
                · exact hv_ne hv'
                · exact hv₀ (h2 ▸ h1)
              have heq_ext : extSign (flip s) s(σ v, v) = extSign s s(σ v, v) := by
                change (if h : s(σ v, v) ∈ G.edgeFinset then (flip s) ⟨s(σ v, v), h⟩ else false) =
                  (if h : s(σ v, v) ∈ G.edgeFinset then s ⟨s(σ v, v), h⟩ else false)
                simp only [hmem, ↓reduceDIte, flip, Equiv.coe_fn_mk,
                  Function.update_of_ne hne_e]
              simp only [ha, ↓reduceIte, heq_ext]
            · simp only [ha, ↓reduceIte]
        rw [hfac₀, Finset.prod_congr rfl hfac_rest]
        ring
      set T : Polynomial ℝ := ∑ s : E → Bool,
        ∏ v : V, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v
      have h2 : (2 : Polynomial ℝ) * T = 0 := by
        rw [two_mul]
        calc T + T = T + -T := by rw [← hneg]
          _ = 0 := add_neg_cancel T
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · push Not at hadj
      obtain ⟨v₀, hv₀_ne, hna⟩ := hadj
      refine Finset.sum_eq_zero fun s _ => ?_
      refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
      simp [Matrix.charmatrix, hv₀_ne, signedAdjMatrix, hna]
  have hinner_valid : ∀ σ : Equiv.Perm V, isValidInv σ →
      let M : Finset (Sym2 V) :=
        (Finset.univ.filter fun v : V => σ v ≠ v).image fun v => s(v, σ v)
      ∑ s : E → Bool, ∏ v : V, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v =
        Polynomial.C ((2 : ℝ) ^ G.edgeFinset.card) *
          Polynomial.X ^ (Fintype.card V - 2 * M.card) := by
    intro σ ⟨hinv, hadj⟩ M
    have hprod_eq : ∀ s : E → Bool,
        ∏ v : V, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v =
          Polynomial.X ^ (Fintype.card V - 2 * M.card) := by
      intro s
      have hsplit : (Finset.univ : Finset V) =
          (Finset.univ.filter fun v : V => σ v = v) ∪
            (Finset.univ.filter fun v : V => σ v ≠ v) := by
        ext v; simp [em]
      have hdisj : Disjoint (Finset.univ.filter fun v : V => σ v = v)
          (Finset.univ.filter fun v : V => σ v ≠ v) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      rw [hsplit, Finset.prod_union hdisj]
      have hfix_prod : ∏ v ∈ Finset.univ.filter (fun v : V => σ v = v),
          (signedAdjMatrix G (extSign s)).charmatrix (σ v) v =
          Polynomial.X ^ (Fintype.card V - 2 * M.card) := by
        have hterm : ∀ v ∈ Finset.univ.filter (fun v : V => σ v = v),
            (signedAdjMatrix G (extSign s)).charmatrix (σ v) v = Polynomial.X := by
          intro v hv
          have hfv : σ v = v := (Finset.mem_filter.mp hv).2
          simp [Matrix.charmatrix, hfv, signedAdjMatrix]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const]
        congr 1
        have h2c : 2 * M.card = (Finset.univ.filter fun v : V => σ v ≠ v).card :=
          (sign_involution_eq_neg_one_pow σ hinv).2
        have htot : (Finset.univ.filter fun v : V => σ v = v).card +
            (Finset.univ.filter fun v : V => σ v ≠ v).card = Fintype.card V := by
          rw [← Finset.card_union_of_disjoint hdisj, ← hsplit, Finset.card_univ]
        omega
      have hmov_prod : ∏ v ∈ Finset.univ.filter (fun v : V => σ v ≠ v),
          (signedAdjMatrix G (extSign s)).charmatrix (σ v) v = 1 := by
        have hsq : (∏ v ∈ Finset.univ.filter (fun v : V => σ v ≠ v),
            (signedAdjMatrix G (extSign s)).charmatrix (σ v) v) =
          ∏ v ∈ Finset.univ.filter (fun v : V => σ v ≠ v),
            Polynomial.C (if extSign s s(σ v, v) then (1 : ℝ) else -1) := by
          refine Finset.prod_congr rfl fun v hv => ?_
          have hne : σ v ≠ v := (Finset.mem_filter.mp hv).2
          have ha : G.Adj (σ v) v := hadj v hne
          simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
            Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hne, ↓reduceIte,
            zero_sub, signedAdjMatrix, Matrix.of_apply, ha]
          cases extSign s s(σ v, v) <;> simp [Bool.false_eq_true, map_neg, map_one]
        rw [hsq, ← map_prod]
        suffices h1 : ∏ v ∈ Finset.univ.filter (fun v : V => σ v ≠ v),
            (if extSign s s(σ v, v) then (1 : ℝ) else -1) = 1 by
          rw [h1, map_one]
        -- Group pairs `{v, σ v}` by induction on `M`
        have hpair_prod : ∀ S : Finset V, (∀ v ∈ S, σ v ∈ S ∧ σ v ≠ v) →
            ∏ v ∈ S, (if extSign s s(σ v, v) then (1 : ℝ) else -1) = 1 := by
          intro S
          induction S using Finset.strongInduction with
          | H S ih =>
            intro hS
            by_cases hne : S.Nonempty
            · obtain ⟨v₀, hv₀⟩ := hne
              have hu₀_in : σ v₀ ∈ S := (hS v₀ hv₀).1
              have hne₀ : σ v₀ ≠ v₀ := (hS v₀ hv₀).2
              let S' := (S.erase v₀).erase (σ v₀)
              have hS'_ss : S' ⊂ S :=
                (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hv₀)
              have hS'_inv : ∀ v ∈ S', σ v ∈ S' ∧ σ v ≠ v := by
                intro v hv
                have hvS : v ∈ S := (Finset.erase_subset _ _ (Finset.erase_subset _ _ hv))
                have h1 : v ≠ σ v₀ := (Finset.mem_erase.mp hv).1
                have h2 : v ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
                refine ⟨Finset.mem_erase.mpr ⟨fun heq => h2 (by rw [← hinv v, heq, hinv]),
                  Finset.mem_erase.mpr ⟨fun heq => h1 (by rw [← hinv v, heq]), (hS v hvS).1⟩⟩,
                  (hS v hvS).2⟩
              have hpair_eq : S = insert v₀ (insert (σ v₀) S') := by
                ext v
                simp only [S', Finset.mem_insert, Finset.mem_erase]
                by_cases h1 : v = v₀
                · subst h1; simp [hv₀]
                · by_cases h2 : v = σ v₀
                  · subst h2; simp [hu₀_in]
                  · simp [h1, h2]
              have hv₀_not : v₀ ∉ insert (σ v₀) S' := by
                simp [S', Ne.symm hne₀]
              have hu₀_not : σ v₀ ∉ S' := Finset.notMem_erase _ _
              rw [hpair_eq, Finset.prod_insert hv₀_not, Finset.prod_insert hu₀_not,
                ih S' hS'_ss hS'_inv, mul_one, hinv v₀, Sym2.eq_swap]
              cases extSign s s(v₀, σ v₀) <;> norm_num
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
        exact hpair_prod _ fun v hv =>
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_filter.mp hv).2
            (by rw [hinv v] at h; exact h.symm)⟩, (Finset.mem_filter.mp hv).2⟩
      rw [hfix_prod, hmov_prod, mul_one]
    simp_rw [hprod_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, nsmul_eq_mul, map_pow]
    simp [Polynomial.C_ofNat]
  -- Biject valid involutions `σ` with matchings `M ∈ matchingsFinset G`
  rw [hexpand]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isValidInv]
  have hzero_part : ∑ σ ∈ Finset.univ.filter (fun σ => ¬ isValidInv σ),
      Polynomial.C (Equiv.Perm.sign σ : ℝ) *
        ∑ s : E → Bool, ∏ v : V, (signedAdjMatrix G (extSign s)).charmatrix (σ v) v = 0 := by
    refine Finset.sum_eq_zero fun σ hσ => ?_
    rw [hinner_zero σ (Finset.mem_filter.mp hσ).2, mul_zero]
  rw [hzero_part, add_zero, Finset.mul_sum]
  rw [matchingPoly]
  refine Finset.sum_bij
    (fun σ _ => (Finset.univ.filter fun v : V => σ v ≠ v).image fun v => s(v, σ v))
    ?_ ?_ ?_ ?_
  · -- Maps valid involutions into `matchingsFinset G`
    intro σ hσ
    obtain ⟨hinv, hadj⟩ := (Finset.mem_filter.mp hσ).2
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
      exact G.mem_edgeFinset.mpr ((G.adj_comm _ _).mp (hadj v (Finset.mem_filter.mp hv).2))
    · intro e₁ he₁ e₂ he₂ hne v ⟨hv1, hv2⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he₂
      rw [Sym2.mem_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · exact hne (by rw [h])
      · exact hne (by rw [h, hinv b, Sym2.eq_swap])
      · exact hne (by rw [← h, hinv a, Sym2.eq_swap])
      · have heq : a = b := by rw [← hinv a, h, hinv b]
        exact hne (by rw [heq])
  · -- Injectivity on valid involutions
    intro σ₁ hσ₁ σ₂ hσ₂ heq
    obtain ⟨hinv₁, _⟩ := (Finset.mem_filter.mp hσ₁).2
    obtain ⟨hinv₂, _⟩ := (Finset.mem_filter.mp hσ₂).2
    ext v
    by_cases h1 : σ₁ v = v
    · by_contra h2
      have hmem : s(v, σ₂ v) ∈ (Finset.univ.filter fun w : V => σ₂ w ≠ w).image
          (fun w => s(w, σ₂ w)) :=
        Finset.mem_image.mpr ⟨v,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => h2 (h1.trans h.symm)⟩, rfl⟩
      rw [← heq] at hmem
      obtain ⟨w, hw, hsym⟩ := Finset.mem_image.mp hmem
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, _⟩ | ⟨h1', h2'⟩
      · exact (Finset.mem_filter.mp hw).2 h1
      · subst h2'
        exact (Finset.mem_filter.mp hw).2 (by rw [hinv₁ w] at h1; exact h1.symm)
    · have hmem : s(v, σ₁ v) ∈ (Finset.univ.filter fun w : V => σ₁ w ≠ w).image
          (fun w => s(w, σ₁ w)) :=
        Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
      rw [heq] at hmem
      obtain ⟨w, _, hsym⟩ := Finset.mem_image.mp hmem
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, h⟩ | ⟨h1', h2'⟩
      · exact h.symm
      · calc σ₁ v = w := h1'.symm
          _ = σ₂ (σ₂ w) := (hinv₂ w).symm
          _ = σ₂ v := by rw [h2']
  · -- Surjectivity onto `matchingsFinset G`
    intro M hM
    obtain ⟨hsub, hdisj⟩ := (mem_matchingsFinset G).mp hM
    let f : V → V := fun v =>
      if h : ∃ u : V, s(v, u) ∈ M then h.choose else v
    have hf_edge : ∀ v u, s(v, u) ∈ M → f v = u := by
      intro v u hvu
      have hex : ∃ w, s(v, w) ∈ M := ⟨u, hvu⟩
      simp only [f, hex, ↓reduceDIte]
      have hch := hex.choose_spec
      by_contra hne
      have he_ne : s(v, hex.choose) ≠ s(v, u) := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact hne h
        · exact hne (h2.trans h1)
      exact hdisj _ hch _ hvu he_ne v ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    have hf_inv : ∀ v, f (f v) = v := by
      intro v
      by_cases hex : ∃ u, s(v, u) ∈ M
      · obtain ⟨u, hu⟩ := hex
        rw [hf_edge v u hu]
        exact hf_edge u v (Sym2.eq_swap ▸ hu)
      · simp [f, hex]
    let σ : Equiv.Perm V :=
      { toFun := f, invFun := f, left_inv := hf_inv, right_inv := hf_inv }
    have hvalid : isValidInv σ := by
      refine ⟨hf_inv, fun v hne => ?_⟩
      by_cases hex : ∃ u, s(v, u) ∈ M
      · obtain ⟨u, hu⟩ := hex
        have hfu : σ v = u := hf_edge v u hu
        rw [hfu]
        exact (G.adj_comm _ _).mp (G.mem_edgeFinset.mp (hsub hu))
      · exfalso; exact hne (by simp [σ, f, hex])
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid⟩, ?_⟩
    ext e
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hne, rfl⟩
      by_cases hex : ∃ u, s(v, u) ∈ M
      · obtain ⟨u, hu⟩ := hex
        rwa [show σ v = u from hf_edge v u hu]
      · exfalso; exact hne (by simp [σ, f, hex])
    · intro he
      have hadj := G.mem_edgeFinset.mp (hsub he)
      have hmk := Sym2.mk_fst_out_snd_out e
      have hne : e.out.1 ≠ e.out.2 := by rw [← hmk] at hadj; exact G.ne_of_adj hadj
      have hmem : s(e.out.1, e.out.2) ∈ M := hmk.symm ▸ he
      refine ⟨e.out.1, ?_, ?_⟩
      · rw [show σ e.out.1 = e.out.2 from hf_edge _ _ hmem]
        exact hne.symm
      · rw [show σ e.out.1 = e.out.2 from hf_edge _ _ hmem, hmk]
  · -- Term equality
    intro σ hσ
    have hval := (Finset.mem_filter.mp hσ).2
    rw [hinner_valid σ hval, (sign_involution_eq_neg_one_pow σ hval.1).1]
    have h12 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    have hpow : Polynomial.C ((1 / 2 : ℝ) ^ G.edgeFinset.card) *
        Polynomial.C ((2 : ℝ) ^ G.edgeFinset.card) = 1 := by
      rw [← map_mul, ← mul_pow, h12, one_pow, map_one]
    calc Polynomial.C ((1 / 2 : ℝ) ^ G.edgeFinset.card) *
          (Polynomial.C ((-1 : ℝ) ^ _) *
            (Polynomial.C ((2 : ℝ) ^ G.edgeFinset.card) * Polynomial.X ^ _))
        = (Polynomial.C ((1 / 2 : ℝ) ^ G.edgeFinset.card) *
            Polynomial.C ((2 : ℝ) ^ G.edgeFinset.card)) *
          (Polynomial.C ((-1 : ℝ) ^ _) * Polynomial.X ^ _) := by ring
      _ = ((-1 : ℝ) ^ _) • Polynomial.X ^ _ := by rw [hpow, one_mul, Polynomial.C_mul']

/-- Vertex-deletion recurrence for the matching polynomial:
`μ_G(X) = X * μ_{G - v}(X) - ∑_{u ~ v} μ_{G - v - u}(X)`. -/
public theorem matchingPoly_eq_sub_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    matchingPoly G =
      Polynomial.X * matchingPoly (G.induce {w : V | w ≠ v}) -
      ∑ u ∈ G.neighborFinset v, matchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u}) := by
  classical
  -- Partition `matchingsFinset G` into matchings avoiding `v` and those covering `v`
  let M_avoid := (matchingsFinset G).filter fun M => ∀ e ∈ M, v ∉ e
  let M_hit (u : V) := (matchingsFinset G).filter fun M => s(v, u) ∈ M
  have hpart : matchingsFinset G = M_avoid ∪ (G.neighborFinset v).biUnion M_hit := by
    ext M
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, M_avoid, M_hit]
    constructor
    · intro hM
      by_cases hav : ∀ e ∈ M, v ∉ e
      · exact Or.inl ⟨hM, hav⟩
      · right
        push Not at hav
        obtain ⟨e, heM, hve⟩ := hav
        have hadj := G.mem_edgeFinset.mp (((mem_matchingsFinset G).mp hM).1 heM)
        have hmk := Sym2.mk_fst_out_snd_out e
        rw [← hmk, Sym2.mem_iff] at hve
        rcases hve with h1 | h2
        · refine ⟨e.out.2, ?_, hM, ?_⟩
          · rw [SimpleGraph.mem_neighborFinset]
            rw [← hmk] at hadj; rwa [h1]
          · rwa [h1, hmk]
        · refine ⟨e.out.1, ?_, hM, ?_⟩
          · rw [SimpleGraph.mem_neighborFinset]
            rw [← hmk] at hadj; rw [h2]; exact (G.adj_comm _ _).mp hadj
          · rw [h2, Sym2.eq_swap, hmk]; exact heM
    · rintro (⟨hM, _⟩ | ⟨_, _, hM, _⟩) <;> exact hM
  have hdisj_top : Disjoint M_avoid ((G.neighborFinset v).biUnion M_hit) := by
    rw [Finset.disjoint_left]
    intro M h1 h2
    obtain ⟨_, hav⟩ := Finset.mem_filter.mp h1
    obtain ⟨u, _, hMu⟩ := Finset.mem_biUnion.mp h2
    exact hav s(v, u) (Finset.mem_filter.mp hMu).2 (Sym2.mem_mk_left v u)
  have hdisj_u : (G.neighborFinset v : Set V).PairwiseDisjoint M_hit := by
    intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro M h1 h2
    have hM := (mem_matchingsFinset G).mp (Finset.mem_filter.mp h1).1
    have he1 := (Finset.mem_filter.mp h1).2
    have he2 := (Finset.mem_filter.mp h2).2
    have he_ne : s(v, u₁) ≠ s(v, u₂) := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h1', h2'⟩
      · exact hne h
      · exact hne (h2'.trans h1')
    exact hM.2 _ he1 _ he2 he_ne v ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  rw [matchingPoly, show G.edgeFinset.powerset.filter _ = matchingsFinset G from rfl, hpart,
    Finset.sum_union hdisj_top, Finset.sum_biUnion hdisj_u, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  -- Match the `M_avoid` sum with `X * matchingPoly (G - v)`
  have havoid_eq : ∑ M ∈ M_avoid,
        ((-1 : ℝ) ^ M.card) • Polynomial.X ^ (Fintype.card V - 2 * M.card) =
      Polynomial.X * matchingPoly (G.induce {w : V | w ≠ v}) := by
    rw [matchingPoly, Finset.mul_sum]
    let emb : {w : V // w ≠ v} ↪ V := Function.Embedding.subtype _
    refine (Finset.sum_bij (fun M _ => M.image (Sym2.map emb)) ?_ ?_ ?_ ?_).symm
    · intro M hM
      refine Finset.mem_filter.mpr
        ⟨(mem_matchingsFinset G).mpr
          (isMatching_image_map emb emb.injective (fun h => h) ((mem_matchingsFinset _).mp hM)), ?_⟩
      intro e he hv
      obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨w, _, hw⟩ := Sym2.mem_map.mp hv
      exact w.property hw
    · intro M₁ _ M₂ _ heq
      have hinj : Function.Injective (Sym2.map emb) := Sym2.map.injective emb.injective
      exact Finset.image_injective hinj heq
    · intro M hM
      obtain ⟨hM_m, hav⟩ := Finset.mem_filter.mp hM
      obtain ⟨hsub, hdisj⟩ := (mem_matchingsFinset G).mp hM_m
      let M' := (G.induce {w : V | w ≠ v}).edgeFinset.filter fun e' => Sym2.map emb e' ∈ M
      refine ⟨M', (mem_matchingsFinset _).mpr
        (isMatching_filter_preimage emb emb.injective ⟨hsub, hdisj⟩), ?_⟩
      ext e
      simp only [Finset.mem_image, M', Finset.mem_filter]
      constructor
      · rintro ⟨e', ⟨_, hm⟩, rfl⟩; exact hm
      · intro heM
        have hmk := Sym2.mk_fst_out_snd_out e
        have h1 : e.out.1 ≠ v := fun h =>
          hav e heM (by rw [← hmk, h]; exact Sym2.mem_mk_left _ _)
        have h2 : e.out.2 ≠ v := fun h =>
          hav e heM (by rw [← hmk, h]; exact Sym2.mem_mk_right _ _)
        let e' : Sym2 {w : V // w ≠ v} := s(⟨e.out.1, h1⟩, ⟨e.out.2, h2⟩)
        have hmap : Sym2.map emb e' = e := hmk
        have hadj : (G.induce {w : V | w ≠ v}).Adj ⟨e.out.1, h1⟩ ⟨e.out.2, h2⟩ := by
          have := G.mem_edgeFinset.mp (hsub heM)
          rwa [← hmk] at this
        exact ⟨e', ⟨SimpleGraph.mem_edgeFinset.mpr hadj, hmap.symm ▸ heM⟩, hmap⟩
    · intro M hM
      have hcard_img : (M.image (Sym2.map emb)).card = M.card :=
        Finset.card_image_of_injective M (Sym2.map.injective emb.injective)
      have hcard_sub : Fintype.card {w : V // w ≠ v} = Fintype.card V - 1 := by
        have heq : (Finset.univ.filter fun w : V => w ≠ v) = Finset.univ.erase v := by
          ext w; simp
        rw [Fintype.card_subtype, heq, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ]
      have h2le : 2 * M.card ≤ Fintype.card {w : V // w ≠ v} := by
        obtain ⟨hsub, hdisj⟩ := (mem_matchingsFinset _).mp hM
        have hsum_v : ∑ e ∈ M, e.toFinset.card = 2 * M.card := by
          have h2 : ∀ e ∈ M, e.toFinset.card = 2 := fun e he => by
            have hadj := SimpleGraph.mem_edgeFinset.mp (hsub he)
            have hmk := Sym2.mk_fst_out_snd_out e
            rw [← hmk] at hadj ⊢
            exact Sym2.card_toFinset_of_not_isDiag _
              ((G.induce {w : V | w ≠ v}).not_isDiag_of_mem_edgeSet hadj)
          rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [← hsum_v, ← Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne =>
          Finset.disjoint_left.mpr fun w hw1 hw2 =>
            hdisj e₁ he₁ e₂ he₂ hne w ⟨Sym2.mem_toFinset.mp hw1, Sym2.mem_toFinset.mp hw2⟩)]
        exact Finset.card_le_univ _
      have hv_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      rw [hcard_img, mul_smul_comm, ← pow_succ', show Fintype.card V - 2 * M.card =
        (Fintype.card {w : V // w ≠ v} - 2 * M.card) + 1 by omega]
      rfl
  -- Match each `M_hit u` sum with `-matchingPoly (G - v - u)`
  have hhit_eq : ∀ u ∈ G.neighborFinset v,
      ∑ M ∈ M_hit u, ((-1 : ℝ) ^ M.card) • Polynomial.X ^ (Fintype.card V - 2 * M.card) =
        -matchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u}) := by
    intro u hu
    have huv : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
    have hne_vu : v ≠ u := G.ne_of_adj huv
    rw [matchingPoly, ← Finset.sum_neg_distrib]
    let emb : {w : V // w ≠ v ∧ w ≠ u} ↪ V := Function.Embedding.subtype _
    refine (Finset.sum_bij (fun M _ => insert s(v, u) (M.image (Sym2.map emb))) ?_ ?_ ?_ ?_).symm
    · intro M hM
      have hM_img := isMatching_image_map emb emb.injective (fun h => h)
        ((mem_matchingsFinset _).mp hM)
      refine Finset.mem_filter.mpr
        ⟨(mem_matchingsFinset G).mpr ⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he₁
        · exact G.mem_edgeFinset.mpr huv
        · exact hM_img.1 he₁
      · intro e₁ he₁ e₂ he₂ hne w ⟨hw1, hw2⟩
        rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
        · exact hne rfl
        · obtain ⟨e₂', _, rfl⟩ := Finset.mem_image.mp he₂'
          obtain ⟨w₂, _, rfl⟩ := Sym2.mem_map.mp hw2
          rw [Sym2.mem_iff] at hw1
          exact hw1.elim w₂.property.1 w₂.property.2
        · obtain ⟨e₁', _, rfl⟩ := Finset.mem_image.mp he₁'
          obtain ⟨w₁, _, rfl⟩ := Sym2.mem_map.mp hw1
          rw [Sym2.mem_iff] at hw2
          exact hw2.elim w₁.property.1 w₁.property.2
        · exact hM_img.2 _ he₁' _ he₂' hne w ⟨hw1, hw2⟩
    · intro M₁ _ M₂ _ heq
      have hnot : ∀ M : Finset (Sym2 {w : V // w ≠ v ∧ w ≠ u}),
          s(v, u) ∉ M.image (Sym2.map emb) := by
        intro M hmem
        obtain ⟨e', _, heq'⟩ := Finset.mem_image.mp hmem
        have hv : v ∈ Sym2.map emb e' := heq'.symm ▸ Sym2.mem_mk_left v u
        obtain ⟨w, _, hw⟩ := Sym2.mem_map.mp hv
        exact w.property.1 hw
      have himg : M₁.image (Sym2.map emb) = M₂.image (Sym2.map emb) := by
        have h1 := congrArg (fun S => S.erase s(v, u)) heq
        simpa [Finset.erase_insert (hnot M₁), Finset.erase_insert (hnot M₂)] using h1
      exact Finset.image_injective (Sym2.map.injective emb.injective) himg
    · intro M hM
      obtain ⟨hM_m, hvu_in⟩ := Finset.mem_filter.mp hM
      obtain ⟨hsub, hdisj⟩ := (mem_matchingsFinset G).mp hM_m
      let M' := (G.induce {w : V | w ≠ v ∧ w ≠ u}).edgeFinset.filter fun e' => Sym2.map emb e' ∈ M
      refine ⟨M', (mem_matchingsFinset _).mpr
        (isMatching_filter_preimage emb emb.injective ⟨hsub, hdisj⟩), ?_⟩
      ext e
      simp only [Finset.mem_insert, Finset.mem_image, M', Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨e', ⟨_, hm⟩, rfl⟩)
        · exact hvu_in
        · exact hm
      · intro heM
        by_cases hevu : e = s(v, u)
        · exact Or.inl hevu
        · right
          have hv_out : v ∉ e := fun hv =>
            hdisj e heM s(v, u) hvu_in hevu v ⟨hv, Sym2.mem_mk_left v u⟩
          have hu_out : u ∉ e := fun hu' =>
            hdisj e heM s(v, u) hvu_in hevu u ⟨hu', Sym2.mem_mk_right v u⟩
          have hmk := Sym2.mk_fst_out_snd_out e
          have h1 : e.out.1 ≠ v ∧ e.out.1 ≠ u :=
            ⟨fun h => hv_out (by rw [← hmk, h]; exact Sym2.mem_mk_left _ _),
             fun h => hu_out (by rw [← hmk, h]; exact Sym2.mem_mk_left _ _)⟩
          have h2 : e.out.2 ≠ v ∧ e.out.2 ≠ u :=
            ⟨fun h => hv_out (by rw [← hmk, h]; exact Sym2.mem_mk_right _ _),
             fun h => hu_out (by rw [← hmk, h]; exact Sym2.mem_mk_right _ _)⟩
          let e' : Sym2 {w : V // w ≠ v ∧ w ≠ u} := s(⟨e.out.1, h1⟩, ⟨e.out.2, h2⟩)
          have hmap : Sym2.map emb e' = e := hmk
          have hadj : (G.induce {w : V | w ≠ v ∧ w ≠ u}).Adj ⟨e.out.1, h1⟩ ⟨e.out.2, h2⟩ := by
            have := G.mem_edgeFinset.mp (hsub heM)
            rwa [← hmk] at this
          exact ⟨e', ⟨SimpleGraph.mem_edgeFinset.mpr hadj, hmap.symm ▸ heM⟩, hmap⟩
    · intro M hM
      have hnot : s(v, u) ∉ M.image (Sym2.map emb) := by
        intro hmem
        obtain ⟨e', _, heq'⟩ := Finset.mem_image.mp hmem
        have hv : v ∈ Sym2.map emb e' := heq'.symm ▸ Sym2.mem_mk_left v u
        obtain ⟨w, _, hw⟩ := Sym2.mem_map.mp hv
        exact w.property.1 hw
      have hcard_ins : (insert s(v, u) (M.image (Sym2.map emb))).card = M.card + 1 := by
        rw [Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective M (Sym2.map.injective emb.injective)]
      have hcard_sub : Fintype.card {w : V // w ≠ v ∧ w ≠ u} = Fintype.card V - 2 := by
        have heq : (Finset.univ.filter fun w : V => w ≠ v ∧ w ≠ u) =
            (Finset.univ.erase v).erase u := by
          ext w; simp [and_comm]
        rw [Fintype.card_subtype, heq,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_vu.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
        omega
      rw [hcard_ins, pow_succ, mul_neg_one, neg_smul, show Fintype.card V - 2 * (M.card + 1) =
        Fintype.card {w : V // w ≠ v ∧ w ≠ u} - 2 * M.card by omega]
      rfl
  rw [havoid_eq, Finset.sum_congr rfl fun u hu => by rw [hhit_eq u hu]]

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
[Heilmann and Lieb, Theorem 4.3][HeilmannLieb1972]: for `2 ≤ d` and `x ≥ 2 √(d - 1)`,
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
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (by linarith)
    have hα_sq : α * α = (d : ℝ) - 1 := Real.mul_self_sqrt (by linarith)
    -- Step 1: Strict vertex-deletion recurrence bound for any vertex `v`.
    have hvertex : ∀ v : V,
        0 < (matchingPoly (G.induce {w : V | w ≠ v})).eval x ∧
        (x - (G.degree v : ℝ) / α) * (matchingPoly (G.induce {w : V | w ≠ v})).eval x ≤
          (matchingPoly G).eval x ∧
        ((G.neighborFinset v).Nonempty →
          (x - (G.degree v : ℝ) / α) * (matchingPoly (G.induce {w : V | w ≠ v})).eval x <
            (matchingPoly G).eval x) := by
      intro v
      let V₁ := {w : V // w ≠ v}
      let G₁ := G.induce {w : V | w ≠ v}
      have hcard₁ : Fintype.card V₁ = m - 1 := by
        have heq : (Finset.univ.filter fun w : V => w ≠ v) = Finset.univ.erase v := by
          ext w; simp
        rw [Fintype.card_subtype, heq, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ, hcard]
      have hcard₁_lt : Fintype.card V₁ < m := by
        have hpos : 0 < m := hcard ▸ Fintype.card_pos_iff.mpr ⟨v⟩
        omega
      have hdeg₁ : ∀ w : V₁, G₁.degree w ≤ d := by
        intro w
        have hle : G₁.degree w ≤ G.degree w.val := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          have hcard_emb : (G₁.neighborFinset w).card =
              ((G₁.neighborFinset w).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
          rw [hcard_emb]
          refine Finset.card_le_card fun z hz => ?_
          obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
          exact (SimpleGraph.mem_neighborFinset G w.val z'.val).mpr
            ((SimpleGraph.mem_neighborFinset G₁ w z').mp hz')
        exact hle.trans (hdeg w.val)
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
            (1 / α) * (matchingPoly G₁).eval x := by
        intro u hu
        have huv : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
        have huv_ne : u ≠ v := (G.ne_of_adj huv).symm
        let u₁ : V₁ := ⟨u, huv_ne⟩
        have hu₁_deg : G₁.degree u₁ ≤ d - 1 := by
          have hlt : G₁.degree u₁ < G.degree u := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree,
              ← SimpleGraph.card_neighborFinset_eq_degree]
            have hcard_emb : (G₁.neighborFinset u₁).card =
                ((G₁.neighborFinset u₁).image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
            rw [hcard_emb]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
            · intro z hz
              obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
              exact (SimpleGraph.mem_neighborFinset G u z'.val).mpr
                ((SimpleGraph.mem_neighborFinset G₁ u₁ z').mp hz')
            · intro heq
              have hv_in : v ∈ (G₁.neighborFinset u₁).image Subtype.val := by
                rw [heq]; exact (SimpleGraph.mem_neighborFinset G u v).mpr
                  ((G.adj_comm _ _).mp huv)
              obtain ⟨z', _, hz'⟩ := Finset.mem_image.mp hv_in
              exact z'.property hz'
          have := hdeg u
          omega
        let eIso : G.induce {w : V | w ≠ v ∧ w ≠ u} ≃g G₁.induce {w₁ : V₁ | w₁ ≠ u₁} :=
          { toFun := fun w => ⟨⟨w.val, w.property.1⟩,
              fun h => w.property.2 (congrArg Subtype.val h)⟩
            invFun := fun w => ⟨w.val.val, w.val.property, fun h => w.property (Subtype.ext h)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        rw [matchingPoly_congr_iso eIso]
        have hlt := hratio₁ u₁ hu₁_deg
        rw [one_div, inv_mul_eq_div, lt_div_iff₀ hα_pos, mul_comm]
        exact hlt
      have hsum_eq : ∑ _u ∈ G.neighborFinset v, (1 / α) * (matchingPoly G₁).eval x =
          ((G.degree v : ℝ) / α) * (matchingPoly G₁).eval x := by
        rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
        ring
      refine ⟨hpos₁, ?_, fun hne => ?_⟩
      · have hsum_le : ∑ u ∈ G.neighborFinset v,
            (matchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u})).eval x ≤
          ((G.degree v : ℝ) / α) * (matchingPoly G₁).eval x :=
          (Finset.sum_le_sum fun u hu => (hterm u hu).le).trans_eq hsum_eq
        linarith
      · have hsum_lt : ∑ u ∈ G.neighborFinset v,
            (matchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u})).eval x <
          ((G.degree v : ℝ) / α) * (matchingPoly G₁).eval x :=
          (Finset.sum_lt_sum_of_nonempty hne hterm).trans_eq hsum_eq
        linarith
    refine ⟨?_, ?_⟩
    · by_cases hempty : IsEmpty V
      · have hcard0 : Fintype.card V = 0 := Fintype.card_eq_zero
        have hm0 : matchingsFinset G = {∅} := by
          ext M
          simp only [mem_matchingsFinset, Finset.mem_singleton]
          constructor
          · intro ⟨hsub, _⟩
            ext e
            exact (IsEmpty.false (Quot.out e).1).elim
          · rintro rfl; exact ⟨Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim⟩
        rw [matchingPoly, show G.edgeFinset.powerset.filter _ = matchingsFinset G from rfl, hm0,
          Finset.sum_singleton, Finset.card_empty, hcard0]
        simp
      · rw [not_isEmpty_iff] at hempty
        obtain ⟨v₀⟩ := hempty
        obtain ⟨hpos₁, hge, hgt_ne⟩ := hvertex v₀
        by_cases hne : (G.neighborFinset v₀).Nonempty
        · have hd_le : (G.degree v₀ : ℝ) ≤ d := by exact_mod_cast hdeg v₀
          have hnn_coeff : 0 ≤ x - (G.degree v₀ : ℝ) / α := by
            have h1 : (G.degree v₀ : ℝ) / α ≤ (d : ℝ) / α :=
              div_le_div_of_nonneg_right hd_le hα_pos.le
            have h2 : (d : ℝ) / α ≤ 2 * α := by
              rw [div_le_iff₀ hα_pos, mul_assoc, hα_sq]
              linarith
            linarith
          exact lt_of_le_of_lt (mul_nonneg hnn_coeff hpos₁.le) (hgt_ne hne)
        · have hdeg0 : G.degree v₀ = 0 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree,
              Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          rw [hdeg0, Nat.cast_zero, zero_div, sub_zero] at hge
          exact lt_of_lt_of_le (mul_pos (by linarith) hpos₁) hge
    · intro v hv
      obtain ⟨hpos₁, hge, hgt_ne⟩ := hvertex v
      by_cases hne : (G.neighborFinset v).Nonempty
      · have hv_le : (G.degree v : ℝ) ≤ (d : ℝ) - 1 := by
          have h1 : G.degree v + 1 ≤ d := by omega
          have h2 : (G.degree v : ℝ) + 1 ≤ d := by exact_mod_cast h1
          linarith
        have hge_coeff : α ≤ x - (G.degree v : ℝ) / α := by
          have h1 : (G.degree v : ℝ) / α ≤ ((d : ℝ) - 1) / α :=
            div_le_div_of_nonneg_right hv_le hα_pos.le
          have h2 : ((d : ℝ) - 1) / α = α := by
            rw [div_eq_iff hα_pos.ne', hα_sq]
          linarith
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hge_coeff hpos₁.le) (hgt_ne hne)
      · have hdeg0 : G.degree v = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        rw [hdeg0, Nat.cast_zero, zero_div, sub_zero] at hge
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) hpos₁) hge

/-- **Strict Heilmann–Lieb matching-polynomial root bound**
[Heilmann and Lieb, Theorem 4.3][HeilmannLieb1972]: for every `2 ≤ d`, every finite simple graph
`G` of maximum degree at most `d`, and every `x ≥ 2 √(d - 1)`, `(matchingPoly G).eval x > 0`. -/
public theorem matchingPoly_pos_of_two_mul_sqrt_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d) {x : ℝ} (hx : 2 * Real.sqrt ((d : ℝ) - 1) ≤ x) :
    0 < (matchingPoly G).eval x :=
  (heilmannLieb_ind hd2 hx (Fintype.card V) G rfl hdeg).1

/-- **Heilmann–Lieb matching-polynomial root bound**
[Heilmann and Lieb, Theorem 4.3][HeilmannLieb1972]: for every `2 ≤ d`, every finite simple graph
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
[Marcus, Spielman, and Srivastava, Theorem 5.3][MarcusSpielmanSrivastava2015]:
every `d`-regular simple graph (`2 ≤ d`) admits an edge signing `s : Sym2 V → Bool` such that
every real root of `(signedAdjMatrix G s).charpoly` is at most `2 √(d - 1)`. -/
public theorem exists_signing_charpoly_roots_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d)
    (hd : G.IsRegularOfDegree d) :
    ∃ s : Sym2 V → Bool,
      ∀ r ∈ (signedAdjMatrix G s).charpoly.roots, r ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
  classical
  let E := {e : Sym2 V // e ∈ G.edgeFinset}
  let m := Fintype.card E
  let eEquiv : Fin m ≃ E := (Fintype.equivFin E).symm
  let extSign : (E → Bool) → Sym2 V → Bool := fun s e =>
    if h : e ∈ G.edgeFinset then s ⟨e, h⟩ else false
  let W : (E → ℝ) → Polynomial ℝ := fun t =>
    ∑ s : E → Bool,
      Polynomial.C (∏ e : E, if s e then t e else 1 - t e) *
        (signedAdjMatrix G (extSign s)).charpoly
  let B : ℝ := 2 * Real.sqrt ((d : ℝ) - 1)
  -- Walk `k = 0, 1, ..., m`, fixing the first `k` edges to `{0, 1}` while keeping the rest at `1/2`
  have hwalk : ∀ k : ℕ, k ≤ m →
      ∃ p : Fin k → Bool,
        let t : E → ℝ := fun e =>
          if h : (eEquiv.symm e).val < k then
            if p ⟨(eEquiv.symm e).val, h⟩ then 1 else 0
          else 1 / 2
        ∀ r ∈ (W t).roots, r ≤ B := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, ?_⟩
      simp only [Nat.not_lt_zero, ↓reduceDIte]
      have hW_half : W (fun _ => (1 / 2 : ℝ)) = matchingPoly G := by
        have hprod : ∀ s : E → Bool,
            (∏ e : E, if s e then (1 / 2 : ℝ) else 1 - 1 / 2) =
              (1 / 2 : ℝ) ^ G.edgeFinset.card := by
          intro s
          have hterm : ∀ e : E, (if s e then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := fun e => by
            cases s e <;> norm_num
          simp_rw [hterm]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        simp only [W, hprod, ← Finset.mul_sum]
        exact expected_charpoly_signedAdj_eq_matchingPoly G
      rw [hW_half]
      exact matchingPoly_roots_le G hd2 (fun v => (hd v).le)
    | succ j ih =>
      intro hj
      obtain ⟨p, hp⟩ := ih (Nat.le_of_lt hj)
      let ej : E := eEquiv ⟨j, hj⟩
      let mkT : Bool → E → ℝ := fun b e =>
        if h : (eEquiv.symm e).val < j + 1 then
          if Fin.snoc (α := fun _ => Bool) p b ⟨(eEquiv.symm e).val, h⟩ then 1 else 0
        else 1 / 2
      let mkTτ : ℝ → E → ℝ := fun τ e =>
        if e = ej then τ
        else if h : (eEquiv.symm e).val < j then
          if p ⟨(eEquiv.symm e).val, h⟩ then 1 else 0
        else 1 / 2
      have hmkT_eq : ∀ b : Bool, mkT b = mkTτ (if b then 1 else 0) := by
        intro b; ext e
        simp only [mkT, mkTτ]
        by_cases he : e = ej
        · subst he
          have hlt1 : (eEquiv.symm ej).val < j + 1 := by simp [ej]
          simp only [hlt1, ↓reduceDIte, ↓reduceIte]
          have hlast : (⟨(eEquiv.symm ej).val, hlt1⟩ : Fin (j + 1)) = Fin.last j := by
            ext; simp [ej]
          rw [hlast, Fin.snoc_last]
        · rw [ite_eq_right_iff.mpr fun h => (he h).elim]
          by_cases hlt : (eEquiv.symm e).val < j
          · have hlt1 : (eEquiv.symm e).val < j + 1 := Nat.lt_succ_of_lt hlt
            simp only [hlt, hlt1, ↓reduceDIte]
            have hcast : (⟨(eEquiv.symm e).val, hlt1⟩ : Fin (j + 1)) =
                Fin.castSucc ⟨(eEquiv.symm e).val, hlt⟩ := rfl
            rw [hcast, Fin.snoc_castSucc]
          · have hlt1 : ¬((eEquiv.symm e).val < j + 1) :=
              not_lt_succ_of_not_lt_of_ne eEquiv hj hlt he
            simp [hlt, hlt1]
      have hW_convex : ∀ τ : ℝ,
          W (mkTτ τ) = Polynomial.C (1 - τ) * W (mkT false) + Polynomial.C τ * W (mkT true) := by
        intro τ
        rw [hmkT_eq false, hmkT_eq true]
        simp only [W, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← mul_assoc, ← mul_assoc, ← add_mul, ← map_mul, ← map_mul, ← map_add]
        congr 2
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ej),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ej),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ej)]
        have hrest : ∀ (r : ℝ) (e : E), e ∈ Finset.univ.erase ej →
            (if s e then mkTτ r e else 1 - mkTτ r e) =
              (if s e then mkTτ τ e else 1 - mkTτ τ e) := by
          intro r e he
          have hne : e ≠ ej := (Finset.mem_erase.mp he).1
          simp [mkTτ, hne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Finset.prod_congr rfl (hrest 0), Finset.prod_congr rfl (hrest 1)]
        simp only [mkTτ, ↓reduceIte]
        cases s ej <;> simp
      have hmkTτ_bounds : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
          (∀ e, 0 ≤ mkTτ τ e) ∧ (∀ e, mkTτ τ e ≤ 1) := by
        intro τ hτ0 hτ1
        refine ⟨fun e => ?_, fun e => ?_⟩
        · simp only [mkTτ]
          split_ifs <;> linarith
        · simp only [mkTτ]
          split_ifs <;> linarith
      obtain ⟨hm₀, hd₀, _⟩ := weighted_signedAdj_charpoly_roots_card G (mkT false)
        (by rw [hmkT_eq false]; exact (hmkTτ_bounds 0 le_rfl zero_le_one).1)
        (by rw [hmkT_eq false]; exact (hmkTτ_bounds 0 le_rfl zero_le_one).2)
      obtain ⟨hm₁, hd₁, _⟩ := weighted_signedAdj_charpoly_roots_card G (mkT true)
        (by rw [hmkT_eq true]; exact (hmkTτ_bounds 1 zero_le_one le_rfl).1)
        (by rw [hmkT_eq true]; exact (hmkTτ_bounds 1 zero_le_one le_rfl).2)
      have hsplit : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
          (Polynomial.C (1 - τ) * W (mkT false) + Polynomial.C τ * W (mkT true)).roots.card =
            Fintype.card V := by
        intro τ hτ0 hτ1
        rw [← hW_convex τ]
        exact (weighted_signedAdj_charpoly_roots_card G (mkTτ τ)
          (hmkTτ_bounds τ hτ0 hτ1).1 (hmkTτ_bounds τ hτ0 hτ1).2).2.2
      have hhalf_eq : mkTτ (1 / 2) = fun e =>
          if h : (eEquiv.symm e).val < j then
            if p ⟨(eEquiv.symm e).val, h⟩ then 1 else 0
          else 1 / 2 := by
        ext e
        simp only [mkTτ]
        by_cases he : e = ej
        · subst he
          have hnot : ¬((eEquiv.symm ej).val < j) := by simp [ej]
          simp [hnot]
        · simp [he]
      have hB_half : ∀ r ∈ (Polynomial.C (1 - (1 / 2 : ℝ)) * W (mkT false) +
          Polynomial.C (1 / 2 : ℝ) * W (mkT true)).roots, r ≤ B := by
        rw [← hW_convex (1 / 2), hhalf_eq]
        exact hp
      rcases exists_roots_le_of_convex_splits hm₀ hm₁ hd₀ hd₁ hsplit
          (t₀ := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hB_half with h0 | h1
      · exact ⟨Fin.snoc p false, h0⟩
      · exact ⟨Fin.snoc p true, h1⟩
  obtain ⟨p, hp⟩ := hwalk m le_rfl
  let s₀ : E → Bool := fun e => p (eEquiv.symm e)
  refine ⟨extSign s₀, ?_⟩
  have ht_det : (fun e : E => if h : (eEquiv.symm e).val < m then
      if p ⟨(eEquiv.symm e).val, h⟩ then (1 : ℝ) else 0 else 1 / 2) =
      fun e => if s₀ e then 1 else 0 := by
    ext e
    simp only [(eEquiv.symm e).isLt, ↓reduceDIte, s₀]
  have hW_det : W (fun e => if s₀ e then (1 : ℝ) else 0) =
      (signedAdjMatrix G (extSign s₀)).charpoly := by
    simp only [W]
    rw [Finset.sum_eq_single s₀]
    · have hprod1 : (∏ e : E, if s₀ e then (if s₀ e then (1 : ℝ) else 0)
          else 1 - if s₀ e then 1 else 0) = 1 := by
        refine Finset.prod_eq_one fun e _ => ?_
        cases s₀ e <;> norm_num
      rw [hprod1, map_one, one_mul]
    · intro s _ hne
      have hex : ∃ e : E, s e ≠ s₀ e := Function.ne_iff.mp hne
      obtain ⟨e, he⟩ := hex
      have hprod0 : (∏ e' : E, if s e' then (if s₀ e' then (1 : ℝ) else 0)
          else 1 - if s₀ e' then 1 else 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
        cases h1 : s e <;> cases h2 : s₀ e <;> simp_all
      rw [hprod0, map_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  dsimp only at hp
  rw [ht_det, hW_det] at hp
  exact hp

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
[Marcus, Spielman, and Srivastava, Section 3 and Theorem 5.3][MarcusSpielmanSrivastava2015]:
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
  have hv₀_out : v₀ ∉ C := fun h => hnot (Finset.mem_filter.mp h).2
  have hC_pos : 0 < C.card := Finset.card_pos.mpr ⟨u₀, hu₀_in⟩
  have hCc_pos : 0 < Cᶜ.card := Finset.card_pos.mpr ⟨v₀, Finset.mem_compl.mpr hv₀_out⟩
  have hclosed : ∀ u v : V, G.Adj u v → (u ∈ C ↔ v ∈ C) := by
    intro u v huv
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.trans huv.reachable, fun h => h.trans ((G.adj_comm _ _).mp huv).reachable⟩
  -- Double-count edges inside any component-closed `S` to prove `|S_true| = |S_false|`
  have hbal : ∀ S : Finset V, (∀ u v, G.Adj u v → (u ∈ S ↔ v ∈ S)) →
      ∑ v ∈ S, (if c v then (1 : ℝ) else -1) = 0 := by
    intro S hS
    let ST := S.filter fun v => c v = true
    let SF := S.filter fun v => c v = false
    have hcount : d * ST.card = d * SF.card := by
      have hside : ∀ b : Bool,
          d * (S.filter fun v => c v = b).card =
            ∑ u ∈ S.filter (fun v => c v = b),
              ∑ v ∈ S.filter (fun v => c v = !b), if G.Adj u v then 1 else 0 := by
        intro b
        rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun u hu => ?_
        have huS : u ∈ S := (Finset.mem_filter.mp hu).1
        have hub : c u = b := (Finset.mem_filter.mp hu).2
        rw [← hreg u, ← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole]
        congr 1; ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
        constructor
        · intro huv
          have hvS : v ∈ S := (hS u v huv).mp huS
          have hcv : c v = !b := by
            have hne := c.valid huv
            rw [hub] at hne
            cases b <;> cases h : c v <;> simp_all
          exact ⟨⟨hvS, hcv⟩, huv⟩
        · exact fun h => h.2
      have h1 := hside true
      have h2 := hside false
      simp only [Bool.not_true, Bool.not_false] at h1 h2
      rw [h1, h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      simp [G.adj_comm]
    have hcard_eq : ST.card = SF.card := Nat.eq_of_mul_eq_mul_left (by omega) hcount
    have hpartS : S = ST ∪ SF := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, ST, SF]
      cases c v <;> simp
    have hdisjS : Disjoint ST SF := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
    rw [hpartS, Finset.sum_union hdisjS]
    have hT : ∑ v ∈ ST, (if c v then (1 : ℝ) else -1) = (ST.card : ℝ) := by
      have : ∀ v ∈ ST, (if c v then (1 : ℝ) else -1) = 1 := fun v hv => by
        simp [(Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hF : ∑ v ∈ SF, (if c v then (1 : ℝ) else -1) = -(SF.card : ℝ) := by
      have : ∀ v ∈ SF, (if c v then (1 : ℝ) else -1) = -1 := fun v hv => by
        simp [(Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hT, hF, hcard_eq, add_neg_cancel]
  let f : V → ℝ := fun v => if v ∈ C then (Cᶜ.card : ℝ) else -(C.card : ℝ)
  have hf1 : ∑ v : V, f v = 0 := by
    rw [← Finset.sum_add_sum_compl C f]
    have h1 : ∑ v ∈ C, f v = (C.card : ℝ) * (Cᶜ.card : ℝ) := by
      have : ∀ v ∈ C, f v = (Cᶜ.card : ℝ) := fun v hv =>
        ite_eq_left_iff.mpr fun h => (h hv).elim
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ v ∈ Cᶜ, f v = -((Cᶜ.card : ℝ) * (C.card : ℝ)) := by
      have : ∀ v ∈ Cᶜ, f v = -(C.card : ℝ) := fun v hv =>
        ite_eq_right_iff.mpr fun h => (Finset.mem_compl.mp hv h).elim
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h1, h2]; ring
  have hf2 : ∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0 := by
    rw [← Finset.sum_add_sum_compl C]
    have h1 : ∑ v ∈ C, (if c v then (1 : ℝ) else -1) * f v =
        (Cᶜ.card : ℝ) * ∑ v ∈ C, (if c v then (1 : ℝ) else -1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp [f, hv, mul_comm]
    have h2 : ∑ v ∈ Cᶜ, (if c v then (1 : ℝ) else -1) * f v =
        -(C.card : ℝ) * ∑ v ∈ Cᶜ, (if c v then (1 : ℝ) else -1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp [f, Finset.mem_compl.mp hv, mul_comm]
    have hclosed_c : ∀ u v : V, G.Adj u v → (u ∈ Cᶜ ↔ v ∈ Cᶜ) := fun u v huv => by
      simp [Finset.mem_compl, hclosed u v huv]
    rw [h1, h2, hbal C hclosed, hbal Cᶜ hclosed_c, mul_zero, mul_zero, add_zero]
  have heig : G.adjMatrix ℝ *ᵥ f = (d : ℝ) • f := by
    ext u
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ v : V, (if G.Adj u v then (1 : ℝ) else 0) * f v =
        if G.Adj u v then f u else 0 := by
      intro v
      by_cases huv : G.Adj u v
      · have hfeq : f v = f u := by
          simp only [f, hclosed u v huv]
        simp [huv, hfeq]
      · simp [huv]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_u : (Finset.univ.filter fun v => G.Adj u v).card = d := by
      rw [← hreg u, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
    rw [hcard_u]
  have hnorm_pos : 0 < f ⬝ᵥ f := by
    have hterm : ∀ v : V, 0 ≤ f v * f v := fun v => mul_self_nonneg _
    have hu_pos : 0 < f u₀ * f u₀ := by
      have : f u₀ = (Cᶜ.card : ℝ) := ite_eq_left_iff.mpr fun h => (h hu₀_in).elim
      rw [this]; positivity
    exact Finset.sum_pos' (fun v _ => hterm v) ⟨u₀, Finset.mem_univ _, hu_pos⟩
  have hbound := hquad f hf1 hf2
  rw [heig, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d),
    abs_of_pos hnorm_pos] at hbound
  have hd_le : (d : ℝ) ≤ 2 * Real.sqrt ((d : ℝ) - 1) := le_of_mul_le_mul_right hbound hnorm_pos
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hsq : (d : ℝ) ^ 2 ≤ (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 := by
    nlinarith [Real.sqrt_nonneg ((d : ℝ) - 1)]
  rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
  nlinarith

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

/-- **Marcus–Spielman–Srivastava Theorem 1.1**
[Marcus, Spielman, and Srivastava, Theorem 1.1][MarcusSpielmanSrivastava2015]:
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

