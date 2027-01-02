/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.BipartiteRotation
public import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.SecondEigenvalue
import CslibFrontier.Foundations.Combinatorics.Expander.BipartiteCorrelation
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Bipartite regular simple graphs as bipartite rotation maps

Results on regular bipartite multigraphs are stated for `Cslib.BipartiteRotationMap`. This module
transfers them to simple graphs: every `n`-regular simple graph on `L ⊕ R` whose edges all join
`L` to `R` comes from a bipartite rotation map with labels `Fin n`, and for such a graph the second
adjacency eigenvalue divided by `n` is the nontrivial singular value of the rotation map.

## Main results

* `Cslib.BipartiteRotationMap.secondEigenvalue_toRotationMap`: the second eigenvalue of the walk
  on a regular bipartite multigraph is its nontrivial singular value.
* `Cslib.BipartiteRotationMap.secondEigenvalueRatio_eq`: the same for the ratio `λ₂ / n` of
  [Roth2006], §13.2.
* `Cslib.BipartiteRotationMap.exists_isSimple_toSimpleGraph_eq`: every regular bipartite simple
  graph has a bipartite rotation map.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
-/

public section

open Finset Cslib.ForMathlib.SimpleGraph
open scoped BigOperators

namespace Cslib.BipartiteRotationMap

variable {L R D : Type*}

section Spectral

variable [Fintype L] [Fintype R] [Fintype D] [Nonempty D]

omit [Fintype D] in
private theorem expect_sum_type [Finite D] (B : BipartiteRotationMap L R D) (h : L ⊕ R → ℝ) :
    𝔼 x, h x = ((𝔼 u, h (.inl u)) + 𝔼 v, h (.inr v)) / 2 := by
  have hc := B.card_left_eq_card_right
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_sum_type, Fintype.card_sum, ← hc,
    Nat.cast_add]
  rcases eq_or_ne (Fintype.card L : ℝ) 0 with h0 | h0
  · simp [h0]
  · field_simp
    ring

/-- The second eigenvalue of the walk on a regular bipartite multigraph with more than one vertex on
each side is its nontrivial singular value. -/
theorem secondEigenvalue_toRotationMap [Nontrivial L] (B : BipartiteRotationMap L R D) :
    B.toRotationMap.secondEigenvalue = B.nontrivialSingularValue := by
  have hform (f : L → ℝ) (g : R → ℝ) :
      𝔼 x, Sum.elim f g x * B.toRotationMap.walk (Sum.elim f g) x =
        𝔼 u, f u * B.walkLeft g u := by
    rw [toRotationMap_walk_sumElim, expect_sum_type B]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [B.expect_mul_walkLeft, expect_congr rfl fun v _ => mul_comm (g v) _, add_self_div_two]
  have hsq (f : L → ℝ) (g : R → ℝ) :
      𝔼 x, Sum.elim f g x ^ 2 = ((𝔼 u, f u ^ 2) + 𝔼 v, g v ^ 2) / 2 := by
    rw [expect_sum_type B]
    simp only [Sum.elim_inl, Sum.elim_inr]
  have hmean (f : L → ℝ) (g : R → ℝ) :
      𝔼 x, Sum.elim f g x = ((𝔼 u, f u) + 𝔼 v, g v) / 2 := by
    rw [expect_sum_type B]
    simp only [Sum.elim_inl, Sum.elim_inr]
  have hσ := B.nontrivialSingularValue_nonneg
  refine le_antisymm ((RotationMap.secondEigenvalue_le_iff _).2 fun h hh => ?_) ?_
  · obtain ⟨f, g, rfl⟩ : ∃ f g, h = Sum.elim f g :=
      ⟨h ∘ .inl, h ∘ .inr, (Sum.elim_comp_inl_inr h).symm⟩
    rw [hform, hsq]
    rw [hmean] at hh
    have hc := (abs_le.1 (B.abs_expect_mul_walkLeft_sub_le f g)).2
    have hf : (𝔼 u, f u) ^ 2 ≤ 𝔼 u, f u ^ 2 := sq_expect_le_expect_sq _ _
    have hg : (𝔼 v, g v) ^ 2 ≤ 𝔼 v, g v ^ 2 := sq_expect_le_expect_sq _ _
    have hgf : 𝔼 v, g v = -𝔼 u, f u := by linarith
    rw [hgf] at hc hg
    have hamgm : √((𝔼 u, f u ^ 2 - (𝔼 u, f u) ^ 2) * (𝔼 v, g v ^ 2 - (-𝔼 u, f u) ^ 2)) ≤
        ((𝔼 u, f u ^ 2) + 𝔼 v, g v ^ 2) / 2 := by
      refine Real.sqrt_le_iff.2 ⟨by nlinarith [sq_nonneg (𝔼 u, f u)], ?_⟩
      nlinarith [sq_nonneg ((𝔼 u, f u ^ 2) - 𝔼 v, g v ^ 2), sq_nonneg (𝔼 u, f u),
        mul_nonneg (sub_nonneg.2 hf) (sub_nonneg.2 hg)]
    have := mul_le_mul_of_nonneg_left hamgm hσ
    nlinarith [sq_nonneg (𝔼 u, f u)]
  · have key (f : L → ℝ) (g : R → ℝ) (hf : 𝔼 u, f u = 0) (hg : 𝔼 v, g v = 0) :
        𝔼 u, f u * B.walkLeft g u ≤
          B.toRotationMap.secondEigenvalue * (((𝔼 u, f u ^ 2) + 𝔼 v, g v ^ 2) / 2) := by
      rw [← hform, ← hsq]
      exact (RotationMap.secondEigenvalue_le_iff _).1 le_rfl _ (by rw [hmean, hf, hg]; norm_num)
    have hγ : 0 ≤ B.toRotationMap.secondEigenvalue := by
      classical
      obtain ⟨a, b, hab⟩ := exists_pair_ne L
      let f : L → ℝ := Pi.single a 1 - Pi.single b 1
      have hf : 𝔼 u, f u = 0 := by
        simp [f, Fintype.expect_eq_sum_div_card, sum_sub_distrib]
      have hpos : 0 < 𝔼 u, f u ^ 2 := Fintype.expect_sq_pos
        (Function.ne_iff.2 ⟨a, by simp [f, hab]⟩)
      have h := key f 0 hf (by simp)
      simp only [map_zero, Pi.zero_apply, mul_zero, expect_const_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero] at h
      by_contra! hneg
      nlinarith
    refine (nontrivialSingularValue_le_iff hγ).2 fun g hg => ?_
    have hmz := B.expect_walkLeft_eq_zero hg
    have h (s : ℝ) := key (s • B.walkLeft g) g (by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_expect, hmz, mul_zero]) hg
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_expect, mul_assoc, ← sq] at h
    rcases hγ.eq_or_lt with h0 | h0
    · have := h 1
      rw [← h0] at this ⊢
      linarith
    · have := h (B.toRotationMap.secondEigenvalue)⁻¹
      field_simp at this
      linarith

/-- For a regular bipartite simple graph with more than one vertex on each side, the second largest
adjacency eigenvalue divided by the degree is the nontrivial singular value of the bipartite
rotation map. -/
theorem secondEigenvalueRatio_eq [Nontrivial L] [DecidableEq (L ⊕ R)]
    {B : BipartiteRotationMap L R D}
    [DecidableRel B.toRotationMap.toSimpleGraph.Adj] (hB : B.toRotationMap.IsSimple) :
    secondEigenvalueRatio B.toRotationMap.toSimpleGraph (Fintype.card D) =
      B.nontrivialSingularValue := by
  rw [← B.secondEigenvalue_toRotationMap,
    ← Cslib.ForMathlib.SimpleGraph.secondEigenvalueRatio_eq hB]

end Spectral

/-- Every `n`-regular simple graph on `L ⊕ R` whose edges all join `L` to `R` is the simple graph of
a bipartite rotation map with labels `Fin n`. -/
theorem exists_isSimple_toSimpleGraph_eq {H : SimpleGraph (L ⊕ R)} [H.LocallyFinite] {n : ℕ}
    (hH : H.IsRegularOfDegree n) (hL : ∀ u u', ¬H.Adj (.inl u) (.inl u'))
    (hR : ∀ v v', ¬H.Adj (.inr v) (.inr v')) :
    ∃ B : BipartiteRotationMap L R (Fin n),
      B.toRotationMap.IsSimple ∧ B.toRotationMap.toSimpleGraph = H := by
  obtain ⟨G, hG, rfl⟩ := RotationMap.exists_isSimple_toSimpleGraph_eq hH
  have hadj (x : L ⊕ R) (i : Fin n) : G.toSimpleGraph.Adj x (G.rot (x, i)).1 :=
    hG.toSimpleGraph_adj_iff.2 ⟨i, rfl⟩
  have hl (p : L × Fin n) : ∃ q : R × Fin n, G.rot (.inl p.1, p.2) = (.inr q.1, q.2) := by
    have h := hadj (.inl p.1) p.2
    rcases hx : G.rot (.inl p.1, p.2) with ⟨u | v, j⟩
    · rw [hx] at h; exact absurd h (hL _ _)
    · exact ⟨(v, j), rfl⟩
  have hr (q : R × Fin n) : ∃ p : L × Fin n, G.rot (.inr q.1, q.2) = (.inl p.1, p.2) := by
    have h := hadj (.inr q.1) q.2
    rcases hx : G.rot (.inr q.1, q.2) with ⟨u | v, j⟩
    · exact ⟨(u, j), rfl⟩
    · rw [hx] at h; exact absurd h (hR _ _)
  choose e he using hl
  choose e' he' using hr
  have hinv (x) : G.rot (G.rot x) = x := G.rot_involutive x
  let B : BipartiteRotationMap L R (Fin n) := ⟨⟨e, e', fun p => by
    have h := he' (e p)
    rw [← he, hinv] at h
    simpa [Prod.ext_iff, eq_comm] using h, fun q => by
    have h := he (e' q)
    rw [← he', hinv] at h
    simpa [Prod.ext_iff, eq_comm] using h⟩⟩
  have hB : B.toRotationMap = G := RotationMap.ext (by
    funext ⟨x, i⟩
    rcases x with u | v
    · exact (he (u, i)).symm
    · exact (he' (v, i)).symm)
  exact ⟨B, by rw [hB]; exact hG, by rw [hB]⟩

end Cslib.BipartiteRotationMap
