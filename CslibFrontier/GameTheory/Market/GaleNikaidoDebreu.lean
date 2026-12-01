/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Market.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
import CslibFrontier.Foundations.Analysis.Berge
import CslibFrontier.Foundations.Analysis.Brouwer.Simplex
import CslibFrontier.Foundations.Analysis.Kakutani
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Dynamics.FixedPoints.Defs
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Lattice

/-!
# The Gale–Nikaido–Debreu lemma

This module defines the shared unit price simplex `priceSimplex G` and proves **intermediate Lean
variants of the Gale–Nikaido–Debreu (GND) lemma** for #8636 (historically credited to [Gale1955],
[Nikaido1956], and [Debreu1956]; primary-source theorem locators and hypothesis mappings remain open
in #8636). For a finite nonempty type of goods `G`, `priceSimplex G = {p : G → ℝ | (∀ g, 0 ≤ p g) ∧
∑ g, p g = 1}` equals the coordinate-weight range of Mathlib's `Convexity.StdSimplex ℝ G`
(`priceSimplex_eq_range_stdSimplex`).

## Main definitions

* `Cslib.GameTheory.Market.priceSimplex`: standard unit price simplex on a finite type `G`.

## Main results

* `Cslib.GameTheory.Market.isCompact_priceSimplex`: compactness (hence closedness) of
  `priceSimplex G`, derived from `Convexity.StdSimplex ℝ G`.
* `Cslib.GameTheory.Market.exists_excessDemand_le_zero_of_continuousOn`: single-valued Lean GND
  variant for `ContinuousOn z (priceSimplex G)` satisfying `expenditure p (z p) ≤ 0`, proved via
  `Cslib.Brouwer.exists_isFixedPt_simplex`.
* `Cslib.GameTheory.Market.exists_excessDemand_le_zero_of_upperHemicontinuousOn`: set-valued Lean
  GND variant for an `UpperHemicontinuousOn` correspondence `Z` on `priceSimplex G` with nonempty,
  compact, convex values satisfying `expenditure p z ≤ 0`, proved via
  `Cslib.Berge.isClosed_graph_of_upperHemicontinuousOn` and
  `Cslib.Kakutani.exists_mem_of_isClosed_graph`.

## References

* [D. Gale, *The Law of Supply and Demand*][Gale1955] (primary source mapping open in #8636)
* [H. Nikaido, *On the Classical Multilateral Exchange Problem*][Nikaido1956]
  (primary source mapping open in #8636)
* [G. Debreu, *Market Equilibrium*][Debreu1956] (primary source mapping open in #8636)
-/

public section

namespace Cslib.GameTheory.Market

open Finset Set Function Filter Topology

section PriceSimplex

/-- The standard unit price simplex `{p : G → ℝ | (∀ g, 0 ≤ p g) ∧ ∑ g, p g = 1}`, matching
`Cslib.Brouwer.exists_isFixedPt_simplex` and equal to the weight range of Mathlib's
`Convexity.StdSimplex ℝ G` (`priceSimplex_eq_range_stdSimplex`). -/
@[expose] def priceSimplex (G : Type*) [Fintype G] : Set (G → ℝ) :=
  {p | (∀ g, 0 ≤ p g) ∧ ∑ g, p g = 1}

/-- `priceSimplex G` coincides with the coordinate-weight image of Mathlib's
`Convexity.StdSimplex ℝ G`. -/
theorem priceSimplex_eq_range_stdSimplex (G : Type*) [Fintype G] :
    priceSimplex G = Set.range (fun t : Convexity.StdSimplex ℝ G => (t.weights : G → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  ext p
  simp [priceSimplex]

/-- `priceSimplex G` is compact (and hence closed via `IsCompact.isClosed`), inherited from
Mathlib's `Convexity.StdSimplex.compactSpace`. -/
theorem isCompact_priceSimplex (G : Type*) [Fintype G] : IsCompact (priceSimplex G) := by
  rw [priceSimplex_eq_range_stdSimplex]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ G).continuous

private lemma nonempty_priceSimplex {G : Type*} [Fintype G] [Nonempty G] :
    (priceSimplex G).Nonempty :=
  let s : Convexity.StdSimplex ℝ G := .single (Classical.arbitrary G)
  ⟨s.weights, s.weights_nonneg, s.total_of_fintype⟩

private lemma convex_priceSimplex {G : Type*} [Fintype G] :
    Convex ℝ (priceSimplex G) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun g => add_nonneg (mul_nonneg ha (hp.1 g)) (mul_nonneg hb (hq.1 g)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hq.2, mul_one]
  exact hab

end PriceSimplex

section SingleValuedGND

variable {G : Type*} [Fintype G]

/-- The Gale–Nikaido–Debreu price-raising map sending `p` to
`fun g => (p g + max 0 (z p g)) / (1 + ∑ k, max 0 (z p k))`. -/
private noncomputable def priceRaisingMap (z : (G → ℝ) → (G → ℝ)) (p : G → ℝ) : G → ℝ :=
  fun g => (p g + max 0 (z p g)) / (1 + ∑ k, max 0 (z p k))

private lemma priceRaisingMap_mem_priceSimplex (z : (G → ℝ) → (G → ℝ))
    {p : G → ℝ} (hp : p ∈ priceSimplex G) :
    priceRaisingMap z p ∈ priceSimplex G := by
  have hS_nn : 0 ≤ ∑ k, max 0 (z p k) := Finset.sum_nonneg fun _ _ => le_max_left 0 _
  have hden_pos : 0 < 1 + ∑ k, max 0 (z p k) := by linarith
  refine ⟨fun g => div_nonneg (add_nonneg (hp.1 g) (le_max_left 0 _)) hden_pos.le, ?_⟩
  simp only [priceRaisingMap, ← Finset.sum_div, Finset.sum_add_distrib, hp.2]
  exact div_self hden_pos.ne'

private lemma continuousOn_priceRaisingMap {z : (G → ℝ) → (G → ℝ)}
    (hz : ContinuousOn z (priceSimplex G)) :
    ContinuousOn (priceRaisingMap z) (priceSimplex G) := by
  have hden_pos : ∀ p ∈ priceSimplex G, 1 + ∑ k, max 0 (z p k) ≠ 0 := fun p _ => by
    have : 0 ≤ ∑ k, max 0 (z p k) := Finset.sum_nonneg fun _ _ => le_max_left 0 _
    linarith
  have hterm : ∀ g, ContinuousOn (fun p => max 0 (z p g)) (priceSimplex G) := fun g =>
    (continuous_const.max continuous_id).continuousOn.comp
      ((continuous_apply g).comp_continuousOn hz) (fun _ _ => mem_univ _)
  have hsum : ContinuousOn (fun p => ∑ k, max 0 (z p k)) (priceSimplex G) :=
    continuousOn_finsetSum Finset.univ fun k _ => hterm k
  have hden : ContinuousOn (fun p => 1 + ∑ k, max 0 (z p k)) (priceSimplex G) :=
    continuousOn_const.add hsum
  refine continuousOn_pi.mpr fun g => ?_
  exact ((continuous_apply g).continuousOn.add (hterm g)).div hden hden_pos

private lemma isFixedPt_priceRaisingMap_iff {z : (G → ℝ) → (G → ℝ)} {p : G → ℝ}
    (hwalras : expenditure p (z p) ≤ 0) :
    IsFixedPt (priceRaisingMap z) p ↔ ∀ g, z p g ≤ 0 := by
  constructor
  · intro hfix
    set S : ℝ := ∑ k, max 0 (z p k)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => le_max_left 0 _
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · intro g
      have hg0 : max 0 (z p g) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => le_max_left 0 (z p k)).mp
          hS0.symm g (Finset.mem_univ g)
      exact max_eq_left_iff.mp hg0
    · have hden_pos : 0 < 1 + S := by linarith
      have hcoord : ∀ g, p g * S = max 0 (z p g) := by
        intro g
        have hg := congrFun hfix g
        dsimp [priceRaisingMap] at hg
        change (p g + max 0 (z p g)) / (1 + S) = p g at hg
        have hmul := (div_eq_iff hden_pos.ne').mp hg
        linarith
      have hagree : ∀ g, p g * max 0 (z p g) = p g * z p g := by
        intro g
        rcases le_or_gt (z p g) 0 with hle | hgt
        · have hmax0 : max 0 (z p g) = 0 := max_eq_left hle
          have hpg0 : p g = 0 :=
            (mul_eq_zero.mp (by rw [hcoord g, hmax0])).resolve_right hS_pos.ne'
          simp [hmax0, hpg0]
        · rw [max_eq_right hgt.le]
      have hsq_sum : ∑ g, (max 0 (z p g)) ^ 2 = S * expenditure p (z p) := by
        calc
          ∑ g, (max 0 (z p g)) ^ 2
              = ∑ g, (p g * S) * max 0 (z p g) := by
                  refine Finset.sum_congr rfl fun g _ => ?_
                  rw [hcoord g, sq]
          _ = S * ∑ g, p g * max 0 (z p g) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun g _ => by ring
          _ = S * expenditure p (z p) := by
                  rw [expenditure_eq_sum]
                  exact congrArg (S * ·) (Finset.sum_congr rfl fun g _ => hagree g)
      have hsq_nonpos : ∑ g, (max 0 (z p g)) ^ 2 ≤ 0 := by
        rw [hsq_sum]
        exact mul_nonpos_of_nonneg_of_nonpos hS_pos.le hwalras
      have hsq_zero : ∀ g, (max 0 (z p g)) ^ 2 = 0 := fun g =>
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (max 0 (z p k))).mp
          (le_antisymm hsq_nonpos (Finset.sum_nonneg fun k _ => sq_nonneg _)) g (Finset.mem_univ g)
      intro g
      exact max_eq_left_iff.mp (sq_eq_zero_iff.mp (hsq_zero g))
  · intro hle
    ext g
    have hmax : ∀ k, max 0 (z p k) = 0 := fun k => max_eq_left (hle k)
    simp [priceRaisingMap, hmax]

/-- **Single-valued Lean Gale–Nikaido–Debreu variant** (intermediate result for #8636,
historically credited to [Gale1955], [Nikaido1956], and [Debreu1956]; primary-source theorem
mapping open in #8636): any excess demand function continuous on `priceSimplex G` satisfying weak
Walras's law `expenditure p (z p) ≤ 0` admits a price `p ∈ priceSimplex G` with `∀ g, z p g ≤ 0`.
-/
theorem exists_excessDemand_le_zero_of_continuousOn [Nonempty G]
    {z : (G → ℝ) → (G → ℝ)} (hz_cont : ContinuousOn z (priceSimplex G))
    (hwalras : ∀ p ∈ priceSimplex G, expenditure p (z p) ≤ 0) :
    ∃ p ∈ priceSimplex G, ∀ g, z p g ≤ 0 := by
  obtain ⟨p, hp, hfix⟩ := Cslib.Brouwer.exists_isFixedPt_simplex
    (fun _ h => priceRaisingMap_mem_priceSimplex z h) (continuousOn_priceRaisingMap hz_cont)
  exact ⟨p, hp, (isFixedPt_priceRaisingMap_iff (hwalras p hp)).mp hfix⟩

end SingleValuedGND

section SetValuedGND

/-- **Set-valued Lean Gale–Nikaido–Debreu variant** (intermediate result for #8636, historically
credited to [Gale1955], [Nikaido1956], and [Debreu1956]; primary-source theorem mapping open in
#8636): an upper hemicontinuous correspondence `Z` on `priceSimplex G` with nonempty, compact,
convex values satisfying weak Walras's law `expenditure p z ≤ 0` admits `p ∈ priceSimplex G` and
`z ∈ Z p` with `∀ g, z g ≤ 0`. -/
theorem exists_excessDemand_le_zero_of_upperHemicontinuousOn {G : Type*} [Fintype G] [Nonempty G]
    {Z : (G → ℝ) → Set (G → ℝ)}
    (hZ_ne : ∀ p ∈ priceSimplex G, (Z p).Nonempty)
    (hZ_comp : ∀ p ∈ priceSimplex G, IsCompact (Z p))
    (hZ_conv : ∀ p ∈ priceSimplex G, Convex ℝ (Z p))
    (hZ_uhc : UpperHemicontinuousOn Z (priceSimplex G))
    (hwalras : ∀ p ∈ priceSimplex G, ∀ z ∈ Z p, expenditure p z ≤ 0) :
    ∃ p ∈ priceSimplex G, ∃ z ∈ Z p, ∀ g, z g ≤ 0 := by
  -- Step 1: Bound the union `⋃ p ∈ priceSimplex G, Z p` inside a box `K = [-R, R]^G`.
  have hloc_bdd : ∀ p₀ : priceSimplex G, ∃ r > 0, ∃ M ≥ (0 : ℝ),
      ∀ p ∈ Metric.ball (p₀ : G → ℝ) r ∩ priceSimplex G, Z p ⊆ Metric.closedBall 0 M := by
    intro p₀
    obtain ⟨M₀, hM₀⟩ := (hZ_comp p₀.val p₀.property).isBounded.subset_closedBall (0 : G → ℝ)
    let U : Set (G → ℝ) := ⋃ w ∈ Z p₀.val, Metric.ball w 1
    have hU_open : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have hZ_sub : Z p₀.val ⊆ U := fun w hw => mem_biUnion hw (Metric.mem_ball_self zero_lt_one)
    have hev :=
      (upperHemicontinuousOn_iff_forall_isOpen.mp hZ_uhc) p₀.val p₀.property U hU_open hZ_sub
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
    refine ⟨r, hr, max M₀ 0 + 1, by linarith [le_max_right M₀ 0], fun p hp z hz => ?_⟩
    obtain ⟨w, hw_mem, hzw⟩ := mem_iUnion₂.mp (hr_sub hp hz)
    have hw_ball : dist w 0 ≤ M₀ := hM₀ hw_mem
    have hdist : dist z 0 ≤ max M₀ 0 + 1 := by
      have h1 := dist_triangle z w 0
      have h2 : dist z w < 1 := Metric.mem_ball.mp hzw
      linarith [le_max_left M₀ 0]
    exact Metric.mem_closedBall.mpr hdist
  choose r hr_pos M hM_nn hr_sub using hloc_bdd
  have hcov : priceSimplex G ⊆ ⋃ p₀ : priceSimplex G, Metric.ball (p₀ : G → ℝ) (r p₀) :=
    fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hr_pos ⟨p, hp⟩)⟩
  obtain ⟨t, ht_cov⟩ := (isCompact_priceSimplex G).elim_finite_subcover
    (fun p₀ : priceSimplex G => Metric.ball (p₀ : G → ℝ) (r p₀)) (fun _ => Metric.isOpen_ball) hcov
  let R : ℝ := ∑ p₀ ∈ t, M p₀
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun p₀ _ => hM_nn p₀
  let K : Set (G → ℝ) := univ.pi fun _ : G => Icc (-R) R
  have hZ_sub_K : ∀ p ∈ priceSimplex G, Z p ⊆ K := by
    intro p hp z hz
    obtain ⟨p₀, hp₀t, hp_ball⟩ := mem_iUnion₂.mp (ht_cov hp)
    have hz_ball : dist z 0 ≤ M p₀ := Metric.mem_closedBall.mp (hr_sub p₀ p ⟨hp_ball, hp⟩ hz)
    have hMp₀_le : M p₀ ≤ R := single_le_sum (fun q _ => hM_nn q) hp₀t
    have hz_R : dist z 0 ≤ R := hz_ball.trans hMp₀_le
    rw [dist_zero_right, pi_norm_le_iff_of_nonneg hR_nn] at hz_R
    intro g _
    exact abs_le.mp (hz_R g)
  have hK_ne : K.Nonempty := ⟨0, fun _ _ => ⟨by simp [hR_nn], hR_nn⟩⟩
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hK_conv : Convex ℝ K := convex_pi fun _ _ => convex_Icc (-R) R
  -- Step 2: Apply Kakutani directly on `S = priceSimplex G ×ˢ K`.
  let S : Set ((G → ℝ) × (G → ℝ)) := priceSimplex G ×ˢ K
  have hS_ne : S.Nonempty := nonempty_priceSimplex.prod hK_ne
  have hS_comp : IsCompact S := (isCompact_priceSimplex G).prod hK_comp
  have hS_conv : Convex ℝ S := convex_priceSimplex.prod hK_conv
  let Φ : (G → ℝ) × (G → ℝ) → Set ((G → ℝ) × (G → ℝ)) := fun pz =>
    {qv | (qv.1 ∈ priceSimplex G ∧
      ∀ q ∈ priceSimplex G, expenditure q pz.2 ≤ expenditure qv.1 pz.2) ∧
      qv.2 ∈ Z pz.1}
  have hΦ_ne : ∀ pz ∈ S, (Φ pz).Nonempty := by
    intro pz hpz
    obtain ⟨p', hp', hmax⟩ := (isCompact_priceSimplex G).exists_isMaxOn nonempty_priceSimplex
      (continuous_expenditure_left pz.2).continuousOn
    obtain ⟨z', hz'⟩ := hZ_ne pz.1 hpz.1
    exact ⟨(p', z'), ⟨hp', fun q hq => hmax hq⟩, hz'⟩
  have hΦ_sub : ∀ pz ∈ S, Φ pz ⊆ S := by
    rintro pz hpz qv ⟨⟨hq_simplex, _⟩, hvZ⟩
    exact ⟨hq_simplex, hZ_sub_K pz.1 hpz.1 hvZ⟩
  have hΦ_conv : ∀ pz ∈ S, Convex ℝ (Φ pz) := by
    rintro pz hpz v₁ ⟨⟨hv₁_simplex, hv₁_max⟩, hv₁Z⟩ v₂ ⟨⟨hv₂_simplex, hv₂_max⟩, hv₂Z⟩
      a b ha hb hab
    refine ⟨⟨convex_priceSimplex hv₁_simplex hv₂_simplex ha hb hab, fun q hq => ?_⟩,
      hZ_conv pz.1 hpz.1 hv₁Z hv₂Z ha hb hab⟩
    change expenditure q pz.2 ≤ expenditure (a • v₁.1 + b • v₂.1) pz.2
    rw [expenditure_add_left, expenditure_smul_left, expenditure_smul_left]
    have h1 := mul_le_mul_of_nonneg_left (hv₁_max q hq) ha
    have h2 := mul_le_mul_of_nonneg_left (hv₂_max q hq) hb
    linarith [show a * expenditure q pz.2 + b * expenditure q pz.2 = expenditure q pz.2 by
      rw [← add_mul, hab, one_mul]]
  have hZ_closed : ∀ p ∈ priceSimplex G, IsClosed (Z p) := fun p hp => (hZ_comp p hp).isClosed
  have hZ_graph_closed :
      IsClosed {pq : (G → ℝ) × (G → ℝ) | pq.1 ∈ priceSimplex G ∧ pq.2 ∈ Z pq.1} :=
    Cslib.Berge.isClosed_graph_of_upperHemicontinuousOn
      (isCompact_priceSimplex G).isClosed hZ_closed hZ_uhc
  have hΦ_graph :
      IsClosed {p : ((G → ℝ) × (G → ℝ)) × ((G → ℝ) × (G → ℝ)) | p.1 ∈ S ∧ p.2 ∈ Φ p.1} := by
    let p₁z (p : ((G → ℝ) × (G → ℝ)) × ((G → ℝ) × (G → ℝ))) := Prod.fst p.1
    let p₂z (p : ((G → ℝ) × (G → ℝ)) × ((G → ℝ) × (G → ℝ))) := Prod.snd p.1
    let q₁v (p : ((G → ℝ) × (G → ℝ)) × ((G → ℝ) × (G → ℝ))) := Prod.fst p.2
    let q₂v (p : ((G → ℝ) × (G → ℝ)) × ((G → ℝ) × (G → ℝ))) := Prod.snd p.2
    have hEq : {p : ((G → ℝ) × (G → ℝ)) × ((G → ℝ) × (G → ℝ)) | p.1 ∈ S ∧ p.2 ∈ Φ p.1} =
        {p | p.1 ∈ S} ∩ {p | q₁v p ∈ priceSimplex G} ∩
        (⋂ q ∈ priceSimplex G, {p | expenditure q (p₂z p) ≤ expenditure (q₁v p) (p₂z p)}) ∩
        {p | p₁z p ∈ priceSimplex G ∧ q₂v p ∈ Z (p₁z p)} := by
      ext ⟨pz, qv⟩
      simp only [Φ, p₁z, p₂z, q₁v, q₂v, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨hpzS, ⟨hq_simp, hmax⟩, hvZ⟩ => ⟨⟨⟨hpzS, hq_simp⟩, hmax⟩, hpzS.1, hvZ⟩,
        fun ⟨⟨⟨hpzS, hq_simp⟩, hmax⟩, _, hvZ⟩ => ⟨hpzS, ⟨hq_simp, hmax⟩, hvZ⟩⟩
    rw [hEq]
    have hp₁_cont : Continuous p₁z := continuous_fst.comp continuous_fst
    have hp₂_cont : Continuous p₂z := continuous_snd.comp continuous_fst
    have hq₁_cont : Continuous q₁v := continuous_fst.comp continuous_snd
    have hq₂_cont : Continuous q₂v := continuous_snd.comp continuous_snd
    refine (((hS_comp.isClosed.preimage continuous_fst).inter
      ((isCompact_priceSimplex G).isClosed.preimage hq₁_cont)).inter ?_).inter
      (hZ_graph_closed.preimage (hp₁_cont.prodMk hq₂_cont))
    refine isClosed_biInter fun q _ => ?_
    exact isClosed_le ((continuous_expenditure_right q).comp hp₂_cont)
      (continuous_expenditure.comp (hq₁_cont.prodMk hp₂_cont))
  obtain ⟨⟨p, z⟩, hpzS, hfix⟩ :=
    Cslib.Kakutani.exists_mem_of_isClosed_graph hS_ne hS_comp hS_conv hΦ_ne hΦ_sub hΦ_conv hΦ_graph
  refine ⟨p, hpzS.1, z, hfix.2, fun g => ?_⟩
  let e_g : Convexity.StdSimplex ℝ G := .single g
  have he_mem : (e_g.weights : G → ℝ) ∈ priceSimplex G := ⟨e_g.weights_nonneg, e_g.total_of_fintype⟩
  have hsingle : expenditure (e_g.weights : G → ℝ) z = z g := by
    rw [expenditure_eq_sum]
    refine (Finset.sum_eq_single g (fun k _ hne => by simp [e_g, Finsupp.single_eq_of_ne hne])
      (by simp)).trans ?_
    simp [e_g]
  calc
    z g = expenditure (e_g.weights : G → ℝ) z := hsingle.symm
    _ ≤ expenditure p z := hfix.1.2 (e_g.weights : G → ℝ) he_mem
    _ ≤ 0 := hwalras p hpzS.1 z hfix.2

end SetValuedGND

end Cslib.GameTheory.Market
