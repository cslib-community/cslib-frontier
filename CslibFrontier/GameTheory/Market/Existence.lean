/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Berge
public import CslibFrontier.GameTheory.Market.GaleNikaidoDebreu
public import CslibFrontier.GameTheory.Market.Welfare
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Existence of competitive equilibria in exchange economies

This module proves an **intermediate pure-exchange variant of Arrow–Debreu competitive equilibrium
existence** for finite exchange economies `ExchangeMarket I G`, a step toward #8636
([ArrowDebreu1954], §§1.3–1.5; full Theorem I with production is tracked in #8636, and
`manual/sources.md` currently marks internal locators for [ArrowDebreu1954] as `unverified`
pending PDF verification in #8636):

1. **Consumption domain (`ℝ_+^G`):** fixed to `{b : G → ℝ | ∀ g, 0 ≤ b g}` (closed, convex, and
   bounded below by `0`), with no production sector.
2. **Endowments:** strictly positive (`∀ i g, 0 < E.endowment i g`), placing endowments in the
   interior of `ℝ_+^G` and guaranteeing positive income on `priceSimplex G`.
3. **Preference convexity vs. Assumption III.c (§1.3.1, p. 269):** `HasConvexPreferences` requires
   convex strictly-preferred upper contour sets (yielding weak quasiconcavity `QuasiconcaveOn`),
   which [ArrowDebreu1954], §1.3.1 (p. 269) notes is strictly weaker than Assumption III.c's strict
   improvement when endpoint utilities differ.
4. **Nonsatiation vs. Assumption III.b:** Lean states local nonsatiation (`IsLocallyNonsatiated`)
   directly, whereas Arrow–Debreu Assumption III.b states global nonsaturation.
5. **Prices and clearing (§1.4, Conditions 3–4):** prices lie in `priceSimplex G` (`p ≥ 0`,
   `∑ g, p g = 1`) and market clearing allows free disposal (`∀ g, E.excessDemand x g ≤ 0`) with
   complementary slackness (`∀ g, p g * E.excessDemand x g = 0`), matching Conditions 3 and 4 in
   [ArrowDebreu1954], §1.4.

The proof routes through McKenzie's bounded-box truncation `Set.Icc (0 : G → ℝ) (fun _ => B)`,
Berge's maximum theorem (`Cslib.Berge`), `IsQuasiDemand.mem_demandSet_of_budget_pos`, and the
set-valued Lean Gale–Nikaido–Debreu variant in `CslibFrontier.GameTheory.Market.GaleNikaidoDebreu`.

## Main definitions

* `Cslib.GameTheory.Market.truncatedBudget`, `Cslib.GameTheory.Market.truncatedDemand`:
  general cube-truncated consumer budget and Marshallian demand correspondences on compact convex
  subsets `K ⊆ X` with continuous wealth `m`.

## Main results

* `Cslib.GameTheory.Market.truncatedBudget_upperHemicontinuousOn`,
  `Cslib.GameTheory.Market.truncatedBudget_lowerHemicontinuousOn`,
  `Cslib.GameTheory.Market.truncatedDemand_nonempty`,
  `Cslib.GameTheory.Market.truncatedDemand_isCompact`,
  `Cslib.GameTheory.Market.truncatedDemand_convex`,
  `Cslib.GameTheory.Market.truncatedDemand_upperHemicontinuousOn`: topological and convexity
  properties of general truncated budget and demand correspondences via Berge's maximum theorem.
* `Cslib.GameTheory.Market.ExchangeMarket.exists_isCompetitiveEquilibrium`: pure-exchange
  Arrow–Debreu variant (`∀ i g, 0 < E.endowment i g`, continuous utility on `ℝ_+^G`,
  `HasConvexPreferences`, `IsLocallyNonsatiated`) yielding `p ∈ priceSimplex G` and
  `E.IsCompetitiveEquilibrium x p` (intermediate step for #8636).

## References

* [K. J. Arrow and G. Debreu,
  *Existence of an Equilibrium for a Competitive Economy*][ArrowDebreu1954], §§1.3–1.5
  (`manual/sources.md` marks internal locators unverified; tracked in #8636)
* [D. Gale, *The Law of Supply and Demand*][Gale1955] (primary source mapping open in #8636)
* [H. Nikaido, *On the Classical Multilateral Exchange Problem*][Nikaido1956]
  (primary source mapping open in #8636)
* [G. Debreu, *Market Equilibrium*][Debreu1956] (primary source mapping open in #8636)
-/

public section

namespace Cslib.GameTheory.Market

open Finset Set Filter Topology

section TruncatedDemand

variable {I G : Type*} [Fintype G]

/-- Convex combinations of bundles affordable at wealth `m` remain affordable at wealth `m`. -/
theorem expenditure_convex_comb_le {p x y : G → ℝ} {m a b : ℝ}
    (hx : expenditure p x ≤ m) (hy : expenditure p y ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : expenditure p (a • x + b • y) ≤ m := by
  rw [expenditure_add, expenditure_smul_right, expenditure_smul_right]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    show a * m + b * m = m by rw [← add_mul, hab, one_mul]]

/-- Truncated budget set `{x ∈ K | expenditure p x ≤ m p}` inside a compact convex subset `K` of a
consumer's consumption set with wealth function `m`. -/
@[expose] def truncatedBudget (K : Set (G → ℝ)) (m : (G → ℝ) → ℝ)
    (p : G → ℝ) : Set (G → ℝ) :=
  {x ∈ K | expenditure p x ≤ m p}

@[simp] theorem mem_truncatedBudget {K : Set (G → ℝ)} {m : (G → ℝ) → ℝ} {p x : G → ℝ} :
    x ∈ truncatedBudget K m p ↔ x ∈ K ∧ expenditure p x ≤ m p :=
  Iff.rfl

/-- A truncated budget set on a compact set `K` is compact. -/
theorem truncatedBudget_isCompact {K : Set (G → ℝ)} (hK_comp : IsCompact K)
    (m : (G → ℝ) → ℝ) (p : G → ℝ) : IsCompact (truncatedBudget K m p) := by
  have hEq : truncatedBudget K m p =
      K ∩ (fun x : G → ℝ => expenditure p x) ⁻¹' Iic (m p) := rfl
  rw [hEq]
  exact hK_comp.inter_right (isClosed_Iic.preimage (continuous_expenditure_right p))

/-- A truncated budget set on a convex set `K` is convex. -/
theorem truncatedBudget_convex {K : Set (G → ℝ)} (hK_conv : Convex ℝ K)
    (m : (G → ℝ) → ℝ) (p : G → ℝ) : Convex ℝ (truncatedBudget K m p) :=
  fun _ hx _ hy _ _ ha hb hab =>
    ⟨hK_conv hx.1 hy.1 ha hb hab, expenditure_convex_comb_le hx.2 hy.2 ha hb hab⟩

/-- Upper hemicontinuity of `truncatedBudget K m` on `priceSimplex G` for compact `K` and wealth
`m` continuous on `priceSimplex G`. -/
theorem truncatedBudget_upperHemicontinuousOn {K : Set (G → ℝ)} (hK_comp : IsCompact K)
    {m : (G → ℝ) → ℝ} (hm : ContinuousOn m (priceSimplex G)) :
    UpperHemicontinuousOn (truncatedBudget K m) (priceSimplex G) := by
  refine Cslib.Berge.upperHemicontinuousOn_of_isClosed_graph hK_comp.isSeqCompact
    (fun _ _ _ hx => hx.1) ?_
  have hEq :
      {pq : (G → ℝ) × (G → ℝ) | pq.1 ∈ priceSimplex G ∧ pq.2 ∈ truncatedBudget K m pq.1} =
      (priceSimplex G ×ˢ K) ∩
        (fun pq : (G → ℝ) × (G → ℝ) => (expenditure pq.1 pq.2, m pq.1)) ⁻¹'
          {r : ℝ × ℝ | r.1 ≤ r.2} := by
    ext ⟨p, x⟩
    simp only [mem_inter_iff, mem_prod, Set.mem_preimage, Set.mem_ofPred_eq, mem_truncatedBudget]
    exact ⟨fun ⟨hp, hxK, hle⟩ => ⟨⟨hp, hxK⟩, hle⟩, fun ⟨⟨hp, hxK⟩, hle⟩ => ⟨hp, hxK, hle⟩⟩
  rw [hEq]
  have hf_cont : ContinuousOn
      (fun pq : (G → ℝ) × (G → ℝ) => (expenditure pq.1 pq.2, m pq.1))
      (priceSimplex G ×ˢ K) :=
    continuous_expenditure.continuousOn.prodMk
      (hm.comp continuous_fst.continuousOn fun _ hpq => hpq.1)
  exact hf_cont.preimage_isClosed_of_isClosed
    ((isCompact_priceSimplex G).isClosed.prod hK_comp.isClosed)
    (isClosed_le continuous_fst continuous_snd)

/-- Lower hemicontinuity of `truncatedBudget K m` on `priceSimplex G` under convex `K`, continuous
wealth `m`, and a Slater point `x₀ ∈ K` (`expenditure p x₀ < m p` on `priceSimplex G`). -/
theorem truncatedBudget_lowerHemicontinuousOn {K : Set (G → ℝ)} (hK_conv : Convex ℝ K)
    {m : (G → ℝ) → ℝ} (hm : ContinuousOn m (priceSimplex G)) {x₀ : G → ℝ} (hx₀_K : x₀ ∈ K)
    (hx₀_strict : ∀ p ∈ priceSimplex G, expenditure p x₀ < m p) :
    LowerHemicontinuousOn (truncatedBudget K m) (priceSimplex G) := by
  rw [lowerHemicontinuousOn_iff]
  intro p₀ hp₀
  rw [lowerHemicontinuousWithinAt_iff]
  rintro U hU ⟨x, ⟨hx_K, hx_exp⟩, hxU⟩
  have hlim_seg : Tendsto (fun t : ℝ => (1 - t) • x + t • x₀) (𝓝 0) (𝓝 x) := by
    have hcont : Continuous fun t : ℝ => (1 - t) • x + t • x₀ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hlim_seg (hU.mem_nhds hxU))
  let t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ)
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  let z : G → ℝ := (1 - t) • x + t • x₀
  have hz_K : z ∈ K := hK_conv hx_K hx₀_K (by linarith) ht_pos.le (by ring)
  have hz_strict : expenditure p₀ z < m p₀ := by
    dsimp [z]
    rw [expenditure_add, expenditure_smul_right, expenditure_smul_right]
    have h1 : (1 - t) * expenditure p₀ x ≤ (1 - t) * m p₀ :=
      mul_le_mul_of_nonneg_left hx_exp (by linarith)
    have h2 : t * expenditure p₀ x₀ < t * m p₀ :=
      mul_lt_mul_of_pos_left (hx₀_strict p₀ hp₀) ht_pos
    linarith
  have hcont_slack : ContinuousWithinAt (fun p : G → ℝ => m p - expenditure p z)
      (priceSimplex G) p₀ :=
    (hm p₀ hp₀).sub (continuous_expenditure_left z).continuousWithinAt
  have hp_ev : ∀ᶠ p in 𝓝[priceSimplex G] p₀, expenditure p z < m p := by
    filter_upwards [hcont_slack (isOpen_Ioi.mem_nhds (sub_pos.mpr hz_strict))] with p hp_sub
    exact sub_pos.mp hp_sub
  filter_upwards [hp_ev] with p hp_lt
  exact ⟨z, ⟨hz_K, hp_lt.le⟩, hδ_sub ht_ball⟩

/-- Truncated demand correspondence maximizing `u` over `truncatedBudget K m p`. -/
@[expose] def truncatedDemand (K : Set (G → ℝ)) (m : (G → ℝ) → ℝ)
    (u : (G → ℝ) → ℝ) (p : G → ℝ) : Set (G → ℝ) :=
  Cslib.Berge.argmaxSet (truncatedBudget K m) (fun _ => u) p

/-- Nonemptiness of `truncatedDemand` when `truncatedBudget K m p` is nonempty, `K` is compact,
and `u` is continuous on a superset `X ⊇ K`. -/
theorem truncatedDemand_nonempty {X K : Set (G → ℝ)} {u : (G → ℝ) → ℝ}
    (hKX : K ⊆ X) (hK_comp : IsCompact K) (hu_cont : ContinuousOn u X)
    {m : (G → ℝ) → ℝ} {p : G → ℝ} (hB_ne : (truncatedBudget K m p).Nonempty) :
    (truncatedDemand K m u p).Nonempty :=
  Cslib.Berge.argmaxSet_nonempty hB_ne (truncatedBudget_isCompact hK_comp m p)
    (hu_cont.mono fun _ hx => hKX hx.1)

/-- Compactness of `truncatedDemand` for compact `K ⊆ X` and `u` continuous on `X`. -/
theorem truncatedDemand_isCompact {X K : Set (G → ℝ)} {u : (G → ℝ) → ℝ}
    (hKX : K ⊆ X) (hK_comp : IsCompact K) (hu_cont : ContinuousOn u X)
    (m : (G → ℝ) → ℝ) (p : G → ℝ) : IsCompact (truncatedDemand K m u p) :=
  Cslib.Berge.argmaxSet_isCompact (truncatedBudget_isCompact hK_comp m p)
    (hu_cont.mono fun _ hx => hKX hx.1)

/-- Convexity of `truncatedDemand` for convex `K ⊆ X` and quasiconcave `u` on `X`, using
`Convex.quasiconcaveOn_restrict`. -/
theorem truncatedDemand_convex {X K : Set (G → ℝ)} {u : (G → ℝ) → ℝ}
    (hKX : K ⊆ X) (hK_conv : Convex ℝ K) (hqc : QuasiconcaveOn ℝ X u)
    (m : (G → ℝ) → ℝ) (p : G → ℝ) : Convex ℝ (truncatedDemand K m u p) :=
  Cslib.Berge.convex_argmaxSet (truncatedBudget_convex hK_conv m p)
    (Convex.quasiconcaveOn_restrict hqc (fun _ hx => hKX hx.1)
      (truncatedBudget_convex hK_conv m p))

/-- Upper hemicontinuity of `truncatedDemand` on `priceSimplex G` via Berge's maximum theorem. -/
theorem truncatedDemand_upperHemicontinuousOn {X K : Set (G → ℝ)} {u : (G → ℝ) → ℝ}
    {m : (G → ℝ) → ℝ} {x₀ : G → ℝ} (hKX : K ⊆ X) (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (hu_cont : ContinuousOn u X)
    (hm : ContinuousOn m (priceSimplex G)) (hx₀_K : x₀ ∈ K)
    (hx₀_strict : ∀ p ∈ priceSimplex G, expenditure p x₀ < m p) :
    UpperHemicontinuousOn (truncatedDemand K m u) (priceSimplex G) :=
  Cslib.Berge.upperHemicontinuousOn_argmaxSet
    (fun p hp => ⟨x₀, hx₀_K, (hx₀_strict p hp).le⟩)
    (fun p _ => truncatedBudget_isCompact hK_comp m p)
    (truncatedBudget_upperHemicontinuousOn hK_comp hm)
    (truncatedBudget_lowerHemicontinuousOn hK_conv hm hx₀_K hx₀_strict)
    (hu_cont.comp continuousOn_snd fun _ hx => hKX hx.2.1)

private lemma continuous_income (E : ExchangeMarket I G) (i : I) :
    Continuous fun p : G → ℝ => E.income p i := by
  simp_rw [E.income_eq]
  exact continuous_expenditure_left (E.endowment i)

private lemma income_pos_of_endowment_pos (E : ExchangeMarket I G)
    (hend : ∀ i g, 0 < E.endowment i g) {p : G → ℝ} (hp : p ∈ priceSimplex G) (i : I) :
    0 < E.income p i := by
  obtain ⟨g₀, hpg₀⟩ := exists_pos_of_mem_priceSimplex hp
  rw [E.income_eq, expenditure_eq_sum]
  exact Finset.sum_pos' (fun g _ => mul_nonneg (hp.1 g) (E.endowment_nonneg i g))
    ⟨g₀, Finset.mem_univ g₀, mul_pos hpg₀ (hend i g₀)⟩

end TruncatedDemand

section TruncationRemoval

variable {I G : Type*} [Fintype I] [Fintype G]

omit [Fintype G] in
private lemma continuous_excessDemand (E : ExchangeMarket I G) :
    Continuous (E.excessDemand) := by
  refine continuous_pi fun g => ?_
  have hsum : Continuous fun x : I → G → ℝ => ∑ i, x i g :=
    continuous_finsetSum Finset.univ fun i _ => (continuous_apply g).comp (continuous_apply i)
  simp_rw [E.excessDemand_eq]
  exact hsum.sub continuous_const

/-- Truncation removal: if an allocation `x` is coordinatewise in `truncatedDemand E B j p` where
every good clears (`E.excessDemand x g ≤ 0`) and `E.totalSupply g < B`, then under positive
income, continuous utility, convex preferences, and local nonsatiation for trader `i`, `x i` is a
quasi-demand and hence maximizes on the full budget set via
`IsQuasiDemand.mem_demandSet_of_budget_pos`. -/
private lemma mem_demandSet_of_mem_truncatedDemand (E : ExchangeMarket I G)
    {B : ℝ} (hB : ∀ g, E.totalSupply g < B)
    {p : G → ℝ} (hp : ∀ g, 0 ≤ p g) {i : I} (hinc : 0 < E.income p i)
    (hcont : ContinuousOn (E.utility i) {y | ∀ g, 0 ≤ y g})
    (hconv : HasConvexPreferences (E.utility i))
    (hlns : IsLocallyNonsatiated (E.utility i))
    {x : I → G → ℝ}
    (hdem : ∀ j, x j ∈ truncatedDemand (Icc (0 : G → ℝ) (fun _ => B))
      (fun q => E.income q j) (E.utility j) p)
    (hclear : ∀ g, E.excessDemand x g ≤ 0) :
    x i ∈ E.demandSet p i := by
  have hx_feas : E.IsBudgetFeasible p i (x i) := ⟨(hdem i).1.1.1, (hdem i).1.2⟩
  have hq : IsQuasiDemand (E.utility i) p (E.income p i) (x i) := by
    refine ⟨hx_feas, fun y hy_nn hlt => ?_⟩
    by_contra! hy_exp
    have hxi_ltB : ∀ g, x i g < B := fun g => by
      have hle_sum : x i g ≤ ∑ j : I, x j g :=
        Finset.single_le_sum (fun j _ => (hdem j).1.1.1 g) (Finset.mem_univ i)
      have hsum_le : ∑ j : I, x j g ≤ E.totalSupply g :=
        sub_nonpos.mp (E.excessDemand_eq x g ▸ hclear g)
      exact (hle_sum.trans hsum_le).trans_lt (hB g)
    have hcont_seg : Continuous fun t : ℝ => (1 - t) • x i + t • y :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have h_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 < t ∧ t < 1 ∧ ∀ g, ((1 - t) • x i + t • y) g < B :=
      Eventually.and self_mem_nhdsWithin <|
        Eventually.and (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds zero_lt_one)) <|
          Filter.eventually_all.mpr fun g => nhdsWithin_le_nhds <|
            ((continuous_apply g).comp hcont_seg).continuousAt.tendsto
              (isOpen_Iio.mem_nhds (by simpa using hxi_ltB g))
    obtain ⟨t, ht_pos, ht_lt, hz_ltB⟩ := h_ev.exists
    let z : G → ℝ := (1 - t) • x i + t • y
    have hz_nn : ∀ g, 0 ≤ z g := fun g =>
      add_nonneg (mul_nonneg (by linarith) (hx_feas.1 g)) (mul_nonneg ht_pos.le (hy_nn g))
    have hz_exp : expenditure p z < E.income p i := by
      dsimp [z]
      rw [expenditure_add, expenditure_smul_right, expenditure_smul_right]
      have h1 : (1 - t) * expenditure p (x i) ≤ (1 - t) * E.income p i :=
        mul_le_mul_of_nonneg_left hx_feas.2 (by linarith)
      have h2 : t * expenditure p y < t * E.income p i :=
        mul_lt_mul_of_pos_left hy_exp ht_pos
      linarith [show (1 - t) * E.income p i + t * E.income p i = E.income p i by ring]
    have hz_util : E.utility i (x i) ≤ E.utility i z :=
      (le_min le_rfl hlt.le).trans
        (hconv.quasiconcaveOn _ ⟨hx_feas.1, min_le_left _ _⟩ ⟨hy_nn, min_le_right _ _⟩
          (by linarith) ht_pos.le (by ring)).2
    let V : Set (G → ℝ) := (⋂ g : G, {w | w g < B}) ∩ {w | expenditure p w < E.income p i}
    have hV_open : IsOpen V :=
      (isOpen_iInter_of_finite fun g => isOpen_lt (continuous_apply g) continuous_const).inter
        (isOpen_lt (continuous_expenditure_right p) continuous_const)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open z ⟨mem_iInter.mpr hz_ltB, hz_exp⟩
    obtain ⟨w, hw_nn, hw_dist, hw_lt⟩ := hlns z hz_nn r hr_pos
    have hwV : w ∈ V := hr_sub (Metric.mem_ball.mpr ((dist_pi_lt_iff hr_pos).mpr hw_dist))
    have hw_util : E.utility i w ≤ E.utility i (x i) :=
      (hdem i).2 w ⟨⟨hw_nn, fun g => (mem_iInter.mp hwV.1 g).le⟩, hwV.2.le⟩
    linarith
  exact E.mem_demandSet.mpr (hq.mem_demandSet_of_budget_pos hp hinc hcont)

end TruncationRemoval

section EquilibriumExistence

variable {I G : Type*} [Fintype I] [Fintype G] [Nonempty G]

omit [Nonempty G] in
private lemma nonempty_box_of_endowment (E : ExchangeMarket I G) :
    0 ≤ (1 : ℝ) + ∑ g : G, E.totalSupply g := by
  have hs : ∀ g : G, 0 ≤ E.totalSupply g := E.totalSupply_nonneg
  linarith [Finset.sum_nonneg (s := Finset.univ) fun g _ => hs g]

omit [Nonempty G] in
private lemma totalSupply_lt_box (E : ExchangeMarket I G) (g : G) :
    E.totalSupply g < 1 + ∑ k : G, E.totalSupply k := by
  have hle : E.totalSupply g ≤ ∑ k : G, E.totalSupply k :=
    Finset.single_le_sum (fun k _ => E.totalSupply_nonneg k) (Finset.mem_univ g)
  linarith

/-- **Pure-exchange variant of Arrow–Debreu equilibrium existence** (intermediate step for #8636;
[ArrowDebreu1954], §§1.3–1.5): specializes the Arrow–Debreu model to the nonnegative consumption
domain `ℝ_+^G` with no production and strictly positive endowments (`∀ i g, 0 < E.endowment i g`).
Under continuous utilities on `ℝ_+^G`, `HasConvexPreferences` (which is weaker than Assumption III.c
in §1.3.1, p. 269, since it does not require strict improvement when endpoint utilities differ), and
`IsLocallyNonsatiated` (local nonsatiation, where Assumption III.b states global nonsaturation),
there exist `p ∈ priceSimplex G` and `x` forming a free-disposal complementary-slack competitive
equilibrium `E.IsCompetitiveEquilibrium x p` (matching Conditions 3 and 4 in §1.4). -/
theorem ExchangeMarket.exists_isCompetitiveEquilibrium (E : ExchangeMarket I G)
    (hend : ∀ i g, 0 < E.endowment i g)
    (hcont : ∀ i, ContinuousOn (E.utility i) {x | ∀ g, 0 ≤ x g})
    (hconv : ∀ i, HasConvexPreferences (E.utility i))
    (hlns : ∀ i, IsLocallyNonsatiated (E.utility i)) :
    ∃ x : I → G → ℝ, ∃ p ∈ priceSimplex G, E.IsCompetitiveEquilibrium x p := by
  let B : ℝ := 1 + ∑ g : G, E.totalSupply g
  have hB_nn : 0 ≤ B := nonempty_box_of_endowment E
  let K : Set (G → ℝ) := Icc (0 : G → ℝ) (fun _ => B)
  have hK_sub : K ⊆ {x : G → ℝ | ∀ g, 0 ≤ x g} := fun _ hx => hx.1
  let D : I → (G → ℝ) → Set (G → ℝ) := fun i =>
    truncatedDemand K (fun p => E.income p i) (E.utility i)
  let Z : (G → ℝ) → Set (G → ℝ) := fun p => E.excessDemand '' (univ.pi fun i => D i p)
  have hD_comp : ∀ i p, IsCompact (D i p) := fun i p =>
    truncatedDemand_isCompact hK_sub isCompact_Icc (hcont i) (fun q => E.income q i) p
  have hZ_ne : ∀ p ∈ priceSimplex G, (Z p).Nonempty := fun p hp => by
    have hB_ne : ∀ i, (truncatedBudget K (fun q => E.income q i) p).Nonempty := fun i =>
      ⟨0, ⟨le_rfl, fun _ => hB_nn⟩, by
        simpa [expenditure_zero_right] using E.income_nonneg hp.1 i⟩
    choose x hx using fun i =>
      truncatedDemand_nonempty hK_sub isCompact_Icc (hcont i) (hB_ne i)
    exact ⟨E.excessDemand x, x, fun i _ => hx i, rfl⟩
  have hZ_comp : ∀ p ∈ priceSimplex G, IsCompact (Z p) := fun p _ =>
    (isCompact_univ_pi fun i => hD_comp i p).image (continuous_excessDemand E)
  have hZ_conv : ∀ p ∈ priceSimplex G, Convex ℝ (Z p) := by
    rintro p _ z₁ ⟨x₁, hx₁, rfl⟩ z₂ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, fun i _ =>
      truncatedDemand_convex hK_sub (convex_Icc _ _) (hconv i).quasiconcaveOn
        (fun q => E.income q i) p (hx₁ i (mem_univ i)) (hx₂ i (mem_univ i)) ha hb hab, ?_⟩
    ext g
    simp only [E.excessDemand_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    conv_lhs => rw [← one_mul (E.totalSupply g), ← hab]
    ring
  have hx₀_strict : ∀ i, ∀ p ∈ priceSimplex G, expenditure p (0 : G → ℝ) < E.income p i :=
    fun i p hp => by
      simpa [expenditure_zero_right] using income_pos_of_endowment_pos E hend hp i
  have hD_uhc : ∀ i, UpperHemicontinuousOn (D i) (priceSimplex G) := fun i =>
    truncatedDemand_upperHemicontinuousOn hK_sub isCompact_Icc (convex_Icc _ _)
      (hcont i) (continuous_income E i).continuousOn ⟨le_rfl, fun _ => hB_nn⟩ (hx₀_strict i)
  have hPi_uhc : UpperHemicontinuousOn (fun p => univ.pi fun i => D i p) (priceSimplex G) :=
    Cslib.Berge.upperHemicontinuousOn_pi (F := D) (fun i p _ => hD_comp i p) hD_uhc
  have hZ_uhc : UpperHemicontinuousOn Z (priceSimplex G) :=
    Cslib.Berge.upperHemicontinuousOn_image (F := fun p => univ.pi fun i => D i p)
      hPi_uhc (continuous_excessDemand E)
  obtain ⟨p, hp, z, ⟨x, hx_dem, rfl⟩, hclear⟩ :=
    exists_excessDemand_le_zero_of_upperHemicontinuousOn hZ_ne hZ_comp hZ_conv hZ_uhc
      fun p _ z ⟨x, hx, hxz⟩ => hxz ▸ E.expenditure_excessDemand_le_zero fun i =>
        ⟨(hx i (mem_univ i)).1.1.1, (hx i (mem_univ i)).1.2⟩
  exact ⟨x, p, hp, ExchangeMarket.IsCompetitiveEquilibrium.of_locallyNonsatiated hlns hp.1
    (fun i => mem_demandSet_of_mem_truncatedDemand E (totalSupply_lt_box E) hp.1
      (income_pos_of_endowment_pos E hend hp i) (hcont i) (hconv i) (hlns i)
      (fun j => hx_dem j (mem_univ j)) hclear)
    hclear⟩

end EquilibriumExistence

end Cslib.GameTheory.Market
