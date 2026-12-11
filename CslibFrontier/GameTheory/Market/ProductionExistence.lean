/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.GaleNikaidoDebreu
public import CslibFrontier.GameTheory.Market.Production
import CslibFrontier.Foundations.Analysis.Berge
import CslibFrontier.GameTheory.Market.Existence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arrow–Debreu equilibrium existence for private-ownership production economies

This module formalizes **Arrow–Debreu's First Existence Theorem** ([ArrowDebreu1954]; primary PDF
unverified, `manual/sources.md` marks internal theorem and page locators unverified) for
private-ownership production economies `ProductionEconomy I J G`.

## Proof route and hypothesis mapping

Following the cube-truncation excess-demand route (rather than the abstract-economy / social
equilibrium route), `ProductionEconomy.exists_isCompetitiveEquilibrium` combines compactness of
attainable allocations with Berge's maximum theorem (`Cslib.Berge`) and the set-valued
Gale–Nikaido–Debreu theorem (`exists_excessDemand_le_zero_of_upperHemicontinuousOn`):

* **Production sets (`I.a–I.c`) and consumption lower bounds (`II`):** closed, convex production
  sets containing `0` (`I.a`), no free production (`aggregateProduction ∩ ℝ_+^G = {0}`, `I.b`),
  irreversibility (`aggregateProduction ∩ (-aggregateProduction) = {0}`, `I.c`), and consumption
  sets bounded below (`II`) imply boundedness of every attainable production set
  (`isBounded_attainableProduction`) and every attainable consumption set
  (`isBounded_attainableConsumption`).
* **Closedness and convexity of `X_i` and `Y_j`:** intersecting with a strictly enclosing symmetric
  cube `Set.Icc (-B) B` yields nonempty compact convex truncated sets `XT_i` and `YT_j`, continuous
  nonnegative truncated firm profit functions `piT_j`, and upper hemicontinuous truncated supply
  `ST_j`.
* **Endowment interiority (`IV.a`) and profit shares (`IV.b`):** choosing `x₀ i ∈ X_i` with
  `∀ g, x₀ i g < endowment i g` ensures the Slater condition `expenditure p (x₀ i) < mT_i(p)` on
  `priceSimplex G` (since `0 ≤ piT_j(p)` and `0 ≤ share i j`), giving lower hemicontinuity and
  nonemptiness of truncated budget sets without a `max 0 ·` profit truncation.
* **Preferences (`III.a–III.c`):** continuity (`III.a`) and strict improvement convex preferences
  (`III.c`: `u_i y < u_i x → 0 < t < 1 → u_i y < u_i (t x + (1 - t) y)`) yield quasiconcavity on
  `X_i` (using continuity near `0`), convex upper hemicontinuous truncated demand `DT_i` (via the
  shared truncated-demand API in `Existence.lean` and UHC closure lemmas in `Berge.lean`), and
  truncation removal. Together with nonsaturation (`III.b`), `III.c` and convexity of `X_i` imply
  `IsLocallyNonsatiatedOn X_i u_i`, yielding Walras's law and complementary slackness.

## Main definitions

* `Cslib.GameTheory.Market.ProductionEconomy.aggregateProduction`: aggregate production set
  `Y = ∑ j, Y_j`.
* `Cslib.GameTheory.Market.ProductionEconomy.attainableConsumption`: set of feasible consumption
  bundles for consumer `i`.
* `Cslib.GameTheory.Market.ProductionEconomy.attainableProduction`: set of feasible production plans
  for firm `j`.

## Main results

* `Cslib.GameTheory.Market.ProductionEconomy.isBounded_attainableProduction`: boundedness of
  attainable production under closed convex production sets containing `0`, no free production,
  irreversibility, and lower-bounded consumption sets ([ArrowDebreu1954]; primary PDF unverified).
* `Cslib.GameTheory.Market.ProductionEconomy.isBounded_attainableConsumption`: boundedness of
  attainable consumption under the same hypotheses ([ArrowDebreu1954]; primary PDF unverified).
* `Cslib.GameTheory.Market.ProductionEconomy.exists_isCompetitiveEquilibrium`: **Arrow–Debreu
  First Existence Theorem** ([ArrowDebreu1954]; primary PDF unverified).

## References

* [K. J. Arrow and G. Debreu,
  *Existence of an Equilibrium for a Competitive Economy*][ArrowDebreu1954]
  (primary PDF unverified; `manual/sources.md` marks internal locators unverified)
-/

public section

namespace Cslib.GameTheory.Market

open Finset Set Filter Topology

namespace ProductionEconomy

private lemma exists_abs_le_of_isBounded {G : Type*} [Finite G] {s : Set (G → ℝ)}
    (hs : Bornology.IsBounded s) : ∃ M : ℝ, 0 ≤ M ∧ ∀ b ∈ s, ∀ g, |b g| ≤ M := by
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨M, hM⟩ := hs.subset_closedBall (0 : G → ℝ)
  refine ⟨max 0 M, le_max_left _ _, fun b hb g => ?_⟩
  have hle : |b g| ≤ M := Real.norm_eq_abs (b g) ▸
    (norm_le_pi_norm b g).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hM hb)
  exact hle.trans (le_max_right _ _)

section Attainability

variable {I J G : Type*} [Fintype I] [Fintype J]

/-- Aggregate net production set `Y = ∑ j, E.productionSet j` ([ArrowDebreu1954]; primary PDF
unverified). -/
def aggregateProduction (E : ProductionEconomy I J G) : Set (G → ℝ) :=
  {v | ∃ y : J → G → ℝ, (∀ j, y j ∈ E.productionSet j) ∧ v = totalProduction y}

@[simp] theorem mem_aggregateProduction {E : ProductionEconomy I J G} {v : G → ℝ} :
    v ∈ E.aggregateProduction ↔
      ∃ y : J → G → ℝ, (∀ j, y j ∈ E.productionSet j) ∧ v = totalProduction y :=
  Iff.rfl

/-- Consumption bundles attainable for consumer `i` in some feasible allocation `(x, y)`
([ArrowDebreu1954]; primary PDF unverified). -/
def attainableConsumption (E : ProductionEconomy I J G) (i : I) : Set (G → ℝ) :=
  {b | ∃ (x : I → G → ℝ) (y : J → G → ℝ), E.IsFeasibleAllocation x y ∧ x i = b}

@[simp] theorem mem_attainableConsumption {E : ProductionEconomy I J G} {i : I} {b : G → ℝ} :
    b ∈ E.attainableConsumption i ↔
      ∃ (x : I → G → ℝ) (y : J → G → ℝ), E.IsFeasibleAllocation x y ∧ x i = b :=
  Iff.rfl

/-- Production plans attainable for firm `j` in some feasible allocation `(x, y)`
([ArrowDebreu1954]; primary PDF unverified). -/
def attainableProduction (E : ProductionEconomy I J G) (j : J) : Set (G → ℝ) :=
  {b | ∃ (x : I → G → ℝ) (y : J → G → ℝ), E.IsFeasibleAllocation x y ∧ y j = b}

@[simp] theorem mem_attainableProduction {E : ProductionEconomy I J G} {j : J} {b : G → ℝ} :
    b ∈ E.attainableProduction j ↔
      ∃ (x : I → G → ℝ) (y : J → G → ℝ), E.IsFeasibleAllocation x y ∧ y j = b :=
  Iff.rfl

/-- Boundedness of attainable production plans under Arrow–Debreu production and consumption-bound
assumptions ([ArrowDebreu1954]; primary PDF unverified). -/
theorem isBounded_attainableProduction [Finite G] (E : ProductionEconomy I J G)
    (hY_closed : ∀ j, IsClosed (E.productionSet j))
    (hY_conv : ∀ j, Convex ℝ (E.productionSet j))
    (hY_zero : ∀ j, (0 : G → ℝ) ∈ E.productionSet j)
    (hY_noFree : ∀ v ∈ E.aggregateProduction, (∀ g, 0 ≤ v g) → v = 0)
    (hY_irrev : ∀ v ∈ E.aggregateProduction, (-v) ∈ E.aggregateProduction → v = 0)
    (hX_bddBelow : ∀ i, ∃ lb : G → ℝ, ∀ x ∈ E.consumptionSet i, ∀ g, lb g ≤ x g)
    (j₀ : J) : Bornology.IsBounded (E.attainableProduction j₀) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  by_contra h_unbdd
  rw [Metric.isBounded_iff_subset_closedBall (0 : G → ℝ)] at h_unbdd
  push Not at h_unbdd
  have hseq_raw : ∀ n : ℕ, ∃ (x : I → G → ℝ) (y : J → G → ℝ),
      E.IsFeasibleAllocation x y ∧ (n : ℝ) + 1 < ‖y j₀‖ := fun n => by
    obtain ⟨_, ⟨x, y, hfeas, rfl⟩, hr_far⟩ := Set.not_subset.mp (h_unbdd ((n : ℝ) + 1))
    exact ⟨x, y, hfeas, by simpa [Metric.mem_closedBall, dist_zero_right] using hr_far⟩
  choose x y hfeas hnorm using hseq_raw
  choose lb hlb using hX_bddBelow
  let μ : ℕ → ℝ := fun n => ‖y n‖
  have hμ_gt : ∀ n : ℕ, (n : ℝ) + 1 < μ n := fun n =>
    (hnorm n).trans_le (norm_le_pi_norm (y n) j₀)
  have hμ_pos : ∀ n : ℕ, 0 < μ n := fun n => lt_trans (by positivity) (hμ_gt n)
  have hμ_ge_one : ∀ n : ℕ, 1 ≤ μ n := fun n =>
    (le_add_of_nonneg_left (Nat.cast_nonneg n)).trans (hμ_gt n).le
  let w : ℕ → (J → G → ℝ) := fun n => (μ n)⁻¹ • y n
  have hw_sphere : ∀ n : ℕ, w n ∈ Metric.sphere (0 : J → G → ℝ) 1 := fun n => by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hμ_pos n)), inv_mul_cancel₀ (hμ_pos n).ne']
  have hw_memY : ∀ n j, w n j ∈ E.productionSet j := fun n j => by
    simpa [w, Pi.smul_apply] using hY_conv j ((hfeas n).2.1 j) (hY_zero j)
      (inv_pos.mpr (hμ_pos n)).le (sub_nonneg.mpr (inv_le_one_of_one_le₀ (hμ_ge_one n))) (by ring)
  obtain ⟨w₀, hw₀_sphere, φ, hφ, hw₀_lim⟩ :=
    (isCompact_sphere (0 : J → G → ℝ) 1).isSeqCompact hw_sphere
  have hw₀_memY : ∀ j, w₀ j ∈ E.productionSet j := fun j =>
    (hY_closed j).mem_of_tendsto ((continuous_apply j).continuousAt.tendsto.comp hw₀_lim)
      (Eventually.of_forall fun k => hw_memY (φ k) j)
  have h_totProd_nn : ∀ g, 0 ≤ totalProduction w₀ g := fun g => by
    have hμ_tend : Tendsto (fun k => μ (φ k)) atTop atTop := tendsto_atTop_mono (fun k =>
      ((by exact_mod_cast hφ.id_le k : (k : ℝ) ≤ (φ k : ℝ)).trans (by linarith)).trans
        (hμ_gt (φ k)).le) tendsto_natCast_atTop_atTop
    have hlhs : Tendsto (fun k => ((∑ i : I, lb i g) - E.totalEndowment g) / μ (φ k))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hμ_tend
    refine le_of_tendsto_of_tendsto hlhs
      (by
        simp_rw [totalProduction_eq_sum]
        exact (continuous_finsetSum Finset.univ fun j _ =>
          (continuous_apply g).comp (continuous_apply j)).continuousAt.tendsto.comp hw₀_lim)
      (Eventually.of_forall fun k => ?_)
    have ⟨hx_k, _, hclear_k⟩ := hfeas (φ k)
    have hsum_lb := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hlb i (x (φ k) i) (hx_k i) g
    have hclear_g := E.totalSupply_eq (y (φ k)) g ▸ hclear_k g
    change _ ≤ totalProduction (w (φ k)) g
    rw [show totalProduction (w (φ k)) g = totalProduction (y (φ k)) g / μ (φ k) by
      simp only [totalProduction_eq_sum, w, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        div_eq_inv_mul]]
    exact div_le_div_of_nonneg_right (by linarith) (hμ_pos (φ k)).le
  have h_totProd_zero : totalProduction w₀ = 0 :=
    hY_noFree (totalProduction w₀) ⟨w₀, hw₀_memY, rfl⟩ h_totProd_nn
  have hw₀_zero : w₀ = 0 := by
    ext j' g
    have hpos_tot : totalProduction (Pi.single j' (w₀ j')) = w₀ j' := by
      ext k
      rw [totalProduction_eq_sum, Finset.sum_eq_single j'
        (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same]
    have hmem_pos : w₀ j' ∈ E.aggregateProduction :=
      ⟨Pi.single j' (w₀ j'), fun j => by
        rcases eq_or_ne j j' with rfl | hj
        · simp [hw₀_memY j]
        · simp [hj, hY_zero j], hpos_tot.symm⟩
    have hneg_tot : totalProduction (Function.update w₀ j' 0) = -(w₀ j') := by
      ext k
      have h0 : ∑ j : J, w₀ j k = 0 := totalProduction_eq_sum w₀ k ▸ congr_fun h_totProd_zero k
      have hadd : ∑ j : J, Function.update w₀ j' 0 j k + w₀ j' k = ∑ j : J, w₀ j k := by
        rw [← congr_fun hpos_tot k, totalProduction_eq_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by
          rcases eq_or_ne j j' with rfl | hj
          · simp
          · simp [hj]
      rw [totalProduction_eq_sum, Pi.neg_apply]
      linarith
    have hmem_neg : -(w₀ j') ∈ E.aggregateProduction :=
      ⟨Function.update w₀ j' 0, fun j => by
        rcases eq_or_ne j j' with rfl | hj
        · simp [hY_zero j]
        · simp [hj, hw₀_memY j], hneg_tot.symm⟩
    exact congr_fun (hY_irrev (w₀ j') hmem_pos hmem_neg) g
  rw [Metric.mem_sphere, dist_zero_right, hw₀_zero, norm_zero] at hw₀_sphere
  norm_num at hw₀_sphere

/-- Boundedness of attainable consumption bundles under Arrow–Debreu production and
consumption-bound assumptions ([ArrowDebreu1954]; primary PDF unverified). -/
theorem isBounded_attainableConsumption [Finite G] (E : ProductionEconomy I J G)
    (hY_closed : ∀ j, IsClosed (E.productionSet j))
    (hY_conv : ∀ j, Convex ℝ (E.productionSet j))
    (hY_zero : ∀ j, (0 : G → ℝ) ∈ E.productionSet j)
    (hY_noFree : ∀ v ∈ E.aggregateProduction, (∀ g, 0 ≤ v g) → v = 0)
    (hY_irrev : ∀ v ∈ E.aggregateProduction, (-v) ∈ E.aggregateProduction → v = 0)
    (hX_bddBelow : ∀ i, ∃ lb : G → ℝ, ∀ x ∈ E.consumptionSet i, ∀ g, lb g ≤ x g)
    (i₀ : I) : Bornology.IsBounded (E.attainableConsumption i₀) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  choose M _ hM using fun j => exists_abs_le_of_isBounded
    (E.isBounded_attainableProduction hY_closed hY_conv hY_zero hY_noFree hY_irrev hX_bddBelow j)
  choose lb hlb using hX_bddBelow
  rw [← Bornology.forall_isBounded_image_eval_iff]
  intro g
  let hi : ℝ := E.totalEndowment g + (∑ j : J, M j) - ∑ i ∈ Finset.univ.erase i₀, lb i g
  refine (isCompact_Icc (a := lb i₀ g) (b := hi)).isBounded.subset ?_
  rintro _ ⟨b, ⟨x, y, hfeas, rfl⟩, rfl⟩
  have ⟨hx_mem, _, hclear⟩ := hfeas
  refine ⟨hlb i₀ (x i₀) (hx_mem i₀) g, ?_⟩
  have hsplit : ∑ i : I, x i g = x i₀ g + ∑ i ∈ Finset.univ.erase i₀, x i g :=
    (Finset.add_sum_erase Finset.univ (fun i => x i g) (Finset.mem_univ i₀)).symm
  have hsum_lb : ∑ i ∈ Finset.univ.erase i₀, lb i g ≤
      ∑ i ∈ Finset.univ.erase i₀, x i g :=
    Finset.sum_le_sum fun i _ => hlb i (x i) (hx_mem i) g
  have hy_le : ∀ j : J, y j g ≤ M j := fun j =>
    (le_abs_self (y j g)).trans (hM j (y j) ⟨x, y, hfeas, rfl⟩ g)
  have hprod_le : totalProduction y g ≤ ∑ j : J, M j := by
    rw [totalProduction_eq_sum]
    exact Finset.sum_le_sum fun j _ => hy_le j
  have hclear_g : ∑ i : I, x i g ≤ E.totalEndowment g + totalProduction y g :=
    E.totalSupply_eq y g ▸ hclear g
  dsimp [hi]
  linarith

end Attainability

section PreferenceAndTruncationHelpers

/-- Under convexity of `X` and continuity of `u` on `X`, strict-improvement convex preferences
(`Arrow–Debreu III.c`; [ArrowDebreu1954], primary PDF unverified) imply quasiconcavity of `u` on
`X`. -/
private lemma quasiconcaveOn_of_continuousOn_of_convexPref {E : Type*} [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {X : Set E} {u : E → ℝ} (hX_conv : Convex ℝ X) (hu_cont : ContinuousOn u X)
    (hu_conv : ∀ ⦃x y : E⦄, x ∈ X → y ∈ X → u y < u x →
      ∀ ⦃t : ℝ⦄, 0 < t → t < 1 → u y < u (t • x + (1 - t) • y)) :
    QuasiconcaveOn ℝ X u := by
  intro c x hx y hy a b ha hb hab
  wlog hxy : u y ≤ u x generalizing x y a b
  · simpa only [add_comm (a • x) (b • y)] using
      this hy hx hb ha (add_comm a b ▸ hab) (le_of_not_ge hxy)
  refine ⟨hX_conv hx.1 hy.1 ha hb hab, ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simpa using hy.2
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [add_zero] at hab
    subst hab
    simpa using hx.2
  obtain rfl : b = 1 - a := by linarith
  rcases lt_or_eq_of_le hxy with hgt | heq
  · exact le_trans hy.2 (hu_conv hx.1 hy.1 hgt ha_pos (sub_pos.mp hb_pos)).le
  · by_contra! hz_lt
    set z : E := a • x + (1 - a) • y
    have hzX : z ∈ X := hX_conv hx.1 hy.1 ha hb hab
    have hzx : u z < u x := lt_of_lt_of_le hz_lt hx.2
    set γ : ℝ → E := fun s => s • x + (1 - s) • z
    have hγ_cont : Continuous γ := (continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)
    have hγ_mem : MapsTo γ (Icc (0 : ℝ) 1) X := fun s hs =>
      hX_conv hx.1 hzX hs.1 (sub_nonneg.mpr hs.2) (by ring)
    have hγ0 : γ 0 = z := by simp [γ]
    have hγ_u : ContinuousWithinAt (u ∘ γ) (Icc (0 : ℝ) 1) 0 :=
      (hγ0 ▸ hu_cont z hzX).comp hγ_cont.continuousWithinAt hγ_mem
    have hnhds_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 0 := nhdsWithin_le_iff.mpr
      (mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, zero_lt_one, fun _ hs => ⟨hs.2.le, hs.1.le⟩⟩)
    have hzx0 : (u ∘ γ) 0 < u x := by simpa [hγ0] using hzx
    have h_icc : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0, u (γ s) < u x := hγ_u (isOpen_Iio.mem_nhds hzx0)
    have h_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s < 1 ∧ u (γ s) < u x :=
      Eventually.and self_mem_nhdsWithin <|
        Eventually.and (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds zero_lt_one)) <|
          h_icc.filter_mono hnhds_le
    obtain ⟨s, hs_pos, hs_lt, huγs_lt⟩ := h_ev.exists
    set p : ℝ := s + (1 - s) * a
    have hp_gt : a < p := by nlinarith
    have hp_pos : 0 < p := lt_trans ha_pos hp_gt
    set t : ℝ := a / p
    have hγs_eq : γ s = p • x + (1 - p) • y := by
      dsimp [γ, z, p]
      rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul,
        show (1 - s) * (1 - a) = 1 - (s + (1 - s) * a) by ring]
    have hz_comb : (1 - t) • y + (1 - (1 - t)) • γ s = z := by
      have htx : t * p = a := div_mul_cancel₀ a hp_pos.ne'
      rw [sub_sub_cancel, hγs_eq, smul_add, smul_smul, smul_smul, ← add_assoc,
        add_comm ((1 - t) • y), add_assoc, ← add_smul, htx,
        show (1 - t) + t * (1 - p) = 1 - a by rw [mul_sub, mul_one, htx]; ring]
    have hlt_z : u (γ s) < u z := hz_comb ▸ hu_conv hy.1 (hγ_mem ⟨hs_pos.le, hs_lt.le⟩)
      (heq ▸ huγs_lt) (sub_pos.mpr ((div_lt_one hp_pos).mpr hp_gt))
      (sub_lt_self 1 (div_pos ha_pos hp_pos))
    exact lt_irrefl _ (hlt_z.trans (hu_conv hx.1 hzX hzx hs_pos hs_lt))

/-- Under convexity of `X`, nonsaturation and strict improvement convex preferences imply
`IsLocallyNonsatiatedOn X u` ([ArrowDebreu1954]; primary PDF unverified). -/
private lemma isLocallyNonsatiatedOn_of_nonsatiated_of_convexPref {G : Type*} [Finite G]
    {X : Set (G → ℝ)} {u : (G → ℝ) → ℝ} (hX_conv : Convex ℝ X)
    (hu_nonsat : ∀ x ∈ X, ∃ x' ∈ X, u x < u x')
    (hu_conv : ∀ ⦃x y : G → ℝ⦄, x ∈ X → y ∈ X → u y < u x →
      ∀ ⦃t : ℝ⦄, 0 < t → t < 1 → u y < u (t • x + (1 - t) • y)) :
    IsLocallyNonsatiatedOn X u := by
  let _ : Fintype G := Fintype.ofFinite G
  intro b hb ε hε
  obtain ⟨b', hb'_mem, hlt⟩ := hu_nonsat b hb
  let t : ℝ := min (1 / 2) (ε / (2 * (‖b' - b‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let z : G → ℝ := t • b' + (1 - t) • b
  refine ⟨z, hX_conv hb'_mem hb ht_pos.le (sub_nonneg.mpr ht_lt.le) (by ring), ?_,
    hu_conv hb'_mem hb hlt ht_pos ht_lt⟩
  intro g
  have hdiff : z - b = t • (b' - b) := by
    ext k
    simp only [z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hle_norm : |z g - b g| ≤ ‖z - b‖ := by
    simpa [Pi.sub_apply] using norm_le_pi_norm (z - b) g
  have hnorm_lt : ‖z - b‖ < ε := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hprod : t * (2 * (‖b' - b‖ + 1)) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [norm_nonneg (b' - b)]
  exact hle_norm.trans_lt hnorm_lt

/-- Moving a small step from an interior point `v` of `Set.Icc (-B) B` toward any `w` stays
inside `Set.Icc (-B) B`. -/
private lemma exists_convex_comb_mem_Icc_of_abs_lt {G : Type*} [Finite G]
    {B : ℝ} {v w : G → ℝ} (hv : ∀ g, |v g| < B) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t • w + (1 - t) • v ∈ Icc (fun _ : G => -B) (fun _ : G => B) := by
  have hcont : Continuous fun t : ℝ => t • w + (1 - t) • v :=
    (continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)
  have h_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < t ∧ t < 1 ∧ ∀ g, |(t • w + (1 - t) • v) g| < B :=
    Eventually.and self_mem_nhdsWithin <|
      Eventually.and (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds zero_lt_one)) <|
        Filter.eventually_all.mpr fun g => nhdsWithin_le_nhds <|
          (((continuous_apply g).comp hcont).abs).continuousAt.tendsto
            (isOpen_Iio.mem_nhds (by simpa using hv g))
  obtain ⟨t, ht_pos, ht_lt, hcomb⟩ := h_ev.exists
  exact ⟨t, ht_pos, ht_lt, fun g => (abs_lt.mp (hcomb g)).1.le,
    fun g => (abs_lt.mp (hcomb g)).2.le⟩

end PreferenceAndTruncationHelpers

section Existence

private lemma continuous_productionExcessDemand {I J G : Type*} [Fintype I] [Fintype J]
    (E : ProductionEconomy I J G) :
    Continuous fun xy : (I → G → ℝ) × (J → G → ℝ) => E.excessDemand xy.1 xy.2 := by
  refine continuous_pi fun g => ?_
  have hx : Continuous fun xy : (I → G → ℝ) × (J → G → ℝ) => ∑ i : I, xy.1 i g :=
    continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply g).comp ((continuous_apply i).comp continuous_fst)
  have hy : Continuous fun xy : (I → G → ℝ) × (J → G → ℝ) => totalProduction xy.2 g := by
    simp_rw [totalProduction_eq_sum]
    exact continuous_finsetSum Finset.univ fun j _ =>
      (continuous_apply g).comp ((continuous_apply j).comp continuous_snd)
  simp_rw [E.excessDemand_eq, E.totalSupply_eq]
  exact hx.sub (continuous_const.add hy)

/-- Aggregate excess-demand correspondence generated by truncated consumer demands `DT` and
truncated firm supplies `ST`. -/
private def truncatedExcessDemand {I J G : Type*} [Fintype I] [Fintype J]
    (E : ProductionEconomy I J G) (DT : I → (G → ℝ) → Set (G → ℝ))
    (ST : J → (G → ℝ) → Set (G → ℝ)) (p : G → ℝ) : Set (G → ℝ) :=
  (fun xy : (I → G → ℝ) × (J → G → ℝ) => E.excessDemand xy.1 xy.2) ''
    ((univ.pi fun i => DT i p) ×ˢ (univ.pi fun j => ST j p))

/-- Truncation removal for firm `j`: a truncated profit maximizer strictly inside `[-B, B]^G`
maximizes profit on the full convex production set `E.productionSet j`. -/
private lemma mem_supplySet_of_mem_truncatedSupply {I J G : Type*} [Fintype I] [Fintype G]
    (E : ProductionEconomy I J G) {B : ℝ} {p yj : G → ℝ} {j : J}
    (hY_conv : Convex ℝ (E.productionSet j))
    (hy_sup : yj ∈ Cslib.Berge.argmaxSet
      (fun _ => E.productionSet j ∩ Icc (fun _ : G => -B) (fun _ : G => B)) expenditure p)
    (hy_lt : ∀ g, |yj g| < B) : yj ∈ E.supplySet p j := by
  refine E.mem_supplySet.mpr ⟨hy_sup.1.1, fun y' hy' => ?_⟩
  by_contra! hlt
  obtain ⟨t, ht_pos, ht_lt, hcomb_C⟩ := exists_convex_comb_mem_Icc_of_abs_lt (w := y') hy_lt
  have hcomb_Y : t • y' + (1 - t) • yj ∈
      E.productionSet j ∩ Icc (fun _ : G => -B) (fun _ : G => B) :=
    ⟨hY_conv hy' hy_sup.1.1 ht_pos.le (sub_nonneg.mpr ht_lt.le) (by ring), hcomb_C⟩
  have hprofit_lt : expenditure p yj < expenditure p (t • y' + (1 - t) • yj) := by
    rw [expenditure_add, expenditure_smul_right, expenditure_smul_right]
    nlinarith
  exact lt_irrefl _ (hprofit_lt.trans_le (hy_sup.2 _ hcomb_Y))

/-- Truncation removal for consumer `i`: a truncated utility maximizer strictly inside
`[-B, B]^G` maximizes utility on the full convex consumption set `E.consumptionSet i` under
strict-improvement convex preferences (`III.c`). -/
private lemma mem_demandSet_of_mem_truncatedDemand {I J G : Type*} [Fintype I] [Fintype J]
    [Fintype G] (E : ProductionEconomy I J G) {B : ℝ} {m : (G → ℝ) → ℝ}
    {p : G → ℝ} {y : J → G → ℝ} {x : G → ℝ} {i : I}
    (hX_conv : Convex ℝ (E.consumptionSet i))
    (hu_conv : ∀ ⦃a b : G → ℝ⦄, a ∈ E.consumptionSet i → b ∈ E.consumptionSet i →
      E.utility i b < E.utility i a →
      ∀ ⦃t : ℝ⦄, 0 < t → t < 1 → E.utility i b < E.utility i (t • a + (1 - t) • b))
    (hx_dem : x ∈ truncatedDemand
      (E.consumptionSet i ∩ Icc (fun _ : G => -B) (fun _ : G => B)) m (E.utility i) p)
    (hm_eq : m p = E.income p y i) (hx_lt : ∀ g, |x g| < B) :
    x ∈ E.demandSet p y i := by
  have hx_bud : E.IsBudgetFeasible p y i x := ⟨hx_dem.1.1.1, hm_eq ▸ hx_dem.1.2⟩
  refine E.mem_demandSet.mpr (Market.mem_demandSetOn.mpr ⟨hx_bud, fun x' hx' => ?_⟩)
  by_contra! hlt
  obtain ⟨t, ht_pos, ht_lt, hcomb_C⟩ := exists_convex_comb_mem_Icc_of_abs_lt (w := x') hx_lt
  exact lt_irrefl _ ((hu_conv hx'.1 hx_bud.1 hlt ht_pos ht_lt).trans_le
    (hx_dem.2 _ ⟨⟨hX_conv hx'.1 hx_bud.1 ht_pos.le (sub_nonneg.mpr ht_lt.le) (by ring), hcomb_C⟩,
      hm_eq ▸ expenditure_convex_comb_le hx'.2 hx_bud.2 ht_pos.le
        (sub_nonneg.mpr ht_lt.le) (by ring)⟩))

private lemma convex_argmaxSet_expenditure {G : Type*} [Fintype G] {K : Set (G → ℝ)}
    (hK_conv : Convex ℝ K) (p : G → ℝ) :
    Convex ℝ (Cslib.Berge.argmaxSet (fun _ => K) expenditure p) :=
  fun _ hy₁ _ hy₂ a b ha hb hab => by
    refine ⟨hK_conv hy₁.1 hy₂.1 ha hb hab, fun z hz => ?_⟩
    rw [expenditure_add, expenditure_smul_right, expenditure_smul_right]
    linarith [mul_le_mul_of_nonneg_left (hy₁.2 z hz) ha,
      mul_le_mul_of_nonneg_left (hy₂.2 z hz) hb,
      show a * expenditure p z + b * expenditure p z = expenditure p z by
        rw [← add_mul, hab, one_mul]]

private lemma truncatedSupply_uhc {G : Type*} [Fintype G] {K : Set (G → ℝ)}
    (hK_comp : IsCompact K) (hK_zero : (0 : G → ℝ) ∈ K) :
    UpperHemicontinuousOn (Cslib.Berge.argmaxSet (fun _ => K) expenditure) (priceSimplex G) :=
  Cslib.Berge.upperHemicontinuousOn_argmaxSet (fun _ _ => ⟨0, hK_zero⟩) (fun _ _ => hK_comp)
    UpperHemicontinuousOn.const LowerHemicontinuousOn.const continuous_expenditure.continuousOn

private lemma truncatedProfit_continuousOn {G : Type*} [Fintype G] {K : Set (G → ℝ)}
    (hK_comp : IsCompact K) (hK_zero : (0 : G → ℝ) ∈ K) :
    ContinuousOn (Cslib.Berge.maxValue (fun _ => K) expenditure) (priceSimplex G) :=
  Cslib.Berge.continuousOn_maxValue (fun _ _ => ⟨0, hK_zero⟩) (fun _ _ => hK_comp)
    UpperHemicontinuousOn.const LowerHemicontinuousOn.const continuous_expenditure.continuousOn

private lemma truncatedProfit_nonneg {G : Type*} [Fintype G] {K : Set (G → ℝ)}
    (hK_comp : IsCompact K) (hK_zero : (0 : G → ℝ) ∈ K) (p : G → ℝ) :
    0 ≤ Cslib.Berge.maxValue (fun _ => K) expenditure p := by
  simpa [expenditure_zero_right] using Cslib.Berge.le_maxValue_of_mem (Γ := fun _ => K)
    (u := expenditure) hK_comp (continuous_expenditure_right p).continuousOn hK_zero

private lemma expenditure_lt_of_forall_lt {G : Type*} [Fintype G] {x ω p : G → ℝ}
    (hp : p ∈ priceSimplex G) (hlt : ∀ g, x g < ω g) : expenditure p x < expenditure p ω := by
  obtain ⟨g₀, hpg₀⟩ := exists_pos_of_mem_priceSimplex hp
  rw [← sub_pos, ← expenditure_sub, expenditure_eq_sum]
  exact Finset.sum_pos' (fun g _ => mul_nonneg (hp.1 g) (sub_nonneg.mpr (hlt g).le))
    ⟨g₀, Finset.mem_univ g₀, mul_pos hpg₀ (sub_pos.mpr (hlt g₀))⟩

private lemma truncatedExcessDemand_convex {I J G : Type*} [Fintype I] [Fintype J]
    (E : ProductionEconomy I J G) {DT : I → (G → ℝ) → Set (G → ℝ)}
    {ST : J → (G → ℝ) → Set (G → ℝ)} (hDT_conv : ∀ i p, Convex ℝ (DT i p))
    (hST_conv : ∀ j p, Convex ℝ (ST j p)) (p : G → ℝ) :
    Convex ℝ (E.truncatedExcessDemand DT ST p) := by
  rintro _ ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, rfl⟩ _ ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, rfl⟩ a b ha hb hab
  refine ⟨(a • x₁ + b • x₂, a • y₁ + b • y₂),
    ⟨fun i _ => hDT_conv i p (hx₁ i trivial) (hx₂ i trivial) ha hb hab,
     fun j _ => hST_conv j p (hy₁ j trivial) (hy₂ j trivial) ha hb hab⟩, ?_⟩
  ext g
  simp only [E.excessDemand_eq, E.totalSupply_eq, totalProduction_eq_sum, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [show a * E.totalEndowment g + b * E.totalEndowment g = E.totalEndowment g by
    rw [← add_mul, hab, one_mul]]

private lemma truncatedExcessDemand_uhc {I J G : Type*} [Fintype I] [Fintype J] [Fintype G]
    (E : ProductionEconomy I J G) {DT : I → (G → ℝ) → Set (G → ℝ)}
    {ST : J → (G → ℝ) → Set (G → ℝ)}
    (hDT_comp : ∀ i p, IsCompact (DT i p)) (hST_comp : ∀ j p, IsCompact (ST j p))
    (hDT_uhc : ∀ i, UpperHemicontinuousOn (DT i) (priceSimplex G))
    (hST_uhc : ∀ j, UpperHemicontinuousOn (ST j) (priceSimplex G)) :
    UpperHemicontinuousOn (E.truncatedExcessDemand DT ST) (priceSimplex G) := by
  have hDT_pi : UpperHemicontinuousOn (fun p => univ.pi fun i => DT i p) (priceSimplex G) :=
    Cslib.Berge.upperHemicontinuousOn_pi (F := DT) (fun i p _ => hDT_comp i p) hDT_uhc
  have hST_pi : UpperHemicontinuousOn (fun p => univ.pi fun j => ST j p) (priceSimplex G) :=
    Cslib.Berge.upperHemicontinuousOn_pi (F := ST) (fun j p _ => hST_comp j p) hST_uhc
  have hProd : UpperHemicontinuousOn
      (fun p => (univ.pi fun i => DT i p) ×ˢ (univ.pi fun j => ST j p)) (priceSimplex G) :=
    Cslib.Berge.upperHemicontinuousOn_prod
      (F := fun p => univ.pi fun i => DT i p) (G := fun p => univ.pi fun j => ST j p)
      (fun p _ => isCompact_univ_pi fun i => hDT_comp i p)
      (fun p _ => isCompact_univ_pi fun j => hST_comp j p) hDT_pi hST_pi
  exact Cslib.Berge.upperHemicontinuousOn_image
    (F := fun p => (univ.pi fun i => DT i p) ×ˢ (univ.pi fun j => ST j p))
    hProd E.continuous_productionExcessDemand

/-- **Arrow–Debreu First Existence Theorem** ([ArrowDebreu1954]; primary PDF unverified):
every private-ownership production economy `ProductionEconomy I J G` with closed convex production
sets containing `0`, no free production, irreversibility, closed convex consumption sets bounded
below, continuous nonsatiated utilities with strict-improvement convex preferences, and endowments
strictly above some feasible consumption bundle for every consumer admits a competitive equilibrium
`(x, y, p)` with `p ∈ priceSimplex G`. -/
theorem exists_isCompetitiveEquilibrium {I J G : Type*} [Fintype I] [Fintype J] [Fintype G]
    [Nonempty G] (E : ProductionEconomy I J G)
    (hY_closed : ∀ j, IsClosed (E.productionSet j))
    (hY_conv : ∀ j, Convex ℝ (E.productionSet j))
    (hY_zero : ∀ j, (0 : G → ℝ) ∈ E.productionSet j)
    (hY_noFree : ∀ v ∈ E.aggregateProduction, (∀ g, 0 ≤ v g) → v = 0)
    (hY_irrev : ∀ v ∈ E.aggregateProduction, (-v) ∈ E.aggregateProduction → v = 0)
    (hX_closed : ∀ i, IsClosed (E.consumptionSet i))
    (hX_conv : ∀ i, Convex ℝ (E.consumptionSet i))
    (hX_bddBelow : ∀ i, ∃ lb : G → ℝ, ∀ x ∈ E.consumptionSet i, ∀ g, lb g ≤ x g)
    (hu_cont : ∀ i, ContinuousOn (E.utility i) (E.consumptionSet i))
    (hu_nonsat : ∀ i, ∀ x ∈ E.consumptionSet i,
      ∃ x' ∈ E.consumptionSet i, E.utility i x < E.utility i x')
    (hu_conv : ∀ i, ∀ ⦃x y : G → ℝ⦄, x ∈ E.consumptionSet i → y ∈ E.consumptionSet i →
      E.utility i y < E.utility i x →
      ∀ ⦃t : ℝ⦄, 0 < t → t < 1 → E.utility i y < E.utility i (t • x + (1 - t) • y))
    (h_interior : ∀ i, ∃ x₀ ∈ E.consumptionSet i, ∀ g, x₀ g < E.endowment i g) :
    ∃ (x : I → G → ℝ) (y : J → G → ℝ) (p : G → ℝ),
      p ∈ priceSimplex G ∧ E.IsCompetitiveEquilibrium x y p := by
  -- Step 1: Choose interior baseline consumption `x₀` and strictly enclosing cube `C = [-B, B]^G`.
  choose x₀ hx₀_mem hx₀_lt using h_interior
  have hfeas₀ : E.IsFeasibleAllocation x₀ (fun _ _ => 0) := by
    refine ⟨hx₀_mem, fun j => hY_zero j, fun g => ?_⟩
    rw [E.totalSupply_eq, E.totalEndowment_eq_sum, totalProduction_eq_sum]
    simp only [Finset.sum_const_zero, add_zero]
    exact Finset.sum_le_sum fun i _ => (hx₀_lt i g).le
  choose MX hMX_nn hMX using fun i => exists_abs_le_of_isBounded
    (E.isBounded_attainableConsumption hY_closed hY_conv hY_zero hY_noFree hY_irrev hX_bddBelow i)
  choose MY hMY_nn hMY using fun j => exists_abs_le_of_isBounded
    (E.isBounded_attainableProduction hY_closed hY_conv hY_zero hY_noFree hY_irrev hX_bddBelow j)
  let B : ℝ := 1 + (∑ i : I, MX i) + ∑ j : J, MY j
  have hB_pos : 0 < B := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => hMX_nn i)) (Finset.sum_nonneg fun j _ => hMY_nn j)
  have hB_gtX : ∀ i, ∀ b ∈ E.attainableConsumption i, ∀ g, |b g| < B := fun i b hb g => by
    dsimp [B]
    linarith [hMX i b hb g, Finset.single_le_sum (fun k _ => hMX_nn k) (Finset.mem_univ i),
      Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => hMY_nn j]
  have hB_gtY : ∀ j, ∀ b ∈ E.attainableProduction j, ∀ g, |b g| < B := fun j b hb g => by
    dsimp [B]
    linarith [hMY j b hb g, Finset.single_le_sum (fun k _ => hMY_nn k) (Finset.mem_univ j),
      Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => hMX_nn i]
  let C : Set (G → ℝ) := Icc (fun _ : G => -B) (fun _ : G => B)
  have hx₀_att : ∀ i, x₀ i ∈ E.attainableConsumption i := fun i => ⟨x₀, fun _ _ => 0, hfeas₀, rfl⟩
  let XT : I → Set (G → ℝ) := fun i => E.consumptionSet i ∩ C
  let YT : J → Set (G → ℝ) := fun j => E.productionSet j ∩ C
  have hx₀_XT : ∀ i, x₀ i ∈ XT i := fun i => ⟨hx₀_mem i,
    fun g => (abs_lt.mp (hB_gtX i (x₀ i) (hx₀_att i) g)).1.le,
    fun g => (abs_lt.mp (hB_gtX i (x₀ i) (hx₀_att i) g)).2.le⟩
  have hXT_comp : ∀ i, IsCompact (XT i) := fun i => isCompact_Icc.inter_left (hX_closed i)
  have hXT_conv : ∀ i, Convex ℝ (XT i) := fun i => (hX_conv i).inter (convex_Icc _ _)
  have hYT_comp : ∀ j, IsCompact (YT j) := fun j => isCompact_Icc.inter_left (hY_closed j)
  have hYT_zero : ∀ j, (0 : G → ℝ) ∈ YT j := fun j =>
    ⟨hY_zero j, fun _ => neg_nonpos.mpr hB_pos.le, fun _ => hB_pos.le⟩
  -- Step 2: Truncated supply `ST`, profit `piT`, wealth `mT`, and demand `DT`.
  let ST : J → (G → ℝ) → Set (G → ℝ) := fun j => Cslib.Berge.argmaxSet (fun _ => YT j) expenditure
  let piT : J → (G → ℝ) → ℝ := fun j => Cslib.Berge.maxValue (fun _ => YT j) expenditure
  let mT : I → (G → ℝ) → ℝ := fun i p =>
    expenditure p (E.endowment i) + ∑ j : J, E.share i j * piT j p
  have hmT_cont : ∀ i, ContinuousOn (mT i) (priceSimplex G) := fun i =>
    (continuous_expenditure_left (E.endowment i)).continuousOn.add (continuousOn_finsetSum
      Finset.univ fun j _ => continuousOn_const.mul (truncatedProfit_continuousOn (hYT_comp j)
        (hYT_zero j)))
  have hx₀_strict : ∀ i, ∀ p ∈ priceSimplex G, expenditure p (x₀ i) < mT i p := fun i p hp =>
    (expenditure_lt_of_forall_lt hp (hx₀_lt i)).trans_le (le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ => mul_nonneg (E.share_nonneg i j)
        (truncatedProfit_nonneg (hYT_comp j) (hYT_zero j) p)))
  let DT : I → (G → ℝ) → Set (G → ℝ) := fun i => truncatedDemand (XT i) (mT i) (E.utility i)
  have hqc : ∀ i, QuasiconcaveOn ℝ (E.consumptionSet i) (E.utility i) := fun i =>
    quasiconcaveOn_of_continuousOn_of_convexPref (hX_conv i) (hu_cont i) (hu_conv i)
  -- Step 3: Apply set-valued GND to the truncated excess-demand correspondence `Z`.
  let Z := E.truncatedExcessDemand DT ST
  have hDT_comp : ∀ i p, IsCompact (DT i p) := fun i p =>
    truncatedDemand_isCompact Set.inter_subset_left (hXT_comp i) (hu_cont i) (mT i) p
  have hST_comp : ∀ j p, IsCompact (ST j p) := fun j p =>
    Cslib.Berge.argmaxSet_isCompact (hYT_comp j) (continuous_expenditure_right p).continuousOn
  have hZ_ne : ∀ p ∈ priceSimplex G, (Z p).Nonempty := fun p hp => by
    choose x hx using fun i => truncatedDemand_nonempty Set.inter_subset_left (hXT_comp i)
      (hu_cont i) ⟨x₀ i, hx₀_XT i, (hx₀_strict i p hp).le⟩
    choose y hy using fun j => Cslib.Berge.argmaxSet_nonempty (Γ := fun _ => YT j)
      (u := expenditure) ⟨0, hYT_zero j⟩ (hYT_comp j)
      (continuous_expenditure_right p).continuousOn
    exact ⟨_, ⟨x, y⟩, ⟨fun i _ => hx i, fun j _ => hy j⟩, rfl⟩
  have hZ_comp : ∀ p ∈ priceSimplex G, IsCompact (Z p) := fun p _ =>
    ((isCompact_univ_pi fun i => hDT_comp i p).prod
      (isCompact_univ_pi fun j => hST_comp j p)).image E.continuous_productionExcessDemand
  have hZ_conv : ∀ p ∈ priceSimplex G, Convex ℝ (Z p) := fun p _ =>
    E.truncatedExcessDemand_convex (DT := DT) (ST := ST)
      (fun i p => truncatedDemand_convex Set.inter_subset_left (hXT_conv i) (hqc i) (mT i) p)
      (fun j p => convex_argmaxSet_expenditure ((hY_conv j).inter (convex_Icc _ _)) p) p
  have hZ_uhc : UpperHemicontinuousOn Z (priceSimplex G) := E.truncatedExcessDemand_uhc
    (DT := DT) (ST := ST) hDT_comp hST_comp
    (fun i => truncatedDemand_upperHemicontinuousOn Set.inter_subset_left (hXT_comp i)
      (hXT_conv i) (hu_cont i) (hmT_cont i) (hx₀_XT i) (hx₀_strict i))
    (fun j => truncatedSupply_uhc (hYT_comp j) (hYT_zero j))
  have hpi_eq : ∀ {p} {y : J → G → ℝ}, (∀ j, y j ∈ ST j p) →
      ∀ j, piT j p = expenditure p (y j) := fun hy j =>
    (Cslib.Berge.maxValue_eq_of_mem_argmaxSet (hy j)).symm
  have hZ_walras : ∀ p ∈ priceSimplex G, ∀ z ∈ Z p, expenditure p z ≤ 0 := by
    rintro p _ _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    refine E.expenditure_excessDemand_le_zero fun i => ⟨(hx i trivial).1.1.1, ?_⟩
    simpa [mT, E.income_eq, hpi_eq fun j => hy j trivial] using (hx i trivial).1.2
  obtain ⟨p, hp_simplex, z, ⟨⟨x, y⟩, ⟨hx_dem, hy_sup⟩, rfl⟩, hclear⟩ :=
    exists_excessDemand_le_zero_of_upperHemicontinuousOn hZ_ne hZ_comp hZ_conv hZ_uhc hZ_walras
  -- Step 4: Remove cube truncation and conclude via local nonsatiation.
  have hfeas : E.IsFeasibleAllocation x y :=
    ⟨fun i => (hx_dem i trivial).1.1.1, fun j => (hy_sup j trivial).1.1,
      fun g => sub_nonpos.mp (E.excessDemand_eq x y g ▸ hclear g)⟩
  exact ⟨x, y, p, hp_simplex, IsCompetitiveEquilibrium.of_locallyNonsatiated
    (fun i => isLocallyNonsatiatedOn_of_nonsatiated_of_convexPref (hX_conv i) (hu_nonsat i)
      (hu_conv i))
    hp_simplex.1
    (fun j => mem_supplySet_of_mem_truncatedSupply E (hY_conv j) (hy_sup j trivial)
      (hB_gtY j (y j) ⟨x, y, hfeas, rfl⟩))
    (fun i => mem_demandSet_of_mem_truncatedDemand E (hX_conv i) (hu_conv i) (hx_dem i trivial)
      (by simp [mT, E.income_eq, hpi_eq fun j => hy_sup j trivial])
      (hB_gtX i (x i) ⟨x, y, hfeas, rfl⟩))
    hclear⟩

end Existence

end ProductionEconomy

end Cslib.GameTheory.Market
