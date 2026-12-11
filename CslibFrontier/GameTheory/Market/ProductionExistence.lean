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
  `X_i` (via the intermediate value theorem when `u_i x = u_i y`), convex upper hemicontinuous
  truncated demand `DT_i`, and truncation removal. Together with nonsaturation (`III.b`), `III.c`
  and convexity of `X_i` imply `IsLocallyNonsatiatedOn X_i u_i`, yielding Walras's law and
  complementary slackness.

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
  rw [← Bornology.forall_isBounded_image_eval_iff] at h_unbdd
  push Not at h_unbdd
  obtain ⟨g₀, hg₀_unbdd⟩ := h_unbdd
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)] at hg₀_unbdd
  push Not at hg₀_unbdd
  have hseq_raw : ∀ n : ℕ, ∃ (x : I → G → ℝ) (y : J → G → ℝ),
      E.IsFeasibleAllocation x y ∧ (n : ℝ) + 1 < ‖y j₀‖ := fun n => by
    obtain ⟨_, ⟨b, ⟨x, y, hfeas, rfl⟩, rfl⟩, hr_far⟩ :=
      Set.not_subset.mp (hg₀_unbdd ((n : ℝ) + 1))
    have hr_lt : (n : ℝ) + 1 < |y j₀ g₀| := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hr_far
    exact ⟨x, y, hfeas, hr_lt.trans_le (Real.norm_eq_abs _ ▸ norm_le_pi_norm (y j₀) g₀)⟩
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
    have hcomb : (μ n)⁻¹ • y n j + (1 - (μ n)⁻¹) • (0 : G → ℝ) ∈ E.productionSet j :=
      hY_conv j ((hfeas n).2.1 j) (hY_zero j) (inv_pos.mpr (hμ_pos n)).le
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ (hμ_ge_one n))) (by ring)
    simpa [w, Pi.smul_apply] using hcomb
  obtain ⟨w₀, hw₀_sphere, φ, hφ, hw₀_lim⟩ :=
    (isCompact_sphere (0 : J → G → ℝ) 1).isSeqCompact hw_sphere
  have hw₀_memY : ∀ j, w₀ j ∈ E.productionSet j := fun j =>
    (hY_closed j).mem_of_tendsto ((continuous_apply j).continuousAt.tendsto.comp hw₀_lim)
      (Eventually.of_forall fun k => hw_memY (φ k) j)
  have h_totProd_nn : ∀ g, 0 ≤ totalProduction w₀ g := fun g => by
    have hμ_tend : Tendsto (fun k => μ (φ k)) atTop atTop :=
      tendsto_atTop_mono (fun k =>
        ((by exact_mod_cast hφ.id_le k : (k : ℝ) ≤ (φ k : ℝ)).trans
          (le_add_of_nonneg_right zero_le_one)).trans (hμ_gt (φ k)).le)
        tendsto_natCast_atTop_atTop
    have hlhs : Tendsto (fun k => ((∑ i : I, lb i g) - E.totalEndowment g) / μ (φ k))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hμ_tend
    have hrhs : Tendsto (fun k => totalProduction (w (φ k)) g) atTop
        (𝓝 (totalProduction w₀ g)) := by
      simp_rw [totalProduction_eq_sum]
      exact (continuous_finsetSum Finset.univ fun j _ =>
        (continuous_apply g).comp (continuous_apply j)).continuousAt.tendsto.comp hw₀_lim
    refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k => ?_)
    change _ ≤ totalProduction (w (φ k)) g
    have ⟨hx_k, _, hclear_k⟩ := hfeas (φ k)
    have hsum_lb : ∑ i : I, lb i g ≤ ∑ i : I, x (φ k) i g :=
      Finset.sum_le_sum fun i _ => hlb i (x (φ k) i) (hx_k i) g
    have hclear_g : ∑ i : I, x (φ k) i g ≤ E.totalEndowment g + totalProduction (y (φ k)) g :=
      E.totalSupply_eq (y (φ k)) g ▸ hclear_k g
    rw [show totalProduction (w (φ k)) g = totalProduction (y (φ k)) g / μ (φ k) by
      simp only [totalProduction_eq_sum, w, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        div_eq_inv_mul]]
    exact div_le_div_of_nonneg_right (by linarith) (hμ_pos (φ k)).le
  have h_totProd_zero : totalProduction w₀ = 0 :=
    hY_noFree (totalProduction w₀) ⟨w₀, hw₀_memY, rfl⟩ h_totProd_nn
  have hw₀_zero : w₀ = 0 := by
    ext j' g
    have hmem_pos : w₀ j' ∈ E.aggregateProduction := by
      refine ⟨Function.update 0 j' (w₀ j'), fun j => ?_, ?_⟩
      · by_cases hj : j = j'
        · subst hj
          simp [hw₀_memY j]
        · simp [hj, hY_zero j]
      · ext k
        rw [totalProduction_eq_sum, Finset.sum_eq_single j' (fun j _ hj => by simp [hj])
          (by simp), Function.update_self]
    have hmem_neg : -(w₀ j') ∈ E.aggregateProduction := by
      refine ⟨Function.update w₀ j' 0, fun j => ?_, ?_⟩
      · by_cases hj : j = j'
        · subst hj
          simp [hY_zero j]
        · simp [hj, hw₀_memY j]
      · ext k
        have hsum_eq : ∑ j : J, w₀ j k = 0 :=
          totalProduction_eq_sum w₀ k ▸ congr_fun h_totProd_zero k
        have hsplit := Finset.add_sum_erase Finset.univ (fun j => w₀ j k) (Finset.mem_univ j')
        rw [totalProduction_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j'),
          Function.update_self]
        have hrest : ∑ j ∈ Finset.univ.erase j', Function.update w₀ j' 0 j k =
            ∑ j ∈ Finset.univ.erase j', w₀ j k :=
          Finset.sum_congr rfl fun j hj => by
            simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest, Pi.zero_apply, zero_add]
        change -(w₀ j' k) = _
        linarith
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
  rcases lt_trichotomy (u x) (u y) with hlt | heq | hgt
  · have hcomb : a • x + (1 - a) • y = (1 - a) • y + (1 - (1 - a)) • x := by
      rw [sub_sub_cancel, add_comm]
    rw [hcomb]
    exact le_trans hx.2 (hu_conv hy.1 hx.1 hlt hb_pos (sub_lt_self 1 ha_pos)).le
  · by_contra! hz_lt
    set z : E := a • x + (1 - a) • y
    have hzX : z ∈ X := hX_conv hx.1 hy.1 ha hb hab
    have hzx : u z < u x := lt_of_lt_of_le hz_lt hx.2
    set m : ℝ := (u z + u x) / 2 with hm
    set γ : ℝ → E := fun s => s • x + (1 - s) • z
    have hγ_cont : Continuous γ :=
      (continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const)
    have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ X := fun s hs =>
      hX_conv hx.1 hzX hs.1 (sub_nonneg.mpr hs.2) (by ring)
    have hγ0 : (u ∘ γ) 0 = u z := by simp [γ]
    have hγ1 : (u ∘ γ) 1 = u x := by simp [γ]
    have hm_mem : m ∈ Icc ((u ∘ γ) 0) ((u ∘ γ) 1) := by
      rw [hγ0, hγ1]
      exact ⟨by linarith [hm, hzx], by linarith [hm, hzx]⟩
    obtain ⟨s, hs_icc, hs_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      (hu_cont.comp hγ_cont.continuousOn hγ_mem) hm_mem
    have hs_pos : 0 < s := lt_of_le_of_ne hs_icc.1 fun hs0 => by
      have h0 : (u ∘ γ) 0 = m := hs0 ▸ hs_eq
      rw [hγ0] at h0
      linarith [hm, hzx]
    have hs_lt : s < 1 := lt_of_le_of_ne hs_icc.2 fun hs1 => by
      have h1 : (u ∘ γ) 1 = m := hs1 ▸ hs_eq
      rw [hγ1] at h1
      linarith [hm, hzx]
    set p : ℝ := s + (1 - s) * a with hp
    have hp_gt : a < p := by
      have hpa : p - a = s * (1 - a) := by
        rw [hp]
        ring
      nlinarith
    have hp_pos : 0 < p := lt_trans ha_pos hp_gt
    set t : ℝ := a / p
    have ht_pos : 0 < t := div_pos ha_pos hp_pos
    have ht_lt : t < 1 := (div_lt_one hp_pos).mpr hp_gt
    have hγs_eq : γ s = p • x + (1 - p) • y := by
      have hcoef : (1 - s) * (1 - a) = 1 - p := by
        rw [hp]
        ring
      dsimp [γ, z]
      rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, hcoef]
    have hz_comb : (1 - t) • y + (1 - (1 - t)) • γ s = z := by
      rw [sub_sub_cancel, hγs_eq]
      have htx : t * p = a := div_mul_cancel₀ a hp_pos.ne'
      have hty : (1 - t) + t * (1 - p) = 1 - a := by
        rw [mul_sub, mul_one, htx]
        ring
      rw [smul_add, smul_smul, smul_smul, ← add_assoc, add_comm ((1 - t) • y), add_assoc,
        ← add_smul, htx, hty]
    have hs_val : u (γ s) = m := hs_eq
    have hγs_lt_y : u (γ s) < u y := by
      rw [hs_val, ← heq]
      linarith [hm, hzx]
    have hlt_z : u (γ s) < u z :=
      hz_comb ▸ hu_conv hy.1 (hγ_mem s hs_icc) hγs_lt_y (sub_pos.mpr ht_lt) (sub_lt_self 1 ht_pos)
    linarith [hm, hs_val, hlt_z, hzx]
  · exact le_trans hy.2 (hu_conv hx.1 hy.1 hgt ha_pos (sub_pos.mp hb_pos)).le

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
private lemma exists_convex_comb_mem_Icc_of_abs_lt {G : Type*} [Finite G] [Nonempty G]
    {B : ℝ} {v w : G → ℝ} (hv : ∀ g, |v g| < B) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t • w + (1 - t) • v ∈ Icc (fun _ : G => -B) (fun _ : G => B) := by
  let _ : Fintype G := Fintype.ofFinite G
  let t : ℝ := min (1 / 2)
    (Finset.univ.inf' Finset.univ_nonempty
      (fun g => (B - |v g|) / (2 * (|w g - v g| + 1))))
  have ht_pos : 0 < t := lt_min (by norm_num) <| (Finset.lt_inf'_iff _).mpr fun g _ =>
    div_pos (sub_pos.mpr (hv g)) (by positivity)
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨t, ht_pos, ht_lt, ?_⟩
  have hcoord : ∀ g, |((t • w + (1 - t) • v) g)| ≤ B := fun g => by
    have hrew : (t • w + (1 - t) • v) g = v g + t * (w g - v g) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hrew]
    have hprod : t * (2 * (|w g - v g| + 1)) ≤ B - |v g| :=
      (le_div_iff₀ (by positivity)).mp
        ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ g)))
    calc |v g + t * (w g - v g)| ≤ |v g| + |t * (w g - v g)| := abs_add_le _ _
      _ = |v g| + t * |w g - v g| := by rw [abs_mul, abs_of_pos ht_pos]
      _ ≤ |v g| + t * (2 * (|w g - v g| + 1)) := by nlinarith [abs_nonneg (w g - v g)]
      _ ≤ B := by linarith
  exact ⟨fun g => (abs_le.mp (hcoord g)).1, fun g => (abs_le.mp (hcoord g)).2⟩

private structure TruncatedSupplyData {G : Type*} [Fintype G] (K : Set (G → ℝ)) where
  nonempty : ∀ p, (Cslib.Berge.argmaxSet (fun _ => K) expenditure p).Nonempty
  isCompact : ∀ p, IsCompact (Cslib.Berge.argmaxSet (fun _ => K) expenditure p)
  convex : ∀ p, Convex ℝ (Cslib.Berge.argmaxSet (fun _ => K) expenditure p)
  uhc : UpperHemicontinuousOn (Cslib.Berge.argmaxSet (fun _ => K) expenditure) (priceSimplex G)
  continuousOn_profit :
    ContinuousOn (Cslib.Berge.maxValue (fun _ => K) expenditure) (priceSimplex G)
  profit_nonneg : ∀ p, 0 ≤ Cslib.Berge.maxValue (fun _ => K) expenditure p

/-- Truncated supply and profit on a compact convex production set `K` containing `0`: nonempty,
compact, convex, upper hemicontinuous supply correspondence and continuous nonnegative profit. -/
private theorem truncatedSupply_props {G : Type*} [Fintype G]
    {K : Set (G → ℝ)} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_zero : (0 : G → ℝ) ∈ K) :
    TruncatedSupplyData K := by
  let S : (G → ℝ) → Set (G → ℝ) := Cslib.Berge.argmaxSet (fun _ => K) expenditure
  let π : (G → ℝ) → ℝ := Cslib.Berge.maxValue (fun _ => K) expenditure
  have hK_ne : K.Nonempty := ⟨0, hK_zero⟩
  have hUHC_const : UpperHemicontinuousOn (fun _ : G → ℝ => K) (priceSimplex G) := by
    rw [upperHemicontinuousOn_iff_forall_isOpen]
    intro _ _ _ _ hsub
    exact Eventually.of_forall fun _ => hsub
  have hLHC_const : LowerHemicontinuousOn (fun _ : G → ℝ => K) (priceSimplex G) := by
    rw [lowerHemicontinuousOn_iff]
    intro _ _
    rw [lowerHemicontinuousWithinAt_iff]
    intro _ _ hne
    exact Eventually.of_forall fun _ => hne
  have hcont_exp : ContinuousOn (fun py : (G → ℝ) × (G → ℝ) => expenditure py.1 py.2)
      {py | py.1 ∈ priceSimplex G ∧ py.2 ∈ K} := continuous_expenditure.continuousOn
  have hS_uhc : UpperHemicontinuousOn S (priceSimplex G) :=
    Cslib.Berge.upperHemicontinuousOn_argmaxSet (fun _ _ => hK_ne) (fun _ _ => hK_comp)
      hUHC_const hLHC_const hcont_exp
  have hπ_cont : ContinuousOn π (priceSimplex G) :=
    Cslib.Berge.continuousOn_maxValue (fun _ _ => hK_ne) (fun _ _ => hK_comp)
      hUHC_const hLHC_const hcont_exp
  have hS_ne : ∀ p, (S p).Nonempty := fun p =>
    Cslib.Berge.argmaxSet_nonempty hK_ne hK_comp (continuous_expenditure_right p).continuousOn
  have hS_comp : ∀ p, IsCompact (S p) := fun p =>
    Cslib.Berge.argmaxSet_isCompact hK_comp (continuous_expenditure_right p).continuousOn
  have hS_conv : ∀ p, Convex ℝ (S p) := fun p y₁ hy₁ y₂ hy₂ a b ha hb hab => by
    refine ⟨hK_conv hy₁.1 hy₂.1 ha hb hab, fun z hz => ?_⟩
    rw [expenditure_add, expenditure_smul_right, expenditure_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hy₁.2 z hz) ha
    have h2 := mul_le_mul_of_nonneg_left (hy₂.2 z hz) hb
    linarith [show a * expenditure p z + b * expenditure p z = expenditure p z by
      rw [← add_mul, hab, one_mul]]
  have hπ_nn : ∀ p, 0 ≤ π p := fun p => by
    simpa [expenditure_zero_right] using
      Cslib.Berge.le_maxValue_of_mem (Γ := fun _ => K) (u := expenditure)
        hK_comp (continuous_expenditure_right p).continuousOn hK_zero
  exact ⟨hS_ne, hS_comp, hS_conv, hS_uhc, hπ_cont, hπ_nn⟩

private lemma expenditure_convex_comb_le {G : Type*} [Fintype G] {p x y : G → ℝ} {m a b : ℝ}
    (hx : expenditure p x ≤ m) (hy : expenditure p y ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : expenditure p (a • x + b • y) ≤ m := by
  rw [expenditure_add, expenditure_smul_right, expenditure_smul_right]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    show a * m + b * m = m by rw [← add_mul, hab, one_mul]]

/-- Truncated budget set `{x ∈ K | expenditure p x ≤ m p}` on a compact convex subset `K` of a
consumer's consumption set with continuous wealth `m`. -/
private def truncatedBudget {G : Type*} [Fintype G] (K : Set (G → ℝ)) (m : (G → ℝ) → ℝ)
    (p : G → ℝ) : Set (G → ℝ) :=
  {x ∈ K | expenditure p x ≤ m p}

/-- Truncated demand correspondence maximizing `u` over `truncatedBudget K m p`. -/
private def truncatedDemand {G : Type*} [Fintype G] (K : Set (G → ℝ)) (m : (G → ℝ) → ℝ)
    (u : (G → ℝ) → ℝ) (p : G → ℝ) : Set (G → ℝ) :=
  Cslib.Berge.argmaxSet (truncatedBudget K m) (fun _ => u) p

/-- Upper hemicontinuity of `truncatedBudget K m` on `priceSimplex G` for a compact subset `K`
and a wealth function `m` continuous on `priceSimplex G`. -/
private lemma generalBudget_upperHemicontinuousOn {G : Type*} [Fintype G]
    {K : Set (G → ℝ)} (hK_comp : IsCompact K) {m : (G → ℝ) → ℝ}
    (hm : ContinuousOn m (priceSimplex G)) :
    UpperHemicontinuousOn (truncatedBudget K m) (priceSimplex G) := by
  refine Cslib.Berge.upperHemicontinuousOn_of_isClosed_graph hK_comp.isSeqCompact
    (fun _ _ _ hx => hx.1) ?_
  rw [← isSeqClosed_iff_isClosed]
  intro px ⟨p₀, x₀⟩ hmem hlim
  have hp_mem : ∀ n, (px n).1 ∈ priceSimplex G := fun n => (hmem n).1
  have hp_lim : Tendsto (fun n => (px n).1) atTop (𝓝 p₀) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hx_lim : Tendsto (fun n => (px n).2) atTop (𝓝 x₀) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  have hp₀ : p₀ ∈ priceSimplex G :=
    (isCompact_priceSimplex G).isClosed.mem_of_tendsto hp_lim (Eventually.of_forall hp_mem)
  have hx₀_K : x₀ ∈ K :=
    hK_comp.isClosed.mem_of_tendsto hx_lim (Eventually.of_forall fun n => (hmem n).2.1)
  have hexp_lim : Tendsto (fun n => expenditure (px n).1 (px n).2) atTop (𝓝 (expenditure p₀ x₀)) :=
    continuous_expenditure.continuousAt.tendsto.comp hlim
  have hm_lim : Tendsto (fun n => m (px n).1) atTop (𝓝 (m p₀)) :=
    (hm p₀ hp₀).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hp_lim (Eventually.of_forall hp_mem))
  exact ⟨hp₀, hx₀_K, le_of_tendsto_of_tendsto hexp_lim hm_lim
    (Eventually.of_forall fun n => (hmem n).2.2)⟩

/-- Lower hemicontinuity of `truncatedBudget K m` on `priceSimplex G` under a convex `K` and strict
Slater point `x₀ ∈ K` (`expenditure p x₀ < m p` on `priceSimplex G`). -/
private lemma generalBudget_lowerHemicontinuousOn {G : Type*} [Fintype G]
    {K : Set (G → ℝ)} (hK_conv : Convex ℝ K) {m : (G → ℝ) → ℝ}
    (hm : ContinuousOn m (priceSimplex G)) {x₀ : G → ℝ} (hx₀_K : x₀ ∈ K)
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
  have hzU : z ∈ U := hδ_sub ht_ball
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
  exact ⟨z, ⟨hz_K, hp_lt.le⟩, hzU⟩

private structure TruncatedDemandData {G : Type*} [Fintype G] (K : Set (G → ℝ))
    (m : (G → ℝ) → ℝ) (u : (G → ℝ) → ℝ) where
  nonempty : ∀ p ∈ priceSimplex G, (truncatedDemand K m u p).Nonempty
  isCompact : ∀ p, IsCompact (truncatedDemand K m u p)
  convex : ∀ p, Convex ℝ (truncatedDemand K m u p)
  uhc : UpperHemicontinuousOn (truncatedDemand K m u) (priceSimplex G)

/-- Truncated demand on a compact convex subset `K ⊆ X` with continuous wealth `m` admitting a
strict Slater point `x₀ ∈ K` (`expenditure p x₀ < m p` on `priceSimplex G`): nonempty on
`priceSimplex G`, compact, convex, and upper hemicontinuous. -/
private theorem truncatedDemand_props {G : Type*} [Fintype G]
    {X K : Set (G → ℝ)} {u : (G → ℝ) → ℝ} {m : (G → ℝ) → ℝ} {x₀ : G → ℝ}
    (hX_conv : Convex ℝ X) (hu_cont : ContinuousOn u X)
    (hu_conv : ∀ ⦃x y : G → ℝ⦄, x ∈ X → y ∈ X → u y < u x →
      ∀ ⦃t : ℝ⦄, 0 < t → t < 1 → u y < u (t • x + (1 - t) • y))
    (hKX : K ⊆ X) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hm : ContinuousOn m (priceSimplex G)) (hx₀_K : x₀ ∈ K)
    (hx₀_strict : ∀ p ∈ priceSimplex G, expenditure p x₀ < m p) :
    TruncatedDemandData K m u := by
  have hB_ne : ∀ p ∈ priceSimplex G, (truncatedBudget K m p).Nonempty := fun p hp =>
    ⟨x₀, hx₀_K, (hx₀_strict p hp).le⟩
  have hB_comp : ∀ p, IsCompact (truncatedBudget K m p) := fun p =>
    hK_comp.inter_right (isClosed_Iic.preimage (continuous_expenditure_right p))
  have hB_conv : ∀ p, Convex ℝ (truncatedBudget K m p) := fun p _ hx _ hy _ _ ha hb hab =>
    ⟨hK_conv hx.1 hy.1 ha hb hab, expenditure_convex_comb_le hx.2 hy.2 ha hb hab⟩
  have hD_ne : ∀ p ∈ priceSimplex G, (truncatedDemand K m u p).Nonempty := fun p hp =>
    Cslib.Berge.argmaxSet_nonempty (hB_ne p hp) (hB_comp p)
      (hu_cont.mono fun _ hx => hKX hx.1)
  have hD_comp : ∀ p, IsCompact (truncatedDemand K m u p) := fun p =>
    Cslib.Berge.argmaxSet_isCompact (hB_comp p) (hu_cont.mono fun _ hx => hKX hx.1)
  have hD_conv : ∀ p, Convex ℝ (truncatedDemand K m u p) := fun p => by
    refine Cslib.Berge.convex_argmaxSet (hB_conv p) ?_
    have hqc := quasiconcaveOn_of_continuousOn_of_convexPref hX_conv hu_cont hu_conv
    rintro c x ⟨⟨hxK, hx_exp⟩, hx_u⟩ y ⟨⟨hyK, hy_exp⟩, hy_u⟩ a b ha hb hab
    exact ⟨hB_conv p ⟨hxK, hx_exp⟩ ⟨hyK, hy_exp⟩ ha hb hab,
      (hqc c ⟨hKX hxK, hx_u⟩ ⟨hKX hyK, hy_u⟩ ha hb hab).2⟩
  have hD_uhc : UpperHemicontinuousOn (truncatedDemand K m u) (priceSimplex G) :=
    Cslib.Berge.upperHemicontinuousOn_argmaxSet hB_ne (fun p _ => hB_comp p)
      (generalBudget_upperHemicontinuousOn hK_comp hm)
      (generalBudget_lowerHemicontinuousOn hK_conv hm hx₀_K hx₀_strict)
      (hu_cont.comp continuousOn_snd fun _ hx => hKX hx.2.1)
  exact ⟨hD_ne, hD_comp, hD_conv, hD_uhc⟩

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

private structure TruncatedExcessDemandData {I J G : Type*} [Fintype I] [Fintype J] [Fintype G]
    (E : ProductionEconomy I J G) (DT : I → (G → ℝ) → Set (G → ℝ))
    (ST : J → (G → ℝ) → Set (G → ℝ)) where
  nonempty : ∀ p ∈ priceSimplex G, (E.truncatedExcessDemand DT ST p).Nonempty
  isCompact : ∀ p ∈ priceSimplex G, IsCompact (E.truncatedExcessDemand DT ST p)
  convex : ∀ p ∈ priceSimplex G, Convex ℝ (E.truncatedExcessDemand DT ST p)
  uhc : UpperHemicontinuousOn (E.truncatedExcessDemand DT ST) (priceSimplex G)

/-- The aggregate excess-demand correspondence induced by compact, convex, upper hemicontinuous
truncated demands `DT` and supplies `ST` inside compact boxes `XT` and `YT` satisfies the
nonemptiness, compactness, convexity, and upper hemicontinuity hypotheses of Gale–Nikaido–Debreu on
`priceSimplex G`. -/
private theorem truncatedExcessDemand_props {I J G : Type*} [Fintype I] [Fintype J] [Fintype G]
    (E : ProductionEconomy I J G)
    {XT : I → Set (G → ℝ)} {YT : J → Set (G → ℝ)}
    {DT : I → (G → ℝ) → Set (G → ℝ)} {ST : J → (G → ℝ) → Set (G → ℝ)}
    (hXT_comp : ∀ i, IsCompact (XT i)) (hYT_comp : ∀ j, IsCompact (YT j))
    (hDT_sub : ∀ i p, DT i p ⊆ XT i) (hST_sub : ∀ j p, ST j p ⊆ YT j)
    (hDT_ne : ∀ i, ∀ p ∈ priceSimplex G, (DT i p).Nonempty)
    (hST_ne : ∀ j, ∀ p ∈ priceSimplex G, (ST j p).Nonempty)
    (hDT_comp : ∀ i p, IsCompact (DT i p)) (hST_comp : ∀ j p, IsCompact (ST j p))
    (hDT_conv : ∀ i p, Convex ℝ (DT i p)) (hST_conv : ∀ j p, Convex ℝ (ST j p))
    (hDT_uhc : ∀ i, UpperHemicontinuousOn (DT i) (priceSimplex G))
    (hST_uhc : ∀ j, UpperHemicontinuousOn (ST j) (priceSimplex G)) :
    TruncatedExcessDemandData E DT ST := by
  have hZ_ne : ∀ p ∈ priceSimplex G, (E.truncatedExcessDemand DT ST p).Nonempty := fun p hp => by
    choose x hx using fun i => hDT_ne i p hp
    choose y hy using fun j => hST_ne j p hp
    exact ⟨_, ⟨x, y⟩, ⟨fun i _ => hx i, fun j _ => hy j⟩, rfl⟩
  have hZ_comp : ∀ p ∈ priceSimplex G, IsCompact (E.truncatedExcessDemand DT ST p) := fun p _ =>
    ((isCompact_univ_pi fun i => hDT_comp i p).prod
      (isCompact_univ_pi fun j => hST_comp j p)).image E.continuous_productionExcessDemand
  have hZ_conv : ∀ p ∈ priceSimplex G, Convex ℝ (E.truncatedExcessDemand DT ST p) := by
    rintro p _ _ ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, rfl⟩ _ ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, rfl⟩ a b ha hb hab
    refine ⟨(a • x₁ + b • x₂, a • y₁ + b • y₂),
      ⟨fun i _ => hDT_conv i p (hx₁ i trivial) (hx₂ i trivial) ha hb hab,
       fun j _ => hST_conv j p (hy₁ j trivial) (hy₂ j trivial) ha hb hab⟩, ?_⟩
    ext g
    simp only [E.excessDemand_eq, E.totalSupply_eq, totalProduction_eq_sum, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hend_comb : a * E.totalEndowment g + b * E.totalEndowment g = E.totalEndowment g := by
      rw [← add_mul, hab, one_mul]
    linarith
  let BoxXY : Set ((I → G → ℝ) × (J → G → ℝ)) :=
    (univ.pi fun i => XT i) ×ˢ (univ.pi fun j => YT j)
  have hBoxXY_comp : IsCompact BoxXY :=
    (isCompact_univ_pi fun i => hXT_comp i).prod (isCompact_univ_pi fun j => hYT_comp j)
  have hDT_graph : ∀ i,
      IsClosed {px : (G → ℝ) × (G → ℝ) | px.1 ∈ priceSimplex G ∧ px.2 ∈ DT i px.1} :=
    fun i => Cslib.Berge.isClosed_graph_of_upperHemicontinuousOn
      (isCompact_priceSimplex G).isClosed (fun p _ => (hDT_comp i p).isClosed) (hDT_uhc i)
  have hST_graph : ∀ j,
      IsClosed {py : (G → ℝ) × (G → ℝ) | py.1 ∈ priceSimplex G ∧ py.2 ∈ ST j py.1} :=
    fun j => Cslib.Berge.isClosed_graph_of_upperHemicontinuousOn
      (isCompact_priceSimplex G).isClosed (fun p _ => (hST_comp j p).isClosed) (hST_uhc j)
  have hZ_uhc : UpperHemicontinuousOn (E.truncatedExcessDemand DT ST) (priceSimplex G) := by
    refine Cslib.Berge.upperHemicontinuousOn_of_isClosed_graph
      (hBoxXY_comp.image E.continuous_productionExcessDemand).isSeqCompact
      (fun _ _ => image_mono (prod_mono (pi_mono fun i _ _ hx => hDT_sub i _ hx)
        (pi_mono fun j _ _ hy => hST_sub j _ hy))) ?_
    rw [← isSeqClosed_iff_isClosed]
    intro pz_seq ⟨p₀, z₀⟩ hmem hlim
    have hp₀_lim : Tendsto (fun n => (pz_seq n).1) atTop (𝓝 p₀) :=
      continuous_fst.continuousAt.tendsto.comp hlim
    have hp₀ : p₀ ∈ priceSimplex G :=
      (isCompact_priceSimplex G).isClosed.mem_of_tendsto hp₀_lim
        (Eventually.of_forall fun n => (hmem n).1)
    choose xy_seq hxy_mem hzeq_seq using fun n => (hmem n).2
    obtain ⟨⟨x₀, y₀⟩, _, φ, hφ, hxy_lim⟩ := hBoxXY_comp.isSeqCompact fun n =>
      ⟨fun i _ => hDT_sub i _ ((hxy_mem n).1 i trivial),
       fun j _ => hST_sub j _ ((hxy_mem n).2 j trivial)⟩
    refine ⟨hp₀, (x₀, y₀), ⟨fun i _ => ((hDT_graph i).mem_of_tendsto
        ((hp₀_lim.comp hφ.tendsto_atTop).prodMk_nhds
          (((continuous_apply i).comp continuous_fst).continuousAt.tendsto.comp hxy_lim))
        (Eventually.of_forall fun k => ⟨(hmem (φ k)).1, (hxy_mem (φ k)).1 i trivial⟩)).2,
      fun j _ => ((hST_graph j).mem_of_tendsto
        ((hp₀_lim.comp hφ.tendsto_atTop).prodMk_nhds
          (((continuous_apply j).comp continuous_snd).continuousAt.tendsto.comp hxy_lim))
        (Eventually.of_forall fun k => ⟨(hmem (φ k)).1, (hxy_mem (φ k)).2 j trivial⟩)).2⟩, ?_⟩
    exact tendsto_nhds_unique
      ((E.continuous_productionExcessDemand.continuousAt.tendsto.comp hxy_lim).congr
        fun k => hzeq_seq (φ k))
      ((continuous_snd.continuousAt.tendsto.comp hlim).comp hφ.tendsto_atTop)
  exact ⟨hZ_ne, hZ_comp, hZ_conv, hZ_uhc⟩

/-- Truncation removal for firm `j`: a truncated profit maximizer strictly inside `[-B, B]^G`
maximizes profit on the full convex production set `E.productionSet j`. -/
private lemma mem_supplySet_of_mem_truncatedSupply {I J G : Type*} [Fintype I] [Fintype G]
    [Nonempty G] (E : ProductionEconomy I J G) {B : ℝ} {p yj : G → ℝ} {j : J}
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
    [Fintype G] [Nonempty G] (E : ProductionEconomy I J G) {B : ℝ} {m : (G → ℝ) → ℝ}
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
  have hB_eq : B = 1 + (∑ i : I, MX i) + ∑ j : J, MY j := rfl
  have hMX_sum_nn : 0 ≤ ∑ i : I, MX i := Finset.sum_nonneg fun i _ => hMX_nn i
  have hMY_sum_nn : 0 ≤ ∑ j : J, MY j := Finset.sum_nonneg fun j _ => hMY_nn j
  have hB_pos : 0 < B := by linarith [hB_eq]
  have hB_gtX : ∀ i, ∀ b ∈ E.attainableConsumption i, ∀ g, |b g| < B := fun i b hb g => by
    have := Finset.single_le_sum (fun k _ => hMX_nn k) (Finset.mem_univ i)
    linarith [hB_eq, hMX i b hb g]
  have hB_gtY : ∀ j, ∀ b ∈ E.attainableProduction j, ∀ g, |b g| < B := fun j b hb g => by
    have := Finset.single_le_sum (fun k _ => hMY_nn k) (Finset.mem_univ j)
    linarith [hB_eq, hMY j b hb g]
  let C : Set (G → ℝ) := Icc (fun _ : G => -B) (fun _ : G => B)
  have hx₀_C : ∀ i, x₀ i ∈ C := fun i =>
    ⟨fun g => (abs_lt.mp (hB_gtX i (x₀ i) ⟨x₀, fun _ _ => 0, hfeas₀, rfl⟩ g)).1.le,
     fun g => (abs_lt.mp (hB_gtX i (x₀ i) ⟨x₀, fun _ _ => 0, hfeas₀, rfl⟩ g)).2.le⟩
  let XT : I → Set (G → ℝ) := fun i => E.consumptionSet i ∩ C
  let YT : J → Set (G → ℝ) := fun j => E.productionSet j ∩ C
  have hXT_comp : ∀ i, IsCompact (XT i) := fun i => isCompact_Icc.inter_left (hX_closed i)
  have hYT_comp : ∀ j, IsCompact (YT j) := fun j => isCompact_Icc.inter_left (hY_closed j)
  -- Step 2: Truncated supply `ST`, profit `piT`, wealth `mT`, and demand `DT`.
  let ST : J → (G → ℝ) → Set (G → ℝ) := fun j =>
    Cslib.Berge.argmaxSet (fun _ => YT j) expenditure
  let piT : J → (G → ℝ) → ℝ := fun j =>
    Cslib.Berge.maxValue (fun _ => YT j) expenditure
  let hST : ∀ j, TruncatedSupplyData (YT j) := fun j =>
    truncatedSupply_props (hYT_comp j) ((hY_conv j).inter (convex_Icc _ _))
      ⟨hY_zero j, fun _ => neg_nonpos.mpr hB_pos.le, fun _ => hB_pos.le⟩
  let mT : I → (G → ℝ) → ℝ := fun i p =>
    expenditure p (E.endowment i) + ∑ j : J, E.share i j * piT j p
  have hmT_cont : ∀ i, ContinuousOn (mT i) (priceSimplex G) := fun i =>
    (continuous_expenditure_left (E.endowment i)).continuousOn.add
      (continuousOn_finsetSum Finset.univ fun j _ =>
        continuousOn_const.mul (hST j).continuousOn_profit)
  have hx₀_strict : ∀ i, ∀ p ∈ priceSimplex G, expenditure p (x₀ i) < mT i p := fun i p hp => by
    obtain ⟨g₀, hpg₀⟩ := exists_pos_of_mem_priceSimplex hp
    have hexp_lt : expenditure p (x₀ i) < expenditure p (E.endowment i) := by
      rw [← sub_pos, ← expenditure_sub, expenditure_eq_sum]
      exact Finset.sum_pos' (fun g _ => mul_nonneg (hp.1 g) (sub_nonneg.mpr (hx₀_lt i g).le))
        ⟨g₀, Finset.mem_univ g₀, mul_pos hpg₀ (sub_pos.mpr (hx₀_lt i g₀))⟩
    have hprof_nn : 0 ≤ ∑ j : J, E.share i j * piT j p :=
      Finset.sum_nonneg fun j _ => mul_nonneg (E.share_nonneg i j) ((hST j).profit_nonneg p)
    exact hexp_lt.trans_le (le_add_of_nonneg_right hprof_nn)
  let DT : I → (G → ℝ) → Set (G → ℝ) := fun i =>
    truncatedDemand (XT i) (mT i) (E.utility i)
  let hDT : ∀ i, TruncatedDemandData (XT i) (mT i) (E.utility i) := fun i =>
    truncatedDemand_props (hX_conv i) (hu_cont i) (hu_conv i) Set.inter_subset_left
      (hXT_comp i) ((hX_conv i).inter (convex_Icc _ _)) (hmT_cont i)
      ⟨hx₀_mem i, hx₀_C i⟩ (hx₀_strict i)
  -- Step 3: Apply set-valued GND to the truncated excess-demand correspondence.
  let hZ : TruncatedExcessDemandData E DT ST :=
    truncatedExcessDemand_props E hXT_comp hYT_comp (DT := DT) (ST := ST)
      (fun _ _ _ hx => hx.1.1) (fun _ _ _ hy => hy.1) (fun i => (hDT i).nonempty)
      (fun j p _ => (hST j).nonempty p) (fun i => (hDT i).isCompact) (fun j => (hST j).isCompact)
      (fun i => (hDT i).convex) (fun j => (hST j).convex)
      (fun i => (hDT i).uhc) (fun j => (hST j).uhc)
  have hZ_walras : ∀ p ∈ priceSimplex G,
      ∀ z ∈ E.truncatedExcessDemand DT ST p, expenditure p z ≤ 0 := by
    rintro p _ _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    refine E.expenditure_excessDemand_le_zero fun i => ⟨(hx i trivial).1.1.1, ?_⟩
    have hπ_eq : ∀ j, piT j p = expenditure p (y j) := fun j =>
      (Cslib.Berge.maxValue_eq_of_mem_argmaxSet (hy j trivial)).symm
    simpa [mT, E.income_eq, hπ_eq] using (hx i trivial).1.2
  obtain ⟨p, hp_simplex, z, ⟨⟨x, y⟩, ⟨hx_dem, hy_sup⟩, rfl⟩, hclear⟩ :=
    exists_excessDemand_le_zero_of_upperHemicontinuousOn hZ.nonempty hZ.isCompact hZ.convex
      hZ.uhc hZ_walras
  -- Step 4: Remove cube truncation and conclude via local nonsatiation.
  have hfeas : E.IsFeasibleAllocation x y :=
    ⟨fun i => (hx_dem i trivial).1.1.1, fun j => (hy_sup j trivial).1.1,
      fun g => sub_nonpos.mp (E.excessDemand_eq x y g ▸ hclear g)⟩
  have hy_supply : ∀ j, y j ∈ E.supplySet p j := fun j =>
    mem_supplySet_of_mem_truncatedSupply E (hY_conv j) (hy_sup j trivial)
      (hB_gtY j (y j) ⟨x, y, hfeas, rfl⟩)
  have hpi_eq : ∀ j, piT j p = expenditure p (y j) := fun j =>
    (Cslib.Berge.maxValue_eq_of_mem_argmaxSet (hy_sup j trivial)).symm
  have hx_demand : ∀ i, x i ∈ E.demandSet p y i := fun i =>
    mem_demandSet_of_mem_truncatedDemand E (hX_conv i) (hu_conv i) (hx_dem i trivial)
      (by simp [mT, E.income_eq, hpi_eq]) (hB_gtX i (x i) ⟨x, y, hfeas, rfl⟩)
  exact ⟨x, y, p, hp_simplex, IsCompetitiveEquilibrium.of_locallyNonsatiated
    (fun i => isLocallyNonsatiatedOn_of_nonsatiated_of_convexPref (hX_conv i) (hu_nonsat i)
      (hu_conv i))
    hp_simplex.1 hy_supply hx_demand hclear⟩

end Existence

end ProductionEconomy

end Cslib.GameTheory.Market
