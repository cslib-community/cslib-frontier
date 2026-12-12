/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.MarketClearing.FunctionalForm
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# KKT characterization and Nash equilibrium existence for regular mechanisms

Proves Step 6 of [Johari2007], Theorem 21.10 ([JohariTsitsiklis2009]): characterizes
price-anticipating Nash equilibria of any `D ∈ 𝒟` via the first-order KKT system
`IsRegularMarketClearing.isMarketNashEquilibrium_iff_kkt` (Eqs. (21.31)–(21.32)) and establishes
existence and uniqueness of the equilibrium on every admissible utility instance with `|ι| ≥ 2`
(`IsRegularMarketClearing.existsUnique_isMarketNashEquilibrium`).
-/

public section

open Filter Set
open scoped Topology

namespace Cslib.GameTheory

/-! ### Step 6 of Theorem 21.10: Nash KKT conditions, existence, and uniqueness -/

section NashEquilibrium

/-- Every convex differentiable function on `(0, ∞)` has a nondecreasing, continuous derivative
on `(0, ∞)`: near `x`, `f'` is squeezed between secant slopes through a fixed point `z ≠ x`. -/
private theorem monotoneOn_and_continuousOn_deriv_of_convexOn_Ioi {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ioi 0) f) (hdiff : DifferentiableOn ℝ f (Ioi 0)) :
    MonotoneOn (deriv f) (Ioi 0) ∧ ContinuousOn (deriv f) (Ioi 0) := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ f x := fun x hx =>
    hdiff.differentiableAt (Ioi_mem_nhds hx)
  refine ⟨hconv.monotoneOn_deriv hd, fun x (hx : 0 < x) => ContinuousAt.continuousWithinAt ?_⟩
  have hsl : Tendsto (slope f x) (𝓝[≠] x) (𝓝 (deriv f x)) :=
    hasDerivAt_iff_tendsto_slope.mp (hd x hx).hasDerivAt
  have hcont : ∀ z, z ≠ x → ContinuousAt (slope f z) x := fun z hz => by
    rw [slope_fun_def_field]
    exact ((hd x hx).continuousAt.sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hz.symm)
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨z, hzb, hz0, hzx⟩ := (((hsl.mono_left (nhdsLT_le_nhdsNE x)).eventually
      (Ioi_mem_nhds hb)).and (Ioo_mem_nhdsLT hx)).exists
    rw [slope_comm] at hzb
    filter_upwards [(hcont z hzx.ne).eventually (Ioi_mem_nhds hzb), Ioi_mem_nhds hzx]
      with y hy (hzy : z < y)
    exact hy.trans_le (hconv.slope_le_deriv hz0 (hz0.trans hzy) hzy (hd y (hz0.trans hzy)))
  · obtain ⟨z, hzb, hxz : x < z⟩ := (((hsl.mono_left (nhdsGT_le_nhdsNE x)).eventually
      (Iio_mem_nhds hb)).and self_mem_nhdsWithin).exists
    rw [slope_comm] at hzb
    filter_upwards [(hcont z hxz.ne').eventually (Iio_mem_nhds hzb), Iio_mem_nhds hxz,
      Ioi_mem_nhds hx] with y hy (hyz : y < z) (hy0 : 0 < y)
    rw [slope_comm] at hy
    exact (hconv.deriv_le_slope hy0 (hy0.trans hyz) hyz (hd y hy0)).trans_lt hy

/-- Transport of `concaveOn_payoff_nonneg` from `Fin R` to any `[Fintype ι] [DecidableEq ι]`. -/
private theorem IsRegularMarketClearing.concaveOn_payoff_nonneg_fintype
    {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D)
    (hcard : 2 ≤ Fintype.card ι) {G : KellyGame ι} (hC : 0 < G.capacity)
    {i : ι} (hu : IsAdmissibleUtility (G.utility i)) {θ : ι → ℝ}
    (hθ : ∀ j, 0 ≤ θ j) (hnz : ∃ j, j ≠ i ∧ θ j ≠ 0) :
    ConcaveOn ℝ (Ici 0) (fun t => marketPayoff D G (Function.update θ i t) i) := by
  set e := Fintype.equivFin ι
  obtain ⟨j₀, hj₀_ne, hj₀_nz⟩ := hnz
  refine (hD.concaveOn_payoff_nonneg (Fintype.card ι) hcard G.capacity hC
    (G.utility i) hu (e i) (θ ∘ e.symm) (fun r => hθ (e.symm r))
    ⟨e j₀, fun heq => hj₀_ne (e.injective heq), by simp [hj₀_nz]⟩).congr fun t (ht0 : 0 ≤ t) => ?_
  have hupd_eq : Function.update (θ ∘ e.symm) (e i) t = Function.update θ i t ∘ e.symm := by
    funext r
    simp only [Function.comp_apply, Function.update_apply, e.symm_apply_eq]
  have h1 := (update_nonneg_and_sum hθ i ht0).1
  have h2 : ∃ j, Function.update θ i t j ≠ 0 :=
    ⟨j₀, by simp [Function.update_of_ne hj₀_ne, hj₀_nz]⟩
  have hp_eq : clearingPrice D G.capacity (Function.update (θ ∘ e.symm) (e i) t) =
      clearingPrice D G.capacity (Function.update θ i t) := by
    rw [hupd_eq, hD.clearingPrice_eq_invPriceScale (θ := Function.update θ i t ∘ e.symm)
      (by simpa using hcard) hC (fun r => h1 (e.symm r))
      ⟨e j₀, by simp [Function.update_of_ne hj₀_ne, hj₀_nz]⟩,
      hD.clearingPrice_eq_invPriceScale hcard hC h1 h2]
    simp only [Function.comp_apply, e.symm.sum_comp]
  simp only [marketPayoff_apply, marketAllocation_apply, hp_eq, Function.update_self]

/-- At any Nash equilibrium of `D ∈ 𝒟`, every user faces a strictly positive sum of competing bids
(so at least two users bid strictly positively). -/
theorem IsMarketNashEquilibrium.sum_erase_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℝ → ℝ → ℝ} {G : KellyGame ι} {θ : ι → ℝ} (hne : IsMarketNashEquilibrium D G θ)
    (hD : IsRegularMarketClearing D) (hcard : 2 ≤ Fintype.card ι) (hC : 0 < G.capacity)
    (i : ι) : 0 < ∑ j ∈ Finset.univ.erase i, θ j := by
  refine (Finset.sum_nonneg fun j _ => hne.nonneg j).lt_of_ne (Ne.symm fun hzero => ?_)
  have hsum_eq : ∑ j, θ j = θ i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hzero, add_zero]
  have hθi_pos : 0 < θ i := hsum_eq ▸ sum_pos_of_nonneg_exists_ne_zero hne.nonneg hne.exists_ne_zero
  set θ' := Function.update θ i (θ i / 2)
  obtain ⟨hθ'_nonneg, hsum_θ'⟩ := update_nonneg_and_sum hne.nonneg i (half_pos hθi_pos).le
  rw [hzero, add_zero] at hsum_θ'
  have hθ'_ne : ∃ j, θ' j ≠ 0 := ⟨i, by simp [θ', (half_pos hθi_pos).ne']⟩
  have halloc_θ : marketAllocation D G.capacity θ i = G.capacity := by
    rw [hD.marketAllocation_eq_kellyAllocation hcard hC hne.nonneg hne.exists_ne_zero]
    simp only [KellyGame.allocation, hsum_eq, mul_div_cancel_right₀ _ hθi_pos.ne']
  have halloc_θ' : marketAllocation D G.capacity θ' i = G.capacity := by
    rw [hD.marketAllocation_eq_kellyAllocation hcard hC hθ'_nonneg hθ'_ne]
    simp only [KellyGame.allocation, hsum_θ', Function.update_self,
      mul_div_cancel_right₀ _ (half_pos hθi_pos).ne']
  have hp_lt : clearingPrice D G.capacity θ' < clearingPrice D G.capacity θ := by
    rw [hD.clearingPrice_eq_invPriceScale hcard hC hθ'_nonneg hθ'_ne,
      hD.clearingPrice_eq_invPriceScale hcard hC hne.nonneg hne.exists_ne_zero, hsum_θ', hsum_eq]
    exact hD.strictMonoOn_invPriceScale (div_pos (half_pos hθi_pos) hC) (div_pos hθi_pos hC)
      (div_lt_div_of_pos_right (half_lt_self hθi_pos) hC)
  have hbr := hne.best_response i (θ i / 2) (half_pos hθi_pos).le hθ'_ne
  change marketPayoff D G θ' i ≤ marketPayoff D G θ i at hbr
  simp only [marketPayoff_apply, halloc_θ, halloc_θ'] at hbr
  nlinarith

/-- If every user faces positive competing bids, the total bid is positive. -/
theorem sum_pos_of_sum_erase_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i) (h : ∀ i, 0 < ∑ j ∈ Finset.univ.erase i, θ j) :
    0 < ∑ j, θ j :=
  (h (Classical.arbitrary ι)).trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => hθ j)

/-- Step 6 KKT characterization of Nash equilibria for `D ∈ 𝒟` ([Johari2007], Eqs. (21.31)–(21.32),
p. 556). -/
theorem IsRegularMarketClearing.isMarketNashEquilibrium_iff_kkt
    {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D)
    (hcard : 2 ≤ Fintype.card ι) {G : KellyGame ι} (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) {θ : ι → ℝ} :
    IsMarketNashEquilibrium D G θ ↔
      (∀ i, 0 ≤ θ i) ∧
      (∀ i, 0 < ∑ j ∈ Finset.univ.erase i, θ j) ∧
      (∀ i, derivWithin (G.utility i) (Ici 0) (G.allocation θ i) *
          (1 - G.allocation θ i / G.capacity) ≤
        invPriceScale D ((∑ j, θ j) / G.capacity) * (1 - G.allocation θ i / G.capacity) +
          ((∑ j, θ j) / G.capacity) * deriv (invPriceScale D) ((∑ j, θ j) / G.capacity) *
            (G.allocation θ i / G.capacity)) ∧
      (∀ i, 0 < G.allocation θ i →
        derivWithin (G.utility i) (Ici 0) (G.allocation θ i) *
          (1 - G.allocation θ i / G.capacity) =
        invPriceScale D ((∑ j, θ j) / G.capacity) * (1 - G.allocation θ i / G.capacity) +
          ((∑ j, θ j) / G.capacity) * deriv (invPriceScale D) ((∑ j, θ j) / G.capacity) *
            (G.allocation θ i / G.capacity)) := by
  set Λ := invPriceScale D
  set C := G.capacity
  let μ := (∑ j, θ j) / C
  let lhs (i : ι) := derivWithin (G.utility i) (Ici 0) (G.allocation θ i) *
    (1 - G.allocation θ i / C)
  let rhs (i : ι) := Λ μ * (1 - G.allocation θ i / C) +
    μ * deriv Λ μ * (G.allocation θ i / C)
  -- For each user `i` facing positive competing bids, the payoff of deviating to `t` is concave in
  -- `t` with slope `(lhs i - rhs i) / μ` at `θ i`, so `θ i` is a best response iff (21.31)–(21.32).
  have hbr_iff (i : ι) (hθ0 : ∀ j, 0 ≤ θ j) (hs : 0 < ∑ j ∈ Finset.univ.erase i, θ j) :
      (∀ t, 0 ≤ t → (∃ j, Function.update θ i t j ≠ 0) →
          marketPayoff D G (Function.update θ i t) i ≤ marketPayoff D G θ i) ↔
        lhs i ≤ rhs i ∧ (0 < G.allocation θ i → lhs i = rhs i) := by
    set s := ∑ j ∈ Finset.univ.erase i, θ j
    obtain ⟨k₀, hk₀_mem, hk₀_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs.ne'
    have hW_eq : θ i + s = ∑ j, θ j := Finset.add_sum_erase Finset.univ θ (Finset.mem_univ i)
    have hW_pos : 0 < ∑ j, θ j := by linarith [hθ0 i]
    have hμ_pos : 0 < μ := div_pos hW_pos hC
    have hpay_upd (t : ℝ) (ht0 : 0 ≤ t) :
        marketPayoff D G (Function.update θ i t) i =
          G.utility i (C * t / (t + s)) - (C * t / (t + s)) * Λ ((t + s) / C) := by
      obtain ⟨hupd_nonneg, hsum_upd⟩ := update_nonneg_and_sum hθ0 i ht0
      have hupd_ne : ∃ j, Function.update θ i t j ≠ 0 :=
        ⟨k₀, by simp [Function.update_of_ne (Finset.ne_of_mem_erase hk₀_mem), hk₀_nz]⟩
      rw [marketPayoff_apply, congrFun
        (hD.marketAllocation_eq_kellyAllocation hcard hC hupd_nonneg hupd_ne) i,
        hD.clearingPrice_eq_invPriceScale hcard hC hupd_nonneg hupd_ne]
      simp only [KellyGame.allocation, Function.update_self, hsum_upd, C, Λ]
      ring
    have hconc : ConcaveOn ℝ (Ici 0)
        (fun x => G.utility i (C * x / (x + s)) - (C * x / (x + s)) * Λ ((x + s) / C)) :=
      (hD.concaveOn_payoff_nonneg_fintype hcard hC (hU i) hθ0
        ⟨k₀, Finset.ne_of_mem_erase hk₀_mem, hk₀_nz⟩).congr fun x hx => hpay_upd x hx
    have hfrac : HasDerivAt (fun x : ℝ => C * x / (x + s)) (C * s / (θ i + s) ^ 2) (θ i) := by
      refine (((hasDerivAt_id' (θ i)).const_mul C).div ((hasDerivAt_id' (θ i)).add_const s)
        (by linarith [hθ0 i])).congr_deriv ?_
      ring
    have hmaps : MapsTo (fun x : ℝ => C * x / (x + s)) (Ici 0) (Ici 0) := fun x hx =>
      div_nonneg (mul_nonneg hC.le hx) (by linarith [mem_Ici.mp hx])
    have hdΛ : HasDerivAt Λ (deriv Λ ((θ i + s) / C)) ((θ i + s) / C) :=
      ((hD.differentiableOn_invPriceScale _ (hW_eq.symm ▸ hμ_pos)).differentiableAt
        (Ioi_mem_nhds (hW_eq.symm ▸ hμ_pos))).hasDerivAt
    have hd : HasDerivWithinAt
        (fun x => G.utility i (C * x / (x + s)) - (C * x / (x + s)) * Λ ((x + s) / C))
        ((lhs i - rhs i) / μ) (Ici 0) (θ i) := by
      refine (((hU i).hasDerivWithinAt (hmaps (hθ0 i))).comp (θ i) hfrac.hasDerivWithinAt hmaps
        |>.sub (hfrac.mul (hdΛ.comp (θ i)
          (((hasDerivAt_id' (θ i)).add_const s).div_const C))).hasDerivWithinAt).congr_deriv ?_
      dsimp only [Function.comp_apply, lhs, rhs, μ, KellyGame.allocation, C, Λ]
      rw [hW_eq, show s = ∑ j, θ j - θ i by linarith]
      field_simp [show G.capacity ≠ 0 from hC.ne', hW_pos.ne']
    have hiff := hconc.isMaxOn_Ici_iff (hθ0 i) hd
    rw [div_le_iff₀ hμ_pos, zero_mul, sub_nonpos,
      show 0 < θ i ↔ 0 < G.allocation θ i by
        rw [KellyGame.allocation, div_pos_iff_of_pos_right hW_pos, mul_pos_iff_of_pos_left hC],
      div_eq_zero_iff, or_iff_left hμ_pos.ne', sub_eq_zero] at hiff
    have h0 := hpay_upd (θ i) (hθ0 i)
    rw [Function.update_eq_self] at h0
    rw [← hiff, isMaxOn_iff]
    exact forall₂_congr fun t ht => by
      rw [hpay_upd t ht, h0, imp_iff_right
        ⟨k₀, by simp [Function.update_of_ne (Finset.ne_of_mem_erase hk₀_mem), hk₀_nz]⟩]
  refine ⟨fun hne => ?_, fun ⟨hθ0, herase, hle, heq⟩ => ?_⟩
  · have herase (i : ι) := hne.sum_erase_pos hD hcard hC i
    have h (i : ι) := (hbr_iff i hne.nonneg (herase i)).1 (hne.best_response i)
    exact ⟨hne.nonneg, herase, fun i => (h i).1, fun i => (h i).2⟩
  · have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨j₀, -, hj₀⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (sum_pos_of_sum_erase_pos hθ0 herase).ne'
    exact ⟨hθ0, ⟨j₀, hj₀⟩, fun i => (hbr_iff i hθ0 (herase i)).2 ⟨hle i, heq i⟩⟩

/-- `x` solves the one-dimensional complementarity problem of `g` on `[0, C]`: `x ∈ [0, C]`,
`g x ≤ 0`, and `g x = 0` whenever `x > 0` (the per-user KKT system (21.31)–(21.32)). -/
private def IsKKTPoint (g : ℝ → ℝ) (C x : ℝ) : Prop :=
  x ∈ Icc 0 C ∧ g x ≤ 0 ∧ (0 < x → g x = 0)

namespace IsKKTPoint

variable {g : ℝ → ℝ} {C x y : ℝ}

/-- For strictly decreasing `g`, the KKT point lies below every `y` with `g y < 0`. -/
private theorem le_of_neg (hg : StrictAntiOn g (Icc 0 C)) (hx : IsKKTPoint g C x)
    (hy : y ∈ Icc 0 C) (hgy : g y < 0) : x ≤ y :=
  not_lt.1 fun h => by linarith [hg hy hx.1 h, hx.2.2 (hy.1.trans_lt h)]

/-- For strictly decreasing `g`, the KKT point lies strictly below every `y > 0` with `g y < 0`. -/
private theorem lt_of_neg (hg : StrictAntiOn g (Icc 0 C)) (hx : IsKKTPoint g C x)
    (hy : y ∈ Icc 0 C) (hy0 : 0 < y) (hgy : g y < 0) : x < y :=
  not_le.1 fun h => by linarith [hg.antitoneOn hy hx.1 h, hx.2.2 (hy0.trans_le h)]

/-- For strictly decreasing `g`, the KKT point lies strictly above every `y` with `g y > 0`. -/
private theorem lt_of_pos (hg : StrictAntiOn g (Icc 0 C)) (hx : IsKKTPoint g C x)
    (hy : y ∈ Icc 0 C) (hgy : 0 < g y) : y < x :=
  not_le.1 fun h => by linarith [hg.antitoneOn hx.1 hy h, hx.2.1]

private theorem unique (hg : StrictAntiOn g (Icc 0 C)) (hx : IsKKTPoint g C x)
    (hy : IsKKTPoint g C y) : x = y := by
  have key : ∀ {a b}, IsKKTPoint g C a → IsKKTPoint g C b → a ≤ b := fun ha hb =>
    not_lt.1 fun h => by linarith [hg hb.1 ha.1 h, hb.2.1, ha.2.2 (hb.1.1.trans_lt h)]
  exact le_antisymm (key hx hy) (key hy hx)

/-- A continuous `g` on `[0, C]` with `g C < 0` has a KKT point (intermediate value theorem). -/
private theorem exists_of_continuousOn (hC : 0 ≤ C) (hcont : ContinuousOn g (Icc 0 C))
    (hgC : g C < 0) : ∃ x, IsKKTPoint g C x := by
  by_cases h0 : g 0 ≤ 0
  · exact ⟨0, ⟨le_rfl, hC⟩, h0, fun h => absurd h (lt_irrefl 0)⟩
  · obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' hC hcont ⟨hgC.le, (not_le.1 h0).le⟩
    exact ⟨x, hx, hgx.le, fun _ => hgx⟩

/-- Comparative statics of `IsKKTPoint`: if `g μ` decreases strictly in `μ` and strictly in `x`,
the KKT solution `sol μ` decreases in `μ` (strictly where positive). -/
private theorem antitone_param {gp : ℝ → ℝ → ℝ} {sol : ℝ → ℝ}
    (hsol : ∀ {μ}, 0 < μ → IsKKTPoint (gp μ) C (sol μ))
    (hanti : ∀ {μ}, 0 < μ → StrictAntiOn (gp μ) (Icc 0 C))
    (hdecr : ∀ {x}, x ∈ Icc 0 C → ∀ {μ₁ μ₂}, 0 < μ₁ → μ₁ < μ₂ → gp μ₂ x < gp μ₁ x)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hlt : μ₁ < μ₂) :
    sol μ₂ ≤ sol μ₁ ∧ (0 < sol μ₁ → sol μ₂ < sol μ₁) := by
  have h₁ := hsol hμ₁
  have h₂ := hsol (hμ₁.trans hlt)
  have ha := hanti (hμ₁.trans hlt)
  exact ⟨h₂.le_of_neg ha h₁.1 ((hdecr h₁.1 hμ₁ hlt).trans_le h₁.2.1),
    fun hpos => h₂.lt_of_neg ha h₁.1 hpos (by linarith [hdecr h₁.1 hμ₁ hlt, h₁.2.2 hpos])⟩

/-- Continuity of the unique `IsKKTPoint` solution in parameter `μ > 0`. -/
private theorem continuousOn_param {gp : ℝ → ℝ → ℝ} {sol : ℝ → ℝ}
    (hsol : ∀ {μ}, 0 < μ → IsKKTPoint (gp μ) C (sol μ))
    (hanti : ∀ {μ}, 0 < μ → StrictAntiOn (gp μ) (Icc 0 C))
    (hcont : ∀ x, ContinuousOn (fun μ => gp μ x) (Ioi 0)) :
    ContinuousOn sol (Ioi 0) := fun μ₀ (hμ₀ : 0 < μ₀) => by
  have h₀ := hsol hμ₀
  have hev (y U) (hU : U ∈ 𝓝 (gp μ₀ y)) : ∀ᶠ μ in 𝓝 μ₀, 0 < μ ∧ gp μ y ∈ U :=
    (eventually_gt_nhds hμ₀).and (((hcont y).continuousAt (Ioi_mem_nhds hμ₀)).eventually hU)
  refine ContinuousAt.continuousWithinAt (tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩)
  · rcases lt_or_ge b 0 with hb0 | hb0
    · filter_upwards [Ioi_mem_nhds hμ₀] with μ hμ using hb0.trans_le (hsol hμ).1.1
    filter_upwards [hev b _ (Ioi_mem_nhds (show 0 < gp μ₀ b by
      linarith [hanti hμ₀ ⟨hb0, hb.le.trans h₀.1.2⟩ h₀.1 hb, h₀.2.2 (hb0.trans_lt hb)]))]
      with μ ⟨hμ, hgμ⟩
    exact (hsol hμ).lt_of_pos (hanti hμ) ⟨hb0, hb.le.trans h₀.1.2⟩ hgμ
  · rcases lt_or_ge C b with hCb | hbC
    · filter_upwards [Ioi_mem_nhds hμ₀] with μ hμ using (hsol hμ).1.2.trans_lt hCb
    filter_upwards [hev b _ (Iio_mem_nhds
      ((hanti hμ₀ h₀.1 ⟨h₀.1.1.trans hb.le, hbC⟩ hb).trans_le h₀.2.1))] with μ ⟨hμ, hgμ⟩
    exact (hsol hμ).lt_of_neg (hanti hμ) ⟨h₀.1.1.trans hb.le, hbC⟩ (h₀.1.1.trans_lt hb) hgμ

end IsKKTPoint

/-- **Existence and uniqueness of the price-anticipating Nash equilibrium in `𝒟`** ([Johari2007],
§21.3, Theorem 21.10, Step 6, p. 556): for every mechanism `D ∈ 𝒟`, user type with
`2 ≤ Fintype.card ι`, positive capacity `G.capacity > 0`, and admissible utilities, there exists a
unique price-anticipating Nash equilibrium `θ`. -/
theorem IsRegularMarketClearing.existsUnique_isMarketNashEquilibrium
    {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D)
    (hcard : 2 ≤ Fintype.card ι) {G : KellyGame ι} (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) :
    ∃! θ, IsMarketNashEquilibrium D G θ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  set Λ := invPriceScale D
  set C := G.capacity
  obtain ⟨hΛ'_mono, hΛ'_cont⟩ := monotoneOn_and_continuousOn_deriv_of_convexOn_Ioi
    hD.convexOn_invPriceScale hD.differentiableOn_invPriceScale
  have hΛ_cont : ContinuousOn Λ (Ioi 0) := hD.convexOn_invPriceScale.continuousOn isOpen_Ioi
  -- The KKT slack (21.31)–(21.32) of user `i` at allocation `x` and scaled price `μ = ∑ θ / C`.
  set gap : ι → ℝ → ℝ → ℝ := fun i μ x => derivWithin (G.utility i) (Ici 0) x * (1 - x / C) -
    (Λ μ * (1 - x / C) + μ * deriv Λ μ * (x / C))
  have hgap_anti : ∀ i {μ}, 0 < μ → StrictAntiOn (gap i μ) (Icc 0 C) :=
      fun i {μ} hμ x hx y hy hxy => by
    have hw : x / C < y / C := div_lt_div_of_pos_right hxy hC
    have hw1 : 0 ≤ 1 - y / C := sub_nonneg.2 ((div_le_one hC).2 hy.2)
    simp only [gap]
    nlinarith [mul_le_mul_of_nonneg_right ((hU i).derivWithin_antitoneOn hx.1 hy.1 hxy.le) hw1,
      mul_lt_mul_of_pos_left (sub_lt_sub_left hw 1) ((hU i).derivWithin_pos hx.1),
      mul_le_mul_of_nonneg_right (hD.invPriceScale_le_mul_deriv hμ) (sub_nonneg.2 hw.le)]
  have hgap_cont : ∀ i μ, ContinuousOn (gap i μ) (Icc 0 C) := fun i μ =>
    (((hU i).continuousOn_derivWithin.mono Icc_subset_Ici_self).mul (by fun_prop)).sub (by fun_prop)
  have hgap_C : ∀ i {μ}, 0 < μ → gap i μ C < 0 := fun i {_} hμ => by
    simp only [gap, div_self hC.ne', sub_self, mul_zero, mul_one, zero_add, zero_sub,
      neg_neg_iff_pos]
    linarith [hD.invPriceScale_le_mul_deriv hμ, (hD.invPriceScale_spec hμ).1]
  have hgap_μ : ∀ i {x}, x ∈ Icc 0 C → ∀ {μ₁ μ₂}, 0 < μ₁ → μ₁ < μ₂ →
      gap i μ₂ x < gap i μ₁ x := fun i x hx μ₁ μ₂ hμ₁ hlt => by
    have hμ₂ := hμ₁.trans hlt
    have hΛlt := hD.strictMonoOn_invPriceScale hμ₁ hμ₂ hlt
    have hd₁ : 0 < deriv Λ μ₁ := by
      nlinarith [hD.invPriceScale_le_mul_deriv hμ₁, (hD.invPriceScale_spec hμ₁).1]
    have hPlt : μ₁ * deriv Λ μ₁ < μ₂ * deriv Λ μ₂ := by
      nlinarith [mul_le_mul_of_nonneg_left (hΛ'_mono hμ₁ hμ₂ hlt.le) hμ₂.le]
    have hw1 : 0 ≤ 1 - x / C := sub_nonneg.2 ((div_le_one hC).2 hx.2)
    simp only [gap]
    rcases (div_nonneg hx.1 hC.le).eq_or_lt with h0 | hpos
    · rw [← h0]
      linarith
    · nlinarith [mul_le_mul_of_nonneg_right hΛlt.le hw1, mul_lt_mul_of_pos_right hPlt hpos]
  have hgap_cont_μ : ∀ i x, ContinuousOn (fun μ => gap i μ x) (Ioi 0) := fun i x =>
    continuousOn_const.sub
      ((hΛ_cont.mul continuousOn_const).add ((continuousOn_id.mul hΛ'_cont).mul continuousOn_const))
  -- `sol i μ` is user `i`'s unique KKT allocation at scaled price `μ`.
  choose! sol hsol using fun i μ (hμ : 0 < μ) =>
    IsKKTPoint.exists_of_continuousOn hC.le (hgap_cont i μ) (hgap_C i hμ)
  have hsol_anti (i : ι) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hlt : μ₁ < μ₂) :=
    IsKKTPoint.antitone_param (hsol i _) (hgap_anti i) (hgap_μ i) hμ₁ hlt
  have hsol_cont (i : ι) : ContinuousOn (sol i) (Ioi 0) :=
    IsKKTPoint.continuousOn_param (hsol i _) (hgap_anti i) (hgap_cont_μ i)
  -- At high price `priceScale D M`, nobody buys; at low price `μ_lo`, everyone buys over `C / 2`.
  set M := ∑ i, derivWithin (G.utility i) (Ici 0) 0 + 1
  have hM (i : ι) : derivWithin (G.utility i) (Ici 0) 0 < M := by
    linarith [Finset.single_le_sum (fun j _ => ((hU j).derivWithin_pos le_rfl).le)
      (Finset.mem_univ i)]
  have hM_pos : 0 < M := ((hU (Classical.arbitrary ι)).derivWithin_pos le_rfl).trans (hM _)
  have hμ_hi : 0 < priceScale D M := hD.priceScale_pos hM_pos
  have hsum_hi : ∑ i, sol i (priceScale D M) < C :=
    (Finset.sum_nonpos fun i _ => (hsol i _ hμ_hi).le_of_neg (hgap_anti i hμ_hi) ⟨le_rfl, hC.le⟩
      (by
        simp only [gap, zero_div, sub_zero, mul_one, mul_zero, add_zero, Λ]
        rw [hD.invPriceScale_priceScale hM_pos]
        linarith [hM i])).trans_lt hC
  obtain ⟨i₁, hi₁⟩ := Finite.exists_min fun i => derivWithin (G.utility i) (Ici 0) (C / 2)
  set m := derivWithin (G.utility i₁) (Ici 0) (C / 2)
  have hm : 0 < m := (hU i₁).derivWithin_pos (by positivity)
  set μ_lo := priceScale D (m / 2) / 2
  have hμ_lo : 0 < μ_lo := half_pos (hD.priceScale_pos (half_pos hm))
  have hΛ2 : Λ (2 * μ_lo) = m / 2 :=
    (show 2 * μ_lo = priceScale D (m / 2) by ring) ▸ hD.invPriceScale_priceScale (half_pos hm)
  have htan : μ_lo * deriv Λ μ_lo ≤ Λ (2 * μ_lo) - Λ μ_lo := by
    have h := hD.convexOn_invPriceScale.neg.le_add_mul_of_hasDerivWithinAt (y := 2 * μ_lo) hμ_lo
      (by simpa using hμ_lo) ((hD.differentiableOn_invPriceScale _ hμ_lo).differentiableAt
        (Ioi_mem_nhds hμ_lo)).hasDerivAt.neg.hasDerivWithinAt
    simp only [Pi.neg_apply] at h
    linarith
  have hsum_lo : C < ∑ i, sol i μ_lo := by
    have hgt (i : ι) : C / 2 < sol i μ_lo :=
      (hsol i _ hμ_lo).lt_of_pos (hgap_anti i hμ_lo) ⟨by positivity, by linarith⟩ (by
        simp only [gap, show C / 2 / C = 1 / 2 by field_simp]
        linarith [hi₁ i, (hD.invPriceScale_spec hμ_lo).1])
    exact (by cast_nlinarith [hcard] : C ≤ Fintype.card ι * (C / 2)).trans_lt
      (by simpa using Finset.card_mul_lt_sum Finset.univ_nonempty fun i _ => hgt i)
  -- Intermediate value theorem for aggregate demand `∑ i, sol i μ` in `μ`.
  have hsub : uIcc μ_lo (priceScale D M) ⊆ Ioi 0 := fun μ hμ => (lt_min hμ_lo hμ_hi).trans_le hμ.1
  obtain ⟨μs, hμs_mem, hμs : ∑ i, sol i μs = C⟩ := intermediate_value_uIcc
    (continuousOn_finsetSum _ fun i _ => (hsol_cont i).mono hsub)
    (Set.mem_uIcc.2 (Or.inr ⟨hsum_hi.le, hsum_lo.le⟩) : C ∈ uIcc _ _)
  have hμs_pos : 0 < μs := hsub hμs_mem
  set θs : ι → ℝ := fun i => μs * sol i μs
  have hμ_θs : (∑ i, θs i) / C = μs := by
    simp only [θs, ← Finset.mul_sum, hμs, mul_div_cancel_right₀ _ hC.ne']
  have halloc (i : ι) : G.allocation θs i = sol i μs := by
    rw [G.allocation_eq_div_price hC.ne', KellyGame.price, hμ_θs]
    exact mul_div_cancel_left₀ _ hμs_pos.ne'
  have hkkt := fun θ => hD.isMarketNashEquilibrium_iff_kkt hcard hC hU (θ := θ)
  refine ⟨θs, (hkkt θs).2 ⟨fun i => mul_nonneg hμs_pos.le (hsol i μs hμs_pos).1.1, fun i => ?_,
    fun i => by
      rw [halloc, hμ_θs]
      exact sub_nonpos.1 (hsol i μs hμs_pos).2.1,
    fun i hi => by
      rw [halloc, hμ_θs]
      exact sub_eq_zero.1 ((hsol i μs hμs_pos).2.2 (halloc i ▸ hi))⟩,
    fun θ hθ => ?_⟩
  · rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i), hμs]
    exact mul_pos hμs_pos (sub_pos.2 ((hsol i μs hμs_pos).lt_of_neg (hgap_anti i hμs_pos)
      ⟨hC.le, le_rfl⟩ hC (hgap_C i hμs_pos)))
  -- Uniqueness: any equilibrium allocates `sol i μ` at its own `μ`, and `μ = μs`.
  obtain ⟨hθ0, herase, hle, heq⟩ := (hkkt θ).1 hθ
  have hW := sum_pos_of_sum_erase_pos hθ0 herase
  set μ := (∑ j, θ j) / C
  have hμ : 0 < μ := div_pos hW hC
  have hd (i : ι) : G.allocation θ i = sol i μ :=
    IsKKTPoint.unique (hgap_anti i hμ) ⟨⟨G.allocation_nonneg hC.le hθ0 i,
      G.allocation_le_capacity hC.le hθ0 i⟩, sub_nonpos.2 (hle i), fun h => sub_eq_zero.2 (heq i h)⟩
      (hsol i μ hμ)
  have hsum : ∑ i, sol i μ = C := by
    simp only [← hd]
    exact G.sum_allocation_eq_capacity hW.ne'
  have hdec {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hlt : μ₁ < μ₂) (hs : ∑ i, sol i μ₁ = C) :
      ∑ i, sol i μ₂ < C :=
    let ⟨i₀, _, hi₀⟩ := Finset.exists_pos_of_sum_pos (s := Finset.univ)
      (f := fun i => sol i μ₁) (by rwa [hs])
    hs ▸ Finset.sum_lt_sum (fun i _ => (hsol_anti i hμ₁ hlt).1)
      ⟨i₀, Finset.mem_univ _, (hsol_anti i₀ hμ₁ hlt).2 hi₀⟩
  have hμ_eq : μ = μs := by
    rcases lt_trichotomy μ μs with h | h | h
    · linarith [hdec hμ h hsum]
    · exact h
    · linarith [hdec hμs_pos h hμs]
  funext i
  have h : G.allocation θ i = θ i / μ := G.allocation_eq_div_price hC.ne' i
  rw [hd i, hμ_eq] at h
  simp only [θs, h, mul_div_cancel₀ _ hμs_pos.ne']

end NashEquilibrium

end Cslib.GameTheory
