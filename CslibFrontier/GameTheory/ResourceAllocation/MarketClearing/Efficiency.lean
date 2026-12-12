/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.MarketClearing.NashEquilibrium
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Price of anarchy and optimality of proportional sharing for regular mechanisms

Proves Steps 7–8 of [Johari2007], Theorem 21.10 ([JohariTsitsiklis2009]), together with
monotonicity and algebraic bounds for `elasticityEfficiencyBound`:
* `IsRegularMarketClearing.le_efficiencyRatio` and
  `IsRegularMarketClearing.exists_nash_welfare_ratio_lt`: lower-bound and upper-witness interface.
* `IsRegularMarketClearing.efficiencyRatio_le_three_fourths`: every `D ∈ 𝒟` has worst-case Nash
  efficiency ratio at most `3 / 4`.
* `IsRegularMarketClearing.efficiencyRatio_eq_three_fourths_iff`: equality holds iff
  `D(p, θ) = Δ * θ / p` for some `Δ > 0`.
-/

public section

open Filter Set
open scoped Topology

namespace Cslib.GameTheory

/-! ### Properties of `elasticityEfficiencyBound` (`G(c)`) -/

section ElasticityBound

@[simp]
theorem elasticityEfficiencyBound_one : elasticityEfficiencyBound 1 = 3 / 4 := by
  rw [elasticityEfficiencyBound_def, Real.sqrt_one]
  norm_num

/-- Equivalence with Eq. (21.38) of [Johari2007] (p. 558) for `c > 1`:
`G(c) = (2 c √c - 3 c + 1) / (c - 1) ^ 2`. -/
theorem elasticityEfficiencyBound_eq_of_one_lt {c : ℝ} (hc : 1 < c) :
    elasticityEfficiencyBound c = (2 * c * Real.sqrt c - 3 * c + 1) / (c - 1) ^ 2 := by
  rw [elasticityEfficiencyBound_def]
  set s := Real.sqrt c
  have hs_gt : 1 < s := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hc
  have hs_sq : s ^ 2 = c := Real.sq_sqrt (by linarith)
  rw [← hs_sq]
  field_simp [show s - 1 ≠ 0 by linarith, show s + 1 ≠ 0 by linarith,
    show s ^ 2 - 1 ≠ 0 by nlinarith]
  ring

/-- `elasticityEfficiencyBound` (`G(c)`) is strictly decreasing on `[1, ∞)` ([Johari2007],
Figure 21.1, p. 558). -/
theorem elasticityEfficiencyBound_strictAntiOn :
    StrictAntiOn elasticityEfficiencyBound (Ici 1) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  rw [elasticityEfficiencyBound_def, elasticityEfficiencyBound_def]
  set s₁ := Real.sqrt c₁
  set s₂ := Real.sqrt c₂
  have hs₁_ge : 1 ≤ s₁ := Real.sqrt_one ▸ Real.sqrt_le_sqrt hc₁
  have hs_lt : s₁ < s₂ := Real.sqrt_lt_sqrt (by linarith [mem_Ici.mp hc₁]) hlt
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hdiff : (2 * s₁ + 1) * (s₂ + 1) ^ 2 - (2 * s₂ + 1) * (s₁ + 1) ^ 2 =
      (s₂ - s₁) * (2 * s₁ * s₂ + s₁ + s₂) := by ring
  linarith [mul_pos (show 0 < s₂ - s₁ by linarith) (show 0 < 2 * s₁ * s₂ + s₁ + s₂ by nlinarith)]

theorem elasticityEfficiencyBound_le_three_fourths {c : ℝ} (hc : 1 ≤ c) :
    elasticityEfficiencyBound c ≤ 3 / 4 := by
  rw [← elasticityEfficiencyBound_one]
  exact elasticityEfficiencyBound_strictAntiOn.antitoneOn le_rfl hc hc

/-- Algebraic minimization of `F(y; c) = (1 - y)^2 / (1 + (c - 1) y) + y` on `[0, 1]`
([Johari2007], Eq. (21.37), p. 557). -/
theorem elasticityEfficiencyBound_le_F {c y : ℝ} (hc : 1 ≤ c) (hy0 : 0 ≤ y) :
    elasticityEfficiencyBound c ≤ (1 - y) ^ 2 / (1 + (c - 1) * y) + y := by
  rw [elasticityEfficiencyBound_def]
  set s := Real.sqrt c
  have hs_sq : s ^ 2 = c := Real.sq_sqrt (by linarith)
  have hden1 : 0 < 1 + (c - 1) * y := by nlinarith [mul_nonneg (sub_nonneg.2 hc) hy0]
  rw [div_add' _ _ _ hden1.ne', div_le_div_iff₀ (by positivity) hden1, ← hs_sq]
  -- cross-multiplied, the gap is the perfect square `s² ((s + 1) y - 1)²`
  have hdiff : ((1 - y) ^ 2 + y * (1 + (s ^ 2 - 1) * y)) * (s + 1) ^ 2 -
      (2 * s + 1) * (1 + (s ^ 2 - 1) * y) = s ^ 2 * ((s + 1) * y - 1) ^ 2 := by ring
  linarith [mul_nonneg (sq_nonneg s) (sq_nonneg ((s + 1) * y - 1))]

end ElasticityBound

/-! ### Steps 7–8 of Theorem 21.10: optimality of proportional sharing -/

section EfficiencyOptimality

/-- Worst-case Nash-to-optimum aggregate welfare ratio `ρ(D)` of a market-clearing mechanism `D`
over all finite instances with `R ≥ 2` users, positive capacity `C > 0`, and nonnegative
admissible utilities (`IsAdmissibleUtility` with `U_r(0) ≥ 0`, [Johari2007], §21.3, p. 554). On
`IsRegularMarketClearing`, every such instance admits a unique Nash equilibrium, so the source's
`-∞` convention when an instance lacks a Nash equilibrium never triggers. -/
noncomputable def efficiencyRatio (D : ℝ → ℝ → ℝ) : ℝ :=
  sInf { ρ : ℝ | ∃ (R : ℕ) (_ : 2 ≤ R) (G : KellyGame (Fin R)) (d θ : Fin R → ℝ),
    0 < G.capacity ∧
    (∀ r, IsAdmissibleUtility (G.utility r)) ∧
    (∀ r, 0 ≤ G.utility r 0) ∧
    G.IsSocialOptimum d ∧
    IsMarketNashEquilibrium D G θ ∧
    ρ = G.welfare (marketAllocation D G.capacity θ) / G.welfare d }

private def efficiencyRatioSet (D : ℝ → ℝ → ℝ) : Set ℝ :=
  { ρ : ℝ | ∃ (R : ℕ) (_ : 2 ≤ R) (G : KellyGame (Fin R)) (d θ : Fin R → ℝ),
    0 < G.capacity ∧
    (∀ r, IsAdmissibleUtility (G.utility r)) ∧
    (∀ r, 0 ≤ G.utility r 0) ∧
    G.IsSocialOptimum d ∧
    IsMarketNashEquilibrium D G θ ∧
    ρ = G.welfare (marketAllocation D G.capacity θ) / G.welfare d }

private theorem welfare_pos_of_isSocialOptimum {ι : Type*} [Fintype ι] [Nonempty ι]
    {G : KellyGame ι} {d : ι → ℝ} (hd : G.IsSocialOptimum d) (hC : 0 < G.capacity)
    (hU : ∀ r, IsAdmissibleUtility (G.utility r)) (hU0 : ∀ r, 0 ≤ G.utility r 0) :
    0 < G.welfare d := by
  classical
  have hsum_d : ∑ r, d r = G.capacity :=
    hd.sum_eq_capacity fun r => (hU r).strictMonoOn.mono fun _ hz => hz.1
  obtain ⟨r₀, -, hr₀⟩ := Finset.exists_pos_of_sum_pos (s := Finset.univ) (f := d) (by rwa [hsum_d])
  unfold KellyGame.welfare
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
  have h0 : 0 < G.utility r₀ (d r₀) :=
    lt_of_le_of_lt (hU0 r₀) ((hU r₀).strictMonoOn le_rfl (hd.1.1 r₀) hr₀)
  have hrest : 0 ≤ ∑ r ∈ Finset.univ.erase r₀, G.utility r (d r) :=
    Finset.sum_nonneg fun r _ =>
      le_trans (hU0 r) ((hU r).strictMonoOn.monotoneOn le_rfl (hd.1.1 r) (hd.1.1 r))
  linarith

private theorem bddBelow_efficiencyRatioSet (D : ℝ → ℝ → ℝ) (hD : IsSmoothMarketClearing D) :
    BddBelow (efficiencyRatioSet D) := by
  refine ⟨0, ?_⟩
  rintro ρ ⟨R, hR, G, d, θ, hC, hU, hU0, hd, hne, rfl⟩
  have hfeas_ne := hD.isFeasibleAllocation_marketAllocation (by simpa using hR) hC
    hne.nonneg hne.exists_ne_zero
  have hw_ne_nonneg : 0 ≤ G.welfare (marketAllocation D G.capacity θ) :=
    Finset.sum_nonneg fun r _ => by
      have hmono := (hU r).strictMonoOn.monotoneOn le_rfl (hfeas_ne.1 r) (hfeas_ne.1 r)
      linarith [hU0 r]
  have : Nonempty (Fin R) := Fin.pos_iff_nonempty.mp (by omega)
  exact div_nonneg hw_ne_nonneg (welfare_pos_of_isSocialOptimum hd hC hU hU0).le

private theorem nonempty_efficiencyRatioSet {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D) :
    (efficiencyRatioSet D).Nonempty := by
  set G : KellyGame (Fin 2) := ⟨1, fun _ x => 1 * x⟩
  have hU : ∀ r : Fin 2, IsAdmissibleUtility (G.utility r) :=
    fun _ => KellyGame.isAdmissibleUtility_linear zero_lt_one
  obtain ⟨d, hd⟩ := KellyGame.exists_isSocialOptimum (G := G) zero_le_one
    (fun r => (hU r).continuousOn.mono fun _ hz => hz.1)
  obtain ⟨θ, hne, _⟩ := hD.existsUnique_isMarketNashEquilibrium (G := G) (by decide) zero_lt_one hU
  exact ⟨_, 2, le_rfl, G, d, θ, zero_lt_one, hU, fun _ => by simp [G], hd, hne, rfl⟩

/-- Lower bound on `efficiencyRatio D`: if every admissible nonnegative instance with `R ≥ 2` and
`C > 0` satisfies `b * G.welfare d ≤ G.welfare (marketAllocation D G.capacity θ)` at Nash
equilibrium `θ`, then `b ≤ efficiencyRatio D`. -/
theorem IsRegularMarketClearing.le_efficiencyRatio {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) {b : ℝ}
    (hb : ∀ (R : ℕ), 2 ≤ R → ∀ (G : KellyGame (Fin R)) (d θ : Fin R → ℝ),
      0 < G.capacity → (∀ r, IsAdmissibleUtility (G.utility r)) → (∀ r, 0 ≤ G.utility r 0) →
      G.IsSocialOptimum d → IsMarketNashEquilibrium D G θ →
      b * G.welfare d ≤ G.welfare (marketAllocation D G.capacity θ)) :
    b ≤ efficiencyRatio D := by
  refine le_csInf (nonempty_efficiencyRatioSet hD) ?_
  rintro ρ ⟨R, hR, G, d, θ, hC, hU, hU0, hd, hne, rfl⟩
  have : Nonempty (Fin R) := Fin.pos_iff_nonempty.mp (by omega)
  rw [le_div_iff₀ (welfare_pos_of_isSocialOptimum hd hC hU hU0)]
  exact hb R hR G d θ hC hU hU0 hd hne

/-- Upper-witness extraction from `efficiencyRatio D`: for any `t > efficiencyRatio D`, there
exists a finite admissible nonnegative instance whose Nash-to-optimum welfare ratio is strictly
below `t`. -/
theorem IsRegularMarketClearing.exists_nash_welfare_ratio_lt {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) {t : ℝ} (ht : efficiencyRatio D < t) :
    ∃ (R : ℕ) (_ : 2 ≤ R) (G : KellyGame (Fin R)) (d θ : Fin R → ℝ),
      0 < G.capacity ∧
      (∀ r, IsAdmissibleUtility (G.utility r)) ∧
      (∀ r, 0 ≤ G.utility r 0) ∧
      G.IsSocialOptimum d ∧
      IsMarketNashEquilibrium D G θ ∧
      G.welfare (marketAllocation D G.capacity θ) / G.welfare d < t := by
  obtain ⟨ρ, ⟨R, hR, G, d, θ, hC, hU, hU0, hd, hne, rfl⟩, hlt⟩ :=
    (csInf_lt_iff (bddBelow_efficiencyRatioSet D hD.smooth) (nonempty_efficiencyRatioSet hD)).mp ht
  exact ⟨R, hR, G, d, θ, hC, hU, hU0, hd, hne, hlt⟩

/-- Step 7 of Theorem 21.10 ([Johari2007], p. 557): for every `D ∈ 𝒟` and `μ > 0`,
`efficiencyRatio D ≤ elasticityEfficiencyBound (μ * deriv Λ μ / Λ μ)`. -/
theorem IsRegularMarketClearing.efficiencyRatio_le_elasticityEfficiencyBound
    {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D) {μ : ℝ} (hμ : 0 < μ) :
    efficiencyRatio D ≤
      elasticityEfficiencyBound (μ * deriv (invPriceScale D) μ / invPriceScale D μ) := by
  set Λ := invPriceScale D
  have hΛμ_pos : 0 < Λ μ := (hD.invPriceScale_spec hμ).1
  set c := μ * deriv Λ μ / Λ μ
  have hc_ge : 1 ≤ c := (one_le_div hΛμ_pos).mpr (hD.invPriceScale_le_mul_deriv hμ)
  set s := Real.sqrt c
  have hs_ge : 1 ≤ s := Real.sqrt_one ▸ Real.sqrt_le_sqrt hc_ge
  have hs_pos : 0 < s := zero_lt_one.trans_le hs_ge
  have hμd_eq : μ * deriv Λ μ = s ^ 2 * Λ μ := by
    rw [Real.sq_sqrt (by linarith), div_mul_cancel₀ _ hΛμ_pos.ne']
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  set A := (s + 1) * Λ μ
  have hA_pos : 0 < A := by positivity
  set d₁ := 1 / (s + 1)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max s (s ^ 4 / ε)) 2)
  have hn_gt_err : s ^ 4 / ε < (n : ℝ) :=
    (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hn)
  have hn_gt_s : s < (n : ℝ) := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hn)
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast hs_pos.trans hn_gt_s)
  set d := s / ((n : ℝ) * (s + 1))
  set Den := (n : ℝ) * (s + 1) - s
  have hDen_eq : Den = (n : ℝ) * (s + 1) - s := rfl
  have hden_pos : 0 < Den := by nlinarith [hDen_eq, hn_gt_s, hs_ge]
  set α := Λ μ * (1 + s ^ 3 / Den)
  have hs3_le : s ^ 3 / Den ≤ s :=
    (div_le_iff₀ hden_pos).2 (by nlinarith [hDen_eq, hn_gt_s, hs_ge])
  have hα_le_A : α ≤ A := by nlinarith [hΛμ_pos, hs3_le]
  set slope : Fin (n + 1) → ℝ := fun r => if r = 0 then A else α
  set alloc : Fin (n + 1) → ℝ := fun r => if r = 0 then d₁ else d
  set G_inst : KellyGame (Fin (n + 1)) := ⟨1, fun r x => slope r * x⟩
  set θ_inst : Fin (n + 1) → ℝ := fun r => μ * alloc r
  have hU_inst (r) : IsAdmissibleUtility (G_inst.utility r) :=
    KellyGame.isAdmissibleUtility_linear (by dsimp only [slope]; split_ifs <;> positivity)
  have halloc_pos (r) : 0 ≤ alloc r := by
    dsimp only [alloc]
    split_ifs <;> positivity
  have hθ0_inst (r) : 0 ≤ θ_inst r := mul_nonneg hμ.le (halloc_pos r)
  have hnd : (n : ℝ) * d = s / (s + 1) := by
    dsimp only [d]
    field_simp
  have hsum_alloc : ∑ r, alloc r = 1 := by
    simp only [Fin.sum_univ_succ, alloc, ↓reduceIte, Fin.succ_ne_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hnd, d₁]
    field_simp [(by positivity : s + 1 ≠ 0)]
    ring
  have hsum_θ_inst : ∑ r, θ_inst r = μ := by simp [θ_inst, ← Finset.mul_sum, hsum_alloc]
  have halloc_eq (r) : G_inst.allocation θ_inst r = alloc r := by
    simp only [KellyGame.allocation, G_inst, hsum_θ_inst, θ_inst, one_mul,
      mul_div_cancel_left₀ _ hμ.ne']
  have hne_inst : IsMarketNashEquilibrium D G_inst θ_inst := by
    rw [hD.isMarketNashEquilibrium_iff_kkt (by simpa using hn1) zero_lt_one hU_inst]
    have hμ_eq : (∑ j, θ_inst j) / G_inst.capacity = μ := by simp [G_inst, hsum_θ_inst]
    have hfoc (r) : derivWithin (G_inst.utility r) (Ici 0) (G_inst.allocation θ_inst r) *
          (1 - G_inst.allocation θ_inst r / G_inst.capacity) =
        Λ μ * (1 - G_inst.allocation θ_inst r / G_inst.capacity) +
          μ * deriv Λ μ * (G_inst.allocation θ_inst r / G_inst.capacity) := by
      rw [halloc_eq r, KellyGame.derivWithin_linear (halloc_pos r)]
      simp only [G_inst, slope, alloc, div_one, hμd_eq]
      split_ifs
      · dsimp only [A, d₁]
        field_simp [(by positivity : s + 1 ≠ 0)]
        ring
      · dsimp only [α, d]
        field_simp [hden_pos.ne']
        dsimp only [Den]
        ring
    refine ⟨hθ0_inst, fun r => ?_, fun r => (hμ_eq ▸ hfoc r).le, fun r _ => hμ_eq ▸ hfoc r⟩
    have halloc_lt : alloc r < 1 := by
      dsimp only [alloc, d₁, d]
      split_ifs <;> rw [div_lt_one (by positivity)] <;> nlinarith
    linarith [Finset.add_sum_erase Finset.univ θ_inst (Finset.mem_univ r),
      mul_lt_mul_of_pos_left halloc_lt hμ]
  set opt : Fin (n + 1) → ℝ := Pi.single 0 1
  have hopt_w : G_inst.welfare opt = A := by
    simp [KellyGame.welfare, Fin.sum_univ_succ, opt, G_inst, slope]
  have hopt_inst : G_inst.IsSocialOptimum opt :=
    ⟨⟨fun r => by by_cases hr : r = 0 <;> simp [opt, hr], by simp [opt, G_inst]⟩,
      fun x hx => hopt_w ▸ calc G_inst.welfare x ≤ ∑ r, A * x r := Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_right (by dsimp only [slope]; split_ifs <;> linarith) (hx.1 r)
        _ = A * ∑ r, x r := (Finset.mul_sum ..).symm
        _ ≤ A := mul_le_of_le_one_right hA_pos.le hx.2⟩
  refine (csInf_le (bddBelow_efficiencyRatioSet D hD.smooth)
    ⟨n + 1, by omega, G_inst, opt, θ_inst, zero_lt_one, hU_inst,
      fun _ => by simp [G_inst], hopt_inst, hne_inst, rfl⟩).trans_lt ?_
  rw [hD.marketAllocation_eq_kellyAllocation (by simpa using hn1) zero_lt_one hθ0_inst
    hne_inst.exists_ne_zero, KellyGame.welfare, hopt_w, elasticityEfficiencyBound_def]
  simp only [halloc_eq, Fin.sum_univ_succ, G_inst, slope, alloc, ↓reduceIte, Fin.succ_ne_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hratio_eq : (A * d₁ + (n : ℝ) * (α * d)) / A =
      (2 * s + 1) / (s + 1) ^ 2 + s ^ 4 / ((s + 1) ^ 2 * Den) := by
    rw [show (n : ℝ) * (α * d) = α * ((n : ℝ) * d) by ring, hnd]
    dsimp only [A, d₁, α]
    field_simp
    ring
  rw [show (2 * Real.sqrt c + 1) / (Real.sqrt c + 1) ^ 2 = (2 * s + 1) / (s + 1) ^ 2 from rfl,
    hratio_eq]
  have herr_lt : s ^ 4 / ((s + 1) ^ 2 * Den) < ε :=
    (div_lt_iff₀ (mul_pos (by positivity) hden_pos)).2 (by
      have h1 := (div_lt_iff₀ hε).1 hn_gt_err
      nlinarith [show (n : ℝ) ≤ (s + 1) ^ 2 * Den by nlinarith [hDen_eq, hn_gt_s, hs_ge]])
  linarith

/-- **Upper bound on the efficiency of mechanisms in `𝒟`** ([Johari2007], §21.3,
Theorem 21.10(iii); [JohariTsitsiklis2009]): every regular smooth market-clearing
mechanism `D ∈ 𝒟` has worst-case price-anticipating Nash efficiency ratio at most `3 / 4`. -/
theorem IsRegularMarketClearing.efficiencyRatio_le_three_fourths {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) :
    efficiencyRatio D ≤ 3 / 4 :=
  (hD.efficiencyRatio_le_elasticityEfficiencyBound zero_lt_one).trans <|
    elasticityEfficiencyBound_le_three_fourths <|
      (one_le_div (hD.invPriceScale_spec zero_lt_one).1).2
        (hD.invPriceScale_le_mul_deriv zero_lt_one)

/-- Any mechanism `D ∈ 𝒟` of the rescaled Kelly form `D(p, θ) = Δ * θ / p` (`Δ > 0`) achieves
exact worst-case efficiency ratio `3 / 4`. -/
private theorem IsRegularMarketClearing.efficiencyRatio_eq_three_fourths_of_scaledKelly
    {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D) {Δ : ℝ} (hΔ : 0 < Δ)
    (hD_eq : ∀ p, 0 < p → ∀ θ, 0 ≤ θ → D p θ = Δ * θ / p) :
    efficiencyRatio D = 3 / 4 := by
  have hB_eq : ∀ p, 0 < p → priceScale D p = p / Δ := fun p hp => by
    have h1 := hD.demand_eq_div_priceScale hp zero_le_one
    rw [hD_eq p hp 1 zero_le_one] at h1
    have hBp := (hD.priceScale_pos hp).ne'
    field_simp [hBp, hp.ne', hΔ.ne'] at h1 ⊢
    linarith
  have hclear_eq : ∀ {R : ℕ}, 2 ≤ R → ∀ {C : ℝ}, 0 < C →
      ∀ {θ : Fin R → ℝ}, (∀ i, 0 ≤ θ i) → (∃ i, θ i ≠ 0) →
        clearingPrice D C θ = Δ * (∑ i, θ i) / C := fun {R} hR {C} hC {θ} hθ hne => by
    have hW_pos := sum_pos_of_nonneg_exists_ne_zero hθ hne
    rw [hD.clearingPrice_eq_iff_priceScale (by simpa using hR) hC hθ hne]
    refine ⟨by positivity, ?_⟩
    rw [hB_eq _ (by positivity)]
    field_simp [hΔ.ne', hC.ne']
  refine le_antisymm hD.efficiencyRatio_le_three_fourths <|
    hD.le_efficiencyRatio fun R hR G d θ hC hU hU0 hd hne => ?_
  set w : Fin R → ℝ := fun r => Δ * θ r
  have halloc_scale (θb : Fin R → ℝ) :
      G.allocation (fun j => Δ * θb j) = G.allocation θb := funext fun r => by
    simp only [KellyGame.allocation, ← Finset.mul_sum]
    by_cases hW : ∑ j, θb j = 0
    · simp [hW]
    · field_simp [hΔ.ne', hW]
  have hpay_eq (r : Fin R) (θb : Fin R → ℝ) (hθb0 : ∀ j, 0 ≤ θb j) (hθbne : ∃ j, θb j ≠ 0) :
      marketPayoff D G θb r = G.payoff (fun j => Δ * θb j) r := by
    have hW_pos := sum_pos_of_nonneg_exists_ne_zero hθb0 hθbne
    rw [marketPayoff_apply, KellyGame.payoff, halloc_scale,
      hD.marketAllocation_eq_kellyAllocation (by simpa using hR) hC hθb0 hθbne,
      hclear_eq hR hC hθb0 hθbne]
    simp only [KellyGame.allocation]
    congr 1
    field_simp [hC.ne', hW_pos.ne']
  have hkelly_ne : G.IsNashEquilibrium w := by
    refine ⟨fun r => mul_nonneg hΔ.le (hne.nonneg r), fun r t ht0 => ?_⟩
    obtain ⟨k₀, hk₀_mem, hk₀_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (hne.sum_erase_pos hD (by simpa using hR) hC r).ne'
    have hnz_upd : ∃ j, Function.update θ r (t / Δ) j ≠ 0 :=
      ⟨k₀, by simp [Function.update_of_ne (Finset.ne_of_mem_erase hk₀_mem), hk₀_nz]⟩
    have hbr := hne.best_response r (t / Δ) (div_nonneg ht0 hΔ.le) hnz_upd
    rw [hpay_eq r _ (update_nonneg_and_sum hne.nonneg r (div_nonneg ht0 hΔ.le)).1 hnz_upd,
      hpay_eq r θ hne.nonneg hne.exists_ne_zero] at hbr
    have hupd_w : (fun j => Δ * Function.update θ r (t / Δ) j) = Function.update w r t :=
      funext fun j => by
        by_cases hj : j = r
        · simp [w, hj, mul_div_cancel₀ _ hΔ.ne']
        · simp [w, hj]
    rwa [hupd_w] at hbr
  rw [hD.marketAllocation_eq_kellyAllocation (by simpa using hR) hC hne.nonneg hne.exists_ne_zero,
    ← halloc_scale θ]
  exact hkelly_ne.three_fourths_welfare_le hC hU hU0 hd.1

/-- **Johari–Tsitsiklis optimality of proportional sharing** ([Johari2007], §21.3,
Theorem 21.10(iii); [JohariTsitsiklis2009]): for any regular smooth market-clearing
mechanism `D ∈ 𝒟`, its worst-case Nash efficiency ratio equals `3 / 4` if and only if `D` is
Kelly's proportional sharing mechanism up to a positive scalar factor `Δ > 0`, i.e.,
`D(p, θ) = Δ * θ / p` for all `p > 0` and `θ ≥ 0`. -/
theorem IsRegularMarketClearing.efficiencyRatio_eq_three_fourths_iff {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) :
    efficiencyRatio D = 3 / 4 ↔
      ∃ Δ > 0, ∀ p, 0 < p → ∀ θ, 0 ≤ θ → D p θ = Δ * θ / p := by
  refine ⟨fun heq34 => ?_, fun ⟨Δ, hΔ, hD_eq⟩ =>
    hD.efficiencyRatio_eq_three_fourths_of_scaledKelly hΔ hD_eq⟩
  set Λ := invPriceScale D
  have hΨ_eq_one : ∀ μ, 0 < μ → μ * deriv Λ μ = Λ μ := fun μ hμ => by
    have hΛμ_pos : 0 < Λ μ := (hD.invPriceScale_spec hμ).1
    have hge1 : 1 ≤ μ * deriv Λ μ / Λ μ := (one_le_div hΛμ_pos).2 (hD.invPriceScale_le_mul_deriv hμ)
    refine (div_eq_one_iff_eq hΛμ_pos.ne').1 <| le_antisymm (not_lt.1 fun hgt1 => ?_) hge1
    have hlt := elasticityEfficiencyBound_strictAntiOn le_rfl hge1 hgt1
    rw [elasticityEfficiencyBound_one] at hlt
    linarith [hD.efficiencyRatio_le_elasticityEfficiencyBound hμ]
  set q : ℝ → ℝ := fun μ => Λ μ / μ
  have hq_deriv_zero : EqOn (deriv q) 0 (Ioi 0) := fun μ (hμ : 0 < μ) => by
    have hdΛ := ((hD.differentiableOn_invPriceScale μ hμ).differentiableAt
      (Ioi_mem_nhds hμ)).hasDerivAt
    have hdq : HasDerivAt q ((deriv Λ μ * μ - Λ μ * 1) / μ ^ 2) μ :=
      hdΛ.div (hasDerivAt_id' μ) hμ.ne'
    rw [hdq.deriv, Pi.zero_apply, show deriv Λ μ * μ - Λ μ * 1 = 0 by linarith [hΨ_eq_one μ hμ],
      zero_div]
  have hq_diff : DifferentiableOn ℝ q (Ioi 0) :=
    hD.differentiableOn_invPriceScale.div differentiableOn_id fun μ hμ => (mem_Ioi.1 hμ).ne'
  set Δ := Λ 1
  have hΔ_pos : 0 < Δ := (hD.invPriceScale_spec zero_lt_one).1
  have hΛ_lin : ∀ μ, 0 < μ → Λ μ = Δ * μ := fun μ hμ => by
    have hconst := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hq_diff
      hq_deriv_zero hμ (zero_lt_one : (1 : ℝ) ∈ Ioi 0)
    exact (div_eq_iff hμ.ne').1 (by simpa only [q, div_one] using hconst)
  refine ⟨Δ, hΔ_pos, fun p hp θ hθ => ?_⟩
  have hBp : priceScale D p = p / Δ := by
    have h1 := hΛ_lin (priceScale D p) (hD.priceScale_pos hp)
    dsimp only [Λ] at h1
    rw [hD.invPriceScale_priceScale hp] at h1
    field_simp [hΔ_pos.ne']
    linarith
  rw [hD.demand_eq_div_priceScale hp hθ, hBp]
  field_simp [hp.ne', hΔ_pos.ne']

end EfficiencyOptimality

end Cslib.GameTheory
