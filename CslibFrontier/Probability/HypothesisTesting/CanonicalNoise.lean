/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.HypothesisTesting.TradeOff
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.CDF
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical noise distributions for hypothesis-testing trade-off functions

This module develops the pure-probability theory of **canonical noise distributions (CNDs)**
introduced by [AwanVadhan2023] (§2.1, §3, and Appendix F):

* **Nontrivial trade-off functions and unique fixed point:** a trade-off function `f` is
  *nontrivial* (`IsNontrivialTradeOff f`) when `f α < 1 - α` for some `α ∈ (0, 1)`
  ([AwanVadhan2023, §2.1, p. 5]). Every nontrivial trade-off function satisfies `f α < 1 - α` on
  all of `(0, 1)`, has a unique fixed point `c = tradeOffFixedPoint f ∈ [0, 1 / 2)` with `f c = c`,
  and iterating `α ↦ 1 - f α` from any point in `(c, 1]` converges to `1`
  ([AwanVadhan2023, Lemma F.4, App. F, p. 7]).
* **Quantile function and Galois inequalities:** `cdfQuantile F p = sInf {x : ℝ | p ≤ F x}`
  satisfies `cdfQuantile F p ≤ x ↔ p ≤ F x` (`cdfQuantile_le_iff`), `F (cdfQuantile F p) = p`
  for continuous CDFs on `(0, 1)` (`cdf_cdfQuantile`), and `cdfQuantile F (F t) ≤ t` when
  `0 < F t` ([AwanVadhan2023, §2, p. 4; Lemmas F.1–F.2, App. F, p. 5]).
* **Canonical noise distributions and recurrence:** a probability measure `μ` on `ℝ` is a CND for
  `f` (`IsCND μ f`, [AwanVadhan2023, Definition 3.1, p. 7]) when `cdf μ` is continuous,
  `T(μ, μ.map (· + m)) ≥ f` for all `m ∈ [0, 1]`, `T(μ, μ.map (· + 1)) = f` and
  `T(μ, μ.map (· + 1)) α = F (F⁻¹ (1 - α) - 1)` on `(0, 1)`, and `F x = 1 - F (-x)` for all `x`.
  Every CND for a trade-off function `f` satisfies the shift recurrence
  `F x = 1 - f (F (x - 1))` when `F (x - 1) > 0` and `F x = f (1 - F (x + 1))` when `F (x + 1) < 1`
  ([AwanVadhan2023, Lemma 3.6, p. 8 & App. F, pp. 6–7]).
* **Explicit CND construction and inverse-transform sampling:** for any symmetric nontrivial
  trade-off function `f`, the piecewise-recursive CDF `cndCDF f` ([AwanVadhan2023, Definition 3.7,
  p. 8]) is concave on `[-1 / 2, ∞)`, convex on `(-∞, 1 / 2]`, strictly increasing on
  `{x | 0 < F x < 1}`, and has everywhere-defined right-derivative density `cndDensity f` yielding
  a probability measure `cndMeasure f` satisfying all four properties of `IsCND`
  ([AwanVadhan2023, Proposition 3.8 & Theorem 3.9, pp. 8–9 & App. F, pp. 7–12]). Its quantile
  function satisfies the recursive formula of [AwanVadhan2023, Proposition F.6, App. F, p. 12] and
  pushes `Unif(0, 1)` forward to `cndMeasure f`.

## Main definitions

* `Cslib.Probability.IsNontrivialTradeOff`: trade-off function with `f α < 1 - α` for some
  `α ∈ (0, 1)`.
* `Cslib.Probability.tradeOffFixedPoint`: unique fixed point `c ∈ [0, 1 / 2)` of `f`.
* `Cslib.Probability.cdfQuantile`: left-continuous generalized inverse `sInf {x : ℝ | p ≤ F x}`.
* `Cslib.Probability.IsCND`: canonical noise distribution predicate for a measure `μ` and trade-off
  function `f`.
* `Cslib.Probability.cndCDF`, `Cslib.Probability.cndDensity`, `Cslib.Probability.cndMeasure`:
  explicit general CND construction of [AwanVadhan2023, Definition 3.7].

## References

* [AwanVadhan2023]
* [DongRothSu2022]
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Cslib.Probability

/-! ### Nontrivial trade-off functions and unique fixed point -/

section NontrivialFixedPoint

/-- A trade-off function `f` is **nontrivial** if `f α < 1 - α` for some `α ∈ (0, 1)`
([AwanVadhan2023, §2.1, p. 5]). -/
@[expose] def IsNontrivialTradeOff (f : ℝ → ℝ) : Prop :=
  IsTradeOffFunction f ∧ ∃ α ∈ Ioo (0 : ℝ) 1, f α < 1 - α

/-- A nontrivial trade-off function satisfies `f α < 1 - α` at every interior point `α ∈ (0, 1)`. -/
theorem IsNontrivialTradeOff.apply_lt_one_sub {f : ℝ → ℝ} (hf : IsNontrivialTradeOff f)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) : f α < 1 - α := by
  by_contra hge
  have heq : f α = 1 - α := le_antisymm (hf.1.2.2.2 α ⟨hα.1.le, hα.2.le⟩).2 (not_lt.mp hge)
  obtain ⟨β, hβ, hβlt⟩ := hf.2
  rcases lt_trichotomy β α with hlt | rfl | hgt
  · have hpos : 0 < 1 - β := by linarith [hβ.2]
    set a := (1 - α) / (1 - β)
    set b := (α - β) / (1 - β)
    have ha : 0 < a := div_pos (by linarith [hα.2]) hpos
    have hb : 0 ≤ b := div_nonneg (by linarith) hpos.le
    have hab : a + b = 1 := by
      simp only [a, b, ← add_div]
      rw [show 1 - α + (α - β) = 1 - β by ring]
      exact div_self hpos.ne'
    have hcomb : a * β + b * 1 = α := by
      simp only [a, b]
      field_simp [hpos.ne']
      ring
    have hconv := hf.1.1.2 ⟨hβ.1.le, hβ.2.le⟩ ⟨zero_le_one, le_rfl⟩ ha.le hb hab
    simp only [smul_eq_mul, hcomb, heq, hf.1.apply_one, mul_zero, add_zero] at hconv
    have hmul : a * f β < a * (1 - β) := mul_lt_mul_of_pos_left hβlt ha
    have ha1 : a * (1 - β) = 1 - α := div_mul_cancel₀ (1 - α) hpos.ne'
    linarith
  · exact hβlt.ne heq
  · have hpos : 0 < β := hβ.1
    set a := (β - α) / β
    set b := α / β
    have ha : 0 ≤ a := div_nonneg (by linarith) hpos.le
    have hb : 0 < b := div_pos hα.1 hpos
    have hab : a + b = 1 := by
      simp only [a, b, ← add_div]
      rw [show β - α + α = β by ring]
      exact div_self hpos.ne'
    have hcomb : a * 0 + b * β = α := by
      simp only [a, b, mul_zero, zero_add]
      exact div_mul_cancel₀ α hpos.ne'
    have hconv := hf.1.1.2 ⟨le_rfl, zero_le_one⟩ ⟨hβ.1.le, hβ.2.le⟩ ha hb.le hab
    simp only [smul_eq_mul, hcomb, heq] at hconv
    have hf0 : f 0 ≤ 1 := by simpa using (hf.1.2.2.2 0 ⟨le_rfl, zero_le_one⟩).2
    have hmul : b * f β < b * (1 - β) := mul_lt_mul_of_pos_left hβlt hb
    have hsum : a * 1 + b * (1 - β) = 1 - α := by
      simp only [a, b]
      field_simp [hpos.ne']
      ring
    nlinarith

/-- Every nontrivial trade-off function satisfies `f (1 / 2) < 1 / 2`. -/
theorem IsNontrivialTradeOff.apply_half_lt_half {f : ℝ → ℝ} (hf : IsNontrivialTradeOff f) :
    f (1 / 2) < 1 / 2 := by
  have h := hf.apply_lt_one_sub (α := 1 / 2) (by norm_num)
  linarith

/-- For a symmetric trade-off function `f`, `f (f α) = α` for all `α ∈ [0, f 0]`
([AwanVadhan2023, Lemma F.2(1), App. F, p. 5]). -/
theorem IsSymmetricTradeOff.apply_apply_eq_of_le_zero {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) (f 0)) : f (f α) = α := by
  have hf0_le : f 0 ≤ 1 := by simpa using (hf.1.2.2.2 0 ⟨le_rfl, zero_le_one⟩).2
  rcases hα.2.eq_or_lt with rfl | hαlt
  · have h0 : f 0 ∈ Icc (0 : ℝ) 1 := ⟨(hf.1.2.2.2 0 ⟨le_rfl, zero_le_one⟩).1, hf0_le⟩
    have hf00 : f (f 0) = 0 :=
      le_antisymm ((hf.le_iff ⟨le_rfl, zero_le_one⟩ h0).mpr le_rfl) (hf.1.2.2.2 (f 0) h0).1
    rw [hf00]
  · have hαIcc : α ∈ Icc (0 : ℝ) 1 := ⟨hα.1, hαlt.le.trans hf0_le⟩
    refine le_antisymm (hf.apply_apply_le hαIcc) ?_
    by_contra hlt
    have hlt' : f (f α) < α := not_le.mp hlt
    have hff_mem : f (f α) ∈ Icc (0 : ℝ) 1 := hf.1.mapsTo_Icc (hf.1.mapsTo_Icc hαIcc)
    have hfa_eq : f (f (f α)) = f α :=
      le_antisymm (hf.apply_apply_le (hf.1.mapsTo_Icc hαIcc))
        (hf.1.2.2.1 hff_mem hαIcc hlt'.le)
    have hα1 : α < 1 := hαlt.trans_le hf0_le
    have hs := hf.1.1.slope_mono_adjacent hff_mem ⟨zero_le_one, le_rfl⟩ hlt' hα1
    rw [hfa_eq, sub_self, zero_div, hf.1.apply_one, zero_sub] at hs
    have hpos : 0 < 1 - α := sub_pos.mpr hα1
    have hmul := mul_nonneg hs hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    have hfa0 : f α = 0 := le_antisymm (by linarith) (hf.1.2.2.2 α hαIcc).1
    have hle_inv : f 0 ≤ α := (hf.le_iff ⟨le_rfl, zero_le_one⟩ hαIcc).mp hfa0.le
    linarith

/-- The **fixed point** `c` of a trade-off function `f`: `sInf {α ∈ [0, 1] | f α ≤ α}`
([AwanVadhan2023, Definition 3.7, p. 8]). -/
@[expose] noncomputable def tradeOffFixedPoint (f : ℝ → ℝ) : ℝ :=
  sInf {α ∈ Icc (0 : ℝ) 1 | f α ≤ α}

/-- Every trade-off function `f` satisfies `f (tradeOffFixedPoint f) = tradeOffFixedPoint f`
with `tradeOffFixedPoint f ∈ [0, 1 / 2]`. -/
theorem tradeOffFixedPoint_spec {f : ℝ → ℝ} (hf : IsTradeOffFunction f) :
    tradeOffFixedPoint f ∈ Icc (0 : ℝ) (1 / 2) ∧
      f (tradeOffFixedPoint f) = tradeOffFixedPoint f := by
  let S : Set ℝ := {α ∈ Icc (0 : ℝ) 1 | f α ≤ α}
  have hhalf_mem : (1 / 2 : ℝ) ∈ S :=
    ⟨by norm_num, by linarith [(hf.2.2.2 (1 / 2) (by norm_num)).2]⟩
  have hne : S.Nonempty := ⟨1 / 2, hhalf_mem⟩
  have hbdd : BddBelow S := ⟨0, fun _ hx => hx.1.1⟩
  have hcl : IsClosed S := by
    have heq : S = (Icc (0 : ℝ) 1) ∩ (fun α => f α - α) ⁻¹' Iic 0 := by
      ext α
      simp [S]
    rw [heq]
    exact (hf.2.1.sub continuousOn_id).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hmem : tradeOffFixedPoint f ∈ S := hcl.csInf_mem hne hbdd
  refine ⟨⟨hmem.1.1, csInf_le hbdd hhalf_mem⟩, le_antisymm hmem.2 ?_⟩
  by_contra hlt
  have hlt' : f (tradeOffFixedPoint f) < tradeOffFixedPoint f := not_le.mp hlt
  have hpos : 0 < tradeOffFixedPoint f := (hf.2.2.2 _ hmem.1).1.trans_lt hlt'
  have hopen : ∀ᶠ α in nhdsWithin (tradeOffFixedPoint f) (Icc (0 : ℝ) 1), f α - α < 0 :=
    ((hf.2.1 _ hmem.1).sub continuousWithinAt_id).eventually (Iio_mem_nhds (sub_neg.mpr hlt'))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hopen
  obtain ⟨δ, hδ, hball⟩ := hopen
  let β := max 0 (tradeOffFixedPoint f - δ / 2)
  have hβ_lt : β < tradeOffFixedPoint f := max_lt hpos (by linarith)
  have hβ_mem : β ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, hβ_lt.le.trans hmem.1.2⟩
  have hdist : dist β (tradeOffFixedPoint f) < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hβ_lt)]
    linarith [le_max_right (0 : ℝ) (tradeOffFixedPoint f - δ / 2)]
  exact not_le_of_gt hβ_lt (csInf_le hbdd ⟨hβ_mem, (sub_neg.mp (hball hdist hβ_mem)).le⟩)

/-- Uniqueness of the fixed point of a trade-off function on `[0, 1]`. -/
theorem eq_tradeOffFixedPoint_of_eq {f : ℝ → ℝ} (hf : IsTradeOffFunction f) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (hfc : f c = c) : c = tradeOffFixedPoint f := by
  obtain ⟨hmem, hfix⟩ := tradeOffFixedPoint_spec hf
  have hmem1 : tradeOffFixedPoint f ∈ Icc (0 : ℝ) 1 := ⟨hmem.1, hmem.2.trans (by norm_num)⟩
  rcases lt_trichotomy c (tradeOffFixedPoint f) with hlt | heq | hgt
  · linarith [hf.2.2.1 hc hmem1 hlt.le]
  · exact heq
  · linarith [hf.2.2.1 hmem1 hc hgt.le]

/-- **Lemma F.4(1)** ([AwanVadhan2023, App. F, p. 7]): for a nontrivial trade-off function `f`, the
unique fixed point `c = tradeOffFixedPoint f` lies in `[0, 1 / 2)`. -/
theorem tradeOffFixedPoint_mem_Ico {f : ℝ → ℝ} (hf : IsNontrivialTradeOff f) :
    tradeOffFixedPoint f ∈ Ico (0 : ℝ) (1 / 2) := by
  obtain ⟨⟨h0, hhalf⟩, hfix⟩ := tradeOffFixedPoint_spec hf.1
  refine ⟨h0, lt_of_le_of_ne hhalf fun heq => ?_⟩
  have := hf.apply_half_lt_half
  rw [heq] at hfix
  linarith

/-- **Lemma F.4(2)** ([AwanVadhan2023, App. F, p. 7]): for a nontrivial trade-off function `f`,
iterating `α ↦ 1 - f α` from any starting point `α ∈ (c, 1]` converges to `1`. -/
theorem tendsto_iterate_one_sub_tradeOff {f : ℝ → ℝ} (hf : IsNontrivialTradeOff f)
    {α : ℝ} (hα : α ∈ Ioc (tradeOffFixedPoint f) 1) :
    Tendsto (fun n => (fun x => 1 - f x)^[n] α) atTop (𝓝 1) := by
  let g : ℝ → ℝ := fun x => 1 - f x
  have hc0 : 0 ≤ tradeOffFixedPoint f := (tradeOffFixedPoint_mem_Ico hf).1
  have hu_mem : ∀ n, g^[n] α ∈ Icc (0 : ℝ) 1 := by
    intro n
    induction n with
    | zero => exact ⟨hc0.trans hα.1.le, hα.2⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨sub_nonneg.mpr (hf.1.mapsTo_Icc ih).2, by linarith [(hf.1.mapsTo_Icc ih).1]⟩
  have hu_mono : Monotone fun n => g^[n] α :=
    monotone_nat_of_le_succ fun n => by
      rw [Function.iterate_succ_apply']
      linarith [(hf.1.2.2.2 (g^[n] α) (hu_mem n)).2]
  have hbdd : BddAbove (range fun n => g^[n] α) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hu_mem n).2
  set L := ⨆ n, g^[n] α
  have htend : Tendsto (fun n => g^[n] α) atTop (𝓝 L) := tendsto_atTop_ciSup hu_mono hbdd
  have hL_ge : α ≤ L := le_ciSup hbdd 0
  have hL_le : L ≤ 1 := ciSup_le fun n => (hu_mem n).2
  have hL_mem : L ∈ Icc (0 : ℝ) 1 := ⟨(hc0.trans hα.1.le).trans hL_ge, hL_le⟩
  have hshift : Tendsto (fun n => g (g^[n] α)) atTop (𝓝 (g L)) :=
    ((continuousOn_const.sub hf.1.2.1) L hL_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
        (Eventually.of_forall hu_mem))
  have hshift' : Tendsto (fun n => g (g^[n] α)) atTop (𝓝 L) := by
    have heq : (fun n => g (g^[n] α)) = (fun n => g^[n] α) ∘ (· + 1) :=
      funext fun n => (Function.iterate_succ_apply' g n α).symm
    rw [heq]
    exact htend.comp (tendsto_add_atTop_nat 1)
  have hfixL : g L = L := tendsto_nhds_unique hshift hshift'
  have hL_eq : L = 1 := by
    by_contra hne
    have hlt := hf.apply_lt_one_sub ⟨hc0.trans_lt (hα.1.trans_le hL_ge), lt_of_le_of_ne hL_le hne⟩
    dsimp only [g] at hfixL
    linarith
  rwa [hL_eq] at htend

/-- For a symmetric trade-off function `f` with fixed point `c`, every secant slope on `[c, 1]`
satisfies `-1 ≤ (f b - f a) / (b - a) ≤ 0`, so `1 - f` is `1`-Lipschitz on `[c, 1]`. -/
theorem IsSymmetricTradeOff.sub_le_sub_of_ge_fixedPoint {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    {a b : ℝ} (ha : tradeOffFixedPoint f ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    f a - f b ≤ b - a := by
  obtain ⟨⟨hc0, hchalf⟩, hfc⟩ := tradeOffFixedPoint_spec hf.1
  have hc1 : tradeOffFixedPoint f ≤ 1 := hchalf.trans (by norm_num)
  have hfrom_c : ∀ y ∈ Ioc (tradeOffFixedPoint f) 1,
      f (tradeOffFixedPoint f) - f y ≤ y - tradeOffFixedPoint f := by
    intro y hy
    have hyIcc : y ∈ Icc (0 : ℝ) 1 := ⟨hc0.trans hy.1.le, hy.2⟩
    have hfy_le : f y ≤ tradeOffFixedPoint f :=
      hfc ▸ hf.1.2.2.1 ⟨hc0, hc1⟩ hyIcc hy.1.le
    rcases hfy_le.eq_or_lt with hfy_eq | hfy_lt
    · rw [hfc, hfy_eq, sub_self]
      linarith [hy.1]
    · have hslope := hf.1.1.slope_mono_adjacent (hf.1.mapsTo_Icc hyIcc) hyIcc hfy_lt hy.1
      have hpos1 : 0 < tradeOffFixedPoint f - f y := sub_pos.mpr hfy_lt
      have hpos2 : 0 < y - tradeOffFixedPoint f := sub_pos.mpr hy.1
      rw [hfc] at hslope
      have h1 : (tradeOffFixedPoint f - y) / (tradeOffFixedPoint f - f y) ≤
          (f y - tradeOffFixedPoint f) / (y - tradeOffFixedPoint f) :=
        (div_le_div_of_nonneg_right (by linarith [hf.apply_apply_le hyIcc]) hpos1.le).trans hslope
      rw [div_le_div_iff₀ hpos1 hpos2] at h1
      nlinarith
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  rcases ha.eq_or_lt with rfl | ha_lt
  · exact hfrom_c b ⟨hab_lt, hb⟩
  · have hslope := hf.1.1.slope_mono_adjacent ⟨hc0, hc1⟩ ⟨hc0.trans (ha.trans hab), hb⟩ ha_lt hab_lt
    have hge : (-1 : ℝ) ≤ (f a - f (tradeOffFixedPoint f)) / (a - tradeOffFixedPoint f) := by
      rw [le_div_iff₀ (sub_pos.mpr ha_lt)]
      linarith [hfrom_c a ⟨ha_lt, hab.trans hb⟩]
    have hge2 : (-1 : ℝ) ≤ (f b - f a) / (b - a) := hge.trans hslope
    rw [le_div_iff₀ (sub_pos.mpr hab_lt)] at hge2
    linarith

end NontrivialFixedPoint

/-! ### Generalized inverse (quantile function) and Galois inequalities -/

section Quantile

/-- The **left-continuous quantile function** (generalized inverse) of a real function `F`:
`cdfQuantile F p = sInf {x : ℝ | p ≤ F x}` ([AwanVadhan2023, §2, p. 4 & Lemma F.1, App. F, p. 5]).
Intended for `p ∈ (0, 1)` on a CDF `F`, where `{x | p ≤ F x}` is nonempty and bounded below. -/
@[expose] noncomputable def cdfQuantile (F : ℝ → ℝ) (p : ℝ) : ℝ :=
  sInf {x : ℝ | p ≤ F x}

private theorem cdfQuantile_set_nonempty {F : ℝ → ℝ} (hTop : Tendsto F atTop (𝓝 1)) {p : ℝ}
    (hp : p < 1) : {x : ℝ | p ≤ F x}.Nonempty := by
  obtain ⟨x, hx⟩ := (hTop.eventually (Ioi_mem_nhds hp)).exists
  exact ⟨x, hx.le⟩

private theorem cdfQuantile_set_bddBelow {F : ℝ → ℝ} (hMono : Monotone F)
    (hBot : Tendsto F atBot (𝓝 0)) {p : ℝ} (hp : 0 < p) : BddBelow {x : ℝ | p ≤ F x} := by
  obtain ⟨M, hM⟩ := (hBot.eventually (Iio_mem_nhds hp)).exists
  refine ⟨M, fun x hx => ?_⟩
  by_contra hlt
  have hle : F x ≤ F M := hMono (not_le.mp hlt).le
  have hM' : F M < p := hM
  linarith [show p ≤ F x from hx]

/-- **Lemma F.1 (Galois inequalities)** ([AwanVadhan2023, App. F, p. 5]): for a monotone,
right-continuous function `F` with limits `0` at `-∞` and `1` at `+∞`, and any `p ∈ (0, 1)`,
`cdfQuantile F p ≤ x ↔ p ≤ F x`. -/
theorem cdfQuantile_le_iff {F : ℝ → ℝ} (hMono : Monotone F)
    (hRight : ∀ x, ContinuousWithinAt F (Ici x) x)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1))
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    cdfQuantile F p ≤ x ↔ p ≤ F x := by
  have hne := cdfQuantile_set_nonempty hTop hp.2
  have hbdd := cdfQuantile_set_bddBelow hMono hBot hp.1
  constructor
  · intro hle
    have hq_mem : p ≤ F (cdfQuantile F p) := by
      by_contra hlt
      have hlt' : F (cdfQuantile F p) < p := not_le.mp hlt
      have hev : ∀ᶠ y in nhdsWithin (cdfQuantile F p) (Ici (cdfQuantile F p)), F y < p :=
        (hRight (cdfQuantile F p)).eventually (Iio_mem_nhds hlt')
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      obtain ⟨y, hy_mem, hy_lt⟩ :=
        exists_lt_of_csInf_lt hne (lt_add_of_pos_right (cdfQuantile F p) hδ)
      have hy_ge : cdfQuantile F p ≤ y := csInf_le hbdd hy_mem
      have hdist : dist y (cdfQuantile F p) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy_ge)]
        linarith
      exact not_lt_of_ge hy_mem (hball hdist hy_ge)
    exact hq_mem.trans (hMono hle)
  · intro hpx
    exact csInf_le hbdd hpx

/-- **Lemma F.2(2)** ([AwanVadhan2023, App. F, p. 5]): if `F` is a continuous CDF (`Monotone`,
`Continuous`, limits `0` and `1`), then `F (cdfQuantile F p) = p` for every `p ∈ (0, 1)`. -/
theorem cdf_cdfQuantile {F : ℝ → ℝ} (hMono : Monotone F) (hCont : Continuous F)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1))
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : F (cdfQuantile F p) = p := by
  have hge : p ≤ F (cdfQuantile F p) :=
    (cdfQuantile_le_iff hMono (fun _ => hCont.continuousWithinAt) hBot hTop hp _).mp le_rfl
  refine le_antisymm ?_ hge
  by_contra hlt
  have hlt' : p < F (cdfQuantile F p) := not_le.mp hlt
  have hev : ∀ᶠ y in 𝓝 (cdfQuantile F p), p < F y :=
    hCont.continuousAt.eventually (Ioi_mem_nhds hlt')
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  have hdist : dist (cdfQuantile F p - δ / 2) (cdfQuantile F p) < δ := by
    rw [Real.dist_eq, show cdfQuantile F p - δ / 2 - cdfQuantile F p = -(δ / 2) by ring,
      abs_neg, abs_of_pos (half_pos hδ)]
    linarith
  have hle : cdfQuantile F p ≤ cdfQuantile F p - δ / 2 :=
    csInf_le (cdfQuantile_set_bddBelow hMono hBot hp.1) (show p ≤ F _ from (hball hdist).le)
  linarith

/-- **Lemma F.2(3)** ([AwanVadhan2023, App. F, p. 5]): for a monotone CDF `F` tending to `0` at
`-∞`, if `0 < F t`, then `cdfQuantile F (F t) ≤ t`. -/
theorem cdfQuantile_cdf_le {F : ℝ → ℝ} (hMono : Monotone F) (hBot : Tendsto F atBot (𝓝 0))
    {t : ℝ} (ht : 0 < F t) : cdfQuantile F (F t) ≤ t :=
  csInf_le (cdfQuantile_set_bddBelow hMono hBot ht) (show F t ≤ F t from le_rfl)

/-- `cdfQuantile F` is monotone on `(0, 1)`. -/
theorem monotoneOn_cdfQuantile {F : ℝ → ℝ} (hMono : Monotone F)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1)) :
    MonotoneOn (cdfQuantile F) (Ioo (0 : ℝ) 1) := by
  intro p hp q hq hpq
  exact csInf_le_csInf (cdfQuantile_set_bddBelow hMono hBot hp.1)
    (cdfQuantile_set_nonempty hTop hq.2) (fun _ hx => hpq.trans hx)

/-- Strict monotonicity of `F` on `{x | 0 < F x < 1}` implies `cdfQuantile F (F x) = x` whenever
`0 < F x < 1`. -/
theorem cdfQuantile_cdf_eq {F : ℝ → ℝ} (hMono : Monotone F)
    (hStrict : StrictMonoOn F {x | 0 < F x ∧ F x < 1})
    (hBot : Tendsto F atBot (𝓝 0)) {x : ℝ} (hx : 0 < F x ∧ F x < 1) :
    cdfQuantile F (F x) = x := by
  refine le_antisymm (cdfQuantile_cdf_le hMono hBot hx.1) ?_
  refine le_csInf ⟨x, show F x ≤ F x from le_rfl⟩ fun y hy => ?_
  by_contra hlt
  have hlt' : y < x := not_le.mp hlt
  have hy_mem : 0 < F y ∧ F y < 1 := ⟨hx.1.trans_le hy, (hMono hlt'.le).trans_lt hx.2⟩
  exact not_lt_of_ge hy (hStrict hy_mem hx hlt')

end Quantile

/-! ### Canonical noise distributions and shift recurrence -/

section IsCND

/-- A probability measure `μ` on `ℝ` is a **canonical noise distribution (CND)** for a trade-off
function `f` ([AwanVadhan2023, Definition 3.1, p. 7]) when:
1. `cdf μ` is continuous on `ℝ`;
2. `T(μ, μ.map (· + m)) ≥ f` on `[0, 1]` for every `m ∈ [0, 1]` (equivalently, adding `Δ · N` to
   any sensitivity-`Δ` real query satisfies `f`-DP);
3. `T(μ, μ.map (· + 1)) = f` on `(0, 1)`;
4. `T(μ, μ.map (· + 1)) α = F (F⁻¹ (1 - α) - 1)` for all `α ∈ (0, 1)`;
5. `F x = 1 - F (-x)` for all `x ∈ ℝ` (symmetry about zero).

As with `FDP`, `IsSymmetricTradeOff f` and `IsNontrivialTradeOff f` are kept as separate hypotheses
on theorems that use them rather than bundled into `IsCND`. -/
structure IsCND (μ : Measure ℝ) (f : ℝ → ℝ) : Prop where
  /-- `μ` is a probability measure on `ℝ`. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- The cumulative distribution function `cdf μ` is continuous on `ℝ`. -/
  continuous_cdf : Continuous (cdf μ)
  /-- Every shift `m ∈ [0, 1]` has trade-off at least `f` on `[0, 1]`. -/
  tradeOff_shift_ge : ∀ m ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) 1,
    f α ≤ tradeOff μ (μ.map (· + m)) α
  /-- The unit shift attains `f` on `(0, 1)`. -/
  tradeOff_one_eq : ∀ α ∈ Ioo (0 : ℝ) 1, tradeOff μ (μ.map (· + 1)) α = f α
  /-- The unit-shift trade-off equals `F (F⁻¹ (1 - α) - 1)` on `(0, 1)`. -/
  tradeOff_one_eq_cdf : ∀ α ∈ Ioo (0 : ℝ) 1,
    tradeOff μ (μ.map (· + 1)) α = cdf μ (cdfQuantile (cdf μ) (1 - α) - 1)
  /-- Symmetry about zero: `F x = 1 - F (-x)` for all `x : ℝ`. -/
  cdf_symm : ∀ x : ℝ, cdf μ x = 1 - cdf μ (-x)

/-- Direct consequence of Properties 2 and 3 of `IsCND`: `f α = F (F⁻¹ (1 - α) - 1)` on `(0, 1)`. -/
theorem IsCND.apply_eq_cdf {μ : Measure ℝ} {f : ℝ → ℝ} (h : IsCND μ f)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    f α = cdf μ (cdfQuantile (cdf μ) (1 - α) - 1) := by
  rw [← h.tradeOff_one_eq α hα, h.tradeOff_one_eq_cdf α hα]

/-- A probability measure with continuous, symmetric CDF is invariant under negation. -/
theorem map_neg_eq_of_continuous_cdf_symm {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (hsymm : ∀ x : ℝ, cdf μ x = 1 - cdf μ (-x)) :
    μ.map Neg.neg = μ := by
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  rw [cdf_eq_real, map_measureReal_apply measurable_neg measurableSet_Iic]
  have hpre : (Neg.neg ⁻¹' Iic x : Set ℝ) = Ici (-x) := by
    ext y
    simp only [mem_preimage, mem_Iic, mem_Ici]
    constructor <;> intro hy <;> linarith
  have hzero : μ {-x} = 0 := by
    rw [← measure_cdf μ, StieltjesFunction.measure_singleton,
      (hcont.continuousWithinAt (s := Iic (-x)) (x := -x)).leftLim_eq, sub_self,
      ENNReal.ofReal_zero]
  have hIio : μ (Iio (-x)) = μ (Iic (-x)) := by
    rw [← Iio_union_right, measure_union (disjoint_singleton_right.mpr self_notMem_Iio)
      (measurableSet_singleton (-x)), hzero, add_zero]
  rw [hpre, ← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, measureReal_def, hIio,
    ← measureReal_def, ← cdf_eq_real, hsymm x]

/-- Symmetry of a CND measure under negation: `μ.map (-·) = μ`. -/
theorem IsCND.map_neg_eq {μ : Measure ℝ} {f : ℝ → ℝ} (h : IsCND μ f) :
    μ.map Neg.neg = μ := by
  have := h.isProbabilityMeasure
  exact map_neg_eq_of_continuous_cdf_symm h.continuous_cdf h.cdf_symm

/-- For a symmetric probability measure `μ`, `T(μ, μ.map (· + m)) = T(μ.map (· + m), μ)`
([AwanVadhan2023, Lemma F.5(1), App. F, p. 9]). -/
theorem tradeOff_shift_comm_of_map_neg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsym : μ.map Neg.neg = μ) (m : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    tradeOff μ (μ.map (· + m)) α = tradeOff (μ.map (· + m)) μ α := by
  let e : ℝ ≃ᵐ ℝ :=
    { toFun := fun x => m - x
      invFun := fun x => m - x
      left_inv := fun x => by ring
      right_inv := fun x => by ring
      measurable_toFun := by
        change Measurable fun x : ℝ => m - x
        fun_prop
      measurable_invFun := by
        change Measurable fun x : ℝ => m - x
        fun_prop }
  have hm1 : μ.map e = μ.map (· + m) := by
    have hcomp : (e : ℝ → ℝ) = (· + m) ∘ Neg.neg := by
      funext x
      dsimp [e]
      ring
    rw [hcomp, ← Measure.map_map (by fun_prop) measurable_neg, hsym]
  have hm2 : (μ.map (· + m)).map e = μ := by
    rw [Measure.map_map e.measurable (by fun_prop)]
    have hcomp : (e : ℝ → ℝ) ∘ (· + m) = Neg.neg := by
      funext x
      dsimp [e]
      ring
    rw [hcomp, hsym]
  have h := tradeOff_map_equiv μ (μ.map (· + m)) e hα
  rw [hm1, hm2] at h
  exact h.symm

/-- For a zero-symmetric probability measure `μ`, shifting by `-m` has the same trade-off function
as shifting by `m`. -/
theorem tradeOff_shift_neg_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ.map Neg.neg = μ) (m : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    tradeOff μ (μ.map (· + (-m))) α = tradeOff μ (μ.map (· + m)) α := by
  let e : ℝ ≃ᵐ ℝ :=
    { toFun := (· + m)
      invFun := (· - m)
      left_inv := fun z => by ring
      right_inv := fun z => by ring
      measurable_toFun := by
        change Measurable fun z : ℝ => z + m
        fun_prop
      measurable_invFun := by
        change Measurable fun z : ℝ => z - m
        fun_prop }
  have hmap : (μ.map (· + (-m))).map e = μ := by
    rw [Measure.map_map e.measurable (by fun_prop)]
    have hid : (e : ℝ → ℝ) ∘ (· + (-m)) = id := by
      funext z
      dsimp [e]
      ring
    rw [hid, Measure.map_id]
  rw [← tradeOff_map_equiv μ (μ.map (· + (-m))) e hα, hmap,
    show (e : ℝ → ℝ) = (· + m) from rfl]
  exact (tradeOff_shift_comm_of_map_neg hneg m hα).symm

/-- If `μ` is symmetric around `0` and satisfies the shift lower bound on `[0, 1]`, it also
satisfies the shift lower bound for all shifts `m` with `|m| ≤ 1`. -/
theorem tradeOff_shift_ge_of_abs_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ.map Neg.neg = μ) {f : ℝ → ℝ}
    (hshift : ∀ m ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeOff μ (μ.map (· + m)) α)
    {m : ℝ} (hm : |m| ≤ 1) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    f α ≤ tradeOff μ (μ.map (· + m)) α := by
  rcases le_total 0 m with hm0 | hm0
  · exact hshift m ⟨hm0, (le_abs_self m).trans hm⟩ α hα
  · rw [show m = -(-m) by ring, tradeOff_shift_neg_eq hneg (-m) hα.1]
    exact hshift (-m) ⟨by linarith, (neg_le_abs m).trans hm⟩ α hα

/-- **Lemma F.3** ([AwanVadhan2023, App. F, p. 6], positive-mass shift invariance of plateaus):
if `μ` is a CND for a trade-off function `f` and `cdf μ` is constant with positive value on
`[a - 1, b - 1]`, then `cdf μ` is also constant on `[a, b]`. -/
theorem IsCND.cdf_eq_of_cdf_sub_one_eq {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : IsTradeOffFunction f) (h : IsCND μ f) {a b : ℝ} (hab : a < b)
    (heq : cdf μ (a - 1) = cdf μ (b - 1)) (hpos : 0 < cdf μ (a - 1)) :
    cdf μ a = cdf μ b := by
  refine le_antisymm (monotone_cdf μ hab.le) ?_
  by_contra hlt
  have hlt' : cdf μ a < cdf μ b := not_le.mp hlt
  set p₁ := (2 * cdf μ a + cdf μ b) / 3 with hp₁_def
  set p₂ := (cdf μ a + 2 * cdf μ b) / 3 with hp₂_def
  have hp₁ : p₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [cdf_nonneg μ a, hp₁_def], by linarith [cdf_le_one μ b, hp₁_def]⟩
  have hp₂ : p₂ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [cdf_nonneg μ a, hp₂_def], by linarith [cdf_le_one μ b, hp₂_def]⟩
  set c := cdfQuantile (cdf μ) p₁
  set d := cdfQuantile (cdf μ) p₂
  have hFc : cdf μ c = p₁ :=
    cdf_cdfQuantile (monotone_cdf μ) h.continuous_cdf (tendsto_cdf_atBot μ)
      (tendsto_cdf_atTop μ) hp₁
  have hFd : cdf μ d = p₂ :=
    cdf_cdfQuantile (monotone_cdf μ) h.continuous_cdf (tendsto_cdf_atBot μ)
      (tendsto_cdf_atTop μ) hp₂
  have hac : a ≤ c := by
    by_contra hca
    have := monotone_cdf μ (not_le.mp hca).le
    rw [hFc] at this
    linarith [hp₁_def]
  have hdb : d ≤ b := by
    by_contra hbd
    have := monotone_cdf μ (not_le.mp hbd).le
    rw [hFd] at this
    linarith [hp₂_def]
  have hcd : c ≤ d :=
    monotoneOn_cdfQuantile (monotone_cdf μ) (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ) hp₁ hp₂
      (by linarith [hp₁_def, hp₂_def])
  have hFc1 : cdf μ (c - 1) = cdf μ (a - 1) :=
    le_antisymm ((monotone_cdf μ (by linarith)).trans_eq heq.symm) (monotone_cdf μ (by linarith))
  have hFd1 : cdf μ (d - 1) = cdf μ (a - 1) :=
    le_antisymm ((monotone_cdf μ (by linarith)).trans_eq heq.symm) (monotone_cdf μ (by linarith))
  have hf1 : f (1 - p₁) = cdf μ (a - 1) := by
    rw [h.apply_eq_cdf ⟨by linarith [hp₁.2], by linarith [hp₁.1]⟩, sub_sub_cancel]
    exact hFc1
  have hf2 : f (1 - p₂) = cdf μ (a - 1) := by
    rw [h.apply_eq_cdf ⟨by linarith [hp₂.2], by linarith [hp₂.1]⟩, sub_sub_cancel]
    exact hFd1
  have hslope := hf.1.slope_mono_adjacent ⟨by linarith [hp₂.2], by linarith [hp₂.1]⟩
    ⟨zero_le_one, le_rfl⟩ (show 1 - p₂ < 1 - p₁ by linarith [hp₁_def, hp₂_def])
    (show 1 - p₁ < 1 by linarith [hp₁.1])
  rw [hf1, hf2, sub_self, zero_div, hf.apply_one, zero_sub] at hslope
  have hmul := mul_nonneg hslope hp₁.1.le
  rw [show 1 - (1 - p₁) = p₁ by ring, div_mul_cancel₀ _ hp₁.1.ne'] at hmul
  linarith

/-- Reverse shift of Lemma F.3: if `cdf μ a = cdf μ b < 1`, then `cdf μ (a - 1) = cdf μ (b - 1)`. -/
theorem IsCND.cdf_sub_one_eq_of_cdf_eq {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : IsTradeOffFunction f) (h : IsCND μ f) {a b : ℝ} (hab : a < b)
    (heq : cdf μ a = cdf μ b) (hlt : cdf μ b < 1) :
    cdf μ (a - 1) = cdf μ (b - 1) := by
  have hneg_eq : cdf μ ((-b + 1) - 1) = cdf μ ((-a + 1) - 1) := by
    rw [add_sub_cancel_right, add_sub_cancel_right, h.cdf_symm (-b), h.cdf_symm (-a), neg_neg,
      neg_neg, heq]
  have hneg_pos : 0 < cdf μ ((-b + 1) - 1) := by
    rw [add_sub_cancel_right, h.cdf_symm (-b), neg_neg]
    linarith
  have hstep := h.cdf_eq_of_cdf_sub_one_eq hf (by linarith : -b + 1 < -a + 1) hneg_eq hneg_pos
  have h1 := h.cdf_symm (a - 1)
  have h2 := h.cdf_symm (b - 1)
  rw [show -(a - 1) = -a + 1 by ring] at h1
  rw [show -(b - 1) = -b + 1 by ring] at h2
  linarith

/-- **Lemma 3.6 (upper recurrence)** ([AwanVadhan2023, p. 8 & App. F, pp. 6–7]): every CND `μ`
for a trade-off function `f` satisfies `F x = 1 - f (F (x - 1))` whenever `0 < F (x - 1)`. -/
theorem IsCND.cdf_eq_one_sub_of_pos {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : IsTradeOffFunction f) (h : IsCND μ f) {x : ℝ} (hx : 0 < cdf μ (x - 1)) :
    cdf μ x = 1 - f (cdf μ (x - 1)) := by
  rcases (cdf_le_one μ (x - 1)).eq_or_lt with h1 | hlt1
  · have hFx1 : cdf μ x = 1 := le_antisymm (cdf_le_one μ x) (h1 ▸ monotone_cdf μ (by linarith))
    rw [hFx1, h1, hf.apply_one, sub_zero]
  · have hp : cdf μ (x - 1) ∈ Ioo (0 : ℝ) 1 := ⟨hx, hlt1⟩
    have h1mp : 1 - cdf μ (x - 1) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    let a := cdfQuantile (cdf μ) (1 - cdf μ (x - 1))
    have hFa : cdf μ a = 1 - cdf μ (x - 1) :=
      cdf_cdfQuantile (monotone_cdf μ) h.continuous_cdf (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ)
        h1mp
    have hF1x : cdf μ (1 - x) = 1 - cdf μ (x - 1) := by
      rw [h.cdf_symm (1 - x), show -(1 - x) = x - 1 by ring]
    have hpos_1x : 0 < cdf μ (1 - x) := by
      rw [hF1x]
      exact h1mp.1
    have hlt_1x : cdf μ (1 - x) < 1 := by
      rw [hF1x]
      exact h1mp.2
    have ha_le : a ≤ 1 - x := by
      have hq := cdfQuantile_cdf_le (monotone_cdf μ) (tendsto_cdf_atBot μ) (t := 1 - x) hpos_1x
      rwa [hF1x] at hq
    have ha_sub : cdf μ (a - 1) = cdf μ (-x) := by
      rcases ha_le.eq_or_lt with heq | hlt
      · rw [heq, show 1 - x - 1 = -x by ring]
      · have hstep := h.cdf_sub_one_eq_of_cdf_eq hf hlt (by rw [hFa, hF1x]) hlt_1x
        simpa only [show 1 - x - 1 = -x by ring] using hstep
    have hfeq := h.apply_eq_cdf hp
    change f (cdf μ (x - 1)) = cdf μ (a - 1) at hfeq
    rw [hfeq, ha_sub, h.cdf_symm (-x), neg_neg]
    ring

/-- **Lemma 3.6 (lower recurrence)** ([AwanVadhan2023, p. 8 & App. F, pp. 6–7]): every CND `μ`
for a trade-off function `f` satisfies `F x = f (1 - F (x + 1))` whenever `F (x + 1) < 1`. -/
theorem IsCND.cdf_eq_apply_one_sub_of_lt_one {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : IsTradeOffFunction f) (h : IsCND μ f) {x : ℝ} (hx : cdf μ (x + 1) < 1) :
    cdf μ x = f (1 - cdf μ (x + 1)) := by
  have hpos : 0 < cdf μ (-x - 1) := by
    rw [h.cdf_symm (-x - 1), show -(-x - 1) = x + 1 by ring]
    linarith
  have hstep := h.cdf_eq_one_sub_of_pos hf (x := -x) hpos
  have hsym1 := h.cdf_symm (-x)
  have hsym2 := h.cdf_symm (-x - 1)
  rw [neg_neg] at hsym1
  rw [show -(-x - 1) = x + 1 by ring] at hsym2
  rw [hsym1, hsym2] at hstep
  linarith

/-- Consequence of Lemma 3.6 on `(0, 1)`: `F (F⁻¹ p + 1) = 1 - f p` for every `p ∈ (0, 1)`. -/
theorem IsCND.cdf_cdfQuantile_add_one {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : IsTradeOffFunction f) (h : IsCND μ f) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    cdf μ (cdfQuantile (cdf μ) p + 1) = 1 - f p := by
  have hFq : cdf μ (cdfQuantile (cdf μ) p) = p :=
    cdf_cdfQuantile (monotone_cdf μ) h.continuous_cdf
      (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ) hp
  have hstep := h.cdf_eq_one_sub_of_pos hf (x := cdfQuantile (cdf μ) p + 1)
    (by simpa only [add_sub_cancel_right, hFq] using hp.1)
  simpa only [add_sub_cancel_right, hFq] using hstep

end IsCND

/-! ### Explicit CND construction (`Definition 3.7`, `Prop. 3.8`, `Thm. 3.9`, `Prop. F.6`) -/

section Construction

/-- Non-negative branch of the explicit CND cumulative distribution function. -/
private noncomputable def cndCDFPos (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let c := tradeOffFixedPoint f
  let k : ℕ := ⌈x - 1 / 2⌉.toNat
  (fun y => 1 - f y)^[k] (c * (1 / 2 - (x - k)) + (1 - c) * ((x - k) + 1 / 2))

/-- The **explicit canonical noise distribution CDF** `F_f` of [AwanVadhan2023, Definition 3.7,
p. 8], linear on `[-1 / 2, 1 / 2]` with endpoint values `c = tradeOffFixedPoint f` and `1 - c`,
extended recursively by `1 - f (F_f (x - 1))` for `x > 1 / 2` and `f (1 - F_f (x + 1))` for
`x < -1 / 2`. See `cndCDF_of_mem_Icc`, `cndCDF_of_half_lt`, `cndCDF_of_lt_neg_half`, and
`cndCDF_symm`. -/
noncomputable def cndCDF (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < -1 / 2 then 1 - cndCDFPos f (-x) else cndCDFPos f x

/-- Explicit right-derivative density `p_f(x) = F_f'⁺(x)` of `cndCDF f`. -/
@[expose] noncomputable def cndDensity (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin (cndCDF f) (Ioi x) x

/-- The **explicit canonical noise distribution measure** `μ_f` on `ℝ`, constructed as
`volume.withDensity (fun x => ENNReal.ofReal (cndDensity f x))`. -/
@[expose] noncomputable def cndMeasure (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (cndDensity f x)

private theorem cndCDFPos_of_le_half (f : ℝ → ℝ) {x : ℝ} (hx : x ≤ 1 / 2) :
    cndCDFPos f x =
      tradeOffFixedPoint f * (1 / 2 - x) + (1 - tradeOffFixedPoint f) * (x + 1 / 2) := by
  have hk : ⌈x - 1 / 2⌉.toNat = 0 := Int.toNat_eq_zero.mpr (Int.ceil_le.mpr (by linarith))
  simp only [cndCDFPos, hk, Nat.cast_zero, sub_zero, Function.iterate_zero, id_eq]

private theorem cndCDFPos_of_half_lt (f : ℝ → ℝ) {x : ℝ} (hx : 1 / 2 < x) :
    cndCDFPos f x = 1 - f (cndCDFPos f (x - 1)) := by
  have hceil_pos : (0 : ℤ) < ⌈x - 1 / 2⌉ := Int.ceil_pos.mpr (by linarith)
  have hsub_ceil : ⌈(x - 1) - 1 / 2⌉ = ⌈x - 1 / 2⌉ - 1 := by
    have heq : (x - 1) - 1 / 2 = (x - 1 / 2) + (-1 : ℤ) := by
      push_cast
      ring
    rw [heq, Int.ceil_add_intCast]
    ring
  have hk : ⌈x - 1 / 2⌉.toNat = ⌈(x - 1) - 1 / 2⌉.toNat + 1 := by omega
  dsimp only [cndCDFPos]
  rw [hk, Function.iterate_succ_apply']
  have hcast : x - ((⌈(x - 1) - 1 / 2⌉.toNat + 1 : ℕ) : ℝ) =
      (x - 1) - (⌈(x - 1) - 1 / 2⌉.toNat : ℝ) := by
    push_cast
    ring
  rw [hcast]

/-- Defining formula of `cndCDF` on the central interval `[-1 / 2, 1 / 2]`
([AwanVadhan2023, Definition 3.7, p. 8]). -/
theorem cndCDF_of_mem_Icc (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    cndCDF f x =
      tradeOffFixedPoint f * (1 / 2 - x) + (1 - tradeOffFixedPoint f) * (x + 1 / 2) := by
  rw [cndCDF, ite_eq_right (not_lt.mpr hx.1), cndCDFPos_of_le_half f hx.2]

/-- Defining recurrence of `cndCDF` for `x > 1 / 2` ([AwanVadhan2023, Definition 3.7, p. 8]). -/
theorem cndCDF_of_half_lt (f : ℝ → ℝ) {x : ℝ} (hx : 1 / 2 < x) :
    cndCDF f x = 1 - f (cndCDF f (x - 1)) := by
  rw [cndCDF, ite_eq_right (by linarith : ¬ x < -1 / 2),
    cndCDF, ite_eq_right (by linarith : ¬ x - 1 < -1 / 2), cndCDFPos_of_half_lt f hx]

/-- Symmetry of `cndCDF` about zero: `F_f x = 1 - F_f (-x)` ([AwanVadhan2023, Prop. 3.8(1)]). -/
theorem cndCDF_symm (f : ℝ → ℝ) (x : ℝ) : cndCDF f x = 1 - cndCDF f (-x) := by
  by_cases h1 : x < -1 / 2
  · rw [cndCDF, ite_eq_left h1, cndCDF, ite_eq_right (by linarith : ¬ -x < -1 / 2)]
  · by_cases h2 : -x < -1 / 2
    · rw [cndCDF, ite_eq_right h1, cndCDF, ite_eq_left h2, neg_neg, sub_sub_cancel]
    · have hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨not_lt.mp h1, by linarith⟩
      have hnx : -x ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [cndCDF_of_mem_Icc f hx, cndCDF_of_mem_Icc f hnx]
      ring

/-- Defining recurrence of `cndCDF` for `x < -1 / 2` ([AwanVadhan2023, Definition 3.7, p. 8]). -/
theorem cndCDF_of_lt_neg_half (f : ℝ → ℝ) {x : ℝ} (hx : x < -1 / 2) :
    cndCDF f x = f (1 - cndCDF f (x + 1)) := by
  rw [cndCDF_symm f x, cndCDF_of_half_lt f (by linarith : 1 / 2 < -x), sub_sub_cancel,
    cndCDF_symm f (x + 1), show -(x + 1) = -x - 1 by ring, sub_sub_cancel]

/-- Recurrence `cndCDF f x = 1 - f (cndCDF f (x - 1))` holds for all `x ≥ 1 / 2`. -/
theorem cndCDF_of_half_le {f : ℝ → ℝ} (hf : IsTradeOffFunction f) {x : ℝ} (hx : 1 / 2 ≤ x) :
    cndCDF f x = 1 - f (cndCDF f (x - 1)) := by
  rcases hx.eq_or_lt with rfl | hlt
  · rw [cndCDF_of_mem_Icc f (by norm_num), show (1 / 2 : ℝ) - 1 = -1 / 2 by ring,
      cndCDF_of_mem_Icc f (by norm_num)]
    have hfix := (tradeOffFixedPoint_spec hf).2
    ring_nf
    linarith
  · exact cndCDF_of_half_lt f hlt

private theorem lt_nat_add_half (x : ℝ) : x < ((⌈x⌉.toNat + 1 : ℕ) : ℝ) + 1 / 2 := by
  have h1 : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
  have h2 : (⌈x⌉ : ℝ) ≤ (⌈x⌉.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat ⌈x⌉
  push_cast
  linarith

/-- `cndCDF f x` lies in `[c, 1]` for all `x ∈ [-1 / 2, n + 1 / 2]`. -/
theorem cndCDF_mem_Icc_fixedPoint_one {f : ℝ → ℝ} (hf : IsTradeOffFunction f) :
    ∀ n : ℕ, ∀ x ∈ Icc (-1 / 2 : ℝ) (n + 1 / 2), cndCDF f x ∈ Icc (tradeOffFixedPoint f) 1 := by
  intro n
  obtain ⟨⟨hc0, hchalf⟩, hfc⟩ := tradeOffFixedPoint_spec hf
  induction n with
  | zero =>
    intro x hx
    simp only [Nat.cast_zero, zero_add] at hx
    rw [cndCDF_of_mem_Icc f hx]
    constructor <;> nlinarith [hx.1, hx.2]
  | succ n ih =>
    intro x hx
    by_cases hle : x ≤ 1 / 2
    · rw [cndCDF_of_mem_Icc f ⟨hx.1, hle⟩]
      constructor <;> nlinarith [hx.1, hle]
    · rw [cndCDF_of_half_lt f (not_le.mp hle)]
      have hx2 : x ≤ (n : ℝ) + 1 + 1 / 2 := by simpa [Nat.cast_add, Nat.cast_one] using hx.2
      have hprev := ih (x - 1) ⟨by linarith, by linarith⟩
      have hprev01 : cndCDF f (x - 1) ∈ Icc (0 : ℝ) 1 := ⟨hc0.trans hprev.1, hprev.2⟩
      have hle_c : f (cndCDF f (x - 1)) ≤ tradeOffFixedPoint f :=
        hfc ▸ hf.2.2.1 ⟨hc0, hchalf.trans (by norm_num)⟩ hprev01 hprev.1
      exact ⟨by linarith, by linarith [(hf.2.2.2 _ hprev01).1]⟩

/-- `cndCDF f x ∈ [0, 1]` for all `x : ℝ`. -/
theorem cndCDF_mem_Icc {f : ℝ → ℝ} (hf : IsTradeOffFunction f) (x : ℝ) :
    cndCDF f x ∈ Icc (0 : ℝ) 1 := by
  have hc0 : 0 ≤ tradeOffFixedPoint f := (tradeOffFixedPoint_spec hf).1.1
  by_cases hx : -1 / 2 ≤ x
  · have hmem := cndCDF_mem_Icc_fixedPoint_one hf (⌈x⌉.toNat + 1) x ⟨hx, (lt_nat_add_half x).le⟩
    exact ⟨hc0.trans hmem.1, hmem.2⟩
  · have hmem := cndCDF_mem_Icc_fixedPoint_one hf (⌈-x⌉.toNat + 1) (-x)
      ⟨by linarith, (lt_nat_add_half (-x)).le⟩
    rw [cndCDF_symm f x]
    exact ⟨sub_nonneg.mpr hmem.2, by linarith [hc0.trans hmem.1]⟩

/-- `cndCDF f` is monotone on `ℝ` ([AwanVadhan2023, Prop. 3.8(1)]). -/
theorem monotone_cndCDF {f : ℝ → ℝ} (hf : IsTradeOffFunction f) : Monotone (cndCDF f) := by
  have hchalf : tradeOffFixedPoint f ≤ 1 / 2 := (tradeOffFixedPoint_spec hf).1.2
  have hmono_pos : ∀ n : ℕ, MonotoneOn (cndCDF f) (Icc (-1 / 2 : ℝ) (n + 1 / 2)) := by
    intro n
    induction n with
    | zero =>
      intro x hx y hy hxy
      simp only [Nat.cast_zero, zero_add] at hx hy
      rw [cndCDF_of_mem_Icc f hx, cndCDF_of_mem_Icc f hy]
      nlinarith
    | succ n ih =>
      have hmono_hi : MonotoneOn (cndCDF f) (Icc (1 / 2 : ℝ) ((n + 1 : ℕ) + 1 / 2)) := by
        intro x hx y hy hxy
        rw [cndCDF_of_half_le hf hx.1, cndCDF_of_half_le hf hy.1]
        have hx2 : x ≤ (n : ℝ) + 1 + 1 / 2 := by simpa [Nat.cast_add, Nat.cast_one] using hx.2
        have hy2 : y ≤ (n : ℝ) + 1 + 1 / 2 := by simpa [Nat.cast_add, Nat.cast_one] using hy.2
        have hprev := ih (a := x - 1) (b := y - 1) ⟨by linarith [hx.1], by linarith⟩
          ⟨by linarith [hy.1], by linarith⟩ (by linarith)
        linarith [hf.2.2.1 (cndCDF_mem_Icc hf (x - 1)) (cndCDF_mem_Icc hf (y - 1)) hprev]
      intro x hx y hy hxy
      by_cases hy_half : y ≤ 1 / 2
      · rw [cndCDF_of_mem_Icc f ⟨hx.1, hxy.trans hy_half⟩, cndCDF_of_mem_Icc f ⟨hy.1, hy_half⟩]
        nlinarith
      · by_cases hx_half : 1 / 2 ≤ x
        · exact hmono_hi ⟨hx_half, hx.2⟩ ⟨hx_half.trans hxy, hy.2⟩ hxy
        · have h1 : cndCDF f x ≤ cndCDF f (1 / 2) := by
            rw [cndCDF_of_mem_Icc f ⟨hx.1, (not_le.mp hx_half).le⟩,
              cndCDF_of_mem_Icc f (by norm_num)]
            nlinarith [not_le.mp hx_half]
          have h2 : cndCDF f (1 / 2) ≤ cndCDF f y :=
            hmono_hi ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]⟩
              ⟨(not_le.mp hy_half).le, hy.2⟩ (not_le.mp hy_half).le
          exact h1.trans h2
  have hmono_ge : MonotoneOn (cndCDF f) (Ici (-1 / 2 : ℝ)) := fun x hx y hy hxy =>
    hmono_pos (⌈y⌉.toNat + 1) ⟨hx, hxy.trans (lt_nat_add_half y).le⟩
      ⟨hy, (lt_nat_add_half y).le⟩ hxy
  intro x y hxy
  by_cases hx : -1 / 2 ≤ x
  · exact hmono_ge hx (hx.trans hxy) hxy
  · by_cases hy : -1 / 2 ≤ y
    · have h1 : cndCDF f x ≤ cndCDF f (-1 / 2) := by
        rw [cndCDF_symm f x, cndCDF_symm f (-1 / 2)]
        have hstep := hmono_ge (show (-1 / 2 : ℝ) ≤ -(-1 / 2) by norm_num)
          (show (-1 / 2 : ℝ) ≤ -x by linarith) (show -(-1 / 2 : ℝ) ≤ -x by linarith)
        linarith
      exact h1.trans (hmono_ge le_rfl hy hy)
    · rw [cndCDF_symm f x, cndCDF_symm f y]
      have hstep := hmono_ge (show (-1 / 2 : ℝ) ≤ -y by linarith)
        (show (-1 / 2 : ℝ) ≤ -x by linarith) (by linarith : -y ≤ -x)
      linarith

/-- `cndCDF f` is continuous on `ℝ` ([AwanVadhan2023, Prop. 3.8(1)]). -/
theorem continuous_cndCDF {f : ℝ → ℝ} (hf : IsTradeOffFunction f) : Continuous (cndCDF f) := by
  have hcont_pos : ∀ n : ℕ, ContinuousOn (cndCDF f) (Icc (-1 / 2 : ℝ) (n + 1 / 2)) := by
    intro n
    induction n with
    | zero =>
      refine ContinuousOn.congr (f := fun x => tradeOffFixedPoint f * (1 / 2 - x) +
          (1 - tradeOffFixedPoint f) * (x + 1 / 2)) (by fun_prop) fun x hx => ?_
      simp only [Nat.cast_zero, zero_add] at hx
      exact cndCDF_of_mem_Icc f hx
    | succ n ih =>
      have hhi : ContinuousOn (cndCDF f) (Icc (1 / 2 : ℝ) ((n + 1 : ℕ) + 1 / 2)) := by
        have hsub : ContinuousOn (fun x => cndCDF f (x - 1))
            (Icc (1 / 2 : ℝ) ((n + 1 : ℕ) + 1 / 2)) :=
          ih.comp (continuous_id.sub continuous_const).continuousOn fun x hx => by
            have hx2 : x ≤ (n : ℝ) + 1 + 1 / 2 := by simpa [Nat.cast_add, Nat.cast_one] using hx.2
            exact ⟨by linarith [hx.1], by linarith⟩
        exact (continuousOn_const.sub (hf.2.1.comp hsub fun x _ => cndCDF_mem_Icc hf (x - 1))).congr
          fun x hx => cndCDF_of_half_le hf hx.1
      have hlo : ContinuousOn (cndCDF f) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
        ContinuousOn.congr (f := fun x => tradeOffFixedPoint f * (1 / 2 - x) +
            (1 - tradeOffFixedPoint f) * (x + 1 / 2)) (by fun_prop) fun x hx =>
          cndCDF_of_mem_Icc f hx
      have hunion : Icc (-1 / 2 : ℝ) ((n + 1 : ℕ) + 1 / 2) =
          Icc (-1 / 2 : ℝ) (1 / 2) ∪ Icc (1 / 2 : ℝ) ((n + 1 : ℕ) + 1 / 2) :=
        (Icc_union_Icc_eq_Icc (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)])).symm
      rw [hunion]
      exact hlo.union_of_isClosed hhi isClosed_Icc isClosed_Icc
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : 0 ≤ x
  · have hmem : Icc (-1 / 2 : ℝ) (((⌈x⌉.toNat + 1 : ℕ) : ℝ) + 1 / 2) ∈ 𝓝 x :=
      Icc_mem_nhds (by linarith) (lt_nat_add_half x)
    exact (hcont_pos (⌈x⌉.toNat + 1)).continuousAt hmem
  · have hmem : Icc (-1 / 2 : ℝ) (((⌈-x⌉.toNat + 1 : ℕ) : ℝ) + 1 / 2) ∈ 𝓝 (-x) :=
      Icc_mem_nhds (by linarith) (lt_nat_add_half (-x))
    have hneg : ContinuousAt (fun y => 1 - cndCDF f (-y)) x :=
      continuousAt_const.sub
        (((hcont_pos (⌈-x⌉.toNat + 1)).continuousAt hmem).comp continuous_neg.continuousAt)
    exact hneg.congr (Eventually.of_forall fun y => (cndCDF_symm f y).symm)

/-- Endpoint limit `lim_{x → +∞} cndCDF f x = 1` ([AwanVadhan2023, Prop. 3.8(1)]). -/
theorem tendsto_cndCDF_atTop {f : ℝ → ℝ} (hf : IsNontrivialTradeOff f) :
    Tendsto (cndCDF f) atTop (𝓝 1) := by
  have hc := tradeOffFixedPoint_mem_Ico hf
  have h1c : 1 - tradeOffFixedPoint f ∈ Ioc (tradeOffFixedPoint f) 1 :=
    ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have hseq : ∀ n : ℕ, cndCDF f (n + 1 / 2) =
      (fun y => 1 - f y)^[n] (1 - tradeOffFixedPoint f) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Function.iterate_zero, id_eq]
      rw [cndCDF_of_mem_Icc f (by norm_num)]
      ring
    | succ n ih =>
      have hgt : (1 / 2 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 / 2 := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsub : ((n + 1 : ℕ) : ℝ) + 1 / 2 - 1 = (n : ℝ) + 1 / 2 := by
        push_cast
        ring
      rw [Function.iterate_succ_apply', ← ih, cndCDF_of_half_lt f hgt, hsub]
  have htend_seq : Tendsto (fun n : ℕ => cndCDF f (n + 1 / 2)) atTop (𝓝 1) := by
    simpa only [hseq] using tendsto_iterate_one_sub_tradeOff hf h1c
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => Eventually.of_forall fun x =>
    (cndCDF_mem_Icc hf.1 x).2.trans_lt hb⟩
  obtain ⟨N, hN⟩ := (htend_seq.eventually (Ioi_mem_nhds ha)).exists
  filter_upwards [Ici_mem_atTop ((N : ℝ) + 1 / 2)] with x hx
  exact hN.trans_le (monotone_cndCDF hf.1 hx)

/-- Endpoint limit `lim_{x → -∞} cndCDF f x = 0` ([AwanVadhan2023, Prop. 3.8(1)]). -/
theorem tendsto_cndCDF_atBot {f : ℝ → ℝ} (hf : IsNontrivialTradeOff f) :
    Tendsto (cndCDF f) atBot (𝓝 0) := by
  have h := ((tendsto_cndCDF_atTop hf).comp tendsto_neg_atBot_atTop).const_sub 1
  rw [sub_self] at h
  exact h.congr fun x => (cndCDF_symm f x).symm

/-- **Proposition 3.8(2) (upper recurrence)** ([AwanVadhan2023, p. 9]): for any symmetric
trade-off function `f`, `cndCDF f x = 1 - f (cndCDF f (x - 1))` whenever `0 < cndCDF f (x - 1)`. -/
theorem cndCDF_eq_one_sub_of_pos {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    {x : ℝ} (hx : 0 < cndCDF f (x - 1)) :
    cndCDF f x = 1 - f (cndCDF f (x - 1)) := by
  by_cases hhalf : 1 / 2 ≤ x
  · exact cndCDF_of_half_le hf.1 hhalf
  · have hrec : cndCDF f (x - 1) = f (1 - cndCDF f x) := by
      simpa only [sub_add_cancel] using cndCDF_of_lt_neg_half f (by linarith : x - 1 < -1 / 2)
    have hmem : 1 - cndCDF f x ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (cndCDF_mem_Icc hf.1 x).2, by linarith [(cndCDF_mem_Icc hf.1 x).1]⟩
    have hle_f0 : 1 - cndCDF f x ≤ f 0 := by
      by_contra hgt
      have h0 : f (1 - cndCDF f x) = 0 :=
        le_antisymm ((hf.le_iff ⟨le_rfl, zero_le_one⟩ hmem).mpr (not_le.mp hgt).le)
          (hf.1.2.2.2 _ hmem).1
      rw [h0] at hrec
      linarith
    have hinv := hf.apply_apply_eq_of_le_zero ⟨hmem.1, hle_f0⟩
    rw [hrec, hinv]
    ring

/-- **Proposition 3.8(2) (lower recurrence)** ([AwanVadhan2023, p. 9]): for any symmetric
trade-off function `f`, `cndCDF f x = f (1 - cndCDF f (x + 1))` whenever `cndCDF f (x + 1) < 1`. -/
theorem cndCDF_eq_apply_one_sub_of_lt_one {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    {x : ℝ} (hx : cndCDF f (x + 1) < 1) :
    cndCDF f x = f (1 - cndCDF f (x + 1)) := by
  have hpos : 0 < cndCDF f (-x - 1) := by
    rw [cndCDF_symm f (-x - 1), show -(-x - 1) = x + 1 by ring]
    linarith
  have hstep := cndCDF_eq_one_sub_of_pos hf (x := -x) hpos
  rw [cndCDF_symm f (-x), neg_neg, cndCDF_symm f (-x - 1), show -(-x - 1) = x + 1 by ring] at hstep
  linarith

private theorem concaveOn_Icc_of_affine_left_crossing {g : ℝ → ℝ} {a b c s x y u v : ℝ}
    (hbc : b ≤ c) (haff : ∀ t ∈ Icc a b, g t = g b + s * (t - b))
    (hconc : ConcaveOn ℝ (Icc b c) g) (htang : ∀ t ∈ Icc b c, g t ≤ g b + s * (t - b))
    (hxab : x ∈ Icc a b) (hybc : y ∈ Icc b c) (hby : b < y)
    (hu : 0 ≤ u) (huv : u + v = 1) (hbz : b < u * x + v * y) :
    u * g x + v * g y ≤ g (u * x + v * y) := by
  set z := u * x + v * y with hz_def
  have hby_pos : 0 < y - b := sub_pos.mpr hby
  set t := (y - z) / (y - b)
  set w := (z - b) / (y - b)
  have hzy : z ≤ y := by
    rw [hz_def]
    have hux : u * x ≤ u * y := mul_le_mul_of_nonneg_left (hxab.2.trans hybc.1) hu
    have huy : u * y + v * y = y := by linear_combination y * huv
    linarith
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hzy) hby_pos.le
  have hw0 : 0 ≤ w := div_nonneg (sub_nonneg.mpr hbz.le) hby_pos.le
  have htw : t + w = 1 := by
    simp only [t, w, ← add_div]
    rw [show y - z + (z - b) = y - b by ring, div_self hby_pos.ne']
  have hcomb : t * b + w * y = z := by
    simp only [t, w]
    field_simp [hby_pos.ne']
    ring
  have hmid : t * g b + w * g y ≤ g z := by
    have hm := hconc.2 ⟨le_rfl, hbc⟩ hybc ht0 hw0 htw
    simpa only [smul_eq_mul, hcomb] using hm
  have hvw : 0 ≤ v - w := by
    have heq : (v - w) * (y - b) = u * (b - x) := by
      simp only [w, z]
      field_simp [hby_pos.ne']
      linear_combination -b * huv
    exact nonneg_of_mul_nonneg_left (heq ▸ mul_nonneg hu (sub_nonneg.mpr hxab.2)) hby_pos
  have hbal : u * (x - b) + (v - w) * (y - b) = 0 := by
    have hv1 : v = 1 - u := by linarith
    simp only [w, z]
    field_simp [hby_pos.ne']
    rw [hv1]
    ring
  have h1 : g x - g b = s * (x - b) := by
    rw [haff x hxab]
    ring
  have h2 : g y - g b ≤ s * (y - b) := by linarith [htang y hybc]
  have hmul := mul_le_mul_of_nonneg_left h2 hvw
  have hdiff : u * (g x - g b) + (v - w) * (g y - g b) ≤ 0 := by
    have hs : u * (g x - g b) = s * (u * (x - b)) := by
      rw [h1]
      ring
    have ht : s * (u * (x - b)) + s * ((v - w) * (y - b)) = 0 := by
      linear_combination s * hbal
    linarith
  have hrem : u * g x + v * g y - (t * g b + w * g y) =
      u * (g x - g b) + (v - w) * (g y - g b) := by
    linear_combination g b * (huv - htw)
  linarith

/-- Gluing lemma: if `g` is affine with slope `s` on `[a, b]`, concave on `[b, c]`, and satisfies
`g y ≤ g b + s * (y - b)` on `[b, c]`, then `g` is concave on `[a, c]`. -/
theorem concaveOn_Icc_of_affine_left {g : ℝ → ℝ} {a b c s : ℝ} (hbc : b ≤ c)
    (haff : ∀ x ∈ Icc a b, g x = g b + s * (x - b))
    (hconc : ConcaveOn ℝ (Icc b c) g)
    (htang : ∀ y ∈ Icc b c, g y ≤ g b + s * (y - b)) :
    ConcaveOn ℝ (Icc a c) g := by
  refine ⟨convex_Icc a c, fun x hx y hy u v hu hv huv => ?_⟩
  simp only [smul_eq_mul]
  have hstep : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, x ≤ y →
      ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 → u * g x + v * g y ≤ g (u * x + v * y) := by
    intro x hx y hy hxy u v hu hv huv
    by_cases hyb : y ≤ b
    · have hz : u * x + v * y ∈ Icc a b :=
        convex_Icc a b ⟨hx.1, hxy.trans hyb⟩ ⟨hy.1, hyb⟩ hu hv huv
      rw [haff x ⟨hx.1, hxy.trans hyb⟩, haff y ⟨hy.1, hyb⟩, haff _ hz]
      exact le_of_eq (by linear_combination (g b - s * b) * huv)
    · by_cases hbx : b ≤ x
      · exact hconc.2 ⟨hbx, hx.2⟩ ⟨hbx.trans hxy, hy.2⟩ hu hv huv
      · have hxab : x ∈ Icc a b := ⟨hx.1, (not_le.mp hbx).le⟩
        have hybc : y ∈ Icc b c := ⟨(not_le.mp hyb).le, hy.2⟩
        by_cases hzb : u * x + v * y ≤ b
        · have hzab : u * x + v * y ∈ Icc a b := ⟨(convex_Icc a c hx hy hu hv huv).1, hzb⟩
          rw [haff x hxab, haff _ hzab]
          have hgy := mul_le_mul_of_nonneg_left (htang y hybc) hv
          have hlin : u * (g b + s * (x - b)) + v * (g b + s * (y - b)) =
              g b + s * (u * x + v * y - b) := by
            linear_combination (g b - s * b) * huv
          linarith
        · exact concaveOn_Icc_of_affine_left_crossing hbc haff hconc htang hxab hybc
            (not_le.mp hyb) hu huv (not_le.mp hzb)
  rcases le_total x y with hxy | hyx
  · exact hstep x hx y hy hxy u v hu hv huv
  · rw [add_comm (u * g x), add_comm (u * x)]
    exact hstep y hy x hx hyx v u hv hu (by linarith)

/-- Right-side tangent bound for `cndCDF f` at `1 / 2` on `[1 / 2, 3 / 2]`. -/
private theorem cndCDF_le_tangent_first {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) {y : ℝ}
    (hy : y ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    cndCDF f y ≤ cndCDF f (1 / 2) + (1 - 2 * tradeOffFixedPoint f) * (y - 1 / 2) := by
  set c := tradeOffFixedPoint f with hc_def
  rw [cndCDF_of_half_le hf.1 hy.1, cndCDF_of_half_le hf.1 le_rfl]
  have hy1 : y - 1 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hprev : cndCDF f (y - 1) = c + (1 - 2 * c) * (y - 1 / 2) := by
    rw [cndCDF_of_mem_Icc f hy1, ← hc_def]
    ring
  have hhalf : cndCDF f ((1 / 2 : ℝ) - 1) = c := by
    rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by ring, cndCDF_of_mem_Icc f (by norm_num), ← hc_def]
    ring
  have hchalf : c ≤ 1 / 2 := (tradeOffFixedPoint_spec hf.1).1.2
  have hge_c : tradeOffFixedPoint f ≤ cndCDF f (y - 1) := by
    rw [← hc_def, hprev]
    nlinarith [hy.1]
  have hlip := hf.sub_le_sub_of_ge_fixedPoint le_rfl hge_c
    (cndCDF_mem_Icc hf.1 (y - 1)).2
  rw [← hc_def, hprev] at hlip
  rw [hhalf, hprev]
  linarith

/-- Induction step establishing concavity of `cndCDF f` on `[-1 / 2, n + 1 / 2]`. -/
private theorem concaveOn_cndCDF_Icc_nat {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) :
    ∀ n : ℕ, ConcaveOn ℝ (Icc (-1 / 2 : ℝ) (n + 1 / 2)) (cndCDF f) := by
  intro n
  induction n with
  | zero =>
    refine ⟨convex_Icc _ _, fun x hx y hy u v hu hv huv => ?_⟩
    simp only [Nat.cast_zero, zero_add] at hx hy
    have hz : u * x + v * y ∈ Icc (-1 / 2 : ℝ) (1 / 2) := convex_Icc _ _ hx hy hu hv huv
    simp only [smul_eq_mul]
    rw [cndCDF_of_mem_Icc f hx, cndCDF_of_mem_Icc f hy, cndCDF_of_mem_Icc f hz]
    exact le_of_eq (by linear_combination (1 / 2) * huv)
  | succ n ih =>
    have hn_ge : (1 / 2 : ℝ) ≤ (n + 1 : ℕ) + 1 / 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
    have hhi : ConcaveOn ℝ (Icc (1 / 2 : ℝ) ((n + 1 : ℕ) + 1 / 2)) (cndCDF f) := by
      refine ⟨convex_Icc _ _, fun x hx y hy u v hu hv huv => ?_⟩
      simp only [smul_eq_mul]
      have hz : u * x + v * y ∈ Icc (1 / 2 : ℝ) ((n + 1 : ℕ) + 1 / 2) :=
        convex_Icc _ _ hx hy hu hv huv
      rw [cndCDF_of_half_le hf.1 hx.1, cndCDF_of_half_le hf.1 hy.1, cndCDF_of_half_le hf.1 hz.1]
      have hx2 : x ≤ (n : ℝ) + 1 + 1 / 2 := by simpa [Nat.cast_add, Nat.cast_one] using hx.2
      have hy2 : y ≤ (n : ℝ) + 1 + 1 / 2 := by simpa [Nat.cast_add, Nat.cast_one] using hy.2
      have hz1 : u * (x - 1) + v * (y - 1) = (u * x + v * y) - 1 := by linear_combination -huv
      have hstep := ih.2 (x := x - 1) (y := y - 1) ⟨by linarith [hx.1], by linarith⟩
        ⟨by linarith [hy.1], by linarith⟩ hu hv huv
      simp only [smul_eq_mul, hz1] at hstep
      have hanti := hf.1.2.2.1
        (convex_Icc 0 1 (cndCDF_mem_Icc hf.1 _) (cndCDF_mem_Icc hf.1 _) hu hv huv)
        (cndCDF_mem_Icc hf.1 _) hstep
      simp only [smul_eq_mul] at hanti
      have hconv := hf.1.1.2 (cndCDF_mem_Icc hf.1 (x - 1)) (cndCDF_mem_Icc hf.1 (y - 1)) hu hv huv
      simp only [smul_eq_mul] at hconv
      have huv1 : u * 1 + v * 1 = 1 := by linarith
      linarith
    have htang : ∀ y ∈ Icc (1 / 2 : ℝ) ((n + 1 : ℕ) + 1 / 2),
        cndCDF f y ≤ cndCDF f (1 / 2) + (1 - 2 * tradeOffFixedPoint f) * (y - 1 / 2) := by
      intro y hy
      by_cases hy3 : y ≤ 3 / 2
      · exact cndCDF_le_tangent_first hf ⟨hy.1, hy3⟩
      · have hy3_lt : 3 / 2 < y := not_le.mp hy3
        have hslope := hhi.neg.slope_mono_adjacent ⟨le_rfl, hn_ge⟩ hy
          (by norm_num : (1 / 2 : ℝ) < 3 / 2) hy3_lt
        dsimp only [Pi.neg_apply] at hslope
        have h1 := cndCDF_le_tangent_first hf ⟨by norm_num, le_rfl⟩
        have hdiv : -(1 - 2 * tradeOffFixedPoint f) ≤
            (-cndCDF f (3 / 2) - -cndCDF f (1 / 2)) / (3 / 2 - 1 / 2) := by linarith
        have h2 := hdiv.trans hslope
        rw [le_div_iff₀ (sub_pos.mpr hy3_lt)] at h2
        linarith
    refine concaveOn_Icc_of_affine_left hn_ge (fun x hx => ?_) hhi htang
    rw [cndCDF_of_mem_Icc f hx, cndCDF_of_mem_Icc f (by norm_num)]
    ring

/-- `cndCDF f` is concave on `[-1 / 2, ∞)` for every symmetric trade-off function `f`. -/
theorem concaveOn_cndCDF_Ici {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) :
    ConcaveOn ℝ (Ici (-1 / 2 : ℝ)) (cndCDF f) := by
  refine ⟨convex_Ici (-1 / 2), fun x hx y hy u v hu hv huv => ?_⟩
  let n : ℕ := ⌈max x y⌉.toNat + 1
  exact (concaveOn_cndCDF_Icc_nat hf n).2
    ⟨hx, (le_max_left x y).trans (lt_nat_add_half (max x y)).le⟩
    ⟨hy, (le_max_right x y).trans (lt_nat_add_half (max x y)).le⟩ hu hv huv

/-- `cndCDF f` is convex on `(-∞, 1 / 2]` for every symmetric trade-off function `f`. -/
theorem convexOn_cndCDF_Iic {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) :
    ConvexOn ℝ (Iic (1 / 2 : ℝ)) (cndCDF f) := by
  refine ⟨convex_Iic (1 / 2), fun x hx y hy u v hu hv huv => ?_⟩
  simp only [smul_eq_mul]
  have hconc := (concaveOn_cndCDF_Ici hf).2 (show (-1 / 2 : ℝ) ≤ -x by linarith [mem_Iic.mp hx])
    (show (-1 / 2 : ℝ) ≤ -y by linarith [mem_Iic.mp hy]) hu hv huv
  simp only [smul_eq_mul] at hconc
  rw [cndCDF_symm f x, cndCDF_symm f y, cndCDF_symm f (u * x + v * y),
    show -(u * x + v * y) = u * (-x) + v * (-y) by ring]
  linarith

/-- **Proposition 3.8(4)** ([AwanVadhan2023, p. 9]): `cndCDF f` is strictly increasing on its
open support `{x | 0 < cndCDF f x < 1}`. -/
theorem strictMonoOn_cndCDF_support {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    (hnt : IsNontrivialTradeOff f) :
    StrictMonoOn (cndCDF f) {x | 0 < cndCDF f x ∧ cndCDF f x < 1} := by
  intro a ha b hb hab
  have hc := tradeOffFixedPoint_mem_Ico hnt
  refine lt_of_le_of_ne (monotone_cndCDF hf.1 hab.le) fun heq => ?_
  have hright : ∀ u v, -1 / 2 ≤ u → u < v → cndCDF f u = cndCDF f v → cndCDF f v < 1 → False := by
    intro u v hu huv huv_eq hv1
    have hconst : ∀ y ≥ v, cndCDF f y = cndCDF f v := by
      intro y hy
      rcases hy.eq_or_lt with rfl | hvy
      · rfl
      · refine le_antisymm ?_ (monotone_cndCDF hf.1 hvy.le)
        have hslope := (concaveOn_cndCDF_Ici hf).neg.slope_mono_adjacent hu
          (hu.trans (huv.le.trans hvy.le)) huv hvy
        dsimp only [Pi.neg_apply] at hslope
        rw [huv_eq, sub_self, zero_div] at hslope
        have hmul := mul_nonneg hslope (sub_pos.mpr hvy).le
        rw [div_mul_cancel₀ _ (sub_pos.mpr hvy).ne'] at hmul
        linarith
    have hev : ∀ᶠ y in atTop, cndCDF f v < cndCDF f y :=
      (tendsto_cndCDF_atTop hnt).eventually (Ioi_mem_nhds hv1)
    obtain ⟨y, hy1, hy2⟩ := (hev.and (Ici_mem_atTop v)).exists
    exact hy1.ne' (hconst y hy2)
  by_cases ha_ge : -1 / 2 ≤ a
  · exact hright a b ha_ge hab heq hb.2
  · by_cases hb_le : b ≤ 1 / 2
    · have h1 : cndCDF f (-b) = cndCDF f (-a) := by
        rw [cndCDF_symm f (-b), cndCDF_symm f (-a), neg_neg, neg_neg, heq]
      have h2 : cndCDF f (-a) < 1 := by
        rw [cndCDF_symm f (-a), neg_neg]
        linarith [ha.1]
      exact hright (-b) (-a) (by linarith) (by linarith) h1 h2
    · have hlt : cndCDF f (-1 / 2) < cndCDF f (1 / 2) := by
        rw [cndCDF_of_mem_Icc f (by norm_num), cndCDF_of_mem_Icc f (by norm_num)]
        linarith [hc.2]
      have h1 := monotone_cndCDF hf.1 (not_le.mp ha_ge).le
      have h2 := monotone_cndCDF hf.1 (not_le.mp hb_le).le
      linarith

/-- Right-differentiability of `cndCDF f` at every `x : ℝ`. -/
theorem hasDerivWithinAt_cndCDF {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) (x : ℝ) :
    HasDerivWithinAt (cndCDF f) (cndDensity f x) (Ioi x) x := by
  by_cases hx : -1 / 2 < x
  · have hmem : x ∈ interior (Ici (-1 / 2 : ℝ)) := by rwa [interior_Ici]
    have hd :=
      ((concaveOn_cndCDF_Ici hf).neg.hasDerivWithinAt_rightDeriv_of_mem_interior hmem).neg
    have hd' :
        HasDerivWithinAt (cndCDF f) (-derivWithin (-cndCDF f) (Ioi x) x) (Ioi x) x :=
      hd.congr (fun _ _ => by simp) (by simp)
    have heq : -derivWithin (-cndCDF f) (Ioi x) x = cndDensity f x :=
      (hd'.derivWithin (uniqueDiffWithinAt_Ioi x)).symm
    rwa [heq] at hd'
  · have hmem : x ∈ interior (Iic (1 / 2 : ℝ)) := by
      rw [interior_Iic]
      change x < 1 / 2
      linarith
    exact (convexOn_cndCDF_Iic hf).hasDerivWithinAt_rightDeriv_of_mem_interior hmem

/-- `cndDensity f x ≥ 0` for all `x : ℝ`. -/
theorem cndDensity_nonneg {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) (x : ℝ) :
    0 ≤ cndDensity f x := by
  have hd := hasDerivWithinAt_cndCDF hf x
  have htend : Tendsto (slope (cndCDF f) x) (nhdsWithin x (Ioi x)) (𝓝 (cndDensity f x)) := by
    simpa only [sdiff_singleton_eq_self self_notMem_Ioi] using
      hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hev : ∀ᶠ y in nhdsWithin x (Ioi x), (0 : ℝ) ≤ slope (cndCDF f) x y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (monotone_cndCDF hf.1 (mem_Ioi.mp hy).le))
      (sub_pos.mpr (mem_Ioi.mp hy)).le
  exact ge_of_tendsto htend hev

/-- **Proposition 3.8(3) (right half)** ([AwanVadhan2023, p. 9]): `cndDensity f` is antitone on
`(-1 / 2, ∞)`. -/
theorem antitoneOn_cndDensity {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) :
    AntitoneOn (cndDensity f) (Ioi (-1 / 2 : ℝ)) := by
  intro x hx y hy hxy
  have hmono := (concaveOn_cndCDF_Ici hf).neg.monotoneOn_rightDeriv
  rw [interior_Ici] at hmono
  have hle := hmono hx hy hxy
  have hneg : ∀ z : ℝ, derivWithin (-cndCDF f) (Ioi z) z = -cndDensity f z := fun z =>
    ((hasDerivWithinAt_cndCDF hf z).neg).derivWithin (uniqueDiffWithinAt_Ioi z)
  dsimp only at hle
  rw [hneg x, hneg y] at hle
  linarith

/-- **Proposition 3.8(3) (left half)** ([AwanVadhan2023, p. 9]): `cndDensity f` is monotone on
`(-∞, 1 / 2)`. -/
theorem monotoneOn_cndDensity {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) :
    MonotoneOn (cndDensity f) (Iio (1 / 2 : ℝ)) := by
  have hmono := (convexOn_cndCDF_Iic hf).monotoneOn_rightDeriv
  rwa [interior_Iic] at hmono

/-- On `(-1 / 2, 1 / 2)`, `cndDensity f x = 1 - 2 * tradeOffFixedPoint f`. -/
theorem cndDensity_of_mem_Ioo {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    cndDensity f x = 1 - 2 * tradeOffFixedPoint f := by
  have h1 : HasDerivAt (fun t : ℝ => tradeOffFixedPoint f * (1 / 2 - t))
      (tradeOffFixedPoint f * (0 - 1)) x :=
    ((hasDerivAt_const x (1 / 2 : ℝ)).sub (hasDerivAt_id x)).const_mul (tradeOffFixedPoint f)
  have h2 : HasDerivAt (fun t : ℝ => (1 - tradeOffFixedPoint f) * (t + 1 / 2))
      ((1 - tradeOffFixedPoint f) * 1) x :=
    ((hasDerivAt_id x).add_const (1 / 2 : ℝ)).const_mul (1 - tradeOffFixedPoint f)
  have hd : HasDerivAt (fun t : ℝ => tradeOffFixedPoint f * (1 / 2 - t) +
      (1 - tradeOffFixedPoint f) * (t + 1 / 2)) (1 - 2 * tradeOffFixedPoint f) x := by
    have hs := h1.add h2
    rwa [show tradeOffFixedPoint f * (0 - 1) + (1 - tradeOffFixedPoint f) * 1 =
      1 - 2 * tradeOffFixedPoint f by ring] at hs
  have heq : cndCDF f =ᶠ[nhds x] fun t => tradeOffFixedPoint f * (1 / 2 - t) +
      (1 - tradeOffFixedPoint f) * (t + 1 / 2) :=
    mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun t ht => cndCDF_of_mem_Icc f ⟨ht.1.le, ht.2.le⟩
  exact ((hd.congr_of_eventuallyEq heq).hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ioi x)

/-- Global upper bound `cndDensity f x ≤ 1 - 2 * tradeOffFixedPoint f` on all of `ℝ`. -/
theorem cndDensity_le {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) (x : ℝ) :
    cndDensity f x ≤ 1 - 2 * tradeOffFixedPoint f := by
  have h0 : cndDensity f 0 = 1 - 2 * tradeOffFixedPoint f := cndDensity_of_mem_Ioo (by norm_num)
  rw [← h0]
  by_cases hx : x ≤ 0
  · have hx_lt : x ∈ Iio (1 / 2 : ℝ) := by
      change x < 1 / 2
      linarith
    exact monotoneOn_cndDensity hf hx_lt (by norm_num) hx
  · have hx_gt : x ∈ Ioi (-1 / 2 : ℝ) := by
      change -1 / 2 < x
      linarith
    exact antitoneOn_cndDensity hf (by norm_num) hx_gt (not_le.mp hx).le

/-- Measurability of `cndDensity f`. -/
theorem measurable_cndDensity {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) :
    Measurable (cndDensity f) := by
  let c := 1 - 2 * tradeOffFixedPoint f
  let g₁ : ℝ → ℝ := fun x => if x < 1 / 2 then cndDensity f x else c
  let g₂ : ℝ → ℝ := fun x => if -1 / 2 < x then cndDensity f x else c
  have hg₁ : Monotone g₁ := by
    intro x y hxy
    dsimp only [g₁]
    split_ifs with hx hy hy
    · exact monotoneOn_cndDensity hf hx hy hxy
    · exact cndDensity_le hf x
    · exact absurd (hxy.trans_lt hy) hx
    · exact le_rfl
  have hg₂ : Antitone g₂ := by
    intro x y hxy
    dsimp only [g₂]
    split_ifs with hy hx hx
    · exact antitoneOn_cndDensity hf hx hy hxy
    · exact cndDensity_le hf y
    · exact absurd (hx.trans_le hxy) hy
    · exact le_rfl
  have heq : cndDensity f = fun x => if x < 1 / 2 then g₁ x else g₂ x := by
    funext x
    dsimp only [g₁, g₂]
    by_cases hx : x < 1 / 2
    · rw [ite_eq_left hx, ite_eq_left hx]
    · have hx' : -1 / 2 < x := by linarith
      rw [ite_eq_right hx, ite_eq_left hx']
  rw [heq]
  exact hg₁.measurable.ite measurableSet_Iio hg₂.measurable

/-- Fundamental theorem of calculus for `cndCDF f`:
`∫ x in a..b, cndDensity f x = cndCDF f b - cndCDF f a` for all `a ≤ b`. -/
theorem intervalIntegral_cndDensity {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) {a b : ℝ}
    (hab : a ≤ b) :
    ∫ x in a..b, cndDensity f x = cndCDF f b - cndCDF f a := by
  have hint : IntervalIntegrable (cndDensity f) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact Integrable.of_mem_Icc 0 (1 - 2 * tradeOffFixedPoint f)
      (measurable_cndDensity hf).aemeasurable
      (Eventually.of_forall fun x => ⟨cndDensity_nonneg hf x, cndDensity_le hf x⟩)
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (continuous_cndCDF hf.1).continuousOn (fun x _ => hasDerivWithinAt_cndCDF hf x) hint

/-- Measure of `(a, b]` under `cndMeasure f` equals `ENNReal.ofReal (cndCDF f b - cndCDF f a)`. -/
theorem cndMeasure_Ioc {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) {a b : ℝ} (hab : a ≤ b) :
    cndMeasure f (Ioc a b) = ENNReal.ofReal (cndCDF f b - cndCDF f a) := by
  rw [cndMeasure, withDensity_apply _ measurableSet_Ioc, ← intervalIntegral_cndDensity hf hab,
    intervalIntegral.integral_of_le hab,
    ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_mem_Icc 0 (1 - 2 * tradeOffFixedPoint f)
        (measurable_cndDensity hf).aemeasurable
        (Eventually.of_forall fun x => ⟨cndDensity_nonneg hf x, cndDensity_le hf x⟩))
      (Eventually.of_forall (cndDensity_nonneg hf))]

/-- Measure of `(-∞, x]` under `cndMeasure f` equals `ENNReal.ofReal (cndCDF f x)`. -/
theorem cndMeasure_Iic {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) (hnt : IsNontrivialTradeOff f)
    (x : ℝ) : cndMeasure f (Iic x) = ENNReal.ofReal (cndCDF f x) := by
  have hunion : Iic x = ⋃ n : ℕ, Ioc (x - (n : ℝ)) x := by
    ext y
    simp only [mem_Iic, mem_iUnion, mem_Ioc]
    constructor
    · intro hy
      refine ⟨⌈x - y⌉.toNat + 1, ?_, hy⟩
      have h1 : x - y ≤ (⌈x - y⌉ : ℝ) := Int.le_ceil _
      have h2 : (⌈x - y⌉ : ℝ) ≤ (⌈x - y⌉.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat _
      push_cast
      linarith
    · rintro ⟨_, _, hy⟩
      exact hy
  have hmono : Monotone fun n : ℕ => Ioc (x - (n : ℝ)) x := fun _ _ hmn =>
    Ioc_subset_Ioc_left (by gcongr)
  rw [hunion, hmono.measure_iUnion]
  have hterm : ∀ n : ℕ, cndMeasure f (Ioc (x - (n : ℝ)) x) =
      ENNReal.ofReal (cndCDF f x - cndCDF f (x - (n : ℝ))) := fun n =>
    cndMeasure_Ioc hf (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simp_rw [hterm]
  have htend_sub : Tendsto (fun n : ℕ => x - (n : ℝ)) atTop atBot :=
    (tendsto_atBot_add_const_left atTop x
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).congr
      fun n => (sub_eq_add_neg x (n : ℝ)).symm
  have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (cndCDF f x - cndCDF f (x - (n : ℝ))))
      atTop (𝓝 (ENNReal.ofReal (cndCDF f x))) := by
    have h1 := ((tendsto_cndCDF_atBot hnt).comp htend_sub).const_sub (cndCDF f x)
    rw [sub_zero] at h1
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
  have hmono_val : Monotone fun n : ℕ => ENNReal.ofReal (cndCDF f x - cndCDF f (x - (n : ℝ))) :=
    fun m n hmn => ENNReal.ofReal_le_ofReal (by
      have hle : x - (n : ℝ) ≤ x - (m : ℝ) := by gcongr
      linarith [monotone_cndCDF hf.1 hle])
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_val) htend

/-- **Proposition 3.8(1)** ([AwanVadhan2023, p. 9]): `cndMeasure f` is a probability measure on `ℝ`
whose cumulative distribution function equals `cndCDF f`. -/
theorem isProbabilityMeasure_cndMeasure {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    (hnt : IsNontrivialTradeOff f) : IsProbabilityMeasure (cndMeasure f) := by
  constructor
  have hunion : (univ : Set ℝ) = ⋃ n : ℕ, Iic (n : ℝ) := by
    ext y
    simp only [mem_univ, mem_iUnion, mem_Iic, true_iff]
    exact exists_nat_ge y
  have hmono : Monotone fun n : ℕ => Iic (n : ℝ) := fun _ _ hmn =>
    Iic_subset_Iic.mpr (by exact_mod_cast hmn)
  rw [hunion, hmono.measure_iUnion]
  simp_rw [cndMeasure_Iic hf hnt]
  have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (cndCDF f (n : ℝ))) atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_cndCDF_atTop hnt).comp tendsto_natCast_atTop_atTop)
  have hmono_val : Monotone fun n : ℕ => ENNReal.ofReal (cndCDF f (n : ℝ)) :=
    fun _ _ hmn => ENNReal.ofReal_le_ofReal (monotone_cndCDF hf.1 (by exact_mod_cast hmn))
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_val) htend

/-- The CDF of `cndMeasure f` equals `cndCDF f` everywhere on `ℝ`. -/
theorem cdf_cndMeasure_eq {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    (hnt : IsNontrivialTradeOff f) (x : ℝ) : cdf (cndMeasure f) x = cndCDF f x := by
  have := isProbabilityMeasure_cndMeasure hf hnt
  rw [cdf_eq_real, measureReal_def, cndMeasure_Iic hf hnt x,
    ENNReal.toReal_ofReal (cndCDF_mem_Icc hf.1 x).1]

private theorem cndMeasure_map_add_eq_withDensity (f : ℝ → ℝ) (m : ℝ) :
    (cndMeasure f).map (· + m) =
      volume.withDensity fun x => ENNReal.ofReal (cndDensity f (x - m)) := by
  ext s hs
  rw [Measure.map_apply (measurable_add_const m) hs, cndMeasure,
    withDensity_apply _ (hs.preimage (measurable_add_const m)), withDensity_apply _ hs,
    ← lintegral_indicator (hs.preimage (measurable_add_const m)), ← lintegral_indicator hs,
    ← lintegral_add_right_eq_self (s.indicator fun x => ENNReal.ofReal (cndDensity f (x - m))) m]
  congr 1
  ext z
  by_cases hz : z + m ∈ s <;> simp [hz]

private theorem cndDensity_sub_one_eq {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    (hnt : IsNontrivialTradeOff f) {x : ℝ} (hx0 : 0 < cndCDF f x) (hx1 : cndCDF f x < 1) :
    cndDensity f (x - 1) =
      (-derivWithin f (Iio (1 - cndCDF f x)) (1 - cndCDF f x)) * cndDensity f x := by
  have hmem_int : 1 - cndCDF f x ∈ interior (Icc (0 : ℝ) 1) := by
    rw [interior_Icc]
    exact ⟨by linarith, by linarith⟩
  have hdf := hf.1.1.hasDerivWithinAt_leftDeriv_of_mem_interior hmem_int
  have hd_sub : HasDerivWithinAt (fun y => 1 - cndCDF f y) (-cndDensity f x) (Ioi x) x := by
    have h := (hasDerivWithinAt_const x (Ioi x) (1 : ℝ)).sub (hasDerivWithinAt_cndCDF hf x)
    rwa [zero_sub] at h
  have hev_lt1 : ∀ᶠ y in 𝓝 x, cndCDF f y < 1 :=
    (continuous_cndCDF hf.1).continuousAt.eventually (Iio_mem_nhds hx1)
  rw [Metric.eventually_nhds_iff] at hev_lt1
  obtain ⟨δ, hδ, hball⟩ := hev_lt1
  have hmaps : MapsTo (fun y => 1 - cndCDF f y) (Ioo x (x + δ)) (Iio (1 - cndCDF f x)) := by
    intro y hy
    have hdist : dist y x < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      linarith [hy.2]
    have hlt := strictMonoOn_cndCDF_support hf hnt ⟨hx0, hx1⟩
      ⟨hx0.trans_le (monotone_cndCDF hf.1 hy.1.le), hball hdist⟩ hy.1
    change 1 - cndCDF f y < 1 - cndCDF f x
    linarith
  have hd_comp := hdf.comp x (hd_sub.mono Ioo_subset_Ioi_self) hmaps
  have hcongr : ∀ y ∈ Ioo x (x + δ), cndCDF f (y - 1) = f (1 - cndCDF f y) := by
    intro y hy
    have hdist : dist y x < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      linarith [hy.2]
    simpa only [sub_add_cancel] using cndCDF_eq_apply_one_sub_of_lt_one hf (x := y - 1)
      (by simpa only [sub_add_cancel] using hball hdist)
  have hrec_x : cndCDF f (x - 1) = f (1 - cndCDF f x) := by
    simpa only [sub_add_cancel] using cndCDF_eq_apply_one_sub_of_lt_one hf (x := x - 1)
      (by simpa only [sub_add_cancel] using hx1)
  have hd_shift := hd_comp.congr hcongr hrec_x
  have hd_direct : HasDerivWithinAt (fun y => cndCDF f (y - 1)) (cndDensity f (x - 1))
      (Ioo x (x + δ)) x := by
    have h1 := (hasDerivWithinAt_cndCDF hf (x - 1)).comp x
      ((hasDerivWithinAt_id x (Ioo x (x + δ))).sub_const 1)
      (fun y hy => by
        change x - 1 < y - 1
        linarith [hy.1])
    rwa [mul_one] at h1
  have huniq_pt : UniqueDiffWithinAt ℝ (Ioo x (x + δ)) x :=
    (uniqueDiffWithinAt_Ioi x).mono_nhds (by
      rw [nhdsWithin_Ioo_eq_nhdsGT (lt_add_of_pos_right x hδ)])
  have huniq := (hd_direct.derivWithin huniq_pt).symm.trans (hd_shift.derivWithin huniq_pt)
  linarith

private theorem cndDensity_eq_zero_of_cdf_eq_one {f : ℝ → ℝ} (hf : IsTradeOffFunction f)
    {x : ℝ} (hx : cndCDF f x = 1) : cndDensity f x = 0 := by
  have hd : HasDerivWithinAt (cndCDF f) 0 (Ioi x) x :=
    (hasDerivWithinAt_const x (Ioi x) (1 : ℝ)).congr
      (fun y hy => le_antisymm (cndCDF_mem_Icc hf y).2 (hx ▸ monotone_cndCDF hf (mem_Ioi.mp hy).le))
      hx
  exact hd.derivWithin (uniqueDiffWithinAt_Ioi x)

private theorem cndDensity_sub_one_eq_zero_of_cdf_eq_zero {f : ℝ → ℝ} (hf : IsTradeOffFunction f)
    {x : ℝ} (hx : cndCDF f x = 0) : cndDensity f (x - 1) = 0 := by
  have h0 : cndCDF f (x - 1) = 0 :=
    le_antisymm ((monotone_cndCDF hf (by linarith)).trans_eq hx) (cndCDF_mem_Icc hf _).1
  have hd : HasDerivWithinAt (cndCDF f) 0 (Ioo (x - 1) x) (x - 1) :=
    (hasDerivWithinAt_const (x - 1) (Ioo (x - 1) x) (0 : ℝ)).congr
      (fun y hy => le_antisymm ((monotone_cndCDF hf hy.2.le).trans_eq hx) (cndCDF_mem_Icc hf _).1)
      h0
  exact (hd.mono_of_mem_nhdsWithin (Ioo_mem_nhdsGT (by linarith))).derivWithin
    (uniqueDiffWithinAt_Ioi (x - 1))

private theorem leftDeriv_nonpos_of_tradeOff {f : ℝ → ℝ} (hf : IsTradeOffFunction f)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) : derivWithin f (Iio α) α ≤ 0 := by
  have hα_int : α ∈ interior (Icc (0 : ℝ) 1) := by
    rw [interior_Icc]
    exact hα
  have hd := hf.1.hasDerivWithinAt_leftDeriv_of_mem_interior hα_int
  have htend : Tendsto (slope f α) (nhdsWithin α (Iio α)) (𝓝 (derivWithin f (Iio α) α)) := by
    simpa only [sdiff_singleton_eq_self self_notMem_Iio] using
      hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hev : ∀ᶠ y in nhdsWithin α (Iio α), slope f α y ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT hα.1] with y hy
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hf.2.2.1 ⟨hy.1.le, hy.2.le.trans hα.2.le⟩ ⟨hα.1.le, hα.2.le⟩ hy.2.le))
      (sub_neg.mpr hy.2).le
  exact le_of_tendsto htend hev

private theorem cndDensity_neymanPearson_bounds {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    (hnt : IsNontrivialTradeOff f) {α t : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hFt : cndCDF f t = 1 - α) :
    (∀ x, (-derivWithin f (Iio α) α) * cndDensity f x < cndDensity f (x - 1) → t < x) ∧
      (∀ x, cndDensity f (x - 1) < (-derivWithin f (Iio α) α) * cndDensity f x → x ≤ t) := by
  have h1mα : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  set c := -derivWithin f (Iio α) α with hc_def
  have hc0 : 0 ≤ c := neg_nonneg.mpr (leftDeriv_nonpos_of_tradeOff hf.1 hα)
  have hmono_ld := hf.1.1.monotoneOn_leftDeriv
  rw [interior_Icc] at hmono_ld
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · by_contra hle
    have hxt : x ≤ t := not_lt.mp hle
    rcases (cndCDF_mem_Icc hf.1 x).1.eq_or_lt with hx0 | hx0
    · rw [cndDensity_sub_one_eq_zero_of_cdf_eq_zero hf.1 hx0.symm] at hx
      linarith [mul_nonneg hc0 (cndDensity_nonneg hf x)]
    · have hx1 : cndCDF f x < 1 := (monotone_cndCDF hf.1 hxt).trans_lt (hFt.symm ▸ h1mα.2)
      rw [cndDensity_sub_one_eq hf hnt hx0 hx1] at hx
      have hFx_le : cndCDF f x ≤ 1 - α := (monotone_cndCDF hf.1 hxt).trans_eq hFt
      have hle_d : derivWithin f (Iio α) α ≤
          derivWithin f (Iio (1 - cndCDF f x)) (1 - cndCDF f x) :=
        hmono_ld hα ⟨by linarith, by linarith⟩ (by linarith)
      have hneg_le : -derivWithin f (Iio (1 - cndCDF f x)) (1 - cndCDF f x) ≤ c := by
        rw [hc_def]
        linarith
      have hmul := mul_le_mul_of_nonneg_right hneg_le (cndDensity_nonneg hf x)
      linarith
  · by_contra hgt
    have htx : t < x := not_le.mp hgt
    rcases (cndCDF_mem_Icc hf.1 x).2.eq_or_lt with hx1 | hx1
    · rw [cndDensity_eq_zero_of_cdf_eq_one hf.1 hx1, mul_zero] at hx
      linarith [cndDensity_nonneg hf (x - 1)]
    · have hx0 : 0 < cndCDF f x := h1mα.1.trans_le (hFt ▸ monotone_cndCDF hf.1 htx.le)
      rw [cndDensity_sub_one_eq hf hnt hx0 hx1] at hx
      have hlt_F : 1 - α < cndCDF f x :=
        hFt ▸ strictMonoOn_cndCDF_support hf hnt ⟨hFt ▸ h1mα.1, hFt ▸ h1mα.2⟩ ⟨hx0, hx1⟩ htx
      have hle_d : derivWithin f (Iio (1 - cndCDF f x)) (1 - cndCDF f x) ≤
          derivWithin f (Iio α) α :=
        hmono_ld ⟨by linarith, by linarith⟩ hα (by linarith)
      have hc_le : c ≤ -derivWithin f (Iio (1 - cndCDF f x)) (1 - cndCDF f x) := by
        rw [hc_def]
        linarith
      have hmul := mul_le_mul_of_nonneg_right hc_le (cndDensity_nonneg hf x)
      linarith

/-- Exact unit-shift trade-off of `cndMeasure f` on `(0, 1)`: attains both `f α` and
`cndCDF f (cdfQuantile (cndCDF f) (1 - α) - 1)` ([AwanVadhan2023, Theorem 3.9, App. F, p. 11]). -/
theorem tradeOff_cndMeasure_one {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    (hnt : IsNontrivialTradeOff f) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    tradeOff (cndMeasure f) ((cndMeasure f).map (· + 1)) α = f α ∧
      f α = cndCDF f (cdfQuantile (cndCDF f) (1 - α) - 1) := by
  have := isProbabilityMeasure_cndMeasure hf hnt
  have h1mα : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  set t := cdfQuantile (cndCDF f) (1 - α)
  have hFt : cndCDF f t = 1 - α :=
    cdf_cdfQuantile (monotone_cndCDF hf.1) (continuous_cndCDF hf.1)
      (tendsto_cndCDF_atBot hnt) (tendsto_cndCDF_atTop hnt) h1mα
  have hfeq : f α = cndCDF f (t - 1) := by
    have hlt1 : cndCDF f (t - 1 + 1) < 1 := by
      rw [sub_add_cancel, hFt]
      exact h1mα.2
    have hrec := cndCDF_eq_apply_one_sub_of_lt_one hf (x := t - 1) hlt1
    rw [sub_add_cancel, hFt, sub_sub_cancel] at hrec
    exact hrec.symm
  refine ⟨?_, hfeq⟩
  set c := -derivWithin f (Iio α) α
  have hc0 : 0 ≤ c := neg_nonneg.mpr (leftDeriv_nonpos_of_tradeOff hf.1 hα)
  let ψ : ℝ → ℝ := (Ioi t).indicator fun _ => 1
  have hPψ : ∫ x, ψ x ∂(cndMeasure f) = α := by
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one,
      ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
      cdf_cndMeasure_eq hf hnt t, hFt]
    ring
  have hQψ : 1 - ∫ x, ψ x ∂((cndMeasure f).map (· + 1)) = f α := by
    have hpre : ((· + (1 : ℝ)) ⁻¹' Ioi t) = Ioi (t - 1) := by
      ext x
      simp only [mem_preimage, mem_Ioi]
      constructor <;> intro h <;> linarith
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one,
      map_measureReal_apply (by fun_prop) measurableSet_Ioi, hpre,
      ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
      cdf_cndMeasure_eq hf hnt (t - 1), sub_sub_cancel, hfeq]
  obtain ⟨hhi_lt, hlo_le⟩ := cndDensity_neymanPearson_bounds hf hnt hα hFt
  have hnp := tradeOff_eq_of_neymanPearson (ν := volume)
    (P := cndMeasure f) (Q := (cndMeasure f).map (· + 1)) (ψ := ψ)
    (measurable_cndDensity hf) ((measurable_cndDensity hf).comp (measurable_sub_const 1))
    (cndDensity_nonneg hf) (fun x => cndDensity_nonneg hf (x - 1))
    rfl (cndMeasure_map_add_eq_withDensity f 1) hc0
    (measurable_const.indicator measurableSet_Ioi)
    (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    (fun x => indicator_le_self' (fun _ _ => zero_le_one) x)
    (fun x hx => Set.indicator_of_mem (hhi_lt x hx) _)
    (fun x hx => Set.indicator_of_notMem (not_lt.mpr (hlo_le x hx)) _)
  rw [hPψ, hQψ] at hnp
  exact hnp

private theorem cndMeasure_shift_approxClose_right {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    (hnt : IsNontrivialTradeOff f) {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hclose1 : ∀ B : Set ℝ, MeasurableSet B →
      ((cndMeasure f).map (· + 1)).real B ≤
        Real.exp ε * (cndMeasure f).real B + (1 + tradeOffConj f (-Real.exp ε)))
    {B : Set ℝ} (hB : MeasurableSet B) :
    ((cndMeasure f).map (· + m)).real B ≤
      Real.exp ε * (cndMeasure f).real B + (1 + tradeOffConj f (-Real.exp ε)) := by
  have := isProbabilityMeasure_cndMeasure hf hnt
  let B₀ := B ∩ Iio (1 / 2 : ℝ)
  let B₁ := B ∩ Ici (1 / 2 : ℝ)
  have hB₀ : MeasurableSet B₀ := hB.inter measurableSet_Iio
  have hB₁ : MeasurableSet B₁ := hB.inter measurableSet_Ici
  have hBdisj : Disjoint B₀ B₁ :=
    Disjoint.mono inter_subset_right inter_subset_right (Iio_disjoint_Ici le_rfl)
  have hBunion : B = B₀ ∪ B₁ := by rw [← inter_union_distrib_left, Iio_union_Ici, inter_univ]
  have hB₀_le : ((cndMeasure f).map (· + m)).real B₀ ≤ Real.exp ε * (cndMeasure f).real B₀ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos ε).le measureReal_nonneg),
      ofReal_measureReal, ENNReal.ofReal_mul (Real.exp_pos ε).le, ofReal_measureReal,
      cndMeasure_map_add_eq_withDensity f m, cndMeasure,
      withDensity_apply _ hB₀, withDensity_apply _ hB₀,
      ← lintegral_const_mul _ (measurable_cndDensity hf).ennreal_ofReal]
    refine setLIntegral_mono' hB₀ fun x hx => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
    have hx2 : x < 1 / 2 := hx.2
    have hxm : x - m ∈ Iio (1 / 2 : ℝ) := by
      change x - m < 1 / 2
      linarith [hm.1]
    refine ENNReal.ofReal_le_ofReal
      ((monotoneOn_cndDensity hf hxm hx.2 (by linarith [hm.1])).trans
        (le_mul_of_one_le_left (cndDensity_nonneg hf x) (Real.one_le_exp hε)))
  have hB₁_le : ((cndMeasure f).map (· + m)).real B₁ ≤ ((cndMeasure f).map (· + 1)).real B₁ := by
    rw [← ENNReal.ofReal_le_ofReal_iff measureReal_nonneg, ofReal_measureReal, ofReal_measureReal,
      cndMeasure_map_add_eq_withDensity f m, cndMeasure_map_add_eq_withDensity f 1,
      withDensity_apply _ hB₁, withDensity_apply _ hB₁]
    have hne : ∀ᵐ x ∂volume, x ≠ (1 / 2 : ℝ) := by
      rw [ae_iff]
      have hset : {x : ℝ | ¬ x ≠ (1 / 2 : ℝ)} = {(1 / 2 : ℝ)} := by
        ext x
        simp
      rw [hset]
      exact measure_singleton (1 / 2 : ℝ)
    refine setLIntegral_mono_ae' hB₁ (hne.mono fun x hx hxB₁ => ?_)
    have hx_gt : (1 / 2 : ℝ) < x := lt_of_le_of_ne hxB₁.2 (Ne.symm hx)
    have hx1 : x - 1 ∈ Ioi (-1 / 2 : ℝ) := by
      change -1 / 2 < x - 1
      linarith
    have hxm : x - m ∈ Ioi (-1 / 2 : ℝ) := by
      change -1 / 2 < x - m
      linarith [hm.2]
    exact ENNReal.ofReal_le_ofReal (antitoneOn_cndDensity hf hx1 hxm (by linarith [hm.2]))
  rw [hBunion, measureReal_union hBdisj hB₁, measureReal_union hBdisj hB₁]
  linarith [hclose1 B₁ hB₁]

/-- For a zero-symmetric measure `μ`, a one-sided `(ε, δ)` event bound from `μ.map (· + m)` to `μ`
implies the reverse bound from `μ` to `μ.map (· + m)` by reflection `x ↦ m - x`. -/
theorem approxClose_shift_of_map_neg {μ : Measure ℝ}
    (hmap_neg : μ.map Neg.neg = μ) {m ε δ : ℝ}
    (hQle : ∀ B : Set ℝ, MeasurableSet B →
      (μ.map (· + m)).real B ≤ Real.exp ε * μ.real B + δ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    μ.real A ≤ Real.exp ε * (μ.map (· + m)).real A + δ := by
  let g : ℝ → ℝ := fun x => m - x
  have hg : Measurable g := measurable_const.sub measurable_id
  have hPmap : μ.map g = μ.map (· + m) := by
    have hcomp : g = (· + m) ∘ Neg.neg := by
      funext x
      dsimp [g]
      ring
    rw [hcomp, ← Measure.map_map (by fun_prop) measurable_neg, hmap_neg]
  have hQmap : (μ.map (· + m)).map g = μ := by
    rw [Measure.map_map hg (by fun_prop)]
    have hcomp : g ∘ (· + m) = Neg.neg := by
      funext x
      change m - (x + m) = -x
      ring
    rw [hcomp, hmap_neg]
  have hPA : μ.real A = (μ.map (· + m)).real (g ⁻¹' A) := by
    conv_lhs => rw [← hQmap]
    rw [map_measureReal_apply hg hA]
  have hQA : (μ.map (· + m)).real A = μ.real (g ⁻¹' A) := by
    conv_lhs => rw [← hPmap]
    rw [map_measureReal_apply hg hA]
  rw [hPA, hQA]
  exact hQle (g ⁻¹' A) (hg hA)

/-- Shift lower bound for `cndMeasure f`: for every `m ∈ [0, 1]` and `α ∈ [0, 1]`,
`f α ≤ T(cndMeasure f, (cndMeasure f).map (· + m)) α`
([AwanVadhan2023, Theorem 3.9, App. F, pp. 11–12]). -/
theorem tradeOff_cndMeasure_shift_ge {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    (hnt : IsNontrivialTradeOff f) {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    f α ≤ tradeOff (cndMeasure f) ((cndMeasure f).map (· + m)) α := by
  have := isProbabilityMeasure_cndMeasure hf hnt
  have hcdf_eq : (cdf (cndMeasure f) : ℝ → ℝ) = cndCDF f := funext (cdf_cndMeasure_eq hf hnt)
  have hcont : Continuous (cdf (cndMeasure f)) := hcdf_eq.symm ▸ continuous_cndCDF hf.1
  have hsymm : ∀ x : ℝ, cdf (cndMeasure f) x = 1 - cdf (cndMeasure f) (-x) := fun x => by
    rw [cdf_cndMeasure_eq hf hnt x, cdf_cndMeasure_eq hf hnt (-x)]
    exact cndCDF_symm f x
  have hIcc1 : ∀ β ∈ Icc (0 : ℝ) 1,
      f β ≤ tradeOff (cndMeasure f) ((cndMeasure f).map (· + 1)) β := by
    intro β hβ
    rcases hβ.2.eq_or_lt with rfl | hβ1
    · rw [hf.1.apply_one]
      exact tradeOff_nonneg _ _ 1
    rcases hβ.1.eq_or_lt with rfl | hβ0
    · have htend : Tendsto f (nhdsWithin 0 (Ioo 0 1)) (𝓝 (f 0)) :=
        (hf.1.2.1 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
      have hev : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Ioo 0 1),
          f γ ≤ tradeOff (cndMeasure f) ((cndMeasure f).map (· + 1)) 0 :=
        eventually_nhdsWithin_of_forall fun γ hγ =>
          (tradeOff_cndMeasure_one hf hnt hγ).1.symm.trans_le
            (tradeOff_antitoneOn _ _ le_rfl hγ.1.le hγ.1.le)
      have h0cl : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo zero_ne_one]
        exact ⟨le_rfl, zero_le_one⟩
      have : (nhdsWithin (0 : ℝ) (Ioo 0 1)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h0cl
      exact le_of_tendsto htend hev
    · exact (tradeOff_cndMeasure_one hf hnt ⟨hβ0, hβ1⟩).1.ge
  have hclose1 := (tradeOff_ge_iff_forall_approxClose (cndMeasure f)
    ((cndMeasure f).map (· + 1)) hf).mp hIcc1
  have hmap_neg : (cndMeasure f).map Neg.neg = cndMeasure f :=
    map_neg_eq_of_continuous_cdf_symm hcont hsymm
  refine ((tradeOff_ge_iff_forall_approxClose (cndMeasure f) ((cndMeasure f).map (· + m)) hf).mpr
    fun ε hε A hA => ?_) α hα
  have hQle : ∀ B : Set ℝ, MeasurableSet B →
      ((cndMeasure f).map (· + m)).real B ≤
        Real.exp ε * (cndMeasure f).real B + (1 + tradeOffConj f (-Real.exp ε)) :=
    fun B hB => cndMeasure_shift_approxClose_right hf hnt hm hε
      (fun S hS => (hclose1 ε hε S hS).2) hB
  exact ⟨approxClose_shift_of_map_neg hmap_neg hQle hA, hQle A hA⟩

/-- **Theorem 3.9** ([AwanVadhan2023, p. 9 & App. F, pp. 11–12]): for every symmetric nontrivial
trade-off function `f`, `cndMeasure f` is a canonical noise distribution for `f`. -/
theorem isCND_cndMeasure {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) (hnt : IsNontrivialTradeOff f) :
    IsCND (cndMeasure f) f := by
  have := isProbabilityMeasure_cndMeasure hf hnt
  have hcdf_eq : (cdf (cndMeasure f) : ℝ → ℝ) = cndCDF f := funext (cdf_cndMeasure_eq hf hnt)
  refine ⟨inferInstance, hcdf_eq.symm ▸ continuous_cndCDF hf.1,
    fun _ hm _ hα => tradeOff_cndMeasure_shift_ge hf hnt hm hα,
    fun _ hα => (tradeOff_cndMeasure_one hf hnt hα).1,
    fun α hα => ?_,
    fun x => by
      rw [cdf_cndMeasure_eq hf hnt x, cdf_cndMeasure_eq hf hnt (-x)]
      exact cndCDF_symm f x⟩
  rw [(tradeOff_cndMeasure_one hf hnt hα).1, (tradeOff_cndMeasure_one hf hnt hα).2, hcdf_eq]

/-- **Proposition F.6 (central branch)** ([AwanVadhan2023, App. F, p. 12]):
for `u ∈ [c, 1 - c] ∩ (0, 1)`, `F_f⁻¹ u = (u - 1 / 2) / (1 - 2 * c)`. -/
theorem cdfQuantile_cndCDF_of_mem_Icc {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    (hnt : IsNontrivialTradeOff f) {u : ℝ}
    (hu : u ∈ Icc (tradeOffFixedPoint f) (1 - tradeOffFixedPoint f)) (hu0 : 0 < u) (hu1 : u < 1) :
    cdfQuantile (cndCDF f) u = (u - 1 / 2) / (1 - 2 * tradeOffFixedPoint f) := by
  have hc := tradeOffFixedPoint_mem_Ico hnt
  have hpos : 0 < 1 - 2 * tradeOffFixedPoint f := by linarith [hc.2]
  set x := (u - 1 / 2) / (1 - 2 * tradeOffFixedPoint f) with hx_def
  have hx_mem : x ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    rw [hx_def]
    refine ⟨(le_div_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr ?_⟩
    · have : (-1 / 2 : ℝ) * (1 - 2 * tradeOffFixedPoint f) = tradeOffFixedPoint f - 1 / 2 := by ring
      linarith [hu.1]
    · have : (1 / 2 : ℝ) * (1 - 2 * tradeOffFixedPoint f) = 1 / 2 - tradeOffFixedPoint f := by ring
      linarith [hu.2]
  have hFx : cndCDF f x = u := by
    rw [cndCDF_of_mem_Icc f hx_mem, hx_def]
    have h1 : tradeOffFixedPoint f * (1 / 2 - (u - 1 / 2) / (1 - 2 * tradeOffFixedPoint f)) +
        (1 - tradeOffFixedPoint f) * ((u - 1 / 2) / (1 - 2 * tradeOffFixedPoint f) + 1 / 2) =
        (1 - 2 * tradeOffFixedPoint f) * ((u - 1 / 2) / (1 - 2 * tradeOffFixedPoint f)) +
          1 / 2 := by
      ring
    rw [h1, mul_div_cancel₀ _ hpos.ne']
    ring
  rw [← hFx]
  exact cdfQuantile_cdf_eq (monotone_cndCDF hf.1) (strictMonoOn_cndCDF_support hf hnt)
    (tendsto_cndCDF_atBot hnt) ⟨hFx.symm ▸ hu0, hFx.symm ▸ hu1⟩

/-- **Proposition F.6 (upper branch)** ([AwanVadhan2023, App. F, p. 12]):
for `1 - c < u < 1`, `F_f⁻¹ u = F_f⁻¹ (f (1 - u)) + 1`. -/
theorem cdfQuantile_cndCDF_of_one_sub_lt {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    (hnt : IsNontrivialTradeOff f) {u : ℝ}
    (hu : 1 - tradeOffFixedPoint f < u) (hu1 : u < 1) :
    cdfQuantile (cndCDF f) u = cdfQuantile (cndCDF f) (f (1 - u)) + 1 := by
  have hc := tradeOffFixedPoint_mem_Ico hnt
  have hu0 : 0 < u := by linarith [hc.2]
  set q := cdfQuantile (cndCDF f) u
  have hFq : cndCDF f q = u :=
    cdf_cdfQuantile (monotone_cndCDF hf.1) (continuous_cndCDF hf.1)
      (tendsto_cndCDF_atBot hnt) (tendsto_cndCDF_atTop hnt) ⟨hu0, hu1⟩
  have hq_gt : 1 / 2 < q := by
    by_contra hle
    have hF := monotone_cndCDF hf.1 (not_lt.mp hle)
    rw [hFq, cndCDF_of_mem_Icc f (by norm_num)] at hF
    linarith
  have hFsub : cndCDF f (q - 1) = f (1 - u) := by
    have hlt1 : cndCDF f (q - 1 + 1) < 1 := by
      rw [sub_add_cancel, hFq]
      exact hu1
    simpa only [sub_add_cancel, hFq] using cndCDF_eq_apply_one_sub_of_lt_one hf (x := q - 1) hlt1
  have hf_pos : 0 < f (1 - u) := by
    rw [← hFsub]
    have hhalf_lt : -1 / 2 < q - 1 := by linarith
    rcases hc.1.eq_or_lt with hc0 | hcpos
    · by_cases hq3 : q - 1 < 1 / 2
      · rw [cndCDF_of_mem_Icc f ⟨hhalf_lt.le, hq3.le⟩, ← hc0]
        linarith
      · have h12 : cndCDF f (1 / 2) = 1 := by
          rw [cndCDF_of_mem_Icc f (by norm_num), ← hc0]
          ring
        have hF1 : cndCDF f (q - 1) = 1 := by
          have hge := monotone_cndCDF hf.1 (not_lt.mp hq3)
          rw [h12] at hge
          exact le_antisymm (cndCDF_mem_Icc hf.1 _).2 hge
        linarith
    · have hge := monotone_cndCDF hf.1 hhalf_lt.le
      rw [cndCDF_of_mem_Icc f (by norm_num)] at hge
      linarith
  have hf_lt1 : f (1 - u) < 1 := by
    linarith [(hf.1.2.2.2 (1 - u) ⟨by linarith, by linarith⟩).2]
  have hinv := cdfQuantile_cdf_eq (monotone_cndCDF hf.1) (strictMonoOn_cndCDF_support hf hnt)
    (tendsto_cndCDF_atBot hnt) (x := q - 1) ⟨hFsub ▸ hf_pos, hFsub ▸ hf_lt1⟩
  rw [hFsub] at hinv
  linarith

/-- **Proposition F.6 (lower branch)** ([AwanVadhan2023, App. F, p. 12]):
for `0 < u < c`, `F_f⁻¹ u = F_f⁻¹ (1 - f u) - 1`. -/
theorem cdfQuantile_cndCDF_of_lt_fixedPoint {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    (hnt : IsNontrivialTradeOff f) {u : ℝ}
    (hu0 : 0 < u) (hu : u < tradeOffFixedPoint f) :
    cdfQuantile (cndCDF f) u = cdfQuantile (cndCDF f) (1 - f u) - 1 := by
  have hc := tradeOffFixedPoint_mem_Ico hnt
  have hsymm_q : ∀ v ∈ Ioo (0 : ℝ) 1,
      cdfQuantile (cndCDF f) (1 - v) = -cdfQuantile (cndCDF f) v := by
    intro v hv
    have h1mv : 1 - v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hFv : cndCDF f (cdfQuantile (cndCDF f) v) = v :=
      cdf_cdfQuantile (monotone_cndCDF hf.1) (continuous_cndCDF hf.1)
        (tendsto_cndCDF_atBot hnt) (tendsto_cndCDF_atTop hnt) hv
    have hFneg : cndCDF f (-cdfQuantile (cndCDF f) v) = 1 - v := by
      rw [cndCDF_symm f (-cdfQuantile (cndCDF f) v), neg_neg, hFv]
    rw [← hFneg]
    exact cdfQuantile_cdf_eq (monotone_cndCDF hf.1) (strictMonoOn_cndCDF_support hf hnt)
      (tendsto_cndCDF_atBot hnt) ⟨hFneg ▸ h1mv.1, hFneg ▸ h1mv.2⟩
  have hup := cdfQuantile_cndCDF_of_one_sub_lt hf hnt (u := 1 - u) (by linarith) (by linarith)
  rw [sub_sub_cancel] at hup
  have hfu_mem : f u ∈ Ioo (0 : ℝ) 1 := by
    have hge : tradeOffFixedPoint f ≤ f u :=
      (tradeOffFixedPoint_spec hf.1).2 ▸ hf.1.2.2.1
        ⟨hu0.le, hu.le.trans (hc.2.le.trans (by norm_num))⟩
        ⟨hc.1, hc.2.le.trans (by norm_num)⟩ hu.le
    exact ⟨(hu0.trans hu).trans_le hge,
      (hf.1.2.2.2 u ⟨hu0.le, hu.le.trans (hc.2.le.trans (by norm_num))⟩).2.trans_lt (by linarith)⟩
  have h1 := hsymm_q u ⟨hu0, hu.trans (hc.2.trans (by norm_num))⟩
  have h2 := hsymm_q (f u) hfu_mem
  linarith

private theorem cdfQuantile_cndCDF_preimage_Iic_inter_Ioo {f : ℝ → ℝ}
    (hf : IsSymmetricTradeOff f) (hnt : IsNontrivialTradeOff f) (x : ℝ) :
    cdfQuantile (cndCDF f) ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 ∩ Iic (cndCDF f x) := by
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo]
  exact ⟨fun ⟨hle, hu⟩ => ⟨hu, (cdfQuantile_le_iff (monotone_cndCDF hf.1)
      (fun _ => (continuous_cndCDF hf.1).continuousWithinAt)
      (tendsto_cndCDF_atBot hnt) (tendsto_cndCDF_atTop hnt) hu x).mp hle⟩,
    fun ⟨hu, hle⟩ => ⟨(cdfQuantile_le_iff (monotone_cndCDF hf.1)
      (fun _ => (continuous_cndCDF hf.1).continuousWithinAt)
      (tendsto_cndCDF_atBot hnt) (tendsto_cndCDF_atTop hnt) hu x).mpr hle, hu⟩⟩

private theorem measurableSet_preimage_Iic_inter_of_eq_zero {g : ℝ → ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hg : ∀ u ∈ S, g u = 0) (x : ℝ) :
    MeasurableSet (g ⁻¹' Iic x ∩ S) := by
  by_cases h0x : (0 : ℝ) ≤ x
  · convert hS using 1
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic, and_iff_right_iff_imp]
    exact fun hu => (hg u hu).symm ▸ h0x
  · convert MeasurableSet.empty using 1
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and]
    exact fun hle hu => h0x ((hg u hu) ▸ hle)

private theorem measurable_cdfQuantile_cndCDF {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    (hnt : IsNontrivialTradeOff f) : Measurable (cdfQuantile (cndCDF f)) := by
  refine measurable_of_Iic fun x => ?_
  have hsplit : cdfQuantile (cndCDF f) ⁻¹' Iic x =
      (cdfQuantile (cndCDF f) ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1) ∪
        (cdfQuantile (cndCDF f) ⁻¹' Iic x ∩ (Ioo (0 : ℝ) 1)ᶜ) :=
    (inter_union_compl _ _).symm
  have h1m : MeasurableSet (cdfQuantile (cndCDF f) ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1) := by
    rw [cdfQuantile_cndCDF_preimage_Iic_inter_Ioo hf hnt x]
    exact measurableSet_Ioo.inter measurableSet_Iic
  have hdecomp : (Ioo (0 : ℝ) 1)ᶜ = Iic (0 : ℝ) ∪ ({(1 : ℝ)} ∪ Ioi (1 : ℝ)) := by
    ext u
    simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt, mem_union, mem_Iic,
      mem_singleton_iff, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · rcases h.eq_or_lt with rfl | hgt
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hgt)
    · rintro (h | rfl | h)
      · exact Or.inl h
      · exact Or.inr le_rfl
      · exact Or.inr h.le
  have hzero_le : ∀ u ∈ Iic (0 : ℝ), cdfQuantile (cndCDF f) u = 0 := fun u hu => by
    have hall : {t : ℝ | u ≤ cndCDF f t} = univ := eq_univ_of_forall fun t =>
      hu.trans (cndCDF_mem_Icc hf.1 t).1
    simp [cdfQuantile, hall]
  have hzero_gt : ∀ u ∈ Ioi (1 : ℝ), cdfQuantile (cndCDF f) u = 0 := fun u hu => by
    have hemp : {t : ℝ | u ≤ cndCDF f t} = ∅ := eq_empty_of_forall_notMem fun t ht =>
      not_le_of_gt ((cndCDF_mem_Icc hf.1 t).2.trans_lt hu) ht
    simp [cdfQuantile, hemp]
  have h2m : MeasurableSet (cdfQuantile (cndCDF f) ⁻¹' Iic x ∩ (Ioo (0 : ℝ) 1)ᶜ) := by
    rw [hdecomp, inter_union_distrib_left, inter_union_distrib_left]
    exact (measurableSet_preimage_Iic_inter_of_eq_zero measurableSet_Iic hzero_le x).union
      (((subsingleton_singleton (a := (1 : ℝ))).anti inter_subset_right).measurableSet.union
        (measurableSet_preimage_Iic_inter_of_eq_zero measurableSet_Ioi hzero_gt x))
  rw [hsplit]
  exact h1m.union h2m

/-- **Proposition F.6 (inverse-transform sampling)** ([AwanVadhan2023, App. F, p. 12]):
if `U ~ Unif(0, 1)` (i.e. `volume.restrict (Ioo 0 1)`), then
`cdfQuantile (cndCDF f) U ~ cndMeasure f`. -/
theorem map_cdfQuantile_cndCDF {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f)
    (hnt : IsNontrivialTradeOff f) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (cdfQuantile (cndCDF f)) = cndMeasure f := by
  have := isProbabilityMeasure_cndMeasure hf hnt
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩
  have hmeas := measurable_cdfQuantile_cndCDF hf hnt
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  rw [cdf_cndMeasure_eq hf hnt x, cdf_eq_real,
    map_measureReal_apply hmeas measurableSet_Iic, measureReal_def,
    Measure.restrict_apply (hmeas measurableSet_Iic),
    cdfQuantile_cndCDF_preimage_Iic_inter_Ioo hf hnt x]
  have hIoc : volume (Ioo (0 : ℝ) 1 ∩ Iic (cndCDF f x)) = ENNReal.ofReal (cndCDF f x) := by
    rcases (cndCDF_mem_Icc hf.1 x).2.eq_or_lt with h1 | hlt1
    · have heq : Ioo (0 : ℝ) 1 ∩ Iic (1 : ℝ) = Ioo 0 1 := by
        ext u
        simp only [mem_inter_iff, mem_Ioo, mem_Iic, and_iff_left_iff_imp]
        exact fun h => h.2.le
      rw [h1, heq, Real.volume_Ioo, sub_zero]
    · have heq : Ioo (0 : ℝ) 1 ∩ Iic (cndCDF f x) = Ioc 0 (cndCDF f x) := by
        ext u
        simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans_lt hlt1⟩, h2⟩⟩
      rw [heq, Real.volume_Ioc, sub_zero]
  rw [hIoc, ENNReal.toReal_ofReal (cndCDF_mem_Icc hf.1 x).1]

end Construction

end Cslib.Probability
