/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.ChiSquare
public import CslibFrontier.Probability.Divergence
public import CslibFrontier.Probability.FDivergence
public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.HockeyStick
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rényi moments and full-spectrum Rényi divergence

For nonnegative weight functions `p, q : X → ℝ≥0∞` and order `α : ℝ`, the *Rényi moment*
`renyiMoment α p q = ∑' x, p x * (p x / q x) ^ (α - 1)` is the power-ratio moment
`E_{x ~ p}[(p x / q x) ^ (α - 1)]`:
* for `1 < α`, any off-support atom (`p x ≠ 0`, `q x = 0`) contributes `p x * ⊤ = ⊤`, and
  `renyiMoment α p q = efDiv (fun t => t ^ α) ⊤ p q`;
* for `0 < α < 1`, off-support atoms contribute `p x * 0 = 0`, so `renyiMoment α p q` equals the
  Hellinger/Chernoff integral `∑' x, p x ^ α * q x ^ (1 - α)` and satisfies
  `efDiv (renyiSubOneGen α) (ofReal α) p q + renyiMoment α p q = 1`.

For discrete probability distributions `p, q : PMF X`, `PMF.renyiDiv α p q : ℝ≥0∞` defines the
Rényi divergence `D_α(p ‖ q)` in natural logarithms across the positive spectrum `0 < α`
[Renyi1961, §3, eq. (3.3), p. 554; vanErvenHarremoes2014, §II-A–C; Mironov2017, §III, Definition 3]:
* `α ∈ (0, 1)`: `log (renyiMoment α p q) / (α - 1)` (or `⊤` when `p` and `q` have disjoint
  supports), recovering `-2 * log (bhattacharyya p q)` at `α = 1 / 2`;
* `α = 1`: defined directly as `efDiv InformationTheory.klFun ⊤ p q` (which coincides with
  `InformationTheory.klDiv p.toMeasure q.toMeasure` on finite types);
* `α > 1`: `log (renyiMoment α p q) / (α - 1)` (or `⊤` when `renyiMoment α p q = ⊤`), recovering
  `log (1 + chiSquare p q)` at `α = 2`;
* `α = ∞`: `PMF.maxDiv p q`, defined directly by the countable-space closed-form formula
  `log (⨆ x, p x / q x)` (cf. [vanErvenHarremoes2014, §II-C, Theorem 6; Mironov2017, §III]).

Data processing under Markov kernels (`renyiDiv_bind_le`, `maxDiv_bind_le`,
[vanErvenHarremoes2014, §III-A, Theorem 9; Mironov2017, §III]) and order monotonicity
(`renyiDiv_mono`, `renyiDiv_le_maxDiv`, monotonicity half of [vanErvenHarremoes2014, §II-C,
Theorem 3], for `0 < α ≤ β` and `α = ∞`, without `α = 0` or the constancy characterization) hold
on arbitrary types `X` without `[Fintype X]` or `[MeasurableSpace X]`. The limit theorems
`lim_{α → 1} D_α = D_1` and `lim_{α ↑ ∞} D_α = D_∞` ([vanErvenHarremoes2014, §II-C, Theorems 5–6])
are not proved here.

## Main definitions

* `Cslib.Probability.renyiMoment`: power-ratio moment `∑' x, p x * (p x / q x) ^ (α - 1)` on
  `X → ℝ≥0∞`.
* `Cslib.Probability.PMF.renyiDiv`: extended `ℝ≥0∞`-valued Rényi divergence `D_α(p ‖ q)` across
  all `0 < α`.
* `Cslib.Probability.PMF.maxDiv`: extended `ℝ≥0∞`-valued max-divergence `D_∞(p ‖ q)`.

## Main results

* `Cslib.Probability.PMF.renyiMoment_eq_efDiv`,
  `Cslib.Probability.PMF.efDiv_renyiSubOneGen_add_renyiMoment`: `FDivergence` identifications for
  `1 < α` and `0 < α < 1`.
* `Cslib.Probability.PMF.renyiDiv_half`, `Cslib.Probability.PMF.renyiDiv_one_eq_klDiv`,
  `Cslib.Probability.PMF.renyiDiv_two`: canonical order identifications (`α = 1/2, 1, 2`).
* `Cslib.Probability.PMF.renyiDiv_mono`, `Cslib.Probability.PMF.renyiDiv_le_maxDiv`:
  monotonicity in the order `α` for `0 < α ≤ β` and `α = ∞` (monotonicity half of
  [vanErvenHarremoes2014, §II-C, Theorem 3]).
* `Cslib.Probability.PMF.renyiMoment_bind_le`, `Cslib.Probability.PMF.renyiDiv_bind_le`,
  `Cslib.Probability.PMF.renyiDiv_map_le`, `Cslib.Probability.PMF.maxDiv_bind_le`:
  data-processing / post-processing inequalities [vanErvenHarremoes2014, §III-A, Theorem 9;
  Mironov2017, §III].
* `Cslib.Probability.PMF.renyiDiv_bind_pair_le`: adaptive two-stage sequential composition
  [Mironov2017, §III, Proposition 1].
* `Cslib.Probability.PMF.hockeyStick_le_of_renyiDiv_le`: conversion from Rényi divergence to
  `hockeyStick` divergence [Mironov2017, §IV, Proposition 3].

## References

* [A. Rényi, *On measures of entropy and information*][Renyi1961]
* [T. van Erven and P. Harremoës, *Rényi Divergence and Kullback–Leibler
  Divergence*][vanErvenHarremoes2014]
* [I. Mironov, *Rényi differential privacy*][Mironov2017]
-/

public section

open scoped ENNReal

namespace Cslib.Probability

section Moment

variable {X Y : Type*}

/-- The order-`α` Rényi power-ratio moment `∑' x, p x * (p x / q x) ^ (α - 1)` of nonnegative
weight functions `p, q : X → ℝ≥0∞` (allowing sub-probability weights as well as `PMF`s). -/
@[expose] noncomputable def renyiMoment (α : ℝ) (p q : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x, p x * (p x / q x) ^ (α - 1)

/-- Markov's inequality from `renyiMoment` to truncated excess: for `1 ≤ α` and any mass functions
`p, q : X → ℝ≥0∞`,
`∑' x, (p x - exp ε' · q x) ≤ exp (-(α - 1) ε') · renyiMoment α p q`. -/
theorem tsum_tsub_le_renyiMoment {α : ℝ} (hα : 1 ≤ α) (ε' : ℝ) (p q : X → ℝ≥0∞) :
    ∑' x, (p x - ENNReal.ofReal (Real.exp ε') * q x) ≤
      ENNReal.ofReal (Real.exp (-((α - 1) * ε'))) * renyiMoment α p q :=
  tsum_tsub_le_mul_rpow_tsum (sub_nonneg.mpr hα) ε' p q

/-- Reindexing `renyiMoment` along an injective map `f : X → Y` when `p` vanishes outside
`Set.range f`. -/
theorem renyiMoment_comp_of_injective {f : X → Y} (hf : Function.Injective f) (α : ℝ)
    {p q : Y → ℝ≥0∞} (hp : ∀ y, y ∉ Set.range f → p y = 0) :
    renyiMoment α p q = renyiMoment α (p ∘ f) (q ∘ f) := by
  rw [renyiMoment, renyiMoment, ← hf.tsum_eq fun y hy => by_contra fun hnot =>
    hy (by simp [hp y hnot])]
  rfl

/-- Conditional product factorization of `renyiMoment` on `X × Y`: for `1 ≤ α` and finite
denominator weights `q₁`, `q₂`, the Rényi moment of `(x, y) ↦ p₁ x * p₂ x y` against
`(x, y) ↦ q₁ x * q₂ x y` factors through the conditional moments `renyiMoment α (p₂ x) (q₂ x)`. -/
theorem renyiMoment_mul_prod {α : ℝ} (hα : 1 ≤ α) {p₁ q₁ : X → ℝ≥0∞} {p₂ q₂ : X → Y → ℝ≥0∞}
    (hq₁ : ∀ x, q₁ x ≠ ⊤) (hq₂ : ∀ x y, q₂ x y ≠ ⊤) :
    renyiMoment α (fun z : X × Y => p₁ z.1 * p₂ z.1 z.2)
        (fun z : X × Y => q₁ z.1 * q₂ z.1 z.2) =
      ∑' x, p₁ x * (p₁ x / q₁ x) ^ (α - 1) * renyiMoment α (p₂ x) (q₂ x) := by
  rw [renyiMoment]
  refine (tsum_prod (f := fun x y =>
    p₁ x * p₂ x y * ((p₁ x * p₂ x y) / (q₁ x * q₂ x y)) ^ (α - 1))).trans ?_
  refine tsum_congr fun x => ?_
  rw [renyiMoment, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [ENNReal.mul_div_mul_comm (Or.inr (hq₂ x y)) (Or.inl (hq₁ x)),
    ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hα)]
  ring

end Moment

namespace PMF

variable {X Y : Type*}

/-! ### `FDivergence` identifications for `renyiMoment` -/

private lemma mul_div_rpow_sub_one {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (a / b) ^ (α - 1) = b * (a / b) ^ α := by
  rw [Real.rpow_sub_one (div_pos ha hb).ne']
  field_simp [hb.ne']

/-- For `1 < α`, `renyiMoment α p q` is the Csiszár `f`-divergence for `t ↦ t ^ α` with recession
slope `⊤`. -/
theorem renyiMoment_eq_efDiv {α : ℝ} (hα : 1 < α) (p q : PMF X) :
    renyiMoment α p q = efDiv (fun t => t ^ α) ⊤ p q := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have ht : 0 < α - 1 := sub_pos.mpr hα
  rw [renyiMoment, efDiv_eq_tsum]
  refine tsum_congr fun x => ?_
  rcases eq_or_ne (q x) 0 with hqx | hqx
  · rcases eq_or_ne (p x) 0 with hpx | hpx
    · simp [hqx, hpx]
    · rw [hqx, ENNReal.div_zero hpx, ENNReal.top_rpow_of_pos ht, ENNReal.mul_top hpx,
        efDivTerm_zero_right, ENNReal.top_mul hpx]
  · rw [efDivTerm_of_ne_zero _ _ hqx]
    rcases eq_or_ne (p x) 0 with hpx | hpx
    · simp [hpx, Real.zero_rpow hα0.ne']
    · have halg := mul_div_rpow_sub_one (α := α)
        (ENNReal.toReal_pos hpx (p.apply_ne_top x)) (ENNReal.toReal_pos hqx (q.apply_ne_top x))
      have hp_top := p.apply_ne_top x
      have hq_top := q.apply_ne_top x
      have hrpow_top : (p x / q x) ^ (α - 1) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg ht.le (ENNReal.div_ne_top hp_top hqx)
      ennreal_to_real using halg

/-- For `0 < α < 1`, the sub-unit Rényi `f`-divergence and `renyiMoment α p q` sum to `1`. -/
theorem efDiv_renyiSubOneGen_add_renyiMoment {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (p q : PMF X) :
    efDiv (renyiSubOneGen α) (ENNReal.ofReal α) p q + renyiMoment α p q = 1 := by
  have ht_neg : α - 1 < 0 := sub_neg.mpr hα1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hpt (x : X) :
      efDivTerm (renyiSubOneGen α) (ENNReal.ofReal α) (p x) (q x) +
          p x * (p x / q x) ^ (α - 1) =
        ENNReal.ofReal α * p x + ENNReal.ofReal (1 - α) * q x := by
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · rcases eq_or_ne (p x) 0 with hpx | hpx
      · simp [hqx, hpx]
      · rw [hqx, efDivTerm_zero_right, ENNReal.div_zero hpx, ENNReal.top_rpow_of_neg ht_neg,
          mul_zero, add_zero, mul_zero, add_zero]
    · rw [efDivTerm_of_ne_zero _ _ hqx]
      rcases eq_or_ne (p x) 0 with hpx | hpx
      · simp [hpx, renyiSubOneGen, Real.zero_rpow hα0.ne', mul_comm]
      · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
        have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
        have halg : (q x).toReal * renyiSubOneGen α ((p x).toReal / (q x).toReal) +
            (p x).toReal * ((p x).toReal / (q x).toReal) ^ (α - 1) =
            α * (p x).toReal + (1 - α) * (q x).toReal := by
          rw [mul_div_rpow_sub_one hp_pos hq_pos, renyiSubOneGen]
          field_simp [hq_pos.ne']
          ring
        have hgen_nn : 0 ≤ renyiSubOneGen α ((p x).toReal / (q x).toReal) :=
          renyiSubOneGen_nonneg hα0.le hα1.le (div_nonneg hp_pos.le hq_pos.le)
        have hdiv_ne0 : p x / q x ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hpx, q.apply_ne_top x⟩
        have hrpow_top : (p x / q x) ^ (α - 1) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg' (pos_iff_ne_zero.mpr hdiv_ne0)
            (ENNReal.div_ne_top (p.apply_ne_top x) hqx)
        have hp_top := p.apply_ne_top x
        have hq_top := q.apply_ne_top x
        ennreal_to_real using halg
  calc efDiv (renyiSubOneGen α) (ENNReal.ofReal α) p q + renyiMoment α p q
      = ∑' x, (efDivTerm (renyiSubOneGen α) (ENNReal.ofReal α) (p x) (q x) +
          p x * (p x / q x) ^ (α - 1)) := by rw [efDiv_eq_tsum, renyiMoment, tsum_add]
    _ = ∑' x, (ENNReal.ofReal α * p x + ENNReal.ofReal (1 - α) * q x) := tsum_congr hpt
    _ = ENNReal.ofReal α * 1 + ENNReal.ofReal (1 - α) * 1 := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, p.tsum_coe, q.tsum_coe]
    _ = 1 := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add hα0.le h1α.le, add_sub_cancel,
          ENNReal.ofReal_one]

/-- **Nonnegativity of Rényi divergence** (moment form) [Mironov2017, Appendix A]: for `1 < α`
and any `p, q : PMF X`, `1 ≤ renyiMoment α p q`. -/
theorem one_le_renyiMoment {α : ℝ} (hα : 1 < α) (p q : PMF X) :
    1 ≤ renyiMoment α p q := by
  rw [renyiMoment_eq_efDiv hα]
  simpa only [Real.one_rpow, ENNReal.ofReal_one] using
    efDiv_ge_ofReal_one (isFDivGen_rpow hα.le) p q

/-- For `0 < α < 1`, the Rényi moment is at most `1`. -/
theorem renyiMoment_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (p q : PMF X) :
    renyiMoment α p q ≤ 1 := by
  have h := efDiv_renyiSubOneGen_add_renyiMoment hα0 hα1 p q
  exact le_add_left le_rfl |>.trans_eq h

/-- For `0 < α < 1`, the Rényi moment is finite. -/
private theorem renyiMoment_ne_top_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (p q : PMF X) :
    renyiMoment α p q ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (renyiMoment_le_one hα0 hα1 p q)

/-- For `α < 1`, `renyiMoment α p q` vanishes if and only if `p` and `q` have disjoint
supports. -/
private theorem renyiMoment_eq_zero_iff_of_lt_one {α : ℝ} (hα1 : α < 1) (p q : PMF X) :
    renyiMoment α p q = 0 ↔ Disjoint p.support q.support := by
  have ht_neg : α - 1 < 0 := sub_neg.mpr hα1
  rw [renyiMoment, tsum_eq_zero_iff, Set.disjoint_left]
  refine ⟨fun h x hpx hqx => ?_, fun h x => ?_⟩
  · have hpx' : p x ≠ 0 := (_root_.PMF.mem_support_iff p x).mp hpx
    have hqx' : q x ≠ 0 := (_root_.PMF.mem_support_iff q x).mp hqx
    have hdiv_ne0 : p x / q x ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hpx', q.apply_ne_top x⟩
    have hdiv_top : p x / q x ≠ ⊤ := ENNReal.div_ne_top (p.apply_ne_top x) hqx'
    have hrpow_ne0 : (p x / q x) ^ (α - 1) ≠ 0 := by
      intro h0
      rcases (ENNReal.rpow_eq_zero_iff).mp h0 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hdiv_ne0 h1
      · exact hdiv_top h1
    exact mul_ne_zero hpx' hrpow_ne0 (h x)
  · by_cases hpx : x ∈ p.support
    · have hqx : q x = 0 := (_root_.PMF.apply_eq_zero_iff q x).mpr (h hpx)
      rw [hqx, ENNReal.div_zero ((_root_.PMF.mem_support_iff p x).mp hpx),
        ENNReal.top_rpow_of_neg ht_neg, mul_zero]
    · simp [(_root_.PMF.apply_eq_zero_iff p x).mpr hpx]

/-- **Data-processing inequality** for `renyiMoment` [Mironov2017, Section III]: for `1 ≤ α`,
applying a Markov kernel `K : X → PMF Y` cannot increase `renyiMoment α`. -/
theorem renyiMoment_bind_le {α : ℝ} (hα : 1 ≤ α) (p q : PMF X) (K : X → PMF Y) :
    renyiMoment α (p.bind K) (q.bind K) ≤ renyiMoment α p q := by
  rcases hα.eq_or_lt with rfl | hα_lt
  · simp only [renyiMoment, sub_self, ENNReal.rpow_zero, mul_one, (p.bind K).tsum_coe,
      p.tsum_coe, le_rfl]
  · rw [renyiMoment_eq_efDiv hα_lt, renyiMoment_eq_efDiv hα_lt]
    exact efDiv_bind_le (isFDivGen_rpow hα) p q K

/-- **Data-processing inequality** for sub-unit `renyiMoment`: for `0 < α < 1`, applying a Markov
kernel `K : X → PMF Y` cannot decrease `renyiMoment α`. -/
theorem renyiMoment_le_renyiMoment_bind {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (p q : PMF X) (K : X → PMF Y) :
    renyiMoment α p q ≤ renyiMoment α (p.bind K) (q.bind K) := by
  have h1 := efDiv_renyiSubOneGen_add_renyiMoment hα0 hα1 p q
  have h2 := efDiv_renyiSubOneGen_add_renyiMoment hα0 hα1 (p.bind K) (q.bind K)
  have hle := efDiv_bind_le (isFDivGen_renyiSubOneGen hα0.le hα1.le) p q K
  have hfin : efDiv (renyiSubOneGen α) (ENNReal.ofReal α) (p.bind K) (q.bind K) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_right le_rfl |>.trans_eq h2)
  have hadd : efDiv (renyiSubOneGen α) (ENNReal.ofReal α) (p.bind K) (q.bind K) +
        renyiMoment α p q ≤
      efDiv (renyiSubOneGen α) (ENNReal.ofReal α) (p.bind K) (q.bind K) +
        renyiMoment α (p.bind K) (q.bind K) := by
    rw [h2, ← h1]
    gcongr
  exact (ENNReal.add_le_add_iff_left hfin).mp hadd

/-- At order `α = 1 / 2`, `renyiMoment (1 / 2) p q` equals `ENNReal.ofReal (bhattacharyya p q)`. -/
theorem renyiMoment_half (p q : PMF X) :
    renyiMoment (1 / 2) p q = ENNReal.ofReal (bhattacharyya p q) := by
  rw [bhattacharyya_eq_tsum, ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.sqrt_nonneg _)
    (summable_sqrt_toReal_mul p q), renyiMoment]
  refine tsum_congr fun x => ?_
  have hneg : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
  rw [hneg]
  rcases eq_or_ne (p x) 0 with hpx | hpx
  · simp [hpx]
  rcases eq_or_ne (q x) 0 with hqx | hqx
  · rw [hqx, ENNReal.div_zero hpx, ENNReal.top_rpow_of_neg (by norm_num), mul_zero,
      ENNReal.toReal_zero, mul_zero, Real.sqrt_zero, ENNReal.ofReal_zero]
  · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
    have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
    have hdiv_ne0 : p x / q x ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hpx, q.apply_ne_top x⟩
    have hrpow_top : (p x / q x) ^ (-(1 / 2 : ℝ)) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg' (pos_iff_ne_zero.mpr hdiv_ne0)
        (ENNReal.div_ne_top (p.apply_ne_top x) hqx)
    have halg : (p x).toReal * ((p x).toReal / (q x).toReal) ^ (-(1 / 2 : ℝ)) =
        Real.sqrt ((p x).toReal * (q x).toReal) := by
      rw [Real.rpow_neg (div_nonneg hp_pos.le hq_pos.le), ← Real.sqrt_eq_rpow,
        Real.sqrt_div hp_pos.le, inv_div, Real.sqrt_mul hp_pos.le, ← mul_div_assoc,
        div_eq_iff (Real.sqrt_pos.mpr hp_pos).ne']
      rw [mul_assoc, mul_comm (Real.sqrt (q x).toReal), ← mul_assoc, Real.mul_self_sqrt hp_pos.le]
    have hp_top := p.apply_ne_top x
    have hq_top := q.apply_ne_top x
    ennreal_to_real using halg

/-- At order `α = 2`, `renyiMoment 2 p q` equals `1 + echiSquare p q`. -/
theorem renyiMoment_two (p q : PMF X) :
    renyiMoment 2 p q = 1 + echiSquare p q := by
  rw [one_add_echiSquare_eq_tsum, renyiMoment, show (2 : ℝ) - 1 = 1 by norm_num]
  exact tsum_congr fun _ => by simp only [ENNReal.rpow_one, div_eq_mul_inv, sq, mul_assoc]

/-! ### Full-spectrum Rényi divergence `renyiDiv` -/

/-- The Rényi divergence `D_α(p ‖ q)` of discrete distributions `p, q : PMF X` in natural
logarithms, valued in `ℝ≥0∞` [Renyi1961, §3, eq. (3.3), p. 554; vanErvenHarremoes2014;
Mironov2017, Definition 3]:
* at `α = 1`, this is the Kullback–Leibler `f`-divergence `efDiv InformationTheory.klFun ⊤ p q`;
* for `0 < α < 1`, it equals `log (renyiMoment α p q) / (α - 1)` when `renyiMoment α p q ≠ 0`
  and `⊤` when `p` and `q` have disjoint supports (`renyiMoment α p q = 0`);
* for `1 < α`, it equals `log (renyiMoment α p q) / (α - 1)` when `renyiMoment α p q ≠ ⊤` and
  `⊤` otherwise. -/
noncomputable def renyiDiv (α : ℝ) (p q : PMF X) : ℝ≥0∞ :=
  open Classical in
  if α = 1 then efDiv InformationTheory.klFun ⊤ p q
  else if renyiMoment α p q = ⊤ ∨ (α < 1 ∧ renyiMoment α p q = 0) then ⊤
  else ENNReal.ofReal (Real.log (renyiMoment α p q).toReal / (α - 1))

/-- At order `α = 1`, Rényi divergence is the KL `f`-divergence `efDiv klFun ⊤ p q`. -/
@[simp] theorem renyiDiv_one (p q : PMF X) :
    renyiDiv 1 p q = efDiv InformationTheory.klFun ⊤ p q := by
  classical
  simp [renyiDiv]

/-- On finite measurable spaces with measurable singletons, `renyiDiv 1` coincides with Mathlib's
`InformationTheory.klDiv`. -/
theorem renyiDiv_one_eq_klDiv [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : PMF X) :
    renyiDiv 1 p q = InformationTheory.klDiv p.toMeasure q.toMeasure := by
  rw [renyiDiv_one, klDiv_toMeasure_eq_efDiv]

/-- For `1 < α`, `renyiDiv α p q` is infinite if and only if `renyiMoment α p q` is infinite. -/
theorem renyiDiv_eq_top_iff {α : ℝ} (hα : 1 < α) (p q : PMF X) :
    renyiDiv α p q = ⊤ ↔ renyiMoment α p q = ⊤ := by
  classical
  simp [renyiDiv, hα.ne', not_lt.mpr hα.le]

/-- For `0 < α < 1`, `renyiDiv α p q` is infinite if and only if `p` and `q` have disjoint
supports. -/
theorem renyiDiv_eq_top_iff_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (p q : PMF X) :
    renyiDiv α p q = ⊤ ↔ Disjoint p.support q.support := by
  classical
  rw [← renyiMoment_eq_zero_iff_of_lt_one hα1 p q]
  simp [renyiDiv, hα1.ne, hα1, renyiMoment_ne_top_of_lt_one hα0 hα1 p q]

/-- Value of `renyiDiv α p q` for `1 < α` when `renyiMoment α p q ≠ ⊤`. -/
theorem renyiDiv_of_ne_top {α : ℝ} (hα : 1 < α) {p q : PMF X} (h : renyiMoment α p q ≠ ⊤) :
    renyiDiv α p q = ENNReal.ofReal (Real.log (renyiMoment α p q).toReal / (α - 1)) := by
  classical
  simp [renyiDiv, hα.ne', not_lt.mpr hα.le, h]

/-- Value of `renyiDiv α p q` for `0 < α < 1` when `renyiMoment α p q ≠ 0`. -/
theorem renyiDiv_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {p q : PMF X}
    (h : renyiMoment α p q ≠ 0) :
    renyiDiv α p q = ENNReal.ofReal (Real.log (renyiMoment α p q).toReal / (α - 1)) := by
  classical
  simp [renyiDiv, hα1.ne, renyiMoment_ne_top_of_lt_one hα0 hα1 p q, h]

/-- At order `α = 1 / 2`, Rényi divergence equals `-2 * log (bhattacharyya p q)` whenever the
supports overlap. -/
theorem renyiDiv_half {p q : PMF X} (h : bhattacharyya p q ≠ 0) :
    renyiDiv (1 / 2) p q = ENNReal.ofReal (-2 * Real.log (bhattacharyya p q)) := by
  have hmom_ne0 : renyiMoment (1 / 2) p q ≠ 0 := by
    rw [renyiMoment_half]
    exact (ENNReal.ofReal_pos.mpr ((bhattacharyya_nonneg p q).lt_of_ne' h)).ne'
  rw [renyiDiv_of_lt_one (by norm_num) (by norm_num) hmom_ne0, renyiMoment_half,
    ENNReal.toReal_ofReal (bhattacharyya_nonneg p q)]
  congr 1
  ring

/-- At order `α = 2`, Rényi divergence equals `log (1 + chiSquare p q)` whenever
`echiSquare p q ≠ ⊤`. -/
theorem renyiDiv_two {p q : PMF X} (h : echiSquare p q ≠ ⊤) :
    renyiDiv 2 p q = ENNReal.ofReal (Real.log (1 + chiSquare p q)) := by
  have hmom_top : renyiMoment 2 p q ≠ ⊤ := by
    rw [renyiMoment_two]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, h⟩
  rw [renyiDiv_of_ne_top one_lt_two hmom_top, renyiMoment_two,
    ENNReal.toReal_add ENNReal.one_ne_top h, ENNReal.toReal_one, chiSquare_eq_toReal,
    show (2 : ℝ) - 1 = 1 by norm_num, div_one]

/-- A distribution has zero Rényi divergence from itself at every order `α`. -/
@[simp] theorem renyiDiv_self (α : ℝ) (p : PMF X) : renyiDiv α p p = 0 := by
  by_cases h1 : α = 1
  · subst h1
    rw [renyiDiv_one, efDiv_self InformationTheory.klFun_one]
  · have hmom : renyiMoment α p p = 1 := by
      rw [renyiMoment, ← p.tsum_coe]
      refine tsum_congr fun x => ?_
      by_cases hx0 : p x = 0 <;> simp [hx0, ENNReal.div_self, p.apply_ne_top x]
    classical
    simp [renyiDiv, h1, hmom]

/-- Finite-bound characterization of Rényi divergence for `1 < α` and `0 ≤ ε`:
`renyiDiv α p q ≤ ofReal ε` holds iff `renyiMoment α p q ≤ ofReal (exp ((α - 1) * ε))`. -/
theorem renyiDiv_le_ofReal_iff {α ε : ℝ} (hα : 1 < α) (p q : PMF X) (hε : 0 ≤ ε) :
    renyiDiv α p q ≤ ENNReal.ofReal ε ↔
      renyiMoment α p q ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε)) := by
  have ht : 0 < α - 1 := sub_pos.mpr hα
  have h1 : 1 ≤ renyiMoment α p q := one_le_renyiMoment hα p q
  rcases eq_or_ne (renyiMoment α p q) ⊤ with htop | htop
  · have htopD : renyiDiv α p q = ⊤ := (renyiDiv_eq_top_iff hα p q).mpr htop
    simp [htop, htopD]
  · rw [renyiDiv_of_ne_top hα htop]
    have hM1 : 1 ≤ (renyiMoment α p q).toReal := by ennreal_to_real using h1
    have hM0 : 0 < (renyiMoment α p q).toReal := zero_lt_one.trans_le hM1
    rw [ENNReal.ofReal_le_ofReal_iff hε, div_le_iff₀ ht, mul_comm ε (α - 1),
      Real.log_le_iff_le_exp hM0, ← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
      ENNReal.ofReal_toReal htop]

/-- Finite-bound characterization of Rényi divergence for `0 < α < 1` and `0 ≤ ε`:
`renyiDiv α p q ≤ ofReal ε` holds iff `ofReal (exp (-(1 - α) * ε)) ≤ renyiMoment α p q`. -/
theorem renyiDiv_le_ofReal_iff_of_lt_one {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (p q : PMF X)
    (hε : 0 ≤ ε) :
    renyiDiv α p q ≤ ENNReal.ofReal ε ↔
      ENNReal.ofReal (Real.exp (-(1 - α) * ε)) ≤ renyiMoment α p q := by
  have hr : 0 < 1 - α := sub_pos.mpr hα1
  have htop : renyiMoment α p q ≠ ⊤ := renyiMoment_ne_top_of_lt_one hα0 hα1 p q
  rcases eq_or_ne (renyiMoment α p q) 0 with hzero | hzero
  · have htopD : renyiDiv α p q = ⊤ :=
      (renyiDiv_eq_top_iff_of_lt_one hα0 hα1 p q).mpr
        ((renyiMoment_eq_zero_iff_of_lt_one hα1 p q).mp hzero)
    rw [htopD, hzero]
    simp [Real.exp_pos]
  · rw [renyiDiv_of_lt_one hα0 hα1 hzero]
    have hMpos : 0 < (renyiMoment α p q).toReal := ENNReal.toReal_pos hzero htop
    have hdiv : Real.log (renyiMoment α p q).toReal / (α - 1) =
        -Real.log (renyiMoment α p q).toReal / (1 - α) := by
      rw [show α - 1 = -(1 - α) by ring, div_neg, neg_div]
    rw [hdiv, ENNReal.ofReal_le_ofReal_iff hε, div_le_iff₀ hr, neg_le,
      Real.le_log_iff_exp_le hMpos, ← ENNReal.ofReal_le_ofReal_iff hMpos.le,
      ENNReal.ofReal_toReal htop, show -(ε * (1 - α)) = -(1 - α) * ε by ring]

/-- **Data-processing inequality** for Rényi divergence across the positive spectrum `0 < α`
[vanErvenHarremoes2014, §III-A, Theorem 9; Mironov2017, §III]: applying a Markov kernel
`K : X → PMF Y` cannot increase `renyiDiv α`. -/
theorem renyiDiv_bind_le {α : ℝ} (hα : 0 < α) (p q : PMF X) (K : X → PMF Y) :
    renyiDiv α (p.bind K) (q.bind K) ≤ renyiDiv α p q := by
  rcases lt_trichotomy α 1 with hα1 | rfl | hα1
  · rcases eq_or_ne (renyiDiv α p q) ⊤ with hp | hp
    · simp [hp]
    rw [← ENNReal.ofReal_toReal hp,
      renyiDiv_le_ofReal_iff_of_lt_one hα hα1 _ _ ENNReal.toReal_nonneg]
    exact ((renyiDiv_le_ofReal_iff_of_lt_one hα hα1 p q ENNReal.toReal_nonneg).mp
      (ENNReal.ofReal_toReal hp).ge).trans (renyiMoment_le_renyiMoment_bind hα hα1 p q K)
  · rw [renyiDiv_one, renyiDiv_one]
    exact efDiv_bind_le isFDivGen_klFun p q K
  · rcases eq_or_ne (renyiDiv α p q) ⊤ with hp | hp
    · simp [hp]
    rw [← ENNReal.ofReal_toReal hp, renyiDiv_le_ofReal_iff hα1 _ _ ENNReal.toReal_nonneg]
    exact (renyiMoment_bind_le hα1.le p q K).trans
      ((renyiDiv_le_ofReal_iff hα1 p q ENNReal.toReal_nonneg).mp (ENNReal.ofReal_toReal hp).ge)

/-- Deterministic post-processing cannot increase Rényi divergence for any `0 < α`
[vanErvenHarremoes2014, §III-A, Theorem 9; Mironov2017, §III]. -/
theorem renyiDiv_map_le {α : ℝ} (hα : 0 < α) (p q : PMF X) (f : X → Y) :
    renyiDiv α (p.map f) (q.map f) ≤ renyiDiv α p q := by
  rw [← _root_.PMF.bind_pure_comp, ← _root_.PMF.bind_pure_comp]
  exact renyiDiv_bind_le hα p q _

/-! ### Monotonicity in order `α` -/

/-- Shared Jensen step for Rényi order monotonicity: if `1 < s`, `(γ - 1) * s = δ - 1`, and
off-support atoms vanish on both sides, then
`(renyiMoment γ p q).toReal ^ s ≤ renyiMoment δ p q`. -/
private theorem renyiMoment_rpow_le {γ δ s : ℝ} (hs1 : 1 < s) (hexp : (γ - 1) * s = δ - 1)
    (p q : PMF X) (hMγ_top : renyiMoment γ p q ≠ ⊤)
    (hzero : ∀ x, p x ≠ 0 → q x = 0 →
      p x * (p x / q x) ^ (γ - 1) = 0 ∧ p x * (p x / q x) ^ (δ - 1) = 0) :
    ENNReal.ofReal ((renyiMoment γ p q).toReal ^ s) ≤ renyiMoment δ p q := by
  set u : X → ℝ≥0∞ := fun x => p x * (p x / q x) ^ (γ - 1)
  have hj := efDivTerm_tsum_le (isFDivGen_rpow hs1.le) (u := u) (v := p) hMγ_top
    (p.tsum_coe.trans_ne ENNReal.one_ne_top)
  rw [p.tsum_coe, efDivTerm_of_ne_zero _ _ one_ne_zero, ENNReal.toReal_one, div_one, one_mul] at hj
  have hrhs_eq : ∑' x, efDivTerm (fun t => t ^ s) ⊤ (u x) (p x) = renyiMoment δ p q := by
    rw [renyiMoment]
    refine tsum_congr fun x => ?_
    rcases eq_or_ne (p x) 0 with hpx | hpx
    · simp [u, hpx]
    · rw [efDivTerm_of_ne_zero _ _ hpx]
      rcases eq_or_ne (q x) 0 with hqx | hqx
      · obtain ⟨hu0, hδ0⟩ := hzero x hpx hqx
        rw [show u x = 0 from hu0, hδ0, ENNReal.toReal_zero, zero_div,
          Real.zero_rpow (by linarith : s ≠ 0), ENNReal.ofReal_zero, mul_zero]
      · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
        have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
        have hdiv_ne0 : p x / q x ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hpx, q.apply_ne_top x⟩
        have hdiv_top : p x / q x ≠ ⊤ := ENNReal.div_ne_top (p.apply_ne_top x) hqx
        have hrγ_top : (p x / q x) ^ (γ - 1) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg' (pos_iff_ne_zero.mpr hdiv_ne0) hdiv_top
        have hrδ_top : (p x / q x) ^ (δ - 1) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg' (pos_iff_ne_zero.mpr hdiv_ne0) hdiv_top
        have hu_top : u x ≠ ⊤ := ENNReal.mul_ne_top (p.apply_ne_top x) hrγ_top
        have halg : (p x).toReal * ((u x).toReal / (p x).toReal) ^ s =
            (p x).toReal * ((p x).toReal / (q x).toReal) ^ (δ - 1) := by
          have hut : (u x).toReal = (p x).toReal * ((p x).toReal / (q x).toReal) ^ (γ - 1) := by
            dsimp only [u]
            rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_div]
          rw [hut, mul_div_cancel_left₀ _ hp_pos.ne',
            ← Real.rpow_mul (div_nonneg hp_pos.le hq_pos.le), hexp]
        have hp_top := p.apply_ne_top x
        have hq_top := q.apply_ne_top x
        ennreal_to_real using halg
  rw [hrhs_eq] at hj
  exact hj

/-- For `1 < α < β`, `renyiDiv α p q ≤ renyiDiv β p q`. -/
private theorem renyiDiv_mono_gt_one {α β : ℝ} (hα : 1 < α) (hαβ : α < β) (p q : PMF X) :
    renyiDiv α p q ≤ renyiDiv β p q := by
  have hβ : 1 < β := hα.trans hαβ
  rcases eq_or_ne (renyiDiv β p q) ⊤ with htop | htop
  · simp [htop]
  have hMβ_top : renyiMoment β p q ≠ ⊤ := (renyiDiv_eq_top_iff hβ p q).not.mp htop
  set s : ℝ := (β - 1) / (α - 1)
  have hs1 : 1 < s := (one_lt_div (sub_pos.mpr hα)).mpr (by linarith)
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hMα_top : renyiMoment α p q ≠ ⊤ := by
    have hle : renyiMoment α p q ≤ 1 + renyiMoment β p q := by
      rw [← p.tsum_coe, renyiMoment, renyiMoment, ← tsum_add]
      refine tsum_le_tsum fun x => ?_
      rcases le_or_gt (p x / q x) 1 with hr | hr
      · have : (p x / q x) ^ (α - 1) ≤ 1 := ENNReal.rpow_le_one hr hα1.le
        exact (mul_le_of_le_one_right' this).trans le_self_add
      · have : (p x / q x) ^ (α - 1) ≤ (p x / q x) ^ (β - 1) :=
          ENNReal.rpow_le_rpow_of_exponent_le hr.le (by linarith)
        exact (mul_le_mul_right this _).trans le_add_self
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hMβ_top⟩) hle
  have hj := renyiMoment_rpow_le hs1 (mul_div_cancel₀ _ hα1.ne') p q hMα_top fun x hpx hqx => by
    exfalso
    have hinf : p x * (p x / q x) ^ (β - 1) = ⊤ := by
      rw [hqx, ENNReal.div_zero hpx, ENNReal.top_rpow_of_pos hβ1, ENNReal.mul_top hpx]
    exact hMβ_top (top_unique (hinf ▸ le_tsum (fun y => p y * (p y / q y) ^ (β - 1)) x))
  have hMα_ge1 : 1 ≤ (renyiMoment α p q).toReal := by
    ennreal_to_real using one_le_renyiMoment hα p q
  have hMβ_ge1 : 1 ≤ (renyiMoment β p q).toReal := by
    ennreal_to_real using one_le_renyiMoment hβ p q
  have hpow : (renyiMoment α p q).toReal ^ s ≤ (renyiMoment β p q).toReal := by
    have : ENNReal.ofReal ((renyiMoment α p q).toReal ^ s) ≤
        ENNReal.ofReal (renyiMoment β p q).toReal := by
      simpa only [ENNReal.ofReal_toReal hMβ_top] using hj
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp this
  rw [renyiDiv_of_ne_top hα hMα_top, renyiDiv_of_ne_top hβ hMβ_top]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) s) hpow
  rw [Real.log_rpow (by linarith)] at hlog
  rw [div_le_div_iff₀ hα1 hβ1]
  have hs_mul : s * (α - 1) = β - 1 := div_mul_cancel₀ _ hα1.ne'
  rw [← hs_mul]
  have hmul := mul_le_mul_of_nonneg_right hlog hα1.le
  linarith

/-- For `0 < α < β < 1`, `renyiDiv α p q ≤ renyiDiv β p q`. -/
private theorem renyiDiv_mono_lt_one {α β : ℝ} (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β < 1)
    (p q : PMF X) : renyiDiv α p q ≤ renyiDiv β p q := by
  have hα1 : α < 1 := hαβ.trans hβ1
  have hβ0 : 0 < β := hα0.trans hαβ
  rcases eq_or_ne (renyiDiv β p q) ⊤ with htop | htop
  · simp [htop]
  have hMβ_ne0 : renyiMoment β p q ≠ 0 := by
    intro h0
    exact htop ((renyiDiv_eq_top_iff_of_lt_one hβ0 hβ1 p q).mpr
      ((renyiMoment_eq_zero_iff_of_lt_one hβ1 p q).mp h0))
  have hMβ_top : renyiMoment β p q ≠ ⊤ := renyiMoment_ne_top_of_lt_one hβ0 hβ1 p q
  have hMα_top : renyiMoment α p q ≠ ⊤ := renyiMoment_ne_top_of_lt_one hα0 hα1 p q
  set s : ℝ := (1 - α) / (1 - β)
  have hs1 : 1 < s := (one_lt_div (sub_pos.mpr hβ1)).mpr (by linarith)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hexp : (β - 1) * s = α - 1 := by
    dsimp only [s]
    field_simp [h1β.ne']
    ring
  have hj := renyiMoment_rpow_le hs1 hexp p q hMβ_top fun x hpx hqx => by
    simp [hqx, ENNReal.div_zero hpx, ENNReal.top_rpow_of_neg (sub_neg.mpr hβ1),
      ENNReal.top_rpow_of_neg (sub_neg.mpr hα1)]
  have hMβ_pos : 0 < (renyiMoment β p q).toReal := ENNReal.toReal_pos hMβ_ne0 hMβ_top
  have hpow_pos : 0 < (renyiMoment β p q).toReal ^ s := Real.rpow_pos_of_pos hMβ_pos s
  have hMα_ne0 : renyiMoment α p q ≠ 0 := by
    intro h0
    rw [h0, nonpos_iff_eq_zero] at hj
    exact (ENNReal.ofReal_pos.mpr hpow_pos).ne' hj
  have hMα_pos : 0 < (renyiMoment α p q).toReal := ENNReal.toReal_pos hMα_ne0 hMα_top
  have hpow : (renyiMoment β p q).toReal ^ s ≤ (renyiMoment α p q).toReal := by
    have : ENNReal.ofReal ((renyiMoment β p q).toReal ^ s) ≤
        ENNReal.ofReal (renyiMoment α p q).toReal := by
      simpa only [ENNReal.ofReal_toReal hMα_top] using hj
    exact (ENNReal.ofReal_le_ofReal_iff hMα_pos.le).mp this
  rw [renyiDiv_of_lt_one hα0 hα1 hMα_ne0, renyiDiv_of_lt_one hβ0 hβ1 hMβ_ne0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlog := Real.log_le_log hpow_pos hpow
  rw [Real.log_rpow hMβ_pos] at hlog
  have hdivα : Real.log (renyiMoment α p q).toReal / (α - 1) =
      -Real.log (renyiMoment α p q).toReal / (1 - α) := by
    rw [show α - 1 = -(1 - α) by ring, div_neg, neg_div]
  have hdivβ : Real.log (renyiMoment β p q).toReal / (β - 1) =
      -Real.log (renyiMoment β p q).toReal / (1 - β) := by
    rw [show β - 1 = -(1 - β) by ring, div_neg, neg_div]
  rw [hdivα, hdivβ, div_le_div_iff₀ h1α h1β]
  have hs_mul : s * (1 - β) = 1 - α := div_mul_cancel₀ _ h1β.ne'
  rw [← hs_mul]
  have hmul := mul_le_mul_of_nonneg_right hlog h1β.le
  linarith

private lemma efDivTerm_klFun_eq_ofReal {a b : ℝ≥0∞} (hb0 : b ≠ 0) (hb : b ≠ ⊤) :
    efDivTerm InformationTheory.klFun ⊤ a b =
        ENNReal.ofReal (a.toReal * Real.log (a.toReal / b.toReal) - a.toReal + b.toReal) ∧
      0 ≤ a.toReal * Real.log (a.toReal / b.toReal) - a.toReal + b.toReal := by
  have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb0 hb
  have hkl : b.toReal * InformationTheory.klFun (a.toReal / b.toReal) =
      a.toReal * Real.log (a.toReal / b.toReal) - a.toReal + b.toReal := by
    rw [InformationTheory.klFun_apply]
    field_simp [hb_pos.ne']
    ring
  refine ⟨?_, hkl ▸ mul_nonneg hb_pos.le
    (InformationTheory.klFun_nonneg (div_nonneg ENNReal.toReal_nonneg hb_pos.le))⟩
  rw [efDivTerm_of_ne_zero _ _ hb0]
  conv_lhs => arg 1; rw [← ENNReal.ofReal_toReal hb]
  rw [← ENNReal.ofReal_mul hb_pos.le, hkl]

private lemma efDivTerm_klFun_rpow_eq_ofReal {a b : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ⊤)
    (hb0 : b ≠ 0) (hb : b ≠ ⊤) (e : ℝ) :
    efDivTerm InformationTheory.klFun ⊤ a (a * (a / b) ^ e) =
        ENNReal.ofReal (-e * (a.toReal * Real.log (a.toReal / b.toReal)) - a.toReal +
          a.toReal * (a.toReal / b.toReal) ^ e) ∧
      0 ≤ -e * (a.toReal * Real.log (a.toReal / b.toReal)) - a.toReal +
        a.toReal * (a.toReal / b.toReal) ^ e := by
  have hdiv0 : a / b ≠ 0 := ENNReal.div_ne_zero.mpr ⟨ha0, hb⟩
  have hdiv_top : a / b ≠ ⊤ := ENNReal.div_ne_top ha hb0
  have hrp0 : (a / b) ^ e ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hdiv0) hdiv_top).ne'
  have hrp_top : (a / b) ^ e ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg' (pos_iff_ne_zero.mpr hdiv0) hdiv_top
  obtain ⟨hef, hnn⟩ := efDivTerm_klFun_eq_ofReal (a := a) (mul_ne_zero ha0 hrp0)
    (ENNReal.mul_ne_top ha hrp_top)
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 ha
  have hdiv_pos : 0 < a.toReal / b.toReal := div_pos ha_pos (ENNReal.toReal_pos hb0 hb)
  have hrew : a.toReal * Real.log (a.toReal / (a * (a / b) ^ e).toReal) - a.toReal +
        (a * (a / b) ^ e).toReal =
      -e * (a.toReal * Real.log (a.toReal / b.toReal)) - a.toReal +
        a.toReal * (a.toReal / b.toReal) ^ e := by
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_div,
      ← div_div, div_self ha_pos.ne', one_div, Real.log_inv, Real.log_rpow hdiv_pos]
    ring
  rw [hrew] at hef hnn
  exact ⟨hef, hnn⟩

private lemma efDivTerm_klFun_rpow_pointwise {α : ℝ} (hα : 0 < α) {a b : ℝ≥0∞}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hsupp : a ≠ 0 → b ≠ 0) :
    (1 < α →
      efDivTerm InformationTheory.klFun ⊤ a (a * (a / b) ^ (α - 1)) +
          ENNReal.ofReal (α - 1) * efDivTerm InformationTheory.klFun ⊤ a b + ENNReal.ofReal α * a =
        a * (a / b) ^ (α - 1) + ENNReal.ofReal (α - 1) * b) ∧
    (α < 1 →
      efDivTerm InformationTheory.klFun ⊤ a (a * (a / b) ^ (α - 1)) +
          ENNReal.ofReal α * a + ENNReal.ofReal (1 - α) * b =
        ENNReal.ofReal (1 - α) * efDivTerm InformationTheory.klFun ⊤ a b +
          a * (a / b) ^ (α - 1)) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rcases eq_or_ne b 0 with rfl | hb0
    · exact ⟨fun _ => by simp, fun _ => by simp⟩
    · exact ⟨fun _ => by simp [efDivTerm_of_ne_zero _ _ hb0, InformationTheory.klFun_zero],
        fun _ => by simp [efDivTerm_of_ne_zero _ _ hb0, InformationTheory.klFun_zero]⟩
  · have hb0 : b ≠ 0 := hsupp ha0
    obtain ⟨h1, h1_nn⟩ := efDivTerm_klFun_rpow_eq_ofReal ha0 ha hb0 hb (α - 1)
    obtain ⟨h2, h2_nn⟩ := efDivTerm_klFun_eq_ofReal (a := a) hb0 hb
    have hrpow_top : (a / b) ^ (α - 1) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg'
        (pos_iff_ne_zero.mpr (ENNReal.div_ne_zero.mpr ⟨ha0, hb⟩)) (ENNReal.div_ne_top ha hb0)
    refine ⟨fun h1α => ?_, fun hα1 => ?_⟩
    · have : 0 < α - 1 := sub_pos.mpr h1α
      rw [h1, h2]
      ennreal_to_real
      ring
    · have : 0 < 1 - α := sub_pos.mpr hα1
      rw [h1, h2]
      ennreal_to_real
      ring

private theorem efDivTerm_klFun_one_renyiMoment_le (α : ℝ) (p q : PMF X)
    (hM_top : renyiMoment α p q ≠ ⊤) :
    efDivTerm InformationTheory.klFun ⊤ 1 (renyiMoment α p q) ≤
      ∑' x, efDivTerm InformationTheory.klFun ⊤ (p x) (p x * (p x / q x) ^ (α - 1)) := by
  have h := efDivTerm_tsum_le isFDivGen_klFun (u := p)
    (v := fun x => p x * (p x / q x) ^ (α - 1))
    (p.tsum_coe.trans_ne ENNReal.one_ne_top) hM_top
  simpa only [p.tsum_coe, renyiMoment] using h

/-- For `1 < β`, KL divergence (`renyiDiv 1`) is at most `renyiDiv β`, via
`efDivTerm_tsum_le isFDivGen_klFun`. -/
private theorem renyiDiv_one_le_of_gt_one {β : ℝ} (hβ : 1 < β) (p q : PMF X) :
    renyiDiv 1 p q ≤ renyiDiv β p q := by
  rcases eq_or_ne (renyiDiv β p q) ⊤ with htop | htop
  · simp [htop]
  have hM_top : renyiMoment β p q ≠ ⊤ := (renyiDiv_eq_top_iff hβ p q).not.mp htop
  have hr : 0 < β - 1 := sub_pos.mpr hβ
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hM1 : 1 ≤ renyiMoment β p q := one_le_renyiMoment hβ p q
  have hM0 : renyiMoment β p q ≠ 0 := (zero_lt_one.trans_le hM1).ne'
  have hsupp : ∀ x, p x ≠ 0 → q x ≠ 0 := fun x hpx hqx => by
    have hinf : p x * (p x / q x) ^ (β - 1) = ⊤ := by
      rw [hqx, ENNReal.div_zero hpx, ENNReal.top_rpow_of_pos hr, ENNReal.mul_top hpx]
    exact hM_top (top_unique (hinf ▸ le_tsum (fun y => p y * (p y / q y) ^ (β - 1)) x))
  have hsum : efDivTerm InformationTheory.klFun ⊤ 1 (renyiMoment β p q) +
        ENNReal.ofReal (β - 1) * efDiv InformationTheory.klFun ⊤ p q + ENNReal.ofReal β ≤
      renyiMoment β p q + ENNReal.ofReal (β - 1) := by
    calc efDivTerm InformationTheory.klFun ⊤ 1 (renyiMoment β p q) +
            ENNReal.ofReal (β - 1) * efDiv InformationTheory.klFun ⊤ p q + ENNReal.ofReal β
        ≤ (∑' x, efDivTerm InformationTheory.klFun ⊤ (p x) (p x * (p x / q x) ^ (β - 1))) +
            ENNReal.ofReal (β - 1) * efDiv InformationTheory.klFun ⊤ p q + ENNReal.ofReal β := by
          gcongr; exact efDivTerm_klFun_one_renyiMoment_le β p q hM_top
      _ = ∑' x, (efDivTerm InformationTheory.klFun ⊤ (p x) (p x * (p x / q x) ^ (β - 1)) +
            ENNReal.ofReal (β - 1) * efDivTerm InformationTheory.klFun ⊤ (p x) (q x) +
            ENNReal.ofReal β * p x) := by
          rw [efDiv_eq_tsum, tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
            p.tsum_coe, mul_one]
      _ = renyiMoment β p q + ENNReal.ofReal (β - 1) := by
          rw [tsum_congr fun x => (efDivTerm_klFun_rpow_pointwise hβ0 (p.apply_ne_top x)
            (q.apply_ne_top x) (hsupp x)).1 hβ, tsum_add, ENNReal.tsum_mul_left, q.tsum_coe,
            mul_one, renyiMoment]
  obtain ⟨hM_ef, hM_nn⟩ := efDivTerm_klFun_eq_ofReal (a := 1) hM0 hM_top
  have hlog_nn : 0 ≤ Real.log (renyiMoment β p q).toReal :=
    Real.log_nonneg (by ennreal_to_real using hM1)
  have hM_eq : renyiMoment β p q + ENNReal.ofReal (β - 1) =
      (efDivTerm InformationTheory.klFun ⊤ 1 (renyiMoment β p q) + ENNReal.ofReal β) +
        ENNReal.ofReal (Real.log (renyiMoment β p q).toReal) := by
    rw [hM_ef]
    simp only [ENNReal.toReal_one, one_mul, one_div, Real.log_inv] at hM_nn ⊢
    ennreal_to_real
    ring
  rw [hM_eq, add_right_comm] at hsum
  have hfin : efDivTerm InformationTheory.klFun ⊤ 1 (renyiMoment β p q) + ENNReal.ofReal β ≠ ⊤ := by
    rw [hM_ef]; exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have hmul := (ENNReal.add_le_add_iff_left hfin).mp hsum
  rw [renyiDiv_one, renyiDiv_of_ne_top hβ hM_top, ENNReal.ofReal_div_of_pos hr]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hr).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])

/-- For `0 < α < 1`, `renyiDiv α p q ≤ renyiDiv 1 p q` (KL divergence), via
`efDivTerm_tsum_le isFDivGen_klFun`. -/
private theorem renyiDiv_le_one_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (p q : PMF X) :
    renyiDiv α p q ≤ renyiDiv 1 p q := by
  rw [renyiDiv_one]
  rcases eq_or_ne (efDiv InformationTheory.klFun ⊤ p q) ⊤ with htop | htop
  · simp [htop]
  have hr : 0 < 1 - α := sub_pos.mpr hα1
  have hM_le1 : renyiMoment α p q ≤ 1 := renyiMoment_le_one hα0 hα1 p q
  have hM_top : renyiMoment α p q ≠ ⊤ := renyiMoment_ne_top_of_lt_one hα0 hα1 p q
  have hsupp : ∀ x, p x ≠ 0 → q x ≠ 0 := fun x hpx hqx => by
    have hle := le_tsum (fun y => efDivTerm InformationTheory.klFun ⊤ (p y) (q y)) x
    rw [hqx, efDivTerm_zero_right, ENNReal.top_mul hpx, ← efDiv_eq_tsum] at hle
    exact htop (top_unique hle)
  have hsum : efDivTerm InformationTheory.klFun ⊤ 1 (renyiMoment α p q) + 1 ≤
      ENNReal.ofReal (1 - α) * efDiv InformationTheory.klFun ⊤ p q + renyiMoment α p q := by
    calc efDivTerm InformationTheory.klFun ⊤ 1 (renyiMoment α p q) + 1
        ≤ (∑' x, efDivTerm InformationTheory.klFun ⊤ (p x) (p x * (p x / q x) ^ (α - 1))) +
            ENNReal.ofReal α + ENNReal.ofReal (1 - α) := by
          rw [add_assoc, ← ENNReal.ofReal_add hα0.le hr.le, add_sub_cancel, ENNReal.ofReal_one]
          gcongr; exact efDivTerm_klFun_one_renyiMoment_le α p q hM_top
      _ = ∑' x, (efDivTerm InformationTheory.klFun ⊤ (p x) (p x * (p x / q x) ^ (α - 1)) +
            ENNReal.ofReal α * p x + ENNReal.ofReal (1 - α) * q x) := by
          rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, p.tsum_coe,
            q.tsum_coe, mul_one, mul_one]
      _ = ENNReal.ofReal (1 - α) * efDiv InformationTheory.klFun ⊤ p q + renyiMoment α p q := by
          rw [tsum_congr fun x => (efDivTerm_klFun_rpow_pointwise hα0 (p.apply_ne_top x)
            (q.apply_ne_top x) (hsupp x)).2 hα1, tsum_add, ENNReal.tsum_mul_left, ← efDiv_eq_tsum,
            renyiMoment]
  have hM0 : renyiMoment α p q ≠ 0 := by
    intro h0
    rw [h0, efDivTerm_zero_right, mul_one, top_add, top_le_iff] at hsum
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop, ENNReal.zero_ne_top⟩ hsum
  obtain ⟨hM_ef, hM_nn⟩ := efDivTerm_klFun_eq_ofReal (a := 1) hM0 hM_top
  have hneglog_nn : 0 ≤ -Real.log (renyiMoment α p q).toReal :=
    neg_nonneg.mpr (Real.log_nonpos (ENNReal.toReal_pos hM0 hM_top).le
      (by ennreal_to_real using hM_le1))
  have hlhs_eq : efDivTerm InformationTheory.klFun ⊤ 1 (renyiMoment α p q) + 1 =
      ENNReal.ofReal (-Real.log (renyiMoment α p q).toReal) + renyiMoment α p q := by
    rw [hM_ef]
    simp only [ENNReal.toReal_one, one_mul, one_div, Real.log_inv] at hM_nn ⊢
    ennreal_to_real
    ring
  rw [hlhs_eq] at hsum
  have hmul := (ENNReal.add_le_add_iff_right hM_top).mp hsum
  rw [renyiDiv_of_lt_one hα0 hα1 hM0,
    show Real.log (renyiMoment α p q).toReal / (α - 1) =
      -Real.log (renyiMoment α p q).toReal / (1 - α) by
      rw [show α - 1 = -(1 - α) by ring, div_neg, neg_div],
    ENNReal.ofReal_div_of_pos hr]
  exact (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hr).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])

/-- **Monotonicity of Rényi divergence in the order `α`** (monotonicity half of
[vanErvenHarremoes2014, §II-C, Theorem 3]): for all `0 < α ≤ β` and arbitrary discrete
distributions `p, q : PMF X`, `renyiDiv α p q ≤ renyiDiv β p q`. Scope: discrete `PMF`s on
`0 < α ≤ β` (excluding `α = 0` and the constancy characterization of Theorem 3). -/
theorem renyiDiv_mono {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (p q : PMF X) :
    renyiDiv α p q ≤ renyiDiv β p q := by
  rcases hαβ.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases lt_trichotomy α 1 with hα1 | rfl | hα1
  · rcases lt_trichotomy β 1 with hβ1 | rfl | hβ1
    · exact renyiDiv_mono_lt_one hα hlt hβ1 p q
    · exact renyiDiv_le_one_of_lt_one hα hα1 p q
    · exact (renyiDiv_le_one_of_lt_one hα hα1 p q).trans (renyiDiv_one_le_of_gt_one hβ1 p q)
  · exact renyiDiv_one_le_of_gt_one hlt p q
  · exact renyiDiv_mono_gt_one hα1 hlt p q

/-! ### Max-divergence (`α = ∞` endpoint) -/

/-- The max-divergence (`α = ∞` Rényi divergence) of discrete distributions `p, q : PMF X`,
defined directly by the countable-space closed-form formula `log (⨆ x, p x / q x)` in `ℝ≥0∞`
(matching the countable-space closed form discussed after [vanErvenHarremoes2014, §II-C,
Theorem 6]; the limit theorem `lim_{α ↑ ∞} D_α = D_∞` of Theorem 6 is not proved here). -/
noncomputable def maxDiv (p q : PMF X) : ℝ≥0∞ :=
  open Classical in
  if (⨆ x, p x / q x) = ⊤ then ⊤
  else ENNReal.ofReal (Real.log (⨆ x, p x / q x).toReal)

/-- Max-divergence is infinite if and only if the likelihood-ratio supremum is infinite. -/
@[simp] theorem maxDiv_eq_top_iff (p q : PMF X) :
    maxDiv p q = ⊤ ↔ (⨆ x, p x / q x) = ⊤ := by
  classical
  simp [maxDiv]

private theorem one_le_iSup_div (p q : PMF X) : 1 ≤ ⨆ x, p x / q x := by
  by_contra hlt
  push Not at hlt
  set c : ℝ≥0∞ := ⨆ x, p x / q x
  have hle (x : X) : p x ≤ c * q x := by
    have hx : p x / q x ≤ c := le_iSup (fun y => p y / q y) x
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · rcases eq_or_ne (p x) 0 with hpx | hpx
      · simp [hpx]
      · rw [hqx, ENNReal.div_zero hpx] at hx
        exact (not_lt_of_ge (top_le_iff.mp hx ▸ le_top) hlt).elim
    · exact (ENNReal.div_le_iff_le_mul (Or.inl hqx) (Or.inl (q.apply_ne_top x))).mp hx
  have hsum : (1 : ℝ≥0∞) ≤ c := by
    calc (1 : ℝ≥0∞) = ∑' x, p x := p.tsum_coe.symm
      _ ≤ ∑' x, c * q x := tsum_le_tsum hle
      _ = c := by rw [ENNReal.tsum_mul_left, q.tsum_coe, mul_one]
  exact hlt.not_ge hsum

/-- A distribution has zero max-divergence from itself. -/
@[simp] theorem maxDiv_self (p : PMF X) : maxDiv p p = 0 := by
  have hsup : (⨆ x, p x / p x) = 1 := by
    refine le_antisymm (iSup_le fun x => ?_) (one_le_iSup_div p p)
    rcases eq_or_ne (p x) 0 with hx | hx
    · simp [hx]
    · rw [ENNReal.div_self hx (p.apply_ne_top x)]
  classical
  simp [maxDiv, hsup]

/-- Finite-bound characterization of max-divergence: for `0 ≤ ε`,
`maxDiv p q ≤ ofReal ε` iff `∀ x, p x ≤ ofReal (exp ε) * q x` (pure `(ε, 0)`-DP). -/
theorem maxDiv_le_ofReal_iff {ε : ℝ} (hε : 0 ≤ ε) (p q : PMF X) :
    maxDiv p q ≤ ENNReal.ofReal ε ↔ ∀ x, p x ≤ ENNReal.ofReal (Real.exp ε) * q x := by
  set M : ℝ≥0∞ := ⨆ x, p x / q x
  have hM1 : 1 ≤ M := one_le_iSup_div p q
  have hiff_sup : M ≤ ENNReal.ofReal (Real.exp ε) ↔
      ∀ x, p x ≤ ENNReal.ofReal (Real.exp ε) * q x := by
    rw [iSup_le_iff]
    refine forall_congr' fun x => ?_
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · rcases eq_or_ne (p x) 0 with hpx | hpx
      · simp [hpx]
      · simp [hqx, hpx, ENNReal.div_zero hpx]
    · exact ENNReal.div_le_iff_le_mul (Or.inl hqx) (Or.inl (q.apply_ne_top x))
  rw [← hiff_sup]
  classical
  dsimp only [maxDiv]
  split_ifs with htop
  · rw [show M = ⊤ from htop]
    simp
  · have hM1' : 1 ≤ M.toReal := by ennreal_to_real using hM1
    have hM0 : 0 < M.toReal := zero_lt_one.trans_le hM1'
    rw [ENNReal.ofReal_le_ofReal_iff hε, Real.log_le_iff_le_exp hM0,
      ← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, ENNReal.ofReal_toReal htop]

/-- Max-divergence vanishes if and only if the two distributions are equal. -/
theorem maxDiv_eq_zero_iff (p q : PMF X) : maxDiv p q = 0 ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ maxDiv_self p⟩
  have hle : ∀ x, p x ≤ q x := by
    have h0 := (maxDiv_le_ofReal_iff le_rfl p q).mp (by simp [h])
    simpa only [Real.exp_zero, ENNReal.ofReal_one, one_mul] using h0
  have htv : efDiv tvGen (1 / 2) p q = 0 := by
    rw [efDiv_tvGen_eq_tsum_tsub, tsum_eq_zero_iff]
    exact fun x => tsub_eq_zero_of_le (hle x)
  exact (efDiv_eq_zero_iff isFDivGen_tvGen.nonneg (by simp [tvGen])
    (fun t _ ht => by simpa [tvGen, sub_eq_zero] using ht) p q).mp htv

/-- **Data-processing inequality** for max-divergence under a Markov kernel
[vanErvenHarremoes2014, §III-A, Theorem 9]. -/
theorem maxDiv_bind_le (p q : PMF X) (K : X → PMF Y) :
    maxDiv (p.bind K) (q.bind K) ≤ maxDiv p q := by
  rcases eq_or_ne (maxDiv p q) ⊤ with htop | htop
  · simp [htop]
  rw [← ENNReal.ofReal_toReal htop, maxDiv_le_ofReal_iff ENNReal.toReal_nonneg]
  have hle := (maxDiv_le_ofReal_iff ENNReal.toReal_nonneg p q).mp (ENNReal.ofReal_toReal htop).ge
  intro y
  rw [_root_.PMF.bind_apply, _root_.PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  rw [← mul_assoc]
  exact mul_le_mul_left (hle x) (K x y)

/-- Deterministic post-processing cannot increase max-divergence. -/
theorem maxDiv_map_le (p q : PMF X) (f : X → Y) :
    maxDiv (p.map f) (q.map f) ≤ maxDiv p q := by
  rw [← _root_.PMF.bind_pure_comp, ← _root_.PMF.bind_pure_comp]
  exact maxDiv_bind_le p q _

private theorem renyiDiv_le_maxDiv_of_gt_one {α : ℝ} (hα1 : 1 < α) (p q : PMF X) :
    renyiDiv α p q ≤ maxDiv p q := by
  rcases eq_or_ne (maxDiv p q) ⊤ with htop | htop
  · simp [htop]
  rw [← ENNReal.ofReal_toReal htop, renyiDiv_le_ofReal_iff hα1 p q ENNReal.toReal_nonneg]
  have hle := (maxDiv_le_ofReal_iff ENNReal.toReal_nonneg p q).mp (ENNReal.ofReal_toReal htop).ge
  have ht : 0 ≤ α - 1 := (sub_pos.mpr hα1).le
  calc renyiMoment α p q
      = ∑' x, p x * (p x / q x) ^ (α - 1) := rfl
    _ ≤ ∑' x, p x * ENNReal.ofReal (Real.exp ((α - 1) * (maxDiv p q).toReal)) := by
        refine tsum_le_tsum fun x => ?_
        rcases eq_or_ne (p x) 0 with hpx | hpx
        · simp [hpx]
        have hqx : q x ≠ 0 := fun h0 => hpx (by simpa [h0] using hle x)
        have hdiv : p x / q x ≤ ENNReal.ofReal (Real.exp (maxDiv p q).toReal) :=
          (ENNReal.div_le_iff_le_mul (Or.inl hqx) (Or.inl (q.apply_ne_top x))).mpr (hle x)
        have hrpow : (p x / q x) ^ (α - 1) ≤
            ENNReal.ofReal (Real.exp ((α - 1) * (maxDiv p q).toReal)) := by
          calc (p x / q x) ^ (α - 1)
              ≤ (ENNReal.ofReal (Real.exp (maxDiv p q).toReal)) ^ (α - 1) :=
                ENNReal.rpow_le_rpow hdiv ht
            _ = ENNReal.ofReal (Real.exp ((α - 1) * (maxDiv p q).toReal)) := by
                rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ht, ← Real.exp_mul,
                  mul_comm]
        exact mul_le_mul_right hrpow _
    _ = ENNReal.ofReal (Real.exp ((α - 1) * (maxDiv p q).toReal)) := by
        rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

/-- Every finite-order Rényi divergence (`0 < α`) is bounded above by max-divergence `D_∞(p ‖ q)`
(monotonicity half of [vanErvenHarremoes2014, §II-C, Theorem 3] at the `α = ∞` endpoint; discrete
`PMF`s, excluding `α = 0` and the constancy characterization). -/
theorem renyiDiv_le_maxDiv {α : ℝ} (hα : 0 < α) (p q : PMF X) :
    renyiDiv α p q ≤ maxDiv p q := by
  rcases le_or_gt α 1 with hα1 | hα1
  · exact (renyiDiv_mono hα (hα1.trans one_lt_two.le) p q).trans
      (renyiDiv_le_maxDiv_of_gt_one one_lt_two p q)
  · exact renyiDiv_le_maxDiv_of_gt_one hα1 p q

/-! ### Adaptive composition and DP conversion -/

/-- **Adaptive sequential composition** for Rényi divergence [Mironov2017, Proposition 1]: if
`K x` and `L x` have Rényi divergence at most `B` for every `x ∈ p.support`, then the joint
distributions `(x, y)` have Rényi divergence at most `renyiDiv α p q + B`. -/
theorem renyiDiv_bind_pair_le {α : ℝ} (hα : 1 < α) (p q : PMF X) {K L : X → PMF Y}
    {B : ℝ≥0∞} (hKL : ∀ x ∈ p.support, renyiDiv α (K x) (L x) ≤ B) :
    renyiDiv α (p.bind fun x => (K x).bind fun y => _root_.PMF.pure (x, y))
      (q.bind fun x => (L x).bind fun y => _root_.PMF.pure (x, y)) ≤
      renyiDiv α p q + B := by
  rcases eq_or_ne (renyiDiv α p q) ⊤ with hp_top | hp_top
  · simp [hp_top]
  rcases eq_or_ne B ⊤ with hB_top | hB_top
  · simp [hB_top]
  set ε₁ : ℝ := (renyiDiv α p q).toReal
  set ε₂ : ℝ := B.toReal
  have hε₁_nn : 0 ≤ ε₁ := ENNReal.toReal_nonneg
  have hε₂_nn : 0 ≤ ε₂ := ENNReal.toReal_nonneg
  have hp_eq : renyiDiv α p q = ENNReal.ofReal ε₁ := (ENNReal.ofReal_toReal hp_top).symm
  have hB_eq : B = ENNReal.ofReal ε₂ := (ENNReal.ofReal_toReal hB_top).symm
  have hmom₁ : renyiMoment α p q ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε₁)) :=
    (renyiDiv_le_ofReal_iff hα p q hε₁_nn).mp (le_of_eq hp_eq)
  rw [hp_eq, hB_eq, ← ENNReal.ofReal_add hε₁_nn hε₂_nn,
    renyiDiv_le_ofReal_iff hα _ _ (add_nonneg hε₁_nn hε₂_nn)]
  have hPQ (r : PMF X) (M : X → PMF Y) :
      ((r.bind fun x => (M x).bind fun y => _root_.PMF.pure (x, y) : PMF (X × Y)) :
        X × Y → ℝ≥0∞) = fun z => r z.1 * M z.1 z.2 :=
    funext fun ⟨x, y⟩ => bind_pair_apply r M x y
  rw [hPQ p K, hPQ q L, renyiMoment_mul_prod (p₁ := p) (q₁ := q)
    (p₂ := fun x y => K x y) (q₂ := fun x y => L x y) hα.le
    q.apply_ne_top fun x => (L x).apply_ne_top]
  calc ∑' x, p x * (p x / q x) ^ (α - 1) * renyiMoment α (K x) (L x)
      ≤ ∑' x, p x * (p x / q x) ^ (α - 1) * ENNReal.ofReal (Real.exp ((α - 1) * ε₂)) := by
        simp_rw [mul_assoc]
        exact tsum_mul_mono_support p fun x hx => mul_le_mul_right
          ((renyiDiv_le_ofReal_iff hα (K x) (L x) hε₂_nn).mp (hB_eq ▸ hKL x hx)) _
    _ = renyiMoment α p q * ENNReal.ofReal (Real.exp ((α - 1) * ε₂)) := by
        rw [ENNReal.tsum_mul_right, renyiMoment]
    _ ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε₁)) *
          ENNReal.ofReal (Real.exp ((α - 1) * ε₂)) := mul_le_mul_left hmom₁ _
    _ = ENNReal.ofReal (Real.exp ((α - 1) * (ε₁ + ε₂))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]

/-- **Conversion from Rényi divergence to hockey-stick divergence** [Mironov2017, Proposition 3]:
if `1 < α`, `0 ≤ ε`, `0 < δ`, and `renyiDiv α p q ≤ ofReal ε`, then
`hockeyStick (exp (ε + log (1 / δ) / (α - 1))) p q ≤ ofReal δ`. -/
theorem hockeyStick_le_of_renyiDiv_le {α ε δ : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) (hδ : 0 < δ)
    {p q : PMF X} (h : renyiDiv α p q ≤ ENNReal.ofReal ε) :
    hockeyStick (ENNReal.ofReal (Real.exp (ε + Real.log (1 / δ) / (α - 1)))) p q ≤
      ENNReal.ofReal δ := by
  have ht : 0 < α - 1 := sub_pos.mpr hα
  have hmom : renyiMoment α p q ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε)) :=
    (renyiDiv_le_ofReal_iff hα p q hε).mp h
  calc hockeyStick (ENNReal.ofReal (Real.exp (ε + Real.log (1 / δ) / (α - 1)))) p q
      ≤ ENNReal.ofReal (Real.exp (-((α - 1) * (ε + Real.log (1 / δ) / (α - 1))))) *
          renyiMoment α p q :=
        hockeyStick_le_mul_rpow_tsum ht.le (ε + Real.log (1 / δ) / (α - 1)) p q
    _ ≤ ENNReal.ofReal (Real.exp (-((α - 1) * (ε + Real.log (1 / δ) / (α - 1))))) *
          ENNReal.ofReal (Real.exp ((α - 1) * ε)) := mul_le_mul_right hmom _
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        have hexp : -((α - 1) * (ε + Real.log (1 / δ) / (α - 1))) + (α - 1) * ε = Real.log δ := by
          rw [one_div, Real.log_inv, mul_add, mul_div_cancel₀ _ ht.ne']; ring
        rw [hexp, Real.exp_log hδ]

end PMF

end Cslib.Probability
