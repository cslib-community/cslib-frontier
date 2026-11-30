/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation
public import Mathlib.Analysis.Convex.Function
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Csiszár `f`-divergences for discrete probability distributions

For a nonnegative convex generator `f : ℝ → ℝ` on `[0, ∞)` with recession slope bounded by
`recTop : ℝ≥0∞` (representing `f'(∞) = lim_{t → ∞} f(t) / t`), the extended Csiszár
`f`-divergence of discrete distributions `p, q : PMF X` is
`efDiv f recTop p q = ∑' x, efDivTerm f recTop (p x) (q x)`, where the perspective term
`efDivTerm f recTop u v` evaluates to `v * ofReal (f (u.toReal / v.toReal))` when `v ≠ 0` and
`recTop * u` when `v = 0` [Csiszar1967; SasonVerdu2016].

Working in `ℝ≥0∞` with nonnegative generators avoids signed `tsum` convergence issues and yields
every core inequality — Gibbs' lower bound, joint convexity under mixtures, Markov-kernel data
processing, deterministic post-processing, injective invariance, binary event contraction, and
generator comparison — on arbitrary types `X` with no `[Fintype X]` or `[MeasurableSpace X]`
assumptions.

## Main definitions

* `Cslib.Probability.PMF.IsFDivGen`: admissibility predicate (convexity, nonnegativity on
  `[0, ∞)`, and recession slope bound `f (t + h) ≤ f t + recTop * h`).
* `Cslib.Probability.PMF.efDivTerm`: perspective function `(u, v) ↦ v · f(u / v)` extended by
  `recTop · u` at `v = 0`.
* `Cslib.Probability.PMF.efDiv`: extended `ℝ≥0∞`-valued Csiszár `f`-divergence on `PMF X`.
* Canonical generators: `tvGen`, `hockeyStickGen`, `chiSquareGen`, `hellingerSqGen`,
  `jensenShannonGen`, `renyiSubOneGen` (with `InformationTheory.klFun` for KL divergence).

## Main results

* `Cslib.Probability.PMF.efDivTerm_tsum_le`: countable joint subadditivity of the perspective
  function.
* `Cslib.Probability.PMF.efDiv_self`, `Cslib.Probability.PMF.efDiv_eq_zero_iff`,
  `Cslib.Probability.PMF.efDiv_eq_zero_iff_of_strictConvexOn`: vanishing and definiteness.
* `Cslib.Probability.PMF.efDiv_ge_ofReal_one`: Gibbs' lower bound
  `ofReal (f 1) ≤ efDiv f recTop p q`.
* `Cslib.Probability.PMF.efDiv_mono_gen`: generator comparison `f ≤ c · g ⇒ D_f ≤ c · D_g`.
* `Cslib.Probability.PMF.efDiv_bind_mixture_le`: joint convexity under mixtures.
* `Cslib.Probability.PMF.efDiv_bind_le`, `Cslib.Probability.PMF.efDiv_map_le`,
  `Cslib.Probability.PMF.efDiv_map_of_injective`, `Cslib.Probability.PMF.efDiv_indicator_le`:
  Markov-kernel data processing, post-processing, injective invariance, and binary event
  contraction.
* `Cslib.Probability.PMF.efDiv_tvGen_eq_tsum_tsub`,
  `Cslib.Probability.PMF.closeTo_iff_efDiv_tvGen_le`,
  `Cslib.Probability.PMF.efDiv_tvGen_eq_ofReal_dist`: identification of total variation / `CloseTo`
  as an `f`-divergence.

## References

* [I. Csiszár, *Information-Type Measures of Difference of Probability Distributions and Indirect
  Observations*][Csiszar1967]
* [I. Sason and S. Verdú, *$f$-Divergence Inequalities*][SasonVerdu2016]
-/

public section

open scoped ENNReal

namespace Cslib.Probability.PMF

variable {X Y ι : Type*}

/-! ### Generators and perspective function -/

/-- Admissibility conditions on a generator `(f, recTop)` for Csiszár `f`-divergences:
`f` is convex and nonnegative on `[0, ∞)` with recession slope bounded by `recTop`
(`f (t + h) ≤ f t + recTop * h` for all `t, h ≥ 0`). Note that `f 1 = 0` is not required here,
so that unnormalized convex generators such as hockey-stick at `c < 1` and Rényi power moments
`t ↦ t ^ α` (`1 ≤ α`) share the same subadditivity and data-processing engine. -/
structure IsFDivGen (f : ℝ → ℝ) (recTop : ℝ≥0∞) : Prop where
  convexOn : ConvexOn ℝ (Set.Ici 0) f
  nonneg : ∀ t, 0 ≤ t → 0 ≤ f t
  recTop_le : ∀ t h, 0 ≤ t → 0 ≤ h →
    ENNReal.ofReal (f (t + h)) ≤ ENNReal.ofReal (f t) + recTop * ENNReal.ofReal h

/-- Any nonnegative convex function on `[0, ∞)` is admissible with infinite recession slope `⊤`. -/
theorem IsFDivGen.of_recTop_eq_top {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) f)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ f t) : IsFDivGen f ⊤ where
  convexOn := hconv
  nonneg := hnn
  recTop_le := fun t h _ hh => by
    rcases hh.eq_or_lt with rfl | hpos
    · simp
    · rw [ENNReal.top_mul (ENNReal.ofReal_pos.mpr hpos).ne', add_top]
      exact le_top

/-- A nonnegative convex function on `[0, ∞)` with linear growth bound `f (t + h) ≤ f t + c * h`
(`0 ≤ c`) is admissible with recession slope `ENNReal.ofReal c`. -/
theorem IsFDivGen.of_sub_le {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hconv : ConvexOn ℝ (Set.Ici 0) f)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ f t) (hsub : ∀ t h, 0 ≤ t → 0 ≤ h → f (t + h) ≤ f t + c * h) :
    IsFDivGen f (ENNReal.ofReal c) where
  convexOn := hconv
  nonneg := hnn
  recTop_le := fun t h ht hh => by
    rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (hnn t ht) (mul_nonneg hc hh)]
    exact ENNReal.ofReal_le_ofReal (hsub t h ht hh)

/-- The perspective term `v * f (u / v)` extended by `recTop * u` when `v = 0`. -/
noncomputable def efDivTerm (f : ℝ → ℝ) (recTop : ℝ≥0∞) (u v : ℝ≥0∞) : ℝ≥0∞ :=
  open Classical in
  if v = 0 then recTop * u else v * ENNReal.ofReal (f (u.toReal / v.toReal))

@[simp]
theorem efDivTerm_zero_right (f : ℝ → ℝ) (recTop : ℝ≥0∞) (u : ℝ≥0∞) :
    efDivTerm f recTop u 0 = recTop * u := by
  classical
  simp [efDivTerm]

theorem efDivTerm_of_ne_zero (f : ℝ → ℝ) (recTop : ℝ≥0∞) {u v : ℝ≥0∞} (hv : v ≠ 0) :
    efDivTerm f recTop u v = v * ENNReal.ofReal (f (u.toReal / v.toReal)) := by
  classical
  simp [efDivTerm, hv]

/-- Positive homogeneity of the perspective term: `φ(u · c, v · c) = c · φ(u, v)` for finite `c`. -/
theorem efDivTerm_mul_right (f : ℝ → ℝ) (recTop : ℝ≥0∞) (u v : ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    efDivTerm f recTop (u * c) (v * c) = c * efDivTerm f recTop u v := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  rcases eq_or_ne v 0 with rfl | hv0
  · simp only [zero_mul, efDivTerm_zero_right]
    ring
  rw [efDivTerm_of_ne_zero f recTop (mul_ne_zero hv0 hc0), efDivTerm_of_ne_zero f recTop hv0,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    mul_div_mul_right _ _ (ENNReal.toReal_pos hc0 hc).ne']
  ring

/-- A convex function on `[0, ∞)` admits a supporting affine minorant at every interior point
`r > 0`. -/
private theorem exists_subgradient_Ici {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) f)
    {r : ℝ} (hr : 0 < r) :
    ∃ m : ℝ, ∀ t, 0 ≤ t → f r + m * (t - r) ≤ f t := by
  set S : Set ℝ := (fun x => (f r - f x) / (r - x)) '' Set.Ico 0 r
  have hS_ne : S.Nonempty := ⟨(f r - f 0) / (r - 0), 0, ⟨le_rfl, hr⟩, rfl⟩
  have hslope_le : ∀ x ∈ Set.Ico (0 : ℝ) r, ∀ z, r < z →
      (f r - f x) / (r - x) ≤ (f z - f r) / (z - r) := fun x hx z hz =>
    hconv.slope_mono_adjacent hx.1 (by linarith : (0 : ℝ) ≤ z) hx.2 hz
  have hS_bdd : BddAbove S := by
    refine ⟨(f (r + 1) - f r) / (r + 1 - r), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hslope_le x hx (r + 1) (by linarith)
  refine ⟨sSup S, fun t ht => ?_⟩
  rcases lt_trichotomy t r with hlt | rfl | hgt
  · have hm : (f r - f t) / (r - t) ≤ sSup S := le_csSup hS_bdd ⟨t, ⟨ht, hlt⟩, rfl⟩
    have hmul := (div_le_iff₀ (sub_pos.mpr hlt)).mp hm
    linarith
  · simp
  · have hm : sSup S ≤ (f t - f r) / (t - r) := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hslope_le x hx t hgt
    have hmul := (le_div_iff₀ (sub_pos.mpr hgt)).mp hm
    linarith

/-- **Countable joint subadditivity of the perspective function**: for any admissible generator
`(f, recTop)` and finite-sum nonnegative weight functions `u, v : X → ℝ≥0∞`,
`efDivTerm f recTop (∑' x, u x) (∑' x, v x) ≤ ∑' x, efDivTerm f recTop (u x) (v x)`. -/
theorem efDivTerm_tsum_le {f : ℝ → ℝ} {recTop : ℝ≥0∞} (hg : IsFDivGen f recTop)
    {u v : X → ℝ≥0∞} (hU : ∑' x, u x ≠ ⊤) (hV : ∑' x, v x ≠ ⊤) :
    efDivTerm f recTop (∑' x, u x) (∑' x, v x) ≤ ∑' x, efDivTerm f recTop (u x) (v x) := by
  set U : ℝ≥0∞ := ∑' x, u x
  set V : ℝ≥0∞ := ∑' x, v x
  rcases eq_or_ne V 0 with hV0 | hV0
  · have hv0 : ∀ x, v x = 0 := tsum_eq_zero_iff.mp hV0
    simp only [hV0, hv0, efDivTerm_zero_right, ENNReal.tsum_mul_left]
    exact le_rfl
  rcases eq_or_ne U 0 with hU0 | hU0
  · have hu0 : ∀ x, u x = 0 := tsum_eq_zero_iff.mp hU0
    rw [efDivTerm_of_ne_zero f recTop hV0, hU0, ENNReal.toReal_zero, zero_div]
    refine le_of_eq ?_
    calc V * ENNReal.ofReal (f 0)
        = ∑' x, v x * ENNReal.ofReal (f 0) := ENNReal.tsum_mul_right.symm
      _ = ∑' x, efDivTerm f recTop (u x) (v x) := tsum_congr fun x => by
          rcases eq_or_ne (v x) 0 with hvx | hvx
          · simp [hu0 x, hvx]
          · simp [efDivTerm_of_ne_zero f recTop hvx, hu0 x]
  have hu_top (x : X) : u x ≠ ⊤ := ne_top_of_le_ne_top hU (le_tsum u x)
  have hv_top (x : X) : v x ≠ ⊤ := ne_top_of_le_ne_top hV (le_tsum v x)
  set r : ℝ := U.toReal / V.toReal
  have hUpos : 0 < U.toReal := ENNReal.toReal_pos hU0 hU
  have hVpos : 0 < V.toReal := ENNReal.toReal_pos hV0 hV
  have hr : 0 < r := div_pos hUpos hVpos
  obtain ⟨m, hm⟩ := exists_subgradient_Ici hg.convexOn hr
  rw [efDivTerm_of_ne_zero f recTop hV0]
  have hcancel (c : ℝ) (hc : 0 ≤ c) : ENNReal.ofReal (c * r) * V = ENNReal.ofReal c * U := by
    rw [← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_toReal hU,
      ← ENNReal.ofReal_mul (mul_nonneg hc hr.le), ← ENNReal.ofReal_mul hc]
    congr 1
    dsimp only [r]
    field_simp [hVpos.ne']
  rcases le_or_gt 0 m with hm_nn | hm_neg
  · have hm_rec : ENNReal.ofReal m ≤ recTop := by
      have h1 := hm (r + 1) (by linarith)
      have hrec := hg.recTop_le r 1 hr.le zero_le_one
      rw [ENNReal.ofReal_one, mul_one] at hrec
      have hle : ENNReal.ofReal (f r) + ENNReal.ofReal m ≤ ENNReal.ofReal (f r) + recTop := by
        rw [← ENNReal.ofReal_add (hg.nonneg r hr.le) hm_nn]
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hrec
      exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle
    have hpt (x : X) :
        v x * ENNReal.ofReal (f r) + ENNReal.ofReal m * u x ≤
          efDivTerm f recTop (u x) (v x) + ENNReal.ofReal (m * r) * v x := by
      rcases eq_or_ne (v x) 0 with hvx | hvx
      · simp only [hvx, zero_mul, zero_add, efDivTerm_zero_right, mul_zero, add_zero]
        gcongr
      · rw [efDivTerm_of_ne_zero f recTop hvx]
        have hvx_pos : 0 < (v x).toReal := ENNReal.toReal_pos hvx (hv_top x)
        have ht : 0 ≤ (u x).toReal / (v x).toReal := div_nonneg ENNReal.toReal_nonneg hvx_pos.le
        have hsub := hm ((u x).toReal / (v x).toReal) ht
        have hreal : (v x).toReal * f r + m * (u x).toReal ≤
            (v x).toReal * f ((u x).toReal / (v x).toReal) + m * r * (v x).toReal := by
          have hmul := mul_le_mul_of_nonneg_left hsub hvx_pos.le
          have hdiv : (v x).toReal * ((u x).toReal / (v x).toReal) = (u x).toReal :=
            mul_div_cancel₀ _ hvx_pos.ne'
          nlinarith
        have hfr : 0 ≤ f r := hg.nonneg r hr.le
        have hft : 0 ≤ f ((u x).toReal / (v x).toReal) := hg.nonneg _ ht
        have hmr : 0 ≤ m * r := mul_nonneg hm_nn hr.le
        have hux_top := hu_top x
        have hvx_top := hv_top x
        ennreal_to_real using hreal
    have hsum : V * ENNReal.ofReal (f r) + ENNReal.ofReal m * U ≤
        (∑' x, efDivTerm f recTop (u x) (v x)) + ENNReal.ofReal (m * r) * V := by
      calc V * ENNReal.ofReal (f r) + ENNReal.ofReal m * U
          = ∑' x, (v x * ENNReal.ofReal (f r) + ENNReal.ofReal m * u x) := by
            rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
        _ ≤ ∑' x, (efDivTerm f recTop (u x) (v x) + ENNReal.ofReal (m * r) * v x) :=
            tsum_le_tsum hpt
        _ = (∑' x, efDivTerm f recTop (u x) (v x)) + ENNReal.ofReal (m * r) * V := by
            rw [tsum_add, ENNReal.tsum_mul_left]
    rw [hcancel m hm_nn] at hsum
    exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU)).mp hsum
  · set k : ℝ := -m
    have hk_pos : 0 < k := neg_pos.mpr hm_neg
    have hpt (x : X) :
        v x * ENNReal.ofReal (f r) + ENNReal.ofReal (k * r) * v x ≤
          efDivTerm f recTop (u x) (v x) + ENNReal.ofReal k * u x := by
      rcases eq_or_ne (v x) 0 with hvx | hvx
      · simp [hvx]
      · rw [efDivTerm_of_ne_zero f recTop hvx]
        have hvx_pos : 0 < (v x).toReal := ENNReal.toReal_pos hvx (hv_top x)
        have ht : 0 ≤ (u x).toReal / (v x).toReal := div_nonneg ENNReal.toReal_nonneg hvx_pos.le
        have hsub := hm ((u x).toReal / (v x).toReal) ht
        have hreal : (v x).toReal * f r + k * r * (v x).toReal ≤
            (v x).toReal * f ((u x).toReal / (v x).toReal) + k * (u x).toReal := by
          have hmul := mul_le_mul_of_nonneg_left hsub hvx_pos.le
          have hdiv : (v x).toReal * ((u x).toReal / (v x).toReal) = (u x).toReal :=
            mul_div_cancel₀ _ hvx_pos.ne'
          dsimp only [k]
          nlinarith
        have hfr : 0 ≤ f r := hg.nonneg r hr.le
        have hft : 0 ≤ f ((u x).toReal / (v x).toReal) := hg.nonneg _ ht
        have hkr : 0 ≤ k * r := mul_nonneg hk_pos.le hr.le
        have hux_top := hu_top x
        have hvx_top := hv_top x
        ennreal_to_real using hreal
    have hsum : V * ENNReal.ofReal (f r) + ENNReal.ofReal (k * r) * V ≤
        (∑' x, efDivTerm f recTop (u x) (v x)) + ENNReal.ofReal k * U := by
      calc V * ENNReal.ofReal (f r) + ENNReal.ofReal (k * r) * V
          = ∑' x, (v x * ENNReal.ofReal (f r) + ENNReal.ofReal (k * r) * v x) := by
            rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
        _ ≤ ∑' x, (efDivTerm f recTop (u x) (v x) + ENNReal.ofReal k * u x) :=
            tsum_le_tsum hpt
        _ = (∑' x, efDivTerm f recTop (u x) (v x)) + ENNReal.ofReal k * U := by
            rw [tsum_add, ENNReal.tsum_mul_left]
    rw [hcancel k hk_pos.le] at hsum
    exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU)).mp hsum

/-! ### Extended `f`-divergence and general theorems -/

/-- Extended Csiszár `f`-divergence `D_f(p ‖ q)` of discrete distributions `p, q : PMF X`,
valued in `ℝ≥0∞` [Csiszar1967; SasonVerdu2016]. -/
noncomputable def efDiv (f : ℝ → ℝ) (recTop : ℝ≥0∞) (p q : PMF X) : ℝ≥0∞ :=
  ∑' x, efDivTerm f recTop (p x) (q x)

theorem efDiv_eq_tsum (f : ℝ → ℝ) (recTop : ℝ≥0∞) (p q : PMF X) :
    efDiv f recTop p q = ∑' x, efDivTerm f recTop (p x) (q x) := by
  unfold efDiv
  rfl

/-- Any generator satisfying `f 1 = 0` assigns divergence `0` to identical distributions. -/
theorem efDiv_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (recTop : ℝ≥0∞) (p : PMF X) :
    efDiv f recTop p p = 0 := by
  rw [efDiv, tsum_eq_zero_iff]
  intro x
  rcases eq_or_ne (p x) 0 with hx | hx
  · simp [hx]
  · rw [efDivTerm_of_ne_zero f recTop hx,
      div_self (ENNReal.toReal_pos hx (p.apply_ne_top x)).ne', hf1, ENNReal.ofReal_zero, mul_zero]

/-- **Gibbs' lower bound** for `f`-divergences: `ENNReal.ofReal (f 1) ≤ efDiv f recTop p q`. -/
theorem efDiv_ge_ofReal_one {f : ℝ → ℝ} {recTop : ℝ≥0∞} (hg : IsFDivGen f recTop)
    (p q : PMF X) : ENNReal.ofReal (f 1) ≤ efDiv f recTop p q := by
  have h := efDivTerm_tsum_le hg (u := p) (v := q)
    (p.tsum_coe.trans_ne ENNReal.one_ne_top) (q.tsum_coe.trans_ne ENNReal.one_ne_top)
  simpa only [efDiv, p.tsum_coe, q.tsum_coe, efDivTerm_of_ne_zero f recTop one_ne_zero,
    ENNReal.toReal_one, div_one, one_mul] using h

/-- **Definiteness**: if `f ≥ 0` on `[0, ∞)` vanishes only at `1`, then `efDiv f recTop p q = 0`
if and only if `p = q`. -/
theorem efDiv_eq_zero_iff {f : ℝ → ℝ} {recTop : ℝ≥0∞} (hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hf1 : f 1 = 0) (hf0 : ∀ t, 0 ≤ t → f t = 0 → t = 1) (p q : PMF X) :
    efDiv f recTop p q = 0 ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ efDiv_self hf1 recTop p⟩
  have hterm : ∀ x, efDivTerm f recTop (p x) (q x) = 0 := tsum_eq_zero_iff.mp h
  have hsupp : ∀ x, q x ≠ 0 → p x = q x := fun x hqx => by
    have hx := hterm x
    rw [efDivTerm_of_ne_zero f recTop hqx, mul_eq_zero] at hx
    have hof : ENNReal.ofReal (f ((p x).toReal / (q x).toReal)) = 0 := hx.resolve_left hqx
    have ht_nn : 0 ≤ (p x).toReal / (q x).toReal :=
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hf_le : f ((p x).toReal / (q x).toReal) ≤ 0 := ENNReal.ofReal_eq_zero.mp hof
    have hdiv1 : (p x).toReal / (q x).toReal = 1 :=
      hf0 _ ht_nn (le_antisymm hf_le (hf_nn _ ht_nn))
    have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
    have heq_real : (p x).toReal = (q x).toReal := (div_eq_one_iff_eq hq_pos.ne').mp hdiv1
    exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (q.apply_ne_top x)).mp heq_real
  have hle : ∀ x, q x ≤ p x := fun x => by
    rcases eq_or_ne (q x) 0 with hq0 | hq0
    · simp [hq0]
    · exact (hsupp x hq0).ge
  have hdiff : ∑' x, (p x - q x) = 0 := by
    have hadd : ∑' x, q x + ∑' x, (p x - q x) = ∑' x, p x := by
      rw [← tsum_add]
      exact tsum_congr fun x => add_tsub_cancel_of_le (hle x)
    rw [p.tsum_coe, q.tsum_coe] at hadd
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hadd.trans (add_zero 1).symm)
  ext x
  exact le_antisymm (tsub_eq_zero_iff_le.mp (tsum_eq_zero_iff.mp hdiff x)) (hle x)

/-- Definiteness for strictly convex nonnegative generators with `f 1 = 0`:
`efDiv f recTop p q = 0 ↔ p = q`. -/
theorem efDiv_eq_zero_iff_of_strictConvexOn {f : ℝ → ℝ} {recTop : ℝ≥0∞}
    (hf : StrictConvexOn ℝ (Set.Ici 0) f) (hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t) (hf1 : f 1 = 0)
    (p q : PMF X) : efDiv f recTop p q = 0 ↔ p = q := by
  refine efDiv_eq_zero_iff hf_nn hf1 (fun t ht hft => ?_) p q
  by_contra hne
  have hlt := hf.2 ht zero_le_one hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, hft, hf1, mul_zero, add_zero] at hlt
  exact (hf_nn _ (by linarith)).not_gt hlt

/-- **Generator comparison**: if `f t ≤ c * g t` for all `t ≥ 0` (with `0 ≤ c`) and
`recF ≤ ENNReal.ofReal c * recG`, then `efDiv f recF p q ≤ ENNReal.ofReal c * efDiv g recG p q`
[SasonVerdu2016]. -/
theorem efDiv_mono_gen {f g : ℝ → ℝ} {recF recG : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (hfg : ∀ t, 0 ≤ t → f t ≤ c * g t) (hrec : recF ≤ ENNReal.ofReal c * recG)
    (p q : PMF X) : efDiv f recF p q ≤ ENNReal.ofReal c * efDiv g recG p q := by
  rw [efDiv, efDiv, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  rcases eq_or_ne (q x) 0 with hqx | hqx
  · simp only [hqx, efDivTerm_zero_right, ← mul_assoc]
    gcongr
  · rw [efDivTerm_of_ne_zero f recF hqx, efDivTerm_of_ne_zero g recG hqx]
    have ht : 0 ≤ (p x).toReal / (q x).toReal :=
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    calc q x * ENNReal.ofReal (f ((p x).toReal / (q x).toReal))
        ≤ q x * ENNReal.ofReal (c * g ((p x).toReal / (q x).toReal)) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal (hfg _ ht)) _
      _ = ENNReal.ofReal c * (q x * ENNReal.ofReal (g ((p x).toReal / (q x).toReal))) := by
          rw [ENNReal.ofReal_mul hc]; ring

/-- **Joint convexity under mixtures**: for any mixing distribution `μ : PMF ι` and families
`p, q : ι → PMF X`,
`efDiv f recTop (μ.bind p) (μ.bind q) ≤ ∑' i, μ i * efDiv f recTop (p i) (q i)`. -/
theorem efDiv_bind_mixture_le {f : ℝ → ℝ} {recTop : ℝ≥0∞} (hg : IsFDivGen f recTop)
    (μ : PMF ι) (p q : ι → PMF X) :
    efDiv f recTop (μ.bind p) (μ.bind q) ≤ ∑' i, μ i * efDiv f recTop (p i) (q i) := by
  have hpt (x : X) :
      efDivTerm f recTop ((μ.bind p) x) ((μ.bind q) x) ≤
        ∑' i, μ i * efDivTerm f recTop (p i x) (q i x) := by
    have hp_ne : ∑' i, μ i * p i x ≠ ⊤ := _root_.PMF.bind_apply μ p x ▸ (μ.bind p).apply_ne_top x
    have hq_ne : ∑' i, μ i * q i x ≠ ⊤ := _root_.PMF.bind_apply μ q x ▸ (μ.bind q).apply_ne_top x
    calc efDivTerm f recTop ((μ.bind p) x) ((μ.bind q) x)
        = efDivTerm f recTop (∑' i, μ i * p i x) (∑' i, μ i * q i x) := by
          simp only [_root_.PMF.bind_apply]
      _ ≤ ∑' i, efDivTerm f recTop (μ i * p i x) (μ i * q i x) :=
          efDivTerm_tsum_le hg hp_ne hq_ne
      _ = ∑' i, μ i * efDivTerm f recTop (p i x) (q i x) := tsum_congr fun i => by
          rw [mul_comm (μ i) (p i x), mul_comm (μ i) (q i x),
            efDivTerm_mul_right f recTop (p i x) (q i x) (μ.apply_ne_top i)]
  calc efDiv f recTop (μ.bind p) (μ.bind q)
      ≤ ∑' x, ∑' i, μ i * efDivTerm f recTop (p i x) (q i x) := tsum_le_tsum hpt
    _ = ∑' i, ∑' x, μ i * efDivTerm f recTop (p i x) (q i x) := tsum_comm
    _ = ∑' i, μ i * efDiv f recTop (p i) (q i) :=
        tsum_congr fun i => ENNReal.tsum_mul_left

/-- **Markov-kernel data processing inequality** [Csiszar1967]: applying a shared Markov kernel
`K : X → PMF Y` cannot increase `efDiv f recTop`. -/
theorem efDiv_bind_le {f : ℝ → ℝ} {recTop : ℝ≥0∞} (hg : IsFDivGen f recTop)
    (p q : PMF X) (K : X → PMF Y) :
    efDiv f recTop (p.bind K) (q.bind K) ≤ efDiv f recTop p q := by
  have hpt (y : Y) :
      efDivTerm f recTop ((p.bind K) y) ((q.bind K) y) ≤
        ∑' x, K x y * efDivTerm f recTop (p x) (q x) := by
    have hp_ne : ∑' x, p x * K x y ≠ ⊤ := _root_.PMF.bind_apply p K y ▸ (p.bind K).apply_ne_top y
    have hq_ne : ∑' x, q x * K x y ≠ ⊤ := _root_.PMF.bind_apply q K y ▸ (q.bind K).apply_ne_top y
    calc efDivTerm f recTop ((p.bind K) y) ((q.bind K) y)
        = efDivTerm f recTop (∑' x, p x * K x y) (∑' x, q x * K x y) := by
          simp only [_root_.PMF.bind_apply]
      _ ≤ ∑' x, efDivTerm f recTop (p x * K x y) (q x * K x y) :=
          efDivTerm_tsum_le hg hp_ne hq_ne
      _ = ∑' x, K x y * efDivTerm f recTop (p x) (q x) := tsum_congr fun x =>
          efDivTerm_mul_right f recTop (p x) (q x) ((K x).apply_ne_top y)
  calc efDiv f recTop (p.bind K) (q.bind K)
      ≤ ∑' y, ∑' x, K x y * efDivTerm f recTop (p x) (q x) := tsum_le_tsum hpt
    _ = ∑' x, ∑' y, K x y * efDivTerm f recTop (p x) (q x) := tsum_comm
    _ = efDiv f recTop p q :=
        tsum_congr fun x => by rw [ENNReal.tsum_mul_right, (K x).tsum_coe, one_mul]

/-- Deterministic post-processing cannot increase `efDiv f recTop`. -/
theorem efDiv_map_le {f : ℝ → ℝ} {recTop : ℝ≥0∞} (hg : IsFDivGen f recTop)
    (p q : PMF X) (g : X → Y) :
    efDiv f recTop (p.map g) (q.map g) ≤ efDiv f recTop p q := by
  simpa only [_root_.PMF.bind_pure_comp] using efDiv_bind_le hg p q (_root_.PMF.pure ∘ g)

/-- Injective relabeling preserves `efDiv f recTop` for any generator `(f, recTop)`. -/
theorem efDiv_map_of_injective (f : ℝ → ℝ) (recTop : ℝ≥0∞) (p q : PMF X)
    {g : X → Y} (hg : Function.Injective g) :
    efDiv f recTop (p.map g) (q.map g) = efDiv f recTop p q := by
  classical
  have hmass (r : PMF X) (x : X) : (r.map g) (g x) = r x := by
    simp only [_root_.PMF.map_apply, hg.eq_iff, tsum_ite_eq']
  have hzero (r : PMF X) (y : Y) (hy : y ∉ Set.range g) : (r.map g) y = 0 := by
    rw [_root_.PMF.apply_eq_zero_iff, _root_.PMF.support_map]
    exact fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩
  rw [efDiv, efDiv, ← hg.tsum_eq fun y hy => by_contra fun hnot => by
    exact hy (by dsimp only; rw [hzero p y hnot, hzero q y hnot, efDivTerm_zero_right, mul_zero])]
  exact tsum_congr fun x => by rw [hmass p x, hmass q x]

/-- **Binary / event data processing inequality**: testing membership in an event `S : Set X`
cannot increase `efDiv f recTop`. -/
theorem efDiv_indicator_le {f : ℝ → ℝ} {recTop : ℝ≥0∞} (hg : IsFDivGen f recTop)
    (p q : PMF X) (S : Set X) :
    efDivTerm f recTop (p.toOuterMeasure S) (q.toOuterMeasure S) +
      efDivTerm f recTop (p.toOuterMeasure Sᶜ) (q.toOuterMeasure Sᶜ) ≤
      efDiv f recTop p q := by
  classical
  let χ : X → Bool := fun x => decide (x ∈ S)
  have htrue (r : PMF X) : (r.map χ) true = r.toOuterMeasure S := by
    rw [_root_.PMF.map_apply, _root_.PMF.toOuterMeasure_apply]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ S <;> simp [χ, hx]
  have hfalse (r : PMF X) : (r.map χ) false = r.toOuterMeasure Sᶜ := by
    rw [_root_.PMF.map_apply, _root_.PMF.toOuterMeasure_apply]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ S <;> simp [χ, hx]
  have hle := efDiv_map_le hg p q χ
  rw [efDiv, tsum_fintype, Fintype.sum_bool, htrue p, htrue q, hfalse p, hfalse q] at hle
  exact hle

/-! ### Canonical generators -/

/-- Total variation generator `f(t) = |t - 1| / 2`, with recession slope `1 / 2`. -/
@[expose] noncomputable def tvGen (t : ℝ) : ℝ := |t - 1| / 2

/-- Hockey-stick generator `f_c(t) = max (t - c) 0`, with recession slope `1`. -/
@[expose] noncomputable def hockeyStickGen (c t : ℝ) : ℝ := max (t - c) 0

/-- Pearson `χ²` generator `f(t) = (t - 1) ^ 2`, with recession slope `⊤`. -/
@[expose] noncomputable def chiSquareGen (t : ℝ) : ℝ := (t - 1) ^ 2

/-- Squared Hellinger generator `f(t) = (√t - 1) ^ 2 / 2`, with recession slope `1 / 2`. -/
@[expose] noncomputable def hellingerSqGen (t : ℝ) : ℝ := (Real.sqrt t - 1) ^ 2 / 2

/-- Jensen–Shannon generator (in bits)
`f(t) = (t · log(2t / (t + 1)) + log(2 / (t + 1))) / (2 · log 2)`, with recession slope `1 / 2`. -/
@[expose] noncomputable def jensenShannonGen (t : ℝ) : ℝ :=
  (t * Real.log (2 * t / (t + 1)) + Real.log (2 / (t + 1))) / (2 * Real.log 2)

theorem isFDivGen_tvGen : IsFDivGen tvGen (1 / 2) := by
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by ennreal_to_real
  rw [h12]
  refine IsFDivGen.of_sub_le (by norm_num) ?_ (fun _ _ => by simp only [tvGen]; positivity)
    (fun t h _ hh => ?_)
  · refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [tvGen, smul_eq_mul]
    have hlin : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by nlinarith
    rw [hlin]
    have htri := abs_add_le (a * (x - 1)) (b * (y - 1))
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
    linarith
  · simp only [tvGen]
    have htri : |t + h - 1| ≤ |t - 1| + h := by
      simpa [add_sub_right_comm, abs_of_nonneg hh] using abs_add_le (t - 1) h
    linarith

theorem isFDivGen_hockeyStickGen (c : ℝ) : IsFDivGen (hockeyStickGen c) 1 := by
  rw [← ENNReal.ofReal_one]
  refine IsFDivGen.of_sub_le zero_le_one ?_ (fun _ _ => le_max_right _ _) (fun t h _ hh => ?_)
  · refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [hockeyStickGen, smul_eq_mul]
    have hlin : a * x + b * y - c = a * (x - c) + b * (y - c) := by linear_combination c * hab
    rw [hlin]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  · simp only [hockeyStickGen, one_mul]
    exact max_le (by linarith [le_max_left (t - c) 0]) (by linarith [le_max_right (t - c) 0])

theorem isFDivGen_zero_one : IsFDivGen (fun _ : ℝ => (0 : ℝ)) 1 := by
  rw [← ENNReal.ofReal_one]
  exact IsFDivGen.of_sub_le zero_le_one (convexOn_const 0 (convex_Ici 0))
    (fun _ _ => le_rfl) (fun _ _ _ hh => by linarith)

theorem isFDivGen_chiSquareGen : IsFDivGen chiSquareGen ⊤ :=
  IsFDivGen.of_recTop_eq_top
    (by
      refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [chiSquareGen, smul_eq_mul]
      have hlin : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by nlinarith
      rw [hlin]
      nlinarith [sq_nonneg ((x - 1) - (y - 1)), mul_nonneg ha hb])
    (fun _ _ => sq_nonneg _)

theorem isFDivGen_hellingerSqGen : IsFDivGen hellingerSqGen (1 / 2) := by
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by ennreal_to_real
  rw [h12]
  have hrewrite : ∀ t, 0 ≤ t → hellingerSqGen t = (t + 1) / 2 - Real.sqrt t := fun t ht => by
    simp only [hellingerSqGen]
    nlinarith [Real.sq_sqrt ht]
  refine IsFDivGen.of_sub_le (by norm_num) ?_
    (fun _ _ => by simp only [hellingerSqGen]; positivity) (fun t h ht hh => ?_)
  · have hsqrt : ConcaveOn ℝ (Set.Ici 0) Real.sqrt := by
      have h := Real.concaveOn_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have heq : (fun x : ℝ => x ^ (1 / 2 : ℝ)) = Real.sqrt :=
        funext fun x => (Real.sqrt_eq_rpow x).symm
      rwa [heq] at h
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    rw [hrewrite _ (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)), hrewrite x hx, hrewrite y hy]
    have hconc := hsqrt.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hconc
    linarith
  · rw [hrewrite (t + h) (add_nonneg ht hh), hrewrite t ht]
    have hsq : Real.sqrt t ≤ Real.sqrt (t + h) := Real.sqrt_le_sqrt (by linarith)
    linarith

theorem isFDivGen_klFun : IsFDivGen InformationTheory.klFun ⊤ :=
  IsFDivGen.of_recTop_eq_top InformationTheory.convexOn_klFun
    (fun _ ht => InformationTheory.klFun_nonneg ht)

/-- Pointwise identity expressing `jensenShannonGen` in terms of `klFun` at the midpoint
`(t + 1) / 2`. -/
private theorem jensenShannonGen_eq_klFun {t : ℝ} (ht : 0 ≤ t) :
    jensenShannonGen t =
      ((t + 1) / 2 * (InformationTheory.klFun (2 * t / (t + 1)) +
        InformationTheory.klFun (2 / (t + 1)))) / (2 * Real.log 2) := by
  have ht1 : (0 : ℝ) < t + 1 := by linarith
  simp only [jensenShannonGen, InformationTheory.klFun]
  congr 1
  field_simp [ht1.ne']
  ring

private theorem jensenShannonGen_eq_alt {t : ℝ} (ht : 0 ≤ t) :
    jensenShannonGen t =
      (t * Real.log t - (t + 1) * Real.log ((t + 1) / 2)) / (2 * Real.log 2) := by
  have ht1 : (0 : ℝ) < t + 1 := by linarith
  simp only [jensenShannonGen]
  congr 1
  rcases ht.eq_or_lt with rfl | hpos
  · simp [Real.log_inv]
  · rw [Real.log_div (by positivity) ht1.ne', Real.log_mul two_ne_zero hpos.ne',
      Real.log_div two_ne_zero ht1.ne', Real.log_div ht1.ne' two_ne_zero]
    ring

private theorem hasDerivAt_jensenShannonGen {t : ℝ} (ht : 0 < t) :
    HasDerivAt jensenShannonGen (Real.log (2 * t / (t + 1)) / (2 * Real.log 2)) t := by
  have ht1 : (0 : ℝ) < t + 1 := by linarith
  have h1 : HasDerivAt (fun x => x * Real.log x) (Real.log t + 1) t :=
    Real.hasDerivAt_mul_log ht.ne'
  have hlin : HasDerivAt (fun x => (x + 1) / 2) (1 / 2) t := by
    simpa using ((hasDerivAt_id' t).add_const 1).div_const 2
  have h2 : HasDerivAt (fun x => ((x + 1) / 2) * Real.log ((x + 1) / 2))
      ((Real.log ((t + 1) / 2) + 1) * (1 / 2)) t :=
    HasDerivAt.comp (h := fun x => (x + 1) / 2) (h₂ := fun y => y * Real.log y) t
      (Real.hasDerivAt_mul_log (by positivity : (t + 1) / 2 ≠ 0)) hlin
  have h3 : HasDerivAt (fun x => (x * Real.log x - 2 * (((x + 1) / 2) * Real.log ((x + 1) / 2))) /
      (2 * Real.log 2))
      (((Real.log t + 1) - 2 * ((Real.log ((t + 1) / 2) + 1) * (1 / 2))) / (2 * Real.log 2)) t :=
    (h1.sub (h2.const_mul 2)).div_const (2 * Real.log 2)
  have heq : (fun x => (x * Real.log x - 2 * (((x + 1) / 2) * Real.log ((x + 1) / 2))) /
      (2 * Real.log 2)) =ᶠ[nhds t] jensenShannonGen := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    rw [jensenShannonGen_eq_alt hx.le]
    ring
  refine (h3.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [Real.log_div (by positivity) ht1.ne', Real.log_mul two_ne_zero ht.ne',
    Real.log_div ht1.ne' two_ne_zero]
  ring

private theorem continuousOn_jensenShannonGen :
    ContinuousOn jensenShannonGen (Set.Ici 0) := by
  have hcont : ContinuousOn (fun x => (x * Real.log x - (x + 1) * Real.log ((x + 1) / 2)) /
      (2 * Real.log 2)) (Set.Ici 0) := by
    refine (((Real.continuous_mul_log.continuousOn).sub ?_).div_const _)
    refine (continuousOn_id.add continuousOn_const).mul ?_
    exact ContinuousOn.log ((continuousOn_id.add continuousOn_const).div_const 2)
      fun x hx => by have : (0 : ℝ) ≤ x := hx; positivity
  exact hcont.congr fun x hx => jensenShannonGen_eq_alt hx

theorem jensenShannonGen_zero : jensenShannonGen 0 = 1 / 2 := by
  simp only [jensenShannonGen, zero_mul, zero_add, div_one, zero_add]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog2]

theorem jensenShannonGen_one : jensenShannonGen 1 = 0 := by
  norm_num [jensenShannonGen]

theorem jensenShannonGen_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ jensenShannonGen t := by
  rw [jensenShannonGen_eq_klFun ht]
  have h1 : 0 ≤ InformationTheory.klFun (2 * t / (t + 1)) :=
    InformationTheory.klFun_nonneg (by positivity)
  have h2 : 0 ≤ InformationTheory.klFun (2 / (t + 1)) :=
    InformationTheory.klFun_nonneg (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

theorem strictConvexOn_jensenShannonGen : StrictConvexOn ℝ (Set.Ici 0) jensenShannonGen := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0) continuousOn_jensenShannonGen ?_
  intro t ht
  have ht0 : 0 < t := by simpa [interior_Ici] using ht
  have ht1 : 0 < t + 1 := by linarith
  have hlog2 : 0 < 2 * Real.log 2 := by positivity
  have hderiv_eq : deriv jensenShannonGen =ᶠ[nhds t]
      fun x => Real.log (2 * x / (x + 1)) / (2 * Real.log 2) := by
    filter_upwards [eventually_gt_nhds ht0] with x hx
    exact (hasDerivAt_jensenShannonGen hx).deriv
  have hnum : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul 2
  have hden : HasDerivAt (fun x : ℝ => x + 1) 1 t := (hasDerivAt_id' t).add_const 1
  have hquot : HasDerivAt (fun x => 2 * x / (x + 1)) (2 / (t + 1) ^ 2) t :=
    (hnum.div hden ht1.ne').congr_deriv (by ring)
  have hlog : HasDerivAt (fun x => Real.log (2 * x / (x + 1)) / (2 * Real.log 2))
      ((2 / (t + 1) ^ 2) / (2 * t / (t + 1)) / (2 * Real.log 2)) t :=
    (hquot.log (by positivity)).div_const (2 * Real.log 2)
  have hderiv2 : deriv (deriv jensenShannonGen) t =
      (2 / (t + 1) ^ 2) / (2 * t / (t + 1)) / (2 * Real.log 2) :=
    (hlog.congr_of_eventuallyEq hderiv_eq).deriv
  rw [Function.iterate_succ_apply', Function.iterate_one, hderiv2]
  positivity

theorem isFDivGen_jensenShannonGen : IsFDivGen jensenShannonGen (1 / 2) := by
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by ennreal_to_real
  rw [h12]
  refine IsFDivGen.of_sub_le (by norm_num) strictConvexOn_jensenShannonGen.convexOn
    (fun _ ht => jensenShannonGen_nonneg ht) fun t h ht hh => ?_
  have hmono : MonotoneOn (fun x => (1 / 2 : ℝ) * x - jensenShannonGen x) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (continuousOn_const.mul continuousOn_id).sub continuousOn_jensenShannonGen
    · intro x hx
      have hx0 : 0 < x := by simpa [interior_Ici] using hx
      have hlin : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * y) (1 / 2) x := by
        simpa using (hasDerivAt_id' x).const_mul (1 / 2 : ℝ)
      exact (hlin.sub (hasDerivAt_jensenShannonGen hx0)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 < x := by simpa [interior_Ici] using hx
      have hlin : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * y) (1 / 2) x := by
        simpa using (hasDerivAt_id' x).const_mul (1 / 2 : ℝ)
      have hd : HasDerivAt (fun y => (1 / 2 : ℝ) * y - jensenShannonGen y)
          (1 / 2 - Real.log (2 * x / (x + 1)) / (2 * Real.log 2)) x :=
        hlin.sub (hasDerivAt_jensenShannonGen hx0)
      rw [hd.deriv]
      have hlt2 : 2 * x / (x + 1) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hlog_le : Real.log (2 * x / (x + 1)) ≤ Real.log 2 :=
        Real.log_le_log (by positivity) hlt2
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith
  have hle := hmono ht (add_nonneg ht hh) (by linarith : t ≤ t + h)
  linarith

/-- Power generator `t ↦ t ^ α` (`1 ≤ α`), admissible with recession slope `⊤`. Used to route
order-`α > 1` Rényi moments through `efDiv`. -/
theorem isFDivGen_rpow {α : ℝ} (hα : 1 ≤ α) : IsFDivGen (fun t => t ^ α) ⊤ :=
  IsFDivGen.of_recTop_eq_top (convexOn_rpow hα) (fun _ ht => Real.rpow_nonneg ht α)

/-- Normalized sub-unit Rényi generator `f_α(t) = α · t + (1 - α) - t ^ α` for `0 < α < 1`,
with recession slope `ENNReal.ofReal α`. -/
@[expose] noncomputable def renyiSubOneGen (α t : ℝ) : ℝ := α * t + (1 - α) - t ^ α

theorem renyiSubOneGen_nonneg {α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht : 0 ≤ t) :
    0 ≤ renyiSubOneGen α t := by
  simp only [renyiSubOneGen]
  have hgm := Real.geom_mean_le_arith_mean2_weighted hα0 (sub_nonneg.mpr hα1) ht zero_le_one
    (add_sub_cancel α 1)
  simpa only [Real.one_rpow, mul_one] using sub_nonneg.mpr hgm

theorem isFDivGen_renyiSubOneGen {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsFDivGen (renyiSubOneGen α) (ENNReal.ofReal α) := by
  refine IsFDivGen.of_sub_le hα0 ?_ (fun _ ht => renyiSubOneGen_nonneg hα0 hα1 ht)
    fun t h ht hh => ?_
  · have hconc := Real.concaveOn_rpow hα0 hα1
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [renyiSubOneGen, smul_eq_mul]
    have h2 := hconc.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h2
    nlinarith
  · simp only [renyiSubOneGen]
    have hrpow : t ^ α ≤ (t + h) ^ α := Real.rpow_le_rpow ht (by linarith) hα0
    linarith

/-! ### Pointwise generator comparisons -/

/-- Pointwise Hellinger-to-TV bound: `(√t - 1)² / 2 ≤ |t - 1| / 2` for `t ≥ 0`. -/
theorem hellingerSqGen_le_tvGen {t : ℝ} (ht : 0 ≤ t) : hellingerSqGen t ≤ tvGen t := by
  simp only [hellingerSqGen, tvGen]
  have hdiff : t - 1 = (Real.sqrt t - 1) * (Real.sqrt t + 1) := by nlinarith [Real.sq_sqrt ht]
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt t + 1), ← sq_abs, sq]
  have hle : |Real.sqrt t - 1| ≤ Real.sqrt t + 1 := by
    rw [abs_le]; constructor <;> linarith [Real.sqrt_nonneg t]
  nlinarith [abs_nonneg (Real.sqrt t - 1)]

/-- Pointwise Hellinger-to-KL bound: `2 * hellingerSqGen t ≤ klFun t` for `t ≥ 0`. -/
theorem two_mul_hellingerSqGen_le_klFun {t : ℝ} (ht : 0 ≤ t) :
    2 * hellingerSqGen t ≤ InformationTheory.klFun t := by
  simp only [hellingerSqGen, InformationTheory.klFun]
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr hpos
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)
    rw [Real.log_inv, Real.log_sqrt hpos.le] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ 2 * t)
    have hinv : 2 * t * (Real.sqrt t)⁻¹ = 2 * Real.sqrt t := by
      rw [← div_eq_mul_inv, div_eq_iff hsqrt_pos.ne']
      nlinarith [Real.sq_sqrt hpos.le]
    nlinarith [Real.sq_sqrt hpos.le]

/-- Pointwise KL-to-`χ²` bound: `klFun t ≤ chiSquareGen t` for `t ≥ 0`. -/
theorem klFun_le_chiSquareGen {t : ℝ} (ht : 0 ≤ t) :
    InformationTheory.klFun t ≤ chiSquareGen t := by
  simp only [InformationTheory.klFun, chiSquareGen]
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · nlinarith [Real.log_le_sub_one_of_pos hpos]

/-- Pointwise Hellinger-to-`χ²` bound: `2 * hellingerSqGen t ≤ chiSquareGen t` for `t ≥ 0`. -/
theorem two_mul_hellingerSqGen_le_chiSquareGen {t : ℝ} (ht : 0 ≤ t) :
    2 * hellingerSqGen t ≤ chiSquareGen t :=
  (two_mul_hellingerSqGen_le_klFun ht).trans (klFun_le_chiSquareGen ht)

/-- Pointwise Hellinger-to-Jensen–Shannon bound:
`hellingerSqGen t / 2 ≤ jensenShannonGen t` for `t ≥ 0`. -/
theorem half_hellingerSqGen_le_jensenShannonGen {t : ℝ} (ht : 0 ≤ t) :
    hellingerSqGen t / 2 ≤ jensenShannonGen t := by
  rw [jensenShannonGen_eq_klFun ht]
  have ht1 : 0 < t + 1 := by linarith
  have hm : 0 < (t + 1) / 2 := by positivity
  have h1 := two_mul_hellingerSqGen_le_klFun (by positivity : 0 ≤ 2 * t / (t + 1))
  have h2 := two_mul_hellingerSqGen_le_klFun (by positivity : 0 ≤ 2 / (t + 1))
  simp only [hellingerSqGen] at h1 h2 ⊢
  have hmul1 : (t + 1) / 2 * (Real.sqrt (2 * t / (t + 1)) - 1) ^ 2 =
      (Real.sqrt t - Real.sqrt ((t + 1) / 2)) ^ 2 := by
    have hs : Real.sqrt ((t + 1) / 2) * Real.sqrt (2 * t / (t + 1)) = Real.sqrt t := by
      rw [← Real.sqrt_mul hm.le]
      congr 1; field_simp [ht1.ne']
    conv_lhs => rw [← Real.sq_sqrt hm.le]
    rw [← mul_pow, mul_sub, mul_one, hs]
  have hmul2 : (t + 1) / 2 * (Real.sqrt (2 / (t + 1)) - 1) ^ 2 =
      (1 - Real.sqrt ((t + 1) / 2)) ^ 2 := by
    have hs : Real.sqrt ((t + 1) / 2) * Real.sqrt (2 / (t + 1)) = 1 := by
      rw [← Real.sqrt_mul hm.le]
      have : (t + 1) / 2 * (2 / (t + 1)) = 1 := by field_simp [ht1.ne']
      rw [this, Real.sqrt_one]
    conv_lhs => rw [← Real.sq_sqrt hm.le]
    rw [← mul_pow, mul_sub, mul_one, hs]
  have hsum : (Real.sqrt t - 1) ^ 2 / 2 ≤
      (Real.sqrt t - Real.sqrt ((t + 1) / 2)) ^ 2 + (1 - Real.sqrt ((t + 1) / 2)) ^ 2 := by
    nlinarith [sq_nonneg ((Real.sqrt t - Real.sqrt ((t + 1) / 2)) +
      (1 - Real.sqrt ((t + 1) / 2)))]
  have hnum : (Real.sqrt t - 1) ^ 2 / 2 ≤
      (t + 1) / 2 * (InformationTheory.klFun (2 * t / (t + 1)) +
        InformationTheory.klFun (2 / (t + 1))) := by
    nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)]
  nlinarith [sq_nonneg (Real.sqrt t - 1)]

/-! ### Identification of total variation / `CloseTo` -/

/-- Total variation `f`-divergence equals the positive-part sum `∑' x, (p x - q x)` on any
type `X`. -/
theorem efDiv_tvGen_eq_tsum_tsub (p q : PMF X) :
    efDiv tvGen (1 / 2) p q = ∑' x, (p x - q x) := by
  have hpt (x : X) :
      efDivTerm tvGen (1 / 2) (p x) (q x) = (1 / 2 : ℝ≥0∞) * ((p x - q x) + (q x - p x)) := by
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · simp [hqx]
    · rw [efDivTerm_of_ne_zero tvGen (1 / 2) hqx]
      have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
      have habs : (q x).toReal * (|(p x).toReal / (q x).toReal - 1| / 2) =
          |(p x).toReal - (q x).toReal| / 2 := by
        rw [show (p x).toReal / (q x).toReal - 1 = ((p x).toReal - (q x).toReal) / (q x).toReal by
            field_simp [hq_pos.ne'], abs_div, abs_of_pos hq_pos]
        field_simp [hq_pos.ne']
      have hof : q x * ENNReal.ofReal (tvGen ((p x).toReal / (q x).toReal)) =
          (1 / 2 : ℝ≥0∞) * ENNReal.ofReal |(p x).toReal - (q x).toReal| := by
        rw [tvGen]
        conv_lhs => arg 1; rw [← ENNReal.ofReal_toReal (q.apply_ne_top x)]
        rw [← ENNReal.ofReal_mul hq_pos.le, habs, div_eq_inv_mul,
          ENNReal.ofReal_mul (by norm_num)]
        have h12 : ENNReal.ofReal (2⁻¹ : ℝ) = (1 / 2 : ℝ≥0∞) := by ennreal_to_real; norm_num
        rw [h12]
      rw [hof]
      congr 1
      rcases le_total (p x) (q x) with hle | hle
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono (q.apply_ne_top x) hle)),
          ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (q.apply_ne_top x),
          ENNReal.ofReal_toReal (p.apply_ne_top x), tsub_eq_zero_of_le hle, zero_add]
      · rw [abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono (p.apply_ne_top x) hle)),
          ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (q.apply_ne_top x),
          ENNReal.ofReal_toReal (p.apply_ne_top x), tsub_eq_zero_of_le hle, add_zero]
  rw [efDiv, tsum_congr hpt, ENNReal.tsum_mul_left, tsum_add, ← tsum_tsub_comm p q, ← two_mul,
    ← mul_assoc]
  have h12 : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
    rw [one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  rw [h12, one_mul]

/-- Statistical closeness `CloseTo p q ε` is equivalently `efDiv tvGen (1 / 2) p q ≤ ε`. -/
theorem closeTo_iff_efDiv_tvGen_le (p q : PMF X) (ε : ℝ≥0∞) :
    CloseTo p q ε ↔ efDiv tvGen (1 / 2) p q ≤ ε := by
  rw [closeTo_iff_tsum_tsub_le, efDiv_tvGen_eq_tsum_tsub]

/-- On a finite type, `efDiv tvGen (1 / 2) p q` equals `ENNReal.ofReal (dist p q)`. -/
theorem efDiv_tvGen_eq_ofReal_dist [Fintype X] (p q : PMF X) :
    efDiv tvGen (1 / 2) p q = ENNReal.ofReal (dist p q) := by
  rw [efDiv_tvGen_eq_tsum_tsub, ofReal_dist]

/-- On a measurable space with measurable singletons, Mathlib's full-`L¹` `etvDist` is
`2 * efDiv tvGen (1 / 2) p q`. -/
theorem etvDist_toMeasure_eq_two_mul_efDiv_tvGen [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : PMF X) :
    MeasureTheory.etvDist p.toMeasure q.toMeasure = 2 * efDiv tvGen (1 / 2) p q := by
  rw [etvDist_toMeasure, efDiv_tvGen_eq_tsum_tsub]

end Cslib.Probability.PMF
