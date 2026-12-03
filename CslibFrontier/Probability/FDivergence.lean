/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Analysis.Convex.Function
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Csiszár `f`-divergences for discrete probability distributions

This file provides two layers over discrete probability distributions `p, q : PMF X` on arbitrary
types `X` (with no `[Fintype X]` or `[MeasurableSpace X]` assumptions):

1. **Generalized nonnegative-generator engine (`IsFDivGen`, `efDivTerm`, `efDiv`)**: for any
   convex nonnegative `f : ℝ → ℝ` on `[0, ∞)` and any recession slope upper bound `recTop : ℝ≥0∞`
   (`f (t + h) ≤ f t + recTop * h`), `efDiv f recTop p q = ∑' x, efDivTerm f recTop (p x) (q x)`
   evaluates `v * ofReal (f (u / v))` when `v ≠ 0` and `recTop * u` when `v = 0`. Omitting
   normalization `f 1 = 0`, right-continuity at `0`, and tightness of `recTop` lets migrated
   callers share one countable perspective subadditivity (`efDivTerm_tsum_le`) and data-processing
   engine across both standard divergences and unnormalized or degenerate ones (`hockeyStickGen c`,
   `hockeyStick ⊤`, and `t ↦ t ^ α` for Rényi moments).
2. **Standard Csiszár `f`-divergence specialization (`fDivRecSlope`, `IsStdFDivGen`, `stdEFDiv`)**:
   for nonnegative convex generators normalized at `1` (`f 1 = 0`) that match their right limit at
   `0` (`lim_{t → 0⁺} f(t) = f(0)`) and weight singular mass (`q x = 0`) by the exact asymptotic
   slope `fDivRecSlope f = lim_{t → ∞} f(t) / t` (`tendsto_fDivRecSlope`), matching
   [PolyanskiyWu2025, §7.1, Definition 7.1, eq. (7.2), Remark 7.1, Proposition 7.2(2)–(3), (6);
   §7.2, Theorem 7.4, Theorem 7.5(a)–(c)] and [SasonVerdu2016, §II-B, Definition 3, eqs. (33)–(37),
   Remark 1, Proposition 1; §III, eq. (84)] on nonnegative real-valued generators over discrete
   distributions.

## Main definitions

* `Cslib.Probability.PMF.IsFDivGen`: generalized admissibility predicate (convexity, nonnegativity
  on `[0, ∞)`, and recession slope upper bound `f (t + h) ≤ f t + recTop * h`).
* `Cslib.Probability.PMF.efDivTerm`: perspective function `(u, v) ↦ v · f(u / v)` extended by
  `recTop · u` at `v = 0`.
* `Cslib.Probability.PMF.efDiv`: generalized extended `ℝ≥0∞`-valued `f`-divergence on `PMF X`.
* `Cslib.Probability.PMF.fDivRecSlope`: canonical asymptotic slope `f'(∞) = lim_{t → ∞} f(t) / t`
  valued in `ℝ≥0∞`.
* `Cslib.Probability.PMF.IsStdFDivGen`: standard nonnegative real-valued generator predicate
  (convex, nonnegative on `[0, ∞)`, normalized `f 1 = 0`, and right-continuous at `0`).
* `Cslib.Probability.PMF.stdEFDiv`: standard extended Csiszár `f`-divergence
  `efDiv f (fDivRecSlope f) p q`.
* Canonical generators: `tvGen`, `hockeyStickGen`, `chiSquareGen`, `hellingerSqGen`,
  `jensenShannonGen` (with `InformationTheory.klFun` for KL divergence and `t ↦ t ^ α` for
  `1 ≤ α` Rényi moments).

## Main results

* `Cslib.Probability.PMF.efDivTerm_tsum_le`: countable joint subadditivity of the perspective
  function.
* `Cslib.Probability.PMF.efDiv_self`, `Cslib.Probability.PMF.efDiv_ge_ofReal_one`,
  `Cslib.Probability.PMF.efDiv_eq_zero_iff`,
  `Cslib.Probability.PMF.efDiv_eq_zero_iff_of_strictConvexOn`,
  `Cslib.Probability.PMF.efDiv_mono_gen`, `Cslib.Probability.PMF.efDiv_bind_mixture_le`,
  `Cslib.Probability.PMF.efDiv_bind_le`, `Cslib.Probability.PMF.efDiv_map_of_injective`:
  generalized engine inequalities for migrated callers.
* `Cslib.Probability.PMF.tendsto_fDivRecSlope`, `Cslib.Probability.PMF.fDivRecSlope_eq_of_tendsto`,
  `Cslib.Probability.PMF.IsStdFDivGen.isFDivGen`, `Cslib.Probability.PMF.stdEFDiv_eq_efDiv`,
  `Cslib.Probability.PMF.stdEFDiv_of_disjoint`:
  checked boundary correspondence at `t → 0⁺` and `t → ∞`, including the disjoint-support formula
  `stdEFDiv f p q = ofReal (f 0) + fDivRecSlope f`
  [PolyanskiyWu2025, §7.1, Definition 7.1, eq. (7.2), Remark 7.1, Proposition 7.2(3), eq. (7.12);
  SasonVerdu2016, §II-B, Definition 3, eqs. (33)–(37)].
* `Cslib.Probability.PMF.stdEFDiv_self`, `Cslib.Probability.PMF.stdEFDiv_eq_zero_iff`: vanishing
  and definiteness under strict convexity at `1` [PolyanskiyWu2025, §7.1, Proposition 7.2(2);
  §7.2, Theorem 7.5(a), p. 120 fn. 2; SasonVerdu2016, §II-B, Proposition 1].
* `Cslib.Probability.PMF.stdEFDiv_bind_mixture_le`: joint convexity under mixtures
  [PolyanskiyWu2025, §7.2, Theorem 7.5(b)–(c)].
* `Cslib.Probability.PMF.stdEFDiv_bind_le`, `Cslib.Probability.PMF.stdEFDiv_map_le`:
  Markov-kernel data processing and deterministic post-processing
  [PolyanskiyWu2025, §7.2, Theorem 7.4; Csiszar1967].
* `Cslib.Probability.PMF.stdEFDiv_mono_gen`: standard pointwise generator monotonicity
  `f ≤ c · g` on `(0, ∞) ⇒ stdEFDiv f ≤ c · stdEFDiv g` with boundary limits deduced automatically
  [SasonVerdu2016, §III, eq. (84)].
* `Cslib.Probability.PMF.efDiv_tvGen_eq_tsum_tsub`,
  `Cslib.Probability.PMF.efDiv_tvGen_eq_ofReal_dist`: identification of total variation distance
  as an `f`-divergence.

## References

* [I. Csiszár, *Information-Type Measures of Difference of Probability Distributions and Indirect
  Observations*][Csiszar1967]
* [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*][PolyanskiyWu2025]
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
private theorem efDivTerm_mul_right (f : ℝ → ℝ) (recTop : ℝ≥0∞) (u v : ℝ≥0∞) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) :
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
  have hr_int : r ∈ interior (Set.Ici (0 : ℝ)) := by simpa [interior_Ici] using hr
  refine ⟨derivWithin f (Set.Ioi r) r, fun t ht => ?_⟩
  rcases lt_trichotomy t r with hlt | rfl | hgt
  · have hm := (hconv.slope_le_leftDeriv_of_mem_interior ht hr_int hlt).trans
      (hconv.leftDeriv_le_rightDeriv_of_mem_interior hr_int)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hm
    linarith
  · simp
  · have hm := hconv.rightDeriv_le_slope_of_mem_interior hr_int ht hgt
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hm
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
  set mp : ℝ := max m 0
  set mn : ℝ := max (-m) 0
  have hmp : 0 ≤ mp := le_max_right m 0
  have hmn : 0 ≤ mn := le_max_right (-m) 0
  have hm_eq : m = mp - mn := by
    dsimp only [mp, mn]
    rcases le_or_gt 0 m with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h.le, max_eq_left (by linarith)]; ring
  have hmp_rec : ENNReal.ofReal mp ≤ recTop := by
    rcases le_or_gt m 0 with h | h
    · simp [mp, max_eq_right h]
    · have h1 := hm (r + 1) (by linarith)
      have hrec := hg.recTop_le r 1 hr.le zero_le_one
      rw [ENNReal.ofReal_one, mul_one] at hrec
      have hmp_eq : mp = m := max_eq_left h.le
      have hle : ENNReal.ofReal (f r) + ENNReal.ofReal mp ≤ ENNReal.ofReal (f r) + recTop := by
        rw [← ENNReal.ofReal_add (hg.nonneg r hr.le) hmp]
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hrec
      exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle
  have hcancel (c : ℝ) (hc : 0 ≤ c) : ENNReal.ofReal (c * r) * V = ENNReal.ofReal c * U := by
    rw [← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_toReal hU,
      ← ENNReal.ofReal_mul (mul_nonneg hc hr.le), ← ENNReal.ofReal_mul hc]
    congr 1
    dsimp only [r]
    field_simp [hVpos.ne']
  set A : X → ℝ≥0∞ := fun x => ENNReal.ofReal mp * u x + ENNReal.ofReal (mn * r) * v x
  set B : X → ℝ≥0∞ := fun x => ENNReal.ofReal (mp * r) * v x + ENNReal.ofReal mn * u x
  have hAB : ∑' x, A x = ∑' x, B x := by
    simp only [A, B, tsum_add, ENNReal.tsum_mul_left]
    change ENNReal.ofReal mp * U + ENNReal.ofReal (mn * r) * V =
      ENNReal.ofReal (mp * r) * V + ENNReal.ofReal mn * U
    rw [hcancel mp hmp, hcancel mn hmn]
  have hB_top : ∑' x, B x ≠ ⊤ := by
    simp only [B, tsum_add, ENNReal.tsum_mul_left]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU⟩
  have hpt (x : X) : v x * ENNReal.ofReal (f r) + A x ≤ efDivTerm f recTop (u x) (v x) + B x := by
    rcases eq_or_ne (v x) 0 with hvx | hvx
    · simp only [A, B, hvx, zero_mul, mul_zero, zero_add, add_zero, efDivTerm_zero_right]
      exact (mul_le_mul_left hmp_rec (u x)).trans le_self_add
    · rw [efDivTerm_of_ne_zero f recTop hvx]
      have hvx_pos : 0 < (v x).toReal := ENNReal.toReal_pos hvx (hv_top x)
      have ht : 0 ≤ (u x).toReal / (v x).toReal := div_nonneg ENNReal.toReal_nonneg hvx_pos.le
      have hmul := mul_le_mul_of_nonneg_left (hm _ ht) hvx_pos.le
      have hdiv : (v x).toReal * ((u x).toReal / (v x).toReal) = (u x).toReal :=
        mul_div_cancel₀ _ hvx_pos.ne'
      have hreal : (v x).toReal * f r + (mp * (u x).toReal + mn * r * (v x).toReal) ≤
          (v x).toReal * f ((u x).toReal / (v x).toReal) +
            (mp * r * (v x).toReal + mn * (u x).toReal) := by
        have heq : (v x).toReal * (f r + m * ((u x).toReal / (v x).toReal - r)) +
            (mp * r * (v x).toReal + mn * (u x).toReal) =
            (v x).toReal * f r + (mp * (u x).toReal + mn * r * (v x).toReal) := by
          linear_combination m * hdiv + ((u x).toReal - r * (v x).toReal) * hm_eq
        linarith
      have hfr : 0 ≤ f r := hg.nonneg r hr.le
      have hft : 0 ≤ f ((u x).toReal / (v x).toReal) := hg.nonneg _ ht
      have hmpr : 0 ≤ mp * r := mul_nonneg hmp hr.le
      have hmnr : 0 ≤ mn * r := mul_nonneg hmn hr.le
      have hux_top := hu_top x
      have hvx_top := hv_top x
      dsimp only [A, B]
      ennreal_to_real using hreal
  rw [efDivTerm_of_ne_zero f recTop hV0]
  have hsum : V * ENNReal.ofReal (f r) + ∑' x, A x ≤
      (∑' x, efDivTerm f recTop (u x) (v x)) + ∑' x, B x := by
    rw [← ENNReal.tsum_mul_right, ← tsum_add, ← tsum_add]
    exact tsum_le_tsum hpt
  rw [hAB] at hsum
  exact (ENNReal.add_le_add_iff_right hB_top).mp hsum

/-! ### Generalized extended `f`-divergence engine -/

/-- Generalized extended `f`-divergence of discrete distributions `p, q : PMF X`, valued in
`ℝ≥0∞`, with caller-supplied singular-mass coefficient `recTop`. See `stdEFDiv` for the standard
specialization using right limits at `0` and the exact asymptotic slope `fDivRecSlope f`. -/
noncomputable def efDiv (f : ℝ → ℝ) (recTop : ℝ≥0∞) (p q : PMF X) : ℝ≥0∞ :=
  ∑' x, efDivTerm f recTop (p x) (q x)

theorem efDiv_eq_tsum (f : ℝ → ℝ) (recTop : ℝ≥0∞) (p q : PMF X) :
    efDiv f recTop p q = ∑' x, efDivTerm f recTop (p x) (q x) := by
  unfold efDiv
  rfl

/-- Two discrete probability distributions ordered pointwise are equal. -/
private theorem pmf_eq_of_le {p q : PMF X} (hle : ∀ x, p x ≤ q x) : p = q := by
  have hdiff : ∑' x, (q x - p x) = 0 := by
    have hadd : ∑' x, p x + ∑' x, (q x - p x) = ∑' x, q x := by
      rw [← tsum_add]
      exact tsum_congr fun x => add_tsub_cancel_of_le (hle x)
    rw [p.tsum_coe, q.tsum_coe] at hadd
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hadd.trans (add_zero 1).symm)
  ext x
  exact le_antisymm (hle x) (tsub_eq_zero_iff_le.mp (tsum_eq_zero_iff.mp hdiff x))

/-- Any generator satisfying `f 1 = 0` assigns divergence `0` to identical distributions. -/
theorem efDiv_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (recTop : ℝ≥0∞) (p : PMF X) :
    efDiv f recTop p p = 0 := by
  rw [efDiv, tsum_eq_zero_iff]
  intro x
  rcases eq_or_ne (p x) 0 with hx | hx
  · simp [hx]
  · rw [efDivTerm_of_ne_zero f recTop hx,
      div_self (ENNReal.toReal_pos hx (p.apply_ne_top x)).ne', hf1, ENNReal.ofReal_zero, mul_zero]

/-- Lower bound `ENNReal.ofReal (f 1) ≤ efDiv f recTop p q` for any generalized nonnegative
convex generator `(f, recTop)` (allowing unnormalized `f 1 > 0`). -/
theorem efDiv_ge_ofReal_one {f : ℝ → ℝ} {recTop : ℝ≥0∞} (hg : IsFDivGen f recTop)
    (p q : PMF X) : ENNReal.ofReal (f 1) ≤ efDiv f recTop p q := by
  have h := efDivTerm_tsum_le hg (u := p) (v := q)
    (p.tsum_coe.trans_ne ENNReal.one_ne_top) (q.tsum_coe.trans_ne ENNReal.one_ne_top)
  simpa only [efDiv, p.tsum_coe, q.tsum_coe, efDivTerm_of_ne_zero f recTop one_ne_zero,
    ENNReal.toReal_one, div_one, one_mul] using h

/-- Definiteness for the generalized engine: if `f ≥ 0` on `[0, ∞)` vanishes only at `1`, then
`efDiv f recTop p q = 0 ↔ p = q`. -/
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
  exact (pmf_eq_of_le hle).symm

/-- Definiteness for the generalized engine under global strict convexity on `[0, ∞)` with
`f ≥ 0` and `f 1 = 0`. See `stdEFDiv_eq_zero_iff` for strict convexity at `1` alone. -/
theorem efDiv_eq_zero_iff_of_strictConvexOn {f : ℝ → ℝ} {recTop : ℝ≥0∞}
    (hf : StrictConvexOn ℝ (Set.Ici 0) f) (hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t) (hf1 : f 1 = 0)
    (p q : PMF X) : efDiv f recTop p q = 0 ↔ p = q := by
  refine efDiv_eq_zero_iff hf_nn hf1 (fun t ht hft => ?_) p q
  by_contra hne
  have hlt := hf.2 ht zero_le_one hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, hft, hf1, mul_zero, add_zero] at hlt
  exact (hf_nn _ (by linarith)).not_gt hlt

/-- Pointwise generator monotonicity for the generalized engine: if `f t ≤ c * g t` for all
`t ≥ 0` (with `0 ≤ c`) and `recF ≤ ENNReal.ofReal c * recG`, then
`efDiv f recF p q ≤ ENNReal.ofReal c * efDiv g recG p q`. -/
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

/-- Joint convexity under mixtures for the generalized engine: for any mixing distribution
`μ : PMF ι` and families `p, q : ι → PMF X`,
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

/-- Markov-kernel data processing inequality for the generalized engine: applying a shared
Markov kernel `K : X → PMF Y` cannot increase `efDiv f recTop`. -/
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

/-- Injective relabeling preserves `efDiv f recTop` for any generator `(f, recTop)`. -/
theorem efDiv_map_of_injective (f : ℝ → ℝ) (recTop : ℝ≥0∞) (p q : PMF X)
    {g : X → Y} (hg : Function.Injective g) :
    efDiv f recTop (p.map g) (q.map g) = efDiv f recTop p q := by
  have hzero (r : PMF X) (y : Y) (hy : y ∉ Set.range g) : (r.map g) y = 0 := by
    rw [_root_.PMF.apply_eq_zero_iff, _root_.PMF.support_map]
    exact fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩
  rw [efDiv, efDiv, ← hg.tsum_eq fun y hy => by_contra fun hnot => by
    exact hy (by dsimp only; rw [hzero p y hnot, hzero q y hnot, efDivTerm_zero_right, mul_zero])]
  exact tsum_congr fun x => by rw [map_apply_of_injective p hg x, map_apply_of_injective q hg x]

/-! ### Standard Csiszár `f`-divergence specialization -/

/-- Canonical asymptotic slope `f'(∞) = lim_{t → ∞} f(t) / t ∈ [0, ∞]` of a convex nonnegative
generator `f` on `[0, ∞)`, defined as the supremum of secant slopes `(f t - f 1) / (t - 1)` for
`t > 1` [PolyanskiyWu2025, §7.1, Definition 7.1, eq. (7.2), Remark 7.1;
SasonVerdu2016, §II-B, eq. (35)]. -/
noncomputable def fDivRecSlope (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ t : Set.Ioi (1 : ℝ), ENNReal.ofReal ((f t - f 1) / (t - 1))

/-- Standard admissibility predicate for a nonnegative real-valued Csiszár `f`-divergence
generator on `[0, ∞)` [PolyanskiyWu2025, §7.1, Definition 7.1, Proposition 7.2(6);
SasonVerdu2016, §II-B, Definition 3, eq. (33), Remark 1]: `f` is convex and nonnegative on
`[0, ∞)`, normalized at `1` (`f 1 = 0`), and continuous from the right at `0`
(`lim_{t → 0⁺} f(t) = f(0)`), ruling out upward jumps at `0`. -/
structure IsStdFDivGen (f : ℝ → ℝ) : Prop where
  convexOn : ConvexOn ℝ (Set.Ici 0) f
  nonneg : ∀ t, 0 ≤ t → 0 ≤ f t
  map_one : f 1 = 0
  tendsto_zero : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0))

private theorem secant_mono_Ioi_one {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) f)
    {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    (f x - f 1) / (x - 1) ≤ (f y - f 1) / (y - 1) :=
  hconv.secant_mono (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (by linarith))
    (Set.mem_Ici.mpr (by linarith)) (ne_of_gt hx) (ne_of_gt (hx.trans_le hxy)) hxy

/-- **Asymptotic slope limit** [PolyanskiyWu2025, §7.1, Definition 7.1, eq. (7.2), Remark 7.1;
SasonVerdu2016, §II-B, eq. (35)]: for any convex nonnegative `f` on `[0, ∞)`,
`ENNReal.ofReal (f t / t) → fDivRecSlope f` as `t → ∞`. -/
theorem tendsto_fDivRecSlope {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) f)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ f t) :
    Filter.Tendsto (fun t : ℝ => ENNReal.ofReal (f t / t)) Filter.atTop
      (nhds (fDivRecSlope f)) := by
  set s : ℝ → ℝ := fun t => (f t - f 1) / (t - 1)
  have hrel (t : ℝ) (ht : 1 < t) : f t / t = s t * (1 - 1 / t) + f 1 / t := by
    dsimp only [s]; field_simp [show t ≠ 0 by linarith, show t - 1 ≠ 0 by linarith]; ring
  by_cases hbdd : BddAbove (s '' Set.Ioi 1)
  · set L : ℝ := sSup (s '' Set.Ioi 1)
    have hne : (s '' Set.Ioi 1).Nonempty := ⟨s 2, 2, one_lt_two, rfl⟩
    have hs_tend : Filter.Tendsto s Filter.atTop (nhds L) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self L hε)
      refine ⟨t₀, fun t ht => ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;>
        linarith [secant_mono_Ioi_one hconv ht₀ ht, le_csSup hbdd ⟨t, ht₀.trans_le ht, rfl⟩]
    have hft_tend : Filter.Tendsto (fun t : ℝ => f t / t) Filter.atTop (nhds L) := by
      have hcomb : Filter.Tendsto (fun t : ℝ => s t * (1 - 1 / t) + f 1 / t) Filter.atTop
          (nhds (L * (1 - 0) + 0)) :=
        (hs_tend.mul (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id))).add
          (tendsto_const_nhds.div_atTop Filter.tendsto_id)
      rw [sub_zero, mul_one, add_zero] at hcomb
      exact hcomb.congr' ((Filter.eventually_gt_atTop (1 : ℝ)).mono fun t ht => (hrel t ht).symm)
    have hslope_eq : fDivRecSlope f = ENNReal.ofReal L := le_antisymm
      (iSup_le fun t => ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨t.val, t.property, rfl⟩))
      (le_of_tendsto ((ENNReal.continuous_ofReal.tendsto L).comp hs_tend)
        ((Filter.eventually_gt_atTop (1 : ℝ)).mono fun t ht =>
          le_iSup (fun x : Set.Ioi (1 : ℝ) => ENNReal.ofReal (s x.val)) ⟨t, ht⟩))
    rw [hslope_eq]
    exact (ENNReal.continuous_ofReal.tendsto L).comp hft_tend
  · have hs_top : Filter.Tendsto s Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ := not_bddAbove_iff.mp hbdd M
      exact ⟨t₀, fun t ht => hlt.le.trans (secant_mono_Ioi_one hconv ht₀ ht)⟩
    have hft_top : Filter.Tendsto (fun t : ℝ => f t / t) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_
        (Filter.Tendsto.atTop_div_const two_pos hs_top)
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
        hs_top.eventually_ge_atTop 0] with t ht2 hs0
      rw [hrel t (by linarith)]
      have hf1 : 0 ≤ f 1 / t := div_nonneg (hnn 1 zero_le_one) (by linarith)
      nlinarith [one_div_le_one_div_of_le two_pos ht2]
    have hslope_eq_top : fDivRecSlope f = ⊤ := by
      refine eq_top_iff.mpr (le_of_forall_lt fun a ha => ?_)
      obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ := not_bddAbove_iff.mp hbdd a.toReal
      refine lt_of_lt_of_le ?_
        (le_iSup (fun x : Set.Ioi (1 : ℝ) => ENNReal.ofReal (s x.val)) ⟨t₀, ht₀⟩)
      rw [← ENNReal.ofReal_toReal ha.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hlt)).mpr hlt
    rw [hslope_eq_top, ENNReal.tendsto_nhds_top_iff_nnreal]
    intro b
    filter_upwards [hft_top.eventually_gt_atTop (b : ℝ)] with t ht
    exact (ENNReal.ofReal_coe_nnreal (p := b)).symm.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt b.coe_nonneg ht)).mpr ht)

/-- Uniqueness characterization of `fDivRecSlope`: if `ENNReal.ofReal (f t / t) → r` as `t → ∞`,
then `fDivRecSlope f = r`. -/
theorem fDivRecSlope_eq_of_tendsto {f : ℝ → ℝ} {r : ℝ≥0∞} (hconv : ConvexOn ℝ (Set.Ici 0) f)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hr : Filter.Tendsto (fun t : ℝ => ENNReal.ofReal (f t / t)) Filter.atTop (nhds r)) :
    fDivRecSlope f = r :=
  tendsto_nhds_unique (tendsto_fDivRecSlope hconv hnn) hr

/-- Every standard generator `f` is admissible for the generalized engine with its exact
asymptotic slope `fDivRecSlope f`. -/
theorem IsStdFDivGen.isFDivGen {f : ℝ → ℝ} (hf : IsStdFDivGen f) :
    IsFDivGen f (fDivRecSlope f) where
  convexOn := hf.convexOn
  nonneg := hf.nonneg
  recTop_le := fun t h ht hh => by
    rcases hh.eq_or_lt with rfl | hh_pos
    · simp
    rcases eq_or_ne (fDivRecSlope f) ⊤ with htop | hfin
    · rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hh_pos).ne', add_top]
      exact le_top
    set L : ℝ := (fDivRecSlope f).toReal
    have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
    have hL_ofReal : ENNReal.ofReal L = fDivRecSlope f := ENNReal.ofReal_toReal hfin
    have hft_tend : Filter.Tendsto (fun u : ℝ => f u / u) Filter.atTop (nhds L) := by
      have h1 := (ENNReal.continuousAt_toReal hfin).tendsto.comp
        (tendsto_fDivRecSlope hf.convexOn hf.nonneg)
      refine h1.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun u hu => ?_)
      exact ENNReal.toReal_ofReal (div_nonneg (hf.nonneg u hu.le) hu.le)
    have hsec_tend : Filter.Tendsto (fun u : ℝ => (f u - f t) / (u - t)) Filter.atTop (nhds L) := by
      have hdiv_ut : Filter.Tendsto (fun u : ℝ => 1 - t / u) Filter.atTop (nhds (1 : ℝ)) := by
        simpa only [sub_zero, id_eq] using
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (a := t) Filter.tendsto_id)
      have hsub_atTop : Filter.Tendsto (fun u : ℝ => u - t) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop (-t) Filter.tendsto_id
      have hcomb : Filter.Tendsto
          (fun u : ℝ => (f u / u) / (1 - t / u) - f t / (u - t)) Filter.atTop
          (nhds (L / 1 - 0)) :=
        (hft_tend.div hdiv_ut one_ne_zero).sub (tendsto_const_nhds.div_atTop hsub_atTop)
      rw [div_one, sub_zero] at hcomb
      refine hcomb.congr' ((Filter.eventually_gt_atTop (t + 1)).mono fun u hu => ?_)
      have hu0 : u ≠ 0 := by linarith
      have hut : u - t ≠ 0 := by linarith
      field_simp [hu0, hut]
    have hle_L : (f (t + h) - f t) / h ≤ L := by
      refine ge_of_tendsto hsec_tend ((Filter.eventually_gt_atTop (t + h)).mono fun u hu => ?_)
      have hsec := hf.convexOn.secant_mono (Set.mem_Ici.mpr ht)
        (Set.mem_Ici.mpr (add_nonneg ht hh_pos.le)) (Set.mem_Ici.mpr (by linarith))
        (by linarith) (by linarith) hu.le
      simpa only [add_sub_cancel_left] using hsec
    have hsub : f (t + h) ≤ f t + L * h := by linarith [(div_le_iff₀ hh_pos).mp hle_L]
    rw [← hL_ofReal, ← ENNReal.ofReal_mul hL_nn,
      ← ENNReal.ofReal_add (hf.nonneg t ht) (mul_nonneg hL_nn hh_pos.le)]
    exact ENNReal.ofReal_le_ofReal hsub

/-- Standard extended Csiszár `f`-divergence `D_f(p ‖ q)` of discrete distributions `p, q : PMF X`,
evaluating `efDiv f (fDivRecSlope f) p q` with the canonical asymptotic slope
`f'(∞) = lim_{t → ∞} f(t) / t` on the singular mass `q x = 0` [PolyanskiyWu2025, §7.1,
Definition 7.1, eq. (7.2), Remark 7.1; SasonVerdu2016, §II-B, Definition 3, eqs. (33)–(37)]. -/
noncomputable def stdEFDiv (f : ℝ → ℝ) (p q : PMF X) : ℝ≥0∞ :=
  efDiv f (fDivRecSlope f) p q

theorem stdEFDiv_eq_efDiv (f : ℝ → ℝ) (p q : PMF X) :
    stdEFDiv f p q = efDiv f (fDivRecSlope f) p q := by
  unfold stdEFDiv
  rfl

/-- **Disjoint-support evaluation** [PolyanskiyWu2025, §7.1, Proposition 7.2(3), eq. (7.12);
SasonVerdu2016, §II-B, eq. (37)]: when `p` and `q` have disjoint supports,
`stdEFDiv f p q = ENNReal.ofReal (f 0) + fDivRecSlope f`. Together with `IsStdFDivGen.tendsto_zero`
and `tendsto_fDivRecSlope`, this certifies exact agreement with `f(0⁺) + f'(∞)` at both support
boundaries. -/
theorem stdEFDiv_of_disjoint (f : ℝ → ℝ) {p q : PMF X} (hd : Disjoint p.support q.support) :
    stdEFDiv f p q = ENNReal.ofReal (f 0) + fDivRecSlope f := by
  have hpt (x : X) :
      efDivTerm f (fDivRecSlope f) (p x) (q x) =
        q x * ENNReal.ofReal (f 0) + fDivRecSlope f * p x := by
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · simp [hqx]
    · have hpx : p x = 0 :=
        (_root_.PMF.apply_eq_zero_iff p x).mpr fun hp =>
          Set.disjoint_left.mp hd hp ((_root_.PMF.mem_support_iff q x).mpr hqx)
      simp [efDivTerm_of_ne_zero _ _ hqx, hpx]
  rw [stdEFDiv, efDiv_eq_tsum, tsum_congr hpt, tsum_add, ENNReal.tsum_mul_right,
    ENNReal.tsum_mul_left, q.tsum_coe, p.tsum_coe, one_mul, mul_one]

/-- Any standard generator assigns divergence `0` to identical distributions
[PolyanskiyWu2025, §7.1, Proposition 7.2(2); §7.2, Theorem 7.5(a)]. -/
theorem stdEFDiv_self {f : ℝ → ℝ} (hf : IsStdFDivGen f) (p : PMF X) :
    stdEFDiv f p p = 0 :=
  efDiv_self hf.map_one (fDivRecSlope f) p

/-- **Definiteness under strict convexity at `1`** [PolyanskiyWu2025, §7.2, Theorem 7.5(a),
p. 120 fn. 2; SasonVerdu2016, §II-B, Proposition 1]: if `f` is a standard generator that is
strictly convex at `1` on `(0, ∞)`, then `stdEFDiv f p q = 0 ↔ p = q`. -/
theorem stdEFDiv_eq_zero_iff {f : ℝ → ℝ} (hf : IsStdFDivGen f)
    (hstrict : ∀ s t a b : ℝ, 0 < s → 0 < t → s ≠ t → 0 < a → 0 < b → a + b = 1 →
      a * s + b * t = 1 → f 1 < a * f s + b * f t)
    (p q : PMF X) : stdEFDiv f p q = 0 ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ stdEFDiv_self hf p⟩
  have hside : (∀ s, 0 ≤ s → s < 1 → 0 < f s) ∨ (∀ t, 1 < t → 0 < f t) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨s₀, hs₀_nn, hs₀_lt, hfs₀⟩, ⟨t₀, ht₀_gt, hft₀⟩⟩ := hnot
    have hfs₀_eq : f s₀ = 0 := le_antisymm hfs₀ (hf.nonneg s₀ hs₀_nn)
    have hft₀_eq : f t₀ = 0 := le_antisymm hft₀ (hf.nonneg t₀ (by linarith))
    let s : ℝ := (s₀ + 1) / 2
    have hfs_le : f s ≤ 0 := by
      have hconv := hf.convexOn.2 hs₀_nn zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul, hfs₀_eq, hf.map_one, mul_zero, add_zero] at hconv
      simpa only [s, show (1 / 2 : ℝ) * s₀ + (1 / 2) * 1 = (s₀ + 1) / 2 by ring] using hconv
    have hfs_eq : f s = 0 := le_antisymm hfs_le (hf.nonneg s (by dsimp only [s]; linarith))
    have hden : 0 < t₀ - s := by dsimp only [s]; linarith
    have hlt := hstrict s t₀ ((t₀ - 1) / (t₀ - s)) ((1 - s) / (t₀ - s))
      (by dsimp only [s]; linarith) (by linarith) (by dsimp only [s]; linarith)
      (div_pos (by linarith) hden) (div_pos (by dsimp only [s]; linarith) hden)
      (by field_simp [hden.ne']; ring) (by field_simp [hden.ne']; ring)
    rw [hf.map_one, hfs_eq, hft₀_eq, mul_zero, mul_zero, add_zero] at hlt
    exact lt_irrefl 0 hlt
  have hterm : ∀ x, efDivTerm f (fDivRecSlope f) (p x) (q x) = 0 := tsum_eq_zero_iff.mp h
  have hle_zero (x : X) (hqx : q x ≠ 0) : f ((p x).toReal / (q x).toReal) ≤ 0 := by
    have hx := hterm x
    rw [efDivTerm_of_ne_zero _ _ hqx, mul_eq_zero] at hx
    exact ENNReal.ofReal_eq_zero.mp (hx.resolve_left hqx)
  rcases hside with hleft | hright
  · refine (pmf_eq_of_le fun x => ?_).symm
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · simp [hqx]
    · have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
      have hge1 : 1 ≤ (p x).toReal / (q x).toReal := by
        by_contra hlt
        exact (hleft _ (div_nonneg ENNReal.toReal_nonneg hq_pos.le) (not_le.mp hlt)).not_ge
          (hle_zero x hqx)
      exact (ENNReal.toReal_le_toReal (q.apply_ne_top x) (p.apply_ne_top x)).mp
        ((one_le_div hq_pos).mp hge1)
  · have hslope_ne0 : fDivRecSlope f ≠ 0 := by
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((f 2 - f 1) / (2 - 1)) := by
        rw [hf.map_one, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num, div_one]
        exact ENNReal.ofReal_pos.mpr (hright 2 one_lt_two)
      exact (hpos.trans_le
        (le_iSup (fun t : Set.Ioi (1 : ℝ) => ENNReal.ofReal ((f t.val - f 1) / (t.val - 1)))
          ⟨2, one_lt_two⟩)).ne'
    refine pmf_eq_of_le fun x => ?_
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · have hx := hterm x
      rw [hqx, efDivTerm_zero_right, mul_eq_zero] at hx
      simp [hx.resolve_left hslope_ne0]
    · have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
      have hle1 : (p x).toReal / (q x).toReal ≤ 1 := by
        by_contra hgt
        exact (hright _ (not_le.mp hgt)).not_ge (hle_zero x hqx)
      exact (ENNReal.toReal_le_toReal (p.apply_ne_top x) (q.apply_ne_top x)).mp
        ((div_le_one hq_pos).mp hle1)

/-- **Joint convexity under mixtures** for standard Csiszár `f`-divergences
[PolyanskiyWu2025, §7.2, Theorem 7.5(b)–(c)]:
`stdEFDiv f (μ.bind p) (μ.bind q) ≤ ∑' i, μ i * stdEFDiv f (p i) (q i)`. -/
theorem stdEFDiv_bind_mixture_le {f : ℝ → ℝ} (hf : IsStdFDivGen f) (μ : PMF ι)
    (p q : ι → PMF X) :
    stdEFDiv f (μ.bind p) (μ.bind q) ≤ ∑' i, μ i * stdEFDiv f (p i) (q i) :=
  efDiv_bind_mixture_le hf.isFDivGen μ p q

/-- **Markov-kernel data processing inequality** for standard Csiszár `f`-divergences
[PolyanskiyWu2025, §7.2, Theorem 7.4; Csiszar1967]: applying a shared Markov kernel `K : X → PMF Y`
cannot increase `stdEFDiv f`. -/
theorem stdEFDiv_bind_le {f : ℝ → ℝ} (hf : IsStdFDivGen f) (p q : PMF X) (K : X → PMF Y) :
    stdEFDiv f (p.bind K) (q.bind K) ≤ stdEFDiv f p q :=
  efDiv_bind_le hf.isFDivGen p q K

/-- **Deterministic post-processing** for standard Csiszár `f`-divergences [PolyanskiyWu2025,
§7.2, Theorem 7.4]: applying a deterministic map `g : X → Y` cannot increase `stdEFDiv f`. -/
theorem stdEFDiv_map_le {f : ℝ → ℝ} (hf : IsStdFDivGen f) (p q : PMF X) (g : X → Y) :
    stdEFDiv f (p.map g) (q.map g) ≤ stdEFDiv f p q := by
  simpa only [_root_.PMF.bind_pure_comp] using stdEFDiv_bind_le hf p q (_root_.PMF.pure ∘ g)

/-- **Pointwise generator monotonicity** for standard Csiszár `f`-divergences [SasonVerdu2016,
§III, eq. (84)]: if `0 ≤ c` and `f t ≤ c * g t` for all `t > 0`, then
`stdEFDiv f p q ≤ ENNReal.ofReal c * stdEFDiv g p q`. Both boundary comparisons (`f 0 ≤ c * g 0`
at `0⁺` and `fDivRecSlope f ≤ ofReal c * fDivRecSlope g` as `t → ∞`) are deduced automatically
from the standard boundary limits. -/
theorem stdEFDiv_mono_gen {f g : ℝ → ℝ} (hf : IsStdFDivGen f) (hg : IsStdFDivGen g) {c : ℝ}
    (hc : 0 ≤ c) (hfg : ∀ t, 0 < t → f t ≤ c * g t) (p q : PMF X) :
    stdEFDiv f p q ≤ ENNReal.ofReal c * stdEFDiv g p q := by
  have hfg0 : ∀ t, 0 ≤ t → f t ≤ c * g t := fun t ht => by
    rcases ht.eq_or_lt with rfl | hpos
    · exact le_of_tendsto_of_tendsto hf.tendsto_zero (hg.tendsto_zero.const_mul c)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => hfg x hx)
    · exact hfg t hpos
  have hrec : fDivRecSlope f ≤ ENNReal.ofReal c * fDivRecSlope g := by
    have hmul : Filter.Tendsto (fun t : ℝ => ENNReal.ofReal c * ENNReal.ofReal (g t / t))
        Filter.atTop (nhds (ENNReal.ofReal c * fDivRecSlope g)) :=
      ENNReal.Tendsto.const_mul (tendsto_fDivRecSlope hg.convexOn hg.nonneg)
        (Or.inr ENNReal.ofReal_ne_top)
    refine le_of_tendsto_of_tendsto (tendsto_fDivRecSlope hf.convexOn hf.nonneg) hmul ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← ENNReal.ofReal_mul hc, ← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hfg t ht) ht.le)
  exact efDiv_mono_gen hc hfg0 hrec p q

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
    have hd (x : ℝ) (hx : x ∈ interior (Set.Ici (0 : ℝ))) :
        HasDerivAt (fun y => (1 / 2 : ℝ) * y - jensenShannonGen y)
          (1 / 2 - Real.log (2 * x / (x + 1)) / (2 * Real.log 2)) x := by
      have hx0 : 0 < x := by simpa [interior_Ici] using hx
      have hlin : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * y) (1 / 2) x := by
        simpa using (hasDerivAt_id' x).const_mul (1 / 2 : ℝ)
      exact hlin.sub (hasDerivAt_jensenShannonGen hx0)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((continuousOn_const.mul continuousOn_id).sub continuousOn_jensenShannonGen)
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx0 : 0 < x := by simpa [interior_Ici] using hx
    rw [(hd x hx).deriv]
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

/-! ### Identification of total variation distance -/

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
      rw [hof, ofReal_abs_toReal_sub (p.apply_ne_top x) (q.apply_ne_top x)]
  rw [efDiv, tsum_congr hpt, ENNReal.tsum_mul_left, tsum_add, ← tsum_tsub_comm p q, ← two_mul,
    ← mul_assoc]
  have h12 : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
    rw [one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  rw [h12, one_mul]

/-- On a finite type, `efDiv tvGen (1 / 2) p q` equals `ENNReal.ofReal (dist p q)`. -/
theorem efDiv_tvGen_eq_ofReal_dist [Fintype X] (p q : PMF X) :
    efDiv tvGen (1 / 2) p q = ENNReal.ofReal (dist p q) := by
  rw [efDiv_tvGen_eq_tsum_tsub, ofReal_dist]

end Cslib.Probability.PMF
