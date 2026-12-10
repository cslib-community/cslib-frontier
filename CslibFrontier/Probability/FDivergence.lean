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
2. **Standard Csiszár `f`-divergence specialization (`fDivZeroLim`, `fDivRecSlope`,
   `IsStdFDivGen`, `stdFDivTerm`, `stdFDiv`)**: for any convex generator `f : ℝ → ℝ` on `(0, ∞)`
   with `f 1 = 0` — allowing signed generators (such as `t ↦ t * log t` or `t ↦ -log t`) as well
   as infinite boundary limits `f(0⁺) = +∞` (such as reverse KL `t - 1 - log t`, reverse `χ²`
   `(t - 1)² / t`, and perspective duals `t · f(1/t)` whenever `f'(∞) = +∞`). Both boundary
   limits `fDivZeroLim f = lim_{t → 0⁺} f(t) ∈ (-∞, +∞]` and
   `fDivRecSlope f = lim_{t → ∞} f(t) / t ∈ (-∞, +∞]` are certified in `EReal`
   (`tendsto_fDivZeroLim`, `tendsto_fDivRecSlope`), and `stdFDiv f p q : EReal` sums the raw
   signed perspective terms directly, yielding genuine Gibbs nonnegativity (`stdFDiv_nonneg`),
   affine-shift invariance (`stdFDiv_add_linear`), perspective duality (`stdFDiv_perspective`),
   disjoint-support evaluation (`stdFDiv_of_disjoint`), vanishing and strict-convexity-at-`1`
   definiteness (`stdFDiv_self`, `stdFDiv_eq_zero_iff`), joint convexity under mixtures
   (`stdFDiv_bind_mixture_le`), data processing (`stdFDiv_bind_le`, `stdFDiv_map_le`), and
   pointwise generator monotonicity (`stdFDiv_mono_gen`), matching [PolyanskiyWu2025, §7.1,
   Definition 7.1, eq. (7.2), Remark 7.1, Remark 7.3, Proposition 7.2(2)–(3), (6), eq. (7.12);
   §7.2, Theorem 7.4, Theorem 7.5(a)–(c)] and [SasonVerdu2016, §II-B, Definition 3, eqs. (33)–(37),
   Remark 1, Proposition 1; §III, eq. (84)] for discrete distributions.

## Main definitions

* `Cslib.Probability.PMF.IsFDivGen`: generalized admissibility predicate (convexity, nonnegativity
  on `[0, ∞)`, and recession slope upper bound `f (t + h) ≤ f t + recTop * h`).
* `Cslib.Probability.PMF.efDivTerm`: perspective function `(u, v) ↦ v · f(u / v)` extended by
  `recTop · u` at `v = 0`.
* `Cslib.Probability.PMF.efDiv`: generalized extended `ℝ≥0∞`-valued `f`-divergence on `PMF X`.
* `Cslib.Probability.PMF.fDivZeroLim`: canonical right limit `f(0⁺) = lim_{t → 0⁺} f(t)` valued
  in `EReal`.
* `Cslib.Probability.PMF.fDivRecSlope`: canonical asymptotic slope `f'(∞) = lim_{t → ∞} f(t) / t`
  valued in `EReal`.
* `Cslib.Probability.PMF.IsStdFDivGen`: standard Csiszár generator predicate: convex on `(0, ∞)`
  with `f 1 = 0` (no nonnegativity or finite-`f(0⁺)` restriction).
* `Cslib.Probability.PMF.stdFDivTerm`: signed `EReal`-valued perspective term with exact boundary
  conventions at `u = 0` (`fDivZeroLim f`) and `v = 0` (`fDivRecSlope f`).
* `Cslib.Probability.PMF.stdFDiv`: standard `EReal`-valued Csiszár `f`-divergence defined from
  the positive and negative parts of `stdFDivTerm f (p x) (q x)`.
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
* `Cslib.Probability.PMF.tendsto_fDivZeroLim`, `Cslib.Probability.PMF.fDivZeroLim_eq_of_tendsto`,
  `Cslib.Probability.PMF.tendsto_fDivRecSlope`, `Cslib.Probability.PMF.fDivRecSlope_eq_of_tendsto`,
  `Cslib.Probability.PMF.stdFDiv_eq_sum`, `Cslib.Probability.PMF.stdFDiv_eq_coe_efDiv`,
  `Cslib.Probability.PMF.stdFDiv_of_disjoint`:
  checked boundary correspondence at `t → 0⁺` and `t → ∞`, including the disjoint-support formula
  `stdFDiv f p q = fDivZeroLim f + fDivRecSlope f`
  [PolyanskiyWu2025, §7.1, Definition 7.1, eq. (7.2), Remark 7.1, Proposition 7.2(3), eq. (7.12);
  SasonVerdu2016, §II-B, Definition 3, eqs. (33)–(37)].
* `Cslib.Probability.PMF.stdFDiv_nonneg`, `Cslib.Probability.PMF.stdFDiv_add_linear`,
  `Cslib.Probability.PMF.stdFDiv_perspective`, `Cslib.Probability.PMF.stdFDiv_self`,
  `Cslib.Probability.PMF.stdFDiv_eq_zero_iff`: Gibbs' nonnegativity, affine-shift invariance,
  perspective duality `D_{f*}(p ‖ q) = D_f(q ‖ p)`, vanishing, and definiteness under strict
  convexity at `1` [PolyanskiyWu2025, §7.1, Remark 7.3, Proposition 7.2(2), (6); §7.2,
  Theorem 7.5(a), p. 120 fn. 2; SasonVerdu2016, §II-B, eq. (34), Remark 1, Proposition 1].
* `Cslib.Probability.PMF.stdFDiv_bind_mixture_le`,
  `Cslib.Probability.PMF.stdFDiv_bind_mixture_fin_le`: joint convexity under mixtures
  [PolyanskiyWu2025, §7.2, Theorem 7.5(b)–(c)].
* `Cslib.Probability.PMF.stdFDiv_bind_le`, `Cslib.Probability.PMF.stdFDiv_map_le`:
  Markov-kernel data processing and deterministic post-processing
  [PolyanskiyWu2025, §7.2, Theorem 7.4; Csiszar1967].
* `Cslib.Probability.PMF.stdFDiv_mono_gen`: standard pointwise generator monotonicity
  `f ≤ c · g` on `(0, ∞) ⇒ stdFDiv f ≤ c · stdFDiv g` for arbitrary signed convex generators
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

/-- Internal two-boundary nonnegative admissibility on `(0, ∞)` allowing `zeroVal = ⊤` and
`recTop = ⊤`. Unifies the countable perspective subadditivity engine for both `efDiv` (on
`[0, ∞)` with finite `f 0`) and shifted standard generators `stdFDiv` (on `(0, ∞)` with possibly
infinite `f(0⁺)`). -/
private structure IsNonnegOpenFDivGen (g : ℝ → ℝ) (zeroVal recTop : ℝ≥0∞) : Prop where
  convexOn : ConvexOn ℝ (Set.Ioi 0) g
  nonneg : ∀ t, 0 < t → 0 ≤ g t
  zeroVal_ge : ∀ r m, 0 < r → (∀ t, 0 < t → g r + m * (t - r) ≤ g t) →
    ENNReal.ofReal (g r + max (-m) 0 * r) ≤ zeroVal + ENNReal.ofReal (max m 0 * r)
  recTop_le : ∀ t h, 0 < t → 0 ≤ h →
    ENNReal.ofReal (g (t + h)) ≤ ENNReal.ofReal (g t) + recTop * ENNReal.ofReal h

/-- Internal two-boundary nonnegative perspective term allowing `zeroVal = ⊤` at `u = 0, v > 0`. -/
private noncomputable def efDivTerm₂ (g : ℝ → ℝ) (zeroVal recTop u v : ℝ≥0∞) : ℝ≥0∞ :=
  open Classical in
  if v = 0 then recTop * u
  else if u = 0 then zeroVal * v
  else v * ENNReal.ofReal (g (u.toReal / v.toReal))

private theorem efDivTerm₂_zero_right (g : ℝ → ℝ) (zeroVal recTop u : ℝ≥0∞) :
    efDivTerm₂ g zeroVal recTop u 0 = recTop * u := by
  classical
  simp [efDivTerm₂]

private theorem efDivTerm₂_zero_left (g : ℝ → ℝ) (zeroVal recTop : ℝ≥0∞) {v : ℝ≥0∞}
    (hv : v ≠ 0) : efDivTerm₂ g zeroVal recTop 0 v = zeroVal * v := by
  classical
  simp [efDivTerm₂, hv]

private theorem efDivTerm₂_of_ne_zero (g : ℝ → ℝ) (zeroVal recTop : ℝ≥0∞) {u v : ℝ≥0∞}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    efDivTerm₂ g zeroVal recTop u v = v * ENNReal.ofReal (g (u.toReal / v.toReal)) := by
  classical
  simp [efDivTerm₂, hu, hv]

private theorem efDivTerm₂_mul_right (g : ℝ → ℝ) (zeroVal recTop u v : ℝ≥0∞) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) :
    efDivTerm₂ g zeroVal recTop (u * c) (v * c) = c * efDivTerm₂ g zeroVal recTop u v := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp [efDivTerm₂_zero_right]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp only [zero_mul, efDivTerm₂_zero_right]; ring
  rcases eq_or_ne u 0 with rfl | hu0
  · simp only [zero_mul, efDivTerm₂_zero_left _ _ _ (mul_ne_zero hv0 hc0),
      efDivTerm₂_zero_left _ _ _ hv0]; ring
  rw [efDivTerm₂_of_ne_zero _ _ _ (mul_ne_zero hu0 hc0) (mul_ne_zero hv0 hc0),
    efDivTerm₂_of_ne_zero _ _ _ hu0 hv0, ENNReal.toReal_mul, ENNReal.toReal_mul,
    mul_div_mul_right _ _ (ENNReal.toReal_pos hc0 hc).ne']
  ring

/-- A convex function on `(0, ∞)` admits a supporting affine minorant at every point `r > 0`,
given explicitly by its right derivative `derivWithin f (Set.Ioi r) r`. -/
private theorem subgradient_Ioi {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) f)
    {r : ℝ} (hr : 0 < r) :
    ∀ t, 0 < t → f r + derivWithin f (Set.Ioi r) r * (t - r) ≤ f t := by
  have hr_int : r ∈ interior (Set.Ioi (0 : ℝ)) := by simpa [interior_Ioi] using hr
  intro t ht
  rcases lt_trichotomy t r with hlt | rfl | hgt
  · have hm := (hconv.slope_le_leftDeriv_of_mem_interior ht hr_int hlt).trans
      (hconv.leftDeriv_le_rightDeriv_of_mem_interior hr_int)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hm
    linarith
  · simp
  · have hm := hconv.rightDeriv_le_slope_of_mem_interior hr_int ht hgt
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hm
    linarith

/-- Unified countable joint subadditivity of the two-boundary nonnegative perspective function. -/
private theorem efDivTerm₂_tsum_le {g : ℝ → ℝ} {zeroVal recTop : ℝ≥0∞}
    (hg : IsNonnegOpenFDivGen g zeroVal recTop) {u v : X → ℝ≥0∞}
    (hU : ∑' x, u x ≠ ⊤) (hV : ∑' x, v x ≠ ⊤) :
    efDivTerm₂ g zeroVal recTop (∑' x, u x) (∑' x, v x) ≤
      ∑' x, efDivTerm₂ g zeroVal recTop (u x) (v x) := by
  set U : ℝ≥0∞ := ∑' x, u x
  set V : ℝ≥0∞ := ∑' x, v x
  rcases eq_or_ne V 0 with hV0 | hV0
  · have hv0 : ∀ x, v x = 0 := tsum_eq_zero_iff.mp hV0
    simp only [hV0, hv0, efDivTerm₂_zero_right, ENNReal.tsum_mul_left]
    exact le_rfl
  rcases eq_or_ne U 0 with hU0 | hU0
  · have hu0 : ∀ x, u x = 0 := tsum_eq_zero_iff.mp hU0
    rw [hU0, efDivTerm₂_zero_left g zeroVal recTop hV0, ← ENNReal.tsum_mul_left]
    refine le_of_eq (tsum_congr fun x => ?_)
    rcases eq_or_ne (v x) 0 with hvx | hvx
    · simp [hu0 x, hvx, efDivTerm₂_zero_right]
    · simp [efDivTerm₂_zero_left g zeroVal recTop hvx, hu0 x]
  have hu_top (x : X) : u x ≠ ⊤ := ne_top_of_le_ne_top hU (le_tsum u x)
  have hv_top (x : X) : v x ≠ ⊤ := ne_top_of_le_ne_top hV (le_tsum v x)
  set r : ℝ := U.toReal / V.toReal
  have hUpos : 0 < U.toReal := ENNReal.toReal_pos hU0 hU
  have hVpos : 0 < V.toReal := ENNReal.toReal_pos hV0 hV
  have hr : 0 < r := div_pos hUpos hVpos
  set m : ℝ := derivWithin g (Set.Ioi r) r
  have hm : ∀ t, 0 < t → g r + m * (t - r) ≤ g t := subgradient_Ioi hg.convexOn hr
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
      have hrec := hg.recTop_le r 1 hr zero_le_one
      rw [ENNReal.ofReal_one, mul_one] at hrec
      have hmp_eq : mp = m := max_eq_left h.le
      have hle : ENNReal.ofReal (g r) + ENNReal.ofReal mp ≤ ENNReal.ofReal (g r) + recTop := by
        rw [← ENNReal.ofReal_add (hg.nonneg r hr) hmp]
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hrec
      exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle
  have hcancel (c : ℝ) (hc : 0 ≤ c) : ENNReal.ofReal (c * r) * V = ENNReal.ofReal c * U := by
    ennreal_to_real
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
  have hpt (x : X) :
      v x * ENNReal.ofReal (g r) + A x ≤ efDivTerm₂ g zeroVal recTop (u x) (v x) + B x := by
    rcases eq_or_ne (v x) 0 with hvx | hvx
    · simp only [A, B, hvx, zero_mul, mul_zero, zero_add, add_zero, efDivTerm₂_zero_right]
      exact (mul_le_mul_left hmp_rec (u x)).trans le_self_add
    · rcases eq_or_ne (u x) 0 with hux | hux
      · simp only [A, B, hux, mul_zero, zero_add, add_zero, efDivTerm₂_zero_left _ _ _ hvx]
        have hmul := mul_le_mul_right (hg.zeroVal_ge r m hr hm) (v x)
        rw [ENNReal.ofReal_add (hg.nonneg r hr) (mul_nonneg hmn hr.le), mul_add, mul_add] at hmul
        simpa only [mul_comm (v x)] using hmul
      · rw [efDivTerm₂_of_ne_zero g zeroVal recTop hux hvx]
        have hux_pos : 0 < (u x).toReal := ENNReal.toReal_pos hux (hu_top x)
        have hvx_pos : 0 < (v x).toReal := ENNReal.toReal_pos hvx (hv_top x)
        have ht : 0 < (u x).toReal / (v x).toReal := div_pos hux_pos hvx_pos
        have hmul := mul_le_mul_of_nonneg_left (hm _ ht) hvx_pos.le
        have hdiv : (v x).toReal * ((u x).toReal / (v x).toReal) = (u x).toReal :=
          mul_div_cancel₀ _ hvx_pos.ne'
        have hreal : (v x).toReal * g r + (mp * (u x).toReal + mn * r * (v x).toReal) ≤
            (v x).toReal * g ((u x).toReal / (v x).toReal) +
              (mp * r * (v x).toReal + mn * (u x).toReal) := by
          have heq : (v x).toReal * (g r + m * ((u x).toReal / (v x).toReal - r)) +
              (mp * r * (v x).toReal + mn * (u x).toReal) =
              (v x).toReal * g r + (mp * (u x).toReal + mn * r * (v x).toReal) := by
            linear_combination m * hdiv + ((u x).toReal - r * (v x).toReal) * hm_eq
          linarith
        have hgr : 0 ≤ g r := hg.nonneg r hr
        have hgt : 0 ≤ g ((u x).toReal / (v x).toReal) := hg.nonneg _ ht
        have hmpr : 0 ≤ mp * r := mul_nonneg hmp hr.le
        have hmnr : 0 ≤ mn * r := mul_nonneg hmn hr.le
        have hux_top := hu_top x
        have hvx_top := hv_top x
        dsimp only [A, B]
        ennreal_to_real using hreal
  rw [efDivTerm₂_of_ne_zero g zeroVal recTop hU0 hV0]
  have hsum : V * ENNReal.ofReal (g r) + ∑' x, A x ≤
      (∑' x, efDivTerm₂ g zeroVal recTop (u x) (v x)) + ∑' x, B x := by
    rw [← ENNReal.tsum_mul_right, ← tsum_add, ← tsum_add]
    exact tsum_le_tsum hpt
  rw [hAB] at hsum
  exact (ENNReal.add_le_add_iff_right hB_top).mp hsum

private theorem efDiv₂_bind_mixture_le {g : ℝ → ℝ} {zeroVal recTop : ℝ≥0∞}
    (hg : IsNonnegOpenFDivGen g zeroVal recTop) (μ : PMF ι) (p q : ι → PMF X) :
    ∑' x, efDivTerm₂ g zeroVal recTop ((μ.bind p) x) ((μ.bind q) x) ≤
      ∑' i, μ i * ∑' x, efDivTerm₂ g zeroVal recTop (p i x) (q i x) := by
  have hpt (x : X) :
      efDivTerm₂ g zeroVal recTop ((μ.bind p) x) ((μ.bind q) x) ≤
        ∑' i, μ i * efDivTerm₂ g zeroVal recTop (p i x) (q i x) := by
    have hp_ne : ∑' i, μ i * p i x ≠ ⊤ := _root_.PMF.bind_apply μ p x ▸ (μ.bind p).apply_ne_top x
    have hq_ne : ∑' i, μ i * q i x ≠ ⊤ := _root_.PMF.bind_apply μ q x ▸ (μ.bind q).apply_ne_top x
    calc efDivTerm₂ g zeroVal recTop ((μ.bind p) x) ((μ.bind q) x)
        = efDivTerm₂ g zeroVal recTop (∑' i, μ i * p i x) (∑' i, μ i * q i x) := by
          simp only [_root_.PMF.bind_apply]
      _ ≤ ∑' i, efDivTerm₂ g zeroVal recTop (μ i * p i x) (μ i * q i x) :=
          efDivTerm₂_tsum_le hg hp_ne hq_ne
      _ = ∑' i, μ i * efDivTerm₂ g zeroVal recTop (p i x) (q i x) := tsum_congr fun i => by
          rw [mul_comm (μ i) (p i x), mul_comm (μ i) (q i x),
            efDivTerm₂_mul_right g zeroVal recTop (p i x) (q i x) (μ.apply_ne_top i)]
  calc ∑' x, efDivTerm₂ g zeroVal recTop ((μ.bind p) x) ((μ.bind q) x)
      ≤ ∑' x, ∑' i, μ i * efDivTerm₂ g zeroVal recTop (p i x) (q i x) := tsum_le_tsum hpt
    _ = ∑' i, ∑' x, μ i * efDivTerm₂ g zeroVal recTop (p i x) (q i x) := tsum_comm
    _ = ∑' i, μ i * ∑' x, efDivTerm₂ g zeroVal recTop (p i x) (q i x) :=
        tsum_congr fun i => ENNReal.tsum_mul_left

private theorem efDiv₂_bind_le {g : ℝ → ℝ} {zeroVal recTop : ℝ≥0∞}
    (hg : IsNonnegOpenFDivGen g zeroVal recTop) (p q : PMF X) (K : X → PMF Y) :
    ∑' y, efDivTerm₂ g zeroVal recTop ((p.bind K) y) ((q.bind K) y) ≤
      ∑' x, efDivTerm₂ g zeroVal recTop (p x) (q x) := by
  have hpt (y : Y) :
      efDivTerm₂ g zeroVal recTop ((p.bind K) y) ((q.bind K) y) ≤
        ∑' x, K x y * efDivTerm₂ g zeroVal recTop (p x) (q x) := by
    have hp_ne : ∑' x, p x * K x y ≠ ⊤ := _root_.PMF.bind_apply p K y ▸ (p.bind K).apply_ne_top y
    have hq_ne : ∑' x, q x * K x y ≠ ⊤ := _root_.PMF.bind_apply q K y ▸ (q.bind K).apply_ne_top y
    calc efDivTerm₂ g zeroVal recTop ((p.bind K) y) ((q.bind K) y)
        = efDivTerm₂ g zeroVal recTop (∑' x, p x * K x y) (∑' x, q x * K x y) := by
          simp only [_root_.PMF.bind_apply]
      _ ≤ ∑' x, efDivTerm₂ g zeroVal recTop (p x * K x y) (q x * K x y) :=
          efDivTerm₂_tsum_le hg hp_ne hq_ne
      _ = ∑' x, K x y * efDivTerm₂ g zeroVal recTop (p x) (q x) := tsum_congr fun x =>
          efDivTerm₂_mul_right g zeroVal recTop (p x) (q x) ((K x).apply_ne_top y)
  calc ∑' y, efDivTerm₂ g zeroVal recTop ((p.bind K) y) ((q.bind K) y)
      ≤ ∑' y, ∑' x, K x y * efDivTerm₂ g zeroVal recTop (p x) (q x) := tsum_le_tsum hpt
    _ = ∑' x, ∑' y, K x y * efDivTerm₂ g zeroVal recTop (p x) (q x) := tsum_comm
    _ = ∑' x, efDivTerm₂ g zeroVal recTop (p x) (q x) :=
        tsum_congr fun x => by rw [ENNReal.tsum_mul_right, (K x).tsum_coe, one_mul]

private theorem efDivTerm_eq_efDivTerm₂ (f : ℝ → ℝ) (recTop u v : ℝ≥0∞) :
    efDivTerm f recTop u v = efDivTerm₂ f (ENNReal.ofReal (f 0)) recTop u v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [efDivTerm₂_zero_right]
  · rcases eq_or_ne u 0 with rfl | hu
    · simp [efDivTerm_of_ne_zero _ _ hv, efDivTerm₂_zero_left _ _ _ hv, mul_comm]
    · rw [efDivTerm_of_ne_zero _ _ hv, efDivTerm₂_of_ne_zero _ _ _ hu hv]

private theorem IsFDivGen.toOpen {f : ℝ → ℝ} {recTop : ℝ≥0∞} (hg : IsFDivGen f recTop) :
    IsNonnegOpenFDivGen f (ENNReal.ofReal (f 0)) recTop where
  convexOn := hg.convexOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  nonneg := fun t ht => hg.nonneg t ht.le
  zeroVal_ge := fun r m hr hm => by
    have hlim_le : f r - m * r ≤ f 0 := by
      have h1 : Filter.Tendsto (fun t : ℝ => f r + m * (t - r))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (f r + m * (0 - r))) :=
        (((continuous_id.sub continuous_const).const_mul m).const_add
          (f r)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Filter.Tendsto (fun t : ℝ => (1 - t) * f 0 + t * f 1)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - 0) * f 0 + 0 * f 1)) :=
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
          f r + m * (t - r) ≤ (1 - t) * f 0 + t * f 1 := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have hcv := hg.convexOn.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one)
          (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hcv
        exact (hm t ht.1).trans hcv
      have hle := le_of_tendsto_of_tendsto h1 h2 hev
      linarith
    have hm_eq : m = max m 0 - max (-m) 0 := by
      rcases le_or_gt 0 m with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h.le, max_eq_left (by linarith)]; ring
    rw [← ENNReal.ofReal_add (hg.nonneg 0 le_rfl) (mul_nonneg (le_max_right m 0) hr.le)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  recTop_le := fun t h ht hh => hg.recTop_le t h ht.le hh

/-- **Countable joint subadditivity of the perspective function**: for any admissible generator
`(f, recTop)` and finite-sum nonnegative weight functions `u, v : X → ℝ≥0∞`,
`efDivTerm f recTop (∑' x, u x) (∑' x, v x) ≤ ∑' x, efDivTerm f recTop (u x) (v x)`. -/
theorem efDivTerm_tsum_le {f : ℝ → ℝ} {recTop : ℝ≥0∞} (hg : IsFDivGen f recTop)
    {u v : X → ℝ≥0∞} (hU : ∑' x, u x ≠ ⊤) (hV : ∑' x, v x ≠ ⊤) :
    efDivTerm f recTop (∑' x, u x) (∑' x, v x) ≤ ∑' x, efDivTerm f recTop (u x) (v x) := by
  simp_rw [efDivTerm_eq_efDivTerm₂]
  exact efDivTerm₂_tsum_le hg.toOpen hU hV

/-! ### Generalized extended `f`-divergence engine -/

/-- Generalized extended `f`-divergence of discrete distributions `p, q : PMF X`, valued in
`ℝ≥0∞`, with caller-supplied singular-mass coefficient `recTop`. See `stdFDiv` for the standard
specialization over arbitrary convex generators on `(0, ∞)` with `f 1 = 0`. -/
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
    ennreal_to_real
    exact (div_eq_one_iff_eq (ENNReal.toReal_pos hqx (q.apply_ne_top x)).ne').mp hdiv1
  have hle : ∀ x, q x ≤ p x := fun x => by
    rcases eq_or_ne (q x) 0 with hq0 | hq0
    · simp [hq0]
    · exact (hsupp x hq0).ge
  exact (pmf_eq_of_le hle).symm

/-- Definiteness for the generalized engine under global strict convexity on `[0, ∞)` with
`f ≥ 0` and `f 1 = 0`. See `stdFDiv_eq_zero_iff` for strict convexity at `1` alone. -/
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
  simp only [efDiv, efDivTerm_eq_efDivTerm₂]
  exact efDiv₂_bind_mixture_le hg.toOpen μ p q

/-- Markov-kernel data processing inequality for the generalized engine: applying a shared
Markov kernel `K : X → PMF Y` cannot increase `efDiv f recTop`. -/
theorem efDiv_bind_le {f : ℝ → ℝ} {recTop : ℝ≥0∞} (hg : IsFDivGen f recTop)
    (p q : PMF X) (K : X → PMF Y) :
    efDiv f recTop (p.bind K) (q.bind K) ≤ efDiv f recTop p q := by
  simp only [efDiv, efDivTerm_eq_efDivTerm₂]
  exact efDiv₂_bind_le hg.toOpen p q K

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

/-- Canonical right limit `f(0⁺) = lim_{t → 0⁺} f(t) ∈ (-∞, +∞]` of a convex generator `f` on
`(0, ∞)`, defined via the supremum of reversed secant slopes `(f t - f 1) / (1 - t)` on `(0, 1)`
[PolyanskiyWu2025, §7.1, Definition 7.1, Remark 7.1; SasonVerdu2016, §II-B, Definition 3,
eq. (33)]. -/
noncomputable def fDivZeroLim (f : ℝ → ℝ) : EReal :=
  (f 1 : EReal) + ⨆ t : Set.Ioo (0 : ℝ) 1, (((f t - f 1) / (1 - t) : ℝ) : EReal)

/-- Canonical asymptotic slope `f'(∞) = lim_{t → ∞} f(t) / t ∈ (-∞, +∞]` of a convex generator
`f` on `(0, ∞)`, defined as the supremum of secant slopes `(f t - f 1) / (t - 1)` for `t > 1`
[PolyanskiyWu2025, §7.1, Definition 7.1, eq. (7.2), Remark 7.1;
SasonVerdu2016, §II-B, eq. (35)]. -/
noncomputable def fDivRecSlope (f : ℝ → ℝ) : EReal :=
  ⨆ t : Set.Ioi (1 : ℝ), (((f t - f 1) / (t - 1) : ℝ) : EReal)

/-- Standard admissibility predicate for a Csiszár `f`-divergence generator on `(0, ∞)`
[PolyanskiyWu2025, §7.1, Definition 7.1; SasonVerdu2016, §II-B, Definition 3, Proposition 1]:
`f` is convex on `(0, ∞)` and normalized at `1` (`f 1 = 0`). Neither nonnegativity of `f` nor
finiteness of `f(0⁺)` is assumed. -/
structure IsStdFDivGen (f : ℝ → ℝ) : Prop where
  convexOn : ConvexOn ℝ (Set.Ioi 0) f
  map_one : f 1 = 0

private theorem ereal_iSup_eq_coe_of_bddAbove {α : Type*} [Nonempty α] {g : α → ℝ}
    (hbdd : BddAbove (Set.range g)) :
    (⨆ a : α, (g a : EReal)) = ((sSup (Set.range g) : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun a => EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨a, rfl⟩)) ?_
  match hS : (⨆ a : α, (g a : EReal)) with
  | ⊥ =>
      obtain ⟨a₀⟩ := ‹Nonempty α›
      exact absurd (hS ▸ le_iSup (fun a => (g a : EReal)) a₀) (not_le.mpr (EReal.bot_lt_coe _))
  | ⊤ => exact le_top
  | (r : ℝ) =>
      obtain ⟨a₀⟩ := ‹Nonempty α›
      refine EReal.coe_le_coe_iff.mpr (csSup_le ⟨g a₀, a₀, rfl⟩ fun _ ⟨a, ha⟩ => ?_)
      rw [← ha]
      have hle := le_iSup (fun b => (g b : EReal)) a
      rw [hS] at hle
      exact EReal.coe_le_coe_iff.mp hle

private theorem ereal_iSup_eq_top_of_not_bddAbove {α : Type*} [Nonempty α] {g : α → ℝ}
    (hnb : ¬ BddAbove (Set.range g)) : (⨆ a : α, (g a : EReal)) = ⊤ := by
  match hS : (⨆ a : α, (g a : EReal)) with
  | ⊥ =>
      obtain ⟨a₀⟩ := ‹Nonempty α›
      exact absurd (hS ▸ le_iSup (fun a => (g a : EReal)) a₀) (not_le.mpr (EReal.bot_lt_coe _))
  | ⊤ => rfl
  | (r : ℝ) =>
      obtain ⟨_, ⟨a, rfl⟩, hlt⟩ := not_bddAbove_iff.mp hnb r
      have hle := EReal.coe_le_coe_iff.mp (hS ▸ le_iSup (fun b => (g b : EReal)) a)
      linarith

private theorem secant_mono_Ioi_one {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) f)
    {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    (f x - f 1) / (x - 1) ≤ (f y - f 1) / (y - 1) :=
  hconv.secant_mono (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by linarith))
    (Set.mem_Ioi.mpr (by linarith)) (ne_of_gt hx) (ne_of_gt (hx.trans_le hxy)) hxy

private theorem rev_secant_anti_Ioo {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) f)
    {x y : ℝ} (hx : 0 < x) (hy : y < 1) (hxy : x ≤ y) :
    (f y - f 1) / (1 - y) ≤ (f x - f 1) / (1 - x) := by
  have hsec := hconv.secant_mono (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr hx)
    (Set.mem_Ioi.mpr (hx.trans_le hxy)) (by linarith) (by linarith) hxy
  have hx' : (f x - f 1) / (1 - x) = -((f x - f 1) / (x - 1)) := by
    rw [← div_neg, neg_sub]
  have hy' : (f y - f 1) / (1 - y) = -((f y - f 1) / (y - 1)) := by
    rw [← div_neg, neg_sub]
  linarith

/-- **Right limit at `0⁺`** [PolyanskiyWu2025, §7.1, Definition 7.1, Remark 7.1;
SasonVerdu2016, §II-B, Definition 3, eq. (33)]: for any convex `f` on `(0, ∞)`,
`(f t : EReal) → fDivZeroLim f` as `t → 0⁺`. -/
theorem tendsto_fDivZeroLim {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) f) :
    Filter.Tendsto (fun t : ℝ => (f t : EReal)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fDivZeroLim f)) := by
  set q : Set.Ioo (0 : ℝ) 1 → ℝ := fun t => (f t.val - f 1) / (1 - t.val)
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have hrel (t : ℝ) (ht : t < 1) : f t = f 1 + (1 - t) * ((f t - f 1) / (1 - t)) := by
    field_simp [show 1 - t ≠ 0 by linarith]; ring
  by_cases hbdd : BddAbove (Set.range q)
  · set M : ℝ := sSup (Set.range q)
    have hq_tend : Filter.Tendsto (fun t : ℝ => (f t - f 1) / (1 - t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds M) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨_, ⟨t₀, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup (Set.range_nonempty q) (sub_lt_self M hε)
      filter_upwards [Ioo_mem_nhdsGT t₀.property.1] with t ht
      have ht1 : t < 1 := ht.2.trans t₀.property.2
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [rev_secant_anti_Ioo hconv ht.1 t₀.property.2 ht.2.le]
      · linarith [le_csSup hbdd ⟨⟨t, ht.1, ht1⟩, rfl⟩]
    have hf_tend : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 1 + M)) := by
      have h1 : Filter.Tendsto (fun t : ℝ => 1 - t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hcomb : Filter.Tendsto (fun t : ℝ => f 1 + (1 - t) * ((f t - f 1) / (1 - t)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 1 + (1 - 0) * M)) :=
        tendsto_const_nhds.add (h1.mul hq_tend)
      rw [sub_zero, one_mul] at hcomb
      exact hcomb.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht => (hrel t ht.2).symm)
    have hlim_eq : fDivZeroLim f = ((f 1 + M : ℝ) : EReal) := by
      rw [fDivZeroLim, ereal_iSup_eq_coe_of_bddAbove hbdd, EReal.coe_add]
    rw [hlim_eq]
    exact EReal.tendsto_coe.mpr hf_tend
  · have hlim_top : fDivZeroLim f = ⊤ := by
      rw [fDivZeroLim, ereal_iSup_eq_top_of_not_bddAbove hbdd,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    rw [hlim_top, EReal.tendsto_nhds_top_iff_real]
    intro B
    set B' : ℝ := max 0 (2 * (B - f 1))
    obtain ⟨_, ⟨t₀, rfl⟩, hlt⟩ := not_bddAbove_iff.mp hbdd B'
    have hmin : 0 < min t₀.val (1 / 2) := lt_min t₀.property.1 (by norm_num)
    filter_upwards [Ioo_mem_nhdsGT hmin] with t ht
    have ht_t0 : t ≤ t₀.val := (ht.2.trans_le (min_le_left _ _)).le
    have ht_half : t ≤ 1 / 2 := (ht.2.trans_le (min_le_right _ _)).le
    have hqt : B' < (f t - f 1) / (1 - t) :=
      hlt.trans_le (rev_secant_anti_Ioo hconv ht.1 t₀.property.2 ht_t0)
    have hB'0 : 0 ≤ B' := le_max_left _ _
    have hB'1 : 2 * (B - f 1) ≤ B' := le_max_right _ _
    have hft : B < f t := by
      rw [hrel t (by linarith)]
      nlinarith
    exact EReal.coe_lt_coe_iff.mpr hft

/-- Uniqueness characterization of `fDivZeroLim`: if `(f t : EReal) → r` as `t → 0⁺`, then
`fDivZeroLim f = r`. -/
theorem fDivZeroLim_eq_of_tendsto {f : ℝ → ℝ} {r : EReal} (hconv : ConvexOn ℝ (Set.Ioi 0) f)
    (hr : Filter.Tendsto (fun t : ℝ => (f t : EReal)) (nhdsWithin 0 (Set.Ioi 0)) (nhds r)) :
    fDivZeroLim f = r :=
  tendsto_nhds_unique (tendsto_fDivZeroLim hconv) hr

/-- **Asymptotic slope limit** [PolyanskiyWu2025, §7.1, Definition 7.1, eq. (7.2), Remark 7.1;
SasonVerdu2016, §II-B, eq. (35)]: for any convex `f` on `(0, ∞)`,
`((f t / t : ℝ) : EReal) → fDivRecSlope f` as `t → ∞`. -/
theorem tendsto_fDivRecSlope {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) f) :
    Filter.Tendsto (fun t : ℝ => ((f t / t : ℝ) : EReal)) Filter.atTop
      (nhds (fDivRecSlope f)) := by
  set s : Set.Ioi (1 : ℝ) → ℝ := fun t => (f t.val - f 1) / (t.val - 1)
  have : Nonempty (Set.Ioi (1 : ℝ)) := ⟨⟨2, one_lt_two⟩⟩
  have hrel (t : ℝ) (ht : 1 < t) : f t / t = ((f t - f 1) / (t - 1)) * (1 - 1 / t) + f 1 / t := by
    field_simp [show t ≠ 0 by linarith, show t - 1 ≠ 0 by linarith]; ring
  by_cases hbdd : BddAbove (Set.range s)
  · set L : ℝ := sSup (Set.range s)
    have hs_tend : Filter.Tendsto (fun t : ℝ => (f t - f 1) / (t - 1)) Filter.atTop (nhds L) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨_, ⟨t₀, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup (Set.range_nonempty s) (sub_lt_self L hε)
      refine ⟨t₀.val, fun t ht => ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;>
        linarith [secant_mono_Ioi_one hconv t₀.property ht,
          le_csSup hbdd ⟨⟨t, t₀.property.trans_le ht⟩, rfl⟩]
    have hft_tend : Filter.Tendsto (fun t : ℝ => f t / t) Filter.atTop (nhds L) := by
      have hcomb : Filter.Tendsto
          (fun t : ℝ => ((f t - f 1) / (t - 1)) * (1 - 1 / t) + f 1 / t) Filter.atTop
          (nhds (L * (1 - 0) + 0)) :=
        (hs_tend.mul (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id))).add
          (tendsto_const_nhds.div_atTop Filter.tendsto_id)
      rw [sub_zero, mul_one, add_zero] at hcomb
      exact hcomb.congr' ((Filter.eventually_gt_atTop (1 : ℝ)).mono fun t ht => (hrel t ht).symm)
    have hslope_eq : fDivRecSlope f = (L : EReal) := ereal_iSup_eq_coe_of_bddAbove hbdd
    rw [hslope_eq]
    exact EReal.tendsto_coe.mpr hft_tend
  · have hslope_top : fDivRecSlope f = ⊤ := ereal_iSup_eq_top_of_not_bddAbove hbdd
    rw [hslope_top, EReal.tendsto_nhds_top_iff_real]
    intro B
    set B' : ℝ := max 0 (2 * (B + |f 1| / 2))
    obtain ⟨_, ⟨t₀, rfl⟩, hlt⟩ := not_bddAbove_iff.mp hbdd B'
    filter_upwards [Filter.eventually_ge_atTop (max t₀.val 2)] with t ht
    have ht_t0 : t₀.val ≤ t := (le_max_left _ _).trans ht
    have ht2 : 2 ≤ t := (le_max_right _ _).trans ht
    have hst : B' < (f t - f 1) / (t - 1) :=
      hlt.trans_le (secant_mono_Ioi_one hconv t₀.property ht_t0)
    have hB'0 : 0 ≤ B' := le_max_left _ _
    have hB'1 : 2 * (B + |f 1| / 2) ≤ B' := le_max_right _ _
    have hf1_lb : -(|f 1| / 2) ≤ f 1 / t := by
      have h1 : -|f 1| ≤ f 1 := neg_abs_le (f 1)
      have h2 : |f 1| / t ≤ |f 1| / 2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) two_pos ht2
      have h3 : -(|f 1| / t) ≤ f 1 / t := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right h1 (by linarith)
      linarith
    have hft : B < f t / t := by
      rw [hrel t (by linarith)]
      have hinv : 1 / t ≤ 1 / 2 := one_div_le_one_div_of_le two_pos ht2
      nlinarith
    exact EReal.coe_lt_coe_iff.mpr hft

/-- Uniqueness characterization of `fDivRecSlope`: if `((f t / t : ℝ) : EReal) → r` as `t → ∞`,
then `fDivRecSlope f = r`. -/
theorem fDivRecSlope_eq_of_tendsto {f : ℝ → ℝ} {r : EReal} (hconv : ConvexOn ℝ (Set.Ioi 0) f)
    (hr : Filter.Tendsto (fun t : ℝ => ((f t / t : ℝ) : EReal)) Filter.atTop (nhds r)) :
    fDivRecSlope f = r :=
  tendsto_nhds_unique (tendsto_fDivRecSlope hconv) hr

/-- Affine-shift transformation of `IsStdFDivGen`: adding `c * (t - 1)` preserves convexity on
`(0, ∞)` and normalization at `1`. -/
theorem IsStdFDivGen.add_linear {f : ℝ → ℝ} (hf : IsStdFDivGen f) (c : ℝ) :
    IsStdFDivGen (fun t => f t + c * (t - 1)) where
  convexOn := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hcv := hf.convexOn.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hcv ⊢
    have hlin : a * (c * (x - 1)) + b * (c * (y - 1)) = c * (a * x + b * y - 1) := by
      linear_combination -c * hab
    linarith
  map_one := by simp [hf.map_one]

/-- Perspective-dual transformation of `IsStdFDivGen` [PolyanskiyWu2025, §7.1, Remark 7.3;
SasonVerdu2016, §II-B, eq. (34)]: `f*(t) = t * f(1 / t)` is convex on `(0, ∞)` with `f*(1) = 0`. -/
theorem IsStdFDivGen.perspective {f : ℝ → ℝ} (hf : IsStdFDivGen f) :
    IsStdFDivGen (fun t => t * f (1 / t)) where
  convexOn := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    have hz : 0 < a * x + b * y := by
      rcases ha.eq_or_lt with rfl | ha'
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul]; exact hy0
      · nlinarith [mul_nonneg hb hy0.le]
    have hcomb : (a * x / (a * x + b * y)) * (1 / x) + (b * y / (a * x + b * y)) * (1 / y) =
        1 / (a * x + b * y) := by
      have h1 : a * x / (a * x + b * y) * (1 / x) = a / (a * x + b * y) := by
        field_simp [hx0.ne', hz.ne']
      have h2 : b * y / (a * x + b * y) * (1 / y) = b / (a * x + b * y) := by
        field_simp [hy0.ne', hz.ne']
      rw [h1, h2, ← add_div, hab]
    have hcv := hf.convexOn.2 (Set.mem_Ioi.mpr (one_div_pos.mpr hx0))
      (Set.mem_Ioi.mpr (one_div_pos.mpr hy0))
      (div_nonneg (mul_nonneg ha hx0.le) hz.le)
      (div_nonneg (mul_nonneg hb hy0.le) hz.le)
      (by rw [← add_div, div_self hz.ne'])
    simp only [smul_eq_mul, hcomb] at hcv ⊢
    have hmul := mul_le_mul_of_nonneg_left hcv hz.le
    have hrhs : (a * x + b * y) *
        (a * x / (a * x + b * y) * f (1 / x) + b * y / (a * x + b * y) * f (1 / y)) =
        a * (x * f (1 / x)) + b * (y * f (1 / y)) := by
      field_simp [hz.ne']
    linarith
  map_one := by simp [hf.map_one]

private theorem ereal_iSup_add_coe {α : Type*} (g : α → ℝ) (c : ℝ) :
    (⨆ a : α, ((g a + c : ℝ) : EReal)) = (⨆ a : α, (g a : EReal)) + (c : EReal) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun a => ?_
    rw [EReal.coe_add]
    exact add_le_add_left (le_iSup (fun b => (g b : EReal)) a) (c : EReal)
  · have hle : (⨆ a : α, (g a : EReal)) ≤ (⨆ a : α, ((g a + c : ℝ) : EReal)) - (c : EReal) := by
      refine iSup_le fun a => ?_
      have ha : (g a : EReal) = ((g a + c : ℝ) : EReal) - (c : EReal) := by
        rw [EReal.coe_add, EReal.add_sub_cancel_right]
      rw [ha]
      exact EReal.sub_le_sub (le_iSup (fun b => ((g b + c : ℝ) : EReal)) a) le_rfl
    have hadd := add_le_add_left hle (c : EReal)
    rwa [EReal.sub_add_cancel] at hadd

/-- Right limit at `0⁺` under an affine shift `f(t) + c(t - 1)` shifts by `-c`. -/
theorem fDivZeroLim_add_linear (f : ℝ → ℝ) (c : ℝ) :
    fDivZeroLim (fun t => f t + c * (t - 1)) = fDivZeroLim f - (c : EReal) := by
  have hpt (t : Set.Ioo (0 : ℝ) 1) :
      (f t.val + c * (t.val - 1) - f 1) / (1 - t.val) = (f t.val - f 1) / (1 - t.val) + (-c) := by
    field_simp [(sub_pos.mpr t.property.2).ne']; ring
  simp only [fDivZeroLim, sub_self, mul_zero, add_zero, hpt, ereal_iSup_add_coe]
  rw [← add_assoc, EReal.coe_neg, ← sub_eq_add_neg]

/-- Asymptotic slope under an affine shift `f(t) + c(t - 1)` shifts by `+c`. -/
theorem fDivRecSlope_add_linear (f : ℝ → ℝ) (c : ℝ) :
    fDivRecSlope (fun t => f t + c * (t - 1)) = fDivRecSlope f + (c : EReal) := by
  have hpt (t : Set.Ioi (1 : ℝ)) :
      (f t.val + c * (t.val - 1) - f 1) / (t.val - 1) = (f t.val - f 1) / (t.val - 1) + c := by
    field_simp [(sub_pos.mpr t.property).ne']; ring
  simp only [fDivRecSlope, sub_self, mul_zero, add_zero, hpt, ereal_iSup_add_coe]

/-- The right limit at `0⁺` of the perspective dual `f*(t) = t * f(1 / t)` equals `fDivRecSlope f`
[SasonVerdu2016, §II-B, eq. (35)]. -/
theorem fDivZeroLim_perspective {f : ℝ → ℝ} (hf : IsStdFDivGen f) :
    fDivZeroLim (fun t => t * f (1 / t)) = fDivRecSlope f := by
  rw [fDivZeroLim, fDivRecSlope]
  simp only [div_one, one_mul, hf.map_one, EReal.coe_zero, zero_add, sub_zero]
  refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun u => ?_)
  · have hu : 1 < 1 / t.val := one_lt_one_div t.property.1 t.property.2
    have heq : t.val * f (1 / t.val) / (1 - t.val) = f (1 / t.val) / (1 / t.val - 1) := by
      field_simp [t.property.1.ne', (sub_pos.mpr t.property.2).ne', (sub_pos.mpr hu).ne']
    rw [heq]
    exact le_iSup (fun v : Set.Ioi (1 : ℝ) => ((f v.val / (v.val - 1) : ℝ) : EReal))
      ⟨1 / t.val, hu⟩
  · have hu1 : 1 < u.val := u.property
    have ht0 : 0 < 1 / u.val := one_div_pos.mpr (zero_lt_one.trans hu1)
    have ht1 : 1 / u.val < 1 := (one_div_lt (zero_lt_one.trans hu1) zero_lt_one).mpr
      (by rw [div_one]; exact hu1)
    have heq : f u.val / (u.val - 1) = (1 / u.val) * f (1 / (1 / u.val)) / (1 - 1 / u.val) := by
      rw [one_div_one_div]
      field_simp [(zero_lt_one.trans hu1).ne', (sub_pos.mpr hu1).ne', (sub_pos.mpr ht1).ne']
    rw [heq]
    exact le_iSup (fun v : Set.Ioo (0 : ℝ) 1 => ((v.val * f (1 / v.val) / (1 - v.val) : ℝ) : EReal))
      ⟨1 / u.val, ht0, ht1⟩

/-- The asymptotic slope of the perspective dual `f*(t) = t * f(1 / t)` equals `fDivZeroLim f`. -/
theorem fDivRecSlope_perspective {f : ℝ → ℝ} (hf : IsStdFDivGen f) :
    fDivRecSlope (fun t => t * f (1 / t)) = fDivZeroLim f := by
  have h1 := fDivZeroLim_perspective hf.perspective
  have h3 : fDivZeroLim (fun t => t * ((1 / t) * f (1 / (1 / t)))) = fDivZeroLim f := by
    refine fDivZeroLim_eq_of_tendsto hf.perspective.perspective.convexOn ?_
    refine (tendsto_fDivZeroLim hf.convexOn).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [one_div_one_div]
    congr 1
    field_simp [ht.ne']
  rw [← h3, h1]

private theorem fDivZeroLim_ne_bot (f : ℝ → ℝ) : fDivZeroLim f ≠ ⊥ := by
  have hle : ((f 1 + (f (1 / 2) - f 1) / (1 - 1 / 2) : ℝ) : EReal) ≤ fDivZeroLim f := by
    rw [EReal.coe_add, fDivZeroLim]
    exact add_le_add_right
      (le_iSup (fun t : Set.Ioo (0 : ℝ) 1 => (((f t.val - f 1) / (1 - t.val) : ℝ) : EReal))
        ⟨1 / 2, by norm_num, by norm_num⟩) (f 1 : EReal)
  intro hbot
  rw [hbot] at hle
  exact not_le.mpr (EReal.bot_lt_coe _) hle

private theorem fDivRecSlope_ne_bot (f : ℝ → ℝ) : fDivRecSlope f ≠ ⊥ := by
  have hle : (((f 2 - f 1) / (2 - 1) : ℝ) : EReal) ≤ fDivRecSlope f :=
    le_iSup (fun t : Set.Ioi (1 : ℝ) => (((f t.val - f 1) / (t.val - 1) : ℝ) : EReal))
      ⟨2, one_lt_two⟩
  intro hbot
  rw [hbot] at hle
  exact not_le.mpr (EReal.bot_lt_coe _) hle

private theorem fDivZeroLim_nonneg {g : ℝ → ℝ} (hg : IsStdFDivGen g)
    (hnn : ∀ t, 0 < t → 0 ≤ g t) : 0 ≤ fDivZeroLim g :=
  ge_of_tendsto (tendsto_fDivZeroLim hg.convexOn)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => EReal.coe_nonneg.mpr (hnn t ht))

private theorem fDivRecSlope_nonneg {g : ℝ → ℝ} (hg : IsStdFDivGen g)
    (hnn : ∀ t, 0 < t → 0 ≤ g t) : 0 ≤ fDivRecSlope g :=
  ge_of_tendsto (tendsto_fDivRecSlope hg.convexOn)
    ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
      EReal.coe_nonneg.mpr (div_nonneg (hnn t ht) ht.le))

/-- Any nonnegative standard generator `g` on `(0, ∞)` is admissible for the internal two-boundary
nonnegative perspective engine with exact boundary limits `g(0⁺)` and `g'(∞)`. -/
private theorem isNonnegOpenFDivGen_of_nonneg {g : ℝ → ℝ} (hg : IsStdFDivGen g)
    (hnn : ∀ t, 0 < t → 0 ≤ g t) :
    IsNonnegOpenFDivGen g (fDivZeroLim g).toENNReal (fDivRecSlope g).toENNReal where
  convexOn := hg.convexOn
  nonneg := hnn
  zeroVal_ge := fun r m hr hm => by
    have hz_coe : (((fDivZeroLim g).toENNReal : ℝ≥0∞) : EReal) = fDivZeroLim g :=
      EReal.coe_toENNReal (fDivZeroLim_nonneg hg hnn)
    have hlim_le : ((g r - m * r : ℝ) : EReal) ≤ fDivZeroLim g := by
      have h1 : Filter.Tendsto (fun t : ℝ => ((g r + m * (t - r) : ℝ) : EReal))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((g r - m * r : ℝ) : EReal)) := by
        refine EReal.tendsto_coe.mpr ?_
        have h : Filter.Tendsto (fun t : ℝ => g r + m * (t - r))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (g r + m * (0 - r))) :=
          (((continuous_id.sub continuous_const).const_mul m).const_add
            (g r)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa [sub_eq_add_neg, mul_neg] using h
      exact le_of_tendsto_of_tendsto h1 (tendsto_fDivZeroLim hg.convexOn)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
          EReal.coe_le_coe_iff.mpr (hm t ht))
    rcases eq_or_ne (fDivZeroLim g).toENNReal ⊤ with htop | hfin
    · rw [htop, top_add]; exact le_top
    · set z : ℝ := ((fDivZeroLim g).toENNReal).toReal
      have hz_nn : 0 ≤ z := ENNReal.toReal_nonneg
      have hz_ofReal : ENNReal.ofReal z = (fDivZeroLim g).toENNReal := ENNReal.ofReal_toReal hfin
      have hz_ereal : (z : EReal) = fDivZeroLim g := by
        rw [← hz_coe, ← hz_ofReal, EReal.coe_ennreal_ofReal, max_eq_left hz_nn]
      have hleR : g r - m * r ≤ z := EReal.coe_le_coe_iff.mp (hz_ereal ▸ hlim_le)
      have hm_eq : m = max m 0 - max (-m) 0 := by
        rcases le_or_gt 0 m with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h.le, max_eq_left (by linarith)]; ring
      rw [← hz_ofReal, ← ENNReal.ofReal_add hz_nn (mul_nonneg (le_max_right m 0) hr.le)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
  recTop_le := fun t h ht hh => by
    rcases hh.eq_or_lt with rfl | hh_pos
    · simp
    rcases eq_or_ne (fDivRecSlope g).toENNReal ⊤ with htop | hfin
    · rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hh_pos).ne', add_top]
      exact le_top
    have hs_coe : (((fDivRecSlope g).toENNReal : ℝ≥0∞) : EReal) = fDivRecSlope g :=
      EReal.coe_toENNReal (fDivRecSlope_nonneg hg hnn)
    set L : ℝ := ((fDivRecSlope g).toENNReal).toReal
    have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
    have hL_ofReal : ENNReal.ofReal L = (fDivRecSlope g).toENNReal := ENNReal.ofReal_toReal hfin
    have hL_ereal : (L : EReal) = fDivRecSlope g := by
      rw [← hs_coe, ← hL_ofReal, EReal.coe_ennreal_ofReal, max_eq_left hL_nn]
    have hgt_tend : Filter.Tendsto (fun u : ℝ => g u / u) Filter.atTop (nhds L) := by
      have h1 := tendsto_fDivRecSlope hg.convexOn
      rw [← hL_ereal] at h1
      exact EReal.tendsto_coe.mp h1
    have hsec_tend : Filter.Tendsto (fun u : ℝ => (g u - g t) / (u - t)) Filter.atTop (nhds L) := by
      have hdiv_ut : Filter.Tendsto (fun u : ℝ => 1 - t / u) Filter.atTop (nhds (1 : ℝ)) := by
        simpa only [sub_zero, id_eq] using
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (a := t) Filter.tendsto_id)
      have hsub_atTop : Filter.Tendsto (fun u : ℝ => u - t) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop (-t) Filter.tendsto_id
      have hcomb : Filter.Tendsto
          (fun u : ℝ => (g u / u) / (1 - t / u) - g t / (u - t)) Filter.atTop
          (nhds (L / 1 - 0)) :=
        (hgt_tend.div hdiv_ut one_ne_zero).sub (tendsto_const_nhds.div_atTop hsub_atTop)
      rw [div_one, sub_zero] at hcomb
      refine hcomb.congr' ((Filter.eventually_gt_atTop (t + 1)).mono fun u hu => ?_)
      have hu0 : u ≠ 0 := by linarith
      have hut : u - t ≠ 0 := by linarith
      field_simp [hu0, hut]
    have hle_L : (g (t + h) - g t) / h ≤ L := by
      refine ge_of_tendsto hsec_tend ((Filter.eventually_gt_atTop (t + h)).mono fun u hu => ?_)
      have hsec := hg.convexOn.secant_mono (Set.mem_Ioi.mpr ht)
        (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith))
        (by linarith) (by linarith) hu.le
      simpa only [add_sub_cancel_left] using hsec
    have hsub : g (t + h) ≤ g t + L * h := by linarith [(div_le_iff₀ hh_pos).mp hle_L]
    rw [← hL_ofReal, ← ENNReal.ofReal_mul hL_nn,
      ← ENNReal.ofReal_add (hnn t ht) (mul_nonneg hL_nn hh_pos.le)]
    exact ENNReal.ofReal_le_ofReal hsub

/-- Signed `EReal`-valued perspective term `v · f(u / v)` for a standard Csiszár `f`-divergence
generator `f`, using the exact boundary conventions [PolyanskiyWu2025, §7.1, Definition 7.1,
Remark 7.1; SasonVerdu2016, §II-B, Definition 3, eqs. (33)–(37)]:
* `0 · f(0 / 0) = 0`,
* `0 · f(u / 0) = u · f'(∞)` (`fDivRecSlope f`) when `u > 0`,
* `v · f(0 / v) = v · f(0⁺)` (`fDivZeroLim f`) when `v > 0`,
* `v · f(u / v)` when `u > 0` and `v > 0`. -/
noncomputable def stdFDivTerm (f : ℝ → ℝ) (u v : ℝ≥0∞) : EReal :=
  open Classical in
  if v = 0 then
    if u = 0 then 0 else (u : EReal) * fDivRecSlope f
  else if u = 0 then
    (v : EReal) * fDivZeroLim f
  else
    (v : EReal) * (f (u.toReal / v.toReal) : EReal)

@[simp]
theorem stdFDivTerm_zero_zero (f : ℝ → ℝ) : stdFDivTerm f 0 0 = 0 := by
  classical simp [stdFDivTerm]

theorem stdFDivTerm_zero_right (f : ℝ → ℝ) {u : ℝ≥0∞} (hu : u ≠ 0) :
    stdFDivTerm f u 0 = (u : EReal) * fDivRecSlope f := by
  classical simp [stdFDivTerm, hu]

theorem stdFDivTerm_zero_left (f : ℝ → ℝ) {v : ℝ≥0∞} (hv : v ≠ 0) :
    stdFDivTerm f 0 v = (v : EReal) * fDivZeroLim f := by
  classical simp [stdFDivTerm, hv]

theorem stdFDivTerm_of_ne_zero (f : ℝ → ℝ) {u v : ℝ≥0∞} (hu : u ≠ 0) (hv : v ≠ 0) :
    stdFDivTerm f u v = (v : EReal) * (f (u.toReal / v.toReal) : EReal) := by
  classical simp [stdFDivTerm, hu, hv]

/-- Standard Csiszár `f`-divergence `D_f(p ‖ q) ∈ EReal` of discrete distributions `p, q : PMF X`
for any convex generator `f : ℝ → ℝ` on `(0, ∞)` with `f 1 = 0` [PolyanskiyWu2025, §7.1,
Definition 7.1, eq. (7.2), Remark 7.1; SasonVerdu2016, §II-B, Definition 3, eqs. (33)–(37)].
Defined directly as the positive-part minus negative-part sum of the raw signed perspective terms
`stdFDivTerm f (p x) (q x)`, supporting both signed generators (e.g. `t ↦ t * log t`) and
infinite right limits `f(0⁺) = +∞` (e.g. `t ↦ -log t` or `t ↦ (t - 1)² / t`). -/
noncomputable def stdFDiv (f : ℝ → ℝ) (p q : PMF X) : EReal :=
  ((∑' x, (stdFDivTerm f (p x) (q x)).toENNReal : ℝ≥0∞) : EReal) -
    ((∑' x, (-stdFDivTerm f (p x) (q x)).toENNReal : ℝ≥0∞) : EReal)

private theorem ereal_coe_mul_add_pos {a : ℝ} (ha : 0 < a) (y : ℝ≥0∞) (c : ℝ) :
    ((a : ℝ) : EReal) * ((y : EReal) + (c : EReal)) =
      ((ENNReal.ofReal a * y : ℝ≥0∞) : EReal) + ((a * c : ℝ) : EReal) := by
  rcases eq_or_ne y ⊤ with rfl | hy
  · rw [EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
      EReal.mul_top_of_pos (EReal.coe_pos.mpr ha),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne', EReal.coe_ennreal_top,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  · rw [← ENNReal.ofReal_toReal hy, ← ENNReal.ofReal_mul ha.le, EReal.coe_ennreal_ofReal,
      EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
      max_eq_left (mul_nonneg ha.le ENNReal.toReal_nonneg), ← EReal.coe_add, ← EReal.coe_mul,
      ← EReal.coe_add]
    congr 1; ring

private theorem ereal_coe_ennreal_eq_toReal {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    (a : EReal) = (a.toReal : EReal) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal ha]
  rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]

private theorem ereal_coe_finset_sum {α : Type*} (s : Finset α) (g : α → ℝ) :
    ((∑ x ∈ s, g x : ℝ) : EReal) = ∑ x ∈ s, (g x : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private theorem ereal_coe_ennreal_finset_sum {α : Type*} (s : Finset α) (g : α → ℝ≥0∞) :
    ((∑ x ∈ s, g x : ℝ≥0∞) : EReal) = ∑ x ∈ s, (g x : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_ennreal_add, ih]

private theorem ereal_coe_sub_add_coe_add (a b : ℝ≥0∞) (c : ℝ) :
    ((a : EReal) - (c : EReal)) + ((b : EReal) + (c : EReal)) = ((a + b : ℝ≥0∞) : EReal) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · have hne : (b : EReal) + (c : EReal) ≠ ⊥ := by
      rcases eq_or_ne b ⊤ with rfl | hb
      · rw [EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact top_ne_bot
      · rw [ereal_coe_ennreal_eq_toReal hb, ← EReal.coe_add]
        exact EReal.coe_ne_bot _
    rw [EReal.coe_ennreal_top, top_add, EReal.coe_ennreal_top,
      EReal.top_sub_coe, EReal.top_add_of_ne_bot hne]
  · rcases eq_or_ne b ⊤ with rfl | hb
    · rw [ereal_coe_ennreal_eq_toReal ha, ← EReal.coe_sub, EReal.coe_ennreal_top,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        add_top, EReal.coe_ennreal_top]
    · rw [ereal_coe_ennreal_eq_toReal ha, ereal_coe_ennreal_eq_toReal hb,
        ereal_coe_ennreal_eq_toReal (ENNReal.add_ne_top.mpr ⟨ha, hb⟩), ENNReal.toReal_add ha hb,
        ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add]
      congr 1; ring

private theorem ereal_coe_toENNReal (x : ℝ) : (x : EReal).toENNReal = ENNReal.ofReal x := by
  rcases le_or_gt 0 x with hx | hx
  · conv_lhs => rw [← max_eq_left hx, ← EReal.coe_ennreal_ofReal]
    exact EReal.toENNReal_coe
  · rw [EReal.toENNReal_of_nonpos (EReal.coe_nonpos.mpr hx.le), ENNReal.ofReal_of_nonpos hx.le]

private theorem ereal_toENNReal_add_ofReal_neg (y : ℝ≥0∞) (d : ℝ) :
    ((y : EReal) + (d : EReal)).toENNReal + ENNReal.ofReal (-d) =
      y + (-((y : EReal) + (d : EReal))).toENNReal + ENNReal.ofReal d ∧
    (-((y : EReal) + (d : EReal))).toENNReal ≤ ENNReal.ofReal (-d) := by
  rcases eq_or_ne y ⊤ with rfl | hy
  · simp [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  · set r : ℝ := y.toReal
    have hr : 0 ≤ r := ENNReal.toReal_nonneg
    rw [ereal_coe_ennreal_eq_toReal hy, ← EReal.coe_add, ← EReal.coe_neg, ereal_coe_toENNReal,
      ereal_coe_toENNReal, show y = ENNReal.ofReal r from (ENNReal.ofReal_toReal hy).symm,
      ENNReal.toReal_ofReal hr]
    refine ⟨?_, ENNReal.ofReal_le_ofReal (by linarith)⟩
    rcases le_or_gt 0 (r + d) with h1 | h1 <;> rcases le_or_gt 0 d with h2 | h2
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h2),
        ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h1), add_zero, add_zero,
        ← ENNReal.ofReal_add hr h2]
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h1), ENNReal.ofReal_of_nonpos h2.le,
        add_zero, add_zero, ← ENNReal.ofReal_add h1 (neg_nonneg.mpr h2.le), add_neg_cancel_right]
    · linarith
    · rw [ENNReal.ofReal_of_nonpos h1.le, ENNReal.ofReal_of_nonpos h2.le,
        zero_add, add_zero, ← ENNReal.ofReal_add hr (neg_nonneg.mpr h1.le)]
      congr 1
      ring

private theorem tsum_ofReal_mul_sub_eq (c : ℝ) (p q : PMF X) :
    (∑' x, ENNReal.ofReal (c * ((p x).toReal - (q x).toReal))) =
      (∑' x, ENNReal.ofReal (-(c * ((p x).toReal - (q x).toReal)))) ∧
    (∑' x, ENNReal.ofReal (-(c * ((p x).toReal - (q x).toReal)))) ≠ ⊤ := by
  have hnonneg (k : ℝ) (hk : 0 ≤ k) (r s : PMF X) :
      (∑' x, ENNReal.ofReal (k * ((r x).toReal - (s x).toReal))) =
        (∑' x, ENNReal.ofReal (k * ((s x).toReal - (r x).toReal))) ∧
      (∑' x, ENNReal.ofReal (k * ((s x).toReal - (r x).toReal))) ≠ ⊤ := by
    have hterm (u v : PMF X) (x : X) :
        ENNReal.ofReal (k * ((u x).toReal - (v x).toReal)) = ENNReal.ofReal k * (u x - v x) := by
      rw [ENNReal.ofReal_mul hk]
      congr 1
      rcases le_or_gt (u x) (v x) with h | h
      · rw [tsub_eq_zero_of_le h, ENNReal.ofReal_eq_zero]
        linarith [ENNReal.toReal_mono (v.apply_ne_top x) h]
      · rw [← ENNReal.toReal_sub_of_le h.le (u.apply_ne_top x),
          ENNReal.ofReal_toReal (ENNReal.sub_ne_top (u.apply_ne_top x))]
    simp_rw [hterm, ENNReal.tsum_mul_left]
    have hfin : ∑' x, (s x - r x) ≠ ⊤ :=
      ne_top_of_le_ne_top (s.tsum_coe.trans_ne ENNReal.one_ne_top)
        (tsum_le_tsum fun x => tsub_le_self)
    exact ⟨by rw [tsum_tsub_comm r s], ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin⟩
  rcases le_or_gt 0 c with hc | hc
  · simpa only [← mul_neg, neg_sub] using hnonneg c hc p q
  · simpa only [neg_mul, neg_neg, ← mul_neg, neg_sub] using hnonneg (-c) (by linarith) q p

/-- Supporting-line normal-form identity: for any standard generator `f` and any subgradient `c`
at `1` (`∀ t > 0, c * (t - 1) ≤ f t`), `stdFDiv f p q` equals the `EReal`-coerced nonnegative
two-boundary perspective sum of `g(t) = f(t) - c * (t - 1)`. -/
private theorem stdFDiv_eq_efDiv₂_of_subgradient {f : ℝ → ℝ} (hf : IsStdFDivGen f) {c : ℝ}
    (hc : ∀ t, 0 < t → c * (t - 1) ≤ f t) (p q : PMF X) :
    let g : ℝ → ℝ := fun t => f t - c * (t - 1)
    stdFDiv f p q =
      ((∑' x, efDivTerm₂ g (fDivZeroLim g).toENNReal (fDivRecSlope g).toENNReal (p x) (q x) :
        ℝ≥0∞) : EReal) := by
  intro g
  have hg_eq : g = fun t => f t + (-c) * (t - 1) :=
    funext fun t => by simp only [g, neg_mul, ← sub_eq_add_neg]
  have hg_std : IsStdFDivGen g := hg_eq ▸ hf.add_linear (-c)
  have hg_nn : ∀ t, 0 < t → 0 ≤ g t := fun t ht => sub_nonneg.mpr (hc t ht)
  set g0 : ℝ≥0∞ := (fDivZeroLim g).toENNReal
  set gInf : ℝ≥0∞ := (fDivRecSlope g).toENNReal
  have hg0_coe : (g0 : EReal) = fDivZeroLim g :=
    EReal.coe_toENNReal (fDivZeroLim_nonneg hg_std hg_nn)
  have hgInf_coe : (gInf : EReal) = fDivRecSlope g :=
    EReal.coe_toENNReal (fDivRecSlope_nonneg hg_std hg_nn)
  have hf0_eq : fDivZeroLim f = (g0 : EReal) + ((-c : ℝ) : EReal) := by
    have h := fDivZeroLim_add_linear f (-c)
    rw [← hg_eq, ← hg0_coe, EReal.coe_neg, sub_eq_add_neg, neg_neg] at h
    rw [h, EReal.coe_neg, ← sub_eq_add_neg, EReal.add_sub_cancel_right]
  have hfInf_eq : fDivRecSlope f = (gInf : EReal) + (c : EReal) := by
    have h := fDivRecSlope_add_linear f (-c)
    rw [← hg_eq, ← hgInf_coe, EReal.coe_neg] at h
    rw [h, ← sub_eq_add_neg, EReal.sub_add_cancel]
  set d : X → ℝ := fun x => c * ((p x).toReal - (q x).toReal)
  have hterm (x : X) :
      stdFDivTerm f (p x) (q x) = (efDivTerm₂ g g0 gInf (p x) (q x) : EReal) + (d x : EReal) := by
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · rcases eq_or_ne (p x) 0 with hpx | hpx
      · simp [hqx, hpx, d, efDivTerm₂_zero_right]
      · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
        rw [hqx, stdFDivTerm_zero_right f hpx, efDivTerm₂_zero_right, hfInf_eq,
          ereal_coe_ennreal_eq_toReal (p.apply_ne_top x), ereal_coe_mul_add_pos hp_pos gInf c,
          ENNReal.ofReal_toReal (p.apply_ne_top x), mul_comm (p x) gInf]
        simp only [d, hqx, ENNReal.toReal_zero, sub_zero, mul_comm]
    · rcases eq_or_ne (p x) 0 with hpx | hpx
      · have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
        rw [hpx, stdFDivTerm_zero_left f hqx, efDivTerm₂_zero_left _ _ _ hqx, hf0_eq,
          ereal_coe_ennreal_eq_toReal (q.apply_ne_top x), ereal_coe_mul_add_pos hq_pos g0 (-c),
          ENNReal.ofReal_toReal (q.apply_ne_top x), mul_comm (q x) g0]
        simp only [d, hpx, ENNReal.toReal_zero, zero_sub, mul_neg, neg_mul, mul_comm]
      · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
        have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
        rw [stdFDivTerm_of_ne_zero f hpx hqx, efDivTerm₂_of_ne_zero g g0 gInf hpx hqx,
          EReal.coe_ennreal_mul, ereal_coe_ennreal_eq_toReal (q.apply_ne_top x),
          EReal.coe_ennreal_ofReal, max_eq_left (hg_nn _ (div_pos hp_pos hq_pos)),
          ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
        congr 1
        dsimp only [g, d]
        field_simp [hq_pos.ne']
        ring
  obtain ⟨hd_eq, hd_fin⟩ := tsum_ofReal_mul_sub_eq c p q
  have hpos_eq : (∑' x, (stdFDivTerm f (p x) (q x)).toENNReal) =
      (∑' x, efDivTerm₂ g g0 gInf (p x) (q x)) +
        (∑' x, (-stdFDivTerm f (p x) (q x)).toENNReal) := by
    refine (ENNReal.add_left_inj hd_fin).mp ?_
    change (∑' x, (stdFDivTerm f (p x) (q x)).toENNReal) + (∑' x, ENNReal.ofReal (-d x)) = _
    conv_rhs => rw [← hd_eq]
    rw [← tsum_add, ← tsum_add, ← tsum_add]
    exact tsum_congr fun x => by
      rw [hterm x]
      exact (ereal_toENNReal_add_ofReal_neg _ _).1
  have hneg_fin : (∑' x, (-stdFDivTerm f (p x) (q x)).toENNReal) ≠ ⊤ :=
    ne_top_of_le_ne_top hd_fin (tsum_le_tsum fun x => by
      rw [hterm x]
      exact (ereal_toENNReal_add_ofReal_neg _ _).2)
  rw [stdFDiv, hpos_eq, EReal.coe_ennreal_add, ereal_coe_ennreal_eq_toReal hneg_fin,
    EReal.add_sub_cancel_right]

/-- **Finite-support explicit evaluation**: on a finite type `X`, `stdFDiv f p q` equals the
literal `EReal` sum `∑ x : X, stdFDivTerm f (p x) (q x)` of the raw signed perspective terms. -/
theorem stdFDiv_eq_sum [Fintype X] (f : ℝ → ℝ) (p q : PMF X) :
    stdFDiv f p q = ∑ x : X, stdFDivTerm f (p x) (q x) := by
  classical
  have hmul_ne_bot {w : ℝ≥0∞} {z : EReal} (hw0 : w ≠ 0) (hw : w ≠ ⊤) (hz : z ≠ ⊥) :
      (w : EReal) * z ≠ ⊥ := by
    match z with
    | ⊥ => exact absurd rfl hz
    | ⊤ =>
        rw [EReal.mul_top_of_pos (EReal.coe_ennreal_pos.mpr (pos_iff_ne_zero.mpr hw0))]
        exact top_ne_bot
    | (r : ℝ) => rw [ereal_coe_ennreal_eq_toReal hw, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
  have hne_bot (x : X) : stdFDivTerm f (p x) (q x) ≠ ⊥ := by
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · rcases eq_or_ne (p x) 0 with hpx | hpx
      · simp [hqx, hpx]
      · rw [hqx, stdFDivTerm_zero_right f hpx]
        exact hmul_ne_bot hpx (p.apply_ne_top x) (fDivRecSlope_ne_bot f)
    · rcases eq_or_ne (p x) 0 with hpx | hpx
      · rw [hpx, stdFDivTerm_zero_left f hqx]
        exact hmul_ne_bot hqx (q.apply_ne_top x) (fDivZeroLim_ne_bot f)
      · rw [stdFDivTerm_of_ne_zero f hpx hqx]
        exact hmul_ne_bot hqx (q.apply_ne_top x) (EReal.coe_ne_bot _)
  rw [stdFDiv, tsum_fintype, tsum_fintype]
  by_cases htop : ∃ x : X, stdFDivTerm f (p x) (q x) = ⊤
  · rcases htop with ⟨x₀, hx₀⟩
    have hpos_top : (∑ x : X, (stdFDivTerm f (p x) (q x)).toENNReal) = ⊤ :=
      ENNReal.sum_eq_top.mpr ⟨x₀, Finset.mem_univ _, by rw [hx₀, EReal.toENNReal_top]⟩
    have hneg_fin : (∑ x : X, (-stdFDivTerm f (p x) (q x)).toENNReal) ≠ ⊤ := by
      refine (ENNReal.sum_lt_top.mpr fun x _ => ?_).ne
      match h : stdFDivTerm f (p x) (q x) with
      | ⊥ => exact absurd h (hne_bot x)
      | ⊤ => rw [EReal.neg_top, EReal.toENNReal_of_nonpos bot_le]; exact ENNReal.zero_lt_top
      | (r : ℝ) => rw [← EReal.coe_neg, ereal_coe_toENNReal]; exact ENNReal.ofReal_lt_top
    have hne_sum : ∀ s : Finset X, (∑ x ∈ s, stdFDivTerm f (p x) (q x)) ≠ ⊥ := fun s =>
      Finset.induction_on s (by simp) fun a t ha ih => by
        rw [Finset.sum_insert ha]
        exact EReal.add_ne_bot_iff.mpr ⟨hne_bot a, ih⟩
    have hsum_top : (∑ x : X, stdFDivTerm f (p x) (q x)) = ⊤ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hx₀]
      exact EReal.top_add_of_ne_bot (hne_sum _)
    rw [hpos_top, hsum_top, EReal.coe_ennreal_top, ereal_coe_ennreal_eq_toReal hneg_fin,
      EReal.top_sub_coe]
  · push Not at htop
    have hreal (x : X) :
        stdFDivTerm f (p x) (q x) = ((stdFDivTerm f (p x) (q x)).toReal : EReal) :=
      (EReal.coe_toReal (htop x) (hne_bot x)).symm
    have hsum_pos (a : X → ℝ) :
        ((∑ x : X, ((a x : EReal)).toENNReal : ℝ≥0∞) : EReal) =
          ((∑ x : X, max (a x) 0 : ℝ) : EReal) := by
      have h1 : (∑ x : X, ((a x : EReal)).toENNReal) = ENNReal.ofReal (∑ x : X, max (a x) 0) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun x _ => le_max_right _ _]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ereal_coe_toENNReal]
        rcases le_or_gt 0 (a x) with h | h
        · rw [max_eq_left h]
        · rw [max_eq_right h.le, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h.le]
      rw [h1, EReal.coe_ennreal_ofReal,
        max_eq_left (Finset.sum_nonneg fun x _ => le_max_right _ _)]
    have hpos_sum : ((∑ x : X, (stdFDivTerm f (p x) (q x)).toENNReal : ℝ≥0∞) : EReal) =
        ((∑ x : X, max (stdFDivTerm f (p x) (q x)).toReal 0 : ℝ) : EReal) := by
      simpa only [← hreal] using hsum_pos fun x => (stdFDivTerm f (p x) (q x)).toReal
    have hneg_sum : ((∑ x : X, (-stdFDivTerm f (p x) (q x)).toENNReal : ℝ≥0∞) : EReal) =
        ((∑ x : X, max (-(stdFDivTerm f (p x) (q x)).toReal) 0 : ℝ) : EReal) := by
      simpa only [EReal.coe_neg, ← hreal] using
        hsum_pos fun x => -(stdFDivTerm f (p x) (q x)).toReal
    rw [hpos_sum, hneg_sum, ← EReal.coe_sub, ← Finset.sum_sub_distrib, ereal_coe_finset_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_rhs => rw [hreal x]
    congr 1
    rcases le_or_gt 0 (stdFDivTerm f (p x) (q x)).toReal with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h.le, max_eq_left (by linarith), zero_sub, neg_neg]

/-- Bridge to the generalized nonnegative engine `efDiv`: when a standard generator `f` is
nonnegative on `[0, ∞)` and right-continuous at `0`, `stdFDiv f p q` agrees with
`(efDiv f (fDivRecSlope f).toENNReal p q : EReal)`. -/
theorem stdFDiv_eq_coe_efDiv {f : ℝ → ℝ} (hf : IsStdFDivGen f)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hcont0 : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0))) (p q : PMF X) :
    stdFDiv f p q = (efDiv f (fDivRecSlope f).toENNReal p q : EReal) := by
  have h0 : fDivZeroLim f = (f 0 : EReal) :=
    fDivZeroLim_eq_of_tendsto hf.convexOn (EReal.tendsto_coe.mpr hcont0)
  have h0_enn : (fDivZeroLim f).toENNReal = ENNReal.ofReal (f 0) := by
    rw [h0, ereal_coe_toENNReal]
  have hsub := stdFDiv_eq_efDiv₂_of_subgradient hf (c := 0) (fun t ht => by simpa using hnn t ht.le)
    p q
  dsimp only at hsub
  have hg : (fun t => f t - 0 * (t - 1)) = f := by funext t; ring
  rw [hg, h0_enn] at hsub
  rw [hsub, efDiv]
  congr 1
  exact tsum_congr fun x => (efDivTerm_eq_efDivTerm₂ f (fDivRecSlope f).toENNReal (p x) (q x)).symm

/-- **Gibbs' inequality (nonnegativity)** [PolyanskiyWu2025, §7.2, Theorem 7.5(a);
SasonVerdu2016, §II-B, Proposition 1]: for every convex generator `f` on `(0, ∞)` with `f 1 = 0`
(including signed generators taking negative values, such as `t ↦ t * log t` or `t ↦ -log t`),
`0 ≤ stdFDiv f p q`. -/
theorem stdFDiv_nonneg {f : ℝ → ℝ} (hf : IsStdFDivGen f) (p q : PMF X) :
    0 ≤ stdFDiv f p q := by
  have hc : ∀ t, 0 < t → derivWithin f (Set.Ioi 1) 1 * (t - 1) ≤ f t := fun t ht => by
    simpa [hf.map_one] using subgradient_Ioi hf.convexOn zero_lt_one t ht
  rw [stdFDiv_eq_efDiv₂_of_subgradient hf hc p q]
  exact EReal.coe_ennreal_nonneg _

/-- **Affine-shift invariance** [PolyanskiyWu2025, §7.1, Proposition 7.2(6);
SasonVerdu2016, §II-B, Remark 1, eqs. (38)–(39)]: adding `c * (t - 1)` to a standard generator `f`
leaves `stdFDiv f p q` unchanged for all `p, q : PMF X`. -/
theorem stdFDiv_add_linear {f : ℝ → ℝ} (hf : IsStdFDivGen f) (c : ℝ) (p q : PMF X) :
    stdFDiv (fun t => f t + c * (t - 1)) p q = stdFDiv f p q := by
  set m : ℝ := derivWithin f (Set.Ioi 1) 1
  have hm : ∀ t, 0 < t → m * (t - 1) ≤ f t := fun t ht => by
    simpa [hf.map_one] using subgradient_Ioi hf.convexOn zero_lt_one t ht
  have hm' : ∀ t, 0 < t → (m + c) * (t - 1) ≤ f t + c * (t - 1) := fun t ht => by
    linarith [hm t ht]
  have h1 := stdFDiv_eq_efDiv₂_of_subgradient hf hm p q
  have h2 := stdFDiv_eq_efDiv₂_of_subgradient (hf.add_linear c) hm' p q
  have hfun : (fun t => f t + c * (t - 1) - (m + c) * (t - 1)) = fun t => f t - m * (t - 1) := by
    funext t; ring
  rw [h2, h1, hfun]

/-- **Perspective duality** [PolyanskiyWu2025, §7.1, Remark 7.3;
SasonVerdu2016, §II-B, eq. (34)]: for any standard generator `f`, the perspective dual
`f*(t) = t * f(1 / t)` satisfies `stdFDiv f* p q = stdFDiv f q p`. -/
theorem stdFDiv_perspective {f : ℝ → ℝ} (hf : IsStdFDivGen f) (p q : PMF X) :
    stdFDiv (fun t => t * f (1 / t)) p q = stdFDiv f q p := by
  have hpt (x : X) : stdFDivTerm (fun t => t * f (1 / t)) (p x) (q x) =
      stdFDivTerm f (q x) (p x) := by
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · rcases eq_or_ne (p x) 0 with hpx | hpx
      · simp [hqx, hpx]
      · rw [hqx, stdFDivTerm_zero_right _ hpx, stdFDivTerm_zero_left _ hpx,
          fDivRecSlope_perspective hf]
    · rcases eq_or_ne (p x) 0 with hpx | hpx
      · rw [hpx, stdFDivTerm_zero_left _ hqx, stdFDivTerm_zero_right _ hqx,
          fDivZeroLim_perspective hf]
      · have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
        rw [stdFDivTerm_of_ne_zero _ hpx hqx, stdFDivTerm_of_ne_zero _ hqx hpx,
          ereal_coe_ennreal_eq_toReal (p.apply_ne_top x),
          ereal_coe_ennreal_eq_toReal (q.apply_ne_top x), ← EReal.coe_mul, ← EReal.coe_mul]
        congr 1
        rw [one_div_div]
        field_simp [hq_pos.ne']
  rw [stdFDiv, stdFDiv]
  simp_rw [hpt]

/-- **Disjoint-support evaluation** [PolyanskiyWu2025, §7.1, Proposition 7.2(3), eq. (7.12);
SasonVerdu2016, §II-B, eq. (37)]: when `p` and `q` have disjoint supports,
`stdFDiv f p q = fDivZeroLim f + fDivRecSlope f` for every standard generator `f` (including
signed generators and generators with `f(0⁺) = +∞` or `f'(∞) = +∞`). -/
theorem stdFDiv_of_disjoint {f : ℝ → ℝ} (hf : IsStdFDivGen f)
    {p q : PMF X} (hd : Disjoint p.support q.support) :
    stdFDiv f p q = fDivZeroLim f + fDivRecSlope f := by
  set m : ℝ := derivWithin f (Set.Ioi 1) 1
  have hm : ∀ t, 0 < t → m * (t - 1) ≤ f t := fun t ht => by
    simpa [hf.map_one] using subgradient_Ioi hf.convexOn zero_lt_one t ht
  set g : ℝ → ℝ := fun t => f t - m * (t - 1)
  have hg_eq : g = fun t => f t + (-m) * (t - 1) := by funext t; dsimp [g]; ring
  have hg_std : IsStdFDivGen g := hg_eq ▸ hf.add_linear (-m)
  have hg_nn : ∀ t, 0 < t → 0 ≤ g t := fun t ht => sub_nonneg.mpr (hm t ht)
  set g0 : ℝ≥0∞ := (fDivZeroLim g).toENNReal
  set gInf : ℝ≥0∞ := (fDivRecSlope g).toENNReal
  have hpt (x : X) : efDivTerm₂ g g0 gInf (p x) (q x) = g0 * q x + gInf * p x := by
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · simp [hqx, efDivTerm₂_zero_right]
    · have hpx : p x = 0 :=
        (_root_.PMF.apply_eq_zero_iff p x).mpr fun hp =>
          Set.disjoint_left.mp hd hp ((_root_.PMF.mem_support_iff q x).mpr hqx)
      simp [efDivTerm₂_zero_left _ _ _ hqx, hpx]
  have hsum : (∑' x, efDivTerm₂ g g0 gInf (p x) (q x)) = g0 + gInf := by
    rw [tsum_congr hpt, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
      q.tsum_coe, p.tsum_coe, mul_one, mul_one]
  rw [stdFDiv_eq_efDiv₂_of_subgradient hf hm p q, hsum]
  have hf0 : fDivZeroLim f = (g0 : EReal) - (m : EReal) := by
    have h := fDivZeroLim_add_linear f (-m)
    rw [← hg_eq, ← EReal.coe_toENNReal (fDivZeroLim_nonneg hg_std hg_nn)] at h
    have hsub : fDivZeroLim f - ((-m : ℝ) : EReal) = fDivZeroLim f + (m : EReal) := by
      rw [EReal.coe_neg, sub_eq_add_neg, neg_neg]
    rw [hsub] at h
    rw [h, EReal.add_sub_cancel_right]
  have hfInf : fDivRecSlope f = (gInf : EReal) + (m : EReal) := by
    have h := fDivRecSlope_add_linear f (-m)
    rw [← hg_eq, ← EReal.coe_toENNReal (fDivRecSlope_nonneg hg_std hg_nn), EReal.coe_neg] at h
    rw [h, ← sub_eq_add_neg, EReal.sub_add_cancel]
  rw [hf0, hfInf, ereal_coe_sub_add_coe_add]

/-- Any standard generator assigns divergence `0` to identical distributions
[PolyanskiyWu2025, §7.1, Proposition 7.2(2); §7.2, Theorem 7.5(a)]. -/
theorem stdFDiv_self {f : ℝ → ℝ} (hf : IsStdFDivGen f) (p : PMF X) :
    stdFDiv f p p = 0 := by
  have hpt (x : X) : stdFDivTerm f (p x) (p x) = 0 := by
    rcases eq_or_ne (p x) 0 with hx | hx
    · simp [hx]
    · rw [stdFDivTerm_of_ne_zero f hx hx,
        div_self (ENNReal.toReal_pos hx (p.apply_ne_top x)).ne', hf.map_one, EReal.coe_zero,
        mul_zero]
  simp [stdFDiv, hpt]

/-- **Definiteness under strict convexity at `1`** [PolyanskiyWu2025, §7.2, Theorem 7.5(a),
p. 120 fn. 2; SasonVerdu2016, §II-B, Proposition 1]: if `f` is a standard generator (possibly
signed and possibly with `f(0⁺) = +∞`) that is strictly convex at `1` on `(0, ∞)`, then
`stdFDiv f p q = 0 ↔ p = q`. -/
theorem stdFDiv_eq_zero_iff {f : ℝ → ℝ} (hf : IsStdFDivGen f)
    (hstrict : ∀ s t a b : ℝ, 0 < s → 0 < t → s ≠ t → 0 < a → 0 < b → a + b = 1 →
      a * s + b * t = 1 → f 1 < a * f s + b * f t)
    (p q : PMF X) : stdFDiv f p q = 0 ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ stdFDiv_self hf p⟩
  set m : ℝ := derivWithin f (Set.Ioi 1) 1
  have hm : ∀ t, 0 < t → m * (t - 1) ≤ f t := fun t ht => by
    simpa [hf.map_one] using subgradient_Ioi hf.convexOn zero_lt_one t ht
  set g : ℝ → ℝ := fun t => f t - m * (t - 1)
  have hg_eq : g = fun t => f t + (-m) * (t - 1) := by funext t; dsimp [g]; ring
  have hg_std : IsStdFDivGen g := hg_eq ▸ hf.add_linear (-m)
  have hg_nn : ∀ t, 0 < t → 0 ≤ g t := fun t ht => sub_nonneg.mpr (hm t ht)
  set g0 : ℝ≥0∞ := (fDivZeroLim g).toENNReal
  set gInf : ℝ≥0∞ := (fDivRecSlope g).toENNReal
  have hg_strict : ∀ s t a b : ℝ, 0 < s → 0 < t → s ≠ t → 0 < a → 0 < b → a + b = 1 →
      a * s + b * t = 1 → g 1 < a * g s + b * g t := fun s t a b hs ht hne ha hb hab hcomb => by
    have hlt := hstrict s t a b hs ht hne ha hb hab hcomb
    dsimp only [g]
    have hlin : a * (m * (s - 1)) + b * (m * (t - 1)) = 0 := by
      linear_combination m * hcomb - m * hab
    linarith
  have hside : (∀ s, 0 < s → s < 1 → 0 < g s) ∨ (∀ t, 1 < t → 0 < g t) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨s₀, hs₀_pos, hs₀_lt, hgs₀⟩, ⟨t₀, ht₀_gt, hgt₀⟩⟩ := hnot
    have hgs₀_eq : g s₀ = 0 := le_antisymm hgs₀ (hg_nn s₀ hs₀_pos)
    have hgt₀_eq : g t₀ = 0 := le_antisymm hgt₀ (hg_nn t₀ (by linarith))
    have hden : 0 < t₀ - s₀ := by linarith
    have hlt := hg_strict s₀ t₀ ((t₀ - 1) / (t₀ - s₀)) ((1 - s₀) / (t₀ - s₀))
      hs₀_pos (by linarith) (by linarith)
      (div_pos (by linarith) hden) (div_pos (by linarith) hden)
      (by field_simp [hden.ne']; ring) (by field_simp [hden.ne']; ring)
    rw [hg_std.map_one, hgs₀_eq, hgt₀_eq, mul_zero, mul_zero, add_zero] at hlt
    exact lt_irrefl 0 hlt
  rw [stdFDiv_eq_efDiv₂_of_subgradient hf hm p q, ← EReal.coe_ennreal_zero,
    EReal.coe_ennreal_eq_coe_ennreal_iff] at h
  have hterm : ∀ x, efDivTerm₂ g g0 gInf (p x) (q x) = 0 := tsum_eq_zero_iff.mp h
  have hle_zero (x : X) (hpx : p x ≠ 0) (hqx : q x ≠ 0) :
      g ((p x).toReal / (q x).toReal) ≤ 0 := by
    have hx := hterm x
    rw [efDivTerm₂_of_ne_zero _ _ _ hpx hqx, mul_eq_zero] at hx
    exact ENNReal.ofReal_eq_zero.mp (hx.resolve_left hqx)
  rcases hside with hleft | hright
  · have hg0_ne0 : g0 ≠ 0 := by
      have hpos : (0 : EReal) < ((2 * g (1 / 2) : ℝ) : EReal) :=
        EReal.coe_pos.mpr (mul_pos two_pos (hleft (1 / 2) (by norm_num) (by norm_num)))
      have hle : ((2 * g (1 / 2) : ℝ) : EReal) ≤ (g0 : EReal) := by
        rw [EReal.coe_toENNReal (fDivZeroLim_nonneg hg_std hg_nn), fDivZeroLim, hg_std.map_one,
          EReal.coe_zero, zero_add]
        have heq : 2 * g (1 / 2) = (g (1 / 2) - 0) / (1 - 1 / 2) := by ring
        rw [heq]
        exact le_iSup (fun t : Set.Ioo (0 : ℝ) 1 => (((g t.val - 0) / (1 - t.val) : ℝ) : EReal))
          ⟨1 / 2, by norm_num, by norm_num⟩
      exact (EReal.coe_ennreal_pos.mp (hpos.trans_le hle)).ne'
    refine (pmf_eq_of_le fun x => ?_).symm
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · simp [hqx]
    · rcases eq_or_ne (p x) 0 with hpx | hpx
      · have hx := hterm x
        rw [hpx, efDivTerm₂_zero_left _ _ _ hqx, mul_eq_zero] at hx
        exact absurd (hx.resolve_left hg0_ne0) hqx
      · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
        have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
        have hge1 : 1 ≤ (p x).toReal / (q x).toReal := by
          by_contra hlt
          exact (hleft _ (div_pos hp_pos hq_pos) (not_le.mp hlt)).not_ge (hle_zero x hpx hqx)
        ennreal_to_real using (one_le_div hq_pos).mp hge1
  · have hgInf_ne0 : gInf ≠ 0 := by
      have hpos : (0 : EReal) < (g 2 : EReal) := EReal.coe_pos.mpr (hright 2 one_lt_two)
      have hle : (g 2 : EReal) ≤ (gInf : EReal) := by
        rw [EReal.coe_toENNReal (fDivRecSlope_nonneg hg_std hg_nn), fDivRecSlope]
        have heq : g 2 = (g 2 - g 1) / (2 - 1) := by rw [hg_std.map_one]; ring
        rw [heq]
        exact le_iSup (fun t : Set.Ioi (1 : ℝ) => (((g t.val - g 1) / (t.val - 1) : ℝ) : EReal))
          ⟨2, one_lt_two⟩
      exact (EReal.coe_ennreal_pos.mp (hpos.trans_le hle)).ne'
    refine pmf_eq_of_le fun x => ?_
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · have hx := hterm x
      rw [hqx, efDivTerm₂_zero_right, mul_eq_zero] at hx
      simp [hx.resolve_left hgInf_ne0]
    · rcases eq_or_ne (p x) 0 with hpx | hpx
      · simp [hpx]
      · have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
        have hle1 : (p x).toReal / (q x).toReal ≤ 1 := by
          by_contra hgt
          exact (hright _ (not_le.mp hgt)).not_ge (hle_zero x hpx hqx)
        ennreal_to_real using (div_le_one hq_pos).mp hle1

/-- **Joint convexity under mixtures** for standard Csiszár `f`-divergences
[PolyanskiyWu2025, §7.2, Theorem 7.5(b)–(c)]: for any mixing distribution `μ : PMF ι` and families
`p, q : ι → PMF X`,
`stdFDiv f (μ.bind p) (μ.bind q) ≤ ((∑' i, μ i * (stdFDiv f (p i) (q i)).toENNReal : ℝ≥0∞) : EReal)`
(see `stdFDiv_bind_mixture_fin_le` for the finite-mixture form
`∑ i, (μ i : EReal) * stdFDiv f (p i) (q i)`). -/
theorem stdFDiv_bind_mixture_le {f : ℝ → ℝ} (hf : IsStdFDivGen f) (μ : PMF ι)
    (p q : ι → PMF X) :
    stdFDiv f (μ.bind p) (μ.bind q) ≤
      ((∑' i, μ i * (stdFDiv f (p i) (q i)).toENNReal : ℝ≥0∞) : EReal) := by
  set m : ℝ := derivWithin f (Set.Ioi 1) 1
  have hm : ∀ t, 0 < t → m * (t - 1) ≤ f t := fun t ht => by
    simpa [hf.map_one] using subgradient_Ioi hf.convexOn zero_lt_one t ht
  set g : ℝ → ℝ := fun t => f t - m * (t - 1)
  have hg_eq : g = fun t => f t + (-m) * (t - 1) := by funext t; dsimp [g]; ring
  have hg_std : IsStdFDivGen g := hg_eq ▸ hf.add_linear (-m)
  have hg_open := isNonnegOpenFDivGen_of_nonneg hg_std (fun t ht => sub_nonneg.mpr (hm t ht))
  rw [stdFDiv_eq_efDiv₂_of_subgradient hf hm (μ.bind p) (μ.bind q)]
  simp_rw [stdFDiv_eq_efDiv₂_of_subgradient hf hm (p _) (q _), EReal.toENNReal_coe]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (efDiv₂_bind_mixture_le hg_open μ p q)

/-- **Finite-mixture joint convexity** for standard Csiszár `f`-divergences
[PolyanskiyWu2025, §7.2, Theorem 7.5(b)–(c)]: on a finite index type `ι`,
`stdFDiv f (μ.bind p) (μ.bind q) ≤ ∑ i : ι, (μ i : EReal) * stdFDiv f (p i) (q i)`. -/
theorem stdFDiv_bind_mixture_fin_le [Fintype ι] {f : ℝ → ℝ} (hf : IsStdFDivGen f) (μ : PMF ι)
    (p q : ι → PMF X) :
    stdFDiv f (μ.bind p) (μ.bind q) ≤ ∑ i : ι, (μ i : EReal) * stdFDiv f (p i) (q i) := by
  have h := stdFDiv_bind_mixture_le hf μ p q
  rw [tsum_fintype] at h
  refine h.trans_eq ?_
  rw [ereal_coe_ennreal_finset_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [EReal.coe_ennreal_mul, EReal.coe_toENNReal (stdFDiv_nonneg hf (p i) (q i))]

/-- **Markov-kernel data processing inequality** for standard Csiszár `f`-divergences
[PolyanskiyWu2025, §7.2, Theorem 7.4; Csiszar1967]: applying a shared Markov kernel `K : X → PMF Y`
cannot increase `stdFDiv f`. -/
theorem stdFDiv_bind_le {f : ℝ → ℝ} (hf : IsStdFDivGen f) (p q : PMF X) (K : X → PMF Y) :
    stdFDiv f (p.bind K) (q.bind K) ≤ stdFDiv f p q := by
  set m : ℝ := derivWithin f (Set.Ioi 1) 1
  have hm : ∀ t, 0 < t → m * (t - 1) ≤ f t := fun t ht => by
    simpa [hf.map_one] using subgradient_Ioi hf.convexOn zero_lt_one t ht
  set g : ℝ → ℝ := fun t => f t - m * (t - 1)
  have hg_eq : g = fun t => f t + (-m) * (t - 1) := by funext t; dsimp [g]; ring
  have hg_std : IsStdFDivGen g := hg_eq ▸ hf.add_linear (-m)
  have hg_open := isNonnegOpenFDivGen_of_nonneg hg_std (fun t ht => sub_nonneg.mpr (hm t ht))
  rw [stdFDiv_eq_efDiv₂_of_subgradient hf hm (p.bind K) (q.bind K),
    stdFDiv_eq_efDiv₂_of_subgradient hf hm p q]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (efDiv₂_bind_le hg_open p q K)

/-- **Deterministic post-processing** for standard Csiszár `f`-divergences [PolyanskiyWu2025,
§7.2, Theorem 7.4]: applying a deterministic map `g : X → Y` cannot increase `stdFDiv f`. -/
theorem stdFDiv_map_le {f : ℝ → ℝ} (hf : IsStdFDivGen f) (p q : PMF X) (g : X → Y) :
    stdFDiv f (p.map g) (q.map g) ≤ stdFDiv f p q := by
  simpa only [_root_.PMF.bind_pure_comp] using stdFDiv_bind_le hf p q (_root_.PMF.pure ∘ g)

/-- **Pointwise generator monotonicity** for standard Csiszár `f`-divergences [SasonVerdu2016,
§III, eq. (84)]: if `0 ≤ c` and `f t ≤ c * g t` for all `t > 0`, then
`stdFDiv f p q ≤ (c : EReal) * stdFDiv g p q`. Holds for arbitrary signed convex generators with
possibly infinite `f(0⁺)` or `g(0⁺)`. -/
theorem stdFDiv_mono_gen {f g : ℝ → ℝ} (hf : IsStdFDivGen f) (hg : IsStdFDivGen g) {c : ℝ}
    (hc : 0 ≤ c) (hfg : ∀ t, 0 < t → f t ≤ c * g t) (p q : PMF X) :
    stdFDiv f p q ≤ (c : EReal) * stdFDiv g p q := by
  set m : ℝ := derivWithin f (Set.Ioi 1) 1
  have hm : ∀ t, 0 < t → m * (t - 1) ≤ f t := fun t ht => by
    simpa [hf.map_one] using subgradient_Ioi hf.convexOn zero_lt_one t ht
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hm0 : m = 0 := by
      have h2 := (hm 2 (by norm_num)).trans (hfg 2 (by norm_num))
      have hhalf := (hm (1 / 2) (by norm_num)).trans (hfg (1 / 2) (by norm_num))
      linarith
    have hf0 : ∀ t, 0 < t → f t = 0 := fun t ht =>
      le_antisymm (by simpa using hfg t ht) (by simpa [hm0] using hm t ht)
    have hzero_lim : fDivZeroLim f = 0 :=
      fDivZeroLim_eq_of_tendsto hf.convexOn
        (tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => by
          simp [hf0 t ht]))
    have hrec_lim : fDivRecSlope f = 0 :=
      fDivRecSlope_eq_of_tendsto hf.convexOn
        (tendsto_const_nhds.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht => by
          simp [hf0 t ht]))
    have hpt (x : X) : stdFDivTerm f (p x) (q x) = 0 := by
      rcases eq_or_ne (q x) 0 with hqx | hqx
      · rcases eq_or_ne (p x) 0 with hpx | hpx
        · simp [hqx, hpx]
        · simp [hqx, stdFDivTerm_zero_right f hpx, hrec_lim]
      · rcases eq_or_ne (p x) 0 with hpx | hpx
        · simp [hpx, stdFDivTerm_zero_left f hqx, hzero_lim]
        · rw [stdFDivTerm_of_ne_zero f hpx hqx,
            hf0 _ (div_pos (ENNReal.toReal_pos hpx (p.apply_ne_top x))
              (ENNReal.toReal_pos hqx (q.apply_ne_top x))),
            EReal.coe_zero, mul_zero]
    simp [stdFDiv, hpt]
  · have hmg : ∀ t, 0 < t → (m / c) * (t - 1) ≤ g t := fun t ht => by
      have h1 : m * (t - 1) ≤ c * g t := (hm t ht).trans (hfg t ht)
      rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos]
      linarith
    set f' : ℝ → ℝ := fun t => f t - m * (t - 1)
    set g' : ℝ → ℝ := fun t => g t - (m / c) * (t - 1)
    have hf'_eq : f' = fun t => f t + (-m) * (t - 1) :=
      funext fun t => by simp only [f', neg_mul, ← sub_eq_add_neg]
    have hg'_eq : g' = fun t => g t + (-(m / c)) * (t - 1) :=
      funext fun t => by simp only [g', neg_mul, ← sub_eq_add_neg]
    have hf'_std : IsStdFDivGen f' := hf'_eq ▸ hf.add_linear (-m)
    have hg'_std : IsStdFDivGen g' := hg'_eq ▸ hg.add_linear (-(m / c))
    have hf'_nn : ∀ t, 0 < t → 0 ≤ f' t := fun t ht => sub_nonneg.mpr (hm t ht)
    have hg'_nn : ∀ t, 0 < t → 0 ≤ g' t := fun t ht => sub_nonneg.mpr (hmg t ht)
    have hfg' : ∀ t, 0 < t → f' t ≤ c * g' t := fun t ht => by
      dsimp only [f', g']
      have hmc : c * (m / c) = m := mul_div_cancel₀ m hc_pos.ne'
      have h := hfg t ht
      nlinarith
    have hc_coe : (c : EReal) = (ENNReal.ofReal c : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hc_pos.le]
    have h0_le : (fDivZeroLim f').toENNReal ≤ ENNReal.ofReal c * (fDivZeroLim g').toENNReal := by
      rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_mul, ← hc_coe,
        EReal.coe_toENNReal (fDivZeroLim_nonneg hf'_std hf'_nn),
        EReal.coe_toENNReal (fDivZeroLim_nonneg hg'_std hg'_nn),
        fDivZeroLim, hf'_std.map_one, EReal.coe_zero, zero_add]
      refine iSup_le fun t =>
        le_trans (b := ((c * ((g' t.val - 0) / (1 - t.val)) : ℝ) : EReal))
          (EReal.coe_le_coe_iff.mpr ?_) ?_
      · rw [sub_zero, sub_zero, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hfg' t.val t.property.1) (sub_pos.mpr t.property.2).le
      · rw [EReal.coe_mul, fDivZeroLim, hg'_std.map_one, EReal.coe_zero, zero_add]
        exact mul_le_mul_of_nonneg_left
          (le_iSup (fun u : Set.Ioo (0 : ℝ) 1 => (((g' u.val - 0) / (1 - u.val) : ℝ) : EReal)) t)
          (EReal.coe_nonneg.mpr hc_pos.le)
    have hinf_le :
        (fDivRecSlope f').toENNReal ≤ ENNReal.ofReal c * (fDivRecSlope g').toENNReal := by
      rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_mul, ← hc_coe,
        EReal.coe_toENNReal (fDivRecSlope_nonneg hf'_std hf'_nn),
        EReal.coe_toENNReal (fDivRecSlope_nonneg hg'_std hg'_nn), fDivRecSlope]
      refine iSup_le fun t =>
        le_trans (b := ((c * ((g' t.val - g' 1) / (t.val - 1)) : ℝ) : EReal))
          (EReal.coe_le_coe_iff.mpr ?_) ?_
      · rw [hf'_std.map_one, hg'_std.map_one, sub_zero, sub_zero, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hfg' t.val (zero_lt_one.trans t.property))
          (sub_pos.mpr t.property).le
      · rw [EReal.coe_mul, fDivRecSlope]
        exact mul_le_mul_of_nonneg_left
          (le_iSup (fun u : Set.Ioi (1 : ℝ) => (((g' u.val - g' 1) / (u.val - 1) : ℝ) : EReal)) t)
          (EReal.coe_nonneg.mpr hc_pos.le)
    rw [stdFDiv_eq_efDiv₂_of_subgradient hf hm p q, stdFDiv_eq_efDiv₂_of_subgradient hg hmg p q]
    rw [hc_coe, ← EReal.coe_ennreal_mul, EReal.coe_ennreal_le_coe_ennreal_iff,
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · simp only [hqx, efDivTerm₂_zero_right, ← mul_assoc]
      gcongr
    · rcases eq_or_ne (p x) 0 with hpx | hpx
      · simp only [hpx, efDivTerm₂_zero_left _ _ _ hqx, ← mul_assoc]
        gcongr
      · rw [efDivTerm₂_of_ne_zero _ _ _ hpx hqx, efDivTerm₂_of_ne_zero _ _ _ hpx hqx]
        have ht : 0 < (p x).toReal / (q x).toReal :=
          div_pos (ENNReal.toReal_pos hpx (p.apply_ne_top x))
            (ENNReal.toReal_pos hqx (q.apply_ne_top x))
        calc q x * ENNReal.ofReal (f' ((p x).toReal / (q x).toReal))
            ≤ q x * ENNReal.ofReal (c * g' ((p x).toReal / (q x).toReal)) :=
              mul_le_mul_right (ENNReal.ofReal_le_ofReal (hfg' _ ht)) _
          _ = ENNReal.ofReal c * (q x * ENNReal.ofReal (g' ((p x).toReal / (q x).toReal))) := by
              rw [ENNReal.ofReal_mul hc_pos.le, mul_left_comm]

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
