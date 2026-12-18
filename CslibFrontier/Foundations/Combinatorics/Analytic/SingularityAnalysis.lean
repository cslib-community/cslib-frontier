/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singularity Analysis and Flajolet–Odlyzko Transfer Theorems

This module formalizes `Δ`-domains, the standard algebraic singularity scale `(1 - z) ^ (-α)`,
and the Flajolet–Odlyzko `O`, `o`, and dominant-singularity transfer theorems via indented Hankel
contour integration (`[FlajoletSedgewick2009, Chapter VI]`):

* **`Δ`-domains** (`Cslib.Combinatorics.Analytic.deltaDomain`, Section VI.3, Definition VI.1,
  p. 389): open indented disks `Δ(R, φ) = {z ∈ ℂ | ‖z‖ < R ∧ z ≠ 1 ∧ φ < |Complex.arg (z - 1)|}`,
  together with openness (`isOpen_deltaDomain`), inclusion of the open unit disk
  (`ball_subset_deltaDomain`), slit-plane membership of `1 - z`
  (`one_sub_mem_slitPlane_of_mem_deltaDomain`), and holomorphicity of `(1 - z) ^ s` on `Δ(R, φ)`
  (`differentiableOn_one_sub_cpow_deltaDomain`).
* **Standard algebraic scale** (Section VI.2, Theorem VI.1, p. 381): exact Taylor expansion of
  `(1 - z / ρ) ^ (-α)` on `eball 0 ‖ρ‖ₑ` (`hasFPowerSeriesOnBall_one_sub_div_neg_cpow`), exact
  Gamma-ratio formula for the generalized binomial coefficients
  (`choose_add_sub_one_eq_gamma_div`), and the leading-term asymptotic equivalence
  `Ring.choose (α + n - 1) n ~ (n : ℂ) ^ (α - 1) / Complex.Gamma α` for `α ∉ {0, -1, -2, …}`
  (`standardScale_isEquivalent`).
* **Flajolet–Odlyzko transfer theorems** (Section VI.3, Theorem VI.3, p. 390; Corollary VI.1,
  p. 392; Section VI.4, Theorem VI.4, p. 393): Big-`O` (`singularity_transfer_isBigO`) and
  little-`o` (`singularity_transfer_isLittleO`) transfer on the algebraic scale (`β = 0`), and
  scaled dominant-singularity asymptotic transfer (`singularity_transfer_isEquivalent`), proved by
  deforming the Cauchy circle integral onto an indented Hankel contour inside `Δ(R, φ)`.

Concrete combinatorial applications (central binomial coefficients and Catalan numbers) live in
the leaf module `CslibFrontier.Foundations.Combinatorics.Analytic.SingularityApplications`.

## Main definitions

* `Cslib.Combinatorics.Analytic.deltaDomain`: the open indented `Δ`-domain `Δ(R, φ)`.

## Main results

* `Cslib.Combinatorics.Analytic.isOpen_deltaDomain`: `deltaDomain R φ` is open for all `R, φ`.
* `Cslib.Combinatorics.Analytic.ball_subset_deltaDomain`: `Metric.ball 0 1 ⊆ deltaDomain R φ` for
  `1 ≤ R` and `φ ≤ π / 2`.
* `Cslib.Combinatorics.Analytic.one_sub_mem_slitPlane_of_mem_deltaDomain`: `1 - z ∈ slitPlane` on
  `deltaDomain R φ` for `0 ≤ φ`.
* `Cslib.Combinatorics.Analytic.differentiableOn_one_sub_cpow_deltaDomain`: `z ↦ (1 - z) ^ s` is
  holomorphic on `deltaDomain R φ` for `0 ≤ φ`.
* `Cslib.Combinatorics.Analytic.hasFPowerSeriesOnBall_one_sub_div_neg_cpow`: Taylor series of
  `(1 - z / ρ) ^ (-α)` centered at `0`.
* `Cslib.Combinatorics.Analytic.choose_add_sub_one_eq_gamma_div`:
  `Ring.choose (α + n - 1) n = Complex.Gamma (α + n) / (Complex.Gamma α * n!)`.
* `Cslib.Combinatorics.Analytic.standardScale_isEquivalent`: leading-term standard algebraic scale
  asymptotic `Ring.choose (α + n - 1) n ~ (n : ℂ) ^ (α - 1) / Complex.Gamma α`.
* `Cslib.Combinatorics.Analytic.singularity_transfer_isBigO`: `O(‖1 - z‖ ^ (-α))` transfer on
  `Δ(R, φ)` to `O(n ^ (α - 1))`.
* `Cslib.Combinatorics.Analytic.singularity_transfer_isLittleO`: `o(‖1 - z‖ ^ (-α))` transfer on
  `Δ(R, φ)` to `o(n ^ (α - 1))`.
* `Cslib.Combinatorics.Analytic.singularity_transfer_isEquivalent`: scaled dominant-singularity
  transfer `f z ~ c * (1 - z / ρ) ^ (-α)` on `ρ • Δ(R, φ)` to
  `p.coeff n ~ c * ρ⁻¹ ^ n * (n : ℂ) ^ (α - 1) / Complex.Gamma α`.

## References

* `[FlajoletSedgewick2009]`, Chapter VI: Section VI.2, Theorem VI.1 (p. 381); Section VI.3,
  Definition VI.1 (p. 389), Theorem VI.3 (p. 390), Corollary VI.1 (p. 392); Section VI.4,
  Theorem VI.4 (p. 393).
-/

public section

open Complex Metric Set Filter Asymptotics MeasureTheory
open scoped Topology NNReal ENNReal Interval

namespace Cslib.Combinatorics.Analytic

section DeltaDomain

/-- The open indented `Δ`-domain
`Δ(R, φ) = {z ∈ ℂ | ‖z‖ < R ∧ z ≠ 1 ∧ φ < |Complex.arg (z - 1)|}`
(`[FlajoletSedgewick2009, Section VI.3, Definition VI.1, p. 389]`). -/
@[expose] def deltaDomain (R φ : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ < R ∧ z ≠ 1 ∧ φ < |Complex.arg (z - 1)|}

@[simp, scoped grind =]
theorem mem_deltaDomain {R φ : ℝ} {z : ℂ} :
    z ∈ deltaDomain R φ ↔ ‖z‖ < R ∧ z ≠ 1 ∧ φ < |Complex.arg (z - 1)| :=
  Iff.rfl

/-- `deltaDomain R φ` is monotone in the outer radius `R` and antitone in the wedge half-angle
`φ`. -/
theorem deltaDomain_mono {R₁ R₂ φ₁ φ₂ : ℝ} (hR : R₁ ≤ R₂) (hφ : φ₂ ≤ φ₁) :
    deltaDomain R₁ φ₁ ⊆ deltaDomain R₂ φ₂ := fun _ ⟨h1, h2, h3⟩ =>
  ⟨h1.trans_le hR, h2, hφ.trans_lt h3⟩

/-- Characterization of `z ≠ 1 ∧ φ < |arg (z - 1)|` via a continuous real-part inequality for
`φ ∈ [0, π]`. -/
private lemma ne_one_and_lt_abs_arg_iff {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφpi : φ ≤ Real.pi) {z : ℂ} :
    (z ≠ 1 ∧ φ < |Complex.arg (z - 1)|) ↔ (z - 1).re < ‖z - 1‖ * Real.cos φ := by
  constructor
  · rintro ⟨hne, harg⟩
    have hw : z - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hcos : Real.cos (Complex.arg (z - 1)) < Real.cos φ := by
      rw [← Real.cos_abs]
      exact Real.strictAntiOn_cos ⟨hφ₀, hφpi⟩ ⟨abs_nonneg _, abs_arg_le_pi _⟩ harg
    have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr hw
    calc (z - 1).re = ‖z - 1‖ * Real.cos (Complex.arg (z - 1)) := (norm_mul_cos_arg _).symm
      _ < ‖z - 1‖ * Real.cos φ := mul_lt_mul_of_pos_left hcos hpos
  · intro hlt
    have hw : z - 1 ≠ 0 := by
      intro h0
      simp only [h0, zero_re, norm_zero, zero_mul, lt_self_iff_false] at hlt
    refine ⟨sub_ne_zero.mp hw, ?_⟩
    have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr hw
    have hcos : Real.cos |Complex.arg (z - 1)| < Real.cos φ := by
      rw [Real.cos_abs, cos_arg hw, div_lt_iff₀ hpos]
      simpa only [mul_comm] using hlt
    by_contra hle
    exact (Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, abs_arg_le_pi _⟩
      ⟨hφ₀, hφpi⟩ (not_lt.mp hle)).not_gt hcos

/-- Every `Δ`-domain `deltaDomain R φ` is open in `ℂ`. -/
theorem isOpen_deltaDomain (R φ : ℝ) : IsOpen (deltaDomain R φ) := by
  by_cases hneg : φ < 0
  · have heq : deltaDomain R φ = ball (0 : ℂ) R ∩ ({(1 : ℂ)}ᶜ) := by
      ext z
      simp only [mem_deltaDomain, mem_inter_iff, mem_ball_zero_iff, mem_compl_iff,
        mem_singleton_iff]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, h2, hneg.trans_le (abs_nonneg _)⟩⟩
    rw [heq]
    exact isOpen_ball.inter isClosed_singleton.isOpen_compl
  · by_cases hpi : φ ≤ Real.pi
    · have heq : deltaDomain R φ =
          {z : ℂ | ‖z‖ < R} ∩ {z : ℂ | (z - 1).re < ‖z - 1‖ * Real.cos φ} := by
        ext z
        simp only [mem_deltaDomain, mem_inter_iff, mem_ofPred_eq,
          ne_one_and_lt_abs_arg_iff (not_lt.mp hneg) hpi]
      rw [heq]
      refine (isOpen_lt continuous_norm continuous_const).inter ?_
      exact isOpen_lt (by fun_prop) (by fun_prop)
    · have hemp : deltaDomain R φ = ∅ := by
        ext z
        simp only [mem_deltaDomain, mem_empty_iff_false, iff_false, not_and, not_lt]
        exact fun _ _ => (abs_arg_le_pi _).trans (not_le.mp hpi).le
      rw [hemp]
      exact isOpen_empty

/-- For `1 ≤ R` and `φ ≤ π / 2`, the open unit disk `Metric.ball 0 1` is contained in
`deltaDomain R φ`. -/
theorem ball_subset_deltaDomain {R φ : ℝ} (hR : 1 ≤ R) (hφ : φ ≤ Real.pi / 2) :
    ball (0 : ℂ) 1 ⊆ deltaDomain R φ := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have hre : (z - 1).re < 0 := by
    have : z.re ≤ ‖z‖ := re_le_norm z
    simp only [sub_re, one_re]
    linarith
  have hne : z ≠ 1 := by
    intro h
    rw [h, norm_one] at hz
    exact lt_irrefl 1 hz
  refine ⟨hz.trans_le hR, hne, ?_⟩
  have hhalf : Real.pi / 2 < |Complex.arg (z - 1)| :=
    ((ne_one_and_lt_abs_arg_iff (by positivity) (by linarith [Real.pi_pos])).mpr
      (by simpa only [Real.cos_pi_div_two, mul_zero] using hre)).2
  exact hφ.trans_lt hhalf

/-- For `0 ≤ φ` and `z ∈ deltaDomain R φ`, the shifted point `1 - z` lies in `Complex.slitPlane`,
so principal complex powers `(1 - z) ^ s` are analytic on `deltaDomain R φ`. -/
theorem one_sub_mem_slitPlane_of_mem_deltaDomain {R φ : ℝ} (hφ : 0 ≤ φ) {z : ℂ}
    (hz : z ∈ deltaDomain R φ) : 1 - z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra h
  push Not at h
  have hre : 0 ≤ (z - 1).re := by
    simp only [sub_re, one_re] at h ⊢
    linarith
  have him : (z - 1).im = 0 := by
    simp only [sub_im, one_im, zero_sub, neg_eq_zero] at h
    simp only [sub_im, one_im, sub_zero, h]
  have hpos : 0 < (z - 1).re := by
    refine lt_of_le_of_ne hre fun h0 => hz.2.1 ?_
    exact sub_eq_zero.mp (Complex.ext h0.symm him)
  have harg : Complex.arg (z - 1) = 0 := arg_eq_zero_iff.mpr ⟨hre, him⟩
  have := hz.2.2
  rw [harg, abs_zero] at this
  linarith

/-- For `0 ≤ φ` and any complex exponent `s`, `z ↦ (1 - z) ^ s` is holomorphic on
`deltaDomain R φ`. -/
theorem differentiableOn_one_sub_cpow_deltaDomain {R φ : ℝ} (hφ : 0 ≤ φ) (s : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => (1 - z) ^ s) (deltaDomain R φ) := fun _ hz =>
  ((differentiableAt_id.const_sub 1).cpow_const
    (one_sub_mem_slitPlane_of_mem_deltaDomain hφ hz)).differentiableWithinAt

/-! Non-vacuity and boundary witnesses for `deltaDomain`. -/

private example : (0 : ℂ) ∈ deltaDomain 2 (Real.pi / 4) :=
  ball_subset_deltaDomain (by norm_num) (by linarith [Real.pi_pos]) (by simp)

private example : ((3 / 2 : ℝ) : ℂ) * I ∈ deltaDomain 2 (Real.pi / 4) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro h
    have := congrArg Complex.re h
    norm_num at this
  · refine ((ne_one_and_lt_abs_arg_iff (by positivity) (by linarith [Real.pi_pos])).mpr ?_).2
    have hre : ((((3 / 2 : ℝ) : ℂ) * I - 1).re) = -1 := by norm_num
    have hcos : 0 < Real.cos (Real.pi / 4) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [hre]
    have : 0 ≤ ‖((3 / 2 : ℝ) : ℂ) * I - 1‖ * Real.cos (Real.pi / 4) := by positivity
    linarith

private example : ((3 / 2 : ℝ) : ℂ) ∉ deltaDomain 2 (Real.pi / 4) := by
  intro ⟨_, _, harg⟩
  have hval : Complex.arg (((3 / 2 : ℝ) : ℂ) - 1) = 0 :=
    arg_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hval, abs_zero] at harg
  linarith [Real.pi_pos]

private example : (1 : ℂ) ∉ deltaDomain 2 (Real.pi / 4) := fun h => h.2.1 rfl

end DeltaDomain

section StandardScale

/-- Exact power-series expansion of the scaled algebraic singularity `(1 - z / ρ) ^ (-α)` centered
at `0` on the open disk `Metric.eball 0 ‖ρ‖ₑ` for `ρ ≠ 0`. -/
theorem hasFPowerSeriesOnBall_one_sub_div_neg_cpow (α : ℂ) {ρ : ℂ} (hρ : ρ ≠ 0) :
    HasFPowerSeriesOnBall (fun z : ℂ => (1 - z / ρ) ^ (-α))
      (FormalMultilinearSeries.ofScalars ℂ fun n => Ring.choose (α + n - 1) n * ρ⁻¹ ^ n)
      0 ‖ρ‖ₑ := by
  have hbase := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero α
  rw [← map_zero (ρ⁻¹ • 1 : ℂ →L[ℂ] ℂ)] at hbase
  have hcomp := hbase.compContinuousLinearMap (u := (ρ⁻¹ • 1 : ℂ →L[ℂ] ℂ)) (x := (0 : ℂ))
  have hrad : (1 : ℝ≥0∞) / ‖(ρ⁻¹ • 1 : ℂ →L[ℂ] ℂ)‖ₑ = ‖ρ‖ₑ := by
    simp [eNorm_smul, eNorm_inv, hρ]
  rw [hrad] at hcomp
  convert hcomp.congr ?_ using 1
  · ext n
    simp only [FormalMultilinearSeries.compContinuousLinearMap_apply,
      FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, Function.comp_apply,
      List.prod_ofFn, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp
  · intro z _
    simp [cpow_neg, div_eq_mul_inv, mul_comm z]

/-- Exact Gamma-function representation of the generalized binomial coefficient
`Ring.choose (α + n - 1) n = Complex.Gamma (α + n) / (Complex.Gamma α * n!)` for `α ∉ ℤ≤0`. -/
theorem choose_add_sub_one_eq_gamma_div {α : ℂ} (hα : ∀ k : ℕ, α ≠ -(k : ℂ)) (n : ℕ) :
    Ring.choose (α + n - 1) n = Complex.Gamma (α + n) / (Complex.Gamma α * (n.factorial : ℂ)) := by
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmult : (n.factorial : ℂ) * Ring.choose (α + n - 1) n = (ascPochhammer ℂ n).eval α := by
    rw [← Ring.multichoose_eq, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval]
  rw [← Complex.Gamma_add_nat_div_Gamma_eq α hα] at hmult
  rw [eq_div_iff (mul_ne_zero (Complex.Gamma_ne_zero hα) hfac)]
  have hmul : Ring.choose (α + n - 1) n * (Complex.Gamma α * (n.factorial : ℂ)) =
      Complex.Gamma α * ((n.factorial : ℂ) * Ring.choose (α + n - 1) n) := by ring
  rw [hmul, hmult, mul_div_cancel₀ _ (Complex.Gamma_ne_zero hα)]

/-- **Standard Algebraic Scale Asymptotics**
(`[FlajoletSedgewick2009, Section VI.2, Theorem VI.1, p. 381]`, leading term):
for any `α : ℂ` with `α ∉ {0, -1, -2, …}`, the `n`-th Taylor coefficient of `(1 - z) ^ (-α)`
satisfies `Ring.choose (α + n - 1) n ~ (n : ℂ) ^ (α - 1) / Complex.Gamma α` as `n → ∞`. -/
theorem standardScale_isEquivalent {α : ℂ} (hα : ∀ k : ℕ, α ≠ -(k : ℂ)) :
    (fun n : ℕ => Ring.choose (α + n - 1) n) ~[atTop]
      fun n : ℕ => (n : ℂ) ^ (α - 1) / Complex.Gamma α := by
  have hΓ : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero hα
  have hne : ∀ᶠ n : ℕ in atTop, (n : ℂ) ^ (α - 1) / Complex.Gamma α ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega)))) hΓ
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  have hratio : ∀ᶠ n : ℕ in atTop,
      Ring.choose (α + n - 1) n / ((n : ℂ) ^ (α - 1) / Complex.Gamma α) =
        Complex.Gamma α * ((n : ℂ) / (α + n)) * (Complex.GammaSeq α n)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hαn : α + n ≠ 0 := fun h => hα n (eq_neg_of_add_eq_zero_left h)
    have hprod_ne : (∏ j ∈ Finset.range n, (α + j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ h => hα j (eq_neg_of_add_eq_zero_left h)
    have hch : Ring.choose (α + n - 1) n = (∏ j ∈ Finset.range n, (α + j)) / (n.factorial : ℂ) := by
      have hm : (n.factorial : ℂ) * Ring.choose (α + n - 1) n = (ascPochhammer ℂ n).eval α := by
        rw [← Ring.multichoose_eq, ← nsmul_eq_mul,
          Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
          Polynomial.ascPochhammer_smeval_eq_eval]
      have hpoch : ∀ m : ℕ, (ascPochhammer ℂ m).eval α =
          ∏ j ∈ Finset.range m, (α + j) := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_natCast, ih, Finset.prod_range_succ]
      rw [hpoch n] at hm
      exact eq_div_of_mul_eq hfac (by rw [mul_comm]; exact hm)
    have hpow : (n : ℂ) ^ (α - 1) = (n : ℂ) ^ α / (n : ℂ) := by
      rw [cpow_sub _ _ hn0, cpow_one]
    have hseq : Complex.GammaSeq α n =
        (n : ℂ) ^ α * (n.factorial : ℂ) / ((∏ j ∈ Finset.range n, (α + j)) * (α + n)) := by
      simp only [Complex.GammaSeq, Finset.prod_range_succ]
    have hcpow_ne : (n : ℂ) ^ α ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn0)
    rw [hch, hpow, hseq]
    field_simp [hΓ, hn0, hfac, hαn, hprod_ne, hcpow_ne]
  have hdiv : Tendsto (fun n : ℕ => (n : ℂ) / (α + n)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => α / (n : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_div, Complex.norm_natCast] using
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (1 + α / (n : ℂ))⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero, inv_one] using
        ((tendsto_const_nhds (x := (1 : ℂ))).add hinv).inv₀ (by norm_num)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (1 : ℂ) + α / (n : ℂ) = (α + n) / (n : ℂ) by rw [add_div, div_self hn0, add_comm],
      inv_div]
  have hlim : Tendsto
      (fun n : ℕ => Complex.Gamma α * ((n : ℂ) / (α + n)) * (Complex.GammaSeq α n)⁻¹)
      atTop (𝓝 1) := by
    have h3 := ((tendsto_const_nhds (x := Complex.Gamma α)).mul hdiv).mul
      ((Complex.GammaSeq_tendsto_Gamma α).inv₀ hΓ)
    simpa only [mul_one, mul_inv_cancel₀ hΓ] using h3
  exact hlim.congr' (hratio.mono fun _ h => h.symm)

end StandardScale

section HankelContour

/-- Fundamental theorem of calculus along the radial segment `[z₀, z]` inside an open convex set. -/
private lemma radial_deriv_integral_eq {V : Set ℂ} {h : ℂ → ℂ} (hVo : IsOpen V)
    {z₀ z : ℂ} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, z₀ + (t : ℂ) * (z - z₀) ∈ V)
    (hh : DifferentiableOn ℂ h V) :
    (∫ t in (0 : ℝ)..1,
        h (z₀ + (t : ℂ) * (z - z₀)) + (t : ℂ) * (z - z₀) * deriv h (z₀ + (t : ℂ) * (z - z₀))) =
      h z := by
  have hcont : ContinuousOn (fun t : ℝ =>
      h (z₀ + (t : ℂ) * (z - z₀)) + (t : ℂ) * (z - z₀) * deriv h (z₀ + (t : ℂ) * (z - z₀)))
      (Icc 0 1) :=
    (hh.continuousOn.comp (by fun_prop) fun t ht => hseg t ht).add
      ((Complex.continuous_ofReal.continuousOn.mul continuousOn_const).mul
        ((hh.deriv hVo).continuousOn.comp (by fun_prop) fun t ht => hseg t ht))
  have hφ : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (t : ℂ) * h (z₀ + (t : ℂ) * (z - z₀)))
        (h (z₀ + (t : ℂ) * (z - z₀)) +
          (t : ℂ) * (z - z₀) * deriv h (z₀ + (t : ℂ) * (z - z₀))) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hhd : HasDerivAt h (deriv h (z₀ + (t : ℂ) * (z - z₀))) (z₀ + (t : ℂ) * (z - z₀)) :=
      (hh.differentiableAt (hVo.mem_nhds (hseg t ht))).hasDerivAt
    have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id (t : ℂ)).comp_ofReal
    have hlin : HasDerivAt (fun s : ℝ => z₀ + (s : ℂ) * (z - z₀)) (z - z₀) t := by
      simpa only [one_mul] using (hof.mul_const (z - z₀)).const_add z₀
    exact (hof.mul (hhd.scomp t hlin)).congr_deriv
      (by simp only [Function.comp_apply, smul_eq_mul]; ring)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ
    (hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
  simpa only [Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul,
    sub_zero] using heq

/-- Uniform local bound on the parametric derivative `w ↦ ∂_w [(w - z₀) * h (z₀ + t * (w - z₀))]`
for `w ∈ closedBall z r` and `t ∈ [0, 1]`. -/
private lemma radial_integrand_deriv_bound {V : Set ℂ} {h : ℂ → ℂ} (hVo : IsOpen V)
    {z₀ z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hseg : ∀ w ∈ closedBall z r, ∀ t ∈ Icc (0 : ℝ) 1, z₀ + (t : ℂ) * (w - z₀) ∈ V)
    (hh : DifferentiableOn ℂ h V) :
    ∃ B : ℝ, ∀ t ∈ Ι (0 : ℝ) 1, ∀ w ∈ closedBall z r,
      ‖h (z₀ + (t : ℂ) * (w - z₀)) +
        (t : ℂ) * (w - z₀) * deriv h (z₀ + (t : ℂ) * (w - z₀))‖ ≤ B := by
  let γ : ℂ × ℝ → ℂ := fun p => z₀ + (p.2 : ℂ) * (p.1 - z₀)
  have hK_sub : γ '' (closedBall z r ×ˢ Icc (0 : ℝ) 1) ⊆ V := by
    rintro _ ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩; exact hseg w hw t ht
  have hK_comp : IsCompact (γ '' (closedBall z r ×ˢ Icc (0 : ℝ) 1)) :=
    ((isCompact_closedBall z r).prod isCompact_Icc).image (by fun_prop)
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hh.continuousOn.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn
    ((hh.deriv hVo).continuousOn.mono hK_sub)
  refine ⟨max M₁ 0 + (‖z - z₀‖ + r) * max M₂ 0, fun t ht w hw => ?_⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by simpa [uIoc_of_le zero_le_one] using ht)
  have hmem : γ (w, t) ∈ γ '' (closedBall z r ×ˢ Icc (0 : ℝ) 1) := ⟨(w, t), ⟨hw, htI⟩, rfl⟩
  have hw_norm : ‖w - z₀‖ ≤ ‖z - z₀‖ + r := by
    rw [show w - z₀ = (w - z) + (z - z₀) by ring]
    linarith [norm_add_le (w - z) (z - z₀), mem_closedBall_iff_norm.mp hw]
  have ht_norm : ‖(t : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg htI.1]; exact htI.2
  have h2 : ‖(t : ℂ) * (w - z₀) * deriv h (γ (w, t))‖ ≤ (‖z - z₀‖ + r) * max M₂ 0 := by
    rw [norm_mul, norm_mul]
    calc ‖(t : ℂ)‖ * ‖w - z₀‖ * ‖deriv h (γ (w, t))‖
        ≤ 1 * (‖z - z₀‖ + r) * max M₂ 0 := by
          gcongr; exact (hM₂ _ hmem).trans (le_max_left M₂ 0)
      _ = (‖z - z₀‖ + r) * max M₂ 0 := by ring
  exact (norm_add_le _ _).trans (add_le_add ((hM₁ _ hmem).trans (le_max_left _ _)) h2)

/-- Every holomorphic function on an open convex set `V ⊆ ℂ` has a holomorphic primitive on `V`,
constructed via radial integration from a basepoint `z₀ ∈ V`. -/
private lemma isExactOn_of_convex {V : Set ℂ} {h : ℂ → ℂ} (hVo : IsOpen V) (hVc : Convex ℝ V)
    {z₀ : ℂ} (hz₀ : z₀ ∈ V) (hh : DifferentiableOn ℂ h V) :
    ∃ F : ℂ → ℂ, ∀ z ∈ V, HasDerivAt F (h z) z := by
  let F : ℂ → ℂ := fun z => ∫ t in (0 : ℝ)..1, (z - z₀) * h (z₀ + (t : ℂ) * (z - z₀))
  refine ⟨F, fun z hz => ?_⟩
  obtain ⟨r', hr', hball⟩ := Metric.isOpen_iff.mp hVo z hz
  set r : ℝ := r' / 2
  have hr : 0 < r := half_pos hr'
  have hcb : closedBall z r ⊆ V := (closedBall_subset_ball (half_lt_self hr')).trans hball
  have hseg : ∀ w ∈ closedBall z r, ∀ t ∈ Icc (0 : ℝ) 1, z₀ + (t : ℂ) * (w - z₀) ∈ V := by
    intro w hw t ht
    have heq : z₀ + (t : ℂ) * (w - z₀) = (1 - t) • z₀ + t • w := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [heq]
    exact hVc hz₀ (hcb hw) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let G : ℂ → ℝ → ℂ := fun w t => (w - z₀) * h (z₀ + (t : ℂ) * (w - z₀))
  let G' : ℂ → ℝ → ℂ := fun w t =>
    h (z₀ + (t : ℂ) * (w - z₀)) + (t : ℂ) * (w - z₀) * deriv h (z₀ + (t : ℂ) * (w - z₀))
  have hcontG : ∀ w ∈ closedBall z r, ContinuousOn (G w) (Icc (0 : ℝ) 1) := fun w hw =>
    continuousOn_const.mul (hh.continuousOn.comp (by fun_prop) fun t ht => hseg w hw t ht)
  have hcontG' : ContinuousOn (G' z) (Icc (0 : ℝ) 1) :=
    (hh.continuousOn.comp (by fun_prop) fun t ht => hseg z (mem_closedBall_self hr.le) t ht).add
      ((Complex.continuous_ofReal.continuousOn.mul continuousOn_const).mul
        ((hh.deriv hVo).continuousOn.comp (by fun_prop) fun t ht =>
          hseg z (mem_closedBall_self hr.le) t ht))
  have hderiv_w : ∀ t ∈ Ι (0 : ℝ) 1, ∀ w ∈ closedBall z r,
      HasDerivAt (fun w => G w t) (G' w t) w := by
    intro t ht w hw
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by simpa [uIoc_of_le zero_le_one] using ht)
    have hhd : HasDerivAt h (deriv h (z₀ + (t : ℂ) * (w - z₀))) (z₀ + (t : ℂ) * (w - z₀)) :=
      (hh.differentiableAt (hVo.mem_nhds (hseg w hw t htI))).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ => z₀ + (t : ℂ) * (w - z₀)) (t : ℂ) w := by
      have h1 : HasDerivAt (fun w : ℂ => w - z₀) 1 w := (hasDerivAt_id w).sub_const z₀
      simpa only [mul_one] using (h1.const_mul (t : ℂ)).const_add z₀
    have hcomp : HasDerivAt (fun w : ℂ => h (z₀ + (t : ℂ) * (w - z₀)))
        (deriv h (z₀ + (t : ℂ) * (w - z₀)) * (t : ℂ)) w := hhd.comp w hlin
    have hmul : HasDerivAt (fun w : ℂ => (w - z₀) * h (z₀ + (t : ℂ) * (w - z₀)))
        (1 * h (z₀ + (t : ℂ) * (w - z₀)) +
          (w - z₀) * (deriv h (z₀ + (t : ℂ) * (w - z₀)) * (t : ℂ))) w :=
      ((hasDerivAt_id w).sub_const z₀).mul hcomp
    exact hmul.congr_deriv (by dsimp only [G']; ring)
  obtain ⟨B, hbound⟩ := radial_integrand_deriv_bound hVo hr.le hseg hh
  have hF_deriv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (closedBall_mem_nhds z hr)
    (eventually_of_mem (closedBall_mem_nhds z hr) fun w hw =>
      (hcontG w hw).aestronglyMeasurable measurableSet_Icc |>.mono_measure
        (Measure.restrict_mono (by simp [Ioc_subset_Icc_self]) le_rfl))
    ((hcontG z (mem_closedBall_self hr.le)).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    (hcontG'.aestronglyMeasurable measurableSet_Icc |>.mono_measure
      (Measure.restrict_mono (by simp [Ioc_subset_Icc_self]) le_rfl))
    (Eventually.of_forall hbound)
    intervalIntegrable_const
    (Eventually.of_forall hderiv_w)).2
  rwa [radial_deriv_integral_eq hVo (hseg z (mem_closedBall_self hr.le)) hh] at hF_deriv

/-- Fundamental theorem of calculus along a continuously differentiable curve `γ : ℝ → ℂ`
lying inside a domain `V` on which `F` is a holomorphic primitive of `h`. -/
private lemma intervalIntegral_comp_deriv_eq_sub {V : Set ℂ} {F h : ℂ → ℂ} {γ γ' : ℝ → ℂ}
    {a b : ℝ} (hF : ∀ z ∈ V, HasDerivAt F (h z) z) (hh : ContinuousOn h V)
    (hγV : ∀ t ∈ uIcc a b, γ t ∈ V)
    (hγd : ∀ t ∈ uIcc a b, HasDerivAt γ (γ' t) t)
    (hγ'c : ContinuousOn γ' (uIcc a b)) :
    (∫ t in a..b, γ' t * h (γ t)) = F (γ b) - F (γ a) := by
  have hcomp : ∀ t ∈ uIcc a b, HasDerivAt (fun t => F (γ t)) (γ' t * h (γ t)) t := fun t ht => by
    have h1 : HasDerivAt (F ∘ γ) (γ' t • h (γ t)) t :=
      (hF (γ t) (hγV t ht)).scomp t (hγd t ht)
    simpa only [Function.comp_def, smul_eq_mul] using h1
  have hγc : ContinuousOn γ (uIcc a b) := fun t ht =>
    (hγd t ht).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun t => γ' t * h (γ t)) volume a b :=
    (hγ'c.mul (hh.comp hγc hγV)).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint

/-- Open convex upper (`sgn = 1`) and lower (`sgn = -1`) half-wedge subdomains of
`deltaDomain R φ \ {0}` used to deform the Cauchy circle onto the Hankel contour. -/
private def wedgeHalf (R φ' sgn : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ < R ∧ 0 < z.re ∧ (z - 1).re * Real.sin φ' < sgn * (z - 1).im * Real.cos φ'}

private lemma isOpen_wedgeHalf (R φ' sgn : ℝ) : IsOpen (wedgeHalf R φ' sgn) := by
  have heq : wedgeHalf R φ' sgn =
      {z : ℂ | ‖z‖ < R} ∩ ({z : ℂ | 0 < z.re} ∩
        {z : ℂ | (z - 1).re * Real.sin φ' < sgn * (z - 1).im * Real.cos φ'}) := by
    ext z; rfl
  rw [heq]
  exact (isOpen_lt continuous_norm continuous_const).inter <|
    (isOpen_lt continuous_const Complex.continuous_re).inter <|
      isOpen_lt (by fun_prop) (by fun_prop)

private lemma convex_wedgeHalf (R φ' sgn : ℝ) : Convex ℝ (wedgeHalf R φ' sgn) := by
  have h1 : Convex ℝ {z : ℂ | ‖z‖ < R} := by
    simpa only [ball_zero_eq] using convex_ball (0 : ℂ) R
  have h2 : Convex ℝ {z : ℂ | 0 < z.re} := convex_halfSpace_re_gt 0
  have h3 : Convex ℝ {z : ℂ | (z - 1).re * Real.sin φ' < sgn * (z - 1).im * Real.cos φ'} := by
    let L : ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun z => z.re * Real.sin φ' - sgn * z.im * Real.cos φ'
        map_add' := fun x y => by simp only [add_re, add_im]; ring
        map_smul' := fun c x => by simp only [smul_re, smul_im, RingHom.id_apply]; ring }
    have heq : {z : ℂ | (z - 1).re * Real.sin φ' < sgn * (z - 1).im * Real.cos φ'} =
        {z : ℂ | L z < Real.sin φ'} := by
      ext z
      simp only [mem_ofPred_eq, L, LinearMap.coe_mk, AddHom.coe_mk, sub_re, one_re, sub_im, one_im,
        sub_zero]
      constructor <;> intro h <;> linarith
    rw [heq]
    exact convex_halfSpace_lt L.isLinear _
  exact h1.inter (h2.inter h3)

private lemma wedgeHalf_subset_deltaDomain {R φ φ' sgn : ℝ} (hφ₀ : 0 < φ) (hφφ' : φ < φ')
    (hφ' : φ' < Real.pi / 2) (hsgn : |sgn| ≤ 1) :
    wedgeHalf R φ' sgn ⊆ deltaDomain R φ \ {0} := by
  rintro z ⟨hnorm, hre, hwedge⟩
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_re] at hre
    exact lt_irrefl 0 hre
  have hw0 : z - 1 ≠ 0 := by
    intro h
    simp only [h, zero_re, zero_mul, zero_im, mul_zero, lt_self_iff_false] at hwedge
  refine ⟨⟨hnorm, sub_ne_zero.mp hw0, ?_⟩, hz0⟩
  by_contra hle
  have habs : |Complex.arg (z - 1)| ≤ φ := not_lt.mp hle
  have hsin_φ' : 0 < Real.sin φ' :=
    Real.sin_pos_of_pos_of_lt_pi (hφ₀.trans hφφ') (by linarith [Real.pi_pos])
  have hcos_φ' : 0 < Real.cos φ' :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'⟩
  have hcos_le : Real.cos φ ≤ Real.cos (Complex.arg (z - 1)) := by
    rw [← Real.cos_abs (Complex.arg (z - 1))]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, abs_arg_le_pi _⟩
      ⟨hφ₀.le, by linarith [Real.pi_pos]⟩ habs
  have hsin_le : |Real.sin (Complex.arg (z - 1))| ≤ Real.sin φ := by
    have hmono := Real.strictMonoOn_sin.monotoneOn
    rcases le_or_gt 0 (Complex.arg (z - 1)) with harg0 | harg0
    · rw [abs_of_nonneg harg0] at habs
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi harg0
        (habs.trans (by linarith [Real.pi_pos])))]
      exact hmono ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], by linarith⟩
        habs
    · rw [abs_of_neg harg0] at habs
      have hneg : -Complex.arg (z - 1) ≤ Real.pi := habs.trans (by linarith [Real.pi_pos])
      rw [← abs_neg, ← Real.sin_neg, abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hneg)]
      exact hmono ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], by linarith⟩
        habs
  have hnorm_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr hw0
  have him_le : sgn * (z - 1).im ≤ ‖z - 1‖ * Real.sin φ := by
    calc sgn * (z - 1).im ≤ |sgn * (z - 1).im| := le_abs_self _
      _ = |sgn| * |(z - 1).im| := abs_mul _ _
      _ ≤ 1 * |(z - 1).im| := by gcongr
      _ = ‖z - 1‖ * |Real.sin (Complex.arg (z - 1))| := by
        rw [one_mul, ← norm_mul_sin_arg, abs_mul, abs_norm]
      _ ≤ ‖z - 1‖ * Real.sin φ := by gcongr
  have hre_ge : ‖z - 1‖ * Real.cos φ ≤ (z - 1).re := by
    rw [← norm_mul_cos_arg]
    exact mul_le_mul_of_nonneg_left hcos_le hnorm_pos.le
  have hdiff : 0 < Real.sin (φ' - φ) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hφφ') (by linarith [Real.pi_pos])
  rw [Real.sin_sub] at hdiff
  have h1 : sgn * (z - 1).im * Real.cos φ' ≤ ‖z - 1‖ * Real.sin φ * Real.cos φ' :=
    mul_le_mul_of_nonneg_right him_le hcos_φ'.le
  have h2 : ‖z - 1‖ * Real.cos φ * Real.sin φ' ≤ (z - 1).re * Real.sin φ' :=
    mul_le_mul_of_nonneg_right hre_ge hsin_φ'.le
  nlinarith

/-- Converts the half-space inequality `z.re * sin φ < |z.im| * cos φ` (with `z.re > 0` and
`0 < φ < π / 2`) into the cosine characterization `z.re < ‖z‖ * cos φ`. -/
private lemma re_lt_norm_mul_cos_of_re_sin_lt_abs_im_cos {z : ℂ} {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ : φ < Real.pi / 2) (hre : 0 < z.re)
    (h : z.re * Real.sin φ < |z.im| * Real.cos φ) : z.re < ‖z‖ * Real.cos φ := by
  have hcos_φ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ⟩
  have hsin_φ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])
  have hns : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have htrig := Real.sin_sq_add_cos_sq φ
  have hsq1 : (z.re * Real.sin φ) ^ 2 < (|z.im| * Real.cos φ) ^ 2 :=
    sq_lt_sq' (by nlinarith [abs_nonneg z.im]) h
  rw [mul_pow, mul_pow, sq_abs] at hsq1
  have hsq2 : z.re ^ 2 < (‖z‖ * Real.cos φ) ^ 2 := by rw [mul_pow, hns]; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (norm_nonneg _) hcos_φ.le) hsq2

/-- The outer polar rectangle `[log r₀, log R₁] × [ψ₀, 2π - ψ₀]` maps into `deltaDomain R φ \ {0}`
under `w ↦ exp w` when `R₁ e^{i ψ₀} = 1 + δ e^{i θ}` with `φ < θ < π / 2` and `1 < R₁ < R`. -/
private lemma polar_rect_subset_deltaDomain {R R₁ φ θ δ ψ₀ r₀ : ℝ}
    (hR₁ : 1 < R₁) (hR₁R : R₁ < R) (hφ₀ : 0 < φ) (hφθ : φ < θ) (hθ : θ < Real.pi / 2)
    (hδ : 0 < δ) (hψ₀_pos : 0 < ψ₀) (hψ₀_lt : ψ₀ < Real.pi / 2)
    (hP_re : R₁ * Real.cos ψ₀ = 1 + δ * Real.cos θ)
    (hP_im : R₁ * Real.sin ψ₀ = δ * Real.sin θ)
    (hr₀ : 0 < r₀) (hr₀_le : r₀ ≤ R₁) :
    ∀ w ∈ [[Real.log r₀, Real.log R₁]] ×ℂ [[ψ₀, 2 * Real.pi - ψ₀]],
      Complex.exp w ∈ deltaDomain R φ \ {0} := by
  rintro w ⟨hu, hψ⟩
  rw [uIcc_of_le (Real.log_le_log hr₀ hr₀_le)] at hu
  rw [uIcc_of_le (by linarith [Real.pi_pos])] at hψ
  simp only [mem_preimage, mem_Icc] at hu hψ
  set r : ℝ := Real.exp w.re
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ R₁ := by
    simpa only [r, Real.exp_log (zero_lt_one.trans hR₁)] using Real.exp_le_exp.mpr hu.2
  have hnorm : ‖Complex.exp w‖ = r := Complex.norm_exp w
  refine ⟨⟨hnorm.symm ▸ hr_le.trans_lt hR₁R, ?_⟩, Complex.exp_ne_zero w⟩
  rw [ne_one_and_lt_abs_arg_iff hφ₀.le (by linarith [Real.pi_pos])]
  have hcos_le : Real.cos w.im ≤ Real.cos ψ₀ := by
    rcases le_or_gt w.im Real.pi with hle | hgt
    · exact Real.strictAntiOn_cos.antitoneOn ⟨hψ₀_pos.le, by linarith [Real.pi_pos]⟩
        ⟨by linarith [hψ.1], hle⟩ hψ.1
    · rw [← Real.cos_two_pi_sub]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hψ₀_pos.le, by linarith [Real.pi_pos]⟩
        ⟨by linarith [hψ.2], by linarith⟩ (by linarith [hψ.2])
  have hcos_ψ₀_lt : Real.cos ψ₀ < 1 := by
    simpa only [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hψ₀_pos.le, by linarith [Real.pi_pos]⟩ hψ₀_pos
  have hexp_re : (Complex.exp w).re = r * Real.cos w.im := Complex.exp_re w
  have hexp_im : (Complex.exp w).im = r * Real.sin w.im := Complex.exp_im w
  have hsin_φ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])
  have hcos_φ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφθ.trans hθ⟩
  by_cases hre_pos : 0 < (Complex.exp w - 1).re
  · refine re_lt_norm_mul_cos_of_re_sin_lt_abs_im_cos hφ₀ (hφθ.trans hθ) hre_pos ?_
    have hcos_pos : 0 < Real.cos w.im := by
      simp only [sub_re, one_re, hexp_re] at hre_pos; nlinarith
    have hcos_ψ₀_pos : 0 < Real.cos ψ₀ := hcos_pos.trans_le hcos_le
    have hsin_ψ₀_pos : 0 < Real.sin ψ₀ :=
      Real.sin_pos_of_pos_of_lt_pi hψ₀_pos (by linarith [Real.pi_pos])
    have habs_sin : Real.sin ψ₀ ≤ |Real.sin w.im| := by
      have := Real.sin_sq_add_cos_sq ψ₀; have := Real.sin_sq_add_cos_sq w.im
      nlinarith [sq_abs (Real.sin w.im), abs_nonneg (Real.sin w.im)]
    have hdiff : 0 < Real.sin (θ - φ) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hφθ) (by linarith [Real.pi_pos])
    rw [Real.sin_sub] at hdiff
    simp only [sub_re, one_re, sub_im, one_im, sub_zero, hexp_re, hexp_im, abs_mul,
      abs_of_pos hr_pos]
    have hR₁_pos : 0 < R₁ := zero_lt_one.trans hR₁
    have hstep : R₁ * (r * Real.cos w.im - 1) ≤ r * (δ * Real.cos θ) := by
      have h2 : R₁ * Real.cos w.im ≤ 1 + δ * Real.cos θ := by
        rw [← hP_re]; exact mul_le_mul_of_nonneg_left hcos_le hR₁_pos.le
      nlinarith
    have hstep4 : r * δ * Real.sin θ * Real.cos φ ≤ R₁ * (r * |Real.sin w.im| * Real.cos φ) := by
      have h1 : δ * Real.sin θ ≤ R₁ * |Real.sin w.im| := by
        rw [← hP_im]; exact mul_le_mul_of_nonneg_left habs_sin hR₁_pos.le
      nlinarith [mul_pos hr_pos hcos_φ]
    nlinarith [mul_pos hr_pos hδ]
  · have hne1 : Complex.exp w ≠ 1 := fun h1 => by
      have hre1 : (Complex.exp w).re = 1 := by rw [h1, one_re]
      have hnorm1 : r = 1 := by rw [← hnorm, h1, norm_one]
      rw [hexp_re, hnorm1, one_mul] at hre1; linarith
    have hpos : 0 < ‖Complex.exp w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
    nlinarith [not_lt.mp hre_pos]

/-- Monotonicity of `‖1 + t * e^{i (sgn * θ)}‖` along a Hankel ray `0 ≤ t ≤ δ`. -/
private lemma norm_one_add_ray_le {θ δ t sgn : ℝ} (hθ₀ : 0 < θ) (hθ : θ < Real.pi / 2)
    (hsgn : sgn = 1 ∨ sgn = -1) (ht₀ : 0 ≤ t) (htδ : t ≤ δ) :
    ‖1 + (t : ℂ) * Complex.exp ((sgn * θ : ℝ) * I)‖ ≤
      ‖1 + (δ : ℂ) * Complex.exp ((θ : ℝ) * I)‖ := by
  have hcos_θ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  have hcs : Real.cos (sgn * θ) = Real.cos θ := by
    rcases hsgn with rfl | rfl <;> simp [Real.cos_neg]
  have hsq : ‖1 + (t : ℂ) * Complex.exp ((sgn * θ : ℝ) * I)‖ ^ 2 ≤
      ‖1 + (δ : ℂ) * Complex.exp ((θ : ℝ) * I)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add, mul_re, mul_im, ofReal_re, ofReal_im,
      zero_mul, sub_zero, add_zero, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    have h1 := Real.sin_sq_add_cos_sq (sgn * θ)
    have h2 := Real.sin_sq_add_cos_sq θ
    have hpoly1 : (1 + t * Real.cos (sgn * θ)) * (1 + t * Real.cos (sgn * θ)) +
        t * Real.sin (sgn * θ) * (t * Real.sin (sgn * θ)) = 1 + 2 * t * Real.cos θ + t ^ 2 := by
      have : (1 + t * Real.cos (sgn * θ)) * (1 + t * Real.cos (sgn * θ)) +
          t * Real.sin (sgn * θ) * (t * Real.sin (sgn * θ)) =
          1 + 2 * t * Real.cos (sgn * θ) +
            t ^ 2 * (Real.sin (sgn * θ) ^ 2 + Real.cos (sgn * θ) ^ 2) := by ring
      rw [this, h1, hcs, mul_one]
    have hpoly2 : (1 + δ * Real.cos θ) * (1 + δ * Real.cos θ) +
        δ * Real.sin θ * (δ * Real.sin θ) = 1 + 2 * δ * Real.cos θ + δ ^ 2 := by
      have : (1 + δ * Real.cos θ) * (1 + δ * Real.cos θ) +
          δ * Real.sin θ * (δ * Real.sin θ) =
          1 + 2 * δ * Real.cos θ + δ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      rw [this, h2, mul_one]
    rw [hpoly1, hpoly2]
    nlinarith
  nlinarith [norm_nonneg (1 + (t : ℂ) * Complex.exp ((sgn * θ : ℝ) * I)),
    norm_nonneg (1 + (δ : ℂ) * Complex.exp ((θ : ℝ) * I))]

/-- The inner circular arc `r₀ * e^{i (sgn * ψ)}` (`0 ≤ ψ ≤ ψ₀`) lies inside
`wedgeHalf R φ' sgn`. -/
private lemma mem_wedgeHalf_circle_arc {R φ' ψ₀ r₀ sgn : ℝ} (hR : 1 < R)
    (hφ'₀ : 0 < φ') (hφ' : φ' < Real.pi / 2) (hψ₀_pos : 0 < ψ₀) (hψ₀_lt : ψ₀ < Real.pi / 2)
    (hr₀ : 0 < r₀) (hr₀_lt : r₀ < 1) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∀ ψ ∈ uIcc (0 : ℝ) ψ₀, (r₀ : ℂ) * Complex.exp ((sgn * ψ : ℝ) * I) ∈ wedgeHalf R φ' sgn := by
  intro ψ hψ
  rw [uIcc_of_le hψ₀_pos.le] at hψ
  have hsin_φ' : 0 < Real.sin φ' := Real.sin_pos_of_pos_of_lt_pi hφ'₀ (by linarith [Real.pi_pos])
  have hcos_φ' : 0 < Real.cos φ' := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'⟩
  have hcos_p : 0 < Real.cos (sgn * ψ) := by
    refine Real.cos_pos_of_mem_Ioo ?_
    rcases hsgn with rfl | rfl <;> constructor <;> linarith [hψ.1, hψ.2]
  have hsin_nn : 0 ≤ sgn * Real.sin (sgn * ψ) := by
    rcases hsgn with rfl | rfl
    · simpa only [one_mul] using Real.sin_nonneg_of_nonneg_of_le_pi hψ.1 (by linarith [hψ.2])
    · simpa only [neg_mul, one_mul, Real.sin_neg, neg_neg] using
        Real.sin_nonneg_of_nonneg_of_le_pi hψ.1 (by linarith [hψ.2])
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀.le, norm_exp_ofReal_mul_I, mul_one]
    linarith
  · rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, exp_ofReal_mul_I_re]
    exact mul_pos hr₀ hcos_p
  · simp only [sub_re, one_re, sub_im, one_im, sub_zero, mul_re, mul_im, ofReal_re, ofReal_im,
      zero_mul, sub_zero, add_zero, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    have hre1 : r₀ * Real.cos (sgn * ψ) - 1 < 0 := by nlinarith [Real.cos_le_one (sgn * ψ)]
    have him_nn : 0 ≤ sgn * (r₀ * Real.sin (sgn * ψ)) := by
      rw [← mul_assoc, mul_comm sgn r₀, mul_assoc]; exact mul_nonneg hr₀.le hsin_nn
    nlinarith

/-- The indentation arc `1 + ε * e^{i (sgn * t)}` (`θ ≤ t ≤ π`) lies inside `wedgeHalf R φ' sgn`. -/
private lemma mem_wedgeHalf_indentation_arc {R φ' θ ε sgn : ℝ}
    (hφ'₀ : 0 < φ') (hφ'θ : φ' < θ) (hθ : θ < Real.pi / 2)
    (hε : 0 < ε) (hε1 : ε < 1) (hεR : 1 + ε < R) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∀ t ∈ uIcc Real.pi θ, 1 + (ε : ℂ) * Complex.exp ((sgn * t : ℝ) * I) ∈ wedgeHalf R φ' sgn := by
  intro t ht
  rw [uIcc_of_ge (by linarith [Real.pi_pos])] at ht
  have hsin_diff : 0 < Real.sin (t - φ') :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  refine ⟨?_, ?_, ?_⟩
  · calc ‖1 + (ε : ℂ) * Complex.exp ((sgn * t : ℝ) * I)‖
        ≤ ‖(1 : ℂ)‖ + ‖(ε : ℂ) * Complex.exp ((sgn * t : ℝ) * I)‖ := norm_add_le _ _
      _ = 1 + ε := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le,
            norm_exp_ofReal_mul_I, mul_one]
      _ < R := hεR
  · simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      exp_ofReal_mul_I_re]
    nlinarith [Real.neg_one_le_cos (sgn * t)]
  · simp only [add_sub_cancel_left, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
      add_zero, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    have htrig : sgn * (ε * Real.sin (sgn * t)) * Real.cos φ' -
        ε * Real.cos (sgn * t) * Real.sin φ' = ε * Real.sin (t - φ') := by
      rw [Real.sin_sub]
      rcases hsgn with rfl | rfl <;> simp only [one_mul, neg_mul, Real.sin_neg, Real.cos_neg] <;>
        ring
    nlinarith

/-- The Hankel ray `1 + t * e^{i (sgn * θ)}` (`ε ≤ t ≤ δ`) lies inside `wedgeHalf R φ' sgn`. -/
private lemma mem_wedgeHalf_hankel_ray {R R₁ φ' θ δ ε sgn : ℝ}
    (hR₁R : R₁ < R) (hφ'₀ : 0 < φ') (hφ'θ : φ' < θ) (hθ : θ < Real.pi / 2)
    (hP_norm : ‖1 + (δ : ℂ) * Complex.exp ((θ : ℝ) * I)‖ = R₁)
    (hε : 0 < ε) (hε_lt : ε < δ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∀ t ∈ uIcc ε δ, 1 + (t : ℂ) * Complex.exp ((sgn * θ : ℝ) * I) ∈ wedgeHalf R φ' sgn := by
  intro t ht
  rw [uIcc_of_le hε_lt.le] at ht
  have ht_pos : 0 < t := hε.trans_le ht.1
  have hcos_θ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  have hsin_diff : 0 < Real.sin (θ - φ') :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hφ'θ) (by linarith [Real.pi_pos])
  refine ⟨?_, ?_, ?_⟩
  · calc ‖1 + (t : ℂ) * Complex.exp ((sgn * θ : ℝ) * I)‖
        ≤ ‖1 + (δ : ℂ) * Complex.exp ((θ : ℝ) * I)‖ :=
          norm_one_add_ray_le (hφ'₀.trans hφ'θ) hθ hsgn ht_pos.le ht.2
      _ = R₁ := hP_norm
      _ < R := hR₁R
  · simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      exp_ofReal_mul_I_re]
    have hcs : Real.cos (sgn * θ) = Real.cos θ := by
      rcases hsgn with rfl | rfl <;> simp [Real.cos_neg]
    rw [hcs]; nlinarith
  · simp only [add_sub_cancel_left, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
      add_zero, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    have htrig : sgn * (t * Real.sin (sgn * θ)) * Real.cos φ' -
        t * Real.cos (sgn * θ) * Real.sin φ' = t * Real.sin (θ - φ') := by
      rw [Real.sin_sub]
      rcases hsgn with rfl | rfl <;> simp only [one_mul, neg_mul, Real.sin_neg, Real.cos_neg] <;>
        ring
    nlinarith

/-- Any radial bridge `exp (u + i * sgn * ψ₀)` (`log r₀ ≤ u ≤ log R₁`) connecting two points of the
convex wedge `wedgeHalf R φ' sgn` stays inside `wedgeHalf R φ' sgn`. -/
private lemma mem_wedgeHalf_radial_bridge {R R₁ φ' ψ₀ r₀ sgn : ℝ}
    (hr₀ : 0 < r₀) (hr₀_lt : r₀ < R₁)
    (hA : (r₀ : ℂ) * Complex.exp ((sgn * ψ₀ : ℝ) * I) ∈ wedgeHalf R φ' sgn)
    (hP : (R₁ : ℂ) * Complex.exp ((sgn * ψ₀ : ℝ) * I) ∈ wedgeHalf R φ' sgn) :
    ∀ u ∈ uIcc (Real.log r₀) (Real.log R₁),
      Complex.exp ((u : ℂ) + (sgn * ψ₀ : ℝ) * I) ∈ wedgeHalf R φ' sgn := by
  intro u hu
  rw [uIcc_of_le (Real.log_le_log hr₀ hr₀_lt.le)] at hu
  set r : ℝ := Real.exp u
  have hr_lo : r₀ ≤ r := by simpa only [r, Real.exp_log hr₀] using Real.exp_le_exp.mpr hu.1
  have hr_hi : r ≤ R₁ := by
    simpa only [r, Real.exp_log (hr₀.trans hr₀_lt)] using Real.exp_le_exp.mpr hu.2
  set μ : ℝ := (r - r₀) / (R₁ - r₀)
  have hden : 0 < R₁ - r₀ := sub_pos.mpr hr₀_lt
  have hμ0 : 0 ≤ μ := div_nonneg (sub_nonneg.mpr hr_lo) hden.le
  have hμ1 : μ ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hr_hi r₀)
  have heq : Complex.exp ((u : ℂ) + (sgn * ψ₀ : ℝ) * I) =
      (1 - μ) • ((r₀ : ℂ) * Complex.exp ((sgn * ψ₀ : ℝ) * I)) +
        μ • ((R₁ : ℂ) * Complex.exp ((sgn * ψ₀ : ℝ) * I)) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp]
    simp only [Complex.real_smul]
    have hr_comb : ((1 - μ : ℝ) : ℂ) * r₀ + (μ : ℂ) * R₁ = (r : ℂ) := by
      exact_mod_cast (show (1 - μ) * r₀ + μ * R₁ = r by simp only [μ]; field_simp [hden.ne']; ring)
    calc (r : ℂ) * Complex.exp ((sgn * ψ₀ : ℝ) * I)
        = (((1 - μ : ℝ) : ℂ) * r₀ + (μ : ℂ) * R₁) * Complex.exp ((sgn * ψ₀ : ℝ) * I) := by
          rw [hr_comb]
      _ = _ := by ring
  rw [heq]
  exact convex_wedgeHalf R φ' sgn hA hP (sub_nonneg.mpr hμ1) hμ0 (sub_add_cancel 1 μ)

/-- Half-contour identity inside the convex wedge `wedgeHalf R φ' sgn` (`sgn = ±1`): equates the
inner circular arc integral on `|z| = r₀` with the four-piece detour through `[r₀, 1 - ε]`, the
small indentation arc on `|z - 1| = ε`, the Hankel ray at angle `sgn * θ`, and the radial bridge
at angle `sgn * ψ₀`. -/
private lemma hankel_half_identity {h : ℂ → ℂ} {R R₁ φ φ' θ δ ψ₀ r₀ ε sgn : ℝ}
    (hR₁ : 1 < R₁) (hR₁R : R₁ < R) (hφ₀ : 0 < φ) (hφφ' : φ < φ') (hφ'θ : φ' < θ)
    (hθ : θ < Real.pi / 2) (hψ₀_pos : 0 < ψ₀) (hψ₀_lt : ψ₀ < Real.pi / 2)
    (hP_eq : (R₁ : ℂ) * Complex.exp ((sgn * ψ₀ : ℝ) * I) =
      1 + (δ : ℂ) * Complex.exp ((sgn * θ : ℝ) * I))
    (hP_norm : ‖1 + (δ : ℂ) * Complex.exp ((θ : ℝ) * I)‖ = R₁)
    (hr₀ : 0 < r₀) (hε : 0 < ε) (hε_lt : ε < δ) (hr₀_lt : r₀ < 1 - ε)
    (hεR : 1 + ε < R) (hsgn : sgn = 1 ∨ sgn = -1)
    (hh : DifferentiableOn ℂ h (deltaDomain R φ \ {0})) :
    (∫ ψ in (0 : ℝ)..ψ₀,
      ((sgn : ℂ) * I * r₀ * Complex.exp ((sgn * ψ : ℝ) * I)) *
        h (r₀ * Complex.exp ((sgn * ψ : ℝ) * I))) =
      (∫ x in r₀..(1 - ε), h (x : ℂ)) +
      (∫ t in Real.pi..θ, ((sgn : ℂ) * I * ε * Complex.exp ((sgn * t : ℝ) * I)) *
        h (1 + ε * Complex.exp ((sgn * t : ℝ) * I))) +
      (∫ t in ε..δ, Complex.exp ((sgn * θ : ℝ) * I) * h (1 + t * Complex.exp ((sgn * θ : ℝ) * I))) -
      (∫ u in Real.log r₀..Real.log R₁,
        Complex.exp ((u : ℂ) + (sgn * ψ₀ : ℝ) * I) *
          h (Complex.exp ((u : ℂ) + (sgn * ψ₀ : ℝ) * I))) := by
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hhV : DifferentiableOn ℂ h (wedgeHalf R φ' sgn) :=
    hh.mono (wedgeHalf_subset_deltaDomain hφ₀ hφφ' (hφ'θ.trans hθ) hsgn_abs.le)
  have hsin_φ' : 0 < Real.sin φ' :=
    Real.sin_pos_of_pos_of_lt_pi (hφ₀.trans hφφ') (by linarith [Real.pi_pos])
  have hmem_real : ∀ x ∈ uIcc r₀ (1 - ε), (x : ℂ) ∈ wedgeHalf R φ' sgn := by
    intro x hx; rw [uIcc_of_le hr₀_lt.le] at hx
    refine ⟨?_, by simpa only [ofReal_re] using hr₀.trans_le hx.1, ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg (hr₀.le.trans hx.1)]; linarith [hx.2]
    · simp only [sub_re, ofReal_re, one_re, sub_im, ofReal_im, one_im, sub_zero, mul_zero, zero_mul]
      nlinarith [hx.2]
  obtain ⟨F, hF⟩ := isExactOn_of_convex (isOpen_wedgeHalf R φ' sgn)
    (convex_wedgeHalf R φ' sgn) (hmem_real r₀ left_mem_uIcc) hhV
  have hmem_circle := mem_wedgeHalf_circle_arc (hR₁.trans hR₁R) (hφ₀.trans hφφ') (hφ'θ.trans hθ)
    hψ₀_pos hψ₀_lt hr₀ (by linarith) hsgn
  have hmem_arc := mem_wedgeHalf_indentation_arc (hφ₀.trans hφφ') hφ'θ hθ hε (by linarith) hεR hsgn
  have hmem_ray := mem_wedgeHalf_hankel_ray hR₁R (hφ₀.trans hφφ') hφ'θ hθ hP_norm hε hε_lt hsgn
  have hmem_rad := mem_wedgeHalf_radial_bridge hr₀ (by linarith)
    (hmem_circle ψ₀ right_mem_uIcc) (hP_eq ▸ hmem_ray δ right_mem_uIcc)
  have hof : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := fun x =>
    (hasDerivAt_id (x : ℂ)).comp_ofReal
  have hdexp : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (sgn * t : ℝ) * I) ((sgn : ℂ) * I) x := fun x => by
    simpa only [mul_one, Complex.ofReal_mul] using ((hof x).const_mul (sgn : ℂ)).mul_const I
  have hd1 : ∀ ψ ∈ uIcc (0 : ℝ) ψ₀,
      HasDerivAt (fun t : ℝ => (r₀ : ℂ) * Complex.exp ((sgn * t : ℝ) * I))
        ((sgn : ℂ) * I * r₀ * Complex.exp ((sgn * ψ : ℝ) * I)) ψ := fun ψ _ =>
    ((hdexp ψ).cexp.const_mul (r₀ : ℂ)).congr_deriv (by ring)
  have h1 := intervalIntegral_comp_deriv_eq_sub hF hhV.continuousOn hmem_circle hd1 (by fun_prop)
  simp only [mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h1
  have h2 := intervalIntegral_comp_deriv_eq_sub hF hhV.continuousOn hmem_real
    (fun x _ => hof x) (by fun_prop)
  simp only [one_mul] at h2
  have hd3 : ∀ t ∈ uIcc Real.pi θ,
      HasDerivAt (fun s : ℝ => 1 + (ε : ℂ) * Complex.exp ((sgn * s : ℝ) * I))
        ((sgn : ℂ) * I * ε * Complex.exp ((sgn * t : ℝ) * I)) t := fun t _ =>
    (((hdexp t).cexp.const_mul (ε : ℂ)).const_add 1).congr_deriv (by ring)
  have h3 := intervalIntegral_comp_deriv_eq_sub hF hhV.continuousOn hmem_arc hd3 (by fun_prop)
  have hpi : 1 + (ε : ℂ) * Complex.exp ((sgn * Real.pi : ℝ) * I) = ((1 - ε : ℝ) : ℂ) := by
    rcases hsgn with rfl | rfl <;>
      simp [Complex.exp_neg, Complex.exp_pi_mul_I, sub_eq_add_neg]
  rw [hpi] at h3
  have h4 := intervalIntegral_comp_deriv_eq_sub hF hhV.continuousOn hmem_ray
    (fun t _ => by
      simpa only [one_mul] using
        ((hof t).mul_const (Complex.exp ((sgn * θ : ℝ) * I))).const_add 1)
    (by fun_prop)
  have h5 := intervalIntegral_comp_deriv_eq_sub hF hhV.continuousOn hmem_rad
    (fun u _ => by simpa only [mul_one] using ((hof u).add_const ((sgn * ψ₀ : ℝ) * I)).cexp)
    (by fun_prop)
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (zero_lt_one.trans hR₁),
    Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr₀] at h5
  rw [h1, h2, h3, h4, h5, hP_eq]
  ring

/-- Cauchy-Goursat rectangle identity on `[log r₀, log R₁] × [ψ₀, 2π - ψ₀]` under `w ↦ exp w`. -/
private lemma polar_rect_integral_identity {h : ℂ → ℂ} {R R₁ φ θ δ ψ₀ r₀ : ℝ}
    (hR₁ : 1 < R₁) (hR₁R : R₁ < R) (hφ₀ : 0 < φ) (hφθ : φ < θ) (hθ : θ < Real.pi / 2)
    (hδ : 0 < δ) (hψ₀_pos : 0 < ψ₀) (hψ₀_lt : ψ₀ < Real.pi / 2)
    (hP_re : R₁ * Real.cos ψ₀ = 1 + δ * Real.cos θ)
    (hP_im : R₁ * Real.sin ψ₀ = δ * Real.sin θ)
    (hr₀ : 0 < r₀) (hr₀_le : r₀ ≤ R₁) (hh : DifferentiableOn ℂ h (deltaDomain R φ \ {0})) :
    (∫ ψ in ψ₀..(2 * Real.pi - ψ₀), I * r₀ * Complex.exp (ψ * I) * h (r₀ * Complex.exp (ψ * I))) =
      (∫ ψ in ψ₀..(2 * Real.pi - ψ₀), I * R₁ * Complex.exp (ψ * I) * h (R₁ * Complex.exp (ψ * I))) +
      (∫ u in Real.log r₀..Real.log R₁,
        Complex.exp ((u : ℂ) + ((1 * ψ₀ : ℝ) : ℂ) * I) *
          h (Complex.exp ((u : ℂ) + ((1 * ψ₀ : ℝ) : ℂ) * I))) -
      (∫ u in Real.log r₀..Real.log R₁,
        Complex.exp ((u : ℂ) + (((-1) * ψ₀ : ℝ) : ℂ) * I) *
          h (Complex.exp ((u : ℂ) + (((-1) * ψ₀ : ℝ) : ℂ) * I))) := by
  have hg_diff : DifferentiableOn ℂ (fun w : ℂ => Complex.exp w * h (Complex.exp w))
      ([[Real.log r₀, Real.log R₁]] ×ℂ [[ψ₀, 2 * Real.pi - ψ₀]]) :=
    Complex.differentiable_exp.differentiableOn.mul
      (hh.comp Complex.differentiable_exp.differentiableOn
        (polar_rect_subset_deltaDomain hR₁ hR₁R hφ₀ hφθ hθ hδ hψ₀_pos hψ₀_lt hP_re hP_im
          hr₀ hr₀_le))
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (fun w => Complex.exp w * h (Complex.exp w))
    ⟨Real.log r₀, ψ₀⟩ ⟨Real.log R₁, 2 * Real.pi - ψ₀⟩ hg_diff
  have hExp_2pi : ∀ u : ℝ,
      Complex.exp ((u : ℂ) + ((2 * Real.pi - ψ₀ : ℝ) : ℂ) * I) =
        Complex.exp ((u : ℂ) + (((-1) * ψ₀ : ℝ) : ℂ) * I) := fun u => by
    rw [show (u : ℂ) + ((2 * Real.pi - ψ₀ : ℝ) : ℂ) * I =
        ((u : ℂ) + (((-1) * ψ₀ : ℝ) : ℂ) * I) + 2 * Real.pi * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hR_exp : ∀ ψ : ℝ, Complex.exp ((Real.log R₁ : ℂ) + (ψ : ℂ) * I) =
      (R₁ : ℂ) * Complex.exp (ψ * I) := fun ψ => by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (zero_lt_one.trans hR₁)]
  have hr_exp : ∀ ψ : ℝ, Complex.exp ((Real.log r₀ : ℂ) + (ψ : ℂ) * I) =
      (r₀ : ℂ) * Complex.exp (ψ * I) := fun ψ => by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr₀]
  dsimp only at hrect
  simp only [smul_eq_mul, ← intervalIntegral.integral_const_mul, hExp_2pi, hR_exp, hr_exp,
    one_mul] at hrect ⊢
  have heq1 : (fun ψ : ℝ => I * (R₁ * Complex.exp (ψ * I) * h (R₁ * Complex.exp (ψ * I)))) =
      fun ψ : ℝ => I * R₁ * Complex.exp (ψ * I) * h (R₁ * Complex.exp (ψ * I)) := by ext ψ; ring
  have heq2 : (fun ψ : ℝ => I * (r₀ * Complex.exp (ψ * I) * h (r₀ * Complex.exp (ψ * I)))) =
      fun ψ : ℝ => I * r₀ * Complex.exp (ψ * I) * h (r₀ * Complex.exp (ψ * I)) := by ext ψ; ring
  rw [heq1, heq2] at hrect
  linear_combination -hrect

/-- Splits the circle integral `∮ z in C(0, r₀), h z` into `[0, ψ₀]`, `[ψ₀, 2π - ψ₀]`, and the
conjugate-mirrored lower arc `[0, ψ₀]`. -/
private lemma circleIntegral_split_symm {h : ℂ → ℂ} {R φ ψ₀ r₀ : ℝ}
    (hR : 1 ≤ R) (hφ : φ ≤ Real.pi / 2) (hr₀ : 0 < r₀) (hr₀1 : r₀ < 1)
    (hh : DifferentiableOn ℂ h (deltaDomain R φ \ {0})) :
    (∮ z in C(0, r₀), h z) =
      (∫ ψ in (0 : ℝ)..ψ₀,
        ((1 : ℝ) : ℂ) * I * r₀ * Complex.exp ((1 * ψ : ℝ) * I) *
          h (r₀ * Complex.exp ((1 * ψ : ℝ) * I))) +
      (∫ ψ in ψ₀..(2 * Real.pi - ψ₀),
        I * r₀ * Complex.exp (ψ * I) * h (r₀ * Complex.exp (ψ * I))) -
      (∫ ψ in (0 : ℝ)..ψ₀,
        ((-1 : ℝ) : ℂ) * I * r₀ * Complex.exp (((-1) * ψ : ℝ) * I) *
          h (r₀ * Complex.exp (((-1) * ψ : ℝ) * I))) := by
  have hc_cont : Continuous fun ψ : ℝ =>
      I * r₀ * Complex.exp (ψ * I) * h (r₀ * Complex.exp (ψ * I)) := by
    refine Continuous.mul (by fun_prop) (hh.continuousOn.comp_continuous (by fun_prop) fun ψ => ?_)
    have hnorm : ‖(r₀ : ℂ) * Complex.exp (ψ * I)‖ = r₀ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀.le, norm_exp_ofReal_mul_I, mul_one]
    refine ⟨ball_subset_deltaDomain hR hφ ?_, ?_⟩
    · rw [mem_ball_zero_iff, hnorm]
      exact hr₀1
    · rw [mem_singleton_iff, ← norm_eq_zero, hnorm]
      exact hr₀.ne'
  have hrew : (∮ z in C(0, r₀), h z) =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        I * r₀ * Complex.exp (ψ * I) * h (r₀ * Complex.exp (ψ * I)) := by
    simp only [circleIntegral, circleMap, zero_add, deriv_circleMap, smul_eq_mul]
    congr 1
    ext ψ
    ring
  have hbot_circle :
      (∫ ψ in (2 * Real.pi - ψ₀)..(2 * Real.pi),
        I * r₀ * Complex.exp (ψ * I) * h (r₀ * Complex.exp (ψ * I))) =
      -(∫ ψ in (0 : ℝ)..ψ₀,
        ((-1 : ℝ) : ℂ) * I * r₀ * Complex.exp (((-1) * ψ : ℝ) * I) *
          h (r₀ * Complex.exp (((-1) * ψ : ℝ) * I))) := by
    have hshift := intervalIntegral.integral_comp_sub_left
      (fun ψ : ℝ => I * r₀ * Complex.exp (ψ * I) * h (r₀ * Complex.exp (ψ * I))) (2 * Real.pi)
      (a := 0) (b := ψ₀)
    rw [sub_zero] at hshift
    rw [← hshift, ← intervalIntegral.integral_neg]
    congr 1
    ext ψ
    have hexp : Complex.exp (((2 * Real.pi - ψ : ℝ) : ℂ) * I) =
        Complex.exp (((-1) * ψ : ℝ) * I) := by
      have harg : ((2 * Real.pi - ψ : ℝ) : ℂ) * I =
          (((-1) * ψ : ℝ) : ℂ) * I + 2 * Real.pi * I := by
        push_cast
        ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
    push_cast
    ring
  rw [hrew,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc_cont.intervalIntegrable 0 (2 * Real.pi - ψ₀))
      (hc_cont.intervalIntegrable (2 * Real.pi - ψ₀) (2 * Real.pi)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc_cont.intervalIntegrable 0 ψ₀) (hc_cont.intervalIntegrable ψ₀ (2 * Real.pi - ψ₀)),
    hbot_circle]
  simp only [one_mul, ofReal_one, sub_eq_add_neg]

/-- Indented Hankel contour identity: deforms the circle integral `∮ z in C(0, r₀), h z` onto the
five-piece Hankel contour (outer arc at radius `R₁`, upper and lower rays at angles `±θ`, and
upper and lower indentation arcs at radius `ε` around `1`). -/
private lemma circleIntegral_eq_hankelContour {h : ℂ → ℂ} {R R₁ φ θ δ ψ₀ r₀ ε : ℝ}
    (hR₁ : 1 < R₁) (hR₁R : R₁ < R) (hφ₀ : 0 < φ) (hφθ : φ < θ) (hθ : θ < Real.pi / 2)
    (hδ : 0 < δ) (hψ₀_pos : 0 < ψ₀) (hψ₀_lt : ψ₀ < Real.pi / 2)
    (hP_re : R₁ * Real.cos ψ₀ = 1 + δ * Real.cos θ)
    (hP_im : R₁ * Real.sin ψ₀ = δ * Real.sin θ)
    (hr₀ : 0 < r₀) (hε : 0 < ε) (hε_lt : ε < δ) (hr₀_lt : r₀ < 1 - ε)
    (hεR : 1 + ε < R) (hh : DifferentiableOn ℂ h (deltaDomain R φ \ {0})) :
    (∮ z in C(0, r₀), h z) =
      (∫ ψ in ψ₀..(2 * Real.pi - ψ₀),
        I * R₁ * Complex.exp (ψ * I) * h (R₁ * Complex.exp (ψ * I))) +
      (∫ t in ε..δ, Complex.exp (θ * I) * h (1 + t * Complex.exp (θ * I))) -
      (∫ t in ε..δ, Complex.exp ((-θ : ℝ) * I) * h (1 + t * Complex.exp ((-θ : ℝ) * I))) -
      (∫ t in θ..Real.pi, I * ε * Complex.exp (t * I) * h (1 + ε * Complex.exp (t * I))) -
      (∫ t in (-Real.pi)..(-θ), I * ε * Complex.exp (t * I) * h (1 + ε * Complex.exp (t * I))) := by
  have hP_pos : (R₁ : ℂ) * Complex.exp ((1 * ψ₀ : ℝ) * I) =
      1 + (δ : ℂ) * Complex.exp ((1 * θ : ℝ) * I) := by
    apply Complex.ext <;>
      simp only [one_mul, mul_re, mul_im, ofReal_re, ofReal_im, add_re, add_im, one_re, one_im,
        exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero, zero_add,
        hP_re, hP_im]
  have hP_neg : (R₁ : ℂ) * Complex.exp (((-1) * ψ₀ : ℝ) * I) =
      1 + (δ : ℂ) * Complex.exp (((-1) * θ : ℝ) * I) := by
    apply Complex.ext
    · simp only [neg_one_mul, mul_re, ofReal_re, ofReal_im, add_re, one_re, exp_ofReal_mul_I_re,
        Real.cos_neg, zero_mul, sub_zero, hP_re]
    · simp only [neg_one_mul, mul_im, ofReal_re, ofReal_im, add_im, one_im, exp_ofReal_mul_I_im,
        Real.sin_neg, zero_mul, add_zero, zero_add, mul_neg, hP_im]
  have hP_norm : ‖1 + (δ : ℂ) * Complex.exp ((θ : ℝ) * I)‖ = R₁ := by
    have h1 : 1 + (δ : ℂ) * Complex.exp ((θ : ℝ) * I) = (R₁ : ℂ) * Complex.exp (ψ₀ * I) := by
      simpa only [one_mul] using hP_pos.symm
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans hR₁).le,
      norm_exp_ofReal_mul_I, mul_one]
  set φ' : ℝ := (φ + θ) / 2 with hφ'_def
  have htop := hankel_half_identity hR₁ hR₁R hφ₀ (by linarith : φ < φ') (by linarith : φ' < θ)
    hθ hψ₀_pos hψ₀_lt hP_pos hP_norm hr₀ hε hε_lt hr₀_lt hεR (Or.inl rfl) hh
  have hbot := hankel_half_identity hR₁ hR₁R hφ₀ (by linarith : φ < φ') (by linarith : φ' < θ)
    hθ hψ₀_pos hψ₀_lt hP_neg hP_norm hr₀ hε hε_lt hr₀_lt hεR (Or.inr rfl) hh
  have hrect := polar_rect_integral_identity hR₁ hR₁R hφ₀ hφθ hθ hδ hψ₀_pos hψ₀_lt hP_re hP_im
    hr₀ (by linarith) hh
  have hsplit := circleIntegral_split_symm (ψ₀ := ψ₀) (by linarith) (hφθ.trans hθ).le hr₀
    (by linarith) hh
  have harc_top :
      (∫ t in Real.pi..θ, ((1 : ℝ) : ℂ) * I * ε * Complex.exp ((1 * t : ℝ) * I) *
        h (1 + ε * Complex.exp ((1 * t : ℝ) * I))) =
      -(∫ t in θ..Real.pi, I * ε * Complex.exp (t * I) * h (1 + ε * Complex.exp (t * I))) := by
    rw [intervalIntegral.integral_symm θ Real.pi]; simp only [one_mul, ofReal_one]
  have harc_bot :
      (∫ t in Real.pi..θ, (((-1 : ℝ) : ℂ) * I * ε * Complex.exp (((-1) * t : ℝ) * I)) *
        h (1 + ε * Complex.exp (((-1) * t : ℝ) * I))) =
      (∫ t in (-Real.pi)..(-θ), I * ε * Complex.exp (t * I) * h (1 + ε * Complex.exp (t * I))) := by
    have hneg := intervalIntegral.integral_comp_neg
      (fun t : ℝ => I * ε * Complex.exp (t * I) * h (1 + ε * Complex.exp (t * I)))
      (a := θ) (b := Real.pi)
    rw [← hneg, intervalIntegral.integral_symm θ Real.pi, ← intervalIntegral.integral_neg]
    congr 1; ext t; simp only [neg_one_mul, ofReal_neg, ofReal_one]; ring
  rw [hsplit, hrect, htop, hbot, harc_top, harc_bot]
  simp only [one_mul, neg_one_mul]
  ring

/-- Elementary exponential bound `((1 - 1 / n) ^ (n + 1))⁻¹ ≤ exp 3` for `n ≥ 2`. -/
private lemma inv_one_sub_inv_pow_le_exp_three {n : ℕ} (hn : 2 ≤ n) :
    ((1 - (n : ℝ)⁻¹) ^ (n + 1))⁻¹ ≤ Real.exp 3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2n : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h1sub : (1 : ℝ) - (n : ℝ)⁻¹ ≠ 0 := by
    have : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hinv_eq : (1 - (n : ℝ)⁻¹)⁻¹ = 1 + ((n : ℝ) - 1)⁻¹ := by
    field_simp [hn_pos.ne', hnm1.ne', h1sub]
    ring
  have hstep2 : ((1 - (n : ℝ)⁻¹) ^ (n + 1))⁻¹ ≤ Real.exp (((n : ℝ) + 1) / ((n : ℝ) - 1)) := by
    rw [← inv_pow, hinv_eq]
    calc (1 + ((n : ℝ) - 1)⁻¹) ^ (n + 1)
        ≤ (Real.exp (((n : ℝ) - 1)⁻¹)) ^ (n + 1) := by
          gcongr
          linarith [Real.add_one_le_exp (((n : ℝ) - 1)⁻¹)]
      _ = Real.exp ((n + 1 : ℕ) * ((n : ℝ) - 1)⁻¹) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp (((n : ℝ) + 1) / ((n : ℝ) - 1)) := by
          push_cast
          rw [div_eq_mul_inv]
  have hratio3 : ((n : ℝ) + 1) / ((n : ℝ) - 1) ≤ 3 := by
    rw [div_le_iff₀ hnm1]
    linarith
  exact hstep2.trans (Real.exp_le_exp.mpr hratio3)

/-- Uniform bound on the upper and lower indentation arcs `|z - 1| = 1 / n` of the Hankel
contour. -/
private lemma hankel_arc_norm_le {f : ℂ → ℂ} {R φ θ α C η : ℝ} {n : ℕ}
    (hφ₀ : 0 < φ) (hφθ : φ < θ) (hθ : θ < Real.pi / 2)
    (hC : 0 ≤ C) (hn : 2 ≤ n) (hε_η : (n : ℝ)⁻¹ < η) (hεR : 1 + (n : ℝ)⁻¹ < R)
    (hf : ∀ z ∈ deltaDomain R φ, ‖z - 1‖ < η → ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α))
    (a b : ℝ) (hab : a ≤ b) (hlen : b - a ≤ Real.pi)
    (hangle : ∀ t ∈ Ioc a b, θ ≤ |t| ∧ |t| ≤ Real.pi) :
    ‖∫ t in a..b,
        I * ((n : ℝ)⁻¹ : ℂ) * Complex.exp (t * I) *
          (f (1 + ((n : ℝ)⁻¹ : ℂ) * Complex.exp (t * I)) /
            (1 + ((n : ℝ)⁻¹ : ℂ) * Complex.exp (t * I)) ^ (n + 1))‖ ≤
      Real.pi * Real.exp 3 * C * (n : ℝ) ^ (α - 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hε_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hbound : ∀ t ∈ Ι a b,
      ‖I * ((n : ℝ)⁻¹ : ℂ) * Complex.exp (t * I) *
        (f (1 + ((n : ℝ)⁻¹ : ℂ) * Complex.exp (t * I)) /
          (1 + ((n : ℝ)⁻¹ : ℂ) * Complex.exp (t * I)) ^ (n + 1))‖ ≤
        Real.exp 3 * C * (n : ℝ) ^ (α - 1) := by
    intro t ht; rw [uIoc_of_le hab] at ht
    set z : ℂ := 1 + ((n : ℝ)⁻¹ : ℂ) * Complex.exp (t * I)
    have hε_cast : ((n : ℝ)⁻¹ : ℂ) = (((n : ℝ)⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv (n : ℝ)).symm
    have hε_norm : ‖((n : ℝ)⁻¹ : ℂ)‖ = (n : ℝ)⁻¹ := by
      rw [hε_cast, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
    have hz1 : ‖z - 1‖ = (n : ℝ)⁻¹ := by
      simp only [z, add_sub_cancel_left, norm_mul, hε_norm, norm_exp_ofReal_mul_I, mul_one]
    have h1z : ‖1 - z‖ = (n : ℝ)⁻¹ := by rw [norm_sub_rev, hz1]
    have hz_mem : z ∈ deltaDomain R φ := by
      refine ⟨?_, fun h1 => hε_pos.ne (by rwa [h1, sub_self, norm_zero] at hz1), ?_⟩
      · calc ‖z‖ ≤ ‖(1 : ℂ)‖ + ‖((n : ℝ)⁻¹ : ℂ) * Complex.exp (t * I)‖ := norm_add_le _ _
          _ = 1 + (n : ℝ)⁻¹ := by
              rw [norm_one, norm_mul, hε_norm, norm_exp_ofReal_mul_I, mul_one]
          _ < R := hεR
      · refine ((ne_one_and_lt_abs_arg_iff hφ₀.le (by linarith [Real.pi_pos])).mpr ?_).2
        rw [hz1]; simp only [z, add_sub_cancel_left, hε_cast, mul_re, ofReal_re, ofReal_im,
          zero_mul, sub_zero, exp_ofReal_mul_I_re]
        have hcos : Real.cos t < Real.cos φ := by
          rw [← Real.cos_abs]
          exact Real.strictAntiOn_cos ⟨hφ₀.le, by linarith [Real.pi_pos]⟩
            ⟨abs_nonneg _, (hangle t ht).2⟩ (hφθ.trans_le (hangle t ht).1)
        exact mul_lt_mul_of_pos_left hcos hε_pos
    have hfz : ‖f z‖ ≤ C * (n : ℝ) ^ α := by
      have h := hf z hz_mem (hz1.symm ▸ hε_η)
      rwa [h1z, Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le, inv_inv] at h
    have hz_lo : 1 - (n : ℝ)⁻¹ ≤ ‖z‖ := by
      simpa only [sub_sub_cancel, norm_one, h1z] using norm_sub_norm_le (1 : ℂ) (1 - z)
    have h1sub_pos : (0 : ℝ) < 1 - (n : ℝ)⁻¹ := by
      have : (n : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
      linarith
    have hinv_pow : (‖z‖ ^ (n + 1))⁻¹ ≤ Real.exp 3 :=
      (inv_anti₀ (pow_pos h1sub_pos _) (pow_le_pow_left₀ h1sub_pos.le hz_lo _)).trans
        (inv_one_sub_inv_pow_le_exp_three hn)
    have hpow_eq : (n : ℝ)⁻¹ * (n : ℝ) ^ α = (n : ℝ) ^ (α - 1) := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one, div_eq_inv_mul]
    simp only [norm_mul, norm_div, Complex.norm_I, one_mul, hε_norm,
      norm_exp_ofReal_mul_I, mul_one, norm_pow]
    rw [div_eq_mul_inv]
    calc (n : ℝ)⁻¹ * (‖f z‖ * (‖z‖ ^ (n + 1))⁻¹)
        ≤ (n : ℝ)⁻¹ * (C * (n : ℝ) ^ α * Real.exp 3) := by gcongr
      _ = Real.exp 3 * C * ((n : ℝ)⁻¹ * (n : ℝ) ^ α) := by ring
      _ = Real.exp 3 * C * (n : ℝ) ^ (α - 1) := by rw [hpow_eq]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hle
  calc _ ≤ Real.exp 3 * C * (n : ℝ) ^ (α - 1) * (b - a) := hle
    _ ≤ Real.exp 3 * C * (n : ℝ) ^ (α - 1) * Real.pi := by gcongr
    _ = Real.pi * Real.exp 3 * C * (n : ℝ) ^ (α - 1) := by ring

/-- Improper tail integral `∫_{1}^{∞} s ^ (-α) * exp (-c * s) ds` converges for every `α : ℝ` and
`c > 0`. -/
private lemma integrableOn_rpow_mul_exp_neg_Ioi (α : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ => s ^ (-α) * Real.exp (-c * s)) (Ioi 1) := by
  have hcont : ContinuousOn (fun s : ℝ => s ^ (-α) * Real.exp (-c * s)) (Ici 1) :=
    (continuousOn_id.rpow_const fun s hs =>
      Or.inl (by simp only [id_eq]; linarith [mem_Ici.mp hs])).mul
      (continuousOn_id.const_mul (-c)).rexp
  have hbig : (fun s : ℝ => s ^ (-α) * Real.exp (-c * s)) =O[atTop]
      fun s : ℝ => Real.exp (-(c / 2) * s) := by
    refine (isLittleO_of_tendsto (fun s h => ((Real.exp_pos _).ne' h).elim) ?_).isBigO
    have heq : (fun s : ℝ => s ^ (-α) * Real.exp (-c * s) / Real.exp (-(c / 2) * s)) =
        fun s : ℝ => (Real.exp ((c / 2) * s) / s ^ (-α))⁻¹ := by
      ext s
      rw [inv_div, mul_div_assoc, ← Real.exp_sub]
      have hsub : -c * s - -(c / 2) * s = -((c / 2) * s) := by ring
      rw [hsub, Real.exp_neg, ← div_eq_mul_inv]
    rw [heq]
    exact (tendsto_exp_mul_div_rpow_atTop (-α) (c / 2) (half_pos hc)).inv_tendsto_atTop
  exact integrable_of_isBigO_exp_neg (half_pos hc) hcont hbig

/-- Elementary convexity bound `exp ((a / R) * t) ≤ 1 + t * a` for `0 ≤ t`, `0 ≤ a`,
`1 + t * a ≤ R`. -/
private lemma exp_div_mul_le_one_add {t a R : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hle : 1 + t * a ≤ R) :
    Real.exp (a / R * t) ≤ 1 + t * a := by
  have hu : 0 < 1 + t * a := by positivity
  have h1 : (1 + t * a)⁻¹ ≤ Real.exp (-(t * a / (1 + t * a))) := by
    rw [show (1 + t * a)⁻¹ = -(t * a / (1 + t * a)) + 1 by field_simp [hu.ne']; ring]
    exact Real.add_one_le_exp _
  have h2 : Real.exp (t * a / (1 + t * a)) ≤ 1 + t * a := by
    rw [Real.exp_neg] at h1
    exact (inv_le_inv₀ hu (Real.exp_pos _)).mp h1
  have h3 : a / R * t ≤ t * a / (1 + t * a) := by
    rw [div_mul_eq_mul_div, mul_comm a]
    exact div_le_div_of_nonneg_left (by positivity) hu hle
  exact (Real.exp_le_exp.mpr h3).trans h2

/-- Rescaling identity `∫_{1/n}^δ t^(-α) exp(-c n t) dt = n^(α-1) ∫_1^{n δ} s^(-α) exp(-c s) ds`. -/
private lemma integral_rpow_mul_exp_rescale {α c δ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hε_lt : (n : ℝ)⁻¹ ≤ δ) :
    (∫ t in (n : ℝ)⁻¹..δ, t ^ (-α) * Real.exp (-c * (n : ℝ) * t)) =
      (n : ℝ) ^ (α - 1) * ∫ s in (1 : ℝ)..((n : ℝ) * δ), s ^ (-α) * Real.exp (-c * s) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ => s ^ (-α) * Real.exp (-c * s)) (a := (n : ℝ)⁻¹) (b := δ) (c := (n : ℝ))
  rw [mul_inv_cancel₀ hn_pos.ne', smul_eq_mul] at hsub
  have hfun : (∫ t in (n : ℝ)⁻¹..δ, t ^ (-α) * Real.exp (-c * (n : ℝ) * t)) =
      (n : ℝ) ^ α *
        ∫ t in (n : ℝ)⁻¹..δ, ((n : ℝ) * t) ^ (-α) * Real.exp (-c * ((n : ℝ) * t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hε_lt] at ht
    have ht_pos : 0 < t := (inv_pos.mpr hn_pos).trans_le ht.1
    rw [Real.mul_rpow hn_pos.le ht_pos.le, show -c * ((n : ℝ) * t) = -c * (n : ℝ) * t by ring]
    have hcancel : (n : ℝ) ^ α * (n : ℝ) ^ (-α) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    calc t ^ (-α) * Real.exp (-c * (n : ℝ) * t)
        = (n : ℝ) ^ α * (n : ℝ) ^ (-α) * (t ^ (-α) * Real.exp (-c * (n : ℝ) * t)) := by
          rw [hcancel, one_mul]
      _ = (n : ℝ) ^ α * ((n : ℝ) ^ (-α) * t ^ (-α) * Real.exp (-c * (n : ℝ) * t)) := by ring
  rw [hfun, hsub hn_pos.ne', ← mul_assoc]
  congr 1
  rw [Real.rpow_sub hn_pos, Real.rpow_one, div_eq_mul_inv]

/-- Pointwise integrand bound along a Hankel ray `z = 1 + t e^{i (sgn * θ)}`. -/
private lemma hankel_ray_integrand_norm_le {f : ℂ → ℂ} {R R₁ φ θ α C η sgn t : ℝ} {n : ℕ}
    (hR₁R : R₁ < R) (hφ₀ : 0 < φ) (hφθ : φ < θ) (hθ : θ < Real.pi / 2)
    (hC : 0 ≤ C) (ht_pos : 0 < t) (ht_η : t < η) (hsgn : sgn = 1 ∨ sgn = -1)
    (hz_norm : ‖1 + (t : ℂ) * Complex.exp ((sgn * θ : ℝ) * I)‖ ≤ R₁)
    (hf : ∀ z ∈ deltaDomain R φ, ‖z - 1‖ < η → ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    ‖Complex.exp ((sgn * θ : ℝ) * I) *
      (f (1 + (t : ℂ) * Complex.exp ((sgn * θ : ℝ) * I)) /
        (1 + (t : ℂ) * Complex.exp ((sgn * θ : ℝ) * I)) ^ (n + 1))‖ ≤
      C * (t ^ (-α) * Real.exp (-(Real.cos θ / R) * (n : ℝ) * t)) := by
  have hcos_θ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  set z : ℂ := 1 + (t : ℂ) * Complex.exp ((sgn * θ : ℝ) * I)
  have hz1 : ‖z - 1‖ = t := by
    simp only [z, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
      norm_exp_ofReal_mul_I, mul_one]
  have hcs : Real.cos (sgn * θ) = Real.cos θ := by
    rcases hsgn with rfl | rfl <;> simp [Real.cos_neg]
  have hz_re : z.re = 1 + t * Real.cos θ := by
    simp only [z, add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      exp_ofReal_mul_I_re, hcs]
  have hz_mem : z ∈ deltaDomain R φ := by
    refine ⟨hz_norm.trans_lt hR₁R,
      fun h1 => ht_pos.ne (by rwa [h1, sub_self, norm_zero] at hz1), ?_⟩
    refine ((ne_one_and_lt_abs_arg_iff hφ₀.le (by linarith [Real.pi_pos])).mpr ?_).2
    rw [hz1]; simp only [z, add_sub_cancel_left, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero, exp_ofReal_mul_I_re, hcs]
    exact mul_lt_mul_of_pos_left (Real.strictAntiOn_cos ⟨hφ₀.le, by linarith [Real.pi_pos]⟩
      ⟨(hφ₀.trans hφθ).le, by linarith [Real.pi_pos]⟩ hφθ) ht_pos
  have hfz : ‖f z‖ ≤ C * t ^ (-α) := (norm_sub_rev 1 z ▸ hz1) ▸ hf z hz_mem (hz1.symm ▸ ht_η)
  have hz_le_R : 1 + t * Real.cos θ ≤ R := (hz_re ▸ re_le_norm z).trans (hz_norm.trans hR₁R.le)
  have hexp_le := exp_div_mul_le_one_add ht_pos.le hcos_θ.le hz_le_R
  have hge1 : 1 ≤ ‖z‖ := (by linarith [mul_pos ht_pos hcos_θ] : 1 ≤ 1 + t * Real.cos θ).trans
    (hz_re ▸ re_le_norm z)
  have hz_pow : Real.exp (Real.cos θ / R * (n : ℝ) * t) ≤ ‖z‖ ^ (n + 1) := by
    calc Real.exp (Real.cos θ / R * (n : ℝ) * t) = (Real.exp (Real.cos θ / R * t)) ^ n := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ (1 + t * Real.cos θ) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hexp_le n
      _ ≤ ‖z‖ ^ n := pow_le_pow_left₀ (by positivity) (hz_re ▸ re_le_norm z) n
      _ ≤ ‖z‖ ^ (n + 1) := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hge1
  simp only [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_div, norm_pow]
  calc ‖f z‖ / ‖z‖ ^ (n + 1) ≤ (C * t ^ (-α)) / Real.exp (Real.cos θ / R * (n : ℝ) * t) :=
        div_le_div₀ (by positivity) hfz (Real.exp_pos _) hz_pow
    _ = C * (t ^ (-α) * Real.exp (-(Real.cos θ / R) * (n : ℝ) * t)) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc,
          show -(Real.cos θ / R * (n : ℝ) * t) = -(Real.cos θ / R) * (n : ℝ) * t by ring]

/-- Uniform bound on the upper and lower Hankel rays `z = 1 + t e^{±i θ}` for `t ∈ [1 / n, δ]`. -/
private lemma hankel_ray_norm_le {f : ℂ → ℂ} {R R₁ φ θ δ α C η sgn : ℝ} {n : ℕ}
    (hR₁R : R₁ < R) (hφ₀ : 0 < φ) (hφθ : φ < θ) (hθ : θ < Real.pi / 2)
    (hC : 0 ≤ C) (hn : 1 ≤ n) (hε_lt : (n : ℝ)⁻¹ ≤ δ) (hδη : δ < η)
    (hR_pos : 0 < R) (hsgn : sgn = 1 ∨ sgn = -1)
    (hray_norm : ∀ t ∈ Icc (n : ℝ)⁻¹ δ, ‖1 + (t : ℂ) * Complex.exp ((sgn * θ : ℝ) * I)‖ ≤ R₁)
    (hf : ∀ z ∈ deltaDomain R φ, ‖z - 1‖ < η → ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    ‖∫ t in (n : ℝ)⁻¹..δ,
        Complex.exp ((sgn * θ : ℝ) * I) *
          (f (1 + (t : ℂ) * Complex.exp ((sgn * θ : ℝ) * I)) /
            (1 + (t : ℂ) * Complex.exp ((sgn * θ : ℝ) * I)) ^ (n + 1))‖ ≤
      C * (∫ s in Ioi (1 : ℝ), s ^ (-α) * Real.exp (-(Real.cos θ / R) * s)) *
        (n : ℝ) ^ (α - 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcos_θ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  set c : ℝ := Real.cos θ / R
  have hc : 0 < c := div_pos hcos_θ hR_pos
  have hbound : ∀ t ∈ Ioc (n : ℝ)⁻¹ δ,
      ‖Complex.exp ((sgn * θ : ℝ) * I) *
        (f (1 + (t : ℂ) * Complex.exp ((sgn * θ : ℝ) * I)) /
          (1 + (t : ℂ) * Complex.exp ((sgn * θ : ℝ) * I)) ^ (n + 1))‖ ≤
        C * (t ^ (-α) * Real.exp (-c * (n : ℝ) * t)) := fun t ht =>
    hankel_ray_integrand_norm_le hR₁R hφ₀ hφθ hθ hC ((inv_pos.mpr hn_pos).trans ht.1)
      (ht.2.trans_lt hδη) hsgn (hray_norm t (Ioc_subset_Icc_self ht)) hf
  have hcont_rhs : ContinuousOn (fun t : ℝ => C * (t ^ (-α) * Real.exp (-c * (n : ℝ) * t)))
      (Icc (n : ℝ)⁻¹ δ) :=
    continuousOn_const.mul <|
      (continuousOn_id.rpow_const fun t ht =>
        Or.inl (by simp only [id_eq]; exact ((inv_pos.mpr hn_pos).trans_le ht.1).ne')).mul
        (continuousOn_id.const_mul (-c * (n : ℝ))).rexp
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le hε_lt
    (Eventually.of_forall hbound) (hcont_rhs.intervalIntegrable_of_Icc (μ := volume) hε_lt)
  have h1_le : (1 : ℝ) ≤ (n : ℝ) * δ := by
    simpa only [mul_inv_cancel₀ hn_pos.ne'] using mul_le_mul_of_nonneg_left hε_lt hn_pos.le
  have htail : (∫ s in (1 : ℝ)..((n : ℝ) * δ), s ^ (-α) * Real.exp (-c * s)) ≤
      ∫ s in Ioi (1 : ℝ), s ^ (-α) * Real.exp (-c * s) := by
    rw [intervalIntegral.integral_of_le h1_le]
    exact setIntegral_mono_set (integrableOn_rpow_mul_exp_neg_Ioi α hc)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by
        have hs0 : 0 < s := zero_lt_one.trans hs; positivity)
      (Eventually.of_forall fun s hs => hs.1)
  calc _ ≤ ∫ t in (n : ℝ)⁻¹..δ, C * (t ^ (-α) * Real.exp (-c * (n : ℝ) * t)) := hnorm_le
    _ = C * ∫ t in (n : ℝ)⁻¹..δ, t ^ (-α) * Real.exp (-c * (n : ℝ) * t) :=
        intervalIntegral.integral_const_mul _ _
    _ = C * ((n : ℝ) ^ (α - 1) * ∫ s in (1 : ℝ)..((n : ℝ) * δ), s ^ (-α) * Real.exp (-c * s)) := by
        rw [integral_rpow_mul_exp_rescale hn hε_lt]
    _ ≤ C * ((n : ℝ) ^ (α - 1) * ∫ s in Ioi (1 : ℝ), s ^ (-α) * Real.exp (-c * s)) := by gcongr
    _ = C * (∫ s in Ioi (1 : ℝ), s ^ (-α) * Real.exp (-c * s)) * (n : ℝ) ^ (α - 1) := by ring

/-- Exponential decay `R₁ ^ (-n) = o(n ^ (α - 1))` for `1 < R₁` and any `α : ℝ`. -/
private lemma inv_pow_isLittleO_rpow {R₁ : ℝ} (hR₁ : 1 < R₁) (α : ℝ) :
    (fun n : ℕ => (R₁ ^ n)⁻¹) =o[atTop] fun n : ℕ => (n : ℝ) ^ (α - 1) := by
  have hlog : 0 < Real.log R₁ := Real.log_pos hR₁
  have hlim := (tendsto_exp_mul_div_rpow_atTop (1 - α) (Real.log R₁) hlog).inv_tendsto_atTop.comp
    tendsto_natCast_atTop_atTop
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    exfalso
    exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne' h0
  · refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hR₁_pos : 0 < R₁ := zero_lt_one.trans hR₁
    simp only [Function.comp_apply, Pi.inv_apply, inv_div]
    rw [Real.exp_mul, Real.exp_log hR₁_pos, Real.rpow_natCast,
      show 1 - α = -(α - 1) by ring, Real.rpow_neg hn_pos.le, div_eq_mul_inv, mul_comm,
      ← div_eq_mul_inv]

/-- Cauchy coefficient formula on the circle `|z| = 1 / 4` inside `deltaDomain R φ`. -/
private lemma coeff_eq_circleIntegral_quarter {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {R φ : ℝ} (hR : 1 < R) (hφ : φ < Real.pi / 2)
    (hf : DifferentiableOn ℂ f (deltaDomain R φ)) (hp : HasFPowerSeriesAt f p 0) (n : ℕ) :
    p.coeff n = (2 * Real.pi * I : ℂ)⁻¹ * ∮ z in C(0, (1 / 4 : ℝ)), f z / z ^ (n + 1) := by
  have hdiff_ball : DifferentiableOn ℂ f (closedBall (0 : ℂ) (1 / 4 : ℝ≥0)) :=
    hf.mono ((closedBall_subset_ball (by norm_num : ((1 / 4 : ℝ≥0) : ℝ) < 1)).trans
      (ball_subset_deltaDomain hR.le hφ.le))
  have hcauchy := hdiff_ball.hasFPowerSeriesOnBall (R := (1 / 4 : ℝ≥0)) (by norm_num)
  have hpeq : p = cauchyPowerSeries f 0 (1 / 4 : ℝ≥0) :=
    hp.eq_formalMultilinearSeries hcauchy.hasFPowerSeriesAt
  rw [hpeq, FormalMultilinearSeries.coeff]
  change (cauchyPowerSeries f 0 (1 / 4 : ℝ≥0) n fun _ => 1) = _
  rw [cauchyPowerSeries_apply]
  simp only [smul_eq_mul, sub_zero, one_div, inv_pow, ← mul_assoc]
  congr 2
  funext z
  rw [pow_succ, div_eq_mul_inv, mul_inv]
  ring

/-- Uniform bound on the outer circular arc `|z| = R₁`, `ψ ∈ [ψ₀, 2π - ψ₀]`. -/
private lemma hankel_outer_arc_norm_le {f : ℂ → ℂ} {R₁ ψ₀ M : ℝ} (hR₁ : 1 < R₁)
    (hψ₀_pos : 0 < ψ₀) (hψ₀_lt : ψ₀ < Real.pi / 2) (hM_nn : 0 ≤ M)
    (hM : ∀ ψ ∈ Icc ψ₀ (2 * Real.pi - ψ₀), ‖f ((R₁ : ℂ) * Complex.exp (ψ * I))‖ ≤ M) (n : ℕ) :
    ‖∫ ψ in ψ₀..(2 * Real.pi - ψ₀),
      I * R₁ * Complex.exp (ψ * I) *
        (f (R₁ * Complex.exp (ψ * I)) / (R₁ * Complex.exp (ψ * I)) ^ (n + 1))‖ ≤
      2 * Real.pi * (M * (R₁ ^ n)⁻¹) := by
  have hR₁_pos : 0 < R₁ := zero_lt_one.trans hR₁
  have hpt : ∀ ψ ∈ Ι ψ₀ (2 * Real.pi - ψ₀),
      ‖I * R₁ * Complex.exp (ψ * I) *
        (f (R₁ * Complex.exp (ψ * I)) / (R₁ * Complex.exp (ψ * I)) ^ (n + 1))‖ ≤
        M * (R₁ ^ n)⁻¹ := by
    intro ψ hψ
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hψ
    have hfm : ‖f ((R₁ : ℂ) * Complex.exp (ψ * I))‖ ≤ M := hM ψ (Ioc_subset_Icc_self hψ)
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hR₁_pos.le, norm_exp_ofReal_mul_I, mul_one, norm_div, norm_pow]
    have hsimp : R₁ * (‖f ((R₁ : ℂ) * Complex.exp (ψ * I))‖ / R₁ ^ (n + 1)) =
        ‖f ((R₁ : ℂ) * Complex.exp (ψ * I))‖ * (R₁ ^ n)⁻¹ := by
      rw [pow_succ]; field_simp [hR₁_pos.ne']
    rw [hsimp]
    gcongr
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (by linarith [Real.pi_pos, hψ₀_lt])] at hle
  calc _ ≤ M * (R₁ ^ n)⁻¹ * (2 * Real.pi - ψ₀ - ψ₀) := hle
    _ ≤ M * (R₁ ^ n)⁻¹ * (2 * Real.pi) := by gcongr; linarith
    _ = 2 * Real.pi * (M * (R₁ ^ n)⁻¹) := by ring

/-- Polar geometry of the Hankel-ray endpoint `P = 1 + δ e^{i θ}`: produces radius `R₁ = ‖P‖` and
angle `ψ₀ = arg P` with `1 < R₁ < R`, `0 < ψ₀ < π / 2`, matching Cartesian coordinates, and the
outer circular arc `|z| = R₁`, `ψ ∈ [ψ₀, 2π - ψ₀]` contained in `deltaDomain R φ`. -/
private lemma hankel_endpoint_geometry {R φ θ δ : ℝ} (hφ₀ : 0 < φ) (hφθ : φ < θ)
    (hθ : θ < Real.pi / 2) (hδ : 0 < δ) (hδR : 1 + δ < R) :
    let P : ℂ := 1 + (δ : ℂ) * Complex.exp (θ * I)
    let R₁ : ℝ := ‖P‖
    let ψ₀ : ℝ := Complex.arg P
    1 < R₁ ∧ R₁ < R ∧ 0 < ψ₀ ∧ ψ₀ < Real.pi / 2 ∧
      R₁ * Real.cos ψ₀ = 1 + δ * Real.cos θ ∧ R₁ * Real.sin ψ₀ = δ * Real.sin θ ∧
      (fun ψ : ℝ => (R₁ : ℂ) * Complex.exp (ψ * I)) '' Icc ψ₀ (2 * Real.pi - ψ₀) ⊆
        deltaDomain R φ := by
  intro P R₁ ψ₀
  have hcos_θ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  have hsin_θ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (hφ₀.trans hφθ) (by linarith [Real.pi_pos])
  have hP_re_eq : P.re = 1 + δ * Real.cos θ := by
    simp only [P, add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      exp_ofReal_mul_I_re]
  have hP_im_eq : P.im = δ * Real.sin θ := by
    simp only [P, add_im, one_im, zero_add, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      exp_ofReal_mul_I_im]
  have hR₁ : 1 < R₁ := (by linarith [mul_pos hδ hcos_θ] : 1 < 1 + δ * Real.cos θ).trans_le
    (hP_re_eq ▸ re_le_norm P)
  have hR₁R : R₁ < R := by
    calc R₁ ≤ ‖(1 : ℂ)‖ + ‖(δ : ℂ) * Complex.exp (θ * I)‖ := norm_add_le _ _
      _ = 1 + δ := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le,
            norm_exp_ofReal_mul_I, mul_one]
      _ < R := hδR
  have hP_im_pos : 0 < P.im := hP_im_eq ▸ mul_pos hδ hsin_θ
  have hψ₀_pos : 0 < ψ₀ :=
    lt_of_le_of_ne (arg_nonneg_iff.mpr hP_im_pos.le)
      (fun h => hP_im_pos.ne' (arg_eq_zero_iff.mp h.symm).2)
  have hψ₀_lt : ψ₀ < Real.pi / 2 :=
    arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith [hP_re_eq, mul_pos hδ hcos_θ]))
  have hP_re : R₁ * Real.cos ψ₀ = 1 + δ * Real.cos θ := hP_re_eq ▸ norm_mul_cos_arg P
  have hP_im : R₁ * Real.sin ψ₀ = δ * Real.sin θ := hP_im_eq ▸ norm_mul_sin_arg P
  refine ⟨hR₁, hR₁R, hψ₀_pos, hψ₀_lt, hP_re, hP_im, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  have hw : (⟨Real.log R₁, ψ⟩ : ℂ) ∈
      uIcc (Real.log (1 / 2)) (Real.log R₁) ×ℂ uIcc ψ₀ (2 * Real.pi - ψ₀) :=
    ⟨by rw [uIcc_of_le (Real.log_le_log (by norm_num) (by linarith))]
        exact right_mem_Icc.mpr (Real.log_le_log (by norm_num) (by linarith)),
      by rwa [uIcc_of_le (by linarith [Real.pi_pos])]⟩
  have hmem := (polar_rect_subset_deltaDomain hR₁ hR₁R hφ₀ hφθ hθ hδ hψ₀_pos hψ₀_lt
    hP_re hP_im (by norm_num) (by linarith) _ hw).1
  have hexp : Complex.exp ⟨Real.log R₁, ψ⟩ = (R₁ : ℂ) * Complex.exp (ψ * I) := by
    rw [show (⟨Real.log R₁, ψ⟩ : ℂ) = (Real.log R₁ : ℂ) + (ψ : ℂ) * I by
      apply Complex.ext <;> simp, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (zero_lt_one.trans hR₁)]
  rwa [hexp] at hmem

/-- Five-term triangle inequality `‖a + b - c - d - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖`. -/
private lemma norm_add_sub_sub_sub_le (a b c d e : ℂ) :
    ‖a + b - c - d - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ :=
  calc ‖a + b - c - d - e‖
      ≤ ‖a + b - c - d‖ + ‖e‖ := norm_sub_le _ _
    _ ≤ ‖a + b - c‖ + ‖d‖ + ‖e‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by gcongr; exact norm_add_le _ _

/-- Deterministic per-`n` Hankel contour estimate bounding `‖p.coeff n‖` by the sum of the
exponentially decaying outer-arc term and the universal algebraic-scale Hankel constant. -/
private lemma hankel_contour_coeff_bound {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {R R₁ φ θ δ ψ₀ α C η M : ℝ} {n : ℕ}
    (hR : 1 < R) (hR₁ : 1 < R₁) (hR₁R : R₁ < R) (hφ₀ : 0 < φ) (hφθ : φ < θ)
    (hθ : θ < Real.pi / 2) (hδ : 0 < δ) (hδη : δ < η) (hδR : 1 + δ < R)
    (hψ₀_pos : 0 < ψ₀) (hψ₀_lt : ψ₀ < Real.pi / 2)
    (hP_re : R₁ * Real.cos ψ₀ = 1 + δ * Real.cos θ)
    (hP_im : R₁ * Real.sin ψ₀ = δ * Real.sin θ)
    (hR₁_eq : R₁ = ‖1 + (δ : ℂ) * Complex.exp (θ * I)‖)
    (hC : 0 ≤ C) (hM_nn : 0 ≤ M)
    (hn2 : 2 ≤ n) (hε_δ : (n : ℝ)⁻¹ < δ) (hε_half : (n : ℝ)⁻¹ < 1 / 2)
    (hf : DifferentiableOn ℂ f (deltaDomain R φ)) (hp : HasFPowerSeriesAt f p 0)
    (hbound : ∀ z ∈ deltaDomain R φ, ‖z - 1‖ < η → ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α))
    (hM : ∀ ψ ∈ Icc ψ₀ (2 * Real.pi - ψ₀), ‖f ((R₁ : ℂ) * Complex.exp (ψ * I))‖ ≤ M) :
    ‖p.coeff n‖ ≤ M * (R₁ ^ n)⁻¹ +
      ((2 * Real.pi)⁻¹ * (2 * (Real.pi * Real.exp 3) +
        2 * ∫ s in Ioi (1 : ℝ), s ^ (-α) * Real.exp (-(Real.cos θ / R) * s))) *
        C * (n : ℝ) ^ (α - 1) := by
  set I_tail : ℝ := ∫ s in Ioi (1 : ℝ), s ^ (-α) * Real.exp (-(Real.cos θ / R) * s)
  have hε_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hh_diff : DifferentiableOn ℂ (fun z : ℂ => f z / z ^ (n + 1)) (deltaDomain R φ \ {0}) :=
    (hf.mono Set.sdiff_subset).div (differentiableOn_id.pow _) fun z hz => pow_ne_zero _ hz.2
  have hdef := circleIntegral_eq_hankelContour hR₁ hR₁R hφ₀ hφθ hθ hδ hψ₀_pos hψ₀_lt hP_re hP_im
    (by norm_num : (0 : ℝ) < 1 / 4) hε_pos hε_δ (by linarith) (by linarith) hh_diff
  have hI_outer := hankel_outer_arc_norm_le hR₁ hψ₀_pos hψ₀_lt hM_nn hM n
  have hI_ray_pos := hankel_ray_norm_le (sgn := 1) hR₁R hφ₀ hφθ hθ hC (by omega) hε_δ.le hδη
    (zero_lt_one.trans hR) (Or.inl rfl)
    (fun t ht => hR₁_eq ▸ norm_one_add_ray_le (hφ₀.trans hφθ) hθ (Or.inl rfl)
      (hε_pos.le.trans ht.1) ht.2) hbound
  have hI_ray_neg := hankel_ray_norm_le (sgn := -1) hR₁R hφ₀ hφθ hθ hC (by omega) hε_δ.le hδη
    (zero_lt_one.trans hR) (Or.inr rfl)
    (fun t ht => hR₁_eq ▸ norm_one_add_ray_le (hφ₀.trans hφθ) hθ (Or.inr rfl)
      (hε_pos.le.trans ht.1) ht.2) hbound
  have hI_arc_pos := hankel_arc_norm_le hφ₀ hφθ hθ hC hn2 (hε_δ.trans hδη) (by linarith) hbound
    θ Real.pi (by linarith [Real.pi_pos]) (by linarith) fun t ht =>
      ⟨(le_abs_self t).trans' ht.1.le, by rw [abs_of_pos ((hφ₀.trans hφθ).trans ht.1)]; exact ht.2⟩
  have hI_arc_neg := hankel_arc_norm_le hφ₀ hφθ hθ hC hn2 (hε_δ.trans hδη) (by linarith) hbound
    (-Real.pi) (-θ) (by linarith [Real.pi_pos]) (by linarith) fun t ht => by
      rw [abs_of_neg (ht.2.trans_lt (neg_lt_zero.mpr (hφ₀.trans hφθ)))]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simp only [one_mul, neg_one_mul] at hI_ray_pos hI_ray_neg
  have h2pi_norm : ‖(2 * Real.pi * I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg Real.pi_pos.le]
  rw [coeff_eq_circleIntegral_quarter hR (hφθ.trans hθ) hf hp n, norm_mul, h2pi_norm, hdef]
  simp only [Complex.ofReal_inv]
  have hcomb : (2 * Real.pi)⁻¹ * (2 * Real.pi * (M * (R₁ ^ n)⁻¹) +
        C * I_tail * (n : ℝ) ^ (α - 1) + C * I_tail * (n : ℝ) ^ (α - 1) +
        Real.pi * Real.exp 3 * C * (n : ℝ) ^ (α - 1) +
          Real.pi * Real.exp 3 * C * (n : ℝ) ^ (α - 1)) =
      M * (R₁ ^ n)⁻¹ + ((2 * Real.pi)⁻¹ * (2 * (Real.pi * Real.exp 3) + 2 * I_tail)) *
        C * (n : ℝ) ^ (α - 1) := by
    field_simp [Real.pi_pos.ne']
    ring
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_add_sub_sub_sub_le _ _ _ _ _).trans ?_)
    (by positivity)) hcomb.le
  dsimp only [I_tail]
  linarith [hI_outer, hI_ray_pos, hI_ray_neg, hI_arc_pos, hI_arc_neg]

/-- Master Flajolet–Odlyzko Hankel-contour bound: for fixed `1 < R`, `0 < φ < π / 2`, and `α : ℝ`,
there is a universal constant `K₀ > 0` (independent of `f`, `C`, and `η`) such that any function
holomorphic on `deltaDomain R φ` satisfying `‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)` on
`deltaDomain R φ ∩ ball 1 η` satisfies `‖p.coeff n‖ ≤ (K₀ * C + δ') * n ^ (α - 1)` eventually for
every `δ' > 0`. -/
private lemma singularity_transfer_master {R φ α : ℝ} (hR : 1 < R) (hφ₀ : 0 < φ)
    (hφ : φ < Real.pi / 2) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {C η δ' : ℝ},
      0 ≤ C → 0 < η → 0 < δ' →
      DifferentiableOn ℂ f (deltaDomain R φ) →
      HasFPowerSeriesAt f p 0 →
      (∀ z ∈ deltaDomain R φ, ‖z - 1‖ < η → ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) →
      ∀ᶠ n : ℕ in atTop, ‖p.coeff n‖ ≤ (K₀ * C + δ') * (n : ℝ) ^ (α - 1) := by
  set θ : ℝ := (φ + Real.pi / 2) / 2 with hθ_def
  have hφθ : φ < θ := by linarith
  have hθ : θ < Real.pi / 2 := by linarith
  set I_tail : ℝ := ∫ s in Ioi (1 : ℝ), s ^ (-α) * Real.exp (-(Real.cos θ / R) * s)
  have hItail_nn : 0 ≤ I_tail := setIntegral_nonneg measurableSet_Ioi fun s hs => by
    have : 0 < s := zero_lt_one.trans (mem_Ioi.mp hs)
    positivity
  set K₀ : ℝ := (2 * Real.pi)⁻¹ * (2 * (Real.pi * Real.exp 3) + 2 * I_tail)
  refine ⟨K₀, by positivity, fun {f p C η δ'} hC hη hδ' hf hp hbound => ?_⟩
  set δ : ℝ := min (η / 2) ((R - 1) / 2)
  have hδ : 0 < δ := lt_min (half_pos hη) (half_pos (sub_pos.mpr hR))
  have hδη : δ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hδR : 1 + δ < R := by linarith [min_le_right (η / 2) ((R - 1) / 2)]
  set P : ℂ := 1 + (δ : ℂ) * Complex.exp (θ * I)
  set R₁ : ℝ := ‖P‖
  set ψ₀ : ℝ := Complex.arg P
  have hgeom := hankel_endpoint_geometry hφ₀ hφθ hθ hδ hδR
  change 1 < R₁ ∧ R₁ < R ∧ 0 < ψ₀ ∧ ψ₀ < Real.pi / 2 ∧
    R₁ * Real.cos ψ₀ = 1 + δ * Real.cos θ ∧ R₁ * Real.sin ψ₀ = δ * Real.sin θ ∧
    (fun ψ : ℝ => (R₁ : ℂ) * Complex.exp (ψ * I)) '' Icc ψ₀ (2 * Real.pi - ψ₀) ⊆
      deltaDomain R φ at hgeom
  obtain ⟨hR₁, hR₁R, hψ₀_pos, hψ₀_lt, hP_re, hP_im, houter_sub⟩ := hgeom
  obtain ⟨M, hM⟩ := (isCompact_Icc.image (by fun_prop :
      Continuous fun ψ : ℝ => (R₁ : ℂ) * Complex.exp (ψ * I))).exists_bound_of_continuousOn
    (hf.continuousOn.mono houter_sub)
  have hM_nn : 0 ≤ max M 0 := le_max_right _ _
  have houter_small : ∀ᶠ n : ℕ in atTop, max M 0 * (R₁ ^ n)⁻¹ ≤ δ' * (n : ℝ) ^ (α - 1) := by
    filter_upwards [((inv_pow_isLittleO_rpow hR₁ α).const_mul_left (max M 0)).bound hδ',
      eventually_ge_atTop 1] with n hn h1
    have hpos : 0 < (n : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    have hnn : 0 ≤ max M 0 * (R₁ ^ n)⁻¹ := by positivity
    simpa only [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hpos.le] using hn
  have hN : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ (n : ℝ)⁻¹ < δ ∧ (n : ℝ)⁻¹ < 1 / 2 := by
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    exact (eventually_ge_atTop 2).and <|
      (hinv.eventually (gt_mem_nhds hδ)).and (hinv.eventually (gt_mem_nhds (by norm_num)))
  filter_upwards [hN, houter_small] with n ⟨hn2, hε_δ, hε_half⟩ houter_n
  have hstep := hankel_contour_coeff_bound hR hR₁ hR₁R hφ₀ hφθ hθ hδ hδη hδR hψ₀_pos hψ₀_lt
    hP_re hP_im rfl hC hM_nn hn2 hε_δ hε_half hf hp hbound
    (fun ψ hψ => (hM _ ⟨ψ, hψ, rfl⟩).trans (le_max_left _ _))
  have hadd : max M 0 * (R₁ ^ n)⁻¹ + K₀ * C * (n : ℝ) ^ (α - 1) ≤
      (K₀ * C + δ') * (n : ℝ) ^ (α - 1) := by linarith
  exact hstep.trans hadd

end HankelContour

section Transfer

/-- Any `Δ`-domain `deltaDomain R φ` with `φ < π / 2` contains a positive-angle sub-domain
`deltaDomain R φ₁` with `0 < φ₁ < π / 2`. -/
private lemma exists_pos_sub_deltaDomain (R : ℝ) {φ : ℝ} (hφ : φ < Real.pi / 2) :
    ∃ φ₁ : ℝ, 0 < φ₁ ∧ φ₁ < Real.pi / 2 ∧ deltaDomain R φ₁ ⊆ deltaDomain R φ :=
  ⟨max φ (Real.pi / 4), lt_max_of_lt_right (by positivity), max_lt hφ (by linarith [Real.pi_pos]),
    deltaDomain_mono le_rfl (le_max_left _ _)⟩

/-- **Flajolet–Odlyzko Big-`O` Transfer Theorem**
(`[FlajoletSedgewick2009, Section VI.3, Theorem VI.3 (i), p. 390]`, algebraic scale `β = 0`):
if `f` is holomorphic on `deltaDomain R φ` (`1 < R`, `φ < π / 2`) with Taylor series `p` at `0`,
and `f z = O(‖1 - z‖ ^ (-α))` as `z → 1` within `deltaDomain R φ`, then
`p.coeff n = O(n ^ (α - 1))` as `n → ∞`. -/
theorem singularity_transfer_isBigO {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {R φ α : ℝ} (hR : 1 < R) (hφ : φ < Real.pi / 2)
    (hf : DifferentiableOn ℂ f (deltaDomain R φ))
    (hp : HasFPowerSeriesAt f p 0)
    (hO : f =O[nhdsWithin 1 (deltaDomain R φ)] fun z : ℂ => ‖1 - z‖ ^ (-α)) :
    (fun n : ℕ => p.coeff n) =O[atTop] fun n : ℕ => (n : ℝ) ^ (α - 1) := by
  obtain ⟨φ₁, hφ₁₀, hφ₁, hsub⟩ := exists_pos_sub_deltaDomain R hφ
  obtain ⟨K₀, _, hmaster⟩ := singularity_transfer_master (α := α) hR hφ₁₀ hφ₁
  obtain ⟨C, hCev⟩ := hO.bound
  set C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hball : ∃ η > 0, ∀ z ∈ deltaDomain R φ₁, ‖z - 1‖ < η → ‖f z‖ ≤ C' * ‖1 - z‖ ^ (-α) := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hCev
    obtain ⟨η, hη, hη_le⟩ := hCev
    refine ⟨η, hη, fun z hz hdist => ?_⟩
    have h1 := hη_le (dist_eq_norm z 1 ▸ hdist) (hsub hz)
    have hrpow_nn : 0 ≤ ‖1 - z‖ ^ (-α) := Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.norm_of_nonneg hrpow_nn] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_nn)
  obtain ⟨η, hη, hbound⟩ := hball
  refine Asymptotics.IsBigO.of_bound (K₀ * C' + 1) ?_
  filter_upwards [hmaster hC' hη one_pos (hf.mono hsub) hp hbound, eventually_ge_atTop 1]
    with n hn h1
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]

/-- **Flajolet–Odlyzko Little-`o` Transfer Theorem**
(`[FlajoletSedgewick2009, Section VI.3, Theorem VI.3 (ii), p. 390]`, algebraic scale `β = 0`):
if `f` is holomorphic on `deltaDomain R φ` (`1 < R`, `φ < π / 2`) with Taylor series `p` at `0`,
and `f z = o(‖1 - z‖ ^ (-α))` as `z → 1` within `deltaDomain R φ`, then
`p.coeff n = o(n ^ (α - 1))` as `n → ∞`. -/
theorem singularity_transfer_isLittleO {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {R φ α : ℝ} (hR : 1 < R) (hφ : φ < Real.pi / 2)
    (hf : DifferentiableOn ℂ f (deltaDomain R φ))
    (hp : HasFPowerSeriesAt f p 0)
    (ho : f =o[nhdsWithin 1 (deltaDomain R φ)] fun z : ℂ => ‖1 - z‖ ^ (-α)) :
    (fun n : ℕ => p.coeff n) =o[atTop] fun n : ℕ => (n : ℝ) ^ (α - 1) := by
  obtain ⟨φ₁, hφ₁₀, hφ₁, hsub⟩ := exists_pos_sub_deltaDomain R hφ
  obtain ⟨K₀, hK₀, hmaster⟩ := singularity_transfer_master (α := α) hR hφ₁₀ hφ₁
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set C : ℝ := ε / (2 * K₀)
  have hC : 0 < C := by positivity
  have hCev := ho.bound hC
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hCev
  obtain ⟨η, hη, hη_le⟩ := hCev
  have hbound : ∀ z ∈ deltaDomain R φ₁, ‖z - 1‖ < η → ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α) := by
    intro z hz hdist
    have h1 := hη_le (dist_eq_norm z 1 ▸ hdist) (hsub hz)
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at h1
  filter_upwards [hmaster hC.le hη (half_pos hε) (hf.mono hsub) hp hbound] with n hn
  have hKeq : K₀ * C + ε / 2 = ε := by simp only [C]; field_simp [hK₀.ne']; ring
  rw [hKeq] at hn
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]

/-- Complex power comparison `c * (1 - w) ^ (-α) = O(‖1 - w‖ ^ (-α.re))` on a `Δ`-domain. -/
private lemma const_mul_one_sub_cpow_isBigO_norm {R φ : ℝ} (c α : ℂ) :
    (fun w : ℂ => c * (1 - w) ^ (-α)) =O[nhdsWithin 1 (deltaDomain R φ)]
      fun w : ℂ => ‖1 - w‖ ^ (-α.re) := by
  refine Asymptotics.IsBigO.of_bound (‖c‖ * Real.exp (Real.pi * |α.im|)) ?_
  refine eventually_nhdsWithin_of_forall fun w hw => ?_
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.2.1.symm
  rw [norm_mul, Complex.norm_cpow_of_ne_zero h1w (-α), neg_re, neg_im, mul_neg, Real.exp_neg,
    div_inv_eq_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hexp : Real.exp (Complex.arg (1 - w) * α.im) ≤ Real.exp (Real.pi * |α.im|) := by
    refine Real.exp_le_exp.mpr ?_
    calc Complex.arg (1 - w) * α.im ≤ |Complex.arg (1 - w) * α.im| := le_abs_self _
      _ = |Complex.arg (1 - w)| * |α.im| := abs_mul _ _
      _ ≤ Real.pi * |α.im| := mul_le_mul_of_nonneg_right (abs_arg_le_pi _) (abs_nonneg _)
  calc ‖c‖ * (‖1 - w‖ ^ (-α.re) * Real.exp (Complex.arg (1 - w) * α.im))
      ≤ ‖c‖ * (‖1 - w‖ ^ (-α.re) * Real.exp (Real.pi * |α.im|)) := by gcongr
    _ = ‖c‖ * Real.exp (Real.pi * |α.im|) * ‖1 - w‖ ^ (-α.re) := by ring

/-- Real-exponent magnitude comparison `n ^ (α.re - 1) = O(c * (n ^ (α - 1) / Γ(α)))`. -/
private lemma rpow_re_isBigO_standardScale {c α : ℂ} (hc : c ≠ 0) (hα : ∀ k : ℕ, α ≠ -(k : ℂ)) :
    (fun n : ℕ => (n : ℝ) ^ (α.re - 1)) =O[atTop]
      fun n : ℕ => c * ((n : ℂ) ^ (α - 1) / Complex.Gamma α) := by
  refine Asymptotics.IsBigO.of_bound (‖Complex.Gamma α‖ / ‖c‖) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnorm_pow : ‖(n : ℂ) ^ (α - 1)‖ = (n : ℝ) ^ (α.re - 1) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, sub_re, one_re]
  rw [norm_mul, norm_div, hnorm_pow, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hΓ_pos : 0 < ‖Complex.Gamma α‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero hα)
  field_simp [hc_pos.ne', hΓ_pos.ne']
  exact le_rfl

/-- Taylor coefficient of the scaled difference `f (ρ * w) - c * (1 - w) ^ (-α)`. -/
private lemma scaled_sub_series_coeff (p : FormalMultilinearSeries ℂ ℂ ℂ) (ρ c α : ℂ) (n : ℕ) :
    (p.compContinuousLinearMap (ρ • (1 : ℂ →L[ℂ] ℂ)) -
      c • FormalMultilinearSeries.ofScalars ℂ (fun m => Ring.choose (α + m - 1) m)).coeff n =
      p.coeff n * ρ ^ n - c * Ring.choose (α + n - 1) n := by
  have h1 : (p.compContinuousLinearMap (ρ • (1 : ℂ →L[ℂ] ℂ))).coeff n = p.coeff n * ρ ^ n := by
    simp only [FormalMultilinearSeries.coeff,
      FormalMultilinearSeries.compContinuousLinearMap_apply]
    have harg : (⇑(ρ • (1 : ℂ →L[ℂ] ℂ)) ∘ (1 : Fin n → ℂ)) = fun _ : Fin n => ρ • (1 : ℂ) := by
      ext i; simp
    rw [harg, (p n).map_smul_univ (fun _ : Fin n => ρ) (fun _ : Fin n => (1 : ℂ))]
    simp only [smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
    rfl
  have h2 : (c • FormalMultilinearSeries.ofScalars ℂ
      fun m => Ring.choose (α + m - 1) m).coeff n = c * Ring.choose (α + n - 1) n := by
    simp [FormalMultilinearSeries.coeff, FormalMultilinearSeries.ofScalars, List.prod_ofFn]
  change (p.compContinuousLinearMap (ρ • (1 : ℂ →L[ℂ] ℂ))).coeff n -
    (c • FormalMultilinearSeries.ofScalars ℂ fun m => Ring.choose (α + m - 1) m).coeff n = _
  rw [h1, h2]

/-- Power series at `0` for the scaled remainder `w ↦ f (ρ * w) - c * (1 - w) ^ (-α)`. -/
private lemma hasFPowerSeriesAt_scaled_sub {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) (ρ c α : ℂ) :
    HasFPowerSeriesAt (fun w => f (ρ * w) - c * (1 - w) ^ (-α))
      (p.compContinuousLinearMap (ρ • (1 : ℂ →L[ℂ] ℂ)) -
        c • FormalMultilinearSeries.ofScalars ℂ (fun n => Ring.choose (α + n - 1) n)) 0 := by
  let u : ℂ →L[ℂ] ℂ := ρ • 1
  have hp1 : HasFPowerSeriesAt (fun w => f (ρ * w)) (p.compContinuousLinearMap u) 0 := by
    have hp0 : HasFPowerSeriesAt f p (u 0) := by rwa [map_zero]
    convert hp0.compContinuousLinearMap (u := u) (x := (0 : ℂ)) using 1
    ext w
    simp [u]
  have hp2 : HasFPowerSeriesAt (fun w => c * (1 - w) ^ (-α))
      (c • FormalMultilinearSeries.ofScalars ℂ fun n => Ring.choose (α + n - 1) n) 0 := by
    have h :=
      (hasFPowerSeriesOnBall_one_sub_div_neg_cpow α one_ne_zero).hasFPowerSeriesAt.const_smul
        (c := c)
    convert h using 1 <;> ext <;> simp
  exact hp1.sub hp2

/-- **Flajolet–Odlyzko Dominant-Singularity Transfer Theorem**
(`[FlajoletSedgewick2009, Section VI.3, Corollary VI.1, p. 392]` and
`[FlajoletSedgewick2009, Section VI.4, Theorem VI.4, p. 393]`,
single algebraic singularity with `o`-remainder):
if `f` is holomorphic on the scaled `Δ`-domain `(ρ * ·) '' deltaDomain R φ` (`1 < R`,
`φ < π / 2`, `ρ ≠ 0`) with Taylor series `p` at `0`, and `f z ~ c * (1 - z / ρ) ^ (-α)` as
`z → ρ` within `(ρ * ·) '' deltaDomain R φ` with `c ≠ 0` and `α ∉ {0, -1, -2, …}`, then
`p.coeff n ~ c * ρ⁻¹ ^ n * ((n : ℂ) ^ (α - 1) / Complex.Gamma α)` as `n → ∞`. -/
theorem singularity_transfer_isEquivalent {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {R φ : ℝ} {ρ c α : ℂ} (hR : 1 < R) (hφ : φ < Real.pi / 2)
    (hρ : ρ ≠ 0) (hc : c ≠ 0) (hα : ∀ k : ℕ, α ≠ -(k : ℂ))
    (hf : DifferentiableOn ℂ f ((ρ * ·) '' deltaDomain R φ))
    (hp : HasFPowerSeriesAt f p 0)
    (hasymp : f ~[nhdsWithin ρ ((ρ * ·) '' deltaDomain R φ)]
      fun z => c * (1 - z / ρ) ^ (-α)) :
    (fun n : ℕ => p.coeff n) ~[atTop]
      fun n : ℕ => c * ρ⁻¹ ^ n * ((n : ℂ) ^ (α - 1) / Complex.Gamma α) := by
  obtain ⟨φ₁, hφ₁₀, hφ₁, hsub⟩ := exists_pos_sub_deltaDomain R hφ
  let g : ℂ → ℂ := fun w => f (ρ * w) - c * (1 - w) ^ (-α)
  have hg_diff : DifferentiableOn ℂ g (deltaDomain R φ₁) :=
    (hf.comp (differentiableOn_id.const_mul ρ) fun w hw => ⟨w, hsub hw, rfl⟩).sub
      ((differentiableOn_one_sub_cpow_deltaDomain hφ₁₀.le (-α)).const_mul c)
  let q : FormalMultilinearSeries ℂ ℂ ℂ :=
    p.compContinuousLinearMap (ρ • (1 : ℂ →L[ℂ] ℂ)) -
      c • FormalMultilinearSeries.ofScalars ℂ (fun n => Ring.choose (α + n - 1) n)
  have htend : Tendsto (fun w : ℂ => ρ * w) (nhdsWithin 1 (deltaDomain R φ₁))
      (nhdsWithin ρ ((ρ * ·) '' deltaDomain R φ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [mul_one] using
          ((continuous_const_mul ρ).continuousAt (x := (1 : ℂ))).tendsto.mono_left
            nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun w hw => ⟨w, hsub hw, rfl⟩⟩
  have hg_o1 : g =o[nhdsWithin 1 (deltaDomain R φ₁)] fun w : ℂ => c * (1 - w) ^ (-α) :=
    (hasymp.isLittleO.comp_tendsto htend).congr'
      (Eventually.of_forall fun w => by
        simp only [Function.comp_apply, Pi.sub_apply, g, mul_div_cancel_left₀ _ hρ])
      (Eventually.of_forall fun w => by simp only [Function.comp_apply, mul_div_cancel_left₀ _ hρ])
  have hq_o : (fun n : ℕ => q.coeff n) =o[atTop] fun n : ℕ => (n : ℝ) ^ (α.re - 1) :=
    singularity_transfer_isLittleO hR hφ₁ hg_diff (hasFPowerSeriesAt_scaled_sub hp ρ c α)
      (hg_o1.trans_isBigO (const_mul_one_sub_cpow_isBigO_norm c α))
  have hdiff_o : (fun n : ℕ => p.coeff n * ρ ^ n - c * Ring.choose (α + n - 1) n) =o[atTop]
      fun n : ℕ => c * ((n : ℂ) ^ (α - 1) / Complex.Gamma α) := by
    simpa only [q, scaled_sub_series_coeff] using
      hq_o.trans_isBigO (rpow_re_isBigO_standardScale hc hα)
  have hmain_eq : (fun n : ℕ => p.coeff n * ρ ^ n) ~[atTop]
      fun n : ℕ => c * ((n : ℂ) ^ (α - 1) / Complex.Gamma α) := by
    have h1 : (fun n : ℕ => c * Ring.choose (α + n - 1) n -
        c * ((n : ℂ) ^ (α - 1) / Complex.Gamma α)) =o[atTop]
        fun n : ℕ => c * ((n : ℂ) ^ (α - 1) / Complex.Gamma α) :=
      ((Asymptotics.IsEquivalent.refl (u := fun _ : ℕ => c)).mul
        (standardScale_isEquivalent hα)).congr'
        (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    refine (hdiff_o.add h1).congr' ?_ (Eventually.of_forall fun _ => rfl)
    refine Eventually.of_forall fun n => ?_
    simp only [Pi.sub_apply]
    ring
  refine (hmain_eq.mul (Asymptotics.IsEquivalent.refl (u := fun n : ℕ => ρ⁻¹ ^ n))).congr'
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
  · simp only [Pi.sub_apply, Pi.mul_apply]
    have hmul : p.coeff n * ρ ^ n * ρ⁻¹ ^ n = p.coeff n := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ, one_pow, mul_one]
    rw [hmul]
    ring
  · simp only [Pi.mul_apply]
    ring

end Transfer

end Cslib.Combinatorics.Analytic
