/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.AnytimeValid.EValue
public import CslibFrontier.Probability.Divergence
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numeraire / GRO e-variables and Universal Inference (Split-LRT)

Formalizes the two main optimality and composite-null construction pillars of e-value hypothesis
testing:

1. **Numeraire and log-optimal (GRO) e-variables** (Larsson, Ramdas, & Ruf 2024; Grünwald, de
   Heide, & Koolen 2024):
   - `IsNumeraireEVariable Q H₀ Estar` requires `Estar` to be a valid e-variable for `H₀`,
     `Q`-a.e. measurable, and satisfy `∫⁻ ω, E ω / Estar ω ∂Q ≤ 1` for every valid e-variable `E`.
   - **Positivity & uniqueness** (`IsNumeraireEVariable.ae_pos`,
     `IsNumeraireEVariable.ae_eq_of_ae_lt_top`, `IsNumeraireEVariable.ae_eq`): every numeraire
     e-variable is `Q`-a.e. strictly positive and unique `Q`-a.e. whenever finite `Q`-a.e. (in
     particular whenever `∃ P ∈ H₀, Q ≪ P`).
   - **Kelly / log-growth optimality and exact GRO equivalence**
     (`IsNumeraireEVariable.integral_log_div_le_zero`, `IsNumeraireEVariable.integral_log_le`,
     `isNumeraireEVariable_of_log_optimal`): `Estar` satisfies `∫ log (E / Estar) ∂Q ≤ 0` and
     maximizes `∫ log E ∂Q` over positive valid e-variables, and conversely log-optimality over
     bounded convex perturbations implies the numeraire property via Fatou's lemma.
   - **KL & Reverse Information Projection (RIPr) characterization:**
     - For a simple null `{P}` with `Q ≪ P`, `Q.rnDeriv P` is the unique numeraire e-variable
       with log-growth rate `KL(Q ‖ P)` (`isNumeraireEVariable_rnDeriv`,
       `integral_log_rnDeriv_eq_toReal_klDiv`).
     - For a convex family `H₀ : Set (PMF α)` on a finite type `α` and `P* ∈ H₀` with
       `Q.support ⊆ P*.support`, `pmfRatio Q P*` is the numeraire e-variable for
       `(Q.toMeasure, PMF.toMeasure '' H₀)` if and only if `P*` minimizes `klDiv Q.toMeasure ·`
       over `H₀` (`isNumeraireEVariable_pmfRatio_iff_isRIPr`).
2. **Universal Inference / Split-LRT** (Wasserman, Ramdas, & Balakrishnan 2020, Theorem 1):
   - Given split samples `(x₀, x₁) : Ω₀ × Ω₁`, an arbitrary estimator `θ₁ : Ω₀ → Θ` from `x₀`, and
     a null maximizer `θ₀ : Ω₁ → Θ` on `x₁` (`∀ θ ∈ Θ₀, L θ x₁ ≤ L (θ₀ x₁) x₁`), the split
     likelihood-ratio statistic `splitLRT L θ₁ θ₀ (x₀, x₁) = L (θ₁ x₀) x₁ / L (θ₀ x₁) x₁` is
     ALWAYS a valid e-variable for every `θ ∈ Θ₀` with ZERO regularity conditions on `Θ₀`
     (`isEVariable_splitLRT`).
   - The cross-fit averaged split-LRT `crossFitSplitLRT` averages the forward and swapped splits
     and is likewise unconditionally a valid e-variable (`isEVariable_crossFitSplitLRT`).

## Main definitions

* `Cslib.Probability.AnytimeValid.IsNumeraireEVariable`: numeraire e-variable for `(Q, H₀)`.
* `Cslib.Probability.AnytimeValid.pmfMix`, `Cslib.Probability.AnytimeValid.pmfRatio`: convex
  mixtures and likelihood ratios of discrete distributions.
* `Cslib.Probability.AnytimeValid.splitLRT`, `Cslib.Probability.AnytimeValid.crossFitSplitLRT`:
  Wasserman–Ramdas–Balakrishnan split and cross-fit likelihood-ratio e-statistics.

## Main results

* `Cslib.Probability.AnytimeValid.IsNumeraireEVariable.ae_eq`,
  `Cslib.Probability.AnytimeValid.IsNumeraireEVariable.integral_log_div_le_zero`,
  `Cslib.Probability.AnytimeValid.IsNumeraireEVariable.integral_log_le`,
  `Cslib.Probability.AnytimeValid.isNumeraireEVariable_of_log_optimal`: uniqueness and exact
  Kelly / GRO optimality equivalence for numeraire e-variables.
* `Cslib.Probability.AnytimeValid.isNumeraireEVariable_rnDeriv`,
  `Cslib.Probability.AnytimeValid.isNumeraireEVariable_pmfRatio_iff_isRIPr`: simple-null and
  convex-finite-null RIPr characterizations via `InformationTheory.klDiv`.
* `Cslib.Probability.AnytimeValid.isEVariable_splitLRT`,
  `Cslib.Probability.AnytimeValid.isEVariable_crossFitSplitLRT`: Universal Inference split-LRT
  and cross-fit split-LRT validity without regularity assumptions.
-/

public section

namespace Cslib.Probability.AnytimeValid

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Numeraire and GRO (log-optimal) e-variables -/

section Numeraire

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A **numeraire e-variable** for alternative `Q` against null family `H₀` (Larsson, Ramdas, &
Ruf 2024): `Estar` is a valid e-variable for `H₀`, `Q`-a.e. measurable, and satisfies
`∫⁻ ω, E ω / Estar ω ∂Q ≤ 1` for every valid e-variable `E` for `H₀`. -/
structure IsNumeraireEVariable (Q : Measure Ω) (H₀ : Set (Measure Ω))
    (Estar : Ω → ℝ≥0∞) : Prop where
  isEVariable : IsEVariable H₀ Estar
  aemeasurable_alt : AEMeasurable Estar Q
  lintegral_div_le_one : ∀ E : Ω → ℝ≥0∞, IsEVariable H₀ E → ∫⁻ ω, E ω / Estar ω ∂Q ≤ 1

/-- Every numeraire e-variable is `Q`-a.e. strictly positive whenever `H₀` consists of
sub-probability measures (testing against the constant e-variable `1`). -/
theorem IsNumeraireEVariable.ae_pos {Q : Measure Ω} {H₀ : Set (Measure Ω)} {Estar : Ω → ℝ≥0∞}
    (hH : ∀ P ∈ H₀, P univ ≤ 1) (hstar : IsNumeraireEVariable Q H₀ Estar) :
    ∀ᵐ ω ∂Q, 0 < Estar ω := by
  have h1 : ∫⁻ ω, (1 : ℝ≥0∞) / Estar ω ∂Q ≤ 1 :=
    hstar.lintegral_div_le_one (fun _ => 1) (isEVariable_one hH)
  have hlt : ∀ᵐ ω ∂Q, (1 : ℝ≥0∞) / Estar ω < ⊤ :=
    ae_lt_top' (aemeasurable_const.fun_div hstar.aemeasurable_alt)
      (h1.trans_lt ENNReal.one_lt_top).ne
  filter_upwards [hlt] with ω hω
  by_contra h0
  have heq : Estar ω = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
  simp [heq] at hω

/-- If `Q ≪ P` for some `P ∈ H₀`, every e-variable for `H₀` is `Q`-a.e. finite. -/
theorem IsEVariable.ae_lt_top_of_ac {Q : Measure Ω} {H₀ : Set (Measure Ω)} {E : Ω → ℝ≥0∞}
    (hE : IsEVariable H₀ E) {P : Measure Ω} (hP : P ∈ H₀) (hQP : Q ≪ P) :
    ∀ᵐ ω ∂Q, E ω < ⊤ :=
  hQP.ae_le (hE.ae_lt_top hP)

/-- Every numeraire e-variable is `Q`-a.e. finite whenever `∃ P ∈ H₀, Q ≪ P`. -/
theorem IsNumeraireEVariable.ae_lt_top_of_ac {Q : Measure Ω} {H₀ : Set (Measure Ω)}
    {Estar : Ω → ℝ≥0∞} (hstar : IsNumeraireEVariable Q H₀ Estar)
    {P : Measure Ω} (hP : P ∈ H₀) (hQP : Q ≪ P) :
    ∀ᵐ ω ∂Q, Estar ω < ⊤ :=
  hstar.isEVariable.ae_lt_top_of_ac hP hQP

private theorem two_le_div_add_div_ennreal {a b : ℝ≥0∞} (ha0 : 0 < a) (ha : a < ⊤)
    (hb0 : 0 < b) (hb : b < ⊤) : (2 : ℝ≥0∞) ≤ a / b + b / a := by
  have har : 0 < a.toReal := ENNReal.toReal_pos ha0.ne' ha.ne
  have hbr : 0 < b.toReal := ENNReal.toReal_pos hb0.ne' hb.ne
  have hreal : (2 : ℝ) ≤ a.toReal / b.toReal + b.toReal / a.toReal := by
    have hmul : 2 * (a.toReal * b.toReal) ≤ a.toReal ^ 2 + b.toReal ^ 2 := by
      nlinarith [sq_nonneg (a.toReal - b.toReal)]
    have hdiv := (div_le_div_iff_of_pos_right (mul_pos har hbr)).mpr hmul
    have h1 : 2 * (a.toReal * b.toReal) / (a.toReal * b.toReal) = 2 := by
      field_simp [har.ne', hbr.ne']
    have h2 : (a.toReal ^ 2 + b.toReal ^ 2) / (a.toReal * b.toReal) =
        a.toReal / b.toReal + b.toReal / a.toReal := by
      field_simp [har.ne', hbr.ne']
    linarith
  have h1 : a / b = ENNReal.ofReal (a.toReal / b.toReal) := by
    rw [ENNReal.ofReal_div_of_pos hbr, ENNReal.ofReal_toReal ha.ne, ENNReal.ofReal_toReal hb.ne]
  have h2 : b / a = ENNReal.ofReal (b.toReal / a.toReal) := by
    rw [ENNReal.ofReal_div_of_pos har, ENNReal.ofReal_toReal hb.ne, ENNReal.ofReal_toReal ha.ne]
  rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (ENNReal.ofReal_ofNat 2).symm.trans_le (ENNReal.ofReal_le_ofReal hreal)

private theorem eq_of_div_add_div_eq_two {a b : ℝ≥0∞} (ha0 : 0 < a) (ha : a < ⊤)
    (hb0 : 0 < b) (hb : b < ⊤) (heq : a / b + b / a = 2) : a = b := by
  have har : 0 < a.toReal := ENNReal.toReal_pos ha0.ne' ha.ne
  have hbr : 0 < b.toReal := ENNReal.toReal_pos hb0.ne' hb.ne
  have htoR : a.toReal / b.toReal + b.toReal / a.toReal = 2 := by
    have h := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_add (ENNReal.div_ne_top ha.ne hb0.ne') (ENNReal.div_ne_top hb.ne ha0.ne'),
      ENNReal.toReal_div, ENNReal.toReal_div] at h
    simpa using h
  have hsq : (a.toReal - b.toReal) ^ 2 = 0 := by
    have hmul : (a.toReal / b.toReal + b.toReal / a.toReal) * (a.toReal * b.toReal) =
        2 * (a.toReal * b.toReal) := by rw [htoR]
    have hsimp : (a.toReal / b.toReal + b.toReal / a.toReal) * (a.toReal * b.toReal) =
        a.toReal ^ 2 + b.toReal ^ 2 := by field_simp [har.ne', hbr.ne']
    nlinarith
  exact (ENNReal.toReal_eq_toReal_iff' ha.ne hb.ne).mp (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- **`Q`-a.e. uniqueness of finite numeraire e-variables** (Larsson, Ramdas, & Ruf 2024): if
`E₁` and `E₂` are numeraire e-variables for `(Q, H₀)` under a probability measure `Q` and
`E₁ <ᵐ[Q] ⊤`, then `E₁ =ᵐ[Q] E₂`. -/
theorem IsNumeraireEVariable.ae_eq_of_ae_lt_top {Q : Measure Ω} [IsProbabilityMeasure Q]
    {H₀ : Set (Measure Ω)} (hH : ∀ P ∈ H₀, P univ ≤ 1) {E₁ E₂ : Ω → ℝ≥0∞}
    (h₁ : IsNumeraireEVariable Q H₀ E₁) (h₂ : IsNumeraireEVariable Q H₀ E₂)
    (hfin₁ : ∀ᵐ ω ∂Q, E₁ ω < ⊤) : E₁ =ᵐ[Q] E₂ := by
  have hpos₁ : ∀ᵐ ω ∂Q, 0 < E₁ ω := h₁.ae_pos hH
  have hpos₂ : ∀ᵐ ω ∂Q, 0 < E₂ ω := h₂.ae_pos hH
  have h12 : ∫⁻ ω, E₂ ω / E₁ ω ∂Q ≤ 1 := h₁.lintegral_div_le_one E₂ h₂.isEVariable
  have h21 : ∫⁻ ω, E₁ ω / E₂ ω ∂Q ≤ 1 := h₂.lintegral_div_le_one E₁ h₁.isEVariable
  have hfin₂ : ∀ᵐ ω ∂Q, E₂ ω < ⊤ := by
    have hdiv_fin : ∀ᵐ ω ∂Q, E₂ ω / E₁ ω < ⊤ :=
      ae_lt_top' (h₂.aemeasurable_alt.fun_div h₁.aemeasurable_alt)
        (h12.trans_lt ENNReal.one_lt_top).ne
    filter_upwards [hdiv_fin, hfin₁] with ω hdiv h1
    by_contra h2
    have h2top : E₂ ω = ⊤ := top_unique (not_lt.mp h2)
    rw [h2top, ENNReal.top_div_of_ne_top h1.ne] at hdiv
    exact lt_irrefl ⊤ hdiv
  have hsum_le : ∫⁻ ω, (E₁ ω / E₂ ω + E₂ ω / E₁ ω) ∂Q ≤ 2 := by
    rw [lintegral_add_left' (h₁.aemeasurable_alt.fun_div h₂.aemeasurable_alt)]
    exact (add_le_add h21 h12).trans_eq (by norm_num)
  have hge2 : ∀ᵐ ω ∂Q, (2 : ℝ≥0∞) ≤ E₁ ω / E₂ ω + E₂ ω / E₁ ω := by
    filter_upwards [hpos₁, hfin₁, hpos₂, hfin₂] with ω hp1 hf1 hp2 hf2
    exact two_le_div_add_div_ennreal hp1 hf1 hp2 hf2
  have hdiff_zero : ∫⁻ ω, ((E₁ ω / E₂ ω + E₂ ω / E₁ ω) - 2) ∂Q = 0 := by
    have hadd : ∫⁻ ω, (2 + ((E₁ ω / E₂ ω + E₂ ω / E₁ ω) - 2)) ∂Q ≤ 2 :=
      (lintegral_congr_ae (hge2.mono fun ω hω => add_tsub_cancel_of_le hω)).trans_le hsum_le
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one] at hadd
    exact le_antisymm
      (ENNReal.le_of_add_le_add_left (by norm_num) (hadd.trans_eq (add_zero 2).symm)) zero_le
  have hdiff_ae : ∀ᵐ ω ∂Q, (E₁ ω / E₂ ω + E₂ ω / E₁ ω) - 2 = 0 :=
    (lintegral_eq_zero_iff' (((h₁.aemeasurable_alt.fun_div h₂.aemeasurable_alt).fun_add
      (h₂.aemeasurable_alt.fun_div h₁.aemeasurable_alt)).fun_sub aemeasurable_const)).mp
      hdiff_zero
  filter_upwards [hpos₁, hfin₁, hpos₂, hfin₂, hge2, hdiff_ae] with ω hp1 hf1 hp2 hf2 hge hsub
  exact eq_of_div_add_div_eq_two hp1 hf1 hp2 hf2 (le_antisymm (tsub_eq_zero_iff_le.mp hsub) hge)

/-- **`Q`-a.e. uniqueness of numeraire e-variables under domination** (`∃ P ∈ H₀, Q ≪ P`). -/
theorem IsNumeraireEVariable.ae_eq {Q : Measure Ω} [IsProbabilityMeasure Q]
    {H₀ : Set (Measure Ω)} (hH : ∀ P ∈ H₀, P univ ≤ 1) {E₁ E₂ : Ω → ℝ≥0∞}
    (h₁ : IsNumeraireEVariable Q H₀ E₁) (h₂ : IsNumeraireEVariable Q H₀ E₂)
    {P : Measure Ω} (hP : P ∈ H₀) (hQP : Q ≪ P) : E₁ =ᵐ[Q] E₂ :=
  h₁.ae_eq_of_ae_lt_top hH h₂ (h₁.ae_lt_top_of_ac hP hQP)

/-- **Kelly / log-growth optimality of the numeraire e-variable:** for any `Q`-a.e. positive
valid e-variable `E` with `log (E / Estar)` integrable under `Q`,
`∫ ω, Real.log (E ω / Estar ω).toReal ∂Q ≤ 0`. -/
theorem IsNumeraireEVariable.integral_log_div_le_zero {Q : Measure Ω} [IsProbabilityMeasure Q]
    {H₀ : Set (Measure Ω)} {Estar E : Ω → ℝ≥0∞}
    (hstar : IsNumeraireEVariable Q H₀ Estar) (hfin_star : ∀ᵐ ω ∂Q, Estar ω < ⊤)
    (hE : IsEVariable H₀ E) (hEm : AEMeasurable E Q) (hEpos : ∀ᵐ ω ∂Q, 0 < E ω)
    (hint_log : Integrable (fun ω => Real.log (E ω / Estar ω).toReal) Q) :
    ∫ ω, Real.log (E ω / Estar ω).toReal ∂Q ≤ 0 := by
  have hdiv_le : ∫⁻ ω, E ω / Estar ω ∂Q ≤ 1 := hstar.lintegral_div_le_one E hE
  have hdiv_m : AEMeasurable (fun ω => E ω / Estar ω) Q := hEm.fun_div hstar.aemeasurable_alt
  have hdiv_fin : ∀ᵐ ω ∂Q, E ω / Estar ω < ⊤ :=
    ae_lt_top' hdiv_m (hdiv_le.trans_lt ENNReal.one_lt_top).ne
  have hdiv_int : Integrable (fun ω => (E ω / Estar ω).toReal) Q :=
    integrable_toReal_of_lintegral_ne_top hdiv_m (hdiv_le.trans_lt ENNReal.one_lt_top).ne
  have hdiv_exp_le : ∫ ω, (E ω / Estar ω).toReal ∂Q ≤ 1 := by
    rw [integral_toReal hdiv_m hdiv_fin]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hdiv_le).trans_eq ENNReal.toReal_one
  have hpt : ∀ᵐ ω ∂Q, Real.log (E ω / Estar ω).toReal ≤ (E ω / Estar ω).toReal - 1 := by
    filter_upwards [hEpos, hfin_star, hdiv_fin] with ω hEp hsf hdf
    have hpos : 0 < (E ω / Estar ω).toReal :=
      ENNReal.toReal_pos (ENNReal.div_pos hEp.ne' hsf.ne).ne' hdf.ne
    exact Real.log_le_sub_one_of_pos hpos
  calc ∫ ω, Real.log (E ω / Estar ω).toReal ∂Q
      ≤ ∫ ω, ((E ω / Estar ω).toReal - 1) ∂Q :=
        integral_mono_ae hint_log (hdiv_int.sub (integrable_const 1)) hpt
    _ = (∫ ω, (E ω / Estar ω).toReal ∂Q) - 1 := by
        rw [integral_sub hdiv_int (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
          one_mul]
    _ ≤ 0 := by linarith

/-- **Numeraire maximizes expected log-growth (`GRO`):** for every `Q`-a.e. positive valid
e-variable `E` with `log E` and `log Estar` integrable under `Q`,
`∫ ω, Real.log (E ω).toReal ∂Q ≤ ∫ ω, Real.log (Estar ω).toReal ∂Q`. -/
theorem IsNumeraireEVariable.integral_log_le {Q : Measure Ω} [IsProbabilityMeasure Q]
    {H₀ : Set (Measure Ω)} (hH : ∀ P ∈ H₀, P univ ≤ 1) {Estar E : Ω → ℝ≥0∞}
    (hstar : IsNumeraireEVariable Q H₀ Estar) (hfin_star : ∀ᵐ ω ∂Q, Estar ω < ⊤)
    (hE : IsEVariable H₀ E) (hEm : AEMeasurable E Q) (hEpos : ∀ᵐ ω ∂Q, 0 < E ω)
    (hint_E : Integrable (fun ω => Real.log (E ω).toReal) Q)
    (hint_star : Integrable (fun ω => Real.log (Estar ω).toReal) Q) :
    ∫ ω, Real.log (E ω).toReal ∂Q ≤ ∫ ω, Real.log (Estar ω).toReal ∂Q := by
  have hpos_star : ∀ᵐ ω ∂Q, 0 < Estar ω := hstar.ae_pos hH
  have hdiv_le : ∫⁻ ω, E ω / Estar ω ∂Q ≤ 1 := hstar.lintegral_div_le_one E hE
  have hdiv_fin : ∀ᵐ ω ∂Q, E ω / Estar ω < ⊤ :=
    ae_lt_top' (hEm.fun_div hstar.aemeasurable_alt) (hdiv_le.trans_lt ENNReal.one_lt_top).ne
  have hlog_eq : (fun ω => Real.log (E ω / Estar ω).toReal) =ᵐ[Q]
      fun ω => Real.log (E ω).toReal - Real.log (Estar ω).toReal := by
    filter_upwards [hEpos, hpos_star, hfin_star, hdiv_fin] with ω hEp hsp hsf hdf
    have hEfin : E ω < ⊤ := by
      by_contra htop
      have hEt : E ω = ⊤ := top_unique (not_lt.mp htop)
      rw [hEt, ENNReal.top_div_of_ne_top hsf.ne] at hdf
      exact lt_irrefl ⊤ hdf
    rw [ENNReal.toReal_div, Real.log_div (ENNReal.toReal_pos hEp.ne' hEfin.ne).ne'
      (ENNReal.toReal_pos hsp.ne' hsf.ne).ne']
  have hint_diff : Integrable (fun ω => Real.log (E ω / Estar ω).toReal) Q :=
    (hint_E.sub hint_star).congr hlog_eq.symm
  have hle0 := hstar.integral_log_div_le_zero hfin_star hE hEm hEpos hint_diff
  rw [integral_congr_ae hlog_eq, integral_sub hint_E hint_star] at hle0
  linarith

private theorem neg_two_le_log_one_add_div {t r : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2)
    (hr : 0 ≤ r) : -2 ≤ Real.log (1 + t * (r - 1)) / t := by
  have hge : 1 - t ≤ 1 + t * (r - 1) := by nlinarith
  have hlog_inv : Real.log (1 - t)⁻¹ ≤ t / (1 - t) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - t))
    have heq : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [show 1 - t ≠ 0 by linarith]; ring
    linarith
  have hlog_ge : -(t / (1 - t)) ≤ Real.log (1 - t) := by
    rw [Real.log_inv] at hlog_inv; linarith
  have h1 : -(t / (1 - t)) ≤ Real.log (1 + t * (r - 1)) :=
    hlog_ge.trans (Real.log_le_log (by linarith) hge)
  rw [le_div_iff₀ ht0]
  have h2 : t / (1 - t) ≤ 2 * t := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - t)]; nlinarith
  linarith

private theorem abs_log_one_add_mul_sub_one_le {t r M : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2)
    (hr0 : 0 ≤ r) (hrM : r ≤ M) :
    |Real.log (1 + t * (r - 1))| ≤ max (|Real.log (1 / 2)|) (|Real.log (1 + M)|) := by
  have hpos_arg : (1 / 2 : ℝ) ≤ 1 + t * (r - 1) := by nlinarith
  have h1 : Real.log (1 / 2) ≤ Real.log (1 + t * (r - 1)) :=
    Real.log_le_log (by norm_num) hpos_arg
  have h2 : Real.log (1 + t * (r - 1)) ≤ Real.log (1 + M) :=
    Real.log_le_log (by linarith) (by nlinarith)
  set C := max (|Real.log (1 / 2)|) (|Real.log (1 + M)|)
  have hlow : -C ≤ Real.log (1 / 2) := by
    have ha := neg_abs_le (Real.log (1 / 2))
    have hb : |Real.log (1 / 2)| ≤ C := le_max_left _ _
    linarith
  have hhigh : Real.log (1 + M) ≤ C :=
    (le_abs_self (Real.log (1 + M))).trans (le_max_right _ _)
  exact abs_le.mpr ⟨hlow.trans h1, h2.trans hhigh⟩

/-- Shifted log-difference-quotient bound for convex perturbations of a log-optimal e-variable:
if `E ≤ M * Estar` and `t ∈ (0, 1/2]`, then
`∫⁻ ω, ENNReal.ofReal (Real.log (1 + t * ((E ω / Estar ω).toReal - 1)) / t + 2) ∂Q ≤ 2`. -/
theorem lintegral_log_perturbation_le_two {Q : Measure Ω} [IsProbabilityMeasure Q]
    {H₀ : Set (Measure Ω)} {Estar E : Ω → ℝ≥0∞}
    (hEstar : IsEVariable H₀ Estar) (hstar_m : AEMeasurable Estar Q)
    (hpos_star : ∀ᵐ ω ∂Q, 0 < Estar ω) (hfin_star : ∀ᵐ ω ∂Q, Estar ω < ⊤)
    (hE : IsEVariable H₀ E) (hEm : AEMeasurable E Q) {M : ℕ}
    (hbdd : ∀ ω, E ω ≤ (M : ℝ≥0∞) * Estar ω) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2)
    (hopt : ∀ E' : Ω → ℝ≥0∞, IsEVariable H₀ E' → AEMeasurable E' Q →
      (∀ᵐ ω ∂Q, 0 < E' ω) → Integrable (fun ω => Real.log (E' ω / Estar ω).toReal) Q →
      ∫ ω, Real.log (E' ω / Estar ω).toReal ∂Q ≤ 0) :
    ∫⁻ ω, ENNReal.ofReal (Real.log (1 + t * ((E ω / Estar ω).toReal - 1)) / t + 2) ∂Q ≤ 2 := by
  let r : Ω → ℝ := fun ω => (E ω / Estar ω).toReal
  change ∫⁻ ω, ENNReal.ofReal (Real.log (1 + t * (r ω - 1)) / t + 2) ∂Q ≤ 2
  have hr_m : AEMeasurable r Q := (hEm.fun_div hstar_m).ennreal_toReal
  have hr_le (ω : Ω) : r ω ≤ M := by
    by_cases h0 : Estar ω = 0
    · have hE0 : E ω = 0 := nonpos_iff_eq_zero.mp (by simpa [h0] using hbdd ω)
      simp [r, h0, hE0]
    · by_cases htop : Estar ω = ⊤
      · simp [r, htop]
      · exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top M)
          ((ENNReal.div_le_div_right (hbdd ω) _).trans_eq
            (ENNReal.mul_div_cancel_right h0 htop))).trans_eq (ENNReal.toReal_natCast M)
  let Et : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (1 - t) * Estar ω + ENNReal.ofReal t * E ω
  have hEt : IsEVariable H₀ Et := hEstar.convex_combo hE (by
    rw [← ENNReal.ofReal_add (by linarith) ht0.le]; simp)
  have hEt_pos : ∀ᵐ ω ∂Q, 0 < Et ω := hpos_star.mono fun ω hsp =>
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne' hsp.ne') le_self_add
  have hratio : ∀ᵐ ω ∂Q, (Et ω / Estar ω).toReal = 1 + t * (r ω - 1) := by
    filter_upwards [hpos_star, hfin_star] with ω hsp hsf
    have hdiv : Et ω / Estar ω = ENNReal.ofReal (1 - t) + ENNReal.ofReal t * (E ω / Estar ω) := by
      dsimp only [Et]
      rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hsp.ne' hsf.ne, div_eq_mul_inv,
        div_eq_mul_inv, mul_assoc]
    have hEfin : E ω / Estar ω ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top M)
      ((ENNReal.div_le_div_right (hbdd ω) _).trans_eq (ENNReal.mul_div_cancel_right hsp.ne' hsf.ne))
    rw [hdiv, ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEfin),
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_mul, ENNReal.toReal_ofReal ht0.le]
    dsimp only [r]; ring
  have hint_log1 : Integrable (fun ω => Real.log (1 + t * (r ω - 1))) Q :=
    Integrable.of_bound
      ((aemeasurable_const.fun_add
        ((hr_m.fun_sub aemeasurable_const).const_mul t)).log).aestronglyMeasurable
      (max (|Real.log (1 / 2)|) (|Real.log (1 + (M : ℝ))|))
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact abs_log_one_add_mul_sub_one_le ht0 ht1 ENNReal.toReal_nonneg (hr_le ω))
  have hle0 := hopt Et hEt ((hstar_m.const_mul _).fun_add (hEm.const_mul _)) hEt_pos
    (hint_log1.congr (hratio.mono fun _ hω => (congrArg Real.log hω).symm))
  rw [integral_congr_ae (hratio.mono fun _ hω => congrArg Real.log hω)] at hle0
  have hint_g : Integrable (fun ω => Real.log (1 + t * (r ω - 1)) / t + 2) Q :=
    (hint_log1.div_const t).add (integrable_const 2)
  have hnn_g : ∀ᵐ ω ∂Q, 0 ≤ Real.log (1 + t * (r ω - 1)) / t + 2 :=
    ae_of_all _ fun ω => by
      linarith [neg_two_le_log_one_add_div ht0 ht1 (ENNReal.toReal_nonneg (a := E ω / Estar ω))]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g hnn_g, integral_add (hint_log1.div_const _)
    (integrable_const 2), integral_div, integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact (ENNReal.ofReal_le_ofReal (by
    linarith [div_nonpos_of_nonpos_of_nonneg hle0 ht0.le])).trans_eq (ENNReal.ofReal_ofNat 2)

/-- For any boundedly dominated e-variable `E ≤ M * Estar`, log-optimality of `Estar` implies
`∫⁻ ω, E ω / Estar ω ∂Q ≤ 1` via Fatou's lemma as the perturbation weight `t → 0⁺`. -/
theorem lintegral_div_le_one_of_bounded_log_optimal {Q : Measure Ω} [IsProbabilityMeasure Q]
    {H₀ : Set (Measure Ω)} {Estar E : Ω → ℝ≥0∞}
    (hEstar : IsEVariable H₀ Estar) (hstar_m : AEMeasurable Estar Q)
    (hpos_star : ∀ᵐ ω ∂Q, 0 < Estar ω) (hfin_star : ∀ᵐ ω ∂Q, Estar ω < ⊤)
    (hE : IsEVariable H₀ E) (hEm : AEMeasurable E Q) {M : ℕ}
    (hbdd : ∀ ω, E ω ≤ (M : ℝ≥0∞) * Estar ω)
    (hopt : ∀ E' : Ω → ℝ≥0∞, IsEVariable H₀ E' → AEMeasurable E' Q →
      (∀ᵐ ω ∂Q, 0 < E' ω) → Integrable (fun ω => Real.log (E' ω / Estar ω).toReal) Q →
      ∫ ω, Real.log (E' ω / Estar ω).toReal ∂Q ≤ 0) :
    ∫⁻ ω, E ω / Estar ω ∂Q ≤ 1 := by
  set t : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
  have ht_pos (n : ℕ) : 0 < t n := by positivity
  have ht_le (n : ℕ) : t n ≤ 1 / 2 := by
    dsimp only [t]
    rw [inv_le_comm₀ (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let r : Ω → ℝ := fun ω => (E ω / Estar ω).toReal
  have hr_m : AEMeasurable r Q := (hEm.fun_div hstar_m).ennreal_toReal
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (Real.log (1 + t n * (r ω - 1)) / t n + 2)
  have hg_m (n : ℕ) : AEMeasurable (g n) Q :=
    ((((aemeasurable_const.fun_add
      ((hr_m.fun_sub aemeasurable_const).const_mul (t n))).log).div_const
      (t n)).fun_add aemeasurable_const).ennreal_ofReal
  have hg_int (n : ℕ) : ∫⁻ ω, g n ω ∂Q ≤ 2 :=
    lintegral_log_perturbation_le_two hEstar hstar_m hpos_star hfin_star hE hEm hbdd
      (ht_pos n) (ht_le n) hopt
  have htend (ω : Ω) : Tendsto (fun n : ℕ => g n ω) atTop (𝓝 (ENNReal.ofReal (r ω + 1))) := by
    have hd : HasDerivAt (fun x : ℝ => Real.log (1 + x * (r ω - 1))) (r ω - 1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (r ω - 1)).const_add 1).log (by norm_num)
    have hslope : Tendsto (fun x : ℝ => Real.log (1 + x * (r ω - 1)) / x)
        (nhdsWithin 0 (Ioi 0)) (𝓝 (r ω - 1)) := by
      simpa [div_eq_inv_mul, smul_eq_mul] using hd.tendsto_slope_zero_right
    have ht0 : Tendsto t atTop (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))
        (Filter.Eventually.of_forall fun n => mem_Ioi.mpr (ht_pos n))
    have hadd : Tendsto (fun n : ℕ => Real.log (1 + t n * (r ω - 1)) / t n + 2) atTop
        (𝓝 (r ω + 1)) := by
      have h := (hslope.comp ht0).add (tendsto_const_nhds (x := (2 : ℝ)))
      simpa only [Function.comp_def, show r ω - 1 + 2 = r ω + 1 by ring] using h
    exact (ENNReal.continuous_ofReal.tendsto _).comp hadd
  have hfatou : ∫⁻ ω, ENNReal.ofReal (r ω + 1) ∂Q ≤ 2 := by
    calc ∫⁻ ω, ENNReal.ofReal (r ω + 1) ∂Q
        = ∫⁻ ω, liminf (fun n => g n ω) atTop ∂Q :=
          lintegral_congr fun ω => (htend ω).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, g n ω ∂Q) atTop := lintegral_liminf_le' hg_m
      _ ≤ 2 := liminf_le_of_le (by isBoundedDefault) fun _ hb =>
          let ⟨n, hn⟩ := hb.exists; hn.trans (hg_int n)
  have hsplit : ∫⁻ ω, (E ω / Estar ω + 1) ∂Q ≤ 2 := by
    refine (lintegral_congr_ae ?_).trans_le hfatou
    filter_upwards [hpos_star, hfin_star] with ω hsp hsf
    have hfin : E ω / Estar ω ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top M)
      ((ENNReal.div_le_div_right (hbdd ω) _).trans_eq (ENNReal.mul_div_cancel_right hsp.ne' hsf.ne))
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hfin,
      ENNReal.ofReal_one]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at hsplit
  exact ENNReal.le_of_add_le_add_right ENNReal.one_ne_top (hsplit.trans_eq (by norm_num))

/-- **Converse: log-optimality (`GRO`) implies the numeraire property** (Larsson, Ramdas, & Ruf
2024, Theorem 2.3): under domination `∃ P ∈ H₀, Q ≪ P`, if a `Q`-a.e. positive e-variable `Estar`
satisfies `∫ log (E' / Estar) ∂Q ≤ 0` for all `Q`-a.e. positive valid e-variables `E'` with
`log (E' / Estar)` integrable, then `IsNumeraireEVariable Q H₀ Estar`. -/
theorem isNumeraireEVariable_of_log_optimal {Q : Measure Ω} [IsProbabilityMeasure Q]
    {H₀ : Set (Measure Ω)} {P : Measure Ω} (hP : P ∈ H₀) (hQP : Q ≪ P)
    {Estar : Ω → ℝ≥0∞} (hEstar : IsEVariable H₀ Estar) (hpos_star : ∀ᵐ ω ∂Q, 0 < Estar ω)
    (hopt : ∀ E' : Ω → ℝ≥0∞, IsEVariable H₀ E' → AEMeasurable E' Q →
      (∀ᵐ ω ∂Q, 0 < E' ω) → Integrable (fun ω => Real.log (E' ω / Estar ω).toReal) Q →
      ∫ ω, Real.log (E' ω / Estar ω).toReal ∂Q ≤ 0) :
    IsNumeraireEVariable Q H₀ Estar where
  isEVariable := hEstar
  aemeasurable_alt := (hEstar.aemeasurable P hP).mono_ac hQP
  lintegral_div_le_one E hE := by
    have hstar_m : AEMeasurable Estar Q := (hEstar.aemeasurable P hP).mono_ac hQP
    have hEm : AEMeasurable E Q := (hE.aemeasurable P hP).mono_ac hQP
    have hfin_star : ∀ᵐ ω ∂Q, Estar ω < ⊤ := hEstar.ae_lt_top_of_ac hP hQP
    let EM : ℕ → Ω → ℝ≥0∞ := fun M ω => min (E ω) ((M : ℝ≥0∞) * Estar ω)
    have hEM_evar (M : ℕ) : IsEVariable H₀ (EM M) :=
      hE.of_ae_le (fun R hR => (hE.aemeasurable R hR).min ((hEstar.aemeasurable R hR).const_mul _))
        fun _ _ => ae_of_all _ fun _ => min_le_left _ _
    have hEM_m (M : ℕ) : AEMeasurable (EM M) Q := hEm.min (hstar_m.const_mul _)
    have hbound (M : ℕ) : ∫⁻ ω, EM M ω / Estar ω ∂Q ≤ 1 :=
      lintegral_div_le_one_of_bounded_log_optimal hEstar hstar_m hpos_star hfin_star
        (hEM_evar M) (hEM_m M) (fun _ => min_le_right _ _) hopt
    have hsup : (fun ω => E ω / Estar ω) =ᵐ[Q] fun ω => ⨆ M : ℕ, EM M ω / Estar ω := by
      filter_upwards [hpos_star, hfin_star, hE.ae_lt_top_of_ac hP hQP] with ω hsp hsf hEf
      refine le_antisymm ?_ (iSup_le fun M => ENNReal.div_le_div_right (min_le_left _ _) _)
      obtain ⟨M, hM⟩ := exists_nat_ge ((E ω).toReal / (Estar ω).toReal)
      have hle : E ω ≤ (M : ℝ≥0∞) * Estar ω := by
        have hsr : 0 < (Estar ω).toReal := ENNReal.toReal_pos hsp.ne' hsf.ne
        have hreal : (E ω).toReal ≤ (M : ℝ) * (Estar ω).toReal := (div_le_iff₀ hsr).mp hM
        rw [← ENNReal.ofReal_toReal hEf.ne, ← ENNReal.ofReal_natCast M,
          ← ENNReal.ofReal_toReal hsf.ne, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
        exact ENNReal.ofReal_le_ofReal hreal
      exact le_iSup_of_le M (by simp [EM, min_eq_left hle])
    rw [lintegral_congr_ae hsup, lintegral_iSup' (fun M => (hEM_m M).fun_div hstar_m)
      (ae_of_all _ fun ω m n hmn => ENNReal.div_le_div_right
        (min_le_min_left _ (mul_le_mul_left (Nat.cast_le.mpr hmn) _)) _)]
    exact iSup_le hbound

/-! ### Simple-null KL characterization -/

/-- **Simple null numeraire characterization:** for any probability measure `Q` and σ-finite
measure `P` with `Q ≪ P`, `Q.rnDeriv P` is a numeraire e-variable for `(Q, {P})`. -/
theorem isNumeraireEVariable_rnDeriv {P Q : Measure Ω} [IsProbabilityMeasure Q]
    [SigmaFinite P] (hQP : Q ≪ P) : IsNumeraireEVariable Q {P} (Q.rnDeriv P) where
  isEVariable := isEVariable_rnDeriv (by simp)
  aemeasurable_alt := (Q.measurable_rnDeriv P).aemeasurable
  lintegral_div_le_one E hE := by
    have hEm : AEMeasurable E P := hE.aemeasurable P (mem_singleton P)
    have hdens : P.withDensity (Q.rnDeriv P) = Q := Measure.withDensity_rnDeriv_eq Q P hQP
    calc ∫⁻ ω, E ω / Q.rnDeriv P ω ∂Q
        = ∫⁻ ω, E ω / Q.rnDeriv P ω ∂(P.withDensity (Q.rnDeriv P)) := by rw [hdens]
      _ = ∫⁻ ω, Q.rnDeriv P ω * (E ω / Q.rnDeriv P ω) ∂P :=
          lintegral_withDensity_eq_lintegral_mul₀ (Q.measurable_rnDeriv P).aemeasurable
            (hEm.fun_div (Q.measurable_rnDeriv P).aemeasurable)
      _ ≤ ∫⁻ ω, E ω ∂P := lintegral_mono fun ω => by
          rcases eq_or_ne (Q.rnDeriv P ω) 0 with h0 | h0
          · simp [h0]
          · rcases eq_or_ne (Q.rnDeriv P ω) ⊤ with htop | htop
            · simp [htop]
            · rw [mul_comm, ENNReal.div_mul_cancel h0 htop]
      _ ≤ 1 := hE.lintegral_le_one P (mem_singleton P)

/-- The expected log-growth rate of the simple-null numeraire `Q.rnDeriv P` equals `KL(Q ‖ P)`. -/
theorem integral_log_rnDeriv_eq_toReal_klDiv {P Q : Measure Ω} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (hQP : Q ≪ P) :
    ∫ ω, Real.log (Q.rnDeriv P ω).toReal ∂Q = (klDiv Q P).toReal :=
  (toReal_klDiv_of_measure_eq hQP (by simp [measure_univ])).symm

end Numeraire

/-! ### Convex finite-null Reverse Information Projection (RIPr) characterization -/

section FiniteRIPr

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Convex mixture `(1 - t) P₁ + t P₂` of two PMFs for `t ∈ [0, 1]`. -/
@[expose]
noncomputable def pmfMix {β : Type*} (t : ℝ≥0) (ht : t ≤ 1) (P₁ P₂ : PMF β) : PMF β :=
  ⟨fun a => ENNReal.ofReal (1 - (t : ℝ)) * P₁ a + (t : ℝ≥0∞) * P₂ a, by
    refine CompleteLattice.summable.hasSum_iff.mpr ?_
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, P₁.tsum_coe, P₂.tsum_coe,
      mul_one, mul_one]
    have ht1 : (t : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr ht
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (sub_nonneg.mpr ht1) t.coe_nonneg]
    simp⟩

/-- Pointwise likelihood ratio `Q a / P a` of two PMFs on `α`. -/
@[expose]
noncomputable def pmfRatio {β : Type*} (Q P : PMF β) (a : β) : ℝ≥0∞ :=
  Q a / P a

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- Pointwise formula for `pmfMix`. -/
@[simp, scoped grind =]
theorem pmfMix_apply {t : ℝ≥0} (ht : t ≤ 1) (P₁ P₂ : PMF α) (a : α) :
    pmfMix t ht P₁ P₂ a = ENNReal.ofReal (1 - (t : ℝ)) * P₁ a + (t : ℝ≥0∞) * P₂ a :=
  rfl

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- Pointwise formula for `pmfRatio`. -/
@[simp, scoped grind =]
theorem pmfRatio_apply (Q P : PMF α) (a : α) : pmfRatio Q P a = Q a / P a :=
  rfl

private theorem lintegral_pmf_toMeasure_eq_sum [Fintype α] (P : PMF α) (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂P.toMeasure = ∑ a : α, f a * P a := by
  rw [lintegral_fintype]
  exact Finset.sum_congr rfl fun a _ => by
    rw [PMF.toMeasure_apply_singleton P a (measurableSet_singleton a)]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- Directional derivative of `t ↦ KL(Q ‖ (1 - t) P* + t P)` at `t = 0` on a finite type:
equals `1 - ∑ a, P(a) * (Q(a) / P*(a))`. -/
theorem hasDerivAt_klDiv_pmfMix [Fintype α] {Q Pstar P : PMF α}
    (hsupp : Q.support ⊆ Pstar.support) :
    HasDerivAt
      (fun t : ℝ => ∑ a : α,
        (Q a).toReal * Real.log ((Q a).toReal / ((1 - t) * (Pstar a).toReal + t * (P a).toReal)))
      (1 - ∑ a : α, (P a).toReal * ((Q a).toReal / (Pstar a).toReal)) 0 := by
  have hterm (a : α) :
      HasDerivAt (fun t : ℝ => (Q a).toReal *
          Real.log ((Q a).toReal / ((1 - t) * (Pstar a).toReal + t * (P a).toReal)))
        ((Q a).toReal - (P a).toReal * ((Q a).toReal / (Pstar a).toReal)) 0 := by
    by_cases hqa : Q a = 0
    · simp only [hqa, ENNReal.toReal_zero, zero_mul, zero_div, mul_zero, sub_zero]
      exact hasDerivAt_const 0 0
    · have hpa : Pstar a ≠ 0 :=
        (PMF.mem_support_iff Pstar a).mp (hsupp ((PMF.mem_support_iff Q a).mpr hqa))
      have hq_pos : 0 < (Q a).toReal := ENNReal.toReal_pos hqa (Q.apply_ne_top a)
      have hp_pos : 0 < (Pstar a).toReal := ENNReal.toReal_pos hpa (Pstar.apply_ne_top a)
      have hd_lin : HasDerivAt (fun t : ℝ => (1 - t) * (Pstar a).toReal + t * (P a).toReal)
          ((P a).toReal - (Pstar a).toReal) 0 := by
        have h1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const
          (Pstar a).toReal
        have h2 := (hasDerivAt_id (0 : ℝ)).mul_const (P a).toReal
        exact (h1.fun_add h2).congr_deriv (by ring)
      have hval0 : (1 - (0 : ℝ)) * (Pstar a).toReal + 0 * (P a).toReal = (Pstar a).toReal := by
        ring
      have hd_div := (hasDerivAt_const (0 : ℝ) (Q a).toReal).fun_div hd_lin
        (hval0.symm ▸ hp_pos.ne')
      have hd_log := hd_div.log (by rw [hval0]; exact (div_pos hq_pos hp_pos).ne')
      refine (hd_log.const_mul (Q a).toReal).congr_deriv ?_
      rw [hval0]
      field_simp [hq_pos.ne', hp_pos.ne']
      ring
  have hsum := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) => hterm a
  simpa only [Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal] using hsum

/-- **Reverse Pythagorean / RIPr sufficient condition:** if `Q.support ⊆ P*.support` and
`∑ a, P(a) * (Q(a) / P*(a)) ≤ 1`, then
`klDiv Q.toMeasure P*.toMeasure ≤ klDiv Q.toMeasure P.toMeasure`. -/
theorem klDiv_le_of_sum_mul_ratio_le_one [Fintype α] {Q Pstar P : PMF α}
    (hsupp : Q.support ⊆ Pstar.support)
    (hle : ∑ a : α, (P a).toReal * ((Q a).toReal / (Pstar a).toReal) ≤ 1) :
    klDiv Q.toMeasure Pstar.toMeasure ≤ klDiv Q.toMeasure P.toMeasure := by
  by_cases hPQ : Q.support ⊆ P.support
  · have hne_star := Cslib.Probability.PMF.klDiv_toMeasure_ne_top_iff.mpr hsupp
    have hne_P := Cslib.Probability.PMF.klDiv_toMeasure_ne_top_iff.mpr hPQ
    rw [← ENNReal.toReal_le_toReal hne_star hne_P,
      Cslib.Probability.PMF.toReal_klDiv_toMeasure hsupp,
      Cslib.Probability.PMF.toReal_klDiv_toMeasure hPQ]
    have hdiff : ∑ a : α, (Q a).toReal * Real.log ((Q a).toReal / (Pstar a).toReal) -
        ∑ a : α, (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal) ≤ 0 := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ a : α, ((Q a).toReal * Real.log ((Q a).toReal / (Pstar a).toReal) -
              (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal))
          ≤ ∑ a : α, ((P a).toReal * ((Q a).toReal / (Pstar a).toReal) - (Q a).toReal) := by
            refine Finset.sum_le_sum fun a _ => ?_
            by_cases hqa : Q a = 0
            · simp [hqa]
            · have hpsa : Pstar a ≠ 0 :=
                (PMF.mem_support_iff Pstar a).mp (hsupp ((PMF.mem_support_iff Q a).mpr hqa))
              have hpa : P a ≠ 0 :=
                (PMF.mem_support_iff P a).mp (hPQ ((PMF.mem_support_iff Q a).mpr hqa))
              have hqr : 0 < (Q a).toReal := ENNReal.toReal_pos hqa (Q.apply_ne_top a)
              have hpsr : 0 < (Pstar a).toReal := ENNReal.toReal_pos hpsa (Pstar.apply_ne_top a)
              have hpr : 0 < (P a).toReal := ENNReal.toReal_pos hpa (P.apply_ne_top a)
              have hlog_sub : Real.log ((Q a).toReal / (Pstar a).toReal) -
                  Real.log ((Q a).toReal / (P a).toReal) =
                    Real.log ((P a).toReal / (Pstar a).toReal) := by
                rw [Real.log_div hqr.ne' hpsr.ne', Real.log_div hqr.ne' hpr.ne',
                  Real.log_div hpr.ne' hpsr.ne']; ring
              have hle' := mul_le_mul_of_nonneg_left
                (Real.log_le_sub_one_of_pos (div_pos hpr hpsr)) hqr.le
              have hsimp : (Q a).toReal * ((P a).toReal / (Pstar a).toReal - 1) =
                  (P a).toReal * ((Q a).toReal / (Pstar a).toReal) - (Q a).toReal := by ring
              have hterm_eq : (Q a).toReal * Real.log ((Q a).toReal / (Pstar a).toReal) -
                  (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal) =
                  (Q a).toReal * Real.log ((P a).toReal / (Pstar a).toReal) := by
                rw [← mul_sub, hlog_sub]
              linarith
        _ = ∑ a : α, (P a).toReal * ((Q a).toReal / (Pstar a).toReal) - 1 := by
            rw [Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal]
        _ ≤ 0 := by linarith
    linarith
  · have htop : klDiv Q.toMeasure P.toMeasure = ⊤ := by
      by_contra hne
      exact hPQ (Cslib.Probability.PMF.klDiv_toMeasure_ne_top_iff.mp hne)
    simp [htop]

/-- First-order RIPr optimality on a finite convex null family: if `P* ∈ H₀` minimizes
`klDiv Q.toMeasure ·` over a convex set `H₀ : Set (PMF α)` and `Q.support ⊆ P*.support`, then
`pmfRatio Q P*` is a valid e-variable for `PMF.toMeasure '' H₀`. -/
theorem isEVariable_pmfRatio_of_isRIPr [Finite α] {H₀ : Set (PMF α)}
    (hconv : ∀ P₁ ∈ H₀, ∀ P₂ ∈ H₀, ∀ t : ℝ≥0, ∀ ht : t ≤ 1, pmfMix t ht P₁ P₂ ∈ H₀)
    {Q Pstar : PMF α} (hPstar : Pstar ∈ H₀) (hsupp : Q.support ⊆ Pstar.support)
    (hmin : ∀ P ∈ H₀, klDiv Q.toMeasure Pstar.toMeasure ≤ klDiv Q.toMeasure P.toMeasure) :
    IsEVariable (PMF.toMeasure '' H₀) (pmfRatio Q Pstar) where
  aemeasurable _ _ := (measurable_of_countable _).aemeasurable
  lintegral_le_one R hR := by
    let _ := Fintype.ofFinite α
    obtain ⟨P, hP, rfl⟩ := hR
    rw [lintegral_pmf_toMeasure_eq_sum]
    set g : ℝ → ℝ := fun t => ∑ a : α,
      (Q a).toReal * Real.log ((Q a).toReal / ((1 - t) * (Pstar a).toReal + t * (P a).toReal))
    have hg_ge : ∀ t ∈ Ioo (0 : ℝ) 1, g 0 ≤ g t := by
      intro t ⟨ht0, ht1⟩
      set tn : ℝ≥0 := ⟨t, ht0.le⟩
      have htn_coe : (tn : ℝ) = t := rfl
      have htn1 : tn ≤ 1 := ht1.le
      have hmix_supp : Q.support ⊆ (pmfMix tn htn1 Pstar P).support := by
        intro a ha
        rw [PMF.mem_support_iff, pmfMix_apply]
        have hpa : Pstar a ≠ 0 := (PMF.mem_support_iff Pstar a).mp (hsupp ha)
        exact ne_of_gt (lt_of_lt_of_le (ENNReal.mul_pos
          (ENNReal.ofReal_pos.mpr (by linarith)).ne' hpa) le_self_add)
      have hreal := ENNReal.toReal_mono
        (Cslib.Probability.PMF.klDiv_toMeasure_ne_top_iff.mpr hmix_supp)
        (hmin (pmfMix tn htn1 Pstar P) (hconv Pstar hPstar P hP tn htn1))
      rw [Cslib.Probability.PMF.toReal_klDiv_toMeasure hsupp,
        Cslib.Probability.PMF.toReal_klDiv_toMeasure hmix_supp] at hreal
      have hg0 : g 0 = ∑ a : α, (Q a).toReal * Real.log ((Q a).toReal / (Pstar a).toReal) := by
        simp [g]
      rw [hg0]
      refine hreal.trans_eq (Finset.sum_congr rfl fun a _ => ?_)
      have h1mt : 0 ≤ 1 - t := by linarith
      simp only [pmfMix_apply, ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Pstar.apply_ne_top a))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (P.apply_ne_top a)),
        ENNReal.toReal_mul, ENNReal.coe_toReal, htn_coe, ENNReal.toReal_ofReal h1mt]
    have hslope_nn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (g t - g 0) / t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact div_nonneg (sub_nonneg.mpr (hg_ge t ht)) ht.1.le
    have hslope_lim : Tendsto (fun t : ℝ => (g t - g 0) / t) (𝓝[>] 0)
        (𝓝 (1 - ∑ a : α, (P a).toReal * ((Q a).toReal / (Pstar a).toReal))) := by
      simpa [g, div_eq_inv_mul, smul_eq_mul] using
        (hasDerivAt_klDiv_pmfMix (P := P) hsupp).tendsto_slope_zero_right
    have hd_nn : 0 ≤ 1 - ∑ a : α, (P a).toReal * ((Q a).toReal / (Pstar a).toReal) :=
      ge_of_tendsto hslope_lim hslope_nn
    calc ∑ a : α, pmfRatio Q Pstar a * P a
        = ∑ a : α, ENNReal.ofReal ((P a).toReal * ((Q a).toReal / (Pstar a).toReal)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases hqa : Q a = 0
          · simp [pmfRatio, hqa]
          · have hpa : Pstar a ≠ 0 :=
              (PMF.mem_support_iff Pstar a).mp (hsupp ((PMF.mem_support_iff Q a).mpr hqa))
            rw [pmfRatio_apply, mul_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal (P.apply_ne_top a),
              ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hpa (Pstar.apply_ne_top a)),
              ENNReal.ofReal_toReal (Q.apply_ne_top a),
              ENNReal.ofReal_toReal (Pstar.apply_ne_top a)]
      _ = ENNReal.ofReal (∑ a : α, (P a).toReal * ((Q a).toReal / (Pstar a).toReal)) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
      _ ≤ 1 := (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq ENNReal.ofReal_one

/-- **RIPr $\iff$ Numeraire characterization on a convex finite null family** (Grünwald, de Heide,
& Koolen 2024; Larsson, Ramdas, & Ruf 2024): for a convex null set `H₀ : Set (PMF α)` and
`P* ∈ H₀` with `Q.support ⊆ P*.support`, `pmfRatio Q P*` is the numeraire e-variable for
`(Q.toMeasure, PMF.toMeasure '' H₀)` if and only if `P*` minimizes `klDiv Q.toMeasure ·` over
`H₀`. -/
theorem isNumeraireEVariable_pmfRatio_iff_isRIPr [Finite α] {H₀ : Set (PMF α)}
    (hconv : ∀ P₁ ∈ H₀, ∀ P₂ ∈ H₀, ∀ t : ℝ≥0, ∀ ht : t ≤ 1, pmfMix t ht P₁ P₂ ∈ H₀)
    {Q Pstar : PMF α} (hPstar : Pstar ∈ H₀) (hsupp : Q.support ⊆ Pstar.support) :
    IsNumeraireEVariable Q.toMeasure (PMF.toMeasure '' H₀) (pmfRatio Q Pstar) ↔
      ∀ P ∈ H₀, klDiv Q.toMeasure Pstar.toMeasure ≤ klDiv Q.toMeasure P.toMeasure := by
  let _ := Fintype.ofFinite α
  constructor
  · intro hnum P hP
    have hle1 := hnum.isEVariable.lintegral_le_one P.toMeasure ⟨P, hP, rfl⟩
    rw [lintegral_pmf_toMeasure_eq_sum] at hle1
    have hsum_le : ∑ a : α, (P a).toReal * ((Q a).toReal / (Pstar a).toReal) ≤ 1 := by
      have h1 : ENNReal.ofReal (∑ a : α, (P a).toReal * ((Q a).toReal / (Pstar a).toReal)) ≤ 1 := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
        refine (Finset.sum_le_sum fun a _ => ?_).trans hle1
        by_cases hqa : Q a = 0
        · simp [hqa]
        · have hpsa : Pstar a ≠ 0 :=
            (PMF.mem_support_iff Pstar a).mp (hsupp ((PMF.mem_support_iff Q a).mpr hqa))
          rw [pmfRatio_apply, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (P.apply_ne_top a),
            ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hpsa (Pstar.apply_ne_top a)),
            ENNReal.ofReal_toReal (Q.apply_ne_top a),
            ENNReal.ofReal_toReal (Pstar.apply_ne_top a), mul_comm]
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by simpa using h1)
    exact klDiv_le_of_sum_mul_ratio_le_one hsupp hsum_le
  · intro hmin
    refine ⟨isEVariable_pmfRatio_of_isRIPr hconv hPstar hsupp hmin,
      (measurable_of_countable _).aemeasurable, fun E hE => ?_⟩
    rw [lintegral_pmf_toMeasure_eq_sum]
    have hle_star := hE.lintegral_le_one Pstar.toMeasure ⟨Pstar, hPstar, rfl⟩
    rw [lintegral_pmf_toMeasure_eq_sum] at hle_star
    refine (Finset.sum_le_sum fun a _ => ?_).trans hle_star
    by_cases hqa : Q a = 0
    · simp [hqa]
    · have hpsa : Pstar a ≠ 0 :=
        (PMF.mem_support_iff Pstar a).mp (hsupp ((PMF.mem_support_iff Q a).mpr hqa))
      have hrat_ne0 : pmfRatio Q Pstar a ≠ 0 :=
        (ENNReal.div_pos hqa (Pstar.apply_ne_top a)).ne'
      have hrat_ne_top : pmfRatio Q Pstar a ≠ ⊤ :=
        ENNReal.div_ne_top (Q.apply_ne_top a) hpsa
      have hQ_eq : Q a = pmfRatio Q Pstar a * Pstar a :=
        (ENNReal.div_mul_cancel hpsa (Pstar.apply_ne_top a)).symm
      conv_lhs => rw [hQ_eq, ← mul_assoc, ENNReal.div_mul_cancel hrat_ne0 hrat_ne_top]

end FiniteRIPr

/-! ### Universal Inference / Split-LRT (Wasserman, Ramdas, & Balakrishnan 2020) -/

section UniversalInference

variable {Ω₀ Ω₁ Θ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]

/-- **Split likelihood-ratio statistic** (Wasserman, Ramdas, & Balakrishnan 2020, Theorem 1):
given likelihood densities `L : Θ → Ω₁ → ℝ≥0∞`, an arbitrary estimator `θ₁ : Ω₀ → Θ` computed from
the first split `x₀`, and a null maximizer `θ₀ : Ω₁ → Θ` computed from the second split `x₁`,
`splitLRT L θ₁ θ₀ (x₀, x₁) = L (θ₁ x₀) x₁ / L (θ₀ x₁) x₁`. -/
@[expose]
noncomputable def splitLRT (L : Θ → Ω₁ → ℝ≥0∞) (θ₁ : Ω₀ → Θ) (θ₀ : Ω₁ → Θ)
    (p : Ω₀ × Ω₁) : ℝ≥0∞ :=
  L (θ₁ p.1) p.2 / L (θ₀ p.2) p.2

/-- **Cross-fit averaged split-LRT** (Wasserman, Ramdas, & Balakrishnan 2020, §2): average of the
forward split-LRT on `(x₀, x₁)` and the swapped split-LRT on `(x₁, x₀)`. -/
@[expose]
noncomputable def crossFitSplitLRT (L₁ : Θ → Ω₁ → ℝ≥0∞) (L₀ : Θ → Ω₀ → ℝ≥0∞)
    (θ₁ : Ω₀ → Θ) (θ₀ : Ω₁ → Θ) (θ₁' : Ω₁ → Θ) (θ₀' : Ω₀ → Θ) (p : Ω₀ × Ω₁) : ℝ≥0∞ :=
  (splitLRT L₁ θ₁ θ₀ p + splitLRT L₀ θ₁' θ₀' (p.2, p.1)) / 2

omit [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] in
/-- Evaluation formula for `splitLRT`. -/
@[simp, scoped grind =]
theorem splitLRT_apply (L : Θ → Ω₁ → ℝ≥0∞) (θ₁ : Ω₀ → Θ) (θ₀ : Ω₁ → Θ) (x₀ : Ω₀) (x₁ : Ω₁) :
    splitLRT L θ₁ θ₀ (x₀, x₁) = L (θ₁ x₀) x₁ / L (θ₀ x₁) x₁ :=
  rfl

omit [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] in
/-- Evaluation formula for `crossFitSplitLRT`. -/
@[simp, scoped grind =]
theorem crossFitSplitLRT_apply (L₁ : Θ → Ω₁ → ℝ≥0∞) (L₀ : Θ → Ω₀ → ℝ≥0∞)
    (θ₁ : Ω₀ → Θ) (θ₀ : Ω₁ → Θ) (θ₁' : Ω₁ → Θ) (θ₀' : Ω₀ → Θ) (x₀ : Ω₀) (x₁ : Ω₁) :
    crossFitSplitLRT L₁ L₀ θ₁ θ₀ θ₁' θ₀' (x₀, x₁) =
      (splitLRT L₁ θ₁ θ₀ (x₀, x₁) + splitLRT L₀ θ₁' θ₀' (x₁, x₀)) / 2 :=
  rfl

/-- **Universal Inference / Split-LRT Validity (Wasserman, Ramdas, & Balakrishnan 2020,
Theorem 1):** with ZERO regularity conditions on the null set `Θ₀`, if `L θ` are sub-probability
densities with respect to a dominating measure `μ` on `Ω₁`, `θ₁ : Ω₀ → Θ` is any split-0 estimator,
and `θ₀ : Ω₁ → Θ` dominates `L θ` for every `θ ∈ Θ₀` (`∀ θ ∈ Θ₀, ∀ x₁, L θ x₁ ≤ L (θ₀ x₁) x₁`),
then `splitLRT L θ₁ θ₀` is a valid e-variable for every product null
`(P₀ θ).prod (μ.withDensity (L θ))` (`θ ∈ Θ₀`, `P₀ θ univ ≤ 1`). -/
theorem isEVariable_splitLRT {μ : Measure Ω₁} [SFinite μ]
    {Θ₀ : Set Θ} {P₀ : Θ → Measure Ω₀} (hP₀_fin : ∀ θ ∈ Θ₀, P₀ θ univ ≤ 1)
    (hP₀_sf : ∀ θ ∈ Θ₀, SFinite (P₀ θ))
    {L : Θ → Ω₁ → ℝ≥0∞} (hLm : ∀ θ, Measurable (L θ))
    (hL_dens : ∀ θ, ∫⁻ x₁, L θ x₁ ∂μ ≤ 1)
    {θ₁ : Ω₀ → Θ} {θ₀ : Ω₁ → Θ}
    (hjoint : Measurable (fun p : Ω₀ × Ω₁ => L (θ₁ p.1) p.2))
    (hden : Measurable (fun x₁ : Ω₁ => L (θ₀ x₁) x₁))
    (hmle : ∀ θ ∈ Θ₀, ∀ x₁ : Ω₁, L θ x₁ ≤ L (θ₀ x₁) x₁) :
    IsEVariable {P : Measure (Ω₀ × Ω₁) | ∃ θ ∈ Θ₀, P = (P₀ θ).prod (μ.withDensity (L θ))}
      (splitLRT L θ₁ θ₀) where
  aemeasurable _ _ := (hjoint.div (hden.comp measurable_snd)).aemeasurable
  lintegral_le_one P hP := by
    obtain ⟨θ, hθ, rfl⟩ := hP
    have : SFinite (P₀ θ) := hP₀_sf θ hθ
    have : IsFiniteMeasure (μ.withDensity (L θ)) := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (hL_dens θ).trans_lt ENNReal.one_lt_top⟩
    have hm_stat : Measurable (splitLRT L θ₁ θ₀) := hjoint.div (hden.comp measurable_snd)
    rw [lintegral_prod _ hm_stat.aemeasurable]
    have hinner (x₀ : Ω₀) :
        ∫⁻ x₁, splitLRT L θ₁ θ₀ (x₀, x₁) ∂(μ.withDensity (L θ)) ≤ 1 := by
      have hm_x₀ : Measurable (fun x₁ : Ω₁ => splitLRT L θ₁ θ₀ (x₀, x₁)) :=
        hm_stat.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_withDensity_eq_lintegral_mul _ (hLm θ) hm_x₀]
      refine (lintegral_mono fun x₁ => ?_).trans (hL_dens (θ₁ x₀))
      change L θ x₁ * (L (θ₁ x₀) x₁ / L (θ₀ x₁) x₁) ≤ L (θ₁ x₀) x₁
      have hdom := hmle θ hθ x₁
      rcases eq_or_ne (L (θ₀ x₁) x₁) 0 with h0 | h0
      · have hθ0 : L θ x₁ = 0 := nonpos_iff_eq_zero.mp (h0 ▸ hdom)
        simp [hθ0]
      · rcases eq_or_ne (L (θ₀ x₁) x₁) ⊤ with htop | htop
        · simp [htop]
        · calc L θ x₁ * (L (θ₁ x₀) x₁ / L (θ₀ x₁) x₁)
              ≤ L (θ₀ x₁) x₁ * (L (θ₁ x₀) x₁ / L (θ₀ x₁) x₁) := mul_le_mul_left hdom _
            _ = L (θ₁ x₀) x₁ := by rw [mul_comm, ENNReal.div_mul_cancel h0 htop]
    calc ∫⁻ x₀, ∫⁻ x₁, splitLRT L θ₁ θ₀ (x₀, x₁) ∂(μ.withDensity (L θ)) ∂(P₀ θ)
        ≤ ∫⁻ _x₀, (1 : ℝ≥0∞) ∂(P₀ θ) := lintegral_mono hinner
      _ = P₀ θ univ := by simp
      _ ≤ 1 := hP₀_fin θ hθ

/-- **Cross-fit Split-LRT Validity (Wasserman, Ramdas, & Balakrishnan 2020, §2):** averaging the
forward and swapped split-LRT e-statistics produces a valid e-variable for every product null
`(μ₀.withDensity (L₀ θ)).prod (μ₁.withDensity (L₁ θ))` (`θ ∈ Θ₀`). -/
theorem isEVariable_crossFitSplitLRT {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁}
    [SFinite μ₀] [SFinite μ₁] {Θ₀ : Set Θ}
    {L₀ : Θ → Ω₀ → ℝ≥0∞} {L₁ : Θ → Ω₁ → ℝ≥0∞}
    (hL₀m : ∀ θ, Measurable (L₀ θ)) (hL₁m : ∀ θ, Measurable (L₁ θ))
    (hL₀_dens : ∀ θ, ∫⁻ x₀, L₀ θ x₀ ∂μ₀ ≤ 1) (hL₁_dens : ∀ θ, ∫⁻ x₁, L₁ θ x₁ ∂μ₁ ≤ 1)
    {θ₁ : Ω₀ → Θ} {θ₀ : Ω₁ → Θ} {θ₁' : Ω₁ → Θ} {θ₀' : Ω₀ → Θ}
    (hjoint₁ : Measurable (fun p : Ω₀ × Ω₁ => L₁ (θ₁ p.1) p.2))
    (hden₁ : Measurable (fun x₁ : Ω₁ => L₁ (θ₀ x₁) x₁))
    (hmle₁ : ∀ θ ∈ Θ₀, ∀ x₁ : Ω₁, L₁ θ x₁ ≤ L₁ (θ₀ x₁) x₁)
    (hjoint₀ : Measurable (fun p : Ω₁ × Ω₀ => L₀ (θ₁' p.1) p.2))
    (hden₀ : Measurable (fun x₀ : Ω₀ => L₀ (θ₀' x₀) x₀))
    (hmle₀ : ∀ θ ∈ Θ₀, ∀ x₀ : Ω₀, L₀ θ x₀ ≤ L₀ (θ₀' x₀) x₀) :
    IsEVariable
      {P : Measure (Ω₀ × Ω₁) |
        ∃ θ ∈ Θ₀, P = (μ₀.withDensity (L₀ θ)).prod (μ₁.withDensity (L₁ θ))}
      (crossFitSplitLRT L₁ L₀ θ₁ θ₀ θ₁' θ₀') := by
  have hfin₀ (θ : Θ) : (μ₀.withDensity (L₀ θ)) univ ≤ 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hL₀_dens θ
  have hfin₁ (θ : Θ) : (μ₁.withDensity (L₁ θ)) univ ≤ 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hL₁_dens θ
  have hfm₀ (θ : Θ) : IsFiniteMeasure (μ₀.withDensity (L₀ θ)) :=
    ⟨(hfin₀ θ).trans_lt ENNReal.one_lt_top⟩
  have hfm₁ (θ : Θ) : IsFiniteMeasure (μ₁.withDensity (L₁ θ)) :=
    ⟨(hfin₁ θ).trans_lt ENNReal.one_lt_top⟩
  have hfwd := isEVariable_splitLRT (μ := μ₁) (Θ₀ := Θ₀)
    (P₀ := fun θ => μ₀.withDensity (L₀ θ)) (fun θ _ => hfin₀ θ)
    (fun θ _ => by have := hfm₀ θ; infer_instance)
    hL₁m hL₁_dens hjoint₁ hden₁ hmle₁
  have hrev_raw := isEVariable_splitLRT (μ := μ₀) (Θ₀ := Θ₀)
    (P₀ := fun θ => μ₁.withDensity (L₁ θ)) (fun θ _ => hfin₁ θ)
    (fun θ _ => by have := hfm₁ θ; infer_instance)
    hL₀m hL₀_dens hjoint₀ hden₀ hmle₀
  have hrev : IsEVariable
      {P : Measure (Ω₀ × Ω₁) |
        ∃ θ ∈ Θ₀, P = (μ₀.withDensity (L₀ θ)).prod (μ₁.withDensity (L₁ θ))}
      (fun p => splitLRT L₀ θ₁' θ₀' (p.2, p.1)) := by
    refine ⟨fun _ _ =>
        ((hjoint₀.div (hden₀.comp measurable_snd)).comp measurable_swap).aemeasurable,
      fun P hP => ?_⟩
    obtain ⟨θ, hθ, rfl⟩ := hP
    have : IsFiniteMeasure (μ₀.withDensity (L₀ θ)) := hfm₀ θ
    have : IsFiniteMeasure (μ₁.withDensity (L₁ θ)) := hfm₁ θ
    have hm : Measurable (splitLRT L₀ θ₁' θ₀') := hjoint₀.div (hden₀.comp measurable_snd)
    have hsw : ∫⁻ p, splitLRT L₀ θ₁' θ₀' (Prod.swap p) ∂
        ((μ₀.withDensity (L₀ θ)).prod (μ₁.withDensity (L₁ θ))) =
        ∫⁻ q, splitLRT L₀ θ₁' θ₀' q ∂((μ₁.withDensity (L₁ θ)).prod (μ₀.withDensity (L₀ θ))) := by
      change ∫⁻ p, (splitLRT L₀ θ₁' θ₀' ∘ Prod.swap) p ∂
          ((μ₀.withDensity (L₀ θ)).prod (μ₁.withDensity (L₁ θ))) = _
      rw [← Measure.prod_swap, lintegral_map (hm.comp measurable_swap) measurable_swap]
      simp
    exact hsw.trans_le (hrev_raw.lintegral_le_one _ ⟨θ, hθ, rfl⟩)
  exact hfwd.avg hrev

end UniversalInference

/-! ### Non-vacuity and concrete witnesses -/

/-- Concrete Bernoulli split-LRT non-vacuity witness on `Bool × Bool` with composite null
`Θ₀ = {p ∈ [0, 1] | p ≤ 1 / 2}`. -/
private example :
    let L : ℝ → Bool → ℝ≥0∞ := fun p b =>
      if b then ENNReal.ofReal (max 0 (min 1 p)) else ENNReal.ofReal (1 - max 0 (min 1 p))
    let θ₁ : Bool → ℝ := fun b => if b then 1 else 0
    let θ₀ : Bool → ℝ := fun b => if b then 1 / 2 else 0
    IsEVariable
      {P : Measure (Bool × Bool) |
        ∃ p ∈ Set.Icc (0 : ℝ) (1 / 2),
          P = (Measure.count.withDensity (L p)).prod (Measure.count.withDensity (L p))}
      (splitLRT L θ₁ θ₀) := by
  intro L θ₁ θ₀
  have hdens (p : ℝ) : ∫⁻ b : Bool, L p b ∂Measure.count ≤ 1 := by
    rw [lintegral_count, tsum_fintype, Fintype.sum_bool]
    have h0 : 0 ≤ max (0 : ℝ) (min 1 p) := le_max_left _ _
    have h1 : max (0 : ℝ) (min 1 p) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [show L p true = ENNReal.ofReal (max 0 (min 1 p)) from rfl,
      show L p false = ENNReal.ofReal (1 - max 0 (min 1 p)) from rfl,
      ← ENNReal.ofReal_add h0 (by linarith)]
    simp
  refine isEVariable_splitLRT (μ := Measure.count) (Θ₀ := Icc (0 : ℝ) (1 / 2))
    (P₀ := fun p => Measure.count.withDensity (L p))
    (fun p _ => by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact hdens p)
    (fun p _ => by
      have : IsFiniteMeasure (Measure.count.withDensity (L p)) := ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact (hdens p).trans_lt ENNReal.one_lt_top⟩
      infer_instance)
    (fun _ => measurable_of_countable _) hdens (measurable_of_countable _)
    (measurable_of_countable _) fun p hp b => ?_
  have hcl : max (0 : ℝ) (min 1 p) = p := by
    rw [min_eq_right (hp.2.trans (by norm_num)), max_eq_right hp.1]
  cases b
  · simp only [L, θ₀, Bool.false_eq_true, ↓reduceIte, hcl, min_eq_right zero_le_one, max_self,
      sub_zero]
    exact ENNReal.ofReal_le_ofReal (by linarith [hp.1])
  · simp only [L, θ₀, ↓reduceIte, hcl, min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1),
      max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact ENNReal.ofReal_le_ofReal hp.2

end Cslib.Probability.AnytimeValid
