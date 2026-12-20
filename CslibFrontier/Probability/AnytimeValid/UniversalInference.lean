/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.AnytimeValid.EValue
public import CslibFrontier.Probability.PMF.Coin
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.ToMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numeraire / GRO e-variables and Universal Inference (Split-LRT)

Formalizes the two main optimality and composite-null construction pillars of e-value hypothesis
testing:

1. **Numeraire and log-optimal (GRO) e-variables** [LarssonRamdasRuf2025],
   [GrunwaldDeHeideKoolen2024]:
   - `IsNumeraireEVariable Q H₀ Estar` requires `Estar` to be a valid e-variable for `H₀`,
     `Q`-a.e. measurable, and satisfy `∫⁻ ω, E ω / Estar ω ∂Q ≤ 1` for every valid e-variable `E`.
     Because `ℝ≥0∞` division satisfies `⊤ / ⊤ = 0`, uniqueness and real-valued log-growth
     optimality require `Q`-a.e. finiteness of `Estar` (automatic under domination
     `∃ P ∈ H₀, Q ≪ P` via `IsNumeraireEVariable.ae_lt_top_of_ac`).
   - **Positivity & uniqueness** (`IsNumeraireEVariable.ae_pos`,
     `IsNumeraireEVariable.ae_eq_of_ae_lt_top`, `IsNumeraireEVariable.ae_eq`): every numeraire
     e-variable is `Q`-a.e. strictly positive and unique `Q`-a.e. whenever finite `Q`-a.e. (in
     particular whenever `∃ P ∈ H₀, Q ≪ P`).
   - **Kelly / log-growth optimality and exact GRO equivalence**
     (`IsNumeraireEVariable.integral_log_div_le_zero`, `IsNumeraireEVariable.integral_log_le`,
     `isNumeraireEVariable_of_log_optimal`): `Estar` satisfies `∫ log (E / Estar) ∂Q ≤ 0` and
     maximizes `∫ log E ∂Q` over positive valid e-variables, and conversely log-optimality over
     bounded convex perturbations implies the numeraire property via dominated convergence and
     monotone convergence.
   - **KL & Reverse Information Projection (RIPr) characterization:**
     - For a simple null `{P}` with `Q ≪ P`, `Q.rnDeriv P` is the unique numeraire e-variable
       with log-growth rate `KL(Q ‖ P)` (`isNumeraireEVariable_rnDeriv`,
       `integral_log_rnDeriv_eq_toReal_klDiv`).
     - For a convex family `H₀ : Set (PMF α)` (closed under `Cslib.Probability.PMF.coin` mixtures)
       on a finite type `α` and `P* ∈ H₀` with `Q.support ⊆ P*.support`, `pmfRatio Q P*` is the
       numeraire e-variable for `(Q.toMeasure, PMF.toMeasure '' H₀)` if and only if `P*` minimizes
       `klDiv Q.toMeasure ·` over `H₀` (`isNumeraireEVariable_pmfRatio_iff_isRIPr`).
2. **Universal Inference / Split-LRT** ([WassermanRamdasBalakrishnan2020], locator not verified):
   - Given split samples `(x₀, x₁) : Ω₀ × Ω₁`, an arbitrary estimator `θ₁ : Ω₀ → Θ` from `x₀`, and
     a null maximizer `θ₀ : Ω₁ → Θ` on `x₁` (`∀ θ ∈ Θ₀, L θ x₁ ≤ L (θ₀ x₁) x₁`), the split
     likelihood-ratio statistic `splitLRT L θ₁ θ₀ (x₀, x₁) = L (θ₁ x₀) x₁ / L (θ₀ x₁) x₁` is
     ALWAYS a valid e-variable for every `θ ∈ Θ₀` with ZERO regularity conditions on `Θ₀`
     (`isEVariable_splitLRT`).
   - The cross-fit averaged split-LRT `crossFitSplitLRT` averages the forward and swapped splits
     and is likewise unconditionally a valid e-variable (`isEVariable_crossFitSplitLRT`).

## Main definitions

* `Cslib.Probability.AnytimeValid.IsNumeraireEVariable`: numeraire e-variable for `(Q, H₀)`.
* `Cslib.Probability.AnytimeValid.pmfRatio`: pointwise likelihood ratio of discrete distributions.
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

## References

* [P. Grünwald, R. de Heide, and W. M. Koolen, *Safe testing*][GrunwaldDeHeideKoolen2024]
* [M. Larsson, A. Ramdas, and J. Ruf, *The numeraire e-variable and reverse information
  projection*][LarssonRamdasRuf2025]
* [L. Wasserman, A. Ramdas, and S. Balakrishnan, *Universal
  inference*][WassermanRamdasBalakrishnan2020]
-/

public section

namespace Cslib.Probability.AnytimeValid

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Numeraire and GRO (log-optimal) e-variables -/

section Numeraire

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A **numeraire e-variable** for alternative `Q` against null family `H₀`
([LarssonRamdasRuf2025], locator not verified): `Estar` is a valid e-variable for `H₀`, `Q`-a.e.
measurable, and satisfies `∫⁻ ω, E ω / Estar ω ∂Q ≤ 1` for every valid e-variable `E` for `H₀`.

Note: because `ℝ≥0∞` division uses the convention `⊤ / ⊤ = 0`, uniqueness
(`IsNumeraireEVariable.ae_eq_of_ae_lt_top`) and real-valued log-growth optimality
(`IsNumeraireEVariable.integral_log_div_le_zero`) require `Q`-a.e. finiteness of `Estar`, which
holds automatically under domination `∃ P ∈ H₀, Q ≪ P` (`IsNumeraireEVariable.ae_lt_top_of_ac`). -/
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

private theorem div_add_div_ge_two_and_eq {a b : ℝ≥0∞} (ha0 : 0 < a) (ha : a < ⊤)
    (hb0 : 0 < b) (hb : b < ⊤) :
    (2 : ℝ≥0∞) ≤ a / b + b / a ∧ (a / b + b / a = 2 → a = b) := by
  have har : 0 < a.toReal := ENNReal.toReal_pos ha0.ne' ha.ne
  have hbr : 0 < b.toReal := ENNReal.toReal_pos hb0.ne' hb.ne
  have hsum_eq : a.toReal / b.toReal + b.toReal / a.toReal - 2 =
      (a.toReal - b.toReal) ^ 2 / (a.toReal * b.toReal) := by
    field_simp [har.ne', hbr.ne']; ring
  have htoR : (a / b + b / a).toReal = a.toReal / b.toReal + b.toReal / a.toReal := by
    rw [ENNReal.toReal_add (ENNReal.div_ne_top ha.ne hb0.ne') (ENNReal.div_ne_top hb.ne ha0.ne'),
      ENNReal.toReal_div, ENNReal.toReal_div]
  have hne_top : a / b + b / a ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top ha.ne hb0.ne', ENNReal.div_ne_top hb.ne ha0.ne'⟩
  have h2le : (2 : ℝ) ≤ a.toReal / b.toReal + b.toReal / a.toReal := by
    linarith [div_nonneg (sq_nonneg (a.toReal - b.toReal)) (mul_pos har hbr).le]
  refine ⟨(ENNReal.toReal_le_toReal (by norm_num) hne_top).mp (by simpa [htoR] using h2le),
    fun heq => ?_⟩
  have h2 : a.toReal / b.toReal + b.toReal / a.toReal = 2 := by
    simpa [htoR] using congrArg ENNReal.toReal heq
  have hsq : (a.toReal - b.toReal) ^ 2 / (a.toReal * b.toReal) = 0 := by linarith
  have hzero := (div_eq_zero_iff.mp hsq).resolve_right (mul_pos har hbr).ne'
  exact (ENNReal.toReal_eq_toReal_iff' ha.ne hb.ne).mp (sub_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- **`Q`-a.e. uniqueness of finite numeraire e-variables** ([LarssonRamdasRuf2025], locator not
verified): if `E₁` and `E₂` are numeraire e-variables for `(Q, H₀)` under a probability measure `Q`
and `E₁ <ᵐ[Q] ⊤`, then `E₁ =ᵐ[Q] E₂`. -/
theorem IsNumeraireEVariable.ae_eq_of_ae_lt_top {Q : Measure Ω} [IsProbabilityMeasure Q]
    {H₀ : Set (Measure Ω)} (hH : ∀ P ∈ H₀, P univ ≤ 1) {E₁ E₂ : Ω → ℝ≥0∞}
    (h₁ : IsNumeraireEVariable Q H₀ E₁) (h₂ : IsNumeraireEVariable Q H₀ E₂)
    (hfin₁ : ∀ᵐ ω ∂Q, E₁ ω < ⊤) : E₁ =ᵐ[Q] E₂ := by
  have hpos₁ : ∀ᵐ ω ∂Q, 0 < E₁ ω := h₁.ae_pos hH
  have hpos₂ : ∀ᵐ ω ∂Q, 0 < E₂ ω := h₂.ae_pos hH
  have h12 : ∫⁻ ω, E₂ ω / E₁ ω ∂Q ≤ 1 := h₁.lintegral_div_le_one E₂ h₂.isEVariable
  have h21 : ∫⁻ ω, E₁ ω / E₂ ω ∂Q ≤ 1 := h₂.lintegral_div_le_one E₁ h₁.isEVariable
  have hfin₂ : ∀ᵐ ω ∂Q, E₂ ω < ⊤ := by
    have hdiv_fin := ae_lt_top' (h₂.aemeasurable_alt.fun_div h₁.aemeasurable_alt)
      (h12.trans_lt ENNReal.one_lt_top).ne
    filter_upwards [hdiv_fin, hfin₁] with ω hdiv h1
    by_contra h2
    rw [top_unique (not_lt.mp h2), ENNReal.top_div_of_ne_top h1.ne] at hdiv
    exact lt_irrefl ⊤ hdiv
  have hsum_le : ∫⁻ ω, (E₁ ω / E₂ ω + E₂ ω / E₁ ω) ∂Q ≤ 2 := by
    rw [lintegral_add_left' (h₁.aemeasurable_alt.fun_div h₂.aemeasurable_alt)]
    exact (add_le_add h21 h12).trans_eq (by norm_num)
  have hge2 : ∀ᵐ ω ∂Q, (2 : ℝ≥0∞) ≤ E₁ ω / E₂ ω + E₂ ω / E₁ ω := by
    filter_upwards [hpos₁, hfin₁, hpos₂, hfin₂] with ω hp1 hf1 hp2 hf2
    exact (div_add_div_ge_two_and_eq hp1 hf1 hp2 hf2).1
  have hdiff_zero : ∫⁻ ω, ((E₁ ω / E₂ ω + E₂ ω / E₁ ω) - 2) ∂Q = 0 := by
    have hadd : ∫⁻ ω, (2 + ((E₁ ω / E₂ ω + E₂ ω / E₁ ω) - 2)) ∂Q ≤ 2 :=
      (lintegral_congr_ae (hge2.mono fun ω hω => add_tsub_cancel_of_le hω)).trans_le hsum_le
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one] at hadd
    exact le_antisymm
      (ENNReal.le_of_add_le_add_left (by norm_num) (hadd.trans_eq (add_zero 2).symm)) zero_le
  have hdiff_ae := (lintegral_eq_zero_iff' (((h₁.aemeasurable_alt.fun_div
    h₂.aemeasurable_alt).fun_add (h₂.aemeasurable_alt.fun_div h₁.aemeasurable_alt)).fun_sub
    aemeasurable_const)).mp hdiff_zero
  filter_upwards [hpos₁, hfin₁, hpos₂, hfin₂, hge2, hdiff_ae] with ω hp1 hf1 hp2 hf2 hge hsub
  exact (div_add_div_ge_two_and_eq hp1 hf1 hp2 hf2).2
    (le_antisymm (tsub_eq_zero_iff_le.mp hsub) hge)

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
    {H₀ : Set (Measure Ω)} {Estar E : Ω → ℝ≥0∞}
    (hstar : IsNumeraireEVariable Q H₀ Estar) (hfin_star : ∀ᵐ ω ∂Q, Estar ω < ⊤)
    (hE : IsEVariable H₀ E) (hEm : AEMeasurable E Q) (hEpos : ∀ᵐ ω ∂Q, 0 < E ω)
    (hint_E : Integrable (fun ω => Real.log (E ω).toReal) Q)
    (hint_star : Integrable (fun ω => Real.log (Estar ω).toReal) Q) :
    ∫ ω, Real.log (E ω).toReal ∂Q ≤ ∫ ω, Real.log (Estar ω).toReal ∂Q := by
  have hdiv_le : ∫⁻ ω, E ω / Estar ω ∂Q ≤ 1 := hstar.lintegral_div_le_one E hE
  have hdiv_fin : ∀ᵐ ω ∂Q, E ω / Estar ω < ⊤ :=
    ae_lt_top' (hEm.fun_div hstar.aemeasurable_alt) (hdiv_le.trans_lt ENNReal.one_lt_top).ne
  have hpos_star : ∀ᵐ ω ∂Q, 0 < Estar ω := by
    filter_upwards [hEpos, hdiv_fin] with ω hEp hdf
    by_contra h0
    have heq : Estar ω = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [heq, ENNReal.div_zero hEp.ne'] at hdf
    exact lt_irrefl ⊤ hdf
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

private theorem abs_log_one_add_div_le {t r M : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2)
    (hr0 : 0 ≤ r) (hrM : r ≤ M) :
    |Real.log (1 + t * (r - 1)) / t| ≤ max 2 M := by
  have hlog_hi := Real.log_le_sub_one_of_pos (by nlinarith : 0 < 1 + t * (r - 1))
  have hhi : Real.log (1 + t * (r - 1)) / t ≤ max 2 M :=
    ((div_le_iff₀ ht0).mpr (by linarith : Real.log (1 + t * (r - 1)) ≤ (r - 1) * t)).trans
      (le_trans (by linarith) (le_max_right 2 M))
  have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - t))
  rw [Real.log_inv] at hlog_inv
  have hinv_le : (1 - t)⁻¹ - 1 ≤ 2 * t := by
    have : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [show 1 - t ≠ 0 by linarith]; ring
    rw [this, div_le_iff₀ (by linarith : 0 < 1 - t)]; nlinarith
  have hlog_ge : -(2 * t) ≤ Real.log (1 + t * (r - 1)) :=
    (by linarith : -(2 * t) ≤ Real.log (1 - t)).trans (Real.log_le_log (by linarith) (by nlinarith))
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left 2 M)).trans ((le_div_iff₀ ht0).mpr (by linarith)), hhi⟩

private theorem lintegral_div_le_one_of_bounded_log_optimal {Q : Measure Ω} [IsProbabilityMeasure Q]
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
  have ht_le (n : ℕ) : t n ≤ 1 / 2 :=
    (inv_le_comm₀ (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let r : Ω → ℝ := fun ω => (E ω / Estar ω).toReal
  have hr_m : AEMeasurable r Q := (hEm.fun_div hstar_m).ennreal_toReal
  have hdiv_le : ∀ᵐ ω ∂Q, E ω / Estar ω ≤ M := by
    filter_upwards [hpos_star, hfin_star] with ω hsp hsf
    exact (ENNReal.div_le_div_right (hbdd ω) _).trans_eq
      (ENNReal.mul_div_cancel_right hsp.ne' hsf.ne)
  have hEfin : ∀ᵐ ω ∂Q, E ω / Estar ω ≠ ⊤ :=
    hdiv_le.mono fun _ h => ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) h
  have hr_le : ∀ᵐ ω ∂Q, r ω ≤ M :=
    hdiv_le.mono fun _ h => (ENNReal.toReal_mono (ENNReal.natCast_ne_top M) h).trans_eq (by simp)
  let F : ℕ → Ω → ℝ := fun n ω => Real.log (1 + t n * (r ω - 1)) / t n
  have hF_m (n : ℕ) : AEStronglyMeasurable (F n) Q :=
    ((((hr_m.sub_const 1).const_mul (t n)).const_add 1).log.div_const _).aestronglyMeasurable
  have hF_bdd (n : ℕ) : ∀ᵐ ω ∂Q, ‖F n ω‖ ≤ max 2 (M : ℝ) :=
    hr_le.mono fun _ hM => Real.norm_eq_abs _ ▸
      abs_log_one_add_div_le (ht_pos n) (ht_le n) ENNReal.toReal_nonneg hM
  have hF_nonpos (n : ℕ) : ∫ ω, F n ω ∂Q ≤ 0 := by
    let Et : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (1 - t n) * Estar ω + ENNReal.ofReal (t n) * E ω
    have h1mt : 0 ≤ 1 - t n := by linarith [ht_le n]
    have hratio : ∀ᵐ ω ∂Q, (Et ω / Estar ω).toReal = 1 + t n * (r ω - 1) := by
      filter_upwards [hpos_star, hfin_star, hEfin] with ω hsp hsf hfin
      simp only [Et, r, ENNReal.add_div, ENNReal.mul_div_cancel_right hsp.ne' hsf.ne, mul_div_assoc,
        ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
        ENNReal.toReal_ofReal h1mt, ENNReal.toReal_mul, ENNReal.toReal_ofReal (ht_pos n).le]
      ring
    have hint_log : Integrable (fun ω => Real.log (1 + t n * (r ω - 1))) Q := by
      simpa [F, div_mul_cancel₀ _ (ht_pos n).ne'] using
        (Integrable.of_bound (hF_m n) (max 2 (M : ℝ)) (hF_bdd n)).mul_const (t n)
    have hEt : IsEVariable H₀ Et := hEstar.convex_combo hE
      ((ENNReal.ofReal_add h1mt (ht_pos n).le).symm.trans_le (by simp))
    have hle0 := hopt Et hEt ((hstar_m.const_mul _).fun_add (hEm.const_mul _))
      (hpos_star.mono fun ω hsp => lt_of_lt_of_le (ENNReal.mul_pos
        (ENNReal.ofReal_pos.mpr (by linarith [ht_le n])).ne' hsp.ne') le_self_add)
      (hint_log.congr (hratio.mono fun _ hω => (congrArg Real.log hω).symm))
    rw [integral_congr_ae (hratio.mono fun _ hω => congrArg Real.log hω)] at hle0
    simpa [F, integral_div] using div_nonpos_of_nonpos_of_nonneg hle0 (ht_pos n).le
  have ht0 : Tendsto t atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))
      (Eventually.of_forall fun n => mem_Ioi.mpr (ht_pos n))
  have hF_lim : ∀ᵐ ω ∂Q, Tendsto (fun n => F n ω) atTop (𝓝 (r ω - 1)) := ae_of_all _ fun ω => by
    have hd : HasDerivAt (fun x : ℝ => Real.log (1 + x * (r ω - 1))) (r ω - 1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (r ω - 1)).const_add 1).log (by norm_num)
    simpa [F, Function.comp_def, div_eq_inv_mul, smul_eq_mul] using
      hd.tendsto_slope_zero_right.comp ht0
  have hint_sub_le : ∫ ω, (r ω - 1) ∂Q ≤ 0 :=
    le_of_tendsto (tendsto_integral_of_dominated_convergence (fun _ => max 2 (M : ℝ))
      hF_m (integrable_const _) hF_bdd hF_lim) (Eventually.of_forall hF_nonpos)
  have hint_r : Integrable r Q := Integrable.of_bound hr_m.aestronglyMeasurable (M : ℝ)
    (hr_le.mono fun _ hM => (Real.norm_of_nonneg ENNReal.toReal_nonneg).trans_le hM)
  rw [integral_sub hint_r (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hint_sub_le
  rw [lintegral_congr_ae (hEfin.mono fun _ h => (ENNReal.ofReal_toReal h).symm),
    ← ofReal_integral_eq_lintegral_ofReal hint_r (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq ENNReal.ofReal_one

/-- **Converse: log-optimality (`GRO`) implies the numeraire property** ([LarssonRamdasRuf2025],
locator not verified): under domination `∃ P ∈ H₀, Q ≪ P`, if a `Q`-a.e. positive e-variable
`Estar` satisfies `∫ log (E' / Estar) ∂Q ≤ 0` for all `Q`-a.e. positive valid e-variables `E'` with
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
    have hEM_m (M : ℕ) : AEMeasurable (EM M) Q := hEm.min (hstar_m.const_mul _)
    have hsup : (fun ω => E ω / Estar ω) =ᵐ[Q] fun ω => ⨆ M : ℕ, EM M ω / Estar ω := by
      filter_upwards [hpos_star, hfin_star, hE.ae_lt_top_of_ac hP hQP] with ω hsp hsf hEf
      refine le_antisymm ?_ (iSup_le fun M => ENNReal.div_le_div_right (min_le_left _ _) _)
      obtain ⟨M, hM⟩ := exists_nat_ge ((E ω).toReal / (Estar ω).toReal)
      have hle : E ω ≤ (M : ℝ≥0∞) * Estar ω :=
        (ENNReal.toReal_le_toReal hEf.ne (ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) hsf.ne)).mp
          (by simpa [ENNReal.toReal_mul] using
            (div_le_iff₀ (ENNReal.toReal_pos hsp.ne' hsf.ne)).mp hM)
      exact le_iSup_of_le M (by simp [EM, min_eq_left hle])
    rw [lintegral_congr_ae hsup, lintegral_iSup' (fun M => (hEM_m M).fun_div hstar_m)
      (ae_of_all _ fun ω m n hmn => ENNReal.div_le_div_right
        (min_le_min_left _ (mul_le_mul_left (Nat.cast_le.mpr hmn) _)) _)]
    exact iSup_le fun M => lintegral_div_le_one_of_bounded_log_optimal hEstar hstar_m hpos_star
      hfin_star (hE.of_ae_le (fun R hR => (hE.aemeasurable R hR).min
        ((hEstar.aemeasurable R hR).const_mul _)) fun _ _ => ae_of_all _ fun _ => min_le_left _ _)
      (hEM_m M) (fun _ => min_le_right _ _) hopt

/-! ### Simple-null KL characterization -/

/-- **Simple null numeraire characterization:** for any sub-probability measure `Q` (`Q univ ≤ 1`)
and σ-finite measure `P` with `Q ≪ P`, `Q.rnDeriv P` is a numeraire e-variable for `(Q, {P})`. -/
theorem isNumeraireEVariable_rnDeriv {P Q : Measure Ω} (hQ : Q univ ≤ 1)
    [SigmaFinite P] (hQP : Q ≪ P) : IsNumeraireEVariable Q {P} (Q.rnDeriv P) where
  isEVariable := isEVariable_rnDeriv hQ
  aemeasurable_alt := (Q.measurable_rnDeriv P).aemeasurable
  lintegral_div_le_one E hE := by
    have : IsFiniteMeasure Q := ⟨hQ.trans_lt ENNReal.one_lt_top⟩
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

open scoped unitInterval

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Pointwise likelihood ratio `Q a / P a` of two PMFs on `α`. -/
@[expose]
noncomputable def pmfRatio {β : Type*} (Q P : PMF β) (a : β) : ℝ≥0∞ :=
  Q a / P a

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- Pointwise formula for `pmfRatio`. -/
@[simp, scoped grind =]
theorem pmfRatio_apply (Q P : PMF α) (a : α) : pmfRatio Q P a = Q a / P a :=
  rfl

private theorem coin_mix_apply {β : Type*} (t : I) (P₁ P₂ : PMF β) (a : β) :
    ((Cslib.Probability.PMF.coin t).bind fun b => if b then P₂ else P₁) a =
      ENNReal.ofReal (t : ℝ) * P₂ a + ENNReal.ofReal (1 - (t : ℝ)) * P₁ a := by
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, Cslib.Probability.PMF.coin_apply,
    Cslib.Probability.PMF.coin_apply]
  simp only [↓reduceIte, Bool.false_eq_true]

private theorem pmf_mul_pmfRatio_eq_ofReal {β : Type*} {Q Pstar P : PMF β}
    (hsupp : Q.support ⊆ Pstar.support) (a : β) :
    P a * pmfRatio Q Pstar a =
      ENNReal.ofReal ((P a).toReal * ((Q a).toReal / (Pstar a).toReal)) := by
  by_cases hqa : Q a = 0
  · simp [pmfRatio, hqa]
  · have hpsa : Pstar a ≠ 0 :=
      (PMF.mem_support_iff Pstar a).mp (hsupp ((PMF.mem_support_iff Q a).mpr hqa))
    rw [pmfRatio_apply, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (P.apply_ne_top a),
      ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hpsa (Pstar.apply_ne_top a)),
      ENNReal.ofReal_toReal (Q.apply_ne_top a), ENNReal.ofReal_toReal (Pstar.apply_ne_top a)]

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
`klDiv Q.toMeasure ·` over a convex set `H₀ : Set (PMF α)` (closed under
`Cslib.Probability.PMF.coin` mixtures) and `Q.support ⊆ P*.support`, then `pmfRatio Q P*` is a
valid e-variable for `PMF.toMeasure '' H₀`. -/
theorem isEVariable_pmfRatio_of_isRIPr [Finite α] {H₀ : Set (PMF α)}
    (hconv : ∀ P₁ ∈ H₀, ∀ P₂ ∈ H₀, ∀ t : I,
      (Cslib.Probability.PMF.coin t).bind (fun b => if b then P₂ else P₁) ∈ H₀)
    {Q Pstar : PMF α} (hPstar : Pstar ∈ H₀) (hsupp : Q.support ⊆ Pstar.support)
    (hmin : ∀ P ∈ H₀, klDiv Q.toMeasure Pstar.toMeasure ≤ klDiv Q.toMeasure P.toMeasure) :
    IsEVariable (PMF.toMeasure '' H₀) (pmfRatio Q Pstar) where
  aemeasurable _ _ := (measurable_of_countable _).aemeasurable
  lintegral_le_one R hR := by
    let _ := Fintype.ofFinite α
    obtain ⟨P, hP, rfl⟩ := hR
    rw [PMF.lintegral_toMeasure P (measurable_of_countable _), tsum_fintype]
    set g : ℝ → ℝ := fun t => ∑ a : α,
      (Q a).toReal * Real.log ((Q a).toReal / ((1 - t) * (Pstar a).toReal + t * (P a).toReal))
    have hg_ge : ∀ t ∈ Ioo (0 : ℝ) 1, g 0 ≤ g t := by
      intro t ⟨ht0, ht1⟩
      set tI : I := ⟨t, ht0.le, ht1.le⟩
      set M : PMF α := (Cslib.Probability.PMF.coin tI).bind fun b => if b then P else Pstar
      have hmix_supp : Q.support ⊆ M.support := by
        intro a ha
        rw [PMF.mem_support_iff, coin_mix_apply]
        have hpa : Pstar a ≠ 0 := (PMF.mem_support_iff Pstar a).mp (hsupp ha)
        exact ne_of_gt (lt_of_lt_of_le (ENNReal.mul_pos
          (ENNReal.ofReal_pos.mpr (by linarith)).ne' hpa) le_add_self)
      have hreal := ENNReal.toReal_mono
        (Cslib.Probability.PMF.klDiv_toMeasure_ne_top_iff.mpr hmix_supp)
        (hmin M (hconv Pstar hPstar P hP tI))
      rw [Cslib.Probability.PMF.toReal_klDiv_toMeasure hsupp,
        Cslib.Probability.PMF.toReal_klDiv_toMeasure hmix_supp] at hreal
      have hg0 : g 0 = ∑ a : α, (Q a).toReal * Real.log ((Q a).toReal / (Pstar a).toReal) := by
        simp [g]
      rw [hg0]
      refine hreal.trans_eq (Finset.sum_congr rfl fun a _ => ?_)
      have h1mt : 0 ≤ 1 - t := by linarith
      simp only [M, coin_mix_apply, tI, ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (P.apply_ne_top a))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Pstar.apply_ne_top a)),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal ht0.le, ENNReal.toReal_ofReal h1mt, add_comm]
    have hslope_nn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (g t - g 0) / t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact div_nonneg (sub_nonneg.mpr (hg_ge t ht)) ht.1.le
    have hslope_lim : Tendsto (fun t : ℝ => (g t - g 0) / t) (𝓝[>] 0)
        (𝓝 (1 - ∑ a : α, (P a).toReal * ((Q a).toReal / (Pstar a).toReal))) := by
      simpa [g, div_eq_inv_mul, smul_eq_mul] using
        (hasDerivAt_klDiv_pmfMix (P := P) hsupp).tendsto_slope_zero_right
    have hd_nn : 0 ≤ 1 - ∑ a : α, (P a).toReal * ((Q a).toReal / (Pstar a).toReal) :=
      ge_of_tendsto hslope_lim hslope_nn
    calc ∑ a : α, P a * pmfRatio Q Pstar a
        = ∑ a : α, ENNReal.ofReal ((P a).toReal * ((Q a).toReal / (Pstar a).toReal)) :=
          Finset.sum_congr rfl fun a _ => pmf_mul_pmfRatio_eq_ofReal hsupp a
      _ = ENNReal.ofReal (∑ a : α, (P a).toReal * ((Q a).toReal / (Pstar a).toReal)) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
      _ ≤ 1 := (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq ENNReal.ofReal_one

/-- **RIPr ↔ Numeraire characterization on a convex finite null family**
[GrunwaldDeHeideKoolen2024], [LarssonRamdasRuf2025]: for a convex null set `H₀ : Set (PMF α)` and
`P* ∈ H₀` with `Q.support ⊆ P*.support`, `pmfRatio Q P*` is the numeraire e-variable for
`(Q.toMeasure, PMF.toMeasure '' H₀)` if and only if `P*` minimizes `klDiv Q.toMeasure ·` over
`H₀`. -/
theorem isNumeraireEVariable_pmfRatio_iff_isRIPr [Finite α] {H₀ : Set (PMF α)}
    (hconv : ∀ P₁ ∈ H₀, ∀ P₂ ∈ H₀, ∀ t : I,
      (Cslib.Probability.PMF.coin t).bind (fun b => if b then P₂ else P₁) ∈ H₀)
    {Q Pstar : PMF α} (hPstar : Pstar ∈ H₀) (hsupp : Q.support ⊆ Pstar.support) :
    IsNumeraireEVariable Q.toMeasure (PMF.toMeasure '' H₀) (pmfRatio Q Pstar) ↔
      ∀ P ∈ H₀, klDiv Q.toMeasure Pstar.toMeasure ≤ klDiv Q.toMeasure P.toMeasure := by
  let _ := Fintype.ofFinite α
  constructor
  · intro hnum P hP
    have hle1 := hnum.isEVariable.lintegral_le_one P.toMeasure ⟨P, hP, rfl⟩
    rw [PMF.lintegral_toMeasure P (measurable_of_countable _), tsum_fintype] at hle1
    have h1 : ENNReal.ofReal (∑ a : α, (P a).toReal * ((Q a).toReal / (Pstar a).toReal)) ≤ 1 := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
      exact (Finset.sum_congr rfl fun a _ =>
        (pmf_mul_pmfRatio_eq_ofReal hsupp a).symm).trans_le hle1
    exact klDiv_le_of_sum_mul_ratio_le_one hsupp
      ((ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by simpa using h1))
  · intro hmin
    refine ⟨isEVariable_pmfRatio_of_isRIPr hconv hPstar hsupp hmin,
      (measurable_of_countable _).aemeasurable, fun E hE => ?_⟩
    rw [PMF.lintegral_toMeasure Q (measurable_of_countable _), tsum_fintype]
    have hle_star := hE.lintegral_le_one Pstar.toMeasure ⟨Pstar, hPstar, rfl⟩
    rw [PMF.lintegral_toMeasure Pstar (measurable_of_countable _), tsum_fintype] at hle_star
    refine (Finset.sum_le_sum fun a _ => ?_).trans hle_star
    by_cases hqa : Q a = 0
    · simp [hqa]
    · have hpsa : Pstar a ≠ 0 :=
        (PMF.mem_support_iff Pstar a).mp (hsupp ((PMF.mem_support_iff Q a).mpr hqa))
      have hrat_ne0 : pmfRatio Q Pstar a ≠ 0 :=
        (ENNReal.div_pos hqa (Pstar.apply_ne_top a)).ne'
      have hrat_ne_top : pmfRatio Q Pstar a ≠ ⊤ :=
        ENNReal.div_ne_top (Q.apply_ne_top a) hpsa
      have hQ_eq : Q a = Pstar a * pmfRatio Q Pstar a := by
        rw [pmfRatio_apply, mul_comm, ENNReal.div_mul_cancel hpsa (Pstar.apply_ne_top a)]
      conv_lhs => rw [hQ_eq, mul_assoc, mul_comm (pmfRatio Q Pstar a),
        ENNReal.div_mul_cancel hrat_ne0 hrat_ne_top]

end FiniteRIPr

/-! ### Universal Inference / Split-LRT -/

section UniversalInference

variable {Ω₀ Ω₁ Θ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]

/-- **Split likelihood-ratio statistic** ([WassermanRamdasBalakrishnan2020], locator not verified):
given likelihood densities `L : Θ → Ω₁ → ℝ≥0∞`, an arbitrary estimator `θ₁ : Ω₀ → Θ` computed from
the first split `x₀`, and a null maximizer `θ₀ : Ω₁ → Θ` computed from the second split `x₁`,
`splitLRT L θ₁ θ₀ (x₀, x₁) = L (θ₁ x₀) x₁ / L (θ₀ x₁) x₁`. -/
@[expose]
noncomputable def splitLRT (L : Θ → Ω₁ → ℝ≥0∞) (θ₁ : Ω₀ → Θ) (θ₀ : Ω₁ → Θ)
    (p : Ω₀ × Ω₁) : ℝ≥0∞ :=
  L (θ₁ p.1) p.2 / L (θ₀ p.2) p.2

/-- **Cross-fit averaged split-LRT** ([WassermanRamdasBalakrishnan2020], locator not verified):
average of the forward split-LRT on `(x₀, x₁)` and the swapped split-LRT on `(x₁, x₀)`. -/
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

/-- **Universal Inference / Split-LRT Validity** ([WassermanRamdasBalakrishnan2020], locator not
verified): with ZERO regularity conditions on the null set `Θ₀`, if `L θ` are sub-probability
densities with respect to a dominating measure `μ` on `Ω₁`, `θ₁ : Ω₀ → Θ` is any split-0 estimator,
and `θ₀ : Ω₁ → Θ` dominates `L θ` for every `θ ∈ Θ₀` (`∀ θ ∈ Θ₀, ∀ x₁, L θ x₁ ≤ L (θ₀ x₁) x₁`),
then `splitLRT L θ₁ θ₀` is a valid e-variable for every product null
`(P₀ θ).prod (μ.withDensity (L θ))` (`θ ∈ Θ₀`, `P₀ θ univ ≤ 1`). -/
theorem isEVariable_splitLRT {μ : Measure Ω₁}
    {Θ₀ : Set Θ} {P₀ : Θ → Measure Ω₀} (hP₀_fin : ∀ θ ∈ Θ₀, P₀ θ univ ≤ 1)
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
    have : IsFiniteMeasure (P₀ θ) := ⟨(hP₀_fin θ hθ).trans_lt ENNReal.one_lt_top⟩
    have : IsFiniteMeasure (μ.withDensity (L θ)) := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (hL_dens θ).trans_lt ENNReal.one_lt_top⟩
    have hm_stat : Measurable (splitLRT L θ₁ θ₀) := hjoint.div (hden.comp measurable_snd)
    rw [lintegral_prod _ hm_stat.aemeasurable]
    have hinner (x₀ : Ω₀) :
        ∫⁻ x₁, splitLRT L θ₁ θ₀ (x₀, x₁) ∂(μ.withDensity (L θ)) ≤ 1 :=
      (isEVariable_density_div_of_le (hLm θ) hden (hLm (θ₁ x₀)) (hmle θ hθ)
        (hL_dens (θ₁ x₀))).lintegral_le_one _ (mem_singleton _)
    calc ∫⁻ x₀, ∫⁻ x₁, splitLRT L θ₁ θ₀ (x₀, x₁) ∂(μ.withDensity (L θ)) ∂(P₀ θ)
        ≤ ∫⁻ _x₀, (1 : ℝ≥0∞) ∂(P₀ θ) := lintegral_mono hinner
      _ = P₀ θ univ := by simp
      _ ≤ 1 := hP₀_fin θ hθ

/-- **Cross-fit Split-LRT Validity** ([WassermanRamdasBalakrishnan2020], locator not verified):
averaging the forward and swapped split-LRT e-statistics produces a valid e-variable for every
product null `(μ₀.withDensity (L₀ θ)).prod (μ₁.withDensity (L₁ θ))` (`θ ∈ Θ₀`). -/
theorem isEVariable_crossFitSplitLRT {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁}
    {Θ₀ : Set Θ}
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
    hL₁m hL₁_dens hjoint₁ hden₁ hmle₁
  have hrev_raw := isEVariable_splitLRT (μ := μ₀) (Θ₀ := Θ₀)
    (P₀ := fun θ => μ₁.withDensity (L₁ θ)) (fun θ _ => hfin₁ θ)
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
