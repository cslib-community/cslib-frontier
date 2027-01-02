/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.Rademacher.Measurable
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Probability.Moments.Basic
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Probability.BennettStep
import CslibFrontier.Probability.DonskerVaradhan
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Tilted

/-!
# Bousquet-Talagrand empirical-process concentration on product spaces

Bousquet's Bennett/Bernstein inequalities for empirical-process suprema over `IsPointwiseSeparable`
classes on `Measure.pi`, and Bartlett-Bousquet-Mendelson (2005) Theorem 2.1 and Corollary 2.2
(`arXiv:math/0508275`, p. 8), via the entropy method [BoucheronLugosiMassart2013; Massart2000]:

* Entropy duality and tensorization: `ent`, `ent_eq_integral_mul_toReal_klDiv_tilted`, `ent_nonneg`,
  `ent_eq_sSup` [DonskerVaradhan1983], `ent_prod_le`, `ent_le_sum_integral_ent_update`.
* Modified log-Sobolev and Herbst MGF: `ent_exp_mul_le`, `bousquet_scalar_le`,
  `ent_exp_le_of_sandwiched`, `ent_exp_ciSup_sum_le`, `herbst_bousquet_mgf_le`,
  `mgf_ciSup_sum_sub_integral_le_of_finite`, `mgf_ciSup_sum_sub_integral_le`.
* Tails and BBM (2005): `le_klFun_one_add_sqrt_add`, `bousquet_bennett_tail`,
  `bousquet_bernstein_tail`, `bousquet_tail_exp_neg` [Bennett1962], `bbm_theorem_2_1_expect`,
  `bbm_theorem_2_1_rademacher`, `bbm_theorem_2_1_rademacher_emp_sub`,
  `bbm_theorem_2_1_symmetrized_expect`, `bbm_theorem_2_1_symmetrized_rademacher`,
  `bbm_corollary_2_2`.

## References

* [Boucheron, Lugosi, and Massart, *Concentration Inequalities*][BoucheronLugosiMassart2013]
  (Ch. 2, 4, 6, 12; locators unverified)
* O. Bousquet, *A Bennett concentration inequality and its application to suprema of empirical
  processes*, C. R. Math. Acad. Sci. Paris 334(6), 495-500, 2002
  (DOI `10.1016/S1631-073X(02)02292-6`; cross-verified via BBM 2005)
* P. L. Bartlett, O. Bousquet, and S. Mendelson, *Local Rademacher Complexities*, Ann. Statist.
  33(4), 1497-1537, 2005 (`arXiv:math/0508275`, Theorem 2.1 and Corollary 2.2, p. 8)
* [Donsker and Varadhan, *Asymptotic evaluation of certain Markov process expectations,
  IV*][DonskerVaradhan1983]
* [G. Bennett, *Probability inequalities for the sum of independent random variables*][Bennett1962]
* [P. Massart, *Some applications of concentration inequalities to statistics*][Massart2000]
-/

public section

namespace Cslib.Probability

open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open Cslib.MachineLearning (IsPointwiseSeparable isPointwiseSeparable_iff
  integral_ciSup_sub_expect_le_two_mul_measureRademacherComplexity measureRademacherComplexity
  measureRademacherComplexity_image_comp_le_of_map measureRademacherComplexity_neg)
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: Entropy functional and Donsker-Varadhan duality -/

section Entropy

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The **entropy functional** `∫ x, g x * log (g x) ∂μ - (∫ x, g x ∂μ) * log (∫ x, g x ∂μ)`
[BoucheronLugosiMassart2013, Chapter 4]. -/
noncomputable def ent (μ : Measure α) (g : α → ℝ) : ℝ :=
  ∫ x, g x * log (g x) ∂μ - (∫ x, g x ∂μ) * log (∫ x, g x ∂μ)

/-- Defining equation for `ent`. -/
theorem ent_def (μ : Measure α) (g : α → ℝ) :
    ent μ g = ∫ x, g x * log (g x) ∂μ - (∫ x, g x ∂μ) * log (∫ x, g x ∂μ) := by rw [ent]

/-- The entropy of the zero function is zero. -/
@[simp, scoped grind =]
theorem ent_zero (μ : Measure α) : ent μ (fun _ => 0) = 0 := by simp [ent_def]

/-- The entropy with respect to the zero measure is zero. -/
@[simp, scoped grind =]
theorem ent_zero_measure (g : α → ℝ) : ent (0 : Measure α) g = 0 := by simp [ent_def]

/-- The entropy of any constant function under a probability measure is zero. -/
@[simp]
theorem ent_const (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ) :
    ent μ (fun _ => c) = 0 := by simp [ent_def]

/-- The entropy of any function under a Dirac mass is zero. -/
@[simp, scoped grind =]
theorem ent_dirac [MeasurableSingletonClass α] (a : α) (g : α → ℝ) :
    ent (Measure.dirac a) g = 0 := by simp [ent_def]

private theorem integral_comp_mp {μ : Measure α} {ν : Measure β} {φ : α → β}
    (hφ : MeasurePreserving φ μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (φ x) ∂μ = ∫ y, g y ∂ν := by
  conv_rhs => rw [← hφ.map_eq]
  rw [integral_map hφ.measurable.aemeasurable (hφ.map_eq.symm ▸ hg)]

/-- Pushing a function back along a measure-preserving map preserves `ent`. -/
theorem ent_comp_measurePreserving {μ : Measure α} {ν : Measure β} {φ : α → β}
    (hφ : MeasurePreserving φ μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ent μ (g ∘ φ) = ent ν g := by
  have hglog : AEStronglyMeasurable (fun y => g y * log (g y)) ν :=
    hg.mul hg.aemeasurable.log.aestronglyMeasurable
  rw [ent_def, ent_def]
  change (∫ x, g (φ x) * log (g (φ x)) ∂μ) - (∫ x, g (φ x) ∂μ) * log (∫ x, g (φ x) ∂μ) = _
  rw [integral_comp_mp hφ hglog, integral_comp_mp hφ hg]

private theorem int_of_abs {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ} {M : ℝ}
    (hg : Measurable g) (hM : ∀ x, |g x| ≤ M) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable M (Eventually.of_forall fun x => hM x)

private theorem int_of_Icc {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ} {c C : ℝ}
    (hg : Measurable g) (h : ∀ x, g x ∈ Set.Icc c C) : Integrable g μ :=
  int_of_abs hg fun x => abs_le_max_abs_abs (h x).1 (h x).2

private theorem int_comp_of_abs {μ : Measure α} [IsFiniteMeasure μ] {X : α → ℝ} {M : ℝ}
    (hX : Measurable X) (hM : ∀ x, |X x| ≤ M) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun x => φ (X x)) μ :=
  let ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hφ.continuousOn
  Integrable.of_bound (hφ.measurable.comp hX).aestronglyMeasurable C <|
    Eventually.of_forall fun x => hC (X x) (abs_le.mp (hM x))

private theorem int_mul_exp {μ : Measure α} [IsFiniteMeasure μ] {W X : α → ℝ} {Mw Mx : ℝ}
    (hW : Measurable W) (hMw : ∀ x, |W x| ≤ Mw) (hX : Measurable X) (hMx : ∀ x, |X x| ≤ Mx)
    (t : ℝ) : Integrable (fun x => W x * exp (t * X x)) μ :=
  int_of_abs (hW.mul (measurable_const.mul hX).exp) (M := max Mw 0 * exp (|t| * max Mx 0))
    fun x => (abs_mul _ _).trans_le <| (abs_of_pos (exp_pos _)).symm ▸ mul_le_mul
      ((hMw x).trans (le_max_left _ _)) (exp_le_exp.mpr <| (le_abs_self _).trans <|
        (abs_mul t (X x)) ▸ mul_le_mul_of_nonneg_left ((hMx x).trans (le_max_left _ _))
          (abs_nonneg _)) (exp_pos _).le (le_max_right _ _)

private theorem int_exp {μ : Measure α} [IsFiniteMeasure μ] {X : α → ℝ} {M : ℝ}
    (hX : Measurable X) (hM : ∀ x, |X x| ≤ M) (t : ℝ) : Integrable (fun x => exp (t * X x)) μ :=
  int_comp_of_abs hX hM (continuous_exp.comp (continuous_const.mul continuous_id))

private theorem int_sq {μ : Measure α} [IsFiniteMeasure μ] {X : α → ℝ} {M : ℝ}
    (hX : Measurable X) (hM : ∀ x, |X x| ≤ M) : Integrable (fun x => X x ^ 2) μ :=
  int_comp_of_abs hX hM (continuous_id.pow 2)

omit [MeasurableSpace α] in
private theorem mem_Icc_log {g : α → ℝ} {c C : ℝ} (hc : 0 < c) (h : ∀ x, g x ∈ Set.Icc c C)
    (x : α) : log (g x) ∈ Set.Icc (log c) (log C) :=
  ⟨log_le_log hc (h x).1, log_le_log (hc.trans_le (h x).1) (h x).2⟩

private theorem int_mul_log {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ} {c C : ℝ}
    (hg : Measurable g) (hc : 0 < c) (hbd : ∀ x, g x ∈ Set.Icc c C) :
    Integrable (fun x => g x * log (g x)) μ :=
  int_of_abs (hg.mul hg.log) fun x => (abs_mul _ _).trans_le
    (mul_le_mul (abs_le_max_abs_abs (hbd x).1 (hbd x).2) (abs_le_max_abs_abs
      (mem_Icc_log hc hbd x).1 (mem_Icc_log hc hbd x).2) (abs_nonneg _)
      (le_trans (abs_nonneg _) (le_max_left _ _)))

omit [MeasurableSpace α] in
private theorem abs_sum_fin_le {m : ℕ} {a : Fin m → ℝ} {M : ℝ} (hM : ∀ i, |a i| ≤ M) :
    |∑ i : Fin m, a i| ≤ m * max M 0 :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ =>
    (hM i).trans (le_max_left _ _)).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [MeasurableSpace α] in
private theorem abs_ciSup_le_of_abs_le {ι : Type*} [Nonempty ι] {a : ι → ℝ} {M : ℝ}
    (hM : ∀ i, |a i| ≤ M) : |⨆ i, a i| ≤ M :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  abs_le.mpr ⟨(abs_le.mp (hM i₀)).1.trans
    (le_ciSup ⟨M, fun _ ⟨i, hi⟩ => hi ▸ (abs_le.mp (hM i)).2⟩ i₀),
    ciSup_le fun i => (abs_le.mp (hM i)).2⟩

private theorem integral_tilted_log_comp {μ : Measure α} {g u : α → ℝ} {c C : ℝ} (hc : 0 < c)
    (hbd : ∀ x, g x ∈ Set.Icc c C) :
    ∫ x, u x ∂(μ.tilted (log ∘ g)) = (∫ x, g x * u x ∂μ) / (∫ x, g x ∂μ) := by
  rw [integral_tilted]
  simp_rw [Function.comp_apply, exp_log (hc.trans_le (hbd _).1), smul_eq_mul, div_mul_eq_mul_div]
  exact integral_div _ _

section ProbEntropy

variable {μ : Measure α} [IsProbabilityMeasure μ]

private theorem integral_mem_Icc {g : α → ℝ} {c C : ℝ} (hg : Measurable g)
    (h : ∀ x, g x ∈ Set.Icc c C) : (∫ x, g x ∂μ) ∈ Set.Icc c C :=
  ⟨by simpa using integral_mono (integrable_const c) (int_of_Icc (μ := μ) hg h) fun x => (h x).1,
   by simpa using integral_mono (int_of_Icc (μ := μ) hg h) (integrable_const C) fun x => (h x).2⟩

variable {g : α → ℝ} {c C : ℝ} (hg : Measurable g) (hc : 0 < c) (hbd : ∀ x, g x ∈ Set.Icc c C)
include hg hc hbd

/-- **KL representation of `ent`**: `ent μ g = (∫ g ∂μ) * KL(μ.tilted (log ∘ g) ‖ μ)`. -/
theorem ent_eq_integral_mul_toReal_klDiv_tilted :
    ent μ g = (∫ x, g x ∂μ) * (klDiv (μ.tilted (log ∘ g)) μ).toReal := by
  have hexp_eq : (fun x => exp ((log ∘ g) x)) = g := funext fun x => exp_log (hc.trans_le (hbd x).1)
  have hexp_int : Integrable (fun x => exp ((log ∘ g) x)) μ := hexp_eq.symm ▸ int_of_Icc hg hbd
  have : IsProbabilityMeasure (μ.tilted (log ∘ g)) := isProbabilityMeasure_tilted hexp_int
  rw [toReal_klDiv_tilted_self hexp_int (int_of_Icc hg.log (mem_Icc_log hc hbd)),
    integral_tilted_log_comp hc hbd, hexp_eq, ent_def]
  simp only [Function.comp_apply]
  field_simp [(hc.trans_le (integral_mem_Icc hg hbd).1).ne']

/-- **Nonnegativity of `ent`** for bounded positive measurable functions on a probability space. -/
theorem ent_nonneg : 0 ≤ ent μ g :=
  (ent_eq_integral_mul_toReal_klDiv_tilted (μ := μ) hg hc hbd).symm ▸
    mul_nonneg (hc.trans_le (integral_mem_Icc (μ := μ) hg hbd).1).le ENNReal.toReal_nonneg

/-- **Variational lower bound for `ent`** via `Cslib.Probability.log_integral_exp_eq_sSup`
[DonskerVaradhan1983]. -/
theorem integral_mul_sub_log_integral_exp_le_ent {u : α → ℝ} {M : ℝ} (hu : Measurable u)
    (hu_bd : ∀ x, |u x| ≤ M) :
    (∫ x, g x * u x ∂μ) - (∫ x, g x ∂μ) * log (∫ x, exp (u x) ∂μ) ≤ ent μ g := by
  have hexp_g : Integrable (fun x => exp ((log ∘ g) x)) μ :=
    (funext fun x => exp_log (hc.trans_le (hbd x).1)).symm ▸ int_of_Icc hg hbd
  have hexp_u : Integrable (fun x => exp (u x)) μ := int_comp_of_abs hu hu_bd continuous_exp
  have hdv : (∫ x, g x * u x ∂μ) / (∫ x, g x ∂μ) - (klDiv (μ.tilted (log ∘ g)) μ).toReal ≤
      log (∫ x, exp (u x) ∂μ) := by
    rw [← integral_tilted_log_comp hc hbd, log_integral_exp_eq_sSup hexp_u]
    exact le_csSup ⟨log (∫ x, exp (u x) ∂μ), fun _ ⟨_, _, hklν, huν, h⟩ => h ▸ by
        linarith [integral_le_toReal_klDiv_add_log_integral_exp hklν huν hexp_u]⟩
      ⟨μ.tilted (log ∘ g), isProbabilityMeasure_tilted hexp_g,
        klDiv_tilted_self_ne_top hexp_g (int_of_Icc hg.log (mem_Icc_log hc hbd)),
        int_of_abs hu hu_bd, rfl⟩
  have hpos : 0 < ∫ x, g x ∂μ := hc.trans_le (integral_mem_Icc hg hbd).1
  rw [ent_eq_integral_mul_toReal_klDiv_tilted hg hc hbd]
  nlinarith [div_mul_cancel₀ (∫ x, g x * u x ∂μ) hpos.ne']

/-- **Donsker-Varadhan variational characterization of `ent`** [BoucheronLugosiMassart2013,
Theorem 4.13; DonskerVaradhan1983]. -/
theorem ent_eq_sSup :
    ent μ g = sSup {r : ℝ | ∃ u : α → ℝ, Measurable u ∧ (∃ M, ∀ x, |u x| ≤ M) ∧
      r = (∫ x, g x * u x ∂μ) - (∫ x, g x ∂μ) * log (∫ x, exp (u x) ∂μ)} := by
  set S := {r : ℝ | ∃ u : α → ℝ, Measurable u ∧ (∃ M, ∀ x, |u x| ≤ M) ∧
    r = (∫ x, g x * u x ∂μ) - (∫ x, g x ∂μ) * log (∫ x, exp (u x) ∂μ)}
  have hmem : ent μ g ∈ S := ⟨log ∘ g, hg.log, ⟨max |log c| |log C|, fun x =>
    abs_le_max_abs_abs (mem_Icc_log hc hbd x).1 (mem_Icc_log hc hbd x).2⟩, by
    simp_rw [Function.comp_apply, exp_log (hc.trans_le (hbd _).1)]
    rfl⟩
  have hub : ∀ r ∈ S, r ≤ ent μ g := fun _ ⟨_, hu, ⟨_, hM⟩, h⟩ =>
    h ▸ integral_mul_sub_log_integral_exp_le_ent hg hc hbd hu hM
  exact le_antisymm (le_csSup ⟨ent μ g, hub⟩ hmem) (csSup_le ⟨ent μ g, hmem⟩ hub)

end ProbEntropy

/-! ### Section 2: Entropy tensorization on `Measure.pi` -/

private theorem measurable_ent_prod_right {ν : Measure β} [IsProbabilityMeasure ν]
    {g : α × β → ℝ} (hg : Measurable g) : Measurable fun a => ent ν (fun b => g (a, b)) :=
  (hg.mul hg.log).stronglyMeasurable.integral_prod_right'.measurable.sub
    (hg.stronglyMeasurable.integral_prod_right'.measurable.mul
      hg.stronglyMeasurable.integral_prod_right'.measurable.log)

private theorem integrable_ent_prod_right {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {g : α × β → ℝ} {c C : ℝ} (hg : Measurable g) (hc : 0 < c)
    (hbd : ∀ p, g p ∈ Set.Icc c C) : Integrable (fun a => ent ν (fun b => g (a, b))) μ :=
  (int_mul_log (μ := μ.prod ν) hg hc hbd).integral_prod_left.sub <|
    int_mul_log hg.stronglyMeasurable.integral_prod_right'.measurable hc fun a =>
      integral_mem_Icc (hg.comp (measurable_const.prodMk measurable_id)) fun b => hbd (a, b)

/-- **Two-factor entropy tensorization** [BoucheronLugosiMassart2013, Chapter 4]. -/
theorem ent_prod_le {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {g : α × β → ℝ} {c C : ℝ} (hg : Measurable g) (hc : 0 < c)
    (hbd : ∀ p, g p ∈ Set.Icc c C) :
    ent (μ.prod ν) g ≤
      (∫ a, ent ν (fun b => g (a, b)) ∂μ) + ∫ b, ent μ (fun a => g (a, b)) ∂ν := by
  set g₁ : α → ℝ := fun a => ∫ b, g (a, b) ∂ν
  have hg₁_m : Measurable g₁ := hg.stronglyMeasurable.integral_prod_right'.measurable
  have hg₁_bd (a : α) : g₁ a ∈ Set.Icc c C :=
    integral_mem_Icc (hg.comp (measurable_const.prodMk measurable_id)) fun b => hbd (a, b)
  rw [show ent (μ.prod ν) g = (∫ a, ent ν (fun b => g (a, b)) ∂μ) + ent μ g₁ from by
    have hglog := int_mul_log (μ := μ.prod ν) hg hc hbd
    rw [ent_def, ent_def, integral_prod _ hglog, integral_prod _ (int_of_Icc hg hbd)]
    change _ = (∫ a, (∫ b, g (a, b) * log (g (a, b)) ∂ν) - g₁ a * log (g₁ a) ∂μ) + _
    rw [integral_sub hglog.integral_prod_left (int_mul_log (μ := μ) hg₁_m hc hg₁_bd)]
    ring]
  gcongr
  set Z := ∫ a, g₁ a ∂μ
  have hZ : 0 < Z := hc.trans_le (integral_mem_Icc hg₁_m hg₁_bd).1
  set u := fun a => log (g₁ a) - log Z
  have hu_bd (a : α) : |u a| ≤ max |log c| |log C| + |log Z| := (abs_sub _ _).trans <| add_le_add
    (abs_le_max_abs_abs (mem_Icc_log hc hg₁_bd a).1 (mem_Icc_log hc hg₁_bd a).2) le_rfl
  have hexp_u : ∫ a, exp (u a) ∂μ = 1 := (integral_congr_ae <| Eventually.of_forall fun a => by
    simp only [u, exp_sub, exp_log (hc.trans_le (hg₁_bd a).1), exp_log hZ]).trans <|
      (integral_div Z g₁).trans (div_self hZ.ne')
  have hprod : Integrable (fun p : α × β => g p * u p.1) (μ.prod ν) :=
    int_of_abs (hg.mul ((hg₁_m.log.sub measurable_const).comp measurable_fst)) fun p =>
      (abs_mul _ _).trans_le <| mul_le_mul (abs_le_max_abs_abs (hbd p).1 (hbd p).2) (hu_bd p.1)
        (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
  rw [show ent μ g₁ = ∫ b, ∫ a, g (a, b) * u a ∂μ ∂ν from by
    rw [ent_def, show ∫ a, g₁ a * log (g₁ a) ∂μ - Z * log Z = ∫ a, g₁ a * u a ∂μ from by
      simp_rw [u, mul_sub]
      rw [integral_sub (int_mul_log hg₁_m hc hg₁_bd) ((int_of_Icc hg₁_m hg₁_bd).mul_const _),
        integral_mul_const]]
    exact (integral_congr_ae (Eventually.of_forall fun a => (integral_mul_const _ _).symm)).trans
      (integral_integral_swap hprod)]
  refine integral_mono hprod.integral_prod_right
    (integrable_ent_prod_right (g := fun p : β × α => g p.swap) (hg.comp measurable_swap) hc
      fun _ => hbd _) fun b => ?_
  simpa only [hexp_u, log_one, mul_zero, sub_zero] using
    integral_mul_sub_log_integral_exp_le_ent (μ := μ) (g := fun a => g (a, b))
      (hg.comp (measurable_id.prodMk measurable_const)) hc (fun a => hbd (a, b))
      (u := u) (hg₁_m.log.sub measurable_const) hu_bd

private theorem piFinSuccAbove_symm_update_succ {m : ℕ} {α : Fin (m + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (p : α 0 × (∀ k : Fin m, α (Fin.succAbove 0 k))) (j : Fin m)
    (z : α (Fin.succAbove 0 j)) :
    Function.update ((MeasurableEquiv.piFinSuccAbove α 0).symm p) (Fin.succAbove 0 j) z =
      (MeasurableEquiv.piFinSuccAbove α 0).symm (p.1, Function.update p.2 j z) := by
  change Function.update (Fin.insertNth 0 p.1 p.2) (Fin.succAbove 0 j) z =
    Fin.insertNth 0 p.1 (Function.update p.2 j z)
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [Function.update_of_ne (Fin.succAbove_ne 0 j).symm, Fin.insertNth_apply_same,
      Fin.insertNth_apply_same]
  · rw [← Fin.succAbove_zero]
    rcases eq_or_ne k j with rfl | hkj
    · rw [Function.update_self, Fin.insertNth_apply_succAbove, Function.update_self]
    · rw [Function.update_of_ne (Fin.succAbove_right_injective.ne hkj),
        Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, Function.update_of_ne hkj]

private theorem ent_le_sum_integral_ent_update_fin : ∀ {m : ℕ} {α : Fin m → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {g : (∀ i, α i) → ℝ} {c C : ℝ}, Measurable g → 0 < c → (∀ x, g x ∈ Set.Icc c C) →
    ent (Measure.pi μ) g ≤
      ∑ i : Fin m, ∫ x, ent (μ i) (fun z => g (Function.update x i z)) ∂Measure.pi μ
  | 0, _, _, _, _, g, _, _, _, _, _ => by
    rw [show g = fun _ => g (fun i => i.elim0) from
      funext fun _ => congrArg g (Subsingleton.elim _ _), ent_const]
    simp
  | m + 1, α, _, μ, _, g, c, C, hg, hc, hbd => by
    let μm := Measure.pi μ
    let νtail := Measure.pi fun j : Fin m => μ (Fin.succAbove 0 j)
    have he := measurePreserving_piFinSuccAbove μ 0
    let g' := g ∘ (MeasurableEquiv.piFinSuccAbove α 0).symm
    have hg' : Measurable g' := hg.comp (MeasurableEquiv.piFinSuccAbove α 0).symm.measurable
    let Eu (i : Fin (m + 1)) (x : ∀ k, α k) := ent (μ i) (fun z => g (Function.update x i z))
    have hEu_m (i) : Measurable (Eu i) := measurable_ent_prod_right (hg.comp measurable_update')
    have hhead : (∫ y, ent (μ 0) (fun a => g' (a, y)) ∂νtail) = ∫ x, Eu 0 x ∂μm := by
      have hupd0 (p : α 0 × (∀ j : Fin m, α (Fin.succAbove 0 j))) (z : α 0) :
          Function.update ((MeasurableEquiv.piFinSuccAbove α 0).symm p) 0 z =
            (MeasurableEquiv.piFinSuccAbove α 0).symm (z, p.2) := by
        change Function.update (Fin.insertNth 0 p.1 p.2) 0 z = Fin.insertNth 0 z p.2
        ext i
        refine Fin.cases (by rw [Function.update_self, Fin.insertNth_apply_same]) (fun j => ?_) i
        rw [← Fin.succAbove_zero, Function.update_of_ne (Fin.succAbove_ne 0 j),
          Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      rw [← integral_comp_mp he.symm (hEu_m 0).aestronglyMeasurable]
      simp_rw [Eu, hupd0]
      change _ = ∫ x, ent (μ 0) (fun z => g' (z, x.2)) ∂(μ 0).prod νtail
      rw [integral_prod (fun p => ent (μ 0) (fun z => g' (z, p.2)))
        ((integrable_ent_prod_right (g := fun p : _ × α 0 => g' p.swap)
          (hg'.comp measurable_swap) hc fun _ => hbd _).comp_snd (μ := μ 0))]
      simp only [integral_const, probReal_univ, one_smul]
    have hint_p (j : Fin m) : Integrable (fun p : α 0 × _ =>
        ent (μ (Fin.succAbove 0 j)) (fun z => g' (p.1, Function.update p.2 j z)))
        ((μ 0).prod νtail) :=
      (he.symm.integrable_comp_of_integrable <| integrable_ent_prod_right (μ := μm)
        (ν := μ (Fin.succAbove 0 j)) (g := fun p : (∀ i, α i) × α (Fin.succAbove 0 j) =>
          g (Function.update p.1 (Fin.succAbove 0 j) p.2))
        (hg.comp measurable_update') hc fun _ => hbd _).congr <| Eventually.of_forall fun p => by
          simp only [Function.comp_apply, g', piFinSuccAbove_symm_update_succ]
    have htail : (∫ a, ent νtail (fun y => g' (a, y)) ∂μ 0) ≤
        ∑ j : Fin m, ∫ x, Eu (Fin.succAbove 0 j) x ∂μm :=
      (integral_mono (integrable_ent_prod_right hg' hc fun _ => hbd _)
        (integrable_finsetSum _ fun j _ => (hint_p j).integral_prod_left) fun a =>
          ent_le_sum_integral_ent_update_fin (hg'.comp (measurable_const.prodMk measurable_id)) hc
            fun _ => hbd _).trans_eq <| (integral_finsetSum _ fun j _ =>
        (hint_p j).integral_prod_left).trans <| Finset.sum_congr rfl fun j _ =>
          (integral_prod _ (hint_p j)).symm.trans <| (integral_congr_ae <| Eventually.of_forall
            fun p => by simp only [Eu, g', Function.comp_apply, piFinSuccAbove_symm_update_succ])
            |>.trans (integral_comp_mp he.symm (hEu_m (Fin.succAbove 0 j)).aestronglyMeasurable)
    rw [(ent_comp_measurePreserving he.symm hg.aestronglyMeasurable).symm, Fin.sum_univ_succ]
    simp_rw [← Fin.succAbove_zero]
    change ent ((μ 0).prod νtail) g' ≤ (∫ x, Eu 0 x ∂μm) + ∑ j, ∫ x, Eu (Fin.succAbove 0 j) x ∂μm
    linarith [ent_prod_le (μ := μ 0) (ν := νtail) hg' hc fun _ => hbd _, hhead, htail]

/-- **Entropy tensorization on `Measure.pi`** [BoucheronLugosiMassart2013, Theorem 4.10]. -/
theorem ent_le_sum_integral_ent_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] {g : (∀ i, α i) → ℝ} {c C : ℝ}
    (hg : Measurable g) (hc : 0 < c) (hbd : ∀ x, g x ∈ Set.Icc c C) :
    ent (Measure.pi μ) g ≤
      ∑ i : ι, ∫ x, ent (μ i) (fun z => g (Function.update x i z)) ∂Measure.pi μ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let φ := MeasurableEquiv.piCongrLeft α e
  have he := measurePreserving_piCongrLeft μ e
  rw [(ent_comp_measurePreserving he hg.aestronglyMeasurable).symm]
  refine (ent_le_sum_integral_ent_update_fin (μ := fun k => μ (e k)) (g := g ∘ φ)
    (hg.comp φ.measurable) hc fun _ => hbd _).trans_eq ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hupd (x : ∀ j, α (e j)) (z : α (e k)) : φ (Function.update x k z) =
      Function.update (φ x) (e k) z := by
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    rcases eq_or_ne j k with rfl | hjk
    · simp [φ, MeasurableEquiv.coe_piCongrLeft]
    · simp [φ, MeasurableEquiv.coe_piCongrLeft, hjk, e.injective.ne hjk]
  simpa only [Function.comp_def, hupd] using integral_comp_mp he
    (measurable_ent_prod_right (ν := μ (e k)) (hg.comp measurable_update')).aestronglyMeasurable

end Entropy

/-! ### Section 3: Modified log-Sobolev inequality for empirical-process suprema -/

private theorem anti_of_hd {s : Set ℝ} (hs : Convex ℝ s) {f f' : ℝ → ℝ}
    (hd : ∀ t ∈ s, HasDerivAt f (f' t) t) (hnp : ∀ t ∈ interior s, f' t ≤ 0) : AntitoneOn f s :=
  antitoneOn_of_deriv_nonpos hs (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht => (hd t (interior_subset ht)).deriv.symm ▸ hnp t ht

private theorem le_of_hd_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hnp : ∀ t ∈ Ioo a b, f' t ≤ 0) : f b ≤ f a :=
  anti_of_hd (convex_Icc a b) hd (fun t ht => hnp t (interior_Icc (a := a) (b := b) ▸ ht))
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private theorem le_of_hd_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hnn : ∀ t ∈ Ioo a b, 0 ≤ f' t) : f a ≤ f b :=
  neg_le_neg_iff.mp <| le_of_hd_nonpos (f := fun x => -f x) hab (fun t ht => (hd t ht).neg)
    fun t ht => neg_nonpos.mpr (hnn t ht)

/-- **One-coordinate exponential-entropy inequality** [BoucheronLugosiMassart2013, Section 6.3]. -/
theorem ent_exp_mul_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {X : α → ℝ} {M : ℝ} (hX : Measurable X) (hM : ∀ x, |X x| ≤ M) (lam u : ℝ) :
    ent ν (fun x => exp (lam * X x)) ≤
      exp (lam * u) * ∫ x, (1 + (lam * (X x - u) - 1) * exp (lam * (X x - u))) ∂ν := by
  have hexp := int_exp (μ := ν) hX hM lam
  have hXexp : Integrable (fun x => lam * X x * exp (lam * X x)) ν :=
    int_comp_of_abs hX hM ((continuous_const.mul continuous_id).mul
      (continuous_exp.comp (continuous_const.mul continuous_id)))
  have hsub : Integrable (fun x => lam * X x * exp (lam * X x) -
      (lam * u + 1) * exp (lam * X x)) ν := hXexp.sub (hexp.const_mul _)
  have hA : 0 < ∫ x, exp (lam * X x) ∂ν := integral_exp_pos hexp
  rw [← integral_const_mul]
  simp_rw [show ∀ x, exp (lam * u) * (1 + (lam * (X x - u) - 1) * exp (lam * (X x - u))) =
      exp (lam * u) + (lam * X x * exp (lam * X x) - (lam * u + 1) * exp (lam * X x)) from
    fun x => by
      have hm : exp (lam * u) * exp (lam * (X x - u)) = exp (lam * X x) := by
        rw [← exp_add, ← mul_add, add_sub_cancel]
      linear_combination (lam * (X x - u) - 1) * hm]
  rw [integral_add (integrable_const _) hsub, integral_sub hXexp (hexp.const_mul _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, ent_def]
  simp_rw [log_exp, mul_comm (exp (lam * _)) (lam * _)]
  have hlog := log_le_sub_one_of_pos (div_pos (exp_pos (lam * u)) hA)
  rw [log_div (exp_pos _).ne' hA.ne', log_exp] at hlog
  nlinarith [div_mul_cancel₀ (exp (lam * u)) hA.ne']

private theorem bousquet_B_props {lam : ℝ} (hlam : 0 < lam) :
    let B : ℝ := ((lam - 1) * exp lam + 1) / (2 * exp lam - 1)
    0 < B ∧ 0 ≤ 2 * B + 4 * lam * B - lam ^ 2 := by
  intro B
  have hden : 0 < 2 * exp lam - 1 := by linarith [add_one_le_exp lam]
  have hd_qe (a b c d e f t : ℝ) :
      HasDerivAt (fun x => (a * x ^ 2 + b * x + c) * exp x + (d * x ^ 2 + e * x + f))
        ((a * t ^ 2 + (2 * a + b) * t + (b + c)) * exp t + (2 * d * t + e)) t :=
    (((((hasDerivAt_pow 2 t).const_mul a).add ((hasDerivAt_id' t).const_mul b)).add_const c
      |>.mul (hasDerivAt_exp t)).add ((((hasDerivAt_pow 2 t).const_mul d).add
        ((hasDerivAt_id' t).const_mul e)).add_const f)).congr_deriv (by
          dsimp only [Pi.add_apply]
          ring)
  have h2 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (2 * x ^ 2 + 6 * x + -2) * exp x + (0 * x ^ 2 + 0 * x + 2) :=
    by simpa using le_of_hd_nonneg hx (fun t _ => hd_qe 2 6 (-2) 0 0 2 t) fun t ht =>
      by linarith [mul_nonneg (by nlinarith [ht.1] : 0 ≤ 2 * t ^ 2 + 10 * t + 4) (exp_pos t).le]
  have h1 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (2 * x ^ 2 + 2 * x + -4) * exp x + (0 * x ^ 2 + 2 * x + 4) :=
    by simpa using le_of_hd_nonneg hx (fun t _ => hd_qe 2 2 (-4) 0 2 4 t) fun t ht =>
      by linarith [h2 ht.1.le]
  have hpoly : 0 ≤ (2 * lam ^ 2 - 2 * lam - 2) * exp lam + (lam ^ 2 + 4 * lam + 2) := by
    linarith [show 0 ≤ (2 * lam ^ 2 + -2 * lam + -2) * exp lam + (1 * lam ^ 2 + 4 * lam + 2) by
      simpa using le_of_hd_nonneg hlam.le (fun t _ => hd_qe 2 (-2) (-2) 1 4 2 t) fun t ht =>
        by linarith [h1 ht.1.le]]
  refine ⟨div_pos ?_ hden, (show 2 * B + 4 * lam * B - lam ^ 2 =
      ((2 * lam ^ 2 - 2 * lam - 2) * exp lam + (lam ^ 2 + 4 * lam + 2)) / (2 * exp lam - 1) from by
    dsimp only [B]
    field_simp [hden.ne']
    ring) ▸ div_nonneg hpoly hden.le⟩
  linarith [(mul_lt_mul_of_pos_right (show 1 - lam < exp (-lam) by
    linarith [add_one_lt_exp (neg_ne_zero.mpr hlam.ne')]) (exp_pos _)).trans_eq
    (by rw [← exp_add, neg_add_cancel, exp_zero])]

/-- **Sharp Bousquet scalar comparison inequality**: for `lam ≥ 0` and `a ≤ y ≤ c ≤ 1`,
`1 + (lam * y - 1) * exp (lam * y) ≤ B(lam) * (2 * c * exp (lam * y) - 2 * a + a ^ 2)`. -/
theorem bousquet_scalar_le {lam a y c : ℝ} (hlam : 0 ≤ lam) (hay : a ≤ y) (hyc : y ≤ c)
    (hc1 : c ≤ 1) :
    1 + (lam * y - 1) * exp (lam * y) ≤
      (((lam - 1) * exp lam + 1) / (2 * exp lam - 1)) *
        (2 * c * exp (lam * y) - 2 * a + a ^ 2) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp
  set B : ℝ := ((lam - 1) * exp lam + 1) / (2 * exp lam - 1)
  obtain ⟨hB_pos, hQ0⟩ := bousquet_B_props hlam_pos
  let H t := (2 * B - lam) * t + 1 + (B * t ^ 2 - 2 * B * t - 1) * exp (-lam * t)
  let H' t := (2 * B - lam) +
    (-lam * B * t ^ 2 + 2 * B * (1 + lam) * t + (lam - 2 * B)) * exp (-lam * t)
  let Q t := lam ^ 2 * B * t ^ 2 - 2 * lam * B * (2 + lam) * t + (2 * B + 4 * lam * B - lam ^ 2)
  have hexp (t : ℝ) : HasDerivAt (fun s => exp (-lam * s)) (-lam * exp (-lam * t)) t :=
    ((hasDerivAt_exp (-lam * t)).comp t ((hasDerivAt_id' t).const_mul (-lam))).congr_deriv (by ring)
  have hdH (t : ℝ) : HasDerivAt H (H' t) t :=
    ((((hasDerivAt_id' t).const_mul (2 * B - lam)).add_const 1).add (((((hasDerivAt_pow 2 t)
      |>.const_mul B).sub ((hasDerivAt_id' t).const_mul (2 * B))).sub_const 1).mul (hexp t)))
      |>.congr_deriv (by
        dsimp only [H', Pi.add_apply, Pi.sub_apply]
        ring)
  have hdH' (t : ℝ) : HasDerivAt H' (Q t * exp (-lam * t)) t :=
    ((((((hasDerivAt_pow 2 t).const_mul (-lam * B)).add ((hasDerivAt_id' t).const_mul
      (2 * B * (1 + lam)))).add_const (lam - 2 * B)).mul (hexp t)).const_add _).congr_deriv (by
        dsimp only [Q, Pi.add_apply, Pi.sub_apply]
        ring)
  have hQ_anti {t s : ℝ} (hts : t ≤ s) (hs1 : s ≤ 1) : Q s ≤ Q t := by
    dsimp only [Q]
    nlinarith [mul_nonneg (show 0 ≤ lam * B * (s - t) by positivity)
      (show 0 ≤ 4 + lam * (2 - t - s) by nlinarith)]
  have hH_nn : 0 ≤ H y := by
    rcases le_or_gt y 0 with hy0 | hy0
    · simpa [H] using le_of_hd_nonpos hy0 (fun s _ => hdH s) fun s hs =>
        (le_of_hd_nonneg hs.2.le (fun u _ => hdH' u) fun u hu => mul_nonneg (by
          linarith [hQ_anti hu.2.le zero_le_one, show Q 0 = 2 * B + 4 * lam * B - lam ^ 2 by
            simp [Q]]) (exp_pos _).le).trans_eq (by simp [H'])
    · have hH1 : H 1 = 0 := mul_right_cancel₀ (exp_pos lam).ne' <| by
        have hm := div_mul_cancel₀ ((lam - 1) * exp lam + 1)
          (show 2 * exp lam - 1 ≠ 0 by linarith [add_one_le_exp lam])
        have hx : exp (-lam * 1) * exp lam = 1 := (exp_add _ _).symm.trans (by simp)
        dsimp only [H]
        linear_combination (-B - 1) * hx + hm
      by_contra hlt
      obtain ⟨r, hr_m, hr_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
        (fun t _ => (hdH t).continuousAt.continuousWithinAt)
      have hHr : H r < 0 := (hr_min ⟨hy0.le, hyc.trans hc1⟩).trans_lt (not_le.mp hlt)
      have hr0 : 0 < r := hr_m.1.lt_of_ne' fun h => by linarith [h ▸ hHr, show H 0 = 0 by simp [H]]
      have hr1 : r < 1 := hr_m.2.lt_of_ne fun h => by linarith [h ▸ hHr, hH1]
      have hH'r := (hdH r).deriv ▸ (hr_min.isLocalMin (Icc_mem_nhds hr0 hr1)).deriv_eq_zero
      rcases lt_or_ge (Q r) 0 with hQr | hQr
      · linarith [le_of_hd_nonpos hr1.le (fun s _ => hdH s) fun s hs =>
          (le_of_hd_nonpos hs.1.le (fun u _ => hdH' u) fun u hu => mul_nonpos_of_nonpos_of_nonneg
            ((hQ_anti hu.1.le (hu.2.le.trans hs.2.le)).trans hQr.le) (exp_pos _).le).trans_eq hH'r]
      · linarith [show H 0 = 0 by simp [H], le_of_hd_nonneg hr0.le (fun s _ => hdH s) fun s hs =>
          (show (0 : ℝ) = H' 0 by simp [H']).trans_le (le_of_hd_nonneg hs.1.le (fun u _ => hdH' u)
            fun u hu => mul_nonneg (hQr.trans (hQ_anti (hu.2.le.trans hs.2.le) hr1.le))
              (exp_pos _).le)]
  refine (show 1 + (lam * y - 1) * exp (lam * y) ≤ B * (2 * y * exp (lam * y) - 2 * y + y ^ 2) by
    have hHy := mul_nonneg hH_nn (exp_pos (lam * y)).le
    have hex : exp (-lam * y) * exp (lam * y) = 1 := (exp_add _ _).symm.trans (by simp)
    dsimp only [H] at hHy
    linear_combination (B * y ^ 2 - 2 * B * y - 1) * hex + hHy).trans
    (mul_le_mul_of_nonneg_left (by nlinarith [exp_pos (lam * y)]) hB_pos.le)

/-- **Abstract one-coordinate modified log-Sobolev inequality** (Bousquet 2002, Lemma 2.2;
[BoucheronLugosiMassart2013, Chapter 12]). -/
theorem ent_exp_le_of_sandwiched {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {Z W Y : α → ℝ} {Mz My σ2 u lam : ℝ} (hZ_m : Measurable Z)
    (hZ_bd : ∀ z, |Z z| ≤ Mz) (hW_m : Measurable W) (hW_le : ∀ z, W z ≤ 1)
    (hY_m : Measurable Y) (hY_bd : ∀ z, |Y z| ≤ My) (hY_zero : ∫ z, Y z ∂ν = 0)
    (hY_var : ∫ z, Y z ^ 2 ∂ν ≤ σ2) (hlower : ∀ z, Y z ≤ Z z - u)
    (hupper : ∀ z, Z z - u ≤ W z) (hlam : 0 ≤ lam) :
    ent ν (fun z => exp (lam * Z z)) ≤
      (((lam - 1) * exp lam + 1) / (2 * exp lam - 1)) *
        (2 * (∫ z, W z * exp (lam * Z z) ∂ν) + σ2 * (∫ z, exp (lam * Z z) ∂ν)) := by
  let B := ((lam - 1) * exp lam + 1) / (2 * exp lam - 1)
  have hB_nn : 0 ≤ B :=
    hlam.eq_or_lt.elim (fun h => by simp [B, ← h]) fun h => (bousquet_B_props h).1.le
  have hW_bd (z : α) : |W z| ≤ max (Mz + |u|) 1 := abs_le.mpr
    ⟨by linarith [(abs_le.mp (hZ_bd z)).1, le_abs_self u, hupper z, le_max_left (Mz + |u|) 1],
      (hW_le z).trans (le_max_right _ _)⟩
  have hW_int := int_mul_exp (μ := ν) hW_m hW_bd hZ_m hZ_bd lam
  have hY_int := int_of_abs (μ := ν) hY_m hY_bd
  have hY2_int := int_sq (μ := ν) hY_m hY_bd
  have hexp_u : exp (lam * u) ≤ ∫ z, exp (lam * Z z) ∂ν := (by
      rw [integral_const_mul, integral_add (hY_int.const_mul lam) (integrable_const 1),
        integral_const_mul, hY_zero]
      simp : exp (lam * u) = ∫ z, exp (lam * u) * (lam * Y z + 1) ∂ν).trans_le <|
    integral_mono (((hY_int.const_mul lam).add (integrable_const 1)).const_mul _)
      (int_exp hZ_m hZ_bd lam) fun z => ((mul_le_mul_of_nonneg_left (add_one_le_exp (lam * Y z))
        (exp_pos (lam * u)).le).trans_eq (exp_add _ _).symm).trans
        (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (hlower z) hlam]))
  have hr1 : Integrable (fun z => 2 * (W z * exp (lam * Z z)) - 2 * exp (lam * u) * Y z) ν :=
    (hW_int.const_mul 2).sub (hY_int.const_mul _)
  have hr2 : Integrable (fun z => 2 * (W z * exp (lam * Z z)) - 2 * exp (lam * u) * Y z +
      exp (lam * u) * Y z ^ 2) ν := hr1.add (hY2_int.const_mul _)
  have hstep : ent ν (fun z => exp (lam * Z z)) ≤
      B * (2 * (∫ z, W z * exp (lam * Z z) ∂ν) + exp (lam * u) * (∫ z, Y z ^ 2 ∂ν)) :=
    (show ent ν (fun z => exp (lam * Z z)) ≤ ∫ z, exp (lam * u) *
        (1 + (lam * (Z z - u) - 1) * exp (lam * (Z z - u))) ∂ν by
      simpa only [integral_const_mul] using ent_exp_mul_le (ν := ν) hZ_m hZ_bd lam u).trans <|
      (integral_mono (int_comp_of_abs hZ_m hZ_bd (continuous_const.mul (continuous_const.add
        (((continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const).mul
          (continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))))))
        (hr2.const_mul B) fun z => (mul_le_mul_of_nonneg_left (bousquet_scalar_le hlam (hlower z)
          (hupper z) (hW_le z)) (exp_pos (lam * u)).le).trans_eq (by
            have hex : exp (lam * u) * exp (lam * (Z z - u)) = exp (lam * Z z) := by
              rw [← exp_add, ← mul_add, add_sub_cancel]
            linear_combination 2 * (((lam - 1) * exp lam + 1) / (2 * exp lam - 1)) * W z *
              hex)).trans_eq <| by
        rw [integral_const_mul, integral_add hr1 (hY2_int.const_mul _),
          integral_sub (hW_int.const_mul 2) (hY_int.const_mul _), integral_const_mul,
          integral_const_mul, integral_const_mul, hY_zero, mul_zero, sub_zero]
  exact hstep.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl <|
    (mul_le_mul_of_nonneg_right hexp_u (integral_nonneg fun _ => sq_nonneg _)).trans <|
      (mul_le_mul_of_nonneg_left hY_var
        (integral_nonneg fun _ => (exp_pos _).le)).trans_eq (mul_comm _ _)) hB_nn)

private noncomputable def finArgmax {Ω : Type*} :
    ∀ {n : ℕ}, (Fin (n + 1) → Ω → ℝ) → Ω → Fin (n + 1)
  | 0, _, _ => 0
  | _ + 1, g, x =>
    let k := finArgmax (fun j => g j.castSucc) x
    if g (Fin.last _) x ≤ g k.castSucc x then k.castSucc else Fin.last _

private theorem finArgmax_eval_eq_ciSup {Ω : Type*} :
    ∀ {n : ℕ} (g : Fin (n + 1) → Ω → ℝ) (x : Ω), g (finArgmax g x) x = ⨆ k, g k x
  | 0, g, x => by simp [finArgmax]
  | n + 1, g, x => by
    have ih := finArgmax_eval_eq_ciSup (fun j : Fin (n + 1) => g j.castSucc) x
    have hb := Set.Finite.bddAbove (Set.finite_range fun j : Fin (n + 2) => g j x)
    have hb' := Set.Finite.bddAbove (Set.finite_range fun j : Fin (n + 1) => g j.castSucc x)
    dsimp only [finArgmax]
    split_ifs with h
    · exact le_antisymm (le_ciSup hb _) (ciSup_le <| Fin.lastCases h fun r => ih ▸ le_ciSup hb' r)
    · exact le_antisymm (le_ciSup hb (Fin.last _)) (ciSup_le <| Fin.lastCases le_rfl fun r =>
        (le_ciSup hb' r).trans (ih.symm.trans_le (not_le.mp h).le))

private theorem measurable_apply_finArgmax {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {n : ℕ} {g h : Fin (n + 1) → Ω → ℝ}, (∀ k, Measurable (g k)) → (∀ k, Measurable (h k)) →
      Measurable (fun x => h (finArgmax g x) x)
  | 0, _, h, _, hh => hh 0
  | n + 1, g, h, hg, hh => by
    let fk x := finArgmax (fun j : Fin (n + 1) => g j.castSucc) x
    rw [show (fun x => h (finArgmax g x) x) = fun x =>
        if g (Fin.last _) x ≤ g (fk x).castSucc x then h (fk x).castSucc x else h (Fin.last _) x
      from funext fun x => by
        dsimp only [finArgmax, fk]
        split_ifs <;> rfl]
    exact Measurable.ite (measurableSet_le (hg (Fin.last _))
      (measurable_apply_finArgmax (fun j => hg j.castSucc) (fun j => hg j.castSucc)))
      (measurable_apply_finArgmax (fun j => hg j.castSucc) (fun j => hh j.castSucc))
      (hh (Fin.last _))

/-- **Modified log-Sobolev inequality for finite suprema of empirical processes**
(Bousquet 2002; [BoucheronLugosiMassart2013, Chapter 12]). -/
theorem ent_exp_ciSup_sum_le {m : ℕ} {κ : Type*} [Finite κ] [Nonempty κ] {α : Fin m → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i : Fin m, κ → α i → ℝ} {M : ℝ} {s2 : Fin m → ℝ}
    (hf_m : ∀ i k, Measurable (f i k)) (hf_bd : ∀ i k z, |f i k z| ≤ M)
    (hf_zero : ∀ i k, ∫ z, f i k z ∂μ i = 0) (hf_le : ∀ i k z, f i k z ≤ 1)
    (hf_var : ∀ i k, ∫ z, (f i k z) ^ 2 ∂μ i ≤ s2 i) {lam : ℝ} (hlam : 0 ≤ lam) :
    let Z : (∀ i, α i) → ℝ := fun x => ⨆ k : κ, ∑ i : Fin m, f i k (x i)
    ent (Measure.pi μ) (fun x => exp (lam * Z x)) ≤
      (((lam - 1) * exp lam + 1) / (2 * exp lam - 1)) *
        (2 * (∫ x, Z x * exp (lam * Z x) ∂Measure.pi μ) +
          (∑ i : Fin m, s2 i) * (∫ x, exp (lam * Z x) ∂Measure.pi μ)) := by
  intro Z
  let μm := Measure.pi μ
  have := Fintype.ofFinite κ
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := κ)).ne'
  let e : Fin (n + 1) ≃ κ := (Fintype.equivFinOfCardEq hn).symm
  let Sfin : Fin (n + 1) → (∀ i, α i) → ℝ := fun k x => ∑ i : Fin m, f i (e k) (x i)
  let kStar : (∀ i, α i) → κ := fun x => e (finArgmax Sfin x)
  have hk_att (x : ∀ i, α i) : ∑ i : Fin m, f i (kStar x) (x i) = Z x :=
    (finArgmax_eval_eq_ciSup Sfin x).trans (Equiv.iSup_comp (g := fun k => ∑ i, f i k (x i)) e)
  have hZ_m : Measurable Z := Measurable.iSup fun k =>
    Finset.measurable_sum _ fun i _ => (hf_m i k).comp (measurable_pi_apply i)
  have hZ_bd (x : ∀ i, α i) : |Z x| ≤ m * max M 0 :=
    abs_ciSup_le_of_abs_le fun k => abs_sum_fin_le fun i => hf_bd i k (x i)
  have hZ_Icc (x) : exp (lam * Z x) ∈ Set.Icc (exp (-(lam * (m * max M 0))))
      (exp (lam * (m * max M 0))) := ⟨exp_le_exp.mpr (by nlinarith [(abs_le.mp (hZ_bd x)).1]),
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hZ_bd x)).2 hlam)⟩
  let W : Fin m → (∀ i, α i) → ℝ := fun i x => f i (kStar x) (x i)
  have hW_m (i) : Measurable (W i) := measurable_apply_finArgmax
    (fun k => Finset.measurable_sum _ fun j _ => (hf_m j (e k)).comp (measurable_pi_apply j))
    fun k => (hf_m i (e k)).comp (measurable_pi_apply i)
  have hWexp (i) := int_mul_exp (μ := μm) (hW_m i) (fun _ => hf_bd i _ _) hZ_m hZ_bd lam
  have hexpZ := int_exp (μ := μm) hZ_m hZ_bd lam
  set B := ((lam - 1) * exp lam + 1) / (2 * exp lam - 1)
  have hstep (i : Fin m) : ∫ x, ent (μ i) (fun z => exp (lam * Z (Function.update x i z))) ∂μm ≤
      B * (2 * (∫ x, W i x * exp (lam * Z x) ∂μm) + s2 i * (∫ x, exp (lam * Z x) ∂μm)) := by
    have hri1 := integrable_integral_update_measure μ i (μ i) (by simpa using hWexp i)
    have hri2 := integrable_integral_update_measure μ i (μ i) (by simpa using hexpZ)
    have hadd : Integrable (fun x => 2 * (∫ z, W i (Function.update x i z) *
        exp (lam * Z (Function.update x i z)) ∂μ i) + s2 i * (∫ z,
        exp (lam * Z (Function.update x i z)) ∂μ i)) μm := (hri1.const_mul 2).add (hri2.const_mul _)
    refine (integral_mono (integrable_ent_prod_right (μ := μm) (ν := μ i)
        (g := fun p : (∀ j, α j) × α i => exp (lam * Z (Function.update p.1 i p.2)))
        ((measurable_const.mul hZ_m).exp.comp measurable_update') (exp_pos _) fun _ => hZ_Icc _)
      (hadd.const_mul B) fun x => by
        obtain ⟨t, ht⟩ := Finite.exists_max fun k : κ => ∑ j ∈ Finset.univ.erase i, f j k (x j)
        have hupd : Measurable (Function.update x i) :=
          measurable_update'.comp (measurable_const.prodMk measurable_id)
        have hsu (k : κ) (z : α i) : ∑ j, f j k (Function.update x i z j) =
            (∑ j ∈ Finset.univ.erase i, f j k (x j)) + f i k z :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm.trans <| (add_comm _ _).trans <|
            congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj =>
              congrArg (f j k) (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _))
              (congrArg (f i k) (Function.update_self i z x))
        exact ent_exp_le_of_sandwiched (hZ_m.comp hupd) (fun _ => hZ_bd _) ((hW_m i).comp hupd)
          (fun _ => hf_le i _ _) (hf_m i t) (hf_bd i t) (hf_zero i t) (hf_var i t)
          (fun z => le_sub_iff_add_le'.mpr (hsu t z ▸ le_ciSup (Set.Finite.bddAbove
            (Set.finite_range fun k => ∑ j, f j k (Function.update x i z j))) t))
          (fun z => by
            let u := Function.update x i z
            linarith [(hsu (kStar u) z).symm.trans (hk_att u), ht (kStar u),
              congrArg (f i (kStar u)) (Function.update_self i z x)]) hlam).trans_eq ?_
    rw [integral_const_mul, integral_add (hri1.const_mul 2) (hri2.const_mul _), integral_const_mul,
      integral_const_mul, integral_integral_update μ (hWexp i) i, integral_integral_update μ hexpZ]
  refine (ent_le_sum_integral_ent_update_fin (measurable_const.mul hZ_m).exp
    (exp_pos _) hZ_Icc).trans ((Finset.sum_le_sum fun i _ => hstep i).trans_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← integral_finsetSum _ fun i _ => hWexp i]
  exact congrArg (fun a => B * (2 * a + _)) <| integral_congr_ae (Eventually.of_forall fun x =>
    (Finset.sum_mul ..).symm.trans (congrArg (· * _) (hk_att x)))

/-! ### Section 4: Herbst integration and Bousquet MGF bounds -/

/-- **Abstract Herbst integration for Bousquet's differential inequality**. -/
theorem herbst_bousquet_mgf_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {Z : Ω → ℝ} {M σ2 : ℝ} (hZ : Measurable Z) (hM : ∀ x, |Z x| ≤ M)
    (hmls : ∀ lam : ℝ, 0 < lam →
      ent ν (fun x => exp (lam * Z x)) ≤
        (((lam - 1) * exp lam + 1) / (2 * exp lam - 1)) *
          (2 * (∫ x, Z x * exp (lam * Z x) ∂ν) + σ2 * (∫ x, exp (lam * Z x) ∂ν)))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    mgf (fun x => Z x - ∫ y, Z y ∂ν) ν lam ≤
      exp ((2 * (∫ y, Z y ∂ν) + σ2) * (exp lam - 1 - lam)) := by
  have hint_all (t : ℝ) := int_exp (μ := ν) hZ hM t
  have hmem (t : ℝ) : t ∈ interior (integrableExpSet Z ν) :=
    (interior_eq_univ.mpr <| Set.eq_univ_of_forall (s := integrableExpSet Z ν) fun s => by
      simpa [integrableExpSet] using hint_all s) ▸ Set.mem_univ t
  set E := ∫ y, Z y ∂ν
  set v := 2 * E + σ2
  let ψ t := cgf Z ν t - t * E
  let D t := ψ t - v * (exp t - 1 - t)
  let w t := 2 * exp t - 2 - t
  have hdD (t : ℝ) : HasDerivAt D
      ((∫ x, Z x * exp (t * Z x) ∂ν) / mgf Z ν t - E - v * (exp t - 1)) t :=
    (((deriv_cgf (hmem t) ▸ (analyticAt_cgf (hmem t)).differentiableAt.hasDerivAt).sub
      ((hasDerivAt_id' t).mul_const E)).sub
      ((((hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id' t)).const_mul v)).congr_deriv (by ring)
  have hdw (t : ℝ) : HasDerivAt w (2 * exp t - 1) t :=
    ((((hasDerivAt_exp t).const_mul 2).sub_const 2).sub (hasDerivAt_id' t)).congr_deriv (by ring)
  have hw_pos {t : ℝ} (ht : 0 < t) : 0 < 2 * exp t - 2 - t := by linarith [add_one_le_exp t]
  have hanti : AntitoneOn (fun t => D t / w t) (Ioi 0) :=
    anti_of_hd (convex_Ioi 0) (fun t ht => (hdD t).fun_div (hdw t) (hw_pos ht).ne') fun t ht => by
      have ht_pos : 0 < t := interior_subset ht
      set M_t := mgf Z ν t
      set N_t := ∫ x, Z x * exp (t * Z x) ∂ν
      have hMpos : 0 < M_t := integral_exp_pos (hint_all t)
      have hden : 0 < 2 * exp t - 1 := by linarith [add_one_le_exp t]
      have hent_eq : ent ν (fun x => exp (t * Z x)) = t * N_t - M_t * cgf Z ν t := (ent_def _ _)
        |>.trans <| congrArg (· - M_t * cgf Z ν t) <| (integral_congr_ae <| Eventually.of_forall
          fun _ => (congrArg _ (log_exp _)).trans (by ring)).trans (integral_const_mul t _)
      have hmul : (2 * exp t - 1) * (t * N_t - M_t * cgf Z ν t) ≤
          ((t - 1) * exp t + 1) * (2 * N_t + σ2 * M_t) :=
        (mul_le_mul_of_nonneg_left (show t * N_t - M_t * cgf Z ν t ≤
            (((t - 1) * exp t + 1) / (2 * exp t - 1)) * (2 * N_t + σ2 * M_t) by
          simpa only [hent_eq, M_t, N_t, mgf] using hmls t ht_pos) hden.le).trans_eq
          (by field_simp [hden.ne'])
      exact div_nonpos_of_nonpos_of_nonneg ((show (N_t / M_t - E - v * (exp t - 1)) * w t -
          D t * (2 * exp t - 1) = ((2 * exp t - 1) * (t * N_t - M_t * cgf Z ν t) -
            ((t - 1) * exp t + 1) * (2 * N_t + σ2 * M_t)) / M_t from by
        dsimp only [D, ψ, w, v]
        field_simp [hMpos.ne']
        ring) ▸ div_nonpos_of_nonpos_of_nonneg (by linarith) hMpos.le) (sq_nonneg _)
  have hD_le : D lam ≤ 0 := by
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · simp [D, ψ, cgf, mgf]
    · have hslope (f : ℝ → ℝ) {c} (h0 : f 0 = 0) (hd : HasDerivAt f c 0) :
          Tendsto (fun t => f t / t) (𝓝[>] 0) (𝓝 c) := by
        simpa only [smul_eq_mul, zero_add, h0, sub_zero, inv_mul_eq_div] using
          (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left <| nhdsWithin_mono 0 fun _ => ne_of_gt
      have hq := (hslope D (by simp [D, ψ, cgf, mgf]) (by
        simpa only [zero_mul, exp_zero, mul_one, mgf_zero, div_one, sub_self, mul_zero, E] using
          hdD 0)).div (hslope w (by simp [w]) ((hdw 0).congr_deriv (by norm_num))) one_ne_zero
      exact ((div_le_iff₀ (hw_pos hlam_pos)).mp <| ge_of_tendsto ((zero_div (1 : ℝ) ▸ hq).congr' <|
          Eventually.mono self_mem_nhdsWithin fun t ht =>
            div_div_div_cancel_right₀ (Set.mem_Ioi.mp ht).ne' (D t) (w t)) <|
        (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iio_mem_nhds hlam_pos))).mono
          fun t ⟨ht0, htl⟩ => hanti ht0 hlam_pos (Set.mem_Iio.mp htl).le).trans_eq (zero_mul _)
  exact (show mgf (fun x => Z x - E) ν lam = exp (ψ lam) from
    (integral_congr_ae (Eventually.of_forall fun x =>
      (congrArg exp (mul_sub lam (Z x) E)).trans (exp_sub _ _))).trans <|
      (integral_div _ _).trans <| (congrArg (· / _) (exp_cgf (hint_all lam)).symm).trans
        (exp_sub _ _).symm).trans_le
    (exp_le_exp.mpr (by linarith [show ψ lam - v * (exp lam - 1 - lam) ≤ 0 from hD_le]))

/-- **Bousquet's Bennett-type MGF bound for finite families on `Measure.pi`** (Bousquet 2002,
Theorem 2.3; [BoucheronLugosiMassart2013, Theorem 12.5]). -/
theorem mgf_ciSup_sum_sub_integral_le_of_finite {m : ℕ} {κ : Type*} [Finite κ] [Nonempty κ]
    {α : Fin m → Type*} [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] {f : ∀ i : Fin m, κ → α i → ℝ} {M b : ℝ} {s2 : Fin m → ℝ}
    (hf_m : ∀ i k, Measurable (f i k)) (hf_bd : ∀ i k z, |f i k z| ≤ M)
    (hf_zero : ∀ i k, ∫ z, f i k z ∂μ i = 0) (hb : 0 < b) (hf_le : ∀ i k z, f i k z ≤ b)
    (hf_var : ∀ i k, ∫ z, (f i k z) ^ 2 ∂μ i ≤ s2 i) {lam : ℝ} (hlam : 0 ≤ lam) :
    let Z : (∀ i, α i) → ℝ := fun x => ⨆ k : κ, ∑ i : Fin m, f i k (x i)
    mgf (fun x => Z x - ∫ y, Z y ∂Measure.pi μ) (Measure.pi μ) lam ≤
      exp (((2 * b * (∫ y, Z y ∂Measure.pi μ) + ∑ i : Fin m, s2 i) / b ^ 2) *
        (exp (lam * b) - 1 - lam * b)) := by
  intro Z
  let μm := Measure.pi μ
  let g : ∀ i : Fin m, κ → α i → ℝ := fun i k z => f i k z / b
  let Zg : (∀ i, α i) → ℝ := fun x => ⨆ k : κ, ∑ i : Fin m, g i k (x i)
  have hg_bd (i) (k) (z) : |g i k z| ≤ M / b :=
    (abs_div _ _).trans_le <| (abs_of_pos hb).symm ▸ div_le_div_of_nonneg_right (hf_bd i k z) hb.le
  have hZg_eq (x) : Zg x = Z x / b := by
    have hsum (k : κ) : ∑ i : Fin m, g i k (x i) = (∑ i : Fin m, f i k (x i)) / b :=
      (Finset.sum_div _ _ _).symm
    exact le_antisymm (ciSup_le fun k => hsum k ▸ div_le_div_of_nonneg_right
        (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun k => ∑ i, f i k (x i))) k) hb.le)
      ((div_le_iff₀ hb).mpr <| ciSup_le fun k => (div_le_iff₀ hb).mp (hsum k ▸
        le_ciSup (Set.Finite.bddAbove (Set.finite_range fun k => ∑ i, g i k (x i))) k))
  have hherbst := herbst_bousquet_mgf_le (ν := μm) (Z := Zg) (σ2 := ∑ i : Fin m, s2 i / b ^ 2)
    (Measurable.iSup fun k => Finset.measurable_sum _ fun i _ =>
      ((hf_m i k).div_const b).comp (measurable_pi_apply i))
    (fun x => abs_ciSup_le_of_abs_le fun k => abs_sum_fin_le fun i => hg_bd i k (x i))
    (fun t ht => ent_exp_ciSup_sum_le (f := g) (M := M / b) (s2 := fun i => s2 i / b ^ 2)
      (fun i k => (hf_m i k).div_const b) hg_bd
      (fun i k => by simp only [g, integral_div, hf_zero i k, zero_div])
      (fun i k z => (div_le_one hb).mpr (hf_le i k z)) (fun i k => by
        simp_rw [g, div_pow, integral_div]
        exact div_le_div_of_nonneg_right (hf_var i k) (sq_nonneg b)) ht.le)
    (mul_nonneg hlam hb.le)
  have hint_eq : ∫ y, Zg y ∂μm = (∫ y, Z y ∂μm) / b :=
    (integral_congr_ae (Eventually.of_forall hZg_eq)).trans (integral_div b Z)
  rw [show mgf (fun x => Zg x - ∫ y, Zg y ∂μm) μm (lam * b) = mgf (fun x => Z x - ∫ y, Z y ∂μm) μm
      lam from integral_congr_ae (Eventually.of_forall fun x => congrArg exp <| by
        dsimp only
        rw [hZg_eq x, hint_eq]
        field_simp [hb.ne']), hint_eq, ← Finset.sum_div] at hherbst
  exact hherbst.trans_eq (congrArg exp (by
    dsimp only [μm]
    field_simp [hb.ne']))

private theorem ciSup_eq_of_subset_tendsto {α : Type*} {F₀ F : Set α} (hsub : F₀ ⊆ F) (Φ : α → ℝ)
    (htend : ∀ f ∈ F, ∃ u : ℕ → α, (∀ n, u n ∈ F₀) ∧
      Tendsto (fun n => Φ (u n)) atTop (nhds (Φ f))) : (⨆ f : F, Φ f.val) = ⨆ f : F₀, Φ f.val := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨f₁, hf₁⟩
  · simp [Set.eq_empty_of_subset hsub rfl]
  obtain ⟨u₁, hu₁, -⟩ := htend f₁ hf₁
  have : Nonempty F := ⟨⟨f₁, hf₁⟩⟩
  have : Nonempty F₀ := ⟨⟨u₁ 0, hu₁ 0⟩⟩
  by_cases hbdd₀ : BddAbove (Set.range fun f : F₀ => Φ f.val)
  · obtain ⟨M, hM⟩ := hbdd₀
    have hbdd : BddAbove (Set.range fun f : F => Φ f.val) := ⟨M, fun _ ⟨f, hf⟩ => hf ▸
      (htend f.val f.property).elim fun u ⟨hu, ht⟩ =>
        le_of_tendsto ht (Eventually.of_forall fun n => hM ⟨⟨u n, hu n⟩, rfl⟩)⟩
    exact le_antisymm (ciSup_le fun f => (htend f.val f.property).elim fun u ⟨hu, ht⟩ =>
        le_of_tendsto ht (Eventually.of_forall fun n => le_ciSup ⟨M, hM⟩ ⟨u n, hu n⟩))
      (ciSup_le fun f => le_ciSup hbdd ⟨f.val, hsub f.property⟩)
  · exact (Real.iSup_of_not_bddAbove fun ⟨M, hM⟩ => hbdd₀
      ⟨M, fun _ ⟨f, hf⟩ => hf ▸ hM ⟨⟨f.val, hsub f.property⟩, rfl⟩⟩).trans
      (Real.iSup_of_not_bddAbove hbdd₀).symm

section Separable

variable {Z : Type*} [MeasurableSpace Z]

/-- For a pointwise separable class `F`, `x ↦ ⨆ f : F, ∑ i : Fin m, f (x i)` is measurable. -/
theorem measurable_ciSup_sum_of_isPointwiseSeparable {m : ℕ} {F : Set (Z → ℝ)}
    (hsep : IsPointwiseSeparable F) :
    Measurable (fun x : Fin m → Z => ⨆ f : F, ∑ i : Fin m, f.val (x i)) := by
  obtain ⟨hmeas, F₀, hsub, hcount, hseq⟩ := isPointwiseSeparable_iff.mp hsep
  have : Countable F₀ := hcount.to_subtype
  rw [show (fun x : Fin m → Z => ⨆ f : F, ∑ i : Fin m, f.val (x i)) =
      fun x => ⨆ f : F₀, ∑ i : Fin m, f.val (x i) from funext fun x =>
    ciSup_eq_of_subset_tendsto hsub (fun g => ∑ i : Fin m, g (x i)) fun f hf =>
      (hseq f hf).imp fun _ h => ⟨h.1, tendsto_finsetSum _ fun i _ => h.2 (x i)⟩]
  exact Measurable.iSup fun f : F₀ =>
    Finset.measurable_sum _ fun i _ => (hmeas f.val (hsub f.property)).comp (measurable_pi_apply i)

omit [MeasurableSpace Z] in
private theorem abs_ciSup_sum_le {m : ℕ} {F : Set (Z → ℝ)} {B : ℝ}
    (hB : ∀ f ∈ F, ∀ z, |f z| ≤ B) (x : Fin m → Z) :
    |⨆ f : F, ∑ i : Fin m, f.val (x i)| ≤ m * max B 0 := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp only [Real.iSup_of_isEmpty, abs_zero]
    positivity
  have : Nonempty F := hne.to_subtype
  exact abs_ciSup_le_of_abs_le fun f : F => abs_sum_fin_le fun i => hB f.val f.property (x i)

/-- For a uniformly bounded pointwise separable class `F`, `x ↦ ⨆ f : F, ∑ i, f (x i)` is
integrable on `Measure.pi (fun _ : Fin m => μ)`. -/
theorem integrable_ciSup_sum_of_isPointwiseSeparable (μ : Measure Z) [IsFiniteMeasure μ] {m : ℕ}
    {F : Set (Z → ℝ)} (hsep : IsPointwiseSeparable F) {B : ℝ} (hB : ∀ f ∈ F, ∀ z, |f z| ≤ B) :
    Integrable (fun x : Fin m → Z => ⨆ f : F, ∑ i : Fin m, f.val (x i))
      (Measure.pi fun _ : Fin m => μ) :=
  int_of_abs (measurable_ciSup_sum_of_isPointwiseSeparable hsep) (abs_ciSup_sum_le hB)

/-- **Expected supremum of a centered empirical process is nonnegative** (`0` when `F = ∅`). -/
theorem integral_ciSup_sum_nonneg (μ : Measure Z) [IsProbabilityMeasure μ] {m : ℕ}
    {F : Set (Z → ℝ)} (hsep : IsPointwiseSeparable F) {B : ℝ}
    (hB : ∀ f ∈ F, ∀ z, |f z| ≤ B) (hzero : ∀ f ∈ F, ∫ z, f z ∂μ = 0) :
    0 ≤ ∫ x : Fin m → Z, (⨆ f : F, ∑ i : Fin m, f.val (x i)) ∂Measure.pi fun _ : Fin m => μ := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp
  have hint0 (i : Fin m) : Integrable (fun x : Fin m → Z => f₀ (x i)) (Measure.pi fun _ => μ) :=
    (measurePreserving_eval (fun _ : Fin m => μ) i).integrable_comp_of_integrable
      (int_of_abs (hsep.measurable hf₀) (hB f₀ hf₀))
  rw [← (integral_finsetSum _ fun i _ => hint0 i).trans (Finset.sum_eq_zero fun i _ =>
    (integral_comp_mp (measurePreserving_eval (fun _ : Fin m => μ) i)
      (hsep.measurable hf₀).aestronglyMeasurable).trans (hzero f₀ hf₀))]
  exact integral_mono (integrable_finsetSum _ fun i _ => hint0 i)
    (integrable_ciSup_sum_of_isPointwiseSeparable μ hsep hB) fun x =>
    le_ciSup ⟨m * max B 0, fun _ ⟨(f : F), hf⟩ => hf ▸ (le_abs_self _).trans
      (abs_sum_fin_le fun i => hB f.val f.property (x i))⟩ ⟨f₀, hf₀⟩

/-- **Bousquet's Bennett-type MGF bound for pointwise separable classes on `Measure.pi`**
(Bousquet 2002, Theorem 2.3; [BoucheronLugosiMassart2013, Theorem 12.5]). -/
theorem mgf_ciSup_sum_sub_integral_le (μ : Measure Z) [IsProbabilityMeasure μ] {m : ℕ}
    {F : Set (Z → ℝ)} (hFne : F.Nonempty) (hsep : IsPointwiseSeparable F) {B b v0 : ℝ}
    (hB : ∀ f ∈ F, ∀ z, |f z| ≤ B) (hzero : ∀ f ∈ F, ∫ z, f z ∂μ = 0) (hb : 0 < b)
    (hle : ∀ f ∈ F, ∀ z, f z ≤ b) (hvar : ∀ f ∈ F, ∫ z, f z ^ 2 ∂μ ≤ v0) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    let μm := Measure.pi fun _ : Fin m => μ
    let S : (Fin m → Z) → ℝ := fun x => ⨆ f : F, ∑ i : Fin m, f.val (x i)
    mgf (fun x => S x - ∫ y, S y ∂μm) μm lam ≤
      exp (((2 * b * (∫ y, S y ∂μm) + m * v0) / b ^ 2) * (exp (lam * b) - 1 - lam * b)) := by
  intro μm S
  obtain ⟨hmeas, F₀, hsub, hcount, hseq⟩ := isPointwiseSeparable_iff.mp hsep
  obtain ⟨g, hg_range⟩ := hcount.exists_eq_range
    (hFne.elim fun f₁ hf₁ => (hseq f₁ hf₁).elim fun u₁ hu₁ => ⟨u₁ 0, hu₁.1 0⟩)
  have hg_mem (k : ℕ) : g k ∈ F := hsub (hg_range ▸ Set.mem_range_self k)
  let Sn : ℕ → (Fin m → Z) → ℝ := fun n x => ⨆ k : Fin (n + 1), ∑ i : Fin m, g k.val (x i)
  have hbdd_nat (x : Fin m → Z) : BddAbove (Set.range fun k : ℕ => ∑ i : Fin m, g k (x i)) :=
    ⟨m * max B 0, fun _ ⟨k, hk⟩ => hk ▸ (le_abs_self _).trans
      (abs_sum_fin_le fun i => hB _ (hg_mem k) (x i))⟩
  have hS_eq (x : Fin m → Z) : S x = ⨆ k : ℕ, ∑ i : Fin m, g k (x i) := by
    have : Nonempty F := hFne.to_subtype
    refine le_antisymm (ciSup_le fun f => ?_) (ciSup_le fun k =>
      le_ciSup ⟨m * max B 0, fun _ ⟨(h : F), hh⟩ => hh ▸ (le_abs_self _).trans
        (abs_sum_fin_le fun i => hB _ h.property (x i))⟩ ⟨g k, hg_mem k⟩)
    obtain ⟨u, hu, ht⟩ := hseq f.val f.property
    exact le_of_tendsto (tendsto_finsetSum _ fun i _ => ht (x i)) <| Eventually.of_forall fun n =>
      (hg_range ▸ hu n).elim fun k hk => hk ▸ le_ciSup (hbdd_nat x) k
  have hSn_bd (n : ℕ) (x : Fin m → Z) : |Sn n x| ≤ m * max B 0 := abs_ciSup_le_of_abs_le
    fun k : Fin (n + 1) => abs_sum_fin_le fun i => hB _ (hg_mem k.val) (x i)
  have hSn_m (n : ℕ) : Measurable (Sn n) := Measurable.iSup fun k : Fin (n + 1) =>
    Finset.measurable_sum _ fun i _ => (hmeas _ (hg_mem k.val)).comp (measurable_pi_apply i)
  have hSn_tend (x : Fin m → Z) : Tendsto (fun n => Sn n x) atTop (𝓝 (S x)) := by
    rw [hS_eq x, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ k : ℕ, ∑ i : Fin m, g k (x i)) hε)
    exact ⟨k, fun n hn => (Real.dist_eq _ _).symm ▸ abs_lt.mpr
      ⟨by linarith [le_ciSup (Set.Finite.bddAbove (Set.finite_range
            fun j : Fin (n + 1) => ∑ i, g j.val (x i))) ⟨k, Nat.lt_succ_of_le hn⟩],
       by linarith [ciSup_le fun j : Fin (n + 1) => le_ciSup (hbdd_nat x) j.val]⟩⟩
  have hEn_tend : Tendsto (fun n => ∫ y, Sn n y ∂μm) atTop (𝓝 (∫ y, S y ∂μm)) :=
    tendsto_integral_of_dominated_convergence (fun _ => m * max B 0)
      (fun n => (hSn_m n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => hSn_bd n x) (Eventually.of_forall hSn_tend)
  refine le_of_tendsto_of_tendsto
    (tendsto_integral_of_dominated_convergence (fun _ => exp (lam * (2 * (m * max B 0))))
      (fun n => (measurable_const.mul ((hSn_m n).sub measurable_const)).exp.aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun x => (Real.norm_of_nonneg
        (exp_pos _).le).trans_le <| exp_le_exp.mpr <| mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans <| (abs_sub _ _).trans (by
            linarith [hSn_bd n x, abs_le.mpr (integral_mem_Icc (μ := μm) (hSn_m n) fun y =>
              abs_le.mp (hSn_bd n y))])) hlam)
      (Eventually.of_forall fun x =>
        (Real.continuous_exp.tendsto _).comp (((hSn_tend x).sub hEn_tend).const_mul lam)))
    ((Real.continuous_exp.tendsto _).comp
      ((((hEn_tend.const_mul (2 * b)).add_const (m * v0)).div_const (b ^ 2)).mul_const _))
    (Eventually.of_forall fun n => by
      simpa only [Function.comp_apply, mgf, Sn, μm, Pi.mul_apply, Pi.sub_apply, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        mgf_ciSup_sum_sub_integral_le_of_finite (μ := fun _ : Fin m => μ)
          (f := fun (_ : Fin m) (k : Fin (n + 1)) z => g k.val z) (M := B) (b := b)
          (s2 := fun _ => v0) (fun _ k => hmeas _ (hg_mem k.val))
          (fun _ k z => hB _ (hg_mem k.val) z) (fun _ k => hzero _ (hg_mem k.val)) hb
          (fun _ k z => hle _ (hg_mem k.val) z) (fun _ k => hvar _ (hg_mem k.val)) hlam)

end Separable

/-! ### Section 5: Sharp Bennett inversion and Bousquet concentration tails -/

/-- **Sharp Bennett inversion inequality** [BoucheronLugosiMassart2013, Chapter 2]:
for every `y ≥ 0`, `y ≤ klFun (1 + √(2 * y) + y / 3)`. -/
theorem le_klFun_one_add_sqrt_add {y : ℝ} (hy : 0 ≤ y) :
    y ≤ klFun (1 + √(2 * y) + y / 3) := by
  set t : ℝ := √(2 * y)
  have ht : 0 ≤ t := sqrt_nonneg _
  rw [show y = t ^ 2 / 2 by linarith [sq_sqrt (by positivity : 0 ≤ 2 * y)],
    show 1 + t + t ^ 2 / 2 / 3 = 1 + t + t ^ 2 / 6 by ring]
  have harg_d (s : ℝ) : HasDerivAt (fun r => 1 + r + r ^ 2 / 6) (1 + s / 3) s :=
    (((hasDerivAt_id' s).const_add 1).add ((hasDerivAt_pow 2 s).div_const 6)).congr_deriv (by ring)
  have hf1_nn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ log (1 + x + x ^ 2 / 6) * (1 + x / 3) - x := by
    have hd (s : ℝ) (hs : s ∈ Icc 0 x) :
        HasDerivAt (fun r => log (1 + r + r ^ 2 / 6) * (1 + r / 3) - r)
          ((log (1 + s + s ^ 2 / 6) - (s + s ^ 2 / 6) / (1 + s + s ^ 2 / 6)) / 3) s := by
      have hs0 : 0 ≤ s := hs.1
      refine ((((harg_d s).log (by positivity)).mul
        (((hasDerivAt_id' s).div_const 3).const_add 1)).sub (hasDerivAt_id' s)).congr_deriv ?_
      field_simp
      ring
    simpa using le_of_hd_nonneg hx hd fun s hs => by
      have hs0 : 0 ≤ s := hs.1.le
      have h := log_le_sub_one_of_pos (one_div_pos.mpr (by positivity : 0 < 1 + s + s ^ 2 / 6))
      rw [one_div, log_inv] at h
      linarith [show (1 + s + s ^ 2 / 6)⁻¹ - 1 = -((s + s ^ 2 / 6) / (1 + s + s ^ 2 / 6)) by
        field_simp
        ring]
  have hd0 (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt (fun r => klFun (1 + r + r ^ 2 / 6) - r ^ 2 / 2)
      (log (1 + s + s ^ 2 / 6) * (1 + s / 3) - s) s := by
    refine (((hasDerivAt_klFun (by nlinarith [hs.1] : (1 + s + s ^ 2 / 6 : ℝ) ≠ 0)).comp s
      (harg_d s)).sub ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv ?_
    ring
  linarith [show 0 ≤ klFun (1 + t + t ^ 2 / 6) - t ^ 2 / 2 by
    simpa [klFun_one] using le_of_hd_nonneg ht hd0 fun s hs => hf1_nn s hs.1.le]

scoped grind_pattern le_klFun_one_add_sqrt_add => klFun (1 + √(2 * y) + y / 3)

/-- Confidence-level inversion of Bennett's Poisson tail with sharp linear constant `1 / 3`. -/
theorem exp_neg_klFun_le_exp_neg_of_sqrt_add {b v t : ℝ} (hb : 0 < b) (hv : 0 < v) (ht : 0 ≤ t) :
    exp (-(v / b ^ 2) * klFun (1 + b * (√(2 * v * t) + b * t / 3) / v)) ≤ exp (-t) := by
  have hsq : b * √(2 * v * t) / v = √(2 * (b ^ 2 * t / v)) := by
    rw [show 2 * (b ^ 2 * t / v) = (b / v) ^ 2 * (2 * v * t) from by field_simp [hv.ne'],
      sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
    ring
  rw [show 1 + b * (√(2 * v * t) + b * t / 3) / v = 1 + √(2 * (b ^ 2 * t / v)) +
      (b ^ 2 * t / v) / 3 from by
    rw [mul_add, add_div, hsq]
    ring]
  exact exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_left (le_klFun_one_add_sqrt_add (by positivity :
      0 ≤ b ^ 2 * t / v)) (by positivity : 0 ≤ v / b ^ 2),
      show (v / b ^ 2) * (b ^ 2 * t / v) = t by field_simp [hb.ne', hv.ne']])

section BousquetTailDecls

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
  {m : ℕ} {F : Set (Z → ℝ)} (hFne : F.Nonempty) (hsep : IsPointwiseSeparable F) {B b v0 : ℝ}
  (hB : ∀ f ∈ F, ∀ z, |f z| ≤ B) (hzero : ∀ f ∈ F, ∫ z, f z ∂μ = 0)
include hFne hsep hB hzero

/-- **Bousquet's Bennett-type empirical-process tail inequality** (Bousquet 2002, Theorem 2.3;
[BoucheronLugosiMassart2013, Theorem 12.5]). -/
theorem bousquet_bennett_tail {ε : ℝ} (hb : 0 < b) (hle : ∀ f ∈ F, ∀ z, f z ≤ b)
    (hvar : ∀ f ∈ F, ∫ z, f z ^ 2 ∂μ ≤ v0)
    (hv : 0 < 2 * b * (∫ y : Fin m → Z, (⨆ f : F, ∑ i : Fin m, f.val (y i))
      ∂Measure.pi fun _ : Fin m => μ) + m * v0) (hε : 0 ≤ ε) :
    let μm := Measure.pi fun _ : Fin m => μ
    let S : (Fin m → Z) → ℝ := fun x => ⨆ f : F, ∑ i : Fin m, f.val (x i)
    let v := 2 * b * (∫ y, S y ∂μm) + m * v0
    μm.real {x | (∫ y, S y ∂μm) + ε ≤ S x} ≤ exp (-(v / b ^ 2) * klFun (1 + b * ε / v)) := by
  intro μm S v
  simpa only [le_sub_iff_add_le'] using
    measure_ge_le_bennett_of_mgf_le (μ := μm) (X := fun x => S x - ∫ y, S y ∂μm)
      ((measurable_ciSup_sum_of_isPointwiseSeparable hsep).sub measurable_const).aemeasurable
      (Eventually.of_forall fun x => sub_le_sub_right ((le_abs_self _).trans
        (abs_ciSup_sum_le hB x)) _) hb hv hε fun _ ht =>
        mgf_ciSup_sum_sub_integral_le μ hFne hsep hB hzero hb hle hvar ht

private theorem bousquet_tail_cases {r : ℝ} (hle : ∀ f ∈ F, ∀ z, f z ≤ b)
    (hvar : ∀ f ∈ F, ∫ z, f z ^ 2 ∂μ ≤ v0) {s : Set (Fin m → Z)}
    (hs : 0 ≤ b → (∫ y : Fin m → Z, (⨆ f : F, ∑ i : Fin m, f.val (y i))
      ∂Measure.pi fun _ => μ) = 0 → ∀ x ∈ s, (⨆ f : F, ∑ i : Fin m, f.val (x i)) ≠ 0)
    (hpos : 0 < b → 0 < 2 * b * (∫ y : Fin m → Z, (⨆ f : F, ∑ i : Fin m, f.val (y i))
      ∂Measure.pi fun _ => μ) + m * v0 → (Measure.pi fun _ : Fin m => μ).real s ≤ exp r) :
    (Measure.pi fun _ : Fin m => μ).real s ≤ exp r := by
  let μm := Measure.pi fun _ : Fin m => μ
  let S : (Fin m → Z) → ℝ := fun x => ⨆ f : F, ∑ i : Fin m, f.val (x i)
  obtain ⟨f₁, hf₁⟩ := hFne
  have hb : 0 ≤ b := (hzero f₁ hf₁).symm.trans_le <|
    (integral_mono (int_of_abs (hsep.measurable hf₁) (hB f₁ hf₁)) (integrable_const b)
      (hle f₁ hf₁)).trans_eq (by simp)
  have hv0 : 0 ≤ v0 := (integral_nonneg fun _ => sq_nonneg _).trans (hvar f₁ hf₁)
  have hE_nn := integral_ciSup_sum_nonneg (m := m) μ hsep hB hzero
  have hv_nn : 0 ≤ 2 * b * (∫ y, S y ∂μm) + m * v0 := by positivity
  by_cases hdeg : b = 0 ∨ 2 * b * (∫ y, S y ∂μm) + m * v0 = 0
  · have hae : S =ᵐ[μm] 0 := by
      rcases m.eq_zero_or_pos with rfl | hm_pos
      · have : Nonempty F := ⟨⟨f₁, hf₁⟩⟩
        exact Eventually.of_forall fun _ => by simp [S]
      obtain ⟨hmeas, F₀, hsub, hcnt, hseq⟩ := isPointwiseSeparable_iff.mp hsep
      have : Countable F₀ := hcnt.to_subtype
      have : Nonempty F₀ := (hseq f₁ hf₁).elim fun u₁ hu₁ => ⟨⟨u₁ 0, hu₁.1 0⟩⟩
      have hf_ae (f : F₀) : f.val =ᵐ[μ] 0 := by
        rcases hb.eq_or_lt with rfl | hb_pos
        · exact ((integral_eq_zero_iff_of_nonneg (fun z => neg_nonneg.mpr
            (hle _ (hsub f.property) z)) (int_of_abs (hmeas _ (hsub f.property))
              (hB _ (hsub f.property))).neg).mp <| by
              rw [integral_neg, hzero _ (hsub f.property), neg_zero]).mono fun _ h =>
                neg_eq_zero.mp h
        · have hv0_0 : v0 = 0 := by
            nlinarith [hdeg.resolve_left hb_pos.ne', Nat.cast_pos (α := ℝ).mpr hm_pos]
          exact ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
            (int_sq (hmeas _ (hsub f.property)) (hB _ (hsub f.property)))).mp
              (le_antisymm (hv0_0 ▸ hvar _ (hsub f.property))
                (integral_nonneg fun _ => sq_nonneg _))).mono fun _ h => sq_eq_zero_iff.mp h
      filter_upwards [ae_all_iff.mpr fun f : F₀ => ae_all_iff.mpr fun i : Fin m =>
        (measurePreserving_eval (fun _ : Fin m => μ) i).quasiMeasurePreserving.ae (hf_ae f)]
        with x hx
      simp [S, ciSup_eq_of_subset_tendsto hsub (fun g => ∑ i : Fin m, g (x i)) fun f hf =>
        (hseq f hf).imp fun _ h => ⟨h.1, tendsto_finsetSum _ fun i _ => h.2 (x i)⟩, hx]
    rw [measureReal_def, measure_mono_null (t := {x | S x ≠ 0})
      (hs hb ((integral_congr_ae hae).trans (by simp))) (ae_iff.mp hae), ENNReal.toReal_zero]
    exact (exp_pos _).le
  · push Not at hdeg
    exact hpos (hb.lt_of_ne' hdeg.1) (hv_nn.lt_of_ne' hdeg.2)

/-- **Bousquet's Bernstein-type empirical-process tail inequality** (unconditional for `ε ≥ 0`). -/
theorem bousquet_bernstein_tail {ε : ℝ} (hle : ∀ f ∈ F, ∀ z, f z ≤ b)
    (hvar : ∀ f ∈ F, ∫ z, f z ^ 2 ∂μ ≤ v0) (hε : 0 ≤ ε) :
    let μm := Measure.pi fun _ : Fin m => μ
    let S : (Fin m → Z) → ℝ := fun x => ⨆ f : F, ∑ i : Fin m, f.val (x i)
    let v := 2 * b * (∫ y, S y ∂μm) + m * v0
    μm.real {x | (∫ y, S y ∂μm) + ε ≤ S x} ≤ exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by
  intro μm S v
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp [measureReal_le_one]
  exact bousquet_tail_cases μ hFne hsep hB hzero hle hvar
    (fun _ hE0 x hx => by linarith [show (∫ y, S y ∂μm) + ε ≤ S x from hx])
    fun hb_pos hv_pos => (bousquet_bennett_tail μ hFne hsep hB hzero hb_pos hle hvar hv_pos hε)
      |>.trans (exp_neg_klFun_le_exp_bernstein hb_pos hv_pos hε)

/-- **Bousquet's sharp confidence-level deviation bound** for all `t ≥ 0`. -/
theorem bousquet_tail_exp_neg {t : ℝ} (hle : ∀ f ∈ F, ∀ z, f z ≤ b)
    (hvar : ∀ f ∈ F, ∫ z, f z ^ 2 ∂μ ≤ v0) (ht : 0 ≤ t) :
    let μm := Measure.pi fun _ : Fin m => μ
    let S : (Fin m → Z) → ℝ := fun x => ⨆ f : F, ∑ i : Fin m, f.val (x i)
    let v := 2 * b * (∫ y, S y ∂μm) + m * v0
    μm.real {x | (∫ y, S y ∂μm) + √(2 * v * t) + b * t / 3 < S x} ≤ exp (-t) := by
  intro μm S v
  exact bousquet_tail_cases μ hFne hsep hB hzero hle hvar
    (fun hb hE0 x hx => by
      linarith [show (∫ y, S y ∂μm) + √(2 * v * t) + b * t / 3 < S x from hx,
        sqrt_nonneg (2 * v * t), show 0 ≤ b * t / 3 by positivity])
    fun hb_pos hv_pos => (measureReal_mono (s₂ := {x | (∫ y, S y ∂μm) +
      (√(2 * v * t) + b * t / 3) ≤ S x}) fun _ hx => (add_assoc (∫ y, S y ∂μm) _ _ ▸
        Set.mem_ofPred.mp hx).le).trans <| (bousquet_bennett_tail μ hFne hsep hB hzero hb_pos hle
          hvar hv_pos (by positivity)).trans (exp_neg_klFun_le_exp_neg_of_sqrt_add hb_pos hv_pos ht)

end BousquetTailDecls

/-! ### Section 6: Bartlett-Bousquet-Mendelson (2005) Theorem 2.1 and Corollary 2.2 -/

section BBM2005

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

private theorem isPointwiseSeparable_union {F G : Set (Z → ℝ)}
    (hF : IsPointwiseSeparable F) (hG : IsPointwiseSeparable G) : IsPointwiseSeparable (F ∪ G) := by
  obtain ⟨hFm, F₀, hFsub, hFcnt, hFseq⟩ := isPointwiseSeparable_iff.mp hF
  obtain ⟨hGm, G₀, hGsub, hGcnt, hGseq⟩ := isPointwiseSeparable_iff.mp hG
  refine isPointwiseSeparable_iff.mpr ⟨fun f hf => hf.elim (hFm f) (hGm f), F₀ ∪ G₀,
    Set.union_subset_union hFsub hGsub, hFcnt.union hGcnt, fun f hf => hf.elim
      (fun hfF => (hFseq f hfF).imp fun _ h => ⟨fun n => Or.inl (h.1 n), h.2⟩)
      (fun hfG => (hGseq f hfG).imp fun _ h => ⟨fun n => Or.inr (h.1 n), h.2⟩)⟩

private theorem isPointwiseSeparable_center {F : Set (Z → ℝ)} (hsep : IsPointwiseSeparable F)
    {B : ℝ} (hB : ∀ f ∈ F, ∀ z, |f z| ≤ B) :
    IsPointwiseSeparable ((fun f z => ∫ w, f w ∂μ - f z) '' F) := by
  obtain ⟨hmeas, F₀, hsub, hcnt, hseq⟩ := isPointwiseSeparable_iff.mp hsep
  refine isPointwiseSeparable_iff.mpr ⟨fun _ ⟨f, hf, h⟩ => h ▸ measurable_const.sub (hmeas f hf),
    (fun f z => ∫ w, f w ∂μ - f z) '' F₀, Set.image_mono hsub, hcnt.image _, fun _ ⟨f, hf, h⟩ =>
      h ▸ (hseq f hf).elim fun u ⟨hu, ht⟩ => ⟨fun n z => ∫ w, u n w ∂μ - u n z,
        fun n => ⟨u n, hu n, rfl⟩, fun z => (tendsto_integral_of_dominated_convergence
          (fun _ => max B 0) (fun n => (hmeas (u n) (hsub (hu n))).aestronglyMeasurable)
          (integrable_const _) (fun n => Eventually.of_forall fun w => by
            simpa only [Real.norm_eq_abs] using (hB (u n) (hsub (hu n)) w).trans (le_max_left _ _))
          (Eventually.of_forall ht)).sub (ht z)⟩⟩

private theorem isPointwiseSeparable_sq {F : Set (Z → ℝ)} (hsep : IsPointwiseSeparable F) :
    IsPointwiseSeparable ((fun f z => f z ^ 2) '' F) := by
  obtain ⟨hmeas, F₀, hsub, hcnt, hseq⟩ := isPointwiseSeparable_iff.mp hsep
  exact isPointwiseSeparable_iff.mpr ⟨fun _ ⟨f, hf, h⟩ => h ▸ (hmeas f hf).pow_const 2,
    (fun f z => f z ^ 2) '' F₀, Set.image_mono hsub, hcnt.image _, fun _ ⟨f, hf, h⟩ =>
      h ▸ (hseq f hf).elim fun u ⟨hu, ht⟩ =>
        ⟨fun n z => u n z ^ 2, fun n => ⟨u n, hu n, rfl⟩, fun z => (ht z).pow 2⟩⟩

private theorem variance_le_second_moment {f : Z → ℝ} {B : ℝ} (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) : ∫ z, (f z - ∫ w, f w ∂μ) ^ 2 ∂μ ≤ ∫ z, f z ^ 2 ∂μ := by
  set E := ∫ w, f w ∂μ
  have hsub : Integrable (fun z => f z ^ 2 - 2 * E * f z) μ :=
    (int_sq hf hB).sub ((int_of_abs hf hB).const_mul (2 * E))
  simp_rw [show ∀ z, (f z - E) ^ 2 = f z ^ 2 - 2 * E * f z + E ^ 2 from fun _ => by ring]
  rw [integral_add hsub (integrable_const _), integral_sub (int_sq hf hB)
    ((int_of_abs hf hB).const_mul _), integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul]
  nlinarith [sq_nonneg E]

omit [IsProbabilityMeasure μ] in
private theorem sum_center_eq {m : ℕ} (hm : 0 < m) (f : Z → ℝ) (S : Fin m → Z) :
    ∑ i : Fin m, (∫ w, f w ∂μ - f (S i)) = m * (∫ w, f w ∂μ - 𝔼 i, f (S i)) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  field_simp [hmR]

private theorem centered_Icc_props {f : Z → ℝ} {a b v0 : ℝ} (hf : Measurable f)
    (hIcc : ∀ z, f z ∈ Set.Icc a b) (hvar : ∫ z, (f z - ∫ w, f w ∂μ) ^ 2 ∂μ ≤ v0) :
    (∀ z, |∫ w, f w ∂μ - f z| ≤ b - a) ∧ (∫ z, (∫ w, f w ∂μ - f z) ∂μ = 0) ∧
      (∫ z, (∫ w, f w ∂μ - f z) ^ 2 ∂μ ≤ v0) := by
  have hEf := integral_mem_Icc (μ := μ) hf hIcc
  refine ⟨fun z => abs_le.mpr ⟨by linarith [hEf.1, (hIcc z).2], by linarith [hEf.2, (hIcc z).1]⟩,
    ?_, by simpa only [show ∀ x y : ℝ, (x - y) ^ 2 = (y - x) ^ 2 from fun _ _ => by ring]
      using hvar⟩
  rw [integral_sub (integrable_const _) (int_of_Icc hf hIcc)]
  simp

private theorem bddAbove_sub_expect {m : ℕ} (hm : 0 < m) {F : Set (Z → ℝ)}
    (hsep : IsPointwiseSeparable F) {a b : ℝ} (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc a b)
    (S : Fin m → Z) : BddAbove (Set.range fun f : F => ∫ z, f.val z ∂μ - 𝔼 i, f.val (S i)) :=
  ⟨b - a, fun _ ⟨f, hf⟩ => hf ▸ by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    linarith [(integral_mem_Icc (μ := μ) (hsep.measurable f.property) (hF _ f.property)).2,
      Finset.le_expect Finset.univ_nonempty fun i _ => (hF _ f.property (S i)).1]⟩

private theorem bbm_expect_of_centered_class {m : ℕ} (hm : 0 < m) {G : Set (Z → ℝ)}
    (hGne : G.Nonempty) (hGsep : IsPointwiseSeparable G) {B v0 α t : ℝ} (hB0 : 0 ≤ B)
    (hG_bd : ∀ g ∈ G, ∀ z, |g z| ≤ B) (hG_zero : ∀ g ∈ G, ∫ z, g z ∂μ = 0) (hv0 : 0 ≤ v0)
    (hG_var : ∀ g ∈ G, ∫ z, g z ^ 2 ∂μ ≤ v0) (hα : 0 < α) (ht : 0 ≤ t)
    {Zavg : (Fin m → Z) → ℝ}
    (hS_eq : ∀ S : Fin m → Z, (⨆ g : G, ∑ i : Fin m, g.val (S i)) = m * Zavg S) :
    let μm := Measure.pi fun _ : Fin m => μ
    μm.real {S | (1 + α) * (∫ T, Zavg T ∂μm) + √(2 * v0 * t / m) +
      B * (1 / 3 + 1 / α) * t / m < Zavg S} ≤ exp (-t) := by
  intro μm
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let Ssum : (Fin m → Z) → ℝ := fun S => ⨆ g : G, ∑ i : Fin m, g.val (S i)
  have hES_eq : ∫ T, Ssum T ∂μm = m * ∫ T, Zavg T ∂μm :=
    (integral_congr_ae (Eventually.of_forall hS_eq)).trans (integral_const_mul _ _)
  have hEZ_nn : 0 ≤ ∫ T, Zavg T ∂μm := nonneg_of_mul_nonneg_right
    (hES_eq ▸ integral_ciSup_sum_nonneg (m := m) μ hGsep hG_bd hG_zero) hmR
  refine (measureReal_mono fun S hS => ?_).trans (bousquet_tail_exp_neg μ hGne hGsep hG_bd hG_zero
    (fun g hg z => (le_abs_self _).trans (hG_bd g hg z)) hG_var ht)
  set E := ∫ T, Zavg T ∂μm
  have hsq : √(2 * (2 * B * (m * E) + m * v0) * t) ≤ √(2 * m * v0 * t) + √(4 * B * m * E * t) :=
    sqrt_le_iff.mpr ⟨by positivity, by
      nlinarith [sq_sqrt (by positivity : 0 ≤ 2 * m * v0 * t),
        sq_sqrt (by positivity : 0 ≤ 4 * B * m * E * t),
        sqrt_nonneg (2 * m * v0 * t), sqrt_nonneg (4 * B * m * E * t)]⟩
  have h1 : √(2 * m * v0 * t) = m * √(2 * v0 * t / m) := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, sq_sqrt (by positivity)]
    field_simp [hmR.ne']
  have h2 : √(4 * B * m * E * t) ≤ α * (m * E) + B * t / α := sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [sq_nonneg (α * (m * E) - B * t / α),
      show 4 * (α * (m * E)) * (B * t / α) = 4 * B * m * E * t by field_simp [hα.ne']]⟩
  change (∫ T, Ssum T ∂μm) + √(2 * (2 * B * (∫ T, Ssum T ∂μm) + m * v0) * t) + B * t / 3 < Ssum S
  rw [hES_eq, show Ssum S = m * Zavg S from hS_eq S]
  nlinarith [mul_lt_mul_of_pos_left hS hmR, show B * t / 3 + B * t / α =
    m * (B * (1 / 3 + 1 / α) * t / m) by field_simp [hα.ne', hmR.ne']]

section BBMThm21

variable {m : ℕ} (hm : 0 < m) {F : Set (Z → ℝ)} (hsep : IsPointwiseSeparable F) {a b v0 α t : ℝ}
  (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc a b)
  (hvar : ∀ f ∈ F, ∫ z, (f z - ∫ w, f w ∂μ) ^ 2 ∂μ ≤ v0) (hα : 0 < α) (ht : 0 ≤ t)
include hm hsep hF hvar hα ht

/-- **Bartlett-Bousquet-Mendelson (2005), Theorem 2.1 (expectation form)**
(`arXiv:math/0508275`, p. 8). -/
theorem bbm_theorem_2_1_expect (hFne : F.Nonempty) :
    let μm := Measure.pi fun _ : Fin m => μ
    let Zavg : (Fin m → Z) → ℝ := fun S => ⨆ f : F, (∫ z, f.val z ∂μ - 𝔼 i, f.val (S i))
    μm.real {S | (1 + α) * (∫ T, Zavg T ∂μm) + √(2 * v0 * t / m) +
      (b - a) * (1 / 3 + 1 / α) * t / m < Zavg S} ≤ exp (-t) := by
  intro μm Zavg
  obtain ⟨f₁, hf₁⟩ := hFne
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let G : Set (Z → ℝ) := (fun f z => ∫ w, f w ∂μ - f z) '' F
  have hGne : G.Nonempty := ⟨_, f₁, hf₁, rfl⟩
  have hcp := fun f hf => centered_Icc_props μ (hsep.measurable hf) (hF f hf) (hvar f hf)
  have hG_bd : ∀ g ∈ G, ∀ z, |g z| ≤ b - a := fun _ ⟨f, hf, h⟩ => h ▸ (hcp f hf).1
  refine bbm_expect_of_centered_class μ hm hGne (isPointwiseSeparable_center μ hsep
      fun f hf z => abs_le_max_abs_abs (hF f hf z).1 (hF f hf z).2)
    (sub_nonneg.mpr ((hF f₁ hf₁ z₀).1.trans (hF f₁ hf₁ z₀).2)) hG_bd
    (fun _ ⟨f, hf, h⟩ => h ▸ (hcp f hf).2.1) ((integral_nonneg fun _ => sq_nonneg _).trans
      (hvar f₁ hf₁)) (fun _ ⟨f, hf, h⟩ => h ▸ (hcp f hf).2.2) hα ht fun S => ?_
  have : Nonempty F := ⟨⟨f₁, hf₁⟩⟩
  have : Nonempty G := hGne.to_subtype
  exact le_antisymm (ciSup_le fun ⟨_, f, hf, h⟩ => h ▸ (sum_center_eq μ hm f S).symm ▸
      mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_sub_expect μ hm hsep hF S) ⟨f, hf⟩) hmR.le)
    ((le_div_iff₀' hmR).mp <| ciSup_le fun f => (le_div_iff₀' hmR).mpr <|
      (sum_center_eq μ hm f.val S) ▸ le_ciSup ⟨m * max (b - a) 0, fun _ ⟨(g : G), hg⟩ => hg ▸
        (le_abs_self _).trans (abs_sum_fin_le fun i => hG_bd _ g.property (S i))⟩
        ⟨_, f.val, f.property, rfl⟩)

/-- **Bartlett-Bousquet-Mendelson (2005), Theorem 2.1 (Rademacher form)**
(`arXiv:math/0508275`, p. 8). -/
theorem bbm_theorem_2_1_rademacher :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ f ∈ F, 2 * (1 + α) * measureRademacherComplexity μ F m + √(2 * v0 * t / m) +
        (b - a) * (1 / 3 + 1 / α) * t / m < ∫ z, f z ∂μ - 𝔼 i, f (S i)} ≤ exp (-t) := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp [(exp_pos _).le]
  have hsym := integral_ciSup_sub_expect_le_two_mul_measureRademacherComplexity μ hm hsep
    fun f hf z => abs_le_max_abs_abs (hF f hf z).1 (hF f hf z).2
  refine (measureReal_mono ?_).trans (bbm_theorem_2_1_expect μ hm hsep hF hvar hα ht hFne)
  rintro S ⟨f, hf, hlt⟩
  have hsup := le_ciSup (bddAbove_sub_expect μ hm hsep hF S) ⟨f, hf⟩
  change (1 + α) * _ + _ + _ < _
  nlinarith [hsym]

/-- **Bartlett-Bousquet-Mendelson (2005), Theorem 2.1 (reversed Rademacher form)**. -/
theorem bbm_theorem_2_1_rademacher_emp_sub :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ f ∈ F, 2 * (1 + α) * measureRademacherComplexity μ F m + √(2 * v0 * t / m) +
        (b - a) * (1 / 3 + 1 / α) * t / m < 𝔼 i, f (S i) - ∫ z, f z ∂μ} ≤ exp (-t) := by
  have hneg := bbm_theorem_2_1_rademacher μ hm hsep.neg (a := -b) (b := -a) (v0 := v0)
    (fun _ ⟨f, hf, h⟩ z => h ▸ ⟨neg_le_neg (hF f hf z).2, neg_le_neg (hF f hf z).1⟩)
    (fun _ ⟨f, hf, h⟩ => h ▸ by
      simpa only [show (fun z => (-f z - ∫ w, -f w ∂μ) ^ 2) = fun z => (f z - ∫ w, f w ∂μ) ^ 2 from
        funext fun _ => (congrArg (fun a => (-f _ - a) ^ 2) (integral_neg f)).trans (by ring)]
        using hvar f hf) hα ht
  rw [measureRademacherComplexity_neg, neg_sub_neg] at hneg
  refine (measureReal_mono ?_).trans hneg
  rintro S ⟨f, hf, hlt⟩
  refine ⟨fun z => -f z, ⟨f, hf, rfl⟩, ?_⟩
  rw [integral_neg, Finset.expect_neg_distrib]
  linarith

/-- **Bartlett-Bousquet-Mendelson (2005), Theorem 2.1 (symmetrized expectation form)**. -/
theorem bbm_theorem_2_1_symmetrized_expect (hFne : F.Nonempty) :
    let μm := Measure.pi fun _ : Fin m => μ
    let Zsym : (Fin m → Z) → ℝ := fun S => ⨆ f : F, |∫ z, f.val z ∂μ - 𝔼 i, f.val (S i)|
    μm.real {S | (1 + α) * (∫ T, Zsym T ∂μm) + √(2 * v0 * t / m) +
      (b - a) * (1 / 3 + 1 / α) * t / m < Zsym S} ≤ exp (-t) := by
  intro μm Zsym
  obtain ⟨f₁, hf₁⟩ := hFne
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let Gpos : Set (Z → ℝ) := (fun f z => ∫ w, f w ∂μ - f z) '' F
  let G : Set (Z → ℝ) := Gpos ∪ ((fun g z => -g z) '' Gpos)
  have hGpos_sep := isPointwiseSeparable_center μ hsep
    fun f hf z => abs_le_max_abs_abs (hF f hf z).1 (hF f hf z).2
  have hGne : G.Nonempty := ⟨_, Or.inl ⟨f₁, hf₁, rfl⟩⟩
  have hcp := fun f hf => centered_Icc_props μ (hsep.measurable hf) (hF f hf) (hvar f hf)
  have hG_bd : ∀ g ∈ G, ∀ z, |g z| ≤ b - a := fun _ hg z => hg.elim
    (fun ⟨f, hf, h⟩ => h ▸ (hcp f hf).1 z)
    fun ⟨_, ⟨f, hf, rfl⟩, h⟩ => h ▸ by simpa only [abs_neg] using (hcp f hf).1 z
  have hG_zero : ∀ g ∈ G, ∫ z, g z ∂μ = 0 := fun _ hg => hg.elim
    (fun ⟨f, hf, h⟩ => h ▸ (hcp f hf).2.1)
    fun ⟨_, ⟨f, hf, rfl⟩, h⟩ => h ▸ by rw [integral_neg, (hcp f hf).2.1, neg_zero]
  refine bbm_expect_of_centered_class μ hm hGne (isPointwiseSeparable_union hGpos_sep hGpos_sep.neg)
    (sub_nonneg.mpr ((hF f₁ hf₁ z₀).1.trans (hF f₁ hf₁ z₀).2)) hG_bd hG_zero
    ((integral_nonneg fun _ => sq_nonneg _).trans (hvar f₁ hf₁))
    (fun _ hg => hg.elim (fun ⟨f, hf, h⟩ => h ▸ (hcp f hf).2.2) fun ⟨_, ⟨f, hf, rfl⟩, h⟩ => h ▸ by
      simpa only [neg_sq] using (hcp f hf).2.2) hα ht fun S => ?_
  have : Nonempty F := ⟨⟨f₁, hf₁⟩⟩
  have : Nonempty G := hGne.to_subtype
  have hbdd_G : BddAbove (Set.range fun g : G => ∑ i : Fin m, g.val (S i)) :=
    ⟨m * max (b - a) 0, fun _ ⟨g, hg⟩ => hg ▸ (le_abs_self _).trans
      (abs_sum_fin_le fun i => hG_bd _ g.property (S i))⟩
  have hbdd_F : BddAbove (Set.range fun f : F => |∫ z, f.val z ∂μ - 𝔼 i, f.val (S i)|) :=
    ⟨b - a, fun _ ⟨f, hf⟩ => hf ▸ by
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      exact abs_le.mpr ⟨by linarith [(integral_mem_Icc (μ := μ) (hsep.measurable f.property)
          (hF _ f.property)).1, (Finset.expect_le Finset.univ_nonempty fun i _ =>
          (hF _ f.property (S i)).2)], by linarith [(integral_mem_Icc (μ := μ)
          (hsep.measurable f.property) (hF _ f.property)).2, (Finset.le_expect Finset.univ_nonempty
          fun i _ => (hF _ f.property (S i)).1)]⟩⟩
  refine le_antisymm (ciSup_le ?_) ((le_div_iff₀' hmR).mp <| ciSup_le fun f =>
    (le_div_iff₀' hmR).mpr ?_)
  · rintro ⟨_, ⟨f, hf, rfl⟩ | ⟨_, ⟨f, hf, rfl⟩, rfl⟩⟩
    · exact (sum_center_eq μ hm f S).symm ▸ mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (le_ciSup hbdd_F ⟨f, hf⟩)) hmR.le
    · rw [Finset.sum_neg_distrib, sum_center_eq μ hm f S, ← mul_neg]
      exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (le_ciSup hbdd_F ⟨f, hf⟩)) hmR.le
  · rcases le_or_gt 0 (∫ z, f.val z ∂μ - 𝔼 i, f.val (S i)) with hnn | hneg
    · rw [abs_of_nonneg hnn, ← sum_center_eq μ hm f.val S]
      exact le_ciSup hbdd_G ⟨_, Or.inl ⟨f.val, f.property, rfl⟩⟩
    · rw [abs_of_neg hneg, mul_neg, ← sum_center_eq μ hm f.val S, ← Finset.sum_neg_distrib]
      exact le_ciSup hbdd_G ⟨_, Or.inr ⟨_, ⟨f.val, f.property, rfl⟩, rfl⟩⟩

/-- **Bartlett-Bousquet-Mendelson (2005), Theorem 2.1 (two-sided Rademacher form)**. -/
theorem bbm_theorem_2_1_symmetrized_rademacher :
    (Measure.pi fun _ : Fin m => μ).real
      {S | ∃ f ∈ F, 2 * (1 + α) * measureRademacherComplexity μ F m + √(2 * v0 * t / m) +
        (b - a) * (1 / 3 + 1 / α) * t / m < |∫ z, f z ∂μ - 𝔼 i, f (S i)|} ≤ 2 * exp (-t) := by
  set Bnd := 2 * (1 + α) * measureRademacherComplexity μ F m + √(2 * v0 * t / m) +
    (b - a) * (1 / 3 + 1 / α) * t / m
  have hsub : {S : Fin m → Z | ∃ f ∈ F, Bnd < |∫ z, f z ∂μ - 𝔼 i, f (S i)|} ⊆
      {S | ∃ f ∈ F, Bnd < ∫ z, f z ∂μ - 𝔼 i, f (S i)} ∪
      {S | ∃ f ∈ F, Bnd < 𝔼 i, f (S i) - ∫ z, f z ∂μ} := fun _ ⟨f, hf, hlt⟩ =>
    (lt_abs.mp hlt).elim (fun hp => Or.inl ⟨f, hf, hp⟩) fun hn => Or.inr ⟨f, hf, by linarith⟩
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by
    linarith [bbm_theorem_2_1_rademacher μ hm hsep hF hvar hα ht,
      bbm_theorem_2_1_rademacher_emp_sub μ hm hsep hF hvar hα ht])

end BBMThm21

/-- **Bartlett-Bousquet-Mendelson (2005), Corollary 2.2** (`arXiv:math/0508275`, p. 8). -/
theorem bbm_corollary_2_2 {m : ℕ} (hm : 0 < m) {F : Set (Z → ℝ)} (hsep : IsPointwiseSeparable F)
    {b r t : ℝ} (ht : 0 ≤ t) (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-b) b)
    (hvar : ∀ f ∈ F, ∫ z, f z ^ 2 ∂μ ≤ r)
    (hr : 10 * b * measureRademacherComplexity μ F m + 11 * b ^ 2 * t / m ≤ r) :
    (Measure.pi fun _ : Fin m => μ).real {S | ∃ f ∈ F, 2 * r < 𝔼 i, f (S i) ^ 2} ≤ exp (-t) := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨f₁, hf₁⟩
  · simp [(exp_pos _).le]
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hb : 0 ≤ b := by linarith [(hF f₁ hf₁ z₀).1, (hF f₁ hf₁ z₀).2]
  have hr0 : 0 ≤ r := (integral_nonneg fun _ => sq_nonneg _).trans (hvar f₁ hf₁)
  let G : Set (Z → ℝ) := (fun f z => f z ^ 2) '' F
  have hG_Icc : ∀ g ∈ G, ∀ z, g z ∈ Set.Icc 0 (b ^ 2) := fun _ ⟨f, hf, h⟩ z => h ▸
    ⟨sq_nonneg _, sq_le_sq.mpr ((abs_le.mpr (hF f hf z)).trans_eq (abs_of_nonneg hb).symm)⟩
  have hG_var : ∀ g ∈ G, ∫ z, (g z - ∫ w, g w ∂μ) ^ 2 ∂μ ≤ b ^ 2 * r := fun _ ⟨f, hf, h⟩ => h ▸
    let hf2 := (hsep.measurable hf).pow_const 2
    have hbd2 (z) : |f z ^ 2| ≤ b ^ 2 :=
      (abs_of_nonneg (sq_nonneg _)).trans_le (hG_Icc _ ⟨f, hf, rfl⟩ z).2
    (variance_le_second_moment μ hf2 hbd2).trans <| (integral_mono (int_sq hf2 hbd2)
      ((int_of_Icc hf2 (hG_Icc _ ⟨f, hf, rfl⟩)).const_mul _) fun z => (sq (f z ^ 2)).symm ▸
        mul_le_mul_of_nonneg_right (hG_Icc _ ⟨f, hf, rfl⟩ z).2 (sq_nonneg _)).trans <|
      (integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hvar f hf) (sq_nonneg b))
  let c u := max (-b) (min b u)
  have hrad_G : measureRademacherComplexity μ G m ≤ 2 * b * measureRademacherComplexity μ F m := by
    have hcon := measureRademacherComplexity_image_comp_le_of_map μ hsep
      (fun f hf z => abs_le.mpr (hF f hf z)) measurable_id (φ := fun _ u => c u ^ 2)
      (K := ⟨2 * b, by positivity⟩) (fun _ => LipschitzWith.of_dist_le_mul fun x y => by
        have h1 := abs_max_sub_max_le_max (-b) (min b x) (-b) (min b y)
        have h2 := abs_min_sub_min_le_max b x b y
        simp only [sub_self, abs_zero, max_eq_right (abs_nonneg (_ : ℝ))] at h1 h2
        have hcb (u : ℝ) : |c u| ≤ b :=
          abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        rw [Real.dist_eq, Real.dist_eq, sq_sub_sq, abs_mul]
        change |c x + c y| * |c x - c y| ≤ (2 * b) * |x - y|
        exact (mul_le_mul (abs_add_le _ _) (h1.trans h2) (abs_nonneg _) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith [hcb x, hcb y]) (abs_nonneg _))) m
    rw [Measure.map_id] at hcon
    rwa [show G = (fun f z => c (f z) ^ 2) '' F from Set.image_congr fun f hf => funext fun z => by
      simp [c, min_eq_right (hF f hf z).2, max_eq_right (hF f hf z).1]]
  refine (measureReal_mono ?_).trans (bbm_theorem_2_1_rademacher_emp_sub μ hm
    (isPointwiseSeparable_sq hsep) hG_Icc hG_var (α := 1 / 4) (by norm_num) ht)
  rintro S ⟨f, hf, hlt⟩
  refine ⟨fun z => f z ^ 2, ⟨f, hf, rfl⟩, ?_⟩
  have ham : √(2 * (b ^ 2 * r) * t / m) ≤ r / 2 + b ^ 2 * t / m := sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith [sq_nonneg (r / 2 - b ^ 2 * t / m), show (r / 2 + b ^ 2 * t / m) ^ 2 -
      2 * (b ^ 2 * r) * t / m = (r / 2 - b ^ 2 * t / m) ^ 2 by ring]⟩
  linarith [hvar f hf, show 0 ≤ b ^ 2 * t / m by positivity,
    show (b ^ 2 - 0) * (1 / 3 + 1 / (1 / 4 : ℝ)) * t / m = 13 / 3 * (b ^ 2 * t / m) by ring,
    show 11 * b ^ 2 * t / m = 11 * (b ^ 2 * t / m) by ring]

end BBM2005

/-! ### Section 7: Concrete sanity and automation witnesses -/

-- Single-function (`|F| = 1`) sanity witness: matches single-function Bennett and Bernstein tails.
private example {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    {m : ℕ} {f : Z → ℝ} {B b v0 ε : ℝ} (hf : Measurable f) (hB : ∀ z, |f z| ≤ B)
    (hzero : ∫ z, f z ∂μ = 0) (hb : 0 < b) (hle : ∀ z, f z ≤ b)
    (hvar : ∫ z, f z ^ 2 ∂μ ≤ v0) (hv : 0 < m * v0) (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin m => μ).real {x | ε ≤ ∑ i : Fin m, f (x i)} ≤
        exp (-(m * v0 / b ^ 2) * klFun (1 + b * ε / (m * v0))) ∧
      (Measure.pi fun _ : Fin m => μ).real {x | ε ≤ ∑ i : Fin m, f (x i)} ≤
        exp (-ε ^ 2 / (2 * (m * v0 + b * ε / 3))) := by
  have hsep := Cslib.MachineLearning.isPointwiseSeparable_singleton hf
  have hS (x : Fin m → Z) :
      (⨆ g : ({f} : Set (Z → ℝ)), ∑ i : Fin m, g.val (x i)) = ∑ i : Fin m, f (x i) := ciSup_unique
  have hE0 : ∫ y : Fin m → Z, (∑ i : Fin m, f (y i)) ∂Measure.pi (fun _ => μ) = 0 :=
    (integral_finsetSum _ fun i _ =>
      (measurePreserving_eval (fun _ : Fin m => μ) i).integrable_comp_of_integrable
        (int_of_abs hf hB)).trans <| Finset.sum_eq_zero fun i _ =>
      (integral_comp_mp (measurePreserving_eval (fun _ : Fin m => μ) i)
        hf.aestronglyMeasurable).trans hzero
  have h1 := bousquet_bennett_tail (m := m) μ (Set.singleton_nonempty f) hsep (fun _ h => h ▸ hB)
    (fun _ h => h ▸ hzero) hb (fun _ h => h ▸ hle) (fun _ h => h ▸ hvar)
    (by simpa only [hS, hE0, mul_zero, zero_add] using hv) hε
  have h2 := bousquet_bernstein_tail (m := m) μ (Set.singleton_nonempty f) hsep (fun _ h => h ▸ hB)
    (fun _ h => h ▸ hzero) (fun _ h => h ▸ hle) (fun _ h => h ▸ hvar) hε
  exact ⟨by simpa only [hS, hE0, zero_add, mul_zero] using h1,
    by simpa only [hS, hE0, zero_add, mul_zero] using h2⟩

-- Automation witness: Tier 1 (`ent_zero`, `ent_zero_measure`, `ent_dirac`) & Tier 3 `grind` rules.
private example (μ : Measure ℝ) (a y : ℝ) (hy : 0 ≤ y) (g : ℝ → ℝ) :
    ent μ (fun _ => 0) = 0 ∧ ent (0 : Measure ℝ) g = 0 ∧ ent (Measure.dirac a) g = 0 ∧
      y ≤ klFun (1 + √(2 * y) + y / 3) := by
  grind

end Cslib.Probability
