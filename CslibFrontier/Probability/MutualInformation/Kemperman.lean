/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation.Measure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import CslibFrontier.Probability.MutualInformation.Projection
import CslibFrontier.Probability.Divergence.LowerSemicontinuity
import CslibFrontier.Probability.Divergence.Mixture
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Complete
import CslibFrontier.Probability.Pinsker

/-!
# Optimal output without an optimal input

Use a sequence of nearly optimal inputs. Testing two of them against their
midpoint and using Pinsker's inequality shows that the outputs are uniformly
Cauchy on events. Perturbing each input towards an arbitrary competitor by
a vanishing weight larger than its optimality gap identifies the limit.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Theorem 5.9, pp. 97–99.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountableOrCountablyGenerated X Y]
  (κ : Kernel X Y) [IsMarkovKernel κ] {S : Set (Measure X)}
  (hS : Convex ℝ≥0∞ S) (hp : ∀ P ∈ S, IsProbabilityMeasure P)
  {C : ℝ≥0∞} (hc : C ≠ ⊤)
  (hu : ∀ P ∈ S, measureMutualInfo (P ⊗ₘ κ) ≤ C)

include hS hp hc hu

private lemma perturbation_bound {P Q : Measure X} (hP : P ∈ S) (hQ : Q ∈ S)
    {a b r : ℝ≥0∞} (ha : a ≠ 0) (hab : a + b = 1)
    (hg : C ≤ measureMutualInfo (P ⊗ₘ κ) + a * r) :
    (∫⁻ x, klDiv (κ x) (κ ∘ₘ (a • Q + b • P)) ∂Q) ≤ C + r := by
  have := hp P hP
  have hM := hS hQ hP zero_le zero_le hab
  have := hp _ hM
  let M := κ ∘ₘ (a • Q + b • P)
  let d := fun x => klDiv (κ x) M
  have he := lintegral_klDiv_eq_measureMutualInfo_add (a • Q + b • P) M κ
  rw [show klDiv (κ ∘ₘ (a • Q + b • P)) M = 0 from klDiv_self M, add_zero,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    smul_eq_mul, smul_eq_mul, lintegral_klDiv_eq_measureMutualInfo_add P] at he
  have hb : b ≤ 1 := le_add_self.trans_eq hab
  have ht : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq hab)
  apply (ENNReal.mul_le_mul_iff_right ha ht).mp
  apply (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top hb) hc)).mp
  calc
    _ ≤ a * (∫⁻ x, d x ∂Q) + b * (measureMutualInfo (P ⊗ₘ κ) + a * r) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hg zero_le)
    _ ≤ C + a * r := by
      rw [mul_add, ← add_assoc]
      exact add_le_add ((add_le_add le_rfl (mul_le_mul_of_nonneg_left le_self_add zero_le)).trans
        (he.le.trans (hu _ hM))) (mul_le_of_le_one_left' hb)
    _ = _ := by rw [mul_add, add_right_comm, ← add_mul, hab, one_mul]

private lemma uniformCauchySeqOn_output (P : ℕ → S)
    (hg : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      C ≤ measureMutualInfo ((P n).val ⊗ₘ κ) + ENNReal.ofReal δ) :
    UniformCauchySeqOn (fun n => (κ ∘ₘ (P n).val).real) atTop {s | MeasurableSet s} := by
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
  let δ := (ε / 4) ^ 2
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hg δ hd)
  let a : ℝ≥0∞ := 1 / 2
  have ha : a + a = 1 := ENNReal.add_halves 1
  let M := fun i j => κ ∘ₘ (a • (P i).val + a • (P j).val)
  refine ⟨N, fun m hm n hn s hs => ?_⟩
  have half (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) :
      dist ((κ ∘ₘ (P i).val).real s) ((M i j).real s) < ε / 2 := by
    have := hp _ (P i).property
    have := hp _ (hS (P i).property (P j).property zero_le zero_le ha)
    let r := ENNReal.ofReal δ + ENNReal.ofReal δ
    have h : a * r = ENNReal.ofReal δ := by
      unfold r; rw [mul_add, ← add_mul, ha, one_mul]
    have hb := perturbation_bound κ hS hp hc hu (P j).property (P i).property
      (a := a) (r := r) (by intro he; simp [he] at ha) ha (by rw [h]; exact hN j hj)
    rw [lintegral_klDiv_eq_measureMutualInfo_add] at hb
    have hk : klDiv (κ ∘ₘ (P i).val) (M i j) ≤ ENNReal.ofReal δ + r := by
      apply (ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top hc (hu _ (P i).property))).mp
      rw [← add_assoc]
      exact hb.trans (add_le_add (hN i hi) le_rfl)
    unfold r at hk
    rw [← ENNReal.ofReal_add hd.le hd.le,
      ← ENNReal.ofReal_add hd.le (by positivity)] at hk
    rw [Real.dist_eq]
    refine (abs_measureReal_sub_le_sqrt_of_klDiv_le hs hk).trans_lt
      ((Real.sqrt_lt' (by positivity)).2 ?_)
    unfold δ
    nlinarith
  have hmn : M m n = M n m := by unfold M; rw [add_comm]
  have h₁ := half m n hm hn
  rw [hmn] at h₁
  exact lt_of_le_of_lt (dist_triangle_right _ _ ((M n m).real s))
    ((add_lt_add h₁ (half n m hn hm)).trans_eq (add_halves ε))

omit hS hc hu in
private lemma iSup_info_le (R : ProbabilityMeasure Y) :
    (⨆ P : S, measureMutualInfo (P.val ⊗ₘ κ)) ≤ ⨆ P : S, ∫⁻ x, klDiv (κ x) R ∂P.val := by
  exact iSup_mono fun Q => by
    have := hp _ Q.property
    rw [lintegral_klDiv_eq_measureMutualInfo_add]
    exact le_self_add

omit hu in
/-- Kemperman's theorem (5.6)–(5.7). For a nonempty convex family of inputs of
finite capacity there is exactly one output law at which the worst mean
divergence equals capacity. We assume countable input or countably generated
output for measurability of kernel divergence. -/
theorem existsUnique_capacityOutput (hne : S.Nonempty)
    (he : C = ⨆ P : S, measureMutualInfo (P.val ⊗ₘ κ)) :
    ∃! R : ProbabilityMeasure Y, (⨆ P : S, ∫⁻ x, klDiv (κ x) R ∂P.val) = C := by
  have hu : ∀ P ∈ S, measureMutualInfo (P ⊗ₘ κ) ≤ C :=
    fun P hP =>
      (le_iSup (fun Q : S => measureMutualInfo (Q.val ⊗ₘ κ)) ⟨P, hP⟩).trans_eq he.symm
  have := hne.to_subtype
  let t := fun n : ℕ => (1 / 2 : ℝ) ^ n
  let w := fun n => ENNReal.ofReal (t n)
  have ht (n : ℕ) : t n ∈ Ioc (0 : ℝ) 1 :=
    ⟨by unfold t; positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have h₀ : Tendsto t atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hw : Tendsto w atTop (𝓝 0) := by simpa [w] using ENNReal.tendsto_ofReal h₀
  have hgap : Tendsto (fun n => w n * w n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_mul (Or.inr ENNReal.zero_ne_top)
      (Or.inr ENNReal.zero_ne_top)).comp (hw.prodMk_nhds hw)
  have near (n : ℕ) : ∃ P : S, C ≤ measureMutualInfo (P.val ⊗ₘ κ) + w n * w n := by
    have hw' : 0 < w n := ENNReal.ofReal_pos.mpr (ht n).1
    have h := ENNReal.add_lt_add_left hc (pos_iff_ne_zero.mpr (mul_ne_zero hw'.ne' hw'.ne'))
    rw [add_zero, he, ENNReal.iSup_add, lt_iSup_iff] at h
    obtain ⟨P, hP⟩ := h
    exact ⟨P, he.le.trans hP.le⟩
  choose P hP using near
  have hprob (n : ℕ) := hp _ (P n).property
  have hprob' (n : ℕ) : IsProbabilityMeasure (κ ∘ₘ (P n).val) := inferInstance
  obtain ⟨R, hR⟩ := ForMathlib.MeasureTheory.exists_probabilityMeasure_of_uniformCauchySeqOn
    (fun n => κ ∘ₘ (P n).val) (uniformCauchySeqOn_output κ hS hp hc hu P fun δ hd => by
      filter_upwards [hgap.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hd))] with n hn
      exact (hP n).trans (add_le_add le_rfl hn.le))
  have hlim (s : Set Y) (hs : MeasurableSet s) :
      Tendsto (fun n => (κ ∘ₘ (P n).val) s) atTop (𝓝 ((R : Measure Y) s)) := by
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.tendsto_ofReal (hR.tendsto_at hs)
  refine ⟨R, le_antisymm (iSup_le fun Q => ?_) ?_, fun T hT => ?_⟩
  · have := hp _ Q.property
    let b := fun n => ENNReal.ofReal (1 - t n)
    have hab (n : ℕ) : w n + b n = 1 := by
      unfold w b
      rw [← ENNReal.ofReal_add (ht n).1.le (sub_nonneg.mpr (ht n).2)]
      simp
    let q : ℕ → ProbabilityMeasure Y := fun n =>
      have := hp _ (hS Q.property (P n).property zero_le zero_le (hab n))
      ⟨κ ∘ₘ (w n • Q.val + b n • (P n).val), inferInstance⟩
    have bound (n : ℕ) : (∫⁻ x, klDiv (κ x) (q n) ∂Q.val) ≤ C + w n :=
      perturbation_bound κ hS hp hc hu (P n).property Q.property
        (ENNReal.ofReal_pos.mpr (ht n).1).ne' (hab n) (hP n)
    have hout (s : Set Y) (hs : MeasurableSet s) :
        Tendsto (fun n => (q n : Measure Y) s) atTop (𝓝 ((R : Measure Y) s)) := by
      have hb : Tendsto b atTop (𝓝 1) := by
        simpa [b] using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1 : ℝ))).sub h₀)
      have hi :=
        (ENNReal.continuous_mul_const (measure_ne_top (κ ∘ₘ Q.val) s)).continuousAt.tendsto.comp hw
      have hj := (ENNReal.tendsto_mul (Or.inl one_ne_zero) (Or.inr ENNReal.one_ne_top)).comp
        (hb.prodMk_nhds (hlim s hs))
      simpa [q, Measure.comp_add, Measure.comp_smul, Function.comp_def] using hi.add hj
    refine le_trans (b := ∫⁻ x, liminf (fun n => klDiv (κ x) (q n)) atTop ∂Q.val)
      (lintegral_mono fun x => ?_) ?_
    · exact klDiv_le_liminf_of_setwise (P := ⟨κ x, inferInstance⟩)
        (Q := R) (p := fun _ => ⟨κ x, inferInstance⟩) (q := q)
        (fun _ _ => tendsto_const_nhds) hout
    have hcw : Tendsto (fun n => C + w n) atTop (𝓝 C) := by
      simpa using (tendsto_const_nhds (x := C)).add hw
    exact (lintegral_liminf_le (f := fun n x => klDiv (κ x) (q n)) fun n =>
      measurable_klDiv_kernel κ (Kernel.const X (q n))).trans
        ((liminf_le_liminf (Eventually.of_forall bound)).trans_eq hcw.liminf_eq)
  · exact he.le.trans (iSup_info_le κ hp R)
  · have hbound (n : ℕ) : klDiv (κ ∘ₘ (P n).val) T ≤ w n * w n := by
      have h := (le_iSup (fun Q : S => ∫⁻ x, klDiv (κ x) T ∂Q.val) (P n)).trans_eq hT
      rw [lintegral_klDiv_eq_measureMutualInfo_add] at h
      exact (ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top hc
        (hu _ (P n).property))).mp (h.trans (hP n))
    have h := klDiv_le_liminf_of_setwise (P := R) (Q := T)
      (p := fun n => ⟨κ ∘ₘ (P n).val, hprob' n⟩) (q := fun _ => T)
      hlim (fun _ _ => tendsto_const_nhds)
    exact Subtype.ext (klDiv_eq_zero_iff.mp (nonpos_iff_eq_zero.mp
      (h.trans ((liminf_le_liminf (Eventually.of_forall hbound)).trans_eq hgap.liminf_eq)))).symm

omit hu hc in
/-- Theorem 5.9 (5.8)–(5.9). The supremum of the individual minima
(`isLeast_lintegral_klDiv`) is itself the attained minimum of the suprema. -/
theorem isLeast_iSup_lintegral_klDiv (hne : S.Nonempty)
    (he : C = ⨆ P : S, measureMutualInfo (P.val ⊗ₘ κ)) :
    IsLeast (Set.range fun R : ProbabilityMeasure Y =>
      ⨆ P : S, ∫⁻ x, klDiv (κ x) R ∂P.val) C := by
  refine ⟨?_, ?_⟩
  · by_cases h : C = ⊤
    · obtain ⟨P, hP⟩ := hne
      have := hp P hP
      let R : ProbabilityMeasure Y := ⟨κ ∘ₘ P, inferInstance⟩
      exact ⟨R, le_antisymm (le_top.trans_eq h.symm) (he.le.trans (iSup_info_le κ hp R))⟩
    exact (existsUnique_capacityOutput κ hS hp h hne he).exists
  rintro _ ⟨R, rfl⟩
  exact he.le.trans (iSup_info_le κ hp R)

omit hu hp hS hc in
/-- Theorem 5.9 (5.10). With unrestricted inputs, capacity equals
the information radius and some reference law attains the radius. -/
theorem isLeast_iSup_klDiv [Nonempty X]
    (he : C = ⨆ P : ProbabilityMeasure X, measureMutualInfo ((P : Measure X) ⊗ₘ κ)) :
    IsLeast (Set.range fun R : ProbabilityMeasure Y => ⨆ x, klDiv (κ x) R) C := by
  let S := {P : Measure X | IsProbabilityMeasure P}
  have hS : Convex ℝ≥0∞ S := by
    intro P hP Q hQ a b _ _ hab
    have : IsProbabilityMeasure P := hP
    have : IsProbabilityMeasure Q := hQ
    exact ⟨by simp [hab]⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  have hn : S.Nonempty := ⟨Measure.dirac x, inferInstanceAs (IsProbabilityMeasure _)⟩
  have h (R : ProbabilityMeasure Y) :
      (⨆ y, klDiv (κ y) R) = ⨆ P : S, ∫⁻ y, klDiv (κ y) R ∂P.val := by
    refine le_antisymm (iSup_le fun y => ?_) (iSup_le fun P => ?_)
    · refine le_iSup_of_le (⟨Measure.dirac y, inferInstanceAs (IsProbabilityMeasure _)⟩ : S) ?_
      exact (lintegral_dirac' y (measurable_klDiv_kernel κ (Kernel.const X R))).ge
    · have : IsProbabilityMeasure P.val := P.property
      exact lintegral_le_iSup (fun z => klDiv (κ z) R)
  simp_rw [h]
  exact isLeast_iSup_lintegral_klDiv κ hS (fun _ hP => hP) hn he

end Cslib.Probability
