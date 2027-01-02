/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Conditional expectations along decreasing σ-algebras
-/

public section

namespace Cslib.Probability

open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {X : Type*} [m : MeasurableSpace X] {μ : Measure X}
  {F : ℕ → MeasurableSpace X}

private lemma cauchy_condExpL2 (h : Antitone F) (hm : ∀ k, F k ≤ m) (f : Lp ℝ 2 μ) :
    CauchySeq fun k => (condExpL2 ℝ ℝ (hm k) f : Lp ℝ 2 μ) := by
  let g := fun k => (condExpL2 ℝ ℝ (hm k) f : Lp ℝ 2 μ)
  have ha (k : ℕ) : AEStronglyMeasurable[F k] (g k) μ :=
    aestronglyMeasurable_condExpL2 (hm k) f
  have he {i j : ℕ} (hij : i ≤ j) :
      ‖g i - g j‖ ^ 2 = ‖g i‖ ^ 2 - ‖g j‖ ^ 2 := by
    have hinner : ⟪g i, g j⟫ = ⟪g j, g j⟫ :=
      (inner_condExpL2_eq_inner_fun (𝕜 := ℝ) (hm i) f (g j) ((ha j).mono (h hij))).trans
        (inner_condExpL2_eq_inner_fun (hm j) f (g j) (ha j)).symm
    rw [norm_sub_sq_real, hinner, real_inner_self_eq_norm_sq]
    ring
  have hd : Antitone fun k => ‖g k‖ ^ 2 :=
    fun _ _ hij => sub_nonneg.mp ((he hij) ▸ sq_nonneg _)
  have hb : BddBelow (Set.range fun k => ‖g k‖ ^ 2) := by
    exact ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := ((tendsto_atTop_ciInf hd hb).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ (sq_pos_of_pos hε)))).exists
  refine ⟨k, fun j hj => ?_⟩
  change dist (g j) (g k) < ε
  rw [dist_comm, dist_eq_norm]
  have hle : (⨅ i, ‖g i‖ ^ 2) ≤ ‖g j‖ ^ 2 := ciInf_le hb j
  nlinarith [he hj]

variable [IsProbabilityMeasure μ] {f : X → ℝ}

private lemma cauchy_condExpL1 (h : Antitone F) (hm : ∀ k, F k ≤ m) (hf : Integrable f μ) :
    CauchySeq fun k => (integrable_condExp (μ := μ) (m := F k) (f := f)).toL1 _ := by
  let u := fun (g : X → ℝ) k => (integrable_condExp (μ := μ) (m := F k) (f := g)).toL1 _
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨g, hg, hgi⟩ := (memLp_one_iff_integrable.mpr hf).exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr hδ).ne'
  have hg₂ := g.memLp_of_isFiniteMeasure 2 μ
  let v := fun k => (condExpL2 ℝ ℝ (hm k) (hg₂.toLp g) : Lp ℝ 2 μ)
  have hu (k : ℕ) : dist (u f k) (u g k) < ε / 3 := by
    rw [← ENNReal.ofReal_lt_ofReal_iff hδ, ← edist_dist, Lp.edist_def]
    have he : ⇑(u f k) - ⇑(u g k) =ᵐ[μ] μ[f - ⇑g | F k] :=
      (Integrable.coeFn_toL1 _ |>.sub (Integrable.coeFn_toL1 _)).trans
        (condExp_sub hf (memLp_one_iff_integrable.mp hgi) _).symm
    rw [eLpNorm_congr_ae he]
    exact (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans_lt hg
  have hv (k : ℕ) : ⇑(u g k) =ᵐ[μ] ⇑(v k) :=
    (Integrable.coeFn_toL1 _).trans (hg₂.condExpL2_ae_eq_condExp (𝕜 := ℝ) (hm k)).symm
  obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.mp (cauchy_condExpL2 h hm (hg₂.toLp g)) _ hδ
  refine ⟨k, fun i hi j hj => ?_⟩
  have hb : dist (u g i) (u g j) ≤ dist (v i) (v j) := by
    rw [← ENNReal.ofReal_le_ofReal_iff dist_nonneg, ← edist_dist, ← edist_dist, Lp.edist_def,
      Lp.edist_def, eLpNorm_congr_ae ((hv i).sub (hv j))]
    exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  change dist (u f i) (u f j) < ε
  have hh : dist (v i) (v j) < ε / 3 := hk i hi j hj
  linarith [dist_triangle (u f i) (u g i) (u f j), dist_triangle (u g i) (u g j) (u f j),
    dist_comm (u f j) (u g j), hu i, hu j]

omit m in
private lemma tail_measurable (h : Antitone F) {u : ℕ → X → ℝ}
    (hu : ∀ k, Measurable[F k] (u k)) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Measurable[⨅ k, F k] (fun x => limsup (fun i => u (φ i) x) atTop) := by
  intro s hs
  refine MeasurableSpace.measurableSet_iInf.mpr fun k => ?_
  let v := fun i => if k ≤ φ i then u (φ i) else (0 : X → ℝ)
  have hv (i : ℕ) : Measurable[F k] (v i) := by
    unfold v
    split
    next hi => exact (hu _).mono (h hi) le_rfl
    exact measurable_const
  have he : (fun x => limsup (fun i => u (φ i) x) atTop) =
      fun x => limsup (fun i => v i x) atTop := by
    funext x
    apply limsup_congr
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop k)] with i hi
    simp [v, hi]
  rw [he]
  exact (Measurable.limsup hv) hs

/-- Conditional expectations of an integrable real variable along decreasing
σ-algebras converge in L¹ to conditioning on their intersection. -/
theorem tendsto_eLpNorm_condExp_antitone (h : Antitone F) (hm : ∀ k, F k ≤ m)
    (hf : Integrable f μ) :
    Tendsto (fun k => eLpNorm (μ[f | F k] - μ[f | ⨅ i, F i]) 1 μ) atTop (𝓝 0) := by
  let u := fun k => (integrable_condExp (μ := μ) (m := F k) (f := f)).toL1 _
  obtain ⟨g, (hg : Tendsto u atTop (𝓝 g))⟩ := cauchySeq_tendsto_of_complete
    (cauchy_condExpL1 h hm hf)
  have hu (k : ℕ) : u k =ᵐ[μ] μ[f | F k] := Integrable.coeFn_toL1 _
  have ht : Tendsto (fun k => eLpNorm (μ[f | F k] - ⇑g) 1 μ) atTop (𝓝 0) := by
    have hd := hg.edist (tendsto_const_nhds (x := g))
    rw [edist_self] at hd
    refine hd.congr fun k => ?_
    rw [Lp.edist_def, eLpNorm_congr_ae ((hu k).sub (EventuallyEq.rfl (f := ⇑g)))]
  have he : ⇑g =ᵐ[μ] μ[f | ⨅ i, F i] := by
    have hi : Integrable g μ := memLp_one_iff_integrable.mp (Lp.memLp g)
    refine ae_eq_condExp_of_forall_setIntegral_eq ((iInf_le F 0).trans (hm 0)) hf
      (fun _ _ _ => hi.integrableOn) ?_ ?_
    · intro s hs _
      have hl := tendsto_setIntegral_of_L1 g hi.aestronglyMeasurable
        (F := fun k => μ[f | F k]) (Eventually.of_forall fun _ => integrable_condExp)
        (l := atTop) (ht.congr fun k => eLpNorm_one_eq_lintegral_eNorm
          (integrable_condExp.sub hi).aestronglyMeasurable) s
      exact tendsto_nhds_unique hl (tendsto_const_nhds.congr fun k =>
        (setIntegral_condExp (hm k) hf (iInf_le F k _ hs)).symm)
    obtain ⟨φ, hφ, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
    have hm' := tail_measurable h (u := fun k => μ[f | F k])
      (fun k => stronglyMeasurable_condExp.measurable) hφ
    refine ⟨_, hm'.stronglyMeasurable, ?_⟩
    filter_upwards [hlim, ae_all_iff.mpr hu] with x hx hux
    exact (hx.limsup_eq.symm.trans (limsup_congr (Eventually.of_forall fun i => hux (φ i))))
  exact ht.congr fun k => eLpNorm_congr_ae (EventuallyEq.rfl.sub he)

end Cslib.Probability
