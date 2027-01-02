/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy.CrossEntropy
public import Mathlib.Analysis.Convex.Basic
import CslibFrontier.Probability.MutualInformation.Kemperman
import CslibFrontier.Probability.MutualInformation.Entropy
import CslibFrontier.Probability.MutualInformation.Projection
import CslibFrontier.Probability.Entropy.FiniteContinuity
import CslibFrontier.Probability.Pinsker

/-!
# Minimax logarithmic loss

Apply Kemperman's theorem to the identity channel. Multiplication by log 2
converts the entropies in bits to the natural units used for divergence.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Corollary 5.10, pp. 99–100.
-/

public section

namespace Cslib.Probability.PMF

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]

private lemma identity_loss (p : PMF X) (R : ProbabilityMeasure X) :
    (∫⁻ x, klDiv (Kernel.id x) R ∂p.toMeasure) =
      crossEntropy p (R : Measure X).toPMF * ENNReal.ofReal (Real.log 2) := by
  rw [lintegral_klDiv_eq_measureMutualInfo_add, Measure.compProd_id, Measure.id_comp,
    measureMutualInfo_diag, add_comm, ← klDiv_add_extendedEntropy,
    Measure.toPMF_toMeasure]

/-- For a nonempty convex family of discrete laws with bounded entropy, exactly
one model has worst-case log loss equal to the supremal entropy. This is the
minimum possible loss by `extendedEntropy_le_crossEntropy`. -/
theorem existsUnique_minimax_crossEntropy {S : Set (PMF X)} (hne : S.Nonempty)
    (hS : Convex ℝ≥0∞ ((fun p : PMF X => p.toMeasure) '' S))
    (hc : (⨆ p ∈ S, extendedEntropy p) ≠ ⊤) :
    ∃! q : PMF X, (⨆ p ∈ S, crossEntropy p q) = ⨆ p ∈ S, extendedEntropy p := by
  let c := ENNReal.ofReal (Real.log 2)
  let A := (fun p : PMF X => p.toMeasure) '' S
  have hp : ∀ P ∈ A, IsProbabilityMeasure P := by
    rintro _ ⟨p, _, rfl⟩
    infer_instance
  have he : (⨆ p ∈ S, extendedEntropy p) * c =
      ⨆ P : A, measureMutualInfo (P.val ⊗ₘ Kernel.id) := by
    simp only [iSup_subtype, A, iSup_image]
    simp only [ENNReal.iSup_mul, Measure.compProd_id, measureMutualInfo_diag, c]
  have hi (R : ProbabilityMeasure X) :
      (⨆ P : A, ∫⁻ x, klDiv (Kernel.id x) R ∂P.val) =
        (⨆ p ∈ S, crossEntropy p (R : Measure X).toPMF) * c := by
    simp only [iSup_subtype, A, iSup_image]
    simp only [identity_loss, ENNReal.iSup_mul, c]
  obtain ⟨R, hr, hu⟩ := existsUnique_capacityOutput Kernel.id hS hp
    (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top) (hne.image _) he
  have hpos := (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne'
  rw [hi, ENNReal.mul_left_inj hpos ENNReal.ofReal_ne_top] at hr
  refine ⟨(R : Measure X).toPMF, hr, fun q hq => ?_⟩
  have h := hu ⟨q.toMeasure, inferInstance⟩ (by
    refine (hi ⟨q.toMeasure, inferInstance⟩).trans ?_
    change (⨆ p ∈ S, crossEntropy p q.toMeasure.toPMF) * c = _
    rw [PMF.toMeasure_toPMF, hq])
  simpa using congrArg (fun T : ProbabilityMeasure X => (T : Measure X).toPMF) h

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
/-- Every entropy maximizer equals a model achieving the minimax identity.
The final sentence of Corollary 5.10 also asserts attainment from membership
alone. This fails on countably infinite alphabets, as shown by the block
construction in the companion Nonattainment module. -/
theorem eq_minimax_of_isMaxOn_extendedEntropy {S : Set (PMF X)} {p q : PMF X}
    (hp : p ∈ S) (hc : (⨆ r ∈ S, extendedEntropy r) ≠ ⊤)
    (he : (⨆ r ∈ S, crossEntropy r q) = ⨆ r ∈ S, extendedEntropy r)
    (h : IsMaxOn extendedEntropy S p) : p = q := by
  have hle : crossEntropy p q ≤ ⨆ r ∈ S, extendedEntropy r := by
    rw [← he]
    exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)
  have hm : (⨆ r ∈ S, extendedEntropy r) ≤ extendedEntropy p :=
    iSup_le fun _ => iSup_le fun hr => h hr
  have hf := ne_top_of_le_ne_top hc ((extendedEntropy_le_crossEntropy p q).trans hle)
  exact ((crossEntropy_eq_iff p q).mp
    (le_antisymm (hle.trans hm) (extendedEntropy_le_crossEntropy p q))).resolve_left hf

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
/-- On finite alphabets the minimax law has entropy equal to the supremum,
even if the family is not closed. Thus when feasible it is the unique maximizer. -/
theorem extendedEntropy_eq_iSup_of_minimax [Finite X] {S : Set (PMF X)} {q : PMF X}
    (hne : S.Nonempty)
    (he : (⨆ r ∈ S, crossEntropy r q) = ⨆ r ∈ S, extendedEntropy r) :
    extendedEntropy q = ⨆ r ∈ S, extendedEntropy r := by
  let C := ⨆ r ∈ S, extendedEntropy r
  let : MeasurableSpace X := ⊤
  have : DiscreteMeasurableSpace X := ⟨fun _ => trivial⟩
  let := Fintype.ofFinite X
  have hc : C ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := Real.logb 2 (Fintype.card X))) ?_
    refine iSup_le fun p => iSup_le fun _ => ?_
    rw [extendedEntropy_eq_ofReal]
    exact ENNReal.ofReal_le_ofReal (entropy_le_log_card p)
  let c := ENNReal.ofReal (Real.log 2)
  obtain ⟨u, _, hu, hmem⟩ :=
    exists_seq_tendsto_sSup (hne.image extendedEntropy) (OrderTop.bddAbove _)
  choose p hp hpu using hmem
  have ht : Tendsto (fun n => extendedEntropy (p n) * c) atTop (𝓝 (C * c)) := by
    rw [sSup_image] at hu
    simp_rw [hpu]
    exact (ENNReal.continuous_mul_const ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hu
  have hf : C * c ≠ ⊤ := ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top
  let gap := fun n => C * c - extendedEntropy (p n) * c
  have hg : Tendsto gap atTop (𝓝 0) := by
    simpa only [Function.comp_def, tsub_self] using (ENNReal.tendsto_sub (Or.inl hf)).comp
      ((tendsto_const_nhds (x := C * c)).prodMk_nhds ht)
  have hk (n : ℕ) : klDiv (p n).toMeasure q.toMeasure ≤ ENNReal.ofReal (gap n).toReal := by
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top hf tsub_le_self)]
    have hle : crossEntropy (p n) q ≤ C := by
      unfold C
      rw [← he]
      exact le_iSup_of_le (p n) (le_iSup_of_le (hp n) le_rfl)
    have hi := (klDiv_add_extendedEntropy (p n) q).le.trans
      (mul_le_mul_of_nonneg_right hle zero_le)
    rw [add_comm] at hi
    exact ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top hf (le_self_add.trans hi)) hi
  have hconv (x : X) : Tendsto (fun n => (p n x).toReal) atTop (𝓝 (q x).toReal) := by
    have hh : Tendsto (fun n => (p n).toMeasure.real {x}) atTop (𝓝 (q.toMeasure.real {x})) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hr : Tendsto (fun n => Real.sqrt ((gap n).toReal / 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          hg).div_const 2).sqrt
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => by
        rw [Real.dist_eq]
        exact abs_measureReal_sub_le_sqrt_of_klDiv_le (measurableSet_singleton x) (hk n)) hr
    simpa only [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      using hh
  have ham : Tendsto (fun n => extendedEntropy (p n)) atTop (𝓝 (extendedEntropy q)) := by
    simpa only [extendedEntropy_eq_ofReal, PMF.map_id] using
      ENNReal.tendsto_ofReal (tendsto_entropy_map hconv id)
  have hmul := ENNReal.continuous_mul_const (ENNReal.ofReal_ne_top (r := Real.log 2))
  have hlim := hmul.continuousAt.tendsto.comp ham
  exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne'
    ENNReal.ofReal_ne_top).mp (tendsto_nhds_unique hlim ht)

end Cslib.Probability.PMF
