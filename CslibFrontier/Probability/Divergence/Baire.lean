/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import CslibFrontier.Probability.Divergence.Continuous
import CslibFrontier.Probability.Divergence.AlgebraDense

/-!
# Relative entropy on the Baire σ-algebra

Each finite family of bounded continuous observations takes values in a metric
space, where continuous tests recover the divergence. Pulling these tests back
and taking the directed limit avoids regularity assumptions on the original space.
-/

open MeasureTheory InformationTheory Filter MeasurableSpace
open scoped ENNReal Topology BoundedContinuousFunction

namespace Cslib.Probability

variable {X : Type*} [TopologicalSpace X] [m : MeasurableSpace X]

/-- A version of [PolyanskiyWu2025, Theorem 4.6, (4.12)] for any topology whose
bounded continuous tests generate the given σ-algebra. No separation or regularity
assumption is needed. Negative objectives are clipped at the zero test. -/
public theorem klDiv_eq_iSup_of_baire (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q]
    (hm : m = ⨆ f : X →ᵇ ℝ, (borel ℝ).comap f) :
    klDiv P Q = ⨆ f : X →ᵇ ℝ, ENNReal.ofReal
      ((∫ x, f x ∂P) - Real.log (∫ x, Real.exp (f x) ∂Q)) := by
  classical
  have hf (f : X →ᵇ ℝ) : Measurable f :=
    Measurable.of_comap_le ((le_iSup (fun g : X →ᵇ ℝ => (borel ℝ).comap g) f).trans_eq hm.symm)
  let u := fun (s : Finset (X →ᵇ ℝ)) (x : X) (f : s) => f.val x
  let M := fun s => MeasurableSpace.pi.comap (u s)
  have hu (s) : Measurable (u s) := measurable_pi_iff.mpr fun f => hf f.val
  have hmono : Monotone M := by
    intro s t h
    have ht : Measurable[M t] (u t) := Measurable.of_comap_le le_rfl
    have hs : Measurable[M t] (u s) := by
      let := M t
      exact measurable_pi_iff.mpr fun f =>
        (measurable_pi_apply (⟨f.val, h f.property⟩ : t)).comp ht
    exact hs.comap_le
  have he : m = ⨆ s, M s := by
    refine le_antisymm (hm.le.trans (iSup_le fun f => ?_)) (iSup_le fun s => (hu s).comap_le)
    let s : Finset (X →ᵇ ℝ) := {f}
    have hs : Measurable[M s] (u s) := Measurable.of_comap_le le_rfl
    exact le_iSup_of_le s ((measurable_pi_apply (⟨f, by simp [s]⟩ : s)).comp hs).comap_le
  refine le_antisymm ?_ (iSup_le fun f => ?_)
  case refine_2 =>
    -- The original opens need not be measurable. The topology induced by
    -- this single test has measurable opens and preserves the test.
    have hb := f.norm_coe_le_norm
    let : TopologicalSpace X := TopologicalSpace.induced f inferInstance
    have : OpensMeasurableSpace X := ⟨borel_comap.trans_le (hf f).comap_le⟩
    exact boundedContinuousTest_le_klDiv P Q
      (BoundedContinuousFunction.ofNormedAddCommGroup f continuous_induced_dom ‖f‖ hb)
  refine le_of_tendsto (tendsto_klDiv_map_of_iSup P Q
    (Y := fun s : Finset (X →ᵇ ℝ) => ↥s → ℝ) u hmono he)
    (Eventually.of_forall fun s => ?_)
  have : IsProbabilityMeasure (P.map (u s)) :=
    (Measure.isProbabilityMeasure_map_iff (hu s).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Q.map (u s)) :=
    (Measure.isProbabilityMeasure_map_iff (hu s).aemeasurable).mpr inferInstance
  rw [klDiv_eq_iSup_boundedContinuous]
  refine iSup_le fun g => le_iSup_of_le
    (g.compContinuous ⟨u s, continuous_pi fun f => f.val.continuous⟩) ?_
  rw [integral_map (hu s).aemeasurable g.continuous.aestronglyMeasurable,
    integral_map (hu s).aemeasurable g.continuous.rexp.aestronglyMeasurable]
  exact le_rfl

/-- If the Baire σ-algebra is contained in the given σ-algebra, bounded continuous
tests recover exactly the divergence on the Baire σ-algebra. Thus (4.12) holds for
a pair of laws precisely when this restriction loses no divergence. -/
public theorem klDiv_trim_baire (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : (⨆ f : X →ᵇ ℝ, (borel ℝ).comap f) ≤ m) :
    klDiv (P.trim h) (Q.trim h) = ⨆ f : X →ᵇ ℝ, ENNReal.ofReal
      ((∫ x, f x ∂P) - Real.log (∫ x, Real.exp (f x) ∂Q)) := by
  have hp : IsProbabilityMeasure (P.trim h) := ⟨by
    rw [trim_measurableSet_eq h .univ, measure_univ]⟩
  have hq : IsProbabilityMeasure (Q.trim h) := ⟨by
    rw [trim_measurableSet_eq h .univ, measure_univ]⟩
  let := ⨆ f : X →ᵇ ℝ, (borel ℝ).comap f
  refine (klDiv_eq_iSup_of_baire (P.trim h) (Q.trim h) rfl).trans ?_
  refine iSup_congr fun f => ?_
  have hf : Measurable[⨆ g : X →ᵇ ℝ, (borel ℝ).comap g] f :=
    Measurable.of_comap_le (le_iSup (fun g : X →ᵇ ℝ => (borel ℝ).comap g) f)
  rw [← integral_trim h hf.stronglyMeasurable, ← integral_trim h hf.exp.stronglyMeasurable]

/-- For a standard Borel space even a countable family separating points suffices,
regardless of whether the given topology is Polish. -/
private example [OpensMeasurableSpace X] [StandardBorelSpace X]
    (u : ℕ → X →ᵇ ℝ) (hu : Function.Injective (fun x n => u n x))
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv P Q = ⨆ f : X →ᵇ ℝ, ENNReal.ofReal
      ((∫ x, f x ∂P) - Real.log (∫ x, Real.exp (f x) ∂Q)) := by
  apply klDiv_eq_iSup_of_baire
  refine le_antisymm ?_ (iSup_le fun f => f.continuous.measurable.comap_le)
  have hm : Measurable (fun x n => u n x) :=
    measurable_pi_iff.mpr fun n => (u n).continuous.measurable
  have he := (hm.measurableEmbedding hu).comap_eq
  let M := ⨆ f : X →ᵇ ℝ, (borel ℝ).comap f
  have h : Measurable[M] (fun x n => u n x) := by
    let := M
    exact measurable_pi_iff.mpr fun n => Measurable.of_comap_le
      (le_iSup (fun f : X →ᵇ ℝ => (borel ℝ).comap f) (u n))
  exact he.ge.trans h.comap_le

end Cslib.Probability
