/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation.Measure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import CslibFrontier.Probability.Divergence.LowerSemicontinuity
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Weak limits of joint laws

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 82, (4.28).
-/

public section

namespace Cslib.Probability

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Mutual information is lower semicontinuous under weak convergence of joint laws
on second-countable regular spaces. Both marginals may vary. -/
theorem measureMutualInfo_le_liminf_of_tendsto {X Y ι : Type*}
    [TopologicalSpace X] [RegularSpace X] [SecondCountableTopology X]
     [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [RegularSpace Y] [SecondCountableTopology Y]
     [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} {P : ProbabilityMeasure (X × Y)}
    {p : ι → ProbabilityMeasure (X × Y)} (hp : Tendsto p l (𝓝 P)) :
    measureMutualInfo (P : Measure (X × Y)) ≤
      liminf (fun i => measureMutualInfo (p i : Measure (X × Y))) l := by
  have hx := ((ProbabilityMeasure.continuous_map continuous_fst).tendsto P).comp hp
  have hy := ((ProbabilityMeasure.continuous_map continuous_snd).tendsto P).comp hp
  exact klDiv_le_liminf_of_tendsto hp
    (ProbabilityMeasure.continuous_prod.tendsto _ |>.comp (hx.prodMk_nhds hy))

-- Rescaling preserves all dependence until the limit, even for a noiseless copy.
private example (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P]
    (hP : 0 < measureMutualInfo P) :
    ∃ p : ℕ → ProbabilityMeasure (ℝ × ℝ),
      Tendsto p atTop (𝓝 (Measure.dirac (0, 0)).toProbabilityMeasure) ∧
      (∀ n, measureMutualInfo (p n : Measure (ℝ × ℝ)) = measureMutualInfo P) ∧
      measureMutualInfo (Measure.dirac ((0, 0) : ℝ × ℝ)) <
        liminf (fun i => measureMutualInfo (p i : Measure (ℝ × ℝ))) atTop := by
  let f (n : ℕ) (x : ℝ) := x / (n + 1 : ℝ)
  have he (n : ℕ) : MeasurableEmbedding (f n) := by
    simp only [f, div_eq_mul_inv]
    exact measurableEmbedding_mulRight₀ (by positivity)
  have hm (n : ℕ) := (he n).measurable.prodMap (he n).measurable
  let p (n : ℕ) := P.toProbabilityMeasure.map (Prod.map (f n) (f n))
  have hi (n : ℕ) : measureMutualInfo (p n : Measure (ℝ × ℝ)) = measureMutualInfo P :=
    measureMutualInfo_map P (he n) (he n)
  refine ⟨p, ?_, hi, ?_⟩
  · have ht (x : ℝ) : Tendsto (fun n => f n x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h := (tendstoInDistribution_of_ae_tendsto (μ' := P) (l := atTop)
      (fun n => (hm n).aemeasurable) (measurable_const (a := ((0, 0) : ℝ × ℝ))).aemeasurable
      (Eventually.of_forall fun z => (ht z.1).prodMk_nhds (ht z.2))).tendsto
    simpa [Measure.map_const] using h
  · simp_rw [hi, liminf_const]
    rwa [(measureMutualInfo_eq_zero_iff _).2 (by
      simp [Measure.fst, Measure.snd, Measure.dirac_prod_dirac])]

end Cslib.Probability
