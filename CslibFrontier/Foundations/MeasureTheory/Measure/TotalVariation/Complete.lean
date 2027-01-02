/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, uniform limits of probability laws)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

/-!
# Uniform limits of probabilities on measurable events

Uniform Cauchy convergence passes countable additivity to the limit:
approximate the whole union and all its partial unions by the same measure.
-/

public section

namespace Cslib.ForMathlib.MeasureTheory

open _root_.MeasureTheory Filter Set
open scoped ENNReal Topology

/-- A sequence of probability laws Cauchy uniformly over measurable sets
converges uniformly to a probability law on the same measurable space. -/
theorem exists_probabilityMeasure_of_uniformCauchySeqOn {X : Type*} [MeasurableSpace X]
    (P : ℕ → Measure X) [∀ n, IsProbabilityMeasure (P n)]
    (h : UniformCauchySeqOn (fun n => (P n).real) atTop {s | MeasurableSet s}) :
    ∃ Q : ProbabilityMeasure X, TendstoUniformlyOn (fun n => (P n).real)
      (Q : Measure X).real atTop {s | MeasurableSet s} := by
  let p := fun s => limUnder atTop (fun n => (P n).real s)
  have hp (s : Set X) (hs : MeasurableSet s) :
      Tendsto (fun n => (P n).real s) atTop (𝓝 (p s)) :=
    (h.cauchySeq hs).tendsto_limUnder
  have hu : TendstoUniformlyOn (fun n => (P n).real) p atTop {s | MeasurableSet s} :=
    h.tendstoUniformlyOn_of_tendsto hp
  have hv (s : Set X) (hs : MeasurableSet s) : 0 ≤ p s :=
    ge_of_tendsto' (hp s hs) fun _ => measureReal_nonneg
  have he : p ∅ = 0 := tendsto_nhds_unique (hp _ .empty) (by simp)
  have h1 : p univ = 1 := tendsto_nhds_unique (hp _ .univ) (by simp)
  have hadd ⦃s : ℕ → Set X⦄ (hs : ∀ i, MeasurableSet (s i))
      (hd : Pairwise (Function.onFun Disjoint s)) :
      ENNReal.ofReal (p (⋃ i, s i)) = ∑' i, ENNReal.ofReal (p (s i)) := by
    let A := fun k => ⋃ i ∈ Finset.range k, s i
    have hm (k : ℕ) : MeasurableSet (A k) :=
      MeasurableSet.biUnion (Set.to_countable _) fun i _ => hs i
    have hsum (k : ℕ) : p (A k) = ∑ i ∈ Finset.range k, p (s i) := by
      refine tendsto_nhds_unique (hp _ (hm k)) ?_
      refine (tendsto_finsetSum (Finset.range k) fun i _ => hp _ (hs i)).congr fun n => ?_
      exact (measureReal_biUnion_finset (μ := P n) (hd.set_pairwise (Finset.range k))
        (fun i _ => hs i)).symm
    have ht (n : ℕ) : Tendsto (fun k => (P n).real (A k)) atTop (𝓝 ((P n).real (⋃ i, s i))) := by
      have ha : Monotone A := fun i j h => biUnion_subset_biUnion_left (Finset.range_mono h)
      have hb : (⋃ k, A k) = ⋃ i, s i := by
        refine le_antisymm (iUnion_subset fun k => iUnion₂_subset fun i _ => subset_iUnion s i)
          (iUnion_subset fun i => ?_)
        exact subset_iUnion_of_subset (i + 1) (subset_iUnion₂_of_subset i
          (Finset.mem_range.mpr (Nat.lt_succ_self i)) (Subset.refl _))
      rw [← hb]
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop ha)
    have hl : Tendsto (fun k => p (A k)) atTop (𝓝 (p (⋃ i, s i))) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      have hδ : 0 < ε / 3 := by linarith
      obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu _ hδ).exists
      filter_upwards [Metric.tendsto_nhds.mp (ht n) _ hδ] with k hk
      exact lt_of_le_of_lt (dist_triangle4 _ ((P n).real (A k)) ((P n).real (⋃ i, s i)) _)
        (by linarith [hn _ (hm k), hn _ (MeasurableSet.iUnion hs),
          dist_comm (p (⋃ i, s i)) ((P n).real (⋃ i, s i))])
    simp_rw [hsum] at hl
    have hn (i : ℕ) := hv _ (hs i)
    exact ((ENNReal.hasSum_iff_tendsto_nat _).mpr (by
      simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)]
      exact ENNReal.tendsto_ofReal hl)).tsum_eq.symm
  let Q := Measure.ofMeasurable (fun s _ => ENNReal.ofReal (p s)) (by simp [he]) @hadd
  have hQ (s : Set X) (hs : MeasurableSet s) : Q s = ENNReal.ofReal (p s) :=
    Measure.ofMeasurable_apply s hs
  have : IsProbabilityMeasure Q := ⟨by rw [hQ _ .univ, h1, ENNReal.ofReal_one]⟩
  refine ⟨⟨Q, this⟩, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn s hs
  change dist (Q s).toReal _ < _
  rw [hQ s hs, ENNReal.toReal_ofReal (hv s hs)]
  exact hn s hs

end Cslib.ForMathlib.MeasureTheory
