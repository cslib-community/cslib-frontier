/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

import CslibFrontier.Probability.StochasticDomination.SequentialSupport
import CslibFrontier.Probability.StochasticDomination.SequentialUpper
import CslibFrontier.Probability.StochasticDomination.Stopping
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic.NormNum

/-!
# Checked clients for stochastic domination and Poisson-binomial bounds

Nonvacuous tests covering:
- strictness counterexamples for `PMF.StochasticallyDominates` on `ℕ` and `PMF.coin`;
- concrete `poissonBinomial` probabilities on `[1/2, 1/3]` (`0, 1, 2, 3`);
- active-before-target sequential domination where a stopped kernel drops to `0` after `r = 1`;
- Markov-kernel hitting-time boundaries (`r = 0`, `p = 1`, target-stopped kernel dropping to `0`
  after `r = 2`, and a truncated stopping time strictly distinct from `countHittingTime`).
-/

namespace CslibFrontierTests.StochasticDomination

open MeasureTheory ProbabilityTheory Cslib.Probability
open scoped BigOperators ENNReal unitInterval

private def mkUnit (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : I :=
  ⟨q, hq0, hq1⟩

private noncomputable def pZero : I := mkUnit 0 (by norm_num) (by norm_num)
private noncomputable def pThird : I := mkUnit (1 / 3) (by norm_num) (by norm_num)
private noncomputable def pHalf : I := mkUnit (1 / 2) (by norm_num) (by norm_num)
private noncomputable def pTwoThirds : I := mkUnit (2 / 3) (by norm_num) (by norm_num)
private noncomputable def pThreeFourths : I := mkUnit (3 / 4) (by norm_num) (by norm_num)
private noncomputable def pOne : I := mkUnit 1 (by norm_num) (by norm_num)

section BasicOrderTests

theorem pure_one_not_stochasticallyDominates_two :
    ¬ PMF.StochasticallyDominates (PMF.pure (1 : ℕ)) (PMF.pure 2) := by
  intro h
  have hle := h (Set.Ici 2) (IsUpperSet.Ici 2)
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ measurableSet_Ici,
    ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ measurableSet_Ici,
    PMF.toMeasure_pure, PMF.toMeasure_pure,
    Measure.dirac_apply' _ measurableSet_Ici, Measure.dirac_apply' _ measurableSet_Ici] at hle
  simp at hle

theorem coin_half_not_stochasticallyDominates_threeFourths :
    ¬ Cslib.Probability.PMF.StochasticallyDominates
      (Cslib.Probability.PMF.coin pHalf)
      (Cslib.Probability.PMF.coin pThreeFourths) := by
  rw [Cslib.Probability.PMF.coin_stochasticallyDominates_iff]
  norm_num [pThreeFourths, pHalf, mkUnit]

end BasicOrderTests

section PoissonBinomialTests

theorem poissonBinomial_half_third_zero :
    (Cslib.Probability.PMF.poissonBinomial [pHalf, pThird] 0).toReal = 1 / 3 := by
  rw [Cslib.Probability.PMF.poissonBinomial_cons_zero_toReal,
    Cslib.Probability.PMF.poissonBinomial_cons_zero_toReal,
    Cslib.Probability.PMF.poissonBinomial_nil, PMF.pure_apply]
  norm_num [pHalf, pThird, mkUnit]

theorem poissonBinomial_half_third_one :
    (Cslib.Probability.PMF.poissonBinomial [pHalf, pThird] 1).toReal = 1 / 2 := by
  rw [Cslib.Probability.PMF.poissonBinomial_cons_succ_toReal,
    Cslib.Probability.PMF.poissonBinomial_cons_succ_toReal,
    Cslib.Probability.PMF.poissonBinomial_cons_zero_toReal,
    Cslib.Probability.PMF.poissonBinomial_nil]
  simp only [PMF.pure_apply, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ENNReal.toReal_zero, ENNReal.toReal_one]
  norm_num [pHalf, pThird, mkUnit]

theorem poissonBinomial_half_third_two :
    (Cslib.Probability.PMF.poissonBinomial [pHalf, pThird] 2).toReal = 1 / 6 := by
  rw [Cslib.Probability.PMF.poissonBinomial_cons_succ_toReal,
    Cslib.Probability.PMF.poissonBinomial_cons_succ_toReal,
    Cslib.Probability.PMF.poissonBinomial_cons_succ_toReal,
    Cslib.Probability.PMF.poissonBinomial_nil]
  simp only [PMF.pure_apply, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ENNReal.toReal_zero, ENNReal.toReal_one]
  norm_num [pHalf, pThird, mkUnit]

theorem poissonBinomial_half_third_three :
    Cslib.Probability.PMF.poissonBinomial [pHalf, pThird] 3 = 0 :=
  Cslib.Probability.PMF.poissonBinomial_eq_zero_of_lt (by decide)

end PoissonBinomialTests

section SequentialPMFTests

private def depEvent (t : ℕ) (_ : Fin t → Bool) : Set Bool :=
  {true}

private noncomputable def stopStep (t : ℕ) (h : Fin t → Bool) : PMF Bool :=
  if Cslib.Probability.PMF.seqCount depEvent t h < 1 then
    Cslib.Probability.PMF.coin pHalf
  else
    Cslib.Probability.PMF.coin pZero

theorem seqCount_stop_active_Iio_le :
    (((Cslib.Probability.PMF.seqProcess stopStep 2).map
        (Cslib.Probability.PMF.seqCount depEvent 2)).toOuterMeasure (Set.Iio 1)).toReal ≤
      (ProbabilityTheory.binomial 2 pHalf).real (Set.Iio 1) := by
  refine Cslib.Probability.PMF.seqCount_active_toReal_Iio_le stopStep depEvent 2 1 pHalf
    fun t _ h hlt => ?_
  simp only [stopStep, depEvent, hlt, ↓reduceIte]
  rw [show (Cslib.Probability.PMF.coin pHalf).toOuterMeasure {true} =
      (Cslib.Probability.PMF.coin pHalf) true from by simp]
  simp [Cslib.Probability.PMF.coin_apply, pHalf, mkUnit]

end SequentialPMFTests

section KernelTrajAndStoppingTests

private abbrev BoolSeq : ℕ → Type := fun _ => Bool

private noncomputable def boolMarkovKernel (qLo qHi : I) (n : ℕ) :
    Kernel (Π i : Finset.Iic n, BoolSeq i) (BoolSeq (n + 1)) where
  toFun h := (Cslib.Probability.PMF.coin
    (if h ⟨n, Finset.mem_Iic.mpr le_rfl⟩ then qHi else qLo)).toMeasure
  measurable' := Measurable.of_discrete

private instance boolMarkovKernel_isMarkov (qLo qHi : I) (n : ℕ) :
    IsMarkovKernel (boolMarkovKernel qLo qHi n) where
  isProbabilityMeasure h := by
    dsimp [boolMarkovKernel]
    infer_instance

private theorem traj_apply_succ_true
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, BoolSeq i) (BoolSeq (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (m : ℕ) (z : Π i : Finset.Iic m, BoolSeq i) :
    (Kernel.traj κ m z) {x : Π n, BoolSeq n | x (m + 1) = true} = κ m z {true} := by
  let B : Set (Π i : Finset.Iic (m + 1), BoolSeq i) :=
    {y | y ⟨m + 1, Finset.mem_Iic.mpr le_rfl⟩ = true}
  have hBm : MeasurableSet B := MeasurableSet.of_discrete
  have hpre : Preorder.frestrictLe (m + 1) ⁻¹' B =
      {x : Π n, BoolSeq n | x (m + 1) = true} := rfl
  rw [← hpre, ← Measure.map_apply (Preorder.measurable_frestrictLe (m + 1)) hBm,
    ← Kernel.map_apply _ (Preorder.measurable_frestrictLe (m + 1)),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_succ_self,
    Kernel.map_apply _ (Measurable.of_discrete),
    Measure.map_apply (Measurable.of_discrete) hBm,
    Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_apply (Measurable.of_discrete) MeasurableSet.of_discrete,
    Kernel.map_apply _ (MeasurableEquiv.piSingleton m).measurable,
    Measure.map_apply (MeasurableEquiv.piSingleton m).measurable MeasurableSet.of_discrete]
  have hpre2 :
      (MeasurableEquiv.piSingleton m) ⁻¹'
        (Prod.mk z ⁻¹' (IicProdIoc m (m + 1) ⁻¹' B)) = ({true} : Set Bool) := by
    ext b
    simp [B, IicProdIoc, MeasurableEquiv.piSingleton]
  rw [hpre2]

private def succTrueEvent (k : ℕ) : Set (Π n, BoolSeq n) :=
  {x | x (k + 1) = true}

private theorem measurableSet_succTrueEvent (k : ℕ) :
    MeasurableSet[Filtration.piLE (X := BoolSeq) (k + 1)] (succTrueEvent k) := by
  rw [Filtration.piLE_eq_comap_frestrictLe (X := BoolSeq)]
  exact ⟨{y | y ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ = true},
    MeasurableSet.of_discrete, rfl⟩

private theorem boolMarkovKernel_traj_real (qLo qHi : I) (m : ℕ) (x : Π n, BoolSeq n) :
    (Kernel.traj (X := BoolSeq) (boolMarkovKernel qLo qHi) m (Preorder.frestrictLe m x)).real
        (succTrueEvent m) =
      if Preorder.frestrictLe m x ⟨m, Finset.mem_Iic.mpr le_rfl⟩ then (qHi : ℝ) else qLo := by
  rw [measureReal_def, succTrueEvent, traj_apply_succ_true]
  dsimp [boolMarkovKernel]
  split_ifs with hcond <;>
    simp [hcond, Cslib.Probability.PMF.coin_apply, ENNReal.toReal_ofReal (unitInterval.nonneg _)]

private def histCount (n : ℕ) (h : Π i : Finset.Iic n, BoolSeq i) : ℕ :=
  ∑ t : Fin n, if h ⟨t.val + 1, Finset.mem_Iic.mpr t.isLt⟩ then 1 else 0

private theorem histCount_frestrictLe (n : ℕ) (x : Π i, BoolSeq i) :
    histCount n (Preorder.frestrictLe n x) = adaptedCount succTrueEvent n x := by
  rw [histCount, adaptedCount, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hx : x (s.val + 1) = true <;> simp [succTrueEvent, Preorder.frestrictLe, hx]

private noncomputable def stopCountKernel (r : ℕ) (qLo qHi : I) (n : ℕ) :
    Kernel (Π i : Finset.Iic n, BoolSeq i) (BoolSeq (n + 1)) where
  toFun h :=
    (Cslib.Probability.PMF.coin (if histCount n h < r then
      (if h ⟨n, Finset.mem_Iic.mpr le_rfl⟩ then qHi else qLo) else pZero)).toMeasure
  measurable' := Measurable.of_discrete

private instance stopCountKernel_isMarkov (r : ℕ) (qLo qHi : I) (n : ℕ) :
    IsMarkovKernel (stopCountKernel r qLo qHi n) where
  isProbabilityMeasure h := by
    dsimp [stopCountKernel]
    infer_instance

private theorem stopCountKernel_ge_of_lt {r : ℕ} {qLo qHi : I} (hle : (qLo : ℝ) ≤ qHi)
    {n : ℕ} {h : Π i : Finset.Iic n, BoolSeq i} (hlt : histCount n h < r) :
    (qLo : ℝ) ≤ ((stopCountKernel r qLo qHi n h) {true}).toReal := by
  dsimp [stopCountKernel]
  rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
    Cslib.Probability.PMF.coin_apply]
  simp only [↓reduceIte, hlt, ENNReal.toReal_ofReal (unitInterval.nonneg _)]
  cases h ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  · simp
  · simpa using hle

theorem traj_hittingTime_zero_target (z₀ : Π i : Finset.Iic 0, BoolSeq i) :
    (∀ᵐ x ∂Kernel.traj (X := BoolSeq) (boolMarkovKernel pHalf pThreeFourths) 0 z₀,
      countHittingTime succTrueEvent 0 x ≠ ⊤) ∧
    Integrable (fun x => (((countHittingTime succTrueEvent 0 x).untopD 0 : ℕ) : ℝ))
      (Kernel.traj (X := BoolSeq) (boolMarkovKernel pHalf pThreeFourths) 0 z₀) ∧
    ∫ x, (((countHittingTime succTrueEvent 0 x).untopD 0 : ℕ) : ℝ)
      ∂Kernel.traj (X := BoolSeq) (boolMarkovKernel pHalf pThreeFourths) 0 z₀ ≤ 0 := by
  have h := traj_countHittingTime_mean_le (X := BoolSeq)
    (boolMarkovKernel pHalf pThreeFourths) z₀
    (fun t => by rw [Nat.zero_add]; exact measurableSet_succTrueEvent t) (r := 0) (p := pOne)
    (by norm_num [pOne, mkUnit]) fun t => by
      have hempty : {x : Π n, BoolSeq n | adaptedCount succTrueEvent t x < 0} = ∅ := by
        ext x
        simp
      rw [hempty, Measure.restrict_empty]
      simp
  simpa [pOne, mkUnit] using h

theorem traj_hittingTime_prob_one (z₀ : Π i : Finset.Iic 0, BoolSeq i) :
    (∀ᵐ x ∂Kernel.traj (X := BoolSeq) (boolMarkovKernel pOne pOne) 0 z₀,
      countHittingTime succTrueEvent 2 x ≠ ⊤) ∧
    Integrable (fun x => (((countHittingTime succTrueEvent 2 x).untopD 0 : ℕ) : ℝ))
      (Kernel.traj (X := BoolSeq) (boolMarkovKernel pOne pOne) 0 z₀) ∧
    ∫ x, (((countHittingTime succTrueEvent 2 x).untopD 0 : ℕ) : ℝ)
      ∂Kernel.traj (X := BoolSeq) (boolMarkovKernel pOne pOne) 0 z₀ ≤ 2 := by
  have h := traj_countHittingTime_mean_le (X := BoolSeq)
    (boolMarkovKernel pOne pOne) z₀
    (fun t => by rw [Nat.zero_add]; exact measurableSet_succTrueEvent t) (r := 2) (p := pOne)
    (by norm_num [pOne, mkUnit]) fun t => ae_of_all _ fun x => by
      rw [Nat.zero_add, boolMarkovKernel_traj_real]
      split_ifs <;> norm_num [pOne, mkUnit]
  simpa [pOne, mkUnit] using h

theorem trajMeasure_stopCount_hittingTime_mean_le :
    (∀ᵐ x ∂Kernel.trajMeasure (X := BoolSeq)
        (Cslib.Probability.PMF.coin pTwoThirds).toMeasure
        (stopCountKernel 2 pHalf pThreeFourths),
      countHittingTime succTrueEvent 2 x ≠ ⊤) ∧
    Integrable (fun x => (((countHittingTime succTrueEvent 2 x).untopD 0 : ℕ) : ℝ))
      (Kernel.trajMeasure (X := BoolSeq)
        (Cslib.Probability.PMF.coin pTwoThirds).toMeasure
        (stopCountKernel 2 pHalf pThreeFourths)) ∧
    ∫ x, (((countHittingTime succTrueEvent 2 x).untopD 0 : ℕ) : ℝ)
      ∂Kernel.trajMeasure (X := BoolSeq)
        (Cslib.Probability.PMF.coin pTwoThirds).toMeasure
        (stopCountKernel 2 pHalf pThreeFourths) ≤ 4 := by
  have h := trajMeasure_countHittingTime_mean_le (X := BoolSeq)
    (Cslib.Probability.PMF.coin pTwoThirds).toMeasure (stopCountKernel 2 pHalf pThreeFourths)
    measurableSet_succTrueEvent (r := 2) (p := pHalf)
    (by norm_num [pHalf, mkUnit]) fun t => ae_of_all _ fun x hlt => by
      rw [measureReal_def, succTrueEvent, traj_apply_succ_true]
      refine stopCountKernel_ge_of_lt (by norm_num [pHalf, pThreeFourths, mkUnit]) ?_
      rwa [histCount_frestrictLe]
  have hdiv : ((2 : ℕ) : ℝ) / (pHalf : ℝ) = 4 := by norm_num [pHalf, mkUnit]
  rwa [hdiv] at h

theorem truncatedHittingTime_strictly_distinct_and_mean_le
    (z₀ : Π i : Finset.Iic 0, BoolSeq i) :
    let τ : (Π n, BoolSeq n) → WithTop ℕ :=
      fun x => min (countHittingTime succTrueEvent 2 x) (3 : WithTop ℕ)
    let P := Kernel.traj (X := BoolSeq) (stopCountKernel 2 pHalf pThreeFourths) 0 z₀
    τ (fun _ => false) ≠ countHittingTime succTrueEvent 2 (fun _ => false) ∧
      ((∀ᵐ x ∂P, τ x ≠ ⊤) ∧
        Integrable (fun x => (((τ x).untopD 0 : ℕ) : ℝ)) P ∧
        ∫ x, (((τ x).untopD 0 : ℕ) : ℝ) ∂P ≤ 4) := by
  intro τ P
  have hneq : τ (fun _ => false) ≠ countHittingTime succTrueEvent 2 (fun _ => false) := by
    have hgt : ∀ n : ℕ, (n : WithTop ℕ) < countHittingTime succTrueEvent 2 (fun _ => false) := by
      intro n
      rw [lt_countHittingTime_iff]
      have hz : adaptedCount succTrueEvent n (fun _ => false) = 0 :=
        Finset.sum_eq_zero fun t _ => by simp [succTrueEvent]
      omega
    have htop : countHittingTime succTrueEvent 2 (fun _ => false) = ⊤ := by
      by_contra hne
      cases hc : countHittingTime succTrueEvent 2 (fun _ => false) with
      | top => exact hne hc
      | coe m =>
        have hm := hgt m
        rw [hc] at hm
        exact lt_irrefl _ hm
    simp [τ, htop]
  refine ⟨hneq, ?_⟩
  have hstop : IsStoppingTime (Filtration.piLE (X := BoolSeq)) τ := by
    intro n
    have hσ := isStoppingTime_countHittingTime (Filtration.piLE (X := BoolSeq))
      measurableSet_succTrueEvent 2 n
    have hset : {ω | τ ω ≤ WithTop.some n} =
        {ω | countHittingTime succTrueEvent 2 ω ≤ WithTop.some n} ∪
          if 3 ≤ n then Set.univ else ∅ := by
      ext ω
      simp only [τ, Set.mem_ofPred_eq, Set.mem_union, min_le_iff]
      by_cases hn : 3 ≤ n
      · simp [hn]
      · simp [hn]
    change MeasurableSet[Filtration.piLE n] {ω | τ ω ≤ WithTop.some n}
    rw [hset]
    refine hσ.union ?_
    split_ifs
    · exact @MeasurableSet.univ _ (Filtration.piLE n)
    · exact @MeasurableSet.empty _ (Filtration.piLE n)
  have hle : ∀ n x, 2 ≤ adaptedCount succTrueEvent n x → τ x ≤ (n : WithTop ℕ) :=
    fun n x hr => min_le_of_left_le ((countHittingTime_le_iff succTrueEvent 2 n x).mpr hr)
  have hp : ∀ t : ℕ, (fun _ => (pHalf : ℝ)) ≤ᵐ[P.restrict {x | (t : WithTop ℕ) < τ x}]
      P[(succTrueEvent t).indicator (fun _ => (1 : ℝ)) | Filtration.piLE t] := by
    intro t
    have hce := traj_condExp_indicator_eq (stopCountKernel 2 pHalf pThreeFourths)
      (Nat.zero_le t) z₀ (Filtration.piLE.le (t + 1) _ (measurableSet_succTrueEvent t))
    have hrest := ae_restrict_of_ae (s := {x | (t : WithTop ℕ) < τ x}) hce
    have hsub : {x | (t : WithTop ℕ) < τ x} ⊆ {x | adaptedCount succTrueEvent t x < 2} := by
      intro x hx
      change adaptedCount succTrueEvent t x < 2
      rw [← lt_countHittingTime_iff]
      exact (lt_min_iff.mp hx).1
    filter_upwards [hrest, ae_restrict_mem ((Filtration.piLE.le t _
      (hstop.measurableSet_gt t)))] with x hx hmem
    have hlt : adaptedCount succTrueEvent t x < 2 := hsub hmem
    have hlb : (pHalf : ℝ) ≤ (Kernel.traj (stopCountKernel 2 pHalf pThreeFourths) t
        (Preorder.frestrictLe t x)).real (succTrueEvent t) := by
      rw [measureReal_def, succTrueEvent, traj_apply_succ_true]
      refine stopCountKernel_ge_of_lt (by norm_num [pHalf, pThreeFourths, mkUnit]) ?_
      rwa [histCount_frestrictLe]
    exact hlb.trans_eq hx.symm
  have hmean := stoppingTime_mean_le_of_adaptedCount_le (Filtration.piLE (X := BoolSeq))
    measurableSet_succTrueEvent (r := 2) (p := pHalf) (by norm_num [pHalf, mkUnit])
    hstop hle hp
  have hdiv : ((2 : ℕ) : ℝ) / (pHalf : ℝ) = 4 := by norm_num [pHalf, mkUnit]
  rwa [hdiv] at hmean

end KernelTrajAndStoppingTests

end CslibFrontierTests.StochasticDomination
