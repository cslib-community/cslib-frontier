/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Mechanism.Approximation.RelatedSchedulingApprox
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Checked Tests for Related-Machine Truthful Approximation Mechanisms (NRTV Ch. 12, §12.2.1)

Concrete non-vacuous witnesses and boundary checks for
`CslibFrontier.GameTheory.Mechanism.Approximation.RelatedSchedulingApprox`:

1. **Lemma 12.3 & two-sided estimate (`makespanLBOf_le_optRelatedMakespan`,
   `optRelatedMakespan_le_two_mul_makespanLBOf`):** Concrete `3`-machine, `4`-job instance
   (`w = ![4, 3, 2, 1]`, `c = ![1 / 2, 1, 2]`), verifying `makespanLBOf = 3`,
   `3 ≤ optRelatedMakespan ≤ 7 / 2 ≤ 6`.
2. **Fractional allocation & Lemma 12.6 speed-direction check:** Concrete `2`-machine, `2`-job
   split-job witness (`w = ![3, 2]`, `c = ![1, 2]` vs `c' = ![1, 1]`): verifies that increasing
   machine `1`'s speed from `1 / 2` to `1` (lowering cost from `2` to `1`) **strictly increases**
   its fractional load `fracWork`, directly witnessing the corrected direction of Lemma 12.6
   (printed p. 307 reverses the inequality), while verifying `integral_work_coupledRoundAlloc`,
   ex-post `2`-approximation at both `α = 0` and `α = 1`, `coupledRoundMechanism_isDSIC`, and
   `coupledRoundMechanism_isIR`.
3. **Exercise 12.3 (`greedyRoundAlloc`):** Non-vacuous check of both the `2`-approximation
   (`relatedMakespan_greedyRoundAlloc_le`) and the non-monotonicity refutation
   (`not_isAntitoneWork_greedyRoundWork`).
4. **Andelman–Azar–Sorani deterministic `5`-approximation (Def. 12.9, Lem. 12.10, Thm. 12.11):**
   Non-vacuous `3`-machine, `4`-job witness instantiating `aasWork_isAntitoneWork`,
   `aasWork_hasIntegrableTail`, `aasMechanism_isDSIC`, `aasMechanism_isIR`, and
   `relatedMakespan_aasAlloc_le`, plus boundary checks for equal speeds (tie-breaking), zero-weight
   jobs (`w = ![2, 0]`), and single-machine instances (`Fin 1`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.RelatedSchedulingApprox

open MeasureTheory
open Cslib.GameTheory.Mechanism.RelatedScheduling

/-! ### 1. Lemma 12.3 & Exercise 12.3 (`3` machines, `4` jobs) -/

private def sampleW : Fin 4 → ℝ := ![4, 3, 2, 1]
private noncomputable def sampleC : Fin 3 → ℝ := ![1 / 2, 1, 2]

private theorem sampleW_nonneg : ∀ j : Fin 4, 0 ≤ sampleW j := fun j => by
  fin_cases j <;> norm_num [sampleW]

private theorem sampleC_pos : sampleC ∈ posCosts := fun i => by
  fin_cases i <;> norm_num [sampleC]

/-- Concrete check of Lemma 12.3, the two-sided estimate `T_LB ≤ OPT ≤ 2 T_LB`, Exercise 12.3,
Theorem 12.8 (`coupledRoundMechanism`), and Theorem 12.11 (`aasMechanism`) on `sampleW, sampleC`. -/
theorem sample3x4_mechanisms_nonvacuous :
    makespanLBOf sampleW sampleC ≤ optRelatedMakespan sampleW sampleC ∧
      optRelatedMakespan sampleW sampleC ≤ 2 * makespanLBOf sampleW sampleC ∧
      relatedMakespan sampleW sampleC (coupledRoundAlloc sampleW sampleC 0) ≤
        2 * makespanLBOf sampleW sampleC ∧
      relatedMakespan sampleW sampleC (coupledRoundAlloc sampleW sampleC (1 / 2)) ≤
        2 * makespanLBOf sampleW sampleC ∧
      relatedMakespan sampleW sampleC (coupledRoundAlloc sampleW sampleC 1) ≤
        2 * makespanLBOf sampleW sampleC ∧
      (∫ α in Set.Icc (0 : ℝ) 1, work sampleW (coupledRoundAlloc sampleW sampleC α) 1) =
        fracWork sampleW sampleC 1 ∧
      (coupledRoundMechanism (M := Fin 3) (J := Fin 4) sampleW).IsDSIC ∧
      (coupledRoundMechanism (M := Fin 3) (J := Fin 4) sampleW).IsIR ∧
      relatedMakespan sampleW sampleC (greedyRoundAlloc sampleW sampleC) ≤
        2 * optRelatedMakespan sampleW sampleC ∧
      ¬ IsAntitoneWork (fun c : Fin 3 → ℝ =>
          work sampleW (greedyRoundAlloc sampleW c)) ∧
      relatedMakespan sampleW sampleC (aasAlloc sampleW sampleC) ≤
        5 * optRelatedMakespan sampleW sampleC ∧
      (aasMechanism (M := Fin 3) (J := Fin 4) sampleW).IsDSIC ∧
      (aasMechanism (M := Fin 3) (J := Fin 4) sampleW).IsIR :=
  ⟨makespanLBOf_le_optRelatedMakespan sampleW_nonneg sampleC_pos,
   optRelatedMakespan_le_two_mul_makespanLBOf sampleW_nonneg sampleC_pos,
   relatedMakespan_coupledRoundAlloc_le sampleW_nonneg sampleC_pos le_rfl zero_le_one,
   relatedMakespan_coupledRoundAlloc_le sampleW_nonneg sampleC_pos (by norm_num) (by norm_num),
   relatedMakespan_coupledRoundAlloc_le sampleW_nonneg sampleC_pos zero_le_one le_rfl,
   integral_work_coupledRoundAlloc sampleW_nonneg sampleC_pos 1,
   coupledRoundMechanism_isDSIC sampleW_nonneg,
   coupledRoundMechanism_isIR sampleW_nonneg,
   relatedMakespan_greedyRoundAlloc_le sampleW_nonneg sampleC_pos,
   not_isAntitoneWork_greedyRoundWork,
   relatedMakespan_aasAlloc_le sampleW_nonneg sampleC_pos,
   aasMechanism_isDSIC sampleW_nonneg,
   aasMechanism_isIR sampleW_nonneg⟩

/-! ### 2. Lemma 12.6 Speed-Direction Check (Strict Increase on Speedup) -/

private def twoJobW : Fin 2 → ℝ := ![3, 2]
private def slowC : Fin 2 → ℝ := ![1, 2]
private def fastC : Fin 2 → ℝ := ![1, 1]

private theorem descOrderEquiv_fin2_eq_refl {f : Fin 2 → ℝ} (h : f 1 ≤ f 0) :
    descOrderEquiv f = Equiv.refl (Fin 2) := by
  have hanti : Antitone f := fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all
  ext i
  exact congrArg Fin.val (congrArg (fun e => e i) (descOrderEquiv_of_antitone hanti))

/-- Direct witness for the corrected direction of **Lemma 12.6** ([Lavi2007], p. 307):
on `w = ![3, 2]`, speeding up machine `1` from `s₁ = 1 / 2` (`c₁ = 2`) to `s₁' = 1` (`c₁' = 1`)
strictly increases its fractional work from `1` to `2` (`fracWork slowC 1 = 1 < 2`),
confirming `IsAntitoneWork` in unit costs (nondecreasing in speed) and refuting the printed p. 307
direction claim (`l'_i ≤ l_i` upon increasing `s_i`). -/
theorem lemma12_6_strict_increase_on_speedup :
    fracWork twoJobW slowC 1 < fracWork twoJobW fastC 1 := by
  have hjp : ∀ j : Fin 2, jobPrefix twoJobW j = (![3, 5] : Fin 2 → ℝ) j := fun j => by
    (fin_cases j <;> simp [jobPrefix, Finset.sum_filter, Fin.sum_univ_two, twoJobW]); norm_num
  have hT_slow : makespanLB twoJobW ![1, 1 / 2] = 4 := by
    have hsp : ∀ i : Fin 2,
        speedPrefix (![1, 1 / 2] : Fin 2 → ℝ) i = (![1, 3 / 2] : Fin 2 → ℝ) i := fun i => by
      (fin_cases i <;> simp [speedPrefix, Finset.sum_filter, Fin.sum_univ_two]); norm_num
    refine le_antisymm ?_ ?_
    · simp only [makespanLB, Finset.univ_nonempty, ↓reduceDIte, Finset.sup'_le_iff,
        Finset.mem_univ, forall_const]
      intro j
      fin_cases j
      · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans (max_le ?_ ?_)
        · norm_num [twoJobW]
        · rw [hjp, hsp]; norm_num
      · refine (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans (max_le ?_ ?_)
        · norm_num [twoJobW]
        · rw [hjp, hsp]; norm_num
    · refine le_trans ?_ (jobLB_le_makespanLB twoJobW ![1, 1 / 2] 1)
      simp only [jobLB, Finset.le_inf'_iff, Finset.mem_univ, forall_const]
      intro i
      fin_cases i
      · refine le_max_of_le_right ?_; rw [hjp, hsp]; norm_num
      · refine le_max_of_le_left ?_; norm_num [twoJobW]
  have hT_fast : makespanLB twoJobW ![1, 1] = 3 := by
    have hsp : ∀ i : Fin 2,
        speedPrefix (![1, 1] : Fin 2 → ℝ) i = (![1, 2] : Fin 2 → ℝ) i := fun i => by
      (fin_cases i <;> simp [speedPrefix, Finset.sum_filter, Fin.sum_univ_two]); norm_num
    refine le_antisymm ?_ ?_
    · simp only [makespanLB, Finset.univ_nonempty, ↓reduceDIte, Finset.sup'_le_iff,
        Finset.mem_univ, forall_const]
      intro j
      fin_cases j
      · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans (max_le ?_ ?_)
        · norm_num [twoJobW]
        · rw [hjp, hsp]; norm_num
      · refine (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans (max_le ?_ ?_)
        · norm_num [twoJobW]
        · rw [hjp, hsp]; norm_num
    · refine le_trans ?_ (jobLB_le_makespanLB twoJobW ![1, 1] 0)
      simp only [jobLB, Finset.le_inf'_iff, Finset.mem_univ, forall_const]
      intro i
      fin_cases i <;> refine le_max_of_le_left ?_ <;> norm_num [twoJobW]
  have hs_slow : (fun k : Fin 2 => (slowC k)⁻¹) = ![1, 1 / 2] := by
    funext k; fin_cases k <;> norm_num [slowC]
  have hs_fast : (fun k : Fin 2 => (fastC k)⁻¹) = ![1, 1] := by
    funext k; fin_cases k <;> norm_num [fastC]
  have heJ : descOrderEquiv twoJobW = Equiv.refl (Fin 2) :=
    descOrderEquiv_fin2_eq_refl (by norm_num [twoJobW])
  have heM_slow : descOrderEquiv (fun k : Fin 2 => (slowC k)⁻¹) = Equiv.refl (Fin 2) :=
    hs_slow ▸ descOrderEquiv_fin2_eq_refl (by norm_num)
  have heM_fast : descOrderEquiv (fun k : Fin 2 => (fastC k)⁻¹) = Equiv.refl (Fin 2) :=
    hs_fast ▸ descOrderEquiv_fin2_eq_refl (by norm_num)
  have h1 : fracWork twoJobW slowC 1 = 1 := by
    change fracLoadSorted (twoJobW ∘ descOrderEquiv twoJobW)
      ((fun k => (slowC k)⁻¹) ∘ descOrderEquiv (fun k => (slowC k)⁻¹))
      ((descOrderEquiv (fun k => (slowC k)⁻¹)).symm 1) = 1
    have hcomp : (fun k : Fin 2 => (slowC k)⁻¹) ∘ descOrderEquiv (fun k => (slowC k)⁻¹) =
        ![1, 1 / 2] := by
      rw [heM_slow]; exact hs_slow
    have hw_comp : twoJobW ∘ descOrderEquiv twoJobW = twoJobW := by
      rw [heJ]; rfl
    have hidx : (descOrderEquiv (fun k : Fin 2 => (slowC k)⁻¹)).symm 1 = 1 := by
      rw [heM_slow]; rfl
    rw [hcomp, hw_comp, hidx]
    change min (makespanLB twoJobW ![1, 1 / 2] * (![1, 1 / 2] : Fin 2 → ℝ) 1)
      (max 0 ((∑ j : Fin 2, twoJobW j) -
        makespanLB twoJobW ![1, 1 / 2] * speedBefore (![1, 1 / 2] : Fin 2 → ℝ) 1)) = 1
    rw [hT_slow]
    simp only [Fin.sum_univ_two, speedBefore, Finset.sum_filter, twoJobW]
    norm_num
  have h2 : fracWork twoJobW fastC 1 = 2 := by
    change fracLoadSorted (twoJobW ∘ descOrderEquiv twoJobW)
      ((fun k => (fastC k)⁻¹) ∘ descOrderEquiv (fun k => (fastC k)⁻¹))
      ((descOrderEquiv (fun k => (fastC k)⁻¹)).symm 1) = 2
    have hcomp : (fun k : Fin 2 => (fastC k)⁻¹) ∘ descOrderEquiv (fun k => (fastC k)⁻¹) =
        ![1, 1] := by
      rw [heM_fast]; exact hs_fast
    have hw_comp : twoJobW ∘ descOrderEquiv twoJobW = twoJobW := by
      rw [heJ]; rfl
    have hidx : (descOrderEquiv (fun k : Fin 2 => (fastC k)⁻¹)).symm 1 = 1 := by
      rw [heM_fast]; rfl
    rw [hcomp, hw_comp, hidx]
    change min (makespanLB twoJobW ![1, 1] * (![1, 1] : Fin 2 → ℝ) 1)
      (max 0 ((∑ j : Fin 2, twoJobW j) -
        makespanLB twoJobW ![1, 1] * speedBefore (![1, 1] : Fin 2 → ℝ) 1)) = 2
    rw [hT_fast]
    simp only [Fin.sum_univ_two, speedBefore, Finset.sum_filter, twoJobW]
    norm_num
  linarith

/-! ### 3. Boundary Checks: Zero-Weight Jobs, Equal Speeds, and Single Machine -/

/-- Boundary check with a zero-weight job (`w = ![2, 0]`) and equal machine speeds (`c = ![1, 1]`):
both `coupledRoundAlloc` and `aasAlloc` satisfy their makespan and incentive guarantees. -/
theorem boundary_zero_job_and_equal_speeds :
    let w : Fin 2 → ℝ := ![2, 0]
    let c : Fin 2 → ℝ := ![1, 1]
    relatedMakespan w c (coupledRoundAlloc w c (1 / 3)) ≤ 2 * makespanLBOf w c ∧
      relatedMakespan w c (aasAlloc w c) ≤ 5 * optRelatedMakespan w c ∧
      (coupledRoundMechanism (M := Fin 2) (J := Fin 2) w).IsDSIC ∧
      (aasMechanism (M := Fin 2) (J := Fin 2) w).IsDSIC := by
  intro w c
  have hw : ∀ j : Fin 2, 0 ≤ w j := fun j => by fin_cases j <;> norm_num [w]
  have hc : c ∈ posCosts := fun i => by fin_cases i <;> norm_num [c]
  exact ⟨relatedMakespan_coupledRoundAlloc_le hw hc (by norm_num) (by norm_num),
    relatedMakespan_aasAlloc_le hw hc,
    coupledRoundMechanism_isDSIC hw,
    aasMechanism_isDSIC hw⟩

/-- Single-machine boundary (`Fin 1`): both `coupledRoundAlloc` and `aasAlloc` satisfy their
makespan bounds and IR without `[Nontrivial M]`. -/
theorem boundary_single_machine :
    let w : Fin 3 → ℝ := ![5, 3, 1]
    let c : Fin 1 → ℝ := ![2]
    relatedMakespan w c (coupledRoundAlloc w c 0) ≤ 2 * makespanLBOf w c ∧
      relatedMakespan w c (aasAlloc w c) ≤ 5 * optRelatedMakespan w c ∧
      (coupledRoundMechanism (M := Fin 1) (J := Fin 3) w).IsIR ∧
      (aasMechanism (M := Fin 1) (J := Fin 3) w).IsIR := by
  intro w c
  have hw : ∀ j : Fin 3, 0 ≤ w j := fun j => by fin_cases j <;> norm_num [w]
  have hc : c ∈ posCosts := fun i => by fin_cases i; norm_num [c]
  exact ⟨relatedMakespan_coupledRoundAlloc_le hw hc le_rfl zero_le_one,
    relatedMakespan_aasAlloc_le hw hc,
    coupledRoundMechanism_isIR hw,
    aasMechanism_isIR hw⟩

private theorem descOrderEquiv_const_fin2 (v : ℝ) :
    let f : Fin 2 → ℝ := ![v, v]
    descOrderEquiv f 0 = 0 ∧ descOrderEquiv f 1 = 1 := by
  intro f
  have hf : ∀ i : Fin 2, f i = v := fun i => by fin_cases i <;> rfl
  have hrel : descRel f (descOrderEquiv f 0) (descOrderEquiv f 1) :=
    (le_iff_descRel f 0 1).mp (by decide)
  have hlt : descOrderEquiv f 0 < descOrderEquiv f 1 := by
    rcases hrel with h | ⟨_, hle⟩
    · simp [hf] at h
    · exact lt_of_le_of_ne hle fun heq => absurd ((descOrderEquiv f).injective heq) (by decide)
  have hval : (descOrderEquiv f 0).val < (descOrderEquiv f 1).val := hlt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

example :
    let f : Fin 2 → ℝ := ![1, 1]
    descOrderEquiv f 0 = 0 ∧ descOrderEquiv f 1 = 1 :=
  descOrderEquiv_const_fin2 1

private theorem makespanLB_ones_fin2 :
    makespanLB (![(1 : ℝ), 1] : Fin 2 → ℝ) ![1, 1] = 1 := by
  let p : Fin 2 → ℝ := ![1, 1]
  let s : Fin 2 → ℝ := ![1, 1]
  have hjp0 : jobPrefix p 0 = 1 := by
    simp [jobPrefix, Finset.sum_filter, p]
  have hjp1 : jobPrefix p 1 = 2 := by
    simp [jobPrefix, Finset.sum_filter, Fin.sum_univ_two, p]
    norm_num
  have hsp0 : speedPrefix s 0 = 1 := by
    simp [speedPrefix, Finset.sum_filter, s]
  have hsp1 : speedPrefix s 1 = 2 := by
    simp [speedPrefix, Finset.sum_filter, Fin.sum_univ_two, s]
    norm_num
  have hj : ∀ j : Fin 2, jobLB p s j = 1 := by
    intro j
    refine le_antisymm ?_ ?_
    · fin_cases j
      · exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans (by simp [p, s, hjp0, hsp0])
      · exact (Finset.inf'_le _ (Finset.mem_univ 1)).trans (by simp [p, s, hjp1, hsp1])
    · rw [jobLB, Finset.le_inf'_iff]
      intro i _
      fin_cases i <;> exact le_max_of_le_left (by fin_cases j <;> simp [p, s])
  refine le_antisymm ?_ ?_
  · simp only [makespanLB]
    split_ifs
    · rw [Finset.sup'_le_iff]
      intro j _
      exact (hj j).le
    · norm_num
  · simp only [makespanLB]
    split_ifs with hne
    · exact (hj 0).ge.trans (Finset.le_sup' (jobLB p s) (Finset.mem_univ 0))
    · exact False.elim (hne Finset.univ_nonempty)

example :
    let p : Fin 2 → ℝ := ![1, 1]
    let s : Fin 2 → ℝ := ![1, 1]
    fracJobWork p s 0 0 = 1 ∧ fracJobWork p s 0 1 = 0 ∧
      coupledRoundSorted p s 0 0 = 0 := by
  intro p s
  have hjp0 : jobPrefix p 0 = 1 := by
    simp [jobPrefix, Finset.sum_filter, p]
  have hsp0 : speedPrefix s 0 = 1 := by
    simp [speedPrefix, Finset.sum_filter, s]
  have hsp1 : speedPrefix s 1 = 2 := by
    simp [speedPrefix, Finset.sum_filter, Fin.sum_univ_two, s]
    norm_num
  have hsb0 : speedBefore s 0 = 0 := by
    simp [speedBefore]
  have hsb1 : speedBefore s 1 = 1 := by
    simp [speedBefore, Finset.sum_filter, s]
  have hT : makespanLB p s = 1 := makespanLB_ones_fin2
  have hfw00 : fracJobWork p s 0 0 = 1 := by
    rw [fracJobWork_eq, hT, hjp0, hsp0, hsb0]
    norm_num [p]
  have hfw01 : fracJobWork p s 0 1 = 0 := by
    rw [fracJobWork_eq, hT, hjp0, hsp1, hsb1]
    norm_num [p]
  have hp : ∀ j : Fin 2, 0 ≤ p j := fun j => by fin_cases j <;> norm_num [p]
  have hs : ∀ i : Fin 2, 0 < s i := fun i => by fin_cases i <;> norm_num [s]
  have hspec := firstFracMachine_spec hp hs (show 0 < p 0 by norm_num [p])
  have hf0 : firstFracMachine p s 0 = 0 := by
    by_cases h0 : firstFracMachine p s 0 = 0
    · exact h0
    · have h1 : firstFracMachine p s 0 = 1 :=
        Fin.ext (by have := (firstFracMachine p s 0).isLt; have := Fin.val_ne_of_ne h0; omega)
      have := hspec.1
      rw [h1, hfw01] at this
      linarith
  have hcr : coupledRoundSorted p s 0 0 = 0 := by
    have hfull : fracJobWork p s 0 (firstFracMachine p s 0) = p 0 := by
      rw [hf0, hfw00]
      simp [p]
    rw [coupledRoundSorted_eq_firstFracMachine p s (Or.inr hfull) zero_le_one, hf0]
  exact ⟨hfw00, hfw01, hcr⟩

private theorem descOrderEquiv_strict_fin2 {f : Fin 2 → ℝ} (h : f 1 < f 0)
    {r₀ r₁ : Fin (Fintype.card (Fin 2))} (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1) :
    descOrderEquiv f r₀ = 0 ∧ descOrderEquiv f r₁ = 1 := by
  have hrel : descRel f (descOrderEquiv f r₀) (descOrderEquiv f r₁) :=
    (le_iff_descRel f r₀ r₁).mp (by simp only [Fin.le_def, hr₀, hr₁]; decide)
  have hne_r : r₀ ≠ r₁ := fun heq => by have := congrArg Fin.val heq; omega
  have hlt : descOrderEquiv f r₀ < descOrderEquiv f r₁ := by
    rcases hrel with hlt | ⟨_, hle⟩
    · by_cases h0 : descOrderEquiv f r₀ = 0
      · have h1 : descOrderEquiv f r₁ = 1 := by
          have hne := (descOrderEquiv f).injective.ne hne_r
          rw [h0] at hne
          exact Fin.ext (by
            have := (descOrderEquiv f r₁).isLt
            have := Fin.val_ne_of_ne hne
            omega)
        rw [h0, h1]
        decide
      · have h0' : descOrderEquiv f r₀ = 1 :=
          Fin.ext (by have := (descOrderEquiv f r₀).isLt; have := Fin.val_ne_of_ne h0; omega)
        have h1 : descOrderEquiv f r₁ = 0 := by
          have hne := (descOrderEquiv f).injective.ne hne_r
          rw [h0'] at hne
          exact Fin.ext (by
            have := (descOrderEquiv f r₁).isLt
            have := Fin.val_ne_of_ne hne
            omega)
        rw [h0', h1] at hlt
        linarith
    · exact lt_of_le_of_ne hle fun heq => absurd ((descOrderEquiv f).injective heq) hne_r
  have hval : (descOrderEquiv f r₀).val < (descOrderEquiv f r₁).val := hlt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private theorem makespanLB_aas_one_two {d : Fin 2 → ℝ} (hd0 : d 0 = 8 / 5) (hd1 : d 1 = 2 / 5)
    (p : Fin (Fintype.card (Fin 1)) → ℝ) (hp_all : ∀ k, p k = 1) :
    makespanLB p (d ∘ descOrderEquiv d) = 5 / 8 := by
  have hcard1 : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
  have hcard2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  let j₀ : Fin (Fintype.card (Fin 1)) := ⟨0, by omega⟩
  let r₀ : Fin (Fintype.card (Fin 2)) := ⟨0, by omega⟩
  let r₁ : Fin (Fintype.card (Fin 2)) := ⟨1, by omega⟩
  have hed := descOrderEquiv_strict_fin2 (by linarith : d 1 < d 0) (r₀ := r₀) (r₁ := r₁) rfl rfl
  have hjp0 : jobPrefix p j₀ = 1 := by
    have hfilt : (Finset.univ.filter fun k : Fin (Fintype.card (Fin 1)) => k ≤ j₀) = {j₀} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
        Fin.ext_iff]
      dsimp [j₀]
      have := k.isLt
      omega
    simp [jobPrefix, hfilt, hp_all j₀]
  have hsp0 : speedPrefix (d ∘ descOrderEquiv d) r₀ = 8 / 5 := by
    have hfilt : (Finset.univ.filter fun r : Fin (Fintype.card (Fin 2)) => r ≤ r₀) = {r₀} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
        Fin.ext_iff]
      dsimp [r₀]
      omega
    simp [speedPrefix, hfilt, hed.1, hd0]
  have hj0 : jobLB p (d ∘ descOrderEquiv d) j₀ = 5 / 8 := by
    refine le_antisymm ?_ ?_
    · refine (Finset.inf'_le _ (Finset.mem_univ r₀)).trans ?_
      simp [hp_all j₀, hed.1, hd0, hjp0, hsp0]
    · rw [jobLB, Finset.le_inf'_iff]
      intro r _
      by_cases hr : r.val = 0
      · have hrr : r = r₀ := Fin.ext hr
        subst hrr
        exact le_max_of_le_left (by simp [hp_all j₀, hed.1, hd0])
      · have hrr : r = r₁ := Fin.ext (by dsimp [r₁]; have := r.isLt; omega)
        subst hrr
        exact le_max_of_le_left (by simp [hp_all j₀, hed.2, hd1]; norm_num)
  have hu : (Finset.univ : Finset (Fin (Fintype.card (Fin 1)))) = {j₀} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
    dsimp [j₀]
    have := k.isLt
    omega
  simp [makespanLB, hu, hj0]

private theorem aasVirtual_ones_fin2 {s : Fin 2 → ℝ} (hs : s = ![1, 1]) :
    let d := aasVirtualSpeedFrom (descOrderEquiv s ⟨0, Fintype.card_pos⟩) s
    d 0 = 8 / 5 ∧ d 1 = 2 / 5 := by
  subst hs
  have hcard2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  let r₀ : Fin (Fintype.card (Fin 2)) := ⟨0, by omega⟩
  have hi0 : descOrderEquiv (![1, 1] : Fin 2 → ℝ) ⟨0, Fintype.card_pos⟩ = 0 := by
    change descOrderEquiv (![1, 1] : Fin 2 → ℝ) r₀ = 0
    exact (descOrderEquiv_const_fin2 1).1
  have hexp : aasExponent 1 1 = 1 := by
    rw [aasExponent]
    split_ifs with h
    · rw [Nat.find_eq_iff]
      exact ⟨⟨le_rfl, by norm_num⟩, fun m hm => by omega⟩
    · exfalso
      exact h ⟨by norm_num, by norm_num⟩
  constructor
  · rw [hi0, aasVirtualSpeedFrom]
    simp
  · rw [hi0, aasVirtualSpeedFrom]
    simp [hexp]

private theorem aasEndIdx_one_two {d : Fin 2 → ℝ} (hd0 : d 0 = 8 / 5) (hd1 : d 1 = 2 / 5)
    (p : Fin (Fintype.card (Fin 1)) → ℝ) (hp_all : ∀ k, p k = 1) :
    let cap : Fin (Fintype.card (Fin 2)) → ℝ :=
      fun r => makespanLB p (d ∘ descOrderEquiv d) * (d ∘ descOrderEquiv d) r
    aasEndIdx p cap 1 = 1 := by
  intro cap
  have hcard1 : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
  have hcard2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  let r₀ : Fin (Fintype.card (Fin 2)) := ⟨0, by omega⟩
  have hed := descOrderEquiv_strict_fin2 (by linarith : d 1 < d 0)
    (r₀ := r₀) (r₁ := ⟨1, by omega⟩) rfl rfl
  have hT := makespanLB_aas_one_two hd0 hd1 p hp_all
  have hcap0 : cap r₀ = 1 := by
    simp only [cap, hT, Function.comp_apply, hed.1, hd0]
    norm_num
  simp only [aasEndIdx, show (0 : ℕ) < Fintype.card (Fin 2) by omega, ↓reduceDIte, aasNextEnd]
  rw [show (⟨0, by omega⟩ : Fin (Fintype.card (Fin 2))) = r₀ by rfl, hcap0, Nat.find_eq_iff]
  refine ⟨Or.inl hcard1.symm, fun m hm => ?_⟩
  have hm0 : m = 0 := by omega
  subst hm0
  simp [prefixSumNat]

private theorem aasAlloc_one_two :
    aasAlloc (![(1 : ℝ)] : Fin 1 → ℝ) ![1, 1] 0 = 0 := by
  let w : Fin 1 → ℝ := ![1]
  let c : Fin 2 → ℝ := ![1, 1]
  have hcard1 : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
  have hcard2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  let j₀ : Fin (Fintype.card (Fin 1)) := ⟨0, by omega⟩
  let r₀ : Fin (Fintype.card (Fin 2)) := ⟨0, by omega⟩
  let s : Fin 2 → ℝ := fun k => (c k)⁻¹
  have hs_eq : s = ![1, 1] := by ext i; fin_cases i <;> norm_num [s, c]
  have hvd := aasVirtual_ones_fin2 hs_eq
  let d := aasVirtualSpeedFrom (descOrderEquiv s ⟨0, Fintype.card_pos⟩) s
  change d 0 = 8 / 5 ∧ d 1 = 2 / 5 at hvd
  have hed := descOrderEquiv_strict_fin2 (by linarith : d 1 < d 0)
    (r₀ := r₀) (r₁ := ⟨1, by omega⟩) rfl rfl
  let p : Fin (Fintype.card (Fin 1)) → ℝ := w ∘ descOrderEquiv w
  have hp_all : ∀ k, p k = 1 := fun k => by
    have : descOrderEquiv w k = 0 := Fin.eq_zero _
    simp [p, this, w]
  have hnext := aasEndIdx_one_two hvd.1 hvd.2 p hp_all
  dsimp only at hnext
  let cap : Fin (Fintype.card (Fin 2)) → ℝ :=
    fun r => makespanLB p (d ∘ descOrderEquiv d) * (d ∘ descOrderEquiv d) r
  have hlt1 : ((descOrderEquiv w).symm 0).val < aasEndIdx p cap (Fintype.card (Fin 2)) := by
    have hj_val : ((descOrderEquiv w).symm 0).val = 0 := by
      have := ((descOrderEquiv w).symm 0).isLt
      omega
    rw [hj_val, congrArg (aasEndIdx p cap) hcard2]
    have hstep : aasEndIdx p cap 2 = aasNextEnd p (aasEndIdx p cap 1) (cap ⟨1, by omega⟩) := by
      simp only [aasEndIdx, show (1 : ℕ) < Fintype.card (Fin 2) by omega, ↓reduceDIte]
    rw [hstep, aasNextEnd]
    have hspec := Nat.find_spec
      (exists_aasNextEnd p (aasEndIdx p cap 1) (cap ⟨1, by omega⟩))
    rcases hspec with h | ⟨hle, _⟩
    · rw [h, hcard1]
      decide
    · exact Nat.lt_of_lt_of_le (by rw [hnext]; norm_num) hle
  have h00 : (descOrderEquiv w).symm 0 = j₀ :=
    Fin.ext (by have := ((descOrderEquiv w).symm 0).isLt; omega)
  have hass : aasAssignSorted p cap ((descOrderEquiv w).symm 0) = r₀ := by
    rw [aasAssignSorted_eq_iff_lt p cap hlt1 r₀]
    refine ⟨?_, ?_⟩
    · simp [aasEndIdx, r₀]
    · simp only [r₀]
      rw [h00, hnext]
      simp [j₀]
  change descOrderEquiv d (aasAssignSorted p cap ((descOrderEquiv w).symm 0)) = 0
  rw [hass, hed.1]

private theorem aasWork_one_two :
    aasWork (![(1 : ℝ)] : Fin 1 → ℝ) ![1, 1] 0 = 1 := by
  let w : Fin 1 → ℝ := ![1]
  let c : Fin 2 → ℝ := ![1, 1]
  have hw : ∀ j : Fin 1, 0 ≤ w j := fun j => by fin_cases j; norm_num [w]
  have hc : c ∈ posCosts := fun i => by fin_cases i <;> norm_num [c]
  have hwa := work_aasAlloc_eq hw hc 0
  have hcard1 : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
  have hcard2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  let j₀ : Fin (Fintype.card (Fin 1)) := ⟨0, by omega⟩
  let r₀ : Fin (Fintype.card (Fin 2)) := ⟨0, by omega⟩
  let s : Fin 2 → ℝ := fun k => (c k)⁻¹
  have hs_eq : s = ![1, 1] := by ext i; fin_cases i <;> norm_num [s, c]
  have hvd := aasVirtual_ones_fin2 hs_eq
  let d := aasVirtualSpeedFrom (descOrderEquiv s ⟨0, Fintype.card_pos⟩) s
  change d 0 = 8 / 5 ∧ d 1 = 2 / 5 at hvd
  have hed := descOrderEquiv_strict_fin2 (by linarith : d 1 < d 0)
    (r₀ := r₀) (r₁ := ⟨1, by omega⟩) rfl rfl
  let p : Fin (Fintype.card (Fin 1)) → ℝ := w ∘ descOrderEquiv w
  have hp_all : ∀ k, p k = 1 := fun k => by
    have : descOrderEquiv w k = 0 := Fin.eq_zero _
    simp [p, this, w]
  let cap : Fin (Fintype.card (Fin 2)) → ℝ :=
    fun r => makespanLB p (d ∘ descOrderEquiv d) * (d ∘ descOrderEquiv d) r
  have hnext := aasEndIdx_one_two hvd.1 hvd.2 p hp_all
  dsimp only at hnext
  have hsymm : (descOrderEquiv d).symm 0 = r₀ := by
    rw [Equiv.symm_apply_eq]
    exact hed.1.symm
  have h0 : aasEndIdx p cap 0 = 0 := by simp [aasEndIdx]
  have hpre0 : prefixSumNat p 0 = 0 := by simp [prefixSumNat]
  have hpre1 : prefixSumNat p 1 = 1 := by
    have hfilt : (Finset.univ.filter fun j : Fin (Fintype.card (Fin 1)) => j.val < 1) = {j₀} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      dsimp [j₀]
      have := k.isLt
      omega
    rw [prefixSumNat, hfilt]
    simp [hp_all j₀]
  change aasEndIdx p cap 1 = 1 at hnext
  change aasWork w c 0 =
    prefixSumNat p (aasEndIdx p cap (((descOrderEquiv d).symm 0).val + 1)) -
      prefixSumNat p (aasEndIdx p cap ((descOrderEquiv d).symm 0).val) at hwa
  rw [hwa, hsymm]
  change prefixSumNat p (aasEndIdx p cap 1) - prefixSumNat p (aasEndIdx p cap 0) = 1
  rw [hnext, h0, hpre1, hpre0, sub_zero]

example :
    let w : Fin 1 → ℝ := ![1]
    let c : Fin 2 → ℝ := ![1, 1]
    aasAlloc w c 0 = 0 ∧ aasWork w c 0 = 1 ∧
      relatedMakespan w c (aasAlloc w c) ≤ 5 * makespanLBOf w c := by
  intro w c
  have hw : ∀ j : Fin 1, 0 ≤ w j := fun j => by fin_cases j; norm_num [w]
  have hc : c ∈ posCosts := fun i => by fin_cases i <;> norm_num [c]
  exact ⟨aasAlloc_one_two, aasWork_one_two, relatedMakespan_aasAlloc_le_makespanLBOf hw hc⟩

end CslibFrontierTests.GameTheory.RelatedSchedulingApprox
