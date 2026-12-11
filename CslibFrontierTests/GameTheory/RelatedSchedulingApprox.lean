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
5. **External-module unfolding & computation checks:** Downstream `module` evaluation (without
   `import all`) of `descOrderEquiv` (unsorted and tied vectors), `fracJobWork`,
   `coupledRoundSorted`, `coupledRoundAlloc`, `greedyRoundAlloc`, `aasAlloc` (distinct and equal
   speeds), `aasWork`, `aasExponent` (`k ≥ 2`), `aasNextEnd` (`e < n`), and
   `relatedMakespan_aasAlloc_le_makespanLBOf`.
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

private theorem descOrderEquiv_fin2_id {f : Fin 2 → ℝ} (h : f 1 ≤ f 0) :
    descOrderEquiv f = finCongr (Fintype.card_fin 2) :=
  descOrderEquiv_of_antitone fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all

private theorem descOrderEquiv_fin2_eq_refl {f : Fin 2 → ℝ} (h : f 1 ≤ f 0) :
    descOrderEquiv f = Equiv.refl (Fin 2) := by
  ext i
  exact congrArg Fin.val (congrArg (fun e => e i) (descOrderEquiv_fin2_id h))

private theorem fin3_cases_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i; decide

private theorem fin2_cases_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  revert i; decide

private theorem jobPrefix_twoJobW :
    ∀ j : Fin 2, jobPrefix twoJobW j = (![3, 5] : Fin 2 → ℝ) j := fun j => by
  (fin_cases j <;> simp [jobPrefix, Finset.sum_filter, Fin.sum_univ_two, twoJobW]); norm_num

private theorem jobBefore_twoJobW :
    ∀ j : Fin 2, jobBefore twoJobW j = (![0, 3] : Fin 2 → ℝ) j := fun j => by
  fin_cases j <;> simp [jobBefore, Finset.sum_filter, twoJobW]

private theorem speedPrefix_fin2 (s : Fin 2 → ℝ) :
    ∀ i : Fin 2, speedPrefix s i = (![s 0, s 0 + s 1] : Fin 2 → ℝ) i := fun i => by
  fin_cases i <;> simp [speedPrefix, Finset.sum_filter, Fin.sum_univ_two]

private theorem speedBefore_fin2 (s : Fin 2 → ℝ) :
    ∀ i : Fin 2, speedBefore s i = (![0, s 0] : Fin 2 → ℝ) i := fun i => by
  fin_cases i <;> simp [speedBefore, Finset.sum_filter]

private theorem makespanLB_twoJobW_eq {s : Fin 2 → ℝ} {T : ℝ}
    (h_ub : ∀ j : Fin 2, ∃ i : Fin 2,
      max (twoJobW j / s i) (jobPrefix twoJobW j / speedPrefix s i) ≤ T)
    (h_lb : ∃ j : Fin 2, ∀ i : Fin 2,
      T ≤ max (twoJobW j / s i) (jobPrefix twoJobW j / speedPrefix s i)) :
    makespanLB twoJobW s = T := by
  refine le_antisymm ?_ ?_
  · simp only [makespanLB, Finset.univ_nonempty, ↓reduceDIte, Finset.sup'_le_iff,
      Finset.mem_univ, forall_const]
    intro j
    obtain ⟨i, hi⟩ := h_ub j
    exact (Finset.inf'_le _ (Finset.mem_univ i)).trans hi
  · obtain ⟨j, hj⟩ := h_lb
    refine le_trans ?_ (jobLB_le_makespanLB twoJobW s j)
    simp only [jobLB, Finset.le_inf'_iff, Finset.mem_univ, forall_const]
    exact hj

private theorem makespanLB_twoJobW_slow : makespanLB twoJobW ![1, 1 / 2] = 4 :=
  makespanLB_twoJobW_eq
    (fun j => by
      rcases fin2_cases_eq j with rfl | rfl
      · exact ⟨0, by rw [jobPrefix_twoJobW, speedPrefix_fin2]; norm_num [twoJobW]⟩
      · exact ⟨1, by rw [jobPrefix_twoJobW, speedPrefix_fin2]; norm_num [twoJobW]⟩)
    ⟨1, fun i => by
      rcases fin2_cases_eq i with rfl | rfl <;>
        rw [jobPrefix_twoJobW, speedPrefix_fin2] <;> norm_num [twoJobW]⟩

/-- Direct witness for the corrected direction of **Lemma 12.6** ([Lavi2007], p. 307):
on `w = ![3, 2]`, speeding up machine `1` from `s₁ = 1 / 2` (`c₁ = 2`) to `s₁' = 1`
(`c₁' = 1`) strictly increases its fractional work from `1` to `2`
(`fracWork slowC 1 = 1 < 2`), confirming `IsAntitoneWork` in unit costs (nondecreasing in
speed) and refuting the printed p. 307 direction claim (`l'_i ≤ l_i` upon increasing `s_i`). -/
theorem lemma12_6_strict_increase_on_speedup :
    fracWork twoJobW slowC 1 < fracWork twoJobW fastC 1 := by
  have hT_slow : makespanLB twoJobW ![1, 1 / 2] = 4 := makespanLB_twoJobW_slow
  have hT_fast : makespanLB twoJobW ![1, 1] = 3 :=
    makespanLB_twoJobW_eq
      (fun j => by
        rcases fin2_cases_eq j with rfl | rfl
        · exact ⟨0, by rw [jobPrefix_twoJobW, speedPrefix_fin2]; norm_num [twoJobW]⟩
        · exact ⟨1, by rw [jobPrefix_twoJobW, speedPrefix_fin2]; norm_num [twoJobW]⟩)
      ⟨0, fun i => le_max_of_le_left (by
        rcases fin2_cases_eq i with rfl | rfl <;> norm_num [twoJobW])⟩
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

/-! ### 4. External-Module Unfolding & Computation Tests -/

private theorem descOrderEquiv_fin3_eq_perm (f : Fin 3 → ℝ) (e : Fin 3 ≃ Fin 3)
    (hanti : ∀ a b : Fin 3, a ≤ b → f (e b) ≤ f (e a))
    (htie : ∀ a b : Fin 3, a < b → f (e a) = f (e b) → e a < e b) :
    descOrderEquiv f = (finCongr (Fintype.card_fin 3)).trans e :=
  (descOrderEquiv_eq_iff f _).mpr
    ⟨fun _ _ hab => hanti _ _ hab, fun _ _ hab heq => htie _ _ hab heq⟩

private theorem aasVirtualSpeedFrom_fin2_one {s1 : ℝ} (hs1 : 2 / 5 ≤ s1) :
    aasVirtualSpeedFrom 0 (![1, s1] : Fin 2 → ℝ) = ![8 / 5, 2 / 5] := by
  have hexp : aasExponent 1 s1 = 1 :=
    (aasExponent_eq_iff zero_lt_one (by linarith)).mpr
      ⟨le_rfl, by norm_num; exact hs1, fun h => absurd h (by decide)⟩
  funext i; rcases fin2_cases_eq i with rfl | rfl
  · rw [aasVirtualSpeedFrom, ite_eq_left rfl]; norm_num
  · rw [aasVirtualSpeedFrom, ite_eq_right (by decide), hexp, pow_one]; norm_num

private theorem aasAssignSorted_eq_zero_of_end1 {n : ℕ} (p : Fin n → ℝ) (cap : Fin 2 → ℝ)
    (hend1 : aasEndIdx p cap 1 = n) (j : Fin n) :
    aasAssignSorted p cap j = 0 := by
  have hlt1 : j.val < aasEndIdx p cap 1 := by rw [hend1]; exact j.isLt
  have hlt2 : j.val < aasEndIdx p cap 2 :=
    lt_of_lt_of_le hlt1 (aasEndIdx_mono p cap (by decide))
  exact (aasAssignSorted_eq_iff_lt p cap hlt2 0).mpr ⟨Nat.zero_le _, hlt1⟩

/-- Downstream computation of `descOrderEquiv` on an unsorted vector `![1, 3, 2]` and a vector with
ties `![2, 5, 5]`, verifying descending score ordering and smaller-index tie-breaking via
`descOrderEquiv_eq_iff` and `descOrderEquiv_zero_eq_iff`. -/
theorem descOrderEquiv_unsorted_and_ties :
    let u : Fin 3 → ℝ := ![1, 3, 2]
    let t : Fin 3 → ℝ := ![2, 5, 5]
    descOrderEquiv u 0 = 1 ∧ descOrderEquiv u 1 = 2 ∧ descOrderEquiv u 2 = 0 ∧
      descOrderEquiv t 0 = 1 ∧ descOrderEquiv t 1 = 2 ∧ descOrderEquiv t 2 = 0 ∧
      descOrderEquiv t ⟨0, Fintype.card_pos⟩ = 1 := by
  intro u t
  let e : Fin 3 ≃ Fin 3 :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := fun i => by rcases fin3_cases_eq i with rfl | rfl | rfl <;> rfl
      right_inv := fun i => by rcases fin3_cases_eq i with rfl | rfl | rfl <;> rfl }
  have heu : descOrderEquiv u = (finCongr (Fintype.card_fin 3)).trans e :=
    descOrderEquiv_fin3_eq_perm u e
      (fun a b hab => by
        rcases fin3_cases_eq a with rfl | rfl | rfl <;>
          rcases fin3_cases_eq b with rfl | rfl | rfl <;>
          first | exact absurd hab (by decide) | norm_num [u, e])
      (fun a b hab heq => by
        rcases fin3_cases_eq a with rfl | rfl | rfl <;>
          rcases fin3_cases_eq b with rfl | rfl | rfl <;>
          first | exact absurd hab (by decide) | exact absurd heq (by norm_num [u, e]))
  have het : descOrderEquiv t = (finCongr (Fintype.card_fin 3)).trans e :=
    descOrderEquiv_fin3_eq_perm t e
      (fun a b hab => by
        rcases fin3_cases_eq a with rfl | rfl | rfl <;>
          rcases fin3_cases_eq b with rfl | rfl | rfl <;>
          first | exact absurd hab (by decide) | norm_num [t, e])
      (fun a b hab heq => by
        rcases fin3_cases_eq a with rfl | rfl | rfl <;>
          rcases fin3_cases_eq b with rfl | rfl | rfl <;>
          first | exact absurd hab (by decide) | decide | exact absurd heq (by norm_num [t, e]))
  have ht0 : descOrderEquiv t ⟨0, Fintype.card_pos⟩ = 1 := by
    rw [descOrderEquiv_zero_eq_iff]
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · rcases fin3_cases_eq x with rfl | rfl | rfl <;> norm_num [t]
    · rcases fin3_cases_eq x with rfl | rfl | rfl
      · exact absurd hx (by norm_num [t])
      · decide
      · decide
  have hval : ∀ k : Fin 3, ((finCongr (Fintype.card_fin 3)).trans e) k = e k :=
    fun k => congrArg e (Fin.ext (by simp))
  exact ⟨by rw [heu, hval]; rfl, by rw [heu, hval]; rfl, by rw [heu, hval]; rfl,
    by rw [het, hval]; rfl, by rw [het, hval]; rfl, by rw [het, hval]; rfl, ht0⟩

/-- Downstream unfolding and evaluation of `fracJobWork`, `coupledRoundSorted`, `coupledRoundAlloc`,
and `greedyRoundAlloc` from outside the defining `module` on `twoJobW = ![3, 2]`,
`slowC = ![1, 2]`. -/
theorem fracJobWork_coupledRound_downstream_eval :
    let s : Fin 2 → ℝ := ![1, 1 / 2]
    fracJobWork twoJobW s 0 0 = 3 ∧
      fracJobWork twoJobW s 0 1 = 0 ∧
      fracJobWork twoJobW s 1 0 = 1 ∧
      fracJobWork twoJobW s 1 1 = 1 ∧
      coupledRoundSorted twoJobW s (1 / 4) 0 = 0 ∧
      coupledRoundSorted twoJobW s (1 / 4) 1 = 0 ∧
      coupledRoundSorted twoJobW s (3 / 4) 1 = 1 ∧
      coupledRoundAlloc twoJobW slowC (3 / 4) 1 = 1 ∧
      greedyRoundAlloc twoJobW slowC 1 = 0 := by
  intro s
  have hT := makespanLB_twoJobW_slow
  have hjp := jobPrefix_twoJobW
  have hjb := jobBefore_twoJobW
  have hsp := speedPrefix_fin2 s
  have hsb := speedBefore_fin2 s
  have hfw00 : fracJobWork twoJobW s 0 0 = 3 := by
    rw [fracJobWork, hT, hjp, hjb, hsp, hsb]; norm_num
  have hfw01 : fracJobWork twoJobW s 0 1 = 0 := by
    rw [fracJobWork, hT, hjp, hjb, hsp, hsb]; norm_num
  have hfw10 : fracJobWork twoJobW s 1 0 = 1 := by
    rw [fracJobWork, hT, hjp, hjb, hsp, hsb]; norm_num
  have hfw11 : fracJobWork twoJobW s 1 1 = 1 := by
    rw [fracJobWork, hT, hjp, hjb, hsp, hsb]; norm_num
  have hfm0 : firstFracMachine twoJobW s 0 = 0 :=
    firstFracMachine_eq_of_pos (by rw [hfw00]; norm_num) fun _ hk => absurd hk (Nat.not_lt_zero _)
  have hfm1 : firstFracMachine twoJobW s 1 = 0 :=
    firstFracMachine_eq_of_pos (by rw [hfw10]; norm_num) fun _ hk => absurd hk (Nat.not_lt_zero _)
  have hfr0 : firstFracRatio twoJobW s 0 = 1 := by
    rw [firstFracRatio, ite_eq_right (by norm_num [twoJobW]), hfm0, hfw00]; norm_num [twoJobW]
  have hfr1 : firstFracRatio twoJobW s 1 = 1 / 2 := by
    rw [firstFracRatio, ite_eq_right (by norm_num [twoJobW]), hfm1, hfw10]; norm_num [twoJobW]
  have hcr0 : coupledRoundSorted twoJobW s (1 / 4) 0 = 0 := by
    rw [coupledRoundSorted, hfr0, ite_eq_left (by norm_num), hfm0]
  have hcr1_le : coupledRoundSorted twoJobW s (1 / 4) 1 = 0 := by
    rw [coupledRoundSorted, hfr1, ite_eq_left (by norm_num), hfm1]
  have hcr1_gt : coupledRoundSorted twoJobW s (3 / 4) 1 = 1 := by
    rw [coupledRoundSorted, hfm1, hfr1, ite_eq_right (by norm_num), dite_eq_left (by decide)]; rfl
  have hs_slow : (fun k : Fin 2 => (slowC k)⁻¹) = s := by
    funext k; rcases fin2_cases_eq k with rfl | rfl <;> norm_num [slowC, s]
  have heJ_id : descOrderEquiv twoJobW = finCongr (Fintype.card_fin 2) :=
    descOrderEquiv_fin2_id (by norm_num [twoJobW])
  have heM_id : descOrderEquiv (fun k : Fin 2 => (slowC k)⁻¹) = finCongr (Fintype.card_fin 2) :=
    hs_slow ▸ descOrderEquiv_fin2_id (by norm_num [s])
  have hca : coupledRoundAlloc twoJobW slowC (3 / 4) 1 = 1 := by
    rw [coupledRoundAlloc]; dsimp only; rw [heJ_id, heM_id, hs_slow]
    refine Fin.ext ?_
    change (coupledRoundSorted (m := 2) (n := 2) twoJobW s (3 / 4) 1).val = (1 : Fin 2).val
    rw [hcr1_gt]
  have hgr : greedyRoundAlloc twoJobW slowC 1 = 0 := by
    rw [greedyRoundAlloc, coupledRoundAlloc]; dsimp only; rw [heJ_id, heM_id, hs_slow]
    refine Fin.ext ?_
    change (coupledRoundSorted (m := 2) (n := 2) twoJobW s 0 1).val = (0 : Fin 2).val
    rw [coupledRoundSorted_zero_eq_firstFracMachine (by norm_num [twoJobW]), hfm1]
  exact ⟨hfw00, hfw01, hfw10, hfw11, hcr0, hcr1_le, hcr1_gt, hca, hgr⟩

/-- Downstream unfolding and evaluation of `aasAlloc`, `aasWork`, `makespanLBOf`, and
`relatedMakespan` on `twoJobW = ![3, 2]`, `slowC = ![1, 2]`. -/
theorem aasAlloc_downstream_eval_and_bound :
    aasAlloc twoJobW slowC 0 = 0 ∧
      aasAlloc twoJobW slowC 1 = 0 ∧
      aasWork twoJobW slowC 0 = 5 ∧
      aasWork twoJobW slowC 1 = 0 ∧
      makespanLBOf twoJobW slowC = 4 ∧
      relatedMakespan twoJobW slowC (aasAlloc twoJobW slowC) = 5 := by
  have hs_slow : (fun k : Fin 2 => (slowC k)⁻¹) = (![1, 1 / 2] : Fin 2 → ℝ) := by
    funext k; rcases fin2_cases_eq k with rfl | rfl <;> norm_num [slowC]
  have heJ_id : descOrderEquiv twoJobW = finCongr (Fintype.card_fin 2) :=
    descOrderEquiv_fin2_id (by norm_num [twoJobW])
  have heM_id : descOrderEquiv (fun k : Fin 2 => (slowC k)⁻¹) = finCongr (Fintype.card_fin 2) :=
    hs_slow ▸ descOrderEquiv_fin2_id (by norm_num)
  have hi0 : descOrderEquiv (fun k : Fin 2 => (slowC k)⁻¹) ⟨0, Fintype.card_pos⟩ = 0 := by
    rw [heM_id]; rfl
  have hd_eq : aasVirtualSpeedFrom 0 (![1, 1 / 2] : Fin 2 → ℝ) = ![8 / 5, 2 / 5] :=
    aasVirtualSpeedFrom_fin2_one (by norm_num)
  let d : Fin 2 → ℝ := ![8 / 5, 2 / 5]
  have hed : descOrderEquiv d = finCongr (Fintype.card_fin 2) :=
    descOrderEquiv_fin2_id (by norm_num [d])
  have hTd : makespanLB twoJobW d = 25 / 8 :=
    makespanLB_twoJobW_eq
      (fun j => by
        rcases fin2_cases_eq j with rfl | rfl <;>
          exact ⟨0, by rw [jobPrefix_twoJobW, speedPrefix_fin2]; norm_num [twoJobW, d]⟩)
      ⟨1, fun i => by
        rcases fin2_cases_eq i with rfl | rfl <;>
          rw [jobPrefix_twoJobW, speedPrefix_fin2] <;> norm_num [twoJobW, d]⟩
  let cap : Fin 2 → ℝ := fun r => makespanLB twoJobW d * d r
  have hps0 : prefixSumNat twoJobW 0 = 0 := by simp [prefixSumNat]
  have hps1 : prefixSumNat twoJobW 1 = 3 := by
    change prefixSumNat twoJobW (0 + 1) = 3
    rw [prefixSumNat_succ twoJobW (by decide), hps0]; norm_num [twoJobW]
  have hend1 : aasEndIdx twoJobW cap 1 = 2 := by
    change aasNextEnd twoJobW 0 (cap 0) = 2
    rw [show cap 0 = 5 by simp only [cap, hTd]; norm_num [d],
      aasNextEnd_eq_iff twoJobW (Nat.zero_le 2) le_rfl 5]
    refine ⟨fun e' _ he' => ?_, Or.inl rfl⟩
    obtain rfl | rfl : e' = 0 ∨ e' = 1 := by omega
    · rw [hps0]; norm_num
    · rw [hps1, hps0]; norm_num
  have ha_eq : ∀ j : Fin 2, aasAlloc twoJobW slowC j = 0 := fun j => by
    rw [aasAlloc]; dsimp only; rw [hi0, hs_slow, aasAllocFrom]; dsimp only
    rw [hd_eq, hed, heJ_id]
    refine Fin.ext ?_
    change (aasAssignSorted (m := 2) (n := 2) twoJobW cap j).val = (0 : Fin 2).val
    rw [aasAssignSorted_eq_zero_of_end1 twoJobW cap hend1 j]
  have hw0 : aasWork twoJobW slowC 0 = 5 := by
    rw [aasWork, work, Finset.sum_filter, Fin.sum_univ_two, ha_eq 0, ha_eq 1]; norm_num [twoJobW]
  have hw1 : aasWork twoJobW slowC 1 = 0 := by
    rw [aasWork, work, Finset.sum_filter, Fin.sum_univ_two, ha_eq 0, ha_eq 1]; norm_num [twoJobW]
  have hLB : makespanLBOf twoJobW slowC = 4 := by
    rw [makespanLBOf]; dsimp only; rw [heJ_id, heM_id]
    change makespanLB (m := 2) (n := 2) twoJobW (fun i => (slowC i)⁻¹) = 4
    rw [hs_slow]; exact makespanLB_twoJobW_slow
  have hmk : relatedMakespan twoJobW slowC (aasAlloc twoJobW slowC) = 5 := by
    refine le_antisymm ?_ ?_
    · rw [relatedMakespan_le_iff]; intro i
      rcases fin2_cases_eq i with rfl | rfl
      · change slowC 0 * aasWork twoJobW slowC 0 ≤ 5; rw [hw0]; norm_num [slowC]
      · change slowC 1 * aasWork twoJobW slowC 1 ≤ 5; rw [hw1]; norm_num [slowC]
    · calc (5 : ℝ) = slowC 0 * aasWork twoJobW slowC 0 := by rw [hw0]; norm_num [slowC]
        _ ≤ relatedMakespan twoJobW slowC (aasAlloc twoJobW slowC) :=
            cost_mul_work_le_relatedMakespan twoJobW slowC (aasAlloc twoJobW slowC) 0
  exact ⟨ha_eq 0, ha_eq 1, hw0, hw1, hLB, hmk⟩

/-- External-`module` evaluation of `#14372`'s equal-speed tie-breaking witness
`aasAlloc ![1] ![1, 1] 0 = 0`, verifying that equal fastest machines select index `0` and all
jobs go to machine `0`. -/
theorem aasAlloc_tieBreak_equal_speeds :
    aasAlloc (![1] : Fin 1 → ℝ) (![1, 1] : Fin 2 → ℝ) 0 = 0 := by
  let w1 : Fin 1 → ℝ := ![1]
  let c1 : Fin 2 → ℝ := ![1, 1]
  have hs1 : (fun k : Fin 2 => (c1 k)⁻¹) = (![1, 1] : Fin 2 → ℝ) := by
    funext k; rcases fin2_cases_eq k with rfl | rfl <;> norm_num [c1]
  have hi0 : descOrderEquiv (fun k : Fin 2 => (c1 k)⁻¹) ⟨0, Fintype.card_pos⟩ = 0 := by
    rw [descOrderEquiv_zero_eq_iff]
    exact ⟨fun x => by rcases fin2_cases_eq x with rfl | rfl <;> norm_num [c1],
      fun x _ => Fin.zero_le x⟩
  have hd1 : aasVirtualSpeedFrom 0 (![1, 1] : Fin 2 → ℝ) = (![8 / 5, 2 / 5] : Fin 2 → ℝ) :=
    aasVirtualSpeedFrom_fin2_one (by norm_num)
  let d1 : Fin 2 → ℝ := ![8 / 5, 2 / 5]
  have hed1 : descOrderEquiv d1 = finCongr (Fintype.card_fin 2) :=
    descOrderEquiv_fin2_id (by norm_num [d1])
  have heJ1 : descOrderEquiv w1 = finCongr (Fintype.card_fin 1) :=
    descOrderEquiv_of_antitone fun a b _ => by rw [Subsingleton.elim a b]
  have hT1 : makespanLB w1 d1 = 5 / 8 := by
    have hjp1 : jobPrefix w1 0 = 1 := by simp [jobPrefix, Finset.sum_filter, Fin.sum_univ_one, w1]
    have hsp1 := speedPrefix_fin2 d1
    refine le_antisymm ?_ ?_
    · simp only [makespanLB, Finset.univ_nonempty, ↓reduceDIte, Finset.sup'_le_iff,
        Finset.mem_univ, forall_const]
      intro j; rw [Subsingleton.elim j 0]
      refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans ?_
      rw [hjp1, hsp1]; norm_num [w1, d1]
    · refine le_trans ?_ (jobLB_le_makespanLB w1 d1 0)
      simp only [jobLB, Finset.le_inf'_iff, Finset.mem_univ, forall_const]
      intro i; rcases fin2_cases_eq i with rfl | rfl <;> rw [hjp1, hsp1] <;> norm_num [w1, d1]
  let cap1 : Fin 2 → ℝ := fun r => makespanLB w1 d1 * d1 r
  have hend1 : aasEndIdx w1 cap1 1 = 1 := by
    have h0 : prefixSumNat w1 0 = 0 := by simp [prefixSumNat]
    change aasNextEnd w1 0 (cap1 0) = 1
    rw [show cap1 0 = 1 by simp only [cap1, hT1]; norm_num [d1],
      aasNextEnd_eq_iff w1 (Nat.zero_le 1) le_rfl 1]
    refine ⟨fun e' _ he' => ?_, Or.inl rfl⟩
    obtain rfl : e' = 0 := by omega
    rw [h0]; norm_num
  rw [aasAlloc]; dsimp only; rw [hi0, hs1, aasAllocFrom]; dsimp only; rw [hd1, hed1, heJ1]
  refine Fin.ext ?_
  change (aasAssignSorted (m := 2) (n := 1) w1 cap1 0).val = (0 : Fin 2).val
  rw [aasAssignSorted_eq_zero_of_end1 w1 cap1 hend1 0]

/-- External-`module` evaluation of `aasExponent` at `k ≥ 2` via `aasExponent_eq_iff` and
`aasNextEnd` at an interior cutoff `e < n` via `aasNextEnd_eq_iff`. -/
theorem aasExponent_and_aasNextEnd_eval :
    aasExponent 1 (1 / 6) = 2 ∧
      aasNextEnd (![2, 2, 1] : Fin 3 → ℝ) 0 3 = 2 := by
  have hexp2 : aasExponent 1 (1 / 6) = 2 :=
    (aasExponent_eq_iff zero_lt_one (by norm_num)).mpr
      ⟨by decide, by norm_num, fun _ => by norm_num⟩
  have hnext2 : aasNextEnd (![2, 2, 1] : Fin 3 → ℝ) 0 3 = 2 := by
    let q : Fin 3 → ℝ := ![2, 2, 1]
    have hq0 : prefixSumNat q 0 = 0 := by simp [prefixSumNat]
    have hq1 : prefixSumNat q 1 = 2 := by
      change prefixSumNat q (0 + 1) = 2
      rw [prefixSumNat_succ q (by decide), hq0]; norm_num [q]
    have hq2 : prefixSumNat q 2 = 4 := by
      change prefixSumNat q (1 + 1) = 4
      rw [prefixSumNat_succ q (by decide), hq1]; norm_num [q]
    rw [aasNextEnd_eq_iff q (by decide) (by decide) 3]
    refine ⟨fun e' _ he' => ?_, Or.inr ?_⟩
    · obtain rfl | rfl : e' = 0 ∨ e' = 1 := by omega
      · rw [hq0]; norm_num
      · rw [hq1, hq0]; norm_num
    · rw [hq2, hq0]; norm_num
  exact ⟨hexp2, hnext2⟩

end CslibFrontierTests.GameTheory.RelatedSchedulingApprox
