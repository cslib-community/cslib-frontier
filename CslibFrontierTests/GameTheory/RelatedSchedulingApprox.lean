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

private theorem makespanLB_twoJobW_slow : makespanLB twoJobW ![1, 1 / 2] = 4 := by
  have hjp : ∀ j : Fin 2, jobPrefix twoJobW j = (![3, 5] : Fin 2 → ℝ) j := fun j => by
    (fin_cases j <;> simp [jobPrefix, Finset.sum_filter, Fin.sum_univ_two, twoJobW]); norm_num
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

/-- Direct witness for the corrected direction of **Lemma 12.6** ([Lavi2007], p. 307):
on `w = ![3, 2]`, speeding up machine `1` from `s₁ = 1 / 2` (`c₁ = 2`) to `s₁' = 1` (`c₁' = 1`)
strictly increases its fractional work from `1` to `2` (`fracWork slowC 1 = 1 < 2`),
confirming `IsAntitoneWork` in unit costs (nondecreasing in speed) and refuting the printed p. 307
direction claim (`l'_i ≤ l_i` upon increasing `s_i`). -/
theorem lemma12_6_strict_increase_on_speedup :
    fracWork twoJobW slowC 1 < fracWork twoJobW fastC 1 := by
  have hjp : ∀ j : Fin 2, jobPrefix twoJobW j = (![3, 5] : Fin 2 → ℝ) j := fun j => by
    (fin_cases j <;> simp [jobPrefix, Finset.sum_filter, Fin.sum_univ_two, twoJobW]); norm_num
  have hT_slow : makespanLB twoJobW ![1, 1 / 2] = 4 := makespanLB_twoJobW_slow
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

/-! ### 4. External-Module Unfolding & Computation Tests -/

private theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by
  rcases i with ⟨v, hv⟩
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h with rfl | rfl | rfl <;> assumption

private theorem fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  rcases i with ⟨v, hv⟩
  have h : v = 0 ∨ v = 1 := by omega
  rcases h with rfl | rfl <;> assumption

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
      left_inv := fin3_cases rfl rfl rfl
      right_inv := fin3_cases rfl rfl rfl }
  let e' : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := (finCongr (Fintype.card_fin 3)).trans e
  have heu : descOrderEquiv u = e' := by
    rw [descOrderEquiv_eq_iff]
    refine ⟨fun a b hab => ?_, fun a b hab heq => ?_⟩
    · set a' : Fin 3 := finCongr (Fintype.card_fin 3) a
      set b' : Fin 3 := finCongr (Fintype.card_fin 3) b
      have hab' : a' ≤ b' := hab
      change u (e b') ≤ u (e a')
      revert hab'
      refine fin3_cases ?_ ?_ ?_ a'
      · refine fin3_cases (fun _ => by norm_num [u, e]) (fun _ => by norm_num [u, e])
          (fun _ => by norm_num [u, e]) b'
      · refine fin3_cases (fun h => absurd h (by decide)) (fun _ => by norm_num [u, e])
          (fun _ => by norm_num [u, e]) b'
      · refine fin3_cases (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          (fun _ => by norm_num [u, e]) b'
    · set a' : Fin 3 := finCongr (Fintype.card_fin 3) a
      set b' : Fin 3 := finCongr (Fintype.card_fin 3) b
      have hab' : a' < b' := hab
      change u (e a') = u (e b') at heq
      change e a' < e b'
      revert hab' heq
      refine fin3_cases ?_ ?_ ?_ a'
      · refine fin3_cases (fun h _ => absurd h (by decide))
          (fun _ h => absurd h (by norm_num [u, e]))
          (fun _ h => absurd h (by norm_num [u, e])) b'
      · refine fin3_cases (fun h _ => absurd h (by decide)) (fun h _ => absurd h (by decide))
          (fun _ h => absurd h (by norm_num [u, e])) b'
      · refine fin3_cases (fun h _ => absurd h (by decide)) (fun h _ => absurd h (by decide))
          (fun h _ => absurd h (by decide)) b'
  have het : descOrderEquiv t = e' := by
    rw [descOrderEquiv_eq_iff]
    refine ⟨fun a b hab => ?_, fun a b hab heq => ?_⟩
    · set a' : Fin 3 := finCongr (Fintype.card_fin 3) a
      set b' : Fin 3 := finCongr (Fintype.card_fin 3) b
      have hab' : a' ≤ b' := hab
      change t (e b') ≤ t (e a')
      revert hab'
      refine fin3_cases ?_ ?_ ?_ a'
      · refine fin3_cases (fun _ => by norm_num [t, e]) (fun _ => by norm_num [t, e])
          (fun _ => by norm_num [t, e]) b'
      · refine fin3_cases (fun h => absurd h (by decide)) (fun _ => by norm_num [t, e])
          (fun _ => by norm_num [t, e]) b'
      · refine fin3_cases (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          (fun _ => by norm_num [t, e]) b'
    · set a' : Fin 3 := finCongr (Fintype.card_fin 3) a
      set b' : Fin 3 := finCongr (Fintype.card_fin 3) b
      have hab' : a' < b' := hab
      change t (e a') = t (e b') at heq
      change e a' < e b'
      revert hab' heq
      refine fin3_cases ?_ ?_ ?_ a'
      · refine fin3_cases (fun h _ => absurd h (by decide))
          (fun _ _ => by decide)
          (fun _ h => absurd h (by norm_num [t, e])) b'
      · refine fin3_cases (fun h _ => absurd h (by decide)) (fun h _ => absurd h (by decide))
          (fun _ h => absurd h (by norm_num [t, e])) b'
      · refine fin3_cases (fun h _ => absurd h (by decide)) (fun h _ => absurd h (by decide))
          (fun h _ => absurd h (by decide)) b'
  have ht0 : descOrderEquiv t ⟨0, Fintype.card_pos⟩ = 1 := by
    rw [descOrderEquiv_zero_eq_iff]
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · refine fin3_cases (by norm_num [t]) (by norm_num [t]) (by norm_num [t]) x
    · rcases eq_or_ne x 0 with rfl | hne
      · exact absurd hx (by norm_num [t])
      · have hval : x.val ≠ 0 := fun h => hne (Fin.ext h)
        change 1 ≤ x.val
        omega
  have hc0 : finCongr (Fintype.card_fin 3) 0 = 0 := Fin.ext (by simp)
  have hc1 : finCongr (Fintype.card_fin 3) 1 = 1 := Fin.ext (by simp)
  have hc2 : finCongr (Fintype.card_fin 3) 2 = 2 := Fin.ext (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ht0⟩
  · rw [heu]; simp only [e', Equiv.trans_apply, hc0]; rfl
  · rw [heu]; simp only [e', Equiv.trans_apply, hc1]; rfl
  · rw [heu]; simp only [e', Equiv.trans_apply, hc2]; rfl
  · rw [het]; simp only [e', Equiv.trans_apply, hc0]; rfl
  · rw [het]; simp only [e', Equiv.trans_apply, hc1]; rfl
  · rw [het]; simp only [e', Equiv.trans_apply, hc2]; rfl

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
  have hjp : ∀ j : Fin 2, jobPrefix twoJobW j = (![3, 5] : Fin 2 → ℝ) j := fun j => by
    fin_cases j <;> simp [jobPrefix, Finset.sum_filter, Fin.sum_univ_two, twoJobW] <;> norm_num
  have hjb : ∀ j : Fin 2, jobBefore twoJobW j = (![0, 3] : Fin 2 → ℝ) j := fun j => by
    fin_cases j <;> simp [jobBefore, Finset.sum_filter, twoJobW] <;> norm_num
  have hsp : ∀ i : Fin 2, speedPrefix s i = (![1, 3 / 2] : Fin 2 → ℝ) i := fun i => by
    fin_cases i <;> simp [speedPrefix, Finset.sum_filter, Fin.sum_univ_two, s] <;> norm_num
  have hsb : ∀ i : Fin 2, speedBefore s i = (![0, 1] : Fin 2 → ℝ) i := fun i => by
    fin_cases i <;> simp [speedBefore, Finset.sum_filter, s] <;> norm_num
  have hfw00 : fracJobWork twoJobW s 0 0 = 3 := by
    rw [fracJobWork, hT, hjp, hjb, hsp, hsb]; norm_num
  have hfw01 : fracJobWork twoJobW s 0 1 = 0 := by
    rw [fracJobWork, hT, hjp, hjb, hsp, hsb]; norm_num
  have hfw10 : fracJobWork twoJobW s 1 0 = 1 := by
    rw [fracJobWork, hT, hjp, hjb, hsp, hsb]; norm_num
  have hfw11 : fracJobWork twoJobW s 1 1 = 1 := by
    rw [fracJobWork, hT, hjp, hjb, hsp, hsb]; norm_num
  have hfm0 : firstFracMachine twoJobW s 0 = 0 :=
    firstFracMachine_eq_of_pos (by rw [hfw00]; norm_num)
      fun _ hk => absurd hk (Nat.not_lt_zero _)
  have hfm1 : firstFracMachine twoJobW s 1 = 0 :=
    firstFracMachine_eq_of_pos (by rw [hfw10]; norm_num)
      fun _ hk => absurd hk (Nat.not_lt_zero _)
  have hfr0 : firstFracRatio twoJobW s 0 = 1 := by
    rw [firstFracRatio_of_pos s (by norm_num [twoJobW]), hfm0, hfw00]; norm_num [twoJobW]
  have hfr1 : firstFracRatio twoJobW s 1 = 1 / 2 := by
    rw [firstFracRatio_of_pos s (by norm_num [twoJobW]), hfm1, hfw10]; norm_num [twoJobW]
  have hcr0 : coupledRoundSorted twoJobW s (1 / 4) 0 = 0 := by
    rw [coupledRoundSorted_eq_firstFracMachine_of_le (by rw [hfr0]; norm_num), hfm0]
  have hcr1_le : coupledRoundSorted twoJobW s (1 / 4) 1 = 0 := by
    rw [coupledRoundSorted_eq_firstFracMachine_of_le (by rw [hfr1]; norm_num), hfm1]
  have hcr1_gt : coupledRoundSorted twoJobW s (3 / 4) 1 = 1 := by
    rw [coupledRoundSorted, hfm1, hfr1]
    rw [ite_eq_right (by norm_num), dite_eq_left (by decide)]
    rfl
  have hs_slow : (fun k : Fin 2 => (slowC k)⁻¹) = s := by
    funext k; fin_cases k <;> norm_num [slowC, s]
  have heJ : descOrderEquiv twoJobW = Equiv.refl (Fin 2) :=
    descOrderEquiv_fin2_eq_refl (by norm_num [twoJobW])
  have heM_id : descOrderEquiv (fun k : Fin 2 => (slowC k)⁻¹) = finCongr (Fintype.card_fin 2) :=
    hs_slow ▸ descOrderEquiv_of_antitone fun a b hab => by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num [s]
  have hcomp_s : (fun k : Fin 2 => (slowC k)⁻¹) ∘ descOrderEquiv (fun k => (slowC k)⁻¹) = s := by
    rw [heM_id]; exact hs_slow
  have hcomp_w : twoJobW ∘ descOrderEquiv twoJobW = twoJobW := by
    rw [heJ]; rfl
  have hidx : (descOrderEquiv twoJobW).symm 1 = 1 := by
    rw [heJ]; rfl
  have hca : coupledRoundAlloc twoJobW slowC (3 / 4) 1 = 1 := by
    rw [coupledRoundAlloc]
    dsimp only
    rw [hcomp_w, hcomp_s, hidx, heM_id]
    refine Fin.ext ?_
    change (coupledRoundSorted (m := 2) (n := 2) twoJobW s (3 / 4) 1).val = (1 : Fin 2).val
    rw [hcr1_gt]
  have hgr : greedyRoundAlloc twoJobW slowC 1 = 0 := by
    rw [greedyRoundAlloc, coupledRoundAlloc]
    dsimp only
    rw [hcomp_w, hcomp_s, hidx, heM_id]
    refine Fin.ext ?_
    change (coupledRoundSorted (m := 2) (n := 2) twoJobW s 0 1).val = (0 : Fin 2).val
    rw [coupledRoundSorted_zero_eq_firstFracMachine
      (fun j => by fin_cases j <;> norm_num [twoJobW])
      (fun i => by fin_cases i <;> norm_num [s]), hfm1]
  exact ⟨hfw00, hfw01, hfw10, hfw11, hcr0, hcr1_le, hcr1_gt, hca, hgr⟩

/-- Downstream unfolding and evaluation of `aasAlloc`, `aasWork`,
`relatedMakespan_aasAlloc_le_makespanLBOf`, and `relatedMakespan_aasAlloc_le` on
`twoJobW = ![3, 2]`, `slowC = ![1, 2]`. -/
theorem aasAlloc_downstream_eval_and_bound :
    aasAlloc twoJobW slowC 0 = 0 ∧
      aasAlloc twoJobW slowC 1 = 0 ∧
      aasWork twoJobW slowC 0 = 5 ∧
      aasWork twoJobW slowC 1 = 0 ∧
      relatedMakespan twoJobW slowC (aasAlloc twoJobW slowC) = 5 ∧
      relatedMakespan twoJobW slowC (aasAlloc twoJobW slowC) ≤ 5 * makespanLBOf twoJobW slowC ∧
      relatedMakespan twoJobW slowC (aasAlloc twoJobW slowC) ≤
        5 * optRelatedMakespan twoJobW slowC := by
  have hw : ∀ j : Fin 2, 0 ≤ twoJobW j := fun j => by fin_cases j <;> norm_num [twoJobW]
  have hc : slowC ∈ posCosts := fun i => by fin_cases i <;> norm_num [slowC]
  have hs_slow : (fun k : Fin 2 => (slowC k)⁻¹) = (![1, 1 / 2] : Fin 2 → ℝ) := by
    funext k; fin_cases k <;> norm_num [slowC]
  let s : Fin 2 → ℝ := ![1, 1 / 2]
  have hs_pos : ∀ i : Fin 2, 0 < s i := fun i => by fin_cases i <;> norm_num [s]
  have heJ : descOrderEquiv twoJobW = Equiv.refl (Fin 2) :=
    descOrderEquiv_fin2_eq_refl (by norm_num [twoJobW])
  have heM_slow : descOrderEquiv (fun k : Fin 2 => (slowC k)⁻¹) = Equiv.refl (Fin 2) :=
    hs_slow ▸ descOrderEquiv_fin2_eq_refl (by norm_num)
  have hi0 : descOrderEquiv (fun k : Fin 2 => (slowC k)⁻¹) ⟨0, Fintype.card_pos⟩ = 0 := by
    rw [heM_slow]; rfl
  have hd_eq : aasVirtualSpeedFrom 0 s = (![8 / 5, 2 / 5] : Fin 2 → ℝ) := by
    have hexp : aasExponent (s 0) (s 1) = 1 :=
      aasExponent_eq_one_of_ge (hs_pos 0) (hs_pos 1) (by norm_num [s])
    funext i
    refine fin2_cases ?_ ?_ i
    · rw [aasVirtualSpeedFrom, ite_eq_left rfl]; norm_num [s]
    · rw [aasVirtualSpeedFrom, ite_eq_right (by decide), hexp, pow_one]; norm_num [s]
  let d : Fin 2 → ℝ := ![8 / 5, 2 / 5]
  have hed : descOrderEquiv d = Equiv.refl (Fin 2) :=
    descOrderEquiv_fin2_eq_refl (by norm_num [d])
  have hjp : ∀ j : Fin 2, jobPrefix twoJobW j = (![3, 5] : Fin 2 → ℝ) j := fun j => by
    fin_cases j <;> simp [jobPrefix, Finset.sum_filter, Fin.sum_univ_two, twoJobW] <;> norm_num
  have hsp_d : ∀ i : Fin 2, speedPrefix d i = (![8 / 5, 2] : Fin 2 → ℝ) i := fun i => by
    fin_cases i <;> simp [speedPrefix, Finset.sum_filter, Fin.sum_univ_two, d] <;> norm_num
  have hTd : makespanLB twoJobW d = 25 / 8 := by
    refine le_antisymm ?_ ?_
    · simp only [makespanLB, Finset.univ_nonempty, ↓reduceDIte, Finset.sup'_le_iff,
        Finset.mem_univ, forall_const]
      intro j
      fin_cases j
      · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans (max_le ?_ ?_)
        · norm_num [twoJobW, d]
        · rw [hjp, hsp_d]; norm_num
      · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans (max_le ?_ ?_)
        · norm_num [twoJobW, d]
        · rw [hjp, hsp_d]; norm_num
    · refine le_trans ?_ (jobLB_le_makespanLB twoJobW d 1)
      simp only [jobLB, Finset.le_inf'_iff, Finset.mem_univ, forall_const]
      intro i
      fin_cases i
      · refine le_max_of_le_right ?_; rw [hjp, hsp_d]; norm_num
      · refine le_max_of_le_left ?_; norm_num [twoJobW, d]
  let cap : Fin 2 → ℝ := fun r => makespanLB twoJobW d * d r
  have hcap0 : cap 0 = 5 := by simp only [cap, hTd]; norm_num [d]
  have hps0 : prefixSumNat twoJobW 0 = 0 := prefixSumNat_zero twoJobW
  have hps1 : prefixSumNat twoJobW 1 = 3 := by
    change prefixSumNat twoJobW (0 + 1) = 3
    rw [prefixSumNat_succ twoJobW (by decide), hps0]
    norm_num [twoJobW]
  have hend1 : aasEndIdx twoJobW cap 1 = 2 := by
    change aasNextEnd twoJobW (aasEndIdx twoJobW cap 0) (cap 0) = 2
    rw [show aasEndIdx twoJobW cap 0 = 0 from rfl, hcap0,
      aasNextEnd_eq_iff twoJobW (Nat.zero_le 2) le_rfl 5]
    refine ⟨fun e' _ he' => ?_, Or.inl rfl⟩
    obtain rfl | rfl : e' = 0 ∨ e' = 1 := by omega
    · rw [hps0]; norm_num
    · rw [hps1, hps0]; norm_num
  have hasg0 : aasAssignSorted twoJobW cap 0 = 0 := by
    have hlt2 : (0 : Fin 2).val < aasEndIdx twoJobW cap 2 :=
      lt_of_lt_of_le (by change 0 < aasEndIdx twoJobW cap 1; rw [hend1]; decide)
        (aasEndIdx_mono twoJobW cap (by decide))
    refine (aasAssignSorted_eq_iff_lt twoJobW cap hlt2 0).mpr ⟨Nat.zero_le _, ?_⟩
    change 0 < aasEndIdx twoJobW cap 1
    rw [hend1]; decide
  have hasg1 : aasAssignSorted twoJobW cap 1 = 0 := by
    have hlt2 : (1 : Fin 2).val < aasEndIdx twoJobW cap 2 :=
      lt_of_lt_of_le (by change 1 < aasEndIdx twoJobW cap 1; rw [hend1]; decide)
        (aasEndIdx_mono twoJobW cap (by decide))
    refine (aasAssignSorted_eq_iff_lt twoJobW cap hlt2 0).mpr ⟨Nat.zero_le _, ?_⟩
    change 1 < aasEndIdx twoJobW cap 1
    rw [hend1]; decide
  have ha_eq : ∀ j : Fin 2, aasAlloc twoJobW slowC j = 0 := fun j => by
    rw [aasAlloc]
    dsimp only
    rw [hi0, hs_slow, aasAllocFrom]
    dsimp only
    rw [hd_eq, hed, heJ]
    have hcomp_w : twoJobW ∘ Equiv.refl (Fin 2) = twoJobW := rfl
    have hcomp_d : d ∘ Equiv.refl (Fin 2) = d := rfl
    change (Equiv.refl (Fin 2)) (aasAssignSorted (twoJobW ∘ Equiv.refl (Fin 2))
      (fun r => makespanLB (twoJobW ∘ Equiv.refl (Fin 2)) (d ∘ Equiv.refl (Fin 2)) *
        (d ∘ Equiv.refl (Fin 2)) r) ((Equiv.refl (Fin 2)).symm j)) = 0
    rw [hcomp_w, hcomp_d]
    exact fin2_cases hasg0 hasg1 j
  have ha0 : aasAlloc twoJobW slowC 0 = 0 := ha_eq 0
  have ha1 : aasAlloc twoJobW slowC 1 = 0 := ha_eq 1
  have hw0 : aasWork twoJobW slowC 0 = 5 := by
    rw [aasWork, work, Finset.sum_filter, Fin.sum_univ_two, ha0, ha1]
    norm_num [twoJobW]
  have hw1 : aasWork twoJobW slowC 1 = 0 := by
    rw [aasWork, work, Finset.sum_filter, Fin.sum_univ_two, ha0, ha1]
    norm_num [twoJobW]
  have hmk : relatedMakespan twoJobW slowC (aasAlloc twoJobW slowC) = 5 := by
    have hwork0 : work twoJobW (aasAlloc twoJobW slowC) 0 = 5 := hw0
    have hwork1 : work twoJobW (aasAlloc twoJobW slowC) 1 = 0 := hw1
    refine le_antisymm ?_ ?_
    · rw [relatedMakespan_le_iff]
      intro i
      refine fin2_cases ?_ ?_ i
      · rw [hwork0]; norm_num [slowC]
      · rw [hwork1]; norm_num [slowC]
    · calc (5 : ℝ) = slowC 0 * work twoJobW (aasAlloc twoJobW slowC) 0 := by
            rw [hwork0]; norm_num [slowC]
        _ ≤ relatedMakespan twoJobW slowC (aasAlloc twoJobW slowC) :=
            cost_mul_work_le_relatedMakespan twoJobW slowC (aasAlloc twoJobW slowC) 0
  exact ⟨ha0, ha1, hw0, hw1, hmk,
    relatedMakespan_aasAlloc_le_makespanLBOf hw hc,
    relatedMakespan_aasAlloc_le hw hc⟩

end CslibFrontierTests.GameTheory.RelatedSchedulingApprox
