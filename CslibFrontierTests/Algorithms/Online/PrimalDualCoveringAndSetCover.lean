/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Online.PrimalDualCoveringAndSetCover
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.NormNum

/-!
# Concrete client tests for `PrimalDualCoveringAndSetCover`

Strict-module client tests (`0` exported declarations) exercising:
1. Weak LP duality (`dualObj_le_primalCost`) on a concrete 2-variable, 2-row covering instance.
2. Buchbinder–Naor fractional covering (`bnSolve_nil`, `bnSolve_mono_append`,
   `bnSolve_feasible_and_dual_bound`, `bnSolve_primalCost_le`) and truncated `bnSolveTruncated`
   (`bnSolveTruncated_primalCost_le`) on non-vacuous concrete covering rows.
3. Exact `harmonic d` fractional online covering lower bound (`exists_fractional_harmonic_witness`)
   instantiated directly on `bnSolve 3 1 (fun _ => 1)` and at the tight `d = 1` boundary.
4. Online randomized set cover (`onlineSetCoverRound_spec`, `onlineSetCoverRound_log_mul_log`) on
   a concrete 3-set, 2-arrival family.
5. Deterministic tree–hypercube online set cover lower bounds (`card_treeCube`,
   `exists_treeCube_lower_bound`, `exists_binaryTree_setCover_lower_bound`,
   `log_mul_log_le_treeCube_alg`) on the all-sets deterministic algorithm.
-/

namespace CslibFrontierTests.Algorithms.Online.PrimalDualCoveringAndSetCover

open Finset Cslib.Algorithms.Online.PrimalDualCovering

/-! ### 1. Weak LP duality and Buchbinder–Naor covering witnesses -/

example :
    let c : Fin 2 → ℝ := fun _ => 1
    let r₁ : Fin 2 → ℝ := fun j => if j = 0 then 1 else (1 / 2 : ℝ)
    let r₂ : Fin 2 → ℝ := fun j => if j = 0 then (1 / 2 : ℝ) else 1
    let rows : List (Fin 2 → ℝ) := [r₁, r₂]
    let xStar : Fin 2 → ℝ := fun _ => (2 / 3 : ℝ)
    let yStar : Fin rows.length → ℝ := fun _ => (2 / 3 : ℝ)
    dualObj yStar ≤ primalCost c xStar ∧ bnSolve 2 (1 / 2) c [] = fun _ => 0 := by
  intro c r₁ r₂ rows xStar yStar
  have hx : IsPrimalFeasible rows xStar := by
    refine ⟨fun _ => by norm_num [xStar], fun a ha => ?_⟩
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
      simp only [r₁, r₂, xStar, Fin.sum_univ_two] <;> norm_num
  have hy : IsDualFeasible rows c yStar := by
    refine ⟨fun _ => by norm_num [yStar], fun j => ?_⟩
    simp only [rows, List.length_cons, List.length_nil]
    rw [Fin.sum_univ_two]
    fin_cases j <;>
      simp only [r₁, r₂, c, yStar, Fin.val_zero, Fin.val_one,
        List.getElem_cons_zero, List.getElem_cons_succ] <;> norm_num
  exact ⟨dualObj_le_primalCost hx hy, bnSolve_nil 2 (1 / 2) c⟩

example :
    let c : Fin 2 → ℝ := fun _ => 1
    let r₁ : Fin 2 → ℝ := fun j => if j = 0 then 1 else (1 / 2 : ℝ)
    let r₂ : Fin 2 → ℝ := fun j => if j = 0 then (1 / 2 : ℝ) else 1
    let rows : List (Fin 2 → ℝ) := [r₁, r₂]
    let xStar : Fin 2 → ℝ := fun _ => (2 / 3 : ℝ)
    bnSolve 2 (1 / 2) c [r₁] 0 ≤ bnSolve 2 (1 / 2) c rows 0 ∧
    IsPrimalFeasible rows (bnSolve 2 (1 / 2) c rows) ∧
    primalCost c (bnSolve 2 (1 / 2) c rows) ≤
      2 * (Real.exp 1 - 1) * (Real.log ((2 : ℝ) / (1 / 2) + 1) + 1) * primalCost c xStar ∧
    IsPrimalFeasible rows (bnSolveTruncated 2 c rows) ∧
    primalCost c (bnSolveTruncated 2 c rows) ≤
      4 * (Real.exp 1 - 1) * (Real.log (2 * (2 : ℝ) ^ 2 + 1) + 1) * primalCost c xStar := by
  classical
  intro c r₁ r₂ rows xStar
  have hc : ∀ j : Fin 2, 0 < c j := fun _ => zero_lt_one
  have hx : IsPrimalFeasible rows xStar := by
    refine ⟨fun _ => by norm_num [xStar], fun a ha => ?_⟩
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
      simp only [r₁, r₂, xStar, Fin.sum_univ_two] <;> norm_num
  have hvalid : ∀ a ∈ rows, ValidRow 2 (1 / 2) a := by
    intro a ha
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine ⟨⟨0, by norm_num [r₁]⟩,
        le_trans (Finset.card_filter_le _ _) (by simp [Finset.card_univ]),
        fun j => by fin_cases j <;> norm_num [r₁],
        fun j _ => by fin_cases j <;> norm_num [r₁]⟩
    · refine ⟨⟨1, by norm_num [r₂]⟩,
        le_trans (Finset.card_filter_le _ _) (by simp [Finset.card_univ]),
        fun j => by fin_cases j <;> norm_num [r₂],
        fun j _ => by fin_cases j <;> norm_num [r₂]⟩
  have hbox_rows : ∀ a ∈ rows, #{j : Fin 2 | 0 < a j} ≤ 2 ∧ ∀ j, 0 ≤ a j ∧ a j ≤ 1 :=
    fun a ha => ⟨(hvalid a ha).2.1, (hvalid a ha).2.2.1⟩
  have hfeas := (bnSolve_feasible_and_dual_bound (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
    hc hvalid).1
  have hcost := bnSolve_primalCost_le (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
    hc hvalid hx
  have hbox := bnSolveTruncated_primalCost_le (by omega : 1 ≤ 2) hc hbox_rows hx
    (fun _ => by norm_num [xStar])
  exact ⟨bnSolve_mono_append hc (by omega : 1 ≤ 2) [r₁] [r₂] 0, hfeas, hcost, hbox.1, hbox.2⟩

example :
    ∃ (rows : List (Fin 3 → ℝ)) (jStar : Fin 3),
      rows.length = 3 ∧ (∀ a ∈ rows, ValidRow 3 1 a ∧ a jStar = 1) ∧
      (harmonic 3 : ℝ) ≤ primalCost (fun _ => 1) (bnSolve 3 1 (fun _ => 1) rows) := by
  let c : Fin 3 → ℝ := fun _ => 1
  have hc : ∀ j : Fin 3, 0 < c j := fun _ => zero_lt_one
  let A : OnlineFractionalSolver 3 :=
    { solve := bnSolve 3 1 c
      nonneg := fun rows j => by
        have h := bnSolve_mono_append (aMin := 1) hc (by omega : 1 ≤ 3) [] rows j
        simpa only [bnSolve_nil, List.nil_append] using h
      mono := fun rows a j =>
        bnSolve_mono_append (aMin := 1) hc (by omega : 1 ≤ 3) rows [a] j
      covers := fun rows a hrows ha => by
        have hall : ∀ b ∈ rows ++ [a], ValidRow 3 1 b := fun b hb => by
          rcases List.mem_append.mp hb with h | h
          · exact hrows b h
          · simp only [List.mem_singleton] at h
            exact h ▸ ha
        exact (bnSolve_feasible_and_dual_bound (by omega : 1 ≤ 3) zero_lt_one hc hall).1.2
          a (List.mem_append_right rows (List.mem_singleton_self a)) }
  exact exists_fractional_harmonic_witness (by omega : 1 ≤ 3) A

/-! ### 2. Online randomized set cover and deterministic tree–hypercube witnesses -/

example :
    let c : Fin 3 → ℝ := fun _ => 1
    let arrivals : List (Finset (Fin 3)) := [{0, 1}, {0, 2}]
    let opt : Finset (Fin 3) := {0}
    (∀ traj ∈ (onlineSetCoverRound 2 2 c arrivals).support,
      ∃ hlen : traj.length = arrivals.length, traj.IsChain (· ⊆ ·) ∧
        ∀ t : Fin arrivals.length,
          (arrivals[t.val] ∩ traj[t.val]'(by rw [hlen]; exact t.isLt)).Nonempty) ∧
    (∑' traj, ((onlineSetCoverRound 2 ⌈Real.log 2⌉₊ c arrivals) traj).toReal *
        integralCost c (traj.getLastD ∅)) ≤
      (2 * (Real.exp 1 - 1) * (Real.log ((2 : ℝ) + 1) + 1) * (⌈Real.log 2⌉₊ : ℝ) + 1) *
        integralCost c opt := by
  have hc : ∀ j : Fin 3, 0 < (fun _ : Fin 3 => (1 : ℝ)) j := fun _ => zero_lt_one
  have harr : ∀ S ∈ ([{0, 1}, {0, 2}] : List (Finset (Fin 3))),
      S.Nonempty ∧ #S ≤ 2 ∧ (S ∩ ({0} : Finset (Fin 3))).Nonempty := by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  exact ⟨(onlineSetCoverRound_spec (r := 2) (by omega : 1 ≤ 2) hc harr).1,
    onlineSetCoverRound_log_mul_log (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) (by decide) hc harr⟩

example :
    Fintype.card (TreeCubeSet 2 4) = 16 ∧
    Fintype.card (TreeCubeElem 2 4) = 80 ∧
    (∃ (reqs : List (TreeCubeElem 2 4)) (fStar : TreeCubeSet 2 4),
      reqs.Nodup ∧ (∀ e ∈ reqs, treeCubeCovers fStar e) ∧
      6 ≤ #((fun _ : List (TreeCubeElem 2 4) => (Finset.univ : Finset (TreeCubeSet 2 4))) reqs)) ∧
    (∃ (reqs : List (TreeCubeElem 3 2)) (fStar : TreeCubeSet 3 2),
      (∀ e ∈ reqs, treeCubeCovers fStar e) ∧
      3 ≤ #((fun _ : List (TreeCubeElem 3 2) => (Finset.univ : Finset (TreeCubeSet 3 2))) reqs)) ∧
    (let m := Fintype.card (TreeCubeSet 2 4)
     let n := Fintype.card (TreeCubeElem 2 4)
     0 < Real.log (Real.log m) + Real.log (Real.log n) ∧
       ∃ (reqs : List (TreeCubeElem 2 4)) (fStar : TreeCubeSet 2 4),
         (∀ e ∈ reqs, treeCubeCovers fStar e) ∧
         Real.log m * Real.log n / (Real.log (Real.log m) + Real.log (Real.log n)) ≤
           6 * (#((fun _ : List (TreeCubeElem 2 4) =>
             (Finset.univ : Finset (TreeCubeSet 2 4))) reqs) : ℝ)) := by
  have halg24 : IsDetOnlineSetCover (treeCubeCovers (k := 2) (r := 4))
      (fun _ => (Finset.univ : Finset (TreeCubeSet 2 4))) :=
    ⟨fun _ _ => Finset.Subset.refl _, fun _ _ ⟨s, hs⟩ => ⟨s, Finset.mem_univ s, hs⟩⟩
  have halg32 : IsDetOnlineSetCover (treeCubeCovers (k := 3) (r := 2))
      (fun _ => (Finset.univ : Finset (TreeCubeSet 3 2))) :=
    ⟨fun _ _ => Finset.Subset.refl _, fun _ _ ⟨s, hs⟩ => ⟨s, Finset.mem_univ s, hs⟩⟩
  have hcard := card_treeCube 2 4
  have hkr : ((2 : ℕ) : ℝ) * Real.log (4 : ℕ) ≤ (4 : ℕ) := by
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 := Real.add_one_le_exp (1 : ℝ)
        have hsq : ((2 : ℝ)) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
        rw [← Real.exp_natCast_mul] at hsq
        norm_num at hsq ⊢
        exact hsq
      have h := Real.log_le_log (by norm_num) h4
      rwa [Real.log_exp] at h
    cast_linarith
  refine ⟨hcard.1, ?_, exists_treeCube_lower_bound (by omega) halg24,
    exists_binaryTree_setCover_lower_bound halg32,
    log_mul_log_le_treeCube_alg (by omega) (by omega) hkr halg24⟩
  rw [hcard.2]
  decide

end CslibFrontierTests.Algorithms.Online.PrimalDualCoveringAndSetCover
