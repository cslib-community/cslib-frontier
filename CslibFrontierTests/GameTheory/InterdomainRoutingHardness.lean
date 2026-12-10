/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.InterdomainRouting.WelfareHardness
import Mathlib.Tactic.NormNum

/-!
# Interdomain Routing Welfare Hardness: Checked Witnesses

Kernel-checked witnesses exercising `CslibFrontier.GameTheory.InterdomainRouting.WelfareHardness`:

1. **Triangle `K₃` (`indepNum = 1`)**: `independentSetToRouting` produces a routing welfare
   instance with exact `maxWelfare = (1 : WithBot ℕ)` (single edge-AS next-hop conflict prevents
   any two vertices from simultaneously obtaining their desired paths), giving a positive
   yes-instance at target `1` and a feasible boundary no-instance at target `2` (`s = 1 / 2`).
2. **Path `P₃` (`0 — 1 — 2`, `indepNum = 2`)**: `independentSetToRouting` produces a routing
   welfare instance with exact `maxWelfare = (2 : WithBot ℕ)` (the two non-adjacent endpoints
   `{0, 2}` obtain vertex-disjoint desired paths).
3. **Edge cases**: empty graph (`indepNum = 0`, `maxWelfare = (0 : WithBot ℕ)`, yes-instance at
   target `0`), graph with self-loop `(0, 0)` and duplicate edges (filtered cleanly by `validEdges`,
   preserving `maxWelfare = (1 : WithBot ℕ)`), and infeasible instances with `dest ∉ graph.vertices`
   (`maxWelfare = ⊥`, outside `(GapRoutingWelfare s).yes` even at `target = 0`, and in
   `(GapRoutingWelfare (1 / 2)).no` at `target = 1`).
4. **Inapproximability**: concrete `s = 1 / 2` instantiation of `GapRoutingWelfare_npHard`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.InterdomainRoutingHardness

open Cslib.Complexity Cslib.GameTheory.InterdomainRouting

private def k3Graph : Graph :=
  ⟨[0, 1, 2], [(0, 1), (1, 2), (0, 2)]⟩

private def p3Graph : Graph :=
  ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩

private def selfLoopGraph : Graph :=
  ⟨[0, 0], [(0, 0), (0, 5)]⟩

/-- Triangle `K₃`: `indepNum = 1`, hence
`(independentSetToRouting ⟨k3Graph, 1⟩).maxWelfare = (1 : WithBot ℕ)`, and it is a positive
yes-instance of `GapRoutingWelfare (1 / 2)` while target `2` is a feasible no-instance. -/
example :
    (independentSetToRouting ⟨k3Graph, 1⟩).maxWelfare = (1 : ℕ) ∧
    independentSetToRouting ⟨k3Graph, 1⟩ ∈ (GapRoutingWelfare (1 / 2)).yes ∧
    independentSetToRouting ⟨k3Graph, 2⟩ ∈ (GapRoutingWelfare (1 / 2)).no := by
  have hindep : k3Graph.indepNum = 1 := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      have h2 : 2 ≤ k3Graph.indepNum := by omega
      obtain ⟨S, hSV, hSind, hScard⟩ := (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mp h2
      dsimp only at hSV hSind hScard
      obtain ⟨u, huS, w, hwS, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hu : u = 0 ∨ u = 1 ∨ u = 2 := by simpa [k3Graph] using hSV u huS
      have hw : w = 0 ∨ w = 1 ∨ w = 2 := by simpa [k3Graph] using hSV w hwS
      refine hSind huS hwS hne (Graph.toSimpleGraph_adj.mpr ⟨hne, ?_⟩)
      rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | simp [k3Graph]
    · refine (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mpr ⟨{0}, ?_, ?_, rfl⟩
      · intro v hv; simp [Finset.mem_singleton.mp hv, k3Graph]
      · intro u hu w hw hne; exact (hne ((Finset.mem_singleton.mp hu).trans
          (Finset.mem_singleton.mp hw).symm)).elim
  have hmax1 : (independentSetToRouting ⟨k3Graph, 1⟩).maxWelfare = (1 : ℕ) := by
    rw [maxWelfare_independentSetToRouting, hindep]
  have hmax2 : (independentSetToRouting ⟨k3Graph, 2⟩).maxWelfare = (1 : ℕ) := by
    rw [maxWelfare_independentSetToRouting, hindep]
  refine ⟨hmax1, ?_, ?_⟩
  · rw [mem_yes_GapRoutingWelfare, ← RoutingWelfareInstance.coe_le_maxWelfare_iff,
      target_independentSetToRouting, hmax1]
  · rw [mem_no_GapRoutingWelfare]
    refine ⟨fun π hπ => ?_, by simp only [target_independentSetToRouting]; norm_num⟩
    have hle : (independentSetToRouting ⟨k3Graph, 2⟩).welfare π ≤ 1 :=
      WithBot.coe_le_coe.mp ((RoutingWelfareInstance.welfare_le_maxWelfare hπ).trans hmax2.le)
    have hcast : ((independentSetToRouting ⟨k3Graph, 2⟩).welfare π : ℝ) ≤ 1 := by exact_mod_cast hle
    have htar : (1 / 2 : ℝ) * ((independentSetToRouting ⟨k3Graph, 2⟩).target : ℝ) = 1 := by
      simp only [target_independentSetToRouting]
      norm_num
    rw [htar]
    exact hcast

/-- Path `P₃` (`0 — 1 — 2`): `indepNum = 2`, hence
`(independentSetToRouting ⟨p3Graph, 2⟩).maxWelfare = (2 : WithBot ℕ)`. -/
example : (independentSetToRouting ⟨p3Graph, 2⟩).maxWelfare = (2 : ℕ) := by
  rw [maxWelfare_independentSetToRouting]
  dsimp only
  congr 1
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have h3 : 3 ≤ p3Graph.indepNum := by omega
    obtain ⟨S, hSV, hSind, hScard⟩ := (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mp h3
    dsimp only at hSV hSind hScard
    have hsub : S ⊆ ({0, 1, 2} : Finset ℕ) := fun v hv => by
      simpa [p3Graph] using hSV v hv
    have heq : S = {0, 1, 2} := Finset.eq_of_subset_of_card_le hsub (by simp [hScard])
    subst heq
    exact hSind (by decide : (0 : ℕ) ∈ ({0, 1, 2} : Finset ℕ))
      (by decide : (1 : ℕ) ∈ ({0, 1, 2} : Finset ℕ)) (by decide)
      (Graph.toSimpleGraph_adj.mpr ⟨by decide, Or.inl (by simp [p3Graph])⟩)
  · refine (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mpr ⟨{0, 2}, ?_, ?_, by decide⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | h2
      · simp [p3Graph]
      · simp [Finset.mem_singleton.mp h2, p3Graph]
    · intro u hu w hw hne hadj
      obtain ⟨_, hedge⟩ := Graph.toSimpleGraph_adj.mp hadj
      rcases Finset.mem_insert.mp hu with rfl | hu2 <;>
        rcases Finset.mem_insert.mp hw with rfl | hw2 <;>
        simp_all [p3Graph]

/-- Boundary case: empty graph yields a feasible zero-welfare yes-instance
(`maxWelfare = (0 : WithBot ℕ)`), and duplicate-vertex / self-loop / dangling-edge graph
`selfLoopGraph` has `maxWelfare = (1 : WithBot ℕ)`. -/
example :
    (independentSetToRouting ⟨⟨[], []⟩, 0⟩).maxWelfare = (0 : ℕ) ∧
    independentSetToRouting ⟨⟨[], []⟩, 0⟩ ∈ (GapRoutingWelfare (1 / 2)).yes ∧
    (independentSetToRouting ⟨selfLoopGraph, 1⟩).maxWelfare = (1 : ℕ) := by
  have hempty : (independentSetToRouting ⟨⟨[], []⟩, 0⟩).maxWelfare = (0 : ℕ) := by
    rw [maxWelfare_independentSetToRouting]
    dsimp only
    congr 1
    refine Nat.eq_zero_of_le_zero ?_
    by_contra hpos
    obtain ⟨S, hSV, _, hScard⟩ :=
      (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mp
        (by omega : 1 ≤ (Graph.mk [] []).indepNum)
    dsimp only at hSV hScard
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact List.not_mem_nil (hSV v hv)
  refine ⟨hempty, ?_, ?_⟩
  · rw [mem_yes_GapRoutingWelfare, ← RoutingWelfareInstance.coe_le_maxWelfare_iff,
      target_independentSetToRouting, hempty]
  · rw [maxWelfare_independentSetToRouting]
    dsimp only
    congr 1
    refine le_antisymm ?_ ?_
    · by_contra hgt
      obtain ⟨S, hSV, _, hScard⟩ :=
        (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mp
          (by omega : 2 ≤ selfLoopGraph.indepNum)
      dsimp only at hSV hScard
      have hsub : S ⊆ ({0} : Finset ℕ) := fun v hv => by
        simpa [selfLoopGraph] using hSV v hv
      have := Finset.card_le_card hsub
      simp at this; omega
    · refine (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mpr ⟨{0}, ?_, ?_, rfl⟩
      · intro v hv; simp [Finset.mem_singleton.mp hv, selfLoopGraph]
      · intro u hu w hw hne
        exact (hne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hw).symm)).elim

/-- Infeasible vs. feasible zero-target boundary (`dest ∉ graph.vertices` vs.
`dest ∈ graph.vertices`): `inst0 := ⟨⟨[], []⟩, 0, [], 0⟩` admits no confluent routing tree, so
`inst0.maxWelfare = ⊥` and `inst0 ∉ (GapRoutingWelfare s).yes` for every `s : ℝ` (even at
`target = 0`); adding `0` to the vertex list (`instFeas0 := ⟨⟨[0], []⟩, 0, [], 0⟩`) gives
`instFeas0.maxWelfare = (0 : WithBot ℕ)` and `instFeas0 ∈ (GapRoutingWelfare s).yes`. At
`target = 1`, the infeasible instance `inst1` lies in `(GapRoutingWelfare (1 / 2)).no` and outside
`.yes`. -/
example (s : ℝ) :
    let inst0 : RoutingWelfareInstance := ⟨⟨[], []⟩, 0, [], 0⟩
    let instFeas0 : RoutingWelfareInstance := ⟨⟨[0], []⟩, 0, [], 0⟩
    let inst1 : RoutingWelfareInstance := ⟨⟨[], []⟩, 0, [], 1⟩
    inst0.maxWelfare = ⊥ ∧
    inst0 ∉ (GapRoutingWelfare s).yes ∧
    instFeas0.maxWelfare = (0 : ℕ) ∧
    instFeas0 ∈ (GapRoutingWelfare s).yes ∧
    inst1.maxWelfare = ⊥ ∧
    inst1 ∉ (GapRoutingWelfare (1 / 2)).yes ∧
    inst1 ∈ (GapRoutingWelfare (1 / 2)).no := by
  intro inst0 instFeas0 inst1
  have hno0 : ¬ ∃ π, inst0.IsConfluentRouting π := by
    rintro ⟨π, hπ⟩
    exact List.not_mem_nil ((hπ.2.1 0 [0] hπ.1).2 0 List.mem_cons_self)
  have hno1 : ¬ ∃ π, inst1.IsConfluentRouting π := by
    rintro ⟨π, hπ⟩
    exact List.not_mem_nil ((hπ.2.1 0 [0] hπ.1).2 0 List.mem_cons_self)
  let π0 : ℕ → Option (List ℕ) := fun u => if u = 0 then some [0] else none
  have hπ0 : instFeas0.IsConfluentRouting π0 := by
    refine ⟨by simp [π0, instFeas0], ?_, ?_⟩
    · intro u p hpu
      by_cases hu : u = 0
      · subst hu
        simp only [π0, ↓reduceIte, Option.some.injEq] at hpu
        subst hpu
        exact ⟨⟨rfl, rfl, List.isChain_singleton 0, List.nodup_singleton 0⟩,
          fun x hx => by simpa [instFeas0] using hx⟩
      · simp [π0, hu] at hpu
    · intro u p q x t hpu hsplit
      by_cases hu : u = 0
      · subst hu
        simp only [π0, ↓reduceIte, Option.some.injEq] at hpu
        subst hpu
        cases q with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hsplit
          rcases hsplit with ⟨rfl, rfl⟩
          simp [π0]
        | cons a q' =>
          have := congrArg List.length hsplit
          simp at this
      · simp [π0, hu] at hpu
  have hfeas_max : instFeas0.maxWelfare = (0 : ℕ) := by
    refine le_antisymm ?_ ?_
    · refine RoutingWelfareInstance.maxWelfare_le_iff.mpr fun π _ => WithBot.coe_le_coe.mpr ?_
      exact instFeas0.welfare_le_sum_weights π
    · exact (WithBot.coe_le_coe.mpr (Nat.zero_le _)).trans
        (RoutingWelfareInstance.welfare_le_maxWelfare hπ0)
  refine ⟨RoutingWelfareInstance.maxWelfare_eq_bot_iff.mpr hno0, ?_, hfeas_max, ?_,
    RoutingWelfareInstance.maxWelfare_eq_bot_iff.mpr hno1, ?_, ?_⟩
  · rw [mem_yes_GapRoutingWelfare]
    rintro ⟨π, hπ, _⟩
    exact hno0 ⟨π, hπ⟩
  · rw [mem_yes_GapRoutingWelfare]
    exact ⟨π0, hπ0, Nat.zero_le _⟩
  · rw [mem_yes_GapRoutingWelfare]
    rintro ⟨π, hπ, _⟩
    exact hno1 ⟨π, hπ⟩
  · rw [mem_no_GapRoutingWelfare]
    exact ⟨fun π hπ => (hno1 ⟨π, hπ⟩).elim, by change (1 / 2 : ℝ) * (1 : ℕ) < (1 : ℕ); norm_num⟩

/-- Concrete constant-factor (`s = 1 / 2`) NP-hardness instantiation of Exercise 14.8. -/
example : PromiseProblem.NPHard encRoutingWelfareInstance (GapRoutingWelfare (1 / 2)) :=
  GapRoutingWelfare_npHard (by norm_num) (by norm_num)

end CslibFrontierTests.GameTheory.InterdomainRoutingHardness
