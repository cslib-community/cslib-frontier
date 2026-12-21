/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.PCP.Approximation.LabelCover.Incidence
import CslibFrontier.Computability.PCP.Approximation.LabelCover.MinRep
import CslibFrontier.Computability.PCP.Approximation.LabelCover.Repetition
import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness
import CslibFrontier.Computability.PCP.Encoded.Count

/-! Concrete Label Cover boundary and reduction tests: incidence reduction (tight factor-two loss,
parallel edges, empty relation, edge-free graph), weighted Min-Rep output and gap witnesses,
parallel repetition (`NoParallelEdges` boundaries, edge numbering, Holenstein bound on a value-1/2
instance), and loop removal (`Graph.deloop`). -/

namespace CslibFrontierTests.LabelCoverIncidence

open Cslib.PCP Cslib.PCP.Encoded Cslib.Complexity

private def pairs : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

private theorem pairs_cover (p : Bool × Bool) : p ∈ pairs := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-! ### Incidence reduction -/

private def equality : Graph (Bool → Bool → Bool) :=
  ⟨2, [⟨0, 1, fun a b => a == b⟩]⟩

example : (LabelCoverIncidence.reduce pairs false true equality).edges.length = 2 := by decide

example : ((LabelCoverIncidence.reduce pairs false true equality).toGraph
    projectionEval).Satisfiable := by
  apply LabelCoverIncidence.satisfiable_reduce pairs pairs_cover false true
  refine ⟨fun _ => false, fun i => ?_⟩
  fin_cases i
  rfl

/-- A loop requiring its own label to differ from itself: exercises the incidence branch rather
than the empty-relation branch. -/
private def loop : Graph (Bool → Bool → Bool) :=
  ⟨1, [⟨0, 0, fun a b => a != b⟩]⟩

example : (LabelCoverIncidence.reduce pairs false true loop).edges.map (fun d => (d.src, d.dst)) =
    [(0, 0), (0, 0)] := by decide

private theorem unsatVal_loop : (loop.toGraph id).unsatVal = 1 := by
  refine le_antisymm (ConstraintGraph.unsatVal_le_one _) ((ConstraintGraph.le_unsatVal_iff _).2
    fun σ => ?_)
  rw [Graph.unsatFrac_toGraph]
  cases h : σ 0 <;> norm_num [loop, h]

/-- The incidence loss of two is tight already on a single loop. -/
example : ((LabelCoverIncidence.reduce pairs false true loop).toGraph projectionEval).unsatVal =
    1 / 2 := by
  refine le_antisymm ?_ ?_
  · calc
      _ ≤ ((LabelCoverIncidence.reduce pairs false true loop).toGraph projectionEval).unsatFrac
          (fun _ : ℕ => ((false, false), false)) := ConstraintGraph.unsatVal_le _ _
      _ = 1 / 2 := by
        rw [Graph.unsatFrac_toGraph]
        norm_num [LabelCoverIncidence.reduce, LabelCoverIncidence.incidence,
          LabelCoverIncidence.block, LabelCoverIncidence.repair, pairs, loop, projectionEval]
  · simpa only [unsatVal_loop] using
      LabelCoverIncidence.half_unsatVal_le_reduce pairs false true (by decide) loop

/-- Contradictory parallel constraints retain two distinct left occurrence indices. -/
private def parallel : Graph (Bool → Bool → Bool) :=
  ⟨2, [⟨0, 1, fun a b => a == b⟩, ⟨0, 1, fun a b => a != b⟩]⟩

example : (LabelCoverIncidence.reduce pairs false true parallel).edges.map
    (fun d => (d.src, d.dst)) = [(0, 0), (0, 1), (1, 0), (1, 1)] := by decide

private theorem unsatVal_parallel : (parallel.toGraph id).unsatVal = 1 / 2 := by
  have hfrac (σ : ℕ → Bool) : (parallel.toGraph id).unsatFrac σ = 1 / 2 := by
    rw [Graph.unsatFrac_toGraph]
    cases h₀ : σ 0 <;> cases h₁ : σ 1 <;> norm_num [parallel, h₀, h₁]
  refine le_antisymm ?_ ((ConstraintGraph.le_unsatVal_iff _).2 fun σ => (hfrac σ).ge)
  simpa only [hfrac] using (parallel.toGraph id).unsatVal_le (fun _ => false)

example : ((LabelCoverIncidence.reduce pairs false true parallel).toGraph projectionEval).unsatVal =
    1 / 4 := by
  refine le_antisymm ?_ ?_
  · calc
      _ ≤ ((LabelCoverIncidence.reduce pairs false true parallel).toGraph projectionEval).unsatFrac
          (fun _ : ℕ => ((false, false), false)) := ConstraintGraph.unsatVal_le _ _
      _ = 1 / 4 := by
        rw [Graph.unsatFrac_toGraph]
        norm_num [LabelCoverIncidence.reduce, LabelCoverIncidence.incidence,
          LabelCoverIncidence.block, LabelCoverIncidence.repair, pairs, parallel, projectionEval]
  · have h := LabelCoverIncidence.half_unsatVal_le_reduce pairs false true (by decide) parallel
    rw [unsatVal_parallel] at h
    norm_num at h ⊢
    exact h

/-- Empty relation and edge-free input boundary cases. -/
example : ((LabelCoverIncidence.reduce pairs false true (⟨2, [⟨0, 1, fun _ _ => false⟩]⟩ :
    Graph (Bool → Bool → Bool))).toGraph projectionEval).unsatVal = 1 / 2 := by
  exact LabelCoverIncidence.unsatVal_contradiction false true (by decide)

example : (LabelCoverIncidence.reduce pairs false true (⟨0, []⟩ :
    Graph (Bool → Bool → Bool))).edges = [] := rfl

/-! ### Weighted Min-Rep reduction -/

private def star : Graph (Fin 2 → Fin 2) :=
  ⟨8, [⟨0, 5, id⟩, ⟨0, 7, fun _ => 0⟩]⟩

example : LabelCoverMinRep.minRep (.refl _) (.refl _) star =
    ⟨[2, 2, 2, 2, 1, 1, 1, 1], 4,
      [[[(0, true), (4, true)], [(1, true), (5, true)]],
        [[(0, true), (6, true)], [(1, true), (6, true)]]]⟩ := by
  decide

example : LabelCoverMinRep.minRep (.refl _) (.refl _) star ∈ (GapCMMSA 4 1 1).yes := by
  refine LabelCoverMinRep.minRep_mem_yes _ _ ?_ le_rfl
  refine (satisfiable_toGraph_projectionEval_iff star).2 ⟨fun _ => 1,
    fun v => if v = 5 then 1 else 0, ?_⟩
  decide

private def contradiction : Graph (Fin 2 → Fin 2) :=
  ⟨2, [⟨0, 1, id⟩, ⟨0, 1, fun a => a + 1⟩]⟩

private theorem half_le_unsatVal :
    1 / 2 ≤ (contradiction.toGraph projectionEval).unsatVal := by
  refine (ConstraintGraph.le_unsatVal_iff _).2 fun σ => ?_
  rw [Graph.unsatFrac_toGraph]
  have hcount : 1 ≤ contradiction.edges.countP fun d =>
      !projectionEval d.constraint (σ d.src) (σ d.dst) := by
    simp only [contradiction, List.countP_cons, List.countP_nil, projectionEval]
    generalize (σ 0).1 = a
    generalize (σ 1).2 = b
    revert a b
    decide
  have hlen : contradiction.edges.length = 2 := rfl
  rw [hlen]
  have : (1 : ℝ) ≤ (contradiction.edges.countP fun d =>
      !projectionEval d.constraint (σ d.src) (σ d.dst) : ℕ) := by exact_mod_cast hcount
  push_cast
  linarith

example : LabelCoverMinRep.minRep (.refl _) (.refl _) contradiction ∈ (GapCMMSA 4 (5 / 4) 1).no :=
  LabelCoverMinRep.minRep_mem_no _ _ le_rfl (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1 / (5 / 4) ^ 2) (by linarith [half_le_unsatVal])

example : LabelCoverMinRep.minRep (.refl _) (.refl _) (⟨3, []⟩ : Graph (Fin 2 → Fin 2)) =
    ⟨[], 1, []⟩ := by
  decide

/-! ### Parallel repetition and loop removal -/

private def conflict : Graph (Bool → Bool) :=
  ⟨2, [⟨0, 0, fun _ => false⟩, ⟨1, 0, fun _ => true⟩]⟩

example : conflict.NoParallelEdges := by decide
example : (⟨1, [⟨0, 0, id⟩, ⟨0, 1, id⟩, ⟨1, 0, id⟩]⟩ : Graph (Bool → Bool)).NoParallelEdges := by
  decide
example : ¬(⟨1, [⟨0, 1, id⟩, ⟨0, 1, id⟩]⟩ : Graph (Bool → Bool)).NoParallelEdges := by decide

example : (LabelCoverRepetition.pow 2 conflict).edges.map (fun d => (d.src, d.dst)) =
    [(0, 0), (4, 0), (2, 0), (5, 0)] := by decide
example : (LabelCoverRepetition.pow 2 conflict).vertices = 39 := by decide

private theorem unsatVal_conflict : (conflict.toGraph projectionEval).unsatVal = 1 / 2 := by
  refine le_antisymm ?_ ((ConstraintGraph.le_unsatVal_iff _).2 fun τ => ?_)
  · refine ((conflict.toGraph projectionEval).unsatVal_le fun _ => (false, false)).trans ?_
    rw [Graph.unsatFrac_toGraph]
    norm_num [conflict, projectionEval]
  · rw [Graph.unsatFrac_toGraph]
    cases h : (τ 0).2 <;> norm_num [conflict, projectionEval, h]

example (k : ℕ) :
    1 - ((LabelCoverRepetition.pow k conflict).toGraph projectionEval).unsatVal ≤
      (1 - (1 / 2) ^ 3 / 6000) ^ ((k : ℝ) / 2) := by
  have hlog : Real.logb 2 (Fintype.card Bool * Fintype.card Bool) = 2 := by
    rw [Fintype.card_bool, show ((2 : ℕ) : ℝ) * (2 : ℕ) = 2 ^ (2 : ℝ) by norm_num,
      Real.logb_rpow two_pos (by norm_num)]
  have h := LabelCoverRepetition.one_sub_unsatVal_pow_le (g := conflict) (by decide) (by simp)
    unsatVal_conflict.ge k
  rwa [hlog] at h

private def loopy : Graph (Bool → Bool → Bool) :=
  ⟨2, [⟨0, 0, fun a b => a != b⟩, ⟨0, 1, fun a b => a == b⟩]⟩

example : ¬loopy.IsLoopless := by decide
example : (Graph.deloop loopy).edges.map (fun d => (d.src, d.dst)) = [(0, 1), (0, 2)] := by decide
example : ¬(LabelCoverIncidence.reduce pairs false true loopy).NoParallelEdges := by decide
example : (LabelCoverIncidence.reduce pairs false true (Graph.deloop loopy)).NoParallelEdges := by
  decide

end CslibFrontierTests.LabelCoverIncidence
