/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.BranchingProgram.TimeSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for general branching program time–space tradeoffs

Strict-`module` client checks covering `BranchingProgram.evalTime`, `BranchingProgram.RunsInTime`,
`BranchingProgram.IsOblivious`, `quadFormZMod`, `cauchyMatrix_blockRank_eq`, and
`quadForm_sublinear_time_impossible`.
-/

public section

namespace CslibFrontierTests.Computability.BranchingProgram.TimeSpace

open Cslib.BranchingPrograms Matrix

/-- A 2-query branching program on `Fin 2 → Bool` has `evalTime = 2`, `RunsInTime 2`, and is
oblivious over horizon `2`. -/
theorem twoStep_evalTime_runsInTime_oblivious :
    let nodes : BranchingProgram.Nodes (Fin 2) Bool 4 :=
      .node (.node (.node (.node .empty (.sink false)) (.sink true))
        (.branch 1 (fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩)))
        (.branch 0 (fun b => if b then ⟨2, by decide⟩ else ⟨0, by decide⟩))
    let P : BranchingProgram (Fin 2) Bool := { nodes := nodes, start := ⟨3, by decide⟩ }
    P.evalTime (fun _ => true) = 2 ∧ P.RunsInTime 2 ∧ P.IsOblivious 2 := by
  intro nodes P
  have hcanon (x : Fin 2 → Bool) : x = fun i => if i = 0 then x 0 else x 1 := by
    ext i; fin_cases i <;> rfl
  refine ⟨by decide, fun x => ?_, ?_⟩
  · rw [hcanon x]
    cases x 0 <;> cases x 1 <;> decide
  · refine ⟨fun t => if t.val = 0 then 0 else 1, fun x t ht i next hstep => ?_⟩
    rw [hcanon x] at hstep
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h0 | rfl
    · have : t = 0 := Nat.lt_one_iff.mp h0
      subst this
      cases hstep
      rfl
    · cases hx0 : x 0 <;> simp only [hx0] at hstep
      · cases hstep
      · cases hstep
        rfl

/-- Concrete `quadFormZMod` evaluation and `cauchyMatrix_blockRank_eq` for `p = 5`, `m = 2`. -/
theorem cauchyMatrix_5_2_check :
    let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    quadFormZMod (cauchyMatrix 5 2) ![1, 2] = false ∧
      (cauchyMatrix 5 2 + (cauchyMatrix 5 2)ᵀ).blockRank
        ({0} : Set (Fin 2)) ({1} : Set (Fin 2)) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨?_, ?_⟩
  · have h1 : (1 : ZMod 5)⁻¹ = 1 := inv_one
    have h2 : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right rfl
    have h3 : (3 : ZMod 5)⁻¹ = 2 := inv_eq_of_mul_eq_one_right rfl
    simp only [quadFormZMod, cauchyMatrix, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      decide_eq_false_iff_not]
    norm_num [h1, h2, h3]
    intro h
    have hv : (21 : ZMod 5).val = (0 : ZMod 5).val := congrArg ZMod.val h
    change 1 = 0 at hv
    exact Nat.one_ne_zero hv
  · simpa using cauchyMatrix_blockRank_eq (p := 5) (m := 2) (s := 1) (by decide) (by decide)
      {0} {1} (by decide) (by decide)

/-- Applying `quadForm_sublinear_time_impossible` to `x₀ * x₁` over `ZMod 2` (`m = 2, s = 1`)
rules out `RunsInTime 0` for any `BranchingProgram (Fin 2) Bool` computing it. -/
theorem and_not_runsInTime_zero (P : BranchingProgram (Fin 2) Bool)
    (hP : ∀ x, P.eval x = Cslib.BitString.quadForm !![0, 1; 0, 0] x) :
    ¬ P.RunsInTime 0 := by
  refine quadForm_sublinear_time_impossible (m := 2) (s := 1) !![0, 1; 0, 0] (by decide)
    (fun A B hAB hA hB => ?_) P hP
  have hsum : A.card + B.card ≤ 2 := by
    rw [← Finset.card_union_of_disjoint hAB]
    exact (Finset.card_le_univ (A ∪ B)).trans (by decide)
  have hA1 : A.card = 1 := by omega
  have hB1 : B.card = 1 := by omega
  rcases Finset.card_eq_one.mp hA1 with ⟨a, rfl⟩
  rcases Finset.card_eq_one.mp hB1 with ⟨b, rfl⟩
  have hab : a ≠ b := Finset.disjoint_singleton.mp hAB
  have hr1 : ∀ {u v : Fin 2}, u ≠ v →
      (!![0, 1; 0, 0] + (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2))ᵀ).blockRank
        ({u} : Set (Fin 2)) ({v} : Set (Fin 2)) = 1 := by
    intro u v huv
    rw [Matrix.blockRank_eq_rank]
    have hsub : ((!![0, 1; 0, 0] +
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2))ᵀ).submatrix
        (Subtype.val : ({u} : Set (Fin 2)) → Fin 2)
        (Subtype.val : ({v} : Set (Fin 2)) → Fin 2)).reindex
        (Equiv.Set.singleton u) (Equiv.Set.singleton v) =
        (1 : Matrix Unit Unit (ZMod 2)) := by
      ext ⟨⟩ ⟨⟩
      fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide
    rw [← Matrix.rank_reindex (Equiv.Set.singleton u) (Equiv.Set.singleton v), hsub,
      Matrix.rank_one]
    simp
  simpa using le_of_eq (hr1 hab).symm

end CslibFrontierTests.Computability.BranchingProgram.TimeSpace
