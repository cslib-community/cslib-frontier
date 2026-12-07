/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.BranchingProgram.ReadK
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for syntactic read-`k`-times branching programs

Strict-`module` client checks covering `NBP.IsReadK`, `BranchingProgram.IsReadK`,
`BalancedRectangle`, `reedSolomonCode`, `upperHalfAdjMatrix`, and `expanderWalkQuadForm`.
-/

public section

namespace CslibFrontierTests.Computability.BranchingProgram.ReadK

open Cslib.BranchingPrograms Matrix

/-- A 2-node `NBP` reading coordinate `0` once is `IsReadK 1` and `IsReadOnce`. -/
theorem nbp_readOnce_example :
    let P : NBP (Fin 2) Bool 2 := .node .target [{ head := 0, label := some (0, true) }]
    P.IsReadK 1 ∧ P.IsReadOnce := by
  intro P
  refine ⟨by decide, ?_⟩
  exact (NBP.isReadK_one_iff_isReadOnce P).mp (by decide)

/-- An `NBP` testing coordinate `0` twice on a single path is `IsReadK 2` but not `IsReadK 1`. -/
theorem nbp_readTwo_not_readOne :
    let P : NBP (Fin 2) Bool 3 :=
      .node (.node .target [{ head := 0, label := some (0, true) }])
        [{ head := 1, label := some (0, false) }]
    P.IsReadK 2 ∧ ¬ P.IsReadK 1 := by
  intro P
  exact ⟨by decide, by decide⟩

/-- A deterministic `BranchingProgram` reading coordinate `0` and then `1` is `IsReadK 1`, as are
its complement and its translation to `NBP`. -/
theorem bp_readOne_compl_toNBP :
    let nodes : BranchingProgram.Nodes (Fin 2) Bool 4 :=
      .node (.node (.node (.node .empty (.sink false)) (.sink true))
        (.branch 1 (fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩)))
        (.branch 0 (fun b => if b then ⟨2, by decide⟩ else ⟨0, by decide⟩))
    let P : BranchingProgram (Fin 2) Bool := { nodes := nodes, start := ⟨3, by decide⟩ }
    P.IsReadK 1 ∧ P.compl.IsReadK 1 ∧ P.toNBP.IsReadK 1 := by
  intro nodes P
  have hP : P.IsReadK 1 := by decide
  have hcompl : P.compl.IsReadK 1 := (BranchingProgram.isReadK_compl_iff 1 P).mpr hP
  exact ⟨hP, hcompl, hP.toNBP⟩

/-- Concrete `BalancedRectangle` witness on `Fin 2 → Bool` with `s = 1`. -/
def concreteBalancedRectangle : BalancedRectangle 2 Bool 1 where
  left := {0}
  right := {1}
  disjoint := by decide
  card_left := by decide
  card_right := by decide
  predLeft x := x 0 = true
  predRight x := x 1 = false
  indepLeft x y h := by simp [h 0 (by decide)]
  indepRight x y h := by simp [h 1 (by decide)]

theorem mem_concreteBalancedRectangle :
    (fun i : Fin 2 => if i = 0 then true else false) ∈ concreteBalancedRectangle.toSet := by
  simp [BalancedRectangle.toSet, concreteBalancedRectangle]

/-- Concrete membership and cardinality check for `reedSolomonCode 3 2 1`. -/
theorem reedSolomonCode_concrete :
    let _ : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    (fun _ : Fin 2 => (1 : ZMod 3)) ∈ reedSolomonCode 3 2 1 ∧
      (reedSolomonCode 3 2 1).ncard = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine ⟨?_, ?_⟩
  · rw [mem_reedSolomonCode_iff]
    exact ⟨Polynomial.C 1, by simp, fun _ => by simp⟩
  · simpa using card_reedSolomonCode (p := 3) (m := 2) (K := 1) (by decide) (by decide)

/-- `upperHalfAdjMatrix_add_transpose` equals the adjacency matrix on `K₃`. -/
theorem upperHalfAdjMatrix_complete3 :
    upperHalfAdjMatrix (⊤ : SimpleGraph (Fin 3)) +
      (upperHalfAdjMatrix (⊤ : SimpleGraph (Fin 3)))ᵀ =
        (⊤ : SimpleGraph (Fin 3)).adjMatrix (ZMod 2) :=
  upperHalfAdjMatrix_add_transpose (⊤ : SimpleGraph (Fin 3))

end CslibFrontierTests.Computability.BranchingProgram.ReadK
