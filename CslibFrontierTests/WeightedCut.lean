/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.WeightedCut.Contraction
import CslibFrontier.Foundations.Combinatorics.WeightedCut.Multigraph
import Mathlib.Data.Fin.VecNotation

/-! Concrete multigraph weight-matrix, minimum-cut, and supervertex-contraction tests. -/

set_option linter.privateModule false

namespace CslibFrontierTests.WeightedCut

open Cslib Cslib.WeightedCut Cslib.Multigraph

private def ends : Fin 3 → Sym2 Bool
  | 0 => s(false, true)
  | 1 => s(true, false)
  | 2 => s(false, false)

private def sym {n : ℕ} (f : Fin n → Fin n → ℕ) : Fin n → Fin n → ℕ :=
  fun i j => if i < j then f i j else if j < i then f j i else 0

private def G4 : Fin 4 → Fin 4 → ℕ := sym fun i j =>
  match i.val, j.val with
  | 0, 1 => 3 | 1, 2 => 1 | 2, 3 => 4 | 0, 3 => 2 | _, _ => 0

example : weightMatrix ends false true = 2 ∧ weightMatrix ends false false = 0 ∧
    (∀ i j : Fin 3, contractMatrix G4 0 3 i j =
      sym (fun i j => match i.val, j.val with
        | 0, 1 => 3 | 1, 2 => 1 | 0, 2 => 4 | _, _ => 0) i j) ∧
    (∀ x : Fin 4, contractPart id (0 : Fin 4) 3 (by decide) x = ![0, 1, 2, 0] x) ∧
    (∀ i j : Fin 3, contractMatrix G4 0 1 i j =
      sym (fun i j => match i.val, j.val with
        | 0, 1 => 2 | 1, 2 => 4 | 0, 2 => 1 | _, _ => 0) i j) ∧
    embedCompact (1 : Fin 4) 1 = 3 ∧ compactIdx (1 : Fin 4) 3 (by decide) = 1 ∧
    (∀ x : Fin 4, contractPart id (0 : Fin 4) 1 (by decide) x = ![0, 0, 2, 1] x) ∧
    totalDoubledWeight G4 = 20 ∧ totalDoubledWeight (contractMatrix G4 0 1) = 14 ∧
    contractCut (1 : Fin 4) {0, 1} = {0} ∧ cutWeight G4 {0, 1} = 3 ∧
    cutWeight (contractMatrix G4 0 1) {0} = 3 ∧
    cutWeight G4 {0} = 5 ∧ cutWeight (contractMatrix G4 0 1) (contractCut 1 {0}) = 3 := by decide

example : cutWeight (weightMatrix ends) {false} = 2 ∧ minCut (weightMatrix ends) = 2 := by
  have hV : 2 ≤ Fintype.card Bool := by simp
  refine ⟨by rw [cutWeight_weightMatrix]; decide,
    le_antisymm ?_ ((le_minCut_iff _ 2).2 fun C _ => ?_)⟩
  · exact (minCut_weightMatrix_le_card_edgeCut ends (isNonTrivialCut_singleton hV false)).trans
      (ENat.natCast_le_natCast.mpr (by decide : (edgeCut ends {false}).card ≤ 2))
  · rw [cutWeight_weightMatrix]
    refine ENat.natCast_le_natCast.mpr ?_
    revert C
    unfold IsNonTrivialCut
    decide

-- Boundary witnesses: empty and singleton vertex sets yield `⊤`, distinct from a zero-weight
-- two-vertex graph whose global minimum cut weight is `0`.
example : minCut (fun _ _ : Fin 0 => 0) = ⊤ :=
  (minCut_eq_top_iff _).mpr (by decide)

example : minCut (fun _ _ : Fin 1 => 0) = ⊤ :=
  (minCut_eq_top_iff _).mpr (by decide)

example : minCut (fun _ _ : Fin 2 => 0) = 0 :=
  le_antisymm
    ((minCut_le_cutWeight _ (C := {0}) ⟨by decide, by decide⟩).trans_eq
      (congrArg Nat.cast (by decide : cutWeight (fun _ _ : Fin 2 => 0) {0} = 0)))
    zero_le

example : 0 < minCut (fun _ _ : Fin 1 => 0) :=
  (minCut_pos_iff _).mpr fun C hC => by
    have := (isNonTrivialCut_iff_card C).mp hC
    rw [Fintype.card_fin] at this
    omega

end CslibFrontierTests.WeightedCut
