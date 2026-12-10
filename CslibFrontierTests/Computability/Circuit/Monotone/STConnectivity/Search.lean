/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.STConnectivity.Search

/-!
# Tests for `Circuit.Monotone.STConnectivity.Search`

Concrete checks for `paddedBit`, `FindChange`, tightness of the binary-search decision-tree lower
bound `clog_le_depth_of_solves_findChange`, and instantiation of the discrepancy-lifted
inner-product communication bound `clog_mul_bits_le_depth_of_solves_findChange_dotProduct`.
-/

namespace CslibFrontierTests.Computability.Circuit.Monotone.STConnectivity.Search

open Cslib Cslib.Circuits.Monotone

/-- `paddedBit` places `false` at `0`, `z` at interior positions, and `true` at `l + 1`. -/
example :
    let z : Fin 3 → Bool := fun i => decide (i.val ≠ 1)
    paddedBit z 0 = false ∧ paddedBit z 1 = true ∧ paddedBit z 2 = false ∧
    paddedBit z 3 = true ∧ paddedBit z 4 = true := by
  decide

/-- `FindChange` holds at every transition index and fails where adjacent padded bits agree;
for `l = 0`, index `0` is always a transition from `false` to `true`. -/
example :
    let z : Fin 3 → Bool := fun i => decide (i.val = 2)
    FindChange 3 z 2 ∧ ¬ FindChange 3 z 0 ∧ ¬ FindChange 3 z 1 ∧ ¬ FindChange 3 z 3 ∧
    FindChange 0 Fin.elim0 0 := by
  simp [FindChange, paddedBit]

/-- Optimal binary-search decision tree of depth `2 = Nat.clog 2 4` solving `FindChange 3`,
witnessing tightness of `clog_le_depth_of_solves_findChange`. -/
example :
    ∃ t : DecisionTree (Fin 3) (Fin 4),
      (∀ z : Fin 3 → Bool, FindChange 3 z (t.eval z)) ∧
      Nat.clog 2 (3 + 1) ≤ t.depth ∧ t.depth = 2 := by
  let t : DecisionTree (Fin 3) (Fin 4) :=
    .node 1
      (.node 2 (.leaf 3) (.leaf 2))
      (.node 0 (.leaf 1) (.leaf 0))
  have ht : ∀ z : Fin 3 → Bool, FindChange 3 z (t.eval z) := by
    intro z
    cases h1 : z 1 <;> [cases h2 : z 2; cases h0 : z 0] <;>
      simp [t, DecisionTree.eval, FindChange, paddedBit, *]
  exact ⟨t, ht, clog_le_depth_of_solves_findChange 3 t ht, rfl⟩

/-- Instantiating `clog_mul_bits_le_depth_of_solves_findChange_dotProduct` at `l = 2`, `b = 2048`
forces `6 ≤ p.depth` (since `Nat.clog 2 3 = 2` and `2 * 2048 = 4096 > 768 * 5`). -/
example
    (p : Communication.Protocol
      (Fin 2 → BitString 2048) (Fin 2 → BitString 2048) (Fin 3))
    (hp : ∀ x y, FindChange 2 (fun i => x i ⬝ᵥ y i) (p.run x y)) :
    6 ≤ p.depth := by
  have h := clog_mul_bits_le_depth_of_solves_findChange_dotProduct
    (l := 2) (b := 2048) (by decide) le_rfl p hp
  have hclog : Nat.clog 2 (2 + 1) = 2 := by decide
  rw [hclog] at h
  omega

end CslibFrontierTests.Computability.Circuit.Monotone.STConnectivity.Search
