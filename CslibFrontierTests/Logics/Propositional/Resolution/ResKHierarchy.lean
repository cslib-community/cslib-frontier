/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Logics.Propositional.Resolution.ResKHierarchy

/-!
# Tests for the strict `Res(k) ⊊ Res(k + 1)` hierarchy

Exercises `CslibFrontier.Logics.Propositional.Resolution.ResKHierarchy` as a strict `module`
client on concrete instances of `vecXor`, `xorLiftCNF`, `xorHeight`, `xorHeightConst`,
`blockRestrict`, `blockSwitching_prob_le`, `resK_strict_hierarchy_exponential`,
`resolution_vs_res2_exponential_separation`, and `resK_strict_hierarchy_superpolynomial`.
-/

public section

open Cslib.Logic.PL

namespace CslibFrontierTests.Logics.Propositional.Resolution.ResKHierarchy

/-- Concrete parity check and `(k + 1)`-ary XOR lift of a contradictory unit CNF. -/
theorem witness_xorLiftCNF :
    ResKHierarchy.vecXor (k := 1) (fun r : Fin 2 => r.val == 0) = true ∧
      (ResKHierarchy.xorVecs 1 true).length = 2 ∧
      ¬ (ResKHierarchy.xorLiftCNF 1
          [[((0 : Fin 1), true)], [((0 : Fin 1), false)]]).Satisfiable := by
  refine ⟨by decide, ResKHierarchy.length_xorVecs 1 true,
    ResKHierarchy.not_satisfiable_xorLiftCNF 1 ?_⟩
  rintro ⟨σ, hσ⟩
  cases h : σ 0 <;> simp [CNF.eval, Clause.eval, Literal.eval, h] at hσ

/-- Concrete values of `xorCover`, `xorHeight`, and `xorHeightConst` at `k = 1, b = 1`. -/
theorem witness_xorHeight :
    ResKHierarchy.xorCover 1 1 1 = 4 ∧
      ResKHierarchy.xorHeight 1 1 1 = 4 ∧
      ResKHierarchy.xorHeightConst 1 = 36 := by
  decide

/-- Concrete `blockRestrict` leaves the chosen coordinate free and fixes the remaining bit. -/
theorem witness_blockRestrict :
    let ω : Fin 1 → ResKHierarchy.BlockSample 1 :=
      fun _ => (⟨0, by omega⟩, fun r => r.val == 1)
    ResKHierarchy.blockRestrict ω (0, ⟨0, by omega⟩) = none ∧
      ResKHierarchy.blockRestrict ω (0, ⟨1, by omega⟩) = some true := by
  decide

/-- Concrete application of `blockSwitching_prob_le` on a `1`-DNF over `Fin 1 × Fin 2`. -/
theorem witness_blockSwitching :
    ResKHierarchy.blockProb (fun ω : Fin 1 → ResKHierarchy.BlockSample 1 =>
      ¬ SBI.HasShallowTree [[((0, (0 : Fin 2)), true)]]
          (ResKHierarchy.blockRestrict ω) (ResKHierarchy.xorHeight 1 1 1)) ≤ (1 / 2 : ℝ) ^ 1 :=
  ResKHierarchy.blockSwitching_prob_le 1 1 le_rfl 1 [[((0, (0 : Fin 2)), true)]] (by decide)

/-- Concrete instantiation of the exponential `Res(k) ⊊ Res(k + 1)` separation at `k = 1, n = 8`,
the `Res(1)` vs `Res(2)` separation, and the superpolynomial separation at `k = 2, d = 3`. -/
theorem witness_resK_hierarchy :
    (¬ (ResKHierarchy.resKHierarchyCNF 1 8).Satisfiable ∧
      (∀ c ∈ ResKHierarchy.resKHierarchyCNF 1 8, c.width ≤ 6) ∧
      ResK.RefutableInSize 2 (ResKHierarchy.resKHierarchyCNF 1 8)
        (ResKHierarchy.resKUpperConst 1 * 8 ^ 3) ∧
      ∀ s, (ResKHierarchy.resKHierarchyCNF 1 8).RefutableInSize s →
        2 ^ ((8 / 2 - 1) / 108) ≤ 3 * s) ∧
    (∃ n₀ : ℕ, ∀ n ≥ n₀,
      ¬ (ResKHierarchy.resKHierarchyCNF 2 n).Satisfiable ∧
      (∀ c ∈ ResKHierarchy.resKHierarchyCNF 2 n, c.width ≤ 9) ∧
      ResK.RefutableInSize 3 (ResKHierarchy.resKHierarchyCNF 2 n)
        (ResKHierarchy.resKUpperConst 2 * n ^ 3) ∧
      ¬ ResK.RefutableInSize 2 (ResKHierarchy.resKHierarchyCNF 2 n) (n ^ 3)) :=
  ⟨ResKHierarchy.resolution_vs_res2_exponential_separation (n := 8) (by omega),
   ResKHierarchy.resK_strict_hierarchy_superpolynomial 2 3⟩

end CslibFrontierTests.Logics.Propositional.Resolution.ResKHierarchy
