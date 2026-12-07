/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Logics.Propositional.Resolution.ResKHierarchy
import CslibFrontier.Computability.DecisionTree.Sensitivity
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FinCases

/-!
# Tests for the strict `Res(k) ⊊ Res(k + 1)` hierarchy

Exercises `CslibFrontier.Logics.Propositional.Resolution.ResKHierarchy` as a strict `module`
client on concrete instances of `xorVecs`, `xorLiftCNF`, `xorHeight`, `xorHeightConst`,
`blockRestrict`, `blockSwitching_prob_le`, `resK_strict_hierarchy_exponential`,
`resolution_vs_res2_exponential_separation`, and `resK_strict_hierarchy_superpolynomial`.
-/

public section

open Cslib.Logic.PL

namespace CslibFrontierTests.Logics.Propositional.Resolution.ResKHierarchy

/-- Concrete `(k + 1)`-ary XOR lift of a contradictory unit CNF and `xorVecs` cardinality. -/
theorem witness_xorLiftCNF :
    (ResKHierarchy.xorVecs 1 true).length = 2 ∧
      ¬ (ResKHierarchy.xorLiftCNF 1
          [[((0 : Fin 1), true)], [((0 : Fin 1), false)]]).Satisfiable := by
  refine ⟨ResKHierarchy.length_xorVecs 1 true,
    ResKHierarchy.not_satisfiable_xorLiftCNF 1 ?_⟩
  rintro ⟨σ, hσ⟩
  cases h : σ 0 <;> simp [CNF.eval, Clause.eval, Literal.eval, h] at hσ

/-- Concrete values of `xorHeight` and `xorHeightConst` at `k = 1, b = 1`. -/
theorem witness_xorHeight :
    ResKHierarchy.xorHeight 1 1 1 = 4 ∧
      ResKHierarchy.xorHeightConst 1 = 36 := by
  decide

/-- Concrete `blockRestrict` leaves the chosen coordinate free and fixes the remaining bit. -/
theorem witness_blockRestrict :
    let ω : Fin 1 → ResKHierarchy.BlockSample 1 :=
      fun _ => ⟨⟨0, by omega⟩, fun r => r.val == 1⟩
    ResKHierarchy.blockRestrict ω (0, ⟨0, by omega⟩) = none ∧
      ResKHierarchy.blockRestrict ω (0, ⟨1, by omega⟩) = some true := by
  decide

/-- Concrete strictly-positive-LHS application of `blockSwitching_prob_le` at `k = 1, j = 1, b = 1`
on a 5-block OR `1`-DNF over `Fin 5 × Fin 2` (`xorHeight 1 1 1 = 4`, so choosing `freeCoord = 0`
in every block leaves all 5 variables free and forces decision-tree depth `5 > 4`). -/
theorem witness_blockSwitching :
    let F : DNF (Fin 5 × Fin 2) :=
      [[((0, (0 : Fin 2)), true)], [((1, (0 : Fin 2)), true)], [((2, (0 : Fin 2)), true)],
       [((3, (0 : Fin 2)), true)], [((4, (0 : Fin 2)), true)]]
    0 < ResKHierarchy.blockProb (fun ω : Fin 5 → ResKHierarchy.BlockSample 1 =>
        ¬ SBI.HasShallowTree F (ResKHierarchy.blockRestrict ω) (ResKHierarchy.xorHeight 1 1 1)) ∧
    ResKHierarchy.blockProb (fun ω : Fin 5 → ResKHierarchy.BlockSample 1 =>
        ¬ SBI.HasShallowTree F (ResKHierarchy.blockRestrict ω) (ResKHierarchy.xorHeight 1 1 1)) ≤
      (1 / 2 : ℝ) ^ 1 := by
  intro F
  refine ⟨?_, ResKHierarchy.blockSwitching_prob_le 1 1 le_rfl 1 F (by decide)⟩
  let ω₀ : Fin 5 → ResKHierarchy.BlockSample 1 := fun _ => ⟨0, fun _ => false⟩
  have hnot : ¬ SBI.HasShallowTree F (ResKHierarchy.blockRestrict ω₀)
      (ResKHierarchy.xorHeight 1 1 1) := by
    rintro ⟨T, hTd, hTc⟩
    let S : Finset (Fin 5 × Fin 2) := Finset.univ.image fun v : Fin 5 => (v, (0 : Fin 2))
    have hsub := Cslib.DecisionTree.subset_queries_of_forall_update_ne hTc
      (x := fun _ => false) (S := S) fun p hp => by
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hp
        fin_cases v <;> decide
    have hScard : S.card = 5 := by
      rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1, Finset.card_univ,
        Fintype.card_fin]
    have hcard := (Finset.card_le_card hsub).trans (T.card_queries_le_depth _)
    have hh : ResKHierarchy.xorHeight 1 1 1 = 4 := by decide
    omega
  exact (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mpr
    ⟨ω₀, hnot, Cslib.Probability.PMF.mem_support_uniformOfFintype ω₀⟩

/-- Concrete non-vacuous instantiation of the `Res(1)` vs `Res(2)` separation at `n = 650`
(yielding `8 ≤ 3 * s`, hence `s ≥ 3`) and the superpolynomial separation at `k = 2, d = 3`. -/
theorem witness_resK_hierarchy :
    (¬ (ResKHierarchy.resKHierarchyCNF 1 650).Satisfiable ∧
      (∀ c ∈ ResKHierarchy.resKHierarchyCNF 1 650, c.width ≤ 6) ∧
      ResK.RefutableInSize 2 (ResKHierarchy.resKHierarchyCNF 1 650)
        (ResKHierarchy.resKUpperConst 1 * 650 ^ 3) ∧
      ∀ s, (ResKHierarchy.resKHierarchyCNF 1 650).RefutableInSize s → 8 ≤ 3 * s) ∧
    (∃ n₀ : ℕ, ∀ n ≥ n₀,
      ¬ (ResKHierarchy.resKHierarchyCNF 2 n).Satisfiable ∧
      (∀ c ∈ ResKHierarchy.resKHierarchyCNF 2 n, c.width ≤ 9) ∧
      ResK.RefutableInSize 3 (ResKHierarchy.resKHierarchyCNF 2 n)
        (ResKHierarchy.resKUpperConst 2 * n ^ 3) ∧
      ¬ ResK.RefutableInSize 2 (ResKHierarchy.resKHierarchyCNF 2 n) (n ^ 3)) :=
  ⟨ResKHierarchy.resolution_vs_res2_exponential_separation (n := 650) (by omega),
   ResKHierarchy.resK_strict_hierarchy_superpolynomial (k := 2) (by omega) 3⟩

end CslibFrontierTests.Logics.Propositional.Resolution.ResKHierarchy
