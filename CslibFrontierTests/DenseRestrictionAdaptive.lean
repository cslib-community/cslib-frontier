/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.DenseRestrictionAdaptive
import Mathlib.Tactic.NormNum

/-! Representatives and non-vacuity checks for `DenseRestrictionAdaptive`. -/


namespace CslibFrontierTests.DenseRestrictionAdaptive

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Communication Formula

private def proj0 : BitString 1 → Bool := fun x => x 0

/-- Aux-positive selector converse witness on `m = 1, n = 1` for a singleton table:
`p_{(true)}` is positive (`AuxSigned φ true`), giving `CC(R_g({Z})) ≤ 0`. -/
example :
    let Z : Fin 1 → BitString 1 := fun _ _ => true
    let φ : Formula signature (1 * 1 + 2 ^ 1) := .input (auxVar (fun _ => true))
    AuxSigned φ true ∧ Protocol.ecomplexity (composeKW proj0) {Z} {Z} ≤ 0 := by
  intro Z φ
  refine ⟨Or.inl rfl, ?_⟩
  have hle : Protocol.ecomplexity (composeKW proj0) {Z} {Z} ≤ φ.depthWith binaryCost :=
    ecomplexity_composeKW_le_of_auxPositive (Or.inl rfl) fun W hW q => by
      subst hW
      have hrv : (fun _ : Fin 1 => true) = rowValues proj0 Z :=
        funext fun i => by simp [Z, rowValues, proj0]
      simp [φ, auxInput_auxVar, hrv]
  exact hle.trans (by simp [φ])

/-- Comparable two-label slice witness (`00 < 11` on `m = 2` rows) gives zero depth loss. -/
example (X : Set (Fin 2 → BitString 1))
    (hsub : {Z | rowValues proj0 Z = (fun _ => false) ∨
      rowValues proj0 Z = (fun _ => true)} ⊆ X) :
    (formulaDepth proj0 : ℕ∞) ≤ Protocol.ecomplexity (composeKW proj0) X X :=
  formulaDepth_le_ecomplexity_comparable_slice (c₀ := fun _ => false) (c₁ := fun _ => true)
    (fun h => Bool.false_ne_true (congrFun h 0)) (fun _ h => Bool.noConfusion h)
    hsub ⟨fun _ => false, rfl⟩ ⟨fun _ => true, rfl⟩

/-- Incomparable two-label slice witness (`01 ∥ 10` on `m = 2` rows) gives `⌈log₂ n⌉ = 0`
loss. -/
example (X : Set (Fin 2 → BitString 1))
    (hsub : {Z | rowValues proj0 Z = (fun i => decide (i = 1)) ∨
      rowValues proj0 Z = (fun i => decide (i = 0))} ⊆ X) :
    (formulaDepth proj0 : ℕ∞) ≤ Protocol.ecomplexity (composeKW proj0) X X + Nat.clog 2 1 :=
  formulaDepth_le_ecomplexity_incomparable_slice
    (c₀ := fun i => decide (i = 1)) (c₁ := fun i => decide (i = 0))
    (fun h => by have := congrFun h 0; revert this; decide)
    hsub ⟨fun _ => false, rfl⟩ ⟨fun _ => true, rfl⟩

/-- An adaptive row-query tree with at most `b = 1` query per row and depth-0 predicates yields
leaf row formulas of `binaryCost` depth `≤ 0`. -/
public theorem adaptive_tree_depth_zero_check :
    let T : RowQueryTree 2 2 :=
      .branch 0 (.input 0)
        (.branch 1 (.input 1) .leaf .leaf)
        (.branch 1 (.input 0) .leaf .leaf)
    T.QueriesBounded (fun _ => 1) ∧ T.PredDepthLe 0 ∧
      ∀ R ∈ T.leafPreds (fun _ => []), ∀ i,
        (RowQueryTree.rowFormula R i).depthWith binaryCost ≤ 0 := by
  intro T
  have hb : T.QueriesBounded (fun _ => 1) := by
    simp [T, RowQueryTree.QueriesBounded]
  have hd : T.PredDepthLe 0 := by simp [T, RowQueryTree.PredDepthLe]
  refine ⟨hb, hd, fun R hR i => ?_⟩
  simpa using RowQueryTree.rowFormula_depth_le_of_predDepthLe T hb hd R hR i

/-- Pointwise row-fiber bound and adaptive summary bound typecheck cleanly at concrete arities. -/
example (S : Finset (BitString 2)) (hhard : HardSet (fun x => x 0) S 2 (1 / 8))
    (T : RowQueryTree 2 2) (hb : T.QueriesBounded (fun _ => 1))
    (hTd : ∀ R ∈ T.leafPreds (fun _ => []), ∀ i,
      (RowQueryTree.rowFormula R i).depthWith binaryCost ≤ 1)
    (X : Set (Fin 2 → BitString 2)) [DecidablePred (· ∈ X)]
    (p : Protocol (Fin 2 → BitString 2) (Fin 2 → BitString 2) (Option (Fin 2 × Fin 2)))
    (hp : p.Solves (composeKW (fun x => x 0)) X X) (hpd : p.depth ≤ 1) :
    ((adaptiveHighCells T (fun x => x 0) S X).card : ℝ) / (S.card : ℝ) ^ 2 ≤
      (1 / 2 + 16 * 2 * (1 / 8) * (2 : ℝ) ^ 1) ^ 2 :=
  density_highCells_adaptive_le (t := 2) (m := 2) (b := 1) (by omega) (by norm_num)
    (by norm_num) hhard T hb hTd hp hpd

end CslibFrontierTests.DenseRestrictionAdaptive
