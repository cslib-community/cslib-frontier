/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Formula.LeafWeighting

/-!
# Client tests for `CslibFrontier.Computability.Circuit.Boolean.Formula.LeafWeighting`

Concrete instances exercising weighted leaf size, variable-block AND/OR composition,
disjoint-variable direct sums, single-variable duplication, and monotone formula leaf weighting.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.Formula.LeafWeighting

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean

/-- Exact weighted leaf size under `Formula.bind` on a concrete De Morgan formula. -/
example :
    let F : Formula Boolean.signature 2 :=
      (Formula.input 0).and (Formula.input 1)
    let s : Fin 2 → Formula Boolean.signature 2 :=
      ![(Formula.input 0).or (Formula.input 1), (Formula.input 1).not]
    (F.bind s).weightedLeafSize ![2, 3] = 8 := by
  intro F s
  rw [Formula.weightedLeafSize_bind, Fin.sum_univ_two]
  simp [F, s, Formula.leafSizeIn_and, Formula.leafSizeIn_input]

/-- Exact leaf-weighting composition identity and uniform `andFn`/`orFn` block composition
for `x₀` (`formulaSize = 1`). -/
example :
    let id1 : BooleanFunction 1 := fun x => x 0
    formulaSize (compAnd ![3] id1) = weightedFormulaSize ![3] id1 ∧
      formulaSize (compOr ![3] id1) = weightedFormulaSize ![3] id1 ∧
      formulaSize (id1 ⋄ CompositionDirectSum.andFn 3) = 3 * formulaSize id1 ∧
      formulaSize (id1 ⋄ CompositionDirectSum.orFn 3) = 3 * formulaSize id1 := by
  intro id1
  have hw : ∀ i : Fin 1, 1 ≤ (![3] : Fin 1 → ℕ) i := fun i => by rw [Fin.eq_zero i]; decide
  refine ⟨formulaSize_compAnd_eq_weightedFormulaSize hw id1,
    formulaSize_compOr_eq_weightedFormulaSize hw id1,
    formulaSize_blockCompose_andFn (by decide) id1,
    formulaSize_blockCompose_orFn (by decide) id1⟩

/-- Exact disjoint-variable direct-sum identities for De Morgan and monotone formulas. -/
example :
    let f : BooleanFunction 1 := fun x => x 0
    formulaSize (disjointOr f f) = formulaSize f + formulaSize f ∧
      formulaSize (disjointAnd f f) = formulaSize f + formulaSize f ∧
      Monotone.formulaSize (disjointOr f f) = Monotone.formulaSize f + Monotone.formulaSize f ∧
      Monotone.formulaSize (disjointAnd f f) =
        Monotone.formulaSize f + Monotone.formulaSize f := by
  intro f
  have hmono : Monotone f := fun _ _ h => h 0
  have hf0 : ∃ a₀ : BitString 1, f a₀ = false := ⟨![false], rfl⟩
  have hf1 : ∃ a₁ : BitString 1, f a₁ = true := ⟨![true], rfl⟩
  exact ⟨formulaSize_disjointOr_eq_add hf0 hf0, formulaSize_disjointAnd_eq_add hf1 hf1,
    Monotone.formulaSize_disjointOr_eq_add hmono hmono hf0 hf0,
    Monotone.formulaSize_disjointAnd_eq_add hmono hmono hf1 hf1⟩

/-- Duplicating an inessential coordinate leaves formula size unchanged; duplicating an essential
coordinate with one optimal leaf adds `1`. -/
example :
    let proj0 : BooleanFunction 2 := fun x => x 0
    formulaSize (dupAnd 1 proj0) = formulaSize proj0 ∧
      formulaSize (dupAnd 0 proj0) = formulaSize proj0 + 1 := by
  intro proj0
  have hnot : ¬ EssentialAt proj0 1 := by
    rintro ⟨x, y, hxy, hne⟩
    exact hne (hxy 0 (by decide))
  have hess : EssentialAt proj0 0 :=
    ⟨![false, false], ![true, false], fun k hk => by fin_cases k <;> simp_all, by decide⟩
  refine ⟨(formulaSize_dupAnd_eq_self_iff 1 proj0).2 hnot, ?_⟩
  rw [formulaSize_dupAnd_eq_add_one_iff_of_essentialAt hess]
  refine ⟨Formula.input 0, fun _ => rfl, le_antisymm ?_ (formulaSize_le (fun _ => rfl)), rfl⟩
  obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq proj0
  rw [← hFL]
  exact (one_le_leafSizeIn_of_essentialAt hess hF).trans (Formula.leafSizeIn_le_leafSize {0} F)

/-- Monotone leaf-weighting composition identity on a concrete monotone function. -/
example :
    let f : BooleanFunction 1 := fun x => x 0
    Monotone.formulaSize (compAnd ![2] f) = Monotone.weightedFormulaSize ![2] f :=
  Monotone.formulaSize_compAnd_eq_weightedFormulaSize
    (fun i => by rw [Fin.eq_zero i]; decide) fun _ _ h => h 0

end CslibFrontierTests.Computability.Circuit.Boolean.Formula.LeafWeighting
