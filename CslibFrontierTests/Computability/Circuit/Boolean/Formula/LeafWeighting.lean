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
disjoint-variable direct sums, single-variable duplication, and extended-valued (`ℕ∞`) monotone
formula leaf weighting (including `⊤` on non-monotone inputs).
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

/-- Exact leaf-weighting composition identity and uniform `threshold k k`/`threshold k 1` block
composition for `x₀` (`formulaSize = 1`). -/
example :
    let id1 : BooleanFunction 1 := fun x => x 0
    formulaSize (compAnd ![3] id1) = weightedFormulaSize ![3] id1 ∧
      formulaSize (compOr ![3] id1) = weightedFormulaSize ![3] id1 ∧
      formulaSize (id1 ⋄ Cslib.threshold 3 3) = 3 * formulaSize id1 ∧
      formulaSize (id1 ⋄ Cslib.threshold 3 1) = 3 * formulaSize id1 := by
  intro id1
  have hw : ∀ i : Fin 1, 1 ≤ (![3] : Fin 1 → ℕ) i := fun i => by rw [Fin.eq_zero i]; decide
  refine ⟨formulaSize_compAnd_eq_weightedFormulaSize hw id1,
    formulaSize_compOr_eq_weightedFormulaSize hw id1,
    formulaSize_blockCompose_threshold_self (by decide) id1,
    formulaSize_blockCompose_threshold_one (by decide) id1⟩

/-- Exact disjoint-variable direct-sum identities for De Morgan and `ℕ∞`-valued monotone
formulas. -/
example :
    let f : BooleanFunction 1 := fun x => x 0
    formulaSize (disjointOr f f) = formulaSize f + formulaSize f ∧
      formulaSize (disjointAnd f f) = formulaSize f + formulaSize f ∧
      Monotone.eformulaSize (disjointOr f f) = Monotone.eformulaSize f + Monotone.eformulaSize f ∧
      Monotone.eformulaSize (disjointAnd f f) =
        Monotone.eformulaSize f + Monotone.eformulaSize f := by
  intro f
  have hf0 : ∃ a₀ : BitString 1, f a₀ = false := ⟨![false], rfl⟩
  have hf1 : ∃ a₁ : BitString 1, f a₁ = true := ⟨![true], rfl⟩
  exact ⟨formulaSize_disjointOr_eq_add hf0 hf0, formulaSize_disjointAnd_eq_add hf1 hf1,
    Monotone.eformulaSize_disjointOr_eq_add hf0 hf0,
    Monotone.eformulaSize_disjointAnd_eq_add hf1 hf1⟩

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
    ⟨![false, false], ![true, false], fun k hk => by
      match k with
      | ⟨0, _⟩ => exact absurd rfl hk
      | ⟨1, _⟩ => rfl, by decide⟩
  refine ⟨(formulaSize_dupAnd_eq_self_iff 1 proj0).2 hnot, ?_⟩
  rw [formulaSize_dupAnd_eq_add_one_iff_of_essentialAt hess]
  refine ⟨Formula.input 0, fun _ => rfl, le_antisymm ?_ (formulaSize_le (fun _ => rfl)), rfl⟩
  obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq proj0
  rw [← hFL]
  exact (one_le_leafSizeIn_of_essentialAt hess hF).trans (Formula.leafSizeIn_le_leafSize {0} F)

/-- Monotone leaf-weighting composition identity on a concrete monotone function, and `⊤` boundary
check confirming non-monotone negation does not collapse to `0`. -/
example :
    let f : BooleanFunction 1 := fun x => x 0
    let neg : BooleanFunction 1 := fun x => !(x 0)
    Monotone.eformulaSize (compAnd ![2] f) = Monotone.eweightedFormulaSize ![2] f ∧
      Monotone.eformulaSize neg = ⊤ := by
  intro f neg
  refine ⟨Monotone.eformulaSize_compAnd_eq_eweightedFormulaSize
    (fun i => by rw [Fin.eq_zero i]; decide) f, ?_⟩
  refine not_ne_iff.mp (mt Monotone.eformulaSize_ne_top_iff.mp ?_)
  intro hmono
  have hle : (fun _ : Fin 1 => false) ≤ (fun _ : Fin 1 => true) := fun _ => Bool.false_le _
  have := hmono hle
  simp only [neg, Bool.not_false, Bool.not_true] at this
  exact absurd this (by decide)

end CslibFrontierTests.Computability.Circuit.Boolean.Formula.LeafWeighting
