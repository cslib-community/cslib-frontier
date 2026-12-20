/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/
module
-- upstream: local-only (regression tests)

import CslibFrontier.Computability.LocallyDecodable.LinearTwoQuery
import CslibFrontier.Computability.LocallyDecodable.Relaxed
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! # Ordinary-import clients for `LocallyDecodable` bridge and linear 2-query bound

Exercises:
* a 2-slot Boolean `NonadaptiveRule` with one occupied query slot (`{0}`) and one skipped slot
  (`none`) through `toNonadaptivePlan`, verifying both `querySet` and `eval` agreement;
* the 2-bit Hadamard linear code (`k = 2`, `n = 4`, `δ = 1 / 2`), showing `IsLinearWeakLDC` is
  non-vacuous and that `linear_two_wldc_lower_bound` attains equality `2 ^ (2 * (1 / 2) * 2) = 4`.
-/

-- This regression module intentionally exports no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.LocallyDecodableBridge

open Cslib.Code

private def oneOfTwoRule : NonadaptiveRule 2 Bool Bool 2 where
  querySet := {0}
  card_le := by decide
  table := fun z => z ⟨0, by decide⟩

private theorem oneOfTwo_querySet :
    oneOfTwoRule.toNonadaptivePlan.querySet = {0} :=
  NonadaptiveRule.querySet_toNonadaptivePlan oneOfTwoRule

private theorem oneOfTwo_eval (y : Fin 2 → Bool) :
    oneOfTwoRule.toNonadaptivePlan.eval y = y 0 :=
  NonadaptiveRule.eval_toNonadaptivePlan oneOfTwoRule y

private theorem oneOfTwo_eval_false_true :
    oneOfTwoRule.toNonadaptivePlan.eval ![false, true] = false := by
  rw [oneOfTwo_eval]
  rfl

private theorem oneOfTwo_eval_true_false :
    oneOfTwoRule.toNonadaptivePlan.eval ![true, false] = true := by
  rw [oneOfTwo_eval]
  rfl

/-- 2-bit Hadamard linear map `(b 0, b 1) ↦ (0, b 0, b 1, b 0 + b 1)` over `ZMod 2`. -/
private def hadamard2 : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun b := ![0, b 0, b 1, b 0 + b 1]
  map_add' b c := by
    funext v
    fin_cases v <;> simp [add_assoc, add_left_comm]
  map_smul' r b := by
    funext v
    fin_cases v <;> simp [mul_add]

/-- The 2-bit Hadamard code is a linear `(2, 1 / 2)`-weak LDC (`|H 0| = |H 1| = 2`), attaining
equality in `linear_two_wldc_lower_bound` (`2 ^ (2 * (1 / 2) * 2) = 4`). -/
private theorem isLinearWeakLDC_hadamard2 : IsLinearWeakLDC hadamard2 2 (1 / 2) := by
  rw [isLinearWeakLDC_iff]
  refine ⟨![{{0, 1}, {2, 3}}, {{0, 2}, {1, 3}}], ?_, ?_, ?_, ?_⟩
  · intro i e he
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Finset.mem_insert, Finset.mem_singleton] at he <;>
      rcases he with rfl | rfl <;> decide
  · intro i
    fin_cases i <;> intro e₁ h₁ e₂ h₂ hne <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂ <;>
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      first | exact absurd rfl hne | decide
  · have h0 : ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))).card = 2 := by decide
    have h1 : ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))).card = 2 := by decide
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
    norm_num
  · have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
    intro i e he b
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Finset.mem_insert, Finset.mem_singleton] at he <;>
      rcases he with rfl | rfl
    · rw [Finset.sum_pair (by decide)]; simp [hadamard2]
    · rw [Finset.sum_pair (by decide)]
      simp only [hadamard2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val]
      rw [add_left_comm, h2, add_zero]
      rfl
    · rw [Finset.sum_pair (by decide)]; simp [hadamard2]
    · rw [Finset.sum_pair (by decide)]
      simp only [hadamard2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val]
      rw [← add_assoc, h2, zero_add]
      rfl

private example : (2 : ℝ) ^ (2 * (1 / 2 : ℝ) * (2 : ℕ)) ≤ (4 : ℕ) ∧
    (2 : ℝ) ^ (2 * (1 / 2 : ℝ) * (2 : ℕ)) = (4 : ℕ) :=
  ⟨linear_two_wldc_lower_bound hadamard2 (by decide) isLinearWeakLDC_hadamard2, by norm_num⟩

private example :
    oneOfTwoRule.toNonadaptivePlan.queries 0 = some 0 ∧
    oneOfTwoRule.toNonadaptivePlan.queries 1 = none ∧
    oneOfTwoRule.toNonadaptivePlan.decide ![some true, none] = true ∧
    (⟨∅, Nat.zero_le 0, fun _ => false⟩ : NonadaptiveRule 1 Bool Bool 0) ∈
      (Finset.univ : Finset (NonadaptiveRule 1 Bool Bool 0)) := by
  refine ⟨?_, ?_, ?_, Finset.mem_univ _⟩
  · rw [NonadaptiveRule.toNonadaptivePlan_queries]
    simp only [oneOfTwoRule, Finset.card_singleton, Nat.zero_lt_one, ↓reduceDIte,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Option.some.injEq]
    exact Finset.mem_singleton.mp (Subtype.coe_prop _)
  · rw [NonadaptiveRule.toNonadaptivePlan_queries]
    simp [oneOfTwoRule]
  · rw [NonadaptiveRule.toNonadaptivePlan_decide]
    have hcard : oneOfTwoRule.querySet.card = 1 := rfl
    have hidx : ∀ j : oneOfTwoRule.querySet, (oneOfTwoRule.querySet.equivFin j).val = 0 :=
      fun j => Nat.lt_one_iff.mp (hcard ▸ (oneOfTwoRule.querySet.equivFin j).isLt)
    simp_rw [hidx]
    rfl

end CslibFrontierTests.LocallyDecodableBridge
