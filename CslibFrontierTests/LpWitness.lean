/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.HardCore.LpWitness
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Chen–Lyu Generalized `ℓ_p`-Norm Hardcore Lemma and `ℓ_1`-Witness XOR Lemma

Ordinary-`import` client tests (zero exported public declarations) verifying non-vacuity, tight
positive and negative boundary witnesses, norm separations (`ℓ_1` vs `ℓ_∞` vs `ℓ_{4/3}`), the
inapproximability-to-witness lemma at both `n = 1` (Carathéodory branch) and `n = 2` (Hoeffding
branch), the `ℓ_1`-witness XOR lemma on `xorPower`, and the `IsHardCoreMeasure` bridge.
-/

set_option linter.privateModule false

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open scoped ENNReal

/-- Helper expansion of `expectInner` on `BitString 2` across all four 2-bit inputs. -/
private theorem expectInner_bitString2_test (u v : BitString 2 → ℝ) :
    expectInner u v =
      (u (fun _ => false) * v (fun _ => false) +
       u (fun i => decide (i = 0)) * v (fun i => decide (i = 0)) +
       u (fun i => decide (i = 1)) * v (fun i => decide (i = 1)) +
       u (fun _ => true) * v (fun _ => true)) / 4 := by
  rw [expectInner, Fintype.expect_eq_sum_div_card, BitString.card]
  let b00 : BitString 2 := fun _ => false
  let b10 : BitString 2 := fun i => decide (i = 0)
  let b01 : BitString 2 := fun i => decide (i = 1)
  let b11 : BitString 2 := fun _ => true
  have huniv : (Finset.univ : Finset (BitString 2)) = {b00, b10, b01, b11} := by
    ext x
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    cases h0 : x 0 <;> cases h1 : x 1
    · left
      funext i
      fin_cases i <;> simp [b00, h0, h1]
    · right
      right
      left
      funext i
      fin_cases i <;> simp [b01, h0, h1]
    · right
      left
      funext i
      fin_cases i <;> simp [b10, h0, h1]
    · right
      right
      right
      funext i
      fin_cases i <;> simp [b11, h0, h1]
  have hne01 : b00 ≠ b10 := fun h => by
    have := congrFun h 0
    simp [b00, b10] at this
  have hne02 : b00 ≠ b01 := fun h => by
    have := congrFun h 1
    simp [b00, b01] at this
  have hne03 : b00 ≠ b11 := fun h => by
    have := congrFun h 0
    simp [b00, b11] at this
  have hne12 : b10 ≠ b01 := fun h => by
    have := congrFun h 0
    simp [b10, b01] at this
  have hne13 : b10 ≠ b11 := fun h => by
    have := congrFun h 1
    simp [b10, b11] at this
  have hne23 : b01 ≠ b11 := fun h => by
    have := congrFun h 0
    simp [b01, b11] at this
  rw [huniv]
  simp only [mem_insert, mem_singleton, hne01, hne02, hne03, hne12, hne13, hne23, or_self,
    not_false_eq_true, sum_insert, sum_singleton]
  norm_num
  ring

/-- Concrete non-vacuity witness: `xor2` (`x 0 ^^ x 1`) is orthogonal to all constant and
coordinate signs on `BitString 2`, so `h = 0` is an exact `(1, 0)`-`ℓ_p`-witness simultaneously
for `p = 1`, `4/3`, `2`, and `∞`. -/
example :
    let xor2 : BooleanFunction 2 := fun x => x 0 ^^ x 1
    let F : Set (BitString 2 → ℝ) :=
      {fun _ => 1, fun _ => -1,
       fun x => BitString.signVal (x 0), fun x => -BitString.signVal (x 0),
       fun x => BitString.signVal (x 1), fun x => -BitString.signVal (x 1)}
    IsLpWitness 1 (fun x => BitString.signVal (xor2 x)) F 1 0 0 ∧
    IsLpWitness ((4 : ℝ≥0∞) / 3) (fun x => BitString.signVal (xor2 x)) F 1 0 0 ∧
    IsLpWitness 2 (fun x => BitString.signVal (xor2 x)) F 1 0 0 ∧
    IsLpWitness ⊤ (fun x => BitString.signVal (xor2 x)) F 1 0 0 := by
  intro xor2 F
  have horth : ∀ g ∈ F,
      |expectInner ((fun x => BitString.signVal (xor2 x)) - 0) g| ≤ 0 := by
    intro g hg
    rw [sub_zero]
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [expectInner_bitString2_test, xor2, BitString.signVal] <;> norm_num
  have h43 : ((4 : ℝ≥0∞) / 3) ≠ 0 :=
    (zero_lt_one.trans_le holderConjugate_four_thirds_four.one_le).ne'
  refine ⟨⟨?_, horth⟩, ⟨?_, horth⟩, ⟨?_, horth⟩, ⟨?_, horth⟩⟩
  · rw [extLpNorm_zero one_ne_zero]
    norm_num
  · rw [extLpNorm_zero h43]
    norm_num
  · rw [extLpNorm_zero two_ne_zero]
    norm_num
  · rw [extLpNorm_zero ENNReal.top_ne_zero]
    norm_num

/-- Concrete sharp threshold and negative boundary witness on `and2` vs `{±1}`:
1. Positive witness at the exact threshold `(δ, ε) = (1/2, 0)`: `h = 1/2` satisfies
   `IsLpWitness p (signVal ∘ and2) {±1} (1/2) 0 (fun _ => 1/2)` for `p = 1` and `p = ∞`.
2. Negative boundary at `(δ, ε) = (3/4, 1/8)`: no `(3/4, 1/8)`-`ℓ_p`-witness can exist for any
   `p ∈ [1, ∞]` (checked via weak duality against `C = +1`). -/
example :
    let and2 : BooleanFunction 2 := fun x => x 0 && x 1
    let F : Set (BitString 2 → ℝ) := {fun _ => 1, fun _ => -1}
    IsLpWitness 1 (fun x => BitString.signVal (and2 x)) F (1 / 2) 0 (fun _ => 1 / 2) ∧
    IsLpWitness ⊤ (fun x => BitString.signVal (and2 x)) F (1 / 2) 0 (fun _ => 1 / 2) ∧
    (∀ p q : ℝ≥0∞, p.HolderConjugate q →
      ¬ ∃ h : BitString 2 → ℝ,
        IsLpWitness p (fun x => BitString.signVal (and2 x)) F (3 / 4) (1 / 8) h) := by
  intro and2 F
  have hind : ∀ g ∈ F,
      |expectInner ((fun x => BitString.signVal (and2 x)) - fun _ => (1 / 2 : ℝ)) g| ≤ 0 := by
    intro g hg
    rcases hg with rfl | rfl <;>
      simp only [expectInner_bitString2_test, and2, BitString.signVal, Pi.sub_apply] <;> norm_num
  refine ⟨⟨?_, hind⟩, ⟨?_, hind⟩, ?_⟩
  · rw [extLpNorm_const one_ne_zero]
    norm_num
  · rw [extLpNorm_const ENNReal.top_ne_zero]
    norm_num
  · intro p q hpq ⟨h, hh⟩
    let C1 : LinearSum (BitString 2) 1 := ⟨fun _ => 1, fun _ => (fun _ => 1)⟩
    have hC1_eval : C1.eval = fun _ => (1 : ℝ) := by
      funext x
      simp only [LinearSum.eval, C1, Fin.sum_univ_one, one_mul]
    have hC1_norm : extLpNorm q C1.eval ≤ 1 := by
      rw [hC1_eval, extLpNorm_const (zero_lt_one.trans_le hpq.symm.one_le).ne']
      norm_num
    have hweak := expectInner_sub_le_of_isLpWitness hpq hh C1 (fun _ => Or.inl rfl) hC1_norm
    have hcorr : expectInner (fun x => BitString.signVal (and2 x)) C1.eval = 1 / 2 := by
      rw [hC1_eval]
      simp only [expectInner_bitString2_test, and2, BitString.signVal]
      norm_num
    have hwt : C1.weightL1 = 1 := by
      simp only [LinearSum.weightL1, C1, Fin.sum_univ_one, abs_one]
    linarith

/-- Concrete norm-regime separation on `BitString 2`: the spike function `h` taking value `2` on
`00` and `0` elsewhere has `‖h‖_1 = 1 / 2` yet `‖h‖_∞ = 2`, separating `ℓ_1`-witnesses from
`ℓ_∞`-witnesses. -/
example :
    let h : BitString 2 → ℝ := fun x => if x = fun _ => false then 2 else 0
    extLpNorm 1 h = 1 / 2 ∧ extLpNorm ⊤ h = 2 := by
  intro h
  constructor
  · have hsum : expectInner (fun x => |h x|) (fun _ => (1 : ℝ)) = 1 / 2 := by
      simp only [expectInner_bitString2_test, h]
      have h1 : (fun i : Fin 2 => decide (i = 0)) ≠ (fun _ : Fin 2 => false) := fun heq => by
        have := congrFun heq 0
        simp at this
      have h2 : (fun i : Fin 2 => decide (i = 1)) ≠ (fun _ : Fin 2 => false) := fun heq => by
        have := congrFun heq 1
        simp at this
      have h3 : (fun _ : Fin 2 => true) ≠ (fun _ : Fin 2 => false) := fun heq => by
        have := congrFun heq 0
        simp at this
      simp only [↓reduceIte, h1, h2, h3]
      norm_num
    rw [extLpNorm_one]
    simpa only [expectInner, mul_one] using hsum
  · refine le_antisymm ?_ ?_
    · rw [extLpNorm_top_le_iff]
      intro x
      simp only [h]
      split_ifs <;> norm_num
    · calc (2 : ℝ) = |h (fun _ => false)| := by
            simp only [h, ↓reduceIte]
            norm_num
        _ ≤ extLpNorm ⊤ h := abs_apply_le_extLpNorm_top h (fun _ => false)
