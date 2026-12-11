/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.GroupTheory.SymplecticGroupsIwasawaPSLAndBruhatBNPair
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

/-!
# Boundary Witnesses for Symplectic Groups, `PSp_{2m}`, and `GL_n` Bruhat Cells

Checked boundary witnesses for `Cslib.GroupTheory.SymplecticPSLAndBruhat`: characteristic-`2`
skew-symmetric vs. alternating separation, computable symplectic form/transvection evaluation,
proper center of `Sp_2(𝔽_3)`, sharpness of the `PSp_4(𝔽_2)` non-simplicity boundary vs.
`PSp_4(𝔽_3)`, and computable `bruhatInvCount` / `glPermUnit` evaluation.
-/

namespace Cslib.GroupTheory.SymplecticPSLAndBruhat.Tests

open scoped Matrix

/-! ### Characteristic-2 alternating boundary & symplectic evaluation -/

example :
    IsAlternatingMat (darbouxSympForm 2 (ZMod 2)) ∧
      ¬ IsAlternatingMat (Matrix.of ![![(1 : ZMod 2), 0], ![0, 0]]) ∧
      (∀ i j : Fin 2, (Matrix.of ![![(1 : ZMod 2), 0], ![0, 0]]) j i =
        -(Matrix.of ![![(1 : ZMod 2), 0], ![0, 0]]) i j) := by
  refine ⟨⟨fun i => by fin_cases i <;> decide,
      fun i j => by fin_cases i <;> fin_cases j <;> decide⟩, ?_, ?_⟩
  · intro h
    have h0 : (Matrix.of ![![(1 : ZMod 2), 0], ![0, 0]]) 0 0 = 0 := h.left 0
    revert h0; decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide

example :
    sympFormPair (m := 1) (K := ZMod 3) ![1, 0] ![0, 1] = 1 ∧
      IsSympMatrix (darbouxSympForm 2 (ZMod 2)) ∧
      (sympTransvecMat (m := 1) (K := ZMod 3) ![1, 0] 2) 0 1 = 1 := by
  refine ⟨by decide, ?_, by decide⟩
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-! ### Proper center & `PSp_4(𝔽_2)` non-simplicity sharpness -/

example :
    (1 : SympMatGroup 1 (ZMod 3)) ∈ Subgroup.center (SympMatGroup 1 (ZMod 3)) ∧
      sympTransvec (m := 1) (K := ZMod 3) ![1, 0] 1 ∉
        Subgroup.center (SympMatGroup 1 (ZMod 3)) := by
  have hval : (sympTransvec (m := 1) (K := ZMod 3) ![1, 0] 1).val.val =
      sympTransvecMat (m := 1) (K := ZMod 3) ![1, 0] 1 :=
    (darbouxSympForm_and_sympTransvec_basic 1 (ZMod 3)).right.right.right.right.left ![1, 0] 1
  have hne1 : sympTransvecMat (m := 1) (K := ZMod 3) ![1, 0] 1 ≠ 1 := by
    intro h; have h01 := congrFun (congrFun h 0) 1; revert h01; decide
  have hne_neg : sympTransvecMat (m := 1) (K := ZMod 3) ![1, 0] 1 ≠ -1 := by
    intro h; have h01 := congrFun (congrFun h 0) 1; revert h01; decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨(mem_center_sympMatGroup_iff (m := 1) (K := ZMod 3) le_rfl 1).mpr (Or.inl rfl), ?_⟩
  rw [mem_center_sympMatGroup_iff (m := 1) (K := ZMod 3) le_rfl, hval]
  rintro (h1 | h2)
  · exact hne1 h1
  · exact hne_neg h2

example :
    ¬ IsSimpleGroup (ProjSp 2 (ZMod 2)) ∧ IsSimpleGroup (ProjSp 2 (ZMod 3)) := by
  have hne30 : (2 : ZMod 3) ≠ 0 := by decide
  have hne31 : (2 : ZMod 3) ≠ 1 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨fun hS => ?_,
    (projSp_isSimpleGroup_all_fields_iff 2 (ZMod 3) le_rfl).left.mpr
      (fun _ => ⟨2, hne30, hne31⟩)⟩
  obtain ⟨a, ha0, ha1⟩ := (projSp_isSimpleGroup_all_fields_iff 2 (ZMod 2) le_rfl).left.mp hS rfl
  fin_cases a
  · exact ha0 rfl
  · exact ha1 rfl

/-! ### Computable Bruhat inversion count & permutation unit -/

example :
    bruhatInvCount (1 : Equiv.Perm (Fin 3)) = 0 ∧
      bruhatInvCount (Equiv.swap (0 : Fin 3) 2) = 3 ∧
      (glPermUnit (ZMod 2) (Equiv.swap (0 : Fin 2) 1)).val 1 0 = 1 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [(mem_glBorel_and_glMonomial_iff 2 (ZMod 2)).left (Equiv.swap (0 : Fin 2) 1)]
  decide

end Cslib.GroupTheory.SymplecticPSLAndBruhat.Tests
