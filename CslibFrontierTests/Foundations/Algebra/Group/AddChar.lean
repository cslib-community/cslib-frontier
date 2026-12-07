/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Algebra.Group.AddChar
import Mathlib.Data.ZMod.Basic

/-!
# Finite sums under additive characters: checked instances

Checks `AddChar.map_sum_eq_prod` on `n ↦ 2 ^ n` (`AddChar ℕ ℕ`), the sign character
`x ↦ (-1 : ℤ) ^ x.val` (`AddChar (ZMod 2) ℤ`), and the trivial character on `ZMod 3`.
-/

namespace CslibFrontierTests.Foundations.Algebra.Group.AddChar

-- Nonempty sum: `2 ^ (1 + 2 + 3) = 2 ^ 1 * 2 ^ 2 * 2 ^ 3 = 64`.
example :
    let ψ : AddChar ℕ ℕ := ⟨fun n => 2 ^ n, rfl, Nat.pow_add 2⟩
    ψ (∑ i ∈ ({0, 1, 2} : Finset ℕ), (i + 1)) =
        ∏ i ∈ ({0, 1, 2} : Finset ℕ), ψ (i + 1) ∧
      ψ (∑ i ∈ ({0, 1, 2} : Finset ℕ), (i + 1)) = 64 := by
  intro ψ; exact ⟨AddChar.map_sum_eq_prod ψ _ _, by decide⟩

-- Empty sum maps to `1`.
example :
    let ψ : AddChar ℕ ℕ := ⟨fun n => 2 ^ n, rfl, Nat.pow_add 2⟩
    ψ (∑ i ∈ (∅ : Finset ℕ), i) = ∏ i ∈ (∅ : Finset ℕ), ψ i ∧
      ψ (∑ i ∈ (∅ : Finset ℕ), i) = 1 := by
  intro ψ; exact ⟨AddChar.map_sum_eq_prod ψ ∅ id, by decide⟩

-- Parity character over `ZMod 2`: `ψ (0 + 1) = 1 * (-1) = -1`.
example :
    let ψ : AddChar (ZMod 2) ℤ := ⟨fun x => (-1) ^ x.val, by decide, by decide⟩
    ψ (∑ x : ZMod 2, x) = ∏ x : ZMod 2, ψ x ∧ ψ (∑ x : ZMod 2, x) = -1 := by
  intro ψ; exact ⟨AddChar.map_sum_eq_prod ψ Finset.univ id, by decide⟩

-- Parity character on a 3-element sum of `1 : ZMod 2`: `(-1)^3 = -1`.
example :
    let ψ : AddChar (ZMod 2) ℤ := ⟨fun x => (-1) ^ x.val, by decide, by decide⟩
    ψ (∑ _i : Fin 3, (1 : ZMod 2)) = ∏ _i : Fin 3, ψ (1 : ZMod 2) ∧
      ψ (∑ _i : Fin 3, (1 : ZMod 2)) = -1 := by
  intro ψ; exact ⟨AddChar.map_sum_eq_prod ψ Finset.univ (fun _ => 1), by decide⟩

-- Trivial character over `ZMod 3` maps every finite sum to `1`.
example :
    (0 : AddChar (ZMod 3) ℤ) (∑ x : ZMod 3, x) = ∏ x : ZMod 3, (0 : AddChar (ZMod 3) ℤ) x ∧
      (0 : AddChar (ZMod 3) ℤ) (∑ x : ZMod 3, x) = 1 :=
  ⟨AddChar.map_sum_eq_prod (0 : AddChar (ZMod 3) ℤ) Finset.univ id, by decide⟩

end CslibFrontierTests.Foundations.Algebra.Group.AddChar
