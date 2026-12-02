/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.CatalanoFioreVC
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Fin.VecNotation

/-!
# Catalano–Fiore vector commitments: checked instances

Concrete runs with vector length `3` and exponents `e = (3, 5, 7)`, by `decide`:

1. **In `(ZMod 23)ˣ` with base `a = 8 = 2 ^ 3`**, for the vector `m = (1, 2, 4)`: every honest
   opening verifies and a wrong message is rejected; updating position `1` from `2` to `6` updates
   the commitment and the openings at positions `0` (`i ≠ j`) and `1` (`i = j`) to those of
   `(1, 6, 4)`.
2. **Equivocation and extraction**: knowing the cube root `2` of `a`, the opening
   `Λ₁ * 2 ^ (35 * (1 - 2))` opens the same commitment at position `0` to `2` instead of `1`, and
   `extractRoot` returns the cube root `2`.
3. **The message range matters**: the opening `Λ * S 0⁻¹` opens position `0` to `m 0 + 3`, a
   collision modulo `e 0 = 3` from which nothing is extracted (`gcd(3, 3) ≠ 1`).
4. **Binding when `a` has no root**: in `(ZMod 7)ˣ` the base `3` has no cube root, so no
   commitment has openings at position `0` to two distinct messages in `[0, 3)`.
-/

public section

namespace CslibFrontierTests.Crypto.CatalanoFioreVC

open Cslib.Crypto.Protocols.CatalanoFioreVC

/-- The unit `a` of `ZMod n`, for `a` coprime to `n`. -/
@[expose] def u (n a : ℕ) (h : a.Coprime n := by decide) : (ZMod n)ˣ := ZMod.unitOfCoprime a h

/-- The exponents `(3, 5, 7)`. -/
@[expose] def e₀ : Fin 3 → ℕ := ![3, 5, 7]

/-- The vector `(1, 2, 4)`. -/
@[expose] def m₀ : Fin 3 → ℤ := ![1, 2, 4]

/-! ### Openings and updates in `(ZMod 23)ˣ` -/

example :
    verifyBool (u 23 8) e₀ (commit (u 23 8) e₀ m₀) (openAt (u 23 8) e₀ m₀ 0) 0 1 = true ∧
      verifyBool (u 23 8) e₀ (commit (u 23 8) e₀ m₀) (openAt (u 23 8) e₀ m₀ 1) 1 2 = true ∧
      verifyBool (u 23 8) e₀ (commit (u 23 8) e₀ m₀) (openAt (u 23 8) e₀ m₀ 2) 2 4 = true ∧
      verifyBool (u 23 8) e₀ (commit (u 23 8) e₀ m₀) (openAt (u 23 8) e₀ m₀ 0) 0 2 = false := by
  decide +kernel

example :
    updateCommit (u 23 8) e₀ (commit (u 23 8) e₀ m₀) 1 4 = commit (u 23 8) e₀ ![1, 6, 4] ∧
      updateOpen (u 23 8) e₀ (openAt (u 23 8) e₀ m₀ 0) 0 1 4 = openAt (u 23 8) e₀ ![1, 6, 4] 0 ∧
      updateOpen (u 23 8) e₀ (openAt (u 23 8) e₀ m₀ 1) 1 1 4 = openAt (u 23 8) e₀ ![1, 6, 4] 1 := by
  decide +kernel

/-! ### Equivocation and extraction -/

-- With the trapdoor `2 = 8 ^ (1 / 3)`, the second opening opens position `0` to `2`, and Shamir's
-- trick on the two openings recovers the cube root `2` of `a = 8`.
example :
    verifyBool (u 23 8) e₀ (commit (u 23 8) e₀ m₀)
        (openAt (u 23 8) e₀ m₀ 0 * u 23 2 ^ (-35 : ℤ)) 0 2 = true ∧
      extractRoot (u 23 8) e₀ 0 1 2 (openAt (u 23 8) e₀ m₀ 0)
        (openAt (u 23 8) e₀ m₀ 0 * u 23 2 ^ (-35 : ℤ)) = u 23 2 := by
  decide +kernel

/-! ### The message range matters -/

-- Shifting the message by `e 0 = 3` is a collision that the verifier accepts.
example :
    verifyBool (u 23 8) e₀ (commit (u 23 8) e₀ m₀)
        (openAt (u 23 8) e₀ m₀ 0 * (gen (u 23 8) e₀ 0)⁻¹) 0 (1 + 3) = true ∧
      Int.gcd 3 (1 - (1 + 3)) ≠ 1 := by
  decide +kernel

/-! ### Binding when the base has no root -/

/-- In `(ZMod 7)ˣ` the base `3` has no cube root, so no commitment has two openings at position `0`
to distinct messages in `[0, 3)`. -/
theorem no_equivocation_zmod7 (C Λ₁ Λ₂ : (ZMod 7)ˣ) {m₁ m₂ : ℤ} (hne : m₁ ≠ m₂)
    (hm₁ : 0 ≤ m₁) (hm₁' : m₁ < 3) (hm₂ : 0 ≤ m₂) (hm₂' : m₂ < 3) :
    ¬ (Verify (u 7 3) e₀ C Λ₁ 0 m₁ ∧ Verify (u 7 3) e₀ C Λ₂ 0 m₂) := by
  rintro ⟨h₁, h₂⟩
  have hroot : ∀ x : (ZMod 7)ˣ, x ^ 3 ≠ u 7 3 := by decide
  have hcop : ∀ j k : Fin 3, j ≠ k → (e₀ j).Coprime (e₀ k) := by decide
  exact hroot _ (extractRoot_pow_of_prime (u 7 3) e₀ (fun j k => hcop j k) (by decide) h₁ h₂ hne
    hm₁ (hm₁'.trans_eq rfl) hm₂ (hm₂'.trans_eq rfl))

end CslibFrontierTests.Crypto.CatalanoFioreVC
