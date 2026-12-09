/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.BeaverSquaring
public import Mathlib.Data.ZMod.Basic

/-!
# Tests for Beaver squaring triples, SPDZ lifting, and odd-prime random bits

Concrete checks for `CslibFrontier.Crypto.Protocols.MPC.BeaverSquaring`:
1. Concrete 1-opening Beaver squaring identity over `ZMod 7` (`m = 3`).
2. SPDZ `AuthSquare` lifting (`authSquareOnline`, `Valid.authSquareOnline`,
   `secret_authSquareOnline_eq_sq`) and zero-residual `authSquareSacrificePair` over `ZMod 11`.
3. Odd-prime random-bit fiber check (`canonicalSqrt`, `randBitOfSquare`) over `ZMod 7` and valid
   `randBitAuthShare` witness over `ZMod 11`.
4. Negative boundary witnesses at `q = 2` (characteristic `2` makes `2⁻¹ = 0`, collapsing
   `randBitOfSquare 2 c r = 0` everywhere) and `r = 0` over `ZMod 7` (`randBitOfSquare 7 0 0 = 4`,
   outside `{0, 1}`).
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.MPCBeaverSquaring

open Cslib Cslib.Crypto.Protocols.MPC.SPDZ Cslib.Crypto.Protocols.MPC.BeaverSquaring

/-! ### 1. Concrete 1-opening Beaver squaring over `ZMod 7` -/

/-- Sample 3-party squaring pair shares over `ZMod 7`. -/
def sampleSqPair7 : Fin 3 → SquareShare (ZMod 7) :=
  ![⟨2, 1⟩, ⟨1, 3⟩, ⟨3, 4⟩]

/-- Sample 3-party input shares over `ZMod 7`. -/
def sampleInput7 : Fin 3 → ZMod 7 :=
  ![4, 5, 2]

theorem beaverSquare_concrete_zmod7 :
    let d := ∑ j : Fin 3, localMaskedSquareOpening (sampleInput7 j) (sampleSqPair7 j)
    (∑ i : Fin 3, beaverSquareShare i d (sampleSqPair7 i)) =
      (∑ i : Fin 3, sampleInput7 i) * (∑ i : Fin 3, sampleInput7 i) := by
  decide

/-! ### 2. SPDZ `AuthSquare` online squaring and sacrifice witness -/

/-- Sample SPDZ MAC key over `ZMod 11`. -/
def authAlpha11 : ZMod 11 := 5

/-- Valid SPDZ authenticated input share over `ZMod 11` among 3 parties. -/
def spdzX11 : AuthShare 11 3 :=
  { delta := 1
    valShares := ![2, 4, 3]
    macShares := ![10, 20, 20] }

/-- Valid SPDZ authenticated squaring pair `(⟨r⟩, ⟨s⟩)` over `ZMod 11` among 3 parties. -/
def spdzSq11 : AuthSquare 11 3 :=
  { r := { delta := 2, valShares := ![1, 2, 1], macShares := ![10, 10, 10] }
    s := { delta := 0, valShares := ![3, 1, 1], macShares := ![5, 10, 10] } }

theorem spdzX11_valid : spdzX11.Valid authAlpha11 := by
  decide

theorem spdzSq11_valid_and_isSquare :
    spdzSq11.Valid authAlpha11 ∧ spdzSq11.IsSquare :=
  ⟨⟨by decide, by decide⟩, by dsimp only [AuthSquare.IsSquare]; decide⟩

theorem spdz_authSquareOnline_zmod11 :
    let d := spdzX11.secret - spdzSq11.r.secret
    (authSquareOnline spdzSq11 d).Valid authAlpha11 ∧
      (authSquareOnline spdzSq11 d).secret = spdzX11.secret * spdzX11.secret := by
  have hv := spdzSq11_valid_and_isSquare
  exact ⟨Valid.authSquareOnline _ hv.left,
    secret_authSquareOnline_eq_sq spdzX11 spdzSq11 _ rfl hv.right⟩

theorem spdz_authSquareSacrificePair_residual_zero :
    let t : ZMod 11 := 4
    let rho := t * spdzSq11.r.secret - spdzSq11.r.secret
    (authSquareSacrificePair spdzSq11 spdzSq11 t rho).Valid authAlpha11 ∧
      (authSquareSacrificePair spdzSq11 spdzSq11 t rho).secret = 0 :=
  ⟨Valid.authSquareSacrificePair _ _
      spdzSq11_valid_and_isSquare.left spdzSq11_valid_and_isSquare.left,
    by decide⟩

/-! ### 3. Odd-prime random-bit generation witnesses -/

theorem canonicalSqrt_zmod7_two :
    canonicalSqrt 7 (2 : ZMod 7) = 3 ∧ canonicalSqrt 7 (2 : ZMod 7) ^ 2 = 2 := by
  decide

theorem randBitOfSquare_zmod7_fiber_two :
    let c := canonicalSqrt 7 (2 : ZMod 7)
    (3 : ZMod 7) * 3 = 2 ∧ (4 : ZMod 7) * 4 = 2 ∧
      randBitOfSquare 7 c 3 = 1 ∧ randBitOfSquare 7 c 4 = 0 := by
  have hc : canonicalSqrt 7 (2 : ZMod 7) = 3 := canonicalSqrt_zmod7_two.left
  have h3ne : (3 : ZMod 7) ≠ 0 := by decide
  have h2ne : (2 : ZMod 7) ≠ 0 := by decide
  have h35 : (3 : ZMod 7) * 5 = 1 := by decide
  have h24 : (2 : ZMod 7) * 4 = 1 := by decide
  have h1bit : (5 * 3 + 1 : ZMod 7) * 4 = 1 := by decide
  have h0bit : (5 * 4 + 1 : ZMod 7) * 4 = 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h3inv : (3 : ZMod 7)⁻¹ = 5 := by
    rw [← mul_one (3 : ZMod 7)⁻¹, ← h35, ← mul_assoc, inv_mul_cancel₀ h3ne, one_mul]
  have h2inv : (2 : ZMod 7)⁻¹ = 4 := by
    rw [← mul_one (2 : ZMod 7)⁻¹, ← h24, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp only [randBitOfSquare, hc, h3inv, h2inv]
    exact h1bit
  · simp only [randBitOfSquare, hc, h3inv, h2inv]
    exact h0bit

theorem randBitAuthShare_zmod11_valid :
    let c := canonicalSqrt 11 (spdzSq11.r.secret * spdzSq11.r.secret)
    (randBitAuthShare c spdzSq11.r).Valid authAlpha11 ∧
      ((randBitAuthShare c spdzSq11.r).secret = 0 ∨
        (randBitAuthShare c spdzSq11.r).secret = 1) := by
  have hr : spdzSq11.r.secret ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hsq : canonicalSqrt 11 (spdzSq11.r.secret * spdzSq11.r.secret) *
      canonicalSqrt 11 (spdzSq11.r.secret * spdzSq11.r.secret) =
      spdzSq11.r.secret * spdzSq11.r.secret :=
    canonicalSqrt_sq ⟨spdzSq11.r.secret, rfl⟩
  refine ⟨Valid.randBitAuthShare _ spdzSq11_valid_and_isSquare.left.left, ?_⟩
  rw [secret_randBitAuthShare_eq]
  exact randBitOfSquare_mem_zero_one (q := 11) (by decide) hr hsq

/-! ### 4. Negative boundary witnesses (`q = 2` and `r = 0`) -/

theorem neg_randBitOfSquare_char2_collapses :
    ∀ c r : ZMod 2, randBitOfSquare 2 c r = 0 := by
  intro c r
  have h2zero : (2 : ZMod 2) = 0 := by decide
  simp only [randBitOfSquare, h2zero, inv_zero, mul_zero]

theorem neg_randBitOfSquare_zero_root_invalid :
    canonicalSqrt 7 (0 : ZMod 7) = 0 ∧
      randBitOfSquare 7 (canonicalSqrt 7 0) 0 = (4 : ZMod 7) ∧
      randBitOfSquare 7 (canonicalSqrt 7 0) 0 ≠ 0 ∧
      randBitOfSquare 7 (canonicalSqrt 7 0) 0 ≠ 1 := by
  have hc0 : canonicalSqrt 7 (0 : ZMod 7) = 0 := by decide
  have h2ne : (2 : ZMod 7) ≠ 0 := by decide
  have h24 : (2 : ZMod 7) * 4 = 1 := by decide
  have h4ne0 : (4 : ZMod 7) ≠ 0 := by decide
  have h4ne1 : (4 : ZMod 7) ≠ 1 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h2inv : (2 : ZMod 7)⁻¹ = 4 := by
    rw [← mul_one (2 : ZMod 7)⁻¹, ← h24, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
  have hval : randBitOfSquare 7 (canonicalSqrt 7 0) 0 = (4 : ZMod 7) := by
    simp only [randBitOfSquare, hc0, inv_zero, mul_zero, zero_add, one_mul, h2inv]
  refine ⟨hc0, hval, ?_, ?_⟩
  · rw [hval]
    exact h4ne0
  · rw [hval]
    exact h4ne1

end CslibFrontierTests.Crypto.MPCBeaverSquaring
