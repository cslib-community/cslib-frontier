/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.WesolowskiVDF
public import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Wesolowski's Verifiable Delay Function protocol

Exercises `Cslib.Crypto.Protocols.WesolowskiVDF` with executable `decide` checks, large-`T`
modular verification (`powTwoMod` + `verifyBool`), concrete Bézout root extraction and
combination, coprime proof uniqueness vs non-coprime multiplicity, order-2 (`-1`) forging across
odd challenges, and tight `1 / |P|` soundness on concrete multiplicative unit groups `(ZMod 23)ˣ`,
`(ZMod 15)ˣ`, and `(ZMod 31)ˣ`.
-/

public section

namespace CslibFrontierTests.Crypto.WesolowskiVDF

open Cslib.Crypto.Protocols.WesolowskiVDF
open scoped ENNReal

/-- Construct a unit in `(ZMod n)ˣ` from a coprime natural representative. -/
@[expose] def unitMod (n a : ℕ) (h : Nat.Coprime a n := by decide) : (ZMod n)ˣ :=
  ZMod.unitOfCoprime a h

/-! ### Concrete evaluation, `powTwoMod`, and completeness in `(ZMod 23)ˣ` and `(ZMod 15)ˣ` -/

/-- `x = 2 mod 23` lies in the order-11 subgroup of `(ZMod 23)ˣ`. -/
example : (unitMod 23 2) ^ 11 = 1 ∧ unitMod 23 2 ≠ 1 := by decide

/-- `iterSquare` matches `eval` and `verifyBool` accepts honest proofs in `(ZMod 23)ˣ`. -/
example :
    iterSquare (unitMod 23 5) 4 = eval (unitMod 23 5) 4 ∧
      iterSquare (unitMod 23 5) 5 = eval (unitMod 23 5) 5 ∧
      iterSquare (unitMod 23 5) 5 = unitMod 23 9 ∧
      verifyBool (unitMod 23 5) (unitMod 23 9) (prove (unitMod 23 5) 5 7) 5 7 = true ∧
      verifyBool (unitMod 23 5) (unitMod 23 10) (prove (unitMod 23 5) 5 7) 5 7 = false ∧
      verifyBool (unitMod 23 5) (unitMod 23 9) (unitMod 23 1) 5 7 = false := by
  decide

/-- Concrete `iterSquare`, `powTwoMod`, `prove`, and `verifyBool` in `(ZMod 15)ˣ`. -/
example :
    iterSquare (unitMod 15 2) 3 = eval (unitMod 15 2) 3 ∧
      iterSquare (unitMod 15 2) 3 = 1 ∧
      prove (unitMod 15 2) 3 3 = unitMod 15 4 ∧
      verifyBool (unitMod 15 2) 1 (unitMod 15 4) 3 3 = true ∧
      verifyBool (unitMod 15 2) (unitMod 15 2) (unitMod 15 4) 3 3 = false := by
  decide

/-- Degenerate `ℓ = 0` boundary: `quot T 0 = 0`, `rem T 0 = 2 ^ T`, and any proof verifies when
`y = eval x T`. -/
example :
    quot 4 0 = 0 ∧
      rem 4 0 = 16 ∧
      verifyBool (unitMod 23 5) (iterSquare (unitMod 23 5) 4) (prove (unitMod 23 5) 4 0) 4 0 =
        true ∧
      verifyBool (unitMod 23 5) (iterSquare (unitMod 23 5) 4) (unitMod 23 3) 4 0 = true := by
  decide

/-- Large-`T` modular doubling check (`T = 20`, `T = 30`) avoiding `2 ^ T` in `verifyBool`. -/
example :
    powTwoMod 30 11 = 1 ∧
      powTwoMod 30 13 = 12 ∧
      powTwoMod 20 13 = 9 ∧
      verifyBool (unitMod 23 2) (unitMod 23 2) 1 30 13 = true := by
  decide

/-- Exact `eval (unitMod 23 2) 30 = unitMod 23 2` using `(unitMod 23 2) ^ 11 = 1` and
`powTwoMod 30 11 = 1`, avoiding kernel evaluation of `2 ^ 30`. -/
theorem eval_zmod23_two_30 : eval (unitMod 23 2) 30 = unitMod 23 2 := by
  have hpow11 : (unitMod 23 2) ^ 11 = 1 := by decide
  have hmod : 2 ^ 30 % 11 = 1 := by
    rw [← powTwoMod_eq 30 11]
    decide
  rw [eval, ← Nat.div_add_mod (2 ^ 30) 11, pow_add, pow_mul, hpow11, one_pow, one_mul, hmod,
    pow_one]

/-- Large-`T` completeness + uniqueness tie-in: `1` is the unique valid proof for
`eval (unitMod 23 2) 30` under `ℓ = 13`. -/
theorem prove_zmod23_two_30_13 : prove (unitMod 23 2) 30 13 = 1 := by
  have hcard : Fintype.card (ZMod 23)ˣ = 22 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (by norm_num)]
  have hverBool : verifyBool (unitMod 23 2) (unitMod 23 2) 1 30 13 = true := by
    decide
  have hver : verify (unitMod 23 2) (eval (unitMod 23 2) 30) 1 30 13 := by
    rw [eval_zmod23_two_30, ← verifyBool_eq_true_iff]
    exact hverBool
  exact (eq_prove_of_verify_of_coprime hver (by rw [hcard]; decide)).symm

/-! ### Extraction, Bézout combination, and coprime uniqueness vs non-coprime failure -/

/-- Order-11 concrete Bézout forgery & combination check in `(ZMod 23)ˣ`: explicit `3`-rd and
`5`-th roots `w₁ = 16 ≡ 2 ^ 4` (`w₁⁻¹ = 13`) and `w₂ = 6 ≡ 4⁻¹` forge `verifyBool` at `T = 4`
and combine via `w₂ ^ 2 * w₁⁻¹` (`3 * 2 + 5 * (-1) = 1`) into a `15`-th root of `unitMod 23 2`. -/
example :
    unitMod 23 2 * iterSquare (unitMod 23 5) 4 ≠ iterSquare (unitMod 23 5) 4 ∧
      unitMod 23 16 * unitMod 23 13 = 1 ∧
      unitMod 23 16 ^ 3 = unitMod 23 2 ∧
      unitMod 23 6 ^ 5 = unitMod 23 2 ∧
      verifyBool (unitMod 23 5) (unitMod 23 2 * iterSquare (unitMod 23 5) 4)
        (unitMod 23 16 * prove (unitMod 23 5) 4 3) 4 3 = true ∧
      verifyBool (unitMod 23 5) (unitMod 23 2 * iterSquare (unitMod 23 5) 4)
        (unitMod 23 6 * prove (unitMod 23 5) 4 5) 4 5 = true ∧
      unitMod 23 16 ≠ unitMod 23 6 ∧
      (unitMod 23 6 ^ 2 * unitMod 23 13) ^ (3 * 5) = unitMod 23 2 := by
  decide

/-- Algebraic `combineRoots` verification matching the order-11 forgery witness in `(ZMod 23)ˣ`.
-/
theorem zmod23_combineRoots_order11 :
    combineRoots
        (unitMod 23 2 ^ Nat.gcdA 3 11 * prove (unitMod 23 5) 4 3 *
          (prove (unitMod 23 5) 4 3)⁻¹)
        (unitMod 23 2 ^ Nat.gcdA 5 11 * prove (unitMod 23 5) 4 5 *
          (prove (unitMod 23 5) 4 5)⁻¹)
        3 5 ^ (3 * 5) =
      unitMod 23 2 := by
  have h11 : (unitMod 23 2) ^ 11 = 1 := by decide
  have hv₁ := forge_of_order_dvd (x := unitMod 23 5) (T := 4) h11 (by decide : Nat.Coprime 3 11)
  have hv₂ := forge_of_order_dvd (x := unitMod 23 5) (T := 4) h11 (by decide : Nat.Coprime 5 11)
  have hcomb := extractCombinedRoot_of_two_verifies (by decide : Nat.Coprime 3 5) hv₁ hv₂
  simp only [mul_inv_cancel_right] at hcomb ⊢
  exact hcomb

/-- Non-coprime failure of proof uniqueness: in `(ZMod 23)ˣ` (`card = 22`), challenge `ℓ = 2`
divides `22`, so `(-1) * prove x 4 2` is a distinct accepting proof for the honest output. -/
example :
    (-1 : (ZMod 23)ˣ) * prove (unitMod 23 5) 4 2 ≠ prove (unitMod 23 5) 4 2 ∧
      verifyBool (unitMod 23 5) (iterSquare (unitMod 23 5) 4)
        ((-1 : (ZMod 23)ˣ) * prove (unitMod 23 5) 4 2) 4 2 = true := by
  decide

/-! ### Order-2 (`u = -1`) forgery witness across odd challenges -/

/-- Order-2 forgery witness `π := (-1) * prove x T ℓ` for `y = (-1) * eval x T`. -/
@[expose] def negOneProver (x : (ZMod 23)ˣ) (T ℓ : ℕ) : (ZMod 23)ˣ :=
  (-1 : (ZMod 23)ˣ) * prove x T ℓ

/-- Negative witness (`u = -1` in `(ZMod 23)ˣ`): `u` is nontrivial (`u ≠ 1`, `u ^ 2 = 1`) and
`negOneProver` passes `verifyBool` on forged output `(-1) * iterSquare x 4` across odd primes. -/
example :
    (-1 : (ZMod 23)ˣ) ≠ 1 ∧
      (-1 : (ZMod 23)ˣ) ^ 2 = 1 ∧
      (-1 : (ZMod 23)ˣ) * iterSquare (unitMod 23 5) 4 ≠ iterSquare (unitMod 23 5) 4 ∧
      [3, 5, 7, 11, 13].all (fun ℓ =>
        verifyBool (unitMod 23 5) ((-1 : (ZMod 23)ˣ) * iterSquare (unitMod 23 5) 4)
          (negOneProver (unitMod 23 5) 4 ℓ) 4 ℓ) = true := by
  decide

/-- Quantified order-2 forgery theorem: `negOneProver` verifies for EVERY odd `ℓ`. -/
theorem negOneProver_verifies_odd (x : (ZMod 23)ˣ) {T ℓ : ℕ} (hodd : ℓ % 2 = 1) :
    verify x ((-1 : (ZMod 23)ˣ) * eval x T) (negOneProver x T ℓ) T ℓ :=
  forge_of_sq_eq_one (by decide : (-1 : (ZMod 23)ˣ) ^ 2 = 1) hodd

/-! ### Challenge-set soundness and tightness in `(ZMod 15)ˣ` and `(ZMod 31)ˣ` -/

/-- Non-square witness in `(ZMod 15)ˣ`: `u = 2 mod 15` has no square root in `(ZMod 15)ˣ`, so no
proof can verify `y = 2 * eval x 3` at `ℓ = 2`. -/
theorem zmod15_two_not_verify (x π : (ZMod 15)ˣ) (T : ℕ) :
    ¬ verify x (unitMod 15 2 * eval x T) π T 2 := by
  refine not_verify_of_not_isPower ?_
  rintro ⟨w, hw⟩
  rw [mul_inv_cancel_right] at hw
  have hz : (w : ZMod 15) ^ 2 = (2 : ZMod 15) := by
    have hval := congrArg (fun a : (ZMod 15)ˣ => (a : ZMod 15)) hw
    simpa [unitMod, ZMod.coe_unitOfCoprime] using hval
  exact (show ∀ z : ZMod 15, z ^ 2 ≠ 2 by decide) (w : ZMod 15) hz

/-- Challenge set `P = {2, 3, 5}` used in `(ZMod 31)ˣ` (`card = 30`). -/
@[expose] def challengeSet31 : Finset ℕ :=
  {2, 3, 5}

/-- `challengeSet31` is nonempty. -/
theorem challengeSet31_nonempty : challengeSet31.Nonempty :=
  ⟨2, by simp [challengeSet31]⟩

/-- Honest prover on `challengeSet31` in `(ZMod 31)ˣ` passes `probVerify` with probability `1`. -/
theorem zmod31_honest_probVerify (x : (ZMod 31)ˣ) (T : ℕ) :
    probVerify challengeSet31 challengeSet31_nonempty x (eval x T) (prove x T) T =
      PMF.pure true :=
  probVerify_eq_pure_true_of_eval challengeSet31 challengeSet31_nonempty x (prove x T) T
    fun _ _ => rfl

private theorem no_pow_in_zmod31 {k a : ℕ} (ha : Nat.Coprime a 31)
    (hnone : ∀ z : ZMod 31, z ^ k ≠ (a : ZMod 31)) :
    ¬ ∃ w : (ZMod 31)ˣ, w ^ k = unitMod 31 a ha := by
  rintro ⟨w, hw⟩
  have hz : (w : ZMod 31) ^ k = (a : ZMod 31) := by
    have hval := congrArg (fun u : (ZMod 31)ˣ => (u : ZMod 31)) hw
    simpa [unitMod, ZMod.coe_unitOfCoprime] using hval
  exact hnone (w : ZMod 31) hz

/-- Zero-acceptance soundness in `(ZMod 31)ˣ`: `u = 3 mod 31` has no `2`, `3`, or `5`-th root in
`(ZMod 31)ˣ`, so every prover strategy fails `probVerify` with probability `1`. -/
theorem zmod31_three_probVerify_pure_false (x : (ZMod 31)ˣ) (π : ℕ → (ZMod 31)ˣ) (T : ℕ) :
    probVerify challengeSet31 challengeSet31_nonempty x (unitMod 31 3 * eval x T) π T =
      PMF.pure false := by
  refine probVerify_eq_pure_false_of_no_root challengeSet31 challengeSet31_nonempty x
    (unitMod 31 3 * eval x T) π T fun ℓ hℓ => ?_
  rw [mul_inv_cancel_right]
  have hℓ' : ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 5 := by
    simpa [challengeSet31] using hℓ
  rcases hℓ' with rfl | rfl | rfl
  · exact no_pow_in_zmod31 (by decide) (by decide)
  · exact no_pow_in_zmod31 (by decide) (by decide)
  · exact no_pow_in_zmod31 (by decide) (by decide)

/-- Cheater targeting only challenge `ℓ = 2` for `u = 9 = 3 ^ 2` in `(ZMod 31)ˣ`. -/
@[expose] def zmod31SquareCheater (x : (ZMod 31)ˣ) (T ℓ : ℕ) : (ZMod 31)ˣ :=
  if ℓ = 2 then unitMod 31 3 * prove x T 2 else 1

/-- Tight `1 / |P|` soundness witness in `(ZMod 31)ˣ`: `u = 9 = 3 ^ 2` is a square (not a cube or
fifth power), so every prover satisfies `probVerify ≤ 3⁻¹` and `zmod31SquareCheater` hits `3⁻¹`
with exact equality. -/
theorem zmod31_nine_probVerify_bound_and_tight :
    (∀ π : ℕ → (ZMod 31)ˣ,
      probVerify challengeSet31 challengeSet31_nonempty (unitMod 31 3)
        (unitMod 31 9 * eval (unitMod 31 3) 3) π 3 true ≤ (3 : ℝ≥0∞)⁻¹) ∧
    probVerify challengeSet31 challengeSet31_nonempty (unitMod 31 3)
      (unitMod 31 9 * eval (unitMod 31 3) 3) (zmod31SquareCheater (unitMod 31 3) 3) 3 true =
      (3 : ℝ≥0∞)⁻¹ := by
  have hcard31 : (challengeSet31.card : ℝ≥0∞) = 3 := by
    have hc : challengeSet31.card = 3 := by decide
    rw [hc]
    norm_num
  refine ⟨fun π => ?_, ?_⟩
  · rw [← hcard31]
    refine probVerify_true_le_inv_card_of_coprime_no_combine challengeSet31 challengeSet31_nonempty
      (unitMod 31 3) (unitMod 31 9 * eval (unitMod 31 3) 3) π 3 (by decide) ?_
    intro ℓ₁ h₁ ℓ₂ h₂ hne
    rw [mul_inv_cancel_right]
    have hno3 : ¬ ∃ w : (ZMod 31)ˣ, w ^ 3 = unitMod 31 9 :=
      no_pow_in_zmod31 (by decide) (by decide)
    have hno5 : ¬ ∃ w : (ZMod 31)ˣ, w ^ 5 = unitMod 31 9 :=
      no_pow_in_zmod31 (by decide) (by decide)
    have hℓ₁ : ℓ₁ = 2 ∨ ℓ₁ = 3 ∨ ℓ₁ = 5 := by simpa [challengeSet31] using h₁
    have hℓ₂ : ℓ₂ = 2 ∨ ℓ₂ = 3 ∨ ℓ₂ = 5 := by simpa [challengeSet31] using h₂
    rintro ⟨w, hw⟩
    rcases hℓ₁ with rfl | rfl | rfl <;> rcases hℓ₂ with rfl | rfl | rfl
    · exact hne rfl
    · exact hno3 ⟨w ^ 2, by rw [← pow_mul]; exact hw⟩
    · exact hno5 ⟨w ^ 2, by rw [← pow_mul]; exact hw⟩
    · exact hno3 ⟨w ^ 2, by rw [← pow_mul, mul_comm 2 3]; exact hw⟩
    · exact hne rfl
    · exact hno3 ⟨w ^ 5, by rw [← pow_mul, mul_comm 5 3]; exact hw⟩
    · exact hno5 ⟨w ^ 2, by rw [← pow_mul, mul_comm 2 5]; exact hw⟩
    · exact hno3 ⟨w ^ 5, by rw [← pow_mul]; exact hw⟩
    · exact hne rfl
  · rw [probVerify_true_eq, hcard31, ← iterSquare_eq_eval]
    have hfilt : (challengeSet31.filter fun ℓ =>
        verifyBool (unitMod 31 3) (unitMod 31 9 * iterSquare (unitMod 31 3) 3)
          (zmod31SquareCheater (unitMod 31 3) 3 ℓ) 3 ℓ).card = 1 := by
      decide
    rw [hfilt, Nat.cast_one, one_mul]

end CslibFrontierTests.Crypto.WesolowskiVDF
