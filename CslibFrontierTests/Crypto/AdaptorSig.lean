/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.AdaptorSig
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Schnorr adaptor signatures

Exercises `Cslib.Crypto.Protocols.AdaptorSig` over `ZMod 7`, `ZMod 11`, `ZMod 11 × ZMod 11`,
and composite `ZMod 6`: pre-sign / pre-verify / adapt / verify / extract round-trips, reverse
adaptation, cross-module atomic-swap transfer, fixed-challenge SHVZK and adapted-vs-fresh `PMF`
equality, and negative boundaries (wrong witness, tampered `sHat`, mismatched nonce, `g = 0`
degeneracy, and `ZMod 6` non-unique extraction).
-/

public section

namespace CslibFrontierTests.Crypto.AdaptorSig

open Cslib.Crypto.Protocols.AdaptorSig
open Cslib.Probability
open scoped ENNReal

/-- Proof that `11` is prime. -/
theorem prime11 : Nat.Prime 11 := by norm_num

/-- Concrete hash function over `ZMod 7`. -/
@[expose] def H7 (pk R : ZMod 7) (m : ℕ) : ZMod 7 :=
  pk + 2 * R + (m : ZMod 7) + 1

/-- Concrete hash function over `ZMod 11`. -/
@[expose] def H11 (pk R : ZMod 11) (m : ℕ) : ZMod 11 :=
  3 * pk + R + 2 * (m : ZMod 11) + 5

/-- Concrete hash function over `ZMod 11 × ZMod 11`. -/
@[expose] def H11Pair : (ZMod 11 × ZMod 11) → (ZMod 11 × ZMod 11) → ℕ → ZMod 11
  | (pk₁, _), (_, R₂), m => pk₁ + 2 * R₂ + (m : ZMod 11) + 1

/-- Concrete hash function over composite `ZMod 6`. -/
@[expose] def H6 (pk R : ZMod 6) (m : ℕ) : ZMod 6 :=
  pk + R + (m : ZMod 6) + 1

/-- Test generator over `ZMod 7`. -/
@[expose] def g7 : ZMod 7 := 2

/-- Test witness over `ZMod 7`. -/
@[expose] def t7 : ZMod 7 := 5

/-- Test pre-signature over `ZMod 7`. -/
@[expose] def ps7 : PreSig (ZMod 7) 7 :=
  preSign g7 H7 3 2 (t7 • g7) 4

/-- Test adapted signature over `ZMod 7`. -/
@[expose] def sig7 : SchnorrSig (ZMod 7) 7 :=
  adapt g7 ps7 t7

/-- Cross-chain atomic-swap pre-signature on `ZMod 11`. -/
@[expose] def psSwapA : PreSig (ZMod 11) 11 :=
  preSign (2 : ZMod 11) H11 4 1 ((5 : ZMod 11) • 2) 7

/-- Cross-chain atomic-swap generator on `ZMod 11 × ZMod 11`. -/
@[expose] def g11B : ZMod 11 × ZMod 11 := (3, 7)

/-- Cross-chain atomic-swap pre-signature on `ZMod 11 × ZMod 11`. -/
@[expose] def psSwapB : PreSig (ZMod 11 × ZMod 11) 11 :=
  preSign g11B H11Pair 6 9 ((5 : ZMod 11) • g11B) 2

/-- Cross-chain atomic-swap settled signature on `ZMod 11 × ZMod 11`. -/
@[expose] def sigSwapB : SchnorrSig (ZMod 11 × ZMod 11) 11 :=
  adapt g11B psSwapB 5

/-! ### Round-trip, reverse adaptation, and negative witnesses over `ZMod 7` -/

/-- Executable `decide` tests over `ZMod 7`: pre-sign → pre-verify → adapt → verify → extract,
reverse adaptation `adaptEquiv`, and negative boundaries (wrong witness, tampered `sHat`,
mismatched nonce). -/
example :
    preVerifyBool g7 H7 ((3 : ZMod 7) • g7) 2 (t7 • g7) ps7 = true ∧
      verifyBool g7 H7 ((3 : ZMod 7) • g7) 2 sig7 = true ∧
      extract ps7 sig7 = t7 ∧
      (adaptEquiv g7 t7).symm sig7 = ps7 ∧
      preVerifyBool g7 H7 ((3 : ZMod 7) • g7) 2 (t7 • g7) ((adaptEquiv g7 t7).symm sig7) =
        true ∧
      verifyBool g7 H7 ((3 : ZMod 7) • g7) 2 (adapt g7 ps7 6) = false ∧
      preVerifyBool g7 H7 ((3 : ZMod 7) • g7) 2 (t7 • g7) ⟨ps7.R, ps7.sHat + 1⟩ = false ∧
      verifyBool g7 H7 ((3 : ZMod 7) • g7) 2 (schnorrSign g7 H7 3 2 1) = true ∧
      extract ps7 (schnorrSign g7 H7 3 2 1) ≠ t7 := by
  decide

/-! ### Cross-chain atomic swap (`ZMod 11` ↔ `ZMod 11 × ZMod 11`) -/

/-- Executable `decide` round-trip for cross-module atomic swap across distinct groups,
generators, keys, hashes, and messages. -/
example :
    preVerifyBool (2 : ZMod 11) H11 ((4 : ZMod 11) • 2) 1 ((5 : ZMod 11) • 2) psSwapA = true ∧
      preVerifyBool g11B H11Pair ((6 : ZMod 11) • g11B) 9 ((5 : ZMod 11) • g11B) psSwapB = true ∧
      verifyBool g11B H11Pair ((6 : ZMod 11) • g11B) 9 sigSwapB = true ∧
      extract psSwapB sigSwapB = 5 ∧
      verifyBool (2 : ZMod 11) H11 ((4 : ZMod 11) • 2) 1
        (adapt (2 : ZMod 11) psSwapA (extract psSwapB sigSwapB)) = true := by
  decide

/-- Cross-chain atomic swap theorem instantiated via `atomicSwap_extract_and_adapt`. -/
theorem atomicSwap_zmod11_cross_module :
    extract psSwapB sigSwapB = 5 ∧
      verify (2 : ZMod 11) H11 ((4 : ZMod 11) • 2) 1
        (adapt (2 : ZMod 11) psSwapA (extract psSwapB sigSwapB)) := by
  have hgB : g11B ≠ (0, 0) := by decide
  have hpsA : preVerify (2 : ZMod 11) H11 ((4 : ZMod 11) • 2) 1 ((5 : ZMod 11) • 2) psSwapA := by
    rw [← preVerifyBool_eq_true_iff]
    decide
  have hpsB :
      preVerify g11B H11Pair ((6 : ZMod 11) • g11B) 9 ((5 : ZMod 11) • g11B) psSwapB := by
    rw [← preVerifyBool_eq_true_iff]
    decide
  have hsigB : verify g11B H11Pair ((6 : ZMod 11) • g11B) 9 sigSwapB := by
    rw [← verifyBool_eq_true_iff]
    decide
  have hRB : sigSwapB.R = psSwapB.R + (5 : ZMod 11) • g11B := by decide
  have hf : Fact (Nat.Prime 11) := ⟨prime11⟩
  exact atomicSwap_extract_and_adapt hgB hpsA hpsB hsigB hRB

/-! ### `PMF` SHVZK and adapted-signature unlinkability -/

/-- Instantiation of fixed-challenge SHVZK over `ZMod 7` and adapted-vs-fresh `PMF`
unlinkability over `ZMod 11`. -/
theorem adaptor_pmf_shvzk_and_unlinkability :
    preSignAtProb g7 (3 : ZMod 7) 4 = preSimAtProb g7 ((3 : ZMod 7) • g7) (4 : ZMod 7) ∧
      preSignAdaptProb (2 : ZMod 11) H11 4 1 5 = schnorrSignProb (2 : ZMod 11) H11 4 1 :=
  ⟨preSignAtProb_eq_preSimAtProb g7 (3 : ZMod 7) 4,
    preSignAdaptProb_eq_schnorrSignProb (2 : ZMod 11) H11 4 1 5⟩

/-! ### Negative boundaries: `g = 0` degeneracy and composite `ZMod 6` zero divisors -/

/-- Degenerate `g = 0` pre-signature fixture over `ZMod 7`. -/
@[expose] def ps0 : PreSig (ZMod 7) 7 :=
  preSign (0 : ZMod 7) H7 3 2 ((5 : ZMod 7) • 0) 4

/-- Degenerate `g = 0` adapted signature with wrong witness `2` over `ZMod 7`. -/
@[expose] def sig0 : SchnorrSig (ZMod 7) 7 :=
  adapt (0 : ZMod 7) ps0 2

/-- Degenerate `g = 0` boundary over `ZMod 7`: any `t` adapts cleanly while witness scalar
extraction fails uniqueness (`2 ≠ 5` both verify with identical adapted nonce). -/
example :
    preVerifyBool (0 : ZMod 7) H7 ((3 : ZMod 7) • 0) 2 ((5 : ZMod 7) • 0) ps0 = true ∧
      verifyBool (0 : ZMod 7) H7 ((3 : ZMod 7) • 0) 2 sig0 = true ∧
      sig0.R = ps0.R + (5 : ZMod 7) • (0 : ZMod 7) ∧
      extract ps0 sig0 ≠ 5 := by
  decide

/-- Composite `ZMod 6` pre-signature fixture with `g = 2 ≠ 0`. -/
@[expose] def ps6 : PreSig (ZMod 6) 6 :=
  preSign (2 : ZMod 6) H6 1 0 ((5 : ZMod 6) • 2) 1

/-- Composite `ZMod 6` adapted signature with wrong witness `2 ≠ 5`. -/
@[expose] def sig6 : SchnorrSig (ZMod 6) 6 :=
  adapt (2 : ZMod 6) ps6 2

/-- Composite `ZMod 6` boundary (`g = 2 ≠ 0`): zero divisor `3 * 2 = 0` lets `t' = 2 ≠ 5` verify
for `T = 5 • 2` with matching adapted nonce, refuting unique witness extraction when `q` is not
prime. -/
example :
    (2 : ZMod 6) ≠ 0 ∧
      preVerifyBool (2 : ZMod 6) H6 ((1 : ZMod 6) • 2) 0 ((5 : ZMod 6) • 2) ps6 = true ∧
      verifyBool (2 : ZMod 6) H6 ((1 : ZMod 6) • 2) 0 sig6 = true ∧
      sig6.R = ps6.R + (5 : ZMod 6) • (2 : ZMod 6) ∧
      extract ps6 sig6 • (2 : ZMod 6) = (5 : ZMod 6) • 2 ∧
      extract ps6 sig6 ≠ 5 := by
  decide

end CslibFrontierTests.Crypto.AdaptorSig
