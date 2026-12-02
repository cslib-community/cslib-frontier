/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.BatchVerify
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units

/-!
# Batch Verification: Concrete Executable and Boundary Tests

Executable `decide` and `PMF` tests exercising `Cslib.Crypto.Protocols.BatchVerify`:

* **`ZMod 7` additive batching (`m = 2`, `49` scalar pairs):**
  - Valid batch passes all `49` pairs; single-invalid batch passes exactly `7` (`7 / 49 = 1 / 7`),
    with concrete `PMF` probability `(7 : ℝ≥0∞)⁻¹` via `eval_batchCheckAdd_eq_inv_q`.
  - Higher-dimensional contrast (`ZMod 7 × ZMod 7`, `m = 2`): independent discrepancies
    `((1, 0), (0, 1))` pass only `1 < 7` pair, while collinear discrepancies `((1, 0), (2, 0))`
    pass `7` pairs.
* **Batch Schnorr & shared-key/multi-key bilinear pairing over `ZMod 7`:**
  - Honest 2-signature Schnorr (`g = 3`), shared-key pairing (`mulPair7`, `g₂ = 2`, `pk = 3`), and
    multi-key pairing batches pass all `49` (`16` small-exponent) pairs; forged second entries pass
    `7` (`4` small-exponent), with `PMF` probability `(7 : ℝ≥0∞)⁻¹`.
  - Independent-discrepancy Schnorr batch `schnorrPairBad7` over `ZMod 7 × ZMod 7` passes only `1`
    of `49` scalar pairs (`decide`).
* **Multiplicative small-exponent batching in `(ZMod 23)ˣ` (`L = 4 = 2 ^ 2`, `m = 2`, `16` pairs):**
  - Element `2` has order `11 ≥ 4`, satisfying `NoSmallOrder 11` and failing `NoSmallOrder 12`
    (`noSmallOrder_of_minFac`, `noSmallOrder_iff`); in `Multiplicative (ZMod 7)`, `3` satisfies
    `NoSmallOrder 7` (`noSmallOrder_of_prime_card`).
  - `[2, 3]` vs `[1, 3]` passes `4 / 16`; `[2, 4]` vs `[1, 1]` passes `1 / 16`; tight
    inverse-discrepancy `[2, 12]` vs `[1, 1]` passes `4 / 16`; `batchCheckMulPos` passes `0 / 4` at
    `m = 1` on `[2]` vs `[1]` and `4 / 16` at `m = 2` on `[2, 12]` vs `[1, 1]`.
* **Negative boundary witnesses:**
  - Order-`2` element `-1` (`22`) in `(ZMod 23)ˣ` violates `NoSmallOrder 4` and passes `8 / 16`
    (`1 / 2 > 1 / 4`).
  - Composite `ZMod 6` zero divisor `3` at `m = 1` passes `3 / 6 = 1 / 2 > 1 / 6`.
  - Unrandomized cancellation: `s = ![1, 1]` accepts `(3, 4)` vs `(1, 6)` over `ZMod 7`.
-/

public section

namespace CslibFrontierTests.Crypto.BatchVerify

open Cslib.Crypto.Protocols.BatchVerify
open Cslib.Probability
open scoped ENNReal

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Computable unit constructor for `(ZMod 23)ˣ` with explicit inverse `b`. -/
@[expose] def mkUnit23 (a b : ZMod 23) (hab : a * b = 1 := by decide)
    (hba : b * a = 1 := by decide) : (ZMod 23)ˣ :=
  Units.mk a b hab hba

/-- Valid `m = 2` batch over `ZMod 7`. -/
@[expose] def z7Valid : Fin 2 → ZMod 7
  | 0 => 2
  | 1 => 5

/-- Single-invalid `m = 2` LHS over `ZMod 7` (differs at index `0`). -/
@[expose] def z7BadLhs : Fin 2 → ZMod 7
  | 0 => 3
  | 1 => 5

/-- Two-invalid cancelling `m = 2` LHS over `ZMod 7` (discrepancies `2` and `-2`). -/
@[expose] def z7CancelLhs : Fin 2 → ZMod 7
  | 0 => 3
  | 1 => 4

/-- Two-invalid cancelling `m = 2` RHS over `ZMod 7`. -/
@[expose] def z7CancelRhs : Fin 2 → ZMod 7
  | 0 => 1
  | 1 => 6

/-- All-ones scalar pair over `ZMod 7`. -/
@[expose] def z7Ones : Fin 2 → ZMod 7
  | 0 => 1
  | 1 => 1

/-- Linearly independent discrepancies in `ZMod 7 × ZMod 7` (`m = 2`). -/
@[expose] def z7ProdLhs : Fin 2 → ZMod 7 × ZMod 7
  | 0 => (1, 0)
  | 1 => (0, 1)

/-- Zero RHS in `ZMod 7 × ZMod 7` (`m = 2`). -/
@[expose] def z7ProdRhs : Fin 2 → ZMod 7 × ZMod 7
  | 0 => (0, 0)
  | 1 => (0, 0)

/-- Discrepancies on one line of `ZMod 7 × ZMod 7` (`m = 2`), against `z7ProdRhs`. -/
@[expose] def z7LineLhs : Fin 2 → ZMod 7 × ZMod 7
  | 0 => (1, 0)
  | 1 => (2, 0)

/-- Honest 2-signature Schnorr batch over `ZMod 7` (`g = 3`, secrets `2, 4`, nonces `1, 3`). -/
@[expose] def schnorrOk7 : Fin 2 → SchnorrEntry 7 (ZMod 7)
  | 0 => ⟨6, 3, 5, 4⟩
  | 1 => ⟨5, 2, 2, 4⟩

/-- Forged 2-signature Schnorr batch over `ZMod 7` (second response tampered from `4` to `5`). -/
@[expose] def schnorrBad7 : Fin 2 → SchnorrEntry 7 (ZMod 7)
  | 0 => ⟨6, 3, 5, 4⟩
  | 1 => ⟨5, 2, 2, 5⟩

/-- Multiplication bilinear pairing `ZMod 7 →ₗ ZMod 7 →ₗ ZMod 7`. -/
@[expose] def mulPair7 : ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7 :=
  LinearMap.mul (ZMod 7) (ZMod 7)

/-- Shared-key BLS-style signatures over `ZMod 7` (`g₂ = 2`, `sk = 5`, `pk = 3`). -/
@[expose] def blsSigsOk7 : Fin 2 → ZMod 7
  | 0 => 6
  | 1 => 2

/-- Forged shared-key signatures over `ZMod 7` (second signature tampered from `2` to `3`). -/
@[expose] def blsSigsBad7 : Fin 2 → ZMod 7
  | 0 => 6
  | 1 => 3

/-- Message hashes over `ZMod 7` matching `blsSigsOk7`. -/
@[expose] def blsHashes7 : Fin 2 → ZMod 7
  | 0 => 4
  | 1 => 6

/-- Schnorr batch over `ZMod 7 × ZMod 7` with `g = (1, 0)`: two invalid entries whose
discrepancies `(1, 0)` and `(0, -1)` are linearly independent. -/
@[expose] def schnorrPairBad7 : Fin 2 → SchnorrEntry 7 (ZMod 7 × ZMod 7)
  | 0 => ⟨(2, 0), (1, 0), 3, 1⟩
  | 1 => ⟨(2, 0), (0, 1), 0, 0⟩

/-- Honest multi-key pairing batch over `ZMod 7` (`g₂ = 2`, secret keys `5` and `4`, public keys
`3` and `1`). -/
@[expose] def pairOk7 : Fin 2 → PairingEntry (ZMod 7) (ZMod 7)
  | 0 => ⟨6, 4, 3⟩
  | 1 => ⟨3, 6, 1⟩

/-- Forged multi-key pairing batch over `ZMod 7` (second signature tampered from `3` to `4`). -/
@[expose] def pairBad7 : Fin 2 → PairingEntry (ZMod 7) (ZMod 7)
  | 0 => ⟨6, 4, 3⟩
  | 1 => ⟨4, 6, 1⟩

/-- Single-invalid `m = 2` LHS in `(ZMod 23)ˣ` (`[2, 3]`, where `orderOf 2 = 11`). -/
@[expose] def u23SingleLhs : Fin 2 → (ZMod 23)ˣ
  | 0 => mkUnit23 2 12
  | 1 => mkUnit23 3 8

/-- Single-invalid `m = 2` RHS in `(ZMod 23)ˣ` (`[1, 3]`). -/
@[expose] def u23SingleRhs : Fin 2 → (ZMod 23)ˣ
  | 0 => 1
  | 1 => mkUnit23 3 8

/-- Two-invalid non-tight LHS `[2, 4]` in `(ZMod 23)ˣ`. -/
@[expose] def u23TwoLhs : Fin 2 → (ZMod 23)ˣ
  | 0 => mkUnit23 2 12
  | 1 => mkUnit23 4 6

/-- Tight inverse-discrepancy LHS `[2, 12]` in `(ZMod 23)ˣ` (`2 * 12 = 1`). -/
@[expose] def u23TightLhs : Fin 2 → (ZMod 23)ˣ
  | 0 => mkUnit23 2 12
  | 1 => mkUnit23 12 2

/-- Order-`2` discrepancy LHS `[-1, 1]` (`[22, 1]`) in `(ZMod 23)ˣ`. -/
@[expose] def u23NegOneLhs : Fin 2 → (ZMod 23)ˣ
  | 0 => mkUnit23 22 22
  | 1 => 1

/-- Identity `m = 2` RHS `[1, 1]` in `(ZMod 23)ˣ`. -/
@[expose] def u23OneRhs : Fin 2 → (ZMod 23)ˣ
  | 0 => 1
  | 1 => 1

/-- Singleton `[2]` in `(ZMod 23)ˣ` for `m = 1` positive-exponent check. -/
@[expose] def u23OneElemLhs : Fin 1 → (ZMod 23)ˣ
  | 0 => mkUnit23 2 12

/-- Singleton `[1]` in `(ZMod 23)ˣ`. -/
@[expose] def u23OneElemRhs : Fin 1 → (ZMod 23)ˣ
  | 0 => 1

/-- Composite `ZMod 6` zero-divisor singleton `[3]`. -/
@[expose] def z6BadLhs : Fin 1 → ZMod 6
  | 0 => 3

/-- Composite `ZMod 6` zero singleton `[0]`. -/
@[expose] def z6ZeroRhs : Fin 1 → ZMod 6
  | 0 => 0

/-- Additive `ZMod 7` exact counts (`49` valid, `7` invalid), 2D strict inequality (`1 < 7`) and
collinear `7` count, and exact `PMF` probability `(7 : ℝ≥0∞)⁻¹`. -/
theorem batchAdd_zmod7_and_2d_contrast :
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 => batchCheckAdd s z7Valid z7Valid).card = 49 ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 => batchCheckAdd s z7BadLhs z7Valid).card = 7 ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 => batchCheckAdd s z7ProdLhs z7ProdRhs).card = 1 ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 => batchCheckAdd s z7LineLhs z7ProdRhs).card = 7 ∧
    ((PMF.uniformOfFintype (Fin 2 → ZMod 7)).map fun s =>
      decide (batchCheckAdd s z7BadLhs z7Valid)) true = (7 : ℝ≥0∞)⁻¹ := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  exact eval_batchCheckAdd_eq_inv_q (ZMod.card 7) ⟨0, by decide⟩

/-- Concrete batch Schnorr (full-scalar, 2D independent `ZMod 7 × ZMod 7`, and small-exponent
`L = 4`) and shared-key bilinear-pairing counts over `ZMod 7` (`49`/`16` honest, `7`/`4`/`1`
forged, exact `PMF` equality `(7 : ℝ≥0∞)⁻¹`). -/
theorem batch_schnorr_and_pairing_zmod7 :
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 =>
      batchVerifySchnorr (3 : ZMod 7) s schnorrOk7).card = 49 ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 =>
      batchVerifySchnorr (3 : ZMod 7) s schnorrBad7).card = 7 ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 =>
      batchVerifySchnorr ((1, 0) : ZMod 7 × ZMod 7) s schnorrPairBad7).card = 1 ∧
    (Finset.univ.filter fun s : Fin 2 → Fin 4 =>
      batchVerifySchnorrSmall (3 : ZMod 7) s schnorrOk7).card = 16 ∧
    (Finset.univ.filter fun s : Fin 2 → Fin 4 =>
      batchVerifySchnorrSmall (3 : ZMod 7) s schnorrBad7).card = 4 ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 =>
      batchVerifyPairingShared mulPair7 (2 : ZMod 7) (3 : ZMod 7) s blsSigsOk7 blsHashes7).card =
        49 ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 =>
      batchVerifyPairingShared mulPair7 (2 : ZMod 7) (3 : ZMod 7) s blsSigsBad7 blsHashes7).card =
        7 ∧
    ((PMF.uniformOfFintype (Fin 2 → ZMod 7)).map fun s =>
      decide (batchVerifyPairingShared mulPair7 2 3 s blsSigsBad7 blsHashes7)) true =
        (7 : ℝ≥0∞)⁻¹ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact eval_batchVerifyPairingShared_eq_inv_q (ZMod.card 7) mulPair7 2 3 ⟨1, by decide⟩

/-- Multi-key pairing batch over `ZMod 7`: both honest entries are valid and pass all `49` scalar
pairs; the forged batch passes exactly `7`, with `PMF` value `(7 : ℝ≥0∞)⁻¹`. -/
theorem batch_pairing_multiKey_zmod7 :
    (∀ i, (pairOk7 i).valid mulPair7 2) ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 =>
      batchVerifyPairing mulPair7 (2 : ZMod 7) s pairOk7).card = 49 ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 =>
      batchVerifyPairing mulPair7 (2 : ZMod 7) s pairBad7).card = 7 ∧
    ((PMF.uniformOfFintype (Fin 2 → ZMod 7)).map fun s =>
      decide (batchVerifyPairing mulPair7 2 s pairBad7)) true = (7 : ℝ≥0∞)⁻¹ := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact eval_batchVerifyPairing_eq_inv_q (ZMod.card 7) mulPair7 2 ⟨1, by decide⟩

/-- The element `2` has order `11` in `(ZMod 23)ˣ`. -/
theorem orderOf_two_zmod23 : orderOf (mkUnit23 2 12) = 11 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

/-- `NoSmallOrder` from its criteria: `2` in `(ZMod 23)ˣ` satisfies `NoSmallOrder 11` (by its
order, and by the prime divisors of its order) and not `NoSmallOrder 12`; in the prime-order group
`Multiplicative (ZMod 7)` the element `3` satisfies `NoSmallOrder 7`. -/
theorem noSmallOrder_criteria :
    NoSmallOrder 11 (mkUnit23 2 12) ∧ ¬ NoSmallOrder 12 (mkUnit23 2 12) ∧
    NoSmallOrder 7 (Multiplicative.ofAdd (3 : ZMod 7)) := by
  refine ⟨noSmallOrder_of_minFac (by decide) fun p hp hdvd => ?_, fun h => ?_,
    noSmallOrder_of_prime_card (by rw [Fintype.card_multiplicative, ZMod.card]) le_rfl
      (by decide)⟩
  · rw [orderOf_two_zmod23] at hdvd
    exact ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hdvd).ge
  · have h' := noSmallOrder_iff.mp h
    rw [orderOf_two_zmod23] at h'
    omega

/-- Multiplicative small-exponent tests in `(ZMod 23)ˣ` (`L = 4 = 2 ^ 2`, `m = 2`, `16` pairs):
order-`11` discrepancy passes `4`, `1`, and tight `4` pairs; positive exponents pass `0 / 4` at
`m = 1` and `4 / 16` at `m = 2`; `eval_batchCheckMul_le_inv` at `L = 2 ^ 2` bounds `u23SingleLhs`
by `4⁻¹`. -/
theorem batchMul_zmod23_small_exponent :
    NoSmallOrder 5 (mkUnit23 2 12) ∧
    (Finset.univ.filter fun s : Fin 2 → Fin 4 =>
      batchCheckMul s u23SingleLhs u23SingleRhs).card = 4 ∧
    (Finset.univ.filter fun s : Fin 2 → Fin 4 =>
      batchCheckMul s u23TwoLhs u23OneRhs).card = 1 ∧
    (Finset.univ.filter fun s : Fin 2 → Fin 4 =>
      batchCheckMul s u23TightLhs u23OneRhs).card = 4 ∧
    (Finset.univ.filter fun s : Fin 1 → Fin 4 =>
      batchCheckMulPos s u23OneElemLhs u23OneElemRhs).card = 0 ∧
    (Finset.univ.filter fun s : Fin 2 → Fin 4 =>
      batchCheckMulPos s u23TightLhs u23OneRhs).card = 4 ∧
    ((PMF.uniformOfFintype (Fin 2 → Fin (2 ^ 2))).map fun s =>
      decide (batchCheckMul s u23SingleLhs u23SingleRhs)) true ≤ ((2 ^ 2 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hord5 : NoSmallOrder 5 (mkUnit23 2 12) := by
    intro d hdPos hdLt
    interval_cases d <;> decide
  have hord4 : NoSmallOrder (2 ^ 2) (u23SingleLhs 0 * (u23SingleRhs 0)⁻¹) := by
    intro d hdPos hdLt
    interval_cases d <;> decide
  exact ⟨hord5, by decide, by decide, by decide, by decide, by decide,
    eval_batchCheckMul_le_inv (L := 2 ^ 2) ⟨0, hord4⟩⟩

/-- Negative boundary witnesses:
* Order-`2` discrepancy `22 = -1` in `(ZMod 23)ˣ` breaks `NoSmallOrder 4` and passes
  `8 / 16 > 1 / 4`.
* Composite `ZMod 6` zero divisor `3` passes `3 / 6 > 1 / 6` at `m = 1`.
* Unrandomized cancellation: `z7Ones = ![1, 1]` accepts two individually invalid claims `(3, 4)` vs
  `(1, 6)` over `ZMod 7` (`batchCheckAdd` still passes only `7 / 49` scalar pairs overall). -/
theorem batch_negative_boundaries :
    ¬ NoSmallOrder 4 (mkUnit23 22 22) ∧
    (Finset.univ.filter fun s : Fin 2 → Fin 4 =>
      batchCheckMul s u23NegOneLhs u23OneRhs).card = 8 ∧
    (Finset.univ.filter fun s : Fin 1 → ZMod 6 =>
      batchCheckAdd s z6BadLhs z6ZeroRhs).card = 3 ∧
    z7CancelLhs 0 ≠ z7CancelRhs 0 ∧
    z7CancelLhs 1 ≠ z7CancelRhs 1 ∧
    batchCheckAdd z7Ones z7CancelLhs z7CancelRhs ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 =>
      batchCheckAdd s z7CancelLhs z7CancelRhs).card = 7 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro h
  exact h 2 (by omega) (by omega) (by decide)

end CslibFrontierTests.Crypto.BatchVerify
