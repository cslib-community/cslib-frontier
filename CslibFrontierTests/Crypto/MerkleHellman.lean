/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Computational.MerkleHellman

/-!
# Tests for Algebraic Core of Merkle–Hellman Knapsack Encryption

Executable `decide` checks, exhaustive superincreasing roundtrip, bounded disjoint additive
homomorphism, and structural failure boundaries for `Cslib.Crypto.MerkleHellman`:

1. **Superincreasing completeness and composite-modulus trapdoor (`w4`, `q = 45`, `r = 31`):**
   `Superincreasing w4` holds computably (`∑ w4 = 41 < 45`, `Nat.Coprime 31 45`),
   `pubKey 45 31 w4 = ![17, 37, 26, 21]`, and brute-force evaluation via `decide` (with
   `(31 : ZMod 45)⁻¹ = 16`) checks `greedyDecode w4 (subsetSum w4 m) = m` and
   `decrypt w4 45 31 (subsetSum (pubKey 45 31 w4) m) = m` for all 16 messages `m : Fin 4 → Bool`.
2. **Disjoint additive homomorphism vs overlap collision:** disjoint messages `msgA` (`subsetSum =
   43`) and `msgB` (`subsetSum = 58`) satisfy `∀ i, ¬(msgA i = true ∧ msgB i = true)` and
   `subsetSum w4 msgA + subsetSum w4 msgB < 45`;
   `subsetSum pk msgA + subsetSum pk msgB = 101` decrypts to `![true, true, true, true]`, whereas
   overlapping `msgA + msgA` fails to recover `msgA`.
3. **Failure boundaries:**
   - Non-superincreasing `![1, 2, 3]` fails `Superincreasing`, equates `subsetSum` of distinct
     messages `![true, true, false]` and `![false, false, true]`, breaks greedy recovery, and
     decrypts `![true, true, false]` under `(q = 7, r = 3)` to `![false, false, true]`.
   - Modulus wraparound (`![2, 4, 9]`, `q = 15`, `r = 7`, `∑ w = 15 ≥ q`) collapses `![true, true,
     true]` to `![false, false, false]` under computable decryption (`(7 : ZMod 15)⁻¹ = 13`).
   - Non-coprime multiplier (`![2, 3, 6]`, `q = 12`, `r = 6`, `∑ w = 11 < 12`, `¬ Nat.Coprime 6 12`)
     collapses `pubKey 12 6 ![2, 3, 6] = ![0, 6, 0]` and equates distinct messages under a
     coordinate-0 bit flip.
-/

namespace CslibFrontierTests.Crypto.MerkleHellman

open Cslib.Crypto.MerkleHellman

public section

/-- Concrete superincreasing weight vector `![2, 7, 11, 21]` with total sum `41 < 45`. -/
@[expose] def w4 : Fin 4 → ℕ :=
  ![2, 7, 11, 21]

/-- First test message `![true, false, true, false]` (`subsetSum w4 = 13`). -/
@[expose] def msgA : Fin 4 → Bool :=
  ![true, false, true, false]

/-- Disjoint second test message `![false, true, false, true]` (`subsetSum w4 = 28`). -/
@[expose] def msgB : Fin 4 → Bool :=
  ![false, true, false, true]

/-- Non-superincreasing weight vector `![1, 2, 3]`. -/
@[expose] def wNonSuper : Fin 3 → ℕ :=
  ![1, 2, 3]

/-- Superincreasing weights `![2, 4, 9]` whose sum `15` equals modulus `15` (wraparound case). -/
@[expose] def wWrap : Fin 3 → ℕ :=
  ![2, 4, 9]

/-- Superincreasing weights `![2, 3, 6]` with `∑ w = 11 < 12` for non-coprime `r = 6, q = 12`. -/
@[expose] def wBadCoprime : Fin 3 → ℕ :=
  ![2, 3, 6]

private theorem zmod_inv_eq {q r rInv : ℕ} (hr : Nat.Coprime r q)
    (hmul : (r : ZMod q) * (rInv : ZMod q) = 1) : (r : ZMod q)⁻¹ = rInv := by
  calc
    (r : ZMod q)⁻¹ = (r : ZMod q)⁻¹ * ((r : ZMod q) * (rInv : ZMod q)) := by rw [hmul, mul_one]
    _ = ((r : ZMod q) * (r : ZMod q)⁻¹) * (rInv : ZMod q) := by
      rw [← mul_assoc, mul_comm (r : ZMod q)⁻¹]
    _ = rInv := by rw [ZMod.coe_mul_inv_eq_one r hr, one_mul]

/-- Superincreasing property, public-key computation, exhaustive decryption over all 16 messages,
and disjoint additive homomorphism vs overlap collision over composite modulus `q = 45`. -/
theorem superincreasing_encrypt_decrypt_and_disjoint_add :
    (Superincreasing w4 ∧ ∑ i : Fin 4, w4 i < 45 ∧ Nat.Coprime 31 45) ∧
      pubKey 45 31 w4 = ![17, 37, 26, 21] ∧
      subsetSum (pubKey 45 31 w4) msgA = 43 ∧
      subsetSum (pubKey 45 31 w4) msgB = 58 ∧
      subsetSum (pubKey 45 31 w4) msgA + subsetSum (pubKey 45 31 w4) msgB = 101 ∧
      (∀ m : Fin 4 → Bool,
        greedyDecode w4 (subsetSum w4 m) = m ∧
          decrypt w4 45 31 (subsetSum (pubKey 45 31 w4) m) = m) ∧
      (∀ i, ¬(msgA i = true ∧ msgB i = true)) ∧
      subsetSum w4 msgA + subsetSum w4 msgB < 45 ∧
      subsetSum (pubKey 45 31 w4) (fun i => msgA i || msgB i) =
        subsetSum (pubKey 45 31 w4) msgA + subsetSum (pubKey 45 31 w4) msgB ∧
      decrypt w4 45 31 (subsetSum (pubKey 45 31 w4) msgA + subsetSum (pubKey 45 31 w4) msgB) =
        ![true, true, true, true] ∧
      decrypt w4 45 31 (subsetSum (pubKey 45 31 w4) msgA + subsetSum (pubKey 45 31 w4) msgA) ≠
        msgA := by
  have hsup : Superincreasing w4 := by
    rw [Superincreasing]
    decide
  refine ⟨⟨hsup, by decide, by decide⟩, by decide, by decide, by decide, by decide, ?_,
    by decide, by decide, by decide, ?_, ?_⟩
  all_goals
    simp only [decrypt, zmod_inv_eq (q := 45) (r := 31) (rInv := 16) (by decide) (by decide)]
    decide

/-- Failure boundaries: non-superincreasing `![1, 2, 3]` collision, wraparound collapse at
`∑ wWrap = 15 = q`, and non-coprime (`¬ Nat.Coprime 6 12`) plaintext collision. -/
theorem negative_boundaries :
    ¬ Superincreasing wNonSuper ∧
      (![true, true, false] : Fin 3 → Bool) ≠ ![false, false, true] ∧
      subsetSum wNonSuper ![true, true, false] = subsetSum wNonSuper ![false, false, true] ∧
      greedyDecode wNonSuper (subsetSum wNonSuper ![true, true, false]) ≠ ![true, true, false] ∧
      decrypt wNonSuper 7 3 (subsetSum (pubKey 7 3 wNonSuper) ![true, true, false]) =
        ![false, false, true] ∧
      (Superincreasing wWrap ∧ Nat.Coprime 7 15 ∧ 15 ≤ ∑ i : Fin 3, wWrap i) ∧
      decrypt wWrap 15 7 (subsetSum (pubKey 15 7 wWrap) ![true, true, true]) =
        ![false, false, false] ∧
      decrypt wWrap 15 7 (subsetSum (pubKey 15 7 wWrap) ![true, true, true]) ≠
        ![true, true, true] ∧
      (Superincreasing wBadCoprime ∧ ∑ i : Fin 3, wBadCoprime i < 12 ∧ ¬ Nat.Coprime 6 12) ∧
      pubKey 12 6 wBadCoprime = ![0, 6, 0] ∧
      subsetSum (pubKey 12 6 wBadCoprime) (Function.update ![false, false, false] 0 true) =
        subsetSum (pubKey 12 6 wBadCoprime) (Function.update ![false, false, false] 0 false) := by
  have hnotSup : ¬ Superincreasing wNonSuper := by
    rw [Superincreasing]
    decide
  have hsupWrap : Superincreasing wWrap := by
    rw [Superincreasing]
    decide
  have hsupBad : Superincreasing wBadCoprime := by
    rw [Superincreasing]
    decide
  have hwrap :
      decrypt wWrap 15 7 (subsetSum (pubKey 15 7 wWrap) ![true, true, true]) =
        ![false, false, false] := by
    rw [decrypt, zmod_inv_eq (q := 15) (r := 7) (rInv := 13) (by decide) (by decide)]
    decide
  refine ⟨hnotSup, by decide, by decide, by decide, ?_, ⟨hsupWrap, by decide, by decide⟩, hwrap, ?_,
    ⟨hsupBad, by decide, by decide⟩, by decide, by decide⟩
  · rw [decrypt, zmod_inv_eq (q := 7) (r := 3) (rInv := 5) (by decide) (by decide)]
    decide
  · rw [hwrap]
    decide

end

/-- Boundary witnesses for weight growth and overflow sharpness: `superincreasingPow 3` meets
`2 ^ 3 ≤ ∑ w + 1` with equality, greedy decoding of the non-superincreasing `![3, 5, 6]` undershoots
the target `8 = 3 + 5`, the pointwise hypothesis of `pubKey_eq_of_mod_eq_one` applies to `wWrap`
with `∑ wWrap = 15 = q`, and `decrypt_allOnes_ne_of_le_sum` applies with the non-coprime
multiplier `r = 5`, `q = 15`. -/
private theorem growth_sharpness_witnesses :
    superincreasingPow 3 = ![1, 2, 4] ∧
      Superincreasing (superincreasingPow 3) ∧
      ∑ i : Fin 3, superincreasingPow 3 i + 1 = 2 ^ 3 ∧
      subsetSum ![3, 5, 6] (greedyDecode ![3, 5, 6] 8) = 6 ∧
      pubKey 15 16 wWrap = wWrap ∧
      decrypt wWrap 15 5 (subsetSum (pubKey 15 5 wWrap) (fun _ => true)) ≠ (fun _ => true) :=
  ⟨funext fun i => by fin_cases i <;> rfl, superincreasing_superincreasingPow 3,
    by simp [sum_superincreasingPow], by decide,
    pubKey_eq_of_mod_eq_one wWrap (fun i => by fin_cases i <;> decide) (by decide),
    decrypt_allOnes_ne_of_le_sum wWrap 5 _ (by decide) (by decide)⟩

end CslibFrontierTests.Crypto.MerkleHellman
