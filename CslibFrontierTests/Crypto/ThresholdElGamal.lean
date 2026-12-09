/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.SecretSharing.ThresholdElGamal
import Mathlib.Data.Fin.VecNotation

/-!
# Boundary and Integration Tests for Multi-Dealer Shamir Combination and Threshold ElGamal

Concise witnesses and boundary checks for
`CslibFrontier.Crypto.Protocols.SecretSharing.ThresholdElGamal`:

1. Concrete `(2, 3)` dealer-sum evaluation and non-vacuity over `ZMod 11` (`decide`).
2. Ephemeral `β = 0` boundary where a single corrupted partial decryption leaves `thresholdDecrypt`
   unchanged (`= m`), contrasted with `β ≠ 0, g ≠ 0` shifting the output away from `m`.
3. Integration with `Cslib.Crypto.schnorrGroups` on `(23, 11, 2)` verifying
   `thresholdDecrypt_eq_elGamalDecrypt` against `schnorrGroups.elGamalEncrypt`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ThresholdElGamal

open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def paramsOfPrime (q : ℕ) [Fact (Nat.Prime q)] (hq : 3 < q) : Params (ZMod q) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ℕ)
  point_injective i j hij := by
    have hi : i.val + 1 < q := by omega
    have hj : j.val + 1 < q := by omega
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
    exact Fin.ext (by omega)
  point_nonzero i h := by
    have hi : i.val + 1 < q := by omega
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, ZMod.val_zero] at hval
    omega

private abbrev params11 : Params (ZMod 11) (Fin 3) := paramsOfPrime 11 (by decide)

private theorem auth02 {F : Type*} [Field F] (p : Params F (Fin 3)) (hp : p.threshold = 1) :
    authorized p ({0, 2} : Finset (Fin 3)) := by
  rw [authorized, hp]
  decide

private theorem share_params11 (c s : ZMod 11) (i : Fin 3) :
    share params11 ![c] s i = s + params11.point i * c := by
  have hdeg : (Polynomial.tailPolynomial params11.threshold ![c]).degree ≤ 0 :=
    Nat.WithBot.lt_one_iff_le_zero.mp (Polynomial.tailPolynomial_degree_lt 1 ![c])
  have hc : (Polynomial.tailPolynomial params11.threshold ![c]).coeff 0 = c :=
    Polynomial.tailPolynomial_coeff 1 ![c] 0
  unfold share
  rw [Polynomial.sharingPolynomial_eval, _root_.Polynomial.eq_C_of_degree_le_zero hdeg, hc,
    _root_.Polynomial.eval_C]

-- Concrete `(2, 3)` multi-dealer share sum and partial decryption values over `ZMod 11`.
example :
    let secrets : Fin 3 → ZMod 11 := fun | 0 => 2 | 1 => 5 | 2 => 6
    let coeffs : Fin 3 → Randomness params11 := fun | 0 => ![3] | 1 => ![4] | 2 => ![7]
    let ct : ZMod 11 × ZMod 11 := ((2 : ZMod 11) • (4 : ZMod 11),
      (2 : ZMod 11) • ((∑ j ∈ Finset.univ, secrets j) • (4 : ZMod 11)) + (3 : ZMod 11))
    (∑ j ∈ (Finset.univ : Finset (Fin 3)), secrets j) = 2 ∧
      (∑ j ∈ (Finset.univ : Finset (Fin 3)), share params11 (coeffs j) (secrets j) 0) = 5 ∧
      (∑ j ∈ (Finset.univ : Finset (Fin 3)), share params11 (coeffs j) (secrets j) 2) = 0 ∧
      partialDecrypt (5 : ZMod 11) ct = (7 : ZMod 11) ∧
      partialDecrypt (0 : ZMod 11) ct = (0 : ZMod 11) ∧
      ct.snd = (8 : ZMod 11) := by
  simp only [Fin.sum_univ_three, share_params11]
  decide

-- Boundary: at `β = 0`, `ct.fst = 0`, so corrupting party `0`'s partial decryption by `δ • ct.fst`
-- leaves `thresholdDecrypt` unchanged (`= m`), showing why `β ≠ 0` is needed in
-- `thresholdDecrypt_corruptShare_ne`; at `β = 5 ≠ 0` (`g = 4 ≠ 0`), output shifts away from `9`.
example :
    let ct0 : ZMod 11 × ZMod 11 := ((0 : ZMod 11) • (4 : ZMod 11),
      (0 : ZMod 11) • ((2 : ZMod 11) • (4 : ZMod 11)) + (9 : ZMod 11))
    let honest0 := fun i : Fin 3 => partialDecrypt (share params11 ![3] 2 i) ct0
    let ct5 : ZMod 11 × ZMod 11 := ((5 : ZMod 11) • (4 : ZMod 11),
      (5 : ZMod 11) • ((2 : ZMod 11) • (4 : ZMod 11)) + (9 : ZMod 11))
    let honest5 := fun i : Fin 3 => partialDecrypt (share params11 ![3] 2 i) ct5
    thresholdDecrypt params11 ({0, 2} : Finset (Fin 3))
        (Function.update honest0 0 (honest0 0 + (3 : ZMod 11) • ct0.fst)) ct0 = 9 ∧
      thresholdDecrypt params11 ({0, 2} : Finset (Fin 3))
        (Function.update honest5 0 (honest5 0 + (3 : ZMod 11) • ct5.fst)) ct5 ≠ 9 := by
  have hauth := auth02 params11 rfl
  refine ⟨?_, ?_⟩
  · simpa using thresholdDecrypt_corruptShare params11 ![3] 2 (4 : ZMod 11) 9 0 3 hauth
      ⟨0, by decide⟩
  · exact thresholdDecrypt_corruptShare_ne params11 ![3] 2 (4 : ZMod 11) 9 5 3
      (by decide) (by decide) (by decide) hauth ⟨0, by decide⟩

-- Prime-order subgroup bridge via existing `schnorrGroups` on `(23, 11, 2)` (`q = 11`, `g = 2`,
-- `m = 4 • g`).
private def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

example :
    let _ : Fact (Nat.Prime (schnorrGroups.order d23)) := ⟨schnorrGroups.prime_order d23⟩
    let pSchnorr : Params (ZMod (schnorrGroups.order d23)) (Fin 3) :=
      @paramsOfPrime (schnorrGroups.order d23) ⟨schnorrGroups.prime_order d23⟩
        (Nat.lt_of_lt_of_eq (by decide : 3 < 11) (rfl : 11 = schnorrGroups.order d23))
    let pk := (2 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23
    let m := (4 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23
    let ct := schnorrGroups.elGamalEncrypt d23 pk m 5
    thresholdDecrypt pSchnorr ({0, 2} : Finset (Fin 3))
        (fun i => partialDecrypt (share pSchnorr ![3] 2 i) ct) ct = m := by
  intro _ pSchnorr pk m ct
  have hauth := auth02 pSchnorr rfl
  rw [thresholdDecrypt_eq_elGamalDecrypt schnorrGroups d23 pSchnorr ![3] 2 ct hauth]
  exact schnorrGroups.elGamalDecrypt_elGamalEncrypt d23 2 5 m

end CslibFrontierTests.Crypto.ThresholdElGamal
