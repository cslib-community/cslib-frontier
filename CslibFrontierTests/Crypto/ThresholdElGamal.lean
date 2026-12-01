/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SecretSharing.ThresholdElGamal
import Mathlib.Data.Fin.VecNotation

/-!
# Concrete Tests for Joint DKG and Threshold ElGamal Decryption

Non-vacuous finite instantiations exercising
`CslibFrontier.Crypto.Protocols.SecretSharing.ThresholdElGamal`:

1. **Concrete `(2, 3)` Joint DKG + Threshold ElGamal over `ZMod 11`:**
   Three dealers `Fin 3` combine Shamir sharings of `[2, 5, 6]`, verifying
   `dkgCombineShares_eq_share`, joint public key & verification-share Lagrange recovery,
   `2`-of-`3` decryption across `{0, 2}` and `{1, 2}`, and additive ciphertext homomorphism.
2. **Concrete multiplicative prime-order subgroup `(ZMod 23)ˣ` (`q = 11`, `g = 2`):**
   Embeds the order-`11` subgroup `{ x : (ZMod 23)ˣ // x ^ 11 = 1 }` as an additive `ZMod 11`-module
   and verifies end-to-end `2`-of-`3` Joint DKG threshold ElGamal decryption of `m = 4 = 2 ^ 2`.
3. **Secrecy & negative partial-decryption witnesses:**
   Instantiates `dkg_jointSecret_and_corruptShares_uniform` and
   `dkg_corruptShares_uniform_given_jointSecret` over `ZMod 7`, and verifies both symbolically
   and concretely (`thresholdDecrypt_corruptShare_ne`) that a single corrupted decryption share
   shifts the recovered plaintext away from `m`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ThresholdElGamal

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal
open Cslib.Probability.PMF

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def params3 (q : ℕ) (hq : 3 < q) : Params (ZMod q) (Fin 3) where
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

private theorem auth_pair_02 {F : Type*} [Field F] (p : Params F (Fin 3)) (hp : p.threshold = 1) :
    authorized p ({0, 2} : Finset (Fin 3)) := by
  rw [authorized, hp]
  decide

private theorem auth_pair_12 {F : Type*} [Field F] (p : Params F (Fin 3)) (hp : p.threshold = 1) :
    authorized p ({1, 2} : Finset (Fin 3)) := by
  rw [authorized, hp]
  decide

/-! ### 1. Concrete `(2, 3)` Joint DKG + Threshold ElGamal over `ZMod 11` -/

private def dkgSecrets11 : Fin 3 → ZMod 11 := ![2, 5, 6]
private def dkgCoeffs11 : Fin 3 → Randomness (params3 11 (by omega)) :=
  ![ ![3], ![4], ![7] ]

/-- Concrete `(2, 3)` DKG share combination, verification-key Lagrange recovery, `2`-of-`3`
threshold ElGamal decryption on `{0, 2}` and `{1, 2}`, and ciphertext homomorphism over
`ZMod 11`. -/
theorem dkg_thresholdElGamal_zmod11 :
    let p := params3 11 (by omega)
    let Q : Finset (Fin 3) := Finset.univ
    let g : ZMod 11 := 4
    let pk := dkgJointPublicKey Q (fun j => dkgPublicKey g (dkgSecrets11 j))
    let skShares := dkgCombineShares Q (fun j => share p (dkgCoeffs11 j) (dkgSecrets11 j))
    let ct1 := thresholdElGamalEncrypt g pk (3 : ZMod 11) (2 : ZMod 11)
    let ct2 := thresholdElGamalEncrypt g pk (6 : ZMod 11) (5 : ZMod 11)
    dkgJointSecret Q dkgSecrets11 = 2 ∧
      pk = (2 : ZMod 11) • g ∧
      (∀ i : Fin 3, skShares i = share p (dkgJointCoeffs Q dkgCoeffs11) 2 i) ∧
      (∑ i : ({0, 2} : Finset (Fin 3)),
        Polynomial.lagrangeWeightAtZero (fun x : ({0, 2} : Finset (Fin 3)) => p.point x) i •
          dkgVerificationKeyShare Q (fun j q => share p (dkgCoeffs11 j) (dkgSecrets11 j) q • g) i) =
        pk ∧
      thresholdDecrypt p ({0, 2} : Finset (Fin 3))
        (fun i => partialDecrypt (skShares i) ct1) ct1 = 3 ∧
      thresholdDecrypt p ({1, 2} : Finset (Fin 3))
        (fun i => partialDecrypt (skShares i) (ct1 + ct2)) (ct1 + ct2) = 9 := by
  have hp : (params3 11 (by omega)).threshold = 1 := rfl
  have hs02 := auth_pair_02 (params3 11 (by omega)) hp
  have hs12 := auth_pair_12 (params3 11 (by omega)) hp
  have hjsec : dkgJointSecret Finset.univ dkgSecrets11 = 2 := by decide
  refine ⟨hjsec, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dkgJointPublicKey_eq_smul, hjsec, dkgPublicKey]
  · intro i
    simpa only [hjsec] using
      dkgCombineShares_eq_share (params3 11 (by omega)) Finset.univ dkgSecrets11 dkgCoeffs11 i
  · exact dkgVerificationKeyShare_lagrange_eq_jointPublicKey (params3 11 (by omega)) Finset.univ
      dkgSecrets11 dkgCoeffs11 4 hs02
  · exact dkgThresholdDecrypt_eq (params3 11 (by omega)) Finset.univ dkgSecrets11 dkgCoeffs11
      4 3 2 hs02
  · rw [thresholdElGamalEncrypt_add]
    simpa only [show (3 : ZMod 11) + 6 = 9 by decide] using
      dkgThresholdDecrypt_eq (params3 11 (by omega)) Finset.univ dkgSecrets11 dkgCoeffs11
        4 ((3 : ZMod 11) + 6) (2 + 5) hs12

/-! ### 2. Concrete multiplicative prime-order subgroup `(ZMod 23)ˣ` (`q = 11`, `g = 2`) -/

@[ext]
private structure SubGroup23 where
  val : (ZMod 23)ˣ
  pow_eleven : val ^ 11 = 1
  deriving DecidableEq

private instance : CommGroup SubGroup23 where
  mul x y := ⟨x.val * y.val, by rw [mul_pow, x.pow_eleven, y.pow_eleven, one_mul]⟩
  mul_assoc x y z := SubGroup23.ext (mul_assoc _ _ _)
  one := ⟨1, one_pow 11⟩
  one_mul x := SubGroup23.ext (one_mul _)
  mul_one x := SubGroup23.ext (mul_one _)
  inv x := ⟨x.val⁻¹, by rw [inv_pow, x.pow_eleven, inv_one]⟩
  inv_mul_cancel x := SubGroup23.ext (inv_mul_cancel x.val)
  mul_comm x y := SubGroup23.ext (mul_comm _ _)

private theorem subGroup23_val_pow (x : SubGroup23) (k : ℕ) : (x ^ k).val = x.val ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact congrArg (· * x.val) ih

private theorem subGroup23_pow_mod (x : SubGroup23) (k : ℕ) : x ^ (k % 11) = x ^ k := by
  have hk := Nat.div_add_mod k 11
  conv_rhs =>
    rw [← hk, pow_add, pow_mul,
      show x ^ 11 = 1 from SubGroup23.ext (by rw [subGroup23_val_pow]; exact x.pow_eleven),
      one_pow, one_mul]

private instance : SMul (ZMod 11) (Additive SubGroup23) where
  smul c x := Additive.ofMul (Additive.toMul x ^ c.val)

private instance : Module (ZMod 11) (Additive SubGroup23) where
  one_smul x := by
    change Additive.ofMul (Additive.toMul x ^ (1 : ZMod 11).val) = x
    rw [ZMod.val_one]
    simp
  mul_smul a b x := by
    change Additive.ofMul (Additive.toMul x ^ (a * b).val) =
      Additive.ofMul ((Additive.toMul x ^ b.val) ^ a.val)
    rw [← pow_mul, mul_comm b.val a.val, ZMod.val_mul, subGroup23_pow_mod]
  smul_zero a := by
    change Additive.ofMul ((1 : SubGroup23) ^ a.val) = 0
    simp
  smul_add a x y := by
    change Additive.ofMul ((Additive.toMul x * Additive.toMul y) ^ a.val) =
      Additive.ofMul (Additive.toMul x ^ a.val * Additive.toMul y ^ a.val)
    rw [mul_pow]
  add_smul a b x := by
    change Additive.ofMul (Additive.toMul x ^ (a + b).val) =
      Additive.ofMul (Additive.toMul x ^ a.val * Additive.toMul x ^ b.val)
    rw [← pow_add, ZMod.val_add, subGroup23_pow_mod]
  zero_smul x := by
    change Additive.ofMul (Additive.toMul x ^ (0 : ZMod 11).val) = 0
    simp

private def g23 : Additive SubGroup23 :=
  Additive.ofMul ⟨⟨2, 12, by decide, by decide⟩, by decide⟩

private def m23 : Additive SubGroup23 :=
  Additive.ofMul ⟨⟨4, 6, by decide, by decide⟩, by decide⟩

/-- End-to-end `(2, 3)` Joint DKG + Threshold ElGamal decryption inside the multiplicative
order-`11` subgroup of `(ZMod 23)ˣ` (`g = 2`, `m = 4`, encrypted with `β = 5` and decrypted by
coalition `{0, 2}`). -/
theorem dkg_thresholdElGamal_zmod23_subgroup :
    let p := params3 11 (by omega)
    let Q : Finset (Fin 3) := Finset.univ
    let pk := dkgJointPublicKey Q (fun j => dkgPublicKey g23 (dkgSecrets11 j))
    let skShares := dkgCombineShares Q (fun j => share p (dkgCoeffs11 j) (dkgSecrets11 j))
    let ct := thresholdElGamalEncrypt g23 pk m23 (5 : ZMod 11)
    thresholdDecrypt p ({0, 2} : Finset (Fin 3))
      (fun i => partialDecrypt (skShares i) ct) ct = m23 :=
  dkgThresholdDecrypt_eq (params3 11 (by omega)) Finset.univ dkgSecrets11 dkgCoeffs11 g23 m23 5
    (auth_pair_02 (params3 11 (by omega)) rfl)

/-! ### 3. Concrete `t`-threshold DKG secrecy and negative share-corruption witnesses -/

/-- Exact `t = 1` joint secrecy over `ZMod 7` with one honest dealer `0 ∈ Q` and corrupt party
`T = {1}` (`T.card = 1 ≤ 1`): `(dkgJointSecret, share_1)` is jointly uniform over
`ZMod 7 × ({1} → ZMod 7)`, and conditioning on `sk₀ = 5` keeps party `1`'s combined share
uniformly distributed over `{1} → ZMod 7`. -/
theorem dkg_secrecy_zmod7 :
    let p := params3 7 (by omega)
    let Q : Finset (Fin 3) := Finset.univ
    let T : Finset (Fin 3) := {1}
    let advSecrets : Fin 3 → ZMod 7 := ![0, 3, 4]
    let advCoeffs : Fin 3 → Randomness p := ![ ![0], ![2], ![6] ]
    (uniformOfFintype (ZMod 7 × Randomness p)).map
        (fun pair =>
          (dkgJointSecret Q (Function.update advSecrets 0 pair.fst),
           fun i : T =>
             dkgCombineShares Q (fun j =>
               share p (Function.update advCoeffs 0 pair.snd j)
                 (Function.update advSecrets 0 pair.fst j)) i)) =
      uniformOfFintype (ZMod 7 × (T → ZMod 7)) ∧
      (uniformOfFintype (Randomness p)).map
          (fun r (i : T) =>
            dkgCombineShares Q (fun j =>
              share p (Function.update advCoeffs 0 r j)
                (Function.update advSecrets 0 (5 - ∑ k ∈ Q.erase 0, advSecrets k) j)) i) =
        uniformOfFintype (T → ZMod 7) := by
  have hT : ({1} : Finset (Fin 3)).card ≤ (params3 7 (by omega)).threshold := by decide
  refine ⟨dkg_jointSecret_and_corruptShares_uniform (params3 7 (by omega)) Finset.univ
    (Finset.mem_univ 0) ![0, 3, 4] ![ ![0], ![2], ![6] ] {1} hT, ?_⟩
  exact (dkg_corruptShares_uniform_given_jointSecret (params3 7 (by omega)) Finset.univ
    (Finset.mem_univ 0) 5 ![0, 3, 4] ![ ![0], ![2], ![6] ] {1} hT).right

/-- Negative witness over `ZMod 11`: corrupting party `0`'s partial decryption in `{0, 2}` by
`δ * c₁` with `δ = 3 ≠ 0` strictly shifts `thresholdDecrypt` away from `m = 9`. -/
theorem corrupt_partialDecrypt_breaks_decryption :
    let p := params3 11 (by omega)
    let ct :=
      thresholdElGamalEncrypt (4 : ZMod 11) (dkgPublicKey (4 : ZMod 11) (2 : ZMod 11)) 9
        (5 : ZMod 11)
    let honest := fun i : Fin 3 => partialDecrypt (share p ![3] 2 i) ct
    let i₀ : ({0, 2} : Finset (Fin 3)) := ⟨0, by decide⟩
    thresholdDecrypt p ({0, 2} : Finset (Fin 3))
      (Function.update honest i₀.val (honest i₀.val + (3 : ZMod 11) • ct.fst)) ct ≠ 9 := by
  refine thresholdDecrypt_corruptShare_ne (params3 11 (by omega)) ![3] 2 (4 : ZMod 11) 9
    (5 : ZMod 11) 3 (by decide) (auth_pair_02 (params3 11 (by omega)) rfl) ⟨0, by decide⟩ ?_
  intro c hc
  have hct1 :
      (thresholdElGamalEncrypt (4 : ZMod 11) (dkgPublicKey (4 : ZMod 11) (2 : ZMod 11)) 9
        (5 : ZMod 11)).fst = 9 := by
    decide
  rw [hct1, smul_eq_mul] at hc
  exact (mul_eq_zero.mp hc).resolve_right (by decide)

end CslibFrontierTests.Crypto.ThresholdElGamal
