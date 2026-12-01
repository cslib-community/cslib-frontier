/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ElGamal.Homomorphism
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
import CslibFrontier.Probability.PMF.Uniform

/-!
# Multi-Dealer Joint Distributed Key Generation and Threshold ElGamal Decryption

This module formalizes multi-dealer Joint Distributed Key Generation (Joint DKG) over Shamir secret
sharing (`Cslib.Crypto.Protocols.SecretSharing.Shamir`) together with threshold ElGamal encryption,
homomorphism, and Lagrange-in-the-exponent decryption (`Cslib.Crypto.PrimeOrderGroupFamily`),
following Pedersen (EUROCRYPT 1991), Gennaro–Jarecki–Krawczyk–Rabin (EUROCRYPT 1999), and
Desmedt–Frankel (CRYPTO 1989).

## Overview

1. **Multi-dealer Joint DKG combination:**
   Given a qualified dealer set `Q : Finset Dealer`, combining parallel degree-`t` Shamir sharings
   (`dkgCombineShares`) yields a Shamir sharing of `dkgJointSecret Q secrets = ∑ j ∈ Q, secrets j`
   under `dkgJointCoeffs Q coeffs = ∑ j ∈ Q, coeffs j` (`dkgCombineShares_eq_share`), with
   joint key `dkgJointPublicKey Q pks = (dkgJointSecret Q secrets) • g`
   (`dkgJointPublicKey_eq_smul`) and combined verification key shares
   (`dkgVerificationKeyShare_eq_smul`, `dkgVerificationKeyShare_lagrange_eq_jointPublicKey`).
2. **Exact `t`-threshold DKG secrecy with one honest dealer:**
   Whenever `h ∈ Q` is an honest dealer sampling `(s_h, r_h)` uniformly over `F × Randomness`, for
   arbitrary adversarial secrets and polynomials for `Q.erase h` and any corrupt party set `T` with
   `T.card ≤ params.threshold`, the joint secret and `T`'s combined shares are jointly uniformly
   distributed over `F × (T → F)` (`dkg_jointSecret_and_corruptShares_uniform`), keeping
   `dkgJointSecret` uniform (`dkg_jointSecret_uniform`) and `T`'s shares independent of any fixed
   joint secret (`dkg_corruptShares_uniform_given_jointSecret`).
3. **Threshold ElGamal encryption, homomorphism, and decryption:**
   Over any `[AddCommGroup M] [Module F M]` (bridged to `PrimeOrderGroupFamily.elGamalEncrypt` and
   `elGamalDecrypt`), `thresholdElGamalEncrypt` satisfies additive ciphertext homomorphism
   (`thresholdElGamalEncrypt_add`), and combining `partialDecrypt` shares from any authorized
   set `s` (`Shamir.authorized params s`) with `Polynomial.lagrangeWeightAtZero` recovers the
   plaintext (`thresholdDecrypt_thresholdElGamalEncrypt`, `dkgThresholdDecrypt_eq`), while
   corrupting a single partial decryption shifts the output by a nonzero multiple of the ephemeral
   ciphertext element (`thresholdDecrypt_corruptShare`, `thresholdDecrypt_corruptShare_ne`).

## References

* T. P. Pedersen, *A Threshold Cryptosystem without a Trusted Party*, EUROCRYPT 1991.
* R. Gennaro, S. Jarecki, H. Krawczyk, T. Rabin, *Secure Distributed Key Generation for
  Discrete-Log Based Cryptosystems*, EUROCRYPT 1999.
* Y. Desmedt, Y. Frankel, *Threshold Cryptosystems*, CRYPTO 1989.
* [A. Shamir, *How to Share a Secret*][Shamir1979].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 22.5.2 (pp. 977–978).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Probability.PMF
open Finset

section JointDKG

variable {F Party Dealer M : Type*} [Field F] [Fintype Party]

/-- Joint DKG secret summed across the qualified dealer set `Q`. -/
def dkgJointSecret (Q : Finset Dealer) (secrets : Dealer → F) : F :=
  ∑ j ∈ Q, secrets j

/-- Joint DKG tail coefficient vector summed across the qualified dealer set `Q`. -/
def dkgJointCoeffs {params : Params F Party} (Q : Finset Dealer)
    (coeffs : Dealer → Randomness params) : Randomness params :=
  ∑ j ∈ Q, coeffs j

/-- Combined Shamir share of party `i` obtained by summing each qualified dealer's share. -/
def dkgCombineShares (Q : Finset Dealer) (shares : Dealer → Party → F) (i : Party) : F :=
  ∑ j ∈ Q, shares j i

/-- Summing `Q` parallel Shamir sharings produces a valid Shamir sharing of `dkgJointSecret` under
`dkgJointCoeffs`. -/
theorem dkgCombineShares_eq_share (params : Params F Party) (Q : Finset Dealer)
    (secrets : Dealer → F) (coeffs : Dealer → Randomness params) (i : Party) :
    dkgCombineShares Q (fun j => share params (coeffs j) (secrets j)) i =
      share params (dkgJointCoeffs Q coeffs) (dkgJointSecret Q secrets) i := by
  simpa only [dkgCombineShares, dkgJointCoeffs, dkgJointSecret] using
    (share_sum Q params coeffs secrets i).symm

/-- Summing the individual dealer sharing polynomials over `Q` yields the joint degree-`≤ t` Shamir
sharing polynomial, whose degree is strictly less than `params.threshold + 1`. -/
theorem dkgJointPolynomial_sum_eq_and_degree_lt (params : Params F Party) (Q : Finset Dealer)
    (secrets : Dealer → F) (coeffs : Dealer → Randomness params) :
    ∑ j ∈ Q, Polynomial.sharingPolynomial (secrets j)
        (Polynomial.tailPolynomial params.threshold (coeffs j)) =
      Polynomial.sharingPolynomial (dkgJointSecret Q secrets)
        (Polynomial.tailPolynomial params.threshold (dkgJointCoeffs Q coeffs)) ∧
      (Polynomial.sharingPolynomial (dkgJointSecret Q secrets)
        (Polynomial.tailPolynomial params.threshold (dkgJointCoeffs Q coeffs))).degree <
        ↑(params.threshold + 1) := by
  have hsum :
      ∑ j ∈ Q, Polynomial.sharingPolynomial (secrets j)
          (Polynomial.tailPolynomial params.threshold (coeffs j)) =
        Polynomial.sharingPolynomial (dkgJointSecret Q secrets)
          (Polynomial.tailPolynomial params.threshold (dkgJointCoeffs Q coeffs)) := by
    induction Q using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty, dkgJointSecret, dkgJointCoeffs]
      simpa only [Polynomial.tailPolynomial_zero] using
        (@Polynomial.sharingPolynomial_zero F _).symm
    | cons a s ha ih =>
      rw [Finset.sum_cons, ih]
      simp only [dkgJointSecret, dkgJointCoeffs, Finset.sum_cons,
        Polynomial.tailPolynomial_add, Polynomial.sharingPolynomial_add]
  exact ⟨hsum, Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ _ _ _⟩

variable [AddCommGroup M] [Module F M]

/-- Public key corresponding to scalar secret `sk` with base generator `g` (written additively).
-/
def dkgPublicKey (g : M) (sk : F) : M :=
  sk • g

/-- Joint public key obtained by combining the qualified dealers' individual public keys. -/
def dkgJointPublicKey (Q : Finset Dealer) (pks : Dealer → M) : M :=
  ∑ j ∈ Q, pks j

/-- Combined public verification key share of party `i` across the qualified dealers `Q`. -/
def dkgVerificationKeyShare (Q : Finset Dealer) (vkShares : Dealer → Party → M) (i : Party) : M :=
  ∑ j ∈ Q, vkShares j i

/-- Combining the qualified dealers' individual public keys `secrets j • g` gives the public key
for `dkgJointSecret Q secrets`. -/
theorem dkgJointPublicKey_eq_smul (Q : Finset Dealer) (secrets : Dealer → F) (g : M) :
    dkgJointPublicKey Q (fun j => dkgPublicKey g (secrets j)) =
      dkgPublicKey g (dkgJointSecret Q secrets) := by
  simp only [dkgJointPublicKey, dkgPublicKey, dkgJointSecret, Finset.sum_smul]

/-- Combining the qualified dealers' public verification key shares at party `i` matches the
public verification key share of party `i`'s combined secret share. -/
theorem dkgVerificationKeyShare_eq_smul (params : Params F Party) (Q : Finset Dealer)
    (secrets : Dealer → F) (coeffs : Dealer → Randomness params) (g : M) (i : Party) :
    dkgVerificationKeyShare Q (fun j p => share params (coeffs j) (secrets j) p • g) i =
      dkgCombineShares Q (fun j => share params (coeffs j) (secrets j)) i • g := by
  simp only [dkgVerificationKeyShare, dkgCombineShares, Finset.sum_smul]

/-- Lagrange interpolation in the exponent across any authorized subset `s` of combined
verification key shares recovers the joint public key `dkgJointPublicKey`. -/
theorem dkgVerificationKeyShare_lagrange_eq_jointPublicKey (params : Params F Party)
    (Q : Finset Dealer) (secrets : Dealer → F) (coeffs : Dealer → Randomness params) (g : M)
    {s : Finset Party} (hs : authorized params s) :
    ∑ i : s,
        Polynomial.lagrangeWeightAtZero (fun i : s => params.point i) i •
          dkgVerificationKeyShare Q (fun j p => share params (coeffs j) (secrets j) p • g) i =
      dkgJointPublicKey Q (fun j => dkgPublicKey g (secrets j)) := by
  rw [dkgJointPublicKey_eq_smul]
  have hcongr :
      (fun i : s =>
          Polynomial.lagrangeWeightAtZero (fun i : s => params.point i) i •
            dkgVerificationKeyShare Q (fun j p => share params (coeffs j) (secrets j) p • g) i) =
        fun i : s =>
          Polynomial.lagrangeWeightAtZero (fun i : s => params.point i) i •
            share params (dkgJointCoeffs Q coeffs) (dkgJointSecret Q secrets) i • g := by
    ext i
    rw [dkgVerificationKeyShare_eq_smul, dkgCombineShares_eq_share]
  rw [hcongr]
  exact sum_lagrangeWeightAtZero_smul_share_smul params (dkgJointCoeffs Q coeffs)
    (dkgJointSecret Q secrets) hs g

end JointDKG

section DKGSecrecy

variable {F Party Dealer : Type*} [Field F] [Fintype F] [Fintype Party] [DecidableEq Party]
  [DecidableEq Dealer]

/-- **Joint DKG `t`-threshold secrecy**: with at least one honest dealer `h ∈ Q` drawing
`(s_h, r_h)` uniformly from `F × Randomness params`, for arbitrary adversarial secrets and
randomness for `Q.erase h` and any corrupt party coalition `T` with `T.card ≤ params.threshold`,
the joint secret and `T`'s combined share vector are jointly uniformly distributed over
`F × (T → F)` (in particular, `T`'s shares are independent of the joint secret). -/
theorem dkg_jointSecret_and_corruptShares_uniform (params : Params F Party) (Q : Finset Dealer)
    {h : Dealer} (hh : h ∈ Q) (advSecrets : Dealer → F)
    (advCoeffs : Dealer → Randomness params) (T : Finset Party)
    (hT : T.card ≤ params.threshold) :
    (uniformOfFintype (F × Randomness params)).map
        (fun p =>
          (dkgJointSecret Q (Function.update advSecrets h p.fst),
           fun i : T =>
             dkgCombineShares Q (fun j =>
               share params (Function.update advCoeffs h p.snd j)
                 (Function.update advSecrets h p.fst j)) i)) =
      uniformOfFintype (F × (T → F)) := by
  let advSecretSum : F := ∑ j ∈ Q.erase h, advSecrets j
  let advShareSum : T → F := fun i =>
    ∑ j ∈ Q.erase h, share params (advCoeffs j) (advSecrets j) i
  have hfn :
      (fun p : F × Randomness params =>
          (dkgJointSecret Q (Function.update advSecrets h p.fst),
           fun i : T =>
             dkgCombineShares Q (fun j =>
               share params (Function.update advCoeffs h p.snd j)
                 (Function.update advSecrets h p.fst j)) i)) =
        fun p => (p.fst + advSecretSum, fun i : T => share params p.snd p.fst i + advShareSum i) :=
    by
    funext p
    refine Prod.ext ?_ (funext fun i => ?_)
    · rw [dkgJointSecret, ← Finset.add_sum_erase Q (Function.update advSecrets h p.fst) hh,
        Function.update_self]
      exact congrArg (p.fst + ·)
        (Finset.sum_congr rfl fun j hj =>
          Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)
    · simp only [dkgCombineShares]
      rw [← Finset.add_sum_erase Q (fun j => share params (Function.update advCoeffs h p.snd j)
        (Function.update advSecrets h p.fst j) i.val) hh,
        Function.update_self, Function.update_self]
      refine congrArg (share params p.snd p.fst i.val + ·)
        (Finset.sum_congr rfl fun j hj => ?_)
      have hjh : j ≠ h := Finset.ne_of_mem_erase hj
      rw [Function.update_of_ne hjh, Function.update_of_ne hjh]
  rw [hfn, ← uniformOfFintype_prod, PMF.map_bind]
  have hinner (s : F) :
      ((uniformOfFintype (Randomness params)).map (fun b => (s, b))).map
          (fun p =>
            (p.fst + advSecretSum, fun i : T => share params p.snd p.fst i + advShareSum i)) =
        (uniformOfFintype (T → F)).map (fun σ => (s + advSecretSum, σ)) := by
    rw [PMF.map_comp]
    have hcomp :
        (fun r : Randomness params =>
            (s + advSecretSum, fun i : T => share params r s i + advShareSum i)) =
          (fun σ : T → F => (s + advSecretSum, σ)) ∘
            ((Equiv.addRight advShareSum) ∘ fun r (i : T) => share params r s i) := rfl
    change (uniformOfFintype (Randomness params)).map
        (fun r : Randomness params =>
          (s + advSecretSum, fun i : T => share params r s i + advShareSum i)) = _
    rw [hcomp, ← PMF.map_comp, ← PMF.map_comp,
      uniformOfFintype_map_restrict_share params T hT s,
      uniformOfFintype_map_equiv]
  simp_rw [hinner]
  have houter :
      ((uniformOfFintype F).bind fun s =>
          (uniformOfFintype (T → F)).map fun σ => (s + advSecretSum, σ)) =
        ((uniformOfFintype F).map (Equiv.addRight advSecretSum)).bind fun s' =>
          (uniformOfFintype (T → F)).map fun σ => (s', σ) := by
    rw [PMF.bind_map]
    rfl
  rw [houter, uniformOfFintype_map_equiv, uniformOfFintype_prod]

/-- Marginal distribution of `dkgJointSecret` is uniform over `F` whenever at least one
qualified dealer `h ∈ Q` chooses its secret uniformly at random. -/
theorem dkg_jointSecret_uniform (Q : Finset Dealer) {h : Dealer}
    (hh : h ∈ Q) (advSecrets : Dealer → F) :
    (uniformOfFintype F).map (fun s => dkgJointSecret Q (Function.update advSecrets h s)) =
      uniformOfFintype F := by
  let advSecretSum : F := ∑ j ∈ Q.erase h, advSecrets j
  have hfn :
      (fun s => dkgJointSecret Q (Function.update advSecrets h s)) =
        Equiv.addRight advSecretSum := by
    ext s
    rw [dkgJointSecret, ← Finset.add_sum_erase Q (Function.update advSecrets h s) hh,
      Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [hfn, uniformOfFintype_map_equiv]

/-- For any fixed target joint secret `sk₀` and any adversarial dealer inputs/polynomials on
`Q.erase h`, setting the honest dealer's secret to `sk₀ - ∑ j ∈ Q.erase h, advSecrets j` makes
the combined shares of any unauthorized coalition `T` (`T.card ≤ params.threshold`) uniformly
distributed over `T → F`, strictly independent of `sk₀`. -/
theorem dkg_corruptShares_uniform_given_jointSecret (params : Params F Party) (Q : Finset Dealer)
    {h : Dealer} (hh : h ∈ Q) (sk₀ : F) (advSecrets : Dealer → F)
    (advCoeffs : Dealer → Randomness params) (T : Finset Party)
    (hT : T.card ≤ params.threshold) :
    let sHonest : F := sk₀ - ∑ j ∈ Q.erase h, advSecrets j
    dkgJointSecret Q (Function.update advSecrets h sHonest) = sk₀ ∧
      (uniformOfFintype (Randomness params)).map
          (fun r (i : T) =>
            dkgCombineShares Q (fun j =>
              share params (Function.update advCoeffs h r j)
                (Function.update advSecrets h sHonest j)) i) =
        uniformOfFintype (T → F) := by
  intro sHonest
  refine ⟨?_, ?_⟩
  · rw [dkgJointSecret, ← Finset.add_sum_erase Q (Function.update advSecrets h sHonest) hh,
      Function.update_self]
    have hrest :
        ∑ j ∈ Q.erase h, Function.update advSecrets h sHonest j = ∑ j ∈ Q.erase h, advSecrets j :=
      Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    rw [hrest, sub_add_cancel]
  · let advShareSum : T → F := fun i =>
      ∑ j ∈ Q.erase h, share params (advCoeffs j) (advSecrets j) i
    have hfn :
        (fun r (i : T) =>
            dkgCombineShares Q (fun j =>
              share params (Function.update advCoeffs h r j)
                (Function.update advSecrets h sHonest j)) i) =
          (Equiv.addRight advShareSum) ∘ fun r (i : T) => share params r sHonest i := by
      ext r i
      rw [Function.comp_apply, Equiv.coe_addRight, dkgCombineShares,
        ← Finset.add_sum_erase Q _ hh, Function.update_self, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjh : j ≠ h := Finset.ne_of_mem_erase hj
      rw [Function.update_of_ne hjh, Function.update_of_ne hjh]
    rw [hfn, ← PMF.map_comp, uniformOfFintype_map_restrict_share params T hT sHonest,
      uniformOfFintype_map_equiv]

end DKGSecrecy

section ThresholdElGamal

variable {F Party Dealer M : Type*} [Field F] [Fintype Party]
  [AddCommGroup M] [Module F M]

/-- Algebraic ElGamal encryption of `m : M` under public key `pk` and generator `g` with
randomness `r : F` (written additively on `M`). -/
def thresholdElGamalEncrypt (g pk m : M) (r : F) : M × M :=
  (r • g, r • pk + m)

/-- Party `i`'s partial ElGamal decryption share `sk_i • c₁` on ciphertext `ct = (c₁, c₂)`. -/
def partialDecrypt (skShare : F) (ct : M × M) : M :=
  skShare • ct.fst

/-- Combine partial decryption shares over an authorized coalition `s` using Shamir Lagrange
interpolation weights at `0` ("interpolation in the exponent"). -/
noncomputable def combineDecryptions (params : Params F Party) (s : Finset Party)
    (d : Party → M) : M :=
  ∑ i : s, Polynomial.lagrangeWeightAtZero (fun i : s => params.point i) i • d i

/-- Threshold ElGamal decryption from a coalition `s` of partial decryptions `d`. -/
noncomputable def thresholdDecrypt (params : Params F Party) (s : Finset Party) (d : Party → M)
    (ct : M × M) : M :=
  ct.snd - combineDecryptions params s d

/-- **Threshold ElGamal decryption correctness**: for any authorized coalition `s`
(`authorized params s`), combining partial decryptions of Shamir shares of `sk` recovers `m`. -/
theorem thresholdDecrypt_thresholdElGamalEncrypt (params : Params F Party)
    (r : Randomness params) (sk : F) (g m : M) (β : F) {s : Finset Party}
    (hs : authorized params s) :
    let ct := thresholdElGamalEncrypt g (dkgPublicKey g sk) m β
    thresholdDecrypt params s (fun i => partialDecrypt (share params r sk i) ct) ct = m := by
  intro ct
  have hcomb :
      combineDecryptions params s (fun i => partialDecrypt (share params r sk i) ct) =
        sk • ct.fst := by
    simp only [combineDecryptions, partialDecrypt]
    exact sum_lagrangeWeightAtZero_smul_share_smul params r sk hs ct.fst
  rw [thresholdDecrypt, hcomb]
  simp only [ct, thresholdElGamalEncrypt, dkgPublicKey, smul_smul, mul_comm sk β,
    add_sub_cancel_left]

/-- **End-to-end Joint DKG + Threshold ElGamal correctness**: encrypting under the DKG joint public
key `dkgJointPublicKey Q (fun j => dkgPublicKey g (secrets j))` and decrypting with any authorized
coalition `s` of partial decryptions over `dkgCombineShares` recovers `m`. -/
theorem dkgThresholdDecrypt_eq (params : Params F Party) (Q : Finset Dealer)
    (secrets : Dealer → F) (coeffs : Dealer → Randomness params) (g m : M) (β : F)
    {s : Finset Party} (hs : authorized params s) :
    let pk := dkgJointPublicKey Q (fun j => dkgPublicKey g (secrets j))
    let skShares := dkgCombineShares Q (fun j => share params (coeffs j) (secrets j))
    let ct := thresholdElGamalEncrypt g pk m β
    thresholdDecrypt params s (fun i => partialDecrypt (skShares i) ct) ct = m := by
  intro pk skShares ct
  have hpk : pk = dkgPublicKey g (dkgJointSecret Q secrets) :=
    dkgJointPublicKey_eq_smul Q secrets g
  have hsk : skShares = share params (dkgJointCoeffs Q coeffs) (dkgJointSecret Q secrets) := by
    ext i
    exact dkgCombineShares_eq_share params Q secrets coeffs i
  simp only [ct, hpk, hsk]
  exact thresholdDecrypt_thresholdElGamalEncrypt params (dkgJointCoeffs Q coeffs)
    (dkgJointSecret Q secrets) g m β hs

/-- **Additive ciphertext homomorphism** of threshold ElGamal encryption. -/
theorem thresholdElGamalEncrypt_add (g pk m₁ m₂ : M) (β₁ β₂ : F) :
    thresholdElGamalEncrypt g pk m₁ β₁ + thresholdElGamalEncrypt g pk m₂ β₂ =
      thresholdElGamalEncrypt g pk (m₁ + m₂) (β₁ + β₂) := by
  simp only [thresholdElGamalEncrypt, Prod.mk_add_mk, add_smul]
  exact Prod.ext rfl (add_add_add_comm _ _ _ _)

/-- Partial decryptions are additive in the ciphertext. -/
theorem partialDecrypt_add (skShare : F) (ct₁ ct₂ : M × M) :
    partialDecrypt skShare (ct₁ + ct₂) =
      partialDecrypt skShare ct₁ + partialDecrypt skShare ct₂ := by
  simp only [partialDecrypt, Prod.fst_add, smul_add]

/-- Threshold ElGamal decryption is homomorphic across componentwise ciphertext addition. -/
theorem thresholdDecrypt_add (params : Params F Party) (s : Finset Party)
    (skShares : Party → F) (ct₁ ct₂ : M × M) :
    thresholdDecrypt params s (fun i => partialDecrypt (skShares i) (ct₁ + ct₂)) (ct₁ + ct₂) =
      thresholdDecrypt params s (fun i => partialDecrypt (skShares i) ct₁) ct₁ +
        thresholdDecrypt params s (fun i => partialDecrypt (skShares i) ct₂) ct₂ := by
  have hcomb :
      combineDecryptions params s (fun i => partialDecrypt (skShares i) (ct₁ + ct₂)) =
        combineDecryptions params s (fun i => partialDecrypt (skShares i) ct₁) +
          combineDecryptions params s (fun i => partialDecrypt (skShares i) ct₂) := by
    simp only [combineDecryptions, partialDecrypt_add, smul_add, Finset.sum_add_distrib]
  simp only [thresholdDecrypt, Prod.snd_add, hcomb]
  exact add_sub_add_comm _ _ _ _

/-- **Single-share decryption corruption shift**: if party `i₀ : s` submits a partial decryption
shifted by `δ • ct.fst` while all other coalition members submit honest partial decryptions,
`thresholdDecrypt` shifts the decrypted message by `-(w₀ * δ) • ct.fst`. -/
theorem thresholdDecrypt_corruptShare [DecidableEq Party] (params : Params F Party)
    (r : Randomness params) (sk : F) (g m : M) (β δ : F) {s : Finset Party}
    (hs : authorized params s) (i₀ : s) :
    let ct := thresholdElGamalEncrypt g (dkgPublicKey g sk) m β
    let honest := fun i : Party => partialDecrypt (share params r sk i) ct
    let w₀ := Polynomial.lagrangeWeightAtZero (fun j : s => params.point j) i₀
    thresholdDecrypt params s (Function.update honest i₀.val (honest i₀.val + δ • ct.fst)) ct =
      m - (w₀ * δ) • ct.fst := by
  intro ct honest w₀
  have hcomb :
      combineDecryptions params s (Function.update honest i₀.val (honest i₀.val + δ • ct.fst)) =
        combineDecryptions params s honest + (w₀ * δ) • ct.fst := by
    simp only [combineDecryptions]
    have hterm : ∀ i : s,
        Polynomial.lagrangeWeightAtZero (fun j : s => params.point j) i •
            Function.update honest i₀.val (honest i₀.val + δ • ct.fst) i =
          Polynomial.lagrangeWeightAtZero (fun j : s => params.point j) i • honest i +
            if i = i₀ then w₀ • (δ • ct.fst) else 0 := by
      intro i
      by_cases hii : i = i₀
      · subst hii
        simp only [Function.update_self, smul_add, ↓reduceIte, w₀]
      · have hi_ne : i.val ≠ i₀.val := fun h => hii (Subtype.ext h)
        simp only [Function.update_of_ne hi_ne, hii, ↓reduceIte, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_smul]
  rw [thresholdDecrypt, hcomb, sub_add_eq_sub_sub]
  have hcorr : ct.snd - combineDecryptions params s honest = m :=
    thresholdDecrypt_thresholdElGamalEncrypt params r sk g m β hs
  rw [hcorr]

/-- **Corrupted partial decryption breaks correctness**: if `δ ≠ 0` and scalar multiplication on
`ct.fst` has trivial kernel (`∀ c : F, c • ct.fst = 0 → c = 0`), then corrupting `i₀`'s partial
decryption by `δ • ct.fst` produces a result strictly different from `m`. -/
theorem thresholdDecrypt_corruptShare_ne [DecidableEq Party] (params : Params F Party)
    (r : Randomness params) (sk : F) (g m : M) (β δ : F) (hδ : δ ≠ 0) {s : Finset Party}
    (hs : authorized params s) (i₀ : s)
    (hfaith :
      ∀ c : F, c • (thresholdElGamalEncrypt g (dkgPublicKey g sk) m β).fst = 0 → c = 0) :
    let ct := thresholdElGamalEncrypt g (dkgPublicKey g sk) m β
    let honest := fun i : Party => partialDecrypt (share params r sk i) ct
    thresholdDecrypt params s
      (Function.update honest i₀.val (honest i₀.val + δ • ct.fst)) ct ≠ m := by
  intro ct honest hEq
  dsimp only [ct, honest] at hEq
  rw [thresholdDecrypt_corruptShare params r sk g m β δ hs i₀] at hEq
  have hzero :
      (Polynomial.lagrangeWeightAtZero (fun j : s => params.point j) i₀ * δ) • ct.fst = 0 :=
    sub_eq_self.mp hEq
  have hscalar := hfaith _ hzero
  rcases mul_eq_zero.mp hscalar with hlam | hδ0
  · exact Polynomial.lagrangeWeightAtZero_ne_zero
      (fun a b hab => Subtype.ext (params.point_injective hab))
      (fun j => params.point_nonzero j.val) i₀ hlam
  · exact hδ hδ0

end ThresholdElGamal

section PrimeOrderGroupBridge

open Cslib.Crypto

/-- Over any `PrimeOrderGroupFamily F` and group description `d`, `thresholdElGamalEncrypt` at
`F.generator d` coincides definitionally with `F.elGamalEncrypt d`. -/
theorem thresholdElGamalEncrypt_eq_elGamalEncrypt (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pk m : F.Carrier d) (β : ZMod (F.order d)) :
    thresholdElGamalEncrypt (F.generator d) pk m β = F.elGamalEncrypt d pk m β :=
  rfl

/-- Over any `PrimeOrderGroupFamily F` and group description `d`, threshold ElGamal decryption of
authorized partial decryptions agrees with `F.elGamalDecrypt d sk ct`. -/
theorem thresholdDecrypt_eq_elGamalDecrypt (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type*} [Fintype Party]
    (params : Params (ZMod (F.order d)) Party) (r : Randomness params)
    (sk : ZMod (F.order d)) (ct : F.Carrier d × F.Carrier d)
    {s : Finset Party} (hs : authorized params s) :
    thresholdDecrypt params s (fun i => partialDecrypt (share params r sk i) ct) ct =
      F.elGamalDecrypt d sk ct := by
  have : Fact (Nat.Prime (F.order d)) := ⟨F.prime_order d⟩
  have hcomb :
      combineDecryptions params s (fun i => partialDecrypt (share params r sk i) ct) =
        sk • ct.fst := by
    simp only [combineDecryptions, partialDecrypt]
    exact sum_lagrangeWeightAtZero_smul_share_smul params r sk hs ct.fst
  rw [thresholdDecrypt, hcomb]
  rfl

end PrimeOrderGroupBridge

end Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal
