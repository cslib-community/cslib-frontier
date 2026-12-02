/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
import CslibFrontier.Probability.Uniform

/-!
# Multi-Dealer Shamir Sum-Combination, Share Secrecy, and Threshold ElGamal Decryption

This module formalizes algebraic multi-dealer Shamir sum-combination, static non-rushing
commitment-free share secrecy, and algebraic threshold ElGamal decryption, homomorphism, and
single-share corruption shift over Shamir secret sharing
(`Cslib.Crypto.Protocols.SecretSharing.Shamir`) and `Cslib.Crypto.PrimeOrderGroupFamily`:

1. **Multi-dealer Shamir combination and exponent interpolation
   (`lagrangeWeightAtZero_sum_share_smul`)**: summing degree-`t` Shamir sharings across a dealer
   set `Q : Finset Dealer` gives a Shamir sharing of `∑ j ∈ Q, secrets j`, and Lagrange
   interpolation in the exponent over any authorized coalition `s` recovers `(∑ j ∈ Q, secrets j) •
   g`.
2. **Static commitment-free `t`-threshold secrecy (`dkg_jointSecret_and_corruptShares_uniform`,
   `dkg_corruptShares_uniform_given_jointSecret`)**: when `Q` and adversarial dealer inputs on
   `Q.erase h` are fixed in advance and dealer `h ∈ Q` samples `(s_h, r_h)` uniformly from
   `F × Randomness params`, the joint secret and any unauthorized coalition `T`'s combined shares
   (`T.card ≤ params.threshold`) are jointly uniform over `F × (T → F)`, and choosing `s_h` to hit
   any fixed target secret keeps `T`'s shares uniformly distributed.
3. **Threshold ElGamal decryption and corruption shift (`partialDecrypt`, `combineDecryptions`,
   `thresholdDecrypt`)**: Lagrange combination of authorized partial decryptions recovers `m` from
   `(β • g, β • (sk • g) + m)` (`thresholdDecrypt_smul`, `thresholdDecrypt_sum_shares`) and
   agrees with `PrimeOrderGroupFamily.elGamalDecrypt` (`thresholdDecrypt_eq_elGamalDecrypt`);
   partial/threshold decryption is additive in the ciphertext (`partialDecrypt_add`,
   `thresholdDecrypt_add`), while shifting a single share `i₀`'s partial decryption by `δ • ct.fst`
   shifts the output by `-(w₀ * δ) • ct.fst` (`thresholdDecrypt_corruptShare`,
   `thresholdDecrypt_corruptShare_ne`).

## Scope

* Algebraic and exact-`PMF` core toward #5684. The following protocol components are out of scope:
  Feldman/Pedersen polynomial commitments and share verification, complaint and qualification
  rounds, rushing or adaptive adversaries (dealer set `Q` and adversarial dealer inputs are fixed
  before `h`'s draw and no public keys or commitments appear in the secrecy view), verifiable
  partial decryptions (e.g., Chaum–Pedersen DLEQ proofs; `thresholdDecrypt_corruptShare_ne` models
  output shift rather than corruption detection), computational IND-CPA/CCA security, and
  simulation-based DKG security.
* Historical context in plain prose without section, page, or theorem locators: Desmedt and Frankel
  (CRYPTO 1989), Pedersen (EUROCRYPT 1991), and Gennaro–Jarecki–Krawczyk–Rabin (EUROCRYPT 1999).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.partialDecrypt`: partial ElGamal
  decryption share `skShare • ct.fst`.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.combineDecryptions`: Lagrange-at-zero
  combination of partial decryption shares across an authorized coalition.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.thresholdDecrypt`: threshold ElGamal
  decryption `ct.snd - combineDecryptions params s d`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.lagrangeWeightAtZero_sum_share_smul`:
  exponent-domain Lagrange interpolation across combined multi-dealer verification key shares.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.dkg_jointSecret_and_corruptShares_uniform`
  and
`Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.dkg_corruptShares_uniform_given_jointSecret`:
  static commitment-free `t`-threshold secrecy and share programming with one honest dealer.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.thresholdDecrypt_smul`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.thresholdDecrypt_sum_shares`:
  single- and multi-dealer threshold ElGamal decryption correctness.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.partialDecrypt_add`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.thresholdDecrypt_add`: additive
  ciphertext homomorphism of partial and threshold decryption.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.thresholdDecrypt_corruptShare`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.thresholdDecrypt_corruptShare_ne`:
  output-shift identity and non-equality under single-share additive corruption.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.thresholdDecrypt_eq_elGamalDecrypt`:
  agreement with `PrimeOrderGroupFamily.elGamalDecrypt`.

## References

* [A. Shamir, *How to Share a Secret*][Shamir1979].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023].
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Probability.PMF
open Finset

section MultiDealerShamir

variable {F Party Dealer M : Type*} [Field F] [Fintype Party] [AddCommGroup M] [Module F M]

/-- Lagrange interpolation in the exponent across any authorized coalition `s` of summed
multi-dealer verification key shares recovers `(∑ j ∈ Q, secrets j) • g`. -/
theorem lagrangeWeightAtZero_sum_share_smul (params : Params F Party)
    (Q : Finset Dealer) (secrets : Dealer → F) (coeffs : Dealer → Randomness params) (g : M)
    {s : Finset Party} (hs : authorized params s) :
    ∑ i : s,
        Polynomial.lagrangeWeightAtZero (fun i : s => params.point i) i •
          ∑ j ∈ Q, share params (coeffs j) (secrets j) i • g =
      (∑ j ∈ Q, secrets j) • g := by
  simp only [← Finset.sum_smul, ← share_sum]
  exact sum_lagrangeWeightAtZero_smul_share_smul params (∑ j ∈ Q, coeffs j)
    (∑ j ∈ Q, secrets j) hs g

end MultiDealerShamir

section ShareSecrecy

variable {F Party Dealer : Type*} [Field F] [Fintype F] [Fintype Party] [DecidableEq Party]
  [DecidableEq Dealer]

private theorem map_sum_restrict_share (params : Params F Party) (Q : Finset Dealer)
    {h : Dealer} (hh : h ∈ Q) (s : F) (advSecrets : Dealer → F)
    (advCoeffs : Dealer → Randomness params) (T : Finset Party)
    (hT : T.card ≤ params.threshold) :
    (uniformOfFintype (Randomness params)).map
        (fun r (i : T) =>
          ∑ j ∈ Q,
            share params (Function.update advCoeffs h r j)
              (Function.update advSecrets h s j) i) =
      uniformOfFintype (T → F) := by
  let advShareSum : T → F := fun i =>
    ∑ j ∈ Q.erase h, share params (advCoeffs j) (advSecrets j) i
  have hfn :
      (fun r (i : T) =>
          ∑ j ∈ Q,
            share params (Function.update advCoeffs h r j)
              (Function.update advSecrets h s j) i) =
        (Equiv.addRight advShareSum) ∘ fun r (i : T) => share params r s i := by
    ext r i
    rw [Function.comp_apply, Equiv.coe_addRight, ← share_sum, Finset.sum_update_of_mem hh,
      Finset.sdiff_singleton_eq_erase, Finset.sum_update_of_mem hh,
      Finset.sdiff_singleton_eq_erase, share_add, share_sum]
    rfl
  rw [hfn, ← PMF.map_comp, uniformOfFintype_map_restrict_share params T hT s,
    uniformOfFintype_map_equiv]

/-- **Static commitment-free `t`-threshold secrecy**: for fixed `Q`, fixed adversarial inputs on
`Q.erase h`, and any corrupt coalition `T` with `T.card ≤ params.threshold`, drawing `(s_h, r_h)`
uniformly from `F × Randomness params` makes `(∑ j ∈ Q, s_j, T-combined shares)` jointly uniform
over `F × (T → F)` (in particular, `T`'s shares are independent of the joint secret; no public
keys or commitments are included in the view). -/
theorem dkg_jointSecret_and_corruptShares_uniform (params : Params F Party) (Q : Finset Dealer)
    {h : Dealer} (hh : h ∈ Q) (advSecrets : Dealer → F)
    (advCoeffs : Dealer → Randomness params) (T : Finset Party)
    (hT : T.card ≤ params.threshold) :
    (uniformOfFintype (F × Randomness params)).map
        (fun p =>
          (∑ j ∈ Q, Function.update advSecrets h p.fst j,
           fun i : T =>
             ∑ j ∈ Q,
               share params (Function.update advCoeffs h p.snd j)
                 (Function.update advSecrets h p.fst j) i)) =
      uniformOfFintype (F × (T → F)) := by
  let advSecretSum : F := ∑ j ∈ Q.erase h, advSecrets j
  have hsec (s : F) :
      ∑ j ∈ Q, Function.update advSecrets h s j = s + advSecretSum := by
    rw [Finset.sum_update_of_mem hh, Finset.sdiff_singleton_eq_erase]
  rw [← uniformOfFintype_prod, PMF.map_bind]
  have hinner (s : F) :
      ((uniformOfFintype (Randomness params)).map (fun b => (s, b))).map
          (fun p =>
            (∑ j ∈ Q, Function.update advSecrets h p.fst j,
             fun i : T =>
               ∑ j ∈ Q,
                 share params (Function.update advCoeffs h p.snd j)
                   (Function.update advSecrets h p.fst j) i)) =
        (uniformOfFintype (T → F)).map (fun σ => (s + advSecretSum, σ)) := by
    rw [PMF.map_comp]
    have hcomp :
        ((fun p : F × Randomness params =>
            (∑ j ∈ Q, Function.update advSecrets h p.fst j,
             fun i : T =>
               ∑ j ∈ Q,
                 share params (Function.update advCoeffs h p.snd j)
                   (Function.update advSecrets h p.fst j) i)) ∘ fun b => (s, b)) =
          (fun σ : T → F => (s + advSecretSum, σ)) ∘
            (fun r (i : T) =>
              ∑ j ∈ Q,
                share params (Function.update advCoeffs h r j)
                  (Function.update advSecrets h s j) i) := by
      funext r
      simp only [Function.comp_apply, hsec s]
    rw [hcomp, ← PMF.map_comp, map_sum_restrict_share params Q hh s advSecrets advCoeffs T hT]
  simp_rw [hinner]
  rw [uniformOfFintype_bind_add_right advSecretSum
      (fun s' => (uniformOfFintype (T → F)).map fun σ => (s', σ)),
    uniformOfFintype_prod]

/-- **Static commitment-free share programming**: for any fixed target joint secret `sk₀` and
fixed adversarial dealer inputs on `Q.erase h`, setting dealer `h`'s secret to
`sk₀ - ∑ j ∈ Q.erase h, advSecrets j` hits joint secret `sk₀` while keeping any unauthorized
coalition `T`'s combined shares (`T.card ≤ params.threshold`) uniform over `T → F`. -/
theorem dkg_corruptShares_uniform_given_jointSecret (params : Params F Party) (Q : Finset Dealer)
    {h : Dealer} (hh : h ∈ Q) (sk₀ : F) (advSecrets : Dealer → F)
    (advCoeffs : Dealer → Randomness params) (T : Finset Party)
    (hT : T.card ≤ params.threshold) :
    let sHonest : F := sk₀ - ∑ j ∈ Q.erase h, advSecrets j
    (∑ j ∈ Q, Function.update advSecrets h sHonest j) = sk₀ ∧
      (uniformOfFintype (Randomness params)).map
          (fun r (i : T) =>
            ∑ j ∈ Q,
              share params (Function.update advCoeffs h r j)
                (Function.update advSecrets h sHonest j) i) =
        uniformOfFintype (T → F) := by
  intro sHonest
  refine ⟨?_, map_sum_restrict_share params Q hh sHonest advSecrets advCoeffs T hT⟩
  rw [Finset.sum_update_of_mem hh, Finset.sdiff_singleton_eq_erase, sub_add_cancel]

end ShareSecrecy

section ThresholdElGamal

variable {F Party Dealer M : Type*} [Field F] [Fintype Party]
  [AddCommGroup M] [Module F M]

/-- Party `i`'s partial ElGamal decryption share `skShare • ct.fst` on ciphertext
`ct = (c₁, c₂)`. -/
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

private theorem combineDecryptions_partialDecrypt_share (params : Params F Party)
    (r : Randomness params) (sk : F) (ct : M × M) {s : Finset Party} (hs : authorized params s) :
    combineDecryptions params s (fun i => partialDecrypt (share params r sk i) ct) =
      sk • ct.fst := by
  simp only [combineDecryptions, partialDecrypt]
  exact sum_lagrangeWeightAtZero_smul_share_smul params r sk hs ct.fst

/-- **Threshold ElGamal decryption correctness**: for any authorized coalition `s`
(`authorized params s`), combining partial decryptions of Shamir shares of `sk` recovers `m`
from `(β • g, β • (sk • g) + m)`. -/
theorem thresholdDecrypt_smul (params : Params F Party)
    (r : Randomness params) (sk : F) (g m : M) (β : F) {s : Finset Party}
    (hs : authorized params s) :
    let ct : M × M := (β • g, β • (sk • g) + m)
    thresholdDecrypt params s (fun i => partialDecrypt (share params r sk i) ct) ct = m := by
  intro ct
  rw [thresholdDecrypt, combineDecryptions_partialDecrypt_share params r sk ct hs]
  simp only [ct, smul_smul, mul_comm sk β, add_sub_cancel_left]

/-- **Multi-dealer threshold ElGamal correctness**: encrypting under `(∑ j ∈ Q, secrets j) • g`
and decrypting with any authorized coalition `s` of summed Shamir partial decryptions recovers
`m`. -/
theorem thresholdDecrypt_sum_shares (params : Params F Party) (Q : Finset Dealer)
    (secrets : Dealer → F) (coeffs : Dealer → Randomness params) (g m : M) (β : F)
    {s : Finset Party} (hs : authorized params s) :
    let pk := (∑ j ∈ Q, secrets j) • g
    let skShares := fun i => ∑ j ∈ Q, share params (coeffs j) (secrets j) i
    let ct : M × M := (β • g, β • pk + m)
    thresholdDecrypt params s (fun i => partialDecrypt (skShares i) ct) ct = m := by
  intro pk skShares ct
  have hsk : skShares = share params (∑ j ∈ Q, coeffs j) (∑ j ∈ Q, secrets j) := by
    ext i
    exact (share_sum Q params coeffs secrets i).symm
  simp only [ct, pk, hsk]
  exact thresholdDecrypt_smul params (∑ j ∈ Q, coeffs j) (∑ j ∈ Q, secrets j) g m β hs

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

private theorem combineDecryptions_update_add [DecidableEq Party] (params : Params F Party)
    (s : Finset Party) (d : Party → M) (i₀ : s) (x : M) :
    combineDecryptions params s (Function.update d i₀.val (d i₀.val + x)) =
      combineDecryptions params s d +
        Polynomial.lagrangeWeightAtZero (fun j : s => params.point j) i₀ • x := by
  have hterm : ∀ i : s,
      Polynomial.lagrangeWeightAtZero (fun j : s => params.point j) i •
          Function.update d i₀.val (d i₀.val + x) i =
        Polynomial.lagrangeWeightAtZero (fun j : s => params.point j) i • d i +
          if i = i₀ then
            Polynomial.lagrangeWeightAtZero (fun j : s => params.point j) i₀ • x
          else 0 := by
    intro i
    by_cases hii : i = i₀
    · subst hii
      simp only [Function.update_self, smul_add, ↓reduceIte]
    · simp only [Function.update_of_ne (fun h => hii (Subtype.ext h)), hii, ↓reduceIte, add_zero]
  simp only [combineDecryptions, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- **Single-share decryption corruption shift**: if party `i₀ : s` submits a partial decryption
shifted by `δ • ct.fst` while all other coalition members submit honest partial decryptions,
`thresholdDecrypt` shifts the decrypted message by `-(w₀ * δ) • ct.fst`. -/
theorem thresholdDecrypt_corruptShare [DecidableEq Party] (params : Params F Party)
    (r : Randomness params) (sk : F) (g m : M) (β δ : F) {s : Finset Party}
    (hs : authorized params s) (i₀ : s) :
    let ct : M × M := (β • g, β • (sk • g) + m)
    let honest := fun i : Party => partialDecrypt (share params r sk i) ct
    let w₀ := Polynomial.lagrangeWeightAtZero (fun j : s => params.point j) i₀
    thresholdDecrypt params s (Function.update honest i₀.val (honest i₀.val + δ • ct.fst)) ct =
      m - (w₀ * δ) • ct.fst := by
  intro ct honest w₀
  rw [thresholdDecrypt, combineDecryptions_update_add, smul_smul, sub_add_eq_sub_sub]
  have hhonest : thresholdDecrypt params s honest ct = m :=
    thresholdDecrypt_smul params r sk g m β hs
  change thresholdDecrypt params s honest ct - (w₀ * δ) • ct.fst = _
  rw [hhonest]

/-- **Corrupted partial decryption shifts output away from `m`**: if `δ ≠ 0`, `β ≠ 0`, and
`g ≠ 0` over `[Field F] [Module F M]`, then corrupting `i₀`'s partial decryption by `δ • ct.fst`
yields a result strictly different from `m`. -/
theorem thresholdDecrypt_corruptShare_ne [DecidableEq Party] (params : Params F Party)
    (r : Randomness params) (sk : F) (g m : M) (β δ : F)
    (hδ : δ ≠ 0) (hβ : β ≠ 0) (hg : g ≠ 0) {s : Finset Party}
    (hs : authorized params s) (i₀ : s) :
    let ct : M × M := (β • g, β • (sk • g) + m)
    let honest := fun i : Party => partialDecrypt (share params r sk i) ct
    thresholdDecrypt params s
      (Function.update honest i₀.val (honest i₀.val + δ • ct.fst)) ct ≠ m := by
  intro ct honest hEq
  dsimp only [ct, honest] at hEq
  rw [thresholdDecrypt_corruptShare params r sk g m β δ hs i₀] at hEq
  have hzero :
      (Polynomial.lagrangeWeightAtZero (fun j : s => params.point j) i₀ * δ) •
        (β • g) = 0 :=
    sub_eq_self.mp hEq
  rcases mul_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right (smul_ne_zero hβ hg)) with
    hlam | hδ0
  · exact Polynomial.lagrangeWeightAtZero_ne_zero
      (fun a b hab => Subtype.ext (params.point_injective hab))
      (fun j => params.point_nonzero j.val) i₀ hlam
  · exact hδ hδ0

end ThresholdElGamal

section PrimeOrderGroupBridge

open Cslib.Crypto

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
  rw [thresholdDecrypt, combineDecryptions_partialDecrypt_share params r sk ct hs]
  rfl

end PrimeOrderGroupBridge

end Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal
