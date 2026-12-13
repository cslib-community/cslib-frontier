/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation
public import CslibFrontier.Crypto.Protocols.SecretSharing.ThresholdElGamal
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level Threshold ElGamal Scheme, Efficiency Certificates, and Algebraic Bridges

This module defines word-level encodings, uniform polynomial-time / strict-PPT algorithms, and
exact algebraic bridges for `(t, n)` threshold ElGamal public-key encryption and decryption over any
`DecodablePrimeOrderGroupFamily`, connecting
`CslibFrontier/Crypto/Protocols/SecretSharing/ThresholdElGamal.lean`,
`CslibFrontier/Crypto/Computational/ElGamal.lean`, and
`CslibFrontier/Crypto/Computational/DiscreteLog/Interpolation.lean`:

1. **Structures and `enc_structure` word layouts:**
   `ThresholdParams` (`encThresholdParams`, unary threshold and party count), `PartyShare`
   (`encPartyShare`), `PublicKey` (`encPublicKey`), `KeyBundle` (`encKeyBundle`), `Ciphertext`
   (`encCiphertext`), and `DecryptionShare` (`encDecryptionShare`).
2. **Word-level threshold algorithms and uniform strict-PPT / polytime certificates:**
   - Shamir polynomial evaluation `evalPolyMod` (`computableInPolyTime_evalPolyMod`),
   - Shamir key-share and verification-key dealing `dealKeySharesWord` and probabilistic key
     generation `thresholdKeyGenWord` (`computableInPolyTime_dealKeySharesWord`,
     `isPPTOn_thresholdKeyGenWord`),
   - Homomorphic ciphertext addition `addCiphertextWord` (`computableInPolyTime_addCiphertextWord`),
   - Partial decryption `partialDecryptWord` (`computableInPolyTime_partialDecryptWord`),
   - Sanitized Lagrange-at-zero combination `combineDecryptionsWord` and threshold decryption
     `thresholdDecryptWord` (`computableInPolyTime_combineDecryptionsWord`,
     `computableInPolyTime_thresholdDecryptWord`).
3. **Exact correctness and homomorphism bridges:**
   `thresholdDecryptWord_eq_thresholdDecrypt`, `thresholdDecryptWord_smul`,
   `thresholdDecryptWord_sum_shares`, `partialDecryptWord_add`, `thresholdDecryptWord_add`, and
   `thresholdDecryptWord_eq_elGamalDecrypt`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 11.5 (p. 445, Exercise 11.5, p. 459), 22.1.1 (Lemma 22.1
  and Corollary 22.2, pp. 928–929), and 22.5.2 (pp. 977–978).
* [A. Shamir, *How to Share a Secret*][Shamir1979].
-/

public section

namespace Cslib.Crypto.ThresholdElGamal

open Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal

/-! ## Parameters, structures, and word encodings -/

/-- `(t, n)` threshold parameters: `threshold` is the reconstruction quorum `t` (polynomial
degree `t - 1`) and `numParties` is the number of parties `n`, evaluated at points `1, ..., n`. -/
@[ext]
structure ThresholdParams where
  /-- Reconstruction quorum `t` (`1 ≤ t ≤ numParties`). -/
  threshold : ℕ
  /-- Total number of parties `n` (`1..n`). -/
  numParties : ℕ
  deriving DecidableEq

/-- Unary framing of `ThresholdParams`, ensuring party counts and thresholds bound polynomial-time
loops cleanly. -/
enc_structure encThresholdParams : ThresholdParams where
  threshold : encUnary, numParties : encUnary

/-- Validity condition for `params` in group `d`: `1 ≤ t ≤ n < F.order d`, ensuring every point
`1, ..., n` is nonzero and distinct modulo `F.order d`. -/
@[expose] def ThresholdParams.Valid (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) : Prop :=
  1 ≤ params.threshold ∧ params.threshold ≤ params.numParties ∧ params.numParties < F.order d

/-- Construct the algebraic `Shamir.Params` on `Fin params.numParties` over `ZMod (F.order d)`
with evaluation points `1, ..., params.numParties`. -/
@[expose] def ThresholdParams.shamirParams (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) :
    Shamir.Params (ZMod (F.order d)) (Fin params.numParties) :=
  Shamir.zmodShamirParams (Nat.lt_of_lt_of_le (Nat.sub_lt h.1 Nat.one_pos) h.2.1) h.2.2

/-- A single party's secret share `(party, secretShare)` where `party` is its `1`-based evaluation
point `i + 1`. -/
@[ext]
structure PartyShare where
  /-- `1`-based evaluation point `i + 1`. -/
  party : ℕ
  /-- Secret share scalar residue modulo `F.order d`. -/
  secretShare : ℕ
  deriving DecidableEq

/-- Bit-string framing for `PartyShare`. -/
enc_structure encPartyShare : PartyShare where
  party : encNat, secretShare : encNat

/-- Public threshold key bundle containing group parameters, `(t, n)` configuration, joint public
key `u = sk • g`, and per-party verification keys `sk_i • g`. -/
@[ext]
structure PublicKey (Desc : Type) where
  /-- Public group parameters. -/
  desc : Desc
  /-- `(t, n)` threshold configuration. -/
  params : ThresholdParams
  /-- Joint public key encoding `F.encode desc (sk • g)`. -/
  jointKey : List Bool
  /-- Per-party verification key encodings `[F.encode desc (sk_1 • g), ...]`. -/
  verifyKeys : List (List Bool)
  deriving DecidableEq

/-- Bit-string framing for `PublicKey`. -/
enc_structure encPublicKey (Desc : Type) (encDesc : Desc ↪ List Bool) : PublicKey Desc where
  desc : encDesc, params : encThresholdParams, jointKey : encBits, verifyKeys : (encList encBits)

/-- Full output of threshold key generation: public key bundle and per-party secret shares. -/
@[ext]
structure KeyBundle (Desc : Type) where
  /-- Public key and per-party verification keys. -/
  publicKey : PublicKey Desc
  /-- Party secret shares for points `1, ..., n`. -/
  shares : List PartyShare
  deriving DecidableEq

/-- Bit-string framing for `KeyBundle`. -/
enc_structure encKeyBundle (Desc : Type) (encDesc : Desc ↪ List Bool) : KeyBundle Desc where
  publicKey : (encPublicKey Desc encDesc), shares : (encList encPartyShare)

/-- Word-level multiplicative ElGamal ciphertext `(ephemeral, body)`. -/
@[ext]
structure Ciphertext where
  /-- Encoded ephemeral element `β • g`. -/
  ephemeral : List Bool
  /-- Encoded masked element `β • u + m`. -/
  body : List Bool
  deriving DecidableEq

/-- Bit-string framing for `Ciphertext`. -/
enc_structure encCiphertext : Ciphertext where
  ephemeral : encBits, body : encBits

/-- A single party's partial decryption share `(party, shareElem)`. -/
@[ext]
structure DecryptionShare where
  /-- `1`-based evaluation point `i + 1`. -/
  party : ℕ
  /-- Encoded partial decryption `sk_i • ct.ephemeral`. -/
  shareElem : List Bool
  deriving DecidableEq

/-- Bit-string framing for `DecryptionShare`. -/
enc_structure encDecryptionShare : DecryptionShare where
  party : encNat, shareElem : encBits

/-! ## Shamir polynomial evaluation, key-share dealing, and multi-dealer combination -/

/-- Horner evaluation of a coefficient list `coeffs = [a_0, a_1, ...]` at point `x` modulo `q`. -/
@[expose] def evalPolyMod (q : ℕ) (coeffs : List ℕ) (x : ℕ) : ℕ :=
  coeffs.reverse.foldl (fun acc c => (c + x * acc) % q) 0

private theorem foldl_horner_cast (q : ℕ) (x : ℕ) :
    ∀ (l : List ℕ) (acc : ℕ),
      ((l.foldl (fun a c => (c + x * a) % q) acc : ℕ) : ZMod q) =
        l.foldl (fun (a : ZMod q) (c : ℕ) => (c : ZMod q) + (x : ZMod q) * a) (acc : ZMod q)
  | [], _ => rfl
  | c :: l, acc => by
    simp only [List.foldl_cons, foldl_horner_cast, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]

private theorem foldr_horner_eq_sum {F : Type*} [CommSemiring F] (x : F) :
    ∀ (l : List ℕ),
      l.foldr (fun (c : ℕ) (acc : F) => (c : F) + x * acc) 0 =
        ∑ k : Fin l.length, (l[k] : F) * x ^ k.val
  | [] => by simp
  | c :: l => by
    simp only [List.foldr_cons, foldr_horner_eq_sum x l, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, pow_zero, mul_one, Fin.getElem_fin, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ']
    ring

/-- `evalPolyMod (F.order d) (sk :: rList) x` modulo `F.order d` equals `Shamir.share` for secret
`sk` and tail coefficients `rList`. -/
theorem evalPolyMod_cast_eq_share (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) (sk : ℕ) (rList : List ℕ)
    (hr : rList.length = params.threshold - 1) (i : Fin params.numParties) :
    (evalPolyMod (F.order d) (sk :: rList) (i.val + 1) : ZMod (F.order d)) =
      Shamir.share (params.shamirParams F d h)
        (fun j => (rList[j.val]'(by
          dsimp only [ThresholdParams.shamirParams, Shamir.zmodShamirParams] at j
          exact lt_of_lt_of_eq j.isLt hr.symm) : ZMod (F.order d))) (sk : ZMod (F.order d)) i := by
  have h1 : (evalPolyMod (F.order d) (sk :: rList) (i.val + 1) : ZMod (F.order d)) =
      (sk : ZMod (F.order d)) + ((i.val + 1 : ℕ) : ZMod (F.order d)) *
        rList.foldr (fun (c : ℕ) (acc : ZMod (F.order d)) =>
          (c : ZMod (F.order d)) + ((i.val + 1 : ℕ) : ZMod (F.order d)) * acc) 0 := by
    unfold evalPolyMod
    rw [foldl_horner_cast, ← List.foldr_reverse]
    simp only [Nat.cast_zero, List.reverse_reverse, List.foldr_cons]
  rw [h1, foldr_horner_eq_sum, Shamir.share, Shamir.Polynomial.sharingPolynomial_eval]
  dsimp only [ThresholdParams.shamirParams, Shamir.zmodShamirParams]
  congr 2
  rw [Shamir.Polynomial.eval_tailPolynomial]
  refine Fintype.sum_equiv (Fin.castOrderIso hr).toEquiv _ _ fun k => ?_
  rfl

/-- `evalPolyMod (F.order d) coeffs x` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_evalPolyMod (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {coeffs : α → List ℕ} {x : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hc : ComputableInPolyTime coeffs enc (encList encNat))
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => evalPolyMod (F.order (d a)) (coeffs a) (x a)) enc encNat := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat := by realize_ppt
  unfold evalPolyMod
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encNat) (encL := encList encNat) (encB := encNat)
    (encP := encProd F.encDesc encNat)
    (par := fun a => (d a, x a)) (list := fun a => (coeffs a).reverse) (init := fun _ => 0)
    (step := fun p acc c => (c + p.2 * acc) % F.order p.1)
    (by realize_ppt) (by realize_ppt) (.const 0) (by realize_ppt)
    (growth := fun a => (encNat (F.order (d a))).length) hq.polyBounded_length ?_
  intro a acc c _
  have hlt := Nat.mod_lt (c + x a * acc) (F.prime_order (d a)).pos
  simp only [encNat_apply, Nat.size_eq_bits_len]
  exact (Nat.size_le_size hlt.le).trans (Nat.le_add_left _ _)

/-- Deal a full `(t, n)` threshold key bundle from coefficient list `coeffs = [sk, a_1, ...]`. -/
@[expose] def dealKeySharesWord (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (coeffs : List ℕ) : KeyBundle F.Desc :=
  let parties := (List.range params.numParties).map (· + 1)
  let shares := parties.map fun p => ⟨p, evalPolyMod (F.order d) coeffs p⟩
  let jointKey := F.encodeElGamalPublicKey (d, coeffs.headD 0)
  let verifyKeys := shares.map fun sh => F.encodeElGamalPublicKey (d, sh.secretShare)
  ⟨⟨d, params, jointKey, verifyKeys⟩, shares⟩

/-- `dealKeySharesWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dealKeySharesWord (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {params : α → ThresholdParams}
    {coeffs : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime params enc encThresholdParams)
    (hc : ComputableInPolyTime coeffs enc (encList encNat)) :
    ComputableInPolyTime (fun a => dealKeySharesWord F (d a) (params a) (coeffs a)) enc
      (encKeyBundle F.Desc F.encDesc) := by
  have _ := F.computableInPolyTime_encodeElGamalPublicKey
  realize_ppt [dealKeySharesWord]

/-- Probabilistic `(t, n)` threshold key generation using `F.sampleExp`. -/
@[expose] noncomputable def thresholdKeyGenWord (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (params : ℕ → ThresholdParams) (n : ℕ) : ProbComp (KeyBundle F.Desc) := do
  let coeffs ← OracleComp.replicate (params n).threshold (F.sampleExp n (d n))
  pure (dealKeySharesWord F (d n) (params n) coeffs)

/-- `thresholdKeyGenWord` is uniform strict PPT whenever `d` and `params` are polynomial-time. -/
@[fun_prop]
theorem isPPTOn_thresholdKeyGenWord (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    {params : ℕ → ThresholdParams} (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hp : ComputableInPolyTime params encUnary encThresholdParams) :
    IsPPTOn encUnary (encKeyBundle F.Desc F.encDesc) (thresholdKeyGenWord F d params) := by
  realize_ppt [thresholdKeyGenWord]

/-! ## Homomorphism, partial decryption, and threshold decryption -/

/-- Componentwise homomorphic addition of encoded threshold ElGamal ciphertexts. -/
@[expose] def addCiphertextWord (F : PrimeOrderGroupFamily) (d : F.Desc)
    (ct₁ ct₂ : Ciphertext) : Ciphertext :=
  ⟨F.add (d, ct₁.ephemeral, ct₂.ephemeral), F.add (d, ct₁.body, ct₂.body)⟩

/-- On encoded group elements, `addCiphertextWord` adds both ciphertext components in
`F.Carrier d`. -/
theorem addCiphertextWord_encode (F : PrimeOrderGroupFamily) (d : F.Desc)
    (v₁ e₁ v₂ e₂ : F.Carrier d) :
    addCiphertextWord F d ⟨F.encode d v₁, F.encode d e₁⟩ ⟨F.encode d v₂, F.encode d e₂⟩ =
      ⟨F.encode d (v₁ + v₂), F.encode d (e₁ + e₂)⟩ := by
  simp only [addCiphertextWord, F.add_encode]

/-- `addCiphertextWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_addCiphertextWord (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {ct₁ ct₂ : α → Ciphertext}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (h1 : ComputableInPolyTime ct₁ enc encCiphertext)
    (h2 : ComputableInPolyTime ct₂ enc encCiphertext) :
    ComputableInPolyTime (fun a => addCiphertextWord F (d a) (ct₁ a) (ct₂ a)) enc
      encCiphertext := by
  realize_ppt [addCiphertextWord]

/-- Party `sh.party`'s word-level partial decryption `sh.secretShare • ct.ephemeral`. -/
@[expose] def partialDecryptWord (F : PrimeOrderGroupFamily) (d : F.Desc) (sh : PartyShare)
    (ct : Ciphertext) : DecryptionShare :=
  ⟨sh.party, F.smul (d, sh.secretShare, ct.ephemeral)⟩

/-- On encoded group elements, `partialDecryptWord` equals encoded `partialDecrypt`. -/
theorem partialDecryptWord_encode (F : PrimeOrderGroupFamily) (d : F.Desc) (sh : PartyShare)
    (v e : F.Carrier d) :
    partialDecryptWord F d sh ⟨F.encode d v, F.encode d e⟩ =
      ⟨sh.party, F.encode d (partialDecrypt (sh.secretShare : ZMod (F.order d)) (v, e))⟩ := by
  simp only [partialDecryptWord, partialDecrypt, F.smul_encode]

/-- `partialDecryptWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_partialDecryptWord (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {sh : α → PartyShare} {ct : α → Ciphertext}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hsh : ComputableInPolyTime sh enc encPartyShare)
    (hct : ComputableInPolyTime ct enc encCiphertext) :
    ComputableInPolyTime (fun a => partialDecryptWord F (d a) (sh a) (ct a)) enc
      encDecryptionShare := by
  realize_ppt [partialDecryptWord]

/-- Word-level partial decryptions are additive in the encoded ciphertext. -/
theorem partialDecryptWord_add (F : PrimeOrderGroupFamily) (d : F.Desc) (sh : PartyShare)
    (v₁ e₁ v₂ e₂ : F.Carrier d) :
    partialDecryptWord F d sh (addCiphertextWord F d ⟨F.encode d v₁, F.encode d e₁⟩
        ⟨F.encode d v₂, F.encode d e₂⟩) =
      ⟨sh.party,
        F.add (d,
          (partialDecryptWord F d sh ⟨F.encode d v₁, F.encode d e₁⟩).shareElem,
          (partialDecryptWord F d sh ⟨F.encode d v₂, F.encode d e₂⟩).shareElem)⟩ := by
  rw [addCiphertextWord_encode, partialDecryptWord_encode, partialDecryptWord_encode,
    partialDecryptWord_encode, F.add_encode, ← Prod.mk_add_mk, partialDecrypt_add]

private def combineStep (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (w : ℕ → ℕ)
    (acc : List Bool) (s : DecryptionShare) : List Bool :=
  let zw := F.smul (d, 0, F.encode d (F.generator d))
  let elem := if F.isElem (d, s.shareElem) then s.shareElem else zw
  F.add (d, acc, F.smul (d, w s.party, elem))

/-- Combine partial decryption shares at `0` using Lagrange-at-zero weights modulo `F.order d`,
sanitizing any malformed words to `0` so intermediate accumulator lengths stay polynomially bounded
on arbitrary adversarial inputs. -/
def combineDecryptionsWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (shares : List DecryptionShare) : List Bool :=
  shares.foldl
    (combineStep F d
      (PrimeOrderGroupFamily.lagrangeWeightNat (F.order d) (shares.map DecryptionShare.party) · 0))
    (F.smul (d, 0, F.encode d (F.generator d)))

/-- `combineDecryptionsWord` is computable in polynomial time on arbitrary share lists. -/
@[fun_prop]
theorem computableInPolyTime_combineDecryptionsWord (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc}
    {shares : α → List DecryptionShare}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hsh : ComputableInPolyTime shares enc (encList encDecryptionShare)) :
    ComputableInPolyTime (fun a => combineDecryptionsWord F (d a) (shares a)) enc encBits := by
  obtain ⟨c, k, hlen⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  have hzero_gen : ∀ {β : Type} {e : β ↪ List Bool} {f : β → F.Desc},
      ComputableInPolyTime f e F.encDesc →
      ComputableInPolyTime (fun b => F.smul (f b, 0, F.encode (f b) (F.generator (f b))))
        e encBits := fun hf =>
    (F.toPrimeOrderGroupFamily.computableInPolyTime_encode_zero hf).of_enc_eq fun b => by
      simp [F.smul_encode]
  unfold combineDecryptionsWord
  refine (ComputableInPolyTime.foldlWith_spec
    (encP := encProd F.encDesc (encList encNat)) (encA := encDecryptionShare)
    (encL := encList encDecryptionShare) (encB := encBits)
    (par := fun a => (d a, (shares a).map DecryptionShare.party))
    (list := shares)
    (init := fun a => F.smul (d a, 0, F.encode (d a) (F.generator (d a))))
    (step := fun p acc s =>
      combineStep F p.1 (PrimeOrderGroupFamily.lagrangeWeightNat (F.order p.1) p.2 · 0) acc s)
    (by realize_ppt) hsh (hzero_gen hd)
    (by
      have _ := F.computableInPolyTime_isElem
      have _ := @hzero_gen
      realize_ppt [combineStep])
    (fun a _ state => state ∈ Set.range (F.encode (d a)))
    (fun a => ⟨0, by simp [F.smul_encode]⟩)
    (fun a _ _ s _ ⟨g, hg⟩ => by
      have helem : ∃ x : F.Carrier (d a),
          F.encode (d a) x =
            if F.isElem (d a, s.shareElem) then s.shareElem
            else F.smul (d a, 0, F.encode (d a) (F.generator (d a))) := by
        split_ifs with his
        · obtain ⟨x, _, hx⟩ := F.exists_decode_eq_some_of_isElem his; exact ⟨x, hx⟩
        · exact ⟨0, by simp [F.smul_encode]⟩
      obtain ⟨x, hx⟩ := helem
      refine ⟨g + (PrimeOrderGroupFamily.lagrangeWeightNat (F.order (d a))
          ((shares a).map DecryptionShare.party) s.party 0 : ZMod (F.order (d a))) • x, ?_⟩
      simp only [combineStep]
      rw [← hx, ← hg, F.smul_encode, F.add_encode])
    (size := fun a => c * ((F.encDesc (d a)).length + 1) ^ k) (by growth_poly)
    (fun a _ _ _ ⟨g, hg⟩ => by simpa [← hg] using hlen (d a) g)).1

private theorem foldl_combineShares_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (w : ℕ → ℕ) (elems : List (ℕ × F.Carrier d)) (g : F.Carrier d) :
    (elems.map fun e => (⟨e.1, F.encode d e.2⟩ : DecryptionShare)).foldl
        (combineStep F d w) (F.encode d g) =
      F.encode d (g + (elems.map fun e => (w e.1 : ZMod (F.order d)) • e.2).sum) := by
  induction elems generalizing g with
  | nil => simp
  | cons e rest ih =>
    rw [List.map_cons, List.foldl_cons]
    have hstep : combineStep F d w (F.encode d g) ⟨e.1, F.encode d e.2⟩ =
        F.encode d (g + (w e.1 : ZMod (F.order d)) • e.2) := by
      simp only [combineStep, DecodablePrimeOrderGroupFamily.isElem_encode, ↓reduceIte,
        F.smul_encode, F.add_encode]
    rw [hstep, ih, List.map_cons, List.sum_cons, add_assoc]

/-- On encoded group-element shares, `combineDecryptionsWord` equals `F.encode d (lagrangeCombine
...)`. -/
theorem combineDecryptionsWord_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (elems : List (ℕ × F.Carrier d)) :
    combineDecryptionsWord F d
        (elems.map fun e => (⟨e.1, F.encode d e.2⟩ : DecryptionShare)) =
      F.encode d (F.toPrimeOrderGroupFamily.lagrangeCombine d 0 elems) := by
  have hzero : F.smul (d, 0, F.encode d (F.generator d)) = F.encode d 0 := by
    simp [F.smul_encode]
  have hmap :
      (elems.map fun e => (⟨e.1, F.encode d e.2⟩ : DecryptionShare)).map DecryptionShare.party =
        elems.map Prod.fst := by
    simp [List.map_map, Function.comp_def]
  rw [combineDecryptionsWord, hmap, hzero, foldl_combineShares_encode, zero_add]
  rfl

/-- Threshold ElGamal decryption on ciphertext `ct` from coalition partial decryptions `shares`. -/
@[expose] def thresholdDecryptWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (shares : List DecryptionShare) (ct : Ciphertext) : List Bool :=
  F.add (d, ct.body, F.smul (d, F.order d - 1, combineDecryptionsWord F d shares))

/-- `thresholdDecryptWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_thresholdDecryptWord (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc}
    {shares : α → List DecryptionShare} {ct : α → Ciphertext}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hsh : ComputableInPolyTime shares enc (encList encDecryptionShare))
    (hct : ComputableInPolyTime ct enc encCiphertext) :
    ComputableInPolyTime (fun a => thresholdDecryptWord F (d a) (shares a) (ct a)) enc encBits := by
  realize_ppt [thresholdDecryptWord]

/-- `combineDecryptionsWord` on any `Nodup` coalition list `sList` equals encoded algebraic
`combineDecryptions`. -/
theorem combineDecryptionsWord_eq_combineDecryptions (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (params : ThresholdParams) (h : params.Valid F.toPrimeOrderGroupFamily d)
    {sList : List (Fin params.numParties)} (hs : sList.Nodup)
    (dMap : Fin params.numParties → F.Carrier d) :
    combineDecryptionsWord F d
        (sList.map fun i => (⟨i.val + 1, F.encode d (dMap i)⟩ : DecryptionShare)) =
      F.encode d (combineDecryptions (params.shamirParams F.toPrimeOrderGroupFamily d h)
        sList.toFinset dMap) := by
  have h1 :
      (sList.map fun i => (⟨i.val + 1, F.encode d (dMap i)⟩ : DecryptionShare)) =
        (sList.map fun i => (i.val + 1, dMap i)).map fun e => ⟨e.1, F.encode d e.2⟩ := by
    simp [List.map_map, Function.comp_def]
  rw [h1, combineDecryptionsWord_encode]
  congr 1
  have hnodes :
      (((sList.map fun i : Fin params.numParties => i.val + 1)).map
        (Nat.cast : ℕ → ZMod (F.order d))).Nodup := by
    rw [List.map_map]
    refine hs.map ?_
    intro i j hij
    exact (params.shamirParams F.toPrimeOrderGroupFamily d h).point_injective hij
  have hmap : ((sList.map fun i => (i.val + 1, dMap i)).map Prod.fst) =
      sList.map fun i : Fin params.numParties => i.val + 1 := by
    simp [List.map_map, Function.comp_def]
  unfold PrimeOrderGroupFamily.lagrangeCombine combineDecryptions
  rw [hmap, List.map_map, ← List.sum_toFinset _ hs, ← Finset.sum_coe_sort sList.toFinset]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [Function.comp_def]
  have hiMem : i.val.val + 1 ∈ sList.map fun j : Fin params.numParties => j.val + 1 :=
    List.mem_map.mpr ⟨i.val, List.mem_toFinset.mp i.property, rfl⟩
  have himg : (sList.map fun j : Fin params.numParties => j.val + 1).toFinset =
      sList.toFinset.image fun j : Fin params.numParties => j.val + 1 := by
    ext x
    simp [List.mem_map]
  refine congrArg (fun c : ZMod (F.order d) => c • dMap i.val) ?_
  rw [PrimeOrderGroupFamily.lagrangeWeightNat_cast_eq_eval_basis hnodes hiMem 0,
    Shamir.Polynomial.lagrangeWeightAtZero_eq_eval_basis, Nat.cast_zero,
    Lagrange.eval_basis, Lagrange.eval_basis, himg]
  symm
  refine Finset.prod_bij (fun (j : sList.toFinset) _ => j.val.val + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_erase] at hj ⊢
    exact ⟨fun heq => hj.1 (Subtype.ext (Fin.ext (by omega))),
      Finset.mem_image_of_mem _ j.property⟩
  · intro a _ b _ hab
    exact Subtype.ext (Fin.ext (by omega))
  · intro y hy
    rw [Finset.mem_erase, Finset.mem_image] at hy
    obtain ⟨hne, j, hj, rfl⟩ := hy
    exact ⟨⟨j, hj⟩,
      Finset.mem_erase.mpr ⟨fun heq => hne (congrArg (fun k : sList.toFinset => k.val.val + 1) heq),
        Finset.mem_univ _⟩, rfl⟩
  · intro j _
    rfl

/-- **Word-level threshold decryption bridges directly to `thresholdDecrypt`**. -/
theorem thresholdDecryptWord_eq_thresholdDecrypt (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (params : ThresholdParams) (h : params.Valid F.toPrimeOrderGroupFamily d)
    {sList : List (Fin params.numParties)} (hs : sList.Nodup)
    (dMap : Fin params.numParties → F.Carrier d) (v e : F.Carrier d) :
    thresholdDecryptWord F d
        (sList.map fun i => (⟨i.val + 1, F.encode d (dMap i)⟩ : DecryptionShare))
        ⟨F.encode d v, F.encode d e⟩ =
      F.encode d (thresholdDecrypt (params.shamirParams F.toPrimeOrderGroupFamily d h)
        sList.toFinset dMap (v, e)) := by
  have hneg : ((F.order d - 1 : ℕ) : ZMod (F.order d)) = -1 := by
    rw [Nat.cast_sub (F.prime_order d).one_lt.le, ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [thresholdDecryptWord, combineDecryptionsWord_eq_combineDecryptions F d params h hs dMap,
    F.smul_encode, hneg, neg_one_smul, F.add_encode, thresholdDecrypt, sub_eq_add_neg]

/-- **Authorized word-level threshold decryption correctness**: any `Nodup` coalition list `sList`
of length at least `params.threshold` recovers `F.encode d m` from partial decryptions of
`(β • g, β • (sk • g) + m)`. -/
theorem thresholdDecryptWord_smul (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F.toPrimeOrderGroupFamily d)
    (r : Randomness (params.shamirParams F.toPrimeOrderGroupFamily d h)) (sk : ZMod (F.order d))
    (m : F.Carrier d) (β : ZMod (F.order d))
    {sList : List (Fin params.numParties)} (hs : sList.Nodup)
    (hlen : params.threshold ≤ sList.length) :
    let ct := Ciphertext.mk (F.encode d (β • F.generator d))
      (F.encode d (β • (sk • F.generator d) + m))
    let dMap : Fin params.numParties → F.Carrier d :=
      fun i => partialDecrypt (Shamir.share (params.shamirParams F.toPrimeOrderGroupFamily d h) r
        sk i) (β • F.generator d, β • (sk • F.generator d) + m)
    thresholdDecryptWord F d
        (sList.map fun i => (⟨i.val + 1, F.encode d (dMap i)⟩ : DecryptionShare)) ct =
      F.encode d m := by
  have hauth :
      Shamir.authorized (params.shamirParams F.toPrimeOrderGroupFamily d h) sList.toFinset := by
    rw [Shamir.authorized, List.toFinset_card_of_nodup hs]
    change (params.threshold - 1) + 1 ≤ sList.length
    have := h.1
    omega
  dsimp only
  rw [thresholdDecryptWord_eq_thresholdDecrypt F d params h hs _
    (β • F.generator d) (β • (sk • F.generator d) + m)]
  exact congrArg (F.encode d)
    (Protocols.SecretSharing.ThresholdElGamal.thresholdDecrypt_smul
      (params.shamirParams F.toPrimeOrderGroupFamily d h) r sk (F.generator d) m β hauth)

/-- **Multi-dealer word-level threshold decryption correctness**: summing Shamir shares across a
dealer set `Q` and running `thresholdDecryptWord` recovers `F.encode d m`. -/
theorem thresholdDecryptWord_sum_shares {Dealer : Type*} (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (params : ThresholdParams) (h : params.Valid F.toPrimeOrderGroupFamily d)
    (Q : Finset Dealer) (secrets : Dealer → ZMod (F.order d))
    (coeffs : Dealer → Randomness (params.shamirParams F.toPrimeOrderGroupFamily d h))
    (m : F.Carrier d) (β : ZMod (F.order d))
    {sList : List (Fin params.numParties)} (hs : sList.Nodup)
    (hlen : params.threshold ≤ sList.length) :
    let pk := (∑ j ∈ Q, secrets j) • F.generator d
    let skShares := fun i =>
      ∑ j ∈ Q, Shamir.share (params.shamirParams F.toPrimeOrderGroupFamily d h)
        (coeffs j) (secrets j) i
    let ct := Ciphertext.mk (F.encode d (β • F.generator d)) (F.encode d (β • pk + m))
    let dMap := fun i => partialDecrypt (skShares i) (β • F.generator d, β • pk + m)
    thresholdDecryptWord F d
        (sList.map fun i => (⟨i.val + 1, F.encode d (dMap i)⟩ : DecryptionShare)) ct =
      F.encode d m := by
  have hauth :
      Shamir.authorized (params.shamirParams F.toPrimeOrderGroupFamily d h) sList.toFinset := by
    rw [Shamir.authorized, List.toFinset_card_of_nodup hs]
    change (params.threshold - 1) + 1 ≤ sList.length
    have := h.1
    omega
  dsimp only
  rw [thresholdDecryptWord_eq_thresholdDecrypt F d params h hs _
    (β • F.generator d) (β • ((∑ j ∈ Q, secrets j) • F.generator d) + m)]
  exact congrArg (F.encode d)
    (Protocols.SecretSharing.ThresholdElGamal.thresholdDecrypt_sum_shares
      (params.shamirParams F.toPrimeOrderGroupFamily d h) Q secrets coeffs (F.generator d) m β
      hauth)

/-- **Word-level threshold decryption homomorphism**: decrypting `addCiphertextWord d ct₁ ct₂`
adds the threshold decryptions of `ct₁` and `ct₂`. -/
theorem thresholdDecryptWord_add (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F.toPrimeOrderGroupFamily d)
    {sList : List (Fin params.numParties)} (hs : sList.Nodup)
    (skShares : Fin params.numParties → ZMod (F.order d))
    (v₁ e₁ v₂ e₂ : F.Carrier d) :
    let ct₁ : Ciphertext := ⟨F.encode d v₁, F.encode d e₁⟩
    let ct₂ : Ciphertext := ⟨F.encode d v₂, F.encode d e₂⟩
    let mkShares (ct : F.Carrier d × F.Carrier d) :=
      sList.map fun i => (⟨i.val + 1, F.encode d (partialDecrypt (skShares i) ct)⟩ :
        DecryptionShare)
    thresholdDecryptWord F d (mkShares ((v₁, e₁) + (v₂, e₂)))
        (addCiphertextWord F.toPrimeOrderGroupFamily d ct₁ ct₂) =
      F.add (d, thresholdDecryptWord F d (mkShares (v₁, e₁)) ct₁,
        thresholdDecryptWord F d (mkShares (v₂, e₂)) ct₂) := by
  dsimp only
  rw [addCiphertextWord_encode, thresholdDecryptWord_eq_thresholdDecrypt F d params h hs,
    thresholdDecryptWord_eq_thresholdDecrypt F d params h hs,
    thresholdDecryptWord_eq_thresholdDecrypt F d params h hs, F.add_encode]
  exact congrArg (F.encode d)
    (Protocols.SecretSharing.ThresholdElGamal.thresholdDecrypt_add
      (params.shamirParams F.toPrimeOrderGroupFamily d h) sList.toFinset skShares
      (v₁, e₁) (v₂, e₂))

/-- **Agreement with single-key word-level ElGamal decryption**: authorized `thresholdDecryptWord`
equals `F.encode d (F.elGamalDecrypt d sk (v, e))`. -/
theorem thresholdDecryptWord_eq_elGamalDecrypt (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F.toPrimeOrderGroupFamily d)
    (r : Randomness (params.shamirParams F.toPrimeOrderGroupFamily d h)) (sk : ZMod (F.order d))
    (v e : F.Carrier d) {sList : List (Fin params.numParties)} (hs : sList.Nodup)
    (hlen : params.threshold ≤ sList.length) :
    let dMap : Fin params.numParties → F.Carrier d :=
      fun i => partialDecrypt (Shamir.share (params.shamirParams F.toPrimeOrderGroupFamily d h) r
        sk i) (v, e)
    thresholdDecryptWord F d
        (sList.map fun i => (⟨i.val + 1, F.encode d (dMap i)⟩ : DecryptionShare))
        ⟨F.encode d v, F.encode d e⟩ =
      F.encode d (F.elGamalDecrypt d sk (v, e)) := by
  have hauth :
      Shamir.authorized (params.shamirParams F.toPrimeOrderGroupFamily d h) sList.toFinset := by
    rw [Shamir.authorized, List.toFinset_card_of_nodup hs]
    change (params.threshold - 1) + 1 ≤ sList.length
    have := h.1
    omega
  dsimp only
  rw [thresholdDecryptWord_eq_thresholdDecrypt F d params h hs _ v e]
  exact congrArg (F.encode d)
    (Protocols.SecretSharing.ThresholdElGamal.thresholdDecrypt_eq_elGamalDecrypt
      F.toPrimeOrderGroupFamily d (params.shamirParams F.toPrimeOrderGroupFamily d h)
      r sk (v, e) hauth)

end Cslib.Crypto.ThresholdElGamal
