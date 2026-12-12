/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation
public import CslibFrontier.Crypto.Computational.ElGamal.Decodable
public import CslibFrontier.Crypto.Protocols.SecretSharing.ThresholdElGamal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval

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
   - ElGamal encryption `thresholdEncryptWord` (`isPPTOn_thresholdEncryptWord`), homomorphic
     ciphertext addition `addCiphertextWord` (`computableInPolyTime_addCiphertextWord`),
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

/-- Computable Boolean check for `ThresholdParams.Valid`. -/
@[expose] def ThresholdParams.isValid (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) : Bool :=
  decide (1 ≤ params.threshold) &&
    (decide (params.threshold ≤ params.numParties) && decide (params.numParties < F.order d))

theorem ThresholdParams.isValid_eq_true_iff (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) :
    params.isValid F d = true ↔ params.Valid F d := by
  simp only [ThresholdParams.isValid, ThresholdParams.Valid, Bool.and_eq_true, decide_eq_true_eq]

/-- `ThresholdParams.isValid` is computable in polynomial time. -/
theorem computableInPolyTime_isValid (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {params : α → ThresholdParams}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime params enc encThresholdParams) :
    ComputableInPolyTime (fun a => (params a).isValid F (d a)) enc encBool := by
  have ht : ComputableInPolyTime (fun a => (params a).threshold) enc encUnary := by fun_prop
  have hn : ComputableInPolyTime (fun a => (params a).numParties) enc encUnary := by fun_prop
  have hnBin : ComputableInPolyTime (fun a => (params a).numParties) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn
  have hord := F.computableInPolyTime_order_comp hd
  have h1 : ComputableInPolyTime (fun a => decide (1 ≤ (params a).threshold)) enc encBool :=
    ComputableInPolyTime.unary_le' (.const 1) ht
  have h2 : ComputableInPolyTime
      (fun a => decide ((params a).threshold ≤ (params a).numParties)) enc encBool :=
    ComputableInPolyTime.unary_le' ht hn
  have h3 : ComputableInPolyTime
      (fun a => decide ((params a).numParties < F.order (d a))) enc encBool :=
    ComputableInPolyTime.binary_lt' hnBin hord
  change ComputableInPolyTime
    (fun a => decide (1 ≤ (params a).threshold) &&
      (decide ((params a).threshold ≤ (params a).numParties) &&
        decide ((params a).numParties < F.order (d a)))) enc encBool
  fun_prop

/-- Construct the algebraic `Shamir.Params` on `Fin params.numParties` over `ZMod (F.order d)`
with evaluation points `1, ..., params.numParties`. -/
@[expose] def ThresholdParams.shamirParams (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) :
    Shamir.Params (ZMod (F.order d)) (Fin params.numParties) where
  threshold := params.threshold - 1
  threshold_lt_card := by
    rw [Fintype.card_fin]
    have := h.1
    have := h.2.1
    omega
  point i := (i.val + 1 : ℕ)
  point_injective i j hij := by
    have hi : i.val + 1 < F.order d := lt_of_le_of_lt i.isLt h.2.2
    have hj : j.val + 1 < F.order d := lt_of_le_of_lt j.isLt h.2.2
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
    exact Fin.ext (by omega)
  point_nonzero i hz := by
    have hi : i.val + 1 < F.order d := lt_of_le_of_lt i.isLt h.2.2
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, ZMod.val_zero] at hval
    omega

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

private theorem eval_tailPolynomial_eq_sum {F : Type*} [Field F] {n : ℕ} (coeffs : Fin n → F)
    (x : F) :
    (Shamir.Polynomial.tailPolynomial n coeffs).eval x =
      ∑ k : Fin n, coeffs k * x ^ k.val := by
  cases n with
  | zero =>
    have hzero : Shamir.Polynomial.tailPolynomial 0 coeffs = 0 := by
      ext k
      exact _root_.Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le (Shamir.Polynomial.tailPolynomial_degree_lt 0 coeffs)
          (WithBot.coe_nonneg.mpr (Nat.zero_le k)))
    simp [hzero]
  | succ n =>
    have hdeg : (Shamir.Polynomial.tailPolynomial (n + 1) coeffs).natDegree + 1 ≤ n + 1 := by
      by_cases hp : Shamir.Polynomial.tailPolynomial (n + 1) coeffs = 0
      · simp [hp]
      · have := Shamir.Polynomial.tailPolynomial_degree_lt (n + 1) coeffs
        rw [_root_.Polynomial.degree_eq_natDegree hp] at this
        exact_mod_cast this
    have hsum : (Shamir.Polynomial.tailPolynomial (n + 1) coeffs).eval x =
        ∑ k ∈ Finset.range (n + 1),
          (Shamir.Polynomial.tailPolynomial (n + 1) coeffs).coeff k * x ^ k := by
      rw [_root_.Polynomial.eval_eq_sum_range]
      refine Finset.sum_subset (Finset.range_mono hdeg) ?_
      intro k _ hkn
      rw [Finset.mem_range] at hkn
      simp [_root_.Polynomial.coeff_eq_zero_of_natDegree_lt (not_lt.mp hkn)]
    rw [hsum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Shamir.Polynomial.tailPolynomial_coeff]

/-- `evalPolyMod (F.order d) (sk :: rList) x` modulo `F.order d` equals `Shamir.share` for secret
`sk` and tail coefficients `rList`. -/
theorem evalPolyMod_cast_eq_share (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) (sk : ℕ) (rList : List ℕ)
    (hr : rList.length = params.threshold - 1) (i : Fin params.numParties) :
    (evalPolyMod (F.order d) (sk :: rList) (i.val + 1) : ZMod (F.order d)) =
      Shamir.share (params.shamirParams F d h)
        (fun j => (rList[j.val]'(by
          dsimp only [ThresholdParams.shamirParams] at j
          exact lt_of_lt_of_eq j.isLt hr.symm) : ZMod (F.order d))) (sk : ZMod (F.order d)) i := by
  have h1 : (evalPolyMod (F.order d) (sk :: rList) (i.val + 1) : ZMod (F.order d)) =
      (sk : ZMod (F.order d)) + ((i.val + 1 : ℕ) : ZMod (F.order d)) *
        rList.foldr (fun (c : ℕ) (acc : ZMod (F.order d)) =>
          (c : ZMod (F.order d)) + ((i.val + 1 : ℕ) : ZMod (F.order d)) * acc) 0 := by
    unfold evalPolyMod
    rw [foldl_horner_cast, ← List.foldr_reverse]
    simp only [Nat.cast_zero, List.reverse_reverse, List.foldr_cons]
  rw [h1, foldr_horner_eq_sum, Shamir.share, Shamir.Polynomial.sharingPolynomial_eval]
  dsimp only [ThresholdParams.shamirParams]
  congr 2
  rw [eval_tailPolynomial_eq_sum]
  refine Fintype.sum_equiv (Fin.castOrderIso hr).toEquiv _ _ fun k => ?_
  rfl

/-- `evalPolyMod (F.order d) coeffs x` is computable in polynomial time. -/
theorem computableInPolyTime_evalPolyMod (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {coeffs : α → List ℕ} {x : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hc : ComputableInPolyTime coeffs enc (encList encNat))
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => evalPolyMod (F.order (d a)) (coeffs a) (x a)) enc encNat := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order_comp hd
  have hrev : ComputableInPolyTime (fun a => (coeffs a).reverse) enc (encList encNat) :=
    ComputableInPolyTime.listReverseWithInput hc
  have hordStep : ComputableInPolyTime
      (fun p : ((F.Desc × ℕ) × ℕ) × ℕ => F.order p.1.1.1)
      (encProd (encProd (encProd F.encDesc encNat) encNat) encNat) encNat :=
    F.computableInPolyTime_order_comp (by fun_prop)
  have hxStep : ComputableInPolyTime (fun p : ((F.Desc × ℕ) × ℕ) × ℕ => p.1.1.2)
      (encProd (encProd (encProd F.encDesc encNat) encNat) encNat) encNat := by fun_prop
  have haccStep : ComputableInPolyTime (fun p : ((F.Desc × ℕ) × ℕ) × ℕ => p.1.2)
      (encProd (encProd (encProd F.encDesc encNat) encNat) encNat) encNat := by fun_prop
  have hcStep : ComputableInPolyTime (fun p : ((F.Desc × ℕ) × ℕ) × ℕ => p.2)
      (encProd (encProd (encProd F.encDesc encNat) encNat) encNat) encNat := by fun_prop
  have hstep : ComputableInPolyTime
      (fun p : ((F.Desc × ℕ) × ℕ) × ℕ => (p.2 + p.1.1.2 * p.1.2) % F.order p.1.1.1)
      (encProd (encProd (encProd F.encDesc encNat) encNat) encNat) encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add' hcStep (ComputableInPolyTime.binary_mul' hxStep haccStep))
      hordStep
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encNat) (encL := encList encNat) (encB := encNat)
    (encP := encProd F.encDesc encNat)
    (par := fun a => (d a, x a)) (list := fun a => (coeffs a).reverse) (init := fun _ => 0)
    (step := fun p acc c => (c + p.2 * acc) % F.order p.1)
    (hd.prod hx) hrev (.const 0) hstep
    (growth := fun a => (encNat (F.order (d a))).length)
    hq.polyBounded_length
    (fun a acc c _ => by
      have hlt := Nat.mod_lt (c + x a * acc) (F.prime_order (d a)).pos
      simp only [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_size hlt.le).trans (Nat.le_add_left _ _))
  exact hfold.of_enc_eq fun _ => rfl

/-- Deal a full `(t, n)` threshold key bundle from coefficient list `coeffs = [sk, a_1, ...]`. -/
@[expose] def dealKeySharesWord (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (coeffs : List ℕ) : KeyBundle F.Desc :=
  let parties := (List.range params.numParties).map (· + 1)
  let shares := parties.map fun p => ⟨p, evalPolyMod (F.order d) coeffs p⟩
  let jointKey := F.encodeElGamalPublicKey (d, coeffs.headD 0)
  let verifyKeys := shares.map fun sh => F.encodeElGamalPublicKey (d, sh.secretShare)
  ⟨⟨d, params, jointKey, verifyKeys⟩, shares⟩

/-- `dealKeySharesWord` is computable in polynomial time. -/
theorem computableInPolyTime_dealKeySharesWord (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {params : α → ThresholdParams}
    {coeffs : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime params enc encThresholdParams)
    (hc : ComputableInPolyTime coeffs enc (encList encNat)) :
    ComputableInPolyTime (fun a => dealKeySharesWord F (d a) (params a) (coeffs a)) enc
      (encKeyBundle F.Desc F.encDesc) := by
  have hn : ComputableInPolyTime (fun a => (params a).numParties) enc encUnary := by fun_prop
  have hrange : ComputableInPolyTime (fun a => List.range (params a).numParties) enc
      (encList encUnary) := ComputableInPolyTime.range.comp hn
  have hparties : ComputableInPolyTime (fun a => (List.range (params a).numParties).map (· + 1))
      enc (encList encNat) :=
    ComputableInPolyTime.mapWith (encP := encUnit) (encA := encUnary) (encB := encNat)
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd encUnit encUnary) (.const 1)))
      (.const ()) hrange
  have hshares : ComputableInPolyTime
      (fun a => ((List.range (params a).numParties).map (· + 1)).map
        fun p => (⟨p, evalPolyMod (F.order (d a)) (coeffs a) p⟩ : PartyShare))
      enc (encList encPartyShare) := by
    have hpar : ComputableInPolyTime (fun a => (d a, coeffs a)) enc
        (encProd F.encDesc (encList encNat)) := hd.prod hc
    have hevalStep : ComputableInPolyTime
        (fun q : (F.Desc × List ℕ) × ℕ => evalPolyMod (F.order q.1.1) q.1.2 q.2)
        (encProd (encProd F.encDesc (encList encNat)) encNat) encNat :=
      computableInPolyTime_evalPolyMod F (by fun_prop) (by fun_prop) (by fun_prop)
    have hstep : ComputableInPolyTime
        (fun q : (F.Desc × List ℕ) × ℕ =>
          (⟨q.2, evalPolyMod (F.order q.1.1) q.1.2 q.2⟩ : PartyShare))
        (encProd (encProd F.encDesc (encList encNat)) encNat) encPartyShare :=
      ComputableInPolyTime.of_enc_eq ((ComputableInPolyTime.snd _ _).prod hevalStep) fun _ => rfl
    exact ComputableInPolyTime.mapWith hstep hpar hparties
  have hhead : ComputableInPolyTime (fun a => (coeffs a).headD 0) enc encNat :=
    ComputableInPolyTime.listHeadDWithInput hc (.const 0)
  have hjoint : ComputableInPolyTime
      (fun a => F.encodeElGamalPublicKey (d a, (coeffs a).headD 0)) enc encBits :=
    F.computableInPolyTime_encodeElGamalPublicKey.comp (hd.prod hhead)
  have hvkStep : ComputableInPolyTime
      (fun q : F.Desc × PartyShare => F.encodeElGamalPublicKey (q.1, q.2.secretShare))
      (encProd F.encDesc encPartyShare) encBits :=
    F.computableInPolyTime_encodeElGamalPublicKey.comp
      ((by fun_prop : ComputableInPolyTime Prod.fst _ _).prod (by fun_prop))
  have hvks := ComputableInPolyTime.mapWith hvkStep hd hshares
  have hpk : ComputableInPolyTime
      (fun a => (dealKeySharesWord F (d a) (params a) (coeffs a)).publicKey)
      enc (encPublicKey F.Desc F.encDesc) :=
    ComputableInPolyTime.of_enc_eq (hd.prod (hp.prod (hjoint.prod hvks))) fun _ => rfl
  exact ComputableInPolyTime.of_enc_eq (hpk.prod hshares) fun _ => rfl

/-- Probabilistic `(t, n)` threshold key generation using `F.sampleExp`. -/
@[expose] noncomputable def thresholdKeyGenWord (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (params : ℕ → ThresholdParams) (n : ℕ) : ProbComp (KeyBundle F.Desc) := do
  let coeffs ← OracleComp.replicate (params n).threshold (F.sampleExp n (d n))
  pure (dealKeySharesWord F (d n) (params n) coeffs)

/-- `thresholdKeyGenWord` is uniform strict PPT whenever `d` and `params` are polynomial-time. -/
theorem isPPTOn_thresholdKeyGenWord (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    {params : ℕ → ThresholdParams} (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hp : ComputableInPolyTime params encUnary encThresholdParams) :
    IsPPTOn encUnary (encKeyBundle F.Desc F.encDesc) (thresholdKeyGenWord F d params) := by
  have ht : ComputableInPolyTime (fun n => (params n).threshold) encUnary encUnary := by fun_prop
  have hrep : IsPPTOn encUnary (encList encNat)
      (fun n => OracleComp.replicate (params n).threshold (F.sampleExp n (d n))) :=
    (F.isPPTOn_sampleExp .id' hd).replicate ht
  have hdeal := computableInPolyTime_dealKeySharesWord F
    (hd.comp (ComputableInPolyTime.fst encUnary (encList encNat)))
    (hp.comp (ComputableInPolyTime.fst encUnary (encList encNat)))
    (ComputableInPolyTime.snd encUnary (encList encNat))
  exact hrep.bind_with hdeal.isPPTOn

/-! ## Encryption, homomorphism, partial decryption, and threshold decryption -/

/-- Probabilistic word-level threshold ElGamal encryption of a group element word `mWord`. -/
@[expose] noncomputable def thresholdEncryptWord (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n : ℕ) (pk : PublicKey F.Desc) (mWord : List Bool) : ProbComp Ciphertext := do
  let b ← F.sampleExp n (d n)
  let p := F.encodeElGamalEncrypt (d n, pk.jointKey, mWord, b)
  pure ⟨p.1, p.2⟩

/-- `thresholdEncryptWord` is uniform strict PPT whenever `d` is polynomial-time. -/
theorem isPPTOn_thresholdEncryptWord (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encProd encUnary (encProd (encPublicKey F.Desc F.encDesc) encBits)) encCiphertext
      (fun x => thresholdEncryptWord F d x.1 x.2.1 x.2.2) := by
  let E0 := encProd encUnary (encProd (encPublicKey F.Desc F.encDesc) encBits)
  let E := encProd E0 encNat
  have hn : ComputableInPolyTime (fun x : ℕ × PublicKey F.Desc × List Bool => x.1) E0
      encUnary := by fun_prop
  have hd' := hd.comp hn
  have hs := F.isPPTOn_sampleExp hn hd'
  have hp1 : ComputableInPolyTime (fun p : (ℕ × PublicKey F.Desc × List Bool) × ℕ => p.1)
      E E0 := by fun_prop
  have henc := F.computableInPolyTime_encodeElGamalEncrypt.comp
    ((hd'.comp hp1).prod <|
      ((by fun_prop : ComputableInPolyTime (fun p : (ℕ × PublicKey F.Desc × List Bool) × ℕ =>
        p.1.2.1.jointKey) E encBits).prod <|
        ((by fun_prop : ComputableInPolyTime (fun p : (ℕ × PublicKey F.Desc × List Bool) × ℕ =>
          p.1.2.2) E encBits).prod (ComputableInPolyTime.snd E0 encNat))))
  have hct : ComputableInPolyTime
      (fun p : (ℕ × PublicKey F.Desc × List Bool) × ℕ =>
        let r := F.encodeElGamalEncrypt (d p.1.1, p.1.2.1.jointKey, p.1.2.2, p.2)
        (⟨r.1, r.2⟩ : Ciphertext)) E encCiphertext :=
    ComputableInPolyTime.of_enc_eq ((henc.fst').prod (henc.snd')) fun _ => rfl
  exact hs.bind_with hct.isPPTOn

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
theorem computableInPolyTime_addCiphertextWord (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {ct₁ ct₂ : α → Ciphertext}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (h1 : ComputableInPolyTime ct₁ enc encCiphertext)
    (h2 : ComputableInPolyTime ct₂ enc encCiphertext) :
    ComputableInPolyTime (fun a => addCiphertextWord F (d a) (ct₁ a) (ct₂ a)) enc
      encCiphertext :=
  ComputableInPolyTime.of_enc_eq
    ((F.computableInPolyTime_add_comp hd (by fun_prop) (by fun_prop)).prod
      (F.computableInPolyTime_add_comp hd (by fun_prop) (by fun_prop)))
    fun _ => rfl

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
theorem computableInPolyTime_partialDecryptWord (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {sh : α → PartyShare} {ct : α → Ciphertext}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hsh : ComputableInPolyTime sh enc encPartyShare)
    (hct : ComputableInPolyTime ct enc encCiphertext) :
    ComputableInPolyTime (fun a => partialDecryptWord F (d a) (sh a) (ct a)) enc
      encDecryptionShare :=
  ComputableInPolyTime.of_enc_eq
    ((by fun_prop : ComputableInPolyTime (fun a => (sh a).party) enc encNat).prod
      (F.computableInPolyTime_smul_comp hd (by fun_prop) (by fun_prop)))
    fun _ => rfl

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

/-- Fold step accumulating Lagrange-weighted, validated partial decryption `s` into `acc`. -/
@[expose] def combineStep (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (w : ℕ → ℕ)
    (acc : List Bool) (s : DecryptionShare) : List Bool :=
  let zw := F.smul (d, 0, F.encode d (F.generator d))
  let elem := if F.isElem (d, s.shareElem) then s.shareElem else zw
  F.add (d, acc, F.smul (d, w s.party, elem))

/-- Combine partial decryption shares at `0` using Lagrange-at-zero weights modulo `F.order d`,
sanitizing any malformed words to `0` so intermediate accumulator lengths stay polynomially bounded
on arbitrary adversarial inputs. -/
@[expose] def combineDecryptionsWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (shares : List DecryptionShare) : List Bool :=
  shares.foldl
    (combineStep F d
      (PrimeOrderGroupFamily.lagrangeWeightNat (F.order d) (shares.map DecryptionShare.party) · 0))
    (F.smul (d, 0, F.encode d (F.generator d)))

private theorem computableInPolyTime_combineStep (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun q : ((F.Desc × List ℕ) × List Bool) × DecryptionShare =>
        combineStep F q.1.1.1
          (PrimeOrderGroupFamily.lagrangeWeightNat (F.order q.1.1.1) q.1.1.2 · 0)
          q.1.2 q.2)
      (encProd (encProd (encProd F.encDesc (encList encNat)) encBits) encDecryptionShare)
      encBits := by
  let E := encProd (encProd (encProd F.encDesc (encList encNat)) encBits) encDecryptionShare
  have hdStep : ComputableInPolyTime
      (fun q : ((F.Desc × List ℕ) × List Bool) × DecryptionShare => q.1.1.1) E F.encDesc := by
    fun_prop
  have hnodesStep : ComputableInPolyTime
      (fun q : ((F.Desc × List ℕ) × List Bool) × DecryptionShare => q.1.1.2) E
      (encList encNat) := by fun_prop
  have haccStep : ComputableInPolyTime
      (fun q : ((F.Desc × List ℕ) × List Bool) × DecryptionShare => q.1.2) E encBits := by
    fun_prop
  have hptStep : ComputableInPolyTime
      (fun q : ((F.Desc × List ℕ) × List Bool) × DecryptionShare => q.2.party) E encNat := by
    fun_prop
  have hwordStep : ComputableInPolyTime
      (fun q : ((F.Desc × List ℕ) × List Bool) × DecryptionShare => q.2.shareElem) E encBits := by
    fun_prop
  have hzeroStep : ComputableInPolyTime
      (fun q : ((F.Desc × List ℕ) × List Bool) × DecryptionShare =>
        F.smul (q.1.1.1, 0, F.encode q.1.1.1 (F.generator q.1.1.1))) E encBits :=
    (F.toPrimeOrderGroupFamily.computableInPolyTime_encode_zero hdStep).of_enc_eq fun q => by
      simp [F.smul_encode]
  have helemStep : ComputableInPolyTime
      (fun q : ((F.Desc × List ℕ) × List Bool) × DecryptionShare =>
        if F.isElem (q.1.1.1, q.2.shareElem) then q.2.shareElem
        else F.smul (q.1.1.1, 0, F.encode q.1.1.1 (F.generator q.1.1.1))) E encBits :=
    (F.computableInPolyTime_isElem_app hdStep hwordStep).ite' hwordStep hzeroStep
  have hwStep : ComputableInPolyTime
      (fun q : ((F.Desc × List ℕ) × List Bool) × DecryptionShare =>
        PrimeOrderGroupFamily.lagrangeWeightNat (F.order q.1.1.1) q.1.1.2 q.2.party 0) E
      encNat :=
    PrimeOrderGroupFamily.computableInPolyTime_lagrangeWeightNat
      hdStep hnodesStep hptStep (.const 0)
  exact F.computableInPolyTime_add_comp hdStep haccStep
    (F.computableInPolyTime_smul_comp hdStep hwStep helemStep)

/-- `combineDecryptionsWord` is computable in polynomial time on arbitrary share lists. -/
theorem computableInPolyTime_combineDecryptionsWord (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc}
    {shares : α → List DecryptionShare}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hsh : ComputableInPolyTime shares enc (encList encDecryptionShare)) :
    ComputableInPolyTime (fun a => combineDecryptionsWord F (d a) (shares a)) enc encBits := by
  obtain ⟨c, k, hlen⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  have hnodes : ComputableInPolyTime
      (fun a => (shares a).map DecryptionShare.party) enc (encList encNat) := by fun_prop
  have hzero : ComputableInPolyTime
      (fun a => F.smul (d a, 0, F.encode (d a) (F.generator (d a)))) enc encBits := by
    refine (F.toPrimeOrderGroupFamily.computableInPolyTime_encode_zero hd).of_enc_eq fun a => ?_
    simp [F.smul_encode]
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (encP := encProd F.encDesc (encList encNat)) (encA := encDecryptionShare)
    (encL := encList encDecryptionShare) (encB := encBits)
    (par := fun a => (d a, (shares a).map DecryptionShare.party))
    (list := shares)
    (init := fun a => F.smul (d a, 0, F.encode (d a) (F.generator (d a))))
    (step := fun p acc s =>
      combineStep F p.1 (PrimeOrderGroupFamily.lagrangeWeightNat (F.order p.1) p.2 · 0) acc s)
    (hd.prod hnodes) hsh hzero (computableInPolyTime_combineStep F)
    (fun a _ state => state ∈ Set.range (F.encode (d a)))
    (fun a => ⟨0, by simp [F.smul_encode]⟩)
    (fun a _ _ s _ hmem => by
      obtain ⟨g, hg⟩ := hmem
      have helem : ∃ x : F.Carrier (d a),
          F.encode (d a) x =
            if F.isElem (d a, s.shareElem) then s.shareElem
            else F.smul (d a, 0, F.encode (d a) (F.generator (d a))) := by
        split_ifs with his
        · obtain ⟨x, _, hx⟩ := F.exists_decode_eq_some_of_isElem his
          exact ⟨x, hx⟩
        · exact ⟨0, by simp [F.smul_encode]⟩
      obtain ⟨x, hx⟩ := helem
      refine ⟨g + (PrimeOrderGroupFamily.lagrangeWeightNat (F.order (d a))
          ((shares a).map DecryptionShare.party) s.party 0 : ZMod (F.order (d a))) • x, ?_⟩
      simp only [combineStep]
      rw [← hx, ← hg, F.smul_encode, F.add_encode])
    (size := fun a => c * ((F.encDesc (d a)).length + 1) ^ k)
    ((PolyBounded.const c).mul ((hd.polyBounded_length.add (.const 1)).pow k))
    (fun a _ _ _ hmem => by
      obtain ⟨g, hg⟩ := hmem
      simpa [← hg] using hlen (d a) g)).1
  exact hfold.of_enc_eq fun _ => rfl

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
theorem computableInPolyTime_thresholdDecryptWord (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc}
    {shares : α → List DecryptionShare} {ct : α → Ciphertext}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hsh : ComputableInPolyTime shares enc (encList encDecryptionShare))
    (hct : ComputableInPolyTime ct enc encCiphertext) :
    ComputableInPolyTime (fun a => thresholdDecryptWord F (d a) (shares a) (ct a)) enc encBits :=
  F.computableInPolyTime_add_comp hd (by fun_prop)
    (F.computableInPolyTime_smul_comp hd
      (ComputableInPolyTime.binary_sub' (F.computableInPolyTime_order_comp hd) (.const 1))
      (computableInPolyTime_combineDecryptionsWord F hd hsh))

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
