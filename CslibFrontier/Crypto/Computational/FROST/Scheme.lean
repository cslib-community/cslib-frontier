/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation
public import CslibFrontier.Crypto.Computational.SchnorrProtocol
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Crypto.Protocols.FROST
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.PMF
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level FROST threshold Schnorr signature scheme

This module gives the word-level algorithms, polynomial-time / strict-PPT certificates, and
Shamir-threshold completeness bridges for **FROST** (Komlo and Goldberg, SAC 2020) over a
`PrimeOrderGroupFamily`, connecting directly to the algebraic core in
`Cslib.Crypto.Protocols.FROST` and
`CslibFrontier/Crypto/Computational/DiscreteLog/Interpolation.lean`.

## Scope and model

* Party identities are natural numbers `0, …, parties - 1` evaluated at Shamir points
  `1, …, parties` modulo the group order `q = F.order d` (requiring `parties < q`), matching
  `lagrangeWeightNat` in `CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation`.
* Here `threshold` denotes the minimum quorum size (`1 ≤ threshold ≤ parties`), so the Shamir
  sharing polynomial has degree `< threshold` (that is, `threshold - 1` in `Shamir.Params`).
* Random-oracle queries `H_bind` and `H_sig` are multiplexed onto a single shared word random
  oracle via explicit domain-separation tags `false` (`frostBindPayload`) and `true`
  (`frostSigPayload`).
* Incoming corrupted round-1 commitments in a signing session are validated using an external
  polynomial-time group-membership predicate `isElem : F.Desc × List Bool → Bool` characterizing
  `Set.range (F.encode d)`.
* The signing oracle `frostSignSession` models a **single-round, session-scoped non-concurrent**
  trusted-dealer FROST signing query `(quorum, msg, corruptCommits)` returning all honest partial
  commitments and partial signatures at once; static-corruption single-round EUF-CMA security under
  this model reduces to `PrimeOrderGroupFamily.DiscreteLog` in
  `CslibFrontier.Crypto.Computational.FROST.Security`. Interactive two-round / concurrent ROS
  sessions and Pedersen DKG setup remain open (tracked under `#5293`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.FROSTCommitWord`, `FROSTSignReq`, `FROSTShareReply`,
  `FROSTForgeInput`, `decFROSTCommitWord`, `decFROSTSignReq`: word-level wire and interface types
  with encodings and total decoders.
* `Cslib.Crypto.PrimeOrderGroupFamily.frostBindPayload`, `frostSigPayload`: domain-separated
  and injective random-oracle inputs for binding factors and signature challenges.
* `Cslib.Crypto.PrimeOrderGroupFamily.evalPolyMod`, `frostLagrangeWeight`, `frostInterpVK`:
  word-level Shamir polynomial evaluation, Lagrange weights, and exponent-space verification-share
  interpolation.
* `Cslib.Crypto.PrimeOrderGroupFamily.frostKeyGen`, `frostCommitPair`, `frostBoundCommitWord`,
  `frostGroupCommitWord`, `frostPartialSignWord`, `frostVerifyShareWord`, `frostAggregateWord`,
  `frostVerifyWord`, `frostSignSession`: word-level FROST algorithms and certificates.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_frostKeyGen`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isOraclePPTOn_frostVerifyWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isOraclePPTOn_frostSignSession`: native strict PPT /
  oracle-PPT certificates.
* `Cslib.Crypto.PrimeOrderGroupFamily.frostInterpVK_eval`: verification-share interpolation in
  the exponent matches the Shamir polynomial evaluation.
* `Cslib.Crypto.PrimeOrderGroupFamily.frost_honest_completeness`: honest key generation,
  quorum signing, aggregation, and aggregate verification accept with probability `1` against the
  lazy shared ROM.

## References

* C. Komlo, I. Goldberg, *FROST: Flexible Round-Optimized Schnorr Threshold Signatures*, SAC 2020.
* D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6, Section 22.1.
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Protocols Turing.MultiTapeTM
open Cslib.Crypto.Protocols.FROST Cslib.Crypto.Protocols.SecretSharing

/-! ### 1. Wire types, decoders, and domain-separated ROM payloads -/

/-- Word-level FROST round-1 commitment pair `(D_i, E_i)`. -/
structure FROSTCommitWord where
  /-- Encoded hiding commitment `D_i = d_i • g`. -/
  D : List Bool
  /-- Encoded binding commitment `E_i = e_i • g`. -/
  E : List Bool
  deriving DecidableEq

/-- Framing encoding of `FROSTCommitWord`. -/
enc_structure encFROSTCommitWord : FROSTCommitWord where
  D : encBits, E : encBits

/-- Total polynomial-time decoder for `FROSTCommitWord`. -/
def decFROSTCommitWord : Decoder encFROSTCommitWord :=
  (Decoder.bits.pair Decoder.bits).map
    (fun p => ⟨p.1, p.2⟩) (fun c => (c.D, c.E)) (fun _ => rfl) (fun _ => rfl)

/-- Framing encoding of a `(party, commitment)` association list. -/
abbrev encFROSTCommitMap : List (ℕ × FROSTCommitWord) ↪ List Bool :=
  encList (encProd encNat encFROSTCommitWord)

/-- Word-level FROST signing session request `(quorum, msg, corruptCommits)`. -/
structure FROSTSignReq where
  /-- Participating signer party indices. -/
  quorum : List ℕ
  /-- Message word to sign. -/
  msg : List Bool
  /-- Round-1 commitments supplied by statically corrupted signers. -/
  corruptCommits : List (ℕ × FROSTCommitWord)

/-- Framing encoding of `FROSTSignReq`. -/
enc_structure encFROSTSignReq : FROSTSignReq where
  quorum : (encList encNat), msg : encBits, corruptCommits : encFROSTCommitMap

/-- Total polynomial-time decoder for `FROSTSignReq`. -/
def decFROSTSignReq : Decoder encFROSTSignReq :=
  (Decoder.nat.list.pair
    (Decoder.bits.pair (Decoder.nat.pair decFROSTCommitWord).list)).map
    (fun (q, m, cc) => ⟨q, m, cc⟩)
    (fun r => (r.quorum, r.msg, r.corruptCommits))
    (fun _ => rfl) (fun _ => rfl)

/-- Word-level honest signer reply `(party, commit, response)`. -/
structure FROSTShareReply where
  /-- Honest signer party index. -/
  party : ℕ
  /-- Honest signer's round-1 commitment pair `(D_i, E_i)`. -/
  commit : FROSTCommitWord
  /-- Encoded partial signature scalar `z_i`. -/
  response : List Bool

/-- Framing encoding of `FROSTShareReply`. -/
enc_structure encFROSTShareReply : FROSTShareReply where
  party : encNat, commit : encFROSTCommitWord, response : encBits

/-- Input handed to Stage 2 of a FROST forger: group public key word, verification shares
for `0, …, parties - 1`, statically corrupted `(party, share)` pairs, and Stage-1 state. -/
structure FROSTForgeInput where
  /-- Encoded group public key `pk`. -/
  pk : List Bool
  /-- Encoded per-party verification shares `[vk_0, …, vk_{parties - 1}]`. -/
  vks : List (List Bool)
  /-- Statically corrupted secret share pairs `(i, s_i)`. -/
  corruptShares : List (ℕ × ℕ)
  /-- Arbitrary Stage-1 state word passed from corruption selection to Stage 2. -/
  state : List Bool

/-- Framing encoding of `FROSTForgeInput`. -/
enc_structure encFROSTForgeInput : FROSTForgeInput where
  pk : encBits, vks : (encList encBits), corruptShares : (encList (encProd encNat encNat)),
  state : encBits

variable (F : PrimeOrderGroupFamily)

/-- Domain-separated input to `H_bind(i, msg, B)` with prefix tag `false`. Includes `(d, pk)`
and full commitment list `B`. -/
def frostBindPayload (d : F.Desc) (pk : List Bool) (i : ℕ) (msg : List Bool)
    (B : List (ℕ × FROSTCommitWord)) : List Bool :=
  false :: encProd F.encDesc
    (encProd encBits (encProd encNat
      (encProd encBits (encList (encProd encNat encFROSTCommitWord)))))
    (d, pk, i, msg, B)

/-- Domain-separated input to `H_sig(R, pk, msg)` with prefix tag `true`. -/
def frostSigPayload (d : F.Desc) (R pk msg : List Bool) : List Bool :=
  true :: encProd F.encDesc (encProd encBits (encProd encBits encBits)) (d, R, pk, msg)

@[simp]
theorem frostBindPayload_ne_frostSigPayload (d d' : F.Desc) (pk pk' R : List Bool) (i : ℕ)
    (msg msg' : List Bool) (B : List (ℕ × FROSTCommitWord)) :
    F.frostBindPayload d pk i msg B ≠ F.frostSigPayload d' R pk' msg' := by
  simp [frostBindPayload, frostSigPayload]

theorem frostBindPayload_injective {d₁ d₂ : F.Desc} {pk₁ pk₂ msg₁ msg₂ : List Bool} {i₁ i₂ : ℕ}
    {B₁ B₂ : List (ℕ × FROSTCommitWord)}
    (h : F.frostBindPayload d₁ pk₁ i₁ msg₁ B₁ = F.frostBindPayload d₂ pk₂ i₂ msg₂ B₂) :
    d₁ = d₂ ∧ pk₁ = pk₂ ∧ i₁ = i₂ ∧ msg₁ = msg₂ ∧ B₁ = B₂ := by
  simp only [frostBindPayload, List.cons.injEq, true_and] at h
  have hinj := (encProd F.encDesc (encProd encBits (encProd encNat
    (encProd encBits (encList (encProd encNat encFROSTCommitWord)))))).injective h
  simpa [Prod.ext_iff] using hinj

theorem frostSigPayload_injective {d₁ d₂ : F.Desc} {R₁ R₂ pk₁ pk₂ msg₁ msg₂ : List Bool}
    (h : F.frostSigPayload d₁ R₁ pk₁ msg₁ = F.frostSigPayload d₂ R₂ pk₂ msg₂) :
    d₁ = d₂ ∧ R₁ = R₂ ∧ pk₁ = pk₂ ∧ msg₁ = msg₂ := by
  simp only [frostSigPayload, List.cons.injEq, true_and] at h
  have hinj := (encProd F.encDesc (encProd encBits (encProd encBits encBits))).injective h
  simpa [Prod.ext_iff] using hinj

@[fun_prop]
theorem computableInPolyTime_frostBindPayload {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {pk msg : α → List Bool} {i : α → ℕ}
    {B : α → List (ℕ × FROSTCommitWord)}
    (hd : ComputableInPolyTime d enc F.encDesc) (hpk : ComputableInPolyTime pk enc encBits)
    (hi : ComputableInPolyTime i enc encNat) (hmsg : ComputableInPolyTime msg enc encBits)
    (hB : ComputableInPolyTime B enc encFROSTCommitMap) :
    ComputableInPolyTime (fun a => F.frostBindPayload (d a) (pk a) (i a) (msg a) (B a))
      enc encBits := by
  unfold frostBindPayload
  fun_prop

@[fun_prop]
theorem computableInPolyTime_frostSigPayload {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {R pk msg : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hR : ComputableInPolyTime R enc encBits)
    (hpk : ComputableInPolyTime pk enc encBits) (hmsg : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun a => F.frostSigPayload (d a) (R a) (pk a) (msg a))
      enc encBits := by
  unfold frostSigPayload
  fun_prop

/-! ### 2. Modular polynomial evaluation and Lagrange verification-share interpolation -/

/-- Horner evaluation of a coefficient list `coeffs = [a_0, a_1, …]` at `x` modulo `q`. -/
def evalPolyMod (q : ℕ) (coeffs : List ℕ) (x : ℕ) : ℕ :=
  coeffs.reverse.foldl (fun acc a => (a + acc * x) % q) 0

/-- Polynomial over `ZMod q` corresponding to coefficient list `[a_0, a_1, …]`. -/
noncomputable def polyOfCoeffs (q : ℕ) : List ℕ → Polynomial (ZMod q)
  | [] => 0
  | a :: rest => Polynomial.C (a : ZMod q) + polyOfCoeffs q rest * Polynomial.X

@[simp]
theorem polyOfCoeffs_nil (q : ℕ) : polyOfCoeffs q [] = 0 := rfl

@[simp]
theorem polyOfCoeffs_cons (q a : ℕ) (rest : List ℕ) :
    polyOfCoeffs q (a :: rest) =
      Polynomial.C (a : ZMod q) + polyOfCoeffs q rest * Polynomial.X := rfl

theorem evalPolyMod_cast (q : ℕ) (coeffs : List ℕ) (x : ℕ) :
    (evalPolyMod q coeffs x : ZMod q) = (polyOfCoeffs q coeffs).eval (x : ZMod q) := by
  induction coeffs with
  | nil => simp [evalPolyMod]
  | cons a rest ih =>
    simp only [evalPolyMod, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ← evalPolyMod, ih]
    simp [polyOfCoeffs]

theorem evalPolyMod_zero_coeff (q : ℕ) {coeffs : List ℕ} (hne : coeffs ≠ []) :
    (polyOfCoeffs q coeffs).eval 0 = (coeffs.headD 0 : ZMod q) := by
  cases coeffs with
  | nil => exact absurd rfl hne
  | cons a rest => simp [polyOfCoeffs]

private theorem degree_polyOfCoeffs_lt (q : ℕ) {coeffs : List ℕ} (hne : coeffs ≠ []) :
    (polyOfCoeffs q coeffs).degree < coeffs.length := by
  induction coeffs with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [polyOfCoeffs, zero_mul, add_zero, List.length_singleton, Nat.cast_one]
      exact (Polynomial.degree_C_le (a := (a : ZMod q))).trans_lt
        (WithBot.coe_lt_coe.mpr Nat.zero_lt_one)
    | cons b bs =>
      have ih' := ih (by simp)
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.degree_C_le (a := (a : ZMod q))).trans_lt
          (WithBot.coe_lt_coe.mpr (by simp))
      · refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        calc (polyOfCoeffs q (b :: bs)).degree + Polynomial.X.degree
            ≤ (polyOfCoeffs q (b :: bs)).degree + 1 :=
              add_le_add_right Polynomial.degree_X_le _
          _ < ((b :: bs).length : WithBot ℕ) + 1 :=
              WithBot.add_lt_add_right WithBot.coe_ne_bot ih'
          _ = ((a :: b :: bs).length : WithBot ℕ) := by
              simp [List.length_cons]

@[fun_prop]
theorem computableInPolyTime_evalPolyMod {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {coeffs : α → List ℕ} {x : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hcoeffs : ComputableInPolyTime coeffs enc (encList encNat))
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => evalPolyMod (F.order (d a)) (coeffs a) (x a)) enc encNat := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  unfold evalPolyMod
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encNat) (encL := encList encNat) (encB := encNat)
    (encP := encProd F.encDesc encNat)
    (par := fun a => (d a, x a)) (list := fun a => (coeffs a).reverse) (init := fun _ => 0)
    (step := fun p acc coeff => (coeff + acc * p.2) % F.order p.1)
    (hd.prod hx) ((ComputableInPolyTime.listReverse encNat).comp hcoeffs) (.const 0) ?_
    (growth := fun a => (encNat (F.order (d a))).length) hq.polyBounded_length ?_
  · let E := encProd (encProd (encProd F.encDesc encNat) encNat) encNat
    have hq' : ComputableInPolyTime (fun p : ((F.Desc × ℕ) × ℕ) × ℕ => F.order p.1.1.1) E encNat :=
      F.computableInPolyTime_order.comp (by fun_prop)
    exact ComputableInPolyTime.binary_mod' (by fun_prop) hq'
  · intro a state coeff _
    have hlt := Nat.mod_lt (coeff + state * x a) (F.prime_order (d a)).pos
    simp only [encNat_apply, Nat.size_eq_bits_len] at *
    exact (Nat.size_le_size hlt.le).trans (Nat.le_add_left _ _)

/-- Word-level Lagrange weight at `0` for signer `i` in `quorum` over Shamir points `j + 1`. -/
def frostLagrangeWeight (q : ℕ) (quorum : List ℕ) (i : ℕ) : ℕ :=
  lagrangeWeightNat q (quorum.map (· + 1)) (i + 1) 0

@[fun_prop]
theorem computableInPolyTime_frostLagrangeWeight {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {quorum : α → List ℕ} {i : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hquorum : ComputableInPolyTime quorum enc (encList encNat))
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun a => frostLagrangeWeight (F.order (d a)) (quorum a) (i a))
      enc encNat := by
  unfold frostLagrangeWeight
  have hnodes : ComputableInPolyTime (fun a => (quorum a).map (· + 1)) enc (encList encNat) :=
    ComputableInPolyTime.mapWithInput hquorum (by fun_prop)
  exact computableInPolyTime_lagrangeWeightNat hd hnodes (by fun_prop) (.const 0)

theorem shamirNodes_nodup_zmod {q parties : ℕ} [Fact q.Prime] (hp : parties < q)
    {nodes : List ℕ} (hnodup : nodes.Nodup) (hlt : ∀ j ∈ nodes, j < parties) :
    ((nodes.map (· + 1)).map (Nat.cast : ℕ → ZMod q)).Nodup := by
  rw [List.map_map, List.nodup_map_iff_inj_on hnodup]
  intro a ha b hb hab
  have ha' : a + 1 < q := (Nat.succ_le_of_lt (hlt a ha)).trans_lt hp
  have hb' : b + 1 < q := (Nat.succ_le_of_lt (hlt b hb)).trans_lt hp
  have heq : (a + 1) % q = (b + 1) % q := (ZMod.natCast_eq_natCast_iff' _ _ q).mp hab
  rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at heq
  omega

/-- Exponent-space Shamir verification-share interpolation for party `partyIdx`: computes
`λ_0 • pk + (∑_{c ∈ corrupt} λ_{c+1} * s_c) • g` modulo `F.order d`, using only one `F.smul` on
`pkWord` and one modular scalar sum over `corrupt.zip corruptShares`. -/
def frostInterpVK (d : F.Desc) (pkWord : List Bool) (corrupt : List ℕ)
    (corruptShares : List ℕ) (partyIdx : ℕ) : List Bool :=
  let nodes := 0 :: corrupt.map (· + 1)
  let q := F.order d
  let w0 := lagrangeWeightNat q nodes 0 (partyIdx + 1)
  let scalarKnown := (corrupt.zip corruptShares).foldl
    (fun acc p => (acc + lagrangeWeightNat q nodes (p.1 + 1) (partyIdx + 1) * p.2) % q) 0
  F.add (d, F.smul (d, w0, pkWord), F.smul (d, scalarKnown, F.encode d (F.generator d)))

@[fun_prop]
theorem computableInPolyTime_frostInterpVK {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {pkWord : α → List Bool} {corrupt : α → List ℕ}
    {corruptShares : α → List ℕ} {partyIdx : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hpk : ComputableInPolyTime pkWord enc encBits)
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hsh : ComputableInPolyTime corruptShares enc (encList encNat))
    (hidx : ComputableInPolyTime partyIdx enc encNat) :
    ComputableInPolyTime
      (fun a => F.frostInterpVK (d a) (pkWord a) (corrupt a) (corruptShares a) (partyIdx a))
      enc encBits := by
  have hmap : ComputableInPolyTime (fun a => (corrupt a).map (· + 1)) enc (encList encNat) :=
    ComputableInPolyTime.mapWithInput hcorr (by fun_prop)
  have hnodes : ComputableInPolyTime
      (fun a => 0 :: (corrupt a).map (· + 1)) enc (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp ((ComputableInPolyTime.const 0).prod hmap)
  have hw0 : ComputableInPolyTime
      (fun a => lagrangeWeightNat (F.order (d a)) (0 :: (corrupt a).map (· + 1)) 0
        (partyIdx a + 1)) enc encNat :=
    computableInPolyTime_lagrangeWeightNat hd hnodes (.const 0) (by fun_prop)
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  have hzip : ComputableInPolyTime (fun a => (corrupt a).zip (corruptShares a))
      enc (encList (encProd encNat encNat)) :=
    (ComputableInPolyTime.zip encNat encNat).comp (hcorr.prod hsh)
  have hpar : ComputableInPolyTime (fun a => (d a, 0 :: (corrupt a).map (· + 1), partyIdx a + 1))
      enc (encProd F.encDesc (encProd (encList encNat) encNat)) :=
    hd.prod (hnodes.prod (by fun_prop))
  have hfold : ComputableInPolyTime
      (fun a => ((corrupt a).zip (corruptShares a)).foldl
        (fun acc p => (acc + lagrangeWeightNat (F.order (d a))
          (0 :: (corrupt a).map (· + 1)) (p.1 + 1) (partyIdx a + 1) * p.2) % F.order (d a)) 0)
      enc encNat := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encProd encNat encNat) (encL := encList (encProd encNat encNat))
      (encB := encNat) (encP := encProd F.encDesc (encProd (encList encNat) encNat))
      (par := fun a => (d a, 0 :: (corrupt a).map (· + 1), partyIdx a + 1))
      (list := fun a => (corrupt a).zip (corruptShares a)) (init := fun _ => 0)
      (step := fun p acc item =>
        (acc + lagrangeWeightNat (F.order p.1) p.2.1 (item.1 + 1) p.2.2 * item.2) % F.order p.1)
      hpar hzip (.const 0) ?_
      (growth := fun a => (encNat (F.order (d a))).length) hq.polyBounded_length ?_
    · let E := encProd (encProd (encProd F.encDesc (encProd (encList encNat) encNat)) encNat)
        (encProd encNat encNat)
      have hq' : ComputableInPolyTime
          (fun x : ((F.Desc × List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => F.order x.1.1.1) E encNat :=
        F.computableInPolyTime_order.comp (by fun_prop)
      have hlw : ComputableInPolyTime
          (fun x : ((F.Desc × List ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
            lagrangeWeightNat (F.order x.1.1.1) x.1.1.2.1 (x.2.1 + 1) x.1.1.2.2) E encNat :=
        computableInPolyTime_lagrangeWeightNat
          (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      exact ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_add' (by fun_prop)
          (ComputableInPolyTime.binary_mul' hlw (by fun_prop))) hq'
    · intro a state item _
      have hlt := Nat.mod_lt
        (state + lagrangeWeightNat (F.order (d a)) (0 :: (corrupt a).map (· + 1))
          (item.1 + 1) (partyIdx a + 1) * item.2)
        (F.prime_order (d a)).pos
      simp only [encNat_apply, Nat.size_eq_bits_len] at *
      exact (Nat.size_le_size hlt.le).trans (Nat.le_add_left _ _)
  unfold frostInterpVK
  dsimp only
  exact F.computableInPolyTime_add_comp hd
    (F.computableInPolyTime_smul_comp hd hw0 hpk)
    (F.computableInPolyTime_smul_comp hd hfold (F.computableInPolyTime_encode_generator hd))

theorem frostInterpVK_mem_range (d : F.Desc) {pkWord : List Bool}
    (hpk : pkWord ∈ Set.range (F.encode d)) (corrupt : List ℕ) (corruptShares : List ℕ)
    (partyIdx : ℕ) :
    F.frostInterpVK d pkWord corrupt corruptShares partyIdx ∈ Set.range (F.encode d) := by
  obtain ⟨pk, rfl⟩ := hpk
  refine ⟨(lagrangeWeightNat (F.order d) (0 :: corrupt.map (· + 1)) 0 (partyIdx + 1) :
      ZMod (F.order d)) • pk +
    (((corrupt.zip corruptShares).foldl
      (fun acc p => (acc + lagrangeWeightNat (F.order d) (0 :: corrupt.map (· + 1))
        (p.1 + 1) (partyIdx + 1) * p.2) % F.order d) 0 : ℕ) : ZMod (F.order d)) •
      F.generator d, ?_⟩
  simp only [frostInterpVK, F.smul_encode, F.add_encode]

private theorem foldl_interp_cast {q : ℕ} (nodes : List ℕ) (x : ℕ) (acc : ℕ)
    (pairs : List (ℕ × ℕ)) :
    ((pairs.foldl (fun a p => (a + lagrangeWeightNat q nodes (p.1 + 1) x * p.2) % q) acc : ℕ) :
        ZMod q) =
      (acc : ZMod q) +
        (pairs.map fun p => (lagrangeWeightNat q nodes (p.1 + 1) x : ZMod q) * p.2).sum := by
  induction pairs generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ZMod.natCast_mod, Nat.cast_add,
      Nat.cast_mul, add_assoc]

theorem frostInterpVK_eval (d : F.Desc) {parties : ℕ} (hp : parties < F.order d)
    {corrupt : List ℕ} (hnodup : corrupt.Nodup) (hlt : ∀ c ∈ corrupt, c < parties)
    (f : Polynomial (ZMod (F.order d))) (hf : f.degree < 1 + corrupt.length)
    (corruptShares : List ℕ) (hlen : corruptShares.length = corrupt.length)
    (hmatch : ∀ k (hk : k < corrupt.length),
      (corruptShares[k]'(hlen.symm ▸ hk) : ZMod (F.order d)) =
        f.eval (corrupt[k] + 1 : ZMod (F.order d)))
    (partyIdx : ℕ) :
    F.frostInterpVK d (F.encode d (f.eval 0 • F.generator d)) corrupt corruptShares partyIdx =
      F.encode d (f.eval (partyIdx + 1 : ZMod (F.order d)) • F.generator d) := by
  let q := F.order d
  let nodes := 0 :: corrupt.map (· + 1)
  have hnodup' : (nodes.map (Nat.cast : ℕ → ZMod q)).Nodup := by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, shamirNodes_nodup_zmod hp hnodup hlt⟩
    simp only [List.mem_map, not_exists, not_and]
    rintro _ ⟨c, hc, rfl⟩ heq
    have hc1 : c + 1 < q := (Nat.succ_le_of_lt (hlt c hc)).trans_lt hp
    have hc0 : 0 = (c + 1) % q := (ZMod.natCast_eq_natCast_iff' 0 (c + 1) q).mp heq.symm
    rw [Nat.mod_eq_of_lt hc1] at hc0
    omega
  have hdeg : f.degree < nodes.length := by simpa [nodes, add_comm] using hf
  have heval := eval_eq_sum_lagrangeWeightNat_mul_eval (q := q) hnodup' hdeg (partyIdx + 1)
  have hzip : ((corrupt.zip corruptShares).map fun p =>
      (lagrangeWeightNat q nodes (p.1 + 1) (partyIdx + 1) : ZMod q) * p.2) =
      ((corrupt.map (· + 1)).map fun j =>
        (lagrangeWeightNat q nodes j (partyIdx + 1) : ZMod q) * f.eval (j : ZMod q)) := by
    refine List.ext_getElem (by simp [hlen]) fun k hk₁ _ => ?_
    simp only [List.length_map, List.length_zip, hlen, min_self] at hk₁
    simp only [List.getElem_map, List.getElem_zip, Nat.cast_add, Nat.cast_one]
    rw [hmatch k hk₁]
  simp only [frostInterpVK, F.smul_encode, F.add_encode]
  rw [foldl_interp_cast, Nat.cast_zero, zero_add, hzip, ← mul_smul, ← add_smul]
  congr 1
  have hsum := heval.symm
  simp only [nodes, q, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons,
    List.map_map, Function.comp_def, Nat.cast_zero] at hsum ⊢
  rw [← hsum]

/-! ### 3. Word-level FROST algorithms and certificates -/

/-- Honest Shamir-threshold FROST key generation on `(n, d, parties, threshold)`: samples
`threshold` coefficients via `sampleExp` to define a sharing polynomial `f` of degree
`< threshold`, and returns `(pk, vks, shares)` with `pk = f(0) • g`,
`shares = [f(1), …, f(parties)]`, and `vks = [f(1) • g, …, f(parties) • g]`. -/
noncomputable def frostKeyGen (n : ℕ) (d : F.Desc) (parties threshold : ℕ) :
    ProbComp (List Bool × List (List Bool) × List ℕ) := do
  let coeffs ← OracleComp.replicate threshold (F.sampleExp n d)
  let sk := coeffs.headD 0 % F.order d
  let pk := F.smul (d, sk, F.encode d (F.generator d))
  let shares := (List.range parties).map fun i => evalPolyMod (F.order d) coeffs (i + 1)
  let vks := shares.map fun s => F.smul (d, s, F.encode d (F.generator d))
  return (pk, vks, shares)

theorem isPPTOn_frostKeyGen :
    IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary)))
      (encProd encBits (encProd (encList encBits) (encList encNat)))
      (fun p : ℕ × F.Desc × ℕ × ℕ => F.frostKeyGen p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let E := encProd encUnary (encProd F.encDesc (encProd encUnary encUnary))
  have hsingle : IsPPTOn E encNat
      (fun p : ℕ × F.Desc × ℕ × ℕ => F.sampleExp p.1 p.2.1) :=
    F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
  have hrep : IsPPTOn E (encList encNat)
      (fun p : ℕ × F.Desc × ℕ × ℕ => OracleComp.replicate p.2.2.2 (F.sampleExp p.1 p.2.1)) :=
    IsPPTOn.replicate hsingle (count := fun p => p.2.2.2) (by fun_prop)
  refine IsPPTOn.bind_with hrep ?_
  let E₁ := encProd E (encList encNat)
  have hq : ComputableInPolyTime (fun p : (ℕ × F.Desc × ℕ × ℕ) × List ℕ => F.order p.1.2.1)
      E₁ encNat := F.computableInPolyTime_order.comp (by fun_prop)
  have hsk : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × ℕ × ℕ) × List ℕ => p.2.headD 0 % F.order p.1.2.1) E₁ encNat :=
    ComputableInPolyTime.binary_mod' (by fun_prop) hq
  have hrange : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × ℕ × ℕ) × List ℕ => List.range p.1.2.2.1) E₁ (encList encNat) :=
    ComputableInPolyTime.range_binary.comp (by fun_prop)
  have hshares : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × ℕ × ℕ) × List ℕ =>
        (List.range p.1.2.2.1).map fun i => evalPolyMod (F.order p.1.2.1) p.2 (i + 1))
      E₁ (encList encNat) :=
    ComputableInPolyTime.mapWithInput hrange (by fun_prop)
  have hvks : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × ℕ × ℕ) × List ℕ =>
        ((List.range p.1.2.2.1).map fun i => evalPolyMod (F.order p.1.2.1) p.2 (i + 1)).map
          fun s => F.smul (p.1.2.1, s, F.encode p.1.2.1 (F.generator p.1.2.1)))
      E₁ (encList encBits) :=
    ComputableInPolyTime.mapWithInput hshares (by fun_prop)
  have hpk : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × ℕ × ℕ) × List ℕ =>
        F.smul (p.1.2.1, p.2.headD 0 % F.order p.1.2.1,
          F.encode p.1.2.1 (F.generator p.1.2.1)))
      E₁ encBits :=
    F.computableInPolyTime_smul_comp (by fun_prop) hsk (by fun_prop)
  exact ComputableInPolyTime.isPPTOn (by fun_prop)

/-- Word-level round-1 commitment pair `(d • g, e • g)`. -/
def frostCommitPair (d : F.Desc) (dNonce eNonce : ℕ) : FROSTCommitWord :=
  ⟨F.smul (d, dNonce % F.order d, F.encode d (F.generator d)),
    F.smul (d, eNonce % F.order d, F.encode d (F.generator d))⟩

theorem frostCommitPair_encode (d : F.Desc) (dNonce eNonce : ℕ) :
    F.frostCommitPair d dNonce eNonce =
      let cp := commitNonces (F.generator d) (⟨dNonce, eNonce⟩ : NoncePair (F.order d))
      ⟨F.encode d cp.D, F.encode d cp.E⟩ := by
  simp [frostCommitPair, commitNonces, F.smul_encode]

@[fun_prop]
theorem computableInPolyTime_frostCommitPair {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {dNonce eNonce : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hdn : ComputableInPolyTime dNonce enc encNat)
    (hen : ComputableInPolyTime eNonce enc encNat) :
    ComputableInPolyTime (fun a => F.frostCommitPair (d a) (dNonce a) (eNonce a))
      enc encFROSTCommitWord := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  have hdmod : ComputableInPolyTime (fun a => dNonce a % F.order (d a)) enc encNat :=
    ComputableInPolyTime.binary_mod' hdn hq
  have hemod : ComputableInPolyTime (fun a => eNonce a % F.order (d a)) enc encNat :=
    ComputableInPolyTime.binary_mod' hen hq
  unfold frostCommitPair
  fun_prop

/-- Simulated round-1 commitment pair `(u • g - (c * lam) • vk, e • g)` without secret share. -/
def frostSimCommitPair (d : F.Desc) (vk : List Bool) (uNonce eNonce lam c : ℕ) :
    FROSTCommitWord :=
  ⟨F.add (d, F.smul (d, uNonce % F.order d, F.encode d (F.generator d)),
      F.smul (d, (F.order d - (c * lam) % F.order d) % F.order d, vk)),
    F.smul (d, eNonce % F.order d, F.encode d (F.generator d))⟩

theorem frostSimCommitPair_encode (d : F.Desc) (vk : F.Carrier d) (uNonce eNonce lam c : ℕ) :
    F.frostSimCommitPair d (F.encode d vk) uNonce eNonce lam c =
      let st := simShareTranscript (F.generator d) vk 0 (lam : ZMod (F.order d))
        (c : ZMod (F.order d)) (uNonce : ZMod (F.order d)) (eNonce : ZMod (F.order d))
      ⟨F.encode d st.commit.D, F.encode d st.commit.E⟩ := by
  simp only [frostSimCommitPair, simShareTranscript, F.smul_encode, F.add_encode, ZMod.natCast_mod,
    ZMod.natCast_sub_mod_eq_neg, zero_smul, sub_zero, neg_smul, ← sub_eq_add_neg, Nat.cast_mul]

@[fun_prop]
theorem computableInPolyTime_frostSimCommitPair {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {vk : α → List Bool} {uNonce eNonce lam c : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hvk : ComputableInPolyTime vk enc encBits)
    (hu : ComputableInPolyTime uNonce enc encNat) (he : ComputableInPolyTime eNonce enc encNat)
    (hlam : ComputableInPolyTime lam enc encNat) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime
      (fun a => F.frostSimCommitPair (d a) (vk a) (uNonce a) (eNonce a) (lam a) (c a))
      enc encFROSTCommitWord := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  have humod : ComputableInPolyTime (fun a => uNonce a % F.order (d a)) enc encNat :=
    ComputableInPolyTime.binary_mod' hu hq
  have hemod : ComputableInPolyTime (fun a => eNonce a % F.order (d a)) enc encNat :=
    ComputableInPolyTime.binary_mod' he hq
  have hneg : ComputableInPolyTime
      (fun a => (F.order (d a) - (c a * lam a) % F.order (d a)) % F.order (d a)) enc encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_sub' hq (ComputableInPolyTime.binary_mod' (by fun_prop) hq))
      hq
  unfold frostSimCommitPair
  fun_prop

/-- Word-level bound commitment `D + rho • E`. -/
def frostBoundCommitWord (d : F.Desc) (cp : FROSTCommitWord) (rho : ℕ) : List Bool :=
  F.add (d, cp.D, F.smul (d, rho, cp.E))

theorem frostBoundCommitWord_encode (d : F.Desc) (cp : CommitPair (F.Carrier d)) (rho : ℕ) :
    F.frostBoundCommitWord d ⟨F.encode d cp.D, F.encode d cp.E⟩ rho =
      F.encode d (boundCommit cp (rho : ZMod (F.order d))) := by
  simp [frostBoundCommitWord, boundCommit, F.smul_encode, F.add_encode]

/-- Aggregate group commitment word `∑ (D_i + rho_i • E_i)` over pairs `(commit, rho)`.
Guards every step with `isElem` so `ComputableInPolyTime` holds on arbitrary input words while
matching exact group addition on canonical inputs. -/
def frostGroupCommitWord (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (items : List (FROSTCommitWord × ℕ)) : List Bool :=
  items.foldl (fun acc (cp, rho) =>
    if isElem (d, cp.D) && isElem (d, cp.E) then
      F.add (d, acc, F.frostBoundCommitWord d cp rho)
    else acc) (F.encode d 0)

theorem computableInPolyTime_frostGroupCommitWord {α : Type} {enc : α ↪ List Bool}
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    {d : α → F.Desc} {items : α → List (FROSTCommitWord × ℕ)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hitems : ComputableInPolyTime items enc (encList (encProd encFROSTCommitWord encNat))) :
    ComputableInPolyTime (fun a => F.frostGroupCommitWord isElem (d a) (items a)) enc encBits := by
  obtain ⟨c, k, hlen⟩ := F.exists_length_encode_le
  have hzero : ComputableInPolyTime (fun a => F.encode (d a) 0) enc encBits :=
    F.computableInPolyTime_encode_zero hd
  have hstep : ComputableInPolyTime
      (fun p : (F.Desc × List Bool) × (FROSTCommitWord × ℕ) =>
        if isElem (p.1.1, p.2.1.D) && isElem (p.1.1, p.2.1.E) then
          F.add (p.1.1, p.1.2, F.frostBoundCommitWord p.1.1 p.2.1 p.2.2)
        else p.1.2)
      (encProd (encProd F.encDesc encBits) (encProd encFROSTCommitWord encNat)) encBits := by
    let S := (F.Desc × List Bool) × (FROSTCommitWord × ℕ)
    let encS : S ↪ List Bool :=
      encProd (encProd F.encDesc encBits) (encProd encFROSTCommitWord encNat)
    have his (proj : FROSTCommitWord → List Bool)
        (hp : ComputableInPolyTime proj encFROSTCommitWord encBits) :
        ComputableInPolyTime (fun p : S => isElem (p.1.1, proj p.2.1)) encS encBool :=
      hisElem.comp ((by fun_prop : ComputableInPolyTime (fun p : S => p.1.1) encS F.encDesc).prod
        (hp.comp (by fun_prop)))
    have _ := his FROSTCommitWord.D (by fun_prop)
    have _ := his FROSTCommitWord.E (by fun_prop)
    unfold frostBoundCommitWord
    exact ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop)
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (encP := F.encDesc) (encA := encProd encFROSTCommitWord encNat) (encL := encList _)
    (encB := encBits) (par := d) (list := items) (init := fun a => F.encode (d a) 0)
    (step := fun d acc item =>
      if isElem (d, item.1.D) && isElem (d, item.1.E) then
        F.add (d, acc, F.frostBoundCommitWord d item.1 item.2)
      else acc)
    hd hitems hzero hstep (fun a _ state => state ∈ Set.range (F.encode (d a)))
    (fun a => ⟨0, rfl⟩) ?_
    (size := fun a => c * ((F.encDesc (d a)).length + 1) ^ k)
    ((PolyBounded.const c).mul ((hd.polyBounded_length.add (.const 1)).pow k)) ?_).1
  · exact hfold
  · rintro a _ state item _ ⟨g, rfl⟩
    by_cases hvalid : isElem (d a, item.1.D) && isElem (d a, item.1.E)
    · simp only [hvalid, ↓reduceIte]
      obtain ⟨D, hD⟩ := (hmem _ _).mp (Bool.and_eq_true_iff.mp hvalid).1
      obtain ⟨E, hE⟩ := (hmem _ _).mp (Bool.and_eq_true_iff.mp hvalid).2
      unfold frostBoundCommitWord
      rw [← hD, ← hE]
      exact ⟨g + (D + (item.2 : ZMod (F.order (d a))) • E),
        by simp [F.smul_encode, F.add_encode]⟩
    · simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
      exact ⟨g, rfl⟩
  · rintro a _ _ _ ⟨g, rfl⟩
    simpa using hlen (d a) g

private theorem foldl_frostGroupCommit_encode {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : F.Desc) (init : F.Carrier d)
    (items : List (CommitPair (F.Carrier d) × ℕ)) :
    (items.map fun p => ((⟨F.encode d p.1.D, F.encode d p.1.E⟩ : FROSTCommitWord), p.2)).foldl
        (fun acc (cp, rho) =>
          if isElem (d, cp.D) && isElem (d, cp.E) then
            F.add (d, acc, F.frostBoundCommitWord d cp rho)
          else acc) (F.encode d init) =
      F.encode d (init + (items.map fun p =>
        boundCommit p.1 (p.2 : ZMod (F.order d))).sum) := by
  induction items generalizing init with
  | nil => simp
  | cons item rest ih =>
    have hD : isElem (d, F.encode d item.1.D) = true := (hmem d _).mpr ⟨item.1.D, rfl⟩
    have hE : isElem (d, F.encode d item.1.E) = true := (hmem d _).mpr ⟨item.1.E, rfl⟩
    simp only [List.map_cons, List.foldl_cons, hD, hE, Bool.and_self, ↓reduceIte,
      frostBoundCommitWord_encode, F.add_encode, List.sum_cons]
    have hrec := ih (init + boundCommit item.1 (item.2 : ZMod (F.order d)))
    rwa [add_assoc] at hrec

theorem frostGroupCommitWord_encode {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : F.Desc) (items : List (CommitPair (F.Carrier d) × ℕ)) :
    F.frostGroupCommitWord isElem d
        (items.map fun p => ((⟨F.encode d p.1.D, F.encode d p.1.E⟩ : FROSTCommitWord), p.2)) =
      F.encode d (items.map fun p => boundCommit p.1 (p.2 : ZMod (F.order d))).sum := by
  simpa [frostGroupCommitWord, zero_add] using foldl_frostGroupCommit_encode F hmem d 0 items

/-- Word-level partial-signature scalar `d + e * ρ + λ * s * c` modulo `q`. -/
def frostPartialSignScalar (q dNonce eNonce rho lam share c : ℕ) : ℕ :=
  (dNonce + eNonce * rho + lam * share * c) % q

/-- Word-level partial signature `((d + e * ρ + λ * s * c) % q).bits`. -/
def frostPartialSignWord (d : F.Desc) (dNonce eNonce rho lam share c : ℕ) : List Bool :=
  (frostPartialSignScalar (F.order d) dNonce eNonce rho lam share c).bits

@[fun_prop]
theorem computableInPolyTime_frostPartialSignWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {dN eN rho lam share c : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hdn : ComputableInPolyTime dN enc encNat)
    (hen : ComputableInPolyTime eN enc encNat) (hrho : ComputableInPolyTime rho enc encNat)
    (hlam : ComputableInPolyTime lam enc encNat) (hsh : ComputableInPolyTime share enc encNat)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => F.frostPartialSignWord (d a) (dN a) (eN a) (rho a) (lam a)
      (share a) (c a)) enc encBits := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  unfold frostPartialSignWord frostPartialSignScalar
  exact ComputableInPolyTime.natBits.comp (ComputableInPolyTime.binary_mod' (by fun_prop) hq)

theorem frostPartialSignWord_encode (d : F.Desc) (dNonce eNonce rho lam share c : ℕ) :
    F.frostPartialSignWord d dNonce eNonce rho lam share c =
      F.encScalar d (partialSign (⟨dNonce, eNonce⟩ : NoncePair (F.order d))
        rho lam share c) := by
  simp only [frostPartialSignWord, frostPartialSignScalar, encScalar,
    Function.Embedding.coeFn_mk, encNat_apply, partialSign, effectiveNonce]
  congr 1
  simp only [← ZMod.val_natCast, Nat.cast_add, Nat.cast_mul]

/-- Word-level individual share verification reusing `F.encodeSchnorrVerify`: checks
`boundCommit cp rho = z • g - (c * lam) • vk`. -/
def frostVerifyShareWord (d : F.Desc) (cp : FROSTCommitWord) (rho lam c : ℕ)
    (vk zWord : List Bool) : Bool :=
  F.encodeSchnorrVerify d vk (F.frostBoundCommitWord d cp rho) ((c * lam).bits) zWord

theorem frostVerifyShareWord_encode_iff (d : F.Desc) (cp : CommitPair (F.Carrier d))
    (rho lam c : ℕ) (vk : F.Carrier d) (z : ZMod (F.order d)) :
    F.frostVerifyShareWord d ⟨F.encode d cp.D, F.encode d cp.E⟩ rho lam c (F.encode d vk)
        z.val.bits = true ↔
      verifyShare (F.generator d) cp rho lam c vk z := by
  rw [frostVerifyShareWord, frostBoundCommitWord_encode, F.encodeSchnorrVerify_eq_true_iff]
  simp only [(F.encode_injective d).eq_iff, ofBits_bits, ZMod.natCast_zmod_val, Nat.cast_mul,
    verifyShare]
  exact ⟨fun h => eq_add_of_sub_eq h.symm, fun h => eq_sub_of_add_eq h.symm⟩

/-- Word-level aggregate signature `(R, (∑ z_i) % q)` encoded as `encProd encBits encBits`. -/
def frostAggregateWord (d : F.Desc) (R : List Bool) (zs : List (List Bool)) : List Bool :=
  let sumZ := zs.foldl (fun acc zw => (acc + ofBits zw) % F.order d) 0
  encProd encBits encBits (R, sumZ.bits)

private theorem foldl_aggregate_lt (q : ℕ) (hq : 0 < q) (acc : ℕ) (hacc : acc < q)
    (zs : List (List Bool)) :
    zs.foldl (fun a zw => (a + ofBits zw) % q) acc < q := by
  induction zs generalizing acc with
  | nil => exact hacc
  | cons zw rest ih => exact ih _ (Nat.mod_lt _ hq)

private theorem foldl_aggregate_cast (q : ℕ) [NeZero q] (acc : ℕ) (zs : List (ZMod q)) :
    (((zs.map (fun z => z.val.bits)).foldl (fun a zw => (a + ofBits zw) % q) acc : ℕ) :
        ZMod q) =
      (acc : ZMod q) + zs.sum := by
  induction zs generalizing acc with
  | nil => simp
  | cons z rest ih =>
    rw [List.map_cons, List.foldl_cons, ih, ofBits_bits, ZMod.natCast_mod, Nat.cast_add,
      ZMod.natCast_zmod_val, List.sum_cons, add_assoc]

theorem frostAggregateWord_encode (d : F.Desc) (R : F.Carrier d) (zs : List (ZMod (F.order d))) :
    F.frostAggregateWord d (F.encode d R) (zs.map fun z => z.val.bits) =
      let sig : Sig (F.Carrier d) (F.order d) := ⟨R, zs.sum⟩
      encProd encBits encBits (F.encode d sig.R, F.encScalar d sig.z) := by
  have hlt : (zs.map fun z => z.val.bits).foldl
      (fun acc zw => (acc + ofBits zw) % F.order d) 0 < F.order d :=
    foldl_aggregate_lt (F.order d) (F.prime_order d).pos 0 (F.prime_order d).pos _
  simp only [frostAggregateWord, encScalar, Function.Embedding.coeFn_mk, encNat_apply]
  congr 1
  congr 1
  congr 1
  rw [← ZMod.val_natCast_of_lt hlt, foldl_aggregate_cast, Nat.cast_zero, zero_add]

/-- Word-level FROST verification in the ROM: decodes `(R, z)` via the total pair decoder, queries
`H_sig(R, pk, msg)` truncated to `width` bits, and checks `F.encodeSchnorrVerify`. -/
def frostVerifyWord (d : F.Desc) (width : ℕ) (pk msg sig : List Bool) :
    WordOracleComp Unit Bool := do
  let tz := (Decoder.bits.pair Decoder.bits).decode sig
  let c ← List.take width <$> ProbOracleComp.query ((), F.frostSigPayload d tz.1 pk msg)
  return F.encodeSchnorrVerify d pk tz.1 c tz.2

theorem isOraclePPTOn_frostVerifyWord :
    IsOraclePPTOn
      (encProd F.encDesc (encProd encUnary (encProd encBits (encProd encBits encBits))))
      encBool (fun p : F.Desc × ℕ × List Bool × List Bool × List Bool =>
        F.frostVerifyWord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  ppt [frostVerifyWord]

theorem frostVerifyWord_encode_eq (d : F.Desc) (width : ℕ) (pk : F.Carrier d)
    (msg : List Bool) (sig : Sig (F.Carrier d) (F.order d)) {Store : Type}
    (handler : Unit × List Bool → StateT Store PMF (List Bool)) (st : Store)
    (cBits : List Bool) (store' : Store)
    (hdet : handler ((), F.frostSigPayload d (F.encode d sig.R) (F.encode d pk) msg) st =
      PMF.pure (cBits, store')) :
    ProbOracleComp.runWith handler
        (F.frostVerifyWord d width (F.encode d pk) msg
          (encProd encBits encBits (F.encode d sig.R, F.encScalar d sig.z))) st =
      PMF.pure
        (decide (verify (F.generator d)
          (fun R' pk' m' =>
            if R' = sig.R ∧ pk' = pk ∧ m' = msg then
              (ofBits (cBits.take width) : ZMod (F.order d))
            else 0)
          pk msg sig), store') := by
  simp only [frostVerifyWord, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, hdet, _root_.PMF.pure_map,
    _root_.PMF.pure_bind, (Decoder.bits.pair Decoder.bits).decode_enc, encScalar,
    Function.Embedding.coeFn_mk, encNat_apply]
  congr 2
  rw [Bool.eq_iff_iff, F.encodeSchnorrVerify_eq_true_iff, decide_eq_true_eq]
  simp only [Prod.map_fst, (F.encode_injective d).eq_iff, ofBits_bits, ZMod.natCast_zmod_val,
    verify, ↓reduceIte, and_self, eq_sub_iff_add_eq, eq_comm]

/-! ### 4. Session-scoped non-concurrent signing oracle and completeness -/

/-- Check that `quorum` has no duplicates, every index lies below `parties`, and its size is in
`[threshold, parties]`. -/
def frostQuorumValid (parties threshold : ℕ) (quorum : List ℕ) : Bool :=
  quorum.all (fun i => decide (quorum.count i = 1) && decide (i < parties)) &&
    decide (threshold ≤ quorum.length) && decide (quorum.length ≤ parties)

theorem frostQuorumValid_iff (parties threshold : ℕ) (quorum : List ℕ) :
    frostQuorumValid parties threshold quorum = true ↔
      quorum.Nodup ∧ (∀ i ∈ quorum, i < parties) ∧
        threshold ≤ quorum.length ∧ quorum.length ≤ parties := by
  simp only [frostQuorumValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.nodup_iff_count_eq_one, and_assoc]
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2, h1, h2⟩
  · rintro ⟨hn, hl, h1, h2⟩
    exact ⟨fun i hi => ⟨hn i hi, hl i hi⟩, h1, h2⟩

/-- Computability helper for duplicate-free bounded index lists `< parties`. -/
theorem computableInPolyTime_nodupBoundList {α : Type} {enc : α ↪ List Bool}
    {parties : α → ℕ} {xs : α → List ℕ}
    (hp : ComputableInPolyTime parties enc encUnary)
    (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime
      (fun a => (xs a).all fun i => decide ((xs a).count i = 1) && decide (i < parties a))
      enc encBool := by
  have hpBin : ComputableInPolyTime parties enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hp
  let encPar := encProd encNat (encList encNat)
  have hcount : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => decide (p.1.2.count p.2 = 1))
      (encProd encPar encNat) encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.countWithInput (by fun_prop) (by fun_prop))
      (ComputableInPolyTime.const 1)
  have hlt : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => decide (p.2 < p.1.1))
      (encProd encPar encNat) encBool :=
    ComputableInPolyTime.binary_lt' (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.allWith
    (test := fun p : (ℕ × List ℕ) × ℕ => decide (p.1.2.count p.2 = 1) && decide (p.2 < p.1.1))
    (ComputableInPolyTime.bool_and.comp (hcount.prod hlt)) (hpBin.prod hxs) hxs

@[fun_prop]
theorem computableInPolyTime_frostQuorumValid {α : Type} {enc : α ↪ List Bool}
    {parties threshold : α → ℕ} {quorum : α → List ℕ}
    (hp : ComputableInPolyTime parties enc encUnary)
    (ht : ComputableInPolyTime threshold enc encUnary)
    (hq : ComputableInPolyTime quorum enc (encList encNat)) :
    ComputableInPolyTime (fun a => frostQuorumValid (parties a) (threshold a) (quorum a))
      enc encBool := by
  unfold frostQuorumValid
  have hall := computableInPolyTime_nodupBoundList hp hq
  have hlen : ComputableInPolyTime (fun a => (quorum a).length) enc encUnary :=
    (ComputableInPolyTime.length encNat).comp hq
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      (hall.prod (ComputableInPolyTime.unary_le' ht hlen))).prod
      (ComputableInPolyTime.unary_le' hlen hp))

/-- Look up party `i`'s commitment pair in `corruptCommits`. -/
def frostLookupCommit (corruptCommits : List (ℕ × FROSTCommitWord)) (i : ℕ) : FROSTCommitWord :=
  (corruptCommits.lookup i).getD ⟨[], []⟩

@[fun_prop]
theorem computableInPolyTime_frostLookupCommit {α : Type} {enc : α ↪ List Bool}
    {cc : α → List (ℕ × FROSTCommitWord)} {i : α → ℕ}
    (hcc : ComputableInPolyTime cc enc encFROSTCommitMap)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun a => frostLookupCommit (cc a) (i a)) enc encFROSTCommitWord := by
  unfold frostLookupCommit
  fun_prop

/-- Validate that every corrupted party `i ∈ quorum` (`corrupt.contains i`) has a canonical group
commitment pair in `corruptCommits` accepted by `isElem`. -/
def frostCorruptCommitsValid (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (corrupt quorum : List ℕ) (corruptCommits : List (ℕ × FROSTCommitWord)) : Bool :=
  quorum.all fun i =>
    if corrupt.contains i then
      match corruptCommits.lookup i with
      | some cp => isElem (d, cp.D) && isElem (d, cp.E)
      | none => false
    else true

private theorem frostCorruptCommitsValid_eq_all (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (corrupt quorum : List ℕ) (corruptCommits : List (ℕ × FROSTCommitWord)) :
    F.frostCorruptCommitsValid isElem d corrupt quorum corruptCommits =
      quorum.all (fun i =>
        !corrupt.contains i ||
          ((corruptCommits.lookup i).isSome &&
            isElem (d, (frostLookupCommit corruptCommits i).D) &&
            isElem (d, (frostLookupCommit corruptCommits i).E))) := by
  unfold frostCorruptCommitsValid frostLookupCommit
  congr 1 with i
  cases h : corrupt.contains i
  · simp
  · simp only [Bool.not_true, Bool.false_or, ↓reduceIte]
    cases corruptCommits.lookup i <;> simp

@[fun_prop]
theorem computableInPolyTime_frostCorruptCommitsValid {α : Type} {enc : α ↪ List Bool}
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    {d : α → F.Desc} {corrupt quorum : α → List ℕ}
    {cc : α → List (ℕ × FROSTCommitWord)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hq : ComputableInPolyTime quorum enc (encList encNat))
    (hcc : ComputableInPolyTime cc enc encFROSTCommitMap) :
    ComputableInPolyTime
      (fun a => F.frostCorruptCommitsValid isElem (d a) (corrupt a) (quorum a) (cc a))
      enc encBool := by
  simp_rw [frostCorruptCommitsValid_eq_all]
  let encPar :=
    encProd F.encDesc (encProd (encList encNat) (encList (encProd encNat encFROSTCommitWord)))
  have his (proj : FROSTCommitWord → List Bool)
      (hp : ComputableInPolyTime proj encFROSTCommitWord encBits) :
      ComputableInPolyTime
        (fun x : (F.Desc × List ℕ × List (ℕ × FROSTCommitWord)) × ℕ =>
          isElem (x.1.1, proj (frostLookupCommit x.1.2.2 x.2)))
        (encProd encPar encNat) encBool :=
    hisElem.comp
      ((by fun_prop :
          ComputableInPolyTime (fun x : (F.Desc × List ℕ × List (ℕ × FROSTCommitWord)) × ℕ =>
            x.1.1) (encProd encPar encNat) F.encDesc).prod
        (hp.comp (by fun_prop)))
  have his₁ := his FROSTCommitWord.D (by fun_prop)
  have his₂ := his FROSTCommitWord.E (by fun_prop)
  have hlook : ComputableInPolyTime
      (fun x : (F.Desc × List ℕ × List (ℕ × FROSTCommitWord)) × ℕ => x.1.2.2.lookup x.2)
      (encProd encPar encNat) (encSilentOption encFROSTCommitWord) :=
    ComputableInPolyTime.listLookup_with (by fun_prop) (by fun_prop)
  have hmemCorr : ComputableInPolyTime
      (fun x : (F.Desc × List ℕ × List (ℕ × FROSTCommitWord)) × ℕ => x.1.2.1.contains x.2)
      (encProd encPar encNat) encBool :=
    ComputableInPolyTime.contains (by fun_prop) (by fun_prop)
  have htest : ComputableInPolyTime
      (fun x : (F.Desc × List ℕ × List (ℕ × FROSTCommitWord)) × ℕ =>
        !x.1.2.1.contains x.2 ||
          ((x.1.2.2.lookup x.2).isSome &&
            isElem (x.1.1, (frostLookupCommit x.1.2.2 x.2).D) &&
            isElem (x.1.1, (frostLookupCommit x.1.2.2 x.2).E)))
      (encProd encPar encNat) encBool :=
    ComputableInPolyTime.bool_or.comp ((ComputableInPolyTime.bool_not.comp hmemCorr).prod
      (ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.optionIsSome hlook).prod his₁)).prod his₂)))
  exact ComputableInPolyTime.allWith htest (hd.prod (hcorr.prod hcc)) hq

/-- Assemble the round-1 commitment list `B` over `quorum` from corrupted commitments and honest
nonces. -/
def frostSessionCommitsB (d : F.Desc) (quorum corrupt : List ℕ)
    (corruptCommits : List (ℕ × FROSTCommitWord))
    (honestNonces : List (ℕ × ℕ × ℕ)) : List (ℕ × FROSTCommitWord) :=
  quorum.map fun i =>
    if corrupt.contains i then (i, frostLookupCommit corruptCommits i)
    else (honestNonces.lookup i).elim (i, ⟨[], []⟩)
      fun de => (i, F.frostCommitPair d de.1 de.2)

@[fun_prop]
theorem computableInPolyTime_frostSessionCommitsB {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {quorum corrupt : α → List ℕ}
    {cc : α → List (ℕ × FROSTCommitWord)} {hn : α → List (ℕ × ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime quorum enc (encList encNat))
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hcc : ComputableInPolyTime cc enc encFROSTCommitMap)
    (hhn : ComputableInPolyTime hn enc (encList (encProd encNat (encProd encNat encNat)))) :
    ComputableInPolyTime
      (fun a => F.frostSessionCommitsB (d a) (quorum a) (corrupt a) (cc a) (hn a))
      enc encFROSTCommitMap := by
  unfold frostSessionCommitsB
  refine ComputableInPolyTime.mapWithInput hq ?_
  have hlook : ComputableInPolyTime (fun x : α × ℕ => (hn x.1).lookup x.2)
      (encProd enc encNat) (encSilentOption (encProd encNat encNat)) :=
    ComputableInPolyTime.listLookup_with (hhn.comp (by fun_prop)) (by fun_prop)
  have hmem : ComputableInPolyTime (fun x : α × ℕ => (corrupt x.1).contains x.2)
      (encProd enc encNat) encBool :=
    ComputableInPolyTime.contains (hcorr.comp (by fun_prop)) (by fun_prop)
  have hm := ComputableInPolyTime.optionElimWithInput
    (fallback := fun x : α × ℕ => (x.2, ⟨[], []⟩))
    (body := fun x de => (x.2, F.frostCommitPair (d x.1) de.1 de.2))
    hlook (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.ite hmem (by fun_prop) hm

/-- Compute the honest signer partial-signature replies for `commitsB` and `rhoNats`. -/
def frostSessionReplies (d : F.Desc) (quorum corrupt shares : List ℕ)
    (commitsB : List (ℕ × FROSTCommitWord)) (honestNonces : List (ℕ × ℕ × ℕ))
    (rhoNats : List ℕ) (cNat : ℕ) : List FROSTShareReply :=
  ((commitsB.zip rhoNats).filter fun ((i, _), _) => !corrupt.contains i).map
    fun ((i, cp), rho) =>
      (honestNonces.lookup i).elim ⟨i, cp, []⟩ fun (dNonce, eNonce) =>
        ⟨i, cp, F.frostPartialSignWord d dNonce eNonce rho
          (frostLagrangeWeight (F.order d) quorum i) (shares.getD i 0) cNat⟩

private theorem computableInPolyTime_frostSessionReplyElem {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {quorum shares : α → List ℕ}
    {hn : α → List (ℕ × ℕ × ℕ)} {cNat : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime quorum enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc (encList encNat))
    (hhn : ComputableInPolyTime hn enc (encList (encProd encNat (encProd encNat encNat))))
    (hc : ComputableInPolyTime cNat enc encNat) :
    ComputableInPolyTime
      (fun x : α × (ℕ × FROSTCommitWord) × ℕ =>
        ((hn x.1).lookup x.2.1.1).elim ⟨x.2.1.1, x.2.1.2, []⟩ fun de =>
          ⟨x.2.1.1, x.2.1.2, F.frostPartialSignWord (d x.1) de.1 de.2 x.2.2
            (frostLagrangeWeight (F.order (d x.1)) (quorum x.1) x.2.1.1)
            ((shares x.1).getD x.2.1.1 0) (cNat x.1)⟩)
      (encProd enc (encProd (encProd encNat encFROSTCommitWord) encNat)) encFROSTShareReply := by
  let E := encProd enc (encProd (encProd encNat encFROSTCommitWord) encNat)
  let E' := encProd E (encProd encNat encNat)
  have hlook : ComputableInPolyTime
      (fun x : α × (ℕ × FROSTCommitWord) × ℕ => (hn x.1).lookup x.2.1.1)
      E (encSilentOption (encProd encNat encNat)) :=
    ComputableInPolyTime.listLookup_with (hhn.comp (by fun_prop)) (by fun_prop)
  have hfallback : ComputableInPolyTime
      (fun x : α × (ℕ × FROSTCommitWord) × ℕ => (⟨x.2.1.1, x.2.1.2, []⟩ : FROSTShareReply))
      E encFROSTShareReply := by
    fun_prop
  have hp1 : ComputableInPolyTime (fun p : (α × (ℕ × FROSTCommitWord) × ℕ) × (ℕ × ℕ) => p.1.1)
      E' enc := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hpI : ComputableInPolyTime
      (fun p : (α × (ℕ × FROSTCommitWord) × ℕ) × (ℕ × ℕ) => p.1.2.1.1) E' encNat := by fun_prop
  have hget : ComputableInPolyTime
      (fun p : (α × (ℕ × FROSTCommitWord) × ℕ) × (ℕ × ℕ) => (shares p.1.1).getD p.1.2.1.1 0)
      E' encNat :=
    ((ComputableInPolyTime.optionGetD encNat).comp
      ((ComputableInPolyTime.listGetElem?_binary_with (hsh.comp hp1) hpI).prod
        (ComputableInPolyTime.const 0))).of_enc_eq fun p =>
      congrArg encNat List.getD_eq_getElem?_getD
  have hpart : ComputableInPolyTime
      (fun p : (α × (ℕ × FROSTCommitWord) × ℕ) × (ℕ × ℕ) =>
        F.frostPartialSignWord (d p.1.1) p.2.1 p.2.2 p.1.2.2
          (frostLagrangeWeight (F.order (d p.1.1)) (quorum p.1.1) p.1.2.1.1)
          ((shares p.1.1).getD p.1.2.1.1 0) (cNat p.1.1))
      E' encBits :=
    F.computableInPolyTime_frostPartialSignWord (hd.comp hp1)
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
      (by fun_prop) (F.computableInPolyTime_frostLagrangeWeight (hd.comp hp1) (hq.comp hp1) hpI)
      hget (hc.comp hp1)
  have hbody : ComputableInPolyTime
      (fun p : (α × (ℕ × FROSTCommitWord) × ℕ) × (ℕ × ℕ) =>
        (⟨p.1.2.1.1, p.1.2.1.2, F.frostPartialSignWord (d p.1.1) p.2.1 p.2.2 p.1.2.2
          (frostLagrangeWeight (F.order (d p.1.1)) (quorum p.1.1) p.1.2.1.1)
          ((shares p.1.1).getD p.1.2.1.1 0) (cNat p.1.1)⟩ : FROSTShareReply))
      E' encFROSTShareReply :=
    encFROSTShareReply_mk_polyTime hpI (by fun_prop) hpart
  exact ComputableInPolyTime.optionElimWithInput
    (fallback := fun x : α × (ℕ × FROSTCommitWord) × ℕ =>
      FROSTShareReply.mk x.2.1.1 x.2.1.2 [])
    (body := fun x de =>
      FROSTShareReply.mk x.2.1.1 x.2.1.2 (F.frostPartialSignWord (d x.1) de.1 de.2 x.2.2
        (frostLagrangeWeight (F.order (d x.1)) (quorum x.1) x.2.1.1)
        ((shares x.1).getD x.2.1.1 0) (cNat x.1)))
    hlook hfallback hbody

theorem computableInPolyTime_frostFilterCommits {α : Type} {enc : α ↪ List Bool}
    {corrupt : α → List ℕ} {commitsB : α → List (ℕ × FROSTCommitWord)} {rhoNats : α → List ℕ}
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hcom : ComputableInPolyTime commitsB enc encFROSTCommitMap)
    (hrho : ComputableInPolyTime rhoNats enc (encList encNat)) :
    ComputableInPolyTime
      (fun a => ((commitsB a).zip (rhoNats a)).filter fun ((i, _), _) =>
        !(corrupt a).contains i)
      enc (encList (encProd (encProd encNat encFROSTCommitWord) encNat)) := by
  have hzip : ComputableInPolyTime (fun a => (commitsB a).zip (rhoNats a)) enc
      (encList (encProd (encProd encNat encFROSTCommitWord) encNat)) :=
    (ComputableInPolyTime.zip (encProd encNat encFROSTCommitWord) encNat).comp (hcom.prod hrho)
  have hmemFilt : ComputableInPolyTime
      (fun x : α × (ℕ × FROSTCommitWord) × ℕ => !(corrupt x.1).contains x.2.1.1)
      (encProd enc (encProd (encProd encNat encFROSTCommitWord) encNat)) encBool :=
    ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.contains (hcorr.comp (by fun_prop)) (by fun_prop))
  exact ComputableInPolyTime.filterWithInput
    (test := fun a p => !(corrupt a).contains p.1.1) hzip hmemFilt

@[fun_prop]
theorem computableInPolyTime_frostSessionReplies {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {quorum corrupt shares : α → List ℕ}
    {commitsB : α → List (ℕ × FROSTCommitWord)} {hn : α → List (ℕ × ℕ × ℕ)}
    {rhoNats : α → List ℕ} {cNat : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime quorum enc (encList encNat))
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc (encList encNat))
    (hcom : ComputableInPolyTime commitsB enc encFROSTCommitMap)
    (hhn : ComputableInPolyTime hn enc (encList (encProd encNat (encProd encNat encNat))))
    (hrho : ComputableInPolyTime rhoNats enc (encList encNat))
    (hc : ComputableInPolyTime cNat enc encNat) :
    ComputableInPolyTime (fun a => F.frostSessionReplies (d a) (quorum a) (corrupt a)
      (shares a) (commitsB a) (hn a) (rhoNats a) (cNat a))
      enc (encList encFROSTShareReply) := by
  unfold frostSessionReplies
  exact ComputableInPolyTime.mapWithInput
    (computableInPolyTime_frostFilterCommits hcorr hcom hrho)
    (F.computableInPolyTime_frostSessionReplyElem hd hq hsh hhn hc)

/-- Non-concurrent single-call FROST signing session oracle:
decodes `(quorum, msg, corruptCommits)` via `decFROSTSignReq`, validates the quorum and
corrupted commitments, samples fresh nonces for honest parties `i ∈ quorum \ corrupt`, queries
`H_bind` for every participant in `quorum`, queries `H_sig`, and returns honest
`(i, (D_i, E_i), z_i)` replies wrapped in `encSilentOption`. -/
noncomputable def frostSignSession (isElem : F.Desc × List Bool → Bool)
    (n : ℕ) (d : F.Desc) (parties threshold width : ℕ) (pk : List Bool)
    (corrupt : List ℕ) (shares : List ℕ) (reqWord : List Bool) :
    WordOracleComp Unit (List Bool) := do
  let req := decFROSTSignReq.decode reqWord
  if frostQuorumValid parties threshold req.quorum &&
      F.frostCorruptCommitsValid isElem d corrupt req.quorum req.corruptCommits then
    let honest := req.quorum.filter fun i => !corrupt.contains i
    let honestNonces ← ProbOracleComp.sample
      (honest.mapM fun i => do
        let dN ← F.sampleExp n d
        let eN ← F.sampleExp n d
        return (i, dN % F.order d, eN % F.order d))
    let commitsB := F.frostSessionCommitsB d req.quorum corrupt req.corruptCommits honestNonces
    let rhoBits ← req.quorum.mapM fun i =>
      List.take width <$> ProbOracleComp.query
        ((), F.frostBindPayload d pk i req.msg commitsB)
    let rhoNats := rhoBits.map ofBits
    let R := F.frostGroupCommitWord isElem d ((commitsB.map Prod.snd).zip rhoNats)
    let cBits ← List.take width <$> ProbOracleComp.query
      ((), F.frostSigPayload d R pk req.msg)
    let replies := F.frostSessionReplies d req.quorum corrupt shares commitsB honestNonces rhoNats
      (ofBits cBits)
    return encSilentOption (encList encFROSTShareReply) (some replies)
  else
    return encSilentOption (encList encFROSTShareReply) none

private theorem isPPTOn_frostSessionSample {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc} {corrupt : α → List ℕ} {reqWord : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hreq : ComputableInPolyTime reqWord enc encBits) :
    IsPPTOn enc (encList (encProd encNat (encProd encNat encNat)))
      (fun a =>
        ((decFROSTSignReq.decode (reqWord a)).quorum.filter
          fun i => !(corrupt a).contains i).mapM fun i => do
            let dN ← F.sampleExp (n a) (d a)
            let eN ← F.sampleExp (n a) (d a)
            return (i, dN % F.order (d a), eN % F.order (d a))) := by
  have hdec := decFROSTSignReq.computableInPolyTime
  have hmem : ComputableInPolyTime
      (fun x : α × ℕ => !(corrupt x.1).contains x.2) (encProd enc encNat) encBool :=
    ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.contains (hcorr.comp (by fun_prop)) (by fun_prop))
  have hhon : ComputableInPolyTime
      (fun a => (decFROSTSignReq.decode (reqWord a)).quorum.filter fun i => !(corrupt a).contains i)
      enc (encList encNat) :=
    ComputableInPolyTime.filterWithInput
      (test := fun a i => !(corrupt a).contains i) (by fun_prop) hmem
  have hsingle : IsPPTOn (encProd enc encNat) (encProd encNat (encProd encNat encNat))
      (fun x : α × ℕ => do
        let dN ← F.sampleExp (n x.1) (d x.1)
        let eN ← F.sampleExp (n x.1) (d x.1)
        return (x.2, dN % F.order (d x.1), eN % F.order (d x.1))) := by
    have hq₂ : ComputableInPolyTime (fun x : ((α × ℕ) × ℕ) × ℕ => F.order (d x.1.1.1))
        (encProd (encProd (encProd enc encNat) encNat) encNat) encNat :=
      F.computableInPolyTime_order.comp (hd.comp (by fun_prop))
    have hmod₁ : ComputableInPolyTime (fun x : ((α × ℕ) × ℕ) × ℕ => x.1.2 % F.order (d x.1.1.1))
        (encProd (encProd (encProd enc encNat) encNat) encNat) encNat :=
      ComputableInPolyTime.binary_mod' (by fun_prop) hq₂
    have hmod₂ : ComputableInPolyTime (fun x : ((α × ℕ) × ℕ) × ℕ => x.2 % F.order (d x.1.1.1))
        (encProd (encProd (encProd enc encNat) encNat) encNat) encNat :=
      ComputableInPolyTime.binary_mod' (by fun_prop) hq₂
    have hse₁ : IsPPTOn (encProd enc encNat) encNat
        (fun x : α × ℕ => F.sampleExp (n x.1) (d x.1)) :=
      F.isPPTOn_sampleExp (hn.comp (by fun_prop)) (hd.comp (by fun_prop))
    have hse₂ : IsPPTOn (encProd (encProd enc encNat) encNat) encNat
        (fun x : (α × ℕ) × ℕ => F.sampleExp (n x.1.1) (d x.1.1)) :=
      F.isPPTOn_sampleExp (hn.comp (by fun_prop)) (hd.comp (by fun_prop))
    realize_ppt
  exact IsPPTOn.mapMWith hsingle hhon

private theorem isOraclePPTOn_frostSignSigStep {α : Type} {enc : α ↪ List Bool}
    {isElem : F.Desc × List Bool → Bool}
    {d : α → F.Desc} {width : α → ℕ}
    {pk : α → List Bool} {corrupt shares : α → List ℕ} {reqWord : α → List Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hw : ComputableInPolyTime width enc encUnary)
    (hpk : ComputableInPolyTime pk enc encBits)
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc (encList encNat))
    (hreq : ComputableInPolyTime reqWord enc encBits) :
    IsOraclePPTOn
      (encProd (encProd enc (encList (encProd encNat (encProd encNat encNat)))) (encList encBits))
      encBits
      (fun u : (α × List (ℕ × ℕ × ℕ)) × List (List Bool) => do
        let req := decFROSTSignReq.decode (reqWord u.1.1)
        let commitsB :=
          F.frostSessionCommitsB (d u.1.1) req.quorum (corrupt u.1.1) req.corruptCommits u.1.2
        let rhoNats := u.2.map ofBits
        let R := F.frostGroupCommitWord isElem (d u.1.1) ((commitsB.map Prod.snd).zip rhoNats)
        let cBits ← List.take (width u.1.1) <$> ProbOracleComp.query
          ((), F.frostSigPayload (d u.1.1) R (pk u.1.1) req.msg)
        return encSilentOption (encList encFROSTShareReply)
          (some (F.frostSessionReplies (d u.1.1) req.quorum (corrupt u.1.1) (shares u.1.1)
            commitsB u.1.2 rhoNats (ofBits cBits)))) := by
  have hdec := decFROSTSignReq.computableInPolyTime
  let E₃ := encProd enc (encList (encProd encNat (encProd encNat encNat)))
  let E₄ := encProd E₃ (encList encBits)
  have hquorum : ComputableInPolyTime (fun a => (decFROSTSignReq.decode (reqWord a)).quorum)
      enc (encList encNat) := by fun_prop
  have hmsg : ComputableInPolyTime (fun a => (decFROSTSignReq.decode (reqWord a)).msg)
      enc encBits := by fun_prop
  have hcc : ComputableInPolyTime (fun a => (decFROSTSignReq.decode (reqWord a)).corruptCommits)
      enc encFROSTCommitMap := by fun_prop
  have hu₄ : ComputableInPolyTime
      (fun u : (α × List (ℕ × ℕ × ℕ)) × List (List Bool) => u.1.1) E₄ enc :=
    (ComputableInPolyTime.fst enc (encList (encProd encNat (encProd encNat encNat)))).comp
      (ComputableInPolyTime.fst E₃ (encList encBits))
  have hcom₄ : ComputableInPolyTime
      (fun u : (α × List (ℕ × ℕ × ℕ)) × List (List Bool) =>
        let req := decFROSTSignReq.decode (reqWord u.1.1)
        F.frostSessionCommitsB (d u.1.1) req.quorum (corrupt u.1.1) req.corruptCommits u.1.2)
      E₄ encFROSTCommitMap :=
    F.computableInPolyTime_frostSessionCommitsB (hd.comp hu₄)
      (hquorum.comp hu₄) (hcorr.comp hu₄) (hcc.comp hu₄)
      (ComputableInPolyTime.snd _ _ |>.comp (ComputableInPolyTime.fst E₃ (encList encBits)))
  have hrhoNats : ComputableInPolyTime
      (fun u : (α × List (ℕ × ℕ × ℕ)) × List (List Bool) => u.2.map ofBits)
      E₄ (encList encNat) := ComputableInPolyTime.mapWithInput (by fun_prop) (by fun_prop)
  have hsnd4 : ComputableInPolyTime
      (fun u : (α × List (ℕ × ℕ × ℕ)) × List (List Bool) =>
        (let req := decFROSTSignReq.decode (reqWord u.1.1)
        F.frostSessionCommitsB (d u.1.1) req.quorum (corrupt u.1.1) req.corruptCommits u.1.2).map
          Prod.snd)
      E₄ (encList encFROSTCommitWord) :=
    ComputableInPolyTime.mapWithInput hcom₄
      ((ComputableInPolyTime.snd encNat encFROSTCommitWord).comp (ComputableInPolyTime.snd _ _))
  have hR : ComputableInPolyTime
      (fun u : (α × List (ℕ × ℕ × ℕ)) × List (List Bool) =>
        let req := decFROSTSignReq.decode (reqWord u.1.1)
        let commitsB :=
          F.frostSessionCommitsB (d u.1.1) req.quorum (corrupt u.1.1) req.corruptCommits u.1.2
        F.frostGroupCommitWord isElem (d u.1.1) ((commitsB.map Prod.snd).zip (u.2.map ofBits)))
      E₄ encBits :=
    F.computableInPolyTime_frostGroupCommitWord hisElem hmem (hd.comp hu₄)
      ((ComputableInPolyTime.zip encFROSTCommitWord encNat).comp (hsnd4.prod hrhoNats))
  have hsigPay := F.computableInPolyTime_frostSigPayload (hd.comp hu₄) hR
    (hpk.comp hu₄) (hmsg.comp hu₄)
  refine (IsOraclePPTOn.query_take () hsigPay (hw.comp hu₄)).bind_with ?_
  let E₅ := encProd E₄ encBits
  have hu : ComputableInPolyTime
      (fun pair : ((α × List (ℕ × ℕ × ℕ)) × List (List Bool)) × List Bool => pair.1.1.1)
      E₅ enc := (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hrep := F.computableInPolyTime_frostSessionReplies
    (hd.comp hu) (hquorum.comp hu) (hcorr.comp hu) (hsh.comp hu)
    (hcom₄.comp (ComputableInPolyTime.fst _ _))
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    (hrhoNats.comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.snd _ _))
  exact (ComputableInPolyTime.encoding_comp
    ((ComputableInPolyTime.optionSome (encList encFROSTShareReply)).comp hrep)).isOraclePPTOn
    (Operation := Unit)

private theorem isOraclePPTOn_frostSignAfterSample {α : Type} {enc : α ↪ List Bool}
    {isElem : F.Desc × List Bool → Bool}
    {d : α → F.Desc} {width : α → ℕ}
    {pk : α → List Bool} {corrupt shares : α → List ℕ} {reqWord : α → List Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hw : ComputableInPolyTime width enc encUnary)
    (hpk : ComputableInPolyTime pk enc encBits)
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc (encList encNat))
    (hreq : ComputableInPolyTime reqWord enc encBits) :
    IsOraclePPTOn (encProd enc (encList (encProd encNat (encProd encNat encNat)))) encBits
      (fun s : α × List (ℕ × ℕ × ℕ) => do
        let req := decFROSTSignReq.decode (reqWord s.1)
        let commitsB :=
          F.frostSessionCommitsB (d s.1) req.quorum (corrupt s.1) req.corruptCommits s.2
        let rhoBits ← req.quorum.mapM fun i => List.take (width s.1) <$> ProbOracleComp.query
          ((), F.frostBindPayload (d s.1) (pk s.1) i req.msg commitsB)
        let rhoNats := rhoBits.map ofBits
        let R := F.frostGroupCommitWord isElem (d s.1) ((commitsB.map Prod.snd).zip rhoNats)
        let cBits ← List.take (width s.1) <$> ProbOracleComp.query
          ((), F.frostSigPayload (d s.1) R (pk s.1) req.msg)
        return encSilentOption (encList encFROSTShareReply)
          (some (F.frostSessionReplies (d s.1) req.quorum (corrupt s.1) (shares s.1) commitsB s.2
            rhoNats (ofBits cBits)))) := by
  have hdec := decFROSTSignReq.computableInPolyTime
  have hquorum : ComputableInPolyTime (fun a => (decFROSTSignReq.decode (reqWord a)).quorum)
      enc (encList encNat) := by fun_prop
  have hmsg : ComputableInPolyTime (fun a => (decFROSTSignReq.decode (reqWord a)).msg)
      enc encBits := by fun_prop
  have hcc : ComputableInPolyTime (fun a => (decFROSTSignReq.decode (reqWord a)).corruptCommits)
      enc encFROSTCommitMap := by fun_prop
  let E₃ := encProd enc (encList (encProd encNat (encProd encNat encNat)))
  have hcom₃ : ComputableInPolyTime
      (fun s : α × List (ℕ × ℕ × ℕ) =>
        let req := decFROSTSignReq.decode (reqWord s.1)
        F.frostSessionCommitsB (d s.1) req.quorum (corrupt s.1) req.corruptCommits s.2)
      E₃ encFROSTCommitMap :=
    F.computableInPolyTime_frostSessionCommitsB
      (hd.comp (by fun_prop)) (hquorum.comp (by fun_prop))
      (hcorr.comp (by fun_prop)) (hcc.comp (by fun_prop)) (by fun_prop)
  have hbindPayloads : ComputableInPolyTime
      (fun s : α × List (ℕ × ℕ × ℕ) =>
        let req := decFROSTSignReq.decode (reqWord s.1)
        let commitsB :=
          F.frostSessionCommitsB (d s.1) req.quorum (corrupt s.1) req.corruptCommits s.2
        req.quorum.map fun i => F.frostBindPayload (d s.1) (pk s.1) i req.msg commitsB)
      E₃ (encList encBits) :=
    ComputableInPolyTime.mapWithInput (hquorum.comp (by fun_prop))
      (F.computableInPolyTime_frostBindPayload (hd.comp (by fun_prop)) (hpk.comp (by fun_prop))
        (by fun_prop) (hmsg.comp (by fun_prop)) (hcom₃.comp (by fun_prop)))
  have hrho : IsOraclePPTOn E₃ (encList encBits)
      (fun s : α × List (ℕ × ℕ × ℕ) =>
        let req := decFROSTSignReq.decode (reqWord s.1)
        let commitsB :=
          F.frostSessionCommitsB (d s.1) req.quorum (corrupt s.1) req.corruptCommits s.2
        req.quorum.mapM fun i => List.take (width s.1) <$> ProbOracleComp.query
          ((), F.frostBindPayload (d s.1) (pk s.1) i req.msg commitsB)) := by
    simpa only [List.mapM_map, Function.comp_def] using
      IsOraclePPTOn.mapM_query_take () hbindPayloads (hw.comp (by fun_prop))
  exact hrho.bind_with
    (F.isOraclePPTOn_frostSignSigStep hisElem hmem hd hw hpk hcorr hsh hreq)

theorem isOraclePPTOn_frostSignSession {α : Type} {enc : α ↪ List Bool}
    {isElem : F.Desc × List Bool → Bool}
    {n : α → ℕ} {d : α → F.Desc} {parties threshold width : α → ℕ}
    {pk : α → List Bool} {corrupt shares : α → List ℕ} {reqWord : α → List Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime parties enc encUnary)
    (ht : ComputableInPolyTime threshold enc encUnary)
    (hw : ComputableInPolyTime width enc encUnary)
    (hpk : ComputableInPolyTime pk enc encBits)
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc (encList encNat))
    (hreq : ComputableInPolyTime reqWord enc encBits) :
    IsOraclePPTOn enc encBits (fun a =>
      F.frostSignSession isElem (n a) (d a) (parties a) (threshold a) (width a)
        (pk a) (corrupt a) (shares a) (reqWord a)) := by
  have hdec := decFROSTSignReq.computableInPolyTime
  have hquorum : ComputableInPolyTime (fun a => (decFROSTSignReq.decode (reqWord a)).quorum)
      enc (encList encNat) := by fun_prop
  have hcc : ComputableInPolyTime (fun a => (decFROSTSignReq.decode (reqWord a)).corruptCommits)
      enc (encList (encProd encNat encFROSTCommitWord)) := by fun_prop
  have hcor := F.computableInPolyTime_frostCorruptCommitsValid hisElem hd hcorr hquorum hcc
  unfold frostSignSession
  exact IsOraclePPTOn.ite (by fun_prop)
    (((F.isPPTOn_frostSessionSample hn hd hcorr hreq).isOraclePPTOn).bind_with
      (F.isOraclePPTOn_frostSignAfterSample hisElem hmem hd hw hpk hcorr hsh hreq))
    (by fun_prop)

/-- Completeness helper: key tuple support characterization for `frostKeyGen`. -/
private theorem frostKeyGen_mem_support {n : ℕ} {d : F.Desc} {parties threshold : ℕ}
    (h1 : 1 ≤ threshold) {pk : List Bool} {vks : List (List Bool)} {shares : List ℕ}
    (hkey : (pk, vks, shares) ∈ (ProbComp.eval (F.frostKeyGen n d parties threshold)).support) :
    ∃ coeffs : List ℕ, coeffs.length = threshold ∧ coeffs ≠ [] ∧
      pk = F.encode d ((polyOfCoeffs (F.order d) coeffs).eval 0 • F.generator d) ∧
      shares.length = parties ∧
      (∀ i < parties,
        (shares.getD i 0 : ZMod (F.order d)) =
          (polyOfCoeffs (F.order d) coeffs).eval (i + 1 : ZMod (F.order d))) ∧
      vks = shares.map fun (s : ℕ) => F.encode d ((s : ZMod (F.order d)) • F.generator d) := by
  unfold frostKeyGen at hkey
  supp_cases hkey
  rename_i coeffs hcoeffs
  have hlen : coeffs.length = threshold :=
    ((ProbComp.mem_support_replicate_iff _ _ _).mp hcoeffs).1
  refine ⟨coeffs, hlen, ?_, ?_, by simp, ?_, ?_⟩
  · intro h0; rw [h0] at hlen; simp at hlen; omega
  · rw [evalPolyMod_zero_coeff _ (fun h0 => by rw [h0] at hlen; simp at hlen; omega)]
    simp [F.smul_encode]
  · intro i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some, evalPolyMod_cast, Nat.cast_add, Nat.cast_one]
  · simp only [F.smul_encode]

private theorem sum_lagrange_shares_eq_sk (d : F.Desc) {parties threshold : ℕ}
    (hp : parties < F.order d) {coeffs : List ℕ} (hlen : coeffs.length = threshold)
    (hne : coeffs ≠ []) {quorum : List ℕ}
    (hq : frostQuorumValid parties threshold quorum = true) :
    (quorum.map fun i =>
      (frostLagrangeWeight (F.order d) quorum i : ZMod (F.order d)) *
        (polyOfCoeffs (F.order d) coeffs).eval (i + 1 : ZMod (F.order d))).sum =
      (polyOfCoeffs (F.order d) coeffs).eval 0 := by
  obtain ⟨hnodup, hlt, hthresh, _⟩ := (frostQuorumValid_iff parties threshold quorum).mp hq
  have hnodes := shamirNodes_nodup_zmod (q := F.order d) hp hnodup hlt
  have hdeg : (polyOfCoeffs (F.order d) coeffs).degree < (quorum.map (· + 1)).length := by
    rw [List.length_map]
    exact (degree_polyOfCoeffs_lt (F.order d) hne).trans_le (by exact_mod_cast hlen ▸ hthresh)
  have heval := eval_eq_sum_lagrangeWeightNat_mul_eval (q := F.order d) hnodes hdeg 0
  rw [Nat.cast_zero] at heval
  rw [heval, List.map_map]
  simp only [Function.comp_def, frostLagrangeWeight, Nat.cast_add, Nat.cast_one]

/-- Lazy `width`-bit uniform random oracle for FROST correctness proofs. -/
noncomputable def frostLazyROM (width : ℕ) :
    Unit × List Bool → StateT (List (List Bool × BitString width)) PMF (List Bool)
  | (_, w), st => match st.lookup w with
    | some c => PMF.pure (List.ofFn c, st)
    | none => (PMF.uniformOfFintype (BitString width)).map fun c => (List.ofFn c, (w, c) :: st)

private theorem frostLazyROM_step_mem {width : ℕ} {w ans : List Bool}
    {st st' : List (List Bool × BitString width)}
    (h : (ans, st') ∈ (frostLazyROM width ((), w) st).support) :
    ∃ c : BitString width, ans = List.ofFn c ∧ st'.lookup w = some c := by
  unfold frostLazyROM at h
  dsimp only at h
  cases hl : st.lookup w with
  | some c₀ =>
    rw [hl] at h
    rw [_root_.PMF.mem_support_pure_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨c₀, rfl, hl⟩
  | none =>
    rw [hl] at h
    rw [_root_.PMF.mem_support_map_iff] at h
    obtain ⟨c, -, heq⟩ := h
    rw [Prod.mk.injEq] at heq
    exact ⟨c, heq.1.symm, by simp [← heq.2]⟩

private theorem runWith_mapM_query_length {width : ℕ} {α : Type} (qs : List α)
    (f : α → List Bool) {anws : List (List Bool)}
    {st st' : List (List Bool × BitString width)}
    (h : (anws, st') ∈ (ProbOracleComp.runWith (frostLazyROM width)
      (qs.mapM fun i => List.take width <$> ProbOracleComp.query ((), f i)) st).support) :
    anws.length = qs.length := by
  induction qs generalizing anws st with
  | nil =>
    simp only [List.mapM_nil, ProbOracleComp.runWith_pure, _root_.PMF.mem_support_pure_iff,
      Prod.mk.injEq] at h
    simp [h.1]
  | cons q qs ih =>
    rw [List.mapM_cons, ProbOracleComp.runWith_bind] at h
    rw [_root_.PMF.mem_support_bind_iff] at h
    obtain ⟨⟨a₁, st₁⟩, _, hrest⟩ := h
    rw [ProbOracleComp.runWith_bind] at hrest
    rw [_root_.PMF.mem_support_bind_iff] at hrest
    obtain ⟨⟨r₁, st₂⟩, hr₁, hfin⟩ := hrest
    rw [ProbOracleComp.runWith_pure, _root_.PMF.mem_support_pure_iff, Prod.mk.injEq] at hfin
    obtain ⟨rfl, rfl⟩ := hfin
    rw [List.length_cons, List.length_cons, ih hr₁]

private theorem honestNonces_lookup_mem {n : ℕ} {d : F.Desc} {qs : List ℕ} (hnodup : qs.Nodup)
    {nonces : List (ℕ × ℕ × ℕ)}
    (h : nonces ∈ (ProbComp.eval (qs.mapM fun i => do
      let dN ← F.sampleExp n d
      let eN ← F.sampleExp n d
      return (i, dN % F.order d, eN % F.order d))).support) :
    ∀ i ∈ qs, ∃ de, nonces.lookup i = some de := by
  induction qs generalizing nonces with
  | nil => intro i hi; simp at hi
  | cons q qs ih =>
    rw [List.mapM_cons] at h
    supp_cases h
    rename_i dN _ eN _ rest hrest
    have hq : q ∉ qs := (List.nodup_cons.mp hnodup).1
    have ih' := ih (List.nodup_cons.mp hnodup).2 hrest
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact ⟨(dN % F.order d, eN % F.order d), by simp [List.lookup]⟩
    · have hne : (i == q) = false := beq_false_of_ne (fun heq => hq (heq ▸ hi))
      simp only [List.lookup, hne]
      exact ih' i hi

private theorem frostSession_commits_and_replies (d : F.Desc) (quorum fullQuorum shares : List ℕ)
    (nonces : List (ℕ × ℕ × ℕ)) (hnonces : ∀ i ∈ quorum, ∃ de, nonces.lookup i = some de)
    (rhoNats : List ℕ) (hlen : rhoNats.length = quorum.length) (cNat : ℕ) :
    let aggCommits := (quorum.zip rhoNats).map fun p =>
      let de := (nonces.lookup p.1).getD (0, 0)
      (commitNonces (F.generator d) (⟨de.1, de.2⟩ : NoncePair (F.order d)), p.2)
    let commitsB := F.frostSessionCommitsB d quorum [] [] nonces
    let replies := F.frostSessionReplies d fullQuorum [] shares commitsB nonces rhoNats cNat
    (commitsB.map Prod.snd).zip rhoNats =
        aggCommits.map (fun p => ((⟨F.encode d p.1.D, F.encode d p.1.E⟩ : FROSTCommitWord), p.2)) ∧
      replies.map FROSTShareReply.response = ((quorum.zip rhoNats).map fun p =>
        partialSign (⟨(nonces.lookup p.1).getD (0, 0) |>.1,
          (nonces.lookup p.1).getD (0, 0) |>.2⟩ : NoncePair (F.order d))
          p.2 (frostLagrangeWeight (F.order d) fullQuorum p.1)
          (shares.getD p.1 0) cNat).map fun z => z.val.bits := by
  induction quorum generalizing rhoNats with
  | nil => simp [frostSessionCommitsB, frostSessionReplies]
  | cons q qs ih =>
    cases rhoNats with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨⟨dN, eN⟩, hq⟩ := hnonces q List.mem_cons_self
      have ih' := ih (fun i hi => hnonces i (List.mem_cons_of_mem _ hi)) rs hlen
      simp only [frostSessionCommitsB, frostSessionReplies, List.map_cons, List.contains_nil,
        Bool.false_eq_true, ↓reduceIte, hq, Option.elim_some, List.zip_cons_cons,
        List.filter_cons, Bool.not_false, frostCommitPair_encode,
        frostPartialSignWord_encode, encScalar, Function.Embedding.coeFn_mk, encNat_apply,
        Option.getD_some] at ih' ⊢
      exact ⟨congrArg _ ih'.1, congrArg _ ih'.2⟩

private theorem sum_agg_partialSign_eq (d : F.Desc) {parties : ℕ}
    (quorum shares : List ℕ) (hlt : ∀ i ∈ quorum, i < parties)
    (nonces : List (ℕ × ℕ × ℕ)) (rhoNats : List ℕ) (hlen : rhoNats.length = quorum.length)
    (cNat : ℕ) (coeffs : List ℕ)
    (hsh : ∀ i < parties, (shares.getD i 0 : ZMod (F.order d)) =
      (polyOfCoeffs (F.order d) coeffs).eval (i + 1 : ZMod (F.order d))) :
    let aggCommits := (quorum.zip rhoNats).map fun p =>
      let de := (nonces.lookup p.1).getD (0, 0)
      (commitNonces (F.generator d) (⟨de.1, de.2⟩ : NoncePair (F.order d)),
        (p.2 : ZMod (F.order d)))
    let partials := (quorum.zip rhoNats).map fun p =>
      let de := (nonces.lookup p.1).getD (0, 0)
      partialSign (⟨de.1, de.2⟩ : NoncePair (F.order d))
        p.2 (frostLagrangeWeight (F.order d) quorum p.1) (shares.getD p.1 0) cNat
    partials.sum • F.generator d =
      (aggCommits.map fun p => boundCommit p.1 p.2).sum +
        (cNat : ZMod (F.order d)) • ((quorum.map fun i =>
          (frostLagrangeWeight (F.order d) quorum i : ZMod (F.order d)) *
            (polyOfCoeffs (F.order d) coeffs).eval (i + 1 : ZMod (F.order d))).sum •
          F.generator d) := by
  suffices hsub : ∀ (rem : List ℕ) (rs : List ℕ), rs.length = rem.length →
      (∀ i ∈ rem, i < parties) →
      ((rem.zip rs).map fun p =>
        let de := (nonces.lookup p.1).getD (0, 0)
        partialSign (⟨de.1, de.2⟩ : NoncePair (F.order d))
          p.2 (frostLagrangeWeight (F.order d) quorum p.1) (shares.getD p.1 0) cNat).sum •
        F.generator d =
        (((rem.zip rs).map fun p =>
          let de := (nonces.lookup p.1).getD (0, 0)
          (commitNonces (F.generator d) (⟨de.1, de.2⟩ : NoncePair (F.order d)),
            (p.2 : ZMod (F.order d)))).map
            fun p => boundCommit p.1 p.2).sum +
          (cNat : ZMod (F.order d)) • ((rem.map fun i =>
            (frostLagrangeWeight (F.order d) quorum i : ZMod (F.order d)) *
              (polyOfCoeffs (F.order d) coeffs).eval (i + 1 : ZMod (F.order d))).sum •
            F.generator d) from
    hsub quorum rhoNats hlen hlt
  intro rem rs hrs hlt'
  induction rem generalizing rs with
  | nil => simp
  | cons q qs ih =>
    cases rs with
    | nil => simp at hrs
    | cons r rs =>
      simp only [List.length_cons, Nat.succ.injEq] at hrs
      have ih' := ih rs hrs (fun i hi => hlt' i (List.mem_cons_of_mem _ hi))
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, add_smul, smul_add, ih']
      rw [hsh q (hlt' q List.mem_cons_self)]
      simp only [partialSign, effectiveNonce, commitNonces, boundCommit, add_smul, ← mul_smul]
      rw [mul_comm (r : ZMod (F.order d)), mul_comm _ (cNat : ZMod (F.order d))]
      abel_nf

private theorem frostSessionReplies_verifyShare (d : F.Desc) (quorum fullQuorum shares : List ℕ)
    (vks : List (List Bool))
    (hvks : vks = shares.map fun (s : ℕ) => F.encode d ((s : ZMod (F.order d)) • F.generator d))
    (hshLen : ∀ i ∈ quorum, i < shares.length) (nonces : List (ℕ × ℕ × ℕ))
    (hnonces : ∀ i ∈ quorum, ∃ de, nonces.lookup i = some de) (rhoNats : List ℕ)
    (hlen : rhoNats.length = quorum.length) (cNat : ℕ) :
    ∀ r ∈ F.frostSessionReplies d fullQuorum [] shares
        (F.frostSessionCommitsB d quorum [] [] nonces) nonces rhoNats cNat,
      ∃ rho, F.frostVerifyShareWord d r.commit rho
        (frostLagrangeWeight (F.order d) fullQuorum r.party) cNat
        (vks.getD r.party []) r.response = true := by
  induction quorum generalizing rhoNats with
  | nil => intro r hr; simp [frostSessionCommitsB, frostSessionReplies] at hr
  | cons q qs ih =>
    cases rhoNats with
    | nil => simp at hlen
    | cons rho rs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨⟨dN, eN⟩, hq⟩ := hnonces q List.mem_cons_self
      intro r hr
      simp only [frostSessionCommitsB, frostSessionReplies, List.map_cons, List.contains_nil,
        Bool.false_eq_true, ↓reduceIte, hq, Option.elim_some, List.zip_cons_cons,
        List.filter_cons, Bool.not_false, List.mem_cons] at hr
      rcases hr with rfl | hr
      · refine ⟨rho, ?_⟩
        have hlt : q < shares.length := hshLen q List.mem_cons_self
        have hvkq : vks.getD q [] =
            F.encode d ((shares.getD q 0 : ZMod (F.order d)) • F.generator d) := by
          rw [hvks, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
            Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hlt, Option.getD_some]
        rw [hvkq, frostCommitPair_encode, frostPartialSignWord_encode]
        exact (F.frostVerifyShareWord_encode_iff d _ rho _ cNat _ _).mpr
          (verifyShare_partialSign (F.generator d) (⟨dN, eN⟩ : NoncePair (F.order d)) rho _ _ cNat)
      · exact ih (fun i hi => hshLen i (List.mem_cons_of_mem _ hi))
          (fun i hi => hnonces i (List.mem_cons_of_mem _ hi)) rs hlen r hr

/-- Honest quorum signing, share verification, share aggregation, and aggregate Schnorr
verification accept with probability `1` in the lazy shared ROM. -/
theorem frost_honest_completeness {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (n : ℕ) (d : F.Desc) (parties threshold width : ℕ)
    (h1 : 1 ≤ threshold) (hp : parties < F.order d)
    {pk : List Bool} {vks : List (List Bool)} {shares : List ℕ}
    (hkey : (pk, vks, shares) ∈ (ProbComp.eval (F.frostKeyGen n d parties threshold)).support)
    {quorum : List ℕ} (hq : frostQuorumValid parties threshold quorum = true)
    (msg : List Bool) {store : List (List Bool × BitString width)}
    {repliesWord : List Bool} {store' : List (List Bool × BitString width)}
    (hsig : (repliesWord, store') ∈
      (ProbOracleComp.runWith (frostLazyROM width)
        (F.frostSignSession isElem n d parties threshold width pk [] shares
          (encFROSTSignReq ⟨quorum, msg, []⟩)) store).support) :
    ∃ (replies : List FROSTShareReply) (R : F.Carrier d) (c : BitString width),
      repliesWord = encSilentOption (encList encFROSTShareReply) (some replies) ∧
      store'.lookup (F.frostSigPayload d (F.encode d R) pk msg) = some c ∧
      (∀ r ∈ replies, ∃ rho, F.frostVerifyShareWord d r.commit rho
        (frostLagrangeWeight (F.order d) quorum r.party)
        (ofBits (List.take width (List.ofFn c))) (vks.getD r.party []) r.response = true) ∧
      ProbOracleComp.runWith (frostLazyROM width)
          (F.frostVerifyWord d width pk msg
            (F.frostAggregateWord d (F.encode d R)
              (replies.map FROSTShareReply.response))) store' =
        PMF.pure (true, store') := by
  obtain ⟨coeffs, hclen, hne, rfl, hshLen, hsh, hvks⟩ := F.frostKeyGen_mem_support h1 hkey
  obtain ⟨hnodup, hlt, _, _⟩ := (frostQuorumValid_iff parties threshold quorum).mp hq
  have hcv : F.frostCorruptCommitsValid isElem d [] quorum [] = true := by
    simp [frostCorruptCommitsValid]
  simp only [frostSignSession, decFROSTSignReq.decode_enc, hq, hcv, Bool.and_self, ↓reduceIte,
    List.contains_nil, Bool.not_false, List.filter_true, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure] at hsig
  supp_cases hsig
  rename_i nonces hnonces' rhoPair hrho rawPair hraw
  rcases rhoPair with ⟨rhoBits, st₁⟩
  rcases rawPair with ⟨rawC, stRaw⟩
  dsimp only [Prod.map, id_eq] at hraw ⊢
  obtain ⟨c, rfl, hlook⟩ := frostLazyROM_step_mem hraw
  have hlen : (rhoBits.map ofBits).length = quorum.length := by
    rw [List.length_map]; exact runWith_mapM_query_length quorum _ hrho
  have hlkp := honestNonces_lookup_mem F hnodup hnonces'
  obtain ⟨hcB, hrp⟩ := frostSession_commits_and_replies F d quorum quorum shares nonces hlkp
    (rhoBits.map ofBits) hlen (ofBits (List.take width (List.ofFn c)))
  set aggCommits := (quorum.zip (rhoBits.map ofBits)).map fun p =>
    let de := (nonces.lookup p.1).getD (0, 0)
    (commitNonces (F.generator d) (⟨de.1, de.2⟩ : NoncePair (F.order d)), p.2)
  set R : F.Carrier d :=
    (aggCommits.map fun p => boundCommit p.1 (p.2 : ZMod (F.order d))).sum
  have hRword : F.frostGroupCommitWord isElem d
      (((F.frostSessionCommitsB d quorum [] [] nonces).map Prod.snd).zip
        (rhoBits.map ofBits)) = F.encode d R := by
    rw [hcB, frostGroupCommitWord_encode F hmem]
  have hlookR : stRaw.lookup (F.frostSigPayload d (F.encode d R)
      (F.encode d ((polyOfCoeffs (F.order d) coeffs).eval 0 • F.generator d)) msg) = some c := by
    simpa only [hRword] using hlook
  have hverShares := F.frostSessionReplies_verifyShare d quorum quorum shares vks hvks
    (fun i hi => hshLen ▸ hlt i hi) nonces hlkp (rhoBits.map ofBits) hlen
    (ofBits (List.take width (List.ofFn c)))
  refine ⟨_, R, c, rfl, hlookR, hverShares, ?_⟩
  rw [hrp, frostAggregateWord_encode]
  have hsum := sum_agg_partialSign_eq F d quorum shares hlt nonces (rhoBits.map ofBits) hlen
    (ofBits (List.take width (List.ofFn c))) coeffs hsh
  rw [sum_lagrange_shares_eq_sk F d hp hclen hne hq] at hsum
  rw [F.frostVerifyWord_encode_eq d width
    ((polyOfCoeffs (F.order d) coeffs).eval 0 • F.generator d) msg
    ⟨R, ((quorum.zip (rhoBits.map ofBits)).map fun p =>
      let de := (nonces.lookup p.1).getD (0, 0)
      partialSign (⟨de.1, de.2⟩ : NoncePair (F.order d))
        p.2 (frostLagrangeWeight (F.order d) quorum p.1) (shares.getD p.1 0)
        (ofBits (List.take width (List.ofFn c)))).sum⟩
    (frostLazyROM width) stRaw (List.ofFn c) stRaw (by simp [frostLazyROM, hlookR])]
  congr 2
  simp only [verify, decide_eq_true_eq, ↓reduceIte, and_self]
  dsimp only [aggCommits, R]
  simpa only [List.map_map, Function.comp_def] using hsum

end Cslib.Crypto.PrimeOrderGroupFamily
