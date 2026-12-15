/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.AOSRingSig.SchemeCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.ZMod.NatCast

/-!
# Word-Level CDS-Style and Homogeneous Schnorr AOS Ring Signatures

This module lifts the fixed-group algebraic core in `CslibFrontier.Crypto.Protocols.AOSRingSig` to
uniform strict-PPT and oracle-PPT word algorithms over a `PrimeOrderGroupFamily`:

1. **Canonical word codecs (`enc_structure` + `Decoder`)**:
   * `CDSRingSigWord` (`encCDSRingSigWord`): CDS signature triple `(commits, chals, resps)`.
   * `AOSRingSigWord` (`encAOSRingSigWord`): Abe–Ohkubo–Suzuki cyclic signature `(c0, resps)`.
   * `RingSignQuery` (`encRingSignQuery`): signing query `(signer, msg)`.
   * `RingHashInput` (`encRingHashInput`): domain-separated hash point `(ring, msg, point)`.
   * `isCanonicalScalar`: canonical `ZMod q` representative check `(ofBits w % q).bits == w`.

2. **Word-level signing, verification, completeness bridges, and PPT certificates**:
   * `ringKeyGen`, `ringIdealKeyGen`: sampling an `m`-member ring via `schnorrSigKeyGen`
     (certified strict PPT and `m / 2 ^ n`-close to uniform `ringIdealKeyGen`).
   * `cdsRingSign`, `cdsRingVerify`: word-level CDS-style ring signatures
     ([CramerDamgardSchoenmakers1994]) with oracle-PPT certificates and completeness via
     `AOSRingSig.verify_sign`.
   * `aosRingSign`, `aosRingVerify`: word-level homogeneous Schnorr AOS cyclic-chain signatures
     (Abe–Ohkubo–Suzuki, ASIACRYPT 2002) with shared loop primitive `aosWalkStep`, oracle-PPT
     certificates, and completeness via `AOSRingSig.aosVerify_aosSign`.

## Scope

This module lifts only the fixed-group algebraic core in `CslibFrontier.Crypto.Protocols.AOSRingSig`
to canonical word codecs, strict-PPT / oracle-PPT algorithms, and exact completeness bridges over
any `PrimeOrderGroupFamily` with homogeneous Schnorr keys; heterogeneous-key AOS rings, linkability,
and asymptotic security reductions are in `AOSRingSig.Anonymity` and `AOSRingSig.Security` (still
for homogeneous Schnorr fixed rings). `RingAnonQuery` encodes fixed-ring challenge queries
`(i0, i1, msg)`.

## Main definitions

Re-exported publicly from `CslibFrontier.Crypto.Protocols.AOSRingSig.SchemeCore`:

* `Cslib.Crypto.Protocols.AOSRingSig.CDSRingSigWord`,
  `Cslib.Crypto.Protocols.AOSRingSig.encCDSRingSigWord`,
  `Cslib.Crypto.Protocols.AOSRingSig.decoderCDSRingSigWord`: canonical CDS signature codec.
* `Cslib.Crypto.Protocols.AOSRingSig.AOSRingSigWord`,
  `Cslib.Crypto.Protocols.AOSRingSig.encAOSRingSigWord`,
  `Cslib.Crypto.Protocols.AOSRingSig.decoderAOSRingSigWord`: canonical AOS signature codec.
* `Cslib.Crypto.Protocols.AOSRingSig.RingSignQuery`,
  `Cslib.Crypto.Protocols.AOSRingSig.RingAnonQuery`,
  `Cslib.Crypto.Protocols.AOSRingSig.RingHashInput`: canonical signing, fixed-ring anonymity, and
  domain-separated RO query codecs.
* `Cslib.Crypto.Protocols.AOSRingSig.ringKeyGen`,
  `Cslib.Crypto.Protocols.AOSRingSig.ringIdealKeyGen`: ring key generation and ideal law.
* `Cslib.Crypto.Protocols.AOSRingSig.cdsRingSign`,
  `Cslib.Crypto.Protocols.AOSRingSig.cdsRingVerify`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosRingSign`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosRingVerify`: word-level signing and verification
  (with uniform PPT certificates `isPPTOn_ringKeyGen`, `isOraclePPTOn_cdsRingSign`,
  `isOraclePPTOn_cdsRingVerify`, `isOraclePPTOn_aosRingSign`, and `isOraclePPTOn_aosRingVerify`).

Defined in this module:

* `Cslib.Crypto.Protocols.AOSRingSig.cdsTypedHash`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosTypedHash`,
  `Cslib.Crypto.Protocols.AOSRingSig.tableOracle`: typed-to-word hash bridges and deterministic
  RO table handler.

## Main results

Re-exported publicly from `CslibFrontier.Crypto.Protocols.AOSRingSig.SchemeCore`:

* `Cslib.Crypto.Protocols.AOSRingSig.closeTo_ringKeyGen`: total-variation closeness of `ringKeyGen`
  to `ringIdealKeyGen`.

Defined in this module:

* `Cslib.Crypto.Protocols.AOSRingSig.cdsRingVerify_cdsRingSign_evalWith`: deterministic RO
  completeness of `cdsRingSign` / `cdsRingVerify`.
* `Cslib.Crypto.Protocols.AOSRingSig.aosRingVerify_aosSign_evalWith`: deterministic RO
  completeness of `aosRingSign` / `aosRingVerify`.

## References

* [R. Cramer, I. Damgård, B. Schoenmakers, *Proofs of Partial Knowledge and Simplified Design
  of Witness Hiding Protocols*][CramerDamgardSchoenmakers1994].
* M. Abe, M. Ohkubo, K. Suzuki, *1-out-of-n Signatures from a Variety of Keys*, ASIACRYPT 2002.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.AOSRingSig

open Probability Turing.MultiTapeTM Protocols.ROMSignature
open scoped ENNReal NNReal

/-! ### Completeness and Algebraic Bridges -/

section Bridges

variable (F : PrimeOrderGroupFamily)

/-- Typed CDS random oracle induced by a word-level table `ro : List Bool → List Bool`. -/
def cdsTypedHash (d : F.Desc) (w : ℕ) (ro : List Bool → List Bool) {m : ℕ}
    (ring : Fin m → F.Carrier d) (msg : List Bool) (commits : Fin m → F.Carrier d) :
    ZMod (F.order d) :=
  (ofBits (List.take w (ro (encRingHashInput
    ⟨List.ofFn fun i => F.encode d (ring i), msg,
      encList encBits (List.ofFn fun i => F.encode d (commits i))⟩))) : ZMod (F.order d))

/-- Typed AOS random oracle induced by a word-level table `ro : List Bool → List Bool`. -/
def aosTypedHash (d : F.Desc) (w : ℕ) (ro : List Bool → List Bool) {m : ℕ}
    (ring : Fin m → F.Carrier d) (msg : List Bool) (point : F.Carrier d) : ZMod (F.order d) :=
  (ofBits (List.take w (ro (encRingHashInput
    ⟨List.ofFn fun i => F.encode d (ring i), msg, F.encode d point⟩))) : ZMod (F.order d))

/-- Deterministic oracle handler answering random-oracle queries via `ro : List Bool → List Bool`
and internal coin draws via `ProbComp.unifOracle`. -/
noncomputable def tableOracle (ro : List Bool → List Bool) :
    (q : ℕ ⊕ Unit × List Bool) →
      PMF (probOracleSpec (fun _ : Unit × List Bool => List Bool) q) :=
  OracleComp.sumHandler ProbComp.unifOracle (fun p => PMF.pure (ro p.2))

@[simp] private lemma evalWith_tableOracle_sample {α : Type} (ro : List Bool → List Bool)
    (p : ProbComp α) :
    OracleComp.evalWith (tableOracle ro) (ProbOracleComp.sample p) = ProbComp.eval p := by
  rw [ProbOracleComp.sample_eq_liftLeft, OracleComp.evalWith_eq_interpret, tableOracle,
    OracleComp.interpret_sumHandler_liftLeft, ← OracleComp.evalWith_eq_interpret]
  rfl

@[simp] private lemma evalWith_tableOracle_query (ro : List Bool → List Bool) (q : List Bool) :
    OracleComp.evalWith (tableOracle ro)
        (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), q)) =
      PMF.pure (ro q) := by
  rw [ProbOracleComp.query, OracleComp.evalWith_query]
  rfl

@[simp] private lemma pmf_pure_eq_pure_iff {α : Type*} {a b : α} :
    PMF.pure a = PMF.pure b ↔ a = b :=
  ⟨fun h => by
    have h0 := congrArg (fun p : PMF α => p a) h
    simp only [PMF.pure_apply, ↓reduceIte] at h0
    split_ifs at h0 with heq
    · exact heq
    · simp at h0,
   fun h => h ▸ rfl⟩

private lemma list_all_zip_fin {α β : Type} {l₁ : List α} {l₂ : List β}
    (hl : l₁.length = l₂.length) (p : α → β → Bool) :
    (l₁.zip l₂).all (fun x => p x.1 x.2) = true ↔
      ∀ i : Fin l₁.length, p l₁[i.val] (l₂[i.val]'(i.isLt.trans_eq hl)) = true := by
  simp only [List.all_eq_true, List.mem_iff_getElem]
  constructor
  · intro h i
    have hi : i.val < (l₁.zip l₂).length := by simp [← hl, i.isLt]
    have hi2 : i.val < l₂.length := i.isLt.trans_eq hl
    have hz : (l₁.zip l₂)[i.val]'hi = (l₁[i.val]'i.isLt, l₂[i.val]'hi2) := List.getElem_zip
    exact h _ ⟨i.val, hi, hz⟩
  · rintro h _ ⟨k, hk, rfl⟩
    have hk₁ : k < l₁.length := by simp at hk; omega
    have hk₂ : k < l₂.length := hk₁.trans_eq hl
    simpa [List.getElem_zip, hk₂] using h ⟨k, hk₁⟩

private lemma exists_fin_fn_of_canonical {q m : ℕ} [NeZero q] (ws : List (List Bool))
    (hlen : ws.length = m) (hcan : ∀ i : Fin m, isCanonicalScalar q ws[i.val] = true) :
    ∃ f : Fin m → ZMod q, ws = List.ofFn fun i => (f i).val.bits := by
  choose f hf using fun i : Fin m => (isCanonicalScalar_eq_true_iff _).mp (hcan i)
  refine ⟨f, List.ext_getElem (by simp [hlen]) fun k hk _ => ?_⟩
  simpa using hf ⟨k, hk.trans_eq hlen⟩

private lemma exists_fin_commits_of_encode {d : F.Desc} {m : ℕ}
    {ring commits chals resps : Fin m → List Bool}
    (u : Fin m → F.Carrier d) (hpk : ∀ i, ring i = F.encode d (u i))
    (hver : ∀ i, F.encodeSchnorrVerify d (ring i) (commits i) (chals i) (resps i) = true) :
    ∃ t : Fin m → F.Carrier d, ∀ i, commits i = F.encode d (t i) := by
  refine ⟨fun i => (ofBits (resps i) : ZMod (F.order d)) • F.generator d -
    (ofBits (chals i) : ZMod (F.order d)) • u i, fun i => ?_⟩
  have hi := hver i
  rw [hpk i, F.encodeSchnorrVerify_eq_true_iff] at hi
  exact hi

/-- Word-level CDS precheck acceptance characterizes canonical CDS transcripts with valid
per-index Schnorr verification equations. -/
theorem cdsVerifyPrecheck_eq_true_iff {d : F.Desc} {m : ℕ} [NeZero m]
    (ring : Fin m → F.Carrier d) (sigWord : List Bool) :
    (cdsVerifyPrecheck F d (List.ofFn fun i => F.encode d (ring i)) sigWord).1 = true ↔
      ∃ commits : Fin m → F.Carrier d, ∃ chals resps : Fin m → ZMod (F.order d),
        sigWord = encCDSRingSigWord ⟨List.ofFn fun i => F.encode d (commits i),
          List.ofFn fun i => F.encScalar d (chals i),
          List.ofFn fun i => F.encScalar d (resps i)⟩ ∧
        ∀ i, resps i • F.generator d = commits i + chals i • ring i := by
  unfold cdsVerifyPrecheck
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq, List.length_ofFn] at h
    rcases h with ⟨⟨⟨⟨⟨hsig, -⟩, hcL⟩, hzL⟩, hsL⟩, hall⟩
    have hlenAll : (List.ofFn fun i => F.encode d (ring i)).length =
        ((decoderCDSRingSigWord.decode sigWord).commits.zip
          ((decoderCDSRingSigWord.decode sigWord).chals.zip
            (decoderCDSRingSigWord.decode sigWord).resps)).length := by
      simp [hcL, hzL, hsL]
    have hfin := (list_all_zip_fin hlenAll
      (fun r v => isCanonicalScalar (F.order d) v.2.1 &&
        isCanonicalScalar (F.order d) v.2.2 && F.encodeSchnorrVerify d r v.1 v.2.1 v.2.2)).mp
      (by simpa using hall)
    simp only [Bool.and_eq_true] at hfin
    have hchals : ∀ i : Fin m, isCanonicalScalar (F.order d)
        ((decoderCDSRingSigWord.decode sigWord).chals[i.val]'(hzL ▸ i.isLt)) = true :=
      fun i => by simpa [List.getElem_zip] using (hfin ⟨i.val, by simp⟩).1.1
    have hresps : ∀ i : Fin m, isCanonicalScalar (F.order d)
        ((decoderCDSRingSigWord.decode sigWord).resps[i.val]'(hsL ▸ i.isLt)) = true :=
      fun i => by simpa [List.getElem_zip] using (hfin ⟨i.val, by simp⟩).1.2
    obtain ⟨chals, hchalsEq⟩ := exists_fin_fn_of_canonical _ hzL hchals
    obtain ⟨resps, hrespsEq⟩ := exists_fin_fn_of_canonical _ hsL hresps
    obtain ⟨commits, hcomEq⟩ := exists_fin_commits_of_encode F ring (fun _ => rfl) fun i => by
      have hh := (hfin ⟨i.val, by simp⟩).2
      simpa only [List.getElem_zip, List.getElem_ofFn] using hh
    refine ⟨commits, chals, resps, ?_, fun i => ?_⟩
    · rw [← hsig]
      refine congrArg encCDSRingSigWord (CDSRingSigWord.ext ?_ hchalsEq hrespsEq)
      exact List.ext_getElem (by simp [hcL]) fun k hk _ => by
        simpa [hcL] using hcomEq ⟨k, hcL ▸ hk⟩
    · have hv := (hfin ⟨i.val, by simp⟩).2
      simp only [List.getElem_zip, List.getElem_ofFn, hcomEq i, hchalsEq, hrespsEq,
        F.encodeSchnorrVerify_eq_true_iff, (F.encode_injective d).eq_iff, ofBits_bits,
        ZMod.natCast_zmod_val] at hv
      exact sub_eq_iff_eq_add.mp hv.symm
  · rintro ⟨commits, chals, resps, hsig, hrel⟩
    rw [hsig, decoderCDSRingSigWord.decode_enc]
    have hne : (List.ofFn fun i => F.encode d (ring i)).isEmpty = false := by
      simp [hmpos.ne']
    simp only [Bool.and_eq_true, Bool.not_eq_true', hne, beq_self_eq_true,
      List.length_ofFn, true_and, and_true]
    refine (list_all_zip_fin (by simp) (fun (r : List Bool)
        (v : List Bool × List Bool × List Bool) => isCanonicalScalar (F.order d) v.2.1 &&
          isCanonicalScalar (F.order d) v.2.2 && F.encodeSchnorrVerify d r v.1 v.2.1 v.2.2)).mpr ?_
    intro i
    have hiLt : i.val < m := by simpa using i.isLt
    have hsub : commits ⟨i.val, hiLt⟩ =
        resps ⟨i.val, hiLt⟩ • F.generator d - chals ⟨i.val, hiLt⟩ • ring ⟨i.val, hiLt⟩ := by
      rw [hrel ⟨i.val, hiLt⟩, add_sub_cancel_right]
    simp only [List.getElem_zip, List.getElem_ofFn, Bool.and_eq_true,
      isCanonicalScalar_zmod_val_bits, F.encodeSchnorrVerify_eq_true_iff,
      PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
      ZMod.natCast_zmod_val, hsub, and_self]

private lemma cdsRingVerify_evalWith_mpr {d : F.Desc} {w m : ℕ}
    (ro : List Bool → List Bool) (ring : Fin m → F.Carrier d) (msg sigWord : List Bool)
    (commits commits' : Fin m → F.Carrier d) (chals chals' resps' : Fin m → ZMod (F.order d))
    (hsigEq : sigWord = encCDSRingSigWord ⟨List.ofFn fun i => F.encode d (commits i),
      List.ofFn fun i => F.encScalar d (chals i),
      List.ofFn fun i => F.encScalar d (resps' i)⟩)
    (hsigEq' : sigWord = encCDSRingSigWord ⟨List.ofFn fun i => F.encode d (commits' i),
      List.ofFn fun i => F.encScalar d (chals' i),
      List.ofFn fun i => F.encScalar d (resps' i)⟩)
    (hsum' : ∑ i, chals' i = cdsTypedHash F d w ro ring msg commits') :
    sumMod (F.order d) (List.ofFn fun i => F.encScalar d (chals i)) =
      ofBits (List.take w (ro (encRingHashInput ⟨List.ofFn fun i => F.encode d (ring i),
        msg, encList encBits (List.ofFn fun i => F.encode d (commits i))⟩))) % F.order d := by
  have henc := congrArg decoderCDSRingSigWord.decode (hsigEq.symm.trans hsigEq')
  simp only [decoderCDSRingSigWord.decode_enc] at henc
  have hchEq : chals' = chals := funext fun i => by
    have := congrArg (fun s => s.chals[i.val]?) henc
    have h1 : F.encScalar d (chals i) = F.encScalar d (chals' i) := by simpa using this
    exact ((F.encScalar d).injective h1).symm
  have hcoEq : commits' = commits := funext fun i => by
    have := congrArg (fun s => s.commits[i.val]?) henc
    have h1 : F.encode d (commits i) = F.encode d (commits' i) := by simpa using this
    exact ((F.encode_injective d) h1).symm
  rcases hchEq.symm with rfl
  rcases hcoEq.symm with rfl
  have hsumMod : ((sumMod (F.order d)
        (List.ofFn fun i => F.encScalar d (chals i)) : ℕ) : ZMod (F.order d)) =
      ∑ i, chals i := by
    rw [sumMod_cast, List.ofFn_eq_map, List.map_map, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp [PrimeOrderGroupFamily.encScalar, ofBits_bits]
  have hval : ((sumMod (F.order d)
        (List.ofFn fun i => F.encScalar d (chals i)) : ℕ) : ZMod (F.order d)) =
      ((ofBits (List.take w (ro (encRingHashInput ⟨List.ofFn fun i => F.encode d (ring i),
        msg, encList encBits (List.ofFn fun i => F.encode d (commits i))⟩))) : ℕ) :
        ZMod (F.order d)) := by
    rw [hsumMod, hsum']; rfl
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (sumMod_lt (F.prime_order d).pos _)] using
    congrArg ZMod.val hval

/-- Against any deterministic oracle table `ro`, `cdsRingVerify` accepts iff the signature word
canonically encodes an accepting `AOSRingSig.verify` transcript under `cdsTypedHash`. -/
theorem cdsRingVerify_evalWith_eq_true_iff {d : F.Desc} {w m : ℕ} [NeZero m]
    (ro : List Bool → List Bool) (ring : Fin m → F.Carrier d) (msg sigWord : List Bool) :
    OracleComp.evalWith (tableOracle ro)
        (cdsRingVerify F d w (List.ofFn fun i => F.encode d (ring i)) msg sigWord) =
      PMF.pure true ↔
      ∃ commits : Fin m → F.Carrier d, ∃ chals resps : Fin m → ZMod (F.order d),
        sigWord = encCDSRingSigWord ⟨List.ofFn fun i => F.encode d (commits i),
          List.ofFn fun i => F.encScalar d (chals i),
          List.ofFn fun i => F.encScalar d (resps i)⟩ ∧
        AOSRingSig.verify (F.generator d) (cdsTypedHash F d w ro) ring msg
          ⟨commits, chals, resps⟩ := by
  unfold cdsRingVerify
  dsimp only
  by_cases hok : (cdsVerifyPrecheck F d
      (List.ofFn fun i => F.encode d (ring i)) sigWord).1 = true
  · obtain ⟨commits, chals, resps, hsigEq, hrel⟩ :=
      (cdsVerifyPrecheck_eq_true_iff F ring sigWord).mp hok
    have hpreEq : cdsVerifyPrecheck F d
        (List.ofFn fun i => F.encode d (ring i)) sigWord =
        (true, List.ofFn fun i => F.encode d (commits i),
          List.ofFn fun i => F.encScalar d (chals i)) := by
      have hdec : decoderCDSRingSigWord.decode sigWord =
          ⟨List.ofFn fun i => F.encode d (commits i),
            List.ofFn fun i => F.encScalar d (chals i),
            List.ofFn fun i => F.encScalar d (resps i)⟩ := by
        rw [hsigEq, decoderCDSRingSigWord.decode_enc]
      exact Prod.ext hok (by simp [cdsVerifyPrecheck, hdec])
    rw [hpreEq]
    dsimp only
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      OracleComp.evalWith_bind, OracleComp.evalWith_map, evalWith_tableOracle_query,
      OracleComp.evalWith_pure, PMF.pure_map, PMF.pure_bind, pmf_pure_eq_pure_iff,
      decide_eq_true_eq, beq_iff_eq]
    constructor
    · intro hsum
      refine ⟨commits, chals, resps, hsigEq, hrel, ?_⟩
      have hcast := congrArg (fun k : ℕ => (k : ZMod (F.order d))) hsum
      rw [ZMod.natCast_mod, sumMod_cast, List.ofFn_eq_map, List.map_map] at hcast
      have hsumL : (List.map ((fun w => (ofBits w : ZMod (F.order d))) ∘
          fun i => F.encScalar d (chals i)) (List.finRange m)).sum = ∑ i, chals i := by
        rw [Fin.sum_univ_def]
        exact congrArg List.sum (List.map_congr_left fun i _ => by
          simp [PrimeOrderGroupFamily.encScalar, ofBits_bits])
      rw [hsumL] at hcast
      exact hcast
    · rintro ⟨commits', chals', resps', hsigEq', _, hsum'⟩
      have henc := congrArg decoderCDSRingSigWord.decode (hsigEq.symm.trans hsigEq')
      simp only [decoderCDSRingSigWord.decode_enc] at henc
      have hre : resps' = resps := funext fun i => by
        have := congrArg (fun s => s.resps[i.val]?) henc
        have h1 : F.encScalar d (resps i) = F.encScalar d (resps' i) := by simpa using this
        exact ((F.encScalar d).injective h1).symm
      rcases hre.symm with rfl
      exact cdsRingVerify_evalWith_mpr F ro ring msg sigWord commits commits' chals chals'
        resps hsigEq hsigEq' hsum'
  · rcases hpre : cdsVerifyPrecheck F d
        (List.ofFn fun i => F.encode d (ring i)) sigWord with ⟨ok, commits, chals⟩
    have hokf : ok = false := by cases ok <;> simp_all
    dsimp only
    simp only [hokf, Bool.not_false, ↓reduceIte, OracleComp.evalWith_pure, pmf_pure_eq_pure_iff,
      Bool.false_eq_true, false_iff]
    rintro ⟨commits', chals', resps', hsigEq, hrel, _⟩
    exact hok ((cdsVerifyPrecheck_eq_true_iff F ring sigWord).mpr
      ⟨commits', chals', resps', hsigEq, hrel⟩)

private lemma cdsCommitList_eq_ofFn {d : F.Desc} {m : ℕ} (ring : Fin m → F.Carrier d)
    (π : Fin m) (r : ℕ) (cs ss : List ℕ) (hcs : cs.length = m) (hss : ss.length = m) :
    cdsCommitList F d (F.encode d (F.generator d)) (List.ofFn fun i => F.encode d (ring i))
      π.val r cs ss =
      List.ofFn fun i => F.encode d (AOSRingSig.signCommit (F.generator d) ring π
        (r : ZMod (F.order d))
        (fun j => (cs[j.val.val]'(by omega) : ZMod (F.order d)))
        (fun j => (ss[j.val.val]'(by omega) : ZMod (F.order d))) i) := by
  refine List.ext_getElem (by simp [cdsCommitList]) fun k hk _ => ?_
  have hkm : k < m := by simpa [cdsCommitList] using hk
  simp only [cdsCommitList, List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, zero_add,
    AOSRingSig.signCommit]
  by_cases hkpi : k = π.val
  · simp [hkpi, F.smul_encode]
  · have hNe : (⟨k, hkm⟩ : Fin m) ≠ π := fun h => hkpi (congrArg Fin.val h)
    have hgetC : cs.getD k 0 = cs[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, hcs, hkm]
    have hgetS : ss.getD k 0 = ss[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, hss, hkm]
    simp only [beq_iff_eq, hkpi, ↓reduceIte, hNe, ↓reduceDIte, hgetC, hgetS, F.smul_encode,
      F.add_encode]
    congr 2
    rw [ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, neg_smul, ← sub_eq_add_neg]

private lemma cdsOtherSum_cast {q m : ℕ} [NeZero q] (π : Fin m) (cs : List ℕ)
    (hcs : cs.length = m) :
    ((cdsOtherSum q π.val cs : ℕ) : ZMod q) =
      ∑ i : {i : Fin m // i ≠ π}, (cs[i.val.val]'(by omega) : ZMod q) := by
  have hne0 : (q == 0) = false := beq_false_of_ne (NeZero.ne q)
  have hfn : (fun acc (x : ℕ × ℕ) =>
      if (q == 0) = true then 0 else if x.2 == π.val then acc % q else (acc + x.1) % q) =
      (fun acc (x : ℕ × ℕ) => if x.2 == π.val then acc % q else (acc + x.1) % q) := by
    funext acc x; simp [hne0]
  have hfold : ∀ k ≤ m, ((List.foldl (fun acc (x : ℕ × ℕ) =>
      if q == 0 then 0 else if x.2 == π.val then acc % q else (acc + x.1) % q) 0
      ((cs.take k).zipIdx) : ℕ) : ZMod q) =
      ∑ i : Fin m, if i.val < k ∧ i ≠ π then (cs[i.val]'(by omega) : ZMod q) else 0 := by
    simp only [hfn]
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < m := hk
      have hklt : k < cs.length := by omega
      have hzip : ((cs.take (k + 1)).zipIdx) = (cs.take k).zipIdx ++ [(cs[k]'hklt, k)] := by
        rw [List.take_succ_eq_append_getElem hklt, List.zipIdx_append]
        simp [List.length_take, hklt.le]
      rw [hzip, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      by_cases hkpi : k = π.val
      · have hstepEq : (if (k == π.val) = true then
            (List.foldl (fun acc x => if (x.2 == π.val) = true then acc % q else (acc + x.1) % q)
              0 (cs.take k).zipIdx) % q
          else
            (List.foldl (fun acc x => if (x.2 == π.val) = true then acc % q else (acc + x.1) % q)
              0 (cs.take k).zipIdx + cs[k]'hklt) % q) =
            (List.foldl (fun acc x => if (x.2 == π.val) = true then acc % q else (acc + x.1) % q)
              0 (cs.take k).zipIdx) % q := by
          simp [hkpi]
        rw [hstepEq, ZMod.natCast_mod, ih hk'.le, hkpi]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i = π
        · subst hi; simp
        · have hneVal : i.val ≠ π.val := fun h => hi (Fin.ext h)
          by_cases hlt : i.val < π.val
          · simp [hi, hlt, Nat.lt_succ_of_lt hlt]
          · have hnot : ¬(i.val < π.val + 1) := fun h =>
              absurd (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h)) (by tauto)
            simp [hi, hlt, hnot]
      · have hkNe : (⟨k, hk'⟩ : Fin m) ≠ π := fun h => hkpi (congrArg Fin.val h)
        have hbeq : (k == π.val) = false := beq_false_of_ne hkpi
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add]
        have hsingle : (cs[k]'hklt : ZMod q) =
            ∑ i : Fin m, if i = ⟨k, hk'⟩ then (cs[k]'hklt : ZMod q) else 0 := by simp
        rw [ih hk'.le, hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hik : i = ⟨k, hk'⟩
        · subst hik; simp [hkNe]
        · have hik' : i.val ≠ k := fun h => hik (Fin.ext h)
          simp [hik, le_iff_lt_or_eq, hik']
  have hmain := hfold m le_rfl
  rw [List.take_of_length_le hcs.le] at hmain
  rw [cdsOtherSum, ZMod.natCast_mod, hmain]
  rw [← Finset.sum_subtype (Finset.univ.filter fun i : Fin m => i ≠ π)
    (by intro i; simp) (fun i => (cs[i.val]'(by omega) : ZMod q)), Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]

private lemma cdsFinishSig_chal_eq {d : F.Desc} {w m : ℕ}
    (ro : List Bool → List Bool) (ring : Fin m → F.Carrier d) (π : Fin m) (msg : List Bool)
    (sk : ZMod (F.order d)) (r : ℕ) (cs ss : List ℕ) (hcs : cs.length = m) (hss : ss.length = m) :
    let cSim : {i : Fin m // i ≠ π} → ZMod (F.order d) :=
      fun i => (cs[i.val.val]'(by omega) : ZMod (F.order d))
    let sSim : {i : Fin m // i ≠ π} → ZMod (F.order d) :=
      fun i => (ss[i.val.val]'(by omega) : ZMod (F.order d))
    let sig := AOSRingSig.sign (F.generator d) (cdsTypedHash F d w ro) ring msg π sk
      (r : ZMod (F.order d)) cSim sSim
    let commits := cdsCommitList F d (F.encode d (F.generator d))
      (List.ofFn fun i => F.encode d (ring i)) π.val r cs ss
    let hBits := List.take w (ro (encRingHashInput
      ⟨List.ofFn fun i => F.encode d (ring i), msg, encList encBits commits⟩))
    (List.ofFn fun i => F.encScalar d (sig.chal i)) =
      (cs.zipIdx).map (fun (c, i) => (if i == π.val then
        (ofBits hBits + F.order d - cdsOtherSum (F.order d) π.val cs % F.order d) % F.order d
      else c % F.order d).bits) := by
  intro cSim sSim sig commits hBits
  have hcom := cdsCommitList_eq_ofFn F ring π r cs ss hcs hss
  refine List.ext_getElem (by simp [hcs]) fun k hk _ => ?_
  have hkm : k < m := by simpa using hk
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_zipIdx, zero_add,
    PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply, sig,
    AOSRingSig.sign]
  by_cases hkpi : k = π.val
  · have hEq : (⟨k, hkm⟩ : Fin m) = π := Fin.ext hkpi
    simp only [↓reduceDIte, hkpi, beq_self_eq_true, ↓reduceIte, AOSRingSig.signChalPi,
      cdsTypedHash]
    congr 1
    have hcast : (((ofBits hBits + F.order d -
          cdsOtherSum (F.order d) π.val cs % F.order d) % F.order d : ℕ) : ZMod (F.order d)) =
        (ofBits hBits : ZMod (F.order d)) - ∑ i : {i : Fin m // i ≠ π}, cSim i := by
      have hsubLe : cdsOtherSum (F.order d) π.val cs % F.order d ≤ ofBits hBits + F.order d :=
        (Nat.mod_lt _ (F.prime_order d).pos).le.trans (Nat.le_add_left _ _)
      rw [ZMod.natCast_mod, Nat.cast_sub hsubLe, Nat.cast_add, ZMod.natCast_self, add_zero,
        ZMod.natCast_mod, cdsOtherSum_cast π cs hcs]
    have hBitsEq : hBits = List.take w (ro (encRingHashInput
        ⟨List.ofFn fun i => F.encode d (ring i), msg,
          encList encBits (List.ofFn fun i =>
            F.encode d (AOSRingSig.signCommit (F.generator d) ring π (r : ZMod (F.order d))
              cSim sSim i))⟩)) := by
      dsimp only [hBits, commits]
      rw [hcom]
    rw [← hBitsEq, ← hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_refl _)]
  · have hNe : (⟨k, hkm⟩ : Fin m) ≠ π := fun h => hkpi (congrArg Fin.val h)
    simp [hNe, hkpi, ZMod.val_natCast, cSim]

private lemma cdsFinishSig_resp_eq {d : F.Desc} {w m : ℕ}
    (ro : List Bool → List Bool) (ring : Fin m → F.Carrier d) (π : Fin m) (msg : List Bool)
    (sk : ZMod (F.order d)) (r : ℕ) (cs ss : List ℕ) (hcs : cs.length = m) (hss : ss.length = m) :
    let cSim : {i : Fin m // i ≠ π} → ZMod (F.order d) :=
      fun i => (cs[i.val.val]'(by omega) : ZMod (F.order d))
    let sSim : {i : Fin m // i ≠ π} → ZMod (F.order d) :=
      fun i => (ss[i.val.val]'(by omega) : ZMod (F.order d))
    let sig := AOSRingSig.sign (F.generator d) (cdsTypedHash F d w ro) ring msg π sk
      (r : ZMod (F.order d)) cSim sSim
    let commits := cdsCommitList F d (F.encode d (F.generator d))
      (List.ofFn fun i => F.encode d (ring i)) π.val r cs ss
    let hBits := List.take w (ro (encRingHashInput
      ⟨List.ofFn fun i => F.encode d (ring i), msg, encList encBits commits⟩))
    (List.ofFn fun i => F.encScalar d (sig.resp i)) =
      (ss.zipIdx).map (fun (s, i) => (if i == π.val then
        (r + (ofBits hBits + F.order d -
          cdsOtherSum (F.order d) π.val cs % F.order d) % F.order d *
          ofBits (F.encScalar d sk)) % F.order d
      else s % F.order d).bits) := by
  intro cSim sSim sig commits hBits
  have hchal := cdsFinishSig_chal_eq F (w := w) ro ring π msg sk r cs ss hcs hss
  refine List.ext_getElem (by simp [hss]) fun k hk _ => ?_
  have hkm : k < m := by simpa using hk
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_zipIdx, zero_add,
    PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply, sig,
    AOSRingSig.sign]
  by_cases hkpi : k = π.val
  · simp only [↓reduceDIte, hkpi, beq_self_eq_true, ↓reduceIte, ofBits_bits]
    have hchalAt : AOSRingSig.signChalPi (F.generator d) (cdsTypedHash F d w ro) ring msg π
          (r : ZMod (F.order d)) cSim sSim =
        (((ofBits hBits + F.order d -
          cdsOtherSum (F.order d) π.val cs % F.order d) % F.order d : ℕ) :
          ZMod (F.order d)) := by
      have hc : cs[k]? = some (cs[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have hof : (List.ofFn fun i => F.encScalar d (sig.chal i))[k]? =
          some (F.encScalar d (sig.chal ⟨k, hkm⟩)) := by
        simp [hkm]
      have h0 := congrArg (fun x => (ofBits x : ZMod (F.order d)))
        (congrArg (fun l => l.getD k []) hchal)
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        hof, List.getElem?_map, List.getElem?_zipIdx, hc] at h0
      have h0' := h0
      simp only [Option.map_some, zero_add, hkpi, beq_self_eq_true, ↓reduceIte,
        Option.getD_some, sig, AOSRingSig.sign, ↓reduceDIte,
        PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
        ofBits_bits, ZMod.natCast_zmod_val] at h0'
      exact h0'
    rw [hchalAt]
    exact congrArg Nat.bits (by
      rw [← ZMod.val_natCast (n := F.order d)
        (r + (ofBits hBits + F.order d - cdsOtherSum (F.order d) π.val cs % F.order d) %
          F.order d * sk.val)]
      congr 1; push_cast; simp [ZMod.natCast_mod])
  · have hNe : (⟨k, hkm⟩ : Fin m) ≠ π := fun h => hkpi (congrArg Fin.val h)
    simp [hNe, hkpi, ZMod.val_natCast, sSim]

private lemma cdsFinishSig_eq_enc_sign {d : F.Desc} {w m : ℕ}
    (ro : List Bool → List Bool) (ring : Fin m → F.Carrier d) (π : Fin m) (msg : List Bool)
    (sk : ZMod (F.order d)) (r : ℕ) (cs ss : List ℕ) (hcs : cs.length = m) (hss : ss.length = m) :
    let cSim : {i : Fin m // i ≠ π} → ZMod (F.order d) :=
      fun i => (cs[i.val.val]'(by omega) : ZMod (F.order d))
    let sSim : {i : Fin m // i ≠ π} → ZMod (F.order d) :=
      fun i => (ss[i.val.val]'(by omega) : ZMod (F.order d))
    let sig := AOSRingSig.sign (F.generator d) (cdsTypedHash F d w ro) ring msg π sk
      (r : ZMod (F.order d)) cSim sSim
    let commits := cdsCommitList F d (F.encode d (F.generator d))
      (List.ofFn fun i => F.encode d (ring i)) π.val r cs ss
    let hBits := List.take w (ro (encRingHashInput
      ⟨List.ofFn fun i => F.encode d (ring i), msg, encList encBits commits⟩))
    cdsFinishSig (F.order d) π.val (ofBits (F.encScalar d sk)) r commits cs ss hBits =
      encCDSRingSigWord ⟨List.ofFn fun i => F.encode d (sig.commit i),
        List.ofFn fun i => F.encScalar d (sig.chal i),
        List.ofFn fun i => F.encScalar d (sig.resp i)⟩ := by
  intro cSim sSim sig commits hBits
  have hcom := cdsCommitList_eq_ofFn F ring π r cs ss hcs hss
  have hchal := cdsFinishSig_chal_eq F (w := w) ro ring π msg sk r cs ss hcs hss
  have hresp := cdsFinishSig_resp_eq F (w := w) ro ring π msg sk r cs ss hcs hss
  simp only [cdsFinishSig, sig, AOSRingSig.sign]
  rw [← hcom, ← hchal, ← hresp]
  rfl

/-- **CDS Ring Completeness (deterministic RO):** every signature word emitted by `cdsRingSign` for
an honest member `ring π = sk • g` verifies with probability `1`. -/
theorem cdsRingVerify_cdsRingSign_evalWith {n : ℕ} {d : F.Desc} {w m : ℕ} [NeZero m]
    (ro : List Bool → List Bool) (ring : Fin m → F.Carrier d) (π : Fin m)
    {sk : ZMod (F.order d)} (hsk : ring π = sk • F.generator d) (msg sigWord : List Bool)
    (hsig : sigWord ∈ (OracleComp.evalWith (tableOracle ro)
      (cdsRingSign F n d w (List.ofFn fun i => F.encode d (ring i)) π
        (F.encScalar d sk) msg)).support) :
    OracleComp.evalWith (tableOracle ro)
      (cdsRingVerify F d w (List.ofFn fun i => F.encode d (ring i)) msg sigWord) =
      PMF.pure true := by
  have hmpos : (m == 0) = false := beq_false_of_ne (NeZero.ne m)
  simp only [cdsRingSign, List.length_ofFn, hmpos, π.isLt, decide_true, Bool.not_true,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, OracleComp.evalWith_bind,
    evalWith_tableOracle_sample, OracleComp.evalWith_map, evalWith_tableOracle_query,
    OracleComp.evalWith_pure, PMF.pure_map, PMF.pure_bind, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, ProbComp.mem_support_replicate_iff] at hsig
  rcases hsig with ⟨r, -, cs, ⟨hcsLen, -⟩, ss, ⟨hssLen, -⟩, rfl⟩
  rw [cdsRingVerify_evalWith_eq_true_iff]
  let cSim : {i : Fin m // i ≠ π} → ZMod (F.order d) :=
    fun i => (cs[i.val.val]'(by omega) : ZMod (F.order d))
  let sSim : {i : Fin m // i ≠ π} → ZMod (F.order d) :=
    fun i => (ss[i.val.val]'(by omega) : ZMod (F.order d))
  let sig := AOSRingSig.sign (F.generator d) (cdsTypedHash F d w ro) ring msg π sk
    (r : ZMod (F.order d)) cSim sSim
  refine ⟨sig.commit, sig.chal, sig.resp,
    cdsFinishSig_eq_enc_sign F ro ring π msg sk r cs ss hcsLen hssLen,
    AOSRingSig.verify_sign (F.generator d) (cdsTypedHash F d w ro) ring msg π hsk
      (r : ZMod (F.order d)) cSim sSim⟩

/-- Deterministic single-step transition of `aosWalkStep` against an oracle function `ro`. -/
private def aosWalkPureStep (d : F.Desc) (w : ℕ) (ro : List Bool → List Bool)
    (ring : List (List Bool)) (msg : List Bool) (resps : List (List Bool))
    (st : ℕ × List Bool) : ℕ × List Bool :=
  (st.1 + 1, List.take w (ro (encRingHashInput ⟨ring, msg,
    F.schnorrRecoverCommitBits (d, ring.getD st.1 [], st.2, resps.getD st.1 [])⟩)))

private lemma aosWalkStep_evalWith (d : F.Desc) (w : ℕ) (ro : List Bool → List Bool)
    (ring : List (List Bool)) (msg : List Bool) (resps : List (List Bool)) (st : ℕ × List Bool) :
    OracleComp.evalWith (tableOracle ro) (aosWalkStep F d w ring msg resps st) =
      PMF.pure (aosWalkPureStep F d w ro ring msg resps st) := by
  simp [aosWalkStep, aosWalkPureStep]

private lemma iterate_aosWalkStep_evalWith (d : F.Desc) (w : ℕ) (ro : List Bool → List Bool)
    (ring : List (List Bool)) (msg : List Bool) (resps : List (List Bool))
    (count : ℕ) (st : ℕ × List Bool) :
    OracleComp.evalWith (tableOracle ro)
        (OracleComp.iterate count (aosWalkStep F d w ring msg resps) st) =
      PMF.pure ((aosWalkPureStep F d w ro ring msg resps)^[count] st) := by
  induction count generalizing st with
  | zero => simp
  | succ count ih =>
    rw [OracleComp.iterate_succ_bind, OracleComp.evalWith_bind, aosWalkStep_evalWith,
      PMF.pure_bind, ih, Function.iterate_succ_apply]

private lemma iterate_aosWalkPureStep_fst (d : F.Desc) (w : ℕ) (ro : List Bool → List Bool)
    (ring : List (List Bool)) (msg : List Bool) (resps : List (List Bool))
    (count : ℕ) (st : ℕ × List Bool) :
    ((aosWalkPureStep F d w ro ring msg resps)^[count] st).1 = st.1 + count := by
  induction count generalizing st with
  | zero => simp
  | succ count ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [aosWalkPureStep]; omega

private lemma iterate_aosWalkPureStep_eq_aosWalk {d : F.Desc} {w m : ℕ}
    (ro : List Bool → List Bool) (ring : Fin m → F.Carrier d) (msg : List Bool)
    (resps : Fin m → ZMod (F.order d)) :
    ∀ (count start : ℕ) (_hst : start + count ≤ m) (c0 : List Bool),
      (ofBits ((aosWalkPureStep F d w ro (List.ofFn fun i => F.encode d (ring i)) msg
          (List.ofFn fun i => F.encScalar d (resps i)))^[count] (start, c0)).2 :
          ZMod (F.order d)) =
        AOSRingSig.aosWalk (F.generator d) (aosTypedHash F d w ro) ring msg resps
          (ofBits c0 : ZMod (F.order d)) (((List.finRange m).drop start).take count) := by
  intro count
  induction count with
  | zero =>
    intro start _ c0
    simp [AOSRingSig.aosWalk]
  | succ count ih =>
    intro start hst c0
    have hlt : start < (List.finRange m).length := by simp; omega
    have htake : ((List.finRange m).drop start).take (count + 1) =
        ⟨start, by omega⟩ :: ((List.finRange m).drop (start + 1)).take count := by
      simp [List.drop_eq_getElem_cons hlt, List.take_succ_cons]
    rw [htake, AOSRingSig.aosWalk, List.foldl_cons, Function.iterate_succ_apply]
    dsimp only [aosWalkPureStep]
    have ih' := ih (start + 1) (by omega)
      (List.take w (ro (encRingHashInput ⟨List.ofFn fun i => F.encode d (ring i), msg,
        F.schnorrRecoverCommitBits (d, (List.ofFn fun i => F.encode d (ring i)).getD start [],
          c0, (List.ofFn fun i => F.encScalar d (resps i)).getD start [])⟩)))
    rw [ih']
    congr 1
    simp only [AOSRingSig.aosStep, aosTypedHash, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simp; omega :
        start < (List.ofFn fun i => F.encode d (ring i)).length),
      List.getElem?_eq_getElem (by simp; omega :
        start < (List.ofFn fun i => F.encScalar d (resps i)).length),
      Option.getD_some, List.getElem_ofFn, List.getElem_ofFn,
      PrimeOrderGroupFamily.schnorrRecoverCommitBits_encode]
    simp [PrimeOrderGroupFamily.encScalar, ofBits_bits]

private lemma aosVerifyPrecheck_eq_true_iff {d : F.Desc} {w m : ℕ} [NeZero m]
    (ring : Fin m → F.Carrier d) (sigWord : List Bool) :
    ((encAOSRingSigWord (decoderAOSRingSigWord.decode sigWord) == sigWord) &&
      !(List.ofFn fun i => F.encode d (ring i)).isEmpty &&
      ((decoderAOSRingSigWord.decode sigWord).resps.length == m) &&
      ((decoderAOSRingSigWord.decode sigWord).c0.length == w) &&
      (decoderAOSRingSigWord.decode sigWord).resps.all
        (fun s => isCanonicalScalar (F.order d) s)) = true ↔
      ∃ c0Word : List Bool, ∃ resps : Fin m → ZMod (F.order d),
        c0Word.length = w ∧
        sigWord = encAOSRingSigWord ⟨c0Word, List.ofFn fun i => F.encScalar d (resps i)⟩ := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_iff_getElem] at h
    rcases h with ⟨⟨⟨⟨hsig, -⟩, hsL⟩, hcL⟩, hcan⟩
    obtain ⟨resps, hrespsEq⟩ := exists_fin_fn_of_canonical _ hsL fun i =>
      hcan _ ⟨i.val, hsL ▸ i.isLt, rfl⟩
    have hdec : decoderAOSRingSigWord.decode sigWord =
        ⟨(decoderAOSRingSigWord.decode sigWord).c0, List.ofFn fun i => F.encScalar d (resps i)⟩ :=
      AOSRingSigWord.ext rfl hrespsEq
    refine ⟨(decoderAOSRingSigWord.decode sigWord).c0, resps, hcL, ?_⟩
    exact hsig.symm.trans (congrArg encAOSRingSigWord hdec)
  · rintro ⟨c0Word, resps, hcL, hsig⟩
    rw [hsig, decoderAOSRingSigWord.decode_enc]
    simp [hmpos.ne', hcL, List.all_eq_true, List.mem_ofFn,
      PrimeOrderGroupFamily.encScalar, isCanonicalScalar_zmod_val_bits]

/-- Against any deterministic oracle table `ro`, acceptance of `aosRingVerify` extracts a canonical
`AOSRingSigWord` encoding a cyclic transcript `(c0Word, resps)` satisfying `AOSRingSig.aosVerify`
under `aosTypedHash`. -/
theorem aosRingVerify_evalWith_implies_aosVerify {d : F.Desc} {w m : ℕ} [NeZero m]
    (ro : List Bool → List Bool) (ring : Fin m → F.Carrier d) (msg sigWord : List Bool)
    (hver : OracleComp.evalWith (tableOracle ro)
      (aosRingVerify F d w (List.ofFn fun i => F.encode d (ring i)) msg sigWord) =
      PMF.pure true) :
    ∃ c0Word : List Bool, ∃ resps : Fin m → ZMod (F.order d),
      c0Word.length = w ∧
      sigWord = encAOSRingSigWord ⟨c0Word, List.ofFn fun i => F.encScalar d (resps i)⟩ ∧
      AOSRingSig.aosVerify (F.generator d) (aosTypedHash F d w ro) ring msg
        ⟨(ofBits c0Word : ZMod (F.order d)), resps⟩ := by
  unfold aosRingVerify at hver
  dsimp only at hver
  by_cases hok : ((encAOSRingSigWord (decoderAOSRingSigWord.decode sigWord) == sigWord) &&
      !(List.ofFn fun i => F.encode d (ring i)).isEmpty &&
      ((decoderAOSRingSigWord.decode sigWord).resps.length ==
        (List.ofFn fun i => F.encode d (ring i)).length) &&
      ((decoderAOSRingSigWord.decode sigWord).c0.length == w) &&
      (decoderAOSRingSigWord.decode sigWord).resps.all
        (fun s => isCanonicalScalar (F.order d) s)) = true
  · have hok' : ((encAOSRingSigWord (decoderAOSRingSigWord.decode sigWord) == sigWord) &&
        !(List.ofFn fun i => F.encode d (ring i)).isEmpty &&
        ((decoderAOSRingSigWord.decode sigWord).resps.length == m) &&
        ((decoderAOSRingSigWord.decode sigWord).c0.length == w) &&
        (decoderAOSRingSigWord.decode sigWord).resps.all
          (fun s => isCanonicalScalar (F.order d) s)) = true := by
      simpa [List.length_ofFn] using hok
    obtain ⟨c0Word, resps, hcL, hsigEq⟩ := (aosVerifyPrecheck_eq_true_iff F ring sigWord).mp hok'
    have hok'' : (encAOSRingSigWord ⟨c0Word, List.ofFn fun i => F.encScalar d (resps i)⟩ ==
          encAOSRingSigWord ⟨c0Word, List.ofFn fun i => F.encScalar d (resps i)⟩ &&
        !(List.ofFn fun i => F.encode d (ring i)).isEmpty &&
        (List.ofFn fun i => F.encScalar d (resps i)).length ==
          (List.ofFn fun i => F.encode d (ring i)).length &&
        c0Word.length == w &&
        (List.ofFn fun i => F.encScalar d (resps i)).all fun s =>
          isCanonicalScalar (F.order d) s) = true := by
      rw [hsigEq, decoderAOSRingSigWord.decode_enc] at hok
      exact hok
    rw [hsigEq, decoderAOSRingSigWord.decode_enc] at hver
    rw [show (!(encAOSRingSigWord ⟨c0Word, List.ofFn fun i => F.encScalar d (resps i)⟩ ==
          encAOSRingSigWord ⟨c0Word, List.ofFn fun i => F.encScalar d (resps i)⟩ &&
        !(List.ofFn fun i => F.encode d (ring i)).isEmpty &&
        (List.ofFn fun i => F.encScalar d (resps i)).length ==
          (List.ofFn fun i => F.encode d (ring i)).length &&
        c0Word.length == w &&
        (List.ofFn fun i => F.encScalar d (resps i)).all fun s =>
          isCanonicalScalar (F.order d) s)) = false from congrArg Bool.not hok''] at hver
    simp only [Bool.false_eq_true, ↓reduceIte, OracleComp.evalWith_bind,
      iterate_aosWalkStep_evalWith, OracleComp.evalWith_pure, PMF.pure_bind,
      pmf_pure_eq_pure_iff, decide_eq_true_eq, beq_iff_eq, List.length_ofFn] at hver
    refine ⟨c0Word, resps, hcL, hsigEq, ?_⟩
    unfold AOSRingSig.aosVerify
    have htake : ((List.finRange m).drop 0).take m = List.finRange m := by simp
    have hwalk :=
      iterate_aosWalkPureStep_eq_aosWalk (w := w) F ro ring msg resps m 0 (by omega) c0Word
    rw [htake] at hwalk
    rw [hver] at hwalk
    exact hwalk.symm
  · simp only [hok, Bool.not_false, ↓reduceIte, OracleComp.evalWith_pure, pmf_pure_eq_pure_iff,
      Bool.false_eq_true] at hver

private lemma iterate_aosWalkPureStep_congr {d : F.Desc} {w : ℕ} (ro : List Bool → List Bool)
    (ring : List (List Bool)) (msg : List Bool) (r₁ r₂ : List (List Bool)) :
    ∀ (count start : ℕ) (c : List Bool),
      (∀ i, start ≤ i → i < start + count → r₁.getD i [] = r₂.getD i []) →
      (aosWalkPureStep F d w ro ring msg r₁)^[count] (start, c) =
        (aosWalkPureStep F d w ro ring msg r₂)^[count] (start, c) := by
  intro count
  induction count with
  | zero => intro _ _ _; rfl
  | succ count ih =>
    intro start c hagree
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hget := hagree start (le_refl _) (by omega)
    have hhead : aosWalkPureStep F d w ro ring msg r₁ (start, c) =
        aosWalkPureStep F d w ro ring msg r₂ (start, c) := by
      simp only [aosWalkPureStep, hget]
    rw [hhead]
    exact ih (start + 1) _ fun i hi1 hi2 => hagree i (by omega) (by omega)

private lemma aosRingSign_resps_canonical {d : F.Desc} {m : ℕ} (π : Fin m)
    (sk : ZMod (F.order d)) (r : ℕ) (ss : List ℕ) (hss : ss.length = m) (cPi : List Bool) :
    let resps0 := ss.map fun s => (s % F.order d).bits
    let sPi := F.schnorrRespondBits (d, F.encScalar d sk, (r % F.order d).bits, cPi)
    let resps := resps0.zipIdx.map fun (s, i) => if i == π.val then sPi else s
    resps.length = m ∧ ∀ s ∈ resps, isCanonicalScalar (F.order d) s = true := by
  intro resps0 sPi resps
  refine ⟨by simp [resps, resps0, hss], fun s hs => ?_⟩
  rw [List.mem_map] at hs
  rcases hs with ⟨⟨s₀, i⟩, hmem, rfl⟩
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨k, hk, hget⟩
  rw [List.length_zipIdx, List.length_map, hss] at hk
  rw [List.getElem_zipIdx, zero_add] at hget
  have hpi : i = k := (congrArg Prod.snd hget).symm
  subst hpi
  have hs0 : s₀ = (ss[i]'(by omega) % F.order d).bits := by
    have := congrArg Prod.fst hget
    simpa [resps0] using this.symm
  dsimp only
  split_ifs
  · have hsPi : sPi = F.encScalar d ((r : ZMod (F.order d)) +
        (ofBits cPi : ZMod (F.order d)) * sk) := by
      simp only [sPi, PrimeOrderGroupFamily.schnorrRespondBits, PrimeOrderGroupFamily.encScalar,
        Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits]
      congr 1; rw [← ZMod.val_natCast (n := F.order d)]; simp [ZMod.natCast_mod]
    rw [hsPi]; exact isCanonicalScalar_zmod_val_bits _
  · rw [hs0]
    exact (isCanonicalScalar_eq_true_iff _).mpr ⟨(ss[i]'(by omega) : ZMod (F.order d)),
      by simp [ZMod.val_natCast]⟩

private lemma aosRingVerify_aosSign_step {d : F.Desc} {w m : ℕ}
    (ro : List Bool → List Bool) (ring : Fin m → F.Carrier d) (π : Fin m) (msg : List Bool)
    {sk : ZMod (F.order d)} (hsk : ring π = sk • F.generator d)
    (r : ℕ) (resps0 resps : List (List Bool)) (c0 cHead : List Bool)
    (_hrespsLen : resps.length = m) (hst1 : ((aosWalkPureStep F d w ro
      (List.ofFn fun i => F.encode d (ring i)) msg resps0)^[π.val] (0, c0)).1 = π.val)
    (hcHead : cHead = ((aosWalkPureStep F d w ro
      (List.ofFn fun i => F.encode d (ring i)) msg resps0)^[π.val] (0, c0)).2)
    (hrespsPi : resps[π.val]? = some (F.schnorrRespondBits
      (d, F.encScalar d sk, (r % F.order d).bits, cHead))) :
    aosWalkPureStep F d w ro (List.ofFn fun i => F.encode d (ring i)) msg resps
      ((aosWalkPureStep F d w ro (List.ofFn fun i => F.encode d (ring i)) msg resps0)^[π.val]
        (0, c0)) =
      (π.val + 1, List.take w (ro (encRingHashInput
        ⟨List.ofFn fun i => F.encode d (ring i), msg,
          F.schnorrCommitBits (d, (r % F.order d).bits)⟩))) := by
  let ringW := List.ofFn fun i => F.encode d (ring i)
  let sPi := F.schnorrRespondBits (d, F.encScalar d sk, (r % F.order d).bits, cHead)
  have hpiW : π.val < ringW.length := by simp [ringW, π.isLt]
  have hrec : F.schnorrRecoverCommitBits (d, ringW.getD π.val [],
      ((aosWalkPureStep F d w ro ringW msg resps0)^[π.val] (0, c0)).2,
      resps.getD π.val []) = F.schnorrCommitBits (d, (r % F.order d).bits) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hpiW, hrespsPi, ← hcHead]
    simp only [ringW, Option.getD_some, List.getElem_ofFn, hsk, F.schnorrRecoverCommitBits_encode]
    have hsPiVal : (ofBits sPi : ZMod (F.order d)) =
        (r : ZMod (F.order d)) + (ofBits cHead : ZMod (F.order d)) * sk := by
      simp [sPi, PrimeOrderGroupFamily.schnorrRespondBits, PrimeOrderGroupFamily.encScalar,
        ofBits_bits, ZMod.natCast_mod]
    rw [show ofBits (F.schnorrRespondBits (d, F.encScalar d sk, (r % F.order d).bits, cHead)) =
        ofBits sPi from rfl, hsPiVal, add_smul, mul_smul, add_sub_cancel_right]
    simp [PrimeOrderGroupFamily.schnorrCommitBits, F.smul_encode]
  dsimp only [aosWalkPureStep]
  rw [hst1, hrec]

/-- **AOS Ring Completeness (deterministic RO):** every signature word emitted by `aosRingSign` for
an honest member `ring π = sk • g` verifies with probability `1` whenever the oracle returns words
of length at least `w`. -/
theorem aosRingVerify_aosSign_evalWith {n : ℕ} {d : F.Desc} {w m : ℕ} [NeZero m]
    (ro : List Bool → List Bool) (hro : ∀ q, w ≤ (ro q).length)
    (ring : Fin m → F.Carrier d) (π : Fin m) {sk : ZMod (F.order d)}
    (hsk : ring π = sk • F.generator d) (msg sigWord : List Bool)
    (hsig : sigWord ∈ (OracleComp.evalWith (tableOracle ro)
      (aosRingSign F n d w (List.ofFn fun i => F.encode d (ring i)) π
        (F.encScalar d sk) msg)).support) :
    OracleComp.evalWith (tableOracle ro)
      (aosRingVerify F d w (List.ofFn fun i => F.encode d (ring i)) msg sigWord) =
      PMF.pure true := by
  have hmpos : (m == 0) = false := beq_false_of_ne (NeZero.ne m)
  simp only [aosRingSign, List.length_ofFn, hmpos, π.isLt, decide_true, Bool.not_true,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, OracleComp.evalWith_bind,
    evalWith_tableOracle_sample, OracleComp.evalWith_map, evalWith_tableOracle_query,
    iterate_aosWalkStep_evalWith, OracleComp.evalWith_pure, PMF.pure_map, PMF.pure_bind,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, ProbComp.mem_support_replicate_iff] at hsig
  rcases hsig with ⟨r, -, ss, ⟨hssLen, -⟩, rfl⟩
  let ringW := List.ofFn fun i => F.encode d (ring i)
  let resps0 := ss.map fun s => (s % F.order d).bits
  let rPoint := F.schnorrCommitBits (d, (r % F.order d).bits)
  let cSucc := List.take w (ro (encRingHashInput ⟨ringW, msg, rPoint⟩))
  let stTail := (aosWalkPureStep F d w ro ringW msg resps0)^[m - 1 - π.val] (π.val + 1, cSucc)
  let stHead := (aosWalkPureStep F d w ro ringW msg resps0)^[π.val] (0, stTail.2)
  let sPi := F.schnorrRespondBits (d, F.encScalar d sk, (r % F.order d).bits, stHead.2)
  let resps := resps0.zipIdx.map fun (s, i) => if i == π.val then sPi else s
  obtain ⟨hrespsLen, hcan⟩ := aosRingSign_resps_canonical F π sk r ss hssLen stHead.2
  have hc0Len : stTail.2.length = w := by
    rcases Nat.eq_zero_or_pos (m - 1 - π.val) with h0 | hpos
    · simp [stTail, h0, cSucc, List.length_take_of_le (hro _)]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simp [stTail, hk, Function.iterate_succ_apply', aosWalkPureStep,
        List.length_take_of_le (hro _)]
  have hok : (!ringW.isEmpty && (resps.length == ringW.length) && (stTail.2.length == w) &&
      resps.all (fun s => isCanonicalScalar (F.order d) s)) = true := by
    have hrL : resps.length = ringW.length := by rw [hrespsLen]; simp [ringW]
    have hca : resps.all (fun s => isCanonicalScalar (F.order d) s) = true :=
      List.all_eq_true.mpr fun s hs => hcan s hs
    simp [ringW, NeZero.ne m, hrL, hc0Len, hca]
  unfold aosRingVerify; dsimp only
  simp only [decoderAOSRingSigWord.decode_enc]
  rw [show (!(encAOSRingSigWord ⟨stTail.2, resps⟩ == encAOSRingSigWord ⟨stTail.2, resps⟩ &&
      !ringW.isEmpty && resps.length == ringW.length && stTail.2.length == w &&
      resps.all (fun s => isCanonicalScalar (F.order d) s))) = false by
        simpa using congrArg Bool.not hok]
  simp only [Bool.false_eq_true, ↓reduceIte, OracleComp.evalWith_bind,
    iterate_aosWalkStep_evalWith, OracleComp.evalWith_pure, PMF.pure_bind,
    pmf_pure_eq_pure_iff, decide_eq_true_eq, List.length_ofFn]
  rw [beq_iff_eq]
  have hresps0Len : resps0.length = m := by simp [resps0, hssLen]
  rw [show (aosWalkPureStep F d w ro ringW msg resps)^[m] (0, stTail.2) =
      (aosWalkPureStep F d w ro ringW msg resps)^[(m - 1 - π.val) + (1 + π.val)] (0, stTail.2) from
      congrArg (fun k => (aosWalkPureStep F d w ro ringW msg resps)^[k] (0, stTail.2)) (by omega)]
  rw [Function.iterate_add_apply, Function.iterate_add_apply,
    iterate_aosWalkPureStep_congr F ro ringW msg resps resps0 π.val 0 stTail.2 fun i _ hi => by
      simp [resps, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show i < resps0.length by omega), show i ≠ π.val by omega]]
  have h2 := aosRingVerify_aosSign_step F ro ring π msg hsk r resps0 resps stTail.2 stHead.2
    hrespsLen (by simp [iterate_aosWalkPureStep_fst]) rfl (by
      simp only [resps, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem
        (show π.val < resps0.length by rw [hresps0Len]; exact π.isLt), zero_add,
        beq_self_eq_true, ↓reduceIte, Option.map_some]
      rfl)
  rw [Function.iterate_one, h2]
  exact congrArg Prod.snd (iterate_aosWalkPureStep_congr F ro ringW msg resps resps0
    (m - 1 - π.val) (π.val + 1) cSucc fun i hi _ => by
      simp [resps, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show i < resps0.length by omega), show i ≠ π.val by omega])

end Bridges

end Cslib.Crypto.Protocols.AOSRingSig
