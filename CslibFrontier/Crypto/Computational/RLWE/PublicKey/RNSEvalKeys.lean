/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.PublicKey.CKKS
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey.RNS

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Full-RNS Evaluation-Key Generation, Conditional `IND-CPA`, and CKKS Decryption-Error Games

Extends `CslibFrontier/Crypto/Computational/RLWE/PublicKey/RNS.lean`,
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/EvalKeys.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/CKKS.lean` to full-RNS evaluation keys and
word-level RNS CKKS decryption-error games (background: [BajardEynardHasanZucca2017],
[BrakerskiGentryVaikuntanathan2014], [CheonKimKimSong2017], [FanVercauteren2012],
[HaleviPolyakovShoup2019], [LyubashevskyPeikertRegev2010]):

1. **Word-level RNS key-switching key conversion** (`rnsEncodeKSKWord`, `rnsDecodeKSKWord`,
   `rnsEncodeKSKWord_eq`, `rnsDecodeKSKWord_eq`, `rnsDecodeKSKWord_rnsEncodeKSKWord`,
   `computableInPolyTime_rnsEncodeKSKWord`, `computableInPolyTime_rnsDecodeKSKWord`): maps
   `encodeKSK` row-by-row between single-modulus `encodeCiphertext` entries and limbwise
   `encRNSCiphertext` entries in uniform polynomial time (unary `d`, binary `qs`).
2. **Full-RNS evaluation-key generation, encryption, and conditional `IND-CPA`**
   (`rnsEncryptWithAuxKey`, `rnsBFVKeyGenWithRelin`, `rnsBGVKeyGenWithEvalKeys`,
   `rnsBFV_indCPAOn_withRelin_of_circularSecure`,
   `rnsBGV_indCPAOn_withEvalKeys_of_circularSecure`): wraps `bfvKeyGenWithRelin` and
   `bgvKeyGenWithEvalKeys` (covering both BGV at `η = t` and CKKS at `η = 1` with rotation or
   conjugation keys) with RNS key/ciphertext encoding, proves exact `(rpk, rsk)` marginals and
   uniform strict PPT certificates, and lifts `Encryption.INDCPAOn F.validMessages` from the
   single-modulus conditional theorems via PPT adversary lifting with no new hardness assumption.
3. **Word-level RNS CKKS phase extraction and evaluation-key decryption-error games**
   (`rnsCKKSPhaseWord`, `rnsCKKSPhaseWord_eq`, `computableInPolyTime_rnsCKKSPhaseWord`,
   `ckksDecodePhaseWord_rnsCKKSPhaseWord`, `rnsPKDecryptErrorGameWithBFVRelin`,
   `rnsBFVDecryptErrorGameWithRelin_eq`, `rnsPKDecryptErrorGameWithBGVEvalKeys`,
   `rnsBGVDecryptErrorGameWithEvalKeys_eq`, `rnsCKKSDecryptErrorGame`,
   `rnsCKKSDecryptErrorGameWithEvalKeys`, `rnsCKKSDecryptErrorGameWithEvalKeys_eq`,
   `rnsCKKSDecryptErrorGame_eq_ckksPK`, `succProbability_rnsCKKSDecryptErrorGame_le`,
   `succProbability_rnsCKKSDecryptErrorGame_eq_one`): extracts modular phase residues via
   `rnsDecodeSkWord`/`rnsDecodeCtWord`/`ckksPhaseWord` in uniform polynomial time, bridges
   `ckksDecodePhaseWord` to `CKKS.rnsDecrypt`, proves distributional equality when public evaluation
   keys are published alongside BFV, BGV, and CKKS ciphertexts, and transports five-tail
   approximate failure bounds and exact `= 1` target-slot mismatch failures without `hs_valid`.

## Scope

* No new hardness assumption is introduced: `rnsBFV_indCPAOn_withRelin_of_circularSecure` and
  `rnsBGV_indCPAOn_withEvalKeys_of_circularSecure` reduce directly to
  `bfv_indCPAOn_withRelin_of_circularSecure` and `bgv_indCPAOn_withEvalKeys_of_circularSecure`
  (keeping `CircularSecure` strictly separate from rank-1 two-sample `DecisionModuleLWEWith`),
  deriving `ComputableInPolyTime F.q` from `hqs`, `hqs_eq`, and `hQ_eq`.
* `rnsCKKSPhaseWord` is uniform polynomial-time computable in `(1^κ, rsk, rct)` and emits exact
  modular phase residues; decoding those residues to complex slots (`ckksDecodePhaseWord`) uses
  the `noncomputable` mathematical `CKKS.decode` over `ℂ` and is not claimed bit-level computable.
* `rnsBFVKeyGenWithRelin_map_pk_sk`, `rnsBFVDecryptErrorGameWithRelin_eq`, and
  `rnsBFV_indCPAOn_withRelin_of_circularSecure` guard `(F.η κ : ZMod (F.q κ)) = 1` on
  `F.d κ ≠ 0 →`; `rnsBGV_indCPAOn_withEvalKeys_of_circularSecure` guards
  `Nat.Coprime (F.η κ) (F.q κ)` on `F.d κ ≠ 0 →`; `succProbability_rnsCKKSDecryptErrorGame_le` drops
  `hs_valid` via `padSampleSFamily` and guards `hη`, `hΔ`, `hm_bd`, `hq`, `hbudget`, and all five
  tail bounds on `2 ≤ F.d κ →`.
* Multi-level key chains, `IND-CPA^D` security, and bootstrapping are outside scope.

The 22 unconditional, PPT, and decryption-error game theorems are registered in
`CslibFrontierResults.Entries.PublicKeyRNSEvalKeys` (`"public-key-rns-eval-keys"`). The two
`CircularSecure`-conditional steps (`rnsBFV_indCPAOn_withRelin_of_circularSecure` and
`rnsBGV_indCPAOn_withEvalKeys_of_circularSecure`) are omitted from the results inventory because
`BFV.CircularSecure` and `BGV.CircularSecure` are marked `novel` in
`manual/programs-crypto-and-probability/assumptions.md`.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.rnsEncodeKSKWord`, `Cslib.Crypto.RLWE.PublicKey.rnsDecodeKSKWord`:
  row-wise RNS word conversion for encoded key-switching keys.
* `Cslib.Crypto.RLWE.PublicKey.rnsEncryptWithAuxKey`,
  `Cslib.Crypto.RLWE.PublicKey.rnsBFVKeyGenWithRelin`,
  `Cslib.Crypto.RLWE.PublicKey.rnsBGVKeyGenWithEvalKeys`: full-RNS extended-key encryption and
  BFV/BGV/CKKS evaluation-key generation.
* `Cslib.Crypto.RLWE.PublicKey.rnsCKKSPhaseWord`: uniform polynomial-time word-level RNS CKKS
  phase extraction.
* `Cslib.Crypto.RLWE.PublicKey.rnsPKDecryptErrorGameWithBFVRelin`,
  `Cslib.Crypto.RLWE.PublicKey.rnsPKDecryptErrorGameWithBGVEvalKeys`,
  `Cslib.Crypto.RLWE.PublicKey.rnsCKKSDecryptErrorGame`,
  `Cslib.Crypto.RLWE.PublicKey.rnsCKKSDecryptErrorGameWithEvalKeys`: full-RNS decryption-error
  games with and without public evaluation keys.

## Main results

* `Cslib.Crypto.RLWE.PublicKey.rnsEncodeKSKWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.rnsDecodeKSKWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.rnsDecodeKSKWord_rnsEncodeKSKWord`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_rnsEncodeKSKWord`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_rnsDecodeKSKWord`: semantic bridges,
  round-trip, and uniform polynomial-time certificates for RNS key-switching key conversion.
* `Cslib.Crypto.RLWE.PublicKey.eval_rnsEncryptWithAuxKey`,
  `Cslib.Crypto.RLWE.PublicKey.isPPTOn_rnsEncryptWithAuxKey`,
  `Cslib.Crypto.RLWE.PublicKey.eval_rnsBFVKeyGenWithRelin`,
  `Cslib.Crypto.RLWE.PublicKey.rnsBFVKeyGenWithRelin_map_pk_sk`,
  `Cslib.Crypto.RLWE.PublicKey.isPPTOn_rnsBFVKeyGenWithRelin`,
  `Cslib.Crypto.RLWE.PublicKey.eval_rnsBGVKeyGenWithEvalKeys`,
  `Cslib.Crypto.RLWE.PublicKey.rnsBGVKeyGenWithEvalKeys_map_pk_sk`,
  `Cslib.Crypto.RLWE.PublicKey.isPPTOn_rnsBGVKeyGenWithEvalKeys`: semantics, `(rpk, rsk)`
  marginals, and uniform strict PPT certificates.
* `Cslib.Crypto.RLWE.PublicKey.rnsBFV_indCPAOn_withRelin_of_circularSecure`,
  `Cslib.Crypto.RLWE.PublicKey.rnsBGV_indCPAOn_withEvalKeys_of_circularSecure`: conditional
  `Encryption.INDCPAOn F.validMessages` security with public RNS evaluation keys.
* `Cslib.Crypto.RLWE.PublicKey.rnsCKKSPhaseWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_rnsCKKSPhaseWord`,
  `Cslib.Crypto.RLWE.PublicKey.ckksDecodePhaseWord_rnsCKKSPhaseWord`: RNS CKKS phase extraction
  bridge and polynomial-time realizability.
* `Cslib.Crypto.RLWE.PublicKey.rnsBFVDecryptErrorGameWithRelin_eq`,
  `Cslib.Crypto.RLWE.PublicKey.rnsBGVDecryptErrorGameWithEvalKeys_eq`,
  `Cslib.Crypto.RLWE.PublicKey.rnsCKKSDecryptErrorGameWithEvalKeys_eq`,
  `Cslib.Crypto.RLWE.PublicKey.rnsCKKSDecryptErrorGame_eq_ckksPK`,
  `Cslib.Crypto.RLWE.PublicKey.succProbability_rnsCKKSDecryptErrorGame_le`,
  `Cslib.Crypto.RLWE.PublicKey.succProbability_rnsCKKSDecryptErrorGame_eq_one`: evaluation-key
  game equalities, five-tail approximate failure bound, and exact `= 1` mismatch failure.

## References

Background references only.

* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], Selected Areas in Cryptography –
  SAC 2016, Lecture Notes in Computer Science, pp. 423–442, Springer, 2017.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Trans. Comput. Theory 6(3), 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], CT-RSA 2019.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Negacyclic Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Word-Level RNS Key-Switching Key Conversion -/

/-- Convert an `encodeKSK` word of degree `d` modulo `qs.prod` row-by-row into a framed list of
`encRNSCiphertext` words over the RNS basis `qs`. -/
@[expose] def rnsEncodeKSKWord (d : ℕ) (qs : List ℕ) (ksk : List Bool) : List Bool :=
  encList encBits (((Decoder.list Decoder.bits).decode ksk).map (rnsEncodeCtWord d qs))

/-- Convert a framed list of `encRNSCiphertext` key-switching key rows over `qs` row-by-row back
to a single-modulus `encodeKSK` word of degree `d` modulo `qs.prod`. -/
@[expose] def rnsDecodeKSKWord (d : ℕ) (qs : List ℕ) (rksk : List Bool) : List Bool :=
  encList encBits (((Decoder.list Decoder.bits).decode rksk).map (rnsDecodeCtWord d qs))

/-- `rnsEncodeKSKWord` maps `encodeKSK ksk` to the list of limbwise `encRNSCiphertext` rows under
`rnsPolyEquiv B d` (for all `k, d, ℓ`, including `0`). -/
theorem rnsEncodeKSKWord_eq {k d ℓ : ℕ} (B : RNSBasis k) (ksk : KeySwitchKey d B.Q ℓ) :
    rnsEncodeKSKWord d (List.ofFn B.q) (encodeKSK ksk) =
      encList encBits (List.ofFn fun j : Fin ℓ =>
        encRNSCiphertext
          (List.ofFn fun i => polyResidues (rnsPolyEquiv B d (ksk.entries j).mask i).coeffs,
            List.ofFn fun i => polyResidues (rnsPolyEquiv B d (ksk.entries j).body i).coeffs)) := by
  unfold rnsEncodeKSKWord encodeKSK
  simp only [Decoder.decode_enc, List.map_ofFn, Function.comp_def, rnsEncodeCtWord_eq]

/-- `rnsDecodeKSKWord` maps limbwise `encRNSCiphertext` key-switching rows back to `encodeKSK` of
their CRT reconstruction modulo `B.Q` (for all `k, d, ℓ`, including `0`). -/
theorem rnsDecodeKSKWord_eq {k d ℓ : ℕ} (B : RNSBasis k)
    (rksk : Fin ℓ → ∀ i : Fin k, Ciphertext d (B.q i)) :
    rnsDecodeKSKWord d (List.ofFn B.q)
      (encList encBits (List.ofFn fun j : Fin ℓ =>
        encRNSCiphertext
          (List.ofFn fun i => polyResidues (rksk j i).mask.coeffs,
            List.ofFn fun i => polyResidues (rksk j i).body.coeffs))) =
      encodeKSK ⟨fun j =>
        ⟨(rnsPolyEquiv B d).symm fun i => (rksk j i).mask,
          (rnsPolyEquiv B d).symm fun i => (rksk j i).body⟩⟩ := by
  unfold rnsDecodeKSKWord encodeKSK
  simp only [Decoder.decode_enc, List.map_ofFn, Function.comp_def, rnsDecodeCtWord_eq]

/-- Exact round-trip: `rnsDecodeKSKWord` inverts `rnsEncodeKSKWord` on every `encodeKSK ksk`. -/
theorem rnsDecodeKSKWord_rnsEncodeKSKWord {k d ℓ : ℕ} (B : RNSBasis k)
    (ksk : KeySwitchKey d B.Q ℓ) :
    rnsDecodeKSKWord d (List.ofFn B.q) (rnsEncodeKSKWord d (List.ofFn B.q) (encodeKSK ksk)) =
      encodeKSK ksk := by
  rw [rnsEncodeKSKWord_eq,
    rnsDecodeKSKWord_eq B (fun j i =>
      ⟨rnsPolyEquiv B d (ksk.entries j).mask i, rnsPolyEquiv B d (ksk.entries j).body i⟩)]
  simp only [RingEquiv.symm_apply_apply]

/-- `rnsEncodeKSKWord` is computable in uniform polynomial time for unary `d` and binary `qs`. -/
theorem computableInPolyTime_rnsEncodeKSKWord {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {qs : α → List ℕ} {ksk : α → List Bool}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hksk : ComputableInPolyTime ksk enc encBits) :
    ComputableInPolyTime (fun x => rnsEncodeKSKWord (d x) (qs x) (ksk x)) enc encBits := by
  have _ := fun {β : Type} {eβ : β ↪ List Bool} => @computableInPolyTime_rnsEncodeCtWord β eβ
  realize_ppt [rnsEncodeKSKWord]

/-- `rnsDecodeKSKWord` is computable in uniform polynomial time for unary `d` and binary `qs`. -/
theorem computableInPolyTime_rnsDecodeKSKWord {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {qs : α → List ℕ} {rksk : α → List Bool}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hrksk : ComputableInPolyTime rksk enc encBits) :
    ComputableInPolyTime (fun x => rnsDecodeKSKWord (d x) (qs x) (rksk x)) enc encBits := by
  have _ := fun {β : Type} {eβ : β ↪ List Bool} => @computableInPolyTime_rnsDecodeCtWord β eβ
  realize_ppt [rnsDecodeKSKWord]

/-! ### 2. Full-RNS Evaluation-Key Generation, Encryption, and Conditional `IND-CPA` -/

/-- Extended-key RNS public-key encryption: unpacks `(revk, rpk)` via
`(Decoder.pair Decoder.bits Decoder.bits).decode` and calls `rnsEncryptWord F qs κ rpk msg`. -/
noncomputable def rnsEncryptWithAuxKey (F : Family) (qs : ℕ → List ℕ) (κ : ℕ)
    (epk msg : List Bool) : ProbComp (List Bool) :=
  rnsEncryptWord F qs κ ((Decoder.pair Decoder.bits Decoder.bits).decode epk).2 msg

/-- Exact `ProbComp.eval` characterization of `rnsEncryptWithAuxKey`. -/
theorem eval_rnsEncryptWithAuxKey (F : Family) (qs : ℕ → List ℕ) (κ : ℕ) (epk msg : List Bool) :
    ProbComp.eval (rnsEncryptWithAuxKey F qs κ epk msg) =
      (ProbComp.eval (F.encrypt κ
        (rnsDecodeCtWord (F.d κ) (qs κ)
          ((Decoder.pair Decoder.bits Decoder.bits).decode epk).2) msg)).map
        (rnsEncodeCtWord (F.d κ) (qs κ)) :=
  eval_rnsEncryptWord F qs κ _ msg

/-- `rnsEncryptWithAuxKey` is uniform strict PPT when `F.encrypt` is uniform strict PPT and `F.d`
(unary) and `qs` (binary) are polynomial-time. -/
theorem isPPTOn_rnsEncryptWithAuxKey {F : Family} {qs : ℕ → List ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hqs : ComputableInPolyTime qs encUnary (encList encNat))
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, epk, msg⟩ => rnsEncryptWithAuxKey F qs κ epk msg) := by
  have hprep : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (p.1, ((Decoder.pair Decoder.bits Decoder.bits).decode p.2.1).2, p.2.2))
      (encKeyedInput encBits) (encKeyedInput encBits) := by
    realize_ppt
  exact ((isPPTOn_rnsEncryptWord hd hq hη hqs hU hE0 hE1).preprocess hprep).congr
    fun ⟨_, _, _⟩ => rfl

/-- Full-RNS BFV key generation returning `(encProd encBits encBits (rrlk, rpk), rsk)` by running
`bfvKeyGenWithRelin` and converting `rlk`, `pk`, and `sk` into RNS words over `qs κ`. -/
noncomputable def rnsBFVKeyGenWithRelin (F : Family) (qs : ℕ → List ℕ) (b ℓ : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let (epk, sk) ← bfvKeyGenWithRelin F b ℓ κ
  let (rlk, pk) := (Decoder.pair Decoder.bits Decoder.bits).decode epk
  return (encProd encBits encBits
    (rnsEncodeKSKWord (F.d κ) (qs κ) rlk, rnsEncodeCtWord (F.d κ) (qs κ) pk),
    rnsEncodeSkWord (F.d κ) (qs κ) sk)

/-- Joint `(repk, rsk)` semantics of `rnsBFVKeyGenWithRelin`, mapping the `(rlk, pk, sk)` output
of `bfvKeyGenWithRelin` through `rnsEncodeKSKWord`, `rnsEncodeCtWord`, and `rnsEncodeSkWord`. -/
theorem eval_rnsBFVKeyGenWithRelin (F : Family) (qs : ℕ → List ℕ) (b ℓ : ℕ → ℕ) (κ : ℕ) :
    let d := F.d κ
    let q := F.q κ
    ProbComp.eval (rnsBFVKeyGenWithRelin F qs b ℓ κ) = do
      let s ← ProbComp.eval (F.sampleS κ)
      let sP := decodePolyResidues d q s
      let rawA ← ProbComp.eval (OracleComp.replicate (ℓ κ * d)
        (ProbComp.sampleModNat (κ + ℓ κ * d + q.size) q))
      let eRlk ← ProbComp.eval (OracleComp.replicate (ℓ κ) (F.sampleEPk κ))
      let rlk := encodeKSK (d := d) (q := q) (ℓ := ℓ κ) ⟨fun j =>
        let aj := decodePolyResidues d q ((rawA.drop (j.val * d)).take d)
        let ej := decodePolyResidues d q (eRlk.getD j.val [])
        ⟨aj, aj * sP + (2 ^ (j.val * b κ) : ZMod q) • (sP * sP) + ej⟩⟩
      let aL ← ProbComp.eval (OracleComp.replicate d
        (ProbComp.sampleModNat (κ + d + q.size) q))
      let e ← ProbComp.eval (F.sampleEPk κ)
      let pk := encodeCiphertext (keyGenDet 1 sP (decodePolyResidues d q aL)
        (decodePolyResidues d q e))
      return (encProd encBits encBits (rnsEncodeKSKWord d (qs κ) rlk, rnsEncodeCtWord d (qs κ) pk),
        rnsEncodeSkWord d (qs κ) (encList encNat s)) := by
  unfold rnsBFVKeyGenWithRelin
  simp only [pmf_norm, eval_bfvKeyGenWithRelin, Decoder.decode_enc]

/-- Extracting `(rpk, rsk)` from `rnsBFVKeyGenWithRelin` yields the exact joint law of
`rnsKeyGenWord F qs κ` under the guard `F.d κ ≠ 0 → (F.η κ : ZMod (F.q κ)) = 1`. -/
theorem rnsBFVKeyGenWithRelin_map_pk_sk (F : Family) (qs : ℕ → List ℕ) (b ℓ : ℕ → ℕ) (κ : ℕ)
    (hη1 : F.d κ ≠ 0 → (F.η κ : ZMod (F.q κ)) = 1) :
    (ProbComp.eval (rnsBFVKeyGenWithRelin F qs b ℓ κ)).map
      (fun p => (((Decoder.pair Decoder.bits Decoder.bits).decode p.1).2, p.2)) =
      ProbComp.eval (rnsKeyGenWord F qs κ) := by
  let F' : Family := { F with η := fun _ => 1 }
  have hkg : ProbComp.eval (F'.keyGen κ) = ProbComp.eval (F.keyGen κ) := by
    simp only [Family.eval_keyGen, F',
      keyGenDet_eq_of_eta_cast (d := F.d κ) (q := F.q κ) (η₁ := 1) (η₂ := F.η κ)
        (fun hd => by simpa only [Nat.cast_one] using (hη1 hd).symm)]
  have hbfv_eq : ProbComp.eval (bfvKeyGenWithRelin F' b ℓ κ) =
      ProbComp.eval (bfvKeyGenWithRelin F b ℓ κ) := by
    simp only [eval_bfvKeyGenWithRelin, F']
  unfold rnsBFVKeyGenWithRelin
  rw [eval_rnsKeyGenWord, ← hkg, ← bfvKeyGenWithRelin_map_pk_sk F' b ℓ κ rfl, hbfv_eq]
  simp only [pmf_norm, PMF.map, PMF.bind_bind, PMF.pure_bind, Decoder.decode_enc]

/-- `rnsBFVKeyGenWithRelin` is uniform strict PPT for unary `F.d, ℓ`, binary `F.q, b, qs`, and
PPT `F.sampleS`, `F.sampleEPk`. -/
theorem isPPTOn_rnsBFVKeyGenWithRelin {F : Family} {qs : ℕ → List ℕ} {b ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hqs : ComputableInPolyTime qs encUnary (encList encNat))
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary (encProd encBits encBits) (rnsBFVKeyGenWithRelin F qs b ℓ) := by
  have hkg := isPPTOn_bfvKeyGenWithRelin hd hq hb hℓ hS hEPk
  have _ := fun {α : Type} {enc : α ↪ List Bool} => @computableInPolyTime_rnsEncodeKSKWord α enc
  have _ := fun {α : Type} {enc : α ↪ List Bool} => @computableInPolyTime_rnsEncodeCtWord α enc
  have _ := fun {α : Type} {enc : α ↪ List Bool} => @computableInPolyTime_rnsEncodeSkWord α enc
  realize_ppt [rnsBFVKeyGenWithRelin]

/-- Full-RNS BGV/CKKS key generation returning
`(encProd (encProd encBits encBits) encBits ((rrlk, rautk), rpk), rsk)` by running
`bgvKeyGenWithEvalKeys` (covering BGV at `η = t` and CKKS at `η = 1` with rotation or conjugation
keys) and converting `rlk`, `autk`, `pk`, and `sk` into RNS words over `qs κ`. -/
noncomputable def rnsBGVKeyGenWithEvalKeys (F : Family) (qs : ℕ → List ℕ) (b ℓ k : ℕ → ℕ)
    (κ : ℕ) : ProbComp (List Bool × List Bool) := do
  let (epk, sk) ← bgvKeyGenWithEvalKeys F b ℓ k κ
  let (evk, pk) := (Decoder.pair Decoder.bits Decoder.bits).decode epk
  let (rlk, autk) := (Decoder.pair Decoder.bits Decoder.bits).decode evk
  return (encProd (encProd encBits encBits) encBits
    ((rnsEncodeKSKWord (F.d κ) (qs κ) rlk, rnsEncodeKSKWord (F.d κ) (qs κ) autk),
      rnsEncodeCtWord (F.d κ) (qs κ) pk),
    rnsEncodeSkWord (F.d κ) (qs κ) sk)

/-- Joint `(repk, rsk)` semantics of `rnsBGVKeyGenWithEvalKeys` under `hk_odd : Odd (k κ)`. -/
theorem eval_rnsBGVKeyGenWithEvalKeys (F : Family) (qs : ℕ → List ℕ) (b ℓ k : ℕ → ℕ) (κ : ℕ)
    (hk_odd : Odd (k κ)) :
    let d := F.d κ
    let q := F.q κ
    let η := F.η κ
    ProbComp.eval (rnsBGVKeyGenWithEvalKeys F qs b ℓ k κ) = do
      let s ← ProbComp.eval (F.sampleS κ)
      let sP := decodePolyResidues d q s
      let rawA1 ← ProbComp.eval (OracleComp.replicate (ℓ κ * d)
        (ProbComp.sampleModNat (κ + ℓ κ * d + q.size) q))
      let eRlk ← ProbComp.eval (OracleComp.replicate (ℓ κ) (F.sampleEPk κ))
      let rlk := encodeKSK (d := d) (q := q) (ℓ := ℓ κ) ⟨fun j =>
        let aj := decodePolyResidues d q ((rawA1.drop (j.val * d)).take d)
        let ej := decodePolyResidues d q (eRlk.getD j.val [])
        ⟨aj, aj * sP + (2 ^ (j.val * b κ) : ZMod q) • (sP * sP) + (η : ZMod q) • ej⟩⟩
      let rawA2 ← ProbComp.eval (OracleComp.replicate (ℓ κ * d)
        (ProbComp.sampleModNat (κ + ℓ κ * d + q.size) q))
      let eAut ← ProbComp.eval (OracleComp.replicate (ℓ κ) (F.sampleEPk κ))
      let autk := encodeKSK (d := d) (q := q) (ℓ := ℓ κ) ⟨fun j =>
        let aj := decodePolyResidues d q ((rawA2.drop (j.val * d)).take d)
        let ej := decodePolyResidues d q (eAut.getD j.val [])
        ⟨aj, aj * sP + (2 ^ (j.val * b κ) : ZMod q) • galoisAutomorph (k κ) hk_odd sP +
          (η : ZMod q) • ej⟩⟩
      let aL ← ProbComp.eval (OracleComp.replicate d
        (ProbComp.sampleModNat (κ + d + q.size) q))
      let e ← ProbComp.eval (F.sampleEPk κ)
      let pk := encodeCiphertext (keyGenDet η sP (decodePolyResidues d q aL)
        (decodePolyResidues d q e))
      return (encProd (encProd encBits encBits) encBits
        ((rnsEncodeKSKWord d (qs κ) rlk, rnsEncodeKSKWord d (qs κ) autk),
          rnsEncodeCtWord d (qs κ) pk),
        rnsEncodeSkWord d (qs κ) (encList encNat s)) := by
  unfold rnsBGVKeyGenWithEvalKeys
  simp only [pmf_norm, eval_bgvKeyGenWithEvalKeys F b ℓ k κ hk_odd]
  refine congrArg _ (funext fun s => congrArg _ (funext fun rawA1 =>
    congrArg _ (funext fun eRlk => congrArg _ (funext fun rawA2 =>
      congrArg _ (funext fun eAut => congrArg _ (funext fun aL =>
        congrArg _ (funext fun e => ?_)))))))
  have hdec1 (u v w : List Bool) :
      (Decoder.pair Decoder.bits Decoder.bits).decode
        (encProd (encProd encBits encBits) encBits ((u, v), w)) =
        (encProd encBits encBits (u, v), w) := by
    change (Decoder.pair Decoder.bits Decoder.bits).decode
      (encProd encBits encBits (encProd encBits encBits (u, v), w)) = _
    exact Decoder.decode_enc (Decoder.pair Decoder.bits Decoder.bits) _
  simp only [hdec1, Decoder.decode_enc]

private theorem decode_nested_encProd_snd (u v w : List Bool) :
    ((Decoder.pair Decoder.bits Decoder.bits).decode
      (encProd (encProd encBits encBits) encBits ((u, v), w))).2 = w := by
  change ((Decoder.pair Decoder.bits Decoder.bits).decode
    (encProd encBits encBits (encProd encBits encBits (u, v), w))).2 = w
  simp only [Decoder.decode_enc]

/-- Extracting `(rpk, rsk)` from `rnsBGVKeyGenWithEvalKeys` yields the exact joint law of
`rnsKeyGenWord F qs κ` unconditionally for all `k` and `η`. -/
theorem rnsBGVKeyGenWithEvalKeys_map_pk_sk (F : Family) (qs : ℕ → List ℕ) (b ℓ k : ℕ → ℕ) (κ : ℕ) :
    (ProbComp.eval (rnsBGVKeyGenWithEvalKeys F qs b ℓ k κ)).map
      (fun p => (((Decoder.pair Decoder.bits Decoder.bits).decode p.1).2, p.2)) =
      ProbComp.eval (rnsKeyGenWord F qs κ) := by
  unfold rnsBGVKeyGenWithEvalKeys
  rw [eval_rnsKeyGenWord, ← bgvKeyGenWithEvalKeys_map_pk_sk F b ℓ k κ]
  simp only [pmf_norm, PMF.map, PMF.bind_bind, PMF.pure_bind, decode_nested_encProd_snd]

/-- `rnsBGVKeyGenWithEvalKeys` is uniform strict PPT for unary `F.d, ℓ, k`, binary `F.q, F.η, b,
qs`, and PPT `F.sampleS`, `F.sampleEPk`. -/
theorem isPPTOn_rnsBGVKeyGenWithEvalKeys {F : Family} {qs : ℕ → List ℕ} {b ℓ k : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hqs : ComputableInPolyTime qs encUnary (encList encNat))
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary (encProd encBits encBits) (rnsBGVKeyGenWithEvalKeys F qs b ℓ k) := by
  have hkg := isPPTOn_bgvKeyGenWithEvalKeys hd hq hη hb hℓ hk hS hEPk
  have _ := fun {α : Type} {enc : α ↪ List Bool} => @computableInPolyTime_rnsEncodeKSKWord α enc
  have _ := fun {α : Type} {enc : α ↪ List Bool} => @computableInPolyTime_rnsEncodeCtWord α enc
  have _ := fun {α : Type} {enc : α ↪ List Bool} => @computableInPolyTime_rnsEncodeSkWord α enc
  realize_ppt [rnsBGVKeyGenWithEvalKeys]

private theorem rnsEvalKey_indCPAOn_of_base {F : Family} {k : ℕ → ℕ} (B : ∀ κ, RNSBasis (k κ))
    (qs : ℕ → List ℕ) (hqs_eq : ∀ κ, qs κ = List.ofFn (B κ).q) (hQ_eq : ∀ κ, F.q κ = (B κ).Q)
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hqs : ComputableInPolyTime qs encUnary (encList encNat))
    (extKG : ℕ → ProbComp (List Bool × List Bool))
    (encAux : ℕ → List Bool → List Bool)
    (hdec : ∀ κ epk, ((Decoder.pair Decoder.bits Decoder.bits).decode (encAux κ epk)).2 =
      rnsEncodeCtWord (F.d κ) (qs κ) ((Decoder.pair Decoder.bits Decoder.bits).decode epk).2)
    (hpk_supp : ∀ κ p, p ∈ (ProbComp.eval (extKG κ)).support →
      ∃ ct : Ciphertext (F.d κ) (F.q κ),
        ((Decoder.pair Decoder.bits Decoder.bits).decode p.1).2 = encodeCiphertext ct)
    (hencAux : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, encAux p.1 p.2))
      (encProd encUnary encBits) (encProd encUnary encBits))
    (hbase : Encryption.INDCPAOn F.validMessages encBits extKG (encryptWithAuxKey F)) :
    Encryption.INDCPAOn F.validMessages encBits
      (fun κ => do
        let (epk, sk) ← extKG κ
        return (encAux κ epk, rnsEncodeSkWord (F.d κ) (qs κ) sk))
      (rnsEncryptWithAuxKey F qs) := by
  intro adv hadv
  have _ := fun {α : Type} {enc : α ↪ List Bool} => @computableInPolyTime_rnsEncodeCtWord α enc
  let liftAdv : Encryption.AdversaryOf (List Bool) :=
    { choose := fun κ epk => adv.choose κ (encAux κ epk)
      guess := fun κ st ct => adv.guess κ st (rnsEncodeCtWord (F.d κ) (qs κ) ct) }
  have hprepG : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (p.1, p.2.1, rnsEncodeCtWord (F.d p.1) (qs p.1) p.2.2))
      (encKeyedInput encBits) (encKeyedInput encBits) := by
    realize_ppt
  have hlift : liftAdv.IsPPT encBits :=
    { choose := hadv.choose.on.preprocess hencAux
      guess := hadv.guess.preprocess hprepG }
  have hgame (bit : Bool) (κ : ℕ) :
      ProbComp.eval (Encryption.gameOn F.validMessages
        (fun κ => do
          let (epk, sk) ← extKG κ
          return (encAux κ epk, rnsEncodeSkWord (F.d κ) (qs κ) sk))
        (rnsEncryptWithAuxKey F qs) adv bit κ) =
      ProbComp.eval (Encryption.gameOn F.validMessages extKG (encryptWithAuxKey F)
        liftAdv bit κ) := by
    rw [Encryption.eval_gameOn_eq_publicKeyGameOn, Encryption.eval_gameOn_eq_publicKeyGameOn]
    unfold Encryption.publicKeyGameOn
    simp only [pmf_norm, PMF.bind_bind, PMF.pure_bind, rnsEncryptWithAuxKey, encryptWithAuxKey,
      eval_rnsEncryptWord, liftAdv, hdec]
    refine PMF.ext fun b => ?_
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun p => ?_
    by_cases hp : (ProbComp.eval (extKG κ)) p = 0
    · simp [hp]
    · obtain ⟨ct, hct⟩ := hpk_supp κ p ((PMF.mem_support_iff _ _).mpr hp)
      congr 1
      refine congrArg (fun m : PMF Bool => m b) (congrArg (PMF.bind _) (funext fun ch => ?_))
      by_cases hv : F.validMessages κ p.1 ch.msg₀ ch.msg₁ = true
      · have hvm : F.validMessages κ (encAux κ p.1) ch.msg₀ ch.msg₁ = true := by
          simpa only [Family.validMessages] using hv
        rw [ite_eq_left hvm, ite_eq_left hv, hct,
          rnsDecodeCtWord_rnsEncodeCtWord_of_eq (B κ) (qs κ) (hqs_eq κ) (hQ_eq κ)]
      · have hvm : F.validMessages κ (encAux κ p.1) ch.msg₀ ch.msg₁ ≠ true := by
          simpa only [Family.validMessages] using hv
        rw [ite_eq_right hvm, ite_eq_right hv]
  simpa only [hgame false, hgame true] using hbase liftAdv hlift

private theorem eval_encryptWithAuxKey_eq_of_eta_cast (F : Family) (η' : ℕ → ℕ) (κ : ℕ)
    (hη : F.d κ ≠ 0 → (η' κ : ZMod (F.q κ)) = (F.η κ : ZMod (F.q κ))) (epk msg : List Bool) :
    ProbComp.eval (encryptWithAuxKey { F with η := η' } κ epk msg) =
      ProbComp.eval (encryptWithAuxKey F κ epk msg) := by
  let F' : Family := { F with η := η' }
  have : NeZero (F.q κ) := F.neZero_q κ
  unfold encryptWithAuxKey
  set pk := ((Decoder.pair Decoder.bits Decoder.bits).decode epk).2
  by_cases hpk : validPKWord (F.d κ) (F.q κ) pk = true
  · obtain ⟨ct, hct⟩ := (validPKWord_eq_true_iff pk).mp hpk
    rw [← hct]
    by_cases hmsg : validMsgWord (F.d κ) (F.q κ) msg = true
    · rw [Family.eval_encrypt F' κ ct msg hmsg, Family.eval_encrypt F κ ct msg hmsg]
      simp only [F', encryptDet_eq_of_eta_cast hη]
    · have hmsgF : validMsgWord (F.d κ) (F.q κ) msg = false := Bool.eq_false_iff.mpr hmsg
      rw [F'.encrypt_of_invalid_msg κ _ msg hmsgF, F.encrypt_of_invalid_msg κ _ msg hmsgF]
  · have hpkF : validPKWord (F.d κ) (F.q κ) pk = false := Bool.eq_false_iff.mpr hpk
    rw [F'.encrypt_of_invalid_pk κ pk msg hpkF, F.encrypt_of_invalid_pk κ pk msg hpkF]

/-- Conditional step deriving full-RNS BFV `IND-CPA` with a public relinearization key: reduces
directly to `bfv_indCPAOn_withRelin_of_circularSecure` (keeping `BFV.CircularSecure` strictly
separate from rank-1 two-sample `DecisionModuleLWEWith`) with no new hardness assumption and guard
`F.d κ ≠ 0 → (F.η κ : ZMod (F.q κ)) = 1`. -/
theorem rnsBFV_indCPAOn_withRelin_of_circularSecure {F : Family} {k : ℕ → ℕ}
    (B : ∀ κ, RNSBasis (k κ)) (qs : ℕ → List ℕ) {b ℓ : ℕ → ℕ}
    (hqs_eq : ∀ κ, qs κ = List.ofFn (B κ).q) (hQ_eq : ∀ κ, F.q κ = (B κ).Q)
    (hη1 : ∀ κ, F.d κ ≠ 0 → (F.η κ : ZMod (F.q κ)) = 1)
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hqs : ComputableInPolyTime qs encUnary (encList encNat))
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcirc : BFV.CircularSecure F.d F.q b ℓ F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOn F.validMessages encBits (rnsBFVKeyGenWithRelin F qs b ℓ)
      (rnsEncryptWithAuxKey F qs) := by
  let F' : Family := { F with η := fun _ => 1 }
  have hq : ComputableInPolyTime F.q encUnary encNat :=
    computableInPolyTime_q_of_rns B qs hqs_eq hQ_eq hqs
  have hbase' := bfv_indCPAOn_withRelin_of_circularSecure (F := F') (fun _ => rfl) hd hq hℓ
    hU hE0 hE1 hcirc henc
  have henc_eq (κ : ℕ) (epk msg : List Bool) :
      ProbComp.eval (encryptWithAuxKey F' κ epk msg) =
        ProbComp.eval (encryptWithAuxKey F κ epk msg) :=
    eval_encryptWithAuxKey_eq_of_eta_cast F (fun _ => 1) κ
      (fun hd0 => by simpa only [Nat.cast_one] using (hη1 κ hd0).symm) epk msg
  have hbfv_eq (κ : ℕ) :
      ProbComp.eval (bfvKeyGenWithRelin F' b ℓ κ) = ProbComp.eval (bfvKeyGenWithRelin F b ℓ κ) := by
    simp only [eval_bfvKeyGenWithRelin, F']
  have hbase : Encryption.INDCPAOn F.validMessages encBits (bfvKeyGenWithRelin F b ℓ)
      (encryptWithAuxKey F) := fun adv hadv => by
    have hgm (bit : Bool) (κ : ℕ) :
        ProbComp.eval (Encryption.gameOn F'.validMessages (bfvKeyGenWithRelin F' b ℓ)
          (encryptWithAuxKey F') adv bit κ) =
        ProbComp.eval (Encryption.gameOn F.validMessages (bfvKeyGenWithRelin F b ℓ)
          (encryptWithAuxKey F) adv bit κ) := by
      rw [Encryption.eval_gameOn_eq_publicKeyGameOn, Encryption.eval_gameOn_eq_publicKeyGameOn]
      unfold Encryption.publicKeyGameOn
      have hvm : F'.validMessages = F.validMessages := rfl
      simp only [hvm, hbfv_eq, henc_eq]
    simpa only [hgm false, hgm true] using hbase' adv hadv
  have _ := fun {α : Type} {enc : α ↪ List Bool} => @computableInPolyTime_rnsEncodeKSKWord α enc
  have _ := fun {α : Type} {enc : α ↪ List Bool} => @computableInPolyTime_rnsEncodeCtWord α enc
  refine rnsEvalKey_indCPAOn_of_base B qs hqs_eq hQ_eq hd hqs (bfvKeyGenWithRelin F b ℓ)
    (fun κ epk =>
      let (rlk, pk) := (Decoder.pair Decoder.bits Decoder.bits).decode epk
      encProd encBits encBits (rnsEncodeKSKWord (F.d κ) (qs κ) rlk,
        rnsEncodeCtWord (F.d κ) (qs κ) pk))
    (fun _ _ => by
      dsimp only
      exact congrArg Prod.snd (Decoder.decode_enc (Decoder.pair Decoder.bits Decoder.bits) _))
    (fun κ p hp => ?_) (by realize_ppt) hbase
  rw [eval_bfvKeyGenWithRelin] at hp
  supp_cases hp
  exact ⟨_, congrArg Prod.snd (Decoder.decode_enc (Decoder.pair Decoder.bits Decoder.bits) (_, _))⟩

/-- Conditional step deriving full-RNS BGV/CKKS `IND-CPA` with public relinearization and
substitution keys: reduces directly to `bgv_indCPAOn_withEvalKeys_of_circularSecure` (keeping
`BGV.CircularSecure` strictly separate from rank-1 two-sample `DecisionModuleLWEWith`) with no new
hardness assumption and coprimality guarded on `F.d κ ≠ 0`. -/
theorem rnsBGV_indCPAOn_withEvalKeys_of_circularSecure {F : Family} {kR : ℕ → ℕ}
    (B : ∀ κ, RNSBasis (kR κ)) (qs : ℕ → List ℕ) {b ℓ k : ℕ → ℕ}
    (hqs_eq : ∀ κ, qs κ = List.ofFn (B κ).q) (hQ_eq : ∀ κ, F.q κ = (B κ).Q)
    (hk_odd : ∀ κ, Odd (k κ))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hqs : ComputableInPolyTime qs encUnary (encList encNat))
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, F.d κ ≠ 0 → Nat.Coprime (F.η κ) (F.q κ))
    (hcirc : BGV.CircularSecure F.d F.q F.η b ℓ k hk_odd F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOn F.validMessages encBits (rnsBGVKeyGenWithEvalKeys F qs b ℓ k)
      (rnsEncryptWithAuxKey F qs) := by
  let F' : Family := { F with η := fun κ => if F.d κ = 0 then 1 else F.η κ }
  have hq : ComputableInPolyTime F.q encUnary encNat :=
    computableInPolyTime_q_of_rns B qs hqs_eq hQ_eq hqs
  have hη' : ComputableInPolyTime F'.η encUnary encNat := by realize_ppt [F']
  have hcop' : ∀ κ, Nat.Coprime (F'.η κ) (F'.q κ) := fun κ => by
    by_cases h0 : F.d κ = 0
    · simp [F', h0]
    · simpa [F', h0] using hcop κ h0
  have hsmul (κ : ℕ) (p : Negacyclic (ZMod (F.q κ)) (F.d κ)) :
      (F'.η κ : ZMod (F.q κ)) • p = (F.η κ : ZMod (F.q κ)) • p := by
    by_cases h0 : F.d κ = 0
    · exact Negacyclic.ext (funext fun i => (h0 ▸ i).elim0)
    · simp [F', h0]
  have hcirc' : BGV.CircularSecure F.d F.q F'.η b ℓ k hk_odd F.secretLaw F.pkErrorLaw := by
    have hreal : BGV.circularRealEnsemble F.d F.q F'.η b ℓ k hk_odd F.secretLaw F.pkErrorLaw =
        BGV.circularRealEnsemble F.d F.q F.η b ℓ k hk_odd F.secretLaw F.pkErrorLaw := by
      funext κ
      simp only [BGV.circularRealEnsemble, funext (hsmul κ)]
    exact show ComputationallyIndistinguishable _ _ from hreal ▸ hcirc
  have hbase' := bgv_indCPAOn_withEvalKeys_of_circularSecure (F := F') hk_odd hd hq hη' hℓ
    hU hE0 hE1 hcop' hcirc' henc
  have henc_eq (κ : ℕ) (epk msg : List Bool) :
      ProbComp.eval (encryptWithAuxKey F' κ epk msg) =
        ProbComp.eval (encryptWithAuxKey F κ epk msg) :=
    eval_encryptWithAuxKey_eq_of_eta_cast F F'.η κ (fun hd0 => by simp [F', hd0]) epk msg
  have hbgv_eq (κ : ℕ) :
      ProbComp.eval (bgvKeyGenWithEvalKeys F' b ℓ k κ) =
        ProbComp.eval (bgvKeyGenWithEvalKeys F b ℓ k κ) := by
    have hkg : ∀ s a e : Negacyclic (ZMod (F.q κ)) (F.d κ),
        keyGenDet (F'.η κ) s a e = keyGenDet (F.η κ) s a e :=
      keyGenDet_eq_of_eta_cast (fun hd0 => by simp [F', hd0])
    simp only [eval_bgvKeyGenWithEvalKeys _ b ℓ k κ (hk_odd κ), hkg, hsmul κ, F']
  have hbase : Encryption.INDCPAOn F.validMessages encBits (bgvKeyGenWithEvalKeys F b ℓ k)
      (encryptWithAuxKey F) := fun adv hadv => by
    have hgm (bit : Bool) (κ : ℕ) :
        ProbComp.eval (Encryption.gameOn F'.validMessages (bgvKeyGenWithEvalKeys F' b ℓ k)
          (encryptWithAuxKey F') adv bit κ) =
        ProbComp.eval (Encryption.gameOn F.validMessages (bgvKeyGenWithEvalKeys F b ℓ k)
          (encryptWithAuxKey F) adv bit κ) := by
      rw [Encryption.eval_gameOn_eq_publicKeyGameOn, Encryption.eval_gameOn_eq_publicKeyGameOn]
      unfold Encryption.publicKeyGameOn
      have hvm : F'.validMessages = F.validMessages := rfl
      simp only [hvm, hbgv_eq, henc_eq]
    simpa only [hgm false, hgm true] using hbase' adv hadv
  have _ := fun {α : Type} {enc : α ↪ List Bool} => @computableInPolyTime_rnsEncodeKSKWord α enc
  have _ := fun {α : Type} {enc : α ↪ List Bool} => @computableInPolyTime_rnsEncodeCtWord α enc
  refine rnsEvalKey_indCPAOn_of_base B qs hqs_eq hQ_eq hd hqs (bgvKeyGenWithEvalKeys F b ℓ k)
    (fun κ epk =>
      let (evk, pk) := (Decoder.pair Decoder.bits Decoder.bits).decode epk
      let (rlk, autk) := (Decoder.pair Decoder.bits Decoder.bits).decode evk
      encProd (encProd encBits encBits) encBits
        ((rnsEncodeKSKWord (F.d κ) (qs κ) rlk, rnsEncodeKSKWord (F.d κ) (qs κ) autk),
          rnsEncodeCtWord (F.d κ) (qs κ) pk))
    (fun _ _ => decode_nested_encProd_snd _ _ _) (fun κ p hp => ?_) (by realize_ppt) hbase
  rw [eval_bgvKeyGenWithEvalKeys F b ℓ k κ (hk_odd κ)] at hp
  supp_cases hp
  exact ⟨_, decode_nested_encProd_snd _ _ _⟩

/-! ### 3. Full-RNS CKKS Phase Extraction and Decryption-Error Games -/

/-- Word-level RNS CKKS phase extraction: reconstructs the secret key and ciphertext modulo
`qs.prod` via `rnsDecodeSkWord`/`rnsDecodeCtWord` and delegates to `ckksPhaseWord`. -/
def rnsCKKSPhaseWord (d : ℕ) (qs : List ℕ) (rsk rct : List Bool) : Option (List Bool) :=
  ckksPhaseWord d qs.prod (rnsDecodeSkWord d qs rsk) (rnsDecodeCtWord d qs rct)

/-- `rnsCKKSPhaseWord` agrees with `some` of the encoded `coeffResidues` of the CRT-reconstructed
phase `(rnsPolyEquiv B d).symm fun i => (rct i).phase (s i)`. -/
theorem rnsCKKSPhaseWord_eq {k d : ℕ} (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (rct : ∀ i : Fin k, Ciphertext d (B.q i)) :
    rnsCKKSPhaseWord d (List.ofFn B.q)
      (encPolyVecResidues (List.ofFn fun i => polyResidues (s i).coeffs))
      (encRNSCiphertext
        (List.ofFn fun i => polyResidues (rct i).mask.coeffs,
          List.ofFn fun i => polyResidues (rct i).body.coeffs)) =
      some (encList encNat (coeffResidues
        ((rnsPolyEquiv B d).symm fun i => (rct i).phase (s i)))) := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  unfold rnsCKKSPhaseWord
  rw [list_prod_ofFn_eq_Q, rnsDecodeSkWord_eq, rnsDecodeCtWord_eq,
    ckksPhaseWord_eq _ (validMsgWord_coeffResidues _), decodePolyResidues_coeffResidues]
  congr 3
  simp only [Ciphertext.phase, ← map_mul, ← map_sub]
  rfl

/-- `rnsCKKSPhaseWord` is computable in uniform polynomial time in `(1^κ, rsk, rct)` for unary `d`
and binary `qs`, returning `encOption encBits`. -/
theorem computableInPolyTime_rnsCKKSPhaseWord {d : ℕ → ℕ} {qs : ℕ → List ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hqs : ComputableInPolyTime qs encUnary (encList encNat)) :
    ComputableInPolyTime (fun ⟨κ, rsk, rct⟩ => rnsCKKSPhaseWord (d κ) (qs κ) rsk rct)
      (encKeyedInput encBits) (encOption encBits) := by
  have _ := computableInPolyTime_ckksPhaseWord hd (ComputableInPolyTime.binary_prod.comp hqs)
  have _ := fun {α : Type} {enc : α ↪ List Bool} => @computableInPolyTime_rnsDecodeSkWord α enc
  have _ := fun {α : Type} {enc : α ↪ List Bool} => @computableInPolyTime_rnsDecodeCtWord α enc
  realize_ppt [rnsCKKSPhaseWord]

/-- Semantic bridge tying `ckksDecodePhaseWord` composed with `rnsCKKSPhaseWord` directly to
`some (CKKS.rnsDecrypt hd B Δ s rct)`. -/
theorem ckksDecodePhaseWord_rnsCKKSPhaseWord {k d : ℕ} (hd : d ≠ 0) (B : RNSBasis k) (Δ : ℝ)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (rct : ∀ i : Fin k, Ciphertext d (B.q i)) :
    ckksDecodePhaseWord hd (List.ofFn B.q).prod Δ
      (rnsCKKSPhaseWord d (List.ofFn B.q)
        (encPolyVecResidues (List.ofFn fun i => polyResidues (s i).coeffs))
        (encRNSCiphertext
          (List.ofFn fun i => polyResidues (rct i).mask.coeffs,
            List.ofFn fun i => polyResidues (rct i).body.coeffs))) =
      some (CKKS.rnsDecrypt hd B Δ s rct) := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  rw [rnsCKKSPhaseWord_eq B s rct, list_prod_ofFn_eq_Q, ckksDecodePhaseWord, Option.bind_some,
    validMsgWord_coeffResidues, ite_eq_left rfl, Decoder.decode_enc,
    decodePolyResidues_coeffResidues, CKKS.rnsDecrypt_eq]

/-- Fresh-encryption decryption-failure game for full-RNS BFV with a public relinearization key
from `rnsBFVKeyGenWithRelin`. -/
@[expose] noncomputable def rnsPKDecryptErrorGameWithBFVRelin (F : Family) (qs : ℕ → List ℕ)
    (b ℓ : ℕ → ℕ) (rdec : List Bool → List Bool → Option (List Bool))
    (msg expected : List Bool) (κ : ℕ) : Game :=
  ProbComp.eval do
    let (repk, rsk) ← rnsBFVKeyGenWithRelin F qs b ℓ κ
    let rct ← rnsEncryptWithAuxKey F qs κ repk msg
    return decide (rdec rsk rct ≠ some expected)

/-- Distributional equality between `rnsPKDecryptErrorGameWithBFVRelin` and `rnsPKDecryptErrorGame`
under the guard `F.d κ ≠ 0 → (F.η κ : ZMod (F.q κ)) = 1`. -/
theorem rnsBFVDecryptErrorGameWithRelin_eq (F : Family) (qs : ℕ → List ℕ) (b ℓ : ℕ → ℕ)
    (rdec : List Bool → List Bool → Option (List Bool)) (msg expected : List Bool) (κ : ℕ)
    (hη1 : F.d κ ≠ 0 → (F.η κ : ZMod (F.q κ)) = 1) :
    rnsPKDecryptErrorGameWithBFVRelin F qs b ℓ rdec msg expected κ =
      rnsPKDecryptErrorGame F qs rdec msg expected κ := by
  unfold rnsPKDecryptErrorGameWithBFVRelin rnsPKDecryptErrorGame
  simp only [pmf_norm, rnsEncryptWithAuxKey]
  rw [← rnsBFVKeyGenWithRelin_map_pk_sk F qs b ℓ κ hη1, PMF.bind_map]
  rfl

/-- Fresh-encryption decryption-failure game for full-RNS BGV with public `(rlk, autk)` evaluation
keys from `rnsBGVKeyGenWithEvalKeys`. -/
@[expose] noncomputable def rnsPKDecryptErrorGameWithBGVEvalKeys (F : Family) (qs : ℕ → List ℕ)
    (b ℓ k : ℕ → ℕ) (rdec : List Bool → List Bool → Option (List Bool))
    (msg expected : List Bool) (κ : ℕ) : Game :=
  ProbComp.eval do
    let (repk, rsk) ← rnsBGVKeyGenWithEvalKeys F qs b ℓ k κ
    let rct ← rnsEncryptWithAuxKey F qs κ repk msg
    return decide (rdec rsk rct ≠ some expected)

/-- Distributional equality between `rnsPKDecryptErrorGameWithBGVEvalKeys` and
`rnsPKDecryptErrorGame`, unconditionally for all `k` and `η`. -/
theorem rnsBGVDecryptErrorGameWithEvalKeys_eq (F : Family) (qs : ℕ → List ℕ) (b ℓ k : ℕ → ℕ)
    (rdec : List Bool → List Bool → Option (List Bool)) (msg expected : List Bool) (κ : ℕ) :
    rnsPKDecryptErrorGameWithBGVEvalKeys F qs b ℓ k rdec msg expected κ =
      rnsPKDecryptErrorGame F qs rdec msg expected κ := by
  unfold rnsPKDecryptErrorGameWithBGVEvalKeys rnsPKDecryptErrorGame
  simp only [pmf_norm, rnsEncryptWithAuxKey]
  rw [← rnsBGVKeyGenWithEvalKeys_map_pk_sk F qs b ℓ k κ, PMF.bind_map]
  rfl

open Classical in
/-- Fresh-encryption approximate decryption-failure game for full-RNS public-key CKKS: returns
`true` when `ckksDecodePhaseWord` rejects (`none`) or some slot `j : Fin (F.d κ / 2)` exceeds
error `ε_target` relative to `z j`. -/
@[expose] noncomputable def rnsCKKSDecryptErrorGame (F : Family) (qs : ℕ → List ℕ) (κ : ℕ)
    (hd : F.d κ ≠ 0) (msg : List Bool) (Δ : ℝ) (z : Fin (F.d κ / 2) → ℂ) (ε_target : ℝ) : Game :=
  ProbComp.eval do
    let (rpk, rsk) ← rnsKeyGenWord F qs κ
    let rct ← rnsEncryptWord F qs κ rpk msg
    return match ckksDecodePhaseWord hd (qs κ).prod Δ
        (rnsCKKSPhaseWord (F.d κ) (qs κ) rsk rct) with
      | none => true
      | some dec => decide (∃ j : Fin (F.d κ / 2), ε_target < ‖dec j - z j‖)

open Classical in
/-- Fresh-encryption approximate decryption-failure game for full-RNS public-key CKKS with public
`(rlk, autk)` evaluation keys from `rnsBGVKeyGenWithEvalKeys`. -/
@[expose] noncomputable def rnsCKKSDecryptErrorGameWithEvalKeys (F : Family) (qs : ℕ → List ℕ)
    (b ℓ k : ℕ → ℕ) (κ : ℕ) (hd : F.d κ ≠ 0) (msg : List Bool) (Δ : ℝ)
    (z : Fin (F.d κ / 2) → ℂ) (ε_target : ℝ) : Game :=
  ProbComp.eval do
    let (repk, rsk) ← rnsBGVKeyGenWithEvalKeys F qs b ℓ k κ
    let rct ← rnsEncryptWithAuxKey F qs κ repk msg
    return match ckksDecodePhaseWord hd (qs κ).prod Δ
        (rnsCKKSPhaseWord (F.d κ) (qs κ) rsk rct) with
      | none => true
      | some dec => decide (∃ j : Fin (F.d κ / 2), ε_target < ‖dec j - z j‖)

/-- Distributional equality between `rnsCKKSDecryptErrorGameWithEvalKeys` and
`rnsCKKSDecryptErrorGame`, unconditionally for arbitrary `k`. -/
theorem rnsCKKSDecryptErrorGameWithEvalKeys_eq (F : Family) (qs : ℕ → List ℕ) (b ℓ k : ℕ → ℕ)
    (κ : ℕ) (hd : F.d κ ≠ 0) (msg : List Bool) (Δ : ℝ) (z : Fin (F.d κ / 2) → ℂ)
    (ε_target : ℝ) :
    rnsCKKSDecryptErrorGameWithEvalKeys F qs b ℓ k κ hd msg Δ z ε_target =
      rnsCKKSDecryptErrorGame F qs κ hd msg Δ z ε_target := by
  unfold rnsCKKSDecryptErrorGameWithEvalKeys rnsCKKSDecryptErrorGame
  simp only [pmf_norm, rnsEncryptWithAuxKey]
  rw [← rnsBGVKeyGenWithEvalKeys_map_pk_sk F qs b ℓ k κ, PMF.bind_map]
  rfl

/-- Distributional equality between `rnsCKKSDecryptErrorGame` and `ckksPKDecryptErrorGame` on
canonical secret-key samplers (`hs_valid`) and valid plaintext words when `qs κ = List.ofFn B.q`
and `F.q κ = B.Q`. -/
theorem rnsCKKSDecryptErrorGame_eq_ckksPK (F : Family) {k : ℕ} (B : RNSBasis k) (qs : ℕ → List ℕ)
    (κ : ℕ) (hd : F.d κ ≠ 0) (hqs_eq : qs κ = List.ofFn B.q) (hQ_eq : F.q κ = B.Q)
    (hs_valid : ∀ s ∈ (ProbComp.eval (F.sampleS κ)).support,
      validMsgWord (F.d κ) (F.q κ) (encList encNat s) = true)
    (msg : List Bool) (hmsg : validMsgWord (F.d κ) (F.q κ) msg = true)
    (Δ : ℝ) (z : Fin (F.d κ / 2) → ℂ) (ε_target : ℝ) :
    rnsCKKSDecryptErrorGame F qs κ hd msg Δ z ε_target =
      ckksPKDecryptErrorGame F κ hd msg Δ z ε_target := by
  have : NeZero (F.q κ) := ⟨hQ_eq ▸ B.Q_ne_zero⟩
  have hqprod : (qs κ).prod = F.q κ := by rw [hqs_eq, list_prod_ofFn_eq_Q, hQ_eq]
  have hph_eq (s : List ℕ) (hs : validMsgWord (F.d κ) (F.q κ) (encList encNat s) = true)
      (ct : Ciphertext (F.d κ) (F.q κ)) :
      rnsCKKSPhaseWord (F.d κ) (qs κ) (rnsEncodeSkWord (F.d κ) (qs κ) (encList encNat s))
        (rnsEncodeCtWord (F.d κ) (qs κ) (encodeCiphertext ct)) =
        ckksPhaseWord (F.d κ) (F.q κ) (encList encNat s) (encodeCiphertext ct) := by
    have hsk_rt : rnsDecodeSkWord (F.d κ) (qs κ)
        (rnsEncodeSkWord (F.d κ) (qs κ) (encList encNat s)) = encList encNat s := by
      simp only [validMsgWord, Decoder.decode_enc, Bool.and_eq_true, beq_iff_eq,
        List.all_eq_true, decide_eq_true_eq] at hs
      have h : s = coeffResidues (decodePolyResidues (F.d κ) (F.q κ) s) := by
        refine List.ext_getElem (by simp [coeffResidues, hs.1.2]) fun i hi _ => ?_
        have hlt : s[i] < F.q κ := hs.2 s[i] (List.getElem_mem hi)
        simp only [coeffResidues_eq_polyResidues, polyResidues, List.getElem_ofFn,
          decodePolyResidues, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, Option.getD_some, ZMod.val_natCast,
          Nat.mod_eq_of_lt hlt]
      rw [h, hQ_eq, hqs_eq, rnsDecodeSkWord_rnsEncodeSkWord B]
    unfold rnsCKKSPhaseWord
    rw [hqprod, hsk_rt, rnsDecodeCtWord_rnsEncodeCtWord_of_eq B (qs κ) hqs_eq hQ_eq]
  have h := rnsPKObsGame_eq_of_obs F B qs κ hqs_eq hQ_eq
    (fun rsk rct =>
      match ckksDecodePhaseWord hd (qs κ).prod Δ (rnsCKKSPhaseWord (F.d κ) (qs κ) rsk rct) with
      | none => true
      | some dec => decide (∃ j : Fin (F.d κ / 2), ε_target < ‖dec j - z j‖))
    (fun sk ct =>
      match ckksDecodePhaseWord hd (F.q κ) Δ (ckksPhaseWord (F.d κ) (F.q κ) sk ct) with
      | none => true
      | some dec => decide (∃ j : Fin (F.d κ / 2), ε_target < ‖dec j - z j‖))
    msg hmsg fun s hs ct => by
      rw [hqprod, hph_eq s (hs_valid s hs) ct]
  rw [rnsCKKSDecryptErrorGame, ckksPKDecryptErrorGame]
  convert h using 4

private theorem rnsCKKSDecryptErrorGame_padSampleS (F : Family) {k : ℕ} (B : RNSBasis k)
    (qs : ℕ → List ℕ) (κ : ℕ) (hd : F.d κ ≠ 0) (hqs_eq : qs κ = List.ofFn B.q)
    (hQ_eq : F.q κ = B.Q) (msg : List Bool) (hmsg : validMsgWord (F.d κ) (F.q κ) msg = true)
    (Δ : ℝ) (z : Fin (F.d κ / 2) → ℂ) (ε_target : ℝ) :
    rnsCKKSDecryptErrorGame F qs κ hd msg Δ z ε_target =
      rnsCKKSDecryptErrorGame (padSampleSFamily F) qs κ hd msg Δ z ε_target := by
  classical
  have h := rnsPKObsGame_padSampleS F B qs
    (fun rsk rct =>
      match ckksDecodePhaseWord hd (qs κ).prod Δ (rnsCKKSPhaseWord (F.d κ) (qs κ) rsk rct) with
      | none => true
      | some dec => decide (∃ j : Fin (F.d κ / 2), ε_target < ‖dec j - z j‖))
    msg κ hqs_eq hQ_eq hmsg
  rw [rnsCKKSDecryptErrorGame, rnsCKKSDecryptErrorGame]
  convert h using 4
  rename_i p
  rcases p with ⟨rpk, rsk⟩
  refine congrArg _ (funext fun rct => congrArg _ ?_)
  cases ckksDecodePhaseWord hd (qs κ).prod Δ (rnsCKKSPhaseWord (F.d κ) (qs κ) rsk rct)
  · rfl
  · exact decide_eq_decide.mpr Iff.rfl

private theorem ckksPKDecryptErrorGame_eq_of_eta_one (F : Family) (κ : ℕ) (hd : F.d κ ≠ 0)
    (hη : (F.η κ : ZMod (F.q κ)) = 1) (msg : List Bool)
    (hmsg : validMsgWord (F.d κ) (F.q κ) msg = true)
    (Δ : ℝ) (z : Fin (F.d κ / 2) → ℂ) (ε_target : ℝ) :
    ckksPKDecryptErrorGame F κ hd msg Δ z ε_target =
      ckksPKDecryptErrorGame { F with η := fun _ => 1 } κ hd msg Δ z ε_target := by
  simp only [ckksPKDecryptErrorGame, pmf_norm, Family.eval_keyGen,
    Family.eval_encrypt F κ _ msg hmsg,
    Family.eval_encrypt { F with η := fun _ => 1 } κ _ msg hmsg]
  refine congrArg _ (funext fun a => congrArg _ (funext fun s => congrArg _ (funext fun e =>
    congrArg _ (funext fun u => congrArg _ (funext fun e₀ => congrArg _ (funext fun e₁ => ?_))))))
  rw [keyGenDet_eq_of_eta_cast (d := F.d κ) (q := F.q κ) (η₁ := F.η κ) (η₂ := 1)
      (fun _ => by simpa only [Nat.cast_one] using hη),
    encryptDet_eq_of_eta_cast (d := F.d κ) (q := F.q κ) (η₁ := F.η κ) (η₂ := 1)
      (fun _ => by simpa only [Nat.cast_one] using hη)]
  refine congrArg PMF.pure ?_
  cases ckksDecodePhaseWord _ _ _ _
  · rfl
  · exact decide_eq_decide.mpr Iff.rfl

/-- **Five-tail approximate decryption-failure bound for full-RNS public-key CKKS** (no `hs_valid`
required): removes canonical secret-key restrictions via `padSampleSFamily`, requires
`(F.η κ : ZMod (F.q κ)) = 1`, and guards `hη`, `hΔ`, `hm_bd`, `hq`, `hbudget`, and all five tail
bounds on `2 ≤ F.d κ →` (at `F.d κ = 1`, `Fin (F.d κ / 2)` is empty so failure probability is `0`).
-/
theorem succProbability_rnsCKKSDecryptErrorGame_le (F : Family) {k : ℕ} (B : RNSBasis k)
    (qs : ℕ → List ℕ) (κ : ℕ) (hd : F.d κ ≠ 0) (hqs_eq : qs κ = List.ofFn B.q) (hQ_eq : F.q κ = B.Q)
    (m_poly : Negacyclic ℤ (F.d κ)) {Δ E_m ε_target : ℝ}
    (z : Fin (F.d κ / 2) → ℂ) (B_m B_s B_epk B_u B_e' : ℕ)
    (hη : 2 ≤ F.d κ → (F.η κ : ZMod (F.q κ)) = 1)
    (hΔ : 2 ≤ F.d κ → 0 < Δ)
    (hm_bd : 2 ≤ F.d κ → ∀ i : Fin (F.d κ), |m_poly.coeffs i| ≤ (B_m : ℤ))
    (hm_err : ∀ j : Fin (F.d κ / 2), ‖CKKS.embedInt hd m_poly j - (Δ : ℂ) * z j‖ ≤ E_m)
    (hq : 2 ≤ F.d κ → 2 * (B_m + pkNoiseBound (F.d κ) B_s B_epk B_u B_e') < F.q κ)
    (hbudget : 2 ≤ F.d κ →
      (E_m + (F.d κ : ℝ) * (pkNoiseBound (F.d κ) B_s B_epk B_u B_e' : ℝ)) / Δ ≤ ε_target)
    (δ_s δ_epk δ_u δ_e0 δ_e1 : ℝ≥0)
    (hδs : 2 ≤ F.d κ → Game.succProbability
      ((ProbComp.eval (F.sampleS κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_s)) ≤ δ_s)
    (hδepk : 2 ≤ F.d κ → Game.succProbability
      ((ProbComp.eval (F.sampleEPk κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_epk)) ≤ δ_epk)
    (hδu : 2 ≤ F.d κ → Game.succProbability
      ((ProbComp.eval (F.sampleU κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_u)) ≤ δ_u)
    (hδe0 : 2 ≤ F.d κ → Game.succProbability
      ((ProbComp.eval (F.sampleE0 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e0)
    (hδe1 : 2 ≤ F.d κ → Game.succProbability
      ((ProbComp.eval (F.sampleE1 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e1) :
    Game.succProbability (rnsCKKSDecryptErrorGame F qs κ hd
      (encList encNat (coeffResidues (castPoly (q := F.q κ) m_poly))) Δ z ε_target) ≤
      δ_s + δ_epk + δ_u + δ_e0 + δ_e1 := by
  have : NeZero (F.q κ) := ⟨hQ_eq ▸ B.Q_ne_zero⟩
  have hsv := padSampleS_valid F B κ hQ_eq
  rw [rnsCKKSDecryptErrorGame_padSampleS F B qs κ hd hqs_eq hQ_eq _ (validMsgWord_coeffResidues _),
    rnsCKKSDecryptErrorGame_eq_ckksPK (padSampleSFamily F) B qs κ hd hqs_eq hQ_eq hsv _
      (validMsgWord_coeffResidues _)]
  by_cases hd2 : 2 ≤ F.d κ
  · rw [ckksPKDecryptErrorGame_eq_of_eta_one (padSampleSFamily F) κ hd (hη hd2) _
      (validMsgWord_coeffResidues _)]
    exact succProbability_ckksPKDecryptErrorGame_le { padSampleSFamily F with η := fun _ => 1 } κ hd
      m_poly (hΔ hd2) z B_m B_s B_epk B_u B_e' rfl hsv (hm_bd hd2) hm_err (hq hd2) (hbudget hd2)
      δ_s δ_epk δ_u δ_e0 δ_e1
      (by simpa only [exceedsBoundRes_padSampleS_eq F B κ B_s hQ_eq] using hδs hd2)
      (hδepk hd2) (hδu hd2) (hδe0 hd2) (hδe1 hd2)
  · have hgame : ckksPKDecryptErrorGame (padSampleSFamily F) κ hd
        (encList encNat (coeffResidues (castPoly (q := F.q κ) m_poly))) Δ z ε_target =
        PMF.pure false := by
      classical
      have hempty : ∀ j : Fin (F.d κ / 2), False := fun j => by
        have := j.isLt
        omega
      have hfalse (dec : Fin (F.d κ / 2) → ℂ) :
          decide (∃ j : Fin (F.d κ / 2), ε_target < ‖dec j - z j‖) = false :=
        decide_eq_false fun ⟨j, _⟩ => hempty j
      have hpad (s : List ℕ) :
          validMsgWord (F.d κ) (F.q κ)
            (encList encNat (padResidues (F.d κ) (F.q κ) s)) = true := by
        rw [padResidues_eq_polyResidues]
        exact validMsgWord_polyResidues _
      rw [ckksPKDecryptErrorGame]
      simp only [pmf_norm, Family.eval_keyGen,
        Family.eval_encrypt _ _ _ _ (validMsgWord_coeffResidues _)]
      refine (congrArg (PMF.bind _) (funext fun aL => PMF.ext fun b => ?_)).trans
        (PMF.bind_const _ _)
      rw [PMF.bind_apply, PMF.pure_apply]
      trans (∑' s, (ProbComp.eval (F.sampleS κ)) s * PMF.pure false b)
      · refine tsum_congr fun s => congrArg ((ProbComp.eval (F.sampleS κ)) s * ·) ?_
        simp only [ckksDecodePhaseWord_ckksPhaseWord hd Δ _ (hpad s), hfalse]
        simp only [PMF.bind_const]
      · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.pure_apply]
    rw [Game.succProbability, hgame]
    simp

/-- Exact `= 1` failure bound for `rnsCKKSDecryptErrorGame` (no `hs_valid` required): under
`(F.η κ : ZMod (F.q κ)) = 1`, bounded samplers (`≤ 0` tails), and a target-slot mismatch at
`j₀ : Fin (F.d κ / 2)` exceeding the error envelope, `Game.succProbability = 1`. -/
theorem succProbability_rnsCKKSDecryptErrorGame_eq_one (F : Family) {k : ℕ} (B : RNSBasis k)
    (qs : ℕ → List ℕ) (κ : ℕ) (hd : F.d κ ≠ 0) (hqs_eq : qs κ = List.ofFn B.q) (hQ_eq : F.q κ = B.Q)
    (m_poly : Negacyclic ℤ (F.d κ)) {Δ E_m ε_target : ℝ} (hΔ : 0 < Δ)
    (z_actual z : Fin (F.d κ / 2) → ℂ) (B_m B_s B_epk B_u B_e' : ℕ)
    (hη : (F.η κ : ZMod (F.q κ)) = 1)
    (hm_bd : ∀ i : Fin (F.d κ), |m_poly.coeffs i| ≤ (B_m : ℤ))
    (j₀ : Fin (F.d κ / 2))
    (hm_err : ‖CKKS.embedInt hd m_poly j₀ - (Δ : ℂ) * z_actual j₀‖ ≤ E_m)
    (hq : 2 * (B_m + pkNoiseBound (F.d κ) B_s B_epk B_u B_e') < F.q κ)
    (hmismatch : ε_target + (E_m + (F.d κ : ℝ) * (pkNoiseBound (F.d κ) B_s B_epk B_u B_e' : ℝ)) / Δ
      < ‖z_actual j₀ - z j₀‖)
    (hδs : Game.succProbability
      ((ProbComp.eval (F.sampleS κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_s)) ≤ 0)
    (hδepk : Game.succProbability
      ((ProbComp.eval (F.sampleEPk κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_epk)) ≤ 0)
    (hδu : Game.succProbability
      ((ProbComp.eval (F.sampleU κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_u)) ≤ 0)
    (hδe0 : Game.succProbability
      ((ProbComp.eval (F.sampleE0 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ 0)
    (hδe1 : Game.succProbability
      ((ProbComp.eval (F.sampleE1 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ 0) :
    Game.succProbability (rnsCKKSDecryptErrorGame F qs κ hd
      (encList encNat (coeffResidues (castPoly (q := F.q κ) m_poly))) Δ z ε_target) = 1 := by
  have : NeZero (F.q κ) := ⟨hQ_eq ▸ B.Q_ne_zero⟩
  have hsv := padSampleS_valid F B κ hQ_eq
  rw [rnsCKKSDecryptErrorGame_padSampleS F B qs κ hd hqs_eq hQ_eq _ (validMsgWord_coeffResidues _),
    rnsCKKSDecryptErrorGame_eq_ckksPK (padSampleSFamily F) B qs κ hd hqs_eq hQ_eq hsv _
      (validMsgWord_coeffResidues _),
    ckksPKDecryptErrorGame_eq_of_eta_one (padSampleSFamily F) κ hd hη _
      (validMsgWord_coeffResidues _)]
  exact succProbability_ckksPKDecryptErrorGame_eq_one { padSampleSFamily F with η := fun _ => 1 } κ
    hd m_poly hΔ z_actual z B_m B_s B_epk B_u B_e' rfl hm_bd j₀ hm_err hq hmismatch
    (by simpa only [exceedsBoundRes_padSampleS_eq F B κ B_s hQ_eq] using hδs)
    hδepk hδu hδe0 hδe1

end Cslib.Crypto.RLWE.PublicKey
