/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.AOSRingSig.Security
import CslibFrontier.Crypto.Protocols.AOSRingSig.Anonymity
import CslibFrontier.Crypto.Protocols.AOSRingSig.Scheme
import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.InversePolynomial

/-!
# Public-API Boundary and Nonvacuity Tests for Word-ROM AOS Ring Signatures

Tests the word-level CDS-style and homogeneous Schnorr AOS ring-signature public interfaces
(`CslibFrontier.Crypto.Protocols.AOSRingSig.Security`):

1. **Concrete `d7` / `d23` public boundary checks:** positive verification (`cdsVerifyPrecheck`,
   `cdsRingVerify`, `aosRingVerify`), malformed wire encodings, non-canonical scalars, out-of-range
   signer/challenge indices (`cdsRingSign`, `aosRingSign`, `ringEufCmaStep`, `ringAnonStep`), and
   logged-message rejection.
2. **Fixed-group nonvacuity witnesses (`not_cdsRingEufCma_const` and
   `not_aosRingEufCma_const`):** explicit 1-RO-query strict oracle-PPT forgers breaking `RingEUFCMA`
   over the fixed group `d7` in `primeFields`, demonstrating that
   `PrimeOrderGroupFamily.DiscreteLog` is load-bearing in both EUF-CMA theorems.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AOSRingSigSecurity

open Cslib
open Cslib.Crypto
open Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.AOSRingSig
open Cslib.OracleComp
open Cslib.Probability
open CslibFrontierTests.Crypto.PrimeFieldGroups
open Turing.MultiTapeTM
open scoped NNReal

/-- Fixed `p = 7` group descriptor in `primeFields`. -/
private abbrev d7 : PrimeDesc := ⟨7, by decide⟩

/-- Fixed `p = 23` group descriptor in `primeFields`. -/
private abbrev d23 : PrimeDesc := ⟨23, by decide⟩

/-- Test 2-member ring over `d7` with public keys `3 • 1` and `5 • 1`. -/
private noncomputable def testRing7 : List (List Bool) :=
  [primeFields.encode d7 (3 : ZMod (primeFields.order d7)),
   primeFields.encode d7 (5 : ZMod (primeFields.order d7))]

/-- Test 2-member ring over `d23` with public keys `6 • 1` and `11 • 1`. -/
private noncomputable def testRing23 : List (List Bool) :=
  [primeFields.encode d23 (6 : ZMod (primeFields.order d23)),
   primeFields.encode d23 (11 : ZMod (primeFields.order d23))]

/-- Commitment hash input for the `d7` concrete CDS ring-signature check. -/
private noncomputable def cdsCommitPt7 : List Bool :=
  encRingHashInput ⟨testRing7, [true], encList encBits
    [primeFields.schnorrCommitBits (d7, (2 : ℕ).bits),
     primeFields.schnorrCommitBits (d7, (1 : ℕ).bits)]⟩

/-- Valid `d7` CDS ring signature with variable challenge branch `chal0 % 4`. -/
private noncomputable def cdsSig7 (chal0 : ℕ) : List Bool :=
  let c0 := (chal0 % 4).bits
  let c1 := ((7 + 3 - chal0 % 4) % 7).bits
  let s0 := ((2 + (chal0 % 4) * 3) % 7).bits
  let s1 := ((1 + ((7 + 3 - chal0 % 4) % 7) * 5) % 7).bits
  let t0 := primeFields.schnorrRecoverCommitBits (d7, testRing7.getD 0 [], c0, s0)
  let t1 := primeFields.schnorrRecoverCommitBits (d7, testRing7.getD 1 [], c1, s1)
  encCDSRingSigWord ⟨[t0, t1], [c0, c1], [s0, s1]⟩

private theorem zmod_val_one_bits (p : ℕ) :
    (ZMod.val (1 : ZMod p)).bits = (1 % p).bits := by
  rw [ZMod.val_one_eq_one_mod]

private theorem zmod_val_3_7 : (ZMod.val (3 : ZMod 7)).bits = (3 % 7).bits := by
  rw [show (3 : ZMod 7) = ((3 : ℕ) : ZMod 7) from rfl, ZMod.val_natCast]

private theorem zmod_val_5_7 : (ZMod.val (5 : ZMod 7)).bits = (5 % 7).bits := by
  rw [show (5 : ZMod 7) = ((5 : ℕ) : ZMod 7) from rfl, ZMod.val_natCast]

private theorem zmod_val_6_23 : (ZMod.val (6 : ZMod 23)).bits = (6 % 23).bits := by
  rw [show (6 : ZMod 23) = ((6 : ℕ) : ZMod 23) from rfl, ZMod.val_natCast]

private theorem zmod_val_11_23 : (ZMod.val (11 : ZMod 23)).bits = (11 % 23).bits := by
  rw [show (11 : ZMod 23) = ((11 : ℕ) : ZMod 23) from rfl, ZMod.val_natCast]

private theorem primeFields_smul_bits (d : PrimeDesc) (a k : ℕ) :
    primeFields.smul (d, a, (k % d.val).bits) = (a * k % d.val).bits := by
  have : Fact d.val.Prime := ⟨d.property⟩
  have h := primeFields.smul_encode d a (k : ZMod d.val)
  simpa [primeFields, ZMod.val_natCast, smul_eq_mul, ZMod.val_mul, Nat.mod_mul_mod] using h

private theorem primeFields_add_bits (d : PrimeDesc) (a b : ℕ) :
    primeFields.add (d, (a % d.val).bits, (b % d.val).bits) = ((a + b) % d.val).bits := by
  have : Fact d.val.Prime := ⟨d.property⟩
  have h := primeFields.add_encode d (a : ZMod d.val) (b : ZMod d.val)
  simpa [primeFields, ZMod.val_natCast, ZMod.val_add] using h

private theorem primeSMul_d7_bits (a k : ℕ) :
    primeSMul (d7, a, (k % 7).bits) = (a * k % 7).bits :=
  primeFields_smul_bits d7 a k

private theorem primeSMul_d7_lt (a k : ℕ) (hk : k < 7) :
    primeSMul (d7, a, k.bits) = (a * k % 7).bits := by
  simpa [Nat.mod_eq_of_lt hk] using primeSMul_d7_bits a k

private theorem primeAdd_d7_bits (a b : ℕ) :
    primeAdd (d7, (a % 7).bits, (b % 7).bits) = ((a + b) % 7).bits :=
  primeFields_add_bits d7 a b

private theorem primeAdd_d7_lt (a b : ℕ) (ha : a < 7) (hb : b < 7) :
    primeAdd (d7, a.bits, b.bits) = ((a + b) % 7).bits := by
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using primeAdd_d7_bits a b

private theorem primeSMul_d7_one (a : ℕ) :
    primeSMul (d7, a, [true]) = (a % 7).bits := by
  have h1 : (1 % 7).bits = [true] := by decide
  simpa [h1] using primeSMul_d7_bits a 1

private theorem primeSMul_d23_bits (a k : ℕ) :
    primeSMul (d23, a, (k % 23).bits) = (a * k % 23).bits :=
  primeFields_smul_bits d23 a k

private theorem primeSMul_d23_lt (a k : ℕ) (hk : k < 23) :
    primeSMul (d23, a, k.bits) = (a * k % 23).bits := by
  simpa [Nat.mod_eq_of_lt hk] using primeSMul_d23_bits a k

private theorem primeAdd_d23_bits (a b : ℕ) :
    primeAdd (d23, (a % 23).bits, (b % 23).bits) = ((a + b) % 23).bits :=
  primeFields_add_bits d23 a b

private theorem primeAdd_d23_lt (a b : ℕ) (ha : a < 23) (hb : b < 23) :
    primeAdd (d23, a.bits, b.bits) = ((a + b) % 23).bits := by
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using primeAdd_d23_bits a b

/-- Concrete `d7` CDS precheck, `cdsRingVerify` acceptance, malformed/non-canonical rejection,
fresh-message log tracking in `ringEufCmaStep`, and out-of-range signer rejection. -/
private theorem cds_public_boundary_checks :
    let hAns : BitString 2 := fun _ => true
    let cache := [(cdsCommitPt7, hAns)]
    let badSig := encCDSRingSigWord ⟨[testRing7.getD 0 [], testRing7.getD 1 []],
      [[true, true, true], [true]], [[true], [true]]⟩
    (cdsVerifyPrecheck primeFields d7 testRing7 (cdsSig7 1)).1 = true ∧
    wordCacheRunWith 2 (cdsRingVerify primeFields d7 2 testRing7 [true] (cdsSig7 1)) cache =
      PMF.pure (true, cache) ∧
    (cdsVerifyPrecheck primeFields d7 testRing7 []).1 = false ∧
    wordCacheRunWith 2 (cdsRingVerify primeFields d7 2 testRing7 [true] []) [] =
      PMF.pure (false, []) ∧
    (cdsVerifyPrecheck primeFields d7 testRing7 badSig).1 = false ∧
    wordCacheRunWith 2 (cdsRingVerify primeFields d7 2 testRing7 [true] badSig) [] =
      PMF.pure (false, []) ∧
    cdsRingSign primeFields 0 d7 2 testRing7 2 [true] [true] = pure [] ∧
    ringEufCmaStep primeFields (cdsRingSign primeFields) 0 d7 2 testRing7 [[true], [true]]
      (false, encRingSignQuery ⟨2, [true]⟩) ([], []) = PMF.pure ([], ([], [])) ∧
    ((ringEufCmaStep primeFields (cdsRingSign primeFields) 0 d7 2 testRing7 [[true], [true]]
        (false, encRingSignQuery ⟨0, [true]⟩) ([], [])).bind fun (_, st) =>
      (wordCacheRunWith 2 (cdsRingVerify primeFields d7 2 testRing7 [true] (cdsSig7 1)) st.1).bind
        fun (ok, _) => PMF.pure (ok && !st.2.contains [true])) = PMF.pure false := by
  intro hAns cache badSig
  have hsig7 : cdsSig7 1 =
      encCDSRingSigWord ⟨
        [primeFields.schnorrCommitBits (d7, (2 : ℕ).bits),
         primeFields.schnorrCommitBits (d7, (1 : ℕ).bits)],
        [(1 : ℕ).bits, (2 : ℕ).bits],
        [(5 : ℕ).bits, (4 : ℕ).bits]⟩ := by
    simp (disch := decide) only [cdsSig7, testRing7, PrimeOrderGroupFamily.schnorrRecoverCommitBits,
      PrimeOrderGroupFamily.schnorrCommitBits, zmod_val_3_7, zmod_val_5_7, zmod_val_one_bits,
      List.getD_cons_zero, List.getD_cons_succ, ofBits_bits, Nat.reduceMod, Nat.reduceAdd,
      Nat.reduceMul, Nat.reduceSub, primeSMul_d7_lt, primeAdd_d7_lt]
  have hcan1 : isCanonicalScalar (primeFields.order d7) (1 : ℕ).bits = true := by
    simp only [isCanonicalScalar, ofBits_bits, Nat.reduceMod, beq_self_eq_true]
  have hcan2 : isCanonicalScalar (primeFields.order d7) (2 : ℕ).bits = true := by
    simp only [isCanonicalScalar, ofBits_bits, Nat.reduceMod, beq_self_eq_true]
  have hcan4 : isCanonicalScalar (primeFields.order d7) (4 : ℕ).bits = true := by
    simp only [isCanonicalScalar, ofBits_bits, Nat.reduceMod, beq_self_eq_true]
  have hcan5 : isCanonicalScalar (primeFields.order d7) (5 : ℕ).bits = true := by
    simp only [isCanonicalScalar, ofBits_bits, Nat.reduceMod, beq_self_eq_true]
  have hpre : cdsVerifyPrecheck primeFields d7 testRing7 (cdsSig7 1) =
      (true,
        [primeFields.schnorrCommitBits (d7, (2 : ℕ).bits),
         primeFields.schnorrCommitBits (d7, (1 : ℕ).bits)],
        [(1 : ℕ).bits, (2 : ℕ).bits]) := by
    rw [hsig7]
    simp (disch := decide) only [cdsVerifyPrecheck, decoderCDSRingSigWord.decode_enc,
      beq_self_eq_true, testRing7, List.isEmpty_cons, Bool.not_false,
      List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
      List.all_cons, List.all_nil, hcan1, hcan2, hcan4, hcan5, Bool.and_true,
      PrimeOrderGroupFamily.encodeSchnorrVerify, PrimeOrderGroupFamily.schnorrRecoverCommitBits,
      PrimeOrderGroupFamily.schnorrCommitBits, zmod_val_3_7, zmod_val_5_7, zmod_val_one_bits,
      ofBits_bits, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
      primeSMul_d7_lt, primeAdd_d7_lt]
  have hmalf : (cdsVerifyPrecheck primeFields d7 testRing7 []).1 = false := by
    simp [cdsVerifyPrecheck, testRing7, decoderCDSRingSigWord, Decoder.map, Decoder.pair,
      Decoder.list, Decoder.bits]
  have hbadc : isCanonicalScalar (primeFields.order d7) [true, true, true] = false := by
    rw [isCanonicalScalar]; decide
  have hnoncan : (cdsVerifyPrecheck primeFields d7 testRing7 badSig).1 = false := by
    simp only [badSig, testRing7, cdsVerifyPrecheck, decoderCDSRingSigWord.decode_enc,
      beq_self_eq_true, Bool.true_and, List.isEmpty_cons, Bool.not_false, List.length_cons,
      List.length_nil, List.getD_cons_zero, List.getD_cons_succ, List.zip_cons_cons,
      List.zip_nil_right, List.all_cons, hbadc, Bool.false_and, Bool.and_false]
  refine ⟨by rw [hpre], ?_, hmalf, ?_, hnoncan, ?_, ?_, ?_, ?_⟩
  · have hsum : sumMod 7 [(1 : ℕ).bits, (2 : ℕ).bits] = ofBits [hAns 0, hAns 1] % 7 := by
      decide
    have htake2 : List.take 2 (List.ofFn hAns) = [hAns 0, hAns 1] := rfl
    simp only [cdsRingVerify, hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      wordCacheRunWith, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, memoize,
      show encRingHashInput ⟨testRing7, [true], encList encBits
        [primeFields.schnorrCommitBits (d7, (2 : ℕ).bits),
         primeFields.schnorrCommitBits (d7, (1 : ℕ).bits)]⟩ = cdsCommitPt7 from rfl,
      List.lookup_cons, beq_self_eq_true, ↓reduceIte,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.pure_map,
      Prod.map_apply, id_eq, htake2, hsum, decide_true, cache]
  · simp [cdsRingVerify, hmalf, wordCacheRunWith]
  · simp [cdsRingVerify, hnoncan, wordCacheRunWith]
  · simp [cdsRingSign, testRing7]
  · simp only [ringEufCmaStep, Bool.false_eq_true, ↓reduceIte, decoderRingSignQuery.decode_enc,
      beq_self_eq_true, Bool.true_and, testRing7, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.lt_irrefl, decide_false, ↓reduceIte]
  · simp only [ringEufCmaStep, Bool.false_eq_true, ↓reduceIte, decoderRingSignQuery.decode_enc,
      beq_self_eq_true, Bool.true_and, testRing7, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.zero_lt_succ, decide_true, ↓reduceIte, PMF.bind_map, Function.comp_def,
      List.contains_cons, Bool.true_or, Bool.not_true, Bool.and_false, PMF.bind_const]

/-- First RO hash point for the `d23` concrete AOS ring-signature check. -/
private noncomputable def aosPt (c0 s0 : List Bool) : List Bool :=
  encRingHashInput ⟨testRing23, [false],
    primeFields.schnorrRecoverCommitBits (d23, testRing23.getD 0 [], c0, s0)⟩

/-- Concrete `d23` AOS `aosRingVerify` acceptance, malformed/non-canonical rejection, and
out-of-range signer/challenge index rejection in `aosRingSign` and `ringAnonStep`. -/
private theorem aos_public_boundary_checks :
    let hA : BitString 4 := fun i => decide (i.val = 0)
    let hB : BitString 4 := fun i => decide (i.val = 1)
    let s0 := (1 : ℕ).bits
    let s1 := ((3 + ofBits (List.ofFn hA) * 11) % 23).bits
    let sig := encAOSRingSigWord ⟨List.ofFn hB, [s0, s1]⟩
    let pt0 := aosPt (List.ofFn hB) s0
    let pt1 := encRingHashInput ⟨testRing23, [false],
      primeFields.schnorrRecoverCommitBits (d23, testRing23.getD 1 [], List.ofFn hA, s1)⟩
    let cache := [(pt0, hA), (pt1, hB)]
    let badSig := encAOSRingSigWord ⟨List.ofFn hB, [[true, true, true, true, true], s1]⟩
    wordCacheRunWith 4 (aosRingVerify primeFields d23 4 testRing23 [false] sig) cache =
      PMF.pure (true, cache) ∧
    wordCacheRunWith 4 (aosRingVerify primeFields d23 4 testRing23 [false] []) [] =
      PMF.pure (false, []) ∧
    wordCacheRunWith 4 (aosRingVerify primeFields d23 4 testRing23 [false] badSig) [] =
      PMF.pure (false, []) ∧
    aosRingSign primeFields 0 d23 4 testRing23 2 [false] [false] = pure [] ∧
    ringAnonStep primeFields (aosRingSign primeFields) 0 d23 4 testRing23 [[true], [true]] false
      (false, encRingAnonQuery ⟨0, 2, [false]⟩) [] = PMF.pure ([], []) := by
  intro hA hB s0 s1 sig pt0 pt1 cache badSig
  have hOfA_bits : List.ofFn hA = [true, false, false, false] := by decide
  have hOfB_bits : List.ofFn hB = [false, true, false, false] := by decide
  have hOfA_val : ofBits (List.ofFn hA) = 1 := by rw [hOfA_bits]; decide
  have hOfB_val : ofBits (List.ofFn hB) = 2 := by rw [hOfB_bits]; decide
  have hs1v : s1 = (14 : ℕ).bits := by simp only [s1, hOfA_val]
  have hnePt : (pt1 == pt0) = false := by
    have hneq : pt1 ≠ pt0 := fun heq => by
      have hp := congrArg RingHashInput.point (encRingHashInput.injective heq)
      simp (disch := decide) only [testRing23, PrimeOrderGroupFamily.schnorrRecoverCommitBits,
        hOfA_val, hOfB_val, s0, hs1v, List.getD_cons_zero, List.getD_cons_succ, zmod_val_6_23,
        zmod_val_11_23, zmod_val_one_bits, ofBits_bits, Nat.reduceMod, Nat.reduceSub,
        primeSMul_d23_lt, primeAdd_d23_lt] at hp
      revert hp; decide
    exact beq_false_of_ne hneq
  have hbm : (wordCacheRunWith 4 (aosRingVerify primeFields d23 4 testRing23 [false] []) [] =
      PMF.pure (false, [])) := by
    simp [aosRingVerify, decoderAOSRingSigWord, Decoder.map, Decoder.pair, Decoder.list,
      Decoder.bits, testRing23, wordCacheRunWith]
  have hnc : (wordCacheRunWith 4 (aosRingVerify primeFields d23 4 testRing23 [false] badSig) [] =
      PMF.pure (false, [])) := by
    have hbad23 :
        isCanonicalScalar (primeFields.order d23) [true, true, true, true, true] = false := by
      rw [isCanonicalScalar]; decide
    have hpre : ((encAOSRingSigWord (decoderAOSRingSigWord.decode badSig) == badSig) &&
        !testRing23.isEmpty && ((decoderAOSRingSigWord.decode badSig).resps.length ==
          testRing23.length) &&
        ((decoderAOSRingSigWord.decode badSig).c0.length == 4) &&
        (decoderAOSRingSigWord.decode badSig).resps.all
          (fun s => isCanonicalScalar (primeFields.order d23) s)) = false := by
      simp only [badSig, testRing23, decoderAOSRingSigWord.decode_enc, beq_self_eq_true,
        Bool.true_and, List.isEmpty_cons, Bool.not_false, List.length_cons, List.length_nil,
        Nat.reduceAdd, List.length_ofFn, List.all_cons, hbad23, Bool.false_and, Bool.and_false]
    simp only [aosRingVerify, hpre, Bool.not_false, ↓reduceIte, wordCacheRunWith,
      ProbOracleComp.runWith_pure]
  refine ⟨?_, hbm, hnc, ?_, ?_⟩
  · have hs0c : isCanonicalScalar (primeFields.order d23) s0 = true := by
      simp only [s0, isCanonicalScalar, ofBits_bits, Nat.reduceMod, beq_self_eq_true]
    have hs1c : isCanonicalScalar (primeFields.order d23) s1 = true := by
      simp only [hs1v, isCanonicalScalar, ofBits_bits, Nat.reduceMod, beq_self_eq_true]
    have hpre : ((encAOSRingSigWord (decoderAOSRingSigWord.decode sig) == sig) &&
        !testRing23.isEmpty && ((decoderAOSRingSigWord.decode sig).resps.length ==
          testRing23.length) &&
        ((decoderAOSRingSigWord.decode sig).c0.length == 4) &&
        (decoderAOSRingSigWord.decode sig).resps.all
          (fun s => isCanonicalScalar (primeFields.order d23) s)) = true := by
      simp only [sig, testRing23, decoderAOSRingSigWord.decode_enc, beq_self_eq_true,
        List.isEmpty_cons, Bool.not_false, List.length_cons, List.length_nil,
        Nat.reduceAdd, List.length_ofFn, List.all_cons, List.all_nil, hs0c, hs1c, Bool.and_self]
    have hlen : testRing23.length = 2 := by simp [testRing23]
    simp only [aosRingVerify, hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [hlen, sig,
      decoderAOSRingSigWord.decode_enc, OracleComp.iterate_succ_bind, OracleComp.iterate_zero,
      aosWalkStep, wordCacheRunWith, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, memoize,
      Prod.map_apply, id_eq, List.getD_cons_zero, List.getD_cons_succ, List.take_of_length_le,
      List.length_ofFn, le_refl, Nat.reduceAdd, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.pure_bind, PMF.pure_map,
      show encRingHashInput ⟨testRing23, [false], primeFields.schnorrRecoverCommitBits
        (d23, testRing23.getD 0 [], List.ofFn hB, s0)⟩ = pt0 from rfl,
      show encRingHashInput ⟨testRing23, [false], primeFields.schnorrRecoverCommitBits
        (d23, testRing23.getD 1 [], List.ofFn hA, s1)⟩ = pt1 from rfl,
      List.lookup_cons, beq_self_eq_true, hnePt, decide_true,
      cache]
  · simp [aosRingSign, testRing23]
  · simp only [ringAnonStep, Bool.false_eq_true, ↓reduceIte, decoderRingAnonQuery.decode_enc,
      beq_self_eq_true, Bool.true_and, testRing23, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.lt_irrefl, decide_false, Bool.and_false, ↓reduceIte]

private noncomputable def constRingForger (pt : List Bool) (mkSig : List Bool → List Bool)
    (_ : ℕ) (_ : List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let hBits ← List.take 2 <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, pt)
  return ([], mkSig hBits)

private theorem isOraclePPT_constRingForger (pt : List Bool) (mkSig : List Bool → List Bool)
    (hmk : ComputableInPolyTime mkSig encBits encBits) :
    IsOraclePPT (encProd encBits encBits) (constRingForger pt mkSig) := by
  have hq := IsOraclePPTOn.query_take (input := encProd encUnary encBits) true
    (ComputableInPolyTime.const pt) (ComputableInPolyTime.const 2)
  exact hq.map_with (f := fun _ h => ([], mkSig h))
    ((ComputableInPolyTime.const (encOut := encBits) []).prod
      (hmk.comp (ComputableInPolyTime.snd _ _)))

private theorem ringKeyGen_one_eq_map (n : ℕ) :
    ProbComp.eval (ringKeyGen primeFields n d7 1) =
      (ProbComp.eval (primeFields.schnorrSigKeyGen n d7)).map
        fun pksk => ([pksk.1], [pksk.2]) := by
  simp only [ringKeyGen, OracleComp.replicate_succ, OracleComp.replicate_zero,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, PMF.bind_bind,
    PMF.pure_bind]
  exact PMF.bind_pure_comp _ _

private theorem le_succProbability_ringEufCma_of_forger
    (signAlg : ℕ → primeFields.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    (verifyAlg : primeFields.Desc → ℕ → List (List Bool) → List Bool → List Bool →
      FunctionOracleComp Unit Bool)
    (pt : List Bool) (mkSig : List Bool → List Bool)
    (hwin : ∀ wAns : BitString 2,
      wordCacheRunWith 2 (verifyAlg d7 2 [[true]] [] (mkSig (List.ofFn wAns)))
        [(pt, wAns)] = PMF.pure (true, [(pt, wAns)]))
    (n : ℕ) :
    (ProbComp.eval (primeFields.schnorrSigKeyGen n d7)) ([true], [true]) ≤
      (ringEufCmaGame primeFields signAlg verifyAlg
        (fun _ => pure d7) (fun _ => 2) (fun _ => 1)
        (constRingForger pt mkSig) n) true := by
  simp only [ringEufCmaGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    ProbComp.eval_pure, PMF.pure_bind, ringKeyGen_one_eq_map, PMF.bind_map, PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ ([true], [true]))
  dsimp only [Function.comp_def]
  have hrun :
      ProbOracleComp.runWith
          (ringEufCmaStep primeFields signAlg n d7 2 [[true]] [[true]])
          (constRingForger pt mkSig n
            (encProd primeFields.encDesc (encList encBits) (d7, [[true]])))
          ([], []) =
        (PMF.uniformOfFintype (BitString 2)).map fun wAns =>
          (([], mkSig (List.ofFn wAns)), ([(pt, wAns)], [])) := by
    simp only [constRingForger, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ringEufCmaStep, ↓reduceIte,
      memoize_of_none _ _ _ List.lookup_nil, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.map_bind, PMF.pure_bind, PMF.pure_map, Prod.map_apply, id_eq]
    rw [← PMF.bind_pure_comp]
    refine congrArg (PMF.bind _) (funext fun wAns => ?_)
    simp only [Function.comp_def, List.take_of_length_le (by simp : (List.ofFn wAns).length ≤ 2)]
  rw [hrun, PMF.bind_map]
  dsimp only [Function.comp_def]
  have h1 :
      ((PMF.uniformOfFintype (BitString 2)).bind fun wAns =>
          (wordCacheRunWith 2 (verifyAlg d7 2 [[true]] [] (mkSig (List.ofFn wAns)))
            [(pt, wAns)]).bind fun res =>
              PMF.pure (res.1 && !([ ] : List (List Bool)).contains [])) true = 1 := by
    simp only [hwin, PMF.pure_bind, List.contains_nil, Bool.not_false, Bool.and_true,
      PMF.bind_const, PMF.pure_apply, ↓reduceIte]
  rw [h1, mul_one]

private theorem not_ringEufCma_const_of_forger
    (signAlg : ℕ → primeFields.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    (verifyAlg : primeFields.Desc → ℕ → List (List Bool) → List Bool → List Bool →
      FunctionOracleComp Unit Bool)
    (pt : List Bool) (mkSig : List Bool → List Bool)
    (hmk : ComputableInPolyTime mkSig encBits encBits)
    (hwin : ∀ wAns : BitString 2,
      wordCacheRunWith 2 (verifyAlg d7 2 [[true]] [] (mkSig (List.ofFn wAns)))
        [(pt, wAns)] = PMF.pure (true, [(pt, wAns)])) :
    ¬ RingEUFCMA primeFields signAlg verifyAlg
        (fun _ => pure d7) (fun _ => 2) (fun _ => 1) := by
  intro hsec
  have hneg := (Game.indistinguishable_pure_false_iff _ _).mp hsec
    (constRingForger pt mkSig) (isOraclePPT_constRingForger pt mkSig hmk)
  have hconst : ¬ Negligible (fun n => Game.succProbability
      (ringEufCmaGame primeFields signAlg verifyAlg
        (fun _ => pure d7) (fun _ => 2) (fun _ => 1)
        (constRingForger pt mkSig) n)) := by
    refine not_negligible_of_eventually_ge (c := (1 / 14 : ℝ≥0)) (by norm_num) ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have hclose := (primeFields.closeTo_schnorrSigKeyGen n d7) {([true], [true])}
    simp only [PMF.toOuterMeasure_apply_singleton] at hclose
    have hideal :
        (7⁻¹ : ENNReal) ≤ primeFields.schnorrIdealKeyGen d7 ([true], [true]) := by
      have : NeZero (primeFields.order d7) := ⟨d7.property.ne_zero⟩
      rw [PrimeOrderGroupFamily.schnorrIdealKeyGen, PMF.map_apply]
      refine le_trans ?_ (le_tsum _ (1 : ZMod (primeFields.order d7)))
      have heq :
          (primeFields.encode d7
              ((1 : ZMod (primeFields.order d7)) • primeFields.generator d7),
            primeFields.encScalar d7 (1 : ZMod (primeFields.order d7))) = ([true], [true]) := by
        rw [one_smul]
        simp [primeFields, PrimeOrderGroupFamily.encScalar, zmod_val_one_bits]
      rw [heq]
      simp only [↓reduceIte, PMF.uniformOfFintype_apply, ZMod.card]
      simp
    have hle16 : ((1 / 2 ^ n : ℝ≥0) : ENNReal) ≤ (16⁻¹ : ENNReal) := by
      have hpow : (16 : ENNReal) ≤ (2 : ENNReal) ^ n := by
        exact_mod_cast (show 16 = 2 ^ 4 by decide).symm ▸ Nat.pow_le_pow_right (by omega) hn
      push_cast
      rw [one_div]
      exact ENNReal.inv_le_inv.mpr hpow
    have hkey : ((1 / 14 : ℝ≥0) : ENNReal) ≤
        (ProbComp.eval (primeFields.schnorrSigKeyGen n d7)) ([true], [true]) := by
      have hsumNN : (1 / 14 : ℝ≥0) + 16⁻¹ ≤ 7⁻¹ := by
        rw [← NNReal.coe_le_coe]
        push_cast
        norm_num
      have hsum : ((1 / 14 : ℝ≥0) : ENNReal) + (16⁻¹ : ENNReal) ≤ (7⁻¹ : ENNReal) := by
        simpa using ENNReal.coe_le_coe.mpr hsumNN
      have h1 : (7⁻¹ : ENNReal) ≤
          (ProbComp.eval (primeFields.schnorrSigKeyGen n d7)) ([true], [true]) + (16⁻¹ : ENNReal) :=
        (hideal.trans hclose).trans (add_le_add_right hle16 _)
      exact ENNReal.le_of_add_le_add_right (by simp : (16⁻¹ : ENNReal) ≠ ⊤) (hsum.trans h1)
    have hsucc : (1 / 14 : ℝ≥0) ≤ Game.succProbability
        (ringEufCmaGame primeFields signAlg verifyAlg
          (fun _ => pure d7) (fun _ => 2) (fun _ => 1)
          (constRingForger pt mkSig) n) := by
      rw [Game.succProbability, ← ENNReal.coe_le_coe]
      refine le_trans (hkey.trans (le_succProbability_ringEufCma_of_forger signAlg verifyAlg
        pt mkSig hwin n)) ?_
      rw [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    exact hsucc
  exact hconst hneg

private def cdsConstPt : List Bool :=
  encRingHashInput ⟨[[true]], [], encList encBits [[]]⟩

private def cdsConstMkSig (hBits : List Bool) : List Bool :=
  let c := (ofBits hBits % 7).bits
  encCDSRingSigWord ⟨[[]], [c], [c]⟩

private theorem computableInPolyTime_constChal :
    ComputableInPolyTime (fun h : List Bool => h.take 2) encBits encBits := by
  have hlen : ComputableInPolyTime (fun h : List Bool => h.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  have hmin := ComputableInPolyTime.bitsTakeWithInput ComputableInPolyTime.id'
    (ComputableInPolyTime.binary_min_unary' hlen (ComputableInPolyTime.const 2))
  exact hmin.of_enc_eq fun h => congrArg encBits (by simp only [List.take_eq_take_iff]; omega)

private theorem computableInPolyTime_constResp :
    ComputableInPolyTime (fun h => (ofBits h % 7).bits) encBits encBits :=
  ComputableInPolyTime.natBits.comp
    (ComputableInPolyTime.binary_mod' ComputableInPolyTime.bitsToNat
      (ComputableInPolyTime.const 7))

private theorem computableInPolyTime_cdsConstMkSig :
    ComputableInPolyTime cdsConstMkSig encBits encBits := by
  have hs := computableInPolyTime_constResp
  have hword : ComputableInPolyTime
      (fun h => let s := (ofBits h % 7).bits; CDSRingSigWord.mk [[]] [s] [s])
      encBits encCDSRingSigWord := by
    have _ := hs; fun_prop
  exact ComputableInPolyTime.encoding_comp hword

private theorem wordCacheRunWith_cdsConstMkSig (wAns : BitString 2) :
    wordCacheRunWith 2 (cdsRingVerify primeFields d7 2 [[true]] []
        (cdsConstMkSig (List.ofFn wAns))) [(cdsConstPt, wAns)] =
      PMF.pure (true, [(cdsConstPt, wAns)]) := by
  have hpre : ∀ b0 b1 : Bool,
      cdsVerifyPrecheck primeFields d7 [[true]] (cdsConstMkSig [b0, b1]) =
        (true, [[]], [(ofBits [b0, b1] % 7).bits]) := by
    intro b0 b1
    rw [cdsVerifyPrecheck, cdsConstMkSig, decoderCDSRingSigWord.decode_enc]
    have hchk : ∀ x0 x1 : Bool,
        let s := (ofBits [x0, x1] % primeFields.order d7).bits
        ((encCDSRingSigWord ⟨[[]], [s], [s]⟩ == encCDSRingSigWord ⟨[[]], [s], [s]⟩) &&
          isCanonicalScalar (primeFields.order d7) s &&
          isCanonicalScalar (primeFields.order d7) s &&
          primeFields.encodeSchnorrVerify d7 [true] [] s s) = true := by
      simp only [PrimeOrderGroupFamily.encodeSchnorrVerify,
        PrimeOrderGroupFamily.schnorrRecoverCommitBits, zmod_val_one_bits,
        primeSMul_d7_bits, primeSMul_d7_one, primeAdd_d7_bits]
      decide
    have hok := hchk b0 b1
    simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.length_cons, List.length_nil,
      beq_self_eq_true, Bool.and_true, List.zip_cons_cons, List.zip_nil_right, List.all_cons,
      List.all_nil] at hok ⊢
    rw [hok]
  have hsum : ∀ b0 b1 : Bool,
      decide (sumMod (primeFields.order d7) [(ofBits [b0, b1] % 7).bits] ==
        ofBits [b0, b1] % primeFields.order d7) = true := by decide
  have hfn : List.ofFn wAns = [wAns 0, wAns 1] := by
    simp [List.ofFn_succ]
  have hlk : [(cdsConstPt, wAns)].lookup
      (encRingHashInput ⟨[[true]], [], encList encBits [[]]⟩) = some wAns := by
    simp [cdsConstPt]
  rw [hfn]
  simp only [cdsRingVerify, hpre (wAns 0) (wAns 1), Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    wordCacheRunWith, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, memoize_of_some _ _ _ _ hlk, PMF.monad_pure_eq_pure,
    PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, hfn,
    List.take_succ_cons, List.take_zero, hsum (wAns 0) (wAns 1)]

/-- Sharp fixed-group nonvacuity witness: over constant `d7` in `primeFields`, the CDS-style ring
signature scheme fails `RingEUFCMA` against a 1-RO-query strict oracle-PPT forger. -/
private theorem not_cdsRingEufCma_const :
    ¬ RingEUFCMA primeFields (cdsRingSign primeFields) (cdsRingVerify primeFields)
        (fun _ => pure d7) (fun _ => 2) (fun _ => 1) :=
  not_ringEufCma_const_of_forger (cdsRingSign primeFields) (cdsRingVerify primeFields)
    cdsConstPt cdsConstMkSig computableInPolyTime_cdsConstMkSig wordCacheRunWith_cdsConstMkSig

private def aosConstPt : List Bool :=
  encRingHashInput ⟨[[true]], [], primeFields.schnorrCommitBits (d7, [])⟩

private def aosConstMkSig (hBits : List Bool) : List Bool :=
  encAOSRingSigWord ⟨hBits.take 2, [(ofBits hBits % 7).bits]⟩

private theorem computableInPolyTime_aosConstMkSig :
    ComputableInPolyTime aosConstMkSig encBits encBits := by
  have hc := computableInPolyTime_constChal
  have hs := computableInPolyTime_constResp
  have hword : ComputableInPolyTime
      (fun h => AOSRingSigWord.mk (h.take 2) [(ofBits h % 7).bits])
      encBits encAOSRingSigWord := by
    have _ := hc; have _ := hs; fun_prop
  exact ComputableInPolyTime.encoding_comp hword

private theorem wordCacheRunWith_aosConstMkSig (wAns : BitString 2) :
    wordCacheRunWith 2 (aosRingVerify primeFields d7 2 [[true]] []
        (aosConstMkSig (List.ofFn wAns))) [(aosConstPt, wAns)] =
      PMF.pure (true, [(aosConstPt, wAns)]) := by
  have hfn : List.ofFn wAns = [wAns 0, wAns 1] := by
    simp [List.ofFn_succ]
  have hdec : ∀ b0 b1 : Bool,
      isCanonicalScalar (primeFields.order d7) ((ofBits [b0, b1] % 7).bits) = true ∧
      (([b0, b1] : List Bool).take 2).length = 2 ∧
      primeFields.schnorrRecoverCommitBits
        (d7, [true], ([b0, b1] : List Bool).take 2, (ofBits [b0, b1] % 7).bits) =
        primeFields.schnorrCommitBits (d7, []) ∧
      ([b0, b1] : List Bool).take 2 = [b0, b1] := by
    simp only [PrimeOrderGroupFamily.schnorrRecoverCommitBits,
      PrimeOrderGroupFamily.schnorrCommitBits, zmod_val_one_bits,
      primeSMul_d7_bits, primeSMul_d7_one, primeAdd_d7_bits]
    decide
  obtain ⟨hcan, hlen, hrec, hc0⟩ := hdec (wAns 0) (wAns 1)
  rw [hc0] at hrec
  have hlk : [(aosConstPt, wAns)].lookup
      (encRingHashInput ⟨[[true]], [], primeFields.schnorrCommitBits (d7, [])⟩) = some wAns := by
    simp [aosConstPt]
  rw [hfn, aosRingVerify]
  simp only [aosConstMkSig, decoderAOSRingSigWord.decode_enc, beq_self_eq_true, List.isEmpty_cons,
    Bool.not_false, List.length_cons, List.length_nil, zero_add, List.all_cons, List.all_nil,
    Bool.and_true, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OracleComp.iterate,
    pure_bind, aosWalkStep, bind_pure_comp, List.getD_cons_zero, hrec, wordCacheRunWith,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, memoize_of_some _ _ _ _ hlk,
    PMF.monad_pure_eq_pure, PMF.pure_map, Prod.map_apply, id_eq, hfn, hc0, decide_true]

/-- Sharp fixed-group nonvacuity witness: over constant `d7` in `primeFields`, the homogeneous
Schnorr AOS ring signature scheme fails `RingEUFCMA` against a 1-RO-query strict oracle-PPT
forger. -/
private theorem not_aosRingEufCma_const :
    ¬ RingEUFCMA primeFields (aosRingSign primeFields) (aosRingVerify primeFields)
        (fun _ => pure d7) (fun _ => 2) (fun _ => 1) :=
  not_ringEufCma_const_of_forger (aosRingSign primeFields) (aosRingVerify primeFields)
    aosConstPt aosConstMkSig computableInPolyTime_aosConstMkSig wordCacheRunWith_aosConstMkSig

end CslibFrontierTests.Crypto.AOSRingSigSecurity
