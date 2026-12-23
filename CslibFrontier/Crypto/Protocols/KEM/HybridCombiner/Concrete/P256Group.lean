/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Curves.P256
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.ShortWeierstrassGroup

/-!
# Concrete NIST P-256 `NominalGroup` Adapter, `DecodablePrimeOrderGroupFamily`, and `EncodedGapDH`

This module instantiates the CFRG Hybrid KEM nominal-group interface (`NominalGroup`,
`NominalGroup.Lawful`, `NominalGroup.ByteWellFormed`), upgrades `P256.p256GroupFamily` to
`DecodablePrimeOrderGroupFamily` (`p256DecodableGroupFamily`), and proves the `k = 2`
`EncodedGapDH` `PreimageSpec` reduction for NIST P-256 (`secp256r1`), matching
[ConnollyBarnes2026], Section 3.1.1 and [ConnollyBarnesGrubbs2026], PR `#130` Sections 4.2 and
6.1.3:

* **Cofactor-1 characterization and `DecodablePrimeOrderGroupFamily`**: proves
  `natCard_P256Point : Nat.card P256Point = P256.p256N` via Hasse's bound (`mem_zmultiples_G_p256`,
  `zmultiples_G_p256_eq_top`), reuses `ShortWeierstrassRaw.isOnShortWeierstrassRaw` for
  `isElemP256Subgroup`, and upgrades `P256.p256GroupFamily` to `p256DecodableGroupFamily`.
* **Byte-length constants (`p256Sizes`)**: `Nseed = 128`, `Nelem = 65`, `Nss = 32`.
* **Four-chunk rejection-sampling `RandomScalar` (`randomScalarP256`)**: interprets a 128-byte seed
  (`sampleSeed := sampleFixedBytes 128`) as four 32-byte big-endian chunks
  (`rejectSample4 32 P256.p256N`), returning the first chunk in `1 .. p256N - 1` and `none` on
  exhaustion or wrong length, with proved failure probability `< 2 ^ (-128)`
  (`randomScalarP256_failure_prob_lt`) and statistical closeness within `2 ^ (-128)` to uniform
  nonzero `ZMod P256.p256N` (`closeTo_randomScalarP256`).
* **SEC 1 uncompressed wire format with `validElem := (· ≠ 0)`**: `p256NominalGroup` acts directly
  on `P256.P256Subgroup` with `validElem e := e ≠ 0`, serialized via `P256.encodeUncompressed`
  (`0x04 || x || y`, 65 bytes on non-identity points), decoded via `deserializeP256Element`, and
  extracting the 32-byte big-endian `x`-coordinate (`encodeXCoordP256`).
* **`k = 2` `x`-coordinate `EncodedGapDH` bridge**: defines `p256SharedSecretEncoding` directly via
  `SharedSecretEncoding.ofNominalGroup`, constructs `p256PreimageSpec` via
  `SharedSecretEncoding.PreimageSpec.ofNegPair` (`maxPreimages = 2`), and derives
  `p256EncodedGapDH_of_gapCDH`.

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.isElemP256Subgroup`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.decodeP256Subgroup`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p256DecodableGroupFamily`:
  `DecodablePrimeOrderGroupFamily` instance extending `P256.p256GroupFamily`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p256Sizes`: fixed byte-length record
  `⟨128, 65, 32⟩` ([ConnollyBarnes2026], Section 3.1.1).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.encodeXCoordP256`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.randomScalarP256`: 32-byte big-endian
  `x`-coordinate serializer and four-chunk 128-byte rejection-sampling scalar derivation.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.deserializeP256Element`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p256NominalGroup`: concrete NIST P-256
  `NominalGroup` adapter directly over `P256.P256Subgroup`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p256SharedSecretEncoding`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p256LiftXCoord`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p256PreimageSpec`: `k = 2` `x`-coordinate
  `SharedSecretEncoding` and `PreimageSpec` over `p256DecodableGroupFamily`.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.natCard_P256Point`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mem_zmultiples_G_p256`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.zmultiples_G_p256_eq_top`: exact cofactor-1
  cardinality and subgroup equality for NIST P-256 via Hasse's bound.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p256NominalGroup_lawful`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p256NominalGroup_byteWellFormed`:
  algebraic, serialization, and byte-length well-formedness for `p256NominalGroup`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.randomScalarP256_failure_prob_lt`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.closeTo_randomScalarP256`: rejection
  failure bound `< 2 ^ (-128)` and statistical closeness to uniform nonzero scalars.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p256EncodedGapDH_of_gapCDH`: lossless
  `k = 2` reduction from `p256DecodableGroupFamily.GapCDH` to `EncodedGapDH`.

## References

* [D. Connolly, R. Barnes, *Concrete Hybrid PQ/T Key Encapsulation Mechanisms*][ConnollyBarnes2026],
  Section 3.1.1.
* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], PR `#130` Sections 4.2 and 6.1.3.
* [L. Chen, D. Moody, A. Regenscheid, A. Robinson, and K. Randall, *Recommendations for Discrete
  Logarithm-based Cryptography: Elliptic Curve Domain Parameters*, NIST SP 800-186, February
  2023][NISTSP800186], Section 3.2.1.3.
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete

open Cslib Cslib.Crypto Cslib.Crypto.P256 Cslib.Crypto.ShortWeierstrassRaw
open Cslib.Crypto.ShortWeierstrassSEC1 Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### NIST P-256 Cofactor-1 Characterization and `DecodablePrimeOrderGroupFamily` -/

/-- `P256.p256N < 256 ^ 32`. -/
theorem p256N_lt_two_pow_256 : P256.p256N < 256 ^ 32 := by decide

/-- Exact group order of `P256.p256Curve` over `Fp256`: `#P256Point = P256.p256N` (cofactor 1),
proved via Hasse's bound. -/
theorem natCard_P256Point : Nat.card P256Point = P256.p256N :=
  natCard_eq_of_hasse_cofactor_one P256.p256Curve P256.G_ne_zero P256.p256N_smul_G
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Every point on `P256.p256Curve` lies in `AddSubgroup.zmultiples P256.G` (cofactor 1). -/
theorem mem_zmultiples_G_p256 (P : P256Point) : P ∈ AddSubgroup.zmultiples P256.G :=
  mem_zmultiples_of_natCard_eq P256.p256N_prime.ne_zero natCard_P256Point P256.card_P256Subgroup P

/-- `AddSubgroup.zmultiples P256.G` is the entire NIST P-256 curve group (`cofactor = 1`). -/
theorem zmultiples_G_p256_eq_top : AddSubgroup.zmultiples P256.G = ⊤ := by
  ext P
  exact ⟨fun _ => trivial, fun _ => mem_zmultiples_G_p256 P⟩

/-- Polynomial-time membership checker for canonical `encRawPoint`-encoded elements of
`P256.P256Subgroup` (cofactor 1, reusing `ShortWeierstrassRaw.isOnShortWeierstrassRaw`). -/
@[expose] def isElemP256Subgroup (p : Unit × List Bool) : Bool :=
  isOnShortWeierstrassRaw P256.p256P P256.p256ANat P256.p256BNat p

/-- Canonical decoder for `encRawPoint`-encoded `P256.P256Subgroup` elements, rejecting every
non-canonical or off-curve word. -/
def decodeP256Subgroup (_ : Unit) (w : List Bool) : Option P256Subgroup :=
  if h : isElemP256Subgroup ((), w) = true then
    match hraw : (decRawPoint Decoder.nat).decode w with
    | none => some 0
    | some P =>
      have hcurve : P.x < P256.p256P ∧ P.y < P256.p256P ∧
          P.y * P.y % P256.p256P =
            (P.x * P.x * P.x + P256.p256ANat * P.x + P256.p256BNat) % P256.p256P := by
        simp only [isElemP256Subgroup, isOnShortWeierstrassRaw, hraw, Bool.and_eq_true,
          decide_eq_true_eq] at h
        exact h.2
      have hEq : P256Affine.Equation (P.x : Fp256) (P.y : Fp256) := by
        rw [P256.P256Affine_equation_iff, P256.p256Cubic, ← P256.natCast_p256ANat, P256.p256B]
        have hcast := (ZMod.natCast_eq_natCast_iff' _ _ P256.p256P).mpr hcurve.2.2
        simpa [pow_succ, Nat.cast_add, Nat.cast_mul] using hcast
      let pt : P256Point :=
        .some (P.x : Fp256) (P.y : Fp256) ((P256.P256Affine_nonsingular_iff _ _).mpr hEq)
      some ⟨pt, mem_zmultiples_G_p256 pt⟩
  else none

/-- `decodeP256Subgroup` accepts only canonical encodings of `P256Subgroup` elements. -/
theorem encode_eq_of_decodeP256Subgroup_eq_some {d : Unit} {w : List Bool} {x : P256Subgroup}
    (h : decodeP256Subgroup d w = some x) : w = P256.encodeSubgroup d x := by
  by_cases he : isElemP256Subgroup ((), w) = true
  · simp only [decodeP256Subgroup, he, ↓reduceDIte] at h
    split at h
    · next hraw =>
      cases h
      simp only [isElemP256Subgroup, isOnShortWeierstrassRaw, hraw, Bool.and_eq_true,
        beq_iff_eq] at he
      exact he.1.symm
    · next P hraw =>
      cases h
      simp only [isElemP256Subgroup, isOnShortWeierstrassRaw, hraw, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq] at he
      refine he.1.symm.trans (congrArg (encRawPoint ℕ encNat) ?_)
      simp [P256.toRaw, ZMod.val_natCast_of_lt he.2.1, ZMod.val_natCast_of_lt he.2.2.1]
  · simp [decodeP256Subgroup, he] at h

/-- Every encoded `P256Subgroup` element passes `isElemP256Subgroup`. -/
theorem isElemP256Subgroup_encode (d : Unit) (x : P256Subgroup) :
    isElemP256Subgroup (d, P256.encodeSubgroup d x) = true := by
  rcases x with ⟨P, _⟩
  cases P with
  | zero =>
    change isOnShortWeierstrassRaw P256.p256P P256.p256ANat P256.p256BNat
      (d, encRawPoint ℕ encNat (P256.toRaw 0)) = true
    have h0 : P256.toRaw (0 : P256Point) = none := rfl
    simp only [isOnShortWeierstrassRaw, h0, (decRawPoint Decoder.nat).decode_enc, beq_self_eq_true,
      Bool.true_and]
  | some x y hns =>
    have heq := (P256.P256Affine_equation_iff x y).mp ((P256.P256Affine_nonsingular_iff x y).mp hns)
    have hmod : y.val * y.val % P256.p256P =
        (x.val * x.val * x.val + P256.p256ANat * x.val + P256.p256BNat) % P256.p256P := by
      rw [← ZMod.natCast_eq_natCast_iff']
      simpa [P256.p256Cubic, pow_succ, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
        P256.natCast_p256ANat, P256.p256B] using heq
    simp only [isElemP256Subgroup, isOnShortWeierstrassRaw, P256.encodeSubgroup,
      (decRawPoint Decoder.nat).decode_enc, ShortWeierstrassRaw.toRaw_some, beq_self_eq_true,
      Bool.true_and, decide_eq_true_eq]
    exact ⟨ZMod.val_lt x, ZMod.val_lt y, hmod⟩

/-- Decoding an encoded `P256Subgroup` element recovers it. -/
theorem decodeP256Subgroup_encode (d : Unit) (x : P256Subgroup) :
    decodeP256Subgroup d (P256.encodeSubgroup d x) = some x := by
  cases h : decodeP256Subgroup d (P256.encodeSubgroup d x) with
  | none =>
    simp only [decodeP256Subgroup, isElemP256Subgroup_encode d x, ↓reduceDIte] at h
    split at h <;> cases h
  | some y =>
    exact congrArg some
      (P256.encodeSubgroup_injective d (encode_eq_of_decodeP256Subgroup_eq_some h).symm)

/-- `(decodeP256Subgroup p.1 p.2).isSome = isElemP256Subgroup p`. -/
@[simp] theorem isSome_decodeP256Subgroup_eq_isElemP256Subgroup (p : Unit × List Bool) :
    (decodeP256Subgroup p.1 p.2).isSome = isElemP256Subgroup p := by
  rcases p with ⟨⟨⟩, w⟩
  by_cases h : isElemP256Subgroup ((), w) = true
  · simp only [decodeP256Subgroup, h, ↓reduceDIte]
    split <;> rfl
  · simp [decodeP256Subgroup, h]

/-- NIST P-256 (`P256Subgroup`) packaged as a `Cslib.Crypto.DecodablePrimeOrderGroupFamily`. -/
@[expose] def p256DecodableGroupFamily : Cslib.Crypto.DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := P256.p256GroupFamily
  decode := decodeP256Subgroup
  decode_encode := decodeP256Subgroup_encode
  encode_eq_of_decode_eq_some := encode_eq_of_decodeP256Subgroup_eq_some
  computableInPolyTime_isElem :=
    (computableInPolyTime_isOnShortWeierstrassRaw P256.p256P P256.p256ANat P256.p256BNat).of_enc_eq
      fun p => congrArg encBool (isSome_decodeP256Subgroup_eq_isElemP256Subgroup p)

/-! ### NIST P-256 Four-Chunk Rejection Sampling (`randomScalarP256`) -/

/-- Concrete NIST P-256 four-chunk rejection-sampling scalar derivation from a 128-byte seed
([ConnollyBarnes2026], Section 3.1.1): parses up to four consecutive 32-byte big-endian chunks,
returning the first scalar in `1 .. p256N - 1` or `none` on exhaustion or wrong length. -/
@[expose] def randomScalarP256 (seed : List Byte) : Option (ZMod P256.p256N) :=
  rejectSample4 32 P256.p256N seed

/-- Each 32-byte chunk rejects strictly fewer than `2 ^ 224` values (`< 2 ^ (-32)` per chunk). -/
theorem p256_chunk_rejection_count_lt : 2 ^ 256 - (P256.p256N - 1) < 2 ^ 224 := by decide +kernel

private theorem p256_four_chunk_ratio_lt :
    (((256 ^ 32 - (P256.p256N - 1) : ℕ) : ℝ≥0) / ((256 ^ 32 : ℕ) : ℝ≥0)) ^ 4 <
      ((2 : ℝ≥0) ^ 128)⁻¹ := by
  have hpow : (256 : ℕ) ^ 32 = 2 ^ 256 := by
    rw [show (256 : ℕ) = 8 * 32 from rfl, Nat.pow_mul]
  rw [hpow]
  have h1 := ratio_lt_inv_two_pow (k := 32) (b := 256) (by decide) p256_chunk_rejection_count_lt
  have hpow4 := pow_lt_pow_left₀ h1 zero_le (by decide : 4 ≠ 0)
  simpa only [inv_pow, ← pow_mul, show 32 * 4 = 128 from rfl] using hpow4

/-- Concrete failure-probability bound for P-256 four-chunk rejection sampling
([ConnollyBarnes2026], Section 3.1.1): `Pr[randomScalarP256 = none] < 2 ^ (-128)`. -/
theorem randomScalarP256_failure_prob_lt :
    ((ProbComp.eval (randomScalarP256 <$> sampleFixedBytes 128)) none).toNNReal <
      ((2 : ℝ≥0) ^ 128)⁻¹ := by
  have hfn : randomScalarP256 = rejectSample4 32 P256.p256N := rfl
  have hs : sampleFixedBytes 128 = sampleFixedBytes (4 * 32) :=
    congrArg sampleFixedBytes (by decide : 128 = 4 * 32)
  rw [hfn, hs, rejectSample4_pmf_none p256N_lt_two_pow_256.le]
  exact p256_four_chunk_ratio_lt

/-! ### NIST P-256 `NominalGroup` Adapter -/

/-- Fixed byte-length constants of the NIST P-256 nominal group ([ConnollyBarnes2026],
Section 3.1.1): `Nseed = 128`, `Nelem = 65`, `Nss = 32`. -/
@[expose] def p256Sizes : NominalGroup.Sizes := ⟨128, 65, 32⟩

/-- Serialize the `x`-coordinate of a finite NIST P-256 point as 32 big-endian bytes
([ConnollyBarnes2026], Section 3.1.1), returning `none` for the point at infinity `0`. -/
@[expose] def encodeXCoordP256 (P : P256Point) : Option (List Byte) :=
  ShortWeierstrassSEC1.encodeXCoord 32 P

/-- Strict 65-byte uncompressed SEC 1 decoder into `P256Subgroup`: rejects wrong lengths (including
`[0x00]` and 33-byte compressed encodings), non-canonical coordinates, off-curve points, and the
point at infinity `0`. -/
@[expose] def deserializeP256Element (bs : List Byte) : Option P256Subgroup :=
  deserializeUncompressedSubgroup 32 mem_zmultiples_G_p256 bs

/-- Concrete NIST P-256 `NominalGroup` adapter ([ConnollyBarnes2026], Section 3.1.1;
[ConnollyBarnesGrubbs2026], Section 4.2): acts directly on `P256Subgroup` with
`validElem := (· ≠ 0)`, SEC 1 uncompressed 65-byte wire format, 32-byte big-endian `x`-coordinate
shared secret, and four-chunk 128-byte rejection-sampling `randomScalar`. -/
@[expose] def p256NominalGroup :
    NominalGroup P256Subgroup (ZMod P256.p256N) (List Byte) (List Byte) (List Byte) where
  generator := P256.subgroupGenerator
  serializeElement e := P256.encodeUncompressed e.val
  deserializeElement := deserializeP256Element
  expElem e x := x • e
  randomScalar := randomScalarP256
  sampleSeed := sampleFixedBytes 128
  sampleScalar := sampleNonzeroZMod P256.p256N P256.p256N_prime.one_lt
  elementToSharedSecret e := encodeXCoordP256 e.val
  validScalar x := x ≠ 0
  validElem e := e ≠ 0

/-- `p256NominalGroup` satisfies `NominalGroup.Lawful`. -/
theorem p256NominalGroup_lawful : p256NominalGroup.Lawful :=
  lawful_primeOrderNominalGroup P256.subgroupGenerator_ne_zero
    (fun e he => by
      have hne : e.val ≠ 0 := fun h => he (Subtype.ext h)
      have hdec : ShortWeierstrassSEC1.decodeSEC1 32 (P256.encodeUncompressed e.val) = some e.val :=
        P256.decodeSEC1_encodeUncompressed e.val
      simp only [p256NominalGroup, deserializeP256Element, deserializeUncompressedSubgroup,
        P256.encodeUncompressed_length, hne, ↓reduceIte, beq_self_eq_true, hdec]
      exact ite_eq_right hne)
    (fun _ _ h => deserializeUncompressedSubgroup_ne_zero h) (fun _ _ => rfl) rfl
    (fun _ _ h => rejectSample4_ne_zero h)
    (fun _ he h => he (Subtype.ext ((ShortWeierstrassSEC1.encodeXCoord_eq_none_iff 32 _).mp h)))
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)

/-- `p256NominalGroup` satisfies `NominalGroup.ByteWellFormed p256Sizes`. -/
theorem p256NominalGroup_byteWellFormed : p256NominalGroup.ByteWellFormed p256Sizes where
  length_serializeElement e he := by
    have hne : e.val ≠ 0 := fun h => he (Subtype.ext h)
    simp [p256NominalGroup, p256Sizes, P256.encodeUncompressed_length, hne]
  length_of_deserializeElement_eq_some _ _ h :=
    length_of_deserializeUncompressedSubgroup_eq_some h
  length_of_randomScalar_eq_some _ _ h := length_of_rejectSample4_eq_some h
  length_of_elementToSharedSecret_eq_some _ _ h :=
    ShortWeierstrassSEC1.length_encodeXCoord 32 h

/-- Statistical closeness of `randomScalarP256` on `p256NominalGroup.sampleSeed` to
`some <$> p256NominalGroup.sampleScalar` within `2 ^ (-128)` ([ConnollyBarnes2026],
Section 3.1.1). -/
theorem closeTo_randomScalarP256 :
    CloseTo (ProbComp.eval (p256NominalGroup.randomScalar <$> p256NominalGroup.sampleSeed))
      (ProbComp.eval (some <$> p256NominalGroup.sampleScalar))
      (((2 : ℝ≥0) ^ 128)⁻¹ : ℝ≥0) := by
  have hfn : p256NominalGroup.randomScalar = rejectSample4 32 P256.p256N := rfl
  have hs : p256NominalGroup.sampleSeed = sampleFixedBytes (4 * 32) :=
    congrArg sampleFixedBytes (by decide : 128 = 4 * 32)
  rw [hfn, hs]
  exact closeTo_rejectSample4 (m := 32) (n := P256.p256N) P256.p256N_prime.one_lt
    p256N_lt_two_pow_256.le (le_of_lt p256_four_chunk_ratio_lt)

/-! ### `k = 2` `x`-Coordinate `EncodedGapDH` Bridge over `p256DecodableGroupFamily` -/

/-- NIST P-256 `x`-coordinate shared-secret encoding on `p256DecodableGroupFamily`, lifted
directly from `p256NominalGroup` via `SharedSecretEncoding.ofNominalGroup`. -/
@[expose] def p256SharedSecretEncoding : SharedSecretEncoding p256DecodableGroupFamily :=
  SharedSecretEncoding.ofNominalGroup (fun _ => p256NominalGroup) bytesToBitsBE

/-- Polynomial-time representative lifter for NIST P-256 `x`-coordinates, recovering one affine
point `(x, y) ∈ P256Subgroup` from a 256-bit big-endian `x`-coordinate. -/
@[expose] def p256LiftXCoord : Unit × List Bool → Option (List Bool) :=
  liftXCoordRaw 32 P256.p256P P256.p256ANat P256.p256BNat

/-- `k = 2` `PreimageSpec` for NIST P-256 `x`-coordinate shared-secret encoding over
`p256DecodableGroupFamily` ([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3). -/
@[expose] def p256PreimageSpec : p256SharedSecretEncoding.PreimageSpec :=
  SharedSecretEncoding.PreimageSpec.ofNegPair p256LiftXCoord
    (computableInPolyTime_liftXCoordRaw 32 P256.p256P_prime.pos P256.p256ANat P256.p256BNat)
    (fun _ z w h => by
      have his := isSome_decodeP256Subgroup_eq_isElemP256Subgroup ((), w)
      change (decodeP256Subgroup () w).isSome = true
      rw [his]
      exact liftXCoordRaw_isOnShortWeierstrassRaw h)
    (fun _ P z h =>
      liftXCoordRaw_complete_shortWeierstrass P256.p256P_mod_four P256.p256P_lt_two_pow_256.le
        P256.natCast_p256ANat.symm rfl (inferInstance : P256.p256Curve.IsElliptic) P z h)
    (fun _ Q z h =>
      liftXCoordRaw_sound_shortWeierstrass P256.p256P_lt_two_pow_256.le Q z h)

/-- `p256PreimageSpec` enumerates at most `k = 2` preimages per `x`-coordinate. -/
@[simp, scoped grind =] theorem p256PreimageSpec_maxPreimages :
    p256PreimageSpec.maxPreimages = 2 := rfl

/-- **NIST P-256 `GapCDH → EncodedGapDH` reduction** ([ConnollyBarnesGrubbs2026], PR `#130`
Section 6.1.3): standard `GapCDH` on `p256DecodableGroupFamily` implies `EncodedGapDH` for
32-byte big-endian `x`-coordinate shared-secret extraction. -/
theorem p256EncodedGapDH_of_gapCDH {setup : ℕ → PMF Unit}
    (hGap : p256DecodableGroupFamily.GapCDH setup) :
    EncodedGapDH p256DecodableGroupFamily p256SharedSecretEncoding setup :=
  GapCDH.encodedGapDH hGap p256PreimageSpec

/-! ### Concrete Boundary Witnesses -/

private example :
    p256NominalGroup.deserializeElement [0x00] = none ∧
    p256NominalGroup.deserializeElement (P256.encodeCompressed P256.G) = none ∧
    p256NominalGroup.elementToSharedSecret 0 = none ∧
    p256NominalGroup.randomScalar (List.replicate 128 0x00) = none ∧
    p256NominalGroup.randomScalar
      (List.replicate 96 0x00 ++ (natToFixedBytesBE 32 1).toList) = some 1 ∧
    p256NominalGroup.dhSharedSecret (p256NominalGroup.publicKey 2) 3 =
      p256NominalGroup.dhSharedSecret (p256NominalGroup.publicKey 3) 2 ∧
    p256PreimageSpec.maxPreimages = 2 := by
  have hz : tryScalarChunk P256.p256N (List.replicate 32 0x00) = none := by
    have hos0 : os2ip (List.replicate 32 0x00) = 0 := by decide
    simp only [tryScalarChunk_eq_none_iff, hos0, true_or]
  refine ⟨by decide, ?_, rfl, ?_, ?_, ?_, by grind⟩
  · have hlen : (P256.encodeCompressed P256.G).length ≠ 65 := by
      simp [P256.encodeCompressed, P256.G]
    exact p256NominalGroup_byteWellFormed.deserializeElement_of_length_ne hlen
  · simp only [p256NominalGroup, randomScalarP256, rejectSample4, List.length_replicate,
      beq_self_eq_true, ↓reduceIte, List.take_replicate, List.drop_replicate,
      show min 32 128 = 32 from rfl, show 128 - 32 = 96 from rfl, show min 32 96 = 32 from rfl,
      show 128 - 2 * 32 = 64 from rfl, show min 32 64 = 32 from rfl,
      show 128 - 3 * 32 = 32 from rfl, hz, Option.orElse_none]
  · have hlen : (List.replicate 96 (0x00 : Byte) ++ (natToFixedBytesBE 32 1).toList).length =
        128 := by simp
    have h0 : (List.replicate 96 (0x00 : Byte) ++ (natToFixedBytesBE 32 1).toList).take 32 =
        List.replicate 32 0x00 := by
      rw [List.take_append_of_le_length (by simp)]
      simp
    have h1 : ((List.replicate 96 (0x00 : Byte) ++ (natToFixedBytesBE 32 1).toList).drop 32).take
        32 = List.replicate 32 0x00 := by
      rw [List.drop_append_of_le_length (by simp), List.take_append_of_le_length (by simp)]
      simp
    have h2 : ((List.replicate 96 (0x00 : Byte) ++ (natToFixedBytesBE 32 1).toList).drop 64).take
        32 = List.replicate 32 0x00 := by
      rw [List.drop_append_of_le_length (by simp), List.take_append_of_le_length (by simp)]
      simp
    have h3 : (List.replicate 96 (0x00 : Byte) ++ (natToFixedBytesBE 32 1).toList).drop 96 =
        (natToFixedBytesBE 32 1).toList := by
      rw [List.drop_append_of_le_length (by simp)]
      simp
    have hos1 : os2ip (natToFixedBytesBE 32 1).toList = 1 := by
      rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt (by decide : 1 < 256 ^ 32)]
    simp only [p256NominalGroup, randomScalarP256, rejectSample4, hlen, beq_self_eq_true,
      ↓reduceIte, h0, h1, h2, h3, hz, Option.orElse_none]
    simp only [tryScalarChunk, hos1, Nat.zero_lt_one, P256.p256N_prime.one_lt, and_self, ↓reduceIte,
      Nat.cast_one]
  · have h2 : p256NominalGroup.validScalar 2 := by
      intro h
      exact absurd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff 2 _).mp h)) (by decide)
    have h3 : p256NominalGroup.validScalar 3 := by
      intro h
      exact absurd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff 3 _).mp h)) (by decide)
    exact p256NominalGroup_lawful.dhSharedSecret_publicKey_comm h2 h3

end Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete
