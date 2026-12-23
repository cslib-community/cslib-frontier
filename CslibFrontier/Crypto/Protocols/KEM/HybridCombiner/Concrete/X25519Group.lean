/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString.Uniform
public import CslibFrontier.Crypto.Primitives.Curves.Ristretto255
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.EncodedGapDH
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.SharedSeed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Concrete X25519 `NominalGroup` Adapter and Montgomery `u`-Coordinate `EncodedGapDH` Bridge

This module instantiates the CFRG Hybrid KEM nominal-group interface (`NominalGroup`,
`NominalGroup.Lawful`, `NominalGroup.ByteWellFormed`, `RandomScalarDistEq`) for X25519 and bridges
the Curve25519 prime-order subgroup (`ristretto255DecodableGroupFamily`, isomorphic to
`Ed25519.Ed25519Subgroup` via `Ristretto255.ed25519SubgroupEquivRistretto`) to `EncodedGapDH`
under the genuine 2-to-1 X25519 Montgomery `u`-coordinate shared-secret encoding, matching
[ConnollyBarnes2026], Section 3.1.2, [ConnollyBarnesGrubbs2026], PR `#130` Sections 4.2, 6.1.3,
and 6.4.1, and [LangleyHamburgTurner2016], Sections 4.1, 5, and 6.1:

* **Concrete `NominalGroup` (`x25519NominalGroup`)**: `Nseed = 32`, `Nelem = 32`, `Nss = 32`
  (`x25519Sizes`), wrapping `Curve25519.x25519` directly with
  `sampleSeed := FixedBytes.sampleList 32`, `sampleScalar := FixedBytes.sample 32`, explicit
  all-zero shared-secret rejection via `Curve25519.allZero32` (PR `#130` Section 4.2),
  unconditional commutativity via `Curve25519.montgomeryLadder_comm_all`, honest non-degeneracy via
  `Ed25519.x25519_dh_ne_allZero`, and exact zero-error `RandomScalarDistEq`.
* **Genuine Montgomery `u`-coordinate encoding (`x25519SubgroupSharedSecretEncoding`)**:
  maps each prime-order subgroup element `x : RistrettoPoint` to its Curve25519 Montgomery
  `u`-coordinate `x25519SubgroupUCoord x`, serializes via `Curve25519.encodeUCoordinate`, rejects
  `Curve25519.allZero32`, and encodes the 32-byte shared secret with `bytesToBitsBE`. Proves exact
  agreement with `x25519NominalGroup.dhSharedSecret` on all prime-order subgroup elements
  (`x25519NominalGroup_dhSharedSecret_eq_subgroupEncoding`) and honest public keys
  (`x25519NominalGroup_dhSharedSecret_publicKey_eq_subgroupEncoding`).
* **Polynomial-time `k = 2` `EncodedGapDH` bridge (`x25519SubgroupPreimageSpec`)**: parses a
  256-bit `bytesToBitsBE` X25519 shared secret into `u ∈ (0, p25519 - 1)`, maps
  `y = (u - 1) / (u + 1)` onto `edwards25519`, extracts a square root `x` via
  `Ristretto255.sqrtRatioM1Nat`, verifies prime-order subgroup membership via
  `Ristretto255.encodeAffineIfSubgroup`, instantiates `SharedSecretEncoding.PreimageSpec.ofNegPair`
  (`maxPreimages = 2`), and derives `x25519SubgroupEncodedGapDH_of_gapCDH`.

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519Sizes`: fixed byte-length record
  `⟨32, 32, 32⟩` ([ConnollyBarnes2026], Section 3.1.2).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519NominalGroup`: concrete X25519
  `NominalGroup` adapter wrapping `Cslib.Crypto.Curve25519.x25519` with explicit all-zero
  rejection ([ConnollyBarnesGrubbs2026], PR `#130` Section 4.2).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519SubgroupUCoord`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519SubgroupSharedSecretEncoding`:
  genuine 2-to-1 Curve25519 Montgomery `u`-coordinate extraction and zero-rejecting
  `SharedSecretEncoding` over `Cslib.Crypto.ristretto255DecodableGroupFamily`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.parseBytesBEBitsToNatLE`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519LiftUCoord`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519SubgroupPreimageSpec`: polynomial-time
  Montgomery `u`-coordinate lifter and `k = 2` `PreimageSpec` over
  `Cslib.Crypto.ristretto255DecodableGroupFamily`.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519NominalGroup_lawful`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519NominalGroup_byteWellFormed`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519NominalGroup_randomScalarDistEq`:
  algebraic lawfulness, fixed byte lengths, and exact zero-error `RandomScalarDistEq`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519NominalGroup_elementToSharedSecret_iff`:
  Kummer-line wire characterization of `elementToSharedSecret` with all-zero rejection.
* `x25519NominalGroup_dhSharedSecret_eq_subgroupEncoding`,
  `x25519NominalGroup_dhSharedSecret_publicKey_eq_subgroupEncoding`: exact bridge between
  `x25519NominalGroup.dhSharedSecret` and `x25519SubgroupSharedSecretEncoding` (in namespace
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete`).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.computableInPolyTime_x25519LiftUCoord`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519SubgroupPreimageSpec_maxPreimages`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519SubgroupEncodedGapDH_of_gapCDH`:
  polynomial-time `u`-coordinate lift certificate and lossless `k = 2` reduction from
  `Cslib.Crypto.ristretto255DecodableGroupFamily.GapCDH` to `EncodedGapDH`.

## References

* [D. Connolly, R. Barnes, *Concrete Hybrid PQ/T Key Encapsulation Mechanisms*][ConnollyBarnes2026],
  Section 3.1.2.
* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], PR `#130` Sections 4.2, 6.1.3, and 6.4.1.
* [A. Langley, M. Hamburg and S. Turner, *Elliptic Curves for Security*, RFC 7748,
  January 2016][LangleyHamburgTurner2016], Sections 4.1, 5, and 6.1.
* [H. de Valence, J. Grigg, M. Hamburg, I. Lovecruft, G. Tankersley and F. Valsorda,
  *The ristretto255 and decaf448 Groups*, RFC 9496,
  December 2023][deValenceGriggTankersleyValsorda2023], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete

open Cslib Cslib.Crypto Cslib.Crypto.Curve25519 Cslib.Crypto.Ed25519 Cslib.Crypto.Ristretto255
open Probability Turing.MultiTapeTM WeierstrassCurve

/-! ### Concrete X25519 `NominalGroup` Adapter -/

/-- Fixed byte-length constants of the X25519 nominal group ([ConnollyBarnes2026], Section 3.1.2):
`Nseed = 32`, `Nelem = 32`, `Nss = 32`. -/
@[expose] def x25519Sizes : NominalGroup.Sizes := ⟨32, 32, 32⟩

/-- The canonical X25519 basepoint encoding `x25519Base` has length `32` bytes. -/
theorem length_x25519Base : x25519Base.length = 32 :=
  length_encodeUCoordinate basePointU

/-- Concrete X25519 `NominalGroup` adapter ([ConnollyBarnes2026], Section 3.1.2;
[ConnollyBarnesGrubbs2026], PR `#130` Section 4.2; [LangleyHamburgTurner2016], Section 5):
accepts every 32-byte wire element, performs RFC 7748 clamping inside `x25519`, derives scalars
directly from 32-byte seeds, and explicitly rejects `allZero32` in `elementToSharedSecret`. -/
@[expose] def x25519NominalGroup :
    NominalGroup (FixedBytes 32) (FixedBytes 32) (List Byte) (List Byte) (List Byte) where
  generator := FixedBytes.ofListExact x25519Base length_x25519Base
  serializeElement e := e.toList
  deserializeElement bs := if h : bs.length = 32 then some (FixedBytes.ofListExact bs h) else none
  expElem e x := FixedBytes.ofListExact (x25519 x.toList e.toList) (length_x25519 _ _)
  randomScalar seed := if h : seed.length = 32 then some (FixedBytes.ofListExact seed h) else none
  sampleSeed := FixedBytes.sampleList 32
  sampleScalar := FixedBytes.sample 32
  elementToSharedSecret e := if e.toList == allZero32 then none else some e.toList
  validScalar _ := True

/-- `x25519NominalGroup.publicKey` coincides with RFC 7748 `x25519KeyGen`. -/
@[simp, scoped grind =] theorem x25519NominalGroup_publicKey (dk : FixedBytes 32) :
    x25519NominalGroup.publicKey dk = x25519KeyGen dk.toList := by
  dsimp only [NominalGroup.publicKey, x25519NominalGroup, x25519KeyGen]
  rw [FixedBytes.toList_ofListExact, FixedBytes.toList_ofListExact]

/-- Unconditional commutativity of `x25519NominalGroup.expElem` on every 32-byte element (both
curve and quadratic twist). -/
theorem x25519NominalGroup_expElem_comm (e x y : FixedBytes 32) :
    x25519NominalGroup.expElem (x25519NominalGroup.expElem e x) y =
      x25519NominalGroup.expElem (x25519NominalGroup.expElem e y) x := by
  apply FixedBytes.toList_injective
  dsimp only [x25519NominalGroup]
  rw [FixedBytes.toList_ofListExact, FixedBytes.toList_ofListExact,
    FixedBytes.toList_ofListExact, FixedBytes.toList_ofListExact]
  simp only [x25519, decodeUCoordinate_encodeUCoordinate, montgomeryLadder_mod_u,
    montgomeryLadder_comm_all]

/-- `x25519NominalGroup` satisfies `NominalGroup.Lawful`. -/
theorem x25519NominalGroup_lawful : x25519NominalGroup.Lawful where
  deserialize_serialize e _ := by
    simp only [x25519NominalGroup, FixedBytes.length_toList, ↓reduceDIte, Option.some.injEq]
    exact FixedBytes.toList_injective (FixedBytes.toList_ofListExact _ _)
  deserializeElement_valid _ _ _ := trivial
  expElem_generator_valid _ _ := trivial
  sampleScalar_valid _ _ := trivial
  randomScalar_valid _ _ _ := trivial
  expElem_comm x y _ _ := x25519NominalGroup_expElem_comm _ x y
  elementToSharedSecret_dh_isSome x y _ _ := by
    have hne : x25519 y.toList (x25519KeyGen x.toList) ≠ allZero32 :=
      x25519_dh_ne_allZero y.toList x.toList
    have hbeq : (x25519 y.toList (x25519KeyGen x.toList) == allZero32) = false :=
      beq_eq_false_iff_ne.mpr hne
    dsimp only [x25519NominalGroup]
    rw [FixedBytes.toList_ofListExact, FixedBytes.toList_ofListExact,
      FixedBytes.toList_ofListExact]
    change (if (x25519 y.toList (x25519KeyGen x.toList) == allZero32) = true then none
      else some (x25519 y.toList (x25519KeyGen x.toList))).isSome = true
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]

/-- `x25519NominalGroup` satisfies `NominalGroup.ByteWellFormed x25519Sizes`. -/
theorem x25519NominalGroup_byteWellFormed : x25519NominalGroup.ByteWellFormed x25519Sizes where
  length_serializeElement e _ := FixedBytes.length_toList e
  length_of_deserializeElement_eq_some bs _ h := by
    dsimp only [x25519NominalGroup] at h
    split_ifs at h with hlen
    exact hlen
  length_of_randomScalar_eq_some seed _ h := by
    dsimp only [x25519NominalGroup] at h
    split_ifs at h with hlen
    exact hlen
  length_of_elementToSharedSecret_eq_some e ss h := by
    dsimp only [x25519NominalGroup] at h
    split_ifs at h
    cases h
    exact FixedBytes.length_toList e

/-- Exact zero-error `RandomScalarDistEq` for `x25519NominalGroup` on
`x25519NominalGroup.sampleSeed` ([ConnollyBarnes2026], Section 3.1.2;
[ConnollyBarnesGrubbs2026], PR `#130` Section 6.4.1). -/
theorem x25519NominalGroup_randomScalarDistEq :
    RandomScalarDistEq x25519NominalGroup x25519NominalGroup.sampleSeed := by
  simp only [RandomScalarDistEq, x25519NominalGroup, FixedBytes.sampleList, ProbComp.eval_map,
    PMF.map_comp]
  congr 1
  funext b
  simp only [Function.comp_apply, FixedBytes.length_toList, ↓reduceDIte, Option.some.injEq]
  exact FixedBytes.toList_injective (FixedBytes.toList_ofListExact _ _)

/-- Exact Kummer-line wire characterization of `x25519NominalGroup.elementToSharedSecret`:
a 32-byte element maps to `some ss` iff its bytes equal `ss` and `ss ≠ allZero32`. -/
theorem x25519NominalGroup_elementToSharedSecret_iff (e : FixedBytes 32) (ss : List Byte) :
    x25519NominalGroup.elementToSharedSecret e = some ss ↔ e.toList = ss ∧ ss ≠ allZero32 := by
  dsimp only [x25519NominalGroup]
  by_cases h0 : e.toList = allZero32
  · simp [h0, eq_comm]
  · have hbf : (e.toList == allZero32) = false := beq_eq_false_iff_ne.mpr h0
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    exact ⟨fun h => ⟨h, h ▸ h0⟩, fun h => h.1⟩

/-! ### Genuine X25519 Montgomery `u`-Coordinate `SharedSecretEncoding` and Bridge -/

/-- The Curve25519 Montgomery `u`-coordinate associated to a prime-order subgroup element
`x : RistrettoPoint` via the canonical isomorphism `ed25519SubgroupEquivRistretto`. -/
@[expose] noncomputable def x25519SubgroupUCoord (x : RistrettoPoint) : Fp25519 :=
  uCoord (toWeierstrass (ed25519SubgroupEquivRistretto.symm x).val)

/-- `x25519SubgroupUCoord 0 = 0`. -/
@[simp, scoped grind =] theorem x25519SubgroupUCoord_zero :
    x25519SubgroupUCoord 0 = 0 := by
  change uCoord (toWeierstrassAddEquiv (ed25519SubgroupEquivRistretto.symm 0).val) = 0
  rw [map_zero, ZeroMemClass.coe_zero, map_zero, uCoord_zero]

/-- `x25519SubgroupUCoord` sends `Ristretto255.generator` to `Curve25519.basePointU = 9`. -/
@[simp, scoped grind =] theorem x25519SubgroupUCoord_generator :
    x25519SubgroupUCoord Ristretto255.generator = (basePointU : Fp25519) := by
  have hsymm : ed25519SubgroupEquivRistretto.symm Ristretto255.generator =
      ⟨Ed25519.basePoint, AddSubgroup.mem_zmultiples _⟩ := by
    rw [← ed25519SubgroupEquivRistretto_basePoint, AddEquiv.symm_apply_apply]
  change uCoord (toWeierstrassAddEquiv (ed25519SubgroupEquivRistretto.symm _).val) = _
  rw [hsymm, toWeierstrass_basePoint, basePointWeierstrass, uCoord_some]

/-- Negation on `RistrettoPoint` preserves `x25519SubgroupUCoord` (the 2-to-1 Kummer line). -/
@[simp, scoped grind =] theorem x25519SubgroupUCoord_neg (x : RistrettoPoint) :
    x25519SubgroupUCoord (-x) = x25519SubgroupUCoord x := by
  change uCoord (toWeierstrassAddEquiv (ed25519SubgroupEquivRistretto.symm (-x)).val) =
    uCoord (toWeierstrassAddEquiv (ed25519SubgroupEquivRistretto.symm x).val)
  rw [map_neg, AddSubgroup.coe_neg, map_neg, uCoord_neg]

/-- On `RistrettoPoint`, `x25519SubgroupUCoord x = 0` iff `x = 0`. -/
@[simp, scoped grind =] theorem x25519SubgroupUCoord_eq_zero_iff (x : RistrettoPoint) :
    x25519SubgroupUCoord x = 0 ↔ x = 0 := by
  rw [x25519SubgroupUCoord, Ristretto255.uCoord_toWeierstrass_eq_zero_iff,
    AddEquiv.apply_symm_apply]

/-- Genuine X25519 Montgomery `u`-coordinate `SharedSecretEncoding` on
`ristretto255DecodableGroupFamily` ([ConnollyBarnes2026], Section 3.1.2;
[ConnollyBarnesGrubbs2026], PR `#130` Sections 4.2 and 6.1.3): serializes `x25519SubgroupUCoord x`
via `Curve25519.encodeUCoordinate`, rejects `Curve25519.allZero32`, and converts the 32-byte shared
secret to 256 bits via `bytesToBitsBE`. -/
@[expose] noncomputable def x25519SubgroupSharedSecretEncoding :
    SharedSecretEncoding ristretto255DecodableGroupFamily where
  toSharedSecret _ x :=
    let ss := encodeUCoordinate (x25519SubgroupUCoord x).val
    if ss == allZero32 then none else some (bytesToBitsBE ss)

/-- `x25519SubgroupSharedSecretEncoding` rejects the identity element `0`. -/
@[simp, scoped grind =] theorem x25519SubgroupSharedSecretEncoding_zero :
    x25519SubgroupSharedSecretEncoding.toSharedSecret () (0 : RistrettoPoint) = none := by
  have hall : encodeUCoordinate 0 = allZero32 := (encodeUCoordinate_eq_allZero32_iff 0).mpr rfl
  simp [x25519SubgroupSharedSecretEncoding, hall]

/-- On every non-identity `x : RistrettoPoint`, `x25519SubgroupSharedSecretEncoding` returns
`some (bytesToBitsBE (encodeUCoordinate (x25519SubgroupUCoord x).val))`. -/
theorem x25519SubgroupSharedSecretEncoding_of_ne_zero {x : RistrettoPoint} (hx : x ≠ 0) :
    x25519SubgroupSharedSecretEncoding.toSharedSecret () x =
      some (bytesToBitsBE (encodeUCoordinate (x25519SubgroupUCoord x).val)) := by
  have hu : x25519SubgroupUCoord x ≠ 0 := mt (x25519SubgroupUCoord_eq_zero_iff x).mp hx
  have hne : encodeUCoordinate (x25519SubgroupUCoord x).val ≠ allZero32 := by
    rw [ne_eq, encodeUCoordinate_eq_allZero32_iff, Nat.mod_eq_of_lt (ZMod.val_lt _),
      ZMod.val_eq_zero]
    exact hu
  have hbf : (encodeUCoordinate (x25519SubgroupUCoord x).val == allZero32) = false :=
    beq_eq_false_iff_ne.mpr hne
  simp only [x25519SubgroupSharedSecretEncoding, hbf, Bool.false_eq_true, ↓reduceIte]

/-- `x25519SubgroupSharedSecretEncoding` is invariant under group negation `x ↦ -x`. -/
@[simp, scoped grind =] theorem x25519SubgroupSharedSecretEncoding_neg (x : RistrettoPoint) :
    x25519SubgroupSharedSecretEncoding.toSharedSecret () (-x) =
      x25519SubgroupSharedSecretEncoding.toSharedSecret () x := by
  simp only [x25519SubgroupSharedSecretEncoding, x25519SubgroupUCoord_neg]

private theorem x25519_encodeUCoord_subgroup (x : RistrettoPoint) (sk : FixedBytes 32) :
    x25519 sk.toList (encodeUCoordinate (x25519SubgroupUCoord x).val) =
      encodeUCoordinate
        (x25519SubgroupUCoord ((decodeScalar25519 sk.toList : ZMod ell25519) • x)).val := by
  set k := decodeScalar25519 sk.toList
  have hk_lt : k < 2 ^ 255 := clampScalar_lt_two_pow_255 _
  set P := ed25519SubgroupEquivRistretto.symm x
  have hml : montgomeryLadder k (uCoord (toWeierstrass P.val)).val =
      (uCoord (k • toWeierstrass P.val)).val := by
    have h := congrArg ZMod.val (montgomeryLadder_eq_uCoord (toWeierstrass P.val) k)
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (montgomeryLadder_lt _ _),
      Nat.mod_eq_of_lt hk_lt] at h
  have hsmul : k • toWeierstrass P.val =
      toWeierstrass (ed25519SubgroupEquivRistretto.symm ((k : ZMod ell25519) • x)).val := by
    change k • toWeierstrassAddEquiv P.val =
      toWeierstrassAddEquiv (ed25519SubgroupEquivRistretto.symm ((k : ZMod ell25519) • x)).val
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, AddSubgroup.coe_nsmul, map_nsmul]
  simp only [x25519, decodeUCoordinate_encodeUCoordinate, Nat.mod_eq_of_lt (ZMod.val_lt _),
    x25519SubgroupUCoord]
  rw [hml, hsmul]

/-- **Exact bridge between `x25519NominalGroup.dhSharedSecret` and
`x25519SubgroupSharedSecretEncoding`**: on the RFC 7748 wire encoding of any prime-order subgroup
element `x : RistrettoPoint` and any 32-byte secret key `sk`, `x25519NominalGroup.dhSharedSecret`
followed by `bytesToBitsBE` agrees identically with
`x25519SubgroupSharedSecretEncoding.toSharedSecret ()` applied to
`(decodeScalar25519 sk.toList : ZMod ell25519) • x`. -/
theorem x25519NominalGroup_dhSharedSecret_eq_subgroupEncoding
    (x : RistrettoPoint) (sk : FixedBytes 32) :
    (x25519NominalGroup.dhSharedSecret (encodeUCoordinate (x25519SubgroupUCoord x).val) sk).map
        bytesToBitsBE =
      x25519SubgroupSharedSecretEncoding.toSharedSecret ()
        ((decodeScalar25519 sk.toList : ZMod ell25519) • x) := by
  have hlen : (encodeUCoordinate (x25519SubgroupUCoord x).val).length = 32 :=
    length_encodeUCoordinate _
  simp only [NominalGroup.dhSharedSecret, NominalGroup.expToElem, x25519NominalGroup, hlen,
    ↓reduceDIte, Option.map_some, Option.bind_some, FixedBytes.toList_ofListExact,
    x25519_encodeUCoord_subgroup, x25519SubgroupSharedSecretEncoding]
  split_ifs <;> rfl

/-- **Honest key-exchange bridge to `x25519SubgroupSharedSecretEncoding`**: for any two 32-byte
secret keys `sk₁, sk₂`, `x25519NominalGroup.dhSharedSecret (x25519NominalGroup.publicKey sk₁) sk₂`
serialized via `bytesToBitsBE` coincides with `x25519SubgroupSharedSecretEncoding` on
`((decodeScalar25519 sk₂.toList : ZMod ell25519) * (decodeScalar25519 sk₁.toList : ZMod ell25519))`
acting on `Ristretto255.generator`. -/
theorem x25519NominalGroup_dhSharedSecret_publicKey_eq_subgroupEncoding
    (sk₁ sk₂ : FixedBytes 32) :
    (x25519NominalGroup.dhSharedSecret (x25519NominalGroup.publicKey sk₁) sk₂).map bytesToBitsBE =
      x25519SubgroupSharedSecretEncoding.toSharedSecret ()
        (((decodeScalar25519 sk₂.toList : ZMod ell25519) *
          (decodeScalar25519 sk₁.toList : ZMod ell25519)) • Ristretto255.generator) := by
  have hpk : x25519NominalGroup.publicKey sk₁ =
      encodeUCoordinate
        (x25519SubgroupUCoord ((decodeScalar25519 sk₁.toList : ZMod ell25519) •
          Ristretto255.generator)).val := by
    rw [x25519NominalGroup_publicKey, x25519KeyGen, ← x25519_encodeUCoord_subgroup]
    have hbase :
        encodeUCoordinate (x25519SubgroupUCoord Ristretto255.generator).val = x25519Base := by
      rw [x25519SubgroupUCoord_generator, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by decide : basePointU < p25519), x25519Base]
    rw [hbase]
  rw [hpk, x25519NominalGroup_dhSharedSecret_eq_subgroupEncoding, mul_smul]

/-! ### Polynomial-Time Montgomery `u`-Coordinate Lifter and `k = 2` `EncodedGapDH` Bridge -/

/-- Parse `k` consecutive 8-bit big-endian byte chunks in little-endian byte order into a natural
number, inverting `bytesToBitsBE ∘ natToBytesLE k`. -/
@[expose] def parseBytesBEBitsToNatLE : ℕ → List Bool → ℕ
  | 0, _ => 0
  | k + 1, z => Cslib.BitString.binaryValue (z.take 8) + 256 * parseBytesBEBitsToNatLE k (z.drop 8)

private theorem parseBytesBEBitsToNatLE_bytesToBitsBE (bs : List Byte) :
    parseBytesBEBitsToNatLE bs.length (bytesToBitsBE bs) = bytesToNatLE bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have h8 : (byteBitsBE b).length = 8 := Cslib.BitString.length_binaryWord b.isLt
    simp only [List.length_cons, bytesToBitsBE, parseBytesBEBitsToNatLE,
      List.take_left' h8, List.drop_left' h8, ih, bytesToNatLE_cons]
    simp only [byteBitsBE, Cslib.BitString.binaryValue_binaryWord]

private theorem bytesToBitsBE_natToBytesLE_parseBytesBEBitsToNatLE :
    ∀ (k : ℕ) (z : List Bool), z.length = 8 * k →
      bytesToBitsBE (natToBytesLE k (parseBytesBEBitsToNatLE k z)) = z
  | 0, z, hz => by
    have hnil : z = [] := List.length_eq_zero_iff.mp hz
    subst hnil
    rfl
  | k + 1, z, hz => by
    have htake_len : (z.take 8).length = 8 := by simp; omega
    have hdrop_len : (z.drop 8).length = 8 * k := by simp; omega
    have hb : Cslib.BitString.binaryValue (z.take 8) < 256 := by
      have := Cslib.BitString.binaryValue_lt_two_pow (z.take 8)
      rwa [htake_len] at this
    set b := Cslib.BitString.binaryValue (z.take 8)
    set t := parseBytesBEBitsToNatLE k (z.drop 8)
    have hmod : (b + 256 * t) % 256 = b := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have hdiv : (b + 256 * t) / 256 = t := by
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt hb, Nat.zero_add]
    have hbyte : byteBitsBE ⟨b, hb⟩ = z.take 8 :=
      Cslib.BitString.binaryValue_injective_of_length_eq
        (by rw [byteBitsBE, Cslib.BitString.length_binaryWord hb, htake_len])
        (by rw [byteBitsBE, Cslib.BitString.binaryValue_binaryWord])
    simp only [parseBytesBEBitsToNatLE, natToBytesLE, bytesToBitsBE]
    change byteBitsBE ⟨(b + 256 * t) % 256, _⟩ ++
        bytesToBitsBE (natToBytesLE k ((b + 256 * t) / 256)) = z
    rw [show (⟨(b + 256 * t) % 256, Nat.mod_lt _ (by decide)⟩ : Byte) = ⟨b, hb⟩ from Fin.ext hmod,
      hdiv, hbyte, bytesToBitsBE_natToBytesLE_parseBytesBEBitsToNatLE k (z.drop 8) hdrop_len,
      List.take_append_drop]

private theorem bytesToBitsBE_encodeUCoordinate_eq_iff (u : ℕ) (z : List Bool) :
    bytesToBitsBE (encodeUCoordinate u) = z ↔
      z.length = 256 ∧ parseBytesBEBitsToNatLE 32 z = u % p25519 := by
  have hlt : u % p25519 < 256 ^ 32 :=
    lt_trans (Nat.mod_lt u p25519_pos) (by decide : p25519 < 256 ^ 32)
  constructor
  · rintro rfl
    refine ⟨by rw [length_bytesToBitsBE, length_encodeUCoordinate], ?_⟩
    have hlen : (encodeUCoordinate u).length = 32 := length_encodeUCoordinate u
    rw [← hlen, parseBytesBEBitsToNatLE_bytesToBitsBE, encodeUCoordinate,
      bytesToNatLE_natToBytesLE, Nat.mod_eq_of_lt hlt]
  · rintro ⟨hzlen, hval⟩
    rw [encodeUCoordinate, ← hval]
    exact bytesToBitsBE_natToBytesLE_parseBytesBEBitsToNatLE 32 z hzlen

private theorem computableInPolyTime_parseBytesBEBitsToNatLE :
    ∀ k : ℕ, ComputableInPolyTime (parseBytesBEBitsToNatLE k) encBits encNat
  | 0 => ComputableInPolyTime.const 0
  | k + 1 => by
    have htake : ComputableInPolyTime (fun z : List Bool => z.take 8) encBits encBits :=
      ComputableInPolyTime.bitsTakeWithInput .id' (.const (encOut := encUnary) 8)
    have hdrop : ComputableInPolyTime (fun z : List Bool => z.drop 8) encBits encBits :=
      ComputableInPolyTime.bitsDropWithInput .id' (.const (encOut := encUnary) 8)
    have hb : ComputableInPolyTime
        (fun z : List Bool => Cslib.BitString.binaryValue (z.take 8)) encBits encNat :=
      ComputableInPolyTime.bitsBinaryValue.comp htake
    have ht : ComputableInPolyTime
        (fun z : List Bool => parseBytesBEBitsToNatLE k (z.drop 8)) encBits encNat :=
      (computableInPolyTime_parseBytesBEBitsToNatLE k).comp hdrop
    have _ : ComputableInPolyTime (fun _ : List Bool => (256 : ℕ)) encBits encNat := .const 256
    have _ := hb
    have _ := ht
    exact (by realize_ppt : ComputableInPolyTime
      (fun z : List Bool =>
        Cslib.BitString.binaryValue (z.take 8) + 256 * parseBytesBEBitsToNatLE k (z.drop 8))
      encBits encNat).of_enc_eq fun _ => rfl

/-- Polynomial-time representative lifter for X25519 Montgomery `u`-coordinates: given a 256-bit
`bytesToBitsBE` encoding of a nonzero canonical `u ∈ (0, p25519 - 1)`, maps
`y = (u - 1) / (u + 1) mod p25519`, extracts a candidate `x` via `Ristretto255.sqrtRatioM1Nat`,
verifies prime-order subgroup membership via `Ristretto255.encodeAffineIfSubgroup`, and returns
`some (Ristretto255.encodeBits Q)`. -/
@[expose] def x25519LiftUCoord (q : Unit × List Bool) : Option (List Bool) :=
  let z := q.2
  if z.length == 256 then
    let u := parseBytesBEBitsToNatLE 32 z
    if decide (0 < u) && decide (u < p25519 - 1) then
      let yNat := fpMul (fpSub u 1) (fpInv (fpAdd u 1))
      let ySq := fpSq yNat
      let sr := sqrtRatioM1Nat (fpSub ySq 1) (fpAdd (fpMul d25519Nat ySq) 1)
      if sr.1 then
        encodeAffineIfSubgroup (sr.2, yNat)
      else none
    else none
  else none

private theorem x25519LiftUCoord_eq_ite (q : Unit × List Bool) :
    let u := parseBytesBEBitsToNatLE 32 q.2
    let yNat := fpMul (fpSub u 1) (fpInv (fpAdd u 1))
    let ySq := fpSq yNat
    let sr := sqrtRatioM1Nat (fpSub ySq 1) (fpAdd (fpMul d25519Nat ySq) 1)
    x25519LiftUCoord q =
      if (q.2.length == 256) && decide (0 < u) && decide (u < p25519 - 1) && sr.1 then
        encodeAffineIfSubgroup (sr.2, yNat)
      else none := by
  intro u yNat ySq sr
  dsimp only [x25519LiftUCoord]
  change (if (q.2.length == 256) = true then
      if (decide (0 < u) && decide (u < p25519 - 1)) = true then
        if sr.1 = true then encodeAffineIfSubgroup (sr.2, yNat) else none
      else none
    else none) = _
  split_ifs <;> grind

private theorem pt_mod_ops (m : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 + p.2) % m) (encProd encNat encNat) encNat ∧
    ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 % m + m - p.2 % m) % m)
      (encProd encNat encNat) encNat ∧
    ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 * p.2) % m) (encProd encNat encNat) encNat := by
  have _ : ComputableInPolyTime (fun _ : ℕ × ℕ => m) (encProd encNat encNat) encNat := .const m
  exact ⟨by realize_ppt, by realize_ppt, by realize_ppt⟩

private theorem polyTime_x25519LiftUCoord_aux
    (uFn : Unit × List Bool → ℕ)
    (sr : ℕ → ℕ → Bool × ℕ) (enc : ℕ × ℕ → Option (List Bool))
    (p d : ℕ) (hp : 0 < p)
    (hu : ComputableInPolyTime uFn (encProd encUnit encBits) encNat)
    (hsr_fn : ComputableInPolyTime (fun q : ℕ × ℕ => sr q.1 q.2)
      (encProd encNat encNat) (encProd encBool encNat))
    (henc_fn : ComputableInPolyTime enc (encProd encNat encNat) (encSilentOption encBits)) :
    ComputableInPolyTime
      (fun q : Unit × List Bool =>
        let u := uFn q
        let yNat := ((u % p + p - 1 % p) % p * Nat.powMod ((u + 1) % p) (p - 2) p) % p
        let ySq := (yNat * yNat) % p
        let s := sr ((ySq % p + p - 1 % p) % p) (((d * ySq) % p + 1) % p)
        if (q.2.length == 256) && decide (0 < u) && decide (u < p - 1) && s.1 then
          enc (s.2, yNat)
        else none)
      (encProd encUnit encBits) (encSilentOption encBits) := by
  obtain ⟨hmodAdd, hmodSub, hmodMul⟩ := pt_mod_ops p
  let add1Fn : Unit × List Bool → ℕ := fun q => (uFn q + 1) % p
  let sub1Fn : Unit × List Bool → ℕ := fun q => (uFn q % p + p - 1 % p) % p
  let invFn : Unit × List Bool → ℕ := fun q => Nat.powMod (add1Fn q) (p - 2) p
  let yFn : Unit × List Bool → ℕ := fun q => (sub1Fn q * invFn q) % p
  let ySqFn : Unit × List Bool → ℕ := fun q => (yFn q * yFn q) % p
  let numFn : Unit × List Bool → ℕ := fun q => (ySqFn q % p + p - 1 % p) % p
  let denFn : Unit × List Bool → ℕ := fun q => ((d * ySqFn q) % p + 1) % p
  let srFn : Unit × List Bool → Bool × ℕ := fun q => sr (numFn q) (denFn q)
  have hadd1 : ComputableInPolyTime add1Fn (encProd encUnit encBits) encNat :=
    hmodAdd.comp (hu.prod (.const 1))
  have hsub1 : ComputableInPolyTime sub1Fn (encProd encUnit encBits) encNat :=
    hmodSub.comp (hu.prod (.const 1))
  have hinv : ComputableInPolyTime invFn (encProd encUnit encBits) encNat :=
    (ComputableInPolyTime.binary_powMod hadd1 (.const (p - 2)) (.const p)
      fun _ => hp).of_enc_eq fun q => congrArg encNat (by simp [invFn, Nat.powMod_def])
  have hy : ComputableInPolyTime yFn (encProd encUnit encBits) encNat :=
    hmodMul.comp (hsub1.prod hinv)
  have hySq : ComputableInPolyTime ySqFn (encProd encUnit encBits) encNat :=
    hmodMul.comp (hy.prod hy)
  have hnum : ComputableInPolyTime numFn (encProd encUnit encBits) encNat :=
    hmodSub.comp (hySq.prod (.const 1))
  have hdMul : ComputableInPolyTime (fun q => (d * ySqFn q) % p)
      (encProd encUnit encBits) encNat :=
    hmodMul.comp ((ComputableInPolyTime.const d).prod hySq)
  have hden : ComputableInPolyTime denFn (encProd encUnit encBits) encNat :=
    hmodAdd.comp (hdMul.prod (.const 1))
  have hsr : ComputableInPolyTime srFn (encProd encUnit encBits) (encProd encBool encNat) :=
    hsr_fn.comp (hnum.prod hden)
  have hsr1 : ComputableInPolyTime (fun q => (srFn q).1) (encProd encUnit encBits) encBool :=
    (ComputableInPolyTime.fst encBool encNat).comp hsr
  have hsr2 : ComputableInPolyTime (fun q => (srFn q).2) (encProd encUnit encBits) encNat :=
    (ComputableInPolyTime.snd encBool encNat).comp hsr
  have henc : ComputableInPolyTime (fun q => enc ((srFn q).2, yFn q))
      (encProd encUnit encBits) (encSilentOption encBits) :=
    henc_fn.comp (hsr2.prod hy)
  have hcond : ComputableInPolyTime
      (fun q : Unit × List Bool =>
        (q.2.length == 256) && decide (0 < uFn q) && decide (uFn q < p - 1) && (srFn q).1)
      (encProd encUnit encBits) encBool := by
    have _ := hu
    have _ := hsr1
    have _ : ComputableInPolyTime (fun _ : Unit × List Bool => (256 : ℕ))
        (encProd encUnit encBits) encUnary := .const 256
    have _ : ComputableInPolyTime (fun _ : Unit × List Bool => p - 1)
        (encProd encUnit encBits) encNat := .const (p - 1)
    realize_ppt
  exact (hcond.ite' henc (.const none)).of_enc_eq fun _ => rfl

/-- `x25519LiftUCoord` is computable in polynomial time. -/
theorem computableInPolyTime_x25519LiftUCoord :
    ComputableInPolyTime x25519LiftUCoord
      (encProd encUnit encBits) (encSilentOption encBits) :=
  (polyTime_x25519LiftUCoord_aux (fun q => parseBytesBEBitsToNatLE 32 q.2)
    sqrtRatioM1Nat encodeAffineIfSubgroup p25519 d25519Nat p25519_pos
    ((computableInPolyTime_parseBytesBEBitsToNatLE 32).comp (by realize_ppt))
    computableInPolyTime_sqrtRatioM1Nat computableInPolyTime_encodeAffineIfSubgroup).of_enc_eq
    fun q => congrArg (encSilentOption encBits) (x25519LiftUCoord_eq_ite q)

private theorem y_of_u_props {u : ℕ} (hu0 : 0 < u) (hu1 : u < p25519 - 1) :
    let uF : Fp25519 := (u : Fp25519)
    let yF : Fp25519 := (uF - 1) / (uF + 1)
    uF ≠ 0 ∧ uF + 1 ≠ 0 ∧ yF ≠ 1 ∧ yF ≠ -1 ∧ yF ^ 2 - 1 ≠ 0 ∧
      (1 + yF) / (1 - yF) = uF := by
  intro uF yF
  have hult : u < p25519 := by omega
  have huF0 : uF ≠ 0 := fun h => by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hult, ZMod.val_zero] at hv
    omega
  have huF1 : uF + 1 ≠ 0 := fun h => by
    have hcast : ((u + 1 : ℕ) : Fp25519) = 0 := by simpa only [Nat.cast_add, Nat.cast_one] using h
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : u + 1 < p25519), ZMod.val_zero] at hv
    omega
  have hyne1 : yF ≠ 1 := fun h =>
    two_ne_zero_fp25519 (by linear_combination -(div_eq_one_iff_eq huF1).mp h)
  have hynem1 : yF ≠ -1 := fun h => by
    have hm : uF - 1 = -1 * (uF + 1) := (div_eq_iff huF1).mp h
    exact mul_ne_zero two_ne_zero_fp25519 huF0 (by linear_combination hm)
  have hy2 : yF ^ 2 - 1 ≠ 0 := fun h =>
    (sq_eq_one_iff.mp (sub_eq_zero.mp h)).elim hyne1 hynem1
  refine ⟨huF0, huF1, hyne1, hynem1, hy2, ?_⟩
  have h1my : 1 - yF ≠ 0 := sub_ne_zero.mpr (Ne.symm hyne1)
  dsimp only [yF] at h1my ⊢
  field_simp [huF1, h1my, two_ne_zero_fp25519]
  rw [show uF + 1 + (uF - 1) = 2 * uF by ring, show uF + 1 - (uF - 1) = 2 by ring,
    mul_div_cancel_left₀ uF two_ne_zero_fp25519]

private theorem x25519LiftUCoord_sound_point {u : ℕ} {z w : List Bool} (Q : Ed25519Point)
    (hzlen : z.length = 256) (hzu : parseBytesBEBitsToNatLE 32 z = u)
    (hu0 : 0 < u) (hu1 : u < p25519 - 1)
    (hQy : Q.y = ((u : Fp25519) - 1) / ((u : Fp25519) + 1))
    (h : encodeAffineIfSubgroup (Q.x.val, Q.y.val) = some w) :
    ∃ x : RistrettoPoint, w = encodeBits x ∧ x ≠ 0 ∧
      x25519SubgroupSharedSecretEncoding.toSharedSecret () x = some z := by
  obtain ⟨huF0, _, hyne1, _, hy2, hu_rec⟩ := y_of_u_props hu0 hu1
  obtain ⟨hQmem, rfl⟩ := (encodeAffineIfSubgroup_eq_some_iff Q w).mp h
  set x := ed25519SubgroupEquivRistretto ⟨Q, hQmem⟩
  have hQx_ne : Q.x ≠ 0 := fun h0 => hy2 (by
    rw [← hQy]; exact sub_eq_zero.mpr (by
      have hEq : -Q.x ^ 2 + Q.y ^ 2 = 1 + d25519 * Q.x ^ 2 * Q.y ^ 2 := Q.eq
      rw [h0] at hEq; linear_combination hEq))
  have hQy_ne : Q.y ≠ 1 := hQy.symm ▸ hyne1
  have huQ : x25519SubgroupUCoord x = (u : Fp25519) := by
    simp only [x25519SubgroupUCoord, x, AddEquiv.symm_apply_apply, toWeierstrass, hQy_ne, hQx_ne,
      ↓reduceDIte, uCoord_some]
    rw [hQy, hu_rec]
  have hx_ne : x ≠ 0 := fun h0 => huF0 (by rw [← huQ, h0, x25519SubgroupUCoord_zero])
  refine ⟨x, rfl, hx_ne, ?_⟩
  rw [x25519SubgroupSharedSecretEncoding_of_ne_zero hx_ne, huQ]
  apply congrArg some
  rw [bytesToBitsBE_encodeUCoordinate_eq_iff, ZMod.val_natCast, Nat.mod_mod_of_dvd _ dvd_rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hu1 (Nat.sub_le p25519 1))]
  exact ⟨hzlen, hzu⟩

/-- Every successful output `w` of `x25519LiftUCoord ((), z)` is the canonical `ristretto255`
encoding of a non-identity `x : RistrettoPoint` whose Montgomery `u`-coordinate encoding equals
`z`. -/
theorem x25519LiftUCoord_spec_of_eq_some {z w : List Bool}
    (h : x25519LiftUCoord ((), z) = some w) :
    ∃ x : RistrettoPoint, w = encodeBits x ∧ x ≠ 0 ∧
      x25519SubgroupSharedSecretEncoding.toSharedSecret () x = some z := by
  rw [x25519LiftUCoord_eq_ite] at h
  split_ifs at h with hcond
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
  obtain ⟨⟨⟨hzlen, hu0⟩, hu1⟩, hsr1⟩ := hcond
  generalize hzu : parseBytesBEBitsToNatLE 32 z = u at hu0 hu1 hsr1 h
  generalize hyDef : fpMul (fpSub u 1) (fpInv (fpAdd u 1)) = yNat at hsr1 h
  generalize hsrDef :
      sqrtRatioM1Nat (fpSub (fpSq yNat) 1) (fpAdd (fpMul d25519Nat (fpSq yNat)) 1) = sr at hsr1 h
  obtain ⟨_, _, _, _, hy2, _⟩ := y_of_u_props hu0 hu1
  have hy_lt : yNat < p25519 := hyDef ▸ fpMul_lt _ _
  have hx_lt : sr.2 < p25519 := hsrDef ▸ sqrtRatioM1Nat_snd_lt _ _
  have hy_cast : (yNat : Fp25519) = ((u : Fp25519) - 1) / ((u : Fp25519) + 1) := by
    rw [← hyDef]
    simp only [natCast_fpMul, natCast_fpSub, natCast_fpInv, natCast_fpAdd, Nat.cast_one,
      div_eq_mul_inv]
  have hnum_cast : ((fpSub (fpSq yNat) 1 : ℕ) : Fp25519) = (yNat : Fp25519) ^ 2 - 1 := by
    simp only [natCast_fpSub, natCast_fpSq, Nat.cast_one]
  have hden_cast : ((fpAdd (fpMul d25519Nat (fpSq yNat)) 1 : ℕ) : Fp25519) =
      d25519 * (yNat : Fp25519) ^ 2 + 1 := by
    simp only [natCast_fpAdd, natCast_fpMul, natCast_fpSq, Nat.cast_one, d25519]
  have hnum_ne : ((fpSub (fpSq yNat) 1 : ℕ) : Fp25519) ≠ 0 := by rw [hnum_cast, hy_cast]; exact hy2
  have hden_ne : ((fpAdd (fpMul d25519Nat (fpSq yNat)) 1 : ℕ) : Fp25519) ≠ 0 := by
    rw [hden_cast]; exact d25519_mul_sq_add_one_ne_zero _
  have hspec := (sqrtRatioM1Nat_spec_nonzero hnum_ne hden_ne).2.1 (hsrDef.symm ▸ hsr1)
  rw [hsrDef, hden_cast, hnum_cast] at hspec
  have hQeq : Equation (sr.2 : Fp25519) (yNat : Fp25519) := by
    change -((sr.2 : Fp25519)) ^ 2 + (yNat : Fp25519) ^ 2 =
      1 + d25519 * (sr.2 : Fp25519) ^ 2 * (yNat : Fp25519) ^ 2
    linear_combination -hspec
  let Q : Ed25519Point := ⟨(sr.2 : Fp25519), (yNat : Fp25519), hQeq⟩
  have hQx : Q.x.val = sr.2 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt]
  have hQy : Q.y.val = yNat := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy_lt]
  have hQenc : encodeAffineIfSubgroup (Q.x.val, Q.y.val) = some w := by
    rw [hQx, hQy]
    exact h
  exact x25519LiftUCoord_sound_point Q hzlen hzu hu0 hu1 hy_cast hQenc

/-- For any non-identity `x : RistrettoPoint`, its `Ed25519Subgroup` representative `P` has
nonzero `x`-coordinate and `u = x25519SubgroupUCoord x` satisfies `0 < u.val < p25519 - 1`
with birational inverse `(u - 1) / (u + 1) = P.val.y`. -/
theorem x25519SubgroupUCoord_birational_of_ne_zero {x : RistrettoPoint} (hx : x ≠ 0) :
    let P := ed25519SubgroupEquivRistretto.symm x
    let u := x25519SubgroupUCoord x
    P.val.x ≠ 0 ∧ 0 < u.val ∧ u.val < p25519 - 1 ∧
      ((fpMul (fpSub u.val 1) (fpInv (fpAdd u.val 1)) : ℕ) : Fp25519) = P.val.y := by
  intro P uF
  have huF_ne : uF ≠ 0 := mt (x25519SubgroupUCoord_eq_zero_iff x).mp hx
  have hP0 : P.val ≠ 0 := fun h0 => huF_ne
    ((uCoord_toWeierstrass_eq_zero_iff_zero_or_order2 P.val).mpr (Or.inl h0))
  have hP2 : P.val ≠ order2Point := fun h2 => huF_ne
    ((uCoord_toWeierstrass_eq_zero_iff_zero_or_order2 P.val).mpr (Or.inr h2))
  have hPy1 : P.val.y ≠ 1 := fun hy1 => hP0
    (Ed25519Point.ext (x_eq_zero_of_y_sq_eq_one (by rw [hy1, one_pow])) hy1)
  have hPx0 : P.val.x ≠ 0 := fun hx0 => by
    have hEq : -P.val.x ^ 2 + P.val.y ^ 2 = 1 + d25519 * P.val.x ^ 2 * P.val.y ^ 2 := P.val.eq
    rw [hx0] at hEq
    exact hP2 (Ed25519Point.ext hx0
      ((sq_eq_one_iff.mp (by linear_combination hEq)).resolve_left hPy1))
  have huF_eq : uF = (1 + P.val.y) / (1 - P.val.y) := by
    simp only [uF, x25519SubgroupUCoord, P, toWeierstrass, hPy1, hPx0, ↓reduceDIte, uCoord_some]
  have h1my : 1 - P.val.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hPy1)
  have huF_add1 : uF + 1 ≠ 0 := fun h1 => by
    rw [huF_eq] at h1
    have h2 := congrArg (· * (1 - P.val.y)) h1
    simp only [add_mul, div_mul_cancel₀ _ h1my, one_mul, zero_mul] at h2
    exact two_ne_zero_fp25519 (by linear_combination h2)
  have hu0 : 0 < uF.val := Nat.pos_of_ne_zero fun h0 => huF_ne ((ZMod.val_eq_zero uF).mp h0)
  have hu1 : uF.val < p25519 - 1 := by
    have hlt : uF.val < p25519 := ZMod.val_lt uF
    have hne : uF.val ≠ p25519 - 1 := fun heq => huF_add1 (by
      have hcast : ((uF.val + 1 : ℕ) : Fp25519) = 0 := by
        rw [heq, Nat.sub_add_cancel p25519_prime.one_le, ZMod.natCast_self]
      simpa only [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] using hcast)
    omega
  refine ⟨hPx0, hu0, hu1, ?_⟩
  simp only [natCast_fpMul, natCast_fpSub, natCast_fpInv, natCast_fpAdd,
    ZMod.natCast_zmod_val, Nat.cast_one, ← div_eq_mul_inv]
  rw [div_eq_iff huF_add1, huF_eq]
  field_simp [h1my]
  ring

/-- Completeness of `x25519LiftUCoord`: every `x : RistrettoPoint` with
`x25519SubgroupSharedSecretEncoding.toSharedSecret () x = some z` lifts via `x25519LiftUCoord` to
either `x` or `-x`. -/
theorem x25519LiftUCoord_complete (x : RistrettoPoint) (z : List Bool)
    (h : x25519SubgroupSharedSecretEncoding.toSharedSecret () x = some z) :
    ∃ y : RistrettoPoint, x25519LiftUCoord ((), z) = some (encodeBits y) ∧ (x = y ∨ x = -y) := by
  have hx_ne : x ≠ 0 := fun h0 => by
    rw [h0, x25519SubgroupSharedSecretEncoding_zero] at h; cases h
  rw [x25519SubgroupSharedSecretEncoding_of_ne_zero hx_ne, Option.some.injEq] at h
  set P := ed25519SubgroupEquivRistretto.symm x
  set uF := x25519SubgroupUCoord x
  have hbir : P.val.x ≠ 0 ∧ 0 < uF.val ∧ uF.val < p25519 - 1 ∧
      ((fpMul (fpSub uF.val 1) (fpInv (fpAdd uF.val 1)) : ℕ) : Fp25519) = P.val.y :=
    x25519SubgroupUCoord_birational_of_ne_zero hx_ne
  obtain ⟨hPx0, hu0, hu1, hy_cast⟩ := hbir
  obtain ⟨hzlen, hzval⟩ := (bytesToBitsBE_encodeUCoordinate_eq_iff uF.val z).mp h
  rw [Nat.mod_eq_of_lt (ZMod.val_lt uF)] at hzval
  have hyNat_eq : fpMul (fpSub uF.val 1) (fpInv (fpAdd uF.val 1)) = P.val.y.val := by
    have hv := congrArg ZMod.val hy_cast
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (fpMul_lt _ _)] at hv
  generalize hyDef : fpMul (fpSub uF.val 1) (fpInv (fpAdd uF.val 1)) = yNat at hy_cast hyNat_eq
  have hnum_cast : ((fpSub (fpSq yNat) 1 : ℕ) : Fp25519) = P.val.y ^ 2 - 1 := by
    simp only [natCast_fpSub, natCast_fpSq, hy_cast, Nat.cast_one]
  have hden_cast : ((fpAdd (fpMul d25519Nat (fpSq yNat)) 1 : ℕ) : Fp25519) =
      d25519 * P.val.y ^ 2 + 1 := by
    simp only [natCast_fpAdd, natCast_fpMul, natCast_fpSq, hy_cast, Nat.cast_one, d25519]
  have hPeq : (d25519 * P.val.y ^ 2 + 1) * P.val.x ^ 2 = P.val.y ^ 2 - 1 := by
    have hEq : -P.val.x ^ 2 + P.val.y ^ 2 = 1 + d25519 * P.val.x ^ 2 * P.val.y ^ 2 := P.val.eq
    linear_combination -hEq
  have hspec := sqrtRatioM1Nat_spec_nonzero
    (hnum_cast ▸ fun h0 => hPx0 (x_eq_zero_of_y_sq_eq_one (sub_eq_zero.mp h0)))
    (hden_cast ▸ d25519_mul_sq_add_one_ne_zero P.val.y)
  generalize hsrDef :
      sqrtRatioM1Nat (fpSub (fpSq yNat) 1) (fpAdd (fpMul d25519Nat (fpSq yNat)) 1) = sr at hspec
  have hsr1 : sr.1 = true := hspec.1.mpr ⟨P.val.x, by
    rw [hnum_cast, hden_cast, ← sq, div_eq_iff (d25519_mul_sq_add_one_ne_zero P.val.y), mul_comm]
    exact hPeq.symm⟩
  have hsr_sq := hspec.2.1 hsr1
  rw [hden_cast, hnum_cast] at hsr_sq
  have hx_pm : (sr.2 : Fp25519) = P.val.x ∨ (sr.2 : Fp25519) = -P.val.x :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ (d25519_mul_sq_add_one_ne_zero P.val.y)
      (hsr_sq.trans hPeq.symm))
  let Q : Ed25519Point := ⟨(sr.2 : Fp25519), P.val.y, by
    change -(sr.2 : Fp25519) ^ 2 + P.val.y ^ 2 = 1 + d25519 * (sr.2 : Fp25519) ^ 2 * P.val.y ^ 2
    linear_combination -hsr_sq⟩
  have hQ_pm : Q = P.val ∨ Q = -P.val :=
    hx_pm.imp (fun h1 => Ed25519Point.ext h1 rfl) (fun h2 => Ed25519Point.ext h2 rfl)
  have hQmem : Q ∈ AddSubgroup.zmultiples Ed25519.basePoint :=
    hQ_pm.elim (fun h1 => h1 ▸ P.property) fun h2 => h2 ▸ neg_mem P.property
  refine ⟨ed25519SubgroupEquivRistretto ⟨Q, hQmem⟩, ?_, ?_⟩
  · rw [x25519LiftUCoord_eq_ite]; dsimp only; rw [hzlen, hzval, hyDef, hsrDef]
    simp only [beq_self_eq_true, hu0, hu1, hsr1, decide_true, Bool.and_self, ↓reduceIte]
    have hQx : Q.x.val = sr.2 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hsrDef ▸ sqrtRatioM1Nat_snd_lt _ _)]
    rw [← hQx, hyNat_eq, encodeAffineIfSubgroup_eq_some_iff]
    exact ⟨hQmem, rfl⟩
  · rcases hQ_pm with h1 | h2
    · left
      rw [show (⟨Q, hQmem⟩ : Ed25519Subgroup) = P from Subtype.ext h1, AddEquiv.apply_symm_apply]
    · right
      rw [show (⟨Q, hQmem⟩ : Ed25519Subgroup) = -P from Subtype.ext h2, map_neg,
        AddEquiv.apply_symm_apply, neg_neg]

/-- `k = 2` `PreimageSpec` for genuine X25519 Montgomery `u`-coordinate shared-secret encoding
over `ristretto255DecodableGroupFamily` ([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3). -/
@[expose] noncomputable def x25519SubgroupPreimageSpec :
    x25519SubgroupSharedSecretEncoding.PreimageSpec :=
  SharedSecretEncoding.PreimageSpec.ofNegPair x25519LiftUCoord
    computableInPolyTime_x25519LiftUCoord
    (fun _ _ w h => by
      obtain ⟨x, rfl, _, _⟩ := x25519LiftUCoord_spec_of_eq_some h
      change (decodeBits (encodeBits x)).isSome = true
      rw [decodeBits_encodeBits]
      rfl)
    (fun _ x z h => x25519LiftUCoord_complete x z h)
    (fun _ y z h => by
      obtain ⟨x, henc, _, hss⟩ := x25519LiftUCoord_spec_of_eq_some h
      have hxy : y = x := encodeBits_injective henc
      subst hxy
      exact ⟨hss, (x25519SubgroupSharedSecretEncoding_neg y).trans hss⟩)

/-- `x25519SubgroupPreimageSpec` enumerates at most `k = 2` preimages (`±P`) per `u`-coordinate. -/
@[simp, scoped grind =] theorem x25519SubgroupPreimageSpec_maxPreimages :
    x25519SubgroupPreimageSpec.maxPreimages = 2 := rfl

/-- **Curve25519 prime-order subgroup `GapCDH → EncodedGapDH` reduction**
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3): standard `GapCDH` on
`ristretto255DecodableGroupFamily` implies `EncodedGapDH` for genuine 2-to-1 X25519 Montgomery
`u`-coordinate shared-secret extraction with all-zero rejection. -/
theorem x25519SubgroupEncodedGapDH_of_gapCDH {setup : ℕ → PMF Unit}
    (hGap : ristretto255DecodableGroupFamily.GapCDH setup) :
    EncodedGapDH ristretto255DecodableGroupFamily x25519SubgroupSharedSecretEncoding setup :=
  GapCDH.encodedGapDH hGap x25519SubgroupPreimageSpec

/-! ### Concrete Boundary Witnesses -/

private example :
    x25519NominalGroup.elementToSharedSecret (FixedBytes.ofListExact allZero32 (by decide)) = none ∧
    x25519NominalGroup.deserializeElement [0x00] = none ∧
    x25519NominalGroup.randomScalar [0x00] = none ∧
    x25519SubgroupSharedSecretEncoding.toSharedSecret () (0 : RistrettoPoint) = none ∧
    x25519SubgroupPreimageSpec.maxPreimages = 2 := by
  refine ⟨?_, by decide, by decide, x25519SubgroupSharedSecretEncoding_zero, rfl⟩
  simp [x25519NominalGroup]

end Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete
