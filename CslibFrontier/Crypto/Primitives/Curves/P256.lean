/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Decidable
public import CslibFrontier.Init
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import CslibFrontier.Tactic.RealizePPT
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# NIST P-256 (`secp256r1`) Elliptic Curve

Canonical formalization of the NIST P-256 (`secp256r1`) prime-order elliptic curve from
[NIST FIPS 186-5][NISTFIPS1865], Section 6.1 and Appendix A (with SEC 1 point serialization):

* Prime base field `Fp256 := ZMod p256P` with `p256P = 2^256 - 2^224 + 2^192 + 2^96 - 1`, and
  prime basepoint order `p256N`. Both `p256P` and `p256N` are proved prime in the kernel using
  `Cslib.Pratt.prime_of_certifies` and `decide +kernel` (without `native_decide` or axioms).
* Short Weierstrass model `p256Curve : WeierstrassCurve Fp256` (`y² = x³ - 3x + b`), proved
  nonsingular (`p256Curve.IsElliptic`) via nonzero discriminant.
* Standard generator `G : P256Point`, proved on-curve, nonzero, and satisfying `p256N • G = 0` via
  executable short-Weierstrass arithmetic (`rawAdd`, `rawDouble`, `rawSmul`) proved equivalent to
  Mathlib's `WeierstrassCurve.Affine.Point` group law.
* Canonical SEC 1 compressed (`0x02`/`0x03 || x`), uncompressed (`0x04 || x || y`), and infinity
  (`[0x00]`) point encodings and decoder `decodeSEC1`, using `p256P ≡ 3 (mod 4)` square roots,
  with two-sided round-trip theorems and exact rejection of invalid, non-canonical, and off-curve
  byte strings (`decodeSEC1_eq_some_iff`).
* `p256GroupFamily : Cslib.Crypto.PrimeOrderGroupFamily` over
  `P256Subgroup := AddSubgroup.zmultiples G` with exact cardinality `p256N` (derived from
  `p256N_prime`, `G_ne_zero`, and `p256N_smul_G` without unproven point-counting axioms) and
  polynomial-time group-operation certificates.

Note: `P256Subgroup` is defined as the cyclic subgroup `AddSubgroup.zmultiples G` of order
`p256N`; full curve point-counting (`Nat.card P256Point = p256N`, cofactor 1) is not claimed
here.

## Main definitions

* `Cslib.Crypto.P256.p256P`, `p256N`, `p256A`, `p256B`: FIPS 186-5 domain parameters.
* `Cslib.Crypto.P256.Fp256`, `p256Curve`, `P256Point`, `G`: base field, Weierstrass curve, point
  group, and basepoint.
* `Cslib.Crypto.P256.AffineNat`, `toRaw`, `rawAdd`, `rawDouble`, `rawSmul`: executable
  short-Weierstrass arithmetic in `ℕ`.
* `Cslib.Crypto.P256.sqrtFp256`, `encodeUncompressed`, `encodeCompressed`, `decodeSEC1`:
  square-root helper and canonical SEC 1 point serialization.
* `Cslib.Crypto.P256.P256Subgroup`, `p256GroupFamily`: prime-order cyclic subgroup and
  `Cslib.Crypto.PrimeOrderGroupFamily` instance.

## Main results

* `Cslib.Crypto.P256.p256P_prime`, `p256N_prime`: kernel-checked Pratt primality theorems.
* `Cslib.Crypto.P256.p256Curve_Δ_ne_zero`: `p256Curve` is an elliptic curve (`IsElliptic`).
* `Cslib.Crypto.P256.rawAdd_toRaw`, `rawDouble_toRaw`, `rawSmul_toRaw`: exact agreement between
  executable arithmetic and Mathlib's `WeierstrassCurve.Affine.Point` group law.
* `Cslib.Crypto.P256.p256N_smul_G`, `card_P256Subgroup`: exact prime order `p256N` of `G`.
* `Cslib.Crypto.P256.decodeSEC1_encodeUncompressed`, `decodeSEC1_encodeCompressed`,
  `decodeSEC1_eq_some_iff`: canonical SEC 1 round-trip and invalid-input rejection theorems.

## References

* [National Institute of Standards and Technology, *Digital Signature Standard (DSS)*,
  FIPS PUB 186-5, February 2023][NISTFIPS1865], Section 6.1 and Appendix A.
* [A. Faz-Hernandez, S. Scott, N. Sullivan, R. S. Wahby, and C. A. Wood,
  *Hashing to Elliptic Curves*, RFC 9380, August 2023][FazHernandezScottSullivanWahbyWood2023],
  Section 8.2.
-/

public section

namespace Cslib.Crypto.P256

open Cslib.Crypto Turing.MultiTapeTM

/-! ### Domain parameters and kernel-checked Pratt primality -/

/-- NIST P-256 base field prime `p = 2^256 - 2^224 + 2^192 + 2^96 - 1` ([NISTFIPS1865]). -/
@[expose] def p256P : ℕ :=
  0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

/-- NIST P-256 basepoint order `n` ([NISTFIPS1865]). -/
@[expose] def p256N : ℕ :=
  0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

/-- NIST P-256 short-Weierstrass coefficient `a = p - 3 ≡ -3 (mod p)` as a natural number. -/
@[expose] def p256ANat : ℕ := p256P - 3

/-- NIST P-256 short-Weierstrass coefficient `b` as a natural number ([NISTFIPS1865]). -/
@[expose] def p256BNat : ℕ :=
  0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

/-- NIST P-256 basepoint `x`-coordinate as a natural number ([NISTFIPS1865]). -/
@[expose] def p256GxNat : ℕ :=
  0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296

/-- NIST P-256 basepoint `y`-coordinate as a natural number ([NISTFIPS1865]). -/
@[expose] def p256GyNat : ℕ :=
  0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

/-- Closed-form Solinas identity `p256P = 2^256 - 2^224 + 2^192 + 2^96 - 1`. -/
theorem p256P_eq : p256P = 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1 := by
  decide +kernel

/-- `p256P ≡ 3 (mod 4)`, enabling direct square-root extraction `a ^ ((p + 1) / 4)`. -/
theorem p256P_mod_four : p256P % 4 = 3 := by decide

/-- Every field element fits in 32 big-endian bytes (`p256P < 256 ^ 32`). -/
theorem p256P_lt_two_pow_256 : p256P < 256 ^ 32 := by decide

private def p256PrattCert : List Cslib.Pratt.Step :=
  [ ⟨2, 1, []⟩
  , ⟨3, 2, [2]⟩
  , ⟨5, 2, [2, 2]⟩
  , ⟨17, 3, [2, 2, 2, 2]⟩
  , ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩
  , ⟨641, 3, [2, 2, 2, 2, 2, 2, 2, 5]⟩
  , ⟨1531, 2, [2, 3, 3, 5, 17]⟩
  , ⟨65537, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩
  , ⟨7, 3, [2, 3]⟩
  , ⟨13, 2, [2, 2, 3]⟩
  , ⟨53, 2, [2, 2, 13]⟩
  , ⟨11, 2, [2, 5]⟩
  , ⟨661, 2, [2, 2, 3, 5, 11]⟩
  , ⟨490463, 14, [2, 7, 53, 661]⟩
  , ⟨727, 5, [2, 3, 11, 11]⟩
  , ⟨17449, 14, [2, 2, 2, 3, 727]⟩
  , ⟨6700417, 5, [2, 2, 2, 2, 2, 2, 2, 3, 17449]⟩
  , ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩
  , ⟨2411, 6, [2, 5, 241]⟩
  , ⟨23, 5, [2, 11]⟩
  , ⟨107, 2, [2, 53]⟩
  , ⟨157, 5, [2, 2, 3, 13]⟩
  , ⟨3769, 7, [2, 2, 2, 3, 157]⟩
  , ⟨204061199, 11, [2, 11, 23, 107, 3769]⟩
  , ⟨34282281433, 17, [2, 2, 2, 3, 7, 204061199]⟩
  , ⟨43, 3, [2, 3, 7]⟩
  , ⟨173, 2, [2, 2, 43]⟩
  , ⟨197, 2, [2, 2, 7, 7]⟩
  , ⟨919, 7, [2, 3, 3, 3, 17]⟩
  , ⟨3677, 2, [2, 2, 919]⟩
  , ⟨66417393611, 6, [2, 5, 53, 173, 197, 3677]⟩
  , ⟨11290956913871, 13, [2, 5, 17, 66417393611]⟩
  , ⟨757, 2, [2, 2, 3, 3, 3, 7]⟩
  , ⟨18169, 11, [2, 2, 2, 3, 757]⟩
  , ⟨181, 2, [2, 2, 3, 3, 5]⟩
  , ⟨1087, 3, [2, 3, 181]⟩
  , ⟨4349, 2, [2, 2, 1087]⟩
  , ⟨78283, 3, [2, 3, 3, 4349]⟩
  , ⟨313, 10, [2, 2, 2, 3, 13]⟩
  , ⟨704251, 2, [2, 3, 3, 5, 5, 5, 313]⟩
  , ⟨46076956964474543, 5, [2, 23, 18169, 78283, 704251]⟩
  , ⟨774023187263532362759620327192479577272145303, 3,
      [2, 3, 3, 2411, 34282281433, 11290956913871, 46076956964474543]⟩
  , ⟨835945042244614951780389953367877943453916927241, 11,
      [2, 2, 2, 3, 3, 3, 5, 774023187263532362759620327192479577272145303]⟩
  , ⟨p256P, 6,
      [2, 3, 5, 5, 17, 257, 641, 1531, 65537, 490463, 6700417,
        835945042244614951780389953367877943453916927241]⟩
  , ⟨71, 7, [2, 5, 7]⟩
  , ⟨131, 2, [2, 5, 13]⟩
  , ⟨31, 3, [2, 3, 5]⟩
  , ⟨373, 2, [2, 2, 3, 31]⟩
  , ⟨3407, 5, [2, 13, 131]⟩
  , ⟨37, 2, [2, 2, 3, 3]⟩
  , ⟨9547, 2, [2, 3, 37, 43]⟩
  , ⟨38189, 2, [2, 2, 9547]⟩
  , ⟨19, 2, [2, 3, 3]⟩
  , ⟨229, 6, [2, 2, 3, 19]⟩
  , ⟨1201, 11, [2, 2, 2, 2, 3, 5, 5]⟩
  , ⟨9350987, 2, [2, 17, 229, 1201]⟩
  , ⟨187019741, 2, [2, 2, 5, 9350987]⟩
  , ⟨29, 2, [2, 2, 7]⟩
  , ⟨311, 17, [2, 5, 31]⟩
  , ⟨311245691, 2, [2, 5, 7, 17, 29, 29, 311]⟩
  , ⟨622491383, 5, [2, 311245691]⟩
  , ⟨263, 5, [2, 131]⟩
  , ⟨126241, 7, [2, 2, 2, 2, 2, 3, 5, 263]⟩
  , ⟨337, 10, [2, 2, 2, 2, 3, 7]⟩
  , ⟨104471, 11, [2, 5, 31, 337]⟩
  , ⟨3969899, 2, [2, 19, 104471]⟩
  , ⟨1002328039319, 19, [2, 126241, 3969899]⟩
  , ⟨1297, 10, [2, 2, 2, 2, 3, 3, 3, 3]⟩
  , ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩
  , ⟨16879, 3, [2, 3, 29, 97]⟩
  , ⟨127, 3, [2, 3, 3, 7]⟩
  , ⟨151, 6, [2, 3, 5, 5]⟩
  , ⟨1511, 11, [2, 5, 151]⟩
  , ⟨3023, 5, [2, 1511]⟩
  , ⟨41, 6, [2, 2, 2, 5]⟩
  , ⟨155317, 5, [2, 2, 3, 7, 43, 43]⟩
  , ⟨191039911, 3, [2, 3, 5, 41, 155317]⟩
  , ⟨208150935158385979, 2, [2, 3, 11, 43, 127, 3023, 191039911]⟩
  , ⟨2624747550333869278416773953, 7,
      [2, 2, 2, 2, 2, 2, 3, 3, 1297, 16879, 208150935158385979]⟩
  , ⟨p256N, 7,
      [2, 2, 2, 2, 3, 71, 131, 373, 3407, 17449, 38189, 187019741,
        622491383, 1002328039319, 2624747550333869278416773953]⟩ ]

private theorem p256PrattCert_valid : Cslib.Pratt.check p256PrattCert = true := by
  decide +kernel

/-- The NIST P-256 base field modulus `p256P` is prime (certified via `Cslib.Pratt`). -/
theorem p256P_prime : Nat.Prime p256P :=
  Cslib.Pratt.prime_of_certifies (cert := p256PrattCert) (by
    simp only [Cslib.Pratt.Certifies, p256PrattCert_valid, Bool.true_and]
    decide)

/-- The NIST P-256 basepoint order `p256N` is prime (certified via `Cslib.Pratt`). -/
theorem p256N_prime : Nat.Prime p256N :=
  Cslib.Pratt.prime_of_certifies (cert := p256PrattCert) (by
    simp only [Cslib.Pratt.Certifies, p256PrattCert_valid, Bool.true_and]
    decide)

instance : Fact p256P.Prime := ⟨p256P_prime⟩
instance : Fact p256N.Prime := ⟨p256N_prime⟩
instance : NeZero p256P := ⟨p256P_prime.ne_zero⟩
instance : NeZero p256N := ⟨p256N_prime.ne_zero⟩

/-! ### Base field, Weierstrass curve, and basepoint -/

/-- The NIST P-256 prime base field `𝔽_{p256P}`. -/
abbrev Fp256 := ZMod p256P

/-- The NIST P-256 curve coefficient `a = -3` in `Fp256`. -/
@[expose] def p256A : Fp256 := (-3 : Fp256)

/-- The NIST P-256 curve coefficient `b` in `Fp256`. -/
@[expose] def p256B : Fp256 := (p256BNat : Fp256)

/-- Casting `p256ANat` into `Fp256` equals `p256A = -3`. -/
@[simp, scoped grind =] theorem natCast_p256ANat : (p256ANat : Fp256) = p256A := by
  have hle : 3 ≤ p256P := by decide
  simp only [p256ANat, p256A, Nat.cast_sub hle, ZMod.natCast_self, zero_sub, Nat.cast_ofNat]

/-- The NIST P-256 elliptic curve `y² = x³ - 3x + b` over `Fp256`. -/
@[expose] def p256Curve : WeierstrassCurve Fp256 := ⟨0, 0, 0, p256A, p256B⟩

/-- The affine model of `p256Curve`. -/
abbrev P256Affine : WeierstrassCurve.Affine Fp256 := p256Curve.toAffine

/-- The additive group of affine points (with infinity) on NIST P-256. -/
abbrev P256Point : Type := P256Affine.Point

/-- The discriminant of `p256Curve` in short-Weierstrass form is `-16 * (4a³ + 27b²)`. -/
theorem p256Curve_Δ_eq :
    p256Curve.Δ = -(16 * (4 * p256A ^ 3 + 27 * p256B ^ 2)) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, p256Curve]
  ring

/-- The discriminant of NIST P-256 is nonzero modulo `p256P`. -/
theorem p256Curve_Δ_ne_zero : p256Curve.Δ ≠ 0 := by
  rw [p256Curve_Δ_eq, neg_ne_zero, ← natCast_p256ANat, p256B]
  have hmod : (16 * (4 * p256ANat ^ 3 + 27 * p256BNat ^ 2)) % p256P ≠ 0 := by
    decide +kernel
  intro h0
  have hcast : ((16 * (4 * p256ANat ^ 3 + 27 * p256BNat ^ 2) : ℕ) : Fp256) = 0 := by
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using h0
  exact hmod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hcast))

instance : p256Curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  exact p256Curve_Δ_ne_zero

/-- Simplified affine curve equation `y² = x³ + a * x + b` for `P256Affine`. -/
@[simp, scoped grind =] theorem P256Affine_equation_iff (x y : Fp256) :
    P256Affine.Equation x y ↔ y ^ 2 = x ^ 3 + p256A * x + p256B := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [P256Affine, p256Curve, zero_mul, add_zero]

/-- On `P256Affine`, every curve solution is nonsingular. -/
theorem P256Affine_nonsingular_iff (x y : Fp256) :
    P256Affine.Nonsingular x y ↔ P256Affine.Equation x y :=
  (P256Affine.equation_iff_nonsingular_of_Δ_ne_zero p256Curve_Δ_ne_zero).symm

/-- NIST P-256 basepoint `x`-coordinate in `Fp256`. -/
@[expose] def Gx : Fp256 := (p256GxNat : Fp256)

/-- NIST P-256 basepoint `y`-coordinate in `Fp256`. -/
@[expose] def Gy : Fp256 := (p256GyNat : Fp256)

/-- The NIST P-256 basepoint `(Gx, Gy)` lies on `p256Curve`. -/
theorem G_equation : P256Affine.Equation Gx Gy := by
  rw [P256Affine_equation_iff, Gx, Gy, ← natCast_p256ANat, p256B]
  have hmod :
      p256GyNat ^ 2 % p256P =
        (p256GxNat ^ 3 + p256ANat * p256GxNat + p256BNat) % p256P := by
    decide +kernel
  have hcast := (ZMod.natCast_eq_natCast_iff' _ _ p256P).mpr hmod
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hcast

/-- The NIST P-256 basepoint `(Gx, Gy)` is nonsingular on `p256Curve`. -/
theorem G_nonsingular : P256Affine.Nonsingular Gx Gy :=
  (P256Affine_nonsingular_iff Gx Gy).mpr G_equation

/-- The standard NIST P-256 basepoint `G` on `p256Curve`. -/
@[expose] def G : P256Point := WeierstrassCurve.Affine.Point.some Gx Gy G_nonsingular

/-- The NIST P-256 basepoint `G` is not the point at infinity. -/
theorem G_ne_zero : G ≠ 0 := by
  simp [G]

/-! ### Executable short-Weierstrass arithmetic -/

/-- Natural-number affine coordinates `(x, y)` for executable P-256 arithmetic. -/
@[ext] structure AffineNat where
  /-- Affine `x`-coordinate (canonical when `< p256P`). -/
  x : ℕ
  /-- Affine `y`-coordinate (canonical when `< p256P`). -/
  y : ℕ
  deriving Repr

instance : DecidableEq AffineNat
  | ⟨x₁, y₁⟩, ⟨x₂, y₂⟩ =>
    if hx : x₁ = x₂ then
      if hy : y₁ = y₂ then isTrue (by subst hx; subst hy; rfl)
      else isFalse fun h => hy (congrArg AffineNat.y h)
    else isFalse fun h => hx (congrArg AffineNat.x h)

/-- Encoding and total polynomial-time decoder for `AffineNat`: framed binary `x` followed by
unframed binary `y`. -/
dec_structure encAffineNat decAffineNat : AffineNat where
  x : Decoder.nat, y : Decoder.nat

/-- Bit-string encoding of `Option AffineNat`: empty word for `none` (infinity), `true ::`
followed by `encAffineNat` for `some P`. -/
abbrev encRawPoint : Option AffineNat ↪ List Bool := encSilentOption encAffineNat

/-- Total polynomial-time decoder inverting `encRawPoint`. -/
abbrev decRawPoint : Decoder encRawPoint := Decoder.option decAffineNat

/-- Predicate stating that raw point coordinates are canonically reduced below `p256P`. -/
@[expose] def RawBounded : Option AffineNat → Prop
  | none => True
  | some P => P.x < p256P ∧ P.y < p256P

/-- Extract canonical natural-number coordinates (`< p256P`) from a `P256Point`. -/
@[expose] def toRaw : P256Point → Option AffineNat
  | 0 => none
  | .some x y _ => some ⟨x.val, y.val⟩

/-- `toRaw` sends the identity point to `none`. -/
@[simp, scoped grind =] theorem toRaw_zero : toRaw 0 = none := rfl

/-- `toRaw` sends a finite point `some x y h` to `some ⟨x.val, y.val⟩`. -/
@[simp, scoped grind =] theorem toRaw_some (x y : Fp256) (h : P256Affine.Nonsingular x y) :
    toRaw (.some x y h) = some ⟨x.val, y.val⟩ := rfl

/-- `toRaw` on the basepoint `G` produces `(p256GxNat, p256GyNat)`. -/
theorem toRaw_G : toRaw G = some ⟨p256GxNat, p256GyNat⟩ := by
  have hx : p256GxNat < p256P := by decide
  have hy : p256GyNat < p256P := by decide
  simp [G, Gx, Gy, ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy]

/-- Distinct points on `p256Curve` have distinct raw coordinates. -/
theorem toRaw_injective : Function.Injective toRaw := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some _ _ _ => simp [toRaw] at h
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => simp [toRaw] at h
    | some x₂ y₂ h₂ =>
      simp only [toRaw_some, Option.some.injEq, AffineNat.mk.injEq] at h
      have hx : x₁ = x₂ := ZMod.val_injective p256P h.1
      have hy : y₁ = y₂ := ZMod.val_injective p256P h.2
      subst hx; subst hy; rfl

/-- Every point image under `toRaw` has coordinates strictly below `p256P`. -/
theorem rawBounded_toRaw (P : P256Point) : RawBounded (toRaw P) := by
  cases P with
  | zero => trivial
  | some x y _ => exact ⟨ZMod.val_lt x, ZMod.val_lt y⟩

scoped grind_pattern rawBounded_toRaw => toRaw P

/-- Modular subtraction `(x % p + p - y % p) % p` in `ℕ` modulo `p256P`. -/
@[expose] def modSub (x y : ℕ) : ℕ :=
  (x % p256P + p256P - y % p256P) % p256P

/-- Modular multiplicative inverse in `ℕ` modulo `p256P` via `Nat.powMod`. -/
@[expose] def modInv (x : ℕ) : ℕ :=
  Nat.powMod (x % p256P) (p256P - 2) p256P

/-- `modSub x y` is always strictly below `p256P`. -/
theorem modSub_lt (x y : ℕ) : modSub x y < p256P :=
  Nat.mod_lt _ p256P_prime.pos

scoped grind_pattern modSub_lt => modSub x y

/-- `modSub x y` casts to `(x : Fp256) - (y : Fp256)`. -/
@[simp, scoped grind =] theorem natCast_modSub (x y : ℕ) :
    (modSub x y : Fp256) = (x : Fp256) - (y : Fp256) := by
  have hle : y % p256P ≤ x % p256P + p256P :=
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt y p256P_prime.pos)) (Nat.le_add_left _ _)
  simp only [modSub, ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- `modInv x` casts to `(x : Fp256)⁻¹` for every `x` with `(x : Fp256) ≠ 0`. -/
theorem natCast_modInv {x : ℕ} (hx : (x : Fp256) ≠ 0) :
    (modInv x : Fp256) = (x : Fp256)⁻¹ := by
  simp only [modInv, Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow]
  exact ZMod.pow_card_sub_two_eq_inv hx

/-- Normalize raw point coordinates modulo `p256P`. -/
@[expose] def rawNorm : Option AffineNat → Option AffineNat
  | none => none
  | some P => some ⟨P.x % p256P, P.y % p256P⟩

/-- `rawNorm` always produces canonically bounded coordinates. -/
theorem rawBounded_rawNorm (P : Option AffineNat) : RawBounded (rawNorm P) := by
  cases P with
  | none => trivial
  | some P => exact ⟨Nat.mod_lt _ p256P_prime.pos, Nat.mod_lt _ p256P_prime.pos⟩

scoped grind_pattern rawBounded_rawNorm => rawNorm P

/-- `rawNorm` fixes already-bounded raw points. -/
theorem rawNorm_eq_self {P : Option AffineNat} (h : RawBounded P) : rawNorm P = P := by
  cases P with
  | none => rfl
  | some P =>
    simp only [rawNorm, Option.some.injEq]
    exact AffineNat.ext (Nat.mod_eq_of_lt h.1) (Nat.mod_eq_of_lt h.2)

/-- `rawNorm` is idempotent. -/
@[simp, scoped grind =] theorem rawNorm_idempotent (P : Option AffineNat) :
    rawNorm (rawNorm P) = rawNorm P :=
  rawNorm_eq_self (rawBounded_rawNorm P)

/-- Compute the affine sum `(x₃, y₃)` from `(x₁, y₁, x₂)` and slope `lam` modulo `p256P`. -/
@[expose] def rawAddFromSlope (x1 y1 x2 lam : ℕ) : Option AffineNat :=
  let x3 := modSub (modSub ((lam * lam) % p256P) x1) x2
  let y3 := modSub ((lam * modSub x1 x3) % p256P) y1
  some ⟨x3, y3⟩

/-- Tangent slope `(3x₁² + a) / (2y₁)` modulo `p256P`. -/
@[expose] def rawDoubleSlope (x1 y1 : ℕ) : ℕ :=
  ((3 * x1 * x1 + p256ANat) % p256P * modInv ((2 * y1) % p256P)) % p256P

/-- Secant slope `(y₁ - y₂) / (x₁ - x₂)` modulo `p256P`. -/
@[expose] def rawSecantSlope (x1 y1 x2 y2 : ℕ) : ℕ :=
  (modSub y1 y2 * modInv (modSub x1 x2)) % p256P

/-- Executable short-Weierstrass addition of two finite affine points modulo `p256P`. -/
@[expose] def rawAddAffine (P Q : AffineNat) : Option AffineNat :=
  let x1 := P.x % p256P
  let y1 := P.y % p256P
  let x2 := Q.x % p256P
  let y2 := Q.y % p256P
  if x1 == x2 then
    if (y1 + y2) % p256P == 0 then none
    else rawAddFromSlope x1 y1 x2 (rawDoubleSlope x1 y1)
  else
    rawAddFromSlope x1 y1 x2 (rawSecantSlope x1 y1 x2 y2)

/-- Executable short-Weierstrass addition on `Option AffineNat` modulo `p256P`. -/
@[expose] def rawAdd (P Q : Option AffineNat) : Option AffineNat :=
  match P, Q with
  | none, Q => rawNorm Q
  | P, none => rawNorm P
  | some P, some Q => rawAddAffine P Q

/-- Executable short-Weierstrass doubling on `Option AffineNat`. -/
@[expose] def rawDouble (P : Option AffineNat) : Option AffineNat := rawAdd P P

/-- Adding `none` on the left normalizes the right operand. -/
@[simp, scoped grind =] theorem rawAdd_none_left (Q : Option AffineNat) :
    rawAdd none Q = rawNorm Q := rfl

/-- Adding `none` on the right normalizes the left operand. -/
@[simp, scoped grind =] theorem rawAdd_none_right (P : Option AffineNat) :
    rawAdd P none = rawNorm P := by
  cases P <;> rfl

/-- `rawDouble` unfolds to `rawAdd P P`. -/
@[simp, scoped grind =] theorem rawDouble_eq (P : Option AffineNat) :
    rawDouble P = rawAdd P P := rfl

/-- `rawAdd` always outputs canonically bounded coordinates (`< p256P`). -/
theorem rawBounded_rawAdd (P Q : Option AffineNat) : RawBounded (rawAdd P Q) := by
  cases P with
  | none => exact rawBounded_rawNorm Q
  | some P =>
    cases Q with
    | none => exact rawBounded_rawNorm (some P)
    | some Q =>
      dsimp only [rawAdd, rawAddAffine, rawAddFromSlope]
      split_ifs
      · trivial
      · exact ⟨modSub_lt _ _, modSub_lt _ _⟩
      · exact ⟨modSub_lt _ _, modSub_lt _ _⟩

scoped grind_pattern rawBounded_rawAdd => rawAdd P Q

private theorem rawAdd_coords_match {x₁ y₁ x₂ y₂ : Fp256} {lam : ℕ}
    (hlam : (lam : Fp256) = P256Affine.slope x₁ x₂ y₁ y₂) :
    modSub (modSub ((lam * lam) % p256P) x₁.val) x₂.val =
      (P256Affine.addX x₁ x₂ (P256Affine.slope x₁ x₂ y₁ y₂)).val ∧
    modSub ((lam * modSub x₁.val
      (modSub (modSub ((lam * lam) % p256P) x₁.val) x₂.val)) % p256P) y₁.val =
      (P256Affine.addY x₁ x₂ y₁ (P256Affine.slope x₁ x₂ y₁ y₂)).val := by
  set x3 := modSub (modSub ((lam * lam) % p256P) x₁.val) x₂.val
  have hx3 : (x3 : Fp256) = P256Affine.addX x₁ x₂ (P256Affine.slope x₁ x₂ y₁ y₂) := by
    simp only [x3, natCast_modSub, ZMod.natCast_mod, Nat.cast_mul, hlam,
      ZMod.natCast_zmod_val, WeierstrassCurve.Affine.addX, P256Affine, p256Curve]
    ring
  have hy3 : (modSub ((lam * modSub x₁.val x3) % p256P) y₁.val : Fp256) =
      P256Affine.addY x₁ x₂ y₁ (P256Affine.slope x₁ x₂ y₁ y₂) := by
    simp only [natCast_modSub, ZMod.natCast_mod, Nat.cast_mul, hlam, hx3,
      ZMod.natCast_zmod_val, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, P256Affine, p256Curve]
    ring
  exact ⟨by rw [← hx3, ZMod.val_natCast_of_lt (modSub_lt _ _)],
         by rw [← hy3, ZMod.val_natCast_of_lt (modSub_lt _ _)]⟩

/-- `rawAdd` agrees with Mathlib's `WeierstrassCurve.Affine.Point` addition on `p256Curve`. -/
theorem rawAdd_toRaw (P Q : P256Point) : rawAdd (toRaw P) (toRaw Q) = toRaw (P + Q) := by
  cases P with
  | zero =>
    change rawAdd none (toRaw Q) = toRaw (0 + Q)
    rw [rawAdd_none_left, zero_add]
    exact rawNorm_eq_self (rawBounded_toRaw Q)
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change rawAdd (toRaw (.some x₁ y₁ h₁)) none = toRaw (.some x₁ y₁ h₁ + 0)
      rw [rawAdd_none_right, add_zero]
      exact rawNorm_eq_self (rawBounded_toRaw (.some x₁ y₁ h₁))
    | some x₂ y₂ h₂ =>
      have hx₁ : x₁.val % p256P = x₁.val := Nat.mod_eq_of_lt (ZMod.val_lt x₁)
      have hy₁ : y₁.val % p256P = y₁.val := Nat.mod_eq_of_lt (ZMod.val_lt y₁)
      have hx₂ : x₂.val % p256P = x₂.val := Nat.mod_eq_of_lt (ZMod.val_lt x₂)
      have hy₂ : y₂.val % p256P = y₂.val := Nat.mod_eq_of_lt (ZMod.val_lt y₂)
      have hnegY : P256Affine.negY x₂ y₂ = -y₂ := by
        simp [WeierstrassCurve.Affine.negY, P256Affine, p256Curve]
      have hsum_iff : (y₁.val + y₂.val) % p256P = 0 ↔ y₁ = -y₂ := by
        rw [eq_neg_iff_add_eq_zero]
        constructor
        · intro h
          have h0 : ((y₁.val + y₂.val : ℕ) : Fp256) = 0 := by
            rw [← ZMod.natCast_mod, h, Nat.cast_zero]
          simpa [Nat.cast_add, ZMod.natCast_zmod_val] using h0
        · intro h
          have h0 : ((y₁.val + y₂.val : ℕ) : Fp256) = 0 := by
            simpa [Nat.cast_add, ZMod.natCast_zmod_val] using h
          exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      by_cases hxeq : x₁ = x₂
      · have hxeq_val : x₁.val = x₂.val := congrArg ZMod.val hxeq
        by_cases hyeq : y₁ = -y₂
        · have hy0 : (y₁.val + y₂.val) % p256P = 0 := hsum_iff.mpr hyeq
          have hadd0 :
              (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ : P256Point) +
                .some x₂ y₂ h₂ = 0 :=
            WeierstrassCurve.Affine.Point.add_of_Y_eq hxeq (by rwa [hnegY])
          rw [hadd0, toRaw_zero]
          simp [rawAdd, rawAddAffine, hy₁, hx₂, hy₂, hxeq_val, hy0]
        · have hyne : (y₁.val + y₂.val) % p256P ≠ 0 := fun h => hyeq (hsum_iff.mp h)
          have hxy : ¬(x₁ = x₂ ∧ y₁ = P256Affine.negY x₂ y₂) := fun h => hyeq (hnegY ▸ h.2)
          rw [WeierstrassCurve.Affine.Point.add_some hxy]
          have hy12 : y₁ = y₂ :=
            WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hxeq (by rwa [hnegY])
          have h2y_ne : ((2 * y₁.val : ℕ) : Fp256) ≠ 0 := by
            intro h0
            have h2y : y₁ + y₁ = 0 := by
              have : (2 : Fp256) * y₁ = 0 := by
                simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using h0
              linear_combination this
            exact hyeq (by rw [← hy12]; exact eq_neg_of_add_eq_zero_left h2y)
          have hslope : P256Affine.slope x₁ x₂ y₁ y₂ = (3 * x₁ ^ 2 + p256A) / (2 * y₁) := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne hxeq (by rwa [hnegY])]
            simp only [WeierstrassCurve.Affine.negY, P256Affine, p256Curve, zero_mul, mul_zero,
              add_zero, sub_zero, sub_neg_eq_add, two_mul]
          set lam := rawDoubleSlope x₁.val y₁.val
          have hlam : (lam : Fp256) = P256Affine.slope x₁ x₂ y₁ y₂ := by
            have hden_ne : (((2 * y₁.val) % p256P : ℕ) : Fp256) ≠ 0 := by
              rwa [ZMod.natCast_mod]
            have hinv : (modInv ((2 * y₁.val) % p256P) : Fp256) = (2 * y₁)⁻¹ := by
              rw [natCast_modInv hden_ne, ZMod.natCast_mod]
              simp [Nat.cast_mul]
            have hnum : (((3 * x₁.val * x₁.val + p256ANat) % p256P : ℕ) : Fp256) =
                3 * x₁ ^ 2 + p256A := by
              rw [ZMod.natCast_mod]
              simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
                natCast_p256ANat]
              ring
            dsimp only [lam, rawDoubleSlope]
            rw [ZMod.natCast_mod, Nat.cast_mul, hnum, hinv, hslope, div_eq_mul_inv]
          have hcoords := rawAdd_coords_match hlam
          have hstep :
              rawAdd (toRaw (.some x₁ y₁ h₁)) (toRaw (.some x₂ y₂ h₂)) =
                some ⟨modSub (modSub ((lam * lam) % p256P) x₁.val) x₂.val,
                  modSub ((lam * modSub x₁.val
                    (modSub (modSub ((lam * lam) % p256P) x₁.val) x₂.val)) % p256P) y₁.val⟩ := by
            simp only [toRaw_some, rawAdd, rawAddAffine, rawAddFromSlope, hy₁, hx₂, hy₂,
              beq_iff_eq, hxeq_val, ↓reduceIte, hyne, lam]
          rw [hstep, toRaw_some, hcoords.2, hcoords.1]
      · have hxne_val : x₁.val ≠ x₂.val := fun h => hxeq (ZMod.val_injective p256P h)
        have hxy : ¬(x₁ = x₂ ∧ y₁ = P256Affine.negY x₂ y₂) := fun h => hxeq h.1
        rw [WeierstrassCurve.Affine.Point.add_some hxy]
        have hden_ne : (modSub x₁.val x₂.val : Fp256) ≠ 0 := by
          rw [natCast_modSub, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_ne_zero]
          exact hxeq
        set lam := rawSecantSlope x₁.val y₁.val x₂.val y₂.val
        have hlam : (lam : Fp256) = P256Affine.slope x₁ x₂ y₁ y₂ := by
          dsimp only [lam, rawSecantSlope]
          rw [ZMod.natCast_mod, Nat.cast_mul, natCast_modInv hden_ne, natCast_modSub,
            natCast_modSub, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val, WeierstrassCurve.Affine.slope_of_X_ne hxeq, div_eq_mul_inv]
        have hcoords := rawAdd_coords_match hlam
        have hstep :
            rawAdd (toRaw (.some x₁ y₁ h₁)) (toRaw (.some x₂ y₂ h₂)) =
              some ⟨modSub (modSub ((lam * lam) % p256P) x₁.val) x₂.val,
                modSub ((lam * modSub x₁.val
                  (modSub (modSub ((lam * lam) % p256P) x₁.val) x₂.val)) % p256P) y₁.val⟩ := by
          simp only [toRaw_some, rawAdd, rawAddAffine, rawAddFromSlope, hx₁, hy₁, hx₂, hy₂,
            beq_iff_eq, hxne_val, ↓reduceIte, lam]
        rw [hstep, toRaw_some, hcoords.2, hcoords.1]

/-- `rawDouble` agrees with point doubling `P + P` on `p256Curve`. -/
theorem rawDouble_toRaw (P : P256Point) : rawDouble (toRaw P) = toRaw (P + P) :=
  rawAdd_toRaw P P

/-- One MSB-first double-and-add step for executable P-256 scalar multiplication. -/
@[expose] def rawSmulStep (base acc : Option AffineNat) (bit : Bool) : Option AffineNat :=
  let dbl := rawAdd acc acc
  if bit then rawAdd dbl base else dbl

/-- Executable MSB-first scalar multiplication on `Option AffineNat`. -/
@[expose] def rawSmul (k : ℕ) (P : Option AffineNat) : Option AffineNat :=
  k.bits.reverse.foldl (rawSmulStep (rawNorm P)) none

/-- Scalar multiplication by `0` returns `none` (the point at infinity). -/
@[simp, scoped grind =] theorem rawSmul_zero (P : Option AffineNat) : rawSmul 0 P = none := rfl

private theorem foldl_rawSmulStep (P : P256Point) (ws : List Bool) :
    ws.foldl (rawSmulStep (rawNorm (toRaw P))) none =
      toRaw (Cslib.BitString.binaryValue ws • P) := by
  induction ws using List.reverseRecOn with
  | nil => simp [Cslib.BitString.binaryValue]
  | append_singleton ws b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, rawSmulStep,
      rawNorm_eq_self (rawBounded_toRaw P), rawAdd_toRaw,
      Cslib.BitString.binaryValue_snoc]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, add_zero]
      rw [← two_nsmul, ← mul_nsmul']
    | true =>
      simp only [↓reduceIte, Bool.toNat_true, rawAdd_toRaw]
      rw [add_nsmul, one_nsmul, mul_nsmul', two_nsmul]

/-- `rawSmul k` agrees with `k • P` on `p256Curve`. -/
theorem rawSmul_toRaw (k : ℕ) (P : P256Point) : rawSmul k (toRaw P) = toRaw (k • P) := by
  rw [rawSmul, foldl_rawSmulStep, Cslib.BitString.binaryValue_reverse_bits]

/-- Fuel-bounded LSB-first scalar multiplication for fast kernel reduction (`decide +kernel`). -/
@[expose] def rawSmulAux : ℕ → ℕ → Option AffineNat → Option AffineNat → Option AffineNat
  | 0, _, _, acc => acc
  | fuel + 1, k, cur, acc =>
    if k == 0 then acc
    else
      let acc' := if k % 2 == 1 then rawAdd acc cur else acc
      rawSmulAux fuel (k / 2) (rawAdd cur cur) acc'

/-- `rawSmulAux` agrees with `acc + k • cur` whenever `k < 2 ^ fuel`. -/
theorem rawSmulAux_toRaw : ∀ (fuel k : ℕ) (cur acc : P256Point),
    k < 2 ^ fuel → rawSmulAux fuel k (toRaw cur) (toRaw acc) = toRaw (acc + k • cur)
  | 0, k, cur, acc, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simp [rawSmulAux]
  | fuel + 1, k, cur, acc, hk => by
    unfold rawSmulAux
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · have hkdiv : k / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hk
        omega
      have hdivmod : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
      simp only [beq_iff_eq, hk0, ↓reduceIte]
      split_ifs with hodd
      · rw [rawAdd_toRaw, rawAdd_toRaw,
          rawSmulAux_toRaw fuel (k / 2) (cur + cur) (acc + cur) hkdiv]
        congr 1
        conv_rhs => rw [hdivmod, hodd]
        rw [add_nsmul, one_nsmul, nsmul_add, mul_nsmul', two_nsmul]
        abel
      · have heven : k % 2 = 0 := by omega
        rw [rawAdd_toRaw, rawSmulAux_toRaw fuel (k / 2) (cur + cur) acc hkdiv]
        congr 1
        conv_rhs => rw [hdivmod, heven]
        rw [add_zero, nsmul_add, mul_nsmul', two_nsmul]

/-- The NIST P-256 basepoint `G` has order dividing `p256N`: `p256N • G = 0`. -/
theorem p256N_smul_G : p256N • G = 0 := by
  apply toRaw_injective
  rw [toRaw_zero]
  have hlt : p256N < 2 ^ 256 := by decide
  have haux := rawSmulAux_toRaw 256 p256N G 0 hlt
  rw [zero_add, toRaw_zero, toRaw_G] at haux
  rw [← haux]
  decide +kernel

/-! ### Square roots in `Fp256` and canonical SEC 1 point serialization -/

/-- Square-root exponent `(p256P + 1) / 4` (valid because `p256P ≡ 3 (mod 4)`). -/
@[expose] def sqrtExp : ℕ := (p256P + 1) / 4

/-- Candidate square root `a ^ ((p256P + 1) / 4)` in `Fp256`, evaluated via `Nat.powMod`. -/
@[expose] def sqrtFp256 (a : Fp256) : Fp256 :=
  (Nat.powMod a.val sqrtExp p256P : Fp256)

/-- `sqrtFp256 a` equals `a ^ sqrtExp` in `Fp256`. -/
theorem sqrtFp256_eq_pow (a : Fp256) : sqrtFp256 a = a ^ sqrtExp := by
  simp only [sqrtFp256, Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val]

/-- Whenever `a : Fp256` is a square, `(sqrtFp256 a) ^ 2 = a`. -/
theorem sqrtFp256_sq_of_isSquare {a : Fp256} (ha : IsSquare a) : (sqrtFp256 a) ^ 2 = a := by
  rcases ha with ⟨r, rfl⟩
  rw [sqrtFp256_eq_pow, ← pow_two, ← pow_mul, ← pow_mul]
  by_cases hr : r = 0
  · subst hr
    have hpos : 2 * (sqrtExp * 2) ≠ 0 := by decide
    simp [zero_pow hpos]
  · have hexp : 2 * (sqrtExp * 2) = (p256P - 1) + 2 := by decide
    rw [hexp, pow_add, ZMod.pow_card_sub_one_eq_one hr, one_mul]

/-- An element `a : Fp256` is a square if and only if `(sqrtFp256 a) ^ 2 = a`. -/
theorem isSquare_iff_sqrtFp256_sq (a : Fp256) : IsSquare a ↔ (sqrtFp256 a) ^ 2 = a :=
  ⟨sqrtFp256_sq_of_isSquare, fun h => ⟨sqrtFp256 a, by rw [← pow_two, h]⟩⟩

/-- Canonical SEC 1 uncompressed point encoding: `[0x00]` for infinity, `0x04 || x || y` (65 bytes)
for finite affine points. -/
@[expose] def encodeUncompressed : P256Point → List Byte
  | 0 => [0x00]
  | .some x y _ =>
    0x04 :: ((natToFixedBytesBE 32 x.val).toList ++ (natToFixedBytesBE 32 y.val).toList)

/-- Canonical SEC 1 compressed point encoding: `[0x00]` for infinity, `(0x02 | 0x03) || x`
(33 bytes) for finite affine points, where `0x02` denotes even `y.val` and `0x03` denotes odd. -/
@[expose] def encodeCompressed : P256Point → List Byte
  | 0 => [0x00]
  | .some x y _ =>
    (if y.val % 2 == 0 then 0x02 else 0x03) :: (natToFixedBytesBE 32 x.val).toList

/-- `encodeUncompressed 0 = [0x00]`. -/
@[simp, scoped grind =] theorem encodeUncompressed_zero : encodeUncompressed 0 = [0x00] := rfl

/-- `encodeCompressed 0 = [0x00]`. -/
@[simp, scoped grind =] theorem encodeCompressed_zero : encodeCompressed 0 = [0x00] := rfl

/-- Byte length of `encodeUncompressed`: `1` for infinity and `65` for finite points. -/
theorem encodeUncompressed_length (P : P256Point) :
    (encodeUncompressed P).length = if P = 0 then 1 else 65 := by
  cases P with
  | zero => rfl
  | some _ _ _ => simp [encodeUncompressed]

/-- Byte length of `encodeCompressed`: `1` for infinity and `33` for finite points. -/
theorem encodeCompressed_length (P : P256Point) :
    (encodeCompressed P).length = if P = 0 then 1 else 33 := by
  cases P with
  | zero => rfl
  | some _ _ _ => simp [encodeCompressed]

/-- Canonical SEC 1 point decoder accepting `[0x00]`, 33-byte compressed encodings (`0x02`/`0x03`),
and 65-byte uncompressed encodings (`0x04`), rejecting non-canonical coordinates (`≥ p256P`),
off-curve coordinates, and malformed prefixes or lengths. -/
@[expose] def decodeSEC1 : List Byte → Option P256Point
  | [0x00] => some 0
  | 0x04 :: rest =>
    if rest.length == 64 then
      let xNat := os2ip (rest.take 32)
      let yNat := os2ip (rest.drop 32)
      if xNat < p256P ∧ yNat < p256P then
        let x : Fp256 := (xNat : Fp256)
        let y : Fp256 := (yNat : Fp256)
        if hEq : P256Affine.Equation x y then
          some (.some x y ((P256Affine_nonsingular_iff x y).mpr hEq))
        else none
      else none
    else none
  | tag :: rest =>
    if (tag == 0x02 || tag == 0x03) && rest.length == 32 then
      let xNat := os2ip rest
      if xNat < p256P then
        let x : Fp256 := (xNat : Fp256)
        let rhs : Fp256 := x ^ 3 + p256A * x + p256B
        let y0 : Fp256 := sqrtFp256 rhs
        if hsq : y0 ^ 2 = rhs then
          let wantOdd : Bool := tag == 0x03
          let y : Fp256 := if (y0.val % 2 == 1) == wantOdd then y0 else -y0
          if (y.val % 2 == 1) == wantOdd then
            have hEq : P256Affine.Equation x y := by
              rw [P256Affine_equation_iff]
              dsimp only [y]
              split_ifs <;> simpa [neg_sq] using hsq
            some (.some x y ((P256Affine_nonsingular_iff x y).mpr hEq))
          else none
        else none
      else none
    else none
  | [] => none

/-- The empty byte list is rejected by `decodeSEC1`. -/
@[simp, scoped grind =] theorem decodeSEC1_nil : decodeSEC1 [] = none := rfl

/-- Decoding an uncompressed SEC 1 encoding always recovers the exact point. -/
@[simp, scoped grind =] theorem decodeSEC1_encodeUncompressed (P : P256Point) :
    decodeSEC1 (encodeUncompressed P) = some P := by
  cases P with
  | zero => rfl
  | some x y h =>
    have hxlt : x.val < 256 ^ 32 := lt_trans (ZMod.val_lt x) p256P_lt_two_pow_256
    have hylt : y.val < 256 ^ 32 := lt_trans (ZMod.val_lt y) p256P_lt_two_pow_256
    have htake : ((natToFixedBytesBE 32 x.val).toList ++
        (natToFixedBytesBE 32 y.val).toList).take 32 = (natToFixedBytesBE 32 x.val).toList := by
      simp
    have hdrop : ((natToFixedBytesBE 32 x.val).toList ++
        (natToFixedBytesBE 32 y.val).toList).drop 32 = (natToFixedBytesBE 32 y.val).toList := by
      simp
    have hxos : os2ip (natToFixedBytesBE 32 x.val).toList = x.val := by
      rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt hxlt]
    have hyos : os2ip (natToFixedBytesBE 32 y.val).toList = y.val := by
      rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt hylt]
    have heq : P256Affine.Equation x y := (P256Affine_nonsingular_iff x y).mp h
    simp only [encodeUncompressed, decodeSEC1, List.length_append, FixedBytes.length_toList,
      beq_self_eq_true, ↓reduceIte, htake, hdrop, hxos, hyos, ZMod.val_lt, and_self,
      ZMod.natCast_zmod_val, heq, ↓reduceDIte]

private theorem neg_val_parity_ne {y : Fp256} (hy : y ≠ 0) :
    (-y).val % 2 ≠ y.val % 2 := by
  have hypos : 0 < y.val := Nat.pos_of_ne_zero fun h0 =>
    hy (ZMod.val_injective p256P (by simpa using h0))
  have hylt : y.val < p256P := ZMod.val_lt y
  have hneg : (-y).val = p256P - y.val := by
    rw [ZMod.neg_val' y, Nat.mod_eq_of_lt (by omega)]
  have hpodd : p256P % 2 = 1 := by decide
  omega

private theorem decodeSEC1_cons_of_ne (tag : Byte) (rest : List Byte)
    (h00 : ¬(tag = 0x00 ∧ rest = [])) (h04 : tag ≠ 0x04) :
    decodeSEC1 (tag :: rest) =
      if (tag == 0x02 || tag == 0x03) && rest.length == 32 then
        let xNat := os2ip rest
        if xNat < p256P then
          let x : Fp256 := (xNat : Fp256)
          let rhs : Fp256 := x ^ 3 + p256A * x + p256B
          let y0 : Fp256 := sqrtFp256 rhs
          if hsq : y0 ^ 2 = rhs then
            let wantOdd : Bool := tag == 0x03
            let y : Fp256 := if (y0.val % 2 == 1) == wantOdd then y0 else -y0
            if (y.val % 2 == 1) == wantOdd then
              have hEq : P256Affine.Equation x y := by
                rw [P256Affine_equation_iff]
                dsimp only [y]
                split_ifs <;> simpa [neg_sq] using hsq
              some (.some x y ((P256Affine_nonsingular_iff x y).mpr hEq))
            else none
          else none
        else none
      else none := by
  cases rest with
  | nil =>
    have ht0 : tag ≠ 0x00 := fun ht => h00 ⟨ht, rfl⟩
    unfold decodeSEC1
    split <;> simp_all
  | cons _ _ =>
    unfold decodeSEC1
    split <;> simp_all

/-- Decoding a compressed SEC 1 encoding always recovers the exact point. -/
@[simp, scoped grind =] theorem decodeSEC1_encodeCompressed (P : P256Point) :
    decodeSEC1 (encodeCompressed P) = some P := by
  cases P with
  | zero => rfl
  | some x y h =>
    have hxlt : x.val < 256 ^ 32 := lt_trans (ZMod.val_lt x) p256P_lt_two_pow_256
    have hxos : os2ip (natToFixedBytesBE 32 x.val).toList = x.val := by
      rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt hxlt]
    have heq : y ^ 2 = x ^ 3 + p256A * x + p256B :=
      (P256Affine_equation_iff x y).mp ((P256Affine_nonsingular_iff x y).mp h)
    have hsq : (sqrtFp256 (x ^ 3 + p256A * x + p256B)) ^ 2 = x ^ 3 + p256A * x + p256B :=
      sqrtFp256_sq_of_isSquare ⟨y, by rw [← pow_two, heq]⟩
    set y0 := sqrtFp256 (x ^ 3 + p256A * x + p256B)
    have hy0_cases : y0 = y ∨ y0 = -y := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans heq.symm)
    have hlen : (natToFixedBytesBE 32 x.val).toList.length = 32 := FixedBytes.length_toList _
    by_cases heven : y.val % 2 = 0
    · have hpick : (if ((y0.val % 2 == 1) == false) = true then y0 else -y0) = y := by
        rcases hy0_cases with hy0 | hy0
        · rw [hy0]; simp [heven]
        · rw [hy0]
          by_cases hyz : y = 0
          · subst hyz; simp
          · have hpar := neg_val_parity_ne hyz
            have hodd : (-y).val % 2 = 1 := by omega
            simp [hodd]
      have h02 : decodeSEC1 (0x02 :: (natToFixedBytesBE 32 x.val).toList) =
          some (.some x y h) := by
        rw [decodeSEC1_cons_of_ne 0x02 _ (by intro ⟨hc, _⟩; exact absurd hc (by decide))
          (by decide)]
        have hcond : (((0x02 : Byte) == 0x02 || (0x02 : Byte) == 0x03) &&
            ((natToFixedBytesBE 32 x.val).toList.length == 32)) = true := by
          simp [hlen]
        have htag3 : ((0x02 : Byte) == 0x03) = false := by decide
        rw [ite_eq_left hcond]
        dsimp only
        rw [hxos, ite_eq_left (ZMod.val_lt x), ZMod.natCast_zmod_val, dite_eq_left hsq, htag3]
        dsimp only [y0] at hpick
        simp only [hpick, heven, show ((0 : ℕ) == 1) = false by decide, beq_self_eq_true,
          ↓reduceIte]
      simpa only [encodeCompressed, beq_iff_eq, heven, ↓reduceIte] using h02
    · have hodd : y.val % 2 = 1 := by omega
      have hyne : y ≠ 0 := by
        intro hy0; subst hy0; simp at hodd
      have hpick : (if ((y0.val % 2 == 1) == true) = true then y0 else -y0) = y := by
        rcases hy0_cases with hy0 | hy0
        · rw [hy0]; simp [hodd]
        · rw [hy0]
          have hpar := neg_val_parity_ne hyne
          have hneven : (-y).val % 2 = 0 := by omega
          simp [hneven]
      have h03 : decodeSEC1 (0x03 :: (natToFixedBytesBE 32 x.val).toList) =
          some (.some x y h) := by
        rw [decodeSEC1_cons_of_ne 0x03 _ (by intro ⟨hc, _⟩; exact absurd hc (by decide))
          (by decide)]
        have hcond : (((0x03 : Byte) == 0x02 || (0x03 : Byte) == 0x03) &&
            ((natToFixedBytesBE 32 x.val).toList.length == 32)) = true := by
          simp [hlen]
        have htag3 : ((0x03 : Byte) == 0x03) = true := by decide
        rw [ite_eq_left hcond]
        dsimp only
        rw [hxos, ite_eq_left (ZMod.val_lt x), ZMod.natCast_zmod_val, dite_eq_left hsq, htag3]
        dsimp only [y0] at hpick
        simp only [hpick, hodd, beq_self_eq_true, ↓reduceIte]
      simpa only [encodeCompressed, beq_iff_eq, heven, ↓reduceIte] using h03

/-- Complete characterization of `decodeSEC1`: a byte string decodes to `P` if and only if it is
the canonical uncompressed or canonical compressed SEC 1 encoding of `P`. Every malformed,
non-canonical (`≥ p256P`), wrong-length, or off-curve byte string is rejected (`none`). -/
theorem decodeSEC1_eq_some_iff (bs : List Byte) (P : P256Point) :
    decodeSEC1 bs = some P ↔ bs = encodeUncompressed P ∨ bs = encodeCompressed P := by
  constructor
  · intro h
    cases bs with
    | nil => simp [decodeSEC1] at h
    | cons tag rest =>
      by_cases h00 : tag = 0x00 ∧ rest = []
      · rcases h00 with ⟨rfl, rfl⟩
        simp only [decodeSEC1, Option.some.injEq] at h
        subst h
        exact Or.inl rfl
      · by_cases h04 : tag = 0x04
        · subst h04
          simp only [decodeSEC1] at h
          split_ifs at h with hlen hlt hEq
          · simp only [Option.some.injEq] at h
            subst h
            left
            have hlen64 : rest.length = 64 := beq_iff_eq.mp hlen
            have htake_len : (rest.take 32).length = 32 := by simp [hlen64]
            have hdrop_len : (rest.drop 32).length = 32 := by simp [hlen64]
            have hxt : (natToFixedBytesBE 32 ((os2ip (rest.take 32) : Fp256).val)).toList =
                rest.take 32 := by
              rw [ZMod.val_natCast_of_lt hlt.1]
              apply os2ip_injective_of_length_eq (by simp [htake_len])
              rw [os2ip_natToFixedBytesBE,
                Nat.mod_eq_of_lt (lt_trans hlt.1 p256P_lt_two_pow_256)]
            have hyt : (natToFixedBytesBE 32 ((os2ip (rest.drop 32) : Fp256).val)).toList =
                rest.drop 32 := by
              rw [ZMod.val_natCast_of_lt hlt.2]
              apply os2ip_injective_of_length_eq (by simp [hdrop_len])
              rw [os2ip_natToFixedBytesBE,
                Nat.mod_eq_of_lt (lt_trans hlt.2 p256P_lt_two_pow_256)]
            simp only [encodeUncompressed, hxt, hyt, List.take_append_drop]
        · rw [decodeSEC1_cons_of_ne tag rest h00 h04] at h
          by_cases hcond : ((tag == 0x02 || tag == 0x03) && rest.length == 32) = true
          · rw [ite_eq_left hcond] at h
            by_cases hlt : os2ip rest < p256P
            · rw [ite_eq_left hlt] at h
              set x : Fp256 := (os2ip rest : Fp256)
              set rhs : Fp256 := x ^ 3 + p256A * x + p256B
              set y0 : Fp256 := sqrtFp256 rhs
              by_cases hsq : y0 ^ 2 = rhs
              · rw [dite_eq_left hsq] at h
                set wantOdd : Bool := tag == 0x03
                set y : Fp256 := if (y0.val % 2 == 1) == wantOdd then y0 else -y0
                by_cases hpar : ((y.val % 2 == 1) == wantOdd) = true
                · rw [ite_eq_left hpar] at h
                  simp only [Option.some.injEq] at h
                  rw [← h]
                  right
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
                  have hlen32 : rest.length = 32 := hcond.2
                  have hxt : (natToFixedBytesBE 32 x.val).toList = rest := by
                    rw [show x.val = os2ip rest from ZMod.val_natCast_of_lt hlt]
                    apply os2ip_injective_of_length_eq (by simp [hlen32])
                    rw [os2ip_natToFixedBytesBE,
                      Nat.mod_eq_of_lt (lt_trans hlt p256P_lt_two_pow_256)]
                  simp only [encodeCompressed, hxt, List.cons.injEq, and_true]
                  change tag = if y.val % 2 == 0 then 0x02 else 0x03
                  rcases hcond.1 with htag2 | htag3
                  · have hw : wantOdd = false := by simp [wantOdd, htag2]
                    rw [hw, beq_false, Bool.not_eq_true', beq_eq_false_iff_ne] at hpar
                    have hev : y.val % 2 = 0 := by omega
                    simp [htag2, hev]
                  · have ht3 : tag = 0x03 := beq_iff_eq.mp htag3
                    have hw : wantOdd = true := htag3
                    rw [hw, beq_true, beq_iff_eq] at hpar
                    have hne0 : ¬(y.val % 2 = 0) := by omega
                    simp [ht3, hne0]
                · rw [ite_eq_right hpar] at h; cases h
              · rw [dite_eq_right hsq] at h; cases h
            · rw [ite_eq_right hlt] at h; cases h
          · rw [ite_eq_right hcond] at h; cases h
  · rintro (rfl | rfl)
    · exact decodeSEC1_encodeUncompressed P
    · exact decodeSEC1_encodeCompressed P

/-! ### Prime-order subgroup and `PrimeOrderGroupFamily` instance -/

/-- The cyclic prime-order subgroup of NIST P-256 generated by the standard basepoint `G`. -/
abbrev P256Subgroup : Type := AddSubgroup.zmultiples G

/-- The additive order of the NIST P-256 basepoint `G` is `p256N`. -/
theorem addOrderOf_G : addOrderOf G = p256N :=
  addOrderOf_eq_prime p256N_smul_G G_ne_zero

/-- The cardinality of `P256Subgroup` is `p256N`. -/
theorem card_P256Subgroup : Nat.card P256Subgroup = p256N := by
  rw [Nat.card_zmultiples, addOrderOf_G]

/-- Every element of `P256Subgroup` has order dividing `p256N`. -/
theorem nsmul_p256N (x : P256Subgroup) : p256N • x = 0 := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp x.property
  ext
  rw [AddSubgroup.coe_nsmul, ← hk, ZeroMemClass.coe_zero, ← natCast_zsmul, smul_comm,
    natCast_zsmul, p256N_smul_G]
  exact smul_zero (M := ℤ) (A := P256Point) k

instance : Module (ZMod p256N) P256Subgroup :=
  AddCommMonoid.zmodModule nsmul_p256N

/-- The canonical generator of `P256Subgroup`. -/
@[expose] def subgroupGenerator : P256Subgroup :=
  ⟨G, AddSubgroup.mem_zmultiples G⟩

/-- The canonical generator of `P256Subgroup` is nonzero. -/
theorem subgroupGenerator_ne_zero : subgroupGenerator ≠ 0 := fun h =>
  G_ne_zero (congrArg Subtype.val h)

/-- Canonical bit-string encoding of `P256Subgroup` elements via `encRawPoint`. -/
@[expose] def encodeSubgroup (_ : Unit) (P : P256Subgroup) : List Bool :=
  encRawPoint (toRaw P.val)

/-- `encodeSubgroup` is injective. -/
theorem encodeSubgroup_injective (d : Unit) : Function.Injective (encodeSubgroup d) :=
  fun _ _ h => Subtype.ext (toRaw_injective (encRawPoint.injective h))

/-- Word-level P-256 addition on `encRawPoint`-encoded words. -/
@[expose] def wordAdd : Unit × List Bool × List Bool → List Bool
  | (_, w₁, w₂) => encRawPoint (rawAdd (decRawPoint.decode w₁) (decRawPoint.decode w₂))

/-- `wordAdd` agrees with group addition on encoded `P256Subgroup` elements. -/
theorem wordAdd_encode (d : Unit) (x y : P256Subgroup) :
    wordAdd (d, encodeSubgroup d x, encodeSubgroup d y) = encodeSubgroup d (x + y) := by
  simp only [wordAdd, encodeSubgroup, decRawPoint.decode_enc, AddSubgroup.coe_add, rawAdd_toRaw]

/-- Word-level P-256 scalar multiplication on `encRawPoint`-encoded words. -/
@[expose] def wordSmul : Unit × ℕ × List Bool → List Bool
  | (_, a, w) => encRawPoint (rawSmul a (decRawPoint.decode w))

/-- `wordSmul` agrees with `ZMod p256N`-scalar multiplication on encoded `P256Subgroup`
elements. -/
theorem wordSmul_encode (d : Unit) (a : ℕ) (x : P256Subgroup) :
    wordSmul (d, a, encodeSubgroup d x) = encodeSubgroup d ((a : ZMod p256N) • x) := by
  rw [Nat.cast_smul_eq_nsmul]
  simp only [wordSmul, encodeSubgroup, decRawPoint.decode_enc, AddSubgroup.coe_nsmul, rawSmul_toRaw]

private theorem computableInPolyTime_modSub :
    ComputableInPolyTime (fun p : ℕ × ℕ => modSub p.1 p.2) (encProd encNat encNat) encNat := by
  realize_ppt [modSub]

private theorem computableInPolyTime_modInv :
    ComputableInPolyTime modInv encNat encNat := by
  have hpow : ComputableInPolyTime (fun x : ℕ => (x % p256P) ^ (p256P - 2) % p256P)
      encNat encNat :=
    ComputableInPolyTime.binary_powMod (by realize_ppt) (.const (p256P - 2)) (.const p256P)
      fun _ => p256P_prime.pos
  exact hpow.of_enc_eq fun x => congrArg encNat (by simp [modInv, Nat.powMod_def])

private theorem computableInPolyTime_rawNorm :
    ComputableInPolyTime rawNorm encRawPoint encRawPoint := by
  realize_ppt [rawNorm]

private theorem computableInPolyTime_rawAddFromSlope :
    ComputableInPolyTime
      (fun p : AffineNat × AffineNat => rawAddFromSlope p.1.x p.1.y p.2.x p.2.y)
      (encProd encAffineNat encAffineNat) encRawPoint := by
  have _ := computableInPolyTime_modSub
  realize_ppt [rawAddFromSlope]

private theorem computableInPolyTime_rawDoubleSlope :
    ComputableInPolyTime (fun P : AffineNat => rawDoubleSlope P.x P.y)
      encAffineNat encNat := by
  have _ := computableInPolyTime_modInv
  realize_ppt [rawDoubleSlope]

private theorem computableInPolyTime_rawSecantSlope :
    ComputableInPolyTime
      (fun p : AffineNat × AffineNat => rawSecantSlope p.1.x p.1.y p.2.x p.2.y)
      (encProd encAffineNat encAffineNat) encNat := by
  have _ := computableInPolyTime_modSub
  have _ := computableInPolyTime_modInv
  realize_ppt [rawSecantSlope]

private theorem computableInPolyTime_rawAddAffine :
    ComputableInPolyTime (fun p : AffineNat × AffineNat => rawAddAffine p.1 p.2)
      (encProd encAffineNat encAffineNat) encRawPoint := by
  have harg1 : ComputableInPolyTime
      (fun p : AffineNat × AffineNat => AffineNat.mk (p.1.x % p256P) (p.1.y % p256P))
      (encProd encAffineNat encAffineNat) encAffineNat := by realize_ppt
  have harg2 : ComputableInPolyTime
      (fun p : AffineNat × AffineNat => AffineNat.mk (p.2.x % p256P) (p.2.y % p256P))
      (encProd encAffineNat encAffineNat) encAffineNat := by realize_ppt
  have hdbl := computableInPolyTime_rawDoubleSlope.comp harg1
  have hsec := computableInPolyTime_rawSecantSlope.comp (harg1.prod harg2)
  have hdblPair : ComputableInPolyTime
      (fun p : AffineNat × AffineNat =>
        AffineNat.mk (p.2.x % p256P) (rawDoubleSlope (p.1.x % p256P) (p.1.y % p256P)))
      (encProd encAffineNat encAffineNat) encAffineNat := by
    have _ := hdbl
    realize_ppt
  have hsecPair : ComputableInPolyTime
      (fun p : AffineNat × AffineNat =>
        AffineNat.mk (p.2.x % p256P)
          (rawSecantSlope (p.1.x % p256P) (p.1.y % p256P) (p.2.x % p256P) (p.2.y % p256P)))
      (encProd encAffineNat encAffineNat) encAffineNat := by
    have _ := hsec
    realize_ppt
  have hbranchDbl := computableInPolyTime_rawAddFromSlope.comp (harg1.prod hdblPair)
  have hbranchSec := computableInPolyTime_rawAddFromSlope.comp (harg1.prod hsecPair)
  have hcEqX : ComputableInPolyTime
      (fun p : AffineNat × AffineNat => (p.1.x % p256P) == (p.2.x % p256P))
      (encProd encAffineNat encAffineNat) encBool := by realize_ppt
  have hcSumY : ComputableInPolyTime
      (fun p : AffineNat × AffineNat => (p.1.y % p256P + p.2.y % p256P) % p256P == 0)
      (encProd encAffineNat encAffineNat) encBool := by realize_ppt
  exact (hcEqX.ite (hcSumY.ite (.const none) hbranchDbl) hbranchSec).of_enc_eq fun p => by
    simp only [rawAddAffine, Function.comp_def]

private theorem computableInPolyTime_rawAdd :
    ComputableInPolyTime (fun p : Option AffineNat × Option AffineNat => rawAdd p.1 p.2)
      (encProd encRawPoint encRawPoint) encRawPoint := by
  have _ := computableInPolyTime_rawNorm
  have _ := computableInPolyTime_rawAddAffine
  realize_ppt [rawAdd]

/-- `wordAdd` is computable in polynomial time. -/
theorem computableInPolyTime_wordAdd :
    ComputableInPolyTime wordAdd (encDescBitsPair encUnit) encBits := by
  have hdec1 :
      ComputableInPolyTime (fun p : Unit × List Bool × List Bool => decRawPoint.decode p.2.1)
        (encDescBitsPair encUnit) encRawPoint :=
    decRawPoint.computableInPolyTime.comp (by realize_ppt)
  have hdec2 :
      ComputableInPolyTime (fun p : Unit × List Bool × List Bool => decRawPoint.decode p.2.2)
        (encDescBitsPair encUnit) encRawPoint :=
    decRawPoint.computableInPolyTime.comp (by realize_ppt)
  have hraw : ComputableInPolyTime
      (fun p : Unit × List Bool × List Bool =>
        rawAdd (decRawPoint.decode p.2.1) (decRawPoint.decode p.2.2))
      (encDescBitsPair encUnit) encRawPoint :=
    computableInPolyTime_rawAdd.comp (hdec1.prod hdec2)
  exact hraw.of_enc_eq fun _ => rfl

private theorem length_encRawPoint_of_rawBounded {P : Option AffineNat} (h : RawBounded P) :
    (encRawPoint P).length ≤ (2 * (encNat p256P).length + 1) + (encNat p256P).length + 1 := by
  apply length_encOption_le encAffineNat
  intro A hA
  subst hA
  have hx : (encNat A.x).length ≤ (encNat p256P).length := length_encNat_mono (Nat.le_of_lt h.1)
  have hy : (encNat A.y).length ≤ (encNat p256P).length := length_encNat_mono (Nat.le_of_lt h.2)
  simp only [encAffineNat_apply, length_encProd]
  omega

/-- `wordSmul` is computable in polynomial time. -/
theorem computableInPolyTime_wordSmul :
    ComputableInPolyTime wordSmul (encProd encUnit (encProd encNat encBits)) encBits := by
  have hadd := computableInPolyTime_rawAdd
  have hstep : ComputableInPolyTime
      (fun p : (Option AffineNat × Option AffineNat) × Bool => rawSmulStep p.1.1 p.1.2 p.2)
      (encProd (encProd encRawPoint encRawPoint) encBool) encRawPoint := by
    have _ := hadd
    realize_ppt [rawSmulStep]
  have hpar : ComputableInPolyTime
      (fun p : Unit × ℕ × List Bool => rawNorm (decRawPoint.decode p.2.2))
      (encProd encUnit (encProd encNat encBits)) encRawPoint :=
    computableInPolyTime_rawNorm.comp (decRawPoint.computableInPolyTime.comp (by realize_ppt))
  have hlist : ComputableInPolyTime
      (fun p : Unit × ℕ × List Bool => p.2.1.bits.reverse)
      (encProd encUnit (encProd encNat encBits)) encBits := by
    realize_ppt
  let C : ℕ := (2 * (encNat p256P).length + 1) + (encNat p256P).length + 1
  have hfold : ComputableInPolyTime
      (fun p : Unit × ℕ × List Bool =>
        p.2.1.bits.reverse.foldl (rawSmulStep (rawNorm (decRawPoint.decode p.2.2))) none)
      (encProd encUnit (encProd encNat encBits)) encRawPoint :=
    ComputableInPolyTime.foldlWith_inv
      (encP := encRawPoint) (encA := encBool) (encL := encBits) (encB := encRawPoint)
      hpar hlist (.const none) hstep
      (inv := fun _ acc => RawBounded acc)
      (hbase := fun _ => trivial)
      (hstep_inv := fun _ acc b _ _ => by
        dsimp only [rawSmulStep]
        split_ifs
        · exact rawBounded_rawAdd _ _
        · exact rawBounded_rawAdd _ _)
      (size := fun _ => C)
      (hsize := PolyBounded.const C)
      (hbound := fun _ acc hacc => length_encRawPoint_of_rawBounded hacc)
  exact hfold.of_enc_eq fun p => rfl

/-- NIST P-256 (`P256Subgroup`) packaged as a `Cslib.Crypto.PrimeOrderGroupFamily`. -/
@[expose] def p256GroupFamily : Cslib.Crypto.PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := encUnit
  order _ := p256N
  prime_order _ := p256N_prime
  Carrier _ := P256Subgroup
  generator _ := subgroupGenerator
  card_carrier _ := card_P256Subgroup
  generator_ne_zero _ := subgroupGenerator_ne_zero
  encode := encodeSubgroup
  encode_injective := encodeSubgroup_injective
  add := wordAdd
  add_encode := wordAdd_encode
  smul := wordSmul
  smul_encode := wordSmul_encode
  computableInPolyTime_order := .const p256N
  computableInPolyTime_generator := .const (encodeSubgroup () subgroupGenerator)
  computableInPolyTime_add := computableInPolyTime_wordAdd
  computableInPolyTime_smul := computableInPolyTime_wordSmul

end Cslib.Crypto.P256
