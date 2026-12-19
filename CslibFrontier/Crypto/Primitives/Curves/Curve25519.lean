/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Montgomery
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Curve25519 and the X25519 Diffie–Hellman function

This module formalizes the Montgomery curve `curve25519` and the `X25519` Diffie–Hellman function
specified in RFC 7748 [LangleyHamburgTurner2016], Sections 4.1, 5, and 6.1.

The underlying prime `p25519 = 2 ^ 255 - 19` is kernel-verified prime via `Cslib.Pratt`
(`p25519_prime`), giving the finite field `Fp25519 := ZMod p25519`. The Montgomery curve
`v² = u³ + 486662 u² + u` is instantiated directly on `MontgomeryCurve Fp25519` (`curve25519`),
together with its canonical base point `(9, basePointV)`.

The executable RFC 7748 Section 5 codecs (`decodeLittleEndian`, `encodeLittleEndian`,
`clampScalar`, `clampScalarBytes`, `decodeScalar25519`, `decodeUCoordinate`, `encodeUCoordinate`)
and constant-structure Montgomery ladder (`montgomeryLadder`, `x25519`, `x25519KeyGen`,
`x25519SharedSecret`) operate over `Nat` arithmetic modulo `p25519` using `Nat.powMod` so that
official RFC 7748 test vectors evaluate directly in the kernel. Every step of the Montgomery
ladder is proved to preserve the projective `u`-coordinate representation `RepresentsU` on
`curve25519.toWeierstrass.toAffine.Point`, establishing `montgomeryLadder_eq_uCoord`:
for every scalar `k` and affine point `P₁ = (u₁, v₁)` with `u₁ ≠ 0`, `montgomeryLadder k u₁.val`
computes the exact `u`-coordinate of `(k % 2 ^ 255) • P₁`.

## Main definitions

* `Cslib.Crypto.Curve25519.p25519`, `Cslib.Crypto.Curve25519.Fp25519`: the Curve25519 prime
  `2 ^ 255 - 19` and its prime field `ZMod p25519`.
* `Cslib.Crypto.Curve25519.fpAdd`, `Cslib.Crypto.Curve25519.fpSub`,
  `Cslib.Crypto.Curve25519.fpMul`, `Cslib.Crypto.Curve25519.fpSq`,
  `Cslib.Crypto.Curve25519.fpPow`, `Cslib.Crypto.Curve25519.fpInv`: executable `Nat` arithmetic
  modulo `p25519`.
* `Cslib.Crypto.Curve25519.curve25519`, `Cslib.Crypto.Curve25519.basePoint`,
  `Cslib.Crypto.Curve25519.basePointWeierstrass`: the Curve25519 Montgomery curve and its
  RFC 7748 Section 4.1 base point.
* `Cslib.Crypto.Curve25519.decodeLittleEndian`, `Cslib.Crypto.Curve25519.encodeLittleEndian`:
  little-endian byte-list integer codecs.
* `Cslib.Crypto.Curve25519.clampScalar`, `Cslib.Crypto.Curve25519.clampScalarBytes`,
  `Cslib.Crypto.Curve25519.decodeScalar25519`, `Cslib.Crypto.Curve25519.decodeUCoordinate`,
  `Cslib.Crypto.Curve25519.encodeUCoordinate`: RFC 7748 Section 5 scalar clamping and
  `u`-coordinate serialization.
* `Cslib.Crypto.Curve25519.LadderState`, `Cslib.Crypto.Curve25519.ladderStep`,
  `Cslib.Crypto.Curve25519.montgomeryLadder`, `Cslib.Crypto.Curve25519.x25519Base`,
  `Cslib.Crypto.Curve25519.x25519`, `Cslib.Crypto.Curve25519.x25519KeyGen`,
  `Cslib.Crypto.Curve25519.x25519SharedSecret`: RFC 7748 Sections 5 and 6.1 Montgomery ladder
  and X25519 Diffie–Hellman operations.
* `Cslib.Crypto.Curve25519.uCoord`, `Cslib.Crypto.Curve25519.RepresentsU`: `u`-coordinate
  projection and projective ladder invariant on `curve25519.toWeierstrass.toAffine.Point`.

## Main results

* `Cslib.Crypto.Curve25519.p25519_prime`: kernel-checked Pratt primality proof of `2 ^ 255 - 19`.
* `Cslib.Crypto.Curve25519.decodeLittleEndian_encodeLittleEndian`,
  `Cslib.Crypto.Curve25519.encodeLittleEndian_decodeLittleEndian`: two-sided round-trip laws for
  little-endian byte codecs.
* `Cslib.Crypto.Curve25519.clampScalar_dvd_eight`, `Cslib.Crypto.Curve25519.clampScalar_form`,
  `Cslib.Crypto.Curve25519.decodeLittleEndian_clampScalarBytes`: RFC 7748 Section 5 clamping
  invariants and byte/integer agreement.
* `Cslib.Crypto.Curve25519.decodeUCoordinate_encodeUCoordinate`: round-trip law for `u`-coordinate
  encoding and decoding.
* `Cslib.Crypto.Curve25519.montgomeryLadder_eq_uCoord`: the Montgomery ladder computes the exact
  `u`-coordinate of `(k % 2 ^ 255) • P₁` on `curve25519.toWeierstrass.toAffine.Point`.
* `Cslib.Crypto.Curve25519.montgomeryLadder_comm_of_point`: Diffie–Hellman commutativity of
  `montgomeryLadder` for points whose intermediate multiples have nonzero `u`-coordinates.

## References

* [A. Langley, M. Hamburg and S. Turner, *Elliptic Curves for Security*, RFC 7748,
  January 2016][LangleyHamburgTurner2016], Sections 4.1, 5, and 6.1.
-/

public section

namespace Cslib.Crypto.Curve25519

open Cslib.Crypto WeierstrassCurve

/-! ### Prime field `Fp25519` -/

/-- The Curve25519 field prime `p = 2 ^ 255 - 19` ([LangleyHamburgTurner2016], Section 4.1). -/
@[expose] def p25519 : ℕ := 2 ^ 255 - 19

/-- 53-step Pratt primality certificate for `p25519 = 2 ^ 255 - 19`. -/
private def p25519PrattCert : List Cslib.Pratt.Step :=
  [ ⟨2, 1, []⟩,
    ⟨3, 2, [2]⟩,
    ⟨17, 3, [2, 2, 2, 2]⟩,
    ⟨7, 3, [2, 3]⟩,
    ⟨239, 7, [2, 7, 17]⟩,
    ⟨479, 13, [2, 239]⟩,
    ⟨32573, 2, [2, 2, 17, 479]⟩,
    ⟨65147, 2, [2, 32573]⟩,
    ⟨5, 2, [2, 2]⟩,
    ⟨11, 2, [2, 5]⟩,
    ⟨353, 3, [2, 2, 2, 2, 2, 11]⟩,
    ⟨29, 2, [2, 2, 7]⟩,
    ⟨59, 2, [2, 29]⟩,
    ⟨487, 3, [2, 3, 3, 3, 3, 3]⟩,
    ⟨57467, 2, [2, 59, 487]⟩,
    ⟨13, 2, [2, 2, 3]⟩,
    ⟨131, 2, [2, 5, 13]⟩,
    ⟨132049, 26, [2, 2, 2, 2, 3, 3, 7, 131]⟩,
    ⟨43, 3, [2, 3, 7]⟩,
    ⟨23, 5, [2, 11]⟩,
    ⟨3727, 3, [2, 3, 3, 3, 3, 23]⟩,
    ⟨1923133, 2, [2, 2, 3, 43, 3727]⟩,
    ⟨31, 3, [2, 3, 5]⟩,
    ⟨53, 2, [2, 2, 13]⟩,
    ⟨107, 2, [2, 53]⟩,
    ⟨37, 2, [2, 2, 3, 3]⟩,
    ⟨223, 3, [2, 3, 37]⟩,
    ⟨173, 2, [2, 2, 43]⟩,
    ⟨4153, 5, [2, 2, 2, 3, 173]⟩,
    ⟨41, 6, [2, 2, 2, 5]⟩,
    ⟨1723, 3, [2, 3, 7, 41]⟩,
    ⟨430751, 17, [2, 5, 5, 5, 1723]⟩,
    ⟨31757755568855353, 10, [2, 2, 2, 3, 31, 107, 223, 4153, 430751]⟩,
    ⟨19, 2, [2, 3, 3]⟩,
    ⟨83, 2, [2, 41]⟩,
    ⟨9463, 3, [2, 3, 19, 83]⟩,
    ⟨37853, 2, [2, 2, 9463]⟩,
    ⟨75707, 2, [2, 37853]⟩,
    ⟨2437, 2, [2, 2, 3, 7, 29]⟩,
    ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
    ⟨419, 2, [2, 11, 19]⟩,
    ⟨569003, 2, [2, 7, 97, 419]⟩,
    ⟨2773320623, 5, [2, 2437, 569003]⟩,
    ⟨72106336199, 7, [2, 13, 2773320623]⟩,
    ⟨47, 5, [2, 23]⟩,
    ⟨127, 3, [2, 3, 3, 7]⟩,
    ⟨103, 5, [2, 3, 17]⟩,
    ⟨991, 6, [2, 3, 3, 5, 11]⟩,
    ⟨8574133, 2, [2, 2, 3, 7, 103, 991]⟩,
    ⟨1919519569386763, 2, [2, 3, 7, 19, 47, 47, 127, 8574133]⟩,
    ⟨75445702479781427272750846543864801, 7,
      [2, 2, 2, 2, 2, 3, 3, 5, 5, 75707, 72106336199, 1919519569386763]⟩,
    ⟨74058212732561358302231226437062788676166966415465897661863160754340907, 2,
      [2, 3, 353, 57467, 132049, 1923133, 31757755568855353,
        75445702479781427272750846543864801]⟩,
    ⟨57896044618658097711785492504343953926634992332820282019728792003956564819949, 2,
      [2, 2, 3, 65147,
        74058212732561358302231226437062788676166966415465897661863160754340907]⟩ ]

/-- Kernel-verified primality of `p25519 = 2 ^ 255 - 19` via `Cslib.Pratt`. -/
theorem p25519_prime : Nat.Prime p25519 :=
  Cslib.Pratt.prime_of_certifies (cert := p25519PrattCert) (by decide +kernel)

/-- `Fact` instance for primality of `p25519`, supplying `Field (ZMod p25519)`. -/
instance instFactPrimeP25519 : Fact p25519.Prime := ⟨p25519_prime⟩

/-- `NeZero` instance for `p25519`. -/
instance instNeZeroP25519 : NeZero p25519 := ⟨p25519_prime.ne_zero⟩

/-- The Curve25519 prime field `GF(2 ^ 255 - 19)`. -/
abbrev Fp25519 : Type := ZMod p25519

/-- `p25519` is positive. -/
theorem p25519_pos : 0 < p25519 := p25519_prime.pos

/-- `p25519` is congruent to `5` modulo `8`. -/
theorem p25519_mod_eight : p25519 % 8 = 5 := by decide

/-- `p25519` is odd. -/
theorem p25519_odd : p25519 % 2 = 1 := by decide

/-- `p25519 < 2 ^ 255`. -/
theorem p25519_lt_two_pow_255 : p25519 < 2 ^ 255 := by decide

/-- `2 ≠ 0` in `Fp25519`. -/
theorem two_ne_zero_fp25519 : (2 : Fp25519) ≠ 0 := by
  intro h
  have hdvd : p25519 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p25519).mp h
  have hle : p25519 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  exact absurd hle (by decide)

/-- The characteristic of `Fp25519` is `p25519`. -/
theorem ringChar_fp25519 : ringChar Fp25519 = p25519 := ZMod.ringChar_zmod_n p25519

/-- Helper: `Nat` values congruent modulo `p25519` have equal casts in `Fp25519`. -/
theorem natCast_fp25519_eq_iff (a b : ℕ) :
    (a : Fp25519) = (b : Fp25519) ↔ a % p25519 = b % p25519 :=
  ZMod.natCast_eq_natCast_iff' a b p25519

/-! ### Executable `Nat` field arithmetic modulo `p25519` -/

/-- Addition modulo `p25519` on `Nat`. -/
@[expose] def fpAdd (a b : ℕ) : ℕ := (a + b) % p25519

/-- Subtraction modulo `p25519` on `Nat`. -/
@[expose] def fpSub (a b : ℕ) : ℕ := (a % p25519 + p25519 - b % p25519) % p25519

/-- Multiplication modulo `p25519` on `Nat`. -/
@[expose] def fpMul (a b : ℕ) : ℕ := (a * b) % p25519

/-- Squaring modulo `p25519` on `Nat`. -/
@[expose] def fpSq (a : ℕ) : ℕ := (a * a) % p25519

/-- Modular exponentiation modulo `p25519` using `Nat.powMod`. -/
@[expose] def fpPow (a e : ℕ) : ℕ := Nat.powMod a e p25519

/-- Modular inversion modulo `p25519` via Fermat's little theorem `a ^ (p - 2) mod p`, mapping
`0` to `0` in agreement with `ZMod` field inversion. -/
@[expose] def fpInv (a : ℕ) : ℕ := Nat.powMod a (p25519 - 2) p25519

/-- `fpAdd a b` lies strictly below `p25519`. -/
theorem fpAdd_lt (a b : ℕ) : fpAdd a b < p25519 := Nat.mod_lt _ p25519_pos

/-- `fpSub a b` lies strictly below `p25519`. -/
theorem fpSub_lt (a b : ℕ) : fpSub a b < p25519 := Nat.mod_lt _ p25519_pos

/-- `fpMul a b` lies strictly below `p25519`. -/
theorem fpMul_lt (a b : ℕ) : fpMul a b < p25519 := Nat.mod_lt _ p25519_pos

/-- `fpSq a` lies strictly below `p25519`. -/
theorem fpSq_lt (a : ℕ) : fpSq a < p25519 := Nat.mod_lt _ p25519_pos

/-- `fpPow a e` lies strictly below `p25519`. -/
theorem fpPow_lt (a e : ℕ) : fpPow a e < p25519 := by
  rw [fpPow, Nat.powMod_def]
  exact Nat.mod_lt _ p25519_pos

/-- `fpInv a` lies strictly below `p25519`. -/
theorem fpInv_lt (a : ℕ) : fpInv a < p25519 := fpPow_lt a (p25519 - 2)

scoped grind_pattern fpAdd_lt => fpAdd a b
scoped grind_pattern fpSub_lt => fpSub a b
scoped grind_pattern fpMul_lt => fpMul a b
scoped grind_pattern fpSq_lt => fpSq a
scoped grind_pattern fpPow_lt => fpPow a e
scoped grind_pattern fpInv_lt => fpInv a

/-- Casting `fpAdd a b` to `Fp25519` equals `(a : Fp25519) + (b : Fp25519)`. -/
@[simp, scoped grind =] theorem natCast_fpAdd (a b : ℕ) :
    ((fpAdd a b : ℕ) : Fp25519) = (a : Fp25519) + (b : Fp25519) := by
  simp only [fpAdd, ZMod.natCast_mod, Nat.cast_add]

/-- Casting `fpSub a b` to `Fp25519` equals `(a : Fp25519) - (b : Fp25519)`. -/
@[simp, scoped grind =] theorem natCast_fpSub (a b : ℕ) :
    ((fpSub a b : ℕ) : Fp25519) = (a : Fp25519) - (b : Fp25519) := by
  have hle : b % p25519 ≤ a % p25519 + p25519 :=
    le_trans (Nat.le_of_lt (Nat.mod_lt b p25519_pos)) (Nat.le_add_left _ _)
  simp only [fpSub, ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- Casting `fpMul a b` to `Fp25519` equals `(a : Fp25519) * (b : Fp25519)`. -/
@[simp, scoped grind =] theorem natCast_fpMul (a b : ℕ) :
    ((fpMul a b : ℕ) : Fp25519) = (a : Fp25519) * (b : Fp25519) := by
  simp only [fpMul, ZMod.natCast_mod, Nat.cast_mul]

/-- Casting `fpSq a` to `Fp25519` equals `(a : Fp25519) ^ 2`. -/
@[simp, scoped grind =] theorem natCast_fpSq (a : ℕ) :
    ((fpSq a : ℕ) : Fp25519) = (a : Fp25519) ^ 2 := by
  simp only [fpSq, ZMod.natCast_mod, Nat.cast_mul, sq]

/-- Casting `fpPow a e` to `Fp25519` equals `(a : Fp25519) ^ e`. -/
@[simp, scoped grind =] theorem natCast_fpPow (a e : ℕ) :
    ((fpPow a e : ℕ) : Fp25519) = (a : Fp25519) ^ e := by
  simp only [fpPow, Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow]

/-- Casting `fpInv a` to `Fp25519` equals `(a : Fp25519)⁻¹` for every `a : ℕ` (including `0`). -/
@[simp, scoped grind =] theorem natCast_fpInv (a : ℕ) :
    ((fpInv a : ℕ) : Fp25519) = (a : Fp25519)⁻¹ := by
  change ((fpPow a (p25519 - 2) : ℕ) : Fp25519) = (a : Fp25519)⁻¹
  rw [natCast_fpPow]
  by_cases ha : (a : Fp25519) = 0
  · rw [ha, inv_zero, zero_pow (by decide : p25519 - 2 ≠ 0)]
  · have h1 : (a : Fp25519) * (a : Fp25519) ^ (p25519 - 2) = 1 := by
      calc (a : Fp25519) * (a : Fp25519) ^ (p25519 - 2)
          = (a : Fp25519) ^ (1 + (p25519 - 2)) := by rw [pow_add, pow_one]
        _ = (a : Fp25519) ^ (p25519 - 1) := by congr 1
        _ = 1 := ZMod.pow_card_sub_one_eq_one ha
    exact (inv_eq_of_mul_eq_one_right h1).symm

/-! ### The Montgomery curve `curve25519` -/

/-- The Montgomery coefficient `A = 486662` of `curve25519`
([LangleyHamburgTurner2016], Section 4.1). -/
@[expose] def montgomeryA : ℕ := 486662

/-- The Montgomery ladder constant `a24 = (A - 2) / 4 = 121665`
([LangleyHamburgTurner2016], Section 5). -/
@[expose] def a24 : ℕ := 121665

/-- `4 * a24 + 2 = montgomeryA`. -/
theorem four_mul_a24_add_two : 4 * a24 + 2 = montgomeryA := by decide

/-- The Montgomery curve `curve25519`: `v² = u³ + 486662 u² + u` over `Fp25519`
([LangleyHamburgTurner2016], Section 4.1). -/
@[expose] def curve25519 : MontgomeryCurve Fp25519 where
  A := (montgomeryA : Fp25519)
  B := 1
  nondegenerate := by
    rw [one_mul]
    intro h
    have hval : (montgomeryA ^ 2 - 4 : ℕ) % p25519 = 0 := by
      have hcast : ((montgomeryA ^ 2 - 4 : ℕ) : Fp25519) = 0 := by
        rw [Nat.cast_sub (by decide : 4 ≤ montgomeryA ^ 2), Nat.cast_pow, Nat.cast_ofNat]
        exact h
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast |> Nat.mod_eq_zero_of_dvd
    exact absurd hval (by decide)

/-- The `u`-coordinate `9` of the Curve25519 base point
([LangleyHamburgTurner2016], Section 4.1). -/
@[expose] def basePointU : ℕ := 9

/-- The `v`-coordinate of the Curve25519 base point
([LangleyHamburgTurner2016], Section 4.1). -/
@[expose] def basePointV : ℕ :=
  14781619447589544791020593568409986887264606134616475288964881837755586237401

/-- `(basePointU, basePointV)` lies on `curve25519`. -/
theorem basePoint_equation : curve25519.Equation (basePointU : Fp25519) (basePointV : Fp25519) := by
  simp only [MontgomeryCurve.Equation, curve25519, one_mul]
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add,
    ← Nat.cast_add, natCast_fp25519_eq_iff]
  decide +kernel

/-- The canonical Curve25519 base point `(9, basePointV)` on `curve25519`. -/
@[expose] def basePoint : curve25519.Point :=
  .some (basePointU : Fp25519) (basePointV : Fp25519) basePoint_equation

/-- `curve25519.toWeierstrass` is an elliptic curve over `Fp25519`. -/
instance instIsEllipticCurve25519 : curve25519.toWeierstrass.IsElliptic :=
  curve25519.isElliptic_toWeierstrass two_ne_zero_fp25519

/-- The Curve25519 base point as an affine point on `curve25519.toWeierstrass`. -/
@[expose] def basePointWeierstrass : curve25519.toWeierstrass.toAffine.Point :=
  .some (basePointU : Fp25519) (basePointV : Fp25519)
    (by
      have h := curve25519.toWeierstrass_nonsingular_div two_ne_zero_fp25519 basePoint_equation
      simpa only [curve25519, div_one] using h)

/-- `curve25519.toWeierstrass` equals `WeierstrassCurve.ofCubic (montgomeryA : Fp25519) 1 0`. -/
theorem toWeierstrass_eq_ofCubic :
    curve25519.toWeierstrass = WeierstrassCurve.ofCubic (montgomeryA : Fp25519) 1 0 := by
  rw [MontgomeryCurve.toWeierstrass_eq_quadraticTwist]
  change Cslib.ForMathlib.WeierstrassCurve.quadraticTwist
    (WeierstrassCurve.ofCubic (montgomeryA : Fp25519) 1 0) (1 : Fp25519)⁻¹ = _
  rw [inv_one, WeierstrassCurve.quadraticTwist_one]

/-! ### Little-endian byte-list integer codecs -/

/-- Decode a byte list in little-endian base-256 order ([LangleyHamburgTurner2016], Section 5). -/
@[expose] def decodeLittleEndian : List Byte → ℕ
  | [] => 0
  | b :: bs => b.val + 256 * decodeLittleEndian bs

/-- Encode the low `8 * len` bits of a natural number as `len` little-endian bytes. -/
@[expose] def encodeLittleEndian : ℕ → ℕ → List Byte
  | 0, _ => []
  | k + 1, n => ⟨n % 256, Nat.mod_lt _ (by decide)⟩ :: encodeLittleEndian k (n / 256)

/-- `decodeLittleEndian [] = 0`. -/
@[simp, scoped grind =] theorem decodeLittleEndian_nil : decodeLittleEndian [] = 0 := rfl

/-- `decodeLittleEndian` peels the least-significant byte. -/
@[simp, scoped grind =] theorem decodeLittleEndian_cons (b : Byte) (bs : List Byte) :
    decodeLittleEndian (b :: bs) = b.val + 256 * decodeLittleEndian bs := rfl

/-- `encodeLittleEndian len n` has exact length `len`. -/
@[simp, scoped grind =] theorem length_encodeLittleEndian (len n : ℕ) :
    (encodeLittleEndian len n).length = len := by
  induction len generalizing n with
  | zero => rfl
  | succ k ih => simp [encodeLittleEndian, ih]

/-- `decodeLittleEndian bs` is strictly below `256 ^ bs.length`. -/
theorem decodeLittleEndian_lt_pow (bs : List Byte) : decodeLittleEndian bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hb : b.val < 256 := b.isLt
    simp only [decodeLittleEndian_cons, List.length_cons, Nat.pow_succ]
    omega

scoped grind_pattern decodeLittleEndian_lt_pow => decodeLittleEndian bs

/-- `decodeLittleEndian` splits across concatenation. -/
theorem decodeLittleEndian_append (xs ys : List Byte) :
    decodeLittleEndian (xs ++ ys) =
      decodeLittleEndian xs + 256 ^ xs.length * decodeLittleEndian ys := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    simp only [List.cons_append, decodeLittleEndian_cons, List.length_cons, ih, Nat.pow_succ]
    ring

/-- Decoding `encodeLittleEndian len n` recovers `n % 256 ^ len`. -/
@[simp, scoped grind =] theorem decodeLittleEndian_encodeLittleEndian (len n : ℕ) :
    decodeLittleEndian (encodeLittleEndian len n) = n % 256 ^ len := by
  induction len generalizing n with
  | zero => simp [encodeLittleEndian, Nat.mod_one]
  | succ k ih =>
    simp only [encodeLittleEndian, decodeLittleEndian_cons, ih]
    rw [Nat.pow_succ']
    have h1 := Nat.div_add_mod (n % (256 * 256 ^ k)) 256
    have h2 : n % (256 * 256 ^ k) / 256 = n / 256 % 256 ^ k := by
      rw [Nat.mul_comm]
      exact Nat.mod_mul_left_div_self n 256 (256 ^ k)
    have h3 : n % (256 * 256 ^ k) % 256 = n % 256 :=
      Nat.mod_mod_of_dvd n (dvd_mul_right 256 _)
    omega

/-- Encoding `decodeLittleEndian bs` at width `bs.length` recovers `bs`. -/
@[simp, scoped grind =] theorem encodeLittleEndian_decodeLittleEndian (bs : List Byte) :
    encodeLittleEndian bs.length (decodeLittleEndian bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.val < 256 := b.isLt
    simp only [List.length_cons, decodeLittleEndian_cons, encodeLittleEndian, List.cons.injEq]
    refine ⟨Fin.ext ?_, ?_⟩
    · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    · rw [Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt hb, Nat.zero_add]
      exact ih

/-- `decodeLittleEndian` is injective on equal-length byte lists. -/
theorem decodeLittleEndian_injective_of_length_eq {xs ys : List Byte}
    (hlen : xs.length = ys.length) (h : decodeLittleEndian xs = decodeLittleEndian ys) :
    xs = ys := by
  have hx := encodeLittleEndian_decodeLittleEndian xs
  have hy := encodeLittleEndian_decodeLittleEndian ys
  rw [hlen, h] at hx
  exact hx.symm.trans hy

/-! ### RFC 7748 Section 5 scalar clamping and `u`-coordinate codecs -/

/-- RFC 7748 Section 5 scalar clamping on integers: clears bits `0, 1, 2` and bit `255` and sets
bit `254`, producing `2 ^ 254 + 8 * m` with `0 ≤ m < 2 ^ 251`. -/
@[expose] def clampScalar (k : ℕ) : ℕ :=
  2 ^ 254 + 8 * ((k % 2 ^ 254) / 8)

/-- Byte-0 clamping mask (`b &&& 248`, clearing the three least significant bits). -/
@[expose] def clampByte0 (b : Byte) : Byte :=
  ⟨b.val / 8 * 8, by omega⟩

/-- Byte-31 clamping mask (`(b &&& 127) ||| 64`, clearing bit 7 and setting bit 6). -/
@[expose] def clampByte31 (b : Byte) : Byte :=
  ⟨b.val % 64 + 64, by omega⟩

/-- Byte-level RFC 7748 Section 5 scalar clamping on a 32-byte list. -/
@[expose] def clampScalarBytes (k : List Byte) : List Byte :=
  k.mapIdx fun i b =>
    if i = 0 then clampByte0 b
    else if i = 31 then clampByte31 b
    else b

/-- `clampByte0` agrees with bitwise `b &&& 248`. -/
theorem clampByte0_val_eq_land (b : Byte) : (clampByte0 b).val = b.val &&& 248 := by
  fin_cases b <;> decide

/-- `clampByte31` agrees with bitwise `(b &&& 127) ||| 64`. -/
theorem clampByte31_val_eq_land_lor (b : Byte) :
    (clampByte31 b).val = (b.val &&& 127) ||| 64 := by
  fin_cases b <;> decide

/-- `clampScalarBytes` preserves list length. -/
@[simp, scoped grind =] theorem length_clampScalarBytes (k : List Byte) :
    (clampScalarBytes k).length = k.length := by
  simp [clampScalarBytes]

/-- `clampScalar k` is always divisible by `8`. -/
theorem clampScalar_dvd_eight (k : ℕ) : 8 ∣ clampScalar k := by
  unfold clampScalar
  have h254 : 8 ∣ 2 ^ 254 := ⟨2 ^ 251, by decide⟩
  exact Nat.dvd_add h254 (Nat.dvd_mul_right 8 _)

/-- `clampScalar k` is at least `2 ^ 254`. -/
theorem two_pow_254_le_clampScalar (k : ℕ) : 2 ^ 254 ≤ clampScalar k :=
  Nat.le_add_right _ _

/-- `clampScalar k` is strictly below `2 ^ 255`. -/
theorem clampScalar_lt_two_pow_255 (k : ℕ) : clampScalar k < 2 ^ 255 := by
  unfold clampScalar
  have hmod : k % 2 ^ 254 < 2 ^ 254 := Nat.mod_lt _ (by positivity)
  have hdiv : 8 * ((k % 2 ^ 254) / 8) < 2 ^ 254 := by omega
  have h255 : 2 ^ 255 = 2 ^ 254 + 2 ^ 254 := by decide
  omega

scoped grind_pattern two_pow_254_le_clampScalar => clampScalar k
scoped grind_pattern clampScalar_lt_two_pow_255 => clampScalar k

/-- `clampScalar` is idempotent. -/
@[simp, scoped grind =] theorem clampScalar_idempotent (k : ℕ) :
    clampScalar (clampScalar k) = clampScalar k := by
  unfold clampScalar
  have hmod : k % 2 ^ 254 < 2 ^ 254 := Nat.mod_lt _ (by positivity)
  have hlt : 8 * ((k % 2 ^ 254) / 8) < 2 ^ 254 := by omega
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (by decide : 0 < 8)]

/-- RFC 7748 Section 5 characterization: `clampScalar k = 2 ^ 254 + 8 * m` for `m < 2 ^ 251`. -/
theorem clampScalar_form (k : ℕ) : ∃ m < 2 ^ 251, clampScalar k = 2 ^ 254 + 8 * m := by
  refine ⟨(k % 2 ^ 254) / 8, ?_, rfl⟩
  have hmod : k % 2 ^ 254 < 2 ^ 254 := Nat.mod_lt _ (by positivity)
  have h254 : 2 ^ 254 = 8 * 2 ^ 251 := by decide
  omega

/-- Byte-level `clampScalarBytes` and integer-level `clampScalar` agree on every 32-byte key. -/
theorem decodeLittleEndian_clampScalarBytes {k : List Byte} (hk : k.length = 32) :
    decodeLittleEndian (clampScalarBytes k) = clampScalar (decodeLittleEndian k) := by
  have hk0 : k ≠ [] := by intro h; simp [h] at hk
  obtain ⟨b0, rest, rfl⟩ := List.exists_cons_of_ne_nil hk0
  have hrest_len : rest.length = 31 := by simpa using hk
  have hrest_ne : rest ≠ [] := by intro h; simp [h] at hrest_len
  rcases List.eq_nil_or_concat rest with hnil | ⟨mid, b31, rfl⟩
  · exact absurd hnil hrest_ne
  rw [List.concat_eq_append] at hk hrest_len ⊢
  have hmid_len : mid.length = 30 := by simpa using hrest_len
  have hmap : clampScalarBytes (b0 :: (mid ++ [b31])) =
      clampByte0 b0 :: (mid ++ [clampByte31 b31]) := by
    apply List.ext_getElem
    · simp [clampScalarBytes, hmid_len]
    · intro i hi1 hi2
      simp only [clampScalarBytes, List.getElem_mapIdx]
      rcases i with _ | j
      · simp
      · by_cases hj : j < 30
        · have hj' : j < mid.length := by omega
          simp [hj', show j + 1 ≠ 31 by omega, List.getElem_append_left]
        · have hj30 : j = 30 := by
            simp only [List.length_cons, List.length_append, List.length_nil, hmid_len] at hi2
            omega
          subst hj30
          simp [hmid_len, List.getElem_append_right]
  rw [hmap]
  simp only [decodeLittleEndian_cons, decodeLittleEndian_append, decodeLittleEndian_nil,
    mul_zero, add_zero, hmid_len, clampByte0, clampByte31, clampScalar]
  have hb0 : b0.val < 256 := b0.isLt
  have hb31 : b31.val < 256 := b31.isLt
  have hmid : decodeLittleEndian mid < 256 ^ 30 := by
    simpa [hmid_len] using decodeLittleEndian_lt_pow mid
  have h254 : (2 : ℕ) ^ 254 = 256 * 256 ^ 30 * 64 := by decide
  have hpow : 256 * (decodeLittleEndian mid + 256 ^ 30 * b31.val) =
      256 * decodeLittleEndian mid + 256 * 256 ^ 30 * b31.val := by ring
  have hlow : b0.val + 256 * decodeLittleEndian mid + 256 * 256 ^ 30 * (b31.val % 64) <
      2 ^ 254 := by
    have h1 : b31.val % 64 < 64 := Nat.mod_lt _ (by decide)
    omega
  have hmod : (b0.val + 256 * (decodeLittleEndian mid + 256 ^ 30 * b31.val)) % 2 ^ 254 =
      b0.val + 256 * decodeLittleEndian mid + 256 * 256 ^ 30 * (b31.val % 64) := by
    have hsplit : b0.val + 256 * (decodeLittleEndian mid + 256 ^ 30 * b31.val) =
        (b0.val + 256 * decodeLittleEndian mid + 256 * 256 ^ 30 * (b31.val % 64)) +
          2 ^ 254 * (b31.val / 64) := by
      rw [hpow, h254]
      have := Nat.div_add_mod b31.val 64
      nlinarith
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]
  rw [hmod]
  have hdiv8 : (b0.val + 256 * decodeLittleEndian mid +
      256 * 256 ^ 30 * (b31.val % 64)) / 8 =
      b0.val / 8 + 32 * decodeLittleEndian mid + 32 * 256 ^ 30 * (b31.val % 64) := by
    have heq : b0.val + 256 * decodeLittleEndian mid + 256 * 256 ^ 30 * (b31.val % 64) =
        b0.val + 8 * (32 * decodeLittleEndian mid + 32 * 256 ^ 30 * (b31.val % 64)) := by ring
    rw [heq, Nat.add_mul_div_left _ _ (by decide : 0 < 8)]
    ring
  rw [hdiv8, h254]
  ring

/-- Decode a 32-byte scalar with RFC 7748 Section 5 clamping. -/
@[expose] def decodeScalar25519 (k : List Byte) : ℕ :=
  clampScalar (decodeLittleEndian k)

/-- Decode a 32-byte Curve25519 `u`-coordinate, masking the most significant bit (bit 255) and
reducing modulo `p25519` ([LangleyHamburgTurner2016], Section 5). -/
@[expose] def decodeUCoordinate (u : List Byte) : ℕ :=
  (decodeLittleEndian u % 2 ^ 255) % p25519

/-- Encode a Curve25519 `u`-coordinate as 32 little-endian bytes, reduced modulo `p25519`
([LangleyHamburgTurner2016], Section 5). -/
@[expose] def encodeUCoordinate (u : ℕ) : List Byte :=
  encodeLittleEndian 32 (u % p25519)

/-- `encodeUCoordinate u` always has length `32`. -/
@[simp, scoped grind =] theorem length_encodeUCoordinate (u : ℕ) :
    (encodeUCoordinate u).length = 32 :=
  length_encodeLittleEndian 32 (u % p25519)

/-- `decodeUCoordinate u` always lies strictly below `p25519`. -/
theorem decodeUCoordinate_lt (u : List Byte) : decodeUCoordinate u < p25519 :=
  Nat.mod_lt _ p25519_pos

scoped grind_pattern decodeUCoordinate_lt => decodeUCoordinate u

/-- The encoded `u`-coordinate always has its most significant bit (bit 255) cleared. -/
theorem decodeLittleEndian_encodeUCoordinate_lt (u : ℕ) :
    decodeLittleEndian (encodeUCoordinate u) < 2 ^ 255 := by
  rw [encodeUCoordinate, decodeLittleEndian_encodeLittleEndian]
  have h1 : u % p25519 < p25519 := Nat.mod_lt _ p25519_pos
  have h2 : p25519 < 256 ^ 32 := by decide
  rw [Nat.mod_eq_of_lt (lt_trans h1 h2)]
  exact lt_trans h1 p25519_lt_two_pow_255

/-- Round-trip: decoding an encoded `u`-coordinate recovers `u % p25519`. -/
@[simp, scoped grind =] theorem decodeUCoordinate_encodeUCoordinate (u : ℕ) :
    decodeUCoordinate (encodeUCoordinate u) = u % p25519 := by
  rw [decodeUCoordinate, Nat.mod_eq_of_lt (decodeLittleEndian_encodeUCoordinate_lt u)]
  rw [encodeUCoordinate, decodeLittleEndian_encodeLittleEndian]
  have h1 : u % p25519 < p25519 := Nat.mod_lt _ p25519_pos
  have h2 : p25519 < 256 ^ 32 := by decide
  rw [Nat.mod_eq_of_lt (lt_trans h1 h2), Nat.mod_eq_of_lt h1]

/-- `decodeUCoordinate` ignores bit 255 (high bit of byte 31). -/
theorem decodeUCoordinate_mask_msb (n : ℕ) :
    decodeUCoordinate (encodeLittleEndian 32 (n + 2 ^ 255)) =
      decodeUCoordinate (encodeLittleEndian 32 n) := by
  have h256 : (256 : ℕ) ^ 32 = 2 * 2 ^ 255 := by decide
  simp only [decodeUCoordinate, decodeLittleEndian_encodeLittleEndian]
  have hdiv : 2 ^ 255 ∣ 256 ^ 32 := ⟨2, h256⟩
  rw [Nat.mod_mod_of_dvd _ hdiv, Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod_right]

/-! ### RFC 7748 Section 5 Montgomery ladder and X25519 -/

/-- State of the RFC 7748 Section 5 Montgomery ladder: projective coordinates `(x2 : z2)` and
`(x3 : z3)` together with the running swap bit `swap`. -/
structure LadderState where
  /-- Projective `X` coordinate of the first ladder point. -/
  x2 : ℕ
  /-- Projective `Z` coordinate of the first ladder point. -/
  z2 : ℕ
  /-- Projective `X` coordinate of the second ladder point. -/
  x3 : ℕ
  /-- Projective `Z` coordinate of the second ladder point. -/
  z3 : ℕ
  /-- Conditional-swap parity bit tracked across iterations. -/
  swap : Bool
  deriving DecidableEq, Repr

/-- Conditionally swap `(x2, z2)` and `(x3, z3)` in `LadderState`. -/
@[expose] def cswapState (cond : Bool) (st : LadderState) : LadderState :=
  if cond then ⟨st.x3, st.z3, st.x2, st.z2, st.swap⟩ else st

/-- One bit-step of the RFC 7748 Section 5 Montgomery ladder for base `x1` and scalar bit `kt`. -/
@[expose] def ladderStep (x1 : ℕ) (st : LadderState) (kt : Bool) : LadderState :=
  let sw := st.swap != kt
  let st' := cswapState sw st
  let A := fpAdd st'.x2 st'.z2
  let AA := fpSq A
  let B := fpSub st'.x2 st'.z2
  let BB := fpSq B
  let E := fpSub AA BB
  let C := fpAdd st'.x3 st'.z3
  let D := fpSub st'.x3 st'.z3
  let DA := fpMul D A
  let CB := fpMul C B
  let x3' := fpSq (fpAdd DA CB)
  let z3' := fpMul x1 (fpSq (fpSub DA CB))
  let x2' := fpMul AA BB
  let z2' := fpMul E (fpAdd AA (fpMul a24 E))
  ⟨x2', z2', x3', z3', kt⟩

/-- Run `n` steps of the Montgomery ladder from bit `n - 1` down to bit `0`. -/
@[expose] def ladderLoop (x1 k : ℕ) : ℕ → LadderState → LadderState
  | 0, st => st
  | t + 1, st => ladderLoop x1 k t (ladderStep x1 st (k.testBit t))

/-- RFC 7748 Section 5 Montgomery ladder computing the `u`-coordinate of `[k % 2 ^ 255] P(u)`
modulo `p25519`. -/
@[expose] def montgomeryLadder (k u : ℕ) : ℕ :=
  let uMod := u % p25519
  let init : LadderState := ⟨1, 0, uMod, 1, false⟩
  let finalSt := ladderLoop uMod k 255 init
  let res := cswapState finalSt.swap finalSt
  fpMul res.x2 (fpInv res.z2)

/-- `montgomeryLadder k u` always lies strictly below `p25519`. -/
theorem montgomeryLadder_lt (k u : ℕ) : montgomeryLadder k u < p25519 :=
  fpMul_lt _ _

scoped grind_pattern montgomeryLadder_lt => montgomeryLadder k u

/-- Reducing `u` modulo `p25519` leaves `montgomeryLadder k u` unchanged. -/
@[simp, scoped grind =] theorem montgomeryLadder_mod_u (k u : ℕ) :
    montgomeryLadder k (u % p25519) = montgomeryLadder k u := by
  simp [montgomeryLadder]

/-- The 32-byte encoding of the X25519 base point `u = 9`
([LangleyHamburgTurner2016], Section 6.1). -/
@[expose] def x25519Base : List Byte := encodeUCoordinate basePointU

/-- The RFC 7748 Section 5 `X25519(k, u)` scalar-multiplication function on 32-byte strings. -/
@[expose] def x25519 (k u : List Byte) : List Byte :=
  encodeUCoordinate (montgomeryLadder (decodeScalar25519 k) (decodeUCoordinate u))

/-- RFC 7748 Section 6.1 X25519 public-key derivation `X25519(sk, 9)`. -/
@[expose] def x25519KeyGen (sk : List Byte) : List Byte :=
  x25519 sk x25519Base

/-- RFC 7748 Section 6.1 X25519 shared-secret derivation `X25519(sk, pk)`. -/
@[expose] def x25519SharedSecret (sk pk : List Byte) : List Byte :=
  x25519 sk pk

/-- `x25519 k u` always produces a 32-byte string. -/
@[simp, scoped grind =] theorem length_x25519 (k u : List Byte) :
    (x25519 k u).length = 32 :=
  length_encodeUCoordinate _

/-- `x25519KeyGen sk` always produces a 32-byte public key. -/
@[simp, scoped grind =] theorem length_x25519KeyGen (sk : List Byte) :
    (x25519KeyGen sk).length = 32 :=
  length_x25519 _ _

/-- `x25519SharedSecret sk pk` always produces a 32-byte shared secret. -/
@[simp, scoped grind =] theorem length_x25519SharedSecret (sk pk : List Byte) :
    (x25519SharedSecret sk pk).length = 32 :=
  length_x25519 _ _

/-! ### Algebraic soundness of the Montgomery ladder -/

/-- The `u`-coordinate projection on `curve25519.toWeierstrass.toAffine.Point`, sending the point
at infinity `0` to `0`. -/
@[expose] def uCoord : curve25519.toWeierstrass.toAffine.Point → Fp25519
  | 0 => 0
  | .some u _ _ => u

/-- `uCoord 0 = 0`. -/
@[simp, scoped grind =] theorem uCoord_zero : uCoord 0 = 0 := rfl

/-- `uCoord (.some u v h) = u`. -/
@[simp, scoped grind =] theorem uCoord_some {u v : Fp25519}
    (h : curve25519.toWeierstrass.toAffine.Nonsingular u v) :
    uCoord (.some u v h) = u := rfl

/-- `uCoord (-P) = uCoord P`. -/
@[simp, scoped grind =] theorem uCoord_neg (P : curve25519.toWeierstrass.toAffine.Point) :
    uCoord (-P) = uCoord P := by
  cases P with
  | zero => rfl
  | some u v h => rfl

/-- Projective `u`-coordinate representation invariant for `curve25519.toWeierstrass.toAffine`:
`(X : Z)` represents `0` when `X ≠ 0 ∧ Z = 0`, and represents `.some u v h` when
`Z ≠ 0 ∧ X = u * Z`. -/
@[expose] def RepresentsU (X Z : Fp25519) : curve25519.toWeierstrass.toAffine.Point → Prop
  | 0 => X ≠ 0 ∧ Z = 0
  | .some u _ _ => Z ≠ 0 ∧ X = u * Z

/-- `RepresentsU` is invariant under negation of the curve point. -/
theorem representsU_neg {X Z : Fp25519} {P : curve25519.toWeierstrass.toAffine.Point} :
    RepresentsU X Z (-P) ↔ RepresentsU X Z P := by
  cases P with
  | zero => rfl
  | some u v h => rfl

/-- If `(X : Z)` represents `Q`, then `X * Z⁻¹ = uCoord Q`. -/
theorem mul_inv_eq_uCoord_of_representsU {X Z : Fp25519}
    {Q : curve25519.toWeierstrass.toAffine.Point} (h : RepresentsU X Z Q) :
    X * Z⁻¹ = uCoord Q := by
  cases Q with
  | zero =>
    change X * Z⁻¹ = uCoord 0
    simp [h.2]
  | some u v hns =>
    rw [uCoord_some, h.2, mul_inv_cancel_right₀ h.1]

private lemma toWeierstrass_negY (u v : Fp25519) :
    curve25519.toWeierstrass.toAffine.negY u v = -v := by
  simp [Affine.negY, toWeierstrass_eq_ofCubic]

private lemma toWeierstrass_equation_iff (u v : Fp25519) :
    curve25519.toWeierstrass.toAffine.Equation u v ↔
      v ^ 2 = u ^ 3 + (montgomeryA : Fp25519) * u ^ 2 + u := by
  rw [← curve25519.equation_iff_toWeierstrass u v]
  simp [MontgomeryCurve.Equation, curve25519]

private lemma four_mul_a24_fp : (4 : Fp25519) * (a24 : Fp25519) + 2 = (montgomeryA : Fp25519) := by
  have h : ((4 * a24 + 2 : ℕ) : Fp25519) = (montgomeryA : Fp25519) :=
    congrArg Nat.cast four_mul_a24_add_two
  simpa using h

private lemma add_two_ne_zero_fp : ((montgomeryA : Fp25519) + 2) ≠ 0 := by
  intro h
  have h1 : (montgomeryA + 2 : ℕ) % p25519 = 0 :=
    Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast h))
  exact absurd h1 (by decide)

private lemma sub_two_ne_zero_fp : ((montgomeryA : Fp25519) - 2) ≠ 0 := by
  intro h
  have h1 : (montgomeryA - 2 : ℕ) % p25519 = 0 :=
    Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_sub (by decide : 2 ≤ montgomeryA), Nat.cast_ofNat]
      exact h))
  exact absurd h1 (by decide)

/-- The Montgomery ladder doubling formula preserves `RepresentsU` for every point `P`. -/
private lemma ladderDouble_represents {X Z : Fp25519}
    {P : curve25519.toWeierstrass.toAffine.Point} (hP : RepresentsU X Z P) :
    let A := X + Z
    let AA := A ^ 2
    let B := X - Z
    let BB := B ^ 2
    let E := AA - BB
    RepresentsU (AA * BB) (E * (AA + (a24 : Fp25519) * E)) (P + P) := by
  intro A AA B BB E
  have h2 : (2 : Fp25519) ≠ 0 := two_ne_zero_fp25519
  have h4 : (4 : Fp25519) ≠ 0 := by
    rw [show (4 : Fp25519) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hX' : AA * BB = (X ^ 2 - Z ^ 2) ^ 2 := by dsimp [AA, BB, A, B]; ring
  have hZ' : E * (AA + (a24 : Fp25519) * E) =
      4 * X * Z * (X ^ 2 + (montgomeryA : Fp25519) * X * Z + Z ^ 2) := by
    dsimp [E, AA, BB, A, B]
    linear_combination 4 * X ^ 2 * Z ^ 2 * four_mul_a24_fp
  cases P with
  | zero =>
    change RepresentsU (AA * BB) (E * (AA + (a24 : Fp25519) * E)) (0 + 0)
    rw [add_zero]
    rcases hP with ⟨hX0, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hX']; simp [hX0]
    · rw [hZ']; simp
  | some u v hns =>
    rcases hP with ⟨hZ0, rfl⟩
    have heq : v ^ 2 = u ^ 3 + (montgomeryA : Fp25519) * u ^ 2 + u :=
      (toWeierstrass_equation_iff u v).mp hns.1
    by_cases hv : v = 0
    · have hadd : (Affine.Point.some u v hns) + (Affine.Point.some u v hns) = 0 :=
        Affine.Point.add_of_Y_eq rfl (by rw [toWeierstrass_negY, hv, neg_zero])
      rw [hadd]
      have hcub : u * (u ^ 2 + (montgomeryA : Fp25519) * u + 1) = 0 := by
        linear_combination -heq + v * hv
      refine ⟨?_, ?_⟩
      · rw [hX']
        have hu1 : u ^ 2 - 1 ≠ 0 := by
          intro hu1
          have hfact : (u - 1) * (u + 1) = 0 := by linear_combination hu1
          rcases mul_eq_zero.mp hfact with h1 | h1
          · have hu : u = 1 := by linear_combination h1
            rw [hu] at hcub
            exact add_two_ne_zero_fp (by linear_combination hcub)
          · have hu : u = -1 := by linear_combination h1
            rw [hu] at hcub
            exact sub_two_ne_zero_fp (by linear_combination hcub)
        have hfac : (u * Z) ^ 2 - Z ^ 2 = (u ^ 2 - 1) * Z ^ 2 := by ring
        rw [hfac]
        exact pow_ne_zero 2 (mul_ne_zero hu1 (pow_ne_zero 2 hZ0))
      · rw [hZ']
        linear_combination 4 * Z ^ 4 * hcub
    · have hne : v ≠ curve25519.toWeierstrass.toAffine.negY u v := by
        rw [toWeierstrass_negY]
        intro h
        exact mul_ne_zero h2 hv (by linear_combination h)
      rw [Affine.Point.add_some (fun ⟨_, h⟩ => hne h)]
      have hZval : E * (AA + (a24 : Fp25519) * E) = 4 * v ^ 2 * Z ^ 4 := by
        rw [hZ']; linear_combination -4 * Z ^ 4 * heq
      have hZne : E * (AA + (a24 : Fp25519) * E) ≠ 0 := by
        rw [hZval]
        exact mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 hv)) (pow_ne_zero 4 hZ0)
      refine ⟨hZne, ?_⟩
      have hslope : curve25519.toWeierstrass.toAffine.slope u u v v =
          (3 * u ^ 2 + 2 * (montgomeryA : Fp25519) * u + 1) / (2 * v) := by
        rw [Affine.slope_of_Y_ne rfl hne]
        simp only [toWeierstrass_eq_ofCubic, ofCubic_a₁, ofCubic_a₂, ofCubic_a₃, ofCubic_a₄,
          zero_mul, sub_zero, Affine.negY]
        congr 1; ring
      have haddX : curve25519.toWeierstrass.toAffine.addX u u
          (curve25519.toWeierstrass.toAffine.slope u u v v) =
          (u ^ 2 - 1) ^ 2 / (4 * v ^ 2) := by
        rw [Affine.addX, hslope]
        simp only [toWeierstrass_eq_ofCubic, ofCubic_a₁, ofCubic_a₂, zero_mul, add_zero]
        have h2v : 2 * v ≠ 0 := mul_ne_zero h2 hv
        rw [show (4 : Fp25519) * v ^ 2 = (2 * v) ^ 2 by ring]
        field_simp [h2v]
        linear_combination -(4 * (montgomeryA : Fp25519) + 8 * u) * heq
      rw [haddX, hX', hZval]
      have h4v : 4 * v ^ 2 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 hv)
      field_simp [h4v]

/-- Differential-addition identity on `curve25519.toWeierstrass.toAffine`: for affine points
`P = (u₂, v₂)` and `Q = (u₃, v₃)` with `u₂ ≠ u₃`,
`u(P + Q) * u(Q - P) * (u₃ - u₂)² = (u₂ * u₃ - 1)²`. -/
private lemma diffAdd_uCoord_identity {u₂ v₂ u₃ v₃ : Fp25519}
    (h₂ : curve25519.toWeierstrass.toAffine.Nonsingular u₂ v₂)
    (h₃ : curve25519.toWeierstrass.toAffine.Nonsingular u₃ v₃)
    (hne : u₂ ≠ u₃) :
    uCoord (Affine.Point.some u₂ v₂ h₂ + Affine.Point.some u₃ v₃ h₃) *
      uCoord (Affine.Point.some u₃ v₃ h₃ - Affine.Point.some u₂ v₂ h₂) * (u₃ - u₂) ^ 2 =
      (u₂ * u₃ - 1) ^ 2 := by
  have heq₂ : v₂ ^ 2 = u₂ ^ 3 + (montgomeryA : Fp25519) * u₂ ^ 2 + u₂ :=
    (toWeierstrass_equation_iff u₂ v₂).mp h₂.1
  have heq₃ : v₃ ^ 2 = u₃ ^ 3 + (montgomeryA : Fp25519) * u₃ ^ 2 + u₃ :=
    (toWeierstrass_equation_iff u₃ v₃).mp h₃.1
  have hsub_ne : u₃ - u₂ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsub_ne' : u₂ - u₃ ≠ 0 := sub_ne_zero.mpr hne
  have hplus : uCoord (Affine.Point.some u₂ v₂ h₂ + Affine.Point.some u₃ v₃ h₃) =
      ((v₂ - v₃) / (u₂ - u₃)) ^ 2 - (montgomeryA : Fp25519) - u₂ - u₃ := by
    rw [Affine.Point.add_some (fun ⟨h, _⟩ => hne h), uCoord_some, Affine.addX,
      Affine.slope_of_X_ne hne]
    simp only [toWeierstrass_eq_ofCubic, ofCubic_a₁, ofCubic_a₂, zero_mul, add_zero]
  have hminus : uCoord (Affine.Point.some u₃ v₃ h₃ - Affine.Point.some u₂ v₂ h₂) =
      ((v₃ + v₂) / (u₃ - u₂)) ^ 2 - (montgomeryA : Fp25519) - u₃ - u₂ := by
    rw [sub_eq_add_neg, Affine.Point.neg_some,
      Affine.Point.add_some (fun ⟨h, _⟩ => hne.symm h), uCoord_some, Affine.addX,
      Affine.slope_of_X_ne hne.symm, toWeierstrass_negY]
    simp only [toWeierstrass_eq_ofCubic, ofCubic_a₁, ofCubic_a₂, zero_mul, add_zero, sub_neg_eq_add]
  rw [hplus, hminus]
  field_simp [hsub_ne, hsub_ne']
  trans (v₂ ^ 2 + v₃ ^ 2 - ((montgomeryA : Fp25519) + u₂ + u₃) * (u₂ - u₃) ^ 2) ^ 2 -
      4 * v₂ ^ 2 * v₃ ^ 2
  · ring
  · rw [heq₂, heq₃]; ring

/-- The Montgomery ladder differential-addition formula preserves `RepresentsU` whenever
`Q - P = ± P₁` for an affine point `P₁ = (u₁, v₁)` with `u₁ ≠ 0`. -/
private lemma ladderDiffAdd_represents {X₂ Z₂ X₃ Z₃ u₁ v₁ : Fp25519}
    {P Q : curve25519.toWeierstrass.toAffine.Point}
    (h₁ : curve25519.toWeierstrass.toAffine.Nonsingular u₁ v₁) (hu₁ : u₁ ≠ 0)
    (hP : RepresentsU X₂ Z₂ P) (hQ : RepresentsU X₃ Z₃ Q)
    (hdiff : Q - P = Affine.Point.some u₁ v₁ h₁ ∨ Q - P = -(Affine.Point.some u₁ v₁ h₁)) :
    let A := X₂ + Z₂
    let B := X₂ - Z₂
    let C := X₃ + Z₃
    let D := X₃ - Z₃
    let DA := D * A
    let CB := C * B
    RepresentsU ((DA + CB) ^ 2) (u₁ * (DA - CB) ^ 2) (P + Q) := by
  intro A B C D DA CB
  have h2 : (2 : Fp25519) ≠ 0 := two_ne_zero_fp25519
  have h4 : (4 : Fp25519) ≠ 0 := by
    rw [show (4 : Fp25519) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hnum : (DA + CB) ^ 2 = 4 * (X₂ * X₃ - Z₂ * Z₃) ^ 2 := by
    dsimp [DA, CB, A, B, C, D]; ring
  have hden : u₁ * (DA - CB) ^ 2 = 4 * u₁ * (X₂ * Z₃ - Z₂ * X₃) ^ 2 := by
    dsimp [DA, CB, A, B, C, D]; ring
  have huDiff : uCoord (Q - P) = u₁ := by
    rcases hdiff with h | h <;> rw [h] <;> simp
  cases P with
  | zero =>
    change RepresentsU ((DA + CB) ^ 2) (u₁ * (DA - CB) ^ 2) (0 + Q)
    rw [zero_add]
    rcases hP with ⟨hX₂, rfl⟩
    change Q - 0 = Affine.Point.some u₁ v₁ h₁ ∨ Q - 0 = -(Affine.Point.some u₁ v₁ h₁) at hdiff
    rw [sub_zero] at hdiff
    cases Q with
    | zero =>
      rcases hdiff with h | h
      · exact absurd h.symm (Affine.Point.some_ne_zero _)
      · rw [Affine.Point.neg_some] at h
        exact absurd h.symm (Affine.Point.some_ne_zero _)
    | some u₃ v₃ h₃ =>
      change uCoord (Affine.Point.some u₃ v₃ h₃ - 0) = u₁ at huDiff
      rw [sub_zero, uCoord_some] at huDiff
      rcases hQ with ⟨hZ₃, rfl⟩
      subst huDiff
      refine ⟨?_, ?_⟩
      · rw [hden]
        have hfac : X₂ * Z₃ - 0 * (u₃ * Z₃) = X₂ * Z₃ := by ring
        rw [hfac]
        exact mul_ne_zero (mul_ne_zero h4 hu₁) (pow_ne_zero 2 (mul_ne_zero hX₂ hZ₃))
      · rw [hnum, hden]; ring
  | some u₂ v₂ h₂ =>
    cases Q with
    | zero =>
      change RepresentsU ((DA + CB) ^ 2) (u₁ * (DA - CB) ^ 2) (Affine.Point.some u₂ v₂ h₂ + 0)
      rw [add_zero]
      rcases hQ with ⟨hX₃, rfl⟩
      change uCoord (0 - Affine.Point.some u₂ v₂ h₂) = u₁ at huDiff
      rw [zero_sub, uCoord_neg, uCoord_some] at huDiff
      rcases hP with ⟨hZ₂, rfl⟩
      subst huDiff
      refine ⟨?_, ?_⟩
      · rw [hden]
        have hfac : u₂ * Z₂ * 0 - Z₂ * X₃ = -(Z₂ * X₃) := by ring
        rw [hfac, neg_sq]
        exact mul_ne_zero (mul_ne_zero h4 hu₁) (pow_ne_zero 2 (mul_ne_zero hZ₂ hX₃))
      · rw [hnum, hden]; ring
    | some u₃ v₃ h₃ =>
      rcases hP with ⟨hZ₂, rfl⟩
      rcases hQ with ⟨hZ₃, rfl⟩
      by_cases hu23 : u₂ = u₃
      · have hveq : v₃ = v₂ ∨ v₃ = -v₂ := by
          have heq₂ := (toWeierstrass_equation_iff u₂ v₂).mp h₂.1
          have heq₃ := (toWeierstrass_equation_iff u₃ v₃).mp h₃.1
          rw [← hu23] at heq₃
          have hsq : (v₃ - v₂) * (v₃ + v₂) = 0 := by linear_combination heq₃ - heq₂
          rcases mul_eq_zero.mp hsq with h | h
          · left; linear_combination h
          · right; linear_combination h
        rcases hveq with hve | hvn
        · exfalso
          have hPQ : Affine.Point.some u₃ v₃ h₃ = Affine.Point.some u₂ v₂ h₂ := by
            simp [hu23, hve]
          rw [hPQ, sub_self] at huDiff
          exact hu₁ huDiff.symm
        · have hadd0 : Affine.Point.some u₂ v₂ h₂ + Affine.Point.some u₃ v₃ h₃ = 0 :=
            Affine.Point.add_of_Y_eq hu23 (by rw [toWeierstrass_negY, hvn, neg_neg])
          rw [hadd0]
          have hQneg : Affine.Point.some u₃ v₃ h₃ = -(Affine.Point.some u₂ v₂ h₂) := by
            rw [Affine.Point.neg_some]
            simp only [Affine.Point.some.injEq]
            exact ⟨hu23.symm, by rw [toWeierstrass_negY, hvn]⟩
          have h2P : -(Affine.Point.some u₂ v₂ h₂ + Affine.Point.some u₂ v₂ h₂) =
              Affine.Point.some u₃ v₃ h₃ - Affine.Point.some u₂ v₂ h₂ := by
            rw [hQneg]; abel
          have hu2_sq_ne : u₂ ^ 2 - 1 ≠ 0 := by
            intro hsq1
            have hdbl := ladderDouble_represents (X := u₂) (Z := 1)
              (P := Affine.Point.some u₂ v₂ h₂) ⟨one_ne_zero, by ring⟩
            have h2u : uCoord (Affine.Point.some u₂ v₂ h₂ + Affine.Point.some u₂ v₂ h₂) = u₁ := by
              have := congrArg uCoord h2P
              rw [uCoord_neg] at this
              exact this.trans huDiff
            have hmul := mul_inv_eq_uCoord_of_representsU hdbl
            rw [h2u] at hmul
            have hzero : ((u₂ + 1) ^ 2 * (u₂ - 1) ^ 2) = 0 := by
              have : (u₂ + 1) ^ 2 * (u₂ - 1) ^ 2 = (u₂ ^ 2 - 1) ^ 2 := by ring
              rw [this, hsq1]; ring
            rw [hzero, zero_mul] at hmul
            exact hu₁ hmul.symm
          refine ⟨?_, ?_⟩
          · rw [hnum, ← hu23]
            have hfac : u₂ * Z₂ * (u₂ * Z₃) - Z₂ * Z₃ = (u₂ ^ 2 - 1) * (Z₂ * Z₃) := by ring
            rw [hfac]
            exact mul_ne_zero h4 (pow_ne_zero 2 (mul_ne_zero hu2_sq_ne (mul_ne_zero hZ₂ hZ₃)))
          · rw [hden, ← hu23]; ring
      · have hne0 : Affine.Point.some u₂ v₂ h₂ + Affine.Point.some u₃ v₃ h₃ ≠ 0 := by
          rw [Affine.Point.add_some (fun ⟨h, _⟩ => hu23 h)]
          exact Affine.Point.some_ne_zero _
        have hden_ne : u₁ * (DA - CB) ^ 2 ≠ 0 := by
          rw [hden]
          have hfac : u₂ * Z₂ * Z₃ - Z₂ * (u₃ * Z₃) = (u₂ - u₃) * (Z₂ * Z₃) := by ring
          rw [hfac]
          exact mul_ne_zero (mul_ne_zero h4 hu₁)
            (pow_ne_zero 2 (mul_ne_zero (sub_ne_zero.mpr hu23) (mul_ne_zero hZ₂ hZ₃)))
        have hid := diffAdd_uCoord_identity h₂ h₃ hu23
        rw [huDiff] at hid
        cases hsum : Affine.Point.some u₂ v₂ h₂ + Affine.Point.some u₃ v₃ h₃ with
        | zero => exact absurd hsum hne0
        | some u₄ v₄ h₄ =>
          rw [hsum, uCoord_some] at hid
          refine ⟨hden_ne, ?_⟩
          rw [hnum, hden]
          have h1 : (u₂ * Z₂ * (u₃ * Z₃) - Z₂ * Z₃) ^ 2 = (u₂ * u₃ - 1) ^ 2 * (Z₂ * Z₃) ^ 2 := by
            ring
          have h2' : (u₂ * Z₂ * Z₃ - Z₂ * (u₃ * Z₃)) ^ 2 = (u₃ - u₂) ^ 2 * (Z₂ * Z₃) ^ 2 := by
            ring
          rw [h1, h2']
          linear_combination -4 * (Z₂ * Z₃) ^ 2 * hid

/-- Unswapped pair of projective points held in a `LadderState` (accounting for `st.swap`). -/
private def ladderInvariant (P₁ : curve25519.toWeierstrass.toAffine.Point)
    (m : ℕ) (st : LadderState) : Prop :=
  let s := cswapState st.swap st
  RepresentsU (s.x2 : Fp25519) (s.z2 : Fp25519) (m • P₁) ∧
    RepresentsU (s.x3 : Fp25519) (s.z3 : Fp25519) ((m + 1) • P₁)

private lemma ladderStep_preserves_invariant {u₁ v₁ : Fp25519}
    (h₁ : curve25519.toWeierstrass.toAffine.Nonsingular u₁ v₁) (hu₁ : u₁ ≠ 0)
    (m : ℕ) (st : LadderState) (kt : Bool)
    (hinv : ladderInvariant (Affine.Point.some u₁ v₁ h₁) m st) :
    ladderInvariant (Affine.Point.some u₁ v₁ h₁) (2 * m + kt.toNat)
      (ladderStep u₁.val st kt) := by
  set P₁ := Affine.Point.some u₁ v₁ h₁
  rcases hinv with ⟨hR0, hR1⟩
  have hcast_u1 : ((u₁.val : ℕ) : Fp25519) = u₁ := ZMod.natCast_zmod_val u₁
  cases hsw : st.swap <;> cases kt
  · simp only [ladderInvariant, cswapState, hsw, Bool.false_eq_true, ↓reduceIte] at hR0 hR1 ⊢
    simp only [ladderStep, hsw, bne_self_eq_false, cswapState, Bool.false_eq_true, ↓reduceIte,
      Bool.toNat_false, add_zero, natCast_fpMul, natCast_fpSq, natCast_fpAdd, natCast_fpSub,
      hcast_u1]
    refine ⟨?_, ?_⟩
    · rw [two_mul, add_nsmul]
      exact ladderDouble_represents hR0
    · rw [show 2 * m + 1 = m + (m + 1) by omega, add_nsmul]
      exact ladderDiffAdd_represents h₁ hu₁ hR0 hR1 (Or.inl (by
        rw [add_nsmul, one_nsmul, add_sub_cancel_left]))
  · simp only [ladderInvariant, cswapState, hsw, Bool.false_eq_true, ↓reduceIte] at hR0 hR1 ⊢
    simp only [ladderStep, hsw, bne_iff_ne, ne_eq, Bool.false_eq_true, not_false_eq_true,
      cswapState, ↓reduceIte, Bool.toNat_true, natCast_fpMul, natCast_fpSq,
      natCast_fpAdd, natCast_fpSub, hcast_u1]
    refine ⟨?_, ?_⟩
    · rw [show 2 * m + 1 = (m + 1) + m by omega, add_nsmul]
      exact ladderDiffAdd_represents h₁ hu₁ hR1 hR0 (Or.inr (by
        rw [add_nsmul, one_nsmul, sub_add_cancel_left]))
    · rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, add_nsmul]
      exact ladderDouble_represents hR1
  · simp only [ladderInvariant, cswapState, hsw, ↓reduceIte] at hR0 hR1 ⊢
    simp only [ladderStep, hsw, bne_iff_ne, ne_eq, Bool.true_eq_false, not_false_eq_true,
      cswapState, ↓reduceIte, Bool.false_eq_true, Bool.toNat_false, add_zero,
      natCast_fpMul, natCast_fpSq, natCast_fpAdd, natCast_fpSub, hcast_u1]
    refine ⟨?_, ?_⟩
    · rw [two_mul, add_nsmul]
      exact ladderDouble_represents hR0
    · rw [show 2 * m + 1 = m + (m + 1) by omega, add_nsmul]
      exact ladderDiffAdd_represents h₁ hu₁ hR0 hR1 (Or.inl (by
        rw [add_nsmul, one_nsmul, add_sub_cancel_left]))
  · simp only [ladderInvariant, cswapState, hsw, ↓reduceIte] at hR0 hR1 ⊢
    simp only [ladderStep, hsw, bne_self_eq_false, cswapState, Bool.false_eq_true, ↓reduceIte,
      Bool.toNat_true, natCast_fpMul, natCast_fpSq, natCast_fpAdd, natCast_fpSub, hcast_u1]
    refine ⟨?_, ?_⟩
    · rw [show 2 * m + 1 = (m + 1) + m by omega, add_nsmul]
      exact ladderDiffAdd_represents h₁ hu₁ hR1 hR0 (Or.inr (by
        rw [add_nsmul, one_nsmul, sub_add_cancel_left]))
    · rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, add_nsmul]
      exact ladderDouble_represents hR1

private lemma ladderLoop_preserves_invariant {u₁ v₁ : Fp25519}
    (h₁ : curve25519.toWeierstrass.toAffine.Nonsingular u₁ v₁) (hu₁ : u₁ ≠ 0)
    (k : ℕ) : ∀ (n m : ℕ) (st : LadderState),
    ladderInvariant (Affine.Point.some u₁ v₁ h₁) m st →
    ladderInvariant (Affine.Point.some u₁ v₁ h₁) (m * 2 ^ n + k % 2 ^ n)
      (ladderLoop u₁.val k n st) := by
  intro n
  induction n with
  | zero =>
    intro m st hinv
    simpa [ladderLoop, Nat.mod_one] using hinv
  | succ t ih =>
    intro m st hinv
    rw [ladderLoop]
    have hstep := ladderStep_preserves_invariant h₁ hu₁ m st (k.testBit t) hinv
    have hres := ih (2 * m + (k.testBit t).toNat) (ladderStep u₁.val st (k.testBit t)) hstep
    have hbits : (2 * m + (k.testBit t).toNat) * 2 ^ t + k % 2 ^ t =
        m * 2 ^ (t + 1) + k % 2 ^ (t + 1) := by
      have htb : (k.testBit t).toNat = (k / 2 ^ t) % 2 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hlt : k / 2 ^ t % 2 < 2 := Nat.mod_lt _ (by decide)
        interval_cases h : k / 2 ^ t % 2 <;> simp
      rw [htb, Nat.pow_succ]
      have h1 : k % (2 ^ t * 2) / 2 ^ t = k / 2 ^ t % 2 := by
        rw [Nat.mul_comm, Nat.mod_mul_left_div_self]
      have h2 : k % (2 ^ t * 2) % 2 ^ t = k % 2 ^ t :=
        Nat.mod_mod_of_dvd k (dvd_mul_right _ 2)
      have h3 := Nat.div_add_mod (k % (2 ^ t * 2)) (2 ^ t)
      rw [h1, h2] at h3
      nlinarith
    rwa [hbits] at hres

/-- **Soundness of the RFC 7748 Montgomery ladder**: for any scalar `k : ℕ` and any affine point
`P₁ = (u₁, v₁)` on `curve25519.toWeierstrass` with `u₁ ≠ 0`, `montgomeryLadder k u₁.val` computes
the exact `u`-coordinate of `(k % 2 ^ 255) • P₁`. -/
theorem montgomeryLadder_eq_uCoord {u₁ v₁ : Fp25519}
    (h₁ : curve25519.toWeierstrass.toAffine.Nonsingular u₁ v₁) (hu₁ : u₁ ≠ 0) (k : ℕ) :
    (montgomeryLadder k u₁.val : Fp25519) =
      uCoord ((k % 2 ^ 255) • Affine.Point.some u₁ v₁ h₁) := by
  have hu_mod : u₁.val % p25519 = u₁.val := Nat.mod_eq_of_lt u₁.val_lt
  have hinit : ladderInvariant (Affine.Point.some u₁ v₁ h₁) 0 ⟨1, 0, u₁.val, 1, false⟩ := by
    simp only [ladderInvariant, cswapState, Bool.false_eq_true, ↓reduceIte, zero_nsmul, zero_add,
      one_nsmul, RepresentsU, Nat.cast_one, Nat.cast_zero, ZMod.natCast_zmod_val, mul_one]
    exact ⟨⟨one_ne_zero, trivial⟩, ⟨one_ne_zero, trivial⟩⟩
  have hloop := ladderLoop_preserves_invariant h₁ hu₁ k 255 0 ⟨1, 0, u₁.val, 1, false⟩ hinit
  simp only [zero_mul, zero_add] at hloop
  simp only [montgomeryLadder, hu_mod, natCast_fpMul, natCast_fpInv]
  exact mul_inv_eq_uCoord_of_representsU hloop.1

/-- **Diffie–Hellman commutativity of `montgomeryLadder`**: if `P₁ = (u₁, v₁)` is an affine point
with `u₁ ≠ 0`, `a, b < 2 ^ 255`, and both `a • P₁` and `b • P₁` have nonzero `u`-coordinates,
then `montgomeryLadder a (montgomeryLadder b u₁.val) =
montgomeryLadder b (montgomeryLadder a u₁.val)`. -/
theorem montgomeryLadder_comm_of_point {u₁ v₁ : Fp25519}
    (h₁ : curve25519.toWeierstrass.toAffine.Nonsingular u₁ v₁) (hu₁ : u₁ ≠ 0)
    {a b : ℕ} (ha : a < 2 ^ 255) (hb : b < 2 ^ 255)
    (haP : uCoord (a • Affine.Point.some u₁ v₁ h₁) ≠ 0)
    (hbP : uCoord (b • Affine.Point.some u₁ v₁ h₁) ≠ 0) :
    montgomeryLadder a (montgomeryLadder b u₁.val) =
      montgomeryLadder b (montgomeryLadder a u₁.val) := by
  set P₁ := Affine.Point.some u₁ v₁ h₁
  have ha_mod : a % 2 ^ 255 = a := Nat.mod_eq_of_lt ha
  have hb_mod : b % 2 ^ 255 = b := Nat.mod_eq_of_lt hb
  have hA : (montgomeryLadder a u₁.val : Fp25519) = uCoord (a • P₁) := by
    rw [montgomeryLadder_eq_uCoord h₁ hu₁ a, ha_mod]
  have hB : (montgomeryLadder b u₁.val : Fp25519) = uCoord (b • P₁) := by
    rw [montgomeryLadder_eq_uCoord h₁ hu₁ b, hb_mod]
  cases ha_eq : a • P₁ with
  | zero =>
    rw [ha_eq] at haP
    exact absurd rfl haP
  | some uA vA hA_ns =>
    cases hb_eq : b • P₁ with
    | zero =>
      rw [hb_eq] at hbP
      exact absurd rfl hbP
    | some uB vB hB_ns =>
      rw [ha_eq, uCoord_some] at haP hA
      rw [hb_eq, uCoord_some] at hbP hB
      have hAval : montgomeryLadder a u₁.val = uA.val := by
        have := congrArg ZMod.val hA
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (montgomeryLadder_lt _ _)] at this
      have hBval : montgomeryLadder b u₁.val = uB.val := by
        have := congrArg ZMod.val hB
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (montgomeryLadder_lt _ _)] at this
      have hL : ((montgomeryLadder a (montgomeryLadder b u₁.val) : ℕ) : Fp25519).val =
          montgomeryLadder a (montgomeryLadder b u₁.val) := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (montgomeryLadder_lt _ _)]
      have hR : ((montgomeryLadder b (montgomeryLadder a u₁.val) : ℕ) : Fp25519).val =
          montgomeryLadder b (montgomeryLadder a u₁.val) := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (montgomeryLadder_lt _ _)]
      rw [← hL, ← hR]
      exact congrArg ZMod.val (by
        rw [hBval, montgomeryLadder_eq_uCoord hB_ns hbP a, ha_mod, ← hb_eq,
          hAval, montgomeryLadder_eq_uCoord hA_ns haP b, hb_mod, ← ha_eq,
          ← mul_nsmul', ← mul_nsmul', mul_comm])

end Cslib.Crypto.Curve25519
