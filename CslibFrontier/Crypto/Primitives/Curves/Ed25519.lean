/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Curves.Curve25519
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Edwards
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Hasse
import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ed25519 twisted Edwards curve and digital signature scheme

This module formalizes the twisted Edwards curve `edwards25519`
(`-x² + y² = 1 + d x² y²` over `Fp25519` with `d = -121665 / 121666`) and the `Ed25519`
digital signature scheme (RFC 8032 [JosefssonLiusvaara2017], Sections 3 and 5.1), together with
the birational isomorphism to `curve25519` (RFC 7748 [LangleyHamburgTurner2016], Section 4.1).

The isomorphism `(x, y) ↦ (sqrtMinusOne * x, y)` onto `untwistedEdwards25519 : EdwardsCurve Fp25519`
together with `not_isSquare_d25519` ensures non-vanishing denominators for the complete unified
addition law, and `toWeierstrassAddEquiv : Ed25519Point ≃+ curve25519.toWeierstrass.toAffine.Point`
transports the group structure (`AddCommGroup Ed25519Point`). Kernel-verified primality of
`ell25519` via `Cslib.Pratt` (`ell25519_prime`), extended homogeneous arithmetic (`ExtPoint`),
Hasse's bound (`natCard_ed25519Point : Nat.card Ed25519Point = 8 * ell25519`), unconditional
X25519 DH commutativity (`x25519_dh_comm`), canonical 32-byte point encoding/decoding
(`decodePoint_encodePoint`, `encodePoint_of_decodePoint_eq_some`), and Ed25519 `keygen`, `sign`,
`verify` with honest verification correctness (`verify_sign`) are all proved without axioms.

## Main definitions

* `Cslib.Crypto.Ed25519.d25519`, `Cslib.Crypto.Ed25519.sqrtMinusOne`,
  `Cslib.Crypto.Ed25519.ell25519`: curve parameter `d`, square root of `-1`, and subgroup order.
* `Cslib.Crypto.Ed25519.untwistedEdwards25519`, `Cslib.Crypto.Ed25519.Ed25519Point`: untwisted
  model and affine twisted Edwards group with complete `AddCommGroup` law.
* `Cslib.Crypto.Ed25519.toUntwistedEquiv`, `Cslib.Crypto.Ed25519.toWeierstrassAddEquiv`:
  explicit isomorphisms to `untwistedEdwards25519` and `curve25519.toWeierstrass.toAffine.Point`.
* `Cslib.Crypto.Ed25519.ExtPoint`, `Cslib.Crypto.Ed25519.extAdd`,
  `Cslib.Crypto.Ed25519.extScalarMulBits`: RFC 8032 Section 5.1.4 extended coordinates.
* `Cslib.Crypto.Ed25519.basePoint`, `Cslib.Crypto.Ed25519.Ed25519Subgroup`: canonical base point
  and prime-order cyclic subgroup.
* `Cslib.Crypto.Ed25519.encodePoint`, `Cslib.Crypto.Ed25519.decodePoint`,
  `Cslib.Crypto.Ed25519.keygen`, `Cslib.Crypto.Ed25519.sign`, `Cslib.Crypto.Ed25519.verify`:
  RFC 8032 point codecs and Ed25519 signature algorithms.

## References

* [S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032,
  January 2017][JosefssonLiusvaara2017], Sections 3 and 5.1.
* [A. Langley, M. Hamburg and S. Turner, *Elliptic Curves for Security*, RFC 7748,
  January 2016][LangleyHamburgTurner2016], Section 4.1.
-/

public section

namespace Cslib.Crypto.Ed25519

open Cslib.Crypto Cslib.Crypto.Curve25519 WeierstrassCurve

/-! ### Constants and field-theoretic properties -/

/-- Canonical integer representative of `d = -121665 / 121666 (mod p25519)`
([JosefssonLiusvaara2017], Section 5.1). -/
@[expose] def d25519Nat : ℕ :=
  37095705934669439343138083508754565189542113879843219016388785533085940283555

/-- The twisted Edwards curve parameter `d = -121665 / 121666` in `Fp25519`. -/
@[expose] def d25519 : Fp25519 := (d25519Nat : Fp25519)

/-- Canonical integer representative of `sqrt(-1) = 2 ^ ((p25519 - 1) / 4) mod p25519`
([JosefssonLiusvaara2017], Section 5.1.1). -/
@[expose] def sqrtMinusOneNat : ℕ :=
  19681161376707505956807079304988542015446066515923890162744021073123829784752

/-- The canonical square root of `-1` in `Fp25519`. -/
@[expose] def sqrtMinusOne : Fp25519 := (sqrtMinusOneNat : Fp25519)

/-- Integer representative of `sqrt(-486664) mod p25519` matching the RFC 7748 Section 4.1
birational base point correspondence. -/
@[expose] def birationalCNat : ℕ :=
  51042569399160536130206135233146329284152202253034631822681833788666877215207

/-- The scaling factor `c = sqrt(-486664)` in `Fp25519` for the birational map between
`edwards25519` and `curve25519` ([LangleyHamburgTurner2016], Section 4.1). -/
@[expose] def birationalC : Fp25519 := (birationalCNat : Fp25519)

/-- `d25519Nat < p25519`. -/
theorem d25519Nat_lt : d25519Nat < p25519 := by decide

/-- `sqrtMinusOneNat < p25519`. -/
theorem sqrtMinusOneNat_lt : sqrtMinusOneNat < p25519 := by decide

/-- `sqrtMinusOneNat = Nat.powMod 2 ((p25519 - 1) / 4) p25519`. -/
theorem sqrtMinusOneNat_eq_powMod :
    sqrtMinusOneNat = Nat.powMod 2 ((p25519 - 1) / 4) p25519 := by decide +kernel

/-- `sqrtMinusOne ^ 2 = -1` in `Fp25519`. -/
@[simp, scoped grind =] theorem sqrtMinusOne_sq : sqrtMinusOne ^ 2 = -1 := by
  have h : (sqrtMinusOneNat ^ 2 + 1) % p25519 = 0 := by decide +kernel
  have hcast : ((sqrtMinusOneNat ^ 2 + 1 : ℕ) : Fp25519) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)
  push_cast at hcast
  exact eq_neg_of_add_eq_zero_left hcast

/-- `sqrtMinusOne ≠ 0` in `Fp25519`. -/
theorem sqrtMinusOne_ne_zero : sqrtMinusOne ≠ 0 := by
  intro h
  have h1 : (0 : Fp25519) = -1 := by simpa [h] using sqrtMinusOne_sq
  exact neg_ne_zero.mpr one_ne_zero h1.symm

/-- `d25519 = -(121665 : Fp25519) / 121666`. -/
theorem d25519_eq : d25519 = -(121665 : Fp25519) / (121666 : Fp25519) := by
  have h121666 : (121666 : Fp25519) ≠ 0 := by
    intro h
    have hd := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff 121666 p25519).mp h)
    exact absurd hd (by decide)
  rw [eq_div_iff h121666]
  have hmod : (d25519Nat * 121666 + 121665) % p25519 = 0 := by decide +kernel
  have hcast : ((d25519Nat * 121666 + 121665 : ℕ) : Fp25519) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hmod)
  push_cast at hcast
  exact eq_neg_of_add_eq_zero_left hcast

/-- `birationalC ^ 2 = -((montgomeryA : Fp25519) + 2)`. -/
theorem birationalC_sq : birationalC ^ 2 = -((montgomeryA : Fp25519) + 2) := by
  have hmod : (birationalCNat ^ 2 + (montgomeryA + 2)) % p25519 = 0 := by decide +kernel
  have hcast : ((birationalCNat ^ 2 + (montgomeryA + 2) : ℕ) : Fp25519) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hmod)
  push_cast at hcast
  exact eq_neg_of_add_eq_zero_left hcast

/-- `birationalC ≠ 0`. -/
theorem birationalC_ne_zero : birationalC ≠ 0 := by
  intro h
  have h0 : ((montgomeryA : Fp25519) + 2) = 0 := by
    have := birationalC_sq
    rw [h, zero_pow two_ne_zero] at this
    exact neg_eq_zero.mp this.symm
  have hmod : (montgomeryA + 2) % p25519 = 0 :=
    Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast h0))
  exact absurd hmod (by decide)

/-- Relation `d25519 * (montgomeryA + 2) = 2 - montgomeryA` in `Fp25519`. -/
theorem d25519_mul_add_two :
    d25519 * ((montgomeryA : Fp25519) + 2) = 2 - (montgomeryA : Fp25519) := by
  have hmod : (d25519Nat * (montgomeryA + 2) + montgomeryA) % p25519 = 2 % p25519 := by
    decide +kernel
  have hcast : ((d25519Nat * (montgomeryA + 2) + montgomeryA : ℕ) : Fp25519) = (2 : Fp25519) :=
    (natCast_fp25519_eq_iff _ _).mpr hmod
  push_cast at hcast
  rw [d25519]
  linear_combination hcast

/-- Euler's criterion helper: if `a ^ ((p25519 - 1) / 2) = -1` in `Fp25519`, then `a` is not a
square in `Fp25519`. -/
theorem not_isSquare_of_euler_neg_one {a : Fp25519}
    (heuler : a ^ ((p25519 - 1) / 2) = -1) : ¬ IsSquare a := by
  rintro ⟨r, rfl⟩
  have hr : r ≠ 0 := by
    intro hr0
    rw [hr0, mul_zero, zero_pow (by decide : (p25519 - 1) / 2 ≠ 0)] at heuler
    exact neg_ne_zero.mpr one_ne_zero heuler.symm
  have hpow : (r * r) ^ ((p25519 - 1) / 2) = r ^ (p25519 - 1) := by
    rw [← sq, ← pow_mul]
    congr 1
  rw [hpow, ZMod.pow_card_sub_one_eq_one hr] at heuler
  have h2 : (2 : Fp25519) = 0 := by linear_combination heuler
  exact two_ne_zero_fp25519 h2

private lemma euler_neg_one_of_powMod {a : ℕ}
    (h : Nat.powMod a ((p25519 - 1) / 2) p25519 = p25519 - 1) :
    (a : Fp25519) ^ ((p25519 - 1) / 2) = -1 := by
  have h1 : ((Nat.powMod a ((p25519 - 1) / 2) p25519 : ℕ) : Fp25519) =
      ((p25519 - 1 : ℕ) : Fp25519) := congrArg Nat.cast h
  rw [Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow,
    Nat.cast_sub (by decide : 1 ≤ p25519), ZMod.natCast_self, Nat.cast_one, zero_sub] at h1
  exact h1

/-- `d25519` is not a square in `Fp25519`. -/
theorem not_isSquare_d25519 : ¬ IsSquare d25519 :=
  not_isSquare_of_euler_neg_one (euler_neg_one_of_powMod (by decide +kernel))

/-- `-d25519` is not a square in `Fp25519` (since `-1 = sqrtMinusOne ^ 2` is a square). -/
theorem not_isSquare_neg_d25519 : ¬ IsSquare (-d25519) := by
  rintro ⟨r, hr⟩
  refine not_isSquare_d25519 ⟨r / sqrtMinusOne, ?_⟩
  have hi : sqrtMinusOne ≠ 0 := sqrtMinusOne_ne_zero
  field_simp [hi]
  linear_combination hr + d25519 * sqrtMinusOne_sq

/-- `montgomeryA - 2 = 486660` is not a square in `Fp25519`, so `u = -1` never occurs on
`curve25519`. -/
theorem not_isSquare_montgomeryA_sub_two : ¬ IsSquare ((montgomeryA : Fp25519) - 2) := by
  have hcast : ((montgomeryA - 2 : ℕ) : Fp25519) = (montgomeryA : Fp25519) - 2 := by
    rw [Nat.cast_sub (by decide : 2 ≤ montgomeryA), Nat.cast_ofNat]
  rw [← hcast]
  exact not_isSquare_of_euler_neg_one (euler_neg_one_of_powMod (by decide +kernel))

/-- `montgomeryA ^ 2 - 4` is not a square in `Fp25519`, so `(0, 0)` is the unique 2-torsion point
on `curve25519`. -/
theorem not_isSquare_montgomeryA_sq_sub_four : ¬ IsSquare ((montgomeryA : Fp25519) ^ 2 - 4) := by
  have hcast : ((montgomeryA ^ 2 - 4 : ℕ) : Fp25519) = (montgomeryA : Fp25519) ^ 2 - 4 := by
    rw [Nat.cast_sub (by decide : 4 ≤ montgomeryA ^ 2), Nat.cast_pow, Nat.cast_ofNat]
  rw [← hcast]
  exact not_isSquare_of_euler_neg_one (euler_neg_one_of_powMod (by decide +kernel))

/-- `d25519 ≠ 0` in `Fp25519`. -/
theorem d25519_ne_zero : d25519 ≠ 0 := fun h => not_isSquare_d25519 (h ▸ IsSquare.zero)

/-- `d25519 ≠ -1` in `Fp25519`. -/
theorem d25519_ne_neg_one : d25519 ≠ -1 := fun h =>
  not_isSquare_d25519 ⟨sqrtMinusOne, by rw [h, ← sq, sqrtMinusOne_sq]⟩

/-- `1 + d25519 ≠ 0` in `Fp25519`. -/
theorem one_add_d25519_ne_zero : 1 + d25519 ≠ 0 := fun h =>
  d25519_ne_neg_one (eq_neg_of_add_eq_zero_right h)

/-- `d25519 * y ^ 2 + 1 ≠ 0` for all `y : Fp25519`. -/
theorem d25519_mul_sq_add_one_ne_zero (y : Fp25519) : d25519 * y ^ 2 + 1 ≠ 0 := by
  intro h
  by_cases hy : y = 0
  · rw [hy, zero_pow two_ne_zero, mul_zero, zero_add] at h
    exact one_ne_zero h
  · refine not_isSquare_d25519 ⟨sqrtMinusOne / y, ?_⟩
    field_simp [hy]
    linear_combination h - sqrtMinusOne_sq

/-! ### Untwisted Edwards bridge and `Ed25519Point` -/

/-- The untwisted Edwards curve `u² + v² = 1 + (-d25519) u² v²` over `Fp25519`, isomorphic to
`edwards25519` via `(x, y) ↦ (sqrtMinusOne * x, y)`. -/
@[expose] def untwistedEdwards25519 : EdwardsCurve Fp25519 where
  d := -d25519
  d_ne_zero := neg_ne_zero.mpr d25519_ne_zero
  d_ne_one := fun h => d25519_ne_neg_one (by linear_combination -h)

/-- The affine twisted Edwards equation `-x² + y² = 1 + d25519 * x² * y²` defining `edwards25519`
([JosefssonLiusvaara2017], Section 5.1). -/
@[expose] def Equation (x y : Fp25519) : Prop :=
  -x ^ 2 + y ^ 2 = 1 + d25519 * x ^ 2 * y ^ 2

instance (x y : Fp25519) : Decidable (Equation x y) :=
  inferInstanceAs (Decidable (_ = _))

/-- An affine point `(x, y)` on `edwards25519`. -/
@[ext]
structure Ed25519Point where
  /-- The `x`-coordinate in `Fp25519`. -/
  x : Fp25519
  /-- The `y`-coordinate in `Fp25519`. -/
  y : Fp25519
  /-- Witness that `(x, y)` satisfies the twisted Edwards curve equation. -/
  eq : Equation x y
  deriving DecidableEq

/-- Explicit bijection `(x, y) ↦ (sqrtMinusOne * x, y)` from `Ed25519Point` to
`untwistedEdwards25519.Point`. -/
@[expose] def toUntwistedEquiv : Ed25519Point ≃ untwistedEdwards25519.Point where
  toFun P :=
    ⟨sqrtMinusOne * P.x, P.y, by
      have heq : -P.x ^ 2 + P.y ^ 2 = 1 + d25519 * P.x ^ 2 * P.y ^ 2 := P.eq
      simp only [EdwardsCurve.Equation, untwistedEdwards25519]
      linear_combination heq + (P.x ^ 2 + d25519 * P.x ^ 2 * P.y ^ 2) * sqrtMinusOne_sq⟩
  invFun Q :=
    ⟨-sqrtMinusOne * Q.x, Q.y, by
      have heq : Q.x ^ 2 + Q.y ^ 2 = 1 + -d25519 * Q.x ^ 2 * Q.y ^ 2 := Q.eq
      simp only [Equation]
      linear_combination heq - (Q.x ^ 2 + d25519 * Q.x ^ 2 * Q.y ^ 2) * sqrtMinusOne_sq⟩
  left_inv P := by
    ext
    · change -sqrtMinusOne * (sqrtMinusOne * P.x) = P.x
      linear_combination -P.x * sqrtMinusOne_sq
    · rfl
  right_inv Q := by
    ext
    · change sqrtMinusOne * (-sqrtMinusOne * Q.x) = Q.x
      linear_combination -Q.x * sqrtMinusOne_sq
    · rfl

/-- The `x`-coordinate of `toUntwistedEquiv P` is `sqrtMinusOne * P.x`. -/
@[simp] theorem toUntwistedEquiv_x (P : Ed25519Point) :
    (toUntwistedEquiv P).x = sqrtMinusOne * P.x := rfl

/-- The `y`-coordinate of `toUntwistedEquiv P` is `P.y`. -/
@[simp] theorem toUntwistedEquiv_y (P : Ed25519Point) :
    (toUntwistedEquiv P).y = P.y := rfl

private lemma untwisted_d_prod (P Q : Ed25519Point) :
    (-d25519) * (sqrtMinusOne * P.x) * (sqrtMinusOne * Q.x) * P.y * Q.y =
      d25519 * P.x * Q.x * P.y * Q.y := by
  linear_combination -d25519 * P.x * Q.x * P.y * Q.y * sqrtMinusOne_sq

private lemma untwisted_add_x (P Q : Ed25519Point) :
    (untwistedEdwards25519.add (not_isSquare_neg_d25519 : ¬ IsSquare untwistedEdwards25519.d)
      (toUntwistedEquiv P) (toUntwistedEquiv Q)).x =
      sqrtMinusOne * ((P.x * Q.y + Q.x * P.y) / (1 + d25519 * P.x * Q.x * P.y * Q.y)) := by
  have h0 := untwistedEdwards25519.add_x
    (not_isSquare_neg_d25519 : ¬ IsSquare untwistedEdwards25519.d)
    (toUntwistedEquiv P) (toUntwistedEquiv Q)
  rw [toUntwistedEquiv_x, toUntwistedEquiv_x, toUntwistedEquiv_y, toUntwistedEquiv_y] at h0
  change _ = (sqrtMinusOne * P.x * Q.y + sqrtMinusOne * Q.x * P.y) /
      (1 + (-d25519) * (sqrtMinusOne * P.x) * (sqrtMinusOne * Q.x) * P.y * Q.y) at h0
  rw [h0, untwisted_d_prod]; ring

private lemma untwisted_add_y (P Q : Ed25519Point) :
    (untwistedEdwards25519.add (not_isSquare_neg_d25519 : ¬ IsSquare untwistedEdwards25519.d)
      (toUntwistedEquiv P) (toUntwistedEquiv Q)).y =
      (P.y * Q.y + P.x * Q.x) / (1 - d25519 * P.x * Q.x * P.y * Q.y) := by
  have h0 := untwistedEdwards25519.add_y
    (not_isSquare_neg_d25519 : ¬ IsSquare untwistedEdwards25519.d)
    (toUntwistedEquiv P) (toUntwistedEquiv Q)
  rw [toUntwistedEquiv_x, toUntwistedEquiv_x, toUntwistedEquiv_y, toUntwistedEquiv_y] at h0
  change _ = (P.y * Q.y - sqrtMinusOne * P.x * (sqrtMinusOne * Q.x)) /
      (1 - (-d25519) * (sqrtMinusOne * P.x) * (sqrtMinusOne * Q.x) * P.y * Q.y) at h0
  rw [h0, untwisted_d_prod]; congr 1
  linear_combination -P.x * Q.x * sqrtMinusOne_sq

/-- Both denominators `1 ± d25519 * P.x * Q.x * P.y * Q.y` of the twisted Edwards addition law
never vanish on `Ed25519Point`. -/
theorem denom_ne_zero (P Q : Ed25519Point) :
    1 + d25519 * P.x * Q.x * P.y * Q.y ≠ 0 ∧ 1 - d25519 * P.x * Q.x * P.y * Q.y ≠ 0 := by
  have hden := untwistedEdwards25519.denom_ne_zero not_isSquare_neg_d25519
    (toUntwistedEquiv P) (toUntwistedEquiv Q)
  rw [toUntwistedEquiv_x, toUntwistedEquiv_x, toUntwistedEquiv_y, toUntwistedEquiv_y] at hden
  change 1 + (-d25519) * (sqrtMinusOne * P.x) * (sqrtMinusOne * Q.x) * P.y * Q.y ≠ 0 ∧
    1 - (-d25519) * (sqrtMinusOne * P.x) * (sqrtMinusOne * Q.x) * P.y * Q.y ≠ 0 at hden
  rwa [untwisted_d_prod] at hden

/-- The neutral point `(0, 1)` on `edwards25519`. -/
@[expose] def edZero : Ed25519Point := ⟨0, 1, by simp [Equation]⟩

/-- Point negation `(x, y) ↦ (-x, y)` on `edwards25519`. -/
@[expose] def edNeg (P : Ed25519Point) : Ed25519Point :=
  ⟨-P.x, P.y, by simpa [Equation] using P.eq⟩

/-- Complete unified twisted Edwards addition law on `Ed25519Point`
([JosefssonLiusvaara2017], Section 3). -/
@[expose] def edAdd (P Q : Ed25519Point) : Ed25519Point where
  x := (P.x * Q.y + Q.x * P.y) / (1 + d25519 * P.x * Q.x * P.y * Q.y)
  y := (P.y * Q.y + P.x * Q.x) / (1 - d25519 * P.x * Q.x * P.y * Q.y)
  eq := by
    have hsum := (untwistedEdwards25519.add not_isSquare_neg_d25519
      (toUntwistedEquiv P) (toUntwistedEquiv Q)).eq
    rw [EdwardsCurve.Equation, untwisted_add_x, untwisted_add_y] at hsum
    simp only [Equation, untwistedEdwards25519] at hsum ⊢
    set X := (P.x * Q.y + Q.x * P.y) / (1 + d25519 * P.x * Q.x * P.y * Q.y)
    set Y := (P.y * Q.y + P.x * Q.x) / (1 - d25519 * P.x * Q.x * P.y * Q.y)
    linear_combination hsum - (X ^ 2 + d25519 * X ^ 2 * Y ^ 2) * sqrtMinusOne_sq

/-- `toUntwistedEquiv` preserves addition. -/
theorem toUntwistedEquiv_add (P Q : Ed25519Point) :
    toUntwistedEquiv (edAdd P Q) =
      untwistedEdwards25519.add not_isSquare_neg_d25519
        (toUntwistedEquiv P) (toUntwistedEquiv Q) := by
  ext
  · exact (untwisted_add_x P Q).symm
  · exact (untwisted_add_y P Q).symm

/-- Left identity for `edAdd`. -/
theorem edAdd_zero_left (P : Ed25519Point) : edAdd edZero P = P := by
  ext <;> simp [edAdd, edZero]

/-- Right identity for `edAdd`. -/
theorem edAdd_zero_right (P : Ed25519Point) : edAdd P edZero = P := by
  ext <;> simp [edAdd, edZero]

/-- Commutativity of `edAdd`. -/
theorem edAdd_comm (P Q : Ed25519Point) : edAdd P Q = edAdd Q P := by
  ext <;> simp [edAdd] <;> ring

/-- Left inverse law for `edAdd`. -/
theorem edAdd_neg_left (P : Ed25519Point) : edAdd (edNeg P) P = edZero := by
  have hden := (denom_ne_zero (edNeg P) P).2
  have heq : -P.x ^ 2 + P.y ^ 2 = 1 + d25519 * P.x ^ 2 * P.y ^ 2 := P.eq
  simp only [edNeg] at hden
  ext
  · simp only [edAdd, edNeg, edZero]; ring
  · simp only [edAdd, edNeg, edZero]
    rw [div_eq_one_iff_eq hden]
    linear_combination heq

/-- The unique order-2 point `(0, -1)` on `edwards25519`. -/
@[expose] def order2Point : Ed25519Point := ⟨0, -1, by simp [Equation]⟩

private lemma edAdd_order2Point (P : Ed25519Point) :
    edAdd order2Point P = ⟨-P.x, -P.y, by simpa [Equation] using P.eq⟩ := by
  ext <;> simp [edAdd, order2Point]

/-! ### Birational isomorphism with `curve25519` and `AddCommGroup Ed25519Point` -/

/-- Affine equation for `curve25519.toWeierstrass.toAffine`. -/
theorem weierstrass_eq_iff (u v : Fp25519) :
    curve25519.toWeierstrass.toAffine.Equation u v ↔
      v ^ 2 = u ^ 3 + (montgomeryA : Fp25519) * u ^ 2 + u := by
  rw [← curve25519.equation_iff_toWeierstrass u v]
  simp [MontgomeryCurve.Equation, curve25519]

private lemma weierstrass_u_ne_neg_one {u v : Fp25519}
    (h : curve25519.toWeierstrass.toAffine.Equation u v) : u ≠ -1 := by
  intro hu
  rw [weierstrass_eq_iff, hu] at h
  exact not_isSquare_montgomeryA_sub_two ⟨v, by linear_combination -h⟩

private lemma weierstrass_v_ne_zero_of_u_ne_zero {u v : Fp25519}
    (h : curve25519.toWeierstrass.toAffine.Equation u v) (hu : u ≠ 0) : v ≠ 0 := by
  intro hv
  rw [weierstrass_eq_iff, hv] at h
  have hquad : u ^ 2 + (montgomeryA : Fp25519) * u + 1 = 0 :=
    mul_left_cancel₀ hu (by linear_combination -h)
  exact not_isSquare_montgomeryA_sq_sub_four ⟨2 * u + (montgomeryA : Fp25519), by
    linear_combination -4 * hquad⟩

private lemma weierstrass_u_eq_zero_iff_v_eq_zero {u v : Fp25519}
    (h : curve25519.toWeierstrass.toAffine.Equation u v) : u = 0 ↔ v = 0 := by
  constructor
  · intro hu
    rw [weierstrass_eq_iff, hu] at h
    exact sq_eq_zero_iff.mp (by linear_combination h)
  · intro hv
    by_contra hu
    exact weierstrass_v_ne_zero_of_u_ne_zero h hu hv

private lemma weierstrass_negY (u v : Fp25519) :
    curve25519.toWeierstrass.toAffine.negY u v = -v := by
  simp [Affine.negY, toWeierstrass_eq_ofCubic]

private lemma weierstrass_addX (u₁ u₂ lam : Fp25519) :
    curve25519.toWeierstrass.toAffine.addX u₁ u₂ lam =
      lam ^ 2 - u₁ - u₂ - (montgomeryA : Fp25519) := by
  simp [Affine.addX, toWeierstrass_eq_ofCubic]; ring

private lemma weierstrass_addY (u₁ u₂ v₁ lam : Fp25519) :
    curve25519.toWeierstrass.toAffine.addY u₁ u₂ v₁ lam =
      -(lam * (curve25519.toWeierstrass.toAffine.addX u₁ u₂ lam - u₁) + v₁) := by
  simp [Affine.addY, Affine.negAddY, Affine.negY, toWeierstrass_eq_ofCubic]

/-- The unique order-2 point `(0, 0)` on `curve25519.toWeierstrass.toAffine`. -/
@[expose] def weierstrassOrder2 : curve25519.toWeierstrass.toAffine.Point :=
  .some 0 0 (by exact Affine.equation_iff_nonsingular.mp ((weierstrass_eq_iff 0 0).mpr (by ring)))

private lemma ed_y_eq_one_imp_x_eq_zero {P : Ed25519Point} (hy : P.y = 1) : P.x = 0 := by
  have heq := P.eq
  simp only [Equation, hy, one_pow, mul_one] at heq
  have h0 : (1 + d25519) * P.x ^ 2 = 0 := by linear_combination -heq
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left one_add_d25519_ne_zero)

private lemma ed_y_eq_neg_one_imp_x_eq_zero {P : Ed25519Point} (hy : P.y = -1) : P.x = 0 := by
  have heq := P.eq
  simp only [Equation, hy, neg_sq, one_pow, mul_one] at heq
  have h0 : (1 + d25519) * P.x ^ 2 = 0 := by linear_combination -heq
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left one_add_d25519_ne_zero)

private lemma ed_x_eq_zero_iff (P : Ed25519Point) : P.x = 0 ↔ P.y = 1 ∨ P.y = -1 := by
  constructor
  · intro hx
    have heq := P.eq
    simp only [Equation, hx, zero_pow two_ne_zero, neg_zero, zero_add, mul_zero, zero_mul,
      add_zero] at heq
    have hfac : (P.y - 1) * (P.y + 1) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hfac with h | h
    · left; linear_combination h
    · right; linear_combination h
  · rintro (hy | hy)
    · exact ed_y_eq_one_imp_x_eq_zero hy
    · exact ed_y_eq_neg_one_imp_x_eq_zero hy

/-- Forward birational map `Ed25519Point → curve25519.toWeierstrass.toAffine.Point`
([LangleyHamburgTurner2016], Section 4.1). -/
@[expose] def toWeierstrass (P : Ed25519Point) : curve25519.toWeierstrass.toAffine.Point :=
  if hy : P.y = 1 then
    0
  else if hx : P.x = 0 then
    weierstrassOrder2
  else
    let u := (1 + P.y) / (1 - P.y)
    let v := birationalC * u / P.x
    Affine.Point.some u v (Affine.equation_iff_nonsingular.mp ((weierstrass_eq_iff u v).mpr (by
      have h1my : 1 - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      have heq : -P.x ^ 2 + P.y ^ 2 = 1 + d25519 * P.x ^ 2 * P.y ^ 2 := P.eq
      have hA : ((montgomeryA : Fp25519) + 2) ≠ 0 := fun h =>
        birationalC_ne_zero (sq_eq_zero_iff.mp (by rw [birationalC_sq, h, neg_zero]))
      have hAd : d25519 = (2 - (montgomeryA : Fp25519)) / ((montgomeryA : Fp25519) + 2) :=
        eq_div_of_mul_eq hA d25519_mul_add_two
      have heq' : (-P.x ^ 2 + P.y ^ 2) * ((montgomeryA : Fp25519) + 2) =
          ((montgomeryA : Fp25519) + 2) + (2 - (montgomeryA : Fp25519)) * P.x ^ 2 * P.y ^ 2 := by
        rw [hAd] at heq; field_simp [hA] at heq; linear_combination heq
      dsimp only [u, v]
      field_simp [h1my, hx]
      rw [birationalC_sq]
      linear_combination (1 + P.y) * heq')))

/-- Inverse birational map `curve25519.toWeierstrass.toAffine.Point → Ed25519Point`
([LangleyHamburgTurner2016], Section 4.1). -/
@[expose] def ofWeierstrass : curve25519.toWeierstrass.toAffine.Point → Ed25519Point
  | 0 => edZero
  | .some u v hns =>
    if hu : u = 0 then
      order2Point
    else
      let x := birationalC * u / v
      let y := (u - 1) / (u + 1)
      ⟨x, y, by
        have heq : v ^ 2 = u ^ 3 + (montgomeryA : Fp25519) * u ^ 2 + u :=
          (weierstrass_eq_iff u v).mp hns.1
        have hu1 : u + 1 ≠ 0 := fun h =>
          weierstrass_u_ne_neg_one hns.1 (eq_neg_of_add_eq_zero_left h)
        have hv : v ≠ 0 := weierstrass_v_ne_zero_of_u_ne_zero hns.1 hu
        have hA : ((montgomeryA : Fp25519) + 2) ≠ 0 := fun h =>
          birationalC_ne_zero (sq_eq_zero_iff.mp (by rw [birationalC_sq, h, neg_zero]))
        have hAd : d25519 = (2 - (montgomeryA : Fp25519)) / ((montgomeryA : Fp25519) + 2) :=
          eq_div_of_mul_eq hA d25519_mul_add_two
        change -x ^ 2 + y ^ 2 = 1 + d25519 * x ^ 2 * y ^ 2
        dsimp only [x, y]
        rw [hAd]
        field_simp [hu1, hv, hA]
        rw [birationalC_sq, heq]; ring⟩

/-- `ofWeierstrass` is a left inverse to `toWeierstrass`. -/
theorem ofWeierstrass_toWeierstrass (P : Ed25519Point) :
    ofWeierstrass (toWeierstrass P) = P := by
  unfold toWeierstrass
  split_ifs with hy hx
  · ext
    · exact (ed_y_eq_one_imp_x_eq_zero hy).symm
    · exact hy.symm
  · have hy' : P.y = -1 := ((ed_x_eq_zero_iff P).mp hx).resolve_left hy
    ext
    · exact hx.symm
    · exact hy'.symm
  · have h1my : 1 - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    have h1py : 1 + P.y ≠ 0 := fun h =>
      hx (ed_y_eq_neg_one_imp_x_eq_zero (eq_neg_of_add_eq_zero_right h))
    have hu : (1 + P.y) / (1 - P.y) ≠ 0 := div_ne_zero h1py h1my
    simp only [ofWeierstrass, hu, ↓reduceDIte]
    have h2 : (2 : Fp25519) ≠ 0 := two_ne_zero_fp25519
    have hc : birationalC ≠ 0 := birationalC_ne_zero
    ext
    · field_simp [h1my, h1py, hx, hc]
    · field_simp [h1my]
      rw [show 1 + P.y + (1 - P.y) = 2 by ring, div_eq_iff h2]; ring

/-- `toWeierstrass` is a left inverse to `ofWeierstrass`. -/
theorem toWeierstrass_ofWeierstrass (W : curve25519.toWeierstrass.toAffine.Point) :
    toWeierstrass (ofWeierstrass W) = W := by
  cases W with
  | zero =>
    change toWeierstrass edZero = 0
    simp [toWeierstrass, edZero]
  | some u v hns =>
    simp only [ofWeierstrass]
    split_ifs with hu
    · have hv : v = 0 := (weierstrass_u_eq_zero_iff_v_eq_zero hns.1).mp hu
      have h1 : (-1 : Fp25519) ≠ 1 := fun h =>
        two_ne_zero_fp25519 (by linear_combination -h)
      simp only [toWeierstrass, order2Point, h1, ↓reduceDIte]
      subst hu hv; rfl
    · have hu1 : u + 1 ≠ 0 := fun h =>
        weierstrass_u_ne_neg_one hns.1 (eq_neg_of_add_eq_zero_left h)
      have hv : v ≠ 0 := weierstrass_v_ne_zero_of_u_ne_zero hns.1 hu
      have h2 : (2 : Fp25519) ≠ 0 := two_ne_zero_fp25519
      have hy1 : (u - 1) / (u + 1) ≠ 1 := by
        intro h
        have h' := (div_eq_one_iff_eq hu1).mp h
        exact h2 (by linear_combination -h')
      have hx0 : birationalC * u / v ≠ 0 :=
        div_ne_zero (mul_ne_zero birationalC_ne_zero hu) hv
      simp only [toWeierstrass, hy1, hx0, ↓reduceDIte, Affine.Point.some.injEq]
      refine ⟨?_, ?_⟩
      · field_simp [hu1]
        rw [show u + 1 - (u - 1) = 2 by ring, div_eq_iff h2]; ring
      · have hc : birationalC ≠ 0 := birationalC_ne_zero
        field_simp [hu1, hv, hu, hc]
        rw [show u + 1 - (u - 1) = 2 by ring, div_eq_iff h2]; ring

/-- Bijection between `Ed25519Point` and `curve25519.toWeierstrass.toAffine.Point`. -/
@[expose] def toWeierstrassEquiv : Ed25519Point ≃ curve25519.toWeierstrass.toAffine.Point where
  toFun := toWeierstrass
  invFun := ofWeierstrass
  left_inv := ofWeierstrass_toWeierstrass
  right_inv := toWeierstrass_ofWeierstrass

/-- `Ed25519Point` is finite. -/
instance instFiniteEd25519Point : Finite Ed25519Point :=
  Finite.of_equiv _ toWeierstrassEquiv.symm

private lemma ofWeierstrass_neg (W : curve25519.toWeierstrass.toAffine.Point) :
    ofWeierstrass (-W) = edNeg (ofWeierstrass W) := by
  cases W with
  | zero =>
    change ofWeierstrass (-0) = edNeg (ofWeierstrass 0)
    rw [neg_zero]
    ext <;> simp [ofWeierstrass, edNeg, edZero]
  | some u v hns =>
    rw [Affine.Point.neg_some]
    simp only [ofWeierstrass, weierstrass_negY]
    split_ifs with hu
    · ext <;> simp [edNeg, order2Point]
    · ext
      · simp only [edNeg, div_neg]
      · rfl

private lemma ofWeierstrass_add_order2 (W : curve25519.toWeierstrass.toAffine.Point) :
    ofWeierstrass (weierstrassOrder2 + W) = edAdd order2Point (ofWeierstrass W) := by
  cases W with
  | zero =>
    change ofWeierstrass (weierstrassOrder2 + 0) = edAdd order2Point edZero
    rw [add_zero, edAdd_zero_right]
    simp [weierstrassOrder2, ofWeierstrass]
  | some u v hns =>
    by_cases hu : u = 0
    · have hv : v = 0 := (weierstrass_u_eq_zero_iff_v_eq_zero hns.1).mp hu
      subst hu hv
      have hadd : weierstrassOrder2 + Affine.Point.some 0 0 hns = 0 :=
        Affine.Point.add_of_Y_eq rfl (by rw [weierstrass_negY]; ring)
      rw [hadd]
      ext <;> simp [ofWeierstrass, edAdd, order2Point, edZero]
    · have hv : v ≠ 0 := weierstrass_v_ne_zero_of_u_ne_zero hns.1 hu
      have heq : v ^ 2 = u ^ 3 + (montgomeryA : Fp25519) * u ^ 2 + u :=
        (weierstrass_eq_iff u v).mp hns.1
      have hsum : weierstrassOrder2 + Affine.Point.some u v hns =
          Affine.Point.some (1 / u) (-v / u ^ 2)
            (Affine.equation_iff_nonsingular.mp ((weierstrass_eq_iff _ _).mpr (by
              field_simp [hu]; linear_combination heq))) := by
        dsimp [weierstrassOrder2]
        rw [Affine.Point.add_some (fun ⟨h, _⟩ => hu h.symm)]
        simp only [Affine.Point.some.injEq]
        have hslope : curve25519.toWeierstrass.toAffine.slope 0 u 0 v = v / u := by
          rw [Affine.slope_of_X_ne (Ne.symm hu)]; field_simp [hu]; ring
        have hx : curve25519.toWeierstrass.toAffine.addX 0 u (v / u) = 1 / u := by
          rw [weierstrass_addX]; field_simp [hu]; linear_combination heq
        refine ⟨by rw [hslope, hx], ?_⟩
        rw [weierstrass_addY, hslope, hx]
        field_simp [hu]; ring
      rw [hsum]
      have hinv : (1 : Fp25519) / u ≠ 0 := div_ne_zero one_ne_zero hu
      have hu1 : u + 1 ≠ 0 := fun h =>
        weierstrass_u_ne_neg_one hns.1 (eq_neg_of_add_eq_zero_left h)
      have h1u : 1 + u ≠ 0 := by rwa [add_comm]
      simp only [ofWeierstrass, hu, hinv, ↓reduceDIte, edAdd_order2Point]
      ext
      · field_simp [hu, hv]
      · field_simp [hu, hu1, h1u]; ring

private lemma ofWeierstrass_double {u v : Fp25519}
    (hns : curve25519.toWeierstrass.toAffine.Nonsingular u v) (hu : u ≠ 0) :
    ofWeierstrass (Affine.Point.some u v hns + Affine.Point.some u v hns) =
      edAdd (ofWeierstrass (Affine.Point.some u v hns))
        (ofWeierstrass (Affine.Point.some u v hns)) := by
  have hv : v ≠ 0 := weierstrass_v_ne_zero_of_u_ne_zero hns.1 hu
  have h2 : (2 : Fp25519) ≠ 0 := two_ne_zero_fp25519
  have hne : v ≠ curve25519.toWeierstrass.toAffine.negY u v := by
    rw [weierstrass_negY]; intro h; exact mul_ne_zero h2 hv (by linear_combination h)
  have heq : v ^ 2 = u ^ 3 + (montgomeryA : Fp25519) * u ^ 2 + u :=
    (weierstrass_eq_iff u v).mp hns.1
  have hu1 : u + 1 ≠ 0 := fun h =>
    weierstrass_u_ne_neg_one hns.1 (eq_neg_of_add_eq_zero_left h)
  have hA2 : (montgomeryA : Fp25519) + 2 ≠ 0 := fun h =>
    birationalC_ne_zero (sq_eq_zero_iff.mp (by rw [birationalC_sq, h, neg_zero]))
  have hslope : curve25519.toWeierstrass.toAffine.slope u u v v =
      (3 * u ^ 2 + 2 * (montgomeryA : Fp25519) * u + 1) / (2 * v) := by
    rw [Affine.slope_of_Y_ne rfl hne]
    simp only [toWeierstrass_eq_ofCubic, ofCubic_a₁, ofCubic_a₂, ofCubic_a₃, ofCubic_a₄,
      Affine.negY, zero_mul, sub_zero]
    congr 1; ring
  have haddX : curve25519.toWeierstrass.toAffine.addX u u
      (curve25519.toWeierstrass.toAffine.slope u u v v) = (u ^ 2 - 1) ^ 2 / (4 * v ^ 2) := by
    rw [weierstrass_addX, hslope]
    have h2v : 2 * v ≠ 0 := mul_ne_zero h2 hv
    rw [show (4 : Fp25519) * v ^ 2 = (2 * v) ^ 2 by ring]
    field_simp [h2v]
    linear_combination -(4 * (montgomeryA : Fp25519) + 8 * u) * heq
  rw [Affine.Point.add_some (fun ⟨_, h⟩ => hne h)]
  set u3 := curve25519.toWeierstrass.toAffine.addX u u
    (curve25519.toWeierstrass.toAffine.slope u u v v)
  set v3 := curve25519.toWeierstrass.toAffine.addY u u v
    (curve25519.toWeierstrass.toAffine.slope u u v v)
  have hns3 : curve25519.toWeierstrass.toAffine.Nonsingular u3 v3 :=
    Affine.nonsingular_add (h₁ := hns) (h₂ := hns) (fun ⟨_, h⟩ => hne h)
  change ofWeierstrass (Affine.Point.some u3 v3 hns3) = _
  have hu3_eq : u3 = (u ^ 2 - 1) ^ 2 / (4 * v ^ 2) := haddX
  by_cases hu_one : u = 1
  · have hu3_zero : u3 = 0 := by rw [hu3_eq, hu_one]; norm_num
    simp only [ofWeierstrass, hu3_zero, hu, ↓reduceDIte]
    have hvsq : v ^ 2 = (montgomeryA : Fp25519) + 2 := by rw [heq, hu_one]; ring
    ext
    · simp [edAdd, hu_one, order2Point]
    · simp only [edAdd, hu_one, order2Point, sub_self, zero_div, mul_zero, sub_zero,
        zero_add, div_one]
      field_simp [hv]
      linear_combination -birationalC_sq - hvsq
  · have hu3_ne : u3 ≠ 0 := by
      rw [hu3_eq]
      have hsq : u ^ 2 - 1 ≠ 0 := by
        intro h
        have hfac : (u - 1) * (u + 1) = 0 := by linear_combination h
        rcases mul_eq_zero.mp hfac with h1 | h1
        · exact hu_one (by linear_combination h1)
        · exact hu1 h1
      exact div_ne_zero (pow_ne_zero 2 hsq) (mul_ne_zero (by
        rw [show (4 : Fp25519) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2) (pow_ne_zero 2 hv))
    have hu3_p1 : u3 + 1 ≠ 0 := fun h =>
      weierstrass_u_ne_neg_one hns3.1 (eq_neg_of_add_eq_zero_left h)
    have hv3_ne : v3 ≠ 0 := weierstrass_v_ne_zero_of_u_ne_zero hns3.1 hu3_ne
    have h4 : (4 : Fp25519) ≠ 0 := by
      rw [show (4 : Fp25519) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    have h8 : (8 : Fp25519) ≠ 0 := by
      rw [show (8 : Fp25519) = 2 * 4 by norm_num]; exact mul_ne_zero h2 h4
    have hv3_eq : v3 = -((3 * u ^ 2 + 2 * (montgomeryA : Fp25519) * u + 1) *
        ((u ^ 2 - 1) ^ 2 - 4 * u * v ^ 2) + 8 * v ^ 4) / (8 * v ^ 3) := by
      dsimp only [v3]
      rw [weierstrass_addY]
      change -(curve25519.toWeierstrass.toAffine.slope u u v v * (u3 - u) + v) = _
      rw [hslope, hu3_eq]
      field_simp [h2, h4, h8, hv]; ring
    simp only [ofWeierstrass, hu3_ne, hu, ↓reduceDIte]
    set P := ofWeierstrass (Affine.Point.some u v hns)
    have hden1 := (denom_ne_zero P P).1
    have hden2 := (denom_ne_zero P P).2
    simp only [P, ofWeierstrass, hu, ↓reduceDIte] at hden1 hden2
    have hA_d : d25519 = (2 - (montgomeryA : Fp25519)) / ((montgomeryA : Fp25519) + 2) :=
      eq_div_of_mul_eq hA2 d25519_mul_add_two
    have hCsq : (birationalC * u / v) * (birationalC * u / v) =
        -((montgomeryA : Fp25519) + 2) * u ^ 2 / v ^ 2 := by
      trans birationalC ^ 2 * u ^ 2 / v ^ 2
      · ring
      · rw [birationalC_sq]
    have hC2 : d25519 * (birationalC * u / v) * (birationalC * u / v) =
        -((2 - (montgomeryA : Fp25519)) * u ^ 2) / v ^ 2 := by
      rw [mul_assoc, hCsq, hA_d]; field_simp [hv, hA2]
    ext
    · simp only [edAdd]
      rw [div_eq_div_iff hv3_ne hden1, hu3_eq, hv3_eq, hC2]
      field_simp [h4, h8, hv, hu1]
      rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, heq]; ring
    · simp only [edAdd]
      rw [div_eq_div_iff hu3_p1 hden2, hu3_eq, hC2, hCsq]
      field_simp [h4, hv, hu1]
      rw [heq]; ring

private lemma ofWeierstrass_add_ne {u₁ v₁ u₂ v₂ : Fp25519}
    (h₁ : curve25519.toWeierstrass.toAffine.Nonsingular u₁ v₁)
    (h₂ : curve25519.toWeierstrass.toAffine.Nonsingular u₂ v₂)
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hne : u₁ ≠ u₂) :
    ofWeierstrass (Affine.Point.some u₁ v₁ h₁ + Affine.Point.some u₂ v₂ h₂) =
      edAdd (ofWeierstrass (Affine.Point.some u₁ v₁ h₁))
        (ofWeierstrass (Affine.Point.some u₂ v₂ h₂)) := by
  have hv₁ : v₁ ≠ 0 := weierstrass_v_ne_zero_of_u_ne_zero h₁.1 hu₁
  have hv₂ : v₂ ≠ 0 := weierstrass_v_ne_zero_of_u_ne_zero h₂.1 hu₂
  have heq₁ : v₁ ^ 2 = u₁ ^ 3 + (montgomeryA : Fp25519) * u₁ ^ 2 + u₁ :=
    (weierstrass_eq_iff u₁ v₁).mp h₁.1
  have heq₂ : v₂ ^ 2 = u₂ ^ 3 + (montgomeryA : Fp25519) * u₂ ^ 2 + u₂ :=
    (weierstrass_eq_iff u₂ v₂).mp h₂.1
  have hu₁p : u₁ + 1 ≠ 0 := fun h =>
    weierstrass_u_ne_neg_one h₁.1 (eq_neg_of_add_eq_zero_left h)
  have hu₂p : u₂ + 1 ≠ 0 := fun h =>
    weierstrass_u_ne_neg_one h₂.1 (eq_neg_of_add_eq_zero_left h)
  have hA2 : (montgomeryA : Fp25519) + 2 ≠ 0 := fun h =>
    birationalC_ne_zero (sq_eq_zero_iff.mp (by rw [birationalC_sq, h, neg_zero]))
  have hA_d : d25519 = (2 - (montgomeryA : Fp25519)) / ((montgomeryA : Fp25519) + 2) :=
    eq_div_of_mul_eq hA2 d25519_mul_add_two
  have hdiff : u₂ - u₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [Affine.Point.add_some (fun ⟨h, _⟩ => hne h)]
  set lam := curve25519.toWeierstrass.toAffine.slope u₁ u₂ v₁ v₂
  set u3 := curve25519.toWeierstrass.toAffine.addX u₁ u₂ lam
  set v3 := curve25519.toWeierstrass.toAffine.addY u₁ u₂ v₁ lam
  have hns3 : curve25519.toWeierstrass.toAffine.Nonsingular u3 v3 :=
    Affine.nonsingular_add (h₁ := h₁) (h₂ := h₂) (fun ⟨h, _⟩ => hne h)
  change ofWeierstrass (Affine.Point.some u3 v3 hns3) = _
  have hlam : lam = (v₂ - v₁) / (u₂ - u₁) := by
    dsimp only [lam]
    rw [Affine.slope_of_X_ne hne]
    field_simp [hdiff, sub_ne_zero.mpr hne]; ring
  set S : Fp25519 := (u₁ + u₂) * (u₁ * u₂ + 1) + 2 * (montgomeryA : Fp25519) * u₁ * u₂
  have hu3_mul : u3 * (u₂ - u₁) ^ 2 = S - 2 * v₁ * v₂ := by
    dsimp only [u3, S]
    rw [weierstrass_addX, hlam]
    field_simp [hdiff]
    linear_combination heq₁ + heq₂
  by_cases hu3 : u3 = 0
  · have hW : Affine.Point.some u₁ v₁ h₁ + Affine.Point.some u₂ v₂ h₂ = weierstrassOrder2 := by
      rw [Affine.Point.add_some (fun ⟨h, _⟩ => hne h)]
      have hv3 : v3 = 0 := (weierstrass_u_eq_zero_iff_v_eq_zero hns3.1).mp hu3
      simp only [weierstrassOrder2, Affine.Point.some.injEq]
      exact ⟨hu3, hv3⟩
    have hW2 : Affine.Point.some u₂ v₂ h₂ =
        weierstrassOrder2 + (-(Affine.Point.some u₁ v₁ h₁)) := by
      calc Affine.Point.some u₂ v₂ h₂
          = (Affine.Point.some u₁ v₁ h₁ + Affine.Point.some u₂ v₂ h₂) +
              (-(Affine.Point.some u₁ v₁ h₁)) := by abel
        _ = weierstrassOrder2 + (-(Affine.Point.some u₁ v₁ h₁)) := by rw [hW]
    rw [hW2, ofWeierstrass_add_order2, ofWeierstrass_neg]
    set P := ofWeierstrass (Affine.Point.some u₁ v₁ h₁)
    change (if hu : u3 = 0 then order2Point else _) = edAdd P (edAdd order2Point (edNeg P))
    simp only [hu3, ↓reduceDIte]
    rw [edAdd_order2Point]
    have hden := (denom_ne_zero P ⟨-(-P.x), -P.y, by simpa [Equation] using P.eq⟩).2
    simp only [neg_neg] at hden
    have heqP : -P.x ^ 2 + P.y ^ 2 = 1 + d25519 * P.x ^ 2 * P.y ^ 2 := P.eq
    ext
    · simp only [edAdd, edNeg, order2Point, neg_neg]; ring
    · simp only [edAdd, edNeg, order2Point, neg_neg]
      rw [eq_div_iff hden]
      linear_combination heqP
  · have hv3 : v3 ≠ 0 := weierstrass_v_ne_zero_of_u_ne_zero hns3.1 hu3
    have hu3p : u3 + 1 ≠ 0 := fun h =>
      weierstrass_u_ne_neg_one hns3.1 (eq_neg_of_add_eq_zero_left h)
    have hv3_mul : v3 * (u₂ - u₁) ^ 3 =
        ((S - u₁ * (u₂ - u₁) ^ 2) + 2 * (u₂ ^ 3 + (montgomeryA : Fp25519) * u₂ ^ 2 + u₂) -
          (u₂ - u₁) ^ 3) * v₁ +
        (-(S - u₁ * (u₂ - u₁) ^ 2) -
          2 * (u₁ ^ 3 + (montgomeryA : Fp25519) * u₁ ^ 2 + u₁)) * v₂ := by
      have hv3_raw : v3 * (u₂ - u₁) ^ 3 =
          -((v₂ - v₁) * (u3 * (u₂ - u₁) ^ 2 - u₁ * (u₂ - u₁) ^ 2) + v₁ * (u₂ - u₁) ^ 3) := by
        dsimp only [v3]
        rw [weierstrass_addY]
        change -(lam * (u3 - u₁) + v₁) * (u₂ - u₁) ^ 3 = _
        rw [hlam]
        field_simp [hdiff]
      rw [hv3_raw, hu3_mul]
      linear_combination 2 * v₁ * heq₂ - 2 * v₂ * heq₁
    simp only [ofWeierstrass, hu3, hu₁, hu₂, ↓reduceDIte]
    set P₁ := ofWeierstrass (Affine.Point.some u₁ v₁ h₁)
    set P₂ := ofWeierstrass (Affine.Point.some u₂ v₂ h₂)
    have hden1 := (denom_ne_zero P₁ P₂).1
    have hden2 := (denom_ne_zero P₁ P₂).2
    simp only [P₁, P₂, ofWeierstrass, hu₁, hu₂, ↓reduceDIte] at hden1 hden2
    have hCsq : (birationalC * u₁ / v₁) * (birationalC * u₂ / v₂) =
        -((montgomeryA : Fp25519) + 2) * u₁ * u₂ / (v₁ * v₂) := by
      trans birationalC ^ 2 * u₁ * u₂ / (v₁ * v₂)
      · ring
      · rw [birationalC_sq]
    have hC2 : d25519 * (birationalC * u₁ / v₁) * (birationalC * u₂ / v₂) =
        -((2 - (montgomeryA : Fp25519)) * u₁ * u₂) / (v₁ * v₂) := by
      rw [mul_assoc, hCsq, hA_d]; field_simp [hv₁, hv₂, hA2]
    ext
    · simp only [edAdd]
      rw [div_eq_div_iff hv3 hden1, hC2]
      apply mul_right_cancel₀ (pow_ne_zero 3 hdiff)
      have hLHS : birationalC * u3 * (1 + -((2 - (montgomeryA : Fp25519)) * u₁ * u₂) / (v₁ * v₂) *
          ((u₁ - 1) / (u₁ + 1)) * ((u₂ - 1) / (u₂ + 1))) * (u₂ - u₁) ^ 3 =
          birationalC * ((u₂ - u₁) * (u3 * (u₂ - u₁) ^ 2)) *
          ((v₁ * v₂ * (u₁ + 1) * (u₂ + 1) -
            (2 - (montgomeryA : Fp25519)) * u₁ * u₂ * (u₁ - 1) * (u₂ - 1)) /
            (v₁ * v₂ * (u₁ + 1) * (u₂ + 1))) := by
        field_simp [hv₁, hv₂, hu₁p, hu₂p]; ring
      have hRHS : (birationalC * u₁ / v₁ * ((u₂ - 1) / (u₂ + 1)) +
          birationalC * u₂ / v₂ * ((u₁ - 1) / (u₁ + 1))) * v3 * (u₂ - u₁) ^ 3 =
          birationalC * (u₁ * (u₂ - 1) * (u₁ + 1) * v₂ + u₂ * (u₁ - 1) * (u₂ + 1) * v₁) *
          (v3 * (u₂ - u₁) ^ 3) / (v₁ * v₂ * (u₁ + 1) * (u₂ + 1)) := by
        field_simp [hv₁, hv₂, hu₁p, hu₂p]
      rw [hLHS, hRHS, hu3_mul, hv3_mul]
      field_simp [hv₁, hv₂, hu₁p, hu₂p]
      set f₁ := u₁ ^ 3 + (montgomeryA : Fp25519) * u₁ ^ 2 + u₁
      set f₂ := u₂ ^ 3 + (montgomeryA : Fp25519) * u₂ ^ 2 + u₂
      have hv12 : (v₁ * v₂) ^ 2 = f₁ * f₂ := by rw [mul_pow, heq₁, heq₂]
      have hid : (u₂ - u₁) * (S - 2 * v₁ * v₂) *
            (v₁ * v₂ * (u₁ + 1) * (u₂ + 1) -
              (2 - (montgomeryA : Fp25519)) * u₁ * u₂ * (u₁ - 1) * (u₂ - 1)) =
          (u₁ * (u₂ - 1) * (u₁ + 1) * v₂ + u₂ * (u₁ - 1) * (u₂ + 1) * v₁) *
            (((S - u₁ * (u₂ - u₁) ^ 2) + 2 * f₂ - (u₂ - u₁) ^ 3) * v₁ +
              (-(S - u₁ * (u₂ - u₁) ^ 2) - 2 * f₁) * v₂) := by
        have hdiff_eq :
            (u₂ - u₁) * (S - 2 * v₁ * v₂) *
              (v₁ * v₂ * (u₁ + 1) * (u₂ + 1) -
                (2 - (montgomeryA : Fp25519)) * u₁ * u₂ * (u₁ - 1) * (u₂ - 1)) -
            (u₁ * (u₂ - 1) * (u₁ + 1) * v₂ + u₂ * (u₁ - 1) * (u₂ + 1) * v₁) *
              (((S - u₁ * (u₂ - u₁) ^ 2) + 2 * f₂ - (u₂ - u₁) ^ 3) * v₁ +
                (-(S - u₁ * (u₂ - u₁) ^ 2) - 2 * f₁) * v₂) =
            -(u₂ * (u₁ - 1) * (u₂ + 1) * ((S - u₁ * (u₂ - u₁) ^ 2) + 2 * f₂ - (u₂ - u₁) ^ 3) *
                (v₁ ^ 2 - f₁) +
              u₁ * (u₂ - 1) * (u₁ + 1) * (-(S - u₁ * (u₂ - u₁) ^ 2) - 2 * f₁) * (v₂ ^ 2 - f₂) +
              2 * (u₂ - u₁) * (u₁ + 1) * (u₂ + 1) * ((v₁ * v₂) ^ 2 - f₁ * f₂)) := by
          dsimp [S, f₁, f₂]; ring
        rw [heq₁, heq₂, hv12] at hdiff_eq
        linear_combination hdiff_eq
      linear_combination birationalC * hid
    · simp only [edAdd]
      rw [div_eq_div_iff hu3p hden2, hC2, hCsq]
      apply mul_right_cancel₀ (pow_ne_zero 2 hdiff)
      set N : Fp25519 :=
        2 * ((u3 * (u₂ - u₁) ^ 2) *
          (v₁ * v₂ * (u₁ + u₂) + u₁ * u₂ * (2 * (u₁ * u₂ + 1) +
            (montgomeryA : Fp25519) * (u₁ + u₂))) -
          (v₁ * v₂ * (u₁ * u₂ + 1) - u₁ * u₂ * ((montgomeryA : Fp25519) * (u₁ * u₂ + 1) +
            2 * (u₁ + u₂))) * (u₂ - u₁) ^ 2)
      have hsub : ((u3 - 1) * (1 - -((2 - (montgomeryA : Fp25519)) * u₁ * u₂) / (v₁ * v₂) *
            ((u₁ - 1) / (u₁ + 1)) * ((u₂ - 1) / (u₂ + 1))) -
          ((u₁ - 1) / (u₁ + 1) * ((u₂ - 1) / (u₂ + 1)) +
            -((montgomeryA : Fp25519) + 2) * u₁ * u₂ / (v₁ * v₂)) * (u3 + 1)) * (u₂ - u₁) ^ 2 =
          N / (v₁ * v₂ * (u₁ + 1) * (u₂ + 1)) := by
        dsimp only [N]; field_simp [hv₁, hv₂, hu₁p, hu₂p]; ring
      have hN0 : N = 0 := by
        dsimp only [N]
        rw [hu3_mul]
        set f₁ := u₁ ^ 3 + (montgomeryA : Fp25519) * u₁ ^ 2 + u₁
        set f₂ := u₂ ^ 3 + (montgomeryA : Fp25519) * u₂ ^ 2 + u₂
        have hv12 : (v₁ * v₂) ^ 2 = f₁ * f₂ := by rw [mul_pow, heq₁, heq₂]
        have hpoly : (S - 2 * v₁ * v₂) *
              (v₁ * v₂ * (u₁ + u₂) + u₁ * u₂ * (2 * (u₁ * u₂ + 1) +
                (montgomeryA : Fp25519) * (u₁ + u₂))) -
            (v₁ * v₂ * (u₁ * u₂ + 1) - u₁ * u₂ * ((montgomeryA : Fp25519) * (u₁ * u₂ + 1) +
              2 * (u₁ + u₂))) * (u₂ - u₁) ^ 2 =
            -2 * (u₁ + u₂) * ((v₁ * v₂) ^ 2 - f₁ * f₂) := by dsimp [S, f₁, f₂]; ring
        rw [hpoly, hv12, sub_self, mul_zero, mul_zero]
      rw [hN0, zero_div] at hsub
      linear_combination hsub

/-- `ofWeierstrass` preserves addition across all pairs of points. -/
theorem ofWeierstrass_add (W₁ W₂ : curve25519.toWeierstrass.toAffine.Point) :
    ofWeierstrass (W₁ + W₂) = edAdd (ofWeierstrass W₁) (ofWeierstrass W₂) := by
  cases W₁ with
  | zero =>
    change ofWeierstrass (0 + W₂) = edAdd edZero (ofWeierstrass W₂)
    rw [zero_add, edAdd_zero_left]
  | some u₁ v₁ h₁ =>
    cases W₂ with
    | zero =>
      change ofWeierstrass (Affine.Point.some u₁ v₁ h₁ + 0) =
        edAdd (ofWeierstrass (Affine.Point.some u₁ v₁ h₁)) edZero
      rw [add_zero, edAdd_zero_right]
    | some u₂ v₂ h₂ =>
      by_cases hu₁ : u₁ = 0
      · have hv₁ : v₁ = 0 := (weierstrass_u_eq_zero_iff_v_eq_zero h₁.1).mp hu₁
        subst hu₁ hv₁
        exact ofWeierstrass_add_order2 (.some u₂ v₂ h₂)
      · by_cases hu₂ : u₂ = 0
        · have hv₂ : v₂ = 0 := (weierstrass_u_eq_zero_iff_v_eq_zero h₂.1).mp hu₂
          subst hu₂ hv₂
          rw [add_comm, edAdd_comm]
          exact ofWeierstrass_add_order2 (.some u₁ v₁ h₁)
        · by_cases hu12 : u₁ = u₂
          · subst hu12
            have heq₁ := (weierstrass_eq_iff u₁ v₁).mp h₁.1
            have heq₂ := (weierstrass_eq_iff u₁ v₂).mp h₂.1
            have hfac : (v₂ - v₁) * (v₂ + v₁) = 0 := by linear_combination heq₂ - heq₁
            rcases mul_eq_zero.mp hfac with hv | hv
            · have hv' : v₂ = v₁ := by linear_combination hv
              subst hv'
              exact ofWeierstrass_double h₁ hu₁
            · have hv' : v₂ = -v₁ := by linear_combination hv
              subst hv'
              have hneg : Affine.Point.some u₁ (-v₁) h₂ = -(Affine.Point.some u₁ v₁ h₁) := by
                rw [Affine.Point.neg_some]
                simp only [weierstrass_negY]
              rw [hneg, add_neg_cancel, ofWeierstrass_neg, edAdd_comm, edAdd_neg_left]; rfl
          · exact ofWeierstrass_add_ne h₁ h₂ hu₁ hu₂ hu12

/-- `toWeierstrass` preserves addition across all pairs of points. -/
theorem toWeierstrass_add (P Q : Ed25519Point) :
    toWeierstrass (edAdd P Q) = toWeierstrass P + toWeierstrass Q := by
  have h := ofWeierstrass_add (toWeierstrass P) (toWeierstrass Q)
  rw [ofWeierstrass_toWeierstrass, ofWeierstrass_toWeierstrass] at h
  rw [← h, toWeierstrass_ofWeierstrass]

/-- Associativity of `edAdd`. -/
theorem edAdd_assoc (P Q R : Ed25519Point) :
    edAdd (edAdd P Q) R = edAdd P (edAdd Q R) :=
  toWeierstrassEquiv.injective (by
    change toWeierstrass (edAdd (edAdd P Q) R) = toWeierstrass (edAdd P (edAdd Q R))
    simp only [toWeierstrass_add, add_assoc])

/-- Complete `AddCommGroup` structure on `Ed25519Point` using the unified twisted Edwards
addition law (`0 = (0, 1)`, `-P = (-P.x, P.y)`, `P + Q = edAdd P Q`). -/
instance instAddCommGroupEd25519Point : AddCommGroup Ed25519Point where
  zero := edZero
  neg := edNeg
  add := edAdd
  add_assoc := edAdd_assoc
  zero_add := edAdd_zero_left
  add_zero := edAdd_zero_right
  neg_add_cancel := edAdd_neg_left
  add_comm := edAdd_comm
  nsmul := @nsmulRec _ ⟨edZero⟩ ⟨edAdd⟩
  zsmul := @zsmulRec _ ⟨edZero⟩ ⟨edAdd⟩ ⟨edNeg⟩ (@nsmulRec _ ⟨edZero⟩ ⟨edAdd⟩)

/-- The `x`-coordinate of `0 : Ed25519Point` is `0`. -/
@[simp, scoped grind =] theorem zero_x : (0 : Ed25519Point).x = 0 := rfl

/-- The `y`-coordinate of `0 : Ed25519Point` is `1`. -/
@[simp, scoped grind =] theorem zero_y : (0 : Ed25519Point).y = 1 := rfl

/-- The `x`-coordinate of `-P` is `-P.x`. -/
@[simp, scoped grind =] theorem neg_x (P : Ed25519Point) : (-P).x = -P.x := rfl

/-- The `y`-coordinate of `-P` is `P.y`. -/
@[simp, scoped grind =] theorem neg_y (P : Ed25519Point) : (-P).y = P.y := rfl

/-- The `x`-coordinate of `P + Q`. -/
@[simp, scoped grind =] theorem add_x (P Q : Ed25519Point) :
    (P + Q).x = (P.x * Q.y + Q.x * P.y) / (1 + d25519 * P.x * Q.x * P.y * Q.y) := rfl

/-- The `y`-coordinate of `P + Q`. -/
@[simp, scoped grind =] theorem add_y (P Q : Ed25519Point) :
    (P + Q).y = (P.y * Q.y + P.x * Q.x) / (1 - d25519 * P.x * Q.x * P.y * Q.y) := rfl

/-- The RFC 7748 Section 4.1 birational group isomorphism
`Ed25519Point ≃+ curve25519.toWeierstrass.toAffine.Point`. -/
@[expose] def toWeierstrassAddEquiv :
    Ed25519Point ≃+ curve25519.toWeierstrass.toAffine.Point where
  toEquiv := toWeierstrassEquiv
  map_add' := toWeierstrass_add

/-! ### RFC 8032 Section 5.1.4 extended homogeneous coordinates -/

/-- Extended homogeneous coordinates `(X, Y, Z, T)` modulo `p25519` representing `(X/Z, Y/Z)` with
`T/Z = (X/Z)*(Y/Z)` ([JosefssonLiusvaara2017], Section 5.1.4). -/
structure ExtPoint where
  /-- Projective `X` coordinate modulo `p25519`. -/
  X : ℕ
  /-- Projective `Y` coordinate modulo `p25519`. -/
  Y : ℕ
  /-- Projective `Z` coordinate modulo `p25519`. -/
  Z : ℕ
  /-- Auxiliary product coordinate `T` modulo `p25519`. -/
  T : ℕ
  deriving DecidableEq, Repr

/-- Neutral element `(0, 1, 1, 0)` in extended homogeneous coordinates. -/
@[expose] def extZero : ExtPoint := ⟨0, 1, 1, 0⟩

/-- Lift an affine `Ed25519Point` into extended coordinates `(x, y, 1, x * y)`. -/
@[expose] def extOfAffine (P : Ed25519Point) : ExtPoint :=
  ⟨P.x.val, P.y.val, 1, fpMul P.x.val P.y.val⟩

/-- Complete extended-coordinate point addition ([JosefssonLiusvaara2017], Section 5.1.4). -/
@[expose] def extAdd (P Q : ExtPoint) : ExtPoint :=
  let A := fpMul (fpSub P.Y P.X) (fpSub Q.Y Q.X)
  let B := fpMul (fpAdd P.Y P.X) (fpAdd Q.Y Q.X)
  let C := fpMul (fpMul (fpMul P.T 2) d25519Nat) Q.T
  let D := fpMul (fpMul P.Z 2) Q.Z
  let E := fpSub B A
  let F := fpSub D C
  let G := fpAdd D C
  let H := fpAdd B A
  ⟨fpMul E F, fpMul G H, fpMul F G, fpMul E H⟩

/-- Multiply an extended point by the cofactor `8` via three doublings. -/
@[expose] def extMul8 (P : ExtPoint) : ExtPoint :=
  let P2 := extAdd P P
  let P4 := extAdd P2 P2
  extAdd P4 P4

/-- Binary double-and-add loop in extended coordinates with explicit step bound `fuel`. -/
@[expose] def extScalarMulLoop : ℕ → ℕ → ExtPoint → ExtPoint → ExtPoint
  | 0, _, acc, _ => acc
  | fuel + 1, k, acc, cur =>
    if k = 0 then acc
    else
      let acc' := if k % 2 = 1 then extAdd acc cur else acc
      extScalarMulLoop fuel (k / 2) acc' (extAdd cur cur)

/-- Executable scalar multiplication `[k] P` in extended coordinates for `k < 2 ^ bits`. -/
@[expose] def extScalarMulBits (bits k : ℕ) (P : ExtPoint) : ExtPoint :=
  extScalarMulLoop bits k extZero P

/-- Projective equality check on extended coordinates ([JosefssonLiusvaara2017], Section 6). -/
@[expose] def extEq (P Q : ExtPoint) : Bool :=
  fpMul P.X Q.Z == fpMul Q.X P.Z && fpMul P.Y Q.Z == fpMul Q.Y P.Z

/-- Soundness predicate: extended point `E` represents affine point `P : Ed25519Point`. -/
@[expose] def ExtPoint.Represents (E : ExtPoint) (P : Ed25519Point) : Prop :=
  (E.Z : Fp25519) ≠ 0 ∧
    (E.X : Fp25519) = P.x * (E.Z : Fp25519) ∧
    (E.Y : Fp25519) = P.y * (E.Z : Fp25519) ∧
    (E.T : Fp25519) = P.x * P.y * (E.Z : Fp25519)

/-- `extZero` represents `0 : Ed25519Point`. -/
theorem extZero_represents : extZero.Represents 0 := by
  simp [ExtPoint.Represents, extZero]

/-- `extOfAffine P` represents `P`. -/
theorem extOfAffine_represents (P : Ed25519Point) : (extOfAffine P).Represents P := by
  simp [ExtPoint.Represents, extOfAffine]

/-- `extAdd` preserves `ExtPoint.Represents` for all points on `edwards25519`. -/
theorem extAdd_represents {E₁ E₂ : ExtPoint} {P Q : Ed25519Point}
    (h₁ : E₁.Represents P) (h₂ : E₂.Represents Q) :
    (extAdd E₁ E₂).Represents (P + Q) := by
  rcases h₁ with ⟨hZ₁, hX₁, hY₁, hT₁⟩
  rcases h₂ with ⟨hZ₂, hX₂, hY₂, hT₂⟩
  have h2 : (2 : Fp25519) ≠ 0 := two_ne_zero_fp25519
  have hden := denom_ne_zero P Q
  set a : Fp25519 := P.x * Q.y + Q.x * P.y
  set b : Fp25519 := P.y * Q.y + P.x * Q.x
  set c : Fp25519 := d25519 * P.x * Q.x * P.y * Q.y
  set z : Fp25519 := (E₁.Z : Fp25519) * (E₂.Z : Fp25519)
  have hE : (((fpSub (fpMul (fpAdd E₁.Y E₁.X) (fpAdd E₂.Y E₂.X))
      (fpMul (fpSub E₁.Y E₁.X) (fpSub E₂.Y E₂.X)) : ℕ) : Fp25519)) = 2 * a * z := by
    simp only [natCast_fpSub, natCast_fpMul, natCast_fpAdd, hX₁, hY₁, hX₂, hY₂, a, z]; ring
  have hH : (((fpAdd (fpMul (fpAdd E₁.Y E₁.X) (fpAdd E₂.Y E₂.X))
      (fpMul (fpSub E₁.Y E₁.X) (fpSub E₂.Y E₂.X)) : ℕ) : Fp25519)) = 2 * b * z := by
    simp only [natCast_fpSub, natCast_fpMul, natCast_fpAdd, hX₁, hY₁, hX₂, hY₂, b, z]; ring
  have hF : (((fpSub (fpMul (fpMul E₁.Z 2) E₂.Z)
      (fpMul (fpMul (fpMul E₁.T 2) d25519Nat) E₂.T) : ℕ) : Fp25519)) = 2 * (1 - c) * z := by
    simp only [natCast_fpSub, natCast_fpMul, Nat.cast_ofNat, hT₁, hT₂, d25519, c, z]; ring
  have hG : (((fpAdd (fpMul (fpMul E₁.Z 2) E₂.Z)
      (fpMul (fpMul (fpMul E₁.T 2) d25519Nat) E₂.T) : ℕ) : Fp25519)) = 2 * (1 + c) * z := by
    simp only [natCast_fpAdd, natCast_fpMul, Nat.cast_ofNat, hT₁, hT₂, d25519, c, z]; ring
  have hz_ne : z ≠ 0 := mul_ne_zero hZ₁ hZ₂
  have hF_ne : 2 * (1 - c) * z ≠ 0 := mul_ne_zero (mul_ne_zero h2 hden.2) hz_ne
  have hG_ne : 2 * (1 + c) * z ≠ 0 := mul_ne_zero (mul_ne_zero h2 hden.1) hz_ne
  simp only [ExtPoint.Represents, extAdd, natCast_fpMul, hE, hF, hG, hH, add_x, add_y]
  change (2 * (1 - c) * z) * (2 * (1 + c) * z) ≠ 0 ∧
    (2 * a * z) * (2 * (1 - c) * z) = a / (1 + c) * ((2 * (1 - c) * z) * (2 * (1 + c) * z)) ∧
    (2 * (1 + c) * z) * (2 * b * z) = b / (1 - c) * ((2 * (1 - c) * z) * (2 * (1 + c) * z)) ∧
    (2 * a * z) * (2 * b * z) =
      (a / (1 + c)) * (b / (1 - c)) * ((2 * (1 - c) * z) * (2 * (1 + c) * z))
  refine ⟨mul_ne_zero hF_ne hG_ne, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hden.1]; ring
  · rw [div_mul_eq_mul_div, eq_div_iff hden.2]; ring
  · rw [div_mul_div_comm, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hden.1 hden.2)]; ring

/-- `extMul8` represents `8 • P`. -/
theorem extMul8_represents {E : ExtPoint} {P : Ed25519Point} (h : E.Represents P) :
    (extMul8 E).Represents (8 • P) := by
  have h2 := extAdd_represents h h
  have h4 := extAdd_represents h2 h2
  have h8 := extAdd_represents h4 h4
  have heq : ((P + P) + (P + P)) + ((P + P) + (P + P)) = 8 • P := by
    rw [show (8 : ℕ) = 2 * 2 * 2 by rfl]
    simp only [mul_nsmul, two_nsmul]
  rwa [heq] at h8

private lemma extScalarMulLoop_represents : ∀ (fuel k : ℕ) (acc cur : ExtPoint)
    (A Q : Ed25519Point), k < 2 ^ fuel → acc.Represents A → cur.Represents Q →
    (extScalarMulLoop fuel k acc cur).Represents (A + k • Q) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc cur A Q hk hacc _
    have hk0 : k = 0 := by omega
    subst hk0
    simpa [extScalarMulLoop] using hacc
  | succ f ih =>
    intro k acc cur A Q hk hacc hcur
    rw [extScalarMulLoop]
    split_ifs with hk0 hodd
    · subst hk0; simpa using hacc
    · have hkdiv : k / 2 < 2 ^ f := by
        rw [Nat.pow_succ] at hk; omega
      have hres := ih (k / 2) (extAdd acc cur) (extAdd cur cur) (A + Q) (Q + Q) hkdiv
        (extAdd_represents hacc hcur) (extAdd_represents hcur hcur)
      have hsmul : A + Q + (k / 2) • (Q + Q) = A + k • Q := by
        rw [← two_nsmul, ← mul_nsmul', add_assoc]
        conv_lhs => arg 2; arg 1; rw [← one_nsmul Q]
        rw [← add_nsmul, show 1 + k / 2 * 2 = k by omega]
      rwa [hsmul] at hres
    · have hkdiv : k / 2 < 2 ^ f := by
        rw [Nat.pow_succ] at hk; omega
      have hres := ih (k / 2) acc (extAdd cur cur) A (Q + Q) hkdiv hacc
        (extAdd_represents hcur hcur)
      have hsmul : A + (k / 2) • (Q + Q) = A + k • Q := by
        rw [← two_nsmul, ← mul_nsmul', show k / 2 * 2 = k by omega]
      rwa [hsmul] at hres

/-- Soundness of `extScalarMulBits`: whenever `k < 2 ^ bits`, `extScalarMulBits bits k E`
represents `k • P`. -/
theorem extScalarMulBits_represents {bits k : ℕ} {E : ExtPoint} {P : Ed25519Point}
    (hk : k < 2 ^ bits) (hE : E.Represents P) :
    (extScalarMulBits bits k E).Represents (k • P) := by
  simpa [extScalarMulBits] using
    extScalarMulLoop_represents bits k extZero E 0 P hk extZero_represents hE

/-- `extEq` decides equality of the represented `Ed25519Point`s. -/
theorem extEq_iff_eq {E₁ E₂ : ExtPoint} {P Q : Ed25519Point}
    (h₁ : E₁.Represents P) (h₂ : E₂.Represents Q) :
    extEq E₁ E₂ = true ↔ P = Q := by
  rcases h₁ with ⟨hZ₁, hX₁, hY₁, _⟩
  rcases h₂ with ⟨hZ₂, hX₂, hY₂, _⟩
  simp only [extEq, Bool.and_eq_true, beq_iff_eq, fpMul, ← natCast_fp25519_eq_iff,
    Nat.cast_mul, hX₁, hY₁, hX₂, hY₂]
  constructor
  · rintro ⟨hx, hy⟩
    ext
    · exact mul_right_cancel₀ (mul_ne_zero hZ₁ hZ₂) (by linear_combination hx)
    · exact mul_right_cancel₀ (mul_ne_zero hZ₁ hZ₂) (by linear_combination hy)
  · rintro rfl
    exact ⟨by ring, by ring⟩

/-- Recover the affine `Ed25519Point` from an extended representative. -/
@[expose] def extToAffine (E : ExtPoint) (P : Ed25519Point) (h : E.Represents P) : Ed25519Point :=
  ⟨(fpMul E.X (fpInv E.Z) : Fp25519), (fpMul E.Y (fpInv E.Z) : Fp25519), by
    rcases h with ⟨hZ, hX, hY, _⟩
    simp only [natCast_fpMul, natCast_fpInv, hX, hY, mul_inv_cancel_right₀ hZ]
    exact P.eq⟩

/-- `extToAffine` recovers the represented `Ed25519Point` exactly. -/
theorem extToAffine_eq {E : ExtPoint} {P : Ed25519Point} (h : E.Represents P) :
    extToAffine E P h = P := by
  rcases h with ⟨hZ, hX, hY, _⟩
  ext <;> simp [extToAffine, hX, hY, mul_inv_cancel_right₀ hZ]

/-! ### Prime order `ell25519`, base point `B`, and exact curve cardinality -/

/-- The Ed25519 prime subgroup order `L = 2 ^ 252 + 27742317777372353535851937790883648493`
([JosefssonLiusvaara2017], Section 5.1). -/
@[expose] def ell25519 : ℕ := 2 ^ 252 + 27742317777372353535851937790883648493

/-- 48-step Pratt primality certificate for `ell25519`. -/
private def ell25519PrattCert : List Cslib.Pratt.Step :=
  [ ⟨2, 1, []⟩, ⟨3, 2, [2]⟩, ⟨5, 2, [2, 2]⟩, ⟨11, 2, [2, 5]⟩, ⟨23, 5, [2, 11]⟩,
    ⟨47, 5, [2, 23]⟩, ⟨34123, 2, [2, 3, 11, 11, 47]⟩, ⟨409477, 2, [2, 2, 3, 34123]⟩,
    ⟨14741173, 2, [2, 2, 3, 3, 409477]⟩, ⟨58964693, 2, [2, 2, 14741173]⟩,
    ⟨7, 3, [2, 3]⟩, ⟨17, 3, [2, 2, 2, 2]⟩, ⟨43, 3, [2, 3, 7]⟩,
    ⟨30703, 3, [2, 3, 7, 17, 43]⟩, ⟨13, 2, [2, 2, 3]⟩, ⟨79, 3, [2, 3, 13]⟩,
    ⟨41081, 3, [2, 2, 2, 5, 13, 79]⟩, ⟨82163, 2, [2, 41081]⟩, ⟨67, 2, [2, 3, 11]⟩,
    ⟨22111, 6, [2, 3, 5, 11, 67]⟩, ⟨132667, 5, [2, 3, 22111]⟩, ⟨41, 6, [2, 2, 2, 5]⟩,
    ⟨1723, 3, [2, 3, 7, 41]⟩, ⟨17231, 13, [2, 5, 1723]⟩, ⟨137849, 3, [2, 2, 2, 17231]⟩,
    ⟨3044861653679985063343, 5, [2, 3, 11, 30703, 82163, 132667, 137849]⟩,
    ⟨198211423230930754013084525763697, 5,
      [2, 2, 2, 2, 3, 23, 58964693, 3044861653679985063343]⟩,
    ⟨269, 2, [2, 2, 67]⟩, ⟨73, 5, [2, 2, 2, 3, 3]⟩, ⟨307, 5, [2, 3, 3, 17]⟩,
    ⟨113, 3, [2, 2, 2, 2, 7]⟩, ⟨2939, 2, [2, 13, 113]⟩, ⟨5879, 11, [2, 2939]⟩,
    ⟨292386187, 2, [2, 3, 3, 3, 3, 307, 5879]⟩, ⟨213441916511, 13, [2, 5, 73, 292386187]⟩,
    ⟨1361, 3, [2, 2, 2, 2, 5, 17]⟩, ⟨19, 2, [2, 3, 3]⟩, ⟨2851, 2, [2, 3, 5, 5, 19]⟩,
    ⟨3797, 2, [2, 2, 13, 73]⟩, ⟨531581, 2, [2, 2, 5, 7, 3797]⟩,
    ⟨2551, 6, [2, 3, 5, 5, 17]⟩, ⟨1224481, 13, [2, 2, 2, 2, 2, 3, 5, 2551]⟩,
    ⟨1257559732178653, 2, [2, 2, 3, 7, 23, 531581, 1224481]⟩,
    ⟨4434155615661930479, 17, [2, 41, 43, 1257559732178653]⟩,
    ⟨172054593956031949258510691, 2, [2, 5, 1361, 2851, 4434155615661930479]⟩,
    ⟨19757330305831588566944191468367130476339, 2,
      [2, 269, 213441916511, 172054593956031949258510691]⟩,
    ⟨276602624281642239937218680557139826668747, 2,
      [2, 7, 19757330305831588566944191468367130476339]⟩,
    ⟨7237005577332262213973186563042994240857116359379907606001950938285454250989, 2,
      [2, 2, 3, 11, 198211423230930754013084525763697,
        276602624281642239937218680557139826668747]⟩ ]

/-- Kernel-verified primality of `ell25519` via `Cslib.Pratt`. -/
theorem ell25519_prime : Nat.Prime ell25519 :=
  Cslib.Pratt.prime_of_certifies (cert := ell25519PrattCert) (by decide +kernel)

/-- `Fact` instance for primality of `ell25519`. -/
instance instFactPrimeEll25519 : Fact ell25519.Prime := ⟨ell25519_prime⟩

/-- `NeZero` instance for `ell25519`. -/
instance instNeZeroEll25519 : NeZero ell25519 := ⟨ell25519_prime.ne_zero⟩

/-- `ell25519 < 2 ^ 253`. -/
theorem ell25519_lt_two_pow_253 : ell25519 < 2 ^ 253 := by decide

/-- The canonical Ed25519 base point `x`-coordinate ([JosefssonLiusvaara2017], Section 5.1). -/
@[expose] def basePointXNat : ℕ :=
  15112221349535400772501151409588531511454012693041857206046113283949847762202

/-- The canonical Ed25519 base point `y`-coordinate `4 / 5 mod p25519`
([JosefssonLiusvaara2017], Section 5.1). -/
@[expose] def basePointYNat : ℕ :=
  46316835694926478169428394003475163141307993866256225615783033603165251855960

/-- `basePointY = 4 / 5` in `Fp25519`. -/
theorem basePointY_eq_four_div_five : (basePointYNat : Fp25519) = 4 / 5 := by
  have h5 : (5 : Fp25519) ≠ 0 := by
    intro h
    have hd := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff 5 p25519).mp h)
    exact absurd hd (by decide)
  rw [eq_div_iff h5]
  have hmod : (basePointYNat * 5) % p25519 = 4 % p25519 := by decide +kernel
  exact_mod_cast (natCast_fp25519_eq_iff _ _).mpr hmod

/-- `basePointX` is positive (even). -/
theorem basePointX_even : (basePointXNat : Fp25519).val % 2 = 0 := by decide +kernel

/-- `(basePointXNat, basePointYNat)` lies on `edwards25519`. -/
theorem basePoint_equation : Equation (basePointXNat : Fp25519) (basePointYNat : Fp25519) := by
  simp only [Equation, d25519]
  have hmod : (basePointYNat ^ 2) % p25519 =
      (basePointXNat ^ 2 + 1 + d25519Nat * basePointXNat ^ 2 * basePointYNat ^ 2) % p25519 := by
    decide +kernel
  have hcast : ((basePointYNat ^ 2 : ℕ) : Fp25519) =
      ((basePointXNat ^ 2 + 1 + d25519Nat * basePointXNat ^ 2 * basePointYNat ^ 2 : ℕ) : Fp25519) :=
    (natCast_fp25519_eq_iff _ _).mpr hmod
  push_cast at hcast
  linear_combination hcast

/-- The canonical Ed25519 base point `B` ([JosefssonLiusvaara2017], Section 5.1). -/
@[expose] def basePoint : Ed25519Point :=
  ⟨(basePointXNat : Fp25519), (basePointYNat : Fp25519), basePoint_equation⟩

/-- Extended coordinates of the canonical Ed25519 base point `B`. -/
@[expose] def extBasePoint : ExtPoint :=
  ⟨basePointXNat, basePointYNat, 1, fpMul basePointXNat basePointYNat⟩

/-- `extBasePoint` represents `basePoint`. -/
theorem extBasePoint_represents : extBasePoint.Represents basePoint := by
  have hx : (basePointXNat : Fp25519).val = basePointXNat := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by decide : basePointXNat < p25519)]
  have hy : (basePointYNat : Fp25519).val = basePointYNat := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by decide : basePointYNat < p25519)]
  simpa [extBasePoint, extOfAffine, basePoint, hx, hy] using extOfAffine_represents basePoint

/-- `basePoint ≠ 0`. -/
theorem basePoint_ne_zero : basePoint ≠ 0 := by
  intro h
  have hx := congrArg Ed25519Point.x h
  simp only [basePoint, zero_x] at hx
  have hmod := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff basePointXNat p25519).mp hx)
  exact absurd hmod (by decide)

/-- The birational isomorphism sends `Ed25519.basePoint` to `Curve25519.basePointWeierstrass`. -/
theorem toWeierstrass_basePoint :
    toWeierstrassAddEquiv basePoint = Curve25519.basePointWeierstrass := by
  change toWeierstrass basePoint = Curve25519.basePointWeierstrass
  have hy : (basePointYNat : Fp25519) ≠ 1 := by
    intro h
    have hmod := (natCast_fp25519_eq_iff basePointYNat 1).mp h
    exact absurd hmod (by decide)
  have hx : (basePointXNat : Fp25519) ≠ 0 := by
    intro h
    have hmod := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff basePointXNat p25519).mp h)
    exact absurd hmod (by decide)
  simp only [toWeierstrass, basePoint, hy, hx, ↓reduceDIte, Curve25519.basePointWeierstrass,
    Affine.Point.some.injEq]
  have h1my : 1 - (basePointYNat : Fp25519) ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have hu : (1 + (basePointYNat : Fp25519)) / (1 - (basePointYNat : Fp25519)) =
      (basePointU : Fp25519) := by
    rw [div_eq_iff h1my, basePointY_eq_four_div_five]
    have h5 : (5 : Fp25519) ≠ 0 := by
      intro h
      exact absurd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff 5 p25519).mp h)) (by decide)
    simp only [basePointU, Nat.cast_ofNat]
    field_simp [h5]; ring
  refine ⟨hu, ?_⟩
  rw [hu, div_eq_iff hx]
  have hmod : (birationalCNat * basePointU) % p25519 =
      (basePointV * basePointXNat) % p25519 := by decide +kernel
  have hcast : ((birationalCNat * basePointU : ℕ) : Fp25519) =
      ((basePointV * basePointXNat : ℕ) : Fp25519) :=
    (natCast_fp25519_eq_iff _ _).mpr hmod
  simpa [birationalC] using hcast

/-- Kernel-checked base-point order equation `ell25519 • basePoint = 0`. -/
theorem ell25519_smul_basePoint : ell25519 • basePoint = 0 := by
  have hrep := extScalarMulBits_represents (bits := 253) (k := ell25519)
    ell25519_lt_two_pow_253 extBasePoint_represents
  exact (extEq_iff_eq hrep extZero_represents).mp (by decide +kernel)

/-- The additive order of `basePoint` is `ell25519`. -/
theorem addOrderOf_basePoint : addOrderOf basePoint = ell25519 :=
  addOrderOf_eq_prime ell25519_smul_basePoint basePoint_ne_zero

/-- The prime-order cyclic subgroup `⟨B⟩ ⊆ Ed25519Point`. -/
abbrev Ed25519Subgroup : Type := AddSubgroup.zmultiples basePoint

/-- Every element of `Ed25519Subgroup` is annihilated by `ell25519`. -/
theorem ell25519_smul_subgroup (P : Ed25519Subgroup) : ell25519 • P = 0 := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp P.property
  apply Subtype.ext
  change ell25519 • (P : Ed25519Point) = 0
  rw [← hk, ← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul,
    ell25519_smul_basePoint, zsmul_zero]

/-- `Ed25519Subgroup` is a `ZMod ell25519`-module. -/
instance instModuleZModEd25519Subgroup : Module (ZMod ell25519) Ed25519Subgroup :=
  AddCommMonoid.zmodModule ell25519_smul_subgroup

/-- The cardinality of `Ed25519Subgroup` is `ell25519`. -/
theorem natCard_ed25519Subgroup : Nat.card Ed25519Subgroup = ell25519 := by
  rw [Nat.card_zmultiples, addOrderOf_basePoint]

/-- Exact group order of `edwards25519` over `Fp25519`: `#Ed25519(Fp25519) = 8 * ell25519`,
proved via Hasse's bound (`Cslib.ForMathlib.WeierstrassCurve.hasse_bound`). -/
theorem natCard_ed25519Point : Nat.card Ed25519Point = 8 * ell25519 := by
  have hcard_eq : Nat.card Ed25519Point = Nat.card curve25519.toWeierstrass.toAffine.Point :=
    Nat.card_congr toWeierstrassEquiv
  have h4 : 4 ∣ Nat.card Ed25519Point := by
    rw [hcard_eq]
    exact curve25519.four_dvd_natCard_toWeierstrass_point (by
      rw [ringChar_fp25519]; decide)
  have hell : ell25519 ∣ Nat.card Ed25519Point := by
    rw [← addOrderOf_basePoint]
    exact addOrderOf_dvd_natCard basePoint
  have hcop : Nat.Coprime 4 ell25519 := by
    have hodd : ¬ (2 ∣ ell25519) := by decide
    have h2 : Nat.Coprime 2 ell25519 := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hodd
    simpa [show (4 : ℕ) = 2 ^ 2 by rfl] using h2.pow_left 2
  have h4ell : 4 * ell25519 ∣ Nat.card Ed25519Point := hcop.mul_dvd_of_dvd_of_dvd h4 hell
  obtain ⟨k, hk⟩ := h4ell
  have hhasse := Cslib.ForMathlib.WeierstrassCurve.hasse_bound curve25519.toWeierstrass
  rw [ZMod.card, ← hcard_eq, hk] at hhasse
  have hk_ne_zero : k ≠ 0 := by
    intro hk0
    have h0 : Nat.card Ed25519Point = 0 := by rw [hk, hk0, mul_zero]
    have hpos : 0 < Nat.card Ed25519Point := Nat.card_pos
    omega
  have hk_ge_two : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    have hbad : ¬ (((4 * ell25519 * 1 : ℕ) : ℤ) - ((p25519 : ℤ) + 1)) ^ 2 ≤ 4 * (p25519 : ℤ) := by
      decide +kernel
    exact hbad hhasse
  have hk_le_two : k ≤ 2 := by
    by_contra hgt
    have hk3 : 3 ≤ k := by omega
    have hdiff : ((4 * ell25519 * 3 : ℕ) : ℤ) - ((p25519 : ℤ) + 1) ≤
        ((4 * ell25519 * k : ℕ) : ℤ) - ((p25519 : ℤ) + 1) := by
      have : 4 * ell25519 * 3 ≤ 4 * ell25519 * k := Nat.mul_le_mul_left _ hk3
      omega
    have hpos3 : (0 : ℤ) ≤ ((4 * ell25519 * 3 : ℕ) : ℤ) - ((p25519 : ℤ) + 1) := by decide +kernel
    have hsq : (((4 * ell25519 * 3 : ℕ) : ℤ) - ((p25519 : ℤ) + 1)) ^ 2 ≤
        (((4 * ell25519 * k : ℕ) : ℤ) - ((p25519 : ℤ) + 1)) ^ 2 := by
      nlinarith
    have hbad : ¬ (((4 * ell25519 * 3 : ℕ) : ℤ) - ((p25519 : ℤ) + 1)) ^ 2 ≤
        4 * (p25519 : ℤ) := by decide +kernel
    exact hbad (le_trans hsq hhasse)
  have hk2 : k = 2 := by omega
  rw [hk, hk2]; ring

/-- Every point on `edwards25519` is annihilated by `8 * ell25519`. -/
theorem eight_mul_ell25519_smul (P : Ed25519Point) : (8 * ell25519) • P = 0 := by
  rw [← natCard_ed25519Point]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard P)

/-- **Unconditional X25519 Diffie–Hellman commutativity**: for any two 32-byte (or arbitrary)
secret keys `aliceSk` and `bobSk`,
`x25519SharedSecret aliceSk (x25519KeyGen bobSk) = x25519SharedSecret bobSk (x25519KeyGen aliceSk)`.
-/
theorem x25519_dh_comm (aliceSk bobSk : List Byte) :
    x25519SharedSecret aliceSk (x25519KeyGen bobSk) =
      x25519SharedSecret bobSk (x25519KeyGen aliceSk) := by
  set a := decodeScalar25519 aliceSk
  set b := decodeScalar25519 bobSk
  have ha_lt : a < 2 ^ 255 := clampScalar_lt_two_pow_255 _
  have hb_lt : b < 2 ^ 255 := clampScalar_lt_two_pow_255 _
  have hordW : addOrderOf Curve25519.basePointWeierstrass = ell25519 := by
    rw [← toWeierstrass_basePoint, AddEquiv.addOrderOf_eq, addOrderOf_basePoint]
  have huCoord_ne : ∀ (k : ℕ), 8 ∣ k → 0 < k → k < 2 ^ 255 →
      uCoord (k • Curve25519.basePointWeierstrass) ≠ 0 := by
    intro k h8 hkpos hklt hzero
    have hnotdvd : ¬ (ell25519 ∣ k) := by
      intro hdvd
      have hcop : Nat.Coprime 8 ell25519 := by
        have hodd : ¬ (2 ∣ ell25519) := by decide
        have h2 : Nat.Coprime 2 ell25519 := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hodd
        simpa [show (8 : ℕ) = 2 ^ 3 by rfl] using h2.pow_left 3
      have h8ell : 8 * ell25519 ∣ k := hcop.mul_dvd_of_dvd_of_dvd h8 hdvd
      have hle : 8 * ell25519 ≤ k := Nat.le_of_dvd hkpos h8ell
      have hbig : 2 ^ 255 < 8 * ell25519 := by decide
      omega
    cases hsmul : k • Curve25519.basePointWeierstrass with
    | zero =>
      exact hnotdvd (hordW ▸ addOrderOf_dvd_of_nsmul_eq_zero hsmul)
    | some u v hns =>
      rw [hsmul, uCoord_some] at hzero
      subst hzero
      have hv : v = 0 := (weierstrass_u_eq_zero_iff_v_eq_zero hns.1).mp rfl
      subst hv
      have h2zero : (2 * k) • Curve25519.basePointWeierstrass = 0 := by
        rw [mul_nsmul', hsmul, two_nsmul]
        exact Affine.Point.add_of_Y_eq rfl (by rw [weierstrass_negY]; ring)
      have hdvd2k : ell25519 ∣ 2 * k := hordW ▸ addOrderOf_dvd_of_nsmul_eq_zero h2zero
      have hcop2 : Nat.Coprime ell25519 2 :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by decide)).symm
      exact hnotdvd (hcop2.dvd_of_dvd_mul_left hdvd2k)
  have haP := huCoord_ne a (clampScalar_dvd_eight _)
    (lt_of_lt_of_le (by decide) (two_pow_254_le_clampScalar _)) ha_lt
  have hbP := huCoord_ne b (clampScalar_dvd_eight _)
    (lt_of_lt_of_le (by decide) (two_pow_254_le_clampScalar _)) hb_lt
  have h9_ne : (basePointU : Fp25519) ≠ 0 := by
    intro h
    exact absurd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff 9 p25519).mp h)) (by decide)
  have h9_val : (basePointU : Fp25519).val = basePointU := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by decide : basePointU < p25519)]
  have hns_base : curve25519.toWeierstrass.toAffine.Nonsingular
      (basePointU : Fp25519) (basePointV : Fp25519) := by
    simpa [curve25519] using curve25519.toWeierstrass_nonsingular_div two_ne_zero_fp25519
      Curve25519.basePoint_equation
  have hcomm := montgomeryLadder_comm_of_point hns_base h9_ne ha_lt hb_lt haP hbP
  rw [h9_val] at hcomm
  simp only [x25519SharedSecret, x25519KeyGen, x25519, x25519Base,
    decodeUCoordinate_encodeUCoordinate, montgomeryLadder_mod_u]
  exact congrArg encodeUCoordinate hcomm

/-! ### RFC 8032 Sections 5.1.2–5.1.3 canonical 32-byte point encoding and decoding -/

/-- Encode an `Ed25519Point` as 32 little-endian bytes: the 255-bit `y`-coordinate with the least
significant bit of `x` stored in bit 255 ([JosefssonLiusvaara2017], Section 5.1.2). -/
@[expose] def encodePoint (P : Ed25519Point) : List Byte :=
  encodeLittleEndian 32 (P.y.val + (P.x.val % 2) * 2 ^ 255)

/-- `encodePoint P` always has length `32`. -/
@[simp, scoped grind =] theorem length_encodePoint (P : Ed25519Point) :
    (encodePoint P).length = 32 :=
  length_encodeLittleEndian 32 _

/-- Exponent `(p25519 - 5) / 8` used in RFC 8032 Section 5.1.3 square-root recovery. -/
@[expose] def decodeExp : ℕ := (p25519 - 5) / 8

/-- Decode a 32-byte RFC 8032 point encoding into an `Ed25519Point`, rejecting wrong lengths,
non-canonical `y ≥ p25519`, non-square `x²`, and negative zero `(x = 0, sign = 1)`
([JosefssonLiusvaara2017], Section 5.1.3). -/
@[expose] def decodePoint (bs : List Byte) : Option Ed25519Point :=
  if bs.length != 32 then none
  else
    let n := decodeLittleEndian bs
    let xSign := n / 2 ^ 255
    let yNat := n % 2 ^ 255
    if _hy : p25519 ≤ yNat then none
    else
      let ySq := fpSq yNat
      let u := fpSub ySq 1
      let v := fpAdd (fpMul d25519Nat ySq) 1
      let v3 := fpPow v 3
      let v7 := fpMul (fpMul v3 v3) v
      let xCand := fpMul (fpMul u v3) (fpPow (fpMul u v7) decodeExp)
      let vx2 := fpMul v (fpSq xCand)
      if h1 : vx2 = u then
        if xCand = 0 && xSign = 1 then none
        else
          let xFinal := if xCand % 2 != xSign then fpSub 0 xCand else xCand
          some ⟨(xFinal : Fp25519), (yNat : Fp25519), by
            have hcast : ((vx2 : ℕ) : Fp25519) = (u : Fp25519) := congrArg Nat.cast h1
            simp only [vx2, u, v, ySq, natCast_fpMul, natCast_fpSq, natCast_fpSub, natCast_fpAdd,
              Nat.cast_one] at hcast
            simp only [Equation, xFinal, d25519]
            split_ifs
            · simp only [natCast_fpSub, Nat.cast_zero, zero_sub, neg_sq]
              linear_combination -hcast
            · linear_combination -hcast⟩
      else if h2 : vx2 = fpSub 0 u then
        let xRot := fpMul xCand sqrtMinusOneNat
        if xRot = 0 && xSign = 1 then none
        else
          let xFinal := if xRot % 2 != xSign then fpSub 0 xRot else xRot
          some ⟨(xFinal : Fp25519), (yNat : Fp25519), by
            have hcast : ((vx2 : ℕ) : Fp25519) = ((fpSub 0 u : ℕ) : Fp25519) := congrArg Nat.cast h2
            simp only [vx2, u, v, ySq, natCast_fpMul, natCast_fpSq, natCast_fpSub, natCast_fpAdd,
              Nat.cast_zero, Nat.cast_one, zero_sub] at hcast
            have hsq_i : (sqrtMinusOneNat : Fp25519) ^ 2 = -1 := sqrtMinusOne_sq
            simp only [Equation, xFinal, xRot, d25519]
            split_ifs
            · simp only [natCast_fpSub, natCast_fpMul, Nat.cast_zero, zero_sub, neg_sq, mul_pow]
              linear_combination hcast -
                (((d25519Nat : Fp25519) * (yNat : Fp25519) ^ 2 + 1) * (xCand : Fp25519) ^ 2) *
                  hsq_i
            · simp only [natCast_fpMul, mul_pow]
              linear_combination hcast -
                (((d25519Nat : Fp25519) * (yNat : Fp25519) ^ 2 + 1) * (xCand : Fp25519) ^ 2) *
                  hsq_i⟩
      else none

private lemma neg_val_parity {a : Fp25519} (ha : a ≠ 0) :
    (-a).val % 2 = 1 - a.val % 2 := by
  have hval : (-a).val = p25519 - a.val := by
    rw [ZMod.neg_val]
    simp [ha]
  have hlt : a.val < p25519 := a.val_lt
  have hodd : p25519 % 2 = 1 := p25519_odd
  omega

private lemma fpSub_zero_val {a : ℕ} (ha : a < p25519) (hne : a ≠ 0) :
    fpSub 0 a = p25519 - a := by
  unfold fpSub
  rw [Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]

/-- Round-trip law for RFC 8032 point compression: decoding an encoded `Ed25519Point` always
recovers the exact point. -/
@[simp, scoped grind =] theorem decodePoint_encodePoint (P : Ed25519Point) :
    decodePoint (encodePoint P) = some P := by
  have hy_lt : P.y.val < p25519 := P.y.val_lt
  have hy_255 : P.y.val < 2 ^ 255 := lt_trans hy_lt p25519_lt_two_pow_255
  have hx_lt : P.x.val < p25519 := P.x.val_lt
  have hsign_lt : P.x.val % 2 < 2 := Nat.mod_lt _ (by decide)
  have h256 : (256 : ℕ) ^ 32 = 2 * 2 ^ 255 := by decide
  have hn_lt : P.y.val + (P.x.val % 2) * 2 ^ 255 < 256 ^ 32 := by omega
  have hdec_n : decodeLittleEndian (encodePoint P) = P.y.val + (P.x.val % 2) * 2 ^ 255 := by
    rw [encodePoint, decodeLittleEndian_encodeLittleEndian, Nat.mod_eq_of_lt hn_lt]
  have hdiv : (P.y.val + (P.x.val % 2) * 2 ^ 255) / 2 ^ 255 = P.x.val % 2 := by
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hy_255, Nat.zero_add]
  have hmod : (P.y.val + (P.x.val % 2) * 2 ^ 255) % 2 ^ 255 = P.y.val := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_255]
  have hlen : (encodePoint P).length = 32 := length_encodePoint P
  have heqP : -P.x ^ 2 + P.y ^ 2 = 1 + d25519 * P.x ^ 2 * P.y ^ 2 := P.eq
  have heq : (d25519 * P.y ^ 2 + 1) * P.x ^ 2 = P.y ^ 2 - 1 := by
    linear_combination -heqP
  have hv_ne : d25519 * P.y ^ 2 + 1 ≠ 0 := d25519_mul_sq_add_one_ne_zero P.y
  set yNat := P.y.val
  set ySq := fpSq yNat
  set u := fpSub ySq 1
  set v := fpAdd (fpMul d25519Nat ySq) 1
  set v3 := fpPow v 3
  set v7 := fpMul (fpMul v3 v3) v
  set e4 := (p25519 - 1) / 4
  set e2 := (p25519 - 1) / 2
  set xCand := fpMul (fpMul u v3) (fpPow (fpMul u v7) decodeExp)
  set vx2 := fpMul v (fpSq xCand)
  have hu_cast : (u : Fp25519) = P.y ^ 2 - 1 := by
    simp only [u, ySq, yNat, natCast_fpSub, natCast_fpSq, ZMod.natCast_zmod_val, Nat.cast_one]
  have hv_cast : (v : Fp25519) = d25519 * P.y ^ 2 + 1 := by
    simp only [v, ySq, yNat, natCast_fpAdd, natCast_fpMul, natCast_fpSq, ZMod.natCast_zmod_val,
      Nat.cast_one, d25519]
  have hvx2_cast : (vx2 : Fp25519) =
      (u : Fp25519) * ((u : Fp25519) * (v : Fp25519) ^ 7) ^ e4 := by
    have hv3_cast : (v3 : Fp25519) = (v : Fp25519) ^ 3 := by simp only [v3, natCast_fpPow]
    have hv7_cast : (v7 : Fp25519) = (v : Fp25519) ^ 7 := by
      simp only [v7, hv3_cast, natCast_fpMul]; ring
    have hexp : 2 * decodeExp + 1 = e4 := by decide
    simp only [vx2, xCand, natCast_fpMul, natCast_fpSq, natCast_fpPow, hv3_cast, hv7_cast]
    calc (v : Fp25519) * ((u : Fp25519) * (v : Fp25519) ^ 3 *
            ((u : Fp25519) * (v : Fp25519) ^ 7) ^ decodeExp) ^ 2
        = (u : Fp25519) * (((u : Fp25519) * (v : Fp25519) ^ 7) ^ (2 * decodeExp + 1)) := by
            conv_rhs => rw [pow_succ, pow_mul]
            ring
      _ = (u : Fp25519) * ((u : Fp25519) * (v : Fp25519) ^ 7) ^ e4 := by rw [hexp]
  have huv7 : (u : Fp25519) * (v : Fp25519) ^ 7 = ((v : Fp25519) ^ 4 * P.x) ^ 2 := by
    rw [hu_cast, hv_cast, ← heq]; ring
  have hsign_sel : ∀ (xR : ℕ), xR < p25519 → ((xR : Fp25519) = P.x ∨ (xR : Fp25519) = -P.x) →
      (xR = 0 → P.x.val % 2 = 0) ∧
      ((if xR % 2 != P.x.val % 2 then fpSub 0 xR else xR : ℕ) : Fp25519) = P.x := by
    intro xR hxR_lt hpm
    have hxR_val : (xR : Fp25519).val = xR := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxR_lt]
    refine ⟨?_, ?_⟩
    · intro hxR0
      subst hxR0
      rcases hpm with h | h
      · have : P.x = 0 := by simpa only [Nat.cast_zero] using h.symm
        simp only [this, ZMod.val_zero, Nat.zero_mod]
      · have : P.x = 0 := by simpa only [Nat.cast_zero] using (neg_eq_zero.mp h.symm)
        simp only [this, ZMod.val_zero, Nat.zero_mod]
    · rcases hpm with h | h
      · have hval_eq : xR = P.x.val := by rw [← hxR_val, h]
        subst hval_eq
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ZMod.natCast_zmod_val]
      · by_cases hPx0 : P.x = 0
        · have hxR0 : xR = 0 := by
            rw [hPx0, neg_zero] at h
            rw [← hxR_val, h, ZMod.val_zero]
          subst hxR0
          simp only [hPx0, ZMod.val_zero, Nat.zero_mod, bne_self_eq_false, Bool.false_eq_true,
            ↓reduceIte, Nat.cast_zero]
        · have hpar := neg_val_parity hPx0
          have hval_eq : xR = (-P.x).val := by rw [← hxR_val, h]
          rw [hval_eq, hpar]
          have hne_par : (1 - P.x.val % 2 != P.x.val % 2) = true := bne_iff_ne.mpr (by omega)
          simp only [hne_par, ↓reduceIte, natCast_fpSub, Nat.cast_zero, zero_sub, ← hval_eq, h,
            neg_neg]
  unfold decodePoint
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdec_n, hdiv, hmod,
    not_le.mpr hy_lt, ↓reduceDIte]
  by_cases hPx0 : P.x = 0
  · have hu0 : u = 0 := by
      have huc : (u : Fp25519) = 0 := by rw [hu_cast, ← heq, hPx0]; ring
      have := congrArg ZMod.val huc
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (fpSub_lt _ _), ZMod.val_zero] at this
    have hvx2_u : vx2 = u := by
      simp only [vx2, xCand, hu0, fpMul, fpSq, Nat.zero_mul, Nat.zero_mod, Nat.mul_zero]
    have hxCand0 : xCand = 0 := by
      simp only [xCand, hu0, fpMul, Nat.zero_mul, Nat.zero_mod]
    split
    · split
      · rename_i hbad
        simp only [Bool.and_eq_true, decide_eq_true_eq, hPx0, ZMod.val_zero, Nat.zero_mod] at hbad
        omega
      · apply congrArg some; ext
        · change ((if xCand % 2 != P.x.val % 2 then fpSub 0 xCand else xCand : ℕ) : Fp25519) = P.x
          simp only [hxCand0, hPx0, ZMod.val_zero, Nat.zero_mod, bne_self_eq_false,
            Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]
        · exact ZMod.natCast_zmod_val P.y
    · rename_i hne; exact absurd hvx2_u hne
  · have hw_ne : (v : Fp25519) ^ 4 * P.x ≠ 0 := mul_ne_zero (pow_ne_zero 4 (hv_cast ▸ hv_ne)) hPx0
    have hpow2 : (((v : Fp25519) ^ 4 * P.x) ^ 2) ^ e4 = ((v : Fp25519) ^ 4 * P.x) ^ e2 := by
      rw [← pow_mul, show 2 * e4 = e2 by decide]
    have hpm1 : (((v : Fp25519) ^ 4 * P.x) ^ e2) ^ 2 = 1 := by
      rw [← pow_mul, show e2 * 2 = p25519 - 1 by decide]
      exact ZMod.pow_card_sub_one_eq_one hw_ne
    have hroot : ((v : Fp25519) ^ 4 * P.x) ^ e2 = 1 ∨
        ((v : Fp25519) ^ 4 * P.x) ^ e2 = -1 := by
      have hfac : (((v : Fp25519) ^ 4 * P.x) ^ e2 - 1) *
          (((v : Fp25519) ^ 4 * P.x) ^ e2 + 1) = 0 := by
        linear_combination hpm1
      rcases mul_eq_zero.mp hfac with h | h
      · left; linear_combination h
      · right; linear_combination h
    rw [huv7, hpow2] at hvx2_cast
    rcases hroot with h1 | hm1
    · rw [h1, mul_one] at hvx2_cast
      have hvx2_u : vx2 = u := by
        have := (natCast_fp25519_eq_iff vx2 u).mp hvx2_cast
        rwa [Nat.mod_eq_of_lt (fpMul_lt _ _), Nat.mod_eq_of_lt (fpSub_lt _ _)] at this
      have hxCand_sq : (xCand : Fp25519) ^ 2 = P.x ^ 2 := by
        have hvx : (v : Fp25519) * (xCand : Fp25519) ^ 2 = (v : Fp25519) * P.x ^ 2 := by
          have : ((vx2 : ℕ) : Fp25519) = (v : Fp25519) * (xCand : Fp25519) ^ 2 := by
            simp only [vx2, natCast_fpMul, natCast_fpSq]
          rw [← this, hvx2_cast, hu_cast, hv_cast, heq]
        exact mul_left_cancel₀ (hv_cast ▸ hv_ne) hvx
      have hxCand_pm : (xCand : Fp25519) = P.x ∨ (xCand : Fp25519) = -P.x := by
        have hfac : ((xCand : Fp25519) - P.x) * ((xCand : Fp25519) + P.x) = 0 := by
          linear_combination hxCand_sq
        rcases mul_eq_zero.mp hfac with h | h
        · left; linear_combination h
        · right; linear_combination h
      have hxCand_ne : xCand ≠ 0 := by
        intro h0
        rcases hxCand_pm with h | h
        · exact hPx0 (by simpa only [h0, Nat.cast_zero] using h.symm)
        · exact hPx0 (by simpa only [h0, Nat.cast_zero, eq_neg_iff_add_eq_zero, zero_add] using h)
      have hsel := hsign_sel xCand (fpMul_lt _ _) hxCand_pm
      split
      · split
        · rename_i hbad
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
          exact absurd hbad.1 hxCand_ne
        · apply congrArg some; ext
          · exact hsel.2
          · exact ZMod.natCast_zmod_val P.y
      · rename_i hne; exact absurd hvx2_u hne
    · rw [hm1, mul_neg_one] at hvx2_cast
      have hvx2_nu : vx2 = fpSub 0 u := by
        have hcast : (vx2 : Fp25519) = ((fpSub 0 u : ℕ) : Fp25519) := by
          simpa only [natCast_fpSub, Nat.cast_zero, zero_sub] using hvx2_cast
        have := (natCast_fp25519_eq_iff vx2 (fpSub 0 u)).mp hcast
        rwa [Nat.mod_eq_of_lt (fpMul_lt _ _), Nat.mod_eq_of_lt (fpSub_lt _ _)] at this
      have hvx2_ne_u : vx2 ≠ u := by
        intro hEq
        have huc : (u : Fp25519) = -(u : Fp25519) := by
          rw [← hvx2_cast, hEq]
        have hu0 : (u : Fp25519) = 0 :=
          (mul_eq_zero.mp (by linear_combination huc : (2 : Fp25519) * u = 0)).resolve_left
            two_ne_zero_fp25519
        rw [hu_cast, ← heq] at hu0
        exact hPx0 (sq_eq_zero_iff.mp ((mul_eq_zero.mp hu0).resolve_left hv_ne))
      set xRot := fpMul xCand sqrtMinusOneNat
      have hxRot_sq : (xRot : Fp25519) ^ 2 = P.x ^ 2 := by
        have hvx : (v : Fp25519) * (xRot : Fp25519) ^ 2 = (v : Fp25519) * P.x ^ 2 := by
          have h1 : ((vx2 : ℕ) : Fp25519) = (v : Fp25519) * (xCand : Fp25519) ^ 2 := by
            simp only [vx2, natCast_fpMul, natCast_fpSq]
          have hsq_i : (sqrtMinusOneNat : Fp25519) ^ 2 = -1 := sqrtMinusOne_sq
          have heq' : (v : Fp25519) * P.x ^ 2 = (u : Fp25519) := by
            rw [hu_cast, hv_cast]; exact heq
          simp only [xRot, natCast_fpMul, mul_pow]
          linear_combination (v : Fp25519) * (xCand : Fp25519) ^ 2 * hsq_i +
            h1 - hvx2_cast - heq'
        exact mul_left_cancel₀ (hv_cast ▸ hv_ne) hvx
      have hxRot_pm : (xRot : Fp25519) = P.x ∨ (xRot : Fp25519) = -P.x := by
        have hfac : ((xRot : Fp25519) - P.x) * ((xRot : Fp25519) + P.x) = 0 := by
          linear_combination hxRot_sq
        rcases mul_eq_zero.mp hfac with h | h
        · left; linear_combination h
        · right; linear_combination h
      have hxRot_ne : xRot ≠ 0 := by
        intro h0
        rcases hxRot_pm with h | h
        · exact hPx0 (by simpa only [h0, Nat.cast_zero] using h.symm)
        · exact hPx0 (by simpa only [h0, Nat.cast_zero, eq_neg_iff_add_eq_zero, zero_add] using h)
      have hsel := hsign_sel xRot (fpMul_lt _ _) hxRot_pm
      split
      · rename_i heq1; exact absurd heq1 hvx2_ne_u
      · split
        · rename_i hbad
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
          exact absurd hbad.1 hxRot_ne
        · apply congrArg some; ext
          · exact hsel.2
          · exact ZMod.natCast_zmod_val P.y

/-- Canonicality of RFC 8032 point decoding: `decodePoint` accepts only the unique canonical
encoding `encodePoint P`. -/
theorem encodePoint_of_decodePoint_eq_some {bs : List Byte} {P : Ed25519Point}
    (h : decodePoint bs = some P) : encodePoint P = bs := by
  have hclose : ∀ {xR : ℕ} (hlen : bs.length = 32)
      (hy_lt : decodeLittleEndian bs % 2 ^ 255 < p25519) (hxR_lt : xR < p25519)
      (hnotneg : ¬ (xR = 0 ∧ decodeLittleEndian bs / 2 ^ 255 = 1))
      (heq_x : P.x = ((if xR % 2 != decodeLittleEndian bs / 2 ^ 255 then fpSub 0 xR else xR : ℕ) :
        Fp25519))
      (heq_y : P.y = ((decodeLittleEndian bs % 2 ^ 255 : ℕ) : Fp25519)),
      encodePoint P = bs := by
    intro xR hlen hy_lt hxR_lt hnotneg heq_x heq_y
    have hlt_pow : decodeLittleEndian bs < 256 ^ 32 := by
      simpa only [hlen] using decodeLittleEndian_lt_pow bs
    have h256 : (256 : ℕ) ^ 32 = 2 * 2 ^ 255 := by decide
    have hsign_lt : decodeLittleEndian bs / 2 ^ 255 < 2 := by omega
    have hy_val : ((decodeLittleEndian bs % 2 ^ 255 : ℕ) : Fp25519).val =
        decodeLittleEndian bs % 2 ^ 255 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy_lt]
    have hx_par :
        (((if xR % 2 != decodeLittleEndian bs / 2 ^ 255 then fpSub 0 xR else xR : ℕ) :
          Fp25519)).val % 2 = decodeLittleEndian bs / 2 ^ 255 := by
      split_ifs with hpar
      · have hne0 : xR ≠ 0 := by
          intro h0; subst h0
          have hs1 : decodeLittleEndian bs / 2 ^ 255 = 1 := by
            simp only [Nat.zero_mod, bne_iff_ne, ne_eq] at hpar; omega
          exact hnotneg ⟨rfl, hs1⟩
        have hlt_sub : p25519 - xR < p25519 := by omega
        rw [fpSub_zero_val hxR_lt hne0, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_sub]
        have hodd : p25519 % 2 = 1 := p25519_odd
        have hne_par : xR % 2 ≠ decodeLittleEndian bs / 2 ^ 255 := by
          simpa only [bne_iff_ne, ne_eq] using hpar
        omega
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxR_lt]
        simp only [bne_iff_ne, ne_eq, not_not] at hpar; exact hpar
    have hrecomb : decodeLittleEndian bs % 2 ^ 255 +
        (decodeLittleEndian bs / 2 ^ 255) * 2 ^ 255 = decodeLittleEndian bs := by
      have := Nat.div_add_mod (decodeLittleEndian bs) (2 ^ 255); linarith
    rw [encodePoint, heq_x, heq_y, hy_val, hx_par, hrecomb, ← hlen,
      encodeLittleEndian_decodeLittleEndian]
  unfold decodePoint at h
  split at h
  · cases h
  · rename_i hlen; simp only [bne_iff_ne, ne_eq, not_not] at hlen
    dsimp only at h
    split at h
    · cases h
    · rename_i hy
      split at h
      · split at h
        · cases h
        · rename_i hneg1
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hneg1
          simp only [Option.some.injEq] at h
          exact hclose hlen (by omega) (fpMul_lt _ _) (fun ⟨a, b⟩ => hneg1 a b)
            (congrArg Ed25519Point.x h.symm) (congrArg Ed25519Point.y h.symm)
      · split at h
        · split at h
          · cases h
          · rename_i hneg2
            simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hneg2
            simp only [Option.some.injEq] at h
            exact hclose hlen (by omega) (fpMul_lt _ _) (fun ⟨a, b⟩ => hneg2 a b)
              (congrArg Ed25519Point.x h.symm) (congrArg Ed25519Point.y h.symm)
        · cases h

/-- Non-canonical `y ≥ p25519` encodings are rejected by `decodePoint`. -/
theorem decodePoint_none_of_y_ge {y sign : ℕ} (hy_ge : p25519 ≤ y) (hy_lt : y < 2 ^ 255)
    (hs : sign < 2) :
    decodePoint (encodeLittleEndian 32 (y + sign * 2 ^ 255)) = none := by
  have h256 : (256 : ℕ) ^ 32 = 2 * 2 ^ 255 := by decide
  have hn_lt : y + sign * 2 ^ 255 < 256 ^ 32 := by omega
  have hmod : (y + sign * 2 ^ 255) % 2 ^ 255 = y := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
  unfold decodePoint
  simp only [length_encodeLittleEndian, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    decodeLittleEndian_encodeLittleEndian, Nat.mod_eq_of_lt hn_lt, hmod, hy_ge, ↓reduceDIte]

/-- Non-canonical negative zero `(x = 0, y = 1, sign = 1)` is rejected by `decodePoint`. -/
theorem decodePoint_neg_zero_one :
    decodePoint (encodeLittleEndian 32 (1 + 2 ^ 255)) = none := by
  decide +kernel

/-! ### RFC 8032 Sections 5.1.5–5.1.7 Ed25519 key generation, signing, and verification -/

/-- RFC 8032 Section 5.1.5 Ed25519 public-key derivation from a 32-byte private key seed. -/
@[expose] def keygen (sk : List Byte) : List Byte :=
  let h := SHA2.sha512Bytes sk
  let s := clampScalar (decodeLittleEndian (h.take 32))
  let Aext := extScalarMulBits 255 s extBasePoint
  let zInv := fpInv Aext.Z
  let Ax := fpMul Aext.X zInv
  let Ay := fpMul Aext.Y zInv
  encodeLittleEndian 32 (Ay + (Ax % 2) * 2 ^ 255)

/-- RFC 8032 Section 5.1.6 Ed25519 deterministic signature generation. -/
@[expose] def sign (sk msg : List Byte) : List Byte :=
  let h := SHA2.sha512Bytes sk
  let s := clampScalar (decodeLittleEndian (h.take 32))
  let prefixBytes := h.drop 32
  let Aext := extScalarMulBits 255 s extBasePoint
  let AzInv := fpInv Aext.Z
  let pk := encodeLittleEndian 32 (fpMul Aext.Y AzInv + (fpMul Aext.X AzInv % 2) * 2 ^ 255)
  let r := decodeLittleEndian (SHA2.sha512Bytes (prefixBytes ++ msg)) % ell25519
  let Rext := extScalarMulBits 253 r extBasePoint
  let RzInv := fpInv Rext.Z
  let Renc := encodeLittleEndian 32 (fpMul Rext.Y RzInv + (fpMul Rext.X RzInv % 2) * 2 ^ 255)
  let k := decodeLittleEndian (SHA2.sha512Bytes (Renc ++ pk ++ msg)) % ell25519
  let S := (r + k * s) % ell25519
  Renc ++ encodeLittleEndian 32 S

/-- RFC 8032 Section 5.1.7 Ed25519 cofactored signature verification checking
`[8][S] B = [8] R + [8][k] A'`. -/
@[expose] def verify (pk msg sig : List Byte) : Bool :=
  if pk.length != 32 || sig.length != 64 then false
  else
    match decodePoint pk, decodePoint (sig.take 32) with
    | some A, some R =>
      let S := decodeLittleEndian (sig.drop 32)
      if ell25519 ≤ S then false
      else
        let k := decodeLittleEndian (SHA2.sha512Bytes (sig.take 32 ++ pk ++ msg)) % ell25519
        let lhs := extMul8 (extScalarMulBits 253 S extBasePoint)
        let rhs := extAdd (extMul8 (extOfAffine R))
          (extMul8 (extScalarMulBits 253 k (extOfAffine A)))
        extEq lhs rhs
    | _, _ => false

/-- `keygen sk` always produces a 32-byte public key. -/
@[simp, scoped grind =] theorem length_keygen (sk : List Byte) : (keygen sk).length = 32 :=
  length_encodeLittleEndian 32 _

/-- `sign sk msg` always produces a 64-byte signature. -/
@[simp, scoped grind =] theorem length_sign (sk msg : List Byte) : (sign sk msg).length = 64 := by
  simp [sign, List.length_append, length_encodeLittleEndian]

private lemma encodeExt_eq_encodePoint {E : ExtPoint} {P : Ed25519Point} (h : E.Represents P) :
    encodeLittleEndian 32 (fpMul E.Y (fpInv E.Z) + (fpMul E.X (fpInv E.Z) % 2) * 2 ^ 255) =
      encodePoint P := by
  rcases h with ⟨hZ, hX, hY, _⟩
  have hAx : fpMul E.X (fpInv E.Z) = P.x.val := by
    have hcast : ((fpMul E.X (fpInv E.Z) : ℕ) : Fp25519) = P.x := by
      simp [hX, mul_inv_cancel_right₀ hZ]
    have := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (fpMul_lt _ _)] at this
  have hAy : fpMul E.Y (fpInv E.Z) = P.y.val := by
    have hcast : ((fpMul E.Y (fpInv E.Z) : ℕ) : Fp25519) = P.y := by
      simp [hY, mul_inv_cancel_right₀ hZ]
    have := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (fpMul_lt _ _)] at this
  rw [hAx, hAy]; rfl

/-- In `verify`, reducing the SHA-512 challenge `k` modulo `ell25519` agrees with the unreduced
512-bit challenge `k` in RFC 8032 Section 5.1.7 because `8 * ell25519` annihilates every point on
`edwards25519`. -/
theorem eight_smul_mod_ell25519 (k : ℕ) (P : Ed25519Point) :
    8 • ((k % ell25519) • P) = 8 • (k • P) := by
  have hdiv := Nat.div_add_mod k ell25519
  symm
  calc 8 • (k • P)
      = 8 • ((ell25519 * (k / ell25519) + k % ell25519) • P) := by rw [hdiv]
    _ = (k / ell25519) • ((8 * ell25519) • P) + 8 • ((k % ell25519) • P) := by
          rw [add_nsmul, smul_add, ← mul_nsmul', ← mul_nsmul', ← mul_nsmul']
          congr 2; ring
    _ = 8 • ((k % ell25519) • P) := by rw [eight_mul_ell25519_smul, smul_zero, zero_add]

/-- **Ed25519 verification correctness**: every signature produced by `sign sk msg` verifies
under `keygen sk` and `msg` ([JosefssonLiusvaara2017], Section 5.1.7). -/
theorem verify_sign (sk msg : List Byte) : verify (keygen sk) msg (sign sk msg) = true := by
  set h := SHA2.sha512Bytes sk
  set s := clampScalar (decodeLittleEndian (h.take 32))
  set prefixBytes := h.drop 32
  set A : Ed25519Point := s • basePoint
  have hs_lt : s < 2 ^ 255 := clampScalar_lt_two_pow_255 _
  have hA_rep := extScalarMulBits_represents hs_lt extBasePoint_represents
  have hpk : keygen sk = encodePoint A := encodeExt_eq_encodePoint hA_rep
  have hAenc := encodeExt_eq_encodePoint hA_rep
  change _ = encodePoint A at hAenc
  set r := decodeLittleEndian (SHA2.sha512Bytes (prefixBytes ++ msg)) % ell25519
  set R : Ed25519Point := r • basePoint
  have hr_lt : r < 2 ^ 253 := lt_trans (Nat.mod_lt _ ell25519_prime.pos) ell25519_lt_two_pow_253
  have hR_rep := extScalarMulBits_represents hr_lt extBasePoint_represents
  have hRenc := encodeExt_eq_encodePoint hR_rep
  change _ = encodePoint R at hRenc
  set k := decodeLittleEndian (SHA2.sha512Bytes (encodePoint R ++ encodePoint A ++ msg)) % ell25519
  set S := (r + k * s) % ell25519
  have hsig : sign sk msg = encodePoint R ++ encodeLittleEndian 32 S := by
    simp only [sign, h, s, prefixBytes, hAenc, r, hRenc, k, S]
  have hsig_take : (sign sk msg).take 32 = encodePoint R := by
    rw [hsig, List.take_left' (length_encodePoint R)]
  have hsig_drop : (sign sk msg).drop 32 = encodeLittleEndian 32 S := by
    rw [hsig, List.drop_left' (length_encodePoint R)]
  have hS_lt_ell : S < ell25519 := Nat.mod_lt _ ell25519_prime.pos
  have hS_lt_253 : S < 2 ^ 253 := lt_trans hS_lt_ell ell25519_lt_two_pow_253
  have hS_lt_256 : S < 256 ^ 32 := lt_trans hS_lt_253 (by decide)
  have hS_dec : decodeLittleEndian (sign sk msg |>.drop 32) = S := by
    rw [hsig_drop, decodeLittleEndian_encodeLittleEndian, Nat.mod_eq_of_lt hS_lt_256]
  have hk_lt_253 : k < 2 ^ 253 :=
    lt_trans (Nat.mod_lt _ ell25519_prime.pos) ell25519_lt_two_pow_253
  unfold verify
  rw [hpk]
  simp only [length_encodePoint, length_sign, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, hsig_take, decodePoint_encodePoint, hS_dec, not_le.mpr hS_lt_ell]
  change extEq (extMul8 (extScalarMulBits 253 S extBasePoint))
    (extAdd (extMul8 (extOfAffine R))
      (extMul8 (extScalarMulBits 253 k (extOfAffine A)))) = true
  have hlhs_rep : (extMul8 (extScalarMulBits 253 S extBasePoint)).Represents
      (8 • (S • basePoint)) :=
    extMul8_represents (extScalarMulBits_represents hS_lt_253 extBasePoint_represents)
  have hrhs_rep : (extAdd (extMul8 (extOfAffine R))
      (extMul8 (extScalarMulBits 253 k (extOfAffine A)))).Represents
      (8 • R + 8 • (k • A)) :=
    extAdd_represents (extMul8_represents (extOfAffine_represents R))
      (extMul8_represents (extScalarMulBits_represents hk_lt_253 (extOfAffine_represents A)))
  rw [extEq_iff_eq hlhs_rep hrhs_rep]
  have hS_base : S • basePoint = (r + k * s) • basePoint := by
    have hdiv := Nat.div_add_mod (r + k * s) ell25519
    calc S • basePoint
        = (ell25519 * ((r + k * s) / ell25519)) • basePoint + S • basePoint := by
            rw [mul_nsmul, ell25519_smul_basePoint, smul_zero, zero_add]
      _ = (ell25519 * ((r + k * s) / ell25519) + S) • basePoint := (add_nsmul _ _ _).symm
      _ = (r + k * s) • basePoint := by rw [hdiv]
  rw [hS_base, add_nsmul, mul_nsmul', smul_add]

end Cslib.Crypto.Ed25519
