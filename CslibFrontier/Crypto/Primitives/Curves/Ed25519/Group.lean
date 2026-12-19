/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Curves.Curve25519
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Edwards
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Ed25519 twisted Edwards curve group and extended coordinates

This module formalizes the twisted Edwards curve `edwards25519`
(`-x² + y² = 1 + d x² y²` over `Fp25519` with `d = -121665 / 121666`), its explicit isomorphism
`toUntwistedEquiv` to `untwistedEdwards25519 : EdwardsCurve Fp25519`, its complete unified
`AddCommGroup` law (`Ed25519Point`), the RFC 7748 Section 4.1 birational group isomorphism
`toWeierstrassAddEquiv` to `curve25519.toWeierstrass.toAffine.Point`, and RFC 8032 Section 5.1.4
extended homogeneous coordinates (`ExtPoint`).

## Main definitions

* `Cslib.Crypto.Ed25519.d25519`, `Cslib.Crypto.Ed25519.sqrtMinusOne`,
  `Cslib.Crypto.Ed25519.birationalC`: curve parameter `d`, square root of `-1`, and birational map
  scaling constant.
* `Cslib.Crypto.Ed25519.untwistedEdwards25519`, `Cslib.Crypto.Ed25519.Ed25519Point`: untwisted
  model and affine twisted Edwards group with complete `AddCommGroup` law.
* `Cslib.Crypto.Ed25519.toUntwistedEquiv`, `Cslib.Crypto.Ed25519.toWeierstrassAddEquiv`:
  explicit isomorphisms to `untwistedEdwards25519` and `curve25519.toWeierstrass.toAffine.Point`.
* `Cslib.Crypto.Ed25519.ExtPoint`, `Cslib.Crypto.Ed25519.extAdd`, `Cslib.Crypto.Ed25519.extMul8`,
  `Cslib.Crypto.Ed25519.extScalarMulBits`: RFC 8032 Section 5.1.4 extended coordinates.

## References

* [S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032,
  January 2017][JosefssonLiusvaara2017], Sections 3 and 5.1.4.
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
  rw [h0, untwisted_d_prod]
  ring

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
  rw [h0, untwisted_d_prod]
  congr 1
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
  · simp only [edAdd, edNeg, edZero]
    ring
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
theorem toWeierstrass_equation_iff (u v : Fp25519) :
    curve25519.toWeierstrass.toAffine.Equation u v ↔
      v ^ 2 = u ^ 3 + (montgomeryA : Fp25519) * u ^ 2 + u := by
  rw [← curve25519.equation_iff_toWeierstrass u v]
  simp [MontgomeryCurve.Equation, curve25519]

private lemma weierstrass_u_ne_neg_one {u v : Fp25519}
    (h : curve25519.toWeierstrass.toAffine.Equation u v) : u ≠ -1 := by
  intro hu
  rw [toWeierstrass_equation_iff, hu] at h
  exact not_isSquare_montgomeryA_sub_two ⟨v, by linear_combination -h⟩

private lemma weierstrass_v_ne_zero_of_u_ne_zero {u v : Fp25519}
    (h : curve25519.toWeierstrass.toAffine.Equation u v) (hu : u ≠ 0) : v ≠ 0 := by
  intro hv
  rw [toWeierstrass_equation_iff, hv] at h
  have hquad : u ^ 2 + (montgomeryA : Fp25519) * u + 1 = 0 :=
    mul_left_cancel₀ hu (by linear_combination -h)
  exact not_isSquare_montgomeryA_sq_sub_four ⟨2 * u + (montgomeryA : Fp25519), by
    linear_combination -4 * hquad⟩

private lemma weierstrass_u_eq_zero_iff_v_eq_zero {u v : Fp25519}
    (h : curve25519.toWeierstrass.toAffine.Equation u v) : u = 0 ↔ v = 0 := by
  constructor
  · intro hu
    rw [toWeierstrass_equation_iff, hu] at h
    exact sq_eq_zero_iff.mp (by linear_combination h)
  · intro hv
    by_contra hu
    exact weierstrass_v_ne_zero_of_u_ne_zero h hu hv

private lemma weierstrass_addX (u₁ u₂ lam : Fp25519) :
    curve25519.toWeierstrass.toAffine.addX u₁ u₂ lam =
      lam ^ 2 - u₁ - u₂ - (montgomeryA : Fp25519) := by
  simp [Affine.addX, toWeierstrass_eq_ofCubic]
  ring

private lemma weierstrass_addY (u₁ u₂ v₁ lam : Fp25519) :
    curve25519.toWeierstrass.toAffine.addY u₁ u₂ v₁ lam =
      -(lam * (curve25519.toWeierstrass.toAffine.addX u₁ u₂ lam - u₁) + v₁) := by
  simp [Affine.addY, Affine.negAddY, Affine.negY, toWeierstrass_eq_ofCubic]

private def weierstrassOrder2 : curve25519.toWeierstrass.toAffine.Point :=
  .some 0 0 (Affine.equation_iff_nonsingular.mp
    ((toWeierstrass_equation_iff 0 0).mpr (by ring)))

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
    · left
      linear_combination h
    · right
      linear_combination h
  · rintro (hy | hy)
    · exact ed_y_eq_one_imp_x_eq_zero hy
    · exact ed_y_eq_neg_one_imp_x_eq_zero hy

/-- Forward birational map `Ed25519Point → curve25519.toWeierstrass.toAffine.Point`
([LangleyHamburgTurner2016], Section 4.1). -/
@[expose] def toWeierstrass (P : Ed25519Point) : curve25519.toWeierstrass.toAffine.Point :=
  if hy : P.y = 1 then
    0
  else if hx : P.x = 0 then
    .some 0 0 (Affine.equation_iff_nonsingular.mp
      ((toWeierstrass_equation_iff 0 0).mpr (by ring)))
  else
    let u := (1 + P.y) / (1 - P.y)
    let v := birationalC * u / P.x
    Affine.Point.some u v (Affine.equation_iff_nonsingular.mp
      ((toWeierstrass_equation_iff u v).mpr (by
      have h1my : 1 - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      have heq : -P.x ^ 2 + P.y ^ 2 = 1 + d25519 * P.x ^ 2 * P.y ^ 2 := P.eq
      have hA : ((montgomeryA : Fp25519) + 2) ≠ 0 := fun h =>
        birationalC_ne_zero (sq_eq_zero_iff.mp (by rw [birationalC_sq, h, neg_zero]))
      have hAd : d25519 = (2 - (montgomeryA : Fp25519)) / ((montgomeryA : Fp25519) + 2) :=
        eq_div_of_mul_eq hA d25519_mul_add_two
      have heq' : (-P.x ^ 2 + P.y ^ 2) * ((montgomeryA : Fp25519) + 2) =
          ((montgomeryA : Fp25519) + 2) + (2 - (montgomeryA : Fp25519)) * P.x ^ 2 * P.y ^ 2 := by
        rw [hAd] at heq
        field_simp [hA] at heq
        linear_combination heq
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
          (toWeierstrass_equation_iff u v).mp hns.1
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
        rw [birationalC_sq, heq]
        ring⟩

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
      rw [show 1 + P.y + (1 - P.y) = 2 by ring, div_eq_iff h2]
      ring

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
      subst hu hv
      rfl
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
        rw [show u + 1 - (u - 1) = 2 by ring, div_eq_iff h2]
        ring
      · have hc : birationalC ≠ 0 := birationalC_ne_zero
        field_simp [hu1, hv, hu, hc]
        rw [show u + 1 - (u - 1) = 2 by ring, div_eq_iff h2]
        ring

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
    simp only [ofWeierstrass, toWeierstrass_negY]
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
        Affine.Point.add_of_Y_eq rfl (by rw [toWeierstrass_negY]; ring)
      rw [hadd]
      ext <;> simp [ofWeierstrass, edAdd, order2Point, edZero]
    · have hv : v ≠ 0 := weierstrass_v_ne_zero_of_u_ne_zero hns.1 hu
      have heq : v ^ 2 = u ^ 3 + (montgomeryA : Fp25519) * u ^ 2 + u :=
        (toWeierstrass_equation_iff u v).mp hns.1
      have hsum : weierstrassOrder2 + Affine.Point.some u v hns =
          Affine.Point.some (1 / u) (-v / u ^ 2)
            (Affine.equation_iff_nonsingular.mp ((toWeierstrass_equation_iff _ _).mpr (by
              field_simp [hu]
              linear_combination heq))) := by
        dsimp [weierstrassOrder2]
        rw [Affine.Point.add_some (fun ⟨h, _⟩ => hu h.symm)]
        simp only [Affine.Point.some.injEq]
        have hslope : curve25519.toWeierstrass.toAffine.slope 0 u 0 v = v / u := by
          rw [Affine.slope_of_X_ne (Ne.symm hu)]
          field_simp [hu]
          ring
        have hx : curve25519.toWeierstrass.toAffine.addX 0 u (v / u) = 1 / u := by
          rw [weierstrass_addX]
          field_simp [hu]
          linear_combination heq
        refine ⟨by rw [hslope, hx], ?_⟩
        rw [weierstrass_addY, hslope, hx]
        field_simp [hu]
        ring
      rw [hsum]
      have hinv : (1 : Fp25519) / u ≠ 0 := div_ne_zero one_ne_zero hu
      have hu1 : u + 1 ≠ 0 := fun h =>
        weierstrass_u_ne_neg_one hns.1 (eq_neg_of_add_eq_zero_left h)
      have h1u : 1 + u ≠ 0 := by rwa [add_comm]
      simp only [ofWeierstrass, hu, hinv, ↓reduceDIte, edAdd_order2Point]
      ext
      · field_simp [hu, hv]
      · field_simp [hu, hu1, h1u]
        ring

/-- `ofWeierstrass` preserves point doubling on nonzero-`u` affine points. -/
theorem ofWeierstrass_double {u v : Fp25519}
    (hns : curve25519.toWeierstrass.toAffine.Nonsingular u v) (hu : u ≠ 0) :
    ofWeierstrass (Affine.Point.some u v hns + Affine.Point.some u v hns) =
      edAdd (ofWeierstrass (Affine.Point.some u v hns))
        (ofWeierstrass (Affine.Point.some u v hns)) := by
  have hv : v ≠ 0 := weierstrass_v_ne_zero_of_u_ne_zero hns.1 hu
  have h2 : (2 : Fp25519) ≠ 0 := two_ne_zero_fp25519
  have hne : v ≠ curve25519.toWeierstrass.toAffine.negY u v := by
    rw [toWeierstrass_negY]
    intro h
    exact mul_ne_zero h2 hv (by linear_combination h)
  have heq : v ^ 2 = u ^ 3 + (montgomeryA : Fp25519) * u ^ 2 + u :=
    (toWeierstrass_equation_iff u v).mp hns.1
  have hu1 : u + 1 ≠ 0 := fun h =>
    weierstrass_u_ne_neg_one hns.1 (eq_neg_of_add_eq_zero_left h)
  have hA2 : (montgomeryA : Fp25519) + 2 ≠ 0 := fun h =>
    birationalC_ne_zero (sq_eq_zero_iff.mp (by rw [birationalC_sq, h, neg_zero]))
  have hslope : curve25519.toWeierstrass.toAffine.slope u u v v =
      (3 * u ^ 2 + 2 * (montgomeryA : Fp25519) * u + 1) / (2 * v) := by
    rw [Affine.slope_of_Y_ne rfl hne]
    simp only [toWeierstrass_eq_ofCubic, ofCubic_a₁, ofCubic_a₂, ofCubic_a₃, ofCubic_a₄,
      Affine.negY, zero_mul, sub_zero]
    congr 1
    ring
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
  · have hu3_zero : u3 = 0 := by
      rw [hu3_eq, hu_one]
      norm_num
    simp only [ofWeierstrass, hu3_zero, hu, ↓reduceDIte]
    have hvsq : v ^ 2 = (montgomeryA : Fp25519) + 2 := by
      rw [heq, hu_one]
      ring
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
        rw [show (4 : Fp25519) = 2 * 2 by norm_num]
        exact mul_ne_zero h2 h2) (pow_ne_zero 2 hv))
    have hu3_p1 : u3 + 1 ≠ 0 := fun h =>
      weierstrass_u_ne_neg_one hns3.1 (eq_neg_of_add_eq_zero_left h)
    have hv3_ne : v3 ≠ 0 := weierstrass_v_ne_zero_of_u_ne_zero hns3.1 hu3_ne
    have h4 : (4 : Fp25519) ≠ 0 := by
      rw [show (4 : Fp25519) = 2 * 2 by norm_num]
      exact mul_ne_zero h2 h2
    have h8 : (8 : Fp25519) ≠ 0 := by
      rw [show (8 : Fp25519) = 2 * 4 by norm_num]
      exact mul_ne_zero h2 h4
    have hv3_eq : v3 = -((3 * u ^ 2 + 2 * (montgomeryA : Fp25519) * u + 1) *
        ((u ^ 2 - 1) ^ 2 - 4 * u * v ^ 2) + 8 * v ^ 4) / (8 * v ^ 3) := by
      dsimp only [v3]
      rw [weierstrass_addY]
      change -(curve25519.toWeierstrass.toAffine.slope u u v v * (u3 - u) + v) = _
      rw [hslope, hu3_eq]
      field_simp [h2, h4, h8, hv]
      ring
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
      rw [mul_assoc, hCsq, hA_d]
      field_simp [hv, hA2]
    ext
    · simp only [edAdd]
      rw [div_eq_div_iff hv3_ne hden1, hu3_eq, hv3_eq, hC2]
      field_simp [h4, h8, hv, hu1]
      rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, heq]
      ring
    · simp only [edAdd]
      rw [div_eq_div_iff hu3_p1 hden2, hu3_eq, hC2, hCsq]
      field_simp [h4, hv, hu1]
      rw [heq]
      ring

/-- `ofWeierstrass` preserves addition of nonzero-`u` affine points with distinct `u`-coordinates.
-/
theorem ofWeierstrass_add_ne {u₁ v₁ u₂ v₂ : Fp25519}
    (h₁ : curve25519.toWeierstrass.toAffine.Nonsingular u₁ v₁)
    (h₂ : curve25519.toWeierstrass.toAffine.Nonsingular u₂ v₂)
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hne : u₁ ≠ u₂) :
    ofWeierstrass (Affine.Point.some u₁ v₁ h₁ + Affine.Point.some u₂ v₂ h₂) =
      edAdd (ofWeierstrass (Affine.Point.some u₁ v₁ h₁))
        (ofWeierstrass (Affine.Point.some u₂ v₂ h₂)) := by
  have hv₁ : v₁ ≠ 0 := weierstrass_v_ne_zero_of_u_ne_zero h₁.1 hu₁
  have hv₂ : v₂ ≠ 0 := weierstrass_v_ne_zero_of_u_ne_zero h₂.1 hu₂
  have heq₁ : v₁ ^ 2 = u₁ ^ 3 + (montgomeryA : Fp25519) * u₁ ^ 2 + u₁ :=
    (toWeierstrass_equation_iff u₁ v₁).mp h₁.1
  have heq₂ : v₂ ^ 2 = u₂ ^ 3 + (montgomeryA : Fp25519) * u₂ ^ 2 + u₂ :=
    (toWeierstrass_equation_iff u₂ v₂).mp h₂.1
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
    field_simp [hdiff, sub_ne_zero.mpr hne]
    ring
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
    · simp only [edAdd, edNeg, order2Point, neg_neg]
      ring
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
      rw [mul_assoc, hCsq, hA_d]
      field_simp [hv₁, hv₂, hA2]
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
        field_simp [hv₁, hv₂, hu₁p, hu₂p]
        ring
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
          dsimp [S, f₁, f₂]
          ring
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
        dsimp only [N]
        field_simp [hv₁, hv₂, hu₁p, hu₂p]
        ring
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
            -2 * (u₁ + u₂) * ((v₁ * v₂) ^ 2 - f₁ * f₂) := by
              dsimp [S, f₁, f₂]
              ring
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
            have heq₁ := (toWeierstrass_equation_iff u₁ v₁).mp h₁.1
            have heq₂ := (toWeierstrass_equation_iff u₁ v₂).mp h₂.1
            have hfac : (v₂ - v₁) * (v₂ + v₁) = 0 := by linear_combination heq₂ - heq₁
            rcases mul_eq_zero.mp hfac with hv | hv
            · have hv' : v₂ = v₁ := by linear_combination hv
              subst hv'
              exact ofWeierstrass_double h₁ hu₁
            · have hv' : v₂ = -v₁ := by linear_combination hv
              subst hv'
              have hneg : Affine.Point.some u₁ (-v₁) h₂ = -(Affine.Point.some u₁ v₁ h₁) := by
                rw [Affine.Point.neg_some]
                simp only [toWeierstrass_negY]
              rw [hneg, add_neg_cancel, ofWeierstrass_neg, edAdd_comm, edAdd_neg_left]
              rfl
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
    simp only [natCast_fpSub, natCast_fpMul, natCast_fpAdd, hX₁, hY₁, hX₂, hY₂, a, z]
    ring
  have hH : (((fpAdd (fpMul (fpAdd E₁.Y E₁.X) (fpAdd E₂.Y E₂.X))
      (fpMul (fpSub E₁.Y E₁.X) (fpSub E₂.Y E₂.X)) : ℕ) : Fp25519)) = 2 * b * z := by
    simp only [natCast_fpSub, natCast_fpMul, natCast_fpAdd, hX₁, hY₁, hX₂, hY₂, b, z]
    ring
  have hF : (((fpSub (fpMul (fpMul E₁.Z 2) E₂.Z)
      (fpMul (fpMul (fpMul E₁.T 2) d25519Nat) E₂.T) : ℕ) : Fp25519)) = 2 * (1 - c) * z := by
    simp only [natCast_fpSub, natCast_fpMul, Nat.cast_ofNat, hT₁, hT₂, d25519, c, z]
    ring
  have hG : (((fpAdd (fpMul (fpMul E₁.Z 2) E₂.Z)
      (fpMul (fpMul (fpMul E₁.T 2) d25519Nat) E₂.T) : ℕ) : Fp25519)) = 2 * (1 + c) * z := by
    simp only [natCast_fpAdd, natCast_fpMul, Nat.cast_ofNat, hT₁, hT₂, d25519, c, z]
    ring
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
  · rw [div_mul_eq_mul_div, eq_div_iff hden.1]
    ring
  · rw [div_mul_eq_mul_div, eq_div_iff hden.2]
    ring
  · rw [div_mul_div_comm, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hden.1 hden.2)]
    ring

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
    · subst hk0
      simpa using hacc
    · have hkdiv : k / 2 < 2 ^ f := by
        rw [Nat.pow_succ] at hk
        omega
      have hres := ih (k / 2) (extAdd acc cur) (extAdd cur cur) (A + Q) (Q + Q) hkdiv
        (extAdd_represents hacc hcur) (extAdd_represents hcur hcur)
      have hsmul : A + Q + (k / 2) • (Q + Q) = A + k • Q := by
        rw [← two_nsmul, ← mul_nsmul', add_assoc]
        conv_lhs =>
          arg 2
          arg 1
          rw [← one_nsmul Q]
        rw [← add_nsmul, show 1 + k / 2 * 2 = k by omega]
      rwa [hsmul] at hres
    · have hkdiv : k / 2 < 2 ^ f := by
        rw [Nat.pow_succ] at hk
        omega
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

end Cslib.Crypto.Ed25519
