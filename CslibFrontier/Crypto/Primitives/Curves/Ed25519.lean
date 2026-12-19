/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Curves.Ed25519.Group
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Hasse
import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ed25519 subgroup order, canonical codec, and digital signature scheme

This module builds on `CslibFrontier.Crypto.Primitives.Curves.Ed25519.Group` to formalize the
prime-order subgroup `Ed25519Subgroup` of order `ell25519`, the full curve order `8 * ell25519`
via Hasse's bound (`natCard_ed25519Point`), unconditional X25519 Diffie–Hellman commutativity
(`x25519_dh_comm`), RFC 8032 canonical 32-byte point encoding/decoding (`encodePoint`,
`decodePoint`, `decodePoint_encodePoint`, `encodePoint_of_decodePoint_eq_some`), and RFC 8032
Ed25519 `keygen`, `sign`, and cofactored `verify` with honest verification correctness
(`verify_sign`).

## Main definitions

* `Cslib.Crypto.Ed25519.ell25519`, `Cslib.Crypto.Ed25519.basePoint`,
  `Cslib.Crypto.Ed25519.Ed25519Subgroup`: prime subgroup order, canonical base point, and cyclic
  subgroup.
* `Cslib.Crypto.Ed25519.encodePoint`, `Cslib.Crypto.Ed25519.decodePoint`: RFC 8032 Section 5.1.2–3
  canonical 32-byte point encoding and decoding.
* `Cslib.Crypto.Ed25519.keygen`, `Cslib.Crypto.Ed25519.sign`, `Cslib.Crypto.Ed25519.verify`:
  RFC 8032 Sections 5.1.5–5.1.7 Ed25519 key generation, signing, and cofactored verification.

## Main results

* `Cslib.Crypto.Ed25519.ell25519_prime`, `Cslib.Crypto.Ed25519.ell25519_smul_basePoint`,
  `Cslib.Crypto.Ed25519.natCard_ed25519Subgroup`, `Cslib.Crypto.Ed25519.natCard_ed25519Point`:
  Pratt-certified subgroup primality and exact curve order `8 * ell25519`.
* `Cslib.Crypto.Ed25519.x25519_dh_comm`: unconditional RFC 7748 X25519 DH commutativity.
* `Cslib.Crypto.Ed25519.decodePoint_encodePoint`,
  `Cslib.Crypto.Ed25519.encodePoint_of_decodePoint_eq_some`: round-trip and canonicality laws for
  RFC 8032 point compression.
* `Cslib.Crypto.Ed25519.verify_sign`: honest Ed25519 signature verification correctness.

## References

* [S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032,
  January 2017][JosefssonLiusvaara2017], Sections 3 and 5.1.
* [A. Langley, M. Hamburg and S. Turner, *Elliptic Curves for Security*, RFC 7748,
  January 2016][LangleyHamburgTurner2016], Sections 4.1 and 6.1.
-/

public section

namespace Cslib.Crypto.Ed25519

open Cslib.Crypto Cslib.Crypto.Curve25519 WeierstrassCurve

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
    field_simp [h5]
    ring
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
      rw [ringChar_fp25519]
      decide)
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
  rw [hk, hk2]
  ring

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
      have hv : v = 0 :=
        sq_eq_zero_iff.mp (by rw [(toWeierstrass_equation_iff 0 v).mp hns.1]; ring)
      subst hv
      have h2zero : (2 * k) • Curve25519.basePointWeierstrass = 0 := by
        rw [mul_nsmul', hsmul, two_nsmul]
        exact Affine.Point.add_of_Y_eq rfl (by rw [toWeierstrass_negY]; ring)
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
      simp only [v7, hv3_cast, natCast_fpMul]
      ring
    have hexp : 2 * decodeExp + 1 = e4 := by decide
    simp only [vx2, xCand, natCast_fpMul, natCast_fpSq, natCast_fpPow, hv3_cast, hv7_cast]
    calc (v : Fp25519) * ((u : Fp25519) * (v : Fp25519) ^ 3 *
            ((u : Fp25519) * (v : Fp25519) ^ 7) ^ decodeExp) ^ 2
        = (u : Fp25519) * (((u : Fp25519) * (v : Fp25519) ^ 7) ^ (2 * decodeExp + 1)) := by
            conv_rhs => rw [pow_succ, pow_mul]
            ring
      _ = (u : Fp25519) * ((u : Fp25519) * (v : Fp25519) ^ 7) ^ e4 := by rw [hexp]
  have huv7 : (u : Fp25519) * (v : Fp25519) ^ 7 = ((v : Fp25519) ^ 4 * P.x) ^ 2 := by
    rw [hu_cast, hv_cast, ← heq]
    ring
  unfold decodePoint
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdec_n, hdiv, hmod,
    not_le.mpr hy_lt, ↓reduceDIte]
  by_cases hPx0 : P.x = 0
  · have hu0 : u = 0 := by
      have huc : (u : Fp25519) = 0 := by
        rw [hu_cast, ← heq, hPx0]
        ring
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
      · apply congrArg some
        ext
        · change ((if xCand % 2 != P.x.val % 2 then fpSub 0 xCand else xCand : ℕ) : Fp25519) = P.x
          simp only [hxCand0, hPx0, ZMod.val_zero, Nat.zero_mod, bne_self_eq_false,
            Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]
        · exact ZMod.natCast_zmod_val P.y
    · rename_i hne
      exact absurd hvx2_u hne
  · have hroot_finish : ∀ (xR : ℕ), xR < p25519 →
        (v : Fp25519) * (xR : Fp25519) ^ 2 = (u : Fp25519) →
        xR ≠ 0 ∧
          ((if xR % 2 != P.x.val % 2 then fpSub 0 xR else xR : ℕ) : Fp25519) = P.x := by
      intro xR hxR_lt hvx_u
      have hxR_sq : (xR : Fp25519) ^ 2 = P.x ^ 2 := by
        have hvx : (v : Fp25519) * (xR : Fp25519) ^ 2 = (v : Fp25519) * P.x ^ 2 := by
          rw [hvx_u, hu_cast, hv_cast, heq]
        exact mul_left_cancel₀ (hv_cast ▸ hv_ne) hvx
      have hxR_pm : (xR : Fp25519) = P.x ∨ (xR : Fp25519) = -P.x := by
        have hfac : ((xR : Fp25519) - P.x) * ((xR : Fp25519) + P.x) = 0 := by
          linear_combination hxR_sq
        rcases mul_eq_zero.mp hfac with h | h
        · left
          linear_combination h
        · right
          linear_combination h
      have hxR_val : (xR : Fp25519).val = xR := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxR_lt]
      refine ⟨fun h0 => ?_, ?_⟩
      · rcases hxR_pm with h | h
        · exact hPx0 (by simpa only [h0, Nat.cast_zero] using h.symm)
        · exact hPx0 (by simpa only [h0, Nat.cast_zero, eq_neg_iff_add_eq_zero, zero_add] using h)
      · rcases hxR_pm with h | h
        · have hval_eq : xR = P.x.val := by rw [← hxR_val, h]
          subst hval_eq
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ZMod.natCast_zmod_val]
        · have hval_eq : xR = (-P.x).val := by rw [← hxR_val, h]
          rw [hval_eq, neg_val_parity hPx0]
          have hne_par : (1 - P.x.val % 2 != P.x.val % 2) = true := bne_iff_ne.mpr (by omega)
          simp only [hne_par, ↓reduceIte, natCast_fpSub, Nat.cast_zero, zero_sub, ← hval_eq, h,
            neg_neg]
    have hw_ne : (v : Fp25519) ^ 4 * P.x ≠ 0 := mul_ne_zero (pow_ne_zero 4 (hv_cast ▸ hv_ne)) hPx0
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
      · left
        linear_combination h
      · right
        linear_combination h
    rw [huv7, hpow2] at hvx2_cast
    rcases hroot with h1 | hm1
    · rw [h1, mul_one] at hvx2_cast
      have hvx2_u : vx2 = u := by
        have := (natCast_fp25519_eq_iff vx2 u).mp hvx2_cast
        rwa [Nat.mod_eq_of_lt (fpMul_lt _ _), Nat.mod_eq_of_lt (fpSub_lt _ _)] at this
      have hvx_u : (v : Fp25519) * (xCand : Fp25519) ^ 2 = (u : Fp25519) := by
        simpa only [vx2, natCast_fpMul, natCast_fpSq] using hvx2_cast
      obtain ⟨hxCand_ne, hsel⟩ := hroot_finish xCand (fpMul_lt _ _) hvx_u
      split
      · split
        · rename_i hbad
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
          exact absurd hbad.1 hxCand_ne
        · apply congrArg some
          exact Ed25519Point.ext hsel (ZMod.natCast_zmod_val P.y)
      · rename_i hne
        exact absurd hvx2_u hne
    · rw [hm1, mul_neg_one] at hvx2_cast
      have hvx2_nu : vx2 = fpSub 0 u := by
        have hcast : (vx2 : Fp25519) = ((fpSub 0 u : ℕ) : Fp25519) := by
          simpa only [natCast_fpSub, Nat.cast_zero, zero_sub] using hvx2_cast
        have := (natCast_fp25519_eq_iff vx2 (fpSub 0 u)).mp hcast
        rwa [Nat.mod_eq_of_lt (fpMul_lt _ _), Nat.mod_eq_of_lt (fpSub_lt _ _)] at this
      have hvx2_ne_u : vx2 ≠ u := by
        intro hEq
        have huc : (u : Fp25519) = -(u : Fp25519) := by rw [← hvx2_cast, hEq]
        have hu0 : (u : Fp25519) = 0 :=
          (mul_eq_zero.mp (by linear_combination huc : (2 : Fp25519) * u = 0)).resolve_left
            two_ne_zero_fp25519
        rw [hu_cast, ← heq] at hu0
        exact hPx0 (sq_eq_zero_iff.mp ((mul_eq_zero.mp hu0).resolve_left hv_ne))
      set xRot := fpMul xCand sqrtMinusOneNat
      have hvx_u : (v : Fp25519) * (xRot : Fp25519) ^ 2 = (u : Fp25519) := by
        have h1 : ((vx2 : ℕ) : Fp25519) = (v : Fp25519) * (xCand : Fp25519) ^ 2 := by
          simp only [vx2, natCast_fpMul, natCast_fpSq]
        have hsq_i : (sqrtMinusOneNat : Fp25519) ^ 2 = -1 := sqrtMinusOne_sq
        simp only [xRot, natCast_fpMul, mul_pow]
        linear_combination (v : Fp25519) * (xCand : Fp25519) ^ 2 * hsq_i + h1 - hvx2_cast
      obtain ⟨hxRot_ne, hsel⟩ := hroot_finish xRot (fpMul_lt _ _) hvx_u
      split
      · rename_i heq1
        exact absurd heq1 hvx2_ne_u
      · split
        · rename_i hbad
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
          exact absurd hbad.1 hxRot_ne
        · apply congrArg some
          exact Ed25519Point.ext hsel (ZMod.natCast_zmod_val P.y)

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
          intro h0
          subst h0
          have hs1 : decodeLittleEndian bs / 2 ^ 255 = 1 := by
            simp only [Nat.zero_mod, bne_iff_ne, ne_eq] at hpar
            omega
          exact hnotneg ⟨rfl, hs1⟩
        have hlt_sub : p25519 - xR < p25519 := by omega
        rw [fpSub_zero_val hxR_lt hne0, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_sub]
        have hodd : p25519 % 2 = 1 := p25519_odd
        have hne_par : xR % 2 ≠ decodeLittleEndian bs / 2 ^ 255 := by
          simpa only [bne_iff_ne, ne_eq] using hpar
        omega
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxR_lt]
        simp only [bne_iff_ne, ne_eq, not_not] at hpar
        exact hpar
    have hrecomb : decodeLittleEndian bs % 2 ^ 255 +
        (decodeLittleEndian bs / 2 ^ 255) * 2 ^ 255 = decodeLittleEndian bs := by
      have := Nat.div_add_mod (decodeLittleEndian bs) (2 ^ 255)
      linarith
    rw [encodePoint, heq_x, heq_y, hy_val, hx_par, hrecomb, ← hlen,
      encodeLittleEndian_decodeLittleEndian]
  unfold decodePoint at h
  split at h
  · cases h
  · rename_i hlen
    simp only [bne_iff_ne, ne_eq, not_not] at hlen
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
  rw [hAx, hAy]
  rfl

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
          congr 2
          ring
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
