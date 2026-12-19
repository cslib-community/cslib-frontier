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
public import CslibFrontier.Crypto.Computational.Pairing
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
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import CslibFrontier.Tactic.RealizePPT
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# BLS12-381 Pairing-Friendly Elliptic Curves (`G₁` and `G₂`)

Canonical formalization of the BLS12-381 curve family (from the Barreto–Lynn–Scott construction
[BarretoLynnScott2002] with seed `z = -0xd201000000010000`, as standardized in
[FazHernandezScottSullivanWahbyWood2023], Section 8.8):

* 381-bit base prime `bls12P` (`bls12P ≡ 3 (mod 4)`) and 255-bit scalar subgroup prime `bls12R`,
  both proved prime in the kernel via `Cslib.Pratt.prime_of_certifies` and `decide +kernel`
  (zero `native_decide`, zero extra axioms), together with the standard cofactors `bls12H1` and
  `bls12H2`.
* Base field `Fp381 := ZMod bls12P` and explicit quadratic extension `Fp2` representing
  `𝔽_p[u] / (u² + 1)` with a full `Field Fp2` instance (using `bls12P ≡ 3 (mod 4)` so `-1` is
  a non-square in `Fp381`).
* Curves `E1 : y² = x³ + 4` over `Fp381` and sextic twist `E2 : y² = x³ + 4(1 + u)` over `Fp2`
  as Mathlib `WeierstrassCurve`s, both proved nonsingular (`IsElliptic`).
* Standard generators `G1` on `E1` and `G2` on `E2`, proved on-curve, nonzero, and of exact prime
  order `bls12R` (`bls12R • G1 = 0`, `bls12R • G2 = 0`) via executable arithmetic proved
  equivalent to Mathlib's `WeierstrassCurve.Affine.Point` group laws.
* Subgroup predicates (`InG1Subgroup`, `InG2Subgroup`), cyclic prime-order subgroups `G1Subgroup`
  and `G2Subgroup`, `bls12G1GroupFamily : Cslib.Crypto.PrimeOrderGroupFamily`,
  `bls12G2Companion : bls12G1GroupFamily.Companion`, and the pairing-family constructor
  `bls12PairingGroupFamilyOfTarget`.

**Scope note:** This module constructs the concrete prime-order source groups `G₁` and `G₂` on
BLS12-381 with kernel-verified base/scalar primality and generator orders, and exposes
`bls12PairingGroupFamilyOfTarget` to package them into `Cslib.Crypto.PairingGroupFamily` given an
abstract target companion `GT` and polynomial-time bilinear pairing map. Concrete `𝔽_{p¹²}` tower
arithmetic and optimal Ate pairing evaluation are left to future work.

## Main definitions

* `Cslib.Crypto.BLS12381.bls12Z`, `bls12P`, `bls12R`, `bls12H1`, `bls12H2`: BLS12-381 domain
  parameters and cofactors.
* `Cslib.Crypto.BLS12381.Fp381`, `Fp2`: base field and quadratic extension `𝔽_p[u]/(u²+1)`.
* `Cslib.Crypto.BLS12381.E1`, `E2`, `G1`, `G2`: curves and standard prime-order generators.
* `Cslib.Crypto.BLS12381.G1AffineNat`, `rawAdd1`, `rawDouble1`, `rawSmul1`, `G2AffineNat`,
  `rawAdd2`, `rawDouble2`, `rawSmul2`: executable `E1` and `E2` arithmetic.
* `Cslib.Crypto.BLS12381.InG1Subgroup`, `InG2Subgroup`, `G1Subgroup`, `G2Subgroup`,
  `bls12G1GroupFamily`, `bls12G2Companion`, `bls12PairingGroupFamilyOfTarget`: subgroup and
  pairing-group interfaces.

## Main results

* `Cslib.Crypto.BLS12381.bls12P_prime`, `bls12R_prime`: kernel-checked Pratt primality proofs.
* `Cslib.Crypto.BLS12381.neg_one_not_square`, `Fp2.norm_eq_zero_iff`: non-square `-1` and
  field structure on `Fp2`.
* `Cslib.Crypto.BLS12381.E1_Δ_ne_zero`, `E2_Δ_ne_zero`: `IsElliptic` proofs for `E1` and `E2`.
* `Cslib.Crypto.BLS12381.rawAdd1_toRaw1`, `rawSmul1_toRaw1`, `rawAdd2_toRaw2`, `rawSmul2_toRaw2`:
  agreement with Mathlib's `WeierstrassCurve.Affine.Point` group laws.
* `Cslib.Crypto.BLS12381.bls12R_smul_G1`, `bls12R_smul_G2`, `card_G1Subgroup`,
  `card_G2Subgroup`: exact prime order `bls12R` of `G1` and `G2`.

## References

* [P. S. L. M. Barreto, B. Lynn, and M. Scott, *Constructing Elliptic Curves with Prescribed
  Embedding Degrees*, SCN 2002][BarretoLynnScott2002], pp. 257–267.
* [A. Faz-Hernandez, S. Scott, N. Sullivan, R. S. Wahby, and C. A. Wood,
  *Hashing to Elliptic Curves*, RFC 9380, August 2023][FazHernandezScottSullivanWahbyWood2023],
  Section 8.8.
-/

public section

namespace Cslib.Crypto.BLS12381

open Cslib.Crypto Turing.MultiTapeTM

/-! ### Domain parameters, cofactors, and kernel-checked Pratt primality -/

/-- BLS12-381 seed parameter `z = -0xd201000000010000`. -/
@[expose] def bls12Z : ℤ := -0xd201000000010000

/-- BLS12-381 381-bit base field prime `p` ([FazHernandezScottSullivanWahbyWood2023], Sec. 8.8). -/
@[expose] def bls12P : ℕ :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

/-- BLS12-381 255-bit prime subgroup order `r`. -/
@[expose] def bls12R : ℕ :=
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-- BLS12-381 `G₁` cofactor `h₁ = (z - 1)² / 3`. -/
@[expose] def bls12H1 : ℕ :=
  0x396c8c005555e1568c00aaab0000aaab

/-- BLS12-381 `G₂` cofactor `h₂`. -/
@[expose] def bls12H2 : ℕ :=
  0x5d543a95414e7f1091d50792876a202cd91de4547085abaa68a205b2e5a7ddf * 2 ^ 256 +
    0xa628f1cb4d9e82ef21537e293a6691ae1616ec6e786f0c70cf1c38e31c7238e5

/-- `bls12P ≡ 3 (mod 4)`, so `-1` is a non-square in `Fp381`. -/
theorem bls12P_mod_four : bls12P % 4 = 3 := by decide

/-- BLS polynomial parametrization for `r = z⁴ - z² + 1`. -/
theorem bls12R_eq_poly : (bls12R : ℤ) = bls12Z ^ 4 - bls12Z ^ 2 + 1 := by
  decide +kernel

/-- BLS polynomial parametrization for `p = (z - 1)² * r / 3 + z`. -/
theorem bls12P_eq_poly :
    3 * ((bls12P : ℤ) - bls12Z) = (bls12Z - 1) ^ 2 * (bls12R : ℤ) := by
  decide +kernel

/-- Cofactor relation `3 * h₁ = (z - 1)²` and `#E₁(𝔽_p) = p + 1 - (z + 1) = h₁ * r`. -/
theorem bls12H1_mul_r : ((bls12P : ℤ) - bls12Z) = (bls12H1 : ℤ) * (bls12R : ℤ) := by
  decide +kernel

/-- Cofactor polynomial relation for `h₂`. -/
theorem bls12H2_eq_poly :
    9 * (bls12H2 : ℤ) =
      bls12Z ^ 8 - 4 * bls12Z ^ 7 + 5 * bls12Z ^ 6 - 4 * bls12Z ^ 4 +
        6 * bls12Z ^ 3 - 4 * bls12Z ^ 2 - 4 * bls12Z + 13 := by
  decide +kernel

private def bls12PrattCert : List Cslib.Pratt.Step :=
  [ ⟨2, 1, []⟩
  , ⟨3, 2, [2]⟩
  , ⟨5, 2, [2, 2]⟩
  , ⟨11, 2, [2, 5]⟩
  , ⟨23, 5, [2, 11]⟩
  , ⟨47, 5, [2, 23]⟩
  , ⟨13, 2, [2, 2, 3]⟩
  , ⟨53, 2, [2, 2, 13]⟩
  , ⟨10177, 7, [2, 2, 2, 2, 2, 2, 3, 53]⟩
  , ⟨17, 3, [2, 2, 2, 2]⟩
  , ⟨47737, 5, [2, 2, 2, 3, 3, 3, 13, 17]⟩
  , ⟨859267, 2, [2, 3, 3, 47737]⟩
  , ⟨7, 3, [2, 3]⟩
  , ⟨43, 3, [2, 3, 7]⟩
  , ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩
  , ⟨449, 3, [2, 2, 2, 2, 2, 2, 7]⟩
  , ⟨609743, 5, [2, 7, 97, 449]⟩
  , ⟨52437899, 2, [2, 43, 609743]⟩
  , ⟨89, 3, [2, 2, 2, 11]⟩
  , ⟨941, 2, [2, 2, 5, 47]⟩
  , ⟨947, 2, [2, 11, 43]⟩
  , ⟨7577, 3, [2, 2, 2, 947]⟩
  , ⟨67, 2, [2, 3, 11]⟩
  , ⟨181, 2, [2, 2, 3, 3, 5]⟩
  , ⟨1087, 3, [2, 3, 181]⟩
  , ⟨4349, 2, [2, 2, 1087]⟩
  , ⟨582767, 5, [2, 67, 4349]⟩
  , ⟨9272813673901, 2, [2, 2, 3, 5, 5, 7, 7577, 582767]⟩
  , ⟨1928745244171409, 3, [2, 2, 2, 2, 13, 9272813673901]⟩
  , ⟨7259797099061183477, 2, [2, 2, 941, 1928745244171409]⟩
  , ⟨2584487767265781317813, 2, [2, 2, 89, 7259797099061183477]⟩
  , ⟨19, 2, [2, 3, 3]⟩
  , ⟨191, 19, [2, 5, 19]⟩
  , ⟨1686913, 10, [2, 2, 2, 2, 2, 2, 2, 3, 23, 191]⟩
  , ⟨475709467, 2, [2, 3, 47, 1686913]⟩
  , ⟨31, 3, [2, 3, 5]⟩
  , ⟨29, 2, [2, 2, 7]⟩
  , ⟨233, 3, [2, 2, 2, 29]⟩
  , ⟨467, 2, [2, 233]⟩
  , ⟨137, 3, [2, 2, 2, 17]⟩
  , ⟨2741, 2, [2, 2, 5, 137]⟩
  , ⟨16447, 3, [2, 3, 2741]⟩
  , ⟨409, 21, [2, 2, 2, 3, 17]⟩
  , ⟨1453, 2, [2, 2, 3, 11, 11]⟩
  , ⟨43591, 11, [2, 3, 5, 1453]⟩
  , ⟨927093389, 3, [2, 2, 13, 409, 43591]⟩
  , ⟨64881703735777, 5, [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 927093389]⟩
  , ⟨92691255082156974996979, 3, [2, 3, 31, 467, 16447, 64881703735777]⟩
  , ⟨281, 3, [2, 2, 2, 5, 7]⟩
  , ⟨3373, 5, [2, 2, 3, 281]⟩
  , ⟨151, 6, [2, 3, 5, 5]⟩
  , ⟨8101, 6, [2, 2, 3, 3, 3, 3, 5, 5]⟩
  , ⟨51376543, 3, [2, 3, 7, 151, 8101]⟩
  , ⟨43670061551, 7, [2, 5, 5, 17, 51376543]⟩
  , ⟨113, 3, [2, 2, 2, 2, 7]⟩
  , ⟨41, 6, [2, 2, 2, 5]⟩
  , ⟨1151, 17, [2, 5, 5, 23]⟩
  , ⟨755057, 3, [2, 2, 2, 2, 41, 1151]⟩
  , ⟨1327, 3, [2, 3, 13, 17]⟩
  , ⟨421987, 2, [2, 3, 53, 1327]⟩
  , ⟨13090036741, 10, [2, 2, 3, 5, 11, 47, 421987]⟩
  , ⟨3819663927398918131021, 6, [2, 2, 3, 3, 5, 19, 113, 755057, 13090036741]⟩
  , ⟨1125266252156850182658904441386709967, 5,
      [2, 3373, 43670061551, 3819663927398918131021]⟩
  , ⟨15778400344354997994418419698270088123916926905054652752758194827714659, 2,
      [2, 3, 53, 475709467, 92691255082156974996979,
        1125266252156850182658904441386709967]⟩
  , ⟨bls12P, 2,
      [2, 3, 3, 11, 23, 47, 10177, 859267, 52437899, 2584487767265781317813,
        15778400344354997994418419698270088123916926905054652752758194827714659]⟩
  , ⟨523, 2, [2, 3, 3, 29]⟩
  , ⟨20921, 3, [2, 2, 2, 5, 523]⟩
  , ⟨125527, 5, [2, 3, 20921]⟩
  , ⟨73, 5, [2, 2, 2, 3, 3]⟩
  , ⟨1607, 5, [2, 11, 73]⟩
  , ⟨906349, 2, [2, 2, 3, 47, 1607]⟩
  , ⟨79, 3, [2, 3, 13]⟩
  , ⟨2508409, 11, [2, 2, 2, 3, 3, 3, 3, 7, 7, 79]⟩
  , ⟨18329, 3, [2, 2, 2, 29, 79]⟩
  , ⟨2529403, 2, [2, 3, 23, 18329]⟩
  , ⟨179, 2, [2, 89]⟩
  , ⟨359, 7, [2, 179]⟩
  , ⟨110573, 3, [2, 2, 7, 11, 359]⟩
  , ⟨2653753, 5, [2, 2, 2, 3, 110573]⟩
  , ⟨63690073, 7, [2, 2, 2, 3, 2653753]⟩
  , ⟨254760293, 2, [2, 2, 63690073]⟩
  , ⟨bls12R, 7,
      [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
        2, 2, 3, 11, 19, 10177, 125527, 859267, 906349, 906349, 2508409, 2529403, 52437899,
        254760293, 254760293]⟩ ]

private theorem bls12PrattCert_valid : Cslib.Pratt.check bls12PrattCert = true := by
  decide +kernel

/-- The BLS12-381 base field modulus `bls12P` is prime (certified via `Cslib.Pratt`). -/
theorem bls12P_prime : Nat.Prime bls12P :=
  Cslib.Pratt.prime_of_certifies (cert := bls12PrattCert) (by
    simp only [Cslib.Pratt.Certifies, bls12PrattCert_valid, Bool.true_and]
    decide)

/-- The BLS12-381 prime subgroup order `bls12R` is prime (certified via `Cslib.Pratt`). -/
theorem bls12R_prime : Nat.Prime bls12R :=
  Cslib.Pratt.prime_of_certifies (cert := bls12PrattCert) (by
    simp only [Cslib.Pratt.Certifies, bls12PrattCert_valid, Bool.true_and]
    decide)

instance : Fact bls12P.Prime := ⟨bls12P_prime⟩
instance : Fact bls12R.Prime := ⟨bls12R_prime⟩
instance : NeZero bls12P := ⟨bls12P_prime.ne_zero⟩
instance : NeZero bls12R := ⟨bls12R_prime.ne_zero⟩

/-! ### Base field `Fp381` and quadratic extension `Fp2 = 𝔽_p[u]/(u² + 1)` -/

/-- The BLS12-381 381-bit prime base field `𝔽_{bls12P}`. -/
abbrev Fp381 := ZMod bls12P

/-- `-1` is not a square in `Fp381` because `bls12P ≡ 3 (mod 4)`. -/
theorem neg_one_not_square : ¬ IsSquare (-1 : Fp381) := by
  rw [ZMod.exists_sq_eq_neg_one_iff]
  simp [bls12P_mod_four]

/-- Over `Fp381`, `a² + b² = 0` holds if and only if `a = 0 ∧ b = 0`. -/
theorem sq_add_sq_eq_zero_iff (a b : Fp381) : a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    by_cases hb : b = 0
    · subst hb
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        sq_eq_zero_iff] at h
      exact ⟨h, rfl⟩
    · exfalso
      apply neg_one_not_square
      refine ⟨a / b, ?_⟩
      rw [← pow_two, div_pow]
      field_simp [hb]
      linear_combination -h
  · rintro ⟨rfl, rfl⟩
    simp

/-- Element `c0 + c1 * u` of the quadratic extension `𝔽_{p²} = 𝔽_p[u] / (u² + 1)`. -/
@[ext] structure Fp2 where
  /-- Constant coefficient (`1`-coordinate). -/
  c0 : Fp381
  /-- Imaginary coefficient (`u`-coordinate, where `u² = -1`). -/
  c1 : Fp381

instance : DecidableEq Fp2
  | ⟨a₀, a₁⟩, ⟨b₀, b₁⟩ =>
    if h0 : a₀ = b₀ then
      if h1 : a₁ = b₁ then isTrue (by subst h0; subst h1; rfl)
      else isFalse fun h => h1 (congrArg Fp2.c1 h)
    else isFalse fun h => h0 (congrArg Fp2.c0 h)

namespace Fp2

/-- The quadratic norm `N(c0 + c1 * u) = c0² + c1²` in `Fp381`. -/
@[expose] def norm (z : Fp2) : Fp381 := z.c0 ^ 2 + z.c1 ^ 2

/-- The imaginary generator `u` satisfying `u² = -1`. -/
@[expose] def u : Fp2 := ⟨0, 1⟩

instance : Zero Fp2 := ⟨⟨0, 0⟩⟩
instance : One Fp2 := ⟨⟨1, 0⟩⟩
instance : Add Fp2 := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1⟩⟩
instance : Neg Fp2 := ⟨fun x => ⟨-x.c0, -x.c1⟩⟩
instance : Sub Fp2 := ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1⟩⟩
instance : Mul Fp2 :=
  ⟨fun x y => ⟨x.c0 * y.c0 - x.c1 * y.c1, x.c0 * y.c1 + x.c1 * y.c0⟩⟩
instance : Inv Fp2 :=
  ⟨fun x => ⟨x.c0 * x.norm⁻¹, -(x.c1 * x.norm⁻¹)⟩⟩
instance : NatCast Fp2 := ⟨fun n => ⟨(n : Fp381), 0⟩⟩
instance : IntCast Fp2 := ⟨fun n => ⟨(n : Fp381), 0⟩⟩

@[simp, scoped grind =] theorem zero_c0 : (0 : Fp2).c0 = 0 := rfl
@[simp, scoped grind =] theorem zero_c1 : (0 : Fp2).c1 = 0 := rfl
@[simp, scoped grind =] theorem one_c0 : (1 : Fp2).c0 = 1 := rfl
@[simp, scoped grind =] theorem one_c1 : (1 : Fp2).c1 = 0 := rfl
@[simp, scoped grind =] theorem add_c0 (x y : Fp2) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp, scoped grind =] theorem add_c1 (x y : Fp2) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp, scoped grind =] theorem neg_c0 (x : Fp2) : (-x).c0 = -x.c0 := rfl
@[simp, scoped grind =] theorem neg_c1 (x : Fp2) : (-x).c1 = -x.c1 := rfl
@[simp, scoped grind =] theorem sub_c0 (x y : Fp2) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp, scoped grind =] theorem sub_c1 (x y : Fp2) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp, scoped grind =] theorem mul_c0 (x y : Fp2) :
    (x * y).c0 = x.c0 * y.c0 - x.c1 * y.c1 := rfl
@[simp, scoped grind =] theorem mul_c1 (x y : Fp2) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 := rfl
@[simp, scoped grind =] theorem inv_c0 (x : Fp2) : x⁻¹.c0 = x.c0 * x.norm⁻¹ := rfl
@[simp, scoped grind =] theorem inv_c1 (x : Fp2) : x⁻¹.c1 = -(x.c1 * x.norm⁻¹) := rfl
@[simp, scoped grind =] theorem natCast_c0 (n : ℕ) : (n : Fp2).c0 = (n : Fp381) := rfl
@[simp, scoped grind =] theorem natCast_c1 (n : ℕ) : (n : Fp2).c1 = 0 := rfl
@[simp, scoped grind =] theorem intCast_c0 (n : ℤ) : (n : Fp2).c0 = (n : Fp381) := rfl
@[simp, scoped grind =] theorem intCast_c1 (n : ℤ) : (n : Fp2).c1 = 0 := rfl

/-- `norm z = 0` if and only if `z = 0`. -/
@[simp, scoped grind =] theorem norm_eq_zero_iff (z : Fp2) : z.norm = 0 ↔ z = 0 := by
  rw [norm, sq_add_sq_eq_zero_iff, Fp2.ext_iff]
  rfl

instance : CommRing Fp2 where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

instance : Field Fp2 where
  exists_pair_ne := ⟨0, 1, fun h => by
    have h0 := congrArg c0 h
    simp at h0⟩
  mul_inv_cancel a ha := by
    have hn : a.norm ≠ 0 := fun h0 => ha ((norm_eq_zero_iff a).mp h0)
    ext
    · simp only [mul_c0, inv_c0, inv_c1, one_c0]
      have hcalc : a.c0 * (a.c0 * a.norm⁻¹) - a.c1 * -(a.c1 * a.norm⁻¹) =
          (a.c0 ^ 2 + a.c1 ^ 2) * a.norm⁻¹ := by ring
      rw [hcalc]
      exact mul_inv_cancel₀ hn
    · simp only [mul_c1, inv_c0, inv_c1, one_c1]
      ring
  inv_zero := by
    ext <;> simp [norm]
  nnqsmul := _
  qsmul := _

/-- Real part of a numeral `n ≥ 2` in `Fp2`. -/
@[simp] theorem ofNat_c0 (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Fp2).c0 = ofNat(n) := by
  rw [← Nat.cast_ofNat (R := Fp2), natCast_c0, Nat.cast_ofNat]

/-- Imaginary part of a numeral `n ≥ 2` in `Fp2` is `0`. -/
@[simp] theorem ofNat_c1 (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Fp2).c1 = 0 := by
  rw [← Nat.cast_ofNat (R := Fp2), natCast_c1]

/-- `u² = -1` in `Fp2`. -/
@[simp, scoped grind =] theorem u_sq : u ^ 2 = -1 := by
  rw [sq]
  ext <;> simp [u]

/-- Equivalence between `Fp2` and `Fp381 × Fp381`. -/
@[expose] def equivProd : Fp2 ≃ Fp381 × Fp381 where
  toFun z := (z.c0, z.c1)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Fp2 := Fintype.ofEquiv (Fp381 × Fp381) equivProd.symm

/-- `Fp2` has cardinality `bls12P ^ 2`. -/
theorem card_Fp2 : Nat.card Fp2 = bls12P ^ 2 := by
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_zmod, sq]

end Fp2

/-! ### Curves `E1` over `Fp381` and `E2` over `Fp2`, with generators `G1` and `G2` -/

/-- BLS12-381 curve `E₁ : y² = x³ + 4` over `Fp381`. -/
@[expose] def E1 : WeierstrassCurve Fp381 := ⟨0, 0, 0, 0, 4⟩

/-- Affine model of `E1`. -/
abbrev E1Affine : WeierstrassCurve.Affine Fp381 := E1.toAffine

/-- Additive group of affine points (with infinity) on `E1`. -/
abbrev E1Point : Type := E1Affine.Point

/-- The discriminant of `E1` is `-6912 ≠ 0` in `Fp381`. -/
theorem E1_Δ_ne_zero : E1.Δ ≠ 0 := by
  have hΔ : E1.Δ = -((6912 : ℕ) : Fp381) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, E1]
    norm_num
  rw [hΔ, neg_ne_zero]
  have hmod : 6912 % bls12P ≠ 0 := by decide
  intro h0
  exact hmod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0))

instance : E1.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  exact E1_Δ_ne_zero

/-- Simplified affine curve equation `y² = x³ + 4` for `E1Affine`. -/
@[simp, scoped grind =] theorem E1Affine_equation_iff (x y : Fp381) :
    E1Affine.Equation x y ↔ y ^ 2 = x ^ 3 + 4 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [E1Affine, E1, zero_mul, add_zero]

/-- On `E1Affine`, every curve solution is nonsingular. -/
theorem E1Affine_nonsingular_iff (x y : Fp381) :
    E1Affine.Nonsingular x y ↔ E1Affine.Equation x y :=
  (E1Affine.equation_iff_nonsingular_of_Δ_ne_zero E1_Δ_ne_zero).symm

/-- BLS12-381 sextic twist `E₂ : y² = x³ + 4(1 + u)` over `Fp2`. -/
@[expose] def E2 : WeierstrassCurve Fp2 := ⟨0, 0, 0, 0, ⟨4, 4⟩⟩

/-- Affine model of `E2`. -/
abbrev E2Affine : WeierstrassCurve.Affine Fp2 := E2.toAffine

/-- Additive group of affine points (with infinity) on `E2`. -/
abbrev E2Point : Type := E2Affine.Point

/-- The discriminant of `E2` is `-13824 * u ≠ 0` in `Fp2`. -/
theorem E2_Δ_ne_zero : E2.Δ ≠ 0 := by
  have hΔ : E2.Δ = ⟨0, -((13824 : ℕ) : Fp381)⟩ := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, E2]
    ext
    · simp [pow_two]
    · simp [pow_two]
      norm_num
  rw [hΔ]
  intro h0
  have hc1 := congrArg Fp2.c1 h0
  simp only [Fp2.zero_c1, neg_eq_zero] at hc1
  have hmod : 13824 % bls12P ≠ 0 := by decide
  exact hmod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hc1))

instance : E2.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  exact E2_Δ_ne_zero

/-- Simplified affine curve equation `y² = x³ + 4(1 + u)` for `E2Affine`. -/
@[simp, scoped grind =] theorem E2Affine_equation_iff (x y : Fp2) :
    E2Affine.Equation x y ↔ y ^ 2 = x ^ 3 + ⟨4, 4⟩ := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [E2Affine, E2, zero_mul, add_zero]

/-- On `E2Affine`, every curve solution is nonsingular. -/
theorem E2Affine_nonsingular_iff (x y : Fp2) :
    E2Affine.Nonsingular x y ↔ E2Affine.Equation x y :=
  (E2Affine.equation_iff_nonsingular_of_Δ_ne_zero E2_Δ_ne_zero).symm

/-- Standard BLS12-381 `G₁` generator `x`-coordinate as a natural number. -/
@[expose] def G1xNat : ℕ :=
  0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb

/-- Standard BLS12-381 `G₁` generator `y`-coordinate as a natural number. -/
@[expose] def G1yNat : ℕ :=
  0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1

/-- Standard BLS12-381 `G₁` generator `x`-coordinate in `Fp381`. -/
@[expose] def G1x : Fp381 := (G1xNat : Fp381)

/-- Standard BLS12-381 `G₁` generator `y`-coordinate in `Fp381`. -/
@[expose] def G1y : Fp381 := (G1yNat : Fp381)

/-- The standard `G₁` generator lies on `E1`. -/
theorem G1_equation : E1Affine.Equation G1x G1y := by
  rw [E1Affine_equation_iff, G1x, G1y]
  have hmod : G1yNat ^ 2 % bls12P = (G1xNat ^ 3 + 4) % bls12P := by decide +kernel
  have hcast := (ZMod.natCast_eq_natCast_iff' _ _ bls12P).mpr hmod
  simpa [Nat.cast_add, Nat.cast_pow] using hcast

/-- The standard `G₁` generator is nonsingular on `E1`. -/
theorem G1_nonsingular : E1Affine.Nonsingular G1x G1y :=
  (E1Affine_nonsingular_iff G1x G1y).mpr G1_equation

/-- The standard BLS12-381 generator `G₁` on `E1`. -/
@[expose] def G1 : E1Point := WeierstrassCurve.Affine.Point.some G1x G1y G1_nonsingular

/-- The standard generator `G1` is nonzero. -/
theorem G1_ne_zero : G1 ≠ 0 := by simp [G1]

/-- Standard BLS12-381 `G₂` generator `x.c0` coordinate as a natural number. -/
@[expose] def G2x0Nat : ℕ :=
  0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8

/-- Standard BLS12-381 `G₂` generator `x.c1` coordinate as a natural number. -/
@[expose] def G2x1Nat : ℕ :=
  0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e

/-- Standard BLS12-381 `G₂` generator `y.c0` coordinate as a natural number. -/
@[expose] def G2y0Nat : ℕ :=
  0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801

/-- Standard BLS12-381 `G₂` generator `y.c1` coordinate as a natural number. -/
@[expose] def G2y1Nat : ℕ :=
  0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be

/-- Standard BLS12-381 `G₂` generator `x`-coordinate in `Fp2`. -/
@[expose] def G2x : Fp2 := ⟨(G2x0Nat : Fp381), (G2x1Nat : Fp381)⟩

/-- Standard BLS12-381 `G₂` generator `y`-coordinate in `Fp2`. -/
@[expose] def G2y : Fp2 := ⟨(G2y0Nat : Fp381), (G2y1Nat : Fp381)⟩

/-- The standard `G₂` generator lies on `E2`. -/
theorem G2_equation : E2Affine.Equation G2x G2y := by
  rw [E2Affine_equation_iff, G2x, G2y]
  have hc0 : (G2y0Nat ^ 2 + 3 * G2x0Nat * G2x1Nat ^ 2) % bls12P =
      (G2y1Nat ^ 2 + G2x0Nat ^ 3 + 4) % bls12P := by decide +kernel
  have hc1 : (2 * G2y0Nat * G2y1Nat + G2x1Nat ^ 3) % bls12P =
      (3 * G2x0Nat ^ 2 * G2x1Nat + 4) % bls12P := by decide +kernel
  have h0 := (ZMod.natCast_eq_natCast_iff' _ _ bls12P).mpr hc0
  have h1 := (ZMod.natCast_eq_natCast_iff' _ _ bls12P).mpr hc1
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h0 h1
  ext
  · simp only [pow_two, pow_three, Fp2.mul_c0, Fp2.mul_c1, Fp2.add_c0]
    linear_combination h0
  · simp only [pow_two, pow_three, Fp2.mul_c0, Fp2.mul_c1, Fp2.add_c1]
    linear_combination h1

/-- The standard `G₂` generator is nonsingular on `E2`. -/
theorem G2_nonsingular : E2Affine.Nonsingular G2x G2y :=
  (E2Affine_nonsingular_iff G2x G2y).mpr G2_equation

/-- The standard BLS12-381 generator `G₂` on `E2`. -/
@[expose] def G2 : E2Point := WeierstrassCurve.Affine.Point.some G2x G2y G2_nonsingular

/-- The standard generator `G2` is nonzero. -/
theorem G2_ne_zero : G2 ≠ 0 := by simp [G2]

/-! ### Modular arithmetic helpers in `ℕ` modulo `bls12P` -/

/-- Modular subtraction modulo `bls12P`. -/
@[expose] def modSub (x y : ℕ) : ℕ :=
  (x % bls12P + bls12P - y % bls12P) % bls12P

/-- Modular multiplicative inverse modulo `bls12P` via `Nat.powMod`. -/
@[expose] def modInv (x : ℕ) : ℕ :=
  Nat.powMod (x % bls12P) (bls12P - 2) bls12P

/-- `modSub x y` is strictly below `bls12P`. -/
theorem modSub_lt (x y : ℕ) : modSub x y < bls12P :=
  Nat.mod_lt _ bls12P_prime.pos

scoped grind_pattern modSub_lt => modSub x y

/-- `modSub x y` casts to `(x : Fp381) - (y : Fp381)`. -/
@[simp, scoped grind =] theorem natCast_modSub (x y : ℕ) :
    (modSub x y : Fp381) = (x : Fp381) - (y : Fp381) := by
  have hle : y % bls12P ≤ x % bls12P + bls12P :=
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt y bls12P_prime.pos)) (Nat.le_add_left _ _)
  simp only [modSub, ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- `modInv x` casts to `(x : Fp381)⁻¹` whenever `(x : Fp381) ≠ 0`. -/
theorem natCast_modInv {x : ℕ} (hx : (x : Fp381) ≠ 0) :
    (modInv x : Fp381) = (x : Fp381)⁻¹ := by
  simp only [modInv, Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow]
  exact ZMod.pow_card_sub_two_eq_inv hx

/-! ### Executable `E1` arithmetic and order-`r` proof for `G1` -/

/-- Natural-number affine coordinates `(x, y)` for executable `E1` arithmetic. -/
@[ext] structure G1AffineNat where
  /-- Affine `x`-coordinate (canonical when `< bls12P`). -/
  x : ℕ
  /-- Affine `y`-coordinate (canonical when `< bls12P`). -/
  y : ℕ
  deriving Repr

instance : DecidableEq G1AffineNat
  | ⟨x₁, y₁⟩, ⟨x₂, y₂⟩ =>
    if hx : x₁ = x₂ then
      if hy : y₁ = y₂ then isTrue (by subst hx; subst hy; rfl)
      else isFalse fun h => hy (congrArg G1AffineNat.y h)
    else isFalse fun h => hx (congrArg G1AffineNat.x h)

/-- Encoding and total polynomial-time decoder for `G1AffineNat`. -/
dec_structure encG1AffineNat decG1AffineNat : G1AffineNat where
  x : Decoder.nat, y : Decoder.nat

/-- Bit-string encoding of `Option G1AffineNat`. -/
abbrev encG1Raw : Option G1AffineNat ↪ List Bool := encSilentOption encG1AffineNat

/-- Total polynomial-time decoder inverting `encG1Raw`. -/
abbrev decG1Raw : Decoder encG1Raw := Decoder.option decG1AffineNat

/-- Canonical coordinate bound `< bls12P` for `Option G1AffineNat`. -/
@[expose] def G1RawBounded : Option G1AffineNat → Prop
  | none => True
  | some P => P.x < bls12P ∧ P.y < bls12P

/-- Extract canonical natural-number coordinates from an `E1Point`. -/
@[expose] def toRaw1 : E1Point → Option G1AffineNat
  | 0 => none
  | .some x y _ => some ⟨x.val, y.val⟩

@[simp, scoped grind =] theorem toRaw1_zero : toRaw1 0 = none := rfl

@[simp, scoped grind =] theorem toRaw1_some (x y : Fp381) (h : E1Affine.Nonsingular x y) :
    toRaw1 (.some x y h) = some ⟨x.val, y.val⟩ := rfl

/-- `toRaw1` on `G1` produces `(G1xNat, G1yNat)`. -/
theorem toRaw1_G1 : toRaw1 G1 = some ⟨G1xNat, G1yNat⟩ := by
  have hx : G1xNat < bls12P := by decide
  have hy : G1yNat < bls12P := by decide
  simp [G1, G1x, G1y, ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy]

/-- Distinct points on `E1` have distinct raw coordinates. -/
theorem toRaw1_injective : Function.Injective toRaw1 := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some _ _ _ => simp [toRaw1] at h
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => simp [toRaw1] at h
    | some x₂ y₂ h₂ =>
      simp only [toRaw1_some, Option.some.injEq, G1AffineNat.mk.injEq] at h
      have hx : x₁ = x₂ := ZMod.val_injective bls12P h.1
      have hy : y₁ = y₂ := ZMod.val_injective bls12P h.2
      subst hx; subst hy; rfl

/-- Every point image under `toRaw1` has coordinates strictly below `bls12P`. -/
theorem g1RawBounded_toRaw1 (P : E1Point) : G1RawBounded (toRaw1 P) := by
  cases P with
  | zero => trivial
  | some x y _ => exact ⟨ZMod.val_lt x, ZMod.val_lt y⟩

scoped grind_pattern g1RawBounded_toRaw1 => toRaw1 P

/-- Normalize `Option G1AffineNat` coordinates modulo `bls12P`. -/
@[expose] def rawNorm1 : Option G1AffineNat → Option G1AffineNat
  | none => none
  | some P => some ⟨P.x % bls12P, P.y % bls12P⟩

theorem g1RawBounded_rawNorm1 (P : Option G1AffineNat) : G1RawBounded (rawNorm1 P) := by
  cases P with
  | none => trivial
  | some P => exact ⟨Nat.mod_lt _ bls12P_prime.pos, Nat.mod_lt _ bls12P_prime.pos⟩

scoped grind_pattern g1RawBounded_rawNorm1 => rawNorm1 P

theorem rawNorm1_eq_self {P : Option G1AffineNat} (h : G1RawBounded P) : rawNorm1 P = P := by
  cases P with
  | none => rfl
  | some P =>
    simp only [rawNorm1, Option.some.injEq]
    exact G1AffineNat.ext (Nat.mod_eq_of_lt h.1) (Nat.mod_eq_of_lt h.2)

/-- Compute the affine sum on `E1` from `(x₁, y₁, x₂)` and slope `lam`. -/
@[expose] def rawAdd1FromSlope (x1 y1 x2 lam : ℕ) : Option G1AffineNat :=
  let x3 := modSub (modSub ((lam * lam) % bls12P) x1) x2
  let y3 := modSub ((lam * modSub x1 x3) % bls12P) y1
  some ⟨x3, y3⟩

/-- Tangent slope `3x₁² / (2y₁)` on `E1` modulo `bls12P`. -/
@[expose] def rawDouble1Slope (x1 y1 : ℕ) : ℕ :=
  ((3 * x1 * x1) % bls12P * modInv ((2 * y1) % bls12P)) % bls12P

/-- Secant slope `(y₁ - y₂) / (x₁ - x₂)` on `E1` modulo `bls12P`. -/
@[expose] def rawSecant1Slope (x1 y1 x2 y2 : ℕ) : ℕ :=
  (modSub y1 y2 * modInv (modSub x1 x2)) % bls12P

/-- Executable affine addition of two finite points on `E1`. -/
@[expose] def rawAdd1Affine (P Q : G1AffineNat) : Option G1AffineNat :=
  let x1 := P.x % bls12P
  let y1 := P.y % bls12P
  let x2 := Q.x % bls12P
  let y2 := Q.y % bls12P
  if x1 == x2 then
    if (y1 + y2) % bls12P == 0 then none
    else rawAdd1FromSlope x1 y1 x2 (rawDouble1Slope x1 y1)
  else
    rawAdd1FromSlope x1 y1 x2 (rawSecant1Slope x1 y1 x2 y2)

/-- Executable addition on `Option G1AffineNat` for `E1`. -/
@[expose] def rawAdd1 (P Q : Option G1AffineNat) : Option G1AffineNat :=
  match P, Q with
  | none, Q => rawNorm1 Q
  | P, none => rawNorm1 P
  | some P, some Q => rawAdd1Affine P Q

/-- Executable doubling on `Option G1AffineNat` for `E1`. -/
@[expose] def rawDouble1 (P : Option G1AffineNat) : Option G1AffineNat := rawAdd1 P P

@[simp, scoped grind =] theorem rawAdd1_none_left (Q : Option G1AffineNat) :
    rawAdd1 none Q = rawNorm1 Q := rfl

@[simp, scoped grind =] theorem rawAdd1_none_right (P : Option G1AffineNat) :
    rawAdd1 P none = rawNorm1 P := by cases P <;> rfl

@[simp, scoped grind =] theorem rawDouble1_eq (P : Option G1AffineNat) :
    rawDouble1 P = rawAdd1 P P := rfl

theorem g1RawBounded_rawAdd1 (P Q : Option G1AffineNat) : G1RawBounded (rawAdd1 P Q) := by
  cases P with
  | none => exact g1RawBounded_rawNorm1 Q
  | some P =>
    cases Q with
    | none => exact g1RawBounded_rawNorm1 (some P)
    | some Q =>
      dsimp only [rawAdd1, rawAdd1Affine, rawAdd1FromSlope]
      split_ifs
      · trivial
      · exact ⟨modSub_lt _ _, modSub_lt _ _⟩
      · exact ⟨modSub_lt _ _, modSub_lt _ _⟩

scoped grind_pattern g1RawBounded_rawAdd1 => rawAdd1 P Q

private theorem rawAdd1_coords_match {x₁ y₁ x₂ y₂ : Fp381} {lam : ℕ}
    (hlam : (lam : Fp381) = E1Affine.slope x₁ x₂ y₁ y₂) :
    modSub (modSub ((lam * lam) % bls12P) x₁.val) x₂.val =
      (E1Affine.addX x₁ x₂ (E1Affine.slope x₁ x₂ y₁ y₂)).val ∧
    modSub ((lam * modSub x₁.val
      (modSub (modSub ((lam * lam) % bls12P) x₁.val) x₂.val)) % bls12P) y₁.val =
      (E1Affine.addY x₁ x₂ y₁ (E1Affine.slope x₁ x₂ y₁ y₂)).val := by
  set x3 := modSub (modSub ((lam * lam) % bls12P) x₁.val) x₂.val
  have hx3 : (x3 : Fp381) = E1Affine.addX x₁ x₂ (E1Affine.slope x₁ x₂ y₁ y₂) := by
    simp only [x3, natCast_modSub, ZMod.natCast_mod, Nat.cast_mul, hlam,
      ZMod.natCast_zmod_val, WeierstrassCurve.Affine.addX, E1Affine, E1]
    ring
  have hy3 : (modSub ((lam * modSub x₁.val x3) % bls12P) y₁.val : Fp381) =
      E1Affine.addY x₁ x₂ y₁ (E1Affine.slope x₁ x₂ y₁ y₂) := by
    simp only [natCast_modSub, ZMod.natCast_mod, Nat.cast_mul, hlam, hx3,
      ZMod.natCast_zmod_val, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, E1Affine, E1]
    ring
  exact ⟨by rw [← hx3, ZMod.val_natCast_of_lt (modSub_lt _ _)],
         by rw [← hy3, ZMod.val_natCast_of_lt (modSub_lt _ _)]⟩

/-- `rawAdd1` agrees with Mathlib's `WeierstrassCurve.Affine.Point` addition on `E1`. -/
theorem rawAdd1_toRaw1 (P Q : E1Point) : rawAdd1 (toRaw1 P) (toRaw1 Q) = toRaw1 (P + Q) := by
  cases P with
  | zero =>
    change rawAdd1 none (toRaw1 Q) = toRaw1 (0 + Q)
    rw [rawAdd1_none_left, zero_add]
    exact rawNorm1_eq_self (g1RawBounded_toRaw1 Q)
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change rawAdd1 (toRaw1 (.some x₁ y₁ h₁)) none = toRaw1 (.some x₁ y₁ h₁ + 0)
      rw [rawAdd1_none_right, add_zero]
      exact rawNorm1_eq_self (g1RawBounded_toRaw1 (.some x₁ y₁ h₁))
    | some x₂ y₂ h₂ =>
      have hx₁ : x₁.val % bls12P = x₁.val := Nat.mod_eq_of_lt (ZMod.val_lt x₁)
      have hy₁ : y₁.val % bls12P = y₁.val := Nat.mod_eq_of_lt (ZMod.val_lt y₁)
      have hx₂ : x₂.val % bls12P = x₂.val := Nat.mod_eq_of_lt (ZMod.val_lt x₂)
      have hy₂ : y₂.val % bls12P = y₂.val := Nat.mod_eq_of_lt (ZMod.val_lt y₂)
      have hnegY : E1Affine.negY x₂ y₂ = -y₂ := by
        simp [WeierstrassCurve.Affine.negY, E1Affine, E1]
      have hsum_iff : (y₁.val + y₂.val) % bls12P = 0 ↔ y₁ = -y₂ := by
        rw [eq_neg_iff_add_eq_zero]
        constructor
        · intro h
          have h0 : ((y₁.val + y₂.val : ℕ) : Fp381) = 0 := by
            rw [← ZMod.natCast_mod, h, Nat.cast_zero]
          simpa [Nat.cast_add, ZMod.natCast_zmod_val] using h0
        · intro h
          have h0 : ((y₁.val + y₂.val : ℕ) : Fp381) = 0 := by
            simpa [Nat.cast_add, ZMod.natCast_zmod_val] using h
          exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      by_cases hxeq : x₁ = x₂
      · have hxeq_val : x₁.val = x₂.val := congrArg ZMod.val hxeq
        by_cases hyeq : y₁ = -y₂
        · have hy0 : (y₁.val + y₂.val) % bls12P = 0 := hsum_iff.mpr hyeq
          have hadd0 :
              (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ : E1Point) +
                .some x₂ y₂ h₂ = 0 :=
            WeierstrassCurve.Affine.Point.add_of_Y_eq hxeq (by rwa [hnegY])
          rw [hadd0, toRaw1_zero]
          simp [rawAdd1, rawAdd1Affine, hy₁, hx₂, hy₂, hxeq_val, hy0]
        · have hyne : (y₁.val + y₂.val) % bls12P ≠ 0 := fun h => hyeq (hsum_iff.mp h)
          have hxy : ¬(x₁ = x₂ ∧ y₁ = E1Affine.negY x₂ y₂) := fun h => hyeq (hnegY ▸ h.2)
          rw [WeierstrassCurve.Affine.Point.add_some hxy]
          have hy12 : y₁ = y₂ :=
            WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hxeq (by rwa [hnegY])
          have h2y_ne : ((2 * y₁.val : ℕ) : Fp381) ≠ 0 := by
            intro h0
            have h2y : y₁ + y₁ = 0 := by
              have : (2 : Fp381) * y₁ = 0 := by
                simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using h0
              linear_combination this
            exact hyeq (by rw [← hy12]; exact eq_neg_of_add_eq_zero_left h2y)
          have hslope : E1Affine.slope x₁ x₂ y₁ y₂ = (3 * x₁ ^ 2) / (2 * y₁) := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne hxeq (by rwa [hnegY])]
            simp only [WeierstrassCurve.Affine.negY, E1Affine, E1, zero_mul, mul_zero,
              add_zero, sub_zero, sub_neg_eq_add, two_mul]
          set lam := rawDouble1Slope x₁.val y₁.val
          have hlam : (lam : Fp381) = E1Affine.slope x₁ x₂ y₁ y₂ := by
            have hden_ne : (((2 * y₁.val) % bls12P : ℕ) : Fp381) ≠ 0 := by
              rwa [ZMod.natCast_mod]
            have hinv : (modInv ((2 * y₁.val) % bls12P) : Fp381) = (2 * y₁)⁻¹ := by
              rw [natCast_modInv hden_ne, ZMod.natCast_mod]
              simp [Nat.cast_mul]
            have hnum : (((3 * x₁.val * x₁.val) % bls12P : ℕ) : Fp381) = 3 * x₁ ^ 2 := by
              rw [ZMod.natCast_mod]
              simp only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
              ring
            dsimp only [lam, rawDouble1Slope]
            rw [ZMod.natCast_mod, Nat.cast_mul, hnum, hinv, hslope, div_eq_mul_inv]
          have hcoords := rawAdd1_coords_match hlam
          have hstep :
              rawAdd1 (toRaw1 (.some x₁ y₁ h₁)) (toRaw1 (.some x₂ y₂ h₂)) =
                some ⟨modSub (modSub ((lam * lam) % bls12P) x₁.val) x₂.val,
                  modSub ((lam * modSub x₁.val
                    (modSub (modSub ((lam * lam) % bls12P) x₁.val) x₂.val)) % bls12P)
                    y₁.val⟩ := by
            simp only [toRaw1_some, rawAdd1, rawAdd1Affine, rawAdd1FromSlope, hy₁, hx₂, hy₂,
              beq_iff_eq, hxeq_val, ↓reduceIte, hyne, lam]
          rw [hstep, toRaw1_some, hcoords.2, hcoords.1]
      · have hxne_val : x₁.val ≠ x₂.val := fun h => hxeq (ZMod.val_injective bls12P h)
        have hxy : ¬(x₁ = x₂ ∧ y₁ = E1Affine.negY x₂ y₂) := fun h => hxeq h.1
        rw [WeierstrassCurve.Affine.Point.add_some hxy]
        have hden_ne : (modSub x₁.val x₂.val : Fp381) ≠ 0 := by
          rw [natCast_modSub, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_ne_zero]
          exact hxeq
        set lam := rawSecant1Slope x₁.val y₁.val x₂.val y₂.val
        have hlam : (lam : Fp381) = E1Affine.slope x₁ x₂ y₁ y₂ := by
          dsimp only [lam, rawSecant1Slope]
          rw [ZMod.natCast_mod, Nat.cast_mul, natCast_modInv hden_ne, natCast_modSub,
            natCast_modSub, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val, WeierstrassCurve.Affine.slope_of_X_ne hxeq, div_eq_mul_inv]
        have hcoords := rawAdd1_coords_match hlam
        have hstep :
            rawAdd1 (toRaw1 (.some x₁ y₁ h₁)) (toRaw1 (.some x₂ y₂ h₂)) =
              some ⟨modSub (modSub ((lam * lam) % bls12P) x₁.val) x₂.val,
                modSub ((lam * modSub x₁.val
                  (modSub (modSub ((lam * lam) % bls12P) x₁.val) x₂.val)) % bls12P) y₁.val⟩ := by
          simp only [toRaw1_some, rawAdd1, rawAdd1Affine, rawAdd1FromSlope, hx₁, hy₁, hx₂, hy₂,
            beq_iff_eq, hxne_val, ↓reduceIte, lam]
        rw [hstep, toRaw1_some, hcoords.2, hcoords.1]

/-- `rawDouble1` agrees with point doubling on `E1`. -/
theorem rawDouble1_toRaw1 (P : E1Point) : rawDouble1 (toRaw1 P) = toRaw1 (P + P) :=
  rawAdd1_toRaw1 P P

/-- One MSB-first double-and-add step for `E1`. -/
@[expose] def rawSmul1Step (base acc : Option G1AffineNat) (bit : Bool) : Option G1AffineNat :=
  let dbl := rawAdd1 acc acc
  if bit then rawAdd1 dbl base else dbl

/-- Executable MSB-first scalar multiplication on `Option G1AffineNat`. -/
@[expose] def rawSmul1 (k : ℕ) (P : Option G1AffineNat) : Option G1AffineNat :=
  k.bits.reverse.foldl (rawSmul1Step (rawNorm1 P)) none

@[simp, scoped grind =] theorem rawSmul1_zero (P : Option G1AffineNat) : rawSmul1 0 P = none := rfl

private theorem foldl_rawSmul1Step (P : E1Point) (ws : List Bool) :
    ws.foldl (rawSmul1Step (rawNorm1 (toRaw1 P))) none =
      toRaw1 (Cslib.BitString.binaryValue ws • P) := by
  induction ws using List.reverseRecOn with
  | nil => simp [Cslib.BitString.binaryValue]
  | append_singleton ws b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, rawSmul1Step,
      rawNorm1_eq_self (g1RawBounded_toRaw1 P), rawAdd1_toRaw1,
      Cslib.BitString.binaryValue_snoc]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, add_zero]
      rw [← two_nsmul, ← mul_nsmul']
    | true =>
      simp only [↓reduceIte, Bool.toNat_true, rawAdd1_toRaw1]
      rw [add_nsmul, one_nsmul, mul_nsmul', two_nsmul]

/-- `rawSmul1 k` agrees with `k • P` on `E1`. -/
theorem rawSmul1_toRaw1 (k : ℕ) (P : E1Point) : rawSmul1 k (toRaw1 P) = toRaw1 (k • P) := by
  rw [rawSmul1, foldl_rawSmul1Step, Cslib.BitString.binaryValue_reverse_bits]

/-- Fuel-bounded LSB-first scalar multiplication on `E1` for fast kernel reduction. -/
@[expose] def rawSmul1Aux :
    ℕ → ℕ → Option G1AffineNat → Option G1AffineNat → Option G1AffineNat
  | 0, _, _, acc => acc
  | fuel + 1, k, cur, acc =>
    if k == 0 then acc
    else
      let acc' := if k % 2 == 1 then rawAdd1 acc cur else acc
      rawSmul1Aux fuel (k / 2) (rawAdd1 cur cur) acc'

/-- `rawSmul1Aux` agrees with `acc + k • cur` whenever `k < 2 ^ fuel`. -/
theorem rawSmul1Aux_toRaw1 : ∀ (fuel k : ℕ) (cur acc : E1Point),
    k < 2 ^ fuel → rawSmul1Aux fuel k (toRaw1 cur) (toRaw1 acc) = toRaw1 (acc + k • cur)
  | 0, k, cur, acc, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simp [rawSmul1Aux]
  | fuel + 1, k, cur, acc, hk => by
    unfold rawSmul1Aux
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hkdiv : k / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hk; omega
      have hdivmod : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
      simp only [beq_iff_eq, hk0, ↓reduceIte]
      split_ifs with hodd
      · rw [rawAdd1_toRaw1, rawAdd1_toRaw1,
          rawSmul1Aux_toRaw1 fuel (k / 2) (cur + cur) (acc + cur) hkdiv]
        congr 1
        conv_rhs => rw [hdivmod, hodd]
        rw [add_nsmul, one_nsmul, nsmul_add, mul_nsmul', two_nsmul]
        abel
      · have heven : k % 2 = 0 := by omega
        rw [rawAdd1_toRaw1, rawSmul1Aux_toRaw1 fuel (k / 2) (cur + cur) acc hkdiv]
        congr 1
        conv_rhs => rw [hdivmod, heven]
        rw [add_zero, nsmul_add, mul_nsmul', two_nsmul]

/-- The BLS12-381 `G₁` generator has order dividing `bls12R`: `bls12R • G1 = 0`. -/
theorem bls12R_smul_G1 : bls12R • G1 = 0 := by
  apply toRaw1_injective
  rw [toRaw1_zero]
  have hlt : bls12R < 2 ^ 256 := by decide
  have haux := rawSmul1Aux_toRaw1 256 bls12R G1 0 hlt
  rw [zero_add, toRaw1_zero, toRaw1_G1] at haux
  rw [← haux]
  decide +kernel

/-! ### Executable `Fp2` and `E2` arithmetic and order-`r` proof for `G2` -/

/-- Natural-number representation `(c0, c1)` of an element of `Fp2`. -/
@[ext] structure Fp2Nat where
  /-- Constant coefficient `< bls12P`. -/
  c0 : ℕ
  /-- Imaginary coefficient `< bls12P`. -/
  c1 : ℕ
  deriving Repr

instance : DecidableEq Fp2Nat
  | ⟨a₀, a₁⟩, ⟨b₀, b₁⟩ =>
    if h0 : a₀ = b₀ then
      if h1 : a₁ = b₁ then isTrue (by subst h0; subst h1; rfl)
      else isFalse fun h => h1 (congrArg Fp2Nat.c1 h)
    else isFalse fun h => h0 (congrArg Fp2Nat.c0 h)

/-- Encoding and total polynomial-time decoder for `Fp2Nat`. -/
dec_structure encFp2Nat decFp2Nat : Fp2Nat where
  c0 : Decoder.nat, c1 : Decoder.nat

/-- Cast `Fp2Nat` into `Fp2`. -/
@[expose] def Fp2Nat.toFp2 (a : Fp2Nat) : Fp2 := ⟨(a.c0 : Fp381), (a.c1 : Fp381)⟩

/-- Extract canonical natural-number coordinates from `Fp2`. -/
@[expose] def Fp2.toNat (z : Fp2) : Fp2Nat := ⟨z.c0.val, z.c1.val⟩

@[simp, scoped grind =] theorem Fp2Nat.toFp2_toNat (z : Fp2) : z.toNat.toFp2 = z := by
  ext <;> simp [Fp2Nat.toFp2, Fp2.toNat]

/-- Executable `Fp2` addition in `ℕ` modulo `bls12P`. -/
@[expose] def fp2Add (a b : Fp2Nat) : Fp2Nat :=
  ⟨(a.c0 + b.c0) % bls12P, (a.c1 + b.c1) % bls12P⟩

/-- Executable `Fp2` subtraction in `ℕ` modulo `bls12P`. -/
@[expose] def fp2Sub (a b : Fp2Nat) : Fp2Nat :=
  ⟨modSub a.c0 b.c0, modSub a.c1 b.c1⟩

/-- Executable `Fp2` multiplication in `ℕ` modulo `bls12P`. -/
@[expose] def fp2Mul (a b : Fp2Nat) : Fp2Nat :=
  ⟨modSub ((a.c0 * b.c0) % bls12P) ((a.c1 * b.c1) % bls12P),
   (a.c0 * b.c1 + a.c1 * b.c0) % bls12P⟩

/-- Executable `Fp2` multiplicative inverse in `ℕ` modulo `bls12P`. -/
@[expose] def fp2Inv (a : Fp2Nat) : Fp2Nat :=
  let n := (a.c0 * a.c0 + a.c1 * a.c1) % bls12P
  let inv := modInv n
  ⟨(a.c0 * inv) % bls12P, modSub 0 ((a.c1 * inv) % bls12P)⟩

/-- Executable `Fp2` normalization modulo `bls12P`. -/
@[expose] def fp2Norm (a : Fp2Nat) : Fp2Nat :=
  ⟨a.c0 % bls12P, a.c1 % bls12P⟩

theorem fp2Sub_bounded (a b : Fp2Nat) :
    (fp2Sub a b).c0 < bls12P ∧ (fp2Sub a b).c1 < bls12P :=
  ⟨modSub_lt _ _, modSub_lt _ _⟩

theorem fp2Add_toFp2 (a b : Fp2Nat) : (fp2Add a b).toFp2 = a.toFp2 + b.toFp2 := by
  ext <;> simp [fp2Add, Fp2Nat.toFp2, ZMod.natCast_mod]

theorem fp2Sub_toFp2 (a b : Fp2Nat) : (fp2Sub a b).toFp2 = a.toFp2 - b.toFp2 := by
  ext <;> simp [fp2Sub, Fp2Nat.toFp2]

theorem fp2Mul_toFp2 (a b : Fp2Nat) : (fp2Mul a b).toFp2 = a.toFp2 * b.toFp2 := by
  ext <;> simp [fp2Mul, Fp2Nat.toFp2, ZMod.natCast_mod]

theorem fp2Inv_toFp2 {a : Fp2Nat} (ha : a.toFp2 ≠ 0) : (fp2Inv a).toFp2 = a.toFp2⁻¹ := by
  have hn_ne : (((a.c0 * a.c0 + a.c1 * a.c1) % bls12P : ℕ) : Fp381) ≠ 0 := by
    rw [ZMod.natCast_mod]
    have hnorm : ((a.c0 * a.c0 + a.c1 * a.c1 : ℕ) : Fp381) = a.toFp2.norm := by
      simp [Fp2.norm, Fp2Nat.toFp2, sq]
    rw [hnorm]
    exact fun h0 => ha ((Fp2.norm_eq_zero_iff a.toFp2).mp h0)
  have hinv : (modInv ((a.c0 * a.c0 + a.c1 * a.c1) % bls12P) : Fp381) = a.toFp2.norm⁻¹ := by
    rw [natCast_modInv hn_ne, ZMod.natCast_mod]
    congr 1
    simp [Fp2.norm, Fp2Nat.toFp2, sq]
  ext
  · simp [fp2Inv, Fp2Nat.toFp2, ZMod.natCast_mod, hinv]
  · simp [fp2Inv, Fp2Nat.toFp2, ZMod.natCast_mod, hinv]

/-- Natural-number affine coordinates `(x, y)` in `Fp2Nat` for executable `E2` arithmetic. -/
@[ext] structure G2AffineNat where
  /-- Affine `x`-coordinate in `Fp2Nat`. -/
  x : Fp2Nat
  /-- Affine `y`-coordinate in `Fp2Nat`. -/
  y : Fp2Nat
  deriving Repr

instance : DecidableEq G2AffineNat
  | ⟨x₁, y₁⟩, ⟨x₂, y₂⟩ =>
    if hx : x₁ = x₂ then
      if hy : y₁ = y₂ then isTrue (by subst hx; subst hy; rfl)
      else isFalse fun h => hy (congrArg G2AffineNat.y h)
    else isFalse fun h => hx (congrArg G2AffineNat.x h)

/-- Encoding and total polynomial-time decoder for `G2AffineNat`. -/
dec_structure encG2AffineNat decG2AffineNat : G2AffineNat where
  x : decFp2Nat, y : decFp2Nat

/-- Bit-string encoding of `Option G2AffineNat`. -/
abbrev encG2Raw : Option G2AffineNat ↪ List Bool := encSilentOption encG2AffineNat

/-- Total polynomial-time decoder inverting `encG2Raw`. -/
abbrev decG2Raw : Decoder encG2Raw := Decoder.option decG2AffineNat

/-- Canonical coordinate bound `< bls12P` on all four coordinates of `Option G2AffineNat`. -/
@[expose] def G2RawBounded : Option G2AffineNat → Prop
  | none => True
  | some P => P.x.c0 < bls12P ∧ P.x.c1 < bls12P ∧ P.y.c0 < bls12P ∧ P.y.c1 < bls12P

/-- Extract canonical natural-number coordinates from an `E2Point`. -/
@[expose] def toRaw2 : E2Point → Option G2AffineNat
  | 0 => none
  | .some x y _ => some ⟨x.toNat, y.toNat⟩

@[simp, scoped grind =] theorem toRaw2_zero : toRaw2 0 = none := rfl

@[simp, scoped grind =] theorem toRaw2_some (x y : Fp2) (h : E2Affine.Nonsingular x y) :
    toRaw2 (.some x y h) = some ⟨x.toNat, y.toNat⟩ := rfl

/-- `toRaw2` on `G2` produces `⟨⟨G2x0Nat, G2x1Nat⟩, ⟨G2y0Nat, G2y1Nat⟩⟩`. -/
theorem toRaw2_G2 :
    toRaw2 G2 = some ⟨⟨G2x0Nat, G2x1Nat⟩, ⟨G2y0Nat, G2y1Nat⟩⟩ := by
  have hx0 : G2x0Nat < bls12P := by decide
  have hx1 : G2x1Nat < bls12P := by decide
  have hy0 : G2y0Nat < bls12P := by decide
  have hy1 : G2y1Nat < bls12P := by decide
  simp [G2, G2x, G2y, Fp2.toNat, ZMod.val_natCast_of_lt hx0, ZMod.val_natCast_of_lt hx1,
    ZMod.val_natCast_of_lt hy0, ZMod.val_natCast_of_lt hy1]

/-- Distinct points on `E2` have distinct raw coordinates. -/
theorem toRaw2_injective : Function.Injective toRaw2 := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some _ _ _ => simp [toRaw2] at h
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => simp [toRaw2] at h
    | some x₂ y₂ h₂ =>
      simp only [toRaw2_some, Option.some.injEq, G2AffineNat.mk.injEq, Fp2.toNat,
        Fp2Nat.mk.injEq] at h
      have hx : x₁ = x₂ :=
        Fp2.ext (ZMod.val_injective bls12P h.1.1) (ZMod.val_injective bls12P h.1.2)
      have hy : y₁ = y₂ :=
        Fp2.ext (ZMod.val_injective bls12P h.2.1) (ZMod.val_injective bls12P h.2.2)
      subst hx; subst hy; rfl

theorem g2RawBounded_toRaw2 (P : E2Point) : G2RawBounded (toRaw2 P) := by
  cases P with
  | zero => trivial
  | some x y _ => exact ⟨ZMod.val_lt x.c0, ZMod.val_lt x.c1, ZMod.val_lt y.c0, ZMod.val_lt y.c1⟩

scoped grind_pattern g2RawBounded_toRaw2 => toRaw2 P

/-- Normalize `Option G2AffineNat` coordinates modulo `bls12P`. -/
@[expose] def rawNorm2 : Option G2AffineNat → Option G2AffineNat
  | none => none
  | some P => some ⟨fp2Norm P.x, fp2Norm P.y⟩

theorem g2RawBounded_rawNorm2 (P : Option G2AffineNat) : G2RawBounded (rawNorm2 P) := by
  cases P with
  | none => trivial
  | some P =>
    exact ⟨Nat.mod_lt _ bls12P_prime.pos, Nat.mod_lt _ bls12P_prime.pos,
      Nat.mod_lt _ bls12P_prime.pos, Nat.mod_lt _ bls12P_prime.pos⟩

scoped grind_pattern g2RawBounded_rawNorm2 => rawNorm2 P

theorem rawNorm2_eq_self {P : Option G2AffineNat} (h : G2RawBounded P) : rawNorm2 P = P := by
  cases P with
  | none => rfl
  | some P =>
    simp only [rawNorm2, Option.some.injEq]
    exact G2AffineNat.ext
      (Fp2Nat.ext (Nat.mod_eq_of_lt h.1) (Nat.mod_eq_of_lt h.2.1))
      (Fp2Nat.ext (Nat.mod_eq_of_lt h.2.2.1) (Nat.mod_eq_of_lt h.2.2.2))

/-- Compute the affine sum on `E2` from `(x₁, y₁, x₂)` and slope `lam` in `Fp2Nat`. -/
@[expose] def rawAdd2FromSlope (x1 y1 x2 lam : Fp2Nat) : Option G2AffineNat :=
  let x3 := fp2Sub (fp2Sub (fp2Mul lam lam) x1) x2
  let y3 := fp2Sub (fp2Mul lam (fp2Sub x1 x3)) y1
  some ⟨x3, y3⟩

/-- Tangent slope `3x₁² / (2y₁)` on `E2` in `Fp2Nat`. -/
@[expose] def rawDouble2Slope (x1 y1 : Fp2Nat) : Fp2Nat :=
  let num := fp2Mul ⟨3, 0⟩ (fp2Mul x1 x1)
  let den := fp2Mul ⟨2, 0⟩ y1
  fp2Mul num (fp2Inv den)

/-- Secant slope `(y₁ - y₂) / (x₁ - x₂)` on `E2` in `Fp2Nat`. -/
@[expose] def rawSecant2Slope (x1 y1 x2 y2 : Fp2Nat) : Fp2Nat :=
  fp2Mul (fp2Sub y1 y2) (fp2Inv (fp2Sub x1 x2))

/-- Executable affine addition of two finite points on `E2`. -/
@[expose] def rawAdd2Affine (P Q : G2AffineNat) : Option G2AffineNat :=
  let x1 := fp2Norm P.x
  let y1 := fp2Norm P.y
  let x2 := fp2Norm Q.x
  let y2 := fp2Norm Q.y
  if x1 == x2 then
    if fp2Add y1 y2 == ⟨0, 0⟩ then none
    else rawAdd2FromSlope x1 y1 x2 (rawDouble2Slope x1 y1)
  else
    rawAdd2FromSlope x1 y1 x2 (rawSecant2Slope x1 y1 x2 y2)

/-- Executable addition on `Option G2AffineNat` for `E2`. -/
@[expose] def rawAdd2 (P Q : Option G2AffineNat) : Option G2AffineNat :=
  match P, Q with
  | none, Q => rawNorm2 Q
  | P, none => rawNorm2 P
  | some P, some Q => rawAdd2Affine P Q

/-- Executable doubling on `Option G2AffineNat` for `E2`. -/
@[expose] def rawDouble2 (P : Option G2AffineNat) : Option G2AffineNat := rawAdd2 P P

@[simp, scoped grind =] theorem rawAdd2_none_left (Q : Option G2AffineNat) :
    rawAdd2 none Q = rawNorm2 Q := rfl

@[simp, scoped grind =] theorem rawAdd2_none_right (P : Option G2AffineNat) :
    rawAdd2 P none = rawNorm2 P := by cases P <;> rfl

@[simp, scoped grind =] theorem rawDouble2_eq (P : Option G2AffineNat) :
    rawDouble2 P = rawAdd2 P P := rfl

theorem g2RawBounded_rawAdd2 (P Q : Option G2AffineNat) : G2RawBounded (rawAdd2 P Q) := by
  cases P with
  | none => exact g2RawBounded_rawNorm2 Q
  | some P =>
    cases Q with
    | none => exact g2RawBounded_rawNorm2 (some P)
    | some Q =>
      dsimp only [rawAdd2, rawAdd2Affine, rawAdd2FromSlope]
      split_ifs
      · trivial
      · exact ⟨modSub_lt _ _, modSub_lt _ _, modSub_lt _ _, modSub_lt _ _⟩
      · exact ⟨modSub_lt _ _, modSub_lt _ _, modSub_lt _ _, modSub_lt _ _⟩

scoped grind_pattern g2RawBounded_rawAdd2 => rawAdd2 P Q

private theorem rawAdd2FromSlope_match {x₁ y₁ x₂ y₂ : Fp2} {lam : Fp2Nat}
    (hlam : lam.toFp2 = E2Affine.slope x₁ x₂ y₁ y₂) :
    rawAdd2FromSlope x₁.toNat y₁.toNat x₂.toNat lam =
      some ⟨(E2Affine.addX x₁ x₂ (E2Affine.slope x₁ x₂ y₁ y₂)).toNat,
            (E2Affine.addY x₁ x₂ y₁ (E2Affine.slope x₁ x₂ y₁ y₂)).toNat⟩ := by
  dsimp only [rawAdd2FromSlope]
  set x3 := fp2Sub (fp2Sub (fp2Mul lam lam) x₁.toNat) x₂.toNat
  set y3 := fp2Sub (fp2Mul lam (fp2Sub x₁.toNat x3)) y₁.toNat
  have hx3 : x3.toFp2 = E2Affine.addX x₁ x₂ (E2Affine.slope x₁ x₂ y₁ y₂) := by
    simp only [x3, fp2Sub_toFp2, fp2Mul_toFp2, Fp2Nat.toFp2_toNat, hlam,
      WeierstrassCurve.Affine.addX, E2Affine, E2]
    ring
  have hy3 : y3.toFp2 = E2Affine.addY x₁ x₂ y₁ (E2Affine.slope x₁ x₂ y₁ y₂) := by
    simp only [y3, fp2Sub_toFp2, fp2Mul_toFp2, Fp2Nat.toFp2_toNat, hlam, hx3,
      WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, E2Affine, E2]
    ring
  have hx3b : x3.c0 < bls12P ∧ x3.c1 < bls12P := fp2Sub_bounded _ _
  have hy3b : y3.c0 < bls12P ∧ y3.c1 < bls12P := fp2Sub_bounded _ _
  have hx3_eq : x3 = (E2Affine.addX x₁ x₂ (E2Affine.slope x₁ x₂ y₁ y₂)).toNat := by
    rw [← hx3]
    exact Fp2Nat.ext (ZMod.val_natCast_of_lt hx3b.1).symm (ZMod.val_natCast_of_lt hx3b.2).symm
  have hy3_eq : y3 = (E2Affine.addY x₁ x₂ y₁ (E2Affine.slope x₁ x₂ y₁ y₂)).toNat := by
    rw [← hy3]
    exact Fp2Nat.ext (ZMod.val_natCast_of_lt hy3b.1).symm (ZMod.val_natCast_of_lt hy3b.2).symm
  rw [hx3_eq, hy3_eq]

private theorem fp2Norm_toNat (z : Fp2) : fp2Norm z.toNat = z.toNat :=
  Fp2Nat.ext (Nat.mod_eq_of_lt (ZMod.val_lt z.c0)) (Nat.mod_eq_of_lt (ZMod.val_lt z.c1))

/-- `rawAdd2` agrees with Mathlib's `WeierstrassCurve.Affine.Point` addition on `E2`. -/
theorem rawAdd2_toRaw2 (P Q : E2Point) : rawAdd2 (toRaw2 P) (toRaw2 Q) = toRaw2 (P + Q) := by
  cases P with
  | zero =>
    change rawAdd2 none (toRaw2 Q) = toRaw2 (0 + Q)
    rw [rawAdd2_none_left, zero_add]
    exact rawNorm2_eq_self (g2RawBounded_toRaw2 Q)
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change rawAdd2 (toRaw2 (.some x₁ y₁ h₁)) none = toRaw2 (.some x₁ y₁ h₁ + 0)
      rw [rawAdd2_none_right, add_zero]
      exact rawNorm2_eq_self (g2RawBounded_toRaw2 (.some x₁ y₁ h₁))
    | some x₂ y₂ h₂ =>
      have hnegY : E2Affine.negY x₂ y₂ = -y₂ := by
        simp [WeierstrassCurve.Affine.negY, E2Affine, E2]
      have hsum_iff : fp2Add y₁.toNat y₂.toNat = ⟨0, 0⟩ ↔ y₁ = -y₂ := by
        rw [eq_neg_iff_add_eq_zero]
        constructor
        · intro h
          have h0 : (fp2Add y₁.toNat y₂.toNat).toFp2 = 0 := by rw [h]; ext <;> simp [Fp2Nat.toFp2]
          simpa [fp2Add_toFp2] using h0
        · intro h
          have h0 : (fp2Add y₁.toNat y₂.toNat).toFp2 = 0 := by simpa [fp2Add_toFp2] using h
          have hc0 := congrArg Fp2.c0 h0
          have hc1 := congrArg Fp2.c1 h0
          have hb0 : (fp2Add y₁.toNat y₂.toNat).c0 < bls12P := Nat.mod_lt _ bls12P_prime.pos
          have hb1 : (fp2Add y₁.toNat y₂.toNat).c1 < bls12P := Nat.mod_lt _ bls12P_prime.pos
          exact Fp2Nat.ext
            (by rw [← ZMod.val_natCast_of_lt hb0]; simpa [Fp2Nat.toFp2] using congrArg ZMod.val hc0)
            (by rw [← ZMod.val_natCast_of_lt hb1]; simpa [Fp2Nat.toFp2] using congrArg ZMod.val hc1)
      have hxeq_iff : x₁.toNat = x₂.toNat ↔ x₁ = x₂ :=
        ⟨fun h => by rw [← Fp2Nat.toFp2_toNat x₁, ← Fp2Nat.toFp2_toNat x₂, h],
         fun h => h ▸ rfl⟩
      by_cases hxeq : x₁ = x₂
      · have hxeq_n : x₁.toNat = x₂.toNat := hxeq_iff.mpr hxeq
        by_cases hyeq : y₁ = -y₂
        · have hy0 : fp2Add y₁.toNat y₂.toNat = ⟨0, 0⟩ := hsum_iff.mpr hyeq
          have hadd0 :
              (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ : E2Point) +
                .some x₂ y₂ h₂ = 0 :=
            WeierstrassCurve.Affine.Point.add_of_Y_eq hxeq (by rwa [hnegY])
          rw [hadd0, toRaw2_zero]
          simp [rawAdd2, rawAdd2Affine, fp2Norm_toNat, hxeq_n, hy0]
        · have hyne : fp2Add y₁.toNat y₂.toNat ≠ ⟨0, 0⟩ := fun h => hyeq (hsum_iff.mp h)
          have hxy : ¬(x₁ = x₂ ∧ y₁ = E2Affine.negY x₂ y₂) := fun h => hyeq (hnegY ▸ h.2)
          rw [WeierstrassCurve.Affine.Point.add_some hxy]
          have hy12 : y₁ = y₂ :=
            WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hxeq (by rwa [hnegY])
          have h2y_ne : (fp2Mul ⟨2, 0⟩ y₁.toNat).toFp2 ≠ 0 := by
            intro h0
            rw [fp2Mul_toFp2, Fp2Nat.toFp2_toNat] at h0
            have h2y : y₁ + y₁ = 0 := by
              have h2 : (⟨(2 : Fp381), 0⟩ : Fp2) = 2 := by ext <;> simp
              rw [Fp2Nat.toFp2] at h0
              have : (2 : Fp2) * y₁ = 0 := by simpa [h2] using h0
              linear_combination this
            exact hyeq (by rw [← hy12]; exact eq_neg_of_add_eq_zero_left h2y)
          have hslope : E2Affine.slope x₁ x₂ y₁ y₂ = (3 * x₁ ^ 2) / (2 * y₁) := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne hxeq (by rwa [hnegY])]
            simp only [WeierstrassCurve.Affine.negY, E2Affine, E2, zero_mul, mul_zero,
              add_zero, sub_zero, sub_neg_eq_add, two_mul]
          have hlam : (rawDouble2Slope x₁.toNat y₁.toNat).toFp2 = E2Affine.slope x₁ x₂ y₁ y₂ := by
            simp only [rawDouble2Slope, fp2Mul_toFp2, fp2Inv_toFp2 h2y_ne, Fp2Nat.toFp2_toNat,
              hslope, div_eq_mul_inv]
            have h3 : (Fp2Nat.mk 3 0).toFp2 = 3 := by ext <;> simp [Fp2Nat.toFp2]
            have h2 : (Fp2Nat.mk 2 0).toFp2 = 2 := by ext <;> simp [Fp2Nat.toFp2]
            rw [h3, h2, sq]
          have hstep :
              rawAdd2 (toRaw2 (.some x₁ y₁ h₁)) (toRaw2 (.some x₂ y₂ h₂)) =
                rawAdd2FromSlope x₁.toNat y₁.toNat x₂.toNat
                  (rawDouble2Slope x₁.toNat y₁.toNat) := by
            simp only [toRaw2_some, rawAdd2, rawAdd2Affine, fp2Norm_toNat, beq_iff_eq, hxeq_n,
              ↓reduceIte, hyne]
          rw [hstep, toRaw2_some, rawAdd2FromSlope_match hlam]
      · have hxne_n : x₁.toNat ≠ x₂.toNat := fun h => hxeq (hxeq_iff.mp h)
        have hxy : ¬(x₁ = x₂ ∧ y₁ = E2Affine.negY x₂ y₂) := fun h => hxeq h.1
        rw [WeierstrassCurve.Affine.Point.add_some hxy]
        have hden_ne : (fp2Sub x₁.toNat x₂.toNat).toFp2 ≠ 0 := by
          rw [fp2Sub_toFp2, Fp2Nat.toFp2_toNat, Fp2Nat.toFp2_toNat, sub_ne_zero]
          exact hxeq
        have hlam :
            (rawSecant2Slope x₁.toNat y₁.toNat x₂.toNat y₂.toNat).toFp2 =
              E2Affine.slope x₁ x₂ y₁ y₂ := by
          simp only [rawSecant2Slope, fp2Mul_toFp2, fp2Inv_toFp2 hden_ne, fp2Sub_toFp2,
            Fp2Nat.toFp2_toNat, WeierstrassCurve.Affine.slope_of_X_ne hxeq, div_eq_mul_inv]
        have hstep :
            rawAdd2 (toRaw2 (.some x₁ y₁ h₁)) (toRaw2 (.some x₂ y₂ h₂)) =
              rawAdd2FromSlope x₁.toNat y₁.toNat x₂.toNat
                (rawSecant2Slope x₁.toNat y₁.toNat x₂.toNat y₂.toNat) := by
          simp only [toRaw2_some, rawAdd2, rawAdd2Affine, fp2Norm_toNat, beq_iff_eq, hxne_n,
            ↓reduceIte]
        rw [hstep, toRaw2_some, rawAdd2FromSlope_match hlam]

/-- `rawDouble2` agrees with point doubling on `E2`. -/
theorem rawDouble2_toRaw2 (P : E2Point) : rawDouble2 (toRaw2 P) = toRaw2 (P + P) :=
  rawAdd2_toRaw2 P P

/-- One MSB-first double-and-add step for `E2`. -/
@[expose] def rawSmul2Step (base acc : Option G2AffineNat) (bit : Bool) : Option G2AffineNat :=
  let dbl := rawAdd2 acc acc
  if bit then rawAdd2 dbl base else dbl

/-- Executable MSB-first scalar multiplication on `Option G2AffineNat`. -/
@[expose] def rawSmul2 (k : ℕ) (P : Option G2AffineNat) : Option G2AffineNat :=
  k.bits.reverse.foldl (rawSmul2Step (rawNorm2 P)) none

@[simp, scoped grind =] theorem rawSmul2_zero (P : Option G2AffineNat) : rawSmul2 0 P = none := rfl

private theorem foldl_rawSmul2Step (P : E2Point) (ws : List Bool) :
    ws.foldl (rawSmul2Step (rawNorm2 (toRaw2 P))) none =
      toRaw2 (Cslib.BitString.binaryValue ws • P) := by
  induction ws using List.reverseRecOn with
  | nil => simp [Cslib.BitString.binaryValue]
  | append_singleton ws b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, rawSmul2Step,
      rawNorm2_eq_self (g2RawBounded_toRaw2 P), rawAdd2_toRaw2,
      Cslib.BitString.binaryValue_snoc]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, add_zero]
      rw [← two_nsmul, ← mul_nsmul']
    | true =>
      simp only [↓reduceIte, Bool.toNat_true, rawAdd2_toRaw2]
      rw [add_nsmul, one_nsmul, mul_nsmul', two_nsmul]

/-- `rawSmul2 k` agrees with `k • P` on `E2`. -/
theorem rawSmul2_toRaw2 (k : ℕ) (P : E2Point) : rawSmul2 k (toRaw2 P) = toRaw2 (k • P) := by
  rw [rawSmul2, foldl_rawSmul2Step, Cslib.BitString.binaryValue_reverse_bits]

/-- Fuel-bounded LSB-first scalar multiplication on `E2` for fast kernel reduction. -/
@[expose] def rawSmul2Aux :
    ℕ → ℕ → Option G2AffineNat → Option G2AffineNat → Option G2AffineNat
  | 0, _, _, acc => acc
  | fuel + 1, k, cur, acc =>
    if k == 0 then acc
    else
      let acc' := if k % 2 == 1 then rawAdd2 acc cur else acc
      rawSmul2Aux fuel (k / 2) (rawAdd2 cur cur) acc'

/-- `rawSmul2Aux` agrees with `acc + k • cur` whenever `k < 2 ^ fuel`. -/
theorem rawSmul2Aux_toRaw2 : ∀ (fuel k : ℕ) (cur acc : E2Point),
    k < 2 ^ fuel → rawSmul2Aux fuel k (toRaw2 cur) (toRaw2 acc) = toRaw2 (acc + k • cur)
  | 0, k, cur, acc, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simp [rawSmul2Aux]
  | fuel + 1, k, cur, acc, hk => by
    unfold rawSmul2Aux
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hkdiv : k / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hk; omega
      have hdivmod : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
      simp only [beq_iff_eq, hk0, ↓reduceIte]
      split_ifs with hodd
      · rw [rawAdd2_toRaw2, rawAdd2_toRaw2,
          rawSmul2Aux_toRaw2 fuel (k / 2) (cur + cur) (acc + cur) hkdiv]
        congr 1
        conv_rhs => rw [hdivmod, hodd]
        rw [add_nsmul, one_nsmul, nsmul_add, mul_nsmul', two_nsmul]
        abel
      · have heven : k % 2 = 0 := by omega
        rw [rawAdd2_toRaw2, rawSmul2Aux_toRaw2 fuel (k / 2) (cur + cur) acc hkdiv]
        congr 1
        conv_rhs => rw [hdivmod, heven]
        rw [add_zero, nsmul_add, mul_nsmul', two_nsmul]

/-- The BLS12-381 `G₂` generator has order dividing `bls12R`: `bls12R • G2 = 0`. -/
theorem bls12R_smul_G2 : bls12R • G2 = 0 := by
  apply toRaw2_injective
  rw [toRaw2_zero]
  have hlt : bls12R < 2 ^ 256 := by decide
  have haux := rawSmul2Aux_toRaw2 256 bls12R G2 0 hlt
  rw [zero_add, toRaw2_zero, toRaw2_G2] at haux
  rw [← haux]
  decide +kernel

/-! ### Subgroup predicates, `PrimeOrderGroupFamily`, `Companion`, and pairing interface -/

/-- `r`-torsion subgroup membership predicate on `E1`. -/
@[expose] def InG1Subgroup (P : E1Point) : Prop := bls12R • P = 0

/-- `r`-torsion subgroup membership predicate on `E2`. -/
@[expose] def InG2Subgroup (P : E2Point) : Prop := bls12R • P = 0

/-- The cyclic prime-order subgroup `G₁` of `E1` generated by `G1`. -/
abbrev G1Subgroup : Type := AddSubgroup.zmultiples G1

/-- The cyclic prime-order subgroup `G₂` of `E2` generated by `G2`. -/
abbrev G2Subgroup : Type := AddSubgroup.zmultiples G2

/-- The additive order of `G1` is `bls12R`. -/
theorem addOrderOf_G1 : addOrderOf G1 = bls12R :=
  addOrderOf_eq_prime bls12R_smul_G1 G1_ne_zero

/-- The additive order of `G2` is `bls12R`. -/
theorem addOrderOf_G2 : addOrderOf G2 = bls12R :=
  addOrderOf_eq_prime bls12R_smul_G2 G2_ne_zero

/-- `G1Subgroup` has cardinality `bls12R`. -/
theorem card_G1Subgroup : Nat.card G1Subgroup = bls12R := by
  rw [Nat.card_zmultiples, addOrderOf_G1]

/-- `G2Subgroup` has cardinality `bls12R`. -/
theorem card_G2Subgroup : Nat.card G2Subgroup = bls12R := by
  rw [Nat.card_zmultiples, addOrderOf_G2]

/-- Every element of `G1Subgroup` satisfies `InG1Subgroup`. -/
theorem inG1Subgroup_of_mem (x : G1Subgroup) : InG1Subgroup x.val := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp x.property
  rw [InG1Subgroup, ← hk, ← natCast_zsmul, smul_comm, natCast_zsmul, bls12R_smul_G1]
  exact smul_zero (M := ℤ) (A := E1Point) k

/-- Every element of `G2Subgroup` satisfies `InG2Subgroup`. -/
theorem inG2Subgroup_of_mem (x : G2Subgroup) : InG2Subgroup x.val := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp x.property
  rw [InG2Subgroup, ← hk, ← natCast_zsmul, smul_comm, natCast_zsmul, bls12R_smul_G2]
  exact smul_zero (M := ℤ) (A := E2Point) k

/-- Every element of `G1Subgroup` has order dividing `bls12R`. -/
theorem nsmul_bls12R_G1 (x : G1Subgroup) : bls12R • x = 0 :=
  Subtype.ext (by rw [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero]; exact inG1Subgroup_of_mem x)

/-- Every element of `G2Subgroup` has order dividing `bls12R`. -/
theorem nsmul_bls12R_G2 (x : G2Subgroup) : bls12R • x = 0 :=
  Subtype.ext (by rw [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero]; exact inG2Subgroup_of_mem x)

instance : Module (ZMod bls12R) G1Subgroup := AddCommMonoid.zmodModule nsmul_bls12R_G1
instance : Module (ZMod bls12R) G2Subgroup := AddCommMonoid.zmodModule nsmul_bls12R_G2

/-- Canonical generator of `G1Subgroup`. -/
@[expose] def g1Generator : G1Subgroup := ⟨G1, AddSubgroup.mem_zmultiples G1⟩

/-- Canonical generator of `G2Subgroup`. -/
@[expose] def g2Generator : G2Subgroup := ⟨G2, AddSubgroup.mem_zmultiples G2⟩

theorem g1Generator_ne_zero : g1Generator ≠ 0 := fun h => G1_ne_zero (congrArg Subtype.val h)
theorem g2Generator_ne_zero : g2Generator ≠ 0 := fun h => G2_ne_zero (congrArg Subtype.val h)

/-- Canonical bit-string encoding of `G1Subgroup` elements via `encG1Raw`. -/
@[expose] def encodeG1 (_ : Unit) (P : G1Subgroup) : List Bool := encG1Raw (toRaw1 P.val)

/-- Canonical bit-string encoding of `G2Subgroup` elements via `encG2Raw`. -/
@[expose] def encodeG2 (_ : Unit) (P : G2Subgroup) : List Bool := encG2Raw (toRaw2 P.val)

theorem encodeG1_injective (d : Unit) : Function.Injective (encodeG1 d) :=
  fun _ _ h => Subtype.ext (toRaw1_injective (encG1Raw.injective h))

theorem encodeG2_injective (d : Unit) : Function.Injective (encodeG2 d) :=
  fun _ _ h => Subtype.ext (toRaw2_injective (encG2Raw.injective h))

/-- Word-level addition on `G1Subgroup`. -/
@[expose] def wordAdd1 : Unit × List Bool × List Bool → List Bool
  | (_, w₁, w₂) => encG1Raw (rawAdd1 (decG1Raw.decode w₁) (decG1Raw.decode w₂))

/-- Word-level scalar multiplication on `G1Subgroup`. -/
@[expose] def wordSmul1 : Unit × ℕ × List Bool → List Bool
  | (_, a, w) => encG1Raw (rawSmul1 a (decG1Raw.decode w))

/-- Word-level addition on `G2Subgroup`. -/
@[expose] def wordAdd2 : Unit × List Bool × List Bool → List Bool
  | (_, w₁, w₂) => encG2Raw (rawAdd2 (decG2Raw.decode w₁) (decG2Raw.decode w₂))

/-- Word-level scalar multiplication on `G2Subgroup`. -/
@[expose] def wordSmul2 : Unit × ℕ × List Bool → List Bool
  | (_, a, w) => encG2Raw (rawSmul2 a (decG2Raw.decode w))

theorem wordAdd1_encode (d : Unit) (x y : G1Subgroup) :
    wordAdd1 (d, encodeG1 d x, encodeG1 d y) = encodeG1 d (x + y) := by
  simp only [wordAdd1, encodeG1, decG1Raw.decode_enc, AddSubgroup.coe_add, rawAdd1_toRaw1]

theorem wordSmul1_encode (d : Unit) (a : ℕ) (x : G1Subgroup) :
    wordSmul1 (d, a, encodeG1 d x) = encodeG1 d ((a : ZMod bls12R) • x) := by
  rw [Nat.cast_smul_eq_nsmul]
  simp only [wordSmul1, encodeG1, decG1Raw.decode_enc, AddSubgroup.coe_nsmul, rawSmul1_toRaw1]

theorem wordAdd2_encode (d : Unit) (x y : G2Subgroup) :
    wordAdd2 (d, encodeG2 d x, encodeG2 d y) = encodeG2 d (x + y) := by
  simp only [wordAdd2, encodeG2, decG2Raw.decode_enc, AddSubgroup.coe_add, rawAdd2_toRaw2]

theorem wordSmul2_encode (d : Unit) (a : ℕ) (x : G2Subgroup) :
    wordSmul2 (d, a, encodeG2 d x) = encodeG2 d ((a : ZMod bls12R) • x) := by
  rw [Nat.cast_smul_eq_nsmul]
  simp only [wordSmul2, encodeG2, decG2Raw.decode_enc, AddSubgroup.coe_nsmul, rawSmul2_toRaw2]

/-! ### Polynomial-time certificates for `G₁` and `G₂` operations -/

private theorem computableInPolyTime_modSub :
    ComputableInPolyTime (fun p : ℕ × ℕ => modSub p.1 p.2) (encProd encNat encNat) encNat := by
  realize_ppt [modSub]

private theorem computableInPolyTime_modInv :
    ComputableInPolyTime modInv encNat encNat := by
  have hpow : ComputableInPolyTime (fun x : ℕ => (x % bls12P) ^ (bls12P - 2) % bls12P)
      encNat encNat :=
    ComputableInPolyTime.binary_powMod (by realize_ppt) (.const (bls12P - 2)) (.const bls12P)
      fun _ => bls12P_prime.pos
  exact hpow.of_enc_eq fun x => congrArg encNat (by simp [modInv, Nat.powMod_def])

private theorem computableInPolyTime_rawNorm1 :
    ComputableInPolyTime rawNorm1 encG1Raw encG1Raw := by
  realize_ppt [rawNorm1]

private theorem computableInPolyTime_rawAdd1FromSlope :
    ComputableInPolyTime
      (fun p : G1AffineNat × G1AffineNat => rawAdd1FromSlope p.1.x p.1.y p.2.x p.2.y)
      (encProd encG1AffineNat encG1AffineNat) encG1Raw := by
  have _ := computableInPolyTime_modSub
  realize_ppt [rawAdd1FromSlope]

private theorem computableInPolyTime_rawDouble1Slope :
    ComputableInPolyTime (fun P : G1AffineNat => rawDouble1Slope P.x P.y)
      encG1AffineNat encNat := by
  have _ := computableInPolyTime_modInv
  realize_ppt [rawDouble1Slope]

private theorem computableInPolyTime_rawSecant1Slope :
    ComputableInPolyTime
      (fun p : G1AffineNat × G1AffineNat => rawSecant1Slope p.1.x p.1.y p.2.x p.2.y)
      (encProd encG1AffineNat encG1AffineNat) encNat := by
  have _ := computableInPolyTime_modSub
  have _ := computableInPolyTime_modInv
  realize_ppt [rawSecant1Slope]

private theorem computableInPolyTime_rawAdd1Affine :
    ComputableInPolyTime (fun p : G1AffineNat × G1AffineNat => rawAdd1Affine p.1 p.2)
      (encProd encG1AffineNat encG1AffineNat) encG1Raw := by
  have harg1 : ComputableInPolyTime
      (fun p : G1AffineNat × G1AffineNat => G1AffineNat.mk (p.1.x % bls12P) (p.1.y % bls12P))
      (encProd encG1AffineNat encG1AffineNat) encG1AffineNat := by realize_ppt
  have harg2 : ComputableInPolyTime
      (fun p : G1AffineNat × G1AffineNat => G1AffineNat.mk (p.2.x % bls12P) (p.2.y % bls12P))
      (encProd encG1AffineNat encG1AffineNat) encG1AffineNat := by realize_ppt
  have hdbl := computableInPolyTime_rawDouble1Slope.comp harg1
  have hsec := computableInPolyTime_rawSecant1Slope.comp (harg1.prod harg2)
  have hdblPair : ComputableInPolyTime
      (fun p : G1AffineNat × G1AffineNat =>
        G1AffineNat.mk (p.2.x % bls12P) (rawDouble1Slope (p.1.x % bls12P) (p.1.y % bls12P)))
      (encProd encG1AffineNat encG1AffineNat) encG1AffineNat := by
    have _ := hdbl; realize_ppt
  have hsecPair : ComputableInPolyTime
      (fun p : G1AffineNat × G1AffineNat =>
        G1AffineNat.mk (p.2.x % bls12P)
          (rawSecant1Slope (p.1.x % bls12P) (p.1.y % bls12P)
            (p.2.x % bls12P) (p.2.y % bls12P)))
      (encProd encG1AffineNat encG1AffineNat) encG1AffineNat := by
    have _ := hsec; realize_ppt
  have hbranchDbl := computableInPolyTime_rawAdd1FromSlope.comp (harg1.prod hdblPair)
  have hbranchSec := computableInPolyTime_rawAdd1FromSlope.comp (harg1.prod hsecPair)
  have hcEqX : ComputableInPolyTime
      (fun p : G1AffineNat × G1AffineNat => (p.1.x % bls12P) == (p.2.x % bls12P))
      (encProd encG1AffineNat encG1AffineNat) encBool := by realize_ppt
  have hcSumY : ComputableInPolyTime
      (fun p : G1AffineNat × G1AffineNat => (p.1.y % bls12P + p.2.y % bls12P) % bls12P == 0)
      (encProd encG1AffineNat encG1AffineNat) encBool := by realize_ppt
  exact (hcEqX.ite (hcSumY.ite (.const none) hbranchDbl) hbranchSec).of_enc_eq fun _ => by
    simp only [rawAdd1Affine, Function.comp_def]

private theorem computableInPolyTime_rawAdd1 :
    ComputableInPolyTime (fun p : Option G1AffineNat × Option G1AffineNat => rawAdd1 p.1 p.2)
      (encProd encG1Raw encG1Raw) encG1Raw := by
  have _ := computableInPolyTime_rawNorm1
  have _ := computableInPolyTime_rawAdd1Affine
  realize_ppt [rawAdd1]

/-- `wordAdd1` is computable in polynomial time. -/
theorem computableInPolyTime_wordAdd1 :
    ComputableInPolyTime wordAdd1 (encDescBitsPair encUnit) encBits := by
  have hdec1 :
      ComputableInPolyTime (fun p : Unit × List Bool × List Bool => decG1Raw.decode p.2.1)
        (encDescBitsPair encUnit) encG1Raw :=
    decG1Raw.computableInPolyTime.comp (by realize_ppt)
  have hdec2 :
      ComputableInPolyTime (fun p : Unit × List Bool × List Bool => decG1Raw.decode p.2.2)
        (encDescBitsPair encUnit) encG1Raw :=
    decG1Raw.computableInPolyTime.comp (by realize_ppt)
  exact (computableInPolyTime_rawAdd1.comp (hdec1.prod hdec2)).of_enc_eq fun _ => rfl

private theorem length_encG1Raw_of_bounded {P : Option G1AffineNat} (h : G1RawBounded P) :
    (encG1Raw P).length ≤ (2 * (encNat bls12P).length + 1) + (encNat bls12P).length + 1 := by
  apply length_encOption_le encG1AffineNat
  intro A hA
  subst hA
  have hx : (encNat A.x).length ≤ (encNat bls12P).length := length_encNat_mono (Nat.le_of_lt h.1)
  have hy : (encNat A.y).length ≤ (encNat bls12P).length := length_encNat_mono (Nat.le_of_lt h.2)
  simp only [encG1AffineNat_apply, length_encProd]
  omega

/-- `wordSmul1` is computable in polynomial time. -/
theorem computableInPolyTime_wordSmul1 :
    ComputableInPolyTime wordSmul1 (encProd encUnit (encProd encNat encBits)) encBits := by
  have hstep : ComputableInPolyTime
      (fun p : (Option G1AffineNat × Option G1AffineNat) × Bool => rawSmul1Step p.1.1 p.1.2 p.2)
      (encProd (encProd encG1Raw encG1Raw) encBool) encG1Raw := by
    have _ := computableInPolyTime_rawAdd1
    realize_ppt [rawSmul1Step]
  have hpar : ComputableInPolyTime
      (fun p : Unit × ℕ × List Bool => rawNorm1 (decG1Raw.decode p.2.2))
      (encProd encUnit (encProd encNat encBits)) encG1Raw :=
    computableInPolyTime_rawNorm1.comp (decG1Raw.computableInPolyTime.comp (by realize_ppt))
  have hlist : ComputableInPolyTime
      (fun p : Unit × ℕ × List Bool => p.2.1.bits.reverse)
      (encProd encUnit (encProd encNat encBits)) encBits := by realize_ppt
  let C : ℕ := (2 * (encNat bls12P).length + 1) + (encNat bls12P).length + 1
  have hfold : ComputableInPolyTime
      (fun p : Unit × ℕ × List Bool =>
        p.2.1.bits.reverse.foldl (rawSmul1Step (rawNorm1 (decG1Raw.decode p.2.2))) none)
      (encProd encUnit (encProd encNat encBits)) encG1Raw :=
    ComputableInPolyTime.foldlWith_inv
      (encP := encG1Raw) (encA := encBool) (encL := encBits) (encB := encG1Raw)
      hpar hlist (.const none) hstep
      (inv := fun _ acc => G1RawBounded acc)
      (hbase := fun _ => trivial)
      (hstep_inv := fun _ acc b _ _ => by
        dsimp only [rawSmul1Step]
        split_ifs <;> exact g1RawBounded_rawAdd1 _ _)
      (size := fun _ => C)
      (hsize := PolyBounded.const C)
      (hbound := fun _ acc hacc => length_encG1Raw_of_bounded hacc)
  exact hfold.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_fp2Add :
    ComputableInPolyTime (fun p : Fp2Nat × Fp2Nat => fp2Add p.1 p.2)
      (encProd encFp2Nat encFp2Nat) encFp2Nat := by realize_ppt [fp2Add]

private theorem computableInPolyTime_fp2Sub :
    ComputableInPolyTime (fun p : Fp2Nat × Fp2Nat => fp2Sub p.1 p.2)
      (encProd encFp2Nat encFp2Nat) encFp2Nat := by
  have _ := computableInPolyTime_modSub
  realize_ppt [fp2Sub]

private theorem computableInPolyTime_fp2Mul :
    ComputableInPolyTime (fun p : Fp2Nat × Fp2Nat => fp2Mul p.1 p.2)
      (encProd encFp2Nat encFp2Nat) encFp2Nat := by
  have _ := computableInPolyTime_modSub
  realize_ppt [fp2Mul]

private theorem computableInPolyTime_fp2Inv :
    ComputableInPolyTime fp2Inv encFp2Nat encFp2Nat := by
  have _ := computableInPolyTime_modSub
  have _ := computableInPolyTime_modInv
  realize_ppt [fp2Inv]

private theorem computableInPolyTime_fp2Norm :
    ComputableInPolyTime fp2Norm encFp2Nat encFp2Nat := by realize_ppt [fp2Norm]

private theorem computableInPolyTime_rawNorm2 :
    ComputableInPolyTime rawNorm2 encG2Raw encG2Raw := by
  have _ := computableInPolyTime_fp2Norm
  realize_ppt [rawNorm2]

private theorem computableInPolyTime_rawAdd2FromSlope :
    ComputableInPolyTime
      (fun p : G2AffineNat × G2AffineNat => rawAdd2FromSlope p.1.x p.1.y p.2.x p.2.y)
      (encProd encG2AffineNat encG2AffineNat) encG2Raw := by
  have _ := computableInPolyTime_fp2Sub
  have _ := computableInPolyTime_fp2Mul
  realize_ppt [rawAdd2FromSlope]

private theorem computableInPolyTime_rawDouble2Slope :
    ComputableInPolyTime (fun P : G2AffineNat => rawDouble2Slope P.x P.y)
      encG2AffineNat encFp2Nat := by
  have _ := computableInPolyTime_fp2Mul
  have _ := computableInPolyTime_fp2Inv
  realize_ppt [rawDouble2Slope]

private theorem computableInPolyTime_rawSecant2Slope :
    ComputableInPolyTime
      (fun p : G2AffineNat × G2AffineNat => rawSecant2Slope p.1.x p.1.y p.2.x p.2.y)
      (encProd encG2AffineNat encG2AffineNat) encFp2Nat := by
  have _ := computableInPolyTime_fp2Sub
  have _ := computableInPolyTime_fp2Mul
  have _ := computableInPolyTime_fp2Inv
  realize_ppt [rawSecant2Slope]

private theorem computableInPolyTime_rawAdd2Affine :
    ComputableInPolyTime (fun p : G2AffineNat × G2AffineNat => rawAdd2Affine p.1 p.2)
      (encProd encG2AffineNat encG2AffineNat) encG2Raw := by
  have _ := computableInPolyTime_fp2Norm
  have _ := computableInPolyTime_fp2Add
  have harg1 : ComputableInPolyTime
      (fun p : G2AffineNat × G2AffineNat => G2AffineNat.mk (fp2Norm p.1.x) (fp2Norm p.1.y))
      (encProd encG2AffineNat encG2AffineNat) encG2AffineNat := by realize_ppt
  have harg2 : ComputableInPolyTime
      (fun p : G2AffineNat × G2AffineNat => G2AffineNat.mk (fp2Norm p.2.x) (fp2Norm p.2.y))
      (encProd encG2AffineNat encG2AffineNat) encG2AffineNat := by realize_ppt
  have hdbl := computableInPolyTime_rawDouble2Slope.comp harg1
  have hsec := computableInPolyTime_rawSecant2Slope.comp (harg1.prod harg2)
  have hdblPair : ComputableInPolyTime
      (fun p : G2AffineNat × G2AffineNat =>
        G2AffineNat.mk (fp2Norm p.2.x) (rawDouble2Slope (fp2Norm p.1.x) (fp2Norm p.1.y)))
      (encProd encG2AffineNat encG2AffineNat) encG2AffineNat := by
    have _ := hdbl; realize_ppt
  have hsecPair : ComputableInPolyTime
      (fun p : G2AffineNat × G2AffineNat =>
        G2AffineNat.mk (fp2Norm p.2.x)
          (rawSecant2Slope (fp2Norm p.1.x) (fp2Norm p.1.y) (fp2Norm p.2.x) (fp2Norm p.2.y)))
      (encProd encG2AffineNat encG2AffineNat) encG2AffineNat := by
    have _ := hsec; realize_ppt
  have hbranchDbl := computableInPolyTime_rawAdd2FromSlope.comp (harg1.prod hdblPair)
  have hbranchSec := computableInPolyTime_rawAdd2FromSlope.comp (harg1.prod hsecPair)
  have hcEqX : ComputableInPolyTime
      (fun p : G2AffineNat × G2AffineNat => fp2Norm p.1.x == fp2Norm p.2.x)
      (encProd encG2AffineNat encG2AffineNat) encBool := by realize_ppt
  have hcSumY : ComputableInPolyTime
      (fun p : G2AffineNat × G2AffineNat => fp2Add (fp2Norm p.1.y) (fp2Norm p.2.y) == ⟨0, 0⟩)
      (encProd encG2AffineNat encG2AffineNat) encBool := by realize_ppt
  exact (hcEqX.ite (hcSumY.ite (.const none) hbranchDbl) hbranchSec).of_enc_eq fun _ => by
    simp only [rawAdd2Affine, Function.comp_def]

private theorem computableInPolyTime_rawAdd2 :
    ComputableInPolyTime (fun p : Option G2AffineNat × Option G2AffineNat => rawAdd2 p.1 p.2)
      (encProd encG2Raw encG2Raw) encG2Raw := by
  have _ := computableInPolyTime_rawNorm2
  have _ := computableInPolyTime_rawAdd2Affine
  realize_ppt [rawAdd2]

/-- `wordAdd2` is computable in polynomial time. -/
theorem computableInPolyTime_wordAdd2 :
    ComputableInPolyTime wordAdd2 (encDescBitsPair encUnit) encBits := by
  have hdec1 :
      ComputableInPolyTime (fun p : Unit × List Bool × List Bool => decG2Raw.decode p.2.1)
        (encDescBitsPair encUnit) encG2Raw :=
    decG2Raw.computableInPolyTime.comp (by realize_ppt)
  have hdec2 :
      ComputableInPolyTime (fun p : Unit × List Bool × List Bool => decG2Raw.decode p.2.2)
        (encDescBitsPair encUnit) encG2Raw :=
    decG2Raw.computableInPolyTime.comp (by realize_ppt)
  exact (computableInPolyTime_rawAdd2.comp (hdec1.prod hdec2)).of_enc_eq fun _ => rfl

private theorem length_encG2Raw_of_bounded {P : Option G2AffineNat} (h : G2RawBounded P) :
    (encG2Raw P).length ≤
      2 * ((2 * (encNat bls12P).length + 1) + (encNat bls12P).length) + 1 +
        ((2 * (encNat bls12P).length + 1) + (encNat bls12P).length) + 1 := by
  apply length_encOption_le encG2AffineNat
  intro A hA
  subst hA
  have hx0 : (encNat A.x.c0).length ≤ (encNat bls12P).length :=
    length_encNat_mono (Nat.le_of_lt h.1)
  have hx1 : (encNat A.x.c1).length ≤ (encNat bls12P).length :=
    length_encNat_mono (Nat.le_of_lt h.2.1)
  have hy0 : (encNat A.y.c0).length ≤ (encNat bls12P).length :=
    length_encNat_mono (Nat.le_of_lt h.2.2.1)
  have hy1 : (encNat A.y.c1).length ≤ (encNat bls12P).length :=
    length_encNat_mono (Nat.le_of_lt h.2.2.2)
  simp only [encG2AffineNat_apply, encFp2Nat_apply, length_encProd]
  omega

/-- `wordSmul2` is computable in polynomial time. -/
theorem computableInPolyTime_wordSmul2 :
    ComputableInPolyTime wordSmul2 (encProd encUnit (encProd encNat encBits)) encBits := by
  have hstep : ComputableInPolyTime
      (fun p : (Option G2AffineNat × Option G2AffineNat) × Bool => rawSmul2Step p.1.1 p.1.2 p.2)
      (encProd (encProd encG2Raw encG2Raw) encBool) encG2Raw := by
    have _ := computableInPolyTime_rawAdd2
    realize_ppt [rawSmul2Step]
  have hpar : ComputableInPolyTime
      (fun p : Unit × ℕ × List Bool => rawNorm2 (decG2Raw.decode p.2.2))
      (encProd encUnit (encProd encNat encBits)) encG2Raw :=
    computableInPolyTime_rawNorm2.comp (decG2Raw.computableInPolyTime.comp (by realize_ppt))
  have hlist : ComputableInPolyTime
      (fun p : Unit × ℕ × List Bool => p.2.1.bits.reverse)
      (encProd encUnit (encProd encNat encBits)) encBits := by realize_ppt
  let C : ℕ :=
    2 * ((2 * (encNat bls12P).length + 1) + (encNat bls12P).length) + 1 +
      ((2 * (encNat bls12P).length + 1) + (encNat bls12P).length) + 1
  have hfold : ComputableInPolyTime
      (fun p : Unit × ℕ × List Bool =>
        p.2.1.bits.reverse.foldl (rawSmul2Step (rawNorm2 (decG2Raw.decode p.2.2))) none)
      (encProd encUnit (encProd encNat encBits)) encG2Raw :=
    ComputableInPolyTime.foldlWith_inv
      (encP := encG2Raw) (encA := encBool) (encL := encBits) (encB := encG2Raw)
      hpar hlist (.const none) hstep
      (inv := fun _ acc => G2RawBounded acc)
      (hbase := fun _ => trivial)
      (hstep_inv := fun _ acc b _ _ => by
        dsimp only [rawSmul2Step]
        split_ifs <;> exact g2RawBounded_rawAdd2 _ _)
      (size := fun _ => C)
      (hsize := PolyBounded.const C)
      (hbound := fun _ acc hacc => length_encG2Raw_of_bounded hacc)
  exact hfold.of_enc_eq fun _ => rfl

/-- BLS12-381 `G₁` (`G1Subgroup`) packaged as a `Cslib.Crypto.PrimeOrderGroupFamily`. -/
abbrev bls12G1GroupFamily : Cslib.Crypto.PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := encUnit
  order _ := bls12R
  prime_order _ := bls12R_prime
  Carrier _ := G1Subgroup
  generator _ := g1Generator
  card_carrier _ := card_G1Subgroup
  generator_ne_zero _ := g1Generator_ne_zero
  encode := encodeG1
  encode_injective := encodeG1_injective
  add := wordAdd1
  add_encode := wordAdd1_encode
  smul := wordSmul1
  smul_encode := wordSmul1_encode
  computableInPolyTime_order := .const bls12R
  computableInPolyTime_generator := .const (encodeG1 () g1Generator)
  computableInPolyTime_add := computableInPolyTime_wordAdd1
  computableInPolyTime_smul := computableInPolyTime_wordSmul1

/-- BLS12-381 `G₂` (`G2Subgroup`) packaged as a `Companion` of `bls12G1GroupFamily`. -/
abbrev bls12G2Companion : bls12G1GroupFamily.Companion where
  Carrier _ := G2Subgroup
  generator _ := g2Generator
  card_carrier _ := card_G2Subgroup
  generator_ne_zero _ := g2Generator_ne_zero
  encode := encodeG2
  encode_injective := encodeG2_injective
  add := wordAdd2
  add_encode := wordAdd2_encode
  smul := wordSmul2
  smul_encode := wordSmul2_encode
  computableInPolyTime_generator := .const (encodeG2 () g2Generator)
  computableInPolyTime_add := computableInPolyTime_wordAdd2
  computableInPolyTime_smul := computableInPolyTime_wordSmul2

/-- BLS12-381 `G₂` (`G2Subgroup`) viewed as its own `PrimeOrderGroupFamily`. -/
abbrev bls12G2GroupFamily : Cslib.Crypto.PrimeOrderGroupFamily :=
  bls12G2Companion.toFamily

/-- `ZMod bls12R`-module instance on any companion of `bls12G1GroupFamily`. -/
instance (GT : bls12G1GroupFamily.Companion) : Module (ZMod bls12R) (GT.Carrier ()) :=
  GT.module ()

/-- Package the concrete BLS12-381 source groups `bls12G1GroupFamily` and `bls12G2Companion` into
a `Cslib.Crypto.PairingGroupFamily` given a target group companion `GT`, a bilinear pairing
satisfying the generator product rule `e(α • G₁, β • G₂) = (α * β) • gT`, and its polynomial-time
word evaluator. Concrete `𝔽_{p¹²}` tower arithmetic and optimal Ate pairing evaluation are not
implemented in this module. -/
@[expose] def bls12PairingGroupFamilyOfTarget
    (GT : bls12G1GroupFamily.Companion)
    (pair : G1Subgroup → G2Subgroup → GT.Carrier ())
    (hpair : ∀ α β : ZMod bls12R,
      pair (α • g1Generator) (β • g2Generator) = (α * β) • GT.generator ())
    (pairEncoded : Unit × List Bool × List Bool → List Bool)
    (pairEncoded_encode : ∀ u v,
      pairEncoded ((), encodeG1 () u, encodeG2 () v) = GT.encode () (pair u v))
    (computableInPolyTime_pairEncoded :
      ComputableInPolyTime pairEncoded (encDescBitsPair encUnit) encBits) :
    Cslib.Crypto.PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator bls12G1GroupFamily bls12G2Companion GT
    (fun () => pair) (fun () => hpair) pairEncoded (fun () => pairEncoded_encode)
    computableInPolyTime_pairEncoded

end Cslib.Crypto.BLS12381
