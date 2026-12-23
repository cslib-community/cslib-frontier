/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Curves.Ristretto255
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.ShortWeierstrassGroup
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.SharedSeed
import CslibFrontier.Crypto.Primitives.ByteString.Uniform
import CslibFrontier.Tactic.RealizePPT
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Concrete X25519 `NominalGroup` Adapter and Curve25519 `EncodedGapDH` Bridge

This module instantiates the CFRG Hybrid KEM nominal-group interface (`NominalGroup`,
`NominalGroup.Lawful`, `NominalGroup.ByteWellFormed`, `RandomScalarDistEq`) for X25519 and bridges
the Curve25519 prime-order subgroup (`ristretto255DecodableGroupFamily`, explicitly shown
isomorphic to `Ed25519.Ed25519Subgroup`) to `EncodedGapDH`, matching [ConnollyBarnes2026],
Section 3.1.2, [ConnollyBarnesGrubbs2026], PR `#130` Sections 4.2 and 6.1.3, and
[LangleyHamburgTurner2016], Sections 5 and 6.1:

* **Full RFC 7748 commutativity on curve and twist (`montgomeryLadder_comm_all`)**: proves
  quadratic-twist ladder soundness on `curve25519Twist` (`2 v² = u³ + 486662 u² + u`) and combines
  it with `Curve25519.montgomeryLadder_comm_of_point` so that `montgomeryLadder` (and hence
  `x25519`) commutes unconditionally on every 32-byte wire input, including twist coordinates.
* **Honest non-degeneracy (`x25519_dh_ne_allZero`)**: proves via `Curve25519.clampScalar_form` and
  `Ed25519.addOrderOf_basePoint` that honest clamped scalars never produce the all-zero 32-byte
  output `allZero32` on honest X25519 keys.
* **Concrete `NominalGroup` (`x25519NominalGroup`)**: `Nseed = 32`, `Nelem = 32`, `Nss = 32`
  (`x25519Sizes`), wrapping `Curve25519.x25519` directly with `sampleSeed := sampleFixedBytes 32`,
  explicit all-zero shared-secret rejection in `elementToSharedSecret` (PR `#130` Section 4.2), and
  exact zero-error `RandomScalarDistEq` on `x25519NominalGroup.sampleSeed`.
* **Curve25519 prime-order subgroup `EncodedGapDH` bridge (`k = 1`)**: constructs the explicit
  group isomorphism `ed25519SubgroupEquivRistretto : Ed25519Subgroup ≃+ RistrettoPoint` (showing
  all-zero `u`-coordinate rejection coincides with identity rejection on the prime-order subgroup),
  defines `x25519SubgroupSharedSecretEncoding` over `ristretto255DecodableGroupFamily` (rejecting
  the identity / all-zero 256-bit word), constructs `x25519SubgroupPreimageSpec` via
  `SharedSecretEncoding.PreimageSpec.ofPartialInverse` (`maxPreimages = 1`), and derives
  `x25519SubgroupEncodedGapDH_of_gapCDH`.

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.allZero32`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519Sizes`: 32-byte all-zero rejection
  sentinel and fixed byte-length record `⟨32, 32, 32⟩` ([ConnollyBarnes2026], Section 3.1.2).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519NominalGroup`: concrete X25519
  `NominalGroup` adapter wrapping `Cslib.Crypto.Curve25519.x25519` with explicit all-zero
  rejection ([ConnollyBarnesGrubbs2026], PR `#130` Section 4.2).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.ed25519SubgroupEquivRistretto`: explicit
  additive group isomorphism between `Ed25519.Ed25519Subgroup` and `Ristretto255.RistrettoPoint`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519SubgroupSharedSecretEncoding`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519SubgroupInv`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519SubgroupPreimageSpec`: `k = 1`
  zero-rejecting `SharedSecretEncoding` and `PreimageSpec` over `ristretto255DecodableGroupFamily`.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.montgomeryLadder_comm_all`: unconditional
  commutativity of `Curve25519.montgomeryLadder` for all `u : ℕ` (both curve and quadratic twist).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519_dh_ne_allZero`: honest clamped X25519
  scalars never yield `allZero32` on honest keys.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519NominalGroup_lawful`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519NominalGroup_byteWellFormed`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519NominalGroup_randomScalarDistEq`:
  algebraic lawfulness, fixed byte lengths, and exact zero-error `RandomScalarDistEq`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519NominalGroup_elementToSharedSecret_iff`:
  `k = 1` Kummer-line wire uniqueness of `elementToSharedSecret` with all-zero rejection.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.uCoord_toWeierstrass_eq_zero_iff`:
  all-zero Montgomery `u`-coordinate rejection on `Ed25519Subgroup` coincides with identity
  rejection on `RistrettoPoint`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.x25519SubgroupEncodedGapDH_of_gapCDH`:
  lossless `k = 1` reduction from `ristretto255DecodableGroupFamily.GapCDH` to `EncodedGapDH`.

## References

* [D. Connolly, R. Barnes, *Concrete Hybrid PQ/T Key Encapsulation Mechanisms*][ConnollyBarnes2026],
  Section 3.1.2.
* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], PR `#130` Sections 4.2 and 6.1.3.
* [A. Langley, M. Hamburg and S. Turner, *Elliptic Curves for Security*, RFC 7748,
  January 2016][LangleyHamburgTurner2016], Sections 5 and 6.1.
* [H. de Valence, J. Grigg, M. Hamburg, I. Lovecruft, G. Tankersley and F. Valsorda,
  *The ristretto255 and decaf448 Groups*, RFC 9496,
  December 2023][deValenceGriggTankersleyValsorda2023], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete

open Cslib Cslib.Crypto Cslib.Crypto.Curve25519 Cslib.Crypto.Ed25519 Cslib.Crypto.Ristretto255
open Probability Turing.MultiTapeTM WeierstrassCurve
open Cslib.ForMathlib (MontgomeryCurve)

/-! ### Quadratic Twist Soundness and Unconditional `montgomeryLadder` Commutativity -/

private def curve25519Twist : MontgomeryCurve Fp25519 where
  A := (montgomeryA : Fp25519)
  B := 2
  nondegenerate := mul_ne_zero two_ne_zero_fp25519 curve25519.discr_ne_zero

private instance : curve25519Twist.toWeierstrass.IsElliptic :=
  curve25519Twist.isElliptic_toWeierstrass two_ne_zero_fp25519

private abbrev TwistPoint : Type := curve25519Twist.toWeierstrass.toAffine.Point

private def uCoordTwist (P : TwistPoint) : Fp25519 :=
  P.casesOn 0 fun X _ _ => 2 * X

private theorem uCoordTwist_zero : uCoordTwist 0 = 0 := rfl

private theorem uCoordTwist_some {X Y : Fp25519}
    (h : curve25519Twist.toWeierstrass.toAffine.Nonsingular X Y) :
    uCoordTwist (.some X Y h) = 2 * X := rfl

private theorem uCoordTwist_neg (P : TwistPoint) : uCoordTwist (-P) = uCoordTwist P := by
  cases P with
  | zero => rfl
  | some X Y h => rw [Affine.Point.neg_some]; rfl

private theorem eight_ne_zero_fp25519 : (8 : Fp25519) ≠ 0 := by
  rw [show (8 : Fp25519) = 2 * 4 by ring]
  exact mul_ne_zero two_ne_zero_fp25519 four_ne_zero_fp25519

private theorem thirtytwo_ne_zero_fp25519 : (32 : Fp25519) ≠ 0 := by
  rw [show (32 : Fp25519) = 4 * 8 by ring]
  exact mul_ne_zero four_ne_zero_fp25519 eight_ne_zero_fp25519

private theorem twist_toWeierstrass_eq :
    curve25519Twist.toWeierstrass =
      Cslib.ForMathlib.WeierstrassCurve.ofCubic ((montgomeryA : Fp25519) / 2) (1 / 4) 0 := by
  rw [MontgomeryCurve.toWeierstrass_eq_quadraticTwist]
  ext <;> simp only [Cslib.ForMathlib.WeierstrassCurve.quadraticTwist, curve25519Twist,
    Cslib.ForMathlib.WeierstrassCurve.ofCubic_a₁, Cslib.ForMathlib.WeierstrassCurve.ofCubic_a₂,
    Cslib.ForMathlib.WeierstrassCurve.ofCubic_a₃, Cslib.ForMathlib.WeierstrassCurve.ofCubic_a₄,
    Cslib.ForMathlib.WeierstrassCurve.ofCubic_a₆] <;>
    field_simp [two_ne_zero_fp25519, four_ne_zero_fp25519] <;> ring

private theorem twist_negY (X Y : Fp25519) :
    curve25519Twist.toWeierstrass.toAffine.negY X Y = -Y := by
  simp [Affine.negY, twist_toWeierstrass_eq]

private theorem twist_eq_iff (X Y : Fp25519) :
    curve25519Twist.toWeierstrass.toAffine.Equation X Y ↔
      8 * Y ^ 2 = (2 * X) ^ 3 + (montgomeryA : Fp25519) * (2 * X) ^ 2 + (2 * X) := by
  rw [← curve25519Twist.equation_iff_toWeierstrass X Y]
  simp only [MontgomeryCurve.Equation, curve25519Twist]
  constructor <;> intro h <;> linear_combination h

private theorem twist_two_mul_addX (X₁ X₂ lam : Fp25519) :
    2 * curve25519Twist.toWeierstrass.toAffine.addX X₁ X₂ lam =
      2 * lam ^ 2 - 2 * X₁ - 2 * X₂ - (montgomeryA : Fp25519) := by
  simp only [Affine.addX, twist_toWeierstrass_eq,
    Cslib.ForMathlib.WeierstrassCurve.ofCubic_a₁, Cslib.ForMathlib.WeierstrassCurve.ofCubic_a₂,
    zero_mul, add_zero]
  field_simp [two_ne_zero_fp25519]
  ring

private theorem twist_slope_ne {X₁ X₂ Y₁ Y₂ : Fp25519} (hne : X₁ ≠ X₂) :
    curve25519Twist.toWeierstrass.toAffine.slope X₁ X₂ Y₁ Y₂ = (Y₂ - Y₁) / (X₂ - X₁) := by
  rw [Affine.slope_of_X_ne hne]
  field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]
  ring

private theorem twist_slope_double {X Y : Fp25519} (hY : Y ≠ 0) :
    curve25519Twist.toWeierstrass.toAffine.slope X X Y Y =
      (3 * (2 * X) ^ 2 + 2 * (montgomeryA : Fp25519) * (2 * X) + 1) / (8 * Y) := by
  have hne : Y ≠ curve25519Twist.toWeierstrass.toAffine.negY X Y := by
    rw [twist_negY]
    exact fun h => mul_ne_zero two_ne_zero_fp25519 hY (by linear_combination h)
  rw [Affine.slope_of_Y_ne rfl hne]
  simp only [twist_toWeierstrass_eq, Affine.negY,
    Cslib.ForMathlib.WeierstrassCurve.ofCubic_a₁, Cslib.ForMathlib.WeierstrassCurve.ofCubic_a₂,
    Cslib.ForMathlib.WeierstrassCurve.ofCubic_a₃, Cslib.ForMathlib.WeierstrassCurve.ofCubic_a₄,
    zero_mul, sub_zero]
  field_simp [two_ne_zero_fp25519, four_ne_zero_fp25519, eight_ne_zero_fp25519, hY]
  have h2 : (2 : Fp25519) * 2⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero_fp25519
  linear_combination (16 * X * (montgomeryA : Fp25519) + 48 * X ^ 2 + 4) * h2

private theorem twist_double_u {X Y : Fp25519}
    (heq : curve25519Twist.toWeierstrass.toAffine.Equation X Y) (hY : Y ≠ 0) :
    2 * curve25519Twist.toWeierstrass.toAffine.addX X X
        (curve25519Twist.toWeierstrass.toAffine.slope X X Y Y) =
      ((2 * X) ^ 2 - 1) ^ 2 / (32 * Y ^ 2) := by
  have heq' := (twist_eq_iff X Y).mp heq
  rw [twist_two_mul_addX, twist_slope_double hY, div_pow]
  have h32 : (32 : Fp25519) * Y ^ 2 ≠ 0 := mul_ne_zero thirtytwo_ne_zero_fp25519 (pow_ne_zero 2 hY)
  have h64 : (8 * Y) ^ 2 = 2 * (32 * Y ^ 2) := by ring
  rw [h64, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero_fp25519, eq_div_iff h32, sub_mul,
    sub_mul, sub_mul, div_mul_cancel₀ _ h32]
  linear_combination -(4 * (montgomeryA : Fp25519) + 16 * X) * heq'

private theorem twist_diffAdd_u {X₂ Y₂ X₃ Y₃ : Fp25519}
    (h₂ : curve25519Twist.toWeierstrass.toAffine.Nonsingular X₂ Y₂)
    (h₃ : curve25519Twist.toWeierstrass.toAffine.Nonsingular X₃ Y₃) (hne : X₂ ≠ X₃) :
    uCoordTwist (.some X₂ Y₂ h₂ + .some X₃ Y₃ h₃) *
      uCoordTwist (.some X₃ Y₃ h₃ - .some X₂ Y₂ h₂) * (2 * X₃ - 2 * X₂) ^ 2 =
      ((2 * X₂) * (2 * X₃) - 1) ^ 2 := by
  have heq₂ := (twist_eq_iff X₂ Y₂).mp h₂.1
  have heq₃ := (twist_eq_iff X₃ Y₃).mp h₃.1
  have hsub : X₃ - X₂ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hplus : uCoordTwist (.some X₂ Y₂ h₂ + .some X₃ Y₃ h₃) =
      2 * ((Y₃ - Y₂) / (X₃ - X₂)) ^ 2 - 2 * X₂ - 2 * X₃ - (montgomeryA : Fp25519) := by
    rw [Affine.Point.add_some (fun ⟨h, _⟩ => hne h), uCoordTwist_some, twist_two_mul_addX,
      twist_slope_ne hne]
  have hminus : uCoordTwist (.some X₃ Y₃ h₃ - .some X₂ Y₂ h₂) =
      2 * ((-Y₂ - Y₃) / (X₂ - X₃)) ^ 2 - 2 * X₃ - 2 * X₂ - (montgomeryA : Fp25519) := by
    rw [sub_eq_add_neg, Affine.Point.neg_some,
      Affine.Point.add_some (fun ⟨h, _⟩ => hne.symm h), uCoordTwist_some, twist_two_mul_addX,
      twist_slope_ne hne.symm, twist_negY]
  rw [hplus, hminus]
  field_simp [hsub, sub_ne_zero.mpr hne]
  have hid : (8 * Y₂ ^ 2 + 8 * Y₃ ^ 2 -
      ((montgomeryA : Fp25519) + 2 * X₂ + 2 * X₃) * (2 * X₂ - 2 * X₃) ^ 2) ^ 2 -
      4 * (8 * Y₂ ^ 2) * (8 * Y₃ ^ 2) =
      ((2 * X₂) * (2 * X₃) - 1) ^ 2 * (2 * X₃ - 2 * X₂) ^ 2 := by
    rw [heq₂, heq₃]; ring
  apply mul_left_cancel₀ four_ne_zero_fp25519
  linear_combination hid

private def RepTwist (X Z : Fp25519) (P : TwistPoint) : Prop :=
  P.casesOn (X ≠ 0 ∧ Z = 0) fun x _ _ => Z ≠ 0 ∧ X = (2 * x) * Z

private theorem mul_inv_of_repTwist {X Z : Fp25519} {Q : TwistPoint} (h : RepTwist X Z Q) :
    X * Z⁻¹ = uCoordTwist Q := by
  cases Q with
  | zero => change X * Z⁻¹ = 0; simp [h.2]
  | some x y hns => rw [uCoordTwist_some, h.2, mul_inv_cancel_right₀ h.1]

private theorem twist_ladderDouble {X Z : Fp25519} {P : TwistPoint} (hP : RepTwist X Z P) :
    let A := X + Z; let AA := A ^ 2; let B := X - Z; let BB := B ^ 2; let E := AA - BB
    RepTwist (AA * BB) (E * (AA + (a24 : Fp25519) * E)) (P + P) := by
  intro A AA B BB E
  have hX' : AA * BB = (X ^ 2 - Z ^ 2) ^ 2 := by
    dsimp only [AA, BB, A, B]
    ring
  have hZ' : E * (AA + (a24 : Fp25519) * E) =
      4 * X * Z * (X ^ 2 + (montgomeryA : Fp25519) * X * Z + Z ^ 2) := by
    have h4a : (4 : Fp25519) * (a24 : Fp25519) + 2 = (montgomeryA : Fp25519) := by
      rw [← four_mul_a24_add_two]
      push_cast
      ring
    dsimp only [E, AA, BB, A, B]
    linear_combination 4 * X ^ 2 * Z ^ 2 * h4a
  cases P with
  | zero =>
    change RepTwist _ _ (0 + 0)
    rw [add_zero]
    exact ⟨by rw [hX']; simp [hP.1, hP.2], by rw [hZ']; simp [hP.2]⟩
  | some x y hns =>
    rcases hP with ⟨hZ0, rfl⟩
    have heq := (twist_eq_iff x y).mp hns.1
    by_cases hy : y = 0
    · rw [Affine.Point.add_of_Y_eq rfl (by rw [twist_negY, hy, neg_zero])]
      have hcub : (2 * x) * ((2 * x) ^ 2 + (montgomeryA : Fp25519) * (2 * x) + 1) = 0 := by
        linear_combination -heq + 8 * y * hy
      refine ⟨?_, by rw [hZ']; linear_combination 4 * Z ^ 4 * hcub⟩
      have hu1 : (2 * x) ^ 2 - 1 ≠ 0 := fun hu1 => by
        rcases sq_eq_one_iff.mp (sub_eq_zero.mp hu1) with h1 | h1
        · rw [h1] at hcub
          exact montgomeryA_add_two_ne_zero (by linear_combination hcub)
        · rw [h1] at hcub
          exact montgomeryA_sub_two_ne_zero (by linear_combination hcub)
      rw [hX', show ((2 * x) * Z) ^ 2 - Z ^ 2 = ((2 * x) ^ 2 - 1) * Z ^ 2 by ring]
      exact pow_ne_zero 2 (mul_ne_zero hu1 (pow_ne_zero 2 hZ0))
    · have hne : y ≠ curve25519Twist.toWeierstrass.toAffine.negY x y := by
        rw [twist_negY]
        exact fun h => mul_ne_zero two_ne_zero_fp25519 hy (by linear_combination h)
      rw [Affine.Point.add_some (fun ⟨_, h⟩ => hne h)]
      have hZval : E * (AA + (a24 : Fp25519) * E) = 32 * y ^ 2 * Z ^ 4 := by
        rw [hZ']
        linear_combination -4 * Z ^ 4 * heq
      have h32 : (32 : Fp25519) * y ^ 2 ≠ 0 :=
        mul_ne_zero thirtytwo_ne_zero_fp25519 (pow_ne_zero 2 hy)
      refine ⟨by rw [hZval]; exact mul_ne_zero h32 (pow_ne_zero 4 hZ0), ?_⟩
      change AA * BB = (2 * curve25519Twist.toWeierstrass.toAffine.addX x x
        (curve25519Twist.toWeierstrass.toAffine.slope x x y y)) * _
      rw [twist_double_u hns.1 hy, hX', hZval]
      field_simp [h32, thirtytwo_ne_zero_fp25519]

private theorem twist_diffAdd_zero_case {Xa Xb Zb u₁ x y : Fp25519}
    {hns : curve25519Twist.toWeierstrass.toAffine.Nonsingular x y}
    (hu₁ : u₁ ≠ 0) (hXa : Xa ≠ 0) (hZb : Zb ≠ 0) (hXb : Xb = (2 * x) * Zb) (hu : 2 * x = u₁) :
    RepTwist (4 * (Xa * Xb - 0 * Zb) ^ 2) (4 * u₁ * (Xa * Zb - 0 * Xb) ^ 2) (.some x y hns) := by
  rw [hXb, hu]
  refine ⟨?_, by rw [hu]; ring⟩
  rw [show Xa * Zb - 0 * (u₁ * Zb) = Xa * Zb by ring]
  exact mul_ne_zero (mul_ne_zero four_ne_zero_fp25519 hu₁) (pow_ne_zero 2 (mul_ne_zero hXa hZb))

private theorem twist_diffAdd_same_x {Z₂ Z₃ u₁ x₂ y₂ y₃ : Fp25519}
    {h₂ : curve25519Twist.toWeierstrass.toAffine.Nonsingular x₂ y₂}
    {h₃ : curve25519Twist.toWeierstrass.toAffine.Nonsingular x₂ y₃}
    (hu₁ : u₁ ≠ 0) (hZ₂ : Z₂ ≠ 0) (hZ₃ : Z₃ ≠ 0)
    (huDiff : uCoordTwist (.some x₂ y₃ h₃ - .some x₂ y₂ h₂) = u₁) :
    RepTwist (4 * ((2 * x₂) * Z₂ * ((2 * x₂) * Z₃) - Z₂ * Z₃) ^ 2)
      (4 * u₁ * ((2 * x₂) * Z₂ * Z₃ - Z₂ * ((2 * x₂) * Z₃)) ^ 2)
      (.some x₂ y₂ h₂ + .some x₂ y₃ h₃) := by
  have hveq : y₃ = y₂ ∨ y₃ = -y₂ := sq_eq_sq_iff_eq_or_eq_neg.mp <|
    mul_left_cancel₀ eight_ne_zero_fp25519 <|
      ((twist_eq_iff x₂ y₃).mp h₃.1).trans ((twist_eq_iff x₂ y₂).mp h₂.1).symm
  rcases hveq with rfl | hvn
  · exfalso
    rw [sub_self] at huDiff; exact hu₁ huDiff.symm
  · rw [Affine.Point.add_of_Y_eq rfl (by rw [twist_negY, hvn, neg_neg])]
    have hQneg : (.some x₂ y₃ h₃ : TwistPoint) = -(.some x₂ y₂ h₂) := by
      rw [Affine.Point.neg_some, Affine.Point.some.injEq]
      exact ⟨rfl, by rw [twist_negY, hvn]⟩
    have hu2_sq : (2 * x₂) ^ 2 - 1 ≠ 0 := fun hsq1 => by
      have hdbl := twist_ladderDouble (X := 2 * x₂) (Z := 1)
        (P := (.some x₂ y₂ h₂ : TwistPoint)) ⟨one_ne_zero, by ring⟩
      have h2u : uCoordTwist ((.some x₂ y₂ h₂ : TwistPoint) + .some x₂ y₂ h₂) = u₁ := by
        have h2P : -((.some x₂ y₂ h₂ : TwistPoint) + .some x₂ y₂ h₂) =
            .some x₂ y₃ h₃ - .some x₂ y₂ h₂ := by rw [hQneg]; abel
        exact (uCoordTwist_neg _).symm.trans ((congrArg uCoordTwist h2P).trans huDiff)
      have hmul := mul_inv_of_repTwist hdbl
      rw [h2u, show (2 * x₂ + 1) ^ 2 * (2 * x₂ - 1) ^ 2 = ((2 * x₂) ^ 2 - 1) ^ 2 by ring,
        hsq1, zero_pow two_ne_zero, zero_mul] at hmul
      exact hu₁ hmul.symm
    refine ⟨?_, by ring⟩
    rw [show 2 * x₂ * Z₂ * (2 * x₂ * Z₃) - Z₂ * Z₃ = ((2 * x₂) ^ 2 - 1) * (Z₂ * Z₃) by ring]
    exact mul_ne_zero four_ne_zero_fp25519
      (pow_ne_zero 2 (mul_ne_zero hu2_sq (mul_ne_zero hZ₂ hZ₃)))

private theorem twist_ladderDiffAdd {X₂ Z₂ X₃ Z₃ x₁ y₁ : Fp25519} {P Q : TwistPoint}
    (h₁ : curve25519Twist.toWeierstrass.toAffine.Nonsingular x₁ y₁) (hu₁ : 2 * x₁ ≠ 0)
    (hP : RepTwist X₂ Z₂ P) (hQ : RepTwist X₃ Z₃ Q)
    (hdiff : Q - P = .some x₁ y₁ h₁ ∨ Q - P = -(.some x₁ y₁ h₁)) :
    let A := X₂ + Z₂; let B := X₂ - Z₂; let C := X₃ + Z₃; let D := X₃ - Z₃
    let DA := D * A; let CB := C * B
    RepTwist ((DA + CB) ^ 2) ((2 * x₁) * (DA - CB) ^ 2) (P + Q) := by
  intro A B C D DA CB
  dsimp only [DA, CB, A, B, C, D]
  rw [show ((X₃ - Z₃) * (X₂ + Z₂) + (X₃ + Z₃) * (X₂ - Z₂)) ^ 2 =
        4 * (X₂ * X₃ - Z₂ * Z₃) ^ 2 by ring,
      show (2 * x₁) * ((X₃ - Z₃) * (X₂ + Z₂) - (X₃ + Z₃) * (X₂ - Z₂)) ^ 2 =
        4 * (2 * x₁) * (X₂ * Z₃ - Z₂ * X₃) ^ 2 by ring]
  have huDiff : uCoordTwist (Q - P) = 2 * x₁ :=
    hdiff.elim (fun h => h ▸ rfl) fun h => h ▸ uCoordTwist_neg _
  cases P with
  | zero =>
    change RepTwist _ _ (0 + Q)
    rw [zero_add]
    rcases hP with ⟨hX₂, rfl⟩
    cases Q with
    | zero => exact absurd ((sub_self (0 : TwistPoint) ▸ huDiff).symm) hu₁
    | some x₃ y₃ h₃ =>
      exact twist_diffAdd_zero_case hu₁ hX₂ hQ.1 hQ.2
        (by
          change uCoordTwist (.some x₃ y₃ h₃ - 0) = _ at huDiff
          simpa [uCoordTwist_some] using huDiff)
  | some x₂ y₂ h₂ =>
    cases Q with
    | zero =>
      change RepTwist _ _ (.some x₂ y₂ h₂ + 0)
      rw [add_zero]
      rcases hQ with ⟨hX₃, rfl⟩
      rw [show X₂ * X₃ - Z₂ * 0 = X₃ * X₂ - 0 * Z₂ by ring,
        show (X₂ * 0 - Z₂ * X₃) ^ 2 = (X₃ * Z₂ - 0 * X₂) ^ 2 by ring]
      exact twist_diffAdd_zero_case hu₁ hX₃ hP.1 hP.2
        (by change uCoordTwist (0 - .some x₂ y₂ h₂) = _ at huDiff
            simpa [uCoordTwist_neg, uCoordTwist_some] using huDiff)
    | some x₃ y₃ h₃ =>
      rcases hP with ⟨hZ₂, rfl⟩
      rcases hQ with ⟨hZ₃, rfl⟩
      by_cases hx23 : x₂ = x₃
      · subst hx23
        exact twist_diffAdd_same_x hu₁ hZ₂ hZ₃ huDiff
      · have hid := twist_diffAdd_u h₂ h₃ hx23
        rw [huDiff, Affine.Point.add_some (fun ⟨h, _⟩ => hx23 h), uCoordTwist_some] at hid
        rw [Affine.Point.add_some (fun ⟨h, _⟩ => hx23 h)]
        have hu23 : 2 * x₂ - 2 * x₃ ≠ 0 := by
          rw [← mul_sub]
          exact mul_ne_zero two_ne_zero_fp25519 (sub_ne_zero.mpr hx23)
        refine ⟨?_, ?_⟩
        · rw [show 2 * x₂ * Z₂ * Z₃ - Z₂ * (2 * x₃ * Z₃) = (2 * x₂ - 2 * x₃) * (Z₂ * Z₃) by ring]
          exact mul_ne_zero (mul_ne_zero four_ne_zero_fp25519 hu₁)
            (pow_ne_zero 2 (mul_ne_zero hu23 (mul_ne_zero hZ₂ hZ₃)))
        · rw [show (2 * x₂ * Z₂ * (2 * x₃ * Z₃) - Z₂ * Z₃) ^ 2 =
              (2 * x₂ * (2 * x₃) - 1) ^ 2 * (Z₂ * Z₃) ^ 2 by ring,
            show (2 * x₂ * Z₂ * Z₃ - Z₂ * (2 * x₃ * Z₃)) ^ 2 =
              (2 * x₃ - 2 * x₂) ^ 2 * (Z₂ * Z₃) ^ 2 by ring]
          linear_combination -4 * (Z₂ * Z₃) ^ 2 * hid

private def twistLadderInv (P₁ : TwistPoint) (m : ℕ) (st : LadderState) : Prop :=
  let s := cswapState st.swap st
  RepTwist (s.x2 : Fp25519) (s.z2 : Fp25519) (m • P₁) ∧
    RepTwist (s.x3 : Fp25519) (s.z3 : Fp25519) ((m + 1) • P₁)

private theorem twist_ladderStep {x₁ y₁ : Fp25519}
    (h₁ : curve25519Twist.toWeierstrass.toAffine.Nonsingular x₁ y₁) (hu₁ : 2 * x₁ ≠ 0)
    (m : ℕ) (st : LadderState) (kt : Bool)
    (hinv : twistLadderInv (.some x₁ y₁ h₁) m st) :
    twistLadderInv (.some x₁ y₁ h₁) (2 * m + kt.toNat) (ladderStep (2 * x₁).val st kt) := by
  rcases hinv with ⟨hR0, hR1⟩
  have hcast : (((2 * x₁).val : ℕ) : Fp25519) = 2 * x₁ := ZMod.natCast_zmod_val _
  have hcswap : cswapState (st.swap != kt) st = cswapState kt (cswapState st.swap st) := by
    cases st.swap <;> cases kt <;> rfl
  dsimp only [twistLadderInv, ladderStep]
  rw [hcswap]
  cases kt
  · simp only [cswapState, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, add_zero,
      natCast_fpMul, natCast_fpSq, natCast_fpAdd, natCast_fpSub, hcast]
    exact ⟨by rw [two_mul, add_nsmul]; exact twist_ladderDouble hR0,
      by
        rw [show 2 * m + 1 = m + (m + 1) by omega, add_nsmul]
        exact twist_ladderDiffAdd h₁ hu₁ hR0 hR1
          (Or.inl (by rw [add_nsmul, one_nsmul, add_sub_cancel_left]))⟩
  · simp only [cswapState, ↓reduceIte, Bool.toNat_true,
      natCast_fpMul, natCast_fpSq, natCast_fpAdd, natCast_fpSub, hcast]
    exact ⟨by
        rw [show 2 * m + 1 = (m + 1) + m by omega, add_nsmul]
        exact twist_ladderDiffAdd h₁ hu₁ hR1 hR0
          (Or.inr (by rw [add_nsmul, one_nsmul, sub_add_cancel_left])),
      by rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, add_nsmul]
         exact twist_ladderDouble hR1⟩

private theorem twist_ladderLoop {x₁ y₁ : Fp25519}
    (h₁ : curve25519Twist.toWeierstrass.toAffine.Nonsingular x₁ y₁) (hu₁ : 2 * x₁ ≠ 0) (k : ℕ) :
    ∀ (n m : ℕ) (st : LadderState),
      twistLadderInv (.some x₁ y₁ h₁) m st →
      twistLadderInv (.some x₁ y₁ h₁) (m * 2 ^ n + k % 2 ^ n)
        (ladderLoop (2 * x₁).val k n st) := by
  intro n
  induction n with
  | zero => intro m st hinv; simpa [ladderLoop, Nat.mod_one] using hinv
  | succ t ih =>
    intro m st hinv
    have htb : (k.testBit t).toNat = k / 2 ^ t % 2 := by
      rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ t) with h | h <;>
        simp [Nat.testBit_eq_decide_div_mod_eq, h]
    have hidx : (2 * m + (k.testBit t).toNat) * 2 ^ t + k % 2 ^ t =
        m * 2 ^ (t + 1) + k % 2 ^ (t + 1) := by
      rw [htb, Nat.pow_succ, Nat.mod_mul]
      ring
    rw [ladderLoop, ← hidx]
    exact ih _ _ (twist_ladderStep h₁ hu₁ m st (k.testBit t) hinv)

private theorem montgomeryLadder_eq_uCoordTwist (P : TwistPoint) (k : ℕ) :
    (montgomeryLadder k (uCoordTwist P).val : Fp25519) = uCoordTwist ((k % 2 ^ 255) • P) := by
  cases P with
  | zero =>
    change (montgomeryLadder k (0 : Fp25519).val : Fp25519) = uCoordTwist ((k % 2 ^ 255) • 0)
    simp [uCoordTwist_zero]
  | some x₁ y₁ h₁ =>
    change (montgomeryLadder k (2 * x₁).val : Fp25519) = _
    by_cases hu₁ : 2 * x₁ = 0
    · have hx0 : x₁ = 0 := (mul_eq_zero.mp hu₁).resolve_left two_ne_zero_fp25519
      subst hx0
      have hy0 : y₁ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
        simpa using (twist_eq_iff 0 y₁).mp h₁.1)).resolve_left eight_ne_zero_fp25519)
      subst hy0
      have h2 : (.some 0 0 h₁ : TwistPoint) + .some 0 0 h₁ = 0 :=
        Affine.Point.add_of_Y_eq rfl (by rw [twist_negY]; ring)
      have hord : ∀ n : ℕ, uCoordTwist (n • (.some 0 0 h₁ : TwistPoint)) = 0 := fun n => by
        have hmod : n • (.some 0 0 h₁ : TwistPoint) = (n % 2) • .some 0 0 h₁ := by
          conv_lhs => rw [← Nat.div_add_mod n 2]
          rw [add_nsmul, mul_nsmul, two_nsmul, h2, nsmul_zero, zero_add]
        rw [hmod]
        rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
          simp [h, uCoordTwist_zero, uCoordTwist_some]
      rw [mul_zero, ZMod.val_zero, montgomeryLadder_zero_right, Nat.cast_zero, hord]
    · have hinit : twistLadderInv (.some x₁ y₁ h₁) 0 ⟨1, 0, (2 * x₁).val, 1, false⟩ := by
        simp only [twistLadderInv, cswapState, Bool.false_eq_true, ↓reduceIte, zero_nsmul,
          zero_add, one_nsmul, RepTwist, Nat.cast_one, Nat.cast_zero, ZMod.natCast_zmod_val,
          mul_one]
        exact ⟨⟨one_ne_zero, trivial⟩, ⟨one_ne_zero, trivial⟩⟩
      have hloop := twist_ladderLoop h₁ hu₁ k 255 0 _ hinit
      simp only [zero_mul, zero_add] at hloop
      simp only [montgomeryLadder, Nat.mod_eq_of_lt (ZMod.val_lt _), natCast_fpMul, natCast_fpInv]
      exact mul_inv_of_repTwist hloop.1

private theorem isSquare_or_isSquare_div_two (c : Fp25519) : IsSquare c ∨ IsSquare (c / 2) := by
  by_cases hc : c = 0
  · exact Or.inl (hc ▸ IsSquare.zero)
  · have h2e : (2 : Fp25519) ^ ((p25519 - 1) / 2) = -1 :=
      euler_neg_one_of_powMod (by decide +kernel)
    have hdiv : p25519 / 2 = (p25519 - 1) / 2 := by decide
    have hc2 : (c ^ ((p25519 - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, show (p25519 - 1) / 2 * 2 = p25519 - 1 by decide]
      exact ZMod.pow_card_sub_one_eq_one hc
    rcases sq_eq_one_iff.mp hc2 with h1 | hm1
    · left
      exact (ZMod.euler_criterion p25519 hc).mpr (by rwa [hdiv])
    · right
      have hc2ne : c / 2 ≠ 0 := div_ne_zero hc two_ne_zero_fp25519
      refine (ZMod.euler_criterion p25519 hc2ne).mpr ?_
      rw [hdiv, div_pow, hm1, h2e, div_self (neg_ne_zero.mpr one_ne_zero)]

private theorem exists_point_or_twist (u : Fp25519) :
    (∃ P : curve25519.toWeierstrass.toAffine.Point, uCoord P = u) ∨
      (∃ P : TwistPoint, uCoordTwist P = u) := by
  rcases isSquare_or_isSquare_div_two (u ^ 3 + (montgomeryA : Fp25519) * u ^ 2 + u) with
    ⟨v, hv⟩ | ⟨v, hv⟩
  · left
    have hEq : curve25519.toWeierstrass.toAffine.Equation u v :=
      (Curve25519.toWeierstrass_equation_iff u v).mpr (by rw [sq, hv])
    exact ⟨.some u v (Affine.equation_iff_nonsingular.mp hEq), rfl⟩
  · right
    have hEq : curve25519Twist.Equation u v := by
      change 2 * v ^ 2 = u ^ 3 + (montgomeryA : Fp25519) * u ^ 2 + u
      rw [show v ^ 2 = v * v from sq v, ← hv, mul_div_cancel₀ _ two_ne_zero_fp25519]
    refine ⟨curve25519Twist.toWeierstrassEquiv two_ne_zero_fp25519 (.some u v hEq), ?_⟩
    rw [MontgomeryCurve.toWeierstrassEquiv_some, uCoordTwist_some]
    exact mul_div_cancel₀ u two_ne_zero_fp25519

private theorem montgomeryLadder_eq_val_of_cast {k u : ℕ} {v : Fp25519}
    (h : (montgomeryLadder k u : Fp25519) = v) : montgomeryLadder k u = v.val := by
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (montgomeryLadder_lt _ _)] at hv

/-- **Unconditional commutativity of the RFC 7748 Montgomery ladder**: for EVERY `u : ℕ` (whether
on `curve25519` or on its quadratic twist) and arbitrary scalars `a, b : ℕ`,
`montgomeryLadder a (montgomeryLadder b u) = montgomeryLadder b (montgomeryLadder a u)`. -/
theorem montgomeryLadder_comm_all (a b u : ℕ) :
    montgomeryLadder a (montgomeryLadder b u) = montgomeryLadder b (montgomeryLadder a u) := by
  have hu : (u : Fp25519).val = u % p25519 := ZMod.val_natCast (n := p25519) u
  rw [← montgomeryLadder_mod_u b u, ← montgomeryLadder_mod_u a u, ← hu]
  rcases exists_point_or_twist (u : Fp25519) with ⟨P, hP⟩ | ⟨P, hP⟩
  · rw [← hP]; exact montgomeryLadder_comm_of_point P a b
  · have hval (k : ℕ) (Q : TwistPoint) :
        montgomeryLadder k (uCoordTwist Q).val = (uCoordTwist ((k % 2 ^ 255) • Q)).val :=
      montgomeryLadder_eq_val_of_cast (montgomeryLadder_eq_uCoordTwist Q k)
    rw [← hP, hval b P, hval a ((b % 2 ^ 255) • P), hval a P, hval b ((a % 2 ^ 255) • P),
      ← mul_nsmul', ← mul_nsmul', mul_comm]

/-! ### Honest Clamped X25519 Outputs Never Yield All-Zero -/

/-- The 32-byte all-zero string rejected by X25519 `ElementToSharedSecret`
([ConnollyBarnesGrubbs2026], PR `#130` Section 4.2). -/
@[expose] def allZero32 : List Byte := List.replicate 32 0x00

private theorem encodeUCoordinate_eq_allZero32_iff (u : ℕ) :
    encodeUCoordinate u = allZero32 ↔ u % p25519 = 0 := by
  constructor
  · intro h
    have hd := congrArg decodeUCoordinate h
    have hz : decodeUCoordinate allZero32 = 0 := by decide
    rwa [decodeUCoordinate_encodeUCoordinate, hz] at hd
  · intro h
    rw [encodeUCoordinate, h]
    decide

private theorem not_ell25519_dvd_clampScalar (k : ℕ) : ¬ (ell25519 ∣ clampScalar k) := by
  obtain ⟨m, hm, hform⟩ := clampScalar_form k
  have h8 : clampScalar k = 8 * (2 ^ 251 + m) := by
    rw [hform, show (2 ^ 254 : ℕ) = 8 * 2 ^ 251 by decide]; ring
  rw [h8, ell25519_prime.dvd_mul]
  rintro (hd8 | hdm)
  · exact absurd (Nat.le_of_dvd (by decide) hd8) (by decide)
  · have hpos : 0 < 2 ^ 251 + m := by positivity
    have hlt : 2 ^ 251 + m < ell25519 := by
      have : 2 ^ 251 + 2 ^ 251 < ell25519 := by decide
      omega
    exact absurd (Nat.le_of_dvd hpos hdm) (by omega)

private theorem uCoord_toWeierstrass_eq_zero_iff_zero_or_order2 (Q : Ed25519Point) :
    uCoord (toWeierstrass Q) = 0 ↔ Q = 0 ∨ Q = order2Point := by
  constructor
  · intro h
    by_cases hy : Q.y = 1
    · left
      have hEq : -Q.x ^ 2 + Q.y ^ 2 = 1 + d25519 * Q.x ^ 2 * Q.y ^ 2 := Q.eq
      rw [hy, one_pow, mul_one] at hEq
      have hx0 : Q.x = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
        linear_combination -hEq : (1 + d25519) * Q.x ^ 2 = 0)).resolve_left one_add_d25519_ne_zero)
      exact Ed25519Point.ext hx0 hy
    · by_cases hx : Q.x = 0
      · right
        have hEq : -Q.x ^ 2 + Q.y ^ 2 = 1 + d25519 * Q.x ^ 2 * Q.y ^ 2 := Q.eq
        rw [hx, zero_pow two_ne_zero, neg_zero, zero_add, mul_zero, zero_mul, add_zero] at hEq
        have hy' : Q.y = -1 := (sq_eq_one_iff.mp hEq).resolve_left hy
        exact Ed25519Point.ext hx hy'
      · exfalso
        simp only [toWeierstrass, hy, hx, ↓reduceDIte, uCoord_some, div_eq_zero_iff] at h
        have h1my : 1 - Q.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
        have hym1 : Q.y = -1 := eq_neg_of_add_eq_zero_right (h.resolve_right h1my)
        have hEq : -Q.x ^ 2 + Q.y ^ 2 = 1 + d25519 * Q.x ^ 2 * Q.y ^ 2 := Q.eq
        rw [hym1, neg_sq, one_pow, mul_one] at hEq
        exact hx (sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
          linear_combination -hEq : (1 + d25519) * Q.x ^ 2 = 0)).resolve_left
          one_add_d25519_ne_zero))
  · rintro (rfl | rfl)
    · change uCoord (toWeierstrassAddEquiv 0) = 0
      rw [map_zero, uCoord_zero]
    · have hne : (-1 : Fp25519) ≠ 1 := fun h => two_ne_zero_fp25519 (by linear_combination -h)
      simp [toWeierstrass, order2Point, hne]

/-- **Honest X25519 shared secrets are never all-zero**: for any two byte-list secret keys
`aliceSk` and `bobSk`, RFC 7748 clamping guarantees `x25519 aliceSk (x25519KeyGen bobSk)` is
distinct from `allZero32`. -/
theorem x25519_dh_ne_allZero (aliceSk bobSk : List Byte) :
    x25519 aliceSk (x25519KeyGen bobSk) ≠ allZero32 := by
  intro hall
  simp only [x25519KeyGen, x25519, x25519Base, decodeUCoordinate_encodeUCoordinate,
    montgomeryLadder_mod_u] at hall
  have hzero := (encodeUCoordinate_eq_allZero32_iff _).mp hall
  set a := decodeScalar25519 aliceSk
  set b := decodeScalar25519 bobSk
  have ha_lt : a < 2 ^ 255 := clampScalar_lt_two_pow_255 _
  have hb_lt : b < 2 ^ 255 := clampScalar_lt_two_pow_255 _
  have h9 : (uCoord basePointWeierstrass).val = basePointU := by
    rw [basePointWeierstrass, uCoord_some, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by decide : basePointU < p25519)]
  have hval (k : ℕ) (Q : curve25519.toWeierstrass.toAffine.Point) :
      montgomeryLadder k (uCoord Q).val = (uCoord ((k % 2 ^ 255) • Q)).val :=
    montgomeryLadder_eq_val_of_cast (montgomeryLadder_eq_uCoord Q k)
  have hu0 : uCoord ((a * b) • basePointWeierstrass) = 0 := by
    rw [← h9, hval b basePointWeierstrass, hval a _, Nat.mod_eq_of_lt ha_lt,
      Nat.mod_eq_of_lt hb_lt, ← mul_nsmul', Nat.mod_eq_of_lt (ZMod.val_lt _)] at hzero
    exact ZMod.val_eq_zero _ |>.mp hzero
  rw [← toWeierstrass_basePoint, ← map_nsmul] at hu0
  have hcases := (uCoord_toWeierstrass_eq_zero_iff_zero_or_order2 _).mp hu0
  have hndvd : ¬ (ell25519 ∣ a * b) := by
    rw [ell25519_prime.dvd_mul]; push Not
    exact ⟨not_ell25519_dvd_clampScalar _, not_ell25519_dvd_clampScalar _⟩
  rcases hcases with h0 | h2
  · exact hndvd (addOrderOf_basePoint ▸ addOrderOf_dvd_of_nsmul_eq_zero h0)
  · have h20 : (2 * (a * b)) • Ed25519.basePoint = 0 := by
      rw [mul_nsmul', h2, two_nsmul]
      ext <;> simp [order2Point]
    have hdvd2 := addOrderOf_basePoint ▸ addOrderOf_dvd_of_nsmul_eq_zero h20
    rcases ell25519_prime.dvd_mul.mp hdvd2 with h2' | hab
    · exact absurd (Nat.le_of_dvd (by decide) h2') (by decide)
    · exact hndvd hab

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
  sampleSeed := sampleFixedBytes 32
  sampleScalar := sampleFixedBytesComp 32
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
  simp only [RandomScalarDistEq, sampleFixedBytes, x25519NominalGroup, ProbComp.eval_map,
    PMF.map_comp]
  congr 1
  funext b
  simp only [Function.comp_apply, FixedBytes.length_toList, ↓reduceDIte, Option.some.injEq]
  exact FixedBytes.toList_injective (FixedBytes.toList_ofListExact _ _)

/-- Exact `k = 1` Kummer-line wire characterization of `x25519NominalGroup.elementToSharedSecret`:
a 32-byte element maps to `some ss` iff its bytes equal `ss` and `ss ≠ allZero32`. -/
theorem x25519NominalGroup_elementToSharedSecret_iff (e : FixedBytes 32) (ss : List Byte) :
    x25519NominalGroup.elementToSharedSecret e = some ss ↔ e.toList = ss ∧ ss ≠ allZero32 := by
  dsimp only [x25519NominalGroup]
  by_cases h0 : e.toList = allZero32
  · simp [h0, eq_comm]
  · have hbf : (e.toList == allZero32) = false := beq_eq_false_iff_ne.mpr h0
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    exact ⟨fun h => ⟨h, h ▸ h0⟩, fun h => h.1⟩

/-! ### Curve25519 Prime-Order Subgroup Isomorphism and `k = 1` `EncodedGapDH` Bridge -/

private theorem ed25519Subgroup_le_evenSubgroup :
    AddSubgroup.zmultiples Ed25519.basePoint ≤ evenSubgroup := by
  rw [AddSubgroup.zmultiples_le]
  exact basePoint_mem_evenSubgroup

private theorem ed25519Subgroup_inter_fourTorsion {P : Ed25519Point}
    (hsub : P ∈ AddSubgroup.zmultiples Ed25519.basePoint) (h4 : P ∈ fourTorsion) : P = 0 := by
  have h4P : 4 • P = 0 := by
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h4
    rw [← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul,
      four_smul_fourTorsionPoint, zsmul_zero]
  have hellP : ell25519 • P = 0 := by
    have h0 := congrArg Subtype.val (ell25519_smul_subgroup ⟨P, hsub⟩)
    simpa only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] using h0
  have hid : ((3 * ell25519 + 1) / 4) * 4 = 3 * ell25519 + 1 := by decide
  calc P = (3 * ell25519 + 1) • P := by
        rw [add_nsmul, mul_nsmul', hellP, smul_zero, one_nsmul, zero_add]
    _ = ((3 * ell25519 + 1) / 4) • (4 • P) := by
          conv_lhs => rw [← hid, mul_nsmul']
    _ = 0 := by rw [h4P, smul_zero]

private def ed25519ToRistrettoHom : Ed25519Subgroup →+ RistrettoPoint :=
  quotientMk.comp (AddSubgroup.inclusion ed25519Subgroup_le_evenSubgroup)

private theorem ed25519ToRistrettoHom_bijective : Function.Bijective ed25519ToRistrettoHom := by
  have hinj : Function.Injective ed25519ToRistrettoHom := by
    intro P Q h
    have hsub : Q.val - P.val ∈ fourTorsion :=
      (ristrettoRel_iff_sub_mem_fourTorsion _ _).mp
        ((quotientMk_eq_iff_ristrettoRel _ _).mp h)
    have h0 := ed25519Subgroup_inter_fourTorsion (sub_mem Q.property P.property) hsub
    exact Subtype.ext (sub_eq_zero.mp h0).symm
  have _ : Finite Ed25519Subgroup :=
    Nat.finite_of_card_ne_zero (by rw [natCard_ed25519Subgroup]; exact ell25519_prime.ne_zero)
  have _ : Finite RistrettoPoint :=
    Nat.finite_of_card_ne_zero (by rw [natCard_ristrettoPoint]; exact ell25519_prime.ne_zero)
  have _ : Fintype Ed25519Subgroup := Fintype.ofFinite Ed25519Subgroup
  have _ : Fintype RistrettoPoint := Fintype.ofFinite RistrettoPoint
  have hcard : Fintype.card Ed25519Subgroup = Fintype.card RistrettoPoint := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      natCard_ed25519Subgroup, natCard_ristrettoPoint]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- Explicit additive group isomorphism between the Curve25519 prime-order subgroup
`Ed25519.Ed25519Subgroup` and `Ristretto255.RistrettoPoint`. -/
noncomputable def ed25519SubgroupEquivRistretto : Ed25519Subgroup ≃+ RistrettoPoint :=
  AddEquiv.ofBijective ed25519ToRistrettoHom ed25519ToRistrettoHom_bijective

/-- On the Curve25519 prime-order subgroup `Ed25519Subgroup`, having zero Montgomery
`u`-coordinate coincides with being the identity in `RistrettoPoint` (`order2Point` lies outside
the prime-order subgroup). -/
theorem uCoord_toWeierstrass_eq_zero_iff (P : Ed25519Subgroup) :
    uCoord (toWeierstrass P.val) = 0 ↔ ed25519SubgroupEquivRistretto P = 0 := by
  rw [map_eq_zero_iff ed25519SubgroupEquivRistretto ed25519SubgroupEquivRistretto.injective,
    uCoord_toWeierstrass_eq_zero_iff_zero_or_order2]
  constructor
  · rintro (h0 | h2)
    · exact Subtype.ext h0
    · exfalso
      have hord4 : order2Point ∈ fourTorsion := (mem_fourTorsion_iff order2Point).mpr (Or.inl rfl)
      have h0 := ed25519Subgroup_inter_fourTorsion (h2 ▸ P.property) hord4
      have hy := congrArg Ed25519Point.y h0
      simp only [order2Point, zero_y] at hy
      exact two_ne_zero_fp25519 (by linear_combination -hy)
  · intro h; left; exact congrArg Subtype.val h

/-- Zero-rejecting `SharedSecretEncoding` on `ristretto255DecodableGroupFamily`: maps the identity
`0` (whose 256-bit canonical encoding `Ristretto255.encodeBits 0` is all-zero) to `none` and every
non-identity element `P` to `some (Ristretto255.encodeBits P)`. -/
@[expose] def x25519SubgroupSharedSecretEncoding :
    SharedSecretEncoding ristretto255DecodableGroupFamily where
  toSharedSecret _ P :=
    if Ristretto255.encodeBits P == Ristretto255.encodeBits 0 then none
    else some (Ristretto255.encodeBits P)

/-- `x25519SubgroupSharedSecretEncoding` rejects a group element iff it is the identity `0`. -/
theorem x25519SubgroupSharedSecretEncoding_eq_none_iff (P : RistrettoPoint) :
    x25519SubgroupSharedSecretEncoding.toSharedSecret () P = none ↔ P = 0 := by
  dsimp only [x25519SubgroupSharedSecretEncoding]
  by_cases h0 : P = 0
  · simp [h0]
  · have hne : Ristretto255.encodeBits P ≠ Ristretto255.encodeBits 0 := fun heq =>
      h0 (Ristretto255.encodeBits_injective heq)
    simp [h0, beq_eq_false_iff_ne.mpr hne]

/-- Polynomial-time partial inverse for `x25519SubgroupSharedSecretEncoding` (`k = 1`): rejects
the all-zero identity encoding `Ristretto255.encodeBits 0` and non-canonical bit strings. -/
@[expose] def x25519SubgroupInv (q : Unit × List Bool) : Option (List Bool) :=
  if q.2 == Ristretto255.encodeBits 0 then none
  else if Ristretto255.isElemBits q then some q.2
  else none

/-- `x25519SubgroupInv` is computable in polynomial time. -/
theorem computableInPolyTime_x25519SubgroupInv :
    ComputableInPolyTime x25519SubgroupInv (encProd encUnit encBits) (encSilentOption encBits) := by
  have _ := Ristretto255.computableInPolyTime_isElemBits
  have _ : ComputableInPolyTime (fun _ : Unit × List Bool => Ristretto255.encodeBits 0)
      (encProd encUnit encBits) encBits := .const (Ristretto255.encodeBits 0)
  realize_ppt [x25519SubgroupInv]

/-- Exact characterization of `x25519SubgroupInv` against `x25519SubgroupSharedSecretEncoding`. -/
theorem x25519SubgroupInv_iff (P : RistrettoPoint) (z : List Bool) :
    x25519SubgroupSharedSecretEncoding.toSharedSecret () P = some z ↔
      x25519SubgroupInv ((), z) = some (Ristretto255.encodeBits P) := by
  dsimp only [x25519SubgroupSharedSecretEncoding, x25519SubgroupInv]
  constructor
  · intro h
    split_ifs at h with hzero
    cases h
    have hmem : Ristretto255.isElemBits ((), Ristretto255.encodeBits P) = true := by
      have his := Ristretto255.isSome_decodeBits_eq_isElemBits ((), Ristretto255.encodeBits P)
      rw [← his, Ristretto255.decodeBits_encodeBits]
      rfl
    simp [hzero, hmem]
  · intro h
    split_ifs at h with hzero his
    cases h
    simp [hzero]

/-- `k = 1` `PreimageSpec` for `x25519SubgroupSharedSecretEncoding` over
`ristretto255DecodableGroupFamily` ([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3). -/
@[expose] def x25519SubgroupPreimageSpec : x25519SubgroupSharedSecretEncoding.PreimageSpec :=
  SharedSecretEncoding.PreimageSpec.ofPartialInverse x25519SubgroupInv
    computableInPolyTime_x25519SubgroupInv fun () P z => x25519SubgroupInv_iff P z

/-- `x25519SubgroupPreimageSpec` enumerates at most `k = 1` preimage. -/
@[simp, scoped grind =] theorem x25519SubgroupPreimageSpec_maxPreimages :
    x25519SubgroupPreimageSpec.maxPreimages = 1 := rfl

/-- **Curve25519 prime-order subgroup `GapCDH → EncodedGapDH` reduction**
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3): standard `GapCDH` on
`ristretto255DecodableGroupFamily` implies `EncodedGapDH` for zero-rejecting shared-secret
extraction with `k = 1` preimage overhead (`q + 1` DDH oracle queries). -/
theorem x25519SubgroupEncodedGapDH_of_gapCDH {setup : ℕ → PMF Unit}
    (hGap : ristretto255DecodableGroupFamily.GapCDH setup) :
    EncodedGapDH ristretto255DecodableGroupFamily x25519SubgroupSharedSecretEncoding setup :=
  GapCDH.encodedGapDH hGap x25519SubgroupPreimageSpec

/-! ### Concrete Boundary Witnesses -/

private example :
    x25519NominalGroup.deserializeElement [] = none ∧
    x25519NominalGroup.elementToSharedSecret
      (FixedBytes.ofListExact allZero32 (by decide)) = none ∧
    x25519NominalGroup.dhSharedSecret allZero32
      (FixedBytes.ofListExact (List.replicate 32 0x01) (by decide)) = none ∧
    x25519SubgroupPreimageSpec.maxPreimages = 1 ∧
    (∀ dk : FixedBytes 32, x25519NominalGroup.publicKey dk = x25519KeyGen dk.toList) ∧
    (∀ sk₁ sk₂ : FixedBytes 32,
      x25519NominalGroup.dhSharedSecret (x25519NominalGroup.publicKey sk₁) sk₂ =
        x25519NominalGroup.dhSharedSecret (x25519NominalGroup.publicKey sk₂) sk₁) := by
  refine ⟨by decide, ?_, ?_, by grind, fun dk => by grind, fun sk₁ sk₂ =>
    x25519NominalGroup_lawful.dhSharedSecret_publicKey_comm trivial trivial⟩
  · simp [x25519NominalGroup]
  · have hzero : x25519 (List.replicate 32 0x01) allZero32 = allZero32 := by
      have hd : decodeUCoordinate allZero32 = 0 := by decide
      have he : encodeUCoordinate 0 = allZero32 := by decide
      simp only [x25519, hd, montgomeryLadder_zero_right, he]
    have hlen : allZero32.length = 32 := by decide
    simp only [NominalGroup.dhSharedSecret, NominalGroup.expToElem, x25519NominalGroup, hlen,
      ↓reduceDIte, Option.map_some, Option.bind_some, FixedBytes.toList_ofListExact, hzero,
      beq_self_eq_true, ↓reduceIte]

end Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete
