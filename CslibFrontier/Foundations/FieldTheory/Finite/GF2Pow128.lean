/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
import CslibFrontier.Foundations.FieldTheory.Finite.RabinCertificate
import Mathlib.Tactic.Ring

/-!
# Explicit Modulus and Fast Reduction for `BinaryField 128` (`X^128 + X^7 + X^2 + X + 1`)

Identifies the canonical degree-128 binary field `Cslib.BinaryField 128` with the AES-GCM / GHASH
and QuickSilver/FAEST quotient `𝔽₂[X] / (X^128 + X^7 + X^2 + X + 1)` (`0x87`):

1. Proves `irreducible_gf128Poly` via `Cslib.irreducible_polyOfCode_of_rabin_pow2` using
   kernel-checked `Cslib.powModCode` Frobenius evaluations and a `Cslib.mulCode` Bézout witness.
2. Certifies that every degree-128 binary polynomial with smaller code (`< 2^128 + 0x87`) is
   reducible (even codes are divisible by `X`; each of the 67 odd codes has a factor of degree
   `≤ 10`), proving `leastIrreducible 128 = gf128Poly`.
3. Equips `Cslib.BinaryField 128` with loop-free two-pass bitwise reduction `reduceGf128Code`
   on codes below `2^256` and exact `BinaryField.equivFin` coordinate laws for addition (`^^^`)
   and multiplication (`reduceGf128Code ∘ clmul`).

## Main definitions

* `Cslib.GF2Pow128.gf128ModCode`, `Cslib.GF2Pow128.gf128Poly`: defining binary polynomial code
  `2^128 + 0x87` and monic degree-128 polynomial `X^128 + X^7 + X^2 + X + 1` over `ZMod 2`.
* `Cslib.GF2Pow128.reduceGf128Code`: two-pass bitwise reduction modulo `X^128 + X^7 + X^2 + X + 1`
  sending any code `< 2^256` to its canonical representative `< 2^128`.

## Main results

* `Cslib.GF2Pow128.irreducible_gf128Poly`: Rabin irreducibility proof for `gf128Poly` over
  `ZMod 2`.
* `Cslib.GF2Pow128.leastIrreducible_128`, `Cslib.GF2Pow128.leastIrreducible_128_eq`:
  `Cslib.leastIrreducible 128 = gf128Poly = X^128 + X^7 + X^2 + X + 1`.
* `Cslib.GF2Pow128.reduceGf128Code_lt`, `Cslib.GF2Pow128.mk_polyOfCode_reduceGf128Code`: range
  and correctness of two-pass bitwise reduction modulo `gf128Poly`.
* `Cslib.GF2Pow128.val_equivFin_add_128`, `Cslib.GF2Pow128.val_equivFin_mul_128`: XOR addition
  and carryless-multiply + bitwise-reduction multiplication on `BinaryField 128` coordinates.

## References

* [M. O. Rabin, *Probabilistic Algorithms in Finite Fields*, Lemma 1 (irreducibility
  test)][Rabin1980b]
* [R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Section 3.2 (irreducible polynomials
  over finite fields)][LidlNiederreiter1997]
* `CslibFrontier.Foundations.FieldTheory.Finite.BinaryField`
* `CslibFrontier.Foundations.FieldTheory.Finite.RabinCertificate`
-/

public section

namespace Cslib.GF2Pow128

open BitString Polynomial Cslib

/-! ### Defining polynomial `X^128 + X^7 + X^2 + X + 1` -/

/-- Binary polynomial code `2^128 + 0x87` for `X^128 + X^7 + X^2 + X + 1`. -/
@[expose] def gf128ModCode : ℕ := 2 ^ 128 + 0x87

/-- Defining polynomial `X^128 + X^7 + X^2 + X + 1` over `ZMod 2`. -/
@[expose] noncomputable def gf128Poly : (ZMod 2)[X] :=
  polyOfCode gf128ModCode

/-- Explicit monomial expansion `gf128Poly = X^128 + X^7 + X^2 + X + 1`. -/
theorem gf128Poly_eq :
    gf128Poly = Polynomial.X ^ 128 + Polynomial.X ^ 7 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
  have hsplit := polyOfCode_eq_and_add_shiftRight gf128ModCode 128
  have hand : gf128ModCode &&& (2 ^ 128 - 1) = 0x87 := by decide
  have hshr : gf128ModCode >>> 128 = 1 := by decide
  have h0x87 : polyOfCode 0x87 = Polynomial.X ^ 7 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
    rw [show (0x87 : ℕ) = 2 * (2 * (2 * (2 * (2 * (2 * (2 * 1)))) + 1) + 1) + 1 by decide,
      polyOfCode_two_mul_add_one, polyOfCode_two_mul_add_one,
      polyOfCode_two_mul_add_one, polyOfCode_two_mul, polyOfCode_two_mul, polyOfCode_two_mul,
      polyOfCode_two_mul, polyOfCode_one]
    ring
  rw [gf128Poly, hsplit, hand, hshr, polyOfCode_one, mul_one, h0x87]
  ring

/-- `gf128Poly` is nonzero. -/
theorem gf128Poly_ne_zero : gf128Poly ≠ 0 :=
  (polyOfCode_ne_zero_and_natDegree (by decide : gf128ModCode ≠ 0)).1

/-- `gf128Poly` is monic over `ZMod 2`. -/
theorem monic_gf128Poly : gf128Poly.Monic :=
  monic_of_ne_zero gf128Poly_ne_zero

/-- `gf128Poly` has degree `128`. -/
theorem natDegree_gf128Poly : gf128Poly.natDegree = 128 := by
  rw [gf128Poly, natDegree_polyOfCode (by decide : gf128ModCode ≠ 0)]
  exact (Nat.log_eq_iff (by decide)).mpr ⟨by decide, by decide⟩

/-! ### Two-pass bitwise reduction modulo `gf128Poly` -/

/-- Two-pass bitwise reduction modulo `X^128 + X^7 + X^2 + X + 1`, sending any code `< 2^256` to
its canonical representative `< 2^128`. -/
@[expose] def reduceGf128Code (c : ℕ) : ℕ :=
  let step (x : ℕ) : ℕ :=
    let h := x >>> 128
    let lo := x &&& 0xffffffffffffffffffffffffffffffff
    lo ^^^ h ^^^ (h <<< 1) ^^^ (h <<< 2) ^^^ (h <<< 7)
  step (step c)

private theorem reduceGf128Code_eq (c : ℕ) :
    reduceGf128Code c = pentanomialReduce 128 1 2 7 c := rfl

/-- `reduceGf128Code` preserves polynomial classes modulo `gf128Poly`. -/
theorem mk_polyOfCode_reduceGf128Code (c : ℕ) :
    AdjoinRoot.mk gf128Poly (polyOfCode (reduceGf128Code c)) =
      AdjoinRoot.mk gf128Poly (polyOfCode c) := by
  rw [reduceGf128Code_eq]
  exact mk_polyOfCode_pentanomialReduce
    (by rw [gf128Poly_eq, pow_one] :
      gf128Poly = Polynomial.X ^ 128 + Polynomial.X ^ 7 + Polynomial.X ^ 2 + Polynomial.X ^ 1 + 1) c

/-- Any polynomial code below `2^256` reduces to a code below `2^128`. -/
theorem reduceGf128Code_lt (c : ℕ) (hc : c < 2 ^ 256) : reduceGf128Code c < 2 ^ 128 := by
  rw [reduceGf128Code_eq]
  exact pentanomialReduce_lt (by decide) (by decide) (by decide) hc

/-! ### Kernel-checked Rabin irreducibility and minimality -/

private def rabinR064Code : ℕ := 0x61651fea6b5832b944e598a795a299f6
private def rabinUCode : ℕ := 0x34f319a5fb685836214ec51f73e3547b
private def rabinVCode : ℕ := 0x9e4af928ddbc838a41a8cafd2c95b018

private theorem rabin_frob_64_code : powModCode 2 (2 ^ 64) gf128ModCode = rabinR064Code := by
  decide +kernel

private theorem rabin_frob_128_code : powModCode rabinR064Code (2 ^ 64) gf128ModCode = 2 := by
  decide +kernel

private theorem rabin_bezout_code :
    mulCode rabinUCode gf128ModCode ^^^ mulCode rabinVCode (rabinR064Code ^^^ 2) = 1 := by
  decide +kernel

/-- **Rabin irreducibility theorem for `GF(2^128)` (`0x87`)**: `X^128 + X^7 + X^2 + X + 1` is
irreducible over `𝔽₂ = ZMod 2`. -/
theorem irreducible_gf128Poly : Irreducible gf128Poly :=
  irreducible_polyOfCode_of_rabin_pow2 (e := 7) (by decide) natDegree_gf128Poly
    rabin_frob_64_code rabin_frob_128_code rabin_bezout_code

private def oddLowFactors : List ℕ :=
  [ 3, 7, 19, 3, 13, 3, 3, 11, 7, 3, 3, 25, 3, 757, 911, 3
  , 1311, 3, 3, 7, 3, 59, 61, 3, 3, 1053, 7, 3, 41, 3, 3, 47
  , 11, 3, 3, 67, 3, 7, 73, 3, 3, 87, 13, 3, 7, 3, 3, 91
  , 3, 103, 97, 3, 109, 3, 3, 7, 117, 3, 3, 115, 3, 11, 7, 3
  , 7, 3, 3 ]

private theorem oddLowFactors_ok :
    oddLowFactors.length = 67 ∧ checkOddFactors 128 11 1 oddLowFactors = true := by
  decide +kernel

/-- `Cslib.leastIrreducible 128` is `gf128Poly` (`X^128 + X^7 + X^2 + X + 1`): every degree-128
binary polynomial with a smaller code is reducible. -/
theorem leastIrreducible_128 : leastIrreducible 128 = gf128Poly :=
  leastIrreducible_eq_of_oddFactors (n := 128) (maxDeg := 11) (low := 0x87)
    (by decide) (by decide) irreducible_gf128Poly natDegree_gf128Poly
    (by rw [oddLowFactors_ok.1]) oddLowFactors_ok.2

/-- Explicit monomial formula for `Cslib.leastIrreducible 128`. -/
theorem leastIrreducible_128_eq :
    leastIrreducible 128 =
      Polynomial.X ^ 128 + Polynomial.X ^ 7 + Polynomial.X ^ 2 + Polynomial.X + 1 :=
  leastIrreducible_128.trans gf128Poly_eq

/-! ### Fast coordinate arithmetic on `Cslib.BinaryField 128` -/

/-- Addition in `BinaryField 128` corresponds to bitwise XOR on `BinaryField.equivFin`
coordinates. -/
theorem val_equivFin_add_128 (x y : BinaryField 128) :
    (BinaryField.equivFin (by decide) (x + y)).val =
      (BinaryField.equivFin (by decide) x).val ^^^ (BinaryField.equivFin (by decide) y).val :=
  val_equivFin_add (by decide) x y

/-- Multiplication in `BinaryField 128` corresponds to carryless multiplication `clmul` followed
by two-pass bitwise reduction `reduceGf128Code` on `BinaryField.equivFin` coordinates. -/
theorem val_equivFin_mul_128 (x y : BinaryField 128) :
    (BinaryField.equivFin (by decide) (x * y)).val =
      reduceGf128Code
        (clmul (BinaryField.equivFin (by decide) x).val
          (BinaryField.equivFin (by decide) y).val) :=
  val_equivFin_mul_of_reduce (by decide) reduceGf128Code reduceGf128Code_lt
    (fun c => by rw [leastIrreducible_128]; exact mk_polyOfCode_reduceGf128Code c) x y

-- Concrete reduction witnesses verifying `X^128 ≡ X^7 + X^2 + X + 1` and two-pass boundary
-- wraparound (pass 1 leaves bits in `[128, 134]`, reaching bit `134` at `1 <<< 255`).
private example : reduceGf128Code (1 <<< 128) = 0x87 := by decide
private example :
    pentanomialReduceStep 128 1 2 7 (1 <<< 254) ≥ 2 ^ 128 ∧
      reduceGf128Code (1 <<< 254) < 2 ^ 128 := by
  decide
private example :
    pentanomialReduceStep 128 1 2 7 (1 <<< 255) ≥ 2 ^ 134 ∧
      reduceGf128Code (1 <<< 255) < 2 ^ 128 := by
  decide

end Cslib.GF2Pow128
