/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
import CslibFrontier.Foundations.FieldTheory.Finite.CodeArithmetic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit Modulus and Fast Reduction for `BinaryField 128` (`X^128 + X^7 + X^2 + X + 1`)

Identifies the canonical degree-128 binary field `Cslib.BinaryField 128` with the AES-GCM / GHASH
and QuickSilver/FAEST quotient `𝔽₂[X] / (X^128 + X^7 + X^2 + X + 1)` (`0x87`):

1. Proves `irreducible_gf128Poly` via Mathlib's Rabin irreducibility test
   (`Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime'`) using kernel-checked
   modular exponentiation (`Cslib.powModCode`) and a Bézout certificate (`Cslib.mulCode`).
2. Certifies that every degree-128 binary polynomial with smaller code (`< 2^128 + 0x87`) is
   reducible (even codes are divisible by `X`; each of the 67 odd codes has a factor of degree
   `≤ 10` verified via `Cslib.powModCode` and `Cslib.modCode`), proving
   `leastIrreducible 128 = gf128Poly`.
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
* `CslibFrontier.Foundations.FieldTheory.Finite.Trinomial`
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
  have h7 : 0x87 = 2 * (2 * (2 * (2 * (2 * (2 * (2 * 1)))) + 1) + 1) + 1 := by decide
  have h0x87 : polyOfCode 0x87 = Polynomial.X ^ 7 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
    rw [h7, polyOfCode_two_mul_add_one, polyOfCode_two_mul_add_one,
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

private def reduceGf128Step (c : ℕ) : ℕ :=
  let h := c >>> 128
  let lo := c &&& 0xffffffffffffffffffffffffffffffff
  lo ^^^ h ^^^ (h <<< 1) ^^^ (h <<< 2) ^^^ (h <<< 7)

/-- Two-pass bitwise reduction modulo `X^128 + X^7 + X^2 + X + 1`, sending any code `< 2^256` to
its canonical representative `< 2^128`. -/
@[expose] def reduceGf128Code (c : ℕ) : ℕ :=
  let step (x : ℕ) : ℕ :=
    let h := x >>> 128
    let lo := x &&& 0xffffffffffffffffffffffffffffffff
    lo ^^^ h ^^^ (h <<< 1) ^^^ (h <<< 2) ^^^ (h <<< 7)
  step (step c)

private theorem reduceGf128Code_eq (c : ℕ) :
    reduceGf128Code c = reduceGf128Step (reduceGf128Step c) := rfl

private theorem gf128LowMask_eq : (0xffffffffffffffffffffffffffffffff : ℕ) = 2 ^ 128 - 1 := by
  decide

private theorem mk_polyOfCode_reduceGf128Step (c : ℕ) :
    AdjoinRoot.mk gf128Poly (polyOfCode (reduceGf128Step c)) =
      AdjoinRoot.mk gf128Poly (polyOfCode c) := by
  have hsp := polyOfCode_eq_and_add_shiftRight c 128
  have hstep : polyOfCode (reduceGf128Step c) =
      polyOfCode (c &&& 0xffffffffffffffffffffffffffffffff) +
        ((Polynomial.X : (ZMod 2)[X]) ^ 7 + Polynomial.X ^ 2 + Polynomial.X +
          (1 : (ZMod 2)[X])) *
          polyOfCode (c >>> 128) := by
    simp only [reduceGf128Step, polyOfCode_xor, polyOfCode_shiftLeft]
    ring
  have hsum : polyOfCode c =
      polyOfCode (reduceGf128Step c) + gf128Poly * polyOfCode (c >>> 128) := by
    rw [hsp, ← gf128LowMask_eq, hstep, gf128Poly_eq]
    linear_combination
      -((Polynomial.X : (ZMod 2)[X]) ^ 7 + Polynomial.X ^ 2 + Polynomial.X +
        (1 : (ZMod 2)[X])) *
        polyOfCode (c >>> 128) * CharTwo.two_eq_zero (R := (ZMod 2)[X])
  conv_rhs => rw [hsum]
  rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]

/-- `reduceGf128Code` preserves polynomial classes modulo `gf128Poly`. -/
theorem mk_polyOfCode_reduceGf128Code (c : ℕ) :
    AdjoinRoot.mk gf128Poly (polyOfCode (reduceGf128Code c)) =
      AdjoinRoot.mk gf128Poly (polyOfCode c) := by
  rw [reduceGf128Code_eq]
  exact (mk_polyOfCode_reduceGf128Step (reduceGf128Step c)).trans (mk_polyOfCode_reduceGf128Step c)

private theorem reduceGf128Step_lt_of_lt (c k : ℕ) (hk : 128 ≤ k) (hc : c < 2 ^ k) :
    reduceGf128Step c < 2 ^ (max 128 (k - 128 + 7)) := by
  dsimp only [reduceGf128Step]
  set m := max 128 (k - 128 + 7)
  have hlo : c &&& 0xffffffffffffffffffffffffffffffff < 2 ^ m := by
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    rw [gf128LowMask_eq, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt c (Nat.two_pow_pos 128)
  have hh : c >>> 128 < 2 ^ (k - 128) := by
    rw [Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ k = 2 ^ 128 * 2 ^ (k - 128) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [hpow] at hc
    exact Nat.div_lt_of_lt_mul hc
  have hltM (s : ℕ) (hs : s ≤ 7) : (c >>> 128) <<< s < 2 ^ m := by
    rw [Nat.shiftLeft_eq]
    calc (c >>> 128) * 2 ^ s < 2 ^ (k - 128) * 2 ^ s :=
        Nat.mul_lt_mul_of_pos_right hh (Nat.two_pow_pos s)
      _ ≤ 2 ^ (k - 128) * 2 ^ 7 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs)
      _ = 2 ^ (k - 128 + 7) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  have hl1 : c >>> 128 < 2 ^ m := by simpa only [Nat.shiftLeft_zero] using hltM 0 (by decide)
  exact Nat.xor_lt_two_pow
    (Nat.xor_lt_two_pow
      (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hlo hl1) (hltM 1 (by decide)))
      (hltM 2 (by decide)))
    (hltM 7 (by decide))

/-- Any polynomial code below `2^256` reduces to a code below `2^128`. -/
theorem reduceGf128Code_lt (c : ℕ) (hc : c < 2 ^ 256) : reduceGf128Code c < 2 ^ 128 := by
  have h1 : reduceGf128Step c < 2 ^ 135 := by
    simpa only [show max 128 (256 - 128 + 7) = 135 by decide] using
      reduceGf128Step_lt_of_lt c 256 (by decide) hc
  rw [reduceGf128Code_eq]
  simpa only [show max 128 (135 - 128 + 7) = 128 by decide] using
    reduceGf128Step_lt_of_lt (reduceGf128Step c) 135 (by decide) h1

/-! ### Kernel-checked Rabin irreducibility certificate -/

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

private theorem gf128_frob_64_mk :
    AdjoinRoot.mk gf128Poly (Polynomial.X ^ (2 ^ 64)) =
      AdjoinRoot.mk gf128Poly (polyOfCode rabinR064Code) := by
  have h := congrArg (fun c => AdjoinRoot.mk gf128Poly (polyOfCode c)) rabin_frob_64_code
  rw [gf128Poly, mk_polyOfCode_powModCode, polyOfCode_two, ← map_pow] at h
  exact h

private theorem gf128_frob_128_mk :
    AdjoinRoot.mk gf128Poly (Polynomial.X ^ (2 ^ 128)) = AdjoinRoot.mk gf128Poly Polynomial.X := by
  have h := congrArg (fun c => AdjoinRoot.mk gf128Poly (polyOfCode c)) rabin_frob_128_code
  rw [gf128Poly, mk_polyOfCode_powModCode, polyOfCode_two, ← gf128Poly, ← gf128_frob_64_mk,
    map_pow, ← pow_mul, ← pow_add, ← map_pow] at h
  exact h

private theorem rabin_bezout_poly :
    polyOfCode rabinUCode * gf128Poly +
      polyOfCode rabinVCode * (polyOfCode rabinR064Code + Polynomial.X) = 1 := by
  have h := congrArg polyOfCode rabin_bezout_code
  rw [polyOfCode_xor, polyOfCode_mulCode, polyOfCode_mulCode, polyOfCode_xor, polyOfCode_two,
    polyOfCode_one] at h
  exact h

/-- **Rabin irreducibility theorem for `GF(2^128)` (`0x87`)**: `X^128 + X^7 + X^2 + X + 1` is
irreducible over `𝔽₂ = ZMod 2`. -/
theorem irreducible_gf128Poly : Irreducible gf128Poly := by
  rw [Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime', natDegree_gf128Poly,
    Nat.card_zmod]
  refine ⟨by decide, ?_, ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero, map_sub, gf128_frob_128_mk, sub_self]
  · intro p hp hpdvd
    have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 7 from hpdvd))
    subst hp2
    have hdvd : gf128Poly ∣ Polynomial.X ^ (2 ^ 64) - polyOfCode rabinR064Code := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, gf128_frob_64_mk, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    have hsub : Polynomial.X ^ (2 ^ 64) - Polynomial.X =
        polyOfCode rabinR064Code + Polynomial.X + gf128Poly * q := by
      linear_combination hq - Polynomial.X * CharTwo.two_eq_zero (R := (ZMod 2)[X])
    refine ⟨polyOfCode rabinUCode - polyOfCode rabinVCode * q, polyOfCode rabinVCode, ?_⟩
    rw [show 128 / 2 = 64 by decide, hsub]
    linear_combination rabin_bezout_poly

/-! ### Minimality among degree-128 binary codes: `leastIrreducible 128 = gf128Poly` -/

private def oddLowFactors : List ℕ :=
  [ 3, 7, 19, 3, 13, 3, 3, 11, 7, 3, 3, 25, 3, 757, 911, 3
  , 1311, 3, 3, 7, 3, 59, 61, 3, 3, 1053, 7, 3, 41, 3, 3, 47
  , 11, 3, 3, 67, 3, 7, 73, 3, 3, 87, 13, 3, 7, 3, 3, 91
  , 3, 103, 97, 3, 109, 3, 3, 7, 117, 3, 3, 115, 3, 11, 7, 3
  , 7, 3, 3 ]

private def checkOddFactors : ℕ → List ℕ → Bool
  | _, [] => true
  | low, d :: rest =>
    (2 ≤ d && d < 2 ^ 11 && powModCode 2 128 d == modCode low d) &&
      checkOddFactors (low + 2) rest

private theorem oddLowFactors_ok :
    oddLowFactors.length = 67 ∧ checkOddFactors 1 oddLowFactors = true := by
  decide +kernel

private theorem not_irreducible_of_dvd_of_natDegree {f p : (ZMod 2)[X]}
    (hdvd : p ∣ f) (h1 : 1 ≤ p.natDegree) (hlt : p.natDegree < f.natDegree) :
    ¬ Irreducible f := by
  intro hirr
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at h1
    omega
  obtain ⟨q, hq⟩ := hdvd
  rcases hirr.isUnit_or_isUnit hq with hpu | hqu
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hpu
    omega
  · have hmul := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul hp0 hqu.ne_zero,
      Polynomial.natDegree_eq_zero_of_isUnit hqu, add_zero] at hmul
    omega

private theorem not_irreducible_of_small_factor {low d : ℕ} (hlow : low < 2 ^ 128)
    (hd2 : 2 ≤ d) (hd_hi : d < 2 ^ 11) (hmod : powModCode 2 128 d = modCode low d) :
    ¬ Irreducible (polyOfCode (2 ^ 128 + low)) := by
  have hd0 : d ≠ 0 := by omega
  have hm0 : 2 ^ 128 + low ≠ 0 := by omega
  have hm_eq : polyOfCode (2 ^ 128 + low) = Polynomial.X ^ 128 + polyOfCode low := by
    have hsp := polyOfCode_eq_and_add_shiftRight (2 ^ 128 + low) 128
    have hand : (2 ^ 128 + low) &&& (2 ^ 128 - 1) = low := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mod_left, Nat.mod_eq_of_lt hlow]
    have hshr : (2 ^ 128 + low) >>> 128 = 1 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.add_div_left _ (Nat.two_pow_pos 128),
        Nat.div_eq_of_lt hlow, zero_add]
    rw [hand, hshr, polyOfCode_one, mul_one] at hsp
    exact hsp.trans (add_comm _ _)
  have hpow : AdjoinRoot.mk (polyOfCode d) (Polynomial.X ^ 128) =
      AdjoinRoot.mk (polyOfCode d) (polyOfCode low) := by
    have h := congrArg (fun c => AdjoinRoot.mk (polyOfCode d) (polyOfCode c)) hmod
    rw [mk_polyOfCode_powModCode, mk_polyOfCode_modCode, polyOfCode_two, ← map_pow] at h
    exact h
  have hdvd : polyOfCode d ∣ polyOfCode (2 ^ 128 + low) := by
    rw [← AdjoinRoot.mk_eq_zero, hm_eq, map_add, hpow, ← two_mul,
      show (2 : AdjoinRoot (polyOfCode d)) = 0 by
        change AdjoinRoot.of (polyOfCode d) (2 : ZMod 2) = 0
        rw [show (2 : ZMod 2) = 0 by decide, map_zero],
      zero_mul]
  have hd1 : 1 ≤ (polyOfCode d).natDegree := by
    rw [natDegree_polyOfCode hd0]
    exact Nat.le_log_of_pow_le (by decide) (by omega)
  have hdlt : (polyOfCode d).natDegree < (polyOfCode (2 ^ 128 + low)).natDegree := by
    rw [natDegree_polyOfCode hd0, natDegree_polyOfCode hm0]
    have h1 : Nat.log 2 d < 11 := Nat.log_lt_of_lt_pow hd0 hd_hi
    have h2 : 128 ≤ Nat.log 2 (2 ^ 128 + low) := Nat.le_log_of_pow_le (by decide) (by omega)
    omega
  exact not_irreducible_of_dvd_of_natDegree hdvd hd1 hdlt

private theorem checkOddFactors_sound :
    ∀ {low : ℕ} {fs : List ℕ}, checkOddFactors low fs = true →
      ∀ k < fs.length, low + 2 * k < 2 ^ 128 → ¬ Irreducible (polyOfCode (2 ^ 128 + (low + 2 * k)))
  | _, [], _, k, hk, _ => by
    simp only [List.length_nil] at hk
    omega
  | low, d :: rest, h, 0, _, hlt => by
    simp only [checkOddFactors, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hd2, hd_hi⟩, hmod⟩, _⟩
    simpa only [mul_zero, add_zero] using
      not_irreducible_of_small_factor (by omega) hd2 hd_hi hmod
  | low, _ :: rest, h, k + 1, hk, hlt => by
    simp only [checkOddFactors, Bool.and_eq_true] at h
    have hk' : k < rest.length := by
      simp only [List.length_cons] at hk
      omega
    have ih := checkOddFactors_sound h.2 k hk' (by omega)
    simpa only [show low + 2 + 2 * k = low + 2 * (k + 1) by omega] using ih

/-- `Cslib.leastIrreducible 128` is `gf128Poly` (`X^128 + X^7 + X^2 + X + 1`): every degree-128
binary polynomial with a smaller code is reducible. -/
theorem leastIrreducible_128 : leastIrreducible 128 = gf128Poly := by
  obtain ⟨m, hm_lo, _, hm_eq, hm_min⟩ := exists_code_leastIrreducible (p := 128) (by decide)
  have hle : m ≤ gf128ModCode := by
    by_contra hgt
    exact hm_min gf128ModCode (by omega) ⟨irreducible_gf128Poly, natDegree_gf128Poly⟩
  suffices h : m = gf128ModCode by rw [hm_eq, h, gf128Poly]
  by_contra hne
  have hm_irr : Irreducible (polyOfCode m) := hm_eq ▸ irreducible_leastIrreducible 128
  have hm_deg : (polyOfCode m).natDegree = 128 := hm_eq ▸ natDegree_leastIrreducible (by decide)
  have hlow_lt : m - 2 ^ 128 < 0x87 := by
    rw [gf128ModCode] at hle hne
    omega
  have hm_split : m = 2 ^ 128 + (m - 2 ^ 128) := by omega
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (m - 2 ^ 128)
  · have hmeven : m = 2 * (2 ^ 127 + k) := by omega
    have hdvd : Polynomial.X ∣ polyOfCode m :=
      ⟨polyOfCode (2 ^ 127 + k), by rw [hmeven, polyOfCode_two_mul]⟩
    have hX1 : 1 ≤ (Polynomial.X : (ZMod 2)[X]).natDegree := by
      rw [Polynomial.natDegree_X]
    have hXlt : (Polynomial.X : (ZMod 2)[X]).natDegree < (polyOfCode m).natDegree := by
      rw [Polynomial.natDegree_X, hm_deg]
      decide
    exact not_irreducible_of_dvd_of_natDegree hdvd hX1 hXlt hm_irr
  · have hk67 : k < oddLowFactors.length := by
      rw [oddLowFactors_ok.1]
      omega
    have hnot := checkOddFactors_sound oddLowFactors_ok.2 k hk67 (by omega)
    rw [show 1 + 2 * k = m - 2 ^ 128 by omega, ← hm_split] at hnot
    exact hnot hm_irr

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
      (BinaryField.equivFin (by decide) x).val ^^^ (BinaryField.equivFin (by decide) y).val := by
  change (BitString.equivFin 128 (BinaryField.equivBits (by decide) (x + y))).val = _
  rw [map_add, BitString.val_equivFin_add]
  rfl

/-- Multiplication in `BinaryField 128` corresponds to carryless multiplication `clmul` followed
by two-pass bitwise reduction `reduceGf128Code` on `BinaryField.equivFin` coordinates. -/
theorem val_equivFin_mul_128 (x y : BinaryField 128) :
    (BinaryField.equivFin (by decide) (x * y)).val =
      reduceGf128Code
        (clmul (BinaryField.equivFin (by decide) x).val
          (BinaryField.equivFin (by decide) y).val) := by
  have hred : reduceGf128Code
      (clmul (BinaryField.equivFin (by decide) x).val
        (BinaryField.equivFin (by decide) y).val) < 2 ^ 128 :=
    reduceGf128Code_lt _
      (clmul_lt_two_pow_two_mul (BinaryField.equivFin (by decide) x).isLt
        (BinaryField.equivFin (by decide) y).isLt)
  have hmk : ∀ c,
      AdjoinRoot.mk (leastIrreducible 128) (polyOfCode (reduceGf128Code c)) =
        AdjoinRoot.mk (leastIrreducible 128) (polyOfCode c) := by
    rw [leastIrreducible_128]
    exact mk_polyOfCode_reduceGf128Code
  conv_lhs =>
    rw [← BinaryField.mk_polyOfCode_val_equivFin (by decide) x,
      ← BinaryField.mk_polyOfCode_val_equivFin (by decide) y]
  rw [← map_mul, ← polyOfCode_clmul, ← hmk, BinaryField.val_equivFin_mk_polyOfCode (by decide) hred]

-- Concrete reduction witnesses verifying `X^128 ≡ X^7 + X^2 + X + 1` and two-pass boundary
-- wraparound (pass 1 leaves bits in `[128, 134]`, reaching bit `134` at `1 <<< 255`).
private example : reduceGf128Code (1 <<< 128) = 0x87 := by decide
private example :
    reduceGf128Step (1 <<< 254) ≥ 2 ^ 128 ∧ reduceGf128Code (1 <<< 254) < 2 ^ 128 := by
  decide
private example :
    reduceGf128Step (1 <<< 255) ≥ 2 ^ 134 ∧ reduceGf128Code (1 <<< 255) < 2 ^ 128 := by
  decide

end Cslib.GF2Pow128
