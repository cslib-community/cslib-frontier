/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit Modulus and Fast Reduction for `BinaryField 128` (`X^128 + X^7 + X^2 + X + 1`)

Identifies the canonical degree-128 binary field `Cslib.BinaryField 128` with the AES-GCM / GHASH
and QuickSilver/FAEST quotient `𝔽₂[X] / (X^128 + X^7 + X^2 + X + 1)` (`0x87`):

1. Proves `irreducible_gf128Poly` via Mathlib's Rabin irreducibility test
   (`Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime'`) using kernel-checked
   divide-and-conquer Frobenius squaring and a Bézout certificate.
2. Certifies that every degree-128 binary polynomial with smaller code (`< 2^128 + 0x87`) is
   reducible (even codes are divisible by `X`; each of the 67 odd codes has a factor of degree
   `≤ 10` verified via 7 modular squarings), proving `leastIrreducible 128 = gf128Poly`.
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
    reduceGf128Step c < 2 ^ (max 128 (k - 128 + 8)) := by
  dsimp only [reduceGf128Step]
  have hlo : c &&& 0xffffffffffffffffffffffffffffffff < 2 ^ 128 := by
    rw [gf128LowMask_eq, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt c (Nat.two_pow_pos 128)
  have hh : c >>> 128 < 2 ^ (k - 128) := by
    rw [Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ k = 2 ^ 128 * 2 ^ (k - 128) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [hpow] at hc
    exact Nat.div_lt_of_lt_mul hc
  have hltM (s : ℕ) (hs : s ≤ 7) : (c >>> 128) <<< s < 2 ^ (k - 128 + 8) := by
    rw [Nat.shiftLeft_eq]
    calc (c >>> 128) * 2 ^ s < 2 ^ (k - 128) * 2 ^ s :=
        Nat.mul_lt_mul_of_pos_right hh (Nat.two_pow_pos s)
      _ ≤ 2 ^ (k - 128) * 2 ^ 8 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 2 ^ (k - 128 + 8) := (pow_add 2 _ _).symm
  set m := max 128 (k - 128 + 8)
  have hm1 : 2 ^ 128 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  have hm2 : 2 ^ (k - 128 + 8) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  have hl0 : c &&& 0xffffffffffffffffffffffffffffffff < 2 ^ m := lt_of_lt_of_le hlo hm1
  have hl1 : c >>> 128 < 2 ^ m :=
    lt_of_lt_of_le (by simpa only [Nat.shiftLeft_zero] using hltM 0 (by decide)) hm2
  have hl2 : (c >>> 128) <<< 1 < 2 ^ m := lt_of_lt_of_le (hltM 1 (by decide)) hm2
  have hl3 : (c >>> 128) <<< 2 < 2 ^ m := lt_of_lt_of_le (hltM 2 (by decide)) hm2
  have hl4 : (c >>> 128) <<< 7 < 2 ^ m := lt_of_lt_of_le (hltM 7 (by decide)) hm2
  exact Nat.xor_lt_two_pow
    (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hl0 hl1) hl2) hl3) hl4

/-- Any polynomial code below `2^256` reduces to a code below `2^128`. -/
theorem reduceGf128Code_lt (c : ℕ) (hc : c < 2 ^ 256) : reduceGf128Code c < 2 ^ 128 := by
  have h1 : reduceGf128Step c < 2 ^ 136 := by
    simpa only [show max 128 (256 - 128 + 8) = 136 by decide] using
      reduceGf128Step_lt_of_lt c 256 (by decide) hc
  rw [reduceGf128Code_eq]
  simpa only [show max 128 (136 - 128 + 8) = 128 by decide] using
    reduceGf128Step_lt_of_lt (reduceGf128Step c) 136 (by decide) h1

/-! ### Kernel-checked Rabin irreducibility certificate -/

private def sqPow2 : ℕ → ℕ → ℕ
  | 0, n => n &&& 1
  | d + 1, n =>
    if n == 0 then 0
    else
      let w := 1 <<< d
      sqPow2 d (n &&& ((1 <<< w) - 1)) ^^^ (sqPow2 d (n >>> w) <<< (2 * w))

private def clmulPow2 : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if b &&& 1 == 1 then a else 0
  | d + 1, a, b =>
    if b == 0 then 0
    else
      let w := 1 <<< d
      clmulPow2 d a (b &&& ((1 <<< w) - 1)) ^^^ (clmulPow2 d a (b >>> w) <<< w)

private def sqPow2Steps : ℕ → ℕ → ℕ
  | 0, x => reduceGf128Code (sqPow2 7 x)
  | k + 1, x => sqPow2Steps k (sqPow2Steps k x)

private theorem sqPow2_lt (d n : ℕ) : sqPow2 d n < 2 ^ (2 * 2 ^ d) := by
  induction d generalizing n with
  | zero =>
    rw [sqPow2, Nat.and_one_is_mod]
    have := Nat.mod_lt n (by decide : 0 < 2)
    omega
  | succ d ih =>
    dsimp only [sqPow2]
    split_ifs
    · positivity
    · have hw : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
      have hpow : 2 * 2 ^ (d + 1) = 2 * 2 ^ d + 2 * 2 ^ d := by ring
      have hlo : sqPow2 d (n &&& ((1 <<< (1 <<< d)) - 1)) < 2 ^ (2 * 2 ^ (d + 1)) :=
        lt_of_lt_of_le (ih _) (Nat.pow_le_pow_right (by decide) (by omega))
      have hhi : sqPow2 d (n >>> (1 <<< d)) <<< (2 * (1 <<< d)) < 2 ^ (2 * 2 ^ (d + 1)) := by
        rw [hw, Nat.shiftLeft_eq, hpow, pow_add]
        exact Nat.mul_lt_mul_of_pos_right (ih _) (Nat.two_pow_pos _)
      exact Nat.xor_lt_two_pow hlo hhi

private theorem splitPow2_bounds (d n : ℕ) (hn : n < 2 ^ (2 ^ (d + 1))) :
    1 <<< d = 2 ^ d ∧
      (1 <<< (2 ^ d)) - 1 = 2 ^ (2 ^ d) - 1 ∧
      n &&& (2 ^ (2 ^ d) - 1) < 2 ^ (2 ^ d) ∧
      n >>> (2 ^ d) < 2 ^ (2 ^ d) := by
  have hw : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
  have hmask : (1 <<< (2 ^ d)) - 1 = 2 ^ (2 ^ d) - 1 := by rw [Nat.shiftLeft_eq, one_mul]
  have hlo : n &&& (2 ^ (2 ^ d) - 1) < 2 ^ (2 ^ d) := by
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hhi : n >>> (2 ^ d) < 2 ^ (2 ^ d) := by
    rw [Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ (2 ^ (d + 1)) = 2 ^ (2 ^ d) * 2 ^ (2 ^ d) := by
      rw [← pow_add, pow_succ, mul_two]
    exact Nat.div_lt_of_lt_mul (hpow ▸ hn)
  exact ⟨hw, hmask, hlo, hhi⟩

private theorem polyOfCode_sqPow2 (d n : ℕ) (hn : n < 2 ^ (2 ^ d)) :
    polyOfCode (sqPow2 d n) = (polyOfCode n) ^ 2 := by
  induction d generalizing n with
  | zero =>
    rw [sqPow2, Nat.and_one_is_mod]
    have h01 : n = 0 ∨ n = 1 := by omega
    rcases h01 with rfl | rfl <;> simp only [Nat.zero_mod, Nat.one_mod, polyOfCode_zero,
      polyOfCode_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow]
  | succ d ih =>
    dsimp only [sqPow2]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte, polyOfCode_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
    · obtain ⟨hw, hmask, hlo, hhi⟩ := splitPow2_bounds d n hn
      have hbeq : (n == 0) = false := beq_false_of_ne hn0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hw, hmask, polyOfCode_xor,
        polyOfCode_shiftLeft, ih _ hlo, ih _ hhi]
      rw [polyOfCode_eq_and_add_shiftRight n (2 ^ d),
        show (Polynomial.X : (ZMod 2)[X]) ^ (2 * 2 ^ d) = (Polynomial.X ^ (2 ^ d)) ^ 2 by
          rw [mul_comm, pow_mul]]
      linear_combination
        -(polyOfCode (n &&& (2 ^ 2 ^ d - 1)) * Polynomial.X ^ (2 ^ d) * polyOfCode (n >>> 2 ^ d) *
          CharTwo.two_eq_zero (R := (ZMod 2)[X]))

private theorem polyOfCode_clmulPow2 (d a b : ℕ) (hb : b < 2 ^ (2 ^ d)) :
    polyOfCode (clmulPow2 d a b) = polyOfCode a * polyOfCode b := by
  induction d generalizing b with
  | zero =>
    dsimp only [clmulPow2]
    have h01 : b = 0 ∨ b = 1 := by omega
    rcases h01 with rfl | rfl
    · simp only [show (0 &&& 1 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
        polyOfCode_zero, mul_zero]
    · simp only [show (1 &&& 1 == 1) = true by decide, ↓reduceIte, polyOfCode_one, mul_one]
  | succ d ih =>
    dsimp only [clmulPow2]
    by_cases hb0 : b = 0
    · subst hb0
      simp only [beq_self_eq_true, ↓reduceIte, polyOfCode_zero, mul_zero]
    · obtain ⟨hw, hmask, hlo, hhi⟩ := splitPow2_bounds d b hb
      have hbeq : (b == 0) = false := beq_false_of_ne hb0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hw, hmask, polyOfCode_xor,
        polyOfCode_shiftLeft, ih _ hlo, ih _ hhi]
      rw [polyOfCode_eq_and_add_shiftRight b (2 ^ d)]
      ring

private theorem sqPow2Steps_lt (k x : ℕ) : sqPow2Steps k x < 2 ^ 128 := by
  induction k generalizing x with
  | zero =>
    exact reduceGf128Code_lt _ (by simpa only [show 2 * 2 ^ 7 = 256 by decide] using sqPow2_lt 7 x)
  | succ k ih => exact ih _

private theorem mk_polyOfCode_sqPow2Steps (k x : ℕ) (hx : x < 2 ^ 128) :
    AdjoinRoot.mk gf128Poly (polyOfCode (sqPow2Steps k x)) =
      (AdjoinRoot.mk gf128Poly (polyOfCode x)) ^ (2 ^ (2 ^ k)) := by
  induction k generalizing x with
  | zero =>
    rw [sqPow2Steps, mk_polyOfCode_reduceGf128Code, polyOfCode_sqPow2 7 x hx, map_pow]
    norm_num
  | succ k ih =>
    rw [sqPow2Steps, ih _ (sqPow2Steps_lt k x), ih x hx, ← pow_mul, ← pow_add, ← two_mul,
      ← pow_succ']

private def checkSqChain (step : ℕ → ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | cur, nxt :: rest => (step cur == nxt) && checkSqChain step nxt rest

private theorem mk_polyOfCode_checkSqChain {k : ℕ} :
    ∀ {x : ℕ} {xs : List ℕ}, x < 2 ^ 128 →
      checkSqChain (sqPow2Steps k) x xs = true →
      AdjoinRoot.mk gf128Poly (polyOfCode (xs.getLastD x)) =
        (AdjoinRoot.mk gf128Poly (polyOfCode x)) ^ (2 ^ (xs.length * 2 ^ k))
  | x, [], _, _ => by simp only [List.getLastD_nil, List.length_nil, zero_mul, pow_zero, pow_one]
  | x, y :: ys, hx, h => by
    simp only [checkSqChain, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hxy, hrest⟩
    have hy : y < 2 ^ 128 := hxy ▸ sqPow2Steps_lt k x
    have ih := mk_polyOfCode_checkSqChain hy hrest
    rw [List.getLastD_cons, ih, ← hxy, mk_polyOfCode_sqPow2Steps k x hx, ← pow_mul, ← pow_add,
      List.length_cons, Nat.add_mul, one_mul, Nat.add_comm]

private def rabinR064Code : ℕ := 0x61651fea6b5832b944e598a795a299f6
private def rabinUCode : ℕ := 0x34f319a5fb685836214ec51f73e3547b
private def rabinVCode : ℕ := 0x9e4af928ddbc838a41a8cafd2c95b018

private def rabinLoChain : List ℕ :=
  [ 0x00000000000000000000000000004015, 0x1001001111110961118fe6196978ef70
  , 0xc7f8a41756ad614d1a97936b620f481d, 0x782d0a995dd3b01821777af80695052a
  , 0x1854548bb6f4de8e1794c9c6116bca12, 0xe316b61772920218fe1d7816d9eb81fd
  , 0x740252435434bd93e213b075ac781973, rabinR064Code ]

private def rabinHiChain : List ℕ :=
  [ 0xcafd0f1dee4b13f4f9104edc7cd7c419, 0x79a3d532b4dca977042a87c2811ee47a
  , 0x92c0cf343ae063ad494fdfab6df42306, 0x40e2dfc1450698cadca8758ed620dd7b
  , 0x18fb3bc896b15739aba9209e72802626, 0xc77a431b17442dc246bdf85b5f5764d5
  , 0x0821656934ab0df98a24abe27faf17b9, 2 ]

private theorem rabinLoChain_ok : checkSqChain (sqPow2Steps 3) 2 rabinLoChain = true := by
  decide

private theorem rabinHiChain_ok :
    checkSqChain (sqPow2Steps 3) rabinR064Code rabinHiChain = true := by
  decide

private theorem rabin_bezout_code :
    clmulPow2 8 rabinUCode gf128ModCode ^^^ clmulPow2 8 rabinVCode (rabinR064Code ^^^ 2) = 1 := by
  decide

private theorem gf128_frob_64_mk :
    AdjoinRoot.mk gf128Poly (Polynomial.X ^ (2 ^ 64)) =
      AdjoinRoot.mk gf128Poly (polyOfCode rabinR064Code) := by
  have h := mk_polyOfCode_checkSqChain (k := 3) (by decide : 2 < 2 ^ 128) rabinLoChain_ok
  rw [show rabinLoChain.getLastD 2 = rabinR064Code by decide,
    show rabinLoChain.length * 2 ^ 3 = 64 by decide, polyOfCode_two, ← map_pow] at h
  exact h.symm

private theorem gf128_frob_128_mk :
    AdjoinRoot.mk gf128Poly (Polynomial.X ^ (2 ^ 128)) = AdjoinRoot.mk gf128Poly Polynomial.X := by
  have h := mk_polyOfCode_checkSqChain (k := 3) (by decide : rabinR064Code < 2 ^ 128)
    rabinHiChain_ok
  rw [show rabinHiChain.getLastD rabinR064Code = 2 by decide,
    show rabinHiChain.length * 2 ^ 3 = 64 by decide, polyOfCode_two, ← gf128_frob_64_mk,
    map_pow, ← pow_mul, ← pow_add, ← map_pow] at h
  exact h.symm

private theorem rabin_bezout_poly :
    polyOfCode rabinUCode * gf128Poly +
      polyOfCode rabinVCode * (polyOfCode rabinR064Code + Polynomial.X) = 1 := by
  have h := congrArg polyOfCode rabin_bezout_code
  rw [polyOfCode_xor, polyOfCode_clmulPow2 8 _ _ (by decide),
    polyOfCode_clmulPow2 8 _ _ (by decide), polyOfCode_xor, polyOfCode_two, polyOfCode_one] at h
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

private def redSmallAux (d deg : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x =>
    let s := fuel + deg
    let y := if (x >>> s) &&& 1 == 1 then x ^^^ (d <<< fuel) else x
    match y with
    | 0 => 0
    | n + 1 => redSmallAux d deg fuel (n + 1)

private theorem mk_polyOfCode_redSmallAux (d deg : ℕ) :
    ∀ fuel x, AdjoinRoot.mk (polyOfCode d) (polyOfCode (redSmallAux d deg fuel x)) =
      AdjoinRoot.mk (polyOfCode d) (polyOfCode x)
  | 0, _ => rfl
  | fuel + 1, x => by
    dsimp only [redSmallAux]
    set y := if (x >>> (fuel + deg)) &&& 1 == 1 then x ^^^ (d <<< fuel) else x
    have hy : AdjoinRoot.mk (polyOfCode d) (polyOfCode y) =
        AdjoinRoot.mk (polyOfCode d) (polyOfCode x) := by
      dsimp only [y]
      split_ifs
      · rw [polyOfCode_xor, polyOfCode_shiftLeft, map_add, map_mul, AdjoinRoot.mk_self, mul_zero,
          add_zero]
      · rfl
    cases hy0 : y with
    | zero => simpa only [hy0] using hy
    | succ n => rw [mk_polyOfCode_redSmallAux d deg fuel, ← hy0, hy]

private theorem redSmallAux_lt (d deg : ℕ) (hd_lo : 2 ^ deg ≤ d) (hd_hi : d < 2 ^ (deg + 1)) :
    ∀ fuel x, x < 2 ^ (fuel + deg) → redSmallAux d deg fuel x < 2 ^ deg
  | 0, x, hx => by simpa only [redSmallAux, zero_add] using hx
  | fuel + 1, x, hx => by
    dsimp only [redSmallAux]
    set s := fuel + deg
    set y := if (x >>> s) &&& 1 == 1 then x ^^^ (d <<< fuel) else x
    have hy_lt : y < 2 ^ s := by
      have hs1 : fuel + 1 + deg = s + 1 := by omega
      have hxs1 : x < 2 ^ (s + 1) := hs1 ▸ hx
      set q := x >>> s
      have hdiv_lt : q < 2 := by
        dsimp only [q]
        rw [Nat.shiftRight_eq_div_pow]
        rw [pow_succ] at hxs1
        exact Nat.div_lt_of_lt_mul (by omega)
      have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
      change (if q &&& 1 == 1 then x ^^^ (d <<< fuel) else x) < 2 ^ s
      split_ifs with hbit
      · have hx1 : q = 1 := by
          rw [beq_iff_eq, Nat.and_one_is_mod, Nat.mod_eq_of_lt hdiv_lt] at hbit
          exact hbit
        have hd1 : (d <<< fuel) >>> s = 1 := by
          rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
            show 2 ^ s = 2 ^ deg * 2 ^ fuel by rw [← pow_add, Nat.add_comm],
            Nat.mul_div_mul_right _ _ (Nat.two_pow_pos fuel)]
          exact Nat.div_eq_of_lt_le (by omega) (by rw [pow_succ, mul_comm] at hd_hi; omega)
        have hshr0 : (x ^^^ (d <<< fuel)) >>> s = 0 := by
          rw [Nat.shiftRight_xor_distrib, show x >>> s = q from rfl, hx1, hd1, Nat.xor_self]
        rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at hshr0
        omega
      · have hx0 : q = 0 := by
          rw [beq_iff_eq, Nat.and_one_is_mod, Nat.mod_eq_of_lt hdiv_lt] at hbit
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hdiv_lt) with hq | hq
          · exact hq
          · exact absurd hq hbit
        have hx0' : x >>> s = 0 := hx0
        rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at hx0'
        omega
    cases hy0 : y with
    | zero => exact Nat.two_pow_pos deg
    | succ n => exact redSmallAux_lt d deg hd_lo hd_hi fuel (n + 1) (hy0 ▸ hy_lt)

private def sqSmallN (d deg : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x =>
    match redSmallAux d deg (32 - deg) (sqPow2 4 x) with
    | 0 => 0
    | n + 1 => sqSmallN d deg k (n + 1)

private theorem mk_polyOfCode_sqSmallN (d deg : ℕ) (h10 : deg ≤ 10)
    (hd_lo : 2 ^ deg ≤ d) (hd_hi : d < 2 ^ (deg + 1)) :
    ∀ k x, x < 2 ^ 16 →
      AdjoinRoot.mk (polyOfCode d) (polyOfCode (sqSmallN d deg k x)) =
        (AdjoinRoot.mk (polyOfCode d) (polyOfCode x)) ^ (2 ^ k)
  | 0, x, _ => by simp only [sqSmallN, pow_zero, pow_one]
  | k + 1, x, hx => by
    have hred_lt : redSmallAux d deg (32 - deg) (sqPow2 4 x) < 2 ^ 16 := by
      have hlt : redSmallAux d deg (32 - deg) (sqPow2 4 x) < 2 ^ deg :=
        redSmallAux_lt d deg hd_lo hd_hi (32 - deg) (sqPow2 4 x) (by
          rw [Nat.sub_add_cancel (by omega)]
          simpa only [show 2 * 2 ^ 4 = 32 by decide] using sqPow2_lt 4 x)
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
    have hsq : AdjoinRoot.mk (polyOfCode d)
        (polyOfCode (redSmallAux d deg (32 - deg) (sqPow2 4 x))) =
        (AdjoinRoot.mk (polyOfCode d) (polyOfCode x)) ^ 2 := by
      rw [mk_polyOfCode_redSmallAux, polyOfCode_sqPow2 4 x hx, map_pow]
    dsimp only [sqSmallN]
    cases h0 : redSmallAux d deg (32 - deg) (sqPow2 4 x) with
    | zero =>
      rw [h0, polyOfCode_zero, map_zero] at hsq
      rw [polyOfCode_zero, map_zero, pow_succ, mul_comm (2 ^ k), pow_mul, ← hsq,
        zero_pow (by positivity)]
    | succ n =>
      rw [mk_polyOfCode_sqSmallN d deg h10 hd_lo hd_hi k (n + 1) (h0 ▸ hred_lt), ← h0, hsq,
        ← pow_mul, mul_comm 2, ← pow_succ]

private def powX128Mod (d deg : ℕ) : ℕ :=
  sqSmallN d deg 7 (redSmallAux d deg 16 2)

private def oddLowFactors : List (ℕ × ℕ) :=
  [ (3, 1), (7, 2), (19, 4), (3, 1), (13, 3), (3, 1), (3, 1), (11, 3)
  , (7, 2), (3, 1), (3, 1), (25, 4), (3, 1), (757, 9), (911, 9), (3, 1)
  , (1311, 10), (3, 1), (3, 1), (7, 2), (3, 1), (59, 5), (61, 5), (3, 1)
  , (3, 1), (1053, 10), (7, 2), (3, 1), (41, 5), (3, 1), (3, 1), (47, 5)
  , (11, 3), (3, 1), (3, 1), (67, 6), (3, 1), (7, 2), (73, 6), (3, 1)
  , (3, 1), (87, 6), (13, 3), (3, 1), (7, 2), (3, 1), (3, 1), (91, 6)
  , (3, 1), (103, 6), (97, 6), (3, 1), (109, 6), (3, 1), (3, 1), (7, 2)
  , (117, 6), (3, 1), (3, 1), (115, 6), (3, 1), (11, 3), (7, 2), (3, 1)
  , (7, 2), (3, 1), (3, 1) ]

private def checkOddFactors : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | low, (d, deg) :: rest =>
    (1 ≤ deg && deg ≤ 10 && (1 <<< deg) ≤ d && d < (1 <<< (deg + 1)) &&
      powX128Mod d deg == redSmallAux d deg 16 low) &&
      checkOddFactors (low + 2) rest

private theorem oddLowFactors_ok :
    oddLowFactors.length = 67 ∧ checkOddFactors 1 oddLowFactors = true := by
  decide

private theorem not_irreducible_of_small_factor {low d deg : ℕ} (hlow : low < 2 ^ 128)
    (h1 : 1 ≤ deg) (h10 : deg ≤ 10) (hd_lo : 2 ^ deg ≤ d) (hd_hi : d < 2 ^ (deg + 1))
    (hmod : powX128Mod d deg = redSmallAux d deg 16 low) :
    ¬ Irreducible (polyOfCode (2 ^ 128 + low)) := by
  have hd0 : d ≠ 0 := by have := Nat.two_pow_pos deg; omega
  have hm0 : 2 ^ 128 + low ≠ 0 := by positivity
  have hm_eq : polyOfCode (2 ^ 128 + low) = Polynomial.X ^ 128 + polyOfCode low := by
    have hsp := polyOfCode_eq_and_add_shiftRight (2 ^ 128 + low) 128
    have hand : (2 ^ 128 + low) &&& (2 ^ 128 - 1) = low := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mod_left, Nat.mod_eq_of_lt hlow]
    have hshr : (2 ^ 128 + low) >>> 128 = 1 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.add_div_left _ (Nat.two_pow_pos 128),
        Nat.div_eq_of_lt hlow, zero_add]
    rw [hand, hshr, polyOfCode_one, mul_one] at hsp
    exact hsp.trans (add_comm _ _)
  have h2lt : redSmallAux d deg 16 2 < 2 ^ 16 := by
    have hlt := redSmallAux_lt d deg hd_lo hd_hi 16 2
      (lt_of_lt_of_le (by decide : 2 < 2 ^ 16) (Nat.pow_le_pow_right (by decide) (by omega)))
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
  have hpow : AdjoinRoot.mk (polyOfCode d) (Polynomial.X ^ 128) =
      AdjoinRoot.mk (polyOfCode d) (polyOfCode low) := by
    have h := mk_polyOfCode_sqSmallN d deg h10 hd_lo hd_hi 7 (redSmallAux d deg 16 2) h2lt
    rw [← powX128Mod, hmod, mk_polyOfCode_redSmallAux, mk_polyOfCode_redSmallAux,
      polyOfCode_two, ← map_pow] at h
    exact h.symm
  have hdvd : polyOfCode d ∣ polyOfCode (2 ^ 128 + low) := by
    rw [← AdjoinRoot.mk_eq_zero, hm_eq, map_add, hpow, ← two_mul,
      show (2 : AdjoinRoot (polyOfCode d)) = 0 by
        change AdjoinRoot.of (polyOfCode d) (2 : ZMod 2) = 0
        rw [show (2 : ZMod 2) = 0 by decide, map_zero],
      zero_mul]
  have hd_deg : (polyOfCode d).natDegree = deg := by
    rw [natDegree_polyOfCode hd0]
    exact (Nat.log_eq_iff (Or.inr ⟨by decide, hd0⟩)).mpr ⟨hd_lo, hd_hi⟩
  have hm_deg : (polyOfCode (2 ^ 128 + low)).natDegree = 128 := by
    rw [natDegree_polyOfCode hm0]
    exact (Nat.log_eq_iff (Or.inr ⟨by decide, hm0⟩)).mpr ⟨by omega, by omega⟩
  intro hirr
  obtain ⟨q, hq⟩ := hdvd
  rcases hirr.isUnit_or_isUnit hq with hdu | hqu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hdu; omega
  · have hq0 : q ≠ 0 := hqu.ne_zero
    have hd_ne : polyOfCode d ≠ 0 := (polyOfCode_ne_zero_and_natDegree hd0).1
    have hmul_deg := congrArg Polynomial.natDegree hq
    rw [hm_deg, Polynomial.natDegree_mul hd_ne hq0, hd_deg,
      Polynomial.natDegree_eq_zero_of_isUnit hqu, add_zero] at hmul_deg
    omega

private theorem checkOddFactors_sound :
    ∀ {low : ℕ} {fs : List (ℕ × ℕ)}, checkOddFactors low fs = true →
      ∀ k < fs.length, low + 2 * k < 2 ^ 128 → ¬ Irreducible (polyOfCode (2 ^ 128 + (low + 2 * k)))
  | _, [], _, k, hk, _ => by simp only [List.length_nil] at hk; omega
  | low, (d, deg) :: rest, h, 0, _, hlt => by
    simp only [checkOddFactors, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Nat.shiftLeft_eq, one_mul] at h
    rcases h with ⟨⟨⟨⟨⟨h1, h10⟩, hd_lo⟩, hd_hi⟩, hmod⟩, _⟩
    simpa only [mul_zero, add_zero] using
      not_irreducible_of_small_factor (by omega) h1 h10 hd_lo hd_hi hmod
  | low, _ :: rest, h, k + 1, hk, hlt => by
    simp only [checkOddFactors, Bool.and_eq_true] at h
    have ih := checkOddFactors_sound h.2 k (by simp only [List.length_cons] at hk; omega) (by omega)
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
  have hlow_lt : m - 2 ^ 128 < 0x87 := by rw [gf128ModCode] at hle hne; omega
  have hm_split : m = 2 ^ 128 + (m - 2 ^ 128) := by omega
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (m - 2 ^ 128)
  · have hmeven : m = 2 * (2 ^ 127 + k) := by omega
    have hfac : polyOfCode m = Polynomial.X * polyOfCode (2 ^ 127 + k) := by
      rw [hmeven, polyOfCode_two_mul]
    rcases hm_irr.isUnit_or_isUnit hfac with hXu | hqu
    · have := Polynomial.natDegree_eq_zero_of_isUnit hXu
      rw [Polynomial.natDegree_X] at this; omega
    · have hmul_deg := congrArg Polynomial.natDegree hfac
      rw [hm_deg, Polynomial.natDegree_mul Polynomial.X_ne_zero hqu.ne_zero,
        Polynomial.natDegree_X, Polynomial.natDegree_eq_zero_of_isUnit hqu] at hmul_deg
      omega
  · have hk67 : k < oddLowFactors.length := by rw [oddLowFactors_ok.1]; omega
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

-- Concrete reduction witnesses verifying `X^128 ≡ X^7 + X^2 + X + 1` and a degree-254 wraparound
-- (two-pass reduction is required since pass 1 leaves bits in `[128, 134]`).
private example : reduceGf128Code (1 <<< 128) = 0x87 := by decide
private example :
    reduceGf128Step (1 <<< 254) ≥ 2 ^ 128 ∧ reduceGf128Code (1 <<< 254) < 2 ^ 128 := by
  decide

end Cslib.GF2Pow128
