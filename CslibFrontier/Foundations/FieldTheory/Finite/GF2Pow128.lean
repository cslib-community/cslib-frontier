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
# Verified `GF(2^128)` Extension Field (`X^128 + X^7 + X^2 + X + 1`, `0x87`)

Defines the characteristic-2 finite field `GF128 := AdjoinRoot gf128Poly` for the NIST/AES-GCM
and QuickSilver/FAEST modulus `gf128Poly = X^128 + X^7 + X^2 + X + 1`, proves its irreducibility
over `ZMod 2` via Mathlib's Rabin irreducibility test
(`Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime'`) with kernel-checked
Frobenius squaring and Bézout certificates, and equips `GF128` with two-pass bitwise reduction
`reduceGf128Code`, power-basis bit encoding `GF128.equivBits : GF128 ≃+ BitString 128`, and
coordinate arithmetic `GF128.equivFin : GF128 ≃ Fin (2 ^ 128)`.

## Main definitions

* `Cslib.GF2Pow128.gf128ModCode`, `Cslib.GF2Pow128.gf128Poly`: defining binary polynomial code
  `2^128 + 0x87` and monic degree-128 polynomial `X^128 + X^7 + X^2 + X + 1` over `ZMod 2`.
* `Cslib.GF2Pow128.reduceGf128Step`, `Cslib.GF2Pow128.reduceGf128Code`: two-pass bitwise
  reduction modulo `X^128 + X^7 + X^2 + X + 1` on codes below `2^256`.
* `Cslib.GF2Pow128.GF128`: quotient field `AdjoinRoot gf128Poly`.
* `Cslib.GF2Pow128.GF128.basis`, `Cslib.GF2Pow128.GF128.equivBits`,
  `Cslib.GF2Pow128.GF128.equivFin`: power basis, additive equivalence with `BitString 128`, and
  numbering by `Fin (2 ^ 128)`.

## Main results

* `Cslib.GF2Pow128.irreducible_gf128Poly`: Rabin irreducibility proof for `gf128Poly` over
  `ZMod 2`.
* `Cslib.GF2Pow128.reduceGf128Code_lt`, `Cslib.GF2Pow128.mk_polyOfCode_reduceGf128Code`: range
  and correctness of bitwise reduction modulo `gf128Poly`.
* `Cslib.GF2Pow128.instCharPGF128`, `Cslib.GF2Pow128.gf128_card`: characteristic `2` and field
  cardinality `2^128`.
* `Cslib.GF2Pow128.GF128.val_equivFin_add`, `Cslib.GF2Pow128.GF128.val_equivFin_mul`: XOR
  addition and carryless-multiply + bitwise-reduction multiplication on `Fin (2 ^ 128)` codes.

## References

* [R. Lidl and H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], Chapter 3 (Rabin's
  irreducibility test).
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

/-- One reduction pass folding bits at positions `≥ 128` into the low 128 bits using
`X^128 ≡ X^7 + X^2 + X + 1`. -/
@[expose] def reduceGf128Step (c : ℕ) : ℕ :=
  let h := c >>> 128
  let lo := c &&& 0xffffffffffffffffffffffffffffffff
  lo ^^^ h ^^^ (h <<< 1) ^^^ (h <<< 2) ^^^ (h <<< 7)

/-- Two-pass bitwise reduction modulo `X^128 + X^7 + X^2 + X + 1`, sending any code `< 2^256` to
its canonical representative `< 2^128`. -/
@[expose] def reduceGf128Code (c : ℕ) : ℕ :=
  reduceGf128Step (reduceGf128Step c)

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
      AdjoinRoot.mk gf128Poly (polyOfCode c) :=
  (mk_polyOfCode_reduceGf128Step (reduceGf128Step c)).trans (mk_polyOfCode_reduceGf128Step c)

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
  simpa only [reduceGf128Code, show max 128 (136 - 128 + 8) = 128 by decide] using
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

/-! ### Field structure, power basis, and bit/code equivalences -/

/-- Fact instance enabling the field structure on `AdjoinRoot gf128Poly`. -/
instance instFactIrreducibleGf128Poly : Fact (Irreducible gf128Poly) :=
  ⟨irreducible_gf128Poly⟩

/-- Explicit finite field `GF(2^128) = 𝔽₂[X] / (X^128 + X^7 + X^2 + X + 1)`. -/
abbrev GF128 : Type :=
  AdjoinRoot gf128Poly

/-- `GF128` is a field. -/
noncomputable instance instFieldGF128 : Field GF128 :=
  AdjoinRoot.instField

/-- `GF128` has characteristic `2`. -/
instance instCharPGF128 : CharP GF128 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) GF128).injective 2

/-- Finite cardinality instance on `GF128`, via its power-basis coordinates. -/
noncomputable instance instFintypeGF128 : Fintype GF128 :=
  Fintype.ofEquiv _ (AdjoinRoot.powerBasisAux' monic_gf128Poly).equivFun.toEquiv.symm

/-- Classical decidable equality on `GF128`. -/
noncomputable instance instDecidableEqGF128 : DecidableEq GF128 :=
  Classical.decEq _

namespace GF128

/-- Power basis `1, α, …, α^127` at the root `α = AdjoinRoot.root gf128Poly`. -/
noncomputable def basis : Module.Basis (Fin 128) (ZMod 2) GF128 :=
  (AdjoinRoot.powerBasisAux' monic_gf128Poly).reindex (finCongr natDegree_gf128Poly)

/-- Basis vector `i` is the power `α^i` of the root. -/
theorem basis_apply (i : Fin 128) :
    basis i = AdjoinRoot.root gf128Poly ^ (i : ℕ) := by
  rw [basis, Module.Basis.reindex_apply]
  exact (AdjoinRoot.powerBasis' monic_gf128Poly).basis_eq_pow
    ((finCongr natDegree_gf128Poly).symm i)

/-- Additive equivalence `GF128 ≃+ BitString 128` given by power-basis coordinates. -/
noncomputable def equivBits : GF128 ≃+ BitString 128 :=
  BinaryField.basisEquivBits basis

/-- Bit `j` of an element is its `j`-th power-basis coordinate. -/
theorem equivBits_apply (x : GF128) (j : Fin 128) :
    equivBits x j = bitEquiv (basis.repr x j) := by
  rfl

/-- The element with given bits is the combination of basis vectors selected by the bits. -/
theorem equivBits_symm_apply (v : BitString 128) :
    equivBits.symm v = ∑ j, bitEquiv.symm (v j) • basis j :=
  BinaryField.basisEquivBits_symm_apply basis v

/-- The encoding of a polynomial of degree `< 128` is its vector of coefficients. -/
theorem equivBits_mk {p : (ZMod 2)[X]} (hp : p.degree < (128 : ℕ)) (j : Fin 128) :
    equivBits (AdjoinRoot.mk gf128Poly p) j = bitEquiv (p.coeff j) := by
  have hdeg : p.degree < gf128Poly.degree := by
    rwa [degree_eq_natDegree gf128Poly_ne_zero, natDegree_gf128Poly]
  rw [equivBits_apply, basis, Module.Basis.repr_reindex_apply,
    AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff monic_gf128Poly).2 hdeg]
  rfl

/-- Numbering of `GF128` by `Fin (2 ^ 128)` via its power-basis bit representation. -/
@[expose] noncomputable def equivFin : GF128 ≃ Fin (2 ^ 128) :=
  equivBits.toEquiv.trans (BitString.equivFin 128)

/-- For `c < 2^128`, the `equivFin` coordinate of `AdjoinRoot.mk gf128Poly (polyOfCode c)` is
`c`. -/
theorem val_equivFin_mk_polyOfCode {c : ℕ} (hc : c < 2 ^ 128) :
    (equivFin (AdjoinRoot.mk gf128Poly (polyOfCode c))).val = c := by
  suffices equivBits (AdjoinRoot.mk gf128Poly (polyOfCode c)) =
      (BitString.equivFin 128).symm ⟨c, hc⟩ by
    simp only [equivFin, Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, this,
      Equiv.apply_symm_apply]
  ext j
  rw [equivBits_mk (degree_polyOfCode_lt hc) j, coeff_polyOfCode, RingEquiv.apply_symm_apply,
    BitString.equivFin_symm_apply]

/-- The inverse of `equivFin` sends `m : Fin (2 ^ 128)` to
`AdjoinRoot.mk gf128Poly (polyOfCode m.val)`. -/
theorem equivFin_symm_eq_mk_polyOfCode (m : Fin (2 ^ 128)) :
    equivFin.symm m = AdjoinRoot.mk gf128Poly (polyOfCode m.val) :=
  equivFin.symm_apply_eq.mpr (Fin.ext (val_equivFin_mk_polyOfCode m.isLt).symm)

/-- Every `x : GF128` is the class of `polyOfCode (equivFin x).val`. -/
theorem mk_polyOfCode_val_equivFin (x : GF128) :
    AdjoinRoot.mk gf128Poly (polyOfCode (equivFin x).val) = x := by
  rw [← equivFin_symm_eq_mk_polyOfCode, Equiv.symm_apply_apply]

/-- Addition in `GF128` corresponds to bitwise XOR on `equivFin` coordinates. -/
theorem val_equivFin_add (x y : GF128) :
    (equivFin (x + y)).val = (equivFin x).val ^^^ (equivFin y).val := by
  have hxy : (equivFin x).val ^^^ (equivFin y).val < 2 ^ 128 :=
    Nat.xor_lt_two_pow (equivFin x).isLt (equivFin y).isLt
  conv_lhs => rw [← mk_polyOfCode_val_equivFin x, ← mk_polyOfCode_val_equivFin y]
  rw [← map_add, ← polyOfCode_xor, val_equivFin_mk_polyOfCode hxy]

/-- Multiplication in `GF128` corresponds to carryless multiplication `clmul` followed by
two-pass reduction `reduceGf128Code` on `equivFin` coordinates. -/
theorem val_equivFin_mul (x y : GF128) :
    (equivFin (x * y)).val = reduceGf128Code (clmul (equivFin x).val (equivFin y).val) := by
  have hred := reduceGf128Code_lt _ (clmul_lt_two_pow_two_mul (equivFin x).isLt (equivFin y).isLt)
  conv_lhs => rw [← mk_polyOfCode_val_equivFin x, ← mk_polyOfCode_val_equivFin y]
  rw [← map_mul, ← polyOfCode_clmul, ← mk_polyOfCode_reduceGf128Code,
    val_equivFin_mk_polyOfCode hred]

end GF128

/-- Cardinality of `GF128` is `2^128`. -/
theorem gf128_card : Fintype.card GF128 = 2 ^ 128 := by
  rw [Fintype.card_congr GF128.equivBits.toEquiv, BitString.card]

-- Concrete reduction witnesses verifying `X^128 ≡ X^7 + X^2 + X + 1` and a degree-254 wraparound
-- (two-pass reduction is required since pass 1 leaves bits in `[128, 134]`).
private example : reduceGf128Code (1 <<< 128) = 0x87 := by decide
private example :
    reduceGf128Step (1 <<< 254) ≥ 2 ^ 128 ∧ reduceGf128Code (1 <<< 254) < 2 ^ 128 := by
  decide

end Cslib.GF2Pow128
