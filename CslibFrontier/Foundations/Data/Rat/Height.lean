/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Rat.Lemmas

/-!
# Multiplicative height and reduced component bounds on `ℚ`

This module defines the multiplicative height `Cslib.RatHeight.height q = max q.num.natAbs q.den`
of a rational number `q : ℚ` and establishes reduced numerator/denominator formulas, sign-bit
characterizations for `Rat.divInt`, and explicit component and height upper bounds under rational
arithmetic (`Rat.divInt`, `+`, `*`, `⁻¹`, `/`, and integer-cast quotients).

## Main definitions

* `Cslib.RatHeight.height`: multiplicative height `max q.num.natAbs q.den` of a rational number.

## Main results

* `Cslib.RatHeight.natAbs_num_divInt_of_ne_zero`, `Cslib.RatHeight.natAbs_num_divInt`,
  `Cslib.RatHeight.natAbs_num_divInt_le`, `Cslib.RatHeight.den_divInt_le`,
  `Cslib.RatHeight.decide_num_divInt_lt_zero_of_ne_zero`,
  `Cslib.RatHeight.decide_num_divInt_lt_zero`: reduced numerator magnitude, denominator bound, and
  sign-bit formulas for `Rat.divInt`.
* `Cslib.RatHeight.natAbs_num_add_le`, `Cslib.RatHeight.den_add_le`,
  `Cslib.RatHeight.natAbs_num_mul_le`, `Cslib.RatHeight.den_mul_le`,
  `Cslib.RatHeight.natAbs_num_inv_le`, `Cslib.RatHeight.den_inv_le`,
  `Cslib.RatHeight.natAbs_num_intCast_div_le`, `Cslib.RatHeight.den_intCast_div_le`:
  explicit numerator and denominator upper bounds under rational operations.
* `Cslib.RatHeight.height_inv`, `Cslib.RatHeight.height_divInt_le`,
  `Cslib.RatHeight.height_mul_le`, `Cslib.RatHeight.height_div_le`,
  `Cslib.RatHeight.height_add_le`: multiplicative height invariance under inversion and upper
  bounds under `Rat.divInt`, multiplication, division, and addition.
-/

public section

namespace Cslib.RatHeight

/-! ### Reduced components and sign bit of `Rat.divInt` -/

private theorem num_divInt_mul_eq (a b : ℤ) (hb : b ≠ 0) :
    (Rat.divInt a b).num * b = a * ((Rat.divInt a b).den : ℤ) :=
  (Rat.divInt_eq_divInt_iff (Int.natCast_ne_zero.mpr (Rat.divInt a b).den_nz) hb).mp
    (Rat.num_divInt_den (Rat.divInt a b))

/-- For any integer `a` and nonzero integer `b`, the reduced numerator magnitude of `Rat.divInt a b`
equals `a.natAbs / Nat.gcd a.natAbs b.natAbs`. -/
theorem natAbs_num_divInt_of_ne_zero (a b : ℤ) (hb : b ≠ 0) :
    (Rat.divInt a b).num.natAbs = a.natAbs / Nat.gcd a.natAbs b.natAbs := by
  set q := Rat.divInt a b
  set g := Nat.gcd a.natAbs b.natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a.natAbs (Int.natAbs_pos.mpr hb)
  have hden : q.den = b.natAbs / g := by
    rw [Rat.den_divInt, ite_eq_right hb, Int.gcd, Nat.gcd_comm]
  have hcross : q.num.natAbs * b.natAbs = a.natAbs * q.den := by
    have h := congrArg Int.natAbs (num_divInt_mul_eq a b hb)
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hb_eq : q.den * g = b.natAbs := by
    rw [hden]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right a.natAbs b.natAbs)
  have ha_eq : (a.natAbs / g) * g = a.natAbs :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left a.natAbs b.natAbs)
  have hmul : q.num.natAbs * (q.den * g) = (a.natAbs / g) * (q.den * g) := by
    calc q.num.natAbs * (q.den * g) = q.num.natAbs * b.natAbs := by rw [hb_eq]
      _ = a.natAbs * q.den := hcross
      _ = (a.natAbs / g) * g * q.den := by rw [ha_eq]
      _ = (a.natAbs / g) * (q.den * g) := by rw [Nat.mul_assoc, Nat.mul_comm g q.den]
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos q.den_pos hg) hmul

/-- Unconditional reduced numerator magnitude of `Rat.divInt a b`, yielding `0` when `b = 0`. -/
theorem natAbs_num_divInt (a b : ℤ) :
    (Rat.divInt a b).num.natAbs =
      if b = 0 then 0 else a.natAbs / Nat.gcd a.natAbs b.natAbs := by
  split_ifs with hb
  · subst hb
    simp
  · exact natAbs_num_divInt_of_ne_zero a b hb

/-- Reducing `Rat.divInt a b` with `b ≠ 0` does not increase the numerator magnitude. -/
theorem natAbs_num_divInt_le (a b : ℤ) (hb : b ≠ 0) :
    (Rat.divInt a b).num.natAbs ≤ a.natAbs := by
  rw [natAbs_num_divInt_of_ne_zero a b hb]
  exact Nat.div_le_self _ _

/-- Reducing `Rat.divInt a b` with `b ≠ 0` produces a denominator at most `b.natAbs`. -/
theorem den_divInt_le (a b : ℤ) (hb : b ≠ 0) :
    (Rat.divInt a b).den ≤ b.natAbs := by
  rw [Rat.den_divInt, ite_eq_right hb]
  exact Nat.div_le_self _ _

/-- For `b ≠ 0`, the reduced numerator of `Rat.divInt a b` is negative iff `a ≠ 0` and `a`, `b`
have opposite signs. -/
theorem decide_num_divInt_lt_zero_of_ne_zero (a b : ℤ) (hb : b ≠ 0) :
    decide ((Rat.divInt a b).num < 0) =
      if a = 0 then false else (decide (a < 0) ^^ decide (b < 0)) := by
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [ite_eq_right ha]
    have hd : (0 : ℤ) < ((Rat.divInt a b).den : ℤ) := Int.natCast_pos.mpr (Rat.divInt a b).den_pos
    have hcross := num_divInt_mul_eq a b hb
    rcases lt_or_gt_of_ne hb with hbneg | hbpos
    · have hiff : (Rat.divInt a b).num < 0 ↔ ¬ a < 0 := by
        constructor
        · intro hn ha_lt
          have h1 : 0 < (Rat.divInt a b).num * b := Int.mul_pos_of_neg_of_neg hn hbneg
          have h2 : a * ((Rat.divInt a b).den : ℤ) < 0 := Int.mul_neg_of_neg_of_pos ha_lt hd
          omega
        · intro hna
          have ha_pos : 0 < a := lt_of_le_of_ne (not_lt.mp hna) (Ne.symm ha)
          have hpos : 0 < (Rat.divInt a b).num * b := hcross ▸ Int.mul_pos ha_pos hd
          by_contra hnn
          have hle : (Rat.divInt a b).num * b ≤ 0 :=
            Int.mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hnn) hbneg.le
          omega
      rw [decide_eq_true hbneg, Bool.xor_true, ← decide_not]
      exact decide_eq_decide.mpr hiff
    · have hiff : (Rat.divInt a b).num < 0 ↔ a < 0 := by
        constructor
        · intro hn
          have hneg : a * ((Rat.divInt a b).den : ℤ) < 0 :=
            hcross ▸ Int.mul_neg_of_neg_of_pos hn hbpos
          by_contra hna
          have hge : 0 ≤ a * ((Rat.divInt a b).den : ℤ) :=
            Int.mul_nonneg (not_lt.mp hna) hd.le
          omega
        · intro ha_lt
          have hneg : (Rat.divInt a b).num * b < 0 :=
            hcross.symm ▸ Int.mul_neg_of_neg_of_pos ha_lt hd
          by_contra hnn
          have hge : 0 ≤ (Rat.divInt a b).num * b :=
            Int.mul_nonneg (not_lt.mp hnn) hbpos.le
          omega
      rw [decide_eq_false (not_lt.mpr hbpos.le), Bool.xor_false]
      exact decide_eq_decide.mpr hiff

/-- Unconditional sign-bit formula for the reduced numerator of `Rat.divInt a b`, yielding `false`
when `a = 0` or `b = 0`. -/
theorem decide_num_divInt_lt_zero (a b : ℤ) :
    decide ((Rat.divInt a b).num < 0) =
      if a = 0 then false else if b = 0 then false else (decide (a < 0) ^^ decide (b < 0)) := by
  by_cases hb : b = 0
  · subst hb
    simp
  · rw [decide_num_divInt_lt_zero_of_ne_zero a b hb]
    simp [hb]

/-! ### Numerator and denominator bounds under rational operations -/

/-- Upper bound on the reduced numerator magnitude of a sum `a + b`. -/
theorem natAbs_num_add_le (a b : ℚ) :
    (a + b).num.natAbs ≤ a.num.natAbs * b.den + b.num.natAbs * a.den := by
  have hden_ne : (a.den : ℤ) * (b.den : ℤ) ≠ 0 :=
    Int.mul_ne_zero (Int.natCast_ne_zero.mpr a.den_nz) (Int.natCast_ne_zero.mpr b.den_nz)
  rw [Rat.add_num_den a b]
  refine (natAbs_num_divInt_le _ _ hden_ne).trans ?_
  calc (a.num * (b.den : ℤ) + (a.den : ℤ) * b.num).natAbs
      ≤ (a.num * (b.den : ℤ)).natAbs + ((a.den : ℤ) * b.num).natAbs :=
        Int.natAbs_add_le _ _
    _ = a.num.natAbs * b.den + b.num.natAbs * a.den := by
        simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm a.den b.num.natAbs]

/-- Upper bound on the reduced denominator of a sum `a + b`. -/
theorem den_add_le (a b : ℚ) :
    (a + b).den ≤ a.den * b.den :=
  Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) (Rat.add_den_dvd a b)

/-- Upper bound on the reduced numerator magnitude of a product `a * b`. -/
theorem natAbs_num_mul_le (a b : ℚ) :
    (a * b).num.natAbs ≤ a.num.natAbs * b.num.natAbs := by
  have hmul : a * b = Rat.divInt (a.num * b.num) ((a.den : ℤ) * (b.den : ℤ)) := by
    rw [← Rat.divInt_mul_divInt, Rat.num_divInt_den, Rat.num_divInt_den]
  have hden_ne : (a.den : ℤ) * (b.den : ℤ) ≠ 0 :=
    Int.mul_ne_zero (Int.natCast_ne_zero.mpr a.den_nz) (Int.natCast_ne_zero.mpr b.den_nz)
  rw [hmul]
  exact (natAbs_num_divInt_le _ _ hden_ne).trans_eq (Int.natAbs_mul a.num b.num)

/-- Upper bound on the reduced denominator of a product `a * b`. -/
theorem den_mul_le (a b : ℚ) :
    (a * b).den ≤ a.den * b.den :=
  Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) (Rat.mul_den_dvd a b)

/-- Upper bound on the reduced numerator magnitude of `a⁻¹` (including `a = 0`). -/
theorem natAbs_num_inv_le (a : ℚ) :
    a⁻¹.num.natAbs ≤ a.den := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have hinv : a⁻¹ = Rat.divInt (a.den : ℤ) a.num := by
      rw [← Rat.inv_divInt, Rat.num_divInt_den]
    rw [hinv]
    exact (natAbs_num_divInt_le (a.den : ℤ) a.num (Rat.num_ne_zero.mpr ha)).trans_eq
      (Int.natAbs_natCast a.den)

/-- Upper bound on the reduced denominator of `a⁻¹` (including `a = 0`). -/
theorem den_inv_le (a : ℚ) :
    a⁻¹.den ≤ max a.num.natAbs 1 := by
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [Rat.den_inv_of_ne_zero ha]
    exact le_max_left _ _

/-- Upper bound on the reduced numerator magnitude of `(m : ℚ) / n` for all integers `m, n`. -/
theorem natAbs_num_intCast_div_le (m n : ℤ) :
    ((m : ℚ) / n).num.natAbs ≤ m.natAbs := by
  rw [← Rat.divInt_eq_div]
  by_cases hn : n = 0
  · subst hn
    simp
  · exact natAbs_num_divInt_le m n hn

/-- Upper bound on the reduced denominator of `(m : ℚ) / n` for `n ≠ 0`. -/
theorem den_intCast_div_le (m : ℤ) {n : ℤ} (hn : n ≠ 0) :
    ((m : ℚ) / n).den ≤ n.natAbs := by
  rw [← Rat.divInt_eq_div]
  exact den_divInt_le m n hn

/-! ### Multiplicative rational height and arithmetic height bounds -/

/-- The multiplicative height of a rational number `q`, defined as `max q.num.natAbs q.den`. -/
@[expose] def height (q : ℚ) : ℕ :=
  max q.num.natAbs q.den

/-- Unfolding equation for `Cslib.RatHeight.height`. -/
theorem height_def (q : ℚ) :
    height q = max q.num.natAbs q.den :=
  rfl

/-- The numerator magnitude of `q` is at most `height q`. -/
theorem natAbs_num_le_height (q : ℚ) :
    q.num.natAbs ≤ height q :=
  le_max_left _ _

/-- The denominator of `q` is at most `height q`. -/
theorem den_le_height (q : ℚ) :
    q.den ≤ height q :=
  le_max_right _ _

private theorem height_inv_le {q : ℚ} (hq : q ≠ 0) :
    height q⁻¹ ≤ height q :=
  max_le ((natAbs_num_inv_le q).trans (den_le_height q))
    ((Rat.den_inv_of_ne_zero hq).symm ▸ natAbs_num_le_height q)

/-- Inversion preserves the multiplicative height of any nonzero rational number. -/
theorem height_inv {q : ℚ} (hq : q ≠ 0) :
    height q⁻¹ = height q :=
  le_antisymm (height_inv_le hq) (by simpa only [inv_inv] using height_inv_le (inv_ne_zero hq))

/-- The height of `Rat.divInt a b` (for `b ≠ 0`) is at most `max a.natAbs b.natAbs`. -/
theorem height_divInt_le (a b : ℤ) (hb : b ≠ 0) :
    height (Rat.divInt a b) ≤ max a.natAbs b.natAbs :=
  max_le ((natAbs_num_divInt_le a b hb).trans (le_max_left _ _))
    ((den_divInt_le a b hb).trans (le_max_right _ _))

/-- Multiplicative height is submultiplicative under multiplication. -/
theorem height_mul_le (p q : ℚ) :
    height (p * q) ≤ height p * height q :=
  max_le
    ((natAbs_num_mul_le p q).trans
      (Nat.mul_le_mul (natAbs_num_le_height p) (natAbs_num_le_height q)))
    ((den_mul_le p q).trans (Nat.mul_le_mul (den_le_height p) (den_le_height q)))

/-- Upper bound on the multiplicative height of a quotient `p / q` (including `q = 0`). -/
theorem height_div_le (p q : ℚ) :
    height (p / q) ≤ height p * height q := by
  by_cases hq : q = 0
  · subst hq
    rw [div_zero]
    have hp : 1 ≤ height p := p.den_pos.trans_le (den_le_height p)
    have h0 : height 0 = 1 := rfl
    rw [h0, Nat.mul_one]
    exact hp
  · rw [div_eq_mul_inv]
    exact (height_mul_le p q⁻¹).trans_eq (by rw [height_inv hq])

/-- Upper bound on the multiplicative height of a sum `p + q`. -/
theorem height_add_le (p q : ℚ) :
    height (p + q) ≤ 2 * height p * height q := by
  have h1 : p.num.natAbs * q.den ≤ height p * height q :=
    Nat.mul_le_mul (natAbs_num_le_height p) (den_le_height q)
  have h2 : q.num.natAbs * p.den ≤ height p * height q :=
    (Nat.mul_le_mul (natAbs_num_le_height q) (den_le_height p)).trans_eq (Nat.mul_comm _ _)
  have h3 : p.den * q.den ≤ height p * height q :=
    Nat.mul_le_mul (den_le_height p) (den_le_height q)
  rw [Nat.mul_assoc]
  refine max_le ?_ ?_
  · have hnum := natAbs_num_add_le p q
    omega
  · have hden := den_add_le p q
    omega

end Cslib.RatHeight
