/-
Copyright (c) 2026 Edward Lockhart, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.Discrepancy.GreaterThan.Distribution
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Group.Finset.Preimage
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangle Discrepancy Induction for the Greater-Than Function

Proves the inductive rectangle discrepancy upper bound for `greaterThanBits (m + 1)` under
`greaterThanDistSucc m` by decomposing each rectangle sum into its four most-significant-bit
quadrants and combining the diagonal sub-rectangles via an algebraic AM–GM step.

## Main results

* `Cslib.Communication.discrepancy_greaterThanSucc_rect_lt`,
  `Cslib.Communication.discrepancy_greaterThanSucc_rect_le`: for every combinatorial rectangle
  `S × T` in `BitString (m + 1) × BitString (m + 1)` with uniform densities
  `s = |S| / 2^(m + 1)` and `t = |T| / 2^(m + 1)`, the rectangle discrepancy is at most
  `20 * √(s * t) / √(m + 1)` (strictly `<` when `S` and `T` are nonempty).
-/

public section

namespace Cslib.Communication

open Finset Cslib Cslib.BitString Cslib.Communication Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Elementary algebraic inequalities for the Greater-Than induction -/

/-- `√(pq) + √((1 - p)(1 - q)) ≤ 1 - (p - q)^2 / 4` for `p, q ∈ [0, 1]`. -/
private theorem sqrt_mul_add_sqrt_one_sub_le {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.sqrt (p * q) + Real.sqrt ((1 - p) * (1 - q)) ≤ 1 - (p - q) ^ 2 / 4 := by
  have hdiff (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
      (a - b) ^ 2 ≤ 4 * (Real.sqrt a - Real.sqrt b) ^ 2 := by
    have hfac : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
      have hsq : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) =
          Real.sqrt a ^ 2 - Real.sqrt b ^ 2 := by ring
      rw [hsq, Real.sq_sqrt ha0, Real.sq_sqrt hb0]
    have hsum : Real.sqrt a + Real.sqrt b ≤ 2 := by
      linarith [Real.sqrt_le_one.mpr ha1, Real.sqrt_le_one.mpr hb1]
    have hsum_sq : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ 4 :=
      (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)) hsum 2).trans_eq
        (by norm_num)
    rw [hfac, mul_pow, mul_comm 4]
    exact mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
  have h1 := hdiff p q hp0 hp1 hq0 hq1
  have h2 := hdiff (1 - p) (1 - q) (by linarith) (by linarith) (by linarith) (by linarith)
  have h2' : (1 - p - (1 - q)) ^ 2 = (p - q) ^ 2 := by ring
  have hs : Real.sqrt p ^ 2 + Real.sqrt q ^ 2 +
      Real.sqrt (1 - p) ^ 2 + Real.sqrt (1 - q) ^ 2 = 2 := by
    rw [Real.sq_sqrt hp0, Real.sq_sqrt hq0, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    ring
  have hid : (Real.sqrt p - Real.sqrt q) ^ 2 + (Real.sqrt (1 - p) - Real.sqrt (1 - q)) ^ 2 =
      Real.sqrt p ^ 2 + Real.sqrt q ^ 2 + Real.sqrt (1 - p) ^ 2 + Real.sqrt (1 - q) ^ 2 -
      2 * (Real.sqrt p * Real.sqrt q + Real.sqrt (1 - p) * Real.sqrt (1 - q)) := by ring
  rw [Real.sqrt_mul hp0 q, Real.sqrt_mul (by linarith) (1 - q)]
  linarith [h1, h2, h2', hs, hid]

/-- For `n ≥ 2`, `√((n - 1) / n) < 1 - 1 / (2 * n)`. -/
private theorem sqrt_pred_div_lt {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) < 1 - 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
  rw [hcast]
  have hrhs : 0 < 1 - 1 / (2 * (n : ℝ)) := by
    have : 1 / (2 * (n : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by cast_linarith)
    linarith
  rw [Real.sqrt_lt' hrhs]
  have hsq : (1 - 1 / (2 * (n : ℝ))) ^ 2 =
      ((n : ℝ) - 1) / (n : ℝ) + 1 / (4 * (n : ℝ) ^ 2) := by
    field_simp [hn_pos.ne']
    ring
  rw [hsq]
  linarith [show (0 : ℝ) < 1 / (4 * (n : ℝ) ^ 2) by positivity]

/-- Normalized bracket inequality for the Greater-Than induction:
`√((n - 1) / n) * (√(p q) + √((1 - p)(1 - q))) + |p - q| / (10 √n) < 1`
for `n ≥ 2` and `p, q ∈ [0, 1]`. -/
private theorem gt_bracket_lt {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
        (Real.sqrt (p * q) + Real.sqrt ((1 - p) * (1 - q))) +
      |p - q| / (10 * Real.sqrt (n : ℝ)) < 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set S := Real.sqrt (p * q) + Real.sqrt ((1 - p) * (1 - q))
  set d := |p - q|
  have hS_nonneg : 0 ≤ S := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hd0 : 0 ≤ d := abs_nonneg _
  have hd1 : d ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · rw [← hS0, mul_zero, zero_add]
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hn_pos.le]; norm_cast; omega
    exact (div_lt_one (by positivity)).mpr (by linarith)
  · have hA_le : 1 / (2 * (n : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by cast_linarith)
    have hB_le : d ^ 2 / 4 ≤ 1 := by nlinarith
    have hprod_le : (1 - 1 / (2 * (n : ℝ))) * (1 - d ^ 2 / 4) ≤
        1 - 1 / (4 * (n : ℝ)) - d ^ 2 / 8 := by
      have hab : (1 / (2 * (n : ℝ))) * (d ^ 2 / 4) ≤ (1 / (2 * (n : ℝ)) + d ^ 2 / 4) / 2 := by
        linarith [mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ 1 / (2 * (n : ℝ))) hB_le,
          mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ d ^ 2 / 4) hA_le]
      linarith [show (1 - 1 / (2 * (n : ℝ))) * (1 - d ^ 2 / 4) =
        1 - 1 / (2 * (n : ℝ)) - d ^ 2 / 4 + (1 / (2 * (n : ℝ))) * (d ^ 2 / 4) by ring,
        show (1 / (2 * (n : ℝ))) / 2 = 1 / (4 * (n : ℝ)) by ring]
    have hamgm : d / (Real.sqrt 8 * Real.sqrt (n : ℝ)) ≤ 1 / (4 * (n : ℝ)) + d ^ 2 / 8 := by
      have h8pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
      have hexp : (1 / (2 * Real.sqrt (n : ℝ)) - d / Real.sqrt 8) ^ 2 =
          1 / (4 * (n : ℝ)) + d ^ 2 / 8 - d / (Real.sqrt 8 * Real.sqrt (n : ℝ)) := by
        rw [sub_sq, div_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hn_pos.le,
          Real.sq_sqrt (by norm_num)]
        have hmid : 2 * (1 / (2 * Real.sqrt (n : ℝ))) * (d / Real.sqrt 8) =
            d / (Real.sqrt 8 * Real.sqrt (n : ℝ)) := by field_simp [hsqrt_n_pos.ne', h8pos.ne']
        linarith
      linarith [sq_nonneg (1 / (2 * Real.sqrt (n : ℝ)) - d / Real.sqrt 8)]
    have hcoeff : d / (10 * Real.sqrt (n : ℝ)) ≤ d / (Real.sqrt 8 * Real.sqrt (n : ℝ)) := by
      have h8_lt_10 : Real.sqrt 8 < 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      exact div_le_div_of_nonneg_left hd0 (by positivity)
        (mul_le_mul_of_nonneg_right h8_lt_10.le hsqrt_n_pos.le)
    have h1 := mul_lt_mul_of_pos_right (sqrt_pred_div_lt hn) hS_pos
    have h2 : (1 - 1 / (2 * (n : ℝ))) * S ≤ (1 - 1 / (2 * (n : ℝ))) * (1 - d ^ 2 / 4) := by
      rw [sq_abs]
      exact mul_le_mul_of_nonneg_left (sqrt_mul_add_sqrt_one_sub_le hp0 hp1 hq0 hq1) (by linarith)
    linarith

/-- Core algebraic step of the rectangle discrepancy induction, proved simultaneously
for both signs via `|p - q|`, with strict inequality whenever `0 < s` and `0 < t`. -/
private theorem gt_induction_step_lt {n : ℕ} (hn : 2 ≤ n) {s t p q : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ)) *
        (20 * Real.sqrt (2 * p * s * (2 * q * t)) / Real.sqrt ((n - 1 : ℕ) : ℝ)) +
      ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ)) *
        (20 * Real.sqrt (2 * (1 - p) * s * (2 * (1 - q) * t)) / Real.sqrt ((n - 1 : ℕ) : ℝ)) +
      (2 / (n : ℝ)) * |p - q| * s * t <
    20 * Real.sqrt (s * t) / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hst_pos : 0 < s * t := mul_pos hs0 ht0
  have hst_le : s * t ≤ 1 := (mul_le_mul hs1 ht1 ht0.le zero_le_one).trans_eq (one_mul 1)
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_m_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm_pos
  set C := 20 * Real.sqrt (s * t) / Real.sqrt (n : ℝ)
  have hterm (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ)) *
        (20 * Real.sqrt (2 * u * s * (2 * v * t)) / Real.sqrt ((n - 1 : ℕ) : ℝ)) =
      C * (Real.sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * Real.sqrt (u * v)) := by
    rw [show 2 * u * s * (2 * v * t) = 4 * (u * v) * (s * t) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_div hm_pos.le]
    dsimp only [C]
    field_simp [hn_pos.ne', hsqrt_m_pos.ne', hsqrt_n_pos.ne']
    rw [Real.sq_sqrt hm_pos.le, Real.sq_sqrt hn_pos.le]
    ring
  have hst_le_sqrt : s * t ≤ Real.sqrt (s * t) :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right hst_pos.le hst_le)
  have hterm3 : (2 / (n : ℝ)) * |p - q| * s * t ≤ C * (|p - q| / (10 * Real.sqrt (n : ℝ))) := by
    rw [show (2 / (n : ℝ)) * |p - q| * s * t = (2 / (n : ℝ)) * |p - q| * (s * t) by ring]
    refine (mul_le_mul_of_nonneg_left hst_le_sqrt (by positivity)).trans_eq ?_
    dsimp only [C]
    field_simp [hn_pos.ne', hsqrt_n_pos.ne']
    rw [Real.sq_sqrt hn_pos.le]
    ring
  rw [hterm p q hp0 hq0, hterm (1 - p) (1 - q) (by linarith) (by linarith)]
  have hstrict := mul_lt_mul_of_pos_left (gt_bracket_lt hn hp0 hp1 hq0 hq1)
    (show 0 < C by positivity)
  linarith

/-! ### Rectangle discrepancy induction for `GT_n` -/

/-- Restrict a bitstring set to a fixed most significant bit and remove that bit. -/
private noncomputable def highBitSlice {m : ℕ} (S : Finset (BitString (m + 1))) (b : Bool) :
    Finset (BitString m) :=
  S.preimage (fun u => Fin.snoc (α := fun _ => Bool) u b)
    (Fin.snoc_left_injective (α := fun _ => Bool) b).injOn

/-- Split a sum according to the most significant bit. -/
private theorem sum_bitString_succ_split {m : ℕ} (S : Finset (BitString (m + 1)))
    (g : BitString (m + 1) → ℝ) :
    ∑ x ∈ S, g x = (∑ u ∈ highBitSlice S false, g (Fin.snoc u false)) +
      ∑ u ∈ highBitSlice S true, g (Fin.snoc u true) := by
  classical
  have hrange (b : Bool) (x : BitString (m + 1)) :
      x ∈ Set.range (fun u : BitString m => Fin.snoc (α := fun _ => Bool) u b) ↔
        x (Fin.last m) = b :=
    ⟨by rintro ⟨u, rfl⟩; exact Fin.snoc_last _ _,
      fun hx => ⟨Fin.init x, hx ▸ Fin.snoc_init_self x⟩⟩
  simp only [highBitSlice, Finset.sum_preimage', hrange]
  simpa using (Finset.sum_filter_add_sum_filter_not S (fun x => x (Fin.last m) = false) g).symm

/-- Density of any subset of `BitString k` is at most `1`. -/
private theorem bitString_density_le_one {k : ℕ} (A : Finset (BitString k)) :
    (A.card : ℝ) / (2 ^ k : ℝ) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have := Finset.card_le_univ A
  rw [BitString.card] at this
  exact_mod_cast this

/-- Density decomposition of a nonempty subset of `BitString (m + 2)` into its high-bit slices. -/
private theorem highBitSlice_density_eq {m : ℕ} (A : Finset (BitString (m + 2)))
    (hA : A.Nonempty) :
    let s : ℝ := A.card / (2 ^ (m + 2) : ℝ)
    let p : ℝ := (highBitSlice A false).card / (A.card : ℝ)
    (0 < s ∧ s ≤ 1 ∧ 0 ≤ p ∧ p ≤ 1) ∧
    ((highBitSlice A false).card : ℝ) / (2 ^ (m + 1) : ℝ) = 2 * p * s ∧
    ((highBitSlice A true).card : ℝ) / (2 ^ (m + 1) : ℝ) = 2 * (1 - p) * s := by
  have hcard : (highBitSlice A false).card + (highBitSlice A true).card = A.card := by
    have := sum_bitString_succ_split A (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this.symm
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  refine ⟨⟨by positivity, bitString_density_le_one A, by positivity,
    (div_le_one hApos).mpr (by exact_mod_cast (by omega : (highBitSlice A false).card ≤ A.card))⟩,
    ?_, ?_⟩
  · simp only [pow_succ]; field_simp [hApos.ne']
  · have h1 : ((highBitSlice A true).card : ℝ) = (A.card : ℝ) - ((highBitSlice A false).card : ℝ) :=
      by cast_linarith
    rw [h1]; simp only [pow_succ]; field_simp [hApos.ne']

/-- Signed rectangle sum of `GT_{k+1}` under `μ_{k+1}`. -/
private noncomputable def gtRectSum (k : ℕ) (A B : Finset (BitString (k + 1))) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, (greaterThanDistSucc k (x, y)).toReal * signVal (greaterThanBits (k + 1) x y)

/-- Quadrant-sum decomposition of `gtRectSum (m + 1) S T` into the two matching-MSB diagonal blocks
plus the off-diagonal opposite-MSB contribution. -/
private theorem gtRectSum_succ_eq (m : ℕ) (S T : Finset (BitString (m + 2))) :
    gtRectSum (m + 1) S T =
      ((m + 1 : ℕ) : ℝ) / (2 * ((m + 2 : ℕ) : ℝ)) *
        gtRectSum m (highBitSlice S false) (highBitSlice T false) +
      ((m + 1 : ℕ) : ℝ) / (2 * ((m + 2 : ℕ) : ℝ)) *
        gtRectSum m (highBitSlice S true) (highBitSlice T true) +
      (2 / ((m + 2 : ℕ) : ℝ)) *
        (((highBitSlice S false).card : ℝ) / (2 ^ (m + 1) : ℝ) *
            (((highBitSlice T true).card : ℝ) / (2 ^ (m + 1) : ℝ)) -
          ((highBitSlice S true).card : ℝ) / (2 ^ (m + 1) : ℝ) *
            (((highBitSlice T false).card : ℝ) / (2 ^ (m + 1) : ℝ))) / 4 := by
  let w (x y : BitString (m + 2)) :=
    (greaterThanDistSucc (m + 1) (x, y)).toReal * signVal (greaterThanBits (m + 2) x y)
  have hdiag (b : Bool) (A B : Finset (BitString (m + 1))) :
      ∑ x ∈ A, ∑ y ∈ B, w (Fin.snoc x b) (Fin.snoc y b) =
        ((m + 1 : ℕ) : ℝ) / (2 * ((m + 2 : ℕ) : ℝ)) * gtRectSum m A B := by
    dsimp only [w, gtRectSum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [greaterThanDistSucc_succ_apply_snoc, greaterThanBits_snoc]
    cases b <;>
      simp only [↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast] <;>
      (push_cast; ring)
  have hoff (b : Bool) (A B : Finset (BitString (m + 1))) :
      ∑ x ∈ A, ∑ y ∈ B, w (Fin.snoc x b) (Fin.snoc y (!b)) =
        signVal b * ((2 / ((m + 2 : ℕ) : ℝ)) *
          ((A.card : ℝ) / (2 ^ (m + 1) : ℝ) * ((B.card : ℝ) / (2 ^ (m + 1) : ℝ))) / 4) := by
    have hconst (x y : BitString (m + 1)) :
        w (Fin.snoc x b) (Fin.snoc y (!b)) =
          signVal b * (2 * ((m + 2 : ℕ) : ℝ) * (2 ^ (m + 1) : ℝ) * (2 ^ (m + 1) : ℝ))⁻¹ := by
      dsimp only [w]
      rw [greaterThanDistSucc_succ_apply_snoc, greaterThanBits_snoc]
      cases b <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, signVal_false, signVal_true, one_mul, neg_one_mul, mul_one, mul_neg_one,
          ENNReal.toReal_inv, ENNReal.toReal_natCast] <;>
        (push_cast; rfl)
    simp only [hconst, Finset.sum_const, nsmul_eq_mul]
    have hn_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]
    ring
  have h01 := hoff false (highBitSlice S false) (highBitSlice T true)
  have h10 := hoff true (highBitSlice S true) (highBitSlice T false)
  simp only [Bool.not_false, Bool.not_true, signVal_false, signVal_true] at h01 h10
  change ∑ x ∈ S, ∑ y ∈ T, w x y = _
  rw [sum_bitString_succ_split S]
  simp_rw [sum_bitString_succ_split T, Finset.sum_add_distrib]
  rw [hdiag false, hdiag true, h01, h10]
  ring

/-- Lift a strict rectangle bound on nonempty sub-rectangles to possibly empty diagonal blocks. -/
private theorem abs_gtRectSum_le_of_nonempty_lt {m : ℕ}
    (ih : ∀ A B : Finset (BitString (m + 1)), A.Nonempty → B.Nonempty →
      |gtRectSum m A B| <
        20 * Real.sqrt ((A.card / (2 ^ (m + 1) : ℝ)) * (B.card / (2 ^ (m + 1) : ℝ))) /
          Real.sqrt ((m + 1 : ℕ) : ℝ))
    (A B : Finset (BitString (m + 1))) {x y : ℝ}
    (hA : (A.card : ℝ) / (2 ^ (m + 1) : ℝ) = x) (hB : (B.card : ℝ) / (2 ^ (m + 1) : ℝ) = y) :
    |gtRectSum m A B| ≤ 20 * Real.sqrt (x * y) / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
  rw [← hA, ← hB]
  by_cases hne : A.Nonempty ∧ B.Nonempty
  · exact (ih A B hne.1 hne.2).le
  · rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hne
    rcases hne with rfl | rfl <;> simp [gtRectSum]

/-- Nonempty strict rectangle discrepancy bound: for every `m : ℕ` and
nonempty rectangle `S × T` in `BitString (m + 1) × BitString (m + 1)`, the rectangle
discrepancy of `GT_{m+1}` under `μ_{m+1}` is strictly less than
`20 * √((|S|/2^(m+1)) * (|T|/2^(m+1))) / √(m + 1)`. -/
theorem discrepancy_greaterThanSucc_rect_lt (m : ℕ) (S T : Finset (BitString (m + 1)))
    (hS : S.Nonempty) (hT : T.Nonempty) :
    |∑ x ∈ S, ∑ y ∈ T, (greaterThanDistSucc m (x, y)).toReal *
        signVal (greaterThanBits (m + 1) x y)| <
      20 * Real.sqrt ((S.card / (2 ^ (m + 1) : ℝ)) * (T.card / (2 ^ (m + 1) : ℝ))) /
        Real.sqrt ((m + 1 : ℕ) : ℝ) := by
  change |gtRectSum m S T| < _
  induction m with
  | zero =>
    have hsqrt_ge : (1 / 2 : ℝ) ≤
        Real.sqrt ((S.card / (2 ^ 1 : ℝ)) * (T.card / (2 ^ 1 : ℝ))) := by
      apply (Real.le_sqrt (by norm_num) (by positivity)).2
      have hS1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
      have hT1 : (1 : ℝ) ≤ T.card := by exact_mod_cast hT.card_pos
      have hm := mul_le_mul hS1 hT1 zero_le_one (by positivity)
      linarith
    have hsum := abs_sum_le_discrepancy (greaterThanDistSucc 0) (greaterThanBits 1) S T
    rw [discrepancy_eq_viewProtocol] at hsum
    have hsum_le := hsum.trans ViewProtocol.discrepancy_le_one
    simp only [gtRectSum, zero_add, Nat.cast_one, Real.sqrt_one, div_one] at hsum_le ⊢
    linarith
  | succ m ih =>
    obtain ⟨⟨hs0, hs1, hp0, hp1⟩, hs₀_eq, hs₁_eq⟩ := highBitSlice_density_eq S hS
    obtain ⟨⟨ht0, ht1, hq0, hq1⟩, ht₀_eq, ht₁_eq⟩ := highBitSlice_density_eq T hT
    set s : ℝ := S.card / (2 ^ (m + 2) : ℝ)
    set t : ℝ := T.card / (2 ^ (m + 2) : ℝ)
    set p : ℝ := (highBitSlice S false).card / (S.card : ℝ)
    set q : ℝ := (highBitSlice T false).card / (T.card : ℝ)
    set coeff : ℝ := ((m + 1 : ℕ) : ℝ) / (2 * ((m + 2 : ℕ) : ℝ))
    have hcoeff : 0 ≤ coeff := by dsimp [coeff]; positivity
    have hsplit := gtRectSum_succ_eq m S T
    rw [hs₀_eq, hs₁_eq, ht₀_eq, ht₁_eq] at hsplit
    have hoff : (2 / ((m + 2 : ℕ) : ℝ)) *
        (2 * p * s * (2 * (1 - q) * t) - 2 * (1 - p) * s * (2 * q * t)) / 4 =
        (2 / ((m + 2 : ℕ) : ℝ)) * (p - q) * s * t := by ring
    rw [hoff] at hsplit
    have hbound00 := abs_gtRectSum_le_of_nonempty_lt ih _ _ hs₀_eq ht₀_eq
    have hbound11 := abs_gtRectSum_le_of_nonempty_lt ih _ _ hs₁_eq ht₁_eq
    have hstep := gt_induction_step_lt (n := m + 2) (by omega) hs0 hs1 ht0 ht1 hp0 hp1 hq0 hq1
    rw [hsplit]
    refine lt_of_le_of_lt ?_ hstep
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hcoeff]
      exact add_le_add (mul_le_mul_of_nonneg_left hbound00 hcoeff)
        (mul_le_mul_of_nonneg_left hbound11 hcoeff)
    · rw [abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / ((m + 2 : ℕ) : ℝ)),
        abs_of_pos hs0, abs_of_pos ht0]

/-- General non-strict rectangle discrepancy bound for possibly empty rectangles. -/
theorem discrepancy_greaterThanSucc_rect_le (m : ℕ) (S T : Finset (BitString (m + 1))) :
    |∑ x ∈ S, ∑ y ∈ T, (greaterThanDistSucc m (x, y)).toReal *
        signVal (greaterThanBits (m + 1) x y)| ≤
      20 * Real.sqrt ((S.card / (2 ^ (m + 1) : ℝ)) * (T.card / (2 ^ (m + 1) : ℝ))) /
        Real.sqrt ((m + 1 : ℕ) : ℝ) := by
  by_cases h : S.Nonempty ∧ T.Nonempty
  · exact (discrepancy_greaterThanSucc_rect_lt m S T h.1 h.2).le
  · rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at h
    rcases h with rfl | rfl <;> simp

end Cslib.Communication
