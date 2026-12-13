/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Clock bounds for the diagonal schedule

`diagonal_record_charge` bounds the rounded record count by cancelling the low-bit
factors in the width and position estimates. `diagonal_issue_bound` combines this with
`diagonalPositionCost` under the explicit hypothesis `hissue` relating costs to ticks.
Both comparisons are arithmetic. The real powers give decay when the corresponding
exponents are positive, in particular when `ε > 0` and the schedule divisor is positive.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Real

/-- The part of the per-position charge independent of the variable-length records.
The public word width bounds both the directory digits and the binary clock length. -/
@[expose] def diagonalPositionCost (deg Kcard C_adm C_tpp gUnit iUnit gBits fGrowth w : ℕ) : ℕ :=
  w + 1 + (deg + 1) * (2 * (w + 1) + 1) + Kcard * (w + 1) + 1 +
    (C_tpp * (w + 1 + fGrowth + 11) + C_adm + w + 1) +
    2 * (gUnit + iUnit) * (w + 1 + fGrowth + gBits + 10) + deg * (2 * (w + 1)) + 1

/-- A polynomial in the word width covers the fixed coefficients of both savings. -/
@[expose] def diagonalIssueCost (deg Kcard C_adm C_T C_tpp hdrBound gUnit iUnit gBits fGrowth
    energy w : ℕ) : ℕ :=
  1000 * (w + 1) ^ 4 * (1 + 8 * (w + 6) ^ 4 * (257 * deg + energy) +
    32 * (w + 6) * ((600 * C_T + 4 * hdrBound + 2000) * (w + 6) + 3 * C_T +
      diagonalPositionCost deg Kcard C_adm C_tpp gUnit iUnit gBits fGrowth w))

/-- The low bits in the width cancel the low bits in the number of positions.
The resulting bound has a depth-dependent factor and one rounding word. -/
theorem diagonal_record_charge
    {deg divSched n wc U m low depth h W0 Rc : ℕ}
    {ε C_en : ℝ} (hCen : 0 ≤ C_en) (hn : (0 : ℝ) < n)
    (hh_wc : h ≤ wc + 6)
    (hW0_cube : W0 + 1 ≤ 257 * 2 ^ low * (wc + 6) ^ 3)
    (h2h_real : ((2 ^ h : ℕ) : ℝ) ≤ 4 * (U : ℝ) / ((2 ^ low : ℕ) : ℝ))
    (hSav : (m : ℝ) ^ (divSched : ℝ)⁻¹ ≤ (2 : ℝ) ^ depth)
    (hm0 : (0 : ℝ) < (m : ℝ))
    (hM_div_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (ε / (divSched : ℝ)) ≤ (m : ℝ) ^ (divSched : ℝ)⁻¹)
    (hRc_eq : Rc = ⌈(((h * 2 ^ h : ℕ) : ℝ) * ((deg : ℝ) * W0 + C_en)) / (2 : ℝ) ^ depth⌉₊) :
    (Rc : ℝ) ≤ 1 + (U : ℝ) * (n : ℝ) ^ (-(ε / (divSched : ℝ))) *
      ((8 * (wc + 6) ^ 4 * (257 * deg + ⌈C_en⌉₊) : ℕ) : ℝ) := by
  have hW : (W0 : ℝ) ≤ 257 * (((2 ^ low : ℕ) : ℝ) * ((wc + 6 : ℕ) : ℝ) ^ 3) := by
    rw [← mul_assoc]
    exact_mod_cast Nat.le_of_succ_le hW0_cube
  have hscale : (1 : ℝ) ≤ ((2 ^ low : ℕ) : ℝ) * ((wc + 6 : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast (show 1 ≤ 2 ^ low * (wc + 6) ^ 3 from Nat.mul_pos
      (Nat.two_pow_pos _) (Nat.pow_pos (by omega)))
  have hTW : (deg : ℝ) * W0 + C_en ≤
      (257 * (deg : ℝ) + C_en) * (((2 ^ low : ℕ) : ℝ) * ((wc + 6 : ℕ) : ℝ) ^ 3) := by
    rw [add_mul, mul_comm 257, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hW (by positivity))
      (le_mul_of_one_le_right hCen hscale)
  have hnum : (((h * 2 ^ h : ℕ) : ℝ) * ((deg : ℝ) * W0 + C_en)) ≤
      4 * ((wc + 6 : ℕ) : ℝ) ^ 4 * (257 * (deg : ℝ) + C_en) * (U : ℝ) := by
    rw [Nat.cast_mul]
    have hh : (h : ℝ) ≤ ((wc + 6 : ℕ) : ℝ) := by exact_mod_cast hh_wc
    refine (mul_le_mul (mul_le_mul hh h2h_real (by positivity) (by positivity))
      hTW (by positivity) (by positivity)).trans_eq ?_
    field_simp
  rw [hRc_eq, add_comm (1 : ℝ)]
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans (add_le_add ?_ le_rfl)
  refine (div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos hm0 _) hSav).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hM_div_ge).trans ?_
  rw [Real.rpow_neg hn.le]
  push_cast
  calc
    _ = (U : ℝ) * ((n : ℝ) ^ (ε / (divSched : ℝ)))⁻¹ *
          (8 * ((wc : ℝ) + 6) ^ 4 * (257 * (deg : ℝ) + C_en)) := by ring
    _ ≤ _ := by gcongr; exact Nat.le_ceil _

/-- The ratio of the position saving to the cost of each local record saves
another `7 / 400` of the local clock exponent. -/
private theorem position_charge {h wc U m n : ℕ} {ε : ℝ}
    (hn : (0 : ℝ) < n) (hm : (0 : ℝ) < m) (hw : h ≤ wc + 1)
    (hpos : ((2 ^ h : ℕ) : ℝ) ≤ 16 * (U : ℝ) / (m : ℝ) ^ (1 / 20 : ℝ))
    (hsave : (1 / 2 : ℝ) * (n : ℝ) ^ (7 * ε / 400) ≤ (m : ℝ) ^ (7 / 400 : ℝ)) :
    ((h * 2 ^ h : ℕ) : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ) ≤
      (U : ℝ) * (n : ℝ) ^ (-(7 * ε / 400)) * ((32 * (wc + 6) : ℕ) : ℝ) := by
  have hw' : (h : ℝ) ≤ ((wc + 6 : ℕ) : ℝ) := by exact_mod_cast (by omega : h ≤ wc + 6)
  have hsub : (m : ℝ) ^ (13 / 400 : ℝ) / (m : ℝ) ^ (1 / 20 : ℝ) =
      1 / (m : ℝ) ^ (7 / 400 : ℝ) := by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← Real.rpow_add hm]
    congr 1; norm_num
  rw [Nat.cast_mul, Real.rpow_neg hn.le]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hw' hpos (by positivity) (by positivity))
    (by positivity)).trans ?_
  calc
    _ = (16 * (U : ℝ) * ((wc + 6 : ℕ) : ℝ)) *
        ((m : ℝ) ^ (13 / 400 : ℝ) / (m : ℝ) ^ (1 / 20 : ℝ)) := by ring
    _ ≤ (16 * (U : ℝ) * ((wc + 6 : ℕ) : ℝ)) *
        (1 / ((1 / 2 : ℝ) * (n : ℝ) ^ (7 * ε / 400))) := by
          rw [hsub]
          exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hsave)
            (by positivity)
    _ = _ := by push_cast; ring

/-- Count the non-record terms using one charge per position. -/
private theorem position_work {wc m h J E G qDir base halo tpp adm deg Kcard C_tpp
    gUnit iUnit gBits fGrowth : ℕ}
    (hh : 0 < h) (hd : m.log2 ≤ wc) (hq : qDir ≤ 2 * (m.log2 + 1))
    (hJ : J ≤ h * 2 ^ h) (hE : E ≤ (h * 2 ^ h) * deg)
    (hG : G ≤ (h * 2 ^ h) * (2 * (gUnit + iUnit) * (m.log2 + 1 + fGrowth + gBits + 10)))
    (ht : tpp ≤ C_tpp * (m.log2 + 1 + fGrowth + 11)) :
    J * (base + halo + (wc + 1) + (deg + 1) * (qDir + 1) + Kcard * (m.log2 + 1) + 1) +
      h * 2 ^ h * (tpp + adm + wc + 1) + G + E * qDir + 1 ≤
    h * 2 ^ h * (base + halo +
      diagonalPositionCost deg Kcard adm C_tpp gUnit iUnit gBits fGrowth wc) := by
  let H := h * 2 ^ h
  have h₁ : 1 ≤ H := Nat.mul_pos hh (Nat.two_pow_pos _)
  have hq' : qDir ≤ 2 * (wc + 1) := by omega
  have ht' : tpp ≤ C_tpp * (wc + 1 + fGrowth + 11) :=
    ht.trans (Nat.mul_le_mul_left _ (by omega))
  calc
    _ ≤ H * (base + halo + (wc + 1) + (deg + 1) * (2 * (wc + 1) + 1) + Kcard * (wc + 1) + 1) +
        H * (C_tpp * (wc + 1 + fGrowth + 11) + adm + wc + 1) +
        H * (2 * (gUnit + iUnit) * (wc + 1 + fGrowth + gBits + 10)) +
        H * deg * (2 * (wc + 1)) + H := by
      refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) h₁
      · exact Nat.mul_le_mul hJ (by gcongr)
      · exact Nat.mul_le_mul_left _ (by gcongr)
      · exact hG.trans (Nat.mul_le_mul_left _ (by gcongr))
      · exact Nat.mul_le_mul hE hq'
    _ = _ := by unfold H diagonalPositionCost; ring

/-- Both charges fit the same issue estimate. Its polynomial is fixed before the
reservation exponent is selected. -/
theorem diagonal_issue_bound {wc m h J E G qDir base halo tpp adm deg Kcard C_tpp
    gUnit iUnit gBits fGrowth C_T hdrBound n R U Rc clock : ℕ} {ε δ : ℝ} {energy : ℕ}
    (hn : (0 : ℝ) < n) (hm : (1 : ℝ) ≤ m) (hr : 1 ≤ R)
    (hh : 0 < h) (hw : h ≤ wc + 1) (hd : m.log2 ≤ wc) (hq : qDir ≤ 2 * (m.log2 + 1))
    (hpos : ((2 ^ h : ℕ) : ℝ) ≤ 16 * (U : ℝ) / (m : ℝ) ^ (1 / 20 : ℝ))
    (hsave : (1 / 2 : ℝ) * (n : ℝ) ^ (7 * ε / 400) ≤ (m : ℝ) ^ (7 / 400 : ℝ))
    (hhalo : (halo : ℝ) ≤ 3 * (C_T : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ))
    (hbase : (base : ℝ) ≤ (600 * (C_T : ℝ) + 4 * (hdrBound : ℝ) + 2000) *
      ((wc + 6 : ℕ) : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ))
    (hJ : J ≤ h * 2 ^ h) (hE : E ≤ (h * 2 ^ h) * deg)
    (hG : G ≤ (h * 2 ^ h) * (2 * (gUnit + iUnit) * (m.log2 + 1 + fGrowth + gBits + 10)))
    (ht : tpp ≤ C_tpp * (m.log2 + 1 + fGrowth + 11))
    (hRc : (Rc : ℝ) ≤ 1 + (U : ℝ) * (n : ℝ) ^ (-δ) *
      ((8 * (wc + 6) ^ 4 * (257 * deg + energy) : ℕ) : ℝ))
    (hissue : ∀ ticks : ℕ, (ticks : ℝ) ≤
      ((U : ℝ) * ((n : ℝ) ^ (-δ) + (n : ℝ) ^ (-(7 * ε / 400))) + R) *
        diagonalIssueCost deg Kcard adm C_T C_tpp hdrBound gUnit iUnit gBits fGrowth energy wc →
      8 * ticks ≤ clock) :
    8 * (1000 * (wc + 1) ^ 4 *
      (J * (base + halo + (wc + 1) + (deg + 1) * (qDir + 1) + Kcard * (m.log2 + 1) + 1) +
        h * 2 ^ h * (tpp + adm + wc + 1) + G + Rc + E * qDir + 1)) ≤ clock := by
  let budget := (U : ℝ) * ((n : ℝ) ^ (-δ) + (n : ℝ) ^ (-(7 * ε / 400))) + R
  have h₁ : 1 ≤ budget := (show (1 : ℝ) ≤ R by exact_mod_cast hr).trans
    (le_add_of_nonneg_left (by positivity))
  have hd₁ : (U : ℝ) * (n : ℝ) ^ (-δ) ≤ budget :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  have hd₂ : (U : ℝ) * (n : ℝ) ^ (-(7 * ε / 400)) ≤ budget :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  let p := diagonalPositionCost deg Kcard adm C_tpp gUnit iUnit gBits fGrowth wc
  let q := (600 * C_T + 4 * hdrBound + 2000) * (wc + 6) + 3 * C_T + p
  have hq' : ((base + halo + p : ℕ) : ℝ) ≤ (m : ℝ) ^ (13 / 400 : ℝ) * (q : ℝ) := by
    have hp := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) p)
      (Real.one_le_rpow hm (by norm_num : (0 : ℝ) ≤ 13 / 400))
    unfold q
    push_cast at hbase ⊢
    linarith only [hbase, hhalo, hp]
  have hrest := position_work (adm := adm) (base := base) (halo := halo) (Kcard := Kcard)
    hh hd hq hJ hE hG ht
  have hcharge := position_charge hn (zero_lt_one.trans_le hm) hw hpos hsave
  have hrest' : ((h * 2 ^ h * (base + halo + p) : ℕ) : ℝ) ≤
      budget * ((32 * (wc + 6) * q : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul (32 * _), ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hq' (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hcharge.trans (mul_le_mul_of_nonneg_right hd₂ (by positivity))) (by positivity)
  apply hissue
  rw [show ∀ a b c : ℕ, a + b + c + 1 = b + (a + c + 1) by intros; omega]
  unfold diagonalIssueCost
  rw [Nat.cast_mul, Nat.cast_mul (1000 * _), mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Nat.cast_add, Nat.cast_add (1 + _)]
  conv_rhs => rw [mul_add]
  refine add_le_add (hRc.trans ?_) (((Nat.cast_le (α := ℝ)).mpr hrest).trans hrest')
  conv_rhs => rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_right hd₁ (by positivity))

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
