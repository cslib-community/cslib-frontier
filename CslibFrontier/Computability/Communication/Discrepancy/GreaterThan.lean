/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.Discrepancy.GreaterThan.Distribution
public import CslibFrontier.Computability.Communication.Discrepancy.GreaterThan.Induction
public import CslibFrontier.Computability.Communication.Randomized
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Communication.Discrepancy.Transport
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrepancy Upper Bound for the Greater-Than Function

This module re-exports the Greater-Than hard distribution (`GreaterThan.Distribution`) and its
inductive rectangle discrepancy bound (`GreaterThan.Induction`), and deduces the `O(1 / √n)`
discrepancy upper bound and `log₂(n) / 2 - 6` public-coin randomized communication complexity lower
bound at error `1/3` for `greaterThanBits n` (following the standard shared-prefix coupling /
discrepancy lower bound for Greater-Than, e.g. Viola 2015).

## Main definitions

* `Cslib.Communication.greaterThanBits`: the Greater-Than Boolean function on `n`-bit strings
  (with `Fin.last` as the most significant bit), reusing `Cslib.Communication.greaterThan` via
  `Cslib.BitString.equivFin`.
* `Cslib.Communication.greaterThanDist`, `Cslib.Communication.greaterThanDistSucc`,
  `Cslib.Communication.greaterThanDistExplicit`: the hard joint distribution on pairs of bit
  strings, defined both recursively on the most significant bit and via an explicit three-step
  sampling procedure via `Cslib.Communication.greaterThanSplitAt`.

## Main results

* `Cslib.Communication.greaterThanDistExplicit_eq_greaterThanDistSucc`: the explicit three-step
  sampling distribution agrees identically with the recursive definition `greaterThanDistSucc`.
* `Cslib.Communication.discrepancy_greaterThanSucc_rect_lt`,
  `Cslib.Communication.discrepancy_greaterThanSucc_rect_le`: inductive rectangle discrepancy
  bounds for `greaterThanBits (m + 1)` under `greaterThanDistSucc m`.
* `Cslib.Communication.discrepancy_greaterThan_lt`:
  `discrepancy (greaterThanDist n hn) (greaterThanBits n) < 20 / √n` for every `n ≥ 1`.
* `Cslib.Communication.ecomplexity_greaterThan_lower_bound`: every `1/3`-error public-coin
  randomized protocol for `greaterThanBits n` requires at least `log₂(n) / 2 - 6` bits of
  communication.
-/

public section

namespace Cslib.Communication

open Finset Cslib Cslib.BitString Cslib.Communication Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-- The discrepancy of `GT_{m+1}` with respect to `μ_{m+1}`
is strictly less than `20 / √(m + 1)`. -/
private theorem discrepancy_greaterThanSucc_lt (m : ℕ) :
    Cslib.Communication.discrepancy (greaterThanDistSucc m) (greaterThanBits (m + 1)) <
      20 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
  obtain ⟨S, T, hST⟩ :=
    Cslib.Communication.exists_abs_sum_eq_discrepancy (greaterThanDistSucc m)
      (greaterThanBits (m + 1))
  rw [← hST]
  by_cases h : S.Nonempty ∧ T.Nonempty
  · refine (discrepancy_greaterThanSucc_rect_lt m S T h.1 h.2).trans_le ?_
    have hcard_le (A : Finset (BitString (m + 1))) : (A.card : ℝ) / (2 ^ (m + 1) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := Finset.card_le_univ A
      rw [BitString.card] at this
      exact_mod_cast this
    have hsqrt_le :
        Real.sqrt ((S.card / (2 ^ (m + 1) : ℝ)) * (T.card / (2 ^ (m + 1) : ℝ))) ≤ 1 :=
      Real.sqrt_le_one.mpr
        ((mul_le_mul (hcard_le S) (hcard_le T) (by positivity) zero_le_one).trans_eq (one_mul 1))
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at h
    rcases h with rfl | rfl
    · simp only [Finset.sum_empty, abs_zero]
      positivity
    · simp only [Finset.sum_empty, Finset.sum_const_zero, abs_zero]
      positivity

/-- For every `n ≥ 1`, the discrepancy of `GT_n` with respect to `greaterThanDist n hn` is
strictly less than `20 / √n`. -/
theorem discrepancy_greaterThan_lt (n : ℕ) (hn : 0 < n) :
    Cslib.Communication.discrepancy (greaterThanDist n hn) (greaterThanBits n) <
      20 / Real.sqrt (n : ℝ) := by
  let e : BitString (n - 1 + 1) ≃ BitString n :=
    Equiv.arrowCongr (finCongr (Nat.sub_add_cancel hn)) (Equiv.refl Bool)
  have hdisc :
      Cslib.Communication.discrepancy (greaterThanDist n hn) (greaterThanBits n) =
        Cslib.Communication.discrepancy (greaterThanDistSucc (n - 1))
          (fun x y => greaterThanBits n (e x) (e y)) :=
    (Cslib.Communication.discrepancy_comap_equiv e e (greaterThanDist n hn)
      (greaterThanDistSucc (n - 1)) (greaterThanBits n) fun x y => by
        change greaterThanDistSucc (n - 1) (x, y) =
          ((greaterThanDistSucc (n - 1)).map (Equiv.prodCongr e e)) (e x, e y)
        rw [Cslib.Probability.PMF.map_equiv_apply]
        simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
          Equiv.symm_apply_apply]).symm
  rw [hdisc]
  have hgt : (fun x y : BitString (n - 1 + 1) => greaterThanBits n (e x) (e y)) =
      greaterThanBits (n - 1 + 1) := by
    funext x y
    simp only [greaterThanBits, Cslib.Communication.greaterThan, Fin.lt_def]
    congr 1
    have hval (z : BitString (n - 1 + 1)) :
        (BitString.equivFin n (e z) : ℕ) = (BitString.equivFin (n - 1 + 1) z : ℕ) := by
      rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum]
      refine (Equiv.sum_comp (finCongr (Nat.sub_add_cancel hn))
        (fun i : Fin n => (e z i).toNat * 2 ^ (i : ℕ))).symm.trans ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [e, Equiv.arrowCongr_apply, finCongr_apply]
    simp [hval]
  rw [hgt]
  have hsub : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
  simpa [hsub] using discrepancy_greaterThanSucc_lt (n - 1)

/-- Public-coin randomized communication complexity lower bound for the `n`-bit Greater-Than
function: any `1/3`-error public-coin protocol requires at least `log₂(n) / 2 - 6` bits. -/
theorem ecomplexity_greaterThan_lower_bound (n : ℕ) (hn : 0 < n) :
    ENNReal.ofReal (Real.logb 2 (n : ℝ) / 2 - 6) ≤
      (Cslib.Communication.PublicCoin.ecomplexityFun (1 / 3) (greaterThanBits n) : ℝ≥0∞) := by
  cases h : Cslib.Communication.PublicCoin.ecomplexityFun (1 / 3) (greaterThanBits n)
      using ENat.recTopCoe with
  | top => simp
  | coe c =>
      have hle' : Cslib.Communication.PublicCoin.ecomplexityFun (1 / 2 - 1 / 6)
          (greaterThanBits n) ≤ c := by
        rw [show (1 / 2 - 1 / 6 : ℝ) = 1 / 3 by norm_num]
        exact h.le
      have hdisc := Cslib.Communication.PublicCoin.two_mul_le_two_pow_mul_discrepancy
        (γ := 1 / 6) (c := c) hle' (greaterThanDist n hn)
      have hlt := discrepancy_greaterThan_lt n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hbound : Real.sqrt (n : ℝ) ≤ 60 * (2 : ℝ) ^ c := by
        have h1 : (1 / 3 : ℝ) < (2 : ℝ) ^ c * (20 / Real.sqrt (n : ℝ)) := by
          have : (2 : ℝ) ^ c * Cslib.Communication.discrepancy (greaterThanDist n hn)
              (greaterThanBits n) < (2 : ℝ) ^ c * (20 / Real.sqrt (n : ℝ)) :=
            mul_lt_mul_of_pos_left hlt (by positivity)
          linarith
        have h2 := (lt_div_iff₀ (Real.sqrt_pos.mpr hn_pos)).mp (by
          rw [← mul_div_assoc] at h1; exact h1)
        linarith
      have hlog : Real.logb 2 (n : ℝ) / 2 - 6 ≤ (c : ℝ) := by
        have h60 : Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ (c + 6) := by
          have : (60 : ℝ) ≤ 64 := by norm_num
          have h64 : (2 : ℝ) ^ (c + 6) = 64 * (2 : ℝ) ^ c := by rw [pow_add]; ring
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ c by positivity]
        have hlog1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          (Real.sqrt_pos.mpr hn_pos) h60
        rw [Real.logb_two_pow, Real.sqrt_eq_rpow,
          Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hlog1
        cast_linarith
      rw [ENat.toENNReal_coe]
      simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hlog

end Cslib.Communication
