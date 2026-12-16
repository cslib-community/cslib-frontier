/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.SignedDigitStream.NumExpr
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.Multiplication
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.Reciprocal
import Mathlib.Tactic.Linarith

/-!
# The digits of a normalized expression

The signed digits of a normalized expression, from the signed digits of its leaves, by the
scaled approximations of this namespace: every node outputs the difference digits of
an approximation of its value. This is a pure specification; no procedure computes it here.

## Main definitions

* `Cslib.SignedDigitStream.Dig`: the signed digits `{-6, ..., 6}`.
* `Cslib.SignedDigitStream.NumExpr.digits`: the digits of an expression.
* `Cslib.SignedDigitStream.rankDigits`: the digits of a zero-padded order statistic.

## Main results

* `Cslib.SignedDigitStream.NumExpr.streamVal_digits`: the digits of a normalized expression
  represent its value.
* `Cslib.SignedDigitStream.streamVal_rankDigits`: the rank digits represent the order statistic.
-/

public section

namespace Cslib.SignedDigitStream

/-- A signed digit in `{-6, ..., 6}`. -/
abbrev Dig : Type := {d : ℤ // d ∈ Set.Icc (-6 : ℤ) 6}

/-- The digit of an integer, clipped. -/
@[expose] def toDig (d : ℤ) : Dig :=
  ⟨max (-6) (min 6 d), le_max_left _ _, max_le (by decide) (min_le_left _ _)⟩

theorem toDig_val {d : ℤ} (h : IsSignedDigit d) : (toDig d).val = d := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  simp only [toDig]
  omega

theorem isSignedStream_val (x : ℕ → Dig) : IsSignedStream fun j => (x j).val := fun j =>
  abs_le.2 (x j).property

/-- The digits of a scaled approximation. -/
@[expose] def ofApprox (N : ℕ → ℤ) (t : ℕ) : Dig := toDig (diffDigit N t)

theorem streamVal_ofApprox {z : ℝ} {N : ℕ → ℤ} (hz : |z| ≤ 1) (hN : IsScaledApprox z N) :
    (streamVal fun t => (ofApprox N t).val) = z := by
  have h : (fun t => (ofApprox N t).val) = diffDigit N :=
    funext fun t => toDig_val (diffDigit_isSignedStream hz hN t)
  rw [h, streamVal_diffDigit hz hN]

/-- The digit zero. -/
@[expose] def zeroDig : Dig := ⟨0, by decide⟩

/-- The digits of the `k`-th largest of the first `n` operand streams, padded with zeros. -/
@[expose] def rankDigits (k n : ℕ) (x : ℕ → ℕ → Dig) : ℕ → Dig :=
  ofApprox (zeroPaddedRankApprox k (Finset.range n) fun i j => (x i j).val)

/-- The rank digits represent the zero-padded order statistic of normalized operands. -/
theorem streamVal_rankDigits (k n : ℕ) (x : ℕ → ℕ → Dig)
    (hx : ∀ i < n, |streamVal fun t => (x i t).val| ≤ 1) :
    (streamVal fun t => (rankDigits k n x t).val) =
      Finset.kthLargest k (Finset.range n) (fun i => streamVal fun t => (x i t).val) := by
  have hbound : |Finset.kthLargest k (Finset.range n)
      (fun i => streamVal fun t => (x i t).val)| ≤ 1 := by
    rw [abs_of_nonneg Finset.kthLargest_nonneg]
    exact Finset.kthLargest_le (by norm_num) fun i hi =>
      (abs_le.mp (hx i (Finset.mem_range.mp hi))).2
  exact streamVal_ofApprox hbound
    (zeroPaddedRankApprox_isScaledApprox k _ fun i _ => isSignedStream_val (x i))

private theorem streamVal_neg (x : ℕ → ℤ) : (streamVal fun j => -x j) = -streamVal x := by
  simp only [streamVal, Int.cast_neg, neg_div, tsum_neg]

namespace NumExpr

variable {ι : Type}

/-- **The digits of an expression** from the digits `x` of its leaves. -/
@[expose] def digits (x : ι → ℕ → Dig) : NumExpr ι → ℕ → Dig
  | leaf i => x i
  | const p q => ofApprox (ratApprox ((p : ℚ) / q))
  | neg e => fun t => toDig (-(digits x e t).val)
  | add v r a b => ofApprox (shiftClipApprox ((v : ℤ) + 1 - r) fun j =>
      (ofApprox (pairAvgApprox (fun j => (digits x a j).val) (fun j => (digits x b j).val)) j).val)
  | mul a b => ofApprox (mulApprox (fun j => (digits x a j).val) (fun j => (digits x b j).val))
  | maximum a b => ofApprox (maxApprox (fun j => (digits x a j).val) (fun j => (digits x b j).val))
  | minimum a b => ofApprox (minApprox (fun j => (digits x a j).val) (fun j => (digits x b j).val))
  | recip a => ofApprox (recip64Approx fun j => (digits x a j).val)

/-- **The digits of a normalized expression represent its value.** -/
theorem streamVal_digits (x : ι → ℕ → Dig) {e : NumExpr ι}
    (he : e.Valid fun i => streamVal fun j => (x i j).val) :
    (streamVal fun t => (digits x e t).val) = e.eval fun i => streamVal fun j => (x i j).val := by
  set a : ι → ℝ := fun i => streamVal fun j => (x i j).val
  induction e with
  | leaf i => rfl
  | const p q =>
    obtain ⟨hp, hq⟩ := he
    have hval : (((p : ℚ) / q : ℚ) : ℝ) = (p : ℝ) / q := by push_cast; rfl
    have hz : |(((p : ℚ) / q : ℚ) : ℝ)| ≤ 1 := by
      rw [hval]
      exact abs_eval_le_one (e := (const p q : NumExpr ι)) (a := a) ⟨hp, hq⟩
    rw [digits, streamVal_ofApprox hz (ratApprox_isScaledApprox _), hval]
    rfl
  | neg e ih =>
    have h (t : ℕ) : (toDig (-(digits x e t).val)).val = -(digits x e t).val :=
      toDig_val (by rw [IsSignedDigit, abs_neg]; exact isSignedStream_val _ t)
    simp only [digits, h, streamVal_neg, ih he, eval]
  | add v r u w ihu ihw =>
    obtain ⟨hu, hw, hr, hb⟩ := he
    have hU := abs_eval_le_one hu
    have hW := abs_eval_le_one hw
    have havg : |(u.eval a + w.eval a) / 2| ≤ 1 := by
      rw [abs_div, abs_two]
      linarith [abs_add_le (u.eval a) (w.eval a)]
    have hs := streamVal_ofApprox havg (by
      rw [← ihu hu, ← ihw hw]
      exact pairAvgApprox_isScaledApprox (isSignedStream_val _) (isSignedStream_val _))
    have hsig : IsSignedStream fun j => (ofApprox (pairAvgApprox (fun j => (digits x u j).val)
        (fun j => (digits x w j).val)) j).val := isSignedStream_val _
    have hscale : (2 : ℝ) ^ ((v : ℤ) + 1 - r) * ((u.eval a + w.eval a) / 2) =
        2 ^ v / 2 ^ r * (u.eval a + w.eval a) := by
      rw [zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast,
        zpow_one]
      ring
    have hclip : shiftClipVal ((v : ℤ) + 1 - r) ((u.eval a + w.eval a) / 2) =
        2 ^ v / 2 ^ r * (u.eval a + w.eval a) := by
      rw [shiftClipVal, hscale]
      obtain ⟨h₁, h₂⟩ := abs_le.1 hb
      rw [min_eq_right h₂, max_eq_right h₁]
    have happrox := shiftClipApprox_isScaledApprox ((v : ℤ) + 1 - r) hsig
    rw [hs, hclip] at happrox
    rw [digits, streamVal_ofApprox hb happrox]
    rfl
  | mul u w ihu ihw =>
    obtain ⟨hu, hw⟩ := he
    have h := mulApprox_isScaledApprox (isSignedStream_val (digits x u))
      (isSignedStream_val (digits x w))
    rw [ihu hu, ihw hw] at h
    rw [digits, streamVal_ofApprox (abs_eval_le_one (e := mul u w) ⟨hu, hw⟩) h]
  | maximum u w ihu ihw =>
    obtain ⟨hu, hw⟩ := he
    have h := maxApprox_isScaledApprox (isSignedStream_val (digits x u))
      (isSignedStream_val (digits x w))
    rw [ihu hu, ihw hw] at h
    rw [digits, streamVal_ofApprox (abs_eval_le_one (e := maximum u w) ⟨hu, hw⟩) h]
  | minimum u w ihu ihw =>
    obtain ⟨hu, hw⟩ := he
    have h := minApprox_isScaledApprox (isSignedStream_val (digits x u))
      (isSignedStream_val (digits x w))
    rw [ihu hu, ihw hw] at h
    rw [digits, streamVal_ofApprox (abs_eval_le_one (e := minimum u w) ⟨hu, hw⟩) h]
  | recip u ihu =>
    obtain ⟨hu, hmem⟩ := he
    have hmem' : (streamVal fun j => (digits x u j).val) ∈ Set.Icc (1 / 4 : ℝ) 1 := by
      rw [ihu hu]
      exact hmem
    have h := recip64Approx_isScaledApprox (isSignedStream_val (digits x u)) hmem'
    rw [ihu hu] at h
    rw [digits, streamVal_ofApprox (abs_eval_le_one (e := recip u) ⟨hu, hmem⟩) h]

end NumExpr

end Cslib.SignedDigitStream
