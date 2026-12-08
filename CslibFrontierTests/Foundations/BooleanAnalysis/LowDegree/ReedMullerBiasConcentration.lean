/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.ReedMullerBiasConcentration

/-!
# Tests for Low-Degree `𝔽₂`-Polynomial Bias and Correlation Concentration
-/

open Cslib.BitString Finset

namespace CslibFrontierTests.Foundations.BooleanAnalysis.LowDegree.ReedMullerBiasConcentration

/-- At degree `r = 2` on `Fin 16384` (where the inductive halving step triggers non-trivially),
every Boolean function `h` admits a quadratic `𝔽₂`-polynomial `P ∈ lowDegree (ZMod 2) (Fin 16384) 2`
with normalized `±1` correlation `|signBias (h + P)| < 2 ^ (-128)`, since the fraction of
correlating polynomials is at most `2 ^ (-16384) < 1`. -/
example (h : (Fin 16384 → Bool) → ZMod 2) :
    ∃ P : lowDegree (ZMod 2) (Fin 16384) 2, |signBias (h + P.val)| < (2 : ℝ) ^ (-128 : ℝ) := by
  let _ : Fintype (lowDegree (ZMod 2) (Fin 16384) 2) := Fintype.ofFinite _
  have htail := card_lowDegree_add_bias_ge_div_le (ι := Fin 16384) (r := 2) (by decide)
    (by simp) h
  have hlt1 : (2 : ℝ) ^ (-((Fintype.card (Fin 16384) : ℝ) / (64 * ((2 : ℕ) : ℝ))) ^ 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hprob_lt := htail.trans_lt hlt1
  by_contra hall
  push Not at hall
  have hexp : -(Fintype.card (Fin 16384) : ℝ) / (64 * ((2 : ℕ) : ℝ)) = -128 := by norm_num
  have hfilter : ({P : lowDegree (ZMod 2) (Fin 16384) 2 |
      (2 : ℝ) ^ (-(Fintype.card (Fin 16384) : ℝ) / (64 * ((2 : ℕ) : ℝ))) ≤
        |signBias (h + P.val)|} : Finset _) = univ :=
    eq_univ_of_forall fun P => mem_filter.mpr ⟨mem_univ P, by simpa only [hexp] using hall P⟩
  have hpos : (0 : ℝ) < Fintype.card (lowDegree (ZMod 2) (Fin 16384) 2) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  rw [hfilter, card_univ, div_self hpos.ne'] at hprob_lt
  exact lt_irrefl (1 : ℝ) hprob_lt

/-- Unshifted cubic (`r = 3`) witness on `Fin 24576`: `card_lowDegree_bias_ge_div_le` gives a
strictly sub-unit upper bound `2 ^ (-128 ^ 3) < 1` on the fraction of cubics with
`|signBias P| ≥ 2 ^ (-128)` at the first inductive step above `r = 2`. -/
example [Fintype (lowDegree (ZMod 2) (Fin 24576) 3)] :
    (#({P : lowDegree (ZMod 2) (Fin 24576) 3 |
        (2 : ℝ) ^ (-128 : ℝ) ≤ |signBias P.val|} : Finset _) : ℝ) /
      (Fintype.card (lowDegree (ZMod 2) (Fin 24576) 3) : ℝ) ≤
      (2 : ℝ) ^ (-(128 : ℝ) ^ 3) ∧
      (2 : ℝ) ^ (-(128 : ℝ) ^ 3) < 1 := by
  have h := card_lowDegree_bias_ge_div_le (ι := Fin 24576) (r := 3) (by decide) (by simp)
  have h1 : -(Fintype.card (Fin 24576) : ℝ) / (64 * ((3 : ℕ) : ℝ)) = -128 := by norm_num
  have h2 : (Fintype.card (Fin 24576) : ℝ) / (64 * ((3 : ℕ) : ℝ)) = 128 := by norm_num
  exact ⟨by simpa only [h1, h2] using h,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)⟩

end CslibFrontierTests.Foundations.BooleanAnalysis.LowDegree.ReedMullerBiasConcentration
