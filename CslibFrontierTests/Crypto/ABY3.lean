/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.ABY3.Truncation
import CslibFrontier.Crypto.Protocols.MPC.ABY3.Reshare
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Checked Non-Vacuity and Boundary Witnesses for ABY3

Evaluates the ABY3 dot-product sharing and fixed-point truncation (`Trunc1` and `Trunc2`) at
concrete parameters (`k = 8, d = 2, x = -20` over `ZMod 256`), and checks that each no-wrap
predicate is needed: when it fails, the truncation error exceeds `1`.
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.Crypto.ABY3

open Cslib.Crypto.Protocols.MPC.Replicated3PC
open Cslib.Crypto.Protocols.MPC.ABY3

private def witnessDotX : Fin 4 → RSS3Share (ZMod (2 ^ 8))
  | 0 => ![10, 20, -29]
  | 1 => ![5, 7, -10]
  | 2 => ![30, 40, -75]
  | 3 => ![12, 13, -26]

private def witnessDotY : Fin 4 → RSS3Share (ZMod (2 ^ 8))
  | 0 => ![1, 1, 1]
  | 1 => ![2, 1, 1]
  | 2 => ![2, 2, 2]
  | 3 => ![5, 6, -10]

private def witnessZero256 : RSS3Share (ZMod (2 ^ 8)) := ![17, 29, -46]

private def witnessShareNeg20 : RSS3Share (ZMod (2 ^ 8)) := ![100, 50, 86]

/-- Concrete witness (`k = 8, d = 2, x = -20`): length-4 dot product equals `-20`, `trunc1` has
error `≤ 1`, and the exact wrap probabilities of `trunc1` and `trunc2` equal `20 / 256`. -/
private theorem witness_aby3_k8_d2_neg20 :
    reconstruct (dotProdShare witnessDotX witnessDotY witnessZero256) = (-20 : ZMod (2 ^ 8)) ∧
    |trunc1 8 2 (witnessShareNeg20 0) (witnessShareNeg20 1 + witnessShareNeg20 2) -
      (-20 : ℤ) / (2 ^ 2 : ℤ)| ≤ 1 ∧
    trunc1WrapProb 8 (-20) = (20 : ℝ) / 256 ∧
    trunc2WrapProb 8 (-20) = (20 : ℝ) / 256 := by
  have hzero : reconstruct witnessZero256 = 0 := by
    simp only [reconstruct, witnessZero256, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hshare : reconstruct witnessShareNeg20 = (-20 : ZMod (2 ^ 8)) := by decide
  have hsum : witnessShareNeg20 0 + (witnessShareNeg20 1 + witnessShareNeg20 2) =
      ((-20 : ℤ) : ZMod (2 ^ 8)) := by
    rw [show witnessShareNeg20 0 + (witnessShareNeg20 1 + witnessShareNeg20 2) =
        reconstruct witnessShareNeg20 by simp only [reconstruct]; ring, hshare]
    norm_num
  have hbound : |(-20 : ℤ)| ≤ (2 ^ 8 : ℤ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [reconstruct_dotProdShare witnessDotX witnessDotY witnessZero256 hzero]
    simp only [Fin.sum_univ_four, reconstruct, witnessDotX, witnessDotY,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · exact trunc1_error_le_one_of_noWrap hsum (Or.inr ⟨by norm_num, by
      have hval : ((100 : ZMod (2 ^ 8)).val : ℤ) = 100 := by
        exact_mod_cast ZMod.val_natCast_of_lt (n := 2 ^ 8) (a := 100) (by norm_num)
      change ((100 : ZMod (2 ^ 8)).val : ℤ) < (2 ^ 8 : ℤ) - |(-20 : ℤ)|
      rw [hval]
      norm_num⟩)
  · rw [trunc1WrapProb_eq hbound]
    norm_num
  · rw [trunc2WrapProb_eq hbound]
    norm_num

/-- Negative boundary witness: when `Trunc1NoWrap` fails (`x = 20`, `u = 10 < 20`, `v = 10`),
`trunc1 8 2 u v` suffers a wrap-around error far exceeding `1` (proving `Trunc1NoWrap` is
essential). -/
theorem witness_trunc1_wrap_error :
    (10 : ZMod (2 ^ 8)) + (10 : ZMod (2 ^ 8)) = ((20 : ℤ) : ZMod (2 ^ 8)) ∧
    ¬ Trunc1NoWrap 8 20 (10 : ZMod (2 ^ 8)) ∧
    1 < |trunc1 8 2 (10 : ZMod (2 ^ 8)) (10 : ZMod (2 ^ 8)) - (20 : ℤ) / (2 ^ 2 : ℤ)| := by
  have h10 : (10 : ZMod (2 ^ 8)).val = 10 := ZMod.val_natCast_of_lt (by norm_num)
  refine ⟨by norm_num, ?_, ?_⟩
  · intro h
    rcases h with ⟨_, hle⟩ | ⟨hneg, _⟩
    · rw [h10] at hle
      norm_num at hle
    · norm_num at hneg
  · simp only [trunc1, h10]
    norm_num

/-- Negative boundary witness: when `Trunc2NoWrap` fails (`x = 20`, `r = 250`,
`x + r.val = 270 ≥ 256`), `trunc2 8 2 (20 + r) r` suffers a wrap-around error far exceeding `1`. -/
theorem witness_trunc2_wrap_error :
    ¬ Trunc2NoWrap 8 20 (250 : ZMod (2 ^ 8)) ∧
    1 < |trunc2 8 2 ((20 : ZMod (2 ^ 8)) + 250) 250 - (20 : ℤ) / (2 ^ 2 : ℤ)| := by
  have h250 : (250 : ZMod (2 ^ 8)).val = 250 := ZMod.val_natCast_of_lt (by norm_num)
  have hsum : ((20 : ZMod (2 ^ 8)) + 250).val = 14 := by
    have heq : (20 : ZMod (2 ^ 8)) + 250 = (14 : ZMod (2 ^ 8)) := by decide
    rw [heq]
    exact ZMod.val_natCast_of_lt (by norm_num)
  refine ⟨?_, ?_⟩
  · intro h
    have h2 := h.2
    rw [h250] at h2
    norm_num at h2
  · simp only [trunc2, h250, hsum]
    norm_num

end CslibFrontierTests.Crypto.ABY3
