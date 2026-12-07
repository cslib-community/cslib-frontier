/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Extractor.Trevisan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Probability.Extractor.Trevisan`

Concrete non-vacuity, boundary, and executability witnesses covering:

* Column-partitioned RRV weak designs (`rrvDesignRows`, `rrvWeakDesign`), including the empty
  boundary `m = 0` and concrete overlap/reconstruction-bit bounds at `n = 2, m = 4`.
* Executable `TrinomialField` Horner evaluation (`trinomialHorner`) and Reed–Solomon ∘ Hadamard
  list-decodability (`exists_rsHadamard_listCode`).
* Trevisan extractor soundness (`isExtractor_trevisanExtractor`), bit-level agreement
  (`trevisanExtractorBits_eq`), concrete evaluation of `trevisanExtractorBits`, and the
  closed-form parameter instantiation (`isExtractor_trevisanExtractor_of_params`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Probability.Extractor.Trevisan

open Finset Cslib Cslib.Probability

/-! ### 1. RRV weak design witnesses and empty-block boundary -/

/-- Boundary check: zero blocks produce the empty list. -/
example : rrvDesignRows 2 0 = [] := rfl

/-- Concrete kernel-verified check of `rrvDesignRows 2 4`: produces 4 rows of length 2 with entries
in `[0, 4)`. -/
example : (rrvDesignRows 2 4).length = 4 ∧
    (rrvDesignRows 2 4).all (fun row => row.length == 2 && row.all (· < 4)) = true := by
  decide

/-- Concrete RRV weak design at `n = 2`, `m = 4`: 4 blocks of size 2 inside universe `2 * 4 = 8`,
with exact overlap bound `∑ j < i, 2 ^ #(overlap i j) ≤ 2 * i` and reconstruction bits `≤ 12`. -/
example :
    (rrvDesignRows 2 4).length = 4 ∧
    (∀ i : Fin 4,
      ∑ j : Fin i, 2 ^ #((rrvWeakDesign 2 4 (by decide)).overlap i (Fin.castLE i.isLt.le j)) ≤
        2 * (i : ℕ)) ∧
    (∀ i : Fin 4, Cslib.Crypto.PRG.NisanWigderson.reconstructionBits
      (rrvWeakDesign 2 4 (by decide)) i ≤ 12) :=
  ⟨length_rrvDesignRows 2 4,
    fun i => rrvWeakDesign_sum_two_pow_overlap_le 2 4 (by decide) i,
    fun i => rrvWeakDesign_reconstructionBits_le 2 4 (by decide) i⟩

/-! ### 2. Executable `trinomialHorner` and RS–Hadamard list decoding -/

/-- Concrete `trinomialHorner` range witness at `t = 0` (`GF(2²)`, code bound `4`). -/
example : trinomialHorner 0 [1, 2, 3] 2 < 2 ^ (2 * 3 ^ 0) :=
  trinomialHorner_lt 0 [1, 2, 3] 2 (by decide) (by decide)

/-- Concrete `exists_rsHadamard_listCode` witness (`t = 2`, `m_X = 64`, `δ = 1 / 32`, list size
`513`). -/
example :
    ∃ C : ListCode (BitString 64) (BitString (2 * (2 * 3 ^ 2))) Bool
        (Nat.floor (1 / (2 * (1 / 32 : ℝ) ^ 2)) + 1),
      C.encode = rsHadamardEncode 2 64 ∧ C.ListDecodes (1 / 2 - 1 / 32) := by
  refine exists_rsHadamard_listCode 2 64 (by norm_num) (by norm_num) ?_
  dsimp only [rsCoeffCount]
  norm_num

/-! ### 3. Trevisan extractor non-vacuity and executable bit-level agreement -/

/-- Concrete kernel-verified check of `trevisanExtractorBits` at `t = 0, m_X = 4, m_out = 2`:
seed length is `4 * 8 = 32` and output length is `2`. -/
example :
    (trevisanExtractorBits 0 4 2 (List.replicate 4 true) (List.replicate 32 false)).length = 2 := by
  decide

/-- Concrete `trevisanExtractor` non-vacuous `IsExtractor` and bit-level agreement witness:
`t = 2`, degree `2 * 3 ^ 2 = 18`, `m_X = 64`, `m_out = 2`, `ε = 1 / 4`, `k_ent = 25`. -/
example :
    IsExtractor (trevisanExtractor 2 64 2) (25 : ℝ) (1 / 4 : ℝ) ∧
    (∀ (x : BitString 64) (y : BitString (trevisanSeedLength 2)),
      trevisanExtractorBits 2 64 2 (List.ofFn x) (List.ofFn y) =
        List.ofFn (trevisanExtractor 2 64 2 x y)) := by
  refine ⟨isExtractor_trevisanExtractor (by decide) (by norm_num) (by norm_num) ?_ ?_,
    trevisanExtractorBits_eq 2 64 2⟩
  · dsimp only [rsCoeffCount]
    norm_num
  · have hfl : Nat.floor (1 / (2 * ((1 / 4 : ℝ) / (4 * (2 : ℕ))) ^ 2)) = 512 := by
      rw [show (1 / (2 * ((1 / 4 : ℝ) / (4 * (2 : ℕ))) ^ 2)) = (512 : ℕ) by norm_num,
        Nat.floor_natCast]
    rw [hfl]
    have harg : (2 : ℝ) * (2 : ℕ) * ((512 + 1 : ℕ) : ℝ) / (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ) := by
      norm_num
    have hlog := Real.logb_le_logb_of_le one_lt_two (by norm_num) harg
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
    norm_num at hlog ⊢
    linarith

/-- Concrete closed-form parameter instantiation via `isExtractor_trevisanExtractor_of_params` for
`sourceLen = 64`, `extOutLen = 2`, `extInvEps = 4`. -/
example :
    IsExtractor
      (trevisanExtractor (trevisanRsTrinStep 2 4 64) 64 2)
      (trevisanMinEntReq 2 4 : ℝ) (1 / (4 : ℝ)) :=
  isExtractor_trevisanExtractor_of_params (sourceLen := 64) (by decide) (by decide)

end CslibFrontierTests.Probability.Extractor.Trevisan
