/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.KeyDerivation.RandomOracle.Concrete

/-!
# Concrete tests and sharpness witnesses for random-oracle KDF

Exercises `CslibFrontier.Crypto.Computational.KeyDerivation.RandomOracle.Concrete` as a standalone
private `module` on concrete secret, leakage, and digest parameters:

1. Query-only list-guessing RO-KDF bound (`16`-bit secrets, `128`-bit digests) discharging the
   list-guessing bound via `listGuessAdvantage_le_mul_guessAdvantage` and
   `guessAdvantage_uniformOfFintype_const`.
2. Query-only singleton-guessing RO-KDF bound (`k = 64`, `m = 128`, `128`-bit digests).
3. Matching `16`-query sharpness pair (`k = 8, m = 8, outLen = 128, q = 16`): query-only upper
   bound `q / 256` paired with `Game.IndistinguishableWithin.not_of_lt` against the certified
   uniform strict oracle-PPT witness `candScanWordDistinguisher`
   (`isPPT_bitStringSuffix_candScan`), plus the `m = 0` boundary check.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteRoKdf

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.KeyDerivation Turing.MultiTapeTM
open Cslib.Probability.PMF (uniformOfFintype)
open scoped NNReal

/-! ### 1. Query-only list-guessing transfer on `16`-bit secrets and `128`-bit digests -/

example :
    Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher (fun _ => Unit)) n =>
        roRealOutput (uniformOfFintype (BitString 16)) (fun _ => ())
          (toBitStringRODistinguisher (fun _ => 16) (fun _ => 128) D n))
      (fun (D : WordRODistinguisher (fun _ => Unit)) n =>
        roIdealOutput (uniformOfFintype (BitString 16)) (fun _ => ())
          (toBitStringRODistinguisher (fun _ => 16) (fun _ => 128) D n))
      (WithinWordROQueries (fun _ => encBitString 128))
      (fun _ q => q * (1 / 2 ^ 16 : ℝ≥0)) := by
  refine indistinguishableWithin_wordRO_of_listGuess _ _ _ _ fun _ q B hB => ?_
  refine (listGuessAdvantage_le_mul_guessAdvantage _ _ hB).trans ?_
  rw [guessAdvantage_uniformOfFintype_const () _]
  norm_num [BitString]

/-! ### 2. Query-only singleton-guessing transfer on `(k = 64, m = 128)` BitStrings -/

example :
    Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher (fun _ => BitString 64)) n =>
        roRealOutput (uniformOfFintype (BitString (64 + 128)))
          (Fin.take 64 (Nat.le_add_right 64 128))
          (toBitStringRODistinguisher (fun _ => 64 + 128) (fun _ => 128) D n))
      (fun (D : WordRODistinguisher (fun _ => BitString 64)) n =>
        roIdealOutput (uniformOfFintype (BitString (64 + 128)))
          (Fin.take 64 (Nat.le_add_right 64 128))
          (toBitStringRODistinguisher (fun _ => 64 + 128) (fun _ => 128) D n))
      (WithinWordROQueries (fun _ => encBitString 128))
      (fun _ q => q * (1 / 2 ^ 128 : ℝ≥0)) :=
  indistinguishableWithin_bitStringWordRO_of_guess (fun _ => 64 + 128) (fun _ => 128)
    (fun _ => uniformOfFintype (BitString (64 + 128)))
    (fun _ => Fin.take 64 (Nat.le_add_right 64 128)) fun _ _ A _ =>
      guessAdvantage_uniformOfFintype_take_le 64 128 (A _)

/-! ### 3. Matching `16`-query PPT sharpness witness and `m = 0` boundary -/

example :
    Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher (fun _ => BitString 8)) n =>
        roRealOutput (uniformOfFintype (BitString (8 + 8)))
          (Fin.take 8 (Nat.le_add_right 8 8))
          (toBitStringRODistinguisher (fun _ => 8 + 8) (fun _ => 128) D n))
      (fun (D : WordRODistinguisher (fun _ => BitString 8)) n =>
        roIdealOutput (uniformOfFintype (BitString (8 + 8)))
          (Fin.take 8 (Nat.le_add_right 8 8))
          (toBitStringRODistinguisher (fun _ => 8 + 8) (fun _ => 128) D n))
      (WithinWordROQueries (fun _ => encBitString 128))
      (fun _ q => q * (1 / 2 ^ 8 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher (fun _ => BitString 8)) n =>
        roRealOutput (uniformOfFintype (BitString (8 + 8)))
          (Fin.take 8 (Nat.le_add_right 8 8))
          (toBitStringRODistinguisher (fun _ => 8 + 8) (fun _ => 128) D n))
      (fun (D : WordRODistinguisher (fun _ => BitString 8)) n =>
        roIdealOutput (uniformOfFintype (BitString (8 + 8)))
          (Fin.take 8 (Nat.le_add_right 8 8))
          (toBitStringRODistinguisher (fun _ => 8 + 8) (fun _ => 128) D n))
      (WithinWordROQueries (fun _ => encBitString 128))
      (fun _ _ => 1 / 17) ∧
    (candScanWordDistinguisher (bitStringSuffixWordCandidates (fun _ => 8) (fun _ => 16))
      (fun _ => encBitString 8)).IsPPT (fun _ => encBitString 8) := by
  refine ⟨indistinguishableWithin_bitStringWordRO_of_guess (fun _ => 8 + 8) (fun _ => 128)
      (fun _ => uniformOfFintype (BitString (8 + 8)))
      (fun _ => Fin.take 8 (Nat.le_add_right 8 8)) fun _ _ A _ =>
        guessAdvantage_uniformOfFintype_take_le 8 8 (A _), ?_, ?_⟩
  · refine Game.IndistinguishableWithin.not_of_lt 0 16
      (candScanWordDistinguisher (bitStringSuffixWordCandidates (fun _ => 8) (fun _ => 16))
        (fun _ => encBitString 8))
      (fun x t => isQueryBounded_bitStringSuffix_candScan
        (fun _ => 8) (fun _ => 8) (fun _ => 16) 0 x (encBitString 128 t)) ?_
    have hge := roAdvantage_bitStringSuffix_candScan_ge
      (fun _ => 8) (fun _ => 8) (fun _ => 128) (fun _ => 16) (n := 0) (by decide)
    rw [← NNReal.coe_lt_coe]
    refine hge.trans_lt' ?_
    norm_num
  · exact isPPT_bitStringSuffix_candScan (ComputableInPolyTime.const 8)
      (ComputableInPolyTime.const 16)

example :
    ¬ Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher (fun _ => BitString 8)) n =>
        roRealOutput (uniformOfFintype (BitString (8 + 0)))
          (Fin.take 8 (Nat.le_add_right 8 0))
          (toBitStringRODistinguisher (fun _ => 8 + 0) (fun _ => 128) D n))
      (fun (D : WordRODistinguisher (fun _ => BitString 8)) n =>
        roIdealOutput (uniformOfFintype (BitString (8 + 0)))
          (Fin.take 8 (Nat.le_add_right 8 0))
          (toBitStringRODistinguisher (fun _ => 8 + 0) (fun _ => 128) D n))
      (WithinWordROQueries (fun _ => encBitString 128))
      (fun _ _ => 1 / 2) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 1
    (candScanWordDistinguisher (bitStringSuffixWordCandidates (fun _ => 0) (fun _ => 1))
      (fun _ => encBitString 8))
    (fun x t => isQueryBounded_bitStringSuffix_candScan
      (fun _ => 8) (fun _ => 0) (fun _ => 1) 0 x (encBitString 128 t)) ?_
  have hge := roAdvantage_bitStringSuffix_candScan_ge
    (fun _ => 8) (fun _ => 0) (fun _ => 128) (fun _ => 1) (n := 0) (by decide)
  rw [← NNReal.coe_lt_coe]
  refine hge.trans_lt' ?_
  norm_num

end CslibFrontierTests.Crypto.ConcreteRoKdf
