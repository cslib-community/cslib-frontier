/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Separation
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Examples at `T = 1` for Salted Linkable Ring Signatures

This module instantiates the concrete `AI-ROM` unforgeability and anonymity bounds of
`CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Bounds` at one online oracle query over
the toy parameters `toyLrsSpec` (`K = G = R = Tg = ZMod 5`) with a two-member ring (`n = 2`) and
`Salt = BitString 20`, showing that the bounds are nontrivial for multi-member rings.

## Main results

* `Cslib.Crypto.AIROM.toyLrsForge_lt_of_queryBounded_one`: with `S = 1500` advice bits and ring size
  `2`, every one-query adversary with salt-fresh forging probability at most `1 / 4` at presampling
  budget `P = 7520` forges with probability below `5 / 8`.
* `Cslib.Crypto.AIROM.toyLrsAnon_lt_of_queryBounded_one`: with `S = 8` advice bits and ring size
  `2`, every one-query adversary with salt-fresh anonymity advantage at most `1 / 16` at presampling
  budget `P = 16384` has anonymity advantage below `1 / 8`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-- **`T = 1` unforgeability example.** Over `toyLrsSpec` with uniform keys on a two-member ring,
`S = 1500`, no signing queries, and `Salt = BitString 20`, a one-query adversary whose salt-fresh
forging probability at budget `P = 7520` is at most `1 / 4` forges with probability below `5 / 8`.
Choosing `eps = 1 / 4 > 1 / 5` covers random-guess verification over `ZMod 5`. -/
public theorem toyLrsForge_lt_of_queryBounded_one {State : Type}
    (A : SaltedLRSForgeAdversary (BitString 20) (ZMod 5) Unit (ZMod 5) (ZMod 5) (ZMod 5) State 2
      1500)
    (hA : A.IsQueryBounded 1)
    (hfresh : ∀ σ : BitString 1500, SaltFreshSearchBound 7520
      (saltedLrsForgeBody toyLrsSpec ($ᵗ (Fin 2 → ZMod 5)) 0 (A.online σ)) (1 / 4)) :
    (Game.succProbability (saltedLrsForgeGame toyLrsSpec ($ᵗ (Fin 2 → ZMod 5)) 0 A) : ℝ) <
      5 / 8 := by
  have hb := airom_saltedLrsForge_le_two (P := 7520) toyLrsSpec ($ᵗ (Fin 2 → ZMod 5)) A hA
    (slack := 4) (by norm_num) (by norm_num) hfresh
  rw [show (-(4 : ℝ)) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast] at hb
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hb
  refine hb.trans_lt ?_
  norm_num

/-- **`T = 1` anonymity example.** Over `toyLrsSpec` with uniform keys on a two-member ring,
`S = 8`, and `Salt = BitString 20`, a one-query adversary whose salt-fresh anonymity advantage at
budget `P = 16384` is at most `1 / 16` has anonymity advantage below `1 / 8`. -/
public theorem toyLrsAnon_lt_of_queryBounded_one {State : Type}
    (A : SaltedLRSAnonAdversary (BitString 20) (ZMod 5) Unit (ZMod 5) (ZMod 5) (ZMod 5) State 2 8)
    (hA : A.IsQueryBounded 1)
    (hfresh : ∀ σ : BitString 8, SaltFreshDistBound 16384
      (saltedLrsAnonBody toyLrsSpec ($ᵗ (Fin 2 → ZMod 5)) false (A.online σ))
      (saltedLrsAnonBody toyLrsSpec ($ᵗ (Fin 2 → ZMod 5)) true (A.online σ)) (1 / 16)) :
    (Game.advantage (saltedLrsAnonGame toyLrsSpec ($ᵗ (Fin 2 → ZMod 5)) false A)
      (saltedLrsAnonGame toyLrsSpec ($ᵗ (Fin 2 → ZMod 5)) true A) : ℝ) < 1 / 8 := by
  have hb := airom_saltedLrsAnon_le (P := 16384) toyLrsSpec ($ᵗ (Fin 2 → ZMod 5)) A hA
    (by norm_num) (slack := 8) (by norm_num) hfresh
  rw [show (-(8 : ℝ)) = ((-8 : ℤ) : ℝ) by norm_num, Real.rpow_intCast] at hb
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hb
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  refine hb.trans_lt ?_
  norm_num
  linarith

end Cslib.Crypto.AIROM
