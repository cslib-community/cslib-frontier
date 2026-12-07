/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.CircularCorrelationRobust.Concrete

/-!
# Regression checks for concrete circular correlation robustness attacks

Private standalone test module exercising the finite-domain and word-level concrete attacks in
`CslibFrontier.Crypto.Computational.CircularCorrelationRobust.Concrete`:
* 1-query tweak-unique `smallKeyAttack` on `ZMod 4` keys in `ZMod 16` (`3 / 4 ≤ advantage`);
* 2-query tweak-unique `sepAttack` on `ZMod 8` (`advantage = 7 / 8`);
* 2-query non-tweak-unique `repeatTweakAttack` on `ZMod 4 × Bool` (`advantage = 1 / 2`);
* `twoQuerySepXorDistinguisher` (`k = 0` tweak-uniqueness guard, `k = 1` exact `1 / 2` advantage
  against `xorWordHash`, `IsOraclePPT`, and `not_circularCorrelationRobust_xorWordHash`).
-/

-- Private test module validating imports without exporting test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteCircularCorrelationRobust

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private theorem ccr_finite_attack_checks :
    (CCR.smallKeyAttack (fun (_ : ZMod 4) (_ : ZMod 4) => (0 : ZMod 16))
        (fun r => r) 0 0).IsQueryBounded 1 ∧
      CCR.IsTweakUnique
        (CCR.smallKeyAttack (fun (_ : ZMod 4) (_ : ZMod 4) => (0 : ZMod 16)) (fun r => r) 0 0) ∧
      (3 : ℝ≥0) / 4 ≤
        CCR.advantage (fun (_ : ZMod 4) (_ : ZMod 4) => (0 : ZMod 16))
          (fun r : ZMod 4 => r) (fun _ : ZMod 4 => (0 : ZMod 16))
          (CCR.smallKeyAttack (fun (_ : ZMod 4) (_ : ZMod 4) => (0 : ZMod 16))
            (fun r => r) 0 0) ∧
      (CCR.sepAttack (fun t : ZMod 8 => t) (0 : ZMod 8) 0 1).IsQueryBounded 2 ∧
      CCR.IsTweakUnique (CCR.sepAttack (fun t : ZMod 8 => t) (0 : ZMod 8) 0 1) ∧
      CCR.advantage (fun x t : ZMod 8 => x + t) (fun r : ZMod 8 => r)
          (fun _ : ZMod 8 => (0 : ZMod 8))
          (CCR.sepAttack (fun t : ZMod 8 => t) (0 : ZMod 8) 0 1) =
        (7 : ℝ≥0) / 8 ∧
      (CCR.repeatTweakAttack (L := ZMod 4) (T := ZMod 4) (K := ZMod 4) 0 0).IsQueryBounded 2 ∧
      CCR.advantage (fun (x t : ZMod 4) => (x + t, false))
          (fun r : ZMod 4 => r) (fun _ : ZMod 4 => ((0 : ZMod 4), true))
          (CCR.repeatTweakAttack (L := ZMod 4) (T := ZMod 4) (K := ZMod 4) 0 0) =
        (1 : ℝ≥0) / 2 := by
  have hsmall := CCR.advantage_smallKeyAttack_ge
    (fun (_ : ZMod 4) (_ : ZMod 4) => (0 : ZMod 16)) (fun r : ZMod 4 => r)
    (fun _ : ZMod 4 => (0 : ZMod 16)) 0 0
  rw [ZMod.card, ZMod.card] at hsmall
  have hsmallNum : (3 : ℝ≥0) / 4 ≤ 1 - (4 : ℝ≥0) / 16 := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num
  have hsep := CCR.advantage_sepAttack_eq (fun x : ZMod 8 => x) (fun t : ZMod 8 => t)
    (fun r : ZMod 8 => r) (fun _ : ZMod 8 => (0 : ZMod 8)) 0 (by decide : (0 : ZMod 8) ≠ 1)
  rw [ZMod.card] at hsep
  have hsepNum : 1 - (1 : ℝ≥0) / 8 = (7 : ℝ≥0) / 8 := by
    apply NNReal.eq
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num
  refine ⟨CCR.isQueryBounded_smallKeyAttack _ _ 0 0,
    CCR.isTweakUnique_smallKeyAttack _ _ 0 0, hsmallNum.trans hsmall,
    CCR.isQueryBounded_sepAttack _ 0 0 1,
    CCR.isTweakUnique_sepAttack _ 0 (by decide : (0 : ZMod 8) ≠ 1),
    hsep.trans hsepNum,
    CCR.isQueryBounded_repeatTweakAttack 0 0,
    CCR.advantage_repeatTweakAttack_eq _ _ _ (fun _ => rfl) 0 0⟩

private theorem xorWordHash_distinguisher_checks :
    ComputableInPolyTime (fun p : List Bool × List Bool => xorWordHash p.1 p.2)
        (encProd encBits encBits) encBits ∧
      (twoQuerySepXorDistinguisher (fun _ => true) 0 []).IsQueryBounded 2 ∧
      (twoQuerySepXorDistinguisher (fun _ => true) 1 []).IsQueryBounded 2 ∧
      IsOraclePPT encBool (twoQuerySepXorDistinguisher (fun _ => true)) ∧
      CCR.IsTweakUnique
        ((CCR.codec 0).adapt (twoQuerySepXorDistinguisher (fun _ => true) 0 [])) ∧
      CCR.IsTweakUnique
        ((CCR.codec 1).adapt (twoQuerySepXorDistinguisher (fun _ => true) 1 [])) ∧
      CCR.advantage (CCR.atLevel xorWordHash 1) CCR.offset CCR.offset
          ((CCR.codec 1).adapt (twoQuerySepXorDistinguisher (fun _ => true) 1 [])) =
        (1 : ℝ≥0) / 2 ∧
      ¬ CircularCorrelationRobust xorWordHash := by
  have hadv1 : CCR.advantage (CCR.atLevel xorWordHash 1) CCR.offset CCR.offset
      ((CCR.codec 1).adapt (twoQuerySepXorDistinguisher (fun _ => true) 1 [])) =
      (1 : ℝ≥0) / 2 := by
    refine advantage_twoQuerySepXorDistinguisher_eq le_rfl fun ⟨key, colour⟩ => ?_
    simp only [CCR.atLevel, xorWordHash, labelOfWord, labelEquiv, labelBits_apply,
      Equiv.coe_fn_mk, Fin.init, Fin.castSucc_zero, BitString.ofList,
      List.getD_eq_getElem?_getD, Fin.val_zero]
    rw [List.ofFn_succ, List.ofFn_succ (f := fun i : Fin 1 => decide (i.val = 0)),
      List.ofFn_succ (f := (0 : BitString 1))]
    simp only [List.cons_append, List.zipWith_cons_cons, List.getElem?_cons_zero,
      Option.getD_some, Fin.val_zero, decide_true, Pi.zero_apply, Bool.bne_true]
    cases key 0 <;> rfl
  exact ⟨computableInPolyTime_xorWordHash,
    isQueryBounded_twoQuerySepXorDistinguisher _ 0,
    isQueryBounded_twoQuerySepXorDistinguisher _ 1,
    isOraclePPT_twoQuerySepXorDistinguisher (ComputableInPolyTime.const true),
    isTweakUnique_twoQuerySepXorDistinguisher _ 0,
    isTweakUnique_twoQuerySepXorDistinguisher _ 1,
    hadv1,
    not_circularCorrelationRobust_xorWordHash⟩

end CslibFrontierTests.Crypto.ConcreteCircularCorrelationRobust
