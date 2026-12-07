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

Private standalone test module exercising the finite-domain concrete attacks in
`CslibFrontier.Crypto.Computational.CircularCorrelationRobust.Concrete`:
* 1-query tweak-unique `smallKeyAttack` on `ZMod 4` keys in `ZMod 16` (`3 / 4 ≤ advantage`);
* 2-query tweak-unique `sepAttack` on `ZMod 8` (`advantage = 7 / 8`);
* 2-query non-tweak-unique `repeatTweakAttack` on `ZMod 4 × Bool` (`advantage = 1 / 2`).
-/

-- Private test module validating imports without exporting test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteCircularCorrelationRobust

open Cslib Cslib.Crypto.Garbling
open scoped NNReal

private theorem ccr_finite_attack_checks :
    (3 : ℝ≥0) / 4 ≤
        CCR.advantage (fun (_ : ZMod 4) (_ : ZMod 4) => (0 : ZMod 16))
          (fun r : ZMod 4 => r) (fun _ : ZMod 4 => (0 : ZMod 16))
          (CCR.smallKeyAttack (fun (_ : ZMod 4) (_ : ZMod 4) => (0 : ZMod 16))
            (fun r => r) 0 0) ∧
      CCR.advantage (fun x t : ZMod 8 => x + t) (fun r : ZMod 8 => r)
          (fun _ : ZMod 8 => (0 : ZMod 8))
          (CCR.sepAttack (fun t : ZMod 8 => t) (0 : ZMod 8) 0 1) =
        (7 : ℝ≥0) / 8 ∧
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
  exact ⟨hsmallNum.trans hsmall, hsep.trans hsepNum,
    CCR.advantage_repeatTweakAttack_eq _ _ _ (fun _ => rfl) 0 0⟩

end CslibFrontierTests.Crypto.ConcreteCircularCorrelationRobust
