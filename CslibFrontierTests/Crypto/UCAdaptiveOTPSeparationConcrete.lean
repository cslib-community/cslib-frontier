/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd.MaskConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Separation

/-!
# Concrete tests for adaptive UC OTP channel separation and `ReceiverAnd`

Exercises `UCAdaptiveOTPChannel.Separation` and `ReceiverAnd.MaskConcrete` on concrete instances
with zero computational assumptions:

1. Prime-order Schnorr group `d23` (`p = 23, q = 11, g = 2`) in `schnorrDecodableGroups`:
   `10 / 11` adaptive advantage (strictly tightening `1 / 2`), `¬ AdaptiveEmulatesWithin` against
   `9 / 10`, direct `Game.IndistinguishableWithin.not_of_lt` refutation at the sharp `10`-query
   external budget (`Game.WithinQueries`), and the `M = 1` boundary.
2. `ReceiverAnd.inOTNoRecvMask` (`C = {0}`): direct `Game.IndistinguishableWithin.not_of_lt`
   refutation at `4` external queries (`Game.WithinQueries`, threshold `1 / 2 < 1`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCAdaptiveOTPSeparationConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

private def d23 : SchnorrGroup.Desc :=
  ⟨(23, 11, 2), ⟨by decide, by decide, by norm_num, by norm_num, by norm_num⟩⟩

private abbrev constD23 : ℕ → schnorrDecodableGroups.Desc := fun _ => d23

private theorem order_d23 : schnorrDecodableGroups.order d23 = 11 := by
  decide

/-! ### Amplified adaptive separation on `d23` (`10 / 11 > 1 / 2`, `10` external queries) -/

example (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
    (WriteOnceView SmtInput (List Bool) (Option (List Bool)))
    (AdaptiveNetQ 2 SmtInput BHNetQ)
    (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView)))
    (κ : ℕ) :
    (10 / 11 : ℝ≥0) ≤ adaptiveAdvantage .adaptive
      ((bhOTPChannel schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
      ((fsmtGroupAdaptive schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) S
      (bhWriteOnceSepEnvGen schnorrDecodableGroups constD23 11) κ [] := by
  have h := advantage_bhOTP_withWriteOnce_ge_one_sub_inv schnorrDecodableGroups constD23 S
    (M := 11) κ (by decide) (by simp [constD23, order_d23]) []
  have heq : (1 : ℝ≥0) - (11 : ℝ≥0)⁻¹ = 10 / 11 :=
    (tsub_eq_iff_eq_add_of_le (by
      rw [← NNReal.coe_le_coe]
      push_cast
      norm_num)).mpr (by
        rw [← NNReal.coe_inj]
        push_cast
        norm_num)
  exact heq ▸ h

example (g : Polynomial ℕ) :
    ¬ AdaptiveEmulatesWithin .adaptive
        ((bhOTPChannel schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
        ((fsmtGroupAdaptive schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
        g (fun _ _ _ => 9 / 10) :=
  not_adaptiveEmulatesWithin_bhOTP_withWriteOnce_of_bound schnorrDecodableGroups constD23 g
    (fun _ _ _ => 9 / 10) (M := 11) 0 (by decide) (by simp [constD23, order_d23])
    (lt_tsub_iff_right.mpr (by
      rw [← NNReal.coe_lt_coe]
      push_cast
      norm_num))

example (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
    (WriteOnceView SmtInput (List Bool) (Option (List Bool)))
    (AdaptiveNetQ 2 SmtInput BHNetQ)
    (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView))) :
    ¬ Game.IndistinguishableWithin
        (fun Z k => (adaptiveExec .adaptive
          ((bhOTPChannel schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) Z k []).eval)
        (fun Z k => (adaptiveExec .adaptive
          ((fsmtGroupAdaptive schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
          S Z k []).eval)
        Game.WithinQueries (fun _ _ => 9 / 10) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 10
    (bhWriteOnceSepEnvGen schnorrDecodableGroups constD23 11)
    (bhWriteOnceSepEnvGen_isQueryBounded schnorrDecodableGroups constD23 11 0 []) ?_
  have h := advantage_bhOTP_withWriteOnce_ge_one_sub_inv schnorrDecodableGroups constD23 S
    (M := 11) 0 (by decide) (by simp [constD23, order_d23]) []
  refine lt_of_lt_of_le ?_ h
  exact lt_tsub_iff_right.mpr (by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num)

-- Degenerate `M = 1` boundary (`1 ≤ M ≤ 11`, advantage lower bound `1 - 1⁻¹ = 0`).
example (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
    (WriteOnceView SmtInput (List Bool) (Option (List Bool)))
    (AdaptiveNetQ 2 SmtInput BHNetQ)
    (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView)))
    (κ : ℕ) :
    (1 : ℝ≥0) - ((1 : ℕ) : ℝ≥0)⁻¹ ≤ adaptiveAdvantage .adaptive
      ((bhOTPChannel schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
      ((fsmtGroupAdaptive schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) S
      (bhWriteOnceSepEnvGen schnorrDecodableGroups constD23 1) κ [] :=
  advantage_bhOTP_withWriteOnce_ge_one_sub_inv schnorrDecodableGroups constD23 S
    (M := 1) κ le_rfl (by simp [constD23, order_d23]) []

/-! ### Direct `4`-query `Game.IndistinguishableWithin` refutation for `inOTNoRecvMask` -/

example (S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply
    ReceiverAnd.NetQ ReceiverAnd.NetR) :
    ¬ Game.IndistinguishableWithin
        (fun Z k => (exec (compose ReceiverAnd.inOTNoRecvMask (fot Bool).toProtocol)
          (dummyAdversary 2 _ _) {0} Z k []).eval)
        (fun Z k => (exec ReceiverAnd.functionality.toProtocol S {0} Z k []).eval)
        Game.WithinQueries (fun _ _ => 1 / 2) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 4 ReceiverAnd.noRecvMaskSepEnv
    (ReceiverAnd.noRecvMaskSepEnv_isQueryBounded 0 []) ?_
  rw [← advantage, ReceiverAnd.advantage_noRecvMask_eq_one]
  rw [← NNReal.coe_lt_coe]
  push_cast
  norm_num

end CslibFrontierTests.Crypto.UCAdaptiveOTPSeparationConcrete
