/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Concrete
import Mathlib.Tactic.NormNum

/-!
# Concrete Call-Budgeted Tests for `UCAdaptiveOTPChannel`

Standalone concrete instantiations exercising
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAdaptiveOTPChannel/Concrete.lean` on the
prime-order Schnorr groups `(p = 23, q = 11, g = 2)` (`d23`) and `(p = 47, q = 23, g = 2)` (`d47`)
via `schnorrDecodableGroups` (keeping the full `d23` `21 / 121` vs `11 / 121` = `10 / 121` trace
consolidated in `CslibFrontierTests/Crypto/UCAdaptiveOTPErasingDDH.lean`):

* Honest-execution `1`-completeness (`bhHonest_succProbability_eq_one`), `8`-call non-triviality
  break against `PMF.pure false` (`10 / 121 < 21 / 121`), and `0`-error real-vs-`bhMidWorld`
  indistinguishability for `C₀ = {0}` across both `ℕ` (`AdaptiveEnvWithin`) and `ULift.{1} ℕ`
  resources.
* `8`-call zero-padding exact probabilities (`45 / 529` vs `23 / 529`, advantage `22 / 529 < 1` on
  `d47`), `0 < adv < 1` (`bhZeroPadEnv_advantage_pos_and_lt_one`), concrete DDH lower bound, and
  `Game.IndistinguishableWithin.not_of_lt` refutations on `d23` (`1 / 16 < 10 / 121`) and `d47`
  (`1 / 30 < 22 / 529`).

All declarations are `private` with zero exported test definitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcAdaptiveOtpChannel

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

private def d23 : schnorrDecodableGroups.Desc :=
  ⟨(23, 11, 2), ⟨by decide, by decide, by norm_num, by norm_num, by norm_num⟩⟩

private abbrev constD23 : ℕ → schnorrDecodableGroups.Desc := fun _ => d23

private def d47 : schnorrDecodableGroups.Desc :=
  ⟨(47, 23, 2), ⟨by decide, by decide, by norm_num, by norm_num, by norm_num⟩⟩

private abbrev constD47 : ℕ → schnorrDecodableGroups.Desc := fun _ => d47

/-- Honest `1`-completeness, `8`-call non-triviality against `PMF.pure false`
(`10 / 121 < 21 / 121`), and `0`-error non-empty corruption agreement (`C₀ = {0}`) over
`AdaptiveEnvWithin` and `ULift.{1} ℕ`. -/
private theorem honest_and_nonempty_test :
    Game.succProbability
        (adaptiveWorld .adaptive (bhOTPChannel schnorrDecodableGroups constD23)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR)
          ⟨bhHonestEnv schnorrDecodableGroups constD23
            (fun _ => schnorrDecodableGroups.generator d23), []⟩ 0) = 1 ∧
      ¬ Game.IndistinguishableWithin
          (adaptiveWorld .adaptive (bhOTPChannel schnorrDecodableGroups constD23)
            (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR))
          (fun _ _ => PMF.pure false) AdaptiveEnvWithin (fun _ _ => (10 / 121 : ℝ≥0)) ∧
      Game.IndistinguishableWithin
          (adaptiveWorld .adaptive (bhOTPChannel schnorrDecodableGroups constD23)
            (adaptiveDummyAdversary (fun _ => {0}) BHNetQ BHNetR))
          (bhMidWorld schnorrDecodableGroups constD23 (fun _ => {0}) true)
          AdaptiveEnvWithin (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
          (adaptiveWorld .adaptive (bhOTPChannel schnorrDecodableGroups constD23)
            (adaptiveDummyAdversary (fun _ => {0}) BHNetQ BHNetR))
          (bhMidWorld schnorrDecodableGroups constD23 (fun _ => {0}) true)
          (fun κ (r : ULift.{1} ℕ) test => AdaptiveEnvWithin κ r.down test) (fun _ _ => 0) := by
  refine ⟨bhHonest_succProbability_eq_one schnorrDecodableGroups constD23
    (fun _ => schnorrDecodableGroups.generator d23) [] 0, ?_, ?_, ?_⟩
  · refine not_bhReal_pure_false_calls_of_lt schnorrDecodableGroups constD23 [] 0 8
      (le_refl 8) ?_
    change (10 / 121 : ℝ≥0) < ((2 * 11 - 1 : ℕ) : ℝ≥0) / (11 : ℝ≥0) ^ 2
    norm_num
  · exact bhOTP_vs_bhMid_indistinguishableWithin_of_nonempty schnorrDecodableGroups constD23
      (fun _ => {0}) (fun _ => by decide) AdaptiveEnvWithin
  · exact bhOTP_vs_bhMid_indistinguishableWithin_of_nonempty schnorrDecodableGroups constD23
      (fun _ => {0}) (fun _ => by decide)
      (fun κ (r : ULift.{1} ℕ) test => AdaptiveEnvWithin κ r.down test)

/-- Exact `< 1` zero-padding concrete advantage (`22 / 529` on `d47`, plus `0 < adv < 1`),
`8`-call polynomial budget witness, `d47` DDH lower bound, and `AdaptiveEnvWithin` refutations
(`1 / 16 < 10 / 121` on `d23` and `1 / 30 < 22 / 529` on `d47`). -/
private theorem zeroPad_concrete_bounds_test :
    (bhZeroPadEnv schnorrDecodableGroups constD47).PolyBounded (Polynomial.C 8) ∧
      AdaptiveEnvWithin 0 8 ⟨bhZeroPadEnv schnorrDecodableGroups constD47, []⟩ ∧
      Game.succProbability
        (adaptiveWorld .adaptive (bhOTPChannel schnorrDecodableGroups constD47)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR)
          ⟨bhZeroPadEnv schnorrDecodableGroups constD47, []⟩ 0) = (45 / 529 : ℝ≥0) ∧
      Game.succProbability
        (bhMidWorld schnorrDecodableGroups constD47 (fun _ => ∅) true
          ⟨bhZeroPadEnv schnorrDecodableGroups constD47, []⟩ 0) = (23 / 529 : ℝ≥0) ∧
      Game.advantage
        (adaptiveWorld .adaptive (bhOTPChannel schnorrDecodableGroups constD47)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR)
          ⟨bhZeroPadEnv schnorrDecodableGroups constD47, []⟩ 0)
        (bhMidWorld schnorrDecodableGroups constD47 (fun _ => ∅) true
          ⟨bhZeroPadEnv schnorrDecodableGroups constD47, []⟩ 0) = (22 / 529 : ℝ≥0) ∧
      ((0 : ℝ≥0) < Game.advantage
        (adaptiveWorld .adaptive (bhOTPChannel schnorrDecodableGroups constD47)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR)
          ⟨bhZeroPadEnv schnorrDecodableGroups constD47, []⟩ 0)
        (bhMidWorld schnorrDecodableGroups constD47 (fun _ => ∅) true
          ⟨bhZeroPadEnv schnorrDecodableGroups constD47, []⟩ 0) ∧
      Game.advantage
        (adaptiveWorld .adaptive (bhOTPChannel schnorrDecodableGroups constD47)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR)
          ⟨bhZeroPadEnv schnorrDecodableGroups constD47, []⟩ 0)
        (bhMidWorld schnorrDecodableGroups constD47 (fun _ => ∅) true
          ⟨bhZeroPadEnv schnorrDecodableGroups constD47, []⟩ 0) < 1) ∧
      (22 / 529 : ℝ≥0) ≤ Game.advantage
        (schnorrDecodableGroups.ddhRealGame (fun n => PMF.pure (constD47 n))
          (bhDDHDistinguisher schnorrDecodableGroups (fun _ => ∅)
            (bhZeroPadEnv schnorrDecodableGroups constD47) []) 0)
        (schnorrDecodableGroups.ddhRandomGame (fun n => PMF.pure (constD47 n))
          (bhDDHDistinguisher schnorrDecodableGroups (fun _ => ∅)
            (bhZeroPadEnv schnorrDecodableGroups constD47) []) 0) ∧
      ¬ Game.IndistinguishableWithin
          (adaptiveWorld .adaptive (bhOTPChannel schnorrDecodableGroups constD23)
            (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR))
          (bhMidWorld schnorrDecodableGroups constD23 (fun _ => ∅) true)
          AdaptiveEnvWithin (fun _ _ => (1 / 16 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
          (adaptiveWorld .adaptive (bhOTPChannel schnorrDecodableGroups constD47)
            (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR))
          (bhMidWorld schnorrDecodableGroups constD47 (fun _ => ∅) true)
          AdaptiveEnvWithin (fun _ _ => (1 / 30 : ℝ≥0)) := by
  have h11 : ((schnorrDecodableGroups.order (constD23 0) - 1 : ℕ) : ℝ≥0) /
      (schnorrDecodableGroups.order (constD23 0) : ℝ≥0) ^ 2 = (10 / 121 : ℝ≥0) := by
    change ((11 - 1 : ℕ) : ℝ≥0) / (11 : ℝ≥0) ^ 2 = (10 / 121 : ℝ≥0)
    norm_num
  have h23 : ((schnorrDecodableGroups.order (constD47 0) - 1 : ℕ) : ℝ≥0) /
      (schnorrDecodableGroups.order (constD47 0) : ℝ≥0) ^ 2 = (22 / 529 : ℝ≥0) := by
    change ((23 - 1 : ℕ) : ℝ≥0) / (23 : ℝ≥0) ^ 2 = (22 / 529 : ℝ≥0)
    norm_num
  have hr47 : ((2 * schnorrDecodableGroups.order (constD47 0) - 1 : ℕ) : ℝ≥0) /
      (schnorrDecodableGroups.order (constD47 0) : ℝ≥0) ^ 2 = (45 / 529 : ℝ≥0) := by
    change ((2 * 23 - 1 : ℕ) : ℝ≥0) / (23 : ℝ≥0) ^ 2 = (45 / 529 : ℝ≥0)
    norm_num
  have hm47 : (schnorrDecodableGroups.order (constD47 0) : ℝ≥0)⁻¹ = (23 / 529 : ℝ≥0) := by
    change (23 : ℝ≥0)⁻¹ = (23 / 529 : ℝ≥0)
    norm_num
  refine ⟨bhZeroPadEnv_polyBounded schnorrDecodableGroups constD47,
    bhZeroPadEnv_isQueryBounded schnorrDecodableGroups constD47 0 [],
    (bhZeroPadEnv_real_succProbability schnorrDecodableGroups constD47 [] 0).trans hr47,
    (bhZeroPadEnv_mid_true_succProbability schnorrDecodableGroups constD47 [] 0).trans hm47,
    (bhZeroPadEnv_advantage_eq schnorrDecodableGroups constD47 [] 0).trans h23,
    bhZeroPadEnv_advantage_pos_and_lt_one schnorrDecodableGroups constD47 [] 0, ?_, ?_, ?_⟩
  · simpa only [h23] using bhZeroPadEnv_ddh_lower_bound schnorrDecodableGroups constD47 [] 0
  · refine not_bhOTP_vs_bhMid_indistinguishableWithin_of_lt schnorrDecodableGroups constD23 [] 0 8
      (le_refl 8) ?_
    rw [h11]; norm_num
  · refine not_bhOTP_vs_bhMid_indistinguishableWithin_of_lt schnorrDecodableGroups constD47 [] 0 8
      (le_refl 8) ?_
    rw [h23]; norm_num

end CslibFrontierTests.Crypto.ConcreteUcAdaptiveOtpChannel
