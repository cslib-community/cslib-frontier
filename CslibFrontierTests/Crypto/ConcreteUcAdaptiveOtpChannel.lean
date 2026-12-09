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
# Concrete Call-Budgeted UC Tests for `UCAdaptiveOTPChannel`

Standalone concrete instantiations exercising
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAdaptiveOTPChannel/Concrete.lean` on the
prime-order Schnorr groups `(p = 23, q = 11, g = 2)` and `(p = 47, q = 23, g = 2)` via
`schnorrDecodableGroups`:

* `10`-query honest-execution `1`-completeness and `8`-call non-triviality break against
  `PMF.pure false`;
* `0`-error concrete erasing-DDH indistinguishability when `C₀ = {0}` plus static-vs-adaptive
  collapse for non-corrupting adversaries (`AdaptiveAdversary.ofStatic`);
* `8`-call zero-padding exact probabilities (`21 / 121` vs `11 / 121` = `10 / 121 < 1` on `d23`;
  `45 / 529` vs `23 / 529` = `22 / 529 < 1` on `d47`), concrete DDH lower bounds, and
  `Game.IndistinguishableWithin.not_of_lt` refutations.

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

/-- Honest `10`-call completeness (`1`), `8`-call non-triviality against `PMF.pure false`
(`ε = 10 / 121 < 21 / 121 < 1`), non-empty corruption `0`-error indistinguishability (`C₀ = {0}`),
and static-corruption collapse via `AdaptiveAdversary.ofStatic`. -/
private theorem honest_nonempty_and_static_test :
    Game.succProbability
        (bhExecGame .adaptive (bhOTPChannel schnorrDecodableGroups constD23)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) []
          (bhHonestEnv schnorrDecodableGroups constD23
            (fun _ => schnorrDecodableGroups.generator d23)) 0) = 1 ∧
      ¬ Game.IndistinguishableWithin
          (bhExecGame .adaptive (bhOTPChannel schnorrDecodableGroups constD23)
            (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) [])
          (fun _ _ => PMF.pure false) (bhWithinCalls []) (fun _ _ => (10 / 121 : ℝ≥0)) ∧
      Game.IndistinguishableWithin
          (bhExecGame .adaptive (bhOTPChannel schnorrDecodableGroups constD23)
            (adaptiveDummyAdversary (fun _ => {0}) BHNetQ BHNetR) [])
          (bhMidGame schnorrDecodableGroups constD23 (fun _ => {0}) true [])
          (bhWithinCalls []) (fun _ _ => 0) ∧
      ∀ {NetQ₂ NetR₂ View₂ AdvQ AdvR : Type}
        (Q : AdaptiveProtocol 2 SmtInput (List Bool) NetQ₂ NetR₂ View₂)
        (A : ExecAdversary 2 SmtInput (List Bool) BHNetQ BHNetR AdvQ AdvR)
        (C : ℕ → Finset (Fin 2))
        (S : AdaptiveAdversary 2 SmtInput (List Bool) NetQ₂ NetR₂ View₂ AdvQ AdvR),
        S.NoNewCorrupt →
        ∀ (Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR) (κ : ℕ) (z : List Bool),
        adaptiveAdvantage .adaptive (bhOTPChannel schnorrDecodableGroups constD23) Q
            (AdaptiveAdversary.ofStatic A C) S Z κ z =
          adaptiveAdvantage .static (bhOTPChannel schnorrDecodableGroups constD23) Q
            (AdaptiveAdversary.ofStatic A C) S Z κ z := by
  refine ⟨bhHonest_succProbability_eq_one schnorrDecodableGroups constD23
    (fun _ => schnorrDecodableGroups.generator d23) [] 0, ?_, ?_, ?_⟩
  · refine not_bhReal_pure_false_calls_of_lt schnorrDecodableGroups constD23 [] 0 8
      (le_refl 8) ?_
    change (10 / 121 : ℝ≥0) < ((2 * 11 - 1 : ℕ) : ℝ≥0) / (11 : ℝ≥0) ^ 2
    norm_num
  · exact bhOTP_vs_bhMid_indistinguishableWithin_of_nonempty schnorrDecodableGroups constD23
      (fun _ => {0}) (fun _ => by decide) [] (bhWithinCalls [])
  · intro _ _ _ _ _ Q A C S hS Z κ z
    exact bhOTP_static_eq_adaptive_of_noNewCorrupt schnorrDecodableGroups constD23 Q
      (AdaptiveAdversary.ofStatic A C) (AdaptiveAdversary.noNewCorrupt_ofStatic A C) S hS Z κ z

/-- Exact `< 1` zero-padding concrete advantage (`10 / 121` on `d23` and `22 / 529` on `d47`),
non-vacuous `8`-call budget membership, DDH lower bounds, and concrete `IndistinguishableWithin`
refutations. -/
private theorem zeroPad_concrete_bounds_test :
    bhWithinCalls [] 0 8 (bhZeroPadEnv schnorrDecodableGroups constD23) ∧
      Game.advantage
        (bhExecGame .adaptive (bhOTPChannel schnorrDecodableGroups constD23)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) []
          (bhZeroPadEnv schnorrDecodableGroups constD23) 0)
        (bhMidGame schnorrDecodableGroups constD23 (fun _ => ∅) true []
          (bhZeroPadEnv schnorrDecodableGroups constD23) 0) = (10 / 121 : ℝ≥0) ∧
      (10 / 121 : ℝ≥0) < 1 ∧
      (10 / 121 : ℝ≥0) ≤ Game.advantage
        (schnorrDecodableGroups.ddhRealGame (fun n => PMF.pure (constD23 n))
          (bhDDHDistinguisher schnorrDecodableGroups (fun _ => ∅)
            (bhZeroPadEnv schnorrDecodableGroups constD23) []) 0)
        (schnorrDecodableGroups.ddhRandomGame (fun n => PMF.pure (constD23 n))
          (bhDDHDistinguisher schnorrDecodableGroups (fun _ => ∅)
            (bhZeroPadEnv schnorrDecodableGroups constD23) []) 0) ∧
      ¬ Game.IndistinguishableWithin
          (bhExecGame .adaptive (bhOTPChannel schnorrDecodableGroups constD23)
            (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) [])
          (bhMidGame schnorrDecodableGroups constD23 (fun _ => ∅) true [])
          (bhWithinCalls []) (fun _ _ => (1 / 16 : ℝ≥0)) ∧
      Game.advantage
        (bhExecGame .adaptive (bhOTPChannel schnorrDecodableGroups constD47)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) []
          (bhZeroPadEnv schnorrDecodableGroups constD47) 0)
        (bhMidGame schnorrDecodableGroups constD47 (fun _ => ∅) true []
          (bhZeroPadEnv schnorrDecodableGroups constD47) 0) = (22 / 529 : ℝ≥0) ∧
      (22 / 529 : ℝ≥0) < 1 ∧
      ¬ Game.IndistinguishableWithin
          (bhExecGame .adaptive (bhOTPChannel schnorrDecodableGroups constD47)
            (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) [])
          (bhMidGame schnorrDecodableGroups constD47 (fun _ => ∅) true [])
          (bhWithinCalls []) (fun _ _ => (1 / 30 : ℝ≥0)) := by
  have h11 : ((schnorrDecodableGroups.order (constD23 0) - 1 : ℕ) : ℝ≥0) /
      (schnorrDecodableGroups.order (constD23 0) : ℝ≥0) ^ 2 = (10 / 121 : ℝ≥0) := by
    change ((11 - 1 : ℕ) : ℝ≥0) / (11 : ℝ≥0) ^ 2 = (10 / 121 : ℝ≥0)
    norm_num
  have h23 : ((schnorrDecodableGroups.order (constD47 0) - 1 : ℕ) : ℝ≥0) /
      (schnorrDecodableGroups.order (constD47 0) : ℝ≥0) ^ 2 = (22 / 529 : ℝ≥0) := by
    change ((23 - 1 : ℕ) : ℝ≥0) / (23 : ℝ≥0) ^ 2 = (22 / 529 : ℝ≥0)
    norm_num
  refine ⟨bhZeroPadEnv_isQueryBounded schnorrDecodableGroups constD23 0 [],
    (bhZeroPadEnv_advantage_eq schnorrDecodableGroups constD23 [] 0).trans h11,
    by norm_num, ?_, ?_,
    (bhZeroPadEnv_advantage_eq schnorrDecodableGroups constD47 [] 0).trans h23,
    by norm_num, ?_⟩
  · simpa only [h11] using bhZeroPadEnv_ddh_lower_bound schnorrDecodableGroups constD23 [] 0
  · refine not_bhOTP_vs_bhMid_indistinguishableWithin_of_lt schnorrDecodableGroups constD23 [] 0 8
      (le_refl 8) ?_
    rw [h11]; norm_num
  · refine not_bhOTP_vs_bhMid_indistinguishableWithin_of_lt schnorrDecodableGroups constD47 [] 0 8
      (le_refl 8) ?_
    rw [h23]; norm_num

end CslibFrontierTests.Crypto.ConcreteUcAdaptiveOtpChannel
