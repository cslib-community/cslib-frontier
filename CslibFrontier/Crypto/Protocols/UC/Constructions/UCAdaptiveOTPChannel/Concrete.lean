/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Separation

/-!
# `Game.IndistinguishableWithin` refutation for the non-erasing adaptive OTP channel

Restates the unconditional `≥ 1 / 2` separation of
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Separation` as a refutation
of `Game.IndistinguishableWithin` (`#11047`, `#8377`, `#4088`), for every adaptive simulator, every
auxiliary input, and every resource predicate admitting the separating environment
`bhWriteOnceSepEnv` with error below `1 / 2`.

This is an original statement in this library's call-bounded adaptive UC model, like the
separation it restates. It lives in its own module because `Game.IndistinguishableWithin` comes
from `CslibFrontier.Crypto.Game.Concrete`, whose import into `Separation` would make the dot
notation `.IsQueryBounded` in that module's budget proofs resolve to
`ProbOracleComp.IsQueryBounded` (which does not count private samples) instead of
`OracleComp.IsQueryBounded`.

## Main results

* `Cslib.Crypto.Protocols.UC.not_adaptiveBHOTP_indistinguishableWithin`: for every simulator `S`,
  auxiliary input `z`, and resource predicate `Within` admitting `bhWriteOnceSepEnv F d` at
  `(κ, r)`, the real and ideal non-erasing executions are not `Game.IndistinguishableWithin` with
  any error `ε` such that `ε κ r < 1 / 2`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

/-- For every simulator `S` and auxiliary input `z`, `(bhOTPChannel F d).withWriteOnce .nonErasing`
with the adaptive dummy adversary is not `Game.IndistinguishableWithin` from
`(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` with `S` for any resource predicate `Within`
admitting `bhWriteOnceSepEnv F d` at `(κ, r)` with error `ε κ r < 1 / 2`. -/
theorem not_adaptiveBHOTP_indistinguishableWithin (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (WriteOnceView SmtInput (List Bool) (Option (List Bool)))
      (AdaptiveNetQ 2 SmtInput BHNetQ)
      (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView)))
    (z : List Bool) {Resource : Type*}
    {Within : ℕ → Resource → AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ)
      (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource} (hW : Within κ r (bhWriteOnceSepEnv F d))
    (hε : ε κ r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => (adaptiveExec .adaptive ((bhOTPChannel F d).withWriteOnce .nonErasing)
        (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) Z κ' z).eval)
      (fun Z κ' =>
        (adaptiveExec .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S Z κ' z).eval)
      Within ε := fun h =>
  not_le_of_gt hε ((advantage_bhOTP_withWriteOnce_ge_half F d S κ z).trans (h κ r _ hW))

end Cslib.Crypto.Protocols.UC
