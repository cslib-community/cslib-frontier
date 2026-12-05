/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Security
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Separation

/-!
# Concrete Static-vs-Adaptive Separation for One-Time-Pad Channels

Pairs concrete `Game.IndistinguishableWithin` positive security for the static XOR one-time-pad
channel (`OTPSecureChannel.Security`) with concrete query-bounded refutations for the non-erasing
adaptive Beaver–Haber channel `(bhOTPChannel F d).withWriteOnce .nonErasing` against
`(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` (`UCAdaptiveOTPChannel.Separation`;
`#11047`, `#8377`, `#6043`, `#4088`):

- **Static OTP channel:** exact `0` concrete error across every adversary `A`, corruption set `C`,
  and query budget `q` (`staticXORPad_indistinguishableWithin_queries`).
- **Adaptive non-erasing OTP channel:** explicit `11`-query environment `bhWriteOnceSepEnv`
  achieving adaptive distinguishing advantage `≥ 1 / 2` against every adaptive simulator `S`,
  refuting adaptive `Game.IndistinguishableWithin` whenever `ε κ 11 < 1 / 2`.

## Main results

* `Cslib.Crypto.Protocols.UC.staticXORPad_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.UC.staticXORPad_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.staticXORPad_indistinguishableWithin_queries`: `0`-error static UC
  concrete security for the XOR one-time-pad channel.
* `Cslib.Crypto.Protocols.UC.bhWriteOnceSepEnv_isQueryBounded`: explicit `11`-query bound (`1` coin
  draw and `10` oracle queries) on `bhWriteOnceSepEnv F d κ z`.
* `Cslib.Crypto.Protocols.UC.not_adaptiveBHOTP_indistinguishableWithin_queries`: concrete
  `11`-query refutation of `Game.IndistinguishableWithin` against
  `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` for any simulator with `ε κ 11 < 1 / 2`.
* `Cslib.Crypto.Protocols.UC.static_zero_vs_adaptive_half_separation`: combined static-`0` vs.
  adaptive-`1/2` concrete UC separation theorem.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal

/-! ### Static XOR one-time-pad channel: `0` concrete error -/

/-- Exact `0` static distinguishing advantage for `PadScheme.xor` over `fke` against every
adversary `A` and `compSim (padSim .xor) A`. -/
theorem staticXORPad_advantage_eq_zero {Q R : Type}
    (A : ExecAdversary 2 SmtInput (List Bool)
      (PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
      (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 SmtInput (List Bool) Q R) (κ : ℕ) (z : List Bool) :
    advantage (compose (padProtocol .xor)
        (fke PadScheme.xor.keyGen PadScheme.xor.keyDom).toProtocol)
      (fsmt PadScheme.xor.msgDom).toProtocol A (compSim (padSim .xor) A) C Z κ z = 0 := by
  rw [advantage_compSim, advantage, eval_exec_pad_eq, Game.advantage_self]

/-- Unconditional `0`-error concrete `Game.IndistinguishableWithin` UC security for the static XOR
one-time-pad channel against any resource predicate `Within`. -/
theorem staticXORPad_indistinguishableWithin {Q R : Type} {Resource : Type*}
    (A : ExecAdversary 2 SmtInput (List Bool)
      (PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
      (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) Q R)
    (C : Finset (Fin 2))
    (Within : ℕ → Resource → Environment 2 SmtInput (List Bool) Q R → Prop) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 SmtInput (List Bool) Q R) κ =>
        (exec (compose (padProtocol .xor)
          (fke PadScheme.xor.keyGen PadScheme.xor.keyDom).toProtocol) A C Z κ []).eval)
      (fun Z κ =>
        (exec (fsmt PadScheme.xor.msgDom).toProtocol (compSim (padSim .xor) A) C Z κ []).eval)
      Within (fun _ _ => 0) :=
  fun κ _ Z _ => le_of_eq (staticXORPad_advantage_eq_zero A C Z κ [])

/-- Query-bounded `0`-error concrete `Game.IndistinguishableWithin` UC security for the static XOR
one-time-pad channel. -/
theorem staticXORPad_indistinguishableWithin_queries {Q R : Type}
    (A : ExecAdversary 2 SmtInput (List Bool)
      (PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
      (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) Q R)
    (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 SmtInput (List Bool) Q R) κ =>
        (exec (compose (padProtocol .xor)
          (fke PadScheme.xor.keyGen PadScheme.xor.keyDom).toProtocol) A C Z κ []).eval)
      (fun Z κ =>
        (exec (fsmt PadScheme.xor.msgDom).toProtocol (compSim (padSim .xor) A) C Z κ []).eval)
      (fun κ q Z => OracleComp.IsQueryBounded (Z κ []) q) (fun _ _ => 0) :=
  staticXORPad_indistinguishableWithin A C _

/-! ### Adaptive non-erasing OTP channel: explicit `11`-query `≥ 1 / 2` separation -/

/-- Explicit `11`-call query bound (`1` coin draw + `10` oracle queries) on `bhWriteOnceSepEnv`. -/
theorem bhWriteOnceSepEnv_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (bhWriteOnceSepEnv F d κ z) 11 := by
  have h := bhWriteOnceSepEnv_polyBounded F d κ z
  rw [Polynomial.eval_C] at h
  exact h

/-- **Concrete Adaptive Separation against `Game.IndistinguishableWithin`:** for every adaptive
simulator `S`, `(bhOTPChannel F d).withWriteOnce .nonErasing` against the adaptive dummy adversary
cannot satisfy `Game.IndistinguishableWithin` against
`(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` at query budget `11` with any concrete error
`ε κ 11 < 1 / 2`. -/
theorem not_adaptiveBHOTP_indistinguishableWithin_queries (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (WriteOnceView SmtInput (List Bool) (Option (List Bool)))
      (AdaptiveNetQ 2 SmtInput BHNetQ)
      (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView)))
    {ε : ℕ → ℕ → ℝ≥0} (κ : ℕ) (hε : ε κ 11 < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (fun (Z : AdaptiveEnvironment 2 SmtInput (List Bool) (AdaptiveNetQ 2 SmtInput BHNetQ)
        (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView))) κ' =>
        (adaptiveExec .adaptive ((bhOTPChannel F d).withWriteOnce .nonErasing)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) Z κ' []).eval)
      (fun Z κ' =>
        (adaptiveExec .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S Z κ' []).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q) ε := by
  intro h
  have hle := h κ 11 (bhWriteOnceSepEnv F d) (bhWriteOnceSepEnv_isQueryBounded F d κ [])
  have hge := advantage_bhOTP_withWriteOnce_ge_half F d S κ []
  rw [adaptiveAdvantage] at hge
  exact not_le_of_gt hε (hge.trans hle)

/-- **Combined Concrete Static-vs-Adaptive Separation:** the static XOR one-time-pad channel
satisfies `0`-error concrete `Game.IndistinguishableWithin` security across all query budgets `q`,
while the adaptive non-erasing Beaver–Haber channel fails concrete `Game.IndistinguishableWithin` at
query budget `11` against every adaptive simulator whenever `ε κ 11 < 1 / 2`. -/
theorem static_zero_vs_adaptive_half_separation (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {Q R : Type}
    (A : ExecAdversary 2 SmtInput (List Bool)
      (PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
      (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) Q R)
    (C : Finset (Fin 2))
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (WriteOnceView SmtInput (List Bool) (Option (List Bool)))
      (AdaptiveNetQ 2 SmtInput BHNetQ)
      (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView)))
    {ε : ℕ → ℕ → ℝ≥0} (κ : ℕ) (hε : ε κ 11 < 1 / 2) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 SmtInput (List Bool) Q R) κ' =>
        (exec (compose (padProtocol .xor)
          (fke PadScheme.xor.keyGen PadScheme.xor.keyDom).toProtocol) A C Z κ' []).eval)
      (fun Z κ' =>
        (exec (fsmt PadScheme.xor.msgDom).toProtocol (compSim (padSim .xor) A) C Z κ' []).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q) (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
      (fun (Z : AdaptiveEnvironment 2 SmtInput (List Bool) (AdaptiveNetQ 2 SmtInput BHNetQ)
        (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView))) κ' =>
        (adaptiveExec .adaptive ((bhOTPChannel F d).withWriteOnce .nonErasing)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) Z κ' []).eval)
      (fun Z κ' =>
        (adaptiveExec .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S Z κ' []).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q) ε :=
  ⟨staticXORPad_indistinguishableWithin_queries A C,
    not_adaptiveBHOTP_indistinguishableWithin_queries F d S κ hε⟩

end Cslib.Crypto.Protocols.UC
