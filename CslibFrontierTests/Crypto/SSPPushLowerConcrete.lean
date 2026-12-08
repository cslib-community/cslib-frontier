/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.SSP.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Security
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Concrete
import CslibFrontier.Crypto.Protocols.UC.Impossibility.CommitmentConcrete
import CslibFrontier.Crypto.Protocols.UC.PushConcrete
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString

/-!
# Concrete-Security Tests for `SSP`, Pull-to-Push UC, Plain Commitment, and Adaptive OTP

Exercises numerical parameters and non-vacuity of the concrete-security statements:

1. **`SSP.Concrete`:** lazy `SSP.parFinLazy` bound over infinite `SID = ℕ` at budget `b = 10`
   (`advantage_parFinLazy_le_of_isQueryBounded`, error `(10 + 1) * ε`, independent of `|SID|`) and
   eager `SSP.parFin` bound for `m = 4`, `t = 2`, `qA = 10`
   (`ssp_parFin_const_indistinguishableWithin_queries`, error `4 * ε 109`).
2. **`UC.PushConcrete`:** `0`-error transfer of the XOR one-time-pad channel
   `padHybridProtocol .xor` with the dummy adversary from pull mode (`eval_exec_pad_eq`) to
   fuel-bounded single-token `Push.pushExec` at fuel `2 * qCap κ * (max 1 (κ + 6) + 1) + 1`
   (`Push.pushExec_indistinguishableWithin_queries`), and the black-box lift of the `0`-error
   dummy emulation by `padSim .xor` to every polynomially bounded adversary
   (`Push.pushExec_indistinguishableWithin_of_emulatesDummyWithin`).
3. **`UC.Impossibility.CommitmentConcrete`:** the perfectly complete `0`-call plain-model scheme
   `trivialPlainCom` is refuted against every bounded simulator at constant error `1 / 5`
   (`not_plainCommitment_perfectlyComplete_indistinguishableWithin`).
4. **`UCAdaptiveOTPChannel.Concrete`:** the non-erasing adaptive `bhOTPChannel` over
   `schnorrDecodableGroups` (`d23`, order `11` mod `23`) is refuted at query budget `11` and error
   `1 / 4` against every adaptive simulator (`not_adaptiveBHOTP_indistinguishableWithin`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.SSPPushLowerConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.SSP Cslib.Probability
open scoped NNReal

/-! ### 1. `SSP.Concrete`: `parFinLazy` (`(b + 1) * ε`) and `parFin` -/

example {ιE : Type} {E : ιE → Type} (real₀ ideal₀ : Machine OracleSpec.empty E)
    (hreal : real₀.IsBounded 1) (hideal : ideal₀.IsBounded 1)
    (hsec : ∀ D : ProbOracleComp E Bool, OracleComp.IsQueryBounded D 142 →
      advantage D real₀ ideal₀ ≤ 1 / (2 : ℝ≥0) ^ 128)
    {prog : ProbOracleComp (dynSessionSpec ℕ E) Bool} (hprog : OracleComp.IsQueryBounded prog 10) :
    advantage prog (parFinLazy fun _ : ℕ => real₀) (parFinLazy fun _ : ℕ => ideal₀) ≤
      11 / (2 : ℝ≥0) ^ 128 := by
  refine (advantage_parFinLazy_le_of_isQueryBounded (SID := ℕ) hreal hideal hsec hprog).trans_eq ?_
  rw [mul_one_div]
  norm_num

example {ιE : Type} {E : ιE → Type} (real₀ ideal₀ : Machine OracleSpec.empty E)
    (hreal : real₀.IsBounded 2) (hideal : ideal₀.IsBounded 2)
    (hε : Game.IndistinguishableWithin (fun D _ => (real₀.run D).eval)
      (fun D _ => (ideal₀.run D).eval) (fun _ q D => OracleComp.IsQueryBounded D q)
      (fun _ q => (q : ℝ≥0) / (2 : ℝ≥0) ^ 128))
    {A : ProbOracleComp (sessionSpec 4 E) Bool} (hA : OracleComp.IsQueryBounded A 10) :
    advantage A (parFin fun _ : Fin 4 => real₀) (parFin fun _ : Fin 4 => ideal₀) ≤
      436 / (2 : ℝ≥0) ^ 128 := by
  refine (ssp_parFin_const_indistinguishableWithin_queries (m := 4) (fun _ => hreal)
    (fun _ => hideal) hε 0 10 A hA).trans_eq ?_
  push_cast
  norm_num

/-! ### 2. `UC.PushConcrete`: XOR one-time-pad channel in single-token `pushExec` -/

private theorem isQueryBounded_xor_ctGen (κ : ℕ) :
    (PadScheme.xor.ctGen κ).IsQueryBounded (Polynomial.X.eval κ) := by
  rw [Polynomial.eval_X]
  change OracleComp.IsQueryBounded (BitString.sampleList κ) κ
  simpa only [Nat.mul_one] using BitString.isCostBounded_sampleList (fun _ => 1) κ

private theorem emulatesDummyWithin_padXor :
    EmulatesDummyWithin (padHybridProtocol .xor) (fsmt PadScheme.xor.msgDom).toProtocol
      (Polynomial.X + 6) (fun _ _ => 0) :=
  ⟨padSim .xor, padSim_polyBounded .xor Polynomial.X isQueryBounded_xor_ctGen,
    fun C Z _ _ κ z => le_of_eq (by
      change Game.advantage _ _ = 0
      rw [eval_exec_pad_eq, Game.advantage_self])⟩

example (C : Finset (Fin 2)) (z : List Bool) (qCap : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR) κ =>
        (Push.pushExec (Push.ucPushSystem (padHybridProtocol .xor) (dummyAdversary 2 _ _) C Z) κ z
          (2 * qCap κ * (max 1 (κ + 6) + 1) + 1)).eval)
      (fun Z κ =>
        (Push.pushExec (Push.ucPushSystem (fsmt PadScheme.xor.msgDom).toProtocol
          (padSim .xor) C Z) κ z (2 * qCap κ * (max 1 (κ + 6) + 1) + 1)).eval)
      (fun κ q Z => q ≤ qCap κ ∧ ProbOracleComp.IsQueryBounded (Z κ z) q)
      (fun _ _ => 0) := by
  have hdummy : ∀ κ, (dummyAdversary 2 PadRealQ PadRealR κ C).IsBounded 1 := fun κ => by
    simpa [Polynomial.eval_one] using dummyAdversary_polyBounded 2 PadRealQ PadRealR κ C
  have hsim : ∀ κ, (padSim .xor κ C).IsBounded (κ + 6) := fun κ => by
    simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat] using
      padSim_polyBounded .xor Polynomial.X isQueryBounded_xor_ctGen κ C
  have hpull : Game.IndistinguishableWithin
      (fun (Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR) κ =>
        (exec (padHybridProtocol .xor) (dummyAdversary 2 _ _) C Z κ z).eval)
      (fun Z κ => (exec (fsmt PadScheme.xor.msgDom).toProtocol (padSim .xor) C Z κ z).eval)
      (fun κ q Z => ProbOracleComp.IsQueryBounded (Z κ z) q) (fun _ _ => 0) :=
    fun κ _ Z _ => by
      dsimp only
      rw [eval_exec_pad_eq, Game.advantage_self]
  exact Push.pushExec_indistinguishableWithin_queries _ _ (dummyAdversary 2 _ _) (padSim .xor) C z
    hpull qCap (fun _ => 1) (fun κ => κ + 6) hdummy hsim

example {Q R : Type} (A : ExecAdversary 2 SmtInput (List Bool) PadHetNetQ PadHetNetR Q R)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) (qCap : ℕ → ℕ) :
    ∃ S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus Q R,
      S.PolyBounded (pA * (Polynomial.X + 6 + 1) + (Polynomial.X + 6)) ∧
      ∀ (C : Finset (Fin 2)) (z : List Bool), Game.IndistinguishableWithin
        (fun (Z : Environment 2 SmtInput (List Bool) Q R) κ =>
          (Push.pushExec (Push.ucPushSystem (padHybridProtocol .xor) A C Z) κ z
            (2 * qCap κ * ((pA * (Polynomial.X + 6 + 1) + (Polynomial.X + 6)).eval κ + 1) +
              1)).eval)
        (fun Z κ =>
          (Push.pushExec (Push.ucPushSystem (fsmt PadScheme.xor.msgDom).toProtocol S C Z) κ z
            (2 * qCap κ * ((pA * (Polynomial.X + 6 + 1) + (Polynomial.X + 6)).eval κ + 1) +
              1)).eval)
        (fun κ q Z => q ≤ qCap κ ∧ OracleComp.IsQueryBounded (Z κ z) q)
        (fun _ _ => 0) :=
  Push.pushExec_indistinguishableWithin_of_emulatesDummyWithin emulatesDummyWithin_padXor A hA qCap

/-! ### 3. `UC.Impossibility.CommitmentConcrete`: explicit plain-model refutation -/

private def trivialPlainCom : PlainCommitmentScheme Bool Bool where
  commit _ b := pure (b, b)
  verify _ c o := pure (if c = o then some o else none)

private theorem trivialPlainCom_perfectlyComplete : trivialPlainCom.PerfectlyComplete := by
  intro κ b
  simp [PlainCommitmentScheme.acceptProb, PlainCommitmentScheme.acceptGame, trivialPlainCom,
    ProbComp.eval_pure, Game.succProbability]

example (S : PlainCommitmentSim Bool Bool) {tS : ℕ} (κ : ℕ) (z : List Bool)
    (hS : (S κ {1}).IsBounded tS) :
    ¬ ∀ C : Finset (Fin 2), Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput (PlainNetQ Bool Bool))
        (RoutedNetR CommitmentOutput (PlainNetR Bool Bool))) κ' =>
        (exec trivialPlainCom.toProtocol (dummyAdversary 2 _ _) C Z κ' z).eval)
      (fun Z κ' => (exec fcom.toProtocol S C Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) (fun _ _ => 1 / 5) :=
  not_plainCommitment_perfectlyComplete_indistinguishableWithin z
    trivialPlainCom_perfectlyComplete (fun _ _ => OracleComp.IsCostBounded.pure _ 0) S hS
    (by norm_num)

/-! ### 4. `UCAdaptiveOTPChannel.Concrete`: adaptive `11`-query `1 / 2` separation -/

private def d23 : SchnorrGroup.Desc :=
  ⟨(23, 11, 2), ⟨by decide, by decide, by norm_num, by norm_num, by norm_num⟩⟩

example (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (WriteOnceView SmtInput (List Bool) (Option (List Bool)))
      (AdaptiveNetQ 2 SmtInput BHNetQ)
      (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView)))
    (κ : ℕ) (z : List Bool) :
    ¬ Game.IndistinguishableWithin
      (fun (Z : AdaptiveEnvironment 2 SmtInput (List Bool) (AdaptiveNetQ 2 SmtInput BHNetQ)
        (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView))) κ' =>
        (adaptiveExec .adaptive
          ((bhOTPChannel schnorrDecodableGroups (fun _ => d23)).withWriteOnce .nonErasing)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) Z κ' z).eval)
      (fun Z κ' =>
        (adaptiveExec .adaptive
          ((fsmtGroupAdaptive schnorrDecodableGroups (fun _ => d23)).withWriteOnce .nonErasing)
          S Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) (fun _ _ => 1 / 4) :=
  not_adaptiveBHOTP_indistinguishableWithin schnorrDecodableGroups (fun _ => d23) S z
    (κ := κ) (r := 11)
    (by simpa only [Polynomial.eval_C] using
      bhWriteOnceSepEnv_polyBounded schnorrDecodableGroups (fun _ => d23) κ z)
    (by norm_num)

end CslibFrontierTests.Crypto.SSPPushLowerConcrete
