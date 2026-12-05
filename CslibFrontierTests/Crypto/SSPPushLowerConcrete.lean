/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.SSP.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Concrete
import CslibFrontier.Crypto.Protocols.UC.Impossibility.CommitmentConcrete
import CslibFrontier.Crypto.Protocols.UC.PushConcrete
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString

/-!
# Concrete-Security Tests for `SSP`, Push-to-Pull UC, Plain Commitment, and Adaptive OTP

Exercises numerical parameters, boundary cases, and non-vacuity refutations across the four
additive concrete-security modules:

1. **`SSP.Concrete`:**
   - Numerical concrete `SSP.parFin` bound (`m = 4`, `t = 2`, `qA = 10`) and lazy `SSP.parFinLazy`
     bound over infinite `SID = ℕ` (`b = 10`, yielding `(10 + 1) * ε = 11 * ε`, independent of
     `|SID|`).
   - Non-vacuity witness: concrete quarter-bias coin package (`unifFin 3 = 0` vs `pure false`)
     distinguished with exact advantage `1 / 4` by a `1`-query client (`not_coinPkg_const_lt`).
2. **`UC.PushConcrete`:**
   - Fuel threshold calculation (`2 * 10 * (6 + 1) + 1 = 141`) and concrete `0`-error transfer
     of the static XOR one-time-pad channel from pull mode (`staticXORPad_indistinguishableWithin`)
     to fuel-bounded single-token `Push.pushExec` at `fuel κ = 2 * 10 * (max 1 (κ + 6) + 1) + 1`.
3. **`UC.Impossibility.CommitmentConcrete`:**
   - Concrete `0`-call perfectly complete plain-model scheme `trivialPlainCom` refuted against every
     simulator `S` below `ε = 1 / 4` (in particular `ε = 0`) via
     `not_plainCommitment_indistinguishableWithin_const_quarter`.
4. **`UC.Constructions.UCAdaptiveOTPChannel.Concrete`:**
   - Combined static `0`-error XOR OTP security vs. concrete `11`-query adaptive non-erasing
     `bhOTPChannel` separation on `schnorrDecodableGroups` (`d23`, order `11` mod `23`) for
     `ε = 1 / 4 < 1 / 2`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.SSPPushLowerConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.SSP Cslib.Probability
open scoped NNReal

/-! ### 1. `SSP.Concrete`: `parFin`, `parFinLazy` (`(b + 1) * ε`), and non-vacuity -/

private def coinPkgBias : Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Unit
  init := pure ()
  handle _ s := do
    let r ← ProbOracleComp.sample (ProbComp.unifFin 3)
    return (decide (r.val = 0), s)

private def coinPkgFalse : Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Unit
  init := pure ()
  handle _ s := pure (false, s)

private def oneQuerySSPClient : ProbOracleComp (fun _ : Unit => Bool) Bool :=
  ProbOracleComp.query (spec := fun _ : Unit => Bool) ()

private theorem oneQuerySSPClient_bounded : OracleComp.IsQueryBounded oneQuerySSPClient 1 :=
  OracleComp.IsCostBounded.query (Sum.inr ())

private theorem not_coinPkg_lt_quarter :
    ¬ Game.IndistinguishableWithin
      (fun A (_ : ℕ) => (coinPkgBias.run A).eval)
      (fun A (_ : ℕ) => (coinPkgFalse.run A).eval)
      (fun _ q A => OracleComp.IsQueryBounded A q) (fun _ _ => 1 / 5) := by
  intro h
  have hle := h 0 1 oneQuerySSPClient oneQuerySSPClient_bounded
  have hbias : (coinPkgBias.run oneQuerySSPClient).eval =
      ((ProbComp.unifFin 3).eval).map (fun r : Fin 4 => decide (r.val = 0)) := by
    simp only [coinPkgBias, oneQuerySSPClient, Machine.run, Machine.link, Machine.runFrom_query,
      Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_map,
      StateT.run, ProbComp.eval_map, PMF.map_comp, bind_pure_comp, pure_bind]
    rfl
  have hfalse : (coinPkgFalse.run oneQuerySSPClient).eval = PMF.pure false := by
    simp only [coinPkgFalse, oneQuerySSPClient, Machine.run, Machine.link, Machine.runFrom_query,
      Machine.closeProgram_bind, Machine.closeProgram_sample,
      Machine.closeProgram_pure, StateT.run, map_pure, ProbComp.eval_pure, pure_bind]
  have hsB : Game.succProbability (coinPkgBias.run oneQuerySSPClient).eval = 1 / 4 := by
    rw [hbias, Game.succProbability, PMF.map_apply, tsum_eq_single (0 : Fin 4)]
    · simp only [Fin.val_zero, decide_true, ↓reduceIte, ProbComp.eval_unifFin,
        PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toNNReal_inv,
        ENNReal.toNNReal_ofNat]
      norm_num
    · intro i hi
      have hv : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
      exact ite_eq_right (fun h => by simp [hv] at h)
  have hsF : Game.succProbability (coinPkgFalse.run oneQuerySSPClient).eval = 0 := by
    rw [hfalse]; simp [Game.succProbability]
  rw [Game.advantage, hsB, hsF] at hle
  have hleR : (1 / 4 : ℝ) ≤ 1 / 5 := by
    norm_num at hle
    exact_mod_cast hle
  linarith

example {ιE : Type} {E : ιE → Type} (real₀ ideal₀ : Machine OracleSpec.empty E)
    (hreal : real₀.IsBounded 1) (hideal : ideal₀.IsBounded 1)
    {ε : ℕ → ℕ → ℝ≥0}
    (hsec : Game.IndistinguishableWithin (fun D _ => (real₀.run D).eval)
      (fun D _ => (ideal₀.run D).eval) (fun _ q D => OracleComp.IsQueryBounded D q) ε)
    (hε : ∀ q, ε 0 q ≤ 1 / (2 : ℝ≥0) ^ 128)
    {prog : ProbOracleComp (dynSessionSpec ℕ E) Bool} (hprog : OracleComp.IsQueryBounded prog 10) :
    advantage prog (parFinLazy fun _ : ℕ => real₀) (parFinLazy fun _ : ℕ => ideal₀) ≤
      11 / (2 : ℝ≥0) ^ 128 := by
  have h := ssp_parFinLazy_advantage_le (SID := ℕ) (real₀ := fun _ => real₀)
    (ideal₀ := fun _ => ideal₀) (κ := 0) hreal hideal hsec hprog
  have h11 : (11 : ℝ≥0) * ε 0 ((10 + 1) * 1 + 1 + 10 * ((10 + 1) * 1 + 2)) ≤
      11 / (2 : ℝ≥0) ^ 128 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_right (by simpa [one_div] using hε _) 11
  rw [Nat.cast_ofNat] at h
  rw [show (10 + 1 : ℝ≥0) = 11 by norm_num] at h
  exact h.trans (by exact_mod_cast h11)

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

/-! ### 2. `UC.PushConcrete`: static XOR OTP transfer to single-token `pushExec` -/

example (C : Finset (Fin 2)) (qCap : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR) κ =>
        (Push.pushExec (Push.ucPushSystem
          (compose (padProtocol .xor) (fke PadScheme.xor.keyGen PadScheme.xor.keyDom).toProtocol)
          (dummyAdversary 2 _ _) C Z) κ [] (2 * qCap κ * (max 1 (κ + 6) + 1) + 1)).eval)
      (fun Z κ =>
        (Push.pushExec (Push.ucPushSystem (fsmt PadScheme.xor.msgDom).toProtocol
          (padSim .xor) C Z) κ [] (2 * qCap κ * (max 1 (κ + 6) + 1) + 1)).eval)
      (fun κ q Z => q ≤ qCap κ ∧ OracleComp.IsQueryBounded (Z κ []) q)
      (fun _ _ => 0) := by
  have hdummy : ∀ κ, (dummyAdversary 2 PadRealQ PadRealR κ C).IsBounded 1 := fun κ => by
    simpa [Polynomial.eval_one] using dummyAdversary_polyBounded 2 PadRealQ PadRealR κ C
  have hsim : ∀ κ, (padSim .xor κ C).IsBounded (κ + 6) := fun κ => by
    have h := padSim_polyBounded .xor Polynomial.X (fun κ' => by
      rw [Polynomial.eval_X]
      change OracleComp.IsQueryBounded (BitString.sampleList κ') κ'
      simpa only [Nat.mul_one] using BitString.isCostBounded_sampleList (fun _ => 1) κ') κ C
    simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat] using h
  have hpull : Game.IndistinguishableWithin
      (fun (Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR) κ =>
        (exec (compose (padProtocol .xor)
          (fke PadScheme.xor.keyGen PadScheme.xor.keyDom).toProtocol)
          (dummyAdversary 2 _ _) C Z κ []).eval)
      (fun Z κ =>
        (exec (fsmt PadScheme.xor.msgDom).toProtocol (padSim .xor) C Z κ []).eval)
      (fun κ q Z => OracleComp.IsQueryBounded (Z κ []) q) (fun _ _ => 0) :=
    fun κ _ Z _ => by
      dsimp only
      rw [eval_exec_pad_eq, Game.advantage_self]
  exact Push.pushExec_indistinguishableWithin_queries _ _ (dummyAdversary 2 _ _) (padSim .xor) C
    hpull qCap (fun _ => 1) (fun κ => κ + 6) hdummy hsim

example {Q R : Type}
    (A : ExecAdversary 2 SmtInput (List Bool)
      (PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
      (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) Q R)
    (C : Finset (Fin 2)) {tA : ℕ → ℕ} (hA : ∀ κ, (A κ C).IsBounded (tA κ)) (qCap : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 SmtInput (List Bool) Q R) κ =>
        (Push.pushExec (Push.ucPushSystem
          (compose (padProtocol .xor) (fke PadScheme.xor.keyGen PadScheme.xor.keyDom).toProtocol)
          A C Z) κ []
          (2 * qCap κ * (max (tA κ) (tA κ * (κ + 7) + (κ + 6)) + 1) + 1)).eval)
      (fun Z κ =>
        (Push.pushExec (Push.ucPushSystem (fsmt PadScheme.xor.msgDom).toProtocol
          (compSim (padSim .xor) A) C Z) κ []
          (2 * qCap κ * (max (tA κ) (tA κ * (κ + 7) + (κ + 6)) + 1) + 1)).eval)
      (fun κ q Z => q ≤ qCap κ ∧ OracleComp.IsQueryBounded (Z κ []) q)
      (fun _ _ => 0) := by
  have hsim : ∀ κ, (compSim (padSim .xor) A κ C).IsBounded (tA κ * (κ + 7) + (κ + 6)) :=
    fun κ => by
      have hp := padSim_polyBounded .xor Polynomial.X (fun κ' => by
        rw [Polynomial.eval_X]
        change OracleComp.IsQueryBounded (BitString.sampleList κ') κ'
        simpa only [Nat.mul_one] using BitString.isCostBounded_sampleList (fun _ => 1) κ') κ C
      simpa only [compSim, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
        show κ + 6 + 1 = κ + 7 by omega] using (hA κ).comp hp
  exact Push.pushExec_indistinguishableWithin_queries _ _ A (compSim (padSim .xor) A) C
    (staticXORPad_indistinguishableWithin_queries A C) qCap tA
    (fun κ => tA κ * (κ + 7) + (κ + 6)) hA hsim

/-! ### 3. `UC.Impossibility.CommitmentConcrete`: explicit plain-model refutation -/

private def trivialPlainCom : PlainCommitmentScheme Bool Bool where
  commit _ b := pure (b, b)
  verify _ c o := pure (if c = o then some o else none)

private theorem trivialPlainCom_perfectlyComplete : trivialPlainCom.PerfectlyComplete := by
  intro κ b
  simp [PlainCommitmentScheme.acceptProb, PlainCommitmentScheme.acceptGame, trivialPlainCom,
    ProbComp.eval_pure, Game.succProbability]

example (S : PlainCommitmentSim Bool Bool) {tS : ℕ} (κ : ℕ) (hS : (S κ {1}).IsBounded tS) :
    ¬ ∀ C : Finset (Fin 2), Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput (PlainNetQ Bool Bool))
        (RoutedNetR CommitmentOutput (PlainNetR Bool Bool))) κ' =>
        (exec trivialPlainCom.toProtocol (dummyAdversary 2 _ _) C Z κ' []).eval)
      (fun Z κ' => (exec fcom.toProtocol S C Z κ' []).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q) (fun _ _ => 1 / 5) :=
  not_plainCommitment_indistinguishableWithin_const_quarter
    trivialPlainCom_perfectlyComplete
    (fun c o => OracleComp.IsCostBounded.pure _ 0) S hS (by norm_num)

/-! ### 4. `UCAdaptiveOTPChannel.Concrete`: static `0` vs. adaptive `11`-query `1 / 2` separation -/

private def d23 : SchnorrGroup.Desc :=
  ⟨(23, 11, 2), ⟨by decide, by decide, by norm_num, by norm_num, by norm_num⟩⟩

example {Q R : Type}
    (A : ExecAdversary 2 SmtInput (List Bool)
      (PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
      (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) Q R)
    (C : Finset (Fin 2))
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (WriteOnceView SmtInput (List Bool) (Option (List Bool)))
      (AdaptiveNetQ 2 SmtInput BHNetQ)
      (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView)))
    (κ : ℕ) :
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
        (adaptiveExec .adaptive
          ((bhOTPChannel schnorrDecodableGroups (fun _ => d23)).withWriteOnce .nonErasing)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) Z κ' []).eval)
      (fun Z κ' =>
        (adaptiveExec .adaptive
          ((fsmtGroupAdaptive schnorrDecodableGroups (fun _ => d23)).withWriteOnce .nonErasing)
          S Z κ' []).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q) (fun _ _ => 1 / 4) :=
  static_zero_vs_adaptive_half_separation schnorrDecodableGroups (fun _ => d23) A C S κ
    (by norm_num)

end CslibFrontierTests.Crypto.SSPPushLowerConcrete
