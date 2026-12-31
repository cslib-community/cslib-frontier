/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import Mathlib.Tactic.NormNum

/-!
# Embedded `UC.TypedPush` Lift of Plain-Model UC PAKE Impossibility

This module lifts the plain-model UC PAKE concrete quantitative trade-off, single-guess secrecy
bound, and impossibility refutations from `CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE`
into the statically typed three-role pull-to-push embedding `ucTypedPushSystem`
(`CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridge`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete`).

## Scope and model boundary

All theorems are original library infrastructure (`sources := []`) in the statistical,
unbounded-local-computation, fixed two-party, static-corruption, call-bounded pull-bridge embedding
`ucTypedPushSystem`:

* **Embedded wrappers only:** every statement quantifies strictly over embedded pull-model wrappers
  (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not arbitrary native `PushComponent` or `EnvComponent`
  participants, and claims no equivalence with polynomial-time ITM UC [Canetti2020].
* **External-query fuel schedules:** `ucPullBridgeFuel bZ tA := 2 * bZ * (tA + 1) + 1` depends only
  on external query bounds (`ProbOracleComp.IsQueryBounded` / `Machine.IsExtQueryBounded`).
  Private random draws inside `pakeMatchEnv`, `pakeExtractEnv`, and `pakeGuessEnv` (including
  `S1`'s embedded `runUntilTestPwd` activations) do not consume scheduler steps.
* **No hidden truncation assumptions:** separate `fuelR1, fuelI1, fuelR0, fuelI0` thresholds are
  explicit hypotheses; fuel deficits below `ucPullBridgeFuel` reflect scheduler timeout, not a
  protocol attack.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.pakeMatchTest`,
  `Cslib.Crypto.Protocols.UC.TypedPush.pakeExtractTest`,
  `Cslib.Crypto.Protocols.UC.TypedPush.pakeGuessTest`: `UCTest` bundles for the `C = {1}` matching,
  `C = {0}` extraction, and `C = {0}` single-guess secrecy environments.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_fpake_typedPush_guess_le`: lifts
  `fpake_single_guess_secrecy_corrupt0` into `ucTypedPushGame` with external-query fuel.
* `Cslib.Crypto.Protocols.UC.TypedPush.acceptProb_le_two_pwd_add_key_add_typedPush_advantage`:
  concrete `ucTypedPushGame` trade-off `acceptProb <= 2 * epsPwd + epsKey + adv1 + adv0` with
  separate real/ideal `ucPullBridgeFuel` schedules.
* `Cslib.Crypto.Protocols.UC.TypedPush.acceptProb_le_of_typedPush_indistinguishableWithin`:
  concrete `Game.IndistinguishableWithin` lower bound in `ucTypedPushGame`.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_indistinguishableWithin_fpake`,
  `Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_indistinguishableWithin_fpakeUniform`:
  concrete refutations of `ucTypedPushGame` indistinguishability for plain-model PAKE protocols.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
* Original `UC.TypedPush` lift of `UC.Impossibility.PAKE`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.PAKE
open scoped NNReal

section Tests
variable {State0 State1 Msg Key : Type}

/-- `UCTest` bundle for the corrupted-party-`1` matching environment `pakeMatchEnv`. -/
@[expose] def pakeMatchTest [DecidableEq Key] (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sid : PAKESessionId) (aux : List Bool) :
    UCTest 2 PAKEInput (PAKEOutput Key) (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
      (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg)) :=
  ⟨{1}, pakeMatchEnv prot samplePwd sid, aux⟩

/-- `UCTest` bundle for the corrupted-party-`0` password-extraction environment `pakeExtractEnv`.
-/
@[expose] def pakeExtractTest (rounds : ℕ → ℕ) (samplePwd : ℕ → ProbComp (List Bool))
    (sid : PAKESessionId) (S₁ : PlainPAKESim Msg Key) (aux : List Bool) :
    UCTest 2 PAKEInput (PAKEOutput Key) (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
      (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg)) :=
  ⟨{0}, pakeExtractEnv rounds samplePwd sid S₁, aux⟩

/-- `UCTest` bundle for the generic `C = {0}` single-guess secrecy environment `pakeGuessEnv`. -/
@[expose] def pakeGuessTest {AdvQ AdvR : Type} (samplePwd : ℕ → ProbComp (List Bool))
    (sid : PAKESessionId)
    (prog : ℕ → List Bool →
      ProbOracleComp (execSpec 2 PAKEInput (PAKEOutput Key) AdvQ AdvR) (Option (List Bool)))
    (aux : List Bool) : UCTest 2 PAKEInput (PAKEOutput Key) AdvQ AdvR :=
  ⟨{0}, pakeGuessEnv samplePwd sid prog, aux⟩

end Tests

section TypedPushBounds
variable {State0 State1 Msg Key : Type}

/-- Lift `fpake_single_guess_secrecy_corrupt0` into `ucTypedPushGame` under external-query bounds
`bProg` (for `prog k aux`) and `tS` (for `S0 k {0}`) and sufficient fuel
`ucPullBridgeFuel (bProg + 1) tS <= fuel k aux`. -/
theorem eval_exec_fpake_typedPush_guess_le {AdvQ AdvR : Type}
    (sampleKey : ℕ → ProbComp Key) (samplePwd : ℕ → ProbComp (List Bool))
    (sid : PAKESessionId)
    (S₀ : Adversary 2 AdvQ AdvR (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR))
    (prog : ℕ → List Bool →
      ProbOracleComp (execSpec 2 PAKEInput (PAKEOutput Key) AdvQ AdvR) (Option (List Bool)))
    (fuel : ℕ → List Bool → ℕ) (κ : ℕ) (aux : List Bool) {bProg tS : ℕ}
    (hProg : ProbOracleComp.IsQueryBounded (prog κ aux) bProg)
    (hS : (S₀ κ {0}).IsExtQueryBounded tS)
    (hfuel : ucPullBridgeFuel (bProg + 1) tS ≤ fuel κ aux)
    (hno : ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True)) (prog κ aux))
    {εPwd : ℝ≥0} (hPwd : ∀ pw, (samplePwd κ).eval pw ≤ εPwd) :
    Game.succProbability (ucTypedPushGame (fpake sampleKey).toProtocol S₀ fuel
      (pakeGuessTest samplePwd sid prog aux) κ) ≤ 2 * εPwd := by
  have hZ : ProbOracleComp.IsQueryBounded (pakeGuessEnv samplePwd sid prog κ aux) (bProg + 1) := by
    have hsam : ProbOracleComp.IsQueryBounded
        (ProbOracleComp.sample
          (spec := execSpec 2 PAKEInput (PAKEOutput Key) AdvQ AdvR) (samplePwd κ)) 0 := by
      have h : ∀ p : ProbComp (List Bool), ProbOracleComp.IsQueryBounded
          (ProbOracleComp.sample
            (spec := execSpec 2 PAKEInput (PAKEOutput Key) AdvQ AdvR) p) 0 := fun p => by
        induction p using OracleComp.induction with
        | pure _ => exact .pure _ _
        | query_bind n cont ih =>
          rw [show ProbOracleComp.sample
              (spec := execSpec 2 PAKEInput (PAKEOutput Key) AdvQ AdvR)
              (PFunctor.FreeM.bind (OracleComp.query n) cont) =
              PFunctor.FreeM.liftBind (Sum.inl n)
                (fun r => ProbOracleComp.sample (cont r)) from by
            change ProbOracleComp.sample (ProbComp.unifFin n >>= cont) = _
            rw [ProbOracleComp.sample_bind, ProbOracleComp.sample_unifFin]; rfl]
          exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.le_refl 0, fun r => ih r⟩
      exact h (samplePwd κ)
    rw [pakeGuessEnv, show bProg + 1 = 0 + (1 + (bProg + 0)) by omega]
    exact hsam.bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => hProg.bind fun _ => .pure _ _
  rw [ucTypedPushGame_eq_ucGame (fpake sampleKey).toProtocol S₀ fuel
    (test := pakeGuessTest samplePwd sid prog aux) hZ hS hfuel]
  exact fpake_single_guess_secrecy_corrupt0 sampleKey samplePwd sid S₀ prog κ aux hno hPwd

/-- **Concrete `ucTypedPushGame` plain-model UC PAKE trade-off:** with separate sufficient
`ucPullBridgeFuel` schedules for real/ideal `C = {1}` and `C = {0}`, honest agreement is bounded by
`2 * epsPwd + epsKey + adv1 + adv0`. -/
theorem acceptProb_le_two_pwd_add_key_add_typedPush_advantage [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (S₁ S₀ : PlainPAKESim Msg Key)
    (fuelR₁ fuelI₁ fuelR₀ fuelI₀ : ℕ → List Bool → ℕ)
    (κ : ℕ) (aux : List Bool) {tS₁ tS₀ : ℕ}
    (hS₁ : (S₁ κ {1}).IsExtQueryBounded tS₁) (hS₀ : (S₀ κ {0}).IsExtQueryBounded tS₀)
    (hfuelR₁ : ucPullBridgeFuel (2 * prot.rounds κ + 2) 1 ≤ fuelR₁ κ aux)
    (hfuelI₁ : ucPullBridgeFuel (2 * prot.rounds κ + 2) tS₁ ≤ fuelI₁ κ aux)
    (hfuelR₀ : ucPullBridgeFuel (2 * prot.rounds κ + 1) 1 ≤ fuelR₀ κ aux)
    (hfuelI₀ : ucPullBridgeFuel (2 * prot.rounds κ + 1) tS₀ ≤ fuelI₀ κ aux)
    {εPwd εKey : ℝ≥0}
    (hPwd : ∀ pw, (samplePwd κ).eval pw ≤ εPwd)
    (hKey : ∀ k, (sampleKey κ).eval k ≤ εKey) :
    prot.acceptProb samplePwd sid κ ≤
      2 * εPwd + εKey +
      Game.advantage
        (ucTypedPushGame prot.toProtocol (dummyAdversary 2 _ _) fuelR₁
          (pakeMatchTest prot samplePwd sid aux) κ)
        (ucTypedPushGame (fpake sampleKey).toProtocol S₁ fuelI₁
          (pakeMatchTest prot samplePwd sid aux) κ) +
      Game.advantage
        (ucTypedPushGame prot.toProtocol (dummyAdversary 2 _ _) fuelR₀
          (pakeExtractTest prot.rounds samplePwd sid S₁ aux) κ)
        (ucTypedPushGame (fpake sampleKey).toProtocol S₀ fuelI₀
          (pakeExtractTest prot.rounds samplePwd sid S₁ aux) κ) := by
  have hm := isExtQueryBounded_pakeMatchEnv prot samplePwd sid κ aux
  have he := isExtQueryBounded_pakeExtractEnv prot.rounds samplePwd sid S₁ κ aux
  have hd1 : (dummyAdversary 2 (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
      (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg)) κ {1}).IsExtQueryBounded 1 :=
    Machine.isExtQueryBounded_id _
  have hd0 : (dummyAdversary 2 (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
      (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg)) κ {0}).IsExtQueryBounded 1 :=
    Machine.isExtQueryBounded_id _
  rw [ucTypedPushGame_eq_ucGame prot.toProtocol (dummyAdversary 2 _ _) fuelR₁
        (test := pakeMatchTest prot samplePwd sid aux) hm hd1 hfuelR₁,
      ucTypedPushGame_eq_ucGame (fpake sampleKey).toProtocol S₁ fuelI₁
        (test := pakeMatchTest prot samplePwd sid aux) hm hS₁ hfuelI₁,
      ucTypedPushGame_eq_ucGame prot.toProtocol (dummyAdversary 2 _ _) fuelR₀
        (test := pakeExtractTest prot.rounds samplePwd sid S₁ aux) he hd0 hfuelR₀,
      ucTypedPushGame_eq_ucGame (fpake sampleKey).toProtocol S₀ fuelI₀
        (test := pakeExtractTest prot.rounds samplePwd sid S₁ aux) he hS₀ hfuelI₀]
  exact acceptProb_le_two_pwd_add_key_add_advantage prot samplePwd sampleKey sid S₁ S₀ κ aux
    hPwd hKey

/-- Concrete `Game.IndistinguishableWithin` lower bound in `ucTypedPushGame`. -/
theorem acceptProb_le_of_typedPush_indistinguishableWithin [DecidableEq Key]
    {prot : PlainPAKEProtocol State0 State1 Msg Key}
    {samplePwd : ℕ → ProbComp (List Bool)} {sampleKey : ℕ → ProbComp Key}
    {sid : PAKESessionId} {S₁ S₀ : PlainPAKESim Msg Key}
    {fuelR₁ fuelI₁ fuelR₀ fuelI₀ : ℕ → List Bool → ℕ}
    {κ pPwd pInit pStep pFin tS₁ tS₀ : ℕ} (aux : List Bool)
    {εPwd εKey : ℝ≥0} {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (hPwdProb : ∀ pw, (samplePwd κ).eval pw ≤ εPwd)
    (hKeyProb : ∀ k, (sampleKey κ).eval k ≤ εKey)
    (hPwdB : (samplePwd κ).IsQueryBounded pPwd)
    (hInit : ∀ pw, (prot.init1 κ sid pw).IsQueryBounded pInit)
    (hStep : ∀ t st m, (prot.step1 κ t st m).IsQueryBounded pStep)
    (hFin : ∀ st, (prot.finish1 κ st).IsQueryBounded pFin)
    (hS₁ : (S₁ κ {1}).IsBounded tS₁) (hS₀ : (S₀ κ {0}).IsBounded tS₀)
    (hfuelR₁ : ucPullBridgeFuel (2 * prot.rounds κ + 2) 1 ≤ fuelR₁ κ aux)
    (hfuelI₁ : ucPullBridgeFuel (2 * prot.rounds κ + 2) tS₁ ≤ fuelI₁ κ aux)
    (hfuelR₀ : ucPullBridgeFuel (2 * prot.rounds κ + 1) 1 ≤ fuelR₀ κ aux)
    (hfuelI₀ : ucPullBridgeFuel (2 * prot.rounds κ + 1) tS₀ ≤ fuelI₀ κ aux)
    (h1 : Game.IndistinguishableWithin
      (ucTypedPushGame prot.toProtocol (dummyAdversary 2 _ _) fuelR₁)
      (ucTypedPushGame (fpake sampleKey).toProtocol S₁ fuelI₁)
      (fun κ' q test => test.corrupted = {1} ∧ test.aux = aux ∧ ucWithinCalls κ' q test) ε₁)
    (h0 : Game.IndistinguishableWithin
      (ucTypedPushGame prot.toProtocol (dummyAdversary 2 _ _) fuelR₀)
      (ucTypedPushGame (fpake sampleKey).toProtocol S₀ fuelI₀)
      (fun κ' q test => test.corrupted = {0} ∧ test.aux = aux ∧ ucWithinCalls κ' q test) ε₀) :
    prot.acceptProb samplePwd sid κ ≤
      2 * εPwd + εKey +
      ε₁ κ (pPwd + pInit + pFin + prot.rounds κ * (pStep + 2) + 2) +
      ε₀ κ (pPwd + tS₁ + 1 + prot.rounds κ * (2 * tS₁ + 2)) := by
  have he1 : (S₁ κ {1}).IsExtQueryBounded tS₁ :=
    fun q s => (hS₁.2 q s).of_le fun q' => by cases q' <;> simp
  have he0 : (S₀ κ {0}).IsExtQueryBounded tS₀ :=
    fun q s => (hS₀.2 q s).of_le fun q' => by cases q' <;> simp
  have htr := acceptProb_le_two_pwd_add_key_add_typedPush_advantage prot samplePwd sampleKey sid
    S₁ S₀ fuelR₁ fuelI₁ fuelR₀ fuelI₀ κ aux he1 he0 hfuelR₁ hfuelI₁ hfuelR₀ hfuelI₀
    hPwdProb hKeyProb
  have hm := h1 κ _ (pakeMatchTest prot samplePwd sid aux)
    ⟨rfl, rfl, isQueryBounded_pakeMatchEnv prot hPwdB hInit hStep hFin aux⟩
  have he := h0 κ _ (pakeExtractTest prot.rounds samplePwd sid S₁ aux)
    ⟨rfl, rfl, isQueryBounded_pakeExtractEnv prot.rounds sid hPwdB hS₁ aux⟩
  exact htr.trans (add_le_add (add_le_add le_rfl hm) he)

/-- Concrete refutation of `ucTypedPushGame` `Game.IndistinguishableWithin` for plain-model PAKE
against `fpake sampleKey`. -/
theorem not_typedPush_indistinguishableWithin_fpake [DecidableEq Key]
    {prot : PlainPAKEProtocol State0 State1 Msg Key}
    {samplePwd : ℕ → ProbComp (List Bool)} {sampleKey : ℕ → ProbComp Key}
    {sid : PAKESessionId} {S₁ S₀ : PlainPAKESim Msg Key}
    {fuelR₁ fuelI₁ fuelR₀ fuelI₀ : ℕ → List Bool → ℕ}
    {κ pPwd pInit pStep pFin tS₁ tS₀ : ℕ} (aux : List Bool)
    {εPwd εKey : ℝ≥0} {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (hPwdProb : ∀ pw, (samplePwd κ).eval pw ≤ εPwd)
    (hKeyProb : ∀ k, (sampleKey κ).eval k ≤ εKey)
    (hPwdB : (samplePwd κ).IsQueryBounded pPwd)
    (hInit : ∀ pw, (prot.init1 κ sid pw).IsQueryBounded pInit)
    (hStep : ∀ t st m, (prot.step1 κ t st m).IsQueryBounded pStep)
    (hFin : ∀ st, (prot.finish1 κ st).IsQueryBounded pFin)
    (hS₁ : (S₁ κ {1}).IsBounded tS₁) (hS₀ : (S₀ κ {0}).IsBounded tS₀)
    (hfuelR₁ : ucPullBridgeFuel (2 * prot.rounds κ + 2) 1 ≤ fuelR₁ κ aux)
    (hfuelI₁ : ucPullBridgeFuel (2 * prot.rounds κ + 2) tS₁ ≤ fuelI₁ κ aux)
    (hfuelR₀ : ucPullBridgeFuel (2 * prot.rounds κ + 1) 1 ≤ fuelR₀ κ aux)
    (hfuelI₀ : ucPullBridgeFuel (2 * prot.rounds κ + 1) tS₀ ≤ fuelI₀ κ aux)
    (hgap : 2 * εPwd + εKey +
        ε₁ κ (pPwd + pInit + pFin + prot.rounds κ * (pStep + 2) + 2) +
        ε₀ κ (pPwd + tS₁ + 1 + prot.rounds κ * (2 * tS₁ + 2)) <
      prot.acceptProb samplePwd sid κ) :
    ¬ (Game.IndistinguishableWithin
        (ucTypedPushGame prot.toProtocol (dummyAdversary 2 _ _) fuelR₁)
        (ucTypedPushGame (fpake sampleKey).toProtocol S₁ fuelI₁)
        (fun κ' q test => test.corrupted = {1} ∧ test.aux = aux ∧ ucWithinCalls κ' q test) ε₁ ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame prot.toProtocol (dummyAdversary 2 _ _) fuelR₀)
        (ucTypedPushGame (fpake sampleKey).toProtocol S₀ fuelI₀)
        (fun κ' q test => test.corrupted = {0} ∧ test.aux = aux ∧ ucWithinCalls κ' q test) ε₀) :=
  fun ⟨h1, h0⟩ => not_lt_of_ge
    (acceptProb_le_of_typedPush_indistinguishableWithin aux hPwdProb hKeyProb hPwdB hInit hStep
      hFin hS₁ hS₀ hfuelR₁ hfuelI₁ hfuelR₀ hfuelI₀ h1 h0) hgap

/-- Concrete refutation of `ucTypedPushGame` `Game.IndistinguishableWithin` for plain-model PAKE
against `fpakeUniform keyLen` with uniform `pwLen k`-bit passwords. -/
theorem not_typedPush_indistinguishableWithin_fpakeUniform
    {prot : PlainPAKEProtocol State0 State1 Msg (List Bool)}
    {pwLen keyLen : ℕ → ℕ} {sid : PAKESessionId} {S₁ S₀ : PlainPAKESim Msg (List Bool)}
    {fuelR₁ fuelI₁ fuelR₀ fuelI₀ : ℕ → List Bool → ℕ}
    {κ pInit pStep pFin tS₁ tS₀ : ℕ} (aux : List Bool) {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (hInit : ∀ pw, (prot.init1 κ sid pw).IsQueryBounded pInit)
    (hStep : ∀ t st m, (prot.step1 κ t st m).IsQueryBounded pStep)
    (hFin : ∀ st, (prot.finish1 κ st).IsQueryBounded pFin)
    (hS₁ : (S₁ κ {1}).IsBounded tS₁) (hS₀ : (S₀ κ {0}).IsBounded tS₀)
    (hfuelR₁ : ucPullBridgeFuel (2 * prot.rounds κ + 2) 1 ≤ fuelR₁ κ aux)
    (hfuelI₁ : ucPullBridgeFuel (2 * prot.rounds κ + 2) tS₁ ≤ fuelI₁ κ aux)
    (hfuelR₀ : ucPullBridgeFuel (2 * prot.rounds κ + 1) 1 ≤ fuelR₀ κ aux)
    (hfuelI₀ : ucPullBridgeFuel (2 * prot.rounds κ + 1) tS₀ ≤ fuelI₀ κ aux)
    (hgap : 2 * ((2 : ℝ≥0) ^ pwLen κ)⁻¹ + ((2 : ℝ≥0) ^ keyLen κ)⁻¹ +
        ε₁ κ (1 + pInit + pFin + prot.rounds κ * (pStep + 2) + 2) +
        ε₀ κ (1 + tS₁ + 1 + prot.rounds κ * (2 * tS₁ + 2)) <
      prot.acceptProb (fun κ' => BitString.uniformBits (pwLen κ')) sid κ) :
    ¬ (Game.IndistinguishableWithin
        (ucTypedPushGame prot.toProtocol (dummyAdversary 2 _ _) fuelR₁)
        (ucTypedPushGame (fpakeUniform keyLen).toProtocol S₁ fuelI₁)
        (fun κ' q test => test.corrupted = {1} ∧ test.aux = aux ∧ ucWithinCalls κ' q test) ε₁ ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame prot.toProtocol (dummyAdversary 2 _ _) fuelR₀)
        (ucTypedPushGame (fpakeUniform keyLen).toProtocol S₀ fuelI₀)
        (fun κ' q test => test.corrupted = {0} ∧ test.aux = aux ∧ ucWithinCalls κ' q test) ε₀) := by
  have heval : ∀ n w, (BitString.uniformBits n).eval w ≤ ((2 : ℝ≥0) ^ n)⁻¹ := fun n w => by
    rw [BitString.eval_uniformBits]
    simpa only [ENNReal.coe_inv (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat,
      one_div] using BitString.uniformList_apply_le n w
  exact not_typedPush_indistinguishableWithin_fpake
    (samplePwd := fun κ' => BitString.uniformBits (pwLen κ')) (κ := κ) aux
    (heval (pwLen κ)) (heval (keyLen κ)) (BitString.uniformBits_isQueryBounded (pwLen κ))
    hInit hStep hFin hS₁ hS₀ hfuelR₁ hfuelI₁ hfuelR₀ hfuelI₀ hgap

end TypedPushBounds

/-! ### Non-vacuous finite `UC.TypedPush` witness -/

private def dummyPlainPAKE :
    PlainPAKEProtocol (List Bool × Option (List Bool)) (Option (List Bool) × Option (List Bool))
      (List Bool) (List Bool) where
  rounds _ := 1
  init0 _ _ pw := pure (pw, none)
  init1 _ _ pw := pure (some pw, none)
  send0 _ _ st := pure (st.1, st)
  step1 _ _ st m₀ :=
    if st.1 == some m₀ then (fun k => (k, (st.1, some k))) <$> BitString.uniformBits 2
    else pure ([], (st.1, none))
  recv0 _ _ st m₁ := pure (st.1, some m₁)
  finish0 _ st := pure st.2
  finish1 _ st := pure st.2

/-- Non-vacuous `ucTypedPushGame` refutation for `dummyPlainPAKE` at `k = 0`, `pwLen = keyLen = 2`,
and unit-call simulators (`fuelR1 = 17`, `fuelI1 = 17`, `fuelR0 = 13`, `fuelI0 = 13`,
`2/4 + 1/4 + 1/16 + 1/16 = 7/8 < 1`). -/
private example (S₁ S₀ : PlainPAKESim (List Bool) (List Bool))
    (hS₁ : (S₁ 0 {1}).IsBounded 1) (hS₀ : (S₀ 0 {0}).IsBounded 1) :
    ¬ (Game.IndistinguishableWithin
        (ucTypedPushGame dummyPlainPAKE.toProtocol (dummyAdversary 2 _ _) (fun _ _ => 17))
        (ucTypedPushGame (fpakeUniform (fun _ => 2)).toProtocol S₁ (fun _ _ => 17))
        (fun κ' q test => test.corrupted = {1} ∧ test.aux = [] ∧ ucWithinCalls κ' q test)
        (fun _ _ => (16 : ℝ≥0)⁻¹) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame dummyPlainPAKE.toProtocol (dummyAdversary 2 _ _) (fun _ _ => 13))
        (ucTypedPushGame (fpakeUniform (fun _ => 2)).toProtocol S₀ (fun _ _ => 13))
        (fun κ' q test => test.corrupted = {0} ∧ test.aux = [] ∧ ucWithinCalls κ' q test)
        (fun _ _ => (16 : ℝ≥0)⁻¹)) := by
  have hR1 : ucPullBridgeFuel (2 * dummyPlainPAKE.rounds 0 + 2) 1 ≤ 17 := by
    simp [ucPullBridgeFuel, dummyPlainPAKE]
  have hR0 : ucPullBridgeFuel (2 * dummyPlainPAKE.rounds 0 + 1) 1 ≤ 13 := by
    simp [ucPullBridgeFuel, dummyPlainPAKE]
  refine not_typedPush_indistinguishableWithin_fpakeUniform (sid := ⟨[]⟩) (κ := 0)
    (pwLen := fun _ => 2) (pInit := 0) (pStep := 1) (pFin := 0) []
    (fun _ => .pure _ _)
    (fun _ st _ => by
      dsimp only [dummyPlainPAKE]; split_ifs
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (BitString.uniformBits_isQueryBounded 2)
      · exact .pure _ _)
    (fun _ => .pure _ _) hS₁ hS₀ hR1 hR1 hR0 hR0 ?_
  have hcomp : dummyPlainPAKE.acceptProb (fun _ => BitString.uniformBits 2) ⟨[]⟩ 0 = 1 :=
    Game.succProbability_eq_one_iff.mpr (by
      have hconst : PMF.map (fun _ => true) (BitString.uniformList 2) = PMF.pure true :=
        PMF.map_const (BitString.uniformList 2) true
      simpa [PlainPAKEProtocol.acceptGame, PlainPAKEProtocol.honestLoop, dummyPlainPAKE,
        ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_const, BitString.eval_uniformBits]
        using hconst)
  rw [hcomp]; norm_num

end Cslib.Crypto.Protocols.UC.TypedPush
