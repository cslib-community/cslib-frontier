/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.OPRF
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order

/-!
# Typed-Push (`UC.TypedPush`) Plain-Model UC OPRF Impossibility and Trade-Off

This module lifts the plain-model UC OPRF straight-line extraction trade-off and impossibility
results from `CslibFrontier.Crypto.Protocols.UC.Impossibility.OPRF` into the statically typed
three-role single-token push runtime `ucTypedPushSystem`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`, `PullBridgeConcrete.lean`,
`Concrete.lean`).

Every execution identity and bound holds at explicit scheduler step budgets meeting
`ucPullBridgeFuel bZ tA = 2 * bZ * (tA + 1) + 1`, with separate fuel schedules permitted for real
and ideal executions and for corrupted-client (`C = {1}`) and corrupted-server (`C = {0}`) tests.

## Scope and model boundaries

- Results cover embedded pull-model components (`ucEnvComp`, `ucAdvComp`, `ucProtoComp`) running
  inside `ucTypedPushSystem`, not arbitrary native push adversaries or environments.
- Protocols are two-message plain-model schemes (`PlainOPRFScheme`, private-coin algorithms, no
  programmable random oracle or simulator trapdoor in `gen`), in the statistical call-bounded
  model with static corruptions.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_honestOPRFEnv`: exact call budget `8` for
  `honestOPRFEnv x`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_typedPush_honestOPRFEnv`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_typedPush_real_corruptClientEnv`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_typedPush_real_corruptServerEnv`,
  `Cslib.Crypto.Protocols.UC.TypedPush.exec_typedPush_foprf_corruptServerEnv_eq`: exact typed-push
  execution identities at `ucPullBridgeFuel` step budgets.
* `Cslib.Crypto.Protocols.UC.TypedPush.succProb_typedPush_foprf_corruptClient_le`,
  `Cslib.Crypto.Protocols.UC.TypedPush.sum_succProb_typedPush_foprf_corruptServer_le_one`:
  ideal-world extraction and hiding bounds in `ucTypedPushSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.sum_correctProb_le_typedPush_advantage`,
  `Cslib.Crypto.Protocols.UC.TypedPush.sum_correctProb_le_typedPush_indistinguishableWithin`:
  concrete typed-push quantitative extraction trade-offs with explicit `ucPullBridgeFuel`
  schedules.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_emulatesWithin_foprf`,
  `Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_emulates_foprf`,
  `Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_emulates_foprf_of_perfectlyCorrect`:
  concrete and asymptotic typed-push plain-model UC OPRF impossibility theorems.

## References

* Original library formalization lifting `Cslib.Crypto.Protocols.UC.OPRF` into
  `Cslib.Crypto.Protocols.UC.TypedPush.ucTypedPushSystem`; no external theorem is claimed.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.OPRF
open scoped NNReal

variable {Param KeyState ClientState BlindedMsg RespMsg : Type}

private theorem toProbQueryBounded {Query : Type} {spec : Query → Type} {α : Type}
    {prog : ProbOracleComp spec α} {n : ℕ} (h : OracleComp.IsQueryBounded prog n) :
    ProbOracleComp.IsQueryBounded prog n :=
  h.of_le fun q => by cases q <;> simp

private theorem dummyAdv_handle_isQueryBounded {N R : Type} (κ : ℕ) (C : Finset (Fin 2))
    (q : N) (s : (dummyAdversary 2 N R κ C).State) :
    ProbOracleComp.IsQueryBounded (((dummyAdversary 2 N R κ C).handle q).run s) 1 := by
  rw [show (1 : ℕ) = 1 + 0 from rfl]
  exact (ProbOracleComp.IsQueryBounded.query q).bind fun r => .pure (r, s) 0

/-- `honestOPRFEnv x kappa z` makes at most `8` total calls. -/
theorem isQueryBounded_honestOPRFEnv (x : List Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (honestOPRFEnv (Param := Param)
      (BlindedMsg := BlindedMsg) (RespMsg := RespMsg) x κ z) 8 := by
  simp only [honestOPRFEnv]
  rw [show (8 : ℕ) = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) from rfl]
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun r₁ => ?_
  rcases r₁ with _ | ((_ | m₁) | _ | _)
  · exact .pure _ _
  · exact .pure _ _
  · refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun r₂ => ?_
    rcases r₂ with _ | (_ | (_ | m₂) | _)
    · exact .pure _ _
    · exact .pure _ _
    · exact .pure _ _
    · refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
        (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun y =>
          (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun ys => ?_
      rcases y with _ | (_ | _) <;> rcases ys with _ | (_ | _) <;> exact .pure _ _
    · exact .pure _ _
  · exact .pure _ _
  · exact .pure _ _

/-- Typed-push honest execution (`C = empty`) equals `scheme.correctGame kappa x` once `fuel`
meets `ucPullBridgeFuel 8 1 = 33`. -/
theorem eval_exec_typedPush_honestOPRFEnv [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (x : List Bool) (κ : ℕ) (z : List Bool) {fuel : ℕ}
    (hfuel : ucPullBridgeFuel 8 1 ≤ fuel) :
    (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) ∅
      (honestOPRFEnv x) κ) z fuel).eval = scheme.correctGame κ x := by
  rw [eval_exec_ucTypedPushSystem _ _ _ _ _ _
    (toProbQueryBounded (isQueryBounded_honestOPRFEnv x κ z))
    (dummyAdv_handle_isQueryBounded κ ∅) hfuel]
  exact eval_exec_honestOPRFEnv scheme x κ z

/-- Typed-push real execution (`C = {1}`) of `corruptClientEnv scheme x` with `dummyAdversary`
equals `scheme.correctGame kappa x` once `fuel >= ucPullBridgeFuel (pB + pF + 5) 1`. -/
theorem eval_exec_typedPush_real_corruptClientEnv [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {x : List Bool} {κ pB pF fuel : ℕ} (z : List Bool)
    (hB : ∀ p, (scheme.blind κ p x).IsQueryBounded pB)
    (hF : ∀ p st r, (scheme.finalize κ p st r).IsQueryBounded pF)
    (hfuel : ucPullBridgeFuel (pB + pF + 5) 1 ≤ fuel) :
    (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {1}
      (corruptClientEnv scheme x) κ) z fuel).eval = scheme.correctGame κ x := by
  rw [eval_exec_ucTypedPushSystem _ _ _ _ _ _
    (toProbQueryBounded (isQueryBounded_corruptClientEnv hB hF z))
    (dummyAdv_handle_isQueryBounded κ {1}) hfuel]
  exact eval_exec_real_corruptClientEnv scheme x κ z

/-- Typed-push real execution (`C = {0}`) of `corruptServerEnv outBits S1 x` with `dummyAdversary`
equals `extractedGame scheme outBits S1 kappa x` once `fuel >= ucPullBridgeFuel (5 * tS + 3) 1`. -/
theorem eval_exec_typedPush_real_corruptServerEnv [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {S₁ : PlainOPRFSim Param BlindedMsg RespMsg}
    {x : List Bool} {κ tS fuel : ℕ} (z : List Bool)
    (hS : (S₁ κ {1}).IsBounded tS)
    (hfuel : ucPullBridgeFuel (5 * tS + 3) 1 ≤ fuel) :
    (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {0}
      (corruptServerEnv outBits S₁ x) κ) z fuel).eval =
      extractedGame scheme outBits S₁ κ x := by
  rw [eval_exec_ucTypedPushSystem _ _ _ _ _ _
    (toProbQueryBounded (isQueryBounded_corruptServerEnv hS x z))
    (dummyAdv_handle_isQueryBounded κ {0}) hfuel]
  exact eval_exec_real_corruptServerEnv scheme outBits S₁ x κ z

/-- Typed-push ideal-world ticket-extraction bound (`C = {1}`) against `foprf` once
`fuel >= ucPullBridgeFuel (pB + pF + 5) tS`. -/
theorem succProb_typedPush_foprf_corruptClient_le
    {scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {S₁ : PlainOPRFSim Param BlindedMsg RespMsg}
    {x : List Bool} {κ pB pF tS fuel : ℕ} (z : List Bool)
    (hB : ∀ p, (scheme.blind κ p x).IsQueryBounded pB)
    (hF : ∀ p st r, (scheme.finalize κ p st r).IsQueryBounded pF)
    (hS : (S₁ κ {1}).IsBounded tS)
    (hfuel : ucPullBridgeFuel (pB + pF + 5) tS ≤ fuel) :
    Game.succProbability
      (exec (ucTypedPushSystem (foprf scheme.gen outBits).toProtocol S₁ {1}
        (corruptClientEnv scheme x) κ) z fuel).eval ≤
      Game.succProbability (extractedGame scheme outBits S₁ κ x) +
        ((2 : ℝ≥0) ^ outBits κ)⁻¹ := by
  rw [eval_exec_ucTypedPushSystem _ _ _ _ _ _
    (toProbQueryBounded (isQueryBounded_corruptClientEnv hB hF z))
    (fun q s => toProbQueryBounded (hS.2 q s)) hfuel]
  exact succProbability_exec_foprf_corruptClientEnv_le scheme outBits S₁ x κ z

/-- Typed-push ideal-world input-hiding identity (`C = {0}`) against `foprf` once
`fuel >= ucPullBridgeFuel (5 * tS1 + 3) tS0`. -/
theorem exec_typedPush_foprf_corruptServerEnv_eq
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {S₁ S₀ : PlainOPRFSim Param BlindedMsg RespMsg}
    {x : List Bool} {κ tS₁ tS₀ fuel : ℕ} (z : List Bool)
    (hS₁ : (S₁ κ {1}).IsBounded tS₁)
    (hS₀ : (S₀ κ {0}).IsBounded tS₀)
    (hfuel : ucPullBridgeFuel (5 * tS₁ + 3) tS₀ ≤ fuel) :
    (exec (ucTypedPushSystem (foprf gen outBits).toProtocol S₀ {0}
      (corruptServerEnv outBits S₁ x) κ) z fuel).eval =
      (idealBlindedExtractDist gen outBits S₁ S₀ κ).bind fun xExt =>
        PMF.pure (decide (xExt = some x)) := by
  rw [eval_exec_ucTypedPushSystem _ _ _ _ _ _
    (toProbQueryBounded (isQueryBounded_corruptServerEnv hS₁ x z))
    (fun q s => toProbQueryBounded (hS₀.2 q s)) hfuel]
  exact exec_foprf_corruptServerEnv_eq gen outBits S₁ S₀ x κ z

/-- Typed-push ideal-world multi-input hiding bound (`C = {0}`) summed over any finite set
`X : Finset (List Bool)` once `fuel >= ucPullBridgeFuel (5 * tS1 + 3) tS0`. -/
theorem sum_succProb_typedPush_foprf_corruptServer_le_one
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {S₁ S₀ : PlainOPRFSim Param BlindedMsg RespMsg}
    (X : Finset (List Bool)) {κ tS₁ tS₀ fuel : ℕ} (z : List Bool)
    (hS₁ : (S₁ κ {1}).IsBounded tS₁)
    (hS₀ : (S₀ κ {0}).IsBounded tS₀)
    (hfuel : ucPullBridgeFuel (5 * tS₁ + 3) tS₀ ≤ fuel) :
    ∑ x ∈ X, Game.succProbability
      (exec (ucTypedPushSystem (foprf gen outBits).toProtocol S₀ {0}
        (corruptServerEnv outBits S₁ x) κ) z fuel).eval ≤ 1 := by
  have heq : ∀ x ∈ X,
      Game.succProbability
        (exec (ucTypedPushSystem (foprf gen outBits).toProtocol S₀ {0}
          (corruptServerEnv outBits S₁ x) κ) z fuel).eval =
      Game.succProbability
        (UC.exec (foprf gen outBits).toProtocol S₀ {0}
          (corruptServerEnv outBits S₁ x) κ z).eval := fun x _ => by
    rw [eval_exec_ucTypedPushSystem _ _ _ _ _ _
      (toProbQueryBounded (isQueryBounded_corruptServerEnv hS₁ x z))
      (fun q s => toProbQueryBounded (hS₀.2 q s)) hfuel]
  rw [Finset.sum_congr rfl heq]
  exact sum_succProbability_exec_foprf_corruptServerEnv_le_one gen outBits S₁ S₀ X κ z

/-- **Typed-Push Quantitative Plain-Model UC OPRF Extraction Trade-Off:** with separate scheduler
step budgets meeting the `ucPullBridgeFuel` thresholds for real/ideal `C = {1}` and `C = {0}`
executions, summed correctness over `X` is bounded by `1 + |X| * 2^(-outBits kappa)` plus the
typed-push distinguishing advantages. -/
theorem sum_correctProb_le_typedPush_advantage [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {S₁ S₀ : PlainOPRFSim Param BlindedMsg RespMsg}
    {X : Finset (List Bool)} {κ pB pF tS₁ tS₀ fuel₁R fuel₁I fuel₀R fuel₀I : ℕ} (z : List Bool)
    (hB : ∀ x ∈ X, ∀ p, (scheme.blind κ p x).IsQueryBounded pB)
    (hF : ∀ p st r, (scheme.finalize κ p st r).IsQueryBounded pF)
    (hS₁ : (S₁ κ {1}).IsBounded tS₁)
    (hS₀ : (S₀ κ {0}).IsBounded tS₀)
    (hf₁R : ucPullBridgeFuel (pB + pF + 5) 1 ≤ fuel₁R)
    (hf₁I : ucPullBridgeFuel (pB + pF + 5) tS₁ ≤ fuel₁I)
    (hf₀R : ucPullBridgeFuel (5 * tS₁ + 3) 1 ≤ fuel₀R)
    (hf₀I : ucPullBridgeFuel (5 * tS₁ + 3) tS₀ ≤ fuel₀I) :
    ∑ x ∈ X, scheme.correctProb κ x ≤
      1 + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ +
      ∑ x ∈ X,
        (Game.advantage
          (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {1}
            (corruptClientEnv scheme x) κ) z fuel₁R).eval
          (exec (ucTypedPushSystem (foprf scheme.gen outBits).toProtocol S₁ {1}
            (corruptClientEnv scheme x) κ) z fuel₁I).eval +
        Game.advantage
          (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {0}
            (corruptServerEnv outBits S₁ x) κ) z fuel₀R).eval
          (exec (ucTypedPushSystem (foprf scheme.gen outBits).toProtocol S₀ {0}
            (corruptServerEnv outBits S₁ x) κ) z fuel₀I).eval) := by
  have hterm : ∀ x ∈ X, scheme.correctProb κ x ≤
      Game.succProbability
        (exec (ucTypedPushSystem (foprf scheme.gen outBits).toProtocol S₀ {0}
          (corruptServerEnv outBits S₁ x) κ) z fuel₀I).eval +
      ((2 : ℝ≥0) ^ outBits κ)⁻¹ +
      (Game.advantage
        (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {1}
          (corruptClientEnv scheme x) κ) z fuel₁R).eval
        (exec (ucTypedPushSystem (foprf scheme.gen outBits).toProtocol S₁ {1}
          (corruptClientEnv scheme x) κ) z fuel₁I).eval +
      Game.advantage
        (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {0}
          (corruptServerEnv outBits S₁ x) κ) z fuel₀R).eval
        (exec (ucTypedPushSystem (foprf scheme.gen outBits).toProtocol S₀ {0}
          (corruptServerEnv outBits S₁ x) κ) z fuel₀I).eval) := fun x hx => by
    have h1 : scheme.correctProb κ x ≤
        Game.succProbability
          (exec (ucTypedPushSystem (foprf scheme.gen outBits).toProtocol S₁ {1}
            (corruptClientEnv scheme x) κ) z fuel₁I).eval +
        Game.advantage
          (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {1}
            (corruptClientEnv scheme x) κ) z fuel₁R).eval
          (exec (ucTypedPushSystem (foprf scheme.gen outBits).toProtocol S₁ {1}
            (corruptClientEnv scheme x) κ) z fuel₁I).eval := by
      rw [PlainOPRFScheme.correctProb,
        ← eval_exec_typedPush_real_corruptClientEnv z (hB x hx) hF hf₁R]
      exact Game.succProbability_le_add_of_advantage_le le_rfl
    have h2 := succProb_typedPush_foprf_corruptClient_le (outBits := outBits)
      z (hB x hx) hF hS₁ hf₁I
    have h3 : Game.succProbability (extractedGame scheme outBits S₁ κ x) ≤
        Game.succProbability
          (exec (ucTypedPushSystem (foprf scheme.gen outBits).toProtocol S₀ {0}
            (corruptServerEnv outBits S₁ x) κ) z fuel₀I).eval +
        Game.advantage
          (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {0}
            (corruptServerEnv outBits S₁ x) κ) z fuel₀R).eval
          (exec (ucTypedPushSystem (foprf scheme.gen outBits).toProtocol S₀ {0}
            (corruptServerEnv outBits S₁ x) κ) z fuel₀I).eval := by
      rw [← eval_exec_typedPush_real_corruptServerEnv z hS₁ hf₀R]
      exact Game.succProbability_le_add_of_advantage_le le_rfl
    rw [← NNReal.coe_le_coe] at h1 h2 h3 ⊢
    push_cast at h1 h2 h3 ⊢
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hhide := sum_succProb_typedPush_foprf_corruptServer_le_one
    scheme.gen outBits X z hS₁ hS₀ hf₀I
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [← NNReal.coe_le_coe] at hsum hhide ⊢
  push_cast at hsum hhide ⊢
  linarith

/-- **Concrete `ucTypedPushGame` `Game.IndistinguishableWithin` Trade-Off:** concrete typed-push
indistinguishability bounds `eps1` (`C = {1}`) and `eps0` (`C = {0}`) yield
`sum_{x in X} scheme.correctProb kappa x <= 1 + |X| * 2^(-outBits kappa) + |X| * eps1 + |X| * eps0`.
-/
theorem sum_correctProb_le_typedPush_indistinguishableWithin
    [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {S₁ S₀ : PlainOPRFSim Param BlindedMsg RespMsg}
    {X : Finset (List Bool)} {κ pB pF tS₁ tS₀ : ℕ} (z : List Bool)
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (hB : ∀ x ∈ X, ∀ p, (scheme.blind κ p x).IsQueryBounded pB)
    (hF : ∀ p st r, (scheme.finalize κ p st r).IsQueryBounded pF)
    (hS₁ : (S₁ κ {1}).IsBounded tS₁) (hS₀ : (S₀ κ {0}).IsBounded tS₀)
    (hf₁R : ucPullBridgeFuel (pB + pF + 5) 1 ≤ fuelR κ z)
    (hf₁I : ucPullBridgeFuel (pB + pF + 5) tS₁ ≤ fuelI κ z)
    (hf₀R : ucPullBridgeFuel (5 * tS₁ + 3) 1 ≤ fuelR κ z)
    (hf₀I : ucPullBridgeFuel (5 * tS₁ + 3) tS₀ ≤ fuelI κ z)
    (h1 : Game.IndistinguishableWithin
      (ucTypedPushGame scheme.toProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (foprf scheme.gen outBits).toProtocol S₁ fuelI)
      (fun κ' q test => test.corrupted = {1} ∧ test.aux = z ∧
        OracleComp.IsQueryBounded (test.env κ' z) q) ε₁)
    (h0 : Game.IndistinguishableWithin
      (ucTypedPushGame scheme.toProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (foprf scheme.gen outBits).toProtocol S₀ fuelI)
      (fun κ' q test => test.corrupted = {0} ∧ test.aux = z ∧
        OracleComp.IsQueryBounded (test.env κ' z) q) ε₀) :
    ∑ x ∈ X, scheme.correctProb κ x ≤
      1 + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ +
      (X.card : ℝ≥0) * ε₁ κ (pB + pF + 5) +
      (X.card : ℝ≥0) * ε₀ κ (5 * tS₁ + 3) := by
  have htr := sum_correctProb_le_typedPush_advantage (outBits := outBits)
    z hB hF hS₁ hS₀ hf₁R hf₁I hf₀R hf₀I
  have hadv : ∑ x ∈ X,
      (Game.advantage
        (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {1}
          (corruptClientEnv scheme x) κ) z (fuelR κ z)).eval
        (exec (ucTypedPushSystem (foprf scheme.gen outBits).toProtocol S₁ {1}
          (corruptClientEnv scheme x) κ) z (fuelI κ z)).eval +
      Game.advantage
        (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {0}
          (corruptServerEnv outBits S₁ x) κ) z (fuelR κ z)).eval
        (exec (ucTypedPushSystem (foprf scheme.gen outBits).toProtocol S₀ {0}
          (corruptServerEnv outBits S₁ x) κ) z (fuelI κ z)).eval) ≤
      (X.card : ℝ≥0) * (ε₁ κ (pB + pF + 5) + ε₀ κ (5 * tS₁ + 3)) := by
    refine (Finset.sum_le_sum fun x hx => add_le_add
      (h1 κ (pB + pF + 5) ⟨{1}, corruptClientEnv scheme x, z⟩
        ⟨rfl, rfl, isQueryBounded_corruptClientEnv (hB x hx) hF z⟩)
      (h0 κ (5 * tS₁ + 3) ⟨{0}, corruptServerEnv outBits S₁ x, z⟩
        ⟨rfl, rfl, isQueryBounded_corruptServerEnv hS₁ x z⟩)).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_add]
  rw [← NNReal.coe_le_coe] at htr hadv ⊢
  push_cast at htr hadv ⊢
  linarith

/-- **Concrete Typed-Push Impossibility:** no simulator with polynomial budget `pS` achieves error
bound `eps` on all sufficiently fueled `ucTypedPushSystem` dummy-adversary executions against
`foprf` whenever `1 + |X| * 2^(-outBits kappa) + |X| * (eps(pB+pF+5) + eps(5*pS+3)) < sum corr`. -/
theorem not_typedPush_emulatesWithin_foprf [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {pB pF pS : Polynomial ℕ}
    (hB : ∀ κ p x, (scheme.blind κ p x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p st r, (scheme.finalize κ p st r).IsQueryBounded (pF.eval κ))
    (X : Finset (List Bool)) (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : 1 + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ +
      (X.card : ℝ≥0) * ε (pB + pF + 5) κ +
      (X.card : ℝ≥0) * ε (5 * pS + 3) κ < ∑ x ∈ X, scheme.correctProb κ x) :
    ¬ ∃ S : PlainOPRFSim Param BlindedMsg RespMsg, S.PolyBounded pS ∧
      ∀ (C : Finset (Fin 2))
        (Z : Environment 2 OPRFInput (OPRFOutput Param)
          (RoutedNetQ 2 OPRFInput (PlainOPRFNetQ BlindedMsg RespMsg))
          (RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∀ (κ' : ℕ) (z : List Bool) {fuelR fuelI : ℕ},
          ucPullBridgeFuel (pZ.eval κ') 1 ≤ fuelR →
          ucPullBridgeFuel (pZ.eval κ') (pS.eval κ') ≤ fuelI →
          Game.advantage
            (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) C Z κ') z fuelR).eval
            (exec (ucTypedPushSystem (foprf scheme.gen outBits).toProtocol S C Z κ') z fuelI).eval ≤
            ε pZ κ' := by
  rintro ⟨S, hS_poly, hadv⟩
  refine not_lt_of_ge ?_ hgap
  let f1R := ucPullBridgeFuel ((pB + pF + 5).eval κ) 1
  let f1I := ucPullBridgeFuel ((pB + pF + 5).eval κ) (pS.eval κ)
  let f0R := ucPullBridgeFuel ((5 * pS + 3).eval κ) 1
  let f0I := ucPullBridgeFuel ((5 * pS + 3).eval κ) (pS.eval κ)
  have hf1R : ucPullBridgeFuel (pB.eval κ + pF.eval κ + 5) 1 ≤ f1R := by
    simp only [f1R, Polynomial.eval_add, Polynomial.eval_ofNat, le_rfl]
  have hf1I : ucPullBridgeFuel (pB.eval κ + pF.eval κ + 5) (pS.eval κ) ≤ f1I := by
    simp only [f1I, Polynomial.eval_add, Polynomial.eval_ofNat, le_rfl]
  have hf0R : ucPullBridgeFuel (5 * pS.eval κ + 3) 1 ≤ f0R := by
    simp only [f0R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, le_rfl]
  have hf0I : ucPullBridgeFuel (5 * pS.eval κ + 3) (pS.eval κ) ≤ f0I := by
    simp only [f0I, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, le_rfl]
  have htr := sum_correctProb_le_typedPush_advantage (outBits := outBits) (X := X)
    (S₁ := S) (S₀ := S) []
    (fun x _ p => hB κ p x) (hF κ) (hS_poly κ {1}) (hS_poly κ {0}) hf1R hf1I hf0R hf0I
  have hsum : ∑ x ∈ X,
      (Game.advantage
        (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {1}
          (corruptClientEnv scheme x) κ) [] f1R).eval
        (exec (ucTypedPushSystem (foprf scheme.gen outBits).toProtocol S {1}
          (corruptClientEnv scheme x) κ) [] f1I).eval +
      Game.advantage
        (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {0}
          (corruptServerEnv outBits S x) κ) [] f0R).eval
        (exec (ucTypedPushSystem (foprf scheme.gen outBits).toProtocol S {0}
          (corruptServerEnv outBits S x) κ) [] f0I).eval) ≤
      (X.card : ℝ≥0) * (ε (pB + pF + 5) κ + ε (5 * pS + 3) κ) := by
    refine (Finset.sum_le_sum fun x _ => add_le_add
      (hadv {1} _ _ (corruptClientEnv_polyBounded hB hF x) κ [] le_rfl le_rfl)
      (hadv {0} _ _ (corruptServerEnv_polyBounded (fun κ' => hS_poly κ' {1}) x) κ []
        le_rfl le_rfl)).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_add]
  rw [← NNReal.coe_le_coe] at htr hsum ⊢
  push_cast at htr hsum ⊢
  linarith

/-- **Asymptotic Typed-Push Plain-Model UC OPRF Impossibility:** no polynomial-call-bounded
simulator achieves negligible advantage over `ucTypedPushSystem` dummy-adversary executions at
sufficient `ucPullBridgeFuel` step budgets when correctness over `X` eventually exceeds
`1 + c + |X| * 2^(-outBits kappa)` for some `c > 0`. -/
theorem not_typedPush_emulates_foprf [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {pB pF : Polynomial ℕ}
    (hB : ∀ κ p x, (scheme.blind κ p x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p st r, (scheme.finalize κ p st r).IsQueryBounded (pF.eval κ))
    (X : Finset (List Bool)) {c : ℝ≥0} (hc : 0 < c)
    (hcorr : ∀ᶠ κ in Filter.atTop,
      1 + c + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ ≤ ∑ x ∈ X, scheme.correctProb κ x) :
    ¬ ∃ (S : PlainOPRFSim Param BlindedMsg RespMsg) (pS : Polynomial ℕ), S.PolyBounded pS ∧
      ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
        ∀ (C : Finset (Fin 2))
          (Z : Environment 2 OPRFInput (OPRFOutput Param)
            (RoutedNetQ 2 OPRFInput (PlainOPRFNetQ BlindedMsg RespMsg))
            (RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg))),
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuelR fuelI : ℕ},
            ucPullBridgeFuel (pZ.eval κ) 1 ≤ fuelR →
            ucPullBridgeFuel (pZ.eval κ) (pS.eval κ) ≤ fuelI →
            Game.advantage
              (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) C Z κ)
                z fuelR).eval
              (exec (ucTypedPushSystem (foprf scheme.gen outBits).toProtocol S C Z κ)
                z fuelI).eval ≤ ν κ := by
  rintro ⟨S, pS, hS_poly, hsim⟩
  obtain ⟨ε₁, hε₁_neg, hε₁⟩ := hsim (pB + pF + 5)
  obtain ⟨ε₀, hε₀_neg, hε₀⟩ := hsim (5 * pS + 3)
  have ht : Filter.Tendsto (fun κ => (X.card : ℝ≥0) * (ε₁ κ + ε₀ κ)) Filter.atTop (nhds 0) := by
    simpa using ((hε₁_neg.add hε₀_neg).const_mul (X.card : ℝ≥0)) 0
  obtain ⟨κ, hκ_corr, hκ_lt⟩ := (hcorr.and (ht.eventually_lt_const hc)).exists
  let f1R := ucPullBridgeFuel ((pB + pF + 5).eval κ) 1
  let f1I := ucPullBridgeFuel ((pB + pF + 5).eval κ) (pS.eval κ)
  let f0R := ucPullBridgeFuel ((5 * pS + 3).eval κ) 1
  let f0I := ucPullBridgeFuel ((5 * pS + 3).eval κ) (pS.eval κ)
  have hf1R : ucPullBridgeFuel (pB.eval κ + pF.eval κ + 5) 1 ≤ f1R := by
    simp only [f1R, Polynomial.eval_add, Polynomial.eval_ofNat, le_rfl]
  have hf1I : ucPullBridgeFuel (pB.eval κ + pF.eval κ + 5) (pS.eval κ) ≤ f1I := by
    simp only [f1I, Polynomial.eval_add, Polynomial.eval_ofNat, le_rfl]
  have hf0R : ucPullBridgeFuel (5 * pS.eval κ + 3) 1 ≤ f0R := by
    simp only [f0R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, le_rfl]
  have hf0I : ucPullBridgeFuel (5 * pS.eval κ + 3) (pS.eval κ) ≤ f0I := by
    simp only [f0I, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, le_rfl]
  have htr := sum_correctProb_le_typedPush_advantage (outBits := outBits) (X := X)
    (S₁ := S) (S₀ := S) []
    (fun x _ p => hB κ p x) (hF κ) (hS_poly κ {1}) (hS_poly κ {0}) hf1R hf1I hf0R hf0I
  have hsum : ∑ x ∈ X,
      (Game.advantage
        (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {1}
          (corruptClientEnv scheme x) κ) [] f1R).eval
        (exec (ucTypedPushSystem (foprf scheme.gen outBits).toProtocol S {1}
          (corruptClientEnv scheme x) κ) [] f1I).eval +
      Game.advantage
        (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {0}
          (corruptServerEnv outBits S x) κ) [] f0R).eval
        (exec (ucTypedPushSystem (foprf scheme.gen outBits).toProtocol S {0}
          (corruptServerEnv outBits S x) κ) [] f0I).eval) ≤
      (X.card : ℝ≥0) * (ε₁ κ + ε₀ κ) := by
    refine (Finset.sum_le_sum fun x _ => add_le_add
      (hε₁ {1} _ (corruptClientEnv_polyBounded hB hF x) κ [] le_rfl le_rfl)
      (hε₀ {0} _ (corruptServerEnv_polyBounded (fun κ' => hS_poly κ' {1}) x) κ []
        le_rfl le_rfl)).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_add]
  rw [← NNReal.coe_le_coe] at hκ_corr htr hsum
  rw [← NNReal.coe_lt_coe] at hκ_lt
  push_cast at hκ_corr htr hsum hκ_lt
  linarith

/-- **Typed-Push Impossibility for Perfectly Correct Schemes:** when `1 <= outBits kappa`
eventually, no perfectly correct two-message plain-model OPRF scheme with polynomial `blind` and
`finalize` call budgets admits a polynomial-call-bounded simulator over sufficiently fueled
`ucTypedPushSystem` dummy-adversary executions (witnessed by `{[], [false], [true]}`). -/
theorem not_typedPush_emulates_foprf_of_perfectlyCorrect
    [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {pB pF : Polynomial ℕ}
    (hB : ∀ κ p x, (scheme.blind κ p x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p st r, (scheme.finalize κ p st r).IsQueryBounded (pF.eval κ))
    (hout : ∀ᶠ κ in Filter.atTop, 1 ≤ outBits κ)
    (hcorr : scheme.PerfectlyCorrect) :
    ¬ ∃ (S : PlainOPRFSim Param BlindedMsg RespMsg) (pS : Polynomial ℕ), S.PolyBounded pS ∧
      ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
        ∀ (C : Finset (Fin 2))
          (Z : Environment 2 OPRFInput (OPRFOutput Param)
            (RoutedNetQ 2 OPRFInput (PlainOPRFNetQ BlindedMsg RespMsg))
            (RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg))),
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuelR fuelI : ℕ},
            ucPullBridgeFuel (pZ.eval κ) 1 ≤ fuelR →
            ucPullBridgeFuel (pZ.eval κ) (pS.eval κ) ≤ fuelI →
            Game.advantage
              (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) C Z κ)
                z fuelR).eval
              (exec (ucTypedPushSystem (foprf scheme.gen outBits).toProtocol S C Z κ)
                z fuelI).eval ≤ ν κ := by
  let X : Finset (List Bool) := {[], [false], [true]}
  have hcard : X.card = 3 := by decide
  refine not_typedPush_emulates_foprf hB hF X (c := (1 : ℝ≥0) / 2) (by norm_num) ?_
  filter_upwards [hout] with κ hκ
  have hsum : ∑ x ∈ X, scheme.correctProb κ x = 3 := by
    calc ∑ x ∈ X, scheme.correctProb κ x = ∑ _x ∈ X, (1 : ℝ≥0) :=
          Finset.sum_congr rfl fun x _ => hcorr κ x
      _ = 3 := by simp [hcard]
  have hpow : (2 : ℝ≥0) ≤ (2 : ℝ≥0) ^ outBits κ := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hκ
  have hinv : ((2 : ℝ≥0) ^ outBits κ)⁻¹ ≤ (2 : ℝ≥0)⁻¹ := inv_anti₀ (by norm_num) hpow
  rw [hsum, hcard]
  rw [← NNReal.coe_le_coe] at hinv ⊢
  push_cast at hinv ⊢
  linarith

/-! ### Closed non-vacuous witnesses -/

private def pushTrivialPlainOPRF : PlainOPRFScheme Unit ℕ (List Bool) (List Bool) ℕ where
  gen _ := pure ()
  keygen _ _ := pure 0
  serverEval _ _ k x := pure (k + x.length)
  blind _ _ x := pure (x, x)
  serverResp _ _ k m := pure (k + m.length)
  finalize _ _ _ r := pure (some r)

private example (x : List Bool) (κ : ℕ) (z : List Bool) :
    (exec (ucTypedPushSystem pushTrivialPlainOPRF.toProtocol (dummyAdversary 2 _ _) ∅
      (honestOPRFEnv x) κ) z 33).eval = PMF.pure true := by
  rw [eval_exec_typedPush_honestOPRFEnv pushTrivialPlainOPRF x κ z (by decide)]
  simp [PlainOPRFScheme.correctGame, pushTrivialPlainOPRF]

private example :
    ¬ ∃ (S : PlainOPRFSim Unit (List Bool) ℕ) (pS : Polynomial ℕ), S.PolyBounded pS ∧
      ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
        ∀ (C : Finset (Fin 2))
          (Z : Environment 2 OPRFInput (OPRFOutput Unit)
            (RoutedNetQ 2 OPRFInput (PlainOPRFNetQ (List Bool) ℕ))
            (RoutedNetR (OPRFOutput Unit) (PlainOPRFNetR (List Bool) ℕ))),
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuelR fuelI : ℕ},
            ucPullBridgeFuel (pZ.eval κ) 1 ≤ fuelR →
            ucPullBridgeFuel (pZ.eval κ) (pS.eval κ) ≤ fuelI →
            Game.advantage
              (exec (ucTypedPushSystem pushTrivialPlainOPRF.toProtocol
                (dummyAdversary 2 _ _) C Z κ) z fuelR).eval
              (exec (ucTypedPushSystem (foprf pushTrivialPlainOPRF.gen (fun _ => 1)).toProtocol
                S C Z κ) z fuelI).eval ≤ ν κ :=
  not_typedPush_emulates_foprf_of_perfectlyCorrect (pB := 0) (pF := 0)
    (fun _ _ _ => by rw [Polynomial.eval_zero]; exact .pure _ 0)
    (fun _ _ _ _ => by rw [Polynomial.eval_zero]; exact .pure _ 0)
    (Filter.Eventually.of_forall fun _ => le_rfl)
    fun _ _ => by
      simp [PlainOPRFScheme.correctProb, PlainOPRFScheme.correctGame, pushTrivialPlainOPRF,
        Game.succProbability_pure_true]

end Cslib.Crypto.Protocols.UC.TypedPush
