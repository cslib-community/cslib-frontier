/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.POPRF
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Typed-Push (`UC.TypedPush`) Plain-Model UC POPRF Impossibility and Trade-Off

This module lifts the plain-model UC POPRF execution identities, ideal bounds, summed straight-line
extraction trade-offs, and dummy-adversary emulation impossibility theorems from
`CslibFrontier.Crypto.Protocols.UC.Impossibility.POPRF` into the statically typed three-role
single-token push runtime `ucTypedPushSystem`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`, `PullBridgeConcrete.lean`,
`Concrete.lean`).

Every execution identity and trade-off holds at explicit scheduler step budgets meeting
`ucPullBridgeFuel bZ tA = 2 * bZ * (tA + 1) + 1`, with separate fuel schedules permitted in the
trade-offs for real and ideal executions and for corrupted-client (`C = {1}`) and corrupted-server
(`C = {0}`) tests. The impossibility theorems refute even a single shared fuel schedule
`ucPullBridgeFuel (pZ.eval kappa) (max 1 (pS.eval kappa)) <= fuel` (matching
`PullBridge.typedPush_of_emulates`), and in the asymptotic impossibility theorems each `(C, Z)`
pair may have its own negligible error function `nu`.

## Scope and model boundaries

- Results cover embedded pull-model components (`ucEnvComp`, `ucAdvComp`, `ucProtoComp`) running
  inside `ucTypedPushSystem`, not arbitrary native push adversaries or environments.
- Protocols are two-message plain-model schemes (`PlainPOPRFScheme`, private-coin algorithms, no
  programmable random oracle, programmable CRS, or simulator trapdoor in `gen`), in the statistical
  call-bounded model with static corruptions.
- Single-input `correctProb_le_ideal_add_advantage` and general-adversary `Realizes` impossibility
  statements live in the pull model (`CslibFrontier.Crypto.Protocols.UC.Impossibility.POPRF`).

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_typedPush_honestPOPRFEnv`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_typedPush_real_poprfCorruptClientEnv`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_typedPush_real_poprfCorruptServerEnv`,
  `Cslib.Crypto.Protocols.UC.TypedPush.exec_typedPush_fpoprf_corruptServerEnv_eq`: exact typed-push
  execution identities at `ucPullBridgeFuel` step budgets.
* `Cslib.Crypto.Protocols.UC.TypedPush.succProb_typedPush_fpoprf_corruptClient_le`,
  `Cslib.Crypto.Protocols.UC.TypedPush.sum_succProb_typedPush_fpoprf_corruptServer_le_one`:
  ideal-world extraction and hiding bounds in `ucTypedPushSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.sum_poprfCorrectProb_le_typedPush_advantage`,
  `Cslib.Crypto.Protocols.UC.TypedPush.sum_poprfCorrectProb_le_typedPush_indistinguishableWithin`:
  concrete typed-push quantitative extraction trade-offs with explicit `ucPullBridgeFuel`
  schedules.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_emulatesWithin_fpoprf`,
  `Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_emulates_fpoprf`,
  `Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_emulates_fpoprf_of_perfectlyCorrect`:
  concrete and asymptotic typed-push plain-model UC POPRF dummy-adversary impossibility theorems.

## References

* Original library formalization lifting `Cslib.Crypto.Protocols.UC.POPRF` into
  `Cslib.Crypto.Protocols.UC.TypedPush.ucTypedPushSystem`; no external theorem is claimed.
-/

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.POPRF
open scoped NNReal

variable {Param KeyState ClientState BlindedMsg RespMsg : Type}

private theorem probQueryBounded_corruptClientEnv
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (info x : List Bool) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (corruptClientEnv scheme info x κ z) 7 := by
  simp only [corruptClientEnv, queryParty, queryAdv]
  refine ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun
    | none | some (.publicKey _) | some (.value _) => .pure _ 6
    | some (.params _) =>
      ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
            ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun
              | none | some (.params _) | some (.value _) => .pure _ 3
              | some (.publicKey _) =>
                ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
                  ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun
                    | .inr (.responseMsg (some _)) =>
                      ProbOracleComp.isCostBounded_sample_bind fun
                        | some _ =>
                          ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun
                            | some (.value _) | none | some (.params _) | some (.publicKey _) =>
                              .pure _ 0
                        | none => .pure _ 1
                    | .inl _ | .inr (.pubKey _) | .inr (.blindedMsg _)
                    | .inr (.responseMsg none) | .inr .ack => .pure _ 1

private theorem probQueryBounded_corruptServerEnv
    (outBits : ℕ → ℕ) (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (info x : List Bool) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (corruptServerEnv outBits S₁ info x κ z) 3 := by
  simp only [corruptServerEnv, queryParty, queryAdv]
  refine ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun
    | none | some (.publicKey _) | some (.value _) => .pure _ 2
    | some (.params _) =>
      ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
        ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun
          | .inr (.blindedMsg (some _)) =>
            ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
          | .inl _ | .inr (.pubKey _) | .inr (.blindedMsg none)
          | .inr (.responseMsg _) | .inr .ack => .pure _ 0

/-- The honest-environment, corrupted-client, and corrupted-server dummy-adversary fuel
thresholds are `37`, `29`, and `13`. -/
private example :
    ucPullBridgeFuel 9 1 = 37 ∧ ucPullBridgeFuel 7 1 = 29 ∧ ucPullBridgeFuel 3 1 = 13 :=
  ⟨rfl, rfl, rfl⟩

/-- Typed-push honest execution (`C = empty`) equals `scheme.correctGame kappa info x` once `fuel`
meets `ucPullBridgeFuel 9 1 = 37`. -/
public theorem eval_exec_typedPush_honestPOPRFEnv [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (info x : List Bool) (κ : ℕ) (z : List Bool) {fuel : ℕ}
    (hfuel : ucPullBridgeFuel 9 1 ≤ fuel) :
    (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) ∅
      (honestPOPRFEnv info x) κ) z fuel).eval = scheme.correctGame κ info x := by
  rw [eval_exec_ucTypedPushSystem _ (dummyAdversary 2 _ _) _ _ _ _
    ((isQueryBounded_honestPOPRFEnv info x κ z).of_le fun q => by cases q <;> simp)
    (Machine.isExtQueryBounded_id _) hfuel]
  exact eval_exec_honestPOPRFEnv scheme info x κ z

/-- Typed-push real execution (`C = {1}`) of `corruptClientEnv scheme info x` with
`dummyAdversary` equals `scheme.correctGame kappa info x` once
`fuel >= ucPullBridgeFuel 7 1 = 29`. -/
public theorem eval_exec_typedPush_real_poprfCorruptClientEnv [DecidableEq BlindedMsg]
    [DecidableEq RespMsg]
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {info x : List Bool} {κ fuel : ℕ} (z : List Bool)
    (hfuel : ucPullBridgeFuel 7 1 ≤ fuel) :
    (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {1}
      (corruptClientEnv scheme info x) κ) z fuel).eval = scheme.correctGame κ info x := by
  rw [eval_exec_ucTypedPushSystem _ (dummyAdversary 2 _ _) _ _ _ _
    (probQueryBounded_corruptClientEnv scheme info x κ z)
    (Machine.isExtQueryBounded_id _) hfuel]
  exact eval_exec_real_corruptClientEnv scheme info x κ z

/-- Typed-push real execution (`C = {0}`) of `corruptServerEnv outBits S1 info x` with
`dummyAdversary` equals `extractedGame scheme outBits S1 kappa info x` once
`fuel >= ucPullBridgeFuel 3 1 = 13`. -/
public theorem eval_exec_typedPush_real_poprfCorruptServerEnv [DecidableEq BlindedMsg]
    [DecidableEq RespMsg]
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {S₁ : PlainPOPRFSim Param BlindedMsg RespMsg}
    {info x : List Bool} {κ fuel : ℕ} (z : List Bool)
    (hfuel : ucPullBridgeFuel 3 1 ≤ fuel) :
    (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {0}
      (corruptServerEnv outBits S₁ info x) κ) z fuel).eval =
      extractedGame scheme outBits S₁ κ info x := by
  rw [eval_exec_ucTypedPushSystem _ (dummyAdversary 2 _ _) _ _ _ _
    (probQueryBounded_corruptServerEnv outBits S₁ info x κ z)
    (Machine.isExtQueryBounded_id _) hfuel]
  exact eval_exec_real_corruptServerEnv scheme outBits S₁ info x κ z

/-- Typed-push ideal-world ticket-extraction bound (`C = {1}`) against `fpoprf` once
`fuel >= ucPullBridgeFuel 7 tS`. -/
public theorem succProb_typedPush_fpoprf_corruptClient_le
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {S₁ : PlainPOPRFSim Param BlindedMsg RespMsg}
    {info x : List Bool} {κ tS fuel : ℕ} (z : List Bool)
    (hS : (S₁ κ {1}).IsExtQueryBounded tS)
    (hfuel : ucPullBridgeFuel 7 tS ≤ fuel) :
    Game.succProbability
      (exec (ucTypedPushSystem (fpoprf scheme.gen outBits).toProtocol S₁ {1}
        (corruptClientEnv scheme info x) κ) z fuel).eval ≤
      Game.succProbability (extractedGame scheme outBits S₁ κ info x) +
        ((2 : ℝ≥0) ^ outBits κ)⁻¹ := by
  rw [eval_exec_ucTypedPushSystem _ _ _ _ _ _
    (probQueryBounded_corruptClientEnv scheme info x κ z) hS hfuel]
  exact succProbability_exec_fpoprf_corruptClientEnv_le scheme outBits S₁ info x κ z

/-- Typed-push ideal-world input-hiding identity (`C = {0}`) against `fpoprf` once
`fuel >= ucPullBridgeFuel 3 tS0`. -/
public theorem exec_typedPush_fpoprf_corruptServerEnv_eq
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {S₁ S₀ : PlainPOPRFSim Param BlindedMsg RespMsg}
    {info x : List Bool} {κ tS₀ fuel : ℕ} (z : List Bool)
    (hS₀ : (S₀ κ {0}).IsExtQueryBounded tS₀)
    (hfuel : ucPullBridgeFuel 3 tS₀ ≤ fuel) :
    (exec (ucTypedPushSystem (fpoprf gen outBits).toProtocol S₀ {0}
      (corruptServerEnv outBits S₁ info x) κ) z fuel).eval =
      (idealBlindedExtractDist gen outBits S₁ S₀ κ info).bind fun xExt =>
        PMF.pure (decide (xExt = some x)) := by
  rw [eval_exec_ucTypedPushSystem _ _ _ _ _ _
    (probQueryBounded_corruptServerEnv outBits S₁ info x κ z) hS₀ hfuel]
  exact exec_fpoprf_corruptServerEnv_eq gen outBits S₁ S₀ info x κ z

/-- Typed-push ideal-world multi-input hiding bound (`C = {0}`) summed over any finite set
`X : Finset (List Bool)` once `fuel >= ucPullBridgeFuel 3 tS0`. -/
public theorem sum_succProb_typedPush_fpoprf_corruptServer_le_one
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {S₁ S₀ : PlainPOPRFSim Param BlindedMsg RespMsg}
    (info : List Bool) (X : Finset (List Bool)) {κ tS₀ fuel : ℕ} (z : List Bool)
    (hS₀ : (S₀ κ {0}).IsExtQueryBounded tS₀)
    (hfuel : ucPullBridgeFuel 3 tS₀ ≤ fuel) :
    ∑ x ∈ X, Game.succProbability
      (exec (ucTypedPushSystem (fpoprf gen outBits).toProtocol S₀ {0}
        (corruptServerEnv outBits S₁ info x) κ) z fuel).eval ≤ 1 := by
  have heq : ∀ x ∈ X,
      Game.succProbability
        (exec (ucTypedPushSystem (fpoprf gen outBits).toProtocol S₀ {0}
          (corruptServerEnv outBits S₁ info x) κ) z fuel).eval =
      Game.succProbability
        (UC.exec (fpoprf gen outBits).toProtocol S₀ {0}
          (corruptServerEnv outBits S₁ info x) κ z).eval := fun x _ => by
    rw [eval_exec_ucTypedPushSystem _ _ _ _ _ _
      (probQueryBounded_corruptServerEnv outBits S₁ info x κ z) hS₀ hfuel]
  rw [Finset.sum_congr rfl heq]
  exact sum_succProbability_exec_fpoprf_corruptServerEnv_le_one gen outBits S₁ S₀ info X κ z

/-- **Typed-Push Quantitative Plain-Model UC POPRF Extraction Trade-Off:** with separate scheduler
step budgets meeting the external-query `ucPullBridgeFuel` thresholds (`7` for `C = {1}` and `3`
for `C = {0}`), summed correctness over `X` (at fixed `info`) is bounded by
`1 + |X| * 2^(-outBits kappa)` plus the typed-push distinguishing advantages. -/
public theorem sum_poprfCorrectProb_le_typedPush_advantage [DecidableEq BlindedMsg]
    [DecidableEq RespMsg]
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {S₁ S₀ : PlainPOPRFSim Param BlindedMsg RespMsg}
    {info : List Bool} {X : Finset (List Bool)}
    {κ tS₁ tS₀ fuel₁R fuel₁I fuel₀R fuel₀I : ℕ} (z : List Bool)
    (hS₁ : (S₁ κ {1}).IsExtQueryBounded tS₁)
    (hS₀ : (S₀ κ {0}).IsExtQueryBounded tS₀)
    (hf₁R : ucPullBridgeFuel 7 1 ≤ fuel₁R)
    (hf₁I : ucPullBridgeFuel 7 tS₁ ≤ fuel₁I)
    (hf₀R : ucPullBridgeFuel 3 1 ≤ fuel₀R)
    (hf₀I : ucPullBridgeFuel 3 tS₀ ≤ fuel₀I) :
    ∑ x ∈ X, scheme.correctProb κ info x ≤
      1 + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ +
      ∑ x ∈ X,
        (Game.advantage
          (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {1}
            (corruptClientEnv scheme info x) κ) z fuel₁R).eval
          (exec (ucTypedPushSystem (fpoprf scheme.gen outBits).toProtocol S₁ {1}
            (corruptClientEnv scheme info x) κ) z fuel₁I).eval +
        Game.advantage
          (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {0}
            (corruptServerEnv outBits S₁ info x) κ) z fuel₀R).eval
          (exec (ucTypedPushSystem (fpoprf scheme.gen outBits).toProtocol S₀ {0}
            (corruptServerEnv outBits S₁ info x) κ) z fuel₀I).eval) := by
  have heq : ∀ x ∈ X,
      (Game.advantage
        (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {1}
          (corruptClientEnv scheme info x) κ) z fuel₁R).eval
        (exec (ucTypedPushSystem (fpoprf scheme.gen outBits).toProtocol S₁ {1}
          (corruptClientEnv scheme info x) κ) z fuel₁I).eval +
      Game.advantage
        (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {0}
          (corruptServerEnv outBits S₁ info x) κ) z fuel₀R).eval
        (exec (ucTypedPushSystem (fpoprf scheme.gen outBits).toProtocol S₀ {0}
          (corruptServerEnv outBits S₁ info x) κ) z fuel₀I).eval) =
      (UC.advantage scheme.toProtocol (fpoprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S₁ {1} (corruptClientEnv scheme info x) κ z +
      UC.advantage scheme.toProtocol (fpoprf scheme.gen outBits).toProtocol
        (dummyAdversary 2 _ _) S₀ {0} (corruptServerEnv outBits S₁ info x) κ z) := fun x _ => by
    rw [eval_exec_ucTypedPushSystem _ (dummyAdversary 2 _ _) _ _ _ _
        (probQueryBounded_corruptClientEnv scheme info x κ z)
        (Machine.isExtQueryBounded_id _) hf₁R,
      eval_exec_ucTypedPushSystem _ _ _ _ _ _
        (probQueryBounded_corruptClientEnv scheme info x κ z) hS₁ hf₁I,
      eval_exec_ucTypedPushSystem _ (dummyAdversary 2 _ _) _ _ _ _
        (probQueryBounded_corruptServerEnv outBits S₁ info x κ z)
        (Machine.isExtQueryBounded_id _) hf₀R,
      eval_exec_ucTypedPushSystem _ _ _ _ _ _
        (probQueryBounded_corruptServerEnv outBits S₁ info x κ z) hS₀ hf₀I]
    rfl
  rw [Finset.sum_congr rfl heq]
  exact sum_correctProb_le_one_add_advantage scheme outBits S₁ S₀ info X κ z

/-- **Concrete `ucTypedPushGame` `Game.IndistinguishableWithin` Trade-Off:** concrete typed-push
indistinguishability bounds `eps1` (`C = {1}`) and `eps0` (`C = {0}`) at external-query fuel
thresholds `7`/`3` yield `sum_{x in X} scheme.correctProb kappa info x <= 1 + |X| * 2^(-outBits
kappa) + |X| * eps1 + |X| * eps0`. -/
public theorem sum_poprfCorrectProb_le_typedPush_indistinguishableWithin
    [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {S₁ S₀ : PlainPOPRFSim Param BlindedMsg RespMsg}
    {info : List Bool} {X : Finset (List Bool)} {κ pB pF tS₁ tS₀ : ℕ} (z : List Bool)
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (hB : ∀ x ∈ X, ∀ p, (scheme.blind κ p info x).IsQueryBounded pB)
    (hF : ∀ p pk st r, (scheme.finalize κ p pk st r).IsQueryBounded pF)
    (hS₁ : (S₁ κ {1}).IsBounded tS₁) (hS₀ : (S₀ κ {0}).IsExtQueryBounded tS₀)
    (hf₁R : ucPullBridgeFuel 7 1 ≤ fuelR κ z)
    (hf₁I : ucPullBridgeFuel 7 tS₁ ≤ fuelI κ z)
    (hf₀I : ucPullBridgeFuel 3 tS₀ ≤ fuelI κ z)
    (h1 : Game.IndistinguishableWithin
      (ucTypedPushGame scheme.toProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fpoprf scheme.gen outBits).toProtocol S₁ fuelI)
      (fun κ' q test => test.corrupted = {1} ∧ test.aux = z ∧
        OracleComp.IsQueryBounded (test.env κ' z) q) ε₁)
    (h0 : Game.IndistinguishableWithin
      (ucTypedPushGame scheme.toProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fpoprf scheme.gen outBits).toProtocol S₀ fuelI)
      (fun κ' q test => test.corrupted = {0} ∧ test.aux = z ∧
        OracleComp.IsQueryBounded (test.env κ' z) q) ε₀) :
    ∑ x ∈ X, scheme.correctProb κ info x ≤
      1 + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ +
      (X.card : ℝ≥0) * ε₁ κ (pB + pF + 7) +
      (X.card : ℝ≥0) * ε₀ κ (7 * tS₁ + 3) := by
  have htr := sum_poprfCorrectProb_le_typedPush_advantage
    (scheme := scheme) (outBits := outBits) (info := info) (X := X)
    z hS₁.isExtQueryBounded hS₀ hf₁R hf₁I
    ((ucPullBridgeFuel_mono (by decide) le_rfl).trans hf₁R) hf₀I
  have hadv : ∑ x ∈ X,
      (Game.advantage
        (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {1}
          (corruptClientEnv scheme info x) κ) z (fuelR κ z)).eval
        (exec (ucTypedPushSystem (fpoprf scheme.gen outBits).toProtocol S₁ {1}
          (corruptClientEnv scheme info x) κ) z (fuelI κ z)).eval +
      Game.advantage
        (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {0}
          (corruptServerEnv outBits S₁ info x) κ) z (fuelR κ z)).eval
        (exec (ucTypedPushSystem (fpoprf scheme.gen outBits).toProtocol S₀ {0}
          (corruptServerEnv outBits S₁ info x) κ) z (fuelI κ z)).eval) ≤
      (X.card : ℝ≥0) * (ε₁ κ (pB + pF + 7) + ε₀ κ (7 * tS₁ + 3)) := by
    refine (Finset.sum_le_sum fun x hx => add_le_add
      (h1 κ (pB + pF + 7) ⟨{1}, corruptClientEnv scheme info x, z⟩
        ⟨rfl, rfl, isQueryBounded_corruptClientEnv (hB x hx) hF z⟩)
      (h0 κ (7 * tS₁ + 3) ⟨{0}, corruptServerEnv outBits S₁ info x, z⟩
        ⟨rfl, rfl, isQueryBounded_corruptServerEnv hS₁ info x z⟩)).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_add]
  rw [← NNReal.coe_le_coe] at htr hadv ⊢
  push_cast at htr hadv ⊢
  linarith

private theorem sum_poprfCorrectProb_le_of_typedPush_adv [DecidableEq BlindedMsg]
    [DecidableEq RespMsg]
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {pB pF pS : Polynomial ℕ}
    (info : List Bool) (X : Finset (List Bool)) (κ : ℕ)
    {S : PlainPOPRFSim Param BlindedMsg RespMsg} (hS_poly : S.PolyBounded pS)
    {e₁ e₀ : List Bool → ℝ≥0}
    (h1 : ∀ x ∈ X, Game.advantage
      (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {1}
        (corruptClientEnv scheme info x) κ) []
        (ucPullBridgeFuel ((pB + pF + 7).eval κ) (max 1 (pS.eval κ)))).eval
      (exec (ucTypedPushSystem (fpoprf scheme.gen outBits).toProtocol S {1}
        (corruptClientEnv scheme info x) κ) []
        (ucPullBridgeFuel ((pB + pF + 7).eval κ) (max 1 (pS.eval κ)))).eval ≤ e₁ x)
    (h0 : ∀ x ∈ X, Game.advantage
      (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {0}
        (corruptServerEnv outBits S info x) κ) []
        (ucPullBridgeFuel ((7 * pS + 3).eval κ) (max 1 (pS.eval κ)))).eval
      (exec (ucTypedPushSystem (fpoprf scheme.gen outBits).toProtocol S {0}
        (corruptServerEnv outBits S info x) κ) []
        (ucPullBridgeFuel ((7 * pS + 3).eval κ) (max 1 (pS.eval κ)))).eval ≤ e₀ x) :
    ∑ x ∈ X, scheme.correctProb κ info x ≤
      1 + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ + ∑ x ∈ X, (e₁ x + e₀ x) := by
  have hev1 : (pB + pF + 7).eval κ = pB.eval κ + pF.eval κ + 7 := by
    simp only [Polynomial.eval_add, Polynomial.eval_ofNat]
  have hev0 : (7 * pS + 3).eval κ = 7 * pS.eval κ + 3 := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
  let f₁ := ucPullBridgeFuel ((pB + pF + 7).eval κ) (max 1 (pS.eval κ))
  let f₀ := ucPullBridgeFuel ((7 * pS + 3).eval κ) (max 1 (pS.eval κ))
  have htr := sum_poprfCorrectProb_le_typedPush_advantage
    (scheme := scheme) (outBits := outBits) (info := info) (X := X)
    (S₁ := S) (S₀ := S) (fuel₁R := f₁) (fuel₁I := f₁) (fuel₀R := f₀) (fuel₀I := f₀)
    [] (hS_poly κ {1}).isExtQueryBounded (hS_poly κ {0}).isExtQueryBounded
    (ucPullBridgeFuel_mono (hev1 ▸ Nat.le_add_left 7 _) (le_max_left _ _))
    (ucPullBridgeFuel_mono (hev1 ▸ Nat.le_add_left 7 _) (le_max_right _ _))
    (ucPullBridgeFuel_mono (hev0 ▸ Nat.le_add_left 3 _) (le_max_left _ _))
    (ucPullBridgeFuel_mono (hev0 ▸ Nat.le_add_left 3 _) (le_max_right _ _))
  exact htr.trans (add_le_add le_rfl (Finset.sum_le_sum fun x hx =>
    add_le_add (h1 x hx) (h0 x hx)))

/-- **Concrete Typed-Push Impossibility:** no simulator with polynomial budget `pS` achieves error
bound `eps` on sufficiently fueled `ucTypedPushSystem` dummy-adversary executions (at shared fuel
`ucPullBridgeFuel (pZ.eval kappa) (max 1 (pS.eval kappa)) <= fuel`) against `fpoprf` whenever
`1 + |X| * 2^(-outBits kappa) + |X| * (eps(pB+pF+7) + eps(7*pS+3)) < sum corr` at some fixed
public metadata `info`. -/
public theorem not_typedPush_emulatesWithin_fpoprf [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {pB pF pS : Polynomial ℕ}
    (info : List Bool) (X : Finset (List Bool))
    (hB : ∀ κ, ∀ x ∈ X, ∀ p, (scheme.blind κ p info x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p pk st r, (scheme.finalize κ p pk st r).IsQueryBounded (pF.eval κ))
    (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : 1 + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ +
      (X.card : ℝ≥0) * ε (pB + pF + 7) κ +
      (X.card : ℝ≥0) * ε (7 * pS + 3) κ < ∑ x ∈ X, scheme.correctProb κ info x) :
    ¬ ∃ S : PlainPOPRFSim Param BlindedMsg RespMsg, S.PolyBounded pS ∧
      ∀ (C : Finset (Fin 2))
        (Z : Environment 2 POPRFInput (POPRFOutput Param)
          (RoutedNetQ 2 POPRFInput (PlainPOPRFNetQ BlindedMsg RespMsg))
          (RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∀ (κ' : ℕ) (z : List Bool) {fuel : ℕ},
          ucPullBridgeFuel (pZ.eval κ') (max 1 (pS.eval κ')) ≤ fuel →
          Game.advantage
            (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) C Z κ') z fuel).eval
            (exec (ucTypedPushSystem (fpoprf scheme.gen outBits).toProtocol S C Z κ') z
              fuel).eval ≤ ε pZ κ' := by
  rintro ⟨S, hS_poly, hadv⟩
  refine not_lt_of_ge ?_ hgap
  have h := sum_poprfCorrectProb_le_of_typedPush_adv info X κ hS_poly
    (fun x hx => hadv {1} _ _
      (corruptClientEnv_polyBounded info x (fun κ' p => hB κ' x hx p) hF) κ [] le_rfl)
    (fun x _ => hadv {0} _ _
      (corruptServerEnv_polyBounded (fun κ' => hS_poly κ' {1}) info x) κ [] le_rfl)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_add, ← add_assoc] using h

/-- **Asymptotic Typed-Push Plain-Model UC POPRF Impossibility:** no polynomial-call-bounded
simulator achieves per-`(C, Z)` negligible advantage over `ucTypedPushSystem` dummy-adversary
executions at shared sufficient `ucPullBridgeFuel` step budgets when correctness over `X` (at fixed
`info`) eventually exceeds `1 + c + |X| * 2^(-outBits kappa)` for some `c > 0`. -/
public theorem not_typedPush_emulates_fpoprf [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {pB pF : Polynomial ℕ}
    (info : List Bool) (X : Finset (List Bool))
    (hB : ∀ κ, ∀ x ∈ X, ∀ p, (scheme.blind κ p info x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p pk st r, (scheme.finalize κ p pk st r).IsQueryBounded (pF.eval κ))
    {c : ℝ≥0} (hc : 0 < c)
    (hcorr : ∀ᶠ κ in Filter.atTop,
      1 + c + (X.card : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ ≤
        ∑ x ∈ X, scheme.correctProb κ info x) :
    ¬ ∃ (S : PlainPOPRFSim Param BlindedMsg RespMsg) (pS : Polynomial ℕ), S.PolyBounded pS ∧
      ∀ (C : Finset (Fin 2))
        (Z : Environment 2 POPRFInput (POPRFOutput Param)
          (RoutedNetQ 2 POPRFInput (PlainPOPRFNetQ BlindedMsg RespMsg))
          (RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
            ucPullBridgeFuel (pZ.eval κ) (max 1 (pS.eval κ)) ≤ fuel →
            Game.advantage
              (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) C Z κ)
                z fuel).eval
              (exec (ucTypedPushSystem (fpoprf scheme.gen outBits).toProtocol S C Z κ)
                z fuel).eval ≤ ν κ := by
  rintro ⟨S, pS, hS_poly, hsim⟩
  have h1_ex : ∀ x ∈ X, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
      ucPullBridgeFuel ((pB + pF + 7).eval κ) (max 1 (pS.eval κ)) ≤ fuel →
      Game.advantage
        (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {1}
          (corruptClientEnv scheme info x) κ) z fuel).eval
        (exec (ucTypedPushSystem (fpoprf scheme.gen outBits).toProtocol S {1}
          (corruptClientEnv scheme info x) κ) z fuel).eval ≤ ν κ := fun x hx =>
    hsim {1} _ _ (corruptClientEnv_polyBounded info x (fun κ' p => hB κ' x hx p) hF)
  have h0_ex : ∀ x ∈ X, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
      ucPullBridgeFuel ((7 * pS + 3).eval κ) (max 1 (pS.eval κ)) ≤ fuel →
      Game.advantage
        (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {0}
          (corruptServerEnv outBits S info x) κ) z fuel).eval
        (exec (ucTypedPushSystem (fpoprf scheme.gen outBits).toProtocol S {0}
          (corruptServerEnv outBits S info x) κ) z fuel).eval ≤ ν κ := fun x _ =>
    hsim {0} _ _ (corruptServerEnv_polyBounded (fun κ' => hS_poly κ' {1}) info x)
  choose! ν₁ hν₁_neg hν₁ using h1_ex
  choose! ν₀ hν₀_neg hν₀ using h0_ex
  have ht : Filter.Tendsto (fun κ => ∑ x ∈ X, (ν₁ x κ + ν₀ x κ)) Filter.atTop (nhds 0) := by
    simpa using (Negligible.sum X fun x hx => (hν₁_neg x hx).add (hν₀_neg x hx)) 0
  obtain ⟨κ, hκ_corr, hκ_lt⟩ := (hcorr.and (ht.eventually_lt_const hc)).exists
  have h := sum_poprfCorrectProb_le_of_typedPush_adv info X κ hS_poly
    (fun x hx => hν₁ x hx κ [] le_rfl) (fun x hx => hν₀ x hx κ [] le_rfl)
  rw [← NNReal.coe_le_coe] at hκ_corr h
  rw [← NNReal.coe_lt_coe] at hκ_lt
  push_cast at hκ_corr h hκ_lt
  linarith

/-- **Typed-Push Impossibility for Perfectly Correct Schemes:** when `1 <= outBits kappa`
eventually, no perfectly correct two-message plain-model POPRF scheme with polynomial `blind` and
`finalize` call budgets admits a polynomial-call-bounded simulator achieving per-`(C, Z)`
negligible error over `ucTypedPushSystem` dummy-adversary executions at shared sufficient
`ucPullBridgeFuel` step budgets (witnessed by `info = []` and `{[], [false], [true]}`). -/
public theorem not_typedPush_emulates_fpoprf_of_perfectlyCorrect
    [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {outBits : ℕ → ℕ} {pB pF : Polynomial ℕ}
    (hB : ∀ κ p info x, (scheme.blind κ p info x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p pk st r, (scheme.finalize κ p pk st r).IsQueryBounded (pF.eval κ))
    (hout : ∀ᶠ κ in Filter.atTop, 1 ≤ outBits κ)
    (hcorr : scheme.PerfectlyCorrect) :
    ¬ ∃ (S : PlainPOPRFSim Param BlindedMsg RespMsg) (pS : Polynomial ℕ), S.PolyBounded pS ∧
      ∀ (C : Finset (Fin 2))
        (Z : Environment 2 POPRFInput (POPRFOutput Param)
          (RoutedNetQ 2 POPRFInput (PlainPOPRFNetQ BlindedMsg RespMsg))
          (RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
            ucPullBridgeFuel (pZ.eval κ) (max 1 (pS.eval κ)) ≤ fuel →
            Game.advantage
              (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) C Z κ)
                z fuel).eval
              (exec (ucTypedPushSystem (fpoprf scheme.gen outBits).toProtocol S C Z κ)
                z fuel).eval ≤ ν κ := by
  let X : Finset (List Bool) := {[], [false], [true]}
  have hcard : X.card = 3 := by decide
  refine not_typedPush_emulates_fpoprf [] X (fun κ x _ p => hB κ p [] x) hF
    (c := (1 : ℝ≥0) / 2) (by norm_num) ?_
  filter_upwards [hout] with κ hκ
  have hsum : ∑ x ∈ X, scheme.correctProb κ [] x = 3 := by
    calc ∑ x ∈ X, scheme.correctProb κ [] x = ∑ _x ∈ X, (1 : ℝ≥0) :=
          Finset.sum_congr rfl fun x _ => hcorr κ [] x
      _ = 3 := by simp [hcard]
  have hpow : (2 : ℝ≥0) ≤ (2 : ℝ≥0) ^ outBits κ := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hκ
  have hinv : ((2 : ℝ≥0) ^ outBits κ)⁻¹ ≤ (2 : ℝ≥0)⁻¹ := inv_anti₀ (by norm_num) hpow
  rw [hsum, hcard]
  rw [← NNReal.coe_le_coe] at hinv ⊢
  push_cast at hinv ⊢
  linarith

/-! ### Closed non-vacuous witnesses -/

private def pushTrivialPlainPOPRF :
    PlainPOPRFScheme Unit ℕ (List Bool × List Bool) (List Bool) ℕ where
  gen _ := pure ()
  keygen _ _ := pure 0
  pubKey _ _ _ := []
  serverEval _ _ k info x := pure (k + info.length + x.length)
  blind _ _ info x := pure (x, (info, x))
  serverResp _ _ k info m := pure (k + info.length + m.length)
  finalize _ _ _ _ r := pure (some r)

private example (info x : List Bool) (κ : ℕ) (z : List Bool) :
    (exec (ucTypedPushSystem pushTrivialPlainPOPRF.toProtocol (dummyAdversary 2 _ _) ∅
      (honestPOPRFEnv info x) κ) z 37).eval = PMF.pure true := by
  rw [eval_exec_typedPush_honestPOPRFEnv pushTrivialPlainPOPRF info x κ z (by decide)]
  simp [PlainPOPRFScheme.correctGame, pushTrivialPlainPOPRF]

private example :
    ¬ ∃ (S : PlainPOPRFSim Unit (List Bool) ℕ) (pS : Polynomial ℕ), S.PolyBounded pS ∧
      ∀ (C : Finset (Fin 2))
        (Z : Environment 2 POPRFInput (POPRFOutput Unit)
          (RoutedNetQ 2 POPRFInput (PlainPOPRFNetQ (List Bool) ℕ))
          (RoutedNetR (POPRFOutput Unit) (PlainPOPRFNetR (List Bool) ℕ)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
            ucPullBridgeFuel (pZ.eval κ) (max 1 (pS.eval κ)) ≤ fuel →
            Game.advantage
              (exec (ucTypedPushSystem pushTrivialPlainPOPRF.toProtocol
                (dummyAdversary 2 _ _) C Z κ) z fuel).eval
              (exec (ucTypedPushSystem (fpoprf pushTrivialPlainPOPRF.gen (fun _ => 1)).toProtocol
                S C Z κ) z fuel).eval ≤ ν κ :=
  not_typedPush_emulates_fpoprf_of_perfectlyCorrect (pB := 0) (pF := 0)
    (fun κ _ _ _ => (Polynomial.eval_zero (R := ℕ) (x := κ)).symm ▸ .pure _ 0)
    (fun κ _ _ _ _ => (Polynomial.eval_zero (R := ℕ) (x := κ)).symm ▸ .pure _ 0)
    (Filter.Eventually.of_forall fun _ => le_rfl)
    fun _ _ _ => by
      simp [PlainPOPRFScheme.correctProb, PlainPOPRFScheme.correctGame, pushTrivialPlainPOPRF,
        Game.succProbability_pure_true]

end Cslib.Crypto.Protocols.UC.TypedPush
