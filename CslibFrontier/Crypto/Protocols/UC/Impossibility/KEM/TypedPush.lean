/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.KEM
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# `UC.TypedPush` Lift for Plain-Model UC KEM Impossibility

This module lifts the quantitative lower bounds and impossibility theorems of
`CslibFrontier/Crypto/Protocols/UC/Impossibility/KEM.lean` into the statically typed three-role
push embedding `UC.TypedPush.ucTypedPushSystem`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean` and `PullBridgeConcrete.lean`).

## Scope and fuel bounds

- Both `keyPredictEnv guess` and `mitmEnv scheme` make at most `6` external UC queries (private
  coin draws inside `scheme.keyGen` and `scheme.decap` happen inside a single scheduler activation
  and do not consume extra scheduler steps).
- Under `UC.dummyAdversary` (`tA = 1`), the sufficient pull-to-push scheduler step budget is
  `kemDummyFuel := ucPullBridgeFuel 6 1 = 25`.
- Every accepting path of `keyPredictEnv guess` under `UC.dummyAdversary` requires at least `16`
  scheduler steps before its final deciding activation (`hasMinDummyStepsFor_keyPredictEnv`), so
  any run with `fuel <= 16` decides `some true` with probability `0`
  (`eval_run_ucTypedPush_keyPredictEnv_lowFuel`).
- All security lifts quantify strictly over embedded pull-model wrappers (`ucAdvComp`, `ucEnvComp`);
  arbitrary native push components are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.kemDummyFuel`: sufficient dummy-adversary scheduler fuel
  `ucPullBridgeFuel 6 1 = 25` for `keyPredictEnv` and `mitmEnv`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_ucTypedPush_sessionGuess`: exact output
  equivalence between `UC.TypedPush.exec` and `UC.exec` for `kemSessionGuessEnv`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_ucTypedPush_sessionGuess_none_eq_zero`: zero
  timeout probability at `ucPullBridgeFuel 6 tA <= fuel`.
* `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_ucTypedPush_keyPredictEnv`,
  `isQueryBounded_run_ucTypedPush_mitmEnv`: reachable-run sampling-call budgets.
* `Cslib.Crypto.Protocols.UC.TypedPush.correctProb_le_maxAtom_add_typedPush_advantage`,
  `correctProb_le_maxAtom_add_typedPush_advantage_unauth`: quantitative `UC.TypedPush` lower
  bounds for `toProtocol` (MAP prediction) and `toUnauthProtocol` (query-bounded active MITM).
* `Cslib.Crypto.Protocols.UC.TypedPush.hasMinDummyStepsFor_keyPredictEnv`,
  `eval_run_ucTypedPush_keyPredictEnv_lowFuel`: exact `16`-step dummy-adversary lower bound and
  low-fuel sharpness.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- Sufficient pull-to-push scheduler fuel `ucPullBridgeFuel 6 1 = 25` for `keyPredictEnv` and
`mitmEnv` against `UC.dummyAdversary`. -/
abbrev kemDummyFuel : ℕ := ucPullBridgeFuel 6 1

/-- Exact output-distribution equivalence between `UC.TypedPush.exec` and `UC.exec` for
`kemSessionGuessEnv` whenever `A` makes at most `tA` external queries per activation and
`ucPullBridgeFuel 6 tA <= fuel`. -/
theorem eval_exec_ucTypedPush_sessionGuess {NetQ NetR AdvQ AdvR stZ : Type}
    (π : UC.Protocol 2 KEMInput KEMOutput NetQ NetR)
    (A : UC.ExecAdversary 2 KEMInput KEMOutput NetQ NetR AdvQ AdvR)
    (setup : ℕ → List Bool → ProbComp stZ)
    (adv1 : stZ → AdvQ) (adv2 : stZ → List Bool → AdvQ)
    (guess : ℕ → stZ → List Bool → List Bool → ProbComp (Option (List Bool)))
    (κ : ℕ) (z : List Bool) {tA fuel : ℕ}
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ ∅).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel 6 tA ≤ fuel) :
    (exec (ucTypedPushSystem π A ∅ (kemSessionGuessEnv setup adv1 adv2 guess) κ) z fuel).eval =
      (UC.exec π A ∅ (kemSessionGuessEnv setup adv1 adv2 guess) κ z).eval :=
  eval_exec_ucTypedPushSystem π A ∅ (kemSessionGuessEnv setup adv1 adv2 guess) κ z
    (isExtQueryBounded_kemSessionGuessEnv κ z) hA hfuel

/-- Zero timeout probability for `ucTypedPushSystem` running `kemSessionGuessEnv` once
`ucPullBridgeFuel 6 tA <= fuel`. -/
theorem eval_run_ucTypedPush_sessionGuess_none_eq_zero {NetQ NetR AdvQ AdvR stZ : Type}
    (π : UC.Protocol 2 KEMInput KEMOutput NetQ NetR)
    (A : UC.ExecAdversary 2 KEMInput KEMOutput NetQ NetR AdvQ AdvR)
    (setup : ℕ → List Bool → ProbComp stZ)
    (adv1 : stZ → AdvQ) (adv2 : stZ → List Bool → AdvQ)
    (guess : ℕ → stZ → List Bool → List Bool → ProbComp (Option (List Bool)))
    (κ : ℕ) (z : List Bool) {tA fuel : ℕ}
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ ∅).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel 6 tA ≤ fuel) :
    (run (ucTypedPushSystem π A ∅ (kemSessionGuessEnv setup adv1 adv2 guess) κ) z fuel).eval
      none = 0 :=
  eval_run_ucTypedPushSystem_none_eq_zero π A ∅ (kemSessionGuessEnv setup adv1 adv2 guess) κ z
    (isExtQueryBounded_kemSessionGuessEnv κ z) hA hfuel

/-- Reachable-run sampling-call budget for `ucTypedPushSystem` running `keyPredictEnv guess`. -/
theorem isQueryBounded_run_ucTypedPush_keyPredictEnv {NetQ NetR : Type}
    (π : UC.Protocol 2 KEMInput KEMOutput NetQ NetR)
    (A : UC.ExecAdversary 2 KEMInput KEMOutput NetQ NetR
      (UC.RoutedNetQ 2 KEMInput PlainKEMNetQ) (UC.RoutedNetR KEMOutput PlainKEMNetR))
    (guess : List Bool → List Bool → List Bool)
    {κ tP tA : ℕ} (z : List Bool)
    (hπ : (π κ ∅).IsBounded tP) (hA : (A κ ∅).IsBounded tA) (fuel : ℕ) :
    (run (ucTypedPushSystem π A ∅ (keyPredictEnv guess) κ) z fuel).IsQueryBounded
      (tA + tP + fuel * max 6 (max tA tP)) :=
  isQueryBounded_run_ucTypedPushSystem hπ hA (isQueryBounded_keyPredictEnv guess κ z) fuel

/-- Reachable-run sampling-call budget for `ucTypedPushSystem` running `mitmEnv scheme`. -/
theorem isQueryBounded_run_ucTypedPush_mitmEnv {SK NetQ NetR : Type}
    (scheme : PlainKEMScheme SK)
    (π : UC.Protocol 2 KEMInput KEMOutput NetQ NetR)
    (A : UC.ExecAdversary 2 KEMInput KEMOutput NetQ NetR
      (UC.RoutedNetQ 2 KEMInput PlainKEMNetQ) (UC.RoutedNetR KEMOutput PlainKEMNetR))
    {κ tP tA bKG bD : ℕ} (z : List Bool)
    (hπ : (π κ ∅).IsBounded tP) (hA : (A κ ∅).IsBounded tA)
    (hKG : (scheme.keyGen κ).IsQueryBounded bKG)
    (hD : ∀ sk c, (scheme.decap κ sk c).IsQueryBounded bD) (fuel : ℕ) :
    (run (ucTypedPushSystem π A ∅ (mitmEnv scheme) κ) z fuel).IsQueryBounded
      (tA + tP + fuel * max (bKG + bD + 6) (max tA tP)) :=
  isQueryBounded_run_ucTypedPushSystem hπ hA (isQueryBounded_mitmEnv scheme z hKG hD) fuel

private theorem dummyAdversary_extQueryBounded (κ : ℕ)
    (q : UC.RoutedNetQ 2 KEMInput PlainKEMNetQ)
    (s : (UC.dummyAdversary 2 (UC.RoutedNetQ 2 KEMInput PlainKEMNetQ)
      (UC.RoutedNetR KEMOutput PlainKEMNetR) κ ∅).State) :
    ProbOracleComp.IsQueryBounded
      (((UC.dummyAdversary 2 (UC.RoutedNetQ 2 KEMInput PlainKEMNetQ)
        (UC.RoutedNetR KEMOutput PlainKEMNetR) κ ∅).handle q).run s) 1 := by
  simpa only [Polynomial.eval_one] using
    ((UC.dummyAdversary_polyBounded 2 (UC.RoutedNetQ 2 KEMInput PlainKEMNetQ)
      (UC.RoutedNetR KEMOutput PlainKEMNetR) κ ∅).2 q s).of_le fun q' => by
      cases q' with
      | inl _ => exact Nat.zero_le _
      | inr _ => exact le_rfl

/-- Quantitative `UC.TypedPush` trade-off for `scheme.toProtocol` via MAP prediction. -/
theorem correctProb_le_maxAtom_add_typedPush_advantage {SK : Type} (scheme : PlainKEMScheme SK)
    (sampleKey : ℕ → ProbComp (List Bool))
    (S : UC.ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR
      (UC.RoutedNetQ 2 KEMInput PlainKEMNetQ) (UC.RoutedNetR KEMOutput PlainKEMNetR))
    (κ : ℕ) (z : List Bool) {tS fuel : ℕ} {ε : ℝ≥0}
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S κ ∅).handle q).run s) tS)
    (hfuelR : kemDummyFuel ≤ fuel)
    (hfuelI : ucPullBridgeFuel 6 tS ≤ fuel)
    (hBound : ∀ k, ((sampleKey κ).eval k).toNNReal ≤ ε) :
    ∃ guess : List Bool → List Bool → List Bool,
      scheme.correctProb κ ≤ ε +
        Game.advantage
          (exec (ucTypedPushSystem scheme.toProtocol (UC.dummyAdversary 2 _ _) ∅
            (keyPredictEnv guess) κ) z fuel).eval
          (exec (ucTypedPushSystem (fkem sampleKey).toProtocol S ∅
            (keyPredictEnv guess) κ) z fuel).eval := by
  obtain ⟨guess, hle⟩ := correctProb_le_maxAtom_add_advantage scheme sampleKey S κ z hBound
  refine ⟨guess, ?_⟩
  dsimp only [keyPredictEnv]
  rw [eval_exec_ucTypedPush_sessionGuess scheme.toProtocol (UC.dummyAdversary 2 _ _)
      _ _ _ _ κ z (dummyAdversary_extQueryBounded κ) hfuelR,
    eval_exec_ucTypedPush_sessionGuess (fkem sampleKey).toProtocol S
      _ _ _ _ κ z hS hfuelI]
  exact hle

/-- Quantitative `UC.TypedPush` active MITM trade-off for `scheme.toUnauthProtocol`. -/
theorem correctProb_le_maxAtom_add_typedPush_advantage_unauth {SK : Type}
    (scheme : PlainKEMScheme SK) (sampleKey : ℕ → ProbComp (List Bool))
    (S : UC.ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR
      (UC.RoutedNetQ 2 KEMInput PlainKEMNetQ) (UC.RoutedNetR KEMOutput PlainKEMNetR))
    (κ : ℕ) (z : List Bool) {tS fuel : ℕ} {ε : ℝ≥0}
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S κ ∅).handle q).run s) tS)
    (hfuelR : kemDummyFuel ≤ fuel)
    (hfuelI : ucPullBridgeFuel 6 tS ≤ fuel)
    (hBound : ∀ k, ((sampleKey κ).eval k).toNNReal ≤ ε) :
    scheme.correctProb κ ≤ ε +
      Game.advantage
        (exec (ucTypedPushSystem scheme.toUnauthProtocol (UC.dummyAdversary 2 _ _) ∅
          (mitmEnv scheme) κ) z fuel).eval
        (exec (ucTypedPushSystem (fkem sampleKey).toProtocol S ∅
          (mitmEnv scheme) κ) z fuel).eval := by
  dsimp only [mitmEnv]
  rw [eval_exec_ucTypedPush_sessionGuess scheme.toUnauthProtocol (UC.dummyAdversary 2 _ _)
      _ _ _ _ κ z (dummyAdversary_extQueryBounded κ) hfuelR,
    eval_exec_ucTypedPush_sessionGuess (fkem sampleKey).toProtocol S
      _ _ _ _ κ z hS hfuelI]
  exact correctProb_le_maxAtom_add_advantage_unauth scheme sampleKey S κ z hBound

/-- Every accepting path of `keyPredictEnv guess` under `UC.dummyAdversary` requires at least `16`
scheduler steps before its final deciding activation. -/
theorem hasMinDummyStepsFor_keyPredictEnv (guess : List Bool → List Bool → List Bool)
    (κ : ℕ) (z : List Bool) :
    HasMinDummyStepsFor id (keyPredictEnv guess κ z) 16 := by
  dsimp only [keyPredictEnv, kemSessionGuessEnv, queryParty, queryAdv]
  rw [show ProbOracleComp.sample (pure () : ProbComp Unit) = pure () from rfl, pure_bind]
  refine HasMinDummyStepsFor.query_party fun _ => ?_
  refine HasMinDummyStepsFor.query_adv fun _ => ?_
  refine HasMinDummyStepsFor.query_party fun out0 => ?_
  rcases out0 with _ | (pkOut | _ | _)
  · exact trivial
  · refine HasMinDummyStepsFor.query_party fun _ => ?_
    refine HasMinDummyStepsFor.query_adv fun _ => ?_
    refine HasMinDummyStepsFor.query_party fun out1 => ?_
    rcases out1 with _ | (_ | ⟨c, k⟩ | _)
    · exact trivial
    · exact trivial
    · change bif decide (some (guess pkOut c) = some k) then (0 : ℕ) = 0 else True
      cases decide (some (guess pkOut c) = some k) <;> trivial
    · exact trivial
  · exact trivial
  · exact trivial

/-- **Low-fuel sharpness for `keyPredictEnv`:** at any `fuel <= 16`, `ucTypedPushSystem` under
`UC.dummyAdversary` decides `some true` with probability `0`, whereas `kemDummyFuel = 25`
guarantees zero timeout probability. -/
theorem eval_run_ucTypedPush_keyPredictEnv_lowFuel
    (π : UC.Protocol 2 KEMInput KEMOutput PlainKEMNetQ PlainKEMNetR)
    (guess : List Bool → List Bool → List Bool)
    (κ : ℕ) (z : List Bool) {fuel : ℕ} (hfuel : fuel ≤ 16) :
    (run (ucTypedPushSystem π (UC.dummyAdversary 2 _ _) ∅ (keyPredictEnv guess) κ) z fuel).eval
      (some true) = 0 :=
  eval_run_ucTypedPushSystem_dummy_some_eq_zero π ∅ (keyPredictEnv guess) κ z
    (hasMinDummyStepsFor_keyPredictEnv guess κ z) rfl hfuel

/-! ### Closed non-vacuous pull-model and `UC.TypedPush` witnesses -/

private def echoKEMSchemeTP : PlainKEMScheme Unit where
  keyGen _ := pure ([true], ())
  encap _ _ := do
    let k ← BitString.uniformBits 2
    pure (k, k)
  decap _ _ c := pure (some c)

private def randKEMSchemeTP : PlainKEMScheme Unit where
  keyGen _ := pure ([], ())
  encap _ _ := do
    let k ← BitString.uniformBits 2
    pure ([], k)
  decap _ _ _ := do
    let k ← BitString.uniformBits 2
    pure (some k)

private theorem echoKEMSchemeTP_correctProb (κ : ℕ) : echoKEMSchemeTP.correctProb κ = 1 := by
  simp only [PlainKEMScheme.correctProb, echoKEMSchemeTP, Game.succProbability]
  uc_norm [PMF.bind_const, PMF.map_const]
  simp

private theorem randKEMSchemeTP_correctProb (κ : ℕ) :
    randKEMSchemeTP.correctProb κ = ((2 : ℝ≥0) ^ 2)⁻¹ := by
  simp only [PlainKEMScheme.correctProb, randKEMSchemeTP, Game.succProbability]
  uc_norm [BitString.eval_uniformBits]
  have hpt : ∀ k : List Bool,
      ((BitString.uniformList 2).bind fun k' => PMF.pure (decide (some k' = some k))) true =
        BitString.uniformList 2 k := fun k => by
    simpa only [Option.some.injEq] using
      Probability.PMF.bind_pure_decide_eq_apply_true' (BitString.uniformList 2) k
  rw [PMF.bind_apply]
  simp only [hpt]
  have hsum : ∑' k, BitString.uniformList 2 k * BitString.uniformList 2 k =
      (((2 : ℝ≥0) ^ 2)⁻¹ : ENNReal) := by
    calc ∑' k, BitString.uniformList 2 k * BitString.uniformList 2 k
        = ∑' k, BitString.uniformList 2 k * (((2 : ℝ≥0) ^ 2)⁻¹ : ENNReal) := by
          refine tsum_congr fun k => ?_
          rw [BitString.uniformList_apply]
          split_ifs <;> simp
      _ = (∑' k, BitString.uniformList 2 k) * (((2 : ℝ≥0) ^ 2)⁻¹ : ENNReal) :=
          ENNReal.tsum_mul_right
      _ = (((2 : ℝ≥0) ^ 2)⁻¹ : ENNReal) := by rw [(BitString.uniformList 2).tsum_coe, one_mul]
  rw [hsum]
  norm_num [ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]

/-- Non-vacuous witness: `echoKEMSchemeTP.toProtocol` (`correctProb = 1`) does not statistically
UC-realize `fkemUniform (fun _ => 2)` (`maxAtom = 1/4`). -/
private example : ¬ UC.Realizes echoKEMSchemeTP.toProtocol (fkemUniform (fun _ => 2)) := by
  refine not_realizes_fkemUniform echoKEMSchemeTP (fun _ => 2) (c := (3 / 4 : ℝ≥0))
    (by norm_num) (Filter.Eventually.of_forall fun κ => ?_)
  rw [echoKEMSchemeTP_correctProb]
  norm_num

/-- Non-vacuous witness: `echoKEMSchemeTP.toUnauthProtocol` does not UC-realize
`fkemUniform (fun _ => 2)` via query-bounded `mitmEnv echoKEMSchemeTP`. -/
private example : ¬ UC.Realizes echoKEMSchemeTP.toUnauthProtocol (fkemUniform (fun _ => 2)) := by
  refine not_realizes_fkemUniform_unauth echoKEMSchemeTP (pKG := 0) (pD := 0)
    (fun _ => show OracleComp.IsQueryBounded (pure ([true], ()) : ProbComp _) _ from
      by simpa only [Polynomial.eval_zero] using OracleComp.IsCostBounded.pure ([true], ()) 0)
    (fun _ _ c => show OracleComp.IsQueryBounded (pure (some c) : ProbComp _) _ from
      by simpa only [Polynomial.eval_zero] using OracleComp.IsCostBounded.pure (some c) 0)
    (fun _ => 2) (c := (3 / 4 : ℝ≥0)) (by norm_num) (Filter.Eventually.of_forall fun κ => ?_)
  rw [echoKEMSchemeTP_correctProb]
  norm_num

/-- Sharpness witness: `randKEMSchemeTP` achieves `correctProb = 1/4 = maxAtom`, matching the
additive baseline of `correctProb_le_maxAtom_add_advantage` against `fkemUniform (fun _ => 2)`. -/
private example (κ : ℕ) : randKEMSchemeTP.correctProb κ = ((2 : ℝ≥0) ^ 2)⁻¹ :=
  randKEMSchemeTP_correctProb κ

/-- Non-vacuous `UC.TypedPush` witness: for `echoKEMSchemeTP.toProtocol` against
`fkemUniform (fun _ => 2)` at `fuel = kemDummyFuel = 25` with any `1`-query simulator `S`, some
predictor `guess` achieves typed-push advantage at least `3/4`. -/
private example (S : UC.ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR
    (UC.RoutedNetQ 2 KEMInput PlainKEMNetQ) (UC.RoutedNetR KEMOutput PlainKEMNetR))
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S 0 ∅).handle q).run s) 1) :
    ∃ guess : List Bool → List Bool → List Bool,
      (3 / 4 : ℝ≥0) ≤
        Game.advantage
          (exec (ucTypedPushSystem echoKEMSchemeTP.toProtocol (UC.dummyAdversary 2 _ _) ∅
            (keyPredictEnv guess) 0) [] kemDummyFuel).eval
          (exec (ucTypedPushSystem (fkemUniform (fun _ => 2)).toProtocol S ∅
            (keyPredictEnv guess) 0) [] kemDummyFuel).eval := by
  obtain ⟨guess, hle⟩ := correctProb_le_maxAtom_add_typedPush_advantage
    echoKEMSchemeTP (fun _ => BitString.uniformBits 2) S 0 [] hS le_rfl le_rfl
    (ε := ((2 : ℝ≥0) ^ 2)⁻¹) fun k => by
      rw [BitString.eval_uniformBits]
      have hle : BitString.uniformList 2 k ≤ ((((2 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ENNReal) :=
        (BitString.uniformList_apply_le 2 k).trans_eq (by
          rw [one_div, ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat])
      exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.toNNReal_coe _)
  rw [echoKEMSchemeTP_correctProb] at hle
  refine ⟨guess, ?_⟩
  have h1 : (1 : ℝ≥0) ≤ (4 : ℝ≥0)⁻¹ +
      Game.advantage
        (exec (ucTypedPushSystem echoKEMSchemeTP.toProtocol (UC.dummyAdversary 2 _ _) ∅
          (keyPredictEnv guess) 0) [] kemDummyFuel).eval
        (exec (ucTypedPushSystem (fkemUniform (fun _ => 2)).toProtocol S ∅
          (keyPredictEnv guess) 0) [] kemDummyFuel).eval := by
    simpa only [show ((2 : ℝ≥0) ^ 2) = 4 by norm_num] using hle
  have h2 := tsub_le_iff_left.mpr h1
  refine le_trans (le_of_eq ?_) h2
  rw [eq_tsub_iff_add_eq_of_le (inv_le_one_of_one_le₀ (by norm_num))]
  norm_num

/-- Low-fuel witness: at `fuel = 16`, `keyPredictEnv` returns `some true` with probability `0`,
while at `fuel = kemDummyFuel = 25` its timeout probability is `0`. -/
private example (guess : List Bool → List Bool → List Bool) :
    (run (ucTypedPushSystem echoKEMSchemeTP.toProtocol (UC.dummyAdversary 2 _ _) ∅
      (keyPredictEnv guess) 0) [] 16).eval (some true) = 0 ∧
    (run (ucTypedPushSystem echoKEMSchemeTP.toProtocol (UC.dummyAdversary 2 _ _) ∅
      (keyPredictEnv guess) 0) [] kemDummyFuel).eval none = 0 := by
  refine ⟨eval_run_ucTypedPush_keyPredictEnv_lowFuel echoKEMSchemeTP.toProtocol guess 0 [] le_rfl,
    ?_⟩
  dsimp only [keyPredictEnv]
  exact eval_run_ucTypedPush_sessionGuess_none_eq_zero echoKEMSchemeTP.toProtocol
    (UC.dummyAdversary 2 _ _) _ _ _ _ 0 [] (dummyAdversary_extQueryBounded 0) le_rfl

end Cslib.Crypto.Protocols.UC.TypedPush
