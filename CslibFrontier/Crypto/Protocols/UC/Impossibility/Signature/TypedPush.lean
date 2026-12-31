/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.Signature
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Typed-Push (`UC.TypedPush`) Lift of Statistical UC Signature Impossibility

This module lifts the statistical call-bounded plain-model UC impossibility for own-key
`PlainSigScheme.toProtocol` against `fsig` from
`CslibFrontier.Crypto.Protocols.UC.Impossibility.Signature` into the statically typed three-role
single-token push runtime `ucTypedPushSystem` / `ucTypedPushGame`
(`CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete`).

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_honestSigEnv_typedPush`: exact completion law for
  `honestSigEnv msg` in `ucTypedPushSystem` at sufficient fuel `ucPullBridgeFuel 9 1`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_forgePredictEnv_real_typedPush`: exact real law
  for `forgePredictEnv guess msg` in `ucTypedPushSystem` at sufficient fuel `ucPullBridgeFuel 6 1`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_sigForgeEnv_ideal_typedPush_eq`: exact ideal
  `PMF.pure (some false)` completion law against `fsig` at sufficient fuel `ucPullBridgeFuel 6 tS`
  (where `run` distinguishes timeout `none` from `some false`).
* `Cslib.Crypto.Protocols.UC.TypedPush.not_plainSig_typedPush_indistinguishableWithin_of_lt`:
  concrete `ucTypedPushGame` statistical refutation for own-key `toProtocol` via `forgePredictEnv`
  for every simulator `S` (even unbounded) and every ideal fuel schedule `fuelI`, using
  unconditional `false`-output transfer (`eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false`).

## Scope and model boundary

Original formalization (no cited quantitative theorem) in the embedded pull-to-push wrapper
`ucTypedPushSystem` (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not arbitrary native
`PushComponent` or `EnvComponent` participants and not polynomial-time ITM UC [Canetti2020].
Inherits the own-key protocol wrapper `PlainSigScheme.toProtocol`, static corruption `C = empty`,
and statistical call-bounded model of `Impossibility.Signature` (computationally, `sigProtocol`
realizes `fsig` via `sig_emulatesOn` in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Realize.lean`). The
`ucPullBridgeFuel` bounds are sufficient rather than per-instance minimal.

## References

* R. Canetti, *Universally Composable Signature, Certification, and Authentication*, 2004
  (Cryptology ePrint Archive, Report 2003/239, August 15 revision), Sections 2.2 and 2.3.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open scoped NNReal ENNReal

section Lift

variable {SK : Type}

/-! ### 1. Sufficient-fuel `run` equivalences in `ucTypedPushSystem` -/

/-- Exact completion law for `honestSigEnv msg` in `ucTypedPushSystem` at sufficient fuel
`ucPullBridgeFuel 9 1 <= fuelR`. -/
theorem eval_run_honestSigEnv_typedPush (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool) (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel 9 1 ≤ fuelR) :
    (run (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) ∅
        (honestSigEnv msg) κ) z fuelR).eval = (scheme.correctGame κ (msg κ)).map some := by
  rw [eval_run_ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) ∅ _ κ z
      ((isQueryBounded_honestSigEnv msg κ z).of_le fun q => by cases q <;> simp)
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_honestSigEnv_toProtocol]

/-- Exact real `C = empty` completion law for `forgePredictEnv guess msg` in `ucTypedPushSystem` at
sufficient fuel `ucPullBridgeFuel 6 1 <= fuelR`. -/
theorem eval_run_forgePredictEnv_real_typedPush (scheme : PlainSigScheme SK)
    (guess : List Bool → List Bool) (msg : ℕ → List Bool) (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel 6 1 ≤ fuelR) :
    (run (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) ∅
        (forgePredictEnv guess msg) κ) z fuelR).eval =
      (ProbComp.eval (do
        let (pk0, _) ← scheme.keyGen κ
        scheme.verify κ pk0 (msg κ) (guess pk0))).map some := by
  rw [eval_run_ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) ∅ _ κ z
      (isExtQueryBounded_forgePredictEnv guess msg κ z)
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_real_forgePredictEnv]

/-- Exact ideal `C = empty` completion law for `sigForgeEnv` against `fsig` with a
`tS`-external-query-bounded simulator `S` (required here because `run` distinguishes `none` from
`some false`). -/
theorem eval_run_sigForgeEnv_ideal_typedPush_eq {AdvQ AdvR AState : Type}
    (sampleAdv : ℕ → List Bool → ProbComp AState)
    (keyDelivery : AState → AdvQ)
    (forge : ℕ → AState → List Bool → ProbComp (List Bool × List Bool))
    (verifyDelivery : AdvQ)
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {tS fuelI : ℕ}
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S κ ∅).handle q).run s) tS)
    (hfuelI : ucPullBridgeFuel 6 tS ≤ fuelI) :
    (run (ucTypedPushSystem fsig.toProtocol S ∅
        (sigForgeEnv sampleAdv keyDelivery forge verifyDelivery) κ) z fuelI).eval =
      PMF.pure (some false) := by
  rw [eval_run_ucTypedPushSystem fsig.toProtocol S ∅ _ κ z
      (isExtQueryBounded_sigForgeEnv _ _ _ _ κ z) hS hfuelI,
    eval_exec_fsig_sigForgeEnv_eq_pure_false, PMF.pure_map]

/-! ### 2. Concrete `ucTypedPushGame` statistical refutation -/

/-- **Concrete `ucTypedPushGame` statistical refutation for own-key `toProtocol`:** on any test
class `Within` admitting `forgePredictEnv guess msg` for every predictor `guess` at `(k, r, z)`
with sufficient real fuel `ucPullBridgeFuel 6 1 <= fuelR k z`, no simulator `S` (even unbounded)
and no ideal fuel schedule `fuelI` achieves error `eps k r < correctProb k (msg k)`. -/
theorem not_plainSig_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    (scheme : PlainSigScheme SK) (msg : ℕ → List Bool)
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR))
    {Within : ℕ → Resource → UCTest 2 SigInput SigOutput
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {z : List Bool}
    (hW : ∀ guess, Within κ r ⟨∅, forgePredictEnv guess msg, z⟩)
    (hfR : ucPullBridgeFuel 6 1 ≤ fuelR κ z)
    (hlt : ε κ r < scheme.correctProb κ (msg κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame scheme.toProtocol (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame fsig.toProtocol S fuelI) Within ε := fun hInd => by
  have hδ : 0 < (scheme.correctProb κ (msg κ) - ε κ r) / 2 := by
    have hpos : 0 < scheme.correctProb κ (msg κ) - ε κ r := tsub_pos_of_lt hlt
    positivity
  obtain ⟨guess, hle⟩ := correctProb_le_advantage_add scheme msg S κ z hδ
  have hbd := hInd κ r _ (hW guess)
  have hI : ucTypedPushGame fsig.toProtocol S fuelI ⟨∅, forgePredictEnv guess msg, z⟩ κ =
      ucGame fsig.toProtocol S ⟨∅, forgePredictEnv guess msg, z⟩ κ := by
    have hfalse := eval_exec_fsig_sigForgeEnv_eq_pure_false
      (fun _ _ => pure ()) (fun _ => .inr .deliverKeyGen)
      (fun κ _ pk => pure (msg κ, guess pk)) (.inr .deliverVerify) S κ z
    exact (eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false
      fsig.toProtocol S ∅ (forgePredictEnv guess msg) κ z hfalse (fuelI κ z)).trans
      hfalse.symm
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) scheme.toProtocol (dummyAdversary 2 _ _) fuelR
      (isExtQueryBounded_forgePredictEnv guess msg κ z)
      (Machine.isExtQueryBounded_id _) hfR,
    hI] at hbd
  have hcomb : (scheme.correctProb κ (msg κ) : ℝ) ≤
      (ε κ r : ℝ) + ((scheme.correctProb κ (msg κ) : ℝ) - (ε κ r : ℝ)) / 2 := by
    have := NNReal.coe_le_coe.mpr (hle.trans (add_le_add hbd le_rfl))
    push_cast [NNReal.coe_sub hlt.le] at this
    exact this
  linarith [NNReal.coe_lt_coe.mpr hlt]

end Lift

/-! ### 3. Closed non-vacuous witnesses -/

-- Honest-run completion at `fuelR = 37 = ucPullBridgeFuel 9 1`.
private example :
    (run (ucTypedPushSystem constSigScheme.toProtocol
        (dummyAdversary 2 _ _) ∅ (honestSigEnv (fun _ => [])) 0) [] 37).eval =
      PMF.pure (some true) := by
  rw [eval_run_honestSigEnv_typedPush constSigScheme (fun _ => []) 0 [] (by decide)]
  simp only [PlainSigScheme.correctGame, constSigScheme]
  uc_norm

-- Closed concrete `ucTypedPushGame` refutation on fractional `halfSigScheme` (`0 < 1/2 < 1`,
-- `eps = 1/4 < 1/2`, `fuelR = 25 = ucPullBridgeFuel 6 1`, arbitrary simulator `S` and `fuelI`).
private example :
    0 < halfSigScheme.correctProb 0 [] ∧ halfSigScheme.correctProb 0 [] < 1 ∧
      ∀ (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
          (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR))
        (fuelI : ℕ → List Bool → ℕ),
      ¬ Game.IndistinguishableWithin
          (ucTypedPushGame halfSigScheme.toProtocol (dummyAdversary 2 _ _) (fun _ _ => 25))
          (ucTypedPushGame fsig.toProtocol S fuelI)
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) :=
  ⟨by rw [halfSigScheme_correctProb]; norm_num,
   by rw [halfSigScheme_correctProb]; norm_num,
   fun S fuelI =>
     not_plainSig_typedPush_indistinguishableWithin_of_lt halfSigScheme (fun _ => []) S
       (κ := 0) (r := ()) (z := []) (fun _ => trivial) (by decide)
       (by rw [halfSigScheme_correctProb]; norm_num)⟩

end Cslib.Crypto.Protocols.UC.TypedPush
