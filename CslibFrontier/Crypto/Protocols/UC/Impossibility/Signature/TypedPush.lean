/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.Signature
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.BitString.UniformBits

/-!
# Typed-Push (`UC.TypedPush`) Lift of Plain-Model UC Signature Impossibility

This module lifts the plain-model UC impossibility and concrete quantitative trade-offs for `fsig`
from `CslibFrontier.Crypto.Protocols.UC.Impossibility.Signature` into the statically typed
three-role single-token push runtime `ucTypedPushSystem` / `ucTypedPushGame`
(`CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete`).

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_honestSigEnv_typedPush`: exact completion law for
  `honestSigEnv msg` in `ucTypedPushSystem` at sufficient fuel `ucPullBridgeFuel 10 1`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_mitmForgeEnv_real_typedPush`: exact real law for
  `mitmForgeEnv scheme msg` in `ucTypedPushSystem` at sufficient fuel `ucPullBridgeFuel 6 1`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_forgePredictEnv_real_typedPush`: exact real law
  for `forgePredictEnv guess msg` in `ucTypedPushSystem` at sufficient fuel `ucPullBridgeFuel 6 1`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_sigForgeEnv_ideal_typedPush_eq`: exact ideal
  `PMF.pure (some false)` law against `fsig` at sufficient fuel `ucPullBridgeFuel 6 tS`.
* `Cslib.Crypto.Protocols.UC.TypedPush.correctProb_le_typedPush_advantage_unauth`: concrete
  `ucTypedPushGame` active MITM trade-off against `fsig` with arbitrary `{Resource : Type*}`,
  `Within`, fuel schedules, and error bounds.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_plainSig_unauth_typedPush_indistinguishableWithin_of_lt`:
  concrete `ucTypedPushGame` refutation for `toUnauthProtocol` whenever `eps k r < correctProb`.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_plainSig_typedPush_indistinguishableWithin_of_lt`:
  concrete `ucTypedPushGame` refutation for own-key `toProtocol` via `forgePredictEnv`.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_plainSig_typedPush_of_fuel_lt`: scheduler fuel-deficit
  sharpness separation on `repeatPushProbeEnv` (holding even for `rejectSigScheme` where
  `correctProb = 0`).

## Scope and model boundary

Original formalization (no cited quantitative theorem) in the embedded pull-to-push wrapper
`ucTypedPushSystem` (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not arbitrary native
`PushComponent` or `EnvComponent` participants and not polynomial-time ITM UC [Canetti2020].
Inherits the two plain-model surfaces (`toProtocol` and `toUnauthProtocol`), static corruption
`C = empty`, and call-bounded statistical model of `Impossibility.Signature`. The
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

private theorem probQB_of_oracleQB {ι : Type} {spec : ι → Type} {α : Type}
    {m : ProbOracleComp spec α} {b : ℕ} (h : OracleComp.IsQueryBounded m b) :
    ProbOracleComp.IsQueryBounded m b :=
  h.of_le fun q => by cases q <;> simp

private theorem dummyExtQB {n : ℕ} {In Out NetQ NetR : Type} (κ : ℕ) (C : Finset (Fin n)) :
    ∀ q s, ProbOracleComp.IsQueryBounded
      ((((dummyAdversary n (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) κ C).handle q).run s)
      1 := fun q s => by
  dsimp only [dummyAdversary, StateT.run]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query q)

section Lift

variable {SK : Type}

/-! ### 1. Sufficient-fuel `run` equivalences in `ucTypedPushSystem` -/

/-- Exact completion law for `honestSigEnv msg` in `ucTypedPushSystem` at sufficient fuel
`ucPullBridgeFuel 10 1 <= fuelR`. -/
theorem eval_run_honestSigEnv_typedPush (scheme : PlainSigScheme SK) (unauthKey : Bool)
    (msg : ℕ → List Bool) (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel 10 1 ≤ fuelR) :
    (run (ucTypedPushSystem (scheme.toProtocolWith unauthKey) (dummyAdversary 2 _ _) ∅
        (honestSigEnv msg) κ) z fuelR).eval = (scheme.correctGame κ (msg κ)).map some := by
  rw [eval_run_ucTypedPushSystem (scheme.toProtocolWith unauthKey) (dummyAdversary 2 _ _) ∅ _ κ z
      (probQB_of_oracleQB (isQueryBounded_honestSigEnv msg κ z)) (dummyExtQB κ ∅) hfuelR,
    eval_exec_honestSigEnv_toProtocolWith]

/-- Exact real `C = empty` completion law for `mitmForgeEnv scheme msg` in `ucTypedPushSystem` at
sufficient fuel `ucPullBridgeFuel 6 1 <= fuelR`. -/
theorem eval_run_mitmForgeEnv_real_typedPush (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool) (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel 6 1 ≤ fuelR) :
    (run (ucTypedPushSystem scheme.toUnauthProtocol (dummyAdversary 2 _ _) ∅
        (mitmForgeEnv scheme msg) κ) z fuelR).eval = (scheme.correctGame κ (msg κ)).map some := by
  rw [eval_run_ucTypedPushSystem scheme.toUnauthProtocol (dummyAdversary 2 _ _) ∅ _ κ z
      (isExtQueryBounded_mitmForgeEnv scheme msg κ z) (dummyExtQB κ ∅) hfuelR,
    eval_exec_real_mitmForgeEnv_unauth]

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
      (isExtQueryBounded_forgePredictEnv guess msg κ z) (dummyExtQB κ ∅) hfuelR,
    eval_exec_real_forgePredictEnv]

/-- Exact ideal `C = empty` completion law for `sigForgeEnv` against `fsig` with a
`tS`-external-query-bounded simulator `S`. -/
theorem eval_run_sigForgeEnv_ideal_typedPush_eq {AState : Type}
    (sampleAdv : ℕ → List Bool → ProbComp AState)
    (keyDelivery : AState → RoutedNetQ 2 SigInput PlainSigNetQ)
    (forge : ℕ → AState → List Bool → ProbComp (List Bool × List Bool))
    (verifyDelivery : RoutedNetQ 2 SigInput PlainSigNetQ)
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR))
    (κ : ℕ) (z : List Bool) {tS fuelI : ℕ}
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S κ ∅).handle q).run s) tS)
    (hfuelI : ucPullBridgeFuel 6 tS ≤ fuelI) :
    (run (ucTypedPushSystem fsig.toProtocol S ∅
        (sigForgeEnv sampleAdv keyDelivery forge verifyDelivery) κ) z fuelI).eval =
      PMF.pure (some false) := by
  rw [eval_run_ucTypedPushSystem fsig.toProtocol S ∅ _ κ z
      (isExtQueryBounded_sigForgeEnv _ _ _ _ κ z) hS hfuelI,
    eval_exec_fsig_sigForgeEnv_eq_pure_false, PMF.pure_map]

/-! ### 2. Concrete `ucTypedPushGame` trade-offs and impossibilities -/

/-- **Concrete `ucTypedPushGame` active MITM trade-off for `toUnauthProtocol`:** at sufficient
`ucPullBridgeFuel`, `scheme.correctProb kappa (msg kappa) <= eps kappa r`. -/
theorem correctProb_le_typedPush_advantage_unauth {Resource : Type*}
    (scheme : PlainSigScheme SK) (msg : ℕ → List Bool)
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR))
    {Within : ℕ → Resource → UCTest 2 SigInput SigOutput
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ tS : ℕ} {r : Resource} {z : List Bool}
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S κ ∅).handle q).run s) tS)
    (hW : Within κ r ⟨∅, mitmForgeEnv scheme msg, z⟩)
    (hfR : ucPullBridgeFuel 6 1 ≤ fuelR κ z)
    (hfI : ucPullBridgeFuel 6 tS ≤ fuelI κ z)
    (hInd : Game.IndistinguishableWithin
      (ucTypedPushGame scheme.toUnauthProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame fsig.toProtocol S fuelI) Within ε) :
    scheme.correctProb κ (msg κ) ≤ ε κ r := by
  have hle := correctProb_le_advantage_unauth scheme msg S κ z
  have hbd := hInd κ r _ hW
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) _ _ fuelR
      (isExtQueryBounded_mitmForgeEnv scheme msg κ z) (dummyExtQB κ ∅) hfR,
    ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) _ S fuelI
      (isExtQueryBounded_mitmForgeEnv scheme msg κ z) hS hfI] at hbd
  exact hle.trans hbd

/-- **Concrete `ucTypedPushGame` active MITM refutation for `toUnauthProtocol`:** no
`tS`-external-query-bounded simulator `S` achieves error `eps k r < correctProb k (msg k)`. -/
theorem not_plainSig_unauth_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    (scheme : PlainSigScheme SK) (msg : ℕ → List Bool)
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR))
    {Within : ℕ → Resource → UCTest 2 SigInput SigOutput
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ tS : ℕ} {r : Resource} {z : List Bool}
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S κ ∅).handle q).run s) tS)
    (hW : Within κ r ⟨∅, mitmForgeEnv scheme msg, z⟩)
    (hfR : ucPullBridgeFuel 6 1 ≤ fuelR κ z)
    (hfI : ucPullBridgeFuel 6 tS ≤ fuelI κ z)
    (hlt : ε κ r < scheme.correctProb κ (msg κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame scheme.toUnauthProtocol (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame fsig.toProtocol S fuelI) Within ε := fun hInd =>
  not_lt_of_ge (correctProb_le_typedPush_advantage_unauth scheme msg S hS hW hfR hfI hInd) hlt

/-- **Concrete `ucTypedPushGame` statistical refutation for own-key `toProtocol`:** on any test
class `Within` admitting `forgePredictEnv guess msg` at `(k, r, z)` with sufficient fuel, no
`tS`-external-query-bounded simulator `S` achieves error `eps k r < correctProb k (msg k)`. -/
theorem not_plainSig_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    (scheme : PlainSigScheme SK) (msg : ℕ → List Bool)
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR))
    {Within : ℕ → Resource → UCTest 2 SigInput SigOutput
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ tS : ℕ} {r : Resource} {z : List Bool}
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S κ ∅).handle q).run s) tS)
    (hW : ∀ guess, Within κ r ⟨∅, forgePredictEnv guess msg, z⟩)
    (hfR : ucPullBridgeFuel 6 1 ≤ fuelR κ z)
    (hfI : ucPullBridgeFuel 6 tS ≤ fuelI κ z)
    (hlt : ε κ r < scheme.correctProb κ (msg κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame scheme.toProtocol (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame fsig.toProtocol S fuelI) Within ε := fun hInd => by
  have hδ : 0 < (scheme.correctProb κ (msg κ) - ε κ r) / 2 := by
    have hpos : 0 < scheme.correctProb κ (msg κ) - ε κ r := tsub_pos_of_lt hlt
    positivity
  obtain ⟨guess, hle⟩ := correctProb_le_advantage_add scheme msg S κ z hδ
  have hbd := hInd κ r _ (hW guess)
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) _ _ fuelR
      (isExtQueryBounded_forgePredictEnv guess msg κ z) (dummyExtQB κ ∅) hfR,
    ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) _ S fuelI
      (isExtQueryBounded_forgePredictEnv guess msg κ z) hS hfI] at hbd
  have hcomb : (scheme.correctProb κ (msg κ) : ℝ) ≤
      (ε κ r : ℝ) + ((scheme.correctProb κ (msg κ) : ℝ) - (ε κ r : ℝ)) / 2 := by
    have := NNReal.coe_le_coe.mpr (hle.trans (add_le_add hbd le_rfl))
    push_cast [NNReal.coe_sub hlt.le] at this
    exact this
  linarith [NNReal.coe_lt_coe.mpr hlt]

/-- **Fuel-deficit sharpness separation in `ucTypedPushGame`:** against any simulator `S` that
answers a routed party query `p` in every state with zero external network queries, dropping
`fuelR k z` below `ucPullBridgeFuel bZ 1` while `fuelI k z >= ucPullBridgeFuel bZ 0` yields exact
advantage `1` on `repeatPushProbeEnv (.inl p) bZ` (even for schemes with `correctProb = 0`),
refuting every `eps k r < 1`. -/
theorem not_plainSig_typedPush_of_fuel_lt {Resource : Type*}
    (scheme : PlainSigScheme SK) (unauthKey : Bool)
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR))
    {C : Finset (Fin 2)} {p : Fin 2 × SigInput}
    {Within : ℕ → Resource → UCTest 2 SigInput SigOutput
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ bZ : ℕ} {r : Resource} {z : List Bool}
    (hS : ∀ sA, ∃ rep sA', ((S κ C).handle (.inl p)).run sA = pure (rep, sA'))
    (hW : Within κ r ⟨C, repeatPushProbeEnv (.inl p) bZ, z⟩)
    (hfR : fuelR κ z < ucPullBridgeFuel bZ 1) (hfI : ucPullBridgeFuel bZ 0 ≤ fuelI κ z)
    (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (scheme.toProtocolWith unauthKey) (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame fsig.toProtocol S fuelI) Within ε := fun hInd => by
  have hr := (eval_run_repeatPushProbeEnv_dummy (scheme.toProtocolWith unauthKey) C (.inl p)
    κ z bZ).1 (fuelR κ z) hfR
  have hi := (eval_run_repeatPushProbeEnv_of_reply fsig.toProtocol S C (.inl p)
    κ z bZ hS).2 (fuelI κ z) hfI
  have h1 : Game.advantage
      (ucTypedPushGame (scheme.toProtocolWith unauthKey) (dummyAdversary 2 _ _) fuelR
        ⟨C, repeatPushProbeEnv (.inl p) bZ, z⟩ κ)
      (ucTypedPushGame fsig.toProtocol S fuelI
        ⟨C, repeatPushProbeEnv (.inl p) bZ, z⟩ κ) = 1 := by
    rw [ucTypedPushGame, ucTypedPushGame,
      advantage_typedPushGame_of_eval_run_eq_pure hr hi]
    simp
  exact hε.not_ge (h1.symm.le.trans (hInd κ r _ hW))

end Lift

/-! ### 3. Closed non-vacuous witnesses -/

private def constSigSchemeTP : PlainSigScheme Unit where
  keyGen _ := pure ([true], ())
  sign _ _ m := pure m
  verify _ pk m s := pure (decide (pk = [true] ∧ s = m))

private def halfSigSchemeTP : PlainSigScheme Unit where
  keyGen _ := pure ([], ())
  sign _ _ _ := pure []
  verify _ _ _ _ := do
    let bits ← BitString.uniformBits 1
    pure (bits.headD false)

private def rejectSigSchemeTP : PlainSigScheme Unit where
  keyGen _ := pure ([], ())
  sign _ _ _ := pure []
  verify _ _ _ _ := pure false

private theorem halfSigSchemeTP_correctProb (κ : ℕ) (m : List Bool) :
    halfSigSchemeTP.correctProb κ m = (1 / 2 : ℝ≥0) := by
  have ht : (((BitString.uniformBits 1).eval.map fun bits : List Bool => bits.headD false) true) =
      ((2 : ℝ≥0∞)⁻¹) := by
    rw [BitString.eval_uniformBits, PMF.map_apply, tsum_eq_single [true]]
    · simp [BitString.uniformList_apply]
    · intro l hl
      by_cases hlen : l.length = 1
      · rcases l with _ | ⟨b, _ | _⟩
        · simp at hlen
        · cases b <;> simp_all
        · simp at hlen
      · simp [BitString.uniformList_apply, hlen]
  simp only [PlainSigScheme.correctProb, PlainSigScheme.correctGame, halfSigSchemeTP,
    Game.succProbability]
  change (ProbComp.eval ((fun bits : List Bool => bits.headD false) <$>
    BitString.uniformBits 1) true).toNNReal = _
  rw [ProbComp.eval_map, ht, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

-- Honest-run completion at `fuelR = 41 = ucPullBridgeFuel 10 1`.
private example :
    (run (ucTypedPushSystem constSigSchemeTP.toUnauthProtocol
        (dummyAdversary 2 _ _) ∅ (honestSigEnv (fun _ => [])) 0) [] 41).eval =
      PMF.pure (some true) := by
  rw [eval_run_honestSigEnv_typedPush constSigSchemeTP true (fun _ => []) 0 [] (by decide)]
  simp only [PlainSigScheme.correctGame, constSigSchemeTP]
  uc_norm

-- Concrete `ucTypedPushGame` refutation on fractional `halfSigSchemeTP` (`0 < 1/2 < 1`,
-- `eps = 1/4 < 1/2`, `fuelR = 25 = ucPullBridgeFuel 6 1`, `fuelI = 13 = ucPullBridgeFuel 6 0`).
private example
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR))
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S 0 ∅).handle q).run s) 0) :
    0 < halfSigSchemeTP.correctProb 0 [] ∧ halfSigSchemeTP.correctProb 0 [] < 1 ∧
      ¬ Game.IndistinguishableWithin
          (ucTypedPushGame halfSigSchemeTP.toUnauthProtocol (dummyAdversary 2 _ _) (fun _ _ => 25))
          (ucTypedPushGame fsig.toProtocol S (fun _ _ => 13))
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) :=
  ⟨by rw [halfSigSchemeTP_correctProb]; norm_num,
   by rw [halfSigSchemeTP_correctProb]; norm_num,
   not_plainSig_unauth_typedPush_indistinguishableWithin_of_lt halfSigSchemeTP (fun _ => []) S
     (r := ()) (z := []) hS trivial (by decide) (by decide)
     (by rw [halfSigSchemeTP_correctProb]; norm_num)⟩

-- Fuel-deficit separation even on `rejectSigSchemeTP` (`correctProb = 0`, `fuelR = 4 < 5`,
-- `fuelI = 3 >= 3`, `eps = 1/2 < 1`).
private example :
    let zeroSim : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
        (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR) := fun _ _ => {
      State := Unit
      init := pure ()
      handle _ _ := pure (.inl none, ()) }
    rejectSigSchemeTP.correctProb 0 [] = 0 ∧
      ¬ Game.IndistinguishableWithin
          (ucTypedPushGame rejectSigSchemeTP.toProtocol (dummyAdversary 2 _ _) (fun _ _ => 4))
          (ucTypedPushGame fsig.toProtocol zeroSim (fun _ _ => 3))
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨by
      simp only [PlainSigScheme.correctProb, PlainSigScheme.correctGame, rejectSigSchemeTP,
        Game.succProbability]
      uc_norm
      simp,
   not_plainSig_typedPush_of_fuel_lt rejectSigSchemeTP false _
     (C := ∅) (p := (0, .keyGen)) (bZ := 1) (κ := 0) (r := ()) (z := [])
     (fun _ => ⟨.inl none, (), rfl⟩) trivial (by decide) (by decide) (by norm_num)⟩

end Cslib.Crypto.Protocols.UC.TypedPush
