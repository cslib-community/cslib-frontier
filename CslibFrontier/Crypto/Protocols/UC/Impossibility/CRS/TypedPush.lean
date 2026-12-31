/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.CRS
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Typed-Push (`UC.TypedPush`) Lift of Plain-Model UC CRS Impossibility

This module lifts the plain-model UC impossibility and concrete quantitative trade-offs for `fcrs`
from `CslibFrontier.Crypto.Protocols.UC.Impossibility.CRS` into the statically typed three-role
single-token push runtime `ucTypedPushSystem` / `ucTypedPushGame`
(`CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete`).

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_honestCRSEnv_real_typedPush`: exact completion law
  for `honestCRSEnv r pred` in `ucTypedPushSystem` at sufficient fuel
  `ucPullBridgeFuel (2 * r kappa + 2) 1`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_splitCRSEnv_real_typedPush`: exact real
  product-disagreement completion law for `splitCRSEnv P r` in `ucTypedPushSystem` at sufficient
  fuel `ucPullBridgeFuel (2 * r kappa + 2) 1`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_pollBothEnv_ideal_typedPush`: exact ideal
  completion law against `fcrs 2 sample` for any external-query-bounded `pollBothEnv` at sufficient
  fuel `ucPullBridgeFuel bZ tS`.
* `Cslib.Crypto.Protocols.UC.TypedPush.disagreeProb_le_typedPush_advantage`: concrete
  `ucTypedPushGame` split-execution lower bound against `fcrs 2 sample`.
* `Cslib.Crypto.Protocols.UC.TypedPush.one_sub_maxAtom_le_typedPush_advantage`: round-independent
  concrete `ucTypedPushGame` lower bound `1 - maxAtom (sample kappa).eval <= 4 * eps kappa res`.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_plainCRS_typedPush_indistinguishableWithin_of_lt`:
  concrete `ucTypedPushGame` refutation whenever
  `4 * eps kappa res < 1 - maxAtom (sample kappa).eval`.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_plainCRS_typedPush_of_fuel_lt`: scheduler fuel-deficit
  sharpness separation on `repeatPushProbeEnv` (holding even for deterministic `constCRSProtocol`
  where `1 - maxAtom = 0`).

## Scope and model boundary

Original formalization (no cited quantitative theorem) in the embedded pull-to-push wrapper
`ucTypedPushSystem` (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not arbitrary native `PushComponent`
or `EnvComponent` participants and not polynomial-time ITM UC [Canetti2020]. Inherits the
unauthenticated-network, no-setup, static-corruption `C = empty`, call-bounded statistical model of
`Impossibility.CRS`. The `ucPullBridgeFuel` bounds are sufficient rather than per-instance minimal.

## References

* [R. Canetti and M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001],
  Section 3 (background context).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open scoped NNReal ENNReal

private theorem dummyExtQB {n : ℕ} {In Out NetQ NetR : Type} (κ : ℕ) (C : Finset (Fin n)) :
    ∀ q s, ProbOracleComp.IsQueryBounded
      ((((dummyAdversary n (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) κ C).handle q).run s)
      1 := fun q s => by
  dsimp only [dummyAdversary, StateT.run]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query q)

section Lift

variable {Msg0 Msg1 CRS : Type}

/-! ### 1. Sufficient-fuel `run` equivalences in `ucTypedPushSystem` -/

/-- Exact completion law for `honestCRSEnv r pred` in `ucTypedPushSystem` at sufficient fuel
`ucPullBridgeFuel (2 * r kappa + 2) 1 <= fuelR`. -/
theorem eval_run_honestCRSEnv_real_typedPush (P : PlainCRSProtocol Msg0 Msg1 CRS) (r : ℕ → ℕ)
    (pred : Option CRS → Option CRS → Bool) (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel (2 * r κ + 2) 1 ≤ fuelR) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) ∅
        (honestCRSEnv r pred) κ) z fuelR).eval =
      ((honestRun P κ (r κ)).eval.map fun p => pred p.1 p.2).map some := by
  rw [eval_run_ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) ∅ _ κ z
      (isExtQueryBounded_honestCRSEnv r pred κ z) (dummyExtQB κ ∅) hfuelR,
    eval_exec_real_honestCRSEnv]

/-- Exact real `C = empty` completion law for `splitCRSEnv P r` in `ucTypedPushSystem` at
sufficient fuel `ucPullBridgeFuel (2 * r kappa + 2) 1 <= fuelR`. -/
theorem eval_run_splitCRSEnv_real_typedPush [DecidableEq CRS]
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (r : ℕ → ℕ) (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel (2 * r κ + 2) 1 ≤ fuelR) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) ∅
        (splitCRSEnv P r) κ) z fuelR).eval =
      ((honestMarg0 P κ (r κ)).bind fun o0 =>
        (honestMarg1 P κ (r κ)).map fun o1 => disagreePred o0 o1).map some := by
  rw [eval_run_ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) ∅ _ κ z
      (isExtQueryBounded_splitCRSEnv P r κ z) (dummyExtQB κ ∅) hfuelR,
    eval_exec_real_splitCRSEnv]

/-- Exact ideal `C = empty` completion law for any external-query-bounded `pollBothEnv` against
`fcrs 2 sample` with a `tS`-external-query-bounded simulator `S`. -/
theorem eval_run_pollBothEnv_ideal_typedPush {AdvQ AdvR : Type}
    (sample : ℕ → ProbComp CRS)
    (S : ExecAdversary 2 Unit CRS Unit CRS AdvQ AdvR)
    (pref : ℕ → List Bool → ProbOracleComp (execSpec 2 Unit CRS AdvQ AdvR) Unit)
    (pred : Option CRS → Option CRS → Bool) (κ : ℕ) (z : List Bool) {bZ tS fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (pollBothEnv pref pred κ z) bZ)
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S κ ∅).handle q).run s) tS)
    (hfuelI : ucPullBridgeFuel bZ tS ≤ fuelI) :
    (run (ucTypedPushSystem (fcrs 2 sample).toProtocol S ∅
        (pollBothEnv pref pred) κ) z fuelI).eval =
      ((sample κ).eval.map fun c => pred (some c) (some c)).map some := by
  rw [eval_run_ucTypedPushSystem (fcrs 2 sample).toProtocol S ∅ _ κ z hZ hS hfuelI,
    eval_exec_fcrs_pollBothEnv]

/-! ### 2. Concrete `ucTypedPushGame` trade-offs and impossibilities -/

/-- **Concrete `ucTypedPushGame` split-execution lower bound:** at sufficient `ucPullBridgeFuel`,
`disagreeProb (honestMarg0 P kappa (r kappa)) (honestMarg1 P kappa (r kappa)) <= eps kappa res`. -/
theorem disagreeProb_le_typedPush_advantage [DecidableEq CRS] {Resource : Type*}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (sample : ℕ → ProbComp CRS) (r : ℕ → ℕ)
    (S : ExecAdversary 2 Unit CRS Unit CRS
      (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1)) (RoutedNetR CRS (CRSNetR Msg0 Msg1)))
    {Within : ℕ → Resource → UCTest 2 Unit CRS
      (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1)) (RoutedNetR CRS (CRSNetR Msg0 Msg1)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ tS : ℕ} {res : Resource} {z : List Bool}
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S κ ∅).handle q).run s) tS)
    (hW : Within κ res ⟨∅, splitCRSEnv P r, z⟩)
    (hfR : ucPullBridgeFuel (2 * r κ + 2) 1 ≤ fuelR κ z)
    (hfI : ucPullBridgeFuel (2 * r κ + 2) tS ≤ fuelI κ z)
    (hInd : Game.IndistinguishableWithin
      (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fcrs 2 sample).toProtocol S fuelI) Within ε) :
    disagreeProb (honestMarg0 P κ (r κ)) (honestMarg1 P κ (r κ)) ≤ ε κ res := by
  have hle := disagreeProb_le_advantage_split P sample r S κ z
  have hbd := hInd κ res _ hW
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) _ _ fuelR
      (isExtQueryBounded_splitCRSEnv P r κ z) (dummyExtQB κ ∅) hfR,
    ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) _ S fuelI
      (isExtQueryBounded_splitCRSEnv P r κ z) hS hfI] at hbd
  exact hle.trans hbd

/-- **Concrete `ucTypedPushGame` quantitative trade-off:** on any test class `Within` admitting
`honestCRSEnv r pred` and `splitCRSEnv P r` at `(kappa, res, z)` with sufficient
`ucPullBridgeFuel`, `1 - maxAtom (sample kappa).eval <= 4 * eps kappa res`. -/
theorem one_sub_maxAtom_le_typedPush_advantage [DecidableEq CRS] {Resource : Type*}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (sample : ℕ → ProbComp CRS) (r : ℕ → ℕ)
    (S : ExecAdversary 2 Unit CRS Unit CRS
      (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1)) (RoutedNetR CRS (CRSNetR Msg0 Msg1)))
    {Within : ℕ → Resource → UCTest 2 Unit CRS
      (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1)) (RoutedNetR CRS (CRSNetR Msg0 Msg1)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ tS : ℕ} {res : Resource} {z : List Bool}
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S κ ∅).handle q).run s) tS)
    (hWH : ∀ pred, Within κ res ⟨∅, honestCRSEnv r pred, z⟩)
    (hWS : Within κ res ⟨∅, splitCRSEnv P r, z⟩)
    (hfR : ucPullBridgeFuel (2 * r κ + 2) 1 ≤ fuelR κ z)
    (hfI : ucPullBridgeFuel (2 * r κ + 2) tS ≤ fuelI κ z)
    (hInd : Game.IndistinguishableWithin
      (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fcrs 2 sample).toProtocol S fuelI) Within ε) :
    1 - maxAtom (sample κ).eval ≤ 4 * ε κ res := by
  have hH (pred : Option CRS → Option CRS → Bool) :
      advantage P.toProtocol (fcrs 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
        (honestCRSEnv r pred) κ z ≤ ε κ res := by
    have hbd := hInd κ res _ (hWH pred)
    rwa [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) _ _ fuelR
        (isExtQueryBounded_honestCRSEnv r pred κ z) (dummyExtQB κ ∅) hfR,
      ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) _ S fuelI
        (isExtQueryBounded_honestCRSEnv r pred κ z) hS hfI] at hbd
  have hSplit :
      advantage P.toProtocol (fcrs 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
        (splitCRSEnv P r) κ z ≤ ε κ res := by
    have hbd := hInd κ res _ hWS
    rwa [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) _ _ fuelR
        (isExtQueryBounded_splitCRSEnv P r κ z) (dummyExtQB κ ∅) hfR,
      ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) _ S fuelI
        (isExtQueryBounded_splitCRSEnv P r κ z) hS hfI] at hbd
  exact (one_sub_maxAtom_le_advantages P sample r S κ z hH hSplit).trans (le_of_eq (by ring))

/-- **Concrete `ucTypedPushGame` refutation:** no `tS`-external-query-bounded simulator `S`
achieves error `4 * eps kappa res < 1 - maxAtom (sample kappa).eval`. -/
theorem not_plainCRS_typedPush_indistinguishableWithin_of_lt [DecidableEq CRS] {Resource : Type*}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (sample : ℕ → ProbComp CRS) (r : ℕ → ℕ)
    (S : ExecAdversary 2 Unit CRS Unit CRS
      (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1)) (RoutedNetR CRS (CRSNetR Msg0 Msg1)))
    {Within : ℕ → Resource → UCTest 2 Unit CRS
      (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1)) (RoutedNetR CRS (CRSNetR Msg0 Msg1)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ tS : ℕ} {res : Resource} {z : List Bool}
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S κ ∅).handle q).run s) tS)
    (hWH : ∀ pred, Within κ res ⟨∅, honestCRSEnv r pred, z⟩)
    (hWS : Within κ res ⟨∅, splitCRSEnv P r, z⟩)
    (hfR : ucPullBridgeFuel (2 * r κ + 2) 1 ≤ fuelR κ z)
    (hfI : ucPullBridgeFuel (2 * r κ + 2) tS ≤ fuelI κ z)
    (hlt : 4 * ε κ res < 1 - maxAtom (sample κ).eval) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fcrs 2 sample).toProtocol S fuelI) Within ε := fun hInd =>
  not_lt_of_ge (one_sub_maxAtom_le_typedPush_advantage P sample r S hS hWH hWS hfR hfI hInd) hlt

/-- **Fuel-deficit sharpness separation in `ucTypedPushGame`:** against any simulator `S` that
answers a routed party query `p` in every state with zero external network queries, dropping
`fuelR kappa z` below `ucPullBridgeFuel bZ 1` while `fuelI kappa z >= ucPullBridgeFuel bZ 0` yields
exact advantage `1` on `repeatPushProbeEnv (.inl p) bZ` (even when `1 - maxAtom = 0`), refuting
every `eps kappa res < 1`. -/
theorem not_plainCRS_typedPush_of_fuel_lt {Resource : Type*}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (sample : ℕ → ProbComp CRS)
    (S : ExecAdversary 2 Unit CRS Unit CRS
      (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1)) (RoutedNetR CRS (CRSNetR Msg0 Msg1)))
    {C : Finset (Fin 2)} {p : Fin 2 × Unit}
    {Within : ℕ → Resource → UCTest 2 Unit CRS
      (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1)) (RoutedNetR CRS (CRSNetR Msg0 Msg1)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ bZ : ℕ} {res : Resource} {z : List Bool}
    (hS : ∀ sA, ∃ rep sA', ((S κ C).handle (.inl p)).run sA = pure (rep, sA'))
    (hW : Within κ res ⟨C, repeatPushProbeEnv (.inl p) bZ, z⟩)
    (hfR : fuelR κ z < ucPullBridgeFuel bZ 1) (hfI : ucPullBridgeFuel bZ 0 ≤ fuelI κ z)
    (hε : ε κ res < 1) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fcrs 2 sample).toProtocol S fuelI) Within ε := fun hInd => by
  have hr := (eval_run_repeatPushProbeEnv_dummy P.toProtocol C (.inl p) κ z bZ).1 (fuelR κ z) hfR
  have hi := (eval_run_repeatPushProbeEnv_of_reply (fcrs 2 sample).toProtocol S C (.inl p)
    κ z bZ hS).2 (fuelI κ z) hfI
  have h1 : Game.advantage
      (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
        ⟨C, repeatPushProbeEnv (.inl p) bZ, z⟩ κ)
      (ucTypedPushGame (fcrs 2 sample).toProtocol S fuelI
        ⟨C, repeatPushProbeEnv (.inl p) bZ, z⟩ κ) = 1 := by
    rw [ucTypedPushGame, ucTypedPushGame, advantage_typedPushGame_of_eval_run_eq_pure hr hi]
    simp
  exact hε.not_ge (h1.symm.le.trans (hInd κ res _ hW))

end Lift

/-! ### 3. Closed non-vacuous witnesses -/

private def constCRSProtocolTP : PlainCRSProtocol Unit Unit Bool where
  party0 := {
    State := Unit
    init := fun _ => pure ()
    step := fun _ _ _ => pure ((), ())
    output := fun _ _ => some false }
  party1 := {
    State := Unit
    init := fun _ => pure ()
    step := fun _ _ _ => pure ((), ())
    output := fun _ _ => some false }

private def coinCRSProtocolTP : PlainCRSProtocol Bool Bool Bool where
  party0 := {
    State := Bool × Option Bool
    init := fun _ => (·, none) <$> unifBool
    step := fun _ (b, _) prev => pure (b, (b, prev.map (b ^^ ·)))
    output := fun _ (_, o) => o }
  party1 := {
    State := Bool × Option Bool
    init := fun _ => (·, none) <$> unifBool
    step := fun _ (b, _) prev => pure (b, (b, prev.map (b ^^ ·)))
    output := fun _ (_, o) => o }

private theorem maxAtom_unifBoolTP : maxAtom unifBool.eval = (1 / 2 : ℝ≥0) := by
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun b => ?_
    rw [eval_unifBool_apply, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]
  · refine (le_ciSup ⟨1, by
      rintro _ ⟨x, rfl⟩
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ x), ENNReal.coe_one]
      exact PMF.coe_le_one _ x⟩ false).trans_eq' ?_
    rw [eval_unifBool_apply, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

-- Honest-run completion on `constCRSProtocolTP` (`r = 0`, `fuelR = 9 = ucPullBridgeFuel 2 1`).
private example :
    (run (ucTypedPushSystem constCRSProtocolTP.toProtocol (dummyAdversary 2 _ _) ∅
        (honestCRSEnv (fun _ => 0) disagreePred) 0) [] 9).eval =
      PMF.pure (some false) := by
  rw [eval_run_honestCRSEnv_real_typedPush constCRSProtocolTP (fun _ => 0) disagreePred 0 []
    (by decide)]
  simp [honestRun, runPair, constCRSProtocolTP, disagreePred]

-- Concrete `ucTypedPushGame` refutation on `coinCRSProtocolTP` (`r = 2`,
-- `maxAtom unifBool = 1/2`, `4 * (1/16) = 1/4 < 1/2`, `fuelR = 25`, `fuelI = 13`).
private example
    (S : ExecAdversary 2 Unit Bool Unit Bool
      (RoutedNetQ 2 Unit (CRSNetQ Bool Bool)) (RoutedNetR Bool (CRSNetR Bool Bool)))
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S 0 ∅).handle q).run s) 0) :
    0 < maxAtom unifBool.eval ∧ maxAtom unifBool.eval < 1 ∧
      ¬ Game.IndistinguishableWithin
          (ucTypedPushGame coinCRSProtocolTP.toProtocol (dummyAdversary 2 _ _) (fun _ _ => 25))
          (ucTypedPushGame (fcrs 2 fun _ => unifBool).toProtocol S (fun _ _ => 13))
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 16 : ℝ≥0)) :=
  ⟨by rw [maxAtom_unifBoolTP]; norm_num,
   by rw [maxAtom_unifBoolTP]; norm_num,
   not_plainCRS_typedPush_indistinguishableWithin_of_lt coinCRSProtocolTP (fun _ => unifBool)
     (fun _ => 2) S (res := ()) (z := []) hS (fun _ => trivial) trivial (by decide) (by decide)
     (by rw [maxAtom_unifBoolTP, ← NNReal.coe_lt_coe, NNReal.coe_sub (by norm_num)]; norm_num)⟩

-- Fuel-deficit separation even on deterministic `constCRSProtocolTP` (`1 - maxAtom = 0`,
-- `fuelR = 4 < 5`, `fuelI = 3 >= 3`, `eps = 1/2 < 1`).
private example :
    let zeroSim : ExecAdversary 2 Unit Bool Unit Bool
        (RoutedNetQ 2 Unit (CRSNetQ Unit Unit)) (RoutedNetR Bool (CRSNetR Unit Unit)) :=
      fun _ _ => {
        State := Unit
        init := pure ()
        handle _ _ := pure (.inl none, ()) }
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame constCRSProtocolTP.toProtocol (dummyAdversary 2 _ _) (fun _ _ => 4))
        (ucTypedPushGame (fcrs 2 fun _ => pure false).toProtocol zeroSim (fun _ _ => 3))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_plainCRS_typedPush_of_fuel_lt constCRSProtocolTP (fun _ => pure false) _
    (C := ∅) (p := (0, ())) (bZ := 1) (κ := 0) (res := ()) (z := [])
    (fun _ => ⟨.inl none, (), rfl⟩) trivial (by decide) (by decide) (by norm_num)

end Cslib.Crypto.Protocols.UC.TypedPush
