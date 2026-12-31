/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.CRS
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete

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
  `4 * eps kappa res < 1 - maxAtom (sample kappa).eval` (for arbitrary `S` and `fuelI`).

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
      (isExtQueryBounded_honestCRSEnv r pred κ z) (Machine.isExtQueryBounded_id _) hfuelR,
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
      (isExtQueryBounded_splitCRSEnv P r κ z) (Machine.isExtQueryBounded_id _) hfuelR,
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

/-- **Concrete `ucTypedPushGame` split-execution lower bound:** for every simulator `S` (even
unbounded) and every ideal fuel schedule `fuelI`, at sufficient real fuel
`ucPullBridgeFuel (2 * r kappa + 2) 1 <= fuelR kappa z`,
`disagreeProb (honestMarg0 P kappa (r kappa)) (honestMarg1 P kappa (r kappa)) <= eps kappa res`. -/
theorem disagreeProb_le_typedPush_advantage [DecidableEq CRS] {Resource : Type*}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (sample : ℕ → ProbComp CRS) (r : ℕ → ℕ)
    (S : ExecAdversary 2 Unit CRS Unit CRS
      (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1)) (RoutedNetR CRS (CRSNetR Msg0 Msg1)))
    {Within : ℕ → Resource → UCTest 2 Unit CRS
      (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1)) (RoutedNetR CRS (CRSNetR Msg0 Msg1)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {res : Resource} {z : List Bool}
    (hW : Within κ res ⟨∅, splitCRSEnv P r, z⟩)
    (hfR : ucPullBridgeFuel (2 * r κ + 2) 1 ≤ fuelR κ z)
    (hInd : Game.IndistinguishableWithin
      (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fcrs 2 sample).toProtocol S fuelI) Within ε) :
    disagreeProb (honestMarg0 P κ (r κ)) (honestMarg1 P κ (r κ)) ≤ ε κ res := by
  have hbd := hInd κ res _ hW
  have hid : ucTypedPushGame (fcrs 2 sample).toProtocol S fuelI ⟨∅, splitCRSEnv P r, z⟩ κ =
      PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false (fcrs 2 sample).toProtocol S ∅
      (splitCRSEnv P r) κ z (eval_exec_fcrs_splitCRSEnv P sample S r κ z) (fuelI κ z)
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) _ (dummyAdversary 2 _ _) fuelR
      (isExtQueryBounded_splitCRSEnv P r κ z) (Machine.isExtQueryBounded_id _) hfR,
    hid, Game.advantage_pure_false] at hbd
  exact (succProbability_exec_real_splitCRSEnv P r κ z).symm.le.trans hbd

/-- **Concrete `ucTypedPushGame` quantitative trade-off:** for every simulator `S` (even unbounded)
and every ideal fuel schedule `fuelI`, on any test class `Within` admitting `honestCRSEnv r pred`
and `splitCRSEnv P r` at `(kappa, res, z)` with sufficient real fuel
`ucPullBridgeFuel (2 * r kappa + 2) 1 <= fuelR kappa z`,
`1 - maxAtom (sample kappa).eval <= 4 * eps kappa res`. -/
theorem one_sub_maxAtom_le_typedPush_advantage [DecidableEq CRS] {Resource : Type*}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (sample : ℕ → ProbComp CRS) (r : ℕ → ℕ)
    (S : ExecAdversary 2 Unit CRS Unit CRS
      (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1)) (RoutedNetR CRS (CRSNetR Msg0 Msg1)))
    {Within : ℕ → Resource → UCTest 2 Unit CRS
      (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1)) (RoutedNetR CRS (CRSNetR Msg0 Msg1)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {res : Resource} {z : List Bool}
    (hWH : ∀ pred, Within κ res ⟨∅, honestCRSEnv r pred, z⟩)
    (hWS : Within κ res ⟨∅, splitCRSEnv P r, z⟩)
    (hfR : ucPullBridgeFuel (2 * r κ + 2) 1 ≤ fuelR κ z)
    (hInd : Game.IndistinguishableWithin
      (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fcrs 2 sample).toProtocol S fuelI) Within ε) :
    1 - maxAtom (sample κ).eval ≤ 4 * ε κ res := by
  have hdis := disagreeProb_le_typedPush_advantage P sample r S hWS hfR hInd
  have hsum_some (μ : PMF (Option CRS)) : someProb μ + (μ none).toNNReal = 1 := by
    rw [← ENNReal.coe_inj, ENNReal.coe_add, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
      someProb, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    have h1 : (μ.map Option.isSome) false = μ none := by
      rw [PMF.map_apply, tsum_eq_single none]
      · simp
      · rintro (_ | c) hx <;> simp_all
    simpa [tsum_bool, h1] using (μ.map Option.isSome).tsum_coe
  have hnone (side : Fin 2) :
      1 ≤ someProb (if side = 0 then honestMarg0 P κ (r κ) else honestMarg1 P κ (r κ)) +
        ε κ res := by
    let pred : Option CRS → Option CRS → Bool := fun o0 o1 => !(if side = 0 then o0 else o1).isSome
    have hbd := hInd κ res _ (hWH pred)
    have hfalse : (UC.exec (fcrs 2 sample).toProtocol S ∅ (honestCRSEnv r pred) κ z).eval =
        PMF.pure false := by
      rw [eval_exec_fcrs_honestCRSEnv]
      by_cases hs : side = 0 <;>
        simp only [pred, hs, ↓reduceIte, Option.isSome_some, Bool.not_true]
      all_goals exact PMF.map_const _ false
    have hid : ucTypedPushGame (fcrs 2 sample).toProtocol S fuelI
        ⟨∅, honestCRSEnv r pred, z⟩ κ = PMF.pure false :=
      eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false _ S ∅ _ κ z hfalse (fuelI κ z)
    rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) _ (dummyAdversary 2 _ _) fuelR
        (isExtQueryBounded_honestCRSEnv r pred κ z) (Machine.isExtQueryBounded_id _) hfR,
      hid, Game.advantage_pure_false, ucGame, eval_exec_real_honestCRSEnv] at hbd
    have heq : Game.succProbability ((honestRun P κ (r κ)).eval.map fun p => pred p.1 p.2) =
        ((if side = 0 then honestMarg0 P κ (r κ) else honestMarg1 P κ (r κ)) none).toNNReal := by
      by_cases hs : side = 0
      · simp only [pred, hs, ↓reduceIte, honestMarg0, Game.succProbability, PMF.map_apply]
        exact congrArg ENNReal.toNNReal (tsum_congr fun p => by cases p.1 <;> simp [eq_comm])
      · simp only [pred, hs, ↓reduceIte, honestMarg1, Game.succProbability, PMF.map_apply]
        exact congrArg ENNReal.toNNReal (tsum_congr fun p => by cases p.2 <;> simp [eq_comm])
    rw [heq] at hbd
    exact (hsum_some _).symm.le.trans (by gcongr)
  have hpt (c : CRS) :
      (honestMarg1 P κ (r κ) (some c)).toNNReal ≤ ((sample κ).eval c).toNNReal + ε κ res := by
    let pred : Option CRS → Option CRS → Bool := fun _ o1 => decide (o1 = some c)
    have hbd := hInd κ res _ (hWH pred)
    rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) _ (dummyAdversary 2 _ _) fuelR
        (isExtQueryBounded_honestCRSEnv r pred κ z) (Machine.isExtQueryBounded_id _) hfR,
      ucGame, eval_exec_real_honestCRSEnv] at hbd
    have hreal : Game.succProbability ((honestRun P κ (r κ)).eval.map fun p => pred p.1 p.2) =
        (honestMarg1 P κ (r κ) (some c)).toNNReal := by
      simp [pred, Game.succProbability, honestMarg1, PMF.map_apply, eq_comm]
    have hideal_le :
        Game.succProbability (ucTypedPushGame (fcrs 2 sample).toProtocol S fuelI
          ⟨∅, honestCRSEnv r pred, z⟩ κ) ≤ ((sample κ).eval c).toNNReal := by
      rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
        ENNReal.coe_toNNReal (PMF.apply_ne_top _ c), ucTypedPushGame, eval_typedPushGame_true]
      refine (eval_run_ucTypedPushSystem_some_le _ S ∅ _ κ z (fuelI κ z) true).trans_eq ?_
      rw [eval_exec_fcrs_honestCRSEnv, PMF.map_apply,
        tsum_eq_single c (fun _ hx => by simp [pred, hx])]
      simp [pred]
    exact hreal.symm.le.trans ((Game.succProbability_le_add_of_advantage_le hbd).trans (by gcongr))
  refine (one_sub_maxAtom_le_disagreeProb_add (honestMarg0 P κ (r κ)) (honestMarg1 P κ (r κ))
    (sample κ).eval (by simpa using hnone 0) (by simpa using hnone 1) hpt).trans ?_
  calc ε κ res + ε κ res + ε κ res + disagreeProb (honestMarg0 P κ (r κ)) (honestMarg1 P κ (r κ))
      ≤ ε κ res + ε κ res + ε κ res + ε κ res := by gcongr
    _ = 4 * ε κ res := by ring

/-- **Concrete `ucTypedPushGame` refutation:** no simulator `S` (even unbounded, and at any ideal
fuel schedule `fuelI`) achieves error `4 * eps kappa res < 1 - maxAtom (sample kappa).eval`. -/
theorem not_plainCRS_typedPush_indistinguishableWithin_of_lt [DecidableEq CRS] {Resource : Type*}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (sample : ℕ → ProbComp CRS) (r : ℕ → ℕ)
    (S : ExecAdversary 2 Unit CRS Unit CRS
      (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1)) (RoutedNetR CRS (CRSNetR Msg0 Msg1)))
    {Within : ℕ → Resource → UCTest 2 Unit CRS
      (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1)) (RoutedNetR CRS (CRSNetR Msg0 Msg1)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {res : Resource} {z : List Bool}
    (hWH : ∀ pred, Within κ res ⟨∅, honestCRSEnv r pred, z⟩)
    (hWS : Within κ res ⟨∅, splitCRSEnv P r, z⟩)
    (hfR : ucPullBridgeFuel (2 * r κ + 2) 1 ≤ fuelR κ z)
    (hlt : 4 * ε κ res < 1 - maxAtom (sample κ).eval) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fcrs 2 sample).toProtocol S fuelI) Within ε := fun hInd =>
  not_lt_of_ge (one_sub_maxAtom_le_typedPush_advantage P sample r S hWH hWS hfR hInd) hlt

end Lift

/-! ### 3. Closed non-vacuous witnesses -/

private def constCRSProtocol : PlainCRSProtocol Unit Unit Bool where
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

private def coinCRSProtocol : PlainCRSProtocol Bool Bool Bool where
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

private theorem maxAtom_unifBool : maxAtom unifBool.eval = (1 / 2 : ℝ≥0) := by
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun b => ?_
    rw [eval_unifBool_apply, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]
  · refine (le_ciSup ⟨1, by
      rintro _ ⟨x, rfl⟩
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ x), ENNReal.coe_one]
      exact PMF.coe_le_one _ x⟩ false).trans_eq' ?_
    rw [eval_unifBool_apply, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

-- Honest-run completion on `constCRSProtocol` (`r = 0`, `fuelR = 9 = ucPullBridgeFuel 2 1`).
private example :
    (run (ucTypedPushSystem constCRSProtocol.toProtocol (dummyAdversary 2 _ _) ∅
        (honestCRSEnv (fun _ => 0) disagreePred) 0) [] 9).eval =
      PMF.pure (some false) := by
  rw [eval_run_honestCRSEnv_real_typedPush constCRSProtocol (fun _ => 0) disagreePred 0 []
    (by decide)]
  simp [honestRun, runPair, constCRSProtocol, disagreePred]

-- Concrete `ucTypedPushGame` refutation on `coinCRSProtocol` (`r = 2`,
-- `maxAtom unifBool = 1/2`, `4 * (1/16) = 1/4 < 1/2`, `fuelR = 25`, arbitrary `S` and `fuelI`).
private example
    (S : ExecAdversary 2 Unit Bool Unit Bool
      (RoutedNetQ 2 Unit (CRSNetQ Bool Bool)) (RoutedNetR Bool (CRSNetR Bool Bool)))
    (fuelI : ℕ → List Bool → ℕ) :
    0 < maxAtom unifBool.eval ∧ maxAtom unifBool.eval < 1 ∧
      ¬ Game.IndistinguishableWithin
          (ucTypedPushGame coinCRSProtocol.toProtocol (dummyAdversary 2 _ _) (fun _ _ => 25))
          (ucTypedPushGame (fcrs 2 fun _ => unifBool).toProtocol S fuelI)
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 16 : ℝ≥0)) :=
  ⟨by
    rw [maxAtom_unifBool]
    norm_num, by
    rw [maxAtom_unifBool]
    norm_num,
   not_plainCRS_typedPush_indistinguishableWithin_of_lt coinCRSProtocol (fun _ => unifBool)
     (fun _ => 2) S (κ := 0) (res := ()) (z := []) (fun _ => trivial) trivial (by decide) (by
       rw [maxAtom_unifBool, ← NNReal.coe_lt_coe, NNReal.coe_sub (by norm_num)]
       norm_num)⟩

end Cslib.Crypto.Protocols.UC.TypedPush
