/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.StringOT
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval

/-!
# Typed-Push (`UC.TypedPush`) Lift of Plain-Model UC String-OT Impossibility

This module lifts the plain-model UC impossibility and concrete quantitative trade-off for
fixed-length 1-out-of-2 string oblivious transfer (`fotFixedLen len`) from
`CslibFrontier.Crypto.Protocols.UC.Impossibility.StringOT` into the statically typed three-role
single-token push runtime `ucTypedPushSystem` / `ucTypedPushGame`
(`CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete`).

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_honestStringOTEnv_typedPush`: exact completion
  law for `honestStringOTEnv len b` in `ucTypedPushSystem` at sufficient fuel
  `ucPullBridgeFuel (4 * n + 7) 1`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_corruptStringOTSenderEnv_real_typedPush`: exact
  real `C = {0}` completion law for `corruptStringOTSenderEnv` in `ucTypedPushSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_corruptStringOTSenderEnv_ideal_typedPush_eq`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_corruptStringOTReceiverEnv_typedPush_eq`:
  pull-to-push run equivalences at sufficient `ucPullBridgeFuel`.
* `Cslib.Crypto.Protocols.UC.TypedPush.acceptProb_add_le_typedPush_fotFixedLen`: general concrete
  `ucTypedPushGame` trade-off with separate `C = {0}` and `C = {1}` simulators, resource
  predicates, error bounds, and fuel schedules.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_plainStringOT_typedPush_indistinguishableWithin_of_lt`:
  concrete refutation of `Game.IndistinguishableWithin` in `ucTypedPushGame` below the
  `1 + 2 ^ (-len k)` trade-off barrier.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_plainStringOT_typedPush_of_fuel_lt`: scheduler
  fuel-deficit sharpness separation on `repeatPushProbeEnv` (holding even at `len = fun _ => 0`,
  where the statistical impossibility does not apply).

## Scope and model boundary

Original formalization (no cited quantitative theorem) in the embedded pull-to-push wrapper
`ucTypedPushSystem` (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not arbitrary native
`PushComponent` or `EnvComponent` participants and not polynomial-time ITM UC [Canetti2020].
Inherits the fixed `n`-exchange alternating plain-model interface `PlainStringOT n`, static
corruption `C : Finset (Fin 2)`, and call-bounded statistical model of `Impossibility.StringOT`.
The `ucPullBridgeFuel` bounds are sufficient rather than per-instance minimal.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Section 4.
* R. Canetti, E. Kushilevitz, Y. Lindell, *On the Limitations of Universally Composable Two-Party
  Computation without Set-up Assumptions*, EUROCRYPT 2003.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open scoped NNReal

private theorem probQB_of_oracleQB {ι : Type} {spec : ι → Type} {α : Type}
    {m : ProbOracleComp spec α} {b : ℕ} (h : OracleComp.IsQueryBounded m b) :
    ProbOracleComp.IsQueryBounded m b :=
  h.of_le fun q => by cases q <;> simp

private theorem advExtQB_of_isBounded {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR} {κ t : ℕ} {C : Finset (Fin n)}
    (hA : (A κ C).IsBounded t) :
    ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) t :=
  fun q s => probQB_of_oracleQB (hA.2 q s)

private theorem dummyExtQB {n : ℕ} {In Out NetQ NetR : Type} (κ : ℕ) (C : Finset (Fin n)) :
    ∀ q s, ProbOracleComp.IsQueryBounded
      ((((dummyAdversary n (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) κ C).handle q).run s)
      1 := fun q s => by
  dsimp only [dummyAdversary, StateT.run]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query q)

section Lift

variable {n : ℕ} {SState RState InitMsg RMsg SMsg : Type}
  [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]

/-! ### 1. Sufficient-fuel `run` equivalences in `ucTypedPushSystem` -/

/-- Exact completion law for `honestStringOTEnv len b` in `ucTypedPushSystem` at sufficient fuel
`ucPullBridgeFuel (4 * n + 7) 1 <= fuelR`. -/
theorem eval_run_honestStringOTEnv_typedPush
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (b : Bool) (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel (4 * n + 7) 1 ≤ fuelR) :
    (run (ucTypedPushSystem (scheme.toProtocol len) (dummyAdversary 2 _ _) ∅
        (honestStringOTEnv len b) κ) z fuelR).eval = (scheme.acceptGame len κ b).map some := by
  rw [eval_run_ucTypedPushSystem (scheme.toProtocol len) (dummyAdversary 2 _ _) ∅ _ κ z
      (probQB_of_oracleQB (isQueryBounded_honestStringOTEnv len b κ z)) (dummyExtQB κ ∅) hfuelR,
    eval_exec_honestStringOTEnv]

/-- Exact real `C = {0}` completion law for `corruptStringOTSenderEnv` in `ucTypedPushSystem` at
sufficient fuel `ucPullBridgeFuel ((n + 1) * pS + 2 * n + 5) 1 <= fuelR`. -/
theorem eval_run_corruptStringOTSenderEnv_real_typedPush
    {scheme : PlainStringOT n SState RState InitMsg RMsg SMsg} {len : ℕ → ℕ}
    {κ pS fuelR : ℕ} (hS : scheme.SenderBoundedAt κ pS) (b : Bool) (z : List Bool)
    (hfuelR : ucPullBridgeFuel ((n + 1) * pS + 2 * n + 5) 1 ≤ fuelR) :
    (run (ucTypedPushSystem (scheme.toProtocol len) (dummyAdversary 2 _ _) {0}
        (corruptStringOTSenderEnv scheme len b) κ) z fuelR).eval =
      (scheme.acceptGame len κ b).map some := by
  rw [eval_run_ucTypedPushSystem (scheme.toProtocol len) (dummyAdversary 2 _ _) {0} _ κ z
      (probQB_of_oracleQB (isQueryBounded_corruptStringOTSenderEnv hS len b z))
      (dummyExtQB κ {0}) hfuelR,
    eval_exec_real_corruptStringOTSenderEnv]

omit [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg] in
/-- Pull-to-push ideal `C = {0}` run equality for `corruptStringOTSenderEnv` against
`fotFixedLen len` with a `tS`-bounded simulator `S0`. -/
theorem eval_run_corruptStringOTSenderEnv_ideal_typedPush_eq
    {scheme : PlainStringOT n SState RState InitMsg RMsg SMsg}
    (S₀ : PlainStringOTSim n InitMsg RMsg SMsg) {len : ℕ → ℕ}
    {κ pS tS fuelI : ℕ} (hS : scheme.SenderBoundedAt κ pS) (hS₀ : (S₀ κ {0}).IsBounded tS)
    (b : Bool) (z : List Bool)
    (hfuelI : ucPullBridgeFuel ((n + 1) * pS + 2 * n + 5) tS ≤ fuelI) :
    (run (ucTypedPushSystem (fotFixedLen len).toProtocol S₀ {0}
        (corruptStringOTSenderEnv scheme len b) κ) z fuelI).eval =
      (UC.exec (fotFixedLen len).toProtocol S₀ {0}
        (corruptStringOTSenderEnv scheme len b) κ z).eval.map some :=
  eval_run_ucTypedPushSystem (fotFixedLen len).toProtocol S₀ {0} _ κ z
    (probQB_of_oracleQB (isQueryBounded_corruptStringOTSenderEnv hS len b z))
    (advExtQB_of_isBounded hS₀) hfuelI

/-- Pull-to-push real and ideal `C = {1}` run equalities for `corruptStringOTReceiverEnv S0 len`
when `S0 k {0}` is `tS`-bounded and `S1 k {1}` is `tS1`-external-query-bounded. -/
theorem eval_run_corruptStringOTReceiverEnv_typedPush_eq
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (S₀ S₁ : PlainStringOTSim n InitMsg RMsg SMsg) (len : ℕ → ℕ)
    {κ tS tS₁ fuelR fuelI : ℕ} (hS₀ : (S₀ κ {0}).IsBounded tS)
    (hS₁ : ∀ q s, ProbOracleComp.IsQueryBounded (((S₁ κ {1}).handle q).run s) tS₁) (z : List Bool)
    (hfuelR : ucPullBridgeFuel ((2 * n + 2) * tS + 2 * n + 4) 1 ≤ fuelR)
    (hfuelI : ucPullBridgeFuel ((2 * n + 2) * tS + 2 * n + 4) tS₁ ≤ fuelI) :
    (run (ucTypedPushSystem (scheme.toProtocol len) (dummyAdversary 2 _ _) {1}
        (corruptStringOTReceiverEnv S₀ len) κ) z fuelR).eval =
      (UC.exec (scheme.toProtocol len) (dummyAdversary 2 _ _) {1}
        (corruptStringOTReceiverEnv S₀ len) κ z).eval.map some ∧
    (run (ucTypedPushSystem (fotFixedLen len).toProtocol S₁ {1}
        (corruptStringOTReceiverEnv S₀ len) κ) z fuelI).eval =
      (UC.exec (fotFixedLen len).toProtocol S₁ {1}
        (corruptStringOTReceiverEnv S₀ len) κ z).eval.map some :=
  ⟨eval_run_ucTypedPushSystem (scheme.toProtocol len) (dummyAdversary 2 _ _) {1} _ κ z
      (probQB_of_oracleQB (isQueryBounded_corruptStringOTReceiverEnv hS₀ len z))
      (dummyExtQB κ {1}) hfuelR,
   eval_run_ucTypedPushSystem (fotFixedLen len).toProtocol S₁ {1} _ κ z
      (probQB_of_oracleQB (isQueryBounded_corruptStringOTReceiverEnv hS₀ len z))
      hS₁ hfuelI⟩

/-! ### 2. Concrete `ucTypedPushGame` trade-off and impossibility -/

/-- **Concrete `ucTypedPushGame` plain-model string-OT trade-off:** given separate `C = {0}` and
`C = {1}` `ucTypedPushGame` indistinguishability hypotheses covering `corruptStringOTSenderEnv`
(on `false` and `true`) and `corruptStringOTReceiverEnv S0 len` at sufficient `ucPullBridgeFuel`,
`acceptProb false + acceptProb true <= 1 + 2 ^ (-len k) + 2 * eps0 k r0 + eps1 k r1`. -/
theorem acceptProb_add_le_typedPush_fotFixedLen {R₀ R₁ : Type*}
    {scheme : PlainStringOT n SState RState InitMsg RMsg SMsg}
    {S₀ S₁ : PlainStringOTSim n InitMsg RMsg SMsg} {len : ℕ → ℕ}
    {Within₀ : ℕ → R₀ → UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) (PlainStringOTNetQ n InitMsg RMsg SMsg))
      (RoutedNetR (OTOutput (List Bool)) (PlainStringOTNetR InitMsg RMsg SMsg)) → Prop}
    {Within₁ : ℕ → R₁ → UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) (PlainStringOTNetQ n InitMsg RMsg SMsg))
      (RoutedNetR (OTOutput (List Bool)) (PlainStringOTNetR InitMsg RMsg SMsg)) → Prop}
    {fuelR₀ fuelI₀ fuelR₁ fuelI₁ : ℕ → List Bool → ℕ}
    {ε₀ : ℕ → R₀ → ℝ≥0} {ε₁ : ℕ → R₁ → ℝ≥0}
    {κ pS tS tS₁ : ℕ} {r₀ : R₀} {r₁ : R₁} {z : List Bool}
    (hS : scheme.SenderBoundedAt κ pS) (hS₀ : (S₀ κ {0}).IsBounded tS)
    (hS₁ : ∀ q s, ProbOracleComp.IsQueryBounded (((S₁ κ {1}).handle q).run s) tS₁)
    (hwF : Within₀ κ r₀ ⟨{0}, corruptStringOTSenderEnv scheme len false, z⟩)
    (hwT : Within₀ κ r₀ ⟨{0}, corruptStringOTSenderEnv scheme len true, z⟩)
    (hwR : Within₁ κ r₁ ⟨{1}, corruptStringOTReceiverEnv S₀ len, z⟩)
    (hfR₀ : ucPullBridgeFuel ((n + 1) * pS + 2 * n + 5) 1 ≤ fuelR₀ κ z)
    (hfI₀ : ucPullBridgeFuel ((n + 1) * pS + 2 * n + 5) tS ≤ fuelI₀ κ z)
    (hfR₁ : ucPullBridgeFuel ((2 * n + 2) * tS + 2 * n + 4) 1 ≤ fuelR₁ κ z)
    (hfI₁ : ucPullBridgeFuel ((2 * n + 2) * tS + 2 * n + 4) tS₁ ≤ fuelI₁ κ z)
    (h0 : Game.IndistinguishableWithin
      (ucTypedPushGame (scheme.toProtocol len) (dummyAdversary 2 _ _) fuelR₀)
      (ucTypedPushGame (fotFixedLen len).toProtocol S₀ fuelI₀) Within₀ ε₀)
    (h1 : Game.IndistinguishableWithin
      (ucTypedPushGame (scheme.toProtocol len) (dummyAdversary 2 _ _) fuelR₁)
      (ucTypedPushGame (fotFixedLen len).toProtocol S₁ fuelI₁) Within₁ ε₁) :
    (scheme.acceptProb len κ false : ℝ) + scheme.acceptProb len κ true ≤
      1 + (2⁻¹ : ℝ) ^ (len κ) + 2 * ε₀ κ r₀ + ε₁ κ r₁ := by
  have htr := acceptProb_add_le_one_add_inv_two_pow_add_advantage scheme S₀ S₁ len κ z
  have hs (b : Bool) (hw : Within₀ κ r₀ ⟨{0}, corruptStringOTSenderEnv scheme len b, z⟩) :
      (advantage (scheme.toProtocol len) (fotFixedLen len).toProtocol
        (dummyAdversary 2 _ _) S₀ {0} (corruptStringOTSenderEnv scheme len b) κ z : ℝ) ≤
        ε₀ κ r₀ := by
    have hq := probQB_of_oracleQB (isQueryBounded_corruptStringOTSenderEnv hS len b z)
    have h := h0 κ r₀ _ hw
    rw [ucTypedPushGame_eq_ucGame (test := ⟨{0}, _, z⟩) _ _ fuelR₀ hq (dummyExtQB κ {0}) hfR₀,
      ucTypedPushGame_eq_ucGame (test := ⟨{0}, _, z⟩) _ S₀ fuelI₀ hq
        (advExtQB_of_isBounded hS₀) hfI₀] at h
    exact NNReal.coe_le_coe.mpr h
  have hr : (advantage (scheme.toProtocol len) (fotFixedLen len).toProtocol
        (dummyAdversary 2 _ _) S₁ {1} (corruptStringOTReceiverEnv S₀ len) κ z : ℝ) ≤
        ε₁ κ r₁ := by
    have hq := probQB_of_oracleQB (isQueryBounded_corruptStringOTReceiverEnv hS₀ len z)
    have h := h1 κ r₁ _ hwR
    rw [ucTypedPushGame_eq_ucGame (test := ⟨{1}, _, z⟩) _ _ fuelR₁ hq (dummyExtQB κ {1}) hfR₁,
      ucTypedPushGame_eq_ucGame (test := ⟨{1}, _, z⟩) _ S₁ fuelI₁ hq hS₁ hfI₁] at h
    exact NNReal.coe_le_coe.mpr h
  linarith [hs false hwF, hs true hwT, hr]

/-- **Single-simulator `ucTypedPushGame` refutation:** on any test class `Within` admitting the
two `C = {0}` tests and the straight-line `C = {1}` test at `(k, r, z)` with sufficient fuel, no
simulator `S` achieves error `eps k r` strictly below `(acceptProb false + acceptProb true - 1 -
2 ^ (-len k)) / 3`. -/
theorem not_plainStringOT_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    {scheme : PlainStringOT n SState RState InitMsg RMsg SMsg}
    (S : PlainStringOTSim n InitMsg RMsg SMsg) {len : ℕ → ℕ}
    {Within : ℕ → Resource → UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) (PlainStringOTNetQ n InitMsg RMsg SMsg))
      (RoutedNetR (OTOutput (List Bool)) (PlainStringOTNetR InitMsg RMsg SMsg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ pS tS : ℕ} {r : Resource} {z : List Bool}
    (hS : scheme.SenderBoundedAt κ pS) (hSim₀ : (S κ {0}).IsBounded tS)
    (hSim₁ : ∀ q s, ProbOracleComp.IsQueryBounded (((S κ {1}).handle q).run s) tS)
    (hwF : Within κ r ⟨{0}, corruptStringOTSenderEnv scheme len false, z⟩)
    (hwT : Within κ r ⟨{0}, corruptStringOTSenderEnv scheme len true, z⟩)
    (hwR : Within κ r ⟨{1}, corruptStringOTReceiverEnv S len, z⟩)
    (hfR : ucPullBridgeFuel (max ((n + 1) * pS + 2 * n + 5) ((2 * n + 2) * tS + 2 * n + 4)) 1 ≤
      fuelR κ z)
    (hfI : ucPullBridgeFuel (max ((n + 1) * pS + 2 * n + 5) ((2 * n + 2) * tS + 2 * n + 4)) tS ≤
      fuelI κ z)
    (hlt : 1 + (2⁻¹ : ℝ) ^ (len κ) + 3 * (ε κ r : ℝ) <
      (scheme.acceptProb len κ false : ℝ) + scheme.acceptProb len κ true) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (scheme.toProtocol len) (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fotFixedLen len).toProtocol S fuelI) Within ε := fun hInd => by
  have hb := acceptProb_add_le_typedPush_fotFixedLen hS hSim₀ hSim₁ hwF hwT hwR
    ((ucPullBridgeFuel_mono (le_max_left _ _) le_rfl).trans hfR)
    ((ucPullBridgeFuel_mono (le_max_left _ _) le_rfl).trans hfI)
    ((ucPullBridgeFuel_mono (le_max_right _ _) le_rfl).trans hfR)
    ((ucPullBridgeFuel_mono (le_max_right _ _) le_rfl).trans hfI)
    hInd hInd
  linarith

/-- **Fuel-deficit sharpness separation in `ucTypedPushGame`:** against any simulator `S` that
answers a routed party query `p` in every state with zero external network queries, dropping
`fuelR k z` below `ucPullBridgeFuel bZ 1` while `fuelI k z >= ucPullBridgeFuel bZ 0` yields exact
advantage `1` on `repeatPushProbeEnv (.inl p) bZ` (even at `len = fun _ => 0`), refuting every
`eps k r < 1`. -/
theorem not_plainStringOT_typedPush_of_fuel_lt {Resource : Type*}
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (S : PlainStringOTSim n InitMsg RMsg SMsg) (len : ℕ → ℕ)
    {C : Finset (Fin 2)} {p : Fin 2 × OTInput (List Bool)}
    {Within : ℕ → Resource → UCTest 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) (PlainStringOTNetQ n InitMsg RMsg SMsg))
      (RoutedNetR (OTOutput (List Bool)) (PlainStringOTNetR InitMsg RMsg SMsg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ bZ : ℕ} {r : Resource} {z : List Bool}
    (hS : ∀ sA, ∃ rep sA', ((S κ C).handle (.inl p)).run sA = pure (rep, sA'))
    (hW : Within κ r ⟨C, repeatPushProbeEnv (.inl p) bZ, z⟩)
    (hfR : fuelR κ z < ucPullBridgeFuel bZ 1) (hfI : ucPullBridgeFuel bZ 0 ≤ fuelI κ z)
    (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (scheme.toProtocol len) (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fotFixedLen len).toProtocol S fuelI) Within ε := fun hInd => by
  have hr := (eval_run_repeatPushProbeEnv_dummy (scheme.toProtocol len) C (.inl p) κ z bZ).1
    (fuelR κ z) hfR
  have hi := (eval_run_repeatPushProbeEnv_of_reply (fotFixedLen len).toProtocol S C (.inl p)
    κ z bZ hS).2 (fuelI κ z) hfI
  have h1 : Game.advantage
      (ucTypedPushGame (scheme.toProtocol len) (dummyAdversary 2 _ _) fuelR
        ⟨C, repeatPushProbeEnv (.inl p) bZ, z⟩ κ)
      (ucTypedPushGame (fotFixedLen len).toProtocol S fuelI
        ⟨C, repeatPushProbeEnv (.inl p) bZ, z⟩ κ) = 1 := by
    rw [ucTypedPushGame, ucTypedPushGame,
      advantage_typedPushGame_of_eval_run_eq_pure hr hi]
    simp
  exact hε.not_ge (h1.symm.le.trans (hInd κ r _ hW))

end Lift

/-! ### 3. Closed non-vacuous witnesses -/

-- Honest-run completion at `n = 1, len = 2` (`bZ = 11`, `fuelR = 45`).
private example :
    (run (ucTypedPushSystem (trivialPlainStringOT.toProtocol (fun _ => 2))
        (dummyAdversary 2 _ _) ∅ (honestStringOTEnv (fun _ => 2) true) 0) [] 45).eval =
      PMF.pure (some true) := by
  rw [eval_run_honestStringOTEnv_typedPush trivialPlainStringOT (fun _ => 2) true 0 [] (by decide)]
  have h := trivialPlainStringOT_perfectlyComplete (fun _ => 2) 0 true
  rw [PlainStringOT.acceptProb, Game.succProbability_eq_one_iff] at h
  rw [h, PMF.pure_map]

-- Concrete `ucTypedPushGame` refutation for `trivialPlainStringOT` at `n = 1, len = 2, eps = 1/5`
-- (`1 + 1/4 + 3/5 = 37/20 < 2`).
private example (S : PlainStringOTSim 1 Unit Bool (List Bool × List Bool))
    (hS₀ : (S 0 {0}).IsBounded 0)
    (hS₁ : ∀ q s, ProbOracleComp.IsQueryBounded (((S 0 {1}).handle q).run s) 0) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (trivialPlainStringOT.toProtocol (fun _ => 2))
          (dummyAdversary 2 _ _) (fun _ _ => 29))
        (ucTypedPushGame (fotFixedLen (fun _ => 2)).toProtocol S (fun _ _ => 15))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 5 : ℝ≥0)) :=
  not_plainStringOT_typedPush_indistinguishableWithin_of_lt S (r := ()) (z := [])
    (trivialPlainStringOT_senderBoundedAt 0) hS₀ hS₁ trivial trivial trivial
    (by decide) (by decide)
    (by
      rw [trivialPlainStringOT_perfectlyComplete (fun _ => 2) 0 false,
        trivialPlainStringOT_perfectlyComplete (fun _ => 2) 0 true]
      norm_num)

-- Fuel-deficit separation even at `len = fun _ => 0` (`fuelR = 4 < 5`, `fuelI = 3 >= 3`).
private example :
    let zeroSim : PlainStringOTSim 1 Unit Bool (List Bool × List Bool) := fun _ _ => {
      State := Unit
      init := pure ()
      handle _ _ := pure (.inl none, ()) }
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (trivialPlainStringOT.toProtocol (fun _ => 0))
          (dummyAdversary 2 _ _) (fun _ _ => 4))
        (ucTypedPushGame (fotFixedLen (fun _ => 0)).toProtocol zeroSim (fun _ _ => 3))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_plainStringOT_typedPush_of_fuel_lt trivialPlainStringOT _ (fun _ => 0)
    (C := ∅) (p := (0, .query)) (bZ := 1) (κ := 0) (r := ()) (z := [])
    (fun _ => ⟨.inl none, (), rfl⟩) trivial (by decide) (by decide) (by norm_num)

end Cslib.Crypto.Protocols.UC.TypedPush
