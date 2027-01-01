/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.StringOT
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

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
  `ucPullBridgeFuel (4 * n + 5) 1`.
* `Cslib.Crypto.Protocols.UC.TypedPush.acceptProb_add_le_typedPush_fotFixedLen`: general concrete
  `ucTypedPushGame` trade-off with separate `C = {0}` and `C = {1}` simulators, resource
  predicates, error bounds, and fuel schedules, requiring only external-query bounds on the
  simulators (`Machine.IsExtQueryBounded`) and no sender call bound.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_plainStringOT_typedPush_indistinguishableWithin_of_lt`:
  concrete refutation of `Game.IndistinguishableWithin` in `ucTypedPushGame` below the
  `1 + 2 ^ (-len k)` trade-off barrier.

## Scope and model boundary

Original formalization (no cited quantitative theorem) in the embedded pull-to-push wrapper
`ucTypedPushSystem` (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not arbitrary native
`PushComponent` or `EnvComponent` participants and not polynomial-time ITM UC [Canetti2020].
Inherits the fixed `n`-exchange alternating plain-model interface `PlainStringOT n`, static
corruption `C : Finset (Fin 2)`, and call-bounded statistical model of `Impossibility.StringOT`.
The `ucPullBridgeFuel` bounds count external queries only (private `ProbOracleComp.sample` draws
cost `0`) and are sufficient rather than per-instance minimal.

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

section ExtQueryBounds

variable {n : ℕ} {SState RState InitMsg RMsg SMsg : Type}

private theorem isExtQueryBounded_honestStringOTEnv (len : ℕ → ℕ) (b : Bool) (κ : ℕ)
    (z : List Bool) :
    ProbOracleComp.IsQueryBounded
      (honestStringOTEnv (n := n) (InitMsg := InitMsg) (RMsg := RMsg) (SMsg := SMsg) len b κ z)
      (4 * n + 5) := by
  have hrounds (k j : ℕ) (hjk : j + k = n) :
      ProbOracleComp.IsQueryBounded
        (honestStringOTRounds (InitMsg := InitMsg) (RMsg := RMsg) (SMsg := SMsg) k j hjk)
        (4 * k) := by
    induction k generalizing j with
    | zero => exact .pure true 0
    | succ k ih =>
      simp only [honestStringOTRounds]
      rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega]
      refine ProbOracleComp.isCostBounded_query_bind fun rRep => ?_
      rcases rRep with _ | ⟨_ | (_ | r) | _ | _⟩ <;> try exact .pure false _
      refine ProbOracleComp.isCostBounded_query_bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind fun sRep => ?_
      rcases sRep with _ | ⟨_ | _ | (_ | sm) | _⟩ <;> try exact .pure false _
      exact ProbOracleComp.isCostBounded_query_bind fun _ => ih (j + 1) (by omega)
  simp only [honestStringOTEnv]
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  rw [show 4 * n + 5 = (4 * n + 1) + 1 + 1 + 1 + 1 by omega]
  refine ProbOracleComp.isCostBounded_query_bind fun _ =>
    ProbOracleComp.isCostBounded_query_bind fun _ =>
    ProbOracleComp.isCostBounded_query_bind fun rInit => ?_
  rcases rInit with _ | ⟨(_ | m) | _ | _ | _⟩ <;> try exact .pure false _
  refine ProbOracleComp.isCostBounded_query_bind fun _ =>
    (hrounds n 0 (Nat.zero_add n)).bind fun ok => ?_
  cases ok
  · exact .pure false _
  · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure

private theorem isExtQueryBounded_corruptStringOTSenderEnv
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (b : Bool) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (corruptStringOTSenderEnv scheme len b κ z) (2 * n + 3) := by
  have hrounds (k j : ℕ) (hjk : j + k = n) (stS : SState) :
      ProbOracleComp.IsQueryBounded (corruptSenderRounds scheme κ k j hjk stS) (2 * k) := by
    induction k generalizing j stS with
    | zero => exact .pure true 0
    | succ k ih =>
      simp only [corruptSenderRounds]
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      refine ProbOracleComp.isCostBounded_query_bind fun rep => ?_
      rcases rep with _ | ⟨_ | (_ | r) | _ | _⟩ <;> try exact .pure false _
      exact ProbOracleComp.isCostBounded_sample_bind fun ⟨_, stS'⟩ =>
        ProbOracleComp.isCostBounded_query_bind fun _ => ih (j + 1) (by omega) stS'
  simp only [corruptStringOTSenderEnv]
  rw [show 2 * n + 3 = (2 * n + 1) + 1 + 1 by omega]
  refine ProbOracleComp.isCostBounded_query_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun ⟨_, stS⟩ =>
    ProbOracleComp.isCostBounded_query_bind fun _ =>
    (hrounds n 0 (Nat.zero_add n) stS).bind fun ok => ?_
  cases ok
  · exact .pure false _
  · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure

private theorem isExtQueryBounded_corruptStringOTReceiverEnv
    (S₀ : PlainStringOTSim n InitMsg RMsg SMsg) (len : ℕ → ℕ) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (corruptStringOTReceiverEnv S₀ len κ z) (2 * n + 2) := by
  have hrounds (k j : ℕ) (hjk : j + k = n) (st : (S₀ κ {0}).State)
      (v : OTSenderViewState (List Bool)) :
      ProbOracleComp.IsQueryBounded (corruptReceiverRounds S₀ (len κ) κ k j hjk st v) (2 * k) := by
    induction k generalizing j st v with
    | zero => exact .pure (some v) 0
    | succ k ih =>
      simp only [corruptReceiverRounds]
      refine ProbOracleComp.isCostBounded_sample_bind fun ⟨⟨rep, st'⟩, v'⟩ => ?_
      rcases rep with _ | ⟨_ | (_ | r) | _ | _⟩ <;> try exact .pure none _
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      refine ProbOracleComp.isCostBounded_query_bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind fun sRep => ?_
      rcases sRep with _ | ⟨_ | _ | (_ | sm) | _⟩ <;> try exact .pure none _
      exact ProbOracleComp.isCostBounded_sample_bind fun ⟨⟨_, st''⟩, v''⟩ =>
        ih (j + 1) (by omega) st'' v''
  simp only [corruptStringOTReceiverEnv]
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  rw [show 2 * n + 2 = 2 * n + 1 + 1 by omega]
  refine ProbOracleComp.isCostBounded_query_bind fun _ =>
    ProbOracleComp.isCostBounded_query_bind fun rInit => ?_
  rcases rInit with _ | ⟨(_ | sInit) | _ | _ | _⟩ <;> try exact .pure false _
  exact ProbOracleComp.isCostBounded_sample_bind fun st₀ =>
    ProbOracleComp.isCostBounded_sample_bind fun ⟨⟨_, st₁⟩, v₁⟩ =>
      (hrounds n 0 (Nat.zero_add n) st₁ v₁).bind_pure

end ExtQueryBounds

section Lift

variable {n : ℕ} {SState RState InitMsg RMsg SMsg : Type}
  [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]

/-! ### 1. Sufficient-fuel `run` equivalence in `ucTypedPushSystem` -/

/-- Exact completion law for `honestStringOTEnv len b` in `ucTypedPushSystem` at sufficient fuel
`ucPullBridgeFuel (4 * n + 5) 1 <= fuelR`. -/
theorem eval_run_honestStringOTEnv_typedPush
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ)
    (b : Bool) (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel (4 * n + 5) 1 ≤ fuelR) :
    (run (ucTypedPushSystem (scheme.toProtocol len) (dummyAdversary 2 _ _) ∅
        (honestStringOTEnv len b) κ) z fuelR).eval = (scheme.acceptGame len κ b).map some := by
  rw [eval_run_ucTypedPushSystem (scheme.toProtocol len) (dummyAdversary 2 _ _) ∅ _ κ z
      (isExtQueryBounded_honestStringOTEnv len b κ z) (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_honestStringOTEnv]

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
    {κ tS tS₁ : ℕ} {r₀ : R₀} {r₁ : R₁} {z : List Bool}
    (hS₀ : (S₀ κ {0}).IsExtQueryBounded tS)
    (hS₁ : (S₁ κ {1}).IsExtQueryBounded tS₁)
    (hwF : Within₀ κ r₀ ⟨{0}, corruptStringOTSenderEnv scheme len false, z⟩)
    (hwT : Within₀ κ r₀ ⟨{0}, corruptStringOTSenderEnv scheme len true, z⟩)
    (hwR : Within₁ κ r₁ ⟨{1}, corruptStringOTReceiverEnv S₀ len, z⟩)
    (hfR₀ : ucPullBridgeFuel (2 * n + 3) 1 ≤ fuelR₀ κ z)
    (hfI₀ : ucPullBridgeFuel (2 * n + 3) tS ≤ fuelI₀ κ z)
    (hfR₁ : ucPullBridgeFuel (2 * n + 2) 1 ≤ fuelR₁ κ z)
    (hfI₁ : ucPullBridgeFuel (2 * n + 2) tS₁ ≤ fuelI₁ κ z)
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
    have hq := isExtQueryBounded_corruptStringOTSenderEnv scheme len b κ z
    have h := h0 κ r₀ _ hw
    rw [ucTypedPushGame_eq_ucGame
        (test := ⟨{0}, corruptStringOTSenderEnv scheme len b, z⟩)
        (scheme.toProtocol len) (dummyAdversary 2 _ _) fuelR₀ hq
        (Machine.isExtQueryBounded_id _) hfR₀,
      ucTypedPushGame_eq_ucGame
        (test := ⟨{0}, corruptStringOTSenderEnv scheme len b, z⟩)
        (fotFixedLen len).toProtocol S₀ fuelI₀ hq hS₀ hfI₀] at h
    exact NNReal.coe_le_coe.mpr h
  have hr : (advantage (scheme.toProtocol len) (fotFixedLen len).toProtocol
        (dummyAdversary 2 _ _) S₁ {1} (corruptStringOTReceiverEnv S₀ len) κ z : ℝ) ≤
        ε₁ κ r₁ := by
    have hq := isExtQueryBounded_corruptStringOTReceiverEnv S₀ len κ z
    have h := h1 κ r₁ _ hwR
    rw [ucTypedPushGame_eq_ucGame
        (test := ⟨{1}, corruptStringOTReceiverEnv S₀ len, z⟩)
        (scheme.toProtocol len) (dummyAdversary 2 _ _) fuelR₁ hq
        (Machine.isExtQueryBounded_id _) hfR₁,
      ucTypedPushGame_eq_ucGame
        (test := ⟨{1}, corruptStringOTReceiverEnv S₀ len, z⟩)
        (fotFixedLen len).toProtocol S₁ fuelI₁ hq hS₁ hfI₁] at h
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
    {κ tS : ℕ} {r : Resource} {z : List Bool}
    (hSim₀ : (S κ {0}).IsExtQueryBounded tS)
    (hSim₁ : (S κ {1}).IsExtQueryBounded tS)
    (hwF : Within κ r ⟨{0}, corruptStringOTSenderEnv scheme len false, z⟩)
    (hwT : Within κ r ⟨{0}, corruptStringOTSenderEnv scheme len true, z⟩)
    (hwR : Within κ r ⟨{1}, corruptStringOTReceiverEnv S len, z⟩)
    (hfR : ucPullBridgeFuel (2 * n + 3) 1 ≤ fuelR κ z)
    (hfI : ucPullBridgeFuel (2 * n + 3) tS ≤ fuelI κ z)
    (hlt : 1 + (2⁻¹ : ℝ) ^ (len κ) + 3 * (ε κ r : ℝ) <
      (scheme.acceptProb len κ false : ℝ) + scheme.acceptProb len κ true) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (scheme.toProtocol len) (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fotFixedLen len).toProtocol S fuelI) Within ε := fun hInd => by
  have hb := acceptProb_add_le_typedPush_fotFixedLen hSim₀ hSim₁ hwF hwT hwR
    hfR hfI
    ((ucPullBridgeFuel_mono (by omega) le_rfl).trans hfR)
    ((ucPullBridgeFuel_mono (by omega) le_rfl).trans hfI)
    hInd hInd
  linarith

end Lift

/-! ### 3. Closed non-vacuous witnesses -/

-- Honest-run completion at `n = 1, len = 2` (`bZ = 9`, `fuelR = 37`).
private example :
    (run (ucTypedPushSystem (trivialPlainStringOT.toProtocol (fun _ => 2))
        (dummyAdversary 2 _ _) ∅ (honestStringOTEnv (fun _ => 2) true) 0) [] 37).eval =
      PMF.pure (some true) := by
  rw [eval_run_honestStringOTEnv_typedPush trivialPlainStringOT (fun _ => 2) true 0 [] (by decide)]
  have h := trivialPlainStringOT_perfectlyComplete (fun _ => 2) 0 true
  rw [PlainStringOT.acceptProb, Game.succProbability_eq_one_iff] at h
  rw [h, PMF.pure_map]

-- Concrete `ucTypedPushGame` refutation for `trivialPlainStringOT` at `n = 1, len = 2, eps = 1/5`
-- (`bZ = 5`, `fuelR = 21`, `fuelI = 11`, `1 + 1/4 + 3/5 = 37/20 < 2`).
private example (S : PlainStringOTSim 1 Unit Bool (List Bool × List Bool))
    (hS₀ : (S 0 {0}).IsExtQueryBounded 0)
    (hS₁ : (S 0 {1}).IsExtQueryBounded 0) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (trivialPlainStringOT.toProtocol (fun _ => 2))
          (dummyAdversary 2 _ _) (fun _ _ => 21))
        (ucTypedPushGame (fotFixedLen (fun _ => 2)).toProtocol S (fun _ _ => 11))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 5 : ℝ≥0)) :=
  not_plainStringOT_typedPush_indistinguishableWithin_of_lt S (r := ()) (z := [])
    hS₀ hS₁ trivial trivial trivial (by decide) (by decide)
    (by
      rw [trivialPlainStringOT_perfectlyComplete (fun _ => 2) 0 false,
        trivialPlainStringOT_perfectlyComplete (fun _ => 2) 0 true]
      norm_num)

end Cslib.Crypto.Protocols.UC.TypedPush
