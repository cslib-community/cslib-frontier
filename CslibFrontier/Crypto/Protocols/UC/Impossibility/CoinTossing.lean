/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.CoinTossing.Presample
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Canetti-Fischlin Plain-Model Impossibility of UC Two-Party Coin Tossing

This module proves an independent plain-model impossibility theorem in the style of
[CanettiFischlin2001] for the ideal two-party coin-tossing functionality `fcoin`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/CoinTossing.lean`): no plain-model three-message
two-party coin-tossing protocol `PlainCoinTossScheme` with polynomial-call-bounded party-1
computation UC-realizes `fcoin`.

## Proof overview

1. **Exact presampling decomposition of `fcoin` (`eval_exec_fcoin_eq_bind_fcoinFixed`,
   in `CslibFrontier/Crypto/Protocols/UC/Impossibility/CoinTossing/Presample.lean`):**
   Executing `fcoin` has the exact same output distribution as sampling `c <- unifBool` up front
   and running the deterministic zero-call functionality `fcoinFixed c`.
2. **Ideal-world `1 / 2` cap on `C = {0}` (`succProbability_exec_fcoin_corruptParty0Env_le_half`):**
   In `fcoinFixed (!c)`, every reachable state keeps `coin in {none, some (!c)}`, so honest party
   `1` can never output `some (.coin c)` on `queryParty 1 .query` regardless of `S_0` (even
   unbounded). Averaging over `c' <- unifBool` caps `Pr[honest 1 outputs .coin c] <= 1 / 2` in
   `fcoin` for every simulator `S_0`.
3. **Corrupted-party-1 and forced-bit corrupted-party-0 environments:**
   - On `C = {1}` (honest `0`, corrupted `1`), `corruptParty1Env scheme` runs honest `0`, emulates
     honest `1` internally on `m1` and `m3`, and checks that both output the same `.coin b`. In
     the real world with `dummyAdversary`, this succeeds with probability `scheme.agreeProb kappa`
     (`eval_exec_real_corruptParty1Env`).
   - On `C = {0}` (corrupted `0`, honest `1`), `corruptParty0Env S_1 c` embeds `S_1` interacting
     internally with `fcoinFixed c` to produce `m1` and `m3` against the real honest party `1`,
     and checks that `fcoinQuery0` produced `some (.coin c)` and real honest party `1` output
     `some (.coin c)`. Because honest party `1` shares no setup with party `0`, this real execution
     matches the ideal `fcoinFixed c` execution of `corruptParty1Env scheme` with `S_1`
     (`eval_exec_real_corruptParty0Env_eq_exec_fcoinFixed_corruptParty1Env`).
4. **Sharp quantitative trade-off and unconditional impossibility:**
   Averaging over `c in {false, true}` gives the exact inequality
   `2 * scheme.agreeProb kappa <= 1 + 2 * adv_1 + adv_0(false) + adv_0(true)`
   (`two_mul_agreeProb_le_one_add_advantage`), yielding the concrete `Game.IndistinguishableWithin`
   bound `scheme.agreeProb kappa <= 1 / 2 + eps_1 kappa (p2 + pF + 5) + eps_0 kappa (4 * tS + 5)`
   (`agreeProb_le_of_indistinguishableWithin`) and concrete `EmulatesDummyWithin` / `RealizesWithin`
   impossibility (`not_emulatesDummyWithin_fcoin`, `not_realizesWithin_fcoin`). Pairing this with
   the `10`-query `C = empty` disagreement/abort environment `honestDisagreeEnv`
   (`advantage_honestDisagreeEnv`: advantage `1 - scheme.agreeProb kappa`) forces
   `1 / 2 <= adv_empty + adv_1 + adv_0` and rules out `Realizes scheme.toProtocol fcoin`
   unconditionally (`not_realizes_fcoin`), with no completeness hypothesis. Both extremes (sender
   chooses the bit, or receiver chooses the bit) saturate the concrete bound with exact equality.

## Scope and model boundaries

- `PlainCoinTossScheme` models bilateral three-message (party `0` -> party `1` -> party `0`)
  plain-model protocols over `Execution.lean` with arbitrary local randomness and explicit aborts.
  General arbitrary-round bilateral protocols are not covered.
- `PolyBounded` and `OracleComp.IsQueryBounded` count oracle queries and private coin draws only;
  local computation is unbounded, and no equivalence to polynomial-time ITM UC ([Canetti2020]) is
  claimed.
- The simulator family is fixed before the environment (receiving only `(kappa, C)`), not chosen
  per environment.
- `fcoin` uses selective delivery and explicit abort (`CoinTossing.lean`); this file does not
  claim Cleve's default-output quitting-bias lower bound ([Cleve1986]).

## Main definitions

* `Cslib.Crypto.Protocols.UC.honestCoinTossEnv`, `Cslib.Crypto.Protocols.UC.honestCoinTossPrefix`,
  `Cslib.Crypto.Protocols.UC.honestDisagreeEnv`, `Cslib.Crypto.Protocols.UC.corruptParty1Env`,
  `Cslib.Crypto.Protocols.UC.corruptParty0Env`: honest agreement, disagreement/abort, and
  Canetti-Fischlin attack environments.
* `Cslib.Crypto.Protocols.UC.fcoinFixedInit1`, `Cslib.Crypto.Protocols.UC.simCoinStep1`,
  `Cslib.Crypto.Protocols.UC.simCoinStep3`, `Cslib.Crypto.Protocols.UC.corruptParty0Prefix`,
  `Cslib.Crypto.Protocols.UC.simulatedCoinGame`: internal simulation slices of `S_1` against
  `fcoinFixed c`.
* `Cslib.Crypto.Protocols.UC.senderChoiceCoinScheme`: closed plain-model coin-tossing witness.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_honestCoinTossEnv`,
  `Cslib.Crypto.Protocols.UC.eval_exec_real_honestDisagreeEnv`,
  `Cslib.Crypto.Protocols.UC.eval_exec_fcoin_honestDisagreeEnv`,
  `Cslib.Crypto.Protocols.UC.advantage_honestDisagreeEnv`,
  `Cslib.Crypto.Protocols.UC.eval_exec_real_corruptParty1Env`,
  `Cslib.Crypto.Protocols.UC.eval_exec_fcoinFixed_corruptParty1Env_eq`,
  `Cslib.Crypto.Protocols.UC.eval_exec_real_corruptParty0Env_eq`,
  `Cslib.Crypto.Protocols.UC.eval_exec_real_corruptParty0Env_eq_exec_fcoinFixed_corruptParty1Env`:
  exact real, ideal, fixed-coin ideal, and man-in-the-middle execution identities.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_honestDisagreeEnv`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_honestDisagreeEnv`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_corruptParty1Env`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_corruptParty1Env`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_corruptParty0Env`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_corruptParty0Env`: total-call and external-query
  budgets for the `C = empty` and Canetti-Fischlin attack environments.
* `Cslib.Crypto.Protocols.UC.succProbability_exec_fcoin_corruptParty0Env_le_half`: unconditional
  ideal-world `1 / 2` cap on forcing `.coin c` for honest party `1`.
* `Cslib.Crypto.Protocols.UC.two_mul_agreeProb_le_one_add_advantage`,
  `Cslib.Crypto.Protocols.UC.half_add_of_two_mul_le`,
  `Cslib.Crypto.Protocols.UC.agreeProb_le_of_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.not_emulatesDummyWithin_fcoin`,
  `Cslib.Crypto.Protocols.UC.not_realizesWithin_fcoin`,
  `Cslib.Crypto.Protocols.UC.not_realizes_fcoin`: quantitative trade-off, concrete
  `Game.IndistinguishableWithin` bound, and concrete/unconditional asymptotic impossibility of UC
  coin tossing in the plain model.
* `Cslib.Crypto.Protocols.UC.senderChoiceCoinScheme_agreeProb`: perfect completeness of the
  closed witness `senderChoiceCoinScheme`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: background
  on straight-line equivocation impossibility in the plain model.
* [M. Blum, *Coin Flipping by Telephone*][Blum1983]: three-message two-party coin tossing.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: static-corruption UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open scoped NNReal ENNReal

/-! ### Honest agreement and Canetti-Fischlin attack environments -/

section Environments

variable {M1 M2 M3 St0 St1 : Type}

/-- Honest-execution environment (`C = empty`) that activates both parties, forwards `m1`, `m2`,
and `m3` faithfully across the network, and checks that both parties output the same `.coin b`. -/
@[expose] def honestCoinTossEnv :
    Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput (PlainCoinTossNetQ M1 M2 M3))
      (RoutedNetR CoinTossOutput (PlainCoinTossNetR M1 M2 M3)) := fun _ _ => do
  let _ ← queryParty 0 .toss
  let _ ← queryParty 1 .toss
  let r1 ← queryAdv (.inr .readM1)
  match r1 with
  | .inr (.msg1 (some m1)) =>
    let _ ← queryAdv (.inr (.deliverM1 m1))
    let r2 ← queryAdv (.inr .readM2)
    match r2 with
    | .inr (.msg2 (some m2)) =>
      let _ ← queryAdv (.inr (.deliverM2 m2))
      let r3 ← queryAdv (.inr .readM3)
      match r3 with
      | .inr (.msg3 (some m3)) =>
        let _ ← queryAdv (.inr (.deliverM3 m3))
        let out0 ← queryParty 0 .query
        let out1 ← queryParty 1 .query
        return match out0, out1 with
          | some (.coin b0), some (.coin b1) => decide (b0 = b1)
          | _, _ => false
      | _ => return false
    | _ => return false
  | _ => return false

/-- Prefix of the honest interaction (`C = empty`): initiates both parties and faithfully forwards
`m1`, `m2`, and `m3` across the network, returning `true` iff all three messages are delivered. -/
@[expose] def honestCoinTossPrefix :
    ProbOracleComp (execSpec 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput (PlainCoinTossNetQ M1 M2 M3))
      (RoutedNetR CoinTossOutput (PlainCoinTossNetR M1 M2 M3))) Bool := do
  let _ ← queryParty 0 .toss
  let _ ← queryParty 1 .toss
  let r1 ← queryAdv (.inr .readM1)
  match r1 with
  | .inr (.msg1 (some m1)) =>
    let _ ← queryAdv (.inr (.deliverM1 m1))
    let r2 ← queryAdv (.inr .readM2)
    match r2 with
    | .inr (.msg2 (some m2)) =>
      let _ ← queryAdv (.inr (.deliverM2 m2))
      let r3 ← queryAdv (.inr .readM3)
      match r3 with
      | .inr (.msg3 (some m3)) =>
        let _ ← queryAdv (.inr (.deliverM3 m3))
        return true
      | _ => return false
    | _ => return false
  | _ => return false

/-- Honest disagreement/abort environment (`C = empty`): follows `honestCoinTossEnv`'s exact
interaction trace and returns `true` iff both parties output distinct `.coin` bits or either party
outputs `.abort`. -/
@[expose] def honestDisagreeEnv :
    Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput (PlainCoinTossNetQ M1 M2 M3))
      (RoutedNetR CoinTossOutput (PlainCoinTossNetR M1 M2 M3)) := fun _ _ => do
  let ready ← honestCoinTossPrefix
  if ready then
    let out0 ← queryParty 0 .query
    let out1 ← queryParty 1 .query
    return match out0, out1 with
      | some (.coin b0), some (.coin b1) => decide (b0 ≠ b1)
      | some .abort, _ => true
      | _, some .abort => true
      | _, _ => false
  else
    return false

/-- `honestDisagreeEnv kappa z` makes at most `10` total calls. -/
theorem isQueryBounded_honestDisagreeEnv (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (honestDisagreeEnv (M1 := M1) (M2 := M2) (M3 := M3) κ z) 10 := by
  simp only [honestDisagreeEnv, honestCoinTossPrefix]
  have hbud : (10 : ℕ) = (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))) + (1 + 1) := by decide
  rw [hbud]
  refine ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun r1 => ?_).bind fun ready => ?_
  · rcases r1 with _ | ⟨(_ | m1) | _ | _ | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
    refine (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun r2 => ?_
    rcases r2 with _ | ⟨_ | (_ | m2) | _ | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
    refine (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun r3 => ?_
    rcases r3 with _ | ⟨_ | _ | (_ | m3) | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
    exact (OracleComp.IsCostBounded.query _).bind_pure
  · cases ready
    · exact OracleComp.IsCostBounded.pure _ _
    · exact (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind_pure

/-- `honestDisagreeEnv kappa z` makes at most `10` external oracle queries. -/
theorem isExtQueryBounded_honestDisagreeEnv (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (honestDisagreeEnv (M1 := M1) (M2 := M2) (M3 := M3) κ z) 10 :=
  (isQueryBounded_honestDisagreeEnv κ z).of_le fun c => by cases c <;> simp

private theorem honestDisagreeEnv_polyBounded :
    (honestDisagreeEnv (M1 := M1) (M2 := M2) (M3 := M3)).PolyBounded 10 := fun κ z => by
  simpa only [Polynomial.eval_ofNat] using isQueryBounded_honestDisagreeEnv κ z

/-- **Canetti-Fischlin Corrupted-Party-1 Environment (`C = {1}`):** activates honest party `0`,
reads `m1`, runs honest party `1`'s `round2` internally, delivers `m2`, reads `m3`, queries honest
party `0`'s output, and if `out0 = some (.coin b0)` runs `finish1` internally and checks
`out1 = .coin b0`. -/
@[expose] def corruptParty1Env (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1) :
    Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput (PlainCoinTossNetQ M1 M2 M3))
      (RoutedNetR CoinTossOutput (PlainCoinTossNetR M1 M2 M3)) := fun κ _ => do
  let _ ← queryParty 0 .toss
  let r1 ← queryAdv (.inr .readM1)
  match r1 with
  | .inr (.msg1 (some m1)) =>
    let (m2, st1) ← ProbOracleComp.sample (scheme.round2 κ m1)
    let _ ← queryAdv (.inr (.deliverM2 m2))
    let r3 ← queryAdv (.inr .readM3)
    match r3 with
    | .inr (.msg3 (some m3)) =>
      let out0 ← queryParty 0 .query
      match out0 with
      | some (.coin b0) =>
        let out1 ← ProbOracleComp.sample (scheme.finish1 κ st1 m3)
        return decide (out1 = .coin b0)
      | _ => return false
    | _ => return false
  | _ => return false

/-- If `scheme.round2 kappa` makes at most `p2` calls and `scheme.finish1 kappa` makes at most
`pF` calls, then `corruptParty1Env scheme kappa z` makes at most `p2 + pF + 5` total calls. -/
theorem isQueryBounded_corruptParty1Env {scheme : PlainCoinTossScheme M1 M2 M3 St0 St1}
    {κ p2 pF : ℕ} (h2 : ∀ m1, (scheme.round2 κ m1).IsQueryBounded p2)
    (hF : ∀ st1 m3, (scheme.finish1 κ st1 m3).IsQueryBounded pF) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptParty1Env scheme κ z) (p2 + pF + 5) := by
  simp only [corruptParty1Env]
  have hbud : p2 + pF + 5 = 1 + (1 + (p2 + (1 + (1 + (1 + pF))))) := by omega
  rw [hbud]
  refine (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun r1 => ?_
  rcases r1 with _ | ⟨(_ | m1) | _ | _ | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
  refine (Machine.isQueryBounded_sample (h2 m1)).bind fun ⟨m2, st1⟩ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun r3 => ?_
  rcases r3 with _ | ⟨_ | _ | (_ | m3) | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
  refine (OracleComp.IsCostBounded.query _).bind fun out0 => ?_
  rcases out0 with _ | ⟨b0 | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
  exact (Machine.isQueryBounded_sample (hF st1 m3)).bind_pure

/-- `corruptParty1Env scheme kappa z` makes at most `5` external oracle queries (independent of the
private coin budgets of `scheme`). -/
theorem isExtQueryBounded_corruptParty1Env (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (corruptParty1Env scheme κ z) 5 := by
  simp only [corruptParty1Env]
  have hbud : (5 : ℕ) = 1 + (1 + (0 + (1 + (1 + (1 + 0))))) := by decide
  rw [hbud]
  refine (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun r1 => ?_
  rcases r1 with _ | ⟨(_ | m1) | _ | _ | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
  refine (ProbOracleComp.IsQueryBounded.sample (scheme.round2 κ m1)).bind fun ⟨m2, st1⟩ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun r3 => ?_
  rcases r3 with _ | ⟨_ | _ | (_ | m3) | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
  refine (ProbOracleComp.IsQueryBounded.query _).bind fun out0 => ?_
  rcases out0 with _ | ⟨b0 | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
  exact (ProbOracleComp.IsQueryBounded.sample (scheme.finish1 κ st1 m3)).bind_pure

private theorem corruptParty1Env_polyBounded {scheme : PlainCoinTossScheme M1 M2 M3 St0 St1}
    {p2 pF : Polynomial ℕ} (h2 : ∀ κ m1, (scheme.round2 κ m1).IsQueryBounded (p2.eval κ))
    (hF : ∀ κ st1 m3, (scheme.finish1 κ st1 m3).IsQueryBounded (pF.eval κ)) :
    (corruptParty1Env scheme).PolyBounded (p2 + pF + 5) := fun κ z => by
  simpa only [Polynomial.eval_add, Polynomial.eval_ofNat] using
    isQueryBounded_corruptParty1Env (h2 κ) (hF κ) z

/-- Initial state of `fcoinFixed c` at `C = {1}` immediately after honest party `0` submits
`toss`. -/
@[expose] def fcoinFixedInit1 : CoinTossState :=
  { corrupt0 := false, corrupt1 := true, started0 := true }

/-- Internal round-1 simulation of `S_1` at `C = {1}` against `fcoinFixed c`: initializes `S_1`
and runs its activation on `.inr .readM1` from `fcoinFixedInit1`. -/
@[expose] def simCoinStep1 (S₁ : PlainCoinTossSim M1 M2 M3) (c : Bool) (κ : ℕ) :
    ProbComp ((RoutedNetR CoinTossOutput (PlainCoinTossNetR M1 M2 M3) × (S₁ κ {1}).State) ×
      CoinTossState) := do
  let st₀ ← (S₁ κ {1}).init
  Machine.closeProgram
    ((corruptRouter ({1} : Finset (Fin 2)) ((fcoinFixed c).toProtocol κ {1})).runFrom
      (liftNet (((S₁ κ {1}).handle (.inr .readM1)).run st₀)) fcoinFixedInit1)

/-- Internal round-3 simulation of `S_1` at `C = {1}` against `fcoinFixed c`: delivers `m2` and
reads `m3` from state `(st1, sF1)`, returning `(r3, sF3)`. -/
@[expose] def simCoinStep3 (S₁ : PlainCoinTossSim M1 M2 M3) (c : Bool) (κ : ℕ)
    (st1 : (S₁ κ {1}).State) (sF1 : CoinTossState) (m2 : M2) :
    ProbComp (RoutedNetR CoinTossOutput (PlainCoinTossNetR M1 M2 M3) × CoinTossState) := do
  let ((_, st2), sF2) ← Machine.closeProgram
    ((corruptRouter ({1} : Finset (Fin 2)) ((fcoinFixed c).toProtocol κ {1})).runFrom
      (liftNet (((S₁ κ {1}).handle (.inr (.deliverM2 m2))).run st1)) sF1)
  let ((r3, _), sF3) ← Machine.closeProgram
    ((corruptRouter ({1} : Finset (Fin 2)) ((fcoinFixed c).toProtocol κ {1})).runFrom
      (liftNet (((S₁ κ {1}).handle (.inr .readM3)).run st2)) sF2)
  return (r3, sF3)

private theorem corruptRouter_fcoinFixed_isBounded (c : Bool) (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C ((fcoinFixed c).toProtocol κ C)).IsBounded 0 :=
  isBounded_routeCorrupt C (fcoinFixed_isBounded c κ C)

private theorem isQueryBounded_simCoinStep1 {S₁ : PlainCoinTossSim M1 M2 M3} {κ t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) (c : Bool) : (simCoinStep1 S₁ c κ).IsQueryBounded (2 * t) := by
  have h1 (st₀ : (S₁ κ {1}).State) :
      (Machine.closeProgram
        ((corruptRouter ({1} : Finset (Fin 2)) ((fcoinFixed c).toProtocol κ {1})).runFrom
          (liftNet (((S₁ κ {1}).handle (.inr .readM1)).run st₀)) fcoinFixedInit1)).IsQueryBounded
        t := by
    simpa only [Nat.zero_add, Nat.mul_one, liftNet] using Machine.isQueryBounded_closeProgram
      (Machine.isQueryBounded_runFrom (corruptRouter_fcoinFixed_isBounded c κ {1})
        (Machine.isQueryBounded_liftRightProgram _ (hS.2 (.inr .readM1) st₀)) fcoinFixedInit1)
  exact (hS.1.bind h1).mono (by omega)

private theorem isQueryBounded_simCoinStep3 {S₁ : PlainCoinTossSim M1 M2 M3} {κ t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) (c : Bool) (st1 : (S₁ κ {1}).State) (sF1 : CoinTossState)
    (m2 : M2) : (simCoinStep3 S₁ c κ st1 sF1 m2).IsQueryBounded (2 * t) := by
  have h1 : (Machine.closeProgram
      ((corruptRouter ({1} : Finset (Fin 2)) ((fcoinFixed c).toProtocol κ {1})).runFrom
        (liftNet (((S₁ κ {1}).handle (.inr (.deliverM2 m2))).run st1)) sF1)).IsQueryBounded t := by
    simpa only [Nat.zero_add, Nat.mul_one, liftNet] using Machine.isQueryBounded_closeProgram
      (Machine.isQueryBounded_runFrom (corruptRouter_fcoinFixed_isBounded c κ {1})
        (Machine.isQueryBounded_liftRightProgram _ (hS.2 (.inr (.deliverM2 m2)) st1)) sF1)
  have h2 (st2 : (S₁ κ {1}).State) (sF2 : CoinTossState) :
      (Machine.closeProgram
        ((corruptRouter ({1} : Finset (Fin 2)) ((fcoinFixed c).toProtocol κ {1})).runFrom
          (liftNet (((S₁ κ {1}).handle (.inr .readM3)).run st2)) sF2)).IsQueryBounded t := by
    simpa only [Nat.zero_add, Nat.mul_one, liftNet] using Machine.isQueryBounded_closeProgram
      (Machine.isQueryBounded_runFrom (corruptRouter_fcoinFixed_isBounded c κ {1})
        (Machine.isQueryBounded_liftRightProgram _ (hS.2 (.inr .readM3) st2)) sF2)
  exact (h1.bind fun ⟨⟨_, st2⟩, sF2⟩ => (h2 st2 sF2).bind_pure).mono (by omega)

/-- Prefix of `corruptParty0Env S_1 c`: starts honest party `1`, embeds `S_1` against
`fcoinFixed c` to produce `m1` and `m3`, delivers `m1` and `m3` to party `1` (reading `m2` in
between), and returns `true` iff the internal `fcoinFixed c` state delivers `some (.coin c)` to
party `0`. -/
@[expose] def corruptParty0Prefix (S₁ : PlainCoinTossSim M1 M2 M3) (c : Bool) (κ : ℕ) :
    ProbOracleComp (execSpec 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput (PlainCoinTossNetQ M1 M2 M3))
      (RoutedNetR CoinTossOutput (PlainCoinTossNetR M1 M2 M3))) Bool := do
  let _ ← queryParty 1 .toss
  let ((r1, st1), sF1) ← ProbOracleComp.sample (simCoinStep1 S₁ c κ)
  match r1 with
  | .inr (.msg1 (some m1)) =>
    let _ ← queryAdv (.inr (.deliverM1 m1))
    let r2 ← queryAdv (.inr .readM2)
    match r2 with
    | .inr (.msg2 (some m2)) =>
      let (r3, sF3) ← ProbOracleComp.sample (simCoinStep3 S₁ c κ st1 sF1 m2)
      match r3 with
      | .inr (.msg3 (some m3)) =>
        if fcoinQuery0 sF3 = some (.coin c) then
          let _ ← queryAdv (.inr (.deliverM3 m3))
          return true
        else return false
      | _ => return false
    | _ => return false
  | _ => return false

/-- **Canetti-Fischlin Forced-Bit Corrupted-Party-0 Environment (`C = {0}`):** runs
`corruptParty0Prefix S_1 c` and, if ready, queries honest party `1` and tests whether party `1`
outputs `some (.coin c)`. -/
@[expose] def corruptParty0Env (S₁ : PlainCoinTossSim M1 M2 M3) (c : Bool) :
    Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput (PlainCoinTossNetQ M1 M2 M3))
      (RoutedNetR CoinTossOutput (PlainCoinTossNetR M1 M2 M3)) := fun κ _ => do
  let ready ← corruptParty0Prefix S₁ c κ
  if ready then
    let out1 ← queryParty 1 .query
    return decide (out1 = some (.coin c))
  else
    return false

/-- If `S_1 kappa {1}` has per-activation call budget `t`, then `corruptParty0Env S_1 c kappa z`
makes at most `4 * t + 5` total calls. -/
theorem isQueryBounded_corruptParty0Env {S₁ : PlainCoinTossSim M1 M2 M3} {κ t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) (c : Bool) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptParty0Env S₁ c κ z) (4 * t + 5) := by
  simp only [corruptParty0Env, corruptParty0Prefix]
  have hbud : 4 * t + 5 = (1 + (2 * t + (1 + (1 + (2 * t + 1))))) + 1 := by omega
  rw [hbud]
  refine ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (Machine.isQueryBounded_sample (isQueryBounded_simCoinStep1 hS c)).bind fun x => ?_).bind
    fun ready => ?_
  · rcases x with ⟨⟨r1, st1⟩, sF1⟩
    rcases r1 with _ | ⟨(_ | m1) | _ | _ | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
    refine (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun r2 => ?_
    rcases r2 with _ | ⟨_ | (_ | m2) | _ | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
    refine (Machine.isQueryBounded_sample (isQueryBounded_simCoinStep3 hS c st1 sF1 m2)).bind
      fun ⟨r3, sF3⟩ => ?_
    rcases r3 with _ | ⟨_ | _ | (_ | m3) | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
    split_ifs
    · exact (OracleComp.IsCostBounded.query _).bind_pure
    · exact OracleComp.IsCostBounded.pure _ _
  · cases ready
    · exact OracleComp.IsCostBounded.pure _ _
    · exact (OracleComp.IsCostBounded.query _).bind_pure

/-- `corruptParty0Env S_1 c kappa z` makes at most `5` external oracle queries (for any simulator
`S_1`, independent of `S_1`'s call budget). -/
theorem isExtQueryBounded_corruptParty0Env (S₁ : PlainCoinTossSim M1 M2 M3) (c : Bool)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (corruptParty0Env S₁ c κ z) 5 := by
  simp only [corruptParty0Env, corruptParty0Prefix]
  have hbud : (5 : ℕ) = (1 + (0 + (1 + (1 + (0 + 1))))) + 1 := by decide
  rw [hbud]
  refine ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.sample (simCoinStep1 S₁ c κ)).bind fun x => ?_).bind
    fun ready => ?_
  · rcases x with ⟨⟨r1, st1⟩, sF1⟩
    rcases r1 with _ | ⟨(_ | m1) | _ | _ | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
    refine (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun r2 => ?_
    rcases r2 with _ | ⟨_ | (_ | m2) | _ | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
    refine (ProbOracleComp.IsQueryBounded.sample (simCoinStep3 S₁ c κ st1 sF1 m2)).bind
      fun ⟨r3, sF3⟩ => ?_
    rcases r3 with _ | ⟨_ | _ | (_ | m3) | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
    split_ifs
    · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
    · exact OracleComp.IsCostBounded.pure _ _
  · cases ready
    · exact OracleComp.IsCostBounded.pure _ _
    · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure

private theorem corruptParty0Env_polyBounded {S₁ : PlainCoinTossSim M1 M2 M3} {pS : Polynomial ℕ}
    (hS : ∀ κ, (S₁ κ {1}).IsBounded (pS.eval κ)) (c : Bool) :
    (corruptParty0Env S₁ c).PolyBounded (4 * pS + 5) := fun κ z => by
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] using
    isQueryBounded_corruptParty0Env (hS κ) c z

/-! ### Exact execution laws and man-in-the-middle equivocation identity -/

section ExecutionLaws

/-- Common closed probabilistic program shared by the real `C = {0}` execution of
`corruptParty0Env S_1 c` and the fixed-coin ideal `C = {1}` execution of
`corruptParty1Env scheme` with `S_1`. -/
@[expose] def simulatedCoinGame (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (S₁ : PlainCoinTossSim M1 M2 M3) (c : Bool) (κ : ℕ) : ProbComp Bool := do
  let ((r1, st1), sF1) ← simCoinStep1 S₁ c κ
  match r1 with
  | .inr (.msg1 (some m1)) =>
    let (m2, stP1) ← scheme.round2 κ m1
    let (r3, sF3) ← simCoinStep3 S₁ c κ st1 sF1 m2
    match r3 with
    | .inr (.msg3 (some m3)) =>
      if fcoinQuery0 sF3 = some (.coin c) then
        let out1 ← scheme.finish1 κ stP1 m3
        return decide (out1 = .coin c)
      else return false
    | _ => return false
  | _ => return false

private def fcoinExecState {AdvQ AdvR : Type} (S : FcoinAdversary AdvQ AdvR)
    (c : Bool) (κ : ℕ) (C : Finset (Fin 2)) (st : (S κ C).State) (s : CoinTossState) :
    (execMachine (fcoinFixed c).toProtocol S κ C).State := (st, s)

private theorem init_execMachine_fcoinFixed {AdvQ AdvR : Type} (S : FcoinAdversary AdvQ AdvR)
    (c : Bool) (κ : ℕ) (C : Finset (Fin 2)) :
    (execMachine (fcoinFixed c).toProtocol S κ C).init =
      (fun st => fcoinExecState S c κ C st
        { corrupt0 := decide ((0 : Fin 2) ∈ C), corrupt1 := decide ((1 : Fin 2) ∈ C) }) <$>
        (S κ C).init := by
  simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    fcoinFixed, IdealFunctionality.toProtocol, fcoinExecState, pure_bind, bind_pure_comp]

private theorem handle_execMachine_fcoinFixed_toss0 {AdvQ AdvR : Type}
    (S₁ : FcoinAdversary AdvQ AdvR) (c : Bool) (κ : ℕ) (st₀ : (S₁ κ {1}).State) :
    ((execMachine (fcoinFixed c).toProtocol S₁ κ {1}).handle (.inl (0, .toss))).run
      (fcoinExecState S₁ c κ {1} st₀ { corrupt0 := false, corrupt1 := true }) =
      pure (none, fcoinExecState S₁ c κ {1} st₀ fcoinFixedInit1) := rfl

private theorem simCoinStep1_coin_allowed (S₁ : PlainCoinTossSim M1 M2 M3) (c : Bool) (κ : ℕ)
    {x : (RoutedNetR CoinTossOutput (PlainCoinTossNetR M1 M2 M3) × (S₁ κ {1}).State) ×
      CoinTossState} (hx : x ∈ (simCoinStep1 S₁ c κ).eval.support) :
    x.2.coin = none ∨ x.2.coin = some c := by
  simp only [simCoinStep1, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hx
  obtain ⟨st₀, _, hx'⟩ := hx
  exact mem_support_corruptRouter_fcoinFixed_coin c κ {1} _ fcoinFixedInit1 hx' (Or.inl rfl)

private theorem simCoinStep3_coin_allowed (S₁ : PlainCoinTossSim M1 M2 M3) (c : Bool) (κ : ℕ)
    (st1 : (S₁ κ {1}).State) {sF1 : CoinTossState} (hs1 : sF1.coin = none ∨ sF1.coin = some c)
    (m2 : M2) {y : RoutedNetR CoinTossOutput (PlainCoinTossNetR M1 M2 M3) × CoinTossState}
    (hy : y ∈ (simCoinStep3 S₁ c κ st1 sF1 m2).eval.support) :
    y.2.coin = none ∨ y.2.coin = some c := by
  simp only [simCoinStep3, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff] at hy
  obtain ⟨⟨⟨r2, st2⟩, sF2⟩, h1, ⟨⟨r3, st3⟩, sF3⟩, h2, h3⟩ := hy
  supp_cases h3
  have hs2 := mem_support_corruptRouter_fcoinFixed_coin c κ {1} _ sF1
    (x := ((r2, st2), sF2)) h1 hs1
  exact mem_support_corruptRouter_fcoinFixed_coin c κ {1} _ sF2
    (x := ((r3, st3), sF3)) h2 hs2

/-- In the fixed-coin ideal execution at `C = {1}`, running `corruptParty1Env scheme` with `S_1`
produces `simulatedCoinGame scheme S_1 c kappa`. -/
theorem eval_exec_fcoinFixed_corruptParty1Env_eq
    (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (S₁ : PlainCoinTossSim M1 M2 M3) (c : Bool) (κ : ℕ) (z : List Bool) :
    (exec (fcoinFixed c).toProtocol S₁ {1} (corruptParty1Env scheme) κ z).eval =
      (simulatedCoinGame scheme S₁ c κ).eval := by
  have hdec0 : decide ((0 : Fin 2) ∈ ({1} : Finset (Fin 2))) = false := by decide
  have hdec1 : decide ((1 : Fin 2) ∈ ({1} : Finset (Fin 2))) = true := by decide
  have hstep :
      (exec (fcoinFixed c).toProtocol S₁ {1} (corruptParty1Env scheme) κ z).eval =
        (simCoinStep1 S₁ c κ).eval.bind fun ⟨⟨r1, st1⟩, sF1⟩ => match r1 with
        | .inr (.msg1 (some m1)) => (scheme.round2 κ m1).eval.bind fun ⟨m2, stP1⟩ =>
            (simCoinStep3 S₁ c κ st1 sF1 m2).eval.bind fun ⟨r3, sF3⟩ => match r3 with
            | .inr (.msg3 (some m3)) => match fcoinQuery0 sF3 with
              | some (.coin b0) =>
                (scheme.finish1 κ stP1 m3).eval.bind fun out1 => PMF.pure (decide (out1 = .coin b0))
              | _ => PMF.pure false
            | _ => PMF.pure false
        | _ => PMF.pure false := by
    uc_norm [exec, Machine.run, Machine.link, init_execMachine_fcoinFixed, hdec0, hdec1,
      simCoinStep1, simCoinStep3, corruptParty1Env]
    refine congrArg (PMF.bind _) (funext fun st₀ => ?_)
    uc_norm [handle_execMachine_fcoinFixed_toss0 S₁ c κ]
    uc_norm! [fcoinExecState, execMachine_handle_inr]
    refine congrArg (PMF.bind _) (funext fun ⟨⟨r1, st1⟩, sF1⟩ => ?_)
    rcases r1 with _ | ⟨(_ | m1) | _ | _ | _⟩ <;> try (uc_norm; done)
    uc_norm
    refine congrArg (PMF.bind _) (funext fun ⟨m2, stP1⟩ => ?_)
    uc_norm! [execMachine_handle_inr]
    refine congrArg (PMF.bind _) (funext fun ⟨⟨_, st2⟩, sF2⟩ => ?_)
    uc_norm! [execMachine_handle_inr]
    refine congrArg (PMF.bind _) (funext fun ⟨⟨r3, st3⟩, sF3⟩ => ?_)
    rcases r3 with _ | ⟨_ | _ | (_ | m3) | _⟩ <;> try (uc_norm; done)
    have hq0 : ((execMachine (fcoinFixed c).toProtocol S₁ κ {1}).handle (.inl (0, .query))).run
        (st3, sF3) = pure (fcoinQuery0 sF3, (st3, sF3)) := rfl
    uc_norm [hq0]
    rcases fcoinQuery0 sF3 with _ | ⟨b0 | _⟩ <;> uc_norm
  rw [hstep]
  simp only [simulatedCoinGame, ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨r1, st1⟩, sF1⟩ h1 => ?_
  rcases r1 with _ | ⟨(_ | m1) | _ | _ | _⟩ <;> try rfl
  simp only [ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨m2, stP1⟩ => ?_)
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨r3, sF3⟩ h3 => ?_
  rcases r3 with _ | ⟨_ | _ | (_ | m3) | _⟩ <;> try rfl
  have hcoin := simCoinStep3_coin_allowed S₁ c κ st1 (simCoinStep1_coin_allowed S₁ c κ h1) m2 h3
  dsimp only at hcoin
  rcases hq : fcoinQuery0 sF3 with _ | ⟨b0 | _⟩
  · simp only [reduceCtorEq, ↓reduceIte, ProbComp.eval_pure]
  · have hb : b0 = c := by
      simp only [fcoinQuery0] at hq
      split_ifs at hq <;> try cases hq
      rcases hcoin with h | h
      · simp only [h, Option.map_none, reduceCtorEq] at hq
      · exact (CoinTossOutput.coin.inj
          (Option.some.inj (by simpa only [h, Option.map_some] using hq))).symm
    subst hb
    simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
  · simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte, ProbComp.eval_pure]

variable [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]

private def plainCoinState (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) (C : Finset (Fin 2))
    (s0 : CoinParty0State M1 M3 St0) (s1 : CoinParty1State M2 St1) :
    (corruptRouter C (scheme.toProtocol κ C)).State := (s0, s1)

private theorem init_plainCoinRouter (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C (scheme.toProtocol κ C)).init =
      pure (plainCoinState scheme κ C .idle .idle) := rfl

private theorem handle_plainCoin_toss0 (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C) (s1 : CoinParty1State M2 St1) :
    ((corruptRouter C (scheme.toProtocol κ C)).handle (.inl (0, .toss))).run
      (plainCoinState scheme κ C .idle s1) =
      (fun r => (none, plainCoinState scheme κ C (.sentM1 r.1 r.2) s1)) <$>
        ProbOracleComp.sample (scheme.round1 κ) := by
  uc_norm [corruptRouter_handle_inl_of_notMem C _ h0, PlainCoinTossScheme.toProtocol,
    plainCoinState, StateT.run, h0, bind_pure_comp]

private theorem handle_plainCoin_toss1 (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C) (s0 : CoinParty0State M1 M3 St0) :
    ((corruptRouter C (scheme.toProtocol κ C)).handle (.inl (1, .toss))).run
      (plainCoinState scheme κ C s0 .idle) =
      pure (none, plainCoinState scheme κ C s0 .waitingM1) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [corruptRouter_handle_inl_of_notMem C _ h1]
  simp only [PlainCoinTossScheme.toProtocol, plainCoinState, StateT.run, h10, h1, ↓reduceIte]
  rfl

private theorem handle_plainCoin_query0 (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C)
    (m1 : M1) (m3 : M3) (out0 : CoinTossOutput) (s1 : CoinParty1State M2 St1) :
    ((corruptRouter C (scheme.toProtocol κ C)).handle (.inl (0, .query))).run
      (plainCoinState scheme κ C (.done m1 m3 out0) s1) =
      pure (some out0, plainCoinState scheme κ C (.done m1 m3 out0) s1) := by
  rw [corruptRouter_handle_inl_of_notMem C _ h0]
  simp only [PlainCoinTossScheme.toProtocol, plainCoinState, StateT.run, h0, ↓reduceIte]
  rfl

private theorem handle_plainCoin_query1 (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C)
    (s0 : CoinParty0State M1 M3 St0) (m2 : M2) (out1 : CoinTossOutput) :
    ((corruptRouter C (scheme.toProtocol κ C)).handle (.inl (1, .query))).run
      (plainCoinState scheme κ C s0 (.done m2 out1)) =
      pure (some out1, plainCoinState scheme κ C s0 (.done m2 out1)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [corruptRouter_handle_inl_of_notMem C _ h1]
  simp only [PlainCoinTossScheme.toProtocol, plainCoinState, StateT.run, h10, h1, ↓reduceIte]
  rfl

private theorem handle_plainCoin_readM1 (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) (C : Finset (Fin 2)) (m1 : M1) (st0 : St0) (s1 : CoinParty1State M2 St1) :
    ((corruptRouter C (scheme.toProtocol κ C)).handle (.inr (.inr .readM1))).run
      (plainCoinState scheme κ C (.sentM1 m1 st0) s1) =
      pure (.inr (.msg1 (some m1)), plainCoinState scheme κ C (.sentM1 m1 st0) s1) := rfl

private theorem handle_plainCoin_readM2 (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) (C : Finset (Fin 2)) (s0 : CoinParty0State M1 M3 St0) (m2 : M2) (st1 : St1) :
    ((corruptRouter C (scheme.toProtocol κ C)).handle (.inr (.inr .readM2))).run
      (plainCoinState scheme κ C s0 (.sentM2 m2 st1)) =
      pure (.inr (.msg2 (some m2)), plainCoinState scheme κ C s0 (.sentM2 m2 st1)) := rfl

private theorem handle_plainCoin_readM3 (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) (C : Finset (Fin 2)) (m1 : M1) (m3 : M3) (out0 : CoinTossOutput)
    (s1 : CoinParty1State M2 St1) :
    ((corruptRouter C (scheme.toProtocol κ C)).handle (.inr (.inr .readM3))).run
      (plainCoinState scheme κ C (.done m1 m3 out0) s1) =
      pure (.inr (.msg3 (some m3)), plainCoinState scheme κ C (.done m1 m3 out0) s1) := rfl

private theorem handle_plainCoin_deliverM1_empty (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) (m1 : M1) (st0 : St0) :
    ((corruptRouter ∅ (scheme.toProtocol κ ∅)).handle (.inr (.inr (.deliverM1 m1)))).run
      (plainCoinState scheme κ ∅ (.sentM1 m1 st0) .waitingM1) =
      (fun r => (.inr .ack, plainCoinState scheme κ ∅ (.sentM1 m1 st0) (.sentM2 r.1 r.2))) <$>
        ProbOracleComp.sample (scheme.round2 κ m1) := by
  uc_norm [corruptRouter_handle_inr_inr]
  uc_norm [PlainCoinTossScheme.toProtocol, plainCoinState, StateT.run, Finset.notMem_empty,
    ↓reduceIte, bind_pure_comp]

private theorem handle_plainCoin_deliverM2_empty (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) (m1 : M1) (st0 : St0) (m2 : M2) (st1 : St1) :
    ((corruptRouter ∅ (scheme.toProtocol κ ∅)).handle (.inr (.inr (.deliverM2 m2)))).run
      (plainCoinState scheme κ ∅ (.sentM1 m1 st0) (.sentM2 m2 st1)) =
      (fun r => (.inr .ack, plainCoinState scheme κ ∅ (.done m1 r.1 r.2) (.sentM2 m2 st1))) <$>
        ProbOracleComp.sample (scheme.round3 κ st0 m2) := by
  uc_norm [corruptRouter_handle_inr_inr]
  uc_norm [PlainCoinTossScheme.toProtocol, plainCoinState, StateT.run, Finset.notMem_empty,
    ↓reduceIte, bind_pure_comp]

private theorem handle_plainCoin_deliverM3_empty (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) (m1 : M1) (m3 : M3) (out0 : CoinTossOutput) (m2 : M2) (st1 : St1) :
    ((corruptRouter ∅ (scheme.toProtocol κ ∅)).handle (.inr (.inr (.deliverM3 m3)))).run
      (plainCoinState scheme κ ∅ (.done m1 m3 out0) (.sentM2 m2 st1)) =
      (fun out1 => (.inr .ack, plainCoinState scheme κ ∅ (.done m1 m3 out0) (.done m2 out1))) <$>
        ProbOracleComp.sample (scheme.finish1 κ st1 m3) := by
  uc_norm [corruptRouter_handle_inr_inr]
  uc_norm [PlainCoinTossScheme.toProtocol, plainCoinState, StateT.run, Finset.notMem_empty,
    ↓reduceIte, bind_pure_comp]

private theorem handle_plainCoin_deliverM2_one (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) (m1 : M1) (st0 : St0) (s1 : CoinParty1State M2 St1) (m2 : M2) :
    ((corruptRouter {1} (scheme.toProtocol κ {1})).handle (.inr (.inr (.deliverM2 m2)))).run
      (plainCoinState scheme κ {1} (.sentM1 m1 st0) s1) =
      (fun r => (.inr .ack, plainCoinState scheme κ {1} (.done m1 r.1 r.2) s1)) <$>
        ProbOracleComp.sample (scheme.round3 κ st0 m2) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  uc_norm [corruptRouter_handle_inr_inr]
  uc_norm [PlainCoinTossScheme.toProtocol, plainCoinState, StateT.run, Finset.mem_singleton, h01,
    ↓reduceIte, bind_pure_comp]

private theorem handle_plainCoin_deliverM1_zero (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) (s0 : CoinParty0State M1 M3 St0) (m1 : M1) :
    ((corruptRouter {0} (scheme.toProtocol κ {0})).handle (.inr (.inr (.deliverM1 m1)))).run
      (plainCoinState scheme κ {0} s0 .waitingM1) =
      (fun r => (.inr .ack, plainCoinState scheme κ {0} s0 (.sentM2 r.1 r.2))) <$>
        ProbOracleComp.sample (scheme.round2 κ m1) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  uc_norm [corruptRouter_handle_inr_inr]
  uc_norm [PlainCoinTossScheme.toProtocol, plainCoinState, StateT.run, Finset.mem_singleton, h10,
    ↓reduceIte, bind_pure_comp]

private theorem handle_plainCoin_deliverM3_zero (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) (s0 : CoinParty0State M1 M3 St0) (m2 : M2) (st1 : St1) (m3 : M3) :
    ((corruptRouter {0} (scheme.toProtocol κ {0})).handle (.inr (.inr (.deliverM3 m3)))).run
      (plainCoinState scheme κ {0} s0 (.sentM2 m2 st1)) =
      (fun out1 => (.inr .ack, plainCoinState scheme κ {0} s0 (.done m2 out1))) <$>
        ProbOracleComp.sample (scheme.finish1 κ st1 m3) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  uc_norm [corruptRouter_handle_inr_inr]
  uc_norm [PlainCoinTossScheme.toProtocol, plainCoinState, StateT.run, Finset.mem_singleton, h10,
    ↓reduceIte, bind_pure_comp]

/-- With no corruptions (`C = empty`) and `dummyAdversary`, running `honestCoinTossEnv` on
`scheme.toProtocol` has the exact distribution `scheme.agreeGame kappa`. -/
theorem eval_exec_honestCoinTossEnv (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ honestCoinTossEnv κ z).eval =
      scheme.agreeGame κ := by
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, honestCoinTossEnv,
    PlainCoinTossScheme.agreeGame, init_plainCoinRouter,
    handle_plainCoin_toss0 scheme κ ∅ (Finset.notMem_empty 0),
    handle_plainCoin_toss1 scheme κ ∅ (Finset.notMem_empty 1),
    handle_plainCoin_readM1 scheme κ ∅, handle_plainCoin_deliverM1_empty scheme κ,
    handle_plainCoin_readM2 scheme κ ∅, handle_plainCoin_deliverM2_empty scheme κ,
    handle_plainCoin_readM3 scheme κ ∅, handle_plainCoin_deliverM3_empty scheme κ,
    handle_plainCoin_query0 scheme κ ∅ (Finset.notMem_empty 0),
    handle_plainCoin_query1 scheme κ ∅ (Finset.notMem_empty 1)]
  refine congrArg (PMF.bind _) (funext fun r1 => congrArg (PMF.bind _) (funext fun r2 =>
    congrArg (PMF.bind _) (funext fun ⟨_, out0⟩ => congrArg (PMF.bind _) (funext fun out1 => ?_))))
  cases out0 <;> cases out1 <;> rfl

/-- With no corruptions (`C = empty`) and `dummyAdversary`, running `honestDisagreeEnv` on
`scheme.toProtocol` evaluates to `(scheme.agreeGame kappa).map Bool.not`. -/
theorem eval_exec_real_honestDisagreeEnv (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ honestDisagreeEnv κ z).eval =
      (scheme.agreeGame κ).map Bool.not := by
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, honestDisagreeEnv, honestCoinTossPrefix,
    PlainCoinTossScheme.agreeGame, init_plainCoinRouter,
    handle_plainCoin_toss0 scheme κ ∅ (Finset.notMem_empty 0),
    handle_plainCoin_toss1 scheme κ ∅ (Finset.notMem_empty 1),
    handle_plainCoin_readM1 scheme κ ∅, handle_plainCoin_deliverM1_empty scheme κ,
    handle_plainCoin_readM2 scheme κ ∅, handle_plainCoin_deliverM2_empty scheme κ,
    handle_plainCoin_readM3 scheme κ ∅, handle_plainCoin_deliverM3_empty scheme κ,
    handle_plainCoin_query0 scheme κ ∅ (Finset.notMem_empty 0),
    handle_plainCoin_query1 scheme κ ∅ (Finset.notMem_empty 1)]
  refine congrArg (PMF.bind _) (funext fun r1 => congrArg (PMF.bind _) (funext fun r2 =>
    congrArg (PMF.bind _) (funext fun ⟨_, out0⟩ => congrArg (PMF.bind _) (funext fun out1 => ?_))))
  uc_norm [↓reduceIte, handle_plainCoin_query0 scheme κ ∅ (Finset.notMem_empty 0),
    handle_plainCoin_query1 scheme κ ∅ (Finset.notMem_empty 1)]
  cases out0 with
  | coin b0 => cases out1 with
    | coin b1 => cases b0 <;> cases b1 <;> rfl
    | abort => rfl
  | abort => cases out1 <;> rfl

private def NoAbortEmptyInv (s : CoinTossState) : Prop :=
  s.corrupt0 = false ∧ s.corrupt1 = false ∧ s.aborted0 = false ∧ s.aborted1 = false

private theorem fcoin_noAbortEmptyInv_single (κ : ℕ)
    (q : (Fin 2 × CoinTossInput) ⊕ CoinTossBackdoor) (s : CoinTossState)
    {r : protocolSpec 2 CoinTossInput CoinTossOutput CoinTossBackdoor (Option CoinTossStatus) q ×
      (fcoin.toProtocol κ ∅).State}
    (hr : r ∈ (Machine.closeEval (((fcoin.toProtocol κ ∅).handle q).run s)).support)
    (hs : NoAbortEmptyInv s) : NoAbortEmptyInv r.2 := by
  rcases hs with ⟨hc0, hc1, ha0, ha1⟩
  rcases q with ⟨i, x⟩ | q <;>
    dsimp only [IdealFunctionality.toProtocol, StateT.run] at hr <;>
    rw [Machine.closeEval_sample] at hr
  · by_cases hi : i = 0 <;> cases x <;>
      simp only [fcoin, hi, ↓reduceIte] at hr
    · split_ifs at hr <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure] at hr <;>
        supp_cases hr <;> exact ⟨hc0, hc1, ha0, ha1⟩
    · rw [ProbComp.eval_pure] at hr; supp_cases hr; exact ⟨hc0, hc1, ha0, ha1⟩
    · split_ifs at hr <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure] at hr <;>
        supp_cases hr <;> exact ⟨hc0, hc1, ha0, ha1⟩
    · rw [ProbComp.eval_pure] at hr; supp_cases hr; exact ⟨hc0, hc1, ha0, ha1⟩
  · cases q <;>
      simp only [fcoin, ProbComp.eval_pure] at hr <;>
      supp_cases hr <;>
      dsimp only
    · exact ⟨hc0, hc1, ha0, ha1⟩
    all_goals split_ifs <;> simp_all [NoAbortEmptyInv]

omit [DecidableEq M1] [DecidableEq M2] [DecidableEq M3] in
/-- With no corruptions (`C = empty`), `honestDisagreeEnv` never succeeds against ideal `fcoin`
under any simulator `S`: neither honest party can be aborted, and both delivered coins must
agree. -/
theorem eval_exec_fcoin_honestDisagreeEnv (S : PlainCoinTossSim M1 M2 M3)
    (κ : ℕ) (z : List Bool) :
    (exec fcoin.toProtocol S ∅ honestDisagreeEnv κ z).eval = PMF.pure false := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st₀ hst₀ => ?_
  have hs0 := (mem_support_execMachine_init hst₀).2
  let sInit : CoinTossState :=
    { corrupt0 := decide ((0 : Fin 2) ∈ (∅ : Finset (Fin 2))),
      corrupt1 := decide ((1 : Fin 2) ∈ (∅ : Finset (Fin 2))) }
  change st₀.2 ∈ (pure sInit : ProbComp CoinTossState).eval.support at hs0
  supp_cases hs0
  simp only [honestDisagreeEnv, Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨ready, ⟨stS, sP⟩⟩ hpre => ?_
  have hsP : NoAbortEmptyInv sP :=
    execMachine_invariant_of_mem_support_runFrom fcoin.toProtocol S κ ∅
      (fun a b => NoAbortEmptyInv a → NoAbortEmptyInv b) (fun _ h => h)
      (fun h₁ h₂ h => h₂ (h₁ h)) (fun q s r hr hs => fcoin_noAbortEmptyInv_single κ q s hr hs)
      honestCoinTossPrefix st₀ hpre (hs0 ▸ ⟨rfl, rfl, rfl, rfl⟩)
  cases ready
  · uc_norm [Bool.false_eq_true, ↓reduceIte]
  · have hq0 : ((execMachine fcoin.toProtocol S κ ∅).handle (.inl (0, .query))).run
        (stS, sP) = pure (fcoinQuery0 sP, (stS, sP)) := rfl
    have hq1 : ((execMachine fcoin.toProtocol S κ ∅).handle (.inl (1, .query))).run
        (stS, sP) = pure (fcoinQuery1 sP, (stS, sP)) := rfl
    uc_norm [↓reduceIte, hq0, hq1]
    rcases hsP with ⟨_, _, ha0, ha1⟩
    simp only [fcoinQuery0, fcoinQuery1, ha0, ha1, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> cases sP.coin <;> simp

/-- Against ideal `fcoin` (`C = empty`), `honestDisagreeEnv` achieves distinguishing advantage
`1 - scheme.agreeProb kappa` for every simulator `S`. -/
theorem advantage_honestDisagreeEnv (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (S : PlainCoinTossSim M1 M2 M3) (κ : ℕ) (z : List Bool) :
    advantage scheme.toProtocol fcoin.toProtocol (dummyAdversary 2 _ _) S ∅
      honestDisagreeEnv κ z = 1 - scheme.agreeProb κ := by
  rw [advantage, eval_exec_real_honestDisagreeEnv, eval_exec_fcoin_honestDisagreeEnv,
    Game.advantage_pure_false, Game.succProbability_not, Game.failProbability_eq]
  rfl

/-- In the real execution with `C = {1}` and `dummyAdversary`, `corruptParty1Env scheme` evaluates
to `scheme.agreeGame kappa`. -/
theorem eval_exec_real_corruptParty1Env (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) {1} (corruptParty1Env scheme) κ z).eval =
      scheme.agreeGame κ := by
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, corruptParty1Env,
    PlainCoinTossScheme.agreeGame, init_plainCoinRouter,
    handle_plainCoin_toss0 scheme κ {1} (by decide),
    handle_plainCoin_readM1 scheme κ {1}, handle_plainCoin_deliverM2_one scheme κ,
    handle_plainCoin_readM3 scheme κ {1},
    handle_plainCoin_query0 scheme κ {1} (by decide)]
  refine congrArg (PMF.bind _) (funext fun r1 => congrArg (PMF.bind _) (funext fun r2 =>
    congrArg (PMF.bind _) (funext fun ⟨m3, out0⟩ => ?_)))
  cases out0 with
  | coin b0 =>
    uc_norm
    refine congrArg (PMF.bind _) (funext fun out1 => ?_)
    rcases out1 with (_ | _) | _ <;> cases b0 <;> rfl
  | abort =>
    uc_norm
    exact (PMF.bind_const _ _).symm

/-- In the real execution with `C = {0}` and `dummyAdversary`, running `corruptParty0Env S_1 c`
against `scheme.toProtocol` produces `simulatedCoinGame scheme S_1 c kappa`. -/
theorem eval_exec_real_corruptParty0Env_eq
    (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (S₁ : PlainCoinTossSim M1 M2 M3) (c : Bool) (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) {0} (corruptParty0Env S₁ c) κ z).eval =
      (simulatedCoinGame scheme S₁ c κ).eval := by
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, corruptParty0Env, corruptParty0Prefix,
    simulatedCoinGame, init_plainCoinRouter, handle_plainCoin_toss1 scheme κ {0} (by decide)]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨r1, st1⟩, sF1⟩ => ?_)
  rcases r1 with _ | ⟨(_ | m1) | _ | _ | _⟩ <;>
    try (uc_norm [Bool.false_eq_true, ↓reduceIte]; done)
  uc_norm [handle_plainCoin_deliverM1_zero scheme κ]
  refine congrArg (PMF.bind _) (funext fun ⟨m2, stP1⟩ => ?_)
  uc_norm [handle_plainCoin_readM2 scheme κ {0}]
  refine congrArg (PMF.bind _) (funext fun ⟨r3, sF3⟩ => ?_)
  rcases r3 with _ | ⟨_ | _ | (_ | m3) | _⟩ <;>
    try (uc_norm [Bool.false_eq_true, ↓reduceIte]; done)
  split_ifs with hq
  · uc_norm [handle_plainCoin_deliverM3_zero scheme κ]
    refine congrArg (PMF.bind _) (funext fun out1 => ?_)
    uc_norm [↓reduceIte, handle_plainCoin_query1 scheme κ {0} (by decide)]
    rcases out1 with (_ | _) | _ <;> cases c <;> rfl
  · uc_norm [Bool.false_eq_true, ↓reduceIte]

/-- **Plain-Model Man-in-the-Middle Equivocation Identity:** the real `C = {0}` execution of
`corruptParty0Env S_1 c` against `scheme.toProtocol` with `dummyAdversary` has the exact same
output distribution as the ideal fixed-coin `C = {1}` execution of `corruptParty1Env scheme`
against `fcoinFixed c` with simulator `S_1`. -/
theorem eval_exec_real_corruptParty0Env_eq_exec_fcoinFixed_corruptParty1Env
    (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (S₁ : PlainCoinTossSim M1 M2 M3) (c : Bool) (κ : ℕ) (z₁ z₂ : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) {0} (corruptParty0Env S₁ c) κ z₁).eval =
      (exec (fcoinFixed c).toProtocol S₁ {1} (corruptParty1Env scheme) κ z₂).eval := by
  rw [eval_exec_real_corruptParty0Env_eq, eval_exec_fcoinFixed_corruptParty1Env_eq]

end ExecutionLaws

/-! ### Ideal-world `1 / 2` cap on forcing `.coin c` for honest party `1` -/

private theorem fcoinQuery1_ne_of_coin_allowed (c : Bool) {s : CoinTossState}
    (hs : s.coin = none ∨ s.coin = some (!c)) :
    fcoinQuery1 s ≠ some (.coin c) := by
  simp only [fcoinQuery1]
  split_ifs
  · intro h; cases h
  · intro h; cases h
  · rcases hs with h | h <;> simp only [h, Option.map_none, Option.map_some]
    · intro h'; cases h'
    · cases c <;> decide
  · intro h; cases h

private theorem eval_exec_fcoinFixed_corruptParty0Env_not
    (S₁ S₀ : PlainCoinTossSim M1 M2 M3) (c : Bool) (κ : ℕ) (z : List Bool) :
    (exec (fcoinFixed (!c)).toProtocol S₀ {0} (corruptParty0Env S₁ c) κ z).eval =
      PMF.pure false := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st₀ hst₀ => ?_
  have hs0 := (mem_support_execMachine_init hst₀).2
  let sInit : CoinTossState :=
    { corrupt0 := decide ((0 : Fin 2) ∈ ({0} : Finset (Fin 2))),
      corrupt1 := decide ((1 : Fin 2) ∈ ({0} : Finset (Fin 2))) }
  change st₀.2 ∈ (pure sInit : ProbComp CoinTossState).eval.support at hs0
  supp_cases hs0
  simp only [corruptParty0Env, Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨ready, ⟨stS, sP⟩⟩ hpre => ?_
  have hsP : sP.coin = none ∨ sP.coin = some (!c) :=
    mem_support_execMachine_fcoinFixed_coin S₀ (!c) κ {0} (corruptParty0Prefix S₁ c κ) st₀ hpre
      (Or.inl (congrArg CoinTossState.coin hs0))
  cases ready
  · uc_norm [Bool.false_eq_true, ↓reduceIte]
  · have hq1 : ((execMachine (fcoinFixed (!c)).toProtocol S₀ κ {0}).handle (.inl (1, .query))).run
        (stS, sP) = pure (fcoinQuery1 sP, (stS, sP)) := rfl
    uc_norm [↓reduceIte, hq1, decide_eq_false (fcoinQuery1_ne_of_coin_allowed c hsP)]

/-- **Ideal-World `1 / 2` Cap (`C = {0}`):** for every simulator `S_0` (even unbounded), every
simulator `S_1`, and either target bit `c`, the probability that `corruptParty0Env S_1 c`
succeeds against ideal `fcoin` is at most `1 / 2`. -/
theorem succProbability_exec_fcoin_corruptParty0Env_le_half
    (S₁ S₀ : PlainCoinTossSim M1 M2 M3) (c : Bool) (κ : ℕ) (z : List Bool) :
    Game.succProbability (exec fcoin.toProtocol S₀ {0} (corruptParty0Env S₁ c) κ z).eval ≤
      1 / 2 := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
    eval_exec_fcoin_eq_bind_fcoinFixed S₀ {0} (corruptParty0Env S₁ c) κ z, PMF.bind_apply,
    tsum_bool]
  have hnot := eval_exec_fcoinFixed_corruptParty0Env_not S₁ S₀ c κ z
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    simp only [one_div, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
  rw [hhalf]
  cases c with
  | false =>
    simp only [Bool.not_false] at hnot
    rw [hnot, PMF.pure_apply_of_ne _ _ (by decide), mul_zero, add_zero, eval_unifBool_apply]
    exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ true)
  | true =>
    simp only [Bool.not_true] at hnot
    rw [hnot, PMF.pure_apply_of_ne _ _ (by decide), mul_zero, zero_add, eval_unifBool_apply]
    exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ true)

/-! ### Quantitative Canetti-Fischlin trade-off and impossibility theorems -/

section TradeOff

variable [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]

private theorem two_mul_succProbability_bind_unifBool (f : Bool → Game) :
    2 * Game.succProbability (unifBool.eval.bind f) =
      Game.succProbability (f false) + Game.succProbability (f true) := by
  rw [← ENNReal.coe_inj]
  simp only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_ofNat, Game.coe_succProbability_ennreal,
    PMF.bind_apply, tsum_bool, eval_unifBool_apply]
  rw [mul_add, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    one_mul, one_mul]

/-- **Sharp Quantitative Canetti-Fischlin Trade-Off for UC Coin Tossing:** for every plain-model
three-message coin-tossing scheme `scheme`, every `C = {1}` simulator `S_1`, and every `C = {0}`
simulator `S_0`, twice the honest agreement probability `2 * scheme.agreeProb kappa` is at most
`1` plus twice the `C = {1}` distinguishing advantage on `corruptParty1Env scheme` plus the two
`C = {0}` distinguishing advantages on `corruptParty0Env S_1 false` and
`corruptParty0Env S_1 true`. -/
theorem two_mul_agreeProb_le_one_add_advantage
    (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (S₁ S₀ : PlainCoinTossSim M1 M2 M3) (κ : ℕ) (z : List Bool) :
    2 * scheme.agreeProb κ ≤
      1 +
      2 * advantage scheme.toProtocol fcoin.toProtocol (dummyAdversary 2 _ _) S₁ {1}
        (corruptParty1Env scheme) κ z +
      advantage scheme.toProtocol fcoin.toProtocol (dummyAdversary 2 _ _) S₀ {0}
        (corruptParty0Env S₁ false) κ z +
      advantage scheme.toProtocol fcoin.toProtocol (dummyAdversary 2 _ _) S₀ {0}
        (corruptParty0Env S₁ true) κ z := by
  let adv1 := advantage scheme.toProtocol fcoin.toProtocol (dummyAdversary 2 _ _) S₁ {1}
    (corruptParty1Env scheme) κ z
  let adv0 (c : Bool) := advantage scheme.toProtocol fcoin.toProtocol (dummyAdversary 2 _ _) S₀ {0}
    (corruptParty0Env S₁ c) κ z
  have hhop1 : scheme.agreeProb κ ≤
      Game.succProbability (exec fcoin.toProtocol S₁ {1} (corruptParty1Env scheme) κ z).eval +
        adv1 := by
    rw [PlainCoinTossScheme.agreeProb, ← eval_exec_real_corruptParty1Env scheme κ z]
    exact Game.succProbability_le_add_of_advantage_le le_rfl
  have hsplit :
      2 * Game.succProbability (exec fcoin.toProtocol S₁ {1} (corruptParty1Env scheme) κ z).eval =
        Game.succProbability
          (exec (fcoinFixed false).toProtocol S₁ {1} (corruptParty1Env scheme) κ z).eval +
        Game.succProbability
          (exec (fcoinFixed true).toProtocol S₁ {1} (corruptParty1Env scheme) κ z).eval := by
    rw [eval_exec_fcoin_eq_bind_fcoinFixed S₁ {1} (corruptParty1Env scheme) κ z]
    exact two_mul_succProbability_bind_unifBool _
  have hbit (c : Bool) :
      Game.succProbability
        (exec (fcoinFixed c).toProtocol S₁ {1} (corruptParty1Env scheme) κ z).eval ≤
        1 / 2 + adv0 c := by
    rw [← eval_exec_real_corruptParty0Env_eq_exec_fcoinFixed_corruptParty1Env scheme S₁ c κ z z]
    exact (Game.succProbability_le_add_of_advantage_le
      (g₁ := (exec fcoin.toProtocol S₀ {0} (corruptParty0Env S₁ c) κ z).eval) le_rfl).trans
      (add_le_add (succProbability_exec_fcoin_corruptParty0Env_le_half S₁ S₀ c κ z) le_rfl)
  calc
    2 * scheme.agreeProb κ
      ≤ 2 * (Game.succProbability
            (exec fcoin.toProtocol S₁ {1} (corruptParty1Env scheme) κ z).eval + adv1) :=
        mul_le_mul_of_nonneg_left hhop1 (by norm_num)
    _ = Game.succProbability
          (exec (fcoinFixed false).toProtocol S₁ {1} (corruptParty1Env scheme) κ z).eval +
        Game.succProbability
          (exec (fcoinFixed true).toProtocol S₁ {1} (corruptParty1Env scheme) κ z).eval +
        2 * adv1 := by rw [mul_add, hsplit]
    _ ≤ (1 / 2 + adv0 false) + (1 / 2 + adv0 true) + 2 * adv1 :=
        add_le_add (add_le_add (hbit false) (hbit true)) le_rfl
    _ = 1 + 2 * adv1 + adv0 false + adv0 true := by ring

/-- Arithmetic reduction turning the Canetti-Fischlin inequality
`2 * a <= 1 + 2 * d1 + d0f + d0t` together with `d1 <= e1` and `d0f, d0t <= e0` into
`a <= 1 / 2 + e1 + e0`. -/
theorem half_add_of_two_mul_le {a d1 d0f d0t e1 e0 : ℝ≥0}
    (htr : 2 * a ≤ 1 + 2 * d1 + d0f + d0t)
    (h1 : d1 ≤ e1) (h0f : d0f ≤ e0) (h0t : d0t ≤ e0) :
    a ≤ 1 / 2 + e1 + e0 := by
  refine le_of_mul_le_mul_left ?_ (by norm_num : (0 : ℝ≥0) < 2)
  calc
    2 * a ≤ 1 + 2 * e1 + e0 + e0 :=
      htr.trans (add_le_add (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left h1 (by norm_num))) h0f) h0t)
    _ = 2 * (1 / 2 + e1 + e0) := by ring

/-- **Concrete `Game.IndistinguishableWithin` Trade-Off for Plain-Model UC Coin Tossing:** given
pointwise call budgets `p2` for `scheme.round2 kappa`, `pF` for `scheme.finish1 kappa`, and `tS`
for `S_1 kappa {1}`, query-bounded `Game.IndistinguishableWithin` at `C = {1}` (error `eps_1`)
and at `C = {0}` (error `eps_0`, any simulator `S_0`) imply
`scheme.agreeProb kappa <= 1 / 2 + eps_1 kappa (p2 + pF + 5) + eps_0 kappa (4 * tS + 5)`. -/
theorem agreeProb_le_of_indistinguishableWithin
    {scheme : PlainCoinTossScheme M1 M2 M3 St0 St1}
    {S₁ S₀ : PlainCoinTossSim M1 M2 M3} {κ p2 pF tS : ℕ} (z : List Bool)
    (h2 : ∀ m1, (scheme.round2 κ m1).IsQueryBounded p2)
    (hF : ∀ st1 m3, (scheme.finish1 κ st1 m3).IsQueryBounded pF)
    (hS : (S₁ κ {1}).IsBounded tS) {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (h1 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 CoinTossInput CoinTossOutput
        (RoutedNetQ 2 CoinTossInput (PlainCoinTossNetQ M1 M2 M3))
        (RoutedNetR CoinTossOutput (PlainCoinTossNetR M1 M2 M3))) κ' =>
        (exec scheme.toProtocol (dummyAdversary 2 _ _) {1} Z κ' z).eval)
      (fun Z κ' => (exec fcoin.toProtocol S₁ {1} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₁)
    (h0 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 CoinTossInput CoinTossOutput
        (RoutedNetQ 2 CoinTossInput (PlainCoinTossNetQ M1 M2 M3))
        (RoutedNetR CoinTossOutput (PlainCoinTossNetR M1 M2 M3))) κ' =>
        (exec scheme.toProtocol (dummyAdversary 2 _ _) {0} Z κ' z).eval)
      (fun Z κ' => (exec fcoin.toProtocol S₀ {0} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₀) :
    scheme.agreeProb κ ≤ 1 / 2 + ε₁ κ (p2 + pF + 5) + ε₀ κ (4 * tS + 5) := by
  have htr := two_mul_agreeProb_le_one_add_advantage scheme S₁ S₀ κ z
  have hr1 : advantage scheme.toProtocol fcoin.toProtocol (dummyAdversary 2 _ _) S₁ {1}
      (corruptParty1Env scheme) κ z ≤ ε₁ κ (p2 + pF + 5) :=
    h1 κ (p2 + pF + 5) _ (isQueryBounded_corruptParty1Env h2 hF z)
  have hcF : advantage scheme.toProtocol fcoin.toProtocol (dummyAdversary 2 _ _) S₀ {0}
      (corruptParty0Env S₁ false) κ z ≤ ε₀ κ (4 * tS + 5) :=
    h0 κ (4 * tS + 5) _ (isQueryBounded_corruptParty0Env hS false z)
  have hcT : advantage scheme.toProtocol fcoin.toProtocol (dummyAdversary 2 _ _) S₀ {0}
      (corruptParty0Env S₁ true) κ z ≤ ε₀ κ (4 * tS + 5) :=
    h0 κ (4 * tS + 5) _ (isQueryBounded_corruptParty0Env hS true z)
  exact half_add_of_two_mul_le htr hr1 hcF hcT

/-- **Concrete Impossibility against the Dummy Adversary (`EmulatesDummyWithin`):** if
`scheme.round2` and `scheme.finish1` have polynomial call budgets `p2` and `pF` and
`1 / 2 + eps (p2 + pF + 5) kappa + eps (4 * pD + 5) kappa < scheme.agreeProb kappa`, then
`scheme.toProtocol` does not emulate `fcoin.toProtocol` against `dummyAdversary` within
`(pD, eps)`. -/
theorem not_emulatesDummyWithin_fcoin
    {scheme : PlainCoinTossScheme M1 M2 M3 St0 St1}
    {p2 pF : Polynomial ℕ}
    (h2 : ∀ κ m1, (scheme.round2 κ m1).IsQueryBounded (p2.eval κ))
    (hF : ∀ κ st1 m3, (scheme.finish1 κ st1 m3).IsQueryBounded (pF.eval κ))
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : 1 / 2 + ε (p2 + pF + 5) κ + ε (4 * pD + 5) κ < scheme.agreeProb κ) :
    ¬ EmulatesDummyWithin scheme.toProtocol fcoin.toProtocol pD ε := by
  rintro ⟨S, hS_poly, hadv⟩
  have htr := two_mul_agreeProb_le_one_add_advantage scheme S S κ []
  have hr1 := hadv {1} _ _ (corruptParty1Env_polyBounded h2 hF) κ []
  have hcF := hadv {0} _ _ (corruptParty0Env_polyBounded (fun κ' => hS_poly κ' {1}) false) κ []
  have hcT := hadv {0} _ _ (corruptParty0Env_polyBounded (fun κ' => hS_poly κ' {1}) true) κ []
  exact not_lt_of_ge (half_add_of_two_mul_le htr hr1 hcF hcT) hgap

/-- **Concrete Impossibility of UC Coin Tossing (`RealizesWithin`):** if `scheme.round2` and
`scheme.finish1` have polynomial call budgets `p2` and `pF` and at security parameter `kappa`,
for every dummy-adversary simulator budget `pD` satisfying `SimPolyBound g 1 pD`,
`1 / 2 + eps 1 (p2 + pF + 5) kappa + eps 1 (4 * pD + 5) kappa < scheme.agreeProb kappa`,
then `scheme.toProtocol` does not UC-realize `fcoin` within `(g, eps)`. -/
theorem not_realizesWithin_fcoin
    {scheme : PlainCoinTossScheme M1 M2 M3 St0 St1}
    {p2 pF : Polynomial ℕ}
    (h2 : ∀ κ m1, (scheme.round2 κ m1).IsQueryBounded (p2.eval κ))
    (hF : ∀ κ st1 m3, (scheme.finish1 κ st1 m3).IsQueryBounded (pF.eval κ))
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : ∀ pD, SimPolyBound g 1 pD →
      1 / 2 + ε 1 (p2 + pF + 5) κ + ε 1 (4 * pD + 5) κ < scheme.agreeProb κ) :
    ¬ RealizesWithin scheme.toProtocol fcoin g ε := fun h =>
  h.emulatesDummyWithin.elim fun pD ⟨hg, hd⟩ =>
    not_emulatesDummyWithin_fcoin h2 hF pD (ε 1) κ (hgap pD hg) hd

/-- **Asymptotic Plain-Model Impossibility of UC Two-Party Coin Tossing:** no plain-model
three-message coin-tossing scheme whose party-1 algorithms `round2` and `finish1` are
polynomial-call bounded UC-realizes `fcoin` in the statistical, call-bounded sense of `Realizes`
(with no completeness hypothesis). -/
theorem not_realizes_fcoin
    {scheme : PlainCoinTossScheme M1 M2 M3 St0 St1}
    {p2 pF : Polynomial ℕ}
    (h2 : ∀ κ m1, (scheme.round2 κ m1).IsQueryBounded (p2.eval κ))
    (hF : ∀ κ st1 m3, (scheme.finish1 κ st1 m3).IsQueryBounded (pF.eval κ)) :
    ¬ Realizes scheme.toProtocol fcoin := by
  intro hreal
  obtain ⟨S, pD, hS_poly, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨εE, hεE_neg, hεE⟩ := hsim 10
  obtain ⟨ε₁, hε₁_neg, hε₁⟩ := hsim (p2 + pF + 5)
  obtain ⟨ε₀, hε₀_neg, hε₀⟩ := hsim (4 * pD + 5)
  have ht : Filter.Tendsto (fun κ => εE κ + (ε₁ κ + ε₀ κ)) Filter.atTop (nhds 0) := by
    simpa only [Pi.add_apply, pow_zero, one_mul] using (hεE_neg.add (hε₁_neg.add hε₀_neg)) 0
  obtain ⟨κ, hκ_lt⟩ := (ht.eventually_lt_const (by norm_num : (0 : ℝ≥0) < 1 / 2)).exists
  have htr := two_mul_agreeProb_le_one_add_advantage scheme S S κ []
  have hrE := hεE ∅ _ honestDisagreeEnv_polyBounded κ []
  have hr1 := hε₁ {1} _ (corruptParty1Env_polyBounded h2 hF) κ []
  have hcF := hε₀ {0} _ (corruptParty0Env_polyBounded (fun κ' => hS_poly κ' {1}) false) κ []
  have hcT := hε₀ {0} _ (corruptParty0Env_polyBounded (fun κ' => hS_poly κ' {1}) true) κ []
  have hagree : scheme.agreeProb κ ≤ 1 / 2 + (ε₁ κ + ε₀ κ) := by
    simpa only [add_assoc] using half_add_of_two_mul_le htr hr1 hcF hcT
  have hdisagree : 1 - scheme.agreeProb κ ≤ εE κ :=
    (advantage_honestDisagreeEnv scheme S κ []).symm.trans_le hrE
  have h1 : (1 : ℝ≥0) ≤ 1 / 2 + (εE κ + (ε₁ κ + ε₀ κ)) := by
    calc (1 : ℝ≥0) ≤ scheme.agreeProb κ + εE κ := tsub_le_iff_left.mp hdisagree
      _ ≤ (1 / 2 + (ε₁ κ + ε₀ κ)) + εE κ := add_le_add hagree le_rfl
      _ = 1 / 2 + (εE κ + (ε₁ κ + ε₀ κ)) := by ring
  have hhalf : (1 / 2 : ℝ≥0) ≤ εE κ + (ε₁ κ + ε₀ κ) := le_of_add_le_add_left
    (a := (1 / 2 : ℝ≥0)) (by simpa only [show (1 / 2 : ℝ≥0) + 1 / 2 = 1 by ring] using h1)
  exact not_lt_of_ge hhalf hκ_lt

end TradeOff

end Environments

/-! ### Closed non-vacuous witnesses -/

/-- Closed plain-model coin-tossing witness: party `0` flips a fair bit `b <- unifBool` and sends
it in round `1`; both parties output `.coin b`. -/
@[expose] def senderChoiceCoinScheme : PlainCoinTossScheme Bool Unit Unit Bool Bool where
  round1 _ := (fun b => (b, b)) <$> unifBool
  round2 _ m1 := pure ((), m1)
  round3 _ st0 _ := pure ((), .coin st0)
  finish1 _ st1 _ := pure (.coin st1)

/-- `senderChoiceCoinScheme` is perfectly complete: honest parties always agree on party `0`'s
bit. -/
theorem senderChoiceCoinScheme_agreeProb (κ : ℕ) :
    senderChoiceCoinScheme.agreeProb κ = 1 := by
  have hgame : senderChoiceCoinScheme.agreeGame κ = PMF.pure true := by
    simp only [PlainCoinTossScheme.agreeGame, senderChoiceCoinScheme, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, PMF.pure_bind, Function.comp_def,
      decide_true]
    exact PMF.bind_const _ _
  simp only [PlainCoinTossScheme.agreeProb, hgame, Game.succProbability_pure_true]

private example : ¬ Realizes senderChoiceCoinScheme.toProtocol fcoin :=
  not_realizes_fcoin (p2 := 0) (pF := 0)
    (fun _ _ => OracleComp.IsCostBounded.pure _ _)
    (fun _ _ _ => OracleComp.IsCostBounded.pure _ _)

private example :
    ¬ RealizesWithin senderChoiceCoinScheme.toProtocol fcoin 0 (fun _ _ _ => 1 / 8) := by
  refine not_realizesWithin_fcoin (p2 := 0) (pF := 0)
    (fun _ _ => OracleComp.IsCostBounded.pure _ _)
    (fun _ _ _ => OracleComp.IsCostBounded.pure _ _) 0 (fun _ _ _ => 1 / 8) 0 fun _ _ => ?_
  rw [senderChoiceCoinScheme_agreeProb]
  norm_num

private example (S₁ S₀ : PlainCoinTossSim Bool Unit Unit) (hS : (S₁ 0 {1}).IsBounded 0) :
    ¬ (Game.IndistinguishableWithin
        (fun (Z : Environment 2 CoinTossInput CoinTossOutput
          (RoutedNetQ 2 CoinTossInput (PlainCoinTossNetQ Bool Unit Unit))
          (RoutedNetR CoinTossOutput (PlainCoinTossNetR Bool Unit Unit))) κ' =>
          (exec senderChoiceCoinScheme.toProtocol (dummyAdversary 2 _ _) {1} Z κ' []).eval)
        (fun Z κ' => (exec fcoin.toProtocol S₁ {1} Z κ' []).eval)
        (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q) (fun _ _ => 1 / 8) ∧
      Game.IndistinguishableWithin
        (fun (Z : Environment 2 CoinTossInput CoinTossOutput
          (RoutedNetQ 2 CoinTossInput (PlainCoinTossNetQ Bool Unit Unit))
          (RoutedNetR CoinTossOutput (PlainCoinTossNetR Bool Unit Unit))) κ' =>
          (exec senderChoiceCoinScheme.toProtocol (dummyAdversary 2 _ _) {0} Z κ' []).eval)
        (fun Z κ' => (exec fcoin.toProtocol S₀ {0} Z κ' []).eval)
        (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q) (fun _ _ => 1 / 8)) := by
  rintro ⟨h1, h0⟩
  have hle := agreeProb_le_of_indistinguishableWithin (p2 := 0) (pF := 0) (tS := 0) []
    (fun _ => OracleComp.IsCostBounded.pure _ _)
    (fun _ _ => OracleComp.IsCostBounded.pure _ _) hS h1 h0
  rw [senderChoiceCoinScheme_agreeProb, ← NNReal.coe_le_coe] at hle
  push_cast at hle
  norm_num at hle

end Cslib.Crypto.Protocols.UC
