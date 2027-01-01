/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.Attestation.RealExec
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-Model Unauthenticated-Network Impossibility for Ideal Attestation (`fplatQuoteWith`)

This module proves original concrete quantitative forgery/MITM trade-offs and sharp statistical
call-bounded UC impossibility theorems at `C = empty` (both platform `0` and verifier `1` honest)
for any plain-model unauthenticated-network protocol `PlainAttestProtocol` (`Defs.lean`) targeting
`fplatQuoteWith checkEpoch` (`fplatQuote` or `fplatQuoteNoCounter`,
`CslibFrontier/Crypto/Protocols/UC/Functionality/Attestation.lean`) without trusted hardware, PKI,
or CRS setup.

## Post-`keyGen` forgery and MITM attack

In the real execution against `dummyAdversary` at `C = empty`, `forgeAttestEnv P ... chooseHost`
provisions public parameters `(pk, hk)` on honest platform `0` along `keyGenSched` (recording the
public network transcript `tau`) and reads `pollParams`, then never activates real party `0` for
`install` or `attest`. Instead, it reconstructs a deterministic host state `chooseHost kappa tau
pk hk` and locally simulates platform `0` (`install`, `attest`, `attestSched`, `pollQuote`,
`verifySched`) against real verifier `1` over the unauthenticated network queries `deliverTo1` and
`step1To0`. Because `P.init0` and `P.init1` are independent, `keyGenPrefixComp` factors
conditionally on `tau` (`eval_keyGenPrefixComp_toNNReal_eq_mul`), and the zero-query Bayes-optimal
reconstruction `optimalHostState` (`optForgeAttestEnv`) achieves forgery probability at least
`P.acceptProb` (`acceptProb_le_forgeProb_optimalHostState`).

In the ideal execution against `fplatQuoteWith checkEpoch` at `C = empty`, because honest party `0`
never receives `attest` (and `0` is not in `empty`), `pendingAttest = none` and `quoteLog = []`
throughout; once `pollParams` returns `some (.params pk hk)`, `params = some (pk, hk)` is permanent
and every `deliverVerify` on `verify pk hk stmt sig` is rejected unconditionally by
`AttestState.verdict_of_unquoted` for every simulator `S` (even computationally unbounded). Hence
`forgeAttestEnv` outputs `false` with probability `1`
(`eval_exec_fplatQuoteWith_forgeAttestEnv_eq_pure_false`).

## Contrast with hardware/signature computational realization

In `CslibFrontier/Crypto/Protocols/UC/Constructions/UCAttestation.lean` (and `Realize.lean`),
`piPlatQuote` realizes `fplatQuote` **computationally** (`platQuote_close`) assuming an EUF-CMA
signature scheme and a collision-resistant hash function, where the environment carries `(pk, hk)`
from `pollParams` to `verify`. In the **statistical** call-bounded UC model (`UC.Realizes`), where
environments have unbounded local computation between calls, even non-interactive signature-based
protocols fall to `optForgeAttestEnv` (which recovers a valid host state for `(tau, pk, hk)` with
zero extra calls).

## Honest scope and model boundaries

- `EmulatesDummyWithin`, `RealizesWithin`, and `Realizes` are statistical, call-bounded notions:
  local computation is unbounded, `Environment.PolyBounded` counts private samples plus external
  queries (`isQueryBounded_forgeAttestEnv`), and `TypedPush` counts only external queries
  (`isExtQueryBounded_forgeAttestEnv`).
- Simulators receive the static corruption set `C` (here `C = empty`) and are fixed before the
  environment is chosen; environment-dependent simulators are not covered.
- `PlainAttestProtocol.toProtocol` never overwrites an honest party's local I/O output.
- The asymptotic impossibility `not_realizes_fplatQuoteWith` uses sharp `not Negligible`
  completeness and eventual query/schedule bounds (dropping unused `send0`/`recv0` handler bounds
  for empty schedules).
- Closed non-vacuous `private example` witnesses cover a deterministic non-interactive protocol
  (`acceptProb = 1`), a fractional-completeness protocol (`0 < acceptProb = 1/2 < 1`), an
  always-rejecting protocol (`acceptProb = 0`), and a three-phase interactive handshake protocol
  (`acceptProb = 1`).

## Main results

* `Cslib.Crypto.Protocols.UC.Attestation.eval_exec_fplatQuoteWith_forgeAttestEnv_eq_pure_false`:
  exact ideal `PMF.pure false` law against `fplatQuoteWith checkEpoch` for every unbounded
  simulator `S`.
* `Cslib.Crypto.Protocols.UC.Attestation.advantage_forgeAttestEnv_eq_forgeProb`: exact
  quantitative advantage identity (`advantage = P.forgeProb`, complemented by
  `acceptProb_le_forgeProb_optimalHostState` in
  `CslibFrontier/Crypto/Protocols/UC/Impossibility/Attestation/RealExec.lean`).
* `Cslib.Crypto.Protocols.UC.Attestation.not_emulatesDummyWithin_fplatQuoteWith`,
  `not_realizesWithin_fplatQuoteWith`, `not_realizes_fplatQuoteWith`: concrete single-`kappa` and
  sharp asymptotic (`not Negligible`) statistical UC impossibility against `fplatQuoteWith`
  (`fplatQuote` and `fplatQuoteNoCounter`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework, static
  corruptions, and unauthenticated-network setup limitations.
* Background context: R. Pass, E. Shi, and F. Tramer, *Formal Abstractions for Attested Execution
  Secure Processors*, EUROCRYPT 2017.
-/

namespace Cslib.Crypto.Protocols.UC.Attestation

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal ENNReal

/-! ### Ideal-world zero forgery against `fplatQuoteWith` -/

private structure AttestPreForgeInv (s : AttestState) : Prop where
  honest : s.platformCorrupt = false
  noPendingAttest : s.pendingAttest = none
  emptyQuoteLog : s.quoteLog = []
  noPendingVerify : s.pendingVerify = none
  noVerifyOut : s.verifyOut = none

private structure AttestPostVerifyInv (pk hk : List Bool) (s : AttestState) : Prop where
  honest : s.platformCorrupt = false
  paramsEq : s.params = some (pk, hk)
  noPendingAttest : s.pendingAttest = none
  emptyQuoteLog : s.quoteLog = []
  pendingReqParams : ∀ req, s.pendingVerify = some req → req.pk = pk ∧ req.hk = hk
  noTrueVerifyOut : s.verifyOut ≠ some true

private theorem AttestPreForgeInv.onBackdoor {s : AttestState} (hs : AttestPreForgeInv s)
    (q : AttestBackQ) :
    AttestPreForgeInv (fplatQuoteOnBackdoor q s).2 ∧
      ∀ pk hk, s.params = some (pk, hk) → (fplatQuoteOnBackdoor q s).2.params = some (pk, hk) := by
  cases q with
  | pollKeyGen | listEnclaves | pollAttest | pollVerify => exact ⟨hs, fun _ _ h => h⟩
  | deliverKeyGen pk' hk' =>
    dsimp only [fplatQuoteOnBackdoor]
    split_ifs with hc
    · have hnone : s.params = none :=
        (AttestState.acceptsParams_iff.mp (Bool.and_eq_true_iff.mp hc).2).1
      exact ⟨⟨hs.honest, hs.noPendingAttest, hs.emptyQuoteLog, hs.noPendingVerify, hs.noVerifyOut⟩,
        fun _ _ hp => nomatch hnone.symm.trans hp⟩
    · exact ⟨hs, fun _ _ h => h⟩
  | deliverQuote _ =>
    simp only [fplatQuoteOnBackdoor, hs.noPendingAttest]
    exact ⟨hs, fun _ _ h => h⟩
  | deliverVerify _ =>
    simp only [fplatQuoteOnBackdoor, hs.noPendingVerify]
    exact ⟨hs, fun _ _ h => h⟩

private theorem AttestPostVerifyInv.onBackdoor {pk hk : List Bool} {s : AttestState}
    (hs : AttestPostVerifyInv pk hk s) (q : AttestBackQ) :
    AttestPostVerifyInv pk hk (fplatQuoteOnBackdoor q s).2 := by
  cases q with
  | pollKeyGen | listEnclaves | pollAttest | pollVerify => exact hs
  | deliverKeyGen pk' hk' =>
    simp only [fplatQuoteOnBackdoor, AttestState.acceptsParams, hs.paramsEq, Option.isNone_some,
      Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact hs
  | deliverQuote _ =>
    simp only [fplatQuoteOnBackdoor, hs.noPendingAttest]
    exact hs
  | deliverVerify ok =>
    dsimp only [fplatQuoteOnBackdoor]
    cases hp : s.pendingVerify with
    | none => exact hs
    | some req =>
      obtain ⟨rfl, rfl⟩ := hs.pendingReqParams req hp
      have hvf : (s.verdict req ok).1 = false :=
        AttestState.verdict_of_unquoted hs.paramsEq hs.honest
          (fun _ hm => List.not_mem_nil (hs.emptyQuoteLog ▸ hm)) ok
      exact ⟨hs.honest, hs.paramsEq, hs.noPendingAttest, hs.emptyQuoteLog,
        (fun _ h => nomatch h), by simp [hvf]⟩

private theorem queriesSatisfy_advOnly_runHonestSchedTrace (Msg : Type)
    (sched : List AttestRelayDir) :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (fun _ => False) (fun _ => True)))
      (runHonestSchedTrace Msg sched) := by
  induction sched with
  | nil => exact OracleComp.QueriesSatisfy.pure _
  | cons dir rest ih =>
    cases dir <;> dsimp only [runHonestSchedTrace]
    all_goals
      refine (OracleComp.QueriesSatisfy.query trivial).bind fun r => ?_
      rcases r with _ | (_ | m)
      · exact ih.bind fun _ => OracleComp.QueriesSatisfy.pure _
      · exact ih.bind fun _ => OracleComp.QueriesSatisfy.pure _
      · exact (OracleComp.QueriesSatisfy.query trivial).bind fun _ =>
          ih.bind fun _ => OracleComp.QueriesSatisfy.pure _

private theorem queriesSatisfy_advOnly_runForgeSched {S0 S1 Msg : Type}
    (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ) (sched : List AttestRelayDir) (s0 : S0) :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (fun _ => False) (fun _ => True)))
      (runForgeSched P κ sched s0) := by
  induction sched generalizing s0 with
  | nil => exact OracleComp.QueriesSatisfy.pure _
  | cons dir rest ih =>
    cases dir with
    | toVerifier =>
      dsimp only [runForgeSched]
      refine (ProbOracleComp.QueriesSatisfy.sample _).bind fun ⟨m?, s0'⟩ => ?_
      cases m? with
      | none => exact ih s0'
      | some _ => exact (OracleComp.QueriesSatisfy.query trivial).bind fun _ => ih s0'
    | toHost =>
      dsimp only [runForgeSched]
      refine (OracleComp.QueriesSatisfy.query trivial).bind fun r => ?_
      rcases r with _ | (_ | m)
      · exact ih s0
      · exact ih s0
      · exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun s0' => ih s0'

private theorem ideal_advOnly_inv {AdvQ AdvR α : Type} (checkEpoch : Bool)
    (S : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    (κ : ℕ) (Inv : AttestState → Prop) (hBack : ∀ bq s, Inv s → Inv (fplatQuoteOnBackdoor bq s).2)
    (prog : ProbOracleComp (execSpec 2 AttestInput AttestOutput AdvQ AdvR) α)
    (hprog : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (fun _ => False) (fun _ => True))) prog)
    {st₀ st₁ : (execMachine (fplatQuoteWith checkEpoch).toProtocol S κ ∅).State}
    (hs₀ : Inv st₀.2) {a : α}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fplatQuoteWith checkEpoch).toProtocol S κ ∅).runFrom prog st₀)).support) :
    Inv st₁.2 :=
  execMachine_ideal_invariant_of_mem_support_runFrom (fplatQuoteWith checkEpoch) S κ ∅
    (Sum.elim (fun _ => False) (fun _ => True)) Inv (fun _ _ _ h => h.elim)
    (fun i _ _ hi => (Finset.notMem_empty i hi).elim)
    (fun bq s hs r hr => by
      have hr' : r = fplatQuoteOnBackdoor bq s :=
        (PMF.mem_support_pure_iff _ _).mp (by simpa [fplatQuoteWith, StateT.run] using hr)
      exact hr' ▸ hBack bq s hs)
    prog hprog hs₀ hx

private theorem ideal_verify_tail_false {S0 S1 Msg : Type} (checkEpoch : Bool)
    (P : PlainAttestProtocol S0 S1 Msg) (verifySched : List AttestRelayDir)
    (stmt : QuoteClaim) (pk hk sig : List Bool) (s0 : S0)
    (S : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR
      (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
      (RoutedNetR AttestOutput (Option Msg)))
    (κ : ℕ) {st st' : (execMachine (fplatQuoteWith checkEpoch).toProtocol S κ ∅).State}
    (hInv : AttestPreForgeInv st.2) (hpar : st.2.params = some (pk, hk)) {b : Bool}
    (hout : (b, st') ∈ (Machine.closeEval
      ((execMachine (fplatQuoteWith checkEpoch).toProtocol S κ ∅).runFrom
        (do
          let _ ← queryParty 1 (.verify pk hk stmt sig)
          let _ ← runForgeSched P κ verifySched s0
          let rVer ← queryParty 1 .pollVerify
          pure (decide (rVer = some (.verified true)))) st)).support) :
    b = false := by
  rw [Machine.runFrom_bind, Machine.closeEval_bind] at hout
  supp_cases hout with ⟨⟨_, st₁⟩, hver, hout⟩
  obtain ⟨-, -, hs₁⟩ := mem_support_execMachine_ideal_queryParty_of_pure
    (Finset.notMem_empty 1) rfl hver
  have hPost₁ : AttestPostVerifyInv pk hk st₁.2 := by
    rw [hs₁]
    simp only [AttestSlots.onInput_one, AttestSlots.onVerifier,
      hInv.noPendingVerify, Option.isNone_none, ↓reduceIte]
    exact ⟨hInv.honest, hpar, hInv.noPendingAttest, hInv.emptyQuoteLog,
      (fun req h => by
        cases h
        exact ⟨rfl, rfl⟩),
      by simp⟩
  rw [Machine.runFrom_bind, Machine.closeEval_bind] at hout
  supp_cases hout with ⟨⟨_, st₂⟩, hvf, hout⟩
  have hPost₂ := ideal_advOnly_inv checkEpoch S κ (AttestPostVerifyInv pk hk)
    (fun q _ h => h.onBackdoor q) _
    (queriesSatisfy_advOnly_runForgeSched P κ verifySched s0) hPost₁ hvf
  rw [Machine.runFrom_bind, Machine.closeEval_bind] at hout
  supp_cases hout with ⟨⟨rVer, st₃⟩, hpv, hout⟩
  obtain ⟨hrV, -, -⟩ := mem_support_execMachine_ideal_queryParty_of_pure
    (Finset.notMem_empty 1) rfl hpv
  rw [Machine.runFrom_pure] at hout
  have hbEq := (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hout)).1
  cases hv : st₂.2.verifyOut with
  | none => simp [hbEq, hrV, hv]
  | some ok =>
    have hok : ok ≠ true := fun h => hPost₂.noTrueVerifyOut (h ▸ hv)
    simp [hbEq, hrV, hv, hok]

/-- Exact ideal-world distribution: against `fplatQuoteWith checkEpoch` (`fplatQuote` or
`fplatQuoteNoCounter`) at `C = empty`, every simulator `S` (even computationally unbounded) makes
`forgeAttestEnv` output `false` with probability `1`. -/
public theorem eval_exec_fplatQuoteWith_forgeAttestEnv_eq_pure_false {S0 S1 Msg : Type}
    (checkEpoch : Bool) (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool)
    (chooseHost : ℕ → List (Option Msg) → List Bool → List Bool → S0)
    (S : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR
      (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
      (RoutedNetR AttestOutput (Option Msg)))
    (κ : ℕ) (z : List Bool) :
    (exec (fplatQuoteWith checkEpoch).toProtocol S ∅
        (forgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out chooseHost)
        κ z).eval = PMF.pure false :=
  Game.succProbability_eq_zero_iff.mp <| Game.succProbability_eq_zero_of_support fun b hb => by
    obtain ⟨st₀, st', hP₀, _, hout⟩ := mem_support_execMachine_run_ideal_of_init_pure
      (F := fplatQuoteWith checkEpoch) (A := S) (κ := κ) (C := ∅) rfl hb
    have hInv₀ : AttestPreForgeInv st₀.2 := hP₀ ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩
    dsimp only [forgeAttestEnv] at hout
    rw [Machine.runFrom_bind, Machine.closeEval_bind] at hout
    supp_cases hout with ⟨⟨_, st₁⟩, hkg, hout⟩
    obtain ⟨-, -, hs₁⟩ := mem_support_execMachine_ideal_queryParty_of_pure
      (Finset.notMem_empty 0) rfl hkg
    have hInv₁ : AttestPreForgeInv st₁.2 := by
      rw [hs₁]
      dsimp only [fplatQuoteOnInputWith, AttestSlots.onInput_zero, AttestSlots.onHost]
      split_ifs <;>
        exact ⟨hInv₀.honest, hInv₀.noPendingAttest, hInv₀.emptyQuoteLog, hInv₀.noPendingVerify,
          hInv₀.noVerifyOut⟩
    rw [Machine.runFrom_bind, Machine.closeEval_bind] at hout
    supp_cases hout with ⟨⟨τ, st₂⟩, hsched, hout⟩
    have hInv₂ := ideal_advOnly_inv checkEpoch S κ AttestPreForgeInv
      (fun q _ h => (h.onBackdoor q).1) _
      (queriesSatisfy_advOnly_runHonestSchedTrace Msg (keyGenSched κ)) hInv₁ hsched
    rw [Machine.runFrom_bind, Machine.closeEval_bind] at hout
    supp_cases hout with ⟨⟨rParams, st₃⟩, hpoll, hout⟩
    obtain ⟨hrP, -, hs₃⟩ := mem_support_execMachine_ideal_queryParty_of_pure
      (Finset.notMem_empty 0) rfl hpoll
    have hpure {st} (h : (b, st') ∈ (Machine.closeEval
        ((execMachine (fplatQuoteWith checkEpoch).toProtocol S κ ∅).runFrom
          (pure false) st)).support) : b = false := by
      rw [Machine.runFrom_pure] at h
      exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp h)).1
    rcases rParams with _ | o
    · exact hpure hout
    · cases o with
      | params pk hk =>
        have hpar₃ : st₃.2.params = some (pk, hk) := by
          rw [hs₃]
          rcases hp : st₂.2.params with _ | ⟨pk', hk'⟩
          · simp [AttestSlots.onHost, hp] at hrP
          · simp only [AttestSlots.onInput_zero, AttestSlots.onHost, hp, Option.map_some,
              Option.some.injEq, AttestOutput.params.injEq] at hrP
            rw [hrP.1, hrP.2]
        rw [Machine.closeEval_runFrom_sample_bind] at hout
        supp_cases hout with ⟨⟨_, s0₁⟩, _, hout⟩
        rw [Machine.closeEval_runFrom_sample_bind] at hout
        supp_cases hout with ⟨⟨_, s0₂⟩, _, hout⟩
        rw [Machine.runFrom_bind, Machine.closeEval_bind] at hout
        supp_cases hout with ⟨⟨s0₃, st₄⟩, hat, hout⟩
        have hInv₄ : AttestPreForgeInv st₄.2 ∧ st₄.2.params = some (pk, hk) :=
          ideal_advOnly_inv checkEpoch S κ (fun s => AttestPreForgeInv s ∧ s.params = some (pk, hk))
            (fun q _ ⟨h1, h2⟩ => ⟨(h1.onBackdoor q).1, (h1.onBackdoor q).2 pk hk h2⟩) _
            (queriesSatisfy_advOnly_runForgeSched P κ (attestSched κ) s0₂) ⟨hs₃ ▸ hInv₂, hpar₃⟩ hat
        rw [Machine.closeEval_runFrom_sample_bind] at hout
        supp_cases hout with ⟨⟨rQuote, s0₄⟩, _, hout⟩
        rcases rQuote with _ | o'
        · exact hpure hout
        · cases o' with
          | quote sig =>
            exact ideal_verify_tail_false checkEpoch P (verifySched κ) _ pk hk sig s0₄ S κ
              hInv₄.1 hInv₄.2 hout
          | _ => exact hpure hout
      | _ => exact hpure hout

/-! ### Quantitative advantage identities and UC impossibility -/

/-- Exact distinguishing advantage of `forgeAttestEnv` at `C = empty` equals `P.forgeProb` for
every simulator `S` (even computationally unbounded). -/
public theorem advantage_forgeAttestEnv_eq_forgeProb {S0 S1 Msg : Type}
    (checkEpoch : Bool) (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool)
    (chooseHost : ℕ → List (Option Msg) → List Bool → List Bool → S0)
    (S : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR
      (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
      (RoutedNetR AttestOutput (Option Msg)))
    (κ : ℕ) (z : List Bool) :
    advantage P.toProtocol (fplatQuoteWith checkEpoch).toProtocol (dummyAdversary 2 _ _) S ∅
        (forgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out chooseHost) κ z =
      P.forgeProb κ (keyGenSched κ) (attestSched κ) (verifySched κ)
        (eid κ) (prog κ) (inp κ) (out κ) (chooseHost κ) := by
  rw [advantage, eval_exec_real_forgeAttestEnv,
    eval_exec_fplatQuoteWith_forgeAttestEnv_eq_pure_false, Game.advantage_pure_false,
    PlainAttestProtocol.forgeProb]

-- Quantitative completeness lower bound: for every unbounded simulator `S`, `optForgeAttestEnv`
-- achieves distinguishing advantage at least `P.acceptProb`.
private theorem acceptProb_le_advantage_optForgeAttestEnv {S0 S1 Msg : Type}
    (checkEpoch : Bool) (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool)
    (S : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR
      (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
      (RoutedNetR AttestOutput (Option Msg)))
    (κ : ℕ) (z : List Bool) :
    P.acceptProb κ (keyGenSched κ) (attestSched κ) (verifySched κ)
        (eid κ) (prog κ) (inp κ) (out κ) ≤
      advantage P.toProtocol (fplatQuoteWith checkEpoch).toProtocol (dummyAdversary 2 _ _) S ∅
        (optForgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out) κ z := by
  rw [optForgeAttestEnv, advantage_forgeAttestEnv_eq_forgeProb]
  exact acceptProb_le_forgeProb_optimalHostState P κ (keyGenSched κ) (attestSched κ)
    (verifySched κ) (eid κ) (prog κ) (inp κ) (out κ)

/-- Concrete single-`kappa` statistical impossibility against the dummy adversary for `P.toProtocol`
realizing `fplatQuoteWith checkEpoch` (`fplatQuote` or `fplatQuoteNoCounter`). -/
public theorem not_emulatesDummyWithin_fplatQuoteWith {S0 S1 Msg : Type}
    (checkEpoch : Bool) (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : List AttestRelayDir)
    (eid prog inp out : List Bool)
    (pD q : Polynomial ℕ) (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {tStep : ℕ}
    (hInst : ∀ s, (P.onInput0 κ (.install eid prog) s).IsQueryBounded tStep)
    (hAtt : ∀ s, (P.onInput0 κ (.attest eid inp out) s).IsQueryBounded tStep)
    (hPollQ : ∀ s, (P.onInput0 κ .pollQuote s).IsQueryBounded tStep)
    (hS0 : .toVerifier ∈ attestSched ++ verifySched → ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : .toHost ∈ attestSched ++ verifySched → ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep)
    (hq : 2 * keyGenSched.length + 4 + 3 * tStep +
      (attestSched.length + verifySched.length) * (tStep + 1) ≤ q.eval κ)
    (hgap : err q κ < P.acceptProb κ keyGenSched attestSched verifySched eid prog inp out) :
    ¬ EmulatesDummyWithin P.toProtocol (fplatQuoteWith checkEpoch).toProtocol pD err := by
  rintro ⟨S, _, hadv⟩
  let Z : Environment 2 AttestInput AttestOutput
      (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
      (RoutedNetR AttestOutput (Option Msg)) :=
    fun κ' z =>
      if κ' = κ then
        optForgeAttestEnv P (fun _ => keyGenSched) (fun _ => attestSched) (fun _ => verifySched)
          (fun _ => eid) (fun _ => prog) (fun _ => inp) (fun _ => out) κ' z
      else pure false
  have hZ : Z.PolyBounded q := fun κ' z' => by
    by_cases hκ : κ' = κ
    · subst hκ
      simpa only [Z, optForgeAttestEnv, ↓reduceIte] using
        (isQueryBounded_forgeAttestEnv P (fun _ => keyGenSched) (fun _ => attestSched)
          (fun _ => verifySched) (fun _ => eid) (fun _ => prog) (fun _ => inp) (fun _ => out)
          _ κ' z' hInst hAtt hPollQ hS0 hR0).mono hq
    · simp only [Z, hκ, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  have hle := hadv ∅ Z q hZ κ []
  dsimp only [Z] at hle
  simp only [advantage, exec, ↓reduceIte] at hle
  have hacc := acceptProb_le_advantage_optForgeAttestEnv checkEpoch P
    (fun _ => keyGenSched) (fun _ => attestSched) (fun _ => verifySched)
    (fun _ => eid) (fun _ => prog) (fun _ => inp) (fun _ => out) S κ []
  exact not_lt_of_ge (hacc.trans hle) hgap

/-- Concrete single-`kappa` statistical UC impossibility (`RealizesWithin`) for `P.toProtocol`
realizing `fplatQuoteWith checkEpoch`. -/
public theorem not_realizesWithin_fplatQuoteWith {S0 S1 Msg : Type}
    (checkEpoch : Bool) (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : List AttestRelayDir)
    (eid prog inp out : List Bool)
    (g q : Polynomial ℕ) (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {tStep : ℕ}
    (hInst : ∀ s, (P.onInput0 κ (.install eid prog) s).IsQueryBounded tStep)
    (hAtt : ∀ s, (P.onInput0 κ (.attest eid inp out) s).IsQueryBounded tStep)
    (hPollQ : ∀ s, (P.onInput0 κ .pollQuote s).IsQueryBounded tStep)
    (hS0 : .toVerifier ∈ attestSched ++ verifySched → ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : .toHost ∈ attestSched ++ verifySched → ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep)
    (hq : 2 * keyGenSched.length + 4 + 3 * tStep +
      (attestSched.length + verifySched.length) * (tStep + 1) ≤ q.eval κ)
    (hgap : err 1 q κ < P.acceptProb κ keyGenSched attestSched verifySched eid prog inp out) :
    ¬ RealizesWithin P.toProtocol (fplatQuoteWith checkEpoch) g err :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fplatQuoteWith checkEpoch P keyGenSched attestSched verifySched
      eid prog inp out pD q (err 1) κ hInst hAtt hPollQ hS0 hR0 hq hgap hd

/-- Threshold-gated `optForgeAttestEnv` satisfies `Environment.PolyBounded (pB * (pStep + 1))`
whenever platform handler and schedule-length bounds hold for all `kappa >= kappa0`. -/
public theorem polyBounded_threshold_optForgeAttestEnv {S0 S1 Msg : Type}
    (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool) (pStep pB : Polynomial ℕ) (κ₀ : ℕ)
    (hκ₀ : ∀ κ, κ₀ ≤ κ →
      (∀ s, (P.onInput0 κ (.install (eid κ) (prog κ)) s).IsQueryBounded (pStep.eval κ)) ∧
      (∀ s, (P.onInput0 κ (.attest (eid κ) (inp κ) (out κ)) s).IsQueryBounded (pStep.eval κ)) ∧
      (∀ s, (P.onInput0 κ .pollQuote s).IsQueryBounded (pStep.eval κ)) ∧
      (.toVerifier ∈ attestSched κ ++ verifySched κ →
        ∀ s, (P.send0 κ s).IsQueryBounded (pStep.eval κ)) ∧
      (.toHost ∈ attestSched κ ++ verifySched κ →
        ∀ m s, (P.recv0 κ m s).IsQueryBounded (pStep.eval κ)) ∧
      2 * (keyGenSched κ).length + (attestSched κ).length + (verifySched κ).length + 4 ≤
        pB.eval κ) :
    Environment.PolyBounded
      (fun κ z => if κ₀ ≤ κ then
        optForgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out κ z
      else pure false) (pB * (pStep + 1)) := fun κ z => by
  by_cases hκ : κ₀ ≤ κ
  · obtain ⟨hI, hA, hP, hS, hR, hB⟩ := hκ₀ κ hκ
    simp only [optForgeAttestEnv, hκ, ↓reduceIte]
    refine (isQueryBounded_forgeAttestEnv P keyGenSched attestSched verifySched
      eid prog inp out _ κ z hI hA hP hS hR).mono ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one]
    have hmul : (2 * (keyGenSched κ).length + (attestSched κ).length +
        (verifySched κ).length + 4) * (pStep.eval κ + 1) ≤
        pB.eval κ * (pStep.eval κ + 1) := Nat.mul_le_mul_right _ hB
    nlinarith
  · simp only [hκ, ↓reduceIte]
    exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)

/-- Sharp asymptotic statistical UC impossibility (`Realizes`) against `fplatQuoteWith checkEpoch`
(`fplatQuote` or `fplatQuoteNoCounter`): no plain-model unauthenticated-network protocol with
eventually polynomial-call platform operations and schedule lengths whose honest attestation
completeness is non-negligible (`not Negligible`) statistically UC-realizes
`fplatQuoteWith checkEpoch`. -/
public theorem not_realizes_fplatQuoteWith {S0 S1 Msg : Type}
    (checkEpoch : Bool) (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool)
    (pStep pB : Polynomial ℕ)
    (hInst : ∀ᶠ κ in Filter.atTop,
      ∀ s, (P.onInput0 κ (.install (eid κ) (prog κ)) s).IsQueryBounded (pStep.eval κ))
    (hAtt : ∀ᶠ κ in Filter.atTop,
      ∀ s, (P.onInput0 κ (.attest (eid κ) (inp κ) (out κ)) s).IsQueryBounded (pStep.eval κ))
    (hPollQ : ∀ᶠ κ in Filter.atTop,
      ∀ s, (P.onInput0 κ .pollQuote s).IsQueryBounded (pStep.eval κ))
    (hS0 : ∀ᶠ κ in Filter.atTop, .toVerifier ∈ attestSched κ ++ verifySched κ →
      ∀ s, (P.send0 κ s).IsQueryBounded (pStep.eval κ))
    (hR0 : ∀ᶠ κ in Filter.atTop, .toHost ∈ attestSched κ ++ verifySched κ →
      ∀ m s, (P.recv0 κ m s).IsQueryBounded (pStep.eval κ))
    (hpB : ∀ᶠ κ in Filter.atTop,
      2 * (keyGenSched κ).length + (attestSched κ).length + (verifySched κ).length + 4 ≤
        pB.eval κ)
    (hacc : ¬ Negligible fun κ =>
      P.acceptProb κ (keyGenSched κ) (attestSched κ) (verifySched κ)
        (eid κ) (prog κ) (inp κ) (out κ)) :
    ¬ Realizes P.toProtocol (fplatQuoteWith checkEpoch) := by
  intro hreal
  obtain ⟨κ₀, hκ₀⟩ := Filter.eventually_atTop.mp
    (hInst.and (hAtt.and (hPollQ.and (hS0.and (hR0.and hpB)))))
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν, hadv⟩ := hsim (pB * (pStep + 1))
  have hZ := polyBounded_threshold_optForgeAttestEnv P keyGenSched attestSched verifySched
    eid prog inp out pStep pB κ₀ hκ₀
  refine hacc (negligible_of_eventually_le hν (Filter.eventually_atTop.mpr ⟨κ₀, fun κ hκ => ?_⟩))
  have hle := hadv ∅ _ hZ κ []
  simp only [advantage, exec, hκ, ↓reduceIte] at hle
  exact (acceptProb_le_advantage_optForgeAttestEnv checkEpoch P
    keyGenSched attestSched verifySched eid prog inp out S κ []).trans hle

/-! ### Concrete witness protocols and closed non-vacuous examples -/

private def plainDirectAttestProtocol :
    PlainAttestProtocol (Bool × Option QuoteClaim) (Option Bool) Unit where
  init0 _ := pure (false, none)
  init1 _ := pure none
  onInput0 _ x s :=
    match x with
    | .keyGen => pure (none, (true, s.2))
    | .pollParams => pure (if s.1 then some (.params [] []) else none, s)
    | .attest eid inp out =>
      pure (none, (s.1, some { eid := eid, prog := [], inp := inp, out := out }))
    | .pollQuote => pure (s.2.map fun _ => .quote [], s)
    | _ => pure (none, s)
  onInput1 _ x s :=
    match x with
    | .verify _ _ _ _ => pure (none, some true)
    | .pollVerify => pure (s.map .verified, none)
    | _ => pure (none, s)
  send0 _ s := pure (none, s)
  recv0 _ _ s := pure s
  send1 _ s := pure (none, s)
  recv1 _ _ s := pure s

private noncomputable def halfAttestProtocol :
    PlainAttestProtocol (Bool × Option QuoteClaim) (Option Bool) Unit where
  init0 _ := pure (false, none)
  init1 _ := pure none
  onInput0 _ x s :=
    match x with
    | .keyGen => pure (none, (true, s.2))
    | .pollParams => pure (if s.1 then some (.params [] []) else none, s)
    | .attest eid inp out =>
      pure (none, (s.1, some { eid := eid, prog := [], inp := inp, out := out }))
    | .pollQuote => do
      let b ← ProbComp.uniform Bool
      pure (if b then s.2.map fun _ => .quote [] else none, s)
    | _ => pure (none, s)
  onInput1 _ x s :=
    match x with
    | .verify _ _ _ _ => pure (none, some true)
    | .pollVerify => pure (s.map .verified, none)
    | _ => pure (none, s)
  send0 _ s := pure (none, s)
  recv0 _ _ s := pure s
  send1 _ s := pure (none, s)
  recv1 _ _ s := pure s

private def rejectAttestProtocol :
    PlainAttestProtocol Unit Unit Unit where
  init0 _ := pure ()
  init1 _ := pure ()
  onInput0 _ _ s := pure (none, s)
  onInput1 _ _ s := pure (none, s)
  send0 _ s := pure (none, s)
  recv0 _ _ s := pure s
  send1 _ s := pure (none, s)
  recv1 _ _ s := pure s

private noncomputable def handshakeAttestProtocol :
    PlainAttestProtocol (Option Bool × Bool) (Option Bool × Bool) (Bool × Bool) where
  init0 _ := pure (none, false)
  init1 _ := pure (none, false)
  onInput0 _ x s :=
    match x with
    | .keyGen => pure (none, (s.1, false))
    | .pollParams => pure (s.1.map fun k => .params [k] [], s)
    | .attest _ _ _ => pure (none, (s.1, true))
    | .pollQuote => pure (if s.2 then s.1.map fun k => .quote [k] else none, s)
    | _ => pure (none, s)
  onInput1 _ x s :=
    match x with
    | .verify pk _ _ q => pure (none, (s.1, decide (pk = q && s.1.map (fun k => [k]) = some pk)))
    | .pollVerify => pure (some (.verified s.2), s)
    | _ => pure (none, s)
  send0 _ s :=
    match s.1 with
    | none => do
      let k ← ProbComp.uniform Bool
      pure (some (false, k), (some k, s.2))
    | some k => pure (some (true, k), s)
  recv0 _ _ s := pure s
  send1 _ s := pure (s.1.map fun k => (false, k), s)
  recv1 _ m s :=
    match m.1 with
    | false => pure (some m.2, s.2)
    | true => pure (s.1, s.2)

private theorem halfAttestProtocol_acceptProb (κ : ℕ) :
    halfAttestProtocol.acceptProb κ [] [] [] [] [] [] [] = (1 / 2 : ℝ≥0) := by
  have h : halfAttestProtocol.acceptGame κ [] [] [] [] [] [] [] =
      (ProbComp.uniform Bool).eval := by
    rw [PlainAttestProtocol.acceptGame]
    simp only [keyGenPrefixComp, attestTailComp, halfAttestProtocol, runDirectSchedTrace,
      pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, ↓reduceIte]
    refine (congrArg (PMF.bind _) (funext fun b => ?_)).trans (PMF.bind_pure _)
    cases b <;> simp
  rw [PlainAttestProtocol.acceptProb, h]
  simp only [Game.succProbability, ProbComp.eval_uniform, PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

-- Closed asymptotic impossibility witness on non-interactive `plainDirectAttestProtocol`
-- (exercises vacuous empty-schedule `send0`/`recv0` bounds and sharp `not_negligible_const`).
private example : ¬ Realizes plainDirectAttestProtocol.toProtocol fplatQuote :=
  not_realizes_fplatQuoteWith true plainDirectAttestProtocol
    (fun _ => []) (fun _ => []) (fun _ => [])
    (fun _ => []) (fun _ => []) (fun _ => []) (fun _ => [])
    (0 : Polynomial ℕ) (4 : Polynomial ℕ)
    (Filter.Eventually.of_forall fun _ _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (Filter.Eventually.of_forall fun _ _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (Filter.Eventually.of_forall fun _ _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (Filter.Eventually.of_forall fun _ h => nomatch h)
    (Filter.Eventually.of_forall fun _ h => nomatch h)
    (Filter.Eventually.of_forall fun _ => by simp)
    (by
      have heq : (fun κ => plainDirectAttestProtocol.acceptProb κ [] [] [] [] [] [] []) =
          fun _ => (1 : ℝ≥0) := funext fun κ => by
        have h : plainDirectAttestProtocol.acceptGame κ [] [] [] [] [] [] [] = PMF.pure true := by
          rw [PlainAttestProtocol.acceptGame]
          simp [keyGenPrefixComp, attestTailComp, plainDirectAttestProtocol, runDirectSchedTrace]
        rw [PlainAttestProtocol.acceptProb, h]
        exact Game.succProbability_pure_true
      rw [heq]
      exact not_negligible_const one_ne_zero)

-- Closed fractional witness (`0 < 1/2 < 1`, refuting `EmulatesDummyWithin` at error `1/4`).
private example :
    0 < halfAttestProtocol.acceptProb 0 [] [] [] [] [] [] [] ∧
      halfAttestProtocol.acceptProb 0 [] [] [] [] [] [] [] < 1 ∧
      ¬ EmulatesDummyWithin halfAttestProtocol.toProtocol fplatQuote.toProtocol 0
          (fun _ _ => (1 / 4 : ℝ≥0)) :=
  ⟨by norm_num [halfAttestProtocol_acceptProb],
   by norm_num [halfAttestProtocol_acceptProb],
   not_emulatesDummyWithin_fplatQuoteWith true halfAttestProtocol [] [] [] [] [] [] []
     0 (7 : Polynomial ℕ) (fun _ _ => (1 / 4 : ℝ≥0)) 0
     (fun _ => OracleComp.IsCostBounded.pure _ 1)
     (fun _ => OracleComp.IsCostBounded.pure _ 1)
     (fun _ => (ProbComp.isQueryBounded_uniform Bool).bind fun _ =>
       OracleComp.IsCostBounded.pure _ 0)
     (fun h => nomatch h) (fun h => nomatch h)
     (by simp) (by norm_num [halfAttestProtocol_acceptProb])⟩

-- Closed zero-baseline witness (`acceptProb = 0`, matching `fplatQuote`'s exact `0` baseline).
private example : rejectAttestProtocol.acceptProb 0 [] [] [] [] [] [] [] = 0 := by
  have h : rejectAttestProtocol.acceptGame 0 [] [] [] [] [] [] [] = PMF.pure false := by
    rw [PlainAttestProtocol.acceptGame]
    simp [keyGenPrefixComp, attestTailComp, rejectAttestProtocol, runDirectSchedTrace]
  rw [PlainAttestProtocol.acceptProb, h]
  exact Game.succProbability_pure_false

-- Closed interactive 3-phase handshake witness (`acceptProb = 1` across `keyGenSched`,
-- `attestSched`, and `verifySched`, refuting `Realizes` against `fplatQuote`).
private example : ¬ Realizes handshakeAttestProtocol.toProtocol fplatQuote :=
  not_realizes_fplatQuoteWith true handshakeAttestProtocol
    (fun _ => [.toVerifier, .toHost]) (fun _ => [.toVerifier]) (fun _ => [.toVerifier])
    (fun _ => []) (fun _ => []) (fun _ => []) (fun _ => [])
    (1 : Polynomial ℕ) (10 : Polynomial ℕ)
    (Filter.Eventually.of_forall fun _ _ => by
      rw [Polynomial.eval_one]
      exact OracleComp.IsCostBounded.pure _ 1)
    (Filter.Eventually.of_forall fun _ _ => by
      rw [Polynomial.eval_one]
      exact OracleComp.IsCostBounded.pure _ 1)
    (Filter.Eventually.of_forall fun _ _ => by
      rw [Polynomial.eval_one]
      exact OracleComp.IsCostBounded.pure _ 1)
    (Filter.Eventually.of_forall fun _ _ s => by
      rw [Polynomial.eval_one]
      rcases s with ⟨_ | k, b⟩
      · exact (ProbComp.isQueryBounded_uniform Bool).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0
      · exact OracleComp.IsCostBounded.pure _ 1)
    (Filter.Eventually.of_forall fun _ h => by simp at h)
    (Filter.Eventually.of_forall fun _ => by simp)
    (by
      have heq : (fun κ => handshakeAttestProtocol.acceptProb κ
          [.toVerifier, .toHost] [.toVerifier] [.toVerifier] [] [] [] []) =
          fun _ => (1 : ℝ≥0) := funext fun κ => by
        have h : handshakeAttestProtocol.acceptGame κ
            [.toVerifier, .toHost] [.toVerifier] [.toVerifier] [] [] [] [] = PMF.pure true := by
          rw [PlainAttestProtocol.acceptGame]
          simp only [keyGenPrefixComp, attestTailComp, handshakeAttestProtocol,
            runDirectSchedTrace, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.bind_bind, PMF.pure_bind]
          refine (congrArg (PMF.bind _) (funext fun k => ?_)).trans (PMF.bind_const _ _)
          simp
        rw [PlainAttestProtocol.acceptProb, h]
        exact Game.succProbability_pure_true
      rw [heq]
      exact not_negligible_const one_ne_zero)

end Cslib.Crypto.Protocols.UC.Attestation
