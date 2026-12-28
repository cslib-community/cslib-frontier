/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfHCom2OT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.SimPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen

/-!
# Uniform Circuit-Family `n`-Party Malicious GMW over Bit OT Alone

Composes the uniform circuit-family `fAuthGMWWord`-hybrid protocol
`Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyHybrid` with
`Cslib.Crypto.Protocols.UC.authGMWWordProtocolOfBitOT` at the circuit-family capacity
`Cslib.Crypto.Protocols.UC.gmwCircuitFamilyCap`. The result realizes
`Cslib.Crypto.Protocols.UC.fsfeCircuitFamily` using local ideal 1-out-of-2 bit OT `fot Bool` as its
only ideal subroutine: no ideal `fAuthGMWWord`, `fMultiHComWord`, `fHComMulWord`, `fMulOTWord`, or
`fHCom2Word` remains.

Every strict-PPT and emulation result holds uniformly for a polynomial-time computable Boolean
circuit family `C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)` (from unary `κ`
to `Boolean.encCode`, with unary-to-unary polynomial-time input width `wIn`), so the circuit, its
input and output widths, and the number of subroutine calls may all grow with `κ`. The
unary-to-unary capacity premise of `authGMWWordProtocolOfBitOT_isPPT` and
`authGMWWordSimOfBitOT_isPPT` is discharged directly by
`computableInPolyTime_gmwCircuitFamilyCap_unary`, with no extra hypothesis on `wOut` or
`gmwCircuitFamilyCap`.

## Statistical error and call budgets

As in `AuthGMWWordOfBitOT`, replacing the `2 * pairCount n` pairwise `fHCom2Word` sessions adds the
call-independent error `authGMWBitOTComErr n κ`, while the string-OT step is simulated without
call-dependent error whenever `Cset` is downward closed
(`∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset`). Composition with the exact outer hybrid preserves
`Cset`, so the same dichotomy governs the pointwise bounds and the uncapped profiles:

* If `Cset` is downward closed, the error is
  `authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n wIn wOut C) κ` with no bound on calls.
* Otherwise the error `maliciousGMWCircuitFamilyOfBitOTErr n wIn wOut C κ q` depends on the number
  `q` of calls of `absorbAdversary Cset A Z κ z`. Absorbing the outer hybrid, whose activations make
  at most `gmwCircuitFamilyCap n wIn wOut C κ + n * (wOut κ + 1)` calls, turns `q` into the reused
  `maliciousGMWCircuitFamilyOfHCom2OTCalls n wIn wOut C κ q`, which `authGMWOfBitOTErr` then expands
  through `authGMWBitOTSlotSimBudget n κ`.

Concrete emulation is therefore indexed by `q : ℕ` (reusing `maliciousGMWCircuitFamilyCallTarget`)
rather than by `Computational.RuntimeBudget`, which does not bound the calls of an untruncated
execution (`#10521`).

## Execution caps and removal of the call bound

`maliciousGMWCircuitFamilyOfBitOTExecCutSource` restricts environments solely by
`HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z`, dropping the `z`-uniform
`Environment.PolyBounded` clause of `maliciousGMWCircuitFamilyOfBitOTSource` for every corruption
set (including sets that are not downward closed). Its tester is therefore independent of the
adversary, corruption set, circuit family, protocol, and simulator.

Although `WordInterface.requestCost` does not charge private coins, combining `HasPolyRequestCost`
with strict PPT of `Z`, `A` (plus `AdversaryRequestCostBounded`), and the auxiliary-input sampler
`draw` still yields `Computational.Close`: absorbing `A` into `Z` preserves both strict PPT and
`HasPolyRequestCost`, so reachable replies in both the real execution and the
`fAuthGMWWord`-hybrid execution (which matches the ideal `fsfeCircuitFamily` execution by
`eval_exec_maliciousGMWCircuitFamily_compSim_eq` and is globally reply-bounded by
`maliciousGMWCircuitFamilyProtocol_isReplyBounded`) fit in a polynomial schedule `rc κ` on the
support of `draw κ`. Clamping replies at `rc κ` and extracting a `2 * (budget κ).env.steps`-call
equivalent environment via `Computational.exists_polyRuntimeSchedule` and
`Computational.exists_queryBounded_equiv_of_withinEnvControlTime` reduces closeness to
`advantage_maliciousGMWCircuitFamilyOfBitOT_dummy_le`. Consequently, when `Cset` is not downward
closed, `maliciousGMWCircuitFamilyOfBitOTExecCutSource` and
`maliciousGMWCircuitFamilyOfBitOTSource` are incomparable: the former accepts strict-PPT
environments whose call count grows with `z.length`, while the latter accepts reply-feedback
environments with polynomially many calls.

On the real and ideal output laws (`isPPT_real_exec_maliciousGMWCircuitFamilyOfBitOT_of_cost` and
`isPPT_ideal_exec_maliciousGMWCircuitFamilyOfBitOT_of_cost`) and the real-side execution cap
(`execCap_maliciousGMWCircuitFamilyProtocolOfBitOT_of_cost`), only strict PPT and
`AdversaryRequestCostBounded` are required of `A` (neither `SteadyAdversaryAdmissible` nor a call
bound is needed); the ideal output law absorbs `A` into `Z` via `exec_compSim`, matching
`AuthGMWWordOfBitOTExecCut`. Ideal-side `Computational.ExecCap` reuses
`execCap_fsfeCircuitFamily_of_cost` directly.

## Model boundary

Every result is an intermediate step toward `#1212` (supporting `#5285` and `#10521`), neither
unrestricted `Computational.Realizes` nor `Computational.BoundedEmulation`, in this library's
constant-party, single-session, static-corruption, pull-based, uniform strict-PPT word-port UC
model, with no computational hardness assumption. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

* **Synchronous barriers and implicit broadcast (`#1212`):** the `_of_syncBarrier` suffix marks the
  stand-ins inherited from `authGMWHybridWord` (monolithic `AuthGMWNetQ.finalizeWire` and
  `Finset.Nonempty`-gated `AuthGMWNetQ.abort`, direct corruption-set branching, implicit relay of
  the input owner's `mpGMWPairLinIn` check, and the shared write-once transcript
  `AuthGMWHybridState.pub`) and from `multiHComHybridWord` (implicit non-equivocating authenticated
  broadcast via `MultiHComHybridWordState.pub`, not an explicit broadcast subroutine, and
  unconditional synchronous abort via `MultiHComNetQ.abort` /
  `MultiHComHybridWordState.setAbortAll`, even when `Cset = ∅`).
* **Local hybrid functionality and inline channels (`#1212`):** the only ideal subroutine is local
  (non-global) `fot Bool`, in nested dynamic-SID sessions beneath each unordered pair
  `(pair0 e, pair1 e)`. Both directions occur: `pair0 e → pair1 e`, and `pair1 e → pair0 e` through
  the party-swapped `(fot Bool).embedPair 1 0 _` in `hCom2BitOTWordProtocol` (no OT reversal). The
  authenticated point-to-point channels of `hComHybrid0Word` and `stringOTHybrid` and the
  authenticated proof announcement of `comAndHybridWord` are modeled inline, and challenge
  deliveries accept adversary-supplied bit lists.
* **Party count and uniformity (`#1212`, `#5285`):** `n` is a fixed constant, not a function of `κ`.
  Ports, profiles, strict-PPT certificates, and emulation theorems require `[NeZero n]` (needed for
  a total `WordPort` over `Fin n × _`). Pointwise advantage bounds and
  `negligible_maliciousGMWCircuitFamilyOfBitOTErr` hold for every `n : ℕ` (including `n = 0`) and
  arbitrary (possibly non-uniform) circuit families.
* **Adversaries (`#5293`):** the source profiles require `SteadyAdversaryAdmissible` so that
  `compSim` with `maliciousGMWCircuitFamilySimOfBitOT` is certified strict PPT; `dummyAdversary` is
  eligible. Pointwise bounds hold for all (possibly unbounded) adversaries, and the real-side cap
  and both closed output laws require only strict PPT and `AdversaryRequestCostBounded`.
* **Environments and auxiliary input (`#10521`):** `HasPolyRequestCost` bounds total
  `WordInterface.requestCost` over all reply sequences, not only reachable ones, and so excludes
  some strict-PPT environments. `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice, while the pointwise bounds hold for every
  auxiliary word `z`.
* **Noncomputable definitions:** the port, protocol, simulator, error function, and profiles are
  `noncomputable`, inheriting from `AuthGMWWordOfBitOT` and `ℝ≥0`, while every strict-PPT
  certificate provides explicit polynomial-time Turing machines and codecs.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfBitOTRealNetPort`: routed real-world network
  word port.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyProtocolOfBitOT`: the composed protocol over
  local ideal `fot Bool` alone.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySimOfBitOT`: the composed straight-line
  simulator, chosen from `(n, wIn, wOut, C)` alone before the corruption set, environment, and
  auxiliary-input sampler.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfBitOTErr`: call-indexed statistical error,
  reusing `maliciousGMWCircuitFamilyOfHCom2OTCalls`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfBitOTSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfBitOTCallSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfBitOTExecCutSource`: asymptotic,
  call-indexed, and request-cost-bounded execution-cut source profiles (reusing
  `maliciousGMWCircuitFamilyTarget`, `maliciousGMWCircuitFamilyCallTarget`, and
  `maliciousGMWCircuitFamilyExecCutTarget` as targets).

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfBitOTSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyProtocolOfBitOT_isPPT`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySimOfBitOT_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMWCircuitFamilySimOfBitOT`: dummy eligibility
  and uniform strict PPT of the protocol, simulator, and composition with steady adversaries.
* `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWCircuitFamilyOfBitOT_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWCircuitFamilyOfBitOT_dummy_le_of_exact`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWCircuitFamilyOfBitOT_compSim_le`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWCircuitFamilyOfBitOT_compSim_le_of_exact`,
  `Cslib.Crypto.Protocols.UC.negligible_maliciousGMWCircuitFamilyOfBitOTErr`: pointwise advantage
  bounds and negligibility (all `n : ℕ`, including `n = 0`).
* `UC.maliciousGMWCircuitFamilyOfBitOT_dummy_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfBitOT_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfBitOT_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfBitOT_dummy_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfBitOT_witness_of_syncBarrier`,
  `UC.maliciousGMWCircuitFamilyOfBitOT_emulatesOn_admissible_of_syncBarrier`: call-indexed concrete
  and asymptotic emulation of `fsfeCircuitFamily`.
* `Cslib.Crypto.Protocols.UC.execCap_maliciousGMWCircuitFamilyProtocolOfBitOT_of_cost`,
  `UC.maliciousGMWCircuitFamilyOfBitOT_execCut_dummy_witness_of_syncBarrier`,
  `UC.maliciousGMWCircuitFamilyOfBitOT_execCut_admissible_witness_of_syncBarrier`,
  `UC.maliciousGMWCircuitFamilyOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_maliciousGMWCircuitFamilyOfBitOT_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_maliciousGMWCircuitFamilyOfBitOT_of_cost`: real-side
  execution cap, emulation into the `Computational.Profile.execCut` target without a call bound,
  and minimal-hypothesis strict-PPT output laws of both untruncated executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC composition
  and emulation framework context.
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]: multi-party Boolean-circuit
  evaluation background.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (semi-honest multi-party Boolean-circuit evaluation background) and Sections
  7.5.3–7.5.4 (malicious security via the GMW zero-knowledge compiler; this construction instead
  uses committed authenticated shares).
* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, composed protocol, simulator, error bound, and UC profiles -/

/-- Routed real-world network word port of `maliciousGMWCircuitFamilyProtocolOfBitOT`, pairing
`sfeFamilyPartyPort n` with the outer `Unit` hybrid channel and `authGMWOfBitOTRealNetPort n`. -/
noncomputable abbrev maliciousGMWCircuitFamilyOfBitOTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n)) :=
  WordPort.sum (sfeFamilyPartyPort n)
    (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfBitOTRealNetPort n))

/-- Library construction (no cited definition): uniform circuit-family `n`-party malicious GMW
protocol whose only ideal subroutine is local pairwise `fot Bool`, composing
`maliciousGMWCircuitFamilyHybrid n wIn wOut C` with
`authGMWWordProtocolOfBitOT n (gmwCircuitFamilyCap n wIn wOut C)`. Inherits the
synchronous-barrier and implicit-broadcast stand-ins of `authGMWHybridWord` and
`multiHComHybridWord` (`#1212`). -/
@[expose] noncomputable def maliciousGMWCircuitFamilyProtocolOfBitOT (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) :=
  compose (maliciousGMWCircuitFamilyHybrid n wIn wOut C)
    (authGMWWordProtocolOfBitOT n (gmwCircuitFamilyCap n wIn wOut C))

/-- Library construction (no cited definition): straight-line dummy-adversary simulator for
`maliciousGMWCircuitFamilyProtocolOfBitOT` against `fsfeCircuitFamily`, layering
`maliciousGMWCircuitFamilySim` over `hybridSim` of `authGMWWordSimOfBitOT` at capacity
`gmwCircuitFamilyCap n wIn wOut C`. -/
@[expose] noncomputable def maliciousGMWCircuitFamilySimOfBitOT (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    Adversary n
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n))
      (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n) :=
  compSim (maliciousGMWCircuitFamilySim n wIn wOut C)
    (hybridSim (authGMWWordSimOfBitOT n (gmwCircuitFamilyCap n wIn wOut C)))

/-- Statistical error of `maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C` against
`fsfeCircuitFamily n wIn wOut C` when `q` calls enter the composition: the outer hybrid is exact, so
only `authGMWOfBitOTErr` at capacity `gmwCircuitFamilyCap n wIn wOut C` and absorbed call count
`maliciousGMWCircuitFamilyOfHCom2OTCalls n wIn wOut C κ q` remains. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfBitOTErr (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) (κ q : ℕ) : ℝ≥0 :=
  authGMWOfBitOTErr n (gmwCircuitFamilyCap n wIn wOut C) κ
    (maliciousGMWCircuitFamilyOfHCom2OTCalls n wIn wOut C κ q)

/-- Library construction (no cited definition): asymptotic source profile of
`maliciousGMWCircuitFamilyProtocolOfBitOT` over control port `ctl`. Adversaries are
`SteadyAdversaryAdmissible` (`#5293`). Environments are unrestricted beyond strict PPT when `Cset`
is downward closed, and otherwise require a polynomial call bound on `absorbAdversary Cset A Z`
(`#10521`). -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfBitOTSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR where
  network := maliciousGMWCircuitFamilyOfBitOTRealNetPort n
  adversary := SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyOfBitOTRealNetPort n) ctl
  tester A Cset Z := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∃ pZ, (absorbAdversary Cset A Z).PolyBounded pZ

/-- `maliciousGMWCircuitFamilyOfBitOTSource n ctl` indexed by the call count `q : ℕ` of
`absorbAdversary Cset A Z` when `Cset` is not downward closed. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfBitOTCallSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR ℕ where
  adversary := (maliciousGMWCircuitFamilyOfBitOTSource n ctl).Eligible ctl
  tester κ q A Cset Z draw := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∀ z ∈ (draw κ).eval.support, OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

/-- Library construction (no cited definition): hardened source profile for the
`Computational.Profile.execCut` target `maliciousGMWCircuitFamilyExecCutTarget` (`#10521`). Retains
the network port and `SteadyAdversaryAdmissible` adversary class (`#5293`) of
`maliciousGMWCircuitFamilyOfBitOTSource n ctl`, and requires only
`HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z` of the environment, with no
`Environment.PolyBounded` call bound for any corruption set. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfBitOTExecCutSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR :=
  { maliciousGMWCircuitFamilyOfBitOTSource n ctl with
    tester := fun _ _ Z => HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z }

/-- `dummyAdversary` is eligible in `maliciousGMWCircuitFamilyOfBitOTSource` (and hence in
`maliciousGMWCircuitFamilyOfBitOTExecCutSource`) over
`maliciousGMWCircuitFamilyOfBitOTRealNetPort n`. -/
theorem maliciousGMWCircuitFamilyOfBitOTSource_eligible_dummy (n : ℕ) [NeZero n] :
    (maliciousGMWCircuitFamilyOfBitOTSource n
      (maliciousGMWCircuitFamilyOfBitOTRealNetPort n)).Eligible
      (maliciousGMWCircuitFamilyOfBitOTRealNetPort n) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-! ### Uniform strict PPT for the composed protocol and simulators -/

/-- `maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C` is uniform strict PPT for every fixed
`n ≥ 1`, unary polynomial-time `wIn`, and polynomial-time computable circuit family `C`. -/
theorem maliciousGMWCircuitFamilyProtocolOfBitOT_isPPT (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C).IsPPT (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfBitOTRealNetPort n)) :=
  maliciousGMWCircuitFamilyHybrid_isPPT_compose n C hwIn hC
    (authGMWWordProtocolOfBitOT_isPPT n (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC))

/-- `maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C` is uniform strict PPT over
`sfeFamilyIdealNetPort n` and `maliciousGMWCircuitFamilyOfBitOTRealNetPort n`. -/
theorem maliciousGMWCircuitFamilySimOfBitOT_isPPT (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C).IsPPT
      (sfeFamilyIdealNetPort n) (maliciousGMWCircuitFamilyOfBitOTRealNetPort n) :=
  have hcap := computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC
  isPPT_compSim_maliciousGMWCircuitFamilySim n C hwIn hC _
    ((authGMWWordSimOfBitOT_isPPT n hcap).hybridSim (sfeFamilyPartyPort n)
      (WordPort.ofDecoder Decoder.unit Decoder.unit))

/-- Every `SteadyAdversaryAdmissible` real-world adversary `A` compiles to the uniform strict-PPT
simulator `compSim (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) A` over
`sfeFamilyIdealNetPort n`. -/
theorem isPPT_compSim_maliciousGMWCircuitFamilySimOfBitOT (n : ℕ) [NeZero n]
    {wIn wOut : ℕ → ℕ} (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR}
    (hA : SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyOfBitOTRealNetPort n) ctl A) :
    (compSim (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) A).IsPPT
      (sfeFamilyIdealNetPort n) ctl :=
  hA.isPPT_compSim (maliciousGMWCircuitFamilySimOfBitOT_isPPT n C hwIn hC)

/-! ### Statistical advantage bounds and negligibility -/

private theorem advantage_dummy_eq_absorbHybrid (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n)))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol
        (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) Cset Z κ z =
      advantage (authGMWWordProtocolOfBitOT n (gmwCircuitFamilyCap n wIn wOut C))
        (fAuthGMWWord n (gmwCircuitFamilyCap n wIn wOut C)).toProtocol
        (dummyAdversary n _ _)
        (compSim (authGMWWordSimOfBitOT n (gmwCircuitFamilyCap n wIn wOut C))
          (dummyAdversary n _ _))
        Cset (absorbHybrid Cset (maliciousGMWCircuitFamilyHybrid n wIn wOut C) Z) κ z := by
  rw [advantage_compSim_dummy, ← advantage_compose, advantage, advantage,
    maliciousGMWCircuitFamilySimOfBitOT, ← eval_exec_maliciousGMWCircuitFamily_compSim_eq]
  rfl

/-- Intermediate `#1212` step (for the synchronous-barrier and implicit-broadcast protocol described
in the module docstring; not ITM UC [Canetti2020]): for every `n : ℕ` (including `n = 0`) and every
environment `Z` making at most `q` calls, the distinguishing advantage between
`maliciousGMWCircuitFamilyProtocolOfBitOT` with `dummyAdversary` and `fsfeCircuitFamily` with
`maliciousGMWCircuitFamilySimOfBitOT` is at most
`maliciousGMWCircuitFamilyOfBitOTErr n wIn wOut C κ q`. -/
theorem advantage_maliciousGMWCircuitFamilyOfBitOT_dummy_le (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n)))
    (κ q : ℕ) (z : List Bool) (hq : OracleComp.IsQueryBounded (Z κ z) q) :
    advantage (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol
        (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) Cset Z κ z ≤
      maliciousGMWCircuitFamilyOfBitOTErr n wIn wOut C κ q := by
  have hρ : (maliciousGMWCircuitFamilyHybrid n wIn wOut C κ Cset).IsBounded
      (gmwCircuitFamilyCap n wIn wOut C κ + n * (wOut κ + 1)) :=
    ⟨.pure _ _, isQueryBounded_maliciousGMWCircuitFamilyHybridHandle n wIn wOut C κ⟩
  rw [advantage_dummy_eq_absorbHybrid]
  refine advantage_authGMWWordProtocolOfBitOT_compSim_le n _ (dummyAdversary n _ _) Cset _ κ _ z ?_
  rw [absorbAdversary_dummy]
  exact Machine.isQueryBounded_link (isBounded_routeCorrupt Cset (isBounded_hybridWrap hρ)) hq

/-- When `Cset` is downward closed, the string-OT error term vanishes and the bound of
`advantage_maliciousGMWCircuitFamilyOfBitOT_dummy_le` drops to `authGMWOfBitOTBaseErr` for every
`n : ℕ` (including `n = 0`) and every (possibly unbounded) environment. -/
theorem advantage_maliciousGMWCircuitFamilyOfBitOT_dummy_le_of_exact (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) {Cset : Finset (Fin n)}
    (hCset : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n)))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol
        (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n wIn wOut C) κ :=
  (advantage_dummy_eq_absorbHybrid n wIn wOut C Cset Z κ z).trans_le
    (advantage_authGMWWordProtocolOfBitOT_compSim_le_of_exact n _ (dummyAdversary n _ _) hCset _ κ
      z)

/-- `advantage_maliciousGMWCircuitFamilyOfBitOT_dummy_le` for an arbitrary, possibly unbounded,
adversary `A` and an environment `Z` that together make at most `q` calls, with simulator
`compSim (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) A`. -/
theorem advantage_maliciousGMWCircuitFamilyOfBitOT_compSim_le (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ q : ℕ) (z : List Bool)
    (hq : OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) A) Cset Z κ z ≤
      maliciousGMWCircuitFamilyOfBitOTErr n wIn wOut C κ q :=
  (advantage_compSim ..).trans_le
    (advantage_maliciousGMWCircuitFamilyOfBitOT_dummy_le n wIn wOut C Cset _ κ q z hq)

/-- `advantage_maliciousGMWCircuitFamilyOfBitOT_dummy_le_of_exact` for an arbitrary, possibly
unbounded, adversary `A` with simulator
`compSim (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) A`. -/
theorem advantage_maliciousGMWCircuitFamilyOfBitOT_compSim_le_of_exact (n : ℕ)
    (wIn wOut : ℕ → ℕ) (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hCset : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) A) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n wIn wOut C) κ :=
  (advantage_compSim ..).trans_le
    (advantage_maliciousGMWCircuitFamilyOfBitOT_dummy_le_of_exact n wIn wOut C hCset _ κ z)

/-- `maliciousGMWCircuitFamilyOfBitOTErr n wIn wOut C κ (q κ)` is negligible for every `n : ℕ`
(including `n = 0`) whenever the wire capacity and the call schedule `q` are polynomially bounded.
No separate hypothesis on `wOut` is needed because `n * wOut κ` is bounded by the wire capacity. -/
theorem negligible_maliciousGMWCircuitFamilyOfBitOTErr (n : ℕ) {wIn wOut q : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap n wIn wOut C))
    (hq : PolynomiallyBounded q) :
    Negligible (fun κ => maliciousGMWCircuitFamilyOfBitOTErr n wIn wOut C κ (q κ)) := by
  have hwOut : PolynomiallyBounded (fun κ => n * (wOut κ + 1)) :=
    (hcap.add (.const n)).mono_of_le fun κ => by
      dsimp only [gmwCircuitFamilyCap]
      rw [gmwCapVal_eq, Nat.mul_add, Nat.mul_one]
      omega
  refine negligible_authGMWOfBitOTErr n hcap ?_
  unfold maliciousGMWCircuitFamilyOfHCom2OTCalls ucAbsorbBound
  fun_prop

/-! ### Call-indexed concrete and asymptotic emulation -/

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212`
(`SteadyAdversaryAdmissible` source `#5293`, call-bounded tester when `Cset` is not downward closed,
uncapped target `#10521`; not ITM UC [Canetti2020]): call-indexed `Computational.ConcreteWitness`
pairing every eligible adversary `A` with
`compSim (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) A` against `fsfeCircuitFamily`. -/
theorem maliciousGMWCircuitFamilyOfBitOT_concreteWitness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR}
    (hA : (maliciousGMWCircuitFamilyOfBitOTSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyOfBitOTCallSource n ctl)
      (maliciousGMWCircuitFamilyCallTarget n ctl)
      (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) A)
      (fun _ q => q) (maliciousGMWCircuitFamilyOfBitOTErr n wIn wOut C) where
  eligible := ⟨isPPT_compSim_maliciousGMWCircuitFamilySimOfBitOT n C hwIn hC hA.2, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hCset => (advantage_maliciousGMWCircuitFamilyOfBitOT_compSim_le_of_exact n wIn wOut C A
        hCset Z κ z).trans (add_le_add_right (le_add_of_nonneg_right zero_le) _))
      fun hq => advantage_maliciousGMWCircuitFamilyOfBitOT_compSim_le n wIn wOut C A Cset Z κ q z
        (hq z hz)

/-- `maliciousGMWCircuitFamilyOfBitOT_concreteWitness_of_syncBarrier` for `dummyAdversary`, with
`maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C` itself as the simulator. -/
theorem maliciousGMWCircuitFamilyOfBitOT_dummy_concreteWitness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyOfBitOTCallSource n
        (maliciousGMWCircuitFamilyOfBitOTRealNetPort n))
      (maliciousGMWCircuitFamilyCallTarget n (maliciousGMWCircuitFamilyOfBitOTRealNetPort n))
      (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C)
      (fun _ q => q) (maliciousGMWCircuitFamilyOfBitOTErr n wIn wOut C) where
  eligible := ⟨maliciousGMWCircuitFamilySimOfBitOT_isPPT n C hwIn hC, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hCset => (advantage_maliciousGMWCircuitFamilyOfBitOT_dummy_le_of_exact n wIn wOut C
        hCset Z κ z).trans (add_le_add_right (le_add_of_nonneg_right zero_le) _))
      fun hq => advantage_maliciousGMWCircuitFamilyOfBitOT_dummy_le n wIn wOut C Cset Z κ q z
        (by simpa only [absorbAdversary_dummy] using hq z hz)

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212`
(`SteadyAdversaryAdmissible` source `#5293`, call-bounded tester when `Cset` is not downward closed,
uncapped target `#10521`; not ITM UC [Canetti2020]): call-indexed `Computational.ConcreteEmulates`
of `fsfeCircuitFamily` over local ideal pairwise `fot Bool` alone, with adversary-uniform error
`maliciousGMWCircuitFamilyOfBitOTErr n wIn wOut C κ q`. -/
theorem maliciousGMWCircuitFamilyOfBitOT_concreteEmulates_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteEmulates
      (maliciousGMWCircuitFamilyOfBitOTCallSource n ctl)
      (maliciousGMWCircuitFamilyCallTarget n ctl)
      (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (fun _ q => q) (maliciousGMWCircuitFamilyOfBitOTErr n wIn wOut C) :=
  fun _ hA => ⟨_, maliciousGMWCircuitFamilyOfBitOT_concreteWitness_of_syncBarrier n C hwIn hC ctl
    hA⟩

private theorem witness_of_concreteWitness (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR}
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    (w : Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyOfBitOTCallSource n ctl)
      (maliciousGMWCircuitFamilyCallTarget n ctl)
      (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A S (fun _ q => q) (maliciousGMWCircuitFamilyOfBitOTErr n wIn wOut C)) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfBitOTSource n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol A S := by
  have hneg {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :=
    negligible_maliciousGMWCircuitFamilyOfBitOTErr n C
      (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hC) hq
  refine ⟨w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ draw _ => ?_⟩
  obtain hCset | ⟨pZ, hpZ⟩ := hZ.2
  · exact negligible_of_le (hneg (.const 0)) fun κ => w.bound κ 0 Cset Z draw (.inl hCset)
  · exact negligible_of_le (hneg (q := fun κ => pZ.eval κ) (by fun_prop)) fun κ =>
      w.bound κ (pZ.eval κ) Cset Z draw (.inr fun z _ => hpZ κ z)

/-- Asymptotic counterpart of
`maliciousGMWCircuitFamilyOfBitOT_dummy_concreteWitness_of_syncBarrier`, with the same model
boundary: `maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C` is a `Computational.Witness` for
`dummyAdversary`. -/
theorem maliciousGMWCircuitFamilyOfBitOT_dummy_witness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.Witness (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfBitOTRealNetPort n)
      (maliciousGMWCircuitFamilyOfBitOTSource n (maliciousGMWCircuitFamilyOfBitOTRealNetPort n))
      (maliciousGMWCircuitFamilyTarget n _ _)
      (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) :=
  witness_of_concreteWitness n hwIn hC
    (maliciousGMWCircuitFamilyOfBitOT_dummy_concreteWitness_of_syncBarrier n C hwIn hC)

/-- Asymptotic counterpart of `maliciousGMWCircuitFamilyOfBitOT_concreteWitness_of_syncBarrier`,
with the same model boundary. -/
theorem maliciousGMWCircuitFamilyOfBitOT_witness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR}
    (hA : (maliciousGMWCircuitFamilyOfBitOTSource n ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfBitOTSource n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) A) :=
  witness_of_concreteWitness n hwIn hC
    (maliciousGMWCircuitFamilyOfBitOT_concreteWitness_of_syncBarrier n C hwIn hC ctl hA)

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212`
(`SteadyAdversaryAdmissible` source `#5293`, call-bounded tester when `Cset` is not downward closed,
uncapped target `#10521`; neither unrestricted `Computational.Realizes` nor ITM UC [Canetti2020]):
asymptotic uniform strict-PPT `Computational.EmulatesOn` of `fsfeCircuitFamily` directly over local
ideal pairwise `fot Bool` alone, for every fixed `n ≥ 1` and every uniform circuit family
`(hwIn, hC)`. -/
theorem maliciousGMWCircuitFamilyOfBitOT_emulatesOn_admissible_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfBitOTSource n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  fun _ hA => ⟨_, maliciousGMWCircuitFamilyOfBitOT_witness_of_syncBarrier n C hwIn hC ctl hA⟩

/-! ### Execution caps, `Profile.execCut` emulation, and closed execution PPT -/

/-- Real-side `Computational.ExecCap` of `maliciousGMWCircuitFamilyProtocolOfBitOT` for every
strict-PPT, `AdversaryRequestCostBounded` adversary `A` (`SteadyAdversaryAdmissible` is not needed)
and every `HasPolyRequestCost` environment `Z` (neither strict PPT of `Z` nor a call bound is
needed, for any corruption set; `#10521`). -/
theorem execCap_maliciousGMWCircuitFamilyProtocolOfBitOT_of_cost (n : ℕ) [NeZero n]
    {wIn wOut : ℕ → ℕ} (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR}
    (hA : A.IsPPT (maliciousGMWCircuitFamilyOfBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfBitOTRealNetPort n))
      ctl (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C) A Cset Z :=
  have hrouter := (maliciousGMWCircuitFamilyProtocolOfBitOT_isPPT n C hwIn hC).corruptRouter
    (WordPort.computable_partyIndex sfeFamilyInputPort)
  ⟨hA.liftAdversary.replyCapOn_of_cost Cset Z hZ, hrouter.replyCapOn_of_cost Cset _
    (hasPolyRequestCost_absorbAdversary _ _ _ hcostA Cset Z hZ)⟩

private theorem exists_poly_envParam_bound {f : EnvParam → ℕ}
    (hf : ComputableInPolyTime f encEnvParam encUnary) {r L : ℕ → ℕ}
    (hr : PolynomiallyBounded r) (hL : PolynomiallyBounded L) :
    ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧ ∀ κ z, z.length ≤ L κ → f ⟨κ, r κ, z⟩ ≤ B κ := by
  obtain ⟨c, d, hcd⟩ := hf.polyBounded_length.exists_le
  refine ⟨fun κ => c * (2 * κ + 2 * r κ + L κ + 3) ^ d, by fun_prop, fun κ z hz => ?_⟩
  have hlen : (encEnvParam ⟨κ, r κ, z⟩).length + 1 ≤ 2 * κ + 2 * r κ + L κ + 3 := by
    enc_len [encEnvParam_apply, encEnvParamFields]
  have hfe : f ⟨κ, r κ, z⟩ ≤ c * ((encEnvParam ⟨κ, r κ, z⟩).length + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd ⟨κ, r κ, z⟩
  exact hfe.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d))

private def clampReply {ιE : Type} {E : ιE → Type} (iE : WordInterface E) (rc : ℕ)
    (q : ιE) (r : E q) : E q :=
  if (iE.reply q r).length ≤ rc then r else iE.decodeReply q []

private theorem runWith_clamp_of_repliesFitOn {ιE α : Type} {E : ιE → Type}
    {M : Machine OracleSpec.empty E} {iE : WordInterface E} {rc : ℕ}
    {prog : ProbOracleComp E α} {s0 : M.State} {u : PUnit}
    (hfit : RepliesFitOn M WordInterface.empty iE 0 rc (fun q => q.1.elim) prog s0 u) :
    ProbOracleComp.runWith
        (fun q t => (Machine.closeEval ((M.handle q).run t)).map
          (Prod.map (clampReply iE rc q) id)) prog s0 =
      ProbOracleComp.runWith (fun q t => Machine.closeEval ((M.handle q).run t)) prog s0 := by
  induction hfit with
  | pure a s0 _ =>
    change ProbOracleComp.runWith _ (pure a) s0 = ProbOracleComp.runWith _ (pure a) s0
    rw [ProbOracleComp.runWith_pure, ProbOracleComp.runWith_pure]
  | @coin k cont s0 _ _ ih =>
    have hk : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ ιE) cont =
        (ProbOracleComp.sample (.unifFin k) >>= cont) := rfl
    rw [hk, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext ih)
  | @query q cont s0 u fits _ ih =>
    cases u
    have hq : PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont =
        (ProbOracleComp.query q >>= cont) := rfl
    rw [hq, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_query, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨r, s'⟩ hx => ?_
    have hm : ((r, s'), PUnit.unit) ∈ (ProbOracleComp.runWith (fun q => q.1.elim)
        (ProbOracleComp.lowerWith WordInterface.empty 0 ((M.handle q).run s0))
        PUnit.unit).support := by
      rw [runWith_lowerWith_empty]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, s'), hx, rfl⟩
    dsimp only [Function.comp_def, Prod.map, id_eq, clampReply]
    rw [ite_eq_left (fits _ hm)]
    exact ih _ hm

private theorem eval_run_clamp_eq {ιE : Type} {E : ιE → Type} {iE : WordInterface E} {rc : ℕ}
    (M : Machine OracleSpec.empty E) {prog prog' : ProbOracleComp E Bool}
    (hdef : ∀ q, (iE.reply q (iE.decodeReply q [])).length ≤ rc)
    (heq : ∀ (oracle : (q : ιE) → StateT M.State PMF (E q)) (inv : M.State → Prop),
      (∀ q s, inv s → ∀ x ∈ (oracle q s).support, (iE.reply q x.1).length ≤ rc ∧ inv x.2) →
      ∀ s, inv s →
        (ProbOracleComp.runWith oracle prog s).map Prod.fst =
          (ProbOracleComp.runWith oracle prog' s).map Prod.fst)
    (hfit : ∀ s ∈ M.init.eval.support,
      RepliesFitOn M WordInterface.empty iE 0 rc (fun q => q.1.elim) prog s PUnit.unit) :
    (M.run prog).eval =
      (M.run (ProbOracleComp.simulate
        (fun q => clampReply iE rc q <$> ProbOracleComp.query q) prog')).eval := by
  let o : (q : ιE) → StateT M.State PMF (E q) := fun q t => Machine.closeEval ((M.handle q).run t)
  let oC : (q : ιE) → StateT M.State PMF (E q) :=
    fun q t => (o q t).map (Prod.map (clampReply iE rc q) id)
  have hoC : ∀ q s, True → ∀ x ∈ (oC q s).support, (iE.reply q x.1).length ≤ rc ∧ True := by
    intro q s _ x hx
    obtain ⟨⟨r, s'⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    refine ⟨?_, trivial⟩
    dsimp only [Prod.map, clampReply]
    split_ifs with hle
    · exact hle
    · exact hdef q
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  refine PMF.bind_congr_on_support _ _ _ fun s hs => ?_
  rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom,
    ← runWith_clamp_of_repliesFitOn (hfit s hs), heq oC (fun _ => True) hoC s trivial,
    ProbOracleComp.runWith_simulate]
  refine congrArg (fun f => (ProbOracleComp.runWith f prog' s).map Prod.fst)
    (funext fun q => funext fun t => ?_)
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]

private theorem mem_support_comp_handle {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {A : Machine I E} {P : Machine OracleSpec.empty I} {iI : WordInterface I} {b : ℕ}
    (hP : ∀ q s y, y ∈ (Machine.closeEval ((P.handle q).run s)).support →
      (iI.reply q y.1).length ≤ b)
    {q : ιE} {sA : A.State} {sP : P.State}
    {oE : WordInterface.empty.Channel × List Bool → StateT PUnit PMF (List Bool)}
    {x : (E q × (A.comp P).State) × PUnit}
    (hx : x ∈ (ProbOracleComp.runWith oE (ProbOracleComp.lowerWith
      WordInterface.empty 0 (((A.comp P).handle q).run (sA, sP))) PUnit.unit).support) :
    ((x.1.1, x.1.2.1), x.1.2.2) ∈ (ProbOracleComp.runWith (iI.encodeOracle fun q s =>
      Machine.closeEval ((P.handle q).run s))
      (ProbOracleComp.lowerWith iI b ((A.handle q).run sA)) sP).support := by
  rcases x with ⟨⟨xr, xsA, xsP⟩, ⟨⟩⟩
  rw [runWith_lowerWith_empty, PMF.mem_support_map_iff] at hx
  obtain ⟨⟨r, sA', sP'⟩, h1, h2⟩ := hx
  change (r, sA', sP') ∈ (Machine.closeEval
    (Equiv.prodAssoc _ _ _ <$> P.runFrom ((A.handle q).run sA) sP)).support at h1
  rw [Machine.closeEval_map, Machine.closeEval_runFrom,
    ← ProbOracleComp.runWith_lowerWith iI _ hP, PMF.mem_support_map_iff] at h1
  obtain ⟨⟨⟨r', sA''⟩, sP''⟩, hy, hEq⟩ := h1
  have hpair : (r', sA'', sP'') = (xr, xsA, xsP) := hEq.trans (Prod.mk.inj h2).1
  cases hpair
  exact hy

private theorem repliesFitOn_comp_of_inner_bound {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    {A : Machine I E} {P : Machine OracleSpec.empty I} {iI : WordInterface I} {iE : WordInterface E}
    {b L : ℕ}
    (hP : ∀ q s y, y ∈ (Machine.closeEval ((P.handle q).run s)).support →
      (iI.reply q y.1).length ≤ b)
    {prog : ProbOracleComp E α} {sA : A.State} {sP : P.State}
    (hfit : RepliesFitOn A iI iE b L
      (iI.encodeOracle fun q s => Machine.closeEval ((P.handle q).run s)) prog sA sP) :
    RepliesFitOn (A.comp P) WordInterface.empty iE 0 L (fun q => q.1.elim)
      prog (sA, sP) PUnit.unit := by
  induction hfit with
  | pure a sA sP => exact RepliesFitOn.pure (m := A.comp P) a (sA, sP) PUnit.unit
  | coin _ ih => exact .coin ih
  | query fits _ ih =>
    exact .query (fun _ hx => fits _ (mem_support_comp_handle hP hx))
      (fun _ hx => ih _ (mem_support_comp_handle hP hx))

private theorem exists_poly_hybrid_reply_bound (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwOut : PolynomiallyBounded wOut) (Cset : Finset (Fin n)) :
    ∃ bH : ℕ → ℕ, PolynomiallyBounded bH ∧ ∀ κ q s y,
      y ∈ (Machine.closeEval (((corruptRouter Cset
        (maliciousGMWCircuitFamilyProtocol n wIn wOut C κ Cset)).handle q).run s)).support →
      ((WordInterface.exec (sfeFamilyPartyPort n) (gmwCircuitFamilyRealNetPort n)).reply
        q y.1).length ≤ bH κ := by
  obtain ⟨bd, hbd_poly, hbd_le⟩ :=
    (maliciousGMWCircuitFamilyProtocol_isReplyBounded n C hwOut).routeCorrupt
  obtain ⟨cB, dB, hcdB⟩ := hbd_poly.exists_le
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, Cset⟩ : PPTParam n))
      encUnary (encPPTParam n) :=
    encPPTParam_mk_polyTime n .id' (.const 0) (.const Cset)
  obtain ⟨cP, dP, hcdP⟩ := hp.polyBounded_length.exists_le
  refine ⟨fun κ => cB * (cP * (κ + 1) ^ dP + 1) ^ dB, by fun_prop, fun κ q s y hy => ?_⟩
  have hsup := mem_support_lowerWith_empty_of_mem_closeProgram 0 _ hy
  have h1 := (hbd_le ⟨κ, 0, Cset⟩ q s y hsup).trans (hcdB ⟨κ, 0, Cset⟩)
  have h2 : (encPPTParam n ⟨κ, 0, Cset⟩).length ≤ cP * (κ + 1) ^ dP := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcdP κ
  exact h1.trans (Nat.mul_le_mul_left cB (Nat.pow_le_pow_left (Nat.add_le_add_right h2 1) dB))

private theorem advantage_dummy_le_of_runtime_fit (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n)))
    {κ rc : ℕ} {b : Computational.RuntimeBudget} {z : List Bool}
    (hEnv : Computational.WithinEnvControlTime (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfBitOTRealNetPort n) κ b.replyCap b.auxLen b.env Z)
    (hrc : rc ≤ b.replyCap) (hz : z.length ≤ b.auxLen)
    (hdef : ∀ q, ((WordInterface.exec (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfBitOTRealNetPort n)).reply q
        ((WordInterface.exec (sfeFamilyPartyPort n)
          (maliciousGMWCircuitFamilyOfBitOTRealNetPort n)).decodeReply q [])).length ≤ rc)
    (hfitR : ∀ s ∈ (corruptRouter Cset
        (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C κ Cset)).init.eval.support,
      RepliesFitOn (corruptRouter Cset
          (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C κ Cset))
        WordInterface.empty
        (WordInterface.exec (sfeFamilyPartyPort n) (maliciousGMWCircuitFamilyOfBitOTRealNetPort n))
        0 rc (fun q => q.1.elim) (Z κ z) s PUnit.unit)
    (hfitH : ∀ s ∈ (execMachine (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
        (hybridSim (authGMWWordSimOfBitOT n (gmwCircuitFamilyCap n wIn wOut C)))
        κ Cset).init.eval.support,
      RepliesFitOn (execMachine (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
          (hybridSim (authGMWWordSimOfBitOT n (gmwCircuitFamilyCap n wIn wOut C))) κ Cset)
        WordInterface.empty
        (WordInterface.exec (sfeFamilyPartyPort n) (maliciousGMWCircuitFamilyOfBitOTRealNetPort n))
        0 rc (fun q => q.1.elim) (Z κ z) s PUnit.unit) :
    advantage (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol
        (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) Cset Z κ z ≤
      maliciousGMWCircuitFamilyOfBitOTErr n wIn wOut C κ (2 * b.env.steps) := by
  let iE := WordInterface.exec (sfeFamilyPartyPort n)
    (maliciousGMWCircuitFamilyOfBitOTRealNetPort n)
  obtain ⟨Z', hCalls, -, hEq⟩ :=
    Computational.exists_queryBounded_equiv_of_withinEnvControlTime hEnv hrc
  let Zc : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR n)) :=
    fun _ _ => ProbOracleComp.simulate (fun q => clampReply iE rc q <$> ProbOracleComp.query q)
      (Z' κ z)
  have hR := eval_run_clamp_eq _ hdef (hEq z hz) hfitR
  have hH := eval_run_clamp_eq _ hdef (hEq z hz) hfitH
  have hadv : advantage (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol
        (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) Cset Z κ z =
      advantage (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol
        (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) Cset Zc κ z := by
    rw [advantage, advantage, exec_dummyAdversary, exec_dummyAdversary,
      maliciousGMWCircuitFamilySimOfBitOT, ← eval_exec_maliciousGMWCircuitFamily_compSim_eq,
      ← eval_exec_maliciousGMWCircuitFamily_compSim_eq]
    exact congrArg₂ Game.advantage hR hH
  rw [hadv]
  exact advantage_maliciousGMWCircuitFamilyOfBitOT_dummy_le n wIn wOut C Cset Zc κ _ z
    (ProbOracleComp.isQueryBounded_simulate_withSamples
      (fun q => (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (Sum.inr q))) (hCalls κ z))

private theorem close_maliciousGMWCircuitFamilyOfBitOT_of_cost (n : ℕ) [NeZero n]
    {wIn wOut : ℕ → ℕ} (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR}
    (hA : A.IsPPT (maliciousGMWCircuitFamilyOfBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.Close
      (exec (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C) A Cset Z)
      (exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) A) Cset Z) := by
  intro draw hdraw
  let party := sfeFamilyPartyPort n
  let realNet := maliciousGMWCircuitFamilyOfBitOTRealNetPort n
  let Z' := absorbAdversary Cset A Z
  have hcostZ' := hasPolyRequestCost_absorbAdversary party realNet ctl hcostA Cset Z hcostZ
  obtain ⟨hcapA, cap₁, hcap₁, hfit₁⟩ :=
    execCap_maliciousGMWCircuitFamilyProtocolOfBitOT_of_cost n C hwIn hC hA hcostA Cset hcostZ
  have hSin := (authGMWWordSimOfBitOT_isPPT n
    (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC)).hybridSim party
      (WordPort.ofDecoder Decoder.unit Decoder.unit)
  obtain ⟨cap₂, hcap₂, hfit₂⟩ := (hSin.liftAdversary (party := party)).replyCapOn_of_cost Cset Z'
    hcostZ'
  obtain ⟨bH, hbH, hP⟩ := exists_poly_hybrid_reply_bound n C
    (polynomiallyBounded_gmwCircuitFamily_wOut n hC) Cset
  obtain ⟨L, hL, haux⟩ := Computational.withinAuxLen_of_isPPTOn hdraw
  obtain ⟨B₁, hB₁, hle₁⟩ := exists_poly_envParam_bound hcap₁ (.const 0) hL
  obtain ⟨B₂, hB₂, hle₂⟩ := exists_poly_envParam_bound hcap₂ hbH hL
  let defLen := max (party.reply (party.replyDecoder.decode [])).length
    (realNet.reply (realNet.replyDecoder.decode [])).length
  let rc : ℕ → ℕ := fun κ => B₁ κ + B₂ κ + defLen
  obtain ⟨budget, hpoly, hrc, hrun⟩ := Computational.exists_polyRuntimeSchedule
    (hZ.absorbAdversary_of_reachable hA Cset hcapA) hdraw rc
    ((hB₁.add hB₂).add (.const defLen))
  have hsteps := hpoly.env_poly.steps_poly
  refine negligible_of_le (negligible_maliciousGMWCircuitFamilyOfBitOTErr n C
    (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hC)
    (q := fun κ => 2 * (budget κ).env.steps) (by fun_prop)) fun κ => ?_
  refine Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  have hzL := haux κ z hz
  have hdef : ∀ q, ((WordInterface.exec party realNet).reply q
      ((WordInterface.exec party realNet).decodeReply q [])).length ≤ rc κ := by
    rintro (_ | _)
    · exact (le_max_left _ _).trans (Nat.le_add_left defLen _)
    · exact (le_max_right _ _).trans (Nat.le_add_left defLen _)
  rw [show Game.advantage _ _ = advantage _ _ A _ Cset Z κ z from rfl, advantage_compSim]
  refine advantage_dummy_le_of_runtime_fit n C Cset Z' (hrun κ).1 (hrc κ) ((hrun κ).2.2 z hz) hdef
    (fun s hs => (hfit₁ ⟨κ, 0, z⟩ PUnit (fun q => q.1.elim) PUnit.unit s hs).mono_cap
      ((hle₁ κ z hzL).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
    fun ⟨sA, sP⟩ hs => ?_
  have hsA : sA ∈ (liftAdversary (hybridSim (authGMWWordSimOfBitOT n
      (gmwCircuitFamilyCap n wIn wOut C)) κ Cset)).init.eval.support := by
    dsimp only [execMachine, Machine.comp] at hs
    rw [ProbComp.eval_bind] at hs
    obtain ⟨_, _, hs'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    rw [ProbComp.eval_bind] at hs'
    obtain ⟨a, ha, heq⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs'
    rw [ProbComp.eval_pure] at heq
    exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp heq)).1.symm ▸ ha
  exact repliesFitOn_comp_of_inner_bound (hP κ)
    ((hfit₂ ⟨κ, bH κ, z⟩ _ _ sP sA hsA).mono_cap
      ((hle₂ κ z hzL).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))))

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` (over local ideal
`fot Bool` alone; environments with `HasPolyRequestCost` and no `Environment.PolyBounded` call bound
for any corruption set; not ITM UC [Canetti2020]):
`maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C` simulates `dummyAdversary` into the
`Computational.Profile.execCut` target `maliciousGMWCircuitFamilyExecCutTarget` (`#10521`). -/
theorem maliciousGMWCircuitFamilyOfBitOT_execCut_dummy_witness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.Witness (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfBitOTRealNetPort n)
      (maliciousGMWCircuitFamilyOfBitOTExecCutSource n
        (maliciousGMWCircuitFamilyOfBitOTRealNetPort n))
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C
        (maliciousGMWCircuitFamilyOfBitOTRealNetPort n))
      (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) where
  eligible := ⟨maliciousGMWCircuitFamilySimOfBitOT_isPPT n C hwIn hC, trivial⟩
  carry Cset _ hZ := ⟨hZ.1, execCap_fsfeCircuitFamily_of_cost n C
    (polynomiallyBounded_gmwCircuitFamily_wOut n hC)
    (maliciousGMWCircuitFamilySimOfBitOT_isPPT n C hwIn hC) Cset hZ.2⟩
  close Cset _ hZ :=
    have hD := maliciousGMWCircuitFamilyOfBitOTSource_eligible_dummy n
    (close_maliciousGMWCircuitFamilyOfBitOT_of_cost n C hwIn hC hD.1 hD.2.requestCostBounded
      Cset hZ.1 hZ.2).trans (Computational.Close.of_eval_eq fun κ z => by
        rw [exec_compSim, absorbAdversary_dummy])

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` (over local ideal
`fot Bool` alone; `SteadyAdversaryAdmissible` source `#5293`; environments with
`HasPolyRequestCost` and no `Environment.PolyBounded` call bound for any corruption set; not ITM UC
[Canetti2020]): `compSim (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) A` simulates every
eligible adversary `A` into the `Computational.Profile.execCut` target
`maliciousGMWCircuitFamilyExecCutTarget` (`#10521`). -/
theorem maliciousGMWCircuitFamilyOfBitOT_execCut_admissible_witness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR}
    (hA : (maliciousGMWCircuitFamilyOfBitOTExecCutSource n ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfBitOTExecCutSource n ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) A) where
  eligible := ⟨isPPT_compSim_maliciousGMWCircuitFamilySimOfBitOT n C hwIn hC hA.2, trivial⟩
  carry Cset _ hZ := ⟨hZ.1, execCap_fsfeCircuitFamily_of_cost n C
    (polynomiallyBounded_gmwCircuitFamily_wOut n hC)
    (isPPT_compSim_maliciousGMWCircuitFamilySimOfBitOT n C hwIn hC hA.2) Cset hZ.2⟩
  close Cset _ hZ := close_maliciousGMWCircuitFamilyOfBitOT_of_cost n C hwIn hC hA.1
    hA.2.requestCostBounded Cset hZ.1 hZ.2

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212`
(`SteadyAdversaryAdmissible` source `#5293`; environments with `HasPolyRequestCost` and no
`Environment.PolyBounded` call bound for any corruption set; neither
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]): `Computational.EmulatesOn` of
`fsfeCircuitFamily` directly over local ideal pairwise `fot Bool` alone into
`maliciousGMWCircuitFamilyExecCutTarget`, whose tests require the untruncated ideal execution to
stay within `Computational.ExecCap` (`#10521`). -/
theorem maliciousGMWCircuitFamilyOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfBitOTExecCutSource n ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  fun _ hA => ⟨_, maliciousGMWCircuitFamilyOfBitOT_execCut_admissible_witness_of_syncBarrier n C
    hwIn hC ctl hA⟩

/-- The untruncated ideal execution of `fsfeCircuitFamily` with
`compSim (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) A` has a uniform strict-PPT output law
in `(1^κ, z)` for every strict-PPT `AdversaryRequestCostBounded` adversary `A` and every strict-PPT
`HasPolyRequestCost` environment `Z` (`#10521`). Neither `SteadyAdversaryAdmissible` nor a call
bound is needed, for any corruption set: `A` is absorbed into `Z` via `exec_compSim`. -/
theorem isPPT_ideal_exec_maliciousGMWCircuitFamilyOfBitOT_of_cost (n : ℕ) [NeZero n]
    {wIn wOut : ℕ → ℕ} (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR}
    (hA : A.IsPPT (maliciousGMWCircuitFamilyOfBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fsfeCircuitFamily n wIn wOut C).toProtocol
      (compSim (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) A) Cset Z κ z) := by
  have hS := maliciousGMWCircuitFamilySimOfBitOT_isPPT n C hwIn hC
  have hcaps := execCap_fsfeCircuitFamily_of_cost n C
    (polynomiallyBounded_gmwCircuitFamily_wOut n hC) hS Cset
    (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfBitOTRealNetPort n) ctl hcostA Cset Z hcostZ)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex sfeFamilyInputPort)
    (fsfeCircuitFamily_isPPT n C (ComputableInPolyTime.unary_to_binary.comp hwIn) hC).toProtocol
    hS (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := sfeFamilyPartyPort n)).replyCapOn_of_cost Cset Z hcostZ))
    Cset hcaps.1 hcaps.2

/-- The untruncated real execution of `maliciousGMWCircuitFamilyProtocolOfBitOT` has a uniform
strict-PPT output law in `(1^κ, z)` for every strict-PPT `AdversaryRequestCostBounded` adversary `A`
and every strict-PPT `HasPolyRequestCost` environment `Z` (`#10521`). Neither
`SteadyAdversaryAdmissible` nor a call bound is needed, for any corruption set. -/
theorem isPPT_real_exec_maliciousGMWCircuitFamilyOfBitOT_of_cost (n : ℕ) [NeZero n]
    {wIn wOut : ℕ → ℕ} (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ n) (Unit ⊕ AuthGMWOfBitOTRealR n) AdvQ AdvR}
    (hA : A.IsPPT (maliciousGMWCircuitFamilyOfBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyOfBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z =>
      exec (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C) A Cset Z κ z) :=
  have hcaps := execCap_maliciousGMWCircuitFamilyProtocolOfBitOT_of_cost n C hwIn hC hA hcostA
    Cset hcostZ
  isPPT_exec_of_reachable (WordPort.computable_partyIndex sfeFamilyInputPort)
    (maliciousGMWCircuitFamilyProtocolOfBitOT_isPPT n C hwIn hC) hA hZ Cset hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
