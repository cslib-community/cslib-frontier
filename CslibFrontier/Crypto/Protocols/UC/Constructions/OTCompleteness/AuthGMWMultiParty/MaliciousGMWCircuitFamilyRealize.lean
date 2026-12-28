/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordRealize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.SimPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Uniform Circuit-Family `n`-Party Malicious GMW over `(fMultiHComWord, fHComMulWord)`

Intermediate step of `#1212` (also supporting `#5285` and `#10521`; falls short of unrestricted
`Computational.Realizes`, `Computational.BoundedEmulation`, an explicit-broadcast or bit-OT
realization, and interactive Turing machine UC [Canetti2020]: the composed protocol inherits the
monolithic synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort`
barriers and shared public transcript `AuthGMWWordState.HybridState.pub` of `authGMWHybridWord`,
keeps local ideal `fMultiHComWord` and pairwise `fHComMulWord` hybrid sessions, restricts general
adversaries in the source profiles to `SteadyAdversaryAdmissible` (`#5293`), and keeps `#1212`,
`#5285`, `#5293`, and `#10521` open).

This module composes the uniform circuit-family `fAuthGMWWord`-hybrid protocol
`Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyHybrid` with the word-state `n`-party
authenticated-GMW protocol `Cslib.Crypto.Protocols.UC.authGMWWordProtocol` at the circuit-family
wire capacity `Cslib.Crypto.Protocols.UC.gmwCircuitFamilyCap`. The resulting computable protocol
`maliciousGMWCircuitFamilyWordProtocol` is the uniform circuit-family counterpart of the
fixed-circuit `maliciousGMWWordProtocol`: it emulates `Cslib.Crypto.Protocols.UC.fsfeCircuitFamily`
directly over `authGMWSubFamilyWord` (session-`0` `fMultiHComWord` and `pairCount n`
pairwise-embedded `fHComMulWord` sessions), eliminating `fAuthGMWWord`.

Every strict-PPT and emulation theorem holds uniformly for a polynomial-time computable Boolean
circuit family `C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)` (from unary `κ`
to `Boolean.encCode`, with unary-to-unary polynomial-time input width `wIn`), so the circuit, its
input and output widths, and the subroutine wire capacities may all grow with `κ`. The
unary-to-binary capacity premise of `authGMWWordProtocol_isPPT` and `authGMWSimWord_isPPT` is
discharged by `computableInPolyTime_gmwCircuitFamilyCap`, and the polynomial capacity bound of
`negligible_authGMWWordErr` is discharged by `polynomiallyBounded_gmwCircuitFamilyCap`, with no
separate hypothesis on `wOut` or `gmwCircuitFamilyCap`.

## Statistical error and runtime-budget indexing

Because the outer `maliciousGMWCircuitFamilyHybrid` step to `fsfeCircuitFamily` is exact
(`eval_exec_maliciousGMWCircuitFamily_compSim_eq`) and `authGMWWordProtocol` has a call-independent
statistical bound (`advantage_authGMWWord_dummy_le`), composition adds no extra error term and
imposes no environment call-count bound for any corruption set:

* Pointwise (`advantage_maliciousGMWCircuitFamilyWord_dummy_le` and
  `advantage_maliciousGMWCircuitFamilyWord_compSim_le`), the distinguishing advantage is at most
  `gmwCircuitFamilyCap n wIn wOut C κ * (Cset.card * (n - Cset.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)`
  for every `n : ℕ` (including `n = 0` and `n = 1`), every (possibly non-uniform) circuit family,
  every (possibly unbounded) adversary and environment, and every auxiliary input `z : List Bool`.
  The bound vanishes whenever `Cset = ∅` or `Cset = Finset.univ` (hence for all `n ≤ 1`).
* Uniformly in `Cset`, the concrete `Computational.RuntimeBudget`-indexed theorems reuse
  `authGMWWordErr n (gmwCircuitFamilyCap n wIn wOut C)` (together with
  `corruptErr_le_authGMWWordErr` and `negligible_authGMWWordErr` from `AuthGMWWordRealize`) with no
  redundant error-alias definition, identity budget map, and reply-cap floor `0`.

## Execution caps and closed strict-PPT output laws

The baseline targets `maliciousGMWCircuitFamilyTarget` and `maliciousGMWCircuitFamilyRuntimeTarget`
(reused from `MaliciousGMW.CircuitFamily.Realize`) carry no `Computational.ExecCap` (`#10521`).
Because replies on `authGMWRealNetPort n` include `fMultiHComWord` and `fHComMulWord` outputs whose
lengths depend on queried slot-index lists (such as `MultiHComOutput.openedLin`) and stored state,
an environment feeding replies back as requests can grow words exponentially.
`maliciousGMWCircuitFamilyWordExecCutSource` therefore restricts environments solely by
`HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z` (a condition independent of the adversary,
corruption set, circuit family, protocol, and simulator) and emulates into the reused
`Computational.Profile.execCut` target `maliciousGMWCircuitFamilyExecCutTarget`.

Ideal-side `Computational.ExecCap` reuses `execCap_fsfeCircuitFamily_of_cost` directly (under
`polynomiallyBounded_gmwCircuitFamily_wOut`). Real-side `Computational.ExecCap`
(`execCap_maliciousGMWCircuitFamilyWordProtocol_of_cost`) and both untruncated closed strict-PPT
output laws (`isPPT_ideal_exec_maliciousGMWCircuitFamilyWord_of_cost` and
`isPPT_real_exec_maliciousGMWCircuitFamilyWord_of_cost`) drop `SteadyAdversaryAdmissible` and
require only `Adversary.IsPPT` and `AdversaryRequestCostBounded` on the adversary; on the ideal
side, the adversary is absorbed into the environment via `exec_compSim` and
`Environment.IsPPT.absorbAdversary_of_reachable`, so the composed simulator itself need not be
strict PPT.

## Model boundary

Every result is an intermediate step toward `#1212` (not a registered textbook endpoint and not an
unqualified UC realization), neither unrestricted `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's constant-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model, with zero computational
hardness assumptions. No equivalence with interactive Turing machine UC [Canetti2020] is claimed.
The `_of_syncBarrier` suffix marks the stand-ins inherited from `authGMWHybridWord`:

* **Synchronous barriers and shared public transcript (`#1212`).** `AuthGMWNetQ.finalizeWire` checks
  every honest party in one activation (branching directly on `i ∈ Cset`, inspecting multiple
  parties' local states and subroutine sessions, and implicitly relaying the input owner's
  `mpGMWPairLinIn` check) and updates every honest party's `ready` list via
  `AuthGMWWordState.HybridState.setReadyAll`. `AuthGMWNetQ.abort` is a `Finset.Nonempty`-gated
  synchronous abort across all honest parties via `AuthGMWWordState.HybridState.setAbortAll` (a
  no-op when `Cset = ∅`). Sync challenges, sync responses, and opening readiness live in the shared
  write-once public transcript `AuthGMWWordState.HybridState.pub`, not in an explicit authenticated
  broadcast subroutine (see `MaliciousGMWCircuitFamilyOfBC` for the explicit `fMultiBCWord`
  variant).
* **Local hybrid functionalities (`#1212`).** Writing `cap := gmwCircuitFamilyCap n wIn wOut C`,
  session `0` (`fMultiHComWord n (authGMWMultiCap n cap)`, whose backdoor abort is gated on
  `Finset.Nonempty` of the corruption set) and sessions `Fin.succ e` (pairwise-embedded
  `fHComMulWord (authGMWPairCap cap)` for `e : Fin (pairCount n)`) of `authGMWSubFamilyWord n cap`
  remain local (non-global, simulator-emulated) ideal functionalities. Replacing `fMultiHComWord`
  with pairwise `fHCom2Word` and replacing `fHComMulWord` with bit OT are handled in sibling
  modules (`MaliciousGMWCircuitFamilyOfHCom2`, `MaliciousGMWCircuitFamilyOfHCom2OT`, and
  `MaliciousGMWCircuitFamilyOfBitOT`).
* **Party count and uniformity (`#1212`, `#5285`).** `n` is a fixed constant, not a function of `κ`.
  Ports, profiles, strict-PPT certificates, execution caps, emulation theorems, and closed output
  laws require `[NeZero n]` (needed for a total `WordPort` over `Fin n × _`; at `n = 1`,
  `pairCount 1 = 0`). Pointwise advantage bounds hold for every `n : ℕ` (including `n = 0` and
  `n = 1`) and arbitrary (possibly non-uniform) circuit families.
* **Adversaries (`#5293`).** The source profiles require `SteadyAdversaryAdmissible` so that
  `compSim` with `maliciousGMWCircuitFamilyWordSim` is certified strict PPT; `dummyAdversary` is
  eligible and receives direct dummy-adversary witnesses without a `SteadyAdversaryAdmissible`
  premise. Pointwise bounds hold for all (possibly unbounded) adversaries, and the real-side cap
  plus both closed output laws require only `Adversary.IsPPT` and `AdversaryRequestCostBounded`.
* **Environments, runtime budgets, and auxiliary input (`#10521`, `#11047`).**
  `maliciousGMWCircuitFamilyWordSource` imposes no restriction on environments beyond strict PPT.
  `maliciousGMWCircuitFamilyWordRuntimeSource` bounds only the environment and auxiliary-input
  sampler (with reply-cap floor `0`), not the adversary or simulator. `HasPolyRequestCost` bounds
  total `WordInterface.requestCost` over all reply sequences, not only reachable ones, and so
  excludes some strict-PPT environments (such as iterated echo-feedback environments).
  `execCap_maliciousGMWCircuitFamilyWordProtocol_of_cost` assumes the same circuit-family uniformity
  premises as `maliciousGMWCircuitFamilyWordProtocol_isPPT` in order to reuse
  `Machine.IsPPTFamily.replyCapOn_of_cost` directly (matching the sibling circuit-family modules,
  without duplicating a separate reachable-reply invariant for `authGMWWordProtocol`); it does not
  require strict PPT of the environment. `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice, while pointwise bounds hold for every
  `z : List Bool`.
* **Computability and imports.** `maliciousGMWCircuitFamilyWordProtocol` and
  `maliciousGMWCircuitFamilyWordSim` are computable. `maliciousGMWCircuitFamilyWordRealNetPort` and
  the three source profiles are `noncomputable`, inheriting from `authGMWRealNetPort` (via
  `authGMWCompNetPort`), while every strict-PPT certificate provides explicit polynomial-time Turing
  machines and codecs. The unrouted network port
  `WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWRealNetPort n)` is written
  directly (definitionally equal to `maliciousGMWWordNetPort n`) so this module does not import the
  fixed-circuit `MaliciousGMWWordProtocol` or `MaliciousGMW.Certificates`.

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `maliciousGMWCircuitFamilyWordRealNetPort`: statically routed real-world network word port.
* `maliciousGMWCircuitFamilyWordProtocol`: computable composed protocol over local ideal
  `(fMultiHComWord, fHComMulWord)`.
* `maliciousGMWCircuitFamilyWordSim`: computable composed straight-line simulator, chosen from
  `(n, wIn, wOut, C)` alone before the control port, adversary, corruption set, environment, and
  auxiliary-input sampler.
* `maliciousGMWCircuitFamilyWordSource`, `maliciousGMWCircuitFamilyWordRuntimeSource`,
  `maliciousGMWCircuitFamilyWordExecCutSource`: asymptotic, `Computational.RuntimeBudget`-indexed,
  and request-cost-bounded execution-cut source profiles (reusing `maliciousGMWCircuitFamilyTarget`,
  `maliciousGMWCircuitFamilyRuntimeTarget`, and `maliciousGMWCircuitFamilyExecCutTarget` as targets,
  and `authGMWWordErr` as the uniform error bound).

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `maliciousGMWCircuitFamilyWordSource_eligible_dummy`,
  `maliciousGMWCircuitFamilyWordProtocol_isPPT`, `maliciousGMWCircuitFamilyWordSim_isPPT`,
  `isPPT_compSim_maliciousGMWCircuitFamilyWordSim`: dummy eligibility and uniform strict PPT of the
  protocol, simulator, and composition with `SteadyAdversaryAdmissible` adversaries.
* `advantage_maliciousGMWCircuitFamilyWord_dummy_le`,
  `advantage_maliciousGMWCircuitFamilyWord_compSim_le`: pointwise corruption-set-dependent advantage
  bounds for all `n : ℕ` (including `n = 0` and `n = 1`) and arbitrary circuit families,
  adversaries, environments, and auxiliary inputs.
* `maliciousGMWCircuitFamilyWord_dummy_concreteWitness_of_syncBarrier`,
  `maliciousGMWCircuitFamilyWord_concreteWitness_of_syncBarrier`,
  `maliciousGMWCircuitFamilyWord_concreteEmulates_of_syncBarrier`,
  `maliciousGMWCircuitFamilyWord_dummy_witness_of_syncBarrier`,
  `maliciousGMWCircuitFamilyWord_witness_of_syncBarrier`,
  `maliciousGMWCircuitFamilyWord_emulatesOn_admissible_of_syncBarrier`:
  `Computational.RuntimeBudget`-indexed concrete and asymptotic emulation of `fsfeCircuitFamily`.
* `execCap_maliciousGMWCircuitFamilyWordProtocol_of_cost`,
  `maliciousGMWCircuitFamilyWord_execCut_dummy_witness_of_syncBarrier`,
  `maliciousGMWCircuitFamilyWord_execCut_admissible_witness_of_syncBarrier`,
  `maliciousGMWCircuitFamilyWord_emulatesOn_execCut_admissible_of_syncBarrier`,
  `isPPT_ideal_exec_maliciousGMWCircuitFamilyWord_of_cost`,
  `isPPT_real_exec_maliciousGMWCircuitFamilyWord_of_cost`: real-side execution cap, emulation into
  the `Computational.Profile.execCut` target, and steadiness-free strict-PPT output laws of both
  untruncated executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22):
  UC emulation and hybrid composition framework context, adapted here to this library's
  static-corruption pull-based word-port framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe` and `fsfeCircuitFamily`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705-706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3-7.5.4 (pp. 708-728) treat malicious multi-party security
  with abort via the GMW zero-knowledge compiler (this construction instead authenticates shares via
  committed homomorphic correlations).
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]: multi-party Boolean-circuit
  evaluation background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Port, composed protocol, simulator, and UC profiles -/

/-- Statically routed real-world network word port of `maliciousGMWCircuitFamilyWordProtocol`,
pairing `sfeFamilyPartyPort n` with the outer `Unit` hybrid channel and `authGMWRealNetPort n`. -/
noncomputable abbrev maliciousGMWCircuitFamilyWordRealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWRealR n)) :=
  WordPort.sum (sfeFamilyPartyPort n)
    (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWRealNetPort n))

/-- Library construction (no cited definition; intermediate step of `#1212`): computable uniform
circuit-family `n`-party malicious GMW protocol over local ideal `(fMultiHComWord, fHComMulWord)`,
composing `maliciousGMWCircuitFamilyHybrid n wIn wOut C` with
`authGMWWordProtocol n (gmwCircuitFamilyCap n wIn wOut C)`. Uniform circuit-family counterpart of
`maliciousGMWWordProtocol`; inherits the monolithic synchronous `AuthGMWNetQ.finalizeWire` and
`Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers and shared public transcript
`AuthGMWWordState.HybridState.pub` of `authGMWHybridWord`. -/
@[expose] def maliciousGMWCircuitFamilyWordProtocol (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) :=
  compose (maliciousGMWCircuitFamilyHybrid n wIn wOut C)
    (authGMWWordProtocol n (gmwCircuitFamilyCap n wIn wOut C))

/-- Library construction (no cited definition; intermediate step of `#1212`): computable
straight-line dummy-adversary simulator for `maliciousGMWCircuitFamilyWordProtocol` against
`fsfeCircuitFamily`, layering `maliciousGMWCircuitFamilySim` over `hybridSim` of `authGMWSimWord`
at capacity `gmwCircuitFamilyCap n wIn wOut C`. -/
@[expose] def maliciousGMWCircuitFamilyWordSim (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    Adversary n
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWRealR n))
      (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n) :=
  compSim (maliciousGMWCircuitFamilySim n wIn wOut C)
    (hybridSim (authGMWSimWord n (gmwCircuitFamilyCap n wIn wOut C)))

/-- Library construction (no cited definition; intermediate step of `#1212`): asymptotic source
profile of `maliciousGMWCircuitFamilyWordProtocol` over control port `ctl`, restricting adversaries
to `SteadyAdversaryAdmissible` (`#5293`) and imposing no extra tester predicate beyond strict PPT.
-/
@[expose] noncomputable def maliciousGMWCircuitFamilyWordSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) AdvQ AdvR where
  network := maliciousGMWCircuitFamilyWordRealNetPort n
  adversary := SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyWordRealNetPort n) ctl
  tester _ _ _ := True

/-- Library construction (no cited definition; intermediate step of `#1212`):
`Computational.RuntimeBudget`-indexed form of `maliciousGMWCircuitFamilyWordSource n ctl` with
reply-cap floor `0` (`#5293`, `#10521`, `#11047`). -/
@[expose] noncomputable def maliciousGMWCircuitFamilyWordRuntimeSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) AdvQ AdvR
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
    (maliciousGMWCircuitFamilyWordSource n ctl) (fun _ => 0)

/-- Library construction (no cited definition; intermediate step of `#1212`): hardened source
profile for the `Computational.Profile.execCut` target `maliciousGMWCircuitFamilyExecCutTarget`
(`#10521`). Retains the network port and `SteadyAdversaryAdmissible` adversary class (`#5293`) of
`maliciousGMWCircuitFamilyWordSource n ctl`, and requires
`HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z` of the environment. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyWordExecCutSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) AdvQ AdvR :=
  { maliciousGMWCircuitFamilyWordSource n ctl with
    tester := fun _ _ Z => HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z }

/-- `dummyAdversary` is eligible in `maliciousGMWCircuitFamilyWordSource` (and hence in
`maliciousGMWCircuitFamilyWordExecCutSource`) over `maliciousGMWCircuitFamilyWordRealNetPort n`. -/
theorem maliciousGMWCircuitFamilyWordSource_eligible_dummy (n : ℕ) [NeZero n] :
    (maliciousGMWCircuitFamilyWordSource n
      (maliciousGMWCircuitFamilyWordRealNetPort n)).Eligible
      (maliciousGMWCircuitFamilyWordRealNetPort n) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-! ### Uniform strict PPT for the composed protocol and simulators -/

/-- `maliciousGMWCircuitFamilyWordProtocol n wIn wOut C` is uniform strict PPT for every fixed
`n ≥ 1`, unary-to-unary polynomial-time `wIn`, and polynomial-time computable circuit family `C`
(in the static-corruption, pull-based word-port UC model; not ITM UC [Canetti2020]). -/
theorem maliciousGMWCircuitFamilyWordProtocol_isPPT (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (maliciousGMWCircuitFamilyWordProtocol n wIn wOut C).IsPPT (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWRealNetPort n)) :=
  maliciousGMWCircuitFamilyHybrid_isPPT_compose n C hwIn hC
    (authGMWWordProtocol_isPPT n (computableInPolyTime_gmwCircuitFamilyCap n hwIn hC))

/-- `maliciousGMWCircuitFamilyWordSim n wIn wOut C` is uniform strict PPT over
`sfeFamilyIdealNetPort n` and `maliciousGMWCircuitFamilyWordRealNetPort n` for every fixed `n ≥ 1`
(including `n = 1`), unary-to-unary polynomial-time `wIn`, and polynomial-time computable circuit
family `C`. -/
theorem maliciousGMWCircuitFamilyWordSim_isPPT (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (maliciousGMWCircuitFamilyWordSim n wIn wOut C).IsPPT
      (sfeFamilyIdealNetPort n) (maliciousGMWCircuitFamilyWordRealNetPort n) :=
  isPPT_compSim_maliciousGMWCircuitFamilySim n C hwIn hC _
    ((authGMWSimWord_isPPT n (computableInPolyTime_gmwCircuitFamilyCap n hwIn hC)).hybridSim
      (sfeFamilyPartyPort n) (WordPort.ofDecoder Decoder.unit Decoder.unit))

/-- Every `SteadyAdversaryAdmissible` real-world adversary `A` compiles to the uniform strict-PPT
simulator `compSim (maliciousGMWCircuitFamilyWordSim n wIn wOut C) A` over
`sfeFamilyIdealNetPort n` (`#5293`). -/
theorem isPPT_compSim_maliciousGMWCircuitFamilyWordSim (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) AdvQ AdvR}
    (hA : SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyWordRealNetPort n) ctl A) :
    (compSim (maliciousGMWCircuitFamilyWordSim n wIn wOut C) A).IsPPT
      (sfeFamilyIdealNetPort n) ctl :=
  hA.isPPT_compSim (maliciousGMWCircuitFamilyWordSim_isPPT n C hwIn hC)

/-! ### Pointwise statistical advantage bounds -/

/-- Intermediate step of `#1212` (retains monolithic synchronous `AuthGMWNetQ.finalizeWire` with
direct `i ∈ Cset` branching and implicit input-owner `mpGMWPairLinIn` relay, `Finset.Nonempty`-gated
synchronous `AuthGMWNetQ.abort`, the shared public transcript `AuthGMWWordState.HybridState.pub`,
and local ideal `fMultiHComWord` and pairwise `fHComMulWord` hybrids; pull-based word-port model,
not ITM UC [Canetti2020], and neither `Computational.Realizes` nor `Computational.BoundedEmulation`;
`#1212` remains open): for every `n : ℕ` (including `n = 0` and `n = 1`), arbitrary (possibly
non-uniform) circuit family `C`, static corruption set `Cset`, arbitrary (possibly unbounded)
environment `Z`, security parameter `κ`, and auxiliary input `z`, the distinguishing advantage
between `maliciousGMWCircuitFamilyWordProtocol` with `dummyAdversary` and `fsfeCircuitFamily` with
`maliciousGMWCircuitFamilyWordSim` is at most
`gmwCircuitFamilyCap n wIn wOut C κ * (Cset.card * (n - Cset.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)`.
Vanishes when `Cset = ∅` or `Cset = Finset.univ` (hence for all `n ≤ 1`). -/
theorem advantage_maliciousGMWCircuitFamilyWord_dummy_le (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWRealR n)))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyWordProtocol n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol
        (dummyAdversary n _ _) (maliciousGMWCircuitFamilyWordSim n wIn wOut C) Cset Z κ z ≤
      (gmwCircuitFamilyCap n wIn wOut C κ : ℝ≥0) *
        ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  refine le_trans ?_ (advantage_authGMWWord_dummy_le n (gmwCircuitFamilyCap n wIn wOut C) Cset
    (absorbHybrid Cset (maliciousGMWCircuitFamilyHybrid n wIn wOut C) Z) κ z)
  rw [← advantage_compose, advantage, advantage,
    maliciousGMWCircuitFamilyWordSim, ← eval_exec_maliciousGMWCircuitFamily_compSim_eq]
  exact le_rfl

/-- Intermediate step of `#1212` (same model boundary as
`advantage_maliciousGMWCircuitFamilyWord_dummy_le`; `#1212` remains open): for every `n : ℕ`
(including `n = 0` and `n = 1`), arbitrary (possibly non-uniform) circuit family `C`, arbitrary
(possibly unbounded) adversary `A`, static corruption set `Cset`, arbitrary (possibly unbounded)
environment `Z`, security parameter `κ`, and auxiliary input `z`,
`maliciousGMWCircuitFamilyWordProtocol` under `A` is within
`gmwCircuitFamilyCap n wIn wOut C κ * (Cset.card * (n - Cset.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)` of
`fsfeCircuitFamily` under `compSim (maliciousGMWCircuitFamilyWordSim n wIn wOut C) A`. No runtime,
uniformity, or hardness premise is needed. -/
theorem advantage_maliciousGMWCircuitFamilyWord_compSim_le (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyWordProtocol n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol A
        (compSim (maliciousGMWCircuitFamilyWordSim n wIn wOut C) A) Cset Z κ z ≤
      (gmwCircuitFamilyCap n wIn wOut C κ : ℝ≥0) *
        ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
  (advantage_compSim ..).trans_le
    (advantage_maliciousGMWCircuitFamilyWord_dummy_le n wIn wOut C Cset _ κ z)

/-! ### Concrete `RuntimeBudget`-indexed and asymptotic emulation steps -/

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains monolithic synchronous
`AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers and shared
public transcript `AuthGMWWordState.HybridState.pub` over local ideal `fMultiHComWord` and pairwise
`fHComMulWord` hybrids, and leaves `maliciousGMWCircuitFamilyRuntimeTarget` uncapped without
`Computational.ExecCap` `#10521`; `RuntimeBudget` bounds only `(Z, draw)` `#11047`; constant `n ≥ 1`
`#5285`, static corruption, pull-based word-port model; `#1212` remains open):
`Computational.RuntimeBudget`-indexed `Computational.ConcreteWitness` pairing `dummyAdversary`
directly with `maliciousGMWCircuitFamilyWordSim n wIn wOut C` against `fsfeCircuitFamily`, with
identity budget map and statistical error `authGMWWordErr n (gmwCircuitFamilyCap n wIn wOut C) κ`.
-/
theorem maliciousGMWCircuitFamilyWord_dummy_concreteWitness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyWordRuntimeSource n (maliciousGMWCircuitFamilyWordRealNetPort n))
      (maliciousGMWCircuitFamilyRuntimeTarget n (maliciousGMWCircuitFamilyWordRealNetPort n))
      (maliciousGMWCircuitFamilyWordProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilyWordSim n wIn wOut C)
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCircuitFamilyCap n wIn wOut C) κ) where
  eligible := ⟨maliciousGMWCircuitFamilyWordSim_isPPT n C hwIn hC, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ Cset Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (advantage_maliciousGMWCircuitFamilyWord_dummy_le n wIn wOut C Cset Z κ z).trans
      (corruptErr_le_authGMWWordErr _ Cset κ)

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains monolithic synchronous
`AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers and shared
public transcript `AuthGMWWordState.HybridState.pub` over local ideal `fMultiHComWord` and pairwise
`fHComMulWord` hybrids, restricts general adversaries to `SteadyAdversaryAdmissible` `#5293`, and
leaves `maliciousGMWCircuitFamilyRuntimeTarget` uncapped without `Computational.ExecCap` `#10521`;
`RuntimeBudget` bounds only `(Z, draw)` `#11047`; constant `n ≥ 1` `#5285`, static corruption,
pull-based word-port model; `#1212` remains open): `Computational.RuntimeBudget`-indexed
`Computational.ConcreteWitness` pairing any eligible adversary `A` with
`compSim (maliciousGMWCircuitFamilyWordSim n wIn wOut C) A` against `fsfeCircuitFamily`, with
identity budget map and statistical error `authGMWWordErr n (gmwCircuitFamilyCap n wIn wOut C) κ`.
-/
theorem maliciousGMWCircuitFamilyWord_concreteWitness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) AdvQ AdvR}
    (hA : (maliciousGMWCircuitFamilyWordSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyWordRuntimeSource n ctl)
      (maliciousGMWCircuitFamilyRuntimeTarget n ctl)
      (maliciousGMWCircuitFamilyWordProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilyWordSim n wIn wOut C) A)
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCircuitFamilyCap n wIn wOut C) κ) where
  eligible := ⟨isPPT_compSim_maliciousGMWCircuitFamilyWordSim n C hwIn hC hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ Cset Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (advantage_maliciousGMWCircuitFamilyWord_compSim_le n wIn wOut C A Cset Z κ z).trans
      (corruptErr_le_authGMWWordErr _ Cset κ)

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains monolithic synchronous
`AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers and shared
public transcript `AuthGMWWordState.HybridState.pub` over local ideal `fMultiHComWord` and pairwise
`fHComMulWord` hybrids, restricts general adversaries to `SteadyAdversaryAdmissible` `#5293`, and
leaves `maliciousGMWCircuitFamilyRuntimeTarget` uncapped without `Computational.ExecCap` `#10521`;
`RuntimeBudget` bounds only `(Z, draw)` `#11047`; constant `n ≥ 1` `#5285`, static corruption,
pull-based word-port model; `#1212` remains open): `Computational.RuntimeBudget`-indexed
`Computational.ConcreteEmulates` of `fsfeCircuitFamily` over any control port `ctl`, with identity
budget map and adversary-uniform statistical error
`authGMWWordErr n (gmwCircuitFamilyCap n wIn wOut C) κ`. -/
theorem maliciousGMWCircuitFamilyWord_concreteEmulates_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteEmulates
      (maliciousGMWCircuitFamilyWordRuntimeSource n ctl)
      (maliciousGMWCircuitFamilyRuntimeTarget n ctl)
      (maliciousGMWCircuitFamilyWordProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCircuitFamilyCap n wIn wOut C) κ) :=
  fun _ hA => ⟨_, maliciousGMWCircuitFamilyWord_concreteWitness_of_syncBarrier n C hwIn hC ctl hA⟩

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains monolithic synchronous
`AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers and shared
public transcript `AuthGMWWordState.HybridState.pub` over local ideal `fMultiHComWord` and pairwise
`fHComMulWord` hybrids, and leaves `maliciousGMWCircuitFamilyTarget` uncapped without
`Computational.ExecCap` `#10521`; constant `n ≥ 1` `#5285`, static corruption, uniform strict-PPT
auxiliary-input samplers, pull-based word-port model; `#1212` remains open): asymptotic uniform
strict-PPT `Computational.Witness` pairing `dummyAdversary` directly with
`maliciousGMWCircuitFamilyWordSim n wIn wOut C` over `maliciousGMWCircuitFamilyWordRealNetPort n`.
No `SteadyAdversaryAdmissible` premise is required. -/
theorem maliciousGMWCircuitFamilyWord_dummy_witness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.Witness (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyWordRealNetPort n)
      (maliciousGMWCircuitFamilyWordSource n (maliciousGMWCircuitFamilyWordRealNetPort n))
      (maliciousGMWCircuitFamilyTarget n _ _)
      (maliciousGMWCircuitFamilyWordProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilyWordSim n wIn wOut C) :=
  (maliciousGMWCircuitFamilyWord_dummy_concreteWitness_of_syncBarrier n C hwIn
    hC).toWitness_runtime (.const 0) fun _ _ =>
      negligible_authGMWWordErr n (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hC)

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains monolithic synchronous
`AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers and shared
public transcript `AuthGMWWordState.HybridState.pub` over local ideal `fMultiHComWord` and pairwise
`fHComMulWord` hybrids, restricts general adversaries to `SteadyAdversaryAdmissible` `#5293`, and
leaves `maliciousGMWCircuitFamilyTarget` uncapped without `Computational.ExecCap` `#10521`; constant
`n ≥ 1` `#5285`, static corruption, uniform strict-PPT auxiliary-input samplers, pull-based
word-port model; `#1212` remains open): asymptotic uniform strict-PPT `Computational.Witness`
pairing any eligible adversary `A` with `compSim (maliciousGMWCircuitFamilyWordSim n wIn wOut C) A`
over any control port `ctl`. -/
theorem maliciousGMWCircuitFamilyWord_witness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) AdvQ AdvR}
    (hA : (maliciousGMWCircuitFamilyWordSource n ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyWordSource n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyWordProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilyWordSim n wIn wOut C) A) :=
  (maliciousGMWCircuitFamilyWord_concreteWitness_of_syncBarrier n C hwIn hC ctl
    hA).toWitness_runtime (.const 0) fun _ _ =>
      negligible_authGMWWordErr n (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hC)

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains monolithic synchronous
`AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers and shared
public transcript `AuthGMWWordState.HybridState.pub` over local ideal `fMultiHComWord` and pairwise
`fHComMulWord` hybrids, restricts general adversaries to `SteadyAdversaryAdmissible` `#5293`, and
leaves `maliciousGMWCircuitFamilyTarget` uncapped without `Computational.ExecCap` `#10521`; constant
`n ≥ 1` `#5285`, static corruption, uniform strict-PPT auxiliary-input samplers, pull-based
word-port model; `#1212` remains open): asymptotic uniform strict-PPT `Computational.EmulatesOn` of
`fsfeCircuitFamily` by `maliciousGMWCircuitFamilyWordProtocol` over any control port `ctl`, with
zero computational hardness assumptions. -/
theorem maliciousGMWCircuitFamilyWord_emulatesOn_admissible_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyWordSource n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyWordProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  (maliciousGMWCircuitFamilyWord_concreteEmulates_of_syncBarrier n C hwIn hC
    ctl).toEmulatesOn_runtime (.const 0) fun _ _ =>
      negligible_authGMWWordErr n (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hC)

/-! ### Execution caps, `Profile.execCut` emulation, and closed execution PPT -/

/-- Real-side `Computational.ExecCap` of `maliciousGMWCircuitFamilyWordProtocol` for every
strict-PPT, `AdversaryRequestCostBounded` adversary `A` (`SteadyAdversaryAdmissible` is not needed)
and every `HasPolyRequestCost` environment `Z` (strict PPT of `Z` is not needed, for any corruption
set; `#10521`). Assumes the uniformity premises of `maliciousGMWCircuitFamilyWordProtocol_isPPT` to
discharge `Computational.ProtocolCap` via `Machine.IsPPTFamily.replyCapOn_of_cost`. -/
theorem execCap_maliciousGMWCircuitFamilyWordProtocol_of_cost (n : ℕ) [NeZero n]
    {wIn wOut : ℕ → ℕ} (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) AdvQ AdvR}
    (hA : A.IsPPT (maliciousGMWCircuitFamilyWordRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyWordRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWRealNetPort n))
      ctl (maliciousGMWCircuitFamilyWordProtocol n wIn wOut C) A Cset Z :=
  have hrouter := (maliciousGMWCircuitFamilyWordProtocol_isPPT n C hwIn hC).corruptRouter
    (WordPort.computable_partyIndex sfeFamilyInputPort)
  ⟨hA.liftAdversary.replyCapOn_of_cost Cset Z hZ, hrouter.replyCapOn_of_cost Cset _
    (hasPolyRequestCost_absorbAdversary _ _ _ hcostA Cset Z hZ)⟩

private theorem execCut_of_witness (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) AdvQ AdvR}
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    (w : Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyWordSource n ctl) (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyWordProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol A S) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyWordExecCutSource n ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyWordProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol A S where
  eligible := w.eligible
  carry Cset _ hZ := ⟨hZ.1, execCap_fsfeCircuitFamily_of_cost n C
    (polynomiallyBounded_gmwCircuitFamily_wOut n hC) w.eligible.1 Cset hZ.2⟩
  close Cset Z hZ := w.close Cset Z ⟨hZ.1, trivial⟩

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains monolithic synchronous
`AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers and shared
public transcript `AuthGMWWordState.HybridState.pub` over local ideal `fMultiHComWord` and pairwise
`fHComMulWord` hybrids; environments restricted to `HasPolyRequestCost` `#10521`; constant `n ≥ 1`
`#5285`, static corruption, pull-based word-port model; `#1212` remains open):
`maliciousGMWCircuitFamilyWordSim n wIn wOut C` simulates `dummyAdversary` into the
`Computational.Profile.execCut` target `maliciousGMWCircuitFamilyExecCutTarget`. No
`SteadyAdversaryAdmissible` premise is required. -/
theorem maliciousGMWCircuitFamilyWord_execCut_dummy_witness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.Witness (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyWordRealNetPort n)
      (maliciousGMWCircuitFamilyWordExecCutSource n (maliciousGMWCircuitFamilyWordRealNetPort n))
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C
        (maliciousGMWCircuitFamilyWordRealNetPort n))
      (maliciousGMWCircuitFamilyWordProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilyWordSim n wIn wOut C) :=
  execCut_of_witness n hC
    (maliciousGMWCircuitFamilyWord_dummy_witness_of_syncBarrier n C hwIn hC)

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains monolithic synchronous
`AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers and shared
public transcript `AuthGMWWordState.HybridState.pub` over local ideal `fMultiHComWord` and pairwise
`fHComMulWord` hybrids; `SteadyAdversaryAdmissible` source `#5293` and `HasPolyRequestCost`
environments `#10521`; constant `n ≥ 1` `#5285`, static corruption, pull-based word-port model;
`#1212` remains open): `compSim (maliciousGMWCircuitFamilyWordSim n wIn wOut C) A` simulates every
eligible adversary `A` into the `Computational.Profile.execCut` target
`maliciousGMWCircuitFamilyExecCutTarget`. -/
theorem maliciousGMWCircuitFamilyWord_execCut_admissible_witness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) AdvQ AdvR}
    (hA : (maliciousGMWCircuitFamilyWordExecCutSource n ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyWordExecCutSource n ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyWordProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilyWordSim n wIn wOut C) A) :=
  execCut_of_witness n hC
    (maliciousGMWCircuitFamilyWord_witness_of_syncBarrier n C hwIn hC ctl hA)

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains monolithic synchronous
`AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers and shared
public transcript `AuthGMWWordState.HybridState.pub` over local ideal `fMultiHComWord` and pairwise
`fHComMulWord` hybrids; `SteadyAdversaryAdmissible` source `#5293` and `HasPolyRequestCost`
environments `#10521`; constant `n ≥ 1` `#5285`, static corruption, pull-based word-port model;
`#1212` remains open): `Computational.EmulatesOn` of `fsfeCircuitFamily` by
`maliciousGMWCircuitFamilyWordProtocol` into `maliciousGMWCircuitFamilyExecCutTarget`, whose tests
require the untruncated ideal execution to stay within `Computational.ExecCap` (`#10521`). -/
theorem maliciousGMWCircuitFamilyWord_emulatesOn_execCut_admissible_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyWordExecCutSource n ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyWordProtocol n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  fun _ hA => ⟨_, maliciousGMWCircuitFamilyWord_execCut_admissible_witness_of_syncBarrier n C
    hwIn hC ctl hA⟩

/-- The untruncated ideal execution of `fsfeCircuitFamily` with
`compSim (maliciousGMWCircuitFamilyWordSim n wIn wOut C) A` has a uniform strict-PPT output law in
`(1^κ, z)` for every strict-PPT `AdversaryRequestCostBounded` adversary `A` and every strict-PPT
`HasPolyRequestCost` environment `Z` (`#10521`; word-port model, not ITM UC [Canetti2020]).
`SteadyAdversaryAdmissible` is not needed, for any corruption set: `A` is absorbed into `Z` via
`exec_compSim` and `Environment.IsPPT.absorbAdversary_of_reachable`, so the composed simulator
itself need not be strict PPT. -/
theorem isPPT_ideal_exec_maliciousGMWCircuitFamilyWord_of_cost (n : ℕ) [NeZero n]
    {wIn wOut : ℕ → ℕ} (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) AdvQ AdvR}
    (hA : A.IsPPT (maliciousGMWCircuitFamilyWordRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyWordRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fsfeCircuitFamily n wIn wOut C).toProtocol
      (compSim (maliciousGMWCircuitFamilyWordSim n wIn wOut C) A) Cset Z κ z) := by
  have hS := maliciousGMWCircuitFamilyWordSim_isPPT n C hwIn hC
  have hcaps := execCap_fsfeCircuitFamily_of_cost n C
    (polynomiallyBounded_gmwCircuitFamily_wOut n hC) hS Cset
    (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyWordRealNetPort n) ctl hcostA Cset Z hcostZ)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex sfeFamilyInputPort)
    (fsfeCircuitFamily_isPPT n C (ComputableInPolyTime.unary_to_binary.comp hwIn) hC).toProtocol
    hS (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := sfeFamilyPartyPort n)).replyCapOn_of_cost Cset Z hcostZ))
    Cset hcaps.1 hcaps.2

/-- The untruncated real execution of `maliciousGMWCircuitFamilyWordProtocol` (over local ideal
`fMultiHComWord` and pairwise `fHComMulWord` hybrids, retaining the synchronous
`AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers and shared
public transcript `AuthGMWWordState.HybridState.pub`) has a uniform strict-PPT output law in
`(1^κ, z)` for every strict-PPT `AdversaryRequestCostBounded` adversary `A` and every strict-PPT
`HasPolyRequestCost` environment `Z` (`#10521`; word-port model, not ITM UC [Canetti2020]).
`SteadyAdversaryAdmissible` is not needed, for any corruption set. -/
theorem isPPT_real_exec_maliciousGMWCircuitFamilyWord_of_cost (n : ℕ) [NeZero n]
    {wIn wOut : ℕ → ℕ} (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) AdvQ AdvR}
    (hA : A.IsPPT (maliciousGMWCircuitFamilyWordRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyWordRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z =>
      exec (maliciousGMWCircuitFamilyWordProtocol n wIn wOut C) A Cset Z κ z) :=
  have hcaps := execCap_maliciousGMWCircuitFamilyWordProtocol_of_cost n C hwIn hC hA hcostA
    Cset hcostZ
  isPPT_exec_of_reachable (WordPort.computable_partyIndex sfeFamilyInputPort)
    (maliciousGMWCircuitFamilyWordProtocol_isPPT n C hwIn hC) hA hZ Cset hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
