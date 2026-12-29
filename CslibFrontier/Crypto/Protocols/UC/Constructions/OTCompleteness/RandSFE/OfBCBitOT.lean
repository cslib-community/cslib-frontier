/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfBCBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Realize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Compose
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate

/-!
# Randomized Circuit-Family SFE over Explicit Broadcast and Bit OT

Composes the coin-sharing protocol `randSFEHybrid` with the malicious GMW protocol
`maliciousGMWCircuitFamilyProtocolOfBCBitOT` for the circuit family `xorRandCircuit`. The result
emulates `fsfeRandCircuitFamily`, uniform randomized Boolean circuit-family SFE with abort, for
every static corruption set. Its only ideal subroutines are local instances of explicit broadcast
`fMultiBCWord` and of bit OT `fot Bool` (`randSFEProtocolOfBCBitOT_eq_compose`): there is no ideal
signature or commitment and no shared broadcast transcript.

The sibling modules treat the same functionality over other hybrids. `OfBitOT` publishes messages on
an implicit broadcast that is part of the protocol state; here broadcast is an ideal functionality
that the simulator emulates. `OfDolevStrong` replaces broadcast by a protocol over synchronous
signatures and therefore bounds the number of corrupted parties; here no threshold is needed.

## Error and calls

The coin-sharing step is exact, so the error `randSFEOfBCBitOTErr` is that of the deterministic
protocol. A party activation of `randSFEHybrid` makes at most one external call and private coins
are not charged (`ProbOracleComp.IsQueryBounded`), so the number `q` of external calls is unchanged.

* If the corruption set is downward closed, the error does not depend on the number of calls.
* If no party is corrupted, only the `pairCount n` committed-AND soundness terms remain.
* If every party is corrupted, or `n ≤ 1`, the simulation is exact.

The profiles with an execution cap drop the bound on calls: a polynomial bound on the request cost
of the environment (`HasPolyRequestCost`) bounds its calls on the support of every strict-PPT
sampler of auxiliary inputs.

## Model boundary

Every result is an intermediate step toward `#1212` (supporting `#5285` and `#10521`), neither
unrestricted `Computational.Realizes` nor `Computational.BoundedEmulation`. The suffix
`_of_syncBarrier` marks the stand-ins inherited from `maliciousGMWCircuitFamilyProtocolOfBCBitOT`,
which are documented in its module:

* Synchronous barriers are not realized by a subroutine: `AuthGMWNetQ.finalizeWire`,
  `AuthGMWNetQ.abort`, and the slot-`1` `MultiHComNetQ.abort` are monolithic activations that branch
  on the corruption set.
* Broadcast is an ideal subroutine and is not realized from point-to-point channels.
  Point-to-point channels are authenticated inline.
* All ideal subroutines are local, not global. Bit OT is used in nested dynamic sessions in both
  directions for each unordered pair of parties.
* The number `n` of parties is a fixed constant, there is one session, corruption is static, and the
  model is the pull-based uniform strict-PPT word-port model of this library. No equivalence with
  interactive Turing machine UC [Canetti2020] is claimed. Ports, profiles, strict-PPT certificates,
  and emulation need `n ≥ 1`; the pointwise bounds hold for every `n` and every circuit family.
* Source profiles require `SteadyAdversaryAdmissible` (`#5293`). The pointwise bounds hold for all
  adversaries, and the execution cap and closed output laws need only strict PPT and
  `AdversaryRequestCostBounded`. `HasPolyRequestCost` bounds requests over all reply sequences
  (`#10521`), and `Computational.Close` quantifies over uniform strict-PPT samplers.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:

* `RandSFEOfBCBitOTNetQ`, `RandSFEOfBCBitOTNetR`, `randSFEOfBCBitOTNetPort`,
  `randSFEOfBCBitOTRealNetPort`: network types and word ports.
* `randSFEProtocolOfBCBitOT`, `randSFESimOfBCBitOT`, `randSFEOfBCBitOTErr`: protocol, simulator, and
  error. The protocol and the simulator are computable.
* `randSFEOfBCBitOTSource`, `randSFEOfBCBitOTCallSource`, `randSFEOfBCBitOTExecCutSource`,
  `randSFEOfBCBitOTExecCutCallSource`: asymptotic and call-indexed UC source profiles, without and
  with a bound on the request cost of the environment.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `randSFEProtocolOfBCBitOT_eq_compose`: the protocol in terms of its ideal subroutines.
* `advantage_randSFEOfBCBitOT_compSim_le`, `advantage_randSFEOfBCBitOT_compSim_le_of_exact`,
  `advantage_randSFEOfBCBitOT_compSim_le_of_empty`, `eval_exec_randSFEOfBCBitOT_eq_of_univ`,
  `eval_exec_randSFEOfBCBitOT_eq_of_le_one`, `negligible_randSFEOfBCBitOTErr`: advantage bounds and
  exact cases.
* `randSFEOfBCBitOTSource_eligible_dummy`, `randSFEProtocolOfBCBitOT_isPPT`,
  `randSFESimOfBCBitOT_isPPT`: eligibility of the dummy adversary and strict-PPT certificates.
* `randSFEOfBCBitOT_concreteWitness_of_syncBarrier`,
  `randSFEOfBCBitOT_concreteEmulates_of_syncBarrier`,
  `randSFEOfBCBitOT_emulatesOn_of_syncBarrier`: emulation into the target without a cap.
* `randSFEOfBCBitOT_execCut_concreteWitness_of_syncBarrier`,
  `randSFEOfBCBitOT_execCut_concreteEmulates_of_syncBarrier`,
  `randSFEOfBCBitOT_emulatesOn_execCut_of_syncBarrier`: emulation into the target with an execution
  cap.
* `execCap_randSFEProtocolOfBCBitOT_of_cost`, `isPPT_real_exec_randSFEOfBCBitOT_of_cost`,
  `isPPT_ideal_exec_randSFEOfBCBitOT_of_cost`: execution cap and strict-PPT output laws of the
  untruncated executions.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: emulation and
  composition, as context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin
  shares; Sections 7.5.3–7.5.4: malicious multi-party security background.
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]: multi-party circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, protocol, simulator, and UC profiles -/

/-- Raw network queries of `randSFEProtocolOfBCBitOT`. -/
abbrev RandSFEOfBCBitOTNetQ (n : ℕ) : Type :=
  Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealQ n)

/-- Raw network replies of `randSFEProtocolOfBCBitOT`. -/
abbrev RandSFEOfBCBitOTNetR (n : ℕ) : Type :=
  Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealR n)

/-- Word port of the raw network of `randSFEProtocolOfBCBitOT`. -/
noncomputable abbrev randSFEOfBCBitOTNetPort (n : ℕ) [NeZero n] :
    WordPort (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
    (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n)

/-- Word port of the network of `randSFEProtocolOfBCBitOT` behind the corruption router. -/
noncomputable abbrev randSFEOfBCBitOTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfBCBitOTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBCBitOTNetR n)) :=
  WordPort.sum (sfeFamilyPartyPort n) (randSFEOfBCBitOTNetPort n)

/-- Library construction (no cited definition): the coin-sharing protocol over malicious GMW for
`xorRandCircuit`, whose only ideal subroutines are local explicit broadcast `fMultiBCWord` and local
bit OT `fot Bool`. It inherits the synchronous barriers of
`maliciousGMWCircuitFamilyProtocolOfBCBitOT` (`#1212`). -/
@[expose] def randSFEProtocolOfBCBitOT (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) :=
  compose (randSFEHybrid n wRand)
    (maliciousGMWCircuitFamilyProtocolOfBCBitOT n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C))

/-- Library construction (no cited definition): the straight-line simulator of
`randSFEProtocolOfBCBitOT`. If some party is honest it layers the coin-sharing simulator over that
of malicious GMW, and otherwise it runs the protocol locally. -/
@[expose] def randSFESimOfBCBitOT (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) :
    Adversary n (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfBCBitOTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBCBitOTNetR n))
      (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) :=
  fullCorruptionSim (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
    (compSim (randSFEHonestSim n wIn wRand)
      (hybridSim (maliciousGMWCircuitFamilySimOfBCBitOT n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C))))

/-- Statistical error of `randSFEProtocolOfBCBitOT` when `q` external calls enter the composition:
the error of the deterministic protocol for `xorRandCircuit` at the same number of calls. -/
@[expose] noncomputable def randSFEOfBCBitOTErr (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) (κ q : ℕ) : ℝ≥0 :=
  authGMWOfBCBitOTErr n
    (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C)) κ
    (maliciousGMWCircuitFamilyComposeCalls n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C) κ q)

/-- Asymptotic source profile of `randSFEProtocolOfBCBitOT`: `SteadyAdversaryAdmissible`
adversaries (`#5293`), and a polynomial bound on the number of external calls unless the corruption
set is downward closed (`#10521`). There is no corruption threshold. -/
@[expose] noncomputable def randSFEOfBCBitOTSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR where
  network := randSFEOfBCBitOTRealNetPort n
  adversary := SteadyAdversaryAdmissible (randSFEOfBCBitOTRealNetPort n) ctl
  tester A Cset Z := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∃ pZ : Polynomial ℕ, ∀ κ z,
      ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) (pZ.eval κ)

/-- `randSFEOfBCBitOTSource` indexed by the number of external calls. -/
@[expose] def randSFEOfBCBitOTCallSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR ℕ where
  adversary := (randSFEOfBCBitOTSource n ctl).Eligible ctl
  tester κ q A Cset Z draw := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

/-- Source profile for the target with an execution cap (`#10521`): environments need a
polynomially bounded request cost and no bound on calls. -/
@[expose] noncomputable def randSFEOfBCBitOTExecCutSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR :=
  { randSFEOfBCBitOTSource n ctl with
    tester := fun _ _ Z => HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z }

/-- `randSFEOfBCBitOTCallSource` restricted to the tests of `randSFEOfBCBitOTExecCutSource`
(`#10521`). -/
@[expose] def randSFEOfBCBitOTExecCutCallSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR ℕ where
  adversary := (randSFEOfBCBitOTExecCutSource n ctl).Eligible ctl
  tester κ q A Cset Z draw :=
    (randSFEOfBCBitOTExecCutSource n ctl).Tests (sfeFamilyPartyPort n) ctl A Cset Z ∧
      (randSFEOfBCBitOTCallSource n ctl).tester κ q A Cset Z draw

/-- `dummyAdversary` is eligible in `randSFEOfBCBitOTSource`, and definitionally in
`randSFEOfBCBitOTExecCutSource`. -/
theorem randSFEOfBCBitOTSource_eligible_dummy (n : ℕ) [NeZero n] :
    (randSFEOfBCBitOTSource n (randSFEOfBCBitOTRealNetPort n)).Eligible
      (randSFEOfBCBitOTRealNetPort n) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-! ### Composition equality, statistical bounds, and exact cases -/

section Pointwise

variable (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))

/-- `randSFEProtocolOfBCBitOT` with all compositions expanded, for every `n` (including `0`) and
every circuit family. The ideal subroutines are two local instances of `fMultiBCWord`, one for the
authenticated wires and one for the commitments, and the bit OT inside `multiHComPairSubsOfBitOT`
and `hComMulWordProtocolOfBitOT`. -/
theorem randSFEProtocolOfBCBitOT_eq_compose :
    let wAug : ℕ → ℕ := fun κ => wIn κ + wRand κ
    let C' := xorRandCircuit n wIn wRand wOut C
    let cap := gmwCircuitFamilyCap n wAug wOut C'
    randSFEProtocolOfBCBitOT n wIn wRand wOut C =
      compose (randSFEHybrid n wRand)
        (compose (maliciousGMWCircuitFamilyHybrid n wAug wOut C')
          (composeHetFamily (authGMWHybridWordOfBC n cap)
            (singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
              (fMultiBCWord n (authGMWBCCap n cap) multiBCBitMsgCap).toProtocol
              (singleSlotProto (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n)
                (composeHetFamily (multiHComHybridWordOfBC n (authGMWMultiCap n cap))
                  (singleSlotProto (SubIn := MultiHComBCSubIn n) (SubOut := MultiHComBCSubOut n)
                    (fMultiBCWord n (multiHComBCCap n (authGMWMultiCap n cap))
                      multiHComBCMsgCap).toProtocol
                    (multiHComPairSubsOfBitOT n (authGMWMultiCap n cap))))
                fun e => (hComMulWordProtocolOfBitOT (authGMWPairCap cap)).embedPair
                  (pair0 e) (pair1 e) (pair0_ne_pair1 e))))) :=
  rfl

variable {AdvQ AdvR : Type}
  (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR)

/-- Intermediate step toward `#1212` (for the synchronous-barrier protocol of the module docstring):
an adversary and environment that make `q` external calls in total distinguish
`randSFEProtocolOfBCBitOT` from `fsfeRandCircuitFamily` with advantage at most
`randSFEOfBCBitOTErr`. This holds for every corruption set, number of parties, and circuit family,
and for unbounded adversaries and environments. -/
theorem advantage_randSFEOfBCBitOT_compSim_le (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ q : ℕ) (z : List Bool)
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Cset Z κ z ≤
      randSFEOfBCBitOTErr n wIn wRand wOut C κ q :=
  advantage_randSFECompose_compSim_le C _ _ A Cset Z κ z fun _ =>
    advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le n _ wOut _ Cset _ κ q z
      (isExtQueryBounded_absorbHybrid_randSFEHybrid n wRand Cset hq)

/-- If the corruption set is downward closed, the bound of `advantage_randSFEOfBCBitOT_compSim_le`
holds without the term that depends on the number of calls, and without a bound on calls. -/
theorem advantage_randSFEOfBCBitOT_compSim_le_of_exact {Cset : Finset (Fin n)}
    (hdown : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ :=
  advantage_randSFECompose_compSim_le C _ _ A Cset Z κ z fun _ =>
    advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le_of_exact n _ wOut _ hdown _ κ z

/-- Without corrupted parties only the `pairCount n` committed-AND soundness terms remain, for every
adversary and environment. Exact simulation is not claimed for `n ≥ 2`. -/
theorem advantage_randSFEOfBCBitOT_compSim_le_of_empty
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
        (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) ∅ Z κ z ≤
      (pairCount n : ℝ≥0) *
        ((mulExtCap (authGMWPairCap (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C))) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  advantage_randSFECompose_compSim_le C _ _ A ∅ Z κ z fun _ =>
    advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le_of_empty_or_univ n _ wOut _ (.inl rfl)
      _ κ z

/-- If every party is corrupted, the simulation is exact for every `n`, adversary, and environment,
because `randSFESimOfBCBitOT` runs the protocol locally. -/
theorem eval_exec_randSFEOfBCBitOT_eq_of_univ
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A Finset.univ Z κ z).eval =
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Finset.univ Z κ z).eval :=
  eval_exec_randSFECompose_eq C _ _ A Finset.univ Z κ z fun h => absurd rfl h

variable {n} in
/-- With at most one party, the simulation is exact for every corruption set, adversary, and
environment. -/
theorem eval_exec_randSFEOfBCBitOT_eq_of_le_one (hn : n ≤ 1) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A Cset Z κ z).eval =
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Cset Z κ z).eval :=
  eval_exec_randSFECompose_eq C _ _ A Cset Z κ z fun _ =>
    eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_dummy_eq_of_le_one hn _ wOut _ Cset _ κ z

end Pointwise

/-- `randSFEOfBCBitOTErr` is negligible for every polynomially bounded number of calls whenever the
compiled circuit-family capacity is polynomially bounded (all `n`, including `0`; no uniformity
assumed). -/
theorem negligible_randSFEOfBCBitOTErr {n : ℕ} {wIn wRand wOut q : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C)))
    (hq : PolynomiallyBounded q) :
    Negligible (fun κ => randSFEOfBCBitOTErr n wIn wRand wOut C κ (q κ)) :=
  negligible_authGMWOfBCBitOTErr n hcap
    (polynomiallyBounded_maliciousGMWCircuitFamilyComposeCalls n _ hcap hq)

section Efficient

variable {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hwRand : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFEOfBCBitOTNetQ n) (RandSFEOfBCBitOTNetR n) AdvQ AdvR}

include hwIn hwRand hC

/-! ### Strict-PPT certificates -/

/-- `randSFEProtocolOfBCBitOT` is uniform strict PPT. -/
theorem randSFEProtocolOfBCBitOT_isPPT :
    (randSFEProtocolOfBCBitOT n wIn wRand wOut C).IsPPT (sfeFamilyPartyPort n)
      (randSFEOfBCBitOTNetPort n) :=
  randSFEHybrid_isPPT_compose n hwRand (maliciousGMWCircuitFamilyProtocolOfBCBitOT_isPPT n _
    (hwIn.unary_add' hwRand) (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))

/-- `randSFESimOfBCBitOT` is uniform strict PPT. -/
theorem randSFESimOfBCBitOT_isPPT :
    (randSFESimOfBCBitOT n wIn wRand wOut C).IsPPT (sfeFamilyIdealNetPort n)
      (randSFEOfBCBitOTRealNetPort n) :=
  isPPT_randSFEComposeSim hwIn hwRand
    (maliciousGMWCircuitFamilyProtocolOfBCBitOT_isPPT n _ (hwIn.unary_add' hwRand)
      (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))
    (maliciousGMWCircuitFamilySimOfBCBitOT_isPPT n _ (hwIn.unary_add' hwRand)
      (computableInPolyTime_xorRandCircuit n hwIn hwRand hC))

/-! ### Emulation into the target without an execution cap -/

/-- Intermediate synchronous-barrier step toward `#1212` (uncapped target, `#10521`):
`randSFESimOfBCBitOT` simulates every eligible adversary with error `randSFEOfBCBitOTErr` for `q`
external calls. -/
theorem randSFEOfBCBitOT_concreteWitness_of_syncBarrier
    (hA : (randSFEOfBCBitOTSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness (randSFEOfBCBitOTCallSource n ctl)
      (maliciousGMWCircuitFamilyCallTarget n ctl)
      (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      A (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A)
      (fun _ q => q) (randSFEOfBCBitOTErr n wIn wRand wOut C) where
  eligible := ⟨hA.2.isPPT_compSim (randSFESimOfBCBitOT_isPPT C hwIn hwRand hC), trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hdown => (advantage_randSFEOfBCBitOT_compSim_le_of_exact n wIn wRand wOut C A hdown Z κ
        z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_randSFEOfBCBitOT_compSim_le n wIn wRand wOut C A Cset Z κ q z (hq z hz)

/-- Intermediate synchronous-barrier step toward `#1212` (uncapped target, `#10521`; not
interactive Turing machine UC): call-indexed emulation of `fsfeRandCircuitFamily` over explicit
broadcast and bit OT, with one error function for all eligible adversaries. -/
theorem randSFEOfBCBitOT_concreteEmulates_of_syncBarrier :
    Computational.ConcreteEmulates (randSFEOfBCBitOTCallSource n ctl)
      (maliciousGMWCircuitFamilyCallTarget n ctl)
      (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (fun _ q => q) (randSFEOfBCBitOTErr n wIn wRand wOut C) :=
  fun _ hA => ⟨_, randSFEOfBCBitOT_concreteWitness_of_syncBarrier C hwIn hwRand hC hA⟩

/-- Intermediate synchronous-barrier step toward `#1212` (uncapped target, `#10521`; not
interactive Turing machine UC): `randSFEProtocolOfBCBitOT` emulates uniform randomized
circuit-family SFE with abort over local explicit broadcast and local bit OT, for every static
corruption set. -/
theorem randSFEOfBCBitOT_emulatesOn_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl (randSFEOfBCBitOTSource n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol := by
  intro A hA
  have w := randSFEOfBCBitOT_concreteWitness_of_syncBarrier C hwIn hwRand hC hA
  have hneg {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :=
    negligible_randSFEOfBCBitOTErr C (polynomiallyBounded_randSFECap C hwIn hwRand hC) hq
  refine ⟨_, w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ draw _ => ?_⟩
  obtain hdown | ⟨pZ, hpZ⟩ := hZ.2
  · exact negligible_of_le (hneg (.const 0)) fun κ => w.bound κ 0 Cset Z draw (.inl hdown)
  · exact negligible_of_le (hneg (q := fun κ => pZ.eval κ) (by fun_prop)) fun κ =>
      w.bound κ (pZ.eval κ) Cset Z draw (.inr fun z _ => hpZ κ z)

/-! ### Emulation into the target with an execution cap, and closed output laws -/

/-- `randSFEOfBCBitOT_concreteWitness_of_syncBarrier` into the target with an execution cap
(`#10521`), for environments with polynomially bounded request cost. -/
theorem randSFEOfBCBitOT_execCut_concreteWitness_of_syncBarrier
    (hA : (randSFEOfBCBitOTExecCutSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness (randSFEOfBCBitOTExecCutCallSource n ctl)
      (randSFEExecCutCallTarget n wIn wRand wOut C ctl)
      (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      A (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A)
      (fun _ q => q) (randSFEOfBCBitOTErr n wIn wRand wOut C) :=
  have w := randSFEOfBCBitOT_concreteWitness_of_syncBarrier C hwIn hwRand hC hA
  { eligible := w.eligible
    carry := fun _ _ Cset _ _ ⟨⟨hZ, hcost⟩, _⟩ => ⟨hZ, execCap_fsfeRandCircuitFamily_of_cost C
      (computable_wOut_of_code n hC).polynomiallyBounded w.eligible.1 Cset hcost⟩
    bound := fun κ q Cset Z draw h => w.bound κ q Cset Z draw h.2 }

/-- `randSFEOfBCBitOT_concreteEmulates_of_syncBarrier` into the target with an execution cap
(`#10521`), for environments with polynomially bounded request cost. -/
theorem randSFEOfBCBitOT_execCut_concreteEmulates_of_syncBarrier :
    Computational.ConcreteEmulates (randSFEOfBCBitOTExecCutCallSource n ctl)
      (randSFEExecCutCallTarget n wIn wRand wOut C ctl)
      (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (fun _ q => q) (randSFEOfBCBitOTErr n wIn wRand wOut C) :=
  fun _ hA => ⟨_, randSFEOfBCBitOT_execCut_concreteWitness_of_syncBarrier C hwIn hwRand hC hA⟩

/-- Intermediate synchronous-barrier step toward `#1212` (environments with `HasPolyRequestCost` and
no bound on calls; not interactive Turing machine UC): `randSFEProtocolOfBCBitOT` emulates
`fsfeRandCircuitFamily` into the target with an execution cap (`#10521`), for every static
corruption set. -/
theorem randSFEOfBCBitOT_emulatesOn_execCut_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl (randSFEOfBCBitOTExecCutSource n ctl)
      (randSFEExecCutTarget n wIn wRand wOut C ctl)
      (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol := by
  intro A hA
  have w := randSFEOfBCBitOT_execCut_concreteWitness_of_syncBarrier C hwIn hwRand hC hA
  refine ⟨_, w.eligible, fun Cset _ hZ => ⟨hZ.1, execCap_fsfeRandCircuitFamily_of_cost C
      (computable_wOut_of_code n hC).polynomiallyBounded w.eligible.1 Cset hZ.2⟩,
    fun Cset Z hZ draw hdraw => ?_⟩
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort n) (randSFEOfBCBitOTRealNetPort n)
      ctl hA.2.requestCostBounded Cset Z hZ.2) hdraw
  exact negligible_of_le (negligible_randSFEOfBCBitOTErr C
      (polynomiallyBounded_randSFECap C hwIn hwRand hC) hq) fun κ =>
    w.bound κ (q κ) Cset Z draw ⟨hZ, .inr (hcalls κ)⟩

variable (hA : A.IsPPT (randSFEOfBCBitOTRealNetPort n) ctl)
  (hcostA : AdversaryRequestCostBounded (randSFEOfBCBitOTRealNetPort n) ctl A)
  (Cset : Finset (Fin n))
  {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}

include hA hcostA

/-- Execution cap of `randSFEProtocolOfBCBitOT`, for every strict-PPT adversary and environment with
polynomially bounded request cost. The adversary need not be steady. -/
theorem execCap_randSFEProtocolOfBCBitOT_of_cost
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n) (randSFEOfBCBitOTNetPort n) ctl
      (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A Cset Z :=
  Computational.execCap_of_cost _ _ _ (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFEProtocolOfBCBitOT_isPPT C hwIn hwRand hC) hA hcostA Cset Z hZ

/-- The output of the untruncated real execution over explicit broadcast and bit OT is a uniform
strict-PPT function of `(1^κ, z)`. The adversary need not be steady. -/
theorem isPPT_real_exec_randSFEOfBCBitOT_of_cost
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFEProtocolOfBCBitOT_isPPT C hwIn hwRand hC) hA hcostA Cset hZ hcostZ

/-- The output of the untruncated ideal execution with `compSim (randSFESimOfBCBitOT …) A` is a
uniform strict-PPT function of `(1^κ, z)`. The adversary is absorbed into the environment and need
not be steady. -/
theorem isPPT_ideal_exec_randSFEOfBCBitOT_of_cost
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) A) Cset Z κ z) :=
  isPPT_ideal_exec_randSFECompose_of_cost C hwIn hwRand hC
    (randSFESimOfBCBitOT_isPPT C hwIn hwRand hC) hA hcostA Cset hZ hcostZ

end Efficient

/-! ### Witnesses -/

/-- Coin flip among `n` parties: no inputs, one hidden random bit, and every party outputs it. -/
private def coinCircuit (n _κ : ℕ) : Circuit Boolean.signature (n * 0 + 1) (n * 1) :=
  Circuit.wiring _ fun _ => 0

/-- Advantage of `Z` against the coin flip among `n` parties over broadcast and bit OT. -/
private noncomputable abbrev coinAdv (n : ℕ) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfBCBitOTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBCBitOTNetR n))) : ℕ → List Bool → ℝ≥0 :=
  advantage (randSFEProtocolOfBCBitOT n (fun _ => 0) (fun _ => 1) (fun _ => 1) (coinCircuit n))
    (fsfeRandCircuitFamily n (fun _ => 0) (fun _ => 1) (fun _ => 1) (coinCircuit n)).toProtocol
    (dummyAdversary n _ _) (compSim (randSFESimOfBCBitOT n (fun _ => 0) (fun _ => 1) (fun _ => 1)
      (coinCircuit n)) (dummyAdversary n _ _)) Cset Z

-- Hidden randomness: the output of every party is the random bit, and the protocol emulates this
-- coin flip among three parties into the capped target. At `κ = 64` an environment with four calls
-- has advantage below `1 / 2` for the corruption set `{1, 2}`, a majority that is not downward
-- closed.
private example {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) (z : List Bool) :
    (∀ (b : Bool) (i : Fin 3),
        randCircuitEval 3 0 1 1 (coinCircuit 3 0) [b] (fun _ => []) i = [b]) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 3) ctl (randSFEOfBCBitOTExecCutSource 3 ctl)
        (randSFEExecCutTarget 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) (coinCircuit 3) ctl)
        (randSFEProtocolOfBCBitOT 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) (coinCircuit 3))
        (fsfeRandCircuitFamily 3 (fun _ => 0) (fun _ => 1) (fun _ => 1)
          (coinCircuit 3)).toProtocol ∧
      ∀ Z, ProbOracleComp.IsQueryBounded (Z 64 z) 4 → coinAdv 3 {1, 2} Z 64 z < 2⁻¹ := by
  refine ⟨by decide, randSFEOfBCBitOT_emulatesOn_execCut_of_syncBarrier _ (.const 0) (.const 1)
    (.const (encOut := Boolean.encCode) (coinCircuit 3 0).code), fun Z hq =>
    (advantage_randSFEOfBCBitOT_compSim_le 3 _ _ _ _ _ _ Z 64 4 z
      (by rwa [absorbAdversary_dummy])).trans_lt ?_⟩
  have hs : (coinCircuit 3 64).size = 0 := rfl
  have hp : (pairList 3).length = 3 := by decide
  simp only [randSFEOfBCBitOTErr, maliciousGMWCircuitFamilyComposeCalls, authGMWOfBCBitOTErr,
    hComMulBitOTOTErr, hComMulOTErr, hComMulOTCalls, hComMulBitOTSlotSimBudget,
    authGMWBCHybridBudget, authGMWHybridBudget, ucAbsorbBound, authGMWOfBitOTBaseErr,
    authGMWBitOTComErr, authGMWOfHCom2OTBaseErr, hComMulOfHCom2Err, authGMWWordErr, authGMWMultiCap,
    authGMWPairCap, mpGMWMultiStride, mpGMWPairStride, mulExtCap, mulSlotStride, mulCheckReps,
    mulOTLen, pairCount, gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, size_xorRandCircuit, hs,
    hp]
  norm_num

-- Boundary cases, for every environment, without a bound on calls: no party, one party, all
-- parties corrupted (exact), and no party corrupted (below `1 / 2` at `κ = 64`).
private example (κ : ℕ) (z : List Bool) :
    (∀ Z, coinAdv 0 ∅ Z κ z = 0) ∧ (∀ Cset Z, coinAdv 1 Cset Z κ z = 0) ∧
      (∀ Z, coinAdv 3 Finset.univ Z κ z = 0) ∧ ∀ Z, coinAdv 3 ∅ Z 64 z < 2⁻¹ := by
  refine ⟨fun Z => ?_, fun Cset Z => ?_, fun Z => ?_, fun Z =>
    (advantage_randSFEOfBCBitOT_compSim_le_of_empty 3 _ _ _ _ _ Z 64 z).trans_lt ?_⟩
  · rw [coinAdv, advantage, eval_exec_randSFEOfBCBitOT_eq_of_le_one _ _ _ _ _ zero_le_one,
      Game.advantage_self]
  · rw [coinAdv, advantage, eval_exec_randSFEOfBCBitOT_eq_of_le_one _ _ _ _ _ le_rfl,
      Game.advantage_self]
  · rw [coinAdv, advantage, eval_exec_randSFEOfBCBitOT_eq_of_univ, Game.advantage_self]
  · have hs : (coinCircuit 3 64).size = 0 := rfl
    have hp : (pairList 3).length = 3 := by decide
    simp only [authGMWPairCap, mpGMWPairStride, mulExtCap, mulSlotStride, mulCheckReps, mulOTLen,
      pairCount, gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, size_xorRandCircuit, hs, hp]
    norm_num

/-- Control port that carries plain words. -/
private abbrev bitsCtl : WordPort (List Bool) (List Bool) :=
  WordPort.ofDecoder Decoder.bits Decoder.bits

/-- Stateless adversary that answers every control word `w` with `w ++ w`. -/
private def doublingAdv (n : ℕ) (Q R : Type) : Adversary n (List Bool) (List Bool) Q R := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle := fun w _ => pure (w ++ w, PUnit.unit) }

private theorem doublingAdv_eligible (n : ℕ) [NeZero n] :
    (randSFEOfBCBitOTSource n bitsCtl).Eligible bitsCtl (doublingAdv n _ _) := by
  have hreq : ComputableInPolyTime (fun x : PPTParam n × (Unit × List Bool) × List Bool => x.2.1.2)
      (encHandlerCall (encPPTParam n) (encFinite Unit) encBits) encBits := by
    unfold encHandlerCall
    fun_prop
  have hA : (doublingAdv n _ _).IsPPT (randSFEOfBCBitOTRealNetPort n) bitsCtl := ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (((hreq.bitsAppend hreq).prod (.const ([] : List Bool))).isOraclePPTOn).congr
      fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩
  exact ⟨hA, hA.elim fun cert => cert.exists_steady_of_subsingleton fun _ _ =>
      inferInstanceAs (Subsingleton PUnit),
    ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩⟩

/-- Environment that sends each control reply back as the next control query, for `κ + 1` rounds. -/
private def feedbackEnv (n : ℕ) (In Out : Type) : Environment n In Out (List Bool) (List Bool) :=
  fun κ _ => OracleComp.iterate (κ + 1) (fun w => ProbOracleComp.query
    (spec := execSpec n In Out (List Bool) (List Bool)) (.inr w)) [true] >>= fun _ => pure true

private theorem feedbackEnv_isPPT {n : ℕ} {In Out : Type}
    (party : WordPort (Fin n × In) (Option Out)) :
    (feedbackEnv n In Out).IsPPT party bitsCtl := by
  let iE := WordInterface.exec party bitsCtl
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (step := fun (e : EnvParam) w => List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool) (.inr (), w))
    (count := fun e : EnvParam => e.secParam + 1) (by fun_prop) (ComputableInPolyTime.const [true])
    (IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits)
      (hlim.comp (.fst encEnvParam encBits)))
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ _ hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [feedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (· >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem not_adversaryCap_feedbackEnv {n : ℕ} {In Out NQ NR : Type}
    (party : WordPort (Fin n × In) (Option Out)) {net : WordPort NQ NR}
    {S : Adversary n (List Bool) (List Bool) NQ NR} (Cset : Finset (Fin n))
    (hS : ∀ κ w s, ((S κ Cset).handle w).run s = pure (w ++ w, s)) :
    ¬ Computational.AdversaryCap party net bitsCtl S Cset (feedbackEnv n In Out) := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκ⟩ := (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d
    (by norm_num : (1 : ℝ) < 2)).exists
  have hlt : cap ⟨κ, 0, []⟩ < 2 ^ κ := lt_of_le_of_lt (by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ)
    (by exact_mod_cast hκ)
  have hgrow (k : ℕ) (w : List Bool) (s) (cont : List Bool → ProbOracleComp _ Bool)
      (h : RepliesFitOn (liftAdversary (S κ Cset)) (WordInterface.exec party net)
        (WordInterface.exec party bitsCtl) 0 (cap ⟨κ, 0, []⟩)
        (fun _ => (pure [] : StateT PUnit PMF (List Bool))) (OracleComp.iterate k (fun u =>
          ProbOracleComp.query (spec := execSpec n In Out (List Bool) (List Bool)) (.inr u)) w >>=
            cont) s PUnit.unit) :
      2 ^ k * w.length ≤ max (cap ⟨κ, 0, []⟩) w.length := by
    induction k generalizing w with
    | zero => simp
    | succ k ih =>
      rw [OracleComp.iterate_succ_bind, bind_assoc] at h
      generalize hp : (ProbOracleComp.query (spec := execSpec n In Out
        (List Bool) (List Bool)) (.inr w) >>= _) = prog at h
      cases h with
      | pure _ _ _ | coin _ => cases hp
      | query fits next =>
        cases hp
        have hmem : ((w ++ w, s), PUnit.unit) ∈ (ProbOracleComp.runWith
            (fun _ => (pure [] : StateT PUnit PMF (List Bool))) (ProbOracleComp.lowerWith
              (WordInterface.exec party net) 0 (((liftAdversary (S κ Cset)).handle (.inr w)).run s))
            PUnit.unit).support := by
          have hs := hS κ w s
          dsimp only [liftAdversary, Machine.liftRight, StateT.run] at hs ⊢
          rw [hs, Machine.liftRightProgram_pure]
          exact (PMF.mem_support_pure_iff _ _).mpr rfl
        have hlen : (w ++ w).length ≤ cap ⟨κ, 0, []⟩ := fits _ hmem
        have h := ih (w ++ w) (next _ hmem)
        rw [max_eq_left hlen, List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h.trans (le_max_left _ _)
  obtain ⟨s₀, hs₀⟩ := (S κ Cset).init.eval.support_nonempty
  have h := hgrow (κ + 1) [true] s₀ _ (hreach ⟨κ, 0, []⟩ PUnit _ PUnit.unit s₀ hs₀)
  have hpos : 0 < 2 ^ κ := by positivity
  rw [List.length_singleton, mul_one, pow_succ] at h
  omega

private theorem isQueryBounded_absorb_feedbackEnv {n : ℕ} {In Out Q R : Type}
    (Cset : Finset (Fin n)) (κ : ℕ) (z : List Bool) : ProbOracleComp.IsQueryBounded
      (absorbAdversary Cset (doublingAdv n Q R) (feedbackEnv n In Out) κ z) (κ + 1) := by
  have hZ : ProbOracleComp.IsQueryBounded (feedbackEnv n In Out κ z) ((κ + 1) * 1) :=
    (OracleComp.IsCostBounded.iterate (fun w => ProbOracleComp.IsQueryBounded.query
      (spec := execSpec n In Out (List Bool) (List Bool)) (.inr w)) (κ + 1) [true]).bind
        fun _ => .pure true 0
  have h := Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight
    (partySpec n In Out) (M := doublingAdv n Q R κ Cset) (qM := 0) fun _ _ => .pure _ 0) hZ
  rwa [Nat.max_eq_right (Nat.zero_le 1), Nat.one_mul, Nat.mul_one] at h

private theorem not_tests_execCut_feedbackEnv {n : ℕ} [NeZero n] (Cset : Finset (Fin n)) :
    ¬ (randSFEExecCutTarget n (fun _ => 0) (fun _ => 1) (fun _ => 1) (coinCircuit n) bitsCtl).Tests
      (sfeFamilyPartyPort n) bitsCtl (compSim (randSFESimOfBCBitOT n (fun _ => 0) (fun _ => 1)
        (fun _ => 1) (coinCircuit n)) (doublingAdv n _ _)) Cset (feedbackEnv n _ _) := fun h =>
  not_adversaryCap_feedbackEnv (sfeFamilyPartyPort n) Cset (fun _ _ _ => by
    simp only [compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
    rfl) h.2.1

-- Echo doubling (`#10521`), for three parties and every corruption set: the profile without a cap
-- admits the steady `doublingAdv` with `feedbackEnv`, which make only `κ + 1` external calls, but
-- replies of length `2 ^ (κ + 1)` exceed every execution cap. So the capped profiles reject this
-- pair, and `randSFESimOfBCBitOT` gives no witness from the uncapped source into the capped target.
private example (Cset : Finset (Fin 3)) :
    let A := doublingAdv 3 (RoutedNetQ 3 (SFEInput (List Bool)) (RandSFEOfBCBitOTNetQ 3))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBCBitOTNetR 3))
    let Z := feedbackEnv 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    let S := compSim (randSFESimOfBCBitOT 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) (coinCircuit 3))
      A
    (randSFEOfBCBitOTSource 3 bitsCtl).Tests (sfeFamilyPartyPort 3) bitsCtl A Cset Z ∧
      ¬ (randSFEOfBCBitOTExecCutSource 3 bitsCtl).Tests (sfeFamilyPartyPort 3) bitsCtl A Cset Z ∧
      ¬ Computational.Witness (sfeFamilyPartyPort 3) bitsCtl (randSFEOfBCBitOTSource 3 bitsCtl)
        (randSFEExecCutTarget 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) (coinCircuit 3) bitsCtl)
        (randSFEProtocolOfBCBitOT 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) (coinCircuit 3))
        (fsfeRandCircuitFamily 3 (fun _ => 0) (fun _ => 1) (fun _ => 1)
          (coinCircuit 3)).toProtocol A S := by
  intro A Z S
  have hZ : (randSFEOfBCBitOTSource 3 bitsCtl).Tests (sfeFamilyPartyPort 3) bitsCtl A Cset Z :=
    ⟨feedbackEnv_isPPT _, .inr ⟨Polynomial.X + 1, fun κ z => by
      simpa using isQueryBounded_absorb_feedbackEnv Cset κ z⟩⟩
  have w := randSFEOfBCBitOT_concreteWitness_of_syncBarrier (coinCircuit 3) (.const 0) (.const 1)
    (.const (encOut := Boolean.encCode) (coinCircuit 3 0).code) (doublingAdv_eligible 3)
  exact ⟨hZ, fun h => not_tests_execCut_feedbackEnv Cset ⟨h.1, execCap_fsfeRandCircuitFamily_of_cost
      _ (.const 1) w.eligible.1 Cset h.2⟩,
    fun h => not_tests_execCut_feedbackEnv Cset (h.carry Cset Z hZ)⟩

-- The call-indexed form at every security parameter `κ`: the uncapped source admits the pair at
-- `q = κ + 1`, and for `randSFESimOfBCBitOT` no error function `ε` and no map `Φ` of the call index
-- give a witness into the capped target.
private example (Cset : Finset (Fin 3)) (κ : ℕ) (draw : Computational.Sampler) :
    let A := doublingAdv 3 (RoutedNetQ 3 (SFEInput (List Bool)) (RandSFEOfBCBitOTNetQ 3))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBCBitOTNetR 3))
    (randSFEOfBCBitOTCallSource 3 bitsCtl).tester κ (κ + 1) A Cset (feedbackEnv 3 _ _) draw ∧
      ∀ Φ ε, ¬ Computational.ConcreteWitness (randSFEOfBCBitOTCallSource 3 bitsCtl)
        (randSFEExecCutCallTarget 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) (coinCircuit 3) bitsCtl)
        (randSFEProtocolOfBCBitOT 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) (coinCircuit 3))
        (fsfeRandCircuitFamily 3 (fun _ => 0) (fun _ => 1) (fun _ => 1)
          (coinCircuit 3)).toProtocol A (compSim (randSFESimOfBCBitOT 3 (fun _ => 0) (fun _ => 1)
            (fun _ => 1) (coinCircuit 3)) A) Φ ε := by
  have hZ : (randSFEOfBCBitOTCallSource 3 bitsCtl).tester κ (κ + 1) (doublingAdv 3 _ _) Cset
      (feedbackEnv 3 _ _) draw := .inr fun z _ => isQueryBounded_absorb_feedbackEnv Cset κ z
  exact ⟨hZ, fun _ _ w => not_tests_execCut_feedbackEnv Cset (w.carry κ (κ + 1) Cset _ draw hZ)⟩

end Cslib.Crypto.Protocols.UC
