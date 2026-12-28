/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfDolevStrong
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Execution-Capped UC Emulation for `fMultiHComWord` over Dolev–Strong

`AuthGMWMultiParty.MultiHComWordOfDolevStrong` emulates `fMultiHComWord n cap` by
`multiHComWordProtocolOfDolevStrong n t cap`, whose only ideal subroutines are the synchronous
signature functionality `DolevStrong.fMultiSyncSigWord` (inside the Dolev–Strong slot `0`) and the
pairwise `fHCom2Word` sessions (slots `e.succ`), with no ideal broadcast. Its target
`multiHComTarget` imposes no `Computational.ExecCap` on the untruncated ideal execution (#10521).
This module restates the emulation into the existing `Computational.Profile.execCut` target
`multiHComExecCutTarget` and shows that both untruncated executions have uniform strict-PPT output
laws (#1212). Protocol, simulators, and statistical error are unchanged: only the environments
accepted by the source and the obligations on the ideal side differ.

## Where the caps come from

* **Environment.** A strict-PPT certificate bounds a reply only relative to the request and the
  stored state, so an environment that feeds replies back as requests can double their length in
  each round. The source profile therefore asks for `HasPolyRequestCost`, a condition on the
  environment alone.
* **Ideal `ExecCap`.** `fMultiHComWord n cap` echoes queried slot indices and index lists, so
  `execCap_fMultiHComWord_of_cost` needs a strict-PPT simulator that is
  `AdversaryRequestCostBounded`. For `multiHComWordSimOfDolevStrong n t cap` both follow from
  `steadyAdversaryAdmissible_multiHComWordSimOfDolevStrong` and
  `multiHComWordSimOfDolevStrong_isPPT`; for `compSim (multiHComWordSimOfDolevStrong n t cap) A`
  the request-cost bound comes from `SteadyAdversaryAdmissible.compSim`.
* **Real `ExecCap`.** The Dolev–Strong slot has replies that grow with its stored signature chains,
  so `execCap_multiHComWordProtocolOfDolevStrong_of_cost` transports the request-cost bound through
  the adversary with `hasPolyRequestCost_absorbAdversary` and applies
  `Machine.IsPPTFamily.replyCapOn_of_cost` to `multiHComWordProtocolOfDolevStrong_isPPT`. This needs
  `AdversaryRequestCostBounded`, but not `SteadyAdversaryAdmissible`.
* **Output laws.** `isPPT_ideal_exec_multiHComWordOfDolevStrong_of_cost` and
  `isPPT_real_exec_multiHComWordOfDolevStrong_of_cost` have the same hypotheses as the real
  `ExecCap`, together with strict PPT of the environment. On the ideal side the adversary is
  absorbed into the environment, so that `compSim (multiHComWordSimOfDolevStrong n t cap) A` itself
  need not be strict PPT.

The caps and output laws hold for every threshold `t` and every static corruption set `C`. The
condition `C.card ≤ t ∨ C = Finset.univ` is used only for closeness.

## Model boundary

Every result is an intermediate step toward #1212, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's constant-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model, with no computational hardness
assumption. No equivalence with interactive Turing machine UC [Canetti2020] is claimed. The
remaining restrictions are:

* **Synchronous abort (#1212):** `MultiHComNetQ.abort` aborts all honest parties at once through
  `MultiHComHybridWordState.setAbortAll`, whatever the corruption set. The suffix `_of_syncAbort`
  marks the witnesses and emulation theorems that depend on it.
* **Hybrid model (#1212):** `DolevStrong.fMultiSyncSigWord` and the pairwise
  `fHCom2Word (multiHComPairCap n cap)` sessions are local ideal functionalities, including their
  sender-identity guards. They are not realized here from signatures, a public-key infrastructure,
  bit OT, or point-to-point channels.
* **Corruption threshold:** closeness needs `C.card ≤ t ∨ C = Finset.univ`, marked by the suffix
  `_of_card_le`. At `t = n - 1` this covers every `C` by `DolevStrong.card_le_pred_or_eq_univ`.
* **Adversaries (#5293):** the emulation theorems require `SteadyAdversaryAdmissible`, as in
  `multiHComOfDolevStrongThresholdSource`.
* **Environments (#10521):** the request-cost bound holds on every sequence of replies and not only
  on reachable ones. It excludes some strict-PPT environments.
* **Parameters:** `n ≥ 1` and `t` are constants, not functions of `κ`, and the strict-PPT bounds are
  exponential in `n * (t + 2)` (`DolevStrong.dsGrowthConst`), because the protocol omits the
  two-value relay cap of [DolevStrong1983], §4, Theorem 3. The capacity `cap` is computable in
  polynomial time from unary `κ` to binary `cap κ`, as strict PPT of the protocol requires; only the
  asymptotic closeness statements also need `PolynomiallyBounded cap`.
* **Auxiliary input:** closeness is over uniform strict-PPT samplers, not non-uniform advice.

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `multiHComOfDolevStrongExecCutThresholdSource`: `multiHComOfDolevStrongThresholdSource` with a
  polynomial-time bound on the request cost of the environment.
* `multiHComOfDolevStrongExecCutThresholdRuntimeSource`, `multiHComExecCutRuntimeTarget`:
  `Computational.RuntimeBudget`-indexed forms of the source and of `multiHComExecCutTarget`.

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `execCap_fMultiHComWord_multiHComWordSimOfDolevStrong_of_cost`,
  `execCap_multiHComWordProtocolOfDolevStrong_of_cost`: ideal-side and real-side execution caps.
* `multiHComWordOfDolevStrong_execCut_concreteWitness_of_syncAbort_of_card_le`,
  `multiHComWordOfDolevStrong_execCut_concreteEmulates_of_syncAbort_of_card_le`: concrete witness
  and emulation into the execution-capped target, with error
  `((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)`.
* `multiHComWordOfDolevStrong_execCut_dummy_witness_of_syncAbort_of_card_le`,
  `multiHComWordOfDolevStrong_execCut_admissible_witness_of_syncAbort_of_card_le`,
  `multiHComWordOfDolevStrong_emulatesOn_execCut_admissible_of_syncAbort_of_card_le`: asymptotic
  witnesses and emulation into the execution-capped target.
* `isPPT_ideal_exec_multiHComWordOfDolevStrong_of_cost`,
  `isPPT_real_exec_multiHComWordOfDolevStrong_of_cost`: strict-PPT output laws of the untruncated
  ideal and real executions.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model, adapted here to this library's word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface generalized by `fMultiHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Execution-capped profiles -/

/-- Library definition (no cited definition): `multiHComOfDolevStrongThresholdSource n t control`
restricted to environments with `HasPolyRequestCost`, that is, whose total
`WordInterface.requestCost` is at most a polynomial-time computable function of `(1^κ, z)`, whatever
replies they receive (#10521). The added condition mentions neither the adversary, the simulator,
the protocol, nor the corruption set. -/
@[expose] noncomputable def multiHComOfDolevStrongExecCutThresholdSource (n t : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R :=
  (multiHComOfDolevStrongThresholdSource n t control).andTester fun _ _ Z =>
    HasPolyRequestCost (multiHComPartyPort n) control Z

/-- Library definition (no cited definition): `Computational.RuntimeBudget`-indexed form of
`multiHComOfDolevStrongExecCutThresholdSource` with reply-cap floor `0`. -/
@[expose] noncomputable def multiHComOfDolevStrongExecCutThresholdRuntimeSource (n t : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiHComPartyPort n) control
    (multiHComOfDolevStrongExecCutThresholdSource n t control) (fun _ => 0)

/-- Library definition (no cited definition): `Computational.RuntimeBudget`-indexed form of the
execution-capped target `multiHComExecCutTarget` with reply-cap floor `0` (#10521). -/
@[expose] def multiHComExecCutRuntimeTarget (n : ℕ) [NeZero n] (cap : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n)) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiHComPartyPort n) control
    (multiHComExecCutTarget n cap control) (fun _ => 0)

/-! ### Execution caps -/

/-- For an environment of polynomially bounded request cost, the untruncated ideal execution of
`fMultiHComWord n cap` with the simulator `multiHComWordSimOfDolevStrong n t cap` carries the full
`Computational.ExecCap` (#10521), for every threshold `t` and every corruption set. The simulator is
strict PPT and `AdversaryRequestCostBounded`; the environment need not be strict PPT. -/
theorem execCap_fMultiHComWord_multiHComWordSimOfDolevStrong_of_cost (n t : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n))
    (hcost : HasPolyRequestCost (multiHComPartyPort n) (multiHComOfDolevStrongRealNetPort n) Z) :
    Computational.ExecCap (multiHComPartyPort n) (multiHComBackPort n)
      (multiHComOfDolevStrongRealNetPort n) (fMultiHComWord n cap).toProtocol
      (multiHComWordSimOfDolevStrong n t cap) C Z :=
  execCap_fMultiHComWord_of_cost n cap (multiHComWordSimOfDolevStrong_isPPT n t hcap)
    (steadyAdversaryAdmissible_multiHComWordSimOfDolevStrong n t hcap).requestCostBounded C Z hcost

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary and an environment of polynomially
bounded request cost, the untruncated real execution of `multiHComWordProtocolOfDolevStrong n t cap`
carries the full `Computational.ExecCap` (#10521), for every threshold `t` and every corruption set.
`SteadyAdversaryAdmissible` is not required. -/
theorem execCap_multiHComWordProtocolOfDolevStrong_of_cost (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R}
    (hA : A.IsPPT (multiHComOfDolevStrongRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComOfDolevStrongRealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (hcost : HasPolyRequestCost (multiHComPartyPort n) control Z) :
    Computational.ExecCap (multiHComPartyPort n) (multiHComOfDolevStrongCompNetPort n) control
      (multiHComWordProtocolOfDolevStrong n t cap) A C Z :=
  ⟨(hA.liftAdversary (party := multiHComPartyPort n)).replyCapOn_of_cost C Z hcost,
    ((multiHComWordProtocolOfDolevStrong_isPPT n t hcap).corruptRouter
      (WordPort.computable_partyIndex (multiHComIn n))).replyCapOn_of_cost C _
      (hasPolyRequestCost_absorbAdversary (multiHComPartyPort n)
        (multiHComOfDolevStrongRealNetPort n) control hcostA C Z hcost)⟩

/-! ### Emulation into the execution-capped target -/

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and pairwise
`fHCom2Word` (restrictions as in the module docstring, including `C.card ≤ t ∨ C = Finset.univ` and
`SteadyAdversaryAdmissible` #5293; not ITM UC [Canetti2020]): concrete witness that
`compSim (multiHComWordSimOfDolevStrong n t cap) A` simulates every eligible `A` with the full
`Computational.ExecCap` against `fMultiHComWord n cap` (#10521), the same runtime budget, and error
`((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)`. `PolynomiallyBounded cap` is not required. -/
theorem multiHComWordOfDolevStrong_execCut_concreteWitness_of_syncAbort_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R}
    (hA : (multiHComOfDolevStrongExecCutThresholdSource n t control).Eligible control A) :
    Computational.ConcreteWitness
      (multiHComOfDolevStrongExecCutThresholdRuntimeSource n t control)
      (multiHComExecCutRuntimeTarget n cap control)
      (multiHComWordProtocolOfDolevStrong n t cap) (fMultiHComWord n cap).toProtocol A
      (compSim (multiHComWordSimOfDolevStrong n t cap) A) (fun _ b => b)
      (fun κ _ => ((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) where
  eligible := ⟨isPPT_compSim_multiHComWordSimOfDolevStrong n t hcap hA.2, trivial⟩
  carry _ _ C Z _ h := ⟨execCap_fMultiHComWord_of_cost n cap
    (isPPT_compSim_multiHComWordSimOfDolevStrong n t hcap hA.2)
    (hA.2.compSim
      (steadyAdversaryAdmissible_multiHComWordSimOfDolevStrong n t hcap)).requestCostBounded
    C Z h.1.2, h.2⟩
  bound κ b C Z draw h :=
    (multiHComWordOfDolevStrong_concreteWitness_of_syncAbort_of_card_le n t hcap control hA).bound
      κ b C Z draw ⟨h.1.1, h.2⟩

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and pairwise
`fHCom2Word` (restrictions as in the module docstring; neither `Computational.BoundedEmulation` nor
ITM UC [Canetti2020]): concrete emulation of `fMultiHComWord n cap` by
`multiHComWordProtocolOfDolevStrong n t cap` into the execution-capped target (#10521), with the
same runtime budget and error `((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)`.
`PolynomiallyBounded cap` is not required. -/
theorem multiHComWordOfDolevStrong_execCut_concreteEmulates_of_syncAbort_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (multiHComOfDolevStrongExecCutThresholdRuntimeSource n t control)
      (multiHComExecCutRuntimeTarget n cap control)
      (multiHComWordProtocolOfDolevStrong n t cap) (fMultiHComWord n cap).toProtocol (fun _ b => b)
      (fun κ _ => ((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  fun _ hA =>
    ⟨_, multiHComWordOfDolevStrong_execCut_concreteWitness_of_syncAbort_of_card_le n t hcap
      control hA⟩

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and pairwise
`fHCom2Word` (restrictions as in the module docstring, including `C.card ≤ t ∨ C = Finset.univ`; not
ITM UC [Canetti2020]): `multiHComWordSimOfDolevStrong n t cap` simulates `dummyAdversary` and
carries the full `Computational.ExecCap` against `fMultiHComWord n cap` (#10521). -/
theorem multiHComWordOfDolevStrong_execCut_dummy_witness_of_syncAbort_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness (multiHComPartyPort n) (multiHComOfDolevStrongRealNetPort n)
      (multiHComOfDolevStrongExecCutThresholdSource n t (multiHComOfDolevStrongRealNetPort n))
      (multiHComExecCutTarget n cap (multiHComOfDolevStrongRealNetPort n))
      (multiHComWordProtocolOfDolevStrong n t cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n))
      (multiHComWordSimOfDolevStrong n t cap) where
  eligible := ⟨multiHComWordSimOfDolevStrong_isPPT n t hcap, trivial⟩
  carry C Z hZ := ⟨hZ.1,
    execCap_fMultiHComWord_multiHComWordSimOfDolevStrong_of_cost n t hcap C Z hZ.2.2⟩
  close C Z hZ := (multiHComWordOfDolevStrongDummyWitness_of_syncAbort_of_card_le n t hcap
    hcapPoly).close C Z ⟨hZ.1, hZ.2.1⟩

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and pairwise
`fHCom2Word` (restrictions as in the module docstring, including `C.card ≤ t ∨ C = Finset.univ` and
`SteadyAdversaryAdmissible` #5293; not ITM UC [Canetti2020]):
`compSim (multiHComWordSimOfDolevStrong n t cap) A` simulates every eligible adversary `A` and
carries the full `Computational.ExecCap` against `fMultiHComWord n cap` (#10521). -/
theorem multiHComWordOfDolevStrong_execCut_admissible_witness_of_syncAbort_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R}
    (hA : (multiHComOfDolevStrongExecCutThresholdSource n t control).Eligible control A) :
    Computational.Witness (multiHComPartyPort n) control
      (multiHComOfDolevStrongExecCutThresholdSource n t control)
      (multiHComExecCutTarget n cap control)
      (multiHComWordProtocolOfDolevStrong n t cap) (fMultiHComWord n cap).toProtocol
      A (compSim (multiHComWordSimOfDolevStrong n t cap) A) :=
  (multiHComWordOfDolevStrong_execCut_concreteWitness_of_syncAbort_of_card_le n t hcap control
    hA).toWitness_runtime (.const 0) fun _ _ => negligible_multiHCom_global_err n hcapPoly

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and pairwise
`fHCom2Word` (restrictions as in the module docstring; neither `Computational.BoundedEmulation` nor
ITM UC [Canetti2020]): uniform strict-PPT emulation of `fMultiHComWord n cap` by
`multiHComWordProtocolOfDolevStrong n t cap` into the execution-capped target, for all constants
`n ≥ 1` and `t`, corruption sets with `C.card ≤ t ∨ C = Finset.univ`, and every polynomially
bounded, polynomial-time computable `cap`. In contrast to
`multiHComWordOfDolevStrong_emulatesOn_fMultiHComWord_admissible_of_syncAbort_of_card_le`, the
simulator must keep the untruncated ideal execution within `Computational.ExecCap` (#10521). -/
theorem multiHComWordOfDolevStrong_emulatesOn_execCut_admissible_of_syncAbort_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiHComPartyPort n) control
      (multiHComOfDolevStrongExecCutThresholdSource n t control)
      (multiHComExecCutTarget n cap control)
      (multiHComWordProtocolOfDolevStrong n t cap) (fMultiHComWord n cap).toProtocol :=
  fun _ hA =>
    ⟨_, multiHComWordOfDolevStrong_execCut_admissible_witness_of_syncAbort_of_card_le n t hcap
      hcapPoly control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` and a strict-PPT environment of
polynomially bounded request cost, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated ideal execution of `fMultiHComWord n cap` with
`compSim (multiHComWordSimOfDolevStrong n t cap) A` (#10521), for every threshold `t` and every
corruption set. Neither `SteadyAdversaryAdmissible` nor `PolynomiallyBounded cap` is required. -/
theorem isPPT_ideal_exec_multiHComWordOfDolevStrong_of_cost (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R}
    (hA : A.IsPPT (multiHComOfDolevStrongRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComOfDolevStrongRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R}
    (hZ : Z.IsPPT (multiHComPartyPort n) control)
    (hcost : HasPolyRequestCost (multiHComPartyPort n) control Z) :
    IsPPT encBool (fun κ z => exec (fMultiHComWord n cap).toProtocol
      (compSim (multiHComWordSimOfDolevStrong n t cap) A) C Z κ z) := by
  have hcaps := execCap_fMultiHComWord_multiHComWordSimOfDolevStrong_of_cost n t hcap C
    (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (multiHComPartyPort n)
      (multiHComOfDolevStrongRealNetPort n) control hcostA C Z hcost)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiHComIn n))
    (fMultiHComWord_isPPT n hcap).toProtocol (multiHComWordSimOfDolevStrong_isPPT n t hcap)
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := multiHComPartyPort n)).replyCapOn_of_cost C Z hcost))
    C hcaps.1 hcaps.2

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` and a strict-PPT environment of
polynomially bounded request cost, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated real execution of `multiHComWordProtocolOfDolevStrong n t cap` with
`A` (#10521), for every threshold `t` and every corruption set. Neither `SteadyAdversaryAdmissible`
nor `PolynomiallyBounded cap` is required. -/
theorem isPPT_real_exec_multiHComWordOfDolevStrong_of_cost (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R}
    (hA : A.IsPPT (multiHComOfDolevStrongRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComOfDolevStrongRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R}
    (hZ : Z.IsPPT (multiHComPartyPort n) control)
    (hcost : HasPolyRequestCost (multiHComPartyPort n) control Z) :
    IsPPT encBool (fun κ z => exec (multiHComWordProtocolOfDolevStrong n t cap) A C Z κ z) :=
  have hcaps := execCap_multiHComWordProtocolOfDolevStrong_of_cost n t hcap hA hcostA C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiHComIn n))
    (multiHComWordProtocolOfDolevStrong_isPPT n t hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
