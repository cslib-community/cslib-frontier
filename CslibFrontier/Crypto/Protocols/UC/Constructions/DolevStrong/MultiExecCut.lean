/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordRealize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.EncLen

/-!
# Execution-Capped Target Hardening for Multi-Session Word-State Dolev–Strong Broadcast

Intermediate step toward `#1212`, advancing `#10521` (and still subject to `#5293`; see the model
boundary below).

In `CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/MultiWordRealize.lean`, the
strict-PPT multi-session word-state Dolev–Strong broadcast protocol `multiDSWordProtocol` (adapted
from [DolevStrong1983], §4, Theorem 3, pp. 662–663, over the ideal `fMultiSyncSigWord` hybrid)
emulates the ideal multi-session broadcast functionality `fMultiBCWord` into the uncapped target
profile `multiDSWordTarget`. Because `multiDSWordTarget` imposes no `Computational.ExecCap`
(`Computational.AdversaryCap` or `Computational.ProtocolCap`) on untruncated `exec`, it does not
exclude environment–simulator echo-doubling interactions on unbounded control ports and does not
supply `Computational.Witness.isPPT_ideal_exec` or `Computational.BoundedEmulation` (`#10521`).

Mirroring single-session `CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/ExecCut.lean`,
this module adds:

* simulator-independent request-cost-bounded source profiles `multiDSExecCutSource` and
  `multiDSExecCutThresholdSource` (together with their `Computational.RuntimeBudget` concrete
  wrappers `multiDSExecCutRuntimeSource` and `multiDSExecCutThresholdRuntimeSource`), retaining
  `SteadyAdversaryAdmissible` over `multiDSRoutedNetPort`;
* the `Computational.Profile.execCut`-hardened ideal target profile `multiDSExecCutTarget` (and its
  concrete runtime wrapper `multiDSExecCutRuntimeTarget`) over `fMultiBCWord`;
* `AdversaryRequestCostBounded` for `multiDSWordSim` (for any `PolynomiallyBounded` message cap
  schedule) and `Computational.ExecCap` theorems `execCap_fMultiBCWord_of_cost` and
  `execCap_multiDSWordProtocol_of_cost` (without requiring `PolynomiallyBounded` message caps when
  the adversary is already `AdversaryRequestCostBounded`), reusing `isCostBounded_multiDSWordSim`,
  `multiDSWordSim_isPPT`, `isPPT_compSim_multiDSWordSim`, `multiDSWordProtocol_isPPT`,
  `fMultiBCWord_isPPT`, `Machine.IsPPTFamily.replyCapOn_of_cost`, and
  `hasPolyRequestCost_absorbAdversary` with zero duplication of simulators or `PPTCertificate`s;
* concrete `Computational.ConcreteWitness` and `Computational.ConcreteEmulates` over
  `Computational.RuntimeBudget`, asymptotic `Computational.Witness` and `Computational.EmulatesOn`,
  and uniform closed strict-PPT ideal and real untruncated execution laws (`IsPPT`) for both
  arbitrary corruption thresholds (`C.card ≤ t ∨ C = Finset.univ`) and dishonest majority
  (`t = n - 1`).

## Proof structure for `Computational.ExecCap`

Unlike single-session `dsWordSim`, `multiDSWordSim` clamps its round-`0` backdoor reply using
`multiDSClampReply`, so `isCostBounded_multiDSWordSim` already gives a state-independent linear
`WordInterface.requestCost` bound `2 * (|q| + msgCap κ + n + 6)` across both honest and corrupted
sender sessions (`sender ∈ C` and `sender ∉ C`). For any `S` satisfying `Adversary.IsPPT` and
`AdversaryRequestCostBounded`, `hasPolyRequestCost_absorbAdversary` transports the environment's
`HasPolyRequestCost` bound to `absorbAdversary C S Z`, and
`Machine.IsPPTFamily.replyCapOn_of_cost` applied to `fMultiBCWord_isPPT` yields
`Computational.ProtocolCap` (with `Computational.AdversaryCap` coming directly from
`Adversary.IsPPT.liftAdversary` and `Machine.IsPPTFamily.replyCapOn_of_cost`). When
`PolynomiallyBounded` holds for the message cap schedule, `steadyAdversaryAdmissible_multiDSWordSim`
and `SteadyAdversaryAdmissible.compSim` compose `compSim` with any `SteadyAdversaryAdmissible`
adversary, feeding directly into `execCap_fMultiBCWord_of_cost`.

## Scope and model boundary

Every statement lives in this library's fixed-party, multi-session, static-corruption, pull-based,
monolithic-state, uniform strict-PPT word-port UC model over the ideal `fMultiSyncSigWord` hybrid,
with zero computational hardness assumptions. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

* **Fixed `(n, t)` and ideal `fMultiSyncSigWord` setup (`#1212`):** `n ≥ 1` and `t : ℕ` are fixed
  constants per security parameter, not functions of `κ`, and the per-step state growth of
  `multiDSWordSim` is exponential in `n * (t + 2)` because `multiDSHybrid` omits the two-value
  relay cap and per-round deduplication of [DolevStrong1983] (§4, Theorem 3); the `O(n²)`
  communication bound is not claimed. Realizing `fMultiSyncSigWord` from cryptographic signatures
  and a PKI remains outside this module.
* **Adversary and environment restrictions (`#5293`, `#10521`):** general adversaries are
  restricted to `SteadyAdversaryAdmissible` (`dummyAdversary` is eligible directly via
  `multiDSWordSource_eligible_dummy`), and environments require `HasPolyRequestCost`, i.e., a
  uniform polynomial-time computable bound on total `WordInterface.requestCost` over all (possibly
  untruncated) oracle replies. The `Computational.RuntimeBudget` concrete wrappers certify
  zero-error emulation across `WithinRuntime` tests while inheriting `SteadyAdversaryAdmissible` and
  `HasPolyRequestCost` from the underlying `execCut` profiles (`ConcreteProfile.ofRuntime` bounds
  environment/sampler cost via `RuntimeBudget` and relies on `SteadyAdversaryAdmissible` for
  adversary query cost). Full `Computational.BoundedEmulation` and unrestricted
  `Computational.Realizes` remain open under `#5293` and `#10521`.
* **Closed execution laws and advice:** `isPPT_ideal_exec_multiDS_execCut_of_card_le`,
  `isPPT_real_exec_multiDS_execCut_of_card_le`, `isPPT_ideal_exec_multiDS_execCut`, and
  `isPPT_real_exec_multiDS_execCut` certify that the untruncated output distribution
  (`ProbComp.eval`) is realized by one uniform closed strict-PPT machine in `(1^κ, z)` for each
  fixed choice of protocol parameters, adversary, corruption set, and environment.
  `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers rather than
  non-uniform advice, though `eval_exec_multiDSWordProtocol_eq_ideal` and
  `eval_exec_multiDSWordProtocol_eq_ideal_adv` hold pointwise for every adversary `A`, environment
  `Z`, security parameter `κ`, and auxiliary input `z`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSExecCutSource`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSExecCutThresholdSource`: simulator-independent
  request-cost-bounded source profiles for dishonest-majority and threshold-`t` multi-session
  Dolev–Strong.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSExecCutTarget`:
  `Computational.Profile.execCut`-hardened ideal target profile over `fMultiBCWord`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSExecCutRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSExecCutThresholdRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSExecCutRuntimeTarget`: `Computational.RuntimeBudget`
  concrete profile wrappers over `multiBCPartyPort`.

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.adversaryRequestCostBounded_multiDSWordSim`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.execCap_fMultiBCWord_of_cost`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.execCap_multiDSWordProtocol_of_cost`: simulator
  request-cost bound and ideal/real `Computational.ExecCap` theorems.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_execCut_concreteWitness_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_execCut_concreteEmulates_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_execCut_dummy_witness_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_execCut_admissible_witness_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_emulatesOn_execCut_admissible_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_ideal_exec_multiDS_execCut_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_real_exec_multiDS_execCut_of_card_le`:
  arbitrary-threshold `t` (`C.card ≤ t ∨ C = Finset.univ`) `Computational.Profile.execCut`-hardened
  concrete and asymptotic witnesses, emulation, and closed strict-PPT execution laws.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_execCut_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_execCut_concreteEmulates`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_emulatesOn_execCut_admissible`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_ideal_exec_multiDS_execCut`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_real_exec_multiDS_execCut`: dishonest-majority
  (`t = n - 1`) `Computational.Profile.execCut`-hardened concrete and asymptotic witnesses,
  emulation, and closed strict-PPT execution laws.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped source, ideal target, and concrete runtime profiles -/

/-- Library construction (no cited definition): execution-capped source profile for
`multiDSWordProtocol` (`t = n - 1`) over `control` (`#1212`, `#5293`, `#10521`). Shares
`multiDSRoutedNetPort` and `SteadyAdversaryAdmissible` with `multiDSWordSource` (so
`multiDSWordSource_eligible_dummy` applies definitionally), and requires `HasPolyRequestCost` on
every admitted environment. -/
@[expose] def multiDSExecCutSource (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R :=
  { multiDSWordSource n control with
    tester := fun _ _ Z => HasPolyRequestCost (multiBCPartyPort n) control Z }

/-- Library construction (no cited definition): threshold-`t` execution-capped source profile for
`multiDSWordProtocol` over `control` (`#1212`, `#5293`, `#10521`), restricting static corruption
sets to `C.card ≤ t ∨ C = Finset.univ`. -/
@[expose] def multiDSExecCutThresholdSource (n t : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R :=
  (multiDSExecCutSource n control).andTester fun _ C _ => C.card ≤ t ∨ C = Finset.univ

/-- Library construction (no cited definition): `Computational.Profile.execCut`-hardened ideal
target profile for `fMultiBCWord` over `control` (`#1212`, `#10521`). Enforces full ideal-side
`Computational.ExecCap` (`Computational.AdversaryCap` and `Computational.ProtocolCap`) on every
admitted test. -/
@[expose] def multiDSExecCutTarget (n : ℕ) [NeZero n] (cap msgCap : ℕ → ℕ)
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiBCBackQ n) (BroadcastBackR n (List Bool)) Q R :=
  Computational.Profile.execCut (multiBCPartyPort n) (multiBCBackPort n) control
    (fMultiBCWord n cap msgCap).toProtocol

/-- Library construction (no cited definition): concrete `Computational.RuntimeBudget` source
profile wrapping `multiDSExecCutSource`. -/
@[expose] def multiDSExecCutRuntimeSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiBCPartyPort n) control
    (multiDSExecCutSource n control) (fun _ => 0)

/-- Library construction (no cited definition): concrete `Computational.RuntimeBudget` threshold-`t`
source profile wrapping `multiDSExecCutThresholdSource`. -/
@[expose] def multiDSExecCutThresholdRuntimeSource (n t : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiBCPartyPort n) control
    (multiDSExecCutThresholdSource n t control) (fun _ => 0)

/-- Library construction (no cited definition): concrete `Computational.RuntimeBudget` ideal target
profile wrapping `multiDSExecCutTarget`. -/
@[expose] def multiDSExecCutRuntimeTarget (n : ℕ) [NeZero n] (cap msgCap : ℕ → ℕ)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiBCBackQ n) (BroadcastBackR n (List Bool)) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiBCPartyPort n) control
    (multiDSExecCutTarget n cap msgCap control) (fun _ => 0)

/-! ### Request-cost bounds and ideal/real `Computational.ExecCap` -/

/-- Library theorem: `multiDSWordSim` satisfies `AdversaryRequestCostBounded` whenever `msgCap` is
`PolynomiallyBounded` (regardless of whether `cap` and `msgCap` are poly-time computable). -/
theorem adversaryRequestCostBounded_multiDSWordSim (n t : ℕ) [NeZero n]
    (cap msgCap : ℕ → ℕ) (hmsgPoly : PolynomiallyBounded msgCap) :
    AdversaryRequestCostBounded (multiBCNetPort n) (multiDSRoutedNetPort n)
      (multiDSWordSim n t cap msgCap) := by
  obtain ⟨b₁, hb₁, hdec⟩ :=
    ((multiDSRoutedNetPort n).queryDecoder.computableInPolyTime.comp
      (ComputableInPolyTime.snd (encPPTParam n) encBits)).polyBounded_length
  obtain ⟨d₁, hd₁⟩ := hb₁
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hd₁
  obtain ⟨d₂, hd₂⟩ := hmsgPoly
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hd₂
  let C₁ : ℕ := (Finset.range N₁).sup b₁
  let C₂ : ℕ := (Finset.range N₂).sup msgCap
  let bound : ℕ → ℕ := fun m => 2 * (m ^ d₁ + C₁ + m ^ d₂ + C₂ + n + 6)
  refine ⟨fun p req => bound ((encProd (encPPTParam n) encBits) (p, req)).length, ?_,
    fun p req s => (isCostBounded_multiDSWordSim n t cap msgCap p.secParam p.corrupted
      ((multiDSRoutedNetPort n).queryDecoder.decode req) s).mono ?_⟩
  · refine ⟨bound, ⟨max d₁ d₂ + 1, Filter.eventually_atTop.mpr
      ⟨2 * (C₁ + C₂ + n + 8), fun m hm => ?_⟩⟩, fun _ => le_rfl⟩
    have hpow₁ : m ^ d₁ ≤ m ^ max d₁ d₂ :=
      Nat.pow_le_pow_right (by omega) (le_max_left d₁ d₂)
    have hpow₂ : m ^ d₂ ≤ m ^ max d₁ d₂ :=
      Nat.pow_le_pow_right (by omega) (le_max_right d₁ d₂)
    have h1pow : 1 ≤ m ^ max d₁ d₂ := Nat.one_le_pow _ _ (by omega)
    dsimp only [bound]
    rw [Nat.pow_succ]
    nlinarith
  · have hsec : p.secParam ≤ ((encProd (encPPTParam n) encBits) (p, req)).length := by
      enc_len [encPPTParam_apply, encPPTParamFields]
    have hb₁_le : b₁ ((encProd (encPPTParam n) encBits) (p, req)).length ≤
        ((encProd (encPPTParam n) encBits) (p, req)).length ^ d₁ + C₁ := by
      by_cases hm : N₁ ≤ ((encProd (encPPTParam n) encBits) (p, req)).length
      · exact (hN₁ _ hm).trans (Nat.le_add_right _ _)
      · exact (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_of_not_le hm))).trans
          (Nat.le_add_left _ _)
    have hmsg_le : msgCap p.secParam ≤ p.secParam ^ d₂ + C₂ := by
      by_cases hk : N₂ ≤ p.secParam
      · exact (hN₂ _ hk).trans (Nat.le_add_right _ _)
      · exact (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_of_not_le hk))).trans
          (Nat.le_add_left _ _)
    refine Nat.mul_le_mul_left 2 ?_
    have h1 : ((multiDSRoutedNetPort n).query
          ((multiDSRoutedNetPort n).queryDecoder.decode req)).length ≤
        ((encProd (encPPTParam n) encBits) (p, req)).length ^ d₁ + C₁ :=
      (hdec (p, req)).trans hb₁_le
    have hpow : p.secParam ^ d₂ ≤ ((encProd (encPPTParam n) encBits) (p, req)).length ^ d₂ :=
      Nat.pow_le_pow_left hsec d₂
    omega

/-- Library theorem: ideal-side `Computational.ExecCap` for `fMultiBCWord` against any strict-PPT
simulator `S` satisfying `AdversaryRequestCostBounded` and any environment satisfying
`HasPolyRequestCost` (requiring no `PolynomiallyBounded` bound on `msgCap`). -/
theorem execCap_fMultiBCWord_of_cost (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {S : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiBCBackQ n) (BroadcastBackR n (List Bool)) Q R}
    (hS : S.IsPPT (multiBCNetPort n) control)
    (hS_cost : AdversaryRequestCostBounded (multiBCNetPort n) control S)
    (C : Finset (Fin n))
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R)
    (hZ : HasPolyRequestCost (multiBCPartyPort n) control Z) :
    Computational.ExecCap (multiBCPartyPort n) (multiBCBackPort n) control
      (fMultiBCWord n cap msgCap).toProtocol S C Z := by
  refine ⟨(hS.liftAdversary (party := multiBCPartyPort n)).replyCapOn_of_cost C Z hZ, ?_⟩
  have hZ' : HasPolyRequestCost (multiBCPartyPort n) (multiBCNetPort n)
      (absorbAdversary C S Z) :=
    hasPolyRequestCost_absorbAdversary (multiBCPartyPort n) (multiBCNetPort n) control
      hS_cost C Z hZ
  exact ((fMultiBCWord_isPPT n hcap hmsgCap).toProtocol.corruptRouter
    (WordPort.computable_partyIndex (multiBCInputPort n))).replyCapOn_of_cost C
    (absorbAdversary C S Z) hZ'

/-- Library theorem: real-side `Computational.ExecCap` for `multiDSWordProtocol` against any
strict-PPT adversary `A` satisfying `AdversaryRequestCostBounded` and any environment satisfying
`HasPolyRequestCost` (requiring no `PolynomiallyBounded` bound on `msgCap`). -/
theorem execCap_multiDSWordProtocol_of_cost (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : A.IsPPT (multiDSRoutedNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (multiDSRoutedNetPort n) control A)
    (C : Finset (Fin n))
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R)
    (hZ : HasPolyRequestCost (multiBCPartyPort n) control Z) :
    Computational.ExecCap (multiBCPartyPort n) (multiDSFullNetPort n) control
      (multiDSWordProtocol n t cap msgCap) A C Z := by
  refine ⟨(hA.liftAdversary (party := multiBCPartyPort n)).replyCapOn_of_cost C Z hZ, ?_⟩
  have hZ' : HasPolyRequestCost (multiBCPartyPort n) (multiDSRoutedNetPort n)
      (absorbAdversary C A Z) :=
    hasPolyRequestCost_absorbAdversary (multiBCPartyPort n) (multiDSRoutedNetPort n) control
      hA_cost C Z hZ
  exact ((multiDSWordProtocol_isPPT n t hcap hmsgCap).corruptRouter
    (WordPort.computable_partyIndex (multiBCInputPort n))).replyCapOn_of_cost C
    (absorbAdversary C A Z) hZ'

/-! ### Arbitrary-threshold `t` (`C.card ≤ t ∨ C = Finset.univ`) `Profile.execCut` realization -/

/-- Library theorem: concrete `Computational.RuntimeBudget` witness for threshold-`t`
multi-session Dolev–Strong (`multiDSWordProtocol` into `multiDSExecCutRuntimeTarget`). -/
theorem multiDSWord_execCut_concreteWitness_of_card_le (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (hmsgPoly : PolynomiallyBounded msgCap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSExecCutThresholdSource n t control).Eligible control A) :
    Computational.ConcreteWitness (multiDSExecCutThresholdRuntimeSource n t control)
      (multiDSExecCutRuntimeTarget n cap msgCap control) (multiDSWordProtocol n t cap msgCap)
      (fMultiBCWord n cap msgCap).toProtocol A (compSim (multiDSWordSim n t cap msgCap) A)
      (fun _ b => b) (fun _ _ => 0) := by
  have hSim : SteadyAdversaryAdmissible (multiBCNetPort n) (multiDSRoutedNetPort n)
      (multiDSWordSim n t cap msgCap) :=
    steadyAdversaryAdmissible_multiDSWordSim n t hcap hmsgCap hmsgPoly
  have hComp : SteadyAdversaryAdmissible (multiBCNetPort n) control
      (compSim (multiDSWordSim n t cap msgCap) A) :=
    hA.2.compSim hSim
  have hS : (compSim (multiDSWordSim n t cap msgCap) A).IsPPT (multiBCNetPort n) control :=
    isPPT_compSim_multiDSWordSim n t hcap hmsgCap hA.2
  refine ⟨⟨hS, trivial⟩, fun κ b C Z draw h => ?_, fun κ _ C Z draw h => ?_⟩
  · exact ⟨execCap_fMultiBCWord_of_cost n hcap hmsgCap control hS hComp.requestCostBounded
      C Z h.1.1, h.2⟩
  · have hs := congrArg (draw κ).eval.bind (funext fun z =>
      eval_exec_multiDSWordProtocol_eq_ideal_adv t cap msgCap A C h.1.2 Z κ z)
    rw [Computational.sampled, Computational.sampled, hs, Game.advantage_self]

/-- Library theorem: concrete `Computational.RuntimeBudget` emulation for threshold-`t`
multi-session Dolev–Strong (`multiDSWordProtocol` into `multiDSExecCutRuntimeTarget`). -/
theorem multiDSWord_execCut_concreteEmulates_of_card_le (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (hmsgPoly : PolynomiallyBounded msgCap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (multiDSExecCutThresholdRuntimeSource n t control)
      (multiDSExecCutRuntimeTarget n cap msgCap control) (multiDSWordProtocol n t cap msgCap)
      (fMultiBCWord n cap msgCap).toProtocol (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨_, multiDSWord_execCut_concreteWitness_of_card_le n t hcap hmsgCap
    hmsgPoly control hA⟩

/-- Library theorem: `Computational.Profile.execCut`-hardened dummy-adversary witness for
threshold-`t` multi-session Dolev–Strong, pairing `dummyAdversary` with `multiDSWordSim`. -/
theorem multiDSWord_execCut_dummy_witness_of_card_le (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (hmsgPoly : PolynomiallyBounded msgCap) :
    Computational.Witness (multiBCPartyPort n) (multiDSRoutedNetPort n)
      (multiDSExecCutThresholdSource n t (multiDSRoutedNetPort n))
      (multiDSExecCutTarget n cap msgCap (multiDSRoutedNetPort n))
      (multiDSWordProtocol n t cap msgCap) (fMultiBCWord n cap msgCap).toProtocol
      (dummyAdversary n (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
        (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
      (multiDSWordSim n t cap msgCap) := by
  have hS : (multiDSWordSim n t cap msgCap).IsPPT (multiBCNetPort n) (multiDSRoutedNetPort n) :=
    multiDSWordSim_isPPT n t hcap hmsgCap
  have hS_cost := adversaryRequestCostBounded_multiDSWordSim n t cap msgCap hmsgPoly
  exact (multiDSWordDummyWitness_of_card_le n t hcap hmsgCap).mono
    (fun _ => ⟨hS, trivial⟩)
    (fun _ _ hz => ⟨hz.1, hz.2.2⟩)
    (fun C Z hz _ => ⟨hz.1, execCap_fMultiBCWord_of_cost n hcap hmsgCap (multiDSRoutedNetPort n)
      hS hS_cost C Z hz.2.1⟩)

/-- Library theorem: `Computational.Profile.execCut`-hardened admissible-adversary witness for
threshold-`t` multi-session Dolev–Strong, pairing any `SteadyAdversaryAdmissible` adversary `A`
with `compSim (multiDSWordSim n t cap msgCap) A`. -/
theorem multiDSWord_execCut_admissible_witness_of_card_le (n t : ℕ) [NeZero n]
    {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (hmsgPoly : PolynomiallyBounded msgCap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSExecCutThresholdSource n t control).Eligible control A) :
    Computational.Witness (multiBCPartyPort n) control
      (multiDSExecCutThresholdSource n t control) (multiDSExecCutTarget n cap msgCap control)
      (multiDSWordProtocol n t cap msgCap) (fMultiBCWord n cap msgCap).toProtocol A
      (compSim (multiDSWordSim n t cap msgCap) A) :=
  (multiDSWord_execCut_concreteWitness_of_card_le n t hcap hmsgCap hmsgPoly
    control hA).toWitness_runtime (.const 0) fun _ _ => negligible_zero

/-- Library theorem: `Computational.Profile.execCut`-hardened asymptotic emulation for
threshold-`t` multi-session Dolev–Strong over all `SteadyAdversaryAdmissible` adversaries and
`HasPolyRequestCost` environments. -/
theorem multiDSWord_emulatesOn_execCut_admissible_of_card_le (n t : ℕ) [NeZero n]
    {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (hmsgPoly : PolynomiallyBounded msgCap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiBCPartyPort n) control
      (multiDSExecCutThresholdSource n t control) (multiDSExecCutTarget n cap msgCap control)
      (multiDSWordProtocol n t cap msgCap) (fMultiBCWord n cap msgCap).toProtocol :=
  (multiDSWord_execCut_concreteEmulates_of_card_le n t hcap hmsgCap hmsgPoly
    control).toEmulatesOn_runtime (.const 0) fun _ _ => negligible_zero

/-- Library theorem: uniform closed strict-PPT output distribution (`IsPPT`) for the untruncated
ideal execution of `fMultiBCWord` with `compSim (multiDSWordSim n t cap msgCap) A` across every
threshold-`t` `multiDSExecCutThresholdSource` test. -/
theorem isPPT_ideal_exec_multiDS_execCut_of_card_le (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (hmsgPoly : PolynomiallyBounded msgCap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSExecCutThresholdSource n t control).Eligible control A)
    {C : Finset (Fin n)}
    {Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R}
    (hz : (multiDSExecCutThresholdSource n t control).Tests (multiBCPartyPort n) control A C Z) :
    IsPPT encBool fun κ z =>
      exec (fMultiBCWord n cap msgCap).toProtocol (compSim (multiDSWordSim n t cap msgCap) A)
        C Z κ z :=
  (multiDSWord_execCut_admissible_witness_of_card_le n t hcap hmsgCap hmsgPoly
    control hA).isPPT_ideal_exec rfl (fun h => h.2)
    (WordPort.computable_partyIndex (multiBCInputPort n))
    (fMultiBCWord_isPPT n hcap hmsgCap).toProtocol hz

/-- Library theorem: uniform closed strict-PPT output distribution (`IsPPT`) for the untruncated
real execution of `multiDSWordProtocol` across every `multiDSExecCutThresholdSource` test
(requiring no `PolynomiallyBounded` bound on `msgCap`). -/
theorem isPPT_real_exec_multiDS_execCut_of_card_le (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSExecCutThresholdSource n t control).Eligible control A)
    {C : Finset (Fin n)}
    {Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R}
    (hz : (multiDSExecCutThresholdSource n t control).Tests (multiBCPartyPort n) control A C Z) :
    IsPPT encBool fun κ z =>
      exec (multiDSWordProtocol n t cap msgCap) A C Z κ z :=
  have hCap := execCap_multiDSWordProtocol_of_cost n t hcap hmsgCap control hA.1
    hA.2.requestCostBounded C Z hz.2.1
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiBCInputPort n))
    (multiDSWordProtocol_isPPT n t hcap hmsgCap) hA.1 hz.1 C hCap.1 hCap.2

/-! ### Dishonest majority (`t = n - 1`, arbitrary `C`) `Profile.execCut` realization -/

/-- Library theorem: concrete `Computational.RuntimeBudget` witness for dishonest-majority
(`t = n - 1`) multi-session Dolev–Strong (`multiDSWordProtocol` into
`multiDSExecCutRuntimeTarget`). -/
theorem multiDSWord_execCut_concreteWitness (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (hmsgPoly : PolynomiallyBounded msgCap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSExecCutSource n control).Eligible control A) :
    Computational.ConcreteWitness (multiDSExecCutRuntimeSource n control)
      (multiDSExecCutRuntimeTarget n cap msgCap control) (multiDSWordProtocol n (n - 1) cap msgCap)
      (fMultiBCWord n cap msgCap).toProtocol A (compSim (multiDSWordSim n (n - 1) cap msgCap) A)
      (fun _ b => b) (fun _ _ => 0) :=
  (multiDSWord_execCut_concreteWitness_of_card_le n (n - 1) hcap hmsgCap hmsgPoly control hA).mono
    (fun _ b => b) (fun _ b => b) (fun _ _ => 0) id
    (fun _ _ C _ _ h => ⟨⟨h.1, card_le_pred_or_eq_univ C⟩, h.2⟩)
    (fun _ _ _ _ _ _ ht => ht)
    (fun _ _ => le_rfl)

/-- Library theorem: concrete `Computational.RuntimeBudget` emulation for dishonest-majority
(`t = n - 1`) multi-session Dolev–Strong (`multiDSWordProtocol` into
`multiDSExecCutRuntimeTarget`). -/
theorem multiDSWord_execCut_concreteEmulates (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (hmsgPoly : PolynomiallyBounded msgCap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (multiDSExecCutRuntimeSource n control)
      (multiDSExecCutRuntimeTarget n cap msgCap control) (multiDSWordProtocol n (n - 1) cap msgCap)
      (fMultiBCWord n cap msgCap).toProtocol (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨_, multiDSWord_execCut_concreteWitness n hcap hmsgCap hmsgPoly control hA⟩

/-- Library theorem: `Computational.Profile.execCut`-hardened dummy-adversary witness for
dishonest-majority (`t = n - 1`) multi-session Dolev–Strong across all static corruption sets. -/
theorem multiDSWord_execCut_dummy_witness (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (hmsgPoly : PolynomiallyBounded msgCap) :
    Computational.Witness (multiBCPartyPort n) (multiDSRoutedNetPort n)
      (multiDSExecCutSource n (multiDSRoutedNetPort n))
      (multiDSExecCutTarget n cap msgCap (multiDSRoutedNetPort n))
      (multiDSWordProtocol n (n - 1) cap msgCap) (fMultiBCWord n cap msgCap).toProtocol
      (dummyAdversary n (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
        (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
      (multiDSWordSim n (n - 1) cap msgCap) :=
  (multiDSWord_execCut_dummy_witness_of_card_le n (n - 1) hcap hmsgCap hmsgPoly).mono id
    (fun C _ hz => ⟨hz.1, hz.2, card_le_pred_or_eq_univ C⟩)
    (fun _ _ _ ht => ht)

/-- Library theorem: `Computational.Profile.execCut`-hardened admissible-adversary witness for
dishonest-majority (`t = n - 1`) multi-session Dolev–Strong across all static corruption sets. -/
theorem multiDSWord_execCut_admissible_witness (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (hmsgPoly : PolynomiallyBounded msgCap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSExecCutSource n control).Eligible control A) :
    Computational.Witness (multiBCPartyPort n) control
      (multiDSExecCutSource n control) (multiDSExecCutTarget n cap msgCap control)
      (multiDSWordProtocol n (n - 1) cap msgCap) (fMultiBCWord n cap msgCap).toProtocol A
      (compSim (multiDSWordSim n (n - 1) cap msgCap) A) :=
  (multiDSWord_execCut_concreteWitness n hcap hmsgCap hmsgPoly control hA).toWitness_runtime
    (.const 0) fun _ _ => negligible_zero

/-- Library theorem: `Computational.Profile.execCut`-hardened asymptotic emulation for
dishonest-majority (`t = n - 1`) multi-session Dolev–Strong over all `SteadyAdversaryAdmissible`
adversaries, all `HasPolyRequestCost` environments, and arbitrary static corruption sets. -/
theorem multiDSWord_emulatesOn_execCut_admissible (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (hmsgPoly : PolynomiallyBounded msgCap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiBCPartyPort n) control
      (multiDSExecCutSource n control) (multiDSExecCutTarget n cap msgCap control)
      (multiDSWordProtocol n (n - 1) cap msgCap) (fMultiBCWord n cap msgCap).toProtocol :=
  (multiDSWord_execCut_concreteEmulates n hcap hmsgCap hmsgPoly control).toEmulatesOn_runtime
    (.const 0) fun _ _ => negligible_zero

/-- Library theorem: uniform closed strict-PPT output distribution (`IsPPT`) for the untruncated
ideal execution of `fMultiBCWord` with `compSim (multiDSWordSim n (n - 1) cap msgCap) A` across
every `multiDSExecCutSource` test. -/
theorem isPPT_ideal_exec_multiDS_execCut (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (hmsgPoly : PolynomiallyBounded msgCap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSExecCutSource n control).Eligible control A)
    {C : Finset (Fin n)}
    {Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R}
    (hz : (multiDSExecCutSource n control).Tests (multiBCPartyPort n) control A C Z) :
    IsPPT encBool fun κ z =>
      exec (fMultiBCWord n cap msgCap).toProtocol
        (compSim (multiDSWordSim n (n - 1) cap msgCap) A) C Z κ z :=
  isPPT_ideal_exec_multiDS_execCut_of_card_le n (n - 1) hcap hmsgCap hmsgPoly control hA
    ⟨hz.1, hz.2, card_le_pred_or_eq_univ C⟩

/-- Library theorem: uniform closed strict-PPT output distribution (`IsPPT`) for the untruncated
real execution of `multiDSWordProtocol` (`t = n - 1`) across every `multiDSExecCutSource` test
(requiring no `PolynomiallyBounded` bound on `msgCap`). -/
theorem isPPT_real_exec_multiDS_execCut (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSExecCutSource n control).Eligible control A)
    {C : Finset (Fin n)}
    {Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R}
    (hz : (multiDSExecCutSource n control).Tests (multiBCPartyPort n) control A C Z) :
    IsPPT encBool fun κ z =>
      exec (multiDSWordProtocol n (n - 1) cap msgCap) A C Z κ z :=
  isPPT_real_exec_multiDS_execCut_of_card_le n (n - 1) hcap hmsgCap control hA
    ⟨hz.1, hz.2, card_le_pred_or_eq_univ C⟩

end Cslib.Crypto.Protocols.UC.DolevStrong

end
