/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordRealize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordState
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Two-party authenticated GMW over committed AND and string oblivious transfer

Intermediate step toward #1212. The word-state two-party authenticated-GMW hybrid
`authGMW2HybridWord cap` calls the committed-multiplication functionality
`fHComMulWord (authGMW2MulCap cap)`. This module replaces that call by the word-state protocol
`hComMulWordProtocol (authGMW2MulCap cap)`, which itself runs over the ideal committed-AND
functionality `fHComAndWord` and the ideal string oblivious transfer `fMulOTWord`, and proves that
the composite `authGMW2WordProtocolOfHComAnd cap` emulates `fAuthGMWWord 2 cap` and
`fAuthGMW 2 cap`.

The two single-session security results are used as black boxes: the statistical bound
`advantage_hComMulWord_dummy_le` for the multiplication protocol and the exact identity
`eval_exec_authGMW2Word_dummy_eq` for the outer hybrid are glued by the UC composition identities
`exec_compose_dummy` and `eval_exec_compose_hybridSim`. The composite therefore inherits exactly the
error of the multiplication protocol at capacity `authGMW2MulCap cap κ = 6 * cap κ + 1`. The
strict-PPT certificates compose through
`CslibFrontier/Crypto/Protocols/UC/PPT/SteadyComposition.lean`.

## Model boundary

Every result is an intermediate step toward #1212, not a registered textbook endpoint and not
unrestricted `Computational.Realizes`. The model is this library's two-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/Computational.lean`, `PPT.lean`, and `RuntimeConcrete.lean`),
with no computational hardness assumption. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

* **Synchronous barrier.** `authGMW2HybridWord` keeps a monolithic `finalizeWire` activation that
  reads both honest parties' uncommunicated `wireCmd` lists, skips the check for corrupted parties,
  and marks the honest `ready` logs in one step; its `AGMWNetQ.abort` command is gated on the
  corruption set being nonempty. Replacing `fHComMulWord` below that hybrid does not remove the
  barrier. Theorems that inherit it carry the suffix `_of_syncBarrier`.
* **Hybrid functionalities.** `fHComAndWord` and `fMulOTWord` remain ideal. Realizing them from bit
  oblivious transfer is unresolved scope of #1212.
* **Adversaries.** `authGMW2OfHComAndSource` restricts general adversaries to
  `SteadyAdversaryAdmissible` (#5293) and places no condition on environments beyond strict PPT.
  `dummyAdversary` satisfies the restriction unconditionally.
* **Uncapped target.** `authGMW2Target` is `Computational.Profile.all`, without a
  `Computational.ExecCap` bound (#10521).
* **Error and capacity.** The pointwise bounds hold for every `cap : ℕ → ℕ`, adversary, environment
  (computationally unbounded ones included), and auxiliary input. The concrete theorems need `cap`
  to be computable in polynomial time from unary `κ` to binary `encNat`; the asymptotic theorems
  need `PolynomiallyBounded cap` in addition, only so that the error is negligible.
  `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers rather than
  non-uniform advice.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMW2WordProtocolOfHComAnd`: the composed protocol.
* `Cslib.Crypto.Protocols.UC.authGMW2OfHComAndCompNetPort`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfHComAndRealNetPort`: its unrouted and routed network ports.
* `Cslib.Crypto.Protocols.UC.authGMW2WordSimOfHComAnd`: the composed straight-line simulator.
* `Cslib.Crypto.Protocols.UC.authGMW2OfHComAndSource`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfHComAndRuntimeSource`: asymptotic and
  `Computational.RuntimeBudget`-indexed real-world profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.authGMW2WordProtocolOfHComAnd_isPPT`,
  `Cslib.Crypto.Protocols.UC.authGMW2WordSimOfHComAnd_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_authGMW2WordSimOfHComAnd`: strict-PPT certificates.
* `Cslib.Crypto.Protocols.UC.advantage_authGMW2WordProtocolOfHComAnd_compSim_le`: pointwise
  distinguishing advantage at most `authGMW2MulCap cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)`.
* `Cslib.Crypto.Protocols.UC.eval_exec_authGMW2WordProtocolOfHComAnd_eq`: exact equality when both
  parties are honest or both are corrupted.
* `Cslib.Crypto.Protocols.UC.authGMW2OfHComAnd_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfHComAnd_emulatesOn_fAuthGMWWord_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfHComAnd_emulatesOn_of_syncBarrier`: concrete and asymptotic
  emulation for all four static corruption sets.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization and
  composition in the hybrid model, adapted here to this library's word-port framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM HComMulSimWord
open scoped NNReal

/-! ### Ports, protocol, simulator, and admissibility profiles -/

/-- Network queries of `authGMW2WordProtocolOfHComAnd`: outer scheduling commands beside the routed
network queries of `hComMulWordProtocol`. -/
abbrev AuthGMW2OfHComAndNetQ : Type := AGMWNetQ ⊕ RoutedNetQ 2 HComMulInput HComMulCompNetQ

/-- Network replies of `authGMW2WordProtocolOfHComAnd`. -/
abbrev AuthGMW2OfHComAndNetR : Type := AGMWNetR ⊕ RoutedNetR HComMulOutput HComMulCompNetR

/-- Unrouted network port of `authGMW2WordProtocolOfHComAnd`. -/
noncomputable abbrev authGMW2OfHComAndCompNetPort :
    WordPort AuthGMW2OfHComAndNetQ AuthGMW2OfHComAndNetR :=
  WordPort.sum agmwNetPort hcomMulRealNetPort

/-- Statically routed real-world network port of `authGMW2WordProtocolOfHComAnd`. -/
noncomputable abbrev authGMW2OfHComAndRealNetPort :
    WordPort (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHComAndNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfHComAndNetR) :=
  WordPort.sum (authGMWPartyPort 2) authGMW2OfHComAndCompNetPort

/-- Two-party authenticated-GMW word-state protocol over ideal `fHComAndWord` and `fMulOTWord`:
`authGMW2HybridWord cap` with its `fHComMulWord` calls answered by `hComMulWordProtocol`. -/
@[expose] def authGMW2WordProtocolOfHComAnd (cap : ℕ → ℕ) :
    Protocol 2 (AuthGMWInput 2) AuthGMWOutput AuthGMW2OfHComAndNetQ AuthGMW2OfHComAndNetR :=
  compose (authGMW2HybridWord cap) (hComMulWordProtocol (authGMW2MulCap cap))

/-- Straight-line dummy-adversary simulator for `authGMW2WordProtocolOfHComAnd cap`: the
multiplication simulator, lifted past the outer network, runs on top of `authGMW2SimWord cap`. -/
@[expose] def authGMW2WordSimOfHComAnd (cap : ℕ → ℕ) :
    Adversary 2 (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHComAndNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfHComAndNetR)
      (RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR 2)) :=
  compSim (authGMW2SimWord cap) (hybridSim (hComMulSimWord (authGMW2MulCap cap)))

/-- Real-world profile for `authGMW2WordProtocolOfHComAnd cap` over control port `control`:
adversaries are `SteadyAdversaryAdmissible` (#5293), environments are unrestricted beyond strict
PPT. -/
@[expose] noncomputable def authGMW2OfHComAndSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHComAndNetQ AuthGMW2OfHComAndNetR Q R where
  network := authGMW2OfHComAndRealNetPort
  adversary A := SteadyAdversaryAdmissible authGMW2OfHComAndRealNetPort control A
  tester _ _ _ := True

/-- `authGMW2OfHComAndSource control` indexed by `Computational.RuntimeBudget`, with reply-cap floor
`0`. -/
@[expose] noncomputable def authGMW2OfHComAndRuntimeSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHComAndNetQ AuthGMW2OfHComAndNetR Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (authGMWPartyPort 2) control
    (authGMW2OfHComAndSource control) (fun _ => 0)

/-- `dummyAdversary` is eligible for `authGMW2OfHComAndSource` at the routed real-network port. -/
theorem authGMW2OfHComAndSource_eligible_dummy :
    (authGMW2OfHComAndSource authGMW2OfHComAndRealNetPort).Eligible authGMW2OfHComAndRealNetPort
      (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 authGMW2OfHComAndRealNetPort,
    steadyAdversaryAdmissible_dummy 2 authGMW2OfHComAndRealNetPort⟩

/-! ### Strict-PPT certificates -/

private theorem computable_authGMW2MulCap {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (authGMW2MulCap cap) encUnary encNat := by
  change ComputableInPolyTime (fun κ => 6 * cap κ + 1) encUnary encNat
  realize_ppt

/-- `authGMW2WordProtocolOfHComAnd cap` is uniform strict PPT over `(authGMWPartyPort 2,
authGMW2OfHComAndCompNetPort)` whenever `cap` is computable in polynomial time from unary `κ` to
binary `encNat`. -/
theorem authGMW2WordProtocolOfHComAnd_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMW2WordProtocolOfHComAnd cap).IsPPT (authGMWPartyPort 2) authGMW2OfHComAndCompNetPort :=
  authGMW2HybridWord_isPPT_compose hcap
    (hComMulWordProtocol_isPPT (computable_authGMW2MulCap hcap))

/-- `authGMW2WordSimOfHComAnd cap` is uniform strict PPT over `(authGMWIdealNetPort 2,
authGMW2OfHComAndRealNetPort)` whenever `cap` is computable in polynomial time from unary `κ` to
binary `encNat`. -/
theorem authGMW2WordSimOfHComAnd_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMW2WordSimOfHComAnd cap).IsPPT (authGMWIdealNetPort 2) authGMW2OfHComAndRealNetPort :=
  isPPT_compSim_authGMW2SimWord hcap
    ((steadyAdversaryAdmissible_hComMulSimWord (computable_authGMW2MulCap hcap)).hybridSim
      (authGMWPartyPort 2) agmwNetPort)

/-- Every `SteadyAdversaryAdmissible` adversary attacking `authGMW2OfHComAndRealNetPort` compiles
via `authGMW2WordSimOfHComAnd cap` to a uniform strict-PPT adversary against
`authGMWIdealNetPort 2`. -/
theorem isPPT_compSim_authGMW2WordSimOfHComAnd {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHComAndNetQ AuthGMW2OfHComAndNetR Q R}
    (hA : SteadyAdversaryAdmissible authGMW2OfHComAndRealNetPort control A) :
    (compSim (authGMW2WordSimOfHComAnd cap) A).IsPPT (authGMWIdealNetPort 2) control :=
  hA.isPPT_compSim (authGMW2WordSimOfHComAnd_isPPT hcap)

/-! ### Pointwise statistical simulation bounds -/

/-- The ideal execution with the composed simulator is the ideal execution of the multiplication
layer, with the outer hybrid absorbed into the environment. -/
private theorem eval_exec_authGMW2WordSimOfHComAnd_eq (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput
      (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHComAndNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfHComAndNetR)) (κ : ℕ) (z : List Bool) :
    (exec (fAuthGMWWord 2 cap).toProtocol (authGMW2WordSimOfHComAnd cap) C Z κ z).eval =
      (exec (fHComMulWord (authGMW2MulCap cap)).toProtocol (hComMulSimWord (authGMW2MulCap cap)) C
        (absorbHybrid C (authGMW2HybridWord cap) Z) κ z).eval := by
  rw [authGMW2WordSimOfHComAnd, exec_compSim, ← eval_exec_authGMW2Word_dummy_eq,
    ← exec_eq_exec_dummy]
  exact eval_exec_compose_hybridSim _ _ _ C Z κ z

/-- Exact execution equality with `authGMW2WordSimOfHComAnd cap` against `dummyAdversary` when both
parties are honest or both are corrupted, for every capacity, environment, and auxiliary input. -/
theorem eval_exec_authGMW2WordProtocolOfHComAnd_eq (cap : ℕ → ℕ) {C : Finset (Fin 2)}
    (hC : (0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C)
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput
      (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHComAndNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfHComAndNetR)) (κ : ℕ) (z : List Bool) :
    (exec (authGMW2WordProtocolOfHComAnd cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fAuthGMWWord 2 cap).toProtocol (authGMW2WordSimOfHComAnd cap) C Z κ z).eval := by
  rw [authGMW2WordProtocolOfHComAnd, exec_compose_dummy, eval_exec_authGMW2WordSimOfHComAnd_eq]
  by_cases h : (0 : Fin 2) ∈ C
  · exact eval_exec_hComMulWord_bothCorrupt _ κ h (hC.mp h) _ z
  · exact eval_exec_hComMulWord_bothHonest _ κ h (mt hC.mpr h) _ z

/-- Pointwise distinguishing advantage at most `authGMW2MulCap cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)`
between `authGMW2WordProtocolOfHComAnd cap` with `dummyAdversary` and `fAuthGMWWord 2 cap` with
`authGMW2WordSimOfHComAnd cap`, for every static corruption set, capacity, environment, and
auxiliary input. -/
theorem advantage_authGMW2WordProtocolOfHComAnd_dummy_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput
      (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHComAndNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfHComAndNetR)) (κ : ℕ) (z : List Bool) :
    advantage (authGMW2WordProtocolOfHComAnd cap) (fAuthGMWWord 2 cap).toProtocol
      (dummyAdversary 2 _ _) (authGMW2WordSimOfHComAnd cap) C Z κ z ≤
      (authGMW2MulCap cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  rw [advantage, authGMW2WordProtocolOfHComAnd, exec_compose_dummy,
    eval_exec_authGMW2WordSimOfHComAnd_eq]
  exact advantage_hComMulWord_dummy_le _ C _ κ z

/-- Pointwise distinguishing advantage at most `authGMW2MulCap cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)` for
an arbitrary, possibly unbounded, adversary `A` and the simulator
`compSim (authGMW2WordSimOfHComAnd cap) A`. -/
theorem advantage_authGMW2WordProtocolOfHComAnd_compSim_le (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHComAndNetQ AuthGMW2OfHComAndNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (authGMW2WordProtocolOfHComAnd cap) (fAuthGMWWord 2 cap).toProtocol A
      (compSim (authGMW2WordSimOfHComAnd cap) A) C Z κ z ≤
      (authGMW2MulCap cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  rw [advantage, exec_eq_exec_dummy, exec_compSim]
  exact advantage_authGMW2WordProtocolOfHComAnd_dummy_le cap C (absorbAdversary C A Z) κ z

/-! ### Concrete and asymptotic emulation -/

/-- Intermediate step toward #1212 under the module's model boundary (synchronous barrier, ideal
`fHComAndWord` and `fMulOTWord`, `SteadyAdversaryAdmissible` adversaries, uncapped target; not ITM
UC [Canetti2020]): `Computational.RuntimeBudget`-indexed witness pairing any eligible adversary `A`
with `compSim (authGMW2WordSimOfHComAnd cap) A`, with the identity budget map and error
`authGMW2MulCap cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)`. No polynomial bound on `cap` is required. -/
theorem authGMW2OfHComAnd_concreteWitness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHComAndNetQ AuthGMW2OfHComAndNetR Q R}
    (hA : (authGMW2OfHComAndSource control).Eligible control A) :
    Computational.ConcreteWitness (authGMW2OfHComAndRuntimeSource control)
      (authGMW2RuntimeTarget control) (authGMW2WordProtocolOfHComAnd cap)
      (fAuthGMWWord 2 cap).toProtocol A (compSim (authGMW2WordSimOfHComAnd cap) A) (fun _ b => b)
      (fun κ _ => (authGMW2MulCap cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) where
  eligible := ⟨isPPT_compSim_authGMW2WordSimOfHComAnd hcap hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ C Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    advantage_authGMW2WordProtocolOfHComAnd_compSim_le cap A C Z κ z

/-- Intermediate step toward #1212 under the module's model boundary (synchronous barrier, ideal
`fHComAndWord` and `fMulOTWord`, `SteadyAdversaryAdmissible` adversaries, uncapped target; not ITM
UC [Canetti2020]): `authGMW2WordProtocolOfHComAnd cap` concretely emulates `fAuthGMWWord 2 cap` at
every `Computational.RuntimeBudget`, with error `authGMW2MulCap cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)`. -/
theorem authGMW2OfHComAnd_concreteEmulates_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (authGMW2OfHComAndRuntimeSource control)
      (authGMW2RuntimeTarget control) (authGMW2WordProtocolOfHComAnd cap)
      (fAuthGMWWord 2 cap).toProtocol (fun _ b => b)
      (fun κ _ => (authGMW2MulCap cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  fun _ hA => ⟨_, authGMW2OfHComAnd_concreteWitness_of_syncBarrier hcap control hA⟩

/-- Intermediate step toward #1212 under the module's model boundary (synchronous barrier, ideal
`fHComAndWord` and `fMulOTWord`, uncapped target; not ITM UC [Canetti2020]): against
`dummyAdversary`, `authGMW2WordSimOfHComAnd cap` itself is an asymptotic strict-PPT witness for
every static corruption set, whenever `cap` is polynomial-time computable and polynomially
bounded. -/
theorem authGMW2OfHComAndDummyWitness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness (authGMWPartyPort 2) authGMW2OfHComAndRealNetPort
      (authGMW2OfHComAndSource authGMW2OfHComAndRealNetPort) (authGMW2Target _ _)
      (authGMW2WordProtocolOfHComAnd cap) (fAuthGMWWord 2 cap).toProtocol
      (dummyAdversary 2 _ _) (authGMW2WordSimOfHComAnd cap) where
  eligible := ⟨authGMW2WordSimOfHComAnd_isPPT hcap, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ draw _ :=
    negligible_of_le (negligible_hComMulWord_error (authGMW2MulCap_polynomiallyBounded hcapPoly))
      fun κ => Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
        advantage_authGMW2WordProtocolOfHComAnd_dummy_le cap C Z κ z

/-- Intermediate step toward #1212 under the module's model boundary (synchronous barrier, ideal
`fHComAndWord` and `fMulOTWord`, `SteadyAdversaryAdmissible` adversaries, uncapped target; not
unrestricted `Computational.Realizes` and not ITM UC [Canetti2020]):
`authGMW2WordProtocolOfHComAnd cap` emulates `fAuthGMWWord 2 cap` for every static corruption set,
whenever `cap` is polynomial-time computable and polynomially bounded. -/
theorem authGMW2OfHComAnd_emulatesOn_fAuthGMWWord_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort 2) control (authGMW2OfHComAndSource control)
      (authGMW2Target Q R) (authGMW2WordProtocolOfHComAnd cap) (fAuthGMWWord 2 cap).toProtocol :=
  (authGMW2OfHComAnd_concreteEmulates_of_syncBarrier hcap control).toEmulatesOn_runtime (.const 0)
    fun _ _ => negligible_hComMulWord_error (authGMW2MulCap_polynomiallyBounded hcapPoly)

/-- Intermediate step toward #1212 with the same model boundary as
`authGMW2OfHComAnd_emulatesOn_fAuthGMWWord_of_syncBarrier` (not ITM UC [Canetti2020]), stated for
the abstract functionality `fAuthGMW 2 cap` through the exact equivalence
`eval_exec_fAuthGMWWord_eq`. -/
theorem authGMW2OfHComAnd_emulatesOn_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort 2) control (authGMW2OfHComAndSource control)
      (authGMW2Target Q R) (authGMW2WordProtocolOfHComAnd cap) (fAuthGMW 2 cap).toProtocol :=
  fun A hA =>
    let ⟨S, w⟩ :=
      authGMW2OfHComAnd_emulatesOn_fAuthGMWWord_of_syncBarrier hcap hcapPoly control A hA
    ⟨S, w.eligible, w.carry, fun C Z hZ => Game.Indistinguishable.trans (w.close C Z hZ)
      (Computational.Close.of_eval_eq fun κ z => eval_exec_fAuthGMWWord_eq 2 cap S C Z κ z)⟩

end Cslib.Crypto.Protocols.UC
