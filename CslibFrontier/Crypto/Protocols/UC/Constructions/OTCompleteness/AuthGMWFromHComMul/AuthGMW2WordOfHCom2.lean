/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordOfHCom2
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2WordOfHComAnd
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordState
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Two-party authenticated GMW over homomorphic commitments and string oblivious transfer

Intermediate step toward #1212. The word-state two-party authenticated-GMW hybrid
`authGMW2HybridWord cap` calls the committed-multiplication functionality
`fHComMulWord (authGMW2MulCap cap)`. This module replaces that call by the word-state protocol
`hComMulWordProtocolOfHCom2 (authGMW2MulCap cap)`, which runs over the ideal two-party homomorphic
commitment functionality `fHCom2Word` and the ideal string oblivious transfer `fMulOTWord`
(eliminating `fHComAndWord`), and proves that the composite `authGMW2WordProtocolOfHCom2 cap`
emulates `fAuthGMWWord 2 cap` and `fAuthGMW 2 cap`.

The security proof factors through `authGMW2WordProtocolOfHComAnd cap`. Lifting the session-`0`
committed-AND simulator `hComMulWordSlotSimOfHCom2 (authGMW2MulCap cap)` past the outer network via
`hybridSim` and composing it on top of `authGMW2WordSimOfHComAnd cap` yields the straight-line
simulator `authGMW2WordSimOfHCom2 cap`. Because `hComMulWordSlotSimOfHCom2` is
`SteadyAdversaryAdmissible`, `SteadyAdversaryAdmissible.hybridSim` and
`isPPT_compSim_authGMW2WordSimOfHComAnd` give its strict-PPT certificate directly without needing
closure of `SteadyAdversaryAdmissible` under `compSim`. The protocol's strict-PPT certificate comes
from `authGMW2HybridWord_isPPT_compose` and `hComMulWordProtocolOfHCom2_isPPT`. Gluing
`advantage_hComMulWordProtocolOfHCom2_slotSim_le` with
`advantage_authGMW2WordProtocolOfHComAnd_compSim_le` via `exec_compose_dummy`,
`eval_exec_compose_hybridSim`, and `advantage_triangle` yields the error bound
`hComMulOfHCom2Err (authGMW2MulCap cap) κ` at capacity `authGMW2MulCap cap κ = 6 * cap κ + 1`.

## Model boundary

Every result is an intermediate step toward #1212, not a registered textbook endpoint and not
unrestricted `Computational.Realizes`. The model is this library's two-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/Computational.lean`, `PPT.lean`, and `RuntimeConcrete.lean`),
with no computational hardness assumption. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

* **Synchronous barrier.** `authGMW2HybridWord` keeps a monolithic `AGMWNetQ.finalizeWire`
  activation that reads both honest parties' uncommunicated wire-command lists, skips the check for
  corrupted parties, and marks the honest ready logs in one step; its `AGMWNetQ.abort` command is
  gated on the corruption set being nonempty. Replacing `fHComMulWord` below that hybrid does not
  remove the barrier. Emulation and witness theorems that inherit it carry the suffix
  `_of_syncBarrier`.
* **Hybrid functionalities.** `fHCom2Word` and `fMulOTWord` remain ideal. Inside
  `hComMulWordProtocolOfHCom2`, `comAndHybridWord` keeps the authenticated proof-announcement check
  of `ComAndNetQ.sendChallenge`, and the challenge deliveries of both the committed-AND and
  committed-multiplication layers accept adversary-supplied bit lists. Realizing `fHCom2Word` and
  `fMulOTWord` from bit oblivious transfer is unresolved scope of #1212.
* **Adversaries.** `authGMW2OfHCom2Source` restricts general adversaries to
  `SteadyAdversaryAdmissible` (#5293) and places no condition on environments beyond strict PPT.
  `dummyAdversary` satisfies the restriction unconditionally.
* **Uncapped target.** `authGMW2Target` is `Computational.Profile.all`, without a
  `Computational.ExecCap` bound (#10521).
* **Error and capacity.** The pointwise bounds hold for every `cap : ℕ → ℕ`, adversary, environment
  (computationally unbounded ones included), and auxiliary input. When both parties are honest or
  both are corrupted, `eval_exec_authGMW2WordProtocolOfHComAnd_eq` drops the
  committed-multiplication term, leaving only the committed-AND term
  `mulExtCap (authGMW2MulCap cap) κ * 2⁻¹ ^ κ` (the committed-AND layer exports only the general
  bound `advantage_comAndWordProtocol_compSim_le`, not an exact zero-error identity for equal
  corruption status). Because `authGMW2MulCap cap κ = 6 * cap κ + 1 ≥ 1`, the bound remains
  strictly positive even at `cap = fun _ => 0`. The concrete theorems need `cap` to be computable in
  polynomial time from unary `κ` to binary `encNat`; the asymptotic theorems need
  `PolynomiallyBounded cap` in addition, only so that `hComMulOfHCom2Err (authGMW2MulCap cap)` is
  negligible. `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers
  rather than non-uniform advice.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMW2WordProtocolOfHCom2`: the composed protocol.
* `Cslib.Crypto.Protocols.UC.authGMW2OfHCom2CompNetPort`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfHCom2RealNetPort`: its unrouted and routed network ports.
* `Cslib.Crypto.Protocols.UC.authGMW2WordSimOfHCom2`: the composed straight-line simulator.
* `Cslib.Crypto.Protocols.UC.authGMW2OfHCom2Source`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfHCom2RuntimeSource`: asymptotic and
  `Computational.RuntimeBudget`-indexed real-world profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.authGMW2WordProtocolOfHCom2_isPPT`,
  `Cslib.Crypto.Protocols.UC.authGMW2WordSimOfHCom2_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_authGMW2WordSimOfHCom2`: strict-PPT certificates.
* `Cslib.Crypto.Protocols.UC.advantage_authGMW2WordProtocolOfHCom2_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_authGMW2WordProtocolOfHCom2_compSim_le`: pointwise
  distinguishing advantage at most `hComMulOfHCom2Err (authGMW2MulCap cap) κ`.
* `Cslib.Crypto.Protocols.UC.advantage_authGMW2WordProtocolOfHCom2_dummy_le_of_iff`: only the
  committed-AND term `mulExtCap (authGMW2MulCap cap) κ * 2⁻¹ ^ κ` remains when both parties are
  honest or both are corrupted.
* `Cslib.Crypto.Protocols.UC.authGMW2OfHCom2_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfHCom2_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfHCom2DummyWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfHCom2Witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfHCom2_emulatesOn_fAuthGMWWord_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMW2OfHCom2_emulatesOn_of_syncBarrier`: concrete and asymptotic
  emulation for all four static corruption sets.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization and
  composition in the hybrid model, adapted here to this library's word-port framework.
-/

public section

noncomputable section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, protocol, simulator, and admissibility profiles -/

/-- Network queries of `authGMW2WordProtocolOfHCom2`: outer scheduling commands beside the routed
network queries of `hComMulWordProtocolOfHCom2`. -/
abbrev AuthGMW2OfHCom2NetQ : Type := AGMWNetQ ⊕ HComMulOfHCom2RealQ

/-- Network replies of `authGMW2WordProtocolOfHCom2`. -/
abbrev AuthGMW2OfHCom2NetR : Type := AGMWNetR ⊕ HComMulOfHCom2RealR

/-- Unrouted network port of `authGMW2WordProtocolOfHCom2`. -/
abbrev authGMW2OfHCom2CompNetPort :
    WordPort AuthGMW2OfHCom2NetQ AuthGMW2OfHCom2NetR :=
  WordPort.sum agmwNetPort hComMulOfHCom2RealNetPort

/-- Statically routed real-world network port of `authGMW2WordProtocolOfHCom2`. -/
abbrev authGMW2OfHCom2RealNetPort :
    WordPort (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHCom2NetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfHCom2NetR) :=
  WordPort.sum (authGMWPartyPort 2) authGMW2OfHCom2CompNetPort

/-- Two-party authenticated-GMW word-state protocol over ideal `fHCom2Word` and `fMulOTWord`:
`authGMW2HybridWord cap` with its `fHComMulWord` calls answered by `hComMulWordProtocolOfHCom2`. -/
@[expose] def authGMW2WordProtocolOfHCom2 (cap : ℕ → ℕ) :
    Protocol 2 (AuthGMWInput 2) AuthGMWOutput AuthGMW2OfHCom2NetQ AuthGMW2OfHCom2NetR :=
  compose (authGMW2HybridWord cap) (hComMulWordProtocolOfHCom2 (authGMW2MulCap cap))

/-- Straight-line dummy-adversary simulator for `authGMW2WordProtocolOfHCom2 cap`: the session-`0`
committed-AND simulator `hComMulWordSlotSimOfHCom2`, lifted past the outer network, runs on top of
`authGMW2WordSimOfHComAnd cap`. -/
@[expose] def authGMW2WordSimOfHCom2 (cap : ℕ → ℕ) :
    Adversary 2 (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHCom2NetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfHCom2NetR)
      (RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR 2)) :=
  compSim (authGMW2WordSimOfHComAnd cap)
    (hybridSim (hComMulWordSlotSimOfHCom2 (authGMW2MulCap cap)))

/-- Real-world profile for `authGMW2WordProtocolOfHCom2 cap` over control port `control`:
adversaries are `SteadyAdversaryAdmissible` (#5293), environments are unrestricted beyond strict
PPT. -/
@[expose] def authGMW2OfHCom2Source {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHCom2NetQ AuthGMW2OfHCom2NetR Q R where
  network := authGMW2OfHCom2RealNetPort
  adversary A := SteadyAdversaryAdmissible authGMW2OfHCom2RealNetPort control A
  tester _ _ _ := True

/-- `authGMW2OfHCom2Source control` indexed by `Computational.RuntimeBudget`, with reply-cap floor
`0`. -/
@[expose] def authGMW2OfHCom2RuntimeSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHCom2NetQ AuthGMW2OfHCom2NetR Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (authGMWPartyPort 2) control
    (authGMW2OfHCom2Source control) (fun _ => 0)

/-- `dummyAdversary` is eligible for `authGMW2OfHCom2Source` at the routed real-network port. -/
theorem authGMW2OfHCom2Source_eligible_dummy :
    (authGMW2OfHCom2Source authGMW2OfHCom2RealNetPort).Eligible authGMW2OfHCom2RealNetPort
      (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 authGMW2OfHCom2RealNetPort,
    steadyAdversaryAdmissible_dummy 2 authGMW2OfHCom2RealNetPort⟩

/-! ### Strict-PPT certificates -/

private theorem computable_authGMW2MulCap {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (authGMW2MulCap cap) encUnary encNat := by
  change ComputableInPolyTime (fun κ => 6 * cap κ + 1) encUnary encNat
  realize_ppt

/-- `authGMW2WordProtocolOfHCom2 cap` is uniform strict PPT over `(authGMWPartyPort 2,
authGMW2OfHCom2CompNetPort)` whenever `cap` is computable in polynomial time from unary `κ` to
binary `encNat`. -/
theorem authGMW2WordProtocolOfHCom2_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMW2WordProtocolOfHCom2 cap).IsPPT (authGMWPartyPort 2) authGMW2OfHCom2CompNetPort :=
  authGMW2HybridWord_isPPT_compose hcap
    (hComMulWordProtocolOfHCom2_isPPT (computable_authGMW2MulCap hcap))

/-- `authGMW2WordSimOfHCom2 cap` is uniform strict PPT over `(authGMWIdealNetPort 2,
authGMW2OfHCom2RealNetPort)` whenever `cap` is computable in polynomial time from unary `κ` to
binary `encNat`. -/
theorem authGMW2WordSimOfHCom2_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMW2WordSimOfHCom2 cap).IsPPT (authGMWIdealNetPort 2) authGMW2OfHCom2RealNetPort :=
  isPPT_compSim_authGMW2WordSimOfHComAnd hcap
    ((steadyAdversaryAdmissible_hComMulWordSlotSimOfHCom2
      (computable_authGMW2MulCap hcap)).hybridSim (authGMWPartyPort 2) agmwNetPort)

/-- Every `SteadyAdversaryAdmissible` adversary attacking `authGMW2OfHCom2RealNetPort` compiles via
`authGMW2WordSimOfHCom2 cap` to a uniform strict-PPT adversary against `authGMWIdealNetPort 2`. -/
theorem isPPT_compSim_authGMW2WordSimOfHCom2 {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHCom2NetQ AuthGMW2OfHCom2NetR Q R}
    (hA : SteadyAdversaryAdmissible authGMW2OfHCom2RealNetPort control A) :
    (compSim (authGMW2WordSimOfHCom2 cap) A).IsPPT (authGMWIdealNetPort 2) control :=
  hA.isPPT_compSim (authGMW2WordSimOfHCom2_isPPT hcap)

/-! ### Pointwise statistical simulation bounds -/

/-- Replacing `hComMulWordProtocol` by `hComMulWordProtocolOfHCom2` beneath `authGMW2HybridWord`
costs at most `mulExtCap (authGMW2MulCap cap) κ * 2⁻¹ ^ κ` against the lifted session-`0`
simulator. -/
private theorem advantage_authGMW2WordProtocolOfHCom2_slotSim_le (cap : ℕ → ℕ)
    (C : Finset (Fin 2))
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput
      (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHCom2NetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfHCom2NetR)) (κ : ℕ) (z : List Bool) :
    advantage (authGMW2WordProtocolOfHCom2 cap) (authGMW2WordProtocolOfHComAnd cap)
      (dummyAdversary 2 _ _)
      (hybridSim (hComMulWordSlotSimOfHCom2 (authGMW2MulCap cap))) C Z κ z ≤
      (mulExtCap (authGMW2MulCap cap) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  rw [advantage, authGMW2WordProtocolOfHCom2, authGMW2WordProtocolOfHComAnd,
    exec_compose_dummy, eval_exec_compose_hybridSim]
  exact advantage_hComMulWordProtocolOfHCom2_slotSim_le _ C _ κ z

/-- When both parties are honest or both are corrupted, `authGMW2WordSimOfHComAnd cap` is exact, so
only the committed-AND error `mulExtCap (authGMW2MulCap cap) κ * 2⁻¹ ^ κ` remains against
`dummyAdversary`, for every capacity, environment, and auxiliary input. -/
theorem advantage_authGMW2WordProtocolOfHCom2_dummy_le_of_iff (cap : ℕ → ℕ) {C : Finset (Fin 2)}
    (hC : (0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C)
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput
      (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHCom2NetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfHCom2NetR)) (κ : ℕ) (z : List Bool) :
    advantage (authGMW2WordProtocolOfHCom2 cap) (fAuthGMWWord 2 cap).toProtocol
      (dummyAdversary 2 _ _) (authGMW2WordSimOfHCom2 cap) C Z κ z ≤
      (mulExtCap (authGMW2MulCap cap) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  have hexact :
      (exec (authGMW2WordProtocolOfHComAnd cap)
        (hybridSim (hComMulWordSlotSimOfHCom2 (authGMW2MulCap cap))) C Z κ z).eval =
      (exec (fAuthGMWWord 2 cap).toProtocol (authGMW2WordSimOfHCom2 cap) C Z κ z).eval := by
    rw [exec_eq_exec_dummy, authGMW2WordSimOfHCom2, exec_compSim]
    exact eval_exec_authGMW2WordProtocolOfHComAnd_eq cap hC _ κ z
  have h := advantage_authGMW2WordProtocolOfHCom2_slotSim_le cap C Z κ z
  rwa [advantage, hexact] at h

/-- Pointwise distinguishing advantage at most `hComMulOfHCom2Err (authGMW2MulCap cap) κ` between
`authGMW2WordProtocolOfHCom2 cap` with `dummyAdversary` and `fAuthGMWWord 2 cap` with
`authGMW2WordSimOfHCom2 cap`, for every static corruption set, capacity, environment, and auxiliary
input. -/
theorem advantage_authGMW2WordProtocolOfHCom2_dummy_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput
      (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHCom2NetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfHCom2NetR)) (κ : ℕ) (z : List Bool) :
    advantage (authGMW2WordProtocolOfHCom2 cap) (fAuthGMWWord 2 cap).toProtocol
      (dummyAdversary 2 _ _) (authGMW2WordSimOfHCom2 cap) C Z κ z ≤
      hComMulOfHCom2Err (authGMW2MulCap cap) κ :=
  (advantage_triangle _ (authGMW2WordProtocolOfHComAnd cap) _ _
    (hybridSim (hComMulWordSlotSimOfHCom2 (authGMW2MulCap cap))) _ C Z κ z).trans
    (add_le_add (advantage_authGMW2WordProtocolOfHCom2_slotSim_le cap C Z κ z)
      (advantage_authGMW2WordProtocolOfHComAnd_compSim_le cap _ C Z κ z))

/-- Pointwise distinguishing advantage at most `hComMulOfHCom2Err (authGMW2MulCap cap) κ` for an
arbitrary, possibly unbounded, adversary `A` and the simulator
`compSim (authGMW2WordSimOfHCom2 cap) A`. -/
theorem advantage_authGMW2WordProtocolOfHCom2_compSim_le (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHCom2NetQ AuthGMW2OfHCom2NetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (authGMW2WordProtocolOfHCom2 cap) (fAuthGMWWord 2 cap).toProtocol A
      (compSim (authGMW2WordSimOfHCom2 cap) A) C Z κ z ≤
      hComMulOfHCom2Err (authGMW2MulCap cap) κ := by
  rw [advantage_compSim]
  exact advantage_authGMW2WordProtocolOfHCom2_dummy_le cap C _ κ z

/-! ### Concrete and asymptotic emulation -/

/-- Intermediate step toward #1212 under the module's model boundary (synchronous barrier, ideal
`fHCom2Word` and `fMulOTWord`, `SteadyAdversaryAdmissible` adversaries, uncapped target; not ITM UC
[Canetti2020]): `Computational.RuntimeBudget`-indexed witness pairing any eligible adversary `A`
with `compSim (authGMW2WordSimOfHCom2 cap) A`, with the identity budget map and error
`hComMulOfHCom2Err (authGMW2MulCap cap) κ`. No polynomial bound on `cap` is required. -/
theorem authGMW2OfHCom2_concreteWitness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHCom2NetQ AuthGMW2OfHCom2NetR Q R}
    (hA : (authGMW2OfHCom2Source control).Eligible control A) :
    Computational.ConcreteWitness (authGMW2OfHCom2RuntimeSource control)
      (authGMW2RuntimeTarget control) (authGMW2WordProtocolOfHCom2 cap)
      (fAuthGMWWord 2 cap).toProtocol A (compSim (authGMW2WordSimOfHCom2 cap) A) (fun _ b => b)
      (fun κ _ => hComMulOfHCom2Err (authGMW2MulCap cap) κ) where
  eligible := ⟨isPPT_compSim_authGMW2WordSimOfHCom2 hcap hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ C Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    advantage_authGMW2WordProtocolOfHCom2_compSim_le cap A C Z κ z

/-- Intermediate step toward #1212 under the module's model boundary (synchronous barrier, ideal
`fHCom2Word` and `fMulOTWord`, `SteadyAdversaryAdmissible` adversaries, uncapped target; not ITM UC
[Canetti2020]): `authGMW2WordProtocolOfHCom2 cap` concretely emulates `fAuthGMWWord 2 cap` at every
`Computational.RuntimeBudget`, with error `hComMulOfHCom2Err (authGMW2MulCap cap) κ`. -/
theorem authGMW2OfHCom2_concreteEmulates_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (authGMW2OfHCom2RuntimeSource control)
      (authGMW2RuntimeTarget control) (authGMW2WordProtocolOfHCom2 cap)
      (fAuthGMWWord 2 cap).toProtocol (fun _ b => b)
      (fun κ _ => hComMulOfHCom2Err (authGMW2MulCap cap) κ) :=
  fun _ hA => ⟨_, authGMW2OfHCom2_concreteWitness_of_syncBarrier hcap control hA⟩

/-- Intermediate step toward #1212 under the module's model boundary (synchronous barrier, ideal
`fHCom2Word` and `fMulOTWord`, uncapped target; not ITM UC [Canetti2020]): against `dummyAdversary`,
`authGMW2WordSimOfHCom2 cap` itself is an asymptotic strict-PPT witness for every static corruption
set, whenever `cap` is polynomial-time computable and polynomially bounded. -/
theorem authGMW2OfHCom2DummyWitness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness (authGMWPartyPort 2) authGMW2OfHCom2RealNetPort
      (authGMW2OfHCom2Source authGMW2OfHCom2RealNetPort) (authGMW2Target _ _)
      (authGMW2WordProtocolOfHCom2 cap) (fAuthGMWWord 2 cap).toProtocol
      (dummyAdversary 2 _ _) (authGMW2WordSimOfHCom2 cap) where
  eligible := ⟨authGMW2WordSimOfHCom2_isPPT hcap, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ draw _ :=
    negligible_of_le
      (negligible_hComMulOfHCom2Err (authGMW2MulCap_polynomiallyBounded hcapPoly))
      fun κ => Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
        advantage_authGMW2WordProtocolOfHCom2_dummy_le cap C Z κ z

/-- Intermediate step toward #1212 under the module's model boundary (synchronous barrier, ideal
`fHCom2Word` and `fMulOTWord`, `SteadyAdversaryAdmissible` adversaries, uncapped target; not ITM UC
[Canetti2020]): asymptotic strict-PPT witness pairing any eligible adversary `A` with
`compSim (authGMW2WordSimOfHCom2 cap) A` for every static corruption set, whenever `cap` is
polynomial-time computable and polynomially bounded. -/
theorem authGMW2OfHCom2Witness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHCom2NetQ AuthGMW2OfHCom2NetR Q R}
    (hA : (authGMW2OfHCom2Source control).Eligible control A) :
    Computational.Witness (authGMWPartyPort 2) control (authGMW2OfHCom2Source control)
      (authGMW2Target Q R) (authGMW2WordProtocolOfHCom2 cap) (fAuthGMWWord 2 cap).toProtocol
      A (compSim (authGMW2WordSimOfHCom2 cap) A) :=
  (authGMW2OfHCom2_concreteWitness_of_syncBarrier hcap control hA).toWitness_runtime (.const 0)
    fun _ _ => negligible_hComMulOfHCom2Err (authGMW2MulCap_polynomiallyBounded hcapPoly)

/-- Intermediate step toward #1212 under the module's model boundary (synchronous barrier, ideal
`fHCom2Word` and `fMulOTWord`, `SteadyAdversaryAdmissible` adversaries, uncapped target; not
unrestricted `Computational.Realizes` and not ITM UC [Canetti2020]):
`authGMW2WordProtocolOfHCom2 cap` emulates `fAuthGMWWord 2 cap` for every static corruption set,
whenever `cap` is polynomial-time computable and polynomially bounded. -/
theorem authGMW2OfHCom2_emulatesOn_fAuthGMWWord_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort 2) control (authGMW2OfHCom2Source control)
      (authGMW2Target Q R) (authGMW2WordProtocolOfHCom2 cap) (fAuthGMWWord 2 cap).toProtocol :=
  (authGMW2OfHCom2_concreteEmulates_of_syncBarrier hcap control).toEmulatesOn_runtime (.const 0)
    fun _ _ => negligible_hComMulOfHCom2Err (authGMW2MulCap_polynomiallyBounded hcapPoly)

/-- Intermediate step toward #1212 with the same model boundary as
`authGMW2OfHCom2_emulatesOn_fAuthGMWWord_of_syncBarrier` (not ITM UC [Canetti2020]), stated for the
abstract functionality `fAuthGMW 2 cap` through the exact equivalence
`eval_exec_fAuthGMWWord_eq`. -/
theorem authGMW2OfHCom2_emulatesOn_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort 2) control (authGMW2OfHCom2Source control)
      (authGMW2Target Q R) (authGMW2WordProtocolOfHCom2 cap) (fAuthGMW 2 cap).toProtocol :=
  fun A hA =>
    let w := authGMW2OfHCom2Witness_of_syncBarrier hcap hcapPoly control hA
    ⟨compSim (authGMW2WordSimOfHCom2 cap) A, w.eligible, w.carry, fun C Z hZ =>
      (w.close C Z hZ).trans
        (Computational.Close.of_eval_eq fun κ z => eval_exec_fAuthGMWWord_eq 2 cap _ C Z κ z)⟩

end Cslib.Crypto.Protocols.UC

end
