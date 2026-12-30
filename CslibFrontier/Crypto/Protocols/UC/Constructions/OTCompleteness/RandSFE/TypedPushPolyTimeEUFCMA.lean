/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTimeEUFCMA
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeEUFCMA.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Statically Typed Push-Semantics (`UC.TypedPush`) Lift of `RandSFE.PolyTimeEUFCMA`

Transfers the EUF-CMA randomized polynomial-time SFE protocol `randSFEProtocolOfEUFCMA`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/RandSFE/PolyTimeEUFCMA.lean` and
`OfEUFCMA.lean`) into the statically typed three-role pull-to-push bridge `ucTypedPushSystem`
(`ucTypedPushGame`), using the external-query budgets and `.abort` reduction of
`RandSFE.TypedPushPolyTimeEUFCMA.Budgets`.

## Model and scope

Every theorem is an original library-only synchronous-barrier intermediate step in the
static-corruption, uniform strict-PPT word-port UC model (no external source endpoint is claimed).
Neither unrestricted `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor
`Computational.ConcreteEmulates`, nor an OT-only or PKI-free realization, nor equivalence with
interactive Turing machine UC [Canetti2020] is claimed:

* **Pull-bridge embedding, not native push or ITM UC:** every statement concerns
  `ucTypedPushSystem π A Cset Z κ`, wrapping pull-model components (`ucProtoComp`, `ucAdvComp`,
  `ucEnvComp`). Native `PushComponent` adversaries, native `EnvComponent` environments, adaptive
  corruptions, and ITM UC are outside scope.
* **Hardness assumption.** The execution-cut witness and polynomial-time emulation theorems assume
  `WordSignatureScheme.EUFCMA` [GoldwasserMicaliRivest1988] (standard unrestricted-message EUF-CMA
  against uniform strict oracle-PPT forgers). The concrete pointwise two-forger bound (including
  its `Cset = Finset.univ` exact-equality conjunct), the modular hybrid hop, the steadiness-free
  `IsPPT encBool` output laws, and both asymmetric fuel-timeout separations hold for every
  `WordSignatureScheme` without `S.EUFCMA`.
* **Remaining local hybrids (no ideal broadcast, signature, or commitment).** The only ideal
  subroutines are two separate local (non-global, simulator-emulated) instances of `fMultiSyncNet`
  (per-session round-`0` rogue-key-capable key registration, independent honest key tables, no
  joint-state merging, and 1-bit payload caps `multiBCBitMsgCap` and `multiHComBCMsgCap`) and local
  bidirectional `fot Bool` (nested dynamic-SID sessions per unordered pair, no OT reversal, inline
  authenticated point-to-point channels).
* **Retained synchronous barriers.** Monolithic synchronous `AuthGMWNetQ.finalizeWire`,
  `AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort` remain (recorded by `_of_syncBarrier`).
* **Fixed `(n, t)`, threshold, adversaries, and environments.** `n ≥ 1` (`[NeZero n]`) for the
  asymptotic and emulation sections (pointwise bounds, budgets, and the `Cset = Finset.univ` fuel
  threshold hold for all `n : ℕ`, including `0`), and `t : ℕ` are fixed constants, not functions of
  `κ`. Emulation and pointwise bounds restrict static corruption sets to
  `Cset.card ≤ t ∨ Cset = Finset.univ`. Source profiles require strict-PPT
  `SteadyAdversaryAdmissible` adversaries and strict-PPT `HasPolyRequestCost` environments (bounded
  over all reply sequences), and target `Computational.Profile.execCut`. `Computational.Close`
  quantifies over uniform strict-PPT auxiliary-input samplers rather than non-uniform advice.
  Full-corruption exactness (at `Cset = Finset.univ`, as a conjunct of the pointwise and randomized
  emulation theorems) and both untruncated closed `IsPPT encBool` output laws (for every `Cset`)
  hold without steadiness.
* **Fuel budgets (sampling-call bounds omitted):** when `Z κ z` makes at most `bZ` external queries
  and each activation of `A κ Cset` makes at most `tA`, the real run completes by
  `ucPullBridgeFuel bZ tA` and the ideal run by
  `ucPullBridgeFuel bZ (tA * randSFESimOfEUFCMAExtBound Cset)` (`0` at `Cset = Finset.univ`, `3` at
  `n = 1, Cset = ∅`, `2` at `n ≥ 2, Cset = ∅`, and `2 * Cset.card + 4` under partial corruption).
  Total sampling-call `Machine.IsBounded` bounds are omitted because lower subroutine simulators
  export no public `IsBounded` lemma. All fuel-threshold gaps are scheduler timeouts, not attacks.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `ucTypedPush_randSFEOfEUFCMA_concrete_bound_of_syncBarrier`,
  `ucTypedPush_randSFEOfEUFCMA_indistinguishableWithin_of_syncBarrier`,
  `ucTypedPush_randSFEOfEUFCMA_hybrid_hop_of_syncBarrier`: concrete pointwise two-forger EUF-CMA
  transfer, `Game.IndistinguishableWithin`, and modular hybrid hop through
  `randSFEProtocolOfBCBitOT`.
* `ucTypedPush_randSFEOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma`,
  `isPPT_real_exec_ucTypedPushSystem_randSFEOfEUFCMA_of_cost`,
  `isPPT_ideal_exec_ucTypedPushSystem_randSFEOfEUFCMA_of_cost`: execution-cut transfer and
  steadiness-free `IsPPT encBool` output laws (with no `{F}`/`hF` premise on the real output law).
* `exists_randSFEOfEUFCMA_ucTypedPush_fsfeRandPolyTime_of_syncBarrier_of_eufCma`,
  `exists_randSFEOfEUFCMA_ucTypedPush_fsfePolyTime_of_syncBarrier_of_eufCma`: circuit-free
  randomized and zero-tape deterministic polynomial-time SFE lifts into `ucTypedPushSystem`.
* `eval_run_ucTypedPushSystem_randSFEOfEUFCMA_univ_probe_threshold`,
  `eval_run_ucTypedPushSystem_randSFEOfEUFCMA_abort_threshold`: asymmetric initial-state
  fuel-timeout separations reusing `TypedPush.pushProbeEnv` and `TypedPush.repeatPushProbeEnv`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3:
  ideal functionality with abort adapted by `fsfeRandPolyTime`.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1–6.3: UC
  emulation and composition context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663): authenticated broadcast background.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin-share
  reduction background.
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]: EUF-CMA security background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete statistical and modular hybrid-hop transfers -/

section Pointwise

variable (S : WordSignatureScheme) (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  {AdvQ AdvR : Type}
  (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFEOfEUFCMANetQ n) (RandSFEOfEUFCMANetR n) AdvQ AdvR)

private theorem isExtQueryBounded_compSim_randSFEOfEUFCMA {κ tA : ℕ} {Cset : Finset (Fin n)}
    (hA : (A κ Cset).IsExtQueryBounded tA) :
    ((compSim (randSFESimOfEUFCMA S n t wIn wRand wOut C) A) κ Cset).IsExtQueryBounded
      (tA * randSFESimOfEUFCMAExtBound Cset) :=
  hA.comp (isExtQueryBounded_randSFESimOfEUFCMA S n t wIn wRand wOut C κ Cset)

/-- **Concrete `UC.TypedPush` realization of `fsfeRandCircuitFamily` from EUF-CMA signatures and
bit OT** (synchronous-barrier intermediate step, no `S.EUFCMA` premise; inherits the two local
`fMultiSyncNet` instances, local bidirectional `fot Bool`, and retained barriers of
`randSFEProtocolOfEUFCMA`): for every `n : ℕ` (including `0`), `t`, circuit family, adversary,
environment, and `Cset.card ≤ t ∨ Cset = Finset.univ`, once `fuel₁` and `fuel₂` meet
`ucPullBridgeFuel bZ tA` and `ucPullBridgeFuel bZ (tA * randSFESimOfEUFCMAExtBound Cset)`, both runs
have zero timeout probability, their advantage is at most the two-forger EUF-CMA bound plus
`randSFEOfBCBitOTErr … κ (2 * (max tA 1 * bZ))`, and at `Cset = Finset.univ` the output
distributions agree identically. -/
theorem ucTypedPush_randSFEOfEUFCMA_concrete_bound_of_syncBarrier
    {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * randSFESimOfEUFCMAExtBound Cset) ≤ fuel₂) :
    let wAug : ℕ → ℕ := fun κ => wIn κ + wRand κ
    let C' := xorRandCircuit n wIn wRand wOut C
    let real := ucTypedPushSystem (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C) A Cset Z κ
    let ideal := ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (compSim (randSFESimOfEUFCMA S n t wIn wRand wOut C) A) Cset Z κ
    (TypedPush.run real z fuel₁).eval none = 0 ∧
      (TypedPush.run ideal z fuel₂).eval none = 0 ∧
      Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
        authGMWEufCmaErr S t (gmwCircuitFamilyCap n wAug wOut C') Cset
            (absorbHybrid Cset (maliciousGMWCircuitFamilyHybrid n wAug wOut C')
              (absorbHybrid Cset (randSFEHybrid n wRand) (absorbAdversary Cset A Z))) κ z +
          randSFEOfBCBitOTErr n wIn wRand wOut C κ (2 * (max tA 1 * bZ)) ∧
      (Cset = Finset.univ →
        (TypedPush.exec real z fuel₁).eval = (TypedPush.exec ideal z fuel₂).eval) := by
  intro wAug C' real ideal
  have hS := isExtQueryBounded_compSim_randSFEOfEUFCMA S n t wIn wRand wOut C A hA
  have hr := eval_exec_ucTypedPushSystem (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C) A Cset Z
    κ z hZ hA hfuel₁
  have hi := eval_exec_ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
    (compSim (randSFESimOfEUFCMA S n t wIn wRand wOut C) A) Cset Z κ z hZ hS hfuel₂
  refine ⟨eval_run_ucTypedPushSystem_none_eq_zero _ A Cset Z κ z hZ hA hfuel₁,
    eval_run_ucTypedPushSystem_none_eq_zero _ _ Cset Z κ z hZ hS hfuel₂, ?_, fun hu => ?_⟩
  · rw [hr, hi]
    exact advantage_randSFEOfEUFCMA_compSim_le_eufCma S t hCset C A Z κ z
      (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ)
  · rw [hr, hi, hu]
    exact eval_exec_randSFEOfEUFCMA_eq_of_univ S n t wIn wRand wOut C A Z κ z

/-- `Game.IndistinguishableWithin` transfer of `randSFEProtocolOfEUFCMA` into `ucTypedPushGame`
over an arbitrary resource type and admission predicate (synchronous-barrier intermediate step; no
`S.EUFCMA` premise). -/
theorem ucTypedPush_randSFEOfEUFCMA_indistinguishableWithin_of_syncBarrier
    {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR → Prop}
    {ε : ℕ → Resource → ℝ≥0} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, (test.corrupted.card ≤ t ∨ test.corrupted = Finset.univ) ∧
        ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * randSFESimOfEUFCMAExtBound test.corrupted) ≤ fuel₂ κ test.aux ∧
        let wAug : ℕ → ℕ := fun κ => wIn κ + wRand κ
        let C' := xorRandCircuit n wIn wRand wOut C
        authGMWEufCmaErr S t (gmwCircuitFamilyCap n wAug wOut C') test.corrupted
            (absorbHybrid test.corrupted (maliciousGMWCircuitFamilyHybrid n wAug wOut C')
              (absorbHybrid test.corrupted (randSFEHybrid n wRand)
                (absorbAdversary test.corrupted A test.env))) κ test.aux +
          randSFEOfBCBitOTErr n wIn wRand wOut C κ (2 * (max tA 1 * bZ)) ≤ ε κ r) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C) A fuel₁)
      (ucTypedPushGame (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfEUFCMA S n t wIn wRand wOut C) A) fuel₂)
      Within ε :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => by
      obtain ⟨_, _, hCset, hZ, hA, _, _, hε⟩ := hsuff κ r test hw
      exact (advantage_randSFEOfEUFCMA_compSim_le_eufCma S t hCset C A test.env κ test.aux
        (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ)).trans hε)
    (fun κ r test hw => by
      obtain ⟨bZ, tA, _, hZ, hA, hf₁, _, _⟩ := hsuff κ r test hw
      exact ⟨bZ, tA, hZ, hA, hf₁⟩)
    (fun κ r test hw => by
      obtain ⟨bZ, _, _, hZ, hA, _, hf₂, _⟩ := hsuff κ r test hw
      exact ⟨bZ, _, hZ, isExtQueryBounded_compSim_randSFEOfEUFCMA S n t wIn wRand wOut C A hA,
        hf₂⟩)

private theorem isQueryBounded_absorb_bcSim {n : ℕ} (S : WordSignatureScheme) (t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (Cset : Finset (Fin n))
    (E : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealR n)))
    (κ q : ℕ) (z : List Bool) (hq : ProbOracleComp.IsQueryBounded (E κ z) q) :
    let wAug : ℕ → ℕ := fun κ => wIn κ + wRand κ
    let C' := xorRandCircuit n wIn wRand wOut C
    ProbOracleComp.IsQueryBounded
      (absorbAdversary Cset (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wAug wOut C')
        E κ z)
      (2 * q) := by
  intro wAug C'
  have hB := isExtQueryBounded_randSFEOfEUFCMA_broadcastSim S t wIn wRand wOut C κ Cset
  refine ((ProbOracleComp.IsQueryBounded.sample _).bind fun s =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 2) (cost' := fun _ => 1)
        (fun r st => ?_)
        (hq.mul_of_le (c := 2) fun | .inl _ => Nat.zero_le _ | .inr _ => by simp) s)).mono
    (by omega)
  rcases r with pq | nq
  · exact (OracleComp.isCostBounded_run_lift _).mpr
      ((ProbOracleComp.IsQueryBounded.query _).mono (Nat.le_succ 1))
  · exact (hB nq st).interpret fun
      | .inl _ => .query _
      | .inr _ => .query _

private abbrev euBCMidSim {n : ℕ} (S : WordSignatureScheme) (t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) :=
  hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
    (NetQ := Unit) (NetR := Unit)
    (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C))

private theorem advantage_randSFEOfEUFCMA_hop1 {n : ℕ} (S : WordSignatureScheme) (t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfEUFCMANetQ n) (RandSFEOfEUFCMANetR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    Game.advantage
        (exec (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C) A Cset Z κ z).eval
        (exec (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
          (compSim (euBCMidSim S t wIn wRand wOut C) A) Cset Z κ z).eval ≤
      authGMWEufCmaErr S t
        (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C))
        Cset
        (absorbHybrid Cset
          (maliciousGMWCircuitFamilyHybrid n (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C))
          (absorbHybrid Cset (randSFEHybrid n wRand) (absorbAdversary Cset A Z))) κ z := by
  set E := absorbHybrid Cset (randSFEHybrid n wRand) (absorbAdversary Cset A Z)
  set wAug : ℕ → ℕ := fun κ => wIn κ + wRand κ
  set C' := xorRandCircuit n wIn wRand wOut C
  have h := advantage_authGMWWordProtocolOfEUFCMA_le_eufCma S t
    (gmwCircuitFamilyCap n wAug wOut C') hCset
    (absorbHybrid Cset (maliciousGMWCircuitFamilyHybrid n wAug wOut C') E) κ z
  have heq : Game.advantage
      (exec (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C) A Cset Z κ z).eval
      (exec (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
        (compSim (euBCMidSim S t wIn wRand wOut C) A) Cset Z κ z).eval =
      advantage (authGMWWordProtocolOfEUFCMA S n t (gmwCircuitFamilyCap n wAug wOut C'))
        (authGMWWordProtocolOfBCBitOT n (gmwCircuitFamilyCap n wAug wOut C'))
        (dummyAdversary n _ _)
        (hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t
          (gmwCircuitFamilyCap n wAug wOut C'))) Cset
        (absorbHybrid Cset (maliciousGMWCircuitFamilyHybrid n wAug wOut C') E) κ z := by
    rw [show Game.advantage
        (exec (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C) A Cset Z κ z).eval
        (exec (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
          (compSim (euBCMidSim S t wIn wRand wOut C) A) Cset Z κ z).eval =
        advantage (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C)
          (randSFEProtocolOfBCBitOT n wIn wRand wOut C) A
          (compSim (euBCMidSim S t wIn wRand wOut C) A) Cset Z κ z from rfl]
    rw [advantage_compSim, randSFEProtocolOfEUFCMA, randSFEProtocolOfBCBitOT, advantage_compose,
      advantage, advantage, exec_eq_exec_dummy, absorbAdversary_dummy]
    exact congrArg₂ Game.advantage (congrArg ProbComp.eval (exec_compose_dummy _ _ Cset _ κ z))
      (eval_exec_compose_hybridSim _ _ _ Cset _ κ z)
  exact heq.le.trans h

private theorem advantage_randSFEOfEUFCMA_hop2 {n : ℕ} (S : WordSignatureScheme) (t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfEUFCMANetQ n) (RandSFEOfEUFCMANetR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hu : Cset ≠ Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ q : ℕ) (z : List Bool)
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    Game.advantage
        (exec (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
          (compSim (euBCMidSim S t wIn wRand wOut C) A) Cset Z κ z).eval
        (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
          (compSim (randSFESimOfEUFCMA S n t wIn wRand wOut C) A) Cset Z κ z).eval ≤
      randSFEOfBCBitOTErr n wIn wRand wOut C κ (2 * q) := by
  have hq' := isQueryBounded_absorb_bcSim S t wIn wRand wOut C Cset
    (absorbHybrid Cset (randSFEHybrid n wRand) (absorbAdversary Cset A Z)) κ q z
    (isExtQueryBounded_absorbHybrid_randSFEHybrid n wRand Cset hq)
  have h := advantage_maliciousGMWCircuitFamilyOfBCBitOT_compSim_le n
    (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C)
    (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t
      (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C))
    Cset (absorbHybrid Cset (randSFEHybrid n wRand) (absorbAdversary Cset A Z)) κ
    (2 * q) z hq'
  refine le_of_eq_of_le ?_ (by simpa only [randSFEOfBCBitOTErr] using h)
  rw [advantage]
  refine congrArg₂ Game.advantage ?_ ?_
  · rw [exec_compSim, randSFEProtocolOfBCBitOT, eval_exec_compose_hybridSim]
  · rw [exec_compSim, randSFESimOfEUFCMA, exec_fullCorruptionSim_of_ne _ _ _ hu, exec_compSim,
      ← eval_exec_randSFEHonestSim_eq n wIn wRand wOut C hu,
      ← exec_eq_exec_dummy (randSFEProtocol n wIn wRand wOut C),
      randSFEProtocol, eval_exec_compose_hybridSim, maliciousGMWCircuitFamilySimOfEUFCMA]

/-- **Modular hybrid-hop transfer through `randSFEProtocolOfBCBitOT`** (synchronous-barrier
intermediate step, no `S.EUFCMA` premise): factoring `randSFEProtocolOfEUFCMA` through the
ideal-broadcast protocol `randSFEProtocolOfBCBitOT` puts the broadcast-layer simulator overhead
(`2`) on the middle fuel `ucPullBridgeFuel bZ (tA * 2)` and isolates the two-forger EUF-CMA error
in the first hop and `randSFEOfBCBitOTErr … κ (2 * (max tA 1 * bZ))` in the second hop. -/
theorem ucTypedPush_randSFEOfEUFCMA_hybrid_hop_of_syncBarrier
    {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuelMid fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuelMid : ucPullBridgeFuel bZ (tA * 2) ≤ fuelMid)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * randSFESimOfEUFCMAExtBound Cset) ≤ fuel₂) :
    let wAug : ℕ → ℕ := fun κ => wIn κ + wRand κ
    let C' := xorRandCircuit n wIn wRand wOut C
    let bcSim := hybridSim (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wAug wOut C')
    let real := ucTypedPushSystem (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C) A Cset Z κ
    let mid := ucTypedPushSystem (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
      (compSim bcSim A) Cset Z κ
    let ideal := ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (compSim (randSFESimOfEUFCMA S n t wIn wRand wOut C) A) Cset Z κ
    Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec mid z fuelMid).eval ≤
        authGMWEufCmaErr S t (gmwCircuitFamilyCap n wAug wOut C') Cset
          (absorbHybrid Cset (maliciousGMWCircuitFamilyHybrid n wAug wOut C')
            (absorbHybrid Cset (randSFEHybrid n wRand) (absorbAdversary Cset A Z))) κ z ∧
      Game.advantage (TypedPush.exec mid z fuelMid).eval (TypedPush.exec ideal z fuel₂).eval ≤
        randSFEOfBCBitOTErr n wIn wRand wOut C κ (2 * (max tA 1 * bZ)) := by
  intro wAug C' bcSim real mid ideal
  have h1 := advantage_randSFEOfEUFCMA_hop1 S t wIn wRand wOut C A hCset Z κ z
  have h2 : Game.advantage
      (exec (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
        (compSim (euBCMidSim S t wIn wRand wOut C) A) Cset Z κ z).eval
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfEUFCMA S n t wIn wRand wOut C) A) Cset Z κ z).eval ≤
      randSFEOfBCBitOTErr n wIn wRand wOut C κ (2 * (max tA 1 * bZ)) := by
    by_cases hu : Cset = Finset.univ
    · have h0 : authGMWEufCmaErr S t
          (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C)) Cset
          (absorbHybrid Cset
            (maliciousGMWCircuitFamilyHybrid n (fun κ => wIn κ + wRand κ) wOut
              (xorRandCircuit n wIn wRand wOut C))
            (absorbHybrid Cset (randSFEHybrid n wRand) (absorbAdversary Cset A Z))) κ z = 0 := by
        rw [hu]
        simp only [authGMWEufCmaErr, broadcastEufCmaErr, Finset.card_univ, Fintype.card_fin,
          Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      have h10 := le_antisymm (h1.trans_eq h0) bot_le
      have h1eq := Game.advantage_eq_zero_iff.mp h10
      rw [← h1eq, hu, eval_exec_randSFEOfEUFCMA_eq_of_univ S n t wIn wRand wOut C A Z κ z,
        Game.advantage_self]
      exact bot_le
    · exact advantage_randSFEOfEUFCMA_hop2 S t wIn wRand wOut C A hu Z κ (max tA 1 * bZ) z
        (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ)
  have hB : ((compSim (euBCMidSim S t wIn wRand wOut C) A) κ Cset).IsExtQueryBounded (tA * 2) :=
    hA.comp (hybridSim_isExtQueryBounded
      (isExtQueryBounded_randSFEOfEUFCMA_broadcastSim S t wIn wRand wOut C κ Cset))
  have hS := isExtQueryBounded_compSim_randSFEOfEUFCMA S n t wIn wRand wOut C A hA
  have hr := eval_exec_ucTypedPushSystem (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C) A Cset Z
    κ z hZ hA hfuel₁
  have hm := eval_exec_ucTypedPushSystem (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
    (compSim (euBCMidSim S t wIn wRand wOut C) A) Cset Z κ z hZ hB hfuelMid
  have hi := eval_exec_ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
    (compSim (randSFESimOfEUFCMA S n t wIn wRand wOut C) A) Cset Z κ z hZ hS hfuel₂
  exact ⟨(congrArg₂ Game.advantage hr hm).trans_le h1,
    (congrArg₂ Game.advantage hm hi).trans_le h2⟩

end Pointwise

/-! ### Uniform strict-PPT, `Profile.execCut`, and polynomial-time transfers -/

section Efficient

variable (S : WordSignatureScheme) {n : ℕ} (t : ℕ) [NeZero n] {wIn wRand wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hwRand : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFEOfEUFCMANetQ n) (RandSFEOfEUFCMANetR n) AdvQ AdvR}

include hwIn hwRand hC

/-- **Asymptotic `Computational.Profile.execCut` transfer** (synchronous-barrier intermediate step;
retains two local `fMultiSyncNet` instances, local bidirectional `fot Bool`, fixed `(n, t)`, static
corruption `Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible` adversaries,
and `HasPolyRequestCost` environments): under `S.EUFCMA`, for each eligible adversary `A`, the
single simulator `compSim (randSFESimOfEUFCMA …) A` (fixed before `Cset`, `Z`, and the sampler) is
eligible for `randSFEExecCutTarget`, carries every admitted test (with no `{tA}`/`hAq` gating on
`tgt.Tests`), and gives `Computational.Close` between `ucTypedPushSystem` runs at any separate fuel
schedules meeting the pull-bridge budgets. -/
theorem ucTypedPush_randSFEOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma
    {S} (eufCma : S.EUFCMA)
    (hA : (randSFEOfEUFCMAThresholdSource n t ctl).Eligible ctl A) :
    let D := compSim (randSFESimOfEUFCMA S n t wIn wRand wOut C) A
    (randSFEExecCutTarget n wIn wRand wOut C ctl).Eligible ctl D ∧
      ∀ (Cset : Finset (Fin n))
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR),
        (randSFEOfEUFCMAThresholdSource n t ctl).Tests (sfeFamilyPartyPort n) ctl A Cset Z →
        (randSFEExecCutTarget n wIn wRand wOut C ctl).Tests (sfeFamilyPartyPort n) ctl D Cset Z ∧
        ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * randSFESimOfEUFCMAExtBound Cset) ≤
            fuel₂ κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C) A Cset Z κ)
              z (fuel₁ κ z))
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol D Cset Z κ)
              z (fuel₂ κ z)) := by
  have w := randSFEOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma n t C hwIn hwRand hC ctl
    eufCma hA
  refine ⟨w.eligible, fun Cset Z hZ => ⟨w.carry Cset Z hZ, fun hZq hAq hf₁ hf₂ => ?_⟩⟩
  exact typedPush_of_close_two_fuel (w.close Cset Z hZ) hZq hAq
    (fun κ => isExtQueryBounded_compSim_randSFEOfEUFCMA S n t wIn wRand wOut C A (hAq κ)) hf₁ hf₂

/-- Steadiness-free strict-PPT output law of the real `ucTypedPushSystem` execution at sufficient
real-side fuel (without `S.EUFCMA`, a corruption threshold, or any `{F}`/`hF` premise), transferred
from `isPPT_real_exec_randSFEOfEUFCMA_of_cost` through equality of output distributions. -/
theorem isPPT_real_exec_ucTypedPushSystem_randSFEOfEUFCMA_of_cost
    (hA : A.IsPPT (randSFEOfEUFCMARealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (randSFEOfEUFCMARealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
      (ucTypedPushSystem (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C) A Cset Z κ)
      z (fuel κ z)) :=
  isPPT_typedPush_of_eq
    (isPPT_real_exec_randSFEOfEUFCMA_of_cost S n t C hwIn hwRand hC hA hcostA Cset hZ hcostZ)
    hZq hAq hfuel

/-- Steadiness-free strict-PPT output law of the ideal `ucTypedPushSystem` execution with
`compSim (randSFESimOfEUFCMA …) A` at sufficient ideal-side fuel (without `S.EUFCMA` or a
corruption threshold), transferred from `isPPT_ideal_exec_randSFEOfEUFCMA_of_cost` through equality
of output distributions. -/
theorem isPPT_ideal_exec_ucTypedPushSystem_randSFEOfEUFCMA_of_cost
    (hA : A.IsPPT (randSFEOfEUFCMARealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (randSFEOfEUFCMARealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * randSFESimOfEUFCMAExtBound Cset) ≤
      fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
      (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfEUFCMA S n t wIn wRand wOut C) A) Cset Z κ) z (fuel κ z)) :=
  isPPT_typedPush_of_eq
    (isPPT_ideal_exec_randSFEOfEUFCMA_of_cost S n t C hwIn hwRand hC hA hcostA Cset hZ hcostZ) hZq
    (fun κ => isExtQueryBounded_compSim_randSFEOfEUFCMA S n t wIn wRand wOut C A (hAq κ)) hfuel

end Efficient

section PolyTime

variable {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}

/-- **Synchronous-barrier intermediate step in `UC.TypedPush` for `n`-party randomized
polynomial-time SFE from EUF-CMA signatures and bit OT** (falls short of `Computational.Realizes`,
`Computational.BoundedEmulation`, `Computational.ConcreteEmulates`, native push
adversaries/environments, a PKI-free/OT-only protocol, and ITM UC [Canetti2020]). Retains
`AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort` over two
separate local `fMultiSyncNet` instances and local bidirectional `fot Bool`.

For fixed `n ≥ 1` and `t`, any `S : WordSignatureScheme` with `S.EUFCMA`, and any polynomial-time
`F` with unary-computable widths, compiles `F` once to a uniform circuit family `C` (fixed before
the control port, adversary, corruption set, environment, and auxiliary-input sampler) lifting
`exists_randSFEOfEUFCMA_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_eufCma` into
`ucTypedPushSystem`: concrete two-forger EUF-CMA bound and zero timeout probabilities, exact
`Finset.univ` equality, `Computational.Profile.execCut` target eligibility and test transport (with
`{tA}`/`hAq` strictly inside `Computational.Close`), and steadiness-free `IsPPT encBool` output
laws for both real and ideal `ucTypedPushSystem` runs. -/
theorem exists_randSFEOfEUFCMA_ucTypedPush_fsfeRandPolyTime_of_syncBarrier_of_eufCma
    {S : WordSignatureScheme} (n t : ℕ) [NeZero n] (eufCma : S.EUFCMA)
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfEUFCMA S n t wIn wRand wOut C
      let D := randSFESimOfEUFCMA S n t wIn wRand wOut C
      let ideal := (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      let net := randSFEOfEUFCMARealNetPort n
      let wAug : ℕ → ℕ := fun κ => wIn κ + wRand κ
      let C' := xorRandCircuit n wIn wRand wOut C
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n) (randSFEOfEUFCMANetPort n) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfEUFCMANetQ n) (RandSFEOfEUFCMANetR n) AdvQ AdvR)
        {Cset : Finset (Fin n)}, Cset.card ≤ t ∨ Cset = Finset.univ →
        ∀ (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
          (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ},
          ProbOracleComp.IsQueryBounded (Z κ z) bZ →
          (A κ Cset).IsExtQueryBounded tA →
          ucPullBridgeFuel bZ tA ≤ fuel₁ →
          ucPullBridgeFuel bZ (tA * randSFESimOfEUFCMAExtBound Cset) ≤ fuel₂ →
          let real := ucTypedPushSystem π A Cset Z κ
          let idSys := ucTypedPushSystem ideal (compSim D A) Cset Z κ
          (TypedPush.run real z fuel₁).eval none = 0 ∧
            (TypedPush.run idSys z fuel₂).eval none = 0 ∧
            Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec idSys z fuel₂).eval ≤
              authGMWEufCmaErr S t (gmwCircuitFamilyCap n wAug wOut C') Cset
                  (absorbHybrid Cset (maliciousGMWCircuitFamilyHybrid n wAug wOut C')
                    (absorbHybrid Cset (randSFEHybrid n wRand) (absorbAdversary Cset A Z))) κ z +
                randSFEOfBCBitOTErr n wIn wRand wOut C κ (2 * (max tA 1 * bZ)) ∧
            (Cset = Finset.univ →
              (TypedPush.exec real z fuel₁).eval = (TypedPush.exec idSys z fuel₂).eval)) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFEOfEUFCMAThresholdSource n t ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        (∀ A, src.Eligible ctl A →
          let S' := compSim D A
          tgt.Eligible ctl S' ∧
          ∀ Cset Z, src.Tests (sfeFamilyPartyPort n) ctl A Cset Z →
            tgt.Tests (sfeFamilyPartyPort n) ctl S' Cset Z ∧
            ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
              (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
              (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * randSFESimOfEUFCMAExtBound Cset) ≤
                fuel₂ κ z) →
              Computational.Close
                (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z))
                (fun κ z => TypedPush.exec (ucTypedPushSystem ideal S' Cset Z κ) z (fuel₂ κ z))) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
              (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
              (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * randSFESimOfEUFCMAExtBound Cset) ≤
                fuel₂ κ z) →
              IsPPT encBool
                (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z)) ∧
              IsPPT encBool
                (fun κ z => TypedPush.exec (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z
                  (fuel₂ κ z)) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime n hwIn hwRand hwOut hF
  refine ⟨C, hcode, hC, randSFEProtocolOfEUFCMA_isPPT S n t C hwIn hwRand hcode,
    fun A _ hCset Z κ z _ _ _ _ hZ hA hf₁ hf₂ => ?_, fun ctl => ⟨fun A hA => ?_,
      fun A hA hcostA Cset Z hZ hcostZ _ _ _ _ hZq hAq hf₁ hf₂ => ?_⟩⟩
  · have hS := isExtQueryBounded_compSim_randSFEOfEUFCMA S n t wIn wRand wOut C A hA
    obtain ⟨h0r, -, hbd, heq⟩ := ucTypedPush_randSFEOfEUFCMA_concrete_bound_of_syncBarrier
      S n t wIn wRand wOut C A hCset Z κ z hZ hA hf₁ hf₂
    have hie := eval_exec_ucTypedPushSystem
      (fsfeRandPolyTime n wIn wRand wOut F).toProtocol (compSim _ A) _ Z κ z hZ hS hf₂
    have hce := eval_exec_ucTypedPushSystem
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol (compSim _ A) _ Z κ z hZ hS hf₂
    refine ⟨h0r, eval_run_ucTypedPushSystem_none_eq_zero _ _ _ Z κ z hZ hS hf₂, ?_, fun hu => ?_⟩
    · rw [hie, ← hexec _ _ Z κ z, ← hce]
      exact hbd
    · rw [hie, ← hexec _ _ Z κ z, ← hce]
      exact heq hu
  · have w0 := randSFEOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma n t C hwIn hwRand hcode
      ctl eufCma hA
    have w := w0.trans (witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC w0.eligible)
    refine ⟨w.eligible, fun Cset Z hZ => ⟨w.carry Cset Z hZ, fun hZq hAq hf₁ hf₂ => ?_⟩⟩
    exact typedPush_of_close_two_fuel (w.close Cset Z hZ) hZq hAq
      (fun κ => isExtQueryBounded_compSim_randSFEOfEUFCMA S n t wIn wRand wOut C A (hAq κ)) hf₁ hf₂
  · refine ⟨isPPT_real_exec_ucTypedPushSystem_randSFEOfEUFCMA_of_cost S t C hwIn hwRand hcode
      hA hcostA Cset hZ hcostZ hZq hAq hf₁,
      isPPT_typedPush_of_eq ((isPPT_ideal_exec_randSFEOfEUFCMA_of_cost S n t C hwIn hwRand hcode
        hA hcostA Cset hZ hcostZ).congr (hexec _ Cset Z)) hZq
        (fun κ => isExtQueryBounded_compSim_randSFEOfEUFCMA S n t wIn wRand wOut C A (hAq κ)) hf₂⟩

/-- **Synchronous-barrier intermediate step in `UC.TypedPush`: zero-tape deterministic
specialization** of `exists_randSFEOfEUFCMA_ucTypedPush_fsfeRandPolyTime_of_syncBarrier_of_eufCma`
(same model boundary: two local `fMultiSyncNet` instances, local bidirectional `fot Bool`, retained
synchronous barriers, fixed `(n, t)`, `Cset.card ≤ t ∨ Cset = Finset.univ`,
`SteadyAdversaryAdmissible` adversaries, and `HasPolyRequestCost` environments; neither
`Computational.Realizes`, `Computational.BoundedEmulation`, native push components, nor ITM UC
[Canetti2020]). Whenever `∀ κ, wRand κ = 0`, `randSFEProtocolOfEUFCMA` emulates deterministic
`fsfePolyTime` inside `ucTypedPushSystem` with the explicit straight-line simulator
`compSim (randSFESimOfEUFCMA …) A`. -/
theorem exists_randSFEOfEUFCMA_ucTypedPush_fsfePolyTime_of_syncBarrier_of_eufCma
    {S : WordSignatureScheme} (n t : ℕ) [NeZero n] (eufCma : S.EUFCMA)
    (hwRand : ∀ κ, wRand κ = 0)
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfEUFCMA S n t wIn wRand wOut C
      let D := randSFESimOfEUFCMA S n t wIn wRand wOut C
      let ideal := (fsfePolyTime n wIn wOut F).toProtocol
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFEOfEUFCMAThresholdSource n t ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        ∀ A, src.Eligible ctl A →
          let S' := compSim D A
          tgt.Eligible ctl S' ∧
          ∀ Cset Z, src.Tests (sfeFamilyPartyPort n) ctl A Cset Z →
            tgt.Tests (sfeFamilyPartyPort n) ctl S' Cset Z ∧
            ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
              (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
              (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * randSFESimOfEUFCMAExtBound Cset) ≤
                fuel₂ κ z) →
              Computational.Close
                (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z))
                (fun κ z => TypedPush.exec (ucTypedPushSystem ideal S' Cset Z κ) z
                  (fuel₂ κ z)) := by
  have hwR : ComputableInPolyTime wRand encUnary encUnary :=
    (ComputableInPolyTime.const 0).of_enc_eq fun κ => by rw [hwRand κ]
  obtain ⟨C, hcode, hC, -, -, hall⟩ :=
    exists_randSFEOfEUFCMA_ucTypedPush_fsfeRandPolyTime_of_syncBarrier_of_eufCma
      n t eufCma hwIn hwR hwOut hF
  refine ⟨C, hcode, hC, fun ctl A hA => ?_⟩
  obtain ⟨hS, hwit⟩ := (hall ctl).1 A hA
  have hdet := witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero (F := F) (wIn := wIn)
    (wOut := wOut) hwRand hS.1
  refine ⟨hdet.eligible, fun Cset Z hZ => ?_⟩
  obtain ⟨hT, hcl⟩ := hwit Cset Z hZ
  refine ⟨hdet.carry Cset Z hT, fun hZq hAq hf₁ hf₂ => (hcl hZq hAq hf₁ hf₂).trans ?_⟩
  exact typedPush_of_close_two_fuel (hdet.close Cset Z hT) hZq
    (fun κ => isExtQueryBounded_compSim_randSFEOfEUFCMA S n t wIn wRand wOut C A (hAq κ))
    (fun κ => isExtQueryBounded_compSim_randSFEOfEUFCMA S n t wIn wRand wOut C A (hAq κ))
    hf₂ hf₂

end PolyTime

/-! ### Asymmetric initial-state fuel-timeout thresholds -/

/-- **Full-corruption asymmetric fuel threshold:** at `Cset = Finset.univ` (all `n`, including
`0`), on `TypedPush.pushProbeEnv q`, the ideal run with `randSFESimOfEUFCMA` times out for every
`fuel ≤ 2` and outputs `some true` from `3 = ucPullBridgeFuel 1 0` on (because `localSim` makes `0`
external queries), while the real run with `dummyAdversary` times out for `fuel ≤ 4` and outputs
`some true` from `5` on. Thus for every `3 ≤ fuel₂`, the advantage is `1` when `fuel₁ ≤ 4` and `0`
otherwise; the gap is a scheduler timeout, not an attack. -/
theorem eval_run_ucTypedPushSystem_randSFEOfEUFCMA_univ_probe_threshold
    (S : WordSignatureScheme) (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (q : RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfEUFCMANetQ n)) (κ : ℕ) (z : List Bool) :
    let real := ucTypedPushSystem (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C)
      (dummyAdversary n _ _) Finset.univ (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (randSFESimOfEUFCMA S n t wIn wRand wOut C) Finset.univ (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 2 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 3 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 3 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ ≤ 4 then 1 else 0) := by
  intro real ideal
  have hi2 : (TypedPush.run ideal z 2).eval = PMF.pure none := by
    rw [eval_run, eval_init_ucTypedPushSystem]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st hst => ?_
    supp_cases hst with ⟨sA, -, sP, -, rfl⟩
    rw [runFrom_succ_env_of_pure ideal 1 rfl rfl rfl,
      runFrom_succ_node ideal 0 (i := .adv) rfl rfl (Finset.notMem_empty _),
      ProbComp.eval_bind, PMF.map_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨out, _⟩ _ => ?_
    cases out <;> simp [runFrom_zero, SchedulerState.stepNode, SchedulerState.stepEnv,
      SchedulerState.initial]
  have hilo (fuel) (hf : fuel ≤ 2) : (TypedPush.run ideal z fuel).eval = PMF.pure none :=
    eval_run_eq_pure_none_of_le ideal z hf hi2
  have hihi (fuel) (hf : 3 ≤ fuel) : (TypedPush.run ideal z fuel).eval = PMF.pure (some true) := by
    have hS : (randSFESimOfEUFCMA S n t wIn wRand wOut C κ Finset.univ).IsExtQueryBounded 0 := by
      simpa [randSFESimOfEUFCMAExtBound] using
        isExtQueryBounded_randSFESimOfEUFCMA S n t wIn wRand wOut C κ Finset.univ
    rw [eval_run_ucTypedPushSystem _ _ Finset.univ (pushProbeEnv q) κ z (bZ := 1) (tA := 0)
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
      hS hf, eval_exec_pushProbeEnv, PMF.pure_map]
  refine ⟨hilo, hihi, fun fuel₁ fuel₂ hf₂ => ?_⟩
  split_ifs with hf₁
  · exact advantage_typedPushGame_of_eval_run_eq_pure
      (eval_run_eq_pure_none_of_le real z hf₁ (eval_run_typedPush_pushProbeEnv_four _ _ q κ z))
      (hihi fuel₂ hf₂)
  · exact advantage_typedPushGame_of_eval_run_eq_pure
      (eval_run_typedPush_pushProbeEnv_five _ Finset.univ q κ z (by omega)) (hihi fuel₂ hf₂)

/-- **Partial-corruption asymmetric fuel threshold (reversing full corruption):** for every nonempty
proper corruption set `Cset`, on `TypedPush.pushProbeEnv (randSFEOfEUFCMAOuterQ (.step .abort))`,
the ideal run with `randSFESimOfEUFCMA` issues two ideal backdoor queries (`.query` then `.abort`),
so it times out for every `fuel ≤ 6` and outputs `some true` from `7` on, whereas the real run with
`dummyAdversary` already outputs `some true` at `5`. Thus for every `5 ≤ fuel₁`, the advantage is
`1` when `fuel₂ ≤ 6` and `0` otherwise. -/
theorem eval_run_ucTypedPushSystem_randSFEOfEUFCMA_abort_threshold
    (S : WordSignatureScheme) {n : ℕ} (t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {Cset : Finset (Fin n)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (κ : ℕ) (z : List Bool) :
    let q := randSFEOfEUFCMAOuterQ (n := n) (.step .abort)
    let real := ucTypedPushSystem (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C)
      (dummyAdversary n _ _) Cset (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (randSFESimOfEUFCMA S n t wIn wRand wOut C) Cset (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 6 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₂ ≤ 6 then 1 else 0) := by
  intro q real ideal
  let SH := compSim (randSFEHonestSim n wIn wRand)
    (hybridSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C)))
  let Sys := ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
    SH Cset (pushProbeEnv q) κ
  have hmk {In Out NQ NR AQ AR} (A : ExecAdversary n In Out NQ NR AQ AR) :
      ucAdvComp A κ Cset = ucAdvComp (fun _ _ => A κ Cset) κ Cset :=
    congrArg (PushComponent.mk _ _) (funext fun ⟨p, _⟩ => funext fun st => by
      cases p <;> cases st <;> rfl)
  have hideal : ideal = Sys := congrArg (fun c => execSystem _ c _) <| (hmk _).trans <|
    (congrArg (fun M => ucAdvComp (fun _ _ => M) κ Cset)
      (ite_eq_right hneU : randSFESimOfEUFCMA S n t wIn wRand wOut C κ Cset = SH κ Cset)).trans
      (hmk SH).symm
  have hi (rem : ℕ) (v : Option Bool) (hv : (rem = 0 ∧ v = none) ∨ (rem = 1 ∧ v = some true)) :
      (TypedPush.run ideal z (rem + 6)).eval = PMF.pure v := by
    rw [hideal, eval_run, eval_init_ucTypedPushSystem]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st hst => ?_
    supp_cases hst with ⟨sH, -, sP, -, rfl⟩
    obtain ⟨f, ha⟩ := randSFEOfEUFCMA_honest_handle_abort S t wIn wRand wOut C κ hne0 hneU sH
    have hadv1 : (Sys.comp .adv).handle ⟨.advQuery, q⟩ (UCAdvState.idle sH) =
        pure (.emit .netQuery (.inr .query), .waiting _) :=
      (congrArg (fun p => ucAdvAction <$> UC.advance p) ha).trans rfl
    have hne := Finset.notMem_empty (α := PushRole)
    rw [runFrom_succ_env_of_pure Sys (rem + 5) rfl rfl rfl,
      runFrom_succ_node_of_pure Sys (rem + 4) (i := .adv) rfl rfl (hne _) hadv1,
      runFrom_succ_node_of_pure Sys (rem + 3) (i := .proto) rfl rfl (hne _) rfl,
      runFrom_succ_node_of_pure Sys (rem + 2) (i := .adv) rfl rfl (hne _) rfl,
      runFrom_succ_node_of_pure Sys (rem + 1) (i := .proto) rfl rfl (hne _) rfl,
      runFrom_succ_node_of_pure Sys rem (i := .adv) rfl rfl (hne _) rfl]
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
      rfl
    · rw [runFrom_succ_env_of_pure Sys 0 rfl rfl rfl, runFrom_zero, ProbComp.eval_pure,
        PMF.pure_map]
      rfl
  have hilo (fuel) (hf : fuel ≤ 6) : (TypedPush.run ideal z fuel).eval = PMF.pure none :=
    eval_run_eq_pure_none_of_le ideal z hf (hi 0 none (.inl ⟨rfl, rfl⟩))
  have hihi (fuel) (hf : 7 ≤ fuel) : (TypedPush.run ideal z fuel).eval = PMF.pure (some true) :=
    (eval_run_eq_of_none_eq_zero ideal z (by simp [hi 1 (some true) (.inr ⟨rfl, rfl⟩)]) hf).trans
      (hi 1 (some true) (.inr ⟨rfl, rfl⟩))
  refine ⟨hilo, hihi, fun fuel₁ fuel₂ hf₁ => ?_⟩
  split_ifs with hf₂
  · exact advantage_typedPushGame_of_eval_run_eq_pure
      (eval_run_typedPush_pushProbeEnv_five _ Cset q κ z hf₁) (hilo fuel₂ hf₂)
  · exact advantage_typedPushGame_of_eval_run_eq_pure
      (eval_run_typedPush_pushProbeEnv_five _ Cset q κ z hf₁) (hihi fuel₂ (by omega))

/-! ### Checked witnesses -/

/-- Closed non-vacuity witness at `n = 3, t = 1` with scaling widths `κ` on `F (κ, u) = u.reverse`:
both the randomized and zero-tape deterministic `UC.TypedPush` headlines instantiate with all width
and function computability premises discharged. -/
private example (S : WordSignatureScheme) (eufCma : S.EUFCMA) :
    let F : ℕ × List Bool → List Bool := fun p => p.2.reverse
    let net := randSFEOfEUFCMARealNetPort 3
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * κ + κ) (3 * κ),
      let D := compSim (randSFESimOfEUFCMA S 3 1 id id id C) (dummyAdversary 3 _ _)
      (Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3) net
        (fsfeRandPolyTime 3 id id id F).toProtocol).Eligible net D) ∧
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * κ + 0) (3 * κ),
      let D := compSim (randSFESimOfEUFCMA S 3 1 id (fun _ => 0) id C) (dummyAdversary 3 _ _)
      (Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3) net
        (fsfePolyTime 3 id id F).toProtocol).Eligible net D) := by
  have hF : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.reverse)
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.bitsReverse.comp (.snd encUnary encBits)
  have hD : (randSFEOfEUFCMAThresholdSource 3 1 (randSFEOfEUFCMARealNetPort 3)).Eligible
      (randSFEOfEUFCMARealNetPort 3) (dummyAdversary 3 _ _) :=
    maliciousGMWCircuitFamilySteadySource_eligible_dummy 3 _
  obtain ⟨C₁, -, -, -, -, hall₁⟩ :=
    exists_randSFEOfEUFCMA_ucTypedPush_fsfeRandPolyTime_of_syncBarrier_of_eufCma
      3 1 eufCma .id' .id' .id' hF
  obtain ⟨C₂, -, -, hall₂⟩ :=
    exists_randSFEOfEUFCMA_ucTypedPush_fsfePolyTime_of_syncBarrier_of_eufCma
      (wRand := fun _ => 0) 3 1 eufCma (fun _ => rfl) .id' .id' hF
  exact ⟨⟨C₁, ((hall₁ (randSFEOfEUFCMARealNetPort 3)).1 _ hD).1⟩,
    ⟨C₂, (hall₂ (randSFEOfEUFCMARealNetPort 3) _ hD).1⟩⟩

/-- Closed assumption-free witness at `n = 3, t = 1` with an insecure always-accepting
`WordSignatureScheme`: certifies both steadiness-free `IsPPT encBool` output laws at `{0, 1}` and
exact equality at `Finset.univ` inside `ucTypedPushSystem`. -/
private example :
    let S : WordSignatureScheme := ⟨fun _ => pure ([], []), fun _ _ => pure [],
      fun _ _ _ => true, (ComputableInPolyTime.const ([], [])).isPPTOn,
      (ComputableInPolyTime.const []).isPPTOn, .const true, fun _ _ _ _ _ _ _ => rfl⟩
    let one : ℕ → ℕ := fun _ => 1
    let C : (κ : ℕ) → Circuit Boolean.signature (3 * one κ + one κ) (3 * one κ) :=
      fun _ => Circuit.wiring Boolean.signature fun _ => (3 : Fin 4)
    let π := randSFEProtocolOfEUFCMA S 3 1 one one one C
    let D := dummyAdversary 3 (RoutedNetQ 3 (SFEInput (List Bool)) (RandSFEOfEUFCMANetQ 3))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfEUFCMANetR 3))
    let idP := (fsfeRandCircuitFamily 3 one one one C).toProtocol
    let Z : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 3 (SFEInput (List Bool)) (RandSFEOfEUFCMANetQ 3))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfEUFCMANetR 3)) := fun _ _ => pure true
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem π D {0, 1} Z κ) z 1) ∧
      IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem idP
        (compSim (randSFESimOfEUFCMA S 3 1 one one one C) D) {0, 1} Z κ) z 1) ∧
      ∀ Z' κ z, ProbOracleComp.IsQueryBounded (Z' κ z) 1 →
        (TypedPush.exec (ucTypedPushSystem π D Finset.univ Z' κ) z 5).eval =
          (TypedPush.exec (ucTypedPushSystem idP
            (compSim (randSFESimOfEUFCMA S 3 1 one one one C) D) Finset.univ Z' κ) z 3).eval := by
  intro S one C π D idP Z
  let net := randSFEOfEUFCMARealNetPort 3
  have hC1 : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode :=
    .const (Circuit.wiring Boolean.signature fun _ => (3 : Fin 4)).code
  have hA := Adversary.isPPT_dummyAdversary 3 net
  have hcA := (steadyAdversaryAdmissible_dummy 3 net).requestCostBounded
  have hZ : Z.IsPPT (sfeFamilyPartyPort 3) net := (ComputableInPolyTime.const true).isOraclePPTOn
  refine ⟨isPPT_real_exec_ucTypedPushSystem_randSFEOfEUFCMA_of_cost S 1 C (.const 1) (.const 1) hC1
      hA hcA {0, 1} hZ ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩ (fun _ _ => .pure true 0)
      (fun _ => Machine.isExtQueryBounded_id _) fun _ _ => le_rfl,
    isPPT_ideal_exec_ucTypedPushSystem_randSFEOfEUFCMA_of_cost S 1 C (.const 1) (.const 1) hC1
      hA hcA {0, 1} hZ ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩ (fun _ _ => .pure true 0)
      (fun _ => Machine.isExtQueryBounded_id _) fun _ _ => le_rfl, fun Z' κ z hZ' => ?_⟩
  obtain ⟨_, _, _, heq⟩ := ucTypedPush_randSFEOfEUFCMA_concrete_bound_of_syncBarrier S 3 1 one one
    one C D (.inr rfl) Z' κ z (fuel₁ := 5) (fuel₂ := 3) hZ' (Machine.isExtQueryBounded_id _)
    (by decide) (by decide)
  exact heq rfl

/-- Reversed equal-fuel timeout separations at `n = 2` (`4` at `Finset.univ` vs. `6` and `7` at
`{1}` on `.abort`). -/
private example (S : WordSignatureScheme) (t : ℕ) (z : List Bool) :
    let one : ℕ → ℕ := fun _ => 1
    let C2 : ℕ → Circuit Boolean.signature (2 * 1 + 1) (2 * 1) :=
      fun _ => Circuit.wiring Boolean.signature fun _ => ⟨2, by decide⟩
    let π := randSFEProtocolOfEUFCMA S 2 t one one one C2
    let F := (fsfeRandCircuitFamily 2 one one one C2).toProtocol
    let D := dummyAdversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) (RandSFEOfEUFCMANetQ 2))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfEUFCMANetR 2))
    let qA := randSFEOfEUFCMAOuterQ (n := 2) (.step .abort)
    let adv Cset f := Game.advantage
      (TypedPush.exec (ucTypedPushSystem π D Cset (pushProbeEnv qA) 0) z f).eval
      (TypedPush.exec (ucTypedPushSystem F (randSFESimOfEUFCMA S 2 t one one one C2) Cset
        (pushProbeEnv qA) 0) z f).eval
    adv Finset.univ 4 = 1 ∧ adv {1} 6 = 1 ∧ adv {1} 7 = 0 := by
  intro one C2 π F D qA adv
  obtain ⟨_, _, hu⟩ := eval_run_ucTypedPushSystem_randSFEOfEUFCMA_univ_probe_threshold S 2 t
    one one one C2 qA 0 z
  obtain ⟨_, _, ha⟩ := eval_run_ucTypedPushSystem_randSFEOfEUFCMA_abort_threshold S t
    one one one C2 (Cset := {1}) (by decide) (by decide) 0 z
  dsimp only [adv, π, F, D, qA]
  rw [hu 4 4 (by decide), ha 6 6 (by decide), ha 7 7 (by decide)]
  exact ⟨ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide)⟩

/-- Boundary witness at `n = 0` (exact equality at `(5, 3)`) and budget values for `n = 0, 1, 2`. -/
private example (S : WordSignatureScheme) (t : ℕ) (κ : ℕ) (z : List Bool) :
    let w0 : ℕ → ℕ := fun _ => 0
    let C0 : (κ : ℕ) → Circuit Boolean.signature (0 * 0 + 0) (0 * 0) :=
      fun _ => Circuit.wiring Boolean.signature id
    let D0 := dummyAdversary 0 (RoutedNetQ 0 (SFEInput (List Bool)) (RandSFEOfEUFCMANetQ 0))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfEUFCMANetR 0))
    let Z0 := pushProbeEnv (n := 0) (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (AdvR := RoutedNetR (SFEOutput (List Bool)) (RandSFEOfEUFCMANetR 0)) (.inr (.inl ()))
    randSFESimOfEUFCMAExtBound (∅ : Finset (Fin 0)) = 0 ∧
      randSFESimOfEUFCMAExtBound (∅ : Finset (Fin 1)) = 3 ∧
      randSFESimOfEUFCMAExtBound (∅ : Finset (Fin 2)) = 2 ∧
      randSFESimOfEUFCMAExtBound ({1} : Finset (Fin 2)) = 6 ∧
      randSFESimOfEUFCMAExtBound (Finset.univ : Finset (Fin 2)) = 0 ∧
      (TypedPush.exec (ucTypedPushSystem (randSFEProtocolOfEUFCMA S 0 t w0 w0 w0 C0) D0 ∅ Z0 κ) z
          5).eval =
        (TypedPush.exec (ucTypedPushSystem (fsfeRandCircuitFamily 0 w0 w0 w0 C0).toProtocol
          (compSim (randSFESimOfEUFCMA S 0 t w0 w0 w0 C0) D0) ∅ Z0 κ) z 3).eval := by
  intro w0 C0 D0 Z0
  obtain ⟨_, _, _, heq⟩ := ucTypedPush_randSFEOfEUFCMA_concrete_bound_of_syncBarrier S 0 t w0 w0 w0
    C0 D0 (.inr (Subsingleton.elim ∅ Finset.univ)) Z0 κ z (bZ := 1) (tA := 1) (fuel₁ := 5)
    (fuel₂ := 3)
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
    (Machine.isExtQueryBounded_id _) (by decide) (by decide)
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    heq (Subsingleton.elim ∅ Finset.univ)⟩

end Cslib.Crypto.Protocols.UC

end
