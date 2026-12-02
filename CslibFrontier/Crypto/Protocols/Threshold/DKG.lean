/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Computational.PedersenCommitment
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Prod

/-!
# Distributed Key Generation: Simulation Security Game and Static `Π_sdkg` Core

This module formalizes a simulation-based Distributed Key Generation (DKG) security game and
predicate targeting Attack Game 22.7 and Definition 22.16 of [BonehShoup2023], together with a
concrete static-dealer simulation theorem and malicious-dealer negative witnesses targeting the
two-phase Pedersen/Feldman DKG core `Π_sdkg` (Theorem 22.12), tracked in `#5684`.

## Overview

1. **Simulation-based DKG security game and predicate (`realGame`, `idealGame`, `dkgAdvantage`,
   `PerfectlySecure`, `Family`, `Family.Secure`):**
   A trusted dealer `keyGen : IdealKeyGen Party PK VK SK` samples `(pk, vk, sk)` (`KeyGenOutput`).
   For a static corrupt coalition `C : Finset Party` of size at most `threshold`, Experiment 0
   (`realGame`) runs a distinguisher on the joint outcome `(view, honest)` of a real execution
   `realExec C adv`, while Experiment 1 (`idealGame`) samples `out ← keyGen`, passes only the
   corrupt view `out.corruptView C = (out.pk, out.vk, {out.sk c}_{c ∈ C})` to a simulator `sim`,
   and runs the distinguisher on `(simView, out.honestOutputs C)`. We prove:
   - `dkgAdvantage_eq_zero_iff`: vanishing advantage against every distinguisher is equivalent to
     exact equality of real and ideal joint distributions.
   - `dkgAdvantage_le_of_sim_close`: simulator-substitution bound via
     `Game.advantage_bind_le_nnreal` when two simulators are pointwise `ε`-close on every
     `CorruptKeyView` and continuation `k : View C → Game`.
   - `succProbability_disagreement_eq_dkgAdvantage` and `honest_agree_of_eq`: the probability that
     two honest parties disagree on `(pk, vk)` equals the advantage of `disagreementDistinguisher`,
     and vanishes under exact simulation.
   - `Family.Secure.of_advantage_le` and `Family.Secure.of_perfect`: asymptotic family security via
     `Cslib.Crypto.Game.Indistinguishable`.

2. **Discrete-log key generation and Lagrange coefficient interpolation (`dlKeyGen`,
   `interpCoeffCommit`):**
   Over any field `F` acting on an additive group `[AddCommGroup G] [Module F G]` with generator
   `g : G`, `dlKeyGen params g` samples a uniform Shamir sharing `(secret, r)` and outputs
   `pk = secret • g`, `vk i = share params r secret i • g`, and `sk i = share params r secret i`
   (`dlKeyGen_support_lagrange_vk_eq_pk`). Given any node set `L` with `params.threshold ≤ L.card`,
   `interpCoeffCommit` reconstructs the monomial commitment vector `k ↦ coeff_k • g` solely from
   `pk` and `{vk l}_{l ∈ L}` via the coefficients of
   `Lagrange.basis (insertNone L) params.pointOrZero` (`interpCoeffCommit_eq_coeff_smul`), without
   knowing any discrete logarithm.

3. **Two-phase `Π_sdkg` static-dealer core (`DealerCoins`, `DealerBroadcast`, `sdkgStaticRealExec`,
   `sdkgStaticSimulator`, `sdkgStaticRealExec_eq_idealExecution`, `sdkgStatic_perfectlySecure`):**
   Each dealer `j` holds secret polynomial coins `(secret, secretTail)` and Pedersen blinding coins
   `(blind, blindTail)`, broadcasts Phase-1 Pedersen coefficient commitments
   `C_{j,k} = α_{j,k} • g + β_{j,k} • h` (linked to `PrimeOrderGroupFamily.pedersenCommit` in
   `DealerCoins.phase1_eq_pedersenCommit`) and Phase-2 Feldman coefficient commitments
   `A_{j,k} = α_{j,k} • g`, and gives each corrupt party `c ∈ C` its secret and blinding shares.
   - Honest broadcasts satisfy both `DealerBroadcast.phase1Holds` and
     `DealerBroadcast.phase2Holds`.
   - When a dealer fails Phase 2, any authorized set `S` of honest shares recovers its full
     Phase-2 commitment vector (`sdkgRecoverPhase2_eq`).
   - Whenever the fixed qualified dealer set `Q` contains at least one honest dealer
     `hStar ∈ Q \ C`, `sdkgStaticSimulator` simulates the entire two-phase transcript from
     `out.corruptView C` alone—for arbitrary adversarial polynomials in `Q ∩ C`—yielding exact
     (`sdkgStaticRealExec_eq_idealExecution`), zero advantage against all unbounded distinguishers
     (`sdkgStatic_dkgAdvantage_eq_zero`), and `PerfectlySecure` when `Q = Finset.univ` (using
     `params.threshold_lt_card`, `sdkgStatic_perfectlySecure`).

4. **Explicit malicious-dealer negative witnesses (`tamperPhase2Zero`,
   `uncheckedTamper_dkgAdvantage_eq_one`, `not_perfectlySecure_uncheckedTamper`,
   `equivocating_dkgAdvantage_eq_one`, `not_perfectlySecure_equivocating`):**
   - Shifting a corrupt dealer's Phase-2 constant commitment by `shift ≠ 0` keeps `phase1Holds`
     valid (`tamperPhase2Zero_phase1Holds`) while breaking `phase2Holds` at every party
     (`tamperPhase2Zero_not_phase2Holds`). If Phase-2 verification is omitted,
     `keyConsistencyDistinguisher` achieves advantage `1` against every simulator, refuting
     `PerfectlySecure`.
   - If a corrupt dealer equivocates across two honest parties `i₁ ≠ i₂` by `shift ≠ 0`,
     `disagreementDistinguisher` achieves advantage `1` against every simulator (showing
     `succProbability_disagreement_eq_dkgAdvantage` is tight).

## Scope

This module targets the open Chapter 22 DKG items tracked in `#5684`:

* **Source verification note:** A local copy of `[BonehShoup2023]` v0.6 PDF was not directly
  inspected when authoring this file. The attribution to Attack Game 22.7 / Definition 22.16
  (listed in the repository's Chapter 22 index at printed p. 964 / PDF p. 978) and `Π_sdkg` /
  Theorem 22.12 (listed at printed p. 969 / PDF p. 983) is via that index in `#5684`; we do not
  claim word-for-word verification against the PDF text. All definitions and theorems proved here
  are mathematically self-contained as stated below.
* **Simulation game and family predicate:** Formalized over `PMF` for static corrupt coalitions `C`
  with `C.card ≤ threshold`. `Family.Secure` uses abstract admissibility predicates
  (`admissibleAdv`, `admissibleSim`, `admissibleDist`) rather than Turing-machine PPT certificates
  (tracked separately in `#4894`). Abortable protocols can instantiate `PK`/`VK`/`SK` with `Option`.
* **Static-dealer `Π_sdkg` core vs. full malicious `Π_sdkg`:** `sdkgStatic_perfectlySecure` proves
  exact simulation for a fixed qualified set `Q` containing at least one honest dealer `hStar`,
  with arbitrary adversary-chosen consistent polynomials in `Q ∩ C` (no discrete-log assumption is
  needed once `Q` is fixed). Adaptive malicious selection of `Q` after viewing Phase-1 commitments,
  interactive complaint/broadcast rounds, and discrete-log binding reductions for Phase-2 cheating
  remain open in `#5684`.
* **Reuse and non-duplication:** Standalone Feldman and Pedersen VSS modules
  (merged on newer `upstream/main` in `#8662`) are absent from this branch's base commit, so this
  module avoids duplicating standalone Feldman/Pedersen VSS library APIs (`evalCommit`,
  `commitPoly`, `extractDLog`, single-dealer hiding) and reuses `Shamir.Linear`,
  `Shamir.Interpolation`, `LagrangeEval`, `Game`, `PrimeOrderGroupFamily.pedersenCommit`, and
  `Probability.PMF.Uniform`. Its scope (simulation game, Lagrange monomial-coefficient simulator,
  two-phase `Π_sdkg` transcript, and malicious-dealer refutations) is also distinct from standalone
  joint-secret-sharing / threshold ElGamal modules.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.DKG.KeyGenOutput`,
  `Cslib.Crypto.Protocols.Threshold.DKG.HonestOutput`,
  `Cslib.Crypto.Protocols.Threshold.DKG.CorruptKeyView`,
  `Cslib.Crypto.Protocols.Threshold.DKG.JointOutcome`: structured outputs for the DKG game.
* `Cslib.Crypto.Protocols.Threshold.DKG.idealExecution`,
  `Cslib.Crypto.Protocols.Threshold.DKG.realGame`,
  `Cslib.Crypto.Protocols.Threshold.DKG.idealGame`,
  `Cslib.Crypto.Protocols.Threshold.DKG.dkgAdvantage`: real/ideal DKG experiments and advantage.
* `Cslib.Crypto.Protocols.Threshold.DKG.PerfectlySecure`,
  `Cslib.Crypto.Protocols.Threshold.DKG.Family`,
  `Cslib.Crypto.Protocols.Threshold.DKG.Family.Secure`: concrete perfect and asymptotic DKG
  security predicates.
* `Cslib.Crypto.Protocols.Threshold.DKG.dlKeyGenOf`,
  `Cslib.Crypto.Protocols.Threshold.DKG.dlKeyGen`,
  `Cslib.Crypto.Protocols.Threshold.DKG.interpCoeffCommit`: ideal discrete-log threshold key
  generator and Lagrange-in-the-exponent monomial commitment interpolator.
* `Cslib.Crypto.Protocols.Threshold.DKG.DealerCoins`,
  `Cslib.Crypto.Protocols.Threshold.DKG.DealerBroadcast`,
  `Cslib.Crypto.Protocols.Threshold.DKG.SDKGView`,
  `Cslib.Crypto.Protocols.Threshold.DKG.sdkgRecoverPhase2`,
  `Cslib.Crypto.Protocols.Threshold.DKG.sdkgStaticRealExec`,
  `Cslib.Crypto.Protocols.Threshold.DKG.sdkgStaticSimulator`: two-phase `Π_sdkg` core model,
  Phase-2 recovery, real execution, and simulator.
* `Cslib.Crypto.Protocols.Threshold.DKG.disagreementDistinguisher`,
  `Cslib.Crypto.Protocols.Threshold.DKG.keyConsistencyDistinguisher`,
  `Cslib.Crypto.Protocols.Threshold.DKG.tamperPhase2Zero`,
  `Cslib.Crypto.Protocols.Threshold.DKG.uncheckedTamperRealExec`,
  `Cslib.Crypto.Protocols.Threshold.DKG.equivocatingRealExec`: explicit distinguishers and
  malicious-dealer negative-witness executions.

## Main results

* `Cslib.Crypto.Protocols.Threshold.DKG.dkgAdvantage_eq_zero_iff`: zero advantage for all
  distinguishers iff the real and ideal joint distributions coincide.
* `Cslib.Crypto.Protocols.Threshold.DKG.dkgAdvantage_le_of_sim_close`: simulator-substitution
  bound averaged over `keyGen`.
* `Cslib.Crypto.Protocols.Threshold.DKG.succProbability_disagreement_eq_dkgAdvantage`: honest
  disagreement probability equals the distinguishing advantage of `disagreementDistinguisher`.
* `Cslib.Crypto.Protocols.Threshold.DKG.interpCoeffCommit_eq_coeff_smul`: Lagrange interpolation
  of monomial coefficient commitments in any `F`-module.
* `Cslib.Crypto.Protocols.Threshold.DKG.DealerCoins.phase1_eq_pedersenCommit`: links Phase-1
  broadcasts to `PrimeOrderGroupFamily.pedersenCommit`.
* `Cslib.Crypto.Protocols.Threshold.DKG.sdkgRecoverPhase2_eq`: authorized honest shares recover a
  dealer's full Phase-2 commitment vector.
* `Cslib.Crypto.Protocols.Threshold.DKG.sdkgStaticRealExec_eq_idealExecution`,
  `Cslib.Crypto.Protocols.Threshold.DKG.sdkgStatic_dkgAdvantage_eq_zero`,
  `Cslib.Crypto.Protocols.Threshold.DKG.sdkgStatic_perfectlySecure`: exact simulation theorem for
  the static-dealer `Π_sdkg` core.
* `Cslib.Crypto.Protocols.Threshold.DKG.tamperPhase2Zero_phase1Holds`,
  `Cslib.Crypto.Protocols.Threshold.DKG.tamperPhase2Zero_not_phase2Holds`,
  `Cslib.Crypto.Protocols.Threshold.DKG.uncheckedTamper_dkgAdvantage_eq_one`,
  `Cslib.Crypto.Protocols.Threshold.DKG.not_perfectlySecure_uncheckedTamper`,
  `Cslib.Crypto.Protocols.Threshold.DKG.equivocating_dkgAdvantage_eq_one`,
  `Cslib.Crypto.Protocols.Threshold.DKG.not_perfectlySecure_equivocating`: explicit negative
  witnesses for inconsistent Phase-2 broadcasts and equivocation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Attack Game 22.7, Definition 22.16 (printed p. 964 / PDF p. 978),
  and Theorem 22.12 / `Π_sdkg` (printed p. 969 / PDF p. 983); locators attributed via `#5684`
  (PDF not directly inspected locally).
* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991].
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.DKG

open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Probability.PMF
open Finset
open scoped ENNReal NNReal

/-! ### Simulation-Based DKG Security Game and Predicate -/

section GameAndDefinition

/-- Full output of a trusted-dealer key-generation algorithm `G()` for a threshold scheme:
joint public key `pk`, public verification key(s) `vk`, and per-party secret shares `sk`. -/
structure KeyGenOutput (Party PK VK SK : Type*) where
  /-- Joint public key generated by the dealer. -/
  pk : PK
  /-- Public verification key data (e.g., per-party verification key shares `Party → G`). -/
  vk : VK
  /-- Secret key share assigned to each party. -/
  sk : Party → SK

/-- Local output `(pk, vk, sk)` produced by a single honest party at the end of a DKG run. -/
structure HonestOutput (PK VK SK : Type*) where
  /-- Public key output by the honest party. -/
  pk : PK
  /-- Verification key data output by the honest party. -/
  vk : VK
  /-- Secret key share output by the honest party. -/
  sk : SK

/-- Portion of `KeyGenOutput` given to the simulator in the ideal DKG experiment: the public keys
`(pk, vk)` and only the secret shares of the statically corrupted coalition `C`. -/
structure CorruptKeyView (Party PK VK SK : Type*) (C : Finset Party) where
  /-- Joint public key from the ideal dealer. -/
  pk : PK
  /-- Verification key data from the ideal dealer. -/
  vk : VK
  /-- Secret shares restricted to the corrupted coalition `C`. -/
  shares : C → SK

/-- Extract the honest parties' outputs `{(pk, vk, sk_i)}_{i ∉ C}` from a trusted-dealer output. -/
@[expose] def KeyGenOutput.honestOutputs {Party PK VK SK : Type*}
    (out : KeyGenOutput Party PK VK SK) (C : Finset Party) :
    {i : Party // i ∉ C} → HonestOutput PK VK SK :=
  fun i => ⟨out.pk, out.vk, out.sk i.val⟩

/-- Extract the simulator's input `(pk, vk, {sk_c}_{c ∈ C})` from a trusted-dealer output. -/
@[expose] def KeyGenOutput.corruptView {Party PK VK SK : Type*}
    (out : KeyGenOutput Party PK VK SK) (C : Finset Party) :
    CorruptKeyView Party PK VK SK C :=
  ⟨out.pk, out.vk, fun c => out.sk c.val⟩

/-- Joint experiment outcome seen by the distinguisher: the adversary's (or simulator's) output
view paired with every honest party's local output. -/
structure JointOutcome (Party PK VK SK View : Type*) (C : Finset Party) where
  /-- Output view produced by the adversary (real world) or simulator (ideal world). -/
  view : View
  /-- Local outputs of all honest parties `i ∉ C`. -/
  honest : {i : Party // i ∉ C} → HonestOutput PK VK SK

/-- Trusted-dealer key-generation distribution `G()`. -/
abbrev IdealKeyGen (Party PK VK SK : Type*) :=
  PMF (KeyGenOutput Party PK VK SK)

/-- Real-world DKG execution returning the joint distribution of the adversary's output view and
all honest parties' outputs for a static corrupt coalition `C` and adversary `adv : Adv C`. -/
abbrev RealExecution (Party PK VK SK : Type*) (Adv View : Finset Party → Type*) :=
  (C : Finset Party) → Adv C → PMF (JointOutcome Party PK VK SK (View C) C)

/-- Ideal-world simulator for static corrupt coalition `C`: maps `(pk, vk, {sk_c}_{c ∈ C})` to a
distribution over adversary views without seeing honest secret shares. -/
abbrev Simulator (Party PK VK SK View : Type*) (C : Finset Party) :=
  CorruptKeyView Party PK VK SK C → PMF View

/-- Randomized Boolean distinguisher on the joint outcome `(view, honest)`. -/
abbrev Distinguisher (Party PK VK SK View : Type*) (C : Finset Party) :=
  JointOutcome Party PK VK SK View C → PMF Bool

/-- Joint outcome distribution in the ideal DKG experiment (targeting Attack Game 22.7,
Experiment 1 of [BonehShoup2023]): draw `out ← keyGen`, run `sim` on `out.corruptView C`, and pair
the simulated view with `out.honestOutputs C`. -/
@[expose] noncomputable def idealExecution {Party PK VK SK View : Type*}
    (keyGen : IdealKeyGen Party PK VK SK) (C : Finset Party)
    (sim : Simulator Party PK VK SK View C) :
    PMF (JointOutcome Party PK VK SK View C) :=
  keyGen.bind fun out => (sim (out.corruptView C)).map fun v => ⟨v, out.honestOutputs C⟩

/-- Real-world DKG Boolean experiment (Experiment 0): run `realExec C adv` and feed the joint
outcome to `dist`. -/
@[expose] noncomputable def realGame {Party PK VK SK : Type*} {Adv View : Finset Party → Type*}
    (realExec : RealExecution Party PK VK SK Adv View) (C : Finset Party)
    (adv : Adv C) (dist : Distinguisher Party PK VK SK (View C) C) : Game :=
  (realExec C adv).bind dist

/-- Ideal-world DKG Boolean experiment (Experiment 1): run `idealExecution keyGen C sim` and feed
the joint outcome to `dist`. -/
@[expose] noncomputable def idealGame {Party PK VK SK View : Type*}
    (keyGen : IdealKeyGen Party PK VK SK) (C : Finset Party)
    (sim : Simulator Party PK VK SK View C)
    (dist : Distinguisher Party PK VK SK View C) : Game :=
  (idealExecution keyGen C sim).bind dist

/-- Concrete distinguishing advantage between `realGame` and `idealGame`. -/
@[expose] noncomputable def dkgAdvantage {Party PK VK SK : Type*} {Adv View : Finset Party → Type*}
    (keyGen : IdealKeyGen Party PK VK SK)
    (realExec : RealExecution Party PK VK SK Adv View) (C : Finset Party)
    (adv : Adv C) (sim : Simulator Party PK VK SK (View C) C)
    (dist : Distinguisher Party PK VK SK (View C) C) : ℝ≥0 :=
  Game.advantage (realGame realExec C adv dist) (idealGame keyGen C sim dist)

/-- Vanishing DKG advantage against every distinguisher is equivalent to equality of the real and
ideal joint outcome distributions. -/
theorem dkgAdvantage_eq_zero_iff {Party PK VK SK : Type*} {Adv View : Finset Party → Type*}
    (keyGen : IdealKeyGen Party PK VK SK)
    (realExec : RealExecution Party PK VK SK Adv View) (C : Finset Party)
    (adv : Adv C) (sim : Simulator Party PK VK SK (View C) C) :
    (∀ dist, dkgAdvantage keyGen realExec C adv sim dist = 0) ↔
      realExec C adv = idealExecution keyGen C sim := by
  constructor
  · intro h
    ext outcome
    classical
    have hout := h fun r => PMF.pure (decide (r = outcome))
    rw [dkgAdvantage, Game.advantage, nndist_eq_zero, realGame, idealGame,
      Game.succProbability, Game.succProbability, bind_pure_decide_eq_apply_true',
      bind_pure_decide_eq_apply_true'] at hout
    exact (ENNReal.toNNReal_eq_toNNReal_iff' (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)).mp hout
  · intro h dist
    rw [dkgAdvantage, realGame, idealGame, h]
    exact Game.advantage_self _

/-- Exact equality of real and ideal joint distributions yields zero DKG advantage against every
distinguisher. -/
theorem dkgAdvantage_eq_zero_of_eq {Party PK VK SK : Type*} {Adv View : Finset Party → Type*}
    {keyGen : IdealKeyGen Party PK VK SK}
    {realExec : RealExecution Party PK VK SK Adv View} {C : Finset Party}
    {adv : Adv C} {sim : Simulator Party PK VK SK (View C) C}
    (h : realExec C adv = idealExecution keyGen C sim)
    (dist : Distinguisher Party PK VK SK (View C) C) :
    dkgAdvantage keyGen realExec C adv sim dist = 0 :=
  (dkgAdvantage_eq_zero_iff keyGen realExec C adv sim).mpr h dist

/-- Simulator substitution (mirroring `MPC.ProtocolFamily.advantage_idealGame_le`): if `sim₁` and
`sim₂` have distinguishing advantage at most `ε` on every `target : CorruptKeyView` and every
continuation `k : View C → Game`, replacing `sim₁` by `sim₂` adds at most `ε` to `dkgAdvantage`. -/
theorem dkgAdvantage_le_of_sim_close {Party PK VK SK : Type*} {Adv View : Finset Party → Type*}
    (keyGen : IdealKeyGen Party PK VK SK)
    (realExec : RealExecution Party PK VK SK Adv View) (C : Finset Party)
    (adv : Adv C) (sim₁ sim₂ : Simulator Party PK VK SK (View C) C)
    (dist : Distinguisher Party PK VK SK (View C) C) {ε : ℝ≥0}
    (hclose : ∀ (target : CorruptKeyView Party PK VK SK C) (k : View C → Game),
      Game.advantage ((sim₁ target).bind k) ((sim₂ target).bind k) ≤ ε) :
    dkgAdvantage keyGen realExec C adv sim₂ dist ≤
      dkgAdvantage keyGen realExec C adv sim₁ dist + ε := by
  refine (Game.advantage_triangle _ (idealGame keyGen C sim₁ dist) _).trans ?_
  refine add_le_add le_rfl ?_
  have h1 : idealGame keyGen C sim₁ dist =
      keyGen.bind fun out =>
        (sim₁ (out.corruptView C)).bind fun v => dist ⟨v, out.honestOutputs C⟩ := by
    simp only [idealGame, idealExecution, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have h2 : idealGame keyGen C sim₂ dist =
      keyGen.bind fun out =>
        (sim₂ (out.corruptView C)).bind fun v => dist ⟨v, out.honestOutputs C⟩ := by
    simp only [idealGame, idealExecution, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [h1, h2]
  exact Game.advantage_bind_le_nnreal keyGen _ _ fun out => hclose _ _

/-- Distinguisher returning `true` iff honest parties `i₁` and `i₂` disagree on either `pk` or
`vk`. -/
@[expose] noncomputable def disagreementDistinguisher {Party PK VK SK View : Type*}
    [DecidableEq PK] [DecidableEq VK] {C : Finset Party}
    (i₁ i₂ : {i : Party // i ∉ C}) : Distinguisher Party PK VK SK View C :=
  fun outcome =>
    PMF.pure (decide ((outcome.honest i₁).pk ≠ (outcome.honest i₂).pk ∨
      (outcome.honest i₁).vk ≠ (outcome.honest i₂).vk))

private theorem idealGame_disagreement_eq_pure_false {Party PK VK SK View : Type*}
    [DecidableEq PK] [DecidableEq VK] (keyGen : IdealKeyGen Party PK VK SK)
    {C : Finset Party} (sim : Simulator Party PK VK SK View C)
    (i₁ i₂ : {i : Party // i ∉ C}) :
    idealGame keyGen C sim (disagreementDistinguisher i₁ i₂) = PMF.pure false := by
  simp only [idealGame, idealExecution, disagreementDistinguisher, KeyGenOutput.honestOutputs,
    PMF.bind_bind, PMF.bind_map, Function.comp_def, ne_eq, not_true_eq_false, or_self,
    decide_false, PMF.bind_const]

/-- **Honest agreement**: for any simulator `sim`, the probability that two honest parties
`i₁, i₂ ∉ C` disagree on `(pk, vk)` in the real execution equals the distinguishing advantage of
`disagreementDistinguisher i₁ i₂`. -/
theorem succProbability_disagreement_eq_dkgAdvantage {Party PK VK SK : Type*}
    {Adv View : Finset Party → Type*} [DecidableEq PK] [DecidableEq VK]
    (keyGen : IdealKeyGen Party PK VK SK)
    (realExec : RealExecution Party PK VK SK Adv View) (C : Finset Party)
    (adv : Adv C) (sim : Simulator Party PK VK SK (View C) C)
    (i₁ i₂ : {i : Party // i ∉ C}) :
    Game.succProbability (realGame realExec C adv (disagreementDistinguisher i₁ i₂)) =
      dkgAdvantage keyGen realExec C adv sim (disagreementDistinguisher i₁ i₂) := by
  rw [dkgAdvantage, idealGame_disagreement_eq_pure_false, Game.advantage_pure_false]

/-- Under exact real/ideal equality, every outcome in the support of `realExec C adv` has all
honest parties agreeing on both `pk` and `vk`. -/
theorem honest_agree_of_eq {Party PK VK SK : Type*} {Adv View : Finset Party → Type*}
    {keyGen : IdealKeyGen Party PK VK SK}
    {realExec : RealExecution Party PK VK SK Adv View} {C : Finset Party}
    {adv : Adv C} {sim : Simulator Party PK VK SK (View C) C}
    (h : realExec C adv = idealExecution keyGen C sim)
    {outcome : JointOutcome Party PK VK SK (View C) C}
    (hout : outcome ∈ (realExec C adv).support) (i₁ i₂ : {i : Party // i ∉ C}) :
    (outcome.honest i₁).pk = (outcome.honest i₂).pk ∧
      (outcome.honest i₁).vk = (outcome.honest i₂).vk := by
  rw [h, idealExecution, PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨out, _, hmap⟩
  rw [PMF.mem_support_map_iff] at hmap
  rcases hmap with ⟨_, _, rfl⟩
  exact ⟨rfl, rfl⟩

/-- Concrete per-instance perfect DKG security: zero distinguishing advantage against every
distinguisher for every static corrupt coalition `C` with `C.card ≤ threshold`. -/
@[expose] def PerfectlySecure {Party PK VK SK : Type*} {Adv View : Finset Party → Type*}
    (threshold : ℕ) (keyGen : IdealKeyGen Party PK VK SK)
    (realExec : RealExecution Party PK VK SK Adv View) : Prop :=
  ∀ (C : Finset Party), C.card ≤ threshold → ∀ adv : Adv C,
    ∃ sim : Simulator Party PK VK SK (View C) C,
      ∀ dist : Distinguisher Party PK VK SK (View C) C,
        dkgAdvantage keyGen realExec C adv sim dist = 0

/-- Asymptotic family of DKG protocols and ideal key generators indexed by security parameter
`n : ℕ`. -/
structure Family where
  /-- Party index type at security parameter `n`. -/
  Party : ℕ → Type
  /-- Public key type at security parameter `n`. -/
  PK : ℕ → Type
  /-- Verification key type at security parameter `n`. -/
  VK : ℕ → Type
  /-- Secret share type at security parameter `n`. -/
  SK : ℕ → Type
  /-- Adversary type for static corrupt coalition `C` at security parameter `n`. -/
  Adv : (n : ℕ) → Finset (Party n) → Type
  /-- View type for static corrupt coalition `C` at security parameter `n`. -/
  View : (n : ℕ) → Finset (Party n) → Type
  /-- Maximum static corruption bound `t - 1` at security parameter `n`. -/
  threshold : ℕ → ℕ
  /-- Trusted-dealer key-generation family. -/
  keyGen : (n : ℕ) → IdealKeyGen (Party n) (PK n) (VK n) (SK n)
  /-- Real DKG execution family. -/
  realExec : (n : ℕ) → RealExecution (Party n) (PK n) (VK n) (SK n) (Adv n) (View n)

/-- Asymptotic simulation-based DKG security predicate (targeting Definition 22.16 of
[BonehShoup2023]): relative to admissibility classes `(admissibleAdv, admissibleSim,
admissibleDist)`, for every sequence of static corrupt coalitions `C` within the threshold bound
and every admissible adversary `adv`, there exists an admissible simulator `sim` making the real
and ideal games indistinguishable (`Game.Indistinguishable`) to all admissible distinguishers. -/
@[expose] def Family.Secure (fam : Family)
    (admissibleAdv :
      (C : (n : ℕ) → Finset (fam.Party n)) → ((n : ℕ) → fam.Adv n (C n)) → Prop)
    (admissibleSim :
      (C : (n : ℕ) → Finset (fam.Party n)) →
        ((n : ℕ) → Simulator (fam.Party n) (fam.PK n) (fam.VK n) (fam.SK n)
          (fam.View n (C n)) (C n)) → Prop)
    (admissibleDist :
      (C : (n : ℕ) → Finset (fam.Party n)) →
        ((n : ℕ) → Distinguisher (fam.Party n) (fam.PK n) (fam.VK n) (fam.SK n)
          (fam.View n (C n)) (C n)) → Prop) : Prop :=
  ∀ (C : (n : ℕ) → Finset (fam.Party n)), (∀ n, (C n).card ≤ fam.threshold n) →
    ∀ adv, admissibleAdv C adv →
      ∃ sim, admissibleSim C sim ∧
        Game.Indistinguishable
          (fun dist n => realGame (fam.realExec n) (C n) (adv n) (dist n))
          (fun dist n => idealGame (fam.keyGen n) (C n) (sim n) (dist n))
          (admissibleDist C)

/-- A family bounded by a common negligible error `ε` with admissible simulators satisfies
`Family.Secure`. -/
theorem Family.Secure.of_advantage_le (fam : Family)
    {admissibleAdv :
      (C : (n : ℕ) → Finset (fam.Party n)) → ((n : ℕ) → fam.Adv n (C n)) → Prop}
    {admissibleSim :
      (C : (n : ℕ) → Finset (fam.Party n)) →
        ((n : ℕ) → Simulator (fam.Party n) (fam.PK n) (fam.VK n) (fam.SK n)
          (fam.View n (C n)) (C n)) → Prop}
    {admissibleDist :
      (C : (n : ℕ) → Finset (fam.Party n)) →
        ((n : ℕ) → Distinguisher (fam.Party n) (fam.PK n) (fam.VK n) (fam.SK n)
          (fam.View n (C n)) (C n)) → Prop}
    (h : ∀ (C : (n : ℕ) → Finset (fam.Party n)), (∀ n, (C n).card ≤ fam.threshold n) →
      ∀ adv, admissibleAdv C adv →
        ∃ sim, admissibleSim C sim ∧
          ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
            ∀ dist, admissibleDist C dist →
              ∀ n, dkgAdvantage (fam.keyGen n) (fam.realExec n) (C n) (adv n) (sim n)
                (dist n) ≤ ε n) :
    fam.Secure admissibleAdv admissibleSim admissibleDist := by
  intro C hC adv hadv
  rcases h C hC adv hadv with ⟨sim, hsim, ε, hε, hle⟩
  exact ⟨sim, hsim, fun dist hdist => negligible_of_le hε (hle dist hdist)⟩

/-- Exact real/ideal equality at every security parameter with an admissible simulator satisfies
`Family.Secure` against all distinguishers. -/
theorem Family.Secure.of_perfect (fam : Family)
    {admissibleAdv :
      (C : (n : ℕ) → Finset (fam.Party n)) → ((n : ℕ) → fam.Adv n (C n)) → Prop}
    {admissibleSim :
      (C : (n : ℕ) → Finset (fam.Party n)) →
        ((n : ℕ) → Simulator (fam.Party n) (fam.PK n) (fam.VK n) (fam.SK n)
          (fam.View n (C n)) (C n)) → Prop}
    {admissibleDist :
      (C : (n : ℕ) → Finset (fam.Party n)) →
        ((n : ℕ) → Distinguisher (fam.Party n) (fam.PK n) (fam.VK n) (fam.SK n)
          (fam.View n (C n)) (C n)) → Prop}
    (h : ∀ (C : (n : ℕ) → Finset (fam.Party n)), (∀ n, (C n).card ≤ fam.threshold n) →
      ∀ adv, admissibleAdv C adv →
        ∃ sim, admissibleSim C sim ∧
          ∀ n, fam.realExec n (C n) (adv n) = idealExecution (fam.keyGen n) (C n) (sim n)) :
    fam.Secure admissibleAdv admissibleSim admissibleDist := by
  refine Family.Secure.of_advantage_le fam fun C hC adv hadv => ?_
  rcases h C hC adv hadv with ⟨sim, hsim, heq⟩
  refine ⟨sim, hsim, fun _ => 0, negligible_zero, fun dist _ n => ?_⟩
  exact le_of_eq (dkgAdvantage_eq_zero_of_eq (heq n) (dist n))

end GameAndDefinition

/-! ### Ideal Discrete-Log Key Generation and Monomial Commitment Interpolation -/

section DLKeyGen

variable {F Party G : Type*} [Field F] [Fintype Party] [AddCommGroup G] [Module F G]

/-- Deterministic discrete-log threshold key-generation output for a secret `secret : F` and
Shamir tail coefficients `r : Randomness params`, written additively in `G` with generator `g`. -/
@[expose] noncomputable def dlKeyGenOf (params : Params F Party) (g : G) (secret : F)
    (r : Randomness params) : KeyGenOutput Party G (Party → G) F where
  pk := secret • g
  vk := fun i => share params r secret i • g
  sk := share params r secret

/-- Ideal discrete-log threshold key generator: draws `(secret, r)` uniformly over
`F × Randomness params` and returns `dlKeyGenOf params g secret r`. -/
@[expose] noncomputable def dlKeyGen [Fintype F] (params : Params F Party) (g : G) :
    IdealKeyGen Party G (Party → G) F :=
  (uniformOfFintype (F × Randomness params)).map fun pair =>
    dlKeyGenOf params g pair.fst pair.snd

/-- For every output `out` in the support of `dlKeyGen params g` and every authorized coalition `S`,
Lagrange interpolation in the exponent combines `out.vk` on `S` into `out.pk`. -/
theorem dlKeyGen_support_lagrange_vk_eq_pk [Fintype F] (params : Params F Party) (g : G)
    {out : KeyGenOutput Party G (Party → G) F} (hout : out ∈ (dlKeyGen params g).support)
    {S : Finset Party} (hS : authorized params S) :
    ∑ i : S, Polynomial.lagrangeWeightAtZero (fun i : S => params.point i.val) i •
      out.vk i.val = out.pk := by
  rw [dlKeyGen, PMF.mem_support_map_iff] at hout
  rcases hout with ⟨⟨secret, r⟩, _, rfl⟩
  exact sum_lagrangeWeightAtZero_smul_share_smul params r secret hS g

/-- Monomial coefficient `k` of the Shamir sharing polynomial for `(secret, r)`. -/
private theorem sharingPolynomial_coeff_eq_cons (params : Params F Party) (secret : F)
    (r : Randomness params) (k : Fin (params.threshold + 1)) :
    (Polynomial.sharingPolynomial secret
      (Polynomial.tailPolynomial params.threshold r)).coeff k.val =
      (Fin.cons secret (fun j => r j) : Fin (params.threshold + 1) → F) k := by
  refine Fin.cases ?_ ?_ k
  · simp [Polynomial.coeff_zero_sharingPolynomial]
  · intro j
    simp [Polynomial.sharingPolynomial, Polynomial.tailPolynomial_coeff]

/-- Evaluating the monomial commitment vector `k ↦ Fin.cons secret r k • g` at `params.point i`
yields `(share params r secret i) • g`. -/
private theorem sum_pow_smul_cons_eq_share_smul (params : Params F Party) (g : G) (secret : F)
    (r : Randomness params) (i : Party) :
    ∑ k : Fin (params.threshold + 1),
        (params.point i ^ k.val) •
          ((Fin.cons secret (fun j => r j) : Fin (params.threshold + 1) → F) k • g) =
      share params r secret i • g := by
  let p := Polynomial.sharingPolynomial secret (Polynomial.tailPolynomial params.threshold r)
  have hdeg : p.degree < (params.threshold + 1 : WithBot ℕ) :=
    Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ secret params.threshold r
  have hnat : p.natDegree < params.threshold + 1 := by
    by_cases hp : p = 0
    · rw [hp]; simp
    · rw [_root_.Polynomial.degree_eq_natDegree hp] at hdeg
      exact_mod_cast hdeg
  have heval : share params r secret i =
      ∑ k : Fin (params.threshold + 1),
        (params.point i ^ k.val) *
          (Fin.cons secret (fun j => r j) : Fin (params.threshold + 1) → F) k := by
    change p.eval (params.point i) = _
    rw [_root_.Polynomial.eval_eq_sum_range' hnat, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ => ?_
    rw [← sharingPolynomial_coeff_eq_cons params secret r k, mul_comm]
  rw [heval, sum_smul]
  exact sum_congr rfl fun k _ => by rw [mul_smul]

/-- **Lagrange-in-the-exponent monomial commitment interpolator**: given `pk0 = f(0) • g` and
`vkL l = f(point l) • g` on a node set `L` with `params.threshold ≤ L.card`, computes the `k`-th
monomial coefficient commitment `f.coeff k • g` using only public group operations and no discrete
logarithms. -/
@[expose] noncomputable def interpCoeffCommit [DecidableEq Party] (params : Params F Party)
    (L : Finset Party) (pk0 : G) (vkL : Party → G) (k : Fin (params.threshold + 1)) : G :=
  (Lagrange.basis (insertNone L) params.pointOrZero none).coeff k.val • pk0 +
    ∑ l ∈ L, (Lagrange.basis (insertNone L) params.pointOrZero (some l)).coeff k.val • vkL l

/-- Exactness of `interpCoeffCommit`: whenever `params.threshold ≤ L.card`, interpolating from
`secret • g` and `fun i => share params r secret i • g` reproduces the exact monomial coefficient
commitments `(Fin.cons secret (fun j => r j) : Fin (params.threshold + 1) → F) k • g`. -/
theorem interpCoeffCommit_eq_coeff_smul [DecidableEq Party] (params : Params F Party)
    {L : Finset Party} (hL : params.threshold ≤ L.card) (g : G) (secret : F)
    (r : Randomness params) (k : Fin (params.threshold + 1)) :
    interpCoeffCommit params L (secret • g) (fun i => share params r secret i • g) k =
      (Fin.cons secret (fun j => r j) : Fin (params.threshold + 1) → F) k • g := by
  let p := Polynomial.sharingPolynomial secret (Polynomial.tailPolynomial params.threshold r)
  have hdeg : p.degree < #(insertNone L) := by
    refine (Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ secret
      params.threshold r).trans_le ?_
    rw [card_insertNone]
    exact_mod_cast Nat.succ_le_succ hL
  have hpoly : p = Lagrange.interpolate (insertNone L) params.pointOrZero
      (fun o => p.eval (params.pointOrZero o)) :=
    Lagrange.eq_interpolate (params.pointOrZero_injective.injOn (s := ↑(insertNone L))) hdeg
  have hcoeff : p.coeff k.val =
      (Lagrange.basis (insertNone L) params.pointOrZero none).coeff k.val * secret +
        ∑ l ∈ L, (Lagrange.basis (insertNone L) params.pointOrZero (some l)).coeff k.val *
          share params r secret l := by
    conv_lhs => rw [hpoly, Lagrange.interpolate_apply]
    change (_root_.Polynomial.lcoeff F k.val)
      (∑ x ∈ insertNone L,
        _root_.Polynomial.C (p.eval (params.pointOrZero x)) *
          Lagrange.basis (insertNone L) params.pointOrZero x) = _
    rw [map_sum, sum_insertNone]
    simp only [_root_.Polynomial.lcoeff_apply, _root_.Polynomial.coeff_C_mul,
      Params.pointOrZero_none, Params.pointOrZero_some, mul_comm]
    have hzero : p.eval 0 = secret := by
      simp [p, Polynomial.sharingPolynomial_eval]
    rw [hzero]
    rfl
  rw [← sharingPolynomial_coeff_eq_cons params secret r k, hcoeff, add_smul, sum_smul,
    interpCoeffCommit]
  congr 1
  · rw [mul_smul]
  · exact sum_congr rfl fun l _ => by rw [mul_smul]

end DLKeyGen

/-! ### Two-Phase `Π_sdkg` Static-Dealer Core -/

section SDKG

variable {F Party G : Type*} [Field F] [Fintype Party]

/-- Per-dealer random coins in the two-phase `Π_sdkg` protocol: a secret sharing polynomial
`(secret, secretTail)` and an independent Pedersen blinding polynomial `(blind, blindTail)`. -/
structure DealerCoins (params : Params F Party) where
  /-- Constant term `α_j` of dealer `j`'s secret sharing polynomial. -/
  secret : F
  /-- Higher-degree coefficients of the secret polynomial. -/
  secretTail : Randomness params
  /-- Constant term `β_j` of dealer `j`'s Phase-1 Pedersen blinding polynomial. -/
  blind : F
  /-- Higher-degree coefficients of the blinding polynomial. -/
  blindTail : Randomness params

/-- Equivalence packaging `DealerCoins params` as nested pairs for uniform sampling. -/
def DealerCoins.equivProd (params : Params F Party) :
    DealerCoins params ≃ (F × Randomness params) × (F × Randomness params) where
  toFun c := ((c.secret, c.secretTail), (c.blind, c.blindTail))
  invFun := fun ((secret, secretTail), (blind, blindTail)) => ⟨secret, secretTail, blind, blindTail⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

noncomputable instance [Fintype F] (params : Params F Party) : Fintype (DealerCoins params) :=
  Fintype.ofEquiv _ (DealerCoins.equivProd params).symm

instance (params : Params F Party) : Nonempty (DealerCoins params) :=
  ⟨⟨0, 0, 0, 0⟩⟩

/-- Public two-phase broadcast published by one dealer in `Π_sdkg`: Phase-1 Pedersen coefficient
commitments and Phase-2 Feldman coefficient commitments. -/
structure DealerBroadcast (params : Params F Party) (G : Type*) where
  /-- Phase-1 Pedersen commitments `C_{j,k} = α_{j,k} • g + β_{j,k} • h`. -/
  phase1 : Fin (params.threshold + 1) → G
  /-- Phase-2 Feldman commitments `A_{j,k} = α_{j,k} • g`. -/
  phase2 : Fin (params.threshold + 1) → G

/-- Private shares received by the corrupted coalition `C` from one dealer in `Π_sdkg`. -/
structure DealerCorruptShares (C : Finset Party) (F : Type*) where
  /-- Secret polynomial shares `f_j(point c)` for `c ∈ C`. -/
  secretShare : C → F
  /-- Blinding polynomial shares `f'_j(point c)` for `c ∈ C`. -/
  blindShare : C → F

/-- Complete adversary view for a qualified dealer set `Q` and static corrupt coalition `C` in
`Π_sdkg`: every dealer's Phase-1 and Phase-2 broadcasts together with every corrupt party's
received secret and blinding shares. -/
structure SDKGView (params : Params F Party) (G : Type*) (Q C : Finset Party) where
  /-- Public two-phase broadcasts for all qualified dealers `j ∈ Q`. -/
  broadcast : Q → DealerBroadcast params G
  /-- Private secret and blinding shares sent by each `j ∈ Q` to `C`. -/
  corruptShares : Q → DealerCorruptShares C F

/-- Honest two-phase broadcast computed from `coins` for bases `g, h : G`. -/
@[expose] def DealerCoins.broadcast [AddCommGroup G] [Module F G]
    (params : Params F Party) (g h : G) (coins : DealerCoins params) :
    DealerBroadcast params G where
  phase1 k := (Fin.cons coins.secret (fun j => coins.secretTail j) :
      Fin (params.threshold + 1) → F) k • g +
    (Fin.cons coins.blind (fun j => coins.blindTail j) :
      Fin (params.threshold + 1) → F) k • h
  phase2 k := (Fin.cons coins.secret (fun j => coins.secretTail j) :
      Fin (params.threshold + 1) → F) k • g

/-- Honest corrupt-coalition shares computed from `coins`. -/
@[expose] noncomputable def DealerCoins.corruptShares (params : Params F Party) (C : Finset Party)
    (coins : DealerCoins params) : DealerCorruptShares C F where
  secretShare c := share params coins.secretTail coins.secret c.val
  blindShare c := share params coins.blindTail coins.blind c.val

/-- Phase-1 Pedersen share check for dealer broadcast `b` and party `i`'s share pair `(s, s')`. -/
@[expose] def DealerBroadcast.phase1Holds [AddCommGroup G] [Module F G]
    (params : Params F Party) (g h : G) (b : DealerBroadcast params G)
    (i : Party) (s s' : F) : Prop :=
  s • g + s' • h = ∑ k : Fin (params.threshold + 1), (params.point i ^ k.val) • b.phase1 k

instance [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Params F Party) (g h : G) (b : DealerBroadcast params G)
    (i : Party) (s s' : F) :
    Decidable (b.phase1Holds params g h i s s') :=
  inferInstanceAs (Decidable (_ = _))

/-- Phase-2 Feldman share check for dealer broadcast `b` and party `i`'s secret share `s`. -/
@[expose] def DealerBroadcast.phase2Holds [AddCommGroup G] [Module F G]
    (params : Params F Party) (g : G) (b : DealerBroadcast params G)
    (i : Party) (s : F) : Prop :=
  s • g = ∑ k : Fin (params.threshold + 1), (params.point i ^ k.val) • b.phase2 k

instance [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Params F Party) (g : G) (b : DealerBroadcast params G)
    (i : Party) (s : F) :
    Decidable (b.phase2Holds params g i s) :=
  inferInstanceAs (Decidable (_ = _))

/-- **Completeness of `Π_sdkg` Phase 1**: every honest dealer's shares pass `phase1Holds`. -/
theorem DealerCoins.phase1Holds [AddCommGroup G] [Module F G]
    (params : Params F Party) (g h : G) (coins : DealerCoins params) (i : Party) :
    (coins.broadcast params g h).phase1Holds params g h i
      (share params coins.secretTail coins.secret i)
      (share params coins.blindTail coins.blind i) := by
  simp only [DealerBroadcast.phase1Holds, DealerCoins.broadcast, smul_add, sum_add_distrib]
  rw [sum_pow_smul_cons_eq_share_smul, sum_pow_smul_cons_eq_share_smul]

/-- **Completeness of `Π_sdkg` Phase 2**: every honest dealer's shares pass `phase2Holds`. -/
theorem DealerCoins.phase2Holds [AddCommGroup G] [Module F G]
    (params : Params F Party) (g h : G) (coins : DealerCoins params) (i : Party) :
    (coins.broadcast params g h).phase2Holds params g i
      (share params coins.secretTail coins.secret i) :=
  (sum_pow_smul_cons_eq_share_smul params g coins.secret coins.secretTail i).symm

/-- Bridge to `Cslib.Crypto.PrimeOrderGroupFamily.pedersenCommit`: over any prime-order group
family `GF`, each Phase-1 entry of `DealerCoins.broadcast` is an instance of
`GF.pedersenCommit`. -/
theorem DealerCoins.phase1_eq_pedersenCommit (GF : PrimeOrderGroupFamily) (d : GF.Desc)
    [Fact (Nat.Prime (GF.order d))] (h : GF.Carrier d)
    (params : Params (ZMod (GF.order d)) Party) (coins : DealerCoins params)
    (k : Fin (params.threshold + 1)) :
    (coins.broadcast params (GF.generator d) h).phase1 k =
      GF.pedersenCommit d h
        ((Fin.cons coins.secret (fun j => coins.secretTail j) :
          Fin (params.threshold + 1) → ZMod (GF.order d)) k)
        ((Fin.cons coins.blind (fun j => coins.blindTail j) :
          Fin (params.threshold + 1) → ZMod (GF.order d)) k) :=
  rfl

/-- **Phase-2 commitment recovery**: when a qualified dealer's Phase-2 broadcast fails
verification, honest parties holding verified shares `σ : S → F` on an authorized set `S`
reconstruct the dealer's full Phase-2 commitment vector `Fin (t + 1) → G` using any `L ⊆ S` with
`params.threshold ≤ L.card`. -/
@[expose] noncomputable def sdkgRecoverPhase2 [AddCommGroup G] [Module F G] [DecidableEq Party]
    (params : Params F Party) (g : G) (S L : Finset Party) (_hLS : L ⊆ S)
    (σ : S → F) (k : Fin (params.threshold + 1)) : G :=
  interpCoeffCommit params L (reconstruct params S σ • g)
    (fun p => if hp : p ∈ S then σ ⟨p, hp⟩ • g else 0) k

/-- Exactness of `sdkgRecoverPhase2`: on an authorized set `S` holding honest Shamir shares of
`(secret, r)`, recovery reproduces the exact Phase-2 commitment vector at every index `k`. -/
theorem sdkgRecoverPhase2_eq [AddCommGroup G] [Module F G] [DecidableEq Party]
    (params : Params F Party) (g : G) {S L : Finset Party} (hS : authorized params S)
    (hLS : L ⊆ S) (hL : params.threshold ≤ L.card) (secret : F) (r : Randomness params)
    (k : Fin (params.threshold + 1)) :
    sdkgRecoverPhase2 params g S L hLS (fun i : S => share params r secret i.val) k =
      (Fin.cons secret (fun j => r j) : Fin (params.threshold + 1) → F) k • g := by
  have hrec : reconstruct params S (fun i : S => share params r secret i.val) = secret :=
    reconstruct_share_eq_secret params r secret hS
  have hsub : interpCoeffCommit params L (secret • g)
      (fun p => if hp : p ∈ S then share params r secret p • g else 0) k =
      interpCoeffCommit params L (secret • g)
        (fun p => share params r secret p • g) k := by
    simp only [interpCoeffCommit]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    simp only [hLS hl, ↓reduceDIte]
  rw [sdkgRecoverPhase2, hrec, hsub]
  exact interpCoeffCommit_eq_coeff_smul params hL g secret r k

section StaticSimulation

variable [AddCommGroup G] [Module F G] [DecidableEq Party]

/-- Combine honest-dealer coins on `Q \ C` with adversary-chosen coins on `Q ∩ C`. -/
@[expose] def mergeDealerCoins {params : Params F Party} (Q C : Finset Party)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params)
    (honestCoins : {j : Party // j ∈ Q \ C} → DealerCoins params) :
    Q → DealerCoins params :=
  fun j =>
    if hjC : j.val ∈ C then
      corruptCoins ⟨j.val, Finset.mem_inter.mpr ⟨j.property, hjC⟩⟩
    else
      honestCoins ⟨j.val, Finset.mem_sdiff.mpr ⟨j.property, hjC⟩⟩

/-- Joint outcome produced in the static-dealer `Π_sdkg` execution from the full qualified-dealer
coin vector `allCoins : Q → DealerCoins params`. Every honest party derives `pk` and `vk` from the
broadcast `phase2` vectors and `sk` by summing its received Shamir shares. -/
@[expose] noncomputable def sdkgStaticOutcome (params : Params F Party) (g h : G)
    (Q C : Finset Party) (allCoins : Q → DealerCoins params) :
    JointOutcome Party G (Party → G) F (SDKGView params G Q C) C where
  view :=
    { broadcast := fun j => (allCoins j).broadcast params g h
      corruptShares := fun j => (allCoins j).corruptShares params C }
  honest i :=
    { pk := ∑ j : Q, ((allCoins j).broadcast params g h).phase2 0
      vk := fun p => ∑ j : Q, ∑ k : Fin (params.threshold + 1),
        (params.point p ^ k.val) • ((allCoins j).broadcast params g h).phase2 k
      sk := ∑ j : Q, share params (allCoins j).secretTail (allCoins j).secret i.val }

omit [DecidableEq Party] in
/-- Honest parties' outputs in `sdkgStaticOutcome` coincide with `dlKeyGenOf` applied to the
summed secret and summed tail-coefficient vector across `Q`. -/
theorem sdkgStaticOutcome_honest_eq_dlKeyGenOf (params : Params F Party) (g h : G)
    (Q C : Finset Party) (allCoins : Q → DealerCoins params) :
    (sdkgStaticOutcome params g h Q C allCoins).honest =
      (dlKeyGenOf params g
        (∑ j : Q, (allCoins j).secret)
        (∑ j : Q, (allCoins j).secretTail)).honestOutputs C := by
  funext i
  simp only [sdkgStaticOutcome, dlKeyGenOf, KeyGenOutput.honestOutputs, DealerCoins.broadcast]
  congr 1
  · simp only [Fin.cons_zero, sum_smul]
  · funext p
    have hterm : ∀ j : Q,
        ∑ k : Fin (params.threshold + 1),
          (params.point p ^ k.val) •
            ((Fin.cons (allCoins j).secret (fun l => (allCoins j).secretTail l) :
              Fin (params.threshold + 1) → F) k • g) =
          share params (allCoins j).secretTail (allCoins j).secret p • g :=
      fun j => sum_pow_smul_cons_eq_share_smul params g (allCoins j).secret
        (allCoins j).secretTail p
    simp_rw [hterm]
    rw [← sum_smul, ← share_sum]
  · exact (share_sum Finset.univ params (fun j : Q => (allCoins j).secretTail)
      (fun j : Q => (allCoins j).secret) i.val).symm

/-- Static-dealer `Π_sdkg` real execution for a fixed qualified dealer set `Q`: honest dealers in
`Q \ C` sample uniform `DealerCoins`, while the static adversary supplies arbitrary consistent
polynomials `corruptCoins` for `Q ∩ C`. -/
noncomputable def sdkgStaticRealExec [Fintype F] (params : Params F Party) (g h : G)
    (Q : Finset Party) :
    RealExecution Party G (Party → G) F
      (fun C => {j : Party // j ∈ Q ∩ C} → DealerCoins params)
      (fun C => SDKGView params G Q C) :=
  fun C corruptCoins =>
    (uniformOfFintype ({j : Party // j ∈ Q \ C} → DealerCoins params)).map fun honestCoins =>
      sdkgStaticOutcome params g h Q C (mergeDealerCoins Q C corruptCoins honestCoins)

/-- Deterministic coin lookup on `Q \ {hStar}` used by `sdkgStaticSimulator`. -/
private def otherDealerCoins {params : Params F Party} (Q C : Finset Party) (hStar : Party)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params)
    (restCoins : {j : Party // j ∈ (Q \ C).erase hStar} → DealerCoins params)
    (j : {j : Party // j ∈ Q.erase hStar}) : DealerCoins params :=
  have hjQ : j.val ∈ Q := Finset.mem_of_mem_erase j.property
  have hjne : j.val ≠ hStar := (Finset.mem_erase.mp j.property).left
  if hjC : j.val ∈ C then
    corruptCoins ⟨j.val, Finset.mem_inter.mpr ⟨hjQ, hjC⟩⟩
  else
    restCoins ⟨j.val, Finset.mem_erase.mpr ⟨hjne, Finset.mem_sdiff.mpr ⟨hjQ, hjC⟩⟩⟩

/-- Deterministic view assembly inside `sdkgStaticSimulator`, factored out for clarity. -/
private noncomputable def simSDKGView (params : Params F Party) (g h : G)
    (Q : Finset Party) {C : Finset Party} (hStar : Party) (L : Finset Party)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params)
    (target : CorruptKeyView Party G (Party → G) F C)
    (restCoins : {j : Party // j ∈ (Q \ C).erase hStar} → DealerCoins params)
    (blindStar : F × Randomness params) : SDKGView params G Q C :=
  let others := otherDealerCoins Q C hStar corruptCoins restCoins
  let pkStar : G := target.pk - ∑ j : Q.erase hStar, (others j).secret • g
  let vkStar : Party → G := fun p =>
    target.vk p - ∑ j : Q.erase hStar,
      share params (others j).secretTail (others j).secret p • g
  let phase2Star : Fin (params.threshold + 1) → G := interpCoeffCommit params L pkStar vkStar
  let bStar : DealerBroadcast params G :=
    { phase1 := fun k => phase2Star k +
        (Fin.cons blindStar.fst (fun l => blindStar.snd l) : Fin (params.threshold + 1) → F) k • h
      phase2 := phase2Star }
  let csStar : DealerCorruptShares C F :=
    { secretShare := fun c =>
        target.shares c - ∑ j : Q.erase hStar,
          share params (others j).secretTail (others j).secret c.val
      blindShare := fun c => share params blindStar.snd blindStar.fst c.val }
  { broadcast := fun j =>
      if hj : j.val = hStar then bStar
      else (others ⟨j.val, Finset.mem_erase.mpr ⟨hj, j.property⟩⟩).broadcast params g h
    corruptShares := fun j =>
      if hj : j.val = hStar then csStar
      else (others ⟨j.val, Finset.mem_erase.mpr ⟨hj, j.property⟩⟩).corruptShares params C }

/-- **Explicit `Π_sdkg` static-dealer simulator**: given ONLY
`target : CorruptKeyView Party G (Party → G) F C` (never the secret key, tail randomness, or
honest shares), samples coins for `(Q \ C).erase hStar` and a fresh Phase-1 blinding polynomial for
`hStar`, computes `hStar`'s residual `(pkStar, vkStar)` and corrupt secret shares by subtracting
the other dealers in `Q`, and programs `hStar`'s Phase-2 Feldman commitments via
`interpCoeffCommit` over `L`. -/
noncomputable def sdkgStaticSimulator [Fintype F] (params : Params F Party) (g h : G)
    (Q : Finset Party) {C : Finset Party} (hStar : Party) (L : Finset Party)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params) :
    Simulator Party G (Party → G) F (SDKGView params G Q C) C :=
  fun target =>
    (uniformOfFintype ({j : Party // j ∈ (Q \ C).erase hStar} → DealerCoins params)).bind
      fun restCoins =>
        (uniformOfFintype (F × Randomness params)).map fun blindStar =>
          simSDKGView params g h Q hStar L corruptCoins target restCoins blindStar

private def piFinsetInsertEquiv {α : Type*} (S : Finset Party) (a : Party) (ha : a ∈ S) :
    (S → α) ≃ α × (S.erase a → α) where
  toFun f := (f ⟨a, ha⟩, fun x => f ⟨x.val, Finset.mem_of_mem_erase x.property⟩)
  invFun p x :=
    if hx : x.val = a then p.fst
    else p.snd ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.property⟩⟩
  left_inv f := by
    funext x
    by_cases hx : x.val = a
    · simp only [hx, ↓reduceDIte]
      exact congrArg f (Subtype.ext hx.symm)
    · simp only [hx, ↓reduceDIte]
  right_inv p := by
    rcases p with ⟨v, rest⟩
    apply Prod.ext
    · simp only [↓reduceDIte]
    · funext x
      have hne : x.val ≠ a := (Finset.mem_erase.mp x.property).left
      simp only [hne, ↓reduceDIte]

omit [Fintype Party] in
private theorem sum_subtype_eq_add_erase {M : Type*} [AddCommMonoid M]
    (S : Finset Party) {a : Party} (ha : a ∈ S) (f : S → M) :
    ∑ j : S, f j = f ⟨a, ha⟩ + ∑ j : S.erase a, f ⟨j.val, Finset.mem_of_mem_erase j.property⟩ := by
  have haMem : (⟨a, ha⟩ : S) ∈ (Finset.univ : Finset S) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ haMem]
  congr 1
  refine (Finset.sum_nbij (fun j : S.erase a => (⟨j.val, Finset.mem_of_mem_erase j.property⟩ : S))
    ?_ ?_ ?_ ?_).symm
  · intro j _
    exact Finset.mem_erase.mpr
      ⟨fun h => (Finset.mem_erase.mp j.property).left (congrArg Subtype.val h), Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ heq
    exact Subtype.ext (congrArg (Subtype.val : S → Party) heq)
  · intro j hj
    have hv : j.val ≠ a := fun h => (Finset.mem_erase.mp hj).left (Subtype.ext h)
    exact ⟨⟨j.val, Finset.mem_erase.mpr ⟨hv, j.property⟩⟩, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

omit [DecidableEq Party] in
private theorem share_sub_eq (params : Params F Party) (r₁ r₂ : Randomness params) (s₁ s₂ : F)
    (i : Party) :
    share params (r₁ - r₂) (s₁ - s₂) i = share params r₁ s₁ i - share params r₂ s₂ i := by
  have h := share_add params (r₁ - r₂) r₂ (s₁ - s₂) s₂ i
  rw [sub_add_cancel, sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem mergeDealerCoins_at_hStar {params : Params F Party} (Q C : Finset Party)
    {hStar : Party} (hhStarQ : hStar ∈ Q) (hhStarC : hStar ∉ C)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params)
    (restCoins : {j : Party // j ∈ (Q \ C).erase hStar} → DealerCoins params)
    (starCoins : DealerCoins params) :
    mergeDealerCoins Q C corruptCoins
        ((piFinsetInsertEquiv (Q \ C) hStar
          (Finset.mem_sdiff.mpr ⟨hhStarQ, hhStarC⟩)).symm (starCoins, restCoins))
        ⟨hStar, hhStarQ⟩ = starCoins := by
  simp only [mergeDealerCoins, hhStarC, ↓reduceDIte, piFinsetInsertEquiv, Equiv.coe_fn_symm_mk]

private theorem mergeDealerCoins_of_ne {params : Params F Party} (Q C : Finset Party)
    {hStar : Party} (hhStarQ : hStar ∈ Q) (hhStarC : hStar ∉ C)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params)
    (restCoins : {j : Party // j ∈ (Q \ C).erase hStar} → DealerCoins params)
    (starCoins : DealerCoins params)
    (j : Q) (hj : j.val ≠ hStar) :
    mergeDealerCoins Q C corruptCoins
        ((piFinsetInsertEquiv (Q \ C) hStar
          (Finset.mem_sdiff.mpr ⟨hhStarQ, hhStarC⟩)).symm (starCoins, restCoins)) j =
      otherDealerCoins Q C hStar corruptCoins restCoins
        ⟨j.val, Finset.mem_erase.mpr ⟨hj, j.property⟩⟩ := by
  by_cases hjC : j.val ∈ C
  · simp only [mergeDealerCoins, otherDealerCoins, hjC, ↓reduceDIte]
  · simp only [mergeDealerCoins, otherDealerCoins, hjC, ↓reduceDIte, piFinsetInsertEquiv,
      Equiv.coe_fn_symm_mk, hj]

private theorem sum_coins_proj_eq {params : Params F Party} {M : Type*} [AddCommGroup M]
    (Q : Finset Party) {hStar : Party} (hhStarQ : hStar ∈ Q)
    (allCoins : Q → DealerCoins params) (others : Q.erase hStar → DealerCoins params)
    (starCoins : DealerCoins params)
    (hat : allCoins ⟨hStar, hhStarQ⟩ = starCoins)
    (hne : ∀ (j : Q) (hj : j.val ≠ hStar),
      allCoins j = others ⟨j.val, Finset.mem_erase.mpr ⟨hj, j.property⟩⟩)
    (proj : DealerCoins params → M) (tot : M)
    (hproj : proj starCoins = tot - ∑ j : Q.erase hStar, proj (others j)) :
    ∑ j : Q, proj (allCoins j) = tot := by
  rw [sum_subtype_eq_add_erase Q hhStarQ, hat, hproj]
  have her :
      ∑ j : Q.erase hStar, proj (allCoins ⟨j.val, Finset.mem_of_mem_erase j.property⟩) =
        ∑ j : Q.erase hStar, proj (others j) :=
    sum_congr rfl fun j _ => congrArg proj (hne _ (Finset.mem_erase.mp j.property).left)
  rw [her]
  exact sub_add_cancel tot _

/-- **Concrete first theorem toward Theorem 22.12 (`Π_sdkg`)**: for any fixed qualified dealer set
`Q` containing at least one honest dealer `hStar ∈ Q \ C`, any node set `L` with
`params.threshold ≤ L.card`, and any adversarial dealer polynomials `corruptCoins` on `Q ∩ C`, the
real joint distribution `sdkgStaticRealExec` is *identically equal* to
`idealExecution (dlKeyGen params g) C (sdkgStaticSimulator ...)`. -/
theorem sdkgStaticRealExec_eq_idealExecution [Fintype F] (params : Params F Party) (g h : G)
    (Q C : Finset Party) {hStar : Party} (hhStarQ : hStar ∈ Q) (hhStarC : hStar ∉ C)
    {L : Finset Party} (hL : params.threshold ≤ L.card)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params) :
    sdkgStaticRealExec params g h Q C corruptCoins =
      idealExecution (dlKeyGen params g) C
        (sdkgStaticSimulator params g h Q hStar L corruptCoins) := by
  let hhStarHC : hStar ∈ Q \ C := Finset.mem_sdiff.mpr ⟨hhStarQ, hhStarC⟩
  let eSplit : ({j : Party // j ∈ Q \ C} → DealerCoins params) ≃
      DealerCoins params × ({j : Party // j ∈ (Q \ C).erase hStar} → DealerCoins params) :=
    piFinsetInsertEquiv (Q \ C) hStar hhStarHC
  let eCoins := DealerCoins.equivProd params
  let idealOut : F × Randomness params →
      ({j : Party // j ∈ (Q \ C).erase hStar} → DealerCoins params) →
      F × Randomness params →
      JointOutcome Party G (Party → G) F (SDKGView params G Q C) C :=
    fun total restCoins starBlind =>
      { view := simSDKGView params g h Q hStar L corruptCoins
          ((dlKeyGenOf params g total.fst total.snd).corruptView C) restCoins starBlind
        honest := (dlKeyGenOf params g total.fst total.snd).honestOutputs C }
  -- Step 1: decompose uniform `honestCoins` into `(restCoins, starBlind, starSecret)`.
  rw [sdkgStaticRealExec, ← uniformOfFintype_map_equiv eSplit.symm, PMF.map_comp, PMF.map,
    ← uniformOfFintype_prod, PMF.bind_bind]
  rw [← uniformOfFintype_map_equiv eCoins.symm, PMF.bind_map, ← uniformOfFintype_prod,
    PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm]
  have hswap : ∀ starBlind : F × Randomness params,
      ((uniformOfFintype (F × Randomness params)).bind fun starSecret =>
        (uniformOfFintype ({j : Party // j ∈ (Q \ C).erase hStar} → DealerCoins params)).bind
          fun restCoins =>
            PMF.pure (sdkgStaticOutcome params g h Q C
              (mergeDealerCoins Q C corruptCoins
                (eSplit.symm (eCoins.symm (starSecret, starBlind), restCoins))))) =
      (uniformOfFintype ({j : Party // j ∈ (Q \ C).erase hStar} → DealerCoins params)).bind
        fun restCoins =>
          (uniformOfFintype (F × Randomness params)).bind fun starSecret =>
            PMF.pure (sdkgStaticOutcome params g h Q C
              (mergeDealerCoins Q C corruptCoins
                (eSplit.symm (eCoins.symm (starSecret, starBlind), restCoins)))) :=
    fun _ => PMF.bind_comm _ _ _
  simp_rw [hswap]
  rw [PMF.bind_comm]
  -- Step 2: for each fixed `(restCoins, starBlind)`, shift `starSecret` by the summed other coins.
  have hshift :
      ∀ (restCoins : {j : Party // j ∈ (Q \ C).erase hStar} → DealerCoins params)
        (starBlind : F × Randomness params),
        ((uniformOfFintype (F × Randomness params)).bind fun starSecret =>
          PMF.pure (sdkgStaticOutcome params g h Q C
            (mergeDealerCoins Q C corruptCoins
              (eSplit.symm (eCoins.symm (starSecret, starBlind), restCoins))))) =
        (uniformOfFintype (F × Randomness params)).bind fun total =>
          PMF.pure (idealOut total restCoins starBlind) := by
    intro restCoins starBlind
    let others := otherDealerCoins Q C hStar corruptCoins restCoins
    let sOff : F := ∑ j : Q.erase hStar, (others j).secret
    let rOff : Randomness params := ∑ j : Q.erase hStar, (others j).secretTail
    rw [← uniformOfFintype_bind_equiv (Equiv.addRight (sOff, rOff)).symm]
    refine congrArg (PMF.bind (uniformOfFintype (F × Randomness params))) ?_
    funext total
    apply congrArg PMF.pure
    set sStar : F := total.fst - sOff
    set rStar : Randomness params := total.snd - rOff
    let starCoins : DealerCoins params := ⟨sStar, rStar, starBlind.fst, starBlind.snd⟩
    have hstarEq : eCoins.symm ((Equiv.addRight (sOff, rOff)).symm total, starBlind) =
        starCoins := by
      simp only [eCoins, DealerCoins.equivProd, Equiv.coe_fn_symm_mk, Equiv.addRight_symm,
        Equiv.coe_addRight, ← sub_eq_add_neg, Prod.fst_sub, Prod.snd_sub, sStar, rStar,
        starCoins]
    rw [hstarEq]
    set allCoins : Q → DealerCoins params :=
      mergeDealerCoins Q C corruptCoins (eSplit.symm (starCoins, restCoins))
    have hat : allCoins ⟨hStar, hhStarQ⟩ = starCoins :=
      mergeDealerCoins_at_hStar Q C hhStarQ hhStarC corruptCoins restCoins starCoins
    have hne : ∀ (j : Q) (hj : j.val ≠ hStar),
        allCoins j = others ⟨j.val, Finset.mem_erase.mpr ⟨hj, j.property⟩⟩ :=
      fun j hj => mergeDealerCoins_of_ne Q C hhStarQ hhStarC corruptCoins restCoins starCoins j hj
    have hsumS : ∑ j : Q, (allCoins j).secret = total.fst :=
      sum_coins_proj_eq Q hhStarQ allCoins others starCoins hat hne DealerCoins.secret total.fst rfl
    have hsumR : ∑ j : Q, (allCoins j).secretTail = total.snd :=
      sum_coins_proj_eq Q hhStarQ allCoins others starCoins hat hne DealerCoins.secretTail
        total.snd rfl
    have hpkStar : total.fst • g - ∑ j : Q.erase hStar, (others j).secret • g = sStar • g := by
      rw [← sum_smul, ← sub_smul]
    have hvkStar : (fun p => share params total.snd total.fst p • g -
        ∑ j : Q.erase hStar, share params (others j).secretTail (others j).secret p • g) =
        fun p => share params rStar sStar p • g := by
      funext p
      rw [← sum_smul, ← sub_smul, ← share_sum, ← share_sub_eq]
    have hphase2Star : interpCoeffCommit params L
        (total.fst • g - ∑ j : Q.erase hStar, (others j).secret • g)
        (fun p => share params total.snd total.fst p • g -
          ∑ j : Q.erase hStar, share params (others j).secretTail (others j).secret p • g) =
        fun k => (Fin.cons sStar (fun l => rStar l) : Fin (params.threshold + 1) → F) k • g := by
      funext k
      rw [hpkStar, hvkStar]
      exact interpCoeffCommit_eq_coeff_smul params hL g sStar rStar k
    cases hEq : sdkgStaticOutcome params g h Q C allCoins with
    | mk v hon =>
      have hhon : hon = (dlKeyGenOf params g total.fst total.snd).honestOutputs C := by
        have h' := congrArg JointOutcome.honest hEq
        dsimp only at h'
        rw [← h', sdkgStaticOutcome_honest_eq_dlKeyGenOf, hsumS, hsumR]
      have hv : v = simSDKGView params g h Q hStar L corruptCoins
          ((dlKeyGenOf params g total.fst total.snd).corruptView C) restCoins starBlind := by
        have h' := congrArg JointOutcome.view hEq
        dsimp only at h'
        rw [← h']
        dsimp only [sdkgStaticOutcome, simSDKGView]
        congr 1
        · funext j
          by_cases hj : j.val = hStar
          · have hsub : j = ⟨hStar, hhStarQ⟩ := Subtype.ext hj
            subst hsub
            dsimp only [others] at hphase2Star
            simp only [↓reduceDIte, hat, DealerCoins.broadcast, dlKeyGenOf,
              KeyGenOutput.corruptView, hphase2Star]
            rfl
          · simp only [hj, ↓reduceDIte, hne j hj]
            rfl
        · funext j
          by_cases hj : j.val = hStar
          · have hsub : j = ⟨hStar, hhStarQ⟩ := Subtype.ext hj
            subst hsub
            simp only [↓reduceDIte, hat, DealerCoins.corruptShares, dlKeyGenOf,
              KeyGenOutput.corruptView]
            congr 1
            funext c
            rw [← share_sum, ← share_sub_eq]
          · simp only [hj, ↓reduceDIte, hne j hj]
            rfl
      rw [hhon, hv]
  simp_rw [hshift]
  -- Step 3: pull `total` to the outside to match `idealExecution`.
  have hpull : ∀ restCoins : {j : Party // j ∈ (Q \ C).erase hStar} → DealerCoins params,
      ((uniformOfFintype (F × Randomness params)).bind fun starBlind =>
        (uniformOfFintype (F × Randomness params)).bind fun total =>
          PMF.pure (idealOut total restCoins starBlind)) =
      (uniformOfFintype (F × Randomness params)).bind fun total =>
        (uniformOfFintype (F × Randomness params)).bind fun starBlind =>
          PMF.pure (idealOut total restCoins starBlind) :=
    fun _ => PMF.bind_comm _ _ _
  simp_rw [hpull]
  rw [PMF.bind_comm]
  simp only [idealExecution, dlKeyGen, sdkgStaticSimulator, PMF.map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def, idealOut]

/-- Exact zero DKG advantage for `sdkgStaticRealExec` against every (even computationally
unbounded) distinguisher `dist`. -/
theorem sdkgStatic_dkgAdvantage_eq_zero [Fintype F] (params : Params F Party) (g h : G)
    (Q C : Finset Party) {hStar : Party} (hhStarQ : hStar ∈ Q) (hhStarC : hStar ∉ C)
    {L : Finset Party} (hL : params.threshold ≤ L.card)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params)
    (dist : Distinguisher Party G (Party → G) F (SDKGView params G Q C) C) :
    dkgAdvantage (dlKeyGen params g) (sdkgStaticRealExec params g h Q) C corruptCoins
      (sdkgStaticSimulator params g h Q hStar L corruptCoins) dist = 0 :=
  dkgAdvantage_eq_zero_of_eq
    (sdkgStaticRealExec_eq_idealExecution params g h Q C hhStarQ hhStarC hL corruptCoins) dist

/-- **Perfect DKG security for the static-dealer `Π_sdkg` core**: whenever all parties participate
(`Q = Finset.univ`), every coalition `C` of size at most `params.threshold` leaves at least one
honest dealer (by `params.threshold_lt_card`), so `sdkgStaticRealExec` is `PerfectlySecure`
relative to `dlKeyGen params g`. -/
theorem sdkgStatic_perfectlySecure [Fintype F] (params : Params F Party) (g h : G) :
    PerfectlySecure params.threshold (dlKeyGen params g)
      (sdkgStaticRealExec params g h Finset.univ) := by
  intro C hC corruptCoins
  have hlt : C.card < (Finset.univ : Finset Party).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt hC params.threshold_lt_card
  obtain ⟨hStar, hhStarUniv, hhStarC⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hLle : params.threshold ≤ (Finset.univ : Finset Party).card := by
    rw [Finset.card_univ]
    exact le_of_lt params.threshold_lt_card
  obtain ⟨L, -, hLcard⟩ := Finset.exists_subset_card_eq hLle
  exact ⟨sdkgStaticSimulator params g h Finset.univ hStar L corruptCoins,
    sdkgStatic_dkgAdvantage_eq_zero params g h Finset.univ C hhStarUniv hhStarC
      (le_of_eq hLcard.symm) corruptCoins⟩

end StaticSimulation

/-! ### Malicious-Dealer Negative Witnesses -/

section NegativeWitnesses

variable [AddCommGroup G] [Module F G]

/-- Tamper with a dealer's broadcast by adding `shift : G` to its Phase-2 constant commitment
`phase2 0`, leaving `phase1` and all higher-degree Phase-2 commitments untouched. -/
@[expose] def tamperPhase2Zero {params : Params F Party} (b : DealerBroadcast params G)
    (shift : G) : DealerBroadcast params G where
  phase1 := b.phase1
  phase2 k := if k = 0 then b.phase2 0 + shift else b.phase2 k

/-- Tampering only with `phase2 0` leaves the Phase-1 Pedersen check completely intact. -/
theorem tamperPhase2Zero_phase1Holds (params : Params F Party) (g h : G)
    (coins : DealerCoins params) (shift : G) (i : Party) :
    (tamperPhase2Zero (coins.broadcast params g h) shift).phase1Holds params g h i
      (share params coins.secretTail coins.secret i)
      (share params coins.blindTail coins.blind i) :=
  coins.phase1Holds params g h i

private theorem sum_pow_smul_tamperPhase2Zero (params : Params F Party)
    (b : DealerBroadcast params G) (shift : G) (i : Party) :
    ∑ k : Fin (params.threshold + 1),
        (params.point i ^ k.val) • (tamperPhase2Zero b shift).phase2 k =
      (∑ k : Fin (params.threshold + 1), (params.point i ^ k.val) • b.phase2 k) + shift := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [tamperPhase2Zero, ↓reduceIte, Fin.val_zero, pow_zero, one_smul, Fin.succ_ne_zero]
  abel

private theorem ne_zero_of_eq_add {x y : G} (hy : y ≠ 0) (heq : x = x + y) : False := by
  apply hy
  have hsub := congrArg (fun z => z - x) heq
  simp only [sub_self, add_sub_cancel_left] at hsub
  exact hsub.symm

/-- **Detection of an inconsistent Phase-2 commitment**: for any nonzero `shift ≠ 0` (in particular
`shift = δ • g` with `δ ≠ 0` and `g ≠ 0`), `tamperPhase2Zero` breaks `phase2Holds` at *every*
party `i`. -/
theorem tamperPhase2Zero_not_phase2Holds (params : Params F Party) (g h : G)
    (coins : DealerCoins params) {shift : G} (hshift : shift ≠ 0) (i : Party) :
    ¬ (tamperPhase2Zero (coins.broadcast params g h) shift).phase2Holds params g i
      (share params coins.secretTail coins.secret i) := by
  intro hchk
  rw [DealerBroadcast.phase2Holds, sum_pow_smul_tamperPhase2Zero] at hchk
  have hhon : share params coins.secretTail coins.secret i • g =
      ∑ k : Fin (params.threshold + 1),
        (params.point i ^ k.val) • (coins.broadcast params g h).phase2 k :=
    coins.phase2Holds params g h i
  rw [← hhon] at hchk
  exact ne_zero_of_eq_add hshift hchk

/-- Distinguisher returning `true` iff honest party `i`'s output satisfies `sk • g = vk i`. -/
@[expose] noncomputable def keyConsistencyDistinguisher [DecidableEq G] {View : Type*}
    {C : Finset Party} (g : G) (i : {p : Party // p ∉ C}) :
    Distinguisher Party G (Party → G) F View C :=
  fun outcome => PMF.pure (decide ((outcome.honest i).sk • g = (outcome.honest i).vk i.val))

private theorem idealGame_keyConsistency_eq_pure_true [Fintype F] [DecidableEq G]
    {View : Type*} (params : Params F Party) (g : G) {C : Finset Party}
    (sim : Simulator Party G (Party → G) F View C) (i : {p : Party // p ∉ C}) :
    idealGame (dlKeyGen params g) C sim (keyConsistencyDistinguisher g i) = PMF.pure true := by
  simp only [idealGame, idealExecution, dlKeyGen, dlKeyGenOf, KeyGenOutput.honestOutputs,
    keyConsistencyDistinguisher, PMF.bind_bind, PMF.bind_map, Function.comp_def, decide_true,
    PMF.bind_const]

/-- Unchecked variant of `sdkgStaticRealExec` that omits the Phase-2 verification check: a single
corrupt dealer `jStar` shifts its broadcast `phase2 0` by `shift` whenever `jStar ∈ C`. All honest
parties still receive the exact same broadcast `(pk, vk)`. -/
noncomputable def uncheckedTamperRealExec [Fintype F] [DecidableEq Party]
    (params : Params F Party) (g h : G) (Q : Finset Party) (jStar : Party) (shift : G) :
    RealExecution Party G (Party → G) F
      (fun C => {j : Party // j ∈ Q ∩ C} → DealerCoins params)
      (fun C => SDKGView params G Q C) :=
  fun C corruptCoins =>
    (uniformOfFintype ({j : Party // j ∈ Q \ C} → DealerCoins params)).map fun honestCoins =>
      let allCoins := mergeDealerCoins Q C corruptCoins honestCoins
      let bOf : Q → DealerBroadcast params G := fun j =>
        if j.val = jStar ∧ jStar ∈ C then
          tamperPhase2Zero ((allCoins j).broadcast params g h) shift
        else
          (allCoins j).broadcast params g h
      { view :=
          { broadcast := bOf
            corruptShares := fun j => (allCoins j).corruptShares params C }
        honest := fun i =>
          { pk := ∑ j : Q, (bOf j).phase2 0
            vk := fun p => ∑ j : Q, ∑ k : Fin (params.threshold + 1),
              (params.point p ^ k.val) • (bOf j).phase2 k
            sk := ∑ j : Q, share params (allCoins j).secretTail (allCoins j).secret i.val } }

/-- **Negative witness (advantage `1` against every simulator)**: when a corrupt dealer
`jStar ∈ Q ∩ C` broadcasts `tamperPhase2Zero` with `shift ≠ 0` and Phase-2 checks are omitted,
`keyConsistencyDistinguisher g i` distinguishes the real execution from *every* simulator with
exact advantage `1`. -/
theorem uncheckedTamper_dkgAdvantage_eq_one [Fintype F] [DecidableEq Party] [DecidableEq G]
    (params : Params F Party) (g h : G) (Q C : Finset Party) {jStar : Party}
    (hjStarQ : jStar ∈ Q) (hjStarC : jStar ∈ C) {shift : G} (hshift : shift ≠ 0)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params)
    (sim : Simulator Party G (Party → G) F (SDKGView params G Q C) C)
    (i : {p : Party // p ∉ C}) :
    dkgAdvantage (dlKeyGen params g) (uncheckedTamperRealExec params g h Q jStar shift)
      C corruptCoins sim (keyConsistencyDistinguisher g i) = 1 := by
  have hreal : realGame (uncheckedTamperRealExec params g h Q jStar shift) C corruptCoins
      (keyConsistencyDistinguisher g i) = PMF.pure false := by
    simp only [realGame, uncheckedTamperRealExec, keyConsistencyDistinguisher,
      PMF.bind_map, Function.comp_def]
    have hfalse : ∀ honestCoins : {j : Party // j ∈ Q \ C} → DealerCoins params,
        decide
          ((∑ j : Q, share params (mergeDealerCoins Q C corruptCoins honestCoins j).secretTail
              (mergeDealerCoins Q C corruptCoins honestCoins j).secret i.val) • g =
            ∑ j : Q, ∑ k : Fin (params.threshold + 1),
              (params.point i.val ^ k.val) •
                (if j.val = jStar ∧ jStar ∈ C then
                  tamperPhase2Zero
                    ((mergeDealerCoins Q C corruptCoins honestCoins j).broadcast params g h) shift
                else
                  (mergeDealerCoins Q C corruptCoins honestCoins j).broadcast params g h).phase2 k)
          = false := by
      intro honestCoins
      let allCoins := mergeDealerCoins Q C corruptCoins honestCoins
      rw [decide_eq_false_iff_not]
      intro heq
      have hterm : ∀ j : Q,
          (∑ k : Fin (params.threshold + 1),
            (params.point i.val ^ k.val) •
              (if j.val = jStar ∧ jStar ∈ C then
                tamperPhase2Zero ((allCoins j).broadcast params g h) shift
              else
                (allCoins j).broadcast params g h).phase2 k) =
            share params (allCoins j).secretTail (allCoins j).secret i.val • g +
              if j = ⟨jStar, hjStarQ⟩ then shift else 0 := by
        intro j
        by_cases hj : j = ⟨jStar, hjStarQ⟩
        · simp only [hj, hjStarC, and_self, ↓reduceIte, sum_pow_smul_tamperPhase2Zero]
          rw [((allCoins ⟨jStar, hjStarQ⟩).phase2Holds params g h i.val).symm]
        · have hv : j.val ≠ jStar := fun h' => hj (Subtype.ext h')
          simp only [hv, false_and, ↓reduceIte, hj, add_zero]
          exact ((allCoins j).phase2Holds params g h i.val).symm
      dsimp only [allCoins] at hterm
      simp_rw [hterm] at heq
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (⟨jStar, hjStarQ⟩ : Q),
        sum_smul] at heq
      simp only [Finset.mem_univ, ↓reduceIte] at heq
      exact ne_zero_of_eq_add hshift heq
    simp_rw [hfalse]
    exact PMF.bind_const _ _
  rw [dkgAdvantage, hreal, idealGame_keyConsistency_eq_pure_true, Game.advantage_pure_false_left]
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- Explicit refutation of `PerfectlySecure` when Phase-2 verification is omitted and a corrupt
dealer `jStar ∈ Q` shifts `phase2 0` by `shift ≠ 0`. -/
theorem not_perfectlySecure_uncheckedTamper [Fintype F] [DecidableEq Party]
    (params : Params F Party) (g h : G) (Q : Finset Party) {jStar iStar : Party}
    (hjStarQ : jStar ∈ Q) (hne : iStar ≠ jStar) (ht : 1 ≤ params.threshold)
    {shift : G} (hshift : shift ≠ 0) :
    ¬ PerfectlySecure params.threshold (dlKeyGen params g)
        (uncheckedTamperRealExec params g h Q jStar shift) := by
  classical
  intro hsec
  have hcard : ({jStar} : Finset Party).card ≤ params.threshold := by
    simpa using ht
  let adv : {j : Party // j ∈ Q ∩ {jStar}} → DealerCoins params := fun _ => ⟨0, 0, 0, 0⟩
  rcases hsec {jStar} hcard adv with ⟨sim, hzero⟩
  have hiNotMem : iStar ∉ ({jStar} : Finset Party) := by
    simpa [Finset.mem_singleton] using hne
  have h1 := uncheckedTamper_dkgAdvantage_eq_one params g h Q {jStar} hjStarQ
    (Finset.mem_singleton_self jStar) hshift adv sim ⟨iStar, hiNotMem⟩
  have h0 := hzero (keyConsistencyDistinguisher g ⟨iStar, hiNotMem⟩)
  rw [h0] at h1
  exact zero_ne_one h1

/-- Non-broadcast variant of `sdkgStaticRealExec` where a corrupt dealer `jStar ∈ C` equivocates by
adding `shift` to the `pk` seen by `i₂` while leaving `i₁`'s view untouched. -/
noncomputable def equivocatingRealExec [Fintype F] [DecidableEq Party]
    (params : Params F Party) (g h : G) (Q : Finset Party) (jStar i₂ : Party) (shift : G) :
    RealExecution Party G (Party → G) F
      (fun C => {j : Party // j ∈ Q ∩ C} → DealerCoins params)
      (fun C => SDKGView params G Q C) :=
  fun C corruptCoins =>
    (sdkgStaticRealExec params g h Q C corruptCoins).map fun outcome =>
      { view := outcome.view
        honest := fun i =>
          let base := outcome.honest i
          if i.val = i₂ ∧ jStar ∈ C then
            ⟨base.pk + shift, base.vk, base.sk⟩
          else
            base }

/-- **Negative witness (equivocation breaks agreement with advantage `1`)**: when `jStar ∈ C`
sends inconsistent `pk` values differing by `shift ≠ 0` to distinct honest parties `i₁ ≠ i₂`,
`disagreementDistinguisher i₁ i₂` achieves advantage `1` against every simulator (showing
`succProbability_disagreement_eq_dkgAdvantage` is tight). -/
theorem equivocating_dkgAdvantage_eq_one [Fintype F] [DecidableEq Party] [DecidableEq G]
    (params : Params F Party) (g h : G) (Q C : Finset Party) {jStar : Party}
    (hjStarC : jStar ∈ C) {i₁ i₂ : {p : Party // p ∉ C}} (hne : i₁.val ≠ i₂.val)
    {shift : G} (hshift : shift ≠ 0)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params)
    (sim : Simulator Party G (Party → G) F (SDKGView params G Q C) C) :
    dkgAdvantage (dlKeyGen params g) (equivocatingRealExec params g h Q jStar i₂.val shift)
      C corruptCoins sim (disagreementDistinguisher i₁ i₂) = 1 := by
  rw [← succProbability_disagreement_eq_dkgAdvantage]
  have hreal : realGame (equivocatingRealExec params g h Q jStar i₂.val shift) C corruptCoins
      (disagreementDistinguisher i₁ i₂) = PMF.pure true := by
    simp only [realGame, equivocatingRealExec, sdkgStaticRealExec, disagreementDistinguisher,
      sdkgStaticOutcome, PMF.bind_map, Function.comp_def, hne, hjStarC, false_and, and_self,
      ↓reduceIte]
    have htrue : ∀ honestCoins : {j : Party // j ∈ Q \ C} → DealerCoins params,
        let allCoins := mergeDealerCoins Q C corruptCoins honestCoins
        decide
          ((∑ j : Q, ((allCoins j).broadcast params g h).phase2 0) ≠
            (∑ j : Q, ((allCoins j).broadcast params g h).phase2 0) + shift ∨
            (fun p => ∑ j : Q, ∑ k : Fin (params.threshold + 1),
              (params.point p ^ k.val) • ((allCoins j).broadcast params g h).phase2 k) ≠
            (fun p => ∑ j : Q, ∑ k : Fin (params.threshold + 1),
              (params.point p ^ k.val) • ((allCoins j).broadcast params g h).phase2 k))
          = true := by
      intro honestCoins
      rw [decide_eq_true_iff]
      left
      exact ne_zero_of_eq_add hshift
    simp_rw [htrue]
    exact PMF.bind_const _ _
  rw [hreal]
  simp [Game.succProbability]

/-- Explicit refutation of `PerfectlySecure` under corrupt-dealer equivocation across two distinct
honest parties `i₁ ≠ i₂`. -/
theorem not_perfectlySecure_equivocating [Fintype F] [DecidableEq Party]
    (params : Params F Party) (g h : G) (Q : Finset Party) {jStar i₁ i₂ : Party}
    (h1 : i₁ ≠ jStar) (h2 : i₂ ≠ jStar) (h12 : i₁ ≠ i₂) (ht : 1 ≤ params.threshold)
    {shift : G} (hshift : shift ≠ 0) :
    ¬ PerfectlySecure params.threshold (dlKeyGen params g)
        (equivocatingRealExec params g h Q jStar i₂ shift) := by
  classical
  intro hsec
  have hcard : ({jStar} : Finset Party).card ≤ params.threshold := by
    simpa using ht
  let adv : {j : Party // j ∈ Q ∩ {jStar}} → DealerCoins params := fun _ => ⟨0, 0, 0, 0⟩
  rcases hsec {jStar} hcard adv with ⟨sim, hzero⟩
  have hi₁ : i₁ ∉ ({jStar} : Finset Party) := by simpa [Finset.mem_singleton] using h1
  have hi₂ : i₂ ∉ ({jStar} : Finset Party) := by simpa [Finset.mem_singleton] using h2
  have hone := equivocating_dkgAdvantage_eq_one params g h Q {jStar}
    (Finset.mem_singleton_self jStar) (i₁ := ⟨i₁, hi₁⟩) (i₂ := ⟨i₂, hi₂⟩) h12 hshift adv sim
  have h0 := hzero (disagreementDistinguisher ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩)
  rw [h0] at hone
  exact zero_ne_one hone

end NegativeWitnesses

end SDKG

end Cslib.Crypto.Protocols.Threshold.DKG
