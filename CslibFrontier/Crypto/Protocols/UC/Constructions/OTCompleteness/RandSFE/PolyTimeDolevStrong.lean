/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.OfDolevStrong
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.RealizePPT

/-!
# Randomized Polynomial-Time SFE over Threshold Dolev–Strong

Original library step toward `#1212`, `#5285`, and `#10521` (not a registered textbook endpoint;
neither unrestricted `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor an OT-only
realization, nor interactive Turing machine UC [Canetti2020] is claimed; `#1212`, `#5285`, `#5293`,
and `#10521` remain open).

This module removes the Boolean circuit family from both broadcast-free `n`-party randomized SFE
constructions in `OfDolevStrong.lean`, lifting them directly to arbitrary randomized
polynomial-time multiparty functions `fsfeRandPolyTime n wIn wRand wOut F`. The function
`F : ℕ × List Bool → List Bool` (with unary-computable input, random-tape, and output widths) is
compiled once via `exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime` before selecting the control
port, adversary, corruption set, environment, or auxiliary-input sampler, and all execution-cut
transports reuse `witness_fsfeRandCircuitFamily_fsfeRandPolyTime` without modifying either
simulator.

1. **Threshold Dolev–Strong hybrid
   (`exists_randSFEOfDolevStrong_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le`).**
   Composes `randSFEProtocolOfDolevStrong` (no `fMultiBCWord` or shared broadcast transcript; local
   ideal `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord` remain)
   with `fsfeRandPolyTime`, yielding strict PPT, the call-independent threshold advantage bound
   (exact for `Cset = ∅ ∨ Cset = Finset.univ`, hence `n ≤ 1`), a direct `dummyAdversary` witness
   into `Computational.Profile.execCut`, both uncapped and `Computational.Profile.execCut`
   `Computational.EmulatesOn` and `Computational.RuntimeBudget`-indexed
   `Computational.ConcreteWitness` results (error `authGMWWordErr`), and closed strict-PPT
   untruncated real and ideal execution laws.
2. **Commitment-free threshold Dolev–Strong and bit-OT hybrid
   (`exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le`).**
   Composes `randSFEProtocolOfDolevStrongBitOT` (two separate local instances of
   `DolevStrong.fMultiSyncSigWord` and local bidirectional `fot Bool`; no `fMultiBCWord`, shared
   broadcast transcript, `fMultiHComWord`, `fHComMulWord`, `fHComAndWord`, `fHCom2Word`, or
   `fMulOTWord` remains) with `fsfeRandPolyTime`, yielding strict PPT, negligible
   external-call-indexed error `randSFEOfDolevStrongBitOTErr`, a direct `dummyAdversary` witness
   into `Computational.Profile.execCut`, both uncapped and `Computational.Profile.execCut`
   `Computational.EmulatesOn`, the designated execution-cut `Computational.Witness`, the
   call-indexed `Computational.ConcreteWitness` (into the uncapped
   `maliciousGMWCircuitFamilyCallTarget`), and closed strict-PPT untruncated real and ideal
   execution laws.
3. **Zero-tape deterministic specialization.**
   `witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero` transports
   `Computational.Profile.execCut` from `fsfeRandPolyTime` to deterministic `fsfePolyTime` whenever
   `∀ κ, wRand κ = 0`, and `exists_randSFEOfDolevStrong_emulatesOn_fsfePolyTime_of_wRand_eq_zero`
   and `exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfePolyTime_of_wRand_eq_zero` apply it to both
   protocols.

## Model boundary

All conclusions inherit the model boundary of `OfDolevStrong.lean` and
`PolyTime.lean`:

* **Fixed `(n, t)`, uniform-tape one-shot functions, and constants (`#1212`, `#5285`).** `n ≥ 1`
  (`[NeZero n]`) and `t` are fixed constants, not functions of `κ`, and `F` is evaluated once on
  `(κ, x₀ ‖ ⋯ ‖ xₙ₋₁ ‖ r)` with an exact uniform `wRand κ`-bit tape. Implicit strict-PPT constants
  can be exponential in `n * (t + 2)` via `DolevStrong.dsGrowthConst`.
* **Synchronous barriers and local hybrids (`#1212`).** Neither `fMultiBCWord` nor any shared
  broadcast transcript remains, but monolithic synchronous `AuthGMWNetQ.finalizeWire` and
  `Finset.Nonempty`-gated synchronous `AuthGMWNetQ.abort` remain (plus slot-`1`
  `MultiHComNetQ.abort` in the bit-OT variant). All remaining ideal subroutines are local, and
  point-to-point channels in the bit-OT subprotocols are modeled inline.
* **Threshold, adversaries, and environments (`#5293`, `#10521`).** Emulation, concrete witnesses,
  and the `dummyAdversary` witnesses require `Cset.card ≤ t ∨ Cset = Finset.univ` (at `t = n - 1`,
  `DolevStrong.card_le_pred_or_eq_univ` covers all subsets) and `SteadyAdversaryAdmissible`
  adversaries. Execution-cut profiles require `HasPolyRequestCost` over all reply sequences. On the
  bit-OT variant, uncapped profiles require a polynomial external-call bound unless `Cset` is
  downward closed, and the call-indexed concrete witness targets the uncapped
  `maliciousGMWCircuitFamilyCallTarget`. Both closed untruncated strict-PPT output laws drop
  steadiness, the corruption threshold, and any separate call bound.
* **UC model.** Static corruption, one session, pull-based binary word ports, and zero computational
  hardness assumptions; `Computational.Close` quantifies over uniform strict-PPT samplers rather
  than non-uniform advice.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero`: simulator-preserving
  `Computational.Profile.execCut` transport from `fsfeRandPolyTime` to `fsfePolyTime` when
  `∀ κ, wRand κ = 0`.
* `exists_randSFEOfDolevStrong_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le`:
  threshold Dolev–Strong realization of `fsfeRandPolyTime`.
* `exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le`:
  commitment-free threshold Dolev–Strong and bit-OT realization of `fsfeRandPolyTime`.
* `exists_randSFEOfDolevStrong_emulatesOn_fsfePolyTime_of_wRand_eq_zero`,
  `exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfePolyTime_of_wRand_eq_zero`: zero-tape
  deterministic `fsfePolyTime` specializations.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1–6.3: UC
  emulation and composition context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640), Section 7.5.2.4 (Eq. 7.48, p. 707), and
  Sections 7.5.3–7.5.4: coin shares and malicious multi-party security background.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3:
  the ideal functionality with abort adapted by `fsfeRandPolyTime`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### Zero-tape transport and shared dummy-witness lift -/

/-- Exact simulator-preserving `Computational.Profile.execCut` transport from `fsfeRandPolyTime` to
deterministic `fsfePolyTime` whenever `wRand κ = 0` for every security parameter `κ`. Reachable
reply caps transfer via `RepliesFitOn.of_eval_run_eq` using
`eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero`. -/
theorem witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero
    {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
    (hwRand : ∀ κ, wRand κ = 0) {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    (hS : S.IsPPT (sfeFamilyIdealNetPort n) ctl) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
        (fsfeRandPolyTime n wIn wRand wOut F).toProtocol)
      (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
        (fsfePolyTime n wIn wOut F).toProtocol)
      (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      (fsfePolyTime n wIn wOut F).toProtocol S S where
  eligible := ⟨hS, trivial⟩
  carry Cset Z hZ := by
    obtain ⟨hZ, hA, cap, hcap, hfit⟩ := hZ
    refine ⟨hZ, hA, cap, hcap, fun e σ oracle t s hs => ?_⟩
    apply RepliesFitOn.of_eval_run_eq (M₂ := corruptRouter Cset
      ((fsfeRandPolyTime n wIn wRand wOut F).toProtocol e.secParam Cset)) _ hs (hfit e σ oracle t)
    intro p
    simpa only [exec_dummyAdversary] using
      (eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero F (hwRand e.secParam)
        (dummyAdversary n _ _) Cset (fun _ _ => p) []).symm
  close Cset Z _ := Computational.Close.of_eval_eq fun κ =>
    eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero F (hwRand κ) S Cset Z

private theorem liftExecCap {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
    {F : ℕ × List Bool → List Bool} {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR} {Cset : Finset (Fin n)}
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (h : Computational.ExecCap (sfeFamilyPartyPort n) (sfeBackPort n) ctl
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol S Cset Z) :
    Computational.ExecCap (sfeFamilyPartyPort n) (sfeBackPort n) ctl
      (fsfeRandPolyTime n wIn wRand wOut F).toProtocol S Cset Z := by
  obtain ⟨hA, cap, hcap, hfit⟩ := h
  refine ⟨hA, cap, hcap, fun e σ oracle t s hs => ?_⟩
  apply RepliesFitOn.of_eval_run_eq (M₂ := corruptRouter Cset
    ((fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol e.secParam Cset)) _ hs
    (hfit e σ oracle t)
  intro p
  simpa only [exec_dummyAdversary] using
    (eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime e.secParam (hC e.secParam)
      (dummyAdversary n _ _) Cset (fun _ _ => p) []).symm

private theorem liftEmulatesOnZero {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
    {F : ℕ × List Bool → List Bool} (hwRand : ∀ κ, wRand κ = 0)
    {NetQ NetR AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {src : Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      NetQ NetR AdvQ AdvR}
    {srcCut : Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      NetQ NetR AdvQ AdvR}
    {π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NetQ NetR}
    (huncap : Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π
      (fsfeRandPolyTime n wIn wRand wOut F).toProtocol)
    (hcut : Computational.EmulatesOn (sfeFamilyPartyPort n) ctl srcCut
      (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
        (fsfeRandPolyTime n wIn wRand wOut F).toProtocol) π
      (fsfeRandPolyTime n wIn wRand wOut F).toProtocol) :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π (fsfePolyTime n wIn wOut F).toProtocol ∧
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl srcCut
      (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
        (fsfePolyTime n wIn wOut F).toProtocol) π (fsfePolyTime n wIn wOut F).toProtocol :=
  ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) fun S Cset Z κ z =>
      eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero (wIn := wIn) (wOut := wOut)
        F (hwRand κ) S Cset Z z).mp huncap,
    hcut.trans fun _ hS => ⟨_, witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero hwRand hS.1⟩⟩

private theorem liftDummyWitness {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
    {F : ℕ × List Bool → List Bool} {NetQ NetR : Type}
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (hwOut : PolynomiallyBounded wOut)
    {net : WordPort (RoutedNetQ n (SFEInput (List Bool)) NetQ)
      (RoutedNetR (SFEOutput (List Bool)) NetR)}
    {src : Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool)) NetQ NetR
      (RoutedNetQ n (SFEInput (List Bool)) NetQ) (RoutedNetR (SFEOutput (List Bool)) NetR)}
    {π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NetQ NetR}
    {D : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n)
      (RoutedNetQ n (SFEInput (List Bool)) NetQ) (RoutedNetR (SFEOutput (List Bool)) NetR)}
    (hD : D.IsPPT (sfeFamilyIdealNetPort n) net)
    (hcost : ∀ Cset Z, src.Tests (sfeFamilyPartyPort n) net (dummyAdversary n _ _) Cset Z →
      HasPolyRequestCost (sfeFamilyPartyPort n) net Z)
    (hclose : ∀ Cset Z, src.Tests (sfeFamilyPartyPort n) net (dummyAdversary n _ _) Cset Z →
      Computational.Close (exec π (dummyAdversary n _ _) Cset Z)
        (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
          (compSim D (dummyAdversary n _ _)) Cset Z)) :
    Computational.Witness (sfeFamilyPartyPort n) net src
      (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net
        (fsfeRandPolyTime n wIn wRand wOut F).toProtocol)
      π (fsfeRandPolyTime n wIn wRand wOut F).toProtocol (dummyAdversary n _ _) D := by
  refine Computational.Witness.trans ?_
    (witness_fsfeRandCircuitFamily_fsfeRandPolyTime (ctl := net) hC ⟨hD, trivial⟩)
  exact ⟨⟨hD, trivial⟩,
    fun Cset Z hZ => ⟨hZ.1, execCap_fsfeRandCircuitFamily_of_cost C hwOut hD Cset
      (hcost Cset Z hZ)⟩,
    fun Cset Z hZ => (hclose Cset Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
      rw [exec_compSim, absorbAdversary_dummy])⟩

/-! ### Part 1: Randomized polynomial-time SFE over threshold Dolev–Strong -/

section Protocols

variable {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}

/-- **Threshold Dolev–Strong `n`-party step toward `#1212`, `#5285`, and `#10521`** under the
module's model boundary (synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated
`AuthGMWNetQ.abort` barriers retained; no `fMultiBCWord` or shared broadcast transcript; local ideal
`DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord` subroutines; fixed
`n ≥ 1` and `t`, constants exponential in `n * (t + 2)`; static corruption
`Cset.card ≤ t ∨ Cset = Finset.univ` and `SteadyAdversaryAdmissible` adversaries `#5293` for
emulation and concrete witnesses, plus `HasPolyRequestCost` `#10521` for
`Computational.Profile.execCut`; neither `Computational.Realizes`, `Computational.BoundedEmulation`,
nor ITM UC [Canetti2020]).

Compiles `F` once to a uniform circuit family `C` such that `randSFEProtocolOfDolevStrong` is
uniform strict PPT, satisfies the call-independent threshold advantage bound (exact for
`Cset = ∅ ∨ Cset = Finset.univ`, hence `n ≤ 1`), admits a direct `dummyAdversary` witness into
`Computational.Profile.execCut` of `fsfeRandPolyTime`, emulates `fsfeRandPolyTime` concretely
(`Computational.RuntimeBudget`, error `authGMWWordErr`) and asymptotically in both uncapped and
`Computational.Profile.execCut` profiles, and has closed strict-PPT untruncated real and ideal
execution laws for every corruption set (dropping steadiness and the threshold). -/
theorem exists_randSFEOfDolevStrong_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
    (n t : ℕ) [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfDolevStrong n t wIn wRand wOut C
      let D := randSFESimOfDolevStrong n t wIn wRand wOut C
      let ideal := (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      let net := randSFEOfDolevStrongRealNetPort n
      let cap := gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n) (randSFEOfDolevStrongNetPort n) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfDolevStrongNetQ n) (RandSFEOfDolevStrongNetR n) AdvQ AdvR)
        {Cset : Finset (Fin n)}, Cset.card ≤ t ∨ Cset = Finset.univ →
        ∀ (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
          (κ : ℕ) (z : List Bool),
          advantage π ideal A (compSim D A) Cset Z κ z ≤
            (cap κ : ℝ≥0) * ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) *
              (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      Computational.Witness (sfeFamilyPartyPort n) net
        (randSFEOfDolevStrongExecCutThresholdSource n t net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src₀ := randSFEOfDolevStrongThresholdSource n t ctl
        let src := randSFEOfDolevStrongExecCutThresholdSource n t ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          src₀ (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src tgt π ideal ∧
        (∀ A, src₀.Eligible ctl A →
          Computational.ConcreteWitness
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl src₀ (fun _ => 0))
            (maliciousGMWCircuitFamilyRuntimeTarget n ctl)
            π ideal A (compSim D A) (fun _ b => b) (fun κ _ => authGMWWordErr n cap κ)) ∧
        (∀ A, src.Eligible ctl A →
          Computational.ConcreteWitness
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl src (fun _ => 0))
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl tgt (fun _ => 0))
            π ideal A (compSim D A) (fun _ b => b) (fun κ _ => authGMWWordErr n cap κ)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime n hwIn hwRand hwOut hF
  have hD := randSFESimOfDolevStrong_isPPT (t := t) C hwIn hwRand hcode
  have hcap := polynomiallyBounded_randSFECap C hwIn hwRand hcode
  have hd := (randSFEOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
    (t := t) C hwIn hwRand hcode
    (randSFEOfDolevStrongThresholdSource_eligible_dummy n t)).toWitness_runtime (.const 0)
    fun _ _ => negligible_authGMWWordErr n hcap
  refine ⟨C, hcode, hC, randSFEProtocolOfDolevStrong_isPPT (t := t) C hwIn hwRand hcode,
    fun A _ hCset Z κ z => ?_,
    liftDummyWitness hC hwOut.polynomiallyBounded hD (fun _ _ hZ => hZ.2.2) hd.close,
    fun ctl => ?_⟩
  · simpa only [advantage, hexec] using
      advantage_randSFEOfDolevStrong_compSim_le n t wIn wRand wOut C A hCset Z κ z
  · refine ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp
        (randSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le (t := t) C hwIn hwRand hcode),
      (randSFEOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le
        (t := t) C hwIn hwRand hcode).trans
        (fun _ hS => ⟨_, witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC hS⟩),
      fun A hA => ?_, fun A hA => ?_, fun A hA hcostA Cset Z hZ hcostZ =>
        ⟨isPPT_real_exec_randSFEOfDolevStrong_of_cost (t := t) C hwIn hwRand hcode
            hA hcostA Cset hZ hcostZ,
          (isPPT_ideal_exec_randSFEOfDolevStrong_of_cost (t := t) C hwIn hwRand hcode
            hA hcostA Cset hZ hcostZ).congr (hexec _ Cset Z)⟩⟩
    · have cw := randSFEOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le
        (t := t) C hwIn hwRand hcode hA
      exact ⟨cw.eligible, cw.carry, fun κ b Cset Z draw h => by
        simpa only [Computational.sampled, hexec] using cw.bound κ b Cset Z draw h⟩
    · have cw := randSFEOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
        (t := t) C hwIn hwRand hcode hA
      exact ⟨cw.eligible, fun κ b Cset Z draw h =>
        let hc := cw.carry κ b Cset Z draw h
        ⟨liftExecCap hC hc.1, hc.2⟩,
        fun κ b Cset Z draw h => by
          simpa only [Computational.sampled, hexec] using cw.bound κ b Cset Z draw h⟩

/-- Zero-tape deterministic specialization of
`exists_randSFEOfDolevStrong_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le`: whenever
`∀ κ, wRand κ = 0`, `randSFEProtocolOfDolevStrong` realizes deterministic `fsfePolyTime` in both
uncapped and `Computational.Profile.execCut` profiles (same model boundary). -/
theorem exists_randSFEOfDolevStrong_emulatesOn_fsfePolyTime_of_wRand_eq_zero
    (n t : ℕ) [NeZero n] (hwRand : ∀ κ, wRand κ = 0)
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfDolevStrong n t wIn wRand wOut C
      let ideal := (fsfePolyTime n wIn wOut F).toProtocol
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (randSFEOfDolevStrongThresholdSource n t ctl)
          (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (randSFEOfDolevStrongExecCutThresholdSource n t ctl)
          (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal)
          π ideal := by
  have hwR : ComputableInPolyTime wRand encUnary encUnary :=
    (ComputableInPolyTime.const 0).of_enc_eq fun κ => by rw [hwRand κ]
  obtain ⟨C, hcode, hC, -, -, -, hall⟩ :=
    exists_randSFEOfDolevStrong_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
      n t hwIn hwR hwOut hF
  exact ⟨C, hcode, hC, fun ctl => liftEmulatesOnZero hwRand (hall ctl).1 (hall ctl).2.1⟩

/-! ### Part 2: Commitment-free randomized polynomial-time SFE over Dolev–Strong and bit OT -/

/-- **Commitment-free threshold Dolev–Strong and bit-OT `n`-party step toward `#1212`, `#5285`,
and `#10521`** under the module's model boundary (synchronous `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort` barriers retained; two separate local ideal
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` with inline
authenticated channels; no `fMultiBCWord`, shared broadcast transcript, `fMultiHComWord`,
`fHComMulWord`, `fHComAndWord`, `fHCom2Word`, or `fMulOTWord`; fixed `n ≥ 1` and `t`, constants
exponential in `n * (t + 2)`; static corruption `Cset.card ≤ t ∨ Cset = Finset.univ` and
`SteadyAdversaryAdmissible` adversaries `#5293`, external-call bounds when `Cset` is not downward
closed in the uncapped profiles, and `HasPolyRequestCost` `#10521` with no separate call-bound
clause for `Computational.Profile.execCut`; neither `Computational.Realizes`,
`Computational.BoundedEmulation`, an OT-only realization, nor ITM UC [Canetti2020]).

Compiles `F` once to a uniform circuit family `C` such that `randSFEProtocolOfDolevStrongBitOT` is
uniform strict PPT, has negligible error `randSFEOfDolevStrongBitOTErr` at every polynomially
bounded call schedule, admits a direct `dummyAdversary` witness into
`Computational.Profile.execCut` of `fsfeRandPolyTime`, emulates `fsfeRandPolyTime` in both uncapped
and `Computational.Profile.execCut` profiles, pairs every eligible adversary with the designated
execution-cut `Computational.Witness` and call-indexed `Computational.ConcreteWitness` (targeting
the uncapped `maliciousGMWCircuitFamilyCallTarget`), and has closed strict-PPT untruncated real and
ideal execution laws for every corruption set (dropping steadiness, the threshold, and any call
bound). -/
theorem exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
    (n t : ℕ) [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C
      let D := randSFESimOfDolevStrongBitOT n t wIn wRand wOut C
      let ideal := (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      let net := randSFEOfDolevStrongBitOTRealNetPort n
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n) (randSFEOfDolevStrongBitOTNetPort n) ∧
      (∀ q, PolynomiallyBounded q →
        Negligible fun κ => randSFEOfDolevStrongBitOTErr n wIn wRand wOut C κ (q κ)) ∧
      Computational.Witness (sfeFamilyPartyPort n) net
        (randSFEOfDolevStrongBitOTExecCutThresholdSource n t net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src₀ := randSFEOfDolevStrongBitOTThresholdSource n t ctl
        let src := randSFEOfDolevStrongBitOTExecCutThresholdSource n t ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          src₀ (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src tgt π ideal ∧
        (∀ A, src₀.Eligible ctl A →
          Computational.ConcreteWitness
            (randSFEOfDolevStrongBitOTThresholdCallSource n t ctl)
            (maliciousGMWCircuitFamilyCallTarget n ctl)
            π ideal A (compSim D A) (fun _ q => q)
            (randSFEOfDolevStrongBitOTErr n wIn wRand wOut C)) ∧
        (∀ A, src.Eligible ctl A →
          Computational.Witness (sfeFamilyPartyPort n) ctl src tgt π ideal A (compSim D A)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime n hwIn hwRand hwOut hF
  have hcap := polynomiallyBounded_randSFECap C hwIn hwRand hcode
  have hD := randSFESimOfDolevStrongBitOT_isPPT (t := t) C hwIn hwRand hcode
  have hd := randSFEOfDolevStrongBitOT_execCut_witness_of_syncBarrier_of_card_le
    (t := t) C hwIn hwRand hcode (randSFEOfDolevStrongBitOTThresholdSource_eligible_dummy n t)
  refine ⟨C, hcode, hC, randSFEProtocolOfDolevStrongBitOT_isPPT (t := t) C hwIn hwRand hcode,
    fun _ hq => negligible_randSFEOfDolevStrongBitOTErr C hcap hq,
    liftDummyWitness hC hwOut.polynomiallyBounded hD (fun _ _ hZ => hZ.2.1) hd.close,
    fun ctl => ?_⟩
  have hwit (A) (hA : (randSFEOfDolevStrongBitOTExecCutThresholdSource n t ctl).Eligible ctl A) :=
    let w := randSFEOfDolevStrongBitOT_execCut_witness_of_syncBarrier_of_card_le
      (t := t) C hwIn hwRand hcode hA
    w.trans (witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC w.eligible)
  refine ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp
      (randSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le (t := t) C hwIn hwRand hcode),
    fun A hA => ⟨_, hwit A hA⟩,
    fun A hA => ?_,
    hwit,
    fun A hA hcostA Cset Z hZ hcostZ =>
      ⟨isPPT_real_exec_randSFEOfDolevStrongBitOT_of_cost (t := t) C hwIn hwRand hcode
          hA hcostA Cset hZ hcostZ,
        (isPPT_ideal_exec_randSFEOfDolevStrongBitOT_of_cost (t := t) C hwIn hwRand hcode
          hA hcostA Cset hZ hcostZ).congr (hexec _ Cset Z)⟩⟩
  have cw := randSFEOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
    (t := t) C hwIn hwRand hcode hA
  exact ⟨cw.eligible, cw.carry, fun κ q Cset Z draw h => by
    simpa only [Computational.sampled, hexec] using cw.bound κ q Cset Z draw h⟩

/-- Zero-tape deterministic specialization of
`exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le`: whenever
`∀ κ, wRand κ = 0`, `randSFEProtocolOfDolevStrongBitOT` realizes deterministic `fsfePolyTime` in
both uncapped and `Computational.Profile.execCut` profiles (same model boundary). -/
theorem exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfePolyTime_of_wRand_eq_zero
    (n t : ℕ) [NeZero n] (hwRand : ∀ κ, wRand κ = 0)
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C
      let ideal := (fsfePolyTime n wIn wOut F).toProtocol
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (randSFEOfDolevStrongBitOTThresholdSource n t ctl)
          (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (randSFEOfDolevStrongBitOTExecCutThresholdSource n t ctl)
          (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal)
          π ideal := by
  have hwR : ComputableInPolyTime wRand encUnary encUnary :=
    (ComputableInPolyTime.const 0).of_enc_eq fun κ => by rw [hwRand κ]
  obtain ⟨C, hcode, hC, -, -, -, hall⟩ :=
    exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
      n t hwIn hwR hwOut hF
  exact ⟨C, hcode, hC, fun ctl => liftEmulatesOnZero hwRand (hall ctl).1 (hall ctl).2.1⟩

end Protocols

/-! ### Inline non-vacuity, boundary, and separation witnesses -/

section Witnesses

private def randShareAnd3 (p : ℕ × List Bool) : List Bool :=
  let w := p.1 + 1
  let x₀ := p.2.take w
  let x₁ := (p.2.drop w).take w
  let x₂ := (p.2.drop (2 * w)).take w
  let r₀ := (p.2.drop (3 * w)).take w
  let r₁ := (p.2.drop (4 * w)).take w
  let prod := List.zipWith Bool.and x₀ (List.zipWith Bool.and x₁ x₂)
  r₀ ++ r₁ ++ List.zipWith Bool.xor r₀ (List.zipWith Bool.xor r₁ prod)

private theorem computable_randShareAnd3 :
    ComputableInPolyTime randShareAnd3 (encProd encUnary encBits) encBits := by
  unfold randShareAnd3
  realize_ppt

private def dsMsgPort : WordPort (List Bool) (List Bool) where
  query := encBits
  queryDecoder := Decoder.bits
  reply := encBits
  replyDecoder := Decoder.bits

private def dsDoublingAdv (Q R : Type) : Adversary 3 (List Bool) (List Bool) Q R := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem dsDoublingAdv_eligible {Q R : Type} (net : WordPort Q R) :
    (dsDoublingAdv Q R).IsPPT net dsMsgPort ∧
      SteadyAdversaryAdmissible net dsMsgPort (dsDoublingAdv Q R) := by
  let EArg := encHandlerCall (encPPTParam 3) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 3 × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  have hcert : (dsDoublingAdv Q R).IsPPT net dsMsgPort := ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (((hreq.bitsAppend hreq).prod
      (ComputableInPolyTime.const ([] : List Bool))).isOraclePPTOn).congr
        fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩
  obtain ⟨c⟩ := hcert
  exact ⟨⟨c⟩, c.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit),
    ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩⟩

private def dsFeedbackEnv :
    Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) (List Bool) (List Bool) :=
  fun κ _ => do
    let _ ← OracleComp.iterate (κ + 1)
      (fun w => ProbOracleComp.query
        (spec := execSpec 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
          (List Bool) (List Bool)) (.inr w))
      [true]
    pure true

private theorem dsFeedbackEnv_isPPT : dsFeedbackEnv.IsPPT (sfeFamilyPartyPort 3) dsMsgPort := by
  let iE := WordInterface.exec (sfeFamilyPartyPort 3) dsMsgPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    realize_ppt
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by realize_ppt)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1) (by realize_ppt)
    (ComputableInPolyTime.const [true])
    hstep (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ _ hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [dsFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem dsFeedbackEnv_calls_zero {Q R : Type}
    (Cset : Finset (Fin 3)) (z : List Bool) (κ : ℕ) :
    ProbOracleComp.IsQueryBounded
      (absorbAdversary Cset (dsDoublingAdv Q R) dsFeedbackEnv κ z) 0 := by
  have hiter : ∀ (k : ℕ) (u : List Bool) (s : (liftAdversary (Out := SFEOutput (List Bool))
        (dsDoublingAdv Q R κ Cset)).State),
      (liftAdversary (Out := SFEOutput (List Bool)) (dsDoublingAdv Q R κ Cset)).runFrom
        (OracleComp.iterate k (fun v => ProbOracleComp.query
          (spec := execSpec 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
            (List Bool) (List Bool)) (.inr v)) u) s =
        pure (Nat.iterate (fun v => v ++ v) k u, s) := by
    intro k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro u s
      rw [OracleComp.iterate_succ_bind, Machine.runFrom_bind, Machine.runFrom_query]
      refine (pure_bind _ _).trans ((ih (u ++ u) PUnit.unit).trans ?_)
      have hs : s = (PUnit.unit : (liftAdversary (Out := SFEOutput (List Bool))
          (dsDoublingAdv Q R κ Cset)).State) := Subsingleton.elim (α := PUnit) s PUnit.unit
      subst hs
      rw [Function.iterate_succ_apply]
  have habs : absorbAdversary Cset (dsDoublingAdv Q R) dsFeedbackEnv κ z = pure true := by
    simp only [absorbAdversary, Machine.link, dsFeedbackEnv, Machine.runFrom_bind,
      Machine.runFrom_pure, hiter, pure_bind, map_pure]
    rfl
  exact habs ▸ OracleComp.IsCostBounded.pure true 0

private theorem not_adversaryCap_dsFeedbackEnv {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 3 (List Bool) (List Bool) NQ NR} (Cset : Finset (Fin 3))
    (hS : ∀ κ w s, ((S κ Cset).handle w).run s = pure (w ++ w, s)) :
    ¬ Computational.AdversaryCap (sfeFamilyPartyPort 3) net dsMsgPort S Cset dsFeedbackEnv := by
  have hfit_le : ∀ {ιI : Type} {I : ιI → Type} {iI : WordInterface I} {L : ℕ}
      {M : Machine I (execSpec 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
        (List Bool) (List Bool))}
      (_ : ∀ w s, (M.handle (.inr w)).run s = pure (w ++ w, s)) (k : ℕ) (_ : 0 < k)
      (w : List Bool) (s : M.State),
      RepliesFitOn M iI (WordInterface.exec (sfeFamilyPartyPort 3) dsMsgPort)
        0 L (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
        (OracleComp.iterate k (fun u => ProbOracleComp.query
          (spec := execSpec 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
            (List Bool) (List Bool)) (.inr u)) w >>= fun _ => pure true)
        s PUnit.unit → 2 ^ k * w.length ≤ L := by
    intro ιI I iI L M hM k hk w s hfit
    induction k generalizing w with
    | zero => omega
    | succ k ih =>
      rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
      generalize hp : (ProbOracleComp.query (spec := execSpec 3 (SFEInput (List Bool))
        (SFEOutput (List Bool)) (List Bool) (List Bool)) (.inr w) >>= _) = prog at hfit
      cases hfit with
      | pure _ _ _ | coin _ => cases hp
      | query fits next =>
        cases hp
        have hmem : ((w ++ w, s), PUnit.unit) ∈ (ProbOracleComp.runWith
            (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
            (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s))
            PUnit.unit).support := by
          rw [hM w s]
          exact (PMF.mem_support_pure_iff _ _).mpr rfl
        rcases k.eq_zero_or_pos with rfl | hk'
        · simpa [WordInterface.exec, WordInterface.sum, WordInterface.net,
            dsMsgPort, two_mul] using fits _ hmem
        · have h := ih hk' (w ++ w) (next _ hmem)
          rwa [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (S κ Cset).init.eval.support_nonempty
  have h := hfit_le (M := liftAdversary (S κ Cset)) (fun w s => by
      have hs := hS κ w s
      dsimp only [liftAdversary, Machine.liftRight, StateT.run] at hs ⊢
      rw [hs, Machine.liftRightProgram_pure])
    (κ + 1) κ.succ_pos [true] s₀ (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

-- Positive non-vacuous witness: 3-party threshold `t = 1` randomized polytime secret sharing of
-- `x₀ ∧ x₁ ∧ x₂` with growing width `κ + 1` and `2 * (κ + 1)` hidden random bits realizes
-- `fsfeRandPolyTime` over both broadcast-free Dolev–Strong hybrids, admitting non-downward-closed
-- `{1}` and `dummyAdversary` while outputs genuinely depend on the hidden random tape.
private example :
    let w : ℕ → ℕ := fun κ => κ + 1
    let wR : ℕ → ℕ := fun κ => 2 * (κ + 1)
    let Cset : Finset (Fin 3) := {1}
    let ideal := (fsfeRandPolyTime 3 w wR w randShareAnd3).toProtocol
    (Cset.card ≤ 1 ∧ ¬ (∀ i j : Fin 3, i < j → j ∈ Cset → i ∈ Cset)) ∧
    (polyTimeSFEEval 3 1 (fun u => randShareAnd3 (0, u ++ [false, false]))
        ![[true], [true], [true]] 0 ≠
      polyTimeSFEEval 3 1 (fun u => randShareAnd3 (0, u ++ [true, false]))
        ![[true], [true], [true]] 0) ∧
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * w κ + wR κ) (3 * w κ),
      Computational.Witness (sfeFamilyPartyPort 3) (randSFEOfDolevStrongRealNetPort 3)
        (randSFEOfDolevStrongExecCutThresholdSource 3 1 (randSFEOfDolevStrongRealNetPort 3))
        (Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3)
          (randSFEOfDolevStrongRealNetPort 3) ideal)
        (randSFEProtocolOfDolevStrong 3 1 w wR w C) ideal
        (dummyAdversary 3 _ _) (randSFESimOfDolevStrong 3 1 w wR w C)) ∧
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * w κ + wR κ) (3 * w κ),
      Computational.Witness (sfeFamilyPartyPort 3) (randSFEOfDolevStrongBitOTRealNetPort 3)
        (randSFEOfDolevStrongBitOTExecCutThresholdSource 3 1
          (randSFEOfDolevStrongBitOTRealNetPort 3))
        (Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3)
          (randSFEOfDolevStrongBitOTRealNetPort 3) ideal)
        (randSFEProtocolOfDolevStrongBitOT 3 1 w wR w C) ideal
        (dummyAdversary 3 _ _) (randSFESimOfDolevStrongBitOT 3 1 w wR w C)) := by
  intro w wR Cset ideal
  have hw : ComputableInPolyTime w encUnary encUnary := by realize_ppt
  have hwR : ComputableInPolyTime wR encUnary encUnary := by realize_ppt
  obtain ⟨C₁, -, -, -, -, hd₁, -⟩ :=
    exists_randSFEOfDolevStrong_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
      3 1 hw hwR hw computable_randShareAnd3
  obtain ⟨C₂, -, -, -, -, hd₂, -⟩ :=
    exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
      3 1 hw hwR hw computable_randShareAnd3
  have hnotdown : ¬ (∀ i j : Fin 3, i < j → j ∈ Cset → i ∈ Cset) := fun h => by
    have h0 := h 0 1 (by decide) (by decide)
    simp [Cset] at h0
  exact ⟨⟨by decide, hnotdown⟩, by decide, ⟨C₁, hd₁⟩, ⟨C₂, hd₂⟩⟩

-- Boundary witness: at `n = 1`, `wRand = 0`, `Cset = ∅`, both broadcast-free Dolev–Strong
-- protocols yield exact simulation of deterministic `fsfePolyTime` and realize it directly via
-- the zero-tape specialization theorems.
private example {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    (A : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongNetQ 1) (RandSFEOfDolevStrongNetR 1) AdvQ AdvR)
    (Z : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    let w : ℕ → ℕ := fun _ => 1
    let w0 : ℕ → ℕ := fun _ => 0
    let Fid : ℕ × List Bool → List Bool := fun p => p.2
    let ideal := (fsfePolyTime 1 w w Fid).toProtocol
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (1 * w κ + w0 κ) (1 * w κ),
      (exec (randSFEProtocolOfDolevStrong 1 0 w w0 w C) A ∅ Z κ z).eval =
        (exec ideal (compSim (randSFESimOfDolevStrong 1 0 w w0 w C) A) ∅ Z κ z).eval ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 1) ctl
        (randSFEOfDolevStrongExecCutThresholdSource 1 0 ctl)
        (Computational.Profile.execCut (sfeFamilyPartyPort 1) (sfeBackPort 1) ctl ideal)
        (randSFEProtocolOfDolevStrong 1 0 w w0 w C) ideal) ∧
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (1 * w κ + w0 κ) (1 * w κ),
      Computational.EmulatesOn (sfeFamilyPartyPort 1) ctl
        (randSFEOfDolevStrongBitOTExecCutThresholdSource 1 0 ctl)
        (Computational.Profile.execCut (sfeFamilyPartyPort 1) (sfeBackPort 1) ctl ideal)
        (randSFEProtocolOfDolevStrongBitOT 1 0 w w0 w C) ideal) := by
  intro w w0 Fid ideal
  have hw : ComputableInPolyTime w encUnary encUnary := .const 1
  have hF : ComputableInPolyTime Fid (encProd encUnary encBits) encBits := by
    unfold Fid
    realize_ppt
  obtain ⟨C₁, -, hC₁, hall₁⟩ :=
    exists_randSFEOfDolevStrong_emulatesOn_fsfePolyTime_of_wRand_eq_zero 1 0 (fun _ => rfl) hw hw hF
  obtain ⟨C₂, -, -, hall₂⟩ :=
    exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfePolyTime_of_wRand_eq_zero
      1 0 (fun _ => rfl) hw hw hF
  refine ⟨⟨C₁, ?_, (hall₁ ctl).2⟩, ⟨C₂, (hall₂ ctl).2⟩⟩
  rw [eval_exec_randSFEOfDolevStrong_eq_of_le_one (le_rfl : 1 ≤ 1),
    eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime κ (hC₁ κ),
    eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero Fid rfl]

-- Negative witness: threshold violation (`Cset = {0, 1}` is rejected at `n = 3, t = 1` by both
-- threshold source profiles, yet accepted at `t = 2`) and echo-doubling `Profile.execCut`
-- separation at `Cset = {1}` (uncapped sources and targets accept `dsDoublingAdv`/`dsFeedbackEnv`
-- with `0` absorbed queries, whereas `ExecCutThresholdSource`, real `ExecCap`, and
-- `Profile.execCut` reject them, blocking any `Witness` into `Profile.execCut`).
private example (draw : Computational.Sampler) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let wR : ℕ → ℕ := fun κ => 2 * (κ + 1)
    let Cset : Finset (Fin 3) := {1}
    let Cbad : Finset (Fin 3) := {0, 1}
    let ideal := (fsfeRandPolyTime 3 w wR w randShareAnd3).toProtocol
    let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3) dsMsgPort ideal
    let A₁ := dsDoublingAdv
      (RoutedNetQ 3 (SFEInput (List Bool)) (RandSFEOfDolevStrongNetQ 3))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfDolevStrongNetR 3))
    let A₂ := dsDoublingAdv
      (RoutedNetQ 3 (SFEInput (List Bool)) (RandSFEOfDolevStrongBitOTNetQ 3))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfDolevStrongBitOTNetR 3))
    ¬ (Cbad.card ≤ 1 ∨ Cbad = Finset.univ) ∧ (Cbad.card ≤ 2 ∨ Cbad = Finset.univ) ∧
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * w κ + wR κ) (3 * w κ),
      let S₁ := compSim (randSFESimOfDolevStrong 3 1 w wR w C) A₁
      (randSFEOfDolevStrongThresholdSource 3 1 dsMsgPort).Tests
        (sfeFamilyPartyPort 3) dsMsgPort A₁ Cset dsFeedbackEnv ∧
      ¬ (randSFEOfDolevStrongExecCutThresholdSource 3 1 dsMsgPort).Tests
        (sfeFamilyPartyPort 3) dsMsgPort A₁ Cset dsFeedbackEnv ∧
      ¬ Computational.Witness (sfeFamilyPartyPort 3) dsMsgPort
        (randSFEOfDolevStrongThresholdSource 3 1 dsMsgPort) tgt
        (randSFEProtocolOfDolevStrong 3 1 w wR w C) ideal A₁ S₁) ∧
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * w κ + wR κ) (3 * w κ),
      let S₂ := compSim (randSFESimOfDolevStrongBitOT 3 1 w wR w C) A₂
      (∀ κ, (randSFEOfDolevStrongBitOTThresholdCallSource 3 1 dsMsgPort).tester
        κ 0 A₂ Cset dsFeedbackEnv draw) ∧
      ¬ (randSFEOfDolevStrongBitOTExecCutThresholdSource 3 1 dsMsgPort).Tests
        (sfeFamilyPartyPort 3) dsMsgPort A₂ Cset dsFeedbackEnv ∧
      ¬ Computational.Witness (sfeFamilyPartyPort 3) dsMsgPort
        (randSFEOfDolevStrongBitOTThresholdSource 3 1 dsMsgPort) tgt
        (randSFEProtocolOfDolevStrongBitOT 3 1 w wR w C) ideal A₂ S₂) := by
  intro w wR Cset Cbad ideal tgt A₁ A₂
  have hw : ComputableInPolyTime w encUnary encUnary := by realize_ppt
  have hwR : ComputableInPolyTime wR encUnary encUnary := by realize_ppt
  obtain ⟨C₁, -, hC₁, -, -, -, hall₁⟩ :=
    exists_randSFEOfDolevStrong_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
      3 1 hw hwR hw computable_randShareAnd3
  obtain ⟨C₂, -, -, -, -, -, hall₂⟩ :=
    exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
      3 1 hw hwR hw computable_randShareAnd3
  have hA₁ := dsDoublingAdv_eligible (randSFEOfDolevStrongRealNetPort 3)
  have hA₂ := dsDoublingAdv_eligible (randSFEOfDolevStrongBitOTRealNetPort 3)
  have hq0 (κ : ℕ) (z : List Bool) := dsFeedbackEnv_calls_zero
    (Q := RoutedNetQ 3 (SFEInput (List Bool)) (RandSFEOfDolevStrongBitOTNetQ 3))
    (R := RoutedNetR (SFEOutput (List Bool)) (RandSFEOfDolevStrongBitOTNetR 3)) Cset z κ
  have hnoS {NQ NR : Type} (D : Adversary 3 (RoutedNetQ 3 (SFEInput (List Bool)) NQ)
      (RoutedNetR (SFEOutput (List Bool)) NR)
      (RoutedNetQ 3 (SFEInput (List Bool)) (SFEBackdoor 3))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 3))) :=
    fun h : tgt.Tests (sfeFamilyPartyPort 3) dsMsgPort (compSim D (dsDoublingAdv _ _))
        Cset dsFeedbackEnv =>
      not_adversaryCap_dsFeedbackEnv Cset (fun _ _ _ => by
        simp only [compSim, Machine.comp, StateT.run]
        rfl) h.2.1
  have hno₁ := hnoS (randSFESimOfDolevStrong 3 1 w wR w C₁)
  have hno₂ := hnoS (randSFESimOfDolevStrongBitOT 3 1 w wR w C₂)
  have hS₁ := (hall₁ dsMsgPort).2.2.2.1 A₁ hA₁
  have hS₂ := (hall₂ dsMsgPort).2.2.2.1 A₂ hA₂
  exact ⟨by decide, by decide,
    ⟨C₁, ⟨dsFeedbackEnv_isPPT, .inl (by decide)⟩,
      fun h => hno₁ ⟨h.1, liftExecCap hC₁ (execCap_fsfeRandCircuitFamily_of_cost C₁
        hw.polynomiallyBounded hS₁.eligible.1 Cset h.2.2)⟩,
      fun hw => hno₁ (hw.carry Cset dsFeedbackEnv ⟨dsFeedbackEnv_isPPT, .inl (by decide)⟩)⟩,
    ⟨C₂, fun κ => ⟨.inl (by decide), .inr fun z _ => hq0 κ z⟩,
      fun h => hno₂ (hS₂.carry Cset dsFeedbackEnv h),
      fun hw => hno₂ (hw.carry Cset dsFeedbackEnv
        ⟨dsFeedbackEnv_isPPT, .inl (by decide), .inr ⟨0, fun κ z => by
          simpa only [Polynomial.eval_zero] using hq0 κ z⟩⟩)⟩⟩

end Witnesses

end Cslib.Crypto.Protocols.UC
