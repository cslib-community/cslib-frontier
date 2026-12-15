/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Protocols.MPC.Composition.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.EmptyCoalitionConcrete
public import CslibFrontier.Crypto.Protocols.MPC.IKNP.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security, finite-control reductions, and separations for IKNP OT extension

This module extends the base IKNP OT-extension protocol (`iknpProtocol`,
`CslibFrontier/Crypto/Protocols/MPC/IKNP.lean`) and protocol family (`iknpFamily`,
`CslibFrontier/Crypto/Protocols/MPC/IKNP/Family.lean`) with concrete finite-control bounds,
oracle-world and simulator perturbation transfers, asymptotic recovery, and parameter-regime
separations:

1. **Instance privacy and `CloseTo` world stability (`iknpProtocol`):**
   * `iknp_sender_indistinguishableWithin` and
     `iknp_receiver_indistinguishableWithin_of_reduction`: `0`-error concrete sender privacy and
     conditional `0`-loss correlation-robustness reduction step helper in `batchOTWorld`.
   * `iknp_evalWith_closeTo_of_closeToWorld` and
     `iknp_sender_indistinguishableWithin_of_closeToWorld`: replacing
     `batchOTWorld` by any base-OT oracle world `W'` within `CloseTo _ _ δ` adds at most `δ` to
     corrupted-sender advantage.
2. **Finite-control predicates and all-coalition concrete `iknpFamily` privacy:**
   * `WithinCRControl` and `WithinIKNPControl`: finite work-tape, control-state, and polynomial
     input-length step admissibility for `CorrelationRobust.Distinguisher` and
     `Environment (iknpFamily hash m)` (with asymptotic recovery
     `CorrelationRobust.of_controlWithin` and checked input-reading non-vacuity witnesses).
   * `iknpFamily_empty_semiHonestWithin`, `iknpFamily_sender_semiHonestWithin`,
     `iknpFullSim`, `iknpFamily_univ_semiHonestWithin`: `0`-error concrete
     `ProtocolFamily.SemiHonestWithin` security across `∅`, `{0}`, and `Finset.univ`.
3. **Adversary-independent finite-control reduction (`iknpReceiverToCR`):**
   * `iknpCRSteps`, `polynomiallyBounded_iknpCRSteps`, `iknpCRControlProfile`, and
     `exists_withinControlProfile_iknpReceiverToCR`: lifts arbitrary `WithinIKNPControl`
     environments `Z` into `WithinCRControl` along fixed `(kGlue, sGlue, c₁, d₁, c₂, d₂, c₃, d₃)`
     with zero caller-supplied reduction-control premise.
   * `iknpFamily_receiver_indistinguishableWithin_of_controlWithin`,
     `iknpFamily_receiver_semiHonestWithin_of_controlWithin`,
     `iknpFamily_receiver_semiHonestWithin_of_closeToWorld_controlWithin`,
     `iknpFamily_receiver_semiHonestWithin_of_closeSim_controlWithin`, and
     `iknpSemiHonestSecure_of_controlWithin`: concrete finite-control security, `CloseTo` world
     and close-simulator perturbation transfers (`+ δ n`), and asymptotic recovery of
     `ProtocolFamily.SemiHonestSecure`.
4. **Parameter-regime and base-OT separations:**
   * `iknpZeroKappaEnv` (`advantage_iknpZeroKappa_eq_half`,
     `not_iknpFamily_zeroKappa_semiHonestWithin`): at `κ = 0`, every hash fails
     `SemiHonestWithin` below `1 / 2` against arbitrary simulators.
   * `iknpHeadHash`, `iknpPairParityEnv` (`advantage_iknpPairParity_eq_half`,
     `not_iknpFamily_headHash_twoQuery_semiHonestWithin`,
     `not_correlationRobust_iknpHeadHash`): `iknpHeadHash` breaks `SemiHonestWithin` below `1 / 2`
     with `2` queries for every `n ≥ 1` (contrasting with `0`-error security at `m = 1`, `n ≥ 1`).
   * `iknpZeroSeedWorld`, `iknpZeroSeedDist` (`semiHonestAdvantage_iknpZeroSeed_ge_half`,
     `not_iknpProtocol_zeroSeedWorld`): replacing `batchOTWorld` with a degenerate `s = 0` base OT
     gives at least `1 / 2` receiver advantage against arbitrary simulators for every `H`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.WithinCRControl`, `Cslib.Crypto.Protocols.MPC.WithinIKNPControl`:
  finite-control admissibility predicates for correlation-robustness distinguishers and IKNP
  environments.
* `Cslib.Crypto.Protocols.MPC.iknpFullSim`: joint PPT simulator for the full coalition
  `Finset.univ`.
* `Cslib.Crypto.Protocols.MPC.iknpCRSteps`, `Cslib.Crypto.Protocols.MPC.iknpCRControlProfile`:
  explicit polynomial step and control-profile transformer for `iknpReceiverToCR`.
* `Cslib.Crypto.Protocols.MPC.iknpHeadHash`, `Cslib.Crypto.Protocols.MPC.iknpZeroKappaEnv`,
  `Cslib.Crypto.Protocols.MPC.iknpPairParityEnv`, `Cslib.Crypto.Protocols.MPC.iknpZeroSeedWorld`,
  `Cslib.Crypto.Protocols.MPC.iknpZeroSeedDist`: concrete boundary attacks.

## Main results

* `Cslib.Crypto.Protocols.MPC.iknp_sender_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.iknp_receiver_indistinguishableWithin_of_reduction`,
  `Cslib.Crypto.Protocols.MPC.iknp_evalWith_closeTo_of_closeToWorld`,
  `Cslib.Crypto.Protocols.MPC.iknp_sender_indistinguishableWithin_of_closeToWorld`.
* `Cslib.Crypto.Protocols.MPC.CorrelationRobust.of_controlWithin`,
  `Cslib.Crypto.Protocols.MPC.iknpFamily_empty_semiHonestWithin`,
  `Cslib.Crypto.Protocols.MPC.iknpFamily_sender_semiHonestWithin`,
  `Cslib.Crypto.Protocols.MPC.iknpFamily_univ_semiHonestWithin`.
* `Cslib.Crypto.Protocols.MPC.exists_withinControlProfile_iknpReceiverToCR`,
  `Cslib.Crypto.Protocols.MPC.iknpFamily_receiver_indistinguishableWithin_of_controlWithin`,
  `Cslib.Crypto.Protocols.MPC.iknpFamily_receiver_semiHonestWithin_of_controlWithin`,
  `Cslib.Crypto.Protocols.MPC.iknpFamily_receiver_semiHonestWithin_of_closeToWorld_controlWithin`,
  `Cslib.Crypto.Protocols.MPC.iknpFamily_receiver_semiHonestWithin_of_closeSim_controlWithin`,
  `Cslib.Crypto.Protocols.MPC.iknpSemiHonestSecure_of_controlWithin`.
* `Cslib.Crypto.Protocols.MPC.not_iknpFamily_zeroKappa_semiHonestWithin`,
  `Cslib.Crypto.Protocols.MPC.not_iknpFamily_headHash_twoQuery_semiHonestWithin`,
  `Cslib.Crypto.Protocols.MPC.not_correlationRobust_iknpHeadHash`,
  `Cslib.Crypto.Protocols.MPC.not_iknpProtocol_zeroSeedWorld`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Crypto Cslib.Probability _root_.Cslib.Crypto.Protocols.MPC.Composition
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. `iknpProtocol` concrete bounds and `CloseTo` base-OT world stability -/

section Instance

/-- **Unconditional `0`-error sender privacy** of `iknpProtocol` in the `batchOTWorld` hybrid: for
any `n`-indexed parameters `(κ k, m k, L k)` and hash sequence `H k`, every distinguisher against
`{0}` (regardless of resources) has `0` distinguishing advantage in `composeOuterRealGame` vs.
`composeOuterIdealGame`. -/
theorem iknp_sender_indistinguishableWithin {Resource : Type*}
    (κ m : ℕ → ℕ) (L : ℕ → Type) [∀ k, AddCommGroup (L k)]
    (H : ∀ k, Fin (m k) → BitString (κ k) → L k)
    (x : ∀ k, (i : Fin 2) → (batchOTSpec (m k) (L k)).Query () i)
    (Within : ℕ → Resource →
      ((k : ℕ) →
        ((i : ({0} : Finset (Fin 2))) →
          PartyView ((batchOTSpec (m k) (L k)).Query ()) (IKNPCoins (κ k) (m k))
            (iknpSchedule (κ k) (m k) (L k)) i) ×
        ((i : Fin 2) → (batchOTSpec (m k) (L k)).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun k => batchOTFunctionality (m k) (L k)) (fun _ => {0})
        (fun k => iknpSenderSim (κ k) (m k) (L k)) x)
      (composeOuterRealGame (fun k => iknpProtocol (H k))
        (fun k => batchOTWorld (κ k) (BitString (m k))) (fun _ => {0}) x)
      Within (fun _ _ => 0) := fun n _ D _ =>
  (semiHonestAdvantage_iknp_sender (H n) (x n) (D n)).le

/-- Conditional reduction step helper for `iknpProtocol` against a corrupted receiver (`{1}`),
**not** a cited standalone security theorem (`#5293`, `#6045`): transfers a caller-supplied
`(WithinCR, εCR)` correlation-robustness bound onto `iknpProtocol` with `0` statistical loss
through `iknpReduction`, assuming `hMap` (`WithinOT` maps into `WithinCR` on the constructed
reduction). Computational instantiations of `WithinOT` / `WithinCR` must enforce encoded
description-size bounds (`#5285`). -/
theorem iknp_receiver_indistinguishableWithin_of_reduction {OTRes CRRes : Type*}
    (κ m : ℕ → ℕ) (L : ℕ → Type) [∀ k, AddCommGroup (L k)] [∀ k, Fintype (L k)]
    (H : ∀ k, Fin (m k) → BitString (κ k) → L k)
    (x : ∀ k, (i : Fin 2) → (batchOTSpec (m k) (L k)).Query () i)
    (WithinOT : ℕ → OTRes →
      ((k : ℕ) →
        ((i : ({1} : Finset (Fin 2))) →
          PartyView ((batchOTSpec (m k) (L k)).Query ()) (IKNPCoins (κ k) (m k))
            (iknpSchedule (κ k) (m k) (L k)) i) ×
        ((i : Fin 2) → (batchOTSpec (m k) (L k)).Answer () i) → ProbComp Bool) → Prop)
    (WithinCR : ℕ → CRRes → (∀ k, CorrelationRobust.Adversary (m k) (BitString (κ k)) (L k)) → Prop)
    (mapRes : ℕ → OTRes → CRRes) (εCR : ℕ → CRRes → ℝ≥0)
    (hCR : Game.IndistinguishableWithin
      (fun A k => CorrelationRobust.realGame (H k) (A k))
      (fun A k => CorrelationRobust.idealGame (A k))
      WithinCR εCR)
    (hMap : ∀ k r D, WithinOT k r D →
      WithinCR k (mapRes k r) fun j => iknpReduction (H j) (x j) (D j)) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun k => batchOTFunctionality (m k) (L k)) (fun _ => {1})
        (fun k => iknpReceiverSim (H k)) x)
      (composeOuterRealGame (fun k => iknpProtocol (H k))
        (fun k => batchOTWorld (κ k) (BitString (m k))) (fun _ => {1}) x)
      WithinOT (fun k r => εCR k (mapRes k r)) := by
  intro k r D hD
  change semiHonestAdvantage (iknpProtocol (H k)) (batchOTWorld (κ k) (BitString (m k)))
    (batchOTFunctionality (m k) (L k)) {1} (iknpReceiverSim (H k)) (x k) (D k) ≤ εCR k (mapRes k r)
  rw [semiHonestAdvantage_iknp_receiver (H k) (x k) (D k)]
  exact hCR k (mapRes k r) (fun j => iknpReduction (H j) (x j) (D j)) (hMap k r D hD)

/-- Replacing the base-OT oracle world `W₁` of `iknpProtocol H` by `W₂` within statistical distance
`δ` per query preserves `evalWith` within `CloseTo _ _ δ`. -/
theorem iknp_evalWith_closeTo_of_closeToWorld {κ m : ℕ} {L : Type} [AddCommGroup L]
    (H : Fin m → BitString κ → L)
    (W₁ W₂ : MultiOracleWorld (batchOTSpec κ (BitString m)))
    (x : (i : Fin 2) → (batchOTSpec m L).Query () i) {δ : ℝ≥0}
    (hW : ∀ q, CloseTo (ProbComp.eval (W₁ () q)) (ProbComp.eval (W₂ () q)) (δ : ℝ≥0∞)) :
    CloseTo ((iknpProtocol H).evalWith W₁ x) ((iknpProtocol H).evalWith W₂ x) (δ : ℝ≥0∞) := by
  rw [Protocol.evalWith_eq, Protocol.evalWith_eq]
  refine CloseTo.bind_right _ fun c _ => ?_
  let st : (i : Fin 2) → (batchOTSpec m L).Query () i × IKNPCoins κ m i := fun i => (x i, c i)
  have hsteps : CloseTo ((iknpProtocol H).steps.evalWith W₁ st)
      ((iknpProtocol H).steps.evalWith W₂ st) (δ : ℝ≥0∞) := by
    change CloseTo
      (Steps.evalWith (.oracle iknpQuery (.message (iknpSend H) (.done (iknpOutput H)))) W₁ st)
      (Steps.evalWith (.oracle iknpQuery (.message (iknpSend H) (.done (iknpOutput H)))) W₂ st) _
    rw [Steps.evalWith_oracle, Steps.evalWith_oracle]
    exact CloseTo.bind_left (hW _) _
  exact hsteps.map _

/-- Perturbing `batchOTWorld` by statistical distance `δ k` adds at most `δ k` to corrupted-sender
(`{0}`) distinguishing advantage for `iknpProtocol`. -/
theorem iknp_sender_indistinguishableWithin_of_closeToWorld {Resource : Type*}
    (κ m : ℕ → ℕ) (L : ℕ → Type) [∀ k, AddCommGroup (L k)]
    (H : ∀ k, Fin (m k) → BitString (κ k) → L k)
    (W' : ∀ k, MultiOracleWorld (batchOTSpec (κ k) (BitString (m k))))
    (x : ∀ k, (i : Fin 2) → (batchOTSpec (m k) (L k)).Query () i)
    (Within : ℕ → Resource →
      ((k : ℕ) →
        ((i : ({0} : Finset (Fin 2))) →
          PartyView ((batchOTSpec (m k) (L k)).Query ()) (IKNPCoins (κ k) (m k))
            (iknpSchedule (κ k) (m k) (L k)) i) ×
        ((i : Fin 2) → (batchOTSpec (m k) (L k)).Answer () i) → ProbComp Bool) → Prop)
    (δ : ℕ → ℝ≥0)
    (hW : ∀ k q, CloseTo (ProbComp.eval (batchOTWorld (κ k) (BitString (m k)) () q))
      (ProbComp.eval (W' k () q)) (δ k : ℝ≥0∞)) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun k => batchOTFunctionality (m k) (L k)) (fun _ => {0})
        (fun k => iknpSenderSim (κ k) (m k) (L k)) x)
      (composeOuterRealGame (fun k => iknpProtocol (H k)) W' (fun _ => {0}) x)
      Within (fun k _ => δ k) := by
  intro k _ D _
  change semiHonestAdvantage (iknpProtocol (H k)) (W' k) (batchOTFunctionality (m k) (L k)) {0}
    (iknpSenderSim (κ k) (m k) (L k)) (x k) (D k) ≤ δ k
  have hle := semiHonestAdvantage_le_add_of_closeTo (iknpProtocol (H k))
    (batchOTWorld (κ k) (BitString (m k))) (W' k) (batchOTFunctionality (m k) (L k)) {0}
    (iknpSenderSim (κ k) (m k) (L k)) (x k) (D k)
    (iknp_evalWith_closeTo_of_closeToWorld (H k) _ _ (x k) (hW k))
  rwa [semiHonestAdvantage_iknp_sender, zero_add] at hle

end Instance

/-! ### 2. Finite-control predicates and `iknpFamily` concrete security -/

section FamilyAndControl

/-- Finite-control admissibility for correlation-robustness distinguishers
(`CorrelationRobust.encInput`) with bounded work tapes, control states, and step schedule. -/
abbrev WithinCRControl (m : ℕ → ℕ) (k : ℕ) (B : ControlTime.ControlProfile)
    (D : CorrelationRobust.Distinguisher m) : Prop :=
  ControlTime.WithinControlProfile (CorrelationRobust.encInput m) encBool k B
    fun x => D x.level (x.inputs, x.outputs)

/-- Enlarging the `ControlProfile` preserves `WithinCRControl`. -/
theorem WithinCRControl.mono {m : ℕ → ℕ} {k : ℕ} {B₁ B₂ : ControlTime.ControlProfile}
    (ht : B₁.tapes ≤ B₂.tapes) (hs : B₁.states ≤ B₂.states)
    (hp : ∀ len, B₁.profile len ≤ B₂.profile len)
    {D : CorrelationRobust.Distinguisher m} (h : WithinCRControl m k B₁ D) :
    WithinCRControl m k B₂ D :=
  ComputesInControlTimeOn.mono h ht hs fun _ => hp _

/-- Every uniform strict PPT `CorrelationRobust.Distinguisher` satisfies `WithinCRControl` along
some fixed polynomially bounded `ControlProfile`. -/
theorem exists_withinCRControl_of_isPPT {m : ℕ → ℕ} {D : CorrelationRobust.Distinguisher m}
    (hD : D.IsPPT) :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ k, WithinCRControl m k B D :=
  ControlTime.exists_withinControlProfile_of_isPPTOn hD

/-- Asymptotic recovery of `CorrelationRobust hash` from polynomial-time computability of `hash`
and concrete `WithinCRControl` indistinguishability along every polynomial profile. -/
theorem CorrelationRobust.of_controlWithin {hash : List Bool → Bool}
    (hh : ComputableInPolyTime hash encBits encBool)
    (hsec : ∀ m : ℕ → ℕ, PolynomiallyBounded m →
      ∃ εCR : ℕ → ControlTime.ControlProfile → ℝ≥0,
        Game.IndistinguishableWithin
          (fun (D : CorrelationRobust.Distinguisher m) k =>
            CorrelationRobust.realGame (CorrelationRobust.atLevel hash k (m k)) (D k))
          (fun D k => CorrelationRobust.idealGame (D k))
          (WithinCRControl m) εCR ∧
        ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
          Negligible fun k => εCR k B) :
    CorrelationRobust hash := by
  refine ⟨hh, fun m hm => ?_⟩
  obtain ⟨εCR, hind, hneg⟩ := hsec m hm
  exact hind.indistinguishable
    (fun r : ℕ → ControlTime.ControlProfile =>
      ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧ r = fun _ => B)
    (fun D hD => by
      obtain ⟨B, hBpoly, hBD⟩ := exists_withinCRControl_of_isPPT hD
      exact ⟨fun _ => B, ⟨B, hBpoly, rfl⟩, Filter.Eventually.of_forall hBD⟩)
    (by rintro _ ⟨B, hB, rfl⟩; exact hneg B hB)

/-- Finite-control admissibility for two-stage `iknpFamily hash m` environments under a shared
`ControlProfile` bounding both the choosing stage and guessing stage. -/
abbrev WithinIKNPControl (hash : List Bool → Bool) (m : ℕ → ℕ) (I : Finset (Fin 2))
    (n : ℕ) (B : ControlTime.ControlProfile) (Z : Environment (iknpFamily hash m) I) : Prop :=
  let E := iknpEncoding hash m
  ControlTime.WithinControlProfile (encProd encUnary E.desc) (encProd (encDPi E.input.enc) encBits)
    n B (fun (k, d) =>
      (fun c => ((fun i => E.input.rep k d i (c.inputs i)), c.state)) <$> Z.choose k d) ∧
  ControlTime.WithinControlProfile (encGuessInput E) encBool
    n B (fun y => Z.guess y.secParam y.desc y.state (y.views, y.outputs))

/-- Enlarging the `ControlProfile` preserves `WithinIKNPControl`. -/
theorem WithinIKNPControl.mono {hash : List Bool → Bool} {m : ℕ → ℕ} {I : Finset (Fin 2)}
    {n : ℕ} {B₁ B₂ : ControlTime.ControlProfile}
    (ht : B₁.tapes ≤ B₂.tapes) (hs : B₁.states ≤ B₂.states)
    (hp : ∀ len, B₁.profile len ≤ B₂.profile len)
    {Z : Environment (iknpFamily hash m) I} (h : WithinIKNPControl hash m I n B₁ Z) :
    WithinIKNPControl hash m I n B₂ Z :=
  ⟨ComputesInControlTimeOn.mono h.1 ht hs fun _ => hp _,
   ComputesInControlTimeOn.mono h.2 ht hs fun _ => hp _⟩

/-- Every uniform strict-PPT environment for `iknpEncoding hash m` satisfies `WithinIKNPControl`
along some fixed polynomially bounded `ControlProfile`. -/
theorem exists_withinIKNPControl_of_isPPT {hash : List Bool → Bool} {m : ℕ → ℕ}
    {I : Finset (Fin 2)} {Z : Environment (iknpFamily hash m) I}
    (hZ : Z.IsPPT (iknpEncoding hash m)) :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinIKNPControl hash m I n B Z := by
  obtain ⟨k₁, s₁, c₁, d₁, -, -, h₁⟩ :=
    ControlTime.exists_computesInControlTimeOn_of_isPPTOn hZ.choose
  obtain ⟨k₂, s₂, c₂, d₂, -, -, h₂⟩ :=
    ControlTime.exists_computesInControlTimeOn_of_isPPTOn hZ.guess
  refine ⟨⟨max k₁ k₂, max s₁ s₂, ControlTime.gluePoly (max c₁ c₂) (max d₁ d₂)⟩,
    ControlTime.polynomiallyBounded_gluePoly _ _, fun _ => ⟨?_, ?_⟩⟩
  · exact h₁.mono (le_max_left _ _) (le_max_left _ _) fun _ =>
      ControlTime.gluePoly_mono (le_max_left _ _) (le_max_left _ _) le_rfl
  · exact h₂.mono (le_max_right _ _) (le_max_right _ _) fun _ =>
      ControlTime.gluePoly_mono (le_max_right _ _) (le_max_right _ _) le_rfl

/-- **Unconditional `0`-error empty-coalition (`∅`) concrete security** for `iknpFamily hash m`
under any resource predicate `Within`, derived from `iknp_output_of_mem_support`. -/
theorem iknpFamily_empty_semiHonestWithin {Resource : Type*} (hash : List Bool → Bool)
    (m : ℕ → ℕ) (Within : ℕ → Resource → Environment (iknpFamily hash m) ∅ → Prop) :
    (iknpFamily hash m).SemiHonestWithin (fun n _ => batchOTWorld n (BitString (m n)))
      (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) ∅ (iknpEncoding hash m)
      Within (fun _ _ => 0) := by
  refine ProtocolFamily.semiHonestWithin_empty_of_output_closeTo _ _ _ _ Within (fun _ => 0)
    fun n _ x => ?_
  have hsupp : (((iknpProtocol (CorrelationRobust.atLevel hash n (m n))).realJoint
      (batchOTWorld n (BitString (m n))) ∅ x).map Prod.snd) =
      PMF.pure (batchOTAnswer x) := by
    rw [Protocol.realJoint, PMF.map_comp]
    refine Probability.PMF.map_eq_pure_iff.mpr fun ⟨_, _⟩ hmem => ?_
    exact iknp_output_of_mem_support _ x hmem
  rw [hsupp]
  exact CloseTo.refl _

/-- **Unconditional `0`-error concrete sender security** for `iknpFamily hash m`: against a
corrupted sender (`{0}`), every environment has advantage `0` under any resource predicate
`Within`. -/
theorem iknpFamily_sender_semiHonestWithin {Resource : Type*} (hash : List Bool → Bool)
    (m : ℕ → ℕ)
    (Within : ℕ → Resource → Environment (iknpFamily hash m) {0} → Prop) :
    (iknpFamily hash m).SemiHonestWithin (fun n _ => batchOTWorld n (BitString (m n)))
      (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {0} (iknpEncoding hash m)
      Within (fun _ _ => 0) :=
  ProtocolFamily.SemiHonestWithin.of_perfect (isPPT_iknpSenderSim hash m) Within
    fun _ _ x => idealJoint_iknp_sender _ x

private def fullSimColumnBit (r : List Bool) (T : List (List Bool)) (s : List Bool) (i : ℕ)
    (j : ℕ) : Bool :=
  (T.getD j []).getD i false ^^ (s.getD i false && r.getD j false)

private theorem fullSimColumnBit_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {r s : γ → List Bool} {T : γ → List (List Bool)} {i j : γ → ℕ}
    (hr : ComputableInPolyTime r enc encBits) (hT : ComputableInPolyTime T enc (encList encBits))
    (hs : ComputableInPolyTime s enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun c => fullSimColumnBit (r c) (T c) (s c) (i c) (j c))
      enc encBool := by
  have _ : ComputableInPolyTime (fun p : (Bool × Bool) × Bool => p.1.1 ^^ (p.1.2 && p.2))
      (encProd (encProd encBool encBool) encBool) encBool :=
    ComputableInPolyTime.of_finite _
  realize_ppt [fullSimColumnBit]

private def fullSimColumnsWord (r : List Bool) (T : List (List Bool)) (s : List Bool) :
    List (List Bool) :=
  (List.range s.length).map fun i => (List.range r.length).map fun j => fullSimColumnBit r T s i j

@[local fun_prop]
private theorem fullSimColumnsWord_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {r s : γ → List Bool} {T : γ → List (List Bool)}
    (hr : ComputableInPolyTime r enc encBits) (hT : ComputableInPolyTime T enc (encList encBits))
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun c => fullSimColumnsWord (r c) (T c) (s c))
      enc (encList encBits) := by
  dsimp only [fullSimColumnsWord]
  refine ComputableInPolyTime.listTabulate (n := fun c => (s c).length)
    (g := fun c i => (List.range (r c).length).map fun j => fullSimColumnBit (r c) (T c) (s c) i j)
    (by realize_ppt) ?_
  refine (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.listTabulate (encB := encBool)
      (n := fun (p : γ × ℕ) => (r p.1).length)
      (g := fun (p : γ × ℕ) j => fullSimColumnBit (r p.1) (T p.1) (s p.1) p.2 j)
      (by realize_ppt) ?_)
  exact fullSimColumnBit_polyTime (hr.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
    (hT.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
    (hs.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
    ((ComputableInPolyTime.snd _ _).comp (.fst _ _)) (.snd _ _)

private def fullSimMask (b : Bool) (rj x0j x1j hj hj' : Bool) : Bool :=
  (if b then x1j else x0j) ^^ (if b = rj then hj else hj')

private def fullSimMasksWord (hash : List Bool → Bool) (b : Bool)
    (r x0 x1 : List Bool) (T : List (List Bool)) (s : List Bool) : List Bool :=
  (List.range r.length).map fun j =>
    fullSimMask b (r.getD j false) (x0.getD j false) (x1.getD j false)
      (hash (T.getD j []))
      (hash ((List.range s.length).map fun i => (T.getD j []).getD i false ^^ s.getD i false))

@[local fun_prop]
private theorem fullSimMasksWord_polyTime (hash : List Bool → Bool) (b : Bool)
    (hh : ComputableInPolyTime hash encBits encBool) {γ : Type} {enc : γ ↪ List Bool}
    {r x0 x1 s : γ → List Bool} {T : γ → List (List Bool)}
    (hr : ComputableInPolyTime r enc encBits) (hx0 : ComputableInPolyTime x0 enc encBits)
    (hx1 : ComputableInPolyTime x1 enc encBits)
    (hT : ComputableInPolyTime T enc (encList encBits))
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun c => fullSimMasksWord hash b (r c) (x0 c) (x1 c) (T c) (s c))
      enc encBits := by
  have _ : ComputableInPolyTime
      (fun p : ((Bool × Bool) × (Bool × Bool)) × Bool =>
        fullSimMask b p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd (encProd encBool encBool) (encProd encBool encBool)) encBool) encBool :=
    ComputableInPolyTime.of_finite _
  have hshift : ComputableInPolyTime (fun p : γ × ℕ =>
      (List.range (s p.1).length).map fun i =>
        ((T p.1).getD p.2 []).getD i false ^^ (s p.1).getD i false)
      (encProd enc encUnary) encBits := by
    refine (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.listTabulate (encB := encBool)
        (n := fun (p : γ × ℕ) => (s p.1).length)
        (g := fun (p : γ × ℕ) i => ((T p.1).getD p.2 []).getD i false ^^ (s p.1).getD i false)
        (by realize_ppt) ?_)
    have _ : ComputableInPolyTime (fun p : Bool × Bool => p.1 ^^ p.2)
        (encProd encBool encBool) encBool :=
      ComputableInPolyTime.of_finite _
    realize_ppt
  dsimp only [fullSimMasksWord]
  refine (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.listTabulate (encB := encBool) (n := fun c => (r c).length)
      (g := fun c j => fullSimMask b ((r c).getD j false) ((x0 c).getD j false)
        ((x1 c).getD j false) (hash ((T c).getD j []))
        (hash ((List.range (s c).length).map fun i =>
          ((T c).getD j []).getD i false ^^ (s c).getD i false)))
      (by realize_ppt) ?_)
  have hTrow : ComputableInPolyTime (fun p : γ × ℕ => (T p.1).getD p.2 [])
      (encProd enc encUnary) encBits := by realize_ppt
  have _ := hh.comp hTrow
  have _ := hh.comp hshift
  realize_ppt

/-- Joint simulator family for the full coalition `Finset.univ` on `iknpFamily hash m`: draws
`(s, T)` from `sampleIKNPCoins` and outputs both party views cleanly. -/
@[expose] noncomputable def iknpFullSim (hash : List Bool → Bool) (m : ℕ → ℕ) :
    SimulatorFamily (iknpFamily hash m) Finset.univ :=
  fun n _ xI _ => do
    let c ← sampleIKNPCoins n (m n)
    let x : (i : Fin 2) → (batchOTSpec (m n) Bool).Query () i :=
      fun i => xI ⟨i, Finset.mem_univ i⟩
    return fun i => Fin.cases
      (motive := fun i => PartyView ((batchOTSpec (m n) Bool).Query ()) (IKNPCoins n (m n))
        (iknpSchedule n (m n) Bool) i)
      (iknpSenderView (x 0) c.1 fun col => iknpColumns (x 1) c.2 col (c.1 col))
      (fun j => Fin.cases
        (motive := fun j => PartyView ((batchOTSpec (m n) Bool).Query ()) (IKNPCoins n (m n))
          (iknpSchedule n (m n) Bool) j.succ)
        (iknpReceiverView (x 1) c.2 fun k b =>
          x 0 k b ^^ if b = x 1 k then hash (List.ofFn (c.2 k))
            else hash (List.ofFn (c.2 k + c.1)))
        (fun k => k.elim0) j)
      i

private noncomputable def fullSimViewWord (hash : List Bool → Bool) (r x0 x1 : List Bool)
    (T : List (List Bool)) (s : List Bool) : List Bool :=
  let v0 : IKNPSenderViewWords := ⟨x0, x1, s, fullSimColumnsWord r T s⟩
  let v1 : IKNPReceiverViewWords :=
    ⟨r, T, fullSimMasksWord hash false r x0 x1 T s, fullSimMasksWord hash true r x0 x1 T s⟩
  encPi encBits fun i : (Finset.univ : Finset (Fin 2)) =>
    if i.val = 0 then encIKNPSenderViewWords v0 else encIKNPReceiverViewWords v1

private theorem iknpFullSim_viewWord_eq (hash : List Bool → Bool) (m : ℕ → ℕ) (n : ℕ)
    (x : (i : Fin 2) → (batchOTSpec (m n) Bool).Query () i)
    (s : BitString n) (T : Fin (m n) → BitString n) :
    fullSimViewWord hash (List.ofFn (x 1))
        (List.ofFn fun j => x 0 j false)
        (List.ofFn fun j => x 0 j true)
        (List.ofFn fun j => List.ofFn (T j)) (List.ofFn s) =
      encDPi (fun i : (Finset.univ : Finset (Fin 2)) => (iknpEncoding hash m).view.enc i)
        (fun i => (iknpEncoding hash m).view.rep n () i
          (Fin.cases
            (motive := fun i => PartyView ((batchOTSpec (m n) Bool).Query ()) (IKNPCoins n (m n))
              (iknpSchedule n (m n) Bool) i)
            (iknpSenderView (x 0) s fun col => iknpColumns (x 1) T col (s col))
            (fun j => Fin.cases
              (motive := fun j => PartyView ((batchOTSpec (m n) Bool).Query ()) (IKNPCoins n (m n))
                (iknpSchedule n (m n) Bool) j.succ)
              (iknpReceiverView (x 1) T fun k b =>
                x 0 k b ^^
                  if b = x 1 k then hash (List.ofFn (T k))
                  else hash (List.ofFn (T k + s)))
              (fun k => k.elim0) j)
            i.val)) := by
  dsimp only [batchOTSpec] at x
  dsimp only [fullSimViewWord]
  rw [encDPi_apply]
  refine congrArg (encPi encBits) (funext fun i => ?_)
  have hlen1 : (List.ofFn (x 1)).length = m n := List.length_ofFn
  have hget : ∀ {α : Type} (g : Fin (m n) → α) (d : α) (k : ℕ) (hk : k < m n),
      (List.ofFn g).getD k d = g ⟨k, hk⟩ := fun g d k hk => by
    erw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa [List.length_ofFn] using hk),
      Option.getD_some, List.getElem_ofFn]
  have hget_n : ∀ (v : BitString n) (i : ℕ) (hi : i < n),
      (List.ofFn v).getD i false = v ⟨i, hi⟩ := fun v i hi => by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa [List.length_ofFn] using hi),
      Option.getD_some, List.getElem_ofFn]
  obtain ⟨iv, hiv⟩ := i
  fin_cases iv
  · change _ = encIKNPSenderViewWords
        (iknpSenderViewWords (iknpSenderView (x 0) s fun col => iknpColumns (x 1) T col (s col)))
    refine congrArg encIKNPSenderViewWords ?_
    dsimp only [iknpSenderView, iknpSenderViewWords]
    simp only [IKNPSenderViewWords.mk.injEq, true_and]
    refine List.ext_getElem (by simp [fullSimColumnsWord]) fun i hi _ => ?_
    simp only [fullSimColumnsWord, List.length_map, List.length_range] at hi
    simp only [fullSimColumnsWord, List.getElem_map, List.getElem_range, List.getElem_ofFn, hlen1]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, fullSimColumnBit]
    erw [hget (fun k => List.ofFn (T k)) [] j hj, hget (x 1) false j hj]
    have hi' : i < n := by simpa only [List.length_ofFn] using hi
    rw [hget_n s i hi', hget_n (T ⟨j, hj⟩) i hi']
    rfl
  · change _ = encIKNPReceiverViewWords (iknpReceiverViewWords
        (iknpReceiverView (x 1) T fun k b =>
          x 0 k b ^^ if b = x 1 k then hash (List.ofFn (T k)) else hash (List.ofFn (T k + s))))
    refine congrArg encIKNPReceiverViewWords ?_
    dsimp only [iknpReceiverView, iknpReceiverViewWords]
    simp only [IKNPReceiverViewWords.mk.injEq, true_and]
    suffices hmask : ∀ flag : Bool,
        fullSimMasksWord hash flag (List.ofFn (x 1)) (List.ofFn fun j => x 0 j false)
            (List.ofFn fun j => x 0 j true) (List.ofFn fun j => List.ofFn (T j)) (List.ofFn s) =
          List.ofFn fun j =>
            x 0 j flag ^^
              if flag = x 1 j then hash (List.ofFn (T j)) else hash (List.ofFn (T j + s)) from
      ⟨hmask false, hmask true⟩
    intro flag
    dsimp only [fullSimMasksWord]
    refine List.ext_getElem (by simp [hlen1]) fun j hj _ => ?_
    simp only [List.length_map, List.length_range, hlen1] at hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, fullSimMask]
    erw [hget (x 1) false j hj, hget (fun k => x 0 k false) false j hj,
      hget (fun k => x 0 k true) false j hj, hget (fun k => List.ofFn (T k)) [] j hj]
    congr 1
    · cases flag <;> rfl
    · split_ifs
      · rfl
      · refine congrArg hash (List.ext_getElem (by simp) fun i hi _ => ?_)
        simp only [List.length_map, List.length_range] at hi
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        have hi' : i < n := by simpa only [List.length_ofFn] using hi
        rw [hget_n s i hi', hget_n (T ⟨j, hj⟩) i hi']
        rfl

/-- `iknpFullSim` is uniform strict PPT for `iknpEncoding hash m` whenever `hash` is polytime. -/
theorem isPPT_iknpFullSim (hash : List Bool → Bool) (m : ℕ → ℕ)
    (hh : ComputableInPolyTime hash encBits encBool) :
    (iknpFullSim hash m).IsPPT (iknpEncoding hash m) := by
  let E := iknpEncoding hash m
  let sender : (Finset.univ : Finset (Fin 2)) := ⟨0, Finset.mem_univ 0⟩
  let recv : (Finset.univ : Finset (Fin 2)) := ⟨1, Finset.mem_univ 1⟩
  have hpair : ComputableInPolyTime (fun x : SimInput (iknpFamily hash m) Finset.univ =>
      E.input.rep x.secParam x.desc 0 (x.inputs sender))
      (encSimInput E) (encProd encBits encBits) :=
    E.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E .id') sender
  have hr : ComputableInPolyTime (fun x : SimInput (iknpFamily hash m) Finset.univ =>
      E.input.rep x.secParam x.desc 1 (x.inputs recv)) (encSimInput E) encBits :=
    E.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E .id') recv
  have hprog : IsPPTOn (encSimInput E) encBits (fun x => do
      let s ← BitString.sampleList x.secParam
      let T ← OracleComp.replicate (E.input.rep x.secParam x.desc 1 (x.inputs recv)).length
        (BitString.sampleList x.secParam)
      let p := E.input.rep x.secParam x.desc 0 (x.inputs sender)
      let r := E.input.rep x.secParam x.desc 1 (x.inputs recv)
      pure (fullSimViewWord hash r p.1 p.2 T s)) := by
    have _ : ComputableInPolyTime (fun x : SimInput (iknpFamily hash m) Finset.univ =>
        (E.input.rep x.secParam x.desc 0 (x.inputs sender)).1) (encSimInput E) encBits :=
      hpair.fst'
    have _ : ComputableInPolyTime (fun x : SimInput (iknpFamily hash m) Finset.univ =>
        (E.input.rep x.secParam x.desc 0 (x.inputs sender)).2) (encSimInput E) encBits :=
      hpair.snd'
    have _ : ComputableInPolyTime
        (fun q : ((SimInput (iknpFamily hash m) Finset.univ × List Bool) × List (List Bool)) =>
          fullSimViewWord hash (E.input.rep q.1.1.secParam q.1.1.desc 1 (q.1.1.inputs recv))
            (E.input.rep q.1.1.secParam q.1.1.desc 0 (q.1.1.inputs sender)).1
            (E.input.rep q.1.1.secParam q.1.1.desc 0 (q.1.1.inputs sender)).2
            q.2 q.1.2)
        (encProd (encProd (encSimInput E) encBits) (encList encBits)) encBits :=
      (ComputableInPolyTime.pi fun i : (Finset.univ : Finset (Fin 2)) =>
        if h0 : i.val = 0 then by
          simp only [h0, ↓reduceIte]
          realize_ppt
        else by
          simp only [h0, ↓reduceIte]
          realize_ppt).encoding_comp
    realize_ppt
  refine isPPTOn_iff_encoded.mpr (hprog.congr fun ⟨n, d, xs, ys⟩ => ?_)
  have hlen : (E.input.rep n d 1 (xs recv)).length = m n := List.length_ofFn
  simp only [hlen, iknpFullSim, sampleIKNPCoins, ProbComp.eval_bind, ProbComp.eval_uniform,
    BitString.eval_sampleList, ProbComp.eval_replicate_sampleList, BitString.uniformList, pmf_norm]
  refine congrArg _ (funext fun s => congrArg _ (funext fun T => congrArg PMF.pure ?_))
  dsimp only [E, iknpEncoding, recv, sender]
  dsimp
  rw [List.map_ofFn]
  exact iknpFullSim_viewWord_eq hash m n (fun i => xs ⟨i, Finset.mem_univ i⟩) s T

private theorem eval_iknp_univ_realJoint (hash : List Bool → Bool) (m : ℕ → ℕ) (n : ℕ) (d : Unit)
    (x : (i : Fin 2) → (batchOTSpec (m n) Bool).Query () i) :
    ((iknpFamily hash m).protocol n d).realJoint (batchOTWorld n (BitString (m n)))
        Finset.univ x =
      (ProbComp.eval (sampleIKNPCoins n (m n))).map fun c =>
        (Finset.univ.restrict fun i =>
          ⟨x i, iknpCoins c i,
            Fin.cases
              (motive := fun i => (iknpSchedule n (m n) Bool).Received i)
              ((Round.deliverOracle (spec := batchOTSpec n (BitString (m n))) iknpRoleReversal
                  (batchOTAnswer fun sl =>
                    iknpQuery sl (x (iknpRoleReversal sl), iknpCoins c (iknpRoleReversal sl))) 0),
                (fun h => absurd h (by decide), ()))
              (fun j => Fin.cases
                (motive := fun j => (iknpSchedule n (m n) Bool).Received j.succ)
                ((fun sl hsl => Fin.cases
                    (motive := fun sl =>
                      iknpRoleReversal sl = 1 → (batchOTSpec n (BitString (m n))).Answer () sl)
                    (fun _ => ())
                    (fun j' => Fin.cases
                      (motive := fun j' =>
                        iknpRoleReversal j'.succ = 1 →
                          (batchOTSpec n (BitString (m n))).Answer () j'.succ)
                      (fun hj' => absurd hj' (by decide))
                      (fun k => k.elim0) j')
                    sl hsl),
                  fun _ => fun k b => x 0 k b ^^
                    (if b = x 1 k then hash (List.ofFn (c.2 k))
                      else hash (List.ofFn (c.2 k + c.1))), ())
                (fun k => k.elim0) j)
              i⟩,
          batchOTAnswer x) := by
  rw [Protocol.realJoint, Protocol.evalWith_eq]
  dsimp only [batchOTSpec] at x
  have hpi : ProbComp.eval
      (OracleComp.pi (iknpProtocol (CorrelationRobust.atLevel hash n (m n))).sampleCoins) =
      (ProbComp.eval (sampleIKNPCoins n (m n))).map iknpCoins := by
    simp only [OracleComp.pi_succ, OracleComp.pi_zero, iknpProtocol, sampleIKNPCoins, pmf_norm]
    refine congrArg _ (funext fun s => congrArg _ (funext fun T => congrArg PMF.pure ?_))
    funext i
    fin_cases i <;> rfl
  change ((ProbComp.eval (OracleComp.pi
      (iknpProtocol (CorrelationRobust.atLevel hash n (m n))).sampleCoins)).bind _).map
      (Prod.map Finset.univ.restrict id) = _
  rw [hpi, PMF.map_bind, PMF.bind_map]
  refine congrArg _ (funext fun c => ?_)
  dsimp only [iknpFamily, iknpProtocol, batchOTSpec]
  have hsteps : Steps.evalWith (.oracle iknpQuery (.message
      (iknpSend (CorrelationRobust.atLevel hash n (m n)))
      (.done (iknpOutput (CorrelationRobust.atLevel hash n (m n))))))
      (batchOTWorld n (BitString (m n))) (fun i => (x i, iknpCoins c i)) = PMF.pure fun i =>
      (Round.deliverOracle (spec := batchOTSpec n (BitString (m n))) iknpRoleReversal
        (batchOTAnswer fun sl =>
          iknpQuery sl (x (iknpRoleReversal sl), iknpCoins c (iknpRoleReversal sl))) i,
       Round.deliverMessage (iknpSend (CorrelationRobust.atLevel hash n (m n))
         ((x 0, iknpCoins c 0),
          Round.deliverOracle (spec := batchOTSpec n (BitString (m n))) iknpRoleReversal
            (batchOTAnswer fun sl =>
              iknpQuery sl (x (iknpRoleReversal sl), iknpCoins c (iknpRoleReversal sl))) 0)) i,
       ()) := by
    rw [Steps.evalWith_oracle]
    simp only [batchOTWorld, ProbComp.eval_pure, PMF.pure_bind, Steps.evalWith_message,
      Steps.evalWith_done, PMF.pure_map]
  change ((Steps.evalWith _ _ _).map _).map _ = _
  rw [hsteps, PMF.pure_map, PMF.pure_map]
  have hm : ∀ k b,
      (if b then iknpRows (fun i => iknpColumns (x 1 : Fin (m n) → Bool) c.2 i (c.1 i)) k + c.1
        else iknpRows (fun i => iknpColumns (x 1 : Fin (m n) → Bool) c.2 i (c.1 i)) k) =
        if b = (x 1 : Fin (m n) → Bool) k then c.2 k else c.2 k + c.1 := fun k b =>
    iknp_mask_input (x 1 : Fin (m n) → Bool) c.2 c.1 k b
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · obtain ⟨iv, hiv⟩ := i
    fin_cases iv
    · refine PartyView.ext rfl rfl (Prod.ext (Round.received_oracle_ext fun sl hsl => ?_)
        (Prod.ext (Round.received_message_ext fun h => absurd h (by simp)) rfl))
      fin_cases sl <;> [exact absurd hsl (by simp [iknpRoleReversal]); rfl]
    · refine PartyView.ext rfl rfl (Prod.ext (Round.received_oracle_ext fun sl hsl => ?_)
        (Prod.ext (Round.received_message_ext fun _ => ?_) rfl))
      · fin_cases sl <;> [rfl; exact absurd hsl (by simp [iknpRoleReversal])]
      · funext k b
        change iknpMasked (CorrelationRobust.atLevel hash n (m n))
            (x 0 : Fin (m n) → Bool → Bool) c.1
            (fun i => iknpColumns (x 1 : Fin (m n) → Bool) c.2 i (c.1 i)) k b =
          (x 0 : Fin (m n) → Bool → Bool) k b +
            if b = (x 1 : Fin (m n) → Bool) k then CorrelationRobust.atLevel hash n (m n) k (c.2 k)
            else CorrelationRobust.atLevel hash n (m n) k (c.2 k + c.1)
        dsimp only [iknpMasked]
        rw [hm, apply_ite (CorrelationRobust.atLevel hash n (m n) k)]
  · fin_cases i
    · rfl
    · funext k
      change iknpMasked (CorrelationRobust.atLevel hash n (m n))
          (x 0 : Fin (m n) → Bool → Bool) c.1
          (fun i => iknpColumns (x 1 : Fin (m n) → Bool) c.2 i (c.1 i)) k
          ((x 1 : Fin (m n) → Bool) k) -
        CorrelationRobust.atLevel hash n (m n) k (c.2 k) =
          (x 0 : Fin (m n) → Bool → Bool) k ((x 1 : Fin (m n) → Bool) k)
      dsimp only [iknpMasked]
      rw [hm, ite_eq_left_iff.mpr (absurd rfl), add_sub_cancel_right]

/-- When both parties are corrupted (`Finset.univ`), `iknpFullSim` reproduces `iknpFamily`'s real
joint law identically. -/
theorem idealJoint_iknp_univ (hash : List Bool → Bool) (m : ℕ → ℕ) (n : ℕ) (d : Unit)
    (x : (i : Fin 2) → (batchOTSpec (m n) Bool).Query () i) :
    ProbComp.eval (idealJoint (batchOTFunctionality (m n) Bool) Finset.univ
        (iknpFullSim hash m n d) x) =
      ((iknpFamily hash m).protocol n d).realJoint (batchOTWorld n (BitString (m n)))
        Finset.univ x := by
  rw [eval_iknp_univ_realJoint]
  simp only [idealJoint, batchOTFunctionality, Functionality.ofDeterministic, iknpFullSim,
    sampleIKNPCoins, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind,
    PMF.bind_bind, PMF.map_bind, PMF.pure_map]
  refine congrArg _ (funext fun s => congrArg _ (funext fun T => congrArg PMF.pure ?_))
  refine Prod.ext (funext fun i => ?_) rfl
  obtain ⟨iv, hiv⟩ := i
  fin_cases iv
  · refine PartyView.ext rfl rfl (Prod.ext (Round.received_oracle_ext fun sl hsl => ?_) rfl)
    fin_cases sl <;> [exact absurd hsl (by simp [iknpRoleReversal]); rfl]
  · refine PartyView.ext rfl rfl (Prod.ext (Round.received_oracle_ext fun sl hsl => ?_) rfl)
    fin_cases sl <;> [rfl; exact absurd hsl (by simp [iknpRoleReversal])]

/-- **Unconditional `0`-error full-coalition (`Finset.univ`) concrete security** of
`iknpFamily hash m` against any environment resource predicate `Within` when `hash` is polytime. -/
theorem iknpFamily_univ_semiHonestWithin {Resource : Type*} (hash : List Bool → Bool)
    (m : ℕ → ℕ) (hh : ComputableInPolyTime hash encBits encBool)
    (Within : ℕ → Resource → Environment (iknpFamily hash m) Finset.univ → Prop) :
    (iknpFamily hash m).SemiHonestWithin (fun n _ => batchOTWorld n (BitString (m n)))
      (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) Finset.univ
      (iknpEncoding hash m) Within (fun _ _ => 0) :=
  ProtocolFamily.SemiHonestWithin.of_perfect (isPPT_iknpFullSim hash m hh) Within
    (idealJoint_iknp_univ hash m)

/-- Conditional reduction step helper for `iknpFamily hash m` against a corrupted receiver (`{1}`),
**not** a cited standalone security theorem (`#5293`, `#6045`): transfers a caller-supplied
`(WithinCR, εCR)` correlation-robustness bound with `0` statistical loss via `iknpReceiverToCR`
assuming `hMap`. Prefer `iknpFamily_receiver_indistinguishableWithin_of_controlWithin` for
unconditional finite-control bounds without `hMap`. -/
theorem iknpFamily_receiver_indistinguishableWithin_of_reduction {OTRes CRRes : Type*}
    (hash : List Bool → Bool) (m : ℕ → ℕ)
    {WithinOT : ℕ → OTRes → Environment (iknpFamily hash m) {1} → Prop}
    {WithinCR : ℕ → CRRes → CorrelationRobust.Distinguisher m → Prop}
    {εCR : ℕ → CRRes → ℝ≥0} (mapRes : ℕ → OTRes → CRRes)
    (hCR : Game.IndistinguishableWithin
      (fun (D : CorrelationRobust.Distinguisher m) k =>
        CorrelationRobust.realGame (CorrelationRobust.atLevel hash k (m k)) (D k))
      (fun D k => CorrelationRobust.idealGame (D k)) WithinCR εCR)
    (hMap : ∀ k r Z, WithinOT k r Z → WithinCR k (mapRes k r) (iknpReceiverToCR hash m Z)) :
    Game.IndistinguishableWithin
      ((iknpFamily hash m).realGame (fun n _ => batchOTWorld n (BitString (m n)))
        (fun _ => PMF.pure ()) {1})
      ((iknpFamily hash m).idealGame (fun n _ => batchOTFunctionality (m n) Bool)
        (fun _ => PMF.pure ()) {1}
        fun k _ => iknpReceiverSim (CorrelationRobust.atLevel hash k (m k)))
      WithinOT (fun k r => εCR k (mapRes k r)) := by
  intro k r Z hZ
  rw [realGame_iknp_receiver_eq, idealGame_iknp_receiver_eq]
  exact hCR k (mapRes k r) (iknpReceiverToCR hash m Z) (hMap k r Z hZ)

/-- Conditional `ProtocolFamily.SemiHonestWithin` reduction step helper for `iknpFamily hash m`
against a corrupted receiver (`{1}`), **not** a cited standalone security theorem (`#5293`,
`#6045`): pairs `isPPT_iknpReceiverSim` (under `ComputableInPolyTime hash encBits encBool`) with
`iknpFamily_receiver_indistinguishableWithin_of_reduction`. Prefer
`iknpFamily_receiver_semiHonestWithin_of_controlWithin` for unconditional finite-control bounds
without `hMap`. -/
theorem iknpFamily_receiver_semiHonestWithin_of_reduction {OTRes CRRes : Type*}
    (hash : List Bool → Bool) (m : ℕ → ℕ)
    (hh : ComputableInPolyTime hash encBits encBool)
    {WithinOT : ℕ → OTRes → Environment (iknpFamily hash m) {1} → Prop}
    {WithinCR : ℕ → CRRes → CorrelationRobust.Distinguisher m → Prop}
    {εCR : ℕ → CRRes → ℝ≥0} (mapRes : ℕ → OTRes → CRRes)
    (hCR : Game.IndistinguishableWithin
      (fun (D : CorrelationRobust.Distinguisher m) k =>
        CorrelationRobust.realGame (CorrelationRobust.atLevel hash k (m k)) (D k))
      (fun D k => CorrelationRobust.idealGame (D k)) WithinCR εCR)
    (hMap : ∀ k r Z, WithinOT k r Z → WithinCR k (mapRes k r) (iknpReceiverToCR hash m Z)) :
    (iknpFamily hash m).SemiHonestWithin (fun n _ => batchOTWorld n (BitString (m n)))
      (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {1} (iknpEncoding hash m)
      WithinOT (fun k r => εCR k (mapRes k r)) :=
  ⟨fun k _ => iknpReceiverSim (CorrelationRobust.atLevel hash k (m k)),
    isPPT_iknpReceiverSim hash m hh,
    iknpFamily_receiver_indistinguishableWithin_of_reduction hash m mapRes hCR hMap⟩

end FamilyAndControl

/-! ### 3. Adversary-independent finite-control lift for `iknpReceiverToCR` -/

section ControlLift

private def iknpPadBits (len : ℕ) (ws : List Bool) : List Bool :=
  ws.take len ++ List.replicate (len - ws.length) false

private theorem iknpPadBits_length (len : ℕ) (ws : List Bool) :
    (iknpPadBits len ws).length = len := by
  simp [iknpPadBits]
  omega

private theorem iknpPadBits_eq_ofFn {len : ℕ} (ws : List Bool) :
    List.ofFn (fun j : Fin len => ws.getD j.val false) = iknpPadBits len ws := by
  refine List.ext_getElem (by simp [iknpPadBits_length]) fun j hj _ => ?_
  rw [List.length_ofFn] at hj
  simp only [List.getElem_ofFn, iknpPadBits]
  by_cases hlt : j < ws.length
  · rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
    simp [List.getD_eq_getElem?_getD, hlt]
  · rw [List.getElem_append_right (by simp [List.length_take]; omega), List.getElem_replicate]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_not_gt hlt)]

@[local fun_prop]
private theorem iknpPadBits_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {len : γ → ℕ} {ws : γ → List Bool}
    (hlen : ComputableInPolyTime len enc encUnary) (hws : ComputableInPolyTime ws enc encBits) :
    ComputableInPolyTime (fun c => iknpPadBits (len c) (ws c)) enc encBits := by
  realize_ppt [iknpPadBits]

private def iknpRedMask (b rj xj wj hj : Bool) : Bool :=
  xj ^^ (if b = rj then hj else wj)

private def iknpChosenBit (rj x0j x1j _ : Bool) : Bool :=
  if rj then x1j else x0j

private def iknpBitsZipWith4 (g : Bool → Bool → Bool → Bool → Bool) (a b c e : List Bool) :
    List Bool :=
  ((a.zip b).zip (c.zip e)).map fun ((x, y), (z, w)) => g x y z w

private theorem iknpBitsZipWith4_ofFn {count : ℕ} (g : Bool → Bool → Bool → Bool → Bool)
    (a b c e : Fin count → Bool) :
    iknpBitsZipWith4 g (List.ofFn a) (List.ofFn b) (List.ofFn c) (List.ofFn e) =
      List.ofFn fun j => g (a j) (b j) (c j) (e j) := by
  refine List.ext_getElem (by simp [iknpBitsZipWith4]) fun j h₁ h₂ => ?_
  simp [iknpBitsZipWith4]

@[local fun_prop]
private theorem iknpBitsZipWith4_polyTime (g : Bool → Bool → Bool → Bool → Bool) {γ : Type}
    {enc : γ ↪ List Bool} {a b c e : γ → List Bool}
    (ha : ComputableInPolyTime a enc encBits) (hb : ComputableInPolyTime b enc encBits)
    (hc : ComputableInPolyTime c enc encBits) (he : ComputableInPolyTime e enc encBits) :
    ComputableInPolyTime (fun x => iknpBitsZipWith4 g (a x) (b x) (c x) (e x)) enc encBits := by
  have _ : ComputableInPolyTime (fun p : (Bool × Bool) × (Bool × Bool) => g p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encBool encBool) (encProd encBool encBool)) encBool :=
    ComputableInPolyTime.of_finite _
  realize_ppt [iknpBitsZipWith4]

private noncomputable def iknpPrepGuess (hash : List Bool → Bool) (m : ℕ → ℕ)
    (z : CorrelationRobust.Input m × (((i : Fin 2) → IKNPInputWords i) × List Bool)) :
    GuessInput (iknpFamily hash m) {1} :=
  let x := z.1
  let k := x.level
  let X : Fin (m k) → Bool → Bool :=
    fun j b => (if b then (z.2.1 0).2 else (z.2.1 0).1).getD j.val false
  let r : Fin (m k) → Bool := fun j => (z.2.1 1).getD j.val false
  let Y : Fin (m k) → Bool → Bool :=
    fun j b => X j b ^^ if b = r j then hash (List.ofFn (x.inputs j)) else x.outputs j
  ⟨k, (), z.2.2, singletonView (iknpReceiverView r x.inputs Y),
    batchOTAnswer (Fin.cases (motive := fun i => (batchOTSpec (m k) Bool).Query () i) X
      (fun _ => r))⟩

private noncomputable def iknpPrepGuessWords (hash : List Bool → Bool) (m : ℕ → ℕ)
    (z : CorrelationRobust.Input m × (((i : Fin 2) → IKNPInputWords i) × List Bool)) :
    ℕ × Unit × List Bool × List Bool × List Bool :=
  let x := z.1
  let k := x.level
  let t := List.ofFn fun j => List.ofFn (x.inputs j)
  let w := List.ofFn x.outputs
  let p0 := iknpPadBits t.length (z.2.1 0).1
  let p1 := iknpPadBits t.length (z.2.1 0).2
  let r := iknpPadBits t.length (z.2.1 1)
  (k, (), z.2.2,
    encPi encBits (fun _ : ({1} : Finset (Fin 2)) =>
      encIKNPReceiverViewWords
        ⟨r, t, iknpBitsZipWith4 (iknpRedMask false) r p0 w (t.map hash),
          iknpBitsZipWith4 (iknpRedMask true) r p1 w (t.map hash)⟩),
    encPi encBits fun i : Fin 2 =>
      Fin.cases (motive := fun _ => List Bool) (encUnit ())
        (fun _ => encBits (iknpBitsZipWith4 iknpChosenBit r p0 p1 r)) i)

private theorem iknpPrepGuessWords_polyTime (hash : List Bool → Bool) (m : ℕ → ℕ)
    (hh : ComputableInPolyTime hash encBits encBool) :
    ComputableInPolyTime (iknpPrepGuessWords hash m)
      (encProd (CorrelationRobust.encInput m)
        (encProd (encDPi (iknpEncoding hash m).input.enc) encBits))
      (encGuessInputFields (iknpEncoding hash m)) := by
  let E := iknpEncoding hash m
  let Z := CorrelationRobust.Input m × (((i : Fin 2) → IKNPInputWords i) × List Bool)
  let encZ := encProd (CorrelationRobust.encInput m) (encProd (encDPi E.input.enc) encBits)
  have ht : ComputableInPolyTime (fun z : Z => List.ofFn fun j => List.ofFn (z.1.inputs j))
      encZ (encList encBits) :=
    (CorrelationRobust.encInput_inputs_polyTime m (.fst _ _)).of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun z : Z => List.ofFn z.1.outputs) encZ encBits :=
    CorrelationRobust.encInput_outputs_polyTime m (.fst _ _)
  have _ : ComputableInPolyTime (fun z : Z => (z.2.1 0).1) encZ encBits :=
    ((ComputableInPolyTime.dpi_apply (fun i => E.input.enc i) 0).comp
      ((ComputableInPolyTime.fst _ _).comp (.snd _ _))).fst'
  have _ : ComputableInPolyTime (fun z : Z => (z.2.1 0).2) encZ encBits :=
    ((ComputableInPolyTime.dpi_apply (fun i => E.input.enc i) 0).comp
      ((ComputableInPolyTime.fst _ _).comp (.snd _ _))).snd'
  have _ : ComputableInPolyTime (fun z : Z => z.2.1 1) encZ encBits :=
    (ComputableInPolyTime.dpi_apply (fun i => E.input.enc i) 1).comp
      ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
  have hp0 : ComputableInPolyTime (fun z : Z =>
      iknpPadBits (List.ofFn fun j => List.ofFn (z.1.inputs j)).length (z.2.1 0).1)
      encZ encBits := by realize_ppt
  have hp1 : ComputableInPolyTime (fun z : Z =>
      iknpPadBits (List.ofFn fun j => List.ofFn (z.1.inputs j)).length (z.2.1 0).2)
      encZ encBits := by realize_ppt
  have hr : ComputableInPolyTime (fun z : Z =>
      iknpPadBits (List.ofFn fun j => List.ofFn (z.1.inputs j)).length (z.2.1 1))
      encZ encBits := by realize_ppt
  have hview : ComputableInPolyTime (fun z : Z =>
      encPi encBits (fun _ : ({1} : Finset (Fin 2)) =>
        encIKNPReceiverViewWords ⟨iknpPadBits (List.ofFn fun j => List.ofFn (z.1.inputs j)).length
            (z.2.1 1),
          List.ofFn fun j => List.ofFn (z.1.inputs j),
          iknpBitsZipWith4 (iknpRedMask false)
            (iknpPadBits (List.ofFn fun j => List.ofFn (z.1.inputs j)).length (z.2.1 1))
            (iknpPadBits (List.ofFn fun j => List.ofFn (z.1.inputs j)).length (z.2.1 0).1)
            (List.ofFn z.1.outputs) ((List.ofFn fun j => List.ofFn (z.1.inputs j)).map hash),
          iknpBitsZipWith4 (iknpRedMask true)
            (iknpPadBits (List.ofFn fun j => List.ofFn (z.1.inputs j)).length (z.2.1 1))
            (iknpPadBits (List.ofFn fun j => List.ofFn (z.1.inputs j)).length (z.2.1 0).2)
            (List.ofFn z.1.outputs) ((List.ofFn fun j => List.ofFn (z.1.inputs j)).map hash)⟩))
      encZ encBits :=
    (ComputableInPolyTime.pi fun _ => (by realize_ppt : ComputableInPolyTime
      (fun z : Z => encIKNPReceiverViewWords ⟨_, _, _, _⟩) encZ encBits).encoding_comp)
      |>.encoding_comp
  have hout : ComputableInPolyTime (fun z : Z => encPi encBits fun i : Fin 2 =>
      Fin.cases (motive := fun _ => List Bool) (encUnit ()) (fun _ => encBits (iknpBitsZipWith4
        iknpChosenBit (iknpPadBits (List.ofFn fun j => List.ofFn (z.1.inputs j)).length (z.2.1 1))
        (iknpPadBits (List.ofFn fun j => List.ofFn (z.1.inputs j)).length (z.2.1 0).1)
        (iknpPadBits (List.ofFn fun j => List.ofFn (z.1.inputs j)).length (z.2.1 0).2)
        (iknpPadBits (List.ofFn fun j => List.ofFn (z.1.inputs j)).length (z.2.1 1)))) i)
      encZ encBits :=
    (ComputableInPolyTime.pi fun i => by
      fin_cases i
      · exact ComputableInPolyTime.const (encUnit ())
      · exact (iknpBitsZipWith4_polyTime iknpChosenBit hr hp0 hp1 hr).encoding_comp).encoding_comp
  exact (CorrelationRobust.encInput_level_polyTime m (.fst _ _)).prod
    ((ComputableInPolyTime.const ()).prod
      (((ComputableInPolyTime.snd _ _).comp (.snd _ _)).prod (hview.prod hout)))

private theorem iknpPrepGuess_enc_eq (hash : List Bool → Bool) (m : ℕ → ℕ)
    (z : CorrelationRobust.Input m × (((i : Fin 2) → IKNPInputWords i) × List Bool)) :
    encGuessInput (iknpEncoding hash m) (iknpPrepGuess hash m z) =
      encGuessInputFields (iknpEncoding hash m) (iknpPrepGuessWords hash m z) := by
  let E := iknpEncoding hash m
  dsimp only [IKNPInputWords] at z
  refine Eq.trans (encGuessInput_apply E (iknpPrepGuess hash m z))
    (congrArg (encGuessInputFields E) ?_)
  have htlen : (List.ofFn fun j => List.ofFn (z.1.inputs j)).length = m z.1.level :=
    List.length_ofFn
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))
  · refine Eq.trans (E.view.encCoalition_singleton z.1.level () 1 _) ?_
    refine congrArg (encPi encBits) (funext fun _ => congrArg encIKNPReceiverViewWords ?_)
    have hpad : ∀ (z0 : List Bool) (hi : Fin (m z.1.level) → BitString z.1.level),
        (List.ofFn fun j => List.ofFn (hi j)).length = m z.1.level →
        iknpPadBits (List.ofFn fun j => List.ofFn (hi j)).length z0 =
          List.ofFn fun j : Fin (m z.1.level) => z0.getD j.val false := fun z0 hi hl => by
      rw [hl]
      exact (iknpPadBits_eq_ofFn z0).symm
    have hwords : ∀ (z0 : List Bool × List Bool) (z1 : List Bool)
        (hi : Fin (m z.1.level) → BitString z.1.level) (ho : Fin (m z.1.level) → Bool)
        (hlen : (List.ofFn fun j => List.ofFn (hi j)).length = m z.1.level),
        iknpReceiverViewWords (iknpReceiverView (fun j => z1.getD j.val false) hi fun j b =>
          (if b then z0.2 else z0.1).getD j.val false ^^
            if b = z1.getD j.val false then hash (List.ofFn (hi j)) else ho j) =
          ⟨iknpPadBits (List.ofFn fun j => List.ofFn (hi j)).length z1,
           List.ofFn fun j => List.ofFn (hi j),
           iknpBitsZipWith4 (iknpRedMask false)
             (iknpPadBits (List.ofFn fun j => List.ofFn (hi j)).length z1)
             (iknpPadBits (List.ofFn fun j => List.ofFn (hi j)).length z0.1) (List.ofFn ho)
             ((List.ofFn fun j => List.ofFn (hi j)).map hash),
           iknpBitsZipWith4 (iknpRedMask true)
             (iknpPadBits (List.ofFn fun j => List.ofFn (hi j)).length z1)
             (iknpPadBits (List.ofFn fun j => List.ofFn (hi j)).length z0.2) (List.ofFn ho)
             ((List.ofFn fun j => List.ofFn (hi j)).map hash)⟩ := by
      intro z0 z1 hi ho hlen
      dsimp only [iknpReceiverViewWords, iknpReceiverView]
      rw [hpad z1 hi hlen, hpad z0.1 hi hlen, hpad z0.2 hi hlen, List.map_ofFn]
      congr 1 <;>
      · refine Eq.trans (congrArg List.ofFn (funext fun k => ?_))
          (iknpBitsZipWith4_ofFn (iknpRedMask _) _ _ _ _).symm
        cases z1.getD k.val false <;> rfl
    exact hwords (z.2.1 0) (z.2.1 1) z.1.inputs z.1.outputs htlen
  · change encPi encBits (fun i => E.output.enc i (E.output.rep (iknpPrepGuess hash m z).secParam
        (iknpPrepGuess hash m z).desc i ((iknpPrepGuess hash m z).outputs i))) = _
    refine congrArg (encPi encBits) (funext fun i => Fin.cases rfl (fun j => ?_) i)
    obtain rfl := Fin.fin_one_eq_zero j
    rw [Fin.cases_succ]
    refine congrArg encBits ?_
    have hchosen : ∀ (z0 : List Bool × List Bool) (z1 : List Bool),
        (List.ofFn fun k : Fin (m z.1.level) =>
          (if z1.getD k.val false then z0.2 else z0.1).getD k.val false) =
        iknpBitsZipWith4 iknpChosenBit
          (iknpPadBits (List.ofFn fun j => List.ofFn (z.1.inputs j)).length z1)
          (iknpPadBits (List.ofFn fun j => List.ofFn (z.1.inputs j)).length z0.1)
          (iknpPadBits (List.ofFn fun j => List.ofFn (z.1.inputs j)).length z0.2)
          (iknpPadBits (List.ofFn fun j => List.ofFn (z.1.inputs j)).length z1) := by
      intro z0 z1
      have hpad : ∀ ws, iknpPadBits (List.ofFn fun j => List.ofFn (z.1.inputs j)).length ws =
          List.ofFn fun j : Fin (m z.1.level) => ws.getD j.val false := fun ws => by
        rw [htlen]; exact (iknpPadBits_eq_ofFn ws).symm
      rw [hpad z1, hpad z0.1, hpad z0.2]
      refine Eq.trans (congrArg List.ofFn (funext fun k => ?_))
        (iknpBitsZipWith4_ofFn iknpChosenBit _ _ _ _).symm
      cases z1.getD k.val false <;> rfl
    exact hchosen (z.2.1 0) (z.2.1 1)

private theorem iknpPrepGuess_polyTime (hash : List Bool → Bool) (m : ℕ → ℕ)
    (hh : ComputableInPolyTime hash encBits encBool) :
    ComputableInPolyTime (iknpPrepGuess hash m)
      (encProd (CorrelationRobust.encInput m)
        (encProd (encDPi (iknpEncoding hash m).input.enc) encBits))
      (encGuessInput (iknpEncoding hash m)) :=
  (iknpPrepGuessWords_polyTime hash m hh).of_enc_eq (iknpPrepGuess_enc_eq hash m)

/-- Step schedule achieved by lifting a two-stage `WithinIKNPControl` environment through
`iknpReceiverToCR` with reduction constants `(c₁, d₁, c₂, d₂, c₃, d₃)`. -/
@[expose] def iknpCRSteps (c₁ d₁ c₂ d₂ c₃ d₃ : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  ControlTime.seqTime
    (fun len => ControlTime.gluePoly c₂ d₂ len + ControlTime.prepareSteps c₁ d₁ t len)
    (ControlTime.prepareSteps c₃ d₃ t)

/-- Polynomial closure of `iknpCRSteps`. -/
theorem polynomiallyBounded_iknpCRSteps {c₁ d₁ c₂ d₂ c₃ d₃ : ℕ} {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (iknpCRSteps c₁ d₁ c₂ d₂ c₃ d₃ t) :=
  ControlTime.polynomiallyBounded_seqTime
    ((ControlTime.polynomiallyBounded_gluePoly c₂ d₂).add
      (ControlTime.polynomiallyBounded_prepareSteps ht))
    (ControlTime.polynomiallyBounded_prepareSteps ht)

/-- Finite-control profile lifted across `iknpReceiverToCR` with fixed additive tape/state
overheads `(kGlue, sGlue)` (and doubled environment `tapes`/`states`) and polynomial step schedule
`iknpCRSteps`. -/
@[expose] def iknpCRControlProfile (kGlue sGlue c₁ d₁ c₂ d₂ c₃ d₃ : ℕ)
    (B : ControlTime.ControlProfile) : ControlTime.ControlProfile where
  tapes := 2 * B.tapes + kGlue
  states := 2 * B.states + sGlue
  profile := iknpCRSteps c₁ d₁ c₂ d₂ c₃ d₃ B.profile

private theorem eval_iknpReceiverToCR_eq (hash : List Bool → Bool) (m : ℕ → ℕ)
    (Z : Environment (iknpFamily hash m) {1}) (x : CorrelationRobust.Input m) :
    (ProbComp.eval ((fun c =>
        ((fun i => (iknpEncoding hash m).input.rep x.level () i (c.inputs i)), c.state)) <$>
        Z.choose x.level ())).bind
      (fun y => ProbComp.eval
        (let g := iknpPrepGuess hash m (x, y)
         Z.guess g.secParam g.desc g.state (g.views, g.outputs))) =
      ProbComp.eval (iknpReceiverToCR hash m Z x.level (x.inputs, x.outputs)) := by
  simp only [iknpReceiverToCR, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def]
  refine congrArg _ (funext fun c => ?_)
  dsimp only [iknpFamily, iknpProtocol, batchOTSpec] at c
  dsimp only [iknpPrepGuess, iknpReduction, batchOTSpec]
  have hr0 : (iknpEncoding hash m).input.rep x.level () 0 (c.inputs 0) =
      (List.ofFn fun j => c.inputs 0 j false, List.ofFn fun j => c.inputs 0 j true) := rfl
  have hr1 : (iknpEncoding hash m).input.rep x.level () 1 (c.inputs 1) =
      List.ofFn (c.inputs 1) := rfl
  simp only [hr0, hr1]
  have hget : ∀ (f : Fin (m x.level) → Bool) (j : Fin (m x.level)),
      (List.ofFn f).getD j.val false = f j := fun f j => by
    erw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by erw [List.length_ofFn]; exact j.isLt),
      Option.getD_some, List.getElem_ofFn]
  refine congrArg (fun g => ProbComp.eval (Z.guess x.level () c.state g))
    (Prod.ext (congrArg singletonView ?_) ?_)
  · refine PartyView.ext (funext fun j => hget (c.inputs 1) j) rfl
      (Prod.ext rfl (Prod.ext (Round.received_message_ext fun _ => ?_) rfl))
    funext j b
    have hx0 : (if b then List.ofFn fun j => c.inputs 0 j true
        else List.ofFn fun j => c.inputs 0 j false).getD j.val false = c.inputs 0 j b := by
      cases b <;> exact hget _ j
    change ((if b then List.ofFn fun j => c.inputs 0 j true
        else List.ofFn fun j => c.inputs 0 j false).getD j.val false ^^
      if b = (List.ofFn (c.inputs 1)).getD j.val false then hash (List.ofFn (x.inputs j))
      else x.outputs j) =
      (c.inputs 0 j b ^^ if b = c.inputs 1 j then hash (List.ofFn (x.inputs j)) else x.outputs j)
    rw [hx0, hget (c.inputs 1) j]
  · refine funext (Fin.cases rfl (fun k => ?_))
    obtain rfl := Fin.fin_one_eq_zero k
    funext j
    dsimp only [singletonView]
    have hl : batchOTAnswer (fun i => Fin.cases
        (fun j b => (if b then List.ofFn fun j => c.inputs 0 j true
          else List.ofFn fun j => c.inputs 0 j false).getD j.val false)
        (fun _ j => (List.ofFn (c.inputs 1)).getD j.val false) i) (Fin.succ 0) j =
        (if (List.ofFn (c.inputs 1)).getD j.val false then
          (List.ofFn fun j => c.inputs 0 j true).getD j.val false
        else (List.ofFn fun j => c.inputs 0 j false).getD j.val false) := by
      dsimp only [batchOTAnswer]
      exact apply_ite (fun ls : List Bool => ls.getD j.val false) _ _ _
    have hr : batchOTAnswer c.inputs (Fin.succ 0) j = c.inputs 0 j (c.inputs 1 j) := rfl
    rw [hl, hr]
    erw [hget (c.inputs 1) j]
    cases c.inputs 1 j
    · exact hget (fun j => c.inputs 0 j false) j
    · exact hget (fun j => c.inputs 0 j true) j

/-- **Adversary-independent finite-control lift for `iknpReceiverToCR`:** whenever `hash` is
computable in polynomial time, fixed constants `(kGlue, sGlue, c₁, d₁, c₂, d₂, c₃, d₃)`
(independent of `Z`, `B`, and `n`) map every `WithinIKNPControl hash m {1} n B Z` environment to
`WithinCRControl m n (iknpCRControlProfile kGlue sGlue c₁ d₁ c₂ d₂ c₃ d₃ B)
  (iknpReceiverToCR hash m Z)`. -/
theorem exists_withinControlProfile_iknpReceiverToCR (hash : List Bool → Bool) (m : ℕ → ℕ)
    (hh : ComputableInPolyTime hash encBits encBool) :
    ∃ kGlue sGlue c₁ d₁ c₂ d₂ c₃ d₃ : ℕ,
      1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧ 1 ≤ c₃ ∧ 1 ≤ d₃ ∧
      ∀ (n : ℕ) (B : ControlTime.ControlProfile) (Z : Environment (iknpFamily hash m) {1}),
        WithinIKNPControl hash m {1} n B Z →
        WithinCRControl m n (iknpCRControlProfile kGlue sGlue c₁ d₁ c₂ d₂ c₃ d₃ B)
          (iknpReceiverToCR hash m Z) := by
  let E := iknpEncoding hash m
  have hprep1 : ComputableInPolyTime (fun x : CorrelationRobust.Input m => (x.level, ()))
      (CorrelationRobust.encInput m) (encProd encUnary E.desc) :=
    (CorrelationRobust.encInput_level_polyTime m .id').prod (.const ())
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hstage1⟩ := ControlTime.exists_prepare_controlTime hprep1
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hkeep⟩ :=
    ControlTime.exists_keep_controlTime (@ComputableInPolyTime.id' _ (CorrelationRobust.encInput m))
  obtain ⟨k₃, s₃, c₃, d₃, hc₃, hd₃, hstage2⟩ :=
    ControlTime.exists_prepare_controlTime (iknpPrepGuess_polyTime hash m hh)
  refine ⟨k₁ + k₂ + k₃ + 6,
    s₁ + s₂ + s₃ + ControlTime.compOverheadStates + ControlTime.compOverheadStates +
      ControlTime.compOverheadStates,
    c₁, d₁, c₂, d₂, c₃, d₃, hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, fun n B Z hZ => ?_⟩
  let t1 : ℕ → ℕ := fun len =>
    ControlTime.gluePoly c₂ d₂ len + ControlTime.prepareSteps c₁ d₁ B.profile len
  have h1 : ComputesInControlTimeOn (CorrelationRobust.encInput m)
      (encProd (CorrelationRobust.encInput m) (encProd (encDPi E.input.enc) encBits))
      (k₂ + (B.tapes + k₁ + 2)) (s₂ + (s₁ + B.states + ControlTime.compOverheadStates))
      (fun a => t1 ((CorrelationRobust.encInput m) a).length)
      (fun a => (fun b => (a, b)) <$>
        ((fun c => ((fun i => E.input.rep a.level () i (c.inputs i)), c.state)) <$>
          Z.choose a.level ())) :=
    hkeep (hstage1 hZ.1)
  have hcomb := h1.bind_seqTime (ControlTime.prepareSteps_mono c₃ d₃ B.profile) (hstage2 hZ.2)
  refine (hcomb.mono ?_ ?_ fun _ => le_rfl).congr fun x => ?_
  · dsimp only [iknpCRControlProfile]; omega
  · dsimp only [iknpCRControlProfile]; omega
  · dsimp only [E, iknpEncoding]
    rw [ProbComp.eval_bind]
    nth_rw 1 [ProbComp.eval_map]
    rw [PMF.bind_map]
    exact eval_iknpReceiverToCR_eq hash m Z x

/-- **Finite-control concrete receiver privacy for `iknpFamily hash m`** without caller-supplied
reduction premises: any concrete `WithinCRControl` correlation-robustness bound `εCR` transfers to
`WithinIKNPControl hash m {1}` environments at `iknpCRControlProfile`. -/
theorem iknpFamily_receiver_indistinguishableWithin_of_controlWithin
    {hash : List Bool → Bool} (m : ℕ → ℕ)
    (hh : ComputableInPolyTime hash encBits encBool)
    {εCR : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hCR : Game.IndistinguishableWithin
      (fun (D : CorrelationRobust.Distinguisher m) k =>
        CorrelationRobust.realGame (CorrelationRobust.atLevel hash k (m k)) (D k))
      (fun D k => CorrelationRobust.idealGame (D k)) (WithinCRControl m) εCR) :
    ∃ kGlue sGlue c₁ d₁ c₂ d₂ c₃ d₃ : ℕ,
      1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧ 1 ≤ c₃ ∧ 1 ≤ d₃ ∧
      Game.IndistinguishableWithin
        ((iknpFamily hash m).realGame (fun n _ => batchOTWorld n (BitString (m n)))
          (fun _ => PMF.pure ()) {1})
        ((iknpFamily hash m).idealGame (fun n _ => batchOTFunctionality (m n) Bool)
          (fun _ => PMF.pure ()) {1}
          fun k _ => iknpReceiverSim (CorrelationRobust.atLevel hash k (m k)))
        (WithinIKNPControl hash m {1})
        (fun k B => εCR k (iknpCRControlProfile kGlue sGlue c₁ d₁ c₂ d₂ c₃ d₃ B)) := by
  obtain ⟨kG, sG, c₁, d₁, c₂, d₂, c₃, d₃, hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, hlift⟩ :=
    exists_withinControlProfile_iknpReceiverToCR hash m hh
  exact ⟨kG, sG, c₁, d₁, c₂, d₂, c₃, d₃, hc₁, hd₁, hc₂, hd₂, hc₃, hd₃,
    iknpFamily_receiver_indistinguishableWithin_of_reduction hash m _ hCR hlift⟩

/-- **Finite-control `ProtocolFamily.SemiHonestWithin` receiver security for `iknpFamily`:**
pairs `isPPT_iknpReceiverSim` with `iknpFamily_receiver_indistinguishableWithin_of_controlWithin`.
-/
theorem iknpFamily_receiver_semiHonestWithin_of_controlWithin
    {hash : List Bool → Bool} (m : ℕ → ℕ)
    (hh : ComputableInPolyTime hash encBits encBool)
    {εCR : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hCR : Game.IndistinguishableWithin
      (fun (D : CorrelationRobust.Distinguisher m) k =>
        CorrelationRobust.realGame (CorrelationRobust.atLevel hash k (m k)) (D k))
      (fun D k => CorrelationRobust.idealGame (D k)) (WithinCRControl m) εCR) :
    ∃ kGlue sGlue c₁ d₁ c₂ d₂ c₃ d₃ : ℕ,
      1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧ 1 ≤ c₃ ∧ 1 ≤ d₃ ∧
      (iknpFamily hash m).SemiHonestWithin (fun n _ => batchOTWorld n (BitString (m n)))
        (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {1}
        (iknpEncoding hash m) (WithinIKNPControl hash m {1})
        (fun k B => εCR k (iknpCRControlProfile kGlue sGlue c₁ d₁ c₂ d₂ c₃ d₃ B)) := by
  obtain ⟨kG, sG, c₁, d₁, c₂, d₂, c₃, d₃, hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, hind⟩ :=
    iknpFamily_receiver_indistinguishableWithin_of_controlWithin m hh hCR
  exact ⟨kG, sG, c₁, d₁, c₂, d₂, c₃, d₃, hc₁, hd₁, hc₂, hd₂, hc₃, hd₃,
    fun k _ => iknpReceiverSim (CorrelationRobust.atLevel hash k (m k)),
    isPPT_iknpReceiverSim hash m hh, hind⟩

/-- **Finite-control corrupted-receiver security under an imperfect base-OT world `W'`:** when
`W' n ()` is within `CloseTo _ _ (δ n)` of `batchOTWorld n (BitString (m n))`, concrete
`SemiHonestWithin` security transfers with additive error `εCR n (...) + δ n`. -/
theorem iknpFamily_receiver_semiHonestWithin_of_closeToWorld_controlWithin
    {hash : List Bool → Bool} (m : ℕ → ℕ)
    (hh : ComputableInPolyTime hash encBits encBool)
    (W' : WorldFamily (iknpFamily hash m)) (δ : ℕ → ℝ≥0)
    (hW : ∀ n q, CloseTo (ProbComp.eval (batchOTWorld n (BitString (m n)) () q))
      (ProbComp.eval (W' n () () q)) (δ n : ℝ≥0∞))
    {εCR : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hCR : Game.IndistinguishableWithin
      (fun (D : CorrelationRobust.Distinguisher m) k =>
        CorrelationRobust.realGame (CorrelationRobust.atLevel hash k (m k)) (D k))
      (fun D k => CorrelationRobust.idealGame (D k)) (WithinCRControl m) εCR) :
    ∃ kGlue sGlue c₁ d₁ c₂ d₂ c₃ d₃ : ℕ,
      1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧ 1 ≤ c₃ ∧ 1 ≤ d₃ ∧
      (iknpFamily hash m).SemiHonestWithin W'
        (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {1}
        (iknpEncoding hash m) (WithinIKNPControl hash m {1})
        (fun k B => εCR k (iknpCRControlProfile kGlue sGlue c₁ d₁ c₂ d₂ c₃ d₃ B) + δ k) := by
  obtain ⟨kG, sG, c₁, d₁, c₂, d₂, c₃, d₃, hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, hind⟩ :=
    iknpFamily_receiver_indistinguishableWithin_of_controlWithin m hh hCR
  refine ⟨kG, sG, c₁, d₁, c₂, d₂, c₃, d₃, hc₁, hd₁, hc₂, hd₂, hc₃, hd₃,
    fun k _ => iknpReceiverSim (CorrelationRobust.atLevel hash k (m k)),
    isPPT_iknpReceiverSim hash m hh, fun n B Z hZ => ?_⟩
  have hdiff : Game.advantage
      ((iknpFamily hash m).realGame W' (fun _ => PMF.pure ()) {1} Z n)
      ((iknpFamily hash m).realGame (fun n _ => batchOTWorld n (BitString (m n)))
        (fun _ => PMF.pure ()) {1} Z n) ≤ δ n := by
    simp only [ProtocolFamily.realGame, iknpFamily, Protocol.realJoint,
      PMF.monad_bind_eq_bind, PMF.pure_bind]
    let g1 : InputChoice (iknpFamily hash m) n () → Game := fun c =>
      (PMF.map (Prod.map ({1} : Finset (Fin 2)).restrict id)
        ((iknpProtocol (CorrelationRobust.atLevel hash n (m n))).evalWith (W' n ())
          c.inputs)).bind fun r => ProbComp.eval (Z.guess n () c.state r)
    let g2 : InputChoice (iknpFamily hash m) n () → Game := fun c =>
      (PMF.map (Prod.map ({1} : Finset (Fin 2)).restrict id)
        ((iknpProtocol (CorrelationRobust.atLevel hash n (m n))).evalWith
          (batchOTWorld n (BitString (m n))) c.inputs)).bind fun r =>
        ProbComp.eval (Z.guess n () c.state r)
    change Game.advantage ((ProbComp.eval (Z.choose n ())).bind g1)
      ((ProbComp.eval (Z.choose n ())).bind g2) ≤ δ n
    refine NNReal.coe_le_coe.mp
      (Game.advantage_bind_le (ProbComp.eval (Z.choose n ())) g1 g2 (ε := (δ n : ℝ)) fun c => ?_)
    have hct : CloseTo
        (PMF.map (Prod.map ({1} : Finset (Fin 2)).restrict id)
          ((iknpProtocol (CorrelationRobust.atLevel hash n (m n))).evalWith (W' n ()) c.inputs))
        (PMF.map (Prod.map ({1} : Finset (Fin 2)).restrict id)
          ((iknpProtocol (CorrelationRobust.atLevel hash n (m n))).evalWith
            (batchOTWorld n (BitString (m n))) c.inputs))
        (δ n : ℝ≥0∞) :=
      (iknp_evalWith_closeTo_of_closeToWorld (CorrelationRobust.atLevel hash n (m n))
        (W' n () : MultiOracleWorld (batchOTSpec n (BitString (m n))))
        (batchOTWorld n (BitString (m n))) c.inputs fun q => (hW n q).symm).map
        (Prod.map ({1} : Finset (Fin 2)).restrict id)
    have hle :=
      Game.advantage_bind_le_of_closeTo hct fun r => ProbComp.eval (Z.guess n () c.state r)
    exact hle
  refine (Game.advantage_triangle _
    ((iknpFamily hash m).realGame (fun n _ => batchOTWorld n (BitString (m n)))
      (fun _ => PMF.pure ()) {1} Z n) _).trans ?_
  exact (add_le_add hdiff (hind n B Z hZ)).trans_eq (add_comm _ _)

/-- **Finite-control corrupted-receiver security with a statistically close PPT simulator `S'`:**
replaces `iknpReceiverSim` by any PPT simulator `S'` within `δ n` advantage, adding `+ δ n`
via `SemiHonestWithin.of_close_sim`. -/
theorem iknpFamily_receiver_semiHonestWithin_of_closeSim_controlWithin
    {hash : List Bool → Bool} (m : ℕ → ℕ)
    (hh : ComputableInPolyTime hash encBits encBool)
    {S' : SimulatorFamily (iknpFamily hash m) {1}} (hS' : S'.IsPPT (iknpEncoding hash m))
    {δ : ℕ → ℝ≥0}
    (hclose : ∀ n d xI yI
      (k : ((i : ({1} : Finset (Fin 2))) →
        PartyView ((batchOTSpec (m n) Bool).Query ()) (IKNPCoins n (m n))
          (iknpSchedule n (m n) Bool) i) → Game),
      Game.advantage ((ProbComp.eval (iknpReceiverSim (CorrelationRobust.atLevel hash n (m n))
          xI yI)).bind k)
        ((ProbComp.eval (S' n d xI yI)).bind k) ≤ δ n)
    {εCR : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hCR : Game.IndistinguishableWithin
      (fun (D : CorrelationRobust.Distinguisher m) k =>
        CorrelationRobust.realGame (CorrelationRobust.atLevel hash k (m k)) (D k))
      (fun D k => CorrelationRobust.idealGame (D k)) (WithinCRControl m) εCR) :
    ∃ kGlue sGlue c₁ d₁ c₂ d₂ c₃ d₃ : ℕ,
      1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧ 1 ≤ c₃ ∧ 1 ≤ d₃ ∧
      (iknpFamily hash m).SemiHonestWithin (fun n _ => batchOTWorld n (BitString (m n)))
        (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {1}
        (iknpEncoding hash m) (WithinIKNPControl hash m {1})
        (fun k B => εCR k (iknpCRControlProfile kGlue sGlue c₁ d₁ c₂ d₂ c₃ d₃ B) + δ k) := by
  obtain ⟨kG, sG, c₁, d₁, c₂, d₂, c₃, d₃, hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, hind⟩ :=
    iknpFamily_receiver_indistinguishableWithin_of_controlWithin m hh hCR
  exact ⟨kG, sG, c₁, d₁, c₂, d₂, c₃, d₃, hc₁, hd₁, hc₂, hd₂, hc₃, hd₃,
    ProtocolFamily.SemiHonestWithin.of_close_sim hind hS'
      fun n _ xI yI k => hclose n () xI yI k⟩

/-- **Asymptotic recovery (`ProtocolFamily.SemiHonestSecure`):** concrete `WithinCRControl`
security whose error `εCR` is negligible along every polynomially bounded `ControlProfile`
recovers `SemiHonestSecure` against both `{0}` and `{1}` for `iknpFamily hash m`. -/
theorem iknpSemiHonestSecure_of_controlWithin {hash : List Bool → Bool} (m : ℕ → ℕ)
    (hh : ComputableInPolyTime hash encBits encBool)
    {εCR : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hCR : Game.IndistinguishableWithin
      (fun (D : CorrelationRobust.Distinguisher m) k =>
        CorrelationRobust.realGame (CorrelationRobust.atLevel hash k (m k)) (D k))
      (fun D k => CorrelationRobust.idealGame (D k)) (WithinCRControl m) εCR)
    (hneg : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun k => εCR k B) :
    (iknpFamily hash m).SemiHonestSecure (fun n _ => batchOTWorld n (BitString (m n)))
        (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {0}
        (iknpEncoding hash m) ∧
      (iknpFamily hash m).SemiHonestSecure (fun n _ => batchOTWorld n (BitString (m n)))
        (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {1}
        (iknpEncoding hash m) := by
  refine ⟨ProtocolFamily.SemiHonestSecure.of_perfect (isPPT_iknpSenderSim hash m)
    fun _ _ x => idealJoint_iknp_sender _ x, ?_⟩
  obtain ⟨kG, sG, c₁, d₁, c₂, d₂, c₃, d₃, _, _, _, _, _, _, hsw⟩ :=
    iknpFamily_receiver_semiHonestWithin_of_controlWithin m hh hCR
  refine hsw.semiHonestSecure_of_schedule
    (fun r : ℕ → ControlTime.ControlProfile =>
      ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧ r = fun _ => B)
    (fun Z hZ => by
      obtain ⟨B, hBpoly, hBZ⟩ := exists_withinIKNPControl_of_isPPT hZ
      exact ⟨fun _ => B, ⟨B, hBpoly, rfl⟩, Filter.Eventually.of_forall hBZ⟩)
    (by rintro _ ⟨B, hB, rfl⟩
        exact hneg (iknpCRControlProfile kG sG c₁ d₁ c₂ d₂ c₃ d₃ B)
          (polynomiallyBounded_iknpCRSteps hB))

end ControlLift

/-! ### 4. Parameter-regime and base-OT separations -/

section Separations

private theorem eval_uniform_bool_decide_eq (c : Bool) :
    (ProbComp.eval (ProbComp.uniform Bool)).map (fun b => decide (c = b)) =
      PMF.uniformOfFintype Bool := by
  ext out
  cases c <;> cases out <;> simp [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]

/-- Simple prefix-bit hash returning the first bit (`false` on empty input). -/
@[expose] def iknpHeadHash : List Bool → Bool := fun xs => xs.headD false

/-- `iknpHeadHash` is computable in polynomial time. -/
theorem iknpHeadHash_polyTime : ComputableInPolyTime iknpHeadHash encBits encBool :=
  ComputableInPolyTime.headD false

/-- Environment against `iknpFamily hash (fun _ => 1)` at `κ = 0`: samples uniform `b : Bool` as
the sender's unchosen bit `X 0 true` (`X 0 false = false`, `r = 0`), stores `[b]`, and tests
`y_{0,1} ^^ hash [] = b`. -/
@[expose] noncomputable def iknpZeroKappaEnv (hash : List Bool → Bool) :
    Environment (iknpFamily hash (fun _ => 1)) {1} where
  choose _ _ := do
    let b ← ProbComp.uniform Bool
    return ⟨Fin.cases (fun _ bit => if bit then b else false) (fun _ _ => false), [b]⟩
  guess k _ state r := pure (if k = 0 then
    let (_, msg, _) := (r.1 ⟨1, Finset.mem_singleton_self 1⟩).received
    decide ((msg rfl 0 true ^^ hash []) = state.headD false)
    else false)

/-- `iknpZeroKappaEnv hash` is uniform strict PPT for `iknpEncoding hash (fun _ => 1)`. -/
theorem isPPT_iknpZeroKappaEnv (hash : List Bool → Bool)
    (hh : ComputableInPolyTime hash encBits encBool) :
    (iknpZeroKappaEnv hash).IsPPT (iknpEncoding hash (fun _ => 1)) := by
  let E := iknpEncoding hash (fun _ => 1)
  refine ⟨?_, ?_⟩
  · have hprog : IsPPTOn (encProd encUnary E.desc) (encProd (encDPi E.input.enc) encBits)
        (fun _ => do
          let b ← ProbComp.uniform Bool
          pure (fun i : Fin 2 =>
              (Fin.cases (motive := fun i => E.input.Rep i)
                ([false], [b]) (fun _ => [false]) i : E.input.Rep i),
            [b])) := by
      realize_ppt
    refine hprog.congr fun ⟨k, _⟩ => ?_
    simp only [iknpZeroKappaEnv, ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm]
    refine congrArg _ (funext fun b => congrArg PMF.pure (Prod.ext ?_ rfl))
    funext i
    fin_cases i <;> rfl
  · let recv : ({1} : Finset (Fin 2)) := ⟨1, Finset.mem_singleton_self 1⟩
    have hv : ComputableInPolyTime (fun y : GuessInput (iknpFamily hash (fun _ => 1)) {1} =>
        E.view.rep y.secParam y.desc 1 (y.views recv)) (encGuessInput E) encIKNPReceiverViewWords :=
      E.view.encCoalition_apply_polyTime (encGuessInput_views_polyTime E .id') recv
    have _ : ComputableInPolyTime (fun y : GuessInput (iknpFamily hash (fun _ => 1)) {1} =>
        y.secParam) (encGuessInput E) encUnary :=
      encGuessInput_secParam_polyTime E .id'
    have _ : ComputableInPolyTime (fun y : GuessInput (iknpFamily hash (fun _ => 1)) {1} =>
        y.state) (encGuessInput E) encBits :=
      encGuessInput_state_polyTime E .id'
    have _ : ComputableInPolyTime (fun y : GuessInput (iknpFamily hash (fun _ => 1)) {1} =>
        (E.view.rep y.secParam y.desc 1 (y.views recv)).masked₁) (encGuessInput E) encBits := by
      realize_ppt
    have _ : ComputableInPolyTime (fun _ : Unit => hash []) encUnit encBool :=
      hh.comp (ComputableInPolyTime.const [])
    have _ : ComputableInPolyTime (fun p : (Bool × Bool) × Bool =>
        decide ((p.1.1 ^^ p.1.2) = p.2))
        (encProd (encProd encBool encBool) encBool) encBool :=
      ComputableInPolyTime.of_finite _
    have hprog : IsPPTOn (encGuessInput E) encBool (fun y =>
        pure (if y.secParam = 0 then
          decide (((E.view.rep y.secParam y.desc 1 (y.views recv)).masked₁.headD false ^^
            hash []) = y.state.headD false)
        else false)) := by
      realize_ppt
    refine hprog.congr fun y => ?_
    rcases y with ⟨k, ⟨⟩, state, views, outs⟩
    cases k with
    | zero =>
      simp only [iknpZeroKappaEnv, ↓reduceIte]
      rfl
    | succ k' => simp [iknpZeroKappaEnv]

private theorem realGame_iknpZeroKappa_eq (hash : List Bool → Bool) :
    (iknpFamily hash (fun _ => 1)).realGame (fun n _ => batchOTWorld n (BitString 1))
        (fun _ => PMF.pure ()) {1} (iknpZeroKappaEnv hash) 0 = PMF.pure true := by
  rw [realGame_iknp_receiver_eq]
  simp only [CorrelationRobust.realGame, iknpReceiverToCR, iknpZeroKappaEnv, iknpReduction,
    CorrelationRobust.atLevel, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.pure_bind, PMF.bind_bind, ↓reduceIte]
  have hpt : ∀ (b : Bool) (s : BitString 0) (t : Fin 1 → BitString 0),
      decide (((((if true = false then false else b) ^^
        if true = false then hash (List.ofFn (t 0))
          else hash (List.ofFn (t 0 + s)))) ^^ hash []) = b) = true := by
    intro b s t
    have h0 : List.ofFn (t 0 + s) = [] := List.ofFn_zero
    simp only [h0, Bool.true_eq_false, ↓reduceIte]
    cases b <;> cases hash [] <;> rfl
  refine (PMF.bind_congr_on_support _ _ _ fun s _ => ?_).trans (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ _ fun t _ => ?_).trans (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ _ fun b _ => ?_).trans (PMF.bind_const _ _)
  exact congrArg PMF.pure (hpt b s t)

/-- At `κ = 0`, for **any** `hash` and **any** simulator `S`, `iknpZeroKappaEnv hash` achieves exact
advantage `1 / 2` between `realGame` and `idealGame`. -/
theorem advantage_iknpZeroKappa_eq_half (hash : List Bool → Bool)
    (S : SimulatorFamily (iknpFamily hash (fun _ => 1)) {1}) :
    Game.advantage
      ((iknpFamily hash (fun _ => 1)).realGame (fun n _ => batchOTWorld n (BitString 1))
        (fun _ => PMF.pure ()) {1} (iknpZeroKappaEnv hash) 0)
      ((iknpFamily hash (fun _ => 1)).idealGame (fun _ _ => batchOTFunctionality 1 Bool)
        (fun _ => PMF.pure ()) {1} S (iknpZeroKappaEnv hash) 0) = 1 / 2 := by
  have hideal :
      (iknpFamily hash (fun _ => 1)).idealGame (fun _ _ => batchOTFunctionality 1 Bool)
          (fun _ => PMF.pure ()) {1} S (iknpZeroKappaEnv hash) 0 =
        PMF.uniformOfFintype Bool := by
    simp only [ProtocolFamily.idealGame, iknpZeroKappaEnv, eval_idealJoint, batchOTFunctionality,
      Functionality.ofDeterministic, ProbComp.eval_bind, ProbComp.eval_pure, ↓reduceIte]
    dsimp only [Bind.bind, Functor.map, PMF.map]
    simp only [PMF.bind_bind, Function.comp_apply, PMF.pure_bind, List.headD_cons]
    let q0 : (i : Fin 2) → (batchOTSpec 1 Bool).Query () i :=
      Fin.cases (motive := fun i => (batchOTSpec 1 Bool).Query () i)
        (fun _ _ => false) (fun _ _ => false)
    let a0 : (i : Fin 2) → (batchOTSpec 1 Bool).Answer () i :=
      Fin.cases (motive := fun i => (batchOTSpec 1 Bool).Answer () i) () (fun _ _ => false)
    have hsim : ∀ b : Bool,
        S 0 () (({1} : Finset (Fin 2)).restrict fun i =>
            Fin.cases (motive := fun i => (batchOTSpec 1 Bool).Query () i)
              (fun _ (bit : Bool) => if bit then b else false) (fun _ _ => false) i)
          (({1} : Finset (Fin 2)).restrict (batchOTAnswer fun i =>
            Fin.cases (motive := fun i => (batchOTSpec 1 Bool).Query () i)
              (fun _ (bit : Bool) => if bit then b else false) (fun _ _ => false) i)) =
          S 0 () (({1} : Finset (Fin 2)).restrict q0)
            (({1} : Finset (Fin 2)).restrict a0) := fun b => by
      have hidx : ({1} : Finset (Fin 2)).restrict (fun i => Fin.cases
          (motive := fun i => (batchOTSpec 1 Bool).Query () i)
          (fun _ (bit : Bool) => if bit then b else false) (fun _ _ => false) i) =
          ({1} : Finset (Fin 2)).restrict q0 := by
        funext ⟨iv, hiv⟩; obtain rfl := Finset.mem_singleton.mp hiv; rfl
      have hout : batchOTAnswer (fun i => Fin.cases
          (motive := fun i => (batchOTSpec 1 Bool).Query () i)
          (fun _ (bit : Bool) => if bit then b else false) (fun _ _ => false) i) = a0 := by
        refine funext (Fin.cases rfl (fun k => ?_))
        obtain rfl := Fin.fin_one_eq_zero k; rfl
      rw [hidx, hout]
    have hcongr : (ProbComp.eval (ProbComp.uniform Bool)).bind (fun b : Bool =>
        (ProbComp.eval (S 0 () (({1} : Finset (Fin 2)).restrict fun i => Fin.cases
          (motive := fun i => (batchOTSpec 1 Bool).Query () i)
          (fun _ (bit : Bool) => if bit then b else false) (fun _ _ => false) i)
          (({1} : Finset (Fin 2)).restrict (batchOTAnswer fun i => Fin.cases
          (motive := fun i => (batchOTSpec 1 Bool).Query () i)
          (fun _ (bit : Bool) => if bit then b else false) (fun _ _ => false) i)))).bind
        fun views => PMF.pure (decide
          (((views ⟨1, Finset.mem_singleton_self 1⟩).received.2.1 rfl 0 true ^^ hash []) = b))) =
      (ProbComp.eval (ProbComp.uniform Bool)).bind (fun b : Bool =>
        (ProbComp.eval (S 0 () (({1} : Finset (Fin 2)).restrict q0)
          (({1} : Finset (Fin 2)).restrict a0))).bind
        fun views => PMF.pure (decide
          (((views ⟨1, Finset.mem_singleton_self 1⟩).received.2.1 rfl 0 true ^^ hash []) = b))) :=
      PMF.bind_congr_on_support _ _ _ fun b _ => by rw [hsim b]
    erw [hcongr]
    rw [PMF.bind_comm]
    refine (PMF.bind_congr_on_support _ _ _ fun views _ => ?_).trans (PMF.bind_const _ _)
    exact (PMF.bind_pure_comp _ _).trans (eval_uniform_bool_decide_eq
      ((views ⟨1, Finset.mem_singleton_self 1⟩).received.2.1 rfl 0 true ^^ hash []))
  have hs1 : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  have hs2 : Game.succProbability (PMF.uniformOfFintype Bool) = 1 / 2 := by
    simp only [Game.succProbability, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    norm_num
  apply NNReal.coe_injective
  rw [Game.coe_advantage, realGame_iknpZeroKappa_eq hash, hideal, hs1, hs2]
  norm_num [Real.dist_eq]

/-- **Concrete `κ = 0` impossibility for `iknpFamily`:** for any `hash` and any resource
bound `ε` strictly below `1 / 2` at an admissible profile covering `iknpZeroKappaEnv`, no
`SemiHonestWithin` security holds at `κ = 0` (regardless of the simulator family). -/
theorem not_iknpFamily_zeroKappa_semiHonestWithin (hash : List Bool → Bool)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hlt : ∃ B : ControlTime.ControlProfile,
      WithinIKNPControl hash (fun _ => 1) {1} 0 B (iknpZeroKappaEnv hash) ∧ ε 0 B < 1 / 2) :
    ¬ (iknpFamily hash (fun _ => 1)).SemiHonestWithin
      (fun _ _ => batchOTWorld _ (BitString 1)) (fun _ _ => batchOTFunctionality 1 Bool)
      (fun _ => PMF.pure ()) {1} (iknpEncoding hash (fun _ => 1))
      (WithinIKNPControl hash (fun _ => 1) {1}) ε := by
  rintro ⟨S, _, hind⟩
  obtain ⟨B, hBZ, hB⟩ := hlt
  have hle := hind 0 B (iknpZeroKappaEnv hash) hBZ
  rw [advantage_iknpZeroKappa_eq_half] at hle
  exact not_le_of_gt hB hle

/-- `2`-query distinguisher breaking `iknpFamily iknpHeadHash (fun _ => 2)` at every `n`: chooses
two uniform unchosen sender bits `(b₀, b₁)`, sets `r = 0`, and checks whether
`(y_{0,1} ^^ y_{1,1} ^^ t₀[0] ^^ t₁[0]) = (b₀ ^^ b₁)` (eliminating `s[0]` when `1 ≤ n`). -/
@[expose] noncomputable def iknpPairParityEnv :
    Environment (iknpFamily iknpHeadHash (fun _ => 2)) {1} where
  choose _ _ := do
    let b0 ← ProbComp.uniform Bool
    let b1 ← ProbComp.uniform Bool
    return ⟨Fin.cases (fun j bit => if bit then (if j = 0 then b0 else b1) else false)
      (fun _ _ => false), [b0, b1]⟩
  guess n _ state r :=
    let v := r.1 ⟨1, Finset.mem_singleton_self 1⟩
    let (_, msg, _) := v.received
    let t0 := if h : 0 < n then (v.coins 0) ⟨0, h⟩ else false
    let t1 := if h : 0 < n then (v.coins 1) ⟨0, h⟩ else false
    pure (decide ((msg rfl 0 true ^^ msg rfl 1 true ^^ t0 ^^ t1) =
      (state.getD 0 false ^^ state.getD 1 false)))

/-- `iknpPairParityEnv` is uniform strict PPT for `iknpEncoding iknpHeadHash (fun _ => 2)`. -/
theorem isPPT_iknpPairParityEnv :
    iknpPairParityEnv.IsPPT (iknpEncoding iknpHeadHash (fun _ => 2)) := by
  let E := iknpEncoding iknpHeadHash (fun _ => 2)
  refine ⟨?_, ?_⟩
  · have hprog : IsPPTOn (encProd encUnary E.desc) (encProd (encDPi E.input.enc) encBits)
        (fun _ => do
          let b0 ← ProbComp.uniform Bool
          let b1 ← ProbComp.uniform Bool
          pure (fun i : Fin 2 =>
              (Fin.cases (motive := fun i => E.input.Rep i)
                ([false, false], [b0, b1]) (fun _ => [false, false]) i : E.input.Rep i),
            [b0, b1])) := by
      realize_ppt
    refine hprog.congr fun ⟨k, _⟩ => ?_
    simp only [iknpPairParityEnv, ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm]
    refine congrArg _ (funext fun b0 => congrArg _ (funext fun b1 => congrArg PMF.pure
      (Prod.ext ?_ rfl)))
    funext i
    fin_cases i <;> rfl
  · let recv : ({1} : Finset (Fin 2)) := ⟨1, Finset.mem_singleton_self 1⟩
    have hv : ComputableInPolyTime (fun y : GuessInput (iknpFamily iknpHeadHash (fun _ => 2)) {1} =>
        E.view.rep y.secParam y.desc 1 (y.views recv)) (encGuessInput E) encIKNPReceiverViewWords :=
      E.view.encCoalition_apply_polyTime (encGuessInput_views_polyTime E .id') recv
    have _ : ComputableInPolyTime (fun y : GuessInput (iknpFamily iknpHeadHash (fun _ => 2)) {1} =>
        y.state) (encGuessInput E) encBits :=
      encGuessInput_state_polyTime E .id'
    have _ : ComputableInPolyTime (fun y : GuessInput (iknpFamily iknpHeadHash (fun _ => 2)) {1} =>
        (E.view.rep y.secParam y.desc 1 (y.views recv)).rows) (encGuessInput E)
        (encList encBits) := by realize_ppt
    have _ : ComputableInPolyTime (fun y : GuessInput (iknpFamily iknpHeadHash (fun _ => 2)) {1} =>
        (E.view.rep y.secParam y.desc 1 (y.views recv)).masked₁) (encGuessInput E) encBits := by
      realize_ppt
    have _ : ComputableInPolyTime (fun p : (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) =>
        decide ((p.1.1.1 ^^ p.1.1.2 ^^ p.1.2.1 ^^ p.1.2.2) = (p.2.1 ^^ p.2.2)))
        (encProd (encProd (encProd encBool encBool) (encProd encBool encBool))
          (encProd encBool encBool)) encBool :=
      ComputableInPolyTime.of_finite _
    have hprog : IsPPTOn (encGuessInput E) encBool (fun y =>
        let vw := E.view.rep y.secParam y.desc 1 (y.views recv)
        let t0 := (vw.rows.getD 0 []).headD false
        let t1 := (vw.rows.getD 1 []).headD false
        let m0 := vw.masked₁.getD 0 false
        let m1 := vw.masked₁.getD 1 false
        pure (decide ((m0 ^^ m1 ^^ t0 ^^ t1) =
          (y.state.getD 0 false ^^ y.state.getD 1 false)))) := by
      realize_ppt
    refine hprog.congr fun ⟨k, ⟨⟩, state, views, outs⟩ => ?_
    simp only [iknpPairParityEnv, ProbComp.eval_pure]
    congr 1
    have hv1 : E.view.rep k () 1 (views recv) = iknpReceiverViewWords (views recv) := rfl
    have ht : ∀ j : Fin 2, ((E.view.rep k () 1 (views recv)).rows.getD j []).headD false =
        if h : 0 < k then ((views recv).coins j) ⟨0, h⟩ else false := fun j => by
      rw [hv1]
      dsimp only [iknpReceiverViewWords]
      fin_cases j <;> cases k with
      | zero => simp [List.getD_eq_getElem?_getD]
      | succ k' => simp [List.getD_eq_getElem?_getD, List.ofFn_succ]
    have hm : ∀ j : Fin 2, (E.view.rep k () 1 (views recv)).masked₁.getD j false =
        (views recv).received.2.1 rfl j true := fun j => by
      rw [hv1]
      dsimp only [iknpReceiverViewWords]
      fin_cases j <;> simp [List.getD_eq_getElem?_getD, List.ofFn_succ]
    erw [ht 0, ht 1, hm 0, hm 1]

private theorem realGame_iknpPairParity_eq (n : ℕ) :
    (iknpFamily iknpHeadHash (fun _ => 2)).realGame (fun _ _ => batchOTWorld _ (BitString 2))
        (fun _ => PMF.pure ()) {1} iknpPairParityEnv n = PMF.pure true := by
  rw [realGame_iknp_receiver_eq]
  simp only [CorrelationRobust.realGame, iknpReceiverToCR, iknpPairParityEnv, iknpReduction,
    CorrelationRobust.atLevel, iknpHeadHash, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  have hpt : ∀ (s : BitString n) (t : Fin 2 → BitString n) (b0 b1 : Bool),
      decide (((((if true = false then false else b0) ^^
          if true = false then List.headD (List.ofFn (t 0)) false
            else List.headD (List.ofFn (t 0 + s)) false) ^^
        ((if true = false then false else b1) ^^
          if true = false then List.headD (List.ofFn (t 1)) false
            else List.headD (List.ofFn (t 1 + s)) false) ^^
        (if h : 0 < n then t 0 ⟨0, h⟩ else false) ^^
        (if h : 0 < n then t 1 ⟨0, h⟩ else false))) = (b0 ^^ b1)) = true := by
    intro s t b0 b1
    cases n with
    | zero =>
      have h0 : List.ofFn (t 0 + s) = [] := List.ofFn_zero
      have h1 : List.ofFn (t 1 + s) = [] := List.ofFn_zero
      simp only [h0, h1, List.headD_nil, Bool.true_eq_false, ↓reduceIte, Nat.not_lt_zero,
        ↓reduceDIte]
      cases b0 <;> cases b1 <;> rfl
    | succ n' =>
      have h0 : List.headD (List.ofFn (t 0 + s)) false = (t 0 0 ^^ s 0) := by
        rw [List.ofFn_succ]; rfl
      have h1 : List.headD (List.ofFn (t 1 + s)) false = (t 1 0 ^^ s 0) := by
        rw [List.ofFn_succ]; rfl
      have ht00 : t 0 ⟨0, Nat.zero_lt_succ n'⟩ = t 0 0 := rfl
      have ht10 : t 1 ⟨0, Nat.zero_lt_succ n'⟩ = t 1 0 := rfl
      simp only [h0, h1, Bool.true_eq_false, ↓reduceIte, Nat.zero_lt_succ, ↓reduceDIte, ht00, ht10]
      cases b0 <;> cases b1 <;> cases t 0 0 <;> cases t 1 0 <;> cases s 0 <;> rfl
  refine (PMF.bind_congr_on_support _ _ _ fun s _ => ?_).trans (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ _ fun t _ => ?_).trans (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ _ fun b0 _ => ?_).trans (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ _ fun b1 _ => ?_).trans (PMF.bind_const _ _)
  exact congrArg PMF.pure (hpt s t b0 b1)

private theorem idealGame_iknpPairParity_eq (n : ℕ)
    (S : SimulatorFamily (iknpFamily iknpHeadHash (fun _ => 2)) {1}) :
    (iknpFamily iknpHeadHash (fun _ => 2)).idealGame (fun _ _ => batchOTFunctionality 2 Bool)
        (fun _ => PMF.pure ()) {1} S iknpPairParityEnv n =
      PMF.uniformOfFintype Bool := by
  simp only [ProtocolFamily.idealGame, iknpPairParityEnv, eval_idealJoint, batchOTFunctionality,
    Functionality.ofDeterministic, ProbComp.eval_bind, ProbComp.eval_pure]
  dsimp only [Bind.bind, Functor.map, PMF.map]
  simp only [PMF.bind_bind, Function.comp_apply, PMF.pure_bind, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  let q0 : (i : Fin 2) → (batchOTSpec 2 Bool).Query () i :=
    Fin.cases (motive := fun i => (batchOTSpec 2 Bool).Query () i)
      (fun _ _ => false) (fun _ _ => false)
  let a0 : (i : Fin 2) → (batchOTSpec 2 Bool).Answer () i :=
    Fin.cases (motive := fun i => (batchOTSpec 2 Bool).Answer () i) () (fun _ _ => false)
  have hsim : ∀ b0 b1 : Bool,
      S n () (({1} : Finset (Fin 2)).restrict fun i => Fin.cases
          (motive := fun i => (batchOTSpec 2 Bool).Query () i)
          (fun j (bit : Bool) => if bit then (if j = 0 then b0 else b1) else false)
          (fun _ _ => false) i)
        (({1} : Finset (Fin 2)).restrict (batchOTAnswer fun i => Fin.cases
          (motive := fun i => (batchOTSpec 2 Bool).Query () i)
          (fun j (bit : Bool) => if bit then (if j = 0 then b0 else b1) else false)
          (fun _ _ => false) i)) =
        S n () (({1} : Finset (Fin 2)).restrict q0)
          (({1} : Finset (Fin 2)).restrict a0) := fun b0 b1 => by
    have hidx : ({1} : Finset (Fin 2)).restrict (fun i => Fin.cases
        (motive := fun i => (batchOTSpec 2 Bool).Query () i)
        (fun j (bit : Bool) => if bit then (if j = 0 then b0 else b1) else false)
        (fun _ _ => false) i) = ({1} : Finset (Fin 2)).restrict q0 := by
      funext ⟨iv, hiv⟩; obtain rfl := Finset.mem_singleton.mp hiv; rfl
    have hout : batchOTAnswer (fun i => Fin.cases
        (motive := fun i => (batchOTSpec 2 Bool).Query () i)
        (fun j (bit : Bool) => if bit then (if j = 0 then b0 else b1) else false)
        (fun _ _ => false) i) = a0 := by
      refine funext (Fin.cases rfl (fun k => ?_))
      obtain rfl := Fin.fin_one_eq_zero k; rfl
    rw [hidx, hout]
  have hcongr : (ProbComp.eval (ProbComp.uniform Bool)).bind (fun b0 : Bool =>
      (ProbComp.eval (ProbComp.uniform Bool)).bind (fun b1 : Bool =>
        (ProbComp.eval (S n () (({1} : Finset (Fin 2)).restrict fun i => Fin.cases
          (motive := fun i => (batchOTSpec 2 Bool).Query () i)
          (fun j (bit : Bool) => if bit then (if j = 0 then b0 else b1) else false)
          (fun _ _ => false) i)
          (({1} : Finset (Fin 2)).restrict (batchOTAnswer fun i => Fin.cases
          (motive := fun i => (batchOTSpec 2 Bool).Query () i)
          (fun j (bit : Bool) => if bit then (if j = 0 then b0 else b1) else false)
          (fun _ _ => false) i)))).bind
        fun views =>
          let v := views ⟨1, Finset.mem_singleton_self 1⟩
          PMF.pure (decide ((v.received.2.1 rfl 0 true ^^ v.received.2.1 rfl 1 true ^^
            (if h : 0 < n then (v.coins 0) ⟨0, h⟩ else false) ^^
            (if h : 0 < n then (v.coins 1) ⟨0, h⟩ else false)) = (b0 ^^ b1))))) =
      (ProbComp.eval (ProbComp.uniform Bool)).bind (fun b0 : Bool =>
      (ProbComp.eval (ProbComp.uniform Bool)).bind (fun b1 : Bool =>
        (ProbComp.eval (S n () (({1} : Finset (Fin 2)).restrict q0)
          (({1} : Finset (Fin 2)).restrict a0))).bind
        fun views =>
          let v := views ⟨1, Finset.mem_singleton_self 1⟩
          PMF.pure (decide ((v.received.2.1 rfl 0 true ^^ v.received.2.1 rfl 1 true ^^
            (if h : 0 < n then (v.coins 0) ⟨0, h⟩ else false) ^^
            (if h : 0 < n then (v.coins 1) ⟨0, h⟩ else false)) = (b0 ^^ b1))))) :=
    PMF.bind_congr_on_support _ _ _ fun b0 _ =>
      PMF.bind_congr_on_support _ _ _ fun b1 _ => by rw [hsim b0 b1]
  erw [hcongr]
  refine (PMF.bind_congr_on_support _ _ _ fun _ _ => PMF.bind_comm _ _ _).trans ?_
  rw [PMF.bind_comm]
  refine (PMF.bind_congr_on_support _ _ _ fun views _ => ?_).trans (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ _ fun b0 _ => ?_).trans (PMF.bind_const _ _)
  let v := views ⟨1, Finset.mem_singleton_self 1⟩
  let c : Bool := v.received.2.1 rfl 0 true ^^ v.received.2.1 rfl 1 true ^^
    (if h : 0 < n then (v.coins 0) ⟨0, h⟩ else false) ^^
    (if h : 0 < n then (v.coins 1) ⟨0, h⟩ else false)
  have heq : (fun b1 : Bool => PMF.pure (decide (c = (b0 ^^ b1)))) =
      fun b1 => PMF.pure (decide ((c ^^ b0) = b1)) :=
    funext fun b1 => congrArg PMF.pure (by cases c <;> cases b0 <;> cases b1 <;> decide)
  exact (PMF.bind_congr_on_support _ _ _ fun b1 _ =>
    congrFun heq b1).trans ((PMF.bind_pure_comp _ _).trans (eval_uniform_bool_decide_eq (c ^^ b0)))

/-- At every security parameter `n : ℕ` (including all `1 ≤ n`), `iknpPairParityEnv` achieves exact
advantage `1 / 2` against **any** simulator `S` on `iknpFamily iknpHeadHash (fun _ => 2)` —
contrasting with `0`-error security of `iknpHeadHash` at `m _ = 1` for `1 ≤ n`. -/
theorem advantage_iknpPairParity_eq_half (n : ℕ)
    (S : SimulatorFamily (iknpFamily iknpHeadHash (fun _ => 2)) {1}) :
    Game.advantage
      ((iknpFamily iknpHeadHash (fun _ => 2)).realGame (fun k _ => batchOTWorld k (BitString 2))
        (fun _ => PMF.pure ()) {1} iknpPairParityEnv n)
      ((iknpFamily iknpHeadHash (fun _ => 2)).idealGame (fun _ _ => batchOTFunctionality 2 Bool)
        (fun _ => PMF.pure ()) {1} S iknpPairParityEnv n) = 1 / 2 := by
  have hs1 : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  have hs2 : Game.succProbability (PMF.uniformOfFintype Bool) = 1 / 2 := by
    simp only [Game.succProbability, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    norm_num
  apply NNReal.coe_injective
  rw [Game.coe_advantage, realGame_iknpPairParity_eq, idealGame_iknpPairParity_eq, hs1, hs2]
  norm_num [Real.dist_eq]

/-- **Sharp `1`-query vs `2`-query separation for `iknpHeadHash`:** for any `n : ℕ` and any
bound `ε n B < 1 / 2` covering `iknpPairParityEnv`, `iknpFamily iknpHeadHash (fun _ => 2)` fails
`SemiHonestWithin` against arbitrary simulators (even though `m _ = 1` achieves `0` error for all
`1 ≤ n`). -/
theorem not_iknpFamily_headHash_twoQuery_semiHonestWithin (n : ℕ)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hlt : ∃ B : ControlTime.ControlProfile,
      WithinIKNPControl iknpHeadHash (fun _ => 2) {1} n B iknpPairParityEnv ∧ ε n B < 1 / 2) :
    ¬ (iknpFamily iknpHeadHash (fun _ => 2)).SemiHonestWithin
      (fun k _ => batchOTWorld k (BitString 2)) (fun _ _ => batchOTFunctionality 2 Bool)
      (fun _ => PMF.pure ()) {1} (iknpEncoding iknpHeadHash (fun _ => 2))
      (WithinIKNPControl iknpHeadHash (fun _ => 2) {1}) ε := by
  rintro ⟨S, _, hind⟩
  obtain ⟨B, hBZ, hB⟩ := hlt
  have hle := hind n B iknpPairParityEnv hBZ
  rw [advantage_iknpPairParity_eq_half] at hle
  exact not_le_of_gt hB hle

/-- `iknpHeadHash` is not correlation robust (`CorrelationRobust iknpHeadHash`), witnessed by its
`2`-query break on `iknpFamily iknpHeadHash (fun _ => 2)`. -/
theorem not_correlationRobust_iknpHeadHash : ¬ CorrelationRobust iknpHeadHash := by
  intro hCR
  have hsec := (CorrelationRobust.iknpSemiHonestSecure hCR (PolynomiallyBounded.const 2)).2
  obtain ⟨S, _, hind⟩ := hsec
  have hneg := hind iknpPairParityEnv isPPT_iknpPairParityEnv
  refine not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num) (negligible_of_le hneg fun n => ?_)
  exact (advantage_iknpPairParity_eq_half n S).ge

/-- Degenerate deterministic base-OT oracle world that always delivers the receiver's `0`-column
(ignoring the sender's base choice string `s`, equivalent to fixing `s = 0`). -/
@[expose] def iknpZeroSeedWorld (κ m : ℕ) : MultiOracleWorld (batchOTSpec κ (BitString m)) :=
  fun () q => pure (fun i =>
    Fin.cases (motive := fun i => (batchOTSpec κ (BitString m)).Answer () i)
      () (fun j => Fin.cases (motive := fun j => (batchOTSpec κ (BitString m)).Answer () j.succ)
        (fun i => q 0 i false) (fun k => k.elim0) j) i)

/-- Receiver-side distinguisher exploiting `iknpZeroSeedWorld` when the receiver sets `r 0 = true`:
XORs `y_{0,0}` with `H 0 (T 0)` to recover the sender's unchosen bit `X 0 false`. -/
@[expose] def iknpZeroSeedDist {κ m : ℕ} (H : Fin (m + 1) → BitString κ → Bool) :
    ((i : ({1} : Finset (Fin 2))) →
      PartyView ((batchOTSpec (m + 1) Bool).Query ()) (IKNPCoins κ (m + 1))
        (iknpSchedule κ (m + 1) Bool) i) ×
      ((i : Fin 2) → (batchOTSpec (m + 1) Bool).Answer () i) → ProbComp Bool :=
  fun p =>
    let v := p.1 ⟨1, Finset.mem_singleton_self 1⟩
    let (_, msg, _) := v.received
    pure ((msg rfl 0 false) ^^ H 0 (v.coins 0))

private theorem eval_iknpZeroSeed_realJoint {κ m : ℕ} (H : Fin (m + 1) → BitString κ → Bool)
    (r : Fin (m + 1) → Bool) (b : Bool) :
    ((iknpProtocol H).realJoint (iknpZeroSeedWorld κ (m + 1)) {1}
        (Fin.cases (fun j bit => if j = 0 ∧ bit = false then b else false) (fun _ => r))).bind
      (fun res => ProbComp.eval (iknpZeroSeedDist H res)) = PMF.pure b := by
  let x := Fin.cases (motive := fun i => (batchOTSpec (m + 1) Bool).Query () i)
    (fun j bit => if j = 0 ∧ bit = false then b else false) (fun _ => r)
  let ans : (coins : (i : Fin 2) → IKNPCoins κ (m + 1) i) →
      (sl : Fin 2) → (batchOTSpec κ (BitString (m + 1))).Answer () sl := fun coins sl =>
    Fin.cases (motive := fun sl => (batchOTSpec κ (BitString (m + 1))).Answer () sl)
      () (fun j => Fin.cases
        (motive := fun j => (batchOTSpec κ (BitString (m + 1))).Answer () j.succ)
        (fun i => iknpQuery 0 (x 1, coins 1) i false) (fun k => k.elim0) j) sl
  have hstep : ∀ coins : (i : Fin 2) → IKNPCoins κ (m + 1) i,
      (iknpProtocol H).steps.evalWith (iknpZeroSeedWorld κ (m + 1))
        (fun i => (x i, coins i)) =
        PMF.pure (fun i =>
          (Round.deliverOracle (spec := batchOTSpec κ (BitString (m + 1))) iknpRoleReversal
            (ans coins) i,
          Round.deliverMessage (iknpSend H ((x 0, coins 0),
            Round.deliverOracle (spec := batchOTSpec κ (BitString (m + 1))) iknpRoleReversal
              (ans coins) 0)) i, ())) := by
    intro coins
    refine (Steps.evalWith_oracle _ _ _ _).trans ?_
    simp only [iknpZeroSeedWorld, ProbComp.eval_pure, PMF.pure_bind, Steps.evalWith_message,
      Steps.evalWith_done, PMF.pure_map]
    rfl
  rw [Protocol.realJoint, Protocol.evalWith_eq, PMF.map_bind, PMF.bind_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun coins _ => ?_).trans (PMF.bind_const _ _)
  change (PMF.map _ (PMF.map _ ((iknpProtocol H).steps.evalWith (iknpZeroSeedWorld κ (m + 1))
      (fun i => (x i, coins i))))).bind _ = _
  rw [hstep, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
  simp only [iknpZeroSeedDist, ProbComp.eval_pure, Prod.map, Finset.restrict]
  have hbit :
      ((iknpSend H ((x 0, coins 0),
          Round.deliverOracle (spec := batchOTSpec κ (BitString (m + 1))) iknpRoleReversal
            (ans coins) 0) 0 false) ^^ H 0 (coins 1 0)) = b := by
    have hrow : iknpRows (fun i => iknpQuery 0 (x 1, coins 1) i false) 0 = coins 1 0 := by
      funext l
      change iknpColumns (x 1) (coins 1) l false 0 = coins 1 0 l
      dsimp only [iknpColumns]
      cases coins 1 0 l <;> rfl
    change ((x 0 0 false ^^ H 0 (iknpRows (fun i => iknpQuery 0 (x 1, coins 1) i false) 0)) ^^
      H 0 (coins 1 0)) = b
    rw [hrow]
    change ((b ^^ H 0 (coins 1 0)) ^^ H 0 (coins 1 0)) = b
    cases b <;> cases H 0 (coins 1 0) <;> rfl
  exact congrArg PMF.pure hbit

/-- When the base-OT world leaks the `0`-column (`iknpZeroSeedWorld`) and the receiver sets
`r 0 = true`, `iknpZeroSeedDist H` achieves `semiHonestAdvantage ≥ 1 / 2` on one of the two
unchosen bits `X 0 false ∈ {false, true}` against **any** simulator `S` and **any** `H`. -/
theorem semiHonestAdvantage_iknpZeroSeed_ge_half {κ m : ℕ}
    (H : Fin (m + 1) → BitString κ → Bool)
    (S : CoalitionSimulator (iknpSchedule κ (m + 1) Bool) ((batchOTSpec (m + 1) Bool).Query ())
      (IKNPCoins κ (m + 1)) ((batchOTSpec (m + 1) Bool).Answer ()) {1})
    (r : Fin (m + 1) → Bool) (hr0 : r 0 = true) :
    let x : Bool → (i : Fin 2) → (batchOTSpec (m + 1) Bool).Query () i := fun b =>
      Fin.cases (fun j bit => if j = 0 ∧ bit = false then b else false) (fun _ => r)
    ∃ b : Bool,
      1 / 2 ≤ semiHonestAdvantage (iknpProtocol H) (iknpZeroSeedWorld κ (m + 1))
        (batchOTFunctionality (m + 1) Bool) {1} S (x b) (iknpZeroSeedDist H) := by
  intro x
  have hideal : idealJoint (batchOTFunctionality (m + 1) Bool) {1} S (x false) =
      idealJoint (batchOTFunctionality (m + 1) Bool) {1} S (x true) := by
    have hrestrict : ({1} : Finset (Fin 2)).restrict (x false) =
        ({1} : Finset (Fin 2)).restrict (x true) := by
      funext ⟨i, hi⟩; obtain rfl := Finset.mem_singleton.mp hi; rfl
    have hout : batchOTAnswer (x false) = batchOTAnswer (x true) := by
      funext i; fin_cases i
      · rfl
      · funext j
        by_cases hj : j = 0
        · rw [hj]
          change (if (0 : Fin (m + 1)) = 0 ∧ r 0 = false then false else false) =
            if (0 : Fin (m + 1)) = 0 ∧ r 0 = false then true else false
          simp [hr0]
        · change (if j = 0 ∧ r j = false then false else false) =
            if j = 0 ∧ r j = false then true else false
          simp [hj]
    simp only [idealJoint, batchOTFunctionality, Functionality.ofDeterministic, pure_bind,
      hrestrict, hout]
  have hs0 : Game.succProbability (PMF.pure false) = 0 := by simp [Game.succProbability]
  have hs1 : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  let p : ℝ :=
    (Game.succProbability (ProbComp.eval
      (idealJoint (batchOTFunctionality (m + 1) Bool) {1} S (x false) >>=
        iknpZeroSeedDist H)) : ℝ)
  have hsum : (1 : ℝ) ≤
      (semiHonestAdvantage (iknpProtocol H) (iknpZeroSeedWorld κ (m + 1))
        (batchOTFunctionality (m + 1) Bool) {1} S (x false) (iknpZeroSeedDist H) : ℝ) +
      (semiHonestAdvantage (iknpProtocol H) (iknpZeroSeedWorld κ (m + 1))
        (batchOTFunctionality (m + 1) Bool) {1} S (x true) (iknpZeroSeedDist H) : ℝ) := by
    simp only [semiHonestAdvantage, Game.coe_advantage]
    rw [eval_iknpZeroSeed_realJoint H r false, eval_iknpZeroSeed_realJoint H r true,
      ← hideal, hs0, hs1]
    simp only [NNReal.coe_zero, NNReal.coe_one, sub_zero]
    change (1 : ℝ) ≤ |p| + |p - 1|
    rw [abs_sub_comm p 1]
    simpa using abs_add_le p (1 - p)
  by_contra hnone
  push Not at hnone
  have hf : (semiHonestAdvantage (iknpProtocol H) (iknpZeroSeedWorld κ (m + 1))
      (batchOTFunctionality (m + 1) Bool) {1} S (x false) (iknpZeroSeedDist H) : ℝ) < 1 / 2 := by
    exact_mod_cast hnone false
  have ht : (semiHonestAdvantage (iknpProtocol H) (iknpZeroSeedWorld κ (m + 1))
      (batchOTFunctionality (m + 1) Bool) {1} S (x true) (iknpZeroSeedDist H) : ℝ) < 1 / 2 := by
    exact_mod_cast hnone true
  linarith

/-- **Base-OT seed fault breaks IKNP for every `H`:** under `iknpZeroSeedWorld`, no simulator `S`
can keep `semiHonestAdvantage` below `1 / 2` across all inputs against `iknpZeroSeedDist H`. -/
theorem not_iknpProtocol_zeroSeedWorld {κ m : ℕ} (H : Fin (m + 1) → BitString κ → Bool)
    (S : CoalitionSimulator (iknpSchedule κ (m + 1) Bool) ((batchOTSpec (m + 1) Bool).Query ())
      (IKNPCoins κ (m + 1)) ((batchOTSpec (m + 1) Bool).Answer ()) {1})
    {ε : ℝ≥0} (hε : ε < 1 / 2) :
    ¬ ∀ x, semiHonestAdvantage (iknpProtocol H) (iknpZeroSeedWorld κ (m + 1))
      (batchOTFunctionality (m + 1) Bool) {1} S x (iknpZeroSeedDist H) ≤ ε := by
  intro hall
  obtain ⟨b, hb⟩ :=
    semiHonestAdvantage_iknpZeroSeed_ge_half H S (fun _ => true) rfl
  exact not_le_of_gt hε (hb.trans (hall _))

end Separations

end Cslib.Crypto.Protocols.MPC
