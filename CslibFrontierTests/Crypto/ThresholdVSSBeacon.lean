/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.Threshold.Beacon
import CslibFrontier.Crypto.Protocols.Threshold.VSS
import CslibFrontierTests.Crypto.Pairing

/-!
# Checked Tests for Unified VSS (`Feldman`/`Pedersen`/DKG) and Threshold Randomness Beacons

Ordinary `module` client (zero `import all`) checking concrete finite instantiations, security
properties, negative attack witnesses (`adv = 1` / `succProbability = 1` and rushing abort `3/4`
vs `1/2`), and `< 1` non-vacuity witnesses across `CslibFrontier.Crypto.Protocols.Threshold.VSS`
and `CslibFrontier.Crypto.Protocols.Threshold.Beacon`:

1. **Feldman VSS (`ZMod 7`, `Fin 3`, threshold `1`)**: correctness, unconditional verifiability,
   zero equivocation (`0 < 1`), non-semantic-hiding (`hidingAdvantage = 1`), and typed-to-word
   view bridge on `schnorrGroups` (`p = 23, q = 11`).
2. **Pedersen VSS (`ZMod 7`, `Fin 3`, threshold `1`, `h = 3 • 1`)**: correctness, unconditional
   hiding (`hidingAdvantage = 0`), secret recovery (`1/7 < 1`), trapdoor malicious-dealer
   equivocation (`succProbability = 1`, `adv = 1`), discrete-log witness extraction (`dlog = 3`),
   and honest non-vacuity (`0 < 1`).
3. **Naive unverified Shamir VSS (`ZMod 7`, `Fin 3`, threshold `1`)**: correctness paired with
   malicious-dealer equivocation (`succProbability = 1`, `adv = 1`).
4. **DKG bridge**: share acceptance equivalence, `DealerCoins` Phase-1 distribution equality to
   `pedersenVSS`, Pedersen Phase-1 bias elimination (`adv = 0` on `ZMod 7`), and Joint-Feldman
   rushing-abort contrast (`3/4` vs `1/2`, `adv = 1/4` on `ZMod 2`).
5. **`drand`-style Threshold BLS Beacon (`primePairing` at `d7` and `primeDecodablePairing`)**:
   completeness, strong uniqueness, zero bias (`0 < 1`), cross-coalition aggregation equality,
   `blsBeaconToVRF` (`CompleteOn`, `StronglyUniqueOn`, output agreement), blind predictor
   non-vacuity (`1/7 < 1`), uniform oracle-PPT reduction certificate, and exact unpredictability
   game equality with `wordThreshBLSEufCmaGame`.
6. **Last-revealer bias attack witnesses**: `xorBeacon` grinding (`succProbability = 1`,
   `steeringAdvantage = 1`, balanced `biasAdvantage = 1/2`), `abortableXorBeacon` rushing abort
   (`3/4` vs `1/2`, `biasAdvantage = 1/4`), and `nonUniqueBeacon` (`succProbability = 1`,
   `biasAdvantage = 1`, `steeringAdvantage = 1`).
-/

set_option linter.privateModule false

open scoped NNReal
open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold
open Cslib.Crypto.Protocols.Threshold.VSS
open Cslib.Crypto.Protocols.Threshold.Beacon
open CslibFrontierTests.Crypto.Pairing

namespace CslibFrontierTests.Crypto.ThresholdVSSBeacon

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Concrete 2-of-3 Shamir parameters over `ZMod 7` with evaluation points `1, 2, 3`. -/
private def params7 : Shamir.Params (ZMod 7) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 7)
  point_injective := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  point_nonzero := by
    intro i
    fin_cases i <;> decide

/-- Concrete Schnorr group descriptor (`p = 23, q = 11, g = 2`). -/
private def schnorr23 : schnorrGroups.Desc where
  modulus := 23
  order := 11
  generatorResidue := 2
  prime_modulus := by decide
  prime_order := by decide
  one_lt_generator := by decide
  generator_lt := by decide
  generator_pow := by decide

local instance : Fact (schnorrGroups.order schnorr23).Prime := ⟨schnorrGroups.prime_order schnorr23⟩

/-! ### 1. Feldman VSS: correctness, unconditional verifiability, `< 1` non-vacuity, and
non-semantic-hiding (`adv = 1`) -/

example (A : PMF (Equivocation (Fin 3) (Fin 2 → ZMod 7) (ZMod 7))) :
    (feldmanVSS params7 (1 : ZMod 7)).Correct ∧
    (feldmanVSS params7 (1 : ZMod 7)).Verifiable ∧
    Game.succProbability ((feldmanVSS params7 (1 : ZMod 7)).equivocationGame A) = 0 ∧
    Game.succProbability ((feldmanVSS params7 (1 : ZMod 7)).equivocationGame A) < 1 ∧
    (feldmanVSS params7 (1 : ZMod 7)).hidingAdvantage ({0} : Finset (Fin 3)) 0 1
      (feldmanSecretDistinguisher params7 (1 : ZMod 7) {0} 0) = 1 ∧
    ¬ (feldmanVSS params7 (1 : ZMod 7)).UnconditionalHiding ∧
    (feldmanVSS params7 (1 : ZMod 7)).hidingAdvantage ({0} : Finset (Fin 3)) 0 1
      (fun _ => PMF.pure true) = 0 := by
  have hg : (1 : ZMod 7) ≠ 0 := by decide
  have h01 : (0 : ZMod 7) ≠ 1 := by decide
  have heq := feldmanVSS_equivocation_eq_zero params7 hg A
  refine ⟨feldmanVSS_correct params7 1, feldmanVSS_verifiable params7 hg, heq.1, ?_,
    feldmanVSS_hidingAdvantage_eq_one params7 hg {0} h01,
    feldmanVSS_not_unconditionalHiding params7 hg,
    VSSScheme.constantDistinguisher_hidingAdvantage_eq_zero _ _ _ _ true⟩
  rw [heq.1]
  exact zero_lt_one

/-- Concrete typed-to-word view bridge for `feldmanVSS` on `schnorr23`. -/
example :
    let params11 : Shamir.Params (ZMod (schnorrGroups.order schnorr23)) (Fin 3) :=
      { threshold := 2
        threshold_lt_card := by decide
        point := fun i => ((i.val + 1 : ℕ) : ZMod (schnorrGroups.order schnorr23))
        point_injective := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
        point_nonzero := by
          intro i
          fin_cases i <;> decide }
    let I : Finset (Fin 3) := {0, 1}
    let l : List I := [⟨0, by decide⟩, ⟨1, by decide⟩]
    ((feldmanVSS params11 (schnorrGroups.generator schnorr23)).coalitionView I 7).map
        (encodeFeldmanCoalitionView schnorrGroups schnorr23 params11 l) =
      Shamir.Feldman.realWordViewDist schnorrGroups schnorr23 2 [1, 2] 7 := by
  intro params11 I l
  have hpts : (l.map fun i : I => (params11.point i.val).val) = [1, 2] := by decide
  simpa only [hpts] using
    feldmanVSS_coalitionView_map_encode_eq_realWordViewDist schnorrGroups schnorr23 params11 l 7

/-! ### 2. Pedersen VSS: unconditional hiding (`adv = 0`), recovery (`1/7 < 1`), trapdoor
equivocation (`succProbability = 1`, `adv = 1`), discrete-log extraction, and honest `< 1` -/

example (D : CoalitionView (Fin 3) (Fin 2 → ZMod 7) (Shamir.Pedersen.Share (ZMod 7)) {0} → PMF Bool)
    (R : CoalitionView (Fin 3) (Fin 2 → ZMod 7) (Shamir.Pedersen.Share (ZMod 7)) {0} →
      PMF (ZMod 7)) :
    let g : ZMod 7 := 1
    let α : ZMod 7 := 3
    let h : ZMod 7 := α • g
    (pedersenVSS params7 g h).Correct ∧
    (pedersenVSS params7 g h).UnconditionalHiding ∧
    (pedersenVSS params7 g h).hidingAdvantage {0} 2 5 D = 0 ∧
    Game.succProbability ((pedersenVSS params7 g h).secretRecoveryGame {0} R) = (7 : ℝ≥0)⁻¹ ∧
    Game.succProbability ((pedersenVSS params7 g h).secretRecoveryGame {0} R) < 1 ∧
    Game.succProbability ((pedersenVSS params7 g h).equivocationGame
      (pedersenTrapdoorEquivocator params7 g α 2 4 5)) = 1 ∧
    Game.advantage ((pedersenVSS params7 g h).equivocationGame
      (pedersenTrapdoorEquivocator params7 g α 2 4 5)) (PMF.pure false) = 1 ∧
    ¬ (pedersenVSS params7 g h).Verifiable ∧
    Game.succProbability ((pedersenVSS params7 g h).equivocationGame
      (pedersenHonestEquivocationAttempt params7 g h 2)) = 0 ∧
    Game.succProbability ((pedersenVSS params7 g h).equivocationGame
      (pedersenHonestEquivocationAttempt params7 g h 2)) < 1 := by
  intro g α h
  have hα : α ≠ 0 := by decide
  have hh : ∃ β : ZMod 7, β ≠ 0 ∧ h = β • g := ⟨α, hα, rfl⟩
  have hI : ({0} : Finset (Fin 3)).card ≤ params7.threshold := by decide
  have hne : (2 : ZMod 7) ≠ 5 := by decide
  have hhide := pedersenVSS_unconditionalHiding params7 hh
  have hrec := (pedersenVSS_secretRecovery_eq_inv_card params7 hh hI R).1
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  rw [hcard] at hrec
  have htrap := pedersenTrapdoorEquivocator_succProbability_eq_one params7 g hα 4 hne
  have hhon := pedersenHonestEquivocationAttempt_succProbability_eq_zero params7 g h 2
  refine ⟨pedersenVSS_correct params7 g h, hhide, hhide {0} hI 2 5 D, hrec, ?_,
    htrap.1, htrap.2.2, pedersenVSS_not_verifiable params7 g hα, hhon.1, hhon.2⟩
  rw [hrec]
  norm_num

/-- Concrete discrete-log witness extraction from a valid `pedersenVSS` trapdoor equivocation:
recovers `α = 3` satisfying `3 • 1 = 3` in `ZMod 7`. -/
example :
    let g : ZMod 7 := 1
    let α : ZMod 7 := 3
    let r₂ : ZMod 7 := 4 - (5 - 2) * α⁻¹
    let e : Equivocation (Fin 3) (Fin 2 → ZMod 7) (Shamir.Pedersen.Share (ZMod 7)) :=
      { commit := Shamir.Pedersen.commit params7 g (α • g) 0 2 0 4
        first := ⟨Finset.univ, fun _ => ⟨2, 4⟩⟩
        second := ⟨Finset.univ, fun _ => ⟨5, r₂⟩⟩ }
    (toPedersenEquivocation e).dlog params7 • g = α • g := by
  intro g α r₂ e
  have htrap := (pedersenTrapdoorEquivocator_succProbability_eq_one params7 g
    (by decide : α ≠ 0) 4 (by decide : (2 : ZMod 7) ≠ 5)).1
  have hvalid : (pedersenVSS params7 g (α • g)).EquivocationValid e := by
    by_contra hnot
    have hzero : Game.succProbability ((pedersenVSS params7 g (α • g)).equivocationGame
        (pedersenTrapdoorEquivocator params7 g α 2 4 5)) = 0 := by
      classical
      have hg : (pedersenVSS params7 g (α • g)).equivocationGame
          (pedersenTrapdoorEquivocator params7 g α 2 4 5) = PMF.pure false := by
        simp only [VSSScheme.equivocationGame, pedersenTrapdoorEquivocator, PMF.pure_map]
        change PMF.pure (decide ((pedersenVSS params7 g (α • g)).EquivocationValid e)) =
          PMF.pure false
        rw [decide_eq_false hnot]
      rw [hg]
      simp [Game.succProbability]
    exact zero_ne_one (hzero.symm.trans htrap)
  exact pedersenVSS_equivocation_extractDLog params7 (by decide : g ≠ 0) hvalid

/-! ### 3. Naive unverified Shamir VSS: correctness with exact equivocation (`adv = 1`) -/

example :
    (naiveUnverifiedVSS params7).Correct ∧
    Game.succProbability ((naiveUnverifiedVSS params7).equivocationGame
      (naiveEquivocator params7)) = 1 ∧
    Pr[(naiveUnverifiedVSS params7).equivocationGame (naiveEquivocator params7)] = 1 ∧
    Game.advantage ((naiveUnverifiedVSS params7).equivocationGame (naiveEquivocator params7))
      (PMF.pure false) = 1 ∧
    ¬ (naiveUnverifiedVSS params7).Verifiable := by
  have heq := naiveUnverifiedVSS_equivocation_succProbability_eq_one params7
  exact ⟨naiveUnverifiedVSS_correct params7, heq.1, heq.2.1, heq.2.2,
    naiveUnverifiedVSS_not_verifiable params7⟩

/-! ### 4. DKG bridge: Pedersen Phase-1 bias elimination (`adv = 0`) vs Joint-Feldman rushing
bias (`3/4` vs `1/2`, `adv = 1/4`) -/

example (m : DKG.DealerMessages params7 (ZMod 7)) (i : Fin 3) (P : ZMod 7 → Bool) :
    let g : ZMod 7 := 1
    let h : ZMod 7 := (3 : ZMod 7) • g
    let I : Finset (Fin 3) := {0}
    let adv : DKG.GJKR.Adversary params7 (ZMod 7) I := fun _ =>
      PMF.pure ⟨Finset.univ, fun _ => 0, fun _ => 0⟩
    (m.Accepted params7 g h i ↔
      (pedersenVSS params7 g h).verifyShare m.broadcast.phase1 i
          ⟨m.secretShare i, m.blindShare i⟩ ∧
        (feldmanVSS params7 g).verifyShare m.broadcast.phase2 i (m.secretShare i)) ∧
    (PMF.uniformOfFintype (DKG.DealerCoins params7)).map
        (dealerCoinsPhase1View params7 g h I) =
      (pedersenVSS params7 g h).coalitionView I 0 ∧
    dkgPhase1BiasAdvantage params7 g h I adv P = 0 ∧
    Pr[dkgPhase1BiasGame params7 g h I adv P] = Pr[dkgUniformKeyGame P] := by
  intro g h I adv
  have hh : ∃ γ : ZMod 7, γ ≠ 0 ∧ h = γ • g := ⟨3, by decide, rfl⟩
  have hI : I.card ≤ params7.threshold := by decide
  have hg : Function.Surjective fun a : ZMod 7 => a • g := fun y => ⟨y, by simp [g]⟩
  have hadv : DKG.GJKR.KeepsHonest adv := by
    intro v out hout j _
    simp only [adv, PMF.mem_support_pure_iff] at hout
    subst hout
    exact Finset.mem_univ j
  have hbias := pedersenVSS_eliminates_dkgPhase1_bias params7 hg hI hh adv hadv P
  exact ⟨dkg_dealerMessages_accepted_iff_vss params7 g h m i,
    dkg_dealerCoins_phase1_eq_pedersenVSS params7 hh hI, hbias.1, hbias.2⟩

/-- Concrete Joint-Feldman rushing bias contrast on `ZMod 2`: biases `P(x) = decide (x = 1)` from
`1 / 2` to `3 / 4`, with exact `Game.advantage = 1 / 4`. -/
example :
    let P : ZMod 2 → Bool := fun x => decide (x = 1)
    Pr[(DKG.GJKR.rushingBiasKeyDist (ZMod 2) (1 : ZMod 2) P).map P] = 3 / 4 ∧
    Pr[dkgUniformKeyGame P] = 1 / 2 ∧
    Game.advantage ((DKG.GJKR.rushingBiasKeyDist (ZMod 2) (1 : ZMod 2) P).map P)
      (dkgUniformKeyGame P) = 1 / 4 := by
  intro P
  have hg : Function.Surjective fun a : ZMod 2 => a • (1 : ZMod 2) := fun y => ⟨y, by simp⟩
  have hbal : 2 * (Finset.univ.filter fun y : ZMod 2 => P y = true).card =
      Fintype.card (ZMod 2) := by decide
  exact dkg_jointFeldman_rushingBias_advantage_balanced (F := ZMod 2) (1 : ZMod 2) hg P hbal

/-! ### 5. `drand`-style Threshold BLS Beacon: completeness, strong uniqueness, zero bias
(`< 1` non-vacuity), cross-coalition agreement, VRF bridge, blind predictor (`1/7 < 1`), and
word-level oracle-PPT unpredictability reduction -/

example (r : ℕ) (pred : ZMod 7 → Bool)
    (A : KeySetup (Fin 3) (ZMod 7) (ZMod 7) (ZMod 7) → PMF (ZMod 7)) :
    let hash : ℕ → ZMod 7 := fun k => ((k + 1 : ℕ) : ZMod 7)
    let b := pairingBLSBeacon primePairing d7 params7 hash id
    let S₁ : Finset (Fin 3) := {0, 1}
    let S₂ : Finset (Fin 3) := {1, 2}
    b.Complete ∧
    b.StronglyUnique ∧
    b.beaconBiasAdvantage S₁ r pred A = 0 ∧
    b.beaconBiasAdvantage S₁ r pred A < 1 ∧
    (∀ (C : Fin (params7.threshold + 1) → ZMod 7) (σ₁ : S₁ → ZMod 7) (σ₂ : S₂ → ZMod 7),
      (∀ i : S₁, b.verifyPartial (C 0) (Shamir.Feldman.evalCommit C (params7.point i.val))
        r (σ₁ i)) →
      (∀ j : S₂, b.verifyPartial (C 0) (Shamir.Feldman.evalCommit C (params7.point j.val))
        r (σ₂ j)) →
      b.combine S₁ σ₁ = b.combine S₂ σ₂) := by
  intro hash b S₁ S₂
  have hS₁ : Shamir.authorized params7 S₁ := by unfold Shamir.authorized; decide
  have hS₂ : Shamir.authorized params7 S₂ := by unfold Shamir.authorized; decide
  have hmain := pairingBLSBeacon_complete_unique_unbiasable primePairing d7 params7 hash id
  have hzero : b.beaconBiasAdvantage S₁ r pred A = 0 := hmain.2.2 S₁ hS₁ r pred A
  refine ⟨hmain.1, hmain.2.1, hzero, ?_, fun C σ₁ σ₂ h₁ h₂ => ?_⟩
  · rw [hzero]
    exact zero_lt_one
  · exact blsBeacon_crossCoalition_combine_eq (primePairing.pair_right_generator_injective d7)
      params7 hash id C hS₁ hS₂ r σ₁ σ₂ h₁ h₂

/-- VRF bridge (`blsBeaconToVRF`) and blind predictor non-vacuity (`1 / 7 < 1`) on `primePairing`
at `d7`. -/
example (α : ZMod 7) (tail : Shamir.Randomness params7) :
    let hash : ℕ → ZMod 7 := fun k => ((k % 6 + 1 : ℕ) : ZMod 7)
    let vrf := blsBeaconToVRF (primePairing.pair d7) (primePairing.G₁.generator d7) params7 hash id
    let b := blsBeacon (primePairing.pair d7) (primePairing.G₁.generator d7) params7 hash id
    let S : Finset (Fin 3) := {0, 2}
    vrf.CompleteOn (fun _ _ => True) ∧
    vrf.StronglyUniqueOn (fun _ => True) ∧
    b.extractOutput (b.combine S fun i : S => b.partialEval (Shamir.share params7 tail α i) 0) =
      (vrf.eval α 0).1 ∧
    Game.succProbability (b.unpredictabilityGame {0} (blindZeroPredictor {0} 0)) = (7 : ℝ≥0)⁻¹ ∧
    Game.succProbability (b.unpredictabilityGame {0} (blindZeroPredictor {0} 0)) < 1 := by
  intro hash vrf b S
  have hS : Shamir.authorized params7 S := by unfold Shamir.authorized; decide
  have hnondeg : primePairing.pair d7 (hash 0) (primePairing.G₁.generator d7) ≠ 0 := by
    rw [primePairing_pair_eq]
    decide
  have hblind := blsBeacon_blindZeroPredictor_succProbability_eq (primePairing.pair d7)
    (primePairing.G₁.generator d7) params7 hash id {0} 0 hnondeg
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  rw [hcard] at hblind
  exact ⟨blsBeaconToVRF_completeOn _ _ params7 hash id,
    blsBeaconToVRF_stronglyUniqueOn (primePairing.pair_right_generator_injective d7)
      params7 hash id,
    congrArg Prod.fst (blsBeacon_combine_eq_vrf_eval _ _ params7 hash id α tail hS 0),
    hblind.1, hblind.2⟩

/-- Word-level asymptotic unpredictability reduction non-vacuity on `primeDecodablePairing`:
uniform oracle-PPT certification of `constZeroBeaconPredictor` and
`beaconPredictorToThreshBLSForger`, plus exact game equivalence with `wordThreshBLSEufCmaGame`. -/
example (n : ℕ) :
    let cfg : BLS.ThreshBLSSchedule primeDecodablePairing.toPairingGroupFamily :=
      { description := fun _ => d7
        numParties := fun _ => 3
        threshold := fun _ => 1
        corrupt := fun _ => [0]
        threshold_lt_numParties := fun _ => by decide
        numParties_lt_order := fun _ => by decide
        corrupt_nodup := fun _ => by decide
        corrupt_lt := fun _ => by decide
        corrupt_length_le := fun _ => by decide
        computableInPolyTime_description := .const _
        computableInPolyTime_numParties := .const _
        computableInPolyTime_threshold := .const _
        computableInPolyTime_corrupt := .const _ }
    let A := constZeroBeaconPredictor primeDecodablePairing.toPairingGroupFamily
    A.IsOraclePPT ∧
    (beaconPredictorToThreshBLSForger A).IsOraclePPT ∧
    blsBeaconUnpredictabilityGame primeDecodablePairing cfg A n =
      BLS.wordThreshBLSEufCmaGame primeDecodablePairing cfg
        (beaconPredictorToThreshBLSForger A) n := by
  intro cfg A
  have hA := isOraclePPT_constZeroBeaconPredictor primeDecodablePairing.toPairingGroupFamily
  exact ⟨hA, isOraclePPT_beaconPredictorToThreshBLSForger hA,
    blsBeaconUnpredictabilityGame_eq_threshBLSEufCmaGame primeDecodablePairing cfg A n⟩

/-! ### 6. Last-revealer bias attack witnesses (`adv = 1`, balanced `1/2`, rushing abort `3/4` vs
`1/2`, and `nonUniqueBeacon` `adv = 1`) -/

/-- Grinding last-revealer attack on `xorBeacon` (`Fin 2`, `ZMod 2`): forces `P(x) = decide (x = 1)`
with `succProbability = 1`, `steeringAdvantage = 1`, and balanced `biasAdvantage = 1 / 2`. -/
example :
    let iStar : Fin 2 := 1
    let P : ZMod 2 → Bool := fun x => decide (x = 1)
    let b := xorBeacon (Party := Fin 2) (G := ZMod 2) (Round := ℕ) iStar
    b.Complete ∧
    Game.succProbability (b.beaconBiasGame Finset.univ 0 P
      (lastRevealerGrindingAttacker iStar 1)) = 1 ∧
    b.beaconSteeringAdvantage Finset.univ 0 P
      (lastRevealerGrindingAttacker iStar 1) (lastRevealerGrindingAttacker iStar 0) = 1 ∧
    Pr[b.beaconBiasGame Finset.univ 0 P (lastRevealerGrindingAttacker iStar 1)] = 1 ∧
    Pr[b.honestBeaconGame Finset.univ 0 P] = 1 / 2 ∧
    b.beaconBiasAdvantage Finset.univ 0 P (lastRevealerGrindingAttacker iStar 1) = 1 / 2 ∧
    ¬ b.Unique := by
  intro iStar P b
  have hy₁ : P 1 = true := by decide
  have hy₀ : P 0 = false := by decide
  have hbal : 2 * (Finset.univ.filter fun y : ZMod 2 => P y = true).card =
      Fintype.card (ZMod 2) := by decide
  have hgrind := xorBeacon_grinding_succProbability_eq_one (Party := Fin 2) (Round := ℕ)
    iStar 0 P hy₁
  have hbalBias := xorBeacon_grinding_biasAdvantage_balanced (Party := Fin 2) (Round := ℕ)
    iStar 0 P hbal hy₁
  exact ⟨xorBeacon_complete iStar, hgrind.1,
    xorBeacon_grinding_steeringAdvantage_eq_one (Party := Fin 2) (Round := ℕ) iStar 0 P hy₁ hy₀,
    hbalBias.1, hbalBias.2.1, hbalBias.2.2,
    xorBeacon_not_unique (Party := Fin 2) (Round := ℕ) iStar 0 (by decide : (1 : ZMod 2) ≠ 0)⟩

/-- Rushing last-revealer abort attack on `abortableXorBeacon` (`Fin 2`, `ZMod 2`): biases balanced
`P(x) = decide (x = 1)` from `1 / 2` to `3 / 4`, with exact `beaconBiasAdvantage = 1 / 4`. -/
example :
    let iStar : Fin 2 := 1
    let P : ZMod 2 → Bool := fun x => decide (x = 1)
    let b := abortableXorBeacon (F := ZMod 2) (Party := Fin 2) (Round := ℕ) (1 : ZMod 2) iStar
    Pr[b.beaconBiasGame Finset.univ 0 P (rushingAbortBeaconAttacker iStar P)] = 3 / 4 ∧
    Pr[b.honestBeaconGame Finset.univ 0 P] = 1 / 2 ∧
    b.beaconBiasAdvantage Finset.univ 0 P (rushingAbortBeaconAttacker iStar P) = 1 / 4 := by
  intro iStar P b
  have hg : Function.Surjective fun a : ZMod 2 => a • (1 : ZMod 2) := fun y => ⟨y, by simp⟩
  have hH : (Finset.univ.erase iStar).Nonempty := ⟨0, by decide⟩
  have hbal : 2 * (Finset.univ.filter fun y : ZMod 2 => P y = true).card =
      Fintype.card (ZMod 2) := by decide
  exact abortableXorBeacon_rushingAbort_balanced (F := ZMod 2) (Round := ℕ)
    (1 : ZMod 2) hg iStar hH 0 P hbal

/-- Non-unique proof beacon attack witness (`succProbability = 1`, `beaconBiasAdvantage = 1`,
`beaconSteeringAdvantage = 1`). -/
example :
    Game.succProbability (nonUniqueBeacon.beaconBiasGame Finset.univ () id nonUniqueFlipAttacker) =
        1 ∧
    Pr[nonUniqueBeacon.beaconBiasGame Finset.univ () id nonUniqueFlipAttacker] = 1 ∧
    nonUniqueBeacon.beaconBiasAdvantage Finset.univ () id nonUniqueFlipAttacker = 1 ∧
    nonUniqueBeacon.beaconSteeringAdvantage Finset.univ () id nonUniqueFlipAttacker
      (fun _ => PMF.pure false) = 1 :=
  nonUniqueBeacon_biasAdvantage_eq_one

end CslibFrontierTests.Crypto.ThresholdVSSBeacon
