/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Crypto.Protocols.Threshold.Beacon
import CslibFrontier.Crypto.Protocols.Threshold.VSS
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm -- shake: keep
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.Pairing

/-!
# Checked Tests for Unified VSS (`Feldman`/`Pedersen`/DKG) and Threshold Randomness Beacons

Ordinary `module` client (zero `import all`) checking concrete finite instantiations, security
properties, negative attack witnesses (`adv = 1` / `succProbability = 1`, `dkgPhase1BiasGame` at
`h = 0`, rushing abort `3/4` vs `1/2`, and `¬ BLSBeaconUnpredictable` on `primeDecodablePairing`),
and `< 1` non-vacuity / freshness-boundary witnesses across
`CslibFrontier.Crypto.Protocols.Threshold.VSS` and
`CslibFrontier.Crypto.Protocols.Threshold.Beacon`:

1. **Feldman VSS (`ZMod 7`, `Fin 3`, threshold `1`)**: correctness, unconditional verifiability,
   zero equivocation (`0 < 1`), non-semantic-hiding (`hidingAdvantage = 1`), trivial-group
   secret-recovery attack (`= 1`), typed-to-word view and `feldmanVSSWordSecretRecoveryGame`
   bridges on `schnorrGroups` (`p = 23, q = 11`).
2. **Pedersen VSS (`ZMod 7`, `Fin 3`, threshold `1`, `h = 3 • 1`)**: correctness, unconditional
   hiding (`hidingAdvantage = 0`), secret recovery (`1/7 < 1`), trapdoor malicious-dealer
   equivocation (`succProbability = 1`, `adv = 1`), discrete-log witness extraction (`dlog = 3`),
   honest non-vacuity (`0 < 1`), and `pedersenVSSFamilyEquivocationGame` bridge on `schnorr23`.
3. **Naive unverified Shamir VSS (`ZMod 7`, `Fin 3`, threshold `1`)**: correctness paired with
   malicious-dealer equivocation (`succProbability = 1`, `adv = 1`).
4. **DKG bridge**: share acceptance equivalence, `DealerCoins` Phase-1 distribution equality to
   `pedersenVSS`, Pedersen Phase-1 bias elimination (`adv = 0` on `ZMod 7`), direct attack on
   `dkgPhase1BiasGame` at `h = 0` (`Pr = 1`, `adv = 6 / 7` on `ZMod 7`), and Joint-Feldman
   rushing-abort contrast (`3/4` vs `1/2`, `adv = 1/4` on `ZMod 2`).
5. **`drand`-style Threshold BLS Beacon (`primePairing` at `d7` and `primeDecodablePairing`)**:
   completeness, strong uniqueness, zero bias (`0 < 1`), cross-coalition aggregation equality,
   `blsBeaconToVRF` (`CompleteOn`, `StronglyUniqueOn`, output agreement), typed unpredictability
   witnesses (blind guessing `1/7 < 1`, broken-group DL attack `= 1`, freshness-boundary
   rejection `= 0 < 1`), uniform oracle-PPT reduction certificate, word-level broken-group attack
   (`Game.succProbability = 1` and `¬ BLSBeaconUnpredictable`), and word-level freshness-boundary
   rejection (`= 0 < 1`).
6. **Last-revealer bias attack witnesses**: `xorBeacon` public-prefix grinding
   (`succProbability = 1`, `steeringAdvantage = 1`, balanced `biasAdvantage = 1/2`),
   `abortableXorBeacon` (`Complete`, `¬ Unique`, rushing abort `3/4` vs `1/2`,
   `biasAdvantage = 1/4`), and `nonUniqueBeacon` (`succProbability = 1`, `biasAdvantage = 1`,
   `steeringAdvantage = 1`).
-/

set_option linter.privateModule false

open scoped NNReal
open scoped Cslib.Crypto.Protocols.Threshold.BLS
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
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

/-- Constant `d7` threshold BLS schedule on `primeDecodablePairing` (`N = 3, t = 1`, `[0]`). -/
private abbrev cfg7 : BLS.ThreshBLSSchedule primeDecodablePairing.toPairingGroupFamily where
  description _ := d7
  numParties _ := 3
  threshold _ := 1
  corrupt _ := [0]
  threshold_lt_numParties _ := by decide
  numParties_lt_order _ := by decide
  corrupt_nodup _ := by decide
  corrupt_lt _ := by decide
  corrupt_length_le _ := by decide
  computableInPolyTime_description := .const _
  computableInPolyTime_numParties := .const _
  computableInPolyTime_threshold := .const _
  computableInPolyTime_corrupt := .const _

/-! ### 1. Feldman VSS: correctness, unconditional verifiability, `< 1` non-vacuity,
non-semantic-hiding (`adv = 1`), and trivial-group secret recovery (`= 1`) -/

example (A : PMF (Equivocation (Fin 3) (Fin 2 → ZMod 7) (ZMod 7))) :
    (feldmanVSS params7 (1 : ZMod 7)).Correct ∧
    (feldmanVSS params7 (1 : ZMod 7)).Verifiable ∧
    Game.succProbability ((feldmanVSS params7 (1 : ZMod 7)).equivocationGame A) = 0 ∧
    Game.succProbability ((feldmanVSS params7 (1 : ZMod 7)).equivocationGame A) < 1 ∧
    (feldmanVSS params7 (1 : ZMod 7)).hidingAdvantage ({0} : Finset (Fin 3)) 0 1
      (feldmanSecretDistinguisher params7 (1 : ZMod 7) {0} 0) = 1 ∧
    ¬ (feldmanVSS params7 (1 : ZMod 7)).UnconditionalHiding ∧
    (feldmanVSS params7 (1 : ZMod 7)).hidingAdvantage ({0} : Finset (Fin 3)) 0 1
      (fun _ => PMF.pure true) = 0 ∧
    Game.succProbability ((feldmanVSS params7 (1 : ZMod 7)).secretRecoveryGame ∅
      (fun view => PMF.pure (view.commit 0))) = 1 ∧
    Pr[(feldmanVSS params7 (1 : ZMod 7)).secretRecoveryGame ∅
      (fun view => PMF.pure (view.commit 0))] = 1 := by
  have hg : (1 : ZMod 7) ≠ 0 := by decide
  have h01 : (0 : ZMod 7) ≠ 1 := by decide
  have hinv : ∀ s : ZMod 7, id (s • (1 : ZMod 7)) = s := fun s => by simp
  have heq := feldmanVSS_equivocation_eq_zero params7 hg A
  have hrec := feldmanVSS_secretRecovery_eq_one_of_dlogOracle params7 (1 : ZMod 7) id hinv ∅
  refine ⟨feldmanVSS_correct params7 1, feldmanVSS_verifiable params7 hg, heq.1, ?_,
    feldmanVSS_hidingAdvantage_eq_one params7 hg {0} h01,
    feldmanVSS_not_unconditionalHiding params7 hg,
    VSSScheme.constantDistinguisher_hidingAdvantage_eq_zero _ _ _ _ true, hrec.1, hrec.2⟩
  rw [heq.1]
  exact zero_lt_one

/-- Concrete typed-to-word view and `feldmanVSSWordSecretRecoveryGame` bridges on `schnorr23`. -/
example (A : ℕ → schnorrGroups.Desc × Shamir.Feldman.WordView → ProbComp (List Bool)) (n : ℕ) :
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
      Shamir.Feldman.realWordViewDist schnorrGroups schnorr23 2 [1, 2] 7 ∧
    (∀ (params : ∀ d, letI : Fact (schnorrGroups.order d).Prime := ⟨schnorrGroups.prime_order d⟩
        Shamir.Params (ZMod (schnorrGroups.order d)) (Fin 3))
      (If : ∀ _ : schnorrGroups.Desc, Finset (Fin 3))
      (lf : ∀ d, List (If d)),
      feldmanVSSWordSecretRecoveryGame schnorrGroups (fun _ => PMF.pure schnorr23)
          params If lf A n =
        Shamir.Feldman.secretRecoveryGame schnorrGroups (fun _ => PMF.pure schnorr23)
          (fun d => (params d).threshold)
          (fun d => (lf d).map fun i => ((params d).point i.val).val) A n) := by
  intro params11 I l
  have hpts : (l.map fun i : I => (params11.point i.val).val) = [1, 2] := by decide
  refine ⟨?_, fun params If lf =>
    feldmanVSSWordSecretRecoveryGame_eq_secretRecoveryGame schnorrGroups
      (fun _ => PMF.pure schnorr23) params If lf A n⟩
  simpa only [hpts] using
    feldmanVSS_coalitionView_map_encode_eq_realWordViewDist schnorrGroups schnorr23 params11 l 7

/-! ### 2. Pedersen VSS: unconditional hiding (`adv = 0`), recovery (`1/7 < 1`), trapdoor
equivocation (`succProbability = 1`, `adv = 1`), discrete-log extraction, honest `< 1`, and
`pedersenVSSFamilyEquivocationGame` bridge -/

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

/-- Concrete non-vacuity of `pedersenVSSFamilyEquivocationGame` and
`succProbability_pedersenVSSFamilyEquivocationGame_le_bindingGame` on `primeDecodableFields` at
`d7`: an honest dealer achieves `Game.succProbability = 0 < 1`. -/
example (n : ℕ) :
    let params : ∀ d, letI : Fact (primeDecodableFields.order d).Prime :=
        ⟨primeDecodableFields.prime_order d⟩
        Shamir.Params (ZMod (primeDecodableFields.order d)) (Fin 1) :=
      fun d =>
        letI : Fact (primeDecodableFields.order d).Prime := ⟨primeDecodableFields.prime_order d⟩
        { threshold := 0
          threshold_lt_card := by decide
          point _ := 1
          point_injective := fun i j _ => Subsingleton.elim i j
          point_nonzero := fun _ => one_ne_zero }
    let A : ℕ → ∀ (d : primeDecodableFields.Desc), primeDecodableFields.Carrier d →
        PMF (Equivocation (Fin 1) (Fin ((params d).threshold + 1) → primeDecodableFields.Carrier d)
          (Shamir.Pedersen.Share (ZMod (primeDecodableFields.order d)))) :=
      fun _ d h =>
        letI : Fact (primeDecodableFields.order d).Prime := ⟨primeDecodableFields.prime_order d⟩
        pedersenHonestEquivocationAttempt (params d) (primeDecodableFields.generator d) h 0
    Game.succProbability
        (pedersenVSSFamilyEquivocationGame primeDecodableFields.toPrimeOrderGroupFamily
          (fun _ => PMF.pure d7) params A n) = 0 ∧
      Game.succProbability
        (pedersenVSSFamilyEquivocationGame primeDecodableFields.toPrimeOrderGroupFamily
          (fun _ => PMF.pure d7) params A n) < 1 := by
  intro params A
  have hzero : Game.succProbability
      (pedersenVSSFamilyEquivocationGame primeDecodableFields.toPrimeOrderGroupFamily
        (fun _ => PMF.pure d7) params A n) = 0 := by
    have hgame : pedersenVSSFamilyEquivocationGame primeDecodableFields.toPrimeOrderGroupFamily
        (fun _ => PMF.pure d7) params A n = PMF.pure false := by
      unfold pedersenVSSFamilyEquivocationGame
      simp only [PMF.pure_bind]
      have hinner : ∀ α : ZMod 7,
          (pedersenVSS (params d7) (primeDecodableFields.generator d7)
              (α • primeDecodableFields.generator d7)).equivocationGame
            (A n d7 (α • primeDecodableFields.generator d7)) = PMF.pure false := fun α => by
        classical
        simp only [A, VSSScheme.equivocationGame, pedersenHonestEquivocationAttempt, PMF.map,
          Function.comp_def, PMF.bind_bind, PMF.pure_bind, VSSScheme.EquivocationValid,
          ne_eq, not_true_eq_false, and_false, decide_false, PMF.bind_const]
      simp_rw [hinner]
      exact PMF.bind_const _ _
    rw [hgame]
    simp [Game.succProbability]
  exact ⟨hzero, by rw [hzero]; exact zero_lt_one⟩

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

/-! ### 4. DKG bridge: Pedersen Phase-1 bias elimination (`adv = 0`), direct `h = 0` attack on
`dkgPhase1BiasGame` (`Pr = 1`, `adv = 6 / 7`), and Joint-Feldman rushing bias (`3/4` vs `1/2`) -/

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

/-- Direct checked attack witness on `dkgPhase1BiasGame` at `h = 0` (`ZMod 7`, `g = 1`, `I = {0}`):
`dkgPhase1DegenerateAdversary` satisfies `KeepsHonest`, achieves `Pr = 1` on `P y = decide (y = 0)`,
and attains exact `dkgPhase1BiasAdvantage = 6 / 7` (showing `hh` is essential). -/
example :
    let I : Finset (Fin 3) := {0}
    let adv := dkgPhase1DegenerateAdversary params7 (id : ZMod 7 → ZMod 7) I 0 0
    let P : ZMod 7 → Bool := fun y => decide (y = 0)
    DKG.GJKR.KeepsHonest adv ∧
    Pr[dkgPhase1BiasGame params7 (1 : ZMod 7) 0 I adv P] = 1 ∧
    Pr[dkgUniformKeyGame P] = 1 / 7 ∧
    dkgPhase1BiasAdvantage params7 (1 : ZMod 7) 0 I adv P = 6 / 7 := by
  intro I adv P
  have hinv : ∀ a : ZMod 7, id (a • (1 : ZMod 7)) = a := fun a => by simp
  have hi₀ : (0 : Fin 3) ∈ I := by decide
  have hatt := dkgPhase1BiasGame_h_zero_attack params7 (1 : ZMod 7) id hinv hi₀ 0
  have hP : (fun y : ZMod 7 => decide (y = (0 : ZMod 7) • (1 : ZMod 7))) = P := by
    funext y; simp [P]
  rw [hP, ZMod.card 7] at hatt
  refine ⟨dkgPhase1DegenerateAdversary_keepsHonest params7 id I 0 0, hatt.1, ?_, ?_⟩
  · rw [hatt.2.1]; norm_num
  · rw [hatt.2.2]
    apply NNReal.coe_injective
    have hle : ((7 : ℕ) : ℝ≥0)⁻¹ ≤ 1 := by exact_mod_cast (by norm_num : (7 : ℝ)⁻¹ ≤ 1)
    rw [NNReal.coe_sub hle]
    norm_num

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

/-! ### 5. `drand`-style Threshold BLS Beacon: completeness, strong uniqueness, zero bias,
VRF bridge, typed & word-level unpredictability attacks (`= 1`) and freshness rejections (`= 0`) -/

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

/-- VRF bridge (`blsBeaconToVRF`) and typed `ThresholdBeacon.unpredictabilityGame` witnesses on
`primePairing` at `d7`: blind predictor (`1/7 < 1`), broken-group DL predictor (`= 1`), and
freshness-boundary predictor querying honest party `1 ∉ {0}` (`= 0 < 1`). -/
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
    Game.succProbability (b.unpredictabilityGame {0} (blindZeroPredictor {0} 0)) < 1 ∧
    Game.succProbability (b.unpredictabilityGame {0} (blsDLogPredictor id hash {0} 0)) = 1 ∧
    Pr[b.unpredictabilityGame {0} (blsDLogPredictor id hash {0} 0)] = 1 ∧
    Game.succProbability (b.unpredictabilityGame {0}
      (blsQueriedRoundPredictor id hash {0} 1 0)) = 0 ∧
    Game.succProbability (b.unpredictabilityGame {0}
      (blsQueriedRoundPredictor id hash {0} 1 0)) < 1 := by
  intro hash vrf b S
  have hS : Shamir.authorized params7 S := by unfold Shamir.authorized; decide
  have hnondeg : primePairing.pair d7 (hash 0) (primePairing.G₁.generator d7) ≠ 0 := by
    rw [primePairing_pair_eq]
    decide
  have hinv : ∀ a : ZMod 7, id (a • primePairing.G₁.generator d7) = a := fun a => by
    change a * (1 : ZMod 7) = a; simp
  have hblind := blsBeacon_blindZeroPredictor_succProbability_eq (primePairing.pair d7)
    (primePairing.G₁.generator d7) params7 hash id {0} 0 hnondeg
  have hdl := blsBeacon_dlogPredictor_succProbability_eq_one (primePairing.pair d7)
    (primePairing.G₁.generator d7) params7 hash id id hinv {0} 0
  have hfresh := blsBeacon_queriedRoundPredictor_succProbability_eq_zero (primePairing.pair d7)
    (primePairing.G₁.generator d7) params7 hash id id (by decide : (1 : Fin 3) ∉ ({0} : Finset _)) 0
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  rw [hcard] at hblind
  exact ⟨blsBeaconToVRF_completeOn _ _ params7 hash id,
    blsBeaconToVRF_stronglyUniqueOn (primePairing.pair_right_generator_injective d7)
      params7 hash id,
    congrArg Prod.fst (blsBeacon_combine_eq_vrf_eval _ _ params7 hash id α tail hS 0),
    hblind.1, hblind.2, hdl.1, hdl.2, hfresh.1, hfresh.2⟩

/-- Broken-group uniform strict oracle-PPT predictor on `primeDecodablePairing` at `d7`: decodes
`α` directly from `commits.headD []`, queries `(.hash, encNat 0)` for `h`, and outputs
`(0, ((α * h) % 7).bits)`. -/
private def primeDecodableBeaconBreaker :
    WordBeaconPredictor primeDecodablePairing.toPairingGroupFamily :=
  fun _ _ commits _ => do
    let hWord ← List.take 3 <$> ProbOracleComp.query (BeaconOracleOp.hash, encNat 0)
    return (0, ((ofBits (commits.headD []) * ofBits hWord) % 7).bits)

private theorem isOraclePPT_primeDecodableBeaconBreaker :
    primeDecodableBeaconBreaker.IsOraclePPT := by
  unfold WordBeaconPredictor.IsOraclePPT primeDecodableBeaconBreaker
  have _ := Decoder.nat.computableInPolyTime
  realize_ppt

private theorem take_three_primeEncode_d7 (h : ZMod 7) :
    List.take 3 (primeDecodablePairing.G₀.encode d7 h) = primeDecodablePairing.G₀.encode d7 h := by
  fin_cases h <;> decide

private theorem primeDecodableBeaconBreaker_inner_eq_true (n αNat : ℕ) :
    (Protocols.ROMSignature.oracle (ZMod 7) (encNat 0) []).bind (fun a =>
      PMF.map (fun x => x.1)
        ((OracleComp.interpret (Protocols.ROMSignature.oracle (ZMod 7))
              ((primeDecodablePairing.blsNativeROMScheme n d7).verify
                ((αNat : ZMod 7) • (1 : ZMod 7)).val.bits (encNat 0)
                (ofBits ((αNat : ZMod 7) • (1 : ZMod 7)).val.bits *
                  ofBits (List.take 3 a.1.val.bits) % 7).bits)).run
          a.2)) = PMF.pure true := by
  have horacle : Protocols.ROMSignature.oracle (ZMod 7) (encNat 0) [] =
      (PMF.uniformOfFintype (ZMod 7)).map fun h => (h, [(encNat 0, h)]) :=
    Protocols.ROMSignature.run_oracle_of_lookup_eq_none rfl
  rw [horacle, PMF.bind_map]
  have hstep : ∀ h : ZMod 7,
      PMF.map (fun x => x.1)
        ((OracleComp.interpret (Protocols.ROMSignature.oracle (ZMod 7))
              ((primeDecodablePairing.blsNativeROMScheme n d7).verify
                ((αNat : ZMod 7) • (1 : ZMod 7)).val.bits (encNat 0)
                (ofBits ((αNat : ZMod 7) • (1 : ZMod 7)).val.bits *
                  ofBits (List.take 3 h.val.bits) % 7).bits)).run
          [(encNat 0, h)]) = PMF.pure true := by
    intro h
    simp only [DecodablePairingGroupFamily.blsNativeROMScheme, interp_norm]
    rw [Protocols.ROMSignature.run_oracle_of_lookup_eq_some (c := h) (by simp)]
    simp only [pmf_norm]
    have htake : List.take 3 h.val.bits = h.val.bits := take_three_primeEncode_d7 h
    have hbits : ∀ m : ℕ, ofBits m.bits = m := fun m => Decoder.nat.decode_enc m
    rw [htake, hbits, hbits]
    have hmul : ((((αNat : ZMod 7) • (1 : ZMod 7)).val * h.val) % 7).bits =
        primeDecodablePairing.G₀.encode d7 ((αNat : ZMod 7) • h) := by
      change (((((αNat : ZMod 7) * 1).val * h.val) % 7).bits) = (((αNat : ZMod 7) * h).val).bits
      simp [ZMod.val_mul]
    rw [hmul]
    have his : primeDecodablePairing.isElem₀ (d7,
        primeDecodablePairing.G₀.encode d7 ((αNat : ZMod 7) • h)) = true := by
      change (primeDecodablePairing.decode₀ d7
        (primeDecodablePairing.G₀.encode d7 ((αNat : ZMod 7) • h))).isSome = true
      rw [primeDecodablePairing.decode₀_encode]
      rfl
    have hpair : primeDecodablePairing.pairEncoded
          (d7, primeDecodablePairing.G₀.encode d7 h,
            primeDecodablePairing.G₁.encode d7
              ((αNat : ZMod 7) • primeDecodablePairing.G₁.generator d7)) =
        primeDecodablePairing.pairEncoded
          (d7, primeDecodablePairing.G₀.encode d7 ((αNat : ZMod 7) • h),
            primeDecodablePairing.G₁.encode d7 (primeDecodablePairing.G₁.generator d7)) := by
      rw [primeDecodablePairing.pairEncoded_encode, primeDecodablePairing.pairEncoded_encode]
      congr 1
      change h * ((αNat : ZMod 7) * 1) = ((αNat : ZMod 7) * h) * 1
      ring
    have hpair' : primePairEncoded (d7, h.val.bits, ((αNat : ZMod 7) • (1 : ZMod 7)).val.bits) =
        primePairEncoded (d7, ((αNat : ZMod 7) • h).val.bits, (1 : ZMod 7).val.bits) := hpair
    simp only [his, hpair', decide_true, Bool.and_self]
  simp_rw [Function.comp_def, hstep]
  exact PMF.bind_const _ _

private theorem primeDecodableBeaconBreaker_game_eq_true (n : ℕ) :
    blsBeaconUnpredictabilityGame primeDecodablePairing cfg7 primeDecodableBeaconBreaker n =
      PMF.pure true := by
  unfold blsBeaconUnpredictabilityGame primeDecodableBeaconBreaker
  simp only [cfg7, runWith_norm, wordBLSBeaconOracle, pmf_norm, List.contains_nil,
    Bool.not_false, Bool.and_true]
  have hhead : ∀ (αNat : ℕ) (rNats : List ℕ),
      (List.ofFn fun k : Fin (1 + 1) =>
        (Shamir.Feldman.commit
          (Shamir.zmodShamirParams (cfg7.threshold_lt_numParties n) (cfg7.numParties_lt_order n))
          (1 : ZMod 7) (fun k => (rNats.getD k.val 0 : ZMod 7)) (αNat : ZMod 7) k).val.bits).headD
        [] = ((αNat : ZMod 7) • (1 : ZMod 7)).val.bits := fun αNat rNats => by
    simp only [List.ofFn_succ, List.headD_cons]
    congr 2
  simp_rw [hhead, primeDecodableBeaconBreaker_inner_eq_true, PMF.bind_const]

/-- Word-level asymptotic unpredictability witnesses on `primeDecodablePairing` at `cfg7`:
(1) `constZeroBeaconPredictor` and `beaconPredictorToThreshBLSForger` are `IsOraclePPT` with exact
game equivalence to `wordThreshBLSEufCmaGame`,
(2) `primeDecodableBeaconBreaker` is `IsOraclePPT`, wins `blsBeaconUnpredictabilityGame` with
exact probability `1`, and refutes `BLSBeaconUnpredictable primeDecodablePairing cfg7`, and
(3) `queriedRoundBeaconPredictor` querying honest party `1 ∉ [0]` on round `0` is `IsOraclePPT`
and rejected with exact `Game.succProbability = 0 < 1`. -/
example (n : ℕ) :
    let A := constZeroBeaconPredictor primeDecodablePairing.toPairingGroupFamily
    let Q := queriedRoundBeaconPredictor primeDecodablePairing.toPairingGroupFamily 1 0
    A.IsOraclePPT ∧
    (beaconPredictorToThreshBLSForger A).IsOraclePPT ∧
    blsBeaconUnpredictabilityGame primeDecodablePairing cfg7 A n =
      BLS.wordThreshBLSEufCmaGame primeDecodablePairing cfg7
        (beaconPredictorToThreshBLSForger A) n ∧
    primeDecodableBeaconBreaker.IsOraclePPT ∧
    Game.succProbability
      (blsBeaconUnpredictabilityGame primeDecodablePairing cfg7 primeDecodableBeaconBreaker n) =
      1 ∧
    ¬ BLSBeaconUnpredictable primeDecodablePairing cfg7 ∧
    Q.IsOraclePPT ∧
    Game.succProbability (blsBeaconUnpredictabilityGame primeDecodablePairing cfg7 Q n) = 0 ∧
    Game.succProbability (blsBeaconUnpredictabilityGame primeDecodablePairing cfg7 Q n) < 1 := by
  intro A Q
  have hA := isOraclePPT_constZeroBeaconPredictor primeDecodablePairing.toPairingGroupFamily
  have h1 : ∀ k, Game.succProbability
      (blsBeaconUnpredictabilityGame primeDecodablePairing cfg7 primeDecodableBeaconBreaker k) =
      1 := fun k => by
    rw [primeDecodableBeaconBreaker_game_eq_true k]
    simp [Game.succProbability]
  have hnot : ¬ BLSBeaconUnpredictable primeDecodablePairing cfg7 := fun hsec =>
    not_negligible_of_eventually_ge (c := 1) one_ne_zero
      (Filter.Eventually.of_forall fun k => (h1 k).ge)
      (hsec primeDecodableBeaconBreaker isOraclePPT_primeDecodableBeaconBreaker)
  have hfresh := blsBeaconUnpredictabilityGame_queriedRound_eq_zero primeDecodablePairing cfg7 1 0 n
    (by change 1 < 3; decide) (by change 1 ∉ ([0] : List ℕ); decide)
  exact ⟨hA, isOraclePPT_beaconPredictorToThreshBLSForger hA,
    blsBeaconUnpredictabilityGame_eq_threshBLSEufCmaGame primeDecodablePairing cfg7 A n,
    isOraclePPT_primeDecodableBeaconBreaker, h1 n, hnot,
    isOraclePPT_queriedRoundBeaconPredictor primeDecodablePairing.toPairingGroupFamily 1 0,
    hfresh.1, hfresh.2⟩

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

/-- Rushing last-revealer abort attack on `abortableXorBeacon` (`Fin 2`, `ZMod 2`): checks
`Complete`, `¬ Unique`, and biasing balanced `P(x) = decide (x = 1)` from `1 / 2` to `3 / 4`, with
exact `beaconBiasAdvantage = 1 / 4`. -/
example :
    let iStar : Fin 2 := 1
    let P : ZMod 2 → Bool := fun x => decide (x = 1)
    let b := abortableXorBeacon (F := ZMod 2) (Party := Fin 2) (Round := ℕ) (1 : ZMod 2) iStar
    b.Complete ∧
    ¬ b.Unique ∧
    Pr[b.beaconBiasGame Finset.univ 0 P (rushingAbortBeaconAttacker iStar P)] = 3 / 4 ∧
    Pr[b.honestBeaconGame Finset.univ 0 P] = 1 / 2 ∧
    b.beaconBiasAdvantage Finset.univ 0 P (rushingAbortBeaconAttacker iStar P) = 1 / 4 := by
  intro iStar P b
  have hg : Function.Surjective fun a : ZMod 2 => a • (1 : ZMod 2) := fun y => ⟨y, by simp⟩
  have hH : (Finset.univ.erase iStar).Nonempty := ⟨0, by decide⟩
  have hbal : 2 * (Finset.univ.filter fun y : ZMod 2 => P y = true).card =
      Fintype.card (ZMod 2) := by decide
  have hrush := abortableXorBeacon_rushingAbort_balanced (F := ZMod 2) (Round := ℕ)
    (1 : ZMod 2) hg iStar hH 0 P hbal
  exact ⟨abortableXorBeacon_complete (1 : ZMod 2) iStar,
    abortableXorBeacon_not_unique (F := ZMod 2) (1 : ZMod 2) iStar 0 (by decide),
    hrush.1, hrush.2.1, hrush.2.2⟩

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
