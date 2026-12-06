/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DamgardJurik.Concrete
import CslibFrontier.Crypto.Computational.NaccacheStern.Concrete

/-!
# Concrete tests for Damgård–Jurik and Naccache–Stern bounds and attacks

Checked parameter instantiations, pointwise CPA-to-residuosity advantage reduction witnesses,
trapdoor breaks, and subtle boundary checks for `Cslib.Crypto.DamgardJurik` (`Concrete.lean`)
and `Cslib.Crypto.NaccacheStern` (`Concrete.lean`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteHomomorphicBroadcastPke

open Cslib
open Cslib.Crypto
open Cslib.Crypto.DamgardJurik
open Cslib.Crypto.NaccacheStern
open Cslib.Probability
open scoped NNReal

/-! ### Damgård–Jurik concrete instances (`n = 15`, `d = 8`) -/

private lemma minFac_fifteen_gt_two : 2 < Nat.minFac 15 := by
  have hp : (Nat.minFac 15).Prime := Nat.minFac_prime (by decide)
  have hd : Nat.minFac 15 ∣ 15 := Nat.minFac_dvd 15
  have hne2 : Nat.minFac 15 ≠ 2 := fun h => absurd (h ▸ hd) (by decide)
  have := hp.two_le
  omega

private lemma totient_dvd_eight : Nat.totient 15 ∣ 8 := by decide
private lemma coprime_eight_fifteen : Nat.Coprime 8 15 := by decide

/-- Explicit `s = 1`, `n = 15` distinguishing CPA adversary testing `c ^ 8 ≠ 1`. -/
private def djFifteenTrapdoorCpaAdversary : DjCpaAdversary (fun _ => 15) (fun _ => 1) Unit where
  choose _ := pure ⟨0, 1, ()⟩
  guess _ _ c := pure (decide (c ^ 8 ≠ 1))

private theorem djFifteenTrapdoorCpa_bit (b : Bool) :
    djCpaGame (fun _ => 15) (fun _ => 1) b djFifteenTrapdoorCpaAdversary 0 = PMF.pure b := by
  have hpow : ∀ (m : ZMod (15 ^ 1)) (r : (ZMod (15 ^ (1 + 1)))ˣ),
      (enc m r ^ 8 = 1) ↔ m = 0 := by
    intro m r
    constructor
    · intro h
      have hdec := congrArg (dec (n := 15) (s := 1) 8) h
      have hdm := dec_pow (n := 15) (s := 1) (by decide) (by have := minFac_fifteen_gt_two; omega)
        totient_dvd_eight coprime_eight_fifteen m r 8
      rw [hdm] at hdec
      have h1 : dec (n := 15) (s := 1) 8 (1 : ZMod (15 ^ (1 + 1))) = 0 := by
        simpa [DamgardJurik.enc, ZMod.val_zero] using dec_enc (n := 15) (s := 1)
          (by decide) (by have := minFac_fifteen_gt_two; omega)
          totient_dvd_eight coprime_eight_fifteen 0 1
      rw [h1] at hdec
      have hu : IsUnit (8 : ZMod (15 ^ 1)) :=
        (ZMod.isUnit_iff_coprime 8 (15 ^ 1)).mpr (by decide)
      exact hu.mul_right_eq_zero.mp hdec
    · rintro rfl
      have hunit : DamgardJurik.enc (n := 15) (s := 1) 0 r = (r : ZMod (15 ^ 2)) ^ 15 := by
        simp [DamgardJurik.enc]
      have htot := pow_pow_totient_eq_one 15 r
      rw [pow_one] at htot
      rw [hunit, show (8 : ℕ) = Nat.totient 15 * 1 by decide, pow_mul, htot, one_pow]
  simp only [djCpaGame, djFifteenTrapdoorCpaAdversary, djEncProb, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  cases b
  · have hconst : ∀ r : (ZMod (15 ^ (1 + 1)))ˣ,
        decide (DamgardJurik.enc (n := 15) (s := 1) 0 r ^ 8 ≠ 1) = false := fun r =>
      decide_eq_false (not_not.mpr ((hpow 0 r).mpr rfl))
    simp only [Bool.cond_false, hconst, PMF.bind_const]
  · have hconst : ∀ r : (ZMod (15 ^ (1 + 1)))ˣ,
        decide (DamgardJurik.enc (n := 15) (s := 1) 1 r ^ 8 ≠ 1) = true := fun r =>
      decide_eq_true fun h => (by decide : (1 : ZMod (15 ^ 1)) ≠ 0) ((hpow 1 r).mp h)
    simp only [Bool.cond_true, hconst, PMF.bind_const]

/-- Checked `s = 2`, `n = 15` totient-trapdoor `s`-DCR lower bound (`≥ 224 / 225`) and unfolding
check for exposed `totientSDcrDistinguisher` under `module`. -/
private theorem damgardJurik_fifteen_s2_totient_sDcr_break :
    (224 / 225 : ℝ≥0) ≤
        Game.advantage
          (sDcrRealGame (fun _ => 15) (fun _ => 2)
            (totientSDcrDistinguisher (fun _ => 15) (fun _ => 2) (fun _ => 8)) 0)
          (sDcrRandomGame (fun _ => 15) (fun _ => 2)
            (totientSDcrDistinguisher (fun _ => 15) (fun _ => 2) (fun _ => 8)) 0) ∧
      totientSDcrDistinguisher (fun _ => 15) (fun _ => 2) (fun _ => 8) 0 1 = pure true := by
  have hlow := one_sub_inv_le_advantage_sDcr_totient
    (fun _ => 15) (fun _ => 2) (fun _ => 8) (k := 0) totient_dvd_eight coprime_eight_fifteen
  simp only [Nat.cast_ofNat] at hlow
  have hnum : (1 : ℝ≥0) - (15 ^ 2 : ℝ≥0)⁻¹ = 224 / 225 := by
    ext
    rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
    norm_num
  rw [hnum] at hlow
  refine ⟨hlow, ?_⟩
  simp [totientSDcrDistinguisher]

/-- Checked `s = 3 = Nat.minFac 15`, `n = 15` totient-trapdoor `s`-DCR lower bound
(`≥ 3374 / 3375`), exercising the bound without `s < minFac n`. -/
private theorem damgardJurik_fifteen_s3_minFac_totient_sDcr_break :
    (3374 / 3375 : ℝ≥0) ≤
      Game.advantage
        (sDcrRealGame (fun _ => 15) (fun _ => 3)
          (totientSDcrDistinguisher (fun _ => 15) (fun _ => 3) (fun _ => 8)) 0)
        (sDcrRandomGame (fun _ => 15) (fun _ => 3)
          (totientSDcrDistinguisher (fun _ => 15) (fun _ => 3) (fun _ => 8)) 0) := by
  have hlow := one_sub_inv_le_advantage_sDcr_totient
    (fun _ => 15) (fun _ => 3) (fun _ => 8) (k := 0) totient_dvd_eight coprime_eight_fifteen
  simp only [Nat.cast_ofNat] at hlow
  have hnum : (1 : ℝ≥0) - (15 ^ 3 : ℝ≥0)⁻¹ = 3374 / 3375 := by
    ext
    rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
    norm_num
  rwa [hnum] at hlow

/-- Checked `s = 1`, `n = 15` specialization: `≥ 14 / 15` trapdoor break plus a pointwise
distinguishing `djCpaAdvantage_one_le_dcrAdvantage` witness on `djFifteenTrapdoorCpaAdversary`
whose DCR reduction advantages sum to at least `1`. -/
private theorem damgardJurik_fifteen_s1_bridge_and_break :
    (14 / 15 : ℝ≥0) ≤
        Game.advantage
          (sDcrRealGame (fun _ => 15) (fun _ => 1)
            (totientSDcrDistinguisher (fun _ => 15) (fun _ => 1) (fun _ => 8)) 0)
          (sDcrRandomGame (fun _ => 15) (fun _ => 1)
            (totientSDcrDistinguisher (fun _ => 15) (fun _ => 1) (fun _ => 8)) 0) ∧
      (1 : ℝ≥0) ≤
        Game.advantage (ProbComp.eval (dcrRealExperiment 15
          (djCpaToSDcr (fun _ => 15) (fun _ => 1) false djFifteenTrapdoorCpaAdversary 0)))
          (ProbComp.eval (dcrRandomExperiment 15
            (djCpaToSDcr (fun _ => 15) (fun _ => 1) false djFifteenTrapdoorCpaAdversary 0))) +
        Game.advantage (ProbComp.eval (dcrRealExperiment 15
          (djCpaToSDcr (fun _ => 15) (fun _ => 1) true djFifteenTrapdoorCpaAdversary 0)))
          (ProbComp.eval (dcrRandomExperiment 15
            (djCpaToSDcr (fun _ => 15) (fun _ => 1) true djFifteenTrapdoorCpaAdversary 0))) := by
  have hlow := one_sub_inv_le_advantage_sDcr_totient
    (fun _ => 15) (fun _ => 1) (fun _ => 8) (k := 0) totient_dvd_eight coprime_eight_fifteen
  simp only [Nat.cast_ofNat] at hlow
  have hnum : (1 : ℝ≥0) - (15 ^ 1 : ℝ≥0)⁻¹ = 14 / 15 := by
    ext
    rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
    norm_num
  rw [hnum] at hlow
  have hcpa : Game.advantage (djCpaGame (fun _ => 15) (fun _ => 1) false
        djFifteenTrapdoorCpaAdversary 0)
      (djCpaGame (fun _ => 15) (fun _ => 1) true djFifteenTrapdoorCpaAdversary 0) = 1 := by
    rw [djFifteenTrapdoorCpa_bit false, djFifteenTrapdoorCpa_bit true,
      Game.advantage_pure_false_left, Game.succProbability]
    simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
  refine ⟨hlow, hcpa ▸ djCpaAdvantage_one_le_dcrAdvantage (fun _ => 15)
    djFifteenTrapdoorCpaAdversary 0⟩

/-- `s = 0` boundary check: `sDcrRealGame` and `sDcrRandomGame` coincide (`advantage = 0`). -/
private theorem damgardJurik_fifteen_s0_boundary :
    Game.advantage
      (sDcrRealGame (fun _ => 15) (fun _ => 0)
        (totientSDcrDistinguisher (fun _ => 15) (fun _ => 0) (fun _ => 8)) 0)
      (sDcrRandomGame (fun _ => 15) (fun _ => 0)
        (totientSDcrDistinguisher (fun _ => 15) (fun _ => 0) (fun _ => 8)) 0) = 0 := by
  have heq :
      sDcrRealGame (fun _ => 15) (fun _ => 0)
        (totientSDcrDistinguisher (fun _ => 15) (fun _ => 0) (fun _ => 8)) 0 =
      sDcrRandomGame (fun _ => 15) (fun _ => 0)
        (totientSDcrDistinguisher (fun _ => 15) (fun _ => 0) (fun _ => 8)) 0 := by
    simp only [sDcrRealGame, sDcrRandomGame, pow_zero, pow_one]
  rw [heq, Game.advantage_self]

/-- Checked `1`-query IND-CCA2 malleability breaks (`advantage = 1`, `DjCcaQueryWithin` `1`-query
bound, and challenge-rejection boundary for exposed `djDecOracle`). -/
private theorem damgardJurik_fifteen_cca_malleability_breaks (cStar : ZMod (15 ^ 3)) :
    Game.advantage
        (djCcaGame (fun _ => 15) (fun _ => 2) (fun _ => 8) false
          (djMalleabilityAdversary (fun _ => 15) (fun _ => 2)) 0)
        (djCcaGame (fun _ => 15) (fun _ => 2) (fun _ => 8) true
          (djMalleabilityAdversary (fun _ => 15) (fun _ => 2)) 0) = 1 ∧
      Game.advantage
        (djCcaGame (fun _ => 15) (fun _ => 1) (fun _ => 8) false
          (djMalleabilityAdversary (fun _ => 15) (fun _ => 1)) 0)
        (djCcaGame (fun _ => 15) (fun _ => 1) (fun _ => 8) true
          (djMalleabilityAdversary (fun _ => 15) (fun _ => 1)) 0) = 1 ∧
      DjCcaQueryWithin (fun _ => 15) (fun _ => 2) 0 1
        (djMalleabilityAdversary (fun _ => 15) (fun _ => 2)) ∧
      djDecOracle (n := 15) (s := 2) 8 (some cStar) cStar () = PMF.pure (none, ()) := by
  refine ⟨?_, ?_, djMalleabilityAdversary_isQueryBounded (fun _ => 15) (fun _ => 2) le_rfl, ?_⟩
  · exact advantage_djCca_malleability_eq_one (fun _ => 15) (fun _ => 2) (fun _ => 8)
      (by decide) (by decide) minFac_fifteen_gt_two totient_dvd_eight coprime_eight_fifteen
  · exact advantage_djCca_malleability_eq_one (fun _ => 15) (fun _ => 1) (fun _ => 8)
      (by decide) (by decide) (Nat.lt_trans (by decide) minFac_fifteen_gt_two)
      totient_dvd_eight coprime_eight_fifteen
  · simp [djDecOracle]

/-! ### Naccache–Stern concrete instances (`σ = 15` and `σ = 165`) -/

private lemma nsValidKey15 :
    ValidKey 7 11 2 ![3, 5] (ZMod.unitOfCoprime 2 (by decide)) := by decide +kernel

private lemma nsValidKey165 :
    ValidKey 23 31 3 ![3, 5, 11] (ZMod.unitOfCoprime 3 (by decide)) := by decide +kernel

/-- Single-factor partial-trapdoor CRT adversary for test checks: tests `c ^ e κ = g κ ^ e κ`. -/
private def partialCofactorAdversary (p q : ℕ → ℕ) (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ)
    (e : ℕ → ℕ) : NsCpaAdversary p q Unit where
  choose _ := pure ⟨0, 1, ()⟩
  guess κ _ c := pure (decide (c ^ e κ = g κ ^ e κ))

private theorem nsCpaGame_partialCofactor_bit (p q : ℕ → ℕ) {len : ℕ → ℕ}
    (s : (κ : ℕ) → Fin (len κ) → ℕ) (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ)
    (e : ℕ → ℕ) [∀ κ, NeZero (p κ * q κ)] {κ : ℕ}
    (hkey : ValidKey (p κ) (q κ) (len κ) (s κ) (g κ)) (i : Fin (len κ))
    (he : e κ = totientVal (p κ) (q κ) / s κ i) (b : Bool) :
    nsCpaGame p q s g b (partialCofactorAdversary p q g e) κ = PMF.pure b := by
  have hmsg2 : 2 ≤ msgModulus (s κ) := (hkey.s_prime i).two_le.trans
    (Nat.le_of_dvd (msgModulus_pos fun j => (hkey.s_prime j).pos) (dvd_msgModulus (s κ) i))
  have hv : (0 < msgModulus (s κ) && 1 < msgModulus (s κ)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hne : (1 : (ZMod (p κ * q κ))ˣ) ≠ g κ ^ e κ := by
    rw [he]
    exact (hkey.gen_nontrivial i).symm
  have hpow0 : ∀ r : (ZMod (p κ * q κ))ˣ, (r ^ msgModulus (s κ)) ^ e κ = 1 := fun r => by
    have hres : (r ^ msgModulus (s κ)) ^ (totientVal (p κ) (q κ) / msgModulus (s κ)) = 1 :=
      (isSigmaResidue_iff_pow_cofactor_eq_one hkey.p_prime hkey.q_prime hkey.p_ne_q
        hkey.sigma_dvd_totient hkey.coprime_sigma_cofactor _).mp ⟨r, rfl⟩
    have hsplit : totientVal (p κ) (q κ) / s κ i =
        totientVal (p κ) (q κ) / msgModulus (s κ) * (msgModulus (s κ) / s κ i) :=
      Nat.div_eq_of_eq_mul_left (hkey.s_prime i).pos <| by
        rw [Nat.mul_assoc, Nat.div_mul_cancel (dvd_msgModulus (s κ) i),
          Nat.div_mul_cancel hkey.sigma_dvd_totient]
    rw [he, hsplit, pow_mul, hres, one_pow]
  simp only [nsCpaGame, partialCofactorAdversary, hv, ↓reduceIte, encProb, rerand,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, bind_assoc, pure_bind]
  cases b
  · have hconst : ∀ r : (ZMod (p κ * q κ))ˣ,
        decide ((g κ ^ 0 * r ^ msgModulus (s κ)) ^ e κ = g κ ^ e κ) = false := fun r => by
      rw [pow_zero, one_mul, hpow0 r]
      exact decide_eq_false hne
    simp only [Bool.cond_false, hconst, PMF.bind_const]
  · have hconst : ∀ r : (ZMod (p κ * q κ))ˣ,
        decide ((g κ ^ 1 * r ^ msgModulus (s κ)) ^ e κ = g κ ^ e κ) = true := fun r => by
      rw [pow_one, mul_pow, hpow0 r, mul_one]
      exact decide_eq_true rfl
    simp only [Bool.cond_true, hconst, PMF.bind_const]

private theorem advantage_nsCpa_partialCofactor_eq_one (p q : ℕ → ℕ) {len : ℕ → ℕ}
    (s : (κ : ℕ) → Fin (len κ) → ℕ) (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ)
    (e : ℕ → ℕ) [∀ κ, NeZero (p κ * q κ)] {κ : ℕ}
    (hkey : ValidKey (p κ) (q κ) (len κ) (s κ) (g κ)) (i : Fin (len κ))
    (he : e κ = totientVal (p κ) (q κ) / s κ i) :
    Game.advantage (nsCpaGame p q s g false (partialCofactorAdversary p q g e) κ)
      (nsCpaGame p q s g true (partialCofactorAdversary p q g e) κ) = 1 := by
  rw [nsCpaGame_partialCofactor_bit p q s g e hkey i he false,
    nsCpaGame_partialCofactor_bit p q s g e hkey i he true,
    Game.advantage_pure_false_left, Game.succProbability]
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- Checked `p = 7, q = 11, s = ![3, 5], g = 2` (`σ = 15`) full-totient cofactor break
(`≥ 14 / 15`), partial-cofactor `φ / 3 = 20` CRT break (`= 1`), `1`-query IND-CCA2 break (`= 1`),
`NsCcaQueryWithin` bound, and challenge-rejection boundary for exposed `nsDecOracle`. -/
private theorem naccacheStern_77_cofactor_partial_and_cca_breaks (cStar : (ZMod (7 * 11))ˣ) :
    let g : (ZMod (7 * 11))ˣ := ZMod.unitOfCoprime 2 (by decide)
    (14 / 15 : ℝ≥0) ≤
        Game.advantage
          (nsSigmaResRealGame (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5])
            (cofactorDistinguisher (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5])) 0)
          (nsSigmaResRandomGame (fun _ => 7) (fun _ => 11)
            (cofactorDistinguisher (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5])) 0) ∧
      Game.advantage
          (nsCpaGame (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5]) (fun _ => g) false
            (partialCofactorAdversary (fun _ => 7) (fun _ => 11) (fun _ => g) (fun _ => 20)) 0)
          (nsCpaGame (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5]) (fun _ => g) true
            (partialCofactorAdversary (fun _ => 7) (fun _ => 11) (fun _ => g) (fun _ => 20)) 0) =
        1 ∧
      Game.advantage
          (nsCcaGame (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5]) (fun _ => g) false
            (nsMalleabilityAdversary (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5]) (fun _ => g))
            0)
          (nsCcaGame (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5]) (fun _ => g) true
            (nsMalleabilityAdversary (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5]) (fun _ => g))
            0) = 1 ∧
      NsCcaQueryWithin (fun _ => 7) (fun _ => 11) 0 1
        (nsMalleabilityAdversary (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5]) (fun _ => g)) ∧
      nsDecOracle 7 11 ![3, 5] g (some cStar) cStar () = PMF.pure (none, ()) := by
  intro g
  have hmod15 : msgModulus ![3, 5] = 15 := by decide
  have hcof := one_sub_inv_le_advantage_nsSigmaRes_cofactor
    (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5]) (κ := 0) nsValidKey15
  rw [hmod15] at hcof
  simp only [Nat.cast_ofNat] at hcof
  have hnum : (1 : ℝ≥0) - (15 : ℝ≥0)⁻¹ = 14 / 15 := by
    ext
    rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
    norm_num
  rw [hnum] at hcof
  have hpart := advantage_nsCpa_partialCofactor_eq_one
    (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5]) (fun _ => g) (fun _ => 20) (κ := 0)
    nsValidKey15 ⟨0, by decide⟩ (by decide)
  have hcca := advantage_nsCca_malleability_eq_one
    (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5]) (fun _ => g) (κ := 0)
    nsValidKey15 ⟨0, by decide⟩
  have hqb := nsMalleabilityAdversary_isQueryBounded
    (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5]) (fun _ => g) (κ := 0) (qBound := 1) le_rfl
  exact ⟨hcof, hpart, hcca, hqb, by simp [nsDecOracle]⟩

/-- Checked `p = 23, q = 31, s = ![3, 5, 11], g = 3` (`σ = 165`) cofactor break (`≥ 164 / 165`),
partial-cofactor `φ / 11 = 60` CRT break (`= 1`), `1`-query IND-CCA2 break (`= 1`), and pointwise
`nsCpaAdvantage_le_sigmaResAdvantage` witness on `partialCofactorAdversary` (`1 ≤ sum`). -/
private theorem naccacheStern_713_cofactor_partial_cca_and_reduction :
    let g : (ZMod (23 * 31))ˣ := ZMod.unitOfCoprime 3 (by decide)
    let adv := partialCofactorAdversary (fun _ => 23) (fun _ => 31) (fun _ => g) (fun _ => 60)
    (164 / 165 : ℝ≥0) ≤
        Game.advantage
          (nsSigmaResRealGame (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11])
            (cofactorDistinguisher (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11])) 0)
          (nsSigmaResRandomGame (fun _ => 23) (fun _ => 31)
            (cofactorDistinguisher (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11])) 0) ∧
      Game.advantage
          (nsCcaGame (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g) false
            (nsMalleabilityAdversary (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11])
              (fun _ => g)) 0)
          (nsCcaGame (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g) true
            (nsMalleabilityAdversary (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11])
              (fun _ => g)) 0) = 1 ∧
      (1 : ℝ≥0) ≤
        Game.advantage
          (nsSigmaResRealGame (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11])
            (nsCpaToSigmaRes (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g)
              false adv) 0)
          (nsSigmaResRandomGame (fun _ => 23) (fun _ => 31)
            (nsCpaToSigmaRes (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g)
              false adv) 0) +
        Game.advantage
          (nsSigmaResRealGame (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11])
            (nsCpaToSigmaRes (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g)
              true adv) 0)
          (nsSigmaResRandomGame (fun _ => 23) (fun _ => 31)
            (nsCpaToSigmaRes (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g)
              true adv) 0) := by
  intro g adv
  have hmod165 : msgModulus ![3, 5, 11] = 165 := by decide
  have hcof := one_sub_inv_le_advantage_nsSigmaRes_cofactor
    (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (κ := 0) nsValidKey165
  rw [hmod165] at hcof
  simp only [Nat.cast_ofNat] at hcof
  have hnum : (1 : ℝ≥0) - (165 : ℝ≥0)⁻¹ = 164 / 165 := by
    ext
    rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
    norm_num
  rw [hnum] at hcof
  have hpart := advantage_nsCpa_partialCofactor_eq_one
    (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g) (fun _ => 60) (κ := 0)
    nsValidKey165 ⟨2, by decide⟩ (by decide)
  have hcca := advantage_nsCca_malleability_eq_one
    (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g) (κ := 0)
    nsValidKey165 ⟨0, by decide⟩
  exact ⟨hcof, hcca, hpart ▸ nsCpaAdvantage_le_sigmaResAdvantage
    (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g) adv 0⟩

/-- Boundary test: `nsCpaGame` and `nsCcaGame` return `PMF.pure false` whenever either chosen
plaintext meets or exceeds `msgModulus (s κ)`. -/
private theorem naccacheStern_outOfRange_returns_pure_false (b : Bool) (m₀ m₁ : ℕ)
    (hoor : ¬ (m₀ < 15 ∧ m₁ < 15)) :
    let g : (ZMod (7 * 11))ˣ := ZMod.unitOfCoprime 2 (by decide)
    let cpaAdv : NsCpaAdversary (fun _ => 7) (fun _ => 11) Unit :=
      ⟨fun _ => pure ⟨m₀, m₁, ()⟩, fun _ _ _ => pure true⟩
    let ccaAdv : NsCcaAdversary (fun _ => 7) (fun _ => 11) Unit :=
      ⟨fun _ => pure ⟨m₀, m₁, ()⟩, fun _ _ _ => pure true⟩
    nsCpaGame (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5]) (fun _ => g) b cpaAdv 0 =
        PMF.pure false ∧
      nsCcaGame (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5]) (fun _ => g) b ccaAdv 0 =
        PMF.pure false := by
  intro g cpaAdv ccaAdv
  have hmod15 : msgModulus ![3, 5] = 15 := by decide
  have hcond : ¬ (m₀ < msgModulus ![3, 5] ∧ m₁ < msgModulus ![3, 5]) := hmod15 ▸ hoor
  refine ⟨?_, ?_⟩
  · simp [nsCpaGame, cpaAdv, hcond]
  · simp [nsCcaGame, ccaAdv, hcond]

end CslibFrontierTests.Crypto.ConcreteHomomorphicBroadcastPke
