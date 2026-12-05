/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DamgardJurik.Concrete
import CslibFrontier.Crypto.Computational.NaccacheStern.Concrete
import CslibFrontier.Foundations.Data.ZMod.CRTUnits

/-!
# Concrete tests for Damgård–Jurik and Naccache–Stern security reductions and attacks

Checked concrete parameter instantiations, conditional reduction step witnesses, boundary checks,
and non-vacuity refutations for `Cslib.Crypto.DamgardJurik` (`Concrete.lean`) and
`Cslib.Crypto.NaccacheStern` (`Concrete.lean`).

`BGWBroadcastEnc` (`CslibFrontier/Crypto/Computational/BGWBroadcastEnc.lean`) exposes fixed-group
bilinear algebra and uniform `ZMod q` samplers (`eval_sampleSessionKey_uniform`,
`eval_sampleHeaderC0_uniform`, `eval_decKey_sampleEncHeader`) without an `n`-BDHE hardness
assumption, so it has no non-trivial `Game.IndistinguishableWithin` target in this PR.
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

/-- Checked `s = 2`, `n = 15` totient-trapdoor `s`-DCR lower bound (`≥ 224 / 225`) and refutation
at threshold `ε = 1 / 2`. -/
private theorem damgardJurik_fifteen_s2_totient_sDcr_break :
    (224 / 225 : ℝ≥0) ≤
        Game.advantage
          (sDcrRealGame (fun _ => 15) (fun _ => 2)
            (totientSDcrDistinguisher (fun _ => 15) (fun _ => 2) (fun _ => 8)) 0)
          (sDcrRandomGame (fun _ => 15) (fun _ => 2)
            (totientSDcrDistinguisher (fun _ => 15) (fun _ => 2) (fun _ => 8)) 0) ∧
      ¬ Game.IndistinguishableWithin
          (sDcrRealGame (fun _ => 15) (fun _ => 2))
          (sDcrRandomGame (fun _ => 15) (fun _ => 2))
          (fun _ (_ : Unit) dist =>
            dist = totientSDcrDistinguisher (fun _ => 15) (fun _ => 2) (fun _ => 8))
          (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hlow := one_sub_inv_le_advantage_sDcr_totient
    (fun _ => 15) (fun _ => 2) (fun _ => 8) (k := 0) totient_dvd_eight coprime_eight_fifteen
  simp only [Nat.cast_ofNat] at hlow
  have hnum : (1 : ℝ≥0) - (15 ^ 2 : ℝ≥0)⁻¹ = 224 / 225 := by
    ext
    rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
    norm_num
  rw [hnum] at hlow
  refine ⟨hlow, fun hsec => ?_⟩
  have hle := hsec 0 () (totientSDcrDistinguisher (fun _ => 15) (fun _ => 2) (fun _ => 8)) rfl
  have hge : ((224 / 225 : ℝ≥0) : ℝ) ≤ ((1 / 2 : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.mpr (hlow.trans hle)
  norm_num at hge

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

/-- Checked `s = 1`, `n = 15` specialization matching `dcrRealExperiment`/`dcrRandomExperiment`
(`≥ 14 / 15` trapdoor break) plus a non-trivial `0`-advantage conditional
`djCpa_one_indistinguishableWithin_of_dcr_reduction_le` instantiation for input-ignoring CPA
adversaries. -/
private theorem damgardJurik_fifteen_s1_bridge_and_break :
    (14 / 15 : ℝ≥0) ≤
        Game.advantage
          (sDcrRealGame (fun _ => 15) (fun _ => 1)
            (totientSDcrDistinguisher (fun _ => 15) (fun _ => 1) (fun _ => 8)) 0)
          (sDcrRandomGame (fun _ => 15) (fun _ => 1)
            (totientSDcrDistinguisher (fun _ => 15) (fun _ => 1) (fun _ => 8)) 0) ∧
      Game.IndistinguishableWithin
        (djCpaGame (fun _ => 15) (fun _ => 1) false (State := Unit))
        (djCpaGame (fun _ => 15) (fun _ => 1) true (State := Unit))
        (fun _ (_ : Unit) adv => ∀ k st c₁ c₂, adv.guess k st c₁ = adv.guess k st c₂)
        (fun _ _ => (0 : ℝ≥0)) := by
  have hlow := one_sub_inv_le_advantage_sDcr_totient
    (fun _ => 15) (fun _ => 1) (fun _ => 8) (k := 0) totient_dvd_eight coprime_eight_fifteen
  simp only [Nat.cast_ofNat] at hlow
  have hnum : (1 : ℝ≥0) - (15 ^ 1 : ℝ≥0)⁻¹ = 14 / 15 := by
    ext
    rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
    norm_num
  rw [hnum] at hlow
  refine ⟨hlow, ?_⟩
  let SrcWithin : ℕ → Unit → ((k : ℕ) → (ZMod (15 ^ 2))ˣ → ProbComp Bool) → Prop :=
    fun _ _ dist => ∀ k y₁ y₂, dist k y₁ = dist k y₂
  have hconstDcr :
      Game.IndistinguishableWithin
        (fun (dist : (k : ℕ) → (ZMod (15 ^ 2))ˣ → ProbComp Bool) k =>
          ProbComp.eval (dcrRealExperiment 15 (dist k)))
        (fun (dist : (k : ℕ) → (ZMod (15 ^ 2))ˣ → ProbComp Bool) k =>
          ProbComp.eval (dcrRandomExperiment 15 (dist k)))
        SrcWithin (fun _ _ => (0 : ℝ≥0)) := by
    intro k _ dist hdist
    simp only [dcrRealExperiment, dcrRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
    simp_rw [hdist k _ 1]
    simp only [PMF.bind_const, Game.advantage_self, le_refl]
  have hwithin :
      ∀ k (r : Unit) (adv : DjCpaAdversary (fun _ => 15) (fun _ => 1) Unit) (b : Bool),
        (∀ k' st c₁ c₂, adv.guess k' st c₁ = adv.guess k' st c₂) →
        SrcWithin k r (djCpaToSDcr (fun _ => 15) (fun _ => 1) b adv) := by
    intro k _ adv b hadv k' y₁ y₂
    simp only [djCpaToSDcr]
    exact congrArg (adv.choose k' >>= ·) (funext fun choice => hadv k' choice.state _ _)
  have hred := djCpa_one_indistinguishableWithin_of_dcr_reduction_le
    (State := Unit) (n := fun _ => 15)
    (Within := fun _ (_ : Unit) adv => ∀ k st c₁ c₂, adv.guess k st c₁ = adv.guess k st c₂)
    (SrcWithin := SrcWithin) hconstDcr (fun _ r => r) hwithin
  simpa only [mul_zero] using hred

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

/-- Checked `1`-query IND-CCA2 malleability break (`advantage = 1` and refutation at `q = 1,
ε = 1 / 2`) for `(n = 15, s = 2, d = 8)` and `(n = 15, s = 1, d = 8)`. -/
private theorem damgardJurik_fifteen_cca_malleability_breaks :
    Game.advantage
        (djCcaGame (fun _ => 15) (fun _ => 2) (fun _ => 8) false
          (djMalleabilityAdversary (fun _ => 15) (fun _ => 2)) 0)
        (djCcaGame (fun _ => 15) (fun _ => 2) (fun _ => 8) true
          (djMalleabilityAdversary (fun _ => 15) (fun _ => 2)) 0) = 1 ∧
      ¬ Game.IndistinguishableWithin
          (djCcaGame (fun _ => 15) (fun _ => 2) (fun _ => 8) false (State := Unit))
          (djCcaGame (fun _ => 15) (fun _ => 2) (fun _ => 8) true (State := Unit))
          (DjCcaQueryWithin (fun _ => 15) (fun _ => 2)) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
          (djCcaGame (fun _ => 15) (fun _ => 1) (fun _ => 8) false (State := Unit))
          (djCcaGame (fun _ => 15) (fun _ => 1) (fun _ => 8) true (State := Unit))
          (DjCcaQueryWithin (fun _ => 15) (fun _ => 1)) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact advantage_djCca_malleability_eq_one (fun _ => 15) (fun _ => 2) (fun _ => 8)
      (by decide) (by decide) minFac_fifteen_gt_two totient_dvd_eight coprime_eight_fifteen
  · exact not_djCca_indistinguishableWithin (fun _ => 15) (fun _ => 2) (fun _ => 8)
      (k := 0) (q := 1) (ε := fun _ _ => (1 / 2 : ℝ≥0))
      (by decide) (by decide) minFac_fifteen_gt_two
      totient_dvd_eight coprime_eight_fifteen le_rfl (by norm_num)
  · exact not_djCca_indistinguishableWithin (fun _ => 15) (fun _ => 1) (fun _ => 8)
      (k := 0) (q := 1) (ε := fun _ _ => (1 / 2 : ℝ≥0))
      (by decide) (by decide) (Nat.lt_trans (by decide) minFac_fifteen_gt_two)
      totient_dvd_eight coprime_eight_fifteen le_rfl (by norm_num)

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

private theorem pow_msgModulus_mul_partialCofactor_eq_one {p q k : ℕ} {s : Fin k → ℕ}
    {g : (ZMod (p * q))ˣ} (hkey : ValidKey p q k s g) (i : Fin k) (r : (ZMod (p * q))ˣ) :
    (r ^ msgModulus s) ^ (totientVal p q / s i) = 1 := by
  have hsi_dvd_msg : s i ∣ msgModulus s := dvd_msgModulus s i
  have hsi_dvd_tot : s i ∣ totientVal p q := dvd_trans hsi_dvd_msg hkey.sigma_dvd_totient
  have htot_dvd : totientVal p q ∣ msgModulus s * (totientVal p q / s i) := by
    obtain ⟨t, ht⟩ := hsi_dvd_msg
    have hcomm : s i * t * (totientVal p q / s i) = s i * (totientVal p q / s i) * t := by ring
    rw [ht, hcomm, Nat.mul_div_cancel' hsi_dvd_tot]
    exact dvd_mul_right _ _
  rw [← pow_mul]
  exact ZMod.units_pow_eq_one_of_sub_one_dvd hkey.p_prime hkey.q_prime hkey.p_ne_q
    (dvd_trans (dvd_mul_right _ _) htot_dvd) (dvd_trans (dvd_mul_left _ _) htot_dvd) r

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
  simp only [nsCpaGame, partialCofactorAdversary, hv, ↓reduceIte, encProb, rerand,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, bind_assoc, pure_bind]
  cases b
  · have hconst : ∀ r : (ZMod (p κ * q κ))ˣ,
        (decide (((g κ ^ 0 * r ^ msgModulus (s κ)) ^ e κ) = g κ ^ e κ)) = false := fun r => by
      rw [pow_zero, one_mul, he, pow_msgModulus_mul_partialCofactor_eq_one hkey i r, ← he]
      exact decide_eq_false hne
    simp only [Bool.cond_false, hconst, PMF.bind_const]
  · have hconst : ∀ r : (ZMod (p κ * q κ))ˣ,
        (decide (((g κ ^ 1 * r ^ msgModulus (s κ)) ^ e κ) = g κ ^ e κ)) = true := fun r => by
      rw [pow_one, mul_pow, he, pow_msgModulus_mul_partialCofactor_eq_one hkey i r, mul_one, ← he]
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
(`≥ 14 / 15`), partial-cofactor `φ / 3 = 20` CRT correctness check (`= 1`), and `1`-query
IND-CCA2 refutation (`q = 1, ε = 1 / 2`). -/
private theorem naccacheStern_77_cofactor_partial_and_cca_breaks :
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
      ¬ Game.IndistinguishableWithin
          (nsCcaGame (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5]) (fun _ => g) false
            (State := Unit))
          (nsCcaGame (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5]) (fun _ => g) true
            (State := Unit))
          (NsCcaQueryWithin (fun _ => 7) (fun _ => 11)) (fun _ _ => (1 / 2 : ℝ≥0)) := by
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
  have hcca := not_nsCca_indistinguishableWithin
    (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5]) (fun _ => g) (κ := 0) (qBound := 1)
    (ε := fun _ _ => (1 / 2 : ℝ≥0)) nsValidKey15 ⟨0, by decide⟩ le_rfl (by norm_num)
  exact ⟨hcof, hpart, hcca⟩

/-- Checked `p = 23, q = 31, s = ![3, 5, 11], g = 3` (`σ = 165`) cofactor break (`≥ 164 / 165`),
partial-cofactor `φ / 11 = 60` CRT correctness check (`= 1`), `1`-query IND-CCA2 refutation, and
a non-trivial `0`-advantage `nsCpa_indistinguishableWithin_of_reduction_le` instantiation for
input-ignoring CPA adversaries. -/
private theorem naccacheStern_713_cofactor_partial_cca_and_reduction :
    let g : (ZMod (23 * 31))ˣ := ZMod.unitOfCoprime 3 (by decide)
    (164 / 165 : ℝ≥0) ≤
        Game.advantage
          (nsSigmaResRealGame (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11])
            (cofactorDistinguisher (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11])) 0)
          (nsSigmaResRandomGame (fun _ => 23) (fun _ => 31)
            (cofactorDistinguisher (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11])) 0) ∧
      Game.advantage
          (nsCpaGame (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g) false
            (partialCofactorAdversary (fun _ => 23) (fun _ => 31) (fun _ => g) (fun _ => 60)) 0)
          (nsCpaGame (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g) true
            (partialCofactorAdversary (fun _ => 23) (fun _ => 31) (fun _ => g) (fun _ => 60)) 0) =
        1 ∧
      ¬ Game.IndistinguishableWithin
          (nsCcaGame (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g) false
            (State := Unit))
          (nsCcaGame (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g) true
            (State := Unit))
          (NsCcaQueryWithin (fun _ => 23) (fun _ => 31)) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      Game.IndistinguishableWithin
        (nsCpaGame (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g) false
          (State := Unit))
        (nsCpaGame (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g) true
          (State := Unit))
        (fun _ (_ : Unit) adv => ∀ κ st c₁ c₂, adv.guess κ st c₁ = adv.guess κ st c₂)
        (fun _ _ => (0 : ℝ≥0)) := by
  intro g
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
  have hcca := not_nsCca_indistinguishableWithin
    (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g) (κ := 0) (qBound := 1)
    (ε := fun _ _ => (1 / 2 : ℝ≥0)) nsValidKey165 ⟨0, by decide⟩ le_rfl (by norm_num)
  let SrcWithin : ℕ → Unit → ((κ : ℕ) → (ZMod (23 * 31))ˣ → ProbComp Bool) → Prop :=
    fun _ _ dist => ∀ κ y₁ y₂, dist κ y₁ = dist κ y₂
  have hconstRes :
      Game.IndistinguishableWithin
        (nsSigmaResRealGame (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]))
        (nsSigmaResRandomGame (fun _ => 23) (fun _ => 31))
        SrcWithin (fun _ _ => (0 : ℝ≥0)) := by
    intro κ _ dist hdist
    simp only [nsSigmaResRealGame, nsSigmaResRandomGame, ProbComp.eval_bind, ProbComp.eval_uniform]
    simp_rw [hdist κ _ 1]
    simp only [PMF.bind_const, Game.advantage_self, le_refl]
  have hwithin :
      ∀ κ (r : Unit) (adv : NsCpaAdversary (fun _ => 23) (fun _ => 31) Unit) (b : Bool),
        (∀ κ' st c₁ c₂, adv.guess κ' st c₁ = adv.guess κ' st c₂) →
        SrcWithin κ r
          (nsCpaToSigmaRes (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g) b
            adv) := by
    intro κ _ adv b hadv κ' y₁ y₂
    simp only [nsCpaToSigmaRes]
    refine congrArg (adv.choose κ' >>= ·) (funext fun choice => ?_)
    by_cases hvalid :
        (choice.msg₀ < msgModulus ![3, 5, 11] && choice.msg₁ < msgModulus ![3, 5, 11]) = true
    · simp only [hvalid, ↓reduceIte]
      exact hadv κ' choice.state _ _
    · simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
  have hred := nsCpa_indistinguishableWithin_of_reduction_le
    (State := Unit) (p := fun _ => 23) (q := fun _ => 31)
    (s := fun _ => ![3, 5, 11]) (g := fun _ => g)
    (Within := fun _ (_ : Unit) adv => ∀ κ st c₁ c₂, adv.guess κ st c₁ = adv.guess κ st c₂)
    (SrcWithin := SrcWithin) hconstRes (fun _ r => r) hwithin
  refine ⟨hcof, hpart, hcca, by simpa only [mul_zero] using hred⟩

end CslibFrontierTests.Crypto.ConcreteHomomorphicBroadcastPke
