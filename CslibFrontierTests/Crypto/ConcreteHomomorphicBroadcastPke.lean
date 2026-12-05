/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.DamgardJurik.Concrete
public import CslibFrontier.Crypto.Computational.NaccacheStern.Concrete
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

public section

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
theorem damgardJurik_fifteen_s2_totient_sDcr_break :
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
    (fun _ => 15) (fun _ => 2) (fun _ => 8) (k := 0)
    (by decide) minFac_fifteen_gt_two totient_dvd_eight coprime_eight_fifteen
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

/-- Checked `s = 1`, `n = 15` specialization matching `dcrRealExperiment`/`dcrRandomExperiment`
(`≥ 14 / 15` trapdoor break) plus an unconditional
`djCpa_one_indistinguishableWithin_of_dcr_reduction_le` witness with `ε = 1`. -/
theorem damgardJurik_fifteen_s1_bridge_and_break :
    (14 / 15 : ℝ≥0) ≤
        Game.advantage
          (sDcrRealGame (fun _ => 15) (fun _ => 1)
            (totientSDcrDistinguisher (fun _ => 15) (fun _ => 1) (fun _ => 8)) 0)
          (sDcrRandomGame (fun _ => 15) (fun _ => 1)
            (totientSDcrDistinguisher (fun _ => 15) (fun _ => 1) (fun _ => 8)) 0) ∧
      Game.IndistinguishableWithin
        (djCpaGame (fun _ => 15) (fun _ => 1) false (State := Unit))
        (djCpaGame (fun _ => 15) (fun _ => 1) true (State := Unit))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)) := by
  have hlow := one_sub_inv_le_advantage_sDcr_totient
    (fun _ => 15) (fun _ => 1) (fun _ => 8) (k := 0)
    (by decide) (Nat.lt_trans (by decide) minFac_fifteen_gt_two)
    totient_dvd_eight coprime_eight_fifteen
  simp only [Nat.cast_ofNat] at hlow
  have hnum : (1 : ℝ≥0) - (15 ^ 1 : ℝ≥0)⁻¹ = 14 / 15 := by
    ext
    rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
    norm_num
  rw [hnum] at hlow
  refine ⟨hlow, ?_⟩
  have htriv :
      Game.IndistinguishableWithin
        (fun (dist : (k : ℕ) → (ZMod (15 ^ 2))ˣ → ProbComp Bool) k =>
          ProbComp.eval (dcrRealExperiment 15 (dist k)))
        (fun (dist : (k : ℕ) → (ZMod (15 ^ 2))ˣ → ProbComp Bool) k =>
          ProbComp.eval (dcrRandomExperiment 15 (dist k)))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0)) :=
    fun _ _ _ _ => Game.advantage_le_one _ _
  have hred := djCpa_one_indistinguishableWithin_of_dcr_reduction_le
    (State := Unit) (n := fun _ => 15)
    (Within := fun _ (_ : Unit) _ => True)
    (SrcWithin := fun _ (_ : Unit) _ => True)
    htriv (fun _ r => r) (fun _ _ _ _ _ => trivial)
  simpa only [mul_one] using hred

/-- `s = 0` boundary check: `1 - (15 ^ 0)⁻¹ = 0 ≤ advantage`. -/
theorem damgardJurik_fifteen_s0_boundary :
    (0 : ℝ≥0) ≤
      Game.advantage
        (sDcrRealGame (fun _ => 15) (fun _ => 0)
          (totientSDcrDistinguisher (fun _ => 15) (fun _ => 0) (fun _ => 8)) 0)
        (sDcrRandomGame (fun _ => 15) (fun _ => 0)
          (totientSDcrDistinguisher (fun _ => 15) (fun _ => 0) (fun _ => 8)) 0) := by
  have hlow := one_sub_inv_le_advantage_sDcr_totient
    (fun _ => 15) (fun _ => 0) (fun _ => 8) (k := 0)
    (by decide) (Nat.minFac_pos 15) totient_dvd_eight coprime_eight_fifteen
  simp only [pow_zero, inv_one, tsub_self] at hlow
  exact hlow

/-- Checked `1`-query IND-CCA2 malleability break (`advantage = 1` and refutation at `q = 1,
ε = 1 / 2`) for `(n = 15, s = 2, d = 8)` and `(n = 15, s = 1, d = 8)`. -/
theorem damgardJurik_fifteen_cca_malleability_breaks :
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
def partialCofactorAdversary (p q : ℕ → ℕ) (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ)
    (e : ℕ → ℕ) : NsCpaAdversary p q Unit where
  choose _ := pure ⟨0, 1, ()⟩
  guess κ _ c := pure (decide (c ^ e κ = g κ ^ e κ))

private theorem pow_msgModulus_mul_partialCofactor_eq_one {p q k : ℕ} {s : Fin k → ℕ}
    {g : (ZMod (p * q))ˣ} (hkey : ValidKey p q k s g) (i : Fin k) (r : (ZMod (p * q))ˣ) :
    (r ^ msgModulus s) ^ (totientVal p q / s i) = 1 := by
  have hsi_dvd_msg : s i ∣ msgModulus s :=
    List.dvd_prod (List.mem_map_of_mem (List.mem_finRange i))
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
    (hmsg2 : 2 ≤ msgModulus (s κ)) (he : e κ = totientVal (p κ) (q κ) / s κ i) (b : Bool) :
    nsCpaGame p q s g b (partialCofactorAdversary p q g e) κ = PMF.pure b := by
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
    (hmsg2 : 2 ≤ msgModulus (s κ)) (he : e κ = totientVal (p κ) (q κ) / s κ i) :
    Game.advantage (nsCpaGame p q s g false (partialCofactorAdversary p q g e) κ)
      (nsCpaGame p q s g true (partialCofactorAdversary p q g e) κ) = 1 := by
  rw [nsCpaGame_partialCofactor_bit p q s g e hkey i hmsg2 he false,
    nsCpaGame_partialCofactor_bit p q s g e hkey i hmsg2 he true,
    Game.advantage_pure_false_left, Game.succProbability]
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- Checked `p = 7, q = 11, s = ![3, 5], g = 2` (`σ = 15`) full-totient cofactor break
(`≥ 14 / 15`), partial-cofactor `φ / 3 = 20` CRT correctness check (`= 1`), and `1`-query
IND-CCA2 refutation (`q = 1, ε = 1 / 2`). -/
theorem naccacheStern_77_cofactor_partial_and_cca_breaks :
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
    (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5]) (fun _ => g) (κ := 0) nsValidKey15
  rw [hmod15] at hcof
  simp only [Nat.cast_ofNat] at hcof
  have hnum : (1 : ℝ≥0) - (15 : ℝ≥0)⁻¹ = 14 / 15 := by
    ext
    rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
    norm_num
  rw [hnum] at hcof
  have hpart := advantage_nsCpa_partialCofactor_eq_one
    (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5]) (fun _ => g) (fun _ => 20) (κ := 0)
    nsValidKey15 ⟨0, by decide⟩ (by decide) (by decide)
  have hcca := not_nsCca_indistinguishableWithin
    (fun _ => 7) (fun _ => 11) (fun _ => ![3, 5]) (fun _ => g) (κ := 0) (qBound := 1)
    (ε := fun _ _ => (1 / 2 : ℝ≥0)) nsValidKey15 ⟨0, by decide⟩ le_rfl (by norm_num)
  exact ⟨hcof, hpart, hcca⟩

/-- Checked `p = 23, q = 31, s = ![3, 5, 11], g = 3` (`σ = 165`) cofactor break (`≥ 164 / 165`),
partial-cofactor `φ / 11 = 60` CRT correctness check (`= 1`), `1`-query IND-CCA2 refutation, and
`nsCpa_indistinguishableWithin_of_reduction_le` witness at `ε = 1`. -/
theorem naccacheStern_713_cofactor_partial_cca_and_reduction :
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
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)) := by
  intro g
  have hmod165 : msgModulus ![3, 5, 11] = 165 := by decide
  have hcof := one_sub_inv_le_advantage_nsSigmaRes_cofactor
    (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g) (κ := 0) nsValidKey165
  rw [hmod165] at hcof
  simp only [Nat.cast_ofNat] at hcof
  have hnum : (1 : ℝ≥0) - (165 : ℝ≥0)⁻¹ = 164 / 165 := by
    ext
    rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
    norm_num
  rw [hnum] at hcof
  have hpart := advantage_nsCpa_partialCofactor_eq_one
    (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g) (fun _ => 60) (κ := 0)
    nsValidKey165 ⟨2, by decide⟩ (by decide) (by decide)
  have hcca := not_nsCca_indistinguishableWithin
    (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]) (fun _ => g) (κ := 0) (qBound := 1)
    (ε := fun _ _ => (1 / 2 : ℝ≥0)) nsValidKey165 ⟨0, by decide⟩ le_rfl (by norm_num)
  have htriv :
      Game.IndistinguishableWithin
        (nsSigmaResRealGame (fun _ => 23) (fun _ => 31) (fun _ => ![3, 5, 11]))
        (nsSigmaResRandomGame (fun _ => 23) (fun _ => 31))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0)) :=
    fun _ _ _ _ => Game.advantage_le_one _ _
  have hred := nsCpa_indistinguishableWithin_of_reduction_le
    (State := Unit) (p := fun _ => 23) (q := fun _ => 31)
    (s := fun _ => ![3, 5, 11]) (g := fun _ => g)
    (Within := fun _ (_ : Unit) _ => True) (SrcWithin := fun _ (_ : Unit) _ => True)
    htriv (fun _ r => r) (fun _ _ _ _ _ => trivial)
  refine ⟨hcof, hpart, hcca, by simpa only [mul_one] using hred⟩

/-- Shared-factor invalid key boundary: `p = 7, q = 13, s = ![3]` shares prime factor `3` in both
`p - 1` and `q - 1`, so `ValidKey` does not hold for any generator `g`. -/
theorem naccacheStern_shared_factor_boundary (g : (ZMod (7 * 13))ˣ) :
    ¬ ValidKey 7 13 1 ![3] g :=
  not_validKey_of_dvd_both (i := (0 : Fin 1)) (by decide) (by decide)

end CslibFrontierTests.Crypto.ConcreteHomomorphicBroadcastPke
