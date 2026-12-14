/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.HigherResiduosity
import CslibFrontier.Crypto.Computational.HigherResiduosity.Concrete
import CslibFrontier.Crypto.Computational.NaccacheStern
import CslibFrontier.Crypto.Computational.NaccacheStern.Security
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Tactic.NormNum.Prime

set_option linter.privateModule false

/-!
# Concrete and Non-Vacuity Tests for Naccache–Stern and `HigherResiduosityHard`

Consolidates executable CRT decryption, homomorphic wraparound, negative key boundaries, and
`HigherResiduosityHard` non-vacuity (`not_higherResiduosityHard_const`) for `NaccacheStern` and
`HigherResiduosity`.
-/

namespace CslibFrontierTests.Crypto.NaccacheSternSecurity

open Cslib Cslib.Crypto Cslib.Crypto.NaccacheStern Turing.MultiTapeTM

/-! ### 1. Executable 2-prime (`N = 77`) and 3-prime (`N = 713`) checks and negative boundaries -/

example :
    let g : (ZMod (7 * 11))ˣ := ZMod.unitOfCoprime 2 (by decide)
    let r₁ : (ZMod (7 * 11))ˣ := ZMod.unitOfCoprime 3 (by decide)
    let r₂ : (ZMod (7 * 11))ˣ := ZMod.unitOfCoprime 5 (by decide)
    ValidKey 7 11 2 ![3, 5] g ∧
    msgModulus ![3, 5] = 15 ∧
    (∀ m : Fin 15, dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g m.val r₁) = some m.val) ∧
    dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g 11 r₁ * enc 7 11 ![3, 5] g 9 r₂) = some 5 ∧
    dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g 11 r₁ ^ 4) = some 14 ∧
    (enc 7 11 ![3, 5] g 0 r₁) ^ 4 = 1 ∧
    (enc 7 11 ![3, 5] g 7 r₁) ^ 4 ≠ 1 ∧
    (enc 7 11 ![3, 5] g 11 r₁ * enc 7 11 ![3, 5] g 4 r₂) ^ 4 = 1 := by
  decide +kernel

example :
    let g : (ZMod (23 * 31))ˣ := ZMod.unitOfCoprime 3 (by decide)
    let r₁ : (ZMod (23 * 31))ˣ := ZMod.unitOfCoprime 5 (by decide)
    let r₂ : (ZMod (23 * 31))ˣ := ZMod.unitOfCoprime 7 (by decide)
    ValidKey 23 31 3 ![3, 5, 11] g ∧
    msgModulus ![3, 5, 11] = 165 ∧
    dec 23 31 ![3, 5, 11] g (enc 23 31 ![3, 5, 11] g 101 r₁) = some 101 ∧
    dec 23 31 ![3, 5, 11] g (enc 23 31 ![3, 5, 11] g 100 r₁ * enc 23 31 ![3, 5, 11] g 82 r₂) =
      some 17 ∧
    dec 23 31 ![3, 5, 11] g (enc 23 31 ![3, 5, 11] g 50 r₁ ^ 4) = some 35 := by
  decide +kernel

example :
    let g : (ZMod (7 * 11))ˣ := ZMod.unitOfCoprime 2 (by decide)
    let gBad : (ZMod (7 * 11))ˣ := g ^ 3
    let r : (ZMod (7 * 11))ˣ := ZMod.unitOfCoprime 3 (by decide)
    dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g 15 r) = some 0 ∧
    dec 7 11 ![3, 5] g (enc 7 11 ![3, 5] g 19 r) = some 4 ∧
    ¬ ValidKey 7 11 2 ![3, 5] gBad ∧
    dec 7 11 ![3, 5] gBad (enc 7 11 ![3, 5] gBad 5 r) = some 0 ∧
    (∀ u : (ZMod (7 * 13))ˣ, ¬ ValidKey 7 13 1 ![3] u) ∧
    ¬ ValidKey 7 11 2 ![3, 3] g ∧
    dec 7 11 ![3, 3] g (enc 7 11 ![3, 3] g 1 r) = none := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_,
    by decide +kernel, by decide +kernel⟩
  intro u
  exact not_validKey_of_dvd_both (p := 7) (q := 13) (k := 1) (s := ![3]) (g := u) 0
    (by decide) (by decide)

/-! ### 2. `HigherResiduosityHard` non-vacuity (`desc77`) -/

private theorem coprime_2_77 : Nat.Coprime 2 (7 * 11) := by decide

private theorem validKey_77 :
    ValidKey 7 11 [3, 5].length (listFactors [3, 5]) (ZMod.unitOfCoprime 2 coprime_2_77) := by
  decide

private def desc77 : KeyDesc where
  p := 7
  q := 11
  s := [3, 5]
  gVal := 2
  g_lt := by decide
  g_coprime := coprime_2_77
  validKey := validKey_77

/-- Non-vacuity of `HigherResiduosityHard`: any fixed key descriptor with `1 < d.sigma` fails
`HigherResiduosityHard`. -/
private theorem not_higherResiduosityHard_const (d : KeyDesc) (hσ : 1 < d.sigma) :
    ¬ HigherResiduosityHard (fun _ => PMF.pure d) := by
  intro hhr
  have hfac : ModulusFactoringHard (fun _ => PMF.pure d.modulus) := by
    refine (hhr.modulusFactoringHard ?_).congr fun n => by simp
    exact Filter.Eventually.of_forall fun _ d' hd' => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd'
      subst hd'
      exact hσ
  have hneg := hfac (fun _ _ => pure (d.p, d.q)) (ComputableInPolyTime.const _).isPPTOn
  have hsucc : ∀ n, Game.succProbability
      (modulusFactoringGame (fun _ => PMF.pure d.modulus) (fun _ _ => pure (d.p, d.q)) n) =
      1 := fun n => by
    have hk := d.validKey
    simp [modulusFactoringGame, Game.succProbability, hk.p_prime.one_lt, hk.q_prime.one_lt]
  simp only [hsucc] at hneg
  exact not_negligible_const one_ne_zero hneg

example : ¬ HigherResiduosityHard (fun _ => PMF.pure desc77) :=
  not_higherResiduosityHard_const desc77 (by decide)

/-! ### 3. Word-level message-admissibility boundary (`desc77`) -/

example :
    validMessages 0 (encPK (desc77.modulus, desc77.sigma, desc77.gVal)) 0 14 = true ∧
    validMessages 0 (encPK (desc77.modulus, desc77.sigma, desc77.gVal)) 15 0 = false := by
  simp only [validMessages, pkSigma_encPK]
  decide

/-! ### 4. Finite-control concrete bounds, degeneracy, and refutations -/

section ConcreteBounds

open scoped ENNReal NNReal

private theorem closeFactors_77 : HasCloseFactors 77 := by
  refine ⟨7, 11, by decide, by decide, ⟨9, rfl⟩, ?_, by decide⟩
  norm_num
  have hlt : (4 : ℝ) ^ 4 < (2 * (77 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [mul_pow, ← Real.rpow_natCast ((77 : ℝ) ^ (1 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra! hle
  exact hlt.not_ge (pow_le_pow_left₀ (by positivity) hle 4)

private theorem one_sub_inv_15 : (1 - ((15 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) = 14 / 15 := by
  rw [← NNReal.coe_inj, NNReal.coe_sub
    (inv_le_one_of_one_le₀ (by exact_mod_cast (by decide : 1 ≤ 15)))]
  push_cast
  norm_num

example :
    Experiment.advantage (hrRealExperiment desc77 (hrCofactorTest desc77))
      (hrRandomExperiment desc77 (hrCofactorTest desc77)) = 14 / 15 := by
  rw [hrAdvantage_hrCofactorTest]
  have hσ : desc77.sigma = 15 := by decide
  rw [hσ]
  exact one_sub_inv_15

example :
    (14 / 15 : ℝ≥0) ≤
      Game.advantage
        (higherResiduosityRealGame (fun _ => PMF.pure desc77)
          (factorToHigherResiduosity fun _ _ => pure (7, 11)) 0)
        (higherResiduosityRandomGame (fun _ => PMF.pure desc77)
          (factorToHigherResiduosity fun _ _ => pure (7, 11)) 0) := by
  have hge := advantage_hrGame_factorToHigherResiduosity_ge
    (fun _ => PMF.pure desc77) (fun _ _ => pure (7, 11)) 0 15 (by decide)
    (fun d hd => by simp only [PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide)
    (fun d hd ab hab => by
      simp only [PMF.support_pure, Set.mem_singleton_iff, ProbComp.eval_pure] at hd hab
      subst hd hab
      decide)
  rwa [one_sub_inv_15] at hge

example :
    ∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      ¬ Game.IndistinguishableWithin
        (higherResiduosityRealGame (fun _ => PMF.pure desc77))
        (higherResiduosityRandomGame (fun _ => PMF.pure desc77))
        WithinHigherResiduosityControl (fun _ _ => 13 / 15) := by
  obtain ⟨B, hB, _, href⟩ := not_hrControlWithin_of_key_mass desc77 (by decide)
  refine ⟨B, hB, href (fun _ => PMF.pure desc77) 0 ?_⟩
  have hσ : desc77.sigma = 15 := by decide
  simp only [hσ, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one, one_mul, one_sub_inv_15]
  norm_num

example : HasCloseFactors 77 ∧ SharesFactorWith 91 77 :=
  ⟨closeFactors_77, ⟨7, 11, 13, by decide, by decide, by decide, by decide, by decide⟩⟩

example :
    ∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      ¬ Game.IndistinguishableWithin
        (higherResiduosityRealGame (fun _ => PMF.pure desc77))
        (higherResiduosityRandomGame (fun _ => PMF.pure desc77))
        WithinHigherResiduosityControl (fun _ _ => 1 / 3) := by
  obtain ⟨B, hB, _, href⟩ := not_hrControlWithin_of_closeFactors
  refine ⟨B, hB, href (fun _ => PMF.pure desc77) 0
    (fun d hd => by simp only [PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide)
    ?_⟩
  have hmass :
      (((PMF.pure desc77).map KeyDesc.modulus).toOuterMeasure { N | HasCloseFactors N }).toNNReal =
        1 := by
    have hmod : desc77.modulus = 77 := by decide
    rw [PMF.pure_map, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hmod]
    simp [closeFactors_77]
  rw [hmass, ← NNReal.coe_lt_coe]
  push_cast
  norm_num

example :
    ∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      ¬ Game.IndistinguishableWithin
        (higherResiduosityRealGame (fun _ => PMF.pure desc77))
        (higherResiduosityRandomGame (fun _ => PMF.pure desc77))
        WithinHigherResiduosityControl (fun _ _ => 1 / 3) := by
  obtain ⟨B, hB, _, href⟩ := not_hrControlWithin_of_sharedFactor
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encNat) 91)
  refine ⟨B, hB, href (fun _ => PMF.pure desc77) 0
    (fun d hd => by simp only [PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide)
    ?_⟩
  have hsh : SharesFactorWith 91 desc77.modulus :=
    ⟨7, 11, 13, by decide, by decide, by decide, by decide, by decide⟩
  have hmass :
      (((PMF.pure desc77).map KeyDesc.modulus).toOuterMeasure
        { N | SharesFactorWith 91 N }).toNNReal = 1 := by
    rw [PMF.pure_map, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    simp [hsh]
  rw [hmass, ← NNReal.coe_lt_coe]
  push_cast
  norm_num

example :
    Game.IndistinguishableWithin
      (higherResiduosityRealGame
        (fun _ => PMF.pure (KeyDesc.trivialOneSigma Nat.prime_two Nat.prime_three (by decide))))
      (higherResiduosityRandomGame
        (fun _ => PMF.pure (KeyDesc.trivialOneSigma Nat.prime_two Nat.prime_three (by decide))))
      WithinHigherResiduosityControl (fun _ _ => 0) ∧
    ∃ setup : ℕ → PMF KeyDesc,
      HigherResiduosityHard setup ∧
        ¬ ModulusFactoringHard (fun n => (setup n).map KeyDesc.modulus) :=
  ⟨higherResiduosity_indistinguishableWithin_zero_of_sigma_eq_one _ (fun _ d hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      rfl) _,
    exists_higherResiduosityHard_not_modulusFactoringHard_sigma_eq_one⟩

example {setup : ℕ → PMF KeyDesc} {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hσ : ∀ n, ∀ d ∈ (setup n).support, 1 < d.sigma)
    (hHR : Game.IndistinguishableWithin
      (higherResiduosityRealGame setup) (higherResiduosityRandomGame setup)
      WithinHigherResiduosityControl ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    HigherResiduosityHard setup ∧
      ModulusFactoringHard (fun n => (setup n).map KeyDesc.modulus) :=
  ⟨higherResiduosityHard_of_controlWithin hHR hneg,
    modulusFactoringHard_of_hrControlWithin hσ hHR hneg⟩

example :
    ProbComp.eval (hrRealExperiment desc77 (hrCofactorTest desc77)) = PMF.pure true ∧
    ProbComp.eval (hrRandomExperiment desc77 (hrCofactorTest desc77)) true =
      ((15 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hσ : desc77.sigma = 15 := by decide
  exact ⟨eval_hrRealExperiment_hrCofactorTest desc77,
    hσ ▸ eval_hrRandomExperiment_hrCofactorTest_true desc77⟩

example :
    higherResiduosityRealGame (fun _ => PMF.pure desc77)
      (factorToHigherResiduosity fun _ _ => pure (7, 11)) 0 = PMF.pure true ∧
    higherResiduosityRandomGame (fun _ => PMF.pure desc77)
      (factorToHigherResiduosity fun _ _ => pure (7, 11)) 0 true = ((15 : ℕ) : ℝ≥0∞)⁻¹ ∧
    Game.succProbability (higherResiduosityRandomGame (fun _ => PMF.pure desc77)
      (factorToHigherResiduosity fun _ _ => pure (7, 11)) 0) ≤ ((15 : ℕ) : ℝ≥0)⁻¹ ∧
    (1 : ℝ≥0) / 2 ≤ Game.advantage
      (higherResiduosityRealGame (fun _ => PMF.pure desc77)
        (factorToHigherResiduosity fun _ _ => pure (7, 11)) 0)
      (higherResiduosityRandomGame (fun _ => PMF.pure desc77)
        (factorToHigherResiduosity fun _ _ => pure (7, 11)) 0) := by
  have hσ : ∀ d ∈ (PMF.pure desc77).support, 1 < d.sigma := fun d hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    decide
  have hle : ∀ d ∈ (PMF.pure desc77).support, 15 ≤ d.sigma := fun d hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    decide
  have hfac : ∀ d ∈ (PMF.pure desc77).support,
      ∀ ab ∈ (ProbComp.eval (pure (7, 11) : ProbComp (ℕ × ℕ))).support,
        1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = d.modulus := fun d hd ab hab => by
    simp only [PMF.support_pure, Set.mem_singleton_iff, ProbComp.eval_pure] at hd hab
    subst hd hab
    decide
  have hmass :
      (((PMF.pure desc77).map KeyDesc.modulus).toOuterMeasure {77}).toNNReal / 2 =
        (1 : ℝ≥0) / 2 := by
    have hmod : desc77.modulus = 77 := by decide
    rw [PMF.pure_map, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, hmod]
    simp
  refine ⟨higherResiduosityRealGame_factorToHigherResiduosity_eq_pure_true _ _ 0 hσ hfac, ?_,
    succProbability_hrRandomGame_factorToHigherResiduosity_le _ _ 0 15 (by decide) hle, ?_⟩
  · rw [higherResiduosityRandomGame_factorToHigherResiduosity_apply_true _ _ 0 hσ hfac,
      tsum_eq_single desc77 (fun d hd => by simp [PMF.pure_apply, hd])]
    have hs : desc77.sigma = 15 := by decide
    simp [hs]
  · rw [← hmass]
    exact advantage_hrGame_factorToHigherResiduosity_pure_ge (fun _ => PMF.pure desc77)
      (fun _ _ => (7, 11)) 0 {77} hσ fun N hN => by
      rw [Set.mem_singleton_iff] at hN
      subst hN
      decide

example {setup : ℕ → PMF KeyDesc} {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hσ : ∀ n, ∀ d ∈ (setup n).support, 1 < d.sigma)
    (hHR : Game.IndistinguishableWithin
      (higherResiduosityRealGame setup) (higherResiduosityRandomGame setup)
      WithinHigherResiduosityControl ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    (∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : Probability.ControlTime.ControlProfile)
          (F : ℕ → ℕ → ProbComp (ℕ × ℕ)),
        PolynomiallyBounded B.profile →
        WithinModulusFactoringControl n B F →
        PolynomiallyBounded (hrFactorSteps c d B.profile) ∧
        WithinHigherResiduosityControl n (hrFactorControlProfile kGlue sGlue c d B)
          (factorToHigherResiduosity F)) ∧
    (∃ k' s' c' d' : ℕ,
      Game.SuccWithin (modulusFactoringGame fun k => (setup k).map KeyDesc.modulus)
        WithinModulusFactoringControl fun n B =>
          2 * ε n (hrFactorControlProfile k' s' c' d' B)) ∧
    ModulusFactoringHard (fun n => (setup n).map KeyDesc.modulus) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, htime⟩ :=
    exists_withinControlProfile_factorToHigherResiduosity
  obtain ⟨k', s', c', d', hFac⟩ := modulusFactoring_succWithin_of_hrControlWithin hσ hHR
  refine ⟨⟨kGlue, sGlue, c, d, hc, hd, fun n B F hB hF =>
    ⟨polynomiallyBounded_hrFactorSteps hB, htime n B F hF⟩⟩, ⟨k', s', c', d', hFac⟩,
    modulusFactoringHard_of_controlWithin hFac fun b hb =>
      (hneg (hrFactorControlProfile k' s' c' d' b)
        (polynomiallyBounded_hrFactorSteps hb)).const_mul 2⟩

example :
    (∀ D :
        (ZMod (KeyDesc.trivialOneSigma Nat.prime_two Nat.prime_three (by decide)).modulus)ˣ →
          Experiment,
      hrRealExperiment (KeyDesc.trivialOneSigma Nat.prime_two Nat.prime_three (by decide)) D =
      hrRandomExperiment (KeyDesc.trivialOneSigma Nat.prime_two Nat.prime_three (by decide)) D) ∧
    HigherResiduosityHard
      (fun _ => PMF.pure (KeyDesc.trivialOneSigma Nat.prime_two Nat.prime_three (by decide))) :=
  ⟨fun D => hrRealExperiment_eq_hrRandomExperiment_of_sigma_eq_one _ rfl D,
    higherResiduosityHard_of_sigma_eq_one _ fun _ d hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      rfl⟩

example :
    (∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      ¬ Game.IndistinguishableWithin
        (higherResiduosityRealGame (fun _ => PMF.pure desc77))
        (higherResiduosityRandomGame (fun _ => PMF.pure desc77))
        WithinHigherResiduosityControl (fun _ _ => 13 / 15)) ∧
    ¬ HigherResiduosityHard (fun _ => PMF.pure desc77) := by
  have hconst : ComputableInPolyTime (fun _ : ℕ => (7, 11)) encNat (encProd encNat encNat) :=
    ComputableInPolyTime.const (7, 11)
  have hσ : ∀ d ∈ (PMF.pure desc77).support, 1 < d.sigma := fun d hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    decide
  have hle : ∀ d ∈ (PMF.pure desc77).support, 15 ≤ d.sigma := fun d hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    decide
  have hfac : ∀ d ∈ (PMF.pure desc77).support,
      1 < (7 : ℕ) ∧ 1 < (11 : ℕ) ∧ 7 * 11 = d.modulus := fun d hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    decide
  obtain ⟨B, hB, _, href⟩ := not_hrControlWithin_of_factoringOracle hconst
  refine ⟨⟨B, hB, href (fun _ => PMF.pure desc77) 0 15 (by decide) hle hfac ?_⟩,
    not_higherResiduosityHard_of_factoringOracle hconst (.of_forall fun _ => hσ) fun _ => hfac⟩
  rw [one_sub_inv_15]
  norm_num

end ConcreteBounds

end CslibFrontierTests.Crypto.NaccacheSternSecurity
