/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.CompositeResiduosity
import CslibFrontier.Crypto.Computational.MillerRabin
import CslibFrontier.Crypto.Computational.ModulusGeneration
import CslibFrontier.Crypto.Computational.RabinFactoring.Concrete
import Mathlib.Tactic.NormNum.Prime

set_option linter.privateModule false

/-!
# Concrete and Boundary Tests for Rabin Factoring, Residuosity, and Miller–Rabin

Consolidates concrete evaluation and sharpness witnesses for `RabinFactoring`,
`CompositeResiduosity`, `QuadraticResiduosity`, `MillerRabin`, and `ModulusGeneration`:
1. Rabin squaring, CRT square roots, `qrEulerTest`, `dcrTotientTest`, and Jacobi symbols mod `15`.
2. Miller–Rabin deterministic `0` / `1` rejection, `t = 0` acceptance, exact `n = 9` (`4⁻¹` and
   `(4 ^ 2)⁻¹`), and `n = 15` strong-liar lower/upper bounds (`(2 / 15) ^ 2` vs `100⁻¹`), plus
   `randomPrime 0` and `genModulus 16` failure-bound check.
3. Finite-control reductions, recovery, `(21 : ℝ≥0)⁻¹` trivial floor, weak-modulus refutations
   on `21 = 3 * 7`, `factorToRabin = 1` tightness, and `N = 65` non-Blum `crtSqrt` sharpness.
-/

namespace CslibFrontierTests.Crypto.RabinFactoring

open Cslib Cslib.Crypto
open scoped ENNReal NNReal

/-! ### 1. Rabin squaring, residuosity tests, and Jacobi symbols -/

example :
    rabinEval 21 2 = 4 ∧
    rabinEval 21 5 = 4 ∧
    rabinFactorPair (2 + 5) 21 = (7, 3) ∧
    crtSqrt (rabinEval 21 5) 3 7 ^ 2 % 21 = rabinEval 21 5 ∧
    qrEulerTest 21 4 3 7 = true ∧
    qrEulerTest 21 20 3 7 = false ∧
    dcrTotientTest 15 (2 ^ 15 % 225) 3 5 = true ∧
    dcrTotientTest 15 16 3 5 = false := by
  decide

example :
    letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    (ZMod.unitOfCoprime 4 (by decide) : (ZMod 15)ˣ) ∈ Subgroup.square (ZMod 15)ˣ ∧
    jacobiSymbol 3 5 (ZMod.unitOfCoprime 4 (by decide)) = 1 ∧
    jacobiSymbol 3 5 (ZMod.unitOfCoprime 2 (by decide)) = 1 ∧
    jacobiSym 2 15 = 1 := by
  let : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact ⟨Subgroup.mem_square.mpr ⟨ZMod.unitOfCoprime 2 (by decide), by decide⟩,
    by decide, by decide,
    (jacobiSymbol_eq_jacobiSym 3 5 (ZMod.unitOfCoprime 2 (by decide))).symm.trans (by decide)⟩

/-! ### 2. Miller–Rabin sharpness boundaries and random modulus generation -/

example :
    ProbComp.eval (randomPrime 0) = PMF.pure none ∧
    ProbComp.eval (millerRabinRound 0) true = 0 ∧
    ProbComp.eval (millerRabinTest 1 2) true = 0 ∧
    ProbComp.eval (millerRabinTest 9 0) true = 1 ∧
    ProbComp.eval (millerRabinRound 9) true = 4⁻¹ ∧
    ProbComp.eval (millerRabinTest 9 2) true = (4 ^ 2)⁻¹ ∧
    ¬ ProbComp.eval (millerRabinTest 9 2) true ≤ (32 : ℝ≥0∞)⁻¹ := by
  have h0 : ProbComp.eval (millerRabinRound 0) true = 0 := by
    rw [eval_millerRabinRound]
    simp [Complexity.MillerRabin.verifier]
  have h1 : ProbComp.eval (millerRabinRound 1) true = 0 := by
    rw [eval_millerRabinRound]
    simp [Complexity.MillerRabin.verifier]
  refine ⟨by simp [randomPrime], h0, ?_, ?_, eval_millerRabinRound_nine,
    eval_millerRabinTest_nine 2, fun hle => ?_⟩
  · rw [eval_millerRabinTest_true, h1]
    norm_num
  · simpa only [pow_zero, inv_one] using eval_millerRabinTest_nine 0
  · rw [eval_millerRabinTest_nine 2] at hle
    norm_num at hle

example :
    ((2 : ℝ≥0∞) / 15) ^ 2 ≤ ProbComp.eval (millerRabinTest 15 2) true ∧
    ProbComp.eval (millerRabinTest 15 2) true ≤ (4 ^ 2)⁻¹ ∧
    ¬ ProbComp.eval (millerRabinTest 15 2) true ≤ (100 : ℝ≥0∞)⁻¹ ∧
    (ProbComp.eval (genModulus 16)).toOuterMeasure {out | ¬ ∃ p q,
      out = some (p * q, p, q) ∧ p.Prime ∧ q.Prime ∧ 2 ^ (16 - 1) ≤ p ∧ p < 2 ^ 16 ∧
        2 ^ (16 - 1) ≤ q ∧ q < 2 ^ 16} ≤ 1538 * (2 ^ 16)⁻¹ := by
  have hlo : ((2 : ℝ≥0∞) / 15) ^ 2 ≤ ProbComp.eval (millerRabinTest 15 2) true :=
    eval_millerRabinTest_ge_two_div_pow (by decide) (by norm_num) 2
  have hhi : ProbComp.eval (millerRabinTest 15 2) true ≤ (4 ^ 2)⁻¹ :=
    eval_millerRabinTest_le_quarter_pow_of_not_prime (by norm_num) 2
  refine ⟨hlo, hhi, fun hle => ?_,
    (toOuterMeasure_genModulus_invalid_le_inv_two_pow 16).trans_eq (by norm_num)⟩
  have h15 : (15⁻¹ : ℝ≥0∞) * 15 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have h100 : (100⁻¹ : ℝ≥0∞) * 100 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hbad : (2 : ℝ≥0∞) ^ 2 * 100 ≤ 15 ^ 2 := by
    calc (2 : ℝ≥0∞) ^ 2 * 100
        = ((2 : ℝ≥0∞) * 15⁻¹ * 15) ^ 2 * 100 := by rw [mul_assoc, h15, mul_one]
      _ = ((2 : ℝ≥0∞) / 15) ^ 2 * 15 ^ 2 * 100 := by rw [← div_eq_mul_inv, mul_pow]
      _ ≤ 100⁻¹ * 15 ^ 2 * 100 := by gcongr; exact hlo.trans hle
      _ = 15 ^ 2 := by rw [mul_right_comm, h100, one_mul]
  norm_num at hbad

/-! ### 3. Finite-control reductions, weak-modulus breaks, and non-Blum sharpness -/

example :
    (∀ (kGlue sGlue c d : ℕ) (B : Probability.ControlTime.ControlProfile),
      PolynomiallyBounded B.profile →
      PolynomiallyBounded
        (keepPrepPostControlProfile kGlue sGlue c d B).profile ∧
      PolynomiallyBounded
        (sampleKeepPrepPostControlProfile kGlue sGlue c d B).profile) ∧
    (∃ k₁ s₁ c₁ d₁ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧
      ∀ n B F, WithinFactoringControl n B F →
        WithinRabinInversionControl n (keepPrepPostControlProfile k₁ s₁ c₁ d₁ B)
          (factorToRabin F)) ∧
    (∃ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ n B F, WithinFactoringControl n B F →
        WithinQRControl n (keepPrepPostControlProfile k₂ s₂ c₂ d₂ B) (factorToQR F)) ∧
    (∃ k₃ s₃ c₃ d₃ : ℕ, 1 ≤ c₃ ∧ 1 ≤ d₃ ∧
      ∀ n B A, WithinRabinInversionControl n B A →
        WithinFactoringControl n (sampleKeepPrepPostControlProfile k₃ s₃ c₃ d₃ B)
          (rabinToFactor A)) ∧
    (∀ (gen : BlumGen) (setup : ℕ → PMF ModulusDesc),
      (∀ n, (setup n).map ModulusDesc.modulus = (gen n).map BlumDesc.modulus) →
      ∀ (ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0),
      (Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl ε →
        ∃ k s c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.SuccWithin (factoringGame gen) WithinFactoringControl
          fun n B => ε n (keepPrepPostControlProfile k s c d B)) ∧
      (Game.SuccWithin (factoringGame gen) WithinFactoringControl ε →
        ∃ k s c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.SuccWithin (rabinInversionGame gen)
          WithinRabinInversionControl fun n B =>
            3 * ε n (sampleKeepPrepPostControlProfile k s c d B)) ∧
      (Game.IndistinguishableWithin (qrRealGame setup) (qrIdealGame setup) WithinQRControl ε →
        (∃ k s c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
          Game.SuccWithin (factoringGame gen) WithinFactoringControl
            fun n B => ε n (keepPrepPostControlProfile k s c d B)) ∧
        (∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
          Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl fun n B =>
            3 * ε n (keepPrepPostControlProfile k₁ s₁ c₁ d₁
              (sampleKeepPrepPostControlProfile k₂ s₂ c₂ d₂ B))))) ∧
    (∀ (gen : BlumGen) (ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0),
      (∀ B, PolynomiallyBounded B.profile → Negligible fun n => ε n B) →
      (Game.SuccWithin (factoringGame gen) WithinFactoringControl ε → FactoringHard gen) ∧
      (Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl ε → RabinOneWay gen) ∧
      (Game.SuccWithin (modulusFactoringGame fun k => (gen k).map BlumDesc.modulus)
        WithinFactoringControl ε → FactoringHard gen)) ∧
    3 * (1 / 8 : NNReal) < 1 := by
  refine ⟨fun _ _ _ _ _ hB => ⟨polynomiallyBounded_keepPrepPostControlProfile hB,
      polynomiallyBounded_sampleKeepPrepPostControlProfile hB⟩,
    exists_withinRabinInversionControl_factorToRabin,
    exists_withinQRControl_factorToQR,
    exists_withinFactoringControl_rabinToFactor,
    fun gen setup hmod ε =>
      ⟨factoring_succWithin_of_rabinControlWithin,
       rabinInversion_succWithin_of_factoringControlWithin,
       fun h => ⟨factoring_succWithin_of_qrControlWithin hmod h,
         rabinInversion_succWithin_of_qrControlWithin hmod h⟩⟩,
    fun gen ε hneg =>
      ⟨fun h => factoringHard_of_controlWithin h hneg,
       fun h => rabinOneWay_of_controlWithin h hneg,
       fun h => factoringHard_of_modulusFactoringControlWithin h hneg⟩,
    by norm_num⟩

example :
    let blum21 : BlumDesc := ⟨3, 7, by norm_num, by norm_num, by decide, by decide, by decide⟩
    let blum21Gen : BlumGen := fun _ => PMF.pure blum21
    Probability.IsPPTOn encModulusChallengeInput Encoding.encNat
      (fun input => rabinTrivialOneInverter input.1 input.2) ∧
    ((21 : NNReal)⁻¹ ≤
      Game.succProbability (rabinInversionGame blum21Gen rabinTrivialOneInverter 0)) ∧
    (∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      (∀ m, WithinRabinInversionControl m B rabinTrivialOneInverter) ∧
      ∀ {ε : ℕ → Probability.ControlTime.ControlProfile → NNReal},
        ε 0 B < (21 : NNReal)⁻¹ →
        ¬ Game.SuccWithin (rabinInversionGame blum21Gen) WithinRabinInversionControl ε) ∧
    (¬ RabinOneWay blum21Gen) ∧
    (Game.succProbability (rabinInversionGame blum21Gen
      (factorToRabin fun _ _ => pure (3, 7)) 0) = 1) ∧
    ((crtSqrt (rabinEval (5 * 13) 2) 5 13) ^ 2 % (5 * 13) ≠ rabinEval (5 * 13) 2) := by
  let blum21 : BlumDesc := ⟨3, 7, by norm_num, by norm_num, by decide, by decide, by decide⟩
  let blum21Gen : BlumGen := fun _ => PMF.pure blum21
  have hle : ∀ n, ∀ desc ∈ (blum21Gen n).support, desc.modulus ≤ 21 := by
    intro n desc hdesc
    rw [PMF.mem_support_pure_iff] at hdesc
    subst hdesc
    decide
  have hnonneg : ¬ Negligible fun _ : ℕ => (21 : NNReal)⁻¹ := by
    intro h
    have ht : Filter.Tendsto (fun _ : ℕ => ((21 : NNReal)⁻¹ : ℝ)) Filter.atTop (nhds 0) := by
      simpa using h 0
    have h0 := tendsto_nhds_unique tendsto_const_nhds ht
    norm_num at h0
  obtain ⟨B, hB, hw, href⟩ := not_rabinInversion_succWithin_of_modulus_le
  refine ⟨isPPTOn_rabinTrivialOneInverter,
    succProbability_rabinInversionGame_trivialOne_ge blum21Gen 0 21 (hle 0),
    ⟨B, hB, hw, fun {ε} hε => href blum21Gen 0 21 (hle 0) hε⟩,
    not_rabinOneWay_of_nonnegl_modulus_inv (M := fun _ => 21) hle hnonneg,
    succProbability_rabinInversionGame_factorToRabin_eq_one blum21Gen (fun _ _ => (3, 7)) 0
      fun N hN => by
        rcases (PMF.mem_support_map_iff _ _ _).mp hN with ⟨d, hd, rfl⟩
        rw [PMF.mem_support_pure_iff] at hd
        subst hd
        decide,
    crtSqrt_nonBlum_65_ne⟩

example :
    let blum21 : BlumDesc := ⟨3, 7, by norm_num, by norm_num, by decide, by decide, by decide⟩
    let blum21Gen : BlumGen := fun _ => PMF.pure blum21
    (∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → Probability.ControlTime.ControlProfile → NNReal}, ε 0 B < 1 →
        ¬ Game.SuccWithin (rabinInversionGame blum21Gen) WithinRabinInversionControl ε) ∧
    (∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → Probability.ControlTime.ControlProfile → NNReal}, ε 0 B < 1 →
        ¬ Game.SuccWithin (rabinInversionGame blum21Gen) WithinRabinInversionControl ε) ∧
    (∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → Probability.ControlTime.ControlProfile → NNReal}, ε 0 B < 1 →
        ¬ Game.SuccWithin (rabinInversionGame blum21Gen) WithinRabinInversionControl ε) ∧
    (1 ≤ Game.succProbability (rabinInversionGame blum21Gen
      (factorToRabin (rhoFactorAdversary (fun _ x => x + 3) (fun _ => 0) (fun _ => 1))) 0)) := by
  let blum21 : BlumDesc := ⟨3, 7, by norm_num, by norm_num, by decide, by decide, by decide⟩
  let blum21Gen : BlumGen := fun _ => PMF.pure blum21
  have hmass : (((blum21Gen 0).map BlumDesc.modulus).toOuterMeasure ({21} : Set ℕ)).toNNReal =
      1 := by
    simp [blum21Gen, blum21, BlumDesc.modulus]
  have hM : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => 33)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat := by
    fun_prop
  obtain ⟨B₁, hB₁, _, href₁⟩ := not_rabinControlWithin_of_sharedFactor hM
  obtain ⟨B₂, hB₂, _, href₂⟩ := not_rabinControlWithin_of_closeFactors
  obtain ⟨B₃, hB₃, _, href₃⟩ := not_rabinControlWithin_of_linearCloseFactors 2 1
  have hshare : ∀ N ∈ ({21} : Set ℕ), SharesFactorWith 33 N := by
    intro N hN
    rcases hN with rfl
    exact ⟨3, 7, 11, by decide, by decide, by decide, by decide, by decide⟩
  have hclose : ∀ N ∈ ({21} : Set ℕ), HasCloseFactors N := by
    intro N hN
    rcases hN with rfl
    refine ⟨3, 7, by decide, by decide, ⟨5, by decide⟩, ?_, by decide⟩
    have hrpow : (((3 : ℝ) * 7) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 21 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hpow : (|(3 : ℝ) - 7| : ℝ) ^ 4 < (2 * ((3 : ℝ) * 7) ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [mul_pow, hrpow]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 4 (by positivity) hpow
  have hlin : ∀ N ∈ ({21} : Set ℕ), HasLinearCloseFactors 2 1 N := by
    intro N hN
    rcases hN with rfl
    refine ⟨3, 7, by decide, by decide, by decide, by decide, ?_, by decide⟩
    norm_num
    simpa using Real.one_lt_rpow (by norm_num : (1 : ℝ) < 168) (by norm_num : (0 : ℝ) < 1 / 4)
  have hrho : ∀ N ∈ ({21} : Set ℕ),
      HasFloydCycleWitness (fun _ x => x + 3) (fun _ => 0) 1 N := by
    intro N hN
    rcases hN with rfl
    refine ⟨by decide, 3, 0, 1, by decide, by decide, by decide, le_rfl,
      fun u v huv => ?_, by decide, fun t ht1 ht2 _ => ?_⟩
    · have : Fact (0 < 21) := ⟨by decide⟩
      simp only [Nat.ModEq] at huv ⊢
      have hu : u.val < 21 := ZMod.val_lt u
      have hv : v.val < 21 := ZMod.val_lt v
      simp only [ZMod.val_add, show (3 : ZMod 21).val = 3 from rfl]
      omega
    · have : t = 1 := by omega
      subst this
      decide
  refine ⟨⟨B₁, hB₁, fun {ε} hε => href₁ blum21Gen 0 ({21} : Set ℕ) hshare (hmass ▸ hε)⟩,
    ⟨B₂, hB₂, fun {ε} hε => href₂ blum21Gen 0 ({21} : Set ℕ) hclose (hmass ▸ hε)⟩,
    ⟨B₃, hB₃, fun {ε} hε => href₃ blum21Gen 0 ({21} : Set ℕ) hlin (hmass ▸ hε)⟩,
    hmass ▸ succProbability_rabinInversionGame_rho_ge blum21Gen
      (fun _ x => x + 3) (fun _ => 0) (fun _ => 1) 0 ({21} : Set ℕ) hrho⟩

end CslibFrontierTests.Crypto.RabinFactoring
