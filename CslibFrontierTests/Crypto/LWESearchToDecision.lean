/-
Copyright (c) 2026 Samuel Schlesinger, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

import CslibFrontier.Crypto.Computational.LWE.Basic
import CslibFrontier.Crypto.Computational.LWE.Module
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Concrete
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Efficient
import CslibFrontier.Crypto.Computational.LWE.Trapdoor.FRD
import CslibFrontier.Crypto.Computational.LWE.Trapdoor.FRDPolyTime
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-!
# LWE Decision, Module-LWE, Search-to-Decision, and FRD Trapdoor Tests

Consolidated concrete, encoding (`encInput`, `ModuleLWE.encInput`), non-vacuity,
search-to-decision, and full-rank-difference trapdoor tests for LWE.
-/

section

namespace CslibFrontierTests.DecisionLWE

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.LWE Turing.MultiTapeTM
open scoped Matrix

private def toyA : Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 2)) := !![3; 1]
private def toyS : Fin 1 → ZMod (2 ^ 2) := ![2]
private def toyE : Fin 2 → ZMod (2 ^ 2) := ![1, 3]

-- `[b | A]` puts the target first in each row.
example : augmentedMatrix toyA ![0, 2] = !![0, 3; 2, 1] := by decide

-- The real experiment's sample `(A, A s + e)` is the key generator's public matrix
-- `[A t + e | A]`: here `3 * 2 + 1 = 3` and `1 * 2 + 3 = 1` modulo 4.
example : publicMatrix toyA toyS toyE = augmentedMatrix toyA (toyA *ᵥ toyS + toyE) := rfl
example : publicMatrix toyA toyS toyE = !![3, 3; 1, 1] := by decide

-- Encoded words are unchanged: a distinguisher machine reads the framed unary security parameter
-- followed by the binary word of `[b | A]`, which is what `realEnsemble` samples.
example (n m w : ℕ → ℕ) (x : Input n m w) :
    encInput n m w x = encProd encUnary encBits
      (x.secParam, Matrix.toBinary (augmentedMatrix x.matrix x.target)) := rfl

end CslibFrontierTests.DecisionLWE

end

section

namespace CslibFrontierTests.DecisionModuleLWE

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped Matrix

-- Over `ℤ_5[X] / (X^2 + 1)`: `X · (1 + X) + 1 = 1 + X + X^2 = X`, since `X^2 = -1`.
example : ModuleLWE.sample (!![![0, 1]] : Matrix (Fin 1) (Fin 1) (Fin 2 → ZMod 5)) ![![1, 1]]
    ![![1, 0]] = ![![0, 1]] := by
  decide

-- Encoded words are unchanged: a distinguisher machine reads the framed unary security parameter
-- followed by the encoded pair `(A, b)`, which is what `realEnsemble` samples.
example (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (x : ModuleLWE.Input m d n q) :
    ModuleLWE.encInput m d n q x =
      encProd encUnary encBits (x.secParam, ModuleLWE.encodeSample (x.matrix, x.target)) := rfl

/-- With uniform errors the real game is the random game, for every secret law: `A · s + e` is
uniform and independent of `(A, s)`. -/
theorem realGame_uniform_error_eq_randomGame {m d n q : ℕ} [NeZero q]
    (secretLaw : PMF (Fin d → Fin n → ZMod q))
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) → ProbComp Bool) :
    ModuleLWE.realGame secretLaw (PMF.uniformOfFintype _) D = ModuleLWE.randomGame D := by
  simp only [ModuleLWE.realGame, ModuleLWE.randomGame, ModuleLWE.eval_realExperiment,
    ModuleLWE.eval_randomExperiment, PMF.monad_bind_eq_bind]
  refine Eq.trans ?_ (PMF.bind_const secretLaw _)
  congr 1 with s : 1
  rw [PMF.bind_comm (PMF.uniformOfFintype (Fin m → Fin n → ZMod q))]
  congr 1 with A : 1
  exact PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (moduleSISMap A s))
    fun b => ProbComp.eval (D A b)

/-- **`DecisionModuleLWEWith` is satisfiable**: with uniform errors every distinguisher has
advantage `0`, whatever the secret law and parameters. -/
theorem decisionModuleLWEWith_uniform_error (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))) :
    DecisionModuleLWEWith m d n q secret
      fun κ => PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ)) := by
  intro D _
  simp only [realGame_uniform_error_eq_randomGame, Game.advantage_self]
  exact negligible_zero

end CslibFrontierTests.DecisionModuleLWE

end

section

namespace CslibFrontierTests.Crypto.LWESearchToDecision

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeLWE
open Turing.MultiTapeTM
open scoped NNReal

/-- Two estimators per coordinate plus the uniform one, two trials each, one row per block. -/
example : searchSamples 1 2 2 1 = 6 := rfl

example : trueCount ![true, false, true] = 2 := by decide

/-- Re-randomizing `[b | a] = [1 | 2]` over `ZMod 3` by `s' = 1` gives `[1 + 2 | 2] = [0 | 2]`. -/
example :
    rerandomizeSecret (n := 1) (m := 1) (q := 3) (fun _ => ![1, 2]) (fun _ => 1) =
      fun _ => ![0, 2] := by
  funext i c
  fin_cases i
  fin_cases c <;> decide

/-- A positive-gap LWE distinguisher testing whether the target entry `b` is `0`
(`bits = encMatrix 1 2 2 ![![0, 0]]` or `bits = encMatrix 1 2 2 ![![0, 1]]`). -/
def posGapDistinguisher (bits : List Bool) : ProbComp Bool :=
  pure (decide
    (bits = encMatrix 1 2 2 (Matrix.of ![![0, 0]]) ∨
      bits = encMatrix 1 2 2 (Matrix.of ![![0, 1]])))

private def vec1Equiv : ZMod 2 ≃ (Fin 1 → ZMod 2) where
  toFun x _ := x
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := funext fun i => by fin_cases i; rfl

private def mat11Equiv : ZMod 2 ≃ Matrix (Fin 1) (Fin 1) (ZMod 2) where
  toFun a := Matrix.of fun _ _ => a
  invFun A := A 0 0
  left_inv _ := rfl
  right_inv A := by ext i j; fin_cases i; fin_cases j; rfl

private theorem mat11Equiv_apply (a : ZMod 2) (i j : Fin 1) : mat11Equiv a i j = a := rfl

private def mat12Equiv : ZMod 2 × ZMod 2 ≃ Matrix (Fin 1) (Fin 2) (ZMod 2) where
  toFun p := Matrix.of fun _ => ![p.1, p.2]
  invFun M := (M 0 0, M 0 1)
  left_inv p := by cases p; rfl
  right_inv M := by ext i j; fin_cases i; fin_cases j <;> rfl

private theorem pi_fin1_pure_zero :
    PMF.pi (fun _ : Fin 1 => PMF.pure (0 : ZMod 2)) = PMF.pure (fun _ => 0) := by
  ext e
  have he : (e = fun _ => 0) ↔ e 0 = 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
  simp [PMF.pi_apply, PMF.pure_apply, he]

private theorem posGapDistinguisher_encMatrix (M : Matrix (Fin 1) (Fin 2) (ZMod 2)) :
    posGapDistinguisher (encMatrix 1 2 2 M) = pure (decide (M 0 0 = 0)) := by
  have hiff : (M = Matrix.of ![![0, 0]] ∨ M = Matrix.of ![![0, 1]]) ↔ M 0 0 = 0 := by
    revert M; decide
  simp only [posGapDistinguisher, EmbeddingLike.apply_eq_iff_eq]
  exact congrArg pure (decide_eq_decide.mpr hiff)

/-- Under `n = m = 1, q = 2` and zero noise, `posGapDistinguisher` accepts real samples with
probability `3 / 4` (since `a * s = 0` for `3` of the `4` uniform pairs `(s, a)`). -/
theorem posGapDistinguisher_real_accept :
    (Game.succProbability (distinguishingGame
      (realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => pure 0) 0)
      posGapDistinguisher) : ℝ) = 3 / 4 := by
  rw [Game.coe_succProbability, distinguishingGame_eq_bind, realEnsemble, PMF.monad_bind_eq_bind,
    PMF.bind_map]
  change (((LWE.publicMatrixLaw 1 1 (pure (0 : ZMod 2))).bind fun M =>
    ProbComp.eval (posGapDistinguisher (encMatrix 1 2 2 M))) true).toReal = 3 / 4
  simp only [posGapDistinguisher_encMatrix, ProbComp.eval_pure, LWE.publicMatrixLaw,
    pi_fin1_pure_zero, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
    PMF.pure_bind]
  rw [← PMF.uniformOfFintype_map_equiv vec1Equiv, ← PMF.uniformOfFintype_map_equiv mat11Equiv]
  simp only [PMF.bind_map, Function.comp_def, PMF.bind_apply, PMF.uniformOfFintype_apply,
    PMF.pure_apply, LWE.publicMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.cons_zero,
    vec1Equiv, mat11Equiv_apply, Equiv.coe_fn_mk, add_zero, tsum_fintype, ZMod.card]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), mul_zero, zero_mul, mul_one,
    decide_true, (by decide : decide ((1 : ZMod 2) = 0) = false), Bool.true_eq_false, ↓reduceIte,
    add_zero, Nat.cast_ofNat, ENNReal.inv_two_add_inv_two]
  rw [ENNReal.toReal_add (by norm_num) (ENNReal.mul_ne_top (by norm_num) (by norm_num)),
    ENNReal.toReal_mul]
  norm_num

/-- Under `n = m = 1, q = 2`, `posGapDistinguisher` accepts uniform samples with probability
`1 / 2`. -/
theorem posGapDistinguisher_uniform_accept :
    (Game.succProbability (distinguishingGame
      (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) 0)
      posGapDistinguisher) : ℝ) = 1 / 2 := by
  rw [Game.coe_succProbability, distinguishingGame_eq_bind, uniformEnsemble, PMF.monad_bind_eq_bind,
    PMF.bind_map]
  change (((PMF.uniformOfFintype (Matrix (Fin 1) (Fin 2) (ZMod 2))).bind fun M =>
    ProbComp.eval (posGapDistinguisher (encMatrix 1 2 2 M))) true).toReal = 1 / 2
  simp only [posGapDistinguisher_encMatrix, ProbComp.eval_pure]
  rw [← PMF.uniformOfFintype_map_equiv mat12Equiv, ← PMF.uniformOfFintype_prod]
  simp only [PMF.bind_map, PMF.map_bind, PMF.bind_bind, Function.comp_def, PMF.bind_apply,
    PMF.uniformOfFintype_apply, PMF.pure_apply, mat12Equiv, Equiv.coe_fn_mk, Matrix.of_apply,
    Matrix.cons_val_zero, tsum_fintype, ZMod.card]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  norm_num [ENNReal.toReal_add, ENNReal.toReal_mul]

/-- `posGapDistinguisher` achieves Decision LWE advantage `|3 / 4 - 1 / 2| = 1 / 4`. -/
theorem posGapDistinguisher_advantage :
    (Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => pure 0) 0)
        posGapDistinguisher)
      (distinguishingGame
        (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) 0)
        posGapDistinguisher) : ℝ) = 1 / 4 := by
  rw [Game.coe_advantage, posGapDistinguisher_real_accept, posGapDistinguisher_uniform_accept]
  norm_num

/- ### Tests for `SearchToDecision.Efficient` -/

example : argmaxGuess 3 5 [2, 5, 1] = 2 := by decide

example : argmaxGuess 2 0 [0, 4] = 1 := by decide

example : unflattenRows 2 2 [1, 2, 3, 4] = [[1, 2], [3, 4]] := by decide

example : shiftRerandomizeRows 1 1 3 0 0 [[1, 2]] [0] [1] = [[1, 0]] := by decide

/-- Concrete TV + Hoeffding bound specialized to `posGapDistinguisher`. -/
theorem searchToDecisionWord_posGapDistinguisher (N width : ℕ) :
    1 - (1 * 2 + 1) * (2 * Real.exp (-(N * (1 / 4 : ℝ) ^ 2) / 8)) -
        ((N * (1 * (1 + 1) + 1 * 2 * (1 + 1)) : ℕ) : ℝ) * ((2 : ℝ) / 2 ^ width) ≤
      Game.succProbability (searchGame 1 (searchSamples 1 2 N 1) 2 (pure 0)
        (reduceSearchToDecisionWord 0 1 1 2 N width (fun _ => posGapDistinguisher))) := by
  have h := searchToDecisionWord (n := 1) (m := 1) (q := 2) (noise := pure 0)
    0 (fun _ => posGapDistinguisher) N width
  rwa [posGapDistinguisher_advantage] at h

/-- Nonvacuity witness for `PrimeDecisionLWE`: for fixed dimension `n = 1`, sample count `m = 1`,
modulus `q = 2`, and zero noise, `posGapDistinguisher` achieves constant advantage `1 / 4`. -/
theorem not_primeDecisionLWE_const :
    ¬ PrimeDecisionLWE (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) := by
  intro hdec
  have hD : IsPPT encBool (fun _ => posGapDistinguisher) :=
    (ComputableInPolyTime.decide_or
      ((ComputableInPolyTime.snd encUnary encBits).decide_eq'
        (ComputableInPolyTime.const (encMatrix 1 2 2 (Matrix.of ![![0, 0]]))))
      ((ComputableInPolyTime.snd encUnary encBits).decide_eq'
        (ComputableInPolyTime.const (encMatrix 1 2 2 (Matrix.of ![![0, 1]]))))).isPPTOn
  have hneg := hdec (fun _ => posGapDistinguisher) hD
  have hadv (κ : ℕ) :
      Game.advantage
        (distinguishingGame
          (realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) κ)
          posGapDistinguisher)
        (distinguishingGame
          (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) κ)
          posGapDistinguisher) = (4⁻¹ : ℝ≥0) := by
    apply NNReal.coe_injective
    change (Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => pure 0) 0)
        posGapDistinguisher)
      (distinguishingGame
        (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) 0)
        posGapDistinguisher) : ℝ) = ((4⁻¹ : ℝ≥0) : ℝ)
    rw [posGapDistinguisher_advantage]
    norm_num
  have heq : (fun κ => Game.advantage
        (distinguishingGame
          (realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) κ)
          posGapDistinguisher)
        (distinguishingGame
          (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) κ)
          posGapDistinguisher)) = fun _ => (4⁻¹ : ℝ≥0) := funext hadv
  rw [heq] at hneg
  exact not_negligible_const (by norm_num) hneg

/-- Nonvacuity witness for `PrimeSearchLWE`: for fixed dimension `n = 1` and modulus `q = 2`,
guessing the constant zero secret vector succeeds with probability `1 / 2`. -/
theorem not_primeSearchLWE_const :
    ¬ PrimeSearchLWE (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) := by
  intro hsearch
  let solver : ℕ → List Bool → ProbComp (List Bool) :=
    fun _ _ => pure (encZModVec 1 2 (fun _ => 0))
  have hsolver : IsPPT encBits solver :=
    (ComputableInPolyTime.const (encIn := encProd encUnary encBits)
      (encOut := encBits) (encZModVec 1 2 (fun _ => 0))).isPPTOn
  have hneg := hsearch solver hsolver
  have hsucc (κ : ℕ) :
      Game.succProbability (searchGame 1 1 2 (PMF.pure 0) (solver κ)) = (2⁻¹ : ℝ≥0) := by
    change ((searchGame 1 1 2 (PMF.pure 0) (solver κ)) true).toNNReal = (2⁻¹ : ℝ≥0)
    simp only [searchGame, solver, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_const]
    rw [← PMF.uniformOfFintype_map_equiv vec1Equiv]
    simp only [PMF.bind_map, Function.comp_def, PMF.bind_apply, PMF.uniformOfFintype_apply,
      PMF.pure_apply, tsum_fintype, ZMod.card]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    have h0 : vec1Equiv 0 = (fun _ : Fin 1 => (0 : ZMod 2)) := rfl
    have h1 : encZModVec 1 2 (vec1Equiv 1) ≠ encZModVec 1 2 (fun _ => 0) :=
      (encZModVec 1 2).injective.ne fun h => by
        have := congrFun h 0
        contradiction
    simp only [h0, ite_mul, one_mul, zero_mul, tsum_ite_eq, decide_true, h1.symm, decide_false,
      Bool.true_eq_false, ↓reduceIte, mul_one, mul_zero, add_zero]
    rw [ENNReal.toNNReal_inv, Nat.cast_ofNat, ENNReal.toNNReal_ofNat]
  have heq : (fun κ => Game.succProbability (searchGame 1 1 2 (PMF.pure 0) (solver κ))) =
      fun _ => (2⁻¹ : ℝ≥0) := funext hsucc
  rw [heq] at hneg
  exact not_negligible_const (by norm_num) hneg

/-! ### Tests for `SearchToDecision.Concrete` -/

section ConcreteTests

open Probability.ControlTime Turing.MultiTapeTM

-- Concrete TV-error `< 1` operating regime and `advantage_le_sqrt_log_of_search_succ_le` check.
example (noise : PMF (ZMod 2)) (adversary : ℕ → List Bool → ProbComp Bool)
    (hs : (Game.succProbability (searchGame 1 (searchSamples 1 2 100 2) 2 noise
      (reduceSearchToDecisionWord 0 1 2 2 100 20 adversary)) : ℝ) ≤ 1 / 4) :
    (1 / 4 : ℝ) + searchToDecisionTVError 1 2 2 100 20 < 1 ∧
      (Game.advantage
        (distinguishingGame
          (realEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => noise) 0)
          (adversary 0))
        (distinguishingGame
          (uniformEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) 0)
          (adversary 0)) : ℝ) ≤
        Real.sqrt (8 / (100 : ℝ) *
          Real.log (2 * ((1 * 2 + 1 : ℕ) : ℝ) /
            (1 - 1 / 4 - searchToDecisionTVError 1 2 2 100 20))) := by
  have hlt : (1 / 4 : ℝ) + searchToDecisionTVError 1 2 2 100 20 < 1 := by
    dsimp only [searchToDecisionTVError]
    norm_num
  exact ⟨hlt, advantage_le_sqrt_log_of_search_succ_le 0 adversary 100 20 (by omega) hs hlt⟩

-- Amplified `43 / 80` bound exercised on `posGapDistinguisher` (`adv = 1 / 4`, `C = 4`).
example :
    (43 / 80 : ℝ) ≤ Game.succProbability (searchGame 1
      (searchSamples 1 2 (searchAmpTrials 1 2 0 4) 1) 2 (PMF.pure 0)
      (reduceSearchToDecisionWord 0 1 1 2 (searchAmpTrials 1 2 0 4)
        (searchAmpWidth 1 1 2 0 (searchAmpTrials 1 2 0 4)) (fun _ => posGapDistinguisher))) := by
  have hadv : (4 : ℝ)⁻¹ ≤ (Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => pure 0) 0)
        posGapDistinguisher)
      (distinguishingGame
        (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) 0)
        posGapDistinguisher) : ℝ) := by
    rw [posGapDistinguisher_advantage]
    norm_num
  exact fortyThreeEightieths_le_searchGame_reduceSearchToDecisionWord (κ := 0) (C := 4)
    (PMF.pure 0) (fun _ => posGapDistinguisher) (by omega) hadv

-- Concrete `WithinPrimeSearchControl` recovery, `ControlProfile` extraction, `m = 0` separation,
-- zero-secret sharpness, and noiseless `(1, 2, 2)` decision/search refutations.
example {n m q C : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))] {noise : (κ : ℕ) → PMF (ZMod (q κ))}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hC : ComputableInPolyTime C encUnary encUnary)
    {adversary : Distinguisher} (hadversary : IsPPT encBool adversary)
    (hconc : Game.SuccWithin
      (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
        searchGame (n κ) (searchSamples (n κ) (q κ) (searchAmpTrials (n κ) (q κ) κ (C κ)) (m κ))
          (q κ) (noise κ) (A κ))
      WithinPrimeSearchControl ε) :
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ κ : ℕ, 0 < C κ → (ε κ B : ℝ) < 43 / 80 →
        (Game.advantage
          (distinguishingGame (realEnsemble n m q noise κ) (adversary κ))
          (distinguishingGame (uniformEnsemble n m q κ) (adversary κ)) : ℝ) <
          (C κ : ℝ)⁻¹) ∧
    PrimeDecisionLWE n (fun _ => 0) q noise ∧
    (∀ solver : List Bool → ProbComp (List Bool),
      Game.succProbability (searchGame (n 0) 0 (q 0) (noise 0) solver) ≤
        ((q 0 : ℝ≥0) ^ (n 0))⁻¹) ∧
    Game.succProbability
      (searchGame (n 0) 0 (q 0) (noise 0) (primeZeroSecretSolver n 0)) =
        ((q 0 : ℝ≥0) ^ (n 0))⁻¹ :=
  ⟨exists_controlProfile_advantage_lt_inv_of_succWithin hn hm hq hC hadversary hconc,
   primeDecisionLWE_m_zero n q noise,
   succProbability_searchGame_m_zero_le (n 0) (q 0) (noise 0),
   succProbability_searchGame_primeZeroSecretSolver n (fun _ => 0) q noise 0⟩

example (m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) :
    ¬ PrimeSearchLWE (fun _ => 0) m q noise ∧
    (1 / 2 : ℝ≥0) ≤ Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure 0) 0)
        (primeZeroNoiseRangeDist (fun _ => 1) (fun _ => 2) (fun _ => 2) 0))
      (distinguishingGame
        (uniformEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) 0)
        (primeZeroNoiseRangeDist (fun _ => 1) (fun _ => 2) (fun _ => 2) 0)) ∧
    ¬ PrimeDecisionLWE (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure 0) ∧
    (43 / 80 : ℝ) ≤ Game.succProbability (searchGame 1
      (searchSamples 1 2 (searchAmpTrials 1 2 0 2) 2) 2 (PMF.pure 0)
      (reduceSearchToDecisionWord 0 1 2 2 (searchAmpTrials 1 2 0 2)
        (searchAmpWidth 1 2 2 0 (searchAmpTrials 1 2 0 2)) primeZeroNoiseFixedDist)) := by
  have hzero : ¬ PrimeSearchLWE (fun _ => 0) m q noise :=
    not_primeSearchLWE_of_nonnegl_inv_pow (fun _ => 0) m q noise
      (ComputableInPolyTime.const 0)
      (by simpa [pow_zero] using not_negligible_const (c := (1 : ℝ≥0)) one_ne_zero)
  have hrange := one_sub_le_advantage_primeZeroNoiseRangeDist
    (fun _ => 1) (fun _ => 2) (fun _ => 2) 0
  have hhalf : (1 / 2 : ℝ≥0) ≤ (1 : ℝ≥0) - ((2 : ℕ) : ℝ≥0) ^ 1 / ((2 : ℕ) : ℝ≥0) ^ 2 := by
    apply le_tsub_of_add_le_right
    norm_num
  exact ⟨hzero, hhalf.trans hrange, not_primeDecisionLWE_fixedZeroNoise,
    fortyThreeEightieths_le_searchGame_fixedZeroNoise 0⟩

-- Exercise `ControlProfile` extraction, end-to-end decision recovery, and finite-control sharpness.
example {n m q N width : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))] {noise : (κ : ℕ) → PMF (ZMod (q κ))}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {adversary : Distinguisher} (hadversary : IsPPT encBool adversary)
    (hconc : Game.SuccWithin
      (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
        searchGame (n κ) (searchSamples (n κ) (q κ) (N κ) (m κ)) (q κ) (noise κ) (A κ))
      WithinPrimeSearchControl ε)
    (hsearch : ∀ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary →
      ∃ ε' : ℕ → ControlProfile → ℝ≥0,
        Game.SuccWithin
          (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
            searchGame (n κ) (M κ) (q κ) (noise κ) (A κ))
          WithinPrimeSearchControl ε' ∧
        ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε' κ B) :
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ κ : ℕ, 0 < N κ →
        (ε κ B : ℝ) + searchToDecisionTVError (n κ) (m κ) (q κ) (N κ) (width κ) < 1 →
        (Game.advantage
          (distinguishingGame (realEnsemble n m q noise κ) (adversary κ))
          (distinguishingGame (uniformEnsemble n m q κ) (adversary κ)) : ℝ) ≤
          Real.sqrt (8 / (N κ : ℝ) *
            Real.log (2 * ((n κ * q κ + 1 : ℕ) : ℝ) /
              (1 - ε κ B - searchToDecisionTVError (n κ) (m κ) (q κ) (N κ) (width κ))))) ∧
    PrimeDecisionLWE n m q noise ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.IndistinguishableWithin
          (fun (D : Distinguisher) κ =>
            distinguishingGame
              (realEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure 0) κ)
              (D κ))
          (fun (D : Distinguisher) κ =>
            distinguishingGame
              (uniformEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) κ)
              (D κ))
          WithinDistinguisherControl (fun _ _ => 1 / 2)) ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.SuccWithin
          (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
            searchGame 1 (searchSamples 1 2 (searchAmpTrials 1 2 κ 2) 2) 2 (PMF.pure 0) (A κ))
          WithinPrimeSearchControl (fun _ _ => 1 / 2)) ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.SuccWithin
          (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
            searchGame (n κ) (m κ) (q κ) (noise κ) (A κ))
          WithinPrimeSearchControl (fun _ _ => 0)) := by
  obtain ⟨B1, hB1, hdec⟩ :=
    exists_controlProfile_not_primeDecisionLWE_indistinguishableWithin_fixedZeroNoise
  obtain ⟨B2, hB2, hsrch⟩ := exists_controlProfile_not_primeSearchLWE_fixedZeroNoise
  obtain ⟨B3, hB3, hzero⟩ := exists_controlProfile_not_primeSearchLWE_succWithin hn
  have hq_pos : 0 < ((q 0 : ℝ≥0) ^ (n 0))⁻¹ :=
    inv_pos.mpr (pow_pos (by exact_mod_cast Nat.Prime.pos (Fact.out : Nat.Prime (q 0))) _)
  exact ⟨exists_controlProfile_advantage_le_sqrt_log_of_succWithin
      hn hm hq hN hwidth hadversary hconc,
    primeDecisionLWE_of_primeSearchLWE_controlWithin n m q noise hn hm hq hsearch,
    ⟨B1, hB1, hdec 0 (by norm_num)⟩,
    ⟨B2, hB2, hsrch 0 (by norm_num)⟩,
    ⟨B3, hB3, hzero m q noise 0 hq_pos⟩⟩

-- Exercise `primeSearchLWE_of_controlWithin`, `realEnsemble_m_zero_eq_uniformEnsemble`, PPT
-- certificates, and `advantage_primeZeroNoiseFixedDist_eq`.
example {n m q : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))] {noise : (κ : ℕ) → PMF (ZMod (q κ))}
    (hn : ComputableInPolyTime n encUnary encUnary)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.SuccWithin
      (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
        searchGame (n κ) (m κ) (q κ) (noise κ) (A κ))
      WithinPrimeSearchControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    PrimeSearchLWE n m q noise ∧
    realEnsemble n (fun _ => 0) q noise 0 = uniformEnsemble n (fun _ => 0) q 0 ∧
    IsPPT encBits (primeZeroSecretSolver n) ∧
    IsPPT encBool primeZeroNoiseFixedDist ∧
    Game.advantage
        (distinguishingGame
          (realEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure 0) 0)
          (primeZeroNoiseFixedDist 0))
        (distinguishingGame
          (uniformEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) 0)
          (primeZeroNoiseFixedDist 0)) =
      (9 / 16 : ℝ≥0) :=
  ⟨primeSearchLWE_of_controlWithin n m q noise hconc hneg,
   realEnsemble_m_zero_eq_uniformEnsemble n q noise 0,
   isPPT_primeZeroSecretSolver hn,
   isPPT_primeZeroNoiseFixedDist,
   advantage_primeZeroNoiseFixedDist_eq 0⟩

end ConcreteTests

end CslibFrontierTests.Crypto.LWESearchToDecision

end

namespace CslibFrontierTests.Crypto.Merged.LWETrapdoorFRD

open Cslib.Crypto.LWE.Trapdoor Polynomial

private theorem natDegree_X_sq_add_X_add_one : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
  compute_degree!

private theorem irreducible_X_sq_add_X_add_one : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [natDegree_X_sq_add_X_add_one]; decide
  · intro x
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide

/-- For `n = 2` and `f = X ^ 2 + X + 1`: at `w = 10`, distinct tags have invertible FRD
difference, nonzero tags are invertible, and `frdMatrix 10 f 0 = 0`; at `w = 0`, distinct tags
still have invertible difference (`ZMod 1` is subsingleton). -/
example :
    (∀ u v : Fin 2 → ZMod 2, u ≠ v →
      IsUnit (frdMatrix 10 (X ^ 2 + X + 1) u - frdMatrix 10 (X ^ 2 + X + 1) v)) ∧
    (∀ u : Fin 2 → ZMod 2, u ≠ 0 → IsUnit (frdMatrix 10 (X ^ 2 + X + 1) u)) ∧
    (∀ u v : Fin 2 → ZMod 2, u ≠ v →
      IsUnit (frdMatrix 0 (X ^ 2 + X + 1) u - frdMatrix 0 (X ^ 2 + X + 1) v)) ∧
    frdMatrix 10 (X ^ 2 + X + 1) (0 : Fin 2 → ZMod 2) = 0 :=
  ⟨fun _ _ huv => frdMatrix_sub_isUnit irreducible_X_sq_add_X_add_one
      natDegree_X_sq_add_X_add_one huv,
   fun _ hu => frdMatrix_isUnit irreducible_X_sq_add_X_add_one
      natDegree_X_sq_add_X_add_one hu,
   fun _ _ huv => frdMatrix_sub_isUnit irreducible_X_sq_add_X_add_one
      natDegree_X_sq_add_X_add_one huv,
   frdMatrix_zero⟩

/-- Concrete executable FRD evaluation and Fermat+Hensel inversion over `ZMod (2 ^ w)`:
for `n = 2`, `f = X ^ 2 + X + 1`, `w = 4` (tag `[false, true]`, yielding the non-diagonal
companion matrix `[[0, 1], [1, 1]]` whose inverse over `ZMod 16` is `[[15, 1], [1, 0]]`), and
for `n = 3`, `f = X ^ 3 + X + 1`, `w = 3` (tag `[true, false, true]` over `ZMod 8`):
`H * frdInvWord H = 1` as exact binary matrix words, and `w = 0` yields the empty word. -/
private def frd2H : List Bool :=
  frdMatrixWord 2 4 [true, true] [false, true]

private def frd2Id : List Bool :=
  Cslib.Matrix.buildBinary 2 2 4 fun i j => if i == j then 1 else 0

private def frd3H : List Bool :=
  frdMatrixWord 3 3 [true, true, false] [true, false, true]

private def frd3Id : List Bool :=
  Cslib.Matrix.buildBinary 3 3 3 fun i j => if i == j then 1 else 0

example :
    frd2H ≠ frd2Id ∧
    frd2H.length = 2 * 2 * 4 ∧
    Cslib.Matrix.mulBinary 2 2 2 4 frd2H (frdInvWord 2 4 frd2H) = frd2Id ∧
    Cslib.Matrix.mulBinary 2 2 2 4 (frdInvWord 2 4 frd2H) frd2H = frd2Id ∧
    frd3H ≠ frd3Id ∧
    Cslib.Matrix.mulBinary 3 3 3 3 frd3H (frdInvWord 3 3 frd3H) = frd3Id ∧
    frdInvWord 2 0 [] = [] := by
  decide

end CslibFrontierTests.Crypto.Merged.LWETrapdoorFRD
