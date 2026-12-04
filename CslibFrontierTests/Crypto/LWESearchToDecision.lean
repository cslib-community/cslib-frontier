import CslibFrontier.Crypto.Computational.LWE.SearchToDecision
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Efficient

/-! Tests for `CslibFrontier.Crypto.Computational.LWE.SearchToDecision` and
`CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Efficient`. -/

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

/-! ### Tests for `SearchToDecision.Efficient` -/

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

/--
info: 'Cslib.Crypto.PrimeLWE.isPPT_reduceSearchToDecisionWord' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isPPT_reduceSearchToDecisionWord

/--
info: 'Cslib.Crypto.PrimeLWE.searchToDecisionWord' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms searchToDecisionWord

/--
info: 'Cslib.Crypto.PrimeLWE.primeDecisionLWE_of_primeSearchLWE' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms primeDecisionLWE_of_primeSearchLWE

end CslibFrontierTests.Crypto.LWESearchToDecision
