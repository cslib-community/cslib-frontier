import CslibFrontier.Crypto.Computational.LWE.NormalForm
import CslibFrontier.Crypto.Computational.LWE.NormalForm.Concrete
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision
import CslibFrontier.Tactic.RealizePPT

namespace CslibFrontierTests.Crypto.LWENormalSearchToDecisionAndLPN

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeLWE

/--
info: 'Cslib.Crypto.PrimeLWE.decisionNormalForm' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms decisionNormalForm

/--
info: 'Cslib.Crypto.PrimeLWE.searchNormalForm' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms searchNormalForm

/-- Boundary example for decisionNormalForm: zero dims and zero samples -/
example {noise : PMF (ZMod 2)} (adversary : List Bool → ProbComp Bool) :
    ↑((distinguishingGame (realEnsembleErrorSecret (fun _ => 0) (fun _ => 0) (fun _ => 2)
      (fun _ => noise) 0) adversary).advantage
      (distinguishingGame (uniformEnsemble (fun _ => 0) (fun _ => 0) (fun _ => 2) 0)
      adversary)) ≤
    ↑((distinguishingGame (realEnsemble (fun _ => 0) (fun _ => 0) (fun _ => 2)
      (fun _ => noise) 0) (reduceNormalDecision (n := 0) (m := 0) (q := 2) adversary)).advantage
      (distinguishingGame (uniformEnsemble (fun _ => 0) (fun _ => 0) (fun _ => 2) 0)
      (reduceNormalDecision (n := 0) (m := 0) (q := 2) adversary))) +
    ((PMF.uniformOfFintype (Matrix (Fin 0) (Fin 0) (ZMod 2))).toOuterMeasure
      {A | A.det = 0}).toReal :=
  decisionNormalForm (n := 0) (m := 0) (q := 2) adversary

/-- Boundary example for searchNormalForm: zero dims and zero samples -/
example {noise : PMF (ZMod 2)} (adversary : List Bool → ProbComp (List Bool)) :
    ↑(searchGameErrorSecret 0 0 2 noise adversary).succProbability ≤
    ↑(searchGame 0 0 2 noise
      (reduceNormalSearch (n := 0) (m := 0) (q := 2) adversary)).succProbability +
    ((PMF.uniformOfFintype (Matrix (Fin 0) (Fin 0) (ZMod 2))).toOuterMeasure
      {A | A.det = 0}).toReal :=
  searchNormalForm (n := 0) (m := 0) (q := 2) adversary

/-- Genuine positive-gap LWE distinguisher testing `b = 0` (`[0 | 0]` or `[0 | 1]`). -/
def posGapDistinguisher (b : List Bool) : ProbComp Bool :=
  pure (decide
    (b = encMatrix 1 2 2 (Matrix.of ![![0, 0]]) ∨
      b = encMatrix 1 2 2 (Matrix.of ![![0, 1]])))

private def mat11Equiv : ZMod 2 ≃ Matrix (Fin 1) (Fin 1) (ZMod 2) where
  toFun a _ _ := a
  invFun A := A 0 0
  left_inv _ := rfl
  right_inv A := by ext i j; fin_cases i; fin_cases j; rfl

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

/-- With `noise = pure 0`, error-secret samples have `s = 0` and `e = 0`, so `b = 0` always and
`posGapDistinguisher` has error-secret advantage `|1 - 1 / 2| = 1 / 2`. -/
theorem posGapDistinguisher_errorSecret_advantage :
    (Game.advantage
      (distinguishingGame
        (realEnsembleErrorSecret (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => pure 0) 0)
        posGapDistinguisher)
      (distinguishingGame
        (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) 0)
        posGapDistinguisher) : ℝ) = 1 / 2 := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  have hreal :
      (distinguishingGame
        (realEnsembleErrorSecret (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => pure 0) 0)
        posGapDistinguisher true).toReal = 1 := by
    rw [distinguishingGame_eq_bind, realEnsembleErrorSecret, PMF.monad_bind_eq_bind, PMF.bind_map]
    change (((publicMatrixLawErrorSecret 1 1 2 (pure 0)).bind fun M =>
      ProbComp.eval (posGapDistinguisher (encMatrix 1 2 2 M))) true).toReal = 1
    simp only [posGapDistinguisher_encMatrix, ProbComp.eval_pure, publicMatrixLawErrorSecret,
      pi_fin1_pure_zero, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
      PMF.pure_bind]
    rw [← PMF.uniformOfFintype_map_equiv mat11Equiv]
    simp only [PMF.bind_map, Function.comp_def, PMF.bind_apply, PMF.uniformOfFintype_apply,
      PMF.pure_apply, LWE.publicMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Fin.cons_zero, mat11Equiv, mul_zero, add_zero, decide_true, ↓reduceIte,
      mul_one, tsum_fintype, ZMod.card]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    norm_num [ENNReal.toReal_add]
  have hunif :
      (distinguishingGame
        (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) 0)
        posGapDistinguisher true).toReal = 1 / 2 := by
    rw [distinguishingGame_eq_bind, uniformEnsemble, PMF.monad_bind_eq_bind, PMF.bind_map]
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
  rw [hreal, hunif]
  norm_num

example :
    (1 / 2 : ℝ) ≤
    ↑((distinguishingGame (realEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2)
      (fun _ => pure 0) 0) (reduceNormalDecision (n := 1) (m := 1) (q := 2)
      posGapDistinguisher)).advantage
      (distinguishingGame (uniformEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) 0)
      (reduceNormalDecision (n := 1) (m := 1) (q := 2) posGapDistinguisher))) +
    ((PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (ZMod 2))).toOuterMeasure
      {A | A.det = 0}).toReal := by
  have h := decisionNormalForm (n := 1) (m := 1) (q := 2) (noise := pure 0) posGapDistinguisher
  rwa [posGapDistinguisher_errorSecret_advantage] at h

-- Singular top block reduction logic on zero word
example : reduceNormalDecision (n := 1) (m := 0) (q := 2) (fun _ => pure true) [false, false]
    = pure false := by
  have h : Turing.MultiTapeTM.frames [false, false] = [[], []] := by
    rw [Turing.MultiTapeTM.frames]
    dsimp [Cslib.Encoding.undelimit, Cslib.Encoding.dropDelimited]
    rw [Turing.MultiTapeTM.frames]
    dsimp [Cslib.Encoding.undelimit, Cslib.Encoding.dropDelimited]
    rw [Turing.MultiTapeTM.frames]
    rfl
  simp [reduceNormalDecision, topBlock, decodeMatrix, gaussInv?, h]

-- Genuine encoded singular block
example : reduceNormalDecision (n := 1) (m := 0) (q := 2) (fun _ => pure true)
    (encMatrix 1 2 2 ![![0, 0]]) = pure false := by
  change reduceNormalDecision (n := 1) (m := 0) (q := 2) (fun _ => pure true)
    (encMatrix 1 2 2 (Matrix.of ![![0, 0]])) = pure false
  unfold reduceNormalDecision
  rw [decodeMatrix_encMatrix]
  simp [gaussInv?, topBlock]

-- Genuine encoded invertible block
example : reduceNormalDecision (n := 1) (m := 0) (q := 2) (fun _ => pure true)
    (encMatrix 1 2 2 ![![0, 1]]) = pure true := by
  change reduceNormalDecision (n := 1) (m := 0) (q := 2) (fun _ => pure true)
    (encMatrix 1 2 2 (Matrix.of ![![0, 1]])) = pure true
  unfold reduceNormalDecision
  rw [decodeMatrix_encMatrix]
  simp [gaussInv?, topBlock]

section ConcreteChecks

open Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

example (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hq : ComputableInPolyTime q encUnary encNat)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hdec : Game.IndistinguishableWithin
      (fun (D : Distinguisher) κ =>
        distinguishingGame (realEnsemble n (fun k => n k + m k) q noise κ) (D κ))
      (fun (D : Distinguisher) κ =>
        distinguishingGame (uniformEnsemble n (fun k => n k + m k) q κ) (D κ))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => ε κ B) :
    ComputationallyIndistinguishable (realEnsembleErrorSecret n m q noise)
      (uniformEnsemble n m q) := by
  obtain ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hconc⟩ :=
    decisionNormalForm_controlWithin n m q noise hq hdec
  have _ : 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ := ⟨hc₁, hd₁, hc₂, hd₂⟩
  have _ : ∀ {B : ControlProfile}, PolynomiallyBounded B.profile →
      PolynomiallyBounded (normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ B).profile :=
    fun hB => polynomiallyBounded_normalControlProfile kGlue sGlue c₁ d₁ c₂ d₂ hB
  have _ : Game.IndistinguishableWithin _ _ WithinDistinguisherControl _ := hconc
  exact decisionNormalForm_of_controlWithin n m q noise hq hdec hneg

-- Inline factor-4 concrete regime check (`4 * (1 / 16 : ℝ≥0) < 1`)
example : (4 : ℝ≥0) * (1 / 16 : ℝ≥0) < 1 := by
  rw [← NNReal.coe_lt_coe]
  push_cast
  norm_num

example (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hq : ComputableInPolyTime q encUnary encNat)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hsearch : Game.SuccWithin
      (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
        searchGame (n κ) (n κ + m κ) (q κ) (noise κ) (A κ))
      WithinPrimeSearchControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => ε κ B) :
    ∀ adversary : ℕ → List Bool → ProbComp (List Bool),
      IsPPT encBits adversary →
        Negligible fun κ =>
          Game.succProbability
            (searchGameErrorSecret (n κ) (m κ) (q κ) (noise κ) (adversary κ)) := by
  obtain ⟨kGlue, sGlue, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hconc⟩ :=
    searchNormalForm_controlWithin n m q noise hq hsearch
  have _ : 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ := ⟨hc₁, hd₁, hc₂, hd₂⟩
  have _ : Game.SuccWithin _ WithinPrimeSearchControl _ := hconc
  exact searchNormalForm_of_controlWithin n m q noise hq hsearch hneg

example (n m : ℕ → ℕ) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ κ, 0 < m κ →
        ¬ Game.IndistinguishableWithin
          (fun (D : Distinguisher) k =>
            distinguishingGame
              (realEnsembleErrorSecret n m (fun _ => 2) (fun _ => PMF.pure 0) k) (D k))
          (fun (D : Distinguisher) k =>
            distinguishingGame (uniformEnsemble n m (fun _ => 2) k) (D k))
          WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have _ : ∀ _ : ℕ, Fact (Nat.Prime 2) := fun _ => ⟨Nat.prime_two⟩
  have hq : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encNat := by realize_ppt
  obtain ⟨B, hB, hnot⟩ :=
    exists_controlProfile_not_normalDecision_indistinguishableWithin_zeroNoise
      n m (fun _ => 2) hq
  refine ⟨B, hB, fun κ hm => hnot κ hm ?_⟩
  simp only [Nat.cast_ofNat]
  have hle : (1 : ℝ≥0) / (2 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  rw [← NNReal.coe_lt_coe, NNReal.coe_sub hle]
  push_cast
  norm_num

example (n m : ℕ → ℕ) (hm : ∀ κ, 0 < m κ) :
    ¬ ComputationallyIndistinguishable
      (realEnsembleErrorSecret n m (fun _ => 2) (fun _ => PMF.pure 0))
      (uniformEnsemble n m (fun _ => 2)) := by
  have _ : ∀ _ : ℕ, Fact (Nat.Prime 2) := fun _ => ⟨Nat.prime_two⟩
  have hq : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encNat := by realize_ppt
  exact not_computationallyIndistinguishable_normalDecision_zeroNoise n m (fun _ => 2) hq hm

example (m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))] :
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.SuccWithin
        (fun (A : ℕ → List Bool → ProbComp (List Bool)) k =>
          searchGameErrorSecret 1 (m k) (q k) (PMF.pure 0) (A k))
        WithinPrimeSearchControl (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    (¬ ∀ adversary : ℕ → List Bool → ProbComp (List Bool),
        IsPPT encBits adversary →
          Negligible fun κ =>
            Game.succProbability
              (searchGameErrorSecret 1 (m κ) (q κ) (PMF.pure 0) (adversary κ))) := by
  have hn : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := by realize_ppt
  obtain ⟨B, hB, hnot⟩ :=
    exists_controlProfile_not_normalSearch_succWithin_zeroNoise (fun _ => 1) m q hn
  refine ⟨⟨B, hB, hnot 0 ?_⟩,
    not_searchNormalForm_zeroNoise (fun _ => 1) m q hn⟩
  rw [← NNReal.coe_lt_coe]
  push_cast
  norm_num

example (m : ℕ → ℕ) (κ : ℕ) :
    Game.succProbability
      (searchGameErrorSecret 0 (m κ) 2 (PMF.uniformOfFintype (ZMod 2))
        (normalZeroSecretGuess (fun _ => 0) κ)) = 1 ∧
    Game.succProbability
      (searchGameErrorSecret 1 (m κ) 2 (PMF.uniformOfFintype (ZMod 2))
        (normalZeroSecretGuess (fun _ => 1) κ)) = (1 / 2 : ℝ≥0) := by
  have _ : ∀ _ : ℕ, Fact (Nat.Prime 2) := fun _ => ⟨Nat.prime_two⟩
  constructor
  · simpa using succProbability_searchGameErrorSecret_uniformNoise_zeroGuess_eq
      (fun _ => 0) m (fun _ => 2) κ
  · simpa using succProbability_searchGameErrorSecret_uniformNoise_zeroGuess_eq
      (fun _ => 1) m (fun _ => 2) κ

example (m : ℕ → ℕ) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.SuccWithin
        (fun (A : ℕ → List Bool → ProbComp (List Bool)) k =>
          searchGameErrorSecret 1 (m k) 2 (PMF.uniformOfFintype (ZMod 2)) (A k))
        WithinPrimeSearchControl (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have _ : ∀ _ : ℕ, Fact (Nat.Prime 2) := fun _ => ⟨Nat.prime_two⟩
  have hn : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := by realize_ppt
  obtain ⟨B, hB, hnot⟩ :=
    exists_controlProfile_not_normalSearch_succWithin_uniformNoise_lt
      (fun _ => 1) m (fun _ => 2) hn
  refine ⟨B, hB, hnot 0 ?_⟩
  rw [← NNReal.coe_lt_coe]
  push_cast
  norm_num

example (advDec : Distinguisher) (hDec : IsPPT encBool advDec)
    (advSearch : ℕ → List Bool → ProbComp (List Bool)) (hSearch : IsPPT encBits advSearch) :
    IsPPT encBool (normalDecisionReduction (fun _ => 2) advDec) ∧
      IsPPT encBits (normalSearchReduction (fun _ => 2) advSearch) := by
  have _ : ∀ _ : ℕ, Fact (Nat.Prime 2) := fun _ => ⟨Nat.prime_two⟩
  have hq : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encNat := by realize_ppt
  exact ⟨isPPT_normalDecisionReduction (fun _ => 2) hq hDec,
    isPPT_normalSearchReduction (fun _ => 2) hq hSearch⟩

end ConcreteChecks

end CslibFrontierTests.Crypto.LWENormalSearchToDecisionAndLPN
