/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import Cslib.Probability.PMF
public import CslibFrontier.DataStructure.Online.KuhnAndYao
import Mathlib.Data.Fintype.Pi

/-!
# Client tests for `CslibFrontier.DataStructure.Online.KuhnAndYao`

Exercises all four headline theorems on a concrete two-state online prediction problem
(`bitPredictProblem`):
- `exists_randStrategy_expectedCost_eq`: finite-horizon Kuhn realization of a fair-coin
  behavioural strategy on a two-sequence horizon;
- `exists_le_mul_expectedCost_behavioral`: finite-support behavioural Yao principle;
- `not_isCompetitiveFrom_rand_of_yao` and `not_isCompetitiveFrom_behavioral_of_yao`:
  additive-slack Yao lower-bound compilers excluding `(3 / 2, 10)`-competitiveness for every
  mixed and behavioural strategy.
-/

public section

namespace CslibFrontierTests.DataStructure.Online.KuhnAndYao

open Cslib.DataStructure.Online Cslib.Probability Finset
open scoped BigOperators ENNReal

/-- Concrete two-state online prediction problem: cost `1` if the pre-request state matches the
request and `5` otherwise, with unrestricted next-state choice. -/
abbrev bitPredictProblem : Problem where
  State := Bool
  Req := Bool
  ValidInit _ := True
  ValidStep _ _ _ := True
  stepCost s r _ := if s = r then 1 else 5

/-- Behavioural strategy tossing a fresh fair coin after every request. -/
@[expose] noncomputable def coinBehavioral : BehavioralStrategy bitPredictProblem where
  Mem := Bool
  ValidMem _ := True
  project := id
  init := id
  step _ _ := PMF.uniformOfFintype Bool
  valid_init _ := ⟨trivial, rfl⟩
  valid_step _ _ _ _ := ⟨trivial, trivial⟩

/-! ## 1. Finite-horizon Kuhn realization witness -/

/-- Witness instantiating finite-horizon Kuhn realization on a two-sequence horizon. -/
theorem witness_kuhn_realization :
    ∃ μ : RandStrategy bitPredictProblem,
      ∀ reqs ∈ ({[false, true], [true, false]} : Finset (List Bool)),
        RandStrategy.expectedCost μ false reqs = coinBehavioral.expectedCost false reqs :=
  exists_randStrategy_expectedCost_eq coinBehavioral trivial {[false, true], [true, false]}

/-! ## 2. Finite-support behavioural Yao witness -/

/-- Witness instantiating the finite-support behavioural Yao principle on `bitPredictProblem`. -/
theorem witness_behavioral_yao :
    ∃ b ∈ (PMF.uniformOfFintype Bool).support,
      (3 : ℝ≥0∞) ≤ 1 * coinBehavioral.expectedCost false [b] := by
  have hg : ∑ b : Bool, PMF.uniformOfFintype Bool b * (3 : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofNat_ne_top
  refine exists_le_mul_expectedCost_behavioral (P := bitPredictProblem)
    (PMF.uniformOfFintype Bool) trivial (fun b => [b]) (fun _ => 3) 1 hg (fun A => ?_)
    coinBehavioral
  have hcard : (Fintype.card Bool : ℝ≥0∞) = 2 := by rw [Fintype.card_bool]; norm_num
  have hcosts : A.cost false [false] = 1 ∧ A.cost false [true] = 5 := by
    simp only [DetStrategy.cost, DetStrategy.states, DetStrategy.statesFrom,
      Problem.scheduleCost, bitPredictProblem, ↓reduceIte, Bool.false_eq_true, add_zero, and_self]
  simp only [PMF.uniformOfFintype_apply, hcard, Fintype.sum_bool, one_mul, hcosts.1, hcosts.2,
    Nat.cast_one, Nat.cast_ofNat]
  rw [← mul_add, ← mul_add, show (3 : ℝ≥0∞) + 3 = 6 by norm_num,
    show (5 : ℝ≥0∞) + 1 = 6 by norm_num]

/-! ## 3. Additive-slack Yao lower-bound witnesses (mixed and behavioural) -/

private theorem bitPredict_validSchedule (s : Bool) (reqs states : List Bool)
    (hlen : states.length = reqs.length) :
    bitPredictProblem.ValidSchedule s reqs states := by
  induction reqs generalizing s states with
  | nil =>
    cases states with
    | nil => trivial
    | cons _ _ => cases hlen
  | cons r rs ih =>
    cases states with
    | nil => cases hlen
    | cons s' ss => exact ⟨trivial, ih s' ss (Nat.succ.inj hlen)⟩

private theorem bitPredict_optCost (s : Bool) (u : List Bool) :
    bitPredictProblem.scheduleCost s (s :: u) (u ++ [false]) = u.length + 1 := by
  induction u generalizing s with
  | nil =>
    simp only [List.nil_append, Problem.scheduleCost, bitPredictProblem, ↓reduceIte,
      List.length_nil, Nat.zero_add]
  | cons r rs ih =>
    simp only [List.cons_append, Problem.scheduleCost, bitPredictProblem, ↓reduceIte,
      List.length_cons]
    rw [ih r]
    omega

private theorem bitPredict_det_sum_costFrom (A : DetStrategy bitPredictProblem) :
    ∀ (k : ℕ) (m : A.Mem),
      ∑ u : Fin k → Bool, A.costFrom m (List.ofFn u) = 3 * k * 2 ^ k := by
  intro k
  induction k with
  | zero =>
    intro m
    simp only [List.ofFn_zero]
    change ∑ _ : Fin 0 → Bool, 0 = 3 * 0 * 2 ^ 0
    simp only [Finset.sum_const_zero, Nat.mul_zero, Nat.zero_mul]
  | succ k ih =>
    intro m
    have heq :
        ∑ u : Fin (k + 1) → Bool, A.costFrom m (List.ofFn u) =
          ∑ b : Bool, ∑ v : Fin k → Bool,
            (bitPredictProblem.stepCost (A.project m) b (A.project (A.step m b)) +
              A.costFrom (A.step m b) (List.ofFn v)) := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv fun _ => Bool).symm _ _ fun u => ?_
      have hof : List.ofFn u = u 0 :: List.ofFn (Fin.tail u) := List.ofFn_succ
      rw [hof, DetStrategy.costFrom_cons]
      rfl
    rw [heq]
    have hcard : Fintype.card (Fin k → Bool) = 2 ^ k := by
      simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_bool]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, ih]
    rw [Fintype.sum_bool, Fintype.sum_bool]
    have hstep : (if A.project m = true then 1 else 5) + (if A.project m = false then 1 else 5) =
        6 := by
      cases h : A.project m <;> rfl
    have hmul : 2 ^ k * (if A.project m = true then 1 else 5) +
        2 ^ k * (if A.project m = false then 1 else 5) = 6 * 2 ^ k := by
      rw [← mul_add, hstep, mul_comm]
    rw [hmul, pow_succ]
    ring

private theorem bitPredict_adversary (N : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (ν : PMF ι)
      (reqs : ι → List Bool) (states : ι → List Bool),
      (∀ i, bitPredictProblem.ValidSchedule false (reqs i) (states i)) ∧
      (N : ℝ≥0∞) ≤ ∑ i, ν i * (bitPredictProblem.scheduleCost false (reqs i) (states i) : ℝ≥0∞) ∧
      ∀ A : DetStrategy bitPredictProblem,
        ((2 : ℕ) : ℝ≥0∞) *
            ∑ i, ν i * (bitPredictProblem.scheduleCost false (reqs i) (states i) : ℝ≥0∞) ≤
          ((1 : ℕ) : ℝ≥0∞) * ∑ i, ν i * (A.cost false (reqs i) : ℝ≥0∞) := by
  let k := N + 1
  refine ⟨Fin k → Bool, inferInstance, PMF.uniformOfFintype (Fin k → Bool),
    fun u => false :: List.ofFn u, fun u => List.ofFn u ++ [false], ?_, ?_, ?_⟩
  · intro u
    exact bitPredict_validSchedule false _ _ (by simp only [List.length_append, List.length_ofFn,
      List.length_cons, List.length_nil])
  · have hopt : ∀ u : Fin k → Bool,
        bitPredictProblem.scheduleCost false (false :: List.ofFn u) (List.ofFn u ++ [false]) =
          k + 1 := fun u => by
      rw [bitPredict_optCost, List.length_ofFn]
    have h1 : ∑ i : Fin k → Bool, PMF.uniformOfFintype (Fin k → Bool) i = 1 :=
      (tsum_fintype _).symm.trans (PMF.uniformOfFintype (Fin k → Bool)).tsum_coe
    simp_rw [hopt]
    rw [← Finset.sum_mul, h1, one_mul]
    exact_mod_cast (show N ≤ k + 1 by omega)
  · intro A
    have hopt : ∀ u : Fin k → Bool,
        bitPredictProblem.scheduleCost false (false :: List.ofFn u) (List.ofFn u ++ [false]) =
          k + 1 := fun u => by
      rw [bitPredict_optCost, List.length_ofFn]
    have hcostA : ∀ u : Fin k → Bool,
        A.cost false (false :: List.ofFn u) =
          1 + A.costFrom (A.step (A.init false) false) (List.ofFn u) := fun u => by
      rw [A.cost_eq_costFrom trivial, DetStrategy.costFrom_cons, (A.valid_init trivial).2]
      rfl
    have hcard : Fintype.card (Fin k → Bool) = 2 ^ k := by
      simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_bool]
    have hsumA :
        ∑ u : Fin k → Bool, (A.cost false (false :: List.ofFn u) : ℝ≥0∞) =
          ((1 + 3 * k) * 2 ^ k : ℕ) := by
      simp_rw [hcostA, Nat.cast_add, Nat.cast_one]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one,
        ← Nat.cast_sum, bitPredict_det_sum_costFrom A k (A.step (A.init false) false)]
      norm_cast
      ring
    simp_rw [hopt, PMF.uniformOfFintype_apply, hcard]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsumA, Nat.cast_one, one_mul, Finset.sum_const,
      Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]
    have h2pow : ((2 ^ k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k (by decide))
    have h2top : ((2 ^ k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [← mul_assoc ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel h2pow h2top,
      one_mul, Nat.cast_mul, mul_comm ((1 + 3 * k : ℕ) : ℝ≥0∞), ← mul_assoc,
      ENNReal.inv_mul_cancel h2pow h2top, one_mul]
    exact_mod_cast (show 2 * (k + 1) ≤ 1 + 3 * k by omega)

/-- Witness refuting `(3 / 2, 10)`-competitiveness for every mixed randomized strategy. -/
theorem witness_not_isCompetitiveFrom_rand (μ : RandStrategy bitPredictProblem) :
    ¬ RandStrategy.IsCompetitiveFrom μ false (3 / 2) 10 :=
  not_isCompetitiveFrom_rand_of_yao (p := 2) (q := 1) (by decide) bitPredict_adversary μ
    (by
      rw [Nat.cast_ofNat, Nat.cast_one, div_one]
      exact ENNReal.div_lt_of_lt_mul (by norm_num))
    (by decide)

/-- Witness refuting `(3 / 2, 10)`-competitiveness for every behavioural strategy. -/
theorem witness_not_isCompetitiveFrom_behavioral (B : BehavioralStrategy bitPredictProblem) :
    ¬ B.IsCompetitiveFrom false (3 / 2) 10 :=
  not_isCompetitiveFrom_behavioral_of_yao trivial (p := 2) (q := 1) (by decide) bitPredict_adversary
    B (by
      rw [Nat.cast_ofNat, Nat.cast_one, div_one]
      exact ENNReal.div_lt_of_lt_mul (by norm_num))
    (by decide)

end CslibFrontierTests.DataStructure.Online.KuhnAndYao
