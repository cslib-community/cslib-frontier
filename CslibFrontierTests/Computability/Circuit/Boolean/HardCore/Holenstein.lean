/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.HardCore.Holenstein
import CslibFrontier.Computability.Circuit.Boolean.CountingBound

/-!
# Holenstein's optimal-density hard-core lemma and Barak–Hardt–Kale boosting: concrete tests

Concrete finite witnesses exercising:
- `δ'`-smooth distributions, `klDiv_nonneg`, and `klDiv_pythagorean` for `bregmanProject`;
- logarithmic boosting round count `bregmanRounds`;
- non-uniform smooth oracle boosting (`bregmanBoost_strictMajority_agree_gt`,
  `bregmanBoost_exists_threshold_agree_gt`, `exists_isHardCoreMeasure_or_bregmanBoost`), including a
  weak learner whose output depends on the measure, and amplification on `BitString 2` of weak
  hypotheses that are each wrong on one input into an exact strict majority vote;
- non-vacuous optimal-density hard-core measures (`exists_isHardCoreMeasure_two_mul`), hard-core
  sets (`exists_isHardCoreSet_two_mul`), and sharper Yao XOR amplification
  (`card_eq_xorPower_div_le_two_mul`, `isAverageCaseHard_xorPower_two_mul`);
- information-theoretic `2 δ` density tightness (`subcubeParityWitness`,
  `not_isHardCoreMeasure_subcubeParityWitness`).
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.HardCore.Holenstein

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Smoothness, Bregman projection, and KL Pythagorean inequality -/

private noncomputable def pUniform1 : BitString 1 → ℝ := fun _ => 1 / 2

private noncomputable def wSample1 : BitString 1 → ℝ := fun x => if x 0 then 3 else 1

example : IsSmoothDist (3 / 4 : ℝ) (bregmanProject (3 / 4) wSample1) ∧
    0 ≤ klDiv pUniform1 (bregmanProject (3 / 4) wSample1) ∧
    klDiv pUniform1 (bregmanProject (3 / 4) wSample1) ≤
      klDiv pUniform1 wSample1 + Real.log (∑ y, wSample1 y) := by
  have hp : IsSmoothDist (3 / 4 : ℝ) pUniform1 := by
    have h := isSmoothDist_uniform (n := 1) (δ' := 3 / 4) (by norm_num)
    rwa [show (fun _ : BitString 1 => (1 : ℝ) / 2 ^ 1) = pUniform1 from
      funext fun _ => by dsimp only [pUniform1]; norm_num] at h
  have hw : ∀ x : BitString 1, 0 < wSample1 x := fun x => by
    dsimp only [wSample1]
    split_ifs <;> norm_num
  have hsm := bregmanProject_isSmoothDist (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) hw
  have hkl0 := klDiv_nonneg (fun _ => by dsimp only [pUniform1]; norm_num)
    (bregmanProject_pos (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) hw) hp.2 hsm.2
  have hpyth := klDiv_pythagorean (by norm_num : (0 : ℝ) < 3 / 4) hp hw
  exact ⟨hsm, hkl0, hpyth⟩

/-- Boundary witnesses for `IsSmoothDist` at `δ' = 0` and `δ' = 1`: uniform is both `0`-smooth
and `1`-smooth, while a point mass on `BitString 1` is `0`-smooth yet not `1`-smooth (confirming
antitonicity at `δ' = 0` without `1 / 0 = 0` collapse). -/
example :
    IsSmoothDist (0 : ℝ) pUniform1 ∧
    IsSmoothDist (1 : ℝ) pUniform1 ∧
    IsSmoothDist (0 : ℝ) (fun x : BitString 1 => if x 0 then 1 else 0) ∧
    ¬ IsSmoothDist (1 : ℝ) (fun x : BitString 1 => if x 0 then 1 else 0) := by
  have hunif : (fun _ : BitString 1 => (1 : ℝ) / 2 ^ 1) = pUniform1 :=
    funext fun _ => by
      dsimp only [pUniform1]
      norm_num
  have h0 : IsSmoothDist (0 : ℝ) pUniform1 := hunif ▸ isSmoothDist_uniform (n := 1) (by norm_num)
  have h1 : IsSmoothDist (1 : ℝ) pUniform1 := hunif ▸ isSmoothDist_uniform (n := 1) le_rfl
  have hsum : ∑ x : BitString 1, (if x 0 then (1 : ℝ) else 0) = 1 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hcard : #{x : BitString 1 | x 0 = true} = 1 := by decide
    exact_mod_cast hcard
  refine ⟨h0, h1, ⟨fun x => ⟨?_, by norm_num⟩, hsum⟩, fun hbad => ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · have hpt := (hbad.1 (fun _ => true)).2
    norm_num at hpt

private noncomputable def measSample2 : BitString 2 → ℝ := fun x => if x 0 then 1 else 1 / 2

example : IsSmoothDist (3 / 4 : ℝ) (fun x => measSample2 x / ∑ y, measSample2 y) := by
  refine isSmoothDist_div_sum (by norm_num) (fun x => ?_) ?_
  · dsimp only [measSample2]
    split_ifs <;> norm_num
  · have hsum : ∑ x : BitString 2, measSample2 x = 3 := by
      have hsplit := sum_filter_add_sum_filter_not (univ : Finset (BitString 2))
        (fun x => x 0 = true) measSample2
      have ht : ∑ x ∈ (univ : Finset (BitString 2)) with x 0 = true, measSample2 x = 2 := by
        calc ∑ x ∈ (univ : Finset (BitString 2)) with x 0 = true, measSample2 x
            = ∑ _x ∈ (univ : Finset (BitString 2)) with _x 0 = true, (1 : ℝ) :=
              sum_congr rfl fun x hx => by
                simp only [measSample2, mem_filter, mem_univ, true_and] at hx ⊢
                simp only [hx, ↓reduceIte]
          _ = (#{x : BitString 2 | x 0 = true} : ℝ) := by simp
          _ = 2 := by
            have hcard : #{x : BitString 2 | x 0 = true} = 2 := by decide
            exact_mod_cast hcard
      have hf : ∑ x ∈ (univ : Finset (BitString 2)) with ¬x 0 = true, measSample2 x = 1 := by
        calc ∑ x ∈ (univ : Finset (BitString 2)) with ¬x 0 = true, measSample2 x
            = ∑ _x ∈ (univ : Finset (BitString 2)) with ¬_x 0 = true, (1 / 2 : ℝ) :=
              sum_congr rfl fun x hx => by
                simp only [measSample2, mem_filter, mem_univ, true_and] at hx ⊢
                cases h0 : x 0 <;> simp_all
          _ = (#{x : BitString 2 | ¬x 0 = true} : ℝ) * (1 / 2) := by
              rw [sum_const, nsmul_eq_mul]
          _ = 1 := by
            have hcard : #{x : BitString 2 | ¬x 0 = true} = 2 := by decide
            rw [hcard]
            norm_num
      linarith
    rw [hsum]
    norm_num

/-! ### Logarithmic boosting round bound `O(log(1/δ) / ε²)` -/

private theorem two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  have h1 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
  linarith

private theorem log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  exact two_lt_exp_one

example : 1 ≤ bregmanRounds (1 / 16) (1 / 8) ∧
    bregmanRounds (1 / 16) (1 / 8) ≤ 514 ∧
    2 * Real.log (1 / (1 / 16)) ≤ (1 / 8 : ℝ) ^ 2 * bregmanRounds (1 / 16) (1 / 8) := by
  have h16 : (16 : ℝ) < Real.exp 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ two_lt_exp_one (by norm_num) (by norm_num)
      _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
  have hlog16 : Real.log 16 < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact h16
  have hbound :=
    bregmanRounds_le (δ' := 1 / 16) (ε := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
  have hround :=
    (two_mul_log_lt_sq_mul_bregmanRounds (δ' := 1 / 16) (ε := 1 / 8) (by norm_num)).le
  have hlt : (bregmanRounds (1 / 16) (1 / 8) : ℝ) ≤ 514 := by
    norm_num at hbound
    linarith
  exact ⟨one_le_bregmanRounds _ _, by exact_mod_cast hlt, hround⟩

/-! ### Non-uniform smooth oracle boosting on `BitString 1` -/

private def idBit0 : BooleanFunction 1 := fun x => x 0

private def constOracle1 : (BitString 1 → ℝ) → BooleanFunction 1 := fun _ => idBit0

private theorem complexity_idBit0 :
    complexity Boolean.interpretation (single idBit0) ≤ 0 := by
  refine complexity_le_iff.mpr ⟨Circuit.wiring Boolean.signature id, ?_, le_rfl⟩
  rw [Circuit.computes_single_iff]
  intro x
  rfl

example :
    1 / 2 < (#{x | strictMajority 33
      (fun l : Fin 33 => bregmanBoostPredictor idBit0 constOracle1 (1 / 2) (1 / 4) l.val x) =
        idBit0 x} : ℝ) / 2 ^ 1 ∧
    ∃ j ≤ 34, 3 / 4 < (#{x | threshold 33 j
      (fun l : Fin 33 => bregmanBoostPredictor idBit0 constOracle1 (1 / 2) (1 / 4) l.val x) =
        idBit0 x} : ℝ) / 2 ^ 1 := by
  have hT : 2 * Real.log (1 / (1 / 2)) < (1 / 4 : ℝ) ^ 2 * 33 := by
    have hlog := log_two_lt_one
    norm_num
    linarith
  have horacle : ∀ M : BitString 1 → ℝ, (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) →
      (1 / 2 : ℝ) * 2 ^ 1 ≤ ∑ x, M x →
      (1 / 2 + 1 / 4 : ℝ) * ∑ x, M x ≤ ∑ x with constOracle1 M x = idBit0 x, M x := by
    intro M hM _
    have hfilt : (Finset.univ.filter fun x : BitString 1 => constOracle1 M x = idBit0 x) =
        Finset.univ := by
      ext x
      simp [constOracle1]
    rw [hfilt]
    have hsum : 0 ≤ ∑ x, M x := Finset.sum_nonneg fun x _ => (hM x).1
    linarith
  have hsm := bregmanBoost_strictMajority_agree_gt idBit0 constOracle1
    (δ' := 1 / 2) (ε := 1 / 4) (T := 33)
    (by norm_num) (by norm_num) (by norm_num) hT horacle
  have hT2 : 2 * Real.log (1 / (2 * (1 / 4))) < (1 / 4 : ℝ) ^ 2 * 33 := by
    rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
    exact hT
  have horacle2 : ∀ M : BitString 1 → ℝ, (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) →
      2 * (1 / 4 : ℝ) * 2 ^ 1 ≤ ∑ x, M x →
      (1 / 2 + 1 / 4 : ℝ) * ∑ x, M x ≤ ∑ x with constOracle1 M x = idBit0 x, M x := by
    intro M hM hmass
    exact horacle M hM (by linarith)
  have hth := bregmanBoost_exists_threshold_agree_gt idBit0 constOracle1
    (δ := 1 / 4) (ε := 1 / 4) (T := 33)
    (by norm_num) (by norm_num) (by norm_num) hT2 horacle2
  rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at hth
  refine ⟨by linarith [hsm], hth⟩

/-- A weak learner whose output depends on the measure: the constant-`false` predictor whenever it
already has agreement `3 / 4` on `M`, and `idBit0` otherwise. -/
private noncomputable def adaptiveOracle1 : (BitString 1 → ℝ) → BooleanFunction 1 := fun M =>
  if (1 / 2 + 1 / 4 : ℝ) * ∑ x, M x ≤ ∑ x with false = idBit0 x, M x then fun _ => false
  else idBit0

private theorem adaptiveOracle1_spec (M : BitString 1 → ℝ) (hM : ∀ x, M x ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 + 1 / 4 : ℝ) * ∑ x, M x ≤ ∑ x with adaptiveOracle1 M x = idBit0 x, M x := by
  by_cases h : (1 / 2 + 1 / 4 : ℝ) * ∑ x, M x ≤ ∑ x with false = idBit0 x, M x
  · have hfun : adaptiveOracle1 M = fun _ => false := ite_eq_left h
    rw [hfun]
    exact h
  · have hfun : adaptiveOracle1 M = idBit0 := ite_eq_right h
    rw [hfun]
    have hfilt : (Finset.univ.filter fun x : BitString 1 => idBit0 x = idBit0 x) =
        Finset.univ := by
      ext x
      simp
    rw [hfilt]
    have hsum : 0 ≤ ∑ x, M x := Finset.sum_nonneg fun x _ => (hM x).1
    linarith

example :
    1 / 2 < (#{x | strictMajority 32
      (fun l : Fin 32 => bregmanBoostPredictor idBit0 adaptiveOracle1 (1 / 2) (1 / 4) l.val x) =
        idBit0 x} : ℝ) / 2 ^ 1 := by
  have hT : 2 * Real.log (1 / (1 / 2)) < (1 / 4 : ℝ) ^ 2 * 32 := by
    have hlog := log_two_lt_one
    norm_num
    linarith
  have horacle : ∀ M : BitString 1 → ℝ, (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) →
      (1 / 2 : ℝ) * 2 ^ 1 ≤ ∑ x, M x →
      (1 / 2 + 1 / 4 : ℝ) * ∑ x, M x ≤ ∑ x with adaptiveOracle1 M x = idBit0 x, M x :=
    fun M hM _ => adaptiveOracle1_spec M hM
  have hsm := bregmanBoost_strictMajority_agree_gt idBit0 adaptiveOracle1
    (δ' := 1 / 2) (ε := 1 / 4) (T := 32) (by norm_num) (by norm_num) (by norm_num) hT horacle
  linarith

example :
    (∃ t < 33, IsHardCoreMeasure idBit0 0 (1 / 2) (1 / 4)
      (bregmanBoostMeasure idBit0 constOracle1 (1 / 2) (1 / 4) t)) ∨
    let j := bregmanBoostBestThreshold idBit0
      (fun l : Fin 33 => bregmanBoostPredictor idBit0 constOracle1 (1 / 2) (1 / 4) l.val)
    let g : BooleanFunction 1 := fun x =>
      threshold 33 j fun l : Fin 33 =>
        bregmanBoostPredictor idBit0 constOracle1 (1 / 2) (1 / 4) l.val x
    j ≤ 34 ∧ complexity Boolean.interpretation (single g) ≤ 33 * 0 + (2 + 33 * (2 * 35)) ∧
      3 / 4 < (#{x | g x = idBit0 x} : ℝ) / 2 ^ 1 := by
  have hT : 2 * Real.log (1 / (2 * (1 / 4))) ≤ (1 / 4 : ℝ) ^ 2 * 33 := by
    have hlog := log_two_lt_one
    norm_num
    linarith
  have horacle : ∀ M : BitString 1 → ℝ, (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) →
      2 * (1 / 4 : ℝ) * 2 ^ 1 ≤ ∑ x, M x → ¬IsHardCoreMeasure idBit0 0 (2 * (1 / 4)) (1 / 4) M →
      complexity Boolean.interpretation (single (constOracle1 M)) ≤ 0 ∧
        (1 / 2 + 1 / 4 : ℝ) * ∑ x, M x < ∑ x with constOracle1 M x = idBit0 x, M x := by
    intro M _ hmass _
    have hpos : 0 < ∑ x, M x := lt_of_lt_of_le (by norm_num) hmass
    have hfilt : (Finset.univ.filter fun x : BitString 1 => constOracle1 M x = idBit0 x) =
        Finset.univ := by
      ext x
      simp [constOracle1]
    rw [hfilt]
    exact ⟨complexity_idBit0, by linarith⟩
  have hres := exists_isHardCoreMeasure_or_bregmanBoost idBit0 constOracle1
    (s := 0) (T := 33) (δ := 1 / 4) (ε := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by decide) hT horacle
  rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at hres
  exact hres

/-! ### Genuine amplification on `BitString 2` from imperfect weak hypotheses

The target is `andBit2 x = x 0 && x 1`. Each candidate weak hypothesis (constant `false`, `x 0`,
`x 1`) disagrees with it on exactly one input, and no two candidates share that input, so none is
correct everywhere. `bestOfThree` returns a candidate with agreement at least `2 / 3` of the
current measure, which always exists. Boosting with `δ' = 1 / 4` forces agreement on more than
`3` of the `4` inputs, so the strict majority vote over the reweighted rounds is exactly
`andBit2`, which no single round can achieve. -/

private def andBit2 : BooleanFunction 2 := fun x => x 0 && x 1

/-- No candidate weak hypothesis computes `andBit2` on every input. -/
example : (∃ x, false ≠ andBit2 x) ∧ (∃ x, x 0 ≠ andBit2 x) ∧ (∃ x, x 1 ≠ andBit2 x) := by
  decide

/-- A weak learner choosing the first of constant `false`, `x 0`, `x 1` whose agreement with
`andBit2` is at least `2 / 3` of the measure `M`. -/
private noncomputable def bestOfThree : (BitString 2 → ℝ) → BooleanFunction 2 := fun M =>
  if (2 / 3 : ℝ) * ∑ x, M x ≤ ∑ x with false = andBit2 x, M x then fun _ => false
  else if (2 / 3 : ℝ) * ∑ x, M x ≤ ∑ x with x 0 = andBit2 x, M x then fun x => x 0
  else fun x => x 1

private theorem sum_agree_andBit2 (h : BooleanFunction 2) (b : BitString 2)
    (hb : ∀ x, h x ≠ andBit2 x ↔ x = b) (M : BitString 2 → ℝ) :
    ∑ x with h x = andBit2 x, M x = ∑ x, M x - M b := by
  have hfilt : (univ.filter fun x : BitString 2 => ¬h x = andBit2 x) = {b} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton, hb]
  have hsplit := sum_filter_add_sum_filter_not univ (fun x : BitString 2 => h x = andBit2 x) M
  rw [hfilt, sum_singleton] at hsplit
  linarith

private theorem bestOfThree_spec (M : BitString 2 → ℝ) (hM : ∀ x, M x ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 + 1 / 6 : ℝ) * ∑ x, M x ≤ ∑ x with bestOfThree M x = andBit2 x, M x := by
  have a0 : ∑ x with false = andBit2 x, M x = ∑ x, M x - M ![true, true] :=
    sum_agree_andBit2 (fun _ => false) _ (by decide) M
  have a1 : ∑ x with x 0 = andBit2 x, M x = ∑ x, M x - M ![true, false] :=
    sum_agree_andBit2 (fun x => x 0) _ (by decide) M
  have a2 : ∑ x with x 1 = andBit2 x, M x = ∑ x, M x - M ![false, true] :=
    sum_agree_andBit2 (fun x => x 1) _ (by decide) M
  have htri : M ![true, true] + M ![true, false] + M ![false, true] ≤ ∑ x, M x := by
    have hsub := sum_le_sum_of_subset_of_nonneg
      (subset_univ ({![true, true], ![true, false], ![false, true]} : Finset (BitString 2)))
      (fun x _ _ => (hM x).1) (f := M)
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton] at hsub
    linarith
  unfold bestOfThree
  split_ifs with h0 h1
  · change (1 / 2 + 1 / 6 : ℝ) * ∑ x, M x ≤ ∑ x with false = andBit2 x, M x
    linarith
  · change (1 / 2 + 1 / 6 : ℝ) * ∑ x, M x ≤ ∑ x with x 0 = andBit2 x, M x
    linarith
  · change (1 / 2 + 1 / 6 : ℝ) * ∑ x, M x ≤ ∑ x with x 1 = andBit2 x, M x
    rw [not_le] at h0 h1
    linarith

/-- Boosting `bestOfThree` amplifies weak hypotheses that are each wrong on one input into a
strict majority vote computing `andBit2` exactly. -/
example : ∀ x : BitString 2,
    strictMajority 144
      (fun l : Fin 144 => bregmanBoostPredictor andBit2 bestOfThree (1 / 4) (1 / 6) l.val x) =
      andBit2 x := by
  have hT : 2 * Real.log (1 / (1 / 4)) < (1 / 6 : ℝ) ^ 2 * 144 := by
    have h4 : Real.log (1 / (1 / 4)) = 2 * Real.log 2 := by
      rw [show (1 : ℝ) / (1 / 4) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [h4]
    have hlog := log_two_lt_one
    norm_num
    linarith
  have hsm := bregmanBoost_strictMajority_agree_gt andBit2 bestOfThree
    (δ' := 1 / 4) (ε := 1 / 6) (T := 144) (by norm_num) (by norm_num) (by norm_num) hT
    (fun M hM _ => bestOfThree_spec M hM)
  set c := #{x | strictMajority 144
      (fun l : Fin 144 => bregmanBoostPredictor andBit2 bestOfThree (1 / 4) (1 / 6) l.val x) =
      andBit2 x} with hc
  have huniv : (univ : Finset (BitString 2)).card = 4 := by decide
  have hle : c ≤ 4 := huniv ▸ card_filter_le _ _
  have hgt : 3 < c := by
    rw [lt_div_iff₀ (by norm_num)] at hsm
    norm_num at hsm
    exact_mod_cast hsm
  have hall : c = (univ : Finset (BitString 2)).card := by omega
  intro x
  exact card_filter_eq_iff.mp hall x (mem_univ x)

/-! ### Optimal-density `IsHardCoreMeasure`, `IsHardCoreSet`, and sharper `xorPower` -/

private theorem log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  have hexp_ge : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    norm_num at hs
    exact hs
  have hpow : (2 : ℝ) ^ 4 < Real.exp 3 := by
    calc (2 : ℝ) ^ 4 < (8 / 3 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) hexp_ge 3
      _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
  have hlog : 4 * Real.log 2 < 3 := by
    rw [show (4 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 4) by rw [Real.log_pow]; norm_num,
      Real.log_lt_iff_lt_exp (by positivity)]
    exact hpow
  linarith

/-- Non-vacuous hard-core measure witness: `ε = 1 / 4 < 1 / 2` gives `1 / 2 + ε = 3 / 4 < 1`
against size-`1` circuits (cannot hold for any constant function). -/
theorem witness_hardCoreMeasure :
    ∃ M, IsHardCoreMeasure (subcubeParityWitness 1 1274 1) 1 (1 / 2) (1 / 4) M := by
  have hT : 2 * Real.log (1 / (2 * (1 / 4))) ≤ (1 / 4 : ℝ) ^ 2 * 24 := by
    have hlog := log_two_lt_three_fourths
    norm_num
    linarith
  have hM := exists_isHardCoreMeasure_two_mul
    (f := subcubeParityWitness 1 1274 1) (s := 1) (T := 24) (δ := 1 / 4) (ε := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by decide) hT fun g hg =>
      (card_eq_subcubeParityWitness_le 1 1274 1 (by decide) (hg.trans (by decide))).trans_eq
        (by norm_num)
  rwa [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at hM

/-- Non-vacuous hard-core set witness: `ε = 1 / 4`, `γ = 1 / 16` give `ε + 2 * γ = 3 / 8 < 1 / 2`,
so `1 / 2 + 3 / 8 = 7 / 8 < 1` against size-`1` circuits (ruling out constant functions). -/
theorem witness_hardCoreSet :
    ∃ H, IsHardCoreSet (subcubeParityWitness 1 1274 1) 1 (1 / 2) (3 / 8) H := by
  have hTset : 2 * Real.log (1 / (2 * (1 / 4 : ℝ))) ≤ (1 / 4 : ℝ) ^ 2 * 24 := by
    have hlog := log_two_lt_three_fourths
    norm_num
    linarith
  have hcount : ((Boolean.computableFunctions (1 + (2 * 1274 + 2)) 1).ncard + 1 : ℝ) *
      Real.exp (-2 * (1 / 16 * (2 * (1 / 4)) * (1 - 2 * (1 / 4))) ^ 2 *
        2 ^ (1 + (2 * 1274 + 2))) < 1 := by
    have hclog : Nat.clog 2 (1 + (2 * 1274 + 2) + 1 + 1) ≤ 12 :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr (by decide)
    have hlogbd : computableFunctionsLogBound (1 + (2 * 1274 + 2)) 1 ≤ 54 := by
      dsimp only [computableFunctionsLogBound]
      omega
    have hc : (Boolean.computableFunctions (1 + (2 * 1274 + 2)) 1).ncard ≤ 2 ^ 54 :=
      (card_computableFunctions_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hlogbd)
    have hcR :
        ((Boolean.computableFunctions (1 + (2 * 1274 + 2)) 1).ncard + 1 : ℝ) < (2 : ℝ) ^ 55 := by
      have h1 :
          ((Boolean.computableFunctions (1 + (2 * 1274 + 2)) 1).ncard : ℝ) ≤ (2 : ℝ) ^ 54 := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hc
      have h2 : (1 : ℝ) < (2 : ℝ) ^ 54 := one_lt_pow₀ (by norm_num) (by decide)
      calc ((Boolean.computableFunctions (1 + (2 * 1274 + 2)) 1).ncard + 1 : ℝ)
          ≤ (2 : ℝ) ^ 54 + 1 := add_le_add_left h1 1
        _ < (2 : ℝ) ^ 54 + (2 : ℝ) ^ 54 := add_lt_add_right h2 ((2 : ℝ) ^ 54)
        _ = (2 : ℝ) ^ 55 := by rw [← two_mul, mul_comm, ← pow_succ]
    have hexp_ge : (2 : ℝ) ^ 55 ≤ Real.exp ((2 : ℝ) ^ 2540) := by
      have h64 : (64 : ℝ) ≤ (2 : ℝ) ^ 2540 := by
        rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num]
        exact pow_le_pow_right₀ (by norm_num) (by decide)
      calc (2 : ℝ) ^ 55 ≤ (2 : ℝ) ^ 64 := pow_le_pow_right₀ (by norm_num) (by decide)
        _ ≤ (Real.exp 1) ^ 64 := pow_le_pow_left₀ (by norm_num) two_lt_exp_one.le 64
        _ = Real.exp 64 := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ Real.exp ((2 : ℝ) ^ 2540) := Real.exp_le_exp.mpr h64
    have hexp_eq :
        -2 * (1 / 16 * (2 * (1 / 4)) * (1 - 2 * (1 / 4))) ^ 2 *
          (2 : ℝ) ^ (1 + (2 * 1274 + 2)) = -(2 ^ 2540 : ℝ) := by
      rw [show (1 + (2 * 1274 + 2) : ℕ) = 11 + 2540 by decide, pow_add]
      generalize (2 : ℝ) ^ 2540 = X
      ring
    rw [hexp_eq, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact lt_of_lt_of_le hcR hexp_ge
  have hS := exists_isHardCoreSet_two_mul
    (f := subcubeParityWitness 1 1274 1) (s := 1) (T := 24) (δ := 1 / 4) (ε := 1 / 4) (γ := 1 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hTset (fun g hg =>
      (card_eq_subcubeParityWitness_le 1 1274 1 (by decide) (hg.trans (by decide))).trans_eq
        (by norm_num)) hcount
  rwa [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
    show (1 / 4 : ℝ) + 2 * (1 / 16) = 3 / 8 by norm_num] at hS

/-- Non-vacuous XOR average-case hardness witness: `s = 3` gives agreement bound
`1 / 2 + 1 / 3 = 5 / 6 < 1` against size-`3` circuits. -/
theorem witness_xorAverageCaseHard :
    IsAverageCaseHard (xorPower (subcubeParityWitness 1 1394 1) 4) 3 := by
  have hT : 2 * Real.log (1 / (2 * (1 / 4))) ≤ (1 / 4 : ℝ) ^ 2 * 24 := by
    have hlog := log_two_lt_three_fourths
    norm_num
    linarith
  refine isAverageCaseHard_xorPower_two_mul
    (f := subcubeParityWitness 1 1394 1) (s := 3) (T := 24) (δ := 1 / 4) (ε := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) hT ?_ (k := 4)
    (by norm_num)
  intro g hg
  have hg' : complexity Boolean.interpretation (single g) ≤ 1394 := hg.trans (by decide)
  have hle := card_eq_subcubeParityWitness_le 1 1394 1 (by decide) hg'
  exact hle.trans_eq (by norm_num)

/-! ### Information-theoretic tightness of density `2 δ` (`subcubeParityWitness`) -/

example :
    (∀ g : BooleanFunction (2 + (2 * 0 + 2)),
      complexity Boolean.interpretation (single g) ≤ 0 →
      (#{x | g x = subcubeParityWitness 2 0 1 x} : ℝ) / 2 ^ (2 + (2 * 0 + 2)) ≤ 1 - 1 / 8) ∧
    ∀ (s : ℕ), 1 ≤ s →
      ∀ M : BitString (2 + (2 * 0 + 2)) → ℝ,
        ¬IsHardCoreMeasure (subcubeParityWitness 2 0 1) s (1 / 3) (1 / 10) M := by
  refine ⟨fun g hg => ?_, fun s hs M => ?_⟩
  · have hle := card_eq_subcubeParityWitness_le 2 0 1 (by decide) hg
    exact hle.trans_eq (by norm_num)
  · exact not_isHardCoreMeasure_subcubeParityWitness 2 0 1 (by decide) hs
      (by norm_num) (by norm_num) M

example : bregmanProject (-1 : ℝ) (fun _ : BitString 1 => (0 : ℝ)) = fun _ => 1 / 2 := by
  simpa using bregmanProject_of_not (n := 1) (δ' := -1) (w := fun _ => 0) (by norm_num)

end CslibFrontierTests.Computability.Circuit.Boolean.HardCore.Holenstein
