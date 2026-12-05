/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay.LiuPass
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.ToReal

/-!
# Concrete Liu–Pass OWF/Kolmogorov bounds and exact boundary attacks

This module lifts the Liu–Pass equivalence between one-way functions and average-case hardness of
time-bounded Kolmogorov complexity (`CslibFrontier.Crypto.Computational.OneWay.LiuPass` and
`LiuPassConverse`, [LiuPass2020]) to the resource-indexed concrete security calculus
(`Cslib.Crypto.Game.SuccWithin`) and establishes exact `= 1` attacks matching the concrete
boundaries:

* `Cslib.Crypto.kolmogorovExactGame`, `Cslib.Crypto.kolmogorovOneSidedGame`,
  `Cslib.Crypto.kolmogorovApproxGame`: concrete `Game` formulations of exact and `g`-approximate
  average-case `K^t` prediction.
* `Cslib.Crypto.liuPassInverterHeuristic` and
  `Cslib.Crypto.liuPassCore_familyInversion_succWithin`: concrete `Game.SuccWithin` reduction from
  `OneWayReindex.familyInversionGame inputSchedule (liuPassCore t)` to `kolmogorovExactGame t`
  with exact density factor `2 ^ (lenWidth n + Kolmogorov.copyOverhead)`, plus asymptotic recovery
  `Cslib.Crypto.weakOneWay_reindex_liuPassCore_of_concrete`.
* `Cslib.Crypto.kolmogorovOneSided_succWithin_of_generator`: concrete `Game.SuccWithin`
  upper bound on `kolmogorovOneSidedGame` from an entropy-preserving generator distinguishing bound
  (quantifying Claims 1 and 2 of [LiuPass2020], Theorem 5.2), plus asymptotic recovery
  `Cslib.Crypto.mildlyHardOnAverage_of_concrete_oneSided`.
* `Cslib.Crypto.not_kolmogorovApprox_largeWindow_succWithin`,
  `Cslib.Crypto.not_inversion_constEmpty_succWithin`,
  `Cslib.Crypto.not_familyInversion_trivialTargetCore_succWithin`, and
  `Cslib.Crypto.not_kolmogorovPoint_constAllFalse_succWithin`: exact `= 1` boundary breaks over
  arbitrary `{Within}` predicates.

## References

* [Y. Liu and R. Pass, *On One-Way Functions and Kolmogorov Complexity*][LiuPass2020],
  full version `arXiv:2009.11514v1` (Sections 3, 4, and 5).
-/

@[expose] public section

namespace Cslib.Crypto

open Cslib.Complexity Probability Probability.PMF BitString Kolmogorov Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete `K^t` prediction and approximation games -/

/-- Concrete exact `timeBoundedNat t` prediction game over `x ← {0, 1}^n`. -/
noncomputable def kolmogorovExactGame (t : ℕ → ℕ) (H : List Bool → ProbComp ℕ) (n : ℕ) :
    Game := do
  let x ← BitString.uniformList n
  let v ← ProbComp.eval (H x)
  return decide (v = timeBoundedNat t x)

/-- Concrete one-sided `g`-approximation game `timeBoundedNat t x - g n ≤ v ≤ timeBoundedNat t x`
over `x ← {0, 1}^n`. -/
noncomputable def kolmogorovOneSidedGame (t g : ℕ → ℕ) (H : List Bool → ProbComp ℕ) (n : ℕ) :
    Game := do
  let x ← BitString.uniformList n
  let v ← ProbComp.eval (H x)
  return decide (timeBoundedNat t x - g n ≤ v ∧ v ≤ timeBoundedNat t x)

/-- Concrete symmetric `g`-approximation game `Nat.dist v (timeBoundedNat t x) ≤ g n` over
`x ← {0, 1}^n`. -/
noncomputable def kolmogorovApproxGame (t g : ℕ → ℕ) (H : List Bool → ProbComp ℕ) (n : ℕ) :
    Game := do
  let x ← BitString.uniformList n
  let v ← ProbComp.eval (H x)
  return decide (Nat.dist v (timeBoundedNat t x) ≤ g n)

private theorem map_decide_true_mono {α : Type*} (d : PMF α) (f g : α → Bool)
    (himpl : ∀ v, f v = true → g v = true) :
    (d.map f) true ≤ (d.map g) true := by
  simp only [PMF.map_apply]
  refine tsum_le_tsum fun v => ?_
  by_cases hf : f v = true
  · simp [hf, himpl v hf]
  · simp [hf]

/-- Every exact hit lies in the one-sided `g`-approximation window. -/
theorem kolmogorovExact_succ_le_oneSided (t g : ℕ → ℕ) (H : List Bool → ProbComp ℕ) (n : ℕ) :
    Game.succProbability (kolmogorovExactGame t H n) ≤
      Game.succProbability (kolmogorovOneSidedGame t g H n) := by
  apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
  simp only [kolmogorovExactGame, kolmogorovOneSidedGame, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ true fun x _ =>
    map_decide_true_mono _ _ _ fun v hv => by
      simp only [decide_eq_true_eq] at hv ⊢
      omega

/-- One-sided underestimation accuracy is bounded above by symmetric `g`-approximation accuracy. -/
theorem kolmogorovOneSided_succ_le_approx (t g : ℕ → ℕ) (H : List Bool → ProbComp ℕ) (n : ℕ) :
    Game.succProbability (kolmogorovOneSidedGame t g H n) ≤
      Game.succProbability (kolmogorovApproxGame t g H n) := by
  apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
  simp only [kolmogorovOneSidedGame, kolmogorovApproxGame, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ true fun x _ =>
    map_decide_true_mono _ _ _ fun v hv => by
      unfold Nat.dist
      simp only [decide_eq_true_eq] at hv ⊢
      omega

/-! ### Concrete Liu–Pass Theorem 4.1 (`K^t` -> `liuPassCore` OWF inversion) -/

open LiuPassConverse

/-- Concrete seeded Liu–Pass `K^t` heuristic induced by an `evalA`-realized inverter with
coin schedule `coins`: tries `maxComplexity n - k` on `targetImage _ y` and returns the smallest
length `i` whose candidate inverts `liuPassCore t n`. -/
noncomputable def liuPassInverterHeuristic (t coins : ℕ → ℕ)
    (evalA : ℕ → List Bool → List Bool → List Bool) (y : List Bool) : ProbComp ℕ :=
  let n := y.length
  (fun c =>
    maxComplexity n - Nat.findGreatest (fun k =>
      liuPassCore t n ((evalA n (targetImage (maxComplexity n - k) y) c).take
        (inputSchedule n)) == targetImage (maxComplexity n - k) y) (maxComplexity n)) <$>
    BitString.sampleList (coins n)

private noncomputable def plantedPreimage (t : ℕ → ℕ) (ht : ∀ n, n + 1 ≤ t n) (n : ℕ)
    (y : BitString n) : BitString (inputSchedule n) :=
  let h := exists_liuPassCore_eq_targetImage_timeBoundedNat ht (List.length_ofFn (f := y))
  BitString.ofList (inputSchedule n) (Classical.choose h)

private theorem liuPassCore_plantedPreimage {t : ℕ → ℕ} (ht : ∀ n, n + 1 ≤ t n) {n : ℕ}
    (y : BitString n) :
    liuPassCore t n (List.ofFn (plantedPreimage t ht n y)) =
      targetImage (timeBoundedNat t (List.ofFn y)) (List.ofFn y) := by
  have hspec := Classical.choose_spec
    (exists_liuPassCore_eq_targetImage_timeBoundedNat ht (List.length_ofFn (f := y)))
  dsimp only [plantedPreimage]
  rw [BitString.ofFn_ofList hspec.1]
  exact hspec.2

private theorem plantedPreimage_injective {t : ℕ → ℕ} (ht : ∀ n, n + 1 ≤ t n) (n : ℕ) :
    Function.Injective (plantedPreimage t ht n) := by
  intro y₁ y₂ h
  have hcore := congrArg (fun x => liuPassCore t n (List.ofFn x)) h
  rw [liuPassCore_plantedPreimage ht y₁, liuPassCore_plantedPreimage ht y₂,
    targetImage_inj] at hcore
  exact List.ofFn_inj.mp hcore.2

private theorem liuPassInverterHeuristic_eq_of_try {t : ℕ → ℕ} {n : ℕ}
    {evalA : ℕ → List Bool → List Bool → List Bool} {y c : List Bool}
    (hy : y.length = n) (ht : n + 1 ≤ t n)
    (hinv : liuPassCore t n ((evalA n (targetImage (timeBoundedNat t y) y) c).take
      (inputSchedule n)) = targetImage (timeBoundedNat t y) y) :
    maxComplexity n - Nat.findGreatest (fun k =>
      liuPassCore t n ((evalA n (targetImage (maxComplexity n - k) y) c).take
        (inputSchedule n)) == targetImage (maxComplexity n - k) y) (maxComplexity n) =
      timeBoundedNat t y := by
  have hty : y.length + 1 ≤ t y.length := hy ▸ ht
  have hi_le : timeBoundedNat t y ≤ maxComplexity n :=
    (timeBoundedNat_le_length_add hty).trans (by rw [hy]; rfl)
  set k₀ := maxComplexity n - timeBoundedNat t y
  let P : ℕ → Prop := fun k => (liuPassCore t n ((evalA n (targetImage (maxComplexity n - k) y)
    c).take (inputSchedule n)) == targetImage (maxComplexity n - k) y) = true
  have hk₀_le : k₀ ≤ maxComplexity n := Nat.sub_le _ _
  have hsub : maxComplexity n - k₀ = timeBoundedNat t y := Nat.sub_sub_self hi_le
  have hk₀_try : P k₀ := by dsimp [P]; rw [hsub, beq_iff_eq]; exact hinv
  have hspec : P (Nat.findGreatest P (maxComplexity n)) :=
    Nat.findGreatest_spec hk₀_le hk₀_try
  have hle_tb := timeBoundedNat_le_of_liuPassCore_eq_targetImage hy ht (beq_iff_eq.mp hspec)
  have hk₀_le_best : k₀ ≤ Nat.findGreatest P (maxComplexity n) :=
    Nat.le_findGreatest hk₀_le hk₀_try
  have hbest_le : Nat.findGreatest P (maxComplexity n) ≤ maxComplexity n :=
    Nat.findGreatest_le (maxComplexity n)
  change maxComplexity n - Nat.findGreatest P (maxComplexity n) = timeBoundedNat t y
  omega

private noncomputable def kolmogorovFailAt (t coins : ℕ → ℕ)
    (evalA : ℕ → List Bool → List Bool → List Bool) (n : ℕ) (y : List Bool) : ENNReal :=
  ((BitString.uniformList (coins n)).map fun c => decide (maxComplexity n -
    Nat.findGreatest (fun k => liuPassCore t n ((evalA n (targetImage (maxComplexity n - k) y)
      c).take (inputSchedule n)) == targetImage (maxComplexity n - k) y)
      (maxComplexity n) = timeBoundedNat t y)) false

private noncomputable def familyInversionFailAt (t : ℕ → ℕ) (A : Inverter) (n : ℕ)
    (x : List Bool) : ENNReal :=
  ((ProbComp.eval (A n (liuPassCore t n x))).map fun cand =>
    liuPassCore t n (cand.take (inputSchedule n)) == liuPassCore t n x) false

private theorem kolmogorovExactGame_false_eq_sum (t coins : ℕ → ℕ)
    (evalA : ℕ → List Bool → List Bool → List Bool) (n : ℕ) :
    kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n false =
      ∑ y : BitString n, (2 ^ n : ENNReal)⁻¹ * kolmogorovFailAt t coins evalA n (List.ofFn y) := by
  rw [kolmogorovExactGame, BitString.uniformList, PMF.monad_bind_eq_bind]
  dsimp only [PMF.map]
  rw [PMF.bind_bind]
  simp only [PMF.pure_bind, Function.comp_def]
  rw [PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  simp only [kolmogorovFailAt, liuPassInverterHeuristic, ProbComp.eval_map,
    BitString.eval_sampleList, List.length_ofFn, PMF.monad_bind_eq_bind, PMF.map, PMF.bind_bind,
    PMF.pure_bind, Function.comp_def]
  rfl

private theorem familyInversionGame_false_eq_sum (t : ℕ → ℕ) (A : Inverter) (n : ℕ) :
    (ProbComp.eval (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t) A n)) false =
      ∑ x : BitString (inputSchedule n),
        (2 ^ inputSchedule n : ENNReal)⁻¹ * familyInversionFailAt t A n (List.ofFn x) := by
  simp only [OneWayReindex.familyInversionGame, BitString.uniformList, pmf_norm,
    ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, PMF.bind_apply,
    tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Function.comp_def, familyInversionFailAt,
    PMF.map]

private theorem kolmogorovFailAt_le_familyInversionFailAt {t coins : ℕ → ℕ}
    (ht : ∀ n, n + 1 ≤ t n) {A : Inverter}
    {evalA : ℕ → List Bool → List Bool → List Bool} {n : ℕ}
    (hlaw : ∀ w, ProbComp.eval (A n w) = (BitString.uniformList (coins n)).map (evalA n w))
    (y : BitString n) :
    kolmogorovFailAt t coins evalA n (List.ofFn y) ≤
      familyInversionFailAt t A n (List.ofFn (plantedPreimage t ht n y)) := by
  simp only [familyInversionFailAt, kolmogorovFailAt, liuPassCore_plantedPreimage ht y, hlaw,
    PMF.map_comp, PMF.map_apply, Function.comp_def]
  refine tsum_le_tsum fun c => ?_
  by_cases hA : (liuPassCore t n ((evalA n (targetImage (timeBoundedNat t (List.ofFn y))
      (List.ofFn y)) c).take (inputSchedule n)) ==
      targetImage (timeBoundedNat t (List.ofFn y)) (List.ofFn y)) = true
  · have hH := liuPassInverterHeuristic_eq_of_try List.length_ofFn (ht n) (beq_iff_eq.mp hA)
    simp only [hA, hH, decide_true, Bool.false_eq_true, ↓reduceIte, le_rfl]
  · have hAf : (liuPassCore t n ((evalA n (targetImage (timeBoundedNat t (List.ofFn y))
        (List.ofFn y)) c).take (inputSchedule n)) ==
        targetImage (timeBoundedNat t (List.ofFn y)) (List.ofFn y)) = false :=
      Bool.eq_false_iff.mpr hA
    simp only [hAf, ↓reduceIte]
    split_ifs <;> simp

private theorem fail_kolmogorov_mul_le_fail_familyInversion {t coins : ℕ → ℕ}
    (ht : ∀ n, n + 1 ≤ t n) {A : Inverter}
    {evalA : ℕ → List Bool → List Bool → List Bool} {n : ℕ}
    (hlaw : ∀ w, ProbComp.eval (A n w) = (BitString.uniformList (coins n)).map (evalA n w)) :
    (2 ^ (lenWidth n + copyOverhead) : ENNReal)⁻¹ *
        (kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n false) ≤
      (ProbComp.eval (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t) A n))
        false := by
  have hpow : (2 ^ (lenWidth n + copyOverhead) : ENNReal)⁻¹ * (2 ^ n : ENNReal)⁻¹ =
      (2 ^ inputSchedule n : ENNReal)⁻¹ := by
    have hsched : inputSchedule n = (lenWidth n + copyOverhead) + n := by
      dsimp [inputSchedule, maxComplexity]; omega
    rw [hsched, pow_add (2 : ENNReal) (lenWidth n + copyOverhead),
      ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
      pow_add (2 : ENNReal) (lenWidth n),
      ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
  rw [kolmogorovExactGame_false_eq_sum, familyInversionGame_false_eq_sum, Finset.mul_sum]
  calc ∑ y : BitString n, (2 ^ (lenWidth n + copyOverhead) : ENNReal)⁻¹ *
          ((2 ^ n : ENNReal)⁻¹ * kolmogorovFailAt t coins evalA n (List.ofFn y))
      ≤ ∑ y : BitString n, (2 ^ inputSchedule n : ENNReal)⁻¹ *
          familyInversionFailAt t A n (List.ofFn (plantedPreimage t ht n y)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← mul_assoc, hpow]
        exact mul_le_mul_of_nonneg_left
          (kolmogorovFailAt_le_familyInversionFailAt ht hlaw y) zero_le
    _ = ∑ x ∈ Finset.univ.image (plantedPreimage t ht n),
          (2 ^ inputSchedule n : ENNReal)⁻¹ * familyInversionFailAt t A n (List.ofFn x) :=
        (Finset.sum_image (f := fun x =>
          (2 ^ inputSchedule n : ENNReal)⁻¹ * familyInversionFailAt t A n (List.ofFn x))
          fun _ _ _ _ h => plantedPreimage_injective ht n h).symm
    _ ≤ ∑ x : BitString (inputSchedule n),
          (2 ^ inputSchedule n : ENNReal)⁻¹ * familyInversionFailAt t A n (List.ofFn x) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le

/-- **Pointwise concrete Theorem 4.1 inequality:** if inverter `A` is realized at parameter `n` by
seeded evaluator `evalA` with `coins n` random bits, then its inversion probability in
`familyInversionGame inputSchedule (liuPassCore t)` is bounded by
`1 - (1 - heurSucc) / 2 ^ (lenWidth n + copyOverhead)`. -/
theorem succProbability_liuPassCore_familyInversion_le {t coins : ℕ → ℕ}
    (ht : ∀ n, n + 1 ≤ t n) {A : Inverter}
    {evalA : ℕ → List Bool → List Bool → List Bool} {n : ℕ}
    (hlaw : ∀ w, ProbComp.eval (A n w) = (BitString.uniformList (coins n)).map (evalA n w)) :
    (Game.succProbability (ProbComp.eval
        (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t) A n)) : ℝ) ≤
      1 - (1 - (Game.succProbability
        (kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n) : ℝ)) /
        (2 : ℝ) ^ (lenWidth n + copyOverhead) := by
  have hreal := fail_kolmogorov_mul_le_fail_familyInversion ht hlaw
  have hne_top2 := PMF.apply_ne_top
    (ProbComp.eval (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t) A n)) false
  have hle := ENNReal.toReal_mono hne_top2 hreal
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hle
  have hsumA := congrArg NNReal.toReal (Game.succProbability_add_failProbability
    (ProbComp.eval (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t) A n)))
  have hsumH := congrArg NNReal.toReal (Game.succProbability_add_failProbability
    (kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n))
  simp only [NNReal.coe_add, NNReal.coe_one, Game.coe_succProbability, Game.coe_failProbability]
    at hsumA hsumH ⊢
  have hdiv : ((2 : ℝ) ^ (lenWidth n + copyOverhead))⁻¹ *
      ((kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n) false).toReal =
      (1 - ((kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n) true).toReal) /
        (2 : ℝ) ^ (lenWidth n + copyOverhead) := by
    have hsum1 :
        ((kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n) false).toReal =
        1 - ((kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n) true).toReal := by
      linarith
    rw [hsum1]
    ring
  linarith

/-- **Concrete Liu–Pass Theorem 4.1 (`Game.SuccWithin`):** over arbitrary `(WithinInv, WithinK)`
and resource map `mapRes`, if every `WithinInv`-admissible inverter `A` has a seeded evaluator
whose induced `liuPassInverterHeuristic` satisfies `WithinK n (mapRes n r)`, and `K^t` is
concretely hard against `WithinK` with failure rate `≥ δ n s`, then `liuPassCore t` satisfies the
concrete weak one-way bound `1 - δ n (mapRes n r) / 2 ^ (lenWidth n + copyOverhead)`. -/
theorem liuPassCore_familyInversion_succWithin {InvRes KRes : Type*} {t : ℕ → ℕ}
    (ht : ∀ n, n + 1 ≤ t n)
    {WithinInv : ℕ → InvRes → Inverter → Prop}
    {WithinK : ℕ → KRes → (List Bool → ProbComp ℕ) → Prop}
    {δ : ℕ → KRes → ℝ≥0} (mapRes : ℕ → InvRes → KRes)
    (hK : Game.SuccWithin (kolmogorovExactGame t) WithinK (fun n s => 1 - δ n s))
    (hδ : ∀ n r, δ n (mapRes n r) ≤ 1)
    (hwithin : ∀ n r A, WithinInv n r A →
      ∃ coins evalA,
        (∀ w, ProbComp.eval (A n w) =
          (BitString.uniformList (coins n)).map (evalA n w)) ∧
        WithinK n (mapRes n r) (liuPassInverterHeuristic t coins evalA)) :
    Game.SuccWithin
      (fun A n =>
        ProbComp.eval (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t) A n))
      WithinInv (fun n r => 1 - δ n (mapRes n r) / 2 ^ (lenWidth n + copyOverhead)) := by
  intro n r A hw
  obtain ⟨coins, evalA, hlaw, hwk⟩ := hwithin n r A hw
  have hk := NNReal.coe_le_coe.mpr (hK n (mapRes n r) _ hwk)
  rw [NNReal.coe_sub (hδ n r), NNReal.coe_one] at hk
  have hle := succProbability_liuPassCore_familyInversion_le ht hlaw
  have hstep : (δ n (mapRes n r) : ℝ) / (2 : ℝ) ^ (lenWidth n + copyOverhead) ≤
      (1 - (Game.succProbability
        (kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n) : ℝ)) /
        (2 : ℝ) ^ (lenWidth n + copyOverhead) := by
    gcongr
    linarith [hk]
  have hsub : (Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t) A n)) : ℝ) ≤
      1 - (δ n (mapRes n r) : ℝ) / (2 : ℝ) ^ (lenWidth n + copyOverhead) := by linarith
  rw [← NNReal.coe_le_coe]
  refine hsub.trans ?_
  rw [NNReal.coe_sub_def]
  simp only [NNReal.coe_one, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat]
  exact le_max_left _ _

/-- **Concrete-to-asymptotic recovery of Theorem 4.1 (`WeakOneWay`):** if `kolmogorovExactGame t`
is concretely `SuccWithin`-hard with failure rate `≥ 1 / p(n)` against `IsPPTOn encBits encNat`
heuristics, then `OneWayReindex.reindex inputSchedule (liuPassCore t)` is `WeakOneWay`. -/
theorem weakOneWay_reindex_liuPassCore_of_concrete {KRes : Type*} {t : ℕ → ℕ}
    (ht_comp : ComputableInPolyTime t encUnary encUnary) (ht : ∀ n, n + 1 ≤ t n)
    {WithinK : ℕ → KRes → (List Bool → ProbComp ℕ) → Prop}
    {p : Polynomial ℕ} (hp_pos : ∀ n, 0 < p.eval n)
    (hK : Game.SuccWithin (kolmogorovExactGame t) WithinK
      (fun n _ => 1 - 1 / ((Polynomial.eval n p : ℕ) : ℝ≥0)))
    (hsched : ∀ H : List Bool → ProbComp ℕ, IsPPTOn encBits encNat H →
      ∃ r : ℕ → KRes, ∀ᶠ n in Filter.atTop, WithinK n (r n) H) :
    WeakOneWay (OneWayReindex.reindex inputSchedule (liuPassCore t)) := by
  have hK_asymp : MildlyHardOnAverage (timeBoundedNat t) := by
    refine ⟨p, hp_pos, fun H hH => ?_⟩
    obtain ⟨r, hr⟩ := hsched H hH
    filter_upwards [hr] with n hw
    have hsucc : (((BitString.uniformList n).bind fun x =>
        (ProbComp.eval (H x)).map fun v => decide (v = timeBoundedNat t x)) true).toReal =
        Game.succProbability (kolmogorovExactGame t H n) := by
      simp [kolmogorovExactGame, Game.coe_succProbability, PMF.monad_bind_eq_bind]
    rw [PMF.monad_bind_eq_bind, hsucc]
    have hle_one : (1 : ℝ≥0) / ((Polynomial.eval n p : ℕ) : ℝ≥0) ≤ 1 :=
      div_le_self zero_le_one (mod_cast hp_pos n)
    have hs := NNReal.coe_le_coe.mpr (hK n (r n) H hw)
    rwa [NNReal.coe_sub hle_one, NNReal.coe_one, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_natCast] at hs
  exact weakOneWay_reindex_liuPassCore ht_comp ht hK_asymp

/-! ### Concrete Liu–Pass Theorem 5.2 (`CondEPPRG`-style generator -> `K^t` hardness) -/

/-- Threshold distinguisher checking `m - k - g_err ≤ v` against heuristic `H`. -/
noncomputable def kolmogorovThresholdGame (H : List Bool → ProbComp ℕ)
    (dist : PMF (List Bool)) (m k g_err : ℕ) : Game := do
  let y ← dist
  let v ← ProbComp.eval (H y)
  return decide (m - k - g_err ≤ v)

/-- **Concrete Theorem 5.2 hardness transfer:** if an entropy-preserving generator distribution
`pG : PMF (BitString m)` has entropy `B ≥ 3`, `K^t` strictly below `m - k - g_err` on its support,
and advantage at most `εPRG` against `pG` vs `uniformList m` for `kolmogorovThresholdGame H`, then
`kolmogorovOneSidedGame t (fun _ => g_err) H m` has success probability at most
`1 - (1 / m - 2 ^ (-k) - εPRG) / (1 + 2 ^ (m - (B - 3)))`. -/
theorem succProbability_kolmogorovOneSided_le_of_generator {t : ℕ → ℕ} {m : ℕ}
    (hm : 1 ≤ m) (ht : m + 1 ≤ t m) {pG : PMF (BitString m)} {B : ℝ}
    (hB3 : 3 ≤ B) (hent : B ≤ PMF.entropy pG) (k g_err : ℕ)
    (hlow : ∀ x ∈ pG.support, timeBoundedNat t (List.ofFn x) < m - k - g_err)
    (H : List Bool → ProbComp ℕ) {εPRG : ℝ}
    (hadv : (Game.advantage
      (kolmogorovThresholdGame H (pG.map List.ofFn) m k g_err)
      (kolmogorovThresholdGame H (BitString.uniformList m) m k g_err) : ℝ) ≤ εPRG) :
    (Game.succProbability (kolmogorovOneSidedGame t (fun _ => g_err) H m) : ℝ) ≤
      1 - (1 / (m : ℝ) - (2 : ℝ) ^ (-(k : ℝ)) - εPRG) /
        (1 + (2 : ℝ) ^ ((m : ℝ) - (B - 3))) := by
  let p_succ := (kolmogorovOneSidedGame t (fun _ => g_err) H m true).toReal
  have hc1 := uniformList_threshold_accept_ge ht k g_err (fun y => ProbComp.eval (H y))
  have hc2 := generator_threshold_accept_le hm hB3 hent k g_err hlow (fun y => ProbComp.eval (H y))
  have hdiff :
      ((kolmogorovThresholdGame H (BitString.uniformList m) m k g_err true).toReal) -
        ((kolmogorovThresholdGame H (pG.map List.ofFn) m k g_err true).toReal) ≤ εPRG := by
    rw [Game.coe_advantage, abs_sub_comm, Game.coe_succProbability, Game.coe_succProbability]
      at hadv
    exact (le_abs_self _).trans hadv
  have hadv' :
      (((BitString.uniformList m).bind fun y => (ProbComp.eval (H y)).map fun v =>
          decide (m - k - g_err ≤ v)) true).toReal -
        (((pG.map List.ofFn).bind fun y => (ProbComp.eval (H y)).map fun v =>
          decide (m - k - g_err ≤ v)) true).toReal ≤ εPRG := by
    simpa [kolmogorovThresholdGame, PMF.monad_bind_eq_bind] using hdiff
  have hp1 : (((BitString.uniformList m).bind fun y => (ProbComp.eval (H y)).map fun v =>
      decide (timeBoundedNat t y - g_err ≤ v ∧ v ≤ timeBoundedNat t y)) true).toReal = p_succ :=
    rfl
  rw [hp1] at hc1 hc2
  have hcomb : (1 + (2 : ℝ) ^ ((m : ℝ) - (B - 3))) * (1 - p_succ) ≥
      1 / (m : ℝ) - (2 : ℝ) ^ (-(k : ℝ)) - εPRG := by linarith
  have hpow : (0 : ℝ) < 1 + (2 : ℝ) ^ ((m : ℝ) - (B - 3)) := by positivity
  have hdiv : (1 / (m : ℝ) - (2 : ℝ) ^ (-(k : ℝ)) - εPRG) /
      (1 + (2 : ℝ) ^ ((m : ℝ) - (B - 3))) ≤ 1 - p_succ := (div_le_iff₀' hpow).mpr hcomb
  rw [Game.coe_succProbability]
  change p_succ ≤ _
  linarith

/-- **Arbitrary-`{Within}` concrete Theorem 5.2:** over arbitrary `(WithinH, WithinPRG)` with
transfer map `mapRes`, a concrete generator distinguishing bound `εPRG` yields a concrete
`Game.SuccWithin` bound on `kolmogorovOneSidedGame`. -/
theorem kolmogorovOneSided_succWithin_of_generator {HRes PRGRes : Type*} {t : ℕ → ℕ}
    (m k g_err : ℕ → ℕ) (pG : ∀ n, PMF (BitString (m n))) (B : ℕ → ℝ)
    {WithinH : ℕ → HRes → (List Bool → ProbComp ℕ) → Prop}
    {WithinPRG : ℕ → PRGRes → (ℕ → List Bool → ProbComp Bool) → Prop}
    {εPRG : ℕ → PRGRes → ℝ≥0} (mapRes : ℕ → HRes → PRGRes)
    (hm : ∀ n, 1 ≤ m n) (ht : ∀ n, m n + 1 ≤ t (m n))
    (hB3 : ∀ n, 3 ≤ B n) (hent : ∀ n, B n ≤ PMF.entropy (pG n))
    (hlow : ∀ n, ∀ x ∈ (pG n).support, timeBoundedNat t (List.ofFn x) < m n - k n - g_err n)
    (hPRG : ∀ n r D, WithinPRG n r D →
      (Game.advantage
        ((pG n).map List.ofFn |>.bind fun y => ProbComp.eval (D (m n) y))
        ((BitString.uniformList (m n)).bind fun y => ProbComp.eval (D (m n) y)) : ℝ) ≤
        εPRG n r)
    (hwithin : ∀ n r H, WithinH (m n) r H →
      WithinPRG n (mapRes n r) fun len y => (fun v => decide (len - k n - g_err n ≤ v)) <$> H y) :
    ∀ n r H, WithinH (m n) r H →
      (Game.succProbability (kolmogorovOneSidedGame t (fun _ => g_err n) H (m n)) : ℝ) ≤
        1 - (1 / (m n : ℝ) - (2 : ℝ) ^ (-(k n : ℝ)) - εPRG n (mapRes n r)) /
          (1 + (2 : ℝ) ^ ((m n : ℝ) - (B n - 3))) := by
  intro n r H hw
  let D : ℕ → List Bool → ProbComp Bool :=
    fun len y => (fun v => decide (len - k n - g_err n ≤ v)) <$> H y
  have hadv := hPRG n (mapRes n r) D (hwithin n r H hw)
  have heq1 : ((pG n).map List.ofFn |>.bind fun y => ProbComp.eval (D (m n) y)) =
      kolmogorovThresholdGame H ((pG n).map List.ofFn) (m n) (k n) (g_err n) := by
    simp only [kolmogorovThresholdGame, D, ProbComp.eval_map]
    rfl
  have heq2 : ((BitString.uniformList (m n)).bind fun y => ProbComp.eval (D (m n) y)) =
      kolmogorovThresholdGame H (BitString.uniformList (m n)) (m n) (k n) (g_err n) := by
    simp only [kolmogorovThresholdGame, D, ProbComp.eval_map]
    rfl
  rw [heq1, heq2] at hadv
  exact succProbability_kolmogorovOneSided_le_of_generator (hm n) (ht n) (hB3 n) (hent n)
    (k n) (g_err n) (hlow n) H hadv

/-- **Concrete-to-asymptotic recovery for Theorem 5.2 (`MildlyHardOnAverage`):** any concrete
`SuccWithin` bound on `kolmogorovOneSidedGame t (fun _ => 0)` with uniform polynomial slack
`1 / p(n)` covering every `IsPPTOn encBits encNat` heuristic implies `MildlyHardOnAverage`. -/
theorem mildlyHardOnAverage_of_concrete_oneSided {HRes : Type*} {t : ℕ → ℕ}
    {WithinH : ℕ → HRes → (List Bool → ProbComp ℕ) → Prop}
    {p : Polynomial ℕ} (hp_pos : ∀ n, 0 < p.eval n)
    (hK : Game.SuccWithin (kolmogorovOneSidedGame t (fun _ => 0)) WithinH
      (fun n _ => 1 - 1 / ((Polynomial.eval n p : ℕ) : ℝ≥0)))
    (hsched : ∀ H : List Bool → ProbComp ℕ, IsPPTOn encBits encNat H →
      ∃ r : ℕ → HRes, ∀ᶠ n in Filter.atTop, WithinH n (r n) H) :
    MildlyHardOnAverage (timeBoundedNat t) := by
  refine ⟨p, hp_pos, fun H hH => ?_⟩
  obtain ⟨r, hr⟩ := hsched H hH
  filter_upwards [hr] with n hw
  have hle := kolmogorovExact_succ_le_oneSided t (fun _ => 0) H n
  have hle_one : (1 : ℝ≥0) / ((Polynomial.eval n p : ℕ) : ℝ≥0) ≤ 1 :=
    div_le_self zero_le_one (mod_cast hp_pos n)
  have hs := NNReal.coe_le_coe.mpr (hle.trans (hK n (r n) H hw))
  rw [NNReal.coe_sub hle_one, NNReal.coe_one, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_natCast] at hs
  have hsucc : (((BitString.uniformList n).bind fun x =>
      (ProbComp.eval (H x)).map fun v => decide (v = timeBoundedNat t x)) true).toReal =
      Game.succProbability (kolmogorovExactGame t H n) := by
    simp [kolmogorovExactGame, Game.coe_succProbability, PMF.monad_bind_eq_bind]
  rwa [PMF.monad_bind_eq_bind, hsucc]

/-! ### Exact `= 1` boundary breaks over arbitrary `{Within}` -/

/-- Constant zero heuristic for `K^t` approximation boundary checks. -/
def constZeroHeuristic : List Bool → ProbComp ℕ := fun _ => pure 0

/-- **Approximation-window boundary break (`= 1`):** whenever `n + 1 ≤ t n` and the approximation
window `g n` reaches `maxComplexity n`, `constZeroHeuristic` wins `kolmogorovApproxGame` with
exact probability `1`. -/
theorem succProbability_kolmogorovApprox_largeWindow_eq_one {t g : ℕ → ℕ} {n : ℕ}
    (ht : n + 1 ≤ t n) (hg : maxComplexity n ≤ g n) :
    Game.succProbability (kolmogorovApproxGame t g constZeroHeuristic n) = 1 := by
  have heval : kolmogorovApproxGame t g constZeroHeuristic n = PMF.pure true := by
    simp only [kolmogorovApproxGame, constZeroHeuristic, ProbComp.eval_pure, pmf_norm,
      PMF.pure_bind]
    have hconst : ∀ x ∈ (BitString.uniformList n).support,
        decide (Nat.dist 0 (timeBoundedNat t x) ≤ g n) = true := fun x hx => by
      have hlen := BitString.length_of_mem_support_uniformList hx
      have htx : x.length + 1 ≤ t x.length := hlen ▸ ht
      have hle := timeBoundedNat_le_length_add htx
      rw [hlen] at hle
      simp only [decide_eq_true_eq, Nat.dist_zero_left]
      exact hle.trans hg
    exact (PMF.bind_congr_on_support _ _ _ fun x hx => by rw [hconst x hx]).trans
      (PMF.bind_const _ _)
  simp [heval, Game.succProbability]

/-- **Arbitrary-`{Within}` window-boundary refutation:** `kolmogorovApproxGame t g` cannot satisfy
`Game.SuccWithin` below `1` when `maxComplexity n ≤ g n`. -/
theorem not_kolmogorovApprox_largeWindow_succWithin {Res : Type*} {t g : ℕ → ℕ}
    {Within : ℕ → Res → (List Bool → ProbComp ℕ) → Prop} {ε : ℕ → Res → ℝ≥0}
    {n : ℕ} {r : Res} (ht : n + 1 ≤ t n) (hg : maxComplexity n ≤ g n)
    (hw : Within n r constZeroHeuristic) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (kolmogorovApproxGame t g) Within ε := by
  intro hsec
  have hle := hsec n r constZeroHeuristic hw
  rw [succProbability_kolmogorovApprox_largeWindow_eq_one ht hg] at hle
  exact absurd hle (not_le.mpr hε)

/-- Constant empty-word function and inverter (zero-entropy OWF refutation). -/
def constEmptyFun : List Bool → List Bool := fun _ => []

/-- Trivial empty-word inverter. -/
def constEmptyInverter : Inverter := fun _ _ => pure []

/-- **Exact `= 1` inversion attack on `constEmptyFun`:** `constEmptyInverter` inverts
`constEmptyFun` with probability `1` at every `n`, refuting any `< 1` `Game.SuccWithin` bound. -/
theorem not_inversion_constEmpty_succWithin {Res : Type*}
    {Within : ℕ → Res → Inverter → Prop} {ε : ℕ → Res → ℝ≥0}
    {n : ℕ} {r : Res} (hw : Within n r constEmptyInverter) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval (inversionGame constEmptyFun A m)) Within ε := by
  have heval :
      ProbComp.eval (inversionGame constEmptyFun constEmptyInverter n) = PMF.pure true := by
    simp only [inversionGame, inversionExperiment, constEmptyFun, constEmptyInverter,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, PMF.pure_bind,
      beq_self_eq_true]
    exact PMF.bind_const _ _
  intro hsec
  have hle := hsec n r constEmptyInverter hw
  dsimp only at hle
  rw [heval] at hle
  have h1 : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  rw [h1] at hle
  exact absurd hle (not_le.mpr hε)

/-- Small-range (1-bit) `targetImage` core family mimicking `liuPassCore` framing with `0` entropy
beyond its head bit. -/
def trivialTargetCore : ℕ → List Bool → List Bool
  | _, x => targetImage 0 [x.headD false]

/-- Deterministic 1-case inverter for `trivialTargetCore`. -/
def trivialTargetInverter : Inverter
  | _, w => pure (if w == targetImage 0 [false] then [false] else [true])

/-- **Exact `= 1` `familyInversionGame` break on `trivialTargetCore`:** over arbitrary `{Within}`,
`trivialTargetInverter` inverts `OneWayReindex.familyInversionGame inputSchedule trivialTargetCore`
with probability `1`. -/
theorem not_familyInversion_trivialTargetCore_succWithin {Res : Type*}
    {Within : ℕ → Res → Inverter → Prop} {ε : ℕ → Res → ℝ≥0}
    {n : ℕ} {r : Res} (hw : Within n r trivialTargetInverter) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun A m =>
        ProbComp.eval (OneWayReindex.familyInversionGame inputSchedule trivialTargetCore A m))
      Within ε := by
  have hpre (x : List Bool) :
      trivialTargetCore n ((if trivialTargetCore n x == targetImage 0 [false] then [false]
        else [true]).take (inputSchedule n)) = trivialTargetCore n x := by
    have hin : 1 ≤ inputSchedule n := Nat.le_trans (by omega) (le_inputSchedule n)
    have htake (b : Bool) : ([b] : List Bool).take (inputSchedule n) = [b] :=
      List.take_of_length_le (by simp only [List.length_singleton]; exact hin)
    cases hx : x.head?.getD false <;>
      simp [trivialTargetCore, List.headD_eq_head?_getD, htake, hx, targetImage_inj]
  have heval : ProbComp.eval
      (OneWayReindex.familyInversionGame inputSchedule trivialTargetCore trivialTargetInverter n) =
      PMF.pure true := by
    simp only [OneWayReindex.familyInversionGame, trivialTargetInverter, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList]
    refine (PMF.bind_congr_on_support _ _ _ fun x _ => ?_).trans (PMF.bind_const _ _)
    simp only [hpre x, beq_self_eq_true, PMF.pure_bind]
  intro hsec
  have hle := hsec n r trivialTargetInverter hw
  dsimp only at hle
  rw [heval] at hle
  have h1 : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  rw [h1] at hle
  exact absurd hle (not_le.mpr hε)

/-- Point-concentrated `K^t` prediction game on deterministic `x₀ n` (zero input entropy). -/
noncomputable def kolmogorovPointGame (t : ℕ → ℕ) (x₀ : ℕ → List Bool)
    (H : List Bool → ProbComp ℕ) (n : ℕ) : Game := do
  let v ← ProbComp.eval (H (x₀ n))
  return decide (v = timeBoundedNat t (x₀ n))

/-- Deterministic heuristic returning `timeBoundedNat t (List.replicate x.length false)`. -/
noncomputable def constAllFalseKHeuristic (t : ℕ → ℕ) (x : List Bool) : ProbComp ℕ :=
  pure (timeBoundedNat t (List.replicate x.length false))

/-- **Zero-entropy input concentration break (`= 1`):** when the input distribution concentrates on
`List.replicate n false`, `constAllFalseKHeuristic t` wins `kolmogorovPointGame` with exact
probability `1`, refuting `< 1` `Game.SuccWithin` over arbitrary `{Within}`. -/
theorem not_kolmogorovPoint_constAllFalse_succWithin {Res : Type*} {t : ℕ → ℕ}
    {Within : ℕ → Res → (List Bool → ProbComp ℕ) → Prop} {ε : ℕ → Res → ℝ≥0}
    {n : ℕ} {r : Res} (hw : Within n r (constAllFalseKHeuristic t)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (kolmogorovPointGame t (fun m => List.replicate m false)) Within ε := by
  have heval : kolmogorovPointGame t (fun m => List.replicate m false)
      (constAllFalseKHeuristic t) n = PMF.pure true := by
    simp [kolmogorovPointGame, constAllFalseKHeuristic]
  intro hsec
  have hle := hsec n r (constAllFalseKHeuristic t) hw
  rw [heval] at hle
  have h1 : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  rw [h1] at hle
  exact absurd hle (not_le.mpr hε)

end Cslib.Crypto
