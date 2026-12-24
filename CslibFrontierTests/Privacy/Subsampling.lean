/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace
import CslibFrontier.Privacy.DifferentialPrivacy.RandomizedResponse
import CslibFrontier.Privacy.DifferentialPrivacy.Subsampling

/-!
# Privacy amplification by subsampling: witnesses and boundary checks

* **Strict parameter contraction:** at subsampling rate `γ = 1 / 2`, base privacy loss
  `ε = log 3` contracts strictly to `amplifiedEpsilon (1 / 2) (log 3) = log 2 < log 3`, and
  additive slack `δ = 1 / 5` contracts strictly to `1 / 10 < 1 / 5 < 1` with a valid budget.
* **Poisson subsampling (`HistogramAdjacent`):** discrete Laplace noise of scale `1 / log 3`
  added to the `true`-bin count of `Histogram Bool` is `(log 3, 0)`-DP; under rate-`1 / 2`
  `poissonSubsampleHistogram`, it amplifies strictly to `(log 2, 0)`-DP.
* **Poisson subsampling (`OptionAddRemoveAdjacent` & `HammingAdjacent`):** an `Option Bool`
  indicator mechanism with `(log 3, 0)`-DP amplifies under rate-`1 / 2` `poissonSubsample` to
  `(log 2, 0)`-DP for both add/remove and Hamming adjacency (including full datasets
  `Fin 4 → Bool`), and an approximate `(log 3, 1 / 5)`-DP mechanism amplifies to
  `(log 2, 1 / 10)`-DP with valid budget.
* **Uniform without-replacement (WOR) subsampling (`m = 2` out of `n = 4`):** the two-fair-coin
  randomized response survey (`p = 3 / 4`, `(log 3, 0)`-DP on `Fin 2 → Bool`) amplifies under
  `worSubsample 2` on `Fin 4 → Bool` (`worRate 2 4 = 1 / 2`) to `(log 2, 0)`-DP without any
  symmetry assumption on the base mechanism; WOR add/remove (`m = 2` out of `3` vs. `4`) gives
  exact `(log 2, 0)` hockey-stick bounds in both directions; unordered `2`-subset WOR amplifies
  a discrete-Laplace histogram mechanism via `differentiallyPrivate_worSubsampleSubset_histogram`.
* **Edge cases:** `γ = 0`, `γ = 1`, `m = 0`, and `m = n`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Privacy.Subsampling

open scoped ENNReal unitInterval
open Cslib.Privacy Cslib.Probability.PMF

private noncomputable def halfRate : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩

private theorem amplifiedEpsilon_half_log_three :
    amplifiedEpsilon halfRate (Real.log 3) = Real.log 2 := by
  rw [amplifiedEpsilon, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  dsimp only [halfRate]
  norm_num

/-! ### Strict parameter contraction and valid budget -/

/-- At `γ = 1 / 2` and `ε = log 3`, subsampling strictly contracts `ε` from `log 3` to `log 2`
and contracts `δ = 1 / 5` to `1 / 10 < 1 / 5`. -/
example :
    amplifiedEpsilon halfRate (Real.log 3) = Real.log 2 ∧
      amplifiedEpsilon halfRate (Real.log 3) < Real.log 3 ∧
      ENNReal.ofReal (halfRate : ℝ) * ENNReal.ofReal (1 / 5) < ENNReal.ofReal (1 / 5) := by
  refine ⟨amplifiedEpsilon_half_log_three,
    amplifiedEpsilon_lt halfRate (by norm_num [halfRate]) (Real.log_pos (by norm_num)), ?_⟩
  rw [← ENNReal.ofReal_mul halfRate.property.1]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 5)).mpr (by norm_num [halfRate])

/-! ### Poisson subsampling on `Histogram Bool` with discrete Laplace -/

/-- Adding discrete Laplace noise of scale `1 / log 3` to the `true`-bin count of a `Histogram Bool`
is `(log 3, 0)`-DP under `HistogramAdjacent`; rate-`1 / 2` Poisson subsampling amplifies it strictly
to `(log 2, 0)`-DP. -/
example :
    let ht : (0 : ℝ) < 1 / Real.log 3 := div_pos zero_lt_one (Real.log_pos (by norm_num))
    DifferentiallyPrivate HistogramAdjacent
      (fun h : Histogram Bool =>
        (poissonSubsampleHistogram halfRate h).bind
          (addNoise (fun s : Histogram Bool => (s true : ℤ))
            (discreteLaplace (1 / Real.log 3) ht)))
      (Real.log 2) 0 := by
  intro ht
  have hε : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hsens : Sensitivity HistogramAdjacent (fun s : Histogram Bool => ((s true : ℤ) : ℝ)) 1 := by
    intro h₁ h₂ h12
    have hle : Nat.dist (h₁ true) (h₂ true) ≤ 1 := by
      have hmem : true ∈ (Finset.univ : Finset Bool) := Finset.mem_univ true
      exact (Finset.single_le_sum (f := fun b : Bool => Nat.dist (h₁ b) (h₂ b))
        (fun _ _ => Nat.zero_le _) hmem).trans h12
    have h1 : (h₁ true : ℝ) ≤ (h₂ true : ℝ) + 1 := by
      exact_mod_cast (by unfold Nat.dist at hle; omega : h₁ true ≤ h₂ true + 1)
    have h2 : (h₂ true : ℝ) ≤ (h₁ true : ℝ) + 1 := by
      exact_mod_cast (by unfold Nat.dist at hle; omega : h₂ true ≤ h₁ true + 1)
    rw [abs_sub_le_iff]
    push_cast
    constructor <;> linarith
  have hbase :
      DifferentiallyPrivate HistogramAdjacent
        (addNoise (fun s : Histogram Bool => (s true : ℤ)) (discreteLaplace (1 / Real.log 3) ht))
        (Real.log 3) 0 :=
    differentiallyPrivate_addNoise_discreteLaplace zero_lt_one hsens hε
  rw [← amplifiedEpsilon_half_log_three]
  exact differentiallyPrivate_poissonSubsampleHistogram_of_pure halfRate hε.le hbase

/-! ### Poisson subsampling on optional-row and full datasets -/

/-- A binary mechanism on `Fin 4 → Option Bool` that counts `some true` rows with discrete Laplace
noise of scale `1 / log 3` is `(log 3, 0)`-DP under `HammingAdjacent` (hence also
`OptionAddRemoveAdjacent`), and amplifies under rate-`1 / 2` `poissonSubsample` to `(log 2, 0)`-DP
for both adjacencies and for full `Fin 4 → Bool` datasets. -/
example :
    let ht : (0 : ℝ) < 1 / Real.log 3 := div_pos zero_lt_one (Real.log_pos (by norm_num))
    let q : (Fin 4 → Option Bool) → ℤ := fun x =>
      ((Finset.univ.filter fun i : Fin 4 => x i = some true).card : ℤ)
    let M : (Fin 4 → Option Bool) → PMF ℤ :=
      addNoise q (discreteLaplace (1 / Real.log 3) ht)
    DifferentiallyPrivate OptionAddRemoveAdjacent
        (fun x => (poissonSubsample halfRate x).bind M) (Real.log 2) 0 ∧
      DifferentiallyPrivate HammingAdjacent
        (fun x => (poissonSubsample halfRate x).bind M) (Real.log 2) 0 ∧
      DifferentiallyPrivate HammingAdjacent
        (fun x : Fin 4 → Bool => (poissonSubsample halfRate (some ∘ x)).bind M)
        (Real.log 2) 0 := by
  intro ht q M
  have hε : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hsens : Sensitivity HammingAdjacent (fun x => (q x : ℝ)) 1 := by
    intro x y hxy
    by_cases heq : x = y
    · subst heq; simp
    obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
    have hcard (a b : Fin 4 → Option Bool) (hab : ∀ j ≠ i, a j = b j) :
        (Finset.univ.filter fun j : Fin 4 => a j = some true).card ≤
          (Finset.univ.filter fun j : Fin 4 => b j = some true).card + 1 := by
      have hsub : (Finset.univ.filter fun j : Fin 4 => a j = some true) ⊆
          insert i (Finset.univ.filter fun j : Fin 4 => b j = some true) := by
        intro j hj
        by_cases hji : j = i
        · subst hji; exact Finset.mem_insert_self _ _
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [← hab j hji]; exact hj⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have h1 := hcard x y fun j hj => hxy.eq_of_ne hi hj
    have h2 := hcard y x fun j hj => (hxy.eq_of_ne hi hj).symm
    have h1R : (q x : ℝ) ≤ (q y : ℝ) + 1 := by
      dsimp only [q]; push_cast; exact_mod_cast h1
    have h2R : (q y : ℝ) ≤ (q x : ℝ) + 1 := by
      dsimp only [q]; push_cast; exact_mod_cast h2
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have hbase : DifferentiallyPrivate HammingAdjacent M (Real.log 3) 0 :=
    differentiallyPrivate_addNoise_discreteLaplace zero_lt_one hsens hε
  have hbase_ar : DifferentiallyPrivate OptionAddRemoveAdjacent M (Real.log 3) 0 :=
    hbase.mono_adj fun _ _ h => h.1
  rw [← amplifiedEpsilon_half_log_three]
  exact ⟨differentiallyPrivate_poissonSubsample_addRemove_of_pure halfRate hε.le hbase_ar,
    differentiallyPrivate_poissonSubsample_hamming_of_pure halfRate hε.le hbase,
    by simpa only [mul_zero] using differentiallyPrivate_poissonSubsample_full halfRate hε.le hbase⟩

/-- Approximate `(log 3, 1 / 5)`-DP witness with strictly contracted valid budget
`(log 2, 1 / 10)` under rate-`1 / 2` Poisson subsampling. -/
example {M : (Fin 4 → Option Bool) → PMF Bool}
    (hM : DifferentiallyPrivate HammingAdjacent M (Real.log 3) (ENNReal.ofReal (1 / 5))) :
    DifferentiallyPrivateWithValidBudget HammingAdjacent
      (fun x => (poissonSubsample halfRate x).bind M) (Real.log 2) (ENNReal.ofReal (1 / 10)) := by
  have hε : (0 : ℝ) ≤ Real.log 3 := (Real.log_pos (by norm_num)).le
  have hδ : ENNReal.ofReal (1 / 5) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have hδ_eq :
      ENNReal.ofReal (halfRate : ℝ) * ENNReal.ofReal (1 / 5) = ENNReal.ofReal (1 / 10) := by
    rw [← ENNReal.ofReal_mul halfRate.property.1]
    congr 1; norm_num [halfRate]
  rw [← amplifiedEpsilon_half_log_three, ← hδ_eq]
  exact DifferentiallyPrivateWithValidBudget.of_amplified hε hδ
    (differentiallyPrivate_poissonSubsample_hamming halfRate hε hM)

/-! ### Uniform without-replacement (WOR) subsampling witnesses -/

/-- Sampling `m = 2` records without replacement from `n = 4` (`worRate 2 4 = 1 / 2`) amplifies
the two-fair-coin randomized response survey (`p = 3 / 4`, `(log 3, 0)`-DP on `Fin 2 → Bool`)
strictly to `(log 2, 0)`-DP under `HammingAdjacent` on `Fin 4 → Bool`. -/
example :
    let p : I := ⟨(3 : ℝ) / 4, by norm_num, by norm_num⟩
    DifferentiallyPrivate HammingAdjacent
      (fun x : Fin 4 → Bool =>
        (worSubsample 2 (by simp) x).bind (randomizedResponseSurveyLaw (n := 2) p))
      (Real.log 2) 0 := by
  intro p
  have hp0 : (0 : ℝ) < p := by norm_num [p]
  have hp1 : (p : ℝ) < 1 := by norm_num [p]
  have hbase : DifferentiallyPrivate HammingAdjacent (randomizedResponseSurveyLaw (n := 2) p)
      (Real.log 3) 0 := by
    have hrr := differentiallyPrivate_randomizedResponseSurveyLaw (n := 2) hp0 hp1
    have hlog : |Real.log ((p : ℝ) / (1 - (p : ℝ)))| = Real.log 3 := by
      have hdiv : (p : ℝ) / (1 - (p : ℝ)) = 3 := by norm_num [p]
      rw [hdiv, abs_of_pos (Real.log_pos (by norm_num))]
    rwa [hlog] at hrr
  have hrate : worRate 2 (Fintype.card (Fin 4)) (by simp) = halfRate := by
    ext; norm_num [worRate, halfRate]
  have hwor := differentiallyPrivate_worSubsample_of_pure (ι := Fin 4) 2 (by simp)
    (Real.log_pos (by norm_num)).le hbase
  rwa [hrate, amplifiedEpsilon_half_log_three] at hwor

/-- WOR add/remove amplification (`m = 2` out of `3` vs. `4`, rate `2 / 4 = 1 / 2`) on the
two-fair-coin randomized response survey yields exact `(log 2, 0)` hockey-stick bounds in both
directions. -/
example (v : Bool) (x : Fin 3 → Bool) :
    let p : I := ⟨(3 : ℝ) / 4, by norm_num, by norm_num⟩
    let hm : 2 ≤ Fintype.card (Fin 3) := by simp
    let hm' : 2 ≤ Fintype.card (Option (Fin 3)) := by simp
    hockeyStick (ENNReal.ofReal (Real.exp (Real.log 2)))
        ((worSubsample 2 hm' (Option.elim · v x)).bind (randomizedResponseSurveyLaw (n := 2) p))
        ((worSubsample 2 hm x).bind (randomizedResponseSurveyLaw (n := 2) p)) = 0 ∧
      hockeyStick (ENNReal.ofReal (Real.exp (Real.log 2)))
        ((worSubsample 2 hm x).bind (randomizedResponseSurveyLaw (n := 2) p))
        ((worSubsample 2 hm' (Option.elim · v x)).bind (randomizedResponseSurveyLaw (n := 2) p)) =
        0 := by
  intro p hm hm'
  have hp0 : (0 : ℝ) < p := by norm_num [p]
  have hp1 : (p : ℝ) < 1 := by norm_num [p]
  have hbase : DifferentiallyPrivate HammingAdjacent (randomizedResponseSurveyLaw (n := 2) p)
      (Real.log 3) 0 := by
    have hrr := differentiallyPrivate_randomizedResponseSurveyLaw (n := 2) hp0 hp1
    have hlog : |Real.log ((p : ℝ) / (1 - (p : ℝ)))| = Real.log 3 := by
      have hdiv : (p : ℝ) / (1 - (p : ℝ)) = 3 := by norm_num [p]
      rw [hdiv, abs_of_pos (Real.log_pos (by norm_num))]
    rwa [hlog] at hrr
  have hrate : worRate 2 (Fintype.card (Fin 3) + 1) (Nat.le_succ_of_le hm) = halfRate := by
    ext; norm_num [worRate, halfRate]
  have hadd := hockeyStick_worSubsample_option_le 2 hm (Real.log_pos (by norm_num)).le hbase v x
  have hrem := hockeyStick_option_worSubsample_le 2 hm (Real.log_pos (by norm_num)).le hbase v x
  rw [hrate, amplifiedEpsilon_half_log_three, mul_zero, nonpos_iff_eq_zero] at hadd hrem
  exact ⟨hadd, hrem⟩

/-- Unordered `2`-subset WOR amplification for a discrete-Laplace histogram mechanism on
`Histogram Bool` (`m = 2` out of `4`, rate `1 / 2`): fixed-weight replacement has sensitivity `1`
on the `true` bin, amplifying `(log 3, 0)`-DP strictly to `(log 2, 0)`-DP. -/
example :
    let ht : (0 : ℝ) < 1 / Real.log 3 := div_pos zero_lt_one (Real.log_pos (by norm_num))
    DifferentiallyPrivate HammingAdjacent
      (fun x : Fin 4 → Bool =>
        (worSubsampleSubset (ι := Fin 4) 2 (by simp)).bind fun s =>
          addNoise (fun h : Histogram Bool => (h true : ℤ))
            (discreteLaplace (1 / Real.log 3) ht) (rowCount fun j : s.val => x j.val))
      (Real.log 2) 0 := by
  intro ht
  have hε : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hsens :
      Sensitivity
        (fun h₁ h₂ : Histogram Bool =>
          histogramWeight h₁ = 2 ∧ histogramWeight h₂ = 2 ∧ histogramL1Dist h₁ h₂ ≤ 2)
        (fun h : Histogram Bool => ((h true : ℤ) : ℝ)) 1 := by
    intro h₁ h₂ ⟨hw1, hw2, h12⟩
    have hsum : h₁ true + h₁ false = h₂ true + h₂ false := by
      have h1 : h₁ true + h₁ false = 2 := by simpa [histogramWeight] using hw1
      have h2 : h₂ true + h₂ false = 2 := by simpa [histogramWeight] using hw2
      omega
    have hl1 : Nat.dist (h₁ true) (h₂ true) + Nat.dist (h₁ false) (h₂ false) ≤ 2 := by
      simpa [histogramL1Dist] using h12
    have hdist : Nat.dist (h₁ true) (h₂ true) ≤ 1 := by
      unfold Nat.dist at hl1 ⊢; omega
    have h1 : (h₁ true : ℝ) ≤ (h₂ true : ℝ) + 1 := by
      exact_mod_cast (by unfold Nat.dist at hdist; omega : h₁ true ≤ h₂ true + 1)
    have h2 : (h₂ true : ℝ) ≤ (h₁ true : ℝ) + 1 := by
      exact_mod_cast (by unfold Nat.dist at hdist; omega : h₂ true ≤ h₁ true + 1)
    rw [abs_sub_le_iff]
    push_cast
    constructor <;> linarith
  have hbase := differentiallyPrivate_addNoise_discreteLaplace zero_lt_one hsens hε
  have hrate : worRate 2 (Fintype.card (Fin 4)) (by simp) = halfRate := by
    ext; norm_num [worRate, halfRate]
  have hwor := differentiallyPrivate_worSubsampleSubset_histogram (ι := Fin 4) 2 (by simp)
    hε.le hbase
  simpa only [hrate, amplifiedEpsilon_half_log_three, mul_zero] using hwor

/-! ### Edge cases (`γ = 0`, `γ = 1`, `m = 0`, `m = n`) -/

example (x : Fin 3 → Option Bool) (h : Histogram Bool) (y : Fin 3 → Bool) :
    poissonSubsample 0 x = PMF.pure (fun _ => none) ∧
      poissonSubsample 1 x = PMF.pure x ∧
      poissonSubsampleHistogram 0 h = PMF.pure 0 ∧
      poissonSubsampleHistogram 1 h = PMF.pure h ∧
      worSubsample 0 (Nat.zero_le _) y = PMF.pure Fin.elim0 ∧
      worRate 3 3 le_rfl = 1 ∧
      amplifiedEpsilon 0 5 = 0 ∧
      amplifiedEpsilon 1 5 = 5 :=
  ⟨poissonSubsample_zero x, poissonSubsample_one x, poissonSubsampleHistogram_zero h,
    poissonSubsampleHistogram_one h, worSubsample_zero y, worRate_self (by norm_num),
    amplifiedEpsilon_zero_rate 5, amplifiedEpsilon_one_rate 5⟩

end CslibFrontierTests.Privacy.Subsampling
