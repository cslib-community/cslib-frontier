/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Bimatrix.ApproxNashSupportSearch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests and concrete matrix witnesses for approximate bimatrix Nash support search

Exercises `CslibFrontier.GameTheory.Bimatrix.ApproxNashSupportSearch` on concrete finite games:

1. `2 × 2` Matching Pennies:
   * `Cslib.GameTheory.BimatrixGame.solveRationalApproxNash` outputs the exact uniform Nash
     equilibrium `(![1 / 2, 1 / 2], ![1 / 2, 1 / 2])` via `decide +kernel`;
   * `Cslib.GameTheory.dmpHalfCode` achieves `(1 / 2)`-Nash with supports `(≤ 2, 1)`, every `(2, 1)`
     DMP profile fails `3 / 8 < 1 / 2`, and every pure-row or pure-column profile fails
     `1 / 4 < 1 / 3`.
2. `3 × 3` rational saddle-neighborhood witnesses at `g = 2 / 5 > 3 / 8`:
   * exercises both orientation branches (`g₂ ≤ g₁` and `g₁ < g₂`) of
     `Cslib.GameTheory.BimatrixGame.bbmRefineRat` via `decide +kernel`;
   * verifies strict improvement past `3 / 8` for both `bbmRefineRat` (swapped branch) and
     `Cslib.GameTheory.bbmRefineFromZeroSum` on encoded `BimatrixCode`.
3. `3 × 3` real tightness witnesses (`dmpGoldenTightGame`, `bbmTightGame`) exercising
   `exists_dmpGolden_isApproxNash`, `exists_bbm_isApproxNash`,
   `not_isApproxNash_lt_dmpGoldenBound_pureSwitch`,
   `not_isApproxNash_lt_bbmApproxBound_bbmTightGame`, and
   `isApproxNash_bbmApproxBound_bbmTightGame`.
-/

namespace CslibFrontierTests.GameTheory.Bimatrix.ApproxNashSupportSearch

open Cslib.GameTheory Cslib.GameTheory.BimatrixCode Cslib.GameTheory.BimatrixGame Matrix

/-! ### Section 1: Concrete `2 × 2` Matching Pennies witnesses (`1 / 2` and `1 / 3` barriers) -/

/-- `solveRationalApproxNash` on `2 × 2` Matching Pennies finds the exact uniform Nash equilibrium
`(![1 / 2, 1 / 2], ![1 / 2, 1 / 2])` in kernel arithmetic. -/
example :
    let penniesRatA : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 1]
    let penniesRatB : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]
    (solveRationalApproxNash penniesRatA penniesRatB).1 = ![1 / 2, 1 / 2] ∧
      (solveRationalApproxNash penniesRatA penniesRatB).2 = ![1 / 2, 1 / 2] := by
  decide +kernel

/-- On `2 × 2` Matching Pennies, `solveRationalApproxNash` satisfies `(3 / 8)`-Nash, `dmpHalfCode`
satisfies `(1 / 2)`-Nash, every DMP `(2, 1)` profile fails `3 / 8`, and every pure-strategy profile
fails `1 / 4 < 1 / 3`. -/
example :
    let penniesRatA : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 1]
    let penniesRatB : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]
    let penniesCode : BimatrixCode := { matA := [[1, 0], [0, 1]], matB := [[0, 1], [1, 0]] }
    let p := solveRationalApproxNash penniesRatA penniesRatB
    (⟨penniesRatA.map Rat.cast, penniesRatB.map Rat.cast⟩ :
        BimatrixGame (Fin 2) (Fin 2)).IsApproxNash (3 / 8)
        (fun i => (p.1 i : ℝ)) (fun j => (p.2 j : ℝ)) ∧
      penniesCode.toGame.IsApproxNash (1 / 2)
        (strategyVec (dmpHalfCode penniesCode).x)
        (strategyVec (dmpHalfCode penniesCode).y) ∧
      (∀ i₀ i₁ j₀ : Fin 2,
        ¬ matchingPenniesBimatrix.IsApproxNash (3 / 8)
            ((1 / 2 : ℝ) • Pi.single i₀ 1 + (1 / 2 : ℝ) • Pi.single i₁ 1)
            (Pi.single j₀ 1)) ∧
      (∀ (x y : Fin 2 → ℝ),
        ((∃ i₀, x = Pi.single i₀ 1) ∨ ∃ j₀, y = Pi.single j₀ 1) →
          ¬ matchingPenniesBimatrix.IsApproxNash (1 / 4) x y) := by
  let penniesRatA : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 1]
  let penniesRatB : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]
  let penniesCode : BimatrixCode := { matA := [[1, 0], [0, 1]], matB := [[0, 1], [1, 0]] }
  obtain ⟨_, _, h73_lt, _, _⟩ := approxNash_milestone_chain
  have hwf : penniesCode.WellFormed :=
    (wellFormed_iff_wellFormedB penniesCode).2 (by decide +kernel)
  have hAc : ∀ i j, penniesCode.toMatA i j ∈ Set.Icc (0 : ℚ) 1 := fun i j => by
    fin_cases i <;> fin_cases j <;>
      (dsimp only [penniesCode, toMatA, List.getD]
       norm_num)
  have hBc : ∀ i j, penniesCode.toMatB i j ∈ Set.Icc (0 : ℚ) 1 := fun i j => by
    fin_cases i <;> fin_cases j <;>
      (dsimp only [penniesCode, toMatB, List.getD]
       norm_num)
  refine ⟨?_, (dmpHalfCode_isApproxNash hwf hAc hBc).1,
    fun i₀ i₁ j₀ => not_isApproxNash_lt_half_dmpProfile_matchingPennies i₀ i₁ j₀ (by norm_num),
    fun _ _ hpure => not_isApproxNash_lt_third_of_pure_matchingPennies hpure (by norm_num)⟩
  have h73 := isApproxNash_solveRationalApproxNash penniesRatA penniesRatB
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [penniesRatA])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [penniesRatB])
  exact h73.mono h73_lt.le

/-! ### Section 2: Concrete `3 × 3` rational witnesses exercising both BBM refinement branches -/

/-- On the direct orientation `(g₁ = 2 / 5 > 73 / 200, g₂ ≤ g₁)`, `bbmRefineRat` refines
`(![1, 0, 0], ![1, 0, 0])` into `(![2 / 5, 3 / 5, 0], ![7 / 10, 3 / 10, 0])` in kernel arithmetic,
and on the swapped orientation `(g₁ = 0 < 2 / 5 = g₂)` into
`(![5 / 6, 1 / 6, 0], ![2 / 5, 3 / 5, 0])`. -/
example :
    let ratTightMatA : Matrix (Fin 3) (Fin 3) ℚ := !![0, 2 / 5, 0; 2 / 5, 0, 0; 2 / 5, 1, 0]
    let ratTightMatB : Matrix (Fin 3) (Fin 3) ℚ := !![0, 2 / 5, 0; 2 / 5, 1, 0; 2 / 5, 0, 0]
    let ratTightSwapMatA : Matrix (Fin 3) (Fin 3) ℚ := !![0, 2 / 5, 2 / 5; 0, 1, 0; 0, 0, 0]
    let ratTightSwapMatB : Matrix (Fin 3) (Fin 3) ℚ := !![0, 2 / 5, 2 / 5; 0, 0, 1; 0, 0, 0]
    (bbmRefineRat ratTightMatA ratTightMatB ![1, 0, 0] ![1, 0, 0]).1 = ![2 / 5, 3 / 5, 0] ∧
      (bbmRefineRat ratTightMatA ratTightMatB ![1, 0, 0] ![1, 0, 0]).2 = ![7 / 10, 3 / 10, 0] ∧
      (∀ i : Fin 3, (ratTightSwapMatA *ᵥ ![1, 0, 0]) i ≤ 0) ∧
      (![1, 0, 0] ᵥ* ratTightSwapMatB) 1 = 2 / 5 ∧
      (bbmRefineRat ratTightSwapMatA ratTightSwapMatB ![1, 0, 0] ![1, 0, 0]).1 =
        ![5 / 6, 1 / 6, 0] ∧
      (bbmRefineRat ratTightSwapMatA ratTightSwapMatB ![1, 0, 0] ![1, 0, 0]).2 =
        ![2 / 5, 3 / 5, 0] := by
  decide +kernel

/-- On the swapped `3 × 3` game (`g₁ = 0 < 2 / 5 = g₂`), the unrefined zero-sum equilibrium fails
`3 / 8` (column-1 regret `2 / 5 > 3 / 8`), whereas `bbmRefineRat` is certified `(3 / 8)`-Nash via
`isApproxNash_bbmRefineRat`. -/
example :
    let ratTightSwapMatA : Matrix (Fin 3) (Fin 3) ℚ := !![0, 2 / 5, 2 / 5; 0, 1, 0; 0, 0, 0]
    let ratTightSwapMatB : Matrix (Fin 3) (Fin 3) ℚ := !![0, 2 / 5, 2 / 5; 0, 0, 1; 0, 0, 0]
    let G : BimatrixGame (Fin 3) (Fin 3) :=
      ⟨ratTightSwapMatA.map Rat.cast, ratTightSwapMatB.map Rat.cast⟩
    let p := bbmRefineRat ratTightSwapMatA ratTightSwapMatB ![1, 0, 0] ![1, 0, 0]
    ¬ G.IsApproxNash (3 / 8) (fun i => (![1, 0, 0] i : ℝ)) (fun j => (![1, 0, 0] j : ℝ)) ∧
      G.IsApproxNash (3 / 8) (fun i => (p.1 i : ℝ)) (fun j => (p.2 j : ℝ)) := by
  let ratTightSwapMatA : Matrix (Fin 3) (Fin 3) ℚ := !![0, 2 / 5, 2 / 5; 0, 1, 0; 0, 0, 0]
  let ratTightSwapMatB : Matrix (Fin 3) (Fin 3) ℚ := !![0, 2 / 5, 2 / 5; 0, 0, 1; 0, 0, 0]
  set G : BimatrixGame (Fin 3) (Fin 3) :=
    ⟨ratTightSwapMatA.map Rat.cast, ratTightSwapMatB.map Rat.cast⟩
  have hA : ∀ i j, ratTightSwapMatA i j ∈ Set.Icc (0 : ℚ) 1 := fun i j => by
    fin_cases i <;> fin_cases j <;>
      (dsimp only [ratTightSwapMatA]
       norm_num)
  have hB : ∀ i j, ratTightSwapMatB i j ∈ Set.Icc (0 : ℚ) 1 := fun i j => by
    fin_cases i <;> fin_cases j <;>
      (dsimp only [ratTightSwapMatB]
       norm_num)
  have hx_mix : IsMixedStrategy (fun i : Fin 3 => ((![1, 0, 0] : Fin 3 → ℚ) i : ℝ)) :=
    isMixedStrategy_iff.2 ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]⟩
  have hzs : G.zeroSumDiff.IsNash
      (fun i => ((![1, 0, 0] : Fin 3 → ℚ) i : ℝ))
      (fun j => ((![1, 0, 0] : Fin 3 → ℚ) j : ℝ)) := by
    have hmax : IsMaximinFeasible (G.A - G.B)
        (fun i => ((![1, 0, 0] : Fin 3 → ℚ) i : ℝ)) 0 := by
      refine ⟨hx_mix, fun j => ?_⟩
      change 0 ≤ ∑ i : Fin 3, ((![1, 0, 0] : Fin 3 → ℚ) i : ℝ) *
        ((ratTightSwapMatA i j : ℝ) - (ratTightSwapMatB i j : ℝ))
      fin_cases j <;>
        (simp only [Fin.sum_univ_three]
         dsimp only [ratTightSwapMatA, ratTightSwapMatB]
         norm_num)
    have hmin : IsMinimaxFeasible (G.A - G.B)
        (fun j => ((![1, 0, 0] : Fin 3 → ℚ) j : ℝ)) 0 := by
      refine ⟨hx_mix, fun i => ?_⟩
      change ∑ j : Fin 3,
        ((ratTightSwapMatA i j : ℝ) - (ratTightSwapMatB i j : ℝ)) *
          ((![1, 0, 0] : Fin 3 → ℚ) j : ℝ) ≤ 0
      fin_cases i <;>
        (simp only [Fin.sum_univ_three]
         dsimp only [ratTightSwapMatA, ratTightSwapMatB]
         norm_num)
    obtain ⟨hx_opt, hy_opt⟩ := isMaximinOptimal_and_isMinimaxOptimal_of_feasible hmax hmin
    exact isNash_zeroSum_of_lpOptimal hx_opt hy_opt
  obtain ⟨_, _, h73_lt, _, _⟩ := approxNash_milestone_chain
  refine ⟨fun hbad => ?_, (isApproxNash_bbmRefineRat ratTightSwapMatA ratTightSwapMatB hA hB
    hzs).mono h73_lt.le⟩
  obtain ⟨-, ⟨_, hbr₂⟩⟩ := isApproxNash_iff_pure.1 hbad
  have h1 := hbr₂ 1
  rw [payoff₂_eq_dotProduct] at h1
  simp only [vecMul, dotProduct, Fin.sum_univ_three, map_apply, Fin.isValue] at h1
  norm_num [ratTightSwapMatB] at h1

/-- Non-vacuity and soundness check on encoded `3 × 3` `ratTightCode`: the zero-sum equilibrium
`([1, 0, 0], [1, 0, 0])` fails `(3 / 8)`-Nash (row regret `2 / 5 > 3 / 8`), whereas
`bbmRefineFromZeroSum` produces a verified `(3 / 8)`-approximate Nash equilibrium. -/
example :
    let ratTightCode : BimatrixCode :=
      { matA := [[0, 2 / 5, 0], [2 / 5, 0, 0], [2 / 5, 1, 0]]
        matB := [[0, 2 / 5, 0], [2 / 5, 1, 0], [2 / 5, 0, 0]] }
    let inp : BimatrixZeroSumInput :=
      { code := ratTightCode, zeroSumEq := { x := [1, 0, 0], y := [1, 0, 0] } }
    ¬ ratTightCode.toGame.IsApproxNash (3 / 8)
        (strategyVec inp.zeroSumEq.x) (strategyVec inp.zeroSumEq.y) ∧
      ratTightCode.toGame.IsApproxNash (3 / 8)
        (strategyVec (bbmRefineFromZeroSum inp).x)
        (strategyVec (bbmRefineFromZeroSum inp).y) := by
  let ratTightCode : BimatrixCode :=
    { matA := [[0, 2 / 5, 0], [2 / 5, 0, 0], [2 / 5, 1, 0]]
      matB := [[0, 2 / 5, 0], [2 / 5, 1, 0], [2 / 5, 0, 0]] }
  let inp : BimatrixZeroSumInput :=
    { code := ratTightCode, zeroSumEq := { x := [1, 0, 0], y := [1, 0, 0] } }
  have hwf : ratTightCode.WellFormed :=
    (wellFormed_iff_wellFormedB ratTightCode).2 (by decide +kernel)
  have hA : ∀ i j, ratTightCode.toMatA i j ∈ Set.Icc (0 : ℚ) 1 := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [ratTightCode, toMatA, List.getD]
  have hB : ∀ i j, ratTightCode.toMatB i j ∈ Set.Icc (0 : ℚ) 1 := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [ratTightCode, toMatB, List.getD]
  have hall_nn : ∀ q ∈ ([1, 0, 0] : List ℚ), 0 ≤ q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  have hx_mix : IsMixedStrategy (strategyVec (n := ratTightCode.rows) inp.zeroSumEq.x) :=
    isMixedStrategy_strategyVec rfl hall_nn (by norm_num [inp])
  have hzs : ratTightCode.toGame.zeroSumDiff.IsNash
      (strategyVec inp.zeroSumEq.x) (strategyVec inp.zeroSumEq.y) := by
    obtain ⟨hx_opt, hy_opt⟩ := isMaximinOptimal_and_isMinimaxOptimal_of_feasible
      (⟨hx_mix, fun j => by
          change 0 ≤ ∑ i : Fin 3, strategyVec (n := 3) [1, 0, 0] i *
            ((ratTightCode.toMatA i j : ℝ) - (ratTightCode.toMatB i j : ℝ))
          fin_cases j <;>
            norm_num [Fin.sum_univ_three, strategyVec_apply, ratTightCode, toMatA, toMatB,
              List.getD]⟩ :
        IsMaximinFeasible (ratTightCode.toGame.A - ratTightCode.toGame.B)
          (strategyVec inp.zeroSumEq.x) 0)
      (⟨hx_mix, fun i => by
          change ∑ j : Fin 3, ((ratTightCode.toMatA i j : ℝ) - (ratTightCode.toMatB i j : ℝ)) *
            strategyVec (n := 3) [1, 0, 0] j ≤ 0
          fin_cases i <;>
            norm_num [Fin.sum_univ_three, strategyVec_apply, ratTightCode, toMatA, toMatB,
              List.getD]⟩ :
        IsMinimaxFeasible (ratTightCode.toGame.A - ratTightCode.toGame.B)
          (strategyVec inp.zeroSumEq.y) 0)
    exact isNash_zeroSum_of_lpOptimal hx_opt hy_opt
  refine ⟨fun hbad => ?_, ?_⟩
  · obtain ⟨⟨_, hbr₁⟩, -⟩ := isApproxNash_iff_pure.1 hbad
    have h1 := hbr₁ ⟨1, by decide⟩
    rw [payoff₁_eq_dotProduct] at h1
    change (∑ j : Fin 3, (ratTightCode.toMatA ⟨1, by decide⟩ j : ℝ) *
        strategyVec (n := 3) [1, 0, 0] j) ≤
      (∑ i : Fin 3, strategyVec (n := 3) [1, 0, 0] i *
        ∑ j : Fin 3, (ratTightCode.toMatA i j : ℝ) *
          strategyVec (n := 3) [1, 0, 0] j) + 3 / 8 at h1
    norm_num [Fin.sum_univ_three, strategyVec_apply, ratTightCode, toMatA, List.getD] at h1
  · obtain ⟨_, _, hout⟩ := bbmRefineFromZeroSum_isApproxNash (inp := inp) hwf hA hB rfl rfl hzs
    obtain ⟨_, _, h73_lt, _, _⟩ := approxNash_milestone_chain
    exact hout.mono h73_lt.le

/-! ### Section 3: Concrete `3 × 3` real tightness witnesses -/

/-- `dmpGoldenTightGame` admits a `(3 - √5) / 2`-approximate Nash equilibrium via
`exists_dmpGolden_isApproxNash` while failing `3 / 8` on every pure-switch profile; `bbmTightGame`
admits a `(1 / 2 - 1 / (3 * √6))`-approximate Nash equilibrium via `exists_bbm_isApproxNash`
(strictly below `3 / 8`), attains `maxRegret = bbmApproxBound`, and fails `1 / 3` on every
two-sided `(A - B)` mixture. -/
example :
    (∃ x y, dmpGoldenTightGame.IsApproxNash dmpGoldenBound x y) ∧
      (∀ δ : ℝ,
        ¬ dmpGoldenTightGame.IsApproxNash (3 / 8) (Pi.single 1 1) (mixPure δ (Pi.single 0 1) 1)) ∧
      (∃ x y, bbmTightGame.IsApproxNash (3 / 8) x y) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ δ : ℝ,
        ¬ bbmTightGame.IsApproxNash (1 / 3)
            (mixPure α (Pi.single 0 1) 1) (mixPure δ (Pi.single 0 1) 1)) ∧
      bbmTightGame.maxRegret
        (mixPure (1 - 1 / Real.sqrt 6) (Pi.single 0 1) 1)
        (mixPure ((1 - 1 / Real.sqrt 6) / 2) (Pi.single 0 1) 1) = bbmApproxBound := by
  obtain ⟨hAd, hBd, _, _⟩ := dmpGoldenTightGame_zeroSumDiff_isNash
  obtain ⟨_, _, xd, yd, _, _, _, hdmp⟩ := dmpGoldenTightGame.exists_dmpGolden_isApproxNash hAd hBd
  obtain ⟨hAb, hBb, _, _, _⟩ := bbmTightGame_zeroSumDiff_isNash
  obtain ⟨_, _, xb, yb, _, _, _, hbbm⟩ := bbmTightGame.exists_bbm_isApproxNash hAb hBb
  obtain ⟨_, hbbm_lt_73, h73_lt_38, h38_lt_dmp, _⟩ := approxNash_milestone_chain
  have h13 : (1 / 3 : ℝ) < bbmApproxBound := by
    have hs6 : (244 / 100 : ℝ) < Real.sqrt 6 := by
      have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      have hp : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
      by_contra! h
      nlinarith
    dsimp only [bbmApproxBound]
    have hdiv : 1 / (3 * Real.sqrt 6) < 1 / 6 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  exact ⟨⟨xd, yd, hdmp⟩,
    (not_isApproxNash_lt_dmpGoldenBound_pureSwitch h38_lt_dmp).2,
    ⟨xb, yb, hbbm.mono (hbbm_lt_73.trans h73_lt_38).le⟩,
    fun α hα δ => not_isApproxNash_lt_bbmApproxBound_bbmTightGame hα h13,
    isApproxNash_bbmApproxBound_bbmTightGame.2⟩

end CslibFrontierTests.GameTheory.Bimatrix.ApproxNashSupportSearch
