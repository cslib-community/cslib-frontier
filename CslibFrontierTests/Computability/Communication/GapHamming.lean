/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.GapHamming
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Client tests for `CslibFrontier.Computability.Communication.GapHamming`

Strict-`module` concrete witnesses exercising every public declaration in
`CslibFrontier.Computability.Communication.GapHamming`: `signInner`, `GapHammingRel`,
`GapOrthRel`, `sum_exp_subspace_proj_le`, rectangle anti-concentration and corruption, canonical
one-way and multi-pass streaming bridges, and unconditional interactive communication and
multi-pass streaming lower bounds.
-/

namespace CslibFrontierTests.Communication.GapHamming

open Cslib Cslib.Communication Cslib.Probability Cslib.Streaming Finset

/-! ### 1. Concrete `signInner`, `GapHammingRel`, and `GapOrthRel` witnesses -/

example :
    let a : BitString 4 := fun i => decide (i.val < 2)
    let b : BitString 4 := fun i => decide (i.val < 3)
    signInner a a = 4 ∧ signInner a b = 2 ∧ signInner b a = 2 ∧
      signInner (fun i => !a i) a = -4 ∧
      signInner a b = (4 : ℤ) - 2 * (hammingDist a b : ℤ) := by
  intro a b
  refine ⟨by decide, by decide, ?_, ?_, signInner_eq_sub_two_mul_hammingDist a b⟩
  · rw [signInner_comm]
    decide
  · rw [signInner_not_left]
    decide

example :
    let a : BitString 4 := fun i => decide (i.val < 2)
    GapHammingRel 4 1 a a true ∧ GapHammingRel 4 2 a a true := by
  intro a
  have h1 : GapHammingRel 4 1 a a true := by
    refine ⟨fun _ => rfl, fun h => ?_⟩
    simp only [hammingDist_self, Nat.cast_zero] at h
    linarith
  exact ⟨h1, gapHammingRel_mono (by norm_num : (1 : ℝ) ≤ 2) h1⟩

example :
    let a : BitString 4 := fun i => decide (i.val < 2)
    GapHammingRel 4 1 a (fun i => !a i) false := by
  intro a
  refine ⟨fun h => ?_, fun _ => rfl⟩
  have hd : hammingDist a (fun i => !a i) = 4 := by decide
  rw [hd] at h
  norm_num at h

/-- Inputs strictly inside the gap `(n / 2 - g, n / 2 + g)` accept both `true` and `false`. -/
example :
    let a : BitString 4 := fun i => decide (i.val < 2)
    let b : BitString 4 := fun i => decide (i.val < 3)
    GapHammingRel 4 2 a b true ∧ GapHammingRel 4 2 a b false := by
  intro a b
  have hd : hammingDist a b = 1 := by decide
  refine ⟨⟨fun _ => rfl, fun h => by rw [hd] at h; norm_num at h⟩,
    ⟨fun h => by rw [hd] at h; norm_num at h, fun _ => rfl⟩⟩

example :
    let a : BitString 4 := fun i => decide (i.val < 2)
    let b : BitString 4 := fun i => decide (i.val < 3)
    GapOrthRel 4 2 3 a b true := by
  intro a b
  have hs : signInner a b = 2 := by decide
  refine ⟨fun _ => rfl, fun h => by rw [hs] at h; norm_num at h⟩

/-! ### 2. Concrete bridge to `SolvesOneWayGapHamming`, projection, and rectangle bounds -/

/-- Realizable 2-bit deterministic one-way solver for `GHD_2` at gap `g = 1` and error `0`,
bridged via `PublicCoin.ecomplexity_gapHamming_le_of_solvesOneWayGapHamming`. -/
example : PublicCoin.ecomplexity 0 (GapHammingRel 2 1) Set.univ Set.univ ≤ 3 := by
  let ν : PMF ((BitString 2 → BitString 2) × (BitString 2 → BitString 2 → Bool)) :=
    PMF.pure (id, fun u v => decide (hammingDist u v = 0))
  have hν : SolvesOneWayGapHamming ν 1 0 := by
    constructor
    · intro u v hle
      dsimp only [ν]
      rw [PMF.toOuterMeasure_pure_apply]
      have hd : hammingDist u v = 0 := by
        have h0 : (hammingDist u v : ℝ) ≤ 0 := by linarith
        exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
      simp [hammingDist_eq_zero.mp hd]
    · intro u v hge
      dsimp only [ν]
      rw [PMF.toOuterMeasure_pure_apply]
      have hne : u ≠ v := by
        rintro rfl
        simp only [hammingDist_self, Nat.cast_zero] at hge
        linarith
      simp [hne]
  exact PublicCoin.ecomplexity_gapHamming_le_of_solvesOneWayGapHamming
    (by norm_num) le_rfl ν hν

/-- Trivial subspace (`V = ⊥`) instantiation of `sum_exp_subspace_proj_le`. -/
example :
    (∑ x : BitString 2,
      Real.exp ((1 / 4 : ℝ) * ‖(⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).starProjection
        (WithLp.toLp 2 (fun i => if x i then (1 : ℝ) else -1))‖ ^ 2)) ≤
      (2 : ℝ) ^ 2 * ((Real.sqrt (1 - 2 * (1 / 4 : ℝ)))⁻¹) ^
        Module.finrank ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
  sum_exp_subspace_proj_le (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
    (by norm_num) (by norm_num)

/-- Concrete empty-rectangle witness for `card_mul_card_le_of_almost_orthogonal` at `n = 256`. -/
example :
    (#(∅ : Finset (BitString 256)) : ℝ) * (#(∅ : Finset (BitString 256)) : ℝ) ≤
      2 * (4 : ℝ) ^ 256 * Real.exp (-(256 : ℝ) / 500000) :=
  card_mul_card_le_of_almost_orthogonal (n := 256) le_rfl ∅ ∅ (by simp)

/-- Concrete empty-rectangle witness for `gapOrth_rectangle_corrupted` at `n = 256`. -/
example :
    (1 / 1000000 : ℝ) *
        ∑ x ∈ (∅ : Finset (BitString 256)), ∑ y ∈ (∅ : Finset (BitString 256)),
          (if |(signInner x y : ℝ)| ≤ Real.sqrt (256 : ℕ) / 8 then
            ((PMF.uniformOfFintype (BitString 256 × BitString 256)) (x, y)).toReal else 0) ≤
      (∑ x ∈ (∅ : Finset (BitString 256)), ∑ y ∈ (∅ : Finset (BitString 256)),
        if Real.sqrt (256 : ℕ) / 4 < |(signInner x y : ℝ)| then
          ((PMF.uniformOfFintype (BitString 256 × BitString 256)) (x, y)).toReal else 0) +
      2 * Real.exp (-(256 : ℝ) / 500000) :=
  gapOrth_rectangle_corrupted (n := 256) le_rfl ∅ ∅

/-! ### 3. Unconditional interactive & multi-pass streaming lower-bound witnesses -/

/-- Unconditional lower bound `1 ≤ R_{1/3}(GAPORT_{11500001})`. -/
example :
    (1 : ℕ∞) ≤
      PublicCoin.ecomplexity (1 / 3)
        (GapOrthRel 11500001 (Real.sqrt (11500001 : ℕ) / 8) (Real.sqrt (11500001 : ℕ) / 4))
        Set.univ Set.univ := by
  have h := PublicCoin.le_mul_ecomplexity_gapOrth_add 11500001
  by_contra hlt
  push Not at hlt
  have h0 : PublicCoin.ecomplexity (1 / 3)
      (GapOrthRel 11500001 (Real.sqrt (11500001 : ℕ) / 8) (Real.sqrt (11500001 : ℕ) / 4))
      Set.univ Set.univ = 0 := Order.lt_one_iff.mp hlt
  rw [h0] at h
  have hnat : (11500001 : ℕ) ≤ 180000000 * 0 + 11500000 := by exact_mod_cast h
  omega

/-- Unconditional lower bound `1 ≤ R_{1/3}(GHD_{28750002501, √28750002501})`. -/
example :
    (1 : ℕ∞) ≤
      PublicCoin.ecomplexity (1 / 3)
        (GapHammingRel 28750002501 (Real.sqrt (28750002501 : ℕ))) Set.univ Set.univ := by
  have h := PublicCoin.le_mul_ecomplexity_gapHamming_add 28750002501
  by_contra hlt
  push Not at hlt
  have h0 : PublicCoin.ecomplexity (1 / 3)
      (GapHammingRel 28750002501 (Real.sqrt (28750002501 : ℕ))) Set.univ Set.univ = 0 :=
    Order.lt_one_iff.mp hlt
  rw [h0] at h
  have hnat : (28750002501 : ℕ) ≤ 32400000000000 * 0 + 28750002500 := by exact_mod_cast h
  omega

/-- Parametric lower bound at `N = 10 ^ 12`, `g = 2 * 10 ^ 6` rules out zero-bit protocols. -/
example :
    ¬PublicCoin.ecomplexity (1 / 3)
      (GapHammingRel (10 ^ 12) (2 * 10 ^ 6 : ℝ)) Set.univ Set.univ ≤ (0 : ℕ) := by
  intro h0
  have hsq : Real.sqrt ((10 ^ 12 : ℕ) : ℝ) ≤ (2 * 10 ^ 6 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hlb := PublicCoin.gapHamming_parametric_lower_bound hsq h0
  norm_num at hlb

/-- Normalized gap-`2 √N` lower bound at `N = 10 ^ 12` rules out zero-bit protocols. -/
example :
    ¬PublicCoin.ecomplexity (1 / 3)
      (GapHammingRel (10 ^ 12) (2 * Real.sqrt (10 ^ 12 : ℕ))) Set.univ Set.univ ≤ (0 : ℕ) := by
  intro h0
  have hlb := PublicCoin.gapHamming_normalized_gap_lower_bound (N := 10 ^ 12) (c := 0) (t := 2)
    (by norm_num) h0
  norm_num at hlb

/-- Exact 1-pass `F₀` algorithm on `Fin 2 × Bool` storing the 4-bit indicator of seen elements,
yielding `R_0(GHD_{2, 1}) ≤ 5` via `ecomplexity_gapHamming_le_of_multiPass_freqMoment`. -/
example : PublicCoin.ecomplexity 0 (GapHammingRel 2 1) Set.univ Set.univ ≤ 5 := by
  let A : MultiPass (Fin 2 × Bool → Bool) (Fin 2 × Bool) ℝ :=
    { init := fun _ => false
      update := fun s x y => s y || decide (y = x)
      output := fun s => (Finset.univ.filter fun y => s y = true).card
      endPass := id }
  have hstate : ∀ (q : Fin 2 × Bool → Bool) (s : List (Fin 2 × Bool)) (y : Fin 2 × Bool),
      A.stateFrom q s y = (q y || decide (y ∈ s)) := by
    intro q s y
    induction s generalizing q with
    | nil => simp [Algorithm.stateFrom]
    | cons a t ih =>
        change A.stateFrom (A.update q a) t y = (q y || decide (y ∈ a :: t))
        rw [ih]
        simp only [A, List.mem_cons]
        cases q y <;> by_cases hya : y = a <;> by_cases hyt : y ∈ t <;> simp [hya, hyt]
  let μ : MultiPass.Randomized (Fin 2 × Bool → Bool) (Fin 2 × Bool) ℝ := PMF.pure A
  have hsol : μ.Solves 1 0
      (fun s ans => |ans - freqMoment 0 s| ≤ 0 * freqMoment 0 s) (2 * 2) := by
    intro s _
    dsimp only [μ, MultiPass.Randomized.errorProb]
    rw [PMF.toOuterMeasure_pure_apply]
    have hrun : A.run 1 s = (freqMoment 0 s : ℝ) := by
      rw [freqMoment_zero]
      simp only [MultiPass.run, MultiPass.passes_succ, MultiPass.passes_zero, MultiPass.pass, A,
        id]
      congr 1
      refine congrArg Finset.card ?_
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
      rw [hstate (fun _ => false) s y]
      simp
    simp [hrun]
  have hspace : μ.SpaceLE 1 (2 * 2) 4 := by
    intro B hB
    rw [PMF.mem_support_pure_iff] at hB
    subst hB
    refine ⟨fun q i => q (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1)), ?_⟩
    intro q₁ _ q₂ _ h
    funext ⟨a, b⟩
    have hi := congrFun h ⟨2 * a.val + if b then 1 else 0, by cases b <;> simp <;> omega⟩
    cases b <;> simpa [Nat.mul_add_div, Nat.add_mod] using hi
  simpa using PublicCoin.ecomplexity_gapHamming_le_of_multiPass_freqMoment (N := 2) (p := 1)
    (b := 4) (k := 0) (ε := 0) (g := 1) (δ := 0) one_pos (by decide) le_rfl (by norm_num)
    (by norm_num) μ hsol hspace

/-- Multi-pass `F₂` lower bound at `p = 2, ε = 1 / 10 ^ 8, M = 2 * 10 ^ 15` rules out `0`-bit
algorithms. -/
example {σ : Type*} :
    ¬∃ μ : MultiPass.Randomized σ (Fin (2 * 10 ^ 15)) ℝ,
      μ.Solves 2 (1 / 3)
        (fun s ans => |ans - freqMoment 2 s| ≤ (1 / 10 ^ 8 : ℝ) * freqMoment 2 s)
        (2 * 10 ^ 15) ∧
      μ.SpaceLE 2 (2 * 10 ^ 15) 0 := by
  rintro ⟨μ, hsol, hspace⟩
  have hlb := MultiPass.inv_sq_le_of_approx_freqMoment_one_third
    (M := 2 * 10 ^ 15) (p := 2) (b := 0) (k := 2) (ε := 1 / 10 ^ 8)
    (by omega) (by decide) (by norm_num) (by norm_num) μ hsol hspace
  norm_num at hlb

/-- Multi-pass distinct-elements lower bound at `p = 1, ε = 1 / 10 ^ 8, M = 2 * 10 ^ 15` rules out
`0`-bit algorithms. -/
example {σ : Type*} :
    ¬∃ μ : MultiPass.Randomized σ (Fin (2 * 10 ^ 15)) ℝ,
      μ.Solves 1 (1 / 3)
        (fun s ans => |ans - s.toFinset.card| ≤ (1 / 10 ^ 8 : ℝ) * s.toFinset.card)
        (2 * 10 ^ 15) ∧
      μ.SpaceLE 1 (2 * 10 ^ 15) 0 := by
  rintro ⟨μ, hsol, hspace⟩
  have hlb := MultiPass.inv_sq_le_of_approx_distinctElements_one_third
    (M := 2 * 10 ^ 15) (p := 1) (b := 0) (ε := 1 / 10 ^ 8)
    one_pos (by norm_num) (by norm_num) μ hsol hspace
  norm_num at hlb

/-- Concrete large-`ε` (`ε = 1 > 1 / 2`) witness with no abstract hypotheses exercising
`MultiPass.inv_sq_le_of_approx_distinctElements_one_third` without any upper bound on `ε`. -/
example :
    1 / (10 * (1 : ℝ) ^ 2) ≤
      32400000000000 * (((2 * 1 - 1) * 0 + 1 : ℕ) : ℝ) + 28750002501 := by
  let A : MultiPass Unit (Fin 1) ℝ :=
    { init := (), update := fun _ _ => (), output := fun _ => 0, endPass := id }
  have hsol : MultiPass.Randomized.Solves (PMF.pure A) 1 (1 / 3)
      (fun s ans => |ans - s.toFinset.card| ≤ (1 : ℝ) * s.toFinset.card) 1 := by
    intro s _
    dsimp only [MultiPass.Randomized.errorProb]
    rw [PMF.toOuterMeasure_pure_apply]
    simp [A, MultiPass.run]
  have hsp : MultiPass.Randomized.SpaceLE (PMF.pure A) 1 1 0 := by
    intro B hB
    rw [PMF.mem_support_pure_iff] at hB
    subst hB
    exact ⟨fun _ => Fin.elim0, fun _ _ _ _ _ => rfl⟩
  exact MultiPass.inv_sq_le_of_approx_distinctElements_one_third (M := 1) (p := 1) (b := 0)
    (ε := 1) one_pos (by norm_num) (by norm_num) (PMF.pure A) hsol hsp

end CslibFrontierTests.Communication.GapHamming
