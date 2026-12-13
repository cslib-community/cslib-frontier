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

Strict-`module` concrete witnesses exercising `Cslib.BitString.signInner`, `GapHammingRel`,
`GapOrthRel`, `sum_exp_subspace_proj_le`, the canonical multi-pass streaming bridge, and the
unconditional interactive communication and multi-pass streaming lower bounds.
-/

namespace CslibFrontierTests.Communication.GapHamming

open Cslib Cslib.BitString Cslib.Communication Cslib.Probability Cslib.Streaming Finset

/-! ### 1. Concrete `signInner`, `GapHammingRel`, `GapOrthRel`, and projection witnesses -/

example :
    let a : BitString 4 := fun i => decide (i.val < 2)
    let b : BitString 4 := fun i => decide (i.val < 3)
    signInner a a = 4 ∧ signInner a b = 2 ∧ signInner b a = 2 ∧
      signInner (fun i => !a i) a = -4 ∧
      signInner a b = (4 : ℤ) - 2 * (hammingDist a b : ℤ) ∧
      (signInner a b : ℝ) = ∑ i : Fin 4, signVal (a i) * signVal (b i) := by
  intro a b
  refine ⟨by decide, by decide, ?_, ?_, ?_, signInner_cast_eq_sum_signVal a b⟩
  · rw [signInner_comm]
    decide
  · rw [signInner_not_left]
    decide
  · simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      signInner_eq_card_sub_two_mul_hammingDist a b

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
  refine ⟨⟨fun _ => rfl, fun h => ?_⟩, ⟨fun h => ?_, fun _ => rfl⟩⟩
  · rw [hd] at h
    norm_num at h
  · rw [hd] at h
    norm_num at h

example :
    let a : BitString 4 := fun i => decide (i.val < 2)
    let b : BitString 4 := fun i => decide (i.val < 3)
    GapOrthRel 4 2 3 a b true := by
  intro a b
  have hs : signInner a b = 2 := by decide
  refine ⟨fun _ => rfl, fun h => ?_⟩
  rw [hs] at h
  norm_num at h

/-- Non-degenerate 1D subspace (`V = ℝ ∙ e₀`) witness for `sum_exp_subspace_proj_le`:
every `signWord x` (`x : BitString 2`) projects onto `±e₀` with squared norm `1`, yielding
`4 * exp (1 / 4) ≤ 4 * (√(1 / 2))⁻¹`. -/
example : (4 : ℝ) * Real.exp (1 / 4) ≤ (4 : ℝ) * (Real.sqrt (1 / 2))⁻¹ := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e0}
  have he0 : ‖e0‖ = 1 := by
    simp [e0]
  have hdim : Module.finrank ℝ V = 1 :=
    finrank_span_singleton (by
      intro h0
      rw [h0, norm_zero] at he0
      norm_num at he0)
  have hproj (x : BitString 2) : ‖V.starProjection (signWord x)‖ ^ 2 = 1 := by
    rw [Submodule.starProjection_singleton, norm_smul, he0, mul_one, Real.norm_eq_abs, sq_abs]
    have hin : inner ℝ e0 (signWord x) = signVal (x 0) := by
      simp [e0, signWord, EuclideanSpace.inner_single_left]
    rw [hin]
    cases x 0 <;> norm_num
  have h := sum_exp_subspace_proj_le V (lam := 1 / 4) (by norm_num) (by norm_num)
  simp_rw [hproj, mul_one, hdim, pow_one, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num at h ⊢
  exact h

/-! ### 2. Multi-pass streaming bridge and concrete `ε = 1` witness -/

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
