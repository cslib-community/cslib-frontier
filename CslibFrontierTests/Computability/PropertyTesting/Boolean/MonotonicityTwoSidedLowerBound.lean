/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PropertyTesting.Boolean.MonotonicityAndHypergrid
import CslibFrontier.Computability.PropertyTesting.Boolean.MonotonicityTwoSidedLowerBound
import Mathlib.Tactic.NormNum

/-!
# Client tests for two-sided monotonicity testing lower bounds

Strict-`module` concrete non-vacuous witnesses for every public declaration in
`CslibFrontier.Computability.PropertyTesting.Boolean.MonotonicityTwoSidedLowerBound`:
- `TermFamily`, `truncUniqueTermDNF`, and `monotone_truncUniqueTermDNF_false` on `BitString 4`,
  plus an explicit violated pair of `truncUniqueTermDNF true`.
- `twoSided_nonadaptive_mono_lower`: concrete asymptotic query lower bound at `n = 2 ^ 74`
  (`8 ≤ Fintype.card Q`), boundary `n = 1` (`1 ≤ Fintype.card Q`), and concrete satisfiability of
  `hcomplete` + `hsound` via `(edgeTest (Fin 4)).repeatAll 768`.
- `twoSided_adaptive_mono_lower`: concrete asymptotic depth lower bound at `n = 2 ^ 70`
  (`3 ≤ μ.depth`) and concrete satisfiability of `hcomplete` + `hsound` via a deterministic
  exact-monotonicity decision tree on `BitString 2`.
-/

namespace CslibFrontierTests.PropertyTesting.Boolean.MonotonicityTwoSidedLowerBound

open Cslib Cslib.BitString

/-- YES instance `truncUniqueTermDNF false` on a concrete `TermFamily 4 1` is monotone. -/
example : Monotone (truncUniqueTermDNF false (⟨![![0], ![2]], ![1, 3]⟩ : TermFamily 4 1)) :=
  monotone_truncUniqueTermDNF_false (n := 4) (r := 1) ⟨![![0], ![2]], ![1, 3]⟩

/-- Concrete violated pair of `truncUniqueTermDNF true` on `TermFamily 4 1` (`x < y`, `f x = true`,
`f y = false`): only term `0` fires on both `x = ![true, false, false, false]` and
`y = ![true, true, false, false]`, flipping leader coordinate `1`. -/
example :
    let ω : TermFamily 4 1 := ⟨![![0], ![2]], ![1, 3]⟩
    (![true, false, false, false] : BitString 4) < ![true, true, false, false] ∧
    truncUniqueTermDNF true ω ![true, false, false, false] = true ∧
    truncUniqueTermDNF true ω ![true, true, false, false] = false := by
  intro ω
  have hsqrt : Nat.sqrt 4 = 2 := by
    have h1 : 2 ≤ Nat.sqrt 4 := Nat.le_sqrt.2 (by decide)
    have h2 : Nat.sqrt 4 < 3 := Nat.sqrt_lt.2 (by decide)
    omega
  refine ⟨lt_of_le_of_ne ?_ ?_, ?_, ?_⟩
  · intro i
    rcases i with ⟨_ | _ | _ | _ | _, hi⟩
    · simp
    · simp
    · simp
    · simp
    · omega
  · intro h
    have h1 := congrFun h 1
    simp at h1
  · unfold truncUniqueTermDNF
    rw [hsqrt]
    decide
  · unfold truncUniqueTermDNF
    rw [hsqrt]
    decide

/-- Concrete boundary `n = 1`: even on a 1-bit input, a two-sided monotonicity tester must make at
least `1` query (`1 ≤ Fintype.card Q`). -/
example {R Q : Type*} [Fintype R] [Nonempty R] [Fintype Q]
    (T : PCP.LocalTest (BitString 1) R Q Bool)
    (hcomplete : ∀ g : BitString 1 → Bool, Monotone g → (2 / 3 : ℝ) ≤ T.acceptProb g)
    (hsound : ∀ f : BitString 1 → Bool, (1 / 192 : ℝ) ≤ relDistMonotone f →
      T.acceptProb f ≤ 1 / 3) :
    1 ≤ Fintype.card Q := by
  have h := twoSided_nonadaptive_mono_lower T hcomplete hsound
  by_contra h0
  have hq : Fintype.card Q = 0 := by omega
  simp [hq] at h

/-- Concrete non-adaptive `Ω(n ^ (1 / 4))` query bound at `n = 2 ^ 74` (`8 ≤ Fintype.card Q`). -/
example {R Q : Type*} [Fintype R] [Nonempty R] [Fintype Q]
    (T : PCP.LocalTest (BitString (2 ^ 74)) R Q Bool)
    (hcomplete : ∀ g : BitString (2 ^ 74) → Bool, Monotone g → (2 / 3 : ℝ) ≤ T.acceptProb g)
    (hsound : ∀ f : BitString (2 ^ 74) → Bool, (1 / 192 : ℝ) ≤ relDistMonotone f →
      T.acceptProb f ≤ 1 / 3) :
    8 ≤ Fintype.card Q := by
  have h := twoSided_nonadaptive_mono_lower T hcomplete hsound
  by_contra hlt
  have hq : Fintype.card Q ≤ 7 := by omega
  have hpow : Fintype.card Q ^ 4 ≤ 7 ^ 4 := Nat.pow_le_pow_left hq 4
  have hbound : 2 ^ 62 * Fintype.card Q ^ 4 ≤ 2 ^ 62 * 7 ^ 4 := Nat.mul_le_mul_left _ hpow
  have hlt2 : 2 ^ 62 * 7 ^ 4 < 2 ^ 74 := by decide
  omega

/-- Non-vacuity witness for `twoSided_nonadaptive_mono_lower`: `(edgeTest (Fin 4)).repeatAll 768`
genuinely satisfies both `hcomplete` and `hsound` on `BitString 4`. -/
example : 4 ≤ 2 ^ 62 * Fintype.card (Fin 768 × Fin 2) ^ 4 := by
  refine twoSided_nonadaptive_mono_lower ((edgeTest (Fin 4)).repeatAll 768) ?_ ?_
  · intro g hg
    rw [acceptProb_repeatAll_edgeTest_of_monotone 768 hg]
    norm_num
  · intro f hf
    refine acceptProb_repeatAll_edgeTest_sharp_le_one_third (by norm_num) hf ?_
    rw [Fintype.card_fin]
    norm_num

/-- Concrete adaptive `Ω(log n)` depth bound at `n = 2 ^ k` for `k ≥ 70` (`3 ≤ μ.depth`). -/
example (k : ℕ) (hk : 70 ≤ k) (μ : RandomizedDecisionTree (BitString (2 ^ k)) Bool)
    (hcomplete : ∀ g : BitString (2 ^ k) → Bool, Monotone g →
      μ.errorProb (fun _ => true) g ≤ 1 / 3)
    (hsound : ∀ f : BitString (2 ^ k) → Bool, (1 / 192 : ℝ) ≤ relDistMonotone f →
      μ.errorProb (fun _ => false) f ≤ 1 / 3) :
    3 ≤ μ.depth := by
  have h := twoSided_adaptive_mono_lower μ hcomplete hsound
  have hlog : Nat.log 2 (2 ^ k) = k := Nat.log_pow (by decide) k
  rw [hlog] at h
  omega

/-- Non-vacuity witness for `twoSided_adaptive_mono_lower`: a deterministic decision tree deciding
`Monotone` on `BitString 2` satisfies both `hcomplete` and `hsound`. -/
example : ∃ μ : RandomizedDecisionTree (BitString 2) Bool,
    (∀ g : BitString 2 → Bool, Monotone g → μ.errorProb (fun _ => true) g ≤ 1 / 3) ∧
    (∀ f : BitString 2 → Bool, (1 / 192 : ℝ) ≤ relDistMonotone f →
      μ.errorProb (fun _ => false) f ≤ 1 / 3) ∧
    Nat.log 2 2 ≤ 4 * μ.depth + 61 := by
  classical
  obtain ⟨t, ht, _⟩ := DecisionTree.exists_computes_depth_eq_complexity
    (fun f : BitString 2 → Bool => decide (Monotone f))
  let μ : RandomizedDecisionTree (BitString 2) Bool := Convexity.StdSimplex.single t
  have hcomp : ∀ g : BitString 2 → Bool, Monotone g → μ.errorProb (fun _ => true) g ≤ 1 / 3 := by
    intro g hg
    have h0 : μ.errorProb (fun _ => true) g = 0 := by
      rw [RandomizedDecisionTree.errorProb_eq_zero_iff]
      intro u hu
      have hu' : u = t := by simpa [μ] using hu
      subst hu'
      simp [ht g, hg]
    rw [h0]
    norm_num
  have hsound : ∀ f : BitString 2 → Bool, (1 / 192 : ℝ) ≤ relDistMonotone f →
      μ.errorProb (fun _ => false) f ≤ 1 / 3 := by
    intro f hf
    have hnm : ¬ Monotone f := by
      intro hm
      rw [relDistMonotone_of_monotone hm] at hf
      norm_num at hf
    have h0 : μ.errorProb (fun _ => false) f = 0 := by
      rw [RandomizedDecisionTree.errorProb_eq_zero_iff]
      intro u hu
      have hu' : u = t := by simpa [μ] using hu
      subst hu'
      simp [ht f, hnm]
    rw [h0]
    norm_num
  exact ⟨μ, hcomp, hsound, twoSided_adaptive_mono_lower μ hcomp hsound⟩

end CslibFrontierTests.PropertyTesting.Boolean.MonotonicityTwoSidedLowerBound
