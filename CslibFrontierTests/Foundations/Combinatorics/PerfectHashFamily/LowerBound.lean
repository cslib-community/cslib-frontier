/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.PerfectHashFamily.LowerBound
import Mathlib.Tactic.NormNum

/-!
# Tests for Fredman–Komlós lower bounds on perfect hash families

Concrete tightness, boundary, and instantiation witnesses for
`CslibFrontier.Foundations.Combinatorics.PerfectHashFamily.LowerBound`:

* Tight `k = 2` separating-system witness on `Fin 4 → Fin 2` matching
  `fredman_komlos_separating_lower_bound` with equality (`log₂ 4 / log₂ 2 = 2`).
* Defined boundary (`|α| = k - 1`) witnesses for
  `descFactorial_div_pow_le_of_isPerfectHashFamily` and `fredman_komlos_separating_lower_bound`.
* Concrete instantiations of `volumetric_lower_bound_isPerfectHashFamily`,
  `fredman_komlos_triple_lower_bound`, `fredman_komlos_minimal_perfectHashFamily`,
  `fredman_komlos_perfectHashFamily_concrete`, and `fredman_komlos_minimal_description_bits`
  on `Cslib.perfectHashFamily`.
-/

namespace Cslib.Tests.PerfectHashFamilyLowerBound

/-- The two coordinate projections form a `2`-perfect hash family on `Fin 4 → Fin 2` of size `2`,
witnessing exact tightness of `fredman_komlos_separating_lower_bound` (`log₂ 4 / log₂ 2 = 2`). -/
example :
    let bitHi : Fin 4 → Fin 2 := fun x => ⟨x.val / 2, by omega⟩
    let bitLo : Fin 4 → Fin 2 := fun x => ⟨x.val % 2, by omega⟩
    IsPerfectHashFamily ({bitHi, bitLo} : Finset (Fin 4 → Fin 2)) 2 ∧
      ({bitHi, bitLo} : Finset (Fin 4 → Fin 2)).card = 2 ∧
      Real.logb 2 (Fintype.card (Fin 4) : ℝ) / Real.logb 2 (Fintype.card (Fin 2) : ℝ) ≤
        (({bitHi, bitLo} : Finset (Fin 4 → Fin 2)).card : ℝ) ∧
      Real.logb 2 (Fintype.card (Fin 4) : ℝ) / Real.logb 2 (Fintype.card (Fin 2) : ℝ) =
        (({bitHi, bitLo} : Finset (Fin 4 → Fin 2)).card : ℝ) := by
  intro bitHi bitLo
  have hne : bitHi ≠ bitLo := by
    intro h
    have h1 := congrArg Fin.val (congrFun h 1)
    dsimp only [bitHi, bitLo] at h1
    omega
  have injOf : ∀ {f : Fin 4 → Fin 2} {a b : Fin 4}, f a ≠ f b →
      Set.InjOn f ({a, b} : Finset (Fin 4)) := by
    intro f a b hfab x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact absurd hxy hfab
    · exact absurd hxy.symm hfab
    · rfl
  have hP : IsPerfectHashFamily ({bitHi, bitLo} : Finset (Fin 4 → Fin 2)) 2 := by
    intro S hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hS
    by_cases hhi : bitHi a ≠ bitHi b
    · exact ⟨bitHi, Finset.mem_insert_self _ _, injOf hhi⟩
    · push Not at hhi
      have hlo : bitLo a ≠ bitLo b := by
        intro hlo_eq
        apply hab
        ext
        have h1 : a.val / 2 = b.val / 2 := congrArg Fin.val hhi
        have h2 : a.val % 2 = b.val % 2 := congrArg Fin.val hlo_eq
        omega
      exact ⟨bitLo, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), injOf hlo⟩
  have hcard : ({bitHi, bitLo} : Finset (Fin 4 → Fin 2)).card = 2 := Finset.card_pair hne
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  refine ⟨hP, hcard, fredman_komlos_separating_lower_bound (by decide) hP, ?_⟩
  simp only [Fintype.card_fin, Nat.cast_ofNat, hcard, hlog4, hlog2, div_one]

/-- Defined boundary witness (`|α| = k - 1 = 1`): `descFactorial_div_pow_le_of_isPerfectHashFamily`
and `fredman_komlos_separating_lower_bound` hold at the threshold `Fin 1` without invoking `0 / 0`
or `log₂ 0`. -/
example :
    ((Fintype.card (Fin 1)).descFactorial 2 : ℝ) / (Fintype.card (Fin 1) : ℝ) ^ 2 ≤
      ((∅ : Finset (Fin 1 → Fin 2)).card : ℝ) *
        (((Fintype.card (Fin 2)).descFactorial 2 : ℝ) / (Fintype.card (Fin 2) : ℝ) ^ 2) ∧
    Real.logb 2 (Fintype.card (Fin 1) : ℝ) / Real.logb 2 (Fintype.card (Fin 2) : ℝ) ≤
      ((∅ : Finset (Fin 1 → Fin 2)).card : ℝ) := by
  have hP : IsPerfectHashFamily (∅ : Finset (Fin 1 → Fin 2)) 2 := by
    intro S hS
    have hle := Finset.card_le_univ S
    simp only [Fintype.card_fin] at hle
    omega
  exact ⟨descFactorial_div_pow_le_of_isPerfectHashFamily (by decide) hP,
    fredman_komlos_separating_lower_bound (by decide) hP⟩

/-- Concrete volumetric and triple (`k = 3`, `b = 3`) bounds on `perfectHashFamily 10 3`. -/
example :
    ((10 : ℕ).choose 3 : ℝ) ≤
      ((perfectHashFamily 10 3).card : ℝ) * (((3 : ℕ).choose 3 : ℝ) * ((10 : ℝ) / 3) ^ 3) ∧
    (3 / 2 : ℝ) * ((9 : ℝ) / 10) * Real.logb 2 (9 : ℝ) ≤ ((perfectHashFamily 10 3).card : ℝ) := by
  have hP := isPerfectHashFamily_perfectHashFamily 10 3 (by decide)
  refine ⟨?_, ?_⟩
  · simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      volumetric_lower_bound_isPerfectHashFamily (by decide) hP
  · simpa only [Fintype.card_fin, Nat.reduceSub, Nat.cast_ofNat] using
      fredman_komlos_triple_lower_bound (by decide) (Fintype.card_fin 3) hP

/-- Exact minimal Fredman–Komlós bound instantiated on `perfectHashFamily 20 4`. -/
example :
    (((20 : ℕ).descFactorial 3 : ℝ) / (20 : ℝ) ^ 3) * ((4 : ℝ) ^ 3 / ((4 : ℕ).factorial : ℝ)) *
        Real.logb 2 (18 : ℝ) ≤
      ((perfectHashFamily 20 4).card : ℝ) := by
  have h := fredman_komlos_minimal_perfectHashFamily (k := 4) (by decide) (by decide)
    (Fintype.card_fin 4) (isPerfectHashFamily_perfectHashFamily 20 4 (by decide))
  simpa only [Fintype.card_fin, Nat.reduceSub, Nat.cast_ofNat] using h

/-- Concrete exponential-in-`k`, logarithmic-in-`n` lower bound on `perfectHashFamily 100 3`. -/
example :
    Real.exp (2 : ℝ) / 18 * Real.logb 2 (99 : ℝ) ≤ ((perfectHashFamily 100 3).card : ℝ) := by
  have h := fredman_komlos_perfectHashFamily_concrete (n := 100) (k := 3) (by decide) (by decide)
  norm_num at h ⊢
  exact h

/-- Concrete description-length lower bound on `perfectHashFamily 1000 5`. -/
example :
    ((5 : ℝ) - 1) * Real.logb 2 (Real.exp 1) - Real.logb 2 (2 * (5 : ℝ) ^ 2) +
        Real.logb 2 (Real.logb 2 (997 : ℝ)) ≤
      Real.logb 2 ((perfectHashFamily 1000 5).card : ℝ) := by
  have h := fredman_komlos_minimal_description_bits (α := Fin 1000) (β := Fin 5) (k := 5)
    (by decide) (Fintype.card_fin 5) (by simp)
    (isPerfectHashFamily_perfectHashFamily 1000 5 (by decide))
  simpa only [Fintype.card_fin, Nat.reduceSub, Nat.cast_ofNat] using h

end Cslib.Tests.PerfectHashFamilyLowerBound
