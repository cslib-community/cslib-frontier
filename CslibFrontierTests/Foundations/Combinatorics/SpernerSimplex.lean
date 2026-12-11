/-
Copyright (c) 2026 Samuel Schlesinger, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Nick L. Leppelmeier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.Sperner.Simplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Classical `d`-simplex Sperner lemma: checked instances and boundary sharpness

Exercises `Cslib.Sperner.Simplex.odd_card_isRainbow` and `Cslib.Sperner.Simplex.exists_isRainbow`
on concrete barycentric subdivisions in dimensions `0` through `3`, checks concrete rainbow
simplices and barycentric coordinates (`vertex_eq`, `vertex_diff_le_one`, `cumToBary`), and
verifies boundary counterexamples showing that neither `IsSpernerColoring` nor `1 ≤ N` can be
dropped.
-/

namespace CslibFrontierTests.Foundations.Combinatorics.SpernerSimplex

open Cslib.Sperner.Simplex

/-- Dimension `0`, `N = 3` Sperner coloring: every `v : Fin 1 → ℕ` summing to `3` has
`v 0 ≠ 0`. -/
private def c0 (_v : Fin 1 → ℕ) : Fin 1 := 0

private lemma c0_isSperner : IsSpernerColoring 0 3 c0 := by
  intro v hsum
  simp at hsum
  simp [c0, hsum]

example : Odd ((allKuhnSimplices 0 3).filter (KuhnSimplex.IsRainbow c0)).card :=
  odd_card_isRainbow 0 (by norm_num) c0 c0_isSperner

example : ∃ σ : KuhnSimplex 0 3, σ.IsRainbow c0 :=
  exists_isRainbow 0 (by norm_num) c0 c0_isSperner

/-- Dimension `1`, `N = 2` Sperner coloring: left vertex `[0, 2]` gets `1`, interior `[1, 1]` gets
`0`, right vertex `[2, 0]` gets `0`. -/
private def c1 (v : Fin 2 → ℕ) : Fin 2 :=
  if v 0 = 0 then 1 else 0

private lemma c1_isSperner : IsSpernerColoring 1 2 c1 := by
  intro v hsum
  have hv : v 0 + v 1 = 2 := by
    change ∑ i : Fin 2, v i = 2 at hsum
    rwa [Fin.sum_univ_two] at hsum
  have hv0 : v 0 ≤ 2 := by omega
  interval_cases h0 : v 0 <;> simp [c1, h0]
  omega

example : Odd ((allKuhnSimplices 1 2).filter (KuhnSimplex.IsRainbow c1)).card :=
  odd_card_isRainbow 1 (by norm_num) c1 c1_isSperner

example : ∃ σ : KuhnSimplex 1 2, σ.IsRainbow c1 :=
  exists_isRainbow 1 (by norm_num) c1 c1_isSperner

/-- Concrete rainbow `1`-simplex for `c1`: base `[0]`, vertices `[0, 2]` (colour `1`) and `[1, 1]`
(colour `0`). -/
private def σ1 : KuhnSimplex 1 2 where
  base := ![0]
  perm := Equiv.refl _
  mono a b _ := by rw [Fin.eq_zero a, Fin.eq_zero b]
  lt_N j := by fin_cases j; norm_num
  tie _ hj _ := by omega

example : σ1.IsRainbow c1 := by
  have hv0 : σ1.vertex 0 = ![0, 2] := by
    ext i
    rw [KuhnSimplex.vertex_eq]
    fin_cases i <;> dsimp only
    · simp [cumToBary_zero, KuhnSimplex.cumVertex_apply, σ1]
    · change cumToBary 2 (σ1.cumVertex 0) (Fin.last 1) = ![0, 2] (Fin.last 1)
      rw [cumToBary_last]
      simp [KuhnSimplex.cumVertex_apply, σ1]
  have hv1 : σ1.vertex 1 = ![1, 1] := by
    ext i
    rw [KuhnSimplex.vertex_eq]
    fin_cases i <;> dsimp only
    · simp [cumToBary_zero, KuhnSimplex.cumVertex_apply, σ1]
    · change cumToBary 2 (σ1.cumVertex 1) (Fin.last 1) = ![1, 1] (Fin.last 1)
      rw [cumToBary_last]
      simp [KuhnSimplex.cumVertex_apply, σ1]
  refine ⟨fun a b hab => ?_, fun y => ?_⟩
  · fin_cases a <;> fin_cases b <;> simp_all [c1]
  · fin_cases y
    · exact ⟨1, by simp [hv1, c1]⟩
    · exact ⟨0, by simp [hv0, c1]⟩

/-- Dimension `2`, `N = 2` classical Sperner coloring: chooses the least coordinate index `i` with
`v i ≠ 0` (when `∑ i, v i = 2`), so every vertex receives a nonzero coordinate. -/
private def c2 (v : Fin 3 → ℕ) : Fin 3 :=
  if v 0 ≠ 0 then 0 else if v 1 ≠ 0 then 1 else 2

private lemma c2_isSperner : IsSpernerColoring 2 2 c2 := by
  intro v hsum
  have hv : v 0 + v 1 + v 2 = 2 := by
    change ∑ i : Fin 3, v i = 2 at hsum
    rw [Fin.sum_univ_three] at hsum
    omega
  by_cases h0 : v 0 = 0
  · by_cases h1 : v 1 = 0
    · have h2 : v 2 ≠ 0 := by omega
      simp [c2, h0, h1, h2]
    · simp [c2, h0, h1]
  · simp [c2, h0]

example : Odd ((allKuhnSimplices 2 2).filter (KuhnSimplex.IsRainbow c2)).card :=
  odd_card_isRainbow 2 (by norm_num) c2 c2_isSperner

example : ∃ σ : KuhnSimplex 2 2, σ.IsRainbow c2 :=
  exists_isRainbow 2 (by norm_num) c2 c2_isSperner

/-- Concrete rainbow `2`-simplex for `c2`: base `![0, 0]` with `perm = Equiv.swap 0 1`, whose
vertices `[0, 0, 2]`, `[0, 1, 1]`, `[1, 0, 1]` carry colours `2, 1, 0`. -/
private def σ2 : KuhnSimplex 2 2 where
  base := ![0, 0]
  perm := Equiv.swap 0 1
  mono a b hab := by fin_cases a <;> fin_cases b <;> simp_all
  lt_N j := by fin_cases j <;> simp
  tie j hj _ := by
    have : j = 0 := by omega
    subst this
    decide +revert

example : σ2.IsRainbow c2 := by
  have hv0 : σ2.vertex 0 = ![0, 0, 2] := by
    ext i
    rw [KuhnSimplex.vertex_eq]
    fin_cases i <;> dsimp only
    · simp [cumToBary_zero, KuhnSimplex.cumVertex_apply, σ2]
    · exact (cumToBary_succ_castSucc _ 0).trans (by
        simp [KuhnSimplex.cumVertex_apply, σ2])
    · change cumToBary 2 (σ2.cumVertex 0) (Fin.last 2) = ![0, 0, 2] (Fin.last 2)
      rw [cumToBary_last]
      simp [KuhnSimplex.cumVertex_apply, σ2]
  have hv1 : σ2.vertex 1 = ![0, 1, 1] := by
    ext i
    rw [KuhnSimplex.vertex_eq]
    fin_cases i <;> dsimp only
    · simp [cumToBary_zero, KuhnSimplex.cumVertex_apply, σ2]
    · exact (cumToBary_succ_castSucc _ 0).trans (by
        simp [KuhnSimplex.cumVertex_apply, σ2])
    · change cumToBary 2 (σ2.cumVertex 1) (Fin.last 2) = ![0, 1, 1] (Fin.last 2)
      rw [cumToBary_last]
      simp [KuhnSimplex.cumVertex_apply, σ2]
  have hv2 : σ2.vertex 2 = ![1, 0, 1] := by
    ext i
    rw [KuhnSimplex.vertex_eq]
    fin_cases i <;> dsimp only
    · simp [cumToBary_zero, KuhnSimplex.cumVertex_apply, σ2]
    · exact (cumToBary_succ_castSucc _ 0).trans (by
        simp [KuhnSimplex.cumVertex_apply, σ2])
    · change cumToBary 2 (σ2.cumVertex 2) (Fin.last 2) = ![1, 0, 1] (Fin.last 2)
      rw [cumToBary_last]
      simp [KuhnSimplex.cumVertex_apply, σ2]
  refine ⟨fun a b hab => ?_, fun y => ?_⟩
  · fin_cases a <;> fin_cases b <;> simp_all [c2]
  · fin_cases y
    · exact ⟨2, by simp [hv2, c2]⟩
    · exact ⟨1, by simp [hv1, c2]⟩
    · exact ⟨0, by simp [hv0, c2]⟩

/-- Coordinatewise vertex difference bound on the concrete `2`-simplex `σ2`. -/
example :
    |((σ2.vertex 0 2 : ℤ) - (σ2.vertex 1 2 : ℤ))| ≤ 1 ∧
      |((σ2.vertex 0 1 : ℤ) - (σ2.vertex 2 1 : ℤ))| ≤ 1 :=
  ⟨σ2.vertex_diff_le_one 0 1 2, σ2.vertex_diff_le_one 0 2 1⟩

/-- Dimension `3`, `N = 2` classical Sperner coloring: least nonzero coordinate. -/
private def c3 (v : Fin 4 → ℕ) : Fin 4 :=
  if v 0 ≠ 0 then 0 else if v 1 ≠ 0 then 1 else if v 2 ≠ 0 then 2 else 3

private lemma c3_isSperner : IsSpernerColoring 3 2 c3 := by
  intro v hsum
  have hv : v 0 + v 1 + v 2 + v 3 = 2 := by
    change ∑ i : Fin 4, v i = 2 at hsum
    rw [Fin.sum_univ_four] at hsum
    omega
  by_cases h0 : v 0 = 0
  · by_cases h1 : v 1 = 0
    · by_cases h2 : v 2 = 0
      · have h3 : v 3 ≠ 0 := by omega
        simp [c3, h0, h1, h2, h3]
      · simp [c3, h0, h1, h2]
    · simp [c3, h0, h1]
  · simp [c3, h0]

example : Odd ((allKuhnSimplices 3 2).filter (KuhnSimplex.IsRainbow c3)).card :=
  odd_card_isRainbow 3 (by norm_num) c3 c3_isSperner

example : ∃ σ : KuhnSimplex 3 2, σ.IsRainbow c3 :=
  exists_isRainbow 3 (by norm_num) c3 c3_isSperner

/-- Non-Sperner boundary coloring fails `IsSpernerColoring` (`v = ![0, 2]` colored `0` where
`v 0 = 0`), and indeed admits zero rainbow `1`-simplices. -/
private def cBad (_v : Fin 2 → ℕ) : Fin 2 := 0

example : ¬ IsSpernerColoring 1 2 cBad := by
  intro h
  have := h ![0, 2] (by simp)
  simp [cBad] at this

example : ((allKuhnSimplices 1 2).filter (KuhnSimplex.IsRainbow cBad)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ hrb
  obtain ⟨k, hk⟩ := hrb.2 1
  simp [cBad] at hk

/-- `1 ≤ N` is essential: for `N = 0`, no coloring satisfies `IsSpernerColoring d 0`. -/
example (d : ℕ) (c : (Fin (d + 1) → ℕ) → Fin (d + 1)) : ¬ IsSpernerColoring d 0 c := by
  intro h
  exact h (fun _ => 0) (by simp) rfl

end CslibFrontierTests.Foundations.Combinatorics.SpernerSimplex
