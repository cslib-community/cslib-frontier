/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Boolean.Unbounded.BazziRazborovDNF
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.Unbounded.BazziRazborovDNF`

Concrete closed non-vacuity witnesses in the genuine sub-ambient regime (`t < n`, `D < n`), exact
evaluations of the degree schedules `razborovWidthDeg` and `razborovDeg`, and witness checks for all
six public declarations: `Cslib.Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_dnf_le`,
`Cslib.Circuits.Boolean.Unbounded.razborovWidthDeg`, `Cslib.Circuits.Boolean.Unbounded.razborovDeg`,
`Cslib.Circuits.Boolean.Unbounded.isGapSandwiched_dnf_of_width_le`,
`Cslib.Circuits.Boolean.Unbounded.isGapSandwiched_dnf`, and
`Cslib.Circuits.Boolean.Unbounded.isGapSandwiched_cnf`.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.Unbounded.BazziRazborovDNF

open Cslib Cslib.BitString Cslib.Circuits.Boolean.Unbounded Cslib.Logic.PL Finset
open scoped BigOperators

/-! ### Exact closed evaluation of `razborovWidthDeg` at the `max 4` floor -/

/-- At `M = 1, w = 1, ε = 1 / 2`, the floor `max 4 1 = 4` yields `razborovWidthDeg = 547`. -/
example : razborovWidthDeg 1 1 (1 / 2) = 547 := by
  unfold razborovWidthDeg
  have hlog : Real.logb 2 (((1 : ℕ) : ℝ) ^ 3 / (1 / 2)) = 1 := by
    norm_num
  rw [hlog]
  norm_num

/-! ### Concrete sub-ambient witnesses (`t < n`) for `sum_fourierCoeff_sq_dnf_le` -/

/-- `n = 300 > t = 271`, `w = 1, s = 2` witness on `x₀ ∨ ¬x₁` exercising `16 * 1 + 1 = 17` with a
non-empty Fourier tail and nontrivial bound `2 / 2 ^ 2 = 1 / 2 < 1`. -/
example :
    let φ : DNF (Fin 300) := [[(0, true)], [(1, false)]]
    φ.eval (fun _ => true) = true ∧ φ.eval (fun i => i == 1) = false ∧
    (univ : Finset (Fin 300)) ∈ univ.filter (fun U : Finset (Fin 300) => 271 < #U) ∧
    (2 / (2 : ℝ) ^ 2 < 1) ∧
    ∑ U with 271 < #U,
      fourierCoeff (fun x : BitString 300 => signVal (φ.eval x)) U ^ 2 ≤
        2 / (2 : ℝ) ^ 2 := by
  intro φ
  refine ⟨rfl, rfl, ?_, by norm_num, ?_⟩
  · simp only [mem_filter, mem_univ, true_and, card_univ, Fintype.card_fin]
    omega
  · exact sum_fourierCoeff_sq_dnf_le φ (w := 1) (s := 2) (t := 271) (by decide) (by decide)

/-- `n = 700 > t = 659`, `w = 2, s = 5` witness on 3-term DNF
`(x₀ ∧ x₁) ∨ (¬x₁ ∧ x₂) ∨ (¬x₂ ∧ x₃)` with non-empty Fourier tail and bound `1 / 16 < 1`. -/
example :
    let φ : DNF (Fin 700) :=
      [[(0, true), (1, true)], [(1, false), (2, true)], [(2, false), (3, true)]]
    φ.eval (fun i => i == 0 || i == 1) = true ∧ φ.eval (fun i => i == 1) = false ∧
    (univ : Finset (Fin 700)) ∈ univ.filter (fun U : Finset (Fin 700) => 659 < #U) ∧
    (2 / (2 : ℝ) ^ 5 < 1) ∧
    ∑ U with 659 < #U,
      fourierCoeff (fun x : BitString 700 => signVal (φ.eval x)) U ^ 2 ≤
        2 / (2 : ℝ) ^ 5 := by
  intro φ
  refine ⟨rfl, rfl, ?_, by norm_num, ?_⟩
  · simp only [mem_filter, mem_univ, true_and, card_univ, Fintype.card_fin]
    omega
  · exact sum_fourierCoeff_sq_dnf_le φ (w := 2) (s := 5) (t := 659) (by decide) (by decide)

/-- Strengthened-hypothesis witnesses exercising `w = 0` (`n = 20 > t = 15`) and non-`Nodup`
duplicate literals (`n = 550 > t = 527`, `w = 2, s = 2`) without `hw`, `hs`, or `hnd`. -/
example :
    let φ₀ : DNF (Fin 20) := [[]]
    let φ₁ : DNF (Fin 550) := [[(0, true), (0, true)], [(1, false), (2, true)]]
    φ₁.eval (fun i => i == 0) = true ∧ φ₁.eval (fun i => i == 1) = false ∧
    (univ : Finset (Fin 550)) ∈ univ.filter (fun U : Finset (Fin 550) => 527 < #U) ∧
    (∑ U with 15 < #U,
      fourierCoeff (fun x : BitString 20 => signVal (φ₀.eval x)) U ^ 2 ≤ 2 / (2 : ℝ) ^ 2) ∧
    (∑ U with 527 < #U,
      fourierCoeff (fun x : BitString 550 => signVal (φ₁.eval x)) U ^ 2 ≤ 2 / (2 : ℝ) ^ 2) := by
  intro φ₀ φ₁
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · simp only [mem_filter, mem_univ, true_and, card_univ, Fintype.card_fin]
    omega
  · exact sum_fourierCoeff_sq_dnf_le φ₀ (w := 0) (s := 2) (t := 15) (by decide) (by decide)
  · exact sum_fourierCoeff_sq_dnf_le φ₁ (w := 2) (s := 2) (t := 527) (by decide) (by decide)

/-! ### Concrete sub-ambient witnesses (`D < n`) for DNF and CNF gap sandwiches -/

/-- Exact evaluation `razborovWidthDeg 2 1 (1 / 4) = 683` (`(136 * 5 + 3) * 1`) paired with an
`n = 700 > 683` width-`1`, `M = 2, ε = 1 / 4 < 1` gap-sandwich witness. -/
example :
    let φ : DNF (Fin 700) := [[(0, true)], [(1, false)]]
    razborovWidthDeg 2 1 (1 / 4) = 683 ∧
    razborovWidthDeg 2 1 (1 / 4) < 700 ∧
    φ.eval (fun _ => true) = true ∧ φ.eval (fun i => i == 1) = false ∧
    IsGapSandwiched (razborovWidthDeg 2 1 (1 / 4)) (1 / 4)
      (fun x : BitString 700 => bitVal ℝ (φ.eval x)) := by
  intro φ
  have hdeg : razborovWidthDeg 2 1 (1 / 4) = 683 := by
    unfold razborovWidthDeg
    have harg : ((2 : ℕ) : ℝ) ^ 3 / (1 / 4 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [harg, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    norm_num
  refine ⟨hdeg, by omega, rfl, rfl, ?_⟩
  exact isGapSandwiched_dnf_of_width_le φ (M := 2) (w := 1) (ε := 1 / 4)
    (by decide) (by omega) le_rfl (by norm_num) (by decide)

/-- `n = 2200 > D ≤ 2182` width-`2` witness with a duplicate literal and an inconsistent term
(`M = 3, w = 2, ε = 1 / 8 < 1`), also exercising `DNF.clean`. -/
example :
    let φ : DNF (Fin 2200) :=
      [[(0, true), (0, true), (1, false)],
       [(1, true), (1, false), (2, true), (3, true)],
       [(2, true), (3, false)]]
    (DNF.clean φ).length = 2 ∧
    φ.eval (fun i => i == 0) = true ∧ φ.eval (fun i => i == 1 || i == 3) = false ∧
    razborovWidthDeg 3 2 (1 / 8) < 2200 ∧
    IsGapSandwiched (razborovWidthDeg 3 2 (1 / 8)) (1 / 8)
      (fun x : BitString 2200 => bitVal ℝ (φ.eval x)) := by
  intro φ
  refine ⟨by decide, rfl, rfl, ?_, ?_⟩
  · unfold razborovWidthDeg
    have hlog : Real.logb 2 (((3 : ℕ) : ℝ) ^ 3 / (1 / 8 : ℝ)) ≤ (8 : ℕ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num)]
      norm_num
    have hceil : Nat.ceil (Real.logb 2 (((3 : ℕ) : ℝ) ^ 3 / (1 / 8 : ℝ))) ≤ 8 :=
      Nat.ceil_le.mpr hlog
    omega
  · exact isGapSandwiched_dnf_of_width_le φ (M := 3) (w := 2) (ε := 1 / 8)
      (by decide) (by omega) (by omega) (by norm_num) (by decide)

/-- Exact evaluation `razborovDeg 2 (1 / 4) = 3276` (`w = ⌊log₂ 16⌋₊ = 4`, `s = ⌈log₂ 64⌉₊ = 6`)
paired with `n = 4000 > 3276` general DNF (combining a narrow term and a 5-literal wide term) and
general 2-clause CNF gap-sandwich witnesses (`M = 2, ε = 1 / 4 < 1`). -/
example :
    let φ : DNF (Fin 4000) :=
      [[(0, true)], [(1, true), (2, false), (3, true), (4, false), (5, true)]]
    let ψ : CNF (Fin 4000) := [[(0, true), (1, false)], [(1, true), (2, true)]]
    razborovDeg 2 (1 / 4) = 3276 ∧
    razborovDeg 2 (1 / 4) < 4000 ∧
    φ.eval (fun i => i == 1 || i == 3 || i == 5) = true ∧ φ.eval (fun _ => false) = false ∧
    ψ.eval (fun _ => true) = true ∧ ψ.eval (fun i => i == 1) = false ∧
    IsGapSandwiched (razborovDeg 2 (1 / 4)) (1 / 4)
      (fun x : BitString 4000 => bitVal ℝ (φ.eval x)) ∧
    IsGapSandwiched (razborovDeg 2 (1 / 4)) (1 / 4)
      (fun x : BitString 4000 => bitVal ℝ (ψ.eval x)) := by
  intro φ ψ
  have hdeg : razborovDeg 2 (1 / 4) = 3276 := by
    unfold razborovDeg razborovWidthDeg
    have harg1 : 2 * ((2 : ℕ) : ℝ) / (1 / 4 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    have harg2 : ((2 : ℕ) : ℝ) ^ 3 / ((1 / 4 : ℝ) / 2) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [harg1, harg2, Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, mul_one]
    norm_num
  refine ⟨hdeg, by omega, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact isGapSandwiched_dnf φ (M := 2) (ε := 1 / 4) (by decide) (by omega) (by norm_num)
  · exact isGapSandwiched_cnf ψ (M := 2) (ε := 1 / 4) (by decide) (by omega) (by norm_num)

end CslibFrontierTests.Computability.Circuit.Boolean.Unbounded.BazziRazborovDNF
