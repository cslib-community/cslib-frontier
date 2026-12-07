/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Foundations.BooleanAnalysis.KlivansServedio

/-!
# Tests for Klivans–Servedio DNF and CNF PTF degree upper bounds

Client-test module for `CslibFrontier.Foundations.BooleanAnalysis.KlivansServedio` exercising:
1. Asymmetric literal branching (`Cslib.BitString.isPTF_of_update`) on 2-variable XOR (`IsPTF 2`).
2. Narrow DNF and CNF bounds (`Cslib.BitString.isPTF_dnf_of_width_le`,
   `Cslib.BitString.isPTF_cnf_of_width_le`) on boundary cases (empty formula `s = 0`, width-`0`
   tautology, width-`1` linear regime) and width-`2` Chebyshev amplification (`k = 2`).
3. Parametric cube bounds (`Cslib.BitString.isPTF_dnf_of_card_le_cube`,
   `Cslib.BitString.isPTF_cnf_of_card_le_cube`) on `Fin 0` (`n = 0` boundary), `Fin 4` (`n ≤ b²`),
   and `Fin 5` (`b² < n ≤ b³`, heavy-literal branching recursion on a 5-literal term).
4. `Real.rpow` bounds (`Cslib.BitString.exists_isPTF_dnf_rpow`,
   `Cslib.BitString.exists_isPTF_cnf_rpow`) on `Fin 8` where `8 ^ (1 / 3) = 2`, certifying explicit
   degree `d ≤ 30`.
-/

public section

namespace CslibFrontierTests.KlivansServedio

open Cslib.BitString Cslib.Logic.PL

/-- Asymmetric literal branching on 2-bit XOR from degree-`1` literal restrictions. -/
theorem witness_isPTF_of_update_xor :
    IsPTF 2 (fun x : Fin 2 → Bool => x 0 ^^ x 1) := by
  have h₁ : IsPTF 1 (fun x : Fin 2 → Bool =>
      (fun y : Fin 2 → Bool => y 0 ^^ y 1) (Function.update x 0 (!true))) := by
    simpa [Function.update] using isPTF_one_xor (ι := Fin 2) false 1
  have h₂ : IsPTF 1 (fun x : Fin 2 → Bool =>
      (fun y : Fin 2 → Bool => y 0 ^^ y 1) (Function.update x 0 true)) := by
    simpa [Function.update] using isPTF_one_xor (ι := Fin 2) true 1
  simpa using isPTF_of_update (f := fun y : Fin 2 → Bool => y 0 ^^ y 1) (0 : Fin 2) true h₁ h₂

/-- Boundary checks of `isPTF_dnf_of_width_le` for empty DNF (`s = 0`), width-`0` tautology, and
width-`1` linear DNF. -/
theorem witness_dnf_width_boundaries :
    IsPTF 1 (fun x : Fin 2 → Bool => DNF.eval x ([] : DNF (Fin 2))) ∧
    IsPTF 2 (fun x : Fin 2 → Bool => DNF.eval x ([[]] : DNF (Fin 2))) ∧
    IsPTF 6 (fun x : Fin 2 → Bool =>
      DNF.eval x ([[(0, true)], [(1, false)]] : DNF (Fin 2))) := by
  have hlog2 : Nat.log 2 2 = 1 := by decide
  have hlog4 : Nat.log 2 4 = 2 := by decide
  refine ⟨?_, ?_, ?_⟩
  · simpa using isPTF_dnf_of_width_le (ι := Fin 2) (k := 0) (φ := []) (by simp)
  · simpa [hlog2] using isPTF_dnf_of_width_le (ι := Fin 2) (k := 0) (φ := [[]]) (by simp)
  · have h := isPTF_dnf_of_width_le (ι := Fin 2) (k := 1)
      (φ := [[(0, true)], [(1, false)]]) (by decide)
    simpa [hlog4] using h

/-- Non-trivial width-`2` DNF (`k = 2` Chebyshev regime) on `Fin 4`. -/
theorem witness_dnf_width_two :
    let φ : DNF (Fin 4) := [[(0, true), (1, true)], [(2, false), (3, true)]]
    IsPTF 6 (fun x : Fin 4 → Bool => φ.eval x) := by
  have hsqrt2 : Nat.sqrt 2 = 1 := by
    have hle := Nat.sqrt_le 2
    have hlt := Nat.lt_succ_sqrt 2
    nlinarith
  have hlog4 : Nat.log 2 4 = 2 := by decide
  have h := isPTF_dnf_of_width_le (ι := Fin 4) (k := 2)
    (φ := [[(0, true), (1, true)], [(2, false), (3, true)]]) (by decide)
  simpa [hsqrt2, hlog4] using h

/-- Non-trivial width-`2` CNF (`k = 2` De Morgan Chebyshev regime) on `Fin 4`. -/
theorem witness_cnf_width_two :
    let φ : CNF (Fin 4) := [[(0, true), (1, false)], [(2, true), (3, false)]]
    IsPTF 6 (fun x : Fin 4 → Bool => φ.eval x) := by
  have hsqrt2 : Nat.sqrt 2 = 1 := by
    have hle := Nat.sqrt_le 2
    have hlt := Nat.lt_succ_sqrt 2
    nlinarith
  have hlog4 : Nat.log 2 4 = 2 := by decide
  have h := isPTF_cnf_of_width_le (ι := Fin 4) (k := 2)
    (φ := [[(0, true), (1, false)], [(2, true), (3, false)]]) (by decide)
  simpa [hsqrt2, hlog4] using h

/-- Cube-form DNF bound on `Fin 0` (`n = 0` boundary), `Fin 4` (`n ≤ b²`), and `Fin 5`
(`b² < n ≤ b³`, exercising heavy-literal recursion with a 5-literal term). -/
theorem witness_dnf_card_le_cube :
    IsPTF 4 (fun x : Fin 0 → Bool => DNF.eval x ([] : DNF (Fin 0))) ∧
    IsPTF 21 (fun x : Fin 4 → Bool =>
      DNF.eval x ([[(0, true), (1, false)], [(1, true), (2, true)], [(3, false)]] : DNF (Fin 4))) ∧
    IsPTF 21 (fun x : Fin 5 → Bool =>
      DNF.eval x ([[(0, true), (1, true), (2, true), (3, true), (4, true)],
        [(0, false), (2, true)]] : DNF (Fin 5))) := by
  have hlog4 : Nat.log 2 4 = 2 := by decide
  have hlog6 : Nat.log 2 6 = 2 := by decide
  refine ⟨?_, ?_, ?_⟩
  · have h := isPTF_dnf_of_card_le_cube (ι := Fin 0) (b := 1) (by decide) (by decide) []
    simpa using h
  · have h := isPTF_dnf_of_card_le_cube (ι := Fin 4) (b := 2) (by decide) (by decide)
      [[(0, true), (1, false)], [(1, true), (2, true)], [(3, false)]]
    simpa [hlog6] using h
  · have h := isPTF_dnf_of_card_le_cube (ι := Fin 5) (b := 2) (by decide) (by decide)
      [[(0, true), (1, true), (2, true), (3, true), (4, true)], [(0, false), (2, true)]]
    simpa [hlog4] using h

/-- Cube-form CNF bound on `Fin 5` (`b = 2`, `b² < n ≤ b³`). -/
theorem witness_cnf_card_le_cube :
    let φ : CNF (Fin 5) :=
      [[(0, true), (1, false), (2, true), (3, false), (4, true)], [(1, true), (4, false)]]
    IsPTF 21 (fun x : Fin 5 → Bool => φ.eval x) := by
  have hlog4 : Nat.log 2 4 = 2 := by decide
  have h := isPTF_cnf_of_card_le_cube (ι := Fin 5) (b := 2) (by decide) (by decide)
    [[(0, true), (1, false), (2, true), (3, false), (4, true)], [(1, true), (4, false)]]
  simpa [hlog4] using h

/-- Concrete `Real.rpow` Klivans–Servedio witness on `Fin 8` (`8 ^ (1/3) = 2`) for both DNF and
CNF, certifying explicit degree `d ≤ 30`. -/
theorem witness_rpow_fin8 :
    let φD : DNF (Fin 8) :=
      [[(0, true), (1, true), (2, true), (3, true), (4, true)], [(5, false), (6, true), (7, false)]]
    let φC : CNF (Fin 8) :=
      [[(0, true), (1, false), (2, true), (3, false), (4, true)], [(5, true), (6, false)]]
    (∃ d : ℕ, d ≤ 30 ∧ IsPTF d fun x : Fin 8 → Bool => φD.eval x) ∧
    (∃ d : ℕ, d ≤ 30 ∧ IsPTF d fun x : Fin 8 → Bool => φC.eval x) := by
  have h8 : ((Fintype.card (Fin 8) : ℕ) : ℝ) ^ ((3 : ℝ)⁻¹) = 2 := by
    rw [Fintype.card_fin, Nat.cast_ofNat]
    have hpow : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [hpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlog : Nat.log 2 (2 * 2) + 1 = 3 := by decide
  have hcast : ∀ d : ℕ,
      (d : ℝ) ≤ (3 * ((Fintype.card (Fin 8) : ℕ) : ℝ) ^ ((3 : ℝ)⁻¹) + 4) *
        (Nat.log 2 (2 * 2) + 1 : ℕ) → d ≤ 30 := fun d hd => by
    rw [h8, hlog] at hd
    have hdR : (d : ℝ) ≤ (30 : ℕ) := by
      norm_num at hd ⊢
      exact hd
    exact Nat.cast_le.mp hdR
  constructor
  · obtain ⟨d, hd, hptf⟩ := exists_isPTF_dnf_rpow
      ([[(0, true), (1, true), (2, true), (3, true), (4, true)],
        [(5, false), (6, true), (7, false)]] : DNF (Fin 8))
    exact ⟨d, hcast d (by simpa using hd), hptf⟩
  · obtain ⟨d, hd, hptf⟩ := exists_isPTF_cnf_rpow
      ([[(0, true), (1, false), (2, true), (3, false), (4, true)],
        [(5, true), (6, false)]] : CNF (Fin 8))
    exact ⟨d, hcast d (by simpa using hd), hptf⟩

end CslibFrontierTests.KlivansServedio
