/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Extractor.WeakSeedRaz
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Probability.Extractor.WeakSeedRaz`

Concrete non-vacuity, boundary, and sharpness witnesses covering:

* Tight threshold and failure boundary for `weakSeedRaz_outputLen_bounds` (`n = 3, δ = 1 / 4`
  at `ℓ = 16` vs. `ℓ = 15`).
* Full non-vacuous exponential-error instantiation of `isStrongTwoSourceExtractor_weakSeedRaz_exp`
  over `BinaryField 56` (`n = 127, ℓ = 56, δ = 1 / 4, k₂ = 112, r = 7`), evaluated on concrete
  uniform sources to verify that all entropy hypotheses hold simultaneously with error `≤ 1 / 256`.
* Explicit `TrinomialField 1` (`ℓ = 6, n = 12, r = 1, δ = 1 / 4`) instantiation of
  `isStrongTwoSourceExtractor_weakSeedRaz_trinomialField`, zero-coordinate boundary behavior of
  `weakSeedRaz`, and the matching sharpness barriers (`exists_const_of_dvd`,
  `not_isStrongTwoSourceExtractor_weakSeedRaz_of_le`, `weakSeedRaz_subspace_counterexample`,
  `weakSeedRaz_error_exponent_sharpness`).
-/

namespace CslibFrontierTests.Probability.Extractor.WeakSeedRaz

open Cslib Cslib.FieldTheory Cslib.Probability Cslib.Probability.PMF Polynomial

/-! ### 1. Exact threshold and boundary checks for `weakSeedRaz_outputLen_bounds` -/

/-- Tight boundary witness for `weakSeedRaz_outputLen_bounds`: at `n = 3`, `δ = 1 / 4`, and
`ℓ = 16`, we have `(4 / δ) * log₂(n + 1) = 16 * 2 = 32 = 2 * ℓ`, giving `r = 2 ∈ [1, 16]`. -/
example :
    1 ≤ Nat.floor ((1 / 4 : ℝ) / 4 * (2 * (16 : ℕ) : ℝ)) ∧
    Nat.floor ((1 / 4 : ℝ) / 4 * (2 * (16 : ℕ) : ℝ)) ≤ 16 ∧
    Nat.floor ((1 / 4 : ℝ) / 4 * (2 * (16 : ℕ) : ℝ)) = 2 := by
  have hlog : Real.logb 2 ((3 : ℕ) + 1 : ℝ) = 2 := by
    rw [show ((3 : ℕ) + 1 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  have hbounds := weakSeedRaz_outputLen_bounds (n := 3) (ℓ := 16) (by decide)
    (δ := 1 / 4) (by norm_num) (by norm_num) (by rw [hlog]; norm_num)
  refine ⟨hbounds.1, hbounds.2, ?_⟩
  rw [show (1 / 4 : ℝ) / 4 * (2 * (16 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]

/-- Negative boundary check: for `n = 3` and `δ = 1 / 4`, degree `ℓ = 15` (one below `16`)
violates the `(4 / δ) * log₂(n + 1) ≤ 2 * ℓ` precondition of `weakSeedRaz_outputLen_bounds`. -/
example : ¬ ((4 / (1 / 4 : ℝ)) * Real.logb 2 ((3 : ℕ) + 1 : ℝ) ≤ (2 * (15 : ℕ) : ℝ)) := by
  have hlog : Real.logb 2 ((3 : ℕ) + 1 : ℝ) = 2 := by
    rw [show ((3 : ℕ) + 1 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [hlog]
  norm_num

/-! ### 2. Full non-vacuous exponential-error witness over `BinaryField 56` -/

/-- Non-vacuous end-to-end instantiation of `weakSeedRaz_outputLen_bounds`,
`exists_weakSeedRaz_params`, and `isStrongTwoSourceExtractor_weakSeedRaz_exp` at
`n = 127`, `ℓ = 56`, `δ = 1 / 4`, `k₂ = 112` over `BinaryField 56`:
`r = ⌊(δ / 4) * 2ℓ⌋ = 7 ∈ [1, 56]`, both uniform sources satisfy the min-entropy hypotheses
(`112 ≤ 127` and `84 ≤ 112`), and the strong extractor error is at most `1 / 256`. -/
example :
    ∃ (P : (Fin 127 → ZMod 2) → (BinaryField 56)[X])
      (e : Fin (Nat.floor ((1 / 4 : ℝ) / 4 * (2 * (56 : ℕ) : ℝ))) → BinaryField 56),
      Nat.floor ((1 / 4 : ℝ) / 4 * (2 * (56 : ℕ) : ℝ)) = 7 ∧
      IsStrongTwoSourceExtractor (weakSeedRazFlip 56 P e) (112 : ℝ)
        ((1 / 2 + 1 / 4) * (2 * (56 : ℕ) : ℝ))
        (1 / 2 * 2 ^ (-((1 / 4 : ℝ) / 4) * (2 * (56 : ℕ) : ℝ))) ∧
      dist ((uniformOfFintype (BinaryField 56 × BinaryField 56)).bind fun u =>
          (uniformOfFintype (Fin 127 → ZMod 2)).map fun y => (u, weakSeedRazFlip 56 P e y u))
        ((uniformOfFintype (BinaryField 56 × BinaryField 56)).bind fun u =>
          (uniformOfFintype (Fin (Nat.floor ((1 / 4 : ℝ) / 4 * (2 * (56 : ℕ) : ℝ))) → ZMod 2)).map
            fun z => (u, z)) ≤ 1 / 256 := by
  have hlog : Real.logb 2 ((127 : ℕ) + 1 : ℝ) = 7 := by
    rw [show ((127 : ℕ) + 1 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  have hm₂ : (4 / (1 / 4 : ℝ)) * Real.logb 2 ((127 : ℕ) + 1 : ℝ) ≤ (2 * (56 : ℕ) : ℝ) := by
    rw [hlog]; norm_num
  have hbounds := weakSeedRaz_outputLen_bounds (n := 127) (ℓ := 56) (by decide)
    (δ := 1 / 4) (by norm_num) (by norm_num) hm₂
  have hr : Nat.floor ((1 / 4 : ℝ) / 4 * (2 * (56 : ℕ) : ℝ)) = 7 := by
    rw [show (1 / 4 : ℝ) / 4 * (2 * (56 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  obtain ⟨⟨e, he⟩, ⟨P, hP, hdeg⟩⟩ :=
    exists_weakSeedRaz_params (F := BinaryField 56) (n := 127) (ℓ := 56)
      (BinaryField.card (by decide)) (by decide) (by decide) hbounds.2
  have hext := isStrongTwoSourceExtractor_weakSeedRaz_exp (F := BinaryField 56) (n := 127) (ℓ := 56)
    (BinaryField.card (by decide)) (by decide) (1 / 4) 112 (by norm_num) hm₂ (by norm_num)
    P hP hdeg e he
  have hp₂ : (112 : ℝ) ≤ minEntropy (uniformOfFintype (Fin 127 → ZMod 2)) := by
    rw [minEntropy_uniformOfFintype, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  have hp₁ : (1 / 2 + 1 / 4 : ℝ) * (2 * (56 : ℕ) : ℝ) ≤
      minEntropy (uniformOfFintype (BinaryField 56 × BinaryField 56)) := by
    rw [minEntropy_uniformOfFintype, Fintype.card_prod, BinaryField.card (by decide), ← pow_add]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  have hdist := hext (uniformOfFintype (Fin 127 → ZMod 2))
    (uniformOfFintype (BinaryField 56 × BinaryField 56)) hp₂ hp₁
  have herr : (1 / 2 : ℝ) * 2 ^ (-((1 / 4 : ℝ) / 4) * (2 * (56 : ℕ) : ℝ)) = 1 / 256 := by
    rw [show -((1 / 4 : ℝ) / 4) * (2 * (56 : ℕ) : ℝ) = ((-7 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]
    norm_num
  exact ⟨P, e, hr, hext, herr ▸ hdist⟩

/-! ### 3. Explicit `TrinomialField` witness, zero-seed boundary, and sharpness barriers -/

/-- Boundary check: when the second seed coordinate `β = 0`, `weakSeedRaz` outputs `0` identically
for every input `y` and first seed coordinate `α`. -/
example {ℓ r : ℕ} (P : (Fin 12 → ZMod 2) → (TrinomialField 1)[X])
    (e : Fin r → TrinomialField 1) (α : TrinomialField 1) (y : Fin 12 → ZMod 2) :
    weakSeedRaz ℓ P e (α, 0) y = 0 := by
  ext j
  simp [weakSeedRaz, binaryTraceFn_zero]

/-- Explicit `TrinomialField 1` (`ℓ = 6`, `n = 12`, `r = 1`, `δ = 1 / 4`) test exercising:
1. positive strong extraction at `k₂ = 12` via
   `isStrongTwoSourceExtractor_weakSeedRaz_trinomialField` (and non-strong extraction via
   `isTwoSourceExtractor_weakSeedRaz`),
2. automatic constant-polynomial coverage via `exists_const_of_dvd` (`6 ∣ 12`),
3. failure of strong extraction at `k₂ = 3 = ⌊(1 - 2δ)ℓ⌋` with error `1 / 4 < 1 / 2` via
   `not_isStrongTwoSourceExtractor_weakSeedRaz_of_le`,
4. exact distance `= 1 / 2` at `r = 1` via `weakSeedRaz_subspace_counterexample`, and
5. unconditional error-exponent lower bound `> 1 / 32` via
   `weakSeedRaz_error_exponent_sharpness`. -/
example :
    ∃ (P : (Fin 12 → ZMod 2) → (TrinomialField 1)[X]) (e : Fin 1 → TrinomialField 1),
      IsStrongTwoSourceExtractor (weakSeedRazFlip (2 * 3 ^ 1) P e) (12 : ℝ)
        ((1 / 2 + 1 / 4) * (2 * (2 * 3 ^ 1 : ℕ) : ℝ))
        (1 / 2 * Real.sqrt ((12 : ℝ) + 1) *
          2 ^ (((1 : ℝ) - (1 / 4 : ℝ) * (2 * (2 * 3 ^ 1 : ℕ) : ℝ)) / 2)) ∧
      IsTwoSourceExtractor (weakSeedRazFlip 6 P e) (12 : ℝ)
        ((1 / 2 + 1 / 4) * (2 * (6 : ℕ) : ℝ))
        (1 / 2 * Real.sqrt ((12 : ℝ) + 1) *
          2 ^ (((1 : ℝ) - (1 / 4 : ℝ) * (2 * (6 : ℕ) : ℝ)) / 2)) ∧
      ¬ IsStrongTwoSourceExtractor (weakSeedRazFlip 6 P e) (3 : ℝ)
        ((1 / 2 + 1 / 4) * (2 * (6 : ℕ) : ℝ)) (1 / 4) ∧
      (∃ (S₁ : Finset (TrinomialField 1 × TrinomialField 1)) (hS₁ : S₁.Nonempty)
         (S₂ : Finset (Fin 12 → ZMod 2)) (hS₂ : S₂.Nonempty),
         dist ((uniformOfFinset S₁ hS₁).bind fun u =>
             (uniformOfFinset S₂ hS₂).map fun y => (u, weakSeedRaz 6 P e u y))
           ((uniformOfFinset S₁ hS₁).bind fun u =>
             (uniformOfFintype (Fin 1 → ZMod 2)).map fun z => (u, z)) = 1 / 2) ∧
      (∃ (S₁ : Finset (TrinomialField 1 × TrinomialField 1)) (hS₁ : S₁.Nonempty),
         minEntropy (uniformOfFinset S₁ hS₁) = (9 : ℝ) ∧
         (1 / 32 : ℝ) < dist ((uniformOfFinset S₁ hS₁).bind fun u =>
             (uniformOfFintype (Fin 12 → ZMod 2)).map fun y => (u, weakSeedRaz 6 P e u y))
           ((uniformOfFinset S₁ hS₁).bind fun u =>
             (uniformOfFintype (Fin 1 → ZMod 2)).map fun z => (u, z))) := by
  have hcard : Fintype.card (TrinomialField 1) = 2 ^ 6 := TrinomialField.card 1
  obtain ⟨⟨e, he⟩, ⟨P, hP, hdeg⟩⟩ :=
    exists_weakSeedRaz_params (F := TrinomialField 1) (n := 12) (ℓ := 6) (r := 1)
      hcard (by decide) (by decide) (by decide)
  have hdeg_div : ∀ y, (P y).natDegree < 12 / 6 := by
    intro y
    have hy := hdeg y
    have hceil : Nat.ceil (((12 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) = 12 / 6 := by
      rw [show (((12 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
    exact hceil ▸ hy
  have hconst : ∀ c : TrinomialField 1, ∃ y : Fin 12 → ZMod 2, P y = Polynomial.C c :=
    exists_const_of_dvd hcard (by decide : 6 ∣ 12) (by decide) (by decide) P hP hdeg_div
  have he0 : e 0 ≠ 0 := he.ne_zero 0
  have hfl : (3 : ℝ) ≤ (Nat.floor ((1 - 2 * (1 / 4 : ℝ)) * (6 : ℕ)) : ℝ) := by
    rw [show (1 - 2 * (1 / 4 : ℝ)) * (6 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
    norm_num
  have hpos := isStrongTwoSourceExtractor_weakSeedRaz_trinomialField 1 12 1
    P hP (by simpa only [show 2 * 3 ^ 1 = 6 by decide] using hdeg) e he (1 / 4) 12 (by norm_num)
  have hweak := isTwoSourceExtractor_weakSeedRaz (F := TrinomialField 1) (n := 12) (ℓ := 6) (r := 1)
    hcard (by decide) P hP hdeg e he (1 / 4) 12 (by norm_num)
  have hneg := not_isStrongTwoSourceExtractor_weakSeedRaz_of_le (ℓ := 6) (r := 1)
    hcard (by decide) (by decide) P hconst e he0 (δ := 1 / 4) (k₂ := 3) (ε := 1 / 4)
    (by norm_num) (by norm_num) hfl (by norm_num)
  obtain ⟨S₁, hS₁, S₂, hS₂, _, _, _, _, _, _, heq_half⟩ :=
    weakSeedRaz_subspace_counterexample (ℓ := 6) (r := 1)
      hcard (by decide) (by decide) P hconst e he0 (δ := 1 / 4) (k₂ := 3)
      (by norm_num) (by norm_num) hfl
  obtain ⟨T₁, hT₁, hH₁, _, hsharp⟩ :=
    weakSeedRaz_error_exponent_sharpness (Y := Fin 12 → ZMod 2) (ℓ := 6) (r := 1)
      hcard (by decide) P e (δ := 1 / 4) (by norm_num) (by norm_num)
  have hH₁_eq : minEntropy (uniformOfFinset T₁ hT₁) = 9 := by
    rw [hH₁, show (2 : ℝ) * (1 / 4 : ℝ) * (6 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
    norm_num
  have hsharp_unif := (hsharp (uniformOfFintype (Fin 12 → ZMod 2))).2
  have hlb : (1 / 32 : ℝ) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-((1 / 4 : ℝ) * (2 * (6 : ℕ) : ℝ))) := by
    rw [show -((1 / 4 : ℝ) * (2 * (6 : ℕ) : ℝ)) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  exact ⟨P, e, by simpa only [Nat.cast_ofNat, Nat.cast_one] using hpos,
    by simpa only [Nat.cast_ofNat, Nat.cast_one] using hweak, hneg,
    ⟨S₁, hS₁, S₂, hS₂, heq_half rfl⟩, ⟨T₁, hT₁, hH₁_eq, hlb ▸ hsharp_unif⟩⟩

end CslibFrontierTests.Probability.Extractor.WeakSeedRaz
