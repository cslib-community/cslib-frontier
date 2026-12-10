/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Extractor.WeakSeedRaz
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Probability.Extractor.WeakSeedRaz`

Concrete non-vacuity, boundary, and sharpness witnesses covering:

* Full non-vacuous exponential-error instantiation of `weakSeedRaz_outputLen_bounds`,
  `exists_weakSeedRaz_params`, and `isStrongTwoSourceExtractor_weakSeedRaz_exp` over
  `BinaryField 56` (`n = 127, ℓ = 56, δ = 1 / 4, k₂ = 112, r = 7`), hitting exact threshold
  equality `(4 / δ) * log₂(n + 1) = 112 = 2 * ℓ` inside the satisfiable regime (`2 * ℓ ≤ n`)
  and certifying on concrete uniform sources (`H∞ = 127 ≥ 112`, `H∞ = 112 ≥ 84`) that error
  is at most `1 / 256`.
* Zero-seed coordinate boundary (`weakSeedRaz ℓ P e (α, 0) y = 0`) and explicit `TrinomialField 2`
  (`ℓ = 18, n = 36, r = 1, δ = 1 / 4, k₂ = 36`) instantiation of
  `isStrongTwoSourceExtractor_weakSeedRaz_trinomialField` and `isTwoSourceExtractor_weakSeedRaz`
  with concrete non-trivial error `√37 / 32 ≤ 1 / 4 < 1 / 2`, together with the matching sharpness
  barriers (`exists_const_of_dvd`, `not_isStrongTwoSourceExtractor_weakSeedRaz_of_le`,
  `weakSeedRaz_subspace_counterexample` retaining both source min-entropy equalities, and
  `weakSeedRaz_error_exponent_sharpness`).
-/

namespace CslibFrontierTests.Probability.Extractor.WeakSeedRaz

open Cslib Cslib.FieldTheory Cslib.Probability Cslib.Probability.PMF Polynomial

/-! ### 1. Full non-vacuous exponential-error witness over `BinaryField 56` -/

/-- Non-vacuous end-to-end instantiation of `weakSeedRaz_outputLen_bounds`,
`exists_weakSeedRaz_params`, and `isStrongTwoSourceExtractor_weakSeedRaz_exp` at
`n = 127`, `ℓ = 56`, `δ = 1 / 4`, `k₂ = 112` over `BinaryField 56`:
`(4 / δ) * log₂(127 + 1) = 16 * 7 = 112 = 2 * ℓ ≤ n`, giving `r = ⌊(δ / 4) * 2ℓ⌋ = 7 ∈ [1, 56]`,
both uniform sources satisfy the min-entropy hypotheses (`112 ≤ 127` and `84 ≤ 112`), and the
strong extractor error is at most `1 / 256`. -/
example :
    ∃ (P : (Fin 127 → ZMod 2) → (BinaryField 56)[X])
      (e : Fin (Nat.floor ((1 / 4 : ℝ) / 4 * (2 * (56 : ℕ) : ℝ))) → BinaryField 56),
      1 ≤ Nat.floor ((1 / 4 : ℝ) / 4 * (2 * (56 : ℕ) : ℝ)) ∧
      Nat.floor ((1 / 4 : ℝ) / 4 * (2 * (56 : ℕ) : ℝ)) ≤ 56 ∧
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
  exact ⟨P, e, hbounds.1, hbounds.2, hr, hext, herr ▸ hdist⟩

/-! ### 2. Explicit `TrinomialField` witness, zero-seed boundary, and sharpness barriers -/

/-- Boundary check: when the second seed coordinate `β = 0`, `weakSeedRaz` outputs `0` identically
for every input `y` and first seed coordinate `α`. -/
example {ℓ r : ℕ} (P : (Fin 36 → ZMod 2) → (TrinomialField 2)[X])
    (e : Fin r → TrinomialField 2) (α : TrinomialField 2) (y : Fin 36 → ZMod 2) :
    weakSeedRaz ℓ P e (α, 0) y = 0 := by
  ext j
  simp [weakSeedRaz, binaryTraceFn_zero]

/-- Explicit `TrinomialField 2` (`ℓ = 18`, `n = 36`, `r = 1`, `δ = 1 / 4`) test exercising:
1. positive strong extraction at `k₂ = 36, k₁ = 27` with concrete non-trivial error
   `√37 / 32 ≤ 1 / 4 < 1 / 2` via `isStrongTwoSourceExtractor_weakSeedRaz_trinomialField`,
2. positive non-strong extraction at `k₂ = 36, k₁ = 27` with concrete error `≤ 1 / 4 < 1 / 2` via
   `isTwoSourceExtractor_weakSeedRaz`,
3. automatic constant-polynomial coverage via `exists_const_of_dvd` (`18 ∣ 36`) and failure of
   strong extraction at `k₂ = 9 = ⌊(1 - 2δ)ℓ⌋` with error `1 / 4 < 1 / 2` via
   `not_isStrongTwoSourceExtractor_weakSeedRaz_of_le`,
4. non-degenerate subspace-orthogonality counterexample retaining `minEntropy = 27` and
   `minEntropy = 9` with exact distance `= 1 / 2` at `r = 1` via
   `weakSeedRaz_subspace_counterexample`, and
5. unconditional error-exponent lower bound `> 1 / 2048` at `minEntropy = 27` via
   `weakSeedRaz_error_exponent_sharpness`. -/
example :
    ∃ (P : (Fin 36 → ZMod 2) → (TrinomialField 2)[X]) (e : Fin 1 → TrinomialField 2),
      IsStrongTwoSourceExtractor (weakSeedRazFlip (2 * 3 ^ 2) P e) (36 : ℝ) (27 : ℝ) (1 / 4) ∧
      IsTwoSourceExtractor (weakSeedRazFlip 18 P e) (36 : ℝ) (27 : ℝ) (1 / 4) ∧
      ¬ IsStrongTwoSourceExtractor (weakSeedRazFlip 18 P e) (9 : ℝ) (27 : ℝ) (1 / 4) ∧
      (∃ (S₁ : Finset (TrinomialField 2 × TrinomialField 2)) (hS₁ : S₁.Nonempty)
         (S₂ : Finset (Fin 36 → ZMod 2)) (hS₂ : S₂.Nonempty),
         minEntropy (uniformOfFinset S₁ hS₁) = (27 : ℝ) ∧
         minEntropy (uniformOfFinset S₂ hS₂) = (9 : ℝ) ∧
         dist ((uniformOfFinset S₁ hS₁).bind fun u =>
             (uniformOfFinset S₂ hS₂).map fun y => (u, weakSeedRaz 18 P e u y))
           ((uniformOfFinset S₁ hS₁).bind fun u =>
             (uniformOfFintype (Fin 1 → ZMod 2)).map fun z => (u, z)) = 1 / 2) ∧
      (∃ (S₁ : Finset (TrinomialField 2 × TrinomialField 2)) (hS₁ : S₁.Nonempty),
         minEntropy (uniformOfFinset S₁ hS₁) = (27 : ℝ) ∧
         (1 / 2048 : ℝ) < dist ((uniformOfFinset S₁ hS₁).bind fun u =>
             (uniformOfFintype (Fin 36 → ZMod 2)).map fun y => (u, weakSeedRaz 18 P e u y))
           ((uniformOfFinset S₁ hS₁).bind fun u =>
             (uniformOfFintype (Fin 1 → ZMod 2)).map fun z => (u, z))) := by
  have hcard : Fintype.card (TrinomialField 2) = 2 ^ 18 := TrinomialField.card 2
  obtain ⟨⟨e, he⟩, ⟨P, hP, hdeg⟩⟩ :=
    exists_weakSeedRaz_params (F := TrinomialField 2) (n := 36) (ℓ := 18) (r := 1)
      hcard (by decide) (by decide) (by decide)
  have hceil2 : Nat.ceil (((36 : ℕ) : ℝ) / ((18 : ℕ) : ℝ)) = 36 / 18 := by
    rw [show (((36 : ℕ) : ℝ) / ((18 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  have hconst := exists_const_of_dvd hcard (by decide : 18 ∣ 36) (by decide) (by decide) P hP
    fun y => hceil2 ▸ hdeg y
  have hsqrt : Real.sqrt ((36 : ℝ) + 1) ≤ 8 :=
    (Real.sqrt_le_sqrt (by norm_num : (36 : ℝ) + 1 ≤ (8 : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have herr_le : (1 / 2 : ℝ) * Real.sqrt ((36 : ℝ) + 1) *
      (2 : ℝ) ^ (((1 : ℝ) - (1 / 4 : ℝ) * (2 * (18 : ℕ) : ℝ)) / 2) ≤ 1 / 4 := by
    rw [show (((1 : ℝ) - (1 / 4 : ℝ) * (2 * (18 : ℕ) : ℝ)) / 2) = ((-4 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
      (by norm_num)).trans (by norm_num)
  have hpos : IsStrongTwoSourceExtractor (weakSeedRazFlip (2 * 3 ^ 2) P e) 36 27 (1 / 4) :=
    (isStrongTwoSourceExtractor_weakSeedRaz_trinomialField 2 36 1 P hP
      (by simpa only [show 2 * 3 ^ 2 = 18 by decide] using hdeg) e he (1 / 4) 36
      (by norm_num)).mono le_rfl (by norm_num)
      (by simpa only [show 2 * 3 ^ 2 = 18 by decide, Nat.cast_ofNat, Nat.cast_one] using herr_le)
  have hweak : IsTwoSourceExtractor (weakSeedRazFlip 18 P e) 36 27 (1 / 4) :=
    (isTwoSourceExtractor_weakSeedRaz (F := TrinomialField 2) (n := 36) (ℓ := 18) (r := 1)
      hcard (by decide) P hP hdeg e he (1 / 4) 36 (by norm_num)).mono le_rfl (by norm_num)
      (by simpa only [Nat.cast_ofNat, Nat.cast_one] using herr_le)
  have hfl9 : Nat.floor ((1 - 2 * (1 / 4 : ℝ)) * (18 : ℕ)) = 9 := by
    rw [show (1 - 2 * (1 / 4 : ℝ)) * (18 : ℕ) = ((9 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  have hceil9 : Nat.ceil ((2 : ℝ) * (1 / 4 : ℝ) * (18 : ℕ)) = 9 := by
    rw [show (2 : ℝ) * (1 / 4 : ℝ) * (18 : ℕ) = ((9 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  have hneg : ¬ IsStrongTwoSourceExtractor (weakSeedRazFlip 18 P e) 9 27 (1 / 4) := by
    simpa only [show (1 / 2 + 1 / 4 : ℝ) * (2 * (18 : ℕ) : ℝ) = 27 by norm_num] using
      not_isStrongTwoSourceExtractor_weakSeedRaz_of_le (ℓ := 18) (r := 1) hcard (by decide)
        (by decide) P hconst e (he.ne_zero 0) (δ := 1 / 4) (k₂ := 9) (ε := 1 / 4)
        (by norm_num) (by norm_num) (by rw [hfl9]; norm_num) (by norm_num)
  obtain ⟨S₁, hS₁, S₂, hS₂, hS₁_H, _, hS₂_H, _, _, _, heq_half⟩ :=
    weakSeedRaz_subspace_counterexample (ℓ := 18) (r := 1) hcard (by decide) (by decide)
      P hconst e (he.ne_zero 0) (δ := 1 / 4) (k₂ := 9)
      (by norm_num) (by norm_num) (by rw [hfl9]; norm_num)
  obtain ⟨T₁, hT₁, hH₁, _, hsharp⟩ :=
    weakSeedRaz_error_exponent_sharpness (Y := Fin 36 → ZMod 2) (ℓ := 18) (r := 1)
      hcard (by decide) P e (δ := 1 / 4) (by norm_num) (by norm_num)
  have hlb : (1 / 2048 : ℝ) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-((1 / 4 : ℝ) * (2 * (18 : ℕ) : ℝ))) := by
    rw [show -((1 / 4 : ℝ) * (2 * (18 : ℕ) : ℝ)) = ((-9 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  exact ⟨P, e, hpos, hweak, hneg,
    ⟨S₁, hS₁, S₂, hS₂, by rw [hS₁_H, hceil9]; norm_num, by rw [hS₂_H, hfl9]; norm_num,
      heq_half rfl⟩,
    ⟨T₁, hT₁, by rw [hH₁, hceil9]; norm_num, hlb ▸ (hsharp (uniformOfFintype _)).2⟩⟩

end CslibFrontierTests.Probability.Extractor.WeakSeedRaz
