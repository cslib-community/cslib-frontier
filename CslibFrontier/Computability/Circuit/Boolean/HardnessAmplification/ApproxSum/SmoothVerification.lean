/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-4 `ApproxSum` Smooth 3-CNF Verification

This module formalizes the degree-4 `ApproxSum` local verification reduction of Chen, Lu, Lyu, and
Oliveira ([ChenLuLyuOliveira2021]):

* **Pointwise rounding bounds (`abs_sub_roundBit_le`, `sq_sub_roundBit_le`,
  `abs_cube_sub_roundBit_le`)**: for every `u : ℝ`, rounding at `1 / 2` satisfies
  `|u - roundBit u| ^ 3 ≤ 8 * (u * (1 - u)) ^ 2`. This lets a degree-4 Booleanity test
  `𝔼[(G (1 - G)) ^ 2]` control all degree-3 clause-violation terms via AM-GM without degree 6.
* **Completeness and soundness (`abs_clauseViol3_sub_roundBit_le`,
  `approxSum_smooth_bounds_of_sat`, `exists_low_unsat_of_approxSum_smooth`)**: for any `α`-smooth
  3-query verifier, small average Booleanity defect and degree-3 clause violation certify low
  unsatisfied fraction for the rounded Boolean assignment, while any `ε`-accurate approximation to
  a satisfying assignment achieves defect `≤ 4 * ε ^ 2` and violation `≤ 7 * ε`.
* **Exact `AND_4` / `AND_3` `#SAT` monomial expansions (`sum_boolDefect_eq_sum_monomials`,
  `sum_clauseViol3_eq_sum_monomials`)**: expand the scaled Booleanity defect and clause-violation
  sums into integer-weighted conjunctions of at most 4 and 3 basis elements, respectively.

## Main definitions

* `Cslib.Circuits.Boolean.roundBit`, `Cslib.Circuits.Boolean.boolDefect`,
  `Cslib.Circuits.Boolean.litReal`, `Cslib.Circuits.Boolean.clauseViol3`
* `Cslib.Circuits.Boolean.boolDefectMonomials`, `Cslib.Circuits.Boolean.clauseViol3Monomials`

## Main results

* `Cslib.Circuits.Boolean.abs_sub_roundBit_le`, `Cslib.Circuits.Boolean.sq_sub_roundBit_le`,
  `Cslib.Circuits.Boolean.abs_cube_sub_roundBit_le`
* `Cslib.Circuits.Boolean.abs_clauseViol3_sub_roundBit_le`
* `Cslib.Circuits.Boolean.approxSum_smooth_bounds_of_sat`
* `Cslib.Circuits.Boolean.exists_low_unsat_of_approxSum_smooth`
* `Cslib.Circuits.Boolean.sum_boolDefect_eq_sum_monomials`,
  `Cslib.Circuits.Boolean.sum_clauseViol3_eq_sum_monomials`

## References

* [L. Chen, Z. Lu, X. Lyu, I. C. Oliveira, *Majority vs. Approximate Linear Sum and Average-Case
  Complexity Below NC¹*, ICALP 2021][ChenLuLyuOliveira2021]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset BitString

/-- Round any real number `u : ℝ` to the nearest Boolean bit (`true` iff `1 / 2 ≤ u`). -/
@[expose] noncomputable def roundBit (u : ℝ) : Bool :=
  decide (1 / 2 ≤ u)

/-- Pointwise `L₁` rounding bound: `|u - roundBit u| ≤ 2 * |u * (1 - u)|` for every `u : ℝ`. -/
theorem abs_sub_roundBit_le (u : ℝ) :
    |u - ((roundBit u).toNat : ℝ)| ≤ 2 * |u * (1 - u)| := by
  unfold roundBit
  by_cases h : 1 / 2 ≤ u
  · simp only [h, decide_true, Bool.toNat_true, Nat.cast_one]
    rw [abs_mul, abs_of_pos (by linarith : 0 < u), abs_sub_comm 1 u]
    nlinarith [abs_nonneg (u - 1)]
  · simp only [h, decide_false, Bool.toNat_false, Nat.cast_zero, sub_zero]
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - u)]
    nlinarith [abs_nonneg u]

/-- Pointwise `L₂` rounding bound: `(u - roundBit u) ^ 2 ≤ 4 * (u * (1 - u)) ^ 2`. -/
theorem sq_sub_roundBit_le (u : ℝ) :
    (u - ((roundBit u).toNat : ℝ)) ^ 2 ≤ 4 * (u * (1 - u)) ^ 2 := by
  have h := abs_sub_roundBit_le u
  have hsq : |u - ((roundBit u).toNat : ℝ)| ^ 2 ≤ (2 * |u * (1 - u)|) ^ 2 :=
    sq_le_sq' (by linarith [abs_nonneg (u - ((roundBit u).toNat : ℝ)), abs_nonneg (u * (1 - u))]) h
  rw [sq_abs, mul_pow, sq_abs] at hsq
  linarith

/-- **Pointwise `L₃`-by-degree-4 rounding bound**: for every `u : ℝ`,
`|u - roundBit u| ^ 3 ≤ 8 * (u * (1 - u)) ^ 2`. This lets a degree-4 Booleanity test
`𝔼[(G (1 - G)) ^ 2]` control all degree-3 clause-violation terms via AM-GM without degree 6. -/
theorem abs_cube_sub_roundBit_le (u : ℝ) :
    |u - ((roundBit u).toNat : ℝ)| ^ 3 ≤ 8 * (u * (1 - u)) ^ 2 := by
  unfold roundBit
  by_cases h : 1 / 2 ≤ u
  · simp only [h, decide_true, Bool.toNat_true, Nat.cast_one]
    have hcore : |u - 1| ≤ 8 * u ^ 2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (u - 1 / 2)], by nlinarith [sq_nonneg (u - 1 / 2)]⟩
    calc |u - 1| ^ 3 = |u - 1| * |u - 1| ^ 2 := by ring
      _ ≤ (8 * u ^ 2) * |u - 1| ^ 2 := mul_le_mul_of_nonneg_right hcore (sq_nonneg _)
      _ = 8 * (u * (1 - u)) ^ 2 := by rw [sq_abs]; ring
  · simp only [h, decide_false, Bool.toNat_false, Nat.cast_zero, sub_zero]
    have hcore : |u| ≤ 8 * (1 - u) ^ 2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (u - 1 / 2)], by nlinarith [sq_nonneg (u - 1 / 2)]⟩
    calc |u| ^ 3 = |u| * |u| ^ 2 := by ring
      _ ≤ (8 * (1 - u) ^ 2) * |u| ^ 2 := mul_le_mul_of_nonneg_right hcore (sq_nonneg _)
      _ = 8 * (u * (1 - u)) ^ 2 := by rw [sq_abs]; ring

/-- Degree-4 Booleanity defect `(u * (1 - u)) ^ 2` of a real assignment value `u`. -/
@[expose] def boolDefect (u : ℝ) : ℝ := (u * (1 - u)) ^ 2

/-- Real-valued literal value `litReal u s = if s then u else 1 - u`. -/
@[expose] def litReal (u : ℝ) (s : Bool) : ℝ := if s then u else 1 - u

/-- Degree-3 real clause-violation polynomial for a 3-literal clause:
`∏ j : Fin 3, (1 - litReal (u j) (s j))`, equaling `1` on violated Boolean clauses and `0` on
satisfied Boolean clauses. -/
@[expose] def clauseViol3 (u : Fin 3 → ℝ) (s : Fin 3 → Bool) : ℝ :=
  (1 - litReal (u 0) (s 0)) * (1 - litReal (u 1) (s 1)) * (1 - litReal (u 2) (s 2))

private lemma abs_litReal_sub_roundBit (u : ℝ) (s : Bool) :
    |litReal u s - litReal ((roundBit u).toNat : ℝ) s| = |u - ((roundBit u).toNat : ℝ)| := by
  cases s
  · simp only [litReal, Bool.false_eq_true, ↓reduceIte]
    rw [show 1 - u - (1 - ((roundBit u).toNat : ℝ)) = -(u - ((roundBit u).toNat : ℝ)) by ring,
      abs_neg]
  · rfl

private lemma litReal_roundBit_mem (u : ℝ) (s : Bool) :
    litReal ((roundBit u).toNat : ℝ) s = 0 ∨ litReal ((roundBit u).toNat : ℝ) s = 1 := by
  cases s <;> cases roundBit u <;> simp [litReal]

private lemma clauseViol3_roundBit_eq_ite (u : Fin 3 → ℝ) (s : Fin 3 → Bool) :
    clauseViol3 (fun j => ((roundBit (u j)).toNat : ℝ)) s =
      if (∀ j : Fin 3, roundBit (u j) ≠ s j) then 1 else 0 := by
  simp only [clauseViol3, litReal, Fin.forall_fin_succ, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  cases roundBit (u 0) <;> cases s 0 <;> cases roundBit (u 1) <;> cases s 1 <;>
    cases roundBit (u 2) <;> cases s 2 <;> norm_num

/-- **Pointwise degree-3 violation stability**: for any `u : Fin 3 → ℝ`, `s : Fin 3 → Bool`, and
tuning parameter `η > 0`, the real clause violation differs from the rounded Boolean clause
violation by at most `3 * η + (1 / η + 16) * ∑ j : Fin 3, boolDefect (u j)`. -/
theorem abs_clauseViol3_sub_roundBit_le (u : Fin 3 → ℝ) (s : Fin 3 → Bool)
    {η : ℝ} (hη : 0 < η) :
    |clauseViol3 u s - clauseViol3 (fun j => ((roundBit (u j)).toNat : ℝ)) s| ≤
      3 * η + (1 / η + 16) * ∑ j : Fin 3, boolDefect (u j) := by
  let a : Fin 3 → ℝ := fun j => 1 - litReal ((roundBit (u j)).toNat : ℝ) (s j)
  let δ : Fin 3 → ℝ := fun j =>
    (1 - litReal (u j) (s j)) - (1 - litReal ((roundBit (u j)).toNat : ℝ) (s j))
  have ha_abs (j : Fin 3) : |a j| ≤ 1 := by
    dsimp only [a]
    rcases litReal_roundBit_mem (u j) (s j) with h0 | h0 <;> rw [h0] <;> norm_num
  have hδ_abs (j : Fin 3) : |δ j| = |u j - ((roundBit (u j)).toNat : ℝ)| := by
    dsimp only [δ]
    rw [show 1 - litReal (u j) (s j) - (1 - litReal ((roundBit (u j)).toNat : ℝ) (s j)) =
      -(litReal (u j) (s j) - litReal ((roundBit (u j)).toNat : ℝ) (s j)) by ring,
      abs_neg, abs_litReal_sub_roundBit]
  have hid : clauseViol3 u s - clauseViol3 (fun j => ((roundBit (u j)).toNat : ℝ)) s =
      δ 0 * a 1 * a 2 + a 0 * δ 1 * a 2 + a 0 * a 1 * δ 2 +
      δ 0 * δ 1 * a 2 + δ 0 * a 1 * δ 2 + a 0 * δ 1 * δ 2 +
      δ 0 * δ 1 * δ 2 := by
    simp only [clauseViol3, a, δ]
    ring
  have hlin (j : Fin 3) : |δ j| ≤ η + (1 / η) * boolDefect (u j) := by
    have h1 : |δ j| ≤ 2 * |u j * (1 - u j)| := hδ_abs j ▸ abs_sub_roundBit_le (u j)
    have h2 := mul_le_mul_of_nonneg_left (sq_nonneg (η - |u j * (1 - u j)|))
      (by positivity : (0 : ℝ) ≤ 1 / η)
    have hexp : (1 / η) * (η - |u j * (1 - u j)|) ^ 2 =
        η - 2 * |u j * (1 - u j)| + (1 / η) * boolDefect (u j) := by
      dsimp only [boolDefect]
      rw [sub_sq, sq_abs]
      field_simp [hη.ne']
    linarith
  have hpair (i j : Fin 3) : |δ i| * |δ j| ≤ 2 * boolDefect (u i) + 2 * boolDefect (u j) := by
    have hsq (k : Fin 3) : |δ k| ^ 2 ≤ 4 * boolDefect (u k) := by
      rw [hδ_abs k, sq_abs]
      exact sq_sub_roundBit_le (u k)
    nlinarith [sq_nonneg (|δ i| - |δ j|), hsq i, hsq j]
  have htrip : |δ 0| * |δ 1| * |δ 2| ≤
      (8 / 3) * (boolDefect (u 0) + boolDefect (u 1) + boolDefect (u 2)) := by
    have hcub (k : Fin 3) : |δ k| ^ 3 ≤ 8 * boolDefect (u k) :=
      hδ_abs k ▸ abs_cube_sub_roundBit_le (u k)
    have hid3 : |δ 0| ^ 3 + |δ 1| ^ 3 + |δ 2| ^ 3 - 3 * (|δ 0| * |δ 1| * |δ 2|) =
        ((|δ 0| + |δ 1| + |δ 2|) *
          ((|δ 0| - |δ 1|) ^ 2 + (|δ 1| - |δ 2|) ^ 2 + (|δ 2| - |δ 0|) ^ 2)) / 2 := by
      ring
    have hge0 : 0 ≤ (|δ 0| + |δ 1| + |δ 2|) *
        ((|δ 0| - |δ 1|) ^ 2 + (|δ 1| - |δ 2|) ^ 2 + (|δ 2| - |δ 0|) ^ 2) :=
      mul_nonneg (by linarith [abs_nonneg (δ 0), abs_nonneg (δ 1), abs_nonneg (δ 2)])
        (by positivity)
    linarith [hcub 0, hcub 1, hcub 2]
  have hmul3 (x y z ax ay az : ℝ) (hx : |x| ≤ ax) (hy : |y| ≤ ay) (hz : |z| ≤ az) :
      |x * y * z| ≤ ax * ay * az := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)) hz (abs_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans hx) ((abs_nonneg _).trans hy))
  have hm1 : |δ 0 * a 1 * a 2| ≤ |δ 0| := by
    simpa only [mul_one] using hmul3 _ _ _ _ _ _ le_rfl (ha_abs 1) (ha_abs 2)
  have hm2 : |a 0 * δ 1 * a 2| ≤ |δ 1| := by
    simpa only [one_mul, mul_one] using hmul3 _ _ _ _ _ _ (ha_abs 0) le_rfl (ha_abs 2)
  have hm3 : |a 0 * a 1 * δ 2| ≤ |δ 2| := by
    simpa only [one_mul] using hmul3 _ _ _ _ _ _ (ha_abs 0) (ha_abs 1) le_rfl
  have hm4 : |δ 0 * δ 1 * a 2| ≤ |δ 0| * |δ 1| := by
    simpa only [mul_one] using hmul3 _ _ _ _ _ _ le_rfl le_rfl (ha_abs 2)
  have hm5 : |δ 0 * a 1 * δ 2| ≤ |δ 0| * |δ 2| := by
    simpa only [mul_one] using hmul3 _ _ _ _ _ _ le_rfl (ha_abs 1) le_rfl
  have hm6 : |a 0 * δ 1 * δ 2| ≤ |δ 1| * |δ 2| := by
    simpa only [one_mul] using hmul3 _ _ _ _ _ _ (ha_abs 0) le_rfl le_rfl
  have hm7 : |δ 0 * δ 1 * δ 2| = |δ 0| * |δ 1| * |δ 2| := by rw [abs_mul, abs_mul]
  have hnn (j : Fin 3) : 0 ≤ boolDefect (u j) := sq_nonneg _
  rw [hid, Fin.sum_univ_three]
  linarith [
    abs_add_le (δ 0 * a 1 * a 2 + a 0 * δ 1 * a 2 + a 0 * a 1 * δ 2 +
      δ 0 * δ 1 * a 2 + δ 0 * a 1 * δ 2 + a 0 * δ 1 * δ 2) (δ 0 * δ 1 * δ 2),
    abs_add_le (δ 0 * a 1 * a 2 + a 0 * δ 1 * a 2 + a 0 * a 1 * δ 2 +
      δ 0 * δ 1 * a 2 + δ 0 * a 1 * δ 2) (a 0 * δ 1 * δ 2),
    abs_add_le (δ 0 * a 1 * a 2 + a 0 * δ 1 * a 2 + a 0 * a 1 * δ 2 +
      δ 0 * δ 1 * a 2) (δ 0 * a 1 * δ 2),
    abs_add_le (δ 0 * a 1 * a 2 + a 0 * δ 1 * a 2 + a 0 * a 1 * δ 2) (δ 0 * δ 1 * a 2),
    abs_add_le (δ 0 * a 1 * a 2 + a 0 * δ 1 * a 2) (a 0 * a 1 * δ 2),
    abs_add_le (δ 0 * a 1 * a 2) (a 0 * δ 1 * a 2),
    hlin 0, hlin 1, hlin 2, hpair 0 1, hpair 0 2, hpair 1 2, htrip, hnn 0, hnn 1, hnn 2]

/-- **Completeness of degree-4 `ApproxSum` local verification**: if `w : BitString r → Bool`
satisfies every clause `(addr i, sign i)` (`i : BitString q`) and `G : BitString r → ℝ`
approximates `w` pointwise within `ε ∈ [0, 1]`, then the average Booleanity defect is at most
`4 * ε ^ 2` and the average degree-3 clause violation is at most `7 * ε`. -/
theorem approxSum_smooth_bounds_of_sat {q r : ℕ}
    (addr : BitString q → Fin 3 → BitString r) (sign : BitString q → Fin 3 → Bool)
    (w : BitString r → Bool) (G : BitString r → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsat : ∀ i : BitString q, ∃ j : Fin 3, w (addr i j) = sign i j)
    (happrox : ∀ y : BitString r, |G y - ((w y).toNat : ℝ)| ≤ ε) :
    (∑ y : BitString r, boolDefect (G y)) / (2 : ℝ) ^ r ≤ 4 * ε ^ 2 ∧
    (∑ i : BitString q, clauseViol3 (fun j => G (addr i j)) (sign i)) / (2 : ℝ) ^ q ≤ 7 * ε := by
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have hpt (y : BitString r) : boolDefect (G y) ≤ 4 * ε ^ 2 := by
      have ha := abs_le.mp (happrox y)
      have hab : |G y * (1 - G y)| ≤ 2 * ε := by
        rw [abs_mul]
        cases hw : w y
        · rw [hw, Bool.toNat_false, Nat.cast_zero, sub_zero] at ha
          have h1 : |G y| ≤ ε := abs_le.mpr ha
          have h2 : |1 - G y| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith [abs_nonneg (G y)]
        · rw [hw, Bool.toNat_true, Nat.cast_one] at ha
          have h1 : |1 - G y| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
          have h2 : |G y| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith [abs_nonneg (1 - G y)]
      have hsq := sq_le_sq' (by linarith [abs_nonneg (G y * (1 - G y))]) hab
      rw [sq_abs] at hsq
      dsimp only [boolDefect]
      linarith
    calc ∑ y : BitString r, boolDefect (G y)
        ≤ ∑ _y : BitString r, (4 * ε ^ 2) := Finset.sum_le_sum fun y _ => hpt y
      _ = 4 * ε ^ 2 * (2 : ℝ) ^ r := by
          rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat, mul_comm]
  · rw [div_le_iff₀ (by positivity)]
    have hpt (i : BitString q) : clauseViol3 (fun j => G (addr i j)) (sign i) ≤ 7 * ε := by
      have hbound (j : Fin 3) : |1 - litReal (G (addr i j)) (sign i j)| ≤
          if w (addr i j) = sign i j then ε else 1 + ε := by
        have ha := abs_le.mp (happrox (addr i j))
        cases hw : w (addr i j) <;> cases sign i j <;>
          simp only [hw, litReal, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero,
            Nat.cast_one, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, sub_zero] at ha ⊢ <;>
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hmax (j : Fin 3) : |1 - litReal (G (addr i j)) (sign i j)| ≤ 1 + ε :=
        (hbound j).trans (by split_ifs <;> linarith)
      obtain ⟨j₀, hj₀⟩ := hsat i
      have hj0 : |1 - litReal (G (addr i j₀)) (sign i j₀)| ≤ ε := by
        simpa only [hj₀, ↓reduceIte] using hbound j₀
      have hprod_le : |clauseViol3 (fun j => G (addr i j)) (sign i)| ≤ ε * (1 + ε) ^ 2 := by
        simp only [clauseViol3, abs_mul]
        rcases (show j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 by omega) with rfl | rfl | rfl
        · have := mul_le_mul (mul_le_mul hj0 (hmax 1) (abs_nonneg _) hε0) (hmax 2)
            (abs_nonneg _) (by positivity)
          linarith
        · have := mul_le_mul (mul_le_mul (hmax 0) hj0 (abs_nonneg _) (by linarith)) (hmax 2)
            (abs_nonneg _) (by positivity)
          linarith
        · have := mul_le_mul (mul_le_mul (hmax 0) (hmax 1) (abs_nonneg _) (by linarith)) hj0
            (abs_nonneg _) (by positivity)
          linarith
      have hsq1 : (1 + ε) ^ 2 ≤ 4 := by nlinarith
      have h4 : ε * (1 + ε) ^ 2 ≤ 7 * ε := by nlinarith
      exact (le_abs_self _).trans (hprod_le.trans h4)
    calc ∑ i : BitString q, clauseViol3 (fun j => G (addr i j)) (sign i)
        ≤ ∑ _i : BitString q, (7 * ε) := Finset.sum_le_sum fun i _ => hpt i
      _ = 7 * ε * (2 : ℝ) ^ q := by
          rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat, mul_comm]

/-- **Soundness of degree-4 `ApproxSum` local verification for any `α`-smooth 3-query verifier**:
if every query coordinate `j : Fin 3` hits each proof bit `y : BitString r` at most
`α * 2 ^ q / 2 ^ r` times, and `G : BitString r → ℝ` satisfies the degree-4 Booleanity bound
`𝔼_y[(G y * (1 - G y)) ^ 2] ≤ δ_b` and degree-3 clause-violation bound `𝔼_i[clauseViol3 G] ≤ δ_v`,
then the rounded Boolean assignment `w y := roundBit (G y)` violates at most
`δ_v + 3 * η + 3 * α * (1 / η + 16) * δ_b` fraction of clauses for every `η > 0`. -/
theorem exists_low_unsat_of_approxSum_smooth {q r : ℕ}
    (addr : BitString q → Fin 3 → BitString r) (sign : BitString q → Fin 3 → Bool)
    {α : ℝ}
    (hsmooth : ∀ (j : Fin 3) (y : BitString r),
      (#{i : BitString q | addr i j = y} : ℝ) * (2 : ℝ) ^ r ≤ α * (2 : ℝ) ^ q)
    (G : BitString r → ℝ) {δ_b δ_v η : ℝ} (hη : 0 < η)
    (hbool : (∑ y : BitString r, boolDefect (G y)) / (2 : ℝ) ^ r ≤ δ_b)
    (hviol :
      (∑ i : BitString q, clauseViol3 (fun j => G (addr i j)) (sign i)) / (2 : ℝ) ^ q ≤ δ_v) :
    let w : BitString r → Bool := fun y => roundBit (G y)
    (#{i : BitString q | ∀ j : Fin 3, w (addr i j) ≠ sign i j} : ℝ) / (2 : ℝ) ^ q ≤
      δ_v + 3 * η + 3 * α * (1 / η + 16) * δ_b := by
  intro w
  have hα : 0 ≤ α := by
    have h0 := hsmooth 0 (addr (fun _ => false) 0)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    have hlhs : 0 ≤ (#{i : BitString q | addr i 0 = addr (fun _ => false) 0} : ℝ) * (2 : ℝ) ^ r :=
      by positivity
    nlinarith
  have hpull (j : Fin 3) :
      (∑ i : BitString q, boolDefect (G (addr i j))) / (2 : ℝ) ^ q ≤ α * δ_b := by
    have hfiber : ∑ i : BitString q, boolDefect (G (addr i j)) =
        ∑ y : BitString r, (#{i : BitString q | addr i j = y} : ℝ) * boolDefect (G y) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => addr i j)
        (t := (univ : Finset (BitString r))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hfiber, div_le_iff₀ (by positivity)]
    have hbool' : ∑ y : BitString r, boolDefect (G y) ≤ δ_b * (2 : ℝ) ^ r :=
      (div_le_iff₀ (by positivity)).mp hbool
    calc ∑ y : BitString r, (#{i : BitString q | addr i j = y} : ℝ) * boolDefect (G y)
        ≤ ∑ y : BitString r, (α * (2 : ℝ) ^ q / (2 : ℝ) ^ r) * boolDefect (G y) :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr (hsmooth j y))
              (sq_nonneg _)
      _ = (α * (2 : ℝ) ^ q / (2 : ℝ) ^ r) * ∑ y : BitString r, boolDefect (G y) :=
          (Finset.mul_sum ..).symm
      _ ≤ (α * (2 : ℝ) ^ q / (2 : ℝ) ^ r) * (δ_b * (2 : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left hbool' (by positivity)
      _ = α * δ_b * (2 : ℝ) ^ q := by field_simp
  have hcount : (#{i : BitString q | ∀ j : Fin 3, w (addr i j) ≠ sign i j} : ℝ) =
      ∑ i : BitString q, clauseViol3 (fun j => ((w (addr i j)).toNat : ℝ)) (sign i) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [clauseViol3_roundBit_eq_ite]
    split_ifs <;> simp
  rw [hcount]
  have hsum_le :
      ∑ i : BitString q, clauseViol3 (fun j => ((w (addr i j)).toNat : ℝ)) (sign i) ≤
        (∑ i : BitString q, clauseViol3 (fun j => G (addr i j)) (sign i)) +
        3 * η * (2 : ℝ) ^ q +
        (1 / η + 16) * ∑ j : Fin 3, ∑ i : BitString q, boolDefect (G (addr i j)) := by
    calc ∑ i : BitString q, clauseViol3 (fun j => ((w (addr i j)).toNat : ℝ)) (sign i)
        ≤ ∑ i : BitString q, (clauseViol3 (fun j => G (addr i j)) (sign i) + 3 * η +
            (1 / η + 16) * ∑ j : Fin 3, boolDefect (G (addr i j))) :=
          Finset.sum_le_sum fun i _ => by
            have habs := abs_clauseViol3_sub_roundBit_le (fun j => G (addr i j)) (sign i) hη
            linarith [(abs_le.mp habs).1]
      _ = (∑ i : BitString q, clauseViol3 (fun j => G (addr i j)) (sign i)) +
            3 * η * (2 : ℝ) ^ q +
            (1 / η + 16) * ∑ j : Fin 3, ∑ i : BitString q, boolDefect (G (addr i j)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            BitString.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum,
            Finset.sum_comm]
          ring
  have hdiv := div_le_div_of_nonneg_right hsum_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ q)
  have h3pull : (∑ j : Fin 3, ∑ i : BitString q, boolDefect (G (addr i j))) / (2 : ℝ) ^ q ≤
      3 * (α * δ_b) := by
    rw [Finset.sum_div, Fin.sum_univ_three]
    linarith [hpull 0, hpull 1, hpull 2]
  have hcoeff_nn : 0 ≤ 1 / η + 16 := by positivity
  calc (∑ i : BitString q, clauseViol3 (fun j => ((w (addr i j)).toNat : ℝ)) (sign i)) / (2 : ℝ) ^ q
      ≤ (∑ i : BitString q, clauseViol3 (fun j => G (addr i j)) (sign i)) / (2 : ℝ) ^ q +
          3 * η + (1 / η + 16) *
            ((∑ j : Fin 3, ∑ i : BitString q, boolDefect (G (addr i j))) / (2 : ℝ) ^ q) :=
        hdiv.trans_eq (by field_simp)
    _ ≤ δ_v + 3 * η + (1 / η + 16) * (3 * (α * δ_b)) := by
        have hm := mul_le_mul_of_nonneg_left h3pull hcoeff_nn
        linarith
    _ = δ_v + 3 * η + 3 * α * (1 / η + 16) * δ_b := by ring

/-! ### Exact `AND_4` / `AND_3` `#SAT` monomial expansion for `boolDefect` and `clauseViol3` -/

/-- Monomial expansion of `((∑ t, u_t h_t) * (D - ∑ t, u_t h_t)) ^ 2 = D ^ 4 * boolDefect (G y)`
into integer-weighted conjunctions of at most 4 basis elements `B`. -/
@[expose] def boolDefectMonomials {B : Type*} (D : ℤ) (terms : List (ℤ × B)) :
    List (ℤ × List B) :=
  let gP : List (ℤ × List B) := terms.map fun t => (t.1, [t.2])
  let oneSubG : List (ℤ × List B) := (D, []) :: terms.map fun t => (-t.1, [t.2])
  let prod2 : List (ℤ × List B) :=
    gP.flatMap fun m₁ => oneSubG.map fun m₂ => (m₁.1 * m₂.1, m₁.2 ++ m₂.2)
  prod2.flatMap fun m₁ => prod2.map fun m₂ => (m₁.1 * m₂.1, m₁.2 ++ m₂.2)

/-- Every monomial emitted by `boolDefectMonomials` is a conjunction of at most 4 basis elements. -/
theorem forall_length_mem_boolDefectMonomials_le_four {B : Type*} (D : ℤ) (terms : List (ℤ × B)) :
    ∀ m ∈ boolDefectMonomials D terms, m.2.length ≤ 4 := by
  intro m hm
  dsimp only [boolDefectMonomials] at hm
  rcases List.mem_flatMap.mp hm with ⟨p₁, hp₁, hm'⟩
  rcases List.mem_map.mp hm' with ⟨p₂, hp₂, rfl⟩
  have h2 : ∀ p ∈ (terms.map fun t => (t.1, [t.2])).flatMap
      (fun m₁ => ((D, []) :: terms.map fun t => (-t.1, [t.2])).map fun m₂ =>
        (m₁.1 * m₂.1, m₁.2 ++ m₂.2)),
      p.2.length ≤ 2 := by
    intro p hp
    rcases List.mem_flatMap.mp hp with ⟨a, ha, hb⟩
    rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨b, hb', rfl⟩
    rcases List.mem_cons.mp hb' with rfl | hb''
    · simp
    · rcases List.mem_map.mp hb'' with ⟨_, _, rfl⟩
      simp
  simpa only [List.length_append] using Nat.add_le_add (h2 p₁ hp₁) (h2 p₂ hp₂)

private def zPolyEval {X B : Type*} (ev : B → X → Bool) (p : List (ℤ × List B)) (x : X) : ℤ :=
  (p.map fun m => m.1 * ((m.2.all fun b => ev b x).toNat : ℤ)).sum

private lemma zPolyEval_append {X B : Type*} (ev : B → X → Bool)
    (p q : List (ℤ × List B)) (x : X) :
    zPolyEval ev (p ++ q) x = zPolyEval ev p x + zPolyEval ev q x := by
  simp only [zPolyEval, List.map_append, List.sum_append]

private lemma zPolyEval_mul {X B : Type*} (ev : B → X → Bool)
    (p q : List (ℤ × List B)) (x : X) :
    zPolyEval ev (p.flatMap fun m₁ => q.map fun m₂ => (m₁.1 * m₂.1, m₁.2 ++ m₂.2)) x =
      zPolyEval ev p x * zPolyEval ev q x := by
  induction p with
  | nil => simp only [List.flatMap_nil, zPolyEval, List.map_nil, List.sum_nil, zero_mul]
  | cons m₁ p ih =>
    simp only [List.flatMap_cons] at ih ⊢
    rw [zPolyEval_append, ih]
    have hterm : zPolyEval ev (q.map fun m₂ => (m₁.1 * m₂.1, m₁.2 ++ m₂.2)) x =
        (m₁.1 * ((m₁.2.all fun b => ev b x).toNat : ℤ)) * zPolyEval ev q x := by
      clear ih
      induction q with
      | nil => simp only [List.map_nil, zPolyEval, List.sum_nil, mul_zero]
      | cons m₂ q ihq =>
        simp only [List.map_cons, zPolyEval, List.sum_cons, List.all_append] at ihq ⊢
        have hb : (((m₁.2.all fun b => ev b x) && (m₂.2.all fun b => ev b x)).toNat : ℤ) =
            ((m₁.2.all fun b => ev b x).toNat : ℤ) * ((m₂.2.all fun b => ev b x).toNat : ℤ) := by
          cases m₁.2.all fun b => ev b x <;> cases m₂.2.all fun b => ev b x <;> rfl
        rw [hb, ihq]
        ring
    rw [hterm]
    simp only [zPolyEval, List.map_cons, List.sum_cons]
    ring

private lemma sum_zPolyEval_eq_sum_counts {X B : Type*} [Fintype X] (ev : B → X → Bool)
    (p : List (ℤ × List B)) :
    (∑ x : X, zPolyEval ev p x) =
      (p.map fun m =>
        m.1 * ((Finset.univ.filter fun x : X => m.2.all fun b => ev b x).card : ℤ)).sum := by
  induction p with
  | nil => simp only [zPolyEval, List.map_nil, List.sum_nil, Finset.sum_const_zero]
  | cons m p ih =>
    simp only [zPolyEval, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih ⊢
    rw [ih, ← Finset.mul_sum]
    congr 2
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => by cases m.2.all fun b => ev b x <;> simp

/-- **Exact `AND_4` `#SAT` expansion of the Booleanity defect**: for integer denominator `D ≠ 0`
and integer-weighted terms `terms : List (ℤ × B)` representing `G(y) = (∑ t, t.1 * ev t.2 y) / D`,
`D ^ 4 * ∑ y, boolDefect (G y)` equals the exact `#SAT`-weighted sum over `boolDefectMonomials`. -/
theorem sum_boolDefect_eq_sum_monomials {r : ℕ} {B : Type*} (ev : B → BitString r → Bool)
    (D : ℤ) (terms : List (ℤ × B)) :
    (∑ y : BitString r,
        (((terms.map fun t => t.1 * ((ev t.2 y).toNat : ℤ)).sum *
          (D - (terms.map fun t => t.1 * ((ev t.2 y).toNat : ℤ)).sum)) ^ 2 : ℤ)) =
      ((boolDefectMonomials D terms).map fun m =>
        m.1 *
          ((Finset.univ.filter fun y : BitString r => m.2.all fun b => ev b y).card : ℤ)).sum := by
  rw [← sum_zPolyEval_eq_sum_counts ev]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only [boolDefectMonomials]
  rw [zPolyEval_mul, zPolyEval_mul, sq]
  have hg : zPolyEval ev (terms.map fun t => (t.1, [t.2])) y =
      (terms.map fun t => t.1 * ((ev t.2 y).toNat : ℤ)).sum := by
    simp only [zPolyEval, List.map_map]
    congr 1
    exact List.map_congr_left fun t _ => by simp
  have hone : zPolyEval ev ((D, []) :: terms.map fun t => (-t.1, [t.2])) y =
      D - (terms.map fun t => t.1 * ((ev t.2 y).toNat : ℤ)).sum := by
    simp only [zPolyEval, List.map_cons, List.all_nil, Bool.toNat_true, Nat.cast_one, mul_one,
      List.sum_cons]
    have hmap : (terms.map fun t => (-t.1, [t.2])).map
        (fun m => m.1 * ((m.2.all fun b => ev b y).toNat : ℤ)) =
        terms.map fun t => (-t.1) * ((ev t.2 y).toNat : ℤ) := by
      rw [List.map_map]
      exact List.map_congr_left fun t _ => by simp
    have hneg : (terms.map fun t => (-t.1) * ((ev t.2 y).toNat : ℤ)).sum =
        -(terms.map fun t => t.1 * ((ev t.2 y).toNat : ℤ)).sum := by
      clear hg hmap
      induction terms with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]
        ring
    rw [hmap, hneg]
    ring
  rw [hg, hone]

/-- Monomial expansion of `D ^ 3 * clauseViol3` into integer-weighted conjunctions of at most 3
basis elements `B` (where `litPoly j` encodes `D * (1 - litReal (G (addr i j)) (sign i j))`). -/
@[expose] def clauseViol3Monomials {B : Type*}
    (litPoly : Fin 3 → List (ℤ × List B)) : List (ℤ × List B) :=
  let p01 := (litPoly 0).flatMap fun m₁ => (litPoly 1).map fun m₂ => (m₁.1 * m₂.1, m₁.2 ++ m₂.2)
  p01.flatMap fun m₁ => (litPoly 2).map fun m₂ => (m₁.1 * m₂.1, m₁.2 ++ m₂.2)

/-- If each literal polynomial has degree at most `1`, every monomial in `clauseViol3Monomials` has
degree at most `3`. -/
theorem forall_length_mem_clauseViol3Monomials_le_three {B : Type*}
    (litPoly : Fin 3 → List (ℤ × List B))
    (hdeg : ∀ j : Fin 3, ∀ m ∈ litPoly j, m.2.length ≤ 1) :
    ∀ m ∈ clauseViol3Monomials litPoly, m.2.length ≤ 3 := by
  intro m hm
  dsimp only [clauseViol3Monomials] at hm
  rcases List.mem_flatMap.mp hm with ⟨p01, hp01, hm'⟩
  rcases List.mem_map.mp hm' with ⟨m2, hm2, rfl⟩
  rcases List.mem_flatMap.mp hp01 with ⟨m0, hm0, hp1⟩
  rcases List.mem_map.mp hp1 with ⟨m1, hm1, rfl⟩
  simp only [List.length_append]
  have h0 := hdeg 0 m0 hm0
  have h1 := hdeg 1 m1 hm1
  have h2 := hdeg 2 m2 hm2
  omega

/-- **Exact `AND_3` `#SAT` expansion of the degree-3 clause violation sum**. -/
theorem sum_clauseViol3_eq_sum_monomials {q : ℕ} {B : Type*} (ev : B → BitString q → Bool)
    (litPoly : Fin 3 → List (ℤ × List B)) :
    (∑ i : BitString q,
        ((litPoly 0).map fun m => m.1 * ((m.2.all fun b => ev b i).toNat : ℤ)).sum *
        ((litPoly 1).map fun m => m.1 * ((m.2.all fun b => ev b i).toNat : ℤ)).sum *
        ((litPoly 2).map fun m => m.1 * ((m.2.all fun b => ev b i).toNat : ℤ)).sum) =
      ((clauseViol3Monomials litPoly).map fun m =>
        m.1 *
          ((Finset.univ.filter fun i : BitString q => m.2.all fun b => ev b i).card : ℤ)).sum := by
  rw [← sum_zPolyEval_eq_sum_counts ev]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [clauseViol3Monomials]
  rw [zPolyEval_mul, zPolyEval_mul]
  rfl

end Cslib.Circuits.Boolean
