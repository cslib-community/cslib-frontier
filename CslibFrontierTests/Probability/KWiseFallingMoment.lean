/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Probability.KWiseIndependent.FallingMoment
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.NormNum

/-!
# Concrete Boundary Tests for `KWiseIndependent.FallingMoment`

Exercises non-vacuous concrete `IsKWiseIndependentHash` witnesses across boundary cases:
1. `r = 0` boundary on `id : (Bool → Fin 4) → Bool → Fin 4`, evaluating `0! * 𝔼 choose 0 = 1` and
   `0! * dens = 1` alongside `expect_choose_hit_le` and `dens_card_hit_ge_le` (`≤ (1 / 2) ^ 0`).
2. Empty `R = ∅` boundary with `r = 2` and `μ = 0`, exercising `expect_choose_hit_le` and
   `dens_card_hit_ge_le` alongside exact `dens = 0`.
3. Non-trivial `r = 2` hitting events:
   - `id : (Bool → Fin 4) → Bool → Fin 4` with `P _ y := y = 0` (`μ = 1 / 2`), verifying exact
     density `1 / 16` alongside the sub-unit falling-moment tail bound `2! * dens ≤ (1 / 2) ^ 2`.
   - `id : (Fin 3 → Bool) → Fin 3 → Bool` with `P _ b := b = true` (`μ = 3 / 2`), evaluating exact
     `𝔼 choose 2 = 3 / 4`, exact `dens = 1 / 2`, and the strict gap `1 / 2 < 3 / 4` alongside
     `expect_choose_hit_le` (`2! * 𝔼 choose 2 ≤ (3 / 2) ^ 2`).
4. Low-bit mask projection (`isKWiseIndependentHash_mask_le`) on `Fin (2 ^ 2)` to `sOut = 1`
   (pair density `1 / 4` on `false ↦ 0, true ↦ 1`) and `sOut = 0` (density `1`).
-/

public section

namespace CslibFrontierTests.Probability.KWiseFallingMoment

open Finset Fintype Cslib.Probability
open scoped BigOperators

/-- Identity hash family on `Bool → Fin (2 ^ 2)` used across concrete falling-moment tests. -/
abbrev idBoolFin4 : (Bool → Fin (2 ^ 2)) → Bool → Fin (2 ^ 2) := id

private theorem hmean_boolFin4 :
    ∑ _ ∈ (Finset.univ : Finset Bool),
      (𝔼 y : Fin (2 ^ 2), if y = (0 : Fin (2 ^ 2)) then (1 : ℝ) else 0) = 1 / 2 := by
  have h1 : (𝔼 y : Fin (2 ^ 2), if y = (0 : Fin (2 ^ 2)) then (1 : ℝ) else 0) = 1 / 4 := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.card_fin]
    norm_num
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, h1]
  norm_num

/-- Boundary `r = 0`: evaluates `0! * 𝔼 choose 0 = 1` and `0! * dens = 1` alongside
`expect_choose_hit_le` and `dens_card_hit_ge_le` (`≤ (1 / 2) ^ 0 = 1`). -/
theorem test_fallingMoment_r0 :
    ((0 : ℕ).factorial : ℝ) *
        (𝔼 t : Bool → Fin (2 ^ 2),
          (((#{z ∈ (Finset.univ : Finset Bool) | idBoolFin4 t z = 0}).choose 0 : ℕ) : ℝ)) = 1 ∧
      ((0 : ℕ).factorial : ℝ) *
        (𝔼 t : Bool → Fin (2 ^ 2),
          (((#{z ∈ (Finset.univ : Finset Bool) | idBoolFin4 t z = 0}).choose 0 : ℕ) : ℝ)) ≤
          (1 / 2 : ℝ) ^ 0 ∧
      ((0 : ℕ).factorial : ℝ) *
        (dens ({t : Bool → Fin (2 ^ 2) |
          0 ≤ #{z ∈ (Finset.univ : Finset Bool) | idBoolFin4 t z = 0}} :
            Finset (Bool → Fin (2 ^ 2))) : ℝ) = 1 ∧
      ((0 : ℕ).factorial : ℝ) *
        (dens ({t : Bool → Fin (2 ^ 2) |
          0 ≤ #{z ∈ (Finset.univ : Finset Bool) | idBoolFin4 t z = 0}} :
            Finset (Bool → Fin (2 ^ 2))) : ℝ) ≤ (1 / 2 : ℝ) ^ 0 := by
  have hexp := expect_choose_hit_le (isKWiseIndependentHash_id (X := Bool) (Y := Fin (2 ^ 2)) 0)
    Finset.univ (fun _ y => y = 0) hmean_boolFin4.le
  have htail := dens_card_hit_ge_le (isKWiseIndependentHash_id (X := Bool) (Y := Fin (2 ^ 2)) 0)
    Finset.univ (fun _ y => y = 0) hmean_boolFin4.le
  refine ⟨by simp, hexp, ?_, htail⟩
  have huniv : ({t : Bool → Fin (2 ^ 2) |
      0 ≤ #{z ∈ (Finset.univ : Finset Bool) | idBoolFin4 t z = 0}} :
        Finset (Bool → Fin (2 ^ 2))) = Finset.univ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, Nat.zero_le, and_self]
  rw [huniv, Finset.dens_univ]
  norm_num

/-- Empty `R = ∅` boundary with `r = 2` and `μ = 0`: verifies `expect_choose_hit_le`,
`dens_card_hit_ge_le`, and exact `dens = 0`. -/
theorem test_fallingMoment_empty :
    ((2 : ℕ).factorial : ℝ) *
        (𝔼 t : Bool → Fin (2 ^ 2),
          (((#{z ∈ (∅ : Finset Bool) | idBoolFin4 t z = 0}).choose 2 : ℕ) : ℝ)) ≤ (0 : ℝ) ^ 2 ∧
      ((2 : ℕ).factorial : ℝ) *
        (dens ({t : Bool → Fin (2 ^ 2) |
          2 ≤ #{z ∈ (∅ : Finset Bool) | idBoolFin4 t z = 0}} :
            Finset (Bool → Fin (2 ^ 2))) : ℝ) ≤ (0 : ℝ) ^ 2 ∧
      (dens ({t : Bool → Fin (2 ^ 2) |
        2 ≤ #{z ∈ (∅ : Finset Bool) | idBoolFin4 t z = 0}} :
          Finset (Bool → Fin (2 ^ 2))) : ℝ) = 0 := by
  have hmean : ∑ _ ∈ (∅ : Finset Bool),
      (𝔼 y : Fin (2 ^ 2), if y = (0 : Fin (2 ^ 2)) then (1 : ℝ) else 0) ≤ (0 : ℝ) := by
    simp
  have hexp := expect_choose_hit_le (isKWiseIndependentHash_id (X := Bool) (Y := Fin (2 ^ 2)) 2)
    ∅ (fun _ y => y = 0) hmean
  have htail := dens_card_hit_ge_le (isKWiseIndependentHash_id (X := Bool) (Y := Fin (2 ^ 2)) 2)
    ∅ (fun _ y => y = 0) hmean
  refine ⟨hexp, htail, ?_⟩
  simp [Finset.dens]

/-- Concrete non-trivial `r = 2` hitting event on `Bool → Fin 4` (`μ = 1 / 2`): exactly `1 / 16` of
seeds hit `0` at both points, and `dens_card_hit_ge_le` gives `2! * dens ≤ (1 / 2) ^ 2 = 1 / 4`. -/
theorem test_fallingMoment_boolFin4 :
    (dens ({t : Bool → Fin (2 ^ 2) |
        2 ≤ #{z ∈ (Finset.univ : Finset Bool) | idBoolFin4 t z = 0}} :
          Finset (Bool → Fin (2 ^ 2))) : ℝ) = 1 / 16 ∧
      ((2 : ℕ).factorial : ℝ) *
        (dens ({t : Bool → Fin (2 ^ 2) |
          2 ≤ #{z ∈ (Finset.univ : Finset Bool) | idBoolFin4 t z = 0}} :
            Finset (Bool → Fin (2 ^ 2))) : ℝ) ≤ (1 / 2 : ℝ) ^ 2 := by
  have htail := dens_card_hit_ge_le (isKWiseIndependentHash_id (X := Bool) (Y := Fin (2 ^ 2)) 2)
    Finset.univ (fun _ y => y = 0) hmean_boolFin4.le
  refine ⟨?_, htail⟩
  have hcard : #{t : Bool → Fin (2 ^ 2) |
      2 ≤ #{z ∈ (Finset.univ : Finset Bool) | idBoolFin4 t z = 0}} = 1 := by
    decide
  rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, hcard]
  norm_num [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Concrete `r = 2` hitting event on `Fin 3 → Bool` (`μ = 3 / 2`) where `#hit = 3` gives
`3.choose 2 = 3 > 1`: evaluates exact `𝔼 choose 2 = 3 / 4`, exact `dens = 1 / 2`, strict gap
`dens < 𝔼 choose 2`, and `expect_choose_hit_le` (`2! * 𝔼 choose 2 ≤ (3 / 2) ^ 2`). -/
theorem test_fallingMoment_fin3Bool :
    (𝔼 t : Fin 3 → Bool,
        (((#{z ∈ (Finset.univ : Finset (Fin 3)) | t z = true}).choose 2 : ℕ) : ℝ)) = 3 / 4 ∧
      (dens ({t : Fin 3 → Bool |
        2 ≤ #{z ∈ (Finset.univ : Finset (Fin 3)) | t z = true}} :
          Finset (Fin 3 → Bool)) : ℝ) = 1 / 2 ∧
      (dens ({t : Fin 3 → Bool |
        2 ≤ #{z ∈ (Finset.univ : Finset (Fin 3)) | t z = true}} :
          Finset (Fin 3 → Bool)) : ℝ) <
        (𝔼 t : Fin 3 → Bool,
          (((#{z ∈ (Finset.univ : Finset (Fin 3)) | t z = true}).choose 2 : ℕ) : ℝ)) ∧
      ((2 : ℕ).factorial : ℝ) *
        (𝔼 t : Fin 3 → Bool,
          (((#{z ∈ (Finset.univ : Finset (Fin 3)) | t z = true}).choose 2 : ℕ) : ℝ)) ≤
          (3 / 2 : ℝ) ^ 2 := by
  have hmean : ∑ _ ∈ (Finset.univ : Finset (Fin 3)),
      (𝔼 y : Bool, if y = true then (1 : ℝ) else 0) ≤ (3 / 2 : ℝ) := by
    have h1 : (𝔼 y : Bool, if y = true then (1 : ℝ) else 0) = 1 / 2 := by
      rw [Fintype.expect_bool]
      norm_num
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h1]
    norm_num
  have hexp := expect_choose_hit_le (isKWiseIndependentHash_id (X := Fin 3) (Y := Bool) 2)
    Finset.univ (fun _ b => b = true) hmean
  have hexp_eq :
      (𝔼 t : Fin 3 → Bool,
        (((#{z ∈ (Finset.univ : Finset (Fin 3)) | t z = true}).choose 2 : ℕ) : ℝ)) = 3 / 4 := by
    have hsum : ∑ t : Fin 3 → Bool,
        (#{z ∈ (Finset.univ : Finset (Fin 3)) | t z = true}).choose 2 = 6 := by
      decide
    rw [Fintype.expect_eq_sum_div_card, ← Nat.cast_sum, hsum]
    norm_num [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hdens_eq :
      (dens ({t : Fin 3 → Bool |
        2 ≤ #{z ∈ (Finset.univ : Finset (Fin 3)) | t z = true}} :
          Finset (Fin 3 → Bool)) : ℝ) = 1 / 2 := by
    have hcard : #{t : Fin 3 → Bool |
        2 ≤ #{z ∈ (Finset.univ : Finset (Fin 3)) | t z = true}} = 4 := by
      decide
    rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, hcard]
    norm_num [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  refine ⟨hexp_eq, hdens_eq, ?_, hexp⟩
  rw [hexp_eq, hdens_eq]
  norm_num

/-- Concrete low-bit mask projection (`isKWiseIndependentHash_mask_le`) on `Fin (2 ^ 2)` to
`sOut = 1` (pair density `1 / 4` on `false ↦ 0, true ↦ 1`) and `sOut = 0` (density `1`). -/
theorem test_mask_le_concrete :
    let H1 : (Bool → Fin (2 ^ 2)) → Bool → Fin (2 ^ 1) :=
      fun t x => ⟨(idBoolFin4 t x).val &&& (2 ^ 1 - 1),
        Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos 1) Nat.one_pos)⟩
    let H0 : (Bool → Fin (2 ^ 2)) → Bool → Fin (2 ^ 0) :=
      fun t x => ⟨(idBoolFin4 t x).val &&& (2 ^ 0 - 1),
        Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos 0) Nat.one_pos)⟩
    dens {t : Bool → Fin (2 ^ 2) |
        (Finset.univ : Finset Bool).restrict (H1 t) =
          fun z => if z.val then ⟨1, by decide⟩ else ⟨0, by decide⟩} = 1 / 4 ∧
      dens {t : Bool → Fin (2 ^ 2) |
        (Finset.univ : Finset Bool).restrict (H0 t) = fun _ => ⟨0, by decide⟩} = 1 := by
  have h1 : IsKWiseIndependentHash 2
      (fun (t : Bool → Fin (2 ^ 2)) (x : Bool) =>
        (⟨(idBoolFin4 t x).val &&& (2 ^ 1 - 1),
          Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos 1) Nat.one_pos)⟩ : Fin (2 ^ 1))) :=
    isKWiseIndependentHash_mask_le (b := 2) (sOut := 1) (by decide)
      (isKWiseIndependentHash_id (X := Bool) (Y := Fin (2 ^ 2)) 2)
  have h0 : IsKWiseIndependentHash 2
      (fun (t : Bool → Fin (2 ^ 2)) (x : Bool) =>
        (⟨(idBoolFin4 t x).val &&& (2 ^ 0 - 1),
          Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos 0) Nat.one_pos)⟩ : Fin (2 ^ 0))) :=
    isKWiseIndependentHash_mask_le (b := 2) (sOut := 0) (by decide)
      (isKWiseIndependentHash_id (X := Bool) (Y := Fin (2 ^ 2)) 2)
  refine ⟨?_, ?_⟩
  · have hd := h1.dens_filter_restrict_eq (T := Finset.univ) (by decide)
      (fun z => if z.val then ⟨1, by decide⟩ else ⟨0, by decide⟩)
    rw [hd]
    norm_num [Fintype.card_fin]
  · have hd := h0.dens_filter_restrict_eq (T := Finset.univ) (by decide)
      (fun _ => ⟨0, by decide⟩)
    rw [hd]
    norm_num [Fintype.card_fin]

end CslibFrontierTests.Probability.KWiseFallingMoment
