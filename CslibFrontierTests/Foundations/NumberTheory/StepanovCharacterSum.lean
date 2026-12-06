/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.StepanovCharacterSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.NormNum.Prime

/-!
# Stepanov polynomial-method character sum bounds

Client checks for `CslibFrontier.Foundations.NumberTheory.StepanovCharacterSum` exercising:

* Hasse-derivative Frobenius identities (`hasseDeriv_expand_char_pow`, `hasseDeriv_pow_char_pow`)
  over `ZMod 3` and `ZMod 5`.
* Concrete small-prime-field instantiations over `ZMod 5` and `ZMod 7` (including the degree-one
  extension boundary `Module.finrank (ZMod 5) (ZMod 5) = 1`).
* Nontrivial-regime instantiations (`bound < |F|`) for all three character-sum bounds over
  `ZMod 1009` and `GaloisField 2 20`.
-/

public section

namespace CslibFrontierTests.StepanovCharacterSum

open Finset Polynomial

private theorem hammingNorm_single_one {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] [Zero β] [One β] (h10 : (1 : β) ≠ 0) (a : α) :
    hammingNorm (Pi.single (M := fun _ => β) a (1 : β)) = 1 := by
  refine Finset.card_eq_one.mpr ⟨a, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · simp [h10]
  · intro y hy
    by_contra hya
    exact (Finset.mem_filter.mp hy).2 (by simp [hya])

/-! ### Hasse-derivative Frobenius identities -/

theorem hasseDeriv_two_cube_zmod3 (f : (ZMod 3)[X]) :
    hasseDeriv 2 (f ^ 3) = 0 := by
  simpa using hasseDeriv_pow_char_pow (p := 3) 1 2 f

theorem hasseDeriv_three_cube_zmod3 (f : (ZMod 3)[X]) :
    hasseDeriv 3 (f ^ 3) = (hasseDeriv 1 f) ^ 3 := by
  simpa using hasseDeriv_pow_char_pow (p := 3) 1 3 f

theorem hasseDeriv_four_expand_zmod5 (f : (ZMod 5)[X]) :
    hasseDeriv 4 (expand (ZMod 5) 5 f) = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa using hasseDeriv_expand_char_pow (p := 5) 1 4 f

/-! ### Small prime-field and boundary witnesses -/

theorem quadraticChar_zmod5_singleton :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    |(∑ x : ZMod 5, (quadraticChar (ZMod 5) (∏ y ∈ ({0} : Finset (ZMod 5)), (x - y)) : ℝ))| ≤
      16 * 1 * Real.sqrt (Fintype.card (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  simpa using FiniteField.abs_sum_quadraticChar_prod_sub_le hchar
    (Finset.singleton_nonempty (0 : ZMod 5))

theorem quadraticChar_zmod7_pair :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    |(∑ x : ZMod 7, (quadraticChar (ZMod 7) (∏ y ∈ ({0, 1} : Finset (ZMod 7)), (x - y)) : ℝ))| ≤
      16 * 2 * Real.sqrt (Fintype.card (ZMod 7)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hchar : ringChar (ZMod 7) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hcard : ({0, 1} : Finset (ZMod 7)).card = 2 := Finset.card_pair zero_ne_one
  simpa [hcard] using FiniteField.abs_sum_quadraticChar_prod_sub_le hchar
    (Finset.insert_nonempty (0 : ZMod 7) {1})

/-- Degree-one extension boundary (`Module.finrank (ZMod 5) (ZMod 5) = 1`). -/
theorem artinSchreier_zmod5_boundary :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let u : ZMod 5 → ZMod 5 := Pi.single (M := fun _ => ZMod 5) (0 : ZMod 5) (1 : ZMod 5)
    ‖∑ x : ZMod 5,
        (ZMod.stdAddChar
          (∑ y : ZMod 5, Algebra.trace (ZMod 5) (ZMod 5) ((x - y)⁻¹) * u y) : ℂ)‖ ≤
      16 * (5 : ℝ) ^ 3 * 1 * (Real.sqrt (Fintype.card (ZMod 5)) + 1) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let u : ZMod 5 → ZMod 5 := Pi.single (M := fun _ => ZMod 5) (0 : ZMod 5) (1 : ZMod 5)
  have hu : hammingNorm u = 1 :=
    hammingNorm_single_one (one_ne_zero : (1 : ZMod 5) ≠ 0) (0 : ZMod 5)
  simpa [u, hu] using FiniteField.norm_sum_stdAddChar_trace_inv_sub_le (p := 5) u (by omega)

/-! ### Nontrivial-regime instantiations (`bound < |F|`) -/

theorem quadraticChar_zmod1009_nontrivial :
    have : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
    |(∑ x : ZMod 1009,
        (quadraticChar (ZMod 1009) (∏ y ∈ ({0} : Finset (ZMod 1009)), (x - y)) : ℝ))| ≤
      16 * 1 * Real.sqrt (Fintype.card (ZMod 1009)) ∧
      16 * 1 * Real.sqrt (Fintype.card (ZMod 1009)) < (Fintype.card (ZMod 1009) : ℝ) := by
  have : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  have hchar : ringChar (ZMod 1009) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hcard : Fintype.card (ZMod 1009) = 1009 := ZMod.card 1009
  refine ⟨?_, ?_⟩
  · simpa using FiniteField.abs_sum_quadraticChar_prod_sub_le hchar (Finset.singleton_nonempty 0)
  · rw [hcard]
    have hsq : Real.sqrt (1009 : ℝ) < 1009 / 16 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    norm_num
    linarith

theorem paley_zmod1009_nontrivial :
    have : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
    let K : ZMod 1009 → ZMod 1009 → ZMod 2 := fun x y =>
      @ite _ (x ≠ y ∧ IsSquare (y - x)) (Classical.propDecidable _) 1 0
    ‖∑ x : ZMod 1009,
        (ZMod.stdAddChar
          (∑ y : ZMod 1009,
            K x y * Pi.single (M := fun _ => ZMod 2) (0 : ZMod 1009) (1 : ZMod 2) y) : ℂ)‖ ≤
      17 * 1 * (Real.sqrt (Fintype.card (ZMod 1009)) + 1) ∧
      17 * 1 * (Real.sqrt (Fintype.card (ZMod 1009)) + 1) < (Fintype.card (ZMod 1009) : ℝ) := by
  have : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  have hu : hammingNorm (Pi.single (M := fun _ => ZMod 2) (0 : ZMod 1009) (1 : ZMod 2)) = 1 :=
    hammingNorm_single_one (by decide : (1 : ZMod 2) ≠ 0) (0 : ZMod 1009)
  have hchar : ringChar (ZMod 1009) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hK : ∀ x y : ZMod 1009, x ≠ y →
      ((@ite _ (x ≠ y ∧ IsSquare (y - x)) (Classical.propDecidable _) (1 : ZMod 2) 0) = 1 ↔
        IsSquare (y - x)) := fun x y hxy => by
    split_ifs with h
    · exact ⟨fun _ => h.2, fun _ => rfl⟩
    · exact ⟨fun h01 => absurd h01 (by decide), fun hsq => absurd ⟨hxy, hsq⟩ h⟩
  have hcard : Fintype.card (ZMod 1009) = 1009 := ZMod.card 1009
  refine ⟨?_, ?_⟩
  · have hbd := FiniteField.norm_sum_stdAddChar_of_isSquare_sub hchar
      (fun x y : ZMod 1009 =>
        @ite _ (x ≠ y ∧ IsSquare (y - x)) (Classical.propDecidable _) (1 : ZMod 2) 0)
      hK (Pi.single (M := fun _ => ZMod 2) (0 : ZMod 1009) (1 : ZMod 2)) (by omega)
    rw [hu, Nat.cast_one] at hbd
    exact hbd
  · rw [hcard]
    have hsq : Real.sqrt (1009 : ℝ) < 32 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    norm_num
    linarith

theorem artinSchreier_gf2_nontrivial {n : ℕ} (hn : n = 20)
    [Fintype (GaloisField 2 n)] [DecidableEq (GaloisField 2 n)] :
    ‖∑ x : GaloisField 2 n,
        (ZMod.stdAddChar
          (∑ y : GaloisField 2 n,
            Algebra.trace (ZMod 2) (GaloisField 2 n) ((x - y)⁻¹) *
              Pi.single (M := fun _ => ZMod 2) (0 : GaloisField 2 n) (1 : ZMod 2) y) : ℂ)‖ ≤
      16 * (2 : ℝ) ^ 3 * 1 * (Real.sqrt (Fintype.card (GaloisField 2 n)) + 1) ∧
      16 * (2 : ℝ) ^ 3 * 1 * (Real.sqrt (Fintype.card (GaloisField 2 n)) + 1) <
        (Fintype.card (GaloisField 2 n) : ℝ) := by
  let u : GaloisField 2 n → ZMod 2 := Pi.single (M := fun _ => ZMod 2) 0 1
  have hu : hammingNorm u = 1 :=
    hammingNorm_single_one (by decide : (1 : ZMod 2) ≠ 0) (0 : GaloisField 2 n)
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ 20 := by
    subst hn
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 20 (by decide)]
  refine ⟨?_, ?_⟩
  · simpa [u, hu] using FiniteField.norm_sum_stdAddChar_trace_inv_sub_le u (by omega)
  · rw [hcard]
    have hsqrt : Real.sqrt (((2 ^ 20 : ℕ) : ℝ)) = 1024 := by
      rw [show ((2 ^ 20 : ℕ) : ℝ) = (1024 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num

end CslibFrontierTests.StepanovCharacterSum
