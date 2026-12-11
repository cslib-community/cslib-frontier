/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Foundations.Data.Code.Hadamard
import CslibFrontier.Foundations.Data.Code.ListDecoding.JohnsonBound
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.ComputeDegree

/-!
# List decodability and Johnson bound: sharpness and boundary witnesses

1. Ternary length-3 distance-2 code: `(1/3, 4)`-list-decodable while at the exact Johnson
   boundary `ρ = J_3(2/3) = 2/3` the ball around `0` contains `7 > 4` codewords (`ε > 0` needed).
2. Binary Hadamard code sharpness at `ρ = J_2(1/2) = 1/2`: `(3/8, 16)`-list-decodable for every
   dimension, yet NOT `(1/2, 16)`-list-decodable at `k = 5` (all `32` codewords lie in the ball).
3. Binary simplex code (`n = 7, d = 4`) matching the finite Johnson bound `M = 7` at `e = 3`.
4. Reed–Solomon over `ℚ` (`n = 7, k = 3, e = 3`): explicit two-codeword witness beyond unique
   decoding (`e = 2`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.JohnsonBound

open Cslib Cslib.BitString Cslib.Code Finset Polynomial

/-! ### 1. Ternary code boundary at `ρ = J_3(2 / 3) = 2 / 3` -/

private def ternaryEncode (p : Fin 3 × Fin 3) : Fin 3 → Fin 3 := ![p.1, p.2, p.1 + p.2]
private def ternaryFin3 : Finset (Fin 3 → Fin 3) := univ.image ternaryEncode

private theorem le_minDist_ternaryFin3 :
    ((2 : ℕ) : ℕ∞) ≤ minDist (ternaryFin3 : Set (Fin 3 → Fin 3)) := by
  rw [le_minDist_iff]
  intro x hx y hy hxy
  have hdec : ∀ x ∈ ternaryFin3, ∀ y ∈ ternaryFin3, x ≠ y → 2 ≤ hammingDist x y := by decide
  exact_mod_cast hdec x hx y hy hxy

example : IsListDecodable (ternaryFin3 : Set (Fin 3 → Fin 3)) (1 / 3) 4 ∧
    #{c ∈ ternaryFin3 | (hammingDist c (fun _ => 0) : ℝ) ≤ (2 / 3 : ℝ) * 3} = 7 := by
  refine ⟨?_, by norm_num; decide⟩
  have h := isListDecodable_of_le_johnsonRadius (α := Fin 3) (by simp)
    le_minDist_ternaryFin3 (ε := 1 / 3) (ρ := 1 / 3) (by norm_num) (by
      simp only [Fintype.card_fin, Nat.cast_ofNat, johnsonRadius]; norm_num)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  convert h using 1
  symm; exact Nat.floor_eq_iff (by norm_num) |>.2 ⟨by norm_num, by norm_num⟩

/-! ### 2. Binary Hadamard code sharpness at `ρ = J_2(1 / 2) = 1 / 2` -/

/-- All `32` codewords of the length-32 Hadamard code lie within distance `1 / 2` of `0`, so the
code is NOT `(1 / 2, 16)`-list-decodable even though `(3 / 8, 16)` holds at every dimension. -/
example : ¬ IsListDecodable (Set.range (hadamardCode (ι := Fin 5))) (1 / 2) 16 := by
  intro h
  have h0 := h (fun _ => false)
  have hzero : hadamardCode (0 : Fin 5 → Bool) = fun _ => false := by
    ext a; simp [hadamardCode_apply, Bool.zero_eq_false]
  have hsub : Set.range (hadamardCode (ι := Fin 5)) ⊆
      {c ∈ Set.range (hadamardCode (ι := Fin 5)) |
        (hammingDist c (fun _ => false) : ℝ) ≤ (1 / 2 : ℝ) * Fintype.card (Fin 5 → Bool)} := by
    rintro c ⟨x, rfl⟩
    refine ⟨⟨x, rfl⟩, ?_⟩
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    by_cases hx : x = 0
    · subst hx; rw [hzero, hammingDist_self]; norm_num
    · have h2 := two_mul_hammingDist_hadamardCode hx
      rw [hzero, Fintype.card_fin] at h2
      have hle : hammingDist (hadamardCode x) (fun _ => false) ≤ 16 := by omega
      have hleR : (hammingDist (hadamardCode x) (fun _ => false) : ℝ) ≤ 16 := by exact_mod_cast hle
      exact hleR.trans (by norm_num)
  have henc := (Set.encard_le_encard hsub).trans h0
  have hcard : (Set.range (hadamardCode (ι := Fin 5))).encard = 32 := by
    rw [← Set.image_univ, hadamardCode_injective.encard_image, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  rw [hcard] at henc
  norm_num at henc

/-! ### 3. Binary simplex code (`n = 7, d = 4`) and Reed–Solomon over `ℚ` -/

private def nonzeroVecs3 : Fin 7 → Fin 3 → Bool :=
  ![![true, false, false], ![false, true, false], ![false, false, true],
    ![true, true, false], ![true, false, true], ![false, true, true],
    ![true, true, true]]

private def simplex3 : Finset (Fin 7 → Bool) :=
  univ.image fun x j => hadamardCode x (nonzeroVecs3 j)

example :
    #{c ∈ simplex3 | hammingDist c (fun _ => true) ≤ 3} = 7 ∧
    #{c ∈ simplex3 | hammingDist c (fun _ => false) ≤ 4} = 8 := by
  decide

example :
    IsListDecodable (reedSolomon (fun i : Fin 7 => (i : ℚ)) 3 : Set (Fin 7 → ℚ)) (3 / 7) 642 ∧
    (∃ c₁ c₂ : Fin 7 → ℚ, c₁ ≠ c₂ ∧
      c₁ ∈ reedSolomon (fun i : Fin 7 => (i : ℚ)) 3 ∧
      c₂ ∈ reedSolomon (fun i : Fin 7 => (i : ℚ)) 3 ∧
      hammingDist c₁ ![0, 0, 2, 6, 12, 0, 0] ≤ 3 ∧
      hammingDist c₂ ![0, 0, 2, 6, 12, 0, 0] ≤ 3) := by
  have hinj : Function.Injective (fun i : Fin 7 => (i : ℚ)) := fun i j h =>
    Fin.ext (Nat.cast_injective h)
  have hsqrt : Real.sqrt (((3 - 1 : ℕ) : ℝ) / Fintype.card (Fin 7)) ≤ 1 - 3 / 7 - 1 / 30 := by
    rw [Fintype.card_fin]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h := isListDecodable_reedSolomon hinj (k := 3) (by decide) (by decide)
    (ε := 1 / 30) (ρ := 3 / 7) (by norm_num) (by linarith)
  simp only [Fintype.card_fin] at h
  have hlist :
      IsListDecodable (reedSolomon (fun i : Fin 7 => (i : ℚ)) 3 : Set (Fin 7 → ℚ)) (3 / 7) 642 := by
    convert h using 1
    exact (Nat.floor_eq_iff (by norm_num) |>.2 ⟨by norm_num, by norm_num⟩).symm
  refine ⟨hlist, 0, (fun i : Fin 7 => (i : ℚ) * ((i : ℚ) - 1)), ?_,
    Submodule.zero_mem _, ?_, ?_, ?_⟩
  · intro heq
    have h2 := congrFun heq 2
    norm_num at h2
  · have hfn : (fun i : Fin 7 => (i : ℚ) * ((i : ℚ) - 1)) =
        fun i : Fin 7 => (X * (X - 1) : ℚ[X]).eval (i : ℚ) := by
      ext i
      simp
    rw [hfn]
    exact eval_mem_reedSolomon _ (by compute_degree!)
  · have hsub : ({i : Fin 7 | (0 : Fin 7 → ℚ) i ≠ ![0, 0, 2, 6, 12, 0, 0] i} :
        Finset (Fin 7)) ⊆ {2, 3, 4} := by
      intro i hi
      rw [mem_filter] at hi
      fin_cases i <;> simp_all
    exact (card_le_card hsub).trans (by decide : #({2, 3, 4} : Finset (Fin 7)) ≤ 3)
  · have hsub : ({i : Fin 7 | (i : ℚ) * ((i : ℚ) - 1) ≠ ![0, 0, 2, 6, 12, 0, 0] i} :
        Finset (Fin 7)) ⊆ {5, 6} := by
      intro i hi
      rw [mem_filter] at hi
      fin_cases i <;> simp_all <;> norm_num at *
    exact (card_le_card hsub).trans (by decide : #({5, 6} : Finset (Fin 7)) ≤ 3)

end CslibFrontierTests.JohnsonBound
