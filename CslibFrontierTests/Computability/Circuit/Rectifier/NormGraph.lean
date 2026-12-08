/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Rectifier.NormGraph
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Tests for projective norm-graph `OR`-circuit lower bounds

Client tests for `CslibFrontier.Computability.Circuit.Rectifier.NormGraph` and the asymmetric
Nechiporuk theorem in `CslibFrontier.Computability.Circuit.Rectifier.Basic`:

* concrete finite-field instantiations at `p = 2, 3, 5` and `s = 2, 3` checking exact vertex counts
  `p ^ s * (p - 1)`, exact matrix weights `p ^ s * (p - 1) * (p ^ s - 1)`,
  `IsRectangleFreeMatrix _ (s! + 1)`, and explicit asymmetric Nechiporuk `orComplexity` bounds;
* non-vacuity boundary witnesses for `projectiveNormMatrix` (both a `true` entry and a `false`
  entry), a sharp `s = 2` witness with `2! = 2` solutions over `ℚ` for
  `card_prod_linear_system_le_factorial`, and a direct `GaloisField 3 2` witness for
  `card_norm_system_le_factorial`;
* explicit exponent verification that `t = 4` (`s = 3`, `N^{7/4}`) strictly beats Brown's
  `K_{3,3}`-free exponent `N^{5/3}` (`(5 : ℚ) / 3 < 7 / 4` and
  `exists_gt_normGraph_beats_five_thirds`).
-/

public section

namespace CslibFrontierTests.NormGraph

open Cslib Cslib.Circuits Finset

/-! ### 1. Concrete finite-field instantiations (`p = 2, 3, 5`, `s = 2, 3`) -/

/-- Primality witness `Fact (Nat.Prime 2)`. -/
theorem prime_two : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Primality witness `Fact (Nat.Prime 3)`. -/
theorem prime_three : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Primality witness `Fact (Nat.Prime 5)`. -/
theorem prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem normGraph_concrete {p s n w k b : ℕ} [Fact p.Prime] (hs : s ≠ 0)
    (hn : p ^ s * (p - 1) = n) (hw : p ^ s * (p - 1) * (p ^ s - 1) = w)
    (hk : s.factorial + 1 = k) (hb : (b - 1) * (s * s.factorial) < w) :
    Fintype.card (NormVertex p s) = n ∧
      boolMatrixWeight (projectiveNormMatrix p s) = w ∧
      IsRectangleFreeMatrix (projectiveNormMatrix p s) k ∧
      b ≤ orComplexity (projectiveNormMatrix p s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (card_normVertex p hs).trans hn
  · exact (boolMatrixWeight_projectiveNormMatrix p hs).trans hw
  · exact hk ▸ isRectangleFreeMatrix_projectiveNormMatrix p hs
  · have h := weight_le_mul_orComplexity_projectiveNormMatrix p hs
    rw [hw] at h
    by_contra hlt
    have hle : orComplexity (projectiveNormMatrix p s) ≤ b - 1 := by omega
    have hmul : s * s.factorial * orComplexity (projectiveNormMatrix p s) ≤
        (b - 1) * (s * s.factorial) := by
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ hle
    omega

/-- `p = 2, s = 2`: `N = 4`, weight `12`, `3`-rectangle-free, `3 ≤ orComplexity`. -/
theorem normGraph_p2_s2 :
    let _ := prime_two
    Fintype.card (NormVertex 2 2) = 4 ∧
      boolMatrixWeight (projectiveNormMatrix 2 2) = 12 ∧
      IsRectangleFreeMatrix (projectiveNormMatrix 2 2) 3 ∧
      3 ≤ orComplexity (projectiveNormMatrix 2 2) :=
  let _ := prime_two
  normGraph_concrete (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `p = 2, s = 3` (`t = 4`): `N = 8`, weight `56`, `7`-rectangle-free, `4 ≤ orComplexity`. -/
theorem normGraph_p2_s3 :
    let _ := prime_two
    Fintype.card (NormVertex 2 3) = 8 ∧
      boolMatrixWeight (projectiveNormMatrix 2 3) = 56 ∧
      IsRectangleFreeMatrix (projectiveNormMatrix 2 3) 7 ∧
      4 ≤ orComplexity (projectiveNormMatrix 2 3) :=
  let _ := prime_two
  normGraph_concrete (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `p = 3, s = 2`: `N = 18`, weight `144`, `3`-rectangle-free, `36 ≤ orComplexity`. -/
theorem normGraph_p3_s2 :
    let _ := prime_three
    Fintype.card (NormVertex 3 2) = 18 ∧
      boolMatrixWeight (projectiveNormMatrix 3 2) = 144 ∧
      IsRectangleFreeMatrix (projectiveNormMatrix 3 2) 3 ∧
      36 ≤ orComplexity (projectiveNormMatrix 3 2) :=
  let _ := prime_three
  normGraph_concrete (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `p = 3, s = 3` (`t = 4`): `N = 54`, weight `1404`, `7`-rectangle-free, asymmetric Nechiporuk
gives `78 ≤ orComplexity` (vs. `39` from the symmetric `6 ^ 2 = 36` denominator) and
`54 ^ 7 ≤ 36 ^ 4 * orComplexity ^ 4`. -/
theorem normGraph_p3_s3 :
    let _ := prime_three
    Fintype.card (NormVertex 3 3) = 54 ∧
      boolMatrixWeight (projectiveNormMatrix 3 3) = 1404 ∧
      IsRectangleFreeMatrix (projectiveNormMatrix 3 3) 7 ∧
      78 ≤ orComplexity (projectiveNormMatrix 3 3) ∧
      54 ^ 7 ≤ 36 ^ 4 * (orComplexity (projectiveNormMatrix 3 3)) ^ 4 := by
  let _ := prime_three
  obtain ⟨hcard, hw, hfree, hor⟩ :=
    normGraph_concrete (p := 3) (s := 3) (n := 54) (w := 1404) (k := 7) (b := 78)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨hcard, hw, hfree, hor, ?_⟩
  have h := pow_card_normVertex_le_mul_orComplexity_projectiveNormMatrix 3 (s := 3) (by decide)
  simpa [Nat.factorial, hcard] using h

/-- `p = 5, s = 2`: `N = 100`, weight `2400`, `3`-rectangle-free, `600 ≤ orComplexity`. -/
theorem normGraph_p5_s2 :
    let _ := prime_five
    Fintype.card (NormVertex 5 2) = 100 ∧
      boolMatrixWeight (projectiveNormMatrix 5 2) = 2400 ∧
      IsRectangleFreeMatrix (projectiveNormMatrix 5 2) 3 ∧
      600 ≤ orComplexity (projectiveNormMatrix 5 2) :=
  let _ := prime_five
  normGraph_concrete (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `p = 5, s = 3` (`t = 4`): `N = 500`, weight `62000`, `7`-rectangle-free, asymmetric Nechiporuk
gives `3445 ≤ orComplexity` and `500 ^ 7 ≤ 36 ^ 4 * orComplexity ^ 4`. -/
theorem normGraph_p5_s3 :
    let _ := prime_five
    Fintype.card (NormVertex 5 3) = 500 ∧
      boolMatrixWeight (projectiveNormMatrix 5 3) = 62000 ∧
      IsRectangleFreeMatrix (projectiveNormMatrix 5 3) 7 ∧
      3445 ≤ orComplexity (projectiveNormMatrix 5 3) ∧
      500 ^ 7 ≤ 36 ^ 4 * (orComplexity (projectiveNormMatrix 5 3)) ^ 4 := by
  let _ := prime_five
  obtain ⟨hcard, hw, hfree, hor⟩ :=
    normGraph_concrete (p := 5) (s := 3) (n := 500) (w := 62000) (k := 7) (b := 3445)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨hcard, hw, hfree, hor, ?_⟩
  have h := pow_card_normVertex_le_mul_orComplexity_projectiveNormMatrix 5 (s := 3) (by decide)
  simpa [Nat.factorial, hcard] using h

/-! ### 2. Non-vacuity and sharpness witnesses -/

/-- Non-vacuity of `projectiveNormMatrix 3 3`: `(⟨0, 1⟩, ⟨1, 1⟩)` is `true` (since `N(1) = 1`),
while `(⟨0, 1⟩, ⟨0, 1⟩)` is `false` (since `N(0) = 0 ≠ 1`). -/
theorem projectiveNormMatrix_boundary_witness :
    let _ := prime_three
    projectiveNormMatrix 3 3 ⟨0, 1⟩ ⟨1, 1⟩ = true ∧
      projectiveNormMatrix 3 3 ⟨0, 1⟩ ⟨0, 1⟩ = false := by
  let _ := prime_three
  constructor
  · rw [projectiveNormMatrix_apply, zero_add, map_one, mul_one, Units.val_one]
  · rw [Bool.eq_false_iff, ne_eq, projectiveNormMatrix_apply, add_zero, Algebra.norm_zero, mul_one,
      Units.val_one]
    exact zero_ne_one

/-- Sharpness witness for `card_prod_linear_system_le_factorial` at `s = 2` over `ℚ`:
`(x_0 - 0)(x_1 - 0) = 0` and `(x_0 - 1)(x_1 - 1) = 0` has `2 = 2!` distinct solutions
`![0, 1]` and `![1, 0]`, meeting the `≤ 2!` bound with equality. -/
theorem krs_sharp_s2_witness :
    let S : Finset (Fin 2 → ℚ) := {![0, 1], ![1, 0]}
    #S = 2 ∧ #S ≤ (2 : ℕ).factorial := by
  intro S
  let a : Fin 2 → Fin 2 → ℚ := fun i _ => (i.val : ℚ)
  let b : Fin 2 → ℚ := fun _ => 0
  have hne : (![0, 1] : Fin 2 → ℚ) ≠ ![1, 0] := fun h => by
    have h0 := congrFun h 0
    norm_num at h0
  have hcard : #S = 2 := by simp [S, hne]
  have hle : #S ≤ (2 : ℕ).factorial := by
    refine card_prod_linear_system_le_factorial a (fun _ i₁ i₂ h => ?_) b S fun x hx i => ?_
    · dsimp only [a] at h
      exact Fin.ext (by exact_mod_cast h)
    · simp only [S, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> fin_cases i <;>
        simp [a, b, Fin.prod_univ_two]
  exact ⟨hcard, hle⟩

/-- Direct witness for `card_norm_system_le_factorial` in `GaloisField 3 2`: `y = 2` satisfies
`N(y - 0) = 1` and `N(y - 1) = 1`, with `{2}` bounded by `2! = 2`. -/
theorem norm_system_s2_witness :
    let _ := prime_three
    #({(2 : GaloisField 3 2)} : Finset (GaloisField 3 2)) = 1 ∧
      #({(2 : GaloisField 3 2)} : Finset (GaloisField 3 2)) ≤ (2 : ℕ).factorial := by
  let _ := prime_three
  let S : Finset (GaloisField 3 2) := {2}
  let u : Fin 2 → GaloisField 3 2 := ![0, 1]
  have hu : Function.Injective u := by
    intro i₁ i₂ h
    fin_cases i₁ <;> fin_cases i₂ <;> simp [u] at h ⊢
  refine ⟨card_singleton _,
    card_norm_system_le_factorial (p := 3) (s := 2) (by decide) u hu (fun _ => 1) S ?_⟩
  intro y hy i
  obtain rfl : y = 2 := mem_singleton.mp hy
  fin_cases i
  · change Algebra.norm (ZMod 3) ((2 : GaloisField 3 2) - 0) = 1
    rw [sub_zero, show (2 : GaloisField 3 2) = algebraMap (ZMod 3) (GaloisField 3 2) 2 from rfl,
      Algebra.norm_algebraMap]
    have hdim : Module.finrank (ZMod 3) (GaloisField 3 2) = 2 := by
      have hcard := GaloisField.card 3 2 (by decide)
      have hpow := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := GaloisField 3 2)
      rw [hcard, Nat.card_eq_fintype_card, ZMod.card 3] at hpow
      exact Nat.pow_right_injective (by decide : 1 < 3) hpow.symm
    rw [hdim]
    decide
  · change Algebra.norm (ZMod 3) ((2 : GaloisField 3 2) - 1) = 1
    rw [show (2 : GaloisField 3 2) - 1 = 1 by ring, map_one]

/-! ### 3. Strict exponent advantage `7 / 4 > 5 / 3` over Brown's `Ω(N^{5 / 3})` -/

/-- The `t = 4` (`s = 3`) projective norm-graph exponent `7 / 4` strictly exceeds Brown's
`K_{3,3}`-free exponent `5 / 3`, and `exists_gt_normGraph_beats_five_thirds` produces an explicit
`7`-free `n × n` matrix with `1000 * n ^ 5 < orComplexity A ^ 3`. -/
theorem normGraph_beats_brown_five_thirds_witness :
    ((5 : ℚ) / 3 < 7 / 4) ∧
      ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) Bool),
        100 < n ∧ IsRectangleFreeMatrix A 7 ∧ 1000 * n ^ 5 < (orComplexity A) ^ 3 :=
  ⟨by norm_num, exists_gt_normGraph_beats_five_thirds 1000 100⟩

end CslibFrontierTests.NormGraph
