/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Formula.SchattenInvolutionAndParity
import Mathlib.Tactic.NormNum

/-!
# Tests for `SchattenInvolutionAndParity`

Witness checks for exact Schatten-`2m` trace powers, Frobenius block submodularity, `p = 4`
submodularity counterexamples, `OR_n` invalidation, even-word trace collapse over `ℤ`, the `p = 2`
and `p = 4` adversary ceilings (including the `n = 0` boundary), and exact `PARITY_n` tightness.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.Formula.SchattenInvolutionAndParity

open Cslib.Circuits.Boolean

example : schattenTracePow 2 (fun (_ : Fin 2) (_ : Fin 3) => (1 : ℚ)) = 36 := by
  rw [schattenTracePow_const_one (by decide : 0 < 2)]
  norm_num

example :
    schattenTracePow 2 (fun (_ : Fin 2) (_ : Fin 2) => (0 : ℚ)) = 0 :=
  (schattenTracePow_eq_zero_iff (by decide : 0 < 2) _).mpr rfl

example :
    ∃ (M : Matrix (Fin 3) (Fin 3) ℝ) (A₁ A₂ B₁ B₂ : Finset (Fin 3)),
      Real.sqrt (schattenTracePow 2 (restrictRect M (· ∈ A₁) (· ∈ B₁))) +
          Real.sqrt (schattenTracePow 2 (restrictRect M (· ∈ A₂) (· ∈ B₂))) <
        Real.sqrt (schattenTracePow 2 (restrictRect M (· ∈ A₁ ∪ A₂) (· ∈ B₁ ∩ B₂))) +
          Real.sqrt (schattenTracePow 2 (restrictRect M (· ∈ A₁ ∩ A₂) (· ∈ B₁ ∪ B₂))) :=
  schatten4_submodularity_counterexample

example :
    ∃ (M : Matrix (Fin 3) (Fin 1) ℚ) (A₁ A₂ : Finset (Fin 3)) (B₁ B₂ : Finset (Fin 1)),
      schattenTracePow 2 (restrictRect M (· ∈ A₁) (· ∈ B₁)) +
          schattenTracePow 2 (restrictRect M (· ∈ A₂) (· ∈ B₂)) <
        schattenTracePow 2 (restrictRect M (· ∈ A₁ ∪ A₂) (· ∈ B₁ ∩ B₂)) +
          schattenTracePow 2 (restrictRect M (· ∈ A₁ ∩ A₂) (· ∈ B₁ ∪ B₂)) :=
  schatten4_alpha4_submodularity_counterexample

example :
    ∃ (A B : Finset (Cslib.BitString 2)) (Γ : Matrix A B ℚ),
      Disjoint A B ∧
        (∀ x ∈ A, ∃ i : Fin 2, x i = true) ∧
        (∀ y ∈ B, ∀ i : Fin 2, y i = false) ∧
        schattenTracePow 2 Γ = 4 ∧
        (2 : ℚ) < 4 ∧
        ∀ (i : Fin 2) (c : Bool), schattenTracePow 2 (restrictLeaf Γ i c) ≤ 1 := by
  obtain ⟨A, B, Γ, hdisj, hA, hB, hpow, hlt, hleaf⟩ :=
    or_invalidation_even_schatten (n := 2) (m := 2) le_rfl le_rfl
  exact ⟨A, B, Γ, hdisj, hA, hB, by norm_num at hpow; exact hpow, by norm_num, hleaf⟩

/-- Even-word trace collapse holds over `ℤ` (without requiring a field). -/
example (X Y : Matrix (Fin 2) (Fin 2) ℤ)
    (hinv : Matrix.trace ((X + Y) ^ 2) = Matrix.trace ((X - Y) ^ 2)) :
    Matrix.trace ((X + Y) ^ 2) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin 2 → Bool => Even (wordYCount w)),
        Matrix.trace (wordProd X Y w) :=
  trace_pow_even_eq_sum_even_words hinv

/-- Boundary check: at `n = 0`, `schatten4_le_eighteen_mul_sq_mul_max_leaf` holds without
`0 ≤ M₀`. -/
example (A B : Finset (Cslib.BitString 0)) (hdisj : Disjoint A B) (Γ : Matrix A B ℝ) :
    schattenTracePow 2 Γ ≤ 18 * (0 : ℝ) ^ 2 * (-1 : ℝ) := by
  simpa using schatten4_le_eighteen_mul_sq_mul_max_leaf hdisj Γ (M₀ := -1) (fun i => Fin.elim0 i)

example : schattenTracePow 2 (parityCyclicMat (n := 5) le_rfl ℚ) = 10 := by
  rw [parityCyclicMat_schattenTracePow le_rfl (by decide : 0 < 2)]
  norm_num

example (j : Fin 5) (d : Bool) :
    schattenTracePow 2 (restrictLeaf (parityCyclicMat (n := 5) le_rfl ℚ) j d) = 1 :=
  parityCyclicMat_restrictLeaf_schattenTracePow le_rfl j d (by decide : 0 < 2)

example :
    (parityCyclicMat (n := 5) le_rfl ℚ).rank = 10 ∧
      ∀ (j : Fin 5) (d : Bool), (restrictLeaf (parityCyclicMat (n := 5) le_rfl ℚ) j d).rank = 1 :=
  parityCyclicMat_rank (n := 5) le_rfl

example :
    schattenTracePow 2 (parityTwoHadamard ℚ) = 8 ∧
      ∀ (j : Fin 2) (c : Bool),
        schattenTracePow 2 (restrictLeaf (parityTwoHadamard ℚ) j c) = 1 := by
  obtain ⟨hpow, hleaf⟩ := parityTwoHadamard_schattenTracePow (R := ℚ) (m := 2) (by decide : 0 < 2)
  exact ⟨by norm_num at hpow; exact hpow, hleaf⟩

example :
    ∃ Γ : Matrix (parityOnes 4) (parityZeros 4) ℚ,
      frobeniusSq Γ = 8 ∧
        ∀ (i : Fin 4) (c : Bool), frobeniusSq (restrictLeaf Γ i c) = 1 := by
  obtain ⟨Γ, hfrob, hleaf⟩ := (parity_exact_frobenius_two_mul_n (n := 4) le_rfl).2
  exact ⟨Γ, by norm_num at hfrob; exact hfrob, hleaf⟩

end CslibFrontierTests.Computability.Circuit.Boolean.Formula.SchattenInvolutionAndParity
