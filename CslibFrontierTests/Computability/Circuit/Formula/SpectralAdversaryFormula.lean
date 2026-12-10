/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Formula.SpectralAdversaryFormula
import CslibFrontier.Computability.Circuit.Formula.ThresholdAdversaryExact
import Mathlib.Tactic.NormNum

/-!
# Tests for `SpectralAdversaryFormula` and `ThresholdAdversaryExact`

Boundary and numerical witnesses exercising:
* universal sign-diagonal pinching (`seminorm_le_mul_sum_hadamard_of_signDiag`) on the entrywise
  `ℓ¹` matrix seminorm over a non-Boolean alphabet `Fin 2 → Fin 3`;
* promise-function De Morgan formula bound (`generalAdversary_sq_le_leafSize`) on a strict promise
  `P` where a 1-leaf formula agrees with `parity 2` on `P` while differing outside `P`;
* exact `spectralAdversary` and `generalAdversary` identities on `threshold` (`threshold 3 2`,
  `threshold 5 2`) and `majority` (`n = 0, 1, 3, 4`), plus an explicit nonzero matrix witness for
  `opNorm_le_sqrt_mul_maxDiffNorm_of_threshold`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SpectralAdversaryFormula

open Cslib Cslib.Quantum Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString

/-- Entrywise `ℓ¹` seminorm pinching over a non-Boolean alphabet `Fin 2 → Fin 3`. -/
example (Γ : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℝ) (hdiag : ∀ x, Γ x x = 0) :
    (∑ x, ∑ y, |Γ x y|) ≤ ∑ k : Fin 2, ∑ x, ∑ y, |(Γ.hadamard (diffMatrix k)) x y| := by
  let ν : Seminorm ℝ (Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℝ) :=
    { toFun := fun A => ∑ x, ∑ y, |A x y|
      map_zero' := by simp
      add_le' := fun A B => by
        calc ∑ x, ∑ y, |A x y + B x y|
            ≤ ∑ x, ∑ y, (|A x y| + |B x y|) :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => abs_add_le _ _
          _ = (∑ x, ∑ y, |A x y|) + ∑ x, ∑ y, |B x y| := by simp only [Finset.sum_add_distrib]
      neg' := fun A => by simp
      smul' := fun c A => by
        simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum, Real.norm_eq_abs] }
  have h := seminorm_le_mul_sum_hadamard_of_signDiag ν (C := 1)
    (fun d A hd => by
      change (∑ x, ∑ y, |d x * A x y * d y|) ≤ 1 * ∑ x, ∑ y, |A x y|
      rw [one_mul]
      refine le_of_eq (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
      rw [abs_mul, abs_mul, hd x, hd y, one_mul, mul_one])
    hdiag
  rw [one_mul] at h
  exact h

/-- Promise boundary witness: `Formula.input 0` agrees with `parity 2` on `{x | x 1 = false}`
(while disagreeing on `![false, true]`), giving `ADV±(P, parity 2)² ≤ 1`. -/
example :
    let P : BitString 2 → Prop := fun x => x 1 = false
    let F : Formula signature 2 := Formula.input 0
    F.eval interpretation ![false, true] ≠ parity 2 ![false, true] ∧
      generalAdversary P (parity 2) ^ 2 ≤ 1 := by
  intro P F
  refine ⟨by decide, ?_⟩
  have hF : ∀ x, P x → F.eval interpretation x = parity 2 x := fun x hx => by
    simp only [P] at hx
    simp only [F, Formula.eval_input, parity, parityOn_eq_sum, Fin.sum_univ_two, hx]
    cases x 0 <;> decide
  simpa only [F, Formula.leafSize_input, Nat.cast_one] using generalAdversary_sq_le_leafSize hF

/-! ### `ThresholdAdversaryExact` -/

section ThresholdAdversaryExact

/-- Exact `ADV` and `ADV±` values for `threshold 3 2` (`√(2 * 2) = 2`) and `threshold 5 2`
(`ADV±² = 8`). -/
example :
    spectralAdversary (fun _ => True) (threshold 3 2) = 2 ∧
    generalAdversary (fun _ => True) (threshold 3 2) = 2 ∧
    generalAdversary (fun _ => True) (threshold 5 2) ^ 2 = 8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [spectralAdversary_threshold_eq (by omega) (by omega),
      show ((2 * (3 + 1 - 2) : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [generalAdversary_threshold_eq (by omega) (by omega),
      show ((2 * (3 + 1 - 2) : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [generalAdversary_threshold_sq_eq (by omega) (by omega)]; norm_num

/-- Exact `ADV±(majority n)² = ⌊(n + 1)² / 4⌋` at `n = 0, 1, 3, 4`. -/
example :
    generalAdversary (fun _ => True) (majority 0) ^ 2 = 0 ∧
    generalAdversary (fun _ => True) (majority 1) ^ 2 = 1 ∧
    generalAdversary (fun _ => True) (majority 3) ^ 2 = 4 ∧
    generalAdversary (fun _ => True) (majority 4) ^ 2 = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [generalAdversary_majority_sq_eq] <;> norm_num

/-- Multi-layer bipartite operator-norm ceiling on an explicit nonzero matrix supported on
`(threshold 2 1)⁻¹(true) × (threshold 2 1)⁻¹(false)`. -/
example :
    let M : Matrix (BitString 2) (BitString 2) ℝ :=
      Matrix.of fun x y => if threshold 2 1 x = true ∧ threshold 2 1 y = false then 1 else 0
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤ √2 * maxDiffNorm M := by
  intro M
  have hsupp : ∀ x y, M x y ≠ 0 → threshold 2 1 x = true ∧ threshold 2 1 y = false := by
    intro x y hne
    by_contra h
    simp [M, h] at hne
  simpa using opNorm_le_sqrt_mul_maxDiffNorm_of_threshold (n := 2) (k := 1) (by omega) (by omega)
    M hsupp

end ThresholdAdversaryExact

end CslibFrontierTests.SpectralAdversaryFormula
