/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Formula.SpectralAdversaryFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `SpectralAdversaryFormula`

Strict-module client tests and boundary witnesses exercising every public theorem of
`CslibFrontier.Computability.Circuit.Formula.SpectralAdversaryFormula`:

* universal sign-diagonal pinching (`seminorm_le_mul_sum_hadamard_of_signDiag`) on the
  entrywise `ℓ¹` matrix seminorm over a non-Boolean alphabet `Fin 2 → Fin 3`,
* universal relational and functional linear ceilings (`generalAdversaryRel_le_card`,
  `generalAdversary_le_card`) including the `n = 0` boundary,
* promise-function De Morgan formula bound (`generalAdversary_sq_le_leafSize`) on a strict
  promise `P` where a 1-leaf formula agrees with `parity 2` on `P` while differing outside `P`,
* total De Morgan formula lower bound (`generalAdversary_sq_le_formulaSize`), exact parity value
  (`generalAdversary_parity`), and immediate recovery of Khrapchenko's `n²` parity bound,
* multiplicative block composition (`generalAdversary_mul_le_blockCompose`) applied to
  `parity 2 ⋄ parity 3` (yielding `ADV± ≥ 6` and `formulaSize ≥ 36`) and the constant-outer
  boundary case.
-/

public section

namespace CslibFrontierTests.SpectralAdversaryFormula

open Cslib Cslib.Quantum Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString
  Cslib.BooleanFunction
open scoped Cslib.Circuits

/-! ### Universal sign-diagonal pinching and linear ceiling witnesses -/

/-- Entrywise `ℓ¹` seminorm pinching over a non-Boolean alphabet `Fin 2 → Fin 3`. -/
theorem witness_seminorm_l1_pinching (Γ : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℝ)
    (hdiag : ∀ x, Γ x x = 0) :
    (∑ x, ∑ y, |Γ x y|) ≤ ∑ k : Fin 2, ∑ x, ∑ y, |(Γ.hadamard (diffMatrix k)) x y| := by
  let ν : Seminorm ℝ (Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℝ) :=
    { toFun := fun A => ∑ x, ∑ y, |A x y|
      map_zero' := by simp
      add_le' := fun A B => by
        calc ∑ x, ∑ y, |A x y + B x y|
            ≤ ∑ x, ∑ y, (|A x y| + |B x y|) :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => abs_add_le _ _
          _ = (∑ x, ∑ y, |A x y|) + ∑ x, ∑ y, |B x y| := by
              simp only [Finset.sum_add_distrib]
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

/-- Relational linear ceiling on a non-Boolean alphabet `Fin 3 → Fin 2`. -/
theorem witness_generalAdversaryRel_le_card :
    generalAdversaryRel (fun _ : Fin 3 → Fin 2 => True) (fun x y => x 0 = y) ≤ 3 := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    generalAdversaryRel_le_card (fun _ : Fin 3 → Fin 2 => True) (fun x y => x 0 = y)

/-- Boundary witness at `n = 0`: `ADV±(parity 0) = 0`, matching `generalAdversary_le_card`. -/
theorem witness_parity_zero :
    generalAdversary (fun _ : BitString 0 => True) (parity 0) = 0 := by
  simpa only [Nat.cast_zero] using generalAdversary_parity 0

/-! ### Promise and total De Morgan formula lower-bound witnesses -/

/-- Promise boundary witness: `Formula.input 0` agrees with `parity 2` on `{x | x 1 = false}`
(while disagreeing on `![false, true]`), giving `ADV±(P, parity 2)² ≤ 1`. -/
theorem witness_promise_leafSize_bound :
    let P : BitString 2 → Prop := fun x => x 1 = false
    let F : Formula signature 2 := Formula.input 0
    F.eval interpretation ![false, true] ≠ parity 2 ![false, true] ∧
      generalAdversary P (parity 2) ^ 2 ≤ 1 := by
  intro P F
  refine ⟨by decide, ?_⟩
  have hF : ∀ x, P x → F.eval interpretation x = parity 2 x := by
    intro x hx
    simp only [P] at hx
    simp only [F, Formula.eval_input, parity, parityOn_eq_sum, Fin.sum_univ_two, hx]
    cases x 0 <;> decide
  simpa only [F, Formula.leafSize_input, Nat.cast_one] using
    generalAdversary_sq_le_leafSize hF

/-- Immediate recovery of Khrapchenko's `n²` De Morgan formula-size lower bound for `parity n`. -/
theorem witness_formulaSize_parity_sq (n : ℕ) :
    (n : ℝ) ^ 2 ≤ (formulaSize (parity n) : ℝ) := by
  simpa only [generalAdversary_parity] using generalAdversary_sq_le_formulaSize (parity n)

/-- Concrete leaf-size lower bound for any De Morgan formula computing `parity 2`. -/
theorem witness_leafSize_parity_two (F : Formula signature 2)
    (hF : F.Computes interpretation (parity 2)) :
    (4 : ℝ) ≤ (F.leafSize : ℝ) := by
  have h := generalAdversary_sq_le_leafSize (P := fun _ => True) fun x _ => hF x
  rw [generalAdversary_parity 2] at h
  norm_num at h ⊢
  exact h

/-! ### Multiplicative block-composition witnesses -/

/-- Multiplicative composition lower bound on `parity 2 ⋄ parity 3`: `ADV± ≥ 6` and
`formulaSize ≥ 36`. -/
theorem witness_blockCompose_parity_2_3 :
    (6 : ℝ) ≤ generalAdversary (fun _ => True) (parity 2 ⋄ parity 3) ∧
      (36 : ℝ) ≤ (formulaSize (parity 2 ⋄ parity 3) : ℝ) := by
  have h1 : (6 : ℝ) ≤ generalAdversary (fun _ => True) (parity 2 ⋄ parity 3) := by
    have h := generalAdversary_mul_le_blockCompose (parity 2) (parity 3)
    rw [generalAdversary_parity 2, generalAdversary_parity 3] at h
    norm_num at h
    exact h
  have h2 := generalAdversary_sq_le_formulaSize (parity 2 ⋄ parity 3)
  exact ⟨h1, by nlinarith⟩

/-- Degenerate boundary witness for `generalAdversary_mul_le_blockCompose` when the outer function
is constant (`ADV±(const) = 0`). -/
theorem witness_blockCompose_const_outer :
    generalAdversary (fun _ : BitString 2 => True) (fun _ => false) *
        generalAdversary (fun _ => True) (parity 3) ≤
      generalAdversary (fun _ => True) ((fun _ : BitString 2 => false) ⋄ parity 3) :=
  generalAdversary_mul_le_blockCompose (fun _ : BitString 2 => false) (parity 3)

end CslibFrontierTests.SpectralAdversaryFormula
