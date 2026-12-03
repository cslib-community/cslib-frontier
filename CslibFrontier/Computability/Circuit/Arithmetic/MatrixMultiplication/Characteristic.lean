/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Specialization

/-!
# The exponent under field specialization

For every field `F` of characteristic `p` and every algebraically closed field `KK` of
characteristic `p`, `omega KK ≤ omega F` (`omega_le_of_isAlgClosed`). A rank decomposition of
`⟨v, v, v⟩` over `F` transfers to `KK` (`Tensor.Rank.transfer`), and `omega` is the rank exponent
(`omega_eq_rankExponent`). So a lower bound on `omega` over the algebraic closure of `𝔽_p`, or of
`ℚ`, holds over every field of that characteristic.

A strict saving in the exponent over any field specializes to a strict saving over some finite
field. This gives [OpenAI][OpenAI2026MatrixExponentNineFourths], §2.3, Lemma 2.5, for the native
division-free formal circuit exponent and any real threshold. The finite-field lower bound at
`9 / 4` in Proposition 2.3 is a separate result.

## Main results

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega_le_of_isAlgClosed`
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.exists_finite_field_of_omega_lt`
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.le_omega_of_forall_finite_field`
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.Tensor

/-- **The exponent over an algebraically closed field is the smallest in its characteristic.** -/
theorem omega_le_of_isAlgClosed {F KK : Type} [Field F] [Field KK] [IsAlgClosed KK] (p : ℕ)
    [CharP F p] [CharP KK p] : omega KK ≤ omega F := by
  rw [omega_eq_rankExponent, omega_eq_rankExponent]
  refine rankExponent_le_of_rank fun v r hr => ?_
  have := Rank.transfer (F := F) (KK := KK) p (mm v v v : Tensor ℤ _ _ _) (r := r)
    (by rwa [map_mm])
  rwa [map_mm] at this

/-- **Finite specialization** ([OpenAI][OpenAI2026MatrixExponentNineFourths], §2.3,
Lemma 2.5, at `τ = 9 / 4`). A single strict rank saving for square matrix multiplication
specializes to a finite field. Here `omega` counts all gates of division-free formal circuits.
The argument works over every nontrivial commutative ring and at any real threshold. -/
theorem exists_finite_field_of_omega_lt {R : Type*} [CommRing R] [Nontrivial R] {τ : ℝ}
    (h : omega R < τ) : ∃ (k : Type) (_ : Field k) (_ : Finite k), omega k < τ := by
  obtain ⟨n, r, hn, hr, hτ⟩ := (omega_lt_iff_exists_rank R).mp h
  obtain ⟨k, _, _, hk⟩ := Rank.exists_finite_field (R := R) (mm n n n : Tensor ℤ _ _ _)
    (by rwa [map_mm])
  exact ⟨k, inferInstance, inferInstance, (omega_lt_iff_exists_rank k).mpr
    ⟨n, r, hn, by simpa only [map_mm] using hk, hτ⟩⟩

/-- A lower bound for the exponent over every finite field holds over every nontrivial
commutative ring. -/
theorem le_omega_of_forall_finite_field {τ : ℝ}
    (h : ∀ (k : Type) [Field k] [Finite k], τ ≤ omega k)
    (R : Type*) [CommRing R] [Nontrivial R] : τ ≤ omega R := by
  by_contra! hR
  obtain ⟨k, _, _, hk⟩ := exists_finite_field_of_omega_lt hR
  exact hk.not_ge (h k)

end Cslib.Circuits.Arithmetic.MatrixMultiplication
