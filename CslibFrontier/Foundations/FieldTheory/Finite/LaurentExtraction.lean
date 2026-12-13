/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Foundations.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log

/-!
# Recovering Laurent coefficients from a finite torus

The multiplicative characters of the finite torus are orthogonal. A Laurent coefficient can
therefore be recovered from evaluations if its exponent is distinguished from all other
exponents in the support modulo the size of the unit group. The coordinatewise box bound
of Section 18 ensures this even for negative exponents.

`torusWeight` projects each signed summand to the prime field.
`coeff_eq_card_torus_guesses` counts the binary guesses below each representative.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 18,
  matrix entry counts][OpenAI2026HamiltonianPermanent]
-/

public section

namespace FiniteField

variable {k ι : Type*} [Field k] [Fintype k] [DecidableEq k] [Fintype ι] [DecidableEq ι]

/-- A summand in the normalized coefficient extraction, weighted and projected to one
coordinate of the prime field. -/
@[expose] noncomputable def torusWeight (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k]
    (π : k →ₗ[ZMod p] ZMod p) (a : k) (V : (ι → ℤ) →₀ k) (j : ι → ℤ) (z : ι → kˣ) :
    ZMod p :=
  π (a * ((-1) ^ Fintype.card ι * (torusEval V z * torusMonomial z (-j))))

/-- A prime-field projection of a weighted Laurent coefficient counts accepted choices modulo
`p`: guess a torus point and a final binary word of length `⌈log₂ p⌉`, accepting precisely
the words smaller than the representative of that point's projected contribution. -/
theorem coeff_eq_card_torus_guesses (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k]
    (π : k →ₗ[ZMod p] ZMod p) (a : k) (V : (ι → ℤ) →₀ k) (j : ι → ℤ)
    (hbox : ∀ m ∈ V.support, ∀ i, (m i - j i).natAbs < Fintype.card kˣ) :
    π (a * V j) = (Fintype.card (Σ z : ι → kˣ,
      {r : Fin (2 ^ Nat.clog 2 p) // r.val < (torusWeight p π a V j z).val}) : ZMod p) := by
  classical
  have h (z : ι → kˣ) :
      Fintype.card {r : Fin (2 ^ Nat.clog 2 p) // r.val < (torusWeight p π a V j z).val} =
        (torusWeight p π a V j z).val := by
    let v := (torusWeight p π a V j z).val
    have hv : v ≤ 2 ^ Nat.clog 2 p :=
      (ZMod.val_lt (torusWeight p π a V j z)).le.trans (Nat.le_pow_clog (by decide) p)
    exact Fintype.card_fin_lt_of_le hv
  rw [Fintype.card_sigma]
  simp_rw [h, Nat.cast_sum, ZMod.natCast_zmod_val]
  rw [coeff_eq_sum_torusEval_of_box V j hbox, Finset.mul_sum, Finset.mul_sum, map_sum]
  rfl

end FiniteField
