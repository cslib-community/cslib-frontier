/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringSequence
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.LeftKernelWitness
public import CslibFrontier.Crypto.Primitives.PRG.LFSR
public import CslibFrontier.Foundations.Data.BitString.ZModTwo

/-!
# Tests: linear state functions of LFSRs and left-kernel witnesses

Issue #11009, milestone 3. The first part is the issue's client: a 31-bit LFSR over `𝔽₂` with
feedback `u (n + 31) = u (n + 3) + u n` (characteristic polynomial `X ^ 31 + X ^ 3 + 1`, whose
last tap is nonzero). Any `62` consecutive delay bits, each a linear function of the register's
state, determine all the others.

The second part checks a left-kernel witness. A 4-bit LFSR from
`Cslib.Crypto.PRG.LFSR.output`, with feedback `b₀ + b₁` (characteristic polynomial
`X ^ 4 + X + 1`), outputs `8` delay bits. They are linear in the seed, with the matrix
`seedToDelay` (checked for all `16` seeds), and the coefficients of the characteristic polynomial
give the relation `d₀ + d₁ + d₄ = 0`, a vector `v` with `vᵀ M = 0`. The kernel checks it, so the
`8` delay bits are not jointly uniform for a uniform seed. The zero vector and a wrong relation
are rejected.
-/

public section

namespace CslibFrontierTests.LFSRDelayPrediction

open Matrix Polynomial Cslib.LinearRecurringSeq
open Cslib.BitString (bitEquiv)

/-! ### Prediction for a 31-bit LFSR -/

/-- The 31-bit LFSR `u (n + 31) = u (n + 3) + u n` over `𝔽₂`, with characteristic polynomial
`X ^ 31 + X ^ 3 + 1`. -/
def lfsr31 : LinearRecurrence (ZMod 2) := ⟨31, fun i => if i.val = 0 ∨ i.val = 3 then 1 else 0⟩

/-- Its last tap is nonzero. -/
theorem lfsr31_charPoly_coeff_zero : lfsr31.charPoly.coeff 0 ≠ 0 :=
  (LinearRecurrence.charPoly_coeff lfsr31 ⟨0, by decide⟩).trans_ne (by decide)

/-- **62 delay bits determine the rest**: two delay sequences, each a linear function of the state
of the 31-bit LFSR, that agree on `62` consecutive positions are equal. -/
example {u v : ℕ → ZMod 2} (hu : lfsr31.IsSolution u) (hv : lfsr31.IsSolution v)
    (p q : (ZMod 2)[X]) (m : ℕ) (h : ∀ i < 62, aeval shift p u (m + i) = aeval shift q v (m + i)) :
    aeval shift p u = aeval shift q v :=
  eq_of_isSolution_of_forall_lt_two_mul_add lfsr31_charPoly_coeff_zero lfsr31_charPoly_coeff_zero
    le_rfl le_rfl (hu.aeval_shift p) (hv.aeval_shift q) m h

/-! ### A left-kernel witness for a 4-bit LFSR -/

/-- The tap mask of the 4-bit register: feedback `b₀ + b₁`. -/
def taps : List Bool := [true, true, false, false]

/-- The `8` delay bits that the register outputs from the seed `s`. -/
def delayBits (s : Fin 4 → ZMod 2) : Fin 8 → ZMod 2 := fun i =>
  bitEquiv.symm ((Cslib.Crypto.PRG.LFSR.output taps 8 (List.ofFn fun j => bitEquiv (s j))).getD
    i false)

/-- The matrix from seed bits to delay bits: column `j` holds the delay bits of the unit seed. -/
def seedToDelay : Matrix (Fin 8) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j => delayBits (Pi.single j 1) i

/-- The delay bits are linear in the seed, checked for all `16` seeds. -/
theorem delayBits_eq_mulVec : ∀ s, delayBits s = seedToDelay *ᵥ s := by decide +kernel

/-- The relation `d₀ + d₁ + d₄ = 0`, from the coefficients of `X ^ 4 + X + 1`. -/
def witness : Fin 8 → ZMod 2 := ![1, 1, 0, 0, 1, 0, 0, 0]

theorem witness_check : Cslib.LeftKernelWitness.check seedToDelay witness = true := by
  decide +kernel

/-- **The 8 delay bits are not jointly uniform** for a uniform seed. -/
example : (Cslib.Probability.PMF.uniformOfFintype (Fin 4 → ZMod 2)).map delayBits ≠
    Cslib.Probability.PMF.uniformOfFintype (Fin 8 → ZMod 2) := by
  rw [show delayBits = (seedToDelay *ᵥ ·) from funext delayBits_eq_mulVec]
  exact Cslib.LeftKernelWitness.map_uniformOfFintype_ne
    (Cslib.LeftKernelWitness.check_eq_true_iff.1 witness_check).1
    (Cslib.LeftKernelWitness.check_eq_true_iff.1 witness_check).2

/-- The zero vector is rejected. -/
example : Cslib.LeftKernelWitness.check seedToDelay 0 = false := by decide +kernel

/-- A wrong relation, `d₀ + d₄ = 0`, is rejected. -/
example : Cslib.LeftKernelWitness.check seedToDelay ![1, 0, 0, 0, 1, 0, 0, 0] = false := by
  decide +kernel

/-- Regression witness (`#14504`): on `M = !![0; 1; 1]` and `v = ![0, 1, 1]` over `ZMod 2`, index
`0` satisfies the unguarded equation vacuously via `0⁻¹ = 0` (`v 0 = 0`), while
`exists_eq_neg_inv_mul_sum` now guarantees a nonzero pivot `v i₀ ≠ 0` (ruling out `i₀ = 0`). -/
example :
    let M : Matrix (Fin 3) (Fin 1) (ZMod 2) := !![0; 1; 1]
    let v : Fin 3 → ZMod 2 := ![0, 1, 1]
    (∀ s : Fin 1 → ZMod 2,
      (M *ᵥ s) 0 = -(v 0)⁻¹ * ∑ i ∈ Finset.univ.erase (0 : Fin 3), v i * (M *ᵥ s) i) ∧
    (∃ i₀ : Fin 3, v i₀ ≠ 0 ∧ i₀ ≠ 0 ∧ ∀ s : Fin 1 → ZMod 2,
      (M *ᵥ s) i₀ = -(v i₀)⁻¹ * ∑ i ∈ Finset.univ.erase i₀, v i * (M *ᵥ s) i) := by
  intro M v
  have hchk : Cslib.LeftKernelWitness.check M v = true := by decide
  obtain ⟨hv, hvM⟩ := Cslib.LeftKernelWitness.check_eq_true_iff.1 hchk
  obtain ⟨i₀, hi₀, heq⟩ := Cslib.LeftKernelWitness.exists_eq_neg_inv_mul_sum hv hvM
  refine ⟨fun s => ?_, ⟨i₀, hi₀, fun h0 => hi₀ (h0 ▸ rfl), heq⟩⟩
  simp [M, v, Matrix.mulVec, dotProduct]

end CslibFrontierTests.LFSRDelayPrediction
