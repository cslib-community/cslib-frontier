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
last tap is nonzero). Any `31` consecutive delay bits determine all the others for solutions of
the same 31-bit LFSR, while any `62` consecutive delay bits determine equality across two distinct
31-bit LFSRs (`lfsr31` and `lfsr31Alt`).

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
@[expose] def lfsr31 : LinearRecurrence (ZMod 2) :=
  ⟨31, fun i => if i.val = 0 ∨ i.val = 3 then 1 else 0⟩

/-- Its last tap is nonzero. -/
theorem lfsr31_charPoly_coeff_zero : lfsr31.charPoly.coeff 0 ≠ 0 :=
  (LinearRecurrence.charPoly_coeff lfsr31 ⟨0, by decide⟩).trans_ne (by decide)

/-- A distinct 31-bit LFSR `u (n + 31) = u (n + 1) + u n` over `𝔽₂`, with characteristic
polynomial `X ^ 31 + X + 1`. -/
private def lfsr31Alt : LinearRecurrence (ZMod 2) :=
  ⟨31, fun i => if i.val = 0 ∨ i.val = 1 then 1 else 0⟩

/-- **31 delay bits suffice for a single 31-bit LFSR**: two delay sequences of the same
31-bit LFSR that agree on `31` consecutive positions are equal. -/
example {u v : ℕ → ZMod 2} (hu : lfsr31.IsSolution u) (hv : lfsr31.IsSolution v)
    (p q : (ZMod 2)[X]) (m : ℕ) (h : ∀ i < 31, aeval shift p u (m + i) = aeval shift q v (m + i)) :
    aeval shift p u = aeval shift q v := by
  let w := aeval shift p u - aeval shift q v
  have hp : aeval shift lfsr31.charPoly (aeval shift p u) = 0 :=
    (lfsr31.isSolution_iff_aeval_shift _).1 (hu.aeval_shift p)
  have hq : aeval shift lfsr31.charPoly (aeval shift q v) = 0 :=
    (lfsr31.isSolution_iff_aeval_shift _).1 (hv.aeval_shift q)
  have hann : aeval shift lfsr31.charPoly w = 0 := by simp [w, map_sub, hp, hq]
  have hsh : aeval shift lfsr31.charPoly (fun n => w (n + m)) = 0 := by
    have hs : (fun n => w (n + m)) = aeval shift (X ^ m : (ZMod 2)[X]) w := funext fun n => by
      rw [map_pow, aeval_X, shift_pow_apply]
    rw [hs, ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, hann, map_zero]
  have hfrom : ∀ n, w (n + m) = 0 := by
    have hdeg : lfsr31.charPoly.natDegree = 31 :=
      natDegree_eq_of_degree_eq_some lfsr31.charPoly_degree_eq_order
    have hz := eq_zero_of_monic lfsr31.charPoly_monic hsh fun j hj => by
      have hj' : j < 31 := hdeg ▸ hj
      simpa [w, add_comm j m] using sub_eq_zero.2 (h j hj')
    exact fun n => congrFun hz n
  exact sub_eq_zero.1 (eq_zero_of_coeff_zero_ne_zero lfsr31_charPoly_coeff_zero hann hfrom)

/-- The alternate 31-bit recurrence `X ^ 31 + X + 1` differs from `lfsr31`. -/
private example : lfsr31 ≠ lfsr31Alt := fun heq => by
  have h1 := congrArg (fun L : LinearRecurrence (ZMod 2) => L.charPoly.coeff 1) heq
  rw [LinearRecurrence.charPoly_coeff lfsr31 ⟨1, by decide⟩,
    LinearRecurrence.charPoly_coeff lfsr31Alt ⟨1, by decide⟩] at h1
  revert h1
  decide

/-- **62 delay bits determine equality across two distinct 31-bit LFSRs**: any `62` consecutive
delay bits shared by delay sequences of `lfsr31` and `lfsr31Alt` force equality. -/
private example {u v : ℕ → ZMod 2} (hu : lfsr31.IsSolution u) (hv : lfsr31Alt.IsSolution v)
    (p q : (ZMod 2)[X]) (m : ℕ) (h : ∀ i < 62, aeval shift p u (m + i) = aeval shift q v (m + i)) :
    aeval shift p u = aeval shift q v :=
  eq_of_isSolution_of_forall_lt_two_mul_add lfsr31_charPoly_coeff_zero
    ((LinearRecurrence.charPoly_coeff lfsr31Alt ⟨0, by decide⟩).trans_ne (by decide))
    le_rfl le_rfl (hu.aeval_shift p) (hv.aeval_shift q) m h

/-! ### A left-kernel witness for a 4-bit LFSR -/

/-- The tap mask of the 4-bit register: feedback `b₀ + b₁`. -/
@[expose] def taps : List Bool := [true, true, false, false]

/-- The `8` delay bits that the register outputs from the seed `s`. -/
@[expose] def delayBits (s : Fin 4 → ZMod 2) : Fin 8 → ZMod 2 := fun i =>
  bitEquiv.symm ((Cslib.Crypto.PRG.LFSR.output taps 8 (List.ofFn fun j => bitEquiv (s j))).getD
    i false)

/-- The matrix from seed bits to delay bits: column `j` holds the delay bits of the unit seed. -/
@[expose] def seedToDelay : Matrix (Fin 8) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j => delayBits (Pi.single j 1) i

/-- The delay bits are linear in the seed, checked for all `16` seeds. -/
theorem delayBits_eq_mulVec : ∀ s, delayBits s = seedToDelay *ᵥ s := by decide +kernel

/-- The relation `d₀ + d₁ + d₄ = 0`, from the coefficients of `X ^ 4 + X + 1`. -/
@[expose] def witness : Fin 8 → ZMod 2 := ![1, 1, 0, 0, 1, 0, 0, 0]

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

example :
    ∃ i₀, witness i₀ ≠ 0 ∧ ∀ s : Fin 4 → ZMod 2,
      (seedToDelay *ᵥ s) i₀ =
        -(witness i₀)⁻¹ * ∑ i ∈ Finset.univ.erase i₀, witness i * (seedToDelay *ᵥ s) i :=
  Cslib.LeftKernelWitness.exists_eq_neg_inv_mul_sum
    (Cslib.LeftKernelWitness.check_eq_true_iff.1 witness_check).1
    (Cslib.LeftKernelWitness.check_eq_true_iff.1 witness_check).2

example :
    let M : Matrix (Fin 3) (Fin 1) ℚ := !![0; 1; 1]
    let v : Fin 3 → ℚ := ![0, 1, -1]
    ∃ i₀, v i₀ ≠ 0 ∧ ∀ s : Fin 1 → ℚ,
      (M *ᵥ s) i₀ = -(v i₀)⁻¹ * ∑ i ∈ Finset.univ.erase i₀, v i * (M *ᵥ s) i := by
  intro M v
  have hv : v ≠ 0 := by intro h; simpa [v] using congrFun h 1
  have hvM : v ᵥ* M = 0 := by
    ext j; fin_cases j; simp [v, M, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  exact Cslib.LeftKernelWitness.exists_eq_neg_inv_mul_sum hv hvM

end CslibFrontierTests.LFSRDelayPrediction
