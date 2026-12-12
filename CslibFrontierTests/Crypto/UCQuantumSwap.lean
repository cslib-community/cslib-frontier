/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Extraction.Swap
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Tests for deferring an almost-commuting measurement

A one-wire program: the rotation `R = (24/25) 1 + (7/25) i X` about the `X` axis (with
`cos θ = 24/25`, `sin θ = 7/25`), a measurement of the wire, and the measured bit. The measurement
`M` to defer is the computational-basis measurement of the same wire.

* `M` commutes with the program's measurement (`commute_placedOutcome`).
* `R` does not commute with `M`, but `[R, M ξ] = (7/25) i [X, M ξ]` and every gate is costly with
  `c = 2` (`IsProjectiveMeas.sum_norm_sq_commutator_le`), so `R` is costly with `c = 14/25`.

The derivation of `AlmostCommuting` has one costly gate, one measurement and a return. The event
bound it gives, `14/25 ‖φ‖²`, is below the trivial bound `‖φ‖²`, and the `ℓ¹` bound `28/25 ‖φ‖²`
is below the trivial `2 ‖φ‖²`.
-/

public section

namespace CslibFrontierTests.Crypto.UCQuantumSwap

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
  Cslib.Crypto.Protocols.UC.Quantum.FreshPair Cslib.Crypto.Protocols.UC.Quantum.Extraction Matrix
open scoped Kronecker

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- The one wire of the program. -/
abbrev wire : Fin 1 ↪ Fin 1 := Function.Embedding.refl _

/-! ### The rotation -/

/-- The bit flip `X`: the permutation that swaps the two basis states of the wire. -/
noncomputable def flipGate : Gate 1 := Gate.ofPerm (Equiv.swap (fun _ => false) fun _ => true)

/-- The bit flip `X` is Hermitian. -/
theorem flipGate_conjTranspose :
    (flipGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ = flipGate := by
  ext y x
  simp only [conjTranspose_apply, flipGate, Gate.ofPerm_apply]
  by_cases h : y = Equiv.swap (fun _ => false) (fun _ => true) x
  · have h' : x = Equiv.swap (fun _ => false) (fun _ => true) y :=
      Equiv.swap_apply_eq_iff.1 h.symm
    rw [ite_eq_left h', ite_eq_left h, star_one]
  · have h' : ¬ x = Equiv.swap (fun _ => false) (fun _ => true) y := fun h' =>
      h (Equiv.swap_apply_eq_iff.1 h'.symm)
    rw [ite_eq_right h', ite_eq_right h, star_zero]

/-- `X² = 1`. -/
theorem flipGate_mul_self :
    (flipGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * flipGate = 1 := by
  have h := Unitary.star_mul_self_of_mem flipGate.property
  rwa [star_eq_conjTranspose, flipGate_conjTranspose] at h

/-- The rotation `R = (24/25) 1 + (7/25) i X`. -/
@[expose] noncomputable def rotMat : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  ((24 / 25 : ℝ) : ℂ) • 1 + (((7 / 25 : ℝ) : ℂ) * Complex.I) • (flipGate : Matrix _ _ ℂ)

theorem rotMat_mem : rotMat ∈ unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [mem_unitaryGroup_iff']
  have ht : star (((7 / 25 : ℝ) : ℂ) * Complex.I) = -(((7 / 25 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hs : star ((24 / 25 : ℝ) : ℂ) = ((24 / 25 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hc : ((24 / 25 : ℝ) : ℂ) * ((24 / 25 : ℝ) : ℂ) +
      -(((7 / 25 : ℝ) : ℂ) * Complex.I) * (((7 / 25 : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    linear_combination (-49 / 625 : ℂ) * Complex.I_mul_I
  have hstar : star rotMat = ((24 / 25 : ℝ) : ℂ) • 1 +
      (-(((7 / 25 : ℝ) : ℂ) * Complex.I)) • (flipGate : Matrix _ _ ℂ) := by
    rw [rotMat, star_add, star_smul, star_smul, star_one, hs, ht, star_eq_conjTranspose,
      flipGate_conjTranspose]
  rw [hstar, rotMat]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    flipGate_mul_self]
  calc _ = (((24 / 25 : ℝ) : ℂ) * ((24 / 25 : ℝ) : ℂ) +
        -(((7 / 25 : ℝ) : ℂ) * Complex.I) * (((7 / 25 : ℝ) : ℂ) * Complex.I)) •
          (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by module
    _ = 1 := by rw [hc, one_smul]

/-- The rotation as a gate. -/
@[expose] noncomputable def rotGate : Gate 1 := ⟨rotMat, rotMat_mem⟩

theorem rotGate_coe : (rotGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
    ((24 / 25 : ℝ) : ℂ) • 1 + (((7 / 25 : ℝ) : ℂ) * Complex.I) • (flipGate : Matrix _ _ ℂ) :=
  rfl

/-- A placed one-wire gate, as `Cslib.Quantum.place` builds it. -/
theorem place_coe {n : ℕ} (e : Fin 1 ↪ Fin n) (U : Gate 1) :
    (place e U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) ⊗ₖ
        (1 : Matrix ({j // ¬∃ i, e i = j} → Bool) ({j // ¬∃ i, e i = j} → Bool) ℂ)).submatrix
        (splitEquiv e) (splitEquiv e) :=
  rfl

omit [Fintype Ref] in
/-- Placing the rotation places its two terms. -/
theorem placedGate_rotGate :
    placedGate Ref wire rotGate = ((24 / 25 : ℝ) : ℂ) • 1 +
      (((7 / 25 : ℝ) : ℂ) * Complex.I) • placedGate Ref wire flipGate := by
  rw [placedGate, placedGate, place_coe, place_coe, rotGate_coe, add_kronecker, smul_kronecker,
    smul_kronecker, one_kronecker_one, submatrix_add, submatrix_smul, submatrix_smul]
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [submatrix_one_equiv, add_kronecker, smul_kronecker, smul_kronecker, one_kronecker_one]

/-- **The rotation is costly with `c = 14/25`** against the measurement of its wire. -/
theorem rot_costly (φ : EuclideanSpace ℂ (ClosedDev (Fin 1) Ref)) :
    ∑ ξ, ‖(placedGate Ref wire rotGate * placedOutcome Ref wire ξ -
      placedOutcome Ref wire ξ * placedGate Ref wire rotGate).toEuclideanLin φ‖ ^ 2 ≤
      (14 / 25 : ℝ) ^ 2 * ‖φ‖ ^ 2 := by
  have hcomm : ∀ P : Matrix (ClosedDev (Fin 1) Ref) (ClosedDev (Fin 1) Ref) ℂ,
      placedGate Ref wire rotGate * P - P * placedGate Ref wire rotGate =
        (((7 / 25 : ℝ) : ℂ) * Complex.I) •
          (placedGate Ref wire flipGate * P - P * placedGate Ref wire flipGate) := fun P => by
    rw [placedGate_rotGate]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_sub]
    abel
  have hn : ‖((7 / 25 : ℝ) : ℂ) * Complex.I‖ = 7 / 25 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hX := (isProjectiveMeas_placedOutcome (Ref := Ref) wire).sum_norm_sq_commutator_le
    (A := placedGate Ref wire flipGate) (a := 1)
    (fun ψ => by rw [one_mul, norm_placedGate]) φ
  simp only [hcomm, map_smul, LinearMap.smul_apply, norm_smul, hn, mul_pow]
  rw [← Finset.mul_sum]
  calc (7 / 25 : ℝ) ^ 2 * ∑ ξ, ‖(placedGate Ref wire flipGate * placedOutcome Ref wire ξ -
        placedOutcome Ref wire ξ * placedGate Ref wire flipGate).toEuclideanLin φ‖ ^ 2
      ≤ (7 / 25 : ℝ) ^ 2 * ((2 * 1) ^ 2 * ‖φ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = (14 / 25 : ℝ) ^ 2 * ‖φ‖ ^ 2 := by ring

/-! ### The program -/

/-- What the program does after the rotation: measure the wire and return the bit. -/
noncomputable def measureBit : ProbOracleComp (ClosedPorts (Fin 1)) Bool := do
  let x ← ProbOracleComp.query (spec := ClosedPorts (Fin 1)) (.inl ⟨1, wire, .measure⟩)
  return x 0

/-- The program: the rotation, a measurement of the wire, and the measured bit. -/
noncomputable def prog : ProbOracleComp (ClosedPorts (Fin 1)) Bool := do
  let _ ← ProbOracleComp.query (spec := ClosedPorts (Fin 1)) (.inl ⟨1, wire, .unitary rotGate⟩)
  let x ← ProbOracleComp.query (spec := ClosedPorts (Fin 1)) (.inl ⟨1, wire, .measure⟩)
  return x 0

/-- **The derivation**: one costly gate, then a measurement that commutes with `M`. -/
theorem almostCommuting :
    AlmostCommuting (placedOutcome Ref wire) (14 / 25) 1 prog :=
  AlmostCommuting.costly (q := 0) wire rotGate rot_costly (fun _ => measureBit)
    (AlmostCommuting.measure wire (fun x ξ => commute_placedOutcome wire wire x ξ)
      (fun x => pure (x 0)) fun _ => AlmostCommuting.pure _)

/-- **The swap bound it gives**: `√(swapMass M prog φ) ≤ 14/25 ‖φ‖`. -/
theorem sqrt_swapMass_le (φ : EuclideanSpace ℂ (ClosedDev (Fin 1) Ref)) :
    √(swapMass (placedOutcome Ref wire) prog φ) ≤ 14 / 25 * ‖φ‖ := by
  have h := almostCommuting.sqrt_swapMass_le (by norm_num) φ
  rwa [Nat.cast_one, one_mul] at h

/-- **The event form it gives**: for a score with values in `[0, 1]`, measuring first and
measuring last differ by at most `14/25 ‖φ‖²`. -/
theorem abs_massFirst_sub_massLast_le (f : Bool → (Fin 1 → Bool) → ℝ)
    (hf0 : ∀ a ξ, 0 ≤ f a ξ) (hf1 : ∀ a ξ, f a ξ ≤ 1)
    (φ : EuclideanSpace ℂ (ClosedDev (Fin 1) Ref)) :
    |massFirst (placedOutcome Ref wire) prog φ f - massLast (placedOutcome Ref wire) prog φ f| ≤
      14 / 25 * ‖φ‖ ^ 2 := by
  have h := almostCommuting.abs_massFirst_sub_massLast_le (isProjectiveMeas_placedOutcome wire)
    (by norm_num) f hf0 hf1 φ
  rwa [Nat.cast_one, one_mul] at h

/-- **The `ℓ¹` form it gives**: `28/25 ‖φ‖²`. -/
theorem sum_abs_sub_le (φ : EuclideanSpace ℂ (ClosedDev (Fin 1) Ref)) :
    ∑ h : History prog, History.weight prog h *
      ∑ ξ, |‖measureFirst (placedOutcome Ref wire) prog h ξ φ‖ ^ 2 -
        ‖measureLast (placedOutcome Ref wire) prog h ξ φ‖ ^ 2| ≤ 28 / 25 * ‖φ‖ ^ 2 :=
  (almostCommuting.sum_abs_sub_le (isProjectiveMeas_placedOutcome wire) (by norm_num) φ).trans_eq
    (by push_cast; ring)

end CslibFrontierTests.Crypto.UCQuantumSwap
