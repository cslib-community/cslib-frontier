/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.WireExponent
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Basic

/-!
# Perfect pairings as placed two-party tensors

A perfect pairing has the restriction class of the unit tensor in any two bases. For
complementary exterior powers of an `n`-dimensional space, the corresponding wire has
dimension `n.choose p`. The spectral value is this dimension raised to the wire exponent
between the two parties. This is the pairing step used in the exterior-power construction
of [OpenAI2026HamiltonianPermanent, Section 10.2].
-/

public section

open Module

namespace Cslib.PartyTensor

variable {K E H : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup H] [Module K H]

/-- Coordinate tensor of a bilinear form on two indexed lists of vectors. -/
@[expose] def bilinearTensor {n : ℕ} (B : E →ₗ[K] H →ₗ[K] K) (e : Fin n → E) (f : Fin n → H) :
    PartyTensor K (Fin 2) :=
  (unit K (Fin 2) n).withEntry (fun x => B (e (x 0)) (f (x 1)))

/-- Substituting lists of vectors in a bilinear form restricts its tensor in any bases. -/
private theorem bilinearTensor_le_basis {n m : ℕ} (B : E →ₗ[K] H →ₗ[K] K)
    (e : Fin m → E) (f : Fin m → H) (b : Basis (Fin n) K E) (c : Basis (Fin n) K H) :
    bilinearTensor B e f ≤ bilinearTensor B b c := by
  refine ⟨![fun i j => b.repr (e i) j, fun i j => c.repr (f i) j], fun x => ?_⟩
  change B (e (x 0)) (f (x 1)) = ∑ z : Fin 2 → Fin n,
    (∏ p, ![fun i j => b.repr (e i) j, fun i j => c.repr (f i) j] p (x p) (z p)) *
      B (b (z 0)) (c (z 1))
  rw [← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.prod_univ_two, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  conv_lhs => rw [← b.sum_repr (e (x 0)), ← c.sum_repr (f (x 1))]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

/-- Every perfect pairing is restriction-equivalent to the unit tensor of its dimension. -/
theorem bilinearTensor_equiv_unit {n : ℕ} (B : E →ₗ[K] H →ₗ[K] K) [B.IsPerfPair]
    (b : Basis (Fin n) K E) (c : Basis (Fin n) K H) :
    AntisymmRel (· ≤ ·) (bilinearTensor B b c) (unit K (Fin 2) n) := by
  let d := c.dualBasis.map B.toPerfPair.symm
  have he : bilinearTensor B d c = unit K (Fin 2) n := by
    suffices he : (fun x : Fin 2 → Fin n => B (d (x 0)) (c (x 1))) = (unit K (Fin 2) n).entry by
      exact congrArg (fun g : (Fin 2 → Fin n) → K => (unit K (Fin 2) n).withEntry g) he
    funext x
    rw [unit_two_entry]
    by_cases hx : x 0 = x 1 <;> simp [d, hx]
  rw [← he]
  exact ⟨bilinearTensor_le_basis B b c d c, bilinearTensor_le_basis B d c b c⟩

/-- A spectral point evaluates a complementary exterior sector at two parties as the
binomial dimension to the wire exponent, independently of both bases and the volume form. -/
theorem SpectralPoint.apply_wedgePairing {I : Type} [Fintype I] [DecidableEq I]
    (F : SpectralPoint K I) (y z : I) [FiniteDimensional K E] {p q : ℕ}
    (vol : ⋀[K]^(finrank K E) E ≃ₗ[K] K) (hpq : p + q = finrank K E)
    (b : Basis (Fin ((finrank K E).choose p)) K (⋀[K]^p E))
    (c : Basis (Fin ((finrank K E).choose p)) K (⋀[K]^q E)) :
    F (push ![y, z] (bilinearTensor (exteriorPower.wedgePairing vol hpq) b c)) =
      ((finrank K E).choose p : ℝ) ^ F.wireExponent y z := by
  rw [F.congr ((bilinearTensor_equiv_unit _ b c).image (monotone_push ![y, z]))]
  exact F.apply_wire y z (Nat.choose_pos (by omega))

end Cslib.PartyTensor
