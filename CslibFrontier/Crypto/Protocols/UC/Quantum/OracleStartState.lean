/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.PureState
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.DenseLayout

/-!
# Appending a zero register to a pure caller state

The basis embedding for fresh wires agrees with the density-state initialization of
`QMachine.run`. This identifies the initial vector in a compressed execution with the
caller state embedded beside the empty database.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Extraction

open Cslib.Quantum Cslib.Quantum.CompressedOracle Matrix Finset

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- The basis states with `b` fresh wires at `0` appended. -/
def zeroExtEmb {a : ℕ} (b : ℕ) : (Fin a → Bool) × Ref ↪ (Fin (a + b) → Bool) × Ref :=
  ⟨Prod.map (zeroIndex b) id, (zeroIndex_injective b).prodMap Function.injective_id⟩

/-- **A vector with `b` fresh wires at `0`** appended to its wires. -/
noncomputable def zeroExtVec {a : ℕ} (b : ℕ) (ψ : EuclideanSpace ℂ ((Fin a → Bool) × Ref)) :
    EuclideanSpace ℂ ((Fin (a + b) → Bool) × Ref) :=
  embedVec (zeroExtEmb b) ψ

theorem norm_zeroExtVec {a : ℕ} (b : ℕ) (ψ : EuclideanSpace ℂ ((Fin a → Bool) × Ref)) :
    ‖zeroExtVec b ψ‖ = ‖ψ‖ :=
  norm_embedVec ψ

theorem toEuclideanLin_embedMatrix_zeroIndex {a : ℕ} (b : ℕ)
    (ψ : EuclideanSpace ℂ ((Fin a → Bool) × Ref)) :
    (embedMatrix (Prod.map (zeroIndex (a := a) b) (id : Ref → Ref))).toEuclideanLin ψ =
      zeroExtVec b ψ := by
  ext w
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, embedMatrix, ite_mul,
    one_mul, zero_mul]
  by_cases hw : ∃ p, zeroExtEmb b p = w
  · obtain ⟨p, rfl⟩ := hw
    rw [zeroExtVec, embedVec_apply_embed, Finset.sum_eq_single p]
    · exact ite_eq_left rfl
    · intro p' _ hp'
      exact ite_eq_right fun h => hp' ((zeroExtEmb b).injective h).symm
    · simp
  · rw [zeroExtVec, embedVec_apply_of_not ψ hw]
    exact Finset.sum_eq_zero fun p _ => ite_eq_right fun h => hw ⟨p, h.symm⟩

/-- **Zero-extending a pure state** (`zeroExtend`, as `QMachine.run` uses it): the pure state of
the vector with the fresh wires at `0`. -/
theorem zeroExtend_pureDeviceState {a : ℕ} (b : ℕ) (ψ : EuclideanSpace ℂ ((Fin a → Bool) × Ref))
    (hψ : ‖ψ‖ = 1) :
    zeroExtend (pureDeviceState ψ hψ) b =
      pureDeviceState (zeroExtVec b ψ) ((norm_zeroExtVec b ψ).trans hψ) := by
  apply DeviceState.ext
  · change densityConj _ (pureState _) = pureState _
    rw [densityConj_pureState, toEuclideanLin_embedMatrix_zeroIndex]
  · rfl

theorem wires_equiv_inl {A B : Type} [Wires A] [Wires B] (w : A) :
    Wires.equiv (W := A ⊕ B) (Sum.inl w) = Fin.castAdd (Wires.card B) (Wires.equiv w) :=
  rfl

theorem wires_equiv_inr {A B : Type} [Wires A] [Wires B] (o : B) :
    Wires.equiv (W := A ⊕ B) (Sum.inr o) = Fin.natAdd (Wires.card A) (Wires.equiv o) :=
  rfl

end Cslib.Crypto.Protocols.UC.Quantum.Extraction
