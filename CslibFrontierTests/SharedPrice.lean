/-
Copyright (c) 2026 Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Shared
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Extending the matrix-rank additive point to a third party: the assisted cost of an old tensor
is its rank, the product test rules out a bound below the rank, and the shared-price property is
stated over the algebraic closure of a finite field, where its consumers use it. -/

set_option linter.privateModule false

namespace CslibFrontierTests.SharedPrice

open Cslib Cslib.PartyTensor
open scoped NNReal

private noncomputable abbrev F := AdditiveSpectralPoint.matrixRank ℚ

-- The assisted cost of the unit tensor of size three, with a trivial leg at the new party, is
-- its rank.
example :
    F.assisted (push Sum.inl (unit ℚ (Fin 2) 3) : PartyTensor ℚ (Fin 2 ⊕ Unit)) = 3 := by
  rw [AdditiveSpectralPoint.assisted_push_inl, AdditiveSpectralPoint.map_unit]
  norm_num

-- Every extension keeps the rank of old tensors.
example : ∃ G : AdditiveSpectralPoint ℚ (Fin 2 ⊕ Unit),
    G (push Sum.inl (unit ℚ (Fin 2) 3)) = 3 := by
  obtain ⟨G, hG⟩ := F.exists_extension Unit
  exact ⟨G, by rw [hG, AdditiveSpectralPoint.map_unit]; norm_num⟩

-- The product test with one factor rules out pricing the unit tensor of size two at `1`.
example : ¬ ∃ G : AdditiveSpectralPoint ℚ (Fin 2 ⊕ Unit), (∀ s, G (push Sum.inl s) = F s) ∧
    ∀ _ : Unit, G (push Sum.inl (unit ℚ (Fin 2) 2)) ≤ 1 := by
  rw [F.exists_extension_iff (fun _ : Unit => push Sum.inl (unit ℚ (Fin 2) 2)) fun _ => 1]
  intro h
  have := h 1 (fun _ => ()) (unit ℚ (Fin 2) 2)
    (antisymmRel_prod_unique (κ := Fin 1) fun _ => push Sum.inl (unit ℚ (Fin 2) 2)).2
  rw [AdditiveSpectralPoint.map_unit] at this
  norm_num at this

-- A polynomial family evaluates entrywise.
example (z : ℚ) (b : ∀ _ : Fin 2 ⊕ Unit, Fin 2) :
    (evalFamily (fun _ => Fin 2) (fun _ => Polynomial.X + 1) z).entry b = z + 1 := by
  simp [evalFamily]

-- The shared-price property is stated over the algebraic closure of a finite field.
example (k : Type) [Field k] [Finite k] : Prop := SharedPrice (AlgebraicClosure k)

end CslibFrontierTests.SharedPrice
