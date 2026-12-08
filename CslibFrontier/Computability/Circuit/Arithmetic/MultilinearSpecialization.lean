/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Specialization

/-!
# Specialization of circuits computing Boolean multilinear representatives

An exact circuit for a Boolean multilinear representative can be specialized to any
algebraically closed field of the same characteristic. Only its scalar labels change, so its
wiring and size survive specialization. For a syntactically multilinear input,
`Circuit.IsSyntacticallyMultilinear.map_constants` preserves that property. A common ring and a
specialization of its finitely many gate constants suffice even for transcendental labels.
The target field lives in universe zero, as in `exists_common_ring`.

* `Circuit.exists_specialization_of_computesMultilinear`: one relabeling preserves the
  polynomial computed by an exact circuit for the multilinear representative of a Boolean function.
-/

public section

namespace Cslib.Circuits

variable {n : ℕ}

/-- Relabeling scalar gates preserves syntactic multilinearity. -/
theorem Circuit.IsSyntacticallyMultilinear.map_constants {F L : Type*} {m : ℕ}
    {c : Circuit (arithSignature F) n m} (hc : c.IsSyntacticallyMultilinear) (f : F → L) :
    (c.mapOp (ArithOp.map f)).IsSyntacticallyMultilinear :=
  Program.IsDecomposableAt.mapOp hc (ArithOp.map f) fun op h => by
    cases op with
    | mul => rfl
    | add | const => cases h

/-- A circuit computing a Boolean multilinear representative specializes by a single relabeling
of its constants to an algebraically closed field of the same characteristic. -/
theorem Circuit.exists_specialization_of_computesMultilinear {F : Type*} [Field F]
    (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [CharP F p] [CharP K p]
    (c : Circuit (arithSignature F) n 1) {f : (Fin n → Bool) → Bool}
    (hf : c.ComputesMultilinear f) :
    ∃ φ : F → K, (c.mapOp (ArithOp.map φ)).ComputesMultilinear f := by
  let q : MvPolynomial (Fin n) ℤ := BitString.multilinearExtension (BitString.bitVal ℤ ∘ f)
  change c.polynomial 0 = _ at hf
  obtain ⟨φ, hφ⟩ := c.exists_specialization_of_rename_polynomial_eq K p id 0 q (by
    simpa only [MvPolynomial.rename_id_apply, q, BitString.map_multilinearExtension,
      Function.comp_def, BitString.map_bitVal] using hf)
  refine ⟨φ, ?_⟩
  change (c.mapOp (ArithOp.map φ)).polynomial 0 = _
  simpa only [MvPolynomial.rename_id_apply, q, BitString.map_multilinearExtension,
    Function.comp_def, BitString.map_bitVal] using hφ

end Cslib.Circuits
