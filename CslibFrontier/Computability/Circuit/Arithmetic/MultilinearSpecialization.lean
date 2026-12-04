/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear
public import CslibFrontier.Foundations.RingTheory.Specialization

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
  classical
  obtain ⟨T, _, _, ⟨ι⟩, ⟨κ⟩⟩ := exists_common_ring F K p
  let d := c.mapOp (ArithOp.map ι)
  obtain ⟨S, hS⟩ := d.exists_finset_lift_constants
  obtain ⟨A, hA, ⟨ψ⟩⟩ := exists_specialisation κ S
  obtain ⟨g, hg⟩ := hS A.subtype fun t ht => ⟨⟨t, hA ht⟩, rfl⟩
  let e := d.mapOp (ArithOp.map g)
  have he : e.ComputesMultilinear f := by
    change e.polynomial 0 = _
    apply MvPolynomial.map_injective A.subtype A.subtype_injective
    rw [hg 0, BitString.map_multilinearExtension, Circuit.polynomial_mapOp_ringHom]
    change c.polynomial 0 = _ at hf
    rw [hf, BitString.map_multilinearExtension]
    simp only [Function.comp_def, BitString.map_bitVal]
  refine ⟨ψ ∘ g ∘ ι, ?_⟩
  change (c.mapOp _).polynomial 0 = _
  change e.polynomial 0 = _ at he
  have h := congrArg (MvPolynomial.map ψ) he
  rw [← Circuit.polynomial_mapOp_ringHom, BitString.map_multilinearExtension] at h
  simp only [Function.comp_def, BitString.map_bitVal] at h
  simpa only [e, d, ← Circuit.mapOp_comp, ArithOp.map_comp, Function.comp_assoc] using h

end Cslib.Circuits
