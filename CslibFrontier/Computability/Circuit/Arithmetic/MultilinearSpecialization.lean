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
# Specialization of syntactically multilinear circuits

An exact circuit for a Boolean multilinear representative can be specialized to any
algebraically closed field of the same characteristic. Only its scalar labels change, so its
wiring, size and syntactic multilinearity survive specialization. A common ring and a
specialization of its finitely many gate constants suffice even for transcendental labels.
-/

public section

namespace Cslib.Circuits

variable {F L : Type*} {n m g : ℕ}

private theorem wireSupport_map_constants (f : F → L) (p : Program (arithSignature F) n g)
    (w : Wire n g) : (p.mapOp (ArithOp.map f)).wireSupport w = p.wireSupport w := by
  let : (ArithOp.map f).Preserves (supportInterpretation (arithSignature F) n)
      (supportInterpretation (arithSignature L) n) := ⟨fun op _ => by cases op <;> rfl⟩
  cases w with
  | input => rfl
  | gate k => exact congrFun (p.eval_mapOp (φ := ArithOp.map f) (I := supportInterpretation _ n)
      (J := supportInterpretation _ n) (fun i => {i})) k

/-- Relabeling scalar gates preserves syntactic multilinearity. -/
theorem Circuit.IsSyntacticallyMultilinear.map_constants {c : Circuit (arithSignature F) n m}
    (hc : c.IsSyntacticallyMultilinear) (f : F → L) :
    (c.mapOp (ArithOp.map f)).IsSyntacticallyMultilinear := by
  suffices ∀ {k} (p : Program (arithSignature F) n k), p.IsDecomposableAt (· = .mul) →
      (p.mapOp (ArithOp.map f)).IsDecomposableAt (· = .mul) from this c.program hc
  intro k p hp
  induction p with
  | empty => simp
  | gate p line ih =>
    rw [Program.isDecomposableAt_gate_iff] at hp
    rw [Program.mapOp_gate, Program.isDecomposableAt_gate_iff]
    refine ⟨ih hp.1, ?_⟩
    obtain ⟨op, args⟩ := line
    cases op with
    | add | const => intro h; cases h
    | mul =>
      intro _ a b hab
      change Disjoint ((p.mapOp (ArithOp.map f)).wireSupport (args a))
        ((p.mapOp (ArithOp.map f)).wireSupport (args b))
      simpa only [wireSupport_map_constants] using
        (show Disjoint (p.wireSupport (args a)) (p.wireSupport (args b)) from hp.2 rfl hab)

private theorem map_boolean_extension {A B : Type*} [CommRing A] [CommRing B] (h : A →+* B)
    (f : (Fin n → Bool) → Bool) :
    MvPolynomial.map h (BitString.multilinearExtension fun z => BitString.bitVal A (f z)) =
      BitString.multilinearExtension fun z => BitString.bitVal B (f z) := by
  classical
  simp [BitString.multilinearExtension, BitString.indicatorPoly, BitString.bitVal, apply_ite]

/-- A syntactically multilinear circuit computing a Boolean function specializes, by a single
relabeling of its constants, to an algebraically closed field of the same characteristic. -/
theorem Circuit.exists_specialization_of_computesMultilinear {F : Type*} [Field F]
    (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [CharP F p] [CharP K p]
    (c : Circuit (arithSignature F) n 1) {f : (Fin n → Bool) → Bool}
    (hc : c.IsSyntacticallyMultilinear) (hf : c.ComputesMultilinear f) :
    ∃ φ : F → K, (c.mapOp (ArithOp.map φ)).IsSyntacticallyMultilinear ∧
      (c.mapOp (ArithOp.map φ)).ComputesMultilinear f := by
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
    rw [hg 0, map_boolean_extension, Circuit.polynomial_mapOp_ringHom]
    change c.polynomial 0 = _ at hf
    rw [hf, map_boolean_extension]
  refine ⟨ψ ∘ g ∘ ι, hc.map_constants _, ?_⟩
  change (c.mapOp _).polynomial 0 = _
  change e.polynomial 0 = _ at he
  have h := congrArg (MvPolynomial.map ψ) he
  rw [← Circuit.polynomial_mapOp_ringHom, map_boolean_extension] at h
  simpa only [e, d, ← Circuit.mapOp_comp, ArithOp.map_comp, Function.comp_assoc] using h

end Cslib.Circuits
