/-
Copyright (c) 2026 Anthropic, PBC. and Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, Christian Reitwiessner, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import CslibFrontier.Foundations.RingTheory.Specialization

/-!
# Specialization of arithmetic circuit constants

If an output of a circuit computes an integer-coefficient polynomial after renaming its inputs,
relabeling the constants specializes that output to an algebraically closed field of the same
characteristic. The same input renaming and gate graph are used in both fields. The target field
lives in universe zero, as in `Cslib.exists_common_ring`.

The common-ring and coefficient-injectivity argument is adapted from `Paper.lem_transfer` in the
Lean formalization of *VP ≠ VNP over every field* [AnthropicVPVNP2026, Lemma M.1].

## Main results

* `Cslib.Circuits.Circuit.exists_specialization_of_rename_polynomial_eq`.
-/

public section

namespace Cslib.Circuits

open MvPolynomial

/-- If an output computes an integer-coefficient polynomial under an input renaming, its constants
can be relabeled into an algebraically closed field of the same characteristic so that it computes
the same polynomial under that renaming. The renaming may identify input variables. -/
theorem Circuit.exists_specialization_of_rename_polynomial_eq {F X : Type*} [Field F]
    (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [CharP F p] [CharP K p] {n m : ℕ}
    (c : Circuit (arithSignature F) n m) (x : Fin n → X) (j : Fin m) (q : MvPolynomial X ℤ)
    (h : rename x (c.polynomial j) = map (Int.castRingHom F) q) :
    ∃ φ : F → K, rename x ((c.mapOp (ArithOp.map φ)).polynomial j) = map (Int.castRingHom K) q := by
  obtain ⟨T, _, _, ⟨ι⟩, ⟨κ⟩⟩ := exists_common_ring F K p
  let d := c.mapOp (ArithOp.map ι)
  obtain ⟨S, hS⟩ := d.exists_finset_lift_constants
  obtain ⟨A, hA, ⟨ψ⟩⟩ := exists_specialisation κ S
  obtain ⟨g, hg⟩ := hS A.subtype fun t ht => ⟨⟨t, hA ht⟩, rfl⟩
  let e := d.mapOp (ArithOp.map g)
  have he : rename x (e.polynomial j) = map (Int.castRingHom A) q := by
    apply map_injective A.subtype A.subtype_injective
    rw [map_rename, hg j, Circuit.polynomial_mapOp_ringHom, ← map_rename, h, map_map, map_map]
    exact congrArg (fun r => map r q) (Subsingleton.elim _ _)
  refine ⟨ψ ∘ g ∘ ι, ?_⟩
  have hψ := congrArg (map ψ) he
  rw [map_rename, ← Circuit.polynomial_mapOp_ringHom, map_map] at hψ
  have hcast : ψ.comp (Int.castRingHom A) = Int.castRingHom K := Subsingleton.elim _ _
  rw [hcast] at hψ
  simpa only [e, d, ← Circuit.mapOp_comp, ArithOp.map_comp, Function.comp_assoc] using hψ

end Cslib.Circuits
