/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Padding
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Shared prices of polynomial families

A *polynomial family* of tensors over `I ⊕ Unit` has, at each index tuple `b`, a polynomial
`P b` over the field `K`; evaluating every entry at a parameter `z : K` gives the tensor
`Cslib.PartyTensor.evalFamily X P z`. Fix an additive spectral point `F` over `I`, finitely many
exceptional parameters `B`, polynomial families `X i, P i` and bounds `p i`. For each parameter
`z ∉ B` separately, the bounds `G (evalFamily (X i) (P i) z) ≤ p i` are attained by an extension
`G` of `F` to the new party exactly when they pass the product tests
(`Cslib.PartyTensor.AdditiveSpectralPoint.exists_extension_iff`). The field `K` has *shared
prices* (`Cslib.PartyTensor.SharedPrice`) when then a single extension attains the bounds at all
parameters `z ∉ B` at once: the new party carries one label shared by all parameters.

Shared prices follow from *synchronization* (`Cslib.PartyTensor.Synchronization`): an upper bound
on the assisted cost of a product of family members that holds whenever all of them are evaluated
at one common parameter also holds when each is evaluated at its own parameter
(`Cslib.PartyTensor.Synchronization.sharedPrice`).

In the source, shared prices of the algebraic closure `AlgebraicClosure F` of a finite field `F`
are what the routing and sorting estimates consume, and their failure forces `omega F = 9 / 4`
with rectangular rigidity; a strict saving `omega F < 9 / 4` therefore gives shared prices. Those
consumers are not formalized here. The shared label of
`CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Perimeter` is the unit
tensor at three sites, priced by a single spectral point; a shared price here is the requirement
that one extension prices a whole parameter family at once.

## Main definitions

* `Cslib.PartyTensor.evalFamily`: a polynomial family evaluated at a parameter.
* `Cslib.PartyTensor.SharedPrice`: one extension for all parameters.
* `Cslib.PartyTensor.Synchronization`: assisted costs at independent parameters.

## Main results

* `Cslib.PartyTensor.sharedPrice_iff`: shared prices from one extension per parameter.
* `Cslib.PartyTensor.Synchronization.sharedPrice`: synchronization gives shared prices.

## References

* [OpenAI2026MatrixExponentNineFourths], §12: Theorem 12.1 (Synchronization), p. 44, proves
  synchronization for algebraically closed fields `F` with `omega F < 9 / 4`; Corollary 12.2
  (Simultaneous pricing), p. 46, derives one extension for a whole family. Here both are
  properties of the field, for polynomial families in one parameter with finitely many exceptional
  parameters, as in the Lean source; neither theorem is proved here.
* openai/math at revision `3344da59991ed94f9ba711217b29c1d760badfa6`, module
  `OAI.LinearAlgebra.MatrixExponent.Prices.Sync`
-/

public section

namespace Cslib.PartyTensor

open scoped NNReal

/-- The tensor over the parties `J` with legs `X q` whose entry at `b` is the value at `z` of the
polynomial `P b`. -/
@[expose] def evalFamily {K : Type*} [CommSemiring K] {J : Type} (X : J → Type)
    [∀ q, Fintype (X q)] [∀ q, DecidableEq (X q)] (P : (∀ q, X q) → Polynomial K) (z : K) :
    PartyTensor K J where
  Index := X
  entry b := (P b).eval z

/-- The field `K` has *shared prices* (the conclusion of [OpenAI2026MatrixExponentNineFourths, §12,
Corollary 12.2, p. 46] for polynomial families in one parameter): let `F` be an additive spectral
point over parties `I`, let `B` be a finite set of exceptional parameters, and let `X i, P i` be
polynomial families of tensors over `I ⊕ Unit` with bounds `p i`. If for every parameter `z ∉ B` the
bounds pass the product tests of `Cslib.PartyTensor.AdditiveSpectralPoint.exists_extension_iff` (so
that some extension of `F` attains them at `z`), then a single extension `G` of `F` has
`G (evalFamily (X i) (P i) z) ≤ p i` for every `i` and every `z ∉ B`. -/
@[expose] def SharedPrice (K : Type*) [Field K] : Prop :=
  ∀ (I ι : Type) [Fintype I] [DecidableEq I] [Nonempty I] (F : AdditiveSpectralPoint K I)
    (B : Finset K) (X : ι → I ⊕ Unit → Type) [∀ i q, Fintype (X i q)]
    [∀ i q, DecidableEq (X i q)] (P : ∀ i, (∀ q, X i q) → Polynomial K) (p : ι → ℝ≥0),
    (∀ z ∉ B, ∀ (n : ℕ) (w : Fin n → ι) (s : PartyTensor K I),
      push Sum.inl s ≤ prod (fun k => evalFamily (X (w k)) (P (w k)) z) →
        F s ≤ ∏ k, p (w k)) →
    ∃ G : AdditiveSpectralPoint K (I ⊕ Unit), (∀ s, G (push Sum.inl s) = F s) ∧
      ∀ i, ∀ z ∉ B, G (evalFamily (X i) (P i) z) ≤ p i

/-- Shared prices: whenever every parameter `z ∉ B` separately has an extension of `F` attaining
the bounds, one extension attains them at all parameters `z ∉ B`. -/
theorem sharedPrice_iff {K : Type*} [Field K] :
    SharedPrice K ↔
      ∀ (I ι : Type) [Fintype I] [DecidableEq I] [Nonempty I] (F : AdditiveSpectralPoint K I)
        (B : Finset K) (X : ι → I ⊕ Unit → Type) [∀ i q, Fintype (X i q)]
        [∀ i q, DecidableEq (X i q)] (P : ∀ i, (∀ q, X i q) → Polynomial K) (p : ι → ℝ≥0),
        (∀ z ∉ B, ∃ G : AdditiveSpectralPoint K (I ⊕ Unit), (∀ s, G (push Sum.inl s) = F s) ∧
          ∀ i, G (evalFamily (X i) (P i) z) ≤ p i) →
        ∃ G : AdditiveSpectralPoint K (I ⊕ Unit), (∀ s, G (push Sum.inl s) = F s) ∧
          ∀ i, ∀ z ∉ B, G (evalFamily (X i) (P i) z) ≤ p i := by
  constructor
  · intro h I ι _ _ _ F B X _ _ P p ht
    exact h I ι F B X P p fun z hz =>
      (F.exists_extension_iff (fun i => evalFamily (X i) (P i) z) p).1 (ht z hz)
  · intro h I ι _ _ _ F B X _ _ P p ht
    exact h I ι F B X P p fun z hz =>
      (F.exists_extension_iff (fun i => evalFamily (X i) (P i) z) p).2 (ht z hz)

/-- *Synchronization* over the field `K` (the conclusion of [OpenAI2026MatrixExponentNineFourths,
§12, Theorem 12.1, p. 44] for polynomial families in one parameter): let `F` be an additive spectral
point over parties `I`, let `B` be a finite set of exceptional parameters, and let `X i, P i` be
polynomial families of tensors over `I ⊕ Unit`. If the assisted cost of a product
`∏ k, evalFamily (X (w k)) (P (w k)) y` is at most `r` for every common parameter `y ∉ B`, then so
is the assisted cost of the product with independent parameters `z k ∉ B`. -/
@[expose] def Synchronization (K : Type*) [Field K] : Prop :=
  ∀ (I ι : Type) [Fintype I] [DecidableEq I] [Nonempty I] (F : AdditiveSpectralPoint K I)
    (B : Finset K) (X : ι → I ⊕ Unit → Type) [∀ i q, Fintype (X i q)]
    [∀ i q, DecidableEq (X i q)] (P : ∀ i, (∀ q, X i q) → Polynomial K) (n : ℕ) (w : Fin n → ι)
    (z : Fin n → K), (∀ k, z k ∉ B) → ∀ r : ℝ≥0,
    (∀ y ∉ B, F.assisted (prod fun k => evalFamily (X (w k)) (P (w k)) y) ≤ r) →
      F.assisted (prod fun k => evalFamily (X (w k)) (P (w k)) (z k)) ≤ r

/-- Synchronization gives shared prices: the bounds at each parameter separately bound the
assisted costs at independent parameters, which is the assisted test for one extension at all
parameters. -/
theorem Synchronization.sharedPrice {K : Type*} [Field K] (h : Synchronization K) :
    SharedPrice K := by
  intro I ι _ _ _ F B X _ _ P p ht
  have hz (y : K) (hy : y ∉ B) (n : ℕ) (w : Fin n → ι) :
      F.assisted (prod fun k => evalFamily (X (w k)) (P (w k)) y) ≤ ∏ k, p (w k) :=
    (F.exists_extension_iff_assisted (fun i => evalFamily (X i) (P i) y) p).1
      ((F.exists_extension_iff (fun i => evalFamily (X i) (P i) y) p).2 (ht y hy)) n w
  obtain ⟨G, he, hb⟩ := (F.exists_extension_iff_assisted
    (fun j : ι × {y // y ∉ B} => evalFamily (X j.1) (P j.1) j.2) fun j => p j.1).2
    fun n w => h I ι F B X P n (fun k => (w k).1) (fun k => (w k).2) (fun k => (w k).2.property) _
      fun y hy => hz y hy n fun k => (w k).1
  exact ⟨G, he, fun i z hz => hb (i, ⟨z, hz⟩)⟩

end Cslib.PartyTensor
