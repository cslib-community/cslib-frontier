/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact

/-!
# Spectral spaces as priced spaces

A spectral space after [OpenAI2026HamiltonianPermanent, Section 2.1] assigns a spectral point to
each finite placement `z` and a nonnegative rate `δ(A)` to its set `A` of occupied sites. Prices
agree under grouping, and on a positive-rate placement the spectral points are normalized on unit
tensors. Binary wires realize the distance of their endpoints exactly, so the spectral space
gives a `Cslib.PartyTensor.PricedSpace` with exact wire prices.

The inherited `Cslib.PartyTensor.PricedSpace.transport` and
`Cslib.PartyTensor.PricedSpace.price_le_of_coveredBy` give the transport and cover bounds after
[OpenAI2026HamiltonianPermanent, Lemma 2.1]. The cover charge is `δ(A) log L` for a cover by
`L` tensors. The price of the two-valued unit tensor identifies the diagonal rate `δ(A)` on
nonempty placements.

This construction uses multiplicative upper functionals with cover subadditivity, pseudometric
placements and real price zero on the zero array. The manuscript uses direct-sum additivity,
metric sites and price `-∞` for the zero tensor. Zariski closedness of price sublevels remains
open in #8623.

## Main definitions

* `Cslib.PartyTensor.SpectralSpace` and `Cslib.PartyTensor.SpectralSpace.toPricedSpace`.

## Main results

* `Cslib.PartyTensor.SpectralSpace.toPricedSpace_hasExactWirePrices`: the scaled wire exponents
  equal the site distances.
* `Cslib.PartyTensor.SpectralSpace.price_unit_two`: the price of the binary unit tensor is the
  occupied sites' rate times `log 2`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 2.1 and
  Lemma 2.1][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.PartyTensor

open Finset

/-- A *spectral space* after [OpenAI2026HamiltonianPermanent, Section 2.1]: a pseudometric
space with multiplicative upper functionals on finite placements and a rate `δ(A)` for each
finite set. The functionals are normalized on unit tensors whenever the rate is positive.
The price at `z` is `δ(A) log φ_z` for the set `A` of occupied sites. Prices of nonzero arrays
agree after grouping legs or adding one-dimensional slots. The rate of two points is their
distance, and the empty set has rate `0`. -/
structure SpectralSpace (K : Type*) [Field K] (X : Type*) [PseudoMetricSpace X]
    [DecidableEq X] where
  /-- The spectral point on the tensors over a finite family of points. -/
  point : ∀ {I : Type} [Fintype I] [DecidableEq I], (I → X) → SpectralPoint K I
  /-- The rate `δ(A)` of a finite set of points. -/
  delta : Finset X → ℝ
  /-- Rates are nonnegative. -/
  delta_nonneg : ∀ A, 0 ≤ delta A
  /-- The empty placement has rate zero. -/
  delta_empty : delta ∅ = 0
  /-- A wire costs its length: `δ({a, b}) = d(a, b)`. -/
  delta_pair : ∀ a b : X, delta {a, b} = dist a b
  /-- On a support of positive rate the spectral point is normalized on unit tensors. -/
  point_unit : ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (z : I → X),
    0 < delta (univ.image z) → ∀ n : ℕ, 1 ≤ n → point z (unit K I n) = n
  /-- Prices agree after grouping legs at their points or adding one-dimensional slots. -/
  price_push : ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (z : I → X) (π : J → I) (t : PartyTensor K J) (y : ∀ j, t.Index j), t.entry y ≠ 0 →
    delta (univ.image z) * Real.log (point z (push π t)) =
      delta (univ.image (z ∘ π)) * Real.log (point (z ∘ π) t)

namespace SpectralSpace

variable {K : Type*} [Field K] {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
  (S : SpectralSpace K X)

omit [PseudoMetricSpace X] in
private theorem image_pair (a b : X) : (univ : Finset (Fin 2)).image ![a, b] = {a, b} := by
  ext c
  simp [Fin.exists_fin_two, eq_comm]

/-- The logarithmic price of a unit tensor is its support rate times the logarithm of
the unit size, including supports of zero rate. -/
private theorem delta_mul_log_unit {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (z : I → X)
    (n : ℕ) (hn : 1 ≤ n) : S.delta (univ.image z) * Real.log (S.point z (unit K I n)) =
      S.delta (univ.image z) * Real.log n := by
  rcases (S.delta_nonneg (univ.image z)).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · rw [S.point_unit z h n hn]

private theorem wire_eq_dist {I : Type} [Fintype I] [DecidableEq I] (z : I → X) (p q : I) :
    S.delta (univ.image z) * (S.point z).wireExponent p q = dist (z p) (z q) := by
  have hy : (unit K (Fin 2) 2).entry (fun _ => (0 : Fin 2)) ≠ 0 := by simp [unit_entry]
  have hw := S.price_push z ![p, q] (unit K (Fin 2) 2) _ hy
  have hsites : z ∘ ![p, q] = ![z p, z q] := by
    funext i
    fin_cases i <;> rfl
  rw [S.delta_mul_log_unit _ 2 one_le_two, hsites, image_pair, S.delta_pair] at hw
  change S.delta _ * Real.log (S.point z (wire K 2 p q)) = _ at hw
  rw [(S.point z).apply_wire_two, Real.log_rpow (by norm_num), ← mul_assoc] at hw
  exact mul_right_cancel₀ (Real.log_pos one_lt_two).ne' hw

/-- A spectral space is a priced space with the rate of the occupied sites as its scale. -/
@[expose] noncomputable def toPricedSpace : PricedSpace K X where
  point := S.point
  scale z := S.delta (univ.image z)
  scale_nonneg _ := S.delta_nonneg _
  price_push' z π t := by
    by_cases h : ∃ y, t.entry y ≠ 0
    · obtain ⟨y, hy⟩ := h
      exact S.price_push z π t y hy
    · have ht (y : ∀ j, t.Index j) : t.entry y = 0 := not_not.mp (not_exists.mp h y)
      rw [(S.point z).toUpperFunctional.eq_zero (fun x => (push_entry π t x).trans (ht _)),
        (S.point (z ∘ π)).toUpperFunctional.eq_zero ht, Real.log_zero, mul_zero, mul_zero]
  wire_le z p q := by exact (S.wire_eq_dist z p q).le

/-- The scaled binary wire exponent in a spectral space is exactly the site distance. -/
theorem toPricedSpace_hasExactWirePrices : S.toPricedSpace.HasExactWirePrices :=
  ⟨S.wire_eq_dist⟩

/-- The price of a two-valued diagonal is its support rate times `log 2`. -/
theorem price_unit_two {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (z : I → X) :
    S.toPricedSpace.price z (unit K I 2) = S.delta (univ.image z) * Real.log 2 := by
  change S.delta _ * Real.log (S.point z (unit K I 2)) = _
  simpa using S.delta_mul_log_unit z 2 one_le_two

/-- Tensors with no parties have price zero in a spectral space. -/
theorem price_isEmpty {I : Type} [Fintype I] [DecidableEq I] [IsEmpty I] (z : I → X)
    (t : PartyTensor K I) : S.toPricedSpace.price z t = 0 := by
  simp [PricedSpace.price, toPricedSpace, univ_eq_empty, S.delta_empty]

end SpectralSpace

end Cslib.PartyTensor
