/-
Copyright (c) 2026 Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.MatrixRank
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact

/-!
# Prices on a two-point metric space

Place the legs at two sites, group the legs at each site, and take the rank of the resulting
matrix. The price of a nonzero tensor is the distance between the sites times the base-two
logarithm of this rank. This is the two-site specialization of the cut example in
[OpenAI2026EuclideanSpectrum, §§2.1–2.2]. The placed point adds on direct sums exactly when
the placement uses both sites.
-/

public section

namespace Cslib.PartyTensor.PricedSpace

variable {K : Type} [Field K] {X : Type*} [MetricSpace X]

private theorem dist_mul_wireExponent (e : X ≃ Fin 2) (a b : X) :
    dist (e.symm 0) (e.symm 1) * (SpectralPoint.matrixRank K).wireExponent (e a) (e b) =
      dist a b := by
  obtain ⟨i, rfl⟩ := e.symm.surjective a
  obtain ⟨j, rfl⟩ := e.symm.surjective b
  simp only [Equiv.apply_symm_apply, SpectralPoint.matrixRank_wireExponent]
  fin_cases i <;> fin_cases j <;> simp [dist_comm]

/-- Group the legs by their site and evaluate the matrix-rank point at scale equal to the
distance between the two sites. Empty fibers give one-dimensional matrix indices. -/
noncomputable def twoSite (K : Type) [Field K] (e : X ≃ Fin 2) : PricedSpace K X where
  point z := (SpectralPoint.matrixRank K).pull (e ∘ z)
  scale _ := dist (e.symm 0) (e.symm 1)
  scale_pos _ := dist_pos.mpr (e.symm.injective.ne (by decide))
  price_push' z π t := by
    simp only [SpectralPoint.pull_apply, (SpectralPoint.matrixRank K).congr
      (antisymmRel_push_push (e ∘ z) π t)]
    rfl
  wire_le z a b := by
    rw [SpectralPoint.pull_wireExponent]
    exact (dist_mul_wireExponent (K := K) e (z a) (z b)).le

/-- The point attached to a placement in the two-site price model adds on block direct sums
exactly when the placement uses both sites. -/
theorem twoSite_point_isAdditive_iff (e : X ≃ Fin 2) {I : Type} [Fintype I] [DecidableEq I]
    (z : I → X) : ((twoSite K e).point z).IsAdditive ↔ Function.Surjective z :=
  (SpectralPoint.matrixRank_pull_isAdditive_iff (e ∘ z)).trans
    (Function.Surjective.of_comp_iff' e.bijective z)

/-- The metric of the two sites is realized exactly on every finite placement. -/
theorem twoSite_hasExactWirePrices (e : X ≃ Fin 2) : (twoSite K e).HasExactWirePrices := by
  constructor
  intro I _ _ z a b
  change _ * ((SpectralPoint.matrixRank K).pull (e ∘ z)).wireExponent a b = _
  rw [SpectralPoint.pull_wireExponent]
  exact dist_mul_wireExponent (K := K) e (z a) (z b)

/-- For a nonzero placed tensor the price in bits is distance times log base two of the rank
across the cut. -/
theorem twoSite_priceBits (e : X ≃ Fin 2) {I : Type} [Fintype I] [DecidableEq I]
    (z : I → X) {t : PartyTensor K I} {x : ∀ i, t.Index i} (h : t.entry x ≠ 0) :
    (twoSite K e).priceBits z t =
      ↑(dist (e.symm 0) (e.symm 1) * Real.logb 2 ((push (e ∘ z) t).toMatrix.rank : ℝ)) := by
  classical
  simp only [priceBits, ite_eq_left (show ∃ y, t.entry y ≠ 0 from ⟨x, h⟩), price,
    twoSite, SpectralPoint.pull_apply, SpectralPoint.matrixRank_apply, Real.logb, mul_div_assoc]

end Cslib.PartyTensor.PricedSpace
