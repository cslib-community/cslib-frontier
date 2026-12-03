/-
Copyright (c) 2026 Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Basic
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.MatrixRank
import CslibFrontier.Foundations.Geometry.CAT0.Geodesic
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.Curvature

/-!
# Real-line distance tables in the wire-price cone

Over any field, every finite list of real numbers gives a distance table in the closed cone
of nonnegative multiples of spectral wire exponents. The approximants here come from
multiplicative upper functionals, as in the native definition of `SpectralPoint`. The
spectral-line construction in [OpenAI2026EuclideanSpectrum, §7, p. 30] gives compatible
prices on all placed tensors using spectral points that also satisfy direct-sum additivity
(§§2.1–2.2). Two-party matrix rank gives a wire of exponent one.
The price-space extension of [AnthropicVPVNP2026, Proposition C.3] places it in a complete
CAT(0) space whose metric is a price. Every finite list fits in a rescaling of the resulting
unit segment.
-/

public section

namespace Cslib.PartyTensor

/-- Over any field, the usual distance on the real line is a price. Every finite real
distance table lies in the closure of the scaled wire exponents. -/
theorem isPrice_real_dist (K : Type) [Field K] : IsPrice K (dist : ℝ → ℝ → ℝ) := by
  obtain ⟨X, _, _, f, hX, hf⟩ :=
    Circuits.Arithmetic.Separation.Curvature.exists_completeCAT0Space_of_isPrice
      (isPrice_wireExponent (SpectralPoint.matrixRank K))
  have hunit : dist (f 0) (f 1) = 1 := by rw [hf, SpectralPoint.matrixRank_wireExponent]; norm_num
  apply isPrice_of_finset
  intro S
  obtain ⟨lo, hlo⟩ := S.bddBelow
  obtain ⟨hi, hhi⟩ := S.bddAbove
  let L := max 1 (hi - lo)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  let t (a : S) := ((a : ℝ) - lo) / L
  have ht (a : S) : t a ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (hlo a.property)) hL.le,
      (div_le_one hL).mpr ((sub_le_sub_right (hhi a.property) lo).trans (le_max_right _ _))⟩
  let g (a : S) := CAT0.geod (f 0) (f 1) (t a)
  convert (hX.comp g).smul hL.le using 1
  funext a b
  wlog hab : (a : ℝ) ≤ b generalizing a b
  · rw [dist_comm (a : ℝ) b, dist_comm (g a) (g b)]
    exact this b a (le_of_not_ge hab)
  have htab : t a ≤ t b := div_le_div_of_nonneg_right (sub_le_sub_right hab lo) hL.le
  rw [show dist (g a) (g b) = _ from
    CAT0.dist_geod_geod_self (f 0) (f 1) (ht b).1 (ht b).2 (ht a).1 htab,
    hunit, mul_one, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab)]
  dsimp only [t]
  field_simp
  ring

end Cslib.PartyTensor
