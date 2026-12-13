/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.Curvature
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.Fan
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.RealLine

/-! Tests of Theorem C.1 and Proposition C.3 of [AnthropicVPVNP2026] and real-line prices.

* The CN inequality holds for the wire exponents of a spectral point.
* Every price is the pullback of the metric on a complete CAT(0) space with midpoints.
* One scaled spectral point approximates all distances of a concrete four-site list. -/

namespace CslibFrontierTests.CurvatureSpace

open Cslib Cslib.PartyTensor Cslib.Circuits.Arithmetic.Separation.Curvature

variable {K : Type} [Field K]

/-- Theorem C.1 for the wire exponents of a spectral point, which form a price. -/
example {V : Type} [Fintype V] [DecidableEq V] (F : SpectralPoint K V) (x v m z : V) {D : ℝ}
    (h1 : F.wireExponent x m ≤ D) (h2 : F.wireExponent v m ≤ D) (h3 : F.wireExponent x v = 2 * D) :
    F.wireExponent z m ^ 2 ≤
      1 / 2 * F.wireExponent z x ^ 2 + 1 / 2 * F.wireExponent z v ^ 2 - D ^ 2 :=
  isPrice_sq_le_of_mid (isPrice_wireExponent F) x v m z h1 h2 h3

/-- Proposition C.3: the points of a price embed isometrically into a complete CAT(0) space, in
which any two of them have a midpoint at half their distance. -/
example {V : Type} {w : V → V → ℝ} (hw : IsPrice K w) (a b : V) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteCAT0Space X) (f : V → X),
      dist (f a) (CAT0.mid (f a) (f b)) = w a b / 2 := by
  obtain ⟨X, _, _, f, -, hf⟩ := exists_completeCAT0Space_of_isPrice hw
  exact ⟨X, inferInstance, inferInstance, f, by rw [CAT0.dist_mid_left, hf]⟩

/-- Proposition C.3 for the zero price on `Bool`: the price space exists, its metric is a price,
and the images of `true` and `false` coincide with their midpoint. -/
example : ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteCAT0Space X) (f : Bool → X),
    IsPrice ℚ (fun a b : X => dist a b) ∧ dist (f true) (CAT0.mid (f true) (f false)) = 0 := by
  obtain ⟨X, _, _, f, hX, hf⟩ :=
    exists_completeCAT0Space_of_isPrice (isPrice_zero (K := ℚ) (Y := Bool))
  exact ⟨X, inferInstance, inferInstance, f, hX, by rw [CAT0.dist_mid_left, hf]; simp⟩

/-- Theorem C.1 with all hypotheses proved: in the price space of a price, the metric is a price
and `CAT0.mid x v` is at distance `|xv| / 2` from both ends, so the CN inequality holds at it. -/
example {V : Type} {w : V → V → ℝ} (hw : IsPrice ℚ w) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteCAT0Space X), ∀ x v z : X,
      dist z (CAT0.mid x v) ^ 2 ≤
        1 / 2 * dist z x ^ 2 + 1 / 2 * dist z v ^ 2 - (dist x v / 2) ^ 2 := by
  obtain ⟨X, _, _, -, hX, -⟩ := exists_completeCAT0Space_of_isPrice hw
  refine ⟨X, inferInstance, inferInstance, fun x v z => ?_⟩
  exact isPrice_sq_le_of_mid hX x v (CAT0.mid x v) z (CAT0.dist_mid_left x v).le
    (by rw [dist_comm, CAT0.dist_mid_right]) (by ring)

-- The sites -2, 1, 5, 1 include a repeated point and unequal consecutive gaps.
example {ε : ℝ} (hε : 0 < ε) :
    let d : Fin 4 → Fin 4 → ℝ :=
      ![![0, 3, 7, 3], ![3, 0, 4, 0], ![7, 4, 0, 4], ![3, 0, 4, 0]]
    ∃ (F : SpectralPoint K (Fin 4)) (c : ℝ), 0 ≤ c ∧
      ∀ i j, |d i j - c * F.wireExponent i j| < ε := by
  let x : Fin 4 → ℝ := ![-2, 1, 5, 1]
  obtain ⟨F, c, hc, h⟩ := (isPrice_real_dist K).exists_spectralPoint x hε
  refine ⟨F, c, hc, fun i j => ?_⟩
  convert h i j using 3
  fin_cases i <;> fin_cases j <;> norm_num [x, Real.dist_eq]

/-- Strict-`module` witness checking transparent unfolding and cone/membership lemmas for
`priceCone`, `prices`, and `IsPrice`. -/
example {V : Type} [Fintype V] [DecidableEq V] (F : SpectralPoint K V) :
    priceCone K V =
      {d | ∃ (G : SpectralPoint K V) (c : ℝ), 0 ≤ c ∧ d = fun u v => c * G.wireExponent u v} ∧
    prices K V = closure (priceCone K V) ∧
    (0 : V → V → ℝ) ∈ priceCone K V ∧
    (fun a b => 2 * F.wireExponent a b) ∈ priceCone K V ∧
    (fun a b => 2 * F.wireExponent a b) ∈ prices K V ∧
    IsPrice K F.wireExponent ∧
    (∀ δ : ℝ, 0 < δ → ∃ (G : SpectralPoint K V) (s : ℝ), 0 ≤ s ∧
      ∀ a b, |F.wireExponent a b - s * G.wireExponent a b| < δ) := by
  have hzero : (0 : V → V → ℝ) ∈ priceCone K V := zero_mem_priceCone
  have h2 : (fun a b => 2 * F.wireExponent a b) ∈ priceCone K V :=
    priceCone_smul (wireExponent_mem_priceCone F) (by norm_num)
  refine ⟨rfl, rfl, hzero, h2, priceCone_subset_prices K V h2, ?_, ?_⟩
  · rw [isPrice_iff]
    intro n f
    exact priceCone_subset_prices K (Fin n) (priceCone_comp f (wireExponent_mem_priceCone F))
  · exact (mem_prices_iff_forall_exists K F.wireExponent).1
      (priceCone_subset_prices K V
        ((mem_priceCone_iff K _).2 ⟨F, 1, zero_le_one, by funext a b; simp⟩))

end CslibFrontierTests.CurvatureSpace
