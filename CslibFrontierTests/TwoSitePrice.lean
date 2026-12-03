/-
Copyright (c) 2026 Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.TwoSite
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TwoCases.Basic

/-! Two sites three units apart test the scale, logarithm base and coincident-end convention.
The last example applies calibrated Euclidean prices to the separation library's flat case. -/

set_option linter.privateModule false

namespace CslibFrontierTests.TwoSitePrice

open Cslib Cslib.PartyTensor

private def location : Bool → ℝ
  | false => 0
  | true => 3

local instance : MetricSpace Bool := MetricSpace.induced location (by
  intro a b h
  cases a <;> cases b <;> simp_all [location]) inferInstance

private noncomputable abbrev prices := PricedSpace.twoSite ℚ finTwoEquiv.symm

-- Distinct row and column sizes check the coefficient convention outside its defining module.
private def rectangular : PartyTensor ℚ (Fin 2) where
  Index i := Fin (i.val + 2)
  entry x := 10 * (x 0).val + (x 1).val

example : rectangular.toMatrix (1 : Fin 2) (2 : Fin 3) = 12 := by
  change 10 * (1 : ℚ) + 2 = 12
  norm_num

-- Two scalar blocks have rank two across the cut 01|2. Placing all three legs on the
-- same side gives a matrix with only one column.
example :
    let F := SpectralPoint.matrixRank ℚ
    let t := (1 : PartyTensor ℚ (Fin 3)).directSum 1
    F.pull (![0, 0, 1] : Fin 3 → Fin 2) t = 2 ∧ F.pull (fun _ : Fin 3 => 0) t = 1 := by
  let F := SpectralPoint.matrixRank ℚ
  let cut : Fin 3 → Fin 2 := ![0, 0, 1]
  have hadd := (SpectralPoint.matrixRank_pull_isAdditive_iff (K := ℚ) cut).mpr (by decide)
  constructor
  · calc (F.pull cut) ((1 : PartyTensor ℚ (Fin 3)).directSum 1) = F.pull cut 1 + F.pull cut 1 :=
           hadd 1 1
         _ = 2 := by rw [(F.pull cut).map_one]; norm_num
  · refine le_antisymm (F.toUpperFunctional.push_const_le 0 _)
      ((F.pull (fun _ : Fin 3 => 0)).toUpperFunctional.one_le (y := fun _ => Sum.inl ()) ?_)
    rw [directSum_entry_inl]
    exact one_ne_zero

-- A four-valued label carries two bits across distance three.
example : prices.priceBits id (wire ℚ 4 false true) = (6 : ℝ) := by
  rw [(PricedSpace.twoSite_hasExactWirePrices (K := ℚ) finTwoEquiv.symm).priceBits_wire
    id false true (by decide : 0 < 4)]
  change (↑(dist (0 : ℝ) 3 * Real.logb 2 4) : WithBot ℝ) = _
  have hlog : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  norm_num [Real.dist_eq, hlog]

-- The same four labels carry zero bits if the two legs are at the same site.
example : prices.priceBits (fun _ : Bool => false) (wire ℚ 4 false true) = 0 := by
  simpa using (PricedSpace.twoSite_hasExactWirePrices (K := ℚ) finTwoEquiv.symm).priceBits_wire
    (fun _ : Bool => false) false true (by decide : 0 < 4)

-- An empty row index has no nonzero coefficient even when both sites are occupied.
example : prices.priceBits finTwoEquiv (PartyTensor.unit ℚ (Fin 2) 0) = ⊥ := by
  apply (PricedSpace.priceBits_eq_bot_iff ..).mpr
  intro x
  exact (x 0).elim0

-- Any family of exactly calibrated Euclidean spaces supplies the native flat-case hypothesis.
example {K : Type} [Field K] (P : ∀ n, PricedSpace K (EuclideanSpace ℝ (Fin n)))
    (h : ∀ n, (P n).HasExactWirePrices) : Circuits.Arithmetic.Separation.TwoCases.FlatCase K :=
  fun n _ _ E => (h n).isPrice_dist.comp E

end CslibFrontierTests.TwoSitePrice
