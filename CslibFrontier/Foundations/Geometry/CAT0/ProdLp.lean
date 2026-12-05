/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Binary Euclidean products of CAT(0) spaces

The squared distance in the binary Euclidean product is the sum of the coordinate
squared distances, so the coordinate midpoints satisfy the midpoint inequality. The product
is complete when both factors are complete.

## Main results

* `WithLp.prod_dist_sq_eq_add`: squared distances in the binary Euclidean product add.
* `Cslib.CompleteCAT0Space.prodLp`: the binary Euclidean product of two complete CAT(0)
  spaces is complete CAT(0).
-/

public section

/-- Squared distances add in the binary Euclidean product. -/
theorem WithLp.prod_dist_sq_eq_add {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (a b : WithLp 2 (Y × Z)) :
    dist a b ^ 2 = dist a.fst b.fst ^ 2 + dist a.snd b.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_add (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

namespace Cslib

/-- The binary Euclidean product of two complete CAT(0) spaces is complete CAT(0). -/
instance CompleteCAT0Space.prodLp {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]
    [CompleteCAT0Space Y] [CompleteCAT0Space Z] : CompleteCAT0Space (WithLp 2 (Y × Z)) where
  exists_mid x v := by
    refine ⟨WithLp.toLp 2 (CAT0.mid x.fst v.fst, CAT0.mid x.snd v.snd), fun z => ?_⟩
    simp only [WithLp.prod_dist_sq_eq_add, WithLp.toLp_fst, WithLp.toLp_snd]
    linarith [CAT0.dist_mid_sq_le x.fst v.fst z.fst, CAT0.dist_mid_sq_le x.snd v.snd z.snd]

end Cslib
