/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.ConcentrationW2
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for sharp width-2 strong concentration

Concrete checks for `rank_two_iff_det_ne_zero`, `rank_one_iff_two_by_two`,
`smul_eq_outer_of_det_zero`, `genericRank_two_iff_det_ne_zero`,
`strong_four_concentration_of_preservesAllPaddedRanks`, `strong_two_concentration_prefix_w2`, and
`strong_two_concentration_suffix_w2` over `ZMod 2`.
-/

public section

namespace CslibFrontierTests.SumROABPPit.ConcentrationW2

open Cslib.Circuits.Arithmetic.SumROABPPit MvPolynomial

example : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).rank = 2 :=
  (rank_two_iff_det_ne_zero _).mpr (by simp)

example : (Matrix.of ![![(1 : ZMod 2), 1], ![1, 1]]).rank = 1 :=
  (rank_one_iff_two_by_two _).mpr
    ⟨by intro h; have := congrFun (congrFun h 0) 0; simp at this,
      by simp [Matrix.det_fin_two]⟩

example :
    (1 : ZMod 2) • Matrix.of ![![(1 : ZMod 2), 1], ![1, 1]] =
      Matrix.of fun i j =>
        (Matrix.of ![![(1 : ZMod 2), 1], ![1, 1]]) i 0 *
          (Matrix.of ![![(1 : ZMod 2), 1], ![1, 1]]) 0 j :=
  smul_eq_outer_of_det_zero (Matrix.of ![![(1 : ZMod 2), 1], ![1, 1]])
    (by simp [Matrix.det_fin_two]) 0 0

example : genericRank (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) (ZMod 2))) = 2 :=
  (genericRank_two_iff_det_ne_zero _).mpr (by simp)

/-- Concrete 1-variable width-2 constant-layer ROABP over `ZMod 2`. -/
noncomputable def unitROABP : UnknownOrderROABP (ZMod 2) 1 0 2 where
  order := Equiv.refl _
  leftVec := ![1, 0]
  rightVec := ![1, 0]
  layer _ := 1
  layer_natDegree_le _ i j := by fin_cases i <;> fin_cases j <;> simp

private noncomputable def unitPaddedMat (t : Fin 3) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  if t.val = 0 then Matrix.of fun i j => if i = 0 then unitROABP.leftVec j else 0
  else if t.val = 1 then 1
  else Matrix.of fun i j => if j = 0 then unitROABP.rightVec i else 0

private theorem unitROABP_preserves : PreservesAllPaddedRanks unitROABP (0 : Fin 1 → ZMod 2) := by
  intro p q _ _
  have hlayer : ∀ t : Fin 3, unitROABP.paddedLayer t = (unitPaddedMat t).map C := fun t => by
    fin_cases t <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [UnknownOrderROABP.paddedLayer, UnknownOrderROABP.leftBoundaryMat,
        UnknownOrderROABP.rightBoundaryMat, unitROABP, unitPaddedMat]
  let l := ((List.finRange 3).filter fun t => decide (p ≤ t.val ∧ t.val < q + 1)).map unitPaddedMat
  have hprod : unitROABP.paddedIntervalProd p q = l.prod.map C := by
    rw [UnknownOrderROABP.paddedIntervalProd]
    have hmap : ((List.finRange 3).filter fun t => decide (p ≤ t.val ∧ t.val < q + 1)).map
        unitROABP.paddedLayer = l.map (RingHom.mapMatrix (C : ZMod 2 →+* _)) := by
      simp only [l, List.map_map]
      exact List.map_congr_left fun t _ => hlayer t
    rw [hmap, ← map_list_prod]
    rfl
  rw [hprod]
  have hev : (l.prod.map (C : ZMod 2 → MvPolynomial (Fin 1) (ZMod 2))).map
      (MvPolynomial.aeval (0 : Fin 1 → ZMod 2)) = l.prod := by
    ext i j; simp
  rw [hev]
  have hinj : Function.Injective (C : ZMod 2 → MvPolynomial (Fin 1) (ZMod 2)) :=
    MvPolynomial.C_injective (Fin 1) (ZMod 2)
  have hzero : l.prod.map (C : ZMod 2 → MvPolynomial (Fin 1) (ZMod 2)) = 0 ↔ l.prod = 0 :=
    ⟨fun h => Matrix.ext fun i j => hinj (by
      rw [Matrix.zero_apply, map_zero]; exact congrFun (congrFun h i) j),
     fun h => by rw [h]; ext i j; simp⟩
  have hdet : (l.prod.map (C : ZMod 2 → MvPolynomial (Fin 1) (ZMod 2))).det = 0 ↔
      l.prod.det = 0 := by
    have hdm : (l.prod.map (C : ZMod 2 →+* MvPolynomial (Fin 1) (ZMod 2))).det =
        C l.prod.det :=
      (RingHom.map_det (C : ZMod 2 →+* MvPolynomial (Fin 1) (ZMod 2)) l.prod).symm
    change (l.prod.map (C : ZMod 2 →+* MvPolynomial (Fin 1) (ZMod 2))).det = 0 ↔ l.prod.det = 0
    rw [hdm]
    exact ⟨fun h => hinj (by rwa [map_zero]), fun h => by rw [h, map_zero]⟩
  by_cases hz : l.prod = 0
  · rw [(rank_eq_zero_iff_eq_zero _).mpr hz,
      (genericRank_eq_zero_iff _).mpr (hzero.mpr hz)]
  · by_cases hd : l.prod.det = 0
    · rw [(rank_one_iff_two_by_two _).mpr ⟨hz, hd⟩,
        (genericRank_one_iff_two_by_two _).mpr ⟨mt hzero.mp hz, hdet.mpr hd⟩]
    · rw [(rank_two_iff_det_ne_zero _).mpr hd,
        (genericRank_two_iff_det_ne_zero _).mpr (mt hdet.mp hd)]

example : IsStronglyConcentratedMat 4 (shiftedFrozenInterval unitROABP 0 ∅ 0 1) :=
  strong_four_concentration_of_preservesAllPaddedRanks unitROABP 0 ∅
    (Nat.zero_le 1) le_rfl unitROABP_preserves

example : IsStronglyConcentratedVec 2 (shiftedFrozenPrefix unitROABP 0 ∅ 1) :=
  strong_two_concentration_prefix_w2 unitROABP 0 ∅ le_rfl unitROABP_preserves

example : IsStronglyConcentratedVec 2 (shiftedFrozenSuffix unitROABP 0 ∅ 0) :=
  strong_two_concentration_suffix_w2 unitROABP 0 ∅ (Nat.zero_le 1) unitROABP_preserves

end CslibFrontierTests.SumROABPPit.ConcentrationW2
