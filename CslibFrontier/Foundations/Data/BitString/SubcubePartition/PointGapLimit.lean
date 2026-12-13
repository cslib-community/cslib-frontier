/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.PointGap
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-!
# Limsup of the normalized full-clause gap

Bounding the gap by the floor of the logarithm gives a ratio at most one.
The witnesses for the integer lower bound use the ceiling of the logarithm,
so they retain the same lower bound after division by the real logarithm.
-/

namespace Cslib.BitString.SubcubePartition

open Filter

private theorem eventually_pointGap_div_le :
    ∀ᶠ k : ℕ in atTop, (pointGap k : ℝ) / Real.logb 2 k ≤ 1 := by
  filter_upwards [eventually_gt_atTop 1] with k hk
  have hpos : 0 < Real.logb 2 k :=
    Real.logb_pos (by norm_num) (by exact_mod_cast hk)
  rw [div_le_iff₀ hpos, one_mul]
  have hgap : (pointGap k : ℝ) ≤ (Nat.log 2 k : ℝ) := by
    exact_mod_cast pointGap_le_log (by omega : 0 < k)
  apply hgap.trans
  rw [← Real.natFloor_logb_natCast, Nat.cast_ofNat]
  exact Nat.floor_le hpos.le

/-- The gap between the full-clause maxima for minimal covers and for partitions,
divided by the base-two logarithm of the deficiency, has limit superior one. -/
public theorem limsup_pointGap_div_logb :
    limsup (fun k : ℕ => (pointGap k : ℝ) / Real.logb 2 k) atTop = 1 := by
  rw [limsup_eq]
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ⟨1, eventually_pointGap_div_le⟩
  · intro a ha
    by_contra! h
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    obtain ⟨K, hK⟩ := eventually_atTop.mp ha
    obtain ⟨k, hk, hk2, hgap, _⟩ := pointGap_logarithmic (q + 1) K (by omega)
    have hpos : 0 < Real.logb 2 k :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < k by omega))
    have hc : Real.logb 2 k ≤ (Nat.clog 2 k : ℝ) := by
      rw [← Real.natCeil_logb_natCast, Nat.cast_ofNat]
      exact Nat.le_ceil _
    have hg : (q : ℝ) * Nat.clog 2 k ≤ (q + 1 : ℝ) * pointGap k := by
      rw [Nat.add_sub_cancel] at hgap
      exact_mod_cast hgap
    have hl : (q : ℝ) / (q + 1) ≤ (pointGap k : ℝ) / Real.logb 2 k := by
      rw [div_le_div_iff₀ (by positivity) hpos, mul_comm (pointGap k : ℝ)]
      exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans hg
    have hu : a < (q : ℝ) / (q + 1) := by
      rw [div_lt_iff₀ (by positivity)] at hq
      rw [lt_div_iff₀ (by positivity)]
      linarith
    exact hu.not_ge (hl.trans (hK k hk))
  · exact fun b hb => ⟨1, eventually_pointGap_div_le, hb⟩

end Cslib.BitString.SubcubePartition
