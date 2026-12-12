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

Rounding the logarithm up changes the normalized upper bound by at most the
reciprocal of the logarithm. The witnesses for the integer lower bound also
give the lower bound after dividing by the real logarithm.
-/

namespace Cslib.BitString.SubcubePartition

open Filter
open scoped Topology

private theorem eventually_pointGap_div_le {a : ℝ} (ha : 1 < a) :
    ∀ᶠ k : ℕ in atTop, (pointGap k : ℝ) / Real.logb 2 k ≤ a := by
  have hlog : Tendsto (fun k : ℕ => Real.logb 2 k) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun k : ℕ => 1 + (Real.logb 2 k)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.comp hlog).const_add (1 : ℝ)
  filter_upwards [eventually_gt_atTop 0, hlog.eventually (eventually_gt_atTop 0),
    hs.eventually (gt_mem_nhds ha)] with k hk hpos hle
  have hgap : (pointGap k : ℝ) ≤ (Nat.clog 2 k : ℝ) := by exact_mod_cast pointGap_le_clog hk
  have hc : (Nat.clog 2 k : ℝ) < Real.logb 2 k + 1 := by
    rw [← Real.natCeil_logb_natCast, Nat.cast_ofNat]
    exact Nat.ceil_lt_add_one hpos.le
  calc
    _ ≤ (Real.logb 2 k + 1) / Real.logb 2 k :=
      div_le_div_of_nonneg_right (hgap.trans hc.le) hpos.le
    _ = 1 + (Real.logb 2 k)⁻¹ := by rw [add_div, div_self hpos.ne', one_div]
    _ ≤ a := hle.le

/-- The gap between the full-clause maxima for minimal covers and for partitions,
divided by the base-two logarithm of the deficiency, has limit superior one. -/
public theorem limsup_pointGap_div_logb :
    limsup (fun k : ℕ => (pointGap k : ℝ) / Real.logb 2 k) atTop = 1 := by
  rw [limsup_eq]
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ⟨2, eventually_pointGap_div_le (by norm_num)⟩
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
  · intro b hb
    obtain ⟨a, ha, hab⟩ := exists_between hb
    exact ⟨a, eventually_pointGap_div_le ha, hab⟩

end Cslib.BitString.SubcubePartition
