/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

import CslibFrontier.Foundations.Geometry.ComplementLogarithm
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.Basic

/-! The logarithm criterion distinguishes the inside and outside of the unit circle. -/

open Metric Set

private theorem not_joinedIn_unitCircle_compl :
    ¬ JoinedIn (sphere (0 : ℂ) 1)ᶜ 0 2 := by
  intro hjoin
  let p := hjoin.somePath
  have hnorm : Continuous (fun t : ℝ => ‖p.extend t‖) := p.continuous_extend.norm
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hnorm.continuousOn
    (show (1 : ℝ) ∈ Icc ‖p.extend 0‖ ‖p.extend 1‖ by norm_num)
  have hmem := hjoin.somePath_mem ⟨t, ht⟩
  apply hmem
  exact mem_sphere_zero_iff_norm.mpr (by simpa only [p.extend_apply ht] using he)

example : ¬∃ g : C(↥(sphere (0 : ℂ) 1), ℂ),
    ∀ z, Complex.exp (g z) = (z : ℂ) / ((z : ℂ) - 2) := by
  have ha : (0 : ℂ) ∉ sphere (0 : ℂ) 1 := by simp
  have hb : (2 : ℂ) ∉ sphere (0 : ℂ) 1 := by norm_num [mem_sphere, dist_zero_right]
  intro hg
  exact not_joinedIn_unitCircle_compl
    ((Cslib.joinedIn_compl_iff_exists_log_ratio (isCompact_sphere (0 : ℂ) 1) ha hb).mpr
      (by simpa only [sub_zero] using hg))

-- Translating the unit circle by less than its radius preserves this separation,
-- including when paths are confined to a ball containing both circles.
example (c : ℂ) (hc : ‖c‖ < 1) :
    let B := (fun z : ℂ => z + c) '' sphere (0 : ℂ) 1
    (¬ JoinedIn Bᶜ 0 2) ∧ ¬ JoinedIn (ball (0 : ℂ) 4 \ B) 0 2 := by
  dsimp only
  let A := sphere (0 : ℂ) 1
  let E := (Homeomorph.addRight c).isEmbedding.homeomorphImage A
  let F : C(unitInterval × ↥A, ℂ) :=
    ⟨fun p => (p.2 : ℂ) + (p.1 : ℝ) • c, by fun_prop⟩
  have hshift (t : unitInterval) : ‖(t : ℝ) • c‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg c) t.property.2).trans_lt hc
  have ha (p : unitInterval × ↥A) : F p ≠ 0 := by
    intro h
    have hz : ‖(p.2 : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.property
    have he : (p.2 : ℂ) = -((p.1 : ℝ) • c) := eq_neg_of_add_eq_zero_left h
    rw [he, norm_neg] at hz
    exact (hshift p.1).ne hz
  have hF (p : unitInterval × ↥A) : ‖F p‖ < 2 := by
    have hz : ‖(p.2 : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.property
    have hlt := (norm_add_le (p.2 : ℂ) ((p.1 : ℝ) • c)).trans_lt
      (add_lt_add_of_le_of_lt hz.le (hshift p.1))
    exact hlt.trans_le (by norm_num)
  have hb (p : unitInterval × ↥A) : F p ≠ 2 := by
    intro h
    have hlt := hF p
    rw [h] at hlt
    norm_num at hlt
  have h0 (z : ↥A) : F (0, z) = z := by change (z : ℂ) + (0 : ℝ) • c = z; simp
  have h1 (z : ↥A) : F (1, z) = (E z).val := by
    change (z : ℂ) + (1 : ℝ) • c = (z : ℂ) + c
    rw [one_smul]
  refine ⟨fun h => not_joinedIn_unitCircle_compl
    ((Cslib.joinedIn_compl_iff_of_homotopy_homeomorph
      (isCompact_sphere (0 : ℂ) 1) E F h0 h1 ha hb).mpr h), ?_⟩
  have hfixed (t : unitInterval) (z : ↥A) :
      F (t, z) = z ∨ z.val ∉ sphere (0 : ℂ) 4 ∧ F (t, z) ∉ sphere (0 : ℂ) 4 := by
    refine Or.inr ⟨fun hz => ?_, fun hz => ?_⟩
    · have h₁ := mem_sphere_zero_iff_norm.mp z.property
      have h₄ := mem_sphere_zero_iff_norm.mp hz
      linarith
    · have h₄ := mem_sphere_zero_iff_norm.mp hz
      linarith [hF (t, z)]
  have hbounded := Cslib.joinedIn_ball_sdiff_iff_of_homotopy_homeomorph
    (isCompact_sphere (0 : ℂ) 1) E F h0 h1 hfixed
    (show (0 : ℂ) ∈ ball 0 4 by norm_num [mem_ball])
    (show (2 : ℂ) ∈ ball 0 4 by norm_num [mem_ball, dist_zero_right]) ha hb
  exact fun h => not_joinedIn_unitCircle_compl ((hbounded.mpr h).mono fun _ hz => hz.2)
