/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

import CslibFrontier.Foundations.Geometry.ArcStar
import CslibFrontier.Foundations.Geometry.ComplementLogarithm
import Mathlib.Analysis.Convex.PathConnected

/-! A complementary point can reach the disk boundary around a nonempty arc star. -/

open Cslib Metric Set

example : ∃ z ∈ sphere (0 : ℂ) 2,
    JoinedIn ((segment ℝ (0 : ℂ) 1)ᶜ ∩ closedBall 0 2) (-1) z := by
  let p : Path (0 : ℂ) 1 := Path.segment 0 1
  have hcontract := contractibleSpace_insert_iUnion_range_of_paths
    (ι := Unit) (fun _ => p) (fun _ => Path.segment_injective_of_ne zero_ne_one)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  have hstar : insert (0 : ℂ) (⋃ _ : Unit, range p) = segment ℝ (0 : ℂ) 1 := by
    rw [iUnion_const, show range p = segment ℝ (0 : ℂ) 1 from Path.range_segment _ _]
    exact insert_eq_of_mem (left_mem_segment ℝ _ _)
  let : ContractibleSpace ↥(segment ℝ (0 : ℂ) 1) := hstar ▸ hcontract
  have hcompact : IsCompact (segment ℝ (0 : ℂ) 1) := by
    rw [← Path.range_segment]
    exact isCompact_range p.continuous
  refine exists_joinedIn_sphere_of_local_cover hcompact.isBounded
    (isPathConnected_compl_of_compact_contractible hcompact) Subset.rfl inter_subset_left ?_ ?_
  · intro hmem
    rw [segment_eq_image_lineMap] at hmem
    obtain ⟨t, ht, he⟩ := hmem
    have hre := congrArg Complex.re he
    simp [AffineMap.lineMap_apply_module] at hre
    linarith [ht.1]
  · norm_num [dist_zero_right]
