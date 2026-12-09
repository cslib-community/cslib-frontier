/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module

import CslibFrontier.Foundations.Geometry.Flatness
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Checked ordinary-import example for Khinchin's flatness theorem -/

set_option linter.privateModule false

open Cslib.Geometry

example :
    let K : Set (Fin 1 → ℝ) := Set.univ.pi fun _ => Set.Icc (1 / 4 : ℝ) (3 / 4)
    K.Nonempty ∧
      ∃ w : Fin 1 → ℤ, w ≠ 0 ∧
        ∀ x ∈ K, ∀ y ∈ K,
          (fun i => (w i : ℝ)) ⬝ᵥ x - (fun i => (w i : ℝ)) ⬝ᵥ y ≤ 4 := by
  intro K
  have hne : K.Nonempty :=
    ⟨fun _ => (1 / 2 : ℝ), fun _ _ => ⟨by norm_num, by norm_num⟩⟩
  have hcpt : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hconv : Convex ℝ K := convex_pi fun _ _ => convex_Icc (1 / 4 : ℝ) (3 / 4)
  have hfree : K ∩ intLattice 1 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxK hxZ
    obtain ⟨k, hk⟩ := hxZ 0
    have hmem : (k : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := hk ▸ hxK 0 (Set.mem_univ 0)
    have h0 : (0 : ℤ) < k := by exact_mod_cast (by linarith [hmem.1] : (0 : ℝ) < (k : ℝ))
    have h1 : k < (1 : ℤ) := by exact_mod_cast (by linarith [hmem.2] : (k : ℝ) < (1 : ℝ))
    omega
  refine ⟨hne, ?_⟩
  simpa [flatnessConst] using khinchin_flatness (by decide : 1 ≤ 1) hcpt hconv hfree
