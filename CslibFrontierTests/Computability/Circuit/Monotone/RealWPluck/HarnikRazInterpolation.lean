/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazInterpolation
import Mathlib.Tactic.NormNum

/-!
# Tests for `RealWPluck.HarnikRazInterpolation`

Concrete positive and negative boundary checks for `IsValid`, `isValid_subset`, `isValid_hrGraph`,
`subset_hrGraph_iff`, and `hrPolyProb_subset_hrGraph`.
-/

public section

namespace CslibFrontierTests.RealWPluckHarnikRazInterpolation

open Cslib.Circuits.Monotone.RealWPluck

/-- Boundary witness for `IsValid`: distinct columns are valid, whereas two entries in the same
column with distinct row values fail `IsValid`. -/
example :
    IsValid ({((0 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))} :
        Finset (Fin 2 × Fin 2)) ∧
      ¬ IsValid ({((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))} :
        Finset (Fin 2 × Fin 2)) := by
  constructor
  · intro a ha b hb hfst
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · rw [Finset.mem_singleton.mp hb'] at hfst
        exact absurd hfst (by decide)
    · rw [Finset.mem_singleton.mp ha'] at hfst ⊢
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact absurd hfst (by decide)
      · rw [Finset.mem_singleton.mp hb']
  · intro h
    have h01 := h (0, 0) (by simp) (0, 1) (by simp) rfl
    exact absurd h01 (by decide)

/-- Concrete `2`-wise independence witness via `hrPolyProb_subset_hrGraph` at `k = 2, ℓ = 1`
(`hrCol 2 1 = 24 ≤ 4096 = hrQ 2 1`, `hrD 2 1 = 2`). -/
example :
    let T : Finset (Fin (hrCol 2 1) × Fin (hrQ 2 1)) :=
      {(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩)}
    hrPolyProb 2 1 (fun P => T ⊆ hrGraph 2 1 P) = ((4096 : ℝ) ^ 2)⁻¹ := by
  intro T
  have hvalid : IsValid T := by
    intro a ha b hb hfst
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · rw [Finset.mem_singleton.mp hb'] at hfst
        exact absurd (congrArg Fin.val hfst) (by decide)
    · rw [Finset.mem_singleton.mp ha'] at hfst ⊢
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact absurd (congrArg Fin.val hfst) (by decide)
      · rw [Finset.mem_singleton.mp hb']
  have hcard : T.card = 2 := by
    rw [Finset.card_pair]
    intro h
    have := congrArg (fun p : Fin (hrCol 2 1) × Fin (hrQ 2 1) => p.1.val) h
    exact absurd this (by decide)
  have hprob := hrPolyProb_subset_hrGraph (k := 2) (ℓ := 1) (by decide) T hvalid
    (by rw [hcard]; decide)
  rw [hprob, hcard]
  have hq : hrQ 2 1 = 4096 := by decide
  rw [hq]
  norm_num

end CslibFrontierTests.RealWPluckHarnikRazInterpolation
