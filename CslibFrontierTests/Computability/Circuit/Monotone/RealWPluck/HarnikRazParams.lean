/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazParams
import Mathlib.Tactic.NormNum

/-!
# Tests for `RealWPluck.HarnikRazParams`

Concrete checks for `prop_hr_parameters_sound`, `hrEll_spec`, `mem_padToN_iff_lt`,
`not_mem_padToN_of_ge`, `padToN_subset_iff`, and `padToN_nonempty`.
-/

public section

namespace CslibFrontierTests.RealWPluckHarnikRazParams

open Cslib.Circuits.Monotone.RealWPluck Cslib.Combinatorics.BernoulliSubset

/-- Concrete consequence of `prop_hr_parameters_sound` and `hrEll_spec` at `k = 2, ℓ = 10`:
the NO-input hitting probability is at most `2⁻²⁰`, two-step growth satisfies
`hrN 2 12 < 16 * hrN 2 10`, and the interior point `hrN 2 10 + 1` still maps to `hrEll = 10`. -/
example :
    bernProb Finset.univ ((1 : ℝ) / 4)
        (fun Y : Finset (Fin (hrCol 2 10) × Fin (hrQ 2 10)) =>
          ∃ P : Fin (hrD 2 10) → Fin (hrQ 2 10), hrGraph 2 10 P ⊆ Y) ≤
        (2 : ℝ) ^ (-(20 : ℤ)) ∧
      hrN 2 12 < 16 * hrN 2 10 ∧
      hrEll 2 (hrN 2 10 + 1) = 10 := by
  obtain ⟨_, _, hp2a, hp2b, _, h4_10⟩ :=
    prop_hr_parameters_sound (k := 2) (ℓ := 10) (by decide) (le_refl _)
  obtain ⟨_, h4_11⟩ := hrN_step_bounds (k := 2) (ℓ := 11) (by decide) (by decide)
  change hrN 2 11 < 4 * hrN 2 10 at h4_10
  change hrN 2 12 < 4 * hrN 2 11 at h4_11
  refine ⟨le_trans hp2a hp2b, by omega, ?_⟩
  have hspec := hrEll_spec (k := 2) (N := hrN 2 10 + 1) (by decide) (Nat.le_succ _)
  have h10_le : 10 ≤ hrEll 2 (hrN 2 10 + 1) := hspec.left
  have hstep_gap : hrN 2 10 + 1 < hrN 2 11 := by
    have hb10 : hrBits 2 10 = 16 := by decide
    have hb11 : hrBits 2 11 = 16 := by decide
    unfold hrN hrCol hrQ
    rw [hb10, hb11]
    norm_num
  by_contra hne
  have h11 : 11 ≤ hrEll 2 (hrN 2 10 + 1) := by omega
  have hmono := hrN_mono_from (k := 2) (by decide) (by decide) h11
  omega

/-- `padToN` membership, dummy-coordinate exclusion, subset reflection, and nonemptiness
on `Fin 2 × Fin 3` embedded into `Fin 8`. -/
example :
    (⟨1, by decide⟩ : Fin 8) ∈ padToN (m := 2) (q := 3) 8 {(0, 1)} ∧
      (⟨6, by decide⟩ : Fin 8) ∉ padToN (m := 2) (q := 3) 8 {(0, 1)} ∧
      (padToN (m := 2) (q := 3) 8 {(0, 1)} ⊆ padToN (m := 2) (q := 3) 8 {(0, 1), (1, 2)} ↔
        ({(0, 1)} : Finset (Fin 2 × Fin 3)) ⊆ {(0, 1), (1, 2)}) ∧
      (padToN (m := 2) (q := 3) 8 {(0, 1)}).Nonempty := by
  refine ⟨?_, not_mem_padToN_of_ge _ ⟨6, by decide⟩ (by decide),
    padToN_subset_iff (by decide) (by decide) _ _,
    padToN_nonempty (by decide) ⟨(0, 1), by simp⟩⟩
  rw [mem_padToN_iff_lt (by decide) _ ⟨1, by decide⟩ (by decide)]
  simp

end CslibFrontierTests.RealWPluckHarnikRazParams
