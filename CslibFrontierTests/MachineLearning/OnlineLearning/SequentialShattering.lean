/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.MachineLearning.OnlineLearning.SequentialShattering

/-! # Tests for sequential shattering and sequential Sauer–Shelah covering -/

namespace CslibFrontierTests.MachineLearning.OnlineLearning.SequentialShattering

open Cslib.MachineLearning.OnlineLearning

/-- A two-function `Fin 3`-valued class on `Bool` separated by a tight `1`-unit gap at `false`
(`0` vs `1`) and constant (`2`) at `true`: it sequentially `1`-shatters a depth-`1` tree at the
exact midpoint `1 / 2`, cannot `1`-shatter any depth-`2` tree, so its `seqFatDim` at scale `1`
is exactly `1`, and `exists_seqTree_cover_of_seqFatDim_le` applies directly with `K = 2, d = 1`. -/
def unitGapClass : Set (Bool → Fin 3) :=
  {fun b => if b then 2 else 0, fun b => if b then 2 else 1}

theorem seqFatShatters_unitGapClass_depth_one :
    SeqFatShatters (finClassToReal unitGapClass) 1 (.branch false .nil .nil) := by
  refine ⟨.branch (1 / 2) .nil .nil, fun ε => ?_⟩
  cases h0 : ε 0
  · exact ⟨_, ⟨fun b => if b then 2 else 0, Or.inl rfl, rfl⟩,
      Fin.cases (by simp [h0]) fun j => j.elim0⟩
  · exact ⟨_, ⟨fun b => if b then 2 else 1, Or.inr rfl, rfl⟩,
      Fin.cases (by simp [h0]; norm_num) fun j => j.elim0⟩

theorem seqFatDim_unitGapClass_one :
    seqFatDim (finClassToReal unitGapClass) 1 = 1 := by
  apply le_antisymm
  · refine seqFatDim_le_iff.mpr fun d x hx => ?_
    rcases d with _ | _ | d
    · exact bot_le
    · exact le_rfl
    · cases x with
      | branch r l rt =>
        obtain ⟨s₀, hl, hrt⟩ := seqFatShatters_branch_iff.mp hx
        cases r
        · cases l with
          | branch r' l' rt' =>
            obtain ⟨s₁, ⟨_, hl'⟩, ⟨_, hrt'⟩⟩ := seqFatShatters_branch_iff.mp hl
            obtain ⟨_, ⟨⟨⟨h₁, hh₁, rfl⟩, h₁0⟩, h₁1⟩, -⟩ := hl' fun _ => false
            obtain ⟨_, ⟨⟨⟨h₂, hh₂, rfl⟩, h₂0⟩, h₂1⟩, -⟩ := hrt' fun _ => false
            obtain ⟨_, hrt0⟩ := hrt
            obtain ⟨_, ⟨⟨h₃, hh₃, rfl⟩, h₃0⟩, -⟩ := hrt0 fun _ => false
            have h₃_le : ((h₃ false : ℕ) : ℝ) ≤ 1 := by
              rcases hh₃ with rfl | rfl <;> simp
            have hh₁_eq : h₁ = fun b => if b then 2 else 0 := by
              rcases hh₁ with rfl | rfl; · rfl
              exfalso; simp at h₁0; linarith
            have hh₂_eq : h₂ = fun b => if b then 2 else 0 := by
              rcases hh₂ with rfl | rfl; · rfl
              exfalso; simp at h₂0; linarith
            subst hh₁_eq; subst hh₂_eq
            linarith
        · obtain ⟨_, hl0⟩ := hl
          obtain ⟨_, hrt0⟩ := hrt
          obtain ⟨_, ⟨⟨h₁, hh₁, rfl⟩, h₁0⟩, -⟩ := hl0 fun _ => false
          obtain ⟨_, ⟨⟨h₂, hh₂, rfl⟩, h₂0⟩, -⟩ := hrt0 fun _ => false
          have hv₁ : ((h₁ true : ℕ) : ℝ) = 2 := by rcases hh₁ with rfl | rfl <;> simp
          have hv₂ : ((h₂ true : ℕ) : ℝ) = 2 := by rcases hh₂ with rfl | rfl <;> simp
          linarith
  · exact seqFatShatters_unitGapClass_depth_one.le_seqFatDim

/-- Exercising `exists_seqTree_cover_of_seqFatDim_le` at the tight `1`-unit gap (`K = 2, d = 1`)
on an arbitrary depth-`3` tree yields a cover of size at most `1 + 3 * 2 = 7` (strictly below the
trivial `3 ^ 3 = 27` label trees). -/
example (x : SeqTree Bool 3) :
    ∃ V : Finset (SeqTree (Fin 3) 3),
      V.card ≤ 7 ∧
      ∀ h ∈ unitGapClass, ∀ ε : Fin 3 → Bool, ∃ v ∈ V, ∀ i : Fin 3,
        v.evalPath ε i = h (x.evalPath ε i) := by
  obtain ⟨V, hV, hcov⟩ :=
    exists_seqTree_cover_of_seqFatDim_le (d := 1) seqFatDim_unitGapClass_one.le x
  exact ⟨V, hV.trans (by decide), hcov⟩

/-- At the `1`-unit gap, increasing the scale to `γ = 2` kills depth-`1` shattering completely. -/
example : seqFatDim (finClassToReal unitGapClass) 2 = 0 := by
  refine le_antisymm (seqFatDim_le_iff.mpr fun d x hx => ?_) bot_le
  rcases d with _ | d
  · exact bot_le
  · cases x with
    | branch r l rt =>
      obtain ⟨s₀, ⟨_, hl⟩, ⟨_, hrt⟩⟩ := seqFatShatters_branch_iff.mp hx
      obtain ⟨_, ⟨⟨h₁, hh₁, rfl⟩, h₁0⟩, -⟩ := hl fun _ => false
      obtain ⟨_, ⟨⟨h₂, hh₂, rfl⟩, h₂0⟩, -⟩ := hrt fun _ => false
      cases r <;> rcases hh₁ with rfl | rfl <;> rcases hh₂ with rfl | rfl <;>
        simp at h₁0 h₂0 <;> linarith

/-- Distinct adaptively realized Boolean paths on a shattered depth-`2` tree require at least `4`
trees in any sequential cover, matching `seqCoverSum 1 2 2 = (1 + 1) ^ 2 = 4`. -/
example (V : Finset (SeqTree Bool 2))
    (hcov : ∀ ε : Fin 2 → Bool, ∃ v ∈ V, ∀ i : Fin 2, v.evalPath ε i = ε i) :
    4 ≤ V.card := by
  have h := card_le_of_seqTree_cover (P := Finset.univ) (label := id)
    (fun ε _ => hcov ε) (fun _ _ _ _ i₀ _ hne => ⟨i₀, le_rfl, hne⟩)
  simpa using h

end CslibFrontierTests.MachineLearning.OnlineLearning.SequentialShattering
