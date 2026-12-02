/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.Listing
import Mathlib.Tactic.NormNum

/-!
# Ranks from a compressed row list

Two distinct real positions can have equal values. A shorter list still supplies a rank
above its length by using the stored default.
-/

set_option linter.privateModule false

open Cslib.RowCompression Finset

private def listed : Finset ℕ := {0, 1}

private noncomputable def tiedRow (y : ℕ) : Fin 2 → ℝ :=
  if y ∈ listed then defaultEntry 5 else defaultEntry 1

-- The two equal values both count, and the next rank is the positive default.
example :
    firstRank ({0, 1, 2} : Finset ℕ) 2 1 tiedRow = 5 ∧
      firstRank ({0, 1, 2} : Finset ℕ) 3 1 tiedRow = 1 := by
  classical
  have hl : Lists ({0, 1, 2} : Finset ℕ) 1 tiedRow listed id := by
    refine ⟨fun _ _ _ _ h => h, ?_, ?_⟩
    · intro c hc
      simp only [listed, mem_insert, mem_singleton] at hc ⊢
      tauto
    · intro y hy
      have h : y ∉ listed := fun hm => hy y hm rfl
      simp [tiedRow, h]
  have hv c (hc : c ∈ listed) : tiedRow c 0 = 5 := by
    simp [tiedRow, hc, defaultEntry]
  have hcard : #listed = 2 := by decide
  rw [hl.firstRank_eq (K := 2) (by norm_num) (by decide),
    hl.firstRank_eq (K := 3) (by norm_num) (by decide)]
  have h₂ : kthLargest 2 listed (fun c => tiedRow c 0) = 5 := by
    refine le_antisymm (kthLargest_le (by norm_num) fun c hc => (hv c hc).le) ?_
    apply (le_kthLargest_iff (by decide) (by norm_num)).mpr
    have hf : (listed.filter fun c => (5 : ℝ) ≤ tiedRow c 0) = listed :=
      filter_eq_self.mpr fun c hc => (hv c hc).ge
    rw [hf, hcard]
  have h₃ : kthLargest 3 listed (fun c => tiedRow c 0) ≤ 1 := by
    by_contra! h
    have hcount := (lt_kthLargest_iff (by decide) (by norm_num : (0 : ℝ) ≤ 1)).mp h
    have hle := hcount.trans (card_filter_le _ _)
    rw [hcard] at hle
    omega
  simpa only [id_eq, h₂, max_eq_left h₃] using
    (show max (1 : ℝ) 5 = 5 ∧ (1 : ℝ) = 1 by norm_num)
