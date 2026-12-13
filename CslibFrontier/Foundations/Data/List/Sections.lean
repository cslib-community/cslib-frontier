/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/List/Sections.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.List.Sections

/-!
# Sections of repeated lists

## Main results

* `Cslib.ForMathlib.List.mem_sections_replicate`: the sections of `k` copies of `l` are the lists
  of length `k` with entries in `l`.
-/

public section

namespace Cslib.ForMathlib.List

/-- Sections of `k` copies of `l` are the lists of length `k` with entries in `l`. -/
theorem mem_sections_replicate {α : Type*} {l : List α} {k : ℕ} {f : List α} :
    f ∈ (List.replicate k l).sections ↔ f.length = k ∧ ∀ a ∈ f, a ∈ l := by
  rw [List.mem_sections]
  induction f generalizing k with
  | nil => cases k <;> simp
  | cons a f ih => cases k <;> simp [List.replicate_succ, ih, and_left_comm]

end Cslib.ForMathlib.List
