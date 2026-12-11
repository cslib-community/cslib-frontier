/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Contiguous memory slices on `ℕ → ℕ`

Reads a contiguous slice `[mem base, …, mem (base + len - 1)]` directly from a memory
function `mem : ℕ → ℕ`, shared by `WordRAM.ListOutput` (`outputList`), `WordRAM.Oracle`,
`Quicksort.memSlice`, `ThreeSum.Frontend.readArray`, `DenseCase.touchedList`,
`Program.runFastList`, and `Turing.ListOutput` (`iterate_readRound`).

## Main definitions

* `Cslib.WordRAM.readMemSlice`: read `len` contiguous words from `mem` starting at `base`.

## Main results

* `Cslib.WordRAM.length_readMemSlice`, `Cslib.WordRAM.getElem_readMemSlice`,
  `Cslib.WordRAM.mem_readMemSlice_iff`, `Cslib.WordRAM.readMemSlice_congr`,
  `Cslib.WordRAM.readMemSlice_add`: length, indexing, membership, congruence, and contiguous split
  specifications.
-/

@[expose] public section

namespace Cslib.WordRAM

/-- Read `len` contiguous words from memory function `mem` starting at address `base`. -/
def readMemSlice (mem : ℕ → ℕ) (base len : ℕ) : List ℕ :=
  (List.range len).map fun i => mem (base + i)

@[simp]
theorem length_readMemSlice (mem : ℕ → ℕ) (base len : ℕ) :
    (readMemSlice mem base len).length = len := by
  simp [readMemSlice]

@[simp]
theorem readMemSlice_zero (mem : ℕ → ℕ) (base : ℕ) :
    readMemSlice mem base 0 = [] := rfl

@[simp]
theorem readMemSlice_one (mem : ℕ → ℕ) (base : ℕ) :
    readMemSlice mem base 1 = [mem base] := by
  simp [readMemSlice]

theorem readMemSlice_succ (mem : ℕ → ℕ) (base len : ℕ) :
    readMemSlice mem base (len + 1) = readMemSlice mem base len ++ [mem (base + len)] := by
  simp [readMemSlice, List.range_succ]

theorem getElem_readMemSlice (mem : ℕ → ℕ) (base len i : ℕ)
    (hi : i < (readMemSlice mem base len).length) :
    (readMemSlice mem base len)[i] = mem (base + i) := by
  simp [readMemSlice]

theorem mem_readMemSlice_iff {mem : ℕ → ℕ} {base len v : ℕ} :
    v ∈ readMemSlice mem base len ↔ ∃ i < len, mem (base + i) = v := by
  simp [readMemSlice]

theorem readMemSlice_congr {m₁ m₂ : ℕ → ℕ} {base len : ℕ}
    (h : ∀ i < len, m₁ (base + i) = m₂ (base + i)) :
    readMemSlice m₁ base len = readMemSlice m₂ base len :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem readMemSlice_add (mem : ℕ → ℕ) (base len₁ len₂ : ℕ) :
    readMemSlice mem base (len₁ + len₂) =
      readMemSlice mem base len₁ ++ readMemSlice mem (base + len₁) len₂ := by
  unfold readMemSlice
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => by dsimp only [Function.comp_apply]; rw [Nat.add_assoc]

end Cslib.WordRAM
