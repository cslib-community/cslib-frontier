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
function `mem : ℕ → ℕ`, shared by `WordRAM.ListOutput` (`outputList`) and
`WordRAM.Oracle.Codec` (`readSlice`).

## Main definitions

* `Cslib.WordRAM.readMemSlice`: read `len` contiguous words from `mem` starting at `base`.

## Main results

* `Cslib.WordRAM.length_readMemSlice`, `Cslib.WordRAM.getElem_readMemSlice`,
  `Cslib.WordRAM.mem_readMemSlice_iff`: length, indexing, and membership specifications.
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

theorem getElem_readMemSlice (mem : ℕ → ℕ) (base len i : ℕ)
    (hi : i < (readMemSlice mem base len).length) :
    (readMemSlice mem base len)[i] = mem (base + i) := by
  simp [readMemSlice]

theorem mem_readMemSlice_iff {mem : ℕ → ℕ} {base len v : ℕ} :
    v ∈ readMemSlice mem base len ↔ ∃ i < len, mem (base + i) = v := by
  simp [readMemSlice]

end Cslib.WordRAM
