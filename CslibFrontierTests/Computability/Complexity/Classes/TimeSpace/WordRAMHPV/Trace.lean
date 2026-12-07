/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Trace

/-!
# Tests for Word-RAM HPV trace and codec
-/

namespace Cslib.WordRAM.HPV.Tests

open Cslib.WordRAM

/-- Round-trip table encoding/decoding and strict-key lookup on a 2-entry table. -/
example :
    let tbl : List (ℕ × ℕ) := [(2, 5), (6, 3)]
    decodeTable 10 8 tbl.length (encodeTable 10 8 tbl) = tbl ∧
      codeStrictInc 10 8 tbl.length (encodeTable 10 8 tbl) 0 = true ∧
      codeLookup 10 8 tbl.length (encodeTable 10 8 tbl) 6 = some 3 := by
  intro tbl
  refine ⟨decodeTable_encodeTable (by decide) tbl (by decide), ?_, ?_⟩
  · decide
  · decide

/-- Concrete non-vacuous `exists_finset_code` check on `{1, 4} ⊆ [0, 8)` with values `< 16`. -/
example :
    ∃ code < (8 * 16) ^ ({1, 4} : Finset ℕ).card,
      codeStrictInc 8 16 ({1, 4} : Finset ℕ).card code 0 = true ∧
      codeLookup 8 16 ({1, 4} : Finset ℕ).card code 4 = some 9 := by
  obtain ⟨code, hlt, hinc, hlook⟩ :=
    exists_finset_code (lo := 0) (hi := 8) (V := 16) (by decide) ({1, 4} : Finset ℕ)
      (fun k => 2 * k + 1) (by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> omega)
  exact ⟨code, hlt, hinc, by simpa using hlook 4⟩

/-- Concrete non-vacuous `execTrace` and `exists_balanced_three_way_split` check on a 4-instruction
store-load-halt program: step `2` loads address `7` written at step `1`, so `[0, 4)` has at least
one internal RAW load. -/
example :
    let p : Program Basis.standard 2 :=
      [.op (.const 0 7), .op (.store 0 0), .op (.load 1 0), .halt 1]
    1 ≤ (internalLoads p 4 (execTrace p 4 (initCPU 2) (initMem [])) 0 4).card ∧
      ∃ tMid, 0 ≤ tMid ∧ tMid < 4 ∧
        (internalLoads p 4 (execTrace p 4 (initCPU 2) (initMem [])) 0 tMid).card ≤
          (internalLoads p 4 (execTrace p 4 (initCPU 2) (initMem [])) 0 4).card / 2 := by
  intro p
  have hmem :
      2 ∈ internalLoads p 4 (execTrace p 4 (initCPU 2) (initMem [])) 0 4 := by
    simp only [internalLoads, Finset.mem_filter, Finset.mem_Ico, hasInternalRaw]
    refine ⟨by omega, ?_⟩
    have hq : stepQuery p (execTrace p 4 (initCPU 2) (initMem []) 2).1 = some 7 := by
      decide
    rw [hq]
    refine ⟨1, by decide, ?_⟩
    decide
  have hpos : 1 ≤ (internalLoads p 4 (execTrace p 4 (initCPU 2) (initMem [])) 0 4).card :=
    Finset.one_le_card.mpr ⟨2, hmem⟩
  obtain ⟨tMid, h0, h4, hleft, _, _⟩ :=
    exists_balanced_three_way_split p 4 (execTrace p 4 (initCPU 2) (initMem [])) hpos
  exact ⟨hpos, tMid, h0, h4, hleft⟩

end Cslib.WordRAM.HPV.Tests
