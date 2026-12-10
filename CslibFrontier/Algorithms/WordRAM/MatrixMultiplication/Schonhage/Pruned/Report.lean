/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Pruned.Memory
public import CslibFrontier.Computability.WordRAM.Heap

import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Returning queried values in the actual input order

## Main results

* `PrunedQuery.exec_report`: the native reporting loop preserves duplicate requests and writes
  their corresponding values in order, charging every load, address, store and loop test.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PrunedQuery

open Cslib.WordRAM

/-- Registers used while reporting the explicitly supplied query list. -/
def ReportLocal (i : Fin registers) : Prop :=
  i = index ∨ i = address ∨ i = query ∨ i = temporary

instance (i : Fin registers) : Decidable (ReportLocal i) :=
  inferInstanceAs (Decidable (i = index ∨ i = address ∨ i = query ∨ i = temporary))

/-- The finite native loop reads the original requests, including duplicates. Its only writes
are the `N` output cells; the value directory and original requests remain unchanged. -/
theorem exec_report {w N capacity : ℕ} (x : Data registers) (codes : ℕ → ℕ)
    (hN : x.regs queryCount = N)
    (hinput : ∀ i < N, x.mem (x.regs queries + i) = codes i)
    (hcodes : ∀ i < N, codes i < capacity)
    (hsrc : x.regs queries + N ≤ x.regs output ∨
      x.regs output + N ≤ x.regs queries)
    (hvals : x.regs values + capacity ≤ x.regs output ∨
      x.regs output + N ≤ x.regs values)
    (h1 : x.regs one = 1)
    (hw : Fits w (x.regs queries + N + x.regs values + capacity +
      x.regs output + N + N + 12)) :
    ∃ y, ExecWithin w report x y (9 * N + 3) ∧ y.regs index = N ∧
      (∀ i < N, y.mem (x.regs output + i) = x.mem (x.regs values + codes i)) ∧
      Modifies (Block.mk (x.regs output) N).footprint x.mem y.mem ∧
      (∀ i, ¬ReportLocal i → y.regs i = x.regs i) := by
  let P (j : ℕ) (y : Data registers) : Prop :=
    (∀ i < j, y.mem (x.regs output + i) = x.mem (x.regs values + codes i)) ∧
    (∀ i < N, y.mem (x.regs queries + i) = codes i) ∧
    (∀ q < capacity, y.mem (x.regs values + q) = x.mem (x.regs values + q)) ∧
    Modifies (Block.mk (x.regs output) N).footprint x.mem y.mem
  wram_exec [report]
  wram_loop_count P limit N cost 7 [hN]
  · exact ⟨hinput, Modifies.refl _ _⟩
  · intro k hk v m hidx ⟨hdone, hread, hvalue, hframe⟩
    have hread' : m (x.regs queries + k) = codes k := hread k hk
    have hcode_lt := hcodes k hk
    have hval' : m (x.regs values + codes k) = x.mem (x.regs values + codes k) :=
      hvalue (codes k) hcode_lt
    have hawaySrc (i : ℕ) (hi : i < N) : x.regs queries + i ≠ x.regs output + k := by
      rcases hsrc with h | h <;> omega
    have hawayVal (q : ℕ) (hq' : q < capacity) : x.regs values + q ≠ x.regs output + k := by
      rcases hvals with h | h <;> omega
    wram_exec * [reportStep, h1, hidx, hread', hval']
    refine ⟨by wram_simp [hidx], fun i hi => ?_, fun i hi => ?_, fun q hq' => ?_, fun a ha => ?_⟩
    · by_cases he : i = k
      · subst he
        wram_simp
      · wram_simp
        exact hdone i (by omega)
    · have hne := hawaySrc i hi
      wram_simp [hne]
      exact hread i hi
    · have hne := hawayVal q hq'
      wram_simp [hne]
      exact hvalue q hq'
    · have hnot : a ≠ x.regs output + k := by
        intro he
        apply ha
        rw [Block.mem_footprint]
        change x.regs output ≤ a ∧ a < x.regs output + N
        omega
      wram_simp [hnot]
      exact hframe a ha
  · rintro v m hidx ⟨hdone, -, -, hframe⟩
    refine ⟨by omega, hidx, hdone, hframe, fun i hi => ?_⟩
    rw [Data.havoc_regs_of_preserves (by decide +kernel +revert)]
    simp only [ReportLocal, not_or] at hi
    rcases hi with ⟨h1', _, _, _⟩
    wram_simp [h1']

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PrunedQuery
