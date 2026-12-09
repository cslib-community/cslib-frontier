/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandProgram
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.MaskTable

import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Charged native binary-mask population scans

## Main results

* `BandPreparation.exec_population`: the actual remainder/division loop computes the
  population in `6L+5` instructions, preserves memory and changes only its four local registers.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandPreparation

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.MatrixMultiplication.Schonhage.MaskTable

/-- Popcount is a native loop, with a fit derived for each arithmetic operation from a
bound on its original mask and depth. No memory cell is touched. -/
theorem exec_population {w : ℕ} (L a : ℕ) (x : Data 96)
    (hl : x.regs levels = L) (ha : x.regs mask = a)
    (ho : x.regs one = 1) (ht : x.regs two = 2) (hfit : Fits w (a + L + 2)) :
    ∃ y, ExecWithin w populationCode x y (6 * L + 5) ∧
      y.regs population = MaskTable.population L a ∧ y.mem = x.mem ∧
      (∀ i, i ≠ residue → i ≠ population → i ≠ counter → i ≠ digit →
        y.regs i = x.regs i) := by
  let P (j : ℕ) (y : Data 96) : Prop :=
    y.mem = x.mem ∧ y.regs residue ≤ a ∧
      y.regs population + MaskTable.population (L - j) (y.regs residue) =
        MaskTable.population L a
  wram_exec * [populationCode]
  wram_loop_count P limit L cost 4 [hl]
  · intro j hjL v m hj ⟨hm, hr, hp⟩
    have hrec : MaskTable.population (L - j) (v residue) =
        v residue % 2 + MaskTable.population (L - (j + 1)) (v residue / 2) := by
      rw [show L - j = (L - (j + 1)) + 1 by omega, population_succ]
    have hpop := population_le L a
    wram_exec * [ho, ht, hj]
    wram_simp * [hj, hm]
    exact ⟨(Nat.div_le_self _ _).trans hr, by omega⟩
  · rintro v m - ⟨hymem, -, hypop⟩
    refine ⟨by omega, by simpa only [Nat.sub_self, population_zero, Nat.add_zero] using hypop,
      hymem, fun i hr hp' hc hd => ?_⟩
    rw [Data.havoc_regs_of_preserves (by decide +kernel +revert)]
    wram_simp [hr, hp', hc]

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandPreparation
