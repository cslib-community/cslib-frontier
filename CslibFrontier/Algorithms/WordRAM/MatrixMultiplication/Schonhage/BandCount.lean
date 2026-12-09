/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandPopulation

import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Native counting of all valid subset masks

## Main results

* `BandPreparation.exec_countMasks`: the complete binary-mask scan computes the binomial
  coefficient, with its inner population loops and all outer controls charged.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandPreparation

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open MaskTable

/-- Scanning all masks computes `K L m`; neither that count nor a valid table is supplied
as an input. Every mask-counter and accepted-counter fit follows from the scan range. -/
theorem exec_countMasks {w : ℕ} (L m : ℕ) (x : Data 96)
    (hL : x.regs levels = L) (hm : x.regs inner = m) (hM : x.regs masks = 2 ^ L)
    (h1 : x.regs one = 1) (h2 : x.regs two = 2) (hfit : Fits w (2 ^ L + L + 4)) :
    ∃ y, ExecWithin w countMasks x y ((6 * L + 11) * 2 ^ L + 4) ∧
      y.regs count = K L m ∧ y.regs mask = 2 ^ L ∧ y.mem = x.mem ∧
      (∀ i, i ≠ mask → i ≠ count → i ≠ residue → i ≠ population → i ≠ counter →
        i ≠ digit → y.regs i = x.regs i) := by
  let P (j : ℕ) (y : Data 96) : Prop := y.mem = x.mem ∧ y.regs count = prefixCount L m j
  wram_exec * [countMasks]
  wram_loop_count P limit (2 ^ L) cost (6 * L + 9) [hM]
  · simp [prefixCount_zero]
  · intro t htlt v m' ht ⟨hmem, hcount⟩
    have hpc := prefixCount_le L m t
    unfold countBody
    wram_call (exec_population L t _ (by wram_simp [hL]) (by wram_simp [ht])
      (by wram_simp [h1]) (by wram_simp [h2]) (by fits))
      with u ⟨hpop, humem, huf⟩
    have huc : u.regs count = prefixCount L m t :=
      (huf count (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hcount])
    have hum : u.regs inner = m :=
      (huf inner (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hm])
    have hu1 : u.regs one = 1 :=
      (huf one (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [h1])
    have hut : u.regs mask = t :=
      (huf mask (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [ht])
    wram_exec [hpop, huc, hum, hu1, hut] <;>
    · wram_simp [prefixCount_succ, hc, hut, huc]
      exact humem.trans (by wram_simp [hmem])
  · rintro v m' ht ⟨hymem, hycount⟩
    refine ⟨by nlinarith, by simpa only [prefixCount_full] using hycount, ht, hymem,
      fun i h1' h2' h3' h4' h5' h6' => ?_⟩
    rw [Data.havoc_regs_of_preserves (by
      revert i h1' h2' h3' h4' h5' h6'
      simp only [countBody, populationCode, Code.Preserves, Op.dest, Op.bin]
      decide)]
    wram_simp [h1', h2']

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandPreparation
