/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CountPrime.Program
public import CslibFrontier.Foundations.Data.Nat.Morton
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Computed native Morton spread table

The table may start dirty. Each entry is read only after an earlier native iteration has
written it, and its value follows the existing digit recurrence. Every division, remainder,
index calculation, load, store and loop instruction is charged. This is an internal stage
execution API; the complete counter must derive its constants, padded side and fit premises.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.CountPrime

open Cslib.WordRAM

/-- Only the scan and arithmetic/address temporaries change while constructing the table. -/
@[expose] def SpreadLocal (i : Fin 128) : Prop :=
  i = Reg.index ∨ i = Reg.address ∨ i = Reg.temporary ∨ i = Reg.position

instance (i : Fin 128) : Decidable (SpreadLocal i) :=
  inferInstanceAs (Decidable
    (i = Reg.index ∨ i = Reg.address ∨ i = Reg.temporary ∨ i = Reg.position))

/-- Construct all `2^k` actual spread words in at most `11*(2^k-1)+5` instructions,
preserving the caller memory outside exactly that table. -/
theorem exec_spreadTable {w k : ℕ} (x : Data 128)
    (hside : x.regs Reg.paddedSide = 2 ^ k)
    (h0 : x.regs Reg.zero = 0) (h1 : x.regs Reg.one = 1)
    (h2 : x.regs Reg.two = 2) (h4 : x.regs Reg.four = 4)
    (hw : Fits w (x.regs Reg.spread + 4 ^ k + 2 ^ k + 8)) :
    ∃ y, ExecWithin w spreadTable x y (11 * (2 ^ k - 1) + 5) ∧
      (∀ j < 2 ^ k, y.mem (x.regs Reg.spread + j) = Nat.Morton.spread j) ∧
      (∀ a, a < x.regs Reg.spread ∨ x.regs Reg.spread + 2 ^ k ≤ a → y.mem a = x.mem a) ∧
      ∀ i, ¬SpreadLocal i → y.regs i = x.regs i := by
  have hpow : 0 < 4 ^ k := by positivity
  have hsidePos : 0 < 2 ^ k := by positivity
  wram_exec * [spreadTable, spreadSetup, h0]
  wram_loop_count
    (fun idx y => 1 ≤ idx ∧
      (∀ j < idx, y.mem (x.regs Reg.spread + j) = Nat.Morton.spread j) ∧
      ∀ a, ¬(x.regs Reg.spread ≤ a ∧ a < x.regs Reg.spread + idx) → y.mem a = x.mem a)
    limit (2 ^ k) cost 9 [hside]
  · refine ⟨fun j hj => ?_, fun a ha => by wram_simp [show a ≠ x.regs Reg.spread by omega]⟩
    obtain rfl : j = 0 := by omega
    wram_simp [Nat.Morton.spread_zero]
  · intro idx hlt v m hidx ⟨hge, hv, hf⟩
    have hread : m (x.regs Reg.spread + idx / 2) = Nat.Morton.spread (idx / 2) := hv _ (by omega)
    have hvalue := Nat.Morton.spread_lt hlt
    have hrec : Nat.Morton.spread (idx / 2) * 4 + idx % 2 = Nat.Morton.spread idx := by
      rw [Nat.Morton.spread_eq idx]
      omega
    wram_exec * [spreadStep, h1, h2, h4, hidx, hread, hrec]
    refine ⟨by wram_simp, fun j hj => ?_, fun a ha => ?_⟩
    · by_cases he : j = idx
      · subst j
        wram_simp
      · wram_simp [show x.regs Reg.spread + j ≠ x.regs Reg.spread + idx by omega, hv j (by omega)]
    · wram_simp [show a ≠ x.regs Reg.spread + idx by omega, hf a (by omega)]
  · intro v m _ ⟨_, hv, hf⟩
    refine ⟨by omega, hv, fun a ha => hf a (by omega), fun i hi => ?_⟩
    have hp : spreadStep.Preserves i := by
      revert i hi
      decide +kernel
    have hne : i ≠ Reg.address ∧ i ≠ Reg.index := by
      revert i hi
      decide +kernel
    wram_simp [Data.havoc_regs_of_preserves hp, hne.1, hne.2]

end Cslib.Algorithms.WordRAM.ExactTriangle.CountPrime
