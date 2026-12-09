/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CountPrime.Program
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Actual canonical signed monomial writes

Each of the p coefficients is stored, so dirty destination words do not become implicit
padding. An out-of-range key (in particular the native padding sentinel p) writes a zero
block. The raw unsigned word two is exactly `Signed.encode 1`; there is no extra conversion
or free ring-coefficient operation. This is an internal counter-stage execution API.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.CountPrime

open Cslib.WordRAM

/-- A whole dirty p-word destination becomes the canonical coefficient block, with every
test, address calculation and store charged. The key may be any unsigned word. -/
theorem exec_writeCoefficients {w : ℕ} (x : Data 128)
    (h0 : x.regs Reg.zero = 0) (h1 : x.regs Reg.one = 1) (h2 : x.regs Reg.two = 2)
    (hw : Fits w (x.regs Reg.block + x.regs Reg.modulus + 4)) :
    ∃ y, ExecWithin w writeCoefficients x y (7 * x.regs Reg.modulus + 3) ∧
      (∀ j < x.regs Reg.modulus, y.mem (x.regs Reg.block + j) =
        if j = x.regs Reg.residue then 2 else 0) ∧
      (∀ a, a < x.regs Reg.block ∨ x.regs Reg.block + x.regs Reg.modulus ≤ a →
        y.mem a = x.mem a) ∧
      ∀ i, i ≠ Reg.coefficient → i ≠ Reg.address → y.regs i = x.regs i := by
  wram_exec * [writeCoefficients]
  wram_loop_count
    (fun k y =>
      (∀ j < k, y.mem (x.regs Reg.block + j) =
        if j = x.regs Reg.residue then 2 else 0) ∧
      ∀ a, ¬(x.regs Reg.block ≤ a ∧ a < x.regs Reg.block + k) →
        y.mem a = x.mem a)
    limit (x.regs Reg.modulus) cost 5
  · intro k hlt v m hk ⟨hv, hf⟩
    wram_exec * [writeCoefficient, h0, h1, h2, hk] <;>
    · refine ⟨by wram_simp, fun j hj => ?_, fun a ha => ?_⟩
      · by_cases heq : j = k
        · subst j
          wram_simp [hc]
        · wram_simp [show x.regs Reg.block + j ≠ x.regs Reg.block + k by omega, hv j (by omega)]
      · wram_simp [show a ≠ x.regs Reg.block + k by omega, hf a (by omega)]
  · intro v m _ ⟨hv, hf⟩
    refine ⟨by omega, hv, fun a ha => hf a (by omega), fun i hc ha => ?_⟩
    have hp : writeCoefficient.Preserves i := by
      revert i hc ha
      decide +kernel
    wram_simp [Data.havoc_regs_of_preserves hp]

end Cslib.Algorithms.WordRAM.ExactTriangle.CountPrime
