/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.CyclicConvolution.Coefficient

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Complete native multiplication of cyclic coefficient arrays

Both real input blocks are disjoint from the output in either order; they may coincide with
each other. Output cells may initially contain arbitrary dirty words. The program computes
every coefficient and preserves every memory cell outside the output. All fits use original
input magnitudes and explicit one-past-end addresses, not intermediate sum certificates.
-/

public section

namespace Cslib.Algorithms.WordRAM.CyclicConvolution

open Cslib.WordRAM Cslib.WordRAM.Signed Cslib.CyclicIntRing

/-- Multiply two actual signed coefficient arrays in quadratic native time. Both source
blocks and all memory outside the output are preserved; no zeroed scratch is required.
The bound excludes the final halt. -/
theorem exec {w p A B : ℕ} (x : Data 32) (u v : ℕ → ℤ)
    (hlen : x.regs Reg.length = p)
    (hbound : GenericRAM.Signed.Fits w (magnitudeBound p A B : ℤ))
    (hu : ∀ i < p, (u i).natAbs ≤ A) (hv : ∀ i < p, (v i).natAbs ≤ B)
    (hA : ∀ i < p, x.mem (x.regs Reg.inputA + i) = encode (u i))
    (hB : ∀ i < p, x.mem (x.regs Reg.inputB + i) = encode (v i))
    (h2p : Fits (w + 2) (2 * p))
    (ha : Fits (w + 2) (x.regs Reg.inputA + p))
    (hb : Fits (w + 2) (x.regs Reg.inputB + p))
    (hout : Fits (w + 2) (x.regs Reg.output + p))
    (hdisjA : x.regs Reg.inputA + p ≤ x.regs Reg.output ∨
      x.regs Reg.output + p ≤ x.regs Reg.inputA)
    (hdisjB : x.regs Reg.inputB + p ≤ x.regs Reg.output ∨
      x.regs Reg.output + p ≤ x.regs Reg.inputB) :
    ∃ y, ExecWithin (w + 2) program x y (42 * p * p + 9 * p + 4) ∧
      (∀ r < p, y.mem (x.regs Reg.output + r) = encode (convolution p u v r)) ∧
      (∀ a, a < x.regs Reg.output ∨ x.regs Reg.output + p ≤ a → y.mem a = x.mem a) ∧
      ∀ i, (9 ≤ i.val ∧ i.val ≤ 12) ∨ 19 ≤ i.val → y.regs i = x.regs i := by
  have h1 : Fits (w + 2) 1 := (show Fits 2 1 from by decide).mono (by omega)
  wram_exec [program, h1]
  wram_loop_count
    (fun j y =>
      (∀ r < j, y.mem (x.regs Reg.output + r) = encode (convolution p u v r)) ∧
      ∀ a, ¬(x.regs Reg.output ≤ a ∧ a < x.regs Reg.output + j) → y.mem a = x.mem a)
    limit p cost (42 * p + 7) [hlen]
  · intro j hlt vr m hj ⟨hvalues, hframe⟩
    have readA (i : ℕ) (hip : i < p) : m (x.regs Reg.inputA + i) = encode (u i) := by
      rw [hframe _ (by omega)]
      exact hA i hip
    have readB (i : ℕ) (hip : i < p) : m (x.regs Reg.inputB + i) = encode (v i) := by
      rw [hframe _ (by omega)]
      exact hB i hip
    wram_call (exec_coefficient _ u v (by wram_simp [hlen]) (by wram_simp [hj]) hlt (by wram_simp)
        hbound hu hv
        (fun i hi => by wram_simp [readA i hi]) (fun i hi => by wram_simp [readB i hi]) h2p
        (by wram_simp; exact ha) (by wram_simp; exact hb)
        (by wram_simp; exact hout.of_le (by omega)))
      with z ⟨hzrow, hzmem, _⟩
    wram_simp at hzmem
    exact ⟨le_rfl, hzrow, prefix_write_step (e := fun r => encode (convolution p u v r))
      hvalues hframe hzmem⟩
  · intro vr m _ ⟨hvalues, hframe⟩
    refine ⟨by nlinarith, hvalues, fun a ha' => hframe a (by omega), fun i hi => ?_⟩
    have hp : coefficient.Preserves i := by
      revert i hi
      decide +kernel
    have hne : i ≠ Reg.coefficient ∧ i ≠ Reg.one := by
      revert i hi
      decide +kernel
    wram_simp [Data.havoc_regs_of_preserves hp, hne.1, hne.2]

end Cslib.Algorithms.WordRAM.CyclicConvolution
