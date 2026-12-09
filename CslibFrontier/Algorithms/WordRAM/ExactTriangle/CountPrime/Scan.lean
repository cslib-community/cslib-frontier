/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CountPrime.ScanCell
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Complete native selected-coefficient scan

The invariant counts exactly the original row-major prefix and preserves all memory. The
numeric accumulator bound is derived by summing the nonnegative coefficient bound, rather
than assuming that the final answer fits. This is an internal composition contract; the
counter derives its residue and product readback from its actual preceding executions.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.CountPrime

open Cslib.WordRAM Cslib.WordRAM.Signed

private theorem scan_sum_le {n t : ℕ} (values : ℕ → ℕ)
    (hv : ∀ i < t, values i ≤ n) : ∑ i ∈ Finset.range t, values i ≤ t * n := by
  calc
    _ ≤ ∑ _i ∈ Finset.range t, n := Finset.sum_le_sum fun i hi => hv i (Finset.mem_range.mp hi)
    _ = t * n := by simp

/-- Execute the complete original-pair scan, including initialization, every coefficient
load/decoding/addition, all loop controls and exit. No memory word is changed. -/
theorem exec_count {w n p k : ℕ} (x : Data 128) (keys values : ℕ → ℕ)
    (hn : x.regs Reg.side = n) (hp : x.regs Reg.modulus = p)
    (hc : x.regs Reg.cells = n * n) (hpadding : n ≤ 2 ^ k)
    (hkeys : ∀ i < n * n, keys i < p) (hbound : ∀ i < n * n, values i ≤ n)
    (hresidues : ∀ i < n * n, x.mem (x.regs Reg.residueAB + i) = keys i)
    (hproduct : ∀ i < n * n,
      x.mem (x.regs Reg.matrixR + Nat.Morton.index (i / n) (i % n) * p +
        (if keys i = 0 then 0 else p - keys i)) = encode (values i : ℤ))
    (h0 : x.regs Reg.zero = 0) (h1 : x.regs Reg.one = 1) (h2 : x.regs Reg.two = 2)
    (htable : ∀ j < 2 ^ k, x.mem (x.regs Reg.spread + j) = Nat.Morton.spread j)
    (hw : Fits w (x.regs Reg.spread + x.regs Reg.residueAB + x.regs Reg.matrixR +
      4 ^ k * p + 4 ^ k + 2 ^ k + n * n * n + n * n + p + 16)) :
    ∃ y, ExecWithin w count x y (22 * (n * n) + 4) ∧ y.mem = x.mem ∧
      y.regs Reg.result = ∑ i ∈ Finset.range (n * n), values i ∧
      ∀ j, ¬ScanLocal j → y.regs j = x.regs j := by
  wram_exec * [count]
  wram_loop_count
    (fun idx y => y.mem = x.mem ∧ y.regs Reg.result = ∑ i ∈ Finset.range idx, values i)
    limit (n * n) cost 20 [hc]
  · simp
  · intro idx hlt v m hidx ⟨memory, result⟩
    wram_call (exec_countStep _ (by wram_simp [hn]) (by wram_simp [hp]) (by wram_simp [hidx]) hlt
      hpadding (by wram_simp [memory, hresidues _ hlt]) (hkeys _ hlt)
      (by wram_simp [memory, hproduct _ hlt]) (hbound _ hlt) (by wram_simp [result])
      (scan_sum_le values (fun i hi => hbound i (hi.trans hlt)))
      (by wram_simp [h0]) (by wram_simp [h1]) (by wram_simp [h2])
      (fun j hj => by wram_simp [memory, htable j hj]) (by wram_simp; exact hw))
      with z ⟨zm, zi, zr, _⟩
    exact ⟨le_rfl, zi, by wram_simp [zm, memory], by rw [Finset.sum_range_succ, zr]⟩
  · intro v m _ ⟨memory, result⟩
    refine ⟨by omega, memory, result, fun j hj => ?_⟩
    have hp : countStep.Preserves j := by
      revert j hj
      decide +kernel
    have hne : j ≠ Reg.index ∧ j ≠ Reg.result := by
      revert j hj
      decide +kernel
    wram_simp [Data.havoc_regs_of_preserves hp, hne.1, hne.2]

end Cslib.Algorithms.WordRAM.ExactTriangle.CountPrime
