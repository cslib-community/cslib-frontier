/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Callable.Program

/-!
# Exact physical input and answer words

The callable compiler relates clipped memory to source memory. Two actual in-place span loops
make the restored input and returned answers exact physical words. These are internal execution
interfaces; both loops charge their setup, address calculations, remainders and stores.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.CallableProduct

open Cslib.WordRAM

private theorem frame_high_regs {x y : Data 163} {a b c : ℕ}
    (yf : ∀ i : Fin 163, (∀ j : Fin 7, normalizeBank j ≠ i) →
      y.regs i = (((x.set Reg.result a).set Reg.second b).set Reg.third c).regs i) :
    ∀ i : Fin 163, 7 ≤ i.val → y.regs i = x.regs i := fun i hi => by
  rw [yf i (fun j hj => by have h := congrArg Fin.val hj; change j.val = i.val at h; omega)]
  repeat rw [Data.set_regs_of_ne (by intro h; subst h; exact absurd hi (by decide))]

/-- Normalize precisely the local original input; high product/caller registers survive. -/
theorem exec_restoreInput {W b n M : ℕ} (x : Data 163) (hb : x.regs Reg.base = b)
    (hn : x.regs Reg.inputSize = n) (hm : x.regs Reg.modulus = M) (hM : 0 < M)
    (hfit : Fits W (b + n + M + 2)) :
    ∃ y, ExecWithin W restoreInput x y (7 * n + 7) ∧
      y.mem = ArrayNormalize.normalizePrefix x.mem b M n ∧
      ∀ i : Fin 163, 7 ≤ i.val → y.regs i = x.regs i := by
  refine WP.exists_execWithin ?_
  wram_exec [restoreInput, hb, hn, hm]
  wram_call ArrayNormalize.exec renamed with y ⟨⟨ym, _, _, _⟩, yf⟩
  exact ⟨by omega, ym, frame_high_regs yf⟩

/-- Normalize the answer span, preserving all high registers, and return its absolute pointer. -/
theorem exec_returnOutput {W b o n M : ℕ} (x : Data 163) (hb : x.regs Reg.base = b)
    (ho : x.regs Reg.output = o) (hn : x.regs Reg.queryCount = n)
    (hm : x.regs Reg.modulus = M) (hM : 0 < M) (hfit : Fits W (b + o + n + M + 2)) :
    ∃ y, ExecWithin W returnOutput x y (7 * n + 7) ∧
      y.mem = ArrayNormalize.normalizePrefix x.mem (b + o) M n ∧
      y.regs Reg.result = b + o ∧
      ∀ i : Fin 163, 7 ≤ i.val → y.regs i = x.regs i := by
  have hfit' : Fits W ((b + o) + n + M + 2) := by simpa only [Nat.add_assoc] using hfit
  refine WP.exists_execWithin ?_
  wram_exec [returnOutput, hb, ho, hn, hm]
  wram_call ArrayNormalize.exec renamed [hfit'] with y ⟨⟨ym, yr, _, _⟩, yf⟩
  exact ⟨by omega, ym, yr, frame_high_regs yf⟩

/-- Normalize the restored input span and the answer span in sequence, returning the absolute
answer pointer while preserving caller memory outside the window. -/
theorem exec_finalize {W b M nI o nQ : ℕ} {xmem : ℕ → ℕ} {ans : Fin nQ → ℕ} (c : Data 163)
    (hM : 0 < M) (hsep : nI ≤ o) (hbound : nI + o + nQ + 2 < M)
    (cb : c.regs Reg.base = b) (cM : c.regs Reg.modulus = M)
    (cI : c.regs Reg.inputSize = nI) (cQ : c.regs Reg.queryCount = nQ)
    (cO : c.regs Reg.output = o) (hfit : Fits W (b + 4 * M + 1024))
    (cv : ∀ i : Fin nQ, c.mem (b + (o + i.val)) % M = ans i)
    (ci : ∀ a < nI, c.mem (b + a) % M = xmem (b + a))
    (cf : ∀ a, a < b ∨ b + M ≤ a → c.mem a = xmem a) :
    ∃ y, ExecWithin W (.seq restoreInput returnOutput) c y (7 * nI + 7 * nQ + 14) ∧
      y.regs Reg.result = b + o ∧ y.regs Reg.base = b ∧ y.regs Reg.modulus = M ∧
      (∀ i : Fin nQ, y.mem (b + (o + i.val)) = ans i) ∧
      (∀ a < nI, y.mem (b + a) = xmem (b + a)) ∧
      (∀ a, a < b ∨ b + M ≤ a → y.mem a = xmem a) := by
  refine WP.exists_execWithin ?_
  wram_call (exec_restoreInput c ..) with s ⟨sm, sr⟩
  wram_call (exec_returnOutput s ..) with y ⟨ym, yr, yf⟩
  refine ⟨by omega, yr, by regs_frame, by regs_frame, fun i => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [ym, ← Nat.add_assoc, ArrayNormalize.normalizePrefix_read _ _ _ _ _ i.isLt, sm,
      ArrayNormalize.normalizePrefix_outside _ _ _ _ _ (by omega)]
    simpa only [Nat.add_assoc] using cv i
  · rw [ym, ArrayNormalize.normalizePrefix_outside _ _ _ _ _ (by omega), sm,
      ArrayNormalize.normalizePrefix_read _ _ _ _ _ ha]
    exact ci a ha
  · rw [ym, ArrayNormalize.normalizePrefix_outside _ _ _ _ _ (by omega), sm,
      ArrayNormalize.normalizePrefix_outside _ _ _ _ _ (by omega)]
    exact cf a ha

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.CallableProduct
