/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.Program

/-!
# Relocated native copy and queried-product calls

All registers of each existing native program are renamed together. Memory relocation is
performed by the callable product's actual address compiler, not by register renaming.
These internal execution rules preserve the low producer bank and full outside-memory frame.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.RecordProduct

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage
open Cslib.Algorithms.MatrixMultiplication.Schonhage

theorem copyBank_injective : Function.Injective copyBank := fun _ _ h =>
  Fin.ext (by simpa only [copyBank, Nat.add_left_cancel_iff] using congrArg Fin.val h)

theorem calleeBank_injective : Function.Injective calleeBank := fun _ _ h =>
  Fin.ext (by simpa only [calleeBank, Nat.add_left_cancel_iff] using congrArg Fin.val h)

/-- The real copy loop preserves all adapter metadata and the complete producer register bank. -/
theorem exec_copy {W s d n : ℕ} (x : Data 320)
    (hs : x.regs Reg.source = s) (hd : x.regs Reg.destination = d)
    (hn : x.regs Reg.length = n) (hsep : s + n ≤ d)
    (hfit : Fits W (s + d + n + 2)) :
    ∃ y, ExecWithin W copy x y (7 * n + 4) ∧
      y.mem = ArrayCopy.copyPrefix x.mem s d n ∧
      y.regs Reg.source = s ∧ y.regs Reg.destination = d ∧ y.regs Reg.length = n ∧
      ∀ i : Fin 320, i.val < 96 ∨ 103 ≤ i.val → y.regs i = x.regs i := by
  have hs' : (x.comap copyBank).regs ArrayCopy.src = s := hs
  have hd' : (x.comap copyBank).regs ArrayCopy.dst = d := hd
  have hn' : (x.comap copyBank).regs ArrayCopy.len = n := hn
  obtain ⟨y, hy, ⟨ym, ysrc, ydst, ylen⟩, hframe⟩ := ExecWithin.rename_post copyBank_injective
    (ArrayCopy.exec (w := W) (x.comap copyBank) (by fits) (by fits [hs', hn'])
      (by fits [hd', hn']) (by simpa only [hs', hd', hn'] using hsep))
  refine ⟨y, by simpa only [copy, hn'] using hy,
    by simpa only [Data.comap_mem, hs', hd', hn'] using ym,
    ysrc.trans hs', ydst.trans hd', ylen.trans hn', fun i hi => hframe i fun j hj => ?_⟩
  have h : 96 + j.val = i.val := congrArg Fin.val hj
  omega

/-- The concrete original-input callee derives its execution from the matrices and coordinate
occurrences. No execution or time certificate is accepted by this invocation rule. -/
theorem exec_invoke {W b m N : ℕ}
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (x : Data 320) (hb : x.regs Reg.base = b)
    (hinput : ∀ a, a < QueriedProduct.inputEnd m N qs.length →
      x.mem (b + a) =
        (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem a)
    (hX : ∀ i k, 0 ≤ X i k ∧ X i k ≤ 1) (hY : ∀ k j, 0 ≤ Y k j ∧ Y k j ≤ 1)
    (hN : D m ^ 18 ≤ N) (hfit : Fits W (b + 4 * CallableProduct.windowSize N qs.length + 1024)) :
    ∃ y, ExecWithin W invoke x y (CallableProduct.timeBound (m := m) qs + 2) ∧
      y.regs Reg.result = b + QueriedProduct.outputBase (19 * m) m N qs.length ∧
      (∀ i : Fin qs.length,
        y.mem (b + (QueriedProduct.outputBase (19 * m) m N qs.length + i.val)) =
          Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, a < QueriedProduct.inputEnd m N qs.length → y.mem (b + a) = x.mem (b + a)) ∧
      (∀ a, a < b ∨ b + CallableProduct.windowSize N qs.length ≤ a → y.mem a = x.mem a) ∧
      ∀ i : Fin 320, i.val < 128 → i ≠ Reg.result → y.regs i = x.regs i := by
  refine WP.exists_execWithin ?_
  unfold invoke
  wram_exec [hb]
  have hbase : ((x.set (calleeBank CallableProduct.Reg.base) b).comap calleeBank).regs
      CallableProduct.Reg.base = b := by simp [Data.comap, Data.set]
  wram_call (ExecWithin.rename_post (x := x.set (calleeBank CallableProduct.Reg.base) b)
      calleeBank_injective (CallableProduct.exec X Y qs _ hbase hinput hX hY hN hfit))
    with c ⟨⟨cr, _, _, av, ai, af⟩, hframe⟩
  change c.regs (calleeBank CallableProduct.Reg.result) = _ at cr
  wram_exec [cr]
  refine ⟨by wram_simp, av, ai, af, fun i hi hne => ?_⟩
  have hbank (j) : calleeBank j ≠ i := fun hj => by
    have h : 128 + j.val = i.val := congrArg Fin.val hj
    omega
  rw [Data.set_regs, Function.update_of_ne hne, hframe i hbank]
  wram_simp [(hbank _).symm]

end Cslib.Algorithms.WordRAM.ExactTriangle.RecordProduct
