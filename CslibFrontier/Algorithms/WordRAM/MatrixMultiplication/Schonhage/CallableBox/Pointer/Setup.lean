/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.CallableBox.Pointer.Program
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PointerInput.Setup
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.CallableBox.Core
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Tactic.Fits

/-!
# Physical setup before external-pointer gathering

Setup normalizes only the source bank. External physical pointers survive exactly, even above
the virtual modulus. The source layout is executed and translated before the native gather.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PointerBoxProduct

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage

attribute [local wram_arith] BoxProduct.wordBudget QueriedProduct.wordBudget

/-- The original callable register bank retains its distinct register identities. -/
theorem callableBank_injective : Function.Injective callableBank :=
  fun _ _ h => Fin.ext (congrArg (Fin.val (n := 173)) h)

/-- Registers at or above `163` lie outside the `163`-register callable bank. -/
theorem callableBank_ne_of_le {i : Fin 173} (hi : 163 ≤ i.val) (j : Fin 163) :
    callableBank j ≠ i :=
  fun hj => Nat.ne_of_lt (lt_of_lt_of_le j.isLt hi) (congrArg Fin.val hj)

/-- The original source data represented in the native pointer front. -/
@[expose] def view (w b : ℕ) (x : Data 173) : Data 160 :=
  MemoryWindow.view w b (x.comap callableBank)

/-- Reuse the existing single-window compiler, preserving the separate external-pointer bank. -/
theorem exec_source {w W b T : ℕ} {c : Code .standard 160} {v v' : Data 160}
    (he : ExecWithin w c v v' T) (hc : ¬c.ReadsWidth) (hv : v.Bounded w)
    (x : Data 173) (hmatch : MemoryWindow.Matches w b v (x.comap callableBank))
    (hw : w ≤ W) (hfit : Fits W (b + 2 ^ w)) :
    ∃ y, ExecWithin W ((MemoryWindow.compile c).rename callableBank) x y (3 * T) ∧
      MemoryWindow.Matches w b v' (y.comap callableBank) ∧
      (∀ a, a < b ∨ b + 2 ^ w ≤ a → y.mem a = x.mem a) ∧
      ∀ i : Fin 173, 163 ≤ i.val → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨ym, yf⟩, yr⟩ := ExecWithin.rename_post callableBank_injective
    (MemoryWindow.execWithin he hc hv hmatch hw hfit)
  exact ⟨y, hy, ym, yf, fun i hi => yr i (callableBank_ne_of_le hi)⟩

/-- Actual translated setup computes parameters and retains every external physical pointer. -/
theorem exec_setupLayout {W b m t N Q : ℕ} (x : Data 173)
    (hb : x.regs Reg.base = b)
    (hL : x.mem (b + 1) = 21 * m) (hm : x.mem (b + 2) = m)
    (hN : x.mem (b + 3) = N) (hQ : x.mem (b + 4) = Q)
    (ht : x.mem (b + QueriedProduct.inputEnd m N Q) = t)
    (htm : t ≤ m) (hgeom : D m ^ 18 ≤ N)
    (hfit : Fits W (b + 4 * CallableProduct.windowSize N Q + 1024)) :
    ∃ y, ExecWithin W setupLayout x y
        (517 * Nat.clog 2 (N + Q + 3) + 184 + 3 * PointerInput.prefixTime (21 * m)) ∧
      QueriedProduct.Parameters (21 * m) m N Q (view (CallableProduct.sourceWidth N Q) b y) ∧
      (view (CallableProduct.sourceWidth N Q) b y).regs BoxProduct.Reg.threshold = t ∧
      y.regs Reg.base = b ∧
      y.regs (callableBank CallableProduct.Reg.modulus) = CallableProduct.windowSize N Q ∧
      (view (CallableProduct.sourceWidth N Q) b y).Bounded (CallableProduct.sourceWidth N Q) ∧
      y.mem = x.mem ∧
      ∀ i : Fin 173, 163 ≤ i.val → y.regs i = x.regs i := by
  obtain ⟨s, hs, ⟨sm, smatch, sbound⟩, sf⟩ := ExecWithin.rename_post callableBank_injective
    (CallableProduct.exec_setup (x.comap callableBank) hb hN hQ hfit)
  change s.mem = x.mem at sm
  obtain ⟨_, _, hbudget⟩ := CallableBoxProduct.source_admission (Q := Q) htm hgeom
  let v := view (CallableProduct.sourceWidth N Q) b s
  have vread {a k : ℕ} (hk : x.mem (b + a) = k)
      (hle : k ≤ BoxProduct.wordBudget (21 * m) m t N Q) : v.mem a = k := by
    change s.mem (b + a) % _ = k
    rw [sm, hk, Nat.mod_eq_of_lt (hbudget.of_le hle)]
  have hwb : 21 * m + N + Q + t ≤ BoxProduct.wordBudget (21 * m) m t N Q := by wram_omega
  obtain ⟨p, hp, pp, pt, pm⟩ := PointerInput.exec_setupLayout (by omega) v
    (vread hL (by omega)) (vread hm (by omega)) (vread hN (by omega))
    (vread hQ (by omega)) (vread ht (by omega)) hbudget
  obtain ⟨y, hy, ym, _, yf⟩ := exec_source hp (by decide) sbound s smatch
    (CallableProduct.setup_fits hfit).1 (show Fits W (b + CallableProduct.windowSize N Q) by fits)
  have yview : view (CallableProduct.sourceWidth N Q) b y = p := ym.view_eq
  refine ⟨y, hs.seq hy, yview.symm ▸ pp, yview.symm ▸ pt, ym.base_eq, ym.modulus_eq,
    yview.symm ▸ hp.bounded sbound, ?_,
    fun i hi => (yf i hi).trans (sf i (callableBank_ne_of_le hi))⟩
  exact ExecWithin.mem_eq (hs.seq hy) (by decide)

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PointerBoxProduct
