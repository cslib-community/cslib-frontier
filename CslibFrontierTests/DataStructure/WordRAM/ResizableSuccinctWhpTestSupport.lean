/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-!
# Shared Native `RealizesBounded` Test Harness for `ResizableSuccinctWhp` Tests

Provides `runNativeBounded`, instantiating any zero-work `RealizesBounded .exact` certificate with
`KickTreeTestSupport.mkTestData` initial states and a concrete disjoint register bank for native
`ExecBounded` execution tests across `ResizableSuccinctWhpLargeMeta`,
`ResizableSuccinctWhpPairStream`, and `ResizableSuccinctWhpSplitPair`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-- Instantiate a zero-work `RealizesBounded .exact` certificate with `mkTestData` initial states
and a single width-free (`¬ReadsWidth`) native `Code .exact r`. -/
theorem runNativeBounded {δ α : Type} [WordEncoding δ] [WordEncoding α]
    {p : δ → Memory.Prog α} {safe : ℕ → δ → Memory.State → Prop}
    (hreal : RealizesBounded .exact p (WordEncoding.encode (α := δ))
      (WordEncoding.encode (α := α)) safe (fun _ _ => 0))
    {w fr : ℕ} {d : δ} {xMem : ℕ → ℕ}
    (hfr : Fits w fr) (hmem : ∀ a, Fits w (xMem a))
    (hd : ∀ i, Fits w (WordEncoding.encode d i))
    (hsafe : safe w d ⟨xMem, fr⟩)
    (hvh : (Memory.spec w).ValidHistory ⟨xMem, fr⟩
      ((Memory.spec w).clientHistory ⟨xMem, fr⟩ (p d))) :
    ∃ (r C : ℕ) (c : Code .exact r) (frontier : Fin r)
      (src : Fin (WordEncoding.width δ) → Fin r)
      (outRegs : Fin (WordEncoding.width α) → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧
      x = mkTestData frontier fr (WordEncoding.encode d) xMem ∧
      x.mem = xMem ∧ x.regs frontier = fr ∧ x.regs ∘ src = WordEncoding.encode d ∧
      (∀ j, x.regs (outRegs j) = 0) ∧
      ExecBounded w (y.regs frontier) c x y
        (C * (memoryCost (p d) (memoryState frontier x) + 1)) ∧
      memoryState frontier y = (Memory.spec w).clientState (memoryState frontier x) (p d) ∧
      ∀ i, y.regs (outRegs i) =
        WordEncoding.encode ((Memory.spec w).clientResult (memoryState frontier x) (p d)) i := by
  obtain ⟨n, C, emit, he⟩ := hreal
  let k := WordEncoding.width δ
  let l := WordEncoding.width α
  let r := k + (l + n + 1) + 1
  let frontier : Fin r := ⟨k + (l + n + 1), by omega⟩
  let src : Fin k → Fin r := fun i => ⟨i.val, by omega⟩
  let tmp : Fin (l + n + 1) → Fin r := fun j => ⟨k + j.val, by omega⟩
  obtain ⟨hnw, hrun⟩ := he frontier src tmp
    (fun a b h => Fin.ext (by
      have hval := congrArg Fin.val h
      dsimp only [tmp] at hval
      omega))
    (fun i j h => by
      have hval := congrArg Fin.val h
      dsimp only [src, tmp] at hval
      omega)
    (fun j h => by
      have hval := congrArg Fin.val h
      dsimp only [tmp, frontier] at hval
      omega)
    (fun i h => by
      have hval := congrArg Fin.val h
      dsimp only [src, frontier] at hval
      omega)
  let x : Data r := mkTestData frontier fr (WordEncoding.encode d) xMem
  have hx : x.Bounded w := ⟨fun idx => by
    dsimp only [x, mkTestData]
    split_ifs with h1 h2
    · exact hd ⟨idx.val, h1⟩
    · exact hfr
    · exact Nat.two_pow_pos w, hmem⟩
  have hin : x.regs ∘ src = WordEncoding.encode d := funext fun i => by
    dsimp only [Function.comp, x, mkTestData, src]
    exact dite_eq_left i.isLt
  have hfrX : x.regs frontier = fr := by
    dsimp only [x, mkTestData, frontier]
    rw [dite_eq_right (by omega), ite_eq_left rfl]
  have hstX : memoryState frontier x = ⟨xMem, fr⟩ := Memory.State.ext rfl hfrX
  obtain ⟨y, hy, hm, hout, _⟩ := hrun w d x hx hin (hstX.symm ▸ hsafe) (hstX.symm ▸ hvh)
  refine ⟨r, C, emit frontier src tmp, frontier, src, fun i => tmp (Fin.castAdd (n + 1) i),
    x, y, hnw, rfl, rfl, hfrX, hin, fun j => ?_,
    by simpa only [Nat.add_zero] using hy, hm, hout⟩
  dsimp only [x, mkTestData, tmp, frontier]
  rw [dite_eq_right (by
    dsimp only [Fin.castAdd]
    omega),
    ite_eq_right fun h => by
      have hval := congrArg Fin.val h
      dsimp only [Fin.castAdd] at hval
      omega]

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport

end
