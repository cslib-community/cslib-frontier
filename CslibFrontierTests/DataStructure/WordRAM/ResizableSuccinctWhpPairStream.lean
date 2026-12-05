/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PairStreamProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.SplitPairProg
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame

/-!
# Concrete Behavioral and Native Word-RAM Tests for `PairStreamProg` and `SplitPairProg`

Exercises `PairStreamProg` and `SplitPairProg` via plain imports:
1. Full-width `V = 2 ^ w` (`w = 8`, `qBits = 8`, `vBits = 8`) 2-slice `writePair` /
   `readPairGenProg` readback (`pairQuotAt`, `pairValAt`), cross-slot isolation, sentinel
   preservation, unconditional `wellFormed_writePair` at a sub-array frontier (`frontier = 2`) and
   at `w = 0`, and tight `splitPair_word_lt` (`A_lo + 2 = A_hi`).
2. Active batched split-pair upward and downward sliding (`slideUpBatchProg_spec`,
   `slideDownBatchProg_spec`) plus no-op boundaries (`s_split = 0`, `s_split = n_tot`, and
   `s_split = 3 > n_tot` via 1-step `slideDownBatchProg`, confirming `SlideDownStepPre`, return
   value `3`, and exact state invariance).
3. Stub-rejecting native compiled Word-RAM `ExecBounded 8` + `¬Code.ReadsWidth` + `y ≠ x` witnesses
   linking initial memory, encoded inputs, `clientState`, and `clientResult` directly in the
   exported theorem statements for all 4 public `RealizesBounded .exact` certificates: zeroed
   output registers for `readPairGenProg`, `slideUpBatchProg`, and `slideDownBatchProg`, and
   zeroed-slot initial memory `pairM0` for `writePairGenProg` (`Unit` return of width `0`).
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPairStream

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

private theorem runNative {δ α : Type} [WordEncoding δ] [WordEncoding α]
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
  let r := 1 + k + (l + n + 1)
  let frontier : Fin r := ⟨0, by omega⟩
  let src : Fin k → Fin r := fun i => ⟨1 + i.val, by omega⟩
  let tmp : Fin (l + n + 1) → Fin r := fun j => ⟨1 + k + j.val, by omega⟩
  obtain ⟨hnw, hrun⟩ := he frontier src tmp
    (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only [tmp] at this; omega))
    (fun i j h => by have := congrArg Fin.val h; dsimp only [src, tmp] at this; omega)
    (fun j h => by have := congrArg Fin.val h; dsimp only [tmp, frontier] at this; omega)
    (fun i h => by have := congrArg Fin.val h; dsimp only [src, frontier] at this; omega)
  let xRegs : Fin r → ℕ := fun idx =>
    if idx.val = 0 then fr
    else if hk : idx.val - 1 < k then WordEncoding.encode d ⟨idx.val - 1, hk⟩
    else 0
  let x : Data r := ⟨xRegs, xMem⟩
  have hx : x.Bounded w := ⟨fun idx => by
    dsimp only [x, xRegs]
    split_ifs with _ hk
    · exact hfr
    · exact hd ⟨idx.val - 1, hk⟩
    · exact Nat.two_pow_pos w, hmem⟩
  have hin : x.regs ∘ src = WordEncoding.encode d := funext fun i => by
    dsimp only [Function.comp, x, xRegs, src]
    rw [ite_eq_right (by omega), dite_eq_left (by omega)]
    exact congrArg (WordEncoding.encode d) (Fin.ext (Nat.add_sub_cancel_left 1 i.val))
  have hstX : memoryState frontier x = ⟨xMem, fr⟩ := rfl
  obtain ⟨y, hy, hm, hout, _⟩ := hrun w d x hx hin (hstX.symm ▸ hsafe) (hstX.symm ▸ hvh)
  refine ⟨r, C, emit frontier src tmp, frontier, src, fun i => tmp (Fin.castAdd (n + 1) i),
    x, y, hnw, rfl, rfl, hin, fun j => ?_, by simpa only [Nat.add_zero] using hy, hm, hout⟩
  dsimp only [x, xRegs, tmp]
  rw [ite_eq_right (by omega), dite_eq_right (by omega)]

/-- Concrete full-width 8-bit `PairStreamCfg` (`itemBase = 1`, `qBits = 8`, `vBits = 8`,
`w = 8`). -/
abbrev pairCfg : PairStreamCfg := ⟨1, 8, 8, 8⟩
/-- Base memory for full-width 8-bit 2-slice pair tests with sentinel `mem 0 = 99`. -/
abbrev pairM0 : ℕ → ℕ := fun a => if a = 0 then 99 else 0
/-- Memory after writing pairs `(255, 255)` at slot `0` and `(170, 85)` at slot `1` into
`pairM0`. -/
abbrev pairM2 : ℕ → ℕ :=
  writePair 1 8 8 8 (writePair 1 8 8 8 pairM0 0 255 255) 1 170 85
/-- Minimal frontier containing `2` full-width `(8, 8)` pairs starting at base `1`. -/
abbrev pairFr : ℕ := 1 + packedWords 2 (8 + 8) 8

private theorem pair_hwf0_any (fr : ℕ) (hfr : Fits 8 fr) : Memory.WellFormed 8 ⟨pairM0, fr⟩ :=
  ⟨hfr, fun a => by dsimp only [pairM0]; split_ifs <;> decide⟩

private theorem pair_hwf2_any (fr : ℕ) (hfr : Fits 8 fr) : Memory.WellFormed 8 ⟨pairM2, fr⟩ :=
  wellFormed_writePair (cfg := pairCfg)
    (wellFormed_writePair (cfg := pairCfg) (pair_hwf0_any fr hfr) (by decide) (by decide))
    (by decide) (by decide)

/-- Concrete 8-bit `SplitPairCfg` with low base `1`, high base `3`, and `(5, 8) → (8, 8)`
bit-widths. -/
abbrev splitCfg : SplitPairCfg := ⟨1, 5, 8, 3, 8, 8, 8⟩
/-- Base memory for split-pair sliding tests with sentinel `mem 0 = 77`. -/
abbrev splitM0 : ℕ → ℕ := fun a => if a = 0 then 77 else 0
/-- Memory holding `(19, 200)` at slot `0` and `(27, 145)` at slot `1` in the low slice of
`splitCfg`. -/
abbrev splitM2 : ℕ → ℕ :=
  writePair 1 5 8 8 (writePair 1 5 8 8 splitM0 0 19 200) 1 27 145
/-- Minimal frontier containing both slices of `splitCfg` over `2` slots. -/
abbrev splitFr : ℕ := 3 + packedWords 2 (8 + 8) 8
/-- Initial memory state for split-pair sliding tests. -/
abbrev splitS0 : Memory.State := ⟨splitM2, splitFr⟩

private theorem split_hwf2 : Memory.WellFormed 8 splitS0 := by
  have hwf0 : Memory.WellFormed 8 ⟨splitM0, splitFr⟩ :=
    ⟨by decide, fun a => by dsimp only [splitM0]; split_ifs <;> decide⟩
  exact wellFormed_writePair (cfg := ⟨1, 5, 8, 8⟩)
    (wellFormed_writePair (cfg := ⟨1, 5, 8, 8⟩) hwf0 (by decide) (by decide))
    (by decide) (by decide)

private theorem split_hv0 : splitCfg.Valid 8 2 splitS0.frontier :=
  ⟨by decide, rfl, by decide, by decide, by decide, by decide, by decide, by decide, le_rfl⟩

private theorem split_hsent0 : splitS0.mem 0 = 77 := by
  dsimp only [splitS0, splitM2, splitM0]
  rw [writePair_outside (n := 2) (by decide) (by decide) _ (by omega),
    writePair_outside (n := 2) (by decide) (by decide) _ (by omega)]
  rfl

private theorem split_hr0 :
    splitPairRead splitCfg 2 splitS0.mem 0 = (19, 200) ∧
    splitPairRead splitCfg 2 splitS0.mem 1 = (27, 145) := by
  refine ⟨?_, ?_⟩
  · dsimp only [splitPairRead, splitCfg, splitS0, splitM2]
    rw [ite_eq_left (by decide), pairQuotAt_writePair_of_ne (by decide) _ (by decide),
      pairValAt_writePair_of_ne (by decide) _ (by decide),
      pairQuotAt_writePair_self (by decide) _ (by decide), pairValAt_writePair_self _ (by decide)]
  · dsimp only [splitPairRead, splitCfg, splitS0, splitM2]
    rw [ite_eq_left (by decide), pairQuotAt_writePair_self (by decide) _ (by decide),
      pairValAt_writePair_self _ (by decide)]

private theorem split_up_down_bundle :
    let sUp := (Memory.spec 0).clientState splitS0 (slideUpBatchProg ((splitCfg, 2), 3))
    let sDn := (Memory.spec 0).clientState sUp (slideDownBatchProg (((splitCfg, 2), 0), 3))
    (Memory.spec 0).clientResult splitS0 (slideUpBatchProg ((splitCfg, 2), 3)) = 0 ∧
    sUp.frontier = splitFr ∧ Memory.WellFormed 8 sUp ∧
    splitPairRead splitCfg 0 sUp.mem 0 = (19, 200) ∧
    splitPairRead splitCfg 0 sUp.mem 1 = (27, 145) ∧ sUp.mem 0 = 77 ∧
    iterationSafe slideDownStepProg SlideDownStepPre 8 (splitCfg, 2) 3 0 sUp ∧
    (Memory.spec 8).ValidHistory sUp
      ((Memory.spec 8).clientHistory sUp (slideDownBatchProg (((splitCfg, 2), 0), 3))) ∧
    (Memory.spec 0).clientResult sUp (slideDownBatchProg (((splitCfg, 2), 0), 3)) = 2 ∧
    splitPairRead splitCfg 2 sDn.mem 0 = (19, 200) ∧
    splitPairRead splitCfg 2 sDn.mem 1 = (27, 145) ∧ sDn.mem 0 = 77 := by
  have ⟨_, hftUp⟩ := slideUpBatchProg_spec split_hwf2 split_hv0 (by decide) (by decide) le_rfl 3
  obtain ⟨_, _, hmodUp, hresUp, hfrUp, hwfUp, hreadUp⟩ := framedTriple_iff_realization.mp hftUp
  set sUp := (Memory.spec 0).clientState splitS0 (slideUpBatchProg ((splitCfg, 2), 3))
  have hup0 : splitPairRead splitCfg 0 sUp.mem 0 = (19, 200) := (hreadUp 0).trans split_hr0.1
  have hup1 : splitPairRead splitCfg 0 sUp.mem 1 = (27, 145) := (hreadUp 1).trans split_hr0.2
  have hsent1 : sUp.mem 0 = 77 :=
    (hmodUp.mem_eq_of_not_mem (by decide) (by simp only [Set.mem_Ico]; omega)).trans split_hsent0
  have hfitDn : ∀ d, 0 ≤ d → d < min 2 (0 + 3) →
      (splitPairRead splitCfg 0 sUp.mem d).1 < 2 ^ 5 ∧
      (splitPairRead splitCfg 0 sUp.mem d).2 < 2 ^ 8 := fun d _ hd => by
    have : d < 2 := by omega
    interval_cases d
    · rw [hup0]; decide
    · rw [hup1]; decide
  have ⟨hsafeDn, hftDn⟩ :=
    slideDownBatchProg_spec (s_split := 0) hwfUp (hfrUp.symm ▸ split_hv0) 3 hfitDn
  obtain ⟨hvhDn, _, hmodDn, hresDn, _, _, _, hreadDn⟩ := framedTriple_iff_realization.mp hftDn
  have hsent2 := (hmodDn.mem_eq_of_not_mem (by rw [hfrUp]; decide)
    (by simp only [Set.mem_Ico]; omega)).trans hsent1
  exact ⟨hresUp, hfrUp, hwfUp, hup0, hup1, hsent1, hsafeDn, hvhDn, hresDn,
    (hreadDn 0).trans hup0, (hreadDn 1).trans hup1, hsent2⟩

/-- Full-width `V = 2 ^ w` (`w = 8`, `qBits = 8`, `vBits = 8`) 2-slice `writePair` /
`readPairGenProg` readback (`pairQuotAt`, `pairValAt`), sentinel preservation, unconditional
`wellFormed_writePair` at `frontier = 2` and `w = 0`, tight `splitPair_word_lt` separation, and
`readPairGenProg_framedTriple` without width premises. -/
theorem test_pairStream_accessors :
    pairQuotAt 1 8 8 8 pairM2 0 = 255 ∧ pairValAt 1 8 8 8 pairM2 0 = 255 ∧
    pairQuotAt 1 8 8 8 pairM2 1 = 170 ∧ pairValAt 1 8 8 8 pairM2 1 = 85 ∧
    pairM2 0 = 99 ∧ Memory.WellFormed 8 ⟨pairM2, 2⟩ ∧
    Memory.WellFormed 0 ⟨writePair 0 0 0 0 (fun _ => 0) 0 0 0, 0⟩ ∧
    1 + wOffV 8 8 8 0 + 1 < 3 + wOffQ 8 8 8 1 ∧
    (Memory.spec 0).clientResult ⟨pairM2, pairFr⟩ (readPairGenProg (pairCfg, 1)) = (170, 85) := by
  have hq0 : pairQuotAt 1 8 8 8 pairM2 0 = 255 := by
    dsimp only [pairM2]
    rw [pairQuotAt_writePair_of_ne (by decide) _ (by decide),
      pairQuotAt_writePair_self (by decide) _ (by decide)]
  have hv0 : pairValAt 1 8 8 8 pairM2 0 = 255 := by
    dsimp only [pairM2]
    rw [pairValAt_writePair_of_ne (by decide) _ (by decide),
      pairValAt_writePair_self _ (by decide)]
  have hq1 : pairQuotAt 1 8 8 8 pairM2 1 = 170 :=
    pairQuotAt_writePair_self (by decide) _ (by decide)
  have hv1 : pairValAt 1 8 8 8 pairM2 1 = 85 := pairValAt_writePair_self _ (by decide)
  have hsent : pairM2 0 = 99 := by
    dsimp only [pairM2, pairM0]
    rw [writePair_outside (n := 2) (by decide) (by decide) _ (by omega),
      writePair_outside (n := 2) (by decide) (by decide) _ (by omega)]
    rfl
  have hwfZero : Memory.WellFormed 0 ⟨writePair 0 0 0 0 (fun _ => 0) 0 0 0, 0⟩ :=
    wellFormed_writePair (cfg := ⟨0, 0, 0, 0⟩) (s := ⟨fun _ => 0, 0⟩)
      ⟨Nat.zero_lt_one, fun _ => Nat.zero_lt_one⟩ le_rfl le_rfl
  have hft := readPairGenProg_framedTriple (cfg := pairCfg) (d := 1) (s := ⟨pairM2, pairFr⟩)
    (by decide)
  have hres := (framedTriple_iff_realization.mp hft).2.2.2.1
  rw [hq1, hv1] at hres
  exact ⟨hq0, hv0, hq1, hv1, hsent, pair_hwf2_any 2 (by decide), hwfZero,
    splitPair_word_lt (by decide) le_rfl (by decide) (by decide), hres⟩

/-- Active `slideUpBatchProg` and `slideDownBatchProg` (including overshoot into clamped no-ops),
plus dedicated no-op boundary runs (`s_split = 0`, `s_split = n_tot`, and 1-step
`slideDownBatchProg` at `s_split = 3 > n_tot`, confirming `SlideDownStepPre`, return value `3`,
and unchanged state `splitS0`). -/
theorem test_splitPair_batch_active_and_noop :
    let sUp := (Memory.spec 0).clientState splitS0 (slideUpBatchProg ((splitCfg, 2), 3))
    let sDn := (Memory.spec 0).clientState sUp (slideDownBatchProg (((splitCfg, 2), 0), 3))
    let sUp0 := (Memory.spec 0).clientState splitS0 (slideUpBatchProg ((splitCfg, 0), 2))
    let sDn2 := (Memory.spec 0).clientState splitS0 (slideDownBatchProg (((splitCfg, 2), 2), 2))
    let sDn3 := (Memory.spec 0).clientState splitS0 (slideDownBatchProg (((splitCfg, 2), 3), 1))
    (Memory.spec 0).clientResult splitS0 (slideUpBatchProg ((splitCfg, 2), 3)) = 0 ∧
    splitPairRead splitCfg 0 sUp.mem 0 = (19, 200) ∧
    splitPairRead splitCfg 0 sUp.mem 1 = (27, 145) ∧ sUp.mem 0 = 77 ∧
    (Memory.spec 0).clientResult sUp (slideDownBatchProg (((splitCfg, 2), 0), 3)) = 2 ∧
    splitPairRead splitCfg 2 sDn.mem 0 = (19, 200) ∧
    splitPairRead splitCfg 2 sDn.mem 1 = (27, 145) ∧ sDn.mem 0 = 77 ∧
    (Memory.spec 0).clientResult splitS0 (slideUpBatchProg ((splitCfg, 0), 2)) = 0 ∧
    sUp0.mem 0 = 77 ∧
    (Memory.spec 0).clientResult splitS0 (slideDownBatchProg (((splitCfg, 2), 2), 2)) = 2 ∧
    sDn2 = splitS0 ∧
    (Memory.spec 0).clientResult splitS0 (slideDownBatchProg (((splitCfg, 2), 3), 1)) = 3 ∧
    sDn3 = splitS0 ∧
    SlideDownStepPre 8 ((splitCfg, 2), 3) splitS0 := by
  obtain ⟨hresUp, _, _, hup0, hup1, hsent1, _, _, hresDn, hdn0, hdn1, hsent2⟩ :=
    split_up_down_bundle
  have ⟨_, hftUp0⟩ :=
    slideUpBatchProg_spec split_hwf2 split_hv0 (by decide) (by decide) (Nat.zero_le 2) 2
  obtain ⟨_, _, hmodUp0, hresUp0, _, _, _⟩ := framedTriple_iff_realization.mp hftUp0
  have hsentUp0 := (hmodUp0.mem_eq_of_not_mem (by decide)
    (by simp only [Set.mem_Ico]; omega)).trans split_hsent0
  have ⟨_, hftDn2⟩ :=
    slideDownBatchProg_spec (s_split := 2) split_hwf2 split_hv0 2 (fun _ h1 h2 => by omega)
  obtain ⟨_, _, _, hresDn2, _, _, hstDn2, _⟩ := framedTriple_iff_realization.mp hftDn2
  have ⟨_, hftDn3⟩ :=
    slideDownBatchProg_spec (s_split := 3) split_hwf2 split_hv0 1 (fun _ h1 h2 => by omega)
  obtain ⟨_, _, _, hresDn3, _, _, hstDn3, _⟩ := framedTriple_iff_realization.mp hftDn3
  exact ⟨hresUp, hup0, hup1, hsent1, hresDn, hdn0, hdn1, hsent2, hresUp0, hsentUp0,
    hresDn2, hstDn2 le_rfl, hresDn3, hstDn3 (by decide), split_hv0⟩

/-- Native compiled Word-RAM `ExecBounded 8` witnesses for `realizesBounded_readPairGen` and
`realizesBounded_writePairGen`:
* `readPairGenProg (pairCfg, 1)`: binds initial memory `x.mem = pairM2`, frontier `pairFr`, encoded
  inputs (`x.regs ∘ src`), and zeroed output registers (`x.regs (out j) = 0`), executing width-free
  `c` within `C * (memoryCost ... + 1)` steps to match `clientState` and `clientResult` with
  concrete outputs `(170, 85)` (`y ≠ x`).
* `writePairGenProg ((pairCfg, 0), (255, 255))`: binds zeroed-slot initial memory `x.mem = pairM0`
  (sentinel `99`), frontier `pairFr`, and encoded inputs (`Unit` return has `WordEncoding` width
  `0`, hence no output registers), executing width-free `c` to match `clientState` with written
  slot `(255, 255)` and preserved sentinel `y.mem 0 = 99` (`y ≠ x`). -/
theorem test_native_execBounded_pairAccessors :
    (∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 5 → Fin r) (out : Fin 2 → Fin r)
      (x y : Data r),
      let d : PairStreamCfg × ℕ := (pairCfg, 1)
      ¬c.ReadsWidth ∧
      x.mem = pairM2 ∧ x.regs fr = pairFr ∧ x.regs ∘ src = WordEncoding.encode d ∧
      (∀ j, x.regs (out j) = 0) ∧
      ExecBounded 8 (y.regs fr) c x y
        (C * (memoryCost (readPairGenProg d) (memoryState fr x) + 1)) ∧
      memoryState fr y = (Memory.spec 8).clientState (memoryState fr x) (readPairGenProg d) ∧
      (∀ i, y.regs (out i) = WordEncoding.encode
        ((Memory.spec 8).clientResult (memoryState fr x) (readPairGenProg d)) i) ∧
      y.regs (out 0) = 170 ∧ y.regs (out 1) = 85 ∧ y ≠ x) ∧
    (∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 7 → Fin r) (x y : Data r),
      let d : (PairStreamCfg × ℕ) × (ℕ × ℕ) := ((pairCfg, 0), (255, 255))
      ¬c.ReadsWidth ∧
      x.mem = pairM0 ∧ x.regs fr = pairFr ∧ x.regs ∘ src = WordEncoding.encode d ∧
      ExecBounded 8 (y.regs fr) c x y
        (C * (memoryCost (writePairGenProg d) (memoryState fr x) + 1)) ∧
      memoryState fr y = (Memory.spec 8).clientState (memoryState fr x) (writePairGenProg d) ∧
      pairQuotAt 1 8 8 8 y.mem 0 = 255 ∧ pairValAt 1 8 8 8 y.mem 0 = 255 ∧
      y.mem 0 = 99 ∧ y ≠ x) := by
  obtain ⟨_, _, hq1, hv1, _, _, _, _, _⟩ := test_pairStream_accessors
  refine ⟨?_, ?_⟩
  · have hwf2 := pair_hwf2_any pairFr (by decide)
    have hft := readPairGenProg_framedTriple (cfg := pairCfg) (d := 1) (s := ⟨pairM2, pairFr⟩)
      (by decide)
    obtain ⟨r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hxin, hxout, hy, hm, hout⟩ :=
      runNative realizesBounded_readPairGen (w := 8) (fr := pairFr) (d := (pairCfg, 1))
        (xMem := pairM2) hwf2.frontier_fits hwf2.mem_fits
        (fun i => by fin_cases i <;> decide) ⟨by decide, rfl, by decide, by decide, by decide⟩
        (framedTriple_iff_realization.mp hft).1
    have hms : memoryState fr x = ⟨pairM2, pairFr⟩ := Memory.State.ext hxmem hxfr
    have ho0 : y.regs (out 0) = 170 := by
      have h := hout 0
      rw [clientResult_width 8, hms] at h
      change y.regs (out 0) =
        ((Memory.spec 0).clientResult ⟨pairM2, pairFr⟩ (readPairGenProg (pairCfg, 1))).1 at h
      rw [clientResult_readPairGenProg] at h
      exact h.trans hq1
    have ho1 : y.regs (out 1) = 85 := by
      have h := hout 1
      rw [clientResult_width 8, hms] at h
      change y.regs (out 1) =
        ((Memory.spec 0).clientResult ⟨pairM2, pairFr⟩ (readPairGenProg (pairCfg, 1))).2 at h
      rw [clientResult_readPairGenProg] at h
      exact h.trans hv1
    exact ⟨r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hxin, hxout, hy, hm, hout, ho0, ho1,
      fun heq => by
        have h := congrArg (fun st : Data r => st.regs (out 0)) heq
        rw [ho0, hxout 0] at h
        exact absurd h (by decide)⟩
  · have hwf0 := pair_hwf0_any pairFr (by decide)
    have hft := writePairGenProg_framedTriple (cfg := pairCfg) (n := 2) (d := 0) (q := 255)
      (v := 255) hwf0 (by decide) (by decide) (by decide) (by decide) le_rfl
    obtain ⟨r, C, c, fr, src, _, x, y, hnw, hxmem, hxfr, hxin, _, hy, hm, _⟩ :=
      runNative realizesBounded_writePairGen (w := 8) (fr := pairFr)
        (d := ((pairCfg, 0), (255, 255))) (xMem := pairM0)
        hwf0.frontier_fits hwf0.mem_fits (fun i => by fin_cases i <;> decide)
        ⟨by decide, rfl, by decide, by decide, by decide⟩ (framedTriple_iff_realization.mp hft).1
    have hms : memoryState fr x = ⟨pairM0, pairFr⟩ := Memory.State.ext hxmem hxfr
    have hymem : y.mem = writePair 1 8 8 8 pairM0 0 255 255 := by
      have hm0 := hm
      rw [clientState_width 8, hms, clientState_writePairGenProg] at hm0
      exact congrArg Memory.State.mem hm0
    have hq : pairQuotAt 1 8 8 8 y.mem 0 = 255 :=
      hymem ▸ pairQuotAt_writePair_self (by decide) pairM0 (by decide)
    have hv : pairValAt 1 8 8 8 y.mem 0 = 255 :=
      hymem ▸ pairValAt_writePair_self pairM0 (by decide)
    have hs : y.mem 0 = 99 := by
      rw [hymem, writePair_outside (n := 2) (by decide) (by decide) _ (by omega)]
      rfl
    exact ⟨r, C, c, fr, src, x, y, hnw, hxmem, hxfr, hxin, hy, hm, hq, hv, hs, fun heq => by
      have h := congrArg (fun st : Data r => pairQuotAt 1 8 8 8 st.mem 0) heq
      rw [hq, hxmem] at h
      exact absurd h (by decide)⟩

/-- Native compiled Word-RAM `ExecBounded 8` witnesses for `realizesBounded_slideUpBatch` and
`realizesBounded_slideDownBatch`:
* `slideUpBatchProg ((splitCfg, 2), 1)`: binds initial memory `x.mem = splitM2`, frontier
  `splitFr`, encoded inputs (`x.regs ∘ src`), and zeroed output register `x.regs (out 0) = 0`,
  executing width-free `c` within `C * (memoryCost ... + 1)` steps to match `clientState` and
  `clientResult` with split index `1`, preserved slot `1` `(27, 145)`, and sentinel `77` (`y ≠ x`).
* `slideDownBatchProg (((splitCfg, 2), 0), 3)`: starts from the post-`slideUpBatchProg` memory
  `sUp.mem`, frontier `splitFr`, encoded inputs, and zeroed output register `x.regs (out 0) = 0`,
  executing width-free `c` to match `clientState` and `clientResult` with split index `2`,
  preserved slot `0` `(19, 200)`, and sentinel `77` (`y ≠ x`). -/
theorem test_native_execBounded_splitSlide :
    (∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 9 → Fin r) (out : Fin 1 → Fin r)
      (x y : Data r),
      let d : (SplitPairCfg × ℕ) × ℕ := ((splitCfg, 2), 1)
      ¬c.ReadsWidth ∧
      x.mem = splitM2 ∧ x.regs fr = splitFr ∧ x.regs ∘ src = WordEncoding.encode d ∧
      x.regs (out 0) = 0 ∧
      ExecBounded 8 (y.regs fr) c x y
        (C * (memoryCost (slideUpBatchProg d) (memoryState fr x) + 1)) ∧
      memoryState fr y = (Memory.spec 8).clientState (memoryState fr x) (slideUpBatchProg d) ∧
      (∀ i, y.regs (out i) = WordEncoding.encode
        ((Memory.spec 8).clientResult (memoryState fr x) (slideUpBatchProg d)) i) ∧
      y.regs (out 0) = 1 ∧ splitPairRead splitCfg 1 y.mem 1 = (27, 145) ∧ y.mem 0 = 77 ∧
      y ≠ x) ∧
    (∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 10 → Fin r) (out : Fin 1 → Fin r)
      (x y : Data r),
      let sUp := (Memory.spec 0).clientState splitS0 (slideUpBatchProg ((splitCfg, 2), 3))
      let d : ((SplitPairCfg × ℕ) × ℕ) × ℕ := (((splitCfg, 2), 0), 3)
      ¬c.ReadsWidth ∧
      x.mem = sUp.mem ∧ x.regs fr = splitFr ∧ x.regs ∘ src = WordEncoding.encode d ∧
      x.regs (out 0) = 0 ∧
      ExecBounded 8 (y.regs fr) c x y
        (C * (memoryCost (slideDownBatchProg d) (memoryState fr x) + 1)) ∧
      memoryState fr y = (Memory.spec 8).clientState (memoryState fr x) (slideDownBatchProg d) ∧
      (∀ i, y.regs (out i) = WordEncoding.encode
        ((Memory.spec 8).clientResult (memoryState fr x) (slideDownBatchProg d)) i) ∧
      y.regs (out 0) = 2 ∧ splitPairRead splitCfg 2 y.mem 0 = (19, 200) ∧ y.mem 0 = 77 ∧
      y ≠ x) := by
  refine ⟨?_, ?_⟩
  · have ⟨hsafeUp, hftUp⟩ :=
      slideUpBatchProg_spec split_hwf2 split_hv0 (by decide) (by decide) le_rfl 1
    obtain ⟨hvhUp, _, hmodUp, hresUp, _, _, hreadUp⟩ := framedTriple_iff_realization.mp hftUp
    obtain ⟨r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hxin, hxout, hy, hm, hout⟩ :=
      runNative realizesBounded_slideUpBatch (w := 8) (fr := splitFr) (d := ((splitCfg, 2), 1))
        (xMem := splitM2) split_hwf2.frontier_fits split_hwf2.mem_fits
        (fun i => by fin_cases i <;> decide) hsafeUp hvhUp
    have hms : memoryState fr x = splitS0 := Memory.State.ext hxmem hxfr
    have hymem : y.mem = ((Memory.spec 0).clientState splitS0
        (slideUpBatchProg ((splitCfg, 2), 1))).mem := by
      have hm0 := hm
      rw [clientState_width 8, hms] at hm0
      exact congrArg Memory.State.mem hm0
    have ho : y.regs (out 0) = 1 := by
      have h := hout 0
      rw [clientResult_width 8, hms] at h
      exact h.trans hresUp
    have hsent : y.mem 0 = 77 :=
      hymem ▸ (hmodUp.mem_eq_of_not_mem (by decide)
        (by simp only [Set.mem_Ico]; omega)).trans split_hsent0
    exact ⟨r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hxin, hxout 0, hy, hm, hout, ho,
      hymem ▸ (hreadUp 1).trans split_hr0.2, hsent, fun heq => by
        have h := congrArg (fun st : Data r => st.regs (out 0)) heq
        rw [ho, hxout 0] at h
        exact absurd h (by decide)⟩
  · obtain ⟨_, hfrUp, hwfUp, _, _, _, hsafeDn, hvhDn, hresDn, hdn0, _, hsent2⟩ :=
      split_up_down_bundle
    set s1 := (Memory.spec 0).clientState splitS0 (slideUpBatchProg ((splitCfg, 2), 3))
    have hs1Eq : (⟨s1.mem, splitFr⟩ : Memory.State) = s1 := Memory.State.ext rfl hfrUp.symm
    obtain ⟨r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hxin, hxout, hy, hm, hout⟩ :=
      runNative realizesBounded_slideDownBatch (w := 8) (fr := splitFr)
        (d := (((splitCfg, 2), 0), 3)) (xMem := s1.mem)
        (by simpa only [hfrUp] using hwfUp.frontier_fits) hwfUp.mem_fits
        (fun i => by fin_cases i <;> decide) (hs1Eq.symm ▸ hsafeDn) (hs1Eq.symm ▸ hvhDn)
    have hms : memoryState fr x = s1 := (Memory.State.ext hxmem hxfr).trans hs1Eq
    have hymem : y.mem = ((Memory.spec 0).clientState s1
        (slideDownBatchProg (((splitCfg, 2), 0), 3))).mem := by
      have hm0 := hm
      rw [clientState_width 8, hms] at hm0
      exact congrArg Memory.State.mem hm0
    have ho : y.regs (out 0) = 2 := by
      have h := hout 0
      rw [clientResult_width 8, hms] at h
      exact h.trans hresDn
    exact ⟨r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hxin, hxout 0, hy, hm, hout, ho,
      hymem ▸ hdn0, hymem ▸ hsent2, fun heq => by
        have h := congrArg (fun st : Data r => st.regs (out 0)) heq
        rw [ho, hxout 0] at h
        exact absurd h (by decide)⟩

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPairStream
