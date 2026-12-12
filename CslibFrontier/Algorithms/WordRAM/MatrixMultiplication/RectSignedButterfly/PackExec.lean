/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.Program
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Execution proofs for Phases 0–3 of `RectSignedButterfly`

Proves exact `ExecWithin` certificates for the setup, Hamming-shell mask table construction,
unified radix digit-splitting loop (`exec_decodeLoopCode`), and left/right matrix packing phases
of `RectSignedButterfly.code`.

## Main results

* `Internal.exec_setupCode`: computes `L = 10 * level`, `2^L`, `7^L`, `10^L`, `3^(9*level)`, and
  scratch buffer pointers.
* `Internal.exec_phase1MaskCode`: builds `maskTbl[0..2^L)` and computes `s`, `s^2`.
* `Internal.exec_decodeLoopCode`: unified radix digit-splitting loop executor shared by radix-7
  packing and radix-10 unpacking.
* `Internal.exec_phase2PackLeftCode`, `Internal.exec_phase3PackRightCode`: pack `X` and `Y` into
  `buf0` and `buf2` matching `Schonhage.BandDigits.bandValue`.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.Internal

open Cslib.WordRAM Cslib.WordRAM.Signed Cslib.Tensor
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.MatrixMultiplication.Schonhage.MaskTable
  (population population_zero population_succ prefixCount prefixCount_zero prefixCount_succ
   prefixCount_le prefixCount_full)

/-! ### Phase 0: Power and pointer setup -/

private theorem exec_setupPowsLoop {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) (hargs : HoldsRectArgs f x)
    (hxL : x.regs rL = 10 * f.level) (hxI : x.regs rI = 0)
    (hx2 : x.regs rPow2 = 1) (hx7 : x.regs rPow7 = 1) (hx10 : x.regs rPow10 = 1)
    (hxT0 : x.regs rT0 = 10) (hxT1 : x.regs rT1 = 2) (hxT2 : x.regs rT2 = 7)
    (hxT3 : x.regs rT3 = 1) :
    ∃ y, ExecWithin w setupPowsLoop x y (10 * f.level * 6 + 2) ∧
      y.mem = x.mem ∧ HoldsRectArgs f y ∧ y.regs rL = 10 * f.level ∧
      y.regs rPow2 = 2 ^ (10 * f.level) ∧ y.regs rPow7 = 7 ^ (10 * f.level) ∧
      y.regs rPow10 = 10 ^ (10 * f.level) ∧ y.regs rT3 = 1 := by
  have hL_le : 10 * f.level ≤ 10 ^ (10 * f.level) := ten_mul_le_ten_pow f.level
  have h10_le : 10 ^ (10 * f.level) ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hfit := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  let P : ℕ → Data 48 → Prop := fun i s =>
    s.mem = x.mem ∧ HoldsRectArgs f s ∧ s.regs rL = 10 * f.level ∧
    s.regs rPow2 = 2 ^ i ∧ s.regs rPow7 = 7 ^ i ∧ s.regs rPow10 = 10 ^ i ∧
    s.regs rT0 = 10 ∧ s.regs rT1 = 2 ∧ s.regs rT2 = 7 ∧ s.regs rT3 = 1
  obtain ⟨y, he, ⟨hym, hya, hyL, hy2, hy7, hy10, _, _, _, hyT3⟩, _⟩ :=
    ExecWithin.loop_count (w := w) (T := 4) (N := 10 * f.level) (index := rI) (limit := rL)
      (body := ram[
        rPow2 ← rPow2 * rT1; rPow7 ← rPow7 * rT2;
        rPow10 ← rPow10 * rT0; rI ← rI + rT3 ]) P
      (fun _ h => h.2.2.1)
      (fun s hI hilt => by
        set i := s.regs rI
        have hsI : s.regs rI = i := rfl
        rcases hI with ⟨hsm, hsa, hsL, hs2, hs7, hs10, hsT0, hsT1, hsT2, hsT3⟩
        have hp10 : 10 ^ (i + 1) ≤ 10 ^ (10 * f.level) := Nat.pow_le_pow_right (by decide) hilt
        have hfp2 : Fits w (2 ^ i * 2) := hfit _ (by
          have h := two_pow_le_ten_pow (i + 1)
          rw [Nat.pow_succ] at h
          omega)
        have hfp7 : Fits w (7 ^ i * 7) := hfit _ (by
          have h := seven_pow_le_ten_pow (i + 1)
          rw [Nat.pow_succ] at h
          omega)
        have hfp10 : Fits w (10 ^ i * 10) := hfit _ (by
          rw [← Nat.pow_succ]
          omega)
        wram_exec [hs2, hs7, hs10, hsT0, hsT1, hsT2, hsT3, hsI, hfp2, hfp7, hfp10,
          hfit (i + 1) (by omega)]
        exact ⟨⟨hsm, holdsRectArgs_set (holdsRectArgs_set (holdsRectArgs_set (holdsRectArgs_set
            hsa (by decide)) (by decide)) (by decide)) (by decide),
          by wram_simp [hsL], by wram_simp [Nat.pow_succ], by wram_simp [Nat.pow_succ],
          by wram_simp [Nat.pow_succ], by wram_simp [hsT0], by wram_simp [hsT1],
          by wram_simp [hsT2], by wram_simp [hsT3]⟩, by wram_simp⟩)
      (by
        rw [hxI]
        exact Nat.zero_le _)
      ⟨rfl, hargs, hxL,
        by
          rw [hxI, Nat.pow_zero]
          exact hx2,
        by
          rw [hxI, Nat.pow_zero]
          exact hx7,
        by
          rw [hxI, Nat.pow_zero]
          exact hx10,
        hxT0, hxT1, hxT2, hxT3⟩
  rw [hxI, Nat.sub_zero] at he
  exact ⟨y, he, hym, hya, hyL, hy2, hy7, hy10, hyT3⟩

private theorem exec_setupPow3Loop {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) (hargs : HoldsRectArgs f x)
    (hxL : x.regs rL = 10 * f.level) (hx2 : x.regs rPow2 = 2 ^ (10 * f.level))
    (hx7 : x.regs rPow7 = 7 ^ (10 * f.level)) (hx10 : x.regs rPow10 = 10 ^ (10 * f.level))
    (hxTmp : x.regs rTmp = 9 * f.level) (hxT1 : x.regs rT1 = 3) (hxT3 : x.regs rT3 = 1)
    (hx3 : x.regs rPow3 = 1) (hxI : x.regs rI = 0) :
    ∃ y, ExecWithin w setupPow3Loop x y (9 * f.level * 4 + 2) ∧
      y.mem = x.mem ∧ HoldsRectArgs f y ∧ y.regs rL = 10 * f.level ∧
      y.regs rPow2 = 2 ^ (10 * f.level) ∧ y.regs rPow7 = 7 ^ (10 * f.level) ∧
      y.regs rPow10 = 10 ^ (10 * f.level) ∧ y.regs rPow3 = 3 ^ (9 * f.level) := by
  have hL_le : 10 * f.level ≤ 10 ^ (10 * f.level) := ten_mul_le_ten_pow f.level
  have h10_le : 10 ^ (10 * f.level) ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hfit := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  let P : ℕ → Data 48 → Prop := fun i s =>
    s.mem = x.mem ∧ HoldsRectArgs f s ∧ s.regs rL = 10 * f.level ∧
    s.regs rPow2 = 2 ^ (10 * f.level) ∧ s.regs rPow7 = 7 ^ (10 * f.level) ∧
    s.regs rPow10 = 10 ^ (10 * f.level) ∧ s.regs rTmp = 9 * f.level ∧
    s.regs rT1 = 3 ∧ s.regs rT3 = 1 ∧ s.regs rPow3 = 3 ^ i
  obtain ⟨y, he, ⟨hym, hya, hyL, hy2, hy7, hy10, _, _, _, hy3⟩, _⟩ :=
    ExecWithin.loop_count (w := w) (T := 2) (N := 9 * f.level) (index := rI) (limit := rTmp)
      (body := ram[ rPow3 ← rPow3 * rT1; rI ← rI + rT3 ]) P
      (fun _ h => h.2.2.2.2.2.2.1)
      (fun s hI hilt => by
        set i := s.regs rI
        have hsI : s.regs rI = i := rfl
        rcases hI with ⟨hsm, hsa, hsL, hs2, hs7, hs10, hsTmp, hsT1, hsT3, hs3⟩
        have hp3 : 3 ^ (i + 1) ≤ 10 ^ (10 * f.level) :=
          (Nat.pow_le_pow_right (by decide) hilt).trans (three_pow_nine_le_ten_pow f.level)
        have hfp3 : Fits w (3 ^ i * 3) := hfit _ (by rw [← Nat.pow_succ]; omega)
        wram_exec [hs3, hsT1, hsT3, hsI, hfp3, hfit (i + 1) (by omega)]
        exact ⟨⟨hsm, holdsRectArgs_set (holdsRectArgs_set hsa (by decide)) (by decide),
          by wram_simp [hsL], by wram_simp [hs2], by wram_simp [hs7], by wram_simp [hs10],
          by wram_simp [hsTmp], by wram_simp [hsT1], by wram_simp [hsT3],
          by wram_simp [Nat.pow_succ]⟩, by wram_simp⟩)
      (by rw [hxI]; exact Nat.zero_le _)
      ⟨rfl, hargs, hxL, hx2, hx7, hx10, hxTmp, hxT1, hxT3, by rw [hxI, Nat.pow_zero]; exact hx3⟩
  rw [hxI, Nat.sub_zero] at he
  exact ⟨y, he, hym, hya, hyL, hy2, hy7, hy10, hy3⟩

theorem exec_setupCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) (hargs : HoldsRectArgs f x) :
    ∃ y, ExecWithin w setupCode x y (18 * (10 * f.level) + 32) ∧
      y.mem = x.mem ∧ HoldsPows f y := by
  have hL_le : 10 * f.level ≤ 10 ^ (10 * f.level) := ten_mul_le_ten_pow f.level
  have h10_le : 10 ^ (10 * f.level) ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hsc_le : f.scratchPtr + 4 * 10 ^ (10 * f.level) ≤ widthEnv f := (le_widthEnv_basic f).1
  have hfit := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  have hfc := fun (c : ℕ) (hc : c ≤ 64) => fits_const hw hc
  unfold setupCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hargs.2.2.1, hfc 10 (by decide), hfit (f.level * 10) (by omega),
    hfc 1 (by decide), hfc 2 (by decide), hfc 7 (by decide), hfc 0 (by decide)]
  wram_call (exec_setupPowsLoop hw _
      (holdsRectArgs_set (holdsRectArgs_set (holdsRectArgs_set (holdsRectArgs_set
        (holdsRectArgs_set (holdsRectArgs_set (holdsRectArgs_set (holdsRectArgs_set
          (holdsRectArgs_set hargs (by decide)) (by decide)) (by decide))
          (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
      (by wram_simp; ring) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
    with y1 ⟨hy1m, hy1a, hy1L, hy1p2, hy1p7, hy1p10, hy1T3⟩
  wram_exec [hy1a.2.2.1, hfc 9 (by decide), hfit (f.level * 9) (by omega),
    hfc 3 (by decide), hfc 1 (by decide), hfc 0 (by decide)]
  wram_call (exec_setupPow3Loop hw _
      (holdsRectArgs_set (holdsRectArgs_set (holdsRectArgs_set (holdsRectArgs_set
        (holdsRectArgs_set hy1a (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
      (by wram_simp [hy1L]) (by wram_simp [hy1p2]) (by wram_simp [hy1p7]) (by wram_simp [hy1p10])
      (by wram_simp; ring) (by wram_simp) (by wram_simp [hy1T3]) (by wram_simp) (by wram_simp))
    with y2 ⟨hy2m, hy2a, hy2L, hy2p2, hy2p7, hy2p10, hy2p3⟩
  wram_exec [hy2a.2.2.2.2.2.2, hy2p10,
    hfit (f.scratchPtr + 10 ^ (10 * f.level)) (by omega),
    hfit (f.scratchPtr + 10 ^ (10 * f.level) + 10 ^ (10 * f.level)) (by omega),
    hfit (f.scratchPtr + 10 ^ (10 * f.level) + 10 ^ (10 * f.level) + 10 ^ (10 * f.level))
      (by omega)]
  exact ⟨hy2m.trans hy1m,
    ⟨holdsRectArgs_set (holdsRectArgs_set (holdsRectArgs_set (holdsRectArgs_set hy2a (by decide))
      (by decide)) (by decide)) (by decide),
      by wram_simp [hy2L], by wram_simp [hy2p2], by wram_simp [hy2p7], by wram_simp [hy2p10],
      by wram_simp [hy2p3], by wram_simp, by wram_simp, by wram_simp; ring, by wram_simp; ring⟩⟩

/-! ### Phase 1: Hamming-shell mask table and integer square root -/

private theorem exec_phase1PopCode {f : RectCallFrame} {w m : ℕ}
    (hw : rectButterflyWidth f ≤ w) (hm : m < 2 ^ (10 * f.level))
    (z : Data 48) (hzp : HoldsPows f z)
    (hzI : z.regs rI = m) (hzJ : z.regs rJ = 0) (hzTmp : z.regs rTmp = m)
    (hzWt : z.regs rWt = 0) (hzT0 : z.regs rT0 = 2) (hzT1 : z.regs rT1 = 1) :
    ∃ y, ExecWithin w phase1PopCode z y (10 * f.level * 6 + 2) ∧
      y.mem = z.mem ∧ HoldsPows f y ∧ y.regs rI = m ∧ y.regs rVal = z.regs rVal ∧
      y.regs rWt = population (10 * f.level) m ∧ y.regs rT0 = 2 ∧ y.regs rT1 = 1 := by
  set L := 10 * f.level
  have h2le10 : 2 ^ L ≤ 10 ^ L := two_pow_le_ten_pow L
  have hL_le : L ≤ 10 ^ L := ten_mul_le_ten_pow f.level
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hfit := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  let P : ℕ → Data 48 → Prop := fun j s =>
    s.mem = z.mem ∧ HoldsPows f s ∧ s.regs rI = m ∧ s.regs rVal = z.regs rVal ∧
    s.regs rTmp ≤ m ∧ s.regs rWt ≤ j ∧
    s.regs rWt + population (L - j) (s.regs rTmp) = population L m ∧
    s.regs rT0 = 2 ∧ s.regs rT1 = 1
  obtain ⟨y, he, ⟨hym, hyp, hyI, hyVal, _, _, hpopInv, hyT0, hyT1⟩, _⟩ :=
    ExecWithin.loop_count (w := w) (T := 4) (N := L) (index := rJ) (limit := rL)
      (body := ram[
        rTmp2 ← rTmp % rT0; rWt ← rWt + rTmp2;
        rTmp ← rTmp / rT0; rJ ← rJ + rT1 ]) P
      (fun _ h => h.2.1.rL_eq)
      (fun s hI hjlt => by
        set j := s.regs rJ
        have hsJ : s.regs rJ = j := rfl
        rcases hI with ⟨hsm, hsp, hsI, hsVal, htle, hwtLe, hpopInv, hsT0, hsT1⟩
        wram_exec [hsT0, hsT1, hsJ, fits_const hw (c := s.regs rTmp % 2) (by omega),
          hfit (s.regs rWt + s.regs rTmp % 2) (by omega),
          hfit (s.regs rTmp / 2) (by omega), hfit (j + 1) (by omega)]
        refine ⟨⟨hsm, holdsPows_set (holdsPows_set (holdsPows_set (holdsPows_set hsp (by decide))
            (by decide)) (by decide)) (by decide),
          by wram_simp [hsI], by wram_simp [hsVal], by wram_simp; omega, by wram_simp; omega,
          ?_, by wram_simp [hsT0], by wram_simp [hsT1]⟩, by wram_simp⟩
        wram_simp
        have hsub : L - j = (L - (j + 1)) + 1 := by omega
        rw [hsub, population_succ] at hpopInv
        omega)
      (by rw [hzJ]; exact Nat.zero_le _)
      ⟨rfl, hzp, hzI, rfl, hzTmp.le, by rw [hzWt, hzJ],
        by rw [hzJ, hzWt, hzTmp, Nat.zero_add, Nat.sub_zero], hzT0, hzT1⟩
  rw [hzJ, Nat.sub_zero] at he
  rw [Nat.sub_self, population_zero, Nat.add_zero] at hpopInv
  exact ⟨y, he, hym, hyp, hyI, hyVal, hpopInv, hyT0, hyT1⟩

private theorem exec_phase1ScanCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) (hp : HoldsPows f x)
    (hxI : x.regs rI = 0) (hxVal : x.regs rVal = 0)
    (hxT0 : x.regs rT0 = 2) (hxT1 : x.regs rT1 = 1) :
    ∃ y, ExecWithin w phase1ScanCode x y (2 ^ (10 * f.level) * (10 * f.level * 6 + 15) + 2) ∧
      HoldsPows f y ∧ Modifies (maskBlock f).footprint x.mem y.mem ∧
      y.regs rVal = (10 * f.level).choose f.level ∧ y.regs rT1 = 1 ∧
      ∀ m < 2 ^ (10 * f.level),
        y.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
          if population (10 * f.level) m = f.level then
            prefixCount (10 * f.level) f.level m
          else 2 ^ (10 * f.level) := by
  set L := 10 * f.level
  set k := f.level
  set mtBase := f.scratchPtr + 3 * 10 ^ L
  have h2le10 : 2 ^ L ≤ 10 ^ L := two_pow_le_ten_pow L
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hsc_le : f.scratchPtr + 4 * 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).1
  have hfit := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  let P : ℕ → Data 48 → Prop := fun m s =>
    HoldsPows f s ∧ Modifies (maskBlock f).footprint x.mem s.mem ∧
    s.regs rVal = prefixCount L k m ∧ s.regs rT0 = 2 ∧ s.regs rT1 = 1 ∧
    ∀ j < m, s.mem (mtBase + j) = if population L j = k then prefixCount L k j else 2 ^ L
  obtain ⟨y, he, ⟨hyp, hmod, hyVal, _, hyT1, htbl⟩, _⟩ :=
    ExecWithin.loop_count (w := w) (T := L * 6 + 13) (N := 2 ^ L) (index := rI) (limit := rPow2)
      (body := ram[
        rJ ← #0; rTmp ← rI; rWt ← #0; ⟪phase1PopCode⟫;
        rAddr ← rMaskTbl + rI;
        if rWt = rLevel then [ *rAddr ← rVal; rVal ← rVal + rT1 ]
        else [ *rAddr ← rPow2 ];
        rI ← rI + rT1 ]) P
      (fun _ h => h.1.rPow2_eq)
      (fun s hI hmlt => by
        set m := s.regs rI
        have hsI : s.regs rI = m := rfl
        rcases hI with ⟨hsp, hmod, hsVal, hsT0, hsT1, htbl⟩
        have hmr_le : prefixCount L k m ≤ m := prefixCount_le L k m
        refine (WP.seq ?_).exists_execWithin
        wram_exec [hsI, fits_const hw (c := 0) (by decide)]
        wram_call (exec_phase1PopCode hw hmlt _
          (holdsPows_set (holdsPows_set (holdsPows_set hsp (by decide)) (by decide)) (by decide))
          (by wram_simp [hsI]) (by wram_simp) (by wram_simp) (by wram_simp)
          (by wram_simp [hsT0]) (by wram_simp [hsT1]))
          with z1 ⟨hz1m, hz1p, hz1I, hz1Val, hz1Wt, hz1T0, hz1T1⟩
        have hz1Val' : z1.regs rVal = prefixCount L k m := hz1Val.trans (by wram_simp [hsVal])
        have hmt_mem : mtBase + m ∈ (maskBlock f).footprint := by
          simp only [Block.mem_footprint, Block.Owns, maskBlock, mtBase]
          dsimp only [L] at hmlt ⊢; exact ⟨by omega, by omega⟩
        have hstepMem : ∀ v : ℕ,
            v = (if population L m = k then prefixCount L k m else 2 ^ L) →
            Modifies (maskBlock f).footprint x.mem (Function.update z1.mem (mtBase + m) v) ∧
            ∀ j < m + 1, Function.update z1.mem (mtBase + m) v (mtBase + j) =
              if population L j = k then prefixCount L k j else 2 ^ L := by
          intro v hv
          refine ⟨fun a ha => ?_, fun j hj => ?_⟩
          · have hne : a ≠ mtBase + m := fun heq => ha (heq.symm ▸ hmt_mem)
            update_simp [hne, hz1m] using hmod a ha
          · by_cases hjm : j = m
            · subst hjm; rw [Function.update_self, hv]
            · update_simp [hz1m] using htbl j (by omega)
        wram_exec [hz1p.rMaskTbl_eq, hz1I, hz1Wt, hz1p.args.2.2.1, hz1Val', hz1T1, hz1p.rPow2_eq,
          hfit (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m)
            (by dsimp only [L] at hsc_le h2le10 hmlt; omega),
          hfit (prefixCount L k m + 1) (by omega), hfit (m + 1) (by omega)]
        · have hc' : population L m = k := hc
          have hsm := hstepMem (prefixCount L k m) (by rw [ite_eq_left hc'])
          exact ⟨⟨holdsPows_set (holdsPows_set (holdsPows_write (holdsPows_set hz1p (by decide)))
              (by decide)) (by decide),
            hsm.1, by wram_simp [prefixCount_succ, hc'],
            by wram_simp [hz1T0], by wram_simp [hz1T1], hsm.2⟩, by wram_simp⟩
        · have hc' : population L m ≠ k := hc
          have hsm := hstepMem (2 ^ L) (by rw [ite_eq_right hc'])
          exact ⟨⟨holdsPows_set (holdsPows_write (holdsPows_set hz1p (by decide))) (by decide),
            hsm.1, by wram_simp [hz1Val', prefixCount_succ, hc'],
            by wram_simp [hz1T0], by wram_simp [hz1T1], hsm.2⟩, by wram_simp⟩)
      (by rw [hxI]; exact Nat.zero_le _)
      ⟨hp, Modifies.refl _ _, by rw [hxI, prefixCount_zero]; exact hxVal, hxT0, hxT1,
        fun _ hj => by omega⟩
  rw [hxI, Nat.sub_zero] at he
  rw [prefixCount_full] at hyVal
  exact ⟨y, he, hyp, hmod, hyVal, hyT1, htbl⟩

private theorem exec_phase1SqrtCode {f : RectCallFrame} {w C : ℕ} (hw : rectButterflyWidth f ≤ w)
    (hC : C ≤ 2 ^ (10 * f.level)) (z : Data 48) (hzp : HoldsPows f z)
    (hzS : z.regs rS = 0) (hzTmp : z.regs rTmp = 1) (hzTmp2 : z.regs rTmp2 = C + 1)
    (hzT1 : z.regs rT1 = 1) :
    ∃ y, ExecWithin w phase1SqrtCode z y (Nat.sqrt C * 5 + 2) ∧
      y.mem = z.mem ∧ HoldsPows f y ∧ y.regs rS = Nat.sqrt C := by
  set sTarget := Nat.sqrt C
  have h2le10 : 2 ^ (10 * f.level) ≤ 10 ^ (10 * f.level) := two_pow_le_ten_pow _
  have h10_le : 10 ^ (10 * f.level) ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hfit := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  have hsTarget_le : sTarget ≤ 2 ^ (10 * f.level) := (Nat.sqrt_le_self C).trans hC
  let I : Data 48 → Prop := fun st =>
    st.regs rS ≤ sTarget ∧ st.mem = z.mem ∧ HoldsPows f st ∧
    st.regs rTmp = (st.regs rS + 1) * (st.regs rS + 1) ∧
    st.regs rTmp2 = C + 1 ∧ st.regs rT1 = 1
  obtain ⟨y, he, ⟨hsle, hym, hyp, hyTmp, hyTmp2, _⟩, hexit⟩ :=
    ExecWithin.loop_invariant (w := w) (T := 3) (cond := .lt rTmp rTmp2)
      (body := ram[ rS ← rS + rT1; rTmp3 ← rS + rT1; rTmp ← rTmp3 * rTmp3 ])
      I (fun st => sTarget - st.regs rS)
      (fun st ⟨hsle, hsm, hsp, hsTmp, hsTmp2, hsT1⟩ hc => by
        set s := st.regs rS
        have hlt : (s + 1) * (s + 1) ≤ C := by
          dsimp only [Cond.Holds] at hc; rw [hsTmp, hsTmp2] at hc; omega
        have hs1 : s + 1 ≤ sTarget := Nat.le_sqrt.mpr hlt
        have hfsq : Fits w ((s + 1 + 1) * (s + 1 + 1)) := hfit _ (by
          have hss : s * s ≤ C := (Nat.mul_le_mul hsle hsle).trans (Nat.sqrt_le C)
          have : (s + 1 + 1) * (s + 1 + 1) ≤ 4 * (C + 1) := by nlinarith
          omega)
        wram_exec [hsT1, hfit (s + 1) (by omega), hfit (s + 1 + 1) (by omega), hfsq]
        exact ⟨⟨by wram_simp; exact hs1, hsm,
          holdsPows_set (holdsPows_set (holdsPows_set hsp (by decide)) (by decide)) (by decide),
          by wram_simp, by wram_simp [hsTmp2], by wram_simp [hsT1]⟩, by wram_simp; omega⟩)
      ⟨by rw [hzS]; exact Nat.zero_le _, rfl, hzp, by rw [hzS]; exact hzTmp, hzTmp2, hzT1⟩
  have hs_eq : y.regs rS = sTarget := by
    dsimp only [Cond.Holds] at hexit; rw [hyTmp, hyTmp2] at hexit
    by_contra hne
    have hsq : (y.regs rS + 1) * (y.regs rS + 1) ≤ C :=
      (Nat.mul_le_mul (show y.regs rS + 1 ≤ sTarget by omega) (by omega)).trans (Nat.sqrt_le C)
    omega
  rw [hzS, Nat.sub_zero] at he
  exact ⟨y, he, hym, hyp, hs_eq⟩

theorem exec_phase1MaskCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) (hp : HoldsPows f x) :
    ∃ y, ExecWithin w phase1MaskCode x y
        (26 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 32) ∧
      HoldsSession f y ∧
      Modifies (maskBlock f).footprint x.mem y.mem ∧
      ∀ m < 2 ^ (10 * f.level),
        y.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
          if population (10 * f.level) m = f.level then
            prefixCount (10 * f.level) f.level m
          else 2 ^ (10 * f.level) := by
  set L := 10 * f.level
  set C := L.choose f.level
  have h2le10 : 2 ^ L ≤ 10 ^ L := two_pow_le_ten_pow L
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have h10_pos : 1 ≤ 10 ^ L := Nat.pow_pos (by decide)
  have hch_le : C ≤ 2 ^ L := by
    simpa only [prefixCount_full, Cslib.Algorithms.MatrixMultiplication.Schonhage.K] using
      prefixCount_le L f.level (2 ^ L)
  have hfit := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  unfold phase1MaskCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec [fits_const hw (c := 0) (by decide), fits_const hw (c := 1) (by decide),
    fits_const hw (c := 2) (by decide)]
  wram_call (exec_phase1ScanCode hw _
      (holdsPows_set (holdsPows_set (holdsPows_set (holdsPows_set hp (by decide)) (by decide))
        (by decide)) (by decide))
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
    with y1 ⟨hy1p, hy1mod, hy1Val, hy1T1, hy1tbl⟩
  wram_exec [hy1Val, hy1T1, fits_const hw (c := 0) (by decide), fits_const hw (c := 1) (by decide),
    hfit ((10 * f.level).choose f.level + 1)
      (by dsimp only [C, L] at hch_le h2le10 h10_le h10_pos; omega)]
  wram_call (exec_phase1SqrtCode hw hch_le _
      (holdsPows_set (holdsPows_set (holdsPows_set hy1p (by decide)) (by decide)) (by decide))
      (by wram_simp) (by wram_simp) (by wram_simp; rfl) (by wram_simp [hy1T1]))
    with y2 ⟨hy2m, hy2p, hy2S⟩
  wram_exec [hy2S, hfit (Nat.sqrt C * Nat.sqrt C) ((Nat.sqrt_le C).trans (by omega))]
  refine ⟨?_, ⟨holdsPows_set hy2p (by decide), by wram_simp [hy2S, C, L], by wram_simp [C, L]⟩,
    by simpa only [Data.set_mem, hy2m] using hy1mod,
    fun m hm => by simpa only [Data.set_mem, hy2m] using hy1tbl m hm⟩
  have h1 : 2 ^ L * (L * 6 + 15) ≤ 10 ^ L * (L * 6 + 15) := Nat.mul_le_mul_right _ h2le10
  have h2 : Nat.sqrt C * 5 ≤ 10 ^ L * 5 :=
    Nat.mul_le_mul_right _ (((Nat.sqrt_le_self C).trans hch_le).trans h2le10)
  dsimp only [L] at h1 h2 h10_pos ⊢
  nlinarith

/-! ### Unified digit-splitting loop executor -/

/-- Shared accumulator initialization invariant for `decode7InitA` and `decode10InitA`. -/
@[expose] def DecInitBase (L idx : ℕ) (m : ℕ → ℕ) (z : Data 48) : Prop :=
  z.mem = m ∧ z.regs rL = L ∧ z.regs rJ = 0 ∧ z.regs rTmp = idx ∧
  z.regs rWt = 0 ∧ z.regs rMask = 0 ∧ z.regs rBitPow = 1 ∧
  z.regs rI0 = 0 ∧ z.regs rPow3Acc = 1

/-- Unified executor for `decodeLoopCode branch` computing `SplitAcc.decode spec (10 * level) idx`.
Shared by radix-7 packing (`decode7Code`) and radix-10 unpacking (`decode10Code`). -/
theorem exec_decodeLoopCode {f : RectCallFrame} {w Tbranch idx : ℕ}
    (hw : rectButterflyWidth f ≤ w) (spec : SplitSpec) (branch : Code .standard 48)
    (hbase0 : 0 < spec.base) (hbase10 : spec.base ≤ 10)
    (hidx : idx < 10 ^ (10 * f.level))
    (Inv : ℕ → SplitAcc → Data 48 → Prop)
    (hInv_bp : ∀ j st s, Inv j st s → s.regs rBitPow = st.bitPow ∧ st.bitPow = 2 ^ j)
    (hInv_digTmp : ∀ j st s d t, Inv j st s → Inv j st ((s.set rDig d).set rTmp t))
    (hbranch : ∀ (j tmp : ℕ) (st : SplitAcc) (s : Data 48),
      j < 10 * f.level → tmp ≤ idx → Inv j st s →
      s.regs rL = 10 * f.level → s.regs rJ = j →
      s.regs rDig = tmp % spec.base → s.regs rTmp = tmp / spec.base →
      s.regs rT0 = spec.base →
      ∃ z, ExecWithin w branch s z Tbranch ∧ z.mem = s.mem ∧
        z.regs rL = 10 * f.level ∧ z.regs rJ = j ∧
        z.regs rTmp = tmp / spec.base ∧ z.regs rT0 = spec.base ∧
        z.regs rBitPow = st.bitPow ∧ z.regs rT3 = 1 ∧
        Inv (j + 1) (st.apply (spec.delta (tmp % spec.base)))
          ((z.set rBitPow (st.bitPow + st.bitPow)).set rJ (j + 1)))
    (x : Data 48) (hxL : x.regs rL = 10 * f.level) (hxJ : x.regs rJ = 0)
    (hxTmp : x.regs rTmp = idx) (hxT0 : x.regs rT0 = spec.base)
    (hxInv : Inv 0 SplitAcc.init x) :
    ∃ y, ExecWithin w (decodeLoopCode branch) x y (10 * f.level * (Tbranch + 6) + 2) ∧
      y.mem = x.mem ∧ Inv (10 * f.level) (SplitAcc.decode spec (10 * f.level) idx) y := by
  set L := 10 * f.level
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hL_le : L ≤ 10 ^ L := ten_mul_le_ten_pow f.level
  have hfit := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  have hbase_ne0 : spec.base ≠ 0 := Nat.ne_of_gt hbase0
  let P : ℕ → Data 48 → Prop := fun j s =>
    ∃ tmp st, tmp ≤ idx ∧ s.mem = x.mem ∧ s.regs rL = L ∧ s.regs rTmp = tmp ∧
      s.regs rT0 = spec.base ∧ Inv j st s ∧
      SplitAcc.loop spec (L - j) tmp st = SplitAcc.decode spec L idx
  obtain ⟨y, he, ⟨tmp, st, _, hym, _, _, _, hInvY, hloopEq⟩, _⟩ :=
    ExecWithin.loop_count (w := w) (T := Tbranch + 4) (N := L) (index := rJ) (limit := rL)
      (body := ram[
        rDig ← rTmp % rT0; rTmp ← rTmp / rT0; ⟪branch⟫;
        rBitPow ← rBitPow + rBitPow; rJ ← rJ + rT3 ]) P
      (fun _ ⟨_, _, _, _, hL, _, _, _, _⟩ => hL)
      (fun s hI hjlt => by
        set j := s.regs rJ
        have hsJ : s.regs rJ = j := rfl
        rcases hI with ⟨tmp, st, htle, hsm, hsL, hsTmp, hsT0, hInv, hloopEq⟩
        have hbp := hInv_bp j st s hInv
        have h2j : 2 ^ j ≤ 10 ^ L :=
          (Nat.pow_le_pow_right (by decide) hjlt.le).trans (two_pow_le_ten_pow L)
        have hmod_lt : tmp % spec.base < spec.base := Nat.mod_lt _ hbase0
        have hdiv_le : tmp / spec.base ≤ tmp := Nat.div_le_self _ _
        have hloopNext : SplitAcc.loop spec (L - (j + 1)) (tmp / spec.base)
            (st.apply (spec.delta (tmp % spec.base))) = SplitAcc.decode spec L idx := by
          rw [show L - j = (L - (j + 1)) + 1 by omega, SplitAcc.loop] at hloopEq
          exact hloopEq
        refine (WP.seq ?_).exists_execWithin
        wram_exec [hsTmp, hsT0, hbase_ne0, hfit (tmp % spec.base) (by omega),
          hfit (tmp / spec.base) (by omega)]
        wram_call (hbranch j tmp st _ hjlt htle (hInv_digTmp j st s _ _ hInv)
          (by wram_simp [hsL]) (by wram_simp [hsJ]) (by wram_simp) (by wram_simp)
          (by wram_simp [hsT0]))
          with z1 ⟨hz1m, hz1L, hz1J, hz1Tmp, hz1T0, hz1BP, hz1T3, hz1Inv⟩
        wram_exec [hz1BP, hfit (st.bitPow + st.bitPow) (by omega), hz1J, hz1T3,
          hfit (j + 1) (by omega)]
        exact ⟨⟨tmp / spec.base, st.apply (spec.delta (tmp % spec.base)), hdiv_le.trans htle,
          by wram_simp [hz1m, hsm], by wram_simp [hz1L], by wram_simp [hz1Tmp],
          by wram_simp [hz1T0], hz1Inv, hloopNext⟩, by wram_simp⟩)
      (by rw [hxJ]; exact Nat.zero_le _)
      ⟨idx, SplitAcc.init, le_rfl, rfl, hxL, hxTmp, hxT0, by rwa [hxJ],
        by rw [hxJ, Nat.sub_zero]; rfl⟩
  rw [hxJ, Nat.sub_zero] at he
  rw [Nat.sub_self, SplitAcc.loop] at hloopEq
  exact ⟨y, by unfold decodeLoopCode; simpa only [show Tbranch + 4 + 2 = Tbranch + 6 by omega]
    using he, hym, hloopEq ▸ hInvY⟩

/-! ### Shared packing/unpacking arithmetic fit helpers -/

theorem mat_nd_le_space {n d k : ℕ} (hd : d ≤ 4 ^ k) :
    n * d ≤ rectButterflySpace n k := by
  have h1 : n * d ≤ n * 4 ^ k := Nat.mul_le_mul_left n hd
  have h2 : 1 * (n * 4 ^ k) ≤ 3 * (n * 4 ^ k) := Nat.mul_le_mul_right _ (by decide)
  have h3 : 3 * (n * 4 ^ k) = 3 * n * 4 ^ k := by ring
  wram_omega [h1, h2, h3]

theorem fits_mat_entry {f : RectCallFrame} {w ptr rows cols i j : ℕ}
    (hw : rectButterflyWidth f ≤ w) (hptr : ptr + rows * cols ≤ widthEnv f)
    (hi : i < rows) (hj : j < cols) :
    i * cols + j < rows * cols ∧ Fits w (i * cols) ∧ Fits w (i * cols + j) ∧
    Fits w (ptr + (i * cols + j)) := by
  have hlt : i * cols + j < rows * cols := by stride_omega [hi, hj]
  exact ⟨hlt, fits_of_le_widthEnv hw (by omega), fits_of_le_widthEnv hw (by omega),
    fits_of_le_widthEnv hw (by omega)⟩

theorem fits_maskTbl_addr {f : RectCallFrame} {w mask : ℕ}
    (hw : rectButterflyWidth f ≤ w) (hmask : mask < 2 ^ (10 * f.level)) :
    Fits w (f.scratchPtr + 3 * 10 ^ (10 * f.level) + mask) := by
  have hsc_le := (le_widthEnv_basic f).1
  have h2le10 := two_pow_le_ten_pow (10 * f.level)
  exact fits_of_le_widthEnv hw (by omega)

theorem maskTbl_read_eq {f : RectCallFrame} {mem : ℕ → ℕ} {wt mask : ℕ}
    (hpop : population (10 * f.level) mask = wt) (hwt : wt = f.level)
    (hmask : mask < 2 ^ (10 * f.level))
    (hmt : ∀ m < 2 ^ (10 * f.level), mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
      if population (10 * f.level) m = f.level then prefixCount (10 * f.level) f.level m
      else 2 ^ (10 * f.level)) :
    mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + mask) =
      prefixCount (10 * f.level) f.level mask := by
  rw [hmt mask hmask]; simp only [hpop, hwt, ↓reduceIte]

theorem packLookup_prefix_fits {f : RectCallFrame} {w mask wt pow3 idx0 : ℕ}
    (hw : rectButterflyWidth f ≤ w) (hwt : wt = f.level)
    (hp3 : pow3 = 3 ^ (10 * f.level - wt)) (hi0 : idx0 < pow3)
    (hmr : prefixCount (10 * f.level) f.level mask <
      Nat.sqrt ((10 * f.level).choose f.level) * Nat.sqrt ((10 * f.level).choose f.level)) :
    let s := Nat.sqrt ((10 * f.level).choose f.level)
    let p := 3 ^ (9 * f.level)
    let mr := prefixCount (10 * f.level) f.level mask
    s ≠ 0 ∧ Fits w (mr / s) ∧ Fits w (mr % s) ∧
    Fits w (mr / s * p) ∧ Fits w (mr % s * p) ∧
    Fits w (mr / s * p + idx0) ∧ Fits w (mr % s * p + idx0) := by
  intro s p mr
  set L := 10 * f.level
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have h2le10 : 2 ^ L ≤ 10 ^ L := two_pow_le_ten_pow L
  have h3le10 : p ≤ 10 ^ L := three_pow_nine_le_ten_pow f.level
  have hi0_lt : idx0 < p := by
    rw [hp3, show L - wt = 9 * f.level by dsimp only [L]; omega] at hi0; exact hi0
  have hs_pos : 0 < s := Nat.sqrt_pos.mpr (Nat.choose_pos (by omega))
  have hs_le_2L : s ≤ 2 ^ L := by
    have hsq : s * s ≤ (10 * f.level).choose f.level := Nat.sqrt_le _
    have hch : (10 * f.level).choose f.level ≤ 2 ^ L := by
      simpa only [prefixCount_full, Cslib.Algorithms.MatrixMultiplication.Schonhage.K] using
        prefixCount_le L f.level (2 ^ L)
    have : s ≤ s * s := Nat.le_mul_of_pos_right s hs_pos
    omega
  have hu_lt : mr / s < s := Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hmr)
  have hv_lt : mr % s < s := Nat.mod_lt _ hs_pos
  have hsp_le : s * p ≤ 10 ^ L :=
    (rectMMBlockSize_le_ten_pow f.level).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hup_le : mr / s * p ≤ 10 ^ L := (Nat.mul_le_mul_right p hu_lt.le).trans hsp_le
  have hvp_le : mr % s * p ≤ 10 ^ L := (Nat.mul_le_mul_right p hv_lt.le).trans hsp_le
  exact ⟨Nat.ne_of_gt hs_pos,
    fits_of_le_widthEnv hw (by omega), fits_of_le_widthEnv hw (by omega),
    fits_of_le_widthEnv hw (by omega), fits_of_le_widthEnv hw (by omega),
    fits_of_le_widthEnv hw (by omega), fits_of_le_widthEnv hw (by omega)⟩

/-! ### Phases 2–3: Radix-7 decode and left/right matrix packing -/

private theorem preserves_decode7Code :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 27 → decode7Code.Preserves r := by decide

private theorem preserves_packLookupCode (useMod : Bool) :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 27 → (packLookupCode useMod).Preserves r := by
  cases useMod <;> decide

/-- Loop invariant predicate for `decode7Code`. -/
private def Split7Inv (j : ℕ) (d : SplitAcc) (s : Data 48) : Prop :=
  s.regs rWt = d.wt ∧ s.regs rMask = d.mask ∧ s.regs rBitPow = d.bitPow ∧
  s.regs rI0 = d.a ∧ s.regs rPow3Acc = d.powA ∧ s.regs rQ = d.b ∧ s.regs rPow4Acc = d.powB ∧
  s.regs rT1 = 3 ∧ s.regs rT2 = 4 ∧ s.regs rT3 = 1 ∧
  d.wt ≤ j ∧ d.mask < 2 ^ j ∧ d.bitPow = 2 ^ j ∧
  d.powA = 3 ^ (j - d.wt) ∧ d.a < d.powA ∧ d.powB = 4 ^ d.wt ∧ d.b < d.powB

private theorem split7Step_props {j dig : ℕ} {d : SplitAcc} (hdig : dig < 7)
    (hwtLe : d.wt ≤ j) (hmaskLt : d.mask < 2 ^ j) (hbpEq : d.bitPow = 2 ^ j)
    (hp3Eq : d.powA = 3 ^ (j - d.wt)) (hi0Lt : d.a < d.powA)
    (hp4Eq : d.powB = 4 ^ d.wt) (hqLt : d.b < d.powB) :
    let d' := d.apply (split7.delta dig)
    d'.bitPow = d.bitPow + d.bitPow ∧
    d'.wt ≤ j + 1 ∧ d'.mask < 2 ^ (j + 1) ∧ d'.bitPow = 2 ^ (j + 1) ∧
    d'.powA = 3 ^ (j + 1 - d'.wt) ∧ d'.a < d'.powA ∧ d'.powB = 4 ^ d'.wt ∧ d'.b < d'.powB := by
  dsimp only [split7]
  by_cases hlt : dig < 3
  · simp only [hlt, ↓reduceIte, SplitAcc.apply, Nat.add_zero, Nat.zero_mul, Nat.mul_one]
    have hmul : dig * d.powA ≤ 2 * d.powA := Nat.mul_le_mul_right _ (by omega)
    refine ⟨by ring, by omega, by rw [Nat.pow_succ]; omega, by rw [hbpEq, Nat.pow_succ],
      by rw [hp3Eq, show j + 1 - d.wt = (j - d.wt) + 1 by omega, Nat.pow_succ],
      by omega, hp4Eq, hqLt⟩
  · simp only [hlt, ↓reduceIte, SplitAcc.apply, Nat.add_zero, Nat.zero_mul, Nat.one_mul,
      Nat.mul_one]
    have hmul : (dig - 3) * d.powB ≤ 3 * d.powB := Nat.mul_le_mul_right _ (by omega)
    refine ⟨by ring, by omega, by rw [Nat.pow_succ]; omega, by rw [hbpEq, Nat.pow_succ],
      by rw [hp3Eq, show j + 1 - (d.wt + 1) = j - d.wt by omega],
      hi0Lt, by rw [hp4Eq, Nat.pow_succ], by omega⟩

private theorem exec_decode7BranchCode {f : RectCallFrame} {w j dig : ℕ} {d : SplitAcc}
    (hw : rectButterflyWidth f ≤ w) (hjlt : j < 10 * f.level) (hdig : dig < 7)
    (x : Data 48) (hInv : Split7Inv j d x) (hxDig : x.regs rDig = dig) :
    ∃ z, ExecWithin w decode7BranchCode x z 8 ∧ z.mem = x.mem ∧
      z.regs rL = x.regs rL ∧ z.regs rJ = x.regs rJ ∧
      z.regs rTmp = x.regs rTmp ∧ z.regs rT0 = x.regs rT0 ∧
      z.regs rBitPow = d.bitPow ∧ z.regs rT3 = 1 ∧
      Split7Inv (j + 1) (d.apply (split7.delta dig))
        ((z.set rBitPow (d.bitPow + d.bitPow)).set rJ (j + 1)) := by
  set L := 10 * f.level
  rcases hInv with ⟨hxWt, hxMask, hxBP, hxI0, hxP3, hxQ, hxP4, hxT1, hxT2, hxT3,
    hwtLe, hmaskLt, hbpEq, hp3Eq, hi0Lt, hp4Eq, hqLt⟩
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hL_le : L ≤ 10 ^ L := ten_mul_le_ten_pow f.level
  have hfit := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  have h2j : 2 ^ j ≤ 10 ^ L := pow_le_ten_pow_of_le (by decide) (by decide) (by omega)
  have h3j : 3 ^ (j - d.wt) ≤ 10 ^ L := pow_le_ten_pow_of_le (by decide) (by decide) (by omega)
  have h4j : 4 ^ d.wt ≤ 10 ^ L := pow_le_ten_pow_of_le (by decide) (by decide) (by omega)
  have hdp := split7Step_props hdig hwtLe hmaskLt hbpEq hp3Eq hi0Lt hp4Eq hqLt
  dsimp only [Split7Inv] at *
  by_cases hlt : dig < 3
  · have hdig_p3 : dig * d.powA ≤ 2 * 10 ^ L := Nat.mul_le_mul (by omega) (hp3Eq ▸ h3j)
    have hi0_le : d.a < 10 ^ L := lt_of_lt_of_le hi0Lt (hp3Eq ▸ h3j)
    wram_exec [decode7BranchCode, hxDig, hxT1, hlt, hxP3, hxI0, hfit (dig * d.powA) (by omega),
      hfit (d.a + dig * d.powA) (by omega), hfit (d.powA * 3) (by rw [hp3Eq]; omega)]
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hxBP],
      by wram_simp [hxT3], ?_⟩
    simp only [split7, hlt, ↓reduceIte, SplitAcc.apply, Nat.add_zero, Nat.zero_mul, Nat.mul_one]
    exact ⟨by wram_simp [hxWt], by wram_simp [hxMask], by wram_simp; ring, by wram_simp,
      by wram_simp, by wram_simp [hxQ], by wram_simp [hxP4], by wram_simp [hxT1],
      by wram_simp [hxT2], by wram_simp [hxT3],
      by simpa only [split7, hlt, ↓reduceIte, SplitAcc.apply, Nat.add_zero, Nat.zero_mul,
        Nat.mul_one] using hdp.2⟩
  · have hdig_p4 : (dig - 3) * d.powB ≤ 3 * 10 ^ L := Nat.mul_le_mul (by omega) (hp4Eq ▸ h4j)
    have hq_le : d.b < 10 ^ L := lt_of_lt_of_le hqLt (hp4Eq ▸ h4j)
    wram_exec [decode7BranchCode, hxDig, hxT1, hlt, hxWt, hxT3, hxMask, hxBP, hxP4, hxQ, hxT2,
      hfit (d.wt + 1) (by omega), hfit (d.mask + d.bitPow) (by omega), hfit (dig - 3) (by omega),
      hfit ((dig - 3) * d.powB) (by omega), hfit (d.b + (dig - 3) * d.powB) (by omega),
      hfit (d.powB * 4) (by rw [hp4Eq]; omega)]
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hxBP],
      by wram_simp [hxT3], ?_⟩
    simp only [split7, hlt, ↓reduceIte, SplitAcc.apply, Nat.add_zero, Nat.zero_mul, Nat.one_mul,
      Nat.mul_one]
    exact ⟨by wram_simp, by wram_simp, by wram_simp; ring, by wram_simp [hxI0],
      by wram_simp [hxP3], by wram_simp, by wram_simp, by wram_simp [hxT1],
      by wram_simp [hxT2], by wram_simp [hxT3],
      by simpa only [split7, hlt, ↓reduceIte, SplitAcc.apply, Nat.add_zero, Nat.zero_mul,
        Nat.one_mul, Nat.mul_one] using hdp.2⟩

private theorem exec_decode7Code {f : RectCallFrame} {w idx : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) (hs : HoldsSession f x)
    (hidx : idx < 7 ^ (10 * f.level)) (hxI : x.regs rI = idx) :
    ∃ y, ExecWithin w decode7Code x y (16 * (10 * f.level) + 18) ∧
      y.mem = x.mem ∧ HoldsSession f y ∧ y.regs rI = idx ∧
      y.regs rWt = (SplitAcc.decode split7 (10 * f.level) idx).wt ∧
      y.regs rMask = (SplitAcc.decode split7 (10 * f.level) idx).mask ∧
      y.regs rI0 = (SplitAcc.decode split7 (10 * f.level) idx).a ∧
      y.regs rQ = (SplitAcc.decode split7 (10 * f.level) idx).b := by
  set L := 10 * f.level
  have hidx10 : idx < 10 ^ L := lt_of_lt_of_le hidx (seven_pow_le_ten_pow L)
  have hfc := fun (c : ℕ) (hc : c ≤ 64) => fits_const hw hc
  have hinitA : ∃ z1, ExecWithin w decode7InitA x z1 7 ∧ DecInitBase L idx x.mem z1 := by
    wram_exec [decode7InitA, hxI, hfc 0 (by decide), hfc 1 (by decide)]
    exact ⟨rfl, by wram_simp [hs.rL_eq, L], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨z1, hz1, hz1B⟩ := hinitA
  have hinitB : ∃ z2, ExecWithin w decode7InitB z1 z2 6 ∧ DecInitBase L idx x.mem z2 ∧
      z2.regs rQ = 0 ∧ z2.regs rPow4Acc = 1 ∧ z2.regs rT0 = 7 ∧
      z2.regs rT1 = 3 ∧ z2.regs rT2 = 4 ∧ z2.regs rT3 = 1 := by
    rcases hz1B with ⟨hm, hL, hJ, hTmp, hWt, hMask, hBP, hI0, hP3⟩
    wram_exec [decode7InitB, hfc 0 (by decide), hfc 1 (by decide), hfc 3 (by decide),
      hfc 4 (by decide), hfc 7 (by decide)]
    exact ⟨⟨hm, by wram_simp [hL], by wram_simp [hJ], by wram_simp [hTmp], by wram_simp [hWt],
      by wram_simp [hMask], by wram_simp [hBP], by wram_simp [hI0], by wram_simp [hP3]⟩,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨z2, hz2, ⟨hz2m, hz2L, hz2J, hz2Tmp, hz2Wt, hz2Mask, hz2BP, hz2I0, hz2P3⟩,
    hz2Q, hz2P4, hz2T0, hz2T1, hz2T2, hz2T3⟩ := hinitB
  obtain ⟨y, hy, hym, hyInv⟩ := exec_decodeLoopCode hw split7 decode7BranchCode
    (by decide) (by decide) hidx10 Split7Inv
    (fun _ _ _ h => ⟨h.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    (fun _ _ _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hrest⟩ =>
      ⟨by wram_simp [h1], by wram_simp [h2], by wram_simp [h3], by wram_simp [h4],
       by wram_simp [h5], by wram_simp [h6], by wram_simp [h7], by wram_simp [h8],
       by wram_simp [h9], by wram_simp [h10], hrest⟩)
    (fun j tmp st s hjlt _ hInv hsL hsJ hsDig hsTmp hsT0 => by
      obtain ⟨z, hz, hzm, hzL, hzJ, hzTmp, hzT0, hzBP, hzT3, hzInv⟩ :=
        exec_decode7BranchCode hw hjlt (Nat.mod_lt _ (by decide)) s hInv hsDig
      exact ⟨z, hz, hzm, hzL.trans hsL, hzJ.trans hsJ, hzTmp.trans hsTmp, hzT0.trans hsT0,
        hzBP, hzT3, hzInv⟩)
    z2 hz2L hz2J hz2Tmp hz2T0
    ⟨hz2Wt, hz2Mask, hz2BP, hz2I0, hz2P3, hz2Q, hz2P4, hz2T1, hz2T2, hz2T3,
      le_rfl, Nat.zero_lt_one, rfl, rfl, Nat.zero_lt_one, rfl, Nat.zero_lt_one⟩
  have he : ExecWithin w decode7Code x y (16 * L + 18) := (hz1.seq (hz2.seq hy)).mono (by omega)
  exact ⟨y, he, hym.trans hz2m,
    holdsSession_of_eq hs (fun r hr1 hr2 => ExecWithin.regs_eq he
      (preserves_decode7Code r hr1 (by omega))),
    by rw [ExecWithin.regs_eq he (preserves_decode7Code rI (by decide) (by decide)), hxI],
    hyInv.1, hyInv.2.1, hyInv.2.2.2.1, hyInv.2.2.2.2.2.1⟩

private theorem exec_packLookup_block1 {w : ℕ} (useMod : Bool) {mr s : ℕ} (hs_ne0 : s ≠ 0)
    (hfdiv : Fits w (mr / s)) (hfmod : Fits w (mr % s))
    (z : Data 48) (hzt : z.regs rTmp = mr) (hzs : z.regs rS = s) :
    ∃ z', ExecWithin w
      (if useMod then ram[rTmp2 ← rTmp % rS] else ram[rTmp2 ← rTmp / rS]) z z' 1 ∧
      z' = z.set rTmp2 (if useMod then mr % s else mr / s) := by
  have _ := hs_ne0
  cases useMod
  · simp only [Bool.false_eq_true, ↓reduceIte]; wram_exec [hzt, hzs, hs_ne0, hfdiv]; rfl
  · simp only [↓reduceIte]; wram_exec [hzt, hzs, hs_ne0, hfmod]; rfl

private theorem exec_packLookup_block2 {f : RectCallFrame} {w pos q : ℕ} (useMod : Bool)
    (hw : rectButterflyWidth f ≤ w) (hd : f.d ≤ 4 ^ f.level) (hpos : pos < f.n) (hq : q < f.d)
    (z : Data 48) (hzpos : z.regs rTmp2 = pos) (hzq : z.regs rQ = q)
    (hzn : z.regs rN = f.n) (hzd : z.regs rD = f.d)
    (hzl : z.regs rLeftPtr = f.leftPtr) (hzr : z.regs rRightPtr = f.rightPtr) :
    ∃ z', ExecWithin w
      (if useMod then ram[rAddr ← rQ * rN; rAddr ← rAddr + rTmp2; rAddr ← rRightPtr + rAddr]
       else ram[rAddr ← rTmp2 * rD; rAddr ← rAddr + rQ; rAddr ← rLeftPtr + rAddr]) z z' 3 ∧
      z'.mem = z.mem ∧
      z'.regs rAddr =
        (if useMod then f.rightPtr + q * f.n + pos else f.leftPtr + pos * f.d + q) := by
  have hptr : (if useMod then f.rightPtr else f.leftPtr) + f.n * f.d ≤ widthEnv f := by
    have := mat_nd_le_space (n := f.n) (k := f.level) hd
    cases useMod <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> wram_omega [this]
  cases useMod
  · simp only [Bool.false_eq_true, ↓reduceIte] at hptr ⊢
    obtain ⟨_, hfid, hfidq, hfladdr⟩ := fits_mat_entry hw hptr hpos hq
    wram_exec [hzpos, hzd, hfid, hzq, hfidq, hzl, hfladdr]
    exact ⟨rfl, by wram_simp; omega⟩
  · simp only [↓reduceIte] at hptr ⊢
    have hptrR : f.rightPtr + f.d * f.n ≤ widthEnv f := by
      simpa only [Nat.mul_comm f.d f.n] using hptr
    obtain ⟨_, hfqn, hfqnj, hfraddr⟩ := fits_mat_entry hw hptrR hq hpos
    wram_exec [hzq, hzn, hfqn, hzpos, hfqnj, hzr, hfraddr]
    exact ⟨rfl, by wram_simp; omega⟩

private theorem exec_packLookupCode {f : RectCallFrame} {w idx : ℕ} (useMod : Bool)
    (M : Fin f.n → Fin f.d → ℤ) (x : Data 48) (hw : rectButterflyWidth f ≤ w)
    (hd : f.d ≤ 4 ^ f.level) (hs : HoldsSession f x)
    (hxWt : x.regs rWt = (SplitAcc.decode split7 (10 * f.level) idx).wt)
    (hxMask : x.regs rMask = (SplitAcc.decode split7 (10 * f.level) idx).mask)
    (hxI0 : x.regs rI0 = (SplitAcc.decode split7 (10 * f.level) idx).a)
    (hxQ : x.regs rQ = (SplitAcc.decode split7 (10 * f.level) idx).b)
    (hM : ∀ (pos : Fin f.n) (q : Fin f.d),
      x.mem (if useMod then f.rightPtr + q.val * f.n + pos.val
             else f.leftPtr + pos.val * f.d + q.val) = Signed.encode (M pos q))
    (hmt : ∀ m < 2 ^ (10 * f.level),
      x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
        if population (10 * f.level) m = f.level then
          prefixCount (10 * f.level) f.level m
        else 2 ^ (10 * f.level)) :
    ∃ y, ExecWithin w (packLookupCode useMod) x y 20 ∧
      y.mem = x.mem ∧ HoldsSession f y ∧ y.regs rI = x.regs rI ∧
      y.regs rVal = Signed.encode
        (BandDigits.bandValue (10 * f.level) f.level f.n 0 useMod (matOfFin M) idx) := by
  set L := 10 * f.level
  set s := Nat.sqrt ((10 * f.level).choose f.level)
  set p := 3 ^ (9 * f.level)
  set dec := SplitAcc.decode split7 L idx
  have hdecP := decode_split7_eq_parts L idx
  simp only at hdecP
  have hfit0 : Fits w 0 := fits_const hw (by decide)
  have hfmta : Fits w (f.scratchPtr + 3 * 10 ^ (10 * f.level) + dec.mask) :=
    fits_maskTbl_addr hw hdecP.2.2.2.2.1
  have hcore : ∃ y, ExecWithin w (packLookupCode useMod) x y 20 ∧ y.mem = x.mem ∧
      y.regs rVal = Signed.encode
        (BandDigits.bandValue L f.level f.n 0 useMod (matOfFin M) idx) := by
    rw [bandValue_eq_of_decode_split7]
    dsimp only
    by_cases hwt : dec.wt = f.level
    · have hmt_eq : x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + dec.mask) =
          prefixCount (10 * f.level) f.level dec.mask :=
        maskTbl_read_eq hdecP.2.2.2.1.symm hwt hdecP.2.2.2.2.1 hmt
      by_cases hmr : prefixCount (10 * f.level) f.level dec.mask < s * s
      · obtain ⟨hs_ne0, hfdiv, hfmod, hfup, hfvp, hfi, hfj⟩ :=
          packLookup_prefix_fits hw hwt hdecP.2.2.2.2.2.2.1 hdecP.2.2.2.2.2.2.2.1 hmr
        let bIdx := if useMod then prefixCount (10 * f.level) f.level dec.mask % s
          else prefixCount (10 * f.level) f.level dec.mask / s
        let pos := bIdx * p + dec.a
        have hfbp : Fits w (bIdx * p) := by cases useMod <;> assumption
        have hfpos : Fits w pos := by cases useMod <;> assumption
        have hfbp' : Fits w (bIdx * 3 ^ (9 * f.level)) := hfbp
        have hfpos' : Fits w (bIdx * 3 ^ (9 * f.level) + dec.a) := hfpos
        have hpos_eq : bIdx * 3 ^ (9 * f.level) + dec.a = pos := rfl
        have hbIdx_eq : (if useMod = true then
            prefixCount (10 * f.level) f.level dec.mask % ((10 * f.level).choose f.level).sqrt
          else prefixCount (10 * f.level) f.level dec.mask / ((10 * f.level).choose f.level).sqrt) =
            bIdx := rfl
        unfold packLookupCode
        refine (WP.seq ?_).exists_execWithin
        wram_exec [hfit0, hxWt, hs.args.2.2.1, hwt, hs.rMaskTbl_eq, hxMask, hfmta, hmt_eq,
          hs.rS2_eq, hmr]
        wram_call (exec_packLookup_block1 useMod hs_ne0 hfdiv hfmod _ (by wram_simp)
          (by wram_simp [hs.rS_eq, s])) with z1 hz1
        subst hz1
        by_cases hpos : pos < f.n
        · by_cases hq : dec.b < f.d
          · wram_exec [hbIdx_eq, hs.rPow3_eq, hfbp', hxI0, hfpos', hs.args.1, hpos_eq, hpos,
              hxQ, hs.args.2.1, hq]
            wram_call (exec_packLookup_block2 useMod hw hd hpos hq _
              (by wram_simp [hbIdx_eq, pos, p])
              (by wram_simp [hxQ]) (by wram_simp [hs.args.1]) (by wram_simp [hs.args.2.1])
              (by wram_simp [hs.args.2.2.2.1]) (by wram_simp [hs.args.2.2.2.2.1]))
              with z2 ⟨hz2m, hz2a⟩
            have hz2_eq := hz2m.symm ▸ hM ⟨pos, hpos⟩ ⟨dec.b, hq⟩
            wram_exec [hz2a, hz2_eq]
            refine ⟨hz2m, ?_⟩
            wram_simp
            change Signed.encode (M ⟨pos, hpos⟩ ⟨dec.b, hq⟩) = Signed.encode
              (if dec.wt = f.level ∧ prefixCount (10 * f.level) f.level dec.mask < s * s then
                if hpos' : pos < f.n then if hq' : dec.b < f.d then M ⟨pos, hpos'⟩ ⟨dec.b, hq'⟩
                else 0 else 0 else 0)
            simp only [hwt, hmr, hpos, hq, and_self, ↓reduceIte, ↓reduceDIte]
          · wram_exec [hbIdx_eq, hs.rPow3_eq, hfbp', hxI0, hfpos', hs.args.1, hpos_eq, hpos,
              hxQ, hs.args.2.1, hq]
            refine ⟨rfl, ?_⟩
            wram_simp
            change Signed.encode 0 = Signed.encode
              (if dec.wt = f.level ∧ prefixCount (10 * f.level) f.level dec.mask < s * s then
                if hpos' : pos < f.n then if hq' : dec.b < f.d then M ⟨pos, hpos'⟩ ⟨dec.b, hq'⟩
                else 0 else 0 else 0)
            simp only [hwt, hmr, hpos, hq, and_self, ↓reduceIte, ↓reduceDIte]
        · wram_exec [hbIdx_eq, hs.rPow3_eq, hfbp', hxI0, hfpos', hs.args.1, hpos_eq, hpos]
          refine ⟨rfl, ?_⟩
          wram_simp
          change Signed.encode 0 = Signed.encode
            (if dec.wt = f.level ∧ prefixCount (10 * f.level) f.level dec.mask < s * s then
              if hpos' : pos < f.n then if hq' : dec.b < f.d then M ⟨pos, hpos'⟩ ⟨dec.b, hq'⟩
              else 0 else 0 else 0)
          simp only [hwt, hmr, hpos, and_self, ↓reduceIte, ↓reduceDIte]
      · wram_exec [packLookupCode, hfit0, hxWt, hs.args.2.2.1, hwt, hs.rMaskTbl_eq, hxMask,
          hfmta, hmt_eq, hs.rS2_eq, hmr]
        refine ⟨rfl, ?_⟩
        wram_simp
        change Signed.encode 0 = Signed.encode
          (if dec.wt = f.level ∧ prefixCount (10 * f.level) f.level dec.mask < s * s then _ else 0)
        simp only [hmr, and_false, ↓reduceIte]
    · wram_exec [packLookupCode, hfit0, hxWt, hs.args.2.2.1, hwt]
      refine ⟨rfl, ?_⟩
      wram_simp
      change Signed.encode 0 =
        Signed.encode (if dec.wt = f.level ∧ prefixCount L f.level dec.mask < s * s then _ else 0)
      simp only [hwt, false_and, ↓reduceIte]
  obtain ⟨y, he, hym, hyVal⟩ := hcore
  exact ⟨y, he, hym,
    holdsSession_of_eq hs (fun r hr1 hr2 => ExecWithin.regs_eq he
      (preserves_packLookupCode useMod r hr1 (by omega))),
    ExecWithin.regs_eq he (preserves_packLookupCode useMod rI (by decide) (by decide)),
    hyVal⟩

private theorem exec_packPhase_loop {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (lookupCode : Code .standard 48) (bufReg : Fin 48) (bufBase : ℕ) (bufBlk : Block)
    (packFn : ℕ → ℤ) (x : Data 48) (hs : HoldsSession f x)
    (hbufReg : ∀ s : Data 48, HoldsSession f s → s.regs bufReg = bufBase)
    (hbufMem : ∀ idx < 10 ^ (10 * f.level), bufBase + idx ∈ bufBlk.footprint)
    (hbufRange : bufBase + 10 ^ (10 * f.level) ≤ widthEnv f)
    (hpres : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 26 →
      (ram[ rI ← #0;
        while rI < rPow7 do [
          ⟪decode7Code⟫;
          ⟪lookupCode⟫;
          rAddr ← bufReg + rI;
          *rAddr ← rVal;
          rT3 ← #1;
          rI ← rI + rT3 ] ] : Code .standard 48).Preserves r)
    (hlookup : ∀ (idx : ℕ) (z1 : Data 48), idx < 7 ^ (10 * f.level) → HoldsSession f z1 →
      Modifies bufBlk.footprint x.mem z1.mem →
      z1.regs rWt = (SplitAcc.decode split7 (10 * f.level) idx).wt →
      z1.regs rMask = (SplitAcc.decode split7 (10 * f.level) idx).mask →
      z1.regs rI0 = (SplitAcc.decode split7 (10 * f.level) idx).a →
      z1.regs rQ = (SplitAcc.decode split7 (10 * f.level) idx).b →
      ∃ z2, ExecWithin w lookupCode z1 z2 20 ∧ z2.mem = z1.mem ∧ HoldsSession f z2 ∧
        z2.regs rI = z1.regs rI ∧ z2.regs rVal = Signed.encode (packFn idx)) :
    ∃ y, ExecWithin w
        ram[ rI ← #0;
          while rI < rPow7 do [
            ⟪decode7Code⟫;
            ⟪lookupCode⟫;
            rAddr ← bufReg + rI;
            *rAddr ← rVal;
            rT3 ← #1;
            rI ← rI + rT3 ] ] x y
        (60 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      HoldsSession f y ∧ Modifies bufBlk.footprint x.mem y.mem ∧
      ∀ idx < 7 ^ (10 * f.level), y.mem (bufBase + idx) = Signed.encode (packFn idx) := by
  set L := 10 * f.level
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have h7le10 : 7 ^ L ≤ 10 ^ L := seven_pow_le_ten_pow L
  have hfit0 : Fits w 0 := fits_const hw (by decide)
  have hfit1 : Fits w 1 := fits_const hw (by decide)
  have hcore : ∃ y, ExecWithin w
      ram[ rI ← #0;
        while rI < rPow7 do [
          ⟪decode7Code⟫; ⟪lookupCode⟫; rAddr ← bufReg + rI; *rAddr ← rVal;
          rT3 ← #1; rI ← rI + rT3 ] ] x y (60 * (L + 1) * 10 ^ L + 20) ∧
      Modifies bufBlk.footprint x.mem y.mem ∧
      ∀ idx < 7 ^ L, y.mem (bufBase + idx) = Signed.encode (packFn idx) := by
    refine (WP.seq ?_).exists_execWithin
    wram_exec [hfit0]
    let P : ℕ → Data 48 → Prop := fun idx st =>
      HoldsSession f st ∧ Modifies bufBlk.footprint x.mem st.mem ∧
      ∀ j < idx, st.mem (bufBase + j) = Signed.encode (packFn j)
    wram_call (ExecWithin.loop_count (w := w) (T := 16 * L + 42) (N := 7 ^ L)
        (index := rI) (limit := rPow7) P (fun _ h => h.1.rPow7_eq)
        (fun st hI hidxlt => by
          set idx := st.regs rI
          rcases hI with ⟨hss, hmod, hbuf⟩
          have hidx10 : idx < 10 ^ L := lt_of_lt_of_le hidxlt h7le10
          have hbuf_mem : bufBase + idx ∈ bufBlk.footprint := hbufMem idx hidx10
          refine (WP.seq ?_).exists_execWithin
          wram_call (exec_decode7Code hw st hss hidxlt rfl)
            with z1 ⟨hz1m, hz1s, hz1I, hz1Wt, hz1Mask, hz1I0, hz1Q⟩
          wram_call (hlookup idx z1 hidxlt hz1s (by simpa only [hz1m] using hmod)
            hz1Wt hz1Mask hz1I0 hz1Q) with z2 ⟨hz2m, hz2s, hz2I, hz2Val⟩
          have hz2I' : z2.regs rI = idx := hz2I.trans hz1I
          have hfba : Fits w (bufBase + idx) := fits_of_le_widthEnv hw (by omega)
          have hfidx1 : Fits w (idx + 1) := fits_of_le_widthEnv hw (by omega)
          wram_exec [hbufReg z2 hz2s, hz2I', hz2Val, hfba, hfit1, hfidx1]
          refine ⟨⟨holdsSession_of_eq hz2s (fun r _ hr2 => by
            rw [set_regs_of_le26 (by decide) hr2, set_regs_of_le26 (by decide) hr2,
              Data.write_regs, set_regs_of_le26 (by decide) hr2]), ?_, ?_⟩, by wram_simp⟩
          · intro a ha
            have hne : a ≠ bufBase + idx := fun heq => ha (heq ▸ hbuf_mem)
            wram_simp [hne, hz2m, hz1m]
            exact hmod a ha
          · intro j hj
            by_cases hjeq : j = idx
            · subst hjeq
              wram_simp
            · have hne : bufBase + j ≠ bufBase + idx := by omega
              wram_simp [hne, hz2m, hz1m]
              exact hbuf j (by omega))
        (by
          wram_simp
          exact Nat.zero_le _)
        ⟨holdsSession_set hs (by decide), Modifies.refl _ _, fun _ hj => by wram_simp at hj⟩)
      with y ⟨⟨_, hmod, hbuf⟩, _⟩
    refine ⟨?_, hmod, hbuf⟩
    have h1 : 7 ^ L * (16 * L + 42 + 2) ≤ 10 ^ L * (16 * L + 44) :=
      Nat.mul_le_mul h7le10 (by omega)
    have h2 : 10 ^ L * (16 * L + 44) ≤ 10 ^ L * (60 * (L + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : 10 ^ L * (60 * (L + 1)) = 60 * (L + 1) * 10 ^ L := by ring
    wram_simp
    omega
  obtain ⟨y, he, hmod, hbuf⟩ := hcore
  exact ⟨y, he, holdsSession_of_eq hs (fun r hr1 hr2 => ExecWithin.regs_eq he (hpres r hr1 hr2)),
    hmod, hbuf⟩

theorem exec_phase2PackLeftCode {f : RectCallFrame} {w : ℕ}
    (X : Fin f.n → Fin f.d → ℤ) (x : Data 48) (hw : rectButterflyWidth f ≤ w)
    (hd : f.d ≤ 4 ^ f.level)
    (hdisjLeft : Disjoint (Block.mk f.leftPtr (f.n * f.d)).footprint (scratchBlock f).footprint)
    (hX : ∀ i q, (X i q).natAbs ≤ f.maxAbsLeft ∧
      x.mem (f.leftPtr + i.val * f.d + q.val) = Signed.encode (X i q))
    (hs : HoldsSession f x)
    (hmt : ∀ m < 2 ^ (10 * f.level),
      x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
        if population (10 * f.level) m = f.level then
          prefixCount (10 * f.level) f.level m
        else 2 ^ (10 * f.level)) :
    ∃ y, ExecWithin w phase2PackLeftCode x y
        (60 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      HoldsSession f y ∧ Modifies (buf0Block f).footprint x.mem y.mem ∧
      ∀ idx < 7 ^ (10 * f.level),
        y.mem (f.scratchPtr + idx) = Signed.encode
          (BandDigits.bandValue (10 * f.level) f.level f.n 0 false (matOfFin X) idx) := by
  have hsc_le : f.scratchPtr + 4 * 10 ^ (10 * f.level) ≤ widthEnv f := (le_widthEnv_basic f).1
  exact exec_packPhase_loop hw (packLookupCode false) rBuf0 f.scratchPtr (buf0Block f)
    (BandDigits.bandValue (10 * f.level) f.level f.n 0 false (matOfFin X)) x hs
    (fun _ h => h.rBuf0_eq)
    (fun idx hidx => by simp only [Block.mem_footprint, Block.Owns, buf0Block]; omega)
    (by omega) preserves_phase2PackLeftCode fun idx z1 _ hz1s hmod hz1Wt hz1Mask hz1I0 hz1Q =>
      exec_packLookupCode false X z1 hw hd hz1s hz1Wt hz1Mask hz1I0 hz1Q
        (fun i q => by
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hmod _ (fun hm =>
            Finset.disjoint_left.mp hdisjLeft mat_idx_mem_footprint ((buf_subset_scratch f).1 hm))]
          exact (hX i q).2)
        (fun m hm => by
          rw [hmod _ (by simp only [Block.mem_footprint, Block.Owns, buf0Block]; omega)]
          exact hmt m hm)

theorem exec_phase3PackRightCode {f : RectCallFrame} {w : ℕ}
    (Y : Fin f.d → Fin f.n → ℤ) (x : Data 48) (hw : rectButterflyWidth f ≤ w)
    (hd : f.d ≤ 4 ^ f.level)
    (hdisjRight : Disjoint (Block.mk f.rightPtr (f.d * f.n)).footprint (scratchBlock f).footprint)
    (hY : ∀ q j, (Y q j).natAbs ≤ f.maxAbsRight ∧
      x.mem (f.rightPtr + q.val * f.n + j.val) = Signed.encode (Y q j))
    (hs : HoldsSession f x)
    (hmt : ∀ m < 2 ^ (10 * f.level),
      x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
        if population (10 * f.level) m = f.level then
          prefixCount (10 * f.level) f.level m
        else 2 ^ (10 * f.level)) :
    ∃ y, ExecWithin w phase3PackRightCode x y
        (60 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      HoldsSession f y ∧ Modifies (buf2Block f).footprint x.mem y.mem ∧
      ∀ idx < 7 ^ (10 * f.level),
        y.mem (f.scratchPtr + 2 * 10 ^ (10 * f.level) + idx) =
          Signed.encode (BandDigits.bandValue (10 * f.level) f.level f.n 0 true
            (matOfFin fun j q => Y q j) idx) := by
  have hsc_le : f.scratchPtr + 4 * 10 ^ (10 * f.level) ≤ widthEnv f := (le_widthEnv_basic f).1
  exact exec_packPhase_loop hw (packLookupCode true) rBuf2
    (f.scratchPtr + 2 * 10 ^ (10 * f.level)) (buf2Block f)
    (BandDigits.bandValue (10 * f.level) f.level f.n 0 true (matOfFin fun j q => Y q j)) x hs
    (fun _ h => h.rBuf2_eq)
    (fun idx hidx => by simp only [Block.mem_footprint, Block.Owns, buf2Block]; omega)
    (by omega) preserves_phase3PackRightCode fun idx z1 _ hz1s hmod hz1Wt hz1Mask hz1I0 hz1Q =>
      exec_packLookupCode true (fun j q => Y q j) z1 hw hd hz1s hz1Wt hz1Mask hz1I0 hz1Q
        (fun j q => by
          simp only [↓reduceIte]
          rw [hmod _ (fun hm => Finset.disjoint_left.mp hdisjRight mat_idx_mem_footprint
            ((buf_subset_scratch f).2.2.1 hm))]
          exact (hY q j).2)
        (fun m hm => by
          rw [hmod _ (by simp only [Block.mem_footprint, Block.Owns, buf2Block]; omega)]
          exact hmt m hm)

end Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.Internal
