/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.Model
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.Program
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.PackExec
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.ButterflyExec
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Phase 8 unpack, caller-safe execution, and `ExecutesList` driver for `RectSignedButterfly`

Completes the `Cslib.WordRAM` rectangular signed-integer matrix multiplication butterfly by
proving Phase 8 (radix-10 Hamming-shell unpack), composing Phases 0–8 into the caller-safe
subroutine theorem `exec_rectSignedButterfly`, and wrapping `code` in the standalone flat
list-output program `rectMMProgram` (`executesList_rectMMProgram`).

Both the caller-safe subroutine and the standalone `ExecutesList` driver are also instantiated at
the canonical tensor level `level = rectLevelFor n` (`exec_rectSignedButterfly_of_nthRoot` and
`executesList_rectMMProgram_of_nthRoot`), giving an explicit
`O(n ^ 2 * (log₂ n + 1) ^ 2)` instruction bound for `2 ≤ n` and `d ≤ Nat.nthRoot 9 n + 1`.
Note that `level` is a **caller-supplied** input word in `encodeRectMMInput n d level X Y`;
`rectMMProgram` reads `level` directly from the input prefix rather than computing `rectLevelFor n`
at runtime.

## Main definitions

* `encodeRectMMInput`, `encodeRectMMOutput`: flat signed row-major input/output encodings
  (with caller-supplied `level` in the input header `[n, d, level, ...]`).
* `rectMMProgram`: standalone deterministic (`Program.IsRandFree`), width-oblivious
  (`¬Program.ReadsWidth`) flat `Basis.standard` Word-RAM list-output program.
* `driverFrame`: canonical `RectCallFrame` allocated by `rectMMProgram`.

## Main results

* `exec_rectSignedButterfly`: caller-safe execution of `code` in `rectButterflyTime f.n f.level`
  instructions.
* `exec_rectSignedButterfly_of_nthRoot`: `O(n ^ 2 * (log₂ n + 1) ^ 2)` caller-safe specialization
  for `2 ≤ n`, `d ≤ Nat.nthRoot 9 n + 1`, and `f.level = rectLevelFor n`.
* `isRandFree_rectMMProgram`, `not_readsWidth_rectMMProgram`: determinism and width-obliviousness.
* `executesList_rectMMProgram`: end-to-end `ExecutesList` certificate for `rectMMProgram`.
* `executesList_rectMMProgram_of_nthRoot`: `O(n ^ 2 * (log₂ n + 1) ^ 2)` end-to-end `ExecutesList`
  certificate at `level = rectLevelFor n` for `2 ≤ n` and `d ≤ Nat.nthRoot 9 n + 1`.

## References

* Original `Cslib.WordRAM` realization of the Schönhage rectangular matrix multiplication
  butterfly ([A. Schönhage, *Partial and total matrix multiplication*][Schonhage1981];
  [AlmanWilliams2026, Section 2]).
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly

open Finset Cslib.WordRAM Cslib.WordRAM.Signed Cslib.Tensor
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.MatrixMultiplication.Schonhage.MaskTable
  (population prefixCount prefixCount_full exists_of_lt_prefixCount)
open Cslib.Algorithms.MatrixMultiplication.Schonhage.CoordinateTransform
  (lsbStages lsbStages_natAbs_le)
open Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect (phiCoeff psiCoeff chiCoeff)
open Internal

/-! ### Phase 8: Base-10 Hamming-shell unpack -/

private theorem preserves_decode10Code :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 27 → decode10Code.Preserves r := by decide

private theorem preserves_unpackWriteCode :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 27 → unpackWriteCode.Preserves r := by decide

/-- Loop invariant predicate for `decode10Code`. -/
private def Split10Inv (j : ℕ) (d : SplitAcc) (s : Data 48) : Prop :=
  s.regs rWt = d.wt ∧ s.regs rMask = d.mask ∧ s.regs rBitPow = d.bitPow ∧
  s.regs rI0 = d.a ∧ s.regs rQ = d.b ∧ s.regs rPow3Acc = d.powA ∧
  s.regs rT1 = 9 ∧ s.regs rT2 = 3 ∧ s.regs rT3 = 1 ∧
  d.wt ≤ j ∧ d.mask < 2 ^ j ∧ d.bitPow = 2 ^ j ∧
  d.powA = 3 ^ (j - d.wt) ∧ d.powB = d.powA ∧ d.a < d.powA ∧ d.b < d.powA

private theorem split10Step_props {j dig : ℕ} {d : SplitAcc} (hdig : dig < 10)
    (hwtLe : d.wt ≤ j) (hmaskLt : d.mask < 2 ^ j) (hbpEq : d.bitPow = 2 ^ j)
    (hp3Eq : d.powA = 3 ^ (j - d.wt)) (hpB : d.powB = d.powA)
    (hi0Lt : d.a < d.powA) (hj0Lt : d.b < d.powA) :
    let d' := d.apply (split10.delta dig)
    d'.bitPow = d.bitPow + d.bitPow ∧
    d'.wt ≤ j + 1 ∧ d'.mask < 2 ^ (j + 1) ∧ d'.bitPow = 2 ^ (j + 1) ∧
    d'.powA = 3 ^ (j + 1 - d'.wt) ∧ d'.powB = d'.powA ∧ d'.a < d'.powA ∧ d'.b < d'.powA := by
  dsimp only [split10]
  by_cases hlt : dig < 9
  · simp only [hlt, ↓reduceIte, SplitAcc.apply, Nat.add_zero, Nat.zero_mul, hpB]
    have hmul1 : dig / 3 * d.powA ≤ 2 * d.powA := Nat.mul_le_mul_right _ (by omega)
    have hmul2 : dig % 3 * d.powA ≤ 2 * d.powA := Nat.mul_le_mul_right _ (by omega)
    refine ⟨by ring, by omega, by rw [Nat.pow_succ]; omega, by rw [hbpEq, Nat.pow_succ],
      by rw [hp3Eq, show j + 1 - d.wt = (j - d.wt) + 1 by omega, Nat.pow_succ],
      trivial, by omega, by omega⟩
  · simp only [hlt, ↓reduceIte, SplitAcc.apply, Nat.add_zero, Nat.zero_mul, Nat.one_mul,
      Nat.mul_one, hpB]
    refine ⟨by ring, by omega, by rw [Nat.pow_succ]; omega, by rw [hbpEq, Nat.pow_succ],
      by rw [hp3Eq, show j + 1 - (d.wt + 1) = j - d.wt by omega], trivial, hi0Lt, hj0Lt⟩

private theorem exec_decode10BranchCode {f : RectCallFrame} {w j dig : ℕ} {d : SplitAcc}
    (hw : rectButterflyWidth f ≤ w) (hjlt : j < 10 * f.level) (hdig : dig < 10)
    (x : Data 48) (hInv : Split10Inv j d x) (hxDig : x.regs rDig = dig) :
    ∃ z, ExecWithin w decode10BranchCode x z 9 ∧ z.mem = x.mem ∧
      z.regs rL = x.regs rL ∧ z.regs rJ = x.regs rJ ∧
      z.regs rTmp = x.regs rTmp ∧ z.regs rT0 = x.regs rT0 ∧
      z.regs rBitPow = d.bitPow ∧ z.regs rT3 = 1 ∧
      Split10Inv (j + 1) (d.apply (split10.delta dig))
        ((z.set rBitPow (d.bitPow + d.bitPow)).set rJ (j + 1)) := by
  set L := 10 * f.level
  rcases hInv with ⟨hxWt, hxMask, hxBP, hxI0, hxJ0, hxP3, hxT1, hxT2, hxT3,
    hwtLe, hmaskLt, hbpEq, hp3Eq, hpB, hi0Lt, hj0Lt⟩
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hL_le : L ≤ 10 ^ L := ten_mul_le_ten_pow f.level
  have hfit := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  have h2j : 2 ^ j ≤ 10 ^ L := pow_le_ten_pow_of_le (by decide) (by decide) (by omega)
  have h3j : 3 ^ (j - d.wt) ≤ 10 ^ L := pow_le_ten_pow_of_le (by decide) (by decide) (by omega)
  have hdp := split10Step_props hdig hwtLe hmaskLt hbpEq hp3Eq hpB hi0Lt hj0Lt
  dsimp only [Split10Inv] at *
  by_cases hlt : dig < 9
  · have hdiv_p3 : dig / 3 * d.powA ≤ 2 * 10 ^ L := Nat.mul_le_mul (by omega) (hp3Eq ▸ h3j)
    have hmod_p3 : dig % 3 * d.powA ≤ 2 * 10 ^ L := Nat.mul_le_mul (by omega) (hp3Eq ▸ h3j)
    have hi0_le : d.a < 10 ^ L := lt_of_lt_of_le hi0Lt (hp3Eq ▸ h3j)
    have hj0_le : d.b < 10 ^ L := lt_of_lt_of_le hj0Lt (hp3Eq ▸ h3j)
    wram_exec [decode10BranchCode, hxDig, hxT1, hlt, hxT2, hxP3, hxI0, hxJ0,
      hfit (dig / 3) (by omega), hfit (dig % 3) (by omega),
      hfit (dig / 3 * d.powA) (by omega), hfit (dig % 3 * d.powA) (by omega),
      hfit (d.a + dig / 3 * d.powA) (by omega), hfit (d.b + dig % 3 * d.powA) (by omega),
      hfit (d.powA * 3) (by rw [hp3Eq]; omega)]
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hxBP],
      by wram_simp [hxT3], ?_⟩
    simp only [split10, hlt, ↓reduceIte, SplitAcc.apply, Nat.add_zero, Nat.zero_mul, hpB]
    exact ⟨by wram_simp [hxWt], by wram_simp [hxMask], by wram_simp; ring, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp [hxT1], by wram_simp [hxT2], by wram_simp [hxT3],
      by simpa only [split10, hlt, ↓reduceIte, SplitAcc.apply, Nat.add_zero, Nat.zero_mul, hpB]
        using hdp.2⟩
  · wram_exec [decode10BranchCode, hxDig, hxT1, hlt, hxWt, hxT3, hxMask, hxBP,
      hfit (d.wt + 1) (by omega), hfit (d.mask + d.bitPow) (by omega)]
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hxBP],
      by wram_simp [hxT3], ?_⟩
    simp only [split10, hlt, ↓reduceIte, SplitAcc.apply, Nat.add_zero, Nat.zero_mul, Nat.one_mul,
      Nat.mul_one, hpB]
    exact ⟨by wram_simp, by wram_simp, by wram_simp; ring, by wram_simp [hxI0], by wram_simp [hxJ0],
      by wram_simp [hxP3], by wram_simp [hxT1], by wram_simp [hxT2], by wram_simp [hxT3],
      by simpa only [split10, hlt, ↓reduceIte, SplitAcc.apply, Nat.add_zero, Nat.zero_mul,
        Nat.one_mul, Nat.mul_one, hpB] using hdp.2⟩

private theorem exec_decode10Code {f : RectCallFrame} {w idx : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) (hs : HoldsSession f x)
    (hidx : idx < 10 ^ (10 * f.level)) (hxI : x.regs rI = idx) :
    ∃ y, ExecWithin w decode10Code x y (18 * (10 * f.level) + 18) ∧
      y.mem = x.mem ∧ HoldsSession f y ∧ y.regs rI = idx ∧
      y.regs rWt = (SplitAcc.decode split10 (10 * f.level) idx).wt ∧
      y.regs rMask = (SplitAcc.decode split10 (10 * f.level) idx).mask ∧
      y.regs rI0 = (SplitAcc.decode split10 (10 * f.level) idx).a ∧
      y.regs rQ = (SplitAcc.decode split10 (10 * f.level) idx).b := by
  set L := 10 * f.level
  have hfc := fun (c : ℕ) (hc : c ≤ 64) => fits_const hw hc
  have hinitA : ∃ z1, ExecWithin w decode10InitA x z1 8 ∧
      DecInitBase L idx x.mem z1 ∧ z1.regs rQ = 0 := by
    wram_exec [decode10InitA, hxI, hfc 0 (by decide), hfc 1 (by decide)]
    exact ⟨⟨rfl, by wram_simp [hs.rL_eq, L], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩, by wram_simp⟩
  obtain ⟨z1, hz1, hz1B, hz1J0⟩ := hinitA
  have hinitB : ∃ z2, ExecWithin w decode10InitB z1 z2 4 ∧ DecInitBase L idx x.mem z2 ∧
      z2.regs rQ = 0 ∧ z2.regs rT0 = 10 ∧ z2.regs rT1 = 9 ∧
      z2.regs rT2 = 3 ∧ z2.regs rT3 = 1 := by
    rcases hz1B with ⟨hm, hL, hJ, hTmp, hWt, hMask, hBP, hI0, hP3⟩
    wram_exec [decode10InitB, hfc 10 (by decide), hfc 9 (by decide), hfc 3 (by decide),
      hfc 1 (by decide)]
    exact ⟨⟨hm, by wram_simp [hL], by wram_simp [hJ], by wram_simp [hTmp], by wram_simp [hWt],
      by wram_simp [hMask], by wram_simp [hBP], by wram_simp [hI0], by wram_simp [hP3]⟩,
      by wram_simp [hz1J0], by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨z2, hz2, ⟨hz2m, hz2L, hz2J, hz2Tmp, hz2Wt, hz2Mask, hz2BP, hz2I0, hz2P3⟩,
    hz2J0, hz2T0, hz2T1, hz2T2, hz2T3⟩ := hinitB
  obtain ⟨y, hy, hym, hyInv⟩ := exec_decodeLoopCode hw split10 decode10BranchCode
    (by decide) (by decide) hidx Split10Inv
    (fun _ _ _ h => ⟨h.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    (fun _ _ _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hrest⟩ =>
      ⟨by wram_simp [h1], by wram_simp [h2], by wram_simp [h3], by wram_simp [h4],
       by wram_simp [h5], by wram_simp [h6], by wram_simp [h7], by wram_simp [h8],
       by wram_simp [h9], hrest⟩)
    (fun j tmp st s hjlt _ hInv hsL hsJ hsDig hsTmp hsT0 => by
      obtain ⟨z, hz, hzm, hzL, hzJ, hzTmp, hzT0, hzBP, hzT3, hzInv⟩ :=
        exec_decode10BranchCode hw hjlt (Nat.mod_lt _ (by decide)) s hInv hsDig
      exact ⟨z, hz, hzm, hzL.trans hsL, hzJ.trans hsJ, hzTmp.trans hsTmp, hzT0.trans hsT0,
        hzBP, hzT3, hzInv⟩)
    z2 hz2L hz2J hz2Tmp hz2T0
    ⟨hz2Wt, hz2Mask, hz2BP, hz2I0, hz2J0, hz2P3, hz2T1, hz2T2, hz2T3,
      le_rfl, Nat.zero_lt_one, rfl, rfl, rfl, Nat.zero_lt_one, Nat.zero_lt_one⟩
  have he : ExecWithin w decode10Code x y (18 * L + 18) := (hz1.seq (hz2.seq hy)).mono (by omega)
  exact ⟨y, he, hym.trans hz2m,
    holdsSession_of_eq hs (fun r hr1 hr2 => ExecWithin.regs_eq he
      (preserves_decode10Code r hr1 (by omega))),
    by rw [ExecWithin.regs_eq he (preserves_decode10Code rI (by decide) (by decide)), hxI],
    hyInv.1, hyInv.2.1, hyInv.2.2.2.1, hyInv.2.2.2.2.1⟩

private theorem exec_unpackWriteCode {f : RectCallFrame} {w idx : ℕ}
    (X : Fin f.n → Fin f.d → ℤ) (Y : Fin f.d → Fin f.n → ℤ)
    (x : Data 48) (hw : rectButterflyWidth f ≤ w) (hd : f.d ≤ 4 ^ f.level)
    (hs : HoldsSession f x) (hidx : idx < 10 ^ (10 * f.level)) (hxI : x.regs rI = idx)
    (hxWt : x.regs rWt = (SplitAcc.decode split10 (10 * f.level) idx).wt)
    (hxMask : x.regs rMask = (SplitAcc.decode split10 (10 * f.level) idx).mask)
    (hxI0 : x.regs rI0 = (SplitAcc.decode split10 (10 * f.level) idx).a)
    (hxJ0 : x.regs rQ = (SplitAcc.decode split10 (10 * f.level) idx).b)
    (hmt : ∀ m < 2 ^ (10 * f.level),
      x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
        if population (10 * f.level) m = f.level then
          prefixCount (10 * f.level) f.level m
        else 2 ^ (10 * f.level))
    (hbuf0 : x.mem (f.scratchPtr + idx) =
      Signed.encode (lsbStages 10 10 chiCoeff (10 * f.level)
        (fun t =>
          lsbStages 7 10 phiCoeff (10 * f.level)
            (BandDigits.bandValue (10 * f.level) f.level f.n 0 false (matOfFin X)) t *
          lsbStages 7 10 psiCoeff (10 * f.level)
            (BandDigits.bandValue (10 * f.level) f.level f.n 0 true (matOfFin fun j q => Y q j)) t)
        idx)) :
    ∃ y, ExecWithin w unpackWriteCode x y 26 ∧
      HoldsSession f y ∧ y.regs rI = idx ∧
      Modifies (Block.mk f.outPtr (f.n * f.n)).footprint x.mem y.mem ∧
      (∀ (i j : Fin f.n),
        (SplitAcc.decode split10 (10 * f.level) idx).wt = f.level →
        prefixCount (10 * f.level) f.level (SplitAcc.decode split10 (10 * f.level) idx).mask <
          Nat.sqrt ((10 * f.level).choose f.level) * Nat.sqrt ((10 * f.level).choose f.level) →
        prefixCount (10 * f.level) f.level (SplitAcc.decode split10 (10 * f.level) idx).mask /
          Nat.sqrt ((10 * f.level).choose f.level) * 3 ^ (9 * f.level) +
          (SplitAcc.decode split10 (10 * f.level) idx).a = i.val →
        prefixCount (10 * f.level) f.level (SplitAcc.decode split10 (10 * f.level) idx).mask %
          Nat.sqrt ((10 * f.level).choose f.level) * 3 ^ (9 * f.level) +
          (SplitAcc.decode split10 (10 * f.level) idx).b = j.val →
        y.mem (f.outPtr + i.val * f.n + j.val) =
          Signed.encode (∑ q : Fin f.d, X i q * Y q j)) ∧
      (∀ i j : Fin f.n,
        x.mem (f.outPtr + i.val * f.n + j.val) = Signed.encode (∑ q : Fin f.d, X i q * Y q j) →
        y.mem (f.outPtr + i.val * f.n + j.val) = Signed.encode (∑ q : Fin f.d, X i q * Y q j)) := by
  set L := 10 * f.level
  set s := Nat.sqrt ((10 * f.level).choose f.level)
  set p := 3 ^ (9 * f.level)
  set dec := SplitAcc.decode split10 L idx
  have hdecP := decode_split10_props L idx
  simp only at hdecP
  have hsc_le : f.scratchPtr + 4 * 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).1
  have hout_le : f.outPtr + f.n * f.n ≤ widthEnv f := (le_widthEnv_basic f).2.2.1
  have hfmta : Fits w (f.scratchPtr + 3 * 10 ^ (10 * f.level) + dec.mask) :=
    fits_maskTbl_addr hw hdecP.2.1
  have hcore : ∃ y, ExecWithin w unpackWriteCode x y 26 ∧
      Modifies (Block.mk f.outPtr (f.n * f.n)).footprint x.mem y.mem ∧
      (∀ (i j : Fin f.n), dec.wt = f.level → prefixCount L f.level dec.mask < s * s →
        prefixCount L f.level dec.mask / s * p + dec.a = i.val →
        prefixCount L f.level dec.mask % s * p + dec.b = j.val →
        y.mem (f.outPtr + i.val * f.n + j.val) = Signed.encode (∑ q : Fin f.d, X i q * Y q j)) ∧
      (∀ i j : Fin f.n,
        x.mem (f.outPtr + i.val * f.n + j.val) = Signed.encode (∑ q : Fin f.d, X i q * Y q j) →
        y.mem (f.outPtr + i.val * f.n + j.val) = Signed.encode (∑ q : Fin f.d, X i q * Y q j)) := by
    by_cases hwt : dec.wt = f.level
    · have hmt_eq : x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + dec.mask) =
          prefixCount (10 * f.level) f.level dec.mask :=
        maskTbl_read_eq hdecP.1.symm hwt hdecP.2.1 hmt
      by_cases hmr : prefixCount (10 * f.level) f.level dec.mask < s * s
      · obtain ⟨hs_ne0, hfdiv, hfmod, hfup, hfvp, hfi, _⟩ :=
          packLookup_prefix_fits hw hwt hdecP.2.2.2.1 hdecP.2.2.2.2.2.1 hmr
        obtain ⟨_, _, _, _, _, _, hfj⟩ :=
          packLookup_prefix_fits hw hwt hdecP.2.2.2.1 hdecP.2.2.2.2.2.2 hmr
        set iV := prefixCount (10 * f.level) f.level dec.mask / s * p + dec.a
        set jV := prefixCount (10 * f.level) f.level dec.mask % s * p + dec.b
        by_cases hi : iV < f.n
        · by_cases hj : jV < f.n
          · obtain ⟨hin_lt, hfin, hfinj, hfout⟩ := fits_mat_entry hw hout_le hi hj
            have hout_in : f.outPtr + (iV * f.n + jV) ∈ (Block.mk f.outPtr (f.n * f.n)).footprint :=
              by simp only [Block.mem_footprint, Block.Owns]; omega
            have hval_eq : x.mem (f.scratchPtr + idx) =
                Signed.encode (∑ q : Fin f.d, X ⟨iV, hi⟩ q * Y q ⟨jV, hj⟩) := by
              rw [hbuf0]; congr 1
              exact pureButterfly_eq_matmul X Y hd idx hwt hmr hi hj
            have hfb0a : Fits w (f.scratchPtr + idx) := fits_of_le_widthEnv hw (by omega)
            wram_exec [unpackWriteCode, hxWt, hs.args.2.2.1, hwt, hs.rMaskTbl_eq, hxMask, hfmta,
              hmt_eq, hs.rS2_eq, hmr, hs.rS_eq, hs_ne0, hfdiv, hfmod, hs.rPow3_eq, hfup, hfvp,
              hxI0, hxJ0, hfi, hfj, hs.args.1, hi, hj, hs.rBuf0_eq, hxI,
              hfb0a, hval_eq, hfin, hfinj, hs.args.2.2.2.2.2.1, hfout]
            refine ⟨?_, ?_, ?_⟩
            · intro a ha
              have hne : a ≠ f.outPtr + (iV * f.n + jV) := fun heq => ha (heq ▸ hout_in)
              wram_simp [hne]
            · intro i j _ _ hiEq hjEq
              have hi' : i = ⟨iV, hi⟩ := Fin.ext hiEq.symm
              have hj' : j = ⟨jV, hj⟩ := Fin.ext hjEq.symm
              subst hi'; subst hj'; rw [Nat.add_assoc]; wram_simp
            · intro i j hprev
              by_cases hij : i.val * f.n + j.val = iV * f.n + jV
              · have hiEq : i.val = iV := by
                  have h1 := congrArg (· / f.n) hij
                  rwa [Nat.mul_add_div_of_lt _ j.isLt, Nat.mul_add_div_of_lt _ hj] at h1
                have hjEq : j.val = jV := by
                  have h1 := congrArg (· % f.n) hij
                  simpa only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt,
                    Nat.mod_eq_of_lt hj] using h1
                have hi' : i = ⟨iV, hi⟩ := Fin.ext hiEq
                have hj' : j = ⟨jV, hj⟩ := Fin.ext hjEq
                subst hi'; subst hj'; rw [Nat.add_assoc]; wram_simp
              · have hne : f.outPtr + i.val * f.n + j.val ≠ f.outPtr + (iV * f.n + jV) := by omega
                wram_simp [hne, hprev]
          · wram_exec [unpackWriteCode, hxWt, hs.args.2.2.1, hwt, hs.rMaskTbl_eq, hxMask, hfmta,
              hmt_eq, hs.rS2_eq, hmr, hs.rS_eq, hs_ne0, hfdiv, hfmod, hs.rPow3_eq, hfup, hfvp,
              hxI0, hxJ0, hfi, hfj, hs.args.1, hi, hj]
            exact ⟨Modifies.refl _ _, fun _ j _ _ _ hjEq => absurd (hjEq ▸ j.isLt) hj,
              fun _ _ hp => hp⟩
        · wram_exec [unpackWriteCode, hxWt, hs.args.2.2.1, hwt, hs.rMaskTbl_eq, hxMask, hfmta,
            hmt_eq, hs.rS2_eq, hmr, hs.rS_eq, hs_ne0, hfdiv, hfmod, hs.rPow3_eq, hfup, hfvp,
            hxI0, hxJ0, hfi, hfj, hs.args.1, hi]
          exact ⟨Modifies.refl _ _, fun i _ _ _ hiEq _ => absurd (hiEq ▸ i.isLt) hi,
            fun _ _ hp => hp⟩
      · wram_exec [unpackWriteCode, hxWt, hs.args.2.2.1, hwt, hs.rMaskTbl_eq, hxMask, hfmta,
          hmt_eq, hs.rS2_eq, hmr]
        exact ⟨Modifies.refl _ _, fun _ _ _ hmrIn _ _ => absurd hmrIn hmr, fun _ _ hp => hp⟩
    · wram_exec [unpackWriteCode, hxWt, hs.args.2.2.1, hwt]
      exact ⟨Modifies.refl _ _, fun _ _ hwtIn _ _ _ => absurd hwtIn hwt, fun _ _ hp => hp⟩
  obtain ⟨y, he, hmod, hhit, hpres⟩ := hcore
  exact ⟨y, he,
    holdsSession_of_eq hs (fun r hr1 hr2 => ExecWithin.regs_eq he
      (preserves_unpackWriteCode r hr1 (by omega))),
    by rw [ExecWithin.regs_eq he (preserves_unpackWriteCode rI (by decide) (by decide)), hxI],
    hmod, hhit, hpres⟩

/-- Every valid coordinate pair `(i, j) : Fin n × Fin n` is hit by some radix-10 index
`idx0 < 10 ^ (10 * k)` with `wt = k`, `prefixCount < s * s`, and matching `(row, col)`. -/
private theorem exists_unpack_idx {n k : ℕ} (hn : n ≤ rectMMBlockSize k) (i j : Fin n) :
    let L := 10 * k
    let s := Nat.sqrt ((10 * k).choose k)
    let p := 3 ^ (9 * k)
    ∃ idx0 < 10 ^ L,
      (SplitAcc.decode split10 L idx0).wt = k ∧
      prefixCount L k (SplitAcc.decode split10 L idx0).mask < s * s ∧
      prefixCount L k (SplitAcc.decode split10 L idx0).mask / s * p +
        (SplitAcc.decode split10 L idx0).a = i.val ∧
      prefixCount L k (SplitAcc.decode split10 L idx0).mask % s * p +
        (SplitAcc.decode split10 L idx0).b = j.val := by
  intro L s p
  have hp_pos : 0 < p := Nat.pow_pos (by decide)
  have hs_pos : 0 < s := Nat.sqrt_pos.mpr (Nat.choose_pos (by omega))
  have hu_lt : i.val / p < s := Nat.div_lt_of_lt_mul (by
    have h1 : i.val < s * p := lt_of_lt_of_le i.isLt hn
    linarith)
  have hv_lt : j.val / p < s := Nat.div_lt_of_lt_mul (by
    have h1 : j.val < s * p := lt_of_lt_of_le j.isLt hn
    linarith)
  set u := i.val / p
  set i0 := i.val % p
  set v := j.val / p
  set j0 := j.val % p
  set c := u * s + v
  have hc_lt_s2 : c < s * s := by
    have h1 : (u + 1) * s ≤ s * s := Nat.mul_le_mul_right s hu_lt
    have : (u + 1) * s = u * s + s := by ring
    omega
  have hc_lt_ch : c < prefixCount L k (2 ^ L) := by
    rw [prefixCount_full]
    exact lt_of_lt_of_le hc_lt_s2 (Nat.sqrt_le _)
  obtain ⟨m, hm_lt, hpop_m, hrank_m⟩ := exists_of_lt_prefixCount hc_lt_ch
  have hi0_lt : i0 < 3 ^ (L - population L m) := by
    rw [hpop_m, show L - k = 9 * k by omega]
    exact Nat.mod_lt _ hp_pos
  have hj0_lt : j0 < 3 ^ (L - population L m) := by
    rw [hpop_m, show L - k = 9 * k by omega]
    exact Nat.mod_lt _ hp_pos
  set idx0 := QueryDigits.pack L m i0 j0
  have hdec := decode_split10_pack L m i0 j0 hm_lt hi0_lt hj0_lt
  simp only at hdec
  have hdiv_c : c / s = u := Nat.mul_add_div_of_lt u hv_lt
  have hmod_c : c % s = v := (Nat.mul_add_mod_self_right ..).trans (Nat.mod_eq_of_lt hv_lt)
  refine ⟨idx0, QueryDigits.pack_lt L m i0 j0, hdec.1.trans hpop_m,
    by
      rw [hdec.2.1, hrank_m]
      exact hc_lt_s2, ?_, ?_⟩
  · rw [hdec.2.1, hrank_m, hdiv_c, hdec.2.2.1]
    exact Nat.mul_comm p u ▸ Nat.div_add_mod i.val p
  · rw [hdec.2.1, hrank_m, hmod_c, hdec.2.2.2]
    exact Nat.mul_comm p v ▸ Nat.div_add_mod j.val p

private theorem exec_phase8UnpackCode {f : RectCallFrame} {w : ℕ}
    (X : Fin f.n → Fin f.d → ℤ) (Y : Fin f.d → Fin f.n → ℤ)
    (x : Data 48) (hw : rectButterflyWidth f ≤ w)
    (hn : f.n ≤ rectMMBlockSize f.level) (hd : f.d ≤ 4 ^ f.level)
    (hdisjOut : Disjoint (Block.mk f.outPtr (f.n * f.n)).footprint (scratchBlock f).footprint)
    (hs : HoldsSession f x)
    (hmt : ∀ m < 2 ^ (10 * f.level),
      x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
        if population (10 * f.level) m = f.level then
          prefixCount (10 * f.level) f.level m
        else 2 ^ (10 * f.level))
    (hbuf0 : ∀ idx < 10 ^ (10 * f.level),
      x.mem (f.scratchPtr + idx) =
        Signed.encode (lsbStages 10 10 chiCoeff (10 * f.level)
          (fun t =>
            lsbStages 7 10 phiCoeff (10 * f.level)
              (BandDigits.bandValue (10 * f.level) f.level f.n 0 false (matOfFin X)) t *
            lsbStages 7 10 psiCoeff (10 * f.level)
              (BandDigits.bandValue (10 * f.level) f.level f.n 0 true
                (matOfFin fun j q => Y q j)) t)
          idx)) :
    ∃ y, ExecWithin w phase8UnpackCode x y
        (80 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      Modifies (Block.mk f.outPtr (f.n * f.n)).footprint x.mem y.mem ∧
      ∀ i j : Fin f.n,
        y.mem (f.outPtr + i.val * f.n + j.val) =
          Signed.encode (∑ q : Fin f.d, X i q * Y q j) := by
  set L := 10 * f.level
  set s := Nat.sqrt ((10 * f.level).choose f.level)
  set p := 3 ^ (9 * f.level)
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hfit1 : Fits w 1 := fits_const hw (by decide)
  unfold phase8UnpackCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec [fits_const hw (c := 0) (by decide)]
  let P : ℕ → Data 48 → Prop := fun idx st =>
    HoldsSession f st ∧ Modifies (Block.mk f.outPtr (f.n * f.n)).footprint x.mem st.mem ∧
    ∀ m < idx, ∀ i j : Fin f.n,
      (SplitAcc.decode split10 L m).wt = f.level →
      prefixCount L f.level (SplitAcc.decode split10 L m).mask < s * s →
      prefixCount L f.level (SplitAcc.decode split10 L m).mask / s * p +
        (SplitAcc.decode split10 L m).a = i.val →
      prefixCount L f.level (SplitAcc.decode split10 L m).mask % s * p +
        (SplitAcc.decode split10 L m).b = j.val →
      st.mem (f.outPtr + i.val * f.n + j.val) = Signed.encode (∑ q : Fin f.d, X i q * Y q j)
  wram_call (ExecWithin.loop_count (w := w) (T := 18 * L + 48) (N := 10 ^ L)
      (index := rI) (limit := rPow10)
      (body := ram[ ⟪decode10Code⟫; ⟪unpackWriteCode⟫; rT3 ← #1; rI ← rI + rT3 ]) P
      (fun _ h => h.1.rPow10_eq)
      (fun st hI hidxlt => by
        set idx := st.regs rI
        have hsI : st.regs rI = idx := rfl
        rcases hI with ⟨hss, hmod, hdone⟩
        have hmt_st : ∀ m < 2 ^ L, st.mem (f.scratchPtr + 3 * 10 ^ L + m) =
            if population L m = f.level then prefixCount L f.level m else 2 ^ L := fun m hm => by
          have hmin : f.scratchPtr + 3 * 10 ^ L + m ∈ (maskBlock f).footprint := by
            simp only [Block.mem_footprint, Block.Owns, maskBlock]; dsimp only [L] at hm ⊢; omega
          exact (hmod _ fun ho => Finset.disjoint_left.mp hdisjOut ho
            ((buf_subset_scratch f).2.2.2 hmin)).trans (hmt m hm)
        have hbuf0_st := by
          have hbin : f.scratchPtr + idx ∈ (buf0Block f).footprint := by
            simp only [Block.mem_footprint, Block.Owns, buf0Block]; dsimp only [L] at hidxlt; omega
          exact (hmod _ fun ho => Finset.disjoint_left.mp hdisjOut ho
            ((buf_subset_scratch f).1 hbin)).trans (hbuf0 idx hidxlt)
        refine (WP.seq ?_).exists_execWithin
        wram_call (exec_decode10Code hw st hss hidxlt hsI)
          with z1 ⟨hz1m, hz1s, hz1I, hz1Wt, hz1Mask, hz1I0, hz1J0⟩
        wram_call (exec_unpackWriteCode X Y z1 hw hd hz1s hidxlt hz1I hz1Wt hz1Mask hz1I0 hz1J0
          (by simpa only [hz1m] using hmt_st) (by simpa only [hz1m] using hbuf0_st))
          with z2 ⟨hz2s, hz2I, hz2mod, hz2hit, hz2pres⟩
        have hfidx1 : Fits w (idx + 1) := fits_of_le_widthEnv hw (by omega)
        wram_exec [hz2I, hfit1, hfidx1]
        refine ⟨⟨holdsSession_set (holdsSession_set hz2s (by decide)) (by decide), ?_, ?_⟩,
          by wram_simp⟩
        · intro a ha; rw [Data.set_mem, Data.set_mem, hz2mod a ha, hz1m]; exact hmod a ha
        · intro m hm i j hwtm hmrm him hjm
          rw [Data.set_mem, Data.set_mem]
          by_cases hmeq : m = idx
          · subst hmeq; exact hz2hit i j hwtm hmrm him hjm
          · exact hz2pres i j (hz1m.symm ▸ hdone m (by omega) i j hwtm hmrm him hjm))
      (by wram_simp; exact Nat.zero_le _)
      ⟨holdsSession_set hs (by decide), Modifies.refl _ _, fun _ h0 => by wram_simp at h0⟩)
    with y ⟨⟨_, hmod, hdone⟩, _⟩
  refine ⟨?_, hmod, fun i j => ?_⟩
  · have h1 : 10 ^ L * (18 * L + 48 + 2) ≤ 10 ^ L * (80 * (L + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 10 ^ L * (80 * (L + 1)) = 80 * (L + 1) * 10 ^ L := by ring
    wram_simp; omega
  · obtain ⟨idx0, hlt, hwt0, hc0, hi0, hj0⟩ := exists_unpack_idx hn i j
    exact hdone idx0 hlt i j hwt0 hc0 hi0 hj0

/-! ### Main caller-safe execution theorem -/

private theorem widthEnv_butterfly_bounds (f : RectCallFrame) :
    3 ^ (10 * f.level) * f.maxAbsLeft ≤ widthEnv f ∧
    3 ^ (10 * f.level) * f.maxAbsRight ≤ widthEnv f ∧
    (3 ^ (10 * f.level) * f.maxAbsLeft) * (3 ^ (10 * f.level) * f.maxAbsRight) ≤ widthEnv f ∧
    10 ^ (10 * f.level) *
      (3 ^ (10 * f.level) * f.maxAbsLeft * (3 ^ (10 * f.level) * f.maxAbsRight)) ≤ widthEnv f := by
  set L := 10 * f.level
  have h10_pos : 1 ≤ 10 ^ L := Nat.pow_pos (by decide)
  have h3_le_7 : 3 ^ L ≤ 7 ^ L := Nat.pow_le_pow_left (by decide) L
  have hleafW : 7 ^ (2 * L) * 10 ^ L * (f.maxAbsLeft + 1) * (f.maxAbsRight + 1) ≤ widthEnv f := by
    have h2L : 2 * L = 20 * f.level := by dsimp only [L]; ring
    rw [h2L]; wram_omega
  have h3L_le : 3 ^ L ≤ 7 ^ (2 * L) * 10 ^ L :=
    ((Nat.pow_le_pow_left (by decide) L).trans (Nat.pow_le_pow_right (by decide) (by omega))).trans
      (Nat.le_mul_of_pos_right _ h10_pos)
  have hsideW : ∀ a b : ℕ, 3 ^ L * a ≤ 7 ^ (2 * L) * 10 ^ L * (a + 1) * (b + 1) := fun a b =>
    (Nat.mul_le_mul h3L_le (Nat.le_succ a)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos b))
  have hOutW : 10 ^ L * (3 ^ L * f.maxAbsLeft * (3 ^ L * f.maxAbsRight)) ≤ widthEnv f := by
    have h3sq : 3 ^ L * 3 ^ L ≤ 7 ^ (2 * L) := by
      calc 3 ^ L * 3 ^ L ≤ 7 ^ L * 7 ^ L := Nat.mul_le_mul h3_le_7 h3_le_7
        _ = 7 ^ (2 * L) := by rw [← Nat.pow_add, show L + L = 2 * L by ring]
    have hprod : 10 ^ L * (3 ^ L * f.maxAbsLeft * (3 ^ L * f.maxAbsRight)) ≤
        7 ^ (2 * L) * 10 ^ L * (f.maxAbsLeft + 1) * (f.maxAbsRight + 1) := by
      calc 10 ^ L * (3 ^ L * f.maxAbsLeft * (3 ^ L * f.maxAbsRight))
          = (3 ^ L * 3 ^ L) * 10 ^ L * f.maxAbsLeft * f.maxAbsRight := by ring
        _ ≤ 7 ^ (2 * L) * 10 ^ L * (f.maxAbsLeft + 1) * (f.maxAbsRight + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (10 ^ L) h3sq) (Nat.le_succ _))
              (Nat.le_succ _)
    exact hprod.trans hleafW
  exact ⟨(hsideW _ _).trans hleafW,
    (by linarith [hsideW f.maxAbsRight f.maxAbsLeft] :
      3 ^ L * f.maxAbsRight ≤ 7 ^ (2 * L) * 10 ^ L * (f.maxAbsLeft + 1) * (f.maxAbsRight + 1)).trans
      hleafW,
    (Nat.le_mul_of_pos_left _ h10_pos).trans hOutW, hOutW⟩

private theorem rectButterfly_phase_time_le (n k : ℕ) :
    let L := 10 * k
    (18 * L + 32) +
    ((26 * (L + 1) * 10 ^ L + 32) +
    ((60 * (L + 1) * 10 ^ L + 20) +
    ((60 * (L + 1) * 10 ^ L + 20) +
    ((40 * (L + 1) * 10 ^ L + 20) +
    ((40 * (L + 1) * 10 ^ L + 20) +
    ((30 * 10 ^ L + 12) +
    ((26 * (L + 1) * 10 ^ L + 20) +
    (80 * (L + 1) * 10 ^ L + 20)))))))) ≤ rectButterflyTime n k := by
  intro L
  unfold rectButterflyTime
  have h10_pos : 1 ≤ 10 ^ L := Nat.pow_pos (by decide)
  have hL10 : 18 * L ≤ 18 * (L + 1) * 10 ^ L :=
    (show 18 * L ≤ 18 * (L + 1) by omega).trans (Nat.le_mul_of_pos_right _ h10_pos)
  have h30 : 30 * 10 ^ L ≤ 30 * (L + 1) * 10 ^ L := Nat.mul_le_mul_right _ (by omega)
  set U := (L + 1) * 10 ^ L
  have hcoef : ∀ c : ℕ, c * (L + 1) * 10 ^ L = c * U := fun c => Nat.mul_assoc c (L + 1) (10 ^ L)
  rw [hcoef 26, hcoef 60, hcoef 40, hcoef 80,
    show 1840 * (10 * k + 1) * 10 ^ (10 * k) = 1840 * U from hcoef 1840]
  rw [hcoef 18] at hL10; rw [hcoef 30] at h30
  omega

private theorem preserves_maskTbl_of_disj {f : RectCallFrame} {S : Finset ℕ} {m1 m2 : ℕ → ℕ}
    (hmod : Modifies S m1 m2) (hdisj : Disjoint (maskBlock f).footprint S)
    (hprev : ∀ m < 2 ^ (10 * f.level),
      m1 (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
        if population (10 * f.level) m = f.level then
          prefixCount (10 * f.level) f.level m
        else 2 ^ (10 * f.level)) :
    ∀ m < 2 ^ (10 * f.level),
      m2 (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
        if population (10 * f.level) m = f.level then
          prefixCount (10 * f.level) f.level m
        else 2 ^ (10 * f.level) := fun m hm =>
  (hmod _ (Finset.disjoint_left.mp hdisj (by
    simp only [Block.mem_footprint, Block.Owns, maskBlock]
    omega))).trans (hprev m hm)

private theorem block_disj_mask {f : RectCallFrame} :
    Disjoint (maskBlock f).footprint (buf0Block f).footprint ∧
    Disjoint (maskBlock f).footprint (buf2Block f).footprint ∧
    Disjoint (maskBlock f).footprint ((buf0Block f).footprint ∪ (buf1Block f).footprint) ∧
    Disjoint (maskBlock f).footprint ((buf2Block f).footprint ∪ (buf1Block f).footprint) := by
  refine ⟨Finset.disjoint_left.mpr fun _ ha hb => ?_, Finset.disjoint_left.mpr fun _ ha hb => ?_,
    Finset.disjoint_left.mpr fun _ ha hb => ?_, Finset.disjoint_left.mpr fun _ ha hb => ?_⟩ <;>
    (simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, maskBlock, buf0Block,
      buf1Block, buf2Block] at ha hb; omega)

/-- Relocated caller-safe execution of `code` computing exact signed matrix multiplication
in `rectButterflyTime f.n f.level` instructions, preserving caller argument registers
`9..15` (`HoldsRectArgs f y`) and all memory outside
`outPtr.footprint ∪ scratchPtr.footprint`. -/
theorem exec_rectSignedButterfly {w : ℕ} (f : RectCallFrame)
    (X : Fin f.n → Fin f.d → ℤ) (Y : Fin f.d → Fin f.n → ℤ) (x : Data 48)
    (hn : f.n ≤ rectMMBlockSize f.level) (hd : f.d ≤ 4 ^ f.level)
    (hdisjOut : Disjoint (Block.mk f.outPtr (f.n * f.n)).footprint
      (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint)
    (hdisjLeft : Disjoint (Block.mk f.leftPtr (f.n * f.d)).footprint
      (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint)
    (hdisjRight : Disjoint (Block.mk f.rightPtr (f.d * f.n)).footprint
      (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint)
    (hX : ∀ i q, (X i q).natAbs ≤ f.maxAbsLeft ∧
      x.mem (f.leftPtr + i.val * f.d + q.val) = Signed.encode (X i q))
    (hY : ∀ q j, (Y q j).natAbs ≤ f.maxAbsRight ∧
      x.mem (f.rightPtr + q.val * f.n + j.val) = Signed.encode (Y q j))
    (hw : rectButterflyWidth f ≤ w) (hregs : HoldsRectArgs f x) :
    ∃ y : Data 48,
      ExecWithin w code x y (rectButterflyTime f.n f.level) ∧
      HoldsRectArgs f y ∧
      (∀ i j : Fin f.n,
        y.mem (f.outPtr + i.val * f.n + j.val) =
          Signed.encode (∑ q : Fin f.d, X i q * Y q j)) ∧
      (∀ a, a ∉ (Block.mk f.outPtr (f.n * f.n)).footprint ∪
        (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint →
        y.mem a = x.mem a) := by
  set L := 10 * f.level
  set k := f.level
  have hsub := buf_subset_scratch f
  have hdm := block_disj_mask (f := f)
  obtain ⟨hBaW, hBbW, hProdW, hOutW⟩ := widthEnv_butterfly_bounds f
  obtain ⟨y0, hy0, hy0m, hy0p⟩ := exec_setupCode hw x hregs
  obtain ⟨y1, hy1, hy1s, hy1mod, hy1mt⟩ := exec_phase1MaskCode hw y0 hy0p
  have hy1_modS : Modifies (scratchBlock f).footprint x.mem y1.mem := by
    rw [← hy0m]
    exact hy1mod.mono hsub.2.2.2
  have hX_y1 : ∀ i q, (X i q).natAbs ≤ f.maxAbsLeft ∧
      y1.mem (f.leftPtr + i.val * f.d + q.val) = Signed.encode (X i q) := fun i q =>
    ⟨(hX i q).1, (hy1_modS _ (Finset.disjoint_left.mp hdisjLeft mat_idx_mem_footprint)).trans
      (hX i q).2⟩
  obtain ⟨y2, hy2, hy2s, hy2mod, hy2b0⟩ :=
    exec_phase2PackLeftCode X y1 hw hd hdisjLeft hX_y1 hy1s hy1mt
  have hy2_modS := hy1_modS.trans_self (hy2mod.mono hsub.1)
  have hy2_mt := preserves_maskTbl_of_disj hy2mod hdm.1 hy1mt
  have hY_y2 : ∀ q j, (Y q j).natAbs ≤ f.maxAbsRight ∧
      y2.mem (f.rightPtr + q.val * f.n + j.val) = Signed.encode (Y q j) := fun q j =>
    ⟨(hY q j).1, (hy2_modS _ (Finset.disjoint_left.mp hdisjRight mat_idx_mem_footprint)).trans
      (hY q j).2⟩
  obtain ⟨y3, hy3, hy3s, hy3mod, hy3b2⟩ :=
    exec_phase3PackRightCode Y y2 hw hd hdisjRight hY_y2 hy2s hy2_mt
  have hy3_modS := hy2_modS.trans_self (hy3mod.mono hsub.2.2.1)
  have hy3_b0 : ∀ idx < 7 ^ L, y3.mem (f.scratchPtr + idx) =
      Signed.encode (BandDigits.bandValue L k f.n 0 false (matOfFin X) idx) := fun idx hidx => by
    have hnot : f.scratchPtr + idx ∉ (buf2Block f).footprint := by
      simp only [Block.mem_footprint, Block.Owns, buf2Block]
      have := lt_of_lt_of_le hidx (seven_pow_le_ten_pow L)
      dsimp only [L] at this ⊢
      omega
    exact (hy3mod _ hnot).trans (hy2b0 idx hidx)
  have hy3_mt := preserves_maskTbl_of_disj hy3mod hdm.2.1 hy2_mt
  have hPackL : ∀ i < 7 ^ L,
      (BandDigits.bandValue L k f.n 0 false (matOfFin X) i).natAbs ≤ f.maxAbsLeft := fun i _ =>
    bandValue_matOfFin_natAbs_le k f.maxAbsLeft false X (fun a b => (hX a b).1) i
  have hPackR : ∀ i < 7 ^ L,
      (BandDigits.bandValue L k f.n 0 true (matOfFin fun j q => Y q j) i).natAbs ≤ f.maxAbsRight :=
    fun i _ => bandValue_matOfFin_natAbs_le k f.maxAbsRight true (fun j q => Y q j)
      (fun a b => (hY b a).1) i
  obtain ⟨y4, hy4, hy4s, hy4mod, hy4b0⟩ :=
    exec_phase4LeftButterflyCode hw _ f.maxAbsLeft hPackL hBaW y3 hy3s hy3_b0
  have hy4_modS := hy3_modS.trans_self (hy4mod.mono (Finset.union_subset hsub.1 hsub.2.1))
  have hy4_b2 : ∀ idx < 7 ^ L, y4.mem (f.scratchPtr + 2 * 10 ^ L + idx) =
      Signed.encode (BandDigits.bandValue L k f.n 0 true (matOfFin fun j q => Y q j) idx) :=
    fun idx hidx => (hy4mod _ (by
      simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, buf0Block, buf1Block]
      dsimp only [L]
      omega)).trans (hy3b2 idx hidx)
  have hy4_mt := preserves_maskTbl_of_disj hy4mod hdm.2.2.1 hy3_mt
  obtain ⟨y5, hy5, hy5s, hy5mod, hy5b2⟩ :=
    exec_phase5RightButterflyCode hw _ f.maxAbsRight hPackR hBbW y4 hy4s hy4_b2
  have hy5_modS := hy4_modS.trans_self (hy5mod.mono (Finset.union_subset hsub.2.2.1 hsub.2.1))
  have hy5_b0 : ∀ idx < 10 ^ L, y5.mem (f.scratchPtr + idx) =
      Signed.encode (lsbStages 7 10 phiCoeff L
        (BandDigits.bandValue L k f.n 0 false (matOfFin X)) idx) := fun idx hidx =>
    (hy5mod _ (by
      simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, buf2Block, buf1Block]
      dsimp only [L] at hidx ⊢
      omega)).trans (hy4b0 idx hidx)
  have hy5_mt := preserves_maskTbl_of_disj hy5mod hdm.2.2.2 hy4_mt
  set leftOut := lsbStages 7 10 phiCoeff L (BandDigits.bandValue L k f.n 0 false (matOfFin X))
  set rightOut :=
    lsbStages 7 10 psiCoeff L (BandDigits.bandValue L k f.n 0 true (matOfFin fun j q => Y q j))
  have hLeftB : ∀ idx < 10 ^ L, (leftOut idx).natAbs ≤ 3 ^ L * f.maxAbsLeft := fun idx hidx =>
    lsbStages_natAbs_le 7 10 phiCoeff 3 (fun t _ => phiCoeff_rowL1 t) L L _ f.maxAbsLeft hPackL
      le_rfl idx (by simpa only [Nat.sub_self, Nat.pow_zero, Nat.one_mul] using hidx)
  have hRightB : ∀ idx < 10 ^ L, (rightOut idx).natAbs ≤ 3 ^ L * f.maxAbsRight := fun idx hidx =>
    lsbStages_natAbs_le 7 10 psiCoeff 3 (fun t _ => psiCoeff_rowL1 t) L L _ f.maxAbsRight hPackR
      le_rfl idx (by simpa only [Nat.sub_self, Nat.pow_zero, Nat.one_mul] using hidx)
  obtain ⟨y6, hy6, hy6s, hy6mod, hy6b0⟩ := exec_phase6PointwiseMulCode hw y5 hy5s leftOut rightOut
    (3 ^ L * f.maxAbsLeft) (3 ^ L * f.maxAbsRight) hLeftB hRightB hBaW hBbW hProdW hy5_b0 hy5b2
  have hy6_modS := hy5_modS.trans_self (hy6mod.mono hsub.1)
  have hy6_mt := preserves_maskTbl_of_disj hy6mod hdm.1 hy5_mt
  obtain ⟨y7, hy7, hy7s, hy7mod, hy7b0⟩ := exec_phase7OutButterflyCode hw y6 hy6s
    (fun t => leftOut t * rightOut t) (3 ^ L * f.maxAbsLeft * (3 ^ L * f.maxAbsRight))
    (fun idx hidx => by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hLeftB idx hidx) (hRightB idx hidx))
    hOutW hy6b0
  have hy7_modS := hy6_modS.trans_self (hy7mod.mono hsub.1)
  have hy7_mt := preserves_maskTbl_of_disj hy7mod hdm.1 hy6_mt
  obtain ⟨y8, hy8, hy8mod, hy8out⟩ :=
    exec_phase8UnpackCode X Y y7 hw hn hd hdisjOut hy7s hy7_mt hy7b0
  have hcode : ExecWithin w code x y8 (rectButterflyTime f.n f.level) := by
    rw [code_eq]
    exact (hy0.seq (hy1.seq (hy2.seq (hy3.seq (hy4.seq (hy5.seq (hy6.seq (hy7.seq hy8)))))))).mono
      (rectButterfly_phase_time_le f.n f.level)
  refine ⟨y8, hcode,
    holdsRectArgs_of_eq hregs fun r hr1 hr2 =>
      ExecWithin.regs_eq hcode (preserves_code_args r hr1 hr2),
    hy8out, fun a ha => ?_⟩
  have ha' := Finset.notMem_union.mp ha
  rw [hy8mod a ha'.1, hy7_modS a ha'.2]

/-- Composed `O(n ^ 2 * (log₂ n + 1) ^ 2)` caller-safe Word-RAM execution theorem at
`f.level = rectLevelFor f.n`, covering all `2 ≤ f.n` and `f.d ≤ Nat.nthRoot 9 f.n + 1`. -/
theorem exec_rectSignedButterfly_of_nthRoot {w : ℕ} (f : RectCallFrame)
    (X : Fin f.n → Fin f.d → ℤ) (Y : Fin f.d → Fin f.n → ℤ) (x : Data 48)
    (hn2 : 2 ≤ f.n) (hd : f.d ≤ Nat.nthRoot 9 f.n + 1) (hlevel : f.level = rectLevelFor f.n)
    (hdisjOut : Disjoint (Block.mk f.outPtr (f.n * f.n)).footprint
      (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint)
    (hdisjLeft : Disjoint (Block.mk f.leftPtr (f.n * f.d)).footprint
      (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint)
    (hdisjRight : Disjoint (Block.mk f.rightPtr (f.d * f.n)).footprint
      (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint)
    (hX : ∀ i q, (X i q).natAbs ≤ f.maxAbsLeft ∧
      x.mem (f.leftPtr + i.val * f.d + q.val) = Signed.encode (X i q))
    (hY : ∀ q j, (Y q j).natAbs ≤ f.maxAbsRight ∧
      x.mem (f.rightPtr + q.val * f.n + j.val) = Signed.encode (Y q j))
    (hw : rectButterflyWidth f ≤ w) (hregs : HoldsRectArgs f x) :
    ∃ y : Data 48,
      ExecWithin w code x y (4 * 10 ^ 16 * f.n ^ 2 * (Nat.log 2 f.n + 1) ^ 2) ∧
      HoldsRectArgs f y ∧
      (∀ i j : Fin f.n,
        y.mem (f.outPtr + i.val * f.n + j.val) =
          Signed.encode (∑ q : Fin f.d, X i q * Y q j)) ∧
      (∀ a, a ∉ (Block.mk f.outPtr (f.n * f.n)).footprint ∪
        (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint →
        y.mem a = x.mem a) := by
  have hn : f.n ≤ rectMMBlockSize f.level := hlevel ▸ le_rectMMBlockSize_rectLevelFor f.n
  have hd' : f.d ≤ 4 ^ f.level :=
    hd.trans (hlevel ▸ nthRoot_nine_add_one_le_four_pow_rectLevelFor hn2)
  obtain ⟨y, hy, hargs, hout, hframe⟩ :=
    exec_rectSignedButterfly f X Y x hn hd' hdisjOut hdisjLeft hdisjRight hX hY hw hregs
  exact ⟨y, hy.mono (hlevel ▸ rectButterflyTime_le_n_sq_log_sq (by omega)), hargs, hout, hframe⟩

/-! ### Standalone flat list-output `ExecutesList` driver -/

/-- Flat word input `[n, d, level, X₀₀, …, X_{n-1,d-1}, Y₀₀, …, Y_{d-1,n-1}]` for
`rectMMProgram`. The tensor level `level` is caller-supplied in word `3`. -/
@[expose] def encodeRectMMInput (n d level : ℕ)
    (X : Fin n → Fin d → ℤ) (Y : Fin d → Fin n → ℤ) : List ℕ :=
  [n, d, level] ++
    (List.ofFn fun q : Fin (n * d) =>
      Signed.encode (X ⟨q.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ q.isLt)⟩
        ⟨q.val % d, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
          have hq : q.val < n * d := q.isLt
          have h0 : n * d = 0 := by rw [h, Nat.mul_zero]
          omega)⟩)) ++
    (List.ofFn fun q : Fin (d * n) =>
      Signed.encode (Y ⟨q.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm d n ▸ q.isLt)⟩
        ⟨q.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
          have hq : q.val < d * n := q.isLt
          have h0 : d * n = 0 := by rw [h, Nat.mul_zero]
          omega)⟩))

/-- Flat row-major signed word output `[encode (C₀₀), …, encode (C_{n-1,n-1})]`. -/
@[expose] def encodeRectMMOutput (n : ℕ) (C : Fin n → Fin n → ℤ) : List ℕ :=
  List.ofFn fun q : Fin (n * n) =>
    Signed.encode (C ⟨q.val / n, Nat.div_lt_of_lt_mul q.isLt⟩
      ⟨q.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
        have hq : q.val < n * n := q.isLt
        have h0 : n * n = 0 := by rw [h, Nat.mul_zero]
        omega)⟩)

/-- Structured list-output driver wrapping `code`. -/
private def driverCode : Code Basis.standard 48 := ram[
  rT0 ← #1; rN ← *rT0;
  rT0 ← #2; rD ← *rT0;
  rT0 ← #3; rLevel ← *rT0;
  rLeftPtr ← #4;
  rTmp ← rN * rD;
  rRightPtr ← rLeftPtr + rTmp;
  rTmp2 ← rRightPtr + rTmp;
  rTmp3 ← rN * rN;
  *rTmp2 ← rTmp3;
  rT0 ← #1;
  rOutPtr ← rTmp2 + rT0;
  rScratchPtr ← rOutPtr + rTmp3;
  ⟪code⟫;
  rT0 ← #1;
  rTmp2 ← rOutPtr - rT0 ]

/-- Standalone deterministic, width-oblivious flat `Basis.standard` Word-RAM program computing
the full signed matrix product `X * Y` as a length-prefixed output list (`ExecutesList`).
The tensor level `level` is passed as a caller-supplied input word in `encodeRectMMInput`
(word `3`) and is not computed internally by this program. -/
def rectMMProgram : Program Basis.standard 48 :=
  driverCode.program rTmp2

/-- `rectMMProgram` uses no random-bit instructions. -/
theorem isRandFree_rectMMProgram : Program.IsRandFree rectMMProgram := by
  unfold rectMMProgram
  rw [Code.isRandFree_program]
  unfold driverCode
  simp only [Code.IsRandFree, true_and, and_true]
  exact isRandFree_code

/-- `rectMMProgram` never inspects the machine word width. -/
theorem not_readsWidth_rectMMProgram : ¬rectMMProgram.ReadsWidth := by
  refine Code.not_readsWidth_program ?_ rTmp2
  unfold driverCode
  simp only [Code.ReadsWidth, Op.ReadsWidth, Op.bin, reduceCtorEq, false_or, or_false]
  exact not_readsWidth_code

/-- Canonical `RectCallFrame` allocated by `rectMMProgram` past its flat input list. -/
@[expose] def driverFrame (n d level maxAbsLeft maxAbsRight : ℕ) : RectCallFrame where
  n := n
  d := d
  level := level
  leftPtr := 4
  rightPtr := 4 + n * d
  outPtr := 5 + 2 * (n * d)
  scratchPtr := 5 + 2 * (n * d) + n * n
  maxAbsLeft := maxAbsLeft
  maxAbsRight := maxAbsRight

private theorem init_mem_encodeRectMMInput {n d level : ℕ}
    (X : Fin n → Fin d → ℤ) (Y : Fin d → Fin n → ℤ) :
    let inp := encodeRectMMInput n d level X Y
    (Data.init inp : Data 48).mem 1 = n ∧
    (Data.init inp : Data 48).mem 2 = d ∧
    (Data.init inp : Data 48).mem 3 = level ∧
    (∀ (i : Fin n) (q : Fin d),
      (Data.init inp : Data 48).mem (4 + i.val * d + q.val) = Signed.encode (X i q)) ∧
    (∀ (q : Fin d) (j : Fin n),
      (Data.init inp : Data 48).mem (4 + n * d + q.val * n + j.val) = Signed.encode (Y q j)) := by
  intro inp
  have hInit := Block.holdsList_init (r := 48) inp
  have hmem_at : ∀ (j : ℕ) (hj : j < inp.length),
      (Data.init inp : Data 48).mem (1 + j) = inp[j] := fun j hj => hInit.get j hj
  have hlen : inp.length = 3 + n * d + d * n := by
    simp only [inp, encodeRectMMInput, List.length_append, List.length_cons, List.length_nil,
      List.length_ofFn]
  refine ⟨by simpa only [Nat.add_zero, inp, encodeRectMMInput, List.cons_append, List.nil_append,
        List.getElem_cons_zero] using hmem_at 0 (by omega),
    by simpa only [inp, encodeRectMMInput, List.cons_append, List.nil_append,
        List.getElem_cons_succ, List.getElem_cons_zero] using hmem_at 1 (by omega),
    by simpa only [inp, encodeRectMMInput, List.cons_append, List.nil_append,
        List.getElem_cons_succ, List.getElem_cons_zero] using hmem_at 2 (by omega),
    fun i q => ?_, fun q j => ?_⟩
  · have hiq : i.val * d + q.val < n * d := by stride_omega [i.isLt, q.isLt]
    have hget := hmem_at (3 + (i.val * d + q.val)) (by omega)
    rw [show 1 + (3 + (i.val * d + q.val)) = 4 + i.val * d + q.val by omega] at hget
    rw [hget]
    simp only [inp, encodeRectMMInput]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons,
        List.length_nil, List.length_ofFn]; omega),
      List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [List.length_cons, List.length_nil,
      show 3 + (i.val * d + q.val) - 3 = i.val * d + q.val by omega, List.getElem_ofFn]
    congr 2
    · exact Fin.ext (Nat.mul_add_div_of_lt i.val q.isLt)
    · exact Fin.ext ((Nat.mul_add_mod_self_right ..).trans (Nat.mod_eq_of_lt q.isLt))
  · have hqj : q.val * n + j.val < d * n := by stride_omega [q.isLt, j.isLt]
    have hget := hmem_at (3 + n * d + (q.val * n + j.val)) (by omega)
    rw [show 1 + (3 + n * d + (q.val * n + j.val)) = 4 + n * d + q.val * n + j.val by omega] at hget
    rw [hget]
    simp only [inp, encodeRectMMInput]
    rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons,
      List.length_nil, List.length_ofFn]; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
      show 3 + n * d + (q.val * n + j.val) - (3 + n * d) = q.val * n + j.val by omega,
      List.getElem_ofFn]
    congr 2
    · exact Fin.ext (Nat.mul_add_div_of_lt q.val j.isLt)
    · exact Fin.ext ((Nat.mul_add_mod_self_right ..).trans (Nat.mod_eq_of_lt j.isLt))

/-- End-to-end `ExecutesList` certificate for `rectMMProgram` on canonical `Cslib.WordRAM`. -/
theorem executesList_rectMMProgram {w n d level maxAbsLeft maxAbsRight : ℕ}
    (X : Fin n → Fin d → ℤ) (Y : Fin d → Fin n → ℤ)
    (hn : n ≤ rectMMBlockSize level) (hd : d ≤ 4 ^ level)
    (hX : ∀ i q, (X i q).natAbs ≤ maxAbsLeft) (hY : ∀ q j, (Y q j).natAbs ≤ maxAbsRight)
    (hw : rectButterflyWidth (driverFrame n d level maxAbsLeft maxAbsRight) ≤ w) :
    ∃ steps : ℕ,
      ExecutesList w rectMMProgram (.init (encodeRectMMInput n d level X Y))
        (encodeRectMMOutput n fun i j => ∑ q : Fin d, X i q * Y q j) steps ∧
      steps ≤ rectButterflyTime n level + 18 := by
  set f := driverFrame n d level maxAbsLeft maxAbsRight
  set inp := encodeRectMMInput n d level X Y
  have hfit_df : ∀ v, v ≤ 5 + 2 * (n * d) + n * n → Fits w v := fun v hv =>
    fits_of_le_widthEnv hw (by
      have hsc : 5 + 2 * (n * d) + n * n + 4 * 10 ^ (10 * level) ≤ widthEnv f :=
        (le_widthEnv_basic f).1
      omega)
  have hfc := fun (c : ℕ) (hc : c ≤ 64) => fits_const hw hc
  obtain ⟨hm1, hm2, hm3, hmX, hmY⟩ := init_mem_encodeRectMMInput (level := level) X Y
  change (Data.init inp : Data 48).mem 1 = n at hm1
  change (Data.init inp : Data 48).mem 2 = d at hm2
  change (Data.init inp : Data 48).mem 3 = level at hm3
  change ∀ (i : Fin n) (q : Fin d),
    (Data.init inp : Data 48).mem (4 + i.val * d + q.val) = Signed.encode (X i q) at hmX
  change ∀ (q : Fin d) (j : Fin n),
    (Data.init inp : Data 48).mem (4 + n * d + q.val * n + j.val) = Signed.encode (Y q j) at hmY
  have hrun : ∃ y, ExecWithin w driverCode (.init inp) y (rectButterflyTime n level + 17) ∧
      outputList y.mem (y.regs rTmp2) =
        encodeRectMMOutput n (fun i j => ∑ q : Fin d, X i q * Y q j) ∧
      Fits w (y.regs rTmp2 + (encodeRectMMOutput n
        (fun i j => ∑ q : Fin d, X i q * Y q j)).length) := by
    unfold driverCode
    refine (WP.seq ?_).exists_execWithin
    wram_exec [hfc 1 (by decide), hfc 2 (by decide), hfc 3 (by decide), hfc 4 (by decide),
      hm1, hm2, hm3, hfit_df (n * d) (by omega), hfit_df (4 + n * d) (by omega),
      hfit_df (4 + n * d + n * d) (by omega), hfit_df (n * n) (by omega),
      hfit_df (4 + n * d + n * d + 1) (by omega),
      hfit_df (4 + n * d + n * d + 1 + n * n) (by omega)]
    have hdisjOut : Disjoint (Block.mk f.outPtr (f.n * f.n)).footprint
        (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint :=
      Finset.disjoint_left.mpr fun _ ha hb => by
        simp only [Block.mem_footprint, Block.Owns, f, driverFrame] at ha hb; omega
    have hdisjLeft : Disjoint (Block.mk f.leftPtr (f.n * f.d)).footprint
        (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint :=
      Finset.disjoint_left.mpr fun _ ha hb => by
        simp only [Block.mem_footprint, Block.Owns, f, driverFrame] at ha hb; omega
    have hdisjRight : Disjoint (Block.mk f.rightPtr (f.d * f.n)).footprint
        (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint :=
      Finset.disjoint_left.mpr fun _ ha hb => by
        simp only [Block.mem_footprint, Block.Owns, f, driverFrame] at ha hb
        have : d * n = n * d := Nat.mul_comm d n; omega
    wram_call (exec_rectSignedButterfly f X Y _ hn hd hdisjOut hdisjLeft hdisjRight
      (fun i q => ⟨hX i q, by
        have hne : f.leftPtr + i.val * f.d + q.val ≠ 4 + n * d + n * d := by
          dsimp only [f, driverFrame]
          have hi : i.val < n := i.isLt
          have hq : q.val < d := q.isLt
          have : i.val * d + q.val < n * d := by stride_omega [hi, hq]
          omega
        wram_simp [hne]; exact hmX i q⟩)
      (fun q j => ⟨hY q j, by
        have hne : f.rightPtr + q.val * f.n + j.val ≠ 4 + n * d + n * d := by
          dsimp only [f, driverFrame]
          have hq : q.val < d := q.isLt
          have hj : j.val < n := j.isLt
          have h1 : q.val * n + j.val < d * n := by stride_omega [hq, hj]
          have h2 : d * n = n * d := Nat.mul_comm d n
          omega
        wram_simp [hne]; exact hmY q j⟩)
      hw ⟨by wram_simp [f, driverFrame], by wram_simp [f, driverFrame],
        by wram_simp [f, driverFrame], by wram_simp [f, driverFrame],
        by wram_simp [f, driverFrame], by wram_simp [f, driverFrame]; omega,
        by wram_simp [f, driverFrame]; omega⟩)
      with z1 ⟨hz1args, hz1out, hz1frame⟩
    have hz1OutPtr : z1.regs rOutPtr = 5 + 2 * (n * d) := hz1args.2.2.2.2.2.1
    wram_exec [hfc 1 (by decide), hz1OutPtr, hfit_df (5 + 2 * (n * d) - 1) (by omega)]
    have hhdr_not : 4 + 2 * (n * d) ∉ (Block.mk f.outPtr (f.n * f.n)).footprint ∪
        (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint := by
      simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, f, driverFrame]; omega
    have hhdr_eq : z1.mem (4 + 2 * (n * d)) = n * n := by
      rw [hz1frame _ hhdr_not, show 4 + 2 * (n * d) = 4 + n * d + n * d by omega]; wram_simp
    have hreg : ((z1.set rT0 1).set rTmp2 (5 + 2 * (n * d) - 1)).regs rTmp2 = 4 + 2 * (n * d) := by
      wram_simp; omega
    refine ⟨by dsimp only [f, driverFrame]; omega, ?_, ?_⟩
    · rw [outputList_eq_iff, hreg, Data.set_mem, Data.set_mem]
      refine ⟨by rw [hhdr_eq, encodeRectMMOutput, List.length_ofFn], fun q => ?_⟩
      change z1.mem (4 + 2 * (n * d) + 1 + q.val) =
        (encodeRectMMOutput n (fun i j => ∑ q : Fin d, X i q * Y q j))[q.val]
      have hq_lt : q.val < n * n := by
        simpa only [encodeRectMMOutput, List.length_ofFn] using q.isLt
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h => by
        have : n * n = 0 := by rw [h, Nat.mul_zero]
        omega
      have hdiv_lt : q.val / n < n := Nat.div_lt_of_lt_mul hq_lt
      have hmod_lt : q.val % n < n := Nat.mod_lt _ hn_pos
      have haddr : 4 + 2 * (n * d) + 1 + q.val = f.outPtr + (q.val / n) * n + q.val % n := by
        dsimp only [f, driverFrame]; have := Nat.div_add_mod q.val n; linarith
      rw [haddr]
      simp only [encodeRectMMOutput, List.getElem_ofFn]
      exact hz1out ⟨q.val / n, hdiv_lt⟩ ⟨q.val % n, hmod_lt⟩
    · rw [hreg, encodeRectMMOutput, List.length_ofFn]; exact hfit_df _ (by omega)
  obtain ⟨y, ⟨m, hm, hex⟩, hout, hfit⟩ := hrun
  exact ⟨m + 1, hout ▸ hex.executesList rTmp2 (by rwa [hout]), by omega⟩

/-- Composed `O(n ^ 2 * (log₂ n + 1) ^ 2)` end-to-end `ExecutesList` theorem for `rectMMProgram`
at caller-supplied `level = rectLevelFor n`, covering all `2 ≤ n` and
`d ≤ Nat.nthRoot 9 n + 1`. -/
theorem executesList_rectMMProgram_of_nthRoot {w n d maxAbsLeft maxAbsRight : ℕ}
    (X : Fin n → Fin d → ℤ) (Y : Fin d → Fin n → ℤ)
    (hn2 : 2 ≤ n) (hd : d ≤ Nat.nthRoot 9 n + 1)
    (hX : ∀ i q, (X i q).natAbs ≤ maxAbsLeft) (hY : ∀ q j, (Y q j).natAbs ≤ maxAbsRight)
    (hw : rectButterflyWidth (driverFrame n d (rectLevelFor n) maxAbsLeft maxAbsRight) ≤ w) :
    ∃ steps : ℕ,
      ExecutesList w rectMMProgram (.init (encodeRectMMInput n d (rectLevelFor n) X Y))
        (encodeRectMMOutput n fun i j => ∑ q : Fin d, X i q * Y q j) steps ∧
      steps ≤ 4 * 10 ^ 16 * n ^ 2 * (Nat.log 2 n + 1) ^ 2 + 18 := by
  obtain ⟨steps, hex, hsteps⟩ := executesList_rectMMProgram X Y
    (le_rectMMBlockSize_rectLevelFor n)
    (hd.trans (nthRoot_nine_add_one_le_four_pow_rectLevelFor hn2)) hX hY hw
  exact ⟨steps, hex, hsteps.trans
    (Nat.add_le_add_right (rectButterflyTime_le_n_sq_log_sq (by omega)) 18)⟩

end Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly
