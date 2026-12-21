/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.BaseCaseBSearch
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Preliminaries
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Primitives
public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.Structured

import CslibFrontier.Algorithms.WordRAM.MergeSort
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.StrideOmega

/-!
# Working-Memory Layout and Coordinate-Key Sorting for `[Chan2008]` Dominance Search

This module defines the scratch-memory layout (`chanKeyBase`, `chanSortPermBase`, `chanTmpPtsBase`,
`chanLevelBase`, `chanStackBase`) and unsigned dominance coordinate key `domCoordKey`, and
implements and verifies `buildCoordKeysAndSortCode`: it evaluates `domCoordKey` for every active
red/blue point, sorts the points via `MergeSort.mergeSortPerm.rename msMap`, and scatters the
sorted point list into the dominance level array `chanLevelBase work d t + c * (2 * t)`.

## Main definitions

* `chanKeyBase`, `chanSortPermBase`, `chanTmpPtsBase`, `chanLevelBase`, `chanStackBase`:
  working-memory layout offsets for coordinate sorting and dominance DFS levels.
* `domCoordKey`: unsigned integer dominance key encoding red-before-blue tie breaking.
* `buildCoordKeysAndSortCode`: key-generation, merge-sort, and scatter subroutine.

## Main results

* `domCoordKey_red_le_blue_iff`, `domCoordKey_blue_le_red_iff`: key-order equivalences linking
  integer key comparisons to shifted dominance inequalities.
* `exec_buildCoordKeysAndSortCode`, `preserves_buildCoordKeysAndSortCode`: correctness,
  `O(sz log sz)` step bound, memory footprint, and register preservation for coordinate sorting.

## Implementation notes

`buildCoordKeysAndSortCode` is kept opaque to keep `MergeSort` as a private implementation
import, exposing `exec_buildCoordKeysAndSortCode`, `preserves_buildCoordKeysAndSortCode`,
`not_readsWidth_buildCoordKeysAndSortCode`, and `isRandFree_buildCoordKeysAndSortCode` as its
verified interface.

## References

* [T. M. Chan, *All-Pairs Shortest Paths with Real Weights in O(n³ / log n) Time*][Chan2008]
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

open Cslib.WordRAM
open ChanDomReg

/-! ## Working-Memory Layout Offsets and Dominance Coordinate Keys -/

/-- Base address of the coordinate-key scratch array (`2 * t` words). -/
abbrev chanKeyBase (work d : ℕ) : ℕ := work + 2 * d

/-- Base address of the merge-sort output permutation array (`2 * t` words). -/
abbrev chanSortPermBase (work d t : ℕ) : ℕ := work + 2 * d + 2 * t

/-- Base address of the temporary point buffer (`2 * t` words). -/
abbrev chanTmpPtsBase (work d t : ℕ) : ℕ := work + 2 * d + 4 * t

/-- Base address of the `d` per-coordinate sorted point arrays (`d * (2 * t)` words). -/
abbrev chanLevelBase (work d t : ℕ) : ℕ := work + 2 * d + 6 * t

/-- Base address of the explicit dominance-DFS stack (`3 * d * t` words). -/
abbrev chanStackBase (work d t : ℕ) : ℕ := work + 2 * d + 6 * t + d * (2 * t)

attribute [local wram_arith]
  chanKeyBase chanSortPermBase chanTmpPtsBase chanLevelBase chanStackBase

/-- An entry at coordinate `c < c'` stays strictly below the start of coordinate `c'`. -/
theorem chanLevel_add_lt_of_lt {work d t c c' q : ℕ}
    (hcc : c < c') (hq : q < 2 * t) :
    chanLevelBase work d t + c * (2 * t) + q < chanLevelBase work d t + c' * (2 * t) := by
  stride_omega

/-- Every entry in the level arrays (`c < d`, `q < 2 * t`) lies strictly below the DFS stack. -/
theorem chanLevel_add_lt_stackBase {work d t c q : ℕ}
    (hc : c < d) (hq : q < 2 * t) :
    chanLevelBase work d t + c * (2 * t) + q < chanStackBase work d t :=
  chanLevel_add_lt_of_lt hc hq

/-- Unsigned dominance key for point `pt` at coordinate `c`: red points (`pt < I.t`) receive even
keys and blue points (`I.t ≤ pt < 2 * I.t`) receive odd keys, so ties break red-before-blue. -/
@[expose] def domCoordKey (I : ZeroTriangleInstance) (M b0 : ℕ) (π : List ℕ) (c pt : ℕ) : ℕ :=
  let u := π.getD c 0
  let w := π.getD (c + 1) 0
  let ind := if w < u then 1 else 0
  if hu : b0 + u < I.t then
    if hw : b0 + w < I.t then
      if hred : pt < I.t then
        let a : Fin I.t := ⟨pt, hred⟩
        let sh1 := shiftSigned M (I.wAB a ⟨b0 + u, hu⟩)
        let sh2 := shiftSigned M (I.wAB a ⟨b0 + w, hw⟩)
        2 * (sh1 + (2 * M - sh2) + ind)
      else if hblue : pt - I.t < I.t then
        let b : Fin I.t := ⟨pt - I.t, hblue⟩
        let sh1 := shiftSigned M (I.wBC ⟨b0 + w, hw⟩ b)
        let sh2 := shiftSigned M (I.wBC ⟨b0 + u, hu⟩ b)
        2 * (sh1 + (2 * M - sh2)) + 1
      else 0
    else 0
  else 0

/-- Red key `≤` blue key iff the shifted dominance inequality at coordinate `c` holds. -/
theorem domCoordKey_red_le_blue_iff {I : ZeroTriangleInstance} {M b0 : ℕ} {π : List ℕ}
    {c : ℕ} {a b : Fin I.t}
    (hu : b0 + π.getD c 0 < I.t) (hw : b0 + π.getD (c + 1) 0 < I.t) :
    domCoordKey I M b0 π c a.val ≤ domCoordKey I M b0 π c (I.t + b.val) ↔
      shiftSigned M (I.wAB a ⟨b0 + π.getD c 0, hu⟩) +
        (2 * M - shiftSigned M (I.wAB a ⟨b0 + π.getD (c + 1) 0, hw⟩)) +
        (if π.getD (c + 1) 0 < π.getD c 0 then 1 else 0) ≤
        shiftSigned M (I.wBC ⟨b0 + π.getD (c + 1) 0, hw⟩ b) +
          (2 * M - shiftSigned M (I.wBC ⟨b0 + π.getD c 0, hu⟩ b)) := by
  have hnot : ¬(I.t + b.val < I.t) := by omega
  have hsub : I.t + b.val - I.t = b.val := Nat.add_sub_cancel_left I.t b.val
  have hbl : I.t + b.val - I.t < I.t := by
    rw [hsub]
    exact b.isLt
  simp only [domCoordKey, hu, hw, a.isLt, hnot, hbl, ↓reduceDIte]
  have hbf : (⟨I.t + b.val - I.t, hbl⟩ : Fin I.t) = b := Fin.ext hsub
  simp only [hbf, Fin.eta]
  omega

/-- Because red keys are even and blue keys are odd, red and blue keys are never equal. -/
theorem domCoordKey_blue_le_red_iff {I : ZeroTriangleInstance} {M b0 : ℕ} {π : List ℕ}
    {c : ℕ} {a b : Fin I.t}
    (hu : b0 + π.getD c 0 < I.t) (hw : b0 + π.getD (c + 1) 0 < I.t) :
    domCoordKey I M b0 π c (I.t + b.val) ≤ domCoordKey I M b0 π c a.val ↔
      ¬(domCoordKey I M b0 π c a.val ≤ domCoordKey I M b0 π c (I.t + b.val)) := by
  have hnot : ¬(I.t + b.val < I.t) := by omega
  have hsub : I.t + b.val - I.t = b.val := Nat.add_sub_cancel_left I.t b.val
  have hbl : I.t + b.val - I.t < I.t := by
    rw [hsub]
    exact b.isLt
  simp only [domCoordKey, hu, hw, a.isLt, hnot, hbl, ↓reduceDIte]
  omega

/-! ## Coordinate Key Computation, Merge Sort, and Scatter Subroutines -/

private def coordKeyDiffCode : Code .standard 44 := ram[
  ⟪decodeShiftCode zS7 zS11 zS9 zS10 zZero zTwo zM⟫;
  zS11 ← zTwoM - zS11;
  zS8 ← zS8 + zS11 ]

private def buildCoordKeyRedCode : Code .standard 44 := ram[
  zS6 ← zS5 * zT; zS7 ← zS6 + zS1; zS7 ← zBaseAB + zS7; zS7 ← *zS7;
  ⟪decodeShiftCode zS7 zS8 zS9 zS10 zZero zTwo zM⟫;
  zS7 ← zS6 + zS2; zS7 ← zBaseAB + zS7; zS7 ← *zS7;
  ⟪coordKeyDiffCode⟫;
  zS8 ← zS8 + zS3; zS8 ← zS8 + zS8 ]

private def buildCoordKeyBlueCode : Code .standard 44 := ram[
  zS5 ← zS5 - zT;
  zS6 ← zS2 * zT; zS7 ← zS6 + zS5; zS7 ← zBaseBC + zS7; zS7 ← *zS7;
  ⟪decodeShiftCode zS7 zS8 zS9 zS10 zZero zTwo zM⟫;
  zS6 ← zS1 * zT; zS7 ← zS6 + zS5; zS7 ← zBaseBC + zS7; zS7 ← *zS7;
  ⟪coordKeyDiffCode⟫;
  zS8 ← zS8 + zS8; zS8 ← zS8 + zOne ]

private def buildCoordKeysPreCode : Code .standard 44 := ram[
  zS14 ← zD + zD; zS14 ← zWork + zS14;
  zS15 ← zT + zT; zS15 ← zS14 + zS15;
  zS16 ← zT + zT; zS16 ← zS15 + zS16;
  zS17 ← zT + zT; zS17 ← zS16 + zS17;
  zS0 ← zT + zT; zS0 ← zCoord * zS0; zS17 ← zS17 + zS0;
  zS0 ← zWork + zCoord; zS1 ← *zS0;
  zS0 ← zS0 + zOne; zS2 ← *zS0;
  if zS2 < zS1 then [ zS3 ← #1 ] else [ zS3 ← #0 ];
  zS1 ← zB0 + zS1; zS2 ← zB0 + zS2;
  zS4 ← #0 ]

private def scatterPermLoop : Code .standard 44 := ram[
  zS4 ← #0;
  while zS4 < zK do [
    zS5 ← zS15 + zS4; zS5 ← *zS5;
    zS5 ← zS16 + zS5; zS5 ← *zS5;
    zS6 ← zS17 + zS4; *zS6 ← zS5;
    zS4 ← zS4 + zOne ] ]

/-- Computes dominance keys for `zK` points in `chanTmpPtsBase`, sorts them with
`MergeSort.mergeSortPerm`, and scatters the result into `chanLevelBase + zCoord * (2 * t)`. -/
def buildCoordKeysAndSortCode : Code .standard 44 := ram[
  ⟪buildCoordKeysPreCode⟫;
  while zS4 < zK do [
    zS5 ← zS16 + zS4; zS5 ← *zS5;
    if zS5 < zT then [ ⟪buildCoordKeyRedCode⟫ ] else [ ⟪buildCoordKeyBlueCode⟫ ];
    zS5 ← zS14 + zS4; *zS5 ← zS8;
    zS4 ← zS4 + zOne ];
  zS0 ← zK;
  ⟪MergeSort.mergeSortPerm.rename msMap⟫;
  zS16 ← zT + zT; zS16 ← zS15 + zS16;
  ⟪scatterPermLoop⟫ ]

/-- `buildCoordKeysAndSortCode` never reads word width. -/
theorem not_readsWidth_buildCoordKeysAndSortCode : ¬buildCoordKeysAndSortCode.ReadsWidth := by
  have hdiff : ¬coordKeyDiffCode.ReadsWidth := by
    simp only [coordKeyDiffCode, Code.ReadsWidth, not_readsWidth_decodeShiftCode, false_or]
    decide
  have hred : ¬buildCoordKeyRedCode.ReadsWidth := by
    simp only [buildCoordKeyRedCode, Code.ReadsWidth, not_readsWidth_decodeShiftCode, hdiff,
      false_or]
    decide
  have hblue : ¬buildCoordKeyBlueCode.ReadsWidth := by
    simp only [buildCoordKeyBlueCode, Code.ReadsWidth, not_readsWidth_decodeShiftCode, hdiff,
      false_or]
    decide
  simp only [buildCoordKeysAndSortCode, Code.ReadsWidth, hred, hblue, Code.readsWidth_rename,
    MergeSort.not_readsWidth_mergeSortPerm, false_or, or_false]
  decide

/-- `buildCoordKeysAndSortCode` is randomness-free. -/
theorem isRandFree_buildCoordKeysAndSortCode : buildCoordKeysAndSortCode.IsRandFree := by
  have hdiff : coordKeyDiffCode.IsRandFree := by
    simp only [coordKeyDiffCode, Code.IsRandFree, isRandFree_decodeShiftCode, true_and]
  have hred : buildCoordKeyRedCode.IsRandFree := by
    simp only [buildCoordKeyRedCode, Code.IsRandFree, isRandFree_decodeShiftCode, hdiff, and_true]
  have hblue : buildCoordKeyBlueCode.IsRandFree := by
    simp only [buildCoordKeyBlueCode, Code.IsRandFree, isRandFree_decodeShiftCode, hdiff, and_true]
  simp only [buildCoordKeysAndSortCode, Code.IsRandFree, hred, hblue,
    Code.isRandFree_rename _ MergeSort.isRandFree_mergeSortPerm, true_and, and_true]
  decide

private def CoordKeyKeep (i : Fin 44) : Prop :=
  i.val < 26 ∨ i = zS1 ∨ i = zS2 ∨ i = zS3 ∨ i = zS4 ∨ i = zS14 ∨
    i = zS15 ∨ i = zS16 ∨ i = zS17

private theorem preserves_coordKeyDiffCode {i : Fin 44}
    (h8 : i ≠ zS8) (h9 : i ≠ zS9) (h10 : i ≠ zS10) (h11 : i ≠ zS11) :
    coordKeyDiffCode.Preserves i := by
  have hd := preserves_decodeShiftCode (src := zS7) (dst := zS11) (mag := zS9) (sgn := zS10)
    (zero := zZero) (two := zTwo) (M := zM) h11 h9 h10
  simp only [coordKeyDiffCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    hd, true_and]
  exact ⟨h11.symm, h8.symm⟩

private theorem coordKeyKeep_ne {i : Fin 44} (hi : CoordKeyKeep i) :
    i ≠ zS5 ∧ i ≠ zS6 ∧ i ≠ zS7 ∧ i ≠ zS8 ∧ i ≠ zS9 ∧ i ≠ zS10 ∧ i ≠ zS11 := by
  rcases hi with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [ne_eq, Fin.ext_iff, zS5, zS6, zS7, zS8, zS9, zS10, zS11]
    omega
  all_goals decide

private theorem preserves_buildCoordKeyRedCode {i : Fin 44} (hi : CoordKeyKeep i) :
    buildCoordKeyRedCode.Preserves i := by
  obtain ⟨_, h6, h7, h8, h9, h10, h11⟩ := coordKeyKeep_ne hi
  have hd := preserves_decodeShiftCode (src := zS7) (dst := zS8) (mag := zS9) (sgn := zS10)
    (zero := zZero) (two := zTwo) (M := zM) h8 h9 h10
  have hdiff := preserves_coordKeyDiffCode h8 h9 h10 h11
  simp only [buildCoordKeyRedCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    hd, hdiff, true_and]
  exact ⟨h6.symm, h7.symm, h7.symm, h7.symm, h7.symm, h7.symm, h7.symm, h8.symm, h8.symm⟩

private theorem preserves_buildCoordKeyBlueCode {i : Fin 44} (hi : CoordKeyKeep i) :
    buildCoordKeyBlueCode.Preserves i := by
  obtain ⟨h5, h6, h7, h8, h9, h10, h11⟩ := coordKeyKeep_ne hi
  have hd := preserves_decodeShiftCode (src := zS7) (dst := zS8) (mag := zS9) (sgn := zS10)
    (zero := zZero) (two := zTwo) (M := zM) h8 h9 h10
  have hdiff := preserves_coordKeyDiffCode h8 h9 h10 h11
  simp only [buildCoordKeyBlueCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    hd, hdiff, true_and]
  exact ⟨h5.symm, h6.symm, h7.symm, h7.symm, h7.symm, h6.symm, h7.symm, h7.symm, h7.symm,
    h8.symm, h8.symm⟩

private theorem preserves_buildCoordKeysPreCode {i : Fin 44} (hi : i.val < 26) :
    buildCoordKeysPreCode.Preserves i := by
  simp only [buildCoordKeysPreCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    Fin.ext_iff, zS0, zS1, zS2, zS3, zS4, zS14, zS15, zS16, zS17]
  omega

private theorem preserves_scatterPermLoop {i : Fin 44} (hi : i.val < 26) :
    scatterPermLoop.Preserves i := by
  simp only [scatterPermLoop, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    reduceCtorEq, not_false_eq_true, true_and, Fin.ext_iff, zS4, zS5, zS6]
  omega

/-- `buildCoordKeysAndSortCode` preserves every outer register `< 26`. -/
theorem preserves_buildCoordKeysAndSortCode {i : Fin 44} (hi : i.val < 26) :
    buildCoordKeysAndSortCode.Preserves i := by
  have hpre := preserves_buildCoordKeysPreCode hi
  have hred := preserves_buildCoordKeyRedCode (Or.inl hi)
  have hblue := preserves_buildCoordKeyBlueCode (Or.inl hi)
  have hsc := preserves_scatterPermLoop hi
  have hms : (MergeSort.mergeSortPerm.rename msMap).Preserves i :=
    Code.preserves_rename_of_forall_ne MergeSort.mergeSortPerm msMap i fun j heq =>
      ne_of_lt_26_le hi (msMap_ge_26 j) heq.symm
  simp only [buildCoordKeysAndSortCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    reduceCtorEq, not_false_eq_true, true_and, and_true, hpre, hred, hblue, hms, hsc,
    Fin.ext_iff, zS0, zS4, zS5, zS16]
  omega

private structure CoordKeyDecodeRegs (u y : Data 44) : Prop where
  zero : y.regs zZero = u.regs zZero
  two : y.regs zTwo = u.regs zTwo
  m : y.regs zM = u.regs zM
  twoM : y.regs zTwoM = u.regs zTwoM
  baseAB : y.regs zBaseAB = u.regs zBaseAB
  baseBC : y.regs zBaseBC = u.regs zBaseBC
  t : y.regs zT = u.regs zT
  s1 : y.regs zS1 = u.regs zS1
  s2 : y.regs zS2 = u.regs zS2
  s5 : y.regs zS5 = u.regs zS5
  s6 : y.regs zS6 = u.regs zS6

private theorem exec_coordKeyDiffCode {w M v1 : ℕ} {z : ℤ} (u : Data 44)
    (hu7 : u.regs zS7 = Signed.encode z) (hz : z.natAbs ≤ M)
    (hu8 : u.regs zS8 = v1) (hv1 : v1 ≤ 2 * M)
    (hu0 : u.regs zZero = 0) (hu2 : u.regs zTwo = 2) (huM : u.regs zM = M)
    (hu2M : u.regs zTwoM = 2 * M) (hfit : Fits w (8 * M + 4)) :
    ∃ y, ExecWithin w coordKeyDiffCode u y 9 ∧
      y.mem = u.mem ∧ y.regs zS8 = v1 + (2 * M - shiftSigned M z) ∧
      ∀ i : Fin 44, i ≠ zS8 → i ≠ zS9 → i ≠ zS10 → i ≠ zS11 → y.regs i = u.regs i := by
  have hsh2_le := shiftSigned_le_two_mul hz
  obtain ⟨u₂, hu2_ex, hu2_sh, hu2_m, hu2_p⟩ := exec_decodeShiftCode (r := 44) (w := w) (M := M)
    (src := zS7) (dst := zS11) (mag := zS9) (sgn := zS10) (zero := zZero) (two := zTwo)
    (regM := zM) (by decide) u hu7 hz hu0 hu2 huM (by fits)
  have hu2_8 : u₂.regs zS8 = v1 := (hu2_p zS8 (by decide) (by decide) (by decide)).trans hu8
  have hu2_2M : u₂.regs zTwoM = 2 * M :=
    (hu2_p zTwoM (by decide) (by decide) (by decide)).trans hu2M
  have htail : ∃ y, ExecWithin w (ram[ zS11 ← zTwoM - zS11; zS8 ← zS8 + zS11 ]) u₂ y 2 ∧
      y.mem = u₂.mem ∧ y.regs zS8 = v1 + (2 * M - shiftSigned M z) := by
    wram_exec (disch := first | assumption | fits | omega) [hu2_2M, hu2_sh, hu2_8]
    exact ⟨rfl, by wram_simp⟩
  obtain ⟨y, hy_ex, hym, hy8⟩ := htail
  have hfull : ExecWithin w coordKeyDiffCode u y 9 := (hu2_ex.seq hy_ex).mono (by omega)
  exact ⟨y, hfull, hym.trans hu2_m, hy8, fun i h8 h9 h10 h11 =>
    hfull.regs_eq (preserves_coordKeyDiffCode h8 h9 h10 h11)⟩

private theorem exec_decodeShift_coordKey {w M : ℕ} {z : ℤ} (u : Data 44)
    (hu7 : u.regs zS7 = Signed.encode z) (hz : z.natAbs ≤ M)
    (hu0 : u.regs zZero = 0) (hu2 : u.regs zTwo = 2) (huM : u.regs zM = M)
    (hfit : Fits w (8 * M + 4)) :
    ∃ u₁, ExecWithin w (decodeShiftCode zS7 zS8 zS9 zS10 zZero zTwo zM) u u₁ 7 ∧
      u₁.regs zS8 = shiftSigned M z ∧ u₁.mem = u.mem ∧
      (∀ i, i ≠ zS8 → i ≠ zS9 → i ≠ zS10 → u₁.regs i = u.regs i) ∧
      CoordKeyDecodeRegs u u₁ := by
  obtain ⟨u₁, hex, hsh, hm, hp⟩ := exec_decodeShiftCode (r := 44) (w := w) (M := M)
    (src := zS7) (dst := zS8) (mag := zS9) (sgn := zS10)
    (zero := zZero) (two := zTwo) (regM := zM) (by decide) u hu7 hz hu0 hu2 huM (by fits)
  refine ⟨u₁, hex, hsh, hm, hp, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact hp _ (by decide) (by decide) (by decide)

private theorem exec_buildCoordKeyRed {w bAB bBC bAC M b0 c pt bu bw ind t : ℕ}
    {I : ZeroTriangleInstance} {π : List ℕ} (s : Data 44) (ht : I.t = t)
    (hmat : MatrixMem I bAB bBC bAC M s.mem) (hred : pt < t)
    (hbu_lt : bu < I.t) (hbw_lt : bw < I.t)
    (hbu_eq : bu = b0 + π.getD c 0) (hbw_eq : bw = b0 + π.getD (c + 1) 0)
    (hind_eq : ind = if π.getD (c + 1) 0 < π.getD c 0 then 1 else 0)
    (hsT : s.regs zT = t) (hsAB : s.regs zBaseAB = bAB) (hsM : s.regs zM = M)
    (hs2M : s.regs zTwoM = 2 * M) (hs0 : s.regs zZero = 0) (hs2 : s.regs zTwo = 2)
    (hss1 : s.regs zS1 = bu) (hss2 : s.regs zS2 = bw) (hss3 : s.regs zS3 = ind)
    (hss5 : s.regs zS5 = pt)
    (hfit_val : Fits w (8 * M + 4)) (hfit_addr : Fits w (bAB + t * t + 2)) :
    ∃ y, ExecWithin w buildCoordKeyRedCode s y 26 ∧
      y.mem = s.mem ∧ y.regs zS8 = domCoordKey I M b0 π c pt ∧
      ∀ i : Fin 44, CoordKeyKeep i → y.regs i = s.regs i := by
  have hredI : pt < I.t := by omega
  have hbuI : b0 + π.getD c 0 < I.t := by omega
  have hbwI : b0 + π.getD (c + 1) 0 < I.t := by omega
  let a : Fin I.t := ⟨pt, hredI⟩
  let fu : Fin I.t := ⟨bu, hbu_lt⟩
  let fw : Fin I.t := ⟨bw, hbw_lt⟩
  have hfu_eq : fu = ⟨b0 + π.getD c 0, hbuI⟩ := Fin.ext hbu_eq
  have hfw_eq : fw = ⟨b0 + π.getD (c + 1) 0, hbwI⟩ := Fin.ext hbw_eq
  have hat_lt1 : pt * t + bu < t * t := by nlinarith [hbu_lt, ht]
  have hat_lt2 : pt * t + bw < t * t := by nlinarith [hbw_lt, ht]
  have hm_ab1 : s.mem (bAB + (pt * t + bu)) = Signed.encode (I.wAB a fu) := by
    simpa [ht, a, fu] using hmat.ab a fu
  have hm_ab2 : s.mem (bAB + (pt * t + bw)) = Signed.encode (I.wAB a fw) := by
    simpa [ht, a, fw] using hmat.ab a fw
  have hsh1_le := shiftSigned_le_two_mul (hmat.boundAB a fu)
  have hsh2_le := shiftSigned_le_two_mul (hmat.boundAB a fw)
  have hind_le : ind ≤ 1 := by
    rw [hind_eq]
    split_ifs <;> omega
  have hrun : ∃ y, ExecWithin w buildCoordKeyRedCode s y 26 ∧
      y.mem = s.mem ∧ y.regs zS8 = domCoordKey I M b0 π c pt := by
    refine WP.exists_execWithin ?_
    unfold buildCoordKeyRedCode
    wram_exec (disch := first | assumption | fits | omega) [hss5, hsT, hss1, hsAB, hm_ab1]
    refine WP.of_spec (exec_decodeShift_coordKey _ (by wram_simp) (hmat.boundAB a fu)
      (by wram_simp [hs0]) (by wram_simp [hs2]) (by wram_simp [hsM]) hfit_val) ?_
    rintro u₁ ⟨hu1_sh, hu1_m, hu1_p, hu1_regs⟩
    have hu1_0 : u₁.regs zZero = 0 := by wram_simp [hu1_regs.zero, hs0]
    have hu1_t2 : u₁.regs zTwo = 2 := by wram_simp [hu1_regs.two, hs2]
    have hu1_M : u₁.regs zM = M := by wram_simp [hu1_regs.m, hsM]
    have hu1_2M : u₁.regs zTwoM = 2 * M := by wram_simp [hu1_regs.twoM, hs2M]
    have hu1_AB : u₁.regs zBaseAB = bAB := by wram_simp [hu1_regs.baseAB, hsAB]
    have hu1_2 : u₁.regs zS2 = bw := by wram_simp [hu1_regs.s2, hss2]
    have hu1_6 : u₁.regs zS6 = pt * t := by wram_simp [hu1_regs.s6]
    wram_exec (disch := first | assumption | fits | omega) [hu1_6, hu1_2, hu1_AB, hu1_m, hm_ab2]
    refine WP.of_spec (exec_coordKeyDiffCode _ (by wram_simp) (hmat.boundAB a fw)
      (by wram_simp [hu1_sh]) hsh1_le (by wram_simp [hu1_0]) (by wram_simp [hu1_t2])
      (by wram_simp [hu1_M]) (by wram_simp [hu1_2M]) hfit_val) ?_
    rintro u₂ ⟨hu2_m, hu2_8, hu2_p⟩
    have hu2_3 : u₂.regs zS3 = ind := by
      have h1 := hu2_p zS3 (by decide) (by decide) (by decide) (by decide)
      have h2 := hu1_p zS3 (by decide) (by decide) (by decide)
      wram_simp [hss3] at h1 h2
      exact h1.trans h2
    wram_exec (disch := first | assumption | fits | omega) [hu2_8, hu2_3]
    refine ⟨by wram_simp [hu2_m, hu1_m], ?_⟩
    wram_simp
    simp only [domCoordKey, hbuI, hbwI, hredI, ↓reduceDIte, ← hfu_eq, ← hfw_eq, ← hind_eq, a]
    omega
  obtain ⟨y, he, hm, h8⟩ := hrun
  exact ⟨y, he, hm, h8, fun i hi => he.regs_eq (preserves_buildCoordKeyRedCode hi)⟩

private theorem exec_buildCoordKeyBlue {w bAB bBC bAC M b0 c pt bu bw t : ℕ}
    {I : ZeroTriangleInstance} {π : List ℕ} (s : Data 44) (ht : I.t = t)
    (hmat : MatrixMem I bAB bBC bAC M s.mem) (hge : t ≤ pt) (hlt : pt < 2 * t)
    (hbu_lt : bu < I.t) (hbw_lt : bw < I.t)
    (hbu_eq : bu = b0 + π.getD c 0) (hbw_eq : bw = b0 + π.getD (c + 1) 0)
    (hsT : s.regs zT = t) (hsBC : s.regs zBaseBC = bBC) (hsM : s.regs zM = M)
    (hs2M : s.regs zTwoM = 2 * M) (hs0 : s.regs zZero = 0) (hs1 : s.regs zOne = 1)
    (hs2 : s.regs zTwo = 2) (hss1 : s.regs zS1 = bu) (hss2 : s.regs zS2 = bw)
    (hss5 : s.regs zS5 = pt)
    (hfit_val : Fits w (8 * M + 4)) (hfit_addr : Fits w (bBC + t * t + 2 * t + 2)) :
    ∃ y, ExecWithin w buildCoordKeyBlueCode s y 28 ∧
      y.mem = s.mem ∧ y.regs zS8 = domCoordKey I M b0 π c pt ∧
      ∀ i : Fin 44, CoordKeyKeep i → y.regs i = s.regs i := by
  have hredI : ¬(pt < I.t) := by omega
  have hblI : pt - I.t < I.t := by omega
  have hbuI : b0 + π.getD c 0 < I.t := by omega
  have hbwI : b0 + π.getD (c + 1) 0 < I.t := by omega
  let b : Fin I.t := ⟨pt - I.t, hblI⟩
  let fu : Fin I.t := ⟨bu, hbu_lt⟩
  let fw : Fin I.t := ⟨bw, hbw_lt⟩
  have hfu_eq : fu = ⟨b0 + π.getD c 0, hbuI⟩ := Fin.ext hbu_eq
  have hfw_eq : fw = ⟨b0 + π.getD (c + 1) 0, hbwI⟩ := Fin.ext hbw_eq
  have hbt_lt1 : bw * t + (pt - t) < t * t := by
    have : bw + 1 ≤ t := by omega
    have : pt - t < t := by omega
    nlinarith
  have hbt_lt2 : bu * t + (pt - t) < t * t := by
    have : bu + 1 ≤ t := by omega
    have : pt - t < t := by omega
    nlinarith
  have hm_bc1 : s.mem (bBC + (bw * t + (pt - t))) = Signed.encode (I.wBC fw b) := by
    simpa [ht, b, fw] using hmat.bc fw b
  have hm_bc2 : s.mem (bBC + (bu * t + (pt - t))) = Signed.encode (I.wBC fu b) := by
    simpa [ht, b, fu] using hmat.bc fu b
  have hsh1_le := shiftSigned_le_two_mul (hmat.boundBC fw b)
  have hsh2_le := shiftSigned_le_two_mul (hmat.boundBC fu b)
  have hrun : ∃ y, ExecWithin w buildCoordKeyBlueCode s y 28 ∧
      y.mem = s.mem ∧ y.regs zS8 = domCoordKey I M b0 π c pt := by
    refine WP.exists_execWithin ?_
    unfold buildCoordKeyBlueCode
    wram_exec (disch := first | assumption | fits | omega) [hss5, hsT, hss2, hsBC, hm_bc1]
    refine WP.of_spec (exec_decodeShift_coordKey _ (by wram_simp) (hmat.boundBC fw b)
      (by wram_simp [hs0]) (by wram_simp [hs2]) (by wram_simp [hsM]) hfit_val) ?_
    rintro u₁ ⟨hu1_sh, hu1_m, hu1_p, hu1_regs⟩
    have hu1_0 : u₁.regs zZero = 0 := by wram_simp [hu1_regs.zero, hs0]
    have hu1_t2 : u₁.regs zTwo = 2 := by wram_simp [hu1_regs.two, hs2]
    have hu1_M : u₁.regs zM = M := by wram_simp [hu1_regs.m, hsM]
    have hu1_2M : u₁.regs zTwoM = 2 * M := by wram_simp [hu1_regs.twoM, hs2M]
    have hu1_BC : u₁.regs zBaseBC = bBC := by wram_simp [hu1_regs.baseBC, hsBC]
    have hu1_T : u₁.regs zT = t := by wram_simp [hu1_regs.t, hsT]
    have hu1_1 : u₁.regs zS1 = bu := by wram_simp [hu1_regs.s1, hss1]
    have hu1_5 : u₁.regs zS5 = pt - t := by wram_simp [hu1_regs.s5]
    wram_exec (disch := first | assumption | fits | omega)
      [hu1_1, hu1_T, hu1_5, hu1_BC, hu1_m, hm_bc2]
    refine WP.of_spec (exec_coordKeyDiffCode _ (by wram_simp) (hmat.boundBC fu b)
      (by wram_simp [hu1_sh]) hsh1_le (by wram_simp [hu1_0]) (by wram_simp [hu1_t2])
      (by wram_simp [hu1_M]) (by wram_simp [hu1_2M]) hfit_val) ?_
    rintro u₂ ⟨hu2_m, hu2_8, hu2_p⟩
    have hu2_o : u₂.regs zOne = 1 := by
      have h1 := hu2_p zOne (by decide) (by decide) (by decide) (by decide)
      have h2 := hu1_p zOne (by decide) (by decide) (by decide)
      wram_simp [hs1] at h1 h2
      exact h1.trans h2
    wram_exec (disch := first | assumption | fits | omega) [hu2_8, hu2_o]
    refine ⟨by wram_simp [hu2_m, hu1_m], ?_⟩
    wram_simp
    simp only [domCoordKey, hbuI, hbwI, hredI, hblI, ↓reduceDIte, ← hfu_eq, ← hfw_eq, b]
    omega
  obtain ⟨y, he, hm, h8⟩ := hrun
  exact ⟨y, he, hm, h8, fun i hi => he.regs_eq (preserves_buildCoordKeyBlueCode hi)⟩

private def CoordKeyLoopKeep (r : Fin 44) : Prop :=
  r.val < 26 ∨ r = zS1 ∨ r = zS2 ∨ r = zS3 ∨ r = zS14 ∨ r = zS16

private structure CoordKeyLoopInv (work d sz : ℕ) (keyList : List ℕ) (x : Data 44)
    (j : ℕ) (s : Data 44) : Prop where
  regs : ∀ r : Fin 44, CoordKeyLoopKeep r → s.regs r = x.regs r
  mod : Modifies (Block.mk (chanKeyBase work d) sz).footprint x.mem s.mem
  hold : Block.HoldsList (chanKeyBase work d) (keyList.take j) s.mem

private theorem exec_buildCoordKeyLoop {w bAB bBC bAC M work d t b0 c sz bu bw ind : ℕ}
    {I : ZeroTriangleInstance} {π pts : List ℕ}
    (x : Data 44) (ht : I.t = t) (hmat : MatrixMem I bAB bBC bAC M x.mem)
    (hbu_lt : bu < I.t) (hbw_lt : bw < I.t)
    (hbu_eq : bu = b0 + π.getD c 0) (hbw_eq : bw = b0 + π.getD (c + 1) 0)
    (hind_eq : ind = if π.getD (c + 1) 0 < π.getD c 0 then 1 else 0)
    (hpts_len : pts.length = sz) (hsz_le : sz ≤ 2 * t)
    (hpts_lt : ∀ p ∈ pts, p < 2 * t)
    (hpts_hold : Block.HoldsList (chanTmpPtsBase work d t) pts x.mem)
    (hdisj : MatrixBasesBefore t bAB bBC bAC work)
    (hT : x.regs zT = t) (hAB : x.regs zBaseAB = bAB) (hBC : x.regs zBaseBC = bBC)
    (hM : x.regs zM = M) (h2M : x.regs zTwoM = 2 * M)
    (hzero : x.regs zZero = 0) (ho : x.regs zOne = 1) (htwo : x.regs zTwo = 2)
    (hK : x.regs zK = sz) (h14 : x.regs zS14 = chanKeyBase work d)
    (h16 : x.regs zS16 = chanTmpPtsBase work d t)
    (h1 : x.regs zS1 = bu) (h2 : x.regs zS2 = bw) (h3 : x.regs zS3 = ind) (h4 : x.regs zS4 = 0)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d t + 2 * t + 4)) :
    ∃ y, ExecWithin w (.loop (.lt zS4 zK) (ram[
        zS5 ← zS16 + zS4; zS5 ← *zS5;
        if zS5 < zT then [ ⟪buildCoordKeyRedCode⟫ ] else [ ⟪buildCoordKeyBlueCode⟫ ];
        zS5 ← zS14 + zS4; *zS5 ← zS8;
        zS4 ← zS4 + zOne ])) x y (38 * sz + 2) ∧
      Modifies (Block.mk (chanKeyBase work d) sz).footprint x.mem y.mem ∧
      Block.HoldsList (chanKeyBase work d) (pts.map (domCoordKey I M b0 π c)) y.mem ∧
      ∀ i : Fin 44, i.val < 26 ∨ i = zS14 ∨ i = zS15 ∨ i = zS16 ∨ i = zS17 →
        y.regs i = x.regs i := by
  let keyList := pts.map (domCoordKey I M b0 π c)
  have hfit_flat : Fits w (work + 2 * d + 6 * t + d * (2 * t) + 2 * t + 4) := hfit_addr
  let P := CoordKeyLoopInv work d sz keyList x
  have hdisj_key : MatrixBasesBefore I.t bAB bBC bAC (chanKeyBase work d) := by
    subst ht
    exact hdisj.mono (by wram_omega)
  obtain ⟨y, hy, hyInv, _⟩ := ExecWithin.loop_count (B := .standard) (w := w)
    (index := zS4) (limit := zK) (N := sz) (T := 36)
    (body := ram[
      zS5 ← zS16 + zS4; zS5 ← *zS5;
      if zS5 < zT then [ ⟪buildCoordKeyRedCode⟫ ] else [ ⟪buildCoordKeyBlueCode⟫ ];
      zS5 ← zS14 + zS4; *zS5 ← zS8;
      zS4 ← zS4 + zOne ]) P (fun _ hs => (hs.regs zK (by simp [CoordKeyLoopKeep])).trans hK) (by
    intro s hs hlt
    set j := s.regs zS4
    have hlt' : s.regs zS4 < sz := hlt
    have hj_pts : j < pts.length := by omega
    set pt := pts[j]'hj_pts
    have hpt_lt : pt < 2 * t := hpts_lt pt (List.getElem_mem hj_pts)
    have hmem_pt : s.mem (chanTmpPtsBase work d t + s.regs zS4) = pt := by
      rw [Modifies.block_iff.mp hs.mod (chanTmpPtsBase work d t + j) (by wram_omega)]
      exact hpts_hold.get j hj_pts
    have hmat_s : MatrixMem I bAB bBC bAC M s.mem := hmat.of_modifies_ge hs.mod hdisj_key
    have hne_Keep {r : Fin 44} (hr : CoordKeyLoopKeep r) : r ≠ zS4 ∧ r ≠ zS5 := by
      rcases hr with h | rfl | rfl | rfl | rfl | rfl
      · exact ⟨ne_of_lt_26_le h (by decide), ne_of_lt_26_le h (by decide)⟩
      all_goals decide
    -- Store the computed key `zS8` at `chanKeyBase + j` and advance `zS4`.
    have hstore_next (u : Data 44) (hum : u.mem = s.mem)
        (hu8 : u.regs zS8 = domCoordKey I M b0 π c pt)
        (hup : ∀ i : Fin 44, CoordKeyKeep i →
          u.regs i = ((s.set zS5 (chanTmpPtsBase work d t + s.regs zS4)).set zS5 pt).regs i) :
        ∃ y, ExecWithin w (ram[ zS5 ← zS14 + zS4; *zS5 ← zS8; zS4 ← zS4 + zOne ]) u y 3 ∧
          P (j + 1) y ∧ y.regs zS4 = j + 1 := by
      have hu_r (r : Fin 44) (hr : CoordKeyLoopKeep r ∨ r = zS4) : u.regs r = s.regs r := by
        have hne : r ≠ zS5 := hr.elim (fun h => (hne_Keep h).2) (fun h => h ▸ by decide)
        simpa only [Data.set_regs, Function.update_of_ne hne] using
          hup r (by simp [CoordKeyKeep, CoordKeyLoopKeep] at hr ⊢; tauto)
      wram_exec (disch := first | assumption | ((try dsimp only [chanKeyBase]); fits) | omega)
        [(hu_r zS14 (by simp [CoordKeyLoopKeep])).trans
            ((hs.regs zS14 (by simp [CoordKeyLoopKeep])).trans h14),
         hu_r zS4 (Or.inr rfl), hu8,
         (hu_r zOne (by simp [CoordKeyLoopKeep])).trans
            ((hs.regs zOne (by simp [CoordKeyLoopKeep])).trans ho)]
      refine ⟨⟨fun r hr => by
          simpa [Data.set_regs, hne_Keep hr] using (hu_r r (Or.inl hr)).trans (hs.regs r hr),
        by
          wram_simp [Data.write_mem, hum]
          exact modifies_update_of_mem hs.mod (by omega) (by omega), ?_⟩, by wram_simp [j]⟩
      wram_simp [Data.write_mem, hum]
      have htk : keyList.take (j + 1) = keyList.take j ++ [domCoordKey I M b0 π c pt] := by
        rw [List.take_succ_eq_append_getElem (by simp [keyList, hj_pts])]
        simp [keyList, pt]
      rw [htk]
      simpa [List.length_take, keyList, hpts_len, Nat.min_eq_left (le_of_lt hlt)] using
        holdsList_append_singleton_update (v := domCoordKey I M b0 π c pt) hs.hold
    let ls {r : Fin 44} (hr : CoordKeyLoopKeep r) {v} (hx : x.regs r = v) :
        ((s.set zS5 (chanTmpPtsBase work d t + s.regs zS4)).set zS5 pt).regs r = v := by
      simpa only [Data.set_regs, Function.update_of_ne (hne_Keep hr).2] using
        (hs.regs r hr).trans hx
    refine WP.exists_execWithin ?_
    wram_exec (disch := first | assumption | ((try dsimp only [chanTmpPtsBase]); fits) | omega)
      [(hs.regs zS16 (by simp [CoordKeyLoopKeep])).trans h16,
       (hs.regs zT (by simp [CoordKeyLoopKeep])).trans hT, hmem_pt]
    · exact WP.of_spec (exec_buildCoordKeyRed _ ht hmat_s hc hbu_lt hbw_lt hbu_eq hbw_eq hind_eq
        (ls (by simp [CoordKeyLoopKeep]) hT) (ls (by simp [CoordKeyLoopKeep]) hAB)
        (ls (by simp [CoordKeyLoopKeep]) hM) (ls (by simp [CoordKeyLoopKeep]) h2M)
        (ls (by simp [CoordKeyLoopKeep]) hzero) (ls (by simp [CoordKeyLoopKeep]) htwo)
        (ls (by simp [CoordKeyLoopKeep]) h1) (ls (by simp [CoordKeyLoopKeep]) h2)
        (ls (by simp [CoordKeyLoopKeep]) h3) (by wram_simp) hfit_val
        (by
          have := hdisj.ab
          fits))
        fun u ⟨hum, hu8, hup⟩ => WP.of_spec (hstore_next u hum hu8 hup) fun y hy => ⟨by omega, hy⟩
    · exact WP.of_spec (exec_buildCoordKeyBlue _ ht hmat_s (Nat.le_of_not_lt hc) hpt_lt
        hbu_lt hbw_lt hbu_eq hbw_eq (ls (by simp [CoordKeyLoopKeep]) hT)
        (ls (by simp [CoordKeyLoopKeep]) hBC) (ls (by simp [CoordKeyLoopKeep]) hM)
        (ls (by simp [CoordKeyLoopKeep]) h2M) (ls (by simp [CoordKeyLoopKeep]) hzero)
        (ls (by simp [CoordKeyLoopKeep]) ho) (ls (by simp [CoordKeyLoopKeep]) htwo)
        (ls (by simp [CoordKeyLoopKeep]) h1) (ls (by simp [CoordKeyLoopKeep]) h2)
        (by wram_simp) hfit_val
        (by
          have := hdisj.bc
          fits))
        fun u ⟨hum, hu8, hup⟩ => WP.of_spec (hstore_next u hum hu8 hup) fun y hy => ⟨by omega, hy⟩)
    (h4 ▸ Nat.zero_le sz)
    ⟨fun _ _ => rfl, Modifies.refl _ _, h4 ▸ fun q => Fin.elim0 q⟩
  rw [h4, Nat.sub_zero] at hy
  have hhold_y := hyInv.hold
  rw [List.take_of_length_le (by simp [keyList, hpts_len])] at hhold_y
  refine ⟨y, hy.mono (by omega), hyInv.mod, hhold_y, fun i hi => hy.regs_eq ?_⟩
  have hkeep : CoordKeyKeep i := by
    simp only [CoordKeyKeep]
    tauto
  have hred := preserves_buildCoordKeyRedCode hkeep
  have hblue := preserves_buildCoordKeyBlueCode hkeep
  have hne4 : zS4 ≠ i := by
    rcases hi with h | rfl | rfl | rfl | rfl
    · exact (ne_of_lt_26_le h (by decide)).symm
    all_goals decide
  have hne5 : zS5 ≠ i := (coordKeyKeep_ne hkeep).1.symm
  simp only [Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq, reduceCtorEq,
    not_false_eq_true, true_and, hred, hblue, hne4, hne5]

private theorem exec_buildCoordKeysPreCode {w work d ds t b0 c : ℕ} {π : List ℕ} (x : Data 44)
    (hπ_hold : Block.HoldsList work π x.mem) (hπ_perm : π.Perm (List.range ds))
    (hb0_ds : b0 + ds ≤ t) (hds_le : ds ≤ d) (hc_lt : c + 1 < ds)
    (hT : x.regs zT = t) (hwork : x.regs zWork = work) (hD : x.regs zD = d)
    (hB0 : x.regs zB0 = b0) (ho : x.regs zOne = 1) (hCoord : x.regs zCoord = c)
    (hfit_val : Fits w 2) (hfit_addr : Fits w (chanStackBase work d t + 2 * t + 4)) :
    ∃ u₀, ExecWithin w buildCoordKeysPreCode x u₀ 22 ∧
      u₀.mem = x.mem ∧ (∀ i : Fin 44, i.val < 26 → u₀.regs i = x.regs i) ∧
      u₀.regs zS14 = chanKeyBase work d ∧ u₀.regs zS15 = chanSortPermBase work d t ∧
      u₀.regs zS16 = chanTmpPtsBase work d t ∧
      u₀.regs zS17 = chanLevelBase work d t + c * (2 * t) ∧
      u₀.regs zS1 = b0 + π.getD c 0 ∧ u₀.regs zS2 = b0 + π.getD (c + 1) 0 ∧
      u₀.regs zS3 = (if π.getD (c + 1) 0 < π.getD c 0 then 1 else 0) ∧ u₀.regs zS4 = 0 := by
  obtain ⟨hπ_len, hπ_lt⟩ := perm_range_getD_lt hπ_perm
  set u := π.getD c 0
  set wv := π.getD (c + 1) 0
  have hu_lt : u < ds := hπ_lt c (by omega)
  have hw_lt : wv < ds := hπ_lt (c + 1) hc_lt
  have hmem_u : x.mem (work + c) = u := holdsList_getD hπ_hold (by omega)
  have hmem_w : x.mem (work + c + 1) = wv := by
    have haddr : work + c + 1 = work + (c + 1) := by omega
    rw [haddr]
    exact holdsList_getD hπ_hold (by omega)
  have hc_le_d : c * (t + t) ≤ d * (2 * t) := by
    have h1 : c ≤ d := by omega
    have h2 : c * (t + t) = c * (2 * t) := by ring
    rw [h2]
    exact Nat.mul_le_mul_right _ h1
  have hfit_flat : Fits w (work + 2 * d + 6 * t + d * (2 * t) + 2 * t + 4) := hfit_addr
  have hkb_eq : work + (d + d) = chanKeyBase work d := by wram_omega
  have hsp_eq : chanKeyBase work d + (t + t) = chanSortPermBase work d t := by wram_omega
  have htp_eq : chanSortPermBase work d t + (t + t) = chanTmpPtsBase work d t := by wram_omega
  have hlb_eq : chanTmpPtsBase work d t + (t + t) = chanLevelBase work d t := by wram_omega
  have hc2_eq : c * (t + t) = c * (2 * t) := by ring
  have hrun : ∃ u₀, ExecWithin w buildCoordKeysPreCode x u₀ 22 ∧
      u₀.mem = x.mem ∧ u₀.regs zS14 = chanKeyBase work d ∧
      u₀.regs zS15 = chanSortPermBase work d t ∧ u₀.regs zS16 = chanTmpPtsBase work d t ∧
      u₀.regs zS17 = chanLevelBase work d t + c * (2 * t) ∧
      u₀.regs zS1 = b0 + u ∧ u₀.regs zS2 = b0 + wv ∧
      u₀.regs zS3 = (if wv < u then 1 else 0) ∧ u₀.regs zS4 = 0 := by
    by_cases hwu : wv < u
    · wram_exec (disch := first | assumption |
        ((try dsimp only [chanKeyBase, chanSortPermBase, chanTmpPtsBase, chanLevelBase]); fits) |
        omega)
        [buildCoordKeysPreCode, hD, hwork, hT, hCoord, ho, hB0, hmem_u, hmem_w, hwu,
          hkb_eq, hsp_eq, htp_eq, hlb_eq]
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hc2_eq],
        by wram_simp, by wram_simp, by wram_simp [hwu], by wram_simp⟩
    · wram_exec (disch := first | assumption |
        ((try dsimp only [chanKeyBase, chanSortPermBase, chanTmpPtsBase, chanLevelBase]); fits) |
        omega)
        [buildCoordKeysPreCode, hD, hwork, hT, hCoord, ho, hB0, hmem_u, hmem_w, hwu,
          hkb_eq, hsp_eq, htp_eq, hlb_eq]
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hc2_eq],
        by wram_simp, by wram_simp, by wram_simp [hwu], by wram_simp⟩
  obtain ⟨u₀, he, hm, h14, h15, h16, h17, h1, h2, h3, h4⟩ := hrun
  exact ⟨u₀, he, hm, fun i hi => he.regs_eq (preserves_buildCoordKeysPreCode hi),
    h14, h15, h16, h17, h1, h2, h3, h4⟩

private structure ScatterPermInv (spBase tpBase dstBase sz : ℕ) (sortedPts : List ℕ)
    (xmem : ℕ → ℕ) (j : ℕ) (s : Data 44) : Prop where
  rK : s.regs zK = sz
  rOne : s.regs zOne = 1
  r15 : s.regs zS15 = spBase
  r16 : s.regs zS16 = tpBase
  r17 : s.regs zS17 = dstBase
  mod : Modifies (Block.mk dstBase sz).footprint xmem s.mem
  hold : Block.HoldsList dstBase (sortedPts.take j) s.mem

private theorem exec_scatterPermLoop {w spBase tpBase dstBase sz : ℕ}
    {perm pts : List ℕ} (x : Data 44)
    (hperm_perm : perm.Perm (List.range sz)) (hpts_len : pts.length = sz)
    (hperm_hold : Block.HoldsList spBase perm x.mem)
    (hpts_hold : Block.HoldsList tpBase pts x.mem)
    (hdisj_sp : spBase + sz ≤ dstBase) (hdisj_tp : tpBase + sz ≤ dstBase)
    (hK : x.regs zK = sz) (ho : x.regs zOne = 1)
    (h15 : x.regs zS15 = spBase) (h16 : x.regs zS16 = tpBase) (h17 : x.regs zS17 = dstBase)
    (hfit : Fits w (dstBase + sz + 1)) :
    ∃ y, ExecWithin w scatterPermLoop x y (9 * sz + 3) ∧
      Modifies (Block.mk dstBase sz).footprint x.mem y.mem ∧
      Block.HoldsList dstBase (perm.map fun idx => pts.getD idx 0) y.mem := by
  obtain ⟨hperm_len, hperm_lt⟩ := perm_range_getD_lt hperm_perm
  let sortedPts := perm.map fun idx => pts.getD idx 0
  let Psc := ScatterPermInv spBase tpBase dstBase sz sortedPts x.mem
  refine WP.exists_execWithin ?_
  unfold scatterPermLoop
  wram_exec
  refine WP.of_spec (ExecWithin.loop_count (index := zS4) (limit := zK) (N := sz) (T := 7) Psc
    (fun _ hs => hs.rK) (by
      intro s hs hlt
      set j := s.regs zS4
      have hpj_lt : perm.getD j 0 < sz := hperm_lt j hlt
      have hmem_p : s.mem (spBase + s.regs zS4) = perm.getD j 0 := by
        rw [Modifies.block_iff.mp hs.mod _ (by dsimp only; omega)]
        exact holdsList_getD hperm_hold (by omega)
      have hmem_pt : s.mem (tpBase + perm.getD j 0) = pts.getD (perm.getD j 0) 0 := by
        rw [Modifies.block_iff.mp hs.mod _ (by dsimp only; omega)]
        exact holdsList_getD hpts_hold (by omega)
      wram_exec (disch := first | assumption | fits | omega)
        [hs.r15, hs.r16, hs.r17, hs.rOne, hmem_p, hmem_pt]
      refine ⟨⟨by wram_simp [hs.rK], by wram_simp [hs.rOne], by wram_simp [hs.r15],
        by wram_simp [hs.r16], by wram_simp [hs.r17],
        by
          wram_simp [Data.write_mem]
          exact modifies_update_of_mem hs.mod (by omega) (by omega), ?_⟩,
        by
          wram_simp
          rfl⟩
      wram_simp [Data.write_mem]
      have hj_sorted : j < sortedPts.length := by simp [sortedPts, hperm_len, hlt]
      have hj_perm : j < perm.length := by omega
      have htk : sortedPts.take (j + 1) = sortedPts.take j ++ [pts.getD (perm.getD j 0) 0] := by
        rw [List.take_succ_eq_append_getElem hj_sorted]
        simp [sortedPts, List.getD_eq_getElem?_getD, hj_perm]
      rw [htk]
      simpa [List.length_take, sortedPts, hperm_len, Nat.min_eq_left (le_of_lt hlt)] using
        holdsList_append_singleton_update (v := pts.getD (perm.getD j 0) 0) hs.hold)
    (by
      wram_simp
      exact Nat.zero_le sz)
    ⟨by wram_simp [hK], by wram_simp [ho], by wram_simp [h15], by wram_simp [h16],
     by wram_simp [h17], Modifies.refl _ _, fun q => Fin.elim0 q⟩) ?_
  rintro y ⟨hy, _⟩
  have hhold := hy.hold
  rw [List.take_of_length_le (by simp [sortedPts, hperm_len])] at hhold
  refine ⟨?_, hy.mod, hhold⟩
  wram_simp
  omega

/-- Executing `buildCoordKeysAndSortCode` sorts `pts` by `domCoordKey I M b0 π c` and writes the
sorted list into `chanLevelBase work d t + c * (2 * t)` within
`90 * sz * (⌊log₂ sz⌋ + 1) + 47 * sz + 56` steps. -/
theorem exec_buildCoordKeysAndSortCode {w bAB bBC bAC M work d ds t b0 c sz : ℕ}
    {I : ZeroTriangleInstance} {π pts : List ℕ}
    (x : Data 44) (ht : I.t = t) (hmat : MatrixMem I bAB bBC bAC M x.mem)
    (hπ_hold : Block.HoldsList work π x.mem) (hπ_perm : π.Perm (List.range ds))
    (hb0_ds : b0 + ds ≤ t) (hds_le : ds ≤ d) (hc_lt : c + 1 < ds)
    (hpts_len : pts.length = sz) (hsz_le : sz ≤ 2 * t) (hpts_lt : ∀ p ∈ pts, p < 2 * t)
    (hpts_hold : Block.HoldsList (chanTmpPtsBase work d t) pts x.mem)
    (hdisj : MatrixBasesBefore t bAB bBC bAC work)
    (hT : x.regs zT = t) (hAB : x.regs zBaseAB = bAB) (hBC : x.regs zBaseBC = bBC)
    (hM : x.regs zM = M) (h2M : x.regs zTwoM = 2 * M)
    (hwork : x.regs zWork = work) (hD : x.regs zD = d) (hB0 : x.regs zB0 = b0)
    (hzero : x.regs zZero = 0) (ho : x.regs zOne = 1) (htwo : x.regs zTwo = 2)
    (hCoord : x.regs zCoord = c) (hK : x.regs zK = sz)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d t + 2 * t + 4)) :
    ∃ y, ExecWithin w buildCoordKeysAndSortCode x y (90 * sz * (Nat.log 2 sz + 1) + 47 * sz + 56) ∧
      ∃ sortedPts : List ℕ,
        Modifies ((Block.mk (chanKeyBase work d) (4 * t)).footprint ∪
          (Block.mk (chanLevelBase work d t + c * (2 * t)) sz).footprint) x.mem y.mem ∧
        Block.HoldsList (chanLevelBase work d t + c * (2 * t)) sortedPts y.mem ∧
        sortedPts.Perm pts ∧
        sortedPts.Pairwise (fun p q => domCoordKey I M b0 π c p ≤ domCoordKey I M b0 π c q) ∧
        ∀ i : Fin 44, i.val < 26 → y.regs i = x.regs i := by
  obtain ⟨_, hπ_lt⟩ := perm_range_getD_lt hπ_perm
  -- Phase 1: precompute scratch base pointers and slab endpoints `u = π[c]`, `wv = π[c + 1]`.
  obtain ⟨u₀, hu0_ex, hu0_m, hu0_r, hu0_14, hu0_15, hu0_16, hu0_17, hu0_1, hu0_2, hu0_3, hu0_4⟩ :=
    exec_buildCoordKeysPreCode x hπ_hold hπ_perm hb0_ds hds_le hc_lt hT hwork hD hB0 ho hCoord
      (by fits) hfit_addr
  have hu_lt : π.getD c 0 < ds := hπ_lt c (by omega)
  have hw_lt : π.getD (c + 1) 0 < ds := hπ_lt (c + 1) hc_lt
  let l0 {r : Fin 44} (hr : r.val < 26) {v} (hx : x.regs r = v) := (hu0_r r hr).trans hx
  -- Phase 2: evaluate dominance keys for all `sz` points into `chanKeyBase`.
  obtain ⟨u₁, hu1_ex, hu1_mod, hu1_keys, hu1_pres⟩ := exec_buildCoordKeyLoop u₀ ht
    (hu0_m ▸ hmat) (by omega) (by omega) rfl rfl rfl hpts_len hsz_le hpts_lt (hu0_m ▸ hpts_hold)
    hdisj (l0 (by decide) hT) (l0 (by decide) hAB) (l0 (by decide) hBC) (l0 (by decide) hM)
    (l0 (by decide) h2M) (l0 (by decide) hzero) (l0 (by decide) ho) (l0 (by decide) htwo)
    (l0 (by decide) hK) hu0_14 hu0_16 hu0_1 hu0_2 hu0_3 hu0_4 hfit_val hfit_addr
  set u₁' := u₁.set zS0 sz
  have hprep_ms : ExecWithin (B := .standard) w (ram[ zS0 ← zK ]) u₁ u₁' 1 := by
    wram_exec [(hu1_pres zK (by decide)).trans (l0 (by decide) hK)]
  -- Phase 3: run `MergeSort.mergeSortPerm` on the key array to obtain a sorting permutation.
  let keyList := pts.map (domCoordKey I M b0 π c)
  have hkeyList_len : keyList.length = sz := by simp [keyList, hpts_len]
  have hc_le : c * (2 * t) + sz ≤ d * (2 * t) := by stride_omega
  obtain ⟨u₂, hu2_ex, ⟨perm, hu2_mod, hu2_hold, hu2_perm, _, hu2_pw, _, _, hu2_pb, hu2_bb⟩,
      hu2_frame⟩ :=
    ExecWithin.rename_post msMap_injective (MergeSort.mergeSortPerm_exec (w := w)
      (kb := chanKeyBase work d) (pb := chanSortPermBase work d t)
      (bb := chanLevelBase work d t + c * (2 * t)) keyList (u₁'.comap msMap)
      (show u₁'.regs zS0 = keyList.length by wram_simp [u₁', hkeyList_len])
      (show u₁'.regs zS14 = _ by wram_simp [u₁', hu1_pres zS14 (by decide), hu0_14])
      (show u₁'.regs zS15 = _ by wram_simp [u₁', hu1_pres zS15 (by decide), hu0_15])
      (show u₁'.regs zS17 = _ by wram_simp [u₁', hu1_pres zS17 (by decide), hu0_17])
      hu1_keys (by wram_omega) (by wram_omega) (hfit_addr.of_le (by wram_omega)))
  have hu2_r (r : Fin 44) (hr : r.val < 26) : u₂.regs r = u₁.regs r := by
    simpa [u₁', ne_of_lt_26_le (s := zS0) hr (by decide)] using
      hu2_frame r fun q heq => ne_of_lt_26_le hr (msMap_ge_26 q) heq.symm
  let l2 {r : Fin 44} (hr : r.val < 26) {v} (hx : x.regs r = v) : u₂.regs r = v :=
    (hu2_r r hr).trans ((hu1_pres r (.inl hr)).trans (l0 hr hx))
  have hu2_15 : u₂.regs zS15 = chanSortPermBase work d t := hu2_pb
  have hu2_17 : u₂.regs zS17 = chanLevelBase work d t + c * (2 * t) := hu2_bb
  have hu2_mod' : Modifies ((Block.mk (chanSortPermBase work d t) sz).footprint ∪
      (Block.mk (chanLevelBase work d t + c * (2 * t)) sz).footprint) u₁.mem u₂.mem :=
    hkeyList_len ▸ hu2_mod
  -- Phase 4: reload `chanTmpPtsBase` and scatter points into `chanLevelBase + c * (2 * t)`.
  set u₂' := (u₂.set zS16 (t + t)).set zS16 (chanTmpPtsBase work d t)
  have hreload : ExecWithin (B := .standard) w
      (ram[ zS16 ← zT + zT; zS16 ← zS15 + zS16 ]) u₂ u₂' 2 := by
    wram_exec (disch := first | assumption | exact hfit_addr.of_le (by wram_omega))
      [l2 (by decide) hT, hu2_15,
       show chanSortPermBase work d t + (t + t) = chanTmpPtsBase work d t by wram_omega]
  have hu2_pts : Block.HoldsList (chanTmpPtsBase work d t) pts u₂.mem :=
    hpts_hold.frame fun a _ _ => by mem_frame
  obtain ⟨y, hy_sc, hy_mod, hy_hold⟩ := exec_scatterPermLoop
    (dstBase := chanLevelBase work d t + c * (2 * t)) u₂' (hkeyList_len ▸ hu2_perm) hpts_len
    hu2_hold hu2_pts (by wram_omega) (by wram_omega)
    (by wram_simp [u₂', l2 (by decide) hK]) (by wram_simp [u₂', l2 (by decide) ho])
    (by wram_simp [u₂', hu2_15]) (by wram_simp [u₂']) (by wram_simp [u₂', hu2_17])
    (hfit_addr.of_le (by wram_omega))
  have hfull : ExecWithin w buildCoordKeysAndSortCode x y
      (90 * sz * (Nat.log 2 sz + 1) + 47 * sz + 56) := by
    have h1 : 52 * sz * Nat.clog 2 sz ≤ 52 * (sz * (Nat.log 2 sz + 1)) :=
      Nat.mul_assoc 52 sz _ ▸ Nat.mul_le_mul_left (52 * sz)
        ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
          (Nat.lt_pow_succ_log_self Nat.one_lt_two sz).le)
    have h2 : sz ≤ sz * (Nat.log 2 sz + 1) := Nat.le_mul_of_pos_right sz (by omega)
    refine (hu0_ex.seq (hu1_ex.seq (hprep_ms.seq (hu2_ex.seq
      (execWithin_append hreload hy_sc))))).mono ?_
    rw [hkeyList_len, Nat.mul_assoc 90 sz]
    omega
  let sortedPts := perm.map fun idx => pts.getD idx 0
  have hrange_map : (List.range sz).map (fun idx => pts.getD idx 0) = pts :=
    List.ext_getElem (by simp [hpts_len]) fun j hj _ => by
      have hj_len : j < pts.length := by simpa [hpts_len] using hj
      simp [List.getD_eq_getElem?_getD, hj_len]
  have hsorted_perm : sortedPts.Perm pts := hrange_map ▸ List.Perm.map _ (hkeyList_len ▸ hu2_perm)
  have hsorted_pw : sortedPts.Pairwise (fun p q =>
      domCoordKey I M b0 π c p ≤ domCoordKey I M b0 π c q) :=
    List.pairwise_map.mpr (hu2_pw.imp_of_mem fun {a b} ha hb hle => by
      have hlt {k} (hk : k ∈ perm) : k < pts.length :=
        hpts_len.symm ▸ List.mem_range.mp (hkeyList_len ▸ hu2_perm.subset hk)
      simpa [keyList, List.getD_eq_getElem?_getD, hlt ha, hlt hb] using hle)
  exact ⟨y, hfull, sortedPts, by mem_frame, hy_hold, hsorted_perm, hsorted_pw,
    fun i hi => hfull.regs_eq (preserves_buildCoordKeysAndSortCode hi)⟩

end Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad
