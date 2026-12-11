/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Preliminaries
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Primitives
public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.Structured

import CslibFrontier.Algorithms.WordRAM.BinarySearch
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Fits

/-!
# Matrix Memory Predicates and Base-Case Binary Search for `[Chan2008]`

This module defines the row-major matrix memory invariant (`MatrixMem`) and matrix-vs-workspace
disjointness predicate (`MatrixBasesBefore`), and implements and verifies `baseCaseBSearchCode`:
given a matching slab permutation `π` stored at `work[0..ds)` and a red–blue vertex pair `(a, c)`,
it binary-searches the monotone shifted-sum sequence
`r ↦ shiftSigned M (wAB a (b0 + π[r])) + shiftSigned M (wBC (b0 + π[r]) c)` for target
`3 * M - shiftSigned M (wAC a c)` in `O(log ds)` Word-RAM instructions.

## Main definitions

* `MatrixMem`: row-major memory layout and magnitude bounds (`boundAB`, `boundBC`, `boundAC`)
  for the three signed edge-weight matrices `wAB`, `wBC`, `wAC`.
* `MatrixBasesBefore`: disjointness predicate asserting all three `t × t` matrix blocks lie
  below a workspace base address.
* `baseCaseBSearchCode`: `O(log ds)` binary-search subroutine for a single `(a, c)` pair.

## Main results

* `MatrixMem.of_modifies_ge`: memory writes confined to addresses `≥ base` preserve `MatrixMem`.
* `exec_baseCaseBSearchCode`, `preserves_baseCaseBSearchCode`: correctness, `O(log ds)` step
  bound, and register preservation for base-case binary search.

## Implementation notes

`MatrixMem` stores the three matrix magnitude bounds as separate named fields (`boundAB`,
`boundBC`, `boundAC`), and `MatrixBasesBefore` packages the three matrix-vs-workspace separation
inequalities, eliminating nested `.2.1`/`.2.2` projection chains across callers. Register
preservation (`preserves_baseCaseBSearchCode`) is proved compositionally from private sub-block
preservation lemmas.

## References

* [T. M. Chan, *All-Pairs Shortest Paths with Real Weights in O(n³ / log n) Time*][Chan2008]
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

open Cslib.WordRAM
open ChanDomReg
open Cslib.Algorithms.WordRAM.BinarySearch (bisectCode bisectCode_exec
  not_readsWidth_bisectCode isRandFree_bisectCode preserves_bisectCode)

/-! ## Matrix Memory Layout and Disjointness -/

/-- Row-major memory layout and entry magnitude bounds (`≤ M`) for a `ZeroTriangleInstance`. -/
structure MatrixMem (I : ZeroTriangleInstance) (bAB bBC bAC M : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- `wAB` stored row-major at `bAB`. -/
  ab : ∀ a b : Fin I.t, mem (bAB + (a.val * I.t + b.val)) = Signed.encode (I.wAB a b)
  /-- `wBC` stored row-major at `bBC`. -/
  bc : ∀ b c : Fin I.t, mem (bBC + (b.val * I.t + c.val)) = Signed.encode (I.wBC b c)
  /-- `wAC` stored row-major at `bAC`. -/
  ac : ∀ a c : Fin I.t, mem (bAC + (a.val * I.t + c.val)) = Signed.encode (I.wAC a c)
  /-- Every `wAB` entry has magnitude at most `M`. -/
  boundAB : ∀ a b : Fin I.t, (I.wAB a b).natAbs ≤ M
  /-- Every `wBC` entry has magnitude at most `M`. -/
  boundBC : ∀ b c : Fin I.t, (I.wBC b c).natAbs ≤ M
  /-- Every `wAC` entry has magnitude at most `M`. -/
  boundAC : ∀ a c : Fin I.t, (I.wAC a c).natAbs ≤ M

/-- All three `t × t` encoded matrix blocks finish at or before address `base`. -/
structure MatrixBasesBefore (t bAB bBC bAC base : ℕ) : Prop where
  /-- `wAB` block ends at or before `base`. -/
  ab : bAB + t * t ≤ base
  /-- `wBC` block ends at or before `base`. -/
  bc : bBC + t * t ≤ base
  /-- `wAC` block ends at or before `base`. -/
  ac : bAC + t * t ≤ base

/-- Monotonicity of `MatrixBasesBefore` in the workspace base address. -/
theorem MatrixBasesBefore.mono {t bAB bBC bAC base base' : ℕ}
    (h : MatrixBasesBefore t bAB bBC bAC base) (hle : base ≤ base') :
    MatrixBasesBefore t bAB bBC bAC base' :=
  ⟨h.ab.trans hle, h.bc.trans hle, h.ac.trans hle⟩

/-- Any memory modification confined to addresses `≥ base` preserves `MatrixMem`. -/
theorem MatrixMem.of_modifies_ge {I : ZeroTriangleInstance}
    {bAB bBC bAC M base len : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hmat : MatrixMem I bAB bBC bAC M m₁)
    (hmod : Modifies (Block.mk base len).footprint m₁ m₂)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC base) :
    MatrixMem I bAB bBC bAC M m₂ where
  ab a b := by
    have hlt := List.mul_add_lt_sq a.isLt b.isLt
    have hdisj_ab := hdisj.ab
    rw [Modifies.block_iff.mp hmod _ (by dsimp only; omega)]
    exact hmat.ab a b
  bc b c := by
    have hlt := List.mul_add_lt_sq b.isLt c.isLt
    have hdisj_bc := hdisj.bc
    rw [Modifies.block_iff.mp hmod _ (by dsimp only; omega)]
    exact hmat.bc b c
  ac a c := by
    have hlt := List.mul_add_lt_sq a.isLt c.isLt
    have hdisj_ac := hdisj.ac
    rw [Modifies.block_iff.mp hmod _ (by dsimp only; omega)]
    exact hmat.ac a c
  boundAB := hmat.boundAB
  boundBC := hmat.boundBC
  boundAC := hmat.boundAC

/-! ## Base-Case Binary Search Subroutine (`O(log ds)` per `(a, c)` pair) -/

private def baseCaseEvalSumCode : Code .standard 44 := ram[
  zS8 ← zWork + zS7;
  zS8 ← *zS8;
  zS8 ← zB0 + zS8;
  zS9 ← zS2 * zT;
  zS9 ← zS9 + zS8;
  zS9 ← zBaseAB + zS9;
  zS9 ← *zS9;
  ⟪decodeShiftCode zS9 zS10 zS11 zS0 zZero zTwo zM⟫;
  zS9 ← zS8 * zT;
  zS9 ← zS9 + zS3;
  zS9 ← zBaseBC + zS9;
  zS9 ← *zS9;
  ⟪decodeShiftCode zS9 zS8 zS11 zS0 zZero zTwo zM⟫;
  zS8 ← zS10 + zS8 ]

private def baseCaseProbeCode : Code .standard 44 := ram[
  ⟪baseCaseEvalSumCode⟫;
  if zS8 < zS4 then [ zS0 ← #1 ] else [ zS0 ← #0 ] ]

private def baseCaseCheckCode : Code .standard 44 := ram[
  if zS5 < zDs then [
    zS7 ← zS5;
    ⟪baseCaseEvalSumCode⟫;
    if zS8 = zS4 then [ zAns ← #1 ] else [ zAns ← zAns ]
  ] else [ zAns ← zAns ] ]

/-- Binary-search subroutine checking whether any middle vertex in the current slab `[b0, b0 + ds)`
completes a zero-weight triangle with `(zS2, zS3) = (a, c)`. -/
def baseCaseBSearchCode : Code .standard 44 := ram[
  zS9 ← zS2 * zT;
  zS9 ← zS9 + zS3;
  zS9 ← zBaseAC + zS9;
  zS9 ← *zS9;
  ⟪decodeShiftCode zS9 zS8 zS11 zS0 zZero zTwo zM⟫;
  zS4 ← zThreeM - zS8;
  zS5 ← #0;
  zS6 ← zDs;
  ⟪bisectCode zS5 zS6 zS7 zS0 zZero zOne baseCaseProbeCode⟫;
  ⟪baseCaseCheckCode⟫ ]

private theorem not_readsWidth_baseCaseEvalSumCode : ¬baseCaseEvalSumCode.ReadsWidth := by
  simp only [baseCaseEvalSumCode, Code.ReadsWidth, not_readsWidth_decodeShiftCode, false_or]
  decide

private theorem isRandFree_baseCaseEvalSumCode : baseCaseEvalSumCode.IsRandFree := by
  simp only [baseCaseEvalSumCode, Code.IsRandFree, isRandFree_decodeShiftCode, and_true]

/-- `baseCaseBSearchCode` never reads word width. -/
theorem not_readsWidth_baseCaseBSearchCode : ¬baseCaseBSearchCode.ReadsWidth := by
  have hprobe : ¬baseCaseProbeCode.ReadsWidth := by
    simp only [baseCaseProbeCode, Code.ReadsWidth, not_readsWidth_baseCaseEvalSumCode, false_or]
    decide
  have hchk : ¬baseCaseCheckCode.ReadsWidth := by
    simp only [baseCaseCheckCode, Code.ReadsWidth, not_readsWidth_baseCaseEvalSumCode, false_or]
    decide
  simp only [baseCaseBSearchCode, Code.ReadsWidth, not_readsWidth_decodeShiftCode,
    not_readsWidth_bisectCode hprobe, hchk, false_or, or_false]
  decide

/-- `baseCaseBSearchCode` is randomness-free. -/
theorem isRandFree_baseCaseBSearchCode : baseCaseBSearchCode.IsRandFree := by
  have hprobe : baseCaseProbeCode.IsRandFree := by
    simp only [baseCaseProbeCode, Code.IsRandFree, isRandFree_baseCaseEvalSumCode, true_and]
  have hchk : baseCaseCheckCode.IsRandFree := by
    simp only [baseCaseCheckCode, Code.IsRandFree, isRandFree_baseCaseEvalSumCode, and_true]
  simp only [baseCaseBSearchCode, Code.IsRandFree, isRandFree_decodeShiftCode,
    isRandFree_bisectCode hprobe, hchk, and_true]

private def BaseCaseKeep (i : Fin 44) : Prop :=
  i.val < 26 ∨ i = zS2 ∨ i = zS3 ∨ i = zS4 ∨ i = zS5 ∨ i = zS6 ∨ i = zS7

private theorem preserves_baseCaseEvalSumCode {i : Fin 44} (hi : BaseCaseKeep i) :
    baseCaseEvalSumCode.Preserves i := by
  have hne : i ≠ zS0 ∧ i ≠ zS8 ∧ i ≠ zS9 ∧ i ≠ zS10 ∧ i ≠ zS11 := by
    rcases hi with h | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [ne_eq, Fin.ext_iff, zS0, zS8, zS9, zS10, zS11]
      omega
    all_goals decide
  obtain ⟨h0, h8, h9, h10, h11⟩ := hne
  have hd1 := preserves_decodeShiftCode (src := zS9) (dst := zS10) (mag := zS11) (sgn := zS0)
    (zero := zZero) (two := zTwo) (M := zM) h10 h11 h0
  have hd2 := preserves_decodeShiftCode (src := zS9) (dst := zS8) (mag := zS11) (sgn := zS0)
    (zero := zZero) (two := zTwo) (M := zM) h8 h11 h0
  simp only [baseCaseEvalSumCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    hd1, hd2, true_and]
  exact ⟨h8.symm, h8.symm, h8.symm, h9.symm, h9.symm, h9.symm, h9.symm,
    h9.symm, h9.symm, h9.symm, h9.symm, h8.symm⟩

private theorem preserves_baseCaseProbeCode {i : Fin 44} (hi : BaseCaseKeep i) :
    baseCaseProbeCode.Preserves i := by
  have h0 : i ≠ zS0 := by
    rcases hi with h | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ne_of_lt_26_le h (by decide)
    all_goals decide
  have hev := preserves_baseCaseEvalSumCode hi
  simp only [baseCaseProbeCode, Code.Preserves, Op.dest, ne_eq, Option.some.injEq, hev, true_and]
  exact ⟨h0.symm, h0.symm⟩

private theorem preserves_baseCaseCheckCode {i : Fin 44} (hi : i.val < 26) (hne : i ≠ zAns) :
    baseCaseCheckCode.Preserves i := by
  have h7 : i ≠ zS7 := ne_of_lt_26_le hi (by decide)
  have hev := preserves_baseCaseEvalSumCode (Or.inl hi)
  simp only [baseCaseCheckCode, Code.Preserves, Op.dest, ne_eq, Option.some.injEq, hev, true_and]
  exact ⟨⟨h7.symm, hne.symm, hne.symm⟩, hne.symm⟩

/-- `baseCaseBSearchCode` preserves every outer register `< 26` other than `zAns`. -/
theorem preserves_baseCaseBSearchCode {i : Fin 44} (hi : i.val < 26) (hne : i ≠ zAns) :
    baseCaseBSearchCode.Preserves i := by
  have hneS (s : Fin 44) (hs : 26 ≤ s.val := by decide) : i ≠ s := ne_of_lt_26_le hi hs
  have hd := preserves_decodeShiftCode (src := zS9) (dst := zS8) (mag := zS11) (sgn := zS0)
    (zero := zZero) (two := zTwo) (M := zM) (hneS zS8) (hneS zS11) (hneS zS0)
  have hbis := preserves_bisectCode (lo := zS5) (hi := zS6) (mid := zS7) (res := zS0)
    (zero := zZero) (one := zOne) (probe := baseCaseProbeCode)
    (hneS zS5) (hneS zS6) (hneS zS7) (preserves_baseCaseProbeCode (Or.inl hi))
  have hchk := preserves_baseCaseCheckCode hi hne
  simp only [baseCaseBSearchCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    hd, hbis, hchk, true_and, and_true, Fin.ext_iff, zS4, zS5, zS6, zS9]
  omega

/-- Shifted two-edge sum `shiftSigned M (wAB a (b0 + π[r])) + shiftSigned M (wBC (b0 + π[r]) c)`
evaluated along permutation `π` at rank `r`. -/
private def slabSumFn (I : ZeroTriangleInstance) (M b0 : ℕ) (π : List ℕ)
    (a c : Fin I.t) (r : ℕ) : ℕ :=
  if hr : b0 + π.getD r 0 < I.t then
    shiftSigned M (I.wAB a ⟨b0 + π.getD r 0, hr⟩) +
      shiftSigned M (I.wBC ⟨b0 + π.getD r 0, hr⟩ c)
  else 0

private theorem lowerBound_lt_eq_iff {N target : ℕ} {f : ℕ → ℕ}
    (hf : ∀ i j, i ≤ j → j < N → f i ≤ f j) :
    (Cslib.Algorithms.Lean.lowerBound (fun r => decide (f r < target)) 0 N < N ∧
      f (Cslib.Algorithms.Lean.lowerBound (fun r => decide (f r < target)) 0 N) = target) ↔
      ∃ r < N, f r = target := by
  set p := Cslib.Algorithms.Lean.lowerBound (fun r => decide (f r < target)) 0 N
  obtain ⟨_, hp_le, hlt_p, hge_p⟩ := Cslib.Algorithms.Lean.lowerBound_spec
    (fun r => decide (f r < target)) (lo := 0) (hi := N) (by
      intro m m' _ hmm' hm' ht
      simp only [decide_eq_true_eq] at ht ⊢
      have := hf m m' hmm' hm'
      omega)
  constructor
  · rintro ⟨hpN, hfp⟩
    exact ⟨p, hpN, hfp⟩
  · rintro ⟨r, hrN, hfr⟩
    have hpr : p ≤ r := by
      by_contra hlt
      have h1 := hlt_p r (Nat.zero_le r) (by omega)
      simp only [decide_eq_true_eq] at h1
      omega
    have hpN : p < N := lt_of_le_of_lt hpr hrN
    have hge : ¬(f p < target) := by
      have h1 := hge_p p le_rfl hpN
      simp only [decide_eq_false_iff_not] at h1
      exact h1
    have hle : f p ≤ f r := hf p r hpr hrN
    exact ⟨hpN, by omega⟩

private structure BaseCaseDecodeRegs (u y : Data 44) : Prop where
  s8 : y.regs zS8 = u.regs zS8
  t : y.regs zT = u.regs zT
  s3 : y.regs zS3 = u.regs zS3
  baseBC : y.regs zBaseBC = u.regs zBaseBC
  zero : y.regs zZero = u.regs zZero
  two : y.regs zTwo = u.regs zTwo
  m : y.regs zM = u.regs zM

private theorem regs_after_decodeShift_baseCase {u y : Data 44}
    (hpres : ∀ i, i ≠ zS10 → i ≠ zS11 → i ≠ zS0 → y.regs i = u.regs i) :
    BaseCaseDecodeRegs u y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact hpres _ (by decide) (by decide) (by decide)

private theorem exec_baseCaseEvalSumCode {w bAB bBC bAC M work b0 ds : ℕ}
    {I : ZeroTriangleInstance} {π : List ℕ} {a c : Fin I.t}
    (x : Data 44) (hmat : MatrixMem I bAB bBC bAC M x.mem)
    (hπ_hold : Block.HoldsList work π x.mem) (hπ_perm : π.Perm (List.range ds))
    (hb0_ds : b0 + ds ≤ I.t)
    (hT : x.regs zT = I.t) (hAB : x.regs zBaseAB = bAB) (hBC : x.regs zBaseBC = bBC)
    (hM : x.regs zM = M) (hwork : x.regs zWork = work) (hB0 : x.regs zB0 = b0)
    (hzero : x.regs zZero = 0) (htwo : x.regs zTwo = 2)
    (ha : x.regs zS2 = a.val) (hc : x.regs zS3 = c.val)
    (hmid : x.regs zS7 < ds)
    (hfit_val : Fits w (4 * M + 2))
    (hfit_addr : Fits w (max (max bAB bBC) work + I.t * I.t + ds + 2)) :
    ∃ y, ExecWithin w baseCaseEvalSumCode x y 29 ∧
      y.mem = x.mem ∧
      y.regs zS8 = slabSumFn I M b0 π a c (x.regs zS7) ∧
      ∀ i : Fin 44, BaseCaseKeep i → y.regs i = x.regs i := by
  obtain ⟨hπ_len, hπ_lt⟩ := perm_range_getD_lt hπ_perm
  have hk_lt : π.getD (x.regs zS7) 0 < ds := hπ_lt _ hmid
  have hltI : b0 + π.getD (x.regs zS7) 0 < I.t := by omega
  let bk : Fin I.t := ⟨b0 + π.getD (x.regs zS7) 0, hltI⟩
  have hmem_pi : x.mem (work + x.regs zS7) = π.getD (x.regs zS7) 0 :=
    holdsList_getD hπ_hold (by omega)
  have hle_t : I.t ≤ I.t * I.t := Nat.le_mul_self I.t
  have hat_lt : a.val * I.t + (b0 + π.getD (x.regs zS7) 0) < I.t * I.t := by
    have := a.isLt
    nlinarith
  have hbkt_lt : (b0 + π.getD (x.regs zS7) 0) * I.t + c.val < I.t * I.t := by
    have := c.isLt
    nlinarith
  have hshAB_le := shiftSigned_le_two_mul (hmat.boundAB a bk)
  have hshBC_le := shiftSigned_le_two_mul (hmat.boundBC bk c)
  have hrun : ∃ y, ExecWithin w baseCaseEvalSumCode x y 29 ∧
      y.mem = x.mem ∧ y.regs zS8 = shiftSigned M (I.wAB a bk) + shiftSigned M (I.wBC bk c) := by
    refine WP.exists_execWithin ?_
    unfold baseCaseEvalSumCode
    wram_exec (disch := first | assumption | fits | omega) [hwork, hB0, ha, hT, hAB, hmem_pi]
    refine WP.of_spec (exec_decodeShiftCode (r := 44) (w := w) (M := M)
      (src := zS9) (dst := zS10) (mag := zS11) (sgn := zS0)
      (zero := zZero) (two := zTwo) (regM := zM) (by decide)
      _ (by wram_simp; exact hmat.ab a bk) (hmat.boundAB a bk)
      (by wram_simp [hzero]) (by wram_simp [htwo]) (by wram_simp [hM]) (by fits)) ?_
    rintro y₁ ⟨hy1_sh, hy1_mem, hy1_pres⟩
    have hy1 := regs_after_decodeShift_baseCase hy1_pres
    have hy1_s8 : y₁.regs zS8 = b0 + π.getD (x.regs zS7) 0 := by wram_simp [hy1.s8]
    have hy1_T : y₁.regs zT = I.t := by wram_simp [hy1.t, hT]
    have hy1_s3 : y₁.regs zS3 = c.val := by wram_simp [hy1.s3, hc]
    have hy1_BC : y₁.regs zBaseBC = bBC := by wram_simp [hy1.baseBC, hBC]
    have hy1_zero : y₁.regs zZero = 0 := by wram_simp [hy1.zero, hzero]
    have hy1_two : y₁.regs zTwo = 2 := by wram_simp [hy1.two, htwo]
    have hy1_M : y₁.regs zM = M := by wram_simp [hy1.m, hM]
    wram_exec (disch := first | assumption | fits | omega) [hy1_s8, hy1_T, hy1_s3, hy1_BC]
    refine WP.of_spec (exec_decodeShiftCode (r := 44) (w := w) (M := M)
      (src := zS9) (dst := zS8) (mag := zS11) (sgn := zS0)
      (zero := zZero) (two := zTwo) (regM := zM) (by decide)
      _ (by wram_simp [hy1_mem]; exact hmat.bc bk c) (hmat.boundBC bk c)
      (by wram_simp [hy1_zero]) (by wram_simp [hy1_two]) (by wram_simp [hy1_M]) (by fits)) ?_
    rintro y₂ ⟨hy2_sh, hy2_mem, hy2_pres⟩
    have hy2_s10 : y₂.regs zS10 = shiftSigned M (I.wAB a bk) := by
      have := hy2_pres zS10 (by decide) (by decide) (by decide)
      wram_simp [this, hy1_sh]
    wram_exec (disch := first | assumption | fits | omega) [hy2_s10, hy2_sh]
    exact ⟨hy2_mem.trans hy1_mem, by wram_simp⟩
  obtain ⟨y, he, hymem, hys8⟩ := hrun
  refine ⟨y, he, hymem, ?_, fun i hi => he.regs_eq (preserves_baseCaseEvalSumCode hi)⟩
  rw [hys8]
  simp only [slabSumFn, hltI, ↓reduceDIte, bk]

private theorem exec_baseCaseProbeCode {w bAB bBC bAC M work b0 ds : ℕ}
    {I : ZeroTriangleInstance} {π : List ℕ} {a c : Fin I.t} {target : ℕ}
    (x : Data 44) (hmat : MatrixMem I bAB bBC bAC M x.mem)
    (hπ_hold : Block.HoldsList work π x.mem) (hπ_perm : π.Perm (List.range ds))
    (hb0_ds : b0 + ds ≤ I.t)
    (hT : x.regs zT = I.t) (hAB : x.regs zBaseAB = bAB) (hBC : x.regs zBaseBC = bBC)
    (hM : x.regs zM = M) (hwork : x.regs zWork = work) (hB0 : x.regs zB0 = b0)
    (hzero : x.regs zZero = 0) (htwo : x.regs zTwo = 2)
    (ha : x.regs zS2 = a.val) (hc : x.regs zS3 = c.val) (htgt : x.regs zS4 = target)
    (hmid : x.regs zS7 < ds)
    (hfit_val : Fits w (4 * M + 2))
    (hfit_addr : Fits w (max (max bAB bBC) work + I.t * I.t + ds + 2)) :
    ∃ y, ExecWithin w baseCaseProbeCode x y 32 ∧
      y.mem = x.mem ∧
      y.regs zS0 = (if slabSumFn I M b0 π a c (x.regs zS7) < target then 1 else 0) ∧
      ∀ i : Fin 44, BaseCaseKeep i → y.regs i = x.regs i := by
  obtain ⟨u, hu_ex, hum, hu8, hup⟩ := exec_baseCaseEvalSumCode x hmat hπ_hold hπ_perm hb0_ds
    hT hAB hBC hM hwork hB0 hzero htwo ha hc hmid hfit_val hfit_addr
  have hu4 : u.regs zS4 = target := (hup zS4 (by simp [BaseCaseKeep])).trans htgt
  have hbr : ∃ y, ExecWithin (B := .standard) w
      (ram[ if zS8 < zS4 then [ zS0 ← #1 ] else [ zS0 ← #0 ] ] : Code .standard 44) u y 3 ∧
      y.mem = u.mem ∧
      y.regs zS0 = (if slabSumFn I M b0 π a c (x.regs zS7) < target then 1 else 0) := by
    wram_exec (disch := first | assumption | fits | omega) [hu8, hu4]
    · exact ⟨rfl, by wram_simp [hc]⟩
    · exact ⟨rfl, by wram_simp [hc]⟩
  obtain ⟨y, hy_ex, hym, hs0⟩ := hbr
  have hfull : ExecWithin w baseCaseProbeCode x y 32 := (hu_ex.seq hy_ex).mono (by omega)
  exact ⟨y, hfull, hym.trans hum, hs0, fun i hi => hfull.regs_eq (preserves_baseCaseProbeCode hi)⟩

private theorem exec_baseCaseCheckCode {w bAB bBC bAC M work b0 ds p target : ℕ}
    {I : ZeroTriangleInstance} {π : List ℕ} {a c : Fin I.t}
    (x : Data 44) (hmat : MatrixMem I bAB bBC bAC M x.mem)
    (hπ_hold : Block.HoldsList work π x.mem) (hπ_perm : π.Perm (List.range ds))
    (hb0_ds : b0 + ds ≤ I.t)
    (hT : x.regs zT = I.t) (hAB : x.regs zBaseAB = bAB) (hBC : x.regs zBaseBC = bBC)
    (hM : x.regs zM = M) (hwork : x.regs zWork = work) (hB0 : x.regs zB0 = b0)
    (hDs : x.regs zDs = ds) (hzero : x.regs zZero = 0) (htwo : x.regs zTwo = 2)
    (hans : x.regs zAns ≤ 1) (ha : x.regs zS2 = a.val) (hc : x.regs zS3 = c.val)
    (htgt : x.regs zS4 = target) (hp : x.regs zS5 = p)
    (hfit_val : Fits w (4 * M + 2))
    (hfit_addr : Fits w (max (max (max bAB bBC) bAC) work + I.t * I.t + ds + 2)) :
    ∃ y, ExecWithin w baseCaseCheckCode x y 40 ∧
      y.mem = x.mem ∧ y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ x.regs zAns = 1 ∨ (p < ds ∧ slabSumFn I M b0 π a c p = target)) := by
  refine WP.exists_execWithin ?_
  unfold baseCaseCheckCode
  by_cases hp_lt : p < ds
  · wram_exec [hp, hDs, hp_lt]
    refine WP.of_spec (exec_baseCaseEvalSumCode (a := a) (c := c) (x.set zS7 p) hmat hπ_hold
      hπ_perm hb0_ds (by wram_simp [hT]) (by wram_simp [hAB]) (by wram_simp [hBC])
      (by wram_simp [hM]) (by wram_simp [hwork]) (by wram_simp [hB0]) (by wram_simp [hzero])
      (by wram_simp [htwo]) (by wram_simp [ha]) (by wram_simp [hc]) (by wram_simp [hp_lt]) hfit_val
      (by fits)) ?_
    rintro u ⟨hum, hu8, hup⟩
    have hu4 : u.regs zS4 = target :=
      (hup zS4 (by simp [BaseCaseKeep])).trans (by wram_simp [htgt])
    have huAns : u.regs zAns = x.regs zAns :=
      (hup zAns (by simp [BaseCaseKeep])).trans (by wram_simp)
    have hu8' : u.regs zS8 = slabSumFn I M b0 π a c p := by
      simpa [Data.set_regs, Function.update_self] using hu8
    wram_exec (disch := first | assumption | fits | omega) [hu8', hu4, huAns]
    · refine ⟨hum, by wram_simp, ?_⟩
      wram_simp
      exact ⟨fun _ => Or.inr ⟨hp_lt, hc⟩, fun _ => trivial⟩
    · refine ⟨hum, by wram_simp [hans], ?_⟩
      wram_simp
      exact ⟨Or.inl, fun h => h.elim id fun ⟨_, heq⟩ => absurd heq hc⟩
  · wram_exec [hp, hDs, hp_lt]
    refine ⟨rfl, by wram_simp [hans], ?_⟩
    wram_simp
    exact ⟨Or.inl, fun h => h.elim id fun ⟨hlt', _⟩ => absurd hlt' hp_lt⟩

private theorem slab_sumFn_mono {b0 ds M : ℕ} {I : ZeroTriangleInstance} {π : List ℕ}
    {a c : Fin I.t} (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t)
    (hAB : ∀ u v : Fin I.t, (I.wAB u v).natAbs ≤ M)
    (hBC : ∀ u v : Fin I.t, (I.wBC u v).natAbs ≤ M)
    (hmatch : SlabPermMatches ds (fun k =>
      if hk : b0 + k < I.t then I.wAB a ⟨b0 + k, hk⟩ + I.wBC ⟨b0 + k, hk⟩ c else 0) π) :
    ∀ i j, i ≤ j → j < ds → slabSumFn I M b0 π a c i ≤ slabSumFn I M b0 π a c j := by
  intro i j hij hj
  obtain ⟨_, hπ_lt⟩ := perm_range_getD_lt hπ_perm
  have hi_lt : π.getD i 0 < ds := hπ_lt i (lt_of_le_of_lt hij hj)
  have hj_lt : π.getD j 0 < ds := hπ_lt j hj
  have hki : b0 + π.getD i 0 < I.t := by omega
  have hkj : b0 + π.getD j 0 < I.t := by omega
  have hmono := slabPermMatches_mono hmatch hij hj
  simp only [hki, hkj, ↓reduceDIte] at hmono
  simp only [slabSumFn, hki, hkj, ↓reduceDIte]
  have h1 := shiftSigned_coe (hAB a ⟨b0 + π.getD i 0, hki⟩)
  have h2 := shiftSigned_coe (hBC ⟨b0 + π.getD i 0, hki⟩ c)
  have h3 := shiftSigned_coe (hAB a ⟨b0 + π.getD j 0, hkj⟩)
  have h4 := shiftSigned_coe (hBC ⟨b0 + π.getD j 0, hkj⟩ c)
  omega

private theorem slab_bsearch_iff {b0 ds M : ℕ} {I : ZeroTriangleInstance} {π : List ℕ}
    {a c : Fin I.t} (hπ_perm : π.Perm (List.range ds)) (hb0_ds : b0 + ds ≤ I.t)
    (hAB : ∀ u v : Fin I.t, (I.wAB u v).natAbs ≤ M)
    (hBC : ∀ u v : Fin I.t, (I.wBC u v).natAbs ≤ M)
    (hAC : ∀ u v : Fin I.t, (I.wAC u v).natAbs ≤ M)
    (hmatch : SlabPermMatches ds (fun k =>
      if hk : b0 + k < I.t then I.wAB a ⟨b0 + k, hk⟩ + I.wBC ⟨b0 + k, hk⟩ c else 0) π) :
    (Cslib.Algorithms.Lean.lowerBound
        (fun r => decide (slabSumFn I M b0 π a c r < 3 * M - shiftSigned M (I.wAC a c))) 0 ds <
          ds ∧
      slabSumFn I M b0 π a c (Cslib.Algorithms.Lean.lowerBound
        (fun r => decide (slabSumFn I M b0 π a c r < 3 * M - shiftSigned M (I.wAC a c))) 0 ds) =
        3 * M - shiftSigned M (I.wAC a c)) ↔
      ∃ b : Fin I.t, b0 ≤ b.val ∧ b.val < b0 + ds ∧
        I.wAB a b + I.wBC b c + I.wAC a c = 0 := by
  obtain ⟨_, hπ_lt⟩ := perm_range_getD_lt hπ_perm
  set target := 3 * M - shiftSigned M (I.wAC a c)
  have hshAC_le : shiftSigned M (I.wAC a c) ≤ 2 * M := shiftSigned_le_two_mul (hAC a c)
  have hsum_mono := slab_sumFn_mono hπ_perm hb0_ds hAB hBC hmatch
  rw [lowerBound_lt_eq_iff (target := target) hsum_mono]
  constructor
  · rintro ⟨r, hr, hfr⟩
    have hkr : π.getD r 0 < ds := hπ_lt r hr
    have hltI : b0 + π.getD r 0 < I.t := by omega
    refine ⟨⟨b0 + π.getD r 0, hltI⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
    simp only [slabSumFn, hltI, ↓reduceDIte] at hfr
    have hsum3 : shiftSigned M (I.wAB a ⟨b0 + π.getD r 0, hltI⟩) +
        shiftSigned M (I.wBC ⟨b0 + π.getD r 0, hltI⟩ c) +
        shiftSigned M (I.wAC a c) = 3 * M := by omega
    exact (shiftSigned_sum_three_iff (hAB a _) (hBC _ c) (hAC a c)).mp hsum3
  · rintro ⟨b, hb1, hb2, hsum0⟩
    have hmem_range : b.val - b0 ∈ List.range ds := List.mem_range.mpr (by omega)
    have hmem_pi : b.val - b0 ∈ π := hπ_perm.symm.subset hmem_range
    obtain ⟨r, hr_len, hr_eq⟩ := List.getElem_of_mem hmem_pi
    have hlen_pi : π.length = ds := (perm_range_getD_lt hπ_perm).1
    refine ⟨r, by omega, ?_⟩
    have hgetD : π.getD r 0 = b.val - b0 := by simp [List.getD_eq_getElem?_getD, hr_len, hr_eq]
    have hadd : b0 + π.getD r 0 = b.val := by omega
    have hltI : b0 + π.getD r 0 < I.t := by omega
    simp only [slabSumFn, hltI, ↓reduceDIte]
    have hfin : (⟨b0 + π.getD r 0, hltI⟩ : Fin I.t) = b := Fin.ext hadd
    rw [hfin]
    have hsh := (shiftSigned_sum_three_iff (hAB a b) (hBC b c) (hAC a c)).mpr hsum0
    omega

private structure BaseCaseBisectInv (x : Data 44) (target : ℕ) (s : Data 44) : Prop where
  mem : s.mem = x.mem
  regs : ∀ r : Fin 44, r.val < 26 ∨ r = zS2 ∨ r = zS3 → s.regs r = x.regs r
  target : s.regs zS4 = target

/-- Executing `baseCaseBSearchCode` decides whether `(a, c)` has a zero-weight triangle middle
vertex in `[b0, b0 + ds)` within `40 * (⌊log₂ ds⌋ + 1) + 60` steps. -/
theorem exec_baseCaseBSearchCode {w bAB bBC bAC M work b0 ds : ℕ}
    {I : ZeroTriangleInstance} {π : List ℕ} {a c : Fin I.t}
    (x : Data 44) (hmat : MatrixMem I bAB bBC bAC M x.mem)
    (hπ_hold : Block.HoldsList work π x.mem) (hπ_perm : π.Perm (List.range ds))
    (hb0_ds : b0 + ds ≤ I.t)
    (hmatch : SlabPermMatches ds (fun k =>
      if hk : b0 + k < I.t then I.wAB a ⟨b0 + k, hk⟩ + I.wBC ⟨b0 + k, hk⟩ c else 0) π)
    (hT : x.regs zT = I.t) (hAB : x.regs zBaseAB = bAB) (hBC : x.regs zBaseBC = bBC)
    (hAC : x.regs zBaseAC = bAC) (hM : x.regs zM = M) (h3M : x.regs zThreeM = 3 * M)
    (hwork : x.regs zWork = work) (hB0 : x.regs zB0 = b0) (hDs : x.regs zDs = ds)
    (hzero : x.regs zZero = 0) (ho : x.regs zOne = 1) (htwo : x.regs zTwo = 2)
    (hans : x.regs zAns ≤ 1)
    (ha : x.regs zS2 = a.val) (hc : x.regs zS3 = c.val)
    (hfit_val : Fits w (4 * M + 2))
    (hfit_addr : Fits w (max (max (max bAB bBC) bAC) work + I.t * I.t + ds + 2)) :
    ∃ y, ExecWithin w baseCaseBSearchCode x y (40 * (Nat.log 2 ds + 1) + 60) ∧
      y.mem = x.mem ∧
      y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ x.regs zAns = 1 ∨
        ∃ b : Fin I.t, b0 ≤ b.val ∧ b.val < b0 + ds ∧
          I.wAB a b + I.wBC b c + I.wAC a c = 0) ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zAns → y.regs i = x.regs i := by
  let target := 3 * M - shiftSigned M (I.wAC a c)
  have hshAC_le : shiftSigned M (I.wAC a c) ≤ 2 * M := shiftSigned_le_two_mul (hmat.boundAC a c)
  have hat_lt := List.mul_add_lt_sq a.isLt c.isLt
  have hne_hr {r s : Fin 44} (hr : r.val < 26 ∨ r = zS2 ∨ r = zS3)
      (hs : 30 ≤ s.val ∨ s = zS0) : r ≠ s := fun e => by
    have hv := congrArg Fin.val e
    rcases hr with _ | rfl | rfl <;> rcases hs with _ | rfl <;>
      simp only [zS0, zS2, zS3] at * <;> omega
  let Inv := BaseCaseBisectInv x target
  have hInv_set {reg : Fin 44} (hreg : 31 ≤ reg.val) (s : Data 44) (v : ℕ) (hs : Inv s) :
      Inv (s.set reg v) :=
    ⟨hs.mem, fun r hr => by
      simpa only [Data.set_regs,
        Function.update_of_ne (hne_hr (s := reg) hr (Or.inl (by omega)))] using hs.regs r hr,
     by
       have hne4 : zS4 ≠ reg := fun e => by
         subst e
         dsimp only [zS4] at hreg
         omega
       simpa only [Data.set_regs, Function.update_of_ne hne4] using hs.target⟩
  let lft {s : Data 44}
      (hsr : ∀ r : Fin 44, r.val < 26 ∨ r = zS2 ∨ r = zS3 → s.regs r = x.regs r)
      {r : Fin 44} (hr : r.val < 26 ∨ r = zS2 ∨ r = zS3) {v} (hx : x.regs r = v) :=
    (hsr r hr).trans hx
  let Post (y : Data 44) : Prop :=
    y.mem = x.mem ∧ y.regs zAns ≤ 1 ∧ (y.regs zAns = 1 ↔ x.regs zAns = 1 ∨
      ∃ b : Fin I.t, b0 ≤ b.val ∧ b.val < b0 + ds ∧ I.wAB a b + I.wBC b c + I.wAC a c = 0)
  have hrun : ∃ y, ExecWithin w baseCaseBSearchCode x y (40 * (Nat.log 2 ds + 1) + 60) ∧
      Post y := by
    refine WP.exists_execWithin ?_
    unfold baseCaseBSearchCode
    -- Phase 1: load and shift `wAC a c`, then compute `target = 3 * M - shiftSigned M (wAC a c)`.
    wram_exec (disch := first | assumption | fits | omega) [ha, hT, hc, hAC]
    refine WP.of_spec (exec_decodeShiftCode (r := 44) (w := w) (M := M) (src := zS9) (dst := zS8)
      (mag := zS11) (sgn := zS0) (zero := zZero) (two := zTwo) (regM := zM) (by decide)
      _ (by wram_simp; exact hmat.ac a c) (hmat.boundAC a c)
      (by wram_simp [hzero]) (by wram_simp [htwo]) (by wram_simp [hM])
      (by fits)) ?_
    rintro y₁ ⟨hy1_sh, hy1_mem, hy1_pres⟩
    have hy1_r (r : Fin 44) (hr : r.val < 26 ∨ r = zS2 ∨ r = zS3) : y₁.regs r = x.regs r := by
      simpa only [Data.set_regs,
        Function.update_of_ne (hne_hr hr (Or.inl (by decide : 30 ≤ zS9.val)))] using
        hy1_pres r (hne_hr hr (Or.inl (by decide))) (hne_hr hr (Or.inl (by decide)))
          (hne_hr hr (Or.inr rfl))
    wram_exec (disch := first | assumption | fits | omega)
      [hy1_r zThreeM (by decide), h3M, hy1_sh, hy1_r zDs (by decide), hDs]
    -- Phase 2: run `bisectCode` over `[0, ds)` using `baseCaseProbeCode`.
    refine WP.of_spec (bisectCode_exec (lo := zS5) (hi := zS6) (mid := zS7)
      (res := zS0) (zero := zZero) (one := zOne) (probe := baseCaseProbeCode) (L := 0) (R := ds)
      (T_probe := 32) (by decide) (Inv := Inv)
      (fun r => decide (slabSumFn I M b0 π a c r < target))
      (fun _ hs => lft hs.regs (by decide) hzero) (fun _ hs => lft hs.regs (by decide) ho)
      (hInv_set (by decide)) (hInv_set (by decide)) (hInv_set (by decide))
      (fun s hs _ hmid_lt => by
        obtain ⟨s', he, hsm', hs0', hpres⟩ :=
          exec_baseCaseProbeCode s (hs.mem ▸ hmat) (hs.mem ▸ hπ_hold) hπ_perm hb0_ds
            (lft hs.regs (by decide) hT) (lft hs.regs (by decide) hAB)
            (lft hs.regs (by decide) hBC) (lft hs.regs (by decide) hM)
            (lft hs.regs (by decide) hwork) (lft hs.regs (by decide) hB0)
            (lft hs.regs (by decide) hzero) (lft hs.regs (by decide) htwo)
            (lft hs.regs (by decide) ha) (lft hs.regs (by decide) hc)
            hs.target hmid_lt hfit_val (by fits)
        refine ⟨s', he,
          ⟨hsm'.trans hs.mem, fun r hr => (hpres r (by simp [BaseCaseKeep]; tauto)).trans
            (hs.regs r hr), (hpres zS4 (by simp [BaseCaseKeep])).trans hs.target⟩,
          hpres zS5 (by simp [BaseCaseKeep]), hpres zS6 (by simp [BaseCaseKeep]),
          hpres zS7 (by simp [BaseCaseKeep]), ?_⟩
        rw [hs0']
        split_ifs with hlt <;>
          simp only [hlt, decide_true, decide_false, Nat.zero_lt_one, lt_self_iff_false,
            Bool.false_eq_true])
      _ (hInv_set (by decide) _ _ (hInv_set (by decide) _ _
          ⟨by wram_simp [hy1_mem], fun r hr => by
            simpa only [Data.set_regs,
              Function.update_of_ne (hne_hr hr (Or.inl (by decide : 30 ≤ zS4.val)))]
              using hy1_r r hr, by wram_simp [target]⟩))
      (by wram_simp)
      (by
        wram_simp
        exact le_rfl)
      (by
        wram_simp
        exact hfit_addr.of_le (by omega))) ?_
    rintro y₂ ⟨hy2, hy2_lo, _⟩
    -- Phase 3: verify whether the lower-bound index attains `target`.
    refine WP.of_spec (exec_baseCaseCheckCode y₂ (hy2.mem ▸ hmat) (hy2.mem ▸ hπ_hold) hπ_perm
      hb0_ds (lft hy2.regs (by decide) hT) (lft hy2.regs (by decide) hAB)
      (lft hy2.regs (by decide) hBC) (lft hy2.regs (by decide) hM)
      (lft hy2.regs (by decide) hwork) (lft hy2.regs (by decide) hB0)
      (lft hy2.regs (by decide) hDs) (lft hy2.regs (by decide) hzero)
      (lft hy2.regs (by decide) htwo) ((hy2.regs zAns (by decide)).symm ▸ hans)
      (lft hy2.regs (by decide) ha) (lft hy2.regs (by decide) hc)
      hy2.target (by simpa [Data.set_regs] using hy2_lo) hfit_val hfit_addr) ?_
    rintro y₃ ⟨hy3m, hy3ans, hy3iff⟩
    refine ⟨?_, hy3m.trans hy2.mem, hy3ans, ?_⟩
    · wram_simp
      omega
    · rw [hy3iff, hy2.regs zAns (by decide)]
      exact or_congr_right (slab_bsearch_iff hπ_perm hb0_ds hmat.boundAB hmat.boundBC
        hmat.boundAC hmatch)
  obtain ⟨y, he, h1, h2, h3⟩ := hrun
  exact ⟨y, he, h1, h2, h3, fun i hi hne => he.regs_eq (preserves_baseCaseBSearchCode hi hne)⟩


end Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad
