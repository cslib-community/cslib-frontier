/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.SAT.F2PolySystemSAT.WordRAMEval

import CslibFrontier.Algorithms.SAT.F2PolySystemSAT.WordRAMFMT
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.Finset.OrderedFilter
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LPTWY Word-RAM Table, Voting, and Verification Subroutines

Verified deterministic Word-RAM subroutines (`Code .standard 38`) implementing the table
construction, degree masking, majority vote accumulation, and capped suffix-block verification
phases of the LPTWY `GF(2)` polynomial-system `SAT` solver:

1. `zeroVotesCode`: clears `[votesBase, votesBase + 2 ^ n₁)` in `5 * 2 ^ n₁ + 3` instructions.
2. `maskLowDegCode`: zeroes entries of `[tblBase, tblBase + 2 ^ n₁)` of Hamming weight `> K` in
   `(6 * n₁ + 14) * 2 ^ n₁ + 3` instructions (`maskLowDegCode_spec`).
3. `accVotesCode`: adds the `0/1` table at `tblBase` entrywise into `votesBase` in
   `9 * 2 ^ n₁ + 3` instructions (`accVotesCode_spec`).
4. `fillTblCode`: populates `[tblBase, tblBase + 2 ^ n₁)` with `truncTable n₁ K (lptwyCopySum ...)`
   by running the `y`-loop only on Hamming weight `≤ K` prefixes, achieving total cost
   `(6 * n₁ + 15 * sys.syntaxSize + 9 * (r * m) + 10 * r + 45) * 2 ^ n₁ + 3` via
   `lptwy_binomial_budget` (`fillTblCode_spec`).
5. `verifyScanCode`: runs the capped candidate verification scan (`B = 2 ^ (n₁ - n₂)`) against
   `votesBase` in `(15 * sys.syntaxSize + 35) * 2 ^ n₁ + 6` instructions (`verifyScanCode_spec`).

## Main definitions

* `Cslib.Algorithms.SAT.LptwyInternal.zeroVotesCode`,
  `Cslib.Algorithms.SAT.LptwyInternal.maskLowDegCode`,
  `Cslib.Algorithms.SAT.LptwyInternal.accVotesCode`,
  `Cslib.Algorithms.SAT.LptwyInternal.fillTblCode`,
  `Cslib.Algorithms.SAT.LptwyInternal.verifyScanCode`: table, voting, and verification subroutines.
* `Cslib.Algorithms.SAT.LptwyInternal.VotesAccPost`,
  `Cslib.Algorithms.SAT.LptwyInternal.TblMaskPost`,
  `Cslib.Algorithms.SAT.LptwyInternal.FillTblPost`,
  `Cslib.Algorithms.SAT.LptwyInternal.VerifyScanPost`: `Prop`-valued postcondition structures.

## Main results

* `Cslib.Algorithms.SAT.LptwyInternal.zeroVotesCode_spec`,
  `Cslib.Algorithms.SAT.LptwyInternal.maskLowDegCode_spec`,
  `Cslib.Algorithms.SAT.LptwyInternal.accVotesCode_spec`,
  `Cslib.Algorithms.SAT.LptwyInternal.fillTblCode_spec`,
  `Cslib.Algorithms.SAT.LptwyInternal.verifyScanCode_spec`: exact functional and running-time
  specifications for all five subroutines.

## Implementation notes

* Both `fillTblCode_spec` and `verifyScanCode_spec` amortize their expensive inner `2 ^ n₂` suffix
  loops over the outer `2 ^ n₁` prefix loop using an explicit remaining-heavy-iterations counter
  (`lptwyHeavyCount` for `fillTblCode` and `B - checked` for `verifyScanCode`).
* This module is imported privately by
  `CslibFrontier.Algorithms.SAT.F2PolySystemSAT.WordRAMProgram`.
-/

public section

namespace Cslib.Algorithms.SAT.LptwyInternal

open Cslib Cslib.BitString Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Yates
open Cslib.WordRAM Cslib.WordRAM.Block Finset
open scoped BigOperators

attribute [local wram_arith] F2PolySystem.syntaxSize lptwyWordBound lptwyWordRAMTime
  lptwyValsBase lptwyRBase lptwyGBase lptwyTblBase lptwyVotesBase

/-! ### Subroutine Code Definitions -/

private abbrev fillTblYCost {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m) : ℕ :=
  2 ^ lptwyBlock n d *
    (15 * sys.syntaxSize + 9 * ((lptwyBlock n d + 3) * m) +
      10 * (lptwyBlock n d + 3) + 18) + 2

private abbrev verifyYCost {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m) : ℕ :=
  2 ^ lptwyBlock n d * (15 * sys.syntaxSize + 10) + 2

/-- Clears the `2 ^ n₁`-word vote array at `lptwyVotesBase d sys` to `0`. -/
@[expose] def zeroVotesCode : Code .standard 38 :=
  open LptwyReg in ram[
  xReg ← zero;
  ⟪.loop (.lt xReg powN1) ram[
    addr ← votesBase + xReg;
    *addr ← zero;
    xReg ← xReg + one ]⟫ ]

/-- Zeroes entries of `lptwyTblBase d sys` whose index has Hamming weight strictly above `kReg`. -/
@[expose] def maskLowDegCode : Code .standard 38 :=
  open LptwyReg in ram[
  xReg ← zero;
  ⟪.loop (.lt xReg powN1) ram[
    ⟪popcountCode⟫;
    if kReg < lCnt then [
      addr ← tblBase + xReg;
      *addr ← zero
    ] else [
      addr ← addr
    ];
    xReg ← xReg + one ]⟫ ]

/-- Adds `tblBase[x]` into `votesBase[x]` for every `x < 2 ^ n₁`. -/
@[expose] def accVotesCode : Code .standard 38 :=
  open LptwyReg in ram[
  xReg ← zero;
  ⟪.loop (.lt xReg powN1) ram[
    addr ← tblBase + xReg;
    vVal ← *addr;
    addr ← votesBase + xReg;
    lLim ← *addr;
    lLim ← lLim + vVal;
    *addr ← lLim;
    xReg ← xReg + one ]⟫ ]

/-- Inner `y`-loop body of `fillTblCode`: evaluates `F_R(x, y) * G(y)` and XORs into `sAcc`. -/
@[expose] def fillTblYBody : Code .standard 38 :=
  open LptwyReg in ram[
  ⟪evalSysCode⟫;
  ⟪evalFRCode⟫;
  addr ← gBase + yReg;
  vVal ← *addr;
  fAcc ← fAcc &&& vVal;
  sAcc ← sAcc ^^^ fAcc;
  yReg ← yReg + one ]

/-- Outer `x`-loop body of `fillTblCode`: evaluates `lptwyCopySum` only on low-weight prefixes. -/
@[expose] def fillTblXBody : Code .standard 38 :=
  open LptwyReg in ram[
  ⟪popcountCode⟫;
  if kReg < lCnt then [
    addr ← tblBase + xReg;
    *addr ← zero
  ] else [
    sAcc ← zero;
    yReg ← zero;
    ⟪.loop (.lt yReg powN2) fillTblYBody⟫;
    addr ← tblBase + xReg;
    *addr ← sAcc
  ];
  xReg ← xReg + one ]

/-- Fills `lptwyTblBase d sys` with the truncated table `truncTable n₁ K (lptwyCopySum ...)`. -/
@[expose] def fillTblCode : Code .standard 38 :=
  open LptwyReg in ram[
  xReg ← zero;
  ⟪.loop (.lt xReg powN1) fillTblXBody⟫ ]

/-- Inner `y`-loop body of `verifyScanCode`: checks `sys.Satisfies (x, y)` and ORs into `sAcc`. -/
@[expose] def verifyYBody : Code .standard 38 :=
  open LptwyReg in ram[
  ⟪evalSysCode⟫;
  sAcc ← sAcc ||| fAcc;
  yReg ← yReg + one ]

/-- Outer `x`-loop body of `verifyScanCode`: triggers a suffix scan for up to `B` candidates. -/
@[expose] def verifyXBody : Code .standard 38 :=
  open LptwyReg in ram[
  if sAcc = zero then [
    addr ← votesBase + xReg;
    vVal ← *addr;
    if n2Reg < vVal then [
      if copyIdx < bReg then [
        copyIdx ← copyIdx + one;
        yReg ← zero;
        ⟪.loop (.lt yReg powN2) verifyYBody⟫
      ] else [
        addr ← addr
      ]
    ] else [
      addr ← addr
    ]
  ] else [
    addr ← addr
  ];
  xReg ← xReg + one ]

/-- Capped prefix-verification scan writing `(cappedVerifyScan ...).isSome.toNat` into `sAcc`. -/
@[expose] def verifyScanCode : Code .standard 38 :=
  open LptwyReg in ram[
  sAcc ← zero;
  copyIdx ← zero;
  xReg ← zero;
  ⟪.loop (.lt xReg powN1) verifyXBody⟫ ]

private theorem fillTblYBody_preserves (i : Fin 38) (hi : i.val < 25) :
    fillTblYBody.Preserves i := by
  revert i hi
  decide +kernel

private theorem verifyYBody_preserves (i : Fin 38) (hi : i.val < 25) :
    verifyYBody.Preserves i := by
  revert i hi
  decide +kernel

/-! ### Postcondition Structures -/

/-- Postcondition for subroutines that update `[votesBase, votesBase + 2 ^ n₁)` while preserving
all other memory and registers `< 24`. -/
structure VotesAccPost {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m)
    (votesNew : Fin (2 ^ (n - lptwyBlock n d)) → ℕ) (x y : Data 38) : Prop where
  /-- Updated vote array contents at `lptwyVotesBase d sys`. -/
  votes_mem : ∀ idx : Fin (2 ^ (n - lptwyBlock n d)),
    y.mem (lptwyVotesBase d sys + idx.val) = votesNew idx
  /-- Memory outside `[votesBase, votesBase + 2 ^ n₁)` is unchanged. -/
  mem_outside : ∀ a,
    ¬(lptwyVotesBase d sys ≤ a ∧ a < lptwyVotesBase d sys + 2 ^ (n - lptwyBlock n d)) →
    y.mem a = x.mem a
  /-- Registers `< 24` are unchanged. -/
  regs_lt : ∀ i : Fin 38, i.val < 24 → y.regs i = x.regs i

/-- Postcondition for `maskLowDegCode`: updates `[tblBase, tblBase + 2 ^ n₁)` in place. -/
structure TblMaskPost {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m)
    (t : Vector (ZMod 2) (2 ^ (n - lptwyBlock n d))) (x y : Data 38) : Prop where
  /-- Masked table entries at `lptwyTblBase d sys`. -/
  tbl_mem : ∀ (idx : ℕ) (hidx : idx < 2 ^ (n - lptwyBlock n d)),
    y.mem (lptwyTblBase d sys + idx) =
      ((maskLowDeg (n - lptwyBlock n d) ((lptwyBlock n d + 3) * d) t)[idx]).val
  /-- Memory outside `[tblBase, tblBase + 2 ^ n₁)` is unchanged. -/
  mem_outside : ∀ a,
    ¬(lptwyTblBase d sys ≤ a ∧ a < lptwyTblBase d sys + 2 ^ (n - lptwyBlock n d)) →
    y.mem a = x.mem a
  /-- Registers `< 24` are unchanged. -/
  regs_lt : ∀ i : Fin 38, i.val < 24 → y.regs i = x.regs i

/-- Postcondition for `fillTblCode`: fills `[tblBase, tblBase + 2 ^ n₁)` with the truncated
partial-sum table, touching only `valsBase` and `tblBase` scratch slices and registers `≥ 24`. -/
structure FillTblPost {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m)
    (rg : LptwyCopyRand (lptwyBlock n d) m) (x y : Data 38) : Prop where
  /-- Populated truncated table at `lptwyTblBase d sys`. -/
  tbl_mem : ∀ (idx : ℕ) (hidx : idx < 2 ^ (n - lptwyBlock n d)),
    y.mem (lptwyTblBase d sys + idx) =
      ((truncTable (n - lptwyBlock n d) ((lptwyBlock n d + 3) * d)
        (lptwyCopySum (lptwyPrefix_add_block n d) sys rg))[idx]).val
  /-- Memory outside `valsBase` and `tblBase` is unchanged. -/
  mem_outside : ∀ a,
    ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) →
    ¬(lptwyTblBase d sys ≤ a ∧ a < lptwyTblBase d sys + 2 ^ (n - lptwyBlock n d)) →
    y.mem a = x.mem a
  /-- Registers `< 24` are unchanged. -/
  regs_lt : ∀ i : Fin 38, i.val < 24 → y.regs i = x.regs i

/-- Postcondition for `verifyScanCode` and `verifyScanLoop_spec`: `sAcc` holds `result.toNat`,
memory outside `[valsBase, valsBase + m)` is unchanged, and registers `< 23` are preserved. -/
structure VerifyScanPost {n m : ℕ} (sys : F2PolySystem n m) (result : Bool)
    (x y : Data 38) : Prop where
  /-- `sAcc` holds the boolean outcome `result.toNat`. -/
  sAcc_eq : y.regs LptwyReg.sAcc = result.toNat
  /-- Memory outside `[valsBase, valsBase + m)` is unchanged. -/
  mem_outside : ∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → y.mem a = x.mem a
  /-- Registers `< 23` are unchanged. -/
  regs_lt : ∀ i : Fin 38, i.val < 23 → y.regs i = x.regs i

/-! ### Specifications of `zeroVotesCode`, `maskLowDegCode`, and `accVotesCode` -/

section LinearPassSpecs

variable {w n m d reps : ℕ}

/-- Specification of `zeroVotesCode`: zeroes `[votesBase, votesBase + 2 ^ n₁)` in
`5 * 2 ^ n₁ + 3` instructions. -/
theorem zeroVotesCode_spec (sys : F2PolySystem n m) (x : Data 38)
    (hframe : LptwyFrame d reps sys x) (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ y, ExecWithin w zeroVotesCode x y (5 * 2 ^ (n - lptwyBlock n d) + 3) ∧
      VotesAccPost d sys (fun _ => 0) x y := by
  have hwend := votes_end_le_wordBound d reps sys
  let P (k : ℕ) (s : Data 38) : Prop :=
    (∀ idx < k, s.mem (lptwyVotesBase d sys + idx) = 0) ∧
    (∀ a, ¬(lptwyVotesBase d sys ≤ a ∧ a < lptwyVotesBase d sys + k) → s.mem a = x.mem a) ∧
    ∀ i : Fin 38, i.val < 24 → s.regs i = x.regs i
  obtain ⟨y, hy, hzero, hout, hregs⟩ := lptwy_xLoop_spec (w := w) (T := 3) sys
    (open LptwyReg in ram[
      addr ← votesBase + xReg;
      *addr ← zero;
      xReg ← xReg + one ])
    P x hframe
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, fun i hi => by
      rw [Data.set_regs, Function.update_of_ne (fun h => absurd (h ▸ hi) (by decide))]⟩
    (fun s _ ⟨_, _, hr⟩ => (hr LptwyReg.powN1 (by decide)).trans hframe.powN1_eq)
    (fun s ⟨hzero, hout, hsregs⟩ hklt => by
      set k := s.regs LptwyReg.xReg with hk_eq
      symm at hk_eq
      have hsz := (hsregs LptwyReg.zero (by decide)).trans hframe.zero_eq
      have hso := (hsregs LptwyReg.one (by decide)).trans hframe.one_eq
      have hsv := (hsregs LptwyReg.votesBase (by decide)).trans hframe.votesBase_eq
      wram_exec (disch := first | assumption | fits | omega) [hk_eq, hsz, hso, hsv]
      refine ⟨⟨fun idx hidx => ?_, fun a ha => ?_, fun i hi => ?_⟩, by wram_simp⟩
      · simp only [Data.set_mem, Data.write_mem]
        by_cases heq : idx = k
        · subst heq
          exact Function.update_self _ _ _
        · rw [Function.update_of_ne (by omega)]
          exact hzero idx (by omega)
      · simp only [Data.set_mem, Data.write_mem,
          Function.update_of_ne (by omega : a ≠ lptwyVotesBase d sys + k)]
        exact hout a (by omega)
      · update_simp [LptwyReg.xReg, LptwyReg.addr]
        exact hsregs i hi)
  exact ⟨y, hy, ⟨fun idx => hzero idx.val idx.isLt, hout, hregs⟩⟩

/-- Specification of `maskLowDegCode`: applies `maskLowDeg` in place at `lptwyTblBase d sys`. -/
theorem maskLowDegCode_spec (sys : F2PolySystem n m)
    (t : Vector (ZMod 2) (2 ^ (n - lptwyBlock n d))) (x : Data 38)
    (hframe : LptwyFrame d reps sys x)
    (htbl : ∀ (idx : ℕ) (hidx : idx < 2 ^ (n - lptwyBlock n d)),
      x.mem (lptwyTblBase d sys + idx) = (t[idx]).val)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ y, ExecWithin w maskLowDegCode x y
        ((6 * (n - lptwyBlock n d) + 14) * 2 ^ (n - lptwyBlock n d) + 3) ∧
      TblMaskPost d sys t x y := by
  have hwend := votes_end_le_wordBound d reps sys
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  let n₁ := n - lptwyBlock n d
  let K := (lptwyBlock n d + 3) * d
  let N := 2 ^ n₁
  have hwb : lptwyWordBound d reps sys =
      4 * (sys.syntaxSize + N + (lptwyBlock n d + 3) * m + K + 2 * n + 18 * d + reps + 64) := rfl
  let P (k : ℕ) (s : Data 38) : Prop :=
    (∀ (idx : ℕ) (hidx : idx < N),
      s.mem (lptwyTblBase d sys + idx) =
        if idx < k then ((maskLowDeg n₁ K t)[idx]).val else (t[idx]).val) ∧
    (∀ a, ¬(lptwyTblBase d sys ≤ a ∧ a < lptwyTblBase d sys + N) → s.mem a = x.mem a) ∧
    ∀ i : Fin 38, i.val < 24 → s.regs i = x.regs i
  obtain ⟨y, hy, hym, hyout, hyregs⟩ := lptwy_xLoop_spec (T := 6 * n₁ + 12) sys
    (open LptwyReg in ram[
      ⟪popcountCode⟫;
      if kReg < lCnt then [
        addr ← tblBase + xReg;
        *addr ← zero
      ] else [
        addr ← addr
      ];
      xReg ← xReg + one ])
    P x hframe
    ⟨fun idx hidx => by simp only [Data.set_mem, Nat.not_lt_zero, ↓reduceIte, htbl idx hidx],
      fun _ _ => rfl, fun i hi => by
        rw [Data.set_regs, Function.update_of_ne (fun h => absurd (h ▸ hi) (by decide))]⟩
    (fun s _ ⟨_, _, hr⟩ => (hr LptwyReg.powN1 (by decide)).trans hframe.powN1_eq)
    (fun s ⟨hsm, hsout, hsregs⟩ hklt => by
      set k := s.regs LptwyReg.xReg with hk_eq
      symm at hk_eq
      have hsz := (hsregs LptwyReg.zero (by decide)).trans hframe.zero_eq
      have hso := (hsregs LptwyReg.one (by decide)).trans hframe.one_eq
      have hsn1 := (hsregs LptwyReg.n1Reg (by decide)).trans hframe.n1_eq
      have hsk := (hsregs LptwyReg.kReg (by decide)).trans hframe.k_eq
      have hst := (hsregs LptwyReg.tblBase (by decide)).trans hframe.tblBase_eq
      refine WP.exists_execWithin (w := w) ?_
      apply WP.seq
      have hfit_n1 : Fits w (n - lptwyBlock n d) := by
        dsimp only [n₁, N] at hwb ⊢
        fits
      refine WP.of_spec (popcountCode_spec (w := w) s hsz hso hsn1 hk_eq hfit_n1 (by fits))
        fun s1 ⟨hs1m, hs1c, hs1regs⟩ => ?_
      have hs1_z := (hs1regs LptwyReg.zero (by decide)).trans hsz
      have hs1_o := (hs1regs LptwyReg.one (by decide)).trans hso
      have hs1_k := (hs1regs LptwyReg.kReg (by decide)).trans hsk
      have hs1_t := (hs1regs LptwyReg.tblBase (by decide)).trans hst
      have hs1_x := (hs1regs LptwyReg.xReg (by decide)).trans hk_eq
      -- Branch on whether `#(maskSet n₁ k) > K` to zero high-degree entries.
      by_cases hgt : K < #(maskSet n₁ k)
      · wram_exec (disch := first | assumption | fits | omega)
          [hs1c, hs1_k, hs1_t, hs1_x, hs1_z, hs1_o, hgt]
        refine ⟨⟨fun idx hidx => ?_, fun a ha => ?_, fun i hi => ?_⟩, by wram_simp⟩
        · simp only [Data.set_mem, Data.write_mem, hs1m]
          by_cases heq : idx = k
          · subst heq
            have hnotle : ¬(#(maskSet n₁ k) ≤ K) := by omega
            simp [maskLowDeg, hnotle]
          · rw [Function.update_of_ne (by omega), hsm idx hidx]
            have hlt_iff : idx < k ↔ idx < k + 1 := by omega
            simp only [hlt_iff]
        · have hne_a : a ≠ lptwyTblBase d sys + k := by
            dsimp only [N, n₁] at ha
            omega
          simp only [Data.set_mem, Data.write_mem, Function.update_of_ne hne_a, hs1m]
          exact hsout a ha
        · simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only
            [Data.write_regs, set_regs_of_lt]
          exact (hs1regs i (by omega)).trans (hsregs i hi)
      · wram_exec (disch := first | assumption | fits | omega) [hs1c, hs1_k, hs1_x, hs1_o, hgt]
        refine ⟨⟨fun idx hidx => ?_, fun a ha => hs1m ▸ hsout a ha, fun i hi => ?_⟩,
          by wram_simp⟩
        · simp only [Data.set_mem, hs1m, hsm idx hidx]
          by_cases heq : idx = k
          · subst heq
            have hle : #(maskSet n₁ k) ≤ K := by omega
            simp [maskLowDeg, hle]
          · have hlt_iff : idx < k ↔ idx < k + 1 := by omega
            simp only [hlt_iff]
        · simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]
          exact (hs1regs i (by omega)).trans (hsregs i hi))
  have hcost : (6 * n₁ + 12 + 2) * 2 ^ (n - lptwyBlock n d) + 3 ≤
      (6 * (n - lptwyBlock n d) + 14) * 2 ^ (n - lptwyBlock n d) + 3 := by
    dsimp only [n₁]
    ring_nf
    omega
  exact ⟨y, hy.mono hcost,
    ⟨fun idx hidx => by simpa only [hidx, ↓reduceIte] using hym idx hidx, hyout, hyregs⟩⟩

/-- Specification of `accVotesCode`: increments each vote counter `votesBase[idx]` by
`(t[idx]).val` in `9 * 2 ^ n₁ + 3` instructions. -/
theorem accVotesCode_spec (sys : F2PolySystem n m)
    (t : Vector (ZMod 2) (2 ^ (n - lptwyBlock n d)))
    (votes0 : Fin (2 ^ (n - lptwyBlock n d)) → ℕ) (x : Data 38)
    (hframe : LptwyFrame d reps sys x)
    (htbl : ∀ (idx : ℕ) (hidx : idx < 2 ^ (n - lptwyBlock n d)),
      x.mem (lptwyTblBase d sys + idx) = (t[idx]).val)
    (hvotes : ∀ idx : Fin (2 ^ (n - lptwyBlock n d)),
      x.mem (lptwyVotesBase d sys + idx.val) = votes0 idx)
    (hvbound : ∀ idx : Fin (2 ^ (n - lptwyBlock n d)), votes0 idx ≤ 2 * lptwyBlock n d + 1)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ y, ExecWithin w accVotesCode x y (9 * 2 ^ (n - lptwyBlock n d) + 3) ∧
      VotesAccPost d sys (fun idx => votes0 idx + (t[idx.val]).val) x y := by
  have hwend := votes_end_le_wordBound d reps sys
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  let N := 2 ^ (n - lptwyBlock n d)
  have hwb : lptwyWordBound d reps sys =
      4 * (sys.syntaxSize + N + (lptwyBlock n d + 3) * m + (lptwyBlock n d + 3) * d +
        2 * n + 18 * d + reps + 64) := rfl
  let P (k : ℕ) (s : Data 38) : Prop :=
    (∀ idx : Fin N, s.mem (lptwyVotesBase d sys + idx.val) =
      if idx.val < k then votes0 idx + (t[idx.val]).val else votes0 idx) ∧
    (∀ a, ¬(lptwyVotesBase d sys ≤ a ∧ a < lptwyVotesBase d sys + N) → s.mem a = x.mem a) ∧
    ∀ i : Fin 38, i.val < 24 → s.regs i = x.regs i
  obtain ⟨y, hy, hyv, hyout, hyregs⟩ := lptwy_xLoop_spec (T := 7) sys
    (open LptwyReg in ram[
      addr ← tblBase + xReg;
      vVal ← *addr;
      addr ← votesBase + xReg;
      lLim ← *addr;
      lLim ← lLim + vVal;
      *addr ← lLim;
      xReg ← xReg + one ])
    P x hframe
    ⟨fun idx => by simp only [Data.set_mem, Nat.not_lt_zero, ↓reduceIte, hvotes idx],
      fun _ _ => rfl, fun i hi => by
        rw [Data.set_regs, Function.update_of_ne (fun h => absurd (h ▸ hi) (by decide))]⟩
    (fun s _ ⟨_, _, hr⟩ => (hr LptwyReg.powN1 (by decide)).trans hframe.powN1_eq)
    (fun s ⟨hsv, hsout, hsregs⟩ hklt => by
      set k := s.regs LptwyReg.xReg with hk_eq
      symm at hk_eq
      have hso := (hsregs LptwyReg.one (by decide)).trans hframe.one_eq
      have hst := (hsregs LptwyReg.tblBase (by decide)).trans hframe.tblBase_eq
      have hsvb := (hsregs LptwyReg.votesBase (by decide)).trans hframe.votesBase_eq
      have htk : s.mem (lptwyTblBase d sys + k) = (t[k]).val :=
        (hsout _ (by omega)).trans (htbl k hklt)
      have hvk : s.mem (lptwyVotesBase d sys + k) = votes0 ⟨k, hklt⟩ := by
        simpa only [lt_irrefl, ↓reduceIte] using hsv ⟨k, hklt⟩
      have hv_le := hvbound ⟨k, hklt⟩
      have ht_le := zmod2_val_le_one t[k]
      have hblk_le := lptwyBlock_le n d
      refine WP.exists_execWithin (w := w) ?_
      wram_exec (disch := first | assumption | fits | omega) [hk_eq, hso, hst, hsvb, htk, hvk]
      refine ⟨⟨fun idx => ?_, fun a ha => ?_, fun i hi => ?_⟩, by wram_simp⟩
      · simp only [Data.set_mem, Data.write_mem]
        by_cases heq : idx.val = k
        · have hjeq : idx = ⟨k, hklt⟩ := Fin.ext heq
          subst hjeq
          simp only [Function.update_self, Nat.lt_succ_self, ↓reduceIte]
        · rw [Function.update_of_ne (by omega), hsv idx]
          have hlt_iff : idx.val < k ↔ idx.val < k + 1 := by omega
          simp only [hlt_iff]
      · simp only [Data.set_mem, Data.write_mem,
          Function.update_of_ne (by omega : a ≠ lptwyVotesBase d sys + k)]
        exact hsout a ha
      · update_simp [LptwyReg.xReg, LptwyReg.lLim, LptwyReg.vVal, LptwyReg.addr]
        exact hsregs i hi)
  exact ⟨y, hy, ⟨fun idx => by simpa only [idx.isLt, ↓reduceIte] using hyv idx, hyout, hyregs⟩⟩

end LinearPassSpecs

/-! ### Specification of `fillTblCode` (Low-Weight Partial-Sum Table Construction) -/

section FillTblSpecs

variable {w n m d reps : ℕ}

private theorem fillTblYBody_spec {xMask k : ℕ}
    (sys : F2PolySystem n m) (rg : LptwyCopyRand (lptwyBlock n d) m) (acc : ZMod 2) (s : Data 38)
    (hsframe : LptwyFrame d reps sys s)
    (hsx : s.regs LptwyReg.xReg = xMask) (hsy : s.regs LptwyReg.yReg = k)
    (hss : s.regs LptwyReg.sAcc = acc.val)
    (hxlt : xMask < 2 ^ (n - lptwyBlock n d)) (hklt : k < 2 ^ lptwyBlock n d)
    (hrand : LptwyRandMem d sys rg s.mem)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ s', ExecWithin w fillTblYBody s s'
        (15 * sys.syntaxSize + 9 * ((lptwyBlock n d + 3) * m) +
          10 * (lptwyBlock n d + 3) + 16) ∧
      s'.regs LptwyReg.yReg = k + 1 ∧
      s'.regs LptwyReg.sAcc =
        (acc + isolatingProduct sys rg.fst (lptwySplitBit hxlt hklt) *
          rg.snd ((BitString.equivFin (lptwyBlock n d)).symm ⟨k, hklt⟩)).val ∧
      (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → s'.mem a = s.mem a) ∧
      ∀ i : Fin 38, i.val < 25 → s'.regs i = s.regs i := by
  let n₂ := lptwyBlock n d
  let yBit := (BitString.equivFin n₂).symm ⟨k, hklt⟩
  have hwend := votes_end_le_wordBound d reps sys
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  have h2_le : 2 ≤ lptwyWordBound d reps sys := by wram_omega
  refine WP.exists_execWithin (w := w) (c := fillTblYBody) ?_
  unfold fillTblYBody
  apply WP.seq
  refine WP.of_spec (evalSysCode_spec sys s hsframe hsx hsy hxlt hklt hw) fun s1 hs1 => ?_
  have hs1frame := hsframe.of_delimit (fun i hi => hs1.regs_lt i (by omega))
    (fun a ha => hs1.mem_outside a (by omega))
  have hs1R (j : Fin (n₂ + 3)) (i : Fin m) :
      s1.mem (lptwyRBase sys + j.val * m + i.val) = (rg.fst j i).val :=
    (hs1.mem_outside _ (by omega)).trans (hrand.r_mem j i)
  apply WP.seq
  refine WP.of_spec (evalFRCode_spec sys rg.fst
      (fun i => (sys.polys i).eval (lptwySplitBit hxlt hklt)) s1 hs1frame hs1R hs1.vals_mem hw)
    fun s2 hs2 => ?_
  have hs2_g := (hs2.regs_lt LptwyReg.gBase (by decide)).trans
    ((hs1.regs_lt LptwyReg.gBase (by decide)).trans hsframe.gBase_eq)
  have hs2_y := (hs2.regs_lt LptwyReg.yReg (by decide)).trans
    ((hs1.regs_lt LptwyReg.yReg (by decide)).trans hsy)
  have hs2_s := (hs2.regs_lt LptwyReg.sAcc (by decide)).trans
    ((hs1.regs_lt LptwyReg.sAcc (by decide)).trans hss)
  have hs2_o := (hs2.regs_lt LptwyReg.one (by decide)).trans
    ((hs1.regs_lt LptwyReg.one (by decide)).trans hsframe.one_eq)
  have hs2_gmem : s2.mem (lptwyGBase d sys + k) = (rg.snd yBit).val :=
    hs2.mem_eq ▸ (hs1.mem_outside _ (by omega)).trans (hrand.g_mem ⟨k, hklt⟩)
  have hs2_f' : s2.regs LptwyReg.fAcc =
      (isolatingProduct sys rg.fst (lptwySplitBit hxlt hklt)).val := hs2.fAcc_eq
  have hg_le := zmod2_val_le_one (rg.snd yBit)
  have hacc_le := zmod2_val_le_one acc
  wram_exec (disch := first | assumption | fits | omega)
    [hs2_g, hs2_y, hs2_s, hs2_o, hs2_gmem, hs2_f']
  refine ⟨by wram_simp, ?_, fun a ha => hs2.mem_eq ▸ hs1.mem_outside a ha, fun i hi => ?_⟩
  · wram_simp
    rw [← zmod2_val_mul_eq_and, ← zmod2_val_add_eq_xor]
  · simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]
    exact (hs2.regs_lt i (by omega)).trans (hs1.regs_lt i (by omega))

private theorem fillTblYLoop_spec {xMask : ℕ}
    (sys : F2PolySystem n m) (rg : LptwyCopyRand (lptwyBlock n d) m) (x : Data 38)
    (hframe : LptwyFrame d reps sys x)
    (hx : x.regs LptwyReg.xReg = xMask) (hxlt : xMask < 2 ^ (n - lptwyBlock n d))
    (hy0 : x.regs LptwyReg.yReg = 0) (hs0 : x.regs LptwyReg.sAcc = 0)
    (hrand : LptwyRandMem d sys rg x.mem)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ y, ExecWithin w (.loop (.lt LptwyReg.yReg LptwyReg.powN2) fillTblYBody) x y
        (fillTblYCost d sys) ∧
      y.regs LptwyReg.sAcc =
        (lptwyCopySum (lptwyPrefix_add_block n d) sys rg
          ((BitString.equivFin (n - lptwyBlock n d)).symm ⟨xMask, hxlt⟩)).val ∧
      (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → y.mem a = x.mem a) ∧
      ∀ i : Fin 38, i.val < 25 → y.regs i = x.regs i := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  let hsplit := lptwyPrefix_add_block n d
  let xBit := (BitString.equivFin n₁).symm ⟨xMask, hxlt⟩
  let partSum (k : ℕ) : ZMod 2 :=
    ∑ yIdx ∈ Finset.univ.filter (fun yIdx : Fin (2 ^ n₂) => yIdx.val < k),
      isolatingProduct sys rg.fst (splitJoin hsplit xBit ((BitString.equivFin n₂).symm yIdx)) *
        rg.snd ((BitString.equivFin n₂).symm yIdx)
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  wram_loop_count
    (fun k s => s.regs LptwyReg.sAcc = (partSum k).val ∧
      ∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → s.mem a = x.mem a)
    limit (2 ^ n₂) cost (15 * sys.syntaxSize + 9 * ((n₂ + 3) * m) + 10 * (n₂ + 3) + 16)
    [hframe.powN2_eq, hy0, Nat.zero_le]
  · rw [hs0]
    simp only [partSum, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, ZMod.val_zero]
  · intro k hklt vr mem hk_eq ⟨hss, hsout⟩
    have hrand_cur : LptwyRandMem d sys rg (Data.havoc fillTblYBody x vr mem).mem :=
      hrand.of_agree fun a ha1 _ => by wram_simp [hsout a (by omega)]
    wram_call (fillTblYBody_spec sys rg (partSum k) _
        (hframe.of_delimit
          (fun i hi => by
            wram_simp [Data.havoc_regs_of_preserves (fillTblYBody_preserves i (by omega))])
          (fun a ha => by wram_simp [hsout a (by omega)]))
        (by wram_simp [hx]) (by wram_simp [hk_eq]) (by wram_simp [hss]) hxlt hklt hrand_cur hw)
      with s' ⟨hs'_y, hs'_s, hs'_out, _⟩
    refine ⟨le_rfl, hs'_y, ?_, fun a ha => by wram_simp [hs'_out a ha, hsout a ha]⟩
    rw [hs'_s]
    dsimp only [partSum]
    rw [Finset.filter_fin_lt_succ hklt, Finset.sum_insert (notMem_fin_filter_lt hklt), add_comm]
    rfl
  · intro vr mem _ ⟨hys, hyout⟩
    refine ⟨le_rfl, ?_, hyout, fun i hi => by
      wram_simp [Data.havoc_regs_of_preserves (fillTblYBody_preserves i hi)]⟩
    rw [hys]
    congr 1
    simp only [partSum, fin_filter_lt_full, lptwyCopySum]
    exact Fintype.sum_equiv (BitString.equivFin n₂).symm _ _ fun _ => rfl

private theorem fillTblXBody_spec {k : ℕ}
    (sys : F2PolySystem n m) (rg : LptwyCopyRand (lptwyBlock n d) m) (s : Data 38)
    (hsframe : LptwyFrame d reps sys s) (hxreg : s.regs LptwyReg.xReg = k)
    (hklt : k < 2 ^ (n - lptwyBlock n d)) (hrand : LptwyRandMem d sys rg s.mem)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ s2, ExecWithin w fillTblXBody s s2
        (6 * (n - lptwyBlock n d) + 16 +
          if #(maskSet (n - lptwyBlock n d) k) ≤ (lptwyBlock n d + 3) * d then
            fillTblYCost d sys + 5
          else 0) ∧
      s2.regs LptwyReg.xReg = k + 1 ∧
      s2.mem (lptwyTblBase d sys + k) =
        ((truncTable (n - lptwyBlock n d) ((lptwyBlock n d + 3) * d)
          (lptwyCopySum (lptwyPrefix_add_block n d) sys rg))[k]).val ∧
      (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) →
        a ≠ lptwyTblBase d sys + k → s2.mem a = s.mem a) ∧
      ∀ i : Fin 38, i.val < 24 → s2.regs i = s.regs i := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  let K := (n₂ + 3) * d
  have hwend := votes_end_le_wordBound d reps sys
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  have hwb : lptwyWordBound d reps sys =
      4 * (sys.syntaxSize + 2 ^ n₁ + (n₂ + 3) * m + K + 2 * n + 18 * d + reps + 64) := rfl
  refine WP.exists_execWithin (w := w) (c := fillTblXBody) ?_
  unfold fillTblXBody
  apply WP.seq
  have hfit_n1 : Fits w (n - lptwyBlock n d) := by
    dsimp only [n₁, n₂] at hwb ⊢
    fits
  refine WP.of_spec (popcountCode_spec (w := w) s hsframe.zero_eq hsframe.one_eq hsframe.n1_eq hxreg
      hfit_n1 (by fits)) fun s1 ⟨hs1m, hs1c, hs1regs⟩ => ?_
  have hs1_z := (hs1regs LptwyReg.zero (by decide)).trans hsframe.zero_eq
  have hs1_o := (hs1regs LptwyReg.one (by decide)).trans hsframe.one_eq
  have hs1_k := (hs1regs LptwyReg.kReg (by decide)).trans hsframe.k_eq
  have hs1_t := (hs1regs LptwyReg.tblBase (by decide)).trans hsframe.tblBase_eq
  have hs1_x := (hs1regs LptwyReg.xReg (by decide)).trans hxreg
  -- High-weight prefixes write `0`; low-weight prefixes run `fillTblYLoop`.
  by_cases hgt : K < #(maskSet n₁ k)
  · wram_exec (disch := first | assumption | fits | omega)
      [hs1c, hs1_k, hs1_t, hs1_x, hs1_z, hs1_o, hgt]
    refine ⟨by wram_simp, ?_,
      fun a _ hne => by simp only [Data.set_mem, Data.write_mem, Function.update_of_ne hne, hs1m],
      fun i hi => ?_⟩
    · have hnotle : ¬(#(maskSet (n - lptwyBlock n d) k) ≤ (lptwyBlock n d + 3) * d) := by
        dsimp only [n₁, n₂, K] at hgt
        omega
      simp only [Data.set_mem, Data.write_mem, Function.update_self, truncTable,
        Vector.getElem_ofFn, hnotle, ↓reduceIte, ZMod.val_zero]
    · simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only
        [Data.write_regs, set_regs_of_lt]
      exact hs1regs i (by omega)
  · have hle : #(maskSet (n - lptwyBlock n d) k) ≤ (lptwyBlock n d + 3) * d := Nat.le_of_not_lt hgt
    wram_exec (disch := first | assumption | fits | omega) [hs1c, hs1_k, hs1_z, hgt]
    refine WP.of_spec (fillTblYLoop_spec sys rg _
        (hsframe.of_delimit (fun i hi => by
          simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]
          exact hs1regs i (by omega))
          (fun _ _ => by simp only [Data.set_mem, hs1m]))
        (by wram_simp [hs1_x]) hklt (by wram_simp) (by wram_simp) (hs1m ▸ hrand) hw)
      fun s2 ⟨hs2s, hs2out, hs2regs⟩ => ?_
    have hs2_t : s2.regs LptwyReg.tblBase = lptwyTblBase d sys :=
      (hs2regs LptwyReg.tblBase (by decide)).trans (by wram_simp [hs1_t])
    have hs2_x : s2.regs LptwyReg.xReg = k :=
      (hs2regs LptwyReg.xReg (by decide)).trans (by wram_simp [hs1_x])
    have hs2_o : s2.regs LptwyReg.one = 1 :=
      (hs2regs LptwyReg.one (by decide)).trans (by wram_simp [hs1_o])
    wram_exec (disch := first | assumption | fits | omega) [hs2_t, hs2_x, hs2_o, hs2s, hle]
    refine ⟨by wram_simp, ?_,
      fun a ha1 hne => by
        simp only [Data.set_mem, Data.write_mem, Function.update_of_ne hne]
        rw [hs2out a ha1]
        exact hs1m ▸ rfl,
      fun i hi => ?_⟩
    · simp only [Data.set_mem, Data.write_mem, Function.update_self, truncTable,
        Vector.getElem_ofFn, hle, ↓reduceIte]
    · simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only
        [Data.write_regs, set_regs_of_lt]
      refine (hs2regs i (by omega)).trans ?_
      simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]
      exact hs1regs i (by omega)

/-- Number of remaining low-weight prefix indices `idx ≥ k` in `Fin (2 ^ n₁)`. -/
private def lptwyHeavyCount (n d k : ℕ) : ℕ :=
  #(Finset.univ.filter fun idx : Fin (2 ^ (n - lptwyBlock n d)) =>
    k ≤ idx.val ∧ #(maskSet (n - lptwyBlock n d) idx.val) ≤ (lptwyBlock n d + 3) * d)

private theorem lptwyHeavyCount_step {k : ℕ} (hklt : k < 2 ^ (n - lptwyBlock n d)) :
    lptwyHeavyCount n d k =
      lptwyHeavyCount n d (k + 1) +
        if #(maskSet (n - lptwyBlock n d) k) ≤ (lptwyBlock n d + 3) * d then 1 else 0 := by
  simp only [lptwyHeavyCount, Finset.card_filter]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hklt⟩ : Fin (2 ^ (n - lptwyBlock n d)))),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hklt⟩ : Fin (2 ^ (n - lptwyBlock n d)))),
    ite_eq_right (by omega : ¬(k + 1 ≤ k ∧
      #(maskSet (n - lptwyBlock n d) k) ≤ (lptwyBlock n d + 3) * d)),
    zero_add, add_comm]
  simp only [le_refl, true_and]
  congr 1
  refine Finset.sum_congr rfl fun idx hidx => ?_
  have hne : idx.val ≠ k := fun h => (Finset.mem_erase.mp hidx).left (Fin.ext h)
  have hle_iff : k ≤ idx.val ↔ k + 1 ≤ idx.val := by omega
  simp only [hle_iff]

private theorem fillTblLoop_spec (sys : F2PolySystem n m)
    (rg : LptwyCopyRand (lptwyBlock n d) m) (x : Data 38)
    (hframe : LptwyFrame d reps sys x) (hrand : LptwyRandMem d sys rg x.mem)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∀ (rem k : ℕ) (s : Data 38) (hk : k + rem = 2 ^ (n - lptwyBlock n d)),
      s.regs LptwyReg.xReg = k →
      (∀ (idx : ℕ) (hidx : idx < k),
        s.mem (lptwyTblBase d sys + idx) =
          ((truncTable (n - lptwyBlock n d) ((lptwyBlock n d + 3) * d)
            (lptwyCopySum (lptwyPrefix_add_block n d) sys rg))[idx]'(by omega)).val) →
      (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) →
        ¬(lptwyTblBase d sys ≤ a ∧ a < lptwyTblBase d sys + 2 ^ (n - lptwyBlock n d)) →
        s.mem a = x.mem a) →
      (∀ i : Fin 38, i.val < 24 → s.regs i = x.regs i) →
      ∃ y, ExecWithin w (.loop (.lt LptwyReg.xReg LptwyReg.powN1) fillTblXBody) s y
          (rem * (6 * (n - lptwyBlock n d) + 18) +
            lptwyHeavyCount n d k * (fillTblYCost d sys + 5) + 2) ∧
        FillTblPost d sys rg x y := by
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  intro rem
  induction rem with
  | zero =>
    intro k s hk hxreg htbl hsout hsregs
    have hkN : k = 2 ^ (n - lptwyBlock n d) := by omega
    have hcond : ¬(Cond.lt LptwyReg.xReg LptwyReg.powN1).Holds s := by
      rw [Cond.holds_lt, hxreg, hkN, (hsregs LptwyReg.powN1 (by decide)).trans hframe.powN1_eq]
      exact lt_irrefl _
    exact ⟨s, (ExecWithin.loop_exit hcond).mono (by omega),
      ⟨fun idx hidx => htbl idx (by omega), hsout, hsregs⟩⟩
  | succ rem ih =>
    intro k s hk hxreg htbl hsout hsregs
    have hklt : k < 2 ^ (n - lptwyBlock n d) := by omega
    have hcond : (Cond.lt LptwyReg.xReg LptwyReg.powN1).Holds s := by
      rw [Cond.holds_lt, hxreg, (hsregs LptwyReg.powN1 (by decide)).trans hframe.powN1_eq]
      exact hklt
    have hsframe := hframe.of_delimit (fun i hi => hsregs i (by omega))
      (fun a ha => hsout a (by omega) (by omega))
    have hsrand : LptwyRandMem d sys rg s.mem :=
      hrand.of_agree fun a ha1 ha2 => hsout a (by omega) (by omega)
    obtain ⟨s2, hs2_exec, hs2x, hs2k, hs2out, hs2regs⟩ :=
      fillTblXBody_spec sys rg s hsframe hxreg hklt hsrand hw
    obtain ⟨y, hy_exec, hy_post⟩ := ih (k + 1) s2 (by omega) hs2x
      (fun idx hidx => by
        by_cases heq : idx = k
        · exact heq ▸ hs2k
        · exact (hs2out _ (by omega) (by omega)).trans (htbl idx (by omega)))
      (fun a ha1 ha2 => (hs2out a ha1 (by omega)).trans (hsout a ha1 ha2))
      (fun i hi => (hs2regs i hi).trans (hsregs i hi))
    refine ⟨y, (ExecWithin.loop_iter hcond hs2_exec hy_exec).mono ?_, hy_post⟩
    rw [lptwyHeavyCount_step hklt]
    split_ifs
    · dsimp only [fillTblYCost]
      ring_nf
      omega
    · dsimp only [fillTblYCost]
      ring_nf
      omega

/-- Specification of `fillTblCode`: populates `lptwyTblBase d sys` with `truncTable`, using
`lptwy_binomial_budget` to bound total work by `O((n₁ + |sys| + r * m) * 2 ^ n₁)`. -/
theorem fillTblCode_spec (sys : F2PolySystem n m)
    (rg : LptwyCopyRand (lptwyBlock n d) m) (x : Data 38)
    (hframe : LptwyFrame d reps sys x) (hrand : LptwyRandMem d sys rg x.mem)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ y, ExecWithin w fillTblCode x y
        ((6 * (n - lptwyBlock n d) + 15 * sys.syntaxSize + 9 * ((lptwyBlock n d + 3) * m) +
          10 * (lptwyBlock n d + 3) + 45) * 2 ^ (n - lptwyBlock n d) + 3) ∧
      FillTblPost d sys rg x y := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  let K := (n₂ + 3) * d
  let N := 2 ^ n₁
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  wram_exec (disch := first | assumption | fits | omega) [fillTblCode, hframe.zero_eq]
  refine WP.of_spec (fillTblLoop_spec sys rg x hframe hrand hw N 0 (x.set LptwyReg.xReg 0)
      (Nat.zero_add _) rfl (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ _ _ => rfl)
      (fun i hi => by
        simp (discharger := exact Nat.lt_of_lt_of_le hi (by decide)) only [set_regs_of_lt]))
    fun y hy_post => ⟨?_, hy_post⟩
  -- Relate `lptwyHeavyCount n d 0` to `lowWeightIndices` and apply `lptwy_binomial_budget`.
  have hhc0 : lptwyHeavyCount n d 0 = ∑ j ∈ Finset.range (min K n₁ + 1), n₁.choose j := by
    rw [← length_lowWeightIndices n₁ K, lowWeightIndices,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange (2 ^ n₁)).filter _)]
    refine congrArg Finset.card (Finset.ext fun idx => ?_)
    simp [n₁, n₂, K]
  have hbudg : lptwyHeavyCount n d 0 * 2 ^ n₂ ≤ N := hhc0 ▸ lptwy_binomial_budget n d
  have hyc : fillTblYCost d sys + 5 ≤
      2 ^ n₂ * (15 * sys.syntaxSize + 9 * ((n₂ + 3) * m) + 10 * (n₂ + 3) + 25) := by
    dsimp only [fillTblYCost, n₂]
    nlinarith [h2n2]
  have hmul_budg : lptwyHeavyCount n d 0 * (fillTblYCost d sys + 5) ≤
      N * (15 * sys.syntaxSize + 9 * ((n₂ + 3) * m) + 10 * (n₂ + 3) + 25) :=
    (Nat.mul_le_mul_left _ hyc).trans
      ((by ring : lptwyHeavyCount n d 0 * (2 ^ n₂ * _) =
          (lptwyHeavyCount n d 0 * 2 ^ n₂) * _).le.trans
        (Nat.mul_le_mul_right _ hbudg))
  dsimp only [N, n₁, n₂] at hmul_budg ⊢
  nlinarith [h2n1]

end FillTblSpecs

/-! ### Specification of `verifyScanCode` (Capped Prefix-Verification Scan) -/

section VerifyScanSpecs

variable {w n m d reps : ℕ}

private theorem verifyYLoop_spec {xMask : ℕ}
    (sys : F2PolySystem n m) (x : Data 38) (hframe : LptwyFrame d reps sys x)
    (hx : x.regs LptwyReg.xReg = xMask) (hxlt : xMask < 2 ^ (n - lptwyBlock n d))
    (hy0 : x.regs LptwyReg.yReg = 0) (hs0 : x.regs LptwyReg.sAcc = 0)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ y, ExecWithin w (.loop (.lt LptwyReg.yReg LptwyReg.powN2) verifyYBody) x y
        (verifyYCost d sys) ∧
      y.regs LptwyReg.sAcc =
        (scanSuffixBlock (lptwyPrefix_add_block n d) sys
          ((BitString.equivFin (n - lptwyBlock n d)).symm ⟨xMask, hxlt⟩)).isSome.toNat ∧
      (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → y.mem a = x.mem a) ∧
      ∀ i : Fin 38, i.val < 25 → y.regs i = x.regs i := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  let hsplit := lptwyPrefix_add_block n d
  let xBit := (BitString.equivFin n₁).symm ⟨xMask, hxlt⟩
  have hpow := two_pow_lptwyBlock_le_prefix n d
  have h1pow : 1 ≤ 2 ^ (n - lptwyBlock n d) := Nat.one_le_two_pow
  dsimp only [lptwyWordBound] at hw
  let hasSol (k : ℕ) : Bool :=
    decide (∃ yIdx : Fin (2 ^ n₂), yIdx.val < k ∧
      sys.Satisfies (splitJoin hsplit xBit ((BitString.equivFin n₂).symm yIdx)))
  wram_loop_count
    (fun k s => s.regs LptwyReg.sAcc = (hasSol k).toNat ∧
      ∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → s.mem a = x.mem a)
    limit (2 ^ n₂) cost (15 * sys.syntaxSize + 8) [hframe.powN2_eq, hy0, Nat.zero_le]
  · rw [hs0]
    simp only [hasSol, Nat.not_lt_zero, false_and, exists_false, decide_false, Bool.toNat_false]
  · intro k hklt vr mem hk_eq ⟨hss, hsout⟩
    have hsframe := hframe.of_delimit
      (fun i hi => Data.havoc_regs_of_preserves (verifyYBody_preserves i (by omega)) x vr mem)
      (fun a ha => by wram_simp [hsout a (by omega)])
    let yBit := (BitString.equivFin n₂).symm ⟨k, hklt⟩
    have hind_eq : (sys.solutionIndicator (lptwySplitBit hxlt hklt)).val =
        (decide (sys.Satisfies (lptwySplitBit hxlt hklt))).toNat := by
      rw [F2PolySystem.solutionIndicator_eq_ite]
      split_ifs with hsat <;> simp [hsat, ZMod.val_one]
    have hor_eq (b1 b2 : Bool) : (b1.toNat ||| b2.toNat) = (b1 || b2).toNat := by
      cases b1 <;> cases b2 <;> decide
    unfold verifyYBody
    wram_call (evalSysCode_spec sys _ hsframe (by wram_simp [hx]) (by wram_simp [hk_eq]) hxlt hklt
        hw) with s1 hs1
    have hs1_s : s1.regs LptwyReg.sAcc = (hasSol k).toNat :=
      (hs1.regs_lt LptwyReg.sAcc (by decide)).trans (by wram_simp [hss])
    have hs1_y : s1.regs LptwyReg.yReg = k :=
      (hs1.regs_lt LptwyReg.yReg (by decide)).trans (by wram_simp [hk_eq])
    have hs1_o : s1.regs LptwyReg.one = 1 :=
      (hs1.regs_lt LptwyReg.one (by decide)).trans (by wram_simp [hframe.one_eq])
    have hs1f' : s1.regs LptwyReg.fAcc =
        (sys.solutionIndicator (lptwySplitBit hxlt hklt)).val := hs1.fAcc_eq
    have hsol_le := Bool.toNat_le (hasSol k)
    have hind_le := zmod2_val_le_one (sys.solutionIndicator (lptwySplitBit hxlt hklt))
    wram_exec (disch := first | assumption | fits | omega) [hs1_s, hs1f', hs1_y, hs1_o]
    refine ⟨by wram_simp, ?_, fun a ha => by wram_simp [hs1.mem_outside a ha, hsout a ha]⟩
    wram_simp [hind_eq, hor_eq]
    congr 1
    dsimp only [hasSol]
    rw [← Bool.decide_or]
    refine decide_eq_decide.mpr ⟨?_, ?_⟩
    · rintro (⟨yIdx, hylt', hsat⟩ | hsat)
      · exact ⟨yIdx, by omega, hsat⟩
      · exact ⟨⟨k, hklt⟩, Nat.lt_succ_self k, hsat⟩
    · rintro ⟨yIdx, hylt', hsat⟩
      by_cases heq : yIdx.val = k
      · have hyeq : yIdx = ⟨k, hklt⟩ := Fin.ext heq
        exact Or.inr (by
          dsimp only [lptwySplitBit]
          rwa [← hyeq])
      · exact Or.inl ⟨yIdx, by omega, hsat⟩
  · intro vr mem _ ⟨hys, hyout⟩
    refine ⟨le_rfl, ?_, hyout, fun i hi => by
      wram_simp [Data.havoc_regs_of_preserves (verifyYBody_preserves i hi)]⟩
    rw [hys]
    congr 1
    dsimp only [hasSol]
    by_cases hex : ∃ yIdx : Fin (2 ^ n₂), yIdx.val < 2 ^ n₂ ∧
        sys.Satisfies (splitJoin hsplit xBit ((BitString.equivFin n₂).symm yIdx))
    · obtain ⟨yIdx, _, hsat⟩ := hex
      rw [decide_eq_true ⟨yIdx, yIdx.isLt, hsat⟩,
        scanSuffixBlock_isSome_of_satisfies hsplit sys hsat]
    · rw [decide_eq_false hex]
      cases hs : scanSuffixBlock hsplit sys xBit with
      | none => rfl
      | some z =>
        simp only [scanSuffixBlock, Option.map_eq_some_iff] at hs
        obtain ⟨yIdx, hfind, rfl⟩ := hs
        exact absurd ⟨yIdx, yIdx.isLt, of_decide_eq_true (List.find?_some
          (p := fun i : Fin (2 ^ n₂) =>
            decide (sys.Satisfies (splitJoin hsplit xBit ((BitString.equivFin n₂).symm i)))) hfind)⟩
          hex

/-- Trigger predicate for one prefix iteration of `verifyXBody`. -/
private def verifyXTriggered {n d : ℕ} (votes : BitString (n - lptwyBlock n d) → ℕ)
    (found : Bool) (checked : ℕ) (k : Fin (2 ^ (n - lptwyBlock n d))) : Bool :=
  (!found) &&
    decide (lptwyBlock n d < votes ((BitString.equivFin (n - lptwyBlock n d)).symm k)) &&
    decide (checked < 2 ^ (n - lptwyBlock n d - lptwyBlock n d))

private theorem verifyXBody_spec {k checked : ℕ} (found : Bool)
    (sys : F2PolySystem n m) (votes : BitString (n - lptwyBlock n d) → ℕ) (s : Data 38)
    (hsframe : LptwyFrame d reps sys s)
    (hxreg : s.regs LptwyReg.xReg = k) (hcopy : s.regs LptwyReg.copyIdx = checked)
    (hsacc : s.regs LptwyReg.sAcc = found.toNat) (hklt : k < 2 ^ (n - lptwyBlock n d))
    (hvk : s.mem (lptwyVotesBase d sys + k) =
      votes ((BitString.equivFin (n - lptwyBlock n d)).symm ⟨k, hklt⟩))
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ s2, ExecWithin w verifyXBody s s2
        (14 + if verifyXTriggered votes found checked ⟨k, hklt⟩ then
            verifyYCost d sys + 6
          else 0) ∧
      s2.regs LptwyReg.xReg = k + 1 ∧
      s2.regs LptwyReg.copyIdx =
        checked + (if verifyXTriggered votes found checked ⟨k, hklt⟩ then 1 else 0) ∧
      VerifyScanPost sys
        (if verifyXTriggered votes found checked ⟨k, hklt⟩ then
          (scanSuffixBlock (lptwyPrefix_add_block n d) sys
            ((BitString.equivFin (n - lptwyBlock n d)).symm ⟨k, hklt⟩)).isSome
        else found) s s2 := by
  have hwend := votes_end_le_wordBound d reps sys
  cases found with
  | true =>
    simp only [Bool.toNat_true] at hsacc
    have hdo : verifyXTriggered votes true checked ⟨k, hklt⟩ = false := by
      simp [verifyXTriggered]
    rw [hdo]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    wram_exec (disch := first | assumption | fits | omega)
      [verifyXBody, hsacc, hsframe.zero_eq, hsframe.one_eq, hxreg]
    refine ⟨by wram_simp, by wram_simp [hcopy],
      ⟨by wram_simp [hsacc, Bool.toNat_true], fun _ _ => rfl, fun i hi => by
        simp (discharger := exact Nat.lt_of_lt_of_le hi (by decide)) only [set_regs_of_lt]⟩⟩
  | false =>
    simp only [Bool.toNat_false] at hsacc
    by_cases hv : lptwyBlock n d < votes ((BitString.equivFin (n - lptwyBlock n d)).symm ⟨k, hklt⟩)
    · by_cases hcb : checked < 2 ^ (n - lptwyBlock n d - lptwyBlock n d)
      · have hB_le : 2 ^ (n - lptwyBlock n d - lptwyBlock n d) ≤ 2 ^ (n - lptwyBlock n d) :=
          Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
        have hdo : verifyXTriggered votes false checked ⟨k, hklt⟩ = true := by
          simp [verifyXTriggered, hv, hcb]
        rw [hdo]
        simp only [↓reduceIte]
        wram_exec (disch := first | assumption | fits | omega)
          [verifyXBody, hsacc, hsframe.zero_eq, hsframe.one_eq, hsframe.votesBase_eq,
            hsframe.n2_eq, hsframe.b_eq, hxreg, hcopy, hvk, hv, hcb]
        refine WP.of_spec (verifyYLoop_spec sys _
            (hsframe.of_delimit
              (fun i hi => by
                simp (discharger := exact Nat.lt_of_lt_of_le hi (by decide)) only [set_regs_of_lt])
              (fun _ _ => by simp only [Data.set_mem]))
            (by wram_simp [hxreg]) hklt (by wram_simp) (by wram_simp [hsacc]) hw)
          fun s1 ⟨hs1s, hs1out, hs1regs⟩ => ?_
        have hs1_x : s1.regs LptwyReg.xReg = k :=
          (hs1regs LptwyReg.xReg (by decide)).trans (by wram_simp [hxreg])
        have hs1_o : s1.regs LptwyReg.one = 1 :=
          (hs1regs LptwyReg.one (by decide)).trans (by wram_simp [hsframe.one_eq])
        have hs1_c : s1.regs LptwyReg.copyIdx = checked + 1 :=
          (hs1regs LptwyReg.copyIdx (by decide)).trans (by wram_simp)
        wram_exec (disch := first | assumption | fits | omega) [hs1_x, hs1_o]
        refine ⟨by wram_simp, by wram_simp [hs1_c],
          ⟨by wram_simp [hs1s], fun a ha => hs1out a ha, fun i hi => ?_⟩⟩
        simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]
        refine (hs1regs i (by omega)).trans ?_
        simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]
      · have hdo : verifyXTriggered votes false checked ⟨k, hklt⟩ = false := by
          simp [verifyXTriggered, hcb]
        rw [hdo]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        wram_exec (disch := first | assumption | fits | omega)
          [verifyXBody, hsacc, hsframe.zero_eq, hsframe.one_eq, hsframe.votesBase_eq,
            hsframe.n2_eq, hsframe.b_eq, hxreg, hcopy, hvk, hv, hcb]
        refine ⟨by wram_simp, by wram_simp [hcopy],
          ⟨by wram_simp [hsacc, Bool.toNat_false], fun _ _ => rfl, fun i hi => by
            simp (discharger := exact Nat.lt_of_lt_of_le hi (by decide)) only [set_regs_of_lt]⟩⟩
    · have hdo : verifyXTriggered votes false checked ⟨k, hklt⟩ = false := by
        simp [verifyXTriggered, hv]
      rw [hdo]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      wram_exec (disch := first | assumption | fits | omega)
        [verifyXBody, hsacc, hsframe.zero_eq, hsframe.one_eq, hsframe.votesBase_eq,
          hsframe.n2_eq, hxreg, hvk, hv]
      refine ⟨by wram_simp, by wram_simp [hcopy],
        ⟨by wram_simp [hsacc, Bool.toNat_false], fun _ _ => rfl, fun i hi => by
          simp (discharger := exact Nat.lt_of_lt_of_le hi (by decide)) only [set_regs_of_lt]⟩⟩

private theorem verifyScanLoop_spec (sys : F2PolySystem n m)
    (votes : BitString (n - lptwyBlock n d) → ℕ) (x : Data 38)
    (hframe : LptwyFrame d reps sys x)
    (hvotes : ∀ xIdx : Fin (2 ^ (n - lptwyBlock n d)),
      x.mem (lptwyVotesBase d sys + xIdx.val) =
        votes ((BitString.equivFin (n - lptwyBlock n d)).symm xIdx))
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∀ (rem k checked : ℕ) (found : Bool) (s : Data 38),
      k + rem = 2 ^ (n - lptwyBlock n d) →
      checked ≤ 2 ^ (n - lptwyBlock n d - lptwyBlock n d) →
      s.regs LptwyReg.xReg = k → s.regs LptwyReg.copyIdx = checked →
      s.regs LptwyReg.sAcc = found.toNat →
      (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → s.mem a = x.mem a) →
      (∀ i : Fin 38, i.val < 23 → s.regs i = x.regs i) →
      ∃ y, ExecWithin w (.loop (.lt LptwyReg.xReg LptwyReg.powN1) verifyXBody) s y
          (rem * 16 +
            (2 ^ (n - lptwyBlock n d - lptwyBlock n d) - checked) * (verifyYCost d sys + 6) + 2) ∧
        VerifyScanPost sys
          (found || (cappedVerifyScan (lptwyPrefix_add_block n d) sys
            (fun b => decide (lptwyBlock n d + 1 ≤ votes b))
            ((List.finRange (2 ^ (n - lptwyBlock n d))).drop k)
            (2 ^ (n - lptwyBlock n d - lptwyBlock n d) - checked)).isSome) x y := by
  let pred : BitString (n - lptwyBlock n d) → Bool :=
    fun b => decide (lptwyBlock n d + 1 ≤ votes b)
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  intro rem
  induction rem with
  | zero =>
    intro k checked found s hk _ hxreg _ hsacc hsout hsregs
    have hkN : k = 2 ^ (n - lptwyBlock n d) := by omega
    have hcond : ¬(Cond.lt LptwyReg.xReg LptwyReg.powN1).Holds s := by
      rw [Cond.holds_lt, hxreg, hkN, (hsregs LptwyReg.powN1 (by decide)).trans hframe.powN1_eq]
      exact lt_irrefl _
    have hdrop : (List.finRange (2 ^ (n - lptwyBlock n d))).drop k = [] := by
      refine List.drop_eq_nil_of_le ?_
      simp only [List.length_finRange]
      omega
    refine ⟨s, (ExecWithin.loop_exit hcond).mono (by omega), ⟨?_, hsout, hsregs⟩⟩
    rw [hdrop, hsacc]
    cases (2 ^ (n - lptwyBlock n d - lptwyBlock n d) - checked) <;> simp [cappedVerifyScan]
  | succ rem ih =>
    intro k checked found s hk hchk hxreg hcopy hsacc hsout hsregs
    have hklt : k < 2 ^ (n - lptwyBlock n d) := by omega
    have hcond : (Cond.lt LptwyReg.xReg LptwyReg.powN1).Holds s := by
      rw [Cond.holds_lt, hxreg, (hsregs LptwyReg.powN1 (by decide)).trans hframe.powN1_eq]
      exact hklt
    have hsframe := hframe.of_delimit (fun i hi => hsregs i (by omega))
      (fun a ha => hsout a (by omega))
    have hdrop : (List.finRange (2 ^ (n - lptwyBlock n d))).drop k =
        ⟨k, hklt⟩ :: (List.finRange (2 ^ (n - lptwyBlock n d))).drop (k + 1) := by
      have hlen : k < (List.finRange (2 ^ (n - lptwyBlock n d))).length := by
        simp only [List.length_finRange]
        exact hklt
      rw [List.drop_eq_getElem_cons hlen]
      simp only [List.getElem_finRange, Fin.cast_mk]
    have hvk : s.mem (lptwyVotesBase d sys + k) =
        votes ((BitString.equivFin (n - lptwyBlock n d)).symm ⟨k, hklt⟩) :=
      (hsout _ (by omega)).trans (hvotes ⟨k, hklt⟩)
    obtain ⟨s2, hs2_exec, hs2x, hs2c, hs2_post⟩ :=
      verifyXBody_spec found sys votes s hsframe hxreg hcopy hsacc hklt hvk hw
    set doScan := verifyXTriggered votes found checked ⟨k, hklt⟩
    set nextFound : Bool :=
      if doScan then
        (scanSuffixBlock (lptwyPrefix_add_block n d) sys
          ((BitString.equivFin (n - lptwyBlock n d)).symm ⟨k, hklt⟩)).isSome
      else found
    have hchk' : checked + (if doScan then 1 else 0) ≤
        2 ^ (n - lptwyBlock n d - lptwyBlock n d) := by
      cases hds : doScan
      · simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [doScan, verifyXTriggered, Bool.and_eq_true, decide_eq_true_eq] at hds
        simp only [↓reduceIte]
        omega
    obtain ⟨y, hy_exec, hy_post⟩ := ih (k + 1) (checked + if doScan then 1 else 0)
      nextFound s2 (by omega) hchk' hs2x hs2c hs2_post.sAcc_eq
      (fun a ha => (hs2_post.mem_outside a ha).trans (hsout a ha))
      (fun i hi => (hs2_post.regs_lt i hi).trans (hsregs i hi))
    refine ⟨y, (ExecWithin.loop_iter hcond hs2_exec hy_exec).mono ?_,
      ⟨?_, hy_post.mem_outside, hy_post.regs_lt⟩⟩
    · cases hds : doScan
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      · simp only [doScan, verifyXTriggered, Bool.and_eq_true, decide_eq_true_eq] at hds
        have hsub : 2 ^ (n - lptwyBlock n d - lptwyBlock n d) - checked =
            (2 ^ (n - lptwyBlock n d - lptwyBlock n d) - (checked + 1)) + 1 := by omega
        simp only [↓reduceIte]
        rw [hsub]
        dsimp only [verifyYCost]
        ring_nf
        omega
    · rw [hy_post.sAcc_eq, hdrop]
      have hstep := cappedVerifyScan_cons_or (lptwyPrefix_add_block n d) sys pred found
        ⟨k, hklt⟩ ((List.finRange (2 ^ (n - lptwyBlock n d))).drop (k + 1))
        (2 ^ (n - lptwyBlock n d - lptwyBlock n d) - checked)
      have hds_eq : verifyStepTriggered pred found ⟨k, hklt⟩
          (2 ^ (n - lptwyBlock n d - lptwyBlock n d) - checked) = doScan := by
        have hlt_vote :
            (lptwyBlock n d + 1 ≤
              votes ((BitString.equivFin (n - lptwyBlock n d)).symm ⟨k, hklt⟩)) ↔
            (lptwyBlock n d <
              votes ((BitString.equivFin (n - lptwyBlock n d)).symm ⟨k, hklt⟩)) := by omega
        have hlt_cap : (0 < 2 ^ (n - lptwyBlock n d - lptwyBlock n d) - checked) ↔
            (checked < 2 ^ (n - lptwyBlock n d - lptwyBlock n d)) := by omega
        simp only [verifyStepTriggered, doScan, verifyXTriggered, pred, hlt_vote, hlt_cap]
      have hsub_eq : 2 ^ (n - lptwyBlock n d - lptwyBlock n d) -
            (checked + if doScan then 1 else 0) =
          (2 ^ (n - lptwyBlock n d - lptwyBlock n d) - checked) -
            if doScan then 1 else 0 := by omega
      rw [hds_eq] at hstep
      rw [hsub_eq]
      exact congrArg Bool.toNat hstep

/-- Specification of `verifyScanCode`: runs the capped prefix verification scan in
`(15 * sys.syntaxSize + 35) * 2 ^ n₁ + 6` instructions. -/
theorem verifyScanCode_spec (sys : F2PolySystem n m)
    (votes : BitString (n - lptwyBlock n d) → ℕ) (x : Data 38)
    (hframe : LptwyFrame d reps sys x)
    (hvotes : ∀ xIdx : Fin (2 ^ (n - lptwyBlock n d)),
      x.mem (lptwyVotesBase d sys + xIdx.val) =
        votes ((BitString.equivFin (n - lptwyBlock n d)).symm xIdx))
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ y, ExecWithin w verifyScanCode x y
        ((15 * sys.syntaxSize + 35) * 2 ^ (n - lptwyBlock n d) + 6) ∧
      VerifyScanPost sys
        (cappedVerifyScan (lptwyPrefix_add_block n d) sys
          (fun b => decide (lptwyBlock n d + 1 ≤ votes b))
          (List.finRange (2 ^ (n - lptwyBlock n d)))
          (2 ^ (n - lptwyBlock n d - lptwyBlock n d))).isSome x y := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  let N := 2 ^ n₁
  let B := 2 ^ (n₁ - n₂)
  have hn₂_le_n₁ : n₂ ≤ n₁ := lptwyBlock_le_prefix n d
  have hBN : B * 2 ^ n₂ = N := by
    dsimp only [B, N]
    rw [← pow_add, Nat.sub_add_cancel hn₂_le_n₁]
  obtain ⟨_, _, _, _, h2n2, _⟩ := lptwy_bases_le d sys
  wram_exec (disch := first | assumption | fits | omega) [verifyScanCode, hframe.zero_eq]
  refine WP.of_spec (verifyScanLoop_spec sys votes x hframe hvotes hw N 0 0 false _ (Nat.zero_add N)
      (Nat.zero_le _) (by wram_simp) (by wram_simp)
      (by
        wram_simp
        rfl)
      (fun _ _ => rfl)
      fun i hi => by
        simp (discharger := exact Nat.lt_of_lt_of_le hi (by decide)) only [set_regs_of_lt])
    fun y hy_post => ⟨?_,
      ⟨by simpa only [Nat.sub_zero, List.drop_zero, Bool.false_or] using hy_post.sAcc_eq,
        hy_post.mem_outside, hy_post.regs_lt⟩⟩
  have hB_le : B ≤ N := by nlinarith [hBN, h2n2]
  have hBy : B * (verifyYCost d sys + 6) ≤ (15 * sys.syntaxSize + 18) * N := by
    have h1 : B * (verifyYCost d sys + 6) =
        (B * 2 ^ n₂) * (15 * sys.syntaxSize + 10) + 8 * B := by
      dsimp only [verifyYCost, n₂]
      ring
    rw [h1, hBN]
    nlinarith
  rw [Nat.sub_zero]
  dsimp only [N, B, n₁, n₂] at hBy hB_le ⊢
  nlinarith

end VerifyScanSpecs

end Cslib.Algorithms.SAT.LptwyInternal
