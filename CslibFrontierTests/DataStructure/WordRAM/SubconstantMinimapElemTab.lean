/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.ElemTab
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapPowChoose

/-!
# Native Word-RAM Tests for `MinimapInit.ElemTab`

Verifies stub-rejecting parameter-free (`¬ReadsWidth`) native `ExecWithin 64` execution for
`initElemProg` on `U' = 4, n' = 2, idBits = 2, chooseUn = 6, X = 2`, certifying `ElemTabRep`,
preserved `ChooseTabRep`, `y.mem ≠ x.mem`, `y ≠ x`, and sentinel `y.mem 80 = 42`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapElemTab

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
open CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapPowChoose

/-- Concrete `MinimapElemEnv` fixture reusing `testInitEnv` (`idBits = 2, elemOff = 3200`). -/
private abbrev testElemEnv : MinimapElemEnv :=
  { base := testInitEnv, idBits := 2, elemOff := 3200 }

private def writeChooseArr : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, mem => mem
  | k + 1, mem =>
    writeBitsAt 5 (100 + k * 4) 4 64 (writeChooseArr k mem) ((k / 3).choose (k % 3))

private def chooseMem0 : ℕ → ℕ := writeChooseArr 15 (fun a => if a = 80 then 42 else 0)

private theorem writeChooseArr_lt_two_pow {n : ℕ} {mem : ℕ → ℕ} (hmem : ∀ a, mem a < 2 ^ 64)
    (a : ℕ) : writeChooseArr n mem a < 2 ^ 64 := by
  induction n generalizing a with
  | zero => exact hmem a
  | succ m ih => exact writeBitsAt_lt_two_pow (by decide) ih _ a

private theorem chooseMem0_outside {a : ℕ} (ha : ¬(5 ≤ a ∧ a < 10)) :
    chooseMem0 a = if a = 80 then 42 else 0 := by
  have h10 : 5 + packedWords 160 1 64 = 10 := by decide
  suffices h : ∀ n ≤ 15, writeChooseArr n (fun x => if x = 80 then 42 else 0) a =
      if a = 80 then 42 else 0 from h 15 le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [writeChooseArr]
    rw [writeBitsAt_outside (totalBits := 160) (by decide) (by omega) _ _ (h10 ▸ ha)]
    exact ih (by omega)

private theorem readBitsAt_writeChooseArr_self {n i : ℕ} {mem : ℕ → ℕ}
    (hf : ∀ j < n, (j / 3).choose (j % 3) < 2 ^ 4) (hi : i < n) :
    readBitsAt 5 (100 + i * 4) 4 64 (writeChooseArr n mem) = (i / 3).choose (i % 3) := by
  induction n with
  | zero => omega
  | succ k ih =>
    dsimp only [writeChooseArr]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · have := Nat.succ_mul i 4 ▸ Nat.mul_le_mul_right 4 hlt
      rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by omega))]
      exact ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) hlt
    · exact readBitsAt_writeBitsAt_self 5 _ 4 64 _ (hf i hi)

private theorem testState0_wf : Memory.WellFormed 64 ⟨chooseMem0, 90⟩ where
  frontier_fits := by decide
  mem_fits a := writeChooseArr_lt_two_pow (fun x => by split_ifs <;> decide) a

private theorem testElemValid : testElemEnv.Valid 2 90 where
  nLeaf_pos := by decide
  nLeaf_le_uLeaf := by decide
  spillRadix_eq := rfl
  spillRadix_pos := by decide
  hdrUniv_le_pow := by decide
  hdrBits_le_w := by decide
  subEntryBits_le_w := by decide
  subTabOff_eq := by decide
  two_nLeaf_lt_slotBits := by decide
  subBits_le_w := by decide
  three_slotBits_le_w := by decide
  transSubOff_eq := by decide
  transMetaOff_eq := by decide
  relocOff_eq := by decide
  two_mul_nLeaf_le_uLeaf := by decide
  chooseUn_eq := by decide
  chooseUn_lt_pow := by decide
  uLeaf_add_nLeaf_lt_pow := by decide
  tables_choose_disjoint := by
    simp only [DisjointIntervals]
    decide
  writeEndBit_fits := by decide
  frontier_le := by decide
  uLeaf_le_pow_idBits := by decide
  idBits_le_w := by decide
  choose_elem_disjoint := by
    simp only [DisjointIntervals]
    decide
  elemWriteEndBit_fits := by decide
  elemFrontier_le := by decide

private theorem chooseMem0_rep :
    ChooseTabRep testElemEnv.base.ctx.env testElemEnv.base.ctx.layout
      testElemEnv.base.chooseOff chooseMem0 where
  choose_eq m hm j hj := by
    dsimp only [testElemEnv, testInitEnv, testInitMm, testInitRep] at hm hj ⊢
    have hbd : ∀ k < 15, (k / 3).choose (k % 3) < 2 ^ 4 := by decide
    have hlt : m * 3 + j < 15 := by omega
    have hm1 : (m * 3 + j) / 3 = m := by omega
    have hj1 : (m * 3 + j) % 3 = j := by omega
    have hself := readBitsAt_writeChooseArr_self (mem := fun a => if a = 80 then 42 else 0) hbd hlt
    rwa [hm1, hj1] at hself

private theorem not_mem_writeRegion_80 : (80 : ℕ) ∉ testElemEnv.writeRegion := by
  have hwr : packedWords testElemEnv.writeEndBit 1 64 < 75 := by decide
  intro h
  change 80 ∈ Set.Ico 5 (5 + packedWords testElemEnv.writeEndBit 1 64) at h
  rw [Set.mem_Ico] at h
  omega

private theorem readBitsAt_chooseMem0_3202 : readBitsAt 5 3202 2 64 chooseMem0 = 0 := by
  have h1 : chooseMem0 55 = 0 := (chooseMem0_outside (by omega)).trans (by decide)
  have h2 : chooseMem0 56 = 0 := (chooseMem0_outside (by omega)).trans (by decide)
  dsimp only [readBitsAt, readBitSlice]
  rw [show 5 + 3202 / 64 = 55 by decide, h1, h2]
  simp only [Nat.zero_shiftRight, Nat.zero_and, Nat.zero_shiftLeft, Nat.xor_zero]

/-- Native `ExecWithin 64` (`¬ReadsWidth`) test of `initElemProg` on `U' = 4, n' = 2, X = 2`. -/
private theorem test_native_initElem :
    let env := testElemEnv
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r)
      (src : Fin 18 → Fin r) (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode env ∧ memoryState frontier x = s₀ ∧
      ExecWithin 64 c x y (C * (memoryCost (initElemProg env) s₀ + 1)) ∧
      ElemTabRep env y.mem ∧
      ChooseTabRep env.base.ctx.env env.base.ctx.layout env.base.chooseOff y.mem ∧
      y.mem 80 = 42 ∧ y.mem ≠ x.mem ∧ y ≠ x := by
  have hft := initElemProg_framedTriple (X := 2) (env := testElemEnv) (s := ⟨chooseMem0, 90⟩)
    testElemValid testState0_wf chooseMem0_rep
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ := runNativeShared realizes_initElem
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun 64 testElemEnv ⟨chooseMem0, 90⟩
    (fun i => by fin_cases i <;> decide) testState0_wf
    ⟨2, rfl, testElemValid, testState0_wf, chooseMem0_rep⟩ hft.validHistory
  have hmy : y.mem = ((Memory.spec 64).clientState ⟨chooseMem0, 90⟩
      (initElemProg testElemEnv)).mem := congrArg Memory.State.mem hm
  have ⟨_, _, hch, hel, _⟩ := hft.post
  have hmn : y.mem ≠ x.mem := fun heq => by
    have hmeq : y.mem = chooseMem0 := heq.trans (congrArg Memory.State.mem hms)
    have he1 := (hel ⟨0, by decide⟩ ⟨1, by decide⟩).symm.trans
      (congrArg (fun m => readBitsAt 5 (3200 + (0 * 2 + 1) * 2) 2 64 m) (hmy.symm.trans hmeq))
    dsimp only [testElemEnv, testInitEnv, testInitMm] at he1
    rw [show 3200 + (0 * 2 + 1) * 2 = 3202 by decide, readBitsAt_chooseMem0_3202] at he1
    set S := (Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩
    change (S.val.orderEmbOfFin S.property ⟨1, by decide⟩).val = 0 at he1
    have hlt := (S.val.orderEmbOfFin S.property).strictMono (by decide : (⟨0, by decide⟩ : Fin 2) <
      ⟨1, by decide⟩)
    have hpos : 0 < (S.val.orderEmbOfFin S.property ⟨1, by decide⟩).val := by
      change (S.val.orderEmbOfFin S.property ⟨0, by decide⟩).val <
        (S.val.orderEmbOfFin S.property ⟨1, by decide⟩).val at hlt
      omega
    exact absurd he1 (Nat.ne_of_gt hpos)
  have h80_0 : chooseMem0 80 = 42 := by
    rw [chooseMem0_outside (by omega)]
    decide
  have h80 : y.mem 80 = 42 :=
    (congrFun hmy 80).trans ((hft.modifies.2 80 (by decide) not_mem_writeRegion_80).trans h80_0)
  exact ⟨⟨chooseMem0, 90⟩, r, C, frontier, src, c, x, y, hnw, hsrc, hms, hex,
    hmy ▸ hel, hmy ▸ hch, h80, hmn, fun heq => hmn (congrArg Data.mem heq)⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapElemTab
