/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg.PageSlice
public import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.RadixFreeTree
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-!
# Concrete and Native Word-RAM Tests for `PageSlice` and `RadixFreeTree`

Ground-term 64-bit concrete tests (`b = 4`, `B = 2`, `nodeChunks = 1`, nonzero base `10`) with
external sentinels (`mem 0 = 777`, `mem 59 = 999`) covering `PageSlice`, `freeTreeSetGenProg`,
`freeTreeFindGenProg`, and `freeTreeFindInRangeGenProg`, together with one native `ExecWithin 64`
(`¬Code.ReadsWidth`, `y ≠ x`) client per access pattern via `RealizesBounded.toRealizes`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.RadixFreeTree

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians
open Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

private theorem runNativeBounded {k : ℕ} {δ α : Type} [WordEncoding α]
    {prog : δ → Memory.Prog α} (input : δ ↪ (Fin k → ℕ))
    {safe : ℕ → δ → Memory.State → Prop}
    (hreal : RealizesBounded .exact prog input WordEncoding.encode safe (fun _ _ => 0)) :
    ∃ (r C : ℕ) (frontier : Fin r) (src : Fin k → Fin r)
      (res : Fin (WordEncoding.width α) → Fin r) (c : Code .exact r),
      ¬c.ReadsWidth ∧
      ∀ (w : ℕ) (d : δ) (s : Memory.State),
        (∀ i, Fits w (input d i)) → Memory.WellFormed w s → safe w d s →
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (prog d)) →
        ∃ x y : Data r,
          x = mkTestData frontier s.frontier (input d) s.mem ∧
          x.regs ∘ src = input d ∧ memoryState frontier x = s ∧
          ExecWithin w c x y (C * (memoryCost (prog d) s + 1)) ∧
          memoryState frontier y = (Memory.spec w).clientState s (prog d) ∧
          ∀ i, y.regs (res i) =
            WordEncoding.encode ((Memory.spec w).clientResult s (prog d)) i := by
  obtain ⟨r, C, frontier, src, res, c, hwidth, hbank, hsrcBank, hrun⟩ :=
    exists_emitted_not_readsWidth hreal.toRealizes
  refine ⟨r, C, frontier, src, res, c, hwidth, fun w d s hfit hwf hsafe hhistory => ?_⟩
  let x := mkTestData frontier s.frontier (input d) s.mem
  have hstate : memoryState frontier x = s := Memory.State.ext rfl (by
    dsimp only [memoryState, x, mkTestData]
    rw [dite_eq_right (Nat.not_lt_of_ge hbank), ite_eq_left rfl])
  have hsrc : x.regs ∘ src = input d := funext fun i => by
    dsimp only [Function.comp_apply, x, mkTestData]
    rw [dite_eq_left (show (src i).val < k from hsrcBank i ▸ i.isLt)]
    exact congrArg (input d) (Fin.ext (hsrcBank i))
  have hx : x.Bounded w := ⟨fun reg => by
    dsimp only [x, mkTestData]
    split_ifs with hinput hfrontier
    · exact hfit ⟨reg.val, hinput⟩
    · exact hwf.frontier_fits
    · exact Nat.two_pow_pos w, hwf.mem_fits⟩
  obtain ⟨y, hex, hm, hout⟩ := hrun w d x hx hsrc (hstate ▸ hsafe) (hstate ▸ hhistory)
  rw [hstate] at hex hm hout
  exact ⟨x, y, rfl, hsrc, hstate, by simpa only [add_zero] using hex, hm, hout⟩

private theorem mem_eq_of_state_eq {r : ℕ} {f : Fin r} {s₁ s₂ : Memory.State} {x y : Data r}
    (hx : memoryState f x = s₁) (hy : memoryState f y = s₂) (heq : y = x) : s₁.mem = s₂.mem :=
  congrArg Memory.State.mem (hx.symm.trans ((congrArg (memoryState f) heq).symm.trans hy))

@[expose] def testFRP : FRTablesParams := ⟨10, 0, 3, 9, 4, 16, 4, 64⟩
@[expose] def testFTP : FreeTreeParams := ⟨testFRP, 2, 1, 15, 3, 31⟩
@[expose] def testState0 : Memory.State :=
  ⟨fun a => if a = 0 then 777 else if a = 59 then 999 else 0, 60⟩

private theorem testState0_wf : Memory.WellFormed 64 testState0 := by
  refine ⟨by decide, fun a => ?_⟩
  dsimp only [testState0]
  split_ifs <;> decide

private theorem testFRP_valid : testFRP.Valid 60 := by
  refine ⟨by decide, by decide, by decide, rfl, rfl, by decide, by decide, by decide,
    Or.inl (by decide), Or.inl (by decide), Or.inl (by decide)⟩

private theorem testFTP_valid : testFTP.Valid 60 := by
  refine ⟨testFRP_valid, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, Set.disjoint_iff.mpr fun a ⟨haT, haFR⟩ => ?_⟩
  simp only [FreeTreeParams.treeRegion, FRTablesParams.allRegion, FRTablesParams.popRegion,
    FRTablesParams.selRegion, FRTablesParams.kickRegion, Set.mem_union, Set.mem_Ico,
    packedWords, testFTP, testFRP] at haT haFR
  omega

theorem test_pageSlice_ops :
    let addr : PageSliceAddr := ⟨45, 0, 62, 5, 64⟩
    let s1 := (Memory.spec 64).clientState testState0 (writePageSliceGenProg (addr, 21))
    (Memory.spec 64).ValidHistory testState0
      ((Memory.spec 64).clientHistory testState0 (writePageSliceGenProg (addr, 21))) ∧
    (Memory.spec 64).clientResult s1 (readPageSliceGenProg addr) = 21 ∧
    s1.mem 0 = 777 ∧ s1.mem 59 = 999 := by
  let addr : PageSliceAddr := ⟨45, 0, 62, 5, 64⟩
  have hval : addr.Valid testState0 := ⟨by decide, by decide, by decide⟩
  have hwr := framedTriple_writePageSliceGen addr 21 testState0 testState0_wf hval
  have hval1 : addr.Valid ((Memory.spec 64).clientState testState0
      (writePageSliceGenProg (addr, 21))) := by
    rw [hwr.post]
    exact ⟨hval.w_pos, hval.width_le, hval.in_bounds⟩
  have hrd := framedTriple_readPageSliceGen addr _ hval1
  refine ⟨hwr.validHistory, ?_, ?_, ?_⟩
  · rw [hrd.post.2, hwr.post]
    exact readBitSlice_writeBitSlice_self 45 addr.wordOff addr.bitOff 5 64 testState0.mem
      (by decide)
  · exact (hwr.modifies.mem_eq_of_not_mem (a := 0) (by decide) (by simp [Set.mem_Ico, addr,
      PageSliceAddr.wordOff, PageSliceAddr.touchedWords])).trans rfl
  · exact (hwr.modifies.mem_eq_of_not_mem (a := 59) (by decide) (by simp [Set.mem_Ico, addr,
      PageSliceAddr.wordOff, PageSliceAddr.touchedWords])).trans rfl

private theorem test_tree_state0_valid :
    let s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
    (extractFreeTree testFTP s0.mem 0).Valid ∧
      (extractFreeTree testFTP s0.mem 0).findFree? = some 0 ∧
      FRTablesRep testFRP s0.mem ∧ s0.frontier = 60 ∧ Memory.WellFormed 64 s0 ∧
      s0.mem 0 = 777 ∧ s0.mem 59 = 999 := by
  have hinit := framedTriple_initFRTablesGen testFRP testState0 testState0_wf testFRP_valid
  set s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
  have hzero : ∀ a ∈ testFTP.treeRegion, s0.mem a = 0 := fun a haT => by
    have haNot : a ∉ testFRP.allRegion := Set.disjoint_left.mp testFTP_valid.disj_tree_fr haT
    have haLt : a < 60 := by
      have := testFTP_valid.tree_in_bounds
      simp only [FreeTreeParams.treeRegion, Set.mem_Ico, testFTP, testFRP] at this haT
      omega
    have hm : s0.mem a = testState0.mem a := hinit.modifies.mem_eq_of_not_mem haLt haNot
    rw [hm]
    simp only [FreeTreeParams.treeRegion, Set.mem_Ico, testFTP, testFRP] at haT
    dsimp only [testState0]
    split_ifs <;> first | rfl | omega
  have hval := valid_extractFreeTree_of_zero testFTP_valid hzero (treeIdx := 0) (by decide)
  have hmem0 : (extractFreeTree testFTP s0.mem 0).isFree 0 = true := by
    rw [isFree_extractFreeTree (by decide : 0 < testFTP.B)]
    have hz0 : s0.mem (testFTP.frp.base + testFTP.offTree +
        (0 * testFTP.B ^ 6 + 0) / testFTP.frp.w) = 0 := by
      simpa [testFTP, testFRP] using hzero _ (by simp [FreeTreeParams.treeRegion, testFTP, testFRP])
    rw [memBit, hz0]
    decide
  have hfin : (extractFreeTree testFTP s0.mem 0).findFree? = some 0 := by
    rw [freeSlotTree_findFree?_eq_fin_find? hval.1, show (Fin.find? fun r : Fin (testFTP.B ^ 6) =>
        (extractFreeTree testFTP s0.mem 0).isFree r.val) = some ⟨0, by decide⟩ from
      Fin.find?_eq_some_iff.mpr ⟨hmem0, fun r hr => absurd (Fin.lt_def.mp hr) (Nat.not_lt_zero _)⟩]
    rfl
  have hs0 : s0.mem 0 = 777 := (hinit.modifies.mem_eq_of_not_mem (a := 0) (by decide) (by
    simp [FRTablesParams.allRegion, FRTablesParams.popRegion, FRTablesParams.selRegion,
      FRTablesParams.kickRegion, packedWords, testFRP])).trans rfl
  have hs59 : s0.mem 59 = 999 := (hinit.modifies.mem_eq_of_not_mem (a := 59) (by decide) (by
    simp [FRTablesParams.allRegion, FRTablesParams.popRegion, FRTablesParams.selRegion,
      FRTablesParams.kickRegion, packedWords, testFRP])).trans rfl
  exact ⟨hval.1, hfin, hinit.post.2.2, hinit.post.1, hinit.post.2.1, hs0, hs59⟩

private theorem set_step_props {s : Memory.State} (hwf : Memory.WellFormed 64 s)
    (hfr : s.frontier = 60) (hrep : FRTablesRep testFRP s.mem)
    (hvTree : (extractFreeTree testFTP s.mem 0).Valid)
    (hsent : s.mem 0 = 777 ∧ s.mem 59 = 999) (slot occBit : ℕ) (hsl : slot < 64) :
    let t := (Memory.spec 64).clientState s (freeTreeSetGenProg (testFTP, (0, (slot, occBit))))
    Memory.WellFormed 64 t ∧ t.frontier = 60 ∧ FRTablesRep testFRP t.mem ∧
      extractFreeTree testFTP t.mem 0 =
        (extractFreeTree testFTP s.mem 0).setSlot (occBit &&& 1 == 0) slot ∧
      (extractFreeTree testFTP t.mem 0).Valid ∧ (t.mem 0 = 777 ∧ t.mem 59 = 999) := by
  have hv : testFTP.Valid s.frontier := hfr ▸ testFTP_valid
  have hft := framedTriple_freeTreeSetGen hwf hv hrep (treeIdx := 0) (by decide) hsl
    (occBit := occBit)
  have hrep' : FRTablesRep testFRP _ := hrep.congr (by decide) fun a haFR => by
    have haLt : a < 60 := by
      have hp := testFTP_valid.frp_valid.pop_in_bounds
      have hs := testFTP_valid.frp_valid.sel_in_bounds
      have hk := testFTP_valid.frp_valid.kick_in_bounds
      simp only [FRTablesParams.allRegion, FRTablesParams.popRegion, FRTablesParams.selRegion,
        FRTablesParams.kickRegion, Set.mem_union, Set.mem_Ico, packedWords,
        testFTP, testFRP] at hp hs hk haFR
      omega
    exact (hft.modifies.mem_eq_of_disjoint testFTP_valid.disj_tree_fr (hfr.symm ▸ haLt) haFR).symm
  have hs0 : ((Memory.spec 64).clientState s
      (freeTreeSetGenProg (testFTP, (0, (slot, occBit))))).mem 0 = 777 :=
    (hft.modifies.mem_eq_of_not_mem (a := 0) (hfr ▸ by decide) (by
      simp [FreeTreeParams.treeRegion, Set.mem_Ico, testFTP, testFRP])).trans hsent.1
  have hs59 : ((Memory.spec 64).clientState s
      (freeTreeSetGenProg (testFTP, (0, (slot, occBit))))).mem 59 = 999 :=
    (hft.modifies.mem_eq_of_not_mem (a := 59) (hfr ▸ by decide) (by
      simp [FreeTreeParams.treeRegion, Set.mem_Ico, testFTP, testFRP])).trans hsent.2
  exact ⟨hft.post.2.1, hft.post.1.trans hfr, hrep', hft.post.2.2 0 (by decide),
    (hft.post.2.2 0 (by decide)).symm ▸ FreeSlotTree.setSlot_preserves_valid _ _ _ hvTree,
    hs0, hs59⟩

private theorem tree5_isFree_lt {m0 m1 m2 m3 m4 m5 : ℕ → ℕ}
    (he1 : extractFreeTree testFTP m1 0 = (extractFreeTree testFTP m0 0).setSlot false 0)
    (he2 : extractFreeTree testFTP m2 0 = (extractFreeTree testFTP m1 0).setSlot false 1)
    (he3 : extractFreeTree testFTP m3 0 = (extractFreeTree testFTP m2 0).setSlot false 2)
    (he4 : extractFreeTree testFTP m4 0 = (extractFreeTree testFTP m3 0).setSlot false 3)
    (he5 : extractFreeTree testFTP m5 0 = (extractFreeTree testFTP m4 0).setSlot false 4)
    {r : ℕ} (hr : r < 5) : (extractFreeTree testFTP m5 0).isFree r = false := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with h | h | h | h | h
  · rw [h, he5, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he4, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he3, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he2, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he1, FreeSlotTree.isFree_setSlot_self _ _ _ (by decide)]
  · rw [h, he5, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he4, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he3, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he2, FreeSlotTree.isFree_setSlot_self _ _ _ (by decide)]
  · rw [h, he5, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he4, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he3, FreeSlotTree.isFree_setSlot_self _ _ _ (by decide)]
  · rw [h, he5, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he4, FreeSlotTree.isFree_setSlot_self _ _ _ (by decide)]
  · rw [h, he5, FreeSlotTree.isFree_setSlot_self _ _ _ (by decide)]

private theorem test_tree_state5_valid :
    let s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
    let set := fun st k =>
      (Memory.spec 64).clientState st (freeTreeSetGenProg (testFTP, (0, (k, 1))))
    let s5 := set (set (set (set (set s0 0) 1) 2) 3) 4
    Memory.WellFormed 64 s5 ∧ s5.frontier = 60 ∧ FRTablesRep testFRP s5.mem ∧
      (extractFreeTree testFTP s5.mem 0).Valid ∧
      (Fin.find? fun r : Fin (testFTP.B ^ 6) =>
        (extractFreeTree testFTP s5.mem 0).isFree r.val) = some ⟨5, by decide⟩ ∧
      (s5.mem 0 = 777 ∧ s5.mem 59 = 999) := by
  set s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
  let set := fun st k =>
    (Memory.spec 64).clientState st (freeTreeSetGenProg (testFTP, (0, (k, 1))))
  set s5 := set (set (set (set (set s0 0) 1) 2) 3) 4
  obtain ⟨hv0, _, hrep0, hfr0, hwf0, hs0⟩ := test_tree_state0_valid
  obtain ⟨hwf1, hfr1, hrep1, he1, hv1, hs1⟩ :=
    set_step_props hwf0 hfr0 hrep0 hv0 hs0 0 1 (by decide)
  obtain ⟨hwf2, hfr2, hrep2, he2, hv2, hs2⟩ :=
    set_step_props hwf1 hfr1 hrep1 hv1 hs1 1 1 (by decide)
  obtain ⟨hwf3, hfr3, hrep3, he3, hv3, hs3⟩ :=
    set_step_props hwf2 hfr2 hrep2 hv2 hs2 2 1 (by decide)
  obtain ⟨hwf4, hfr4, hrep4, he4, hv4, hs4⟩ :=
    set_step_props hwf3 hfr3 hrep3 hv3 hs3 3 1 (by decide)
  obtain ⟨hwf5, hfr5, hrep5, he5, hv5, hs5⟩ :=
    set_step_props hwf4 hfr4 hrep4 hv4 hs4 4 1 (by decide)
  have hzero5 : (extractFreeTree testFTP s5.mem 0).isFree 5 = true := by
    rw [he5, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he4, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he3, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he2, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he1, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      isFree_extractFreeTree (by decide : 0 < testFTP.B)]
    have hinit := framedTriple_initFRTablesGen testFRP testState0 testState0_wf testFRP_valid
    have haNot : 25 ∉ testFRP.allRegion := by
      simp [FRTablesParams.allRegion, FRTablesParams.popRegion, FRTablesParams.selRegion,
        FRTablesParams.kickRegion, packedWords, testFRP]
    have hm25 : s0.mem 25 = 0 := (hinit.modifies.mem_eq_of_not_mem (by decide) haNot).trans rfl
    have h25 :
        testFTP.frp.base + testFTP.offTree + (0 * testFTP.B ^ 6 + 5) / testFTP.frp.w = 25 := by
      decide
    rw [memBit, h25, hm25]
    decide
  have hfin5 : (Fin.find? fun r : Fin (testFTP.B ^ 6) =>
      (extractFreeTree testFTP s5.mem 0).isFree r.val) = some ⟨5, by decide⟩ :=
    Fin.find?_eq_some_iff.mpr ⟨hzero5, fun r hr =>
      tree5_isFree_lt he1 he2 he3 he4 he5 (Fin.lt_def.mp hr)⟩
  exact ⟨hwf5, hfr5, hrep5, hv5, hfin5, hs5⟩

private theorem trace_range_facts_5 (mem : ℕ → ℕ)
    (hfin5 : (Fin.find? fun r : Fin (testFTP.B ^ 6) =>
      (extractFreeTree testFTP mem 0).isFree r.val) = some ⟨5, by decide⟩) :
    (Fin.find? fun r : Fin (testFTP.B ^ 6) =>
      (extractFreeTree testFTP mem 0).isFree r.val && decide (4 = 0 ∨ (0 ≤ r.val ∧ r.val < 4))) =
      none ∧
    (Fin.find? fun r : Fin (testFTP.B ^ 6) =>
      (extractFreeTree testFTP mem 0).isFree r.val && decide (4 = 0 ∨ (4 ≤ r.val ∧ r.val < 8))) =
      some ⟨5, by decide⟩ ∧
    (Fin.find? fun r : Fin (testFTP.B ^ 6) =>
      (extractFreeTree testFTP mem 0).isFree r.val && decide (0 = 0 ∨ (0 ≤ r.val ∧ r.val < 0))) =
      some ⟨5, by decide⟩ := by
  have hsp5 := Fin.find?_eq_some_iff.mp hfin5
  have hisLt5 : ∀ r : Fin (testFTP.B ^ 6), r.val < 5 →
      (extractFreeTree testFTP mem 0).isFree r.val = false := fun r hr =>
    hsp5.2 r (Fin.lt_def.mpr hr)
  refine ⟨Fin.find?_eq_none_iff.mpr fun r => ?_, Fin.find?_eq_some_iff.mpr ⟨?_, ?_⟩,
    by simpa using hfin5⟩
  · rcases lt_or_ge r.val 4 with hlt | hge
    · simp [hisLt5 r (Nat.lt_trans hlt (by decide))]
    · simp [show ¬(r.val < 4) by omega]
  · simp [hsp5.1]
  · intro r hr
    simp [hisLt5 r (Fin.lt_def.mp hr)]

theorem test_radix_tree_trace :
    let s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
    let set := fun st k occ =>
      (Memory.spec 64).clientState st (freeTreeSetGenProg (testFTP, (0, (k, occ))))
    let s5 := set (set (set (set (set s0 0 1) 1 1) 2 1) 3 1) 4 1
    let s6 := set s5 0 0
    (Memory.spec 64).clientResult s5 (freeTreeFindGenProg (testFTP, 0)) = 5 ∧
    (Memory.spec 64).clientResult s5 (freeTreeFindInRangeGenProg (testFTP, (0, (1, 4)))) = 64 ∧
    (Memory.spec 64).clientResult s5 (freeTreeFindInRangeGenProg (testFTP, (0, (6, 4)))) = 5 ∧
    (Memory.spec 64).clientResult s5 (freeTreeFindInRangeGenProg (testFTP, (0, (0, 0)))) = 5 ∧
    (Memory.spec 64).clientResult s6 (freeTreeFindGenProg (testFTP, 0)) = 0 ∧
    s6.mem 0 = 777 ∧ s6.mem 59 = 999 := by
  set s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
  let set := fun st k occ =>
    (Memory.spec 64).clientState st (freeTreeSetGenProg (testFTP, (0, (k, occ))))
  set s5 := set (set (set (set (set s0 0 1) 1 1) 2 1) 3 1) 4 1
  set s6 := set s5 0 0
  obtain ⟨hwf5, hfr5, hrep5, hv5, hfin5, hs5⟩ := test_tree_state5_valid
  have hv5' : testFTP.Valid s5.frontier := hfr5 ▸ testFTP_valid
  have hfind5 := framedTriple_freeTreeFindGen hv5' hrep5 (treeIdx := 0) (by decide) hv5
  have hrng_full := framedTriple_freeTreeFindInRangeGen hv5' hrep5 (treeIdx := 0) (by decide) hv5
    (Or.inr ⟨by decide, by decide⟩) (hintSlot := 1) (binSz := 4)
  have hrng_hit := framedTriple_freeTreeFindInRangeGen hv5' hrep5 (treeIdx := 0) (by decide) hv5
    (Or.inr ⟨by decide, by decide⟩) (hintSlot := 6) (binSz := 4)
  have hrng_all := framedTriple_freeTreeFindInRangeGen hv5' hrep5 (treeIdx := 0) (by decide) hv5
    (Or.inl rfl) (hintSlot := 0) (binSz := 0)
  obtain ⟨hnone, hhit, hall⟩ := trace_range_facts_5 s5.mem hfin5
  obtain ⟨hwf6, hfr6, hrep6, he6, hv6, hs6⟩ :=
    set_step_props hwf5 hfr5 hrep5 hv5 hs5 0 0 (by decide)
  have hfin6 : (Fin.find? fun r : Fin (testFTP.B ^ 6) =>
      (extractFreeTree testFTP s6.mem 0).isFree r.val) = some ⟨0, by decide⟩ :=
    Fin.find?_eq_some_iff.mpr
      ⟨by
         rw [he6]
         exact FreeSlotTree.isFree_setSlot_self _ true 0 (by decide),
       fun r hr => absurd (Fin.lt_def.mp hr) (Nat.not_lt_zero _)⟩
  have hfind6 := framedTriple_freeTreeFindGen (hfr6 ▸ testFTP_valid) hrep6 (treeIdx := 0)
    (by decide) hv6
  refine ⟨?_, ?_, ?_, ?_, ?_, hs6⟩
  · exact hfind5.post.2.trans (by
      rw [freeSlotTree_findFree?_eq_fin_find? hv5, hfin5]
      rfl)
  · exact hrng_full.post.2.trans (by
      rw [hnone]
      rfl)
  · exact hrng_hit.post.2.trans (by
      rw [hhit]
      rfl)
  · exact hrng_all.post.2.trans (by
      rw [hall]
      rfl)
  · exact hfind6.post.2.trans (by
      rw [freeSlotTree_findFree?_eq_fin_find? hv6, hfin6]
      rfl)

theorem native_writePageSlice :
    ∃ (r C : ℕ) (frontier : Fin r) (_src : Fin 6 → Fin r) (_res : Fin 0 → Fin r)
      (c : Code .exact r), ¬c.ReadsWidth ∧
      ∃ x y : Data r,
        ExecWithin 64 c x y (C * (memoryCost (writePageSliceGenProg (⟨45, 0, 62, 5, 64⟩, 21))
          testState0 + 1)) ∧
        y ≠ x ∧ (memoryState frontier y).mem 0 = 777 ∧ (memoryState frontier y).mem 59 = 999 := by
  obtain ⟨r, C, frontier, src, res, c, hnw, hrun⟩ :=
    runNativeBounded (appendWords pageSliceAddrWords wordWords) realizesBounded_writePageSliceGen
  let addr : PageSliceAddr := ⟨45, 0, 62, 5, 64⟩
  have hval : addr.Valid testState0 := ⟨by decide, by decide, by decide⟩
  have hwr := framedTriple_writePageSliceGen addr 21 testState0 testState0_wf hval
  obtain ⟨x, y, _, _, hxs, hex, hys, _⟩ := hrun 64 (addr, 21) testState0
    (fun i => by fin_cases i <;> decide) testState0_wf ⟨rfl, hval⟩ hwr.validHistory
  have hne : y ≠ x := fun heq => by
    have hmeq := mem_eq_of_state_eq hxs hys heq
    have hrb := congrArg (fun m => readBitSlice addr.base addr.wordOff addr.bitOff 5 64 m) hmeq
    have h21 : readBitSlice addr.base addr.wordOff addr.bitOff 5 64
        ((Memory.spec 64).clientState testState0 (writePageSliceGenProg (addr, 21))).mem = 21 := by
      rw [hwr.post]
      exact readBitSlice_writeBitSlice_self 45 addr.wordOff addr.bitOff 5 64 testState0.mem
        (by decide)
    have h0 : readBitSlice addr.base addr.wordOff addr.bitOff 5 64 testState0.mem = 0 := by decide
    omega
  exact ⟨r, C, frontier, src, res, c, hnw, x, y, hex, hne,
    hys ▸ test_pageSlice_ops.2.2.1, hys ▸ test_pageSlice_ops.2.2.2⟩

theorem native_freeTreeSet :
    let s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
    ∃ (r C : ℕ) (frontier : Fin r) (_src : Fin 16 → Fin r) (_res : Fin 0 → Fin r)
      (c : Code .exact r), ¬c.ReadsWidth ∧
      ∃ x y : Data r,
        ExecWithin 64 c x y
          (C * (memoryCost (freeTreeSetGenProg (testFTP, (0, (0, 1)))) s0 + 1)) ∧
        y ≠ x ∧ (memoryState frontier y).mem 0 = 777 ∧ (memoryState frontier y).mem 59 = 999 := by
  obtain ⟨hv0, hfin0, hrep0, hfr0, hwf0, hs0⟩ := test_tree_state0_valid
  set s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
  set s1 := (Memory.spec 64).clientState s0 (freeTreeSetGenProg (testFTP, (0, (0, 1))))
  obtain ⟨_, _, _, he1, _, hs1⟩ := set_step_props hwf0 hfr0 hrep0 hv0 hs0 0 1 (by decide)
  obtain ⟨r, C, frontier, src, res, c, hnw, hrun⟩ :=
    runNativeBounded (appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
      realizesBounded_freeTreeSetGen
  have hft := framedTriple_freeTreeSetGen hwf0 (hfr0 ▸ testFTP_valid) hrep0 (treeIdx := 0)
    (by decide) (by decide : 0 < testFTP.B ^ 6) (occBit := 1)
  obtain ⟨x, y, _, _, hxs, hex, hys, _⟩ := hrun 64 (testFTP, (0, (0, 1))) s0
    (fun i => by fin_cases i <;> decide) hwf0
    ⟨rfl, hfr0 ▸ testFTP_valid, by decide, by decide, hrep0⟩ hft.validHistory
  have hne : y ≠ x := fun heq => by
    have heq' := congrArg (extractFreeTree testFTP · 0) (mem_eq_of_state_eq hxs hys heq)
    have h1 : (extractFreeTree testFTP s1.mem 0).isFree 0 = false := by
      rw [he1]
      exact FreeSlotTree.isFree_setSlot_self _ false 0 (by decide)
    have h0 : (extractFreeTree testFTP s0.mem 0).isFree 0 = true :=
      FreeSlotTree.findFree?_sound _ hv0 hfin0
    rw [← heq', h0] at h1
    contradiction
  exact ⟨r, C, frontier, src, res, c, hnw, x, y, hex, hne, hys ▸ hs1.1, hys ▸ hs1.2⟩

theorem native_freeTreeFind :
    let s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
    let set := fun st k =>
      (Memory.spec 64).clientState st (freeTreeSetGenProg (testFTP, (0, (k, 1))))
    let s5 := set (set (set (set (set s0 0) 1) 2) 3) 4
    ∃ (r C : ℕ) (frontier : Fin r) (_src : Fin 14 → Fin r) (res : Fin 1 → Fin r)
      (c : Code .exact r), ¬c.ReadsWidth ∧
      ∃ x y : Data r,
        ExecWithin 64 c x y (C * (memoryCost (freeTreeFindGenProg (testFTP, 0)) s5 + 1)) ∧
        y ≠ x ∧ y.regs (res 0) = 5 ∧
        (memoryState frontier y).mem 0 = 777 ∧ (memoryState frontier y).mem 59 = 999 := by
  obtain ⟨hwf5, hfr5, hrep5, hv5, _, hs5⟩ := test_tree_state5_valid
  set s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
  let set := fun st k =>
    (Memory.spec 64).clientState st (freeTreeSetGenProg (testFTP, (0, (k, 1))))
  set s5 := set (set (set (set (set s0 0) 1) 2) 3) 4
  obtain ⟨r, C, frontier, src, res, c, hnw, hrun⟩ :=
    runNativeBounded (appendWords freeTreeParamsWords wordWords) realizesBounded_freeTreeFindGen
  have hft := framedTriple_freeTreeFindGen (hfr5 ▸ testFTP_valid) hrep5 (treeIdx := 0)
    (by decide) hv5
  have hft_st : (Memory.spec 64).clientState s5 (freeTreeFindGenProg (testFTP, 0)) = s5 :=
    hft.post.1
  obtain ⟨x, y, hx, _, _, hex, hys, hout⟩ := hrun 64 (testFTP, 0) s5
    (fun i => by fin_cases i <;> decide) hwf5
    ⟨rfl, hfr5 ▸ testFTP_valid, by decide, hrep5⟩ hft.validHistory
  have hout0 : y.regs (res 0) = 5 := (hout 0).trans (by
    change (Memory.spec 64).clientResult s5 (freeTreeFindGenProg (testFTP, 0)) = 5
    exact test_radix_tree_trace.1)
  have hne : y ≠ x := ne_of_reg_ne_init hx hout0 (by decide) (by
      rw [hfr5]
      decide)
    fun j => by fin_cases j <;> decide
  exact ⟨r, C, frontier, src, res, c, hnw, x, y, hex, hne, hout0,
    by
      rw [hys, hft_st]
      exact hs5.1,
    by
      rw [hys, hft_st]
      exact hs5.2⟩

theorem native_freeTreeFindInRange :
    let s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
    let set := fun st k =>
      (Memory.spec 64).clientState st (freeTreeSetGenProg (testFTP, (0, (k, 1))))
    let s5 := set (set (set (set (set s0 0) 1) 2) 3) 4
    ∃ (r C : ℕ) (frontier : Fin r) (_src : Fin 16 → Fin r) (res : Fin 1 → Fin r)
      (c : Code .exact r), ¬c.ReadsWidth ∧
      ∃ x y : Data r,
        ExecWithin 64 c x y
          (C * (memoryCost (freeTreeFindInRangeGenProg (testFTP, (0, (6, 4)))) s5 + 1)) ∧
        y ≠ x ∧ y.regs (res 0) = 5 ∧
        (memoryState frontier y).mem 0 = 777 ∧ (memoryState frontier y).mem 59 = 999 := by
  obtain ⟨hwf5, hfr5, hrep5, hv5, _, hs5⟩ := test_tree_state5_valid
  set s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
  let set := fun st k =>
    (Memory.spec 64).clientState st (freeTreeSetGenProg (testFTP, (0, (k, 1))))
  set s5 := set (set (set (set (set s0 0) 1) 2) 3) 4
  obtain ⟨r, C, frontier, src, res, c, hnw, hrun⟩ := runNativeBounded
    (appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
    realizesBounded_freeTreeFindInRangeGen
  have hft := framedTriple_freeTreeFindInRangeGen (hfr5 ▸ testFTP_valid) hrep5 (treeIdx := 0)
    (by decide) hv5 (Or.inr ⟨by decide, by decide⟩) (hintSlot := 6) (binSz := 4)
  have hft_st : (Memory.spec 64).clientState s5
      (freeTreeFindInRangeGenProg (testFTP, (0, (6, 4)))) = s5 := hft.post.1
  obtain ⟨x, y, hx, _, _, hex, hys, hout⟩ := hrun 64 (testFTP, (0, (6, 4))) s5
    (fun i => by fin_cases i <;> decide) hwf5
    ⟨rfl, hfr5 ▸ testFTP_valid, by decide, hrep5⟩ hft.validHistory
  have hout0 : y.regs (res 0) = 5 := (hout 0).trans (by
    change (Memory.spec 64).clientResult s5
      (freeTreeFindInRangeGenProg (testFTP, (0, (6, 4)))) = 5
    exact test_radix_tree_trace.2.2.1)
  have hne : y ≠ x := ne_of_reg_ne_init hx hout0 (by decide) (by
      rw [hfr5]
      decide)
    fun j => by fin_cases j <;> decide
  exact ⟨r, C, frontier, src, res, c, hnw, x, y, hex, hne, hout0,
    by
      rw [hys, hft_st]
      exact hs5.1,
    by
      rw [hys, hft_st]
      exact hs5.2⟩

end CslibFrontierTests.DataStructure.WordRAM.RadixFreeTree

end
