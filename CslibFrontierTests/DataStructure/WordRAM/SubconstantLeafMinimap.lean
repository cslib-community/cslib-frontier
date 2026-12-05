/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-!
# Native Word-RAM Tests for `LeafMinimap`

Verifies stub-rejecting native Word-RAM execution (`¬ReadsWidth`, `ExecWithin 24`) for
`LeafMinimap` toward `#5349` ([LiLiangYuZhou2024]; [Patrascu2008]) via plain `public import` only:
ONE compiled `c : Code .exact r` (`¬c.ReadsWidth`) per program at `U' = 3, n' = 2, Q = 2, V = 7`
exercised on BOTH active (`0`) and absent (`2`) keys for `minimapLookupHeaderGenProg`,
`minimapQueryGenProg`, and `minimapOverwriteGenProg` with concrete outputs, `y ≠ x`, memory-frame
preservation, and external sentinel (`y.mem 24 = 42`) preservation.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantLeafMinimap

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

private theorem ne_appendWords {α β : Type} {k l : ℕ} {f : α ↪ (Fin k → ℕ)} {g : β ↪ (Fin l → ℕ)}
    {a : α} {b : β} {v : ℕ} (ha : ∀ i, f a i ≠ v) (hb : ∀ j, g b j ≠ v) :
    ∀ i, appendWords f g (a, b) i ≠ v :=
  Fin.addCases (fun i => by simpa [appendWords, Fin.appendEquiv] using ha i)
    (fun j => by simpa [appendWords, Fin.appendEquiv] using hb j)

private abbrev testMmEnv : MinimapEnv :=
  { w := 24, streamBase := 5, uLeaf := 3, nLeaf := 2, chooseUn := 3, spillRadix := 4, hdrBits := 24,
    subEntryBits := 24, mmTabBitOff := 72, subTabOff := 144 }

private abbrev testMmCtx : MinimapLeafCtx :=
  ⟨testMmEnv, ⟨24, 7, barrettMuLo 24 7, barrettMuHi 24 7, 2⟩, ⟨24, 48⟩⟩

private def testScheme : DynamicMatching.Scheme 3 2 := fun _ => Equiv.refl (Fin 5)

private def pairOf : Fin 3 → Fin 3 × Fin 3
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

private def subSetOf (i : Fin 3) : Finset (Fin 3) := {(pairOf i).1, (pairOf i).2}

private theorem subSetOf_card (i : Fin 3) : (subSetOf i).card = 2 := by
  fin_cases i <;> decide

private theorem pairOf_lt (i : Fin 3) : (pairOf i).1 < (pairOf i).2 := by
  fin_cases i <;> decide

private theorem subsetEquiv_subSetOf (i : Fin 3) :
    Cslib.BitString.subsetEquiv 3 2 ⟨subSetOf i, subSetOf_card i⟩ = ⟨i.val, i.isLt⟩ := by
  fin_cases i
  all_goals
    apply Fin.ext
    rw [Cslib.BitString.val_subsetEquiv]
    decide

private theorem subsetEquiv_three_two_symm (i : Fin (Nat.choose 3 2)) :
    ((Cslib.BitString.subsetEquiv 3 2).symm i).val = subSetOf ⟨i.val, i.isLt⟩ :=
  congrArg Subtype.val ((Equiv.symm_apply_eq _).mpr (subsetEquiv_subSetOf ⟨i.val, i.isLt⟩).symm)

private theorem orderEmbOfFin_subSetOf (i : Fin 3) (hc : (subSetOf i).card = 2) :
    (subSetOf i).orderEmbOfFin hc ⟨0, by decide⟩ = (pairOf i).1 ∧
    (subSetOf i).orderEmbOfFin hc ⟨1, by decide⟩ = (pairOf i).2 := by
  have hab := pairOf_lt i
  have hlt := (Finset.orderEmbOfFin (subSetOf i) hc).strictMono
    (show (⟨0, by decide⟩ : Fin 2) < ⟨1, by decide⟩ by decide)
  have hm0 := Finset.mem_insert.mp (Finset.orderEmbOfFin_mem (subSetOf i) hc ⟨0, by decide⟩)
  have hm1 := Finset.mem_insert.mp (Finset.orderEmbOfFin_mem (subSetOf i) hc ⟨1, by decide⟩)
  simp only [Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
  · rw [h0, h1] at hlt
    exact absurd hlt (lt_irrefl _)
  · exact ⟨h0, h1⟩
  · rw [h0, h1] at hlt
    exact absurd (hab.trans hlt) (lt_irrefl _)
  · rw [h0, h1] at hlt
    exact absurd hlt (lt_irrefl _)

private theorem pair_orderIso_symm {S : Finset (Fin 3)} (hS : S.card = 2) {i : Fin 3}
    (heq : S = subSetOf i) {u : Fin 3} (hu : u ∈ S) :
    ((S.orderIsoOfFin hS).symm ⟨u, hu⟩).val = if u = (pairOf i).1 then 0 else 1 := by
  subst heq
  obtain ⟨he0, he1⟩ := orderEmbOfFin_subSetOf i hS
  rcases Finset.mem_insert.mp hu with rfl | h2
  · rw [ite_eq_left rfl, show (⟨(pairOf i).1, hu⟩ : subSetOf i) =
      (subSetOf i).orderIsoOfFin hS ⟨0, by decide⟩ from Subtype.ext he0.symm,
      OrderIso.symm_apply_apply]
  · obtain rfl : u = (pairOf i).2 := Finset.mem_singleton.mp h2
    rw [ite_eq_right (pairOf_lt i).ne', show (⟨(pairOf i).2, hu⟩ : subSetOf i) =
      (subSetOf i).orderIsoOfFin hS ⟨1, by decide⟩ from Subtype.ext he1.symm,
      OrderIso.symm_apply_apply]

private theorem readBitsAt_aligned {base k width w : ℕ} (hw : 0 < w) (hkw : width ≤ w)
    {mem : ℕ → ℕ} (hlt : mem (base + k) < 2 ^ width) :
    readBitsAt base (k * w) width w mem = mem (base + k) := by
  dsimp only [readBitsAt, readBitSlice]
  rw [Nat.mul_div_cancel _ hw, Nat.mul_mod_left, Nat.sub_zero, min_eq_left hkw, Nat.sub_self,
    pow_zero, Nat.sub_self, Nat.and_zero, Nat.zero_shiftLeft, Nat.xor_zero,
    Nat.shiftRight_zero, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

private noncomputable def testSlot (i u : Fin 3) : ℕ :=
  if hu : u ∈ subSetOf i then
    (DynamicMatching.matching testScheme (subSetOf i) (subSetOf_card i).le ⟨u, hu⟩).val else 0

private theorem testSlot_lt (i u : Fin 3) : testSlot i u < 2 := by
  dsimp only [testSlot]
  split_ifs with hu
  · exact (DynamicMatching.matching testScheme (subSetOf i) (subSetOf_card i).le ⟨u, hu⟩).isLt
  · omega

private theorem testSlot_eq {S : Finset (Fin 3)} (hS : S.card ≤ 2) {i : Fin 3}
    (heq : S = subSetOf i) {u : Fin 3} (hu : u ∈ S) :
    (DynamicMatching.matching testScheme S hS ⟨u, hu⟩).val = testSlot i u := by
  subst heq
  simp only [testSlot, dite_eq_left hu]

private noncomputable def expSub (j : ℕ) : ℕ :=
  let i : Fin 3 := ⟨(j / 3) % 3, Nat.mod_lt _ (by decide)⟩
  let u : Fin 3 := ⟨j % 3, Nat.mod_lt _ (by decide)⟩
  if u ∈ subSetOf i then 1 + (if u = (pairOf i).1 then 0 else 1) + 2 * testSlot i u else 0

private noncomputable def testTabMem (a : ℕ) : ℕ :=
  if 8 ≤ a ∧ a < 11 then 4 ^ (a - 8)
  else if 11 ≤ a ∧ a < 20 then expSub (a - 11)
  else if a = 24 then 42 else 0

private theorem testTabMem_lt (a : ℕ) : testTabMem a < 2 ^ 24 := by
  dsimp only [testTabMem]
  split_ifs
  · exact (Nat.pow_le_pow_right (by decide) (show a - 8 ≤ 2 by omega)).trans_lt (by decide)
  · dsimp only [expSub]
    have := testSlot_lt ⟨((a - 11) / 3) % 3, Nat.mod_lt _ (by decide)⟩
      ⟨(a - 11) % 3, Nat.mod_lt _ (by decide)⟩
    split_ifs <;> omega
  · decide
  · decide

private theorem readTab24 (k : ℕ) : readBitsAt 5 (k * 24) 24 24 testTabMem = testTabMem (5 + k) :=
  readBitsAt_aligned (by decide) le_rfl (testTabMem_lt (5 + k))

private theorem testTabMem_rep : MinimapTablesRep testMmEnv (2 * 7) testScheme testTabMem where
  nLeaf_pos := by decide
  nLeaf_le_uLeaf := by decide
  chooseUn_eq := by decide
  spillRadix_eq := by decide
  spillRadix_pos := by decide
  hdrUniv_le_pow := by decide
  hdrBits_le_w := by decide
  subEntryBits_le_w := by decide
  subTabOff_eq := by decide
  powK_eq r hr := by
    dsimp only [testMmEnv] at hr ⊢
    rw [show 72 + r * 24 = (3 + r) * 24 by omega, readTab24]
    dsimp only [testTabMem]
    rw [ite_eq_left (by omega), show 5 + (3 + r) - 8 = r by omega]
  subTab_eq subIdx u := by
    dsimp only [testMmEnv] at subIdx u ⊢
    have hsub_lt : subIdx.val < 3 := subIdx.isLt
    let i : Fin 3 := ⟨subIdx.val, hsub_lt⟩
    have hS_eq := subsetEquiv_three_two_symm subIdx
    rw [show 144 + (subIdx.val * 3 + u.val) * 24 = (6 + (i.val * 3 + u.val)) * 24 by
        dsimp only [i]
        omega,
      readTab24]
    dsimp only [testTabMem, expSub]
    rw [ite_eq_right (by omega), ite_eq_left (by
        have := u.isLt
        omega),
      show (⟨((5 + (6 + (i.val * 3 + u.val)) - 11) / 3) % 3, _⟩ : Fin 3) = i from
        Fin.ext (by
          dsimp only [i]
          have := u.isLt
          omega),
      show (⟨(5 + (6 + (i.val * 3 + u.val)) - 11) % 3, _⟩ : Fin 3) = u from
        Fin.ext (by
          dsimp only
          have := u.isLt
          omega)]
    by_cases hu : u ∈ ((Cslib.BitString.subsetEquiv 3 2).symm subIdx).val
    · rw [dite_eq_left hu, ite_eq_left (hS_eq ▸ hu), pair_orderIso_symm _ hS_eq hu,
        testSlot_eq _ hS_eq hu]
    · rw [dite_eq_right hu, ite_eq_right (hS_eq ▸ hu)]

private def testDict0 : Dictionary.State 3 :=
  fun u => if u = 0 then some 13 else if u = 1 then some 5 else none

private theorem testDict0_dom : Dictionary.dom testDict0 = subSetOf 2 := by
  ext u
  simp only [Dictionary.dom, testDict0, subSetOf, pairOf, Finset.mem_insert, Finset.mem_singleton]
  fin_cases u <;> decide

private theorem testDict0_vb : Dictionary.ValuesBounded (2 * 7) testDict0 :=
  fun u _ hu => by fin_cases u <;> simp [testDict0] at hu <;> omega

private theorem testDict0_card : (Dictionary.dom testDict0).card = 2 := by
  rw [testDict0_dom]
  decide

private noncomputable def testEnc0 : Minimap.FixedEncoded 3 2 (2 * 7) :=
  Minimap.encode le_rfl testScheme testDict0 testDict0_vb testDict0_card

private noncomputable def testMem0 : ℕ → ℕ :=
  writeBitsAt 5 24 24 24 (writeLeafSlot 5 50 2 24
    (writeLeafSlot 5 48 2 24 testTabMem (testEnc0.slots 0).val 0) (testEnc0.slots 1).val 0)
    testEnc0.header.val

private noncomputable def testState0 : Memory.State := ⟨testMem0, 25⟩

private theorem testState0_wf : Memory.WellFormed 24 testState0 := by
  refine ⟨by decide, fun addr => ?_⟩
  dsimp only [testState0, testMem0, Fits]
  exact writeBitsAt_lt_two_pow le_rfl
    (writeLeafSlot_lt_two_pow (by decide)
      (writeLeafSlot_lt_two_pow (by decide) testTabMem_lt)) _ addr

private theorem testState0_tabRep : MinimapTablesRep testMmEnv (2 * 7) testScheme testMem0 :=
  testTabMem_rep.congr fun _ _ h1 _ => by
    dsimp only [testMem0] at h1 ⊢
    rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by omega)),
      readBitsAt_writeLeafSlot_of_disjoint (by decide) (Or.inl (by omega)),
      readBitsAt_writeLeafSlot_of_disjoint (by decide) (Or.inl (by omega))]

private theorem testMem0_sentinel : testMem0 24 = 42 := by
  dsimp only [testMem0]
  rw [writeBitsAt_outside (totalBits := 360) (by decide) (by decide) _ _ (by decide)]
  dsimp only [writeLeafSlot]
  rw [ite_eq_right (by decide), ite_eq_left (by decide),
    writeBitsAt_outside (totalBits := 360) (by decide) (by decide) _ _ (by decide),
    ite_eq_right (by decide), ite_eq_left (by decide),
    writeBitsAt_outside (totalBits := 360) (by decide) (by decide) _ _ (by decide)]
  dsimp only [testTabMem]
  decide

private theorem testState0_leafRep :
    LeafMinimapRep testMmEnv 2 (2 * 7) testScheme ⟨24, 48⟩ testEnc0 testMem0 where
  wf := Minimap.wellFormed_encode le_rfl testScheme testDict0 testDict0_vb testDict0_card
  hdr_eq := readBitsAt_writeBitsAt_self 5 24 24 24 _ (testEnc0.header.isLt.trans_le (by decide))
  slots_eq b := by
    dsimp only [testMem0, readLeafSlotVal] at b ⊢
    rw [readLeafSlot_writeBitsAt_of_disjoint (by decide) (Or.inl (by
      have := b.isLt
      omega))]
    fin_cases b
    · rw [show (48 : ℕ) + 0 * 2 = 48 by decide,
        readLeafSlot_writeLeafSlot_of_disjoint (by decide) (Or.inr (by decide)),
        readLeafSlot_writeLeafSlot_self (by decide) (testEnc0.slots 0).isLt (by decide)]
      simp
    · rw [show (48 : ℕ) + 1 * 2 = 50 by decide,
        readLeafSlot_writeLeafSlot_self (by decide) (testEnc0.slots 1).isLt (by decide)]
      simp

private theorem testCtxValid :
    LeafCtxValid 24 360 2 7 testMmCtx testScheme testEnc0 testState0 :=
  ⟨rfl, rfl, by decide, rfl, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, testState0_tabRep, testState0_leafRep⟩

private theorem testEnc0_queryFin_val (u : Fin 3) (v : ℕ) (hv : v < 2 * 7)
    (h : testDict0 u = some v) : Minimap.queryFin testScheme testEnc0 u = some ⟨v, hv⟩ := by
  have hq : Minimap.query testScheme testEnc0 u = some v :=
    (Minimap.query_encode le_rfl testScheme testDict0 testDict0_vb testDict0_card u).trans h
  rcases hm : Minimap.queryFin testScheme testEnc0 u with _ | val
  · simp [Minimap.query, hm] at hq
  · simp only [Minimap.query, hm, Option.map_some, Option.some.injEq] at hq
    exact congrArg some (Fin.ext hq)

private theorem testEnc0_dec_eq :
    ((Minimap.headerEquiv 3 2 (Spillover.spillUniv (2 * 7) 2)).symm testEnc0.header).1.val =
      subSetOf 2 := by
  rw [← Minimap.activeSet_eq_headerEquiv_symm, testEnc0, Minimap.activeSet_encode]
  exact testDict0_dom

private theorem testEnc0_header_ge : 32 ≤ testEnc0.header.val := by
  have hval := Minimap.val_eq_headerEquiv_symm testEnc0.header
  dsimp only at hval
  have hsub : ((Minimap.headerEquiv 3 2 (Spillover.spillUniv (2 * 7) 2)).symm testEnc0.header).1 =
      ⟨subSetOf 2, subSetOf_card 2⟩ := Subtype.ext testEnc0_dec_eq
  rw [hsub, subsetEquiv_subSetOf 2] at hval
  calc
    32 = Spillover.spillUniv (2 * 7) 2 ^ 2 * 2 := by decide
    _ ≤ _ + Spillover.spillUniv (2 * 7) 2 ^ 2 * 2 := Nat.le_add_left _ _
    _ = testEnc0.header.val := hval.symm

private theorem mem24_of_eq {r : ℕ} {f : Fin r} {y : Data r}
    (h : memoryState f y = testState0) : y.mem 24 = 42 :=
  (congrArg (fun st => st.mem 24) h).trans testMem0_sentinel

/-- Shared-code native `ExecWithin 24` (`¬ReadsWidth`) for `minimapLookupHeaderGenProg` at
`U' = 3, n' = 2, Q = 2, V = 7`: ONE compiled `c : Code .exact r` runs BOTH active key `0`
(`rInit = 0`, returning `found = 1, rank = 0, spill = 3, slot < 2`, `memoryState` & sentinel
`y.mem 24 = 42` preserved, `y ≠ x`) and absent key `2` (`rInit = 1`, returning `(0, 0, 0, 0)`,
`memoryState` & sentinel `y.mem 24 = 42` preserved, `y ≠ x`). -/
theorem test_native_minimap_lookup_shared_code :
    ∃ (ctx : MinimapLeafCtx) (s₀ : Memory.State) (hdr r C : ℕ) (frontier : Fin r)
      (src : Fin 12 → Fin r) (res : Fin 4 → Fin r) (c : Code .exact r),
      ctx.env.uLeaf = 3 ∧ ctx.env.nLeaf = 2 ∧ ¬c.ReadsWidth ∧
      (∃ x y : Data r, x.regs ∘ src = WordEncoding.encode (ctx.env, (hdr, 0)) ∧
        memoryState frontier x = s₀ ∧
        ExecWithin 24 c x y
          (C * (memoryCost (minimapLookupHeaderGenProg (ctx.env, (hdr, 0))) s₀ + 1)) ∧
        memoryState frontier y = s₀ ∧ y.mem 24 = 42 ∧ y.regs (res 0) = 1 ∧ y.regs (res 1) = 0 ∧
        y.regs (res 2) = 3 ∧ y.regs (res 3) < 2 ∧ y ≠ x) ∧
      (∃ x y : Data r, x.regs ∘ src = WordEncoding.encode (ctx.env, (hdr, 2)) ∧
        memoryState frontier x = s₀ ∧
        ExecWithin 24 c x y
          (C * (memoryCost (minimapLookupHeaderGenProg (ctx.env, (hdr, 2))) s₀ + 1)) ∧
        memoryState frontier y = s₀ ∧ y.mem 24 = 42 ∧ y.regs (res 0) = 0 ∧ y.regs (res 1) = 0 ∧
        y.regs (res 2) = 0 ∧ y.regs (res 3) = 0 ∧ y ≠ x) := by
  have hpre (u : ℕ) (hu : u < 3) :
      MinimapLookupHeaderPre 24 (testMmEnv, (testEnc0.header.val, u)) testState0 :=
    ⟨360, rfl, by decide, by decide, by decide, by decide, by decide, hu,
      (by
        have h := testState0_tabRep.powK_eq 2 le_rfl
        dsimp only [testState0] at h ⊢
        rw [h]
        exact testEnc0.header.isLt),
      (fun r hr => by
        have h := testState0_tabRep.powK_eq r hr
        dsimp only [testState0] at h ⊢
        rw [h]
        exact Nat.pow_pos (by decide)),
      by decide, by decide, by decide, by decide⟩
  have hfit (u : ℕ) (hu : u < 3) :
      ∀ i, Fits 24 (WordEncoding.encode (testMmEnv, (testEnc0.header.val, u)) i) :=
    fits_appendWords encMinimapEnv
      (appendWords (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ)))
      (fun j => by fin_cases j <;> decide)
      (fits_appendWords (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
        (fun _ => testEnc0.header.isLt.trans (by decide : 3 * 4 ^ 2 < 2 ^ 24))
        (fun _ => hu.trans (by decide : 3 < 2 ^ 24)))
  obtain ⟨r, C, frontier, src, res, c, hnw, hrun⟩ :=
    runNativeSharedWith realizes_minimapLookupHeaderGen
  refine ⟨testMmCtx, testState0, testEnc0.header.val, r, C, frontier, src, res, c, rfl, rfl, hnw,
    ?_, ?_⟩
  · have hft := minimapLookupHeader_framedTriple (w := 24) (totalBits := 360) (s := testState0)
      rfl (by decide) (by decide) testState0_tabRep testEnc0.header ⟨0, by decide⟩
    obtain ⟨x, y, hinit, hsrc, hms, hex, hm, hout⟩ := hrun 24 0 _ testState0 (by decide)
      (hfit 0 (by decide)) testState0_wf (hpre 0 (by decide)) hft.validHistory
    have hpost := hft.post
    have hmy := hm.trans hpost.1
    have hq0 := testEnc0_queryFin_val ⟨0, by decide⟩ 13 (by decide) rfl
    rcases hopt : Minimap.lookupHeader testScheme testEnc0.header ⟨0, by decide⟩ with _ | ⟨kU, bU⟩
    · dsimp only [Minimap.queryFin] at hq0
      rw [hopt] at hq0
      cases hq0
    · rw [hopt] at hpost
      obtain ⟨hu_dec, hres⟩ := hpost.2
      have h0 : y.regs (res 0) = 1 := by
        rw [hout 0, hres]
        rfl
      have hrk := (pair_orderIso_symm
        ((Minimap.headerEquiv 3 2 (Spillover.spillUniv (2 * 7) 2)).symm testEnc0.header).1.property
        testEnc0_dec_eq hu_dec).trans
        (by decide : (if (⟨0, by decide⟩ : Fin 3) = (pairOf 2).1 then 0 else 1) = 0)
      have hkU : kU.val = 3 := by
        dsimp only [Minimap.queryFin] at hq0
        rw [hopt] at hq0
        dsimp only [Option.bind, Spillover.decode?] at hq0
        split_ifs at hq0
        have : kU.val * 4 + (testEnc0.slots bU).val = 13 := congrArg Fin.val (Option.some.inj hq0)
        have hmb : 2 ^ Spillover.memBits (2 * 7) 2 = 4 := by decide
        have := (testEnc0.slots bU).isLt
        omega
      have hne : y ≠ x := ne_of_reg_fresh hinit h0 (by decide) (by decide)
        (ne_appendWords (fun j => by fin_cases j <;> decide)
          (ne_appendWords (fun _ => by
              change testEnc0.header.val ≠ 1
              have := testEnc0_header_ge
              omega)
            (fun i => by
              fin_cases i
              decide)))
      exact ⟨x, y, hsrc, hms, hex, hmy, mem24_of_eq hmy, h0,
        by
          rw [hout 1, hres]
          exact hrk,
        by
          rw [hout 2, hres]
          exact hkU,
        by
          rw [hout 3, hres]
          exact bU.isLt,
        hne⟩
  · have hft := minimapLookupHeader_framedTriple (w := 24) (totalBits := 360) (s := testState0)
      rfl (by decide) (by decide) testState0_tabRep testEnc0.header ⟨2, by decide⟩
    obtain ⟨x, y, hinit, hsrc, hms, hex, hm, hout⟩ := hrun 24 1 _ testState0 (by decide)
      (hfit 2 (by decide)) testState0_wf (hpre 2 (by decide)) hft.validHistory
    have hpost := hft.post
    have hmy := hm.trans hpost.1
    rcases hopt : Minimap.lookupHeader testScheme testEnc0.header ⟨2, by decide⟩ with _ | ⟨_, _⟩
    · rw [hopt] at hpost
      have h0 : y.regs (res 0) = 0 := by
        rw [hout 0, hpost.2]
        rfl
      have hne : y ≠ x := ne_of_reg_fresh hinit h0 (by decide) (by decide)
        (ne_appendWords (fun j => by fin_cases j <;> decide)
          (ne_appendWords (fun _ => by
              change testEnc0.header.val ≠ 0
              have := testEnc0_header_ge
              omega)
            (fun i => by
              fin_cases i
              decide)))
      exact ⟨x, y, hsrc, hms, hex, hmy, mem24_of_eq hmy, h0,
        by
          rw [hout 1, hpost.2]
          rfl,
        by
          rw [hout 2, hpost.2]
          rfl,
        by
          rw [hout 3, hpost.2]
          rfl,
        hne⟩
    · rw [hopt] at hpost
      have hmem : (2 : Fin 3) ∈ subSetOf 2 := testEnc0_dec_eq ▸ hpost.2.1
      exact absurd hmem (by decide)

/-- Shared-code native `ExecWithin 24` (`¬ReadsWidth`) for `minimapQueryGenProg` at
`U' = 3, n' = 2, Q = 2, V = 7`: ONE compiled `c : Code .exact r` runs BOTH active key `0`
(`rInit = 0`, recovering `found = 1, quot = 1, val = 6` for `13 = 1 * 7 + 6`, `memoryState` &
sentinel `y.mem 24 = 42` preserved, `y ≠ x`) and absent key `2` (`rInit = 1`, returning
`(0, 0, 0)`, `memoryState` & sentinel `y.mem 24 = 42` preserved, `y ≠ x`). -/
theorem test_native_minimap_query_shared_code :
    ∃ (ctx : MinimapLeafCtx) (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r)
      (src : Fin 18 → Fin r) (res : Fin 3 → Fin r) (c : Code .exact r),
      ctx.env.uLeaf = 3 ∧ ctx.env.nLeaf = 2 ∧ ¬c.ReadsWidth ∧
      (∃ x y : Data r, x.regs ∘ src = WordEncoding.encode (ctx, 0) ∧
        memoryState frontier x = s₀ ∧
        ExecWithin 24 c x y (C * (memoryCost (minimapQueryGenProg (ctx, 0)) s₀ + 1)) ∧
        memoryState frontier y = s₀ ∧ y.mem 24 = 42 ∧
        y.regs (res 0) = 1 ∧ y.regs (res 1) = 1 ∧ y.regs (res 2) = 6 ∧ y ≠ x) ∧
      (∃ x y : Data r, x.regs ∘ src = WordEncoding.encode (ctx, 2) ∧
        memoryState frontier x = s₀ ∧
        ExecWithin 24 c x y (C * (memoryCost (minimapQueryGenProg (ctx, 2)) s₀ + 1)) ∧
        memoryState frontier y = s₀ ∧ y.mem 24 = 42 ∧
        y.regs (res 0) = 0 ∧ y.regs (res 1) = 0 ∧ y.regs (res 2) = 0 ∧ y ≠ x) := by
  have hpre (u : ℕ) (hu : u < 3) : MinimapQueryPre 24 (testMmCtx, u) testState0 :=
    ⟨360, 2, testScheme, testEnc0, testCtxValid, rfl, rfl, hu, by decide⟩
  obtain ⟨r, C, frontier, src, res, c, hnw, hrun⟩ := runNativeSharedWith realizes_minimapQueryGen
  refine ⟨testMmCtx, testState0, r, C, frontier, src, res, c, rfl, rfl, hnw, ?_, ?_⟩
  · have hft := minimapQuery_framedTriple testCtxValid rfl rfl ⟨0, by decide⟩
    obtain ⟨x, y, hinit, hsrc, hms, hex, hm, hout⟩ := hrun 24 0 (testMmCtx, 0) testState0
      (by decide) (fun i => by fin_cases i <;> decide) testState0_wf (hpre 0 (by decide))
      hft.validHistory
    have hmy := hm.trans hft.post.1
    have hpost := hft.post.2
    rw [testEnc0_queryFin_val ⟨0, by decide⟩ 13 (by decide) rfl, Option.map_some,
      show finProdFinEquiv.symm (⟨13, by decide⟩ : Fin (2 * 7)) = (⟨1, by decide⟩, ⟨6, by decide⟩)
        by
          apply finProdFinEquiv.injective
          rw [Equiv.apply_symm_apply]
          decide] at hpost
    have h2 : y.regs (res 2) = 6 := by
      rw [hout 2, hpost]
      rfl
    exact ⟨x, y, hsrc, hms, hex, hmy, mem24_of_eq hmy,
      by
        rw [hout 0, hpost]
        rfl,
      by
        rw [hout 1, hpost]
        rfl,
      h2, ne_of_reg_fresh hinit h2 (by decide) (by decide) (fun j => by fin_cases j <;> decide)⟩
  · have hft := minimapQuery_framedTriple testCtxValid rfl rfl ⟨2, by decide⟩
    obtain ⟨x, y, hinit, hsrc, hms, hex, hm, hout⟩ := hrun 24 1 (testMmCtx, 2) testState0
      (by decide) (fun i => by fin_cases i <;> decide) testState0_wf (hpre 2 (by decide))
      hft.validHistory
    have hmy := hm.trans hft.post.1
    have hpost := hft.post.2
    have hq2 : Minimap.queryFin testScheme testEnc0 ⟨2, by decide⟩ = none := by
      have h : Minimap.query testScheme testEnc0 ⟨2, by decide⟩ = none :=
        Minimap.query_encode le_rfl testScheme testDict0 testDict0_vb testDict0_card ⟨2, by decide⟩
      cases hm0 : Minimap.queryFin testScheme testEnc0 ⟨2, by decide⟩ with
      | none => rfl
      | some v =>
        dsimp only [Minimap.query] at h
        rw [hm0] at h
        cases h
    rw [hq2] at hpost
    have h0 : y.regs (res 0) = 0 := by
      rw [hout 0, hpost]
      rfl
    exact ⟨x, y, hsrc, hms, hex, hmy, mem24_of_eq hmy, h0,
      by
        rw [hout 1, hpost]
        rfl,
      by
        rw [hout 2, hpost]
        rfl,
      ne_of_reg_fresh hinit h0 (by decide) (by decide) (fun j => by fin_cases j <;> decide)⟩

/-- Shared-code native `ExecWithin 24` (`¬ReadsWidth`) for `minimapOverwriteGenProg` at
`U' = 3, n' = 2, Q = 2, V = 7`: ONE compiled `c : Code .exact r` runs BOTH active key `0`
(`13 → 6`, preserving sibling key `1 → 5`, `LeafMinimapRep`, `MinimapTablesRep`, sentinel
`y.mem 24 = 42`, and `y ≠ x`) and absent key `2` (preserving `memoryState` & `y.mem 24 = 42`). -/
theorem test_native_minimap_overwrite_shared_code :
    ∃ (ctx : MinimapLeafCtx) (s₀ : Memory.State)
      (scheme : DynamicMatching.Scheme ctx.env.uLeaf ctx.env.nLeaf)
      (enc' : Minimap.FixedEncoded ctx.env.uLeaf ctx.env.nLeaf (2 * 7))
      (r C : ℕ) (frontier : Fin r) (src : Fin 20 → Fin r) (c : Code .exact r),
      ctx.env.uLeaf = 3 ∧ ctx.env.nLeaf = 2 ∧ ¬c.ReadsWidth ∧
      (∃ x y : Data r, x.regs ∘ src = WordEncoding.encode (ctx, LeafEntry.mk 0 0 6) ∧
        memoryState frontier x = s₀ ∧
        ExecWithin 24 c x y
          (C * (memoryCost (minimapOverwriteGenProg (ctx, ⟨0, 0, 6⟩)) s₀ + 1)) ∧
        LeafMinimapRep ctx.env 2 (2 * 7) scheme ctx.loc enc' y.mem ∧
        MinimapTablesRep ctx.env (2 * 7) scheme y.mem ∧
        (∃ u0 u1 : Fin ctx.env.uLeaf, u0.val = 0 ∧ u1.val = 1 ∧
          Minimap.query scheme enc' u0 = some 6 ∧ Minimap.query scheme enc' u1 = some 5) ∧
        y.mem 24 = 42 ∧ y ≠ x) ∧
      (∃ x y : Data r, x.regs ∘ src = WordEncoding.encode (ctx, LeafEntry.mk 2 0 6) ∧
        memoryState frontier x = s₀ ∧
        ExecWithin 24 c x y
          (C * (memoryCost (minimapOverwriteGenProg (ctx, ⟨2, 0, 6⟩)) s₀ + 1)) ∧
        memoryState frontier y = s₀ ∧ y.mem 24 = 42) := by
  have hact0 : Minimap.activeSet testEnc0 = subSetOf 2 := by
    rw [testEnc0, Minimap.activeSet_encode]
    exact testDict0_dom
  have h0_mem : (0 : Fin 3) ∈ Minimap.activeSet testEnc0 := by
    rw [hact0]
    decide
  have h2_notMem : (2 : Fin 3) ∉ Minimap.activeSet testEnc0 := by
    rw [hact0]
    decide
  let enc' := Minimap.overwrite le_rfl testScheme testEnc0 0 6 (by decide)
  have hpre (k : ℕ) (hk : k < 3) : MinimapOverwritePre 24 (testMmCtx, ⟨k, 0, 6⟩) testState0 :=
    ⟨360, 2, testScheme, testEnc0, testCtxValid,
      by
        dsimp only
        decide,
      by
        dsimp only
        decide,
      hk, by decide⟩
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ :=
    runNativeSharedWith realizes_minimapOverwriteGen
  refine ⟨testMmCtx, testState0, testScheme, enc', r, C, frontier, src, c, rfl, rfl, hnw, ?_, ?_⟩
  · have hft := minimapOverwrite_framedTriple testCtxValid (Or.inl (by decide)) testState0_wf
      ⟨0, by decide⟩ h0_mem ⟨0, by decide⟩ ⟨6, by decide⟩
    obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun 24 0 (testMmCtx, ⟨0, 0, 6⟩) testState0
      (by decide) (fun i => by fin_cases i <;> decide) testState0_wf (hpre 0 (by decide))
      hft.validHistory
    obtain ⟨_, hleaf', hbits'⟩ := hft.post
    have hmeq : y.mem = ((Memory.spec 24).clientState testState0
        (minimapOverwriteGenProg (testMmCtx, ⟨0, 0, 6⟩))).mem := congrArg Memory.State.mem hm
    have htab' : MinimapTablesRep testMmEnv (2 * 7) testScheme y.mem :=
      testState0_tabRep.congr fun off wd h1 _ => by
        rw [hmeq]
        exact hbits' off wd
          (Or.inr (by
            dsimp only [testMmCtx, testMmEnv] at h1 ⊢
            omega))
          (Or.inr (by
            dsimp only [testMmCtx, testMmEnv] at h1 ⊢
            omega))
    have hq0 : Minimap.query testScheme enc' 0 = some 6 := by
      dsimp only [enc']
      rw [Minimap.query_overwrite le_rfl testScheme testEnc0 0 6 (by decide) h0_mem]
      simp
    have hq1 : Minimap.query testScheme enc' 1 = some 5 :=
      (Minimap.query_overwrite_of_ne le_rfl testScheme testEnc0 0 6 (by decide) (by decide)).trans
        (Minimap.query_encode le_rfl testScheme testDict0 testDict0_vb testDict0_card 1)
    refine ⟨x, y, hsrc, hms, hex, hmeq.symm ▸ hleaf', htab', ⟨0, 1, rfl, rfl, hq0, hq1⟩,
      (congrArg (fun m => m 24) hmeq).trans
        ((hft.modifies.2 24 (by decide) (by decide)).trans testMem0_sentinel),
      fun heq => ?_⟩
    have hly := hmeq.symm ▸ hleaf'
    have hxm : x.mem = testMem0 := congrArg Memory.State.mem hms
    rw [heq, hxm] at hly
    have hsame : testEnc0 = enc' := by
      have hh : testEnc0.header = enc'.header :=
        Fin.ext (testState0_leafRep.hdr_eq.symm.trans hly.hdr_eq)
      have hs : testEnc0.slots = enc'.slots := funext fun b =>
        Fin.ext ((testState0_leafRep.slots_eq b).symm.trans (hly.slots_eq b))
      exact (show ∀ a b : Minimap.FixedEncoded 3 2 (2 * 7),
        a.header = b.header → a.slots = b.slots → a = b from fun ⟨_, _⟩ ⟨_, _⟩ h1 h2 => by
          dsimp only at h1 h2
          rw [h1, h2]) testEnc0 enc' hh hs
    have hq_old : Minimap.query testScheme testEnc0 0 = some 13 :=
      Minimap.query_encode le_rfl testScheme testDict0 testDict0_vb testDict0_card 0
    rw [← hsame, hq_old] at hq0
    exact absurd hq0 (by decide)
  · have hft := minimapOverwrite_framedTriple_of_notMem (w := 24) (totalBits := 360) (X := 2 * 7)
      (ctx := testMmCtx) (s := testState0) rfl (by decide) (by decide) (by decide)
      testState0_tabRep testEnc0.header testState0_leafRep.hdr_eq ⟨2, by decide⟩
      (Minimap.activeSet_eq_headerEquiv_symm testEnc0 ▸ h2_notMem) 0 6
    obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun 24 0 (testMmCtx, ⟨2, 0, 6⟩) testState0
      (by decide) (fun i => by fin_cases i <;> decide) testState0_wf (hpre 2 (by decide))
      hft.validHistory
    have hmy := hm.trans hft.post
    exact ⟨x, y, hsrc, hms, hex, hmy, mem24_of_eq hmy⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantLeafMinimap

end
