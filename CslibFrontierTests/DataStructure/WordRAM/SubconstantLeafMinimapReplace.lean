/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-!
# Native Word-RAM Tests for `LeafMinimapReplace`

Verifies stub-rejecting native Word-RAM execution (`¬ReadsWidth`) for `LeafMinimapReplace` toward
`#5349` ([LiLiangYuZhou2024]; [Patrascu2008]) via plain `public import` only:
* `test_native_minimap_replace_shared_code`: hoists ONE compiled `c : Code .exact r`
  (`¬c.ReadsWidth`) for `minimapReplaceGenProg` and ONE compiled `cQ` for `minimapQueryGenProg`
  at `U' = 3, n' = 2, Q = 2, V = 7, w = 24`, verifying active replacement `1 → 2 ↦ (1, 4)` with
  post-replace native queries (`2 ↦ (1, 1, 4)`, `1 ↦ (0, 0, 0)`, `0 ↦ (1, 1, 6)`), zero-relocation
  boundary `0 → 0 ↦ (0, 6)`, absent-key `2` no-op, `y.mem ≠ x.mem`, `y ≠ x`, and sentinel
  `y.mem 120 = 42` preservation.
* `test_native_minimap_relocLoop_two_word_slot`: boundary `memBits = 2 * w = 32` native 3-op
  2-cycle slot swap (`op ∈ {0, 1, 2}`) on `minimapRelocLoopProg` at `w = 16`, verifying pinned
  pre- and post-swap 32-bit slots, `y.mem ≠ x.mem`, `y ≠ x`, and external sentinel `y.mem 20 = 42`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantLeafMinimapReplace

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

private theorem mem_ne_of_enc_ne {e : MinimapEnv} {mSp X : ℕ}
    {scheme : DynamicMatching.Scheme e.uLeaf e.nLeaf} {loc : LeafLoc}
    {enc₁ enc₂ : Minimap.FixedEncoded e.uLeaf e.nLeaf X} {mem₁ mem₂ : ℕ → ℕ}
    (h1 : LeafMinimapRep e mSp X scheme loc enc₁ mem₁)
    (h2 : LeafMinimapRep e mSp X scheme loc enc₂ mem₂)
    (hne : enc₁ ≠ enc₂) : mem₂ ≠ mem₁ := fun heq => hne <| by
  rw [heq] at h2
  have hh : enc₁.header = enc₂.header := Fin.ext (h1.hdr_eq.symm.trans h2.hdr_eq)
  have hs : enc₁.slots = enc₂.slots :=
    funext fun b => Fin.ext ((h1.slots_eq b).symm.trans (h2.slots_eq b))
  exact (show ∀ a b : Minimap.FixedEncoded e.uLeaf e.nLeaf X,
    a.header = b.header → a.slots = b.slots → a = b from fun ⟨_, _⟩ ⟨_, _⟩ ha hb => by
      dsimp only at ha hb
      rw [ha, hb]) enc₁ enc₂ hh hs

private def writeFieldArr (base startBit width w : ℕ) (f : ℕ → ℕ) : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, mem => mem
  | k + 1, mem =>
    writeBitsAt base (startBit + k * width) width w (writeFieldArr base startBit width w f k mem)
      (f k)

private theorem readBitsAt_writeFieldArr_self {base startBit width w n i : ℕ} {f mem : ℕ → ℕ}
    (hw : 0 < w) (hf : ∀ j < n, f j < 2 ^ width) (hi : i < n) :
    readBitsAt base (startBit + i * width) width w (writeFieldArr base startBit width w f n mem) =
      f i := by
  induction n with
  | zero => omega
  | succ k ih =>
    dsimp only [writeFieldArr]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · have := Nat.succ_mul i width ▸ Nat.mul_le_mul_right width hlt
      rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega))]
      exact ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) hlt
    · exact readBitsAt_writeBitsAt_self base _ width w _ (hf i hi)

private theorem readBitsAt_writeFieldArr_of_disjoint {base startBit width w n off k : ℕ}
    {f mem : ℕ → ℕ} (hw : 0 < w) (hd : off + k ≤ startBit ∨ startBit + n * width ≤ off) :
    readBitsAt base off k w (writeFieldArr base startBit width w f n mem) =
      readBitsAt base off k w mem := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [writeFieldArr]
    rw [Nat.succ_mul] at hd
    rw [readBitsAt_writeBitsAt_of_disjoint hw (by omega)]
    exact ih (by omega)

private theorem writeFieldArr_lt_two_pow {base startBit width w n : ℕ} {f mem : ℕ → ℕ}
    (hkw : width ≤ w) (hmem : ∀ a, mem a < 2 ^ w) (a : ℕ) :
    writeFieldArr base startBit width w f n mem a < 2 ^ w := by
  induction n generalizing a with
  | zero => exact hmem a
  | succ m ih => exact writeBitsAt_lt_two_pow hkw ih (f m) a

private theorem writeFieldArr_outside {base startBit width w n totalBits a : ℕ} {f mem : ℕ → ℕ}
    (hw : 0 < w) (hw0 : 0 < width) (hbd : startBit + n * width ≤ totalBits)
    (ha : ¬(base ≤ a ∧ a < base + packedWords totalBits 1 w)) :
    writeFieldArr base startBit width w f n mem a = mem a := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [writeFieldArr]
    rw [Nat.succ_mul] at hbd
    rw [writeBitsAt_outside hw (by omega : startBit + m * width < totalBits) _ _ ha]
    exact ih (by omega)

private theorem readBitsAt_aligned {base k width w : ℕ} (hw : 0 < w) (hkw : width ≤ w)
    {mem : ℕ → ℕ} (hlt : mem (base + k) < 2 ^ width) :
    readBitsAt base (k * w) width w mem = mem (base + k) := by
  dsimp only [readBitsAt, readBitSlice]
  rw [Nat.mul_div_cancel _ hw, Nat.mul_mod_left, Nat.sub_zero, min_eq_left hkw, Nat.sub_self,
    pow_zero, Nat.sub_self, Nat.and_zero, Nat.zero_shiftLeft, Nat.xor_zero,
    Nat.shiftRight_zero, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

private abbrev testMmEnv : MinimapEnv :=
  { w := 24, streamBase := 5, uLeaf := 3, nLeaf := 2, spillRadix := 4, hdrBits := 24,
    subEntryBits := 24, mmTabBitOff := 72, subTabOff := 144 }

private abbrev testMmCtx : MinimapLeafCtx :=
  ⟨testMmEnv, ⟨24, 7, barrettMuLo 24 7, barrettMuHi 24 7, 2⟩, ⟨24, 48⟩⟩

private abbrev testRepLayout : MinimapReplaceLayout := ⟨24, 8, 360, 792, 1224⟩
private abbrev testRepCtx : MinimapReplaceCtx := ⟨testMmCtx, testRepLayout⟩
private def testScheme : DynamicMatching.Scheme 3 2 := fun _ => Equiv.refl (Fin 5)

private def pairOf : Fin 3 → Fin 3 × Fin 3
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

private def pairIdxOf (a b : Fin 3) : Fin 3 :=
  if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 1 else 2

private def subSetOf (i : Fin 3) : Finset (Fin 3) := {(pairOf i).1, (pairOf i).2}

private theorem subSetOf_card (i : Fin 3) : (subSetOf i).card = 2 := by
  fin_cases i <;> decide

private theorem subsetEquiv_subSetOf (i : Fin 3) :
    Cslib.BitString.subsetEquiv 3 2 ⟨subSetOf i, subSetOf_card i⟩ = ⟨i.val, i.isLt⟩ := by
  fin_cases i
  all_goals
    apply Fin.ext
    rw [Cslib.BitString.val_subsetEquiv]
    decide

private theorem subsetEquiv_symm_eq (i : Fin (Nat.choose 3 2)) :
    ((Cslib.BitString.subsetEquiv 3 2).symm i).val = subSetOf ⟨i.val, i.isLt⟩ :=
  congrArg Subtype.val ((Equiv.symm_apply_eq _).mpr (subsetEquiv_subSetOf ⟨i.val, i.isLt⟩).symm)

private theorem orderEmbOfFin_subSetOf (i : Fin 3) (hc : (subSetOf i).card = 2) :
    (subSetOf i).orderEmbOfFin hc ⟨0, by decide⟩ = (pairOf i).1 ∧
    (subSetOf i).orderEmbOfFin hc ⟨1, by decide⟩ = (pairOf i).2 := by
  have hab : (pairOf i).1 < (pairOf i).2 := by fin_cases i <;> decide
  have hlt := (Finset.orderEmbOfFin (subSetOf i) hc).strictMono
    (show (⟨0, by decide⟩ : Fin 2) < ⟨1, by decide⟩ by decide)
  have hm0 := Finset.mem_insert.mp (Finset.orderEmbOfFin_mem (subSetOf i) hc ⟨0, by decide⟩)
  have hm1 := Finset.mem_insert.mp (Finset.orderEmbOfFin_mem (subSetOf i) hc ⟨1, by decide⟩)
  simp only [Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
  · exact absurd (h0 ▸ h1 ▸ hlt) (lt_irrefl _)
  · exact ⟨h0, h1⟩
  · exact absurd (hab.trans (h0 ▸ h1 ▸ hlt)) (lt_irrefl _)
  · exact absurd (h0 ▸ h1 ▸ hlt) (lt_irrefl _)

private theorem orderEmbOfFin_eq {S : Finset (Fin 3)} (hS : S.card = 2) {i : Fin 3}
    (heq : S = subSetOf i) (r : Fin 2) :
    S.orderEmbOfFin hS r = if r.val = 0 then (pairOf i).1 else (pairOf i).2 := by
  subst heq
  obtain ⟨h0, h1⟩ := orderEmbOfFin_subSetOf i hS
  rcases r with ⟨r, hr⟩
  rcases show r = 0 ∨ r = 1 by omega with rfl | rfl <;> assumption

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
    have hne : (pairOf i).2 ≠ (pairOf i).1 := by fin_cases i <;> decide
    rw [ite_eq_right hne, show (⟨(pairOf i).2, hu⟩ : subSetOf i) =
      (subSetOf i).orderIsoOfFin hS ⟨1, by decide⟩ from Subtype.ext he1.symm,
      OrderIso.symm_apply_apply]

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

private noncomputable def expTransRow (row : ℕ) : Fin 3 × ℕ × ℕ :=
  let i : Fin 3 := ⟨(row / 6) % 3, Nat.mod_lt _ (by decide)⟩
  let surv := if (row / 3) % 2 = 0 then (pairOf i).2 else (pairOf i).1
  let xNew : Fin 3 := ⟨row % 3, Nat.mod_lt _ (by decide)⟩
  let i' := pairIdxOf surv xNew
  let rNew := if xNew = (pairOf i').1 then 0 else 1
  let oldSl := testSlot i surv
  let newSl := testSlot i' surv
  let numOps := if oldSl = newSl then 0 else 1
  (i', rNew + 5 * (testSlot i' xNew + 5 * numOps),
    if numOps = 1 then 4 * (oldSl + 2 * newSl) else 0)

private theorem expSub_lt (j : ℕ) : expSub j < 2 ^ 24 := by
  dsimp only [expSub]
  have := testSlot_lt ⟨(j / 3) % 3, Nat.mod_lt _ (by decide)⟩ ⟨j % 3, Nat.mod_lt _ (by decide)⟩
  split_ifs <;> omega

private theorem expTransRow_lt (row : ℕ) :
    (expTransRow row).1.val < 3 ∧ (expTransRow row).2.1 < 2 ^ 12 ∧
      (expTransRow row).2.2 < 2 ^ 10 := by
  dsimp only [expTransRow]
  set i : Fin 3 := ⟨(row / 6) % 3, Nat.mod_lt _ (by decide)⟩
  set surv := if (row / 3) % 2 = 0 then (pairOf i).2 else (pairOf i).1
  set xNew : Fin 3 := ⟨row % 3, Nat.mod_lt _ (by decide)⟩
  have h1 := testSlot_lt (pairIdxOf surv xNew) xNew
  have h2 := testSlot_lt i surv
  have h3 := testSlot_lt (pairIdxOf surv xNew) surv
  refine ⟨(pairIdxOf surv xNew).isLt, ?_, ?_⟩ <;> split_ifs <;> omega

private noncomputable def baseTabMem (a : ℕ) : ℕ :=
  if 8 ≤ a ∧ a < 11 then 4 ^ (a - 8)
  else if 11 ≤ a ∧ a < 20 then expSub (a - 11)
  else if 20 ≤ a ∧ a < 38 then (expTransRow (a - 20)).1.val
  else if 38 ≤ a ∧ a < 56 then (expTransRow (a - 38)).2.1
  else if a = 120 then 42 else 0

private theorem baseTabMem_lt (a : ℕ) : baseTabMem a < 2 ^ 24 := by
  dsimp only [baseTabMem]
  split_ifs
  · exact (Nat.pow_le_pow_right (by decide) (show a - 8 ≤ 2 by omega)).trans_lt (by decide)
  · exact expSub_lt (a - 11)
  · exact (expTransRow_lt (a - 20)).1.trans (by decide)
  · exact (expTransRow_lt (a - 38)).2.1.trans (by decide)
  · decide
  · decide

private noncomputable def testRepTabMem : ℕ → ℕ :=
  writeFieldArr 5 1224 18 24
    (fun idx => if idx % 4 = 0 then (expTransRow (idx / 4)).2.2 else 0) 72 baseTabMem

private theorem testRepTabMem_lt (a : ℕ) : testRepTabMem a < 2 ^ 24 :=
  writeFieldArr_lt_two_pow (by decide) baseTabMem_lt a

private theorem readTab24 {k : ℕ} (hk : k < 51) :
    readBitsAt 5 (k * 24) 24 24 testRepTabMem = baseTabMem (5 + k) := by
  dsimp only [testRepTabMem]
  rw [readBitsAt_writeFieldArr_of_disjoint (by decide) (Or.inl (by omega)),
    readBitsAt_aligned (by decide) le_rfl (baseTabMem_lt (5 + k))]

private theorem testRepTabMem_lookupRep :
    MinimapTablesRep testMmEnv (2 * 7) testScheme testRepTabMem where
  nLeaf_pos := by decide
  nLeaf_le_uLeaf := by decide
  spillRadix_eq := by decide
  spillRadix_pos := by decide
  hdrUniv_le_pow := by decide
  hdrBits_le_w := by decide
  subEntryBits_le_w := by decide
  subTabOff_eq := by decide
  powK_eq r hr := by
    dsimp only [testMmEnv] at hr ⊢
    rw [show 72 + r * 24 = (3 + r) * 24 by omega, readTab24 (by omega)]
    dsimp only [baseTabMem]
    rw [ite_eq_left (by omega), show 5 + (3 + r) - 8 = r by omega]
  subTab_eq subIdx u := by
    dsimp only [testMmEnv] at subIdx u ⊢
    have hsub_lt : subIdx.val < 3 := subIdx.isLt
    let i : Fin 3 := ⟨subIdx.val, hsub_lt⟩
    have hS_eq := subsetEquiv_symm_eq subIdx
    have hu_lt := u.isLt
    have hi_lt : i.val < 3 := hsub_lt
    rw [show 144 + (subIdx.val * 3 + u.val) * 24 = (6 + (i.val * 3 + u.val)) * 24 by
        dsimp only [i]
        omega,
      readTab24 (by omega)]
    dsimp only [baseTabMem, expSub]
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show (⟨((5 + (6 + (i.val * 3 + u.val)) - 11) / 3) % 3, _⟩ : Fin 3) = i from
        Fin.ext (by
          dsimp only [i]
          omega),
      show (⟨(5 + (6 + (i.val * 3 + u.val)) - 11) % 3, _⟩ : Fin 3) = u from
        Fin.ext (by
          dsimp only [i]
          omega)]
    by_cases hu : u ∈ ((Cslib.BitString.subsetEquiv 3 2).symm subIdx).val
    · rw [dite_eq_left hu, ite_eq_left (hS_eq ▸ hu), pair_orderIso_symm _ hS_eq hu,
        testSlot_eq _ hS_eq hu]
    · rw [dite_eq_right hu, ite_eq_right (hS_eq ▸ hu)]

private theorem testRepTabMem_trans_reads {row : ℕ} (hrow : row < 18) :
    readBitsAt 5 (360 + row * 24) 24 24 testRepTabMem = (expTransRow row).1.val ∧
    readBitsAt 5 (792 + row * 24) 24 24 testRepTabMem = (expTransRow row).2.1 ∧
    readBitsAt 5 (1224 + (row * 4 + 0) * 18) 18 24 testRepTabMem = (expTransRow row).2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show 360 + row * 24 = (15 + row) * 24 by omega, readTab24 (by omega)]
    dsimp only [baseTabMem]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show 5 + (15 + row) - 20 = row by omega]
  · rw [show 792 + row * 24 = (33 + row) * 24 by omega, readTab24 (by omega)]
    dsimp only [baseTabMem]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), show 5 + (33 + row) - 38 = row by omega]
  · dsimp only [testRepTabMem]
    rw [readBitsAt_writeFieldArr_self (by decide) (fun j _ => by
      have := (expTransRow_lt (j / 4)).2.2
      split_ifs <;> omega) (by omega),
      show (row * 4 + 0) % 4 = 0 by omega, ite_eq_left rfl, show (row * 4 + 0) / 4 = row by omega]

private theorem trans_row_set_eq (subIdx : Fin 3) (rOld : Fin 2) (xNew : Fin 3)
    (hxNew : xNew ∉ ((Cslib.BitString.subsetEquiv 3 2).symm subIdx).val.erase
      (((Cslib.BitString.subsetEquiv 3 2).symm subIdx).val.orderEmbOfFin
        ((Cslib.BitString.subsetEquiv 3 2).symm subIdx).property rOld)) :
    let S := (Cslib.BitString.subsetEquiv 3 2).symm subIdx
    let surv := if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1
    S.val.erase (S.val.orderEmbOfFin S.property rOld) = {surv} ∧
    insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld)) =
      subSetOf (pairIdxOf surv xNew) := by
  intro S surv
  have hS_eq := subsetEquiv_symm_eq subIdx
  have her : S.val.erase (S.val.orderEmbOfFin S.property rOld) = {surv} := by
    rw [orderEmbOfFin_eq S.property hS_eq rOld, hS_eq]
    dsimp only [surv]
    fin_cases subIdx <;> fin_cases rOld <;> decide
  have hx_ne : xNew ≠ surv := fun h => hxNew (her ▸ h ▸ Finset.mem_singleton_self _)
  refine ⟨her, ?_⟩
  rw [her]
  dsimp only [surv]
  revert hx_ne
  fin_cases subIdx <;> fin_cases rOld <;> fin_cases xNew <;> decide

private theorem trans_row_reloc_ok (subIdx : Fin 3) (rOld : Fin 2) (xNew : Fin 3)
    (S : { T : Finset (Fin 3) // T.card = 2 })
    (hS' : (insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))).card = 2)
    (hS_eq : S.val = subSetOf subIdx)
    (hS'_eq : insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld)) =
      subSetOf (pairIdxOf (if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1) xNew))
    (her : S.val.erase (S.val.orderEmbOfFin S.property rOld) =
      {if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1})
    (row : ℕ) (hread3 : readBitsAt 5 (1224 + (row * 4 + 0) * 18) 18 24 testRepTabMem =
      if (if testSlot subIdx (if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1) =
          testSlot (pairIdxOf (if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1) xNew)
            (if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1) then 0 else 1) = 1
      then 4 * (testSlot subIdx (if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1) +
        2 * testSlot (pairIdxOf (if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1)
          xNew) (if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1)) else 0) :
    let surv := if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1
    let i' := pairIdxOf surv xNew
    let numOps := if testSlot subIdx surv = testSlot i' surv then 0 else 1
    (∀ t < numOps,
      (readBitsAt 5 (1224 + (row * 4 + t) * 18) 18 24 testRepTabMem / 4) / 2 < 2) ∧
    (∀ (slots₀ : ℕ → ℕ) (reg₀ : ℕ) (a : Fin 3)
      (ha_er : a ∈ S.val.erase (S.val.orderEmbOfFin S.property rOld)),
      (evalRelocOps 2 (fun t => readBitsAt 5 (1224 + (row * 4 + t) * 18) 18 24 testRepTabMem)
        numOps 0 (slots₀, reg₀)).1
        (DynamicMatching.matching testScheme
          (insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))) hS'.le
          ⟨a, Finset.mem_insert_of_mem ha_er⟩).val =
        slots₀ (DynamicMatching.matching testScheme S.val S.property.le
          ⟨a, Finset.mem_of_mem_erase ha_er⟩).val) := by
  intro surv i' numOps
  have h2 := testSlot_lt subIdx surv
  have h3 := testSlot_lt i' surv
  refine ⟨fun t ht => ?_, fun slots₀ reg₀ a ha_er => ?_⟩
  · by_cases heq : testSlot subIdx surv = testSlot i' surv
    · dsimp only [numOps] at ht
      rw [ite_eq_left heq] at ht
      omega
    · dsimp only [numOps] at ht
      rw [ite_eq_right heq] at ht
      obtain rfl : t = 0 := by omega
      dsimp only [surv, i'] at h2 h3 heq
      rw [hread3, ite_eq_right heq, ite_eq_left rfl]
      omega
  · obtain rfl : a = surv := Finset.mem_singleton.mp (her ▸ ha_er)
    rw [testSlot_eq _ hS'_eq (Finset.mem_insert_of_mem ha_er),
      testSlot_eq S.property.le hS_eq (Finset.mem_of_mem_erase ha_er)]
    by_cases heq : testSlot subIdx surv = testSlot i' surv
    · dsimp only [numOps]
      rw [ite_eq_left heq]
      exact congrArg slots₀ heq.symm
    · dsimp only [numOps, evalRelocOps]
      rw [ite_eq_right heq]
      dsimp only [evalRelocOps]
      dsimp only [surv, i'] at heq
      rw [hread3, ite_eq_right heq, ite_eq_left rfl]
      dsimp only [evalRelocStep]
      rw [show 4 * (testSlot subIdx surv + 2 * testSlot i' surv) % 4 = 0 by omega,
        show 4 * (testSlot subIdx surv + 2 * testSlot i' surv) / 4 % 2 = testSlot subIdx surv by
          omega,
        show 4 * (testSlot subIdx surv + 2 * testSlot i' surv) / 4 / 2 = testSlot i' surv by omega,
        ite_eq_left rfl]
      dsimp only
      rw [Function.update_self]

private theorem testRepTabMem_trans_row (subIdx : Fin 3) (rOld : Fin 2) (xNew : Fin 3)
    (hxNew : xNew ∉ ((Cslib.BitString.subsetEquiv 3 2).symm subIdx).val.erase
      (((Cslib.BitString.subsetEquiv 3 2).symm subIdx).val.orderEmbOfFin
        ((Cslib.BitString.subsetEquiv 3 2).symm subIdx).property rOld)) :
    let S := (Cslib.BitString.subsetEquiv 3 2).symm subIdx
    let row := (subIdx.val * 2 + rOld.val) * 3 + xNew.val
    let S' : Finset (Fin 3) := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
    have hS' : S'.card = 2 := by
      rw [Finset.card_insert_of_notMem hxNew,
        Finset.card_erase_of_mem (S.val.orderEmbOfFin_mem S.property rOld), S.property]
    let metaVal := readBitsAt 5 (792 + row * 24) 24 24 testRepTabMem
    readBitsAt 5 (360 + row * 24) 24 24 testRepTabMem =
      (Cslib.BitString.subsetEquiv 3 2 ⟨S', hS'⟩).val ∧
    metaVal % 5 = ((S'.orderIsoOfFin hS').symm ⟨xNew, Finset.mem_insert_self _ _⟩).val ∧
    (metaVal / 5) % 5 = (DynamicMatching.matching testScheme S' hS'.le
      ⟨xNew, Finset.mem_insert_self _ _⟩).val ∧
    metaVal / 25 ≤ 4 ∧ metaVal / 25 ≤ 8 * DynamicMatching.rounds testScheme S.val + 12 ∧
    (∀ t < metaVal / 25,
      (readBitsAt 5 (1224 + (row * 4 + t) * 18) 18 24 testRepTabMem / 4) / 2 < 2) ∧
    (∀ (slots₀ : ℕ → ℕ) (reg₀ : ℕ) (a : Fin 3)
      (ha_er : a ∈ S.val.erase (S.val.orderEmbOfFin S.property rOld)),
      (evalRelocOps 2 (fun t => readBitsAt 5 (1224 + (row * 4 + t) * 18) 18 24 testRepTabMem)
        (metaVal / 25) 0 (slots₀, reg₀)).1
        (DynamicMatching.matching testScheme S' hS'.le ⟨a, Finset.mem_insert_of_mem ha_er⟩).val =
        slots₀ (DynamicMatching.matching testScheme S.val S.property.le
          ⟨a, Finset.mem_of_mem_erase ha_er⟩).val) := by
  intro S row S' hS' metaVal
  let surv := if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1
  let i' := pairIdxOf surv xNew
  have hS_eq := subsetEquiv_symm_eq subIdx
  obtain ⟨her, hS'_eq⟩ := trans_row_set_eq subIdx rOld xNew hxNew
  have hr_lt := rOld.isLt
  have hx_lt := xNew.isLt
  have hrow_lt : row < 18 := by
    have := subIdx.isLt
    omega
  obtain ⟨hread1, hread2, hread3⟩ := testRepTabMem_trans_reads hrow_lt
  have hexp : expTransRow row =
      (i', (if xNew = (pairOf i').1 then 0 else 1) + 5 * (testSlot i' xNew + 5 *
          if testSlot subIdx surv = testSlot i' surv then 0 else 1),
        if (if testSlot subIdx surv = testSlot i' surv then 0 else 1) = 1 then
          4 * (testSlot subIdx surv + 2 * testSlot i' surv) else 0) := by
    dsimp only [expTransRow, i', surv]
    rw [show (⟨(row / 6) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = subIdx from
        Fin.ext (by
          dsimp only [row]
          omega),
      show (row / 3) % 2 = rOld.val by
        dsimp only [row]
        omega,
      show (⟨row % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = xNew from
        Fin.ext (by
          dsimp only [row]
          omega)]
  have hsub' : (Cslib.BitString.subsetEquiv 3 2 ⟨S', hS'⟩).val = i'.val := by
    rw [show (⟨S', hS'⟩ : { T : Finset (Fin 3) // T.card = 2 }) = ⟨subSetOf i', subSetOf_card i'⟩
      from Subtype.ext hS'_eq, subsetEquiv_subSetOf i']
  rw [hexp] at hread1 hread2 hread3
  dsimp only at hread1 hread2 hread3
  have h1 := testSlot_lt i' xNew
  have h2 := testSlot_lt subIdx surv
  have h3 := testSlot_lt i' surv
  have hnum : metaVal / 25 = if testSlot subIdx surv = testSlot i' surv then 0 else 1 := by
    rw [show metaVal = _ from hread2]
    split_ifs <;> omega
  obtain ⟨hrel1, hrel2⟩ := trans_row_reloc_ok subIdx rOld xNew S hS' hS_eq hS'_eq her row hread3
  dsimp only [surv, i'] at h1 h2 h3 hread2
  have hts_lt := testSlot_lt
  rw [hread1, hsub', pair_orderIso_symm _ hS'_eq (Finset.mem_insert_self xNew _),
    testSlot_eq _ hS'_eq (Finset.mem_insert_self xNew _)]
  refine ⟨rfl, ?_, ?_, ?_, ?_, fun t ht => hrel1 t (hnum ▸ ht), fun slots₀ reg₀ a ha_er => ?_⟩
  · rw [show metaVal = _ from hread2]
    split_ifs <;> omega
  · rw [show metaVal = _ from hread2]
    split_ifs
    all_goals
      have ha := hts_lt (pairIdxOf (pairOf subIdx).2 xNew) xNew
      have hb := hts_lt (pairIdxOf (pairOf subIdx).1 xNew) xNew
      omega
  · rw [show metaVal = _ from hread2]
    split_ifs
    all_goals
      have ha := hts_lt (pairIdxOf (pairOf subIdx).2 xNew) xNew
      have hb := hts_lt (pairIdxOf (pairOf subIdx).1 xNew) xNew
      omega
  · rw [show metaVal = _ from hread2]
    split_ifs
    all_goals
      have ha := hts_lt (pairIdxOf (pairOf subIdx).2 xNew) xNew
      have hb := hts_lt (pairIdxOf (pairOf subIdx).1 xNew) xNew
      omega
  · rw [hnum]
    exact hrel2 slots₀ reg₀ a ha_er

private theorem testRepTabMem_transRep :
    MinimapTransRep testMmEnv testRepLayout testScheme testRepTabMem where
  subBits_pos := by decide
  two_nLeaf_lt_slotBits := by decide
  subBits_le_w := by decide
  three_slotBits_le_w := by decide
  transSubOff_eq := by decide
  transMetaOff_eq := by decide
  relocOff_eq := by decide
  trans_eq subIdx rOld xNew hxNew := by
    simpa [testMmEnv, testRepLayout] using testRepTabMem_trans_row subIdx rOld xNew hxNew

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

private noncomputable def testRepMem0 : ℕ → ℕ :=
  writeBitsAt 5 24 24 24 (writeLeafSlot 5 50 2 24
    (writeLeafSlot 5 48 2 24 testRepTabMem (testEnc0.slots 0).val 0) (testEnc0.slots 1).val 0)
    testEnc0.header.val

private noncomputable def testRepState0 : Memory.State := ⟨testRepMem0, 121⟩

private theorem testRepState0_wf : Memory.WellFormed 24 testRepState0 := by
  refine ⟨by decide, fun a => ?_⟩
  dsimp only [testRepState0, testRepMem0, Fits]
  exact writeBitsAt_lt_two_pow le_rfl
    (writeLeafSlot_lt_two_pow (by decide) (writeLeafSlot_lt_two_pow (by decide) testRepTabMem_lt))
    _ a

private theorem testRepMem0_of_ge {off width : ℕ} (h : 72 ≤ off) :
    readBitsAt 5 off width 24 testRepMem0 = readBitsAt 5 off width 24 testRepTabMem := by
  dsimp only [testRepMem0]
  rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by omega)),
    readBitsAt_writeLeafSlot_of_disjoint (by decide) (Or.inl (by omega)),
    readBitsAt_writeLeafSlot_of_disjoint (by decide) (Or.inl (by omega))]

private theorem testRepState0_tabRep :
    MinimapTablesRep testMmEnv (2 * 7) testScheme testRepMem0 :=
  testRepTabMem_lookupRep.congr fun _ _ h _ => testRepMem0_of_ge h

private theorem testRepState0_transRep :
    MinimapTransRep testMmEnv testRepLayout testScheme testRepMem0 :=
  testRepTabMem_transRep.congr fun _ _ h _ =>
    testRepMem0_of_ge (by
      dsimp only [mmTransSubOff, mmLookupEndOff, mmSubTabOff, testMmEnv] at h
      omega)

private theorem testRepState0_sentinel : testRepState0.mem 120 = 42 := by
  dsimp only [testRepState0, testRepMem0]
  rw [writeBitsAt_outside (totalBits := 2520) (by decide) (by decide) _ _ (by decide)]
  dsimp only [writeLeafSlot]
  rw [ite_eq_right (by decide), ite_eq_left (by decide),
    writeBitsAt_outside (totalBits := 2520) (by decide) (by decide) _ _ (by decide),
    ite_eq_right (by decide), ite_eq_left (by decide),
    writeBitsAt_outside (totalBits := 2520) (by decide) (by decide) _ _ (by decide)]
  dsimp only [testRepTabMem]
  rw [writeFieldArr_outside (totalBits := 2520) (by decide) (by decide) (by decide) (by decide)]
  decide

private theorem testRepState0_leafRep :
    LeafMinimapRep testMmEnv 2 (2 * 7) testScheme ⟨24, 48⟩ testEnc0 testRepMem0 where
  wf := Minimap.wellFormed_encode le_rfl testScheme testDict0 testDict0_vb testDict0_card
  hdr_eq := readBitsAt_writeBitsAt_self 5 24 24 24 _ (testEnc0.header.isLt.trans_le (by decide))
  slots_eq b := by
    dsimp only [testRepMem0, readLeafSlotVal] at b ⊢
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

private theorem testRepCtxValid :
    LeafCtxValid 24 2520 2 7 testMmCtx testScheme testEnc0 testRepState0 :=
  ⟨rfl, rfl, by decide, rfl, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, testRepState0_tabRep, testRepState0_leafRep⟩

private theorem replace_tables_congr {mem : ℕ → ℕ}
    (hbits : ∀ off wd,
      (off + wd ≤ 24 ∨ 48 ≤ off) → (off + wd ≤ 48 ∨ 52 ≤ off) →
      readBitsAt 5 off wd 24 mem = readBitsAt 5 off wd 24 testRepMem0) :
    MinimapTablesRep testMmEnv (2 * 7) testScheme mem ∧
    MinimapTransRep testMmEnv testRepLayout testScheme mem :=
  ⟨testRepState0_tabRep.congr fun off wd h1 _ =>
    hbits off wd
      (Or.inr (by
        dsimp only [testMmEnv] at h1 ⊢
        omega))
      (Or.inr (by
        dsimp only [testMmEnv] at h1 ⊢
        omega)),
   testRepState0_transRep.congr fun off wd h1 _ =>
    hbits off wd
      (Or.inr (by
        dsimp only [mmTransSubOff, mmLookupEndOff, mmSubTabOff, testMmEnv] at h1 ⊢
        omega))
      (Or.inr (by
        dsimp only [mmTransSubOff, mmLookupEndOff, mmSubTabOff, testMmEnv] at h1 ⊢
        omega))⟩

private theorem query_check_one {rQ CQ : ℕ} {fQ : Fin rQ}
    {srcQ : Fin (WordEncoding.width (MinimapLeafCtx × ℕ)) → Fin rQ}
    {resQ : Fin (WordEncoding.width MinimapQueryResult) → Fin rQ} {cQ : Code .exact rQ}
    (hrunQ : ∀ (w rInit : ℕ) (d : MinimapLeafCtx × ℕ) (s : Memory.State), Fits w rInit →
      (∀ i, Fits w (WordEncoding.encode d i)) → Memory.WellFormed w s →
      MinimapQueryPre w d s →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (minimapQueryGenProg d)) →
      ∃ x y : Data rQ,
        x = mkTestDataWith fQ s.frontier rInit (WordEncoding.encode d) s.mem ∧
        x.regs ∘ srcQ = WordEncoding.encode d ∧ memoryState fQ x = s ∧
        ExecWithin w cQ x y (CQ * (memoryCost (minimapQueryGenProg d) s + 1)) ∧
        memoryState fQ y = (Memory.spec w).clientState s (minimapQueryGenProg d) ∧
        ∀ i, y.regs (resQ i) =
          WordEncoding.encode ((Memory.spec w).clientResult s (minimapQueryGenProg d)) i)
    {s : Memory.State} {enc : Minimap.FixedEncoded 3 2 (2 * 7)}
    (hctx : LeafCtxValid 24 2520 2 7 testMmCtx testScheme enc s)
    (hwf : Memory.WellFormed 24 s) (u : Fin 3) (rInit fExp qExp vExp : ℕ)
    (hr : Fits 24 rInit) (hfne : fExp ≠ rInit) (hfne' : fExp ≠ s.frontier)
    (hfne_in : ∀ j : Fin (WordEncoding.width (MinimapLeafCtx × ℕ)),
      WordEncoding.encode (testMmCtx, u.val) j ≠ fExp)
    (hexp : (match (Minimap.queryFin testScheme enc u).map finProdFinEquiv.symm with
      | none => MinimapQueryResult.mk 0 0 0
      | some (q, v) => MinimapQueryResult.mk 1 q.val v.val) =
      MinimapQueryResult.mk fExp qExp vExp) :
    ∃ xq yq : Data rQ, xq.regs ∘ srcQ = WordEncoding.encode (testMmCtx, u.val) ∧
      memoryState fQ xq = s ∧
      ExecWithin 24 cQ xq yq (CQ * (memoryCost (minimapQueryGenProg (testMmCtx, u.val)) s + 1)) ∧
      yq.regs (resQ 0) = fExp ∧ yq.regs (resQ 1) = qExp ∧ yq.regs (resQ 2) = vExp ∧ yq ≠ xq := by
  have hfitQ : ∀ i, Fits 24 (WordEncoding.encode (testMmCtx, u.val) i) := by
    fin_cases u <;> intro i <;> fin_cases i <;> decide
  have hftQ := minimapQuery_framedTriple hctx rfl rfl u
  obtain ⟨xq, yq, hinitQ, hsrcQ, hmsQ, hexQ, _, houtQ⟩ := hrunQ 24 rInit (testMmCtx, u.val) s
    hr hfitQ hwf ⟨2520, 2, testScheme, enc, hctx, rfl, rfl, u.isLt, by decide⟩
    hftQ.validHistory
  have hres : ∀ i : Fin (WordEncoding.width MinimapQueryResult), yq.regs (resQ i) =
      WordEncoding.encode (MinimapQueryResult.mk fExp qExp vExp) i := fun i => by
    have hp := hftQ.post.2
    rw [houtQ i]
    cases hm : (Minimap.queryFin testScheme enc u).map finProdFinEquiv.symm with
    | none =>
      rw [hm] at hp hexp
      exact congrArg (fun r => WordEncoding.encode r i) (hp ▸ hexp)
    | some qv =>
      rw [hm] at hp hexp
      exact congrArg (fun r => WordEncoding.encode r i) (hp ▸ hexp)
  exact ⟨xq, yq, hsrcQ, hmsQ, hexQ, hres 0, hres 1, hres 2,
    ne_of_reg_fresh hinitQ (show yq.regs (resQ 0) = fExp from hres 0) hfne hfne' hfne_in⟩

private theorem queryFin_eq_of_query {enc : Minimap.FixedEncoded 3 2 (2 * 7)} {u : Fin 3} {v : ℕ}
    (hv : v < 2 * 7) (h : Minimap.query testScheme enc u = some v) :
    Minimap.queryFin testScheme enc u = some ⟨v, hv⟩ := by
  cases hq : Minimap.queryFin testScheme enc u with
  | none => simp [Minimap.query, hq] at h
  | some w =>
    simp only [Minimap.query, hq, Option.map_some, Option.some.injEq] at h
    exact congrArg some (Fin.ext h)

private theorem testEnc0_query (u : Fin 3) :
    Minimap.query testScheme testEnc0 u = testDict0 u :=
  Minimap.query_encode le_rfl testScheme testDict0 testDict0_vb testDict0_card u

private theorem word120_not_in_frame :
    (120 : ℕ) ∉ Set.Ico 5 (5 + packedWords 2520 1 24) := fun h => by
  rw [Set.mem_Ico] at h
  unfold packedWords at h
  omega

private theorem replace_active_case {r C rQ CQ : ℕ} {frontier : Fin r}
    {src : Fin (WordEncoding.width (MinimapReplaceCtx × (ℕ × LeafEntry))) → Fin r}
    {res : Fin (WordEncoding.width Unit) → Fin r} {c : Code .exact r} {fQ : Fin rQ}
    {srcQ : Fin (WordEncoding.width (MinimapLeafCtx × ℕ)) → Fin rQ}
    {resQ : Fin (WordEncoding.width MinimapQueryResult) → Fin rQ} {cQ : Code .exact rQ}
    (hrun : ∀ (w : ℕ) (d : MinimapReplaceCtx × (ℕ × LeafEntry)) (s : Memory.State),
      (∀ i, Fits w (WordEncoding.encode d i)) → Memory.WellFormed w s → MinimapReplacePre w d s →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (minimapReplaceGenProg d)) →
      ∃ x y : Data r, x = mkTestData frontier s.frontier (WordEncoding.encode d) s.mem ∧
        x.regs ∘ src = WordEncoding.encode d ∧ memoryState frontier x = s ∧
        ExecWithin w c x y (C * (memoryCost (minimapReplaceGenProg d) s + 1)) ∧
        memoryState frontier y = (Memory.spec w).clientState s (minimapReplaceGenProg d) ∧
        ∀ i, y.regs (res i) =
          WordEncoding.encode ((Memory.spec w).clientResult s (minimapReplaceGenProg d)) i)
    (hrunQ : ∀ (w rInit : ℕ) (d : MinimapLeafCtx × ℕ) (s : Memory.State), Fits w rInit →
      (∀ i, Fits w (WordEncoding.encode d i)) → Memory.WellFormed w s → MinimapQueryPre w d s →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (minimapQueryGenProg d)) →
      ∃ x y : Data rQ,
        x = mkTestDataWith fQ s.frontier rInit (WordEncoding.encode d) s.mem ∧
        x.regs ∘ srcQ = WordEncoding.encode d ∧ memoryState fQ x = s ∧
        ExecWithin w cQ x y (CQ * (memoryCost (minimapQueryGenProg d) s + 1)) ∧
        memoryState fQ y = (Memory.spec w).clientState s (minimapQueryGenProg d) ∧
        ∀ i, y.regs (resQ i) =
          WordEncoding.encode ((Memory.spec w).clientResult s (minimapQueryGenProg d)) i)
    (h1 : (1 : Fin 3) ∈ Minimap.activeSet testEnc0)
    (h2 : (2 : Fin 3) ∉ (Minimap.activeSet testEnc0).erase 1) :
    let enc₁ := Minimap.replace testScheme testEnc0 1 2 11 (by decide) h1 h2
    ∃ x y : Data r, x.regs ∘ src = WordEncoding.encode (testRepCtx, (1, LeafEntry.mk 2 1 4)) ∧
      memoryState frontier x = testRepState0 ∧
      ExecWithin 24 c x y
        (C * (memoryCost (minimapReplaceGenProg (testRepCtx, (1, ⟨2, 1, 4⟩))) testRepState0 + 1)) ∧
      LeafMinimapRep testMmEnv 2 (2 * 7) testScheme ⟨24, 48⟩ enc₁ y.mem ∧
      MinimapTablesRep testMmEnv (2 * 7) testScheme y.mem ∧
      MinimapTransRep testMmEnv testRepLayout testScheme y.mem ∧
      y.mem 120 = 42 ∧ y.mem ≠ x.mem ∧ y ≠ x ∧
      (∃ xq yq : Data rQ, xq.regs ∘ srcQ = WordEncoding.encode (testMmCtx, 2) ∧
        memoryState fQ xq = memoryState frontier y ∧
        ExecWithin 24 cQ xq yq
          (CQ * (memoryCost (minimapQueryGenProg (testMmCtx, 2)) (memoryState frontier y) + 1)) ∧
        yq.regs (resQ 0) = 1 ∧ yq.regs (resQ 1) = 1 ∧ yq.regs (resQ 2) = 4 ∧ yq ≠ xq) ∧
      (∃ xq yq : Data rQ, xq.regs ∘ srcQ = WordEncoding.encode (testMmCtx, 1) ∧
        memoryState fQ xq = memoryState frontier y ∧
        ExecWithin 24 cQ xq yq
          (CQ * (memoryCost (minimapQueryGenProg (testMmCtx, 1)) (memoryState frontier y) + 1)) ∧
        yq.regs (resQ 0) = 0 ∧ yq.regs (resQ 1) = 0 ∧ yq.regs (resQ 2) = 0 ∧ yq ≠ xq) ∧
      (∃ xq yq : Data rQ, xq.regs ∘ srcQ = WordEncoding.encode (testMmCtx, 0) ∧
        memoryState fQ xq = memoryState frontier y ∧
        ExecWithin 24 cQ xq yq
          (CQ * (memoryCost (minimapQueryGenProg (testMmCtx, 0)) (memoryState frontier y) + 1)) ∧
        yq.regs (resQ 0) = 1 ∧ yq.regs (resQ 1) = 1 ∧ yq.regs (resQ 2) = 6 ∧ yq ≠ xq) := by
  intro enc₁
  have hft := minimapReplace_framedTriple (ctx := testRepCtx) testRepCtxValid
    testRepState0_transRep (by decide) (Or.inl (by decide)) (Or.inl (by decide))
    testRepState0_wf ⟨1, by decide⟩ ⟨2, by decide⟩ h1 h2 ⟨1, by decide⟩ ⟨4, by decide⟩
  have hpre : MinimapReplacePre 24 (testRepCtx, (1, ⟨2, 1, 4⟩)) testRepState0 :=
    ⟨2520, 2, testScheme, testEnc0, testRepCtxValid, testRepState0_transRep, by decide,
      Or.inl (by decide), by decide, by decide, by decide, by decide, by decide, fun _ _ _ => h2⟩
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun 24 (testRepCtx, (1, ⟨2, 1, 4⟩)) testRepState0
    (fun i => by fin_cases i <;> decide) testRepState0_wf hpre hft.validHistory
  obtain ⟨hfr₁, hleaf₁, hbits₁⟩ := hft.post
  have hmy : y.mem = ((Memory.spec 24).clientState testRepState0
      (minimapReplaceGenProg (testRepCtx, (1, ⟨2, 1, 4⟩)))).mem := congrArg Memory.State.mem hm
  obtain ⟨htab₁, htr₁⟩ := replace_tables_congr (fun off wd h1 h2 => hmy ▸ hbits₁ off wd h1 h2)
  have hwf₁ : Memory.WellFormed 24 (memoryState frontier y) := by
    rw [hm]
    have h := testRepState0_wf.run hft.validHistory
    rwa [StateTransitionSpec.run_runClient] at h
  have hfr_y : (memoryState frontier y).frontier = 121 := by
    rw [hm, hfr₁]
    rfl
  have hctx₁ : LeafCtxValid 24 2520 2 7 testMmCtx testScheme enc₁ (memoryState frontier y) :=
    ⟨rfl, rfl, by decide, rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      by
        rw [hm, hfr₁]
        decide,
      htab₁, show LeafMinimapRep testMmEnv 2 (2 * 7) testScheme ⟨24, 48⟩ enc₁ y.mem from
        hmy.symm ▸ hleaf₁⟩
  have hq2 : Minimap.query testScheme enc₁ 2 = some 11 := by
    dsimp only [enc₁]
    rw [Minimap.query_replace]
    simp
  have hq1 : Minimap.query testScheme enc₁ 1 = none := by
    dsimp only [enc₁]
    rw [Minimap.query_replace]
    simp
  have hq0 : Minimap.query testScheme enc₁ 0 = some 13 := by
    dsimp only [enc₁]
    rw [Minimap.query_replace, Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), testEnc0_query 0]
    rfl
  have hne₁ : testEnc0 ≠ enc₁ := fun h => by
    have := congrArg (fun e => Minimap.query testScheme e 2) h
    rw [testEnc0_query 2, hq2] at this
    cases this
  have hmn₁ : y.mem ≠ x.mem :=
    mem_ne_of_enc_ne
      ((show x.mem = testRepMem0 from congrArg Memory.State.mem hms).symm ▸ testRepState0_leafRep)
      (hmy.symm ▸ hleaf₁) hne₁
  refine ⟨x, y, hsrc, hms, hex, hmy.symm ▸ hleaf₁, htab₁, htr₁,
    (congrFun hmy 120).trans
      ((hft.modifies.2 120 (by decide) word120_not_in_frame).trans testRepState0_sentinel),
    hmn₁, fun heq => hmn₁ (congrArg Data.mem heq), ?_, ?_, ?_⟩
  · exact query_check_one hrunQ hctx₁ hwf₁ 2 0 1 1 4 (by decide) (by decide)
      (by
        rw [hfr_y]
        decide)
      (fun j => by fin_cases j <;> decide)
      (by
        rw [queryFin_eq_of_query (by decide) hq2, Option.map_some,
          show finProdFinEquiv.symm (⟨11, by decide⟩ : Fin (2 * 7)) =
              (⟨1, by decide⟩, ⟨4, by decide⟩) by
            apply finProdFinEquiv.injective
            rw [Equiv.apply_symm_apply]
            decide])
  · have hnone : Minimap.queryFin testScheme enc₁ 1 = none := by
      cases hq : Minimap.queryFin testScheme enc₁ 1 with
      | none => rfl
      | some w => simp [Minimap.query, hq] at hq1
    exact query_check_one hrunQ hctx₁ hwf₁ 1 1 0 0 0 (by decide) (by decide)
      (by
        rw [hfr_y]
        decide)
      (fun j => by fin_cases j <;> decide)
      (by
        rw [hnone]
        rfl)
  · exact query_check_one hrunQ hctx₁ hwf₁ 0 0 1 1 6 (by decide) (by decide)
      (by
        rw [hfr_y]
        decide)
      (fun j => by fin_cases j <;> decide)
      (by
        rw [queryFin_eq_of_query (by decide) hq0, Option.map_some,
          show finProdFinEquiv.symm (⟨13, by decide⟩ : Fin (2 * 7)) =
              (⟨1, by decide⟩, ⟨6, by decide⟩) by
            apply finProdFinEquiv.injective
            rw [Equiv.apply_symm_apply]
            decide])

private theorem replace_inplace_case {r C : ℕ} {frontier : Fin r}
    {src : Fin (WordEncoding.width (MinimapReplaceCtx × (ℕ × LeafEntry))) → Fin r}
    {res : Fin (WordEncoding.width Unit) → Fin r} {c : Code .exact r}
    (hrun : ∀ (w : ℕ) (d : MinimapReplaceCtx × (ℕ × LeafEntry)) (s : Memory.State),
      (∀ i, Fits w (WordEncoding.encode d i)) → Memory.WellFormed w s → MinimapReplacePre w d s →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (minimapReplaceGenProg d)) →
      ∃ x y : Data r, x = mkTestData frontier s.frontier (WordEncoding.encode d) s.mem ∧
        x.regs ∘ src = WordEncoding.encode d ∧ memoryState frontier x = s ∧
        ExecWithin w c x y (C * (memoryCost (minimapReplaceGenProg d) s + 1)) ∧
        memoryState frontier y = (Memory.spec w).clientState s (minimapReplaceGenProg d) ∧
        ∀ i, y.regs (res i) =
          WordEncoding.encode ((Memory.spec w).clientResult s (minimapReplaceGenProg d)) i)
    (h0 : (0 : Fin 3) ∈ Minimap.activeSet testEnc0)
    (h0e : (0 : Fin 3) ∉ (Minimap.activeSet testEnc0).erase 0) :
    let enc₂ := Minimap.replace testScheme testEnc0 0 0 6 (by decide) h0 h0e
    ∃ x y : Data r, x.regs ∘ src = WordEncoding.encode (testRepCtx, (0, LeafEntry.mk 0 0 6)) ∧
      memoryState frontier x = testRepState0 ∧
      ExecWithin 24 c x y
        (C * (memoryCost (minimapReplaceGenProg (testRepCtx, (0, ⟨0, 0, 6⟩))) testRepState0 + 1)) ∧
      LeafMinimapRep testMmEnv 2 (2 * 7) testScheme ⟨24, 48⟩ enc₂ y.mem ∧
      MinimapTablesRep testMmEnv (2 * 7) testScheme y.mem ∧
      MinimapTransRep testMmEnv testRepLayout testScheme y.mem ∧
      y.mem 120 = 42 ∧ y.mem ≠ x.mem ∧ y ≠ x := by
  intro enc₂
  have hft := minimapReplace_framedTriple (ctx := testRepCtx) testRepCtxValid
    testRepState0_transRep (by decide) (Or.inl (by decide)) (Or.inl (by decide))
    testRepState0_wf ⟨0, by decide⟩ ⟨0, by decide⟩ h0 h0e ⟨0, by decide⟩ ⟨6, by decide⟩
  have hpre : MinimapReplacePre 24 (testRepCtx, (0, ⟨0, 0, 6⟩)) testRepState0 :=
    ⟨2520, 2, testScheme, testEnc0, testRepCtxValid, testRepState0_transRep, by decide,
      Or.inl (by decide), by decide, by decide, by decide, by decide, by decide, fun _ _ _ => h0e⟩
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun 24 (testRepCtx, (0, ⟨0, 0, 6⟩)) testRepState0
    (fun i => by fin_cases i <;> decide) testRepState0_wf hpre hft.validHistory
  have hmy : y.mem = ((Memory.spec 24).clientState testRepState0
      (minimapReplaceGenProg (testRepCtx, (0, ⟨0, 0, 6⟩)))).mem := congrArg Memory.State.mem hm
  obtain ⟨htab₂, htr₂⟩ := replace_tables_congr (fun off wd h1 h2 => hmy ▸ hft.post.2.2 off wd h1 h2)
  have hq0 : Minimap.query testScheme enc₂ 0 = some 6 := by
    dsimp only [enc₂]
    rw [Minimap.query_replace]
    simp
  have hne₂ : testEnc0 ≠ enc₂ := fun h => by
    have := congrArg (fun e => Minimap.query testScheme e 0) h
    rw [testEnc0_query 0, hq0] at this
    exact absurd this (by decide)
  have hmn₂ : y.mem ≠ x.mem :=
    mem_ne_of_enc_ne
      ((show x.mem = testRepMem0 from congrArg Memory.State.mem hms).symm ▸ testRepState0_leafRep)
      (hmy.symm ▸ hft.post.2.1) hne₂
  exact ⟨x, y, hsrc, hms, hex, hmy.symm ▸ hft.post.2.1, htab₂, htr₂,
    (congrFun hmy 120).trans
      ((hft.modifies.2 120 (by decide) word120_not_in_frame).trans testRepState0_sentinel),
    hmn₂, fun heq => hmn₂ (congrArg Data.mem heq)⟩

/-- Shared-code native `ExecWithin 24` (`¬ReadsWidth`) for `minimapReplaceGenProg` and post-replace
`minimapQueryGenProg` at `U' = 3, n' = 2, Q = 2, V = 7`, exercising active replacement
`1 → 2 ↦ (1, 4)`, zero-relocation boundary `0 → 0 ↦ (0, 6)`, and absent-key `2` no-op. -/
theorem test_native_minimap_replace_shared_code :
    ∃ (ctx : MinimapReplaceCtx) (s₀ : Memory.State)
      (scheme : DynamicMatching.Scheme ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf)
      (enc₀ enc₁ enc₂ : Minimap.FixedEncoded ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf (2 * 7))
      (r C rQ CQ : ℕ) (frontier : Fin r) (src : Fin 25 → Fin r) (c : Code .exact r)
      (fQ : Fin rQ) (srcQ : Fin 17 → Fin rQ) (resQ : Fin 3 → Fin rQ) (cQ : Code .exact rQ),
      ctx.leaf.env.uLeaf = 3 ∧ ctx.leaf.env.nLeaf = 2 ∧ ¬c.ReadsWidth ∧ ¬cQ.ReadsWidth ∧
      LeafMinimapRep ctx.leaf.env 2 (2 * 7) scheme ctx.leaf.loc enc₀ s₀.mem ∧ s₀.mem 120 = 42 ∧
      (∃ x y : Data r, x.regs ∘ src = WordEncoding.encode (ctx, (1, LeafEntry.mk 2 1 4)) ∧
        memoryState frontier x = s₀ ∧
        ExecWithin 24 c x y
          (C * (memoryCost (minimapReplaceGenProg (ctx, (1, ⟨2, 1, 4⟩))) s₀ + 1)) ∧
        LeafMinimapRep ctx.leaf.env 2 (2 * 7) scheme ctx.leaf.loc enc₁ y.mem ∧
        MinimapTablesRep ctx.leaf.env (2 * 7) scheme y.mem ∧
        MinimapTransRep ctx.leaf.env ctx.layout scheme y.mem ∧
        y.mem 120 = 42 ∧ y.mem ≠ x.mem ∧ y ≠ x ∧
        (∃ xq yq : Data rQ, xq.regs ∘ srcQ = WordEncoding.encode (ctx.leaf, 2) ∧
          memoryState fQ xq = memoryState frontier y ∧
          ExecWithin 24 cQ xq yq
            (CQ * (memoryCost (minimapQueryGenProg (ctx.leaf, 2)) (memoryState frontier y) + 1)) ∧
          yq.regs (resQ 0) = 1 ∧ yq.regs (resQ 1) = 1 ∧ yq.regs (resQ 2) = 4 ∧ yq ≠ xq) ∧
        (∃ xq yq : Data rQ, xq.regs ∘ srcQ = WordEncoding.encode (ctx.leaf, 1) ∧
          memoryState fQ xq = memoryState frontier y ∧
          ExecWithin 24 cQ xq yq
            (CQ * (memoryCost (minimapQueryGenProg (ctx.leaf, 1)) (memoryState frontier y) + 1)) ∧
          yq.regs (resQ 0) = 0 ∧ yq.regs (resQ 1) = 0 ∧ yq.regs (resQ 2) = 0 ∧ yq ≠ xq) ∧
        (∃ xq yq : Data rQ, xq.regs ∘ srcQ = WordEncoding.encode (ctx.leaf, 0) ∧
          memoryState fQ xq = memoryState frontier y ∧
          ExecWithin 24 cQ xq yq
            (CQ * (memoryCost (minimapQueryGenProg (ctx.leaf, 0)) (memoryState frontier y) + 1)) ∧
          yq.regs (resQ 0) = 1 ∧ yq.regs (resQ 1) = 1 ∧ yq.regs (resQ 2) = 6 ∧ yq ≠ xq)) ∧
      (∃ x y : Data r, x.regs ∘ src = WordEncoding.encode (ctx, (0, LeafEntry.mk 0 0 6)) ∧
        memoryState frontier x = s₀ ∧
        ExecWithin 24 c x y
          (C * (memoryCost (minimapReplaceGenProg (ctx, (0, ⟨0, 0, 6⟩))) s₀ + 1)) ∧
        LeafMinimapRep ctx.leaf.env 2 (2 * 7) scheme ctx.leaf.loc enc₂ y.mem ∧
        MinimapTablesRep ctx.leaf.env (2 * 7) scheme y.mem ∧
        MinimapTransRep ctx.leaf.env ctx.layout scheme y.mem ∧
        y.mem 120 = 42 ∧ y.mem ≠ x.mem ∧ y ≠ x) ∧
      (∃ x y : Data r, x.regs ∘ src = WordEncoding.encode (ctx, (2, LeafEntry.mk 2 0 6)) ∧
        memoryState frontier x = s₀ ∧
        ExecWithin 24 c x y
          (C * (memoryCost (minimapReplaceGenProg (ctx, (2, ⟨2, 0, 6⟩))) s₀ + 1)) ∧
        memoryState frontier y = s₀ ∧ y.mem 120 = 42) := by
  have hact : Minimap.activeSet testEnc0 = subSetOf 2 := by
    rw [testEnc0, Minimap.activeSet_encode]
    exact testDict0_dom
  have h1_mem : (1 : Fin 3) ∈ Minimap.activeSet testEnc0 := by
    rw [hact]
    decide
  have h2_er1 : (2 : Fin 3) ∉ (Minimap.activeSet testEnc0).erase 1 := by
    rw [hact]
    decide
  have h0_mem : (0 : Fin 3) ∈ Minimap.activeSet testEnc0 := by
    rw [hact]
    decide
  have h0_er0 : (0 : Fin 3) ∉ (Minimap.activeSet testEnc0).erase 0 := by
    rw [hact]
    decide
  have h2_nm : (2 : Fin 3) ∉ Minimap.activeSet testEnc0 := by
    rw [hact]
    decide
  obtain ⟨r, C, frontier, src, res, c, hnw, hrun⟩ := runNativeShared realizes_minimapReplaceGen
  obtain ⟨rQ, CQ, fQ, srcQ, resQ, cQ, hnwQ, hrunQ⟩ :=
    runNativeSharedWith realizes_minimapQueryGen
  have hft_nm := minimapReplace_framedTriple_of_notMem (w := 24) (totalBits := 2520) (X := 2 * 7)
    (ctx := testRepCtx) (s := testRepState0) rfl (by decide) (by decide) (by decide)
    testRepState0_tabRep testEnc0.header testRepState0_leafRep.hdr_eq ⟨2, by decide⟩
    (Minimap.activeSet_eq_headerEquiv_symm testEnc0 ▸ h2_nm) ⟨2, 0, 6⟩
  have hpre_nm : MinimapReplacePre 24 (testRepCtx, (2, ⟨2, 0, 6⟩)) testRepState0 :=
    ⟨2520, 2, testScheme, testEnc0, testRepCtxValid, testRepState0_transRep, by decide,
      Or.inl (by decide), by decide, by decide, by decide, by decide, by decide,
      fun _ _ hm => absurd hm h2_nm⟩
  obtain ⟨xnm, ynm, _, hsrc_nm, hms_nm, hex_nm, hm_nm, _⟩ := hrun 24 (testRepCtx, (2, ⟨2, 0, 6⟩))
    testRepState0 (fun i => by fin_cases i <;> decide) testRepState0_wf hpre_nm hft_nm.validHistory
  exact ⟨testRepCtx, testRepState0, testScheme, testEnc0, _, _, r, C, rQ, CQ, frontier, src, c, fQ,
    srcQ, resQ, cQ, rfl, rfl, hnw, hnwQ, testRepState0_leafRep, testRepState0_sentinel,
    replace_active_case hrun hrunQ h1_mem h2_er1, replace_inplace_case hrun h0_mem h0_er0,
    xnm, ynm, hsrc_nm, hms_nm, hex_nm, hm_nm.trans hft_nm.post,
    (congrArg (fun st => st.mem 120) (hm_nm.trans hft_nm.post)).trans testRepState0_sentinel⟩

private def swapCode : ℕ → ℕ | 0 => 1 | 1 => 4 | 2 => 10 | _ => 0

private def swapMem0 : ℕ → ℕ :=
  writeFieldArr 0 64 10 16 swapCode 3
    (writeLeafSlot 0 32 32 16
      (writeLeafSlot 0 0 32 16 (fun a => if a = 20 then 42 else 0) 12345 54321) 11111 22222)

private theorem swapState0_wf : Memory.WellFormed 16 ⟨swapMem0, 21⟩ :=
  ⟨by decide, writeFieldArr_lt_two_pow (by decide) (writeLeafSlot_lt_two_pow (by decide)
    (writeLeafSlot_lt_two_pow (by decide) fun x => by split_ifs <;> decide))⟩

private theorem swapSlot_read (b : ℕ) (hb : b < 2) :
    readLeafSlotVal 0 (b * 32) 32 16 swapMem0 =
      if b = 0 then 12345 + 54321 * 2 ^ 16 else 11111 + 22222 * 2 ^ 16 := by
  have hd : ∀ off k, b * 32 ≤ off → off + k ≤ b * 32 + 32 →
      readBitsAt 0 off k 16 swapMem0 = readBitsAt 0 off k 16
        (writeLeafSlot 0 32 32 16 (writeLeafSlot 0 0 32 16
          (fun a => if a = 20 then 42 else 0) 12345 54321) 11111 22222) :=
    fun off k _ _ => readBitsAt_writeFieldArr_of_disjoint (by decide) (Or.inl (by omega))
  dsimp only [readLeafSlotVal, readLeafSlot]
  rw [ite_eq_right (by decide), ite_eq_right (by decide), hd (b * 32) 16 (by omega) (by omega),
    hd (b * 32 + 16) 16 (by omega) (by omega)]
  rcases show b = 0 ∨ b = 1 by omega with rfl | rfl
  · rw [ite_eq_left rfl]
    change readLeafSlotVal 0 0 32 16 _ = _
    dsimp only [readLeafSlotVal]
    rw [readLeafSlot_writeLeafSlot_of_disjoint (by decide) (Or.inr (by decide)),
      readLeafSlot_writeLeafSlot_self (by decide) (by decide) (by decide)]
  · rw [ite_eq_right (by decide)]
    change readLeafSlotVal 0 32 32 16 _ = _
    dsimp only [readLeafSlotVal]
    rw [readLeafSlot_writeLeafSlot_self (by decide) (by decide) (by decide)]

private theorem swapMem0_sentinel : swapMem0 20 = 42 := by
  dsimp only [swapMem0]
  rw [writeFieldArr_outside (totalBits := 104) (by decide) (by decide) (by decide) (by decide)]
  dsimp only [writeLeafSlot]
  rw [ite_eq_right (by decide), ite_eq_right (by decide),
    writeBitsAt_outside (totalBits := 104) (by decide) (by decide) _ _ (by decide),
    writeBitsAt_outside (totalBits := 104) (by decide) (by decide) _ _ (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide),
    writeBitsAt_outside (totalBits := 104) (by decide) (by decide) _ _ (by decide),
    writeBitsAt_outside (totalBits := 104) (by decide) (by decide) _ _ (by decide)]
  decide

private abbrev swapArgs : RelocArgs := ⟨16, 0, 2, 4, 64, 32, 0, 0⟩

/-- Boundary `memBits = 2 * w = 32` native `ExecWithin 16` (`¬ReadsWidth`) 3-op 2-cycle slot swap
(`op ∈ {0, 1, 2}`) on `minimapRelocLoopProg`. -/
theorem test_native_minimap_relocLoop_two_word_slot :
    ∃ (args : RelocArgs) (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r)
      (src : Fin 12 → Fin r) (c : Code .exact r) (x y : Data r),
      args.memBits = 2 * 16 ∧ ¬c.ReadsWidth ∧
      readLeafSlotVal 0 0 32 16 s₀.mem = 12345 + 54321 * 2 ^ 16 ∧
      readLeafSlotVal 0 32 32 16 s₀.mem = 11111 + 22222 * 2 ^ 16 ∧ s₀.mem 20 = 42 ∧
      x.regs ∘ src = WordEncoding.encode ((args, RelocState.mk 0 0 0), 3) ∧
      memoryState frontier x = s₀ ∧
      ExecWithin 16 c x y
        (C * (memoryCost (minimapRelocLoopProg ((args, ⟨0, 0, 0⟩), 3)) s₀ + 1)) ∧
      readLeafSlotVal 0 0 32 16 y.mem = 11111 + 22222 * 2 ^ 16 ∧
      readLeafSlotVal 0 32 32 16 y.mem = 12345 + 54321 * 2 ^ 16 ∧
      y.mem 20 = 42 ∧ y.mem ≠ x.mem ∧ y ≠ x := by
  have hcode (t : ℕ) (ht : t < 3) :
      readBitsAt 0 (64 + (0 * (2 * 2) + t) * (2 + 2 * 4)) (2 + 2 * 4) 16 swapMem0 = swapCode t := by
    rw [show 0 * (2 * 2) + t = t by omega, show 2 + 2 * 4 = 10 by decide]
    exact readBitsAt_writeFieldArr_self (by decide) (fun j hj => by interval_cases j <;> decide) ht
  have hrv : RelocValid 16 104 3 swapArgs ⟨swapMem0, 21⟩ :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, Or.inl (by decide),
      swapState0_wf, by decide, fun t ht => by
        dsimp only [swapArgs]
        rw [hcode t ht]
        interval_cases t <;> decide⟩
  have hft := minimapRelocLoop_framedTriple hrv
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ := runNativeShared realizes_minimapRelocLoop
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun 16 ((swapArgs, ⟨0, 0, 0⟩), 3) ⟨swapMem0, 21⟩
    (fun i => by fin_cases i <;> decide) swapState0_wf
    (iterationSafe_minimapRelocLoop hrv (by decide)) hft.validHistory
  have hmy : y.mem = ((Memory.spec 16).clientState ⟨swapMem0, 21⟩
      (minimapRelocLoopProg ((swapArgs, ⟨0, 0, 0⟩), 3))).mem := congrArg Memory.State.mem hm
  have hy_sl (b : ℕ) (hb : b < 2) : readLeafSlotVal 0 (0 + b * 32) 32 16 y.mem =
      (evalRelocOps 2 swapCode 3 0
        (fun i => readLeafSlotVal 0 (0 + i * 32) 32 16 swapMem0, 0)).1 b := by
    rw [(congrArg (fun m => readLeafSlotVal 0 (0 + b * 32) 32 16 m) hmy).trans
      (hft.post.2.2.2 b hb)]
    dsimp only [evalRelocOps]
    rw [hcode 0 (by decide), hcode 1 (by decide), hcode 2 (by decide)]
  have hev (f : ℕ → ℕ) : (evalRelocOps 2 swapCode 3 0 (f, 0)).1 0 = f 1 ∧
      (evalRelocOps 2 swapCode 3 0 (f, 0)).1 1 = f 0 := by
    dsimp only [evalRelocOps, evalRelocStep, swapCode]
    simp [Function.update]
  have hs0 : readLeafSlotVal 0 0 32 16 swapMem0 = 12345 + 54321 * 2 ^ 16 :=
    swapSlot_read 0 (by decide)
  have hs1 : readLeafSlotVal 0 32 32 16 swapMem0 = 11111 + 22222 * 2 ^ 16 :=
    swapSlot_read 1 (by decide)
  have hy0 : readLeafSlotVal 0 0 32 16 y.mem = 11111 + 22222 * 2 ^ 16 := by
    simpa [hs1] using (hy_sl 0 (by decide)).trans (hev _).1
  have hy1 : readLeafSlotVal 0 32 32 16 y.mem = 12345 + 54321 * 2 ^ 16 := by
    simpa [hs0] using (hy_sl 1 (by decide)).trans (hev _).2
  have h20 : (20 : ℕ) ∉ Set.Ico 0 (0 + packedWords 104 1 16) := fun h => by
    rw [Set.mem_Ico] at h
    unfold packedWords at h
    omega
  have hmn : y.mem ≠ x.mem := fun heq => by
    have := heq.trans (congrArg Memory.State.mem hms)
    rw [this, hs0] at hy0
    omega
  exact ⟨swapArgs, ⟨swapMem0, 21⟩, r, C, frontier, src, c, x, y, rfl, hnw, hs0, hs1,
    swapMem0_sentinel, hsrc, hms, hex, hy0, hy1,
    (congrFun hmy 20).trans ((hft.modifies.2 20 (by decide) h20).trans swapMem0_sentinel), hmn,
    fun heq => hmn (congrArg Data.mem heq)⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantLeafMinimapReplace

end
