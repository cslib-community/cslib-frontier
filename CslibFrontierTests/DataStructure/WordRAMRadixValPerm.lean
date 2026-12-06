/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.DataStructure.Dictionary.WordRAM.RadixSortProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import Mathlib.Tactic.FinCases

/-!
# Concrete Boundary, Stability, Relocation, and Native Execution Tests

Exercises `RadixSortProg` and `ValPerm` across:
1. `RadixSortProg`: `len = 0` and `len = 1` boundaries, `valBits = 0` sorting plus
   `hasAdjDupProg` (`0` and `1` results), stability on duplicate keys,
   `sorted_perm_eq_orderEmbOfFin` recovery, and native `ExecWithin 64` witnesses for
   `realizes_radixSortEvenProg` and `realizes_hasAdjDupProg`.
2. `ValPerm`: `len = 0` boundary, `permutePackedProg` on a mixed self-loop + 2-cycle + 3-cycle +
   open path into `[len, cap)`, and custom `(rO, wN)` via `twoPassValPermProg_framedTriple` and
   `realizes_twoPassValPermProg`.
3. End-to-end integration: `radixSortEvenProg` → `buildNextPrevMergeProg` (`oldLen = 0`,
   `newLen = 0`, and `oldLen < len`) → `twoPassValPermProg` plus native `ExecWithin 64` for
   `realizes_buildNextPrevMergeProg`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAMRadixValPerm

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

private theorem native_step {B : Basis} {k l : ℕ} {δ α : Type}
    {prog : δ → Memory.Prog α} {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ → Memory.State → Prop} {work : δ → Memory.State → ℕ}
    (h : Realizes B prog input output safe work) :
    ∃ (r C : ℕ) (frontier : Fin r) (src : Fin k → Fin r) (res : Fin l → Fin r) (c : Code B r),
      ¬c.ReadsWidth ∧
      ∀ (w : ℕ) (d : δ) (mem : ℕ → ℕ) (fr : ℕ),
        Fits w fr → (∀ a, Fits w (mem a)) → (∀ i, Fits w (input d i)) →
        safe w d ⟨mem, fr⟩ →
        (Memory.spec w).ValidHistory ⟨mem, fr⟩ ((Memory.spec w).clientHistory ⟨mem, fr⟩ (prog d)) →
        ∃ x y : Data r,
          x.regs ∘ src = input d ∧ x.mem = mem ∧ memoryState frontier x = ⟨mem, fr⟩ ∧
          ExecWithin w c x y (C * (memoryCost (prog d) ⟨mem, fr⟩ + work d ⟨mem, fr⟩ + 1)) ∧
          memoryState frontier y = (Memory.spec w).clientState ⟨mem, fr⟩ (prog d) ∧
          ∀ i : Fin l, y.regs (res i) =
            output ((Memory.spec w).clientResult ⟨mem, fr⟩ (prog d)) i := by
  obtain ⟨r, C, frontier, src, res, c, hnw, hbank, hsrcBank, hrun⟩ :=
    exists_emitted_not_readsWidth h
  refine ⟨r, C, frontier, src, res, c, hnw, fun w d mem fr hfr_fit hmem_fit hin_fit hs hvh => ?_⟩
  let x := mkTestData frontier fr (input d) mem
  have hms : memoryState frontier x = ⟨mem, fr⟩ := Memory.State.ext rfl (by
    dsimp only [memoryState, x, mkTestData]
    rw [dite_eq_right (Nat.not_lt_of_ge hbank), ite_eq_left rfl])
  have hin : x.regs ∘ src = input d := funext fun i => by
    dsimp only [Function.comp_apply, x, mkTestData]
    rw [dite_eq_left (show (src i).val < k from hsrcBank i ▸ i.isLt)]
    exact congrArg (input d) (Fin.ext (hsrcBank i))
  have hxb : x.Bounded w := ⟨fun reg => by
    dsimp only [x, mkTestData]
    split_ifs with h1 h2
    · exact hin_fit ⟨reg.val, h1⟩
    · exact hfr_fit
    · exact hfr_fit.of_le (Nat.zero_le _), hmem_fit⟩
  obtain ⟨y, hex, hm, hout⟩ := hrun w d x hxb hin (hms.symm ▸ hs) (hms.symm ▸ hvh)
  exact ⟨x, y, hin, rfl, hms, hms ▸ hex, hms ▸ hm, fun i => by rw [hout i, hms]⟩

private theorem ico_disj {a b c d : ℕ} (h : b ≤ c ∨ d ≤ a) :
    Disjoint (Set.Ico a b) (Set.Ico c d) :=
  Set.disjoint_left.mpr fun _ hx hy => by
    simp only [Set.mem_Ico] at hx hy
    omega

private theorem mk_disj_five {A B C D E : Set ℕ}
    (h1 : Disjoint A B) (h2 : Disjoint A C) (h3 : Disjoint A D) (h4 : Disjoint A E)
    (h5 : Disjoint B C) (h6 : Disjoint B D) (h7 : Disjoint B E)
    (h8 : Disjoint C D) (h9 : Disjoint C E) (h10 : Disjoint D E) :
    List.Pairwise Disjoint [A, B, C, D, E] := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
  exact ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩

private theorem ico_disj_opt {b a₁ a₂ c₁ c₂ : ℕ} (h : b = 0 ∨ a₂ ≤ c₁ ∨ c₂ ≤ a₁) :
    Disjoint (if 0 < b then Set.Ico a₁ a₂ else ∅) (Set.Ico c₁ c₂) := by
  split_ifs with hb
  · exact ico_disj (h.resolve_left (by omega))
  · simp

private theorem ico_disj_opt₂ {b a₁ a₂ c₁ c₂ : ℕ} (h : b = 0 ∨ a₂ ≤ c₁ ∨ c₂ ≤ a₁) :
    Disjoint (if 0 < b then Set.Ico a₁ a₂ else ∅)
      (if 0 < b then Set.Ico c₁ c₂ else ∅) := by
  split_ifs with hb
  · exact ico_disj (h.resolve_left (by omega))
  · simp

private theorem mk_radix_valid {e : RadixSortEnv} {s : Memory.State} (wK wV : ℕ)
    (hw : e.w = 64) (hkb : e.keyBits ≤ 64) (hvb : e.valBits ≤ 64)
    (hrb : e.radBits < 64) (hcb : e.cntBits ≤ 64) (hlen : e.len < 2 ^ e.cntBits)
    (hcw : e.cntWords = packedWords (2 ^ e.radBits) e.cntBits 64)
    (hwK : packedWords e.len e.keyBits 64 = wK)
    (hwV : packedWords e.len e.valBits 64 = wV)
    (h1 : e.keysBase + wK ≤ s.frontier) (h2 : e.tmpKeysBase + wK ≤ s.frontier)
    (h3 : 0 < e.valBits → e.valsBase + wV ≤ s.frontier)
    (h4 : 0 < e.valBits → e.tmpValsBase + wV ≤ s.frontier)
    (h5 : e.cntBase + e.cntWords ≤ s.frontier)
    (h12 : e.keysBase + wK ≤ e.tmpKeysBase ∨ e.tmpKeysBase + wK ≤ e.keysBase)
    (h13 : e.valBits = 0 ∨ e.keysBase + wK ≤ e.valsBase ∨ e.valsBase + wV ≤ e.keysBase)
    (h14 : e.valBits = 0 ∨ e.keysBase + wK ≤ e.tmpValsBase ∨ e.tmpValsBase + wV ≤ e.keysBase)
    (h15 : e.keysBase + wK ≤ e.cntBase ∨ e.cntBase + e.cntWords ≤ e.keysBase)
    (h23 : e.valBits = 0 ∨ e.tmpKeysBase + wK ≤ e.valsBase ∨ e.valsBase + wV ≤ e.tmpKeysBase)
    (h24 : e.valBits = 0 ∨
      e.tmpKeysBase + wK ≤ e.tmpValsBase ∨ e.tmpValsBase + wV ≤ e.tmpKeysBase)
    (h25 : e.tmpKeysBase + wK ≤ e.cntBase ∨ e.cntBase + e.cntWords ≤ e.tmpKeysBase)
    (h34 : e.valBits = 0 ∨ e.valsBase + wV ≤ e.tmpValsBase ∨ e.tmpValsBase + wV ≤ e.valsBase)
    (h35 : e.valBits = 0 ∨ e.valsBase + wV ≤ e.cntBase ∨ e.cntBase + e.cntWords ≤ e.valsBase)
    (h45 : e.valBits = 0 ∨
      e.tmpValsBase + wV ≤ e.cntBase ∨ e.cntBase + e.cntWords ≤ e.tmpValsBase) :
    RadixSortValid 64 e s := by
  refine ⟨hw, hkb, hvb, hrb, hcb, hlen, hcw, fun a ha => ?_, ?_⟩
  · simp only [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
      RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg,
      RadixSortEnv.reg, hw, hwK, hwV, Set.mem_union, Set.mem_Ico] at ha
    rcases ha with (((ha | ha) | ha) | ha) | ha
    · omega
    · omega
    · split_ifs at ha with hv0
      · have := h3 hv0
        simp only [Set.mem_Ico] at ha
        omega
      · simp at ha
    · split_ifs at ha with hv0
      · have := h4 hv0
        simp only [Set.mem_Ico] at ha
        omega
      · simp at ha
    · omega
  · simp only [RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg, RadixSortEnv.valsReg,
      RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg, hw, hwK, hwV]
    exact mk_disj_five (ico_disj h12)
      (ico_disj_opt (h13.imp id Or.symm)).symm
      (ico_disj_opt (h14.imp id Or.symm)).symm
      (ico_disj h15)
      (ico_disj_opt (h23.imp id Or.symm)).symm
      (ico_disj_opt (h24.imp id Or.symm)).symm
      (ico_disj h25) (ico_disj_opt₂ h34) (ico_disj_opt h35) (ico_disj_opt h45)

private theorem mk_radix_valid_seq3 {e : RadixSortEnv} {s : Memory.State}
    (hw : e.w = 64) (hkb : e.keyBits ≤ 64) (hvb : e.valBits ≤ 64)
    (hrb : e.radBits < 64) (hcb : e.cntBits ≤ 64) (hlen : e.len < 2 ^ e.cntBits)
    (hcw : e.cntWords = packedWords (2 ^ e.radBits) e.cntBits 64)
    (hwK : packedWords e.len e.keyBits 64 = 3) (hwV : packedWords e.len e.valBits 64 = 3)
    (h1 : e.keysBase + 3 ≤ e.valsBase) (h2 : e.valsBase + 3 ≤ e.tmpKeysBase)
    (h3 : e.tmpKeysBase + 3 ≤ e.tmpValsBase) (h4 : e.tmpValsBase + 3 ≤ e.cntBase)
    (h5 : e.cntBase + e.cntWords ≤ s.frontier) :
    RadixSortValid 64 e s :=
  mk_radix_valid 3 3 hw hkb hvb hrb hcb hlen hcw hwK hwV
    (by omega) (by omega) (fun _ => by omega) (fun _ => by omega) h5
    (Or.inl (by omega)) (Or.inr (Or.inl h1)) (Or.inr (Or.inl (by omega)))
    (Or.inl (by omega)) (Or.inr (Or.inr h2)) (Or.inr (Or.inl h3))
    (Or.inl (by omega)) (Or.inr (Or.inl (by omega))) (Or.inr (Or.inl (by omega)))
    (Or.inr (Or.inl h4))

private theorem mk_valPerm_valid {a : ValPermArrays} {nF pF : Fin a.len → Option (Fin a.len)}
    {s : Memory.State} (wP : ℕ)
    (hw : a.w = 64) (hpb : a.ptrBits ≤ 64) (hlen : a.len < 2 ^ a.ptrBits)
    (hdw : a.doneWords = packedWords a.len 1 64)
    (hwP : packedWords a.len a.ptrBits 64 = wP)
    (hn_fr : a.nextBase + wP ≤ s.frontier) (hp_fr : a.prevBase + wP ≤ s.frontier)
    (hd_fr : a.doneBase + a.doneWords ≤ s.frontier)
    (hnd : a.nextBase + wP ≤ a.doneBase ∨ a.doneBase + a.doneWords ≤ a.nextBase)
    (hpd : a.prevBase + wP ≤ a.doneBase ∨ a.doneBase + a.doneWords ≤ a.prevBase)
    (hne : EncPtrs a.nextBase a.ptrBits 64 a.len nF s.mem)
    (hpe : EncPtrs a.prevBase a.ptrBits 64 a.len pF s.mem) :
    ValPermArraysValid 64 a nF pF s := by
  refine ⟨hw, by decide, hpb, hlen, hdw, fun x hx => ?_, ?_, ?_, hne, hpe⟩
  · simp only [ValPermArrays.arrReg, ValPermArrays.nextReg, ValPermArrays.prevReg,
      ValPermArrays.doneReg, ValPermArrays.ptrReg, hw, hwP, Set.mem_union, Set.mem_Ico] at hx
    omega
  · simp only [ValPermArrays.nextReg, ValPermArrays.doneReg, ValPermArrays.ptrReg, hw, hwP]
    exact ico_disj hnd
  · simp only [ValPermArrays.prevReg, ValPermArrays.doneReg, ValPermArrays.ptrReg, hw, hwP]
    exact ico_disj hpd

private theorem merge_disj_opt {len : ℕ} {A B : Set ℕ} (h : 0 < len → Disjoint A B) :
    Disjoint A (if 0 < len then B else ∅) := by
  split_ifs with h0
  · exact h h0
  · simp

private theorem merge_mem_opt {len a b c d fr x : ℕ}
    (h : 0 < len → b ≤ fr ∧ d ≤ fr)
    (hx : x ∈ if 0 < len then Set.Ico a b ∪ Set.Ico c d else ∅) : x < fr := by
  split_ifs at hx with h0
  · have := h h0
    simp only [Set.mem_union, Set.mem_Ico] at hx
    omega
  · simp at hx

private theorem mk_merge_valid {e : NextPrevMergeEnv} {s : Memory.State} (wOK wOI wNK wNI : ℕ)
    (hw : e.w = 64) (hkb : e.keyBits ≤ 64) (hib : e.idxBits ≤ 64) (hpb : e.ptrBits ≤ 64)
    (hlt : e.len < 2 ^ e.ptrBits) (hol : e.oldLen ≤ e.len) (hnl : e.newLen ≤ e.len)
    (hpw : e.ptrWords = packedWords e.len e.ptrBits 64)
    (hwOK : packedWords e.oldLen e.keyBits 64 = wOK)
    (hwOI : packedWords e.oldLen e.idxBits 64 = wOI)
    (hwNK : packedWords e.newLen e.keyBits 64 = wNK)
    (hwNI : packedWords e.newLen e.idxBits 64 = wNI)
    (h1 : 0 < e.oldLen → e.oldKeyBase + wOK ≤ s.frontier ∧ e.oldIdxBase + wOI ≤ s.frontier)
    (h2 : 0 < e.newLen → e.newKeyBase + wNK ≤ s.frontier ∧ e.newIdxBase + wNI ≤ s.frontier)
    (h3 : e.nextBase + e.ptrWords ≤ s.frontier ∧ e.prevBase + e.ptrWords ≤ s.frontier)
    (hnp : e.nextBase + e.ptrWords ≤ e.prevBase ∨ e.prevBase + e.ptrWords ≤ e.nextBase)
    (ho1 : 0 < e.oldLen →
      (e.oldKeyBase + wOK ≤ e.nextBase ∨ e.nextBase + e.ptrWords ≤ e.oldKeyBase) ∧
      (e.oldKeyBase + wOK ≤ e.prevBase ∨ e.prevBase + e.ptrWords ≤ e.oldKeyBase) ∧
      (e.oldIdxBase + wOI ≤ e.nextBase ∨ e.nextBase + e.ptrWords ≤ e.oldIdxBase) ∧
      (e.oldIdxBase + wOI ≤ e.prevBase ∨ e.prevBase + e.ptrWords ≤ e.oldIdxBase))
    (hn1 : 0 < e.newLen →
      (e.newKeyBase + wNK ≤ e.nextBase ∨ e.nextBase + e.ptrWords ≤ e.newKeyBase) ∧
      (e.newKeyBase + wNK ≤ e.prevBase ∨ e.prevBase + e.ptrWords ≤ e.newKeyBase) ∧
      (e.newIdxBase + wNI ≤ e.nextBase ∨ e.nextBase + e.ptrWords ≤ e.newIdxBase) ∧
      (e.newIdxBase + wNI ≤ e.prevBase ∨ e.prevBase + e.ptrWords ≤ e.newIdxBase)) :
    NextPrevMergeValid 64 e s := by
  refine ⟨hw, by decide, hkb, hib, hpb, hlt, hol, hnl, hpw, fun x hx => ?_, ?_, ?_⟩
  · simp only [NextPrevMergeEnv.inReg, NextPrevMergeEnv.outReg, NextPrevMergeEnv.nextReg,
      NextPrevMergeEnv.prevReg, hw, hwOK, hwOI, hwNK, hwNI, Set.mem_union, Set.mem_Ico] at hx
    rcases hx with (ho | hn) | (hx | hx)
    · exact merge_mem_opt h1 ho
    · exact merge_mem_opt h2 hn
    · omega
    · omega
  · simp only [NextPrevMergeEnv.nextReg, NextPrevMergeEnv.prevReg]
    exact ico_disj hnp
  · simp only [NextPrevMergeEnv.outReg, NextPrevMergeEnv.inReg, NextPrevMergeEnv.nextReg,
      NextPrevMergeEnv.prevReg, hw, hwOK, hwOI, hwNK, hwNI]
    refine Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_right.mpr
        ⟨merge_disj_opt fun h => Set.disjoint_union_right.mpr
          ⟨ico_disj (ho1 h).1.symm, ico_disj (ho1 h).2.2.1.symm⟩,
         merge_disj_opt fun h => Set.disjoint_union_right.mpr
          ⟨ico_disj (hn1 h).1.symm, ico_disj (hn1 h).2.2.1.symm⟩⟩,
       Set.disjoint_union_right.mpr
        ⟨merge_disj_opt fun h => Set.disjoint_union_right.mpr
          ⟨ico_disj (ho1 h).2.1.symm, ico_disj (ho1 h).2.2.2.symm⟩,
         merge_disj_opt fun h => Set.disjoint_union_right.mpr
          ⟨ico_disj (hn1 h).2.1.symm, ico_disj (hn1 h).2.2.2.symm⟩⟩⟩

/-! ## 1. `RadixSortProg`: boundaries, `valBits = 0`, duplicates, stability, and native exec -/

/-- Boundary test (`len = 0` and `len = 1`) for `radixSortEvenProg` and `hasAdjDupProg`,
checking frame preservation at sentinel cell `0` and `dup = 0`. -/
theorem test_radix_len0_and_len1 :
    let e0 : RadixSortEnv := ⟨1, 0, 4, 0, 8, 3, 0, 4, 0, 2, 2, 64⟩
    let e1 : RadixSortEnv := ⟨1, 0, 4, 0, 8, 3, 1, 4, 0, 2, 2, 64⟩
    let k0 : KeyArrayEnv := ⟨1, 0, 4, 64⟩
    let k1 : KeyArrayEnv := ⟨1, 1, 4, 64⟩
    let m : ℕ → ℕ := fun a => if a = 0 then 777 else if a = 1 then 9 else 0
    let s₀ : Memory.State := ⟨m, 20⟩
    let t0 := (Memory.spec 0).clientState s₀ (radixSortEvenProg e0 1)
    let t1 := (Memory.spec 0).clientState s₀ (radixSortEvenProg e1 1)
    (Memory.spec 64).ValidHistory s₀ ((Memory.spec 64).clientHistory s₀ (radixSortEvenProg e0 1)) ∧
    t0.mem 0 = 777 ∧
    extractPairs 1 0 4 0 64 1 t1.mem = [(9, 0)] ∧ t1.mem 0 = 777 ∧
    (Memory.spec 0).clientResult s₀ (hasAdjDupProg k0) = 0 ∧
    (Memory.spec 0).clientResult s₀ (hasAdjDupProg k1) = 0 := by
  intro e0 e1 k0 k1 m s₀ t0 t1
  have hwf : Memory.WellFormed 64 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀, m]
    split_ifs <;> decide⟩
  have hv0 : RadixSortValid 64 e0 s₀ :=
    mk_radix_valid 2 2 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (fun h => absurd h (Nat.not_lt_zero _))
      (fun h => absurd h (Nat.not_lt_zero _)) (by decide) (by decide) (Or.inl rfl) (Or.inl rfl)
      (by decide) (Or.inl rfl) (Or.inl rfl) (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have hv1 : RadixSortValid 64 e1 s₀ :=
    mk_radix_valid 3 2 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (fun h => absurd h (Nat.not_lt_zero _))
      (fun h => absurd h (Nat.not_lt_zero _)) (by decide) (by decide) (Or.inl rfl) (Or.inl rfl)
      (by decide) (Or.inl rfl) (Or.inl rfl) (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have hft0 := framedTriple_iff_realization.mp
    (radixSortEvenProg_framedTriple hwf hv0 (hp := 1) (by decide))
  have hft1 := framedTriple_iff_realization.mp
    (radixSortEvenProg_framedTriple hwf hv1 (hp := 1) (by decide))
  have hk0 := framedTriple_iff_realization.mp (hasAdjDupProg_framedTriple (e := k0) (s₀ := s₀)
    ⟨rfl, by decide, by decide, by decide, by decide⟩)
  have hk1 := framedTriple_iff_realization.mp (hasAdjDupProg_framedTriple (e := k1) (s₀ := s₀)
    ⟨rfl, by decide, by decide, by decide, by decide⟩)
  have h0_out : (0 : ℕ) ∉ e0.workReg := by
    simp [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
      RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg, e0]
  have h1_out : (0 : ℕ) ∉ e1.workReg := by
    simp [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
      RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg, e1]
  have hfr0 := hft0.2.2.1.mem_eq_of_not_mem (by decide) h0_out
  have hfr1 := hft1.2.2.1.mem_eq_of_not_mem (by decide) h1_out
  have hp1 : extractPairs 1 0 4 0 64 1 s₀.mem = [(9, 0)] := by decide
  have hout1 : extractPairs 1 0 4 0 64 1 t1.mem = [(9, 0)] := by
    rw [hft1.2.2.2.2.1, hp1]
    decide
  have hnd0 : ((List.range 0).map (readPacked 1 4 64 s₀.mem)).Pairwise (· ≤ ·) := by decide
  have hnd1 : ((List.range 1).map (readPacked 1 4 64 s₀.mem)).Pairwise (· ≤ ·) := by decide
  exact ⟨hft0.1, hfr0, hout1, hfr1, (hk0.2.2.2.2.2.2 hnd0).mpr (by decide),
    (hk1.2.2.2.2.2.2 hnd1).mpr (by decide)⟩

/-- Boundary test (`w = 1`, `len = 0` and `len = 1`) for `hasAdjDupProg`. -/
theorem test_hasAdjDup_w1 :
    let k0 : KeyArrayEnv := ⟨1, 0, 1, 1⟩
    let k1 : KeyArrayEnv := ⟨1, 1, 1, 1⟩
    let s₀ : Memory.State := ⟨fun a => if a = 1 then 1 else 0, 10⟩
    (Memory.spec 0).clientResult s₀ (hasAdjDupProg k0) = 0 ∧
    (Memory.spec 0).clientResult s₀ (hasAdjDupProg k1) = 0 := by
  intro k0 k1 s₀
  have h0 := framedTriple_iff_realization.mp (hasAdjDupProg_framedTriple (e := k0) (s₀ := s₀)
    ⟨rfl, by decide, by decide, by decide, by decide⟩)
  have h1 := framedTriple_iff_realization.mp (hasAdjDupProg_framedTriple (e := k1) (s₀ := s₀)
    ⟨rfl, by decide, by decide, by decide, by decide⟩)
  exact ⟨h0.2.2.2.2.2.1.mpr fun _ hj => by simp [k0] at hj,
    h1.2.2.2.2.2.1.mpr fun _ hj => by simp [k1] at hj⟩

private def pack4x4 (a b c d : ℕ) : ℕ :=
  a + b * 16 + c * 256 + d * 4096

/-- `valBits = 0` sorting of `[5, 2, 5, 1]` to `[1, 2, 5, 5]` followed by `hasAdjDupProg = 1`,
plus `hasAdjDupProg = 0` on distinct sorted keys `[1, 2, 5, 7]`. -/
theorem test_radix_valBits0_and_hasAdjDup :
    let e : RadixSortEnv := ⟨1, 0, 4, 0, 7, 3, 4, 4, 0, 2, 4, 64⟩
    let ka : KeyArrayEnv := ⟨1, 4, 4, 64⟩
    let kaDist : KeyArrayEnv := ⟨12, 4, 4, 64⟩
    let m : ℕ → ℕ := fun a =>
      if a = 0 then 777
      else if a = 1 then pack4x4 5 2 5 1
      else if a = 12 then pack4x4 1 2 5 7
      else 0
    let s₀ : Memory.State := ⟨m, 25⟩
    let s₁ := (Memory.spec 0).clientState s₀ (radixSortEvenProg e 1)
    extractPairs 1 0 4 0 64 4 s₁.mem = [(1, 0), (2, 0), (5, 0), (5, 0)] ∧
    s₁.mem 0 = 777 ∧
    (Memory.spec 0).clientResult s₁ (hasAdjDupProg ka) = 1 ∧
    (Memory.spec 0).clientResult s₀ (hasAdjDupProg kaDist) = 0 := by
  intro e ka kaDist m s₀ s₁
  have hwf : Memory.WellFormed 64 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀, m, pack4x4]
    split_ifs <;> decide⟩
  have hv : RadixSortValid 64 e s₀ :=
    mk_radix_valid 3 2 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (fun h => absurd h (Nat.not_lt_zero _))
      (fun h => absurd h (Nat.not_lt_zero _)) (by decide) (by decide) (Or.inl rfl) (Or.inl rfl)
      (by decide) (Or.inl rfl) (Or.inl rfl) (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have hft := framedTriple_iff_realization.mp
    (radixSortEvenProg_framedTriple hwf hv (hp := 1) (by decide))
  have h0_out : (0 : ℕ) ∉ e.workReg := by
    simp [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
      RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg, e]
  have hout : extractPairs 1 0 4 0 64 4 s₁.mem = [(1, 0), (2, 0), (5, 0), (5, 0)] :=
    hft.2.2.2.2.1.trans (by decide)
  have hdup1 := framedTriple_iff_realization.mp
    (hasAdjDupProg_framedTriple (e := ka) (s₀ := s₁)
      ⟨rfl, by decide, by decide, by decide, hft.2.2.2.1.1.symm ▸ by decide⟩)
  have hdup0 := framedTriple_iff_realization.mp
    (hasAdjDupProg_framedTriple (e := kaDist) (s₀ := s₀)
      ⟨rfl, by decide, by decide, by decide, by decide⟩)
  have hks1 : (List.range 4).map (readPacked 1 4 64 s₁.mem) = [1, 2, 5, 5] := by
    simpa [extractPairs, List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hout
  have hres1 : (Memory.spec 0).clientResult s₁ (hasAdjDupProg ka) = 1 := by
    have hnot : ¬([1, 2, 5, 5] : List ℕ).Nodup := by decide
    have hpw : ([1, 2, 5, 5] : List ℕ).Pairwise (· ≤ ·) := by decide
    have := hdup1.2.2.2.2.2.2
    rw [hks1] at this
    have hle := hdup1.2.2.2.2.1
    have hne : (Memory.spec 0).clientResult s₁ (hasAdjDupProg ka) ≠ 0 := fun h0 =>
      hnot ((this hpw).mp h0)
    omega
  have hres0 : (Memory.spec 0).clientResult s₀ (hasAdjDupProg kaDist) = 0 := by
    have hnd : ([1, 2, 5, 7] : List ℕ).Nodup := by decide
    have hpw : ([1, 2, 5, 7] : List ℕ).Pairwise (· ≤ ·) := by decide
    have hks0 : (List.range 4).map (readPacked 12 4 64 s₀.mem) = [1, 2, 5, 7] := by decide
    have := hdup0.2.2.2.2.2.2
    rw [hks0] at this
    exact (this hpw).mpr hnd
  exact ⟨hout, hft.2.2.1.mem_eq_of_not_mem (by decide) h0_out, hres1, hres0⟩

/-- Stability test on duplicate keys `[(3, 10), (1, 20), (3, 30), (2, 40)]` and canonical
`sorted_perm_eq_orderEmbOfFin` recovery on distinct keys `[(3, 30), (1, 10), (2, 20)]`. -/
theorem test_radix_stability_and_orderEmbOfFin :
    let e : RadixSortEnv := ⟨1, 4, 7, 10, 13, 3, 4, 4, 8, 2, 4, 64⟩
    let m : ℕ → ℕ := fun a =>
      if a = 1 then pack4x4 3 1 3 2
      else if a = 4 then 10 + 20 * 256 + 30 * 65536 + 40 * 16777216
      else 0
    let s₀ : Memory.State := ⟨m, 25⟩
    let s₁ := (Memory.spec 0).clientState s₀ (radixSortEvenProg e 1)
    extractPairs 1 4 4 8 64 4 s₁.mem = [(1, 20), (2, 40), (3, 10), (3, 30)] ∧
    let S : Finset (Fin 8) := {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩}
    let out := radixSortPasses 2 2 [(3, 30), (1, 10), (2, 20)]
    ∀ (hS : S.card = 3) (r : Fin 3),
      out[r.val]'(by
        rw [(radixSortPasses_perm_and_sorted _
          (fun _ h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl <;> decide)).1.length_eq]
        exact r.isLt) =
        ((S.orderEmbOfFin hS r).val, 10 * (S.orderEmbOfFin hS r).val) := by
  intro e m s₀ s₁
  have hwf : Memory.WellFormed 64 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀, m, pack4x4]
    split_ifs <;> decide⟩
  have hv : RadixSortValid 64 e s₀ :=
    mk_radix_valid_seq3 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hft := framedTriple_iff_realization.mp
    (radixSortEvenProg_framedTriple hwf hv (hp := 1) (by decide))
  refine ⟨hft.2.2.2.2.1.trans (by decide), ?_⟩
  intro S out hS r
  have hps := radixSortPasses_perm_and_sorted (rB := 2) (passes := 2)
    [(3, 30), (1, 10), (2, 20)] (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> decide)
  have hmem : ∀ p ∈ [(3, 30), (1, 10), (2, 20)],
      ∃ x ∈ S, p.1 = x.val ∧ p.2 = 10 * x.val := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨⟨3, by decide⟩, by simp [S], rfl, rfl⟩
    · exact ⟨⟨1, by decide⟩, by simp [S], rfl, rfl⟩
    · exact ⟨⟨2, by decide⟩, by simp [S], rfl, rfl⟩
  exact sorted_perm_eq_orderEmbOfFin (f := fun x : Fin 8 => 10 * x.val) hS (by decide)
    (by decide) hmem hps.1 hps.2 r

private theorem readPacked_1_4_64_0 (mem : ℕ → ℕ) : readPacked 1 4 64 mem 0 = mem 1 % 16 := by
  simp only [readPacked, readBitSlice, wordOffset, bitOffset, Nat.zero_mod, Nat.zero_mul,
    Nat.sub_zero, Nat.shiftRight_zero]
  rw [show 0 / 64 * 4 + 0 / 64 = 0 from rfl, show min 4 64 = 4 from rfl,
    show 4 - 4 = 0 from rfl, show (16 : ℕ) = 2 ^ 4 from rfl]
  simp only [Nat.pow_zero, Nat.sub_self, Nat.and_zero, Nat.zero_shiftLeft,
    Nat.xor_zero, Nat.add_zero]
  exact Nat.and_two_pow_sub_one_eq_mod _ 4

private theorem native_radix_stage :
    let e : RadixSortEnv := ⟨2, 0, 5, 0, 8, 3, 4, 4, 0, 2, 4, 64⟩
    ∃ (r1 C1 : ℕ) (c1 : Code .exact r1) (x1 y1 : Data r1),
      ¬c1.ReadsWidth ∧
      ExecWithin 64 c1 x1 y1 (C1 * (memoryCost (radixSortEvenProg e 1) ⟨x1.mem, 20⟩ + 1)) ∧
      Memory.WellFormed 64 ⟨y1.mem, 20⟩ ∧
      y1.mem 0 = 777 ∧ y1.mem 2 ≠ x1.mem 2 ∧
      extractPairs 2 0 4 0 64 4 y1.mem = [(1, 0), (2, 0), (5, 0), (5, 0)] := by
  intro e
  obtain ⟨r1, C1, f1, _, _, c1, hnw1, hrun1⟩ := runNativeShared realizes_radixSortEvenProg
  let m : ℕ → ℕ := fun a => if a = 0 then 777 else if a = 2 then pack4x4 5 2 5 1 else 0
  have hwf : Memory.WellFormed 64 ⟨m, 20⟩ := ⟨by decide, fun a => by
    dsimp only [m, pack4x4]
    split_ifs <;> decide⟩
  have hv : RadixSortValid 64 e ⟨m, 20⟩ :=
    mk_radix_valid 3 2 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (fun h => absurd h (Nat.not_lt_zero _))
      (fun h => absurd h (Nat.not_lt_zero _)) (by decide) (by decide) (Or.inl rfl) (Or.inl rfl)
      (by decide) (Or.inl rfl) (Or.inl rfl) (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have hft1 := framedTriple_iff_realization.mp
    (radixSortEvenProg_framedTriple hwf hv (hp := 1) (by decide))
  obtain ⟨x1, y1, _, _, hx1s, hex1, hy1s, _⟩ := hrun1 64 (e, 1) ⟨m, 20⟩
    (fun i => by fin_cases i <;> decide) hwf ⟨hv, by decide⟩ hft1.1
  have hx1m : x1.mem = m := congrArg Memory.State.mem hx1s
  have hy1_mem : y1.mem = ((Memory.spec 0).clientState ⟨m, 20⟩ (radixSortEvenProg e 1)).mem := by
    have := hy1s.trans (clientState_width _ _ _)
    exact congrArg Memory.State.mem this
  have hy1_sent : y1.mem 0 = 777 := hy1_mem ▸ hft1.2.2.1.mem_eq_of_not_mem (by decide) (by
    simp [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
      RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg, e])
  have hval_out : extractPairs 2 0 4 0 64 4 y1.mem = [(1, 0), (2, 0), (5, 0), (5, 0)] :=
    hy1_mem ▸ hft1.2.2.2.2.1.trans (by decide)
  have hy1_ne : y1.mem 2 ≠ x1.mem 2 := fun heq => by
    have h0p : (extractPairs 2 0 4 0 64 4 y1.mem)[0]? =
        some (readPacked 2 4 64 y1.mem 0, readPacked 0 0 64 y1.mem 0) := rfl
    rw [hval_out] at h0p
    have hL : y1.mem 2 &&& 15 = 1 := by
      simpa [readPacked, readBitSlice, wordOffset, bitOffset] using
        (Prod.ext_iff.mp (Option.some.inj h0p.symm)).1
    have hR : m 2 &&& 15 = 5 := by decide
    rw [heq, hx1m] at hL
    omega
  have hy1_eq : (⟨y1.mem, 20⟩ : Memory.State) =
      (Memory.spec 0).clientState ⟨m, 20⟩ (radixSortEvenProg e 1) :=
    Memory.State.ext hy1_mem hft1.2.2.2.1.1.symm
  exact ⟨r1, C1, c1, x1, y1, hnw1, by simpa only [hx1m] using hex1,
    hy1_eq ▸ hft1.2.2.2.1.2, hy1_sent, hy1_ne, hval_out⟩

/-- Native compiled `ExecWithin 64` witness for `realizes_radixSortEvenProg` (rejecting `[.halt]`
via `y.mem 2 ≠ x.mem 2` and preserving sentinel `y.mem 0 = 777`) chained with
`realizes_hasAdjDupProg` on duplicate keys producing `WordEncoding.encode 1` (`y2 ≠ x2`). -/
theorem test_native_radix_and_hasAdjDup_execWithin :
    let e : RadixSortEnv := ⟨2, 0, 5, 0, 8, 3, 4, 4, 0, 2, 4, 64⟩
    let ka : KeyArrayEnv := ⟨2, 4, 4, 64⟩
    ∃ (r1 C1 : ℕ) (c1 : Code .exact r1) (x1 y1 : Data r1)
      (r2 C2 : ℕ) (o2 : Fin 1 → Fin r2) (c2 : Code .exact r2) (x2 y2 : Data r2),
      ¬c1.ReadsWidth ∧ ¬c2.ReadsWidth ∧
      ExecWithin 64 c1 x1 y1 (C1 * (memoryCost (radixSortEvenProg e 1) ⟨x1.mem, 20⟩ + 1)) ∧
      y1.mem 0 = 777 ∧ y1.mem 2 ≠ x1.mem 2 ∧ x2.mem = y1.mem ∧
      ExecWithin 64 c2 x2 y2 (C2 * (memoryCost (hasAdjDupProg ka) ⟨x2.mem, 20⟩ + 1)) ∧
      y2 ≠ x2 ∧ y2.regs (o2 0) = 1 := by
  intro e ka
  obtain ⟨r1, C1, c1, x1, y1, hnw1, hex1, hwf1, hy1_sent, hy1_ne, hval_out⟩ := native_radix_stage
  obtain ⟨r2, C2, f2, _, o2, c2, hnw2, hrun2⟩ := runNativeShared realizes_hasAdjDupProg
  have hka : KeyArrayValid 64 ka ⟨y1.mem, 20⟩ :=
    ⟨rfl, by decide, by decide, by decide, (by decide : 2 + packedWords 4 4 64 ≤ 20)⟩
  have hft2 := framedTriple_iff_realization.mp (hasAdjDupProg_framedTriple hka)
  obtain ⟨x2, y2, hx2, _, hx2s, hex2, _, hy2o⟩ := hrun2 64 ka ⟨y1.mem, 20⟩
    (fun i => by fin_cases i <;> decide) hwf1 hka hft2.1
  have hx2m : x2.mem = y1.mem := congrArg Memory.State.mem hx2s
  have hres1 : (Memory.spec 0).clientResult ⟨y1.mem, 20⟩ (hasAdjDupProg ka) = 1 := by
    have hks : (List.range 4).map (readPacked 2 4 64 y1.mem) = [1, 2, 5, 5] := by
      simpa [extractPairs, List.map_map, Function.comp_def] using
        congrArg (List.map Prod.fst) hval_out
    have hdup := hft2.2.2.2.2.2.2
    have hle := hft2.2.2.2.2.1
    change _ at hdup
    dsimp only [ka] at hdup
    rw [hks] at hdup
    have hne : (Memory.spec 0).clientResult ⟨y1.mem, 20⟩ (hasAdjDupProg ka) ≠ 0 :=
      fun h0 => (by decide : ¬([1, 2, 5, 5] : List ℕ).Nodup)
        ((hdup (by decide : ([1, 2, 5, 5] : List ℕ).Pairwise (· ≤ ·))).mp h0)
    omega
  have hy2o0 := hy2o 0
  change y2.regs (o2 0) = WordEncoding.encode
    ((Memory.spec 64).clientResult ⟨y1.mem, 20⟩ (hasAdjDupProg ka)) 0 at hy2o0
  rw [clientResult_width, hres1] at hy2o0
  have hy2_ne : y2 ≠ x2 := ne_of_reg_ne_init hx2 hy2o0
    (by decide) (by
      dsimp only
      decide) (fun j => by fin_cases j <;> decide)
  exact ⟨r1, C1, c1, x1, y1, r2, C2, o2, c2, x2, y2, hnw1, hnw2, hex1, hy1_sent, hy1_ne,
    hx2m, by simpa only [hx2m] using hex2, hy2_ne, hy2o0⟩

/-! ## 2. `ValPerm`: `len = 0`, mixed cycles + open path, and custom `(rO, wN)` -/

/-- Boundary test (`len = 0`) for `permutePackedProg_framedTriple`. -/
theorem test_valPerm_len0 :
    let a : ValPermArrays := ⟨1, 3, 5, 2, 0, 4, 64⟩
    let p : PackedPermEnv := ⟨8, 10, 0, 0, 0, 0, 64⟩
    let s₀ : Memory.State := ⟨fun _ => 0, 15⟩
    PermutePackedPre 64 (a, p) s₀ ∧
    (Memory.spec 64).ValidHistory s₀
      ((Memory.spec 64).clientHistory s₀ (permutePackedProg (a, p))) := by
  intro a p s₀
  let nF : Fin 0 → Option (Fin 0) := Fin.elim0
  let dstIdx : Fin 0 → Fin 0 := Fin.elim0
  have hwf : Memory.WellFormed 64 s₀ := ⟨by decide, fun _ => Nat.two_pow_pos 64⟩
  have ha : ValPermArraysValid 64 a nF nF s₀ :=
    mk_valPerm_valid 2 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun i => i.elim0) (fun i => i.elim0)
  have hap : packedWords 0 4 64 = 2 := by decide
  have hpre := permutePackedProg_framedTriple hwf ha ⟨fun i => i.elim0⟩ (p := p) (dstIdx := dstIdx)
    rfl rfl (by decide) (by decide) (fun i => i.elim0)
    (fun x hx => by simp [PackedPermEnv.valsReg, PackedPermEnv.dstReg, p] at hx)
    (by simp [PackedPermEnv.valsReg, PackedPermEnv.dstReg, p])
    (by simp [PackedPermEnv.valsReg, p])
    (by simp [PackedPermEnv.dstReg, p])
    (fun h => absurd h (Nat.not_lt_zero _)) (fun i => i.elim0)
  exact ⟨hpre.1, (framedTriple_iff_realization.mp hpre.2).1⟩

private def mixedDst (i : Fin 8) : Fin 9 :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨4, by decide⟩
  | 4 => ⟨5, by decide⟩
  | 5 => ⟨3, by decide⟩
  | 6 => ⟨7, by decide⟩
  | _ => ⟨8, by decide⟩

private theorem mixedDst_inj : Function.Injective mixedDst := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [mixedDst]

private def pack8 (k : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range 8, f i * (2 ^ k) ^ i

private theorem permutePacked_test_disj :
    let a : ValPermArrays := ⟨1, 4, 7, 3, 8, 4, 64⟩
    let p : PackedPermEnv := ⟨12, 16, 9, 8, 8, 4, 64⟩
    Disjoint p.valsReg p.dstReg ∧ Disjoint p.valsReg a.arrReg ∧
      Disjoint p.dstReg a.doneReg := by
  intro a p
  have hvp : packedWords 9 8 64 = 4 := by decide
  have hdp : packedWords 8 4 64 = 3 := by decide
  simp only [PackedPermEnv.valsReg, PackedPermEnv.dstReg, ValPermArrays.arrReg,
    ValPermArrays.nextReg, ValPermArrays.prevReg, ValPermArrays.doneReg, ValPermArrays.ptrReg,
    p, a, hvp, hdp]
  refine ⟨ico_disj (by decide), Set.disjoint_union_right.mpr
    ⟨Set.disjoint_union_right.mpr ⟨ico_disj (by decide), ico_disj (by decide)⟩,
     ico_disj (by decide)⟩, ico_disj (by decide)⟩

/-- `permutePackedProg` test on `len = 8, cap = 9` exercising self-loop `0 ↦ 0`, 2-cycle `1 ↔ 2`,
3-cycle `3 ↦ 4 ↦ 5 ↦ 3`, and open path `6 → 7 → 8` into `[8, 9)`, preserving `mem 0 = 777`. -/
theorem test_permutePacked_cycles_and_openPath :
    let a : ValPermArrays := ⟨1, 4, 7, 3, 8, 4, 64⟩
    let p : PackedPermEnv := ⟨12, 16, 9, 8, 8, 4, 64⟩
    let nF : Fin 8 → Option (Fin 8) := fun i =>
      if h : (mixedDst i).val < 8 then some ⟨(mixedDst i).val, h⟩ else none
    let pF : Fin 8 → Option (Fin 8) := fun j =>
      if j.val = 0 then some ⟨0, by decide⟩
      else if j.val = 1 then some ⟨2, by decide⟩
      else if j.val = 2 then some ⟨1, by decide⟩
      else if j.val = 3 then some ⟨5, by decide⟩
      else if j.val = 4 then some ⟨3, by decide⟩
      else if j.val = 5 then some ⟨4, by decide⟩
      else if j.val = 7 then some ⟨6, by decide⟩
      else none
    let m : ℕ → ℕ := fun addr =>
      if addr = 0 then 777
      else if addr = 1 then pack8 4 fun i =>
        if h : i < 8 then match nF ⟨i, h⟩ with | some j => j.val + 1 | none => 0 else 0
      else if addr = 4 then pack8 4 fun j =>
        if h : j < 8 then match pF ⟨j, h⟩ with | some i => i.val + 1 | none => 0 else 0
      else if addr = 12 then pack8 8 (fun i => 10 + i)
      else if addr = 16 then pack8 4 fun i => if h : i < 8 then (mixedDst ⟨i, h⟩).val else 0
      else 0
    let s₀ : Memory.State := ⟨m, 30⟩
    let t := (Memory.spec 0).clientState s₀ (permutePackedProg (a, p))
    t.mem 0 = 777 ∧
    ∀ i : Fin 8, readPacked 12 8 64 t.mem (mixedDst i).val = 10 + i.val := by
  intro a p nF pF m s₀ t
  have hwf : Memory.WellFormed 64 s₀ := ⟨by decide, fun addr => by
    dsimp only [s₀, m, pack8]
    split_ifs <;> decide⟩
  have hg : ValPermGraph 8 nF pF := ⟨fun i j => by fin_cases i <;> fin_cases j <;> decide⟩
  have ha : ValPermArraysValid 64 a nF pF s₀ :=
    mk_valPerm_valid 3 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun i => by fin_cases i <;> decide) (fun j => by fin_cases j <;> decide)
  have hvp : packedWords 9 8 64 = 4 := by decide
  have hdp : packedWords 8 4 64 = 3 := by decide
  obtain ⟨hd1, hd2, hd3⟩ := permutePacked_test_disj
  have hft := permutePackedProg_framedTriple hwf ha hg rfl rfl (by decide) (by decide)
    mixedDst_inj (fun x hx => by
      simp only [PackedPermEnv.valsReg, PackedPermEnv.dstReg, s₀, hvp, hdp,
        Set.mem_union] at hx ⊢
      rcases hx with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega)
    hd1 hd2 hd3 (fun _ i => by fin_cases i <;> decide)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
  have hreal := framedTriple_iff_realization.mp hft.2
  have h0_out : (0 : ℕ) ∉ a.doneReg ∪ p.valsReg := by
    simp [ValPermArrays.doneReg, PackedPermEnv.valsReg, a, p, hvp]
  refine ⟨hreal.2.2.1.mem_eq_of_not_mem (by decide) h0_out, fun i => ?_⟩
  exact (hreal.2.2.2.2 i).trans (by fin_cases i <;> decide)

private def rawReadProg (x : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := Memory.read (x.1.1 + x.2)

private def rawWriteProg (x : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog Unit := do
  let d ← Memory.read (x.1.1.2 + x.1.2)
  Memory.write (x.1.1.1 + d) x.2

private theorem realizes_rawReadProg :
    Realizes .exact rawReadProg (appendWords (appendWords wordWords wordWords) wordWords)
      wordWords (fun w ((b, _), i) s => Fits w (b + i) ∧ b + i < s.frontier)
      (fun _ _ => 0) := by
  unfold rawReadProg
  realize
  exact h.1

private theorem realizes_rawWriteProg :
    Realizes .exact rawWriteProg
      (appendWords (appendWords (appendWords wordWords wordWords) wordWords) wordWords)
      WordEncoding.encode
      (fun w (((b, db), i), _) s =>
        Fits w (db + i) ∧ db + i < s.frontier ∧
        Fits w (b + s.mem (db + i)) ∧ b + s.mem (db + i) < s.frontier)
      (fun _ _ => 0) := by
  unfold rawWriteProg
  realize
  all_goals
    obtain ⟨h1, _, h3, _⟩ := h
    first | exact h1 | exact h3

private theorem rawWrite_ft {a : ValPermArrays} {nF : Fin a.len → Option (Fin a.len)}
    {dst : Fin a.len → Fin a.len} (hinj : Function.Injective dst)
    (hnF : ∀ i j, nF i = some j ↔ (dst i).val = j.val)
    {valsBase dstBase fr : ℕ} (hv_fr : valsBase + a.len ≤ fr) (hd_fr : dstBase + a.len ≤ fr)
    (hdisj_vd : Disjoint (Set.Ico valsBase (valsBase + a.len)) (Set.Ico dstBase (dstBase + a.len)))
    {t : Memory.State} (i : Fin a.len) (v : ℕ)
    (htfr : t.frontier = fr) (hwt : Memory.WellFormed 64 t)
    (hdt : ∀ k : Fin a.len, t.mem (dstBase + k.val) = (dst k).val) (hv : Fits 64 v) :
    let ht_v : Prop := t.frontier = fr
    ht_v ∧
    Memory.FramedTriple 64 t (rawWriteProg (((valsBase, dstBase), i.val), v)) 2
      (Set.Ico valsBase (valsBase + a.len)) fun _ t' =>
      (t'.frontier = t.frontier ∧ Memory.WellFormed 64 t') ∧
      (t'.frontier = fr ∧ Memory.WellFormed 64 t' ∧
        ∀ k : Fin a.len, t'.mem (dstBase + k.val) = (dst k).val) ∧
      t'.mem (valsBase + (dst i).val) = v ∧
      (∀ j ≠ i, t'.mem (valsBase + (dst j).val) = t.mem (valsBase + (dst j).val)) ∧
      (∀ j, nF i ≠ some j → t'.mem (valsBase + j.val) = t.mem (valsBase + j.val)) := by
  have hi_lt := i.isLt
  have hdi_lt := (dst i).isLt
  have hd_eq : t.mem (dstBase + i.val) = (dst i).val := hdt i
  have hd_lt : valsBase + t.mem (dstBase + i.val) < t.frontier :=
    htfr.symm ▸ hd_eq.symm ▸ by omega
  refine ⟨htfr, ?_⟩
  unfold rawWriteProg
  dsimp only
  have hr_ft : Memory.FramedTriple 64 t (Memory.read (dstBase + i.val)) 1 ∅
      fun d t' => d = t.mem (dstBase + i.val) ∧ t' = t :=
    Memory.FramedTriple.read (by
      rw [htfr]
      omega) ⟨rfl, rfl⟩
  refine hr_ft.call (c₂ := 1) (Set.empty_subset _) fun d t' ⟨hd_r, ht'⟩ _ => ?_
  subst d t'
  refine Memory.FramedTriple.write hd_lt hv
    ⟨hd_eq.symm ▸ Nat.le_add_right _ _, hd_eq.symm ▸ by omega⟩ ?_
  have hwf_upd : Memory.WellFormed 64
      { mem := Function.update t.mem (valsBase + t.mem (dstBase + i.val)) v,
        frontier := t.frontier } := ⟨hwt.frontier_fits, fun x => by
    by_cases hx : x = valsBase + t.mem (dstBase + i.val)
    · subst hx
      simpa using hv
    · simp [Function.update_of_ne hx, hwt.mem_fits x]⟩
  refine ⟨⟨rfl, hwf_upd⟩, ⟨htfr, hwf_upd, fun j => ?_⟩, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have hne : dstBase + j.val ≠ valsBase + t.mem (dstBase + i.val) := fun h => by
      have hj_lt := j.isLt
      rw [hd_eq] at h
      exact Set.disjoint_left.mp hdisj_vd ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hdi_lt _⟩
        (h ▸ ⟨Nat.le_add_right _ _, by omega⟩)
    simp only [Function.update_of_ne hne, hdt j]
  · simp only [hd_eq, Function.update_self]
  · have hne : valsBase + (dst j).val ≠ valsBase + t.mem (dstBase + i.val) := fun h => by
      rw [hd_eq] at h
      exact hj (hinj (Fin.ext (Nat.add_left_cancel h)))
    simp only [Function.update_of_ne hne]
  · have hne : valsBase + j.val ≠ valsBase + t.mem (dstBase + i.val) := fun h => by
      rw [hd_eq] at h
      exact hj ((hnF i j).mpr (Nat.add_left_cancel h).symm)
    simp only [Function.update_of_ne hne]

private theorem mkRawSlotRelocSpec {a : ValPermArrays} {nF : Fin a.len → Option (Fin a.len)}
    {dst : Fin a.len → Fin a.len} (hinj : Function.Injective dst)
    (hnF : ∀ i j, nF i = some j ↔ (dst i).val = j.val)
    {valsBase dstBase fr : ℕ}
    (hv_fr : valsBase + a.len ≤ fr) (hd_fr : dstBase + a.len ≤ fr) (hfit : Fits 64 fr)
    (hdisj_va : Disjoint (Set.Ico valsBase (valsBase + a.len)) a.arrReg)
    (hdisj_vd : Disjoint (Set.Ico valsBase (valsBase + a.len)) (Set.Ico dstBase (dstBase + a.len)))
    (hdisj_vdn : Disjoint (Set.Ico valsBase (valsBase + a.len)) a.doneReg)
    (hdisj_ddn : Disjoint (Set.Ico dstBase (dstBase + a.len)) a.doneReg) :
    SlotRelocSpec rawReadProg rawWriteProg
      (fun w ((b, _), i) s => Fits w (b + i) ∧ b + i < s.frontier)
      (fun w (((b, db), i), _) s =>
        Fits w (db + i) ∧ db + i < s.frontier ∧
        Fits w (b + s.mem (db + i)) ∧ b + s.mem (db + i) < s.frontier)
      64 a (valsBase, dstBase) nF (Set.Ico valsBase (valsBase + a.len))
      (fun t => t.frontier = fr ∧ Memory.WellFormed 64 t ∧
        ∀ i : Fin a.len, t.mem (dstBase + i.val) = (dst i).val)
      (fun v => Fits 64 v) (fun i t => t.mem (valsBase + i.val))
      (fun i t => t.mem (valsBase + (dst i).val)) 1 2 := by
  refine ⟨hdisj_va, fun t t' ⟨htfr, _, hdt⟩ hwt' ht'fr hmod => ?_,
    fun t i ⟨htfr, _, _⟩ _ => ?_, fun t i v ⟨htfr, hwt, hdt⟩ _ hv => ?_⟩
  · refine ⟨⟨ht'fr.trans htfr, hwt', fun i => ?_⟩, fun i => ?_, fun i => ?_⟩
    · have hi_lt := i.isLt
      rw [← hdt i]
      exact hmod.mem_eq_of_disjoint hdisj_ddn.symm (htfr.symm ▸ by omega)
        ⟨Nat.le_add_right _ _, by omega⟩
    · have hi_lt := i.isLt
      exact hmod.mem_eq_of_disjoint hdisj_vdn.symm (htfr.symm ▸ by omega)
        ⟨Nat.le_add_right _ _, by omega⟩
    · exact hmod.mem_eq_of_disjoint hdisj_vdn.symm (htfr.symm ▸ by omega)
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (dst i).isLt _⟩
  · have hi_lt := i.isLt
    refine ⟨⟨hfit.of_le (by omega), by
      rw [htfr]
      omega⟩, ?_⟩
    unfold rawReadProg
    exact Memory.FramedTriple.read (by
      dsimp only
      rw [htfr]
      omega) ⟨rfl, rfl⟩
  · have hi_lt := i.isLt
    have hdi_lt := (dst i).isLt
    have hd_eq := hdt i
    have hd_lt : valsBase + t.mem (dstBase + i.val) < t.frontier := by
      rw [htfr, hd_eq]
      omega
    refine ⟨⟨hfit.of_le (by omega), by
        rw [htfr]
        omega,
      hfit.of_le (by
        rw [hd_eq]
        omega), by
        rw [htfr] at hd_lt ⊢
        exact hd_lt⟩,
      (rawWrite_ft hinj hnF hv_fr hd_fr hdisj_vd i v htfr hwt hdt hv).2⟩

private theorem twoPass_custom_reloc :
    let a : ValPermArrays := ⟨1, 4, 7, 3, 4, 3, 64⟩
    let dst : Fin 4 → Fin 4 :=
      ![⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩]
    SlotRelocSpec rawReadProg rawWriteProg
      (fun w ((b, _), i) s => Fits w (b + i) ∧ b + i < s.frontier)
      (fun w (((b, db), i), _) s => Fits w (db + i) ∧ db + i < s.frontier ∧
        Fits w (b + s.mem (db + i)) ∧ b + s.mem (db + i) < s.frontier)
      64 a (12, 16) (fun i => some (dst i)) (Set.Ico 12 16)
      (fun t => t.frontier = 30 ∧ Memory.WellFormed 64 t ∧
        ∀ i : Fin 4, t.mem (16 + i.val) = (dst i).val)
      (fun v => Fits 64 v) (fun i t => t.mem (12 + i.val))
      (fun i t => t.mem (12 + (dst i).val)) 1 2 := by
  intro a dst
  have hinj : Function.Injective dst := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [dst]
  have hap : packedWords 4 3 64 = 3 := by decide
  exact mkRawSlotRelocSpec (a := a) hinj
    (fun i j => by simp only [Option.some.injEq, Fin.ext_iff])
    (valsBase := 12) (dstBase := 16) (fr := 30) (by decide) (by decide) (by decide)
    (by
      simp only [ValPermArrays.arrReg, ValPermArrays.nextReg, ValPermArrays.prevReg,
        ValPermArrays.doneReg, ValPermArrays.ptrReg, a, hap]
      exact Set.disjoint_union_right.mpr
        ⟨Set.disjoint_union_right.mpr ⟨ico_disj (by decide), ico_disj (by decide)⟩,
         ico_disj (by decide)⟩)
    (ico_disj (by decide))
    (by
      simp only [ValPermArrays.doneReg, a]
      exact ico_disj (by decide))
    (by
      simp only [ValPermArrays.doneReg, a]
      exact ico_disj (by decide))

private theorem twoPass_custom_framed :
    let a : ValPermArrays := ⟨1, 4, 7, 3, 4, 3, 64⟩
    let dst : Fin 4 → Fin 4 :=
      ![⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩]
    let pF : Fin 4 → Option (Fin 4) :=
      ![some ⟨0, by decide⟩, some ⟨3, by decide⟩, some ⟨1, by decide⟩, some ⟨2, by decide⟩]
    let pack4 (f : ℕ → ℕ) := ∑ i ∈ Finset.range 4, f i * (2 ^ 3) ^ i
    let m : ℕ → ℕ := fun addr =>
      if addr = 1 then pack4 fun i => if h : i < 4 then (dst ⟨i, h⟩).val + 1 else 0
      else if addr = 4 then pack4 fun j =>
        if h : j < 4 then match pF ⟨j, h⟩ with | some i => i.val + 1 | none => 0 else 0
      else if 12 ≤ addr ∧ addr < 16 then 100 + (addr - 12)
      else if h4 : 16 ≤ addr ∧ addr < 20 then (dst ⟨addr - 16, by omega⟩).val
      else 0
    let s₀ : Memory.State := ⟨m, 30⟩
    Memory.WellFormed 64 s₀ ∧
    TwoPassValPermPre rawReadProg rawWriteProg
      (fun w ((b, _), i) s => Fits w (b + i) ∧ b + i < s.frontier)
      (fun w (((b, db), i), _) s => Fits w (db + i) ∧ db + i < s.frontier ∧
        Fits w (b + s.mem (db + i)) ∧ b + s.mem (db + i) < s.frontier) 64 (a, (12, 16)) s₀ ∧
    (Memory.spec 64).ValidHistory s₀ ((Memory.spec 64).clientHistory s₀
      (twoPassValPermProg rawReadProg rawWriteProg (a, (12, 16)))) ∧
    ∀ i : Fin 4, ((Memory.spec 0).clientState s₀
      (twoPassValPermProg rawReadProg rawWriteProg (a, (12, 16)))).mem (12 + (dst i).val) =
      100 + i.val := by
  intro a dst pF pack4 m s₀
  let nF : Fin 4 → Option (Fin 4) := fun i => some (dst i)
  have hwf : Memory.WellFormed 64 s₀ := ⟨by decide, fun addr => by
    dsimp only [s₀, m, pack4]
    split_ifs with h1 h2 h3 h4 <;>
      first | decide | exact Nat.lt_trans (by omega) (by decide : 120 < 2 ^ 64)⟩
  have ha : ValPermArraysValid 64 a nF pF s₀ :=
    mk_valPerm_valid 3 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun i => by fin_cases i <;> decide) (fun j => by fin_cases j <;> decide)
  have hg : ValPermGraph 4 nF pF := ⟨fun i j => by fin_cases i <;> fin_cases j <;> decide⟩
  have hft := twoPassValPermProg_framedTriple hwf ha hg ⟨rfl, hwf, fun i => by fin_cases i <;> rfl⟩
    (fun i => by
      dsimp only [s₀, m, a] at i ⊢
      have := i.isLt
      split_ifs with h1 h2 h3 h4 <;>
        first | omega | exact Nat.lt_trans (by omega) (by decide : 120 < 2 ^ 64))
    twoPass_custom_reloc
  have hreal := framedTriple_iff_realization.mp hft.2
  refine ⟨hwf, hft.1, hreal.1, fun i => (hreal.2.2.2.2.2 i).trans (by
    dsimp only [s₀, m, a] at i ⊢
    have := i.isLt
    split_ifs <;> omega)⟩

/-- Custom `(rawReadProg, rawWriteProg)` test of `twoPassValPermProg_framedTriple` and
`realizes_twoPassValPermProg` with native `ExecWithin` verification on a 4-slot 3-cycle +
fixed point `(0 ↦ 0, 1 ↦ 2 ↦ 3 ↦ 1)`. -/
theorem test_twoPass_custom_rO_wN :
    let a : ValPermArrays := ⟨1, 4, 7, 3, 4, 3, 64⟩
    let dst : Fin 4 → Fin 4 :=
      ![⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩]
    let pF : Fin 4 → Option (Fin 4) :=
      ![some ⟨0, by decide⟩, some ⟨3, by decide⟩, some ⟨1, by decide⟩, some ⟨2, by decide⟩]
    let pack4 (f : ℕ → ℕ) := ∑ i ∈ Finset.range 4, f i * (2 ^ 3) ^ i
    let m : ℕ → ℕ := fun addr =>
      if addr = 1 then pack4 fun i => if h : i < 4 then (dst ⟨i, h⟩).val + 1 else 0
      else if addr = 4 then pack4 fun j =>
        if h : j < 4 then match pF ⟨j, h⟩ with | some i => i.val + 1 | none => 0 else 0
      else if 12 ≤ addr ∧ addr < 16 then 100 + (addr - 12)
      else if h4 : 16 ≤ addr ∧ addr < 20 then (dst ⟨addr - 16, by omega⟩).val
      else 0
    let s₀ : Memory.State := ⟨m, 30⟩
    let t := (Memory.spec 0).clientState s₀
      (twoPassValPermProg rawReadProg rawWriteProg (a, (12, 16)))
    (∀ i : Fin 4, t.mem (12 + (dst i).val) = 100 + i.val) ∧
    ∃ (r C : ℕ) (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = m ∧
      ExecWithin 64 c x y
        (C * (memoryCost (twoPassValPermProg rawReadProg rawWriteProg (a, (12, 16))) s₀ + 1)) ∧
      y.mem = t.mem := by
  intro a dst pF pack4 m s₀ t
  obtain ⟨hwf, hpre, hvh, hvals⟩ := twoPass_custom_framed
  refine ⟨hvals, ?_⟩
  obtain ⟨r, C, fr, _, _, c, hnw, hrun⟩ := native_step
    (realizes_twoPassValPermProg (appendWords wordWords wordWords)
      realizes_rawReadProg realizes_rawWriteProg)
  obtain ⟨x, y, _, hxm, _, hex, hys, _⟩ := hrun 64 (a, (12, 16)) m 30 (by decide) hwf.mem_fits
    (fun i => by fin_cases i <;> decide) hpre hvh
  have hym : y.mem = t.mem := by
    have hst : memoryState fr y = t := by
      rw [hys, clientState_width]
    exact congrArg Memory.State.mem hst
  exact ⟨r, C, c, x, y, hnw, hxm, by simpa only [s₀, Nat.add_zero] using hex, hym⟩

/-- `buildNextPrevMergeProg` boundary test with `oldLen = 0 < newLen = 3`, clearing `next`
and `prev` to zero (`none`) while preserving sentinel `mem 0 = 777`. -/
theorem test_merge_empty_old :
    let e : NextPrevMergeEnv := ⟨1, 1, 1, 4, 8, 11, 3, 4, 0, 3, 8, 4, 3, 64⟩
    let pack3 (a b c : ℕ) := a + b * 2 ^ 8 + c * 2 ^ 16
    let m : ℕ → ℕ := fun addr =>
      if addr = 0 then 777 else if addr = 1 then pack3 10 20 30
      else if addr = 4 then 0 + 1 * 2 ^ 4 + 2 * 2 ^ 8
      else if 8 ≤ addr ∧ addr < 14 then 999 else 0
    let s₀ : Memory.State := ⟨m, 25⟩
    let t := (Memory.spec 0).clientState s₀ (buildNextPrevMergeProg e)
    t.mem 0 = 777 ∧
    (∀ i : Fin 4, readPacked 8 3 64 t.mem i.val = 0 ∧ readPacked 11 3 64 t.mem i.val = 0) := by
  intro e pack3 m s₀ t
  have hwf : Memory.WellFormed 64 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀, m, pack3]
    split_ifs <;> decide⟩
  have hv : NextPrevMergeValid 64 e s₀ :=
    mk_merge_valid 2 2 3 3 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun h => absurd h (Nat.not_lt_zero _)) (fun _ => by decide) (by decide) (by decide)
      (fun h => absurd h (Nat.not_lt_zero _)) (fun _ => by decide)
  let ni0 : Fin 3 → Fin 4 := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  have hft := framedTriple_iff_realization.mp (buildNextPrevMergeProg_framedTriple hwf hv
    (oldKey := Fin.elim0) (newKey := ![10, 20, 30])
    (oldIdx := Fin.elim0) (newIdx := ni0)
    (fun i => i.elim0) (fun i j h => by fin_cases i <;> fin_cases j <;> revert h <;> decide)
    (fun i => i.elim0) (fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (congrArg Fin.val h) (by decide))
    (fun i => i.elim0) (fun b => by fin_cases b <;> decide))
  refine ⟨hft.2.2.1.mem_eq_of_not_mem (by decide) (by
    simp [NextPrevMergeEnv.outReg, NextPrevMergeEnv.nextReg, NextPrevMergeEnv.prevReg, e]), ?_⟩
  obtain ⟨nF, pF, hg, hn_iff, hn_enc, hp_enc⟩ := hft.2.2.2.2
  have hnf : ∀ i, nF i = none := fun i => by
    cases h : nF i with
    | none => rfl
    | some j =>
      obtain ⟨a, _⟩ := (hn_iff i j).mp h
      exact a.elim0
  have hpf : ∀ j, pF j = none := fun j => by
    cases h : pF j with
    | none => rfl
    | some i =>
      obtain ⟨a, _⟩ := (hn_iff i j).mp ((hg.next_iff_prev i j).mpr h)
      exact a.elim0
  intro i
  have h1 := hn_enc i
  have h2 := hp_enc i
  rw [hnf i] at h1
  rw [hpf i] at h2
  exact ⟨h1, h2⟩

/-- `buildNextPrevMergeProg` boundary test with `newLen = 0 < oldLen = 3`, clearing `next`
and `prev` to zero (`none`) while preserving sentinel `mem 0 = 777`. -/
theorem test_merge_empty_new :
    let e : NextPrevMergeEnv := ⟨1, 4, 1, 1, 8, 11, 3, 4, 3, 0, 8, 4, 3, 64⟩
    let pack3 (a b c : ℕ) := a + b * 2 ^ 8 + c * 2 ^ 16
    let m : ℕ → ℕ := fun addr =>
      if addr = 0 then 777 else if addr = 1 then pack3 10 20 30
      else if addr = 4 then 0 + 1 * 2 ^ 4 + 2 * 2 ^ 8
      else if 8 ≤ addr ∧ addr < 14 then 999 else 0
    let s₀ : Memory.State := ⟨m, 25⟩
    let t := (Memory.spec 0).clientState s₀ (buildNextPrevMergeProg e)
    t.mem 0 = 777 ∧
    (∀ i : Fin 4, readPacked 8 3 64 t.mem i.val = 0 ∧ readPacked 11 3 64 t.mem i.val = 0) := by
  intro e pack3 m s₀ t
  have hwf : Memory.WellFormed 64 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀, m, pack3]
    split_ifs <;> decide⟩
  have hv : NextPrevMergeValid 64 e s₀ :=
    mk_merge_valid 3 3 2 2 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => by decide) (fun h => absurd h (Nat.not_lt_zero _)) (by decide) (by decide)
      (fun _ => by decide) (fun h => absurd h (Nat.not_lt_zero _))
  let oi0 : Fin 3 → Fin 4 := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  have hft := framedTriple_iff_realization.mp (buildNextPrevMergeProg_framedTriple hwf hv
    (oldKey := ![10, 20, 30]) (newKey := Fin.elim0) (oldIdx := oi0) (newIdx := Fin.elim0)
    (fun i j h => by fin_cases i <;> fin_cases j <;> revert h <;> decide)
    (fun i => i.elim0)
    (fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (congrArg Fin.val h) (by decide))
    (fun i => i.elim0) (fun b => by fin_cases b <;> decide) (fun j => j.elim0))
  refine ⟨hft.2.2.1.mem_eq_of_not_mem (by decide) (by
    simp [NextPrevMergeEnv.outReg, NextPrevMergeEnv.nextReg, NextPrevMergeEnv.prevReg, e]), ?_⟩
  obtain ⟨nF, pF, hg, hn_iff, hn_enc, hp_enc⟩ := hft.2.2.2.2
  have hnf : ∀ i, nF i = none := fun i => by
    cases h : nF i with
    | none => rfl
    | some j =>
      obtain ⟨_, b, _⟩ := (hn_iff i j).mp h
      exact b.elim0
  have hpf : ∀ j, pF j = none := fun j => by
    cases h : pF j with
    | none => rfl
    | some i =>
      obtain ⟨_, b, _⟩ := (hn_iff i j).mp ((hg.next_iff_prev i j).mpr h)
      exact b.elim0
  intro i
  have h1 := hn_enc i
  have h2 := hp_enc i
  rw [hnf i] at h1
  rw [hpf i] at h2
  exact ⟨h1, h2⟩

private def pipeWriteProg (x : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog Unit := do
  let d ← readPackedGenProg (((x.1.1.2, 0), (4, 64)), x.1.2)
  if d = 0 then Memory.write (x.1.1.1 + 6 + x.1.2) x.2
  else Memory.write (x.1.1.1 + (d - 1)) x.2

private theorem pipe_extract_congr {kb vb kB vB len : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hk : ∀ a ∈ Set.Ico kb (kb + packedWords len kB 64), m₁ a = m₂ a)
    (hv : ∀ a ∈ Set.Ico vb (vb + packedWords len vB 64), m₁ a = m₂ a) :
    extractPairs kb vb kB vB 64 len m₁ = extractPairs kb vb kB vB 64 len m₂ :=
  List.map_congr_left fun _ hi =>
    Prod.ext (readPacked_congr (by decide) hk (List.mem_range.mp hi))
      (readPacked_congr (by decide) hv (List.mem_range.mp hi))

private theorem pipe_sort_stage_old :
    let eOld : RadixSortEnv := ⟨1, 4, 7, 10, 13, 3, 3, 8, 4, 4, 2, 64⟩
    let pack3k (a b c : ℕ) := a + b * 2 ^ 8 + c * 2 ^ 16
    let pack3i (a b c : ℕ) := a + b * 2 ^ 4 + c * 2 ^ 8
    let m₀ : ℕ → ℕ := fun addr =>
      if addr = 0 then 777
      else if addr = 1 then pack3k 30 10 20
      else if addr = 4 then pack3i 2 0 1
      else if addr = 21 then pack3k 20 40 10
      else if addr = 24 then pack3i 4 3 5
      else if 60 ≤ addr ∧ addr < 66 then 500 + (addr - 60)
      else 0
    let s₀ : Memory.State := ⟨m₀, 80⟩
    let s₁ := (Memory.spec 0).clientState s₀ (radixSortEvenProg eOld 1)
    s₁.frontier = 80 ∧ Memory.WellFormed 64 s₁ ∧ Memory.Modifies eOld.workReg s₀ s₁ ∧
    extractPairs 1 4 8 4 64 3 s₁.mem = [(10, 0), (20, 1), (30, 2)] := by
  intro eOld pack3k pack3i m₀ s₀ s₁
  have hwf₀ : Memory.WellFormed 64 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀, m₀, pack3k, pack3i]
    split_ifs <;> first | decide | exact Nat.lt_trans (by omega) (by decide : 600 < 2 ^ 64)⟩
  have hv₁ : RadixSortValid 64 eOld s₀ :=
    mk_radix_valid_seq3 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hft₁ := framedTriple_iff_realization.mp
    (radixSortEvenProg_framedTriple hwf₀ hv₁ (hp := 1) (by decide))
  exact ⟨hft₁.2.2.2.1.1, hft₁.2.2.2.1.2, hft₁.2.2.1, hft₁.2.2.2.2.1.trans (by decide)⟩

private theorem pipe_sort_stage_new {s₁ : Memory.State}
    (hfr₁ : s₁.frontier = 80) (hwf₁ : Memory.WellFormed 64 s₁) :
    let eNew : RadixSortEnv := ⟨21, 24, 27, 30, 33, 3, 3, 8, 4, 4, 2, 64⟩
    let s₂ := (Memory.spec 0).clientState s₁ (radixSortEvenProg eNew 1)
    s₂.frontier = 80 ∧ Memory.WellFormed 64 s₂ ∧ Memory.Modifies eNew.workReg s₁ s₂ ∧
    extractPairs 21 24 8 4 64 3 s₂.mem =
      radixSortPasses 4 2 (extractPairs 21 24 8 4 64 3 s₁.mem) := by
  intro eNew s₂
  have hv₂ : RadixSortValid 64 eNew s₁ :=
    mk_radix_valid 3 3 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (by
        rw [hfr₁]
        decide)
      (by
        rw [hfr₁]
        decide)
      (fun _ => by
        rw [hfr₁]
        decide)
      (fun _ => by
        rw [hfr₁]
        decide)
      (by
        rw [hfr₁]
        decide)
      (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (by decide)
      (Or.inr (by decide)) (Or.inr (by decide)) (by decide) (Or.inr (by decide))
      (Or.inr (by decide)) (Or.inr (by decide))
  have hft₂ := framedTriple_iff_realization.mp
    (radixSortEvenProg_framedTriple hwf₁ hv₂ (hp := 1) (by decide))
  exact ⟨hft₂.2.2.2.1.1.trans hfr₁, hft₂.2.2.2.1.2, hft₂.2.2.1, hft₂.2.2.2.2.1⟩

private theorem pipe_not_work {a : ℕ} (h : a < 20) :
    a ∉ (⟨21, 24, 27, 30, 33, 3, 3, 8, 4, 4, 2, 64⟩ : RadixSortEnv).workReg := by
  have hwK : packedWords 3 8 64 = 3 := by decide
  have hwV : packedWords 3 4 64 = 3 := by decide
  simp only [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
    RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg,
    hwK, hwV, show (0 : ℕ) < 4 by decide, ↓reduceIte, Set.mem_union, Set.mem_Ico]
  omega

private theorem pipe_not_old_work {a : ℕ} (h : 20 ≤ a) :
    a ∉ (⟨1, 4, 7, 10, 13, 3, 3, 8, 4, 4, 2, 64⟩ : RadixSortEnv).workReg := by
  have hwK : packedWords 3 8 64 = 3 := by decide
  have hwV : packedWords 3 4 64 = 3 := by decide
  simp only [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
    RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg,
    hwK, hwV, show (0 : ℕ) < 4 by decide, ↓reduceIte, Set.mem_union, Set.mem_Ico]
  omega

private theorem pipe_sort_stages :
    let eOld : RadixSortEnv := ⟨1, 4, 7, 10, 13, 3, 3, 8, 4, 4, 2, 64⟩
    let eNew : RadixSortEnv := ⟨21, 24, 27, 30, 33, 3, 3, 8, 4, 4, 2, 64⟩
    let pack3k (a b c : ℕ) := a + b * 2 ^ 8 + c * 2 ^ 16
    let pack3i (a b c : ℕ) := a + b * 2 ^ 4 + c * 2 ^ 8
    let m₀ : ℕ → ℕ := fun addr =>
      if addr = 0 then 777
      else if addr = 1 then pack3k 30 10 20
      else if addr = 4 then pack3i 2 0 1
      else if addr = 21 then pack3k 20 40 10
      else if addr = 24 then pack3i 4 3 5
      else if 60 ≤ addr ∧ addr < 66 then 500 + (addr - 60)
      else 0
    let s₀ : Memory.State := ⟨m₀, 80⟩
    let s₁ := (Memory.spec 0).clientState s₀ (radixSortEvenProg eOld 1)
    let s₂ := (Memory.spec 0).clientState s₁ (radixSortEvenProg eNew 1)
    s₂.frontier = 80 ∧ Memory.WellFormed 64 s₂ ∧ s₂.mem 0 = 777 ∧
    (∀ addr, 60 ≤ addr ∧ addr < 66 → s₂.mem addr = 500 + (addr - 60)) ∧
    extractPairs 1 4 8 4 64 3 s₂.mem = [(10, 0), (20, 1), (30, 2)] ∧
    extractPairs 21 24 8 4 64 3 s₂.mem = [(10, 5), (20, 4), (40, 3)] := by
  intro eOld eNew pack3k pack3i m₀ s₀ s₁ s₂
  obtain ⟨hfr₁, hwf₁, hmod₁, hs₁_ext⟩ := pipe_sort_stage_old
  obtain ⟨hfr₂, hwf₂, hmod₂, hs₂_pass⟩ := pipe_sort_stage_new hfr₁ hwf₁
  have hwK : packedWords 3 8 64 = 3 := by decide
  have hwV : packedWords 3 4 64 = 3 := by decide
  have hpres₁ (a : ℕ) (h₁ : 20 ≤ a) (h₂ : a < 80) : s₁.mem a = m₀ a :=
    hmod₁.mem_eq_of_not_mem h₂ (pipe_not_old_work h₁)
  have hpres₂ (a : ℕ) (h₁ : a < 20) : s₂.mem a = s₁.mem a :=
    hmod₂.mem_eq_of_not_mem (hfr₁.symm ▸ by omega) (pipe_not_work h₁)
  have hs₁_new : extractPairs 21 24 8 4 64 3 s₁.mem = [(20, 4), (40, 3), (10, 5)] := by
    rw [pipe_extract_congr
      (fun a ha => hpres₁ a (Nat.le_trans (by decide) ha.1) (Nat.lt_trans (hwK ▸ ha.2) (by decide)))
      (fun a ha => hpres₁ a (Nat.le_trans (by decide) ha.1)
        (Nat.lt_trans (hwV ▸ ha.2) (by decide)))]
    decide
  refine ⟨hfr₂, hwf₂,
    (hpres₂ 0 (by decide)).trans (hmod₁.mem_eq_of_not_mem (by decide) (by
      simp [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
        RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg])),
    fun addr h => ?_, ?_, ?_⟩
  · rw [hmod₂.mem_eq_of_not_mem (hfr₁.symm ▸ by omega) (by
      simp [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
        RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg,
        hwK, hwV]
      omega), hpres₁ addr (by omega) (by omega)]
    dsimp only [m₀]
    split_ifs <;> omega
  · rw [← hs₁_ext]
    exact pipe_extract_congr
      (fun a ha => hpres₂ a (Nat.lt_trans (hwK ▸ ha.2) (by decide)))
      (fun a ha => hpres₂ a (Nat.lt_trans (hwV ▸ ha.2) (by decide)))
  · rw [hs₂_pass, hs₁_new]
    decide

private theorem pipe_write_hw_ft {nF : Fin 6 → Option (Fin 6)}
    (hninj : ∀ i j : Fin 6, nF i = some j → ∀ i' : Fin 6, i' ≠ i → nF i' ≠ some j)
    {t : Memory.State} (i : Fin 6) (v : ℕ)
    (htfr : t.frontier = 80) (hwt : Memory.WellFormed 64 t) (henc : EncPtrs 40 4 64 6 nF t.mem)
    (hv : Fits 64 v) :
    let target := match nF i with | some j => j.val | none => 6 + i.val
    Memory.FramedTriple 64 t (Memory.write (60 + target) v) 1 (Set.Ico 60 72) fun _ t' =>
      (t'.frontier = t.frontier ∧ Memory.WellFormed 64 t') ∧
      (t'.frontier = 80 ∧ Memory.WellFormed 64 t' ∧ EncPtrs 40 4 64 6 nF t'.mem) ∧
      t'.mem (60 + target) = v ∧
      (∀ j ≠ i, t'.mem (60 + match nF j with | some q => q.val | none => 6 + j.val) =
        t.mem (60 + match nF j with | some q => q.val | none => 6 + j.val)) ∧
      (∀ j, nF i ≠ some j → t'.mem (60 + j.val) = t.mem (60 + j.val)) := by
  intro target
  have hmem_t : 60 + target ∈ Set.Ico 60 72 := ⟨Nat.le_add_right _ _, by
    cases hni : nF i with
    | none =>
      rw [show target = 6 + i.val from by simp [target, hni]]
      exact Nat.add_lt_add_left (Nat.add_lt_add_left i.isLt 6) 60
    | some q =>
      rw [show target = q.val from by simp [target, hni]]
      exact Nat.add_lt_add_left (Nat.lt_trans q.isLt (by decide : 6 < 12)) 60⟩
  refine Memory.FramedTriple.write (htfr.symm ▸ hmem_t.2.trans (by decide)) hv hmem_t ?_
  have hwf_upd : Memory.WellFormed 64
      { mem := Function.update t.mem (60 + target) v, frontier := t.frontier } :=
    ⟨hwt.frontier_fits, fun x => by
      by_cases hx : x = 60 + target
      · subst hx
        simpa using hv
      · simp [Function.update_of_ne hx, hwt.mem_fits x]⟩
  refine ⟨⟨rfl, hwf_upd⟩, ⟨htfr, hwf_upd, fun j => ?_⟩,
    Function.update_self _ _ _, fun j hj => ?_, fun j hj => ?_⟩
  · rw [← henc j]
    refine readPacked_congr (by decide) (fun x hx => ?_) j.isLt
    have hp : packedWords 6 4 64 = 3 := by decide
    simp only [hp] at hx
    exact Function.update_of_ne (by omega) _ _
  · have hne : 60 + (match nF j with | some q => q.val | none => 6 + j.val) ≠ 60 + target := by
      dsimp only [target]
      cases hi : nF i <;> cases hnj : nF j <;> simp_all only [ne_eq, Nat.add_left_cancel_iff]
      · exact Fin.val_ne_of_ne hj
      · omega
      · omega
      · exact fun heq => absurd (Fin.ext heq) (hninj i _ hi j hj ∘ (· ▸ hnj))
    simp only [Function.update_of_ne hne]
  · have hne : 60 + j.val ≠ 60 + target := by
      dsimp only [target]
      cases hi : nF i with
      | none =>
        dsimp only
        exact fun h => Nat.not_lt.mpr (Nat.le_add_right 6 i.val) (Nat.add_left_cancel h ▸ j.isLt)
      | some q =>
        dsimp only
        exact fun heq => hj (hi ▸ congrArg some (Fin.ext (by omega)))
    simp only [Function.update_of_ne hne]

private theorem pipe_write_spec {nF : Fin 6 → Option (Fin 6)}
    (hninj : ∀ i j : Fin 6, nF i = some j → ∀ i' : Fin 6, i' ≠ i → nF i' ≠ some j)
    {t : Memory.State} (i : Fin 6) (v : ℕ)
    (htfr : t.frontier = 80) (hwt : Memory.WellFormed 64 t) (henc : EncPtrs 40 4 64 6 nF t.mem)
    (hv : Fits 64 v) :
    Memory.FramedTriple 64 t (pipeWriteProg (((60, 40), i.val), v)) 4 (Set.Ico 60 72) fun _ t' =>
      (t'.frontier = t.frontier ∧ Memory.WellFormed 64 t') ∧
      (t'.frontier = 80 ∧ Memory.WellFormed 64 t' ∧ EncPtrs 40 4 64 6 nF t'.mem) ∧
      t'.mem (60 + match nF i with | some j => j.val | none => 6 + i.val) = v ∧
      (∀ j ≠ i, t'.mem (60 + match nF j with | some q => q.val | none => 6 + j.val) =
        t.mem (60 + match nF j with | some q => q.val | none => 6 + j.val)) ∧
      (∀ j, nF i ≠ some j → t'.mem (60 + j.val) = t.mem (60 + j.val)) := by
  have hd_ft := (framedTriple_readPackedGen (base := 40) (offset := 0) (k := 4) (w := 64)
    (s := t) (N := 6) (idx := i.val) (by decide) i.isLt (by
      rw [htfr]
      decide)).mono le_rfl
    fun r t' h => by simpa only [Nat.add_zero] using h
  have hw_ft := pipe_write_hw_ft hninj i v htfr hwt henc hv
  unfold pipeWriteProg
  dsimp only
  refine (hd_ft.call (c₂ := 1) (Set.empty_subset _) fun d t' ⟨hd_r, ht'⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  subst t'
  rw [hd_r, henc i]
  cases hi : nF i with
  | none =>
    rw [show 66 + i.val = 60 + (6 + i.val) from Nat.add_assoc 60 6 i.val]
    simpa [hi] using hw_ft
  | some q =>
    simpa [hi] using hw_ft

private theorem pipe_reloc_spec {nF : Fin 6 → Option (Fin 6)}
    (hninj : ∀ i j : Fin 6, nF i = some j → ∀ i' : Fin 6, i' ≠ i → nF i' ≠ some j) :
    SlotRelocSpec rawReadProg pipeWriteProg (fun _ _ _ => True) (fun _ _ _ => True)
      64 ⟨40, 43, 46, 3, 6, 4, 64⟩ (60, 40) nF (Set.Ico 60 72)
      (fun t => t.frontier = 80 ∧ Memory.WellFormed 64 t ∧ EncPtrs 40 4 64 6 nF t.mem)
      (fun v => Fits 64 v) (fun i t => t.mem (60 + i.val))
      (fun i t => t.mem (60 + match nF i with
        | some j => j.val | none => 6 + i.val)) 1 4 := by
  have hp : packedWords 6 4 64 = 3 := by decide
  refine ⟨by
      simp only [ValPermArrays.arrReg, ValPermArrays.nextReg, ValPermArrays.prevReg,
        ValPermArrays.doneReg, ValPermArrays.ptrReg, hp]
      exact Set.disjoint_union_right.mpr
        ⟨Set.disjoint_union_right.mpr ⟨ico_disj (by decide), ico_disj (by decide)⟩,
         ico_disj (by decide)⟩, ?_, ?_, ?_⟩
  · intro t t' ⟨htfr, _, henc⟩ hwt' ht'fr hmod
    have hd_s : Disjoint (ValPermArrays.doneReg ⟨40, 43, 46, 3, 6, 4, 64⟩) (Set.Ico 60 72) := by
      simp only [ValPermArrays.doneReg]
      exact ico_disj (by decide)
    have hd_n : Disjoint (ValPermArrays.doneReg ⟨40, 43, 46, 3, 6, 4, 64⟩) (Set.Ico 40 43) := by
      simp only [ValPermArrays.doneReg]
      exact ico_disj (by decide)
    refine ⟨⟨ht'fr.trans htfr, hwt', fun j => ?_⟩, fun i => ?_, fun i => ?_⟩
    · rw [← henc j]
      refine readPacked_congr (by decide) (fun x hx => hmod.mem_eq_of_disjoint hd_n
        (by
          rw [htfr]
          simp only [hp] at hx
          exact (Set.mem_Ico.mp hx).2.trans (by decide))
        (by simpa [hp] using hx)) j.isLt
    · have hi6 : i.val < 6 := by
        dsimp only
        exact i.isLt
      refine hmod.mem_eq_of_disjoint hd_s (by
        rw [htfr]
        omega) ⟨Nat.le_add_right _ _, by omega⟩
    · have hi6 : i.val < 6 := (i.isLt : i.val < 6)
      have hi_lt : 60 + (match nF i with | some j => j.val | none => 6 + i.val) < 72 := by
        cases nF i with
        | none =>
          simp only
          omega
        | some j =>
          have hj6 : j.val < 6 := (j.isLt : j.val < 6)
          simp only
          omega
      exact hmod.mem_eq_of_disjoint hd_s (by
        rw [htfr]
        omega) ⟨Nat.le_add_right _ _, hi_lt⟩
  · intro t i ⟨htfr, _, _⟩ _
    have hi6 : i.val < 6 := (i.isLt : i.val < 6)
    exact ⟨trivial, Memory.FramedTriple.read (by
      dsimp only
      rw [htfr]
      omega) ⟨rfl, rfl⟩⟩
  · intro t i v ⟨htfr, hwt, henc⟩ _ hv
    exact ⟨trivial, pipe_write_spec hninj i v htfr hwt henc hv⟩

private theorem pipe_merge_framed {s₂ : Memory.State}
    (hfr₂ : s₂.frontier = 80) (hwf₂ : Memory.WellFormed 64 s₂)
    (hold₂ : extractPairs 1 4 8 4 64 3 s₂.mem = [(10, 0), (20, 1), (30, 2)])
    (hnew₂ : extractPairs 21 24 8 4 64 3 s₂.mem = [(10, 5), (20, 4), (40, 3)]) :
    let me : NextPrevMergeEnv := ⟨1, 4, 21, 24, 40, 43, 3, 6, 3, 3, 8, 4, 4, 64⟩
    let s₃ := (Memory.spec 0).clientState s₂ (buildNextPrevMergeProg me)
    NextPrevMergeValid 64 me s₂ ∧
    (∀ a < 3, readPacked 4 4 64 s₂.mem a < 6) ∧ (∀ b < 3, readPacked 24 4 64 s₂.mem b < 6) ∧
    (Memory.spec 64).ValidHistory s₂ ((Memory.spec 64).clientHistory s₂
      (buildNextPrevMergeProg me)) ∧
    s₃.frontier = 80 ∧ Memory.WellFormed 64 s₃ ∧ Memory.Modifies me.outReg s₂ s₃ ∧
    ∃ nF pF, ValPermGraph 6 nF pF ∧ nF 0 = some 5 ∧ nF 1 = some 4 ∧ nF 2 = none ∧
      EncPtrs 40 4 64 6 nF s₃.mem ∧ EncPtrs 43 4 64 6 pF s₃.mem := by
  intro me s₃
  have hv_m : NextPrevMergeValid 64 me s₂ :=
    mk_merge_valid 3 3 3 3 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => hfr₂.symm ▸ by decide) (fun _ => hfr₂.symm ▸ by decide)
      (hfr₂.symm ▸ by decide) (by decide) (fun _ => by decide) (fun _ => by decide)
  let ok : Fin 3 → ℕ := ![10, 20, 30]
  let nk : Fin 3 → ℕ := ![10, 20, 40]
  let oi : Fin 3 → Fin 6 := ![0, 1, 2]
  let ni : Fin 3 → Fin 6 := ![5, 4, 3]
  have hok : ∀ i : Fin 3, readPacked 1 8 64 s₂.mem i.val = ok i ∧
      readPacked 4 4 64 s₂.mem i.val = (oi i).val := fun i => by
    have := congrArg (·[i.val]?) hold₂
    fin_cases i <;> simpa [extractPairs, ok, oi] using this
  have hnk : ∀ j : Fin 3, readPacked 21 8 64 s₂.mem j.val = nk j ∧
      readPacked 24 4 64 s₂.mem j.val = (ni j).val := fun j => by
    have := congrArg (·[j.val]?) hnew₂
    fin_cases j <;> simpa [extractPairs, nk, ni] using this
  have hft_m := framedTriple_iff_realization.mp (buildNextPrevMergeProg_framedTriple hwf₂ hv_m
    (fun i j h => by fin_cases i <;> fin_cases j <;> revert h <;> decide)
    (fun i j h => by fin_cases i <;> fin_cases j <;> revert h <;> decide)
    (fun i j h => by fin_cases i <;> fin_cases j <;> revert h <;> decide)
    (fun i j h => by fin_cases i <;> fin_cases j <;> revert h <;> decide) hok hnk)
  obtain ⟨nF, pF, hg, hn_iff, hn_enc, hp_enc⟩ := hft_m.2.2.2.2
  have hn2 : nF 2 = none := by
    cases h : nF 2 with | none => rfl | some j =>
      obtain ⟨b₁, b₂, h1, _, h3⟩ := (hn_iff 2 j).mp h
      fin_cases b₁ <;> fin_cases b₂ <;> simp [oi, ok, nk] at h1 h3
  refine ⟨hv_m, fun a ha => (hok ⟨a, ha⟩).2 ▸ (oi ⟨a, ha⟩).isLt,
    fun b hb => (hnk ⟨b, hb⟩).2 ▸ (ni ⟨b, hb⟩).isLt, hft_m.1,
    hft_m.2.2.2.1.1.trans hfr₂, hft_m.2.2.2.1.2, hft_m.2.2.1, nF, pF, hg,
    (hn_iff 0 5).mpr ⟨0, 0, rfl, rfl, rfl⟩, (hn_iff 1 4).mpr ⟨1, 1, rfl, rfl, rfl⟩,
    hn2, hn_enc, hp_enc⟩

private theorem pipe_merge_stage {s₂ : Memory.State}
    (hfr₂ : s₂.frontier = 80) (hwf₂ : Memory.WellFormed 64 s₂)
    (hold₂ : extractPairs 1 4 8 4 64 3 s₂.mem = [(10, 0), (20, 1), (30, 2)])
    (hnew₂ : extractPairs 21 24 8 4 64 3 s₂.mem = [(10, 5), (20, 4), (40, 3)]) :
    let me : NextPrevMergeEnv := ⟨1, 4, 21, 24, 40, 43, 3, 6, 3, 3, 8, 4, 4, 64⟩
    let s₃ := (Memory.spec 0).clientState s₂ (buildNextPrevMergeProg me)
    s₃.frontier = 80 ∧ Memory.WellFormed 64 s₃ ∧ Memory.Modifies me.outReg s₂ s₃ ∧
    (∃ nF pF, ValPermGraph 6 nF pF ∧ nF 0 = some 5 ∧ nF 1 = some 4 ∧ nF 2 = none ∧
      EncPtrs 40 4 64 6 nF s₃.mem ∧ EncPtrs 43 4 64 6 pF s₃.mem) ∧
    ∃ (r C : ℕ) (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = s₂.mem ∧
      ExecWithin 64 c x y (C * (memoryCost (buildNextPrevMergeProg me) s₂ + 1)) ∧
      y.mem = s₃.mem := by
  intro me s₃
  obtain ⟨hv_m, hio, hin, hvh, hfr₃, hwf₃, hmod₂₃, nF, pF, hg, hn0, hn1, hn2, hn_enc, hp_enc⟩ :=
    pipe_merge_framed hfr₂ hwf₂ hold₂ hnew₂
  obtain ⟨r, C, fr, _, _, c, hnw, hrun⟩ := runNativeShared realizes_buildNextPrevMergeProg
  obtain ⟨x, y, _, _, hx, hex, hys, _⟩ := hrun 64 me s₂
    (fun i => by fin_cases i <;> decide) hwf₂ ⟨hv_m, hio, hin⟩ hvh
  have hys_eq : memoryState fr y = s₃ := by
    rw [hys, clientState_width]
  exact ⟨hfr₃, hwf₃, hmod₂₃, ⟨nF, pF, hg, hn0, hn1, hn2, hn_enc, hp_enc⟩, r, C, c, x, y, hnw,
    congrArg Memory.State.mem hx, hex, congrArg Memory.State.mem hys_eq⟩

private theorem pipe_valPerm_stage {s₂ s₃ : Memory.State}
    (hfr₂ : s₂.frontier = 80) (hfr₃ : s₃.frontier = 80) (hwf₃ : Memory.WellFormed 64 s₃)
    (hmod₂₃ : Memory.Modifies
      (NextPrevMergeEnv.outReg ⟨1, 4, 21, 24, 40, 43, 3, 6, 3, 3, 8, 4, 4, 64⟩) s₂ s₃)
    (hv60 : ∀ addr, 60 ≤ addr ∧ addr < 66 → s₂.mem addr = 500 + (addr - 60))
    {nF pF : Fin 6 → Option (Fin 6)} (hg : ValPermGraph 6 nF pF)
    (hn_enc : EncPtrs 40 4 64 6 nF s₃.mem) (hp_enc : EncPtrs 43 4 64 6 pF s₃.mem)
    (hn0 : nF 0 = some 5) (hn1 : nF 1 = some 4) (hn2 : nF 2 = none) :
    let a : ValPermArrays := ⟨40, 43, 46, 3, 6, 4, 64⟩
    let s₄ := (Memory.spec 0).clientState s₃
      (twoPassValPermProg rawReadProg pipeWriteProg (a, (60, 40)))
    readPacked 40 4 64 s₃.mem 0 = 6 ∧ readPacked 40 4 64 s₃.mem 1 = 5 ∧
    readPacked 40 4 64 s₃.mem 2 = 0 ∧
    s₄.mem 65 = 500 ∧ s₄.mem 64 = 501 ∧ s₄.mem 68 = 502 := by
  intro a s₄
  let me : NextPrevMergeEnv := ⟨1, 4, 21, 24, 40, 43, 3, 6, 3, 3, 8, 4, 4, 64⟩
  have ha_v : ValPermArraysValid 64 a nF pF s₃ :=
    mk_valPerm_valid 3 rfl (by decide) (by decide) (by decide) (by decide)
      (hfr₃.symm ▸ by decide) (hfr₃.symm ▸ by decide) (hfr₃.symm ▸ by decide)
      (by decide) (by decide) hn_enc hp_enc
  have hs_r := pipe_reloc_spec fun i j hij i' hi' h' =>
    hi' (Option.some.inj (((hg.next_iff_prev i j).mp hij).symm.trans
      ((hg.next_iff_prev i' j).mp h'))).symm
  have hmem_pres (addr : ℕ) (hlt : addr < 80) (hout : addr ∉ me.outReg) :
      s₃.mem addr = s₂.mem addr :=
    hmod₂₃.mem_eq_of_disjoint (Set.disjoint_singleton_right.mpr hout) (hfr₂.symm ▸ hlt) rfl
  have hft_v := twoPassValPermProg_framedTriple hwf₃ ha_v hg ⟨hfr₃, hwf₃, hn_enc⟩
    (fun j => by
      have hj6 : j.val < 6 := j.isLt
      rw [hmem_pres (60 + j.val) (by omega) (by
        simp [NextPrevMergeEnv.outReg, NextPrevMergeEnv.nextReg, NextPrevMergeEnv.prevReg, me]
        omega), hv60 _ ⟨by omega, by omega⟩]
      exact Nat.lt_trans (by omega) (by decide : 600 < 2 ^ 64)) hs_r
  have hreal_v := framedTriple_iff_realization.mp hft_v.2
  have hrel (i : Fin 6) (hi3 : i.val < 3) :
      s₄.mem (60 + match nF i with | some j => j.val | none => 6 + i.val) = 500 + i.val := by
    rw [hreal_v.2.2.2.2.2 i, hmem_pres (60 + i.val) (by omega) (by
      simp [NextPrevMergeEnv.outReg, NextPrevMergeEnv.nextReg, NextPrevMergeEnv.prevReg, me]
      omega), hv60 (60 + i.val) ⟨by omega, by omega⟩]
    omega
  exact ⟨(hn_enc 0).trans (congrArg (Option.elim · 0 (·.val + 1)) hn0),
    (hn_enc 1).trans (congrArg (Option.elim · 0 (·.val + 1)) hn1),
    (hn_enc 2).trans (congrArg (Option.elim · 0 (·.val + 1)) hn2),
    by
      have r0 := hrel 0 (by decide)
      rw [hn0] at r0
      exact r0,
    by
      have r1 := hrel 1 (by decide)
      rw [hn1] at r1
      exact r1,
    by
      have r2 := hrel 2 (by decide)
      rw [hn2] at r2
      exact r2⟩

/-- End-to-end Word-RAM pipeline: sort old and new `(key, slotIdx)` pairs with
`radixSortEvenProg`, link matching keys via `buildNextPrevMergeProg` (`oldLen = 3 < len = 6`),
and relocate matched payloads along `next`/`prev` via `twoPassValPermProg`, plus a native
`ExecWithin 64` witness for `realizes_buildNextPrevMergeProg`. -/
theorem test_pipeline_sort_merge_valPerm :
    let eOld : RadixSortEnv := ⟨1, 4, 7, 10, 13, 3, 3, 8, 4, 4, 2, 64⟩
    let eNew : RadixSortEnv := ⟨21, 24, 27, 30, 33, 3, 3, 8, 4, 4, 2, 64⟩
    let pack3k (a b c : ℕ) := a + b * 2 ^ 8 + c * 2 ^ 16
    let pack3i (a b c : ℕ) := a + b * 2 ^ 4 + c * 2 ^ 8
    let m₀ : ℕ → ℕ := fun addr =>
      if addr = 0 then 777
      else if addr = 1 then pack3k 30 10 20
      else if addr = 4 then pack3i 2 0 1
      else if addr = 21 then pack3k 20 40 10
      else if addr = 24 then pack3i 4 3 5
      else if 60 ≤ addr ∧ addr < 66 then 500 + (addr - 60)
      else 0
    let s₀ : Memory.State := ⟨m₀, 80⟩
    let s₁ := (Memory.spec 0).clientState s₀ (radixSortEvenProg eOld 1)
    let s₂ := (Memory.spec 0).clientState s₁ (radixSortEvenProg eNew 1)
    let me : NextPrevMergeEnv := ⟨1, 4, 21, 24, 40, 43, 3, 6, 3, 3, 8, 4, 4, 64⟩
    let s₃ := (Memory.spec 0).clientState s₂ (buildNextPrevMergeProg me)
    let a : ValPermArrays := ⟨40, 43, 46, 3, 6, 4, 64⟩
    let s₄ := (Memory.spec 0).clientState s₃
      (twoPassValPermProg rawReadProg pipeWriteProg (a, (60, 40)))
    s₃.mem 0 = 777 ∧
    readPacked 40 4 64 s₃.mem 0 = 6 ∧ readPacked 40 4 64 s₃.mem 1 = 5 ∧
    readPacked 40 4 64 s₃.mem 2 = 0 ∧
    s₄.mem 65 = 500 ∧ s₄.mem 64 = 501 ∧ s₄.mem 68 = 502 ∧
    ∃ (r C : ℕ) (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = s₂.mem ∧
      ExecWithin 64 c x y (C * (memoryCost (buildNextPrevMergeProg me) s₂ + 1)) ∧
      y.mem = s₃.mem := by
  intro eOld eNew pack3k pack3i m₀ s₀ s₁ s₂ me s₃ a s₄
  obtain ⟨hfr₂, hwf₂, hm₀₂, hv60, hold₂, hnew₂⟩ := pipe_sort_stages
  obtain ⟨hfr₃, hwf₃, hmod₂₃, ⟨nF, pF, hg, hn0, hn1, hn2, hn_enc, hp_enc⟩,
    r, C, c, x, y, hnw, hxm, hex, hym⟩ := pipe_merge_stage hfr₂ hwf₂ hold₂ hnew₂
  obtain ⟨he0, he1, he2, hs0, hs1, hs2⟩ :=
    pipe_valPerm_stage hfr₂ hfr₃ hwf₃ hmod₂₃ hv60 hg hn_enc hp_enc hn0 hn1 hn2
  refine ⟨(hmod₂₃.mem_eq_of_disjoint (Set.disjoint_singleton_right.mpr (by
      simp [NextPrevMergeEnv.outReg, NextPrevMergeEnv.nextReg, NextPrevMergeEnv.prevReg]))
      (hfr₂.symm ▸ by decide) rfl).trans hm₀₂,
    he0, he1, he2, hs0, hs1, hs2, r, C, c, x, y, hnw, hxm, hex, hym⟩

end CslibFrontierTests.DataStructure.WordRAMRadixValPerm
