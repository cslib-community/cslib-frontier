/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.KickTree.Metadata
public import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.RadixFreeTree.Layout
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# Least Free-Slot and Aligned-Range Search for Height-5 `B`-ary `RadixFreeTree`

This module implements and verifies the deterministic `O(nodeChunks)` Word-RAM search routines
`freeTreeFindGenProg` and `freeTreeFindInRangeGenProg` over
`Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree.Layout` and
`ResizableSuccinct.readBitSliceGenProg`.

## Main definitions

* `freeTreeFindAtGenProg`, `freeTreeFindGenProg`: recursive height-`h` and height-`5`
  deterministic `O(nodeChunks)` least free-slot lookup programs (`p.B ^ 6` if full).
* `freeTreeFindInRangeGenProg`: deterministic `O(nodeChunks)` aligned-bin free-slot search
  (`binSz = 0` searches the whole tree via `freeTreeFindGenProg`; `0 < binSz ≤ p.frp.b` scans the
  aligned bin of `hintSlot` via `readBitSliceGenProg` and `lookupFirstZeroSliceProg`).

## Main results

* `freeSlotTree_findFree?_eq_fin_find?`: equivalence between `FreeSlotTree.findFree?` and
  `Fin.find?` over `FreeSlotTree.isFree`.
* `realizesBounded_freeTreeFindAt`, `realizesBounded_freeTreeFindGen`,
  `realizesBounded_freeTreeFindInRangeGen`: `RealizesBounded .exact` (`¬ReadsWidth`) certificates.
* `framedTriple_freeTreeFindGen`, `framedTriple_freeTreeFindInRangeGen`,
  `freeTreeFindGenProg_spec`, `freeTreeFindInRangeGenProg_spec`: `Memory.FramedTriple` and pure
  functional correctness specifications.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

/-! ## Section 1: Pure `FreeSlotTree.findFree?` and `Fin.find?` Equivalence -/

private theorem head?_positions_le {B : ℕ} (f : Fin B → Bool) {c r : Fin B}
    (hd : (BitString.positions f).head? = some c) (hr : f r = true) : c.val ≤ r.val := by
  have hm := BitString.mem_positions.mpr hr
  have hp := BitString.pairwise_positions f
  cases hps : BitString.positions f with
  | nil =>
    rw [hps] at hd
    cases hd
  | cons a l =>
    rw [hps, List.head?_cons, Option.some.injEq] at hd
    subst hd
    rw [hps] at hm hp
    rcases List.mem_cons.mp hm with heq | hl
    · exact (congrArg Fin.val heq).symm.le
    · exact (Fin.lt_def.mp ((List.pairwise_cons.mp hp).1 _ hl)).le

private theorem freeSlotTree_findFree?_le {B : ℕ} :
    ∀ {h : ℕ} (t : FreeSlotTree B h), t.Valid →
      ∀ {i₀ j : ℕ}, t.findFree? = some i₀ → t.isFree j = true → i₀ ≤ j
  | 0, .leaf freeBits, _, i₀, j, hf, hj => by
    dsimp only [FreeSlotTree.findFree?, FreeSlotTree.isFree] at hf hj
    split_ifs at hj with hjB
    cases hd : (BitString.positions freeBits).head? with
    | none =>
      rw [hd] at hf
      cases hf
    | some c =>
      rw [hd, Option.some.injEq] at hf
      subst hf
      exact head?_positions_le freeBits hd hj
  | h + 1, .node _ summary children, hv, i₀, j, hf, hj => by
    rw [FreeSlotTree.findFree?] at hf
    rw [FreeSlotTree.isFree] at hj
    dsimp only at hj
    split_ifs at hj with hpos hjc
    cases hd : (BitString.positions summary).head? with
    | none =>
      rw [hd] at hf
      cases hf
    | some c =>
      rw [hd] at hf
      dsimp only at hf
      cases hc : (children c).findFree? with
      | none =>
        rw [hc] at hf
        cases hf
      | some off =>
        rw [hc, Option.some.injEq] at hf
        subst hf
        set cj : Fin B := ⟨j / B ^ (h + 1), hjc⟩
        have hhas := (FreeSlotTree.hasFree_iff_exists_isFree (children cj) (hv.1 cj)).mpr
          ⟨j % B ^ (h + 1), hj⟩
        have hc_le := head?_positions_le summary hd ((hv.2 cj).trans hhas)
        have hj_eq : cj.val * B ^ (h + 1) + j % B ^ (h + 1) = j := by
          dsimp only [cj]
          rw [Nat.mul_comm, Nat.div_add_mod]
        rcases lt_or_eq_of_le hc_le with hlt | heq
        · have hoff := FreeSlotTree.isFree_lt (children c) off
            (FreeSlotTree.findFree?_sound (children c) (hv.1 c) hc)
          have hlt1 : c.val * B ^ (h + 1) + off < (c.val + 1) * B ^ (h + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
            exact Nat.add_lt_add_left hoff _
          have hlt2 : (c.val + 1) * B ^ (h + 1) ≤ cj.val * B ^ (h + 1) :=
            Nat.mul_le_mul_right _ hlt
          exact (hlt1.trans_le hlt2).le.trans (Nat.le.intro hj_eq)
        · have hfeq : cj = c := Fin.ext heq.symm
          subst hfeq
          have hoff_le := freeSlotTree_findFree?_le (children cj) (hv.1 cj) hc hj
          omega

/-- Equivalence between `FreeSlotTree.findFree?` and `Fin.find?` over `isFree`. -/
theorem freeSlotTree_findFree?_eq_fin_find? {B h : ℕ} {t : FreeSlotTree B h}
    (hv : t.Valid) :
    t.findFree? = (Fin.find? fun r : Fin (B ^ (h + 1)) => t.isFree r.val).map Fin.val := by
  cases hf : t.findFree? with
  | none =>
    symm
    rw [Option.map_eq_none_iff, Fin.find?_eq_none_iff]
    intro r
    cases his : t.isFree r.val with
    | false => rfl
    | true =>
      have hhas := (FreeSlotTree.hasFree_iff_exists_isFree t hv).mpr ⟨r.val, his⟩
      obtain ⟨i, hi⟩ := FreeSlotTree.findFree?_complete t hv hhas
      rw [hf] at hi
      cases hi
  | some i₀ =>
    have his₀ := FreeSlotTree.findFree?_sound t hv hf
    have hi₀_lt := FreeSlotTree.isFree_lt t i₀ his₀
    have hmin : ∀ r' : Fin (B ^ (h + 1)), r' < ⟨i₀, hi₀_lt⟩ → t.isFree r'.val = false := by
      intro r' hr'
      by_contra hnt
      have hle := freeSlotTree_findFree?_le t hv hf (Bool.eq_true_of_not_eq_false hnt)
      exact absurd hle (not_le.mpr (Fin.lt_def.mp hr'))
    cases hfin : Fin.find? (fun r : Fin (B ^ (h + 1)) => t.isFree r.val) with
    | none =>
      have hn := Fin.find?_eq_none_iff.mp hfin ⟨i₀, hi₀_lt⟩
      rw [his₀] at hn
      cases hn
    | some r₁ =>
      obtain ⟨hr₁_tr, hr₁_min⟩ := Fin.mem_find?_iff.mp (Option.mem_def.mpr hfin)
      have h1 : ¬(r₁ < ⟨i₀, hi₀_lt⟩) := fun hlt => by
        rw [hmin r₁ hlt] at hr₁_tr
        cases hr₁_tr
      have h2 : ¬(⟨i₀, hi₀_lt⟩ < r₁) := fun hlt => by
        have hm := hr₁_min ⟨i₀, hi₀_lt⟩ hlt
        rw [his₀] at hm
        exact hm rfl
      exact congrArg some (congrArg Fin.val (le_antisymm (not_lt.mp h2) (not_lt.mp h1)).symm)

/-! ## Section 2: Least Free-Slot Lookup (`freeTreeFindGenProg`) -/

/-- Recursive height-`h` `freeTreeFind` program returning the least free slot `< p.B ^ (h + 1)`,
or `p.B ^ (h + 1)` if no free slot exists. -/
def freeTreeFindAtGenProg : (h : ℕ) → FreeTreeParams × ℕ → Memory.Prog ℕ
  | 0, (p, nodeIdx) =>
    if nodeIdx ≤ p.maxNodeIdx then nodeFirstZeroProg ((p, 0), nodeIdx)
    else pure p.B
  | h + 1, (p, nodeIdx) => do
    let powH ← powLitProg (h + 1) p.B
    if nodeIdx ≤ p.maxNodeIdx then do
      let c ← nodeFirstZeroProg ((p, h + 1), nodeIdx)
      if c < p.B then do
        let childOff ← freeTreeFindAtGenProg h (p, nodeIdx * p.B + c)
        if childOff < powH then pure (c * powH + childOff)
        else pure (p.B * powH)
      else pure (p.B * powH)
    else pure (p.B * powH)

/-- Deterministic `O(nodeChunks)` Word-RAM subroutine finding the least free slot of tree
`treeIdx` (`p.B ^ 6` if full). -/
def freeTreeFindGenProg : FreeTreeParams × ℕ → Memory.Prog ℕ :=
  freeTreeFindAtGenProg 5

private theorem freeTreeFindAt_succ_lt_pow {B k w c childOff : ℕ}
    (hc : c < B) (hco : childOff < B ^ (k + 1)) (hp6 : B ^ (k + 2) < 2 ^ w) :
    c * B ^ (k + 1) + childOff < 2 ^ w :=
  calc c * B ^ (k + 1) + childOff < c * B ^ (k + 1) + B ^ (k + 1) :=
        Nat.add_lt_add_left hco _
    _ = (c + 1) * B ^ (k + 1) := by ring
    _ ≤ B * B ^ (k + 1) := Nat.mul_le_mul_right _ hc
    _ = B ^ (k + 2) := by
        rw [Nat.pow_succ B (k + 1)]
        ring
    _ < 2 ^ w := hp6

private theorem realizesBounded_freeTreeFindAt_succ {k : ℕ} (hh : k + 1 < 6)
    (ih : RealizesBounded .exact (freeTreeFindAtGenProg k)
      (appendWords freeTreeParamsWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w (p, nodeIdx) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (nodeIdx + 1) * p.B ^ (k + 1) ≤ (p.maxNodeIdx + 1) * p.B ∧ FRTablesRep p.frp s.mem)
      (fun _ _ => 0)) :
    RealizesBounded .exact (freeTreeFindAtGenProg (k + 1))
      (appendWords freeTreeParamsWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w (p, nodeIdx) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (nodeIdx + 1) * p.B ^ (k + 2) ≤ (p.maxNodeIdx + 1) * p.B ∧ FRTablesRep p.frp s.mem)
      (fun _ _ => 0) := by
  have hp := realizesBounded_powLit (k + 1)
  have hdef : freeTreeFindAtGenProg (k + 1) = (fun d => do
      let powH ← powLitProg (k + 1) d.1.B
      if d.2 ≤ d.1.maxNodeIdx then do
        let c ← nodeFirstZeroProg ((d.1, k + 1), d.2)
        if c < d.1.B then do
          let childOff ← freeTreeFindAtGenProg k (d.1, d.2 * d.1.B + c)
          if childOff < powH then pure (c * powH + childOff)
          else pure (d.1.B * powH)
        else pure (d.1.B * powH)
      else pure (d.1.B * powH)) := by
    funext ⟨p, nodeIdx⟩
    rfl
  rw [hdef]
  realize [hp, realizesBounded_nodeFirstZero, ih]
  all_goals (
    rcases d with ⟨p, nodeIdx⟩
    dsimp only at *
    obtain ⟨hwEq, hv, hbd, hrep⟩ := h
    subst hwEq
    have ha := valid_arith hv
    have hnd := node_le_maxNodeIdx hv.B_pos hbd
    obtain ⟨hp5, hp6, h26⟩ := freeTreeAt_w_bounds hv hh
    have hnfz := nodeFirstZero_framedTriple hv hrep hh hnd
    have hnfz_st : (Memory.spec 0).clientState s (nodeFirstZeroProg ((p, k + 1), nodeIdx)) = s := by
      rw [← clientState_width p.frp.w]
      exact hnfz.2.post.1
    simp only [powLit_clientState_zero p.frp.w, powLit_clientResult_zero p.frp.w, hnfz_st] at *)
  all_goals first
    | exact hv
    | exact hrep
    | exact ha.1
    | exact hp5
    | exact hnfz.1.1
    | exact (by omega : k + 1 < 6).trans h26
    | exact (by
        rw [← Nat.pow_succ']
        exact hp6)
    | exact (child_le_maxNodeIdx hv.B_pos (by assumption) hbd).trans_lt
        (Nat.lt_of_succ_lt ha.2.2.2.2.1)
    | exact child_bd_le (p := p) (h := k) ⟨_, by assumption⟩ hbd
    | exact freeTreeFindAt_succ_lt_pow (by assumption) (by assumption) hp6

/-- Frontier-bounded `RealizesBounded .exact` certificate for `freeTreeFindAtGenProg h`. -/
theorem realizesBounded_freeTreeFindAt : ∀ h : ℕ, h < 6 →
    RealizesBounded .exact (freeTreeFindAtGenProg h)
      (appendWords freeTreeParamsWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w (p, nodeIdx) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B ∧
        FRTablesRep p.frp s.mem)
      (fun _ _ => 0)
  | 0, hh => by
    have hdef : freeTreeFindAtGenProg 0 = fun d =>
        if d.2 ≤ d.1.maxNodeIdx then nodeFirstZeroProg ((d.1, 0), d.2)
        else pure d.1.B := by
      funext ⟨p, nodeIdx⟩
      rfl
    rw [hdef]
    realize [realizesBounded_nodeFirstZero]
    all_goals (
      rcases d with ⟨p, nodeIdx⟩
      dsimp only at *
      obtain ⟨hwEq, hv, hbd, hrep⟩ := h
      subst hwEq
      have ha := valid_arith hv
      have hnd := node_le_maxNodeIdx hv.B_pos hbd)
    all_goals first
      | exact rfl
      | exact hv
      | exact hrep
      | exact (nodeFirstZero_framedTriple hv hrep hh hnd).1.1
  | k + 1, hh =>
    realizesBounded_freeTreeFindAt_succ hh (realizesBounded_freeTreeFindAt k (by omega))

/-- Frontier-bounded `RealizesBounded .exact` certificate for `freeTreeFindGenProg`. -/
theorem realizesBounded_freeTreeFindGen :
    RealizesBounded .exact freeTreeFindGenProg
      (appendWords freeTreeParamsWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w (p, treeIdx) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B ∧
        FRTablesRep p.frp s.mem)
      (fun _ _ => 0) :=
  realizesBounded_freeTreeFindAt 5 (by decide)

private theorem freeTreeFindAt_succ_some {p : FreeTreeParams} {h nodeIdx c : ℕ}
    {s : Memory.State}
    (hbd : (nodeIdx + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B)
    (hvalid : (extractFreeTreeAt p s.mem (h + 1) nodeIdx).Valid)
    (hc : c < p.B)
    (hhead : (BitString.positions fun i : Fin p.B =>
      !memBit (p.frp.base + p.offTree + (h + 1) * p.regWords) p.frp.w s.mem
        (nodeIdx * p.B + i.val)).head? = some ⟨c, hc⟩) :
    ∃ slot, (extractFreeTreeAt p s.mem h (nodeIdx * p.B + c)).findFree? = some slot ∧
      slot < p.B ^ (h + 1) ∧
      (nodeIdx * p.B + c + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B ∧
      (extractFreeTreeAt p s.mem h (nodeIdx * p.B + c)).Valid := by
  have hbd' := child_bd_le ⟨c, hc⟩ hbd
  have hch_v := hvalid.1 ⟨c, hc⟩
  have hch_has : (extractFreeTreeAt p s.mem h (nodeIdx * p.B + c)).hasFree = true := by
    have hmem_pos := List.mem_of_head? hhead
    rw [BitString.mem_positions] at hmem_pos
    exact (hvalid.2 ⟨c, hc⟩).symm.trans hmem_pos
  have hcpl := FreeSlotTree.findFree?_complete _ hch_v hch_has
  have hsome : ((extractFreeTreeAt p s.mem h (nodeIdx * p.B + c)).findFree?).isSome = true := by
    rw [Option.isSome_iff_ne_none]
    intro hnone
    rw [hnone] at hcpl
    obtain ⟨_, hi⟩ := hcpl
    cases hi
  obtain ⟨slot, hfind⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨slot, hfind,
    FreeSlotTree.isFree_lt _ _ (FreeSlotTree.findFree?_sound _ hch_v hfind), hbd', hch_v⟩

private theorem freeTreeFindAt_head_some {p : FreeTreeParams} {lvl nodeIdx : ℕ} {mem : ℕ → ℕ}
    (hc : firstZeroNodePure p lvl nodeIdx p.B mem < p.B) :
    (BitString.positions fun i : Fin p.B =>
      !memBit (p.frp.base + p.offTree + lvl * p.regWords) p.frp.w mem
        (nodeIdx * p.B + i.val)).head? =
      some ⟨firstZeroNodePure p lvl nodeIdx p.B mem, hc⟩ := by
  have hfz := firstZeroNodePure_eq_head? (p := p) (lvl := lvl) (nodeIdx := nodeIdx)
    (mem := mem)
  cases hd : (BitString.positions fun i : Fin p.B =>
      !memBit (p.frp.base + p.offTree + lvl * p.regWords) p.frp.w mem
        (nodeIdx * p.B + i.val)).head? with
  | none =>
    rw [hd] at hfz
    dsimp only at hfz
    omega
  | some j =>
    rw [hd] at hfz
    dsimp only at hfz
    exact congrArg some (Fin.ext hfz.symm)

private theorem freeTreeFindAt_head_none {p : FreeTreeParams} {lvl nodeIdx : ℕ} {mem : ℕ → ℕ}
    (hnc : ¬firstZeroNodePure p lvl nodeIdx p.B mem < p.B) :
    (BitString.positions fun i : Fin p.B =>
      !memBit (p.frp.base + p.offTree + lvl * p.regWords) p.frp.w mem
        (nodeIdx * p.B + i.val)).head? = none := by
  have hfz := firstZeroNodePure_eq_head? (p := p) (lvl := lvl) (nodeIdx := nodeIdx)
    (mem := mem)
  cases hd : (BitString.positions fun i : Fin p.B =>
      !memBit (p.frp.base + p.offTree + lvl * p.regWords) p.frp.w mem
        (nodeIdx * p.B + i.val)).head? with
  | none => rfl
  | some j =>
    rw [hd] at hfz
    dsimp only at hfz
    exact absurd j.isLt (by omega)

private theorem framedTriple_freeTreeFindAt : ∀ h : ℕ, h < 6 →
    ∀ {p : FreeTreeParams} {nodeIdx : ℕ} {s : Memory.State},
      p.Valid s.frontier → FRTablesRep p.frp s.mem →
      (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      (extractFreeTreeAt p s.mem h nodeIdx).Valid →
      Memory.FramedTriple p.frp.w s (freeTreeFindAtGenProg h (p, nodeIdx))
        ((h + 1) * (5 * p.nodeChunks)) ∅ fun res t =>
          t = s ∧ res = ((extractFreeTreeAt p s.mem h nodeIdx).findFree?).getD (p.B ^ (h + 1))
  | 0, hh, p, nodeIdx, s, hv, hrep, hbd, _ => by
    have hnd := node_le_maxNodeIdx hv.B_pos hbd
    have hnfz := (nodeFirstZero_framedTriple (lvl := 0) (nodeIdx := nodeIdx) hv hrep hh hnd).2
    unfold freeTreeFindAtGenProg
    simp only [hnd, ↓reduceIte]
    refine hnfz.mono (le_of_eq (by ring)) fun _ _ h => ⟨h.1, ?_⟩
    rw [h.2, firstZeroNodePure_eq_head?, Nat.pow_one]
    simp only [extractFreeTreeAt, FreeSlotTree.findFree?]
    rw [Nat.zero_mul, Nat.add_zero]
    cases (BitString.positions fun i : Fin p.B =>
        !memBit (p.frp.base + p.offTree) p.frp.w s.mem (nodeIdx * p.B + i.val)).head?
    · rfl
    · rfl
  | h + 1, hh, p, nodeIdx, s, hv, hrep, hbd, hvalid => by
    have hnd := node_le_maxNodeIdx hv.B_pos hbd
    have hpow := (powLitProg_framedTriple p.frp.w (h + 1) p.B s).mono
      (Q' := fun res t => res = p.B ^ (h + 1) ∧ t = s) le_rfl fun _ _ h => ⟨h.2, h.1⟩
    set c := firstZeroNodePure p (h + 1) nodeIdx p.B s.mem
    have hnfz := (nodeFirstZero_framedTriple (lvl := h + 1) (nodeIdx := nodeIdx)
      hv hrep hh hnd).2.mono (Q' := fun res t => res = c ∧ t = s)
      le_rfl fun _ _ h => ⟨h.2, h.1⟩
    unfold freeTreeFindAtGenProg
    refine (Memory.FramedTriple.call_eq (c₂ := (h + 2) * (5 * p.nodeChunks)) hpow
      (Set.empty_subset _) ?_).mono (Nat.zero_add _).le fun _ _ => id
    simp only [hnd, ↓reduceIte]
    refine (Memory.FramedTriple.call_eq (c₂ := (h + 1) * (5 * p.nodeChunks)) hnfz
      (Set.empty_subset _) ?_).mono (le_of_eq (by ring)) fun _ _ => id
    by_cases hc : c < p.B
    · have hhead := freeTreeFindAt_head_some (p := p) (lvl := h + 1) (nodeIdx := nodeIdx)
        (mem := s.mem) hc
      change _ = some (⟨c, hc⟩ : Fin p.B) at hhead
      obtain ⟨slot, hfind, hslot_lt, hbd', hch_v⟩ :=
        freeTreeFindAt_succ_some hbd hvalid hc hhead
      have ih := (framedTriple_freeTreeFindAt h (by omega) hv hrep hbd' hch_v).mono
        (Q' := fun res t => res = slot ∧ t = s) le_rfl fun _ _ ⟨ht, hr⟩ =>
        ⟨by rw [hr, hfind, Option.getD_some], ht⟩
      simp only [hc, ↓reduceIte]
      refine (Memory.FramedTriple.call_eq (c₂ := 0) ih (Set.empty_subset _) ?_).mono
        (Nat.add_zero _).le fun _ _ => id
      simp only [hslot_lt, ↓reduceIte]
      refine Memory.FramedTriple.pure ⟨rfl, ?_⟩
      simp only [extractFreeTreeAt, FreeSlotTree.findFree?, hhead, hfind, Option.getD_some]
    · have hnone := freeTreeFindAt_head_none (p := p) (lvl := h + 1) (nodeIdx := nodeIdx)
        (mem := s.mem) hc
      simp only [hc, ↓reduceIte]
      exact Memory.FramedTriple.pure ⟨rfl, by
        simp [extractFreeTreeAt, FreeSlotTree.findFree?, hnone]
        ring⟩

/-- `Memory.FramedTriple` specification for `freeTreeFindGenProg`: returns the least free slot
`< p.B ^ 6` matching `FreeSlotTree.findFree?` (`p.B ^ 6` if full) within `42 * p.nodeChunks`. -/
theorem framedTriple_freeTreeFindGen {p : FreeTreeParams} {treeIdx : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (hvalid : (extractFreeTree p s.mem treeIdx).Valid) :
    Memory.FramedTriple p.frp.w s (freeTreeFindGenProg (p, treeIdx))
      (42 * p.nodeChunks) ∅ fun res t =>
        t = s ∧ res = ((extractFreeTree p s.mem treeIdx).findFree?).getD (p.B ^ 6) :=
  (framedTriple_freeTreeFindAt 5 (by decide) hv hrep htree hvalid).mono
    (by omega) fun _ _ h => h

/-- Pure specification corollary of `framedTriple_freeTreeFindGen`. -/
theorem freeTreeFindGenProg_spec {p : FreeTreeParams} {treeIdx : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (hvalid : (extractFreeTree p s.mem treeIdx).Valid) :
    (Memory.spec p.frp.w).ValidHistory s
        ((Memory.spec p.frp.w).clientHistory s (freeTreeFindGenProg (p, treeIdx))) ∧
      (Memory.spec 0).clientResult s (freeTreeFindGenProg (p, treeIdx)) =
        ((extractFreeTree p s.mem treeIdx).findFree?).getD (p.B ^ 6) ∧
      (Memory.spec 0).clientState s (freeTreeFindGenProg (p, treeIdx)) = s := by
  have h := framedTriple_freeTreeFindGen hv hrep htree hvalid
  refine ⟨h.validHistory, ?_, ?_⟩
  · rw [← clientResult_width p.frp.w]
    exact h.post.2
  · rw [← clientState_width p.frp.w]
    exact h.post.1

/-! ## Section 3: Aligned-Bin Free-Slot Search (`freeTreeFindInRangeGenProg`) -/

/-- Deterministic `O(nodeChunks)` aligned-bin free-slot search (`binSz = 0` searches the whole
tree via `freeTreeFindGenProg`; `0 < binSz ≤ p.frp.b` scans the `binSz`-aligned bin of `hintSlot`
in leaf level `0` using `readBitSliceGenProg` and `lookupFirstZeroSliceProg`, returning `p.B ^ 6`
if none free). -/
def freeTreeFindInRangeGenProg : FreeTreeParams × (ℕ × (ℕ × ℕ)) → Memory.Prog ℕ
  | (p, (treeIdx, (hintSlot, binSz))) => do
    if binSz = 0 then
      freeTreeFindGenProg (p, treeIdx)
    else
      let pow6 ← powLitProg 6 p.B
      if binSz ≤ p.frp.b ∧ hintSlot < pow6 ∧
          (treeIdx + 1) * pow6 ≤ (p.maxNodeIdx + 1) * p.B then do
        let binStart := (hintSlot / binSz) * binSz
        let rem := pow6 - binStart
        let len := if binSz ≤ rem then binSz else rem
        let bitIdx := treeIdx * pow6 + binStart
        let slice ← readBitSliceGenProg
          ((p.frp.base + p.offTree, (bitIdx / p.frp.w, bitIdx % p.frp.w)), (len, p.frp.w))
        let pos ← lookupFirstZeroSliceProg (p.frp, (slice, len))
        if pos < len then pure (binStart + pos) else pure pow6
      else pure pow6

private theorem binSlice_in_bounds {p : FreeTreeParams} {s : Memory.State}
    {treeIdx binStart : ℕ} (hv : p.Valid s.frontier)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (hbs : binStart < p.B ^ 6) :
    (p.frp.base + p.offTree) + (treeIdx * p.B ^ 6 + binStart) / p.frp.w + 1 < s.frontier := by
  have ha := valid_arith hv
  have hlt : treeIdx * p.B ^ 6 + binStart < (p.maxNodeIdx + 1) * p.B := by
    calc treeIdx * p.B ^ 6 + binStart < treeIdx * p.B ^ 6 + p.B ^ 6 := Nat.add_lt_add_left hbs _
      _ = (treeIdx + 1) * p.B ^ 6 := by ring
      _ ≤ (p.maxNodeIdx + 1) * p.B := htree
  have hdiv2 : (treeIdx * p.B ^ 6 + binStart) / p.frp.w + 2 ≤ p.regWords :=
    (Nat.add_le_add_right (Nat.div_le_div_right hlt.le) 2).trans hv.regWords_ge
  have htb := hv.tree_in_bounds
  have h1r : 1 * p.regWords ≤ 6 * p.regWords := Nat.mul_le_mul_right _ (by decide)
  omega

private theorem freeTreeFindInRange_post_read {p : FreeTreeParams} {treeIdx hintSlot binSz : ℕ}
    {s : Memory.State} (hv : p.Valid s.frontier)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (hhs : hintSlot < p.B ^ 6) :
    let binStart := (hintSlot / binSz) * binSz
    let len := if binSz ≤ p.B ^ 6 - binStart then binSz else p.B ^ 6 - binStart
    let bitIdx := treeIdx * p.B ^ 6 + binStart
    (Memory.spec 0).clientState s (readBitSliceGenProg
      ((p.frp.base + p.offTree, (bitIdx / p.frp.w, bitIdx % p.frp.w)), (len, p.frp.w))) = s := by
  have hbs := (Nat.div_mul_le_self hintSlot binSz).trans_lt hhs
  have hps := framedTriple_readBitSliceGen (w := p.frp.w)
    (k := if binSz ≤ p.B ^ 6 - (hintSlot / binSz) * binSz
      then binSz else p.B ^ 6 - (hintSlot / binSz) * binSz)
    (wVal := p.frp.w) (bOff := (treeIdx * p.B ^ 6 + (hintSlot / binSz) * binSz) % p.frp.w)
    (binSlice_in_bounds hv htree hbs)
  dsimp only
  rw [← clientState_width p.frp.w]
  exact hps.post.1

private theorem freeTreeFindInRange_pos_fit {B hintSlot binSz pos w : ℕ}
    (hB6 : B ^ 6 < 2 ^ w) (hhs : hintSlot < B ^ 6)
    (hpos : pos < (if binSz ≤ B ^ 6 - (hintSlot / binSz) * binSz
      then binSz else B ^ 6 - (hintSlot / binSz) * binSz)) :
    (hintSlot / binSz) * binSz + pos < 2 ^ w := by
  have hbs := (Nat.div_mul_le_self hintSlot binSz).trans_lt hhs
  have hle : (if binSz ≤ B ^ 6 - (hintSlot / binSz) * binSz
      then binSz else B ^ 6 - (hintSlot / binSz) * binSz) ≤ B ^ 6 - (hintSlot / binSz) * binSz := by
    split_ifs <;> omega
  have hlt : (hintSlot / binSz) * binSz + pos < B ^ 6 := by omega
  exact hlt.trans hB6

/-- Frontier-bounded `RealizesBounded .exact` certificate for `freeTreeFindInRangeGenProg`. -/
theorem realizesBounded_freeTreeFindInRangeGen :
    RealizesBounded .exact freeTreeFindInRangeGenProg
      (appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ))
      (fun w (p, treeIdx, _, _) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B ∧ FRTablesRep p.frp s.mem)
      (fun _ _ => 0) := by
  have hp6 := realizesBounded_powLit 6
  realize [realizesBounded_freeTreeFindGen, hp6, realizesBounded_readBitSliceGen,
    realizesBounded_lookupFirstZeroSlice]
  all_goals (
    rcases d with ⟨p, treeIdx, hintSlot, binSz⟩
    dsimp only at *
    obtain ⟨hwEq, hv, htree, hrep⟩ := h
    subst hwEq
    have ha := valid_arith hv
    have hmn_fit := hv.maxNode_fit
    have h4bw := hv.frp_valid.four_b_lt_w
    have hbw : p.frp.b < 2 ^ p.frp.w := (by omega : p.frp.b < p.frp.w).trans Nat.lt_two_pow_self
    have hB6 := hv.B6_lt
    have hB := ha.2.2.2.1
    have hmn := ha.2.2.2.2.1
    have h1w : 1 < 2 ^ p.frp.w := Nat.one_lt_two_pow ha.1.ne'
    have htb := hv.tree_in_bounds
    have htr_le := node_le_maxNodeIdx (h := 5) hv.B_pos htree
    have hfr : s.frontier < 2 ^ p.frp.w := hmem.frontier_fits
    try simp only [powLit_clientState_zero p.frp.w, powLit_clientResult_zero p.frp.w] at *
    try unfold Fits)
  all_goals first
    | omega
    | (have hhs : hintSlot < p.B ^ 6 := by assumption
       have hbs := (Nat.div_mul_le_self hintSlot binSz).trans_lt hhs
       exact ((Nat.add_lt_add_left hbs (treeIdx * p.B ^ 6)).trans_le (by
         rw [← Nat.succ_mul]
         exact htree)).trans hmn_fit)
    | exact freeTreeFindInRange_pos_fit (hintSlot := hintSlot) (binSz := binSz) hv.B6_lt
        (by assumption) (by assumption)
    | (have hhs : hintSlot < p.B ^ 6 := by assumption
       have hbs := (Nat.div_mul_le_self hintSlot binSz).trans_lt hhs
       refine ⟨ha.1, rfl, ?_, Nat.mod_lt _ ha.1, binSlice_in_bounds hv htree hbs⟩
       split_ifs <;> omega)
    | exact ((Nat.div_mul_le_self hintSlot binSz).trans_lt (by assumption)).le
    | (have hhs : hintSlot < p.B ^ 6 := by assumption
       have hbs := (Nat.div_mul_le_self hintSlot binSz).trans_lt hhs
       split_ifs <;> omega)
    | (rw [freeTreeFindInRange_post_read hv htree (by assumption)]
       exact hv.frp_valid)

private theorem findInRange_slice_testBit {p : FreeTreeParams} {treeIdx binStart len j : ℕ}
    {frontier : ℕ} (mem : ℕ → ℕ) (hv : p.Valid frontier)
    (hlen : len ≤ p.frp.b) (hj : j < len) :
    let bitIdx := treeIdx * p.B ^ 6 + binStart
    (readBitSlice (p.frp.base + p.offTree) (bitIdx / p.frp.w) (bitIdx % p.frp.w) len p.frp.w
      mem).testBit j =
      memBit (p.frp.base + p.offTree) p.frp.w mem (bitIdx + j) := by
  dsimp only
  have ha := valid_arith hv
  have hmod := Nat.mod_lt (treeIdx * p.B ^ 6 + binStart) ha.1
  rw [testBit_readBitSlice hmod (hlen.trans ha.2.2.1) mem hj, memBit]
  have hdiv : (treeIdx * p.B ^ 6 + binStart) / p.frp.w * p.frp.w +
      (treeIdx * p.B ^ 6 + binStart) % p.frp.w = treeIdx * p.B ^ 6 + binStart := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  rw [hdiv]

private theorem findInRange_select0_none {p : FreeTreeParams} {treeIdx binStart binSz frontier : ℕ}
    (s : Memory.State) (hv : p.Valid frontier) (hbz : binSz ≠ 0) (hbs_lt : binStart < p.B ^ 6)
    (hlen_le : min binSz (p.B ^ 6 - binStart) ≤ p.frp.b)
    (hs0 : FourRussians.select0 (min binSz (p.B ^ 6 - binStart))
      ⟨readBitSlice (p.frp.base + p.offTree) ((treeIdx * p.B ^ 6 + binStart) / p.frp.w)
        ((treeIdx * p.B ^ 6 + binStart) % p.frp.w) (min binSz (p.B ^ 6 - binStart))
        p.frp.w s.mem % 2 ^ min binSz (p.B ^ 6 - binStart),
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ 0 = none) :
    Fin.find? (fun r : Fin (p.B ^ 6) =>
      (extractFreeTree p s.mem treeIdx).isFree r.val &&
        decide (binSz = 0 ∨ (binStart ≤ r.val ∧ r.val < binStart + binSz))) = none := by
  set len := min binSz (p.B ^ 6 - binStart)
  set bitIdx := treeIdx * p.B ^ 6 + binStart
  set slice := readBitSlice (p.frp.base + p.offTree) (bitIdx / p.frp.w) (bitIdx % p.frp.w)
    len p.frp.w s.mem
  have hlen0 : (BitString.positions (fun i : Fin len =>
      !((BitString.equivFin len).symm ⟨slice % 2 ^ len,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ i))).length = 0 :=
    Nat.eq_zero_of_le_zero (List.getElem?_eq_none_iff.mp hs0)
  rw [Fin.find?_eq_none_iff]
  intro r
  by_cases hr : binStart ≤ r.val ∧ r.val < binStart + binSz
  · have hj : r.val - binStart < len := by omega
    have hnm : (⟨r.val - binStart, hj⟩ : Fin len) ∉ BitString.positions (fun i : Fin len =>
        !((BitString.equivFin len).symm ⟨slice % 2 ^ len,
          Nat.mod_lt _ (Nat.two_pow_pos _)⟩ i)) := by
      rw [List.length_eq_zero_iff.mp hlen0]
      exact List.not_mem_nil
    have htb : slice.testBit (r.val - binStart) = true := by
      simpa [BitString.mem_positions, BitString.equivFin_symm_apply, Nat.testBit_mod_two_pow,
        hj] using hnm
    have hm := (findInRange_slice_testBit s.mem hv hlen_le hj).symm.trans htb
    rw [Nat.add_assoc, Nat.add_sub_cancel' hr.1] at hm
    simp [isFree_extractFreeTree hv.B_pos, r.isLt, hm, hbz, hr]
  · simp [hbz, hr]

private theorem findInRange_select0_some {p : FreeTreeParams} {treeIdx binStart binSz frontier : ℕ}
    (s : Memory.State) (hv : p.Valid frontier) (hbz : binSz ≠ 0)
    (hlen_le : min binSz (p.B ^ 6 - binStart) ≤ p.frp.b)
    {j₀ : Fin (min binSz (p.B ^ 6 - binStart))}
    (hs0 : FourRussians.select0 (min binSz (p.B ^ 6 - binStart))
      ⟨readBitSlice (p.frp.base + p.offTree) ((treeIdx * p.B ^ 6 + binStart) / p.frp.w)
        ((treeIdx * p.B ^ 6 + binStart) % p.frp.w) (min binSz (p.B ^ 6 - binStart))
        p.frp.w s.mem % 2 ^ min binSz (p.B ^ 6 - binStart),
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ 0 = some j₀) :
    Fin.find? (fun r : Fin (p.B ^ 6) =>
      (extractFreeTree p s.mem treeIdx).isFree r.val &&
        decide (binSz = 0 ∨ (binStart ≤ r.val ∧ r.val < binStart + binSz))) =
      some ⟨binStart + j₀.val, by
        have := j₀.isLt
        have : min binSz (p.B ^ 6 - binStart) ≤ p.B ^ 6 - binStart := Nat.min_le_right _ _
        omega⟩ := by
  let len := min binSz (p.B ^ 6 - binStart)
  let bitIdx := treeIdx * p.B ^ 6 + binStart
  let slice := readBitSlice (p.frp.base + p.offTree) (bitIdx / p.frp.w) (bitIdx % p.frp.w)
    len p.frp.w s.mem
  let wLen : Fin (2 ^ len) := ⟨slice % 2 ^ len, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have hj₀_sb : slice.testBit j₀.val = false := by
    simpa [wLen, Nat.testBit_mod_two_pow, j₀.isLt] using
      FourRussians.select0_sound len wLen 0 j₀ hs0
  have hj₀_mb := (findInRange_slice_testBit s.mem hv hlen_le j₀.isLt).symm.trans hj₀_sb
  have hj₀_bin : j₀.val < binSz := lt_of_lt_of_le j₀.isLt (Nat.min_le_left _ _)
  have hsum_lt : binStart + j₀.val < p.B ^ 6 := by
    have : len ≤ p.B ^ 6 - binStart := Nat.min_le_right _ _
    omega
  have hrk0 := FourRussians.rank0_select0 len wLen 0 j₀ hs0
  rw [Nat.add_assoc] at hj₀_mb
  rw [Fin.find?_eq_some_iff]
  refine ⟨by simp [isFree_extractFreeTree hv.B_pos, hsum_lt, hj₀_mb, hj₀_bin], ?_⟩
  intro r hr
  have hr_lt : r.val < binStart + j₀.val := Fin.lt_def.mp hr
  by_cases hrb : binStart ≤ r.val
  · have hk : r.val - binStart < j₀.val := by omega
    have hk_len : r.val - binStart < len := hk.trans j₀.isLt
    have hnil0 : (List.range j₀.val).filter (fun j => !wLen.val.testBit j) = [] :=
      List.length_eq_zero_iff.mp hrk0
    have hni : r.val - binStart ∉ (List.range j₀.val).filter (fun j => !wLen.val.testBit j) :=
      hnil0 ▸ List.not_mem_nil
    have htb : slice.testBit (r.val - binStart) = true := by
      simpa [List.mem_filter, List.mem_range, hk, wLen, Nat.testBit_mod_two_pow, hk_len] using hni
    have hm := (findInRange_slice_testBit s.mem hv hlen_le hk_len).symm.trans htb
    rw [Nat.add_assoc, Nat.add_sub_cancel' hrb] at hm
    simp [isFree_extractFreeTree hv.B_pos, hm, hbz]
  · simp [hbz, hrb]

private theorem findInRange_nonzero_tail {p : FreeTreeParams}
    {treeIdx binStart binSz frontier : ℕ} {s : Memory.State}
    (hv : p.Valid frontier) (hbz : binSz ≠ 0) (hbs_lt : binStart < p.B ^ 6)
    (hlen_le : min binSz (p.B ^ 6 - binStart) ≤ p.frp.b) :
    let len := min binSz (p.B ^ 6 - binStart)
    let bitIdx := treeIdx * p.B ^ 6 + binStart
    let slice := readBitSlice (p.frp.base + p.offTree) (bitIdx / p.frp.w) (bitIdx % p.frp.w)
      len p.frp.w s.mem
    let fz := firstZeroSliceEntry p.frp.b len slice
    Memory.FramedTriple p.frp.w s
      (if fz < len then pure (binStart + fz) else pure (p.B ^ 6)) 0 ∅ fun res t =>
        t = s ∧
        res = ((Fin.find? fun r : Fin (p.B ^ 6) =>
          (extractFreeTree p s.mem treeIdx).isFree r.val &&
            decide (binSz = 0 ∨ (binStart ≤ r.val ∧ r.val < binStart + binSz))).map
              Fin.val).getD (p.B ^ 6) := by
  dsimp only [firstZeroSliceEntry]
  cases hs0 : FourRussians.select0 (min binSz (p.B ^ 6 - binStart))
      ⟨readBitSlice (p.frp.base + p.offTree) ((treeIdx * p.B ^ 6 + binStart) / p.frp.w)
        ((treeIdx * p.B ^ 6 + binStart) % p.frp.w) (min binSz (p.B ^ 6 - binStart))
        p.frp.w s.mem % 2 ^ min binSz (p.B ^ 6 - binStart),
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ 0 with
  | none =>
    have hnone := findInRange_select0_none s hv hbz hbs_lt hlen_le hs0
    have hnl : ¬(p.frp.b < min binSz (p.B ^ 6 - binStart)) := not_lt.mpr hlen_le
    simp only [Option.map_none, Option.getD_none, hnl, ↓reduceIte]
    refine Memory.FramedTriple.pure ⟨rfl, ?_⟩
    simp only [hbz, false_or] at hnone ⊢
    rw [hnone]
    rfl
  | some j₀ =>
    have hj₀ : j₀.val < min binSz (p.B ^ 6 - binStart) := j₀.isLt
    have hsome := findInRange_select0_some s hv hbz hlen_le hs0
    simp only [Option.map_some, Option.getD_some, hj₀, ↓reduceIte]
    refine Memory.FramedTriple.pure ⟨rfl, ?_⟩
    simp only [hbz, false_or] at hsome ⊢
    rw [hsome]
    rfl

private theorem findInRange_nonzero_ft {p : FreeTreeParams} {treeIdx hintSlot binSz : ℕ}
    {s : Memory.State} (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (hbz : binSz ≠ 0) (hbs : binSz ≤ p.frp.b) (hhs : hintSlot < p.B ^ 6) :
    let binStart := (hintSlot / binSz) * binSz
    Memory.FramedTriple p.frp.w s
      (freeTreeFindInRangeGenProg (p, (treeIdx, (hintSlot, binSz))))
      (42 * p.nodeChunks) ∅ fun res t =>
        t = s ∧
        res = ((Fin.find? fun r : Fin (p.B ^ 6) =>
          (extractFreeTree p s.mem treeIdx).isFree r.val &&
            decide (binSz = 0 ∨ (binStart ≤ r.val ∧ r.val < binStart + binSz))).map
              Fin.val).getD (p.B ^ 6) := by
  intro binStart
  have hbs_lt : binStart < p.B ^ 6 := (Nat.div_mul_le_self hintSlot binSz).trans_lt hhs
  have hlen_le : min binSz (p.B ^ 6 - binStart) ≤ p.frp.b := (Nat.min_le_left _ _).trans hbs
  let len := min binSz (p.B ^ 6 - binStart)
  let bitIdx := treeIdx * p.B ^ 6 + binStart
  let slice := readBitSlice (p.frp.base + p.offTree) (bitIdx / p.frp.w) (bitIdx % p.frp.w)
    len p.frp.w s.mem
  have hpow := (powLitProg_framedTriple p.frp.w 6 p.B s).mono
    (Q' := fun res t => res = p.B ^ 6 ∧ t = s) le_rfl fun _ _ h => ⟨h.2, h.1⟩
  have hps := (framedTriple_readBitSliceGen (w := p.frp.w) (k := len) (wVal := p.frp.w)
    (bOff := bitIdx % p.frp.w) (binSlice_in_bounds hv htree hbs_lt)).mono
    (Q' := fun res t => res = slice ∧ t = s) le_rfl fun _ _ h => ⟨h.2, h.1⟩
  have hfz := (framedTriple_lookupFirstZeroSlice (x := slice) hv.frp_valid hrep hlen_le).mono
    (Q' := fun res t => res = firstZeroSliceEntry p.frp.b len slice ∧ t = s)
    le_rfl fun _ _ h => ⟨h.2, h.1⟩
  have hlen_min :
      (if binSz ≤ p.B ^ 6 - (hintSlot / binSz) * binSz
        then binSz else p.B ^ 6 - (hintSlot / binSz) * binSz) = len := by
    dsimp only [len, binStart]
    split_ifs <;> omega
  have hnc : 1 ≤ p.nodeChunks := by
    have := hv.B_pos
    have := hv.B_le_chunks
    rcases Nat.eq_zero_or_pos p.nodeChunks with h0 | hpos
    · simp_all
    · omega
  unfold freeTreeFindInRangeGenProg
  simp only [hbz, ↓reduceIte]
  refine (Memory.FramedTriple.call_eq (c₂ := 42 * p.nodeChunks) hpow
    (Set.empty_subset _) ?_).mono (Nat.zero_add _).le fun _ _ => id
  simp only [hbs, hhs, htree, and_self, ↓reduceIte, hlen_min]
  refine (Memory.FramedTriple.call_eq (c₂ := 2) hps (Set.empty_subset _) ?_).mono
    (by omega) fun _ _ => id
  refine (Memory.FramedTriple.call_eq (c₂ := 0) hfz (Set.empty_subset _) ?_).mono
    le_rfl fun _ _ => id
  simpa only [hbz] using
    findInRange_nonzero_tail (treeIdx := treeIdx) (s := s) hv hbz hbs_lt hlen_le

/-- `Memory.FramedTriple` specification for `freeTreeFindInRangeGenProg`: returns the least
free slot in `[binStart, binStart + binSz)` when `0 < binSz ≤ p.frp.b` (or globally when
`binSz = 0`), returning `p.B ^ 6` if none is free, within `42 * p.nodeChunks` charges. -/
theorem framedTriple_freeTreeFindInRangeGen {p : FreeTreeParams} {treeIdx hintSlot binSz : ℕ}
    {s : Memory.State} (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (hvalid : (extractFreeTree p s.mem treeIdx).Valid)
    (hbin : binSz = 0 ∨ (binSz ≤ p.frp.b ∧ hintSlot < p.B ^ 6)) :
    let binStart := (hintSlot / binSz) * binSz
    Memory.FramedTriple p.frp.w s
      (freeTreeFindInRangeGenProg (p, (treeIdx, (hintSlot, binSz))))
      (42 * p.nodeChunks) ∅ fun res t =>
        t = s ∧
        res = ((Fin.find? fun r : Fin (p.B ^ 6) =>
          (extractFreeTree p s.mem treeIdx).isFree r.val &&
            decide (binSz = 0 ∨ (binStart ≤ r.val ∧ r.val < binStart + binSz))).map
              Fin.val).getD (p.B ^ 6) := by
  intro binStart
  by_cases hbz : binSz = 0
  · subst hbz
    have hft := framedTriple_freeTreeFindGen hv hrep htree hvalid
    unfold freeTreeFindInRangeGenProg
    simp only [↓reduceIte]
    refine hft.mono le_rfl fun _ _ h => ⟨h.1, ?_⟩
    rw [h.2, freeSlotTree_findFree?_eq_fin_find? hvalid]
    simp
  · obtain rfl | ⟨hbs, hhs⟩ := hbin
    · exact absurd rfl hbz
    · exact findInRange_nonzero_ft hv hrep htree hbz hbs hhs

/-- Pure specification corollary of `framedTriple_freeTreeFindInRangeGen`. -/
theorem freeTreeFindInRangeGenProg_spec {p : FreeTreeParams} {treeIdx hintSlot binSz : ℕ}
    {s : Memory.State} (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B)
    (hvalid : (extractFreeTree p s.mem treeIdx).Valid)
    (hbin : binSz = 0 ∨ (binSz ≤ p.frp.b ∧ hintSlot < p.B ^ 6)) :
    let binStart := (hintSlot / binSz) * binSz
    (Memory.spec p.frp.w).ValidHistory s ((Memory.spec p.frp.w).clientHistory s
        (freeTreeFindInRangeGenProg (p, (treeIdx, (hintSlot, binSz))))) ∧
      (Memory.spec 0).clientResult s
        (freeTreeFindInRangeGenProg (p, (treeIdx, (hintSlot, binSz)))) =
        ((Fin.find? fun r : Fin (p.B ^ 6) =>
          (extractFreeTree p s.mem treeIdx).isFree r.val &&
            decide (binSz = 0 ∨ (binStart ≤ r.val ∧ r.val < binStart + binSz))).map
              Fin.val).getD (p.B ^ 6) ∧
      (Memory.spec 0).clientState s
        (freeTreeFindInRangeGenProg (p, (treeIdx, (hintSlot, binSz)))) = s := by
  have h := framedTriple_freeTreeFindInRangeGen hv hrep htree hvalid hbin
  refine ⟨h.validHistory, ?_, ?_⟩
  · rw [← clientResult_width p.frp.w]
    exact h.post.2
  · rw [← clientState_width p.frp.w]
    exact h.post.1

end Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree

end
