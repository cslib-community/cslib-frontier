/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.DataStructure.BTree.PredSucc
public import CslibFrontier.DataStructure.BTree.WordRAM.Rep
import CslibFrontier.DataStructure.BTree.WordRAM.Lookup
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.NatFarkas

/-!
# Word-RAM B-Tree Predecessor and Successor

`predCode` and `succCode` find the strict predecessor and the strict successor of the key in
`rKey`, in the arena-allocated B-tree of `CslibFrontier.DataStructure.BTree.WordRAM.Rep` over
`Cslib.WordRAM.Basis.standard`. Each walks one root-to-leaf path. At every node it scans the keys
with the loop of `lookupCode`, records the neighboring entry of that node as the candidate, and
descends; a candidate found lower in the tree replaces one found above it. Memory is unchanged.
The result is returned in `rFound`, `rKey` and `rVal`, so the query key is overwritten.

## Main definitions

* `Cslib.DataStructure.BTree.WordRAM.predCode`, `Cslib.DataStructure.BTree.WordRAM.succCode`:
  structured code for `BTree.pred?` and `BTree.succ?`.
* `Cslib.DataStructure.BTree.WordRAM.predProgram`,
  `Cslib.DataStructure.BTree.WordRAM.succProgram`: halting flat programs, which halt with
  `rFound`.

## Main results

* `Cslib.DataStructure.BTree.WordRAM.pred?_readTree_zero`,
  `Cslib.DataStructure.BTree.WordRAM.pred?_readTree_succ`,
  `Cslib.DataStructure.BTree.WordRAM.succ?_readTree_zero`,
  `Cslib.DataStructure.BTree.WordRAM.succ?_readTree_succ`: `BTree.pred?` and `BTree.succ?` at a
  decoded node, in terms of the slot that separates its keys around the query.
* `Cslib.DataStructure.BTree.WordRAM.predCode_spec`: `predCode` computes `BTree.pred? k tr` in at
  most `(16 * t + 27) * tr.height + 17` instructions.
* `Cslib.DataStructure.BTree.WordRAM.succCode_spec`: `succCode` computes `BTree.succ? k tr` in at
  most `(16 * t + 31) * tr.height + 17` instructions.
* `Cslib.DataStructure.BTree.WordRAM.predCode_log_spec`,
  `Cslib.DataStructure.BTree.WordRAM.succCode_log_spec`: the same bounds with
  `Nat.log t ((tr.size + 1) / 2) + 1` in place of the height.
* `Cslib.DataStructure.BTree.WordRAM.predProgram_spec`,
  `Cslib.DataStructure.BTree.WordRAM.succProgram_spec`: halting specifications of the flat
  programs.
-/

public section

namespace Cslib.DataStructure.BTree.WordRAM

open Cslib.WordRAM Cslib.DataStructure
open Reg

/-! ## Predecessor and successor at a node -/

/-- At a sorted leaf whose first `slot` keys are below `k` and whose other keys are at least `k`,
the strict predecessor of `k` is the entry before `slot`, if there is one. -/
theorem pred?_readTree_zero {base t : ℕ} {mem : ℕ → ℕ} {u slot k : ℕ}
    (hs : SortedNode 0 base t mem u) (hslot : slot ≤ numKeys base t mem u)
    (hlt : ∀ i < slot, keyAt base t mem u i < k)
    (hge : ∀ i, slot ≤ i → i < numKeys base t mem u → k ≤ keyAt base t mem u i) :
    BTree.pred? k (readTree 0 base t mem u) =
      if 0 < slot then some (keyAt base t mem u (slot - 1), valAt base t mem u (slot - 1))
      else none := by
  have hsort := hs.isSortedAssoc
  split_ifs with h0
  · rw [BTree.pred?_eq_some_iff_of_isSortedAssoc hsort]
    refine ⟨(mem_toList_readTree_zero ..).mpr ⟨slot - 1, by omega, rfl⟩,
      hlt (slot - 1) (by omega), fun q hq hqk => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (mem_toList_readTree_zero ..).mp hq
    have his : i < slot := not_le.mp fun h => absurd (hge i h hi) (not_le.mpr hqk)
    rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt his) with h | h
    · exact (hs.keys_strict h (by omega)).le
    · exact h ▸ le_rfl
  · rw [BTree.pred?_eq_of_isSortedAssoc hsort, SortedAssoc.pred?_eq_none_iff]
    intro q hq
    obtain ⟨i, hi, rfl⟩ := (mem_toList_readTree_zero ..).mp hq
    exact hge i (by omega) hi

/-- At a sorted interior node whose first `slot` keys are below `k` and whose other keys are at
least `k`, the strict predecessor of `k` is that of child `slot`, and otherwise the entry before
`slot`, if there is one. -/
theorem pred?_readTree_succ {l base t : ℕ} {mem : ℕ → ℕ} {u slot k : ℕ}
    (hs : SortedNode (l + 1) base t mem u) (hslot : slot ≤ numKeys base t mem u)
    (hlt : ∀ i < slot, keyAt base t mem u i < k)
    (hge : ∀ i, slot ≤ i → i < numKeys base t mem u → k ≤ keyAt base t mem u i) :
    BTree.pred? k (readTree (l + 1) base t mem u) =
      (BTree.pred? k (readTree l base t mem (childAt base t mem u slot))).or
        (if 0 < slot then some (keyAt base t mem u (slot - 1), valAt base t mem u (slot - 1))
        else none) := by
  have hsort_u := hs.isSortedAssoc
  have hslot1 : slot < numKeys base t mem u + 1 := Nat.lt_succ_of_le hslot
  have hsort_c := (hs.child_sorted hslot1).isSortedAssoc
  have hbeyond {j : ℕ} {q : ℕ × ℕ} (hjs : slot < j) (hj : j < numKeys base t mem u + 1)
      (hqj : q ∈ (readTree l base t mem (childAt base t mem u j)).toList) : k < q.1 :=
    (hge slot le_rfl (by omega)).trans_lt (hs.key_lt_child (i := slot) (by omega) hjs hj hqj)
  cases hres : BTree.pred? k (readTree l base t mem (childAt base t mem u slot)) with
  | some p =>
    rw [Option.some_or]
    obtain ⟨hp, hpk, hmax⟩ := (BTree.pred?_eq_some_iff_of_isSortedAssoc hsort_c k).mp hres
    rw [BTree.pred?_eq_some_iff_of_isSortedAssoc hsort_u]
    refine ⟨(mem_toList_readTree_succ ..).mpr (Or.inr ⟨slot, hslot1, hp⟩), hpk,
      fun q hq hqk => ?_⟩
    rcases (mem_toList_readTree_succ ..).mp hq with ⟨i, hi, rfl⟩ | ⟨j, hj, hqj⟩
    · have his : i < slot := not_le.mp fun h => absurd (hge i h hi) (not_le.mpr hqk)
      exact (hs.key_lt_child hi his hslot1 hp).le
    · rcases lt_trichotomy j slot with hjs | rfl | hjs
      · exact ((hs.child_lt_key (Nat.le_sub_one_of_lt hjs) (by omega) hqj).trans
          (hs.key_lt_child (i := slot - 1) (by omega) (by omega) hslot1 hp)).le
      · exact hmax q hqj hqk
      · exact absurd (hbeyond hjs hj hqj) (not_lt.mpr hqk.le)
  | none =>
    rw [Option.none_or]
    have hnone : ∀ q ∈ (readTree l base t mem (childAt base t mem u slot)).toList, k ≤ q.1 := by
      rwa [BTree.pred?_eq_of_isSortedAssoc hsort_c, SortedAssoc.pred?_eq_none_iff] at hres
    split_ifs with h0
    · rw [BTree.pred?_eq_some_iff_of_isSortedAssoc hsort_u]
      refine ⟨(mem_toList_readTree_succ ..).mpr (Or.inl ⟨slot - 1, by omega, rfl⟩),
        hlt (slot - 1) (by omega), fun q hq hqk => ?_⟩
      rcases (mem_toList_readTree_succ ..).mp hq with ⟨i, hi, rfl⟩ | ⟨j, hj, hqj⟩
      · have his : i < slot := not_le.mp fun h => absurd (hge i h hi) (not_le.mpr hqk)
        rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt his) with h | h
        · exact (hs.keys_strict h (by omega)).le
        · exact h ▸ le_rfl
      · rcases lt_trichotomy j slot with hjs | rfl | hjs
        · exact (hs.child_lt_key (Nat.le_sub_one_of_lt hjs) (by omega) hqj).le
        · exact absurd (hnone q hqj) (not_le.mpr hqk)
        · exact absurd (hbeyond hjs hj hqj) (not_lt.mpr hqk.le)
    · rw [BTree.pred?_eq_of_isSortedAssoc hsort_u, SortedAssoc.pred?_eq_none_iff]
      obtain rfl : slot = 0 := by omega
      intro q hq
      rcases (mem_toList_readTree_succ ..).mp hq with ⟨i, hi, rfl⟩ | ⟨j, hj, hqj⟩
      · exact hge i (Nat.zero_le _) hi
      · rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · exact hnone q hqj
        · exact (hbeyond hjpos hj hqj).le

/-- At a sorted leaf whose first `slot` keys are at most `k` and whose other keys are above `k`,
the strict successor of `k` is the entry at `slot`, if there is one. -/
theorem succ?_readTree_zero {base t : ℕ} {mem : ℕ → ℕ} {u slot k : ℕ}
    (hs : SortedNode 0 base t mem u) (hslot : slot ≤ numKeys base t mem u)
    (hle : ∀ i < slot, keyAt base t mem u i ≤ k)
    (hgt : ∀ i, slot ≤ i → i < numKeys base t mem u → k < keyAt base t mem u i) :
    BTree.succ? k (readTree 0 base t mem u) =
      if slot < numKeys base t mem u then
        some (keyAt base t mem u slot, valAt base t mem u slot)
      else none := by
  have hsort := hs.isSortedAssoc
  split_ifs with hm
  · rw [BTree.succ?_eq_some_iff_of_isSortedAssoc hsort]
    refine ⟨(mem_toList_readTree_zero ..).mpr ⟨slot, hm, rfl⟩, hgt slot le_rfl hm,
      fun q hq hqk => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (mem_toList_readTree_zero ..).mp hq
    have his : slot ≤ i := not_lt.mp fun h => absurd (hle i h) (not_le.mpr hqk)
    rcases Nat.lt_or_eq_of_le his with h | h
    · exact (hs.keys_strict h hi).le
    · exact h ▸ le_rfl
  · rw [BTree.succ?_eq_of_isSortedAssoc hsort, SortedAssoc.succ?_eq_none_iff]
    intro q hq
    obtain ⟨i, hi, rfl⟩ := (mem_toList_readTree_zero ..).mp hq
    exact hle i (by omega)

/-- At a sorted interior node whose first `slot` keys are at most `k` and whose other keys are
above `k`, the strict successor of `k` is that of child `slot`, and otherwise the entry at
`slot`, if there is one. -/
theorem succ?_readTree_succ {l base t : ℕ} {mem : ℕ → ℕ} {u slot k : ℕ}
    (hs : SortedNode (l + 1) base t mem u) (hslot : slot ≤ numKeys base t mem u)
    (hle : ∀ i < slot, keyAt base t mem u i ≤ k)
    (hgt : ∀ i, slot ≤ i → i < numKeys base t mem u → k < keyAt base t mem u i) :
    BTree.succ? k (readTree (l + 1) base t mem u) =
      (BTree.succ? k (readTree l base t mem (childAt base t mem u slot))).or
        (if slot < numKeys base t mem u then
          some (keyAt base t mem u slot, valAt base t mem u slot)
        else none) := by
  have hsort_u := hs.isSortedAssoc
  have hslot1 : slot < numKeys base t mem u + 1 := Nat.lt_succ_of_le hslot
  have hsort_c := (hs.child_sorted hslot1).isSortedAssoc
  have hbefore {j : ℕ} {q : ℕ × ℕ} (hjs : j < slot)
      (hqj : q ∈ (readTree l base t mem (childAt base t mem u j)).toList) : q.1 < k :=
    (hs.child_lt_key le_rfl (by omega) hqj).trans_le (hle j hjs)
  cases hres : BTree.succ? k (readTree l base t mem (childAt base t mem u slot)) with
  | some p =>
    rw [Option.some_or]
    obtain ⟨hp, hpk, hmin⟩ := (BTree.succ?_eq_some_iff_of_isSortedAssoc hsort_c k).mp hres
    rw [BTree.succ?_eq_some_iff_of_isSortedAssoc hsort_u]
    refine ⟨(mem_toList_readTree_succ ..).mpr (Or.inr ⟨slot, hslot1, hp⟩), hpk,
      fun q hq hqk => ?_⟩
    rcases (mem_toList_readTree_succ ..).mp hq with ⟨i, hi, rfl⟩ | ⟨j, hj, hqj⟩
    · have his : slot ≤ i := not_lt.mp fun h => absurd (hle i h) (not_le.mpr hqk)
      exact (hs.child_lt_key his hi hp).le
    · rcases lt_trichotomy j slot with hjs | rfl | hjs
      · exact absurd (hbefore hjs hqj) (not_lt.mpr hqk.le)
      · exact hmin q hqj hqk
      · exact ((hs.child_lt_key le_rfl (by omega) hp).trans
          (hs.key_lt_child (i := slot) (by omega) hjs hj hqj)).le
  | none =>
    rw [Option.none_or]
    have hnone : ∀ q ∈ (readTree l base t mem (childAt base t mem u slot)).toList, q.1 ≤ k := by
      rwa [BTree.succ?_eq_of_isSortedAssoc hsort_c, SortedAssoc.succ?_eq_none_iff] at hres
    split_ifs with hm
    · rw [BTree.succ?_eq_some_iff_of_isSortedAssoc hsort_u]
      refine ⟨(mem_toList_readTree_succ ..).mpr (Or.inl ⟨slot, hm, rfl⟩), hgt slot le_rfl hm,
        fun q hq hqk => ?_⟩
      rcases (mem_toList_readTree_succ ..).mp hq with ⟨i, hi, rfl⟩ | ⟨j, hj, hqj⟩
      · have his : slot ≤ i := not_lt.mp fun h => absurd (hle i h) (not_le.mpr hqk)
        rcases Nat.lt_or_eq_of_le his with h | h
        · exact (hs.keys_strict h hi).le
        · exact h ▸ le_rfl
      · rcases lt_trichotomy j slot with hjs | rfl | hjs
        · exact absurd (hbefore hjs hqj) (not_lt.mpr hqk.le)
        · exact absurd (hnone q hqj) (not_le.mpr hqk)
        · exact (hs.key_lt_child hm hjs hj hqj).le
    · rw [BTree.succ?_eq_of_isSortedAssoc hsort_u, SortedAssoc.succ?_eq_none_iff]
      intro q hq
      rcases (mem_toList_readTree_succ ..).mp hq with ⟨i, hi, rfl⟩ | ⟨j, hj, hqj⟩
      · exact hle i (by omega)
      · rcases Nat.lt_or_eq_of_le (show j ≤ slot by omega) with hjs | rfl
        · exact (hbefore hjs hqj).le
        · exact hnone q hqj

/-! ## Candidate registers -/

/-- The registers `rFound`, `rChild` and `rVal` hold the optional entry `c`. -/
private def Cand (c : Option (ℕ × ℕ)) (x : Data 20) : Prop :=
  x.regs rFound = (if c.isSome then 1 else 0) ∧
    x.regs rChild = (c.map Prod.fst).getD 0 ∧ x.regs rVal = (c.map Prod.snd).getD 0

/-! ## Predecessor -/

/-- With `rSrc = nodeAddr u + 2` and `rSlot = slot`, record entry `slot - 1` of node `u` as the
candidate when `0 < slot`. -/
private def predCandidate : Code .standard 20 := ram[
  if rZero < rSlot then [
    rTmp1 ← rSrc - rOne;
    rTmp1 ← rTmp1 + rSlot;
    rChild ← *rTmp1;
    rTmp1 ← rSrc + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 - rOne;
    rTmp1 ← rTmp1 - rOne;
    rTmp1 ← rTmp1 + rSlot;
    rVal ← *rTmp1;
    rFound ← #1
  ] else [
    rZero ← #0
  ] ]

private def predStep : Code .standard 20 := ram[
  ⟪loadAndScan⟫;
  ⟪predCandidate⟫;
  ⟪lookupDescendOrStop⟫ ]

private theorem predStep_spec {w base capNodes t u k : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hu_cap : u < capNodes) (hm_le : numKeys base t x.mem u ≤ 2 * t - 1)
    (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t) (hkey : x.regs rKey = k) (hcur : x.regs rCur = u) :
    let m := numKeys base t x.mem u
    let slot := slotCount base t x.mem u k m
    ∃ y, ExecWithin w predStep x y (16 * t + 25) ∧
      y.Bounded w ∧
      y.mem = x.mem ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      y.regs rBase = base ∧ y.regs rDeg = t ∧
      y.regs rStride = 6 * t ∧ y.regs rKey = k ∧
      (if 0 < slot then
        y.regs rFound = 1 ∧ y.regs rChild = keyAt base t x.mem u (slot - 1) ∧
          y.regs rVal = valAt base t x.mem u (slot - 1)
      else
        y.regs rFound = x.regs rFound ∧ y.regs rChild = x.regs rChild ∧
          y.regs rVal = x.regs rVal) ∧
      (if leafFlag base t x.mem u = 0 then
        y.regs rCur = childAt base t x.mem u slot ∧ y.regs rActive = x.regs rActive
      else y.regs rActive = 0) := by
  have ha_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
  set m := numKeys base t x.mem u
  set slot := slotCount base t x.mem u k m
  have hslot_le := slotCount_le base t x.mem u k m
  have hslot_le2 : slot ≤ 2 * t - 1 := by nat_farkas
  have hslot_le3 : slotCount base t x.mem u k (numKeys base t x.mem u) ≤ 2 * t - 1 := hslot_le2
  have hm_le' : numKeys base t x.mem u ≤ 2 * t - 1 := hm_le
  have hfk := hbdd.2 (nodeAddr base t u + 1 + slotCount base t x.mem u k (numKeys base t x.mem u))
  have hfv :=
    hbdd.2 (nodeAddr base t u + 2 * t + slotCount base t x.mem u k (numKeys base t x.mem u))
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  unfold predStep
  wram_call (loadAndScan_spec (capNodes := capNodes) ht hu_cap hm_le)
    with x₂ ⟨hb₂, hmem₂, hz₂, ho₂, hb₂_reg, hd₂, hst₂, hk₂, -, hsrc₂, hnk₂, hslot₂, hreg₂⟩
  wram_exec * (disch := nat_farkas_disch) [predCandidate,
    id (by nat_farkas : nodeAddr base t u + 2 - 1 = nodeAddr base t u + 1),
    id (by nat_farkas : nodeAddr base t u + 2 + t + t - 1 = nodeAddr base t u + (2 * t + 1)),
    id (by nat_farkas : nodeAddr base t u + (2 * t + 1) - 1 = nodeAddr base t u + 2 * t)]
  all_goals
    wram_call (lookupDescendOrStop_spec (capNodes := capNodes) (u := u) (slot := slot) ht hu_cap
        hslot_le2) with y ⟨hby, hmemy, hzy, hoy, hby_r, hdy, hsty, hky, hfndy, hvaly, hdesc⟩
  all_goals try (wram_bounded <;> nat_farkas)
  all_goals
    have hchild := (by assumption : ExecWithin w lookupDescendOrStop _ y _).regs_eq
      (lookupDescendOrStop_preserves rChild (by decide))
    simp only [Data.set_mem, hmem₂] at hmemy hdesc
    wram_simp (disch := nat_farkas_disch)
      [hb₂_reg, hst₂, hk₂, hreg₂] at hby_r hsty hky hfndy hvaly hchild hdesc
  · have hc' : 0 < slot := hc
    have hk1 : keyAt base t x.mem u (slot - 1) = x.mem (nodeAddr base t u + 1 + slot) := by
      unfold keyAt
      congr 1
      omega
    have hv1 : valAt base t x.mem u (slot - 1) = x.mem (nodeAddr base t u + 2 * t + slot) := by
      unfold valAt
      congr 1
      omega
    exact fun _ => ⟨by nat_farkas, hby, hmemy, hzy, hoy, hby_r, hdy, hsty, hky,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
         exact ⟨hfndy, hchild.trans hk1.symm, hvaly.trans hv1.symm⟩, hdesc⟩
  · exact fun _ => ⟨by nat_farkas, hby, hmemy, hzy, hoy, hby_r, hdy, hsty, hky,
      by rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact ⟨hfndy, hchild, hvaly⟩, hdesc⟩

private def predLoop : Code .standard 20 := ram[
  while rZero < rActive do [⟪predStep⟫] ]

private theorem predLoop_spec {l w base capNodes t u k : ℕ} {x : Data 20} {c : Option (ℕ × ℕ)}
    (ht : 2 ≤ t) (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hv : ValidNode l base t x.mem u) (hs : SortedNode l base t x.mem u)
    (hcap : readNodeSet l base t x.mem u ⊆ Finset.range capNodes)
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t) (hkey : x.regs rKey = k)
    (hcur : x.regs rCur = u) (hact : x.regs rActive = 1) (hc : Cand c x) :
    ∃ y, ExecWithin w predLoop x y ((16 * t + 27) * (l + 1) + 2) ∧
      y.Bounded w ∧ y.mem = x.mem ∧
      y.regs rBase = base ∧ y.regs rDeg = t ∧
      Cand ((BTree.pred? k (readTree l base t x.mem u)).or c) y := by
  induction l generalizing u x c with
  | zero =>
    have hu_cap : u < capNodes :=
      Finset.mem_range.mp (hcap (self_mem_readNodeSet 0 base t x.mem u))
    obtain ⟨x₁, hstep, hb₁, hmem₁, hz₁, ho₁, hbase₁, hd₁, hst₁, hk₁, hcand, hbr⟩ :=
      predStep_spec ht hu_cap hv.numKeys_le hbdd hfit hz ho hbase hdeg hstride hkey hcur
    have hsc := slotCount_spec (k := k) (fun _ _ => hs.keys_strict) _ le_rfl
    simp only [hv.leafFlag_eq, Nat.one_ne_zero, ↓reduceIte] at hbr
    refine ⟨x₁, (hstep.loop_iter (by simp only [Cond.holds_lt, hz, hact, Nat.zero_lt_one])
      (ExecWithin.loop_exit (by simp only [Cond.holds_lt, hz₁, hbr, Nat.lt_irrefl,
        not_false_eq_true]))).mono (by omega), hb₁, hmem₁, hbase₁, hd₁, ?_⟩
    rw [pred?_readTree_zero hs hsc.1 hsc.2.1 hsc.2.2]
    split_ifs at hcand ⊢ with h0
    · exact ⟨by simp [hcand.1], by simp [hcand.2.1], by simp [hcand.2.2]⟩
    · exact ⟨hcand.1.trans hc.1, hcand.2.1.trans hc.2.1, hcand.2.2.trans hc.2.2⟩
  | succ l ih =>
    have hu_cap : u < capNodes :=
      Finset.mem_range.mp (hcap (self_mem_readNodeSet (l + 1) base t x.mem u))
    obtain ⟨x₁, hstep, hb₁, hmem₁, hz₁, ho₁, hbase₁, hd₁, hst₁, hk₁, hcand, hbr⟩ :=
      predStep_spec ht hu_cap hv.numKeys_le hbdd hfit hz ho hbase hdeg hstride hkey hcur
    have hsc := slotCount_spec (k := k) (fun _ _ => hs.keys_strict) _ le_rfl
    simp only [hv.leafFlag_eq, Nat.succ_ne_zero, ↓reduceIte] at hbr
    obtain ⟨hcur₁, hact₁⟩ := hbr
    set slot := slotCount base t x.mem u k (numKeys base t x.mem u)
    have hslot_lt1 : slot < numKeys base t x.mem u + 1 := Nat.lt_succ_of_le hsc.1
    have hc₁ : Cand (if 0 < slot then
        some (keyAt base t x.mem u (slot - 1), valAt base t x.mem u (slot - 1)) else c) x₁ := by
      split_ifs at hcand ⊢ with h0
      · exact ⟨by simp [hcand.1], by simp [hcand.2.1], by simp [hcand.2.2]⟩
      · exact ⟨hcand.1.trans hc.1, hcand.2.1.trans hc.2.1, hcand.2.2.trans hc.2.2⟩
    obtain ⟨y, hy, hby, hmemy, hbasey, hdy, hcy⟩ :=
      ih hb₁ (hmem₁ ▸ hv.child_valid hslot_lt1) (hmem₁ ▸ hs.child_sorted hslot_lt1)
        (hmem₁ ▸ (child_subset_readNodeSet l base t x.mem u slot hslot_lt1).trans hcap)
        hz₁ ho₁ hbase₁ hd₁ hst₁ hk₁ hcur₁ (hact₁.trans hact) hc₁
    rw [hmem₁] at hcy
    refine ⟨y, (hstep.loop_iter (by simp only [Cond.holds_lt, hz, hact, Nat.zero_lt_one])
      hy).mono (by rw [Nat.mul_succ _ (l + 1)]; nat_farkas), hby, hmemy.trans hmem₁, hbasey, hdy,
      ?_⟩
    rw [pred?_readTree_succ hs hsc.1 hsc.2.1 hsc.2.2, Option.or_assoc]
    convert hcy using 2
    split_ifs <;> simp

/-- Find the greatest entry with key strictly below `rKey` in the arena at `rBase` of minimum
degree `rDeg`, setting `rFound` (`1`, or `0` when there is none), `rKey` and `rVal` (the entry,
or `0`) without modifying memory. -/
def predCode : Code .standard 20 := ram[
  rZero ← #0;
  rOne ← #1;
  rFound ← #0;
  rChild ← #0;
  rVal ← #0;
  rTmp1 ← rBase + rOne;
  rCnt ← *rTmp1;
  if rCnt = rZero then [
    rZero ← #0
  ] else [
    rStride ← rDeg + rDeg;
    rTmp1 ← rStride + rStride;
    rStride ← rStride + rTmp1;
    rCur ← *rBase;
    rActive ← #1;
    ⟪predLoop⟫
  ];
  rKey ← rChild ]

/-- `predCode` evaluates `BTree.pred? k tr` in at most `(16 * t + 27) * tr.height + 17` standard
Word-RAM instructions without modifying memory, preserving `Rep`. -/
theorem predCode_spec {w base capNodes t k : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) (hkey : x.regs rKey = k) :
    ∃ y, ExecWithin w predCode x y ((16 * t + 27) * tr.height + 17) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.pred? k tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.pred? k tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.pred? k tr).map Prod.snd).getD 0 := by
  have ⟨hbdd, ht, hbase, hdeg, hfit, hcnt_le, hspec⟩ := hr
  have h2 : 2 ≤ arenaWords t capNodes := Nat.le_add_right 2 _
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  rcases hspec with ⟨hcnt0, rfl⟩ | ⟨hcnt_pos, l, rfl, hv, hs, hrange⟩
  · wram_exec * (disch := nat_farkas_disch) [predCode, hcnt0]
    exact fun hb => ⟨by nat_farkas,
      ⟨hb, ht, by regs_frame, by regs_frame, hfit, hcnt_le, Or.inl ⟨hcnt0, rfl⟩⟩,
      rfl, by wram_simp (disch := nat_farkas_disch) [BTree.pred?_leaf]; rfl,
      by wram_simp (disch := nat_farkas_disch) [BTree.pred?_leaf]; rfl,
      by wram_simp (disch := nat_farkas_disch) [BTree.pred?_leaf]; rfl⟩
  · have hst_le := stride_le_arena (base := base) (t := t) (by nat_farkas : 1 ≤ capNodes)
    have hcap_sub : readNodeSet l base t x.mem (x.mem base) ⊆ Finset.range capNodes :=
      hrange.trans (Finset.range_mono hcnt_le)
    wram_exec * (disch := nat_farkas_disch) [predCode,
      id (by nat_farkas : x.mem (base + 1) ≠ 0),
      id (by nat_farkas : t + t + (t + t + (t + t)) = 6 * t)]
    wram_call (predLoop_spec (l := l) (base := base) (capNodes := capNodes) (t := t)
        (u := x.mem base) (k := k) (c := none) ht) with y ⟨hby, hmem_y, hb_y, hd_y, hc_y⟩
    case hbdd =>
      have := hbdd.2 (base + 1)
      have := hbdd.2 base
      wram_bounded <;> nat_farkas
    case hc =>
      unfold Cand
      refine ⟨?_, ?_, ?_⟩ <;> wram_simp (disch := nat_farkas_disch) <;> rfl
    simp only [Data.set_mem] at hmem_y hc_y
    rw [Option.or_none] at hc_y
    obtain ⟨hf, hch, hvl⟩ := hc_y
    rw [hv.balanced_and_height.2]
    wram_exec * (disch := nat_farkas_disch) []
    refine fun hb => ⟨by nat_farkas,
      ⟨hb, ht, ?_, ?_, hfit, ?_, ?_⟩, hmem_y, ?_, ?_, ?_⟩
    · wram_simp (disch := nat_farkas_disch) [hb_y]
    · wram_simp (disch := nat_farkas_disch) [hd_y]
    · simpa only [Data.set_mem, hmem_y] using hcnt_le
    · simp only [Data.set_mem, hmem_y]
      exact Or.inr ⟨hcnt_pos, l, rfl, hv, hs, hrange⟩
    · wram_simp (disch := nat_farkas_disch) [hf]
    · wram_simp (disch := nat_farkas_disch) [hch]
    · wram_simp (disch := nat_farkas_disch) [hvl]

/-- Logarithmic Word-RAM instruction bound for `predCode`. -/
theorem predCode_log_spec {w base capNodes t k : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) (hkey : x.regs rKey = k) :
    ∃ y, ExecWithin w predCode x y
        ((16 * t + 27) * (Nat.log t ((tr.size + 1) / 2) + 1) + 17) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.pred? k tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.pred? k tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.pred? k tr).map Prod.snd).getD 0 := by
  obtain ⟨y, he, hrep, hmem, hfnd, hk, hval⟩ := predCode_spec hr hkey
  have hle := Nat.mul_le_mul_left (16 * t + 27) hr.height_le_log
  exact ⟨y, he.mono (by nat_farkas), hrep, hmem, hfnd, hk, hval⟩

/-- Complete flat Word-RAM program for the strict predecessor (`predCode` followed by
`halt rFound`). -/
def predProgram : Program .standard 20 := predCode.program rFound

/-- `predCode` does not read the runtime word width `w`. -/
theorem not_readsWidth_predCode : ¬predCode.ReadsWidth := by
  simp [predCode, predLoop, predStep, predCandidate, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
    not_readsWidth_loadAndScan, not_readsWidth_lookupDescendOrStop]

/-- `predCode` is deterministic (`rand`-free). -/
theorem isRandFree_predCode : predCode.IsRandFree := by
  simp [predCode, predLoop, predStep, predCandidate, Code.IsRandFree, isRandFree_loadAndScan,
    isRandFree_lookupDescendOrStop]

/-- `predProgram` does not read the runtime word width `w`. -/
theorem not_readsWidth_predProgram : ¬predProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_predCode rFound

/-- `predProgram` is deterministic (`rand`-free). -/
theorem isRandFree_predProgram : predProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_predCode

/-- Halting flat-program specification of `predProgram`: at most
`(16 * t + 27) * (Nat.log t ((tr.size + 1) / 2) + 1) + 18` Word-RAM instructions, charging the
final `halt`. It halts with `1` if `k` has a strict predecessor and `0` otherwise, with that entry
in `rKey` and `rVal`, memory unchanged and `Rep` preserved. -/
theorem predProgram_spec {w base capNodes t k : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) (hkey : x.regs rKey = k) :
    ∃ y steps,
      Runs w predProgram ⟨0, x⟩ ⟨predCode.size, y⟩ steps ∧
      step w predProgram ⟨predCode.size, y⟩ =
        .halt (if (BTree.pred? k tr).isSome then 1 else 0) ∧
      steps + 1 ≤ (16 * t + 27) * (Nat.log t ((tr.size + 1) / 2) + 1) + 18 ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rKey = ((BTree.pred? k tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.pred? k tr).map Prod.snd).getD 0 := by
  obtain ⟨y, ⟨steps, hle, hexec⟩, hrep, hmem, hfnd, hk, hval⟩ := predCode_log_spec hr hkey
  have hhalt : step w predProgram ⟨0 + predCode.size, y⟩ = .halt (y.regs rFound) :=
    step_halt (by simp [predProgram, Code.program])
  rw [Nat.zero_add, hfnd] at hhalt
  have hruns : Runs w predProgram ⟨0, x⟩ ⟨predCode.size, y⟩ steps := by
    simpa only [Nat.zero_add] using
      hexec.runs (pc := 0) (p := predProgram) (Program.Contains.self _).append_left
  exact ⟨y, steps, hruns, hhalt, by nat_farkas, hrep, hmem, hk, hval⟩

/-! ## Successor -/

/-- Number of keys of node `u` that are at most `k`. -/
private def succSlot (base t : ℕ) (mem : ℕ → ℕ) (u k : ℕ) : ℕ :=
  if slotCount base t mem u k (numKeys base t mem u) < numKeys base t mem u ∧
      keyAt base t mem u (slotCount base t mem u k (numKeys base t mem u)) = k then
    slotCount base t mem u k (numKeys base t mem u) + 1
  else slotCount base t mem u k (numKeys base t mem u)

private theorem succSlot_spec {base t : ℕ} {mem : ℕ → ℕ} {u k : ℕ}
    (hkeys : ∀ i₁ i₂, i₁ < i₂ → i₂ < numKeys base t mem u →
      keyAt base t mem u i₁ < keyAt base t mem u i₂) :
    succSlot base t mem u k ≤ numKeys base t mem u ∧
      (∀ i < succSlot base t mem u k, keyAt base t mem u i ≤ k) ∧
      (∀ i, succSlot base t mem u k ≤ i → i < numKeys base t mem u →
        k < keyAt base t mem u i) := by
  obtain ⟨hle, hlt, hge⟩ := slotCount_spec (k := k) hkeys _ le_rfl
  unfold succSlot
  split_ifs with h
  · refine ⟨h.1, fun i hi => ?_, fun i hi him => ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | h'
      · exact (hlt i h').le
      · exact h' ▸ h.2.le
    · exact h.2 ▸ hkeys _ i hi him
  · refine ⟨hle, fun i hi => (hlt i hi).le, fun i hi him => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with h' | h'
    · exact (hge _ le_rfl (h'.trans him)).trans_lt (hkeys _ i h' him)
    · exact lt_of_le_of_ne (hge i hi him) fun heq => h ⟨h' ▸ him, h' ▸ heq.symm⟩

/-- With `rSrc = nodeAddr u + 2`, `rNumK = numKeys u` and `rSlot` the number of keys below
`rKey`, step `rSlot` past a key equal to `rKey`. -/
private def succAdjust : Code .standard 20 := ram[
  if rSlot < rNumK then [
    rTmp1 ← rSrc + rSlot;
    rTmp2 ← *rTmp1;
    if rTmp2 = rKey then [
      rSlot ← rSlot + rOne
    ] else [
      rZero ← #0
    ]
  ] else [
    rZero ← #0
  ] ]

private theorem succAdjust_spec {w base capNodes t u k : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hu_cap : u < capNodes) (hm_le : numKeys base t x.mem u ≤ 2 * t - 1)
    (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1) (hkey : x.regs rKey = k)
    (hsrc : x.regs rSrc = nodeAddr base t u + 2)
    (hnk : x.regs rNumK = numKeys base t x.mem u)
    (hslot : x.regs rSlot = slotCount base t x.mem u k (numKeys base t x.mem u)) :
    ∃ y, ExecWithin w succAdjust x y 6 ∧
      y.Bounded w ∧ y.mem = x.mem ∧ y.regs rZero = 0 ∧
      y.regs rSlot = succSlot base t x.mem u k ∧
      ∀ reg : Fin 20, reg ∉ ([rTmp1, rTmp2, rSlot, rZero] : List (Fin 20)) →
        y.regs reg = x.regs reg := by
  have ha_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
  have hslot_le := slotCount_le base t x.mem u k (numKeys base t x.mem u)
  apply WP.exists_execWithin_preserves
    (P := fun reg => reg ∉ ([rTmp1, rTmp2, rSlot, rZero] : List (Fin 20))) (by decide)
  refine WP.bounded hbdd ?_
  wram_exec * (disch := nat_farkas_disch) [succAdjust]
  all_goals refine fun hb => ⟨by nat_farkas, fun hkeep =>
    ⟨hb, rfl, by wram_simp (disch := nat_farkas_disch) [hz], ?_, hkeep⟩⟩
  all_goals
    unfold succSlot keyAt
    wram_simp (disch := nat_farkas_disch) [hslot]
    split_ifs <;> first | rfl | tauto

private theorem succSlot_le (base t : ℕ) (mem : ℕ → ℕ) (u k : ℕ) :
    succSlot base t mem u k ≤ numKeys base t mem u := by
  have := slotCount_le base t mem u k (numKeys base t mem u)
  unfold succSlot
  split_ifs with h
  exacts [h.1, this]

/-- With `rSrc = nodeAddr u + 2`, `rNumK = numKeys u` and `rSlot = slot`, record entry `slot` of
node `u` as the candidate when `slot < numKeys u`. -/
private def succCandidate : Code .standard 20 := ram[
  if rSlot < rNumK then [
    rTmp1 ← rSrc + rSlot;
    rChild ← *rTmp1;
    rTmp1 ← rSrc + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 - rOne;
    rTmp1 ← rTmp1 + rSlot;
    rVal ← *rTmp1;
    rFound ← #1
  ] else [
    rZero ← #0
  ] ]

private def succStep : Code .standard 20 := ram[
  ⟪loadAndScan⟫;
  ⟪succAdjust⟫;
  ⟪succCandidate⟫;
  ⟪lookupDescendOrStop⟫ ]

private theorem succStep_spec {w base capNodes t u k : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hu_cap : u < capNodes) (hm_le : numKeys base t x.mem u ≤ 2 * t - 1)
    (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t) (hkey : x.regs rKey = k) (hcur : x.regs rCur = u) :
    ∃ y, ExecWithin w succStep x y (16 * t + 29) ∧
      y.Bounded w ∧
      y.mem = x.mem ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      y.regs rBase = base ∧ y.regs rDeg = t ∧
      y.regs rStride = 6 * t ∧ y.regs rKey = k ∧
      (if succSlot base t x.mem u k < numKeys base t x.mem u then
        y.regs rFound = 1 ∧ y.regs rChild = keyAt base t x.mem u (succSlot base t x.mem u k) ∧
          y.regs rVal = valAt base t x.mem u (succSlot base t x.mem u k)
      else
        y.regs rFound = x.regs rFound ∧ y.regs rChild = x.regs rChild ∧
          y.regs rVal = x.regs rVal) ∧
      (if leafFlag base t x.mem u = 0 then
        y.regs rCur = childAt base t x.mem u (succSlot base t x.mem u k) ∧
          y.regs rActive = x.regs rActive
      else y.regs rActive = 0) := by
  have ha_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
  have hslot_le := succSlot_le base t x.mem u k
  have hslot_le2 : succSlot base t x.mem u k ≤ 2 * t - 1 := by nat_farkas
  have hfk := hbdd.2 (nodeAddr base t u + 2 + succSlot base t x.mem u k)
  have hfv := hbdd.2 (nodeAddr base t u + (2 * t + 1) + succSlot base t x.mem u k)
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  unfold succStep
  wram_call (loadAndScan_spec (capNodes := capNodes) ht hu_cap hm_le)
    with x₂ ⟨hb₂, hmem₂, hz₂, ho₂, hb₂_reg, hd₂, hst₂, hk₂, -, hsrc₂, hnk₂, hslot₂, hreg₂⟩
  wram_call (succAdjust_spec (capNodes := capNodes) (u := u) (k := k) ht hu_cap
      (by rw [hmem₂]; exact hm_le) hb₂ hfit hz₂ ho₂ hk₂ hsrc₂ (by rw [hmem₂]; exact hnk₂)
      (by rw [hmem₂]; exact hslot₂)) with x₃ ⟨hb₃, hmem₃, hz₃, hslot₃, hreg₃⟩
  simp only [hmem₂] at hmem₃ hslot₃
  have hsrc₃ := (hreg₃ rSrc (by decide)).trans hsrc₂
  have hnk₃ := (hreg₃ rNumK (by decide)).trans hnk₂
  have ho₃ := (hreg₃ rOne (by decide)).trans ho₂
  have hd₃ := (hreg₃ rDeg (by decide)).trans hd₂
  wram_exec * (disch := nat_farkas_disch) [succCandidate,
    id (by nat_farkas : nodeAddr base t u + 2 + t + t - 1 = nodeAddr base t u + (2 * t + 1))]
  all_goals
    wram_call (lookupDescendOrStop_spec (capNodes := capNodes) (u := u)
        (slot := succSlot base t x.mem u k) ht hu_cap hslot_le2)
      with y ⟨hby, hmemy, hzy, hoy, hby_r, hdy, hsty, hky, hfndy, hvaly, hdesc⟩
  all_goals try (wram_bounded <;> nat_farkas)
  all_goals
    have hchild := (by assumption : ExecWithin w lookupDescendOrStop _ y _).regs_eq
      (lookupDescendOrStop_preserves rChild (by decide))
    simp only [Data.set_mem, hmem₃] at hmemy hdesc
    wram_simp (disch := nat_farkas_disch)
      [hreg₃, hb₂_reg, hst₂, hk₂, hreg₂] at hby_r hsty hky hfndy hvaly hchild hdesc
  · exact fun _ => ⟨by nat_farkas, hby, hmemy, hzy, hoy, hby_r, hdy, hsty, hky,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact ⟨hfndy, hchild, hvaly⟩, hdesc⟩
  · exact fun _ => ⟨by nat_farkas, hby, hmemy, hzy, hoy, hby_r, hdy, hsty, hky,
      by rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact ⟨hfndy, hchild, hvaly⟩, hdesc⟩


private def succLoop : Code .standard 20 := ram[
  while rZero < rActive do [⟪succStep⟫] ]

private theorem succLoop_spec {l w base capNodes t u k : ℕ} {x : Data 20} {c : Option (ℕ × ℕ)}
    (ht : 2 ≤ t) (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hv : ValidNode l base t x.mem u) (hs : SortedNode l base t x.mem u)
    (hcap : readNodeSet l base t x.mem u ⊆ Finset.range capNodes)
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t) (hkey : x.regs rKey = k)
    (hcur : x.regs rCur = u) (hact : x.regs rActive = 1) (hc : Cand c x) :
    ∃ y, ExecWithin w succLoop x y ((16 * t + 31) * (l + 1) + 2) ∧
      y.Bounded w ∧ y.mem = x.mem ∧
      y.regs rBase = base ∧ y.regs rDeg = t ∧
      Cand ((BTree.succ? k (readTree l base t x.mem u)).or c) y := by
  induction l generalizing u x c with
  | zero =>
    have hu_cap : u < capNodes :=
      Finset.mem_range.mp (hcap (self_mem_readNodeSet 0 base t x.mem u))
    obtain ⟨x₁, hstep, hb₁, hmem₁, hz₁, ho₁, hbase₁, hd₁, hst₁, hk₁, hcand, hbr⟩ :=
      succStep_spec ht hu_cap hv.numKeys_le hbdd hfit hz ho hbase hdeg hstride hkey hcur
    have hsc := succSlot_spec (k := k) (fun _ _ => hs.keys_strict)
    simp only [hv.leafFlag_eq, Nat.one_ne_zero, ↓reduceIte] at hbr
    refine ⟨x₁, (hstep.loop_iter (by simp only [Cond.holds_lt, hz, hact, Nat.zero_lt_one])
      (ExecWithin.loop_exit (by simp only [Cond.holds_lt, hz₁, hbr, Nat.lt_irrefl,
        not_false_eq_true]))).mono (by omega), hb₁, hmem₁, hbase₁, hd₁, ?_⟩
    rw [succ?_readTree_zero hs hsc.1 hsc.2.1 hsc.2.2]
    split_ifs at hcand ⊢ with h0
    · exact ⟨by simp [hcand.1], by simp [hcand.2.1], by simp [hcand.2.2]⟩
    · exact ⟨hcand.1.trans hc.1, hcand.2.1.trans hc.2.1, hcand.2.2.trans hc.2.2⟩
  | succ l ih =>
    have hu_cap : u < capNodes :=
      Finset.mem_range.mp (hcap (self_mem_readNodeSet (l + 1) base t x.mem u))
    obtain ⟨x₁, hstep, hb₁, hmem₁, hz₁, ho₁, hbase₁, hd₁, hst₁, hk₁, hcand, hbr⟩ :=
      succStep_spec ht hu_cap hv.numKeys_le hbdd hfit hz ho hbase hdeg hstride hkey hcur
    have hsc := succSlot_spec (k := k) (fun _ _ => hs.keys_strict)
    simp only [hv.leafFlag_eq, Nat.succ_ne_zero, ↓reduceIte] at hbr
    obtain ⟨hcur₁, hact₁⟩ := hbr
    set slot := succSlot base t x.mem u k
    have hslot_lt1 : slot < numKeys base t x.mem u + 1 := Nat.lt_succ_of_le hsc.1
    have hc₁ : Cand (if slot < numKeys base t x.mem u then
        some (keyAt base t x.mem u slot, valAt base t x.mem u slot) else c) x₁ := by
      split_ifs at hcand ⊢ with h0
      · exact ⟨by simp [hcand.1], by simp [hcand.2.1], by simp [hcand.2.2]⟩
      · exact ⟨hcand.1.trans hc.1, hcand.2.1.trans hc.2.1, hcand.2.2.trans hc.2.2⟩
    obtain ⟨y, hy, hby, hmemy, hbasey, hdy, hcy⟩ :=
      ih hb₁ (hmem₁ ▸ hv.child_valid hslot_lt1) (hmem₁ ▸ hs.child_sorted hslot_lt1)
        (hmem₁ ▸ (child_subset_readNodeSet l base t x.mem u slot hslot_lt1).trans hcap)
        hz₁ ho₁ hbase₁ hd₁ hst₁ hk₁ hcur₁ (hact₁.trans hact) hc₁
    rw [hmem₁] at hcy
    refine ⟨y, (hstep.loop_iter (by simp only [Cond.holds_lt, hz, hact, Nat.zero_lt_one])
      hy).mono (by rw [Nat.mul_succ _ (l + 1)]; nat_farkas), hby, hmemy.trans hmem₁, hbasey, hdy,
      ?_⟩
    rw [succ?_readTree_succ hs hsc.1 hsc.2.1 hsc.2.2, Option.or_assoc]
    convert hcy using 2
    split_ifs <;> simp

/-- Find the least entry with key strictly above `rKey` in the arena at `rBase` of minimum
degree `rDeg`, setting `rFound` (`1`, or `0` when there is none), `rKey` and `rVal` (the entry,
or `0`) without modifying memory. -/
def succCode : Code .standard 20 := ram[
  rZero ← #0;
  rOne ← #1;
  rFound ← #0;
  rChild ← #0;
  rVal ← #0;
  rTmp1 ← rBase + rOne;
  rCnt ← *rTmp1;
  if rCnt = rZero then [
    rZero ← #0
  ] else [
    rStride ← rDeg + rDeg;
    rTmp1 ← rStride + rStride;
    rStride ← rStride + rTmp1;
    rCur ← *rBase;
    rActive ← #1;
    ⟪succLoop⟫
  ];
  rKey ← rChild ]

/-- `succCode` evaluates `BTree.succ? k tr` in at most `(16 * t + 31) * tr.height + 17` standard
Word-RAM instructions without modifying memory, preserving `Rep`. -/
theorem succCode_spec {w base capNodes t k : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) (hkey : x.regs rKey = k) :
    ∃ y, ExecWithin w succCode x y ((16 * t + 31) * tr.height + 17) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.succ? k tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.succ? k tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.succ? k tr).map Prod.snd).getD 0 := by
  have ⟨hbdd, ht, hbase, hdeg, hfit, hcnt_le, hspec⟩ := hr
  have h2 : 2 ≤ arenaWords t capNodes := Nat.le_add_right 2 _
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  rcases hspec with ⟨hcnt0, rfl⟩ | ⟨hcnt_pos, l, rfl, hv, hs, hrange⟩
  · wram_exec * (disch := nat_farkas_disch) [succCode, hcnt0]
    exact fun hb => ⟨by nat_farkas,
      ⟨hb, ht, by regs_frame, by regs_frame, hfit, hcnt_le, Or.inl ⟨hcnt0, rfl⟩⟩,
      rfl, by wram_simp (disch := nat_farkas_disch) [BTree.succ?_leaf]; rfl,
      by wram_simp (disch := nat_farkas_disch) [BTree.succ?_leaf]; rfl,
      by wram_simp (disch := nat_farkas_disch) [BTree.succ?_leaf]; rfl⟩
  · have hst_le := stride_le_arena (base := base) (t := t) (by nat_farkas : 1 ≤ capNodes)
    have hcap_sub : readNodeSet l base t x.mem (x.mem base) ⊆ Finset.range capNodes :=
      hrange.trans (Finset.range_mono hcnt_le)
    wram_exec * (disch := nat_farkas_disch) [succCode,
      id (by nat_farkas : x.mem (base + 1) ≠ 0),
      id (by nat_farkas : t + t + (t + t + (t + t)) = 6 * t)]
    wram_call (succLoop_spec (l := l) (base := base) (capNodes := capNodes) (t := t)
        (u := x.mem base) (k := k) (c := none) ht) with y ⟨hby, hmem_y, hb_y, hd_y, hc_y⟩
    case hbdd =>
      have := hbdd.2 (base + 1)
      have := hbdd.2 base
      wram_bounded <;> nat_farkas
    case hc =>
      unfold Cand
      refine ⟨?_, ?_, ?_⟩ <;> wram_simp (disch := nat_farkas_disch) <;> rfl
    simp only [Data.set_mem] at hmem_y hc_y
    rw [Option.or_none] at hc_y
    obtain ⟨hf, hch, hvl⟩ := hc_y
    rw [hv.balanced_and_height.2]
    wram_exec * (disch := nat_farkas_disch) []
    refine fun hb => ⟨by nat_farkas,
      ⟨hb, ht, ?_, ?_, hfit, ?_, ?_⟩, hmem_y, ?_, ?_, ?_⟩
    · wram_simp (disch := nat_farkas_disch) [hb_y]
    · wram_simp (disch := nat_farkas_disch) [hd_y]
    · simpa only [Data.set_mem, hmem_y] using hcnt_le
    · simp only [Data.set_mem, hmem_y]
      exact Or.inr ⟨hcnt_pos, l, rfl, hv, hs, hrange⟩
    · wram_simp (disch := nat_farkas_disch) [hf]
    · wram_simp (disch := nat_farkas_disch) [hch]
    · wram_simp (disch := nat_farkas_disch) [hvl]

/-- Logarithmic Word-RAM instruction bound for `succCode`. -/
theorem succCode_log_spec {w base capNodes t k : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) (hkey : x.regs rKey = k) :
    ∃ y, ExecWithin w succCode x y
        ((16 * t + 31) * (Nat.log t ((tr.size + 1) / 2) + 1) + 17) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.succ? k tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.succ? k tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.succ? k tr).map Prod.snd).getD 0 := by
  obtain ⟨y, he, hrep, hmem, hfnd, hk, hval⟩ := succCode_spec hr hkey
  have hle := Nat.mul_le_mul_left (16 * t + 31) hr.height_le_log
  exact ⟨y, he.mono (by nat_farkas), hrep, hmem, hfnd, hk, hval⟩

/-- Complete flat Word-RAM program for the strict successor (`succCode` followed by
`halt rFound`). -/
def succProgram : Program .standard 20 := succCode.program rFound

/-- `succCode` does not read the runtime word width `w`. -/
theorem not_readsWidth_succCode : ¬succCode.ReadsWidth := by
  simp [succCode, succLoop, succStep, succAdjust, succCandidate, Code.ReadsWidth, Op.ReadsWidth,
    Op.bin, not_readsWidth_loadAndScan, not_readsWidth_lookupDescendOrStop]

/-- `succCode` is deterministic (`rand`-free). -/
theorem isRandFree_succCode : succCode.IsRandFree := by
  simp [succCode, succLoop, succStep, succAdjust, succCandidate, Code.IsRandFree,
    isRandFree_loadAndScan, isRandFree_lookupDescendOrStop]

/-- `succProgram` does not read the runtime word width `w`. -/
theorem not_readsWidth_succProgram : ¬succProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_succCode rFound

/-- `succProgram` is deterministic (`rand`-free). -/
theorem isRandFree_succProgram : succProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_succCode

/-- Halting flat-program specification of `succProgram`: at most
`(16 * t + 31) * (Nat.log t ((tr.size + 1) / 2) + 1) + 18` Word-RAM instructions, charging the
final `halt`. It halts with `1` if `k` has a strict successor and `0` otherwise, with that entry
in `rKey` and `rVal`, memory unchanged and `Rep` preserved. -/
theorem succProgram_spec {w base capNodes t k : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) (hkey : x.regs rKey = k) :
    ∃ y steps,
      Runs w succProgram ⟨0, x⟩ ⟨succCode.size, y⟩ steps ∧
      step w succProgram ⟨succCode.size, y⟩ =
        .halt (if (BTree.succ? k tr).isSome then 1 else 0) ∧
      steps + 1 ≤ (16 * t + 31) * (Nat.log t ((tr.size + 1) / 2) + 1) + 18 ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rKey = ((BTree.succ? k tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.succ? k tr).map Prod.snd).getD 0 := by
  obtain ⟨y, ⟨steps, hle, hexec⟩, hrep, hmem, hfnd, hk, hval⟩ := succCode_log_spec hr hkey
  have hhalt : step w succProgram ⟨0 + succCode.size, y⟩ = .halt (y.regs rFound) :=
    step_halt (by simp [succProgram, Code.program])
  rw [Nat.zero_add, hfnd] at hhalt
  have hruns : Runs w succProgram ⟨0, x⟩ ⟨succCode.size, y⟩ steps := by
    simpa only [Nat.zero_add] using
      hexec.runs (pc := 0) (p := succProgram) (Program.Contains.self _).append_left
  exact ⟨y, steps, hruns, hhalt, by nat_farkas, hrep, hmem, hk, hval⟩

end Cslib.DataStructure.BTree.WordRAM
