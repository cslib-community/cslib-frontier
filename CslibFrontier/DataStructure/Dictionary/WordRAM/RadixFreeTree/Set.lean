/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.RadixFreeTree.Layout
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# Point-Update (`freeTreeSetGenProg`) for Height-5 `B`-ary `RadixFreeTree`

This module implements and verifies the deterministic `O(nodeChunks)` bottom-up point-update
routine `freeTreeSetGenProg` for height-`5` `B`-ary free-slot radix trees over
`Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree.Layout` and
`ResizableSuccinct.writeBitSliceGenProg`.

## Main definitions

* `freeTreeSetAtGenProg`, `freeTreeSetGenProg`: deterministic `O(nodeChunks)` point-update
  programs flipping leaf slot `slot < p.B ^ 6` and updating summary bits along the root path.

## Main results

* `realizesBounded_freeTreeSetAt`, `realizesBounded_freeTreeSetGen`: `RealizesBounded .exact`
  (`¬ReadsWidth`) certificates.
* `framedTriple_freeTreeSetGen`, `freeTreeSetGenProg_spec`: `Memory.FramedTriple` and pure
  functional correctness specifications against `FreeSlotTree.setSlot`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

/-- Recursive height-`h` `freeTreeSet` program setting slot `slot` to `occBit` (`0` = free). -/
def freeTreeSetAtGenProg : (h : ℕ) → FreeTreeParams × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | 0, (p, (nodeIdx, (slot, occBit))) =>
    if nodeIdx ≤ p.maxNodeIdx ∧ slot < p.B then do
      let bitIdx ← pure (nodeIdx * p.B + slot)
      writeBitSliceGenProg
        (((p.frp.base + p.offTree, (bitIdx / p.frp.w, bitIdx % p.frp.w)), (1, p.frp.w)),
          occBit &&& 1)
    else pure ()
  | h + 1, (p, (nodeIdx, (slot, occBit))) => do
    let powH ← powLitProg (h + 1) p.B
    let childOff := slot / powH
    let childSlot := slot % powH
    let childNode := nodeIdx * p.B + childOff
    if nodeIdx ≤ p.maxNodeIdx ∧ childOff < p.B ∧ childNode ≤ p.maxNodeIdx then do
      freeTreeSetAtGenProg h (p, (childNode, (childSlot, occBit)))
      let fz ← nodeFirstZeroProg ((p, h), childNode)
      let sumBit := if fz = p.B then 1 else 0
      let bitIdx ← pure (nodeIdx * p.B + childOff)
      writeBitSliceGenProg
        (((p.frp.base + p.offTree + (h + 1) * p.regWords,
          (bitIdx / p.frp.w, bitIdx % p.frp.w)), (1, p.frp.w)), sumBit)
    else pure ()

/-- Deterministic `O(nodeChunks)` Word-RAM subroutine setting slot `slot < p.B ^ 6` of tree
`treeIdx` to occupancy bit `occBit` (`0` = free, `1` = occupied). -/
def freeTreeSetGenProg : FreeTreeParams × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit :=
  freeTreeSetAtGenProg 5

private theorem memBit_writeBitSlice_self {base w idx val : ℕ} (hw : 0 < w)
    (hval : val < 2) (mem : ℕ → ℕ) :
    memBit base w (writeBitSlice base (idx / w) (idx % w) 1 w mem val) idx =
      decide (val = 1) := by
  have hrw := readBitSlice_writeBitSlice_self base (idx / w) (idx % w) 1 w mem hval
  unfold readBitSlice at hrw
  have hmod : idx % w < w := Nat.mod_lt _ hw
  have hmin : min 1 (w - idx % w) = 1 := Nat.min_eq_left (by omega)
  have hp1 : 2 ^ 1 - 1 = 1 := rfl
  simp only [hmin, Nat.sub_self, Nat.pow_zero, Nat.and_zero, Nat.zero_shiftLeft,
    Nat.xor_zero, hp1, Nat.shiftRight_and_one] at hrw
  unfold memBit
  rcases Nat.eq_zero_or_pos val with rfl | hpos
  · cases h : (writeBitSlice base (idx / w) (idx % w) 1 w mem 0 (base + idx / w)).testBit
        (idx % w) <;> simp_all
  · have hv1 : val = 1 := by omega
    subst hv1
    cases h : (writeBitSlice base (idx / w) (idx % w) 1 w mem 1 (base + idx / w)).testBit
        (idx % w) <;> simp_all

private theorem memBit_writeBitSlice_ne {base w idx idx' val : ℕ} (hw : 0 < w) (hne : idx' ≠ idx)
    (mem : ℕ → ℕ) :
    memBit base w (writeBitSlice base (idx / w) (idx % w) 1 w mem val) idx' =
      memBit base w mem idx' := by
  have hdisj := readBitSlice_writeBitSlice_of_disjoint (base := base)
    (wOff := idx / w) (bOff := idx % w) (k := 1)
    (wOff' := idx' / w) (bOff' := idx' % w) (k' := 1) (w := w)
    (Nat.mod_lt _ hw) (Nat.mod_lt _ hw) (by
      have h1 : (idx / w) * w + idx % w = idx := by rw [Nat.mul_comm, Nat.div_add_mod]
      have h2 : (idx' / w) * w + idx' % w = idx' := by rw [Nat.mul_comm, Nat.div_add_mod]
      rw [h1, h2]
      omega) mem val
  unfold readBitSlice at hdisj
  have hmin : ∀ r, r < w → min 1 (w - r) = 1 := fun r hr => Nat.min_eq_left (by omega)
  have hp1 : 2 ^ 1 - 1 = 1 := rfl
  simp only [hmin _ (Nat.mod_lt _ hw), Nat.sub_self, Nat.pow_zero, Nat.and_zero,
    Nat.zero_shiftLeft, Nat.xor_zero, hp1, Nat.shiftRight_and_one] at hdisj
  unfold memBit
  cases h : (writeBitSlice base (idx / w) (idx % w) 1 w mem val (base + idx' / w)).testBit
      (idx' % w) <;>
    cases h' : (mem (base + idx' / w)).testBit (idx' % w) <;>
    simp_all

private theorem writeBitSlice_subset_level {p : FreeTreeParams} {frontier lvl nodeIdx off : ℕ}
    (hv : p.Valid frontier)
    (hbd : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B) (hoff : off < p.B) :
    let regBase := p.frp.base + p.offTree + lvl * p.regWords
    Set.Ico (regBase + (nodeIdx * p.B + off) / p.frp.w)
      (regBase + (nodeIdx * p.B + off) / p.frp.w + 2) ⊆ p.levelRegion lvl := by
  intro regBase addr ha
  have hlt_lt := node_bit_lt_total hbd hoff
  have hdiv2 : (nodeIdx * p.B + off) / p.frp.w + 2 ≤ p.regWords :=
    (Nat.add_le_add_right (Nat.div_le_div_right hlt_lt.le) 2).trans hv.regWords_ge
  simp only [FreeTreeParams.levelRegion, Set.mem_Ico, regBase] at ha ⊢
  rw [Nat.succ_mul]
  have ⟨ha1, ha2⟩ := ha
  have hadd : p.frp.base + p.offTree + lvl * p.regWords + ((nodeIdx * p.B + off) / p.frp.w + 2) ≤
      p.frp.base + p.offTree + lvl * p.regWords + p.regWords := Nat.add_le_add_left hdiv2 _
  exact ⟨(Nat.le_add_right _ _).trans ha1, by omega⟩

private theorem extractFreeTreeAt_eq_of_outside_level {p : FreeTreeParams} {frontier : ℕ}
    (hv : p.Valid frontier) {lvl : ℕ} {m₁ m₂ : ℕ → ℕ}
    (heq : ∀ a, a ∉ p.levelRegion lvl → m₁ a = m₂ a)
    {h nodeIdx : ℕ} (hl : h < lvl) (hh : h < 6)
    (hbd : (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B) :
    extractFreeTreeAt p m₁ h nodeIdx = extractFreeTreeAt p m₂ h nodeIdx :=
  extractFreeTreeAt_congr_levels hv hh (fun l hl' a ha => heq a fun hm => by
    simp only [FreeTreeParams.levelRegion, Set.mem_Ico] at ha hm
    have : (l + 1) * p.regWords ≤ lvl * p.regWords := Nat.mul_le_mul_right _ (by omega)
    omega) hbd

private theorem list_head?_mem {α : Type} {l : List α} {a : α} (h : l.head? = some a) : a ∈ l := by
  cases l with
  | nil => cases h
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact List.mem_cons_self ..

private theorem head?_eq_none_iff_any_false {B : ℕ} (f : Fin B → Bool) :
    (BitString.positions f).head? = none ↔ (List.ofFn f).any id = false := by
  cases hd : (BitString.positions f).head? with
  | none =>
    simp only [true_iff, List.any_eq_false]
    intro b hb
    rw [List.mem_ofFn] at hb
    obtain ⟨i, rfl⟩ := hb
    by_contra hnt
    have hm := BitString.mem_positions.mpr hnt
    cases hps : BitString.positions f with
    | nil => rw [hps] at hm; cases hm
    | cons _ _ => rw [hps] at hd; cases hd
  | some c =>
    have hm := list_head?_mem hd
    rw [BitString.mem_positions] at hm
    constructor
    · intro h; cases h
    · intro h
      rw [List.any_eq_false] at h
      exact absurd (h true (List.mem_ofFn.mpr ⟨c, hm⟩)) (by simp)

private theorem firstZeroNodePure_eq_B_iff_hasFree_false {p : FreeTreeParams} {h nodeIdx : ℕ}
    {mem : ℕ → ℕ} :
    (firstZeroNodePure p h nodeIdx p.B mem = p.B) ↔
      (extractFreeTreeAt p mem h nodeIdx).hasFree = false := by
  rw [firstZeroNodePure_eq_head?]
  set f : Fin p.B → Bool := fun i =>
    !memBit (p.frp.base + p.offTree + h * p.regWords) p.frp.w mem (nodeIdx * p.B + i.val)
  have hhas : (extractFreeTreeAt p mem h nodeIdx).hasFree = (List.ofFn f).any id := by
    cases h
    · simp [extractFreeTreeAt, FreeSlotTree.hasFree, f]
    · rfl
  rw [hhas, ← head?_eq_none_iff_any_false f]
  cases hd : (BitString.positions f).head? with
  | none => simp
  | some c => simp [c.isLt.ne]

private theorem freeTreeSet_cost_le (h chunks : ℕ) :
    h * (7 * chunks + 8) + 5 * chunks + 4 ≤ (h + 1) * (7 * chunks + 8) := by
  ring_nf
  omega

private theorem pair_mul_add_inj {B a₁ b₁ a₂ b₂ : ℕ} (hb1 : b₁ < B) (hb2 : b₂ < B)
    (heq : a₁ * B + b₁ = a₂ * B + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : (a₁ * B + b₁) / B = a₁ := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb1, Nat.add_zero]
  have h2 : (a₂ * B + b₂) / B = a₂ := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb2, Nat.add_zero]
  rw [heq] at h1
  have ha := h1.symm.trans h2
  subst ha
  exact ⟨rfl, Nat.add_left_cancel heq⟩

private theorem extractFreeTreeAt_succ_mem_eq {p : FreeTreeParams} {h nodeIdx childOff sumBit : ℕ}
    {s₁ : Memory.State} (hv : p.Valid s₁.frontier) (hh : h + 1 < 6)
    (hnode_lt : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B) (hc_lt : childOff < p.B) :
    let mem₂ := writeBitSlice (p.frp.base + p.offTree + (h + 1) * p.regWords)
      ((nodeIdx * p.B + childOff) / p.frp.w) ((nodeIdx * p.B + childOff) % p.frp.w)
      1 p.frp.w s₁.mem sumBit
    (∀ a, a ∉ p.levelRegion (h + 1) → mem₂ a = s₁.mem a) ∧
      (∀ fc'' : ℕ, (fc'' + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
        extractFreeTreeAt p mem₂ h fc'' = extractFreeTreeAt p s₁.mem h fc'') := by
  intro mem₂
  have hout : ∀ a, a ∉ p.levelRegion (h + 1) → mem₂ a = s₁.mem a := fun a haOut => by
    have hsub : ∀ {x}, x ∈ Set.Ico (p.frp.base + p.offTree + (h + 1) * p.regWords +
        (nodeIdx * p.B + childOff) / p.frp.w)
        (p.frp.base + p.offTree + (h + 1) * p.regWords +
          (nodeIdx * p.B + childOff) / p.frp.w + 2) → x ∈ p.levelRegion (h + 1) :=
      fun hx => writeBitSlice_subset_level hv hnode_lt hc_lt hx
    exact writeBitSlice_outside (fun he => haOut (hsub ⟨by omega, by omega⟩))
      (fun he => haOut (hsub ⟨by omega, by omega⟩))
  exact ⟨hout, fun fc'' hfc'' =>
    extractFreeTreeAt_eq_of_outside_level hv hout (Nat.lt_succ_self h)
      (Nat.lt_of_succ_lt hh) hfc''⟩

private theorem extractFreeTreeAt_succ_sumBit {p : FreeTreeParams} {h nodeIdx slot occBit : ℕ}
    {s s₁ : Memory.State} (hv : p.Valid s.frontier) (hsl : slot < p.B ^ (h + 2))
    (hs1_eq : ∀ fc', (fc' + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      extractFreeTreeAt p s₁.mem h fc' =
        if fc' = nodeIdx * p.B + slot / p.B ^ (h + 1) then
          (extractFreeTreeAt p s.mem h (nodeIdx * p.B + slot / p.B ^ (h + 1))).setSlot
            (occBit &&& 1 == 0) (slot % p.B ^ (h + 1))
        else extractFreeTreeAt p s.mem h fc')
    (hbd : (nodeIdx + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B) :
    let childNode := nodeIdx * p.B + slot / p.B ^ (h + 1)
    let sumBit := if firstZeroNodePure p h childNode p.B s₁.mem = p.B then 1 else 0
    sumBit < 2 ∧
      decide (sumBit = 1) =
        !((extractFreeTreeAt p s.mem h childNode).setSlot (occBit &&& 1 == 0)
          (slot % p.B ^ (h + 1))).hasFree := by
  intro childNode sumBit
  have hc_lt : slot / p.B ^ (h + 1) < p.B :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos hv.B_pos)).mpr (by simpa [Nat.pow_succ'] using hsl)
  have hsum2 : sumBit < 2 := by dsimp only [sumBit]; split_ifs <;> decide
  have hiff := firstZeroNodePure_eq_B_iff_hasFree_false (p := p) (h := h) (nodeIdx := childNode)
    (mem := s₁.mem)
  have hsum_eq : decide (sumBit = 1) = !(extractFreeTreeAt p s₁.mem h childNode).hasFree := by
    dsimp only [sumBit]
    split_ifs with hB
    · simp [hiff.mp hB]
    · simp [Bool.eq_true_of_not_eq_false fun hf => hB (hiff.mpr hf)]
  rw [hsum_eq, hs1_eq childNode (child_bd_le ⟨slot / p.B ^ (h + 1), hc_lt⟩ hbd)]
  dsimp only [childNode]
  simp only [↓reduceIte]
  exact ⟨hsum2, trivial⟩

private theorem extractFreeTreeAt_succ_self_bits {p : FreeTreeParams} {h nodeIdx slot occBit : ℕ}
    {s s₁ : Memory.State} (hv : p.Valid s.frontier)
    (hbd : (nodeIdx + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B) (hsl : slot < p.B ^ (h + 2))
    (hs1_eq : ∀ fc', (fc' + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      extractFreeTreeAt p s₁.mem h fc' =
        if fc' = nodeIdx * p.B + slot / p.B ^ (h + 1) then
          (extractFreeTreeAt p s.mem h (nodeIdx * p.B + slot / p.B ^ (h + 1))).setSlot
            (occBit &&& 1 == 0) (slot % p.B ^ (h + 1))
        else extractFreeTreeAt p s.mem h fc')
    (hs1_top : ∀ a, a ∈ p.levelRegion (h + 1) → s₁.mem a = s.mem a) :
    let childOff := slot / p.B ^ (h + 1)
    let childNode := nodeIdx * p.B + childOff
    let sumBit := if firstZeroNodePure p h childNode p.B s₁.mem = p.B then 1 else 0
    let mem₂ := writeBitSlice (p.frp.base + p.offTree + (h + 1) * p.regWords)
      (childNode / p.frp.w) (childNode % p.frp.w) 1 p.frp.w s₁.mem sumBit
    (fun i : Fin p.B => !memBit (p.frp.base + p.offTree + (h + 1) * p.regWords) p.frp.w mem₂
        (nodeIdx * p.B + i.val)) =
      fun i : Fin p.B => if i.val == childOff then
        ((extractFreeTreeAt p s.mem h childNode).setSlot (occBit &&& 1 == 0)
          (slot % p.B ^ (h + 1))).hasFree
      else !memBit (p.frp.base + p.offTree + (h + 1) * p.regWords) p.frp.w s.mem
        (nodeIdx * p.B + i.val) := by
  intro childOff childNode sumBit mem₂
  have ha := valid_arith hv
  have hnode_lt : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B :=
    Nat.mul_le_mul_right p.B (Nat.succ_le_succ (node_le_maxNodeIdx hv.B_pos hbd))
  obtain ⟨hsum2, hsum_eq⟩ := extractFreeTreeAt_succ_sumBit hv hsl hs1_eq hbd
  funext i
  by_cases hi : i.val = childOff
  · rw [hi]
    have hmb := memBit_writeBitSlice_self
      (base := p.frp.base + p.offTree + (h + 1) * p.regWords) (idx := childNode) ha.1 hsum2 s₁.mem
    rw [hmb, hsum_eq, Bool.not_not]
    simp [childOff, childNode]
  · have hmb := memBit_writeBitSlice_ne
      (base := p.frp.base + p.offTree + (h + 1) * p.regWords) (idx := childNode)
      (idx' := nodeIdx * p.B + i.val) (val := sumBit) ha.1
      (fun h => hi (Nat.add_left_cancel h)) s₁.mem
    rw [hmb]
    simp only [hi, beq_iff_eq, ↓reduceIte, memBit,
      hs1_top _ (mem_level_of_in_bounds hv hnode_lt i.isLt)]

private theorem extractFreeTreeAt_succ_self {p : FreeTreeParams} {h nodeIdx slot occBit : ℕ}
    {s s₁ : Memory.State} (hv : p.Valid s.frontier) (hh : h + 1 < 6)
    (hbd : (nodeIdx + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B) (hsl : slot < p.B ^ (h + 2))
    (hs1_fr : s₁.frontier = s.frontier)
    (hs1_eq : ∀ fc', (fc' + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      extractFreeTreeAt p s₁.mem h fc' =
        if fc' = nodeIdx * p.B + slot / p.B ^ (h + 1) then
          (extractFreeTreeAt p s.mem h (nodeIdx * p.B + slot / p.B ^ (h + 1))).setSlot
            (occBit &&& 1 == 0) (slot % p.B ^ (h + 1))
        else extractFreeTreeAt p s.mem h fc')
    (hs1_top : ∀ a, a ∈ p.levelRegion (h + 1) → s₁.mem a = s.mem a) :
    let childOff := slot / p.B ^ (h + 1)
    let childNode := nodeIdx * p.B + childOff
    let sumBit := if firstZeroNodePure p h childNode p.B s₁.mem = p.B then 1 else 0
    let mem₂ := writeBitSlice (p.frp.base + p.offTree + (h + 1) * p.regWords)
      (childNode / p.frp.w) (childNode % p.frp.w) 1 p.frp.w s₁.mem sumBit
    extractFreeTreeAt p mem₂ (h + 1) nodeIdx =
      (extractFreeTreeAt p s.mem (h + 1) nodeIdx).setSlot (occBit &&& 1 == 0) slot := by
  intro childOff childNode sumBit mem₂
  have hc_lt : childOff < p.B :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos hv.B_pos)).mpr (by simpa [Nat.pow_succ'] using hsl)
  have hnode_lt : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B :=
    Nat.mul_le_mul_right p.B (Nat.succ_le_succ (node_le_maxNodeIdx hv.B_pos hbd))
  obtain ⟨_, hch_eq⟩ := extractFreeTreeAt_succ_mem_eq (sumBit := sumBit) (hs1_fr.symm ▸ hv)
    hh hnode_lt hc_lt
  dsimp only [extractFreeTreeAt]
  rw [FreeSlotTree.setSlot]
  have hstride : p.B ^ (h + 1) > 0 := Nat.pow_pos hv.B_pos
  have hc_lt' : slot / p.B ^ (h + 1) < p.B := hc_lt
  simp only [hstride, hc_lt', ↓reduceDIte]
  congr 1
  · exact extractFreeTreeAt_succ_self_bits hv hbd hsl hs1_eq hs1_top
  · funext i
    rw [hch_eq _ (child_bd_le i hbd), hs1_eq _ (child_bd_le i hbd)]
    by_cases hi : i.val = childOff
    · have hfin : i = ⟨slot / p.B ^ (h + 1), hc_lt'⟩ := Fin.ext hi
      rw [hfin, Function.update_self]
      simp only [↓reduceIte]
    · have hfin : i ≠ ⟨slot / p.B ^ (h + 1), hc_lt'⟩ := fun h => hi (congrArg Fin.val h)
      have hne : nodeIdx * p.B + i.val ≠ childNode := fun h =>
        hi (pair_mul_add_inj i.isLt hc_lt h).2
      dsimp only [childNode, childOff] at hne
      rw [Function.update_of_ne hfin]
      simp only [hne, ↓reduceIte]

private theorem extractFreeTreeAt_succ_post {p : FreeTreeParams} {h nodeIdx slot occBit : ℕ}
    {s s₁ : Memory.State} (hv : p.Valid s.frontier) (hh : h + 1 < 6)
    (hbd : (nodeIdx + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B) (hsl : slot < p.B ^ (h + 2))
    (hs1_fr : s₁.frontier = s.frontier)
    (hs1_eq : ∀ fc', (fc' + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      extractFreeTreeAt p s₁.mem h fc' =
        if fc' = nodeIdx * p.B + slot / p.B ^ (h + 1) then
          (extractFreeTreeAt p s.mem h (nodeIdx * p.B + slot / p.B ^ (h + 1))).setSlot
            (occBit &&& 1 == 0) (slot % p.B ^ (h + 1))
        else extractFreeTreeAt p s.mem h fc')
    (hs1_top : ∀ a, a ∈ p.levelRegion (h + 1) → s₁.mem a = s.mem a) :
    let powH := p.B ^ (h + 1)
    let childOff := slot / powH
    let childNode := nodeIdx * p.B + childOff
    let sumBit := if firstZeroNodePure p h childNode p.B s₁.mem = p.B then 1 else 0
    let mem₂ := writeBitSlice (p.frp.base + p.offTree + (h + 1) * p.regWords)
      ((nodeIdx * p.B + childOff) / p.frp.w) ((nodeIdx * p.B + childOff) % p.frp.w)
      1 p.frp.w s₁.mem sumBit
    ∀ fc', (fc' + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B →
      extractFreeTreeAt p mem₂ (h + 1) fc' =
        if fc' = nodeIdx then
          (extractFreeTreeAt p s.mem (h + 1) nodeIdx).setSlot (occBit &&& 1 == 0) slot
        else extractFreeTreeAt p s.mem (h + 1) fc' := by
  intro powH childOff childNode sumBit mem₂ fc' hfc'
  split_ifs with heq
  · subst heq
    exact extractFreeTreeAt_succ_self hv hh hbd hsl hs1_fr hs1_eq hs1_top
  · have ha := valid_arith hv
    have hc_lt : childOff < p.B :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos hv.B_pos)).mpr (by simpa [Nat.pow_succ'] using hsl)
    have hbd_mul : ∀ nd, (nd + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B →
        (nd + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B := fun _ hnd =>
      Nat.mul_le_mul_right p.B (Nat.succ_le_succ (node_le_maxNodeIdx hv.B_pos hnd))
    obtain ⟨_, hch_eq⟩ := extractFreeTreeAt_succ_mem_eq (sumBit := sumBit) (hs1_fr.symm ▸ hv)
      hh (hbd_mul nodeIdx hbd) hc_lt
    dsimp only [extractFreeTreeAt]
    congr 1
    · funext i
      have hne : fc' * p.B + i.val ≠ nodeIdx * p.B + childOff := fun h =>
        heq (pair_mul_add_inj i.isLt hc_lt h).1
      have hmb := memBit_writeBitSlice_ne (base := p.frp.base + p.offTree + (h + 1) * p.regWords)
        (idx := nodeIdx * p.B + childOff) (idx' := fc' * p.B + i.val) (val := sumBit) ha.1 hne
        s₁.mem
      dsimp only [mem₂, childOff] at hmb ⊢
      rw [hmb]
      simp only [memBit, hs1_top _ (mem_level_of_in_bounds hv (hbd_mul fc' hfc') i.isLt)]
    · funext i
      have hne : fc' * p.B + i.val ≠ childNode := fun h =>
        heq (pair_mul_add_inj i.isLt hc_lt h).1
      dsimp only [mem₂, childNode, childOff] at hch_eq hne ⊢
      rw [hch_eq _ (child_bd_le i hfc'), hs1_eq _ (child_bd_le i hfc')]
      split_ifs with heq'
      · exact absurd heq' hne
      · rfl

private def treeLevelsRegion (p : FreeTreeParams) (h : ℕ) : Set ℕ :=
  Set.Ico (p.frp.base + p.offTree) (p.frp.base + p.offTree + (h + 1) * p.regWords)

private theorem levelRegion_subset_treeLevelsRegion {p : FreeTreeParams} {lvl h : ℕ}
    (hlh : lvl ≤ h) :
    p.levelRegion lvl ⊆ treeLevelsRegion p h := by
  intro x hx
  simp only [FreeTreeParams.levelRegion, treeLevelsRegion, Set.mem_Ico] at hx ⊢
  have hmul : (lvl + 1) * p.regWords ≤ (h + 1) * p.regWords :=
    Nat.mul_le_mul_right _ (by omega : lvl + 1 ≤ h + 1)
  rw [Nat.succ_mul] at hx hmul
  omega

private theorem treeLevelsRegion_mono {p : FreeTreeParams} {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    treeLevelsRegion p h₁ ⊆ treeLevelsRegion p h₂ := by
  intro x hx
  simp only [treeLevelsRegion, Set.mem_Ico] at hx ⊢
  have hmul : (h₁ + 1) * p.regWords ≤ (h₂ + 1) * p.regWords :=
    Nat.mul_le_mul_right p.regWords (by omega : h₁ + 1 ≤ h₂ + 1)
  omega

private theorem freeTreeSetAt_zero_ft {p : FreeTreeParams} {nodeIdx slot occBit : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed p.frp.w s) (hv : p.Valid s.frontier)
    (hbd : (nodeIdx + 1) * p.B ^ 1 ≤ (p.maxNodeIdx + 1) * p.B) (hsl : slot < p.B ^ 1) :
    Memory.FramedTriple p.frp.w s (freeTreeSetAtGenProg 0 (p, (nodeIdx, (slot, occBit))))
      (7 * p.nodeChunks + 8) (treeLevelsRegion p 0) fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed p.frp.w t ∧
        (∀ fc', (fc' + 1) * p.B ^ 1 ≤ (p.maxNodeIdx + 1) * p.B →
          extractFreeTreeAt p t.mem 0 fc' =
            if fc' = nodeIdx then
              (extractFreeTreeAt p s.mem 0 nodeIdx).setSlot (occBit &&& 1 == 0) slot
            else extractFreeTreeAt p s.mem 0 fc') := by
  have ha := valid_arith hv
  have hb2 : 1 ≤ p.frp.b := by have := hv.frp_valid.two_le_b; omega
  have hnd := node_le_maxNodeIdx hv.B_pos hbd
  rw [Nat.pow_one] at hsl hbd
  have hpre := nodeReadBitSlicePre (lvl := 0) hv (by decide) hnd hsl hb2
  simp only [Nat.zero_mul, Nat.add_zero] at hpre
  have hsub := writeBitSlice_subset_level (lvl := 0) hv hbd hsl
  simp only [Nat.zero_mul, Nat.add_zero] at hsub
  have hwr := (framedTriple_writeBitSliceGen (val := occBit &&& 1) hwf hpre).frame_mono
    (hsub.trans (levelRegion_subset_treeLevelsRegion le_rfl))
  unfold freeTreeSetAtGenProg
  simp only [hnd, hsl, ↓reduceIte, true_and, pure_bind] at hwr ⊢
  refine hwr.mono (Nat.le_add_left _ _) fun _ t ht => ?_
  subst ht
  refine ⟨rfl, ⟨hwf.frontier_fits, fun a =>
    BitPackedArray.writeBitSlice_lt_two_pow (by omega : 1 ≤ p.frp.w) hwf.mem_fits _ a⟩,
    fun fc' hfc' => ?_⟩
  rw [Nat.pow_one] at hfc'
  have hlt2 : occBit &&& 1 < 2 := Nat.and_two_pow_sub_one_lt _ 1
  split_ifs with heq
  · subst heq
    dsimp only [extractFreeTreeAt, FreeSlotTree.setSlot]
    congr 1
    funext i
    by_cases hi : i.val = slot
    · rw [hi, memBit_writeBitSlice_self ha.1 hlt2 s.mem, beq_self_eq_true]
      simp only [↓reduceIte]
      rcases (by omega : occBit &&& 1 = 0 ∨ occBit &&& 1 = 1) with h0 | h0 <;> simp [h0]
    · rw [memBit_writeBitSlice_ne (idx := fc' * p.B + slot) (idx' := fc' * p.B + i.val)
        ha.1 (fun h => hi (Nat.add_left_cancel h)) s.mem]
      simp only [beq_iff_eq, hi, ↓reduceIte]
  · dsimp only [extractFreeTreeAt]
    congr 1
    funext i
    exact congrArg (! ·) (memBit_writeBitSlice_ne ha.1 (fun h =>
      heq (pair_mul_add_inj i.isLt hsl h).1) s.mem)

private theorem frTablesRep_after_levels {p : FreeTreeParams} {h : ℕ}
    {s s₁ : Memory.State} (hh : h ≤ 5)
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (hmod : Memory.Modifies (treeLevelsRegion p h) s s₁) :
    FRTablesRep p.frp s₁.mem :=
  hrep.congr (valid_arith hv).1 fun a haFR =>
    (hmod.mem_eq_of_disjoint (hv.disj_tree_fr.mono_left (treeLevelsRegion_mono hh))
      (by
        simp only [FRTablesParams.allRegion, FRTablesParams.popRegion, FRTablesParams.selRegion,
          FRTablesParams.kickRegion, Set.mem_union, Set.mem_Ico] at haFR
        have := hv.frp_valid.pop_in_bounds
        have := hv.frp_valid.sel_in_bounds
        have := hv.frp_valid.kick_in_bounds
        rcases haFR with (hP | hS) | hK <;> omega) haFR).symm

private theorem treeSet_outside_level {p : FreeTreeParams} {h : ℕ}
    {s s₁ : Memory.State} (hh : h + 1 < 6) (hv : p.Valid s.frontier)
    (hmod : Memory.Modifies (treeLevelsRegion p h) s s₁) :
    ∀ a ∈ p.levelRegion (h + 1), s₁.mem a = s.mem a := fun a haL =>
  hmod.mem_eq_of_not_mem
    (by
      have := level_bound_of_valid hv hh
      simp only [FreeTreeParams.levelRegion, Set.mem_Ico] at haL
      omega)
    fun haT => by
      simp only [FreeTreeParams.levelRegion, treeLevelsRegion, Set.mem_Ico] at haL haT
      omega

private theorem freeTreeSetAt_succ_write_ft {h : ℕ} (hh : h + 1 < 6)
    {p : FreeTreeParams} {nodeIdx slot occBit : ℕ} {s s₁ : Memory.State}
    (hv : p.Valid s.frontier) (hfr1 : s₁.frontier = s.frontier)
    (hwf1 : Memory.WellFormed p.frp.w s₁) (hrep₁ : FRTablesRep p.frp s₁.mem)
    (hbd : (nodeIdx + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B)
    (hsl : slot < p.B ^ (h + 2))
    (hs1_eq : ∀ fc', (fc' + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
      extractFreeTreeAt p s₁.mem h fc' =
        if fc' = nodeIdx * p.B + slot / p.B ^ (h + 1) then
          (extractFreeTreeAt p s.mem h (nodeIdx * p.B + slot / p.B ^ (h + 1))).setSlot
            (occBit &&& 1 == 0) (slot % p.B ^ (h + 1))
        else extractFreeTreeAt p s.mem h fc')
    (ih_mod : Memory.Modifies (treeLevelsRegion p h) s s₁) :
    Memory.FramedTriple p.frp.w s₁ (do
      let fz ← nodeFirstZeroProg ((p, h), nodeIdx * p.B + slot / p.B ^ (h + 1))
      let bitIdx ← pure (nodeIdx * p.B + slot / p.B ^ (h + 1))
      writeBitSliceGenProg
        (((p.frp.base + p.offTree + (h + 1) * p.regWords,
          (bitIdx / p.frp.w, bitIdx % p.frp.w)), (1, p.frp.w)),
          if fz = p.B then 1 else 0))
      (5 * p.nodeChunks + 4) (treeLevelsRegion p (h + 1)) fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed p.frp.w t ∧
        (∀ fc', (fc' + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B →
          extractFreeTreeAt p t.mem (h + 1) fc' =
            if fc' = nodeIdx then
              (extractFreeTreeAt p s.mem (h + 1) nodeIdx).setSlot (occBit &&& 1 == 0) slot
            else extractFreeTreeAt p s.mem (h + 1) fc') := by
  have hb2 : 1 ≤ p.frp.b := by have := hv.frp_valid.two_le_b; omega
  have hnd := node_le_maxNodeIdx hv.B_pos hbd
  have hc : slot / p.B ^ (h + 1) < p.B :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos hv.B_pos)).mpr (by simpa [Nat.pow_succ'] using hsl)
  have hv₁ : p.Valid s₁.frontier := hfr1.symm ▸ hv
  have hnfz := (nodeFirstZero_framedTriple (lvl := h)
    (nodeIdx := nodeIdx * p.B + slot / p.B ^ (h + 1)) hv₁ hrep₁ (by omega)
    (child_le_maxNodeIdx hv.B_pos hc hbd)).2.mono
    (Q' := fun res t => res =
      firstZeroNodePure p h (nodeIdx * p.B + slot / p.B ^ (h + 1)) p.B s₁.mem ∧ t = s₁)
    le_rfl fun _ _ h => ⟨h.2, h.1⟩
  have hwr := (framedTriple_writeBitSliceGen
    (val := if firstZeroNodePure p h (nodeIdx * p.B + slot / p.B ^ (h + 1)) p.B s₁.mem = p.B
      then 1 else 0)
    hwf1 (nodeReadBitSlicePre hv₁ hh hnd hc hb2)).frame_mono
    ((writeBitSlice_subset_level hv₁
      (Nat.mul_le_mul_right p.B (Nat.succ_le_succ hnd)) hc).trans
      (levelRegion_subset_treeLevelsRegion le_rfl))
  refine (Memory.FramedTriple.call_eq (c₂ := 4) hnfz (Set.empty_subset _) ?_).mono
    le_rfl fun _ _ => id
  simp only [pure_bind]
  refine hwr.mono le_rfl fun _ t ht => ?_
  subst ht
  refine ⟨hfr1, ⟨hwf1.frontier_fits, fun a =>
    BitPackedArray.writeBitSlice_lt_two_pow (valid_arith hv).1 hwf1.mem_fits _ a⟩, ?_⟩
  exact extractFreeTreeAt_succ_post hv hh hbd hsl hfr1 hs1_eq (treeSet_outside_level hh hv ih_mod)

private theorem freeTreeSetAt_succ_ft {h : ℕ} (hh : h + 1 < 6)
    {p : FreeTreeParams} {nodeIdx slot occBit : ℕ} {s : Memory.State}
    (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (hbd : (nodeIdx + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B)
    (hsl : slot < p.B ^ (h + 2))
    (ih : Memory.FramedTriple p.frp.w s
      (freeTreeSetAtGenProg h (p, (nodeIdx * p.B + slot / p.B ^ (h + 1),
        (slot % p.B ^ (h + 1), occBit))))
      ((h + 1) * (7 * p.nodeChunks + 8)) (treeLevelsRegion p h) fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed p.frp.w t ∧
        (∀ fc', (fc' + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
          extractFreeTreeAt p t.mem h fc' =
            if fc' = nodeIdx * p.B + slot / p.B ^ (h + 1) then
              (extractFreeTreeAt p s.mem h (nodeIdx * p.B + slot / p.B ^ (h + 1))).setSlot
                (occBit &&& 1 == 0) (slot % p.B ^ (h + 1))
            else extractFreeTreeAt p s.mem h fc')) :
    Memory.FramedTriple p.frp.w s (freeTreeSetAtGenProg (h + 1) (p, (nodeIdx, (slot, occBit))))
      ((h + 2) * (7 * p.nodeChunks + 8)) (treeLevelsRegion p (h + 1)) fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed p.frp.w t ∧
        (∀ fc', (fc' + 1) * p.B ^ (h + 2) ≤ (p.maxNodeIdx + 1) * p.B →
          extractFreeTreeAt p t.mem (h + 1) fc' =
            if fc' = nodeIdx then
              (extractFreeTreeAt p s.mem (h + 1) nodeIdx).setSlot (occBit &&& 1 == 0) slot
            else extractFreeTreeAt p s.mem (h + 1) fc') := by
  have hnd := node_le_maxNodeIdx hv.B_pos hbd
  have hc : slot / p.B ^ (h + 1) < p.B :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos hv.B_pos)).mpr (by simpa [Nat.pow_succ'] using hsl)
  have hch := child_le_maxNodeIdx hv.B_pos hc hbd
  obtain ⟨_, s₁, _, _, ih_eq, ih_mod, hfr1, hwf1, hs1_eq⟩ := ih.exists_eq
  have hrep₁ := frTablesRep_after_levels (by omega) hv hrep ih_mod
  have hpow := (powLitProg_framedTriple p.frp.w (h + 1) p.B s).mono
    (Q' := fun res t => res = p.B ^ (h + 1) ∧ t = s) le_rfl fun _ _ h => ⟨h.2, h.1⟩
  unfold freeTreeSetAtGenProg
  refine (Memory.FramedTriple.call_eq (c₂ := (h + 2) * (7 * p.nodeChunks + 8)) hpow
    (Set.empty_subset _) ?_).mono (Nat.zero_add _).le fun _ _ => id
  simp only [hnd, hc, hch, and_self, ↓reduceIte]
  refine (Memory.FramedTriple.call_eq (c₂ := 5 * p.nodeChunks + 4) ih_eq
    (treeLevelsRegion_mono (Nat.le_succ h)) ?_).mono
    (by have hle := freeTreeSet_cost_le (h + 1) p.nodeChunks; omega) fun _ _ => id
  exact freeTreeSetAt_succ_write_ft hh hv hfr1 hwf1 hrep₁ hbd hsl hs1_eq ih_mod

private theorem framedTriple_freeTreeSetAt : ∀ h : ℕ, h < 6 →
    ∀ {p : FreeTreeParams} {nodeIdx slot occBit : ℕ} {s : Memory.State},
      Memory.WellFormed p.frp.w s → p.Valid s.frontier → FRTablesRep p.frp s.mem →
      (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B → slot < p.B ^ (h + 1) →
      Memory.FramedTriple p.frp.w s (freeTreeSetAtGenProg h (p, (nodeIdx, (slot, occBit))))
        ((h + 1) * (7 * p.nodeChunks + 8)) (treeLevelsRegion p h) fun _ t =>
          t.frontier = s.frontier ∧ Memory.WellFormed p.frp.w t ∧
          (∀ fc', (fc' + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B →
            extractFreeTreeAt p t.mem h fc' =
              if fc' = nodeIdx then
                (extractFreeTreeAt p s.mem h nodeIdx).setSlot (occBit &&& 1 == 0) slot
              else extractFreeTreeAt p s.mem h fc')
  | 0, _, _, _, _, _, _, hwf, hv, _, hbd, hsl => by
    simpa only [Nat.zero_add, Nat.one_mul] using freeTreeSetAt_zero_ft hwf hv hbd hsl
  | h + 1, hh, p, nodeIdx, slot, occBit, s, hwf, hv, hrep, hbd, hsl => by
    have hc : slot / p.B ^ (h + 1) < p.B :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos hv.B_pos)).mpr (by simpa [Nat.pow_succ'] using hsl)
    have hbd' : (nodeIdx * p.B + slot / p.B ^ (h + 1) + 1) * p.B ^ (h + 1) ≤
        (p.maxNodeIdx + 1) * p.B := by
      calc (nodeIdx * p.B + slot / p.B ^ (h + 1) + 1) * p.B ^ (h + 1)
          ≤ (nodeIdx * p.B + p.B) * p.B ^ (h + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = (nodeIdx + 1) * p.B ^ (h + 2) := by rw [Nat.pow_succ]; ring
        _ ≤ (p.maxNodeIdx + 1) * p.B := hbd
    exact freeTreeSetAt_succ_ft hh hv hrep hbd hsl
      (framedTriple_freeTreeSetAt h (by omega) hwf hv hrep hbd'
        (Nat.mod_lt _ (Nat.pow_pos hv.B_pos)))

private theorem freeTreeSetAt_state_props {h : ℕ} (hh : h < 6) {p : FreeTreeParams}
    {nodeIdx slot occBit : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed p.frp.w s) (hv : p.Valid s.frontier) (hrep : FRTablesRep p.frp s.mem)
    (hbd : (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B) (hsl : slot < p.B ^ (h + 1)) :
    let t := (Memory.spec p.frp.w).clientState s
      (freeTreeSetAtGenProg h (p, (nodeIdx, (slot, occBit))))
    t.frontier = s.frontier ∧ FRTablesRep p.frp t.mem := by
  have hft := framedTriple_freeTreeSetAt h hh hwf hv hrep hbd hsl (occBit := occBit)
  have hw := (valid_arith hv).1
  refine ⟨hft.post.1, hrep.congr hw fun a haFR => ?_⟩
  refine (hft.modifies.mem_eq_of_disjoint
    (hv.disj_tree_fr.mono_left (treeLevelsRegion_mono (by omega : h ≤ 5))) ?_ haFR).symm
  simp only [FRTablesParams.allRegion, FRTablesParams.popRegion, FRTablesParams.selRegion,
    FRTablesParams.kickRegion, Set.mem_union, Set.mem_Ico] at haFR
  have := hv.frp_valid.pop_in_bounds
  have := hv.frp_valid.sel_in_bounds
  have := hv.frp_valid.kick_in_bounds
  rcases haFR with (hP | hS) | hK <;> omega

private theorem realizesBounded_freeTreeSetAt_zero :
    RealizesBounded .exact (freeTreeSetAtGenProg 0)
      (appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (p, nodeIdx, slot, _) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (nodeIdx + 1) * p.B ^ 1 ≤ (p.maxNodeIdx + 1) * p.B ∧ slot < p.B ^ 1 ∧
        FRTablesRep p.frp s.mem)
      (fun _ _ => 0) := by
  have hdef : freeTreeSetAtGenProg 0 = fun d =>
      if d.2.1 ≤ d.1.maxNodeIdx ∧ d.2.2.1 < d.1.B then do
        let bitIdx ← pure (d.2.1 * d.1.B + d.2.2.1)
        writeBitSliceGenProg
          (((d.1.frp.base + d.1.offTree, (bitIdx / d.1.frp.w, bitIdx % d.1.frp.w)),
            (1, d.1.frp.w)), d.2.2.2 &&& 1)
      else pure () := by
    funext ⟨p, ⟨nodeIdx, ⟨slot, occBit⟩⟩⟩; rfl
  rw [hdef]
  realize [realizesBounded_writeBitSliceGen]
  all_goals (
    rcases d with ⟨p, nodeIdx, slot, occBit⟩
    dsimp only at *
    obtain ⟨hwEq, hv, hbd, hsl, _⟩ := h
    subst hwEq
    have ha := valid_arith hv
    have hnd := node_le_maxNodeIdx hv.B_pos hbd
    have hb2 : 1 ≤ p.frp.b := by have := hv.frp_valid.two_le_b; omega
    have hsl' : slot < p.B := by simpa [Nat.pow_one] using hsl
    have hbd' : (nodeIdx + 1) * p.B ≤ (p.maxNodeIdx + 1) * p.B := by
      simpa [Nat.pow_one] using hbd
    have htb := hv.tree_in_bounds
    have hfr : s.frontier < 2 ^ p.frp.w := hmem.frontier_fits
    have hbit : nodeIdx * p.B + slot < 2 ^ p.frp.w :=
      (node_bit_lt_total hbd' hsl').trans hv.maxNode_fit
    try unfold Fits)
  all_goals first
    | omega
    | (have hpre := nodeReadBitSlicePre (lvl := 0) hv (by decide) hnd hsl' hb2
       simp only [Nat.zero_mul, Nat.add_zero] at hpre
       exact ⟨hpre.1, rfl, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2⟩)

private theorem freeTreeSetAt_succ_bounds {p : FreeTreeParams} {frontier k slot : ℕ}
    (hv : p.Valid frontier) (hk : k + 1 < 6) (hsl : slot < p.B ^ (k + 2)) :
    1 ≤ p.frp.b ∧ p.B ^ (k + 1) < 2 ^ p.frp.w ∧
      slot / p.B ^ (k + 1) < p.B ∧ 6 < 2 ^ p.frp.w := by
  have hb2 : 1 ≤ p.frp.b := by have := hv.frp_valid.two_le_b; omega
  obtain ⟨hp5, _, h26⟩ := freeTreeAt_w_bounds hv hk
  have hco : slot / p.B ^ (k + 1) < p.B :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos hv.B_pos)).mpr (by simpa [Nat.pow_succ'] using hsl)
  exact ⟨hb2, hp5, hco, h26⟩

private theorem freeTreeSetAt_nfz_st {p : FreeTreeParams} {k childNode : ℕ}
    {s₁ : Memory.State} (hv₁ : p.Valid s₁.frontier) (hrep₁ : FRTablesRep p.frp s₁.mem)
    (hk : k < 6) (hch : childNode ≤ p.maxNodeIdx) :
    (Memory.spec 0).clientState s₁ (nodeFirstZeroProg ((p, k), childNode)) = s₁ := by
  rw [← clientState_width p.frp.w]
  exact (nodeFirstZero_framedTriple hv₁ hrep₁ hk hch).2.post.1

private theorem freeTreeSetAtGenProg_succ_eq (k : ℕ) :
    freeTreeSetAtGenProg (k + 1) = (fun d => do
      let powH ← powLitProg (k + 1) d.1.B
      let childOff := d.2.2.1 / powH
      let childSlot := d.2.2.1 % powH
      let childNode := d.2.1 * d.1.B + childOff
      if d.2.1 ≤ d.1.maxNodeIdx ∧ childOff < d.1.B ∧ childNode ≤ d.1.maxNodeIdx then do
        freeTreeSetAtGenProg k (d.1, (childNode, (childSlot, d.2.2.2)))
        let fz ← nodeFirstZeroProg ((d.1, k), childNode)
        let sumBit := if fz = d.1.B then 1 else 0
        let bitIdx ← pure (d.2.1 * d.1.B + childOff)
        writeBitSliceGenProg
          (((d.1.frp.base + d.1.offTree + (k + 1) * d.1.regWords,
            (bitIdx / d.1.frp.w, bitIdx % d.1.frp.w)), (1, d.1.frp.w)), sumBit)
      else pure ()) := by
  funext ⟨p, ⟨nodeIdx, ⟨slot, occBit⟩⟩⟩
  rfl

private theorem realizesBounded_freeTreeSetAt_succ {k : ℕ} (hh : k + 1 < 6)
    (ih : RealizesBounded .exact (freeTreeSetAtGenProg k)
      (appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (p, nodeIdx, slot, _) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (nodeIdx + 1) * p.B ^ (k + 1) ≤ (p.maxNodeIdx + 1) * p.B ∧ slot < p.B ^ (k + 1) ∧
        FRTablesRep p.frp s.mem)
      (fun _ _ => 0)) :
    RealizesBounded .exact (freeTreeSetAtGenProg (k + 1))
      (appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (p, nodeIdx, slot, _) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (nodeIdx + 1) * p.B ^ (k + 2) ≤ (p.maxNodeIdx + 1) * p.B ∧ slot < p.B ^ (k + 2) ∧
        FRTablesRep p.frp s.mem)
      (fun _ _ => 0) := by
  rw [freeTreeSetAtGenProg_succ_eq]
  realize [realizesBounded_powLit (k + 1), ih, realizesBounded_nodeFirstZero,
    realizesBounded_writeBitSliceGen]
  all_goals (
    rcases d with ⟨p, nodeIdx, slot, occBit⟩; dsimp only at *
    obtain ⟨hwEq, hv, hbd, hsl, hrep⟩ := h; subst hwEq
    have ha := valid_arith hv; have hnd := node_le_maxNodeIdx hv.B_pos hbd
    obtain ⟨hb2, hp5, hco, h26⟩ := freeTreeSetAt_succ_bounds hv hh hsl
    have hch := child_le_maxNodeIdx hv.B_pos hco hbd
    have hbd' := child_bd_le (p := p) (h := k) ⟨slot / p.B ^ (k + 1), hco⟩ hbd
    have hsp := freeTreeSetAt_state_props (occBit := occBit) (by omega) hmem hv hrep hbd'
      (Nat.mod_lt slot (Nat.pow_pos hv.B_pos))
    have hv₁ : p.Valid _ := hsp.1.symm ▸ hv
    have htb := hv.tree_in_bounds; have hfr : s.frontier < 2 ^ p.frp.w := hmem.frontier_fits
    have hbit : nodeIdx * p.B + slot / p.B ^ (k + 1) < 2 ^ p.frp.w :=
      (node_bit_lt_total (Nat.mul_le_mul_right _ (Nat.succ_le_succ hnd)) hco).trans hv.maxNode_fit
    simp only [powLit_clientState_zero p.frp.w, powLit_clientResult_zero p.frp.w,
      clientState_width p.frp.w] at *
    try unfold Fits)
  all_goals first
    | exact hv | exact hv₁ | exact hrep | exact hsp.2 | exact ha.1 | exact hp5 | exact hbd'
    | exact Nat.one_lt_two_pow ha.1.ne' | exact (by omega : k < 6).trans h26
    | exact (Nat.pow_pos hv.B_pos).ne' | exact Nat.mod_lt _ (Nat.pow_pos hv.B_pos)
    | exact hbit
    | exact (nodeFirstZero_framedTriple hv₁ hsp.2 (by omega) hch).1.1
    | (have hmul : (k + 1) * p.regWords ≤ 6 * p.regWords := Nat.mul_le_mul_right _ (by omega)
       omega)
    | (rw [freeTreeSetAt_nfz_st hv₁ hsp.2 (k := k) (by omega) hch]
       have hpre := nodeReadBitSlicePre hv₁ hh hnd hco hb2
       exact ⟨hpre.1, rfl, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2⟩)

/-- Frontier-bounded `RealizesBounded .exact` certificate for `freeTreeSetAtGenProg`. -/
theorem realizesBounded_freeTreeSetAt : ∀ h : ℕ, h < 6 →
    RealizesBounded .exact (freeTreeSetAtGenProg h)
      (appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (p, nodeIdx, slot, _) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (nodeIdx + 1) * p.B ^ (h + 1) ≤ (p.maxNodeIdx + 1) * p.B ∧ slot < p.B ^ (h + 1) ∧
        FRTablesRep p.frp s.mem)
      (fun _ _ => 0)
  | 0, _ => realizesBounded_freeTreeSetAt_zero
  | h + 1, hh => realizesBounded_freeTreeSetAt_succ hh (realizesBounded_freeTreeSetAt h (by omega))

/-- Frontier-bounded `RealizesBounded .exact` certificate for `freeTreeSetGenProg`. -/
theorem realizesBounded_freeTreeSetGen :
    RealizesBounded .exact freeTreeSetGenProg
      (appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (p, treeIdx, slot, _) s => p.frp.w = w ∧ p.Valid s.frontier ∧
        (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B ∧ slot < p.B ^ 6 ∧
        FRTablesRep p.frp s.mem)
      (fun _ _ => 0) :=
  realizesBounded_freeTreeSetAt 5 (by decide)

/-- Deterministic `O(nodeChunks)` Word-RAM specification for `freeTreeSetGenProg`. -/
theorem framedTriple_freeTreeSetGen {p : FreeTreeParams} {treeIdx slot occBit : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed p.frp.w s) (hv : p.Valid s.frontier)
    (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B) (hsl : slot < p.B ^ 6) :
    Memory.FramedTriple p.frp.w s (freeTreeSetGenProg (p, (treeIdx, (slot, occBit))))
      (6 * (7 * p.nodeChunks + 8)) p.treeRegion fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed p.frp.w t ∧
        (∀ fc', (fc' + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B →
          extractFreeTree p t.mem fc' =
            if fc' = treeIdx then
              (extractFreeTree p s.mem treeIdx).setSlot (occBit &&& 1 == 0) slot
            else extractFreeTree p s.mem fc') :=
  framedTriple_freeTreeSetAt 5 (by decide) hwf hv hrep htree hsl

/-- Pure specification corollary of `framedTriple_freeTreeSetGen`. -/
theorem freeTreeSetGenProg_spec {p : FreeTreeParams} {treeIdx slot occBit : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed p.frp.w s) (hv : p.Valid s.frontier)
    (hrep : FRTablesRep p.frp s.mem)
    (htree : (treeIdx + 1) * p.B ^ 6 ≤ (p.maxNodeIdx + 1) * p.B) (hsl : slot < p.B ^ 6) :
    (Memory.spec p.frp.w).ValidHistory s
        ((Memory.spec p.frp.w).clientHistory s
          (freeTreeSetGenProg (p, (treeIdx, (slot, occBit))))) ∧
      extractFreeTree p ((Memory.spec p.frp.w).clientState s
        (freeTreeSetGenProg (p, (treeIdx, (slot, occBit))))).mem treeIdx =
        (extractFreeTree p s.mem treeIdx).setSlot (occBit &&& 1 == 0) slot := by
  have h := framedTriple_freeTreeSetGen hwf hv hrep htree hsl (occBit := occBit)
  exact ⟨h.validHistory, by simpa using h.post.2.2 treeIdx htree⟩

end Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree

end
