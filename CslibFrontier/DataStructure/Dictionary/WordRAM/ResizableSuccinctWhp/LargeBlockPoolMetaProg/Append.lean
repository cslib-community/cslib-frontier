/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Layout
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.GlueVector
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Post-Append Metadata Transition Program for `BlockPoolState`

Implements `rawPostAppendMetaProg`, compiling `BlockPoolState.rawPostAppend` into Word-RAM metadata
operations (`cost ≤ 60`) over `BlockPoolLayout`, together with `Memory.FramedTriple`
(`rawPostAppendMetaProg_framedTriple`, preserving `BktMetaOtherFrame`) and parameter-free
`RealizesBounded .exact` (`work = 0`) certificates (`realizesBounded_rawPostAppendMeta`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.WordRAM
open Cslib.WordRAM.Realization

private theorem cs_mem_rd (s : Memory.State) (a : ℕ) :
    (Memory.spec 0).clientState s (Memory.read a) = s := rfl

private theorem ptr_bounds {w : ℕ} {L : BlockPoolLayout} (hval : L.Valid w) :
    3 ≤ 2 ^ L.ptrBits ∧ L.M ≤ 2 ^ L.ptrBits ∧ 6 * L.K ≤ 2 ^ L.ptrBits ∧
    8 * L.M ≤ 2 ^ L.ptrBits ∧ 8 * L.M * L.K ≤ 2 ^ L.ptrBits ∧ L.maxSlabs < 2 ^ L.ptrBits ∧
    L.maxBlks ≤ 2 ^ L.ptrBits ∧ L.ptrBits ≤ w ∧ L.K < 2 ^ w := by
  have hlo : 2 ^ 9 ≤ 8 * L.M * L.K :=
    (by decide : 2 ^ 9 = 8 * 1 * 64) ▸
      Nat.mul_le_mul (Nat.mul_le_mul_left 8 hval.hM) hval.hK
  have h9 : 9 ≤ L.ptrBits :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hlo.trans hval.htailCap)
  have h512 : 512 ≤ 2 ^ L.ptrBits :=
    (by decide : 512 = 2 ^ 9) ▸ Nat.pow_le_pow_right (by decide : 0 < 2) h9
  have hM := hval.hM
  have hK := hval.hK
  have ht := hval.htailCap
  have h6K : 6 * L.K ≤ 8 * L.M * L.K := by nlinarith
  have h8M : 8 * L.M ≤ 8 * L.M * L.K := by nlinarith
  have hM_le : L.M ≤ 8 * L.M := by omega
  exact ⟨by omega, hM_le.trans (h8M.trans ht), h6K.trans ht, h8M.trans ht, ht,
    hval.hmaxSlabsCap, hval.hmaxBlksCap, hval.hptrBits, hval.hwEq ▸ hval.fits_K⟩

private theorem tailRing_slot_ne_tb {L : BlockPoolLayout} {b rk i : ℕ}
    (hb : b < L.M) (hrk : rk < 6 * L.K) :
    6 * L.M * L.K + i ≠ b * (6 * L.K) + rk := by
  have : (b + 1) * (6 * L.K) ≤ L.M * (6 * L.K) := Nat.mul_le_mul_right _ hb
  nlinarith

private theorem tailRing_slot_inj {L : BlockPoolLayout} {b₁ rk₁ b₂ rk₂ : ℕ}
    (hrk₁ : rk₁ < 6 * L.K) (hrk₂ : rk₂ < 6 * L.K) (hb_ne : b₁ ≠ b₂ ∨ rk₁ ≠ rk₂) :
    b₁ * (6 * L.K) + rk₁ ≠ b₂ * (6 * L.K) + rk₂ := by
  intro heq
  rcases eq_or_ne b₁ b₂ with rfl | hb
  · omega
  · rcases lt_or_gt_of_ne hb with hlt | hgt
    · have : (b₁ + 1) * (6 * L.K) ≤ b₂ * (6 * L.K) := Nat.mul_le_mul_right _ hlt
      nlinarith
    · have : (b₂ + 1) * (6 * L.K) ≤ b₁ * (6 * L.K) := Nat.mul_le_mul_right _ hgt
      nlinarith

private theorem bktMeta_idx_inj {w b b' j j' : ℕ} {L : BlockPoolLayout} (hval : L.Valid w)
    (hj : j < 5) (hj' : j' < 5) (hne : b' ≠ b ∨ j' ≠ j) :
    L.bktStride * b' + j' ≠ L.bktStride * b + j := by
  intro heq
  have hbs := hval.hbktStride
  rcases eq_or_ne b' b with rfl | hbne
  · omega
  · rcases lt_or_gt_of_ne hbne with hlt | hgt
    · have : L.bktStride * b' + L.bktStride ≤ L.bktStride * b := by nlinarith
      omega
    · have : L.bktStride * b + L.bktStride ≤ L.bktStride * b' := by nlinarith
      omega

private theorem tailRing_slot_ne_add {L : BlockPoolLayout} {bp : BlockPoolState}
    (hv : bp.CoreValid) (hM : L.M = bp.M) (hK : L.K = bp.K) {b : ℕ} (hb : b < L.M)
    {k l : ℕ} (hk : k ≤ bp.r b) (hl : l ≤ bp.r b) (hne : k ≠ l) :
    (bp.head b + k) % (6 * L.K) ≠ (bp.head b + l) % (6 * L.K) := by
  have hrb := (hv.bkt_bounds b (hM.symm ▸ hb)).2.1
  rw [← hK] at hrb
  intro heq
  exact hne (Nat.add_left_cancel (mod_inj_of_range
    (Nat.le_add_right _ _) (by omega) (Nat.le_add_right _ _) (by omega) heq))

private theorem bktMetaOtherFrame_of_bktMeta_slot {L : BlockPoolLayout} {m₁ m₂ : ℕ → ℕ}
    {b j : ℕ} (hb : b < L.M) (hj : j < 5)
    (hbm_ne : ∀ idx < L.bktStride * L.M, idx ≠ L.bktStride * b + j →
      L.rdBktMeta m₂ idx = L.rdBktMeta m₁ idx) :
    L.BktMetaOtherFrame m₁ m₂ := by
  intro b' hb' s hs1 hs2
  have hlt : L.bktStride * b' + s < L.bktStride * L.M := by
    have : (b' + 1) * L.bktStride ≤ L.M * L.bktStride := Nat.mul_le_mul_right _ hb'
    nlinarith
  refine hbm_ne _ hlt fun heq => ?_
  rcases eq_or_ne b' b with rfl | hne
  · omega
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : L.bktStride * b' + L.bktStride ≤ L.bktStride * b := by nlinarith
      omega
    · have : L.bktStride * b + L.bktStride ≤ L.bktStride * b' := by nlinarith
      omega

private theorem bFull_succ_lt_of_not_mid {L : BlockPoolLayout} {bp : BlockPoolState}
    (hv : bp.CoreValid) (hK : bp.K = L.K) (hnfull : ¬ bp.rem + 1 < L.K)
    (hn_max : bp.nSide + 1 < L.maxBlks * L.K) : bp.bFull + 1 < L.maxBlks := by
  have := bp.nSide_eq
  have hrm_lt : bp.rem < bp.K := Nat.mod_lt bp.nSide hv.K_pos
  rw [← hK] at hnfull
  change ¬ bp.rem + 1 < bp.K at hnfull
  have hmul : (bp.bFull + 1) * bp.K < L.maxBlks * bp.K := by
    rw [Nat.add_one_mul]
    exact (by omega : bp.bFull * bp.K + bp.K ≤ bp.nSide + 1).trans_lt (hK ▸ hn_max)
  exact Nat.lt_of_mul_lt_mul_right hmul

private def rdBlkArrProg : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (L, idx) => readPackedGenProg (((L.blkBase, 0), (L.ptrBits, L.w)), idx)

private def wrTailOwnerProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (idx, val)) => writePackedGenProg ((((L.tailOwnerBase, 0), (L.ptrBits, L.w)), idx), val)

private theorem ft_rdBlk {w idx : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier) (hidx : idx < 4 * L.maxBlks) :
    Memory.FramedTriple w s₀ (rdBlkArrProg (L, idx)) 2 ∅ fun r t =>
      r = readPacked L.blkBase L.ptrBits L.w s₀.mem idx ∧ t = s₀ :=
  ft_rdPacked hval (BlockPoolLayout.inFrontier_bounds hfr).2.2.2.2.1 hidx

private theorem ft_wrTailOwner {w idx val : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hidx : idx < 16 * L.M * L.K) (hv : val < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀ (wrTailOwnerProg (L, (idx, val))) 4 L.tailOwnerReg
      fun r t => r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        readPacked L.tailOwnerBase L.ptrBits L.w t.mem idx = val ∧
        ∀ idx', idx' ≠ idx → readPacked L.tailOwnerBase L.ptrBits L.w t.mem idx' =
          readPacked L.tailOwnerBase L.ptrBits L.w s₀.mem idx' :=
  ft_wrSlot hval hwf (BlockPoolLayout.inFrontier_bounds hfr).2.2.2.2.2 hidx hv

private theorem ft_wrHdr {w j v : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hj : j < 8) (hv : Fits w v) :
    Memory.FramedTriple w s₀ (Memory.write (L.hdrBase + j) v) 1 L.hdrReg
      fun r t => r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        t.mem (L.hdrBase + j) = v ∧ ∀ a ≠ L.hdrBase + j, t.mem a = s₀.mem a := by
  have hlt := (BlockPoolLayout.inFrontier_bounds hfr).1
  refine (Memory.FramedTriple.write (S := L.hdrReg)
    (Q := fun r t => r = () ∧ t = ⟨Function.update s₀.mem (L.hdrBase + j) v, s₀.frontier⟩)
    (by omega) hv (Set.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩) ⟨rfl, rfl⟩).wellFormed
    hwf |>.mono le_rfl fun r t ⟨⟨hr, ht⟩, hwt⟩ => ?_
  subst ht
  exact ⟨hr, rfl, hwt, Function.update_self .., fun _ hne => Function.update_of_ne hne ..⟩

private theorem clientResult_rdBlkArrProg (L : BlockPoolLayout) (idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (rdBlkArrProg (L, idx)) =
      readPacked L.blkBase L.ptrBits L.w s.mem idx :=
  rfl

private theorem clientState_rdBlkArrProg (L : BlockPoolLayout) (idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (rdBlkArrProg (L, idx)) = s :=
  rfl

private theorem realizesBounded_pure_slot {α β : Type} [WordEncoding α] [WordEncoding β]
    [NeZero (WordEncoding.width α)]
    (f : α → β) (g : Fin (WordEncoding.width β) → (Fin (WordEncoding.width α) → ℕ) → ℕ)
    (hfg : ∀ x i, WordEncoding.encode (f x) i = g i (WordEncoding.encode x))
    (hg : ∀ i, GlueComputable .exact (g i) (fun _ => True)
      (fun v => Finset.univ.sup' Finset.univ_nonempty v)) :
    RealizesBounded .exact (fun x => (pure (f x) : Memory.Prog β))
      (WordEncoding.encode (α := α)) (WordEncoding.encode (α := β))
      (fun _ _ _ => True ∧ True) (fun _ _ => 0) :=
  RealizesBounded.pure₀ (B := .exact) WordEncoding.encode WordEncoding.encode f g
    (P := fun _ => True) (bound := fun v => Finset.univ.sup' Finset.univ_nonempty v)
    (fun _ _ => True) hfg hg
    (fun _ _ hw _ _ => (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ => hw j)

private theorem realizesBounded_rdBlkArr :
    RealizesBounded .exact rdBlkArrProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (L, idx) _ => L.Valid w ∧ idx < 4 * L.maxBlks) (fun _ _ => 0) := by
  let enc1 := WordEncoding.encode (α := BlockPoolLayout × ℕ)
  let enc2 := WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ)
  let k₁ := WordEncoding.width (BlockPoolLayout × ℕ)
  let g : Fin 5 → (Fin k₁ → ℕ) → ℕ := fun i v => match i.val with
    | 0 => v (Fin.castAdd 1 11) | 1 => 0 | 2 => v (Fin.castAdd 1 5)
    | 3 => v (Fin.castAdd 1 6) | _ => v ⟨13, by decide⟩
  have hpure := realizesBounded_pure_slot
    (fun p : BlockPoolLayout × ℕ => (((p.1.blkBase, 0), (p.1.ptrBits, p.1.w)), p.2))
    g (fun ⟨L, idx⟩ i => by
      fin_cases i
      all_goals simp [g, WordEncoding.encode, WordEncoding.width, Fin.appendEquiv,
        Fin.append, Fin.addCases, encBlockPoolLayout]
      all_goals rfl)
    (fun i => by
      fin_cases i
      · exact GlueComputable.proj _ (fun _ _ => Finset.le_sup' _ (Finset.mem_univ _))
      · exact GlueComputable.const 0 (fun _ _ => Nat.zero_le _)
      all_goals exact GlueComputable.proj _ (fun _ _ => Finset.le_sup' _ (Finset.mem_univ _)))
  have hr := realizesBounded_readPackedGen.reindex
    (fun p : (BlockPoolLayout × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) => p.2)
    ((enc1.prodMap enc2).trans (Fin.appendEquiv k₁ 5).toEmbedding)
    (Fin.natAdd k₁) (fun _ i => (Fin.append_right _ _ i).symm)
  have hbind := RealizesBounded.bind₀_of_run hpure hr
    (fun (L, idx) _ => (((L.blkBase, 0), (L.ptrBits, L.w)), idx))
    (fun _ s => s) (fun _ _ => rfl) (fun _ _ => rfl)
  refine (hbind.congr (fun _ => (pure_bind _ _).symm)).consequence (fun w ⟨L, idx⟩ _ _ _ ⟨hv, hi⟩ =>
    ⟨⟨trivial, trivial⟩, ⟨4 * L.maxBlks, hv.hwEq, hv.hwEq ▸ hv.w_pos, hv.hwEq ▸ hv.hptrBits, hi,
      by simpa only [BlockPoolLayout.endOf, packedWords, Nat.add_zero, hv.hwEq] using
        hv.hfitRegs.2.2.2.2.1⟩⟩)
    (fun _ _ => le_rfl)

private theorem realizesBounded_wrTailOwner :
    RealizesBounded .exact wrTailOwnerProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, (idx, val)) _ => L.Valid w ∧ idx < 16 * L.M * L.K ∧ Fits w val)
      (fun _ _ => 0) := by
  let enc1 := WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ))
  let enc2 := WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ)
  let k₁ := WordEncoding.width (BlockPoolLayout × (ℕ × ℕ))
  let g : Fin 6 → (Fin k₁ → ℕ) → ℕ := fun i v => match i.val with
    | 0 => v (Fin.castAdd 2 12) | 1 => 0 | 2 => v (Fin.castAdd 2 5)
    | 3 => v (Fin.castAdd 2 6) | 4 => v ⟨13, by decide⟩ | _ => v ⟨14, by decide⟩
  have hpure := realizesBounded_pure_slot
    (fun p : BlockPoolLayout × (ℕ × ℕ) =>
      ((((p.1.tailOwnerBase, 0), (p.1.ptrBits, p.1.w)), p.2.1), p.2.2))
    g (fun ⟨L, ⟨idx, val⟩⟩ i => by
      fin_cases i
      all_goals simp [g, WordEncoding.encode, WordEncoding.width, Fin.appendEquiv,
        Fin.append, Fin.addCases, encBlockPoolLayout]
      all_goals rfl)
    (fun i => by
      fin_cases i
      · exact GlueComputable.proj _ (fun _ _ => Finset.le_sup' _ (Finset.mem_univ _))
      · exact GlueComputable.const 0 (fun _ _ => Nat.zero_le _)
      all_goals exact GlueComputable.proj _ (fun _ _ => Finset.le_sup' _ (Finset.mem_univ _)))
  have hwr := realizesBounded_writePackedGen.reindex
    (fun p : (BlockPoolLayout × (ℕ × ℕ)) × ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) => p.2)
    ((enc1.prodMap enc2).trans (Fin.appendEquiv k₁ 6).toEmbedding)
    (Fin.natAdd k₁) (fun _ i => (Fin.append_right _ _ i).symm)
  have hbind := RealizesBounded.bind₀_of_run hpure hwr
    (fun (L, (idx, val)) _ => ((((L.tailOwnerBase, 0), (L.ptrBits, L.w)), idx), val))
    (fun _ s => s) (fun _ _ => rfl) (fun _ _ => rfl)
  refine (hbind.congr (fun _ => (pure_bind _ _).symm)).consequence
    (fun w ⟨L, ⟨idx, val⟩⟩ _ _ _ ⟨hv, hi, _⟩ =>
      ⟨⟨trivial, trivial⟩, ⟨16 * L.M * L.K, hv.hwEq, hv.hwEq ▸ hv.w_pos, hv.hwEq ▸ hv.hptrBits,
        hi, by simpa only [BlockPoolLayout.endOf, packedWords, Nat.add_zero, hv.hwEq] using
          hv.hfitRegs.2.2.2.2.2⟩⟩)
    (fun _ _ => le_rfl)

private def bindTailSlotProg : BlockPoolLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, (b, (rk, tIdx))) => do
    wrTailRingIdxProg (L, (b * (6 * L.K) + rk, tIdx))
    wrTailOwnerProg (L, (2 * tIdx, b))
    wrTailOwnerProg (L, (2 * tIdx + 1, rk))

private theorem bindTailSlot_pres {w b rk tIdx : ℕ} {L : BlockPoolLayout}
    {s₀ s₁ s₂ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (f1 : s₁.frontier = s₀.frontier) (f2 : s₂.frontier = s₁.frontier)
    (hb : b < L.M) (hrk : rk < 6 * L.K)
    (hm1 : Memory.Modifies L.tailRingReg s₀ s₁)
    (htr1 : readPacked L.tailRingBase L.ptrBits L.w s₁.mem (b * (6 * L.K) + rk) = tIdx)
    (htr1_ne : ∀ ix ≠ b * (6 * L.K) + rk,
      readPacked L.tailRingBase L.ptrBits L.w s₁.mem ix =
        readPacked L.tailRingBase L.ptrBits L.w s₀.mem ix)
    (hm2 : Memory.Modifies L.tailOwnerReg s₁ s₂) (htob : L.rdTailOwnerBkt s₂.mem tIdx = b)
    (htob_ne : ∀ ix ≠ 2 * tIdx, readPacked L.tailOwnerBase L.ptrBits L.w s₂.mem ix =
      readPacked L.tailOwnerBase L.ptrBits L.w s₁.mem ix)
    (hm3 : Memory.Modifies L.tailOwnerReg s₂ t) (htor : L.rdTailOwnerRing t.mem tIdx = rk)
    (htor_ne : ∀ ix ≠ 2 * tIdx + 1, readPacked L.tailOwnerBase L.ptrBits L.w t.mem ix =
      readPacked L.tailOwnerBase L.ptrBits L.w s₂.mem ix) :
    L.rdTailRing t.mem b rk = tIdx ∧
    (∀ b' < L.M, ∀ rk' < 6 * L.K, (b' ≠ b ∨ rk' ≠ rk) →
      L.rdTailRing t.mem b' rk' = L.rdTailRing s₀.mem b' rk') ∧
    (∀ i < 8 * L.M, L.rdFreeTbStack t.mem i = L.rdFreeTbStack s₀.mem i ∧
      L.rdTbPhysBlk t.mem i = L.rdTbPhysBlk s₀.mem i) ∧
    L.rdTailOwnerBkt t.mem tIdx = b ∧ L.rdTailOwnerRing t.mem tIdx = rk ∧
    (∀ t' < 8 * L.M * L.K, t' ≠ tIdx → L.rdTailOwnerBkt t.mem t' = L.rdTailOwnerBkt s₀.mem t' ∧
      L.rdTailOwnerRing t.mem t' = L.rdTailOwnerRing s₀.mem t') := by
  have hd := hval.disj_pairs
  have hfr1 : L.inFrontier s₁.frontier := f1 ▸ hfr
  have hfr2 : L.inFrontier s₂.frontier := f2 ▸ hfr1
  have htr_eq : ∀ {ix}, ix < L.tailRingCap →
      readPacked L.tailRingBase L.ptrBits L.w t.mem ix =
        readPacked L.tailRingBase L.ptrBits L.w s₁.mem ix := fun hix =>
    (rdPacked_eq_of_modifies_disj hval hfr2 L.reg_sub_fp.2.2.2.1
      hd.2.2.2.1.2.symm hix hm3).trans
      (rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.1
        hd.2.2.2.1.2.symm hix hm2)
  have h16 : 16 * L.M * L.K = 2 * (8 * L.M * L.K) := by ring
  refine ⟨(htr_eq (BlockPoolLayout.tailRing_idx_lt hb hrk)).trans htr1,
    fun b' hb' rk' hrk' hne => (htr_eq (BlockPoolLayout.tailRing_idx_lt hb' hrk')).trans
      (htr1_ne _ (tailRing_slot_inj hrk' hrk hne)),
    fun i hi => ⟨(htr_eq (BlockPoolLayout.tb_idx_lt hi).1).trans
        (htr1_ne _ (tailRing_slot_ne_tb (i := 2 * i) hb hrk)),
      (htr_eq (BlockPoolLayout.tb_idx_lt hi).2).trans
        (htr1_ne _ (tailRing_slot_ne_tb (i := 2 * i + 1) hb hrk))⟩,
    (htor_ne (2 * tIdx) (by omega)).trans htob, htor, fun t' ht' hne => ?_⟩
  exact ⟨(htor_ne (2 * t') (by omega)).trans ((htob_ne (2 * t') (by omega)).trans
      (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.2
        hd.2.2.2.1.2 (by omega) hm1)),
    (htor_ne (2 * t' + 1) (by omega)).trans ((htob_ne (2 * t' + 1) (by omega)).trans
      (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.2
        hd.2.2.2.1.2 (by omega) hm1))⟩

private theorem bindTailSlotProg_framedTriple {w b rk tIdx : ℕ} {L : BlockPoolLayout}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hb : b < L.M) (hrk : rk < 6 * L.K)
    (ht : tIdx < 8 * L.M * L.K) :
    Memory.FramedTriple w s₀ (bindTailSlotProg (L, (b, (rk, tIdx)))) 12
      (L.tailRingReg ∪ L.tailOwnerReg) fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      L.rdTailRing t.mem b rk = tIdx ∧
      (∀ b' < L.M, ∀ rk' < 6 * L.K, (b' ≠ b ∨ rk' ≠ rk) →
        L.rdTailRing t.mem b' rk' = L.rdTailRing s₀.mem b' rk') ∧
      (∀ i < 8 * L.M, L.rdFreeTbStack t.mem i = L.rdFreeTbStack s₀.mem i ∧
        L.rdTbPhysBlk t.mem i = L.rdTbPhysBlk s₀.mem i) ∧
      L.rdTailOwnerBkt t.mem tIdx = b ∧ L.rdTailOwnerRing t.mem tIdx = rk ∧
      (∀ t' < 8 * L.M * L.K, t' ≠ tIdx → L.rdTailOwnerBkt t.mem t' = L.rdTailOwnerBkt s₀.mem t' ∧
        L.rdTailOwnerRing t.mem t' = L.rdTailOwnerRing s₀.mem t') := by
  have hpb := ptr_bounds hval
  have h16 : 16 * L.M * L.K = 2 * (8 * L.M * L.K) := by ring
  have h1 := ft_wrTailRing hval hwf hfr (BlockPoolLayout.tailRing_idx_lt hb hrk)
    (ht.trans_le hpb.2.2.2.2.1)
  unfold bindTailSlotProg
  dsimp only
  refine (show Memory.FramedTriple w s₀ _ (4 + (4 + 4)) (L.tailRingReg ∪ L.tailOwnerReg) _ from
    ?_).mono (by omega) fun _ _ h => h
  refine Memory.FramedTriple.call h1 Set.subset_union_left
    fun _ s1 ⟨_, f1, hw1, htr1, htr1_ne⟩ hm1 => ?_
  have hfr1 : L.inFrontier s1.frontier := f1 ▸ hfr
  have h2 := ft_wrTailOwner hval hw1 hfr1 (by omega : 2 * tIdx < 16 * L.M * L.K)
    (hb.trans_le hpb.2.1)
  refine Memory.FramedTriple.call h2 Set.subset_union_right
    fun _ s2 ⟨_, f2, hw2, htob, htob_ne⟩ hm2 => ?_
  have hfr2 : L.inFrontier s2.frontier := f2 ▸ hfr1
  have h3 := ft_wrTailOwner hval hw2 hfr2 (by omega : 2 * tIdx + 1 < 16 * L.M * L.K)
    (hrk.trans_le hpb.2.2.1)
  refine h3.weaken Set.subset_union_right fun _ t ⟨_, ft, hwt, htor, htor_ne⟩ hm3 => ?_
  have hp := bindTailSlot_pres hval hfr f1 f2 hb hrk hm1 htr1 htr1_ne hm2 htob htob_ne hm3 htor
    htor_ne
  exact ⟨rfl, ft.trans (f2.trans f1), hwt, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    hp.2.2.2.2.2⟩

private theorem realizesBounded_bindTailSlot :
    RealizesBounded .exact bindTailSlotProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, (rk, tIdx))) _ =>
        L.Valid w ∧ b < L.M ∧ rk < 6 * L.K ∧ tIdx < 8 * L.M * L.K)
      (fun _ _ => 0) := by
  have htr := realizesBounded_wrTailRingIdx
  have hto := realizesBounded_wrTailOwner
  realize
  all_goals
    rcases d with ⟨L, ⟨b, ⟨rk, tIdx⟩⟩⟩
    obtain ⟨hval, hb, hrk, ht⟩ := h
    have := hval.bounds_for_omega
    have hmul : b * (6 * L.K) + rk < L.tailRingCap := BlockPoolLayout.tailRing_idx_lt hb hrk
    have := Nat.lt_trans hmul hval.fits_tailRingCap
    dsimp only
  all_goals
    have h16 : 16 * L.M * L.K = 2 * (8 * L.M * L.K) := by ring
    unfold Fits at *
    omega

private def unresPushProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, P) => do
    let ulen ← Memory.read (L.hdrBase + 1)
    wrBlkArrProg (L, (4 * P, 0))
    wrBlkArrProg (L, (4 * P + 1, ulen))
    wrBlkArrProg (L, (4 * ulen + 3, P))
    Memory.write (L.hdrBase + 1) (ulen + 1)

private theorem unresPush_finish_ft {w P u : ℕ} {L : BlockPoolLayout} {s₀ s1 s2 s3 : Memory.State}
    (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier) (hw3 : Memory.WellFormed w s3)
    (f1 : s1.frontier = s₀.frontier) (f2 : s2.frontier = s1.frontier)
    (f3 : s3.frontier = s2.frontier) (hP : P < L.maxBlks) (hu : u < L.maxBlks)
    (hu_fit : Fits w (u + 1))
    (hm1 : Memory.Modifies L.blkReg s₀ s1)
    (h1 : readPacked L.blkBase L.ptrBits L.w s1.mem (4 * P) = 0)
    (h1_ne : ∀ ix ≠ 4 * P, readPacked L.blkBase L.ptrBits L.w s1.mem ix =
      readPacked L.blkBase L.ptrBits L.w s₀.mem ix)
    (hm2 : Memory.Modifies L.blkReg s1 s2)
    (h2 : readPacked L.blkBase L.ptrBits L.w s2.mem (4 * P + 1) = u)
    (h2_ne : ∀ ix ≠ 4 * P + 1, readPacked L.blkBase L.ptrBits L.w s2.mem ix =
      readPacked L.blkBase L.ptrBits L.w s1.mem ix)
    (hm3 : Memory.Modifies L.blkReg s2 s3)
    (h3 : readPacked L.blkBase L.ptrBits L.w s3.mem (4 * u + 3) = P)
    (h3_ne : ∀ ix ≠ 4 * u + 3, readPacked L.blkBase L.ptrBits L.w s3.mem ix =
      readPacked L.blkBase L.ptrBits L.w s2.mem ix) :
    Memory.FramedTriple w s3 (Memory.write (L.hdrBase + 1) (u + 1)) 1 (L.hdrReg ∪ L.blkReg)
      fun r t => r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        t.mem (L.hdrBase + 1) = u + 1 ∧
        (∀ j < 8, j ≠ 1 → t.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j)) ∧
        L.rdBlkTag t.mem P = 0 ∧
        (∀ Q < L.maxBlks, Q ≠ P → L.rdBlkTag t.mem Q = L.rdBlkTag s₀.mem Q) ∧
        L.rdBlkMeta1 t.mem P = u ∧
        (∀ Q < L.maxBlks, Q ≠ P → L.rdBlkMeta1 t.mem Q = L.rdBlkMeta1 s₀.mem Q) ∧
        (∀ Q < L.maxBlks, L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 s₀.mem Q) ∧
        L.rdUnresStack t.mem u = P ∧
        (∀ i < L.maxBlks, i ≠ u → L.rdUnresStack t.mem i = L.rdUnresStack s₀.mem i) := by
  have hd_hb := hval.disj_pairs.1.2.2.2.1
  have hr_bk := L.reg_sub_fp.2.2.2.2.1
  have hfr1 : L.inFrontier s1.frontier := f1 ▸ hfr
  have hfr2 : L.inFrontier s2.frontier := f2 ▸ hfr1
  have hfr3 : L.inFrontier s3.frontier := f3 ▸ hfr2
  refine (ft_wrHdr hw3 hfr3 (j := 1) (by omega) hu_fit).weaken Set.subset_union_left
    fun _ t ⟨_, ft, hwt, h4, h4_ne⟩ hm4 => ?_
  have h321 : ∀ ix, ix ≠ 4 * u + 3 → ix ≠ 4 * P + 1 → ix ≠ 4 * P →
      readPacked L.blkBase L.ptrBits L.w s3.mem ix =
      readPacked L.blkBase L.ptrBits L.w s₀.mem ix := fun ix a b c =>
    (h3_ne ix a).trans ((h2_ne ix b).trans (h1_ne ix c))
  have hb4 := fun {ix} (hix : ix < 4 * L.maxBlks) =>
    rdPacked_eq_of_modifies_disj hval hfr3 hr_bk hd_hb hix hm4
  exact ⟨rfl, ft.trans (f3.trans (f2.trans f1)), hwt, h4,
    fun j hj hne => (h4_ne _ (by omega)).trans ((hdr_eq_of_modifies_disj hfr2 hj hd_hb.symm
      hm3).trans ((hdr_eq_of_modifies_disj hfr1 hj hd_hb.symm hm2).trans
        (hdr_eq_of_modifies_disj hfr hj hd_hb.symm hm1))),
    (hb4 (by omega)).trans ((h3_ne _ (by omega)).trans ((h2_ne _ (by omega)).trans h1)),
    fun Q hQ hQP => (hb4 (by omega)).trans (h321 _ (by omega) (by omega) (by omega)),
    (hb4 (by omega)).trans ((h3_ne _ (by omega)).trans h2),
    fun Q hQ hQP => (hb4 (by omega)).trans (h321 (4 * Q + 1) (by omega) (by omega) (by omega)),
    fun Q hQ => (hb4 (by omega)).trans (h321 _ (by omega) (by omega) (by omega)),
    (hb4 (by omega)).trans h3,
    fun i hi hiu => (hb4 (by omega)).trans (h321 _ (by omega) (by omega) (by omega))⟩

private theorem unresPushProg_framedTriple {w P : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hP : P < L.maxBlks) (hu : s₀.mem (L.hdrBase + 1) < L.maxBlks) :
    let u := s₀.mem (L.hdrBase + 1)
    Memory.FramedTriple w s₀ (unresPushProg (L, P)) 14 (L.hdrReg ∪ L.blkReg) fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      t.mem (L.hdrBase + 1) = u + 1 ∧
      (∀ j < 8, j ≠ 1 → t.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j)) ∧
      L.rdBlkTag t.mem P = 0 ∧
      (∀ Q < L.maxBlks, Q ≠ P → L.rdBlkTag t.mem Q = L.rdBlkTag s₀.mem Q) ∧
      L.rdBlkMeta1 t.mem P = u ∧
      (∀ Q < L.maxBlks, Q ≠ P → L.rdBlkMeta1 t.mem Q = L.rdBlkMeta1 s₀.mem Q) ∧
      (∀ Q < L.maxBlks, L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 s₀.mem Q) ∧
      L.rdUnresStack t.mem u = P ∧
      (∀ i < L.maxBlks, i ≠ u → L.rdUnresStack t.mem i = L.rdUnresStack s₀.mem i) := by
  have hpb := ptr_bounds hval
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  have hu_fit : Fits w (s₀.mem (L.hdrBase + 1) + 1) :=
    (by omega : s₀.mem (L.hdrBase + 1) + 1 ≤ L.maxBlks).trans_lt hval.fits_maxBlks
  unfold unresPushProg
  dsimp only
  refine (show Memory.FramedTriple w s₀ _ ((4 + (4 + (4 + 1))) + 1) (L.hdrReg ∪ L.blkReg) _ from
    ?_).mono (by omega) fun _ _ h => h
  refine Memory.FramedTriple.read_bind (by omega) ?_
  have w1 := ft_wrBlk hval hwf hfr (by omega : 4 * P < 4 * L.maxBlks) (Nat.two_pow_pos _)
  refine Memory.FramedTriple.call (c₂ := 9) w1 Set.subset_union_right
    fun _ s1 ⟨_, f1, hw1, h1, h1_ne⟩ hm1 => ?_
  have w2 := ft_wrBlk hval hw1 (f1 ▸ hfr) (by omega : 4 * P + 1 < 4 * L.maxBlks)
    (hu.trans_le hpb.2.2.2.2.2.2.1)
  refine Memory.FramedTriple.call (c₂ := 5) w2 Set.subset_union_right
    fun _ s2 ⟨_, f2, hw2, h2, h2_ne⟩ hm2 => ?_
  have w3 := ft_wrBlk hval hw2 (f2 ▸ f1 ▸ hfr)
    (by omega : 4 * s₀.mem (L.hdrBase + 1) + 3 < 4 * L.maxBlks) (hP.trans_le hpb.2.2.2.2.2.2.1)
  refine Memory.FramedTriple.call (c₂ := 1) w3 Set.subset_union_right
    fun _ s3 ⟨_, f3, hw3, h3, h3_ne⟩ hm3 => ?_
  exact unresPush_finish_ft hval hfr hw3 f1 f2 f3 hP hu hu_fit hm1 h1 h1_ne hm2 h2 h2_ne hm3 h3
    h3_ne

private theorem realizesBounded_unresPush :
    RealizesBounded .exact unresPushProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, P) s => L.Valid w ∧ L.inFrontier s.frontier ∧ P < L.maxBlks ∧
        s.mem (L.hdrBase + 1) < L.maxBlks) (fun _ _ => 0) := by
  have hbk := realizesBounded_wrBlkArr
  realize
  all_goals
    rcases d with ⟨L, P⟩
    obtain ⟨hval, hfr, hP, hu⟩ := h
    have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
    have h11 := hval.eleven_le_w
    have hf : L.hdrBase + 8 < 2 ^ w := hval.hwEq ▸ hval.hfitRegs.1
    have := hval.bounds_for_omega
    try dsimp only
  all_goals
    unfold Fits at *
    omega

private def allocTbForProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, P) => do
    let ft ← Memory.read (L.hdrBase + 3)
    if 0 < ft then
      let tb ← rdTailRingIdxProg (L, 6 * L.M * L.K + 2 * (ft - 1))
      Memory.write (L.hdrBase + 3) (ft - 1)
      wrBlkArrProg (L, (4 * P + 2, tb))
      wrTailRingIdxProg (L, (6 * L.M * L.K + 2 * tb + 1, P))
    else
      let tb ← Memory.read (L.hdrBase + 2)
      Memory.write (L.hdrBase + 2) (tb + 1)
      wrBlkArrProg (L, (4 * P + 2, tb))
      wrTailRingIdxProg (L, (6 * L.M * L.K + 2 * tb + 1, P))

private theorem allocTb_write_pair {w P tb : ℕ} {L : BlockPoolLayout} {s₁ : Memory.State}
    (hval : L.Valid w) (hwf1 : Memory.WellFormed w s₁) (hfr1 : L.inFrontier s₁.frontier)
    (hP : P < L.maxBlks) (htb : tb < 8 * L.M) :
    Memory.FramedTriple w s₁
      (do wrBlkArrProg (L, (4 * P + 2, tb))
          wrTailRingIdxProg (L, (6 * L.M * L.K + 2 * tb + 1, P)))
      8 (L.blkReg ∪ L.tailRingReg) fun r t =>
      r = () ∧ t.frontier = s₁.frontier ∧ Memory.WellFormed w t ∧
      (∀ j < 8, t.mem (L.hdrBase + j) = s₁.mem (L.hdrBase + j)) ∧
      L.rdBlkMeta2 t.mem P = tb ∧
      (∀ Q < L.maxBlks, Q ≠ P → L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 s₁.mem Q) ∧
      (∀ Q < L.maxBlks, L.rdBlkTag t.mem Q = L.rdBlkTag s₁.mem Q ∧
        L.rdBlkMeta1 t.mem Q = L.rdBlkMeta1 s₁.mem Q ∧
        L.rdUnresStack t.mem Q = L.rdUnresStack s₁.mem Q) ∧
      L.rdTbPhysBlk t.mem tb = P ∧
      (∀ tb' < 8 * L.M, tb' ≠ tb → L.rdTbPhysBlk t.mem tb' = L.rdTbPhysBlk s₁.mem tb') ∧
      (∀ i < 8 * L.M, L.rdFreeTbStack t.mem i = L.rdFreeTbStack s₁.mem i) ∧
      (∀ b < L.M, ∀ rk < 6 * L.K, L.rdTailRing t.mem b rk = L.rdTailRing s₁.mem b rk) := by
  have hd := hval.disj_pairs
  have hpb := ptr_bounds hval
  have w1 := ft_wrBlk hval hwf1 hfr1 (by omega : 4 * P + 2 < 4 * L.maxBlks)
    (htb.trans_le hpb.2.2.2.1)
  refine (show Memory.FramedTriple w s₁ _ (4 + 4) (L.blkReg ∪ L.tailRingReg) _ from ?_).mono
    (by omega) fun _ _ h => h
  refine Memory.FramedTriple.call w1 Set.subset_union_left
    fun _ s2 ⟨_, f2, hw2, h2, h2_ne⟩ hm2 => ?_
  have hfr2 : L.inFrontier s2.frontier := f2 ▸ hfr1
  have htr_lt := (BlockPoolLayout.tb_idx_lt htb).2
  have w2 := ft_wrTailRing hval hw2 hfr2 htr_lt (hP.trans_le hpb.2.2.2.2.2.2.1)
  refine w2.weaken Set.subset_union_right fun _ t ⟨_, ft, hwt, h3, h3_ne⟩ hm3 =>
    ⟨rfl, ft.trans f2, hwt,
      fun j hj => (hdr_eq_of_modifies_disj hfr2 hj hd.1.2.2.1.symm hm3).trans
        (hdr_eq_of_modifies_disj hfr1 hj hd.1.2.2.2.1.symm hm2),
      (rdPacked_eq_of_modifies_disj hval hfr2 L.reg_sub_fp.2.2.2.2.1 hd.2.2.2.1.1
        (by omega) hm3).trans h2,
      fun Q hQ hQP => (rdPacked_eq_of_modifies_disj hval hfr2 L.reg_sub_fp.2.2.2.2.1
        hd.2.2.2.1.1 (by omega) hm3).trans (h2_ne _ (by omega)),
      fun Q hQ => ⟨(rdPacked_eq_of_modifies_disj hval hfr2 L.reg_sub_fp.2.2.2.2.1
          hd.2.2.2.1.1 (by omega) hm3).trans (h2_ne _ (by omega)),
        (rdPacked_eq_of_modifies_disj hval hfr2 L.reg_sub_fp.2.2.2.2.1
          hd.2.2.2.1.1 (by omega) hm3).trans (h2_ne _ (by omega)),
        (rdPacked_eq_of_modifies_disj hval hfr2 L.reg_sub_fp.2.2.2.2.1
          hd.2.2.2.1.1 (by omega) hm3).trans (h2_ne _ (by omega))⟩,
      h3, fun tb' htb' hne => (h3_ne _ (by omega)).trans
        (rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.1 hd.2.2.2.1.1.symm
          (BlockPoolLayout.tb_idx_lt htb').2 hm2),
      fun i hi => (h3_ne _ (by omega)).trans (rdPacked_eq_of_modifies_disj hval hfr1
        L.reg_sub_fp.2.2.2.1 hd.2.2.2.1.1.symm (BlockPoolLayout.tb_idx_lt hi).1 hm2),
      fun b hb rk hrk => (h3_ne _ (tailRing_slot_ne_tb (i := 2 * tb + 1) hb hrk).symm).trans
        (rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.1 hd.2.2.2.1.1.symm
          (BlockPoolLayout.tailRing_idx_lt hb hrk) hm2)⟩

private theorem allocTb_finish {w P tb : ℕ} {L : BlockPoolLayout} {s₀ s₁ : Memory.State}
    (hval : L.Valid w) (hwf1 : Memory.WellFormed w s₁) (hfr : L.inFrontier s₀.frontier)
    (f1 : s₁.frontier = s₀.frontier) (hm1 : Memory.Modifies L.hdrReg s₀ s₁)
    (hP : P < L.maxBlks) (htb : tb < 8 * L.M)
    {thw' ft' : ℕ} (h2 : s₁.mem (L.hdrBase + 2) = thw') (h3 : s₁.mem (L.hdrBase + 3) = ft')
    (hoth : ∀ j < 8, j ≠ 2 → j ≠ 3 → s₁.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j)) :
    Memory.FramedTriple w s₁
      (do wrBlkArrProg (L, (4 * P + 2, tb))
          wrTailRingIdxProg (L, (6 * L.M * L.K + 2 * tb + 1, P)))
      8 (L.blkReg ∪ L.tailRingReg) fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      t.mem (L.hdrBase + 2) = thw' ∧ t.mem (L.hdrBase + 3) = ft' ∧
      (∀ j < 8, j ≠ 2 → j ≠ 3 → t.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j)) ∧
      L.rdBlkMeta2 t.mem P = tb ∧
      (∀ Q < L.maxBlks, Q ≠ P → L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 s₀.mem Q) ∧
      (∀ Q < L.maxBlks, L.rdBlkTag t.mem Q = L.rdBlkTag s₀.mem Q ∧
        L.rdBlkMeta1 t.mem Q = L.rdBlkMeta1 s₀.mem Q ∧
        L.rdUnresStack t.mem Q = L.rdUnresStack s₀.mem Q) ∧
      L.rdTbPhysBlk t.mem tb = P ∧
      (∀ tb' < 8 * L.M, tb' ≠ tb → L.rdTbPhysBlk t.mem tb' = L.rdTbPhysBlk s₀.mem tb') ∧
      (∀ i < 8 * L.M, L.rdFreeTbStack t.mem i = L.rdFreeTbStack s₀.mem i) ∧
      (∀ b < L.M, ∀ rk < 6 * L.K, L.rdTailRing t.mem b rk = L.rdTailRing s₀.mem b rk) := by
  have hd := hval.disj_pairs
  refine (allocTb_write_pair hval hwf1 (f1 ▸ hfr) hP htb).mono le_rfl
    fun _ t ⟨_, ft, hwt, hhd, hm2, hm2_ne, hbk, htb_e, htb_ne, hftb, htr⟩ =>
    ⟨rfl, ft.trans f1, hwt, (hhd 2 (by omega)).trans h2, (hhd 3 (by omega)).trans h3,
      fun j hj h2' h3' => (hhd j hj).trans (hoth j hj h2' h3'), hm2,
      fun Q hQ hQP => (hm2_ne Q hQ hQP).trans (rdPacked_eq_of_modifies_disj hval hfr
        L.reg_sub_fp.2.2.2.2.1 hd.1.2.2.2.1 (by omega) hm1),
      fun Q hQ => ⟨(hbk Q hQ).1.trans (rdPacked_eq_of_modifies_disj hval hfr
          L.reg_sub_fp.2.2.2.2.1 hd.1.2.2.2.1 (by omega) hm1),
        (hbk Q hQ).2.1.trans (rdPacked_eq_of_modifies_disj hval hfr
          L.reg_sub_fp.2.2.2.2.1 hd.1.2.2.2.1 (by omega) hm1),
        (hbk Q hQ).2.2.trans (rdPacked_eq_of_modifies_disj hval hfr
          L.reg_sub_fp.2.2.2.2.1 hd.1.2.2.2.1 (by omega) hm1)⟩,
      htb_e, fun tb' htb' hne => (htb_ne tb' htb' hne).trans (rdPacked_eq_of_modifies_disj hval hfr
        L.reg_sub_fp.2.2.2.1 hd.1.2.2.1 (BlockPoolLayout.tb_idx_lt htb').2 hm1),
      fun i hi => (hftb i hi).trans (rdPacked_eq_of_modifies_disj hval hfr
        L.reg_sub_fp.2.2.2.1 hd.1.2.2.1 (BlockPoolLayout.tb_idx_lt hi).1 hm1),
      fun b hb rk hrk => (htr b hb rk hrk).trans (rdPacked_eq_of_modifies_disj hval hfr
        L.reg_sub_fp.2.2.2.1 hd.1.2.2.1
        (BlockPoolLayout.tailRing_idx_lt hb hrk) hm1)⟩

private theorem allocTb_fit_8M {w : ℕ} {L : BlockPoolLayout} (hval : L.Valid w) :
    ∀ x, x ≤ 8 * L.M → Fits w x := fun x hx => by
  have hK8 : 8 * L.M ≤ 8 * L.M * L.K := Nat.le_mul_of_pos_right _ hval.K_pos
  have h816 : 8 * L.M * L.K ≤ 16 * L.M * L.K := Nat.mul_le_mul_right L.K (by omega)
  exact hx.trans_lt (hK8.trans_lt (h816.trans_lt hval.fit_tailOwner))

private theorem allocTbForProg_framedTriple {w P : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hP : P < L.maxBlks) (hft : s₀.mem (L.hdrBase + 3) ≤ 8 * L.M)
    (hpop : 0 < s₀.mem (L.hdrBase + 3) →
      L.rdFreeTbStack s₀.mem (s₀.mem (L.hdrBase + 3) - 1) < 8 * L.M)
    (hnew : s₀.mem (L.hdrBase + 3) = 0 → s₀.mem (L.hdrBase + 2) < 8 * L.M) :
    let ft := s₀.mem (L.hdrBase + 3)
    let thw := s₀.mem (L.hdrBase + 2)
    let tb := if 0 < ft then L.rdFreeTbStack s₀.mem (ft - 1) else thw
    Memory.FramedTriple w s₀ (allocTbForProg (L, P)) 12
      (L.hdrReg ∪ L.blkReg ∪ L.tailRingReg) fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      t.mem (L.hdrBase + 2) = (if 0 < ft then thw else thw + 1) ∧
      t.mem (L.hdrBase + 3) = (if 0 < ft then ft - 1 else ft) ∧
      (∀ j < 8, j ≠ 2 → j ≠ 3 → t.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j)) ∧
      L.rdBlkMeta2 t.mem P = tb ∧
      (∀ Q < L.maxBlks, Q ≠ P → L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 s₀.mem Q) ∧
      (∀ Q < L.maxBlks, L.rdBlkTag t.mem Q = L.rdBlkTag s₀.mem Q ∧
        L.rdBlkMeta1 t.mem Q = L.rdBlkMeta1 s₀.mem Q ∧
        L.rdUnresStack t.mem Q = L.rdUnresStack s₀.mem Q) ∧
      L.rdTbPhysBlk t.mem tb = P ∧
      (∀ tb' < 8 * L.M, tb' ≠ tb → L.rdTbPhysBlk t.mem tb' = L.rdTbPhysBlk s₀.mem tb') ∧
      (∀ i < 8 * L.M, L.rdFreeTbStack t.mem i = L.rdFreeTbStack s₀.mem i) ∧
      (∀ b < L.M, ∀ rk < 6 * L.K, L.rdTailRing t.mem b rk = L.rdTailRing s₀.mem b rk) := by
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  have hb_tr := (BlockPoolLayout.inFrontier_bounds hfr).2.2.2.1
  unfold allocTbForProg
  dsimp only
  refine (show Memory.FramedTriple w s₀ _ (11 + 1) (L.hdrReg ∪ L.blkReg ∪ L.tailRingReg) _ from
    ?_).mono (by omega) fun _ _ h => h
  refine Memory.FramedTriple.read_bind (by omega) ?_
  refine Memory.FramedTriple.ite (fun hpos => ?_) (fun hzero => ?_)
  · have r1 := ft_rdPacked hval hb_tr
      (BlockPoolLayout.tb_idx_lt (by omega : s₀.mem (L.hdrBase + 3) - 1 < 8 * L.M)).1
    have w1 := ft_wrHdr hwf hfr (j := 3) (v := s₀.mem (L.hdrBase + 3) - 1) (by omega)
      (allocTb_fit_8M hval _ (by omega))
    refine (show Memory.FramedTriple w s₀ _ (2 + (1 + 8)) (L.hdrReg ∪ L.blkReg ∪ L.tailRingReg) _
      from ?_).mono (by omega) fun _ _ h => h
    refine Memory.FramedTriple.call_eq r1 (Set.empty_subset _) ?_
    refine Memory.FramedTriple.call (c₂ := 8) w1 (Set.subset_union_left.trans Set.subset_union_left)
      fun _ s1 ⟨_, f1, hw1, h3, h3_ne⟩ hm1 => ?_
    repeat rw [ite_eq_left hpos]
    exact (allocTb_finish hval hw1 hfr f1 hm1 hP (hpop hpos) (h3_ne _ (by omega)) h3
      fun _ _ h2 _ => h3_ne _ (by omega)).frame_mono
      (Set.union_subset (Set.subset_union_right.trans Set.subset_union_left) Set.subset_union_right)
  · have hz0 : s₀.mem (L.hdrBase + 3) = 0 := by omega
    have w1 := ft_wrHdr hwf hfr (j := 2) (v := s₀.mem (L.hdrBase + 2) + 1) (by omega)
      (allocTb_fit_8M hval _ (by omega))
    refine (show Memory.FramedTriple w s₀ _ ((1 + 8) + 1) (L.hdrReg ∪ L.blkReg ∪ L.tailRingReg) _
      from ?_).mono (by omega) fun _ _ h => h
    refine Memory.FramedTriple.read_bind (by omega) ?_
    refine Memory.FramedTriple.call (c₂ := 8) w1 (Set.subset_union_left.trans Set.subset_union_left)
      fun _ s1 ⟨_, f1, hw1, h2, h2_ne⟩ hm1 => ?_
    repeat rw [ite_eq_right hzero]
    exact (allocTb_finish hval hw1 hfr f1 hm1 hP (hnew hz0) h2 (h2_ne _ (by omega))
      fun _ _ _ h3 => h2_ne _ (by omega)).frame_mono (Set.union_subset
      (Set.subset_union_right.trans Set.subset_union_left) Set.subset_union_right)

private theorem realizesBounded_allocTbFor :
    RealizesBounded .exact allocTbForProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, P) s => L.Valid w ∧ L.inFrontier s.frontier ∧ P < L.maxBlks ∧
        s.mem (L.hdrBase + 3) ≤ 8 * L.M ∧
        (0 < s.mem (L.hdrBase + 3) → L.rdFreeTbStack s.mem (s.mem (L.hdrBase + 3) - 1) < 8 * L.M) ∧
        (s.mem (L.hdrBase + 3) = 0 → s.mem (L.hdrBase + 2) < 8 * L.M)) (fun _ _ => 0) := by
  have htr_r := realizesBounded_rdTailRingIdx
  have hbk_w := realizesBounded_wrBlkArr
  have htr_w := realizesBounded_wrTailRingIdx
  realize
  all_goals
    rcases d with ⟨L, P⟩
    obtain ⟨hval, hfr, hP, hft, hpop, hnew⟩ := h
    have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
    have h11 := hval.eleven_le_w
    have hf : L.hdrBase + 8 < 2 ^ w := hval.hwEq ▸ hval.hfitRegs.1
    have := hval.bounds_for_omega
    have htr_w : L.tailRingCap < 2 ^ w := hval.hwEq ▸ hval.fits_tailRingCap
    have h8M_w : 8 * L.M < 2 ^ w :=
      (show 8 * L.M ≤ 16 * L.M * L.K by
         rw [show 16 * L.M * L.K = 8 * L.M * (2 * L.K) by ring]
         exact Nat.le_mul_of_pos_right _ (by omega)).trans_lt (hval.hwEq ▸ hval.fit_tailOwner)
    simp only [clientResult_rdTailRingIdxProg] at *
    dsimp only [BlockPoolLayout.rdFreeTbStack] at *
  all_goals first
    | exact hval
    | exact (BlockPoolLayout.tb_idx_lt (by omega : s.mem (L.hdrBase + 3) - 1 < 8 * L.M)).1
    | (by_cases hpos : 0 < s.mem (L.hdrBase + 3)
       · have hp := hpop hpos
         unfold BlockPoolLayout.tailRingCap Fits at *
         omega
       · contradiction)
    | (have hn := hnew (by omega)
       unfold BlockPoolLayout.tailRingCap Fits at *
       omega)
    | (unfold BlockPoolLayout.tailRingCap Fits at *
       omega)

private theorem rawAppend_common_facts_loc {bp : BlockPoolState} (hbal : bp.Balanced)
    {b : ℕ} (hb : b < bp.M) :
    bp.r b + 1 < 6 * bp.K ∧ bp.blkMeta2 bp.bFull * bp.K + bp.rem < 8 * bp.M * bp.K := by
  have hv := hbal.core
  have hK := hv.K_pos
  have hK64 := hv.K_ge
  have hoff_lt : bp.rem < bp.K := Nat.mod_lt bp.nSide hK
  obtain ⟨htb_top_lt, _⟩ := hv.tbAlloc.tb_fwd bp.bFull le_rfl (Or.inl hv.blkTag_top)
  obtain ⟨_, _, _, hc_le, _⟩ := hv.bkt_bounds b hb
  have hh_b := hbal.hyst b hb
  have hr_add_lt : bp.r b + 1 < 6 * bp.K := by
    unfold BlockPoolState.BktHyst at hh_b
    have := BlockPoolState.actCur_le_K hc_le
    split_ifs at hh_b
    all_goals omega
  refine ⟨hr_add_lt, ?_⟩
  rw [Nat.mul_comm (bp.blkMeta2 bp.bFull)]
  exact Nat.mul_add_lt_mul_of_lt_of_lt
    (htb_top_lt.trans_le hv.tbAlloc.tbHighWater_le_max) hoff_lt

private theorem rawPostAppend_blkTag_else {bp : BlockPoolState} (hv : bp.CoreValid) {b : ℕ}
    (hmid : ¬ bp.rem + 1 < bp.K) :
    (bp.rawPostAppend b).blkTag = Function.update bp.blkTag (bp.bFull + 1) 0 := by
  ext Q
  unfold BlockPoolState.rawPostAppend
  rw [ite_eq_right hmid]
  unfold BlockPoolState.allocTbFor BlockPoolState.unresPush BlockPoolState.bindTailSlot
  dsimp only
  split_ifs
  all_goals
    dsimp only
    rcases eq_or_ne Q (bp.bFull + 1) with rfl | hne
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hne, Function.update_of_ne hne]
      by_cases h0 : Q = bp.bFull
      · rw [h0, Function.update_self, hv.blkTag_top]
      · rw [Function.update_of_ne h0]

private structure RawPostAppendCommon (bp bp' : BlockPoolState) (b : ℕ) : Prop where
  M : bp'.M = bp.M
  K : bp'.K = bp.K
  maxSlabs : bp'.maxSlabs = bp.maxSlabs
  nSide : bp'.nSide = bp.nSide + 1
  q : bp'.q = bp.q
  r : bp'.r = Function.update bp.r b (bp.r b + 1)
  head : bp'.head = bp.head
  actCode : bp'.actCode = bp.actCode
  actBlk : bp'.actBlk = bp.actBlk
  slabOf : bp'.slabOf = bp.slabOf
  tailRing : bp'.tailRing = Function.update bp.tailRing b
    (Function.update (bp.tailRing b) ((bp.head b + bp.r b) % (6 * bp.K))
      (bp.blkMeta2 bp.bFull * bp.K + bp.rem))
  tailOwnerBkt : bp'.tailOwnerBkt =
    Function.update bp.tailOwnerBkt (bp.blkMeta2 bp.bFull * bp.K + bp.rem) b
  tailOwnerRing : bp'.tailOwnerRing =
    Function.update bp.tailOwnerRing (bp.blkMeta2 bp.bFull * bp.K + bp.rem)
      ((bp.head b + bp.r b) % (6 * bp.K))
  topSwapAct : bp'.topSwapAct = bp.topSwapAct
  topSwapSrc : bp'.topSwapSrc = bp.topSwapSrc
  topSwapDst : bp'.topSwapDst = bp.topSwapDst
  topSwapCur : bp'.topSwapCur = bp.topSwapCur

private structure RawPostAppendThen (bp bp' : BlockPoolState) : Prop where
  bFull : bp'.bFull = bp.bFull
  rem : bp'.rem = bp.rem + 1
  blkTag : bp'.blkTag = bp.blkTag
  blkMeta1 : bp'.blkMeta1 = bp.blkMeta1
  blkMeta2 : bp'.blkMeta2 = bp.blkMeta2
  unresLen : bp'.unresLen = bp.unresLen
  unresStack : bp'.unresStack = bp.unresStack
  tbHighWater : bp'.tbHighWater = bp.tbHighWater
  freeTbTop : bp'.freeTbTop = bp.freeTbTop
  freeTbStack : bp'.freeTbStack = bp.freeTbStack
  tbPhysBlk : bp'.tbPhysBlk = bp.tbPhysBlk

private structure RawPostAppendElse (bp bp' : BlockPoolState) : Prop where
  bFull : bp'.bFull = bp.bFull + 1
  rem : bp'.rem = 0
  blkTag : bp'.blkTag = Function.update bp.blkTag (bp.bFull + 1) 0
  blkMeta1 : bp'.blkMeta1 = Function.update bp.blkMeta1 bp.bFull bp.unresLen
  unresLen : bp'.unresLen = bp.unresLen + 1
  unresStack : bp'.unresStack = Function.update bp.unresStack bp.unresLen bp.bFull
  tbHighWater : bp'.tbHighWater = (bp.allocTbFor (bp.bFull + 1)).tbHighWater
  freeTbTop : bp'.freeTbTop = (bp.allocTbFor (bp.bFull + 1)).freeTbTop
  freeTbStack : bp'.freeTbStack = (bp.allocTbFor (bp.bFull + 1)).freeTbStack
  tbPhysBlk : bp'.tbPhysBlk = (bp.allocTbFor (bp.bFull + 1)).tbPhysBlk
  blkMeta2 : bp'.blkMeta2 = (bp.allocTbFor (bp.bFull + 1)).blkMeta2

private theorem rawPostAppend_common_loc (bp : BlockPoolState) (b : ℕ) :
    RawPostAppendCommon bp (bp.rawPostAppend b) b := by
  by_cases hmid : bp.rem + 1 < bp.K
  · unfold BlockPoolState.rawPostAppend
    rw [ite_eq_left hmid]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold BlockPoolState.rawPostAppend
    rw [ite_eq_right hmid]
    unfold BlockPoolState.allocTbFor BlockPoolState.unresPush BlockPoolState.bindTailSlot
    split_ifs
    all_goals
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem rawPostAppend_then_loc {bp : BlockPoolState} (hv : bp.CoreValid) (b : ℕ)
    (hmid : bp.rem + 1 < bp.K) : RawPostAppendThen bp (bp.rawPostAppend b) := by
  have hK := hv.K_pos
  have hns1 : bp.nSide + 1 = bp.bFull * bp.K + (bp.rem + 1) := by
    have := bp.nSide_eq
    omega
  have hbf : (bp.nSide + 1) / bp.K = bp.bFull := by
    rw [hns1, Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hmid, zero_add]
  have hrm : (bp.nSide + 1) % bp.K = bp.rem + 1 := by
    rw [hns1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid]
  unfold BlockPoolState.rawPostAppend
  rw [ite_eq_left hmid]
  exact ⟨hbf, hrm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem rawPostAppend_else_loc {bp : BlockPoolState} (hv : bp.CoreValid) (b : ℕ)
    (hmid : ¬ bp.rem + 1 < bp.K) :
    RawPostAppendElse bp (bp.rawPostAppend b) ∧
      (∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) →
        (bp.rawPostAppend b).tbPhysBlk (bp.blkMeta2 P) = P) := by
  have hK := hv.K_pos
  have hrm_lt : bp.rem < bp.K := Nat.mod_lt bp.nSide hK
  have hns1 : bp.nSide + 1 = (bp.bFull + 1) * bp.K := by
    have := bp.nSide_eq
    rw [Nat.add_one_mul]
    omega
  have hbf : (bp.nSide + 1) / bp.K = bp.bFull + 1 := by
    rw [hns1, Nat.mul_div_cancel _ hK]
  have hrm : (bp.nSide + 1) % bp.K = 0 := by
    rw [hns1, Nat.mul_mod_left]
  have h_bf : (bp.rawPostAppend b).bFull = bp.bFull + 1 := by
    unfold BlockPoolState.rawPostAppend
    rw [ite_eq_right hmid]
    unfold BlockPoolState.allocTbFor BlockPoolState.unresPush BlockPoolState.bindTailSlot
      BlockPoolState.bFull
    split_ifs
    all_goals exact hbf
  have h_rm : (bp.rawPostAppend b).rem = 0 := by
    unfold BlockPoolState.rawPostAppend
    rw [ite_eq_right hmid]
    unfold BlockPoolState.allocTbFor BlockPoolState.unresPush BlockPoolState.bindTailSlot
      BlockPoolState.rem
    split_ifs
    all_goals exact hrm
  have h_bt := rawPostAppend_blkTag_else (b := b) hv hmid
  have htb_inv : ∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) →
      (bp.allocTbFor (bp.bFull + 1)).tbPhysBlk (bp.blkMeta2 P) = P :=
    fun _ hP ht => hv.allocTbFor_tbPhysBlk_pres hP ht
  refine ⟨?_, fun P hP ht => ?_⟩
  · refine ⟨h_bf, h_rm, h_bt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      unfold BlockPoolState.rawPostAppend
      rw [ite_eq_right hmid]
      unfold BlockPoolState.allocTbFor BlockPoolState.unresPush BlockPoolState.bindTailSlot
      dsimp only
      split_ifs
      all_goals rfl
  · unfold BlockPoolState.rawPostAppend
    rw [ite_eq_right hmid]
    unfold BlockPoolState.allocTbFor BlockPoolState.unresPush BlockPoolState.bindTailSlot
    dsimp only
    have := htb_inv P hP ht
    unfold BlockPoolState.allocTbFor at this
    by_cases hp : 0 < bp.freeTbTop
    · simpa only [ite_eq_left hp] using this
    · simpa only [ite_eq_right hp] using this

private theorem rawPostAppend_bkt_tailRing {b b' : ℕ} {L : BlockPoolLayout}
    {bp bp' : BlockPoolState} {s₀ t : Memory.State} (hrep : BlockPoolRep L bp s₀.mem)
    (hv : bp.CoreValid) (hb : b < L.M) (hb' : b' < L.M) (hc : RawPostAppendCommon bp bp' b)
    (htr_new : L.rdTailRing t.mem b ((bp.head b + bp.r b) % (6 * L.K)) =
      bp.blkMeta2 bp.bFull * bp.K + bp.rem)
    (htr_ne : ∀ b₁ < L.M, ∀ rk₁ < 6 * L.K,
      (b₁ ≠ b ∨ rk₁ ≠ (bp.head b + bp.r b) % (6 * L.K)) →
      L.rdTailRing t.mem b₁ rk₁ = L.rdTailRing s₀.mem b₁ rk₁) :
    ∀ k, bp'.actCur b' ≤ k → k < bp'.r b' →
      L.rdTailRing t.mem b' ((bp'.head b' + k) % (6 * L.K)) =
      bp'.tailRing b' ((bp'.head b' + k) % (6 * L.K)) := by
  have hM := hrep.M_eq
  have hK := hrep.K_eq
  intro k hk1 hk2
  rw [BlockPoolState.actCur_of_eq hc.K (congrFun hc.actCode b')] at hk1
  have htr_u := hc.tailRing
  rw [← hK] at htr_new htr_ne
  rw [hc.head, htr_u, ← hK]
  have hrk_lt : (bp.head b' + k) % (6 * bp.K) < 6 * bp.K :=
    Nat.mod_lt _ (Nat.mul_pos (by decide) hv.K_pos)
  by_cases he : b' = b
  · subst he
    rw [hc.r, Function.update_self] at hk2
    rcases eq_or_ne k (bp.r b') with rfl | hkl
    · rw [htr_new, Function.update_self, Function.update_self]
    · have hrk_ne := tailRing_slot_ne_add hv hM.symm hK.symm hb' (by omega) le_rfl hkl
      rw [← hK] at hrk_ne
      rw [htr_ne b' hb' _ hrk_lt (Or.inr hrk_ne), Function.update_self,
        Function.update_of_ne hrk_ne]
      exact hK ▸ hrep.bkt_tailRing b' hb' k hk1 (by omega)
  · rw [hc.r, Function.update_of_ne he] at hk2
    rw [htr_ne b' hb' _ hrk_lt (Or.inl he), Function.update_of_ne he]
    exact hK ▸ hrep.bkt_tailRing b' hb' k hk1 hk2

private theorem rawPostAppend_bkt_rep {w b : ℕ} {L : BlockPoolLayout} {bp bp' : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hrep : BlockPoolRep L bp s₀.mem)
    (hv : bp.CoreValid) (hb : b < L.M) (hc : RawPostAppendCommon bp bp' b)
    (hbm_r : L.rdBktMeta t.mem (L.bktStride * b + 1) = bp.r b + 1)
    (hbm_ne : ∀ idx < L.bktStride * L.M, idx ≠ L.bktStride * b + 1 →
      L.rdBktMeta t.mem idx = L.rdBktMeta s₀.mem idx)
    (htr_new : L.rdTailRing t.mem b ((bp.head b + bp.r b) % (6 * L.K)) =
      bp.blkMeta2 bp.bFull * bp.K + bp.rem)
    (htr_ne : ∀ b' < L.M, ∀ rk' < 6 * L.K,
      (b' ≠ b ∨ rk' ≠ (bp.head b + bp.r b) % (6 * L.K)) →
      L.rdTailRing t.mem b' rk' = L.rdTailRing s₀.mem b' rk')
    (hsl_e : ∀ b' < L.M, ∀ vp < bp.q b', L.rdSlabOf t.mem b' vp = L.rdSlabOf s₀.mem b' vp) :
    ∀ b' < L.M, let s := L.bktStride * b'
      L.rdBktMeta t.mem (s + 0) = bp'.q b' ∧ L.rdBktMeta t.mem (s + 1) = bp'.r b' ∧
      L.rdBktMeta t.mem (s + 2) = bp'.head b' ∧ L.rdBktMeta t.mem (s + 3) = bp'.actCode b' ∧
      (bp'.actCode b' ≠ 0 → L.rdBktMeta t.mem (s + 4) = bp'.actBlk b') ∧
      (∀ vp < bp'.q b', L.rdSlabOf t.mem b' vp = bp'.slabOf b' vp) ∧
      (∀ k, bp'.actCur b' ≤ k → k < bp'.r b' →
        L.rdTailRing t.mem b' ((bp'.head b' + k) % (6 * L.K)) =
        bp'.tailRing b' ((bp'.head b' + k) % (6 * L.K))) := by
  intro b' hb'
  have ilt := fun {j} (hj : j < 5) => BlockPoolLayout.bktMeta_idx_lt hval hb' hj
  have inj := fun {j j'} (hj : j < 5) (hj' : j' < 5) (hne : b' ≠ b ∨ j' ≠ j) =>
    bktMeta_idx_inj hval hj hj' hne
  refine ⟨(hbm_ne _ (ilt (by omega)) (inj (by omega) (by omega) (Or.inr (by omega)))).trans
      (hc.q ▸ hrep.bkt_q b' hb'), ?_,
    (hbm_ne _ (ilt (by omega)) (inj (by omega) (by omega) (Or.inr (by omega)))).trans
      (hc.head ▸ hrep.bkt_head b' hb'),
    (hbm_ne _ (ilt (by omega)) (inj (by omega) (by omega) (Or.inr (by omega)))).trans
      (hc.actCode ▸ hrep.bkt_actCode b' hb'),
    fun hn => (hbm_ne _ (ilt (by omega)) (inj (by omega) (by omega) (Or.inr (by omega)))).trans
      (hc.actBlk ▸ hrep.bkt_actBlk b' hb' (hc.actCode ▸ hn)),
    fun vp hvp => (hsl_e b' hb' vp (hc.q ▸ hvp)).trans (hc.slabOf ▸ hrep.bkt_slabOf b' hb' vp
      (hc.q ▸ hvp)), rawPostAppend_bkt_tailRing hrep hv hb hb' hc htr_new htr_ne⟩
  · by_cases he : b' = b
    · subst he
      rw [hbm_r, hc.r, Function.update_self]
    · rw [hbm_ne _ (ilt (by omega)) (inj (by omega) (by omega) (Or.inl he)),
        hrep.bkt_r b' hb', hc.r, Function.update_of_ne he]

private theorem rawPostAppend_tailOwner_rep {b : ℕ} {L : BlockPoolLayout}
    {bp bp' : BlockPoolState} {s₀ t : Memory.State}
    (hrep : BlockPoolRep L bp s₀.mem) (hv : bp.CoreValid) (hv' : bp'.CoreValid) (hb : b < L.M)
    (hc : RawPostAppendCommon bp bp' b)
    (htob : L.rdTailOwnerBkt t.mem (bp.blkMeta2 bp.bFull * bp.K + bp.rem) = b)
    (htor : L.rdTailOwnerRing t.mem (bp.blkMeta2 bp.bFull * bp.K + bp.rem) =
      (bp.head b + bp.r b) % (6 * L.K))
    (hto_ne : ∀ t' < 8 * L.M * L.K, t' ≠ bp.blkMeta2 bp.bFull * bp.K + bp.rem →
      L.rdTailOwnerBkt t.mem t' = L.rdTailOwnerBkt s₀.mem t' ∧
      L.rdTailOwnerRing t.mem t' = L.rdTailOwnerRing s₀.mem t') :
    ∀ t', bp'.LiveTail t' →
      L.rdTailOwnerBkt t.mem t' = bp'.tailOwnerBkt t' ∧
      L.rdTailOwnerRing t.mem t' = bp'.tailOwnerRing t' := by
  have hM := hrep.M_eq
  have hK := hrep.K_eq
  intro t' ht'
  have ht'_lt := (hv'.liveTail_lt ht').trans_eq (by rw [hc.M, hM, hc.K, hK])
  rw [hc.tailOwnerBkt, hc.tailOwnerRing]
  rcases eq_or_ne t' (bp.blkMeta2 bp.bFull * bp.K + bp.rem) with rfl | hne
  · rw [Function.update_self, Function.update_self]
    exact ⟨htob, hK ▸ htor⟩
  · rw [Function.update_of_ne hne, Function.update_of_ne hne]
    obtain ⟨b', hb', k, hk1, hk2, htr'⟩ := ht'
    rw [hc.M] at hb'
    rw [BlockPoolState.actCur_of_eq hc.K (congrFun hc.actCode b')] at hk1
    rw [hc.r] at hk2
    have htr_u := hc.tailRing
    rw [hc.head, hc.K, htr_u] at htr'
    have hx0 : bp.LiveTail t' := by
      by_cases he : b' = b
      · subst he
        rw [Function.update_self] at hk2 htr'
        rcases eq_or_ne k (bp.r b') with rfl | hkl
        · rw [Function.update_self] at htr'
          exact absurd htr'.symm hne
        · have hrk_ne := tailRing_slot_ne_add hv hM.symm hK.symm (hM ▸ hb')
            (by omega) le_rfl hkl
          rw [← hK] at hrk_ne
          rw [Function.update_of_ne hrk_ne] at htr'
          exact ⟨b', hb', k, hk1, by omega, htr'⟩
      · rw [Function.update_of_ne he] at hk2 htr'
        exact ⟨b', hb', k, hk1, hk2, htr'⟩
    exact ⟨(hto_ne t' ht'_lt hne).1.trans (hrep.tailOwnerBkt t' hx0),
      (hto_ne t' ht'_lt hne).2.trans (hrep.tailOwnerRing t' hx0)⟩

private theorem rawPostAppend_mid_bkt_to {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hv : bp.CoreValid) (hv' : (bp.rawPostAppend b).CoreValid)
    (hb : b < L.M)
    (hm : Memory.Modifies (L.tailRingReg ∪ L.tailOwnerReg ∪ L.hdrReg ∪ L.bktMetaReg) s₀ s₁)
    (hbm_r : L.rdBktMeta s₁.mem (L.bktStride * b + 1) = bp.r b + 1)
    (hbm_ne : ∀ idx < L.bktStride * L.M, idx ≠ L.bktStride * b + 1 →
      L.rdBktMeta s₁.mem idx = L.rdBktMeta s₀.mem idx)
    (htr_new : L.rdTailRing s₁.mem b ((bp.head b + bp.r b) % (6 * L.K)) =
      bp.blkMeta2 bp.bFull * bp.K + bp.rem)
    (htr_ne : ∀ b' < L.M, ∀ rk' < 6 * L.K,
      (b' ≠ b ∨ rk' ≠ (bp.head b + bp.r b) % (6 * L.K)) →
      L.rdTailRing s₁.mem b' rk' = L.rdTailRing s₀.mem b' rk')
    (htob : L.rdTailOwnerBkt s₁.mem (bp.blkMeta2 bp.bFull * bp.K + bp.rem) = b)
    (htor : L.rdTailOwnerRing s₁.mem (bp.blkMeta2 bp.bFull * bp.K + bp.rem) =
      (bp.head b + bp.r b) % (6 * L.K))
    (hto_ne : ∀ t' < 8 * L.M * L.K, t' ≠ bp.blkMeta2 bp.bFull * bp.K + bp.rem →
      L.rdTailOwnerBkt s₁.mem t' = L.rdTailOwnerBkt s₀.mem t' ∧
      L.rdTailOwnerRing s₁.mem t' = L.rdTailOwnerRing s₀.mem t') :
    let bp' := bp.rawPostAppend b
    (∀ b' < L.M, let s := L.bktStride * b'
      L.rdBktMeta s₁.mem (s + 0) = bp'.q b' ∧ L.rdBktMeta s₁.mem (s + 1) = bp'.r b' ∧
      L.rdBktMeta s₁.mem (s + 2) = bp'.head b' ∧ L.rdBktMeta s₁.mem (s + 3) = bp'.actCode b' ∧
      (bp'.actCode b' ≠ 0 → L.rdBktMeta s₁.mem (s + 4) = bp'.actBlk b') ∧
      (∀ vp < bp'.q b', L.rdSlabOf s₁.mem b' vp = bp'.slabOf b' vp) ∧
      (∀ k, bp'.actCur b' ≤ k → k < bp'.r b' →
        L.rdTailRing s₁.mem b' ((bp'.head b' + k) % (6 * L.K)) =
        bp'.tailRing b' ((bp'.head b' + k) % (6 * L.K)))) ∧
    (∀ t', bp'.LiveTail t' →
      L.rdTailOwnerBkt s₁.mem t' = bp'.tailOwnerBkt t' ∧
      L.rdTailOwnerRing s₁.mem t' = bp'.tailOwnerRing t') := by
  have hd := hval.disj_pairs
  have hsl_d : Disjoint (L.tailRingReg ∪ L.tailOwnerReg ∪ L.hdrReg ∪ L.bktMetaReg) L.slabOfReg :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨hd.2.2.1.1.symm, hd.2.2.1.2.2.symm⟩, hd.1.2.1⟩, hd.2.1.1⟩
  have hsl_e : ∀ b' < L.M, ∀ vp < bp.q b', L.rdSlabOf s₁.mem b' vp = L.rdSlabOf s₀.mem b' vp :=
    fun b' hb' vp hvp => rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.1
      hsl_d (BlockPoolLayout.slabOf_idx_lt hb'
        (hrep.maxSlabs_eq ▸ hvp.trans_le (hv.bkt_bounds b' (hrep.M_eq.symm ▸ hb')).1)) hm
  have hc := rawPostAppend_common_loc bp b
  exact ⟨rawPostAppend_bkt_rep hval hrep hv hb hc hbm_r hbm_ne htr_new htr_ne hsl_e,
    rawPostAppend_tailOwner_rep hrep hv hv' hb hc htob htor hto_ne⟩

private theorem rawPostAppend_rep_then_blk {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hv : bp.CoreValid)
    (htn : RawPostAppendThen bp (bp.rawPostAppend b))
    (hm : Memory.Modifies (L.tailRingReg ∪ L.tailOwnerReg ∪ L.hdrReg ∪ L.bktMetaReg) s₀ t)
    (hftb : ∀ i < 8 * L.M, L.rdFreeTbStack t.mem i = L.rdFreeTbStack s₀.mem i ∧
      L.rdTbPhysBlk t.mem i = L.rdTbPhysBlk s₀.mem i) :
    let bp' := bp.rawPostAppend b
    (∀ P ≤ bp'.bFull, L.rdBlkTag t.mem P = bp'.blkTag P ∧
      (P < bp'.bFull → L.rdBlkMeta1 t.mem P = bp'.blkMeta1 P) ∧
      L.rdBlkMeta2 t.mem P = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, L.rdUnresStack t.mem i = bp'.unresStack i) ∧
    (∀ i < bp'.freeTbTop, L.rdFreeTbStack t.mem i = bp'.freeTbStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      L.rdTbPhysBlk t.mem (bp'.blkMeta2 P) = bp'.tbPhysBlk (bp'.blkMeta2 P)) := by
  have hd := hval.disj_pairs
  have hbk_d : Disjoint (L.tailRingReg ∪ L.tailOwnerReg ∪ L.hdrReg ∪ L.bktMetaReg) L.blkReg :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨hd.2.2.2.1.1, hd.2.2.2.2.symm⟩, hd.1.2.2.2.1⟩, hd.2.1.2.2.1⟩
  have hbk_e : ∀ ix < 4 * L.maxBlks, readPacked L.blkBase L.ptrBits L.w t.mem ix =
      readPacked L.blkBase L.ptrBits L.w s₀.mem ix := fun ix hi =>
    rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.1 hbk_d hi hm
  have hBf_lt := hv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  refine ⟨fun P hP => ?_, fun i hi => ?_, fun i hi => ?_, fun P hP ht => ?_⟩
  · rw [htn.bFull] at hP
    rw [htn.blkTag, htn.blkMeta1, htn.blkMeta2, htn.bFull]
    exact ⟨(hbk_e _ (by omega)).trans (hrep.blkTag P hP),
      fun hlt => (hbk_e _ (by omega)).trans (hrep.blkMeta1 P hlt),
      (hbk_e _ (by omega)).trans (hrep.blkMeta2 P hP)⟩
  · rw [htn.unresLen] at hi
    have hi_lt : i < L.maxBlks := hi.trans_le (hv.unresLen_le_bFull.trans hBf_lt.le)
    exact htn.unresStack ▸ (hbk_e _ (by omega)).trans (hrep.unresStack i hi)
  · rw [htn.freeTbTop] at hi
    exact htn.freeTbStack ▸ (hftb i (hrep.M_eq ▸ hi.trans_le hv.freeTbTop_le_max)).1.trans
      (hrep.freeTbStack i hi)
  · rw [htn.bFull] at hP
    rw [htn.blkTag] at ht
    have htb_lt := (hv.tbAlloc.tb_fwd P hP ht).1.trans_le hv.tbAlloc.tbHighWater_le_max
    rw [htn.blkMeta2, htn.tbPhysBlk]
    exact (hftb (bp.blkMeta2 P) (hrep.M_eq ▸ htb_lt)).2.trans (hrep.tbPhysBlk P hP ht)

private structure Write3Post (L : BlockPoolLayout) (s₀ t : Memory.State)
    (b rk_new t_new n_new r_new : ℕ) : Prop where
  h0 : t.mem (L.hdrBase + 0) = n_new
  hj_ne : ∀ j < 8, j ≠ 0 → t.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j)
  hbm_r : L.rdBktMeta t.mem (L.bktStride * b + 1) = r_new
  hbm_ne : ∀ idx < L.bktStride * L.M, idx ≠ L.bktStride * b + 1 →
    L.rdBktMeta t.mem idx = L.rdBktMeta s₀.mem idx
  htr_new : L.rdTailRing t.mem b rk_new = t_new
  htr_ne : ∀ b' < L.M, ∀ rk' < 6 * L.K, (b' ≠ b ∨ rk' ≠ rk_new) →
    L.rdTailRing t.mem b' rk' = L.rdTailRing s₀.mem b' rk'
  hftb : ∀ i < 8 * L.M, L.rdFreeTbStack t.mem i = L.rdFreeTbStack s₀.mem i ∧
    L.rdTbPhysBlk t.mem i = L.rdTbPhysBlk s₀.mem i
  htob : L.rdTailOwnerBkt t.mem t_new = b
  htor : L.rdTailOwnerRing t.mem t_new = rk_new
  hto_ne : ∀ t' < 8 * L.M * L.K, t' ≠ t_new →
    L.rdTailOwnerBkt t.mem t' = L.rdTailOwnerBkt s₀.mem t' ∧
    L.rdTailOwnerRing t.mem t' = L.rdTailOwnerRing s₀.mem t'

private theorem rawPostAppend_rep_then {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced) (hb : b < L.M)
    (hcap : bp.bktCount b < L.maxSlabs * L.K)
    (hmid : bp.rem + 1 < L.K) (hn_max : bp.nSide + 1 < L.maxBlks * L.K)
    (hn_fit : Fits w (bp.nSide + 1))
    (hm : Memory.Modifies (L.tailRingReg ∪ L.tailOwnerReg ∪ L.hdrReg ∪ L.bktMetaReg) s₀ t)
    (hw3 : Write3Post L s₀ t b ((bp.head b + bp.r b) % (6 * L.K))
      (bp.blkMeta2 bp.bFull * bp.K + bp.rem) (bp.nSide + 1) (bp.r b + 1)) :
    BlockPoolRep L (bp.rawPostAppend b) t.mem := by
  have hv := hbal.core
  have hstep := hbal.rawPostAppend_spec (hrep.M_eq ▸ hb) (hrep.maxSlabs_eq ▸ hrep.K_eq ▸ hcap)
  have hc := rawPostAppend_common_loc bp b
  have htn := rawPostAppend_then_loc hv b (hrep.K_eq ▸ hmid)
  have hbt := rawPostAppend_mid_bkt_to hval hfr hrep hv hstep.1.core hb hm hw3.hbm_r hw3.hbm_ne
    (hw3.htr_new.trans (by rw [hrep.K_eq])) hw3.htr_ne (hrep.K_eq ▸ hw3.htob)
    (by simpa only [hrep.K_eq] using hw3.htor)
    fun t' ht' hne => hw3.hto_ne t' ht' (hrep.K_eq ▸ hne)
  have hblk := rawPostAppend_rep_then_blk hval hfr hrep hv htn hm hw3.hftb
  exact
    { M_eq := hc.M.trans hrep.M_eq, K_eq := hc.K.trans hrep.K_eq
      maxSlabs_eq := hc.maxSlabs.trans hrep.maxSlabs_eq
      nSide_lt := hc.nSide ▸ hn_max, nSide_fits := hval.hwEq ▸ hc.nSide ▸ hn_fit
      hdr_nSide := hw3.h0.trans hc.nSide.symm
      hdr_unresLen := (hw3.hj_ne 1 (by omega) (by omega)).trans (htn.unresLen ▸ hrep.hdr_unresLen)
      hdr_tbHighWater := (hw3.hj_ne 2 (by omega) (by omega)).trans
        (htn.tbHighWater ▸ hrep.hdr_tbHighWater)
      hdr_freeTbTop := (hw3.hj_ne 3 (by omega) (by omega)).trans
        (htn.freeTbTop ▸ hrep.hdr_freeTbTop)
      hdr_topSwapAct := (hw3.hj_ne 4 (by omega) (by omega)).trans
        (hc.topSwapAct ▸ hrep.hdr_topSwapAct)
      hdr_topSwapSrc := (hw3.hj_ne 5 (by omega) (by omega)).trans
        (hc.topSwapSrc ▸ hrep.hdr_topSwapSrc)
      hdr_topSwapDst := (hw3.hj_ne 6 (by omega) (by omega)).trans
        (hc.topSwapDst ▸ hrep.hdr_topSwapDst)
      hdr_topSwapCur := (hw3.hj_ne 7 (by omega) (by omega)).trans
        (hc.topSwapCur ▸ hrep.hdr_topSwapCur)
      bkt_q := fun b' hb' => (hbt.1 b' hb').1, bkt_r := fun b' hb' => (hbt.1 b' hb').2.1
      bkt_head := fun b' hb' => (hbt.1 b' hb').2.2.1
      bkt_actCode := fun b' hb' => (hbt.1 b' hb').2.2.2.1
      bkt_actBlk := fun b' hb' => (hbt.1 b' hb').2.2.2.2.1
      bkt_slabOf := fun b' hb' => (hbt.1 b' hb').2.2.2.2.2.1
      bkt_tailRing := fun b' hb' => (hbt.1 b' hb').2.2.2.2.2.2
      blkTag := fun P hP => (hblk.1 P hP).1, blkMeta1 := fun P hP => (hblk.1 P hP.le).2.1 hP
      blkMeta2 := fun P hP => (hblk.1 P hP).2.2, unresStack := hblk.2.1
      freeTbStack := hblk.2.2.1, tbPhysBlk := hblk.2.2.2
      tailOwnerBkt := fun t' ht' => (hbt.2 t' ht').1
      tailOwnerRing := fun t' ht' => (hbt.2 t' ht').2 }

private theorem allocTbFor_hdr_tb_aux {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₂ : Memory.State} (hv : bp.CoreValid) (hM : bp.M = L.M)
    (h2_2 : s₂.mem (L.hdrBase + 2) = bp.tbHighWater)
    (h3_2 : s₂.mem (L.hdrBase + 3) = bp.freeTbTop)
    (hftb2 : ∀ i < bp.freeTbTop, L.rdFreeTbStack s₂.mem i = bp.freeTbStack i) :
    ((if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) <
      8 * L.M) ∧
    ((if 0 < s₂.mem (L.hdrBase + 3) then
      L.rdFreeTbStack s₂.mem (s₂.mem (L.hdrBase + 3) - 1) else s₂.mem (L.hdrBase + 2)) =
      if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) ∧
    ((bp.allocTbFor (bp.bFull + 1)).tbHighWater =
      (if 0 < bp.freeTbTop then bp.tbHighWater else bp.tbHighWater + 1) ∧
      (bp.allocTbFor (bp.bFull + 1)).freeTbTop =
      (if 0 < bp.freeTbTop then bp.freeTbTop - 1 else bp.freeTbTop)) := by
  have h1 : (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) <
      8 * L.M := by
    by_cases hp : 0 < bp.freeTbTop
    · rw [ite_eq_left hp]
      exact hM ▸ hv.freeTbStack_top_lt hp
    · rw [ite_eq_right hp]
      exact hM ▸ hv.tbHighWater_lt_of_freeTbTop_zero (by omega)
  have h2 : (if 0 < s₂.mem (L.hdrBase + 3) then
      L.rdFreeTbStack s₂.mem (s₂.mem (L.hdrBase + 3) - 1) else s₂.mem (L.hdrBase + 2)) =
      if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater := by
    rw [h3_2, h2_2]
    by_cases hp : 0 < bp.freeTbTop
    · rw [ite_eq_left hp, ite_eq_left hp, hftb2 _ (by omega)]
    · rw [ite_eq_right hp, ite_eq_right hp]
  have h3 : (bp.allocTbFor (bp.bFull + 1)).tbHighWater =
      (if 0 < bp.freeTbTop then bp.tbHighWater else bp.tbHighWater + 1) ∧
      (bp.allocTbFor (bp.bFull + 1)).freeTbTop =
      (if 0 < bp.freeTbTop then bp.freeTbTop - 1 else bp.freeTbTop) := by
    unfold BlockPoolState.allocTbFor
    by_cases hp : 0 < bp.freeTbTop
    · simp only [ite_eq_left hp, and_self]
    · simp only [ite_eq_right hp, and_self]
  exact ⟨h1, h2, h3⟩

private structure RollPost (L : BlockPoolLayout) (bp : BlockPoolState) (s₁ s₂ t : Memory.State) :
    Prop where
  h0 : t.mem (L.hdrBase + 0) = s₁.mem (L.hdrBase + 0)
  h1 : t.mem (L.hdrBase + 1) = bp.unresLen + 1
  h2 : t.mem (L.hdrBase + 2) = (bp.allocTbFor (bp.bFull + 1)).tbHighWater
  h3 : t.mem (L.hdrBase + 3) = (bp.allocTbFor (bp.bFull + 1)).freeTbTop
  hoth : ∀ j < 8, 4 ≤ j → t.mem (L.hdrBase + j) = s₁.mem (L.hdrBase + j)
  htg_top : L.rdBlkTag t.mem (bp.bFull + 1) = 0
  hbk_le : ∀ Q ≤ bp.bFull, L.rdBlkTag t.mem Q = L.rdBlkTag s₂.mem Q ∧
    L.rdBlkMeta1 t.mem Q = L.rdBlkMeta1 s₂.mem Q
  hm2_top : L.rdBlkMeta2 t.mem (bp.bFull + 1) =
    if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater
  hm2_le : ∀ Q ≤ bp.bFull, L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 s₂.mem Q
  hu_le : ∀ i < bp.unresLen + 1, L.rdUnresStack t.mem i = L.rdUnresStack s₂.mem i
  htp_new : L.rdTbPhysBlk t.mem
    (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) =
    bp.bFull + 1
  htp_ne : ∀ tb' < 8 * L.M,
    tb' ≠ (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) →
    L.rdTbPhysBlk t.mem tb' = L.rdTbPhysBlk s₁.mem tb'
  hftb : ∀ i < 8 * L.M, L.rdFreeTbStack t.mem i = L.rdFreeTbStack s₁.mem i
  htr : ∀ b' < L.M, ∀ rk < 6 * L.K, L.rdTailRing t.mem b' rk = L.rdTailRing s₁.mem b' rk

private theorem rawPostAppend_roll_wr4_tail {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₁ s₂ s₃ t : Memory.State} (hval : L.Valid w) (hfr1 : L.inFrontier s₁.frontier)
    (hfr3 : L.inFrontier s₃.frontier) (hm2 : Memory.Modifies (L.hdrReg ∪ L.blkReg) s₁ s₂)
    (hm4 : Memory.Modifies L.blkReg s₃ t)
    (htb_lt : (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) <
      8 * L.M)
    (htb3 : L.rdTbPhysBlk s₃.mem
      (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) =
      bp.bFull + 1)
    (htb3_ne : ∀ tb' < 8 * L.M,
      tb' ≠ (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) →
      L.rdTbPhysBlk s₃.mem tb' = L.rdTbPhysBlk s₂.mem tb')
    (hftb3 : ∀ i < 8 * L.M, L.rdFreeTbStack s₃.mem i = L.rdFreeTbStack s₂.mem i)
    (htr3 : ∀ b' < L.M, ∀ rk < 6 * L.K, L.rdTailRing s₃.mem b' rk = L.rdTailRing s₂.mem b' rk) :
    L.rdTbPhysBlk t.mem
      (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) =
      bp.bFull + 1 ∧
    (∀ tb' < 8 * L.M,
      tb' ≠ (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) →
      L.rdTbPhysBlk t.mem tb' = L.rdTbPhysBlk s₁.mem tb') ∧
    (∀ i < 8 * L.M, L.rdFreeTbStack t.mem i = L.rdFreeTbStack s₁.mem i) ∧
    (∀ b' < L.M, ∀ rk < 6 * L.K, L.rdTailRing t.mem b' rk = L.rdTailRing s₁.mem b' rk) := by
  have hd := hval.disj_pairs
  have htr_tr := fun {ix} (hix : ix < L.tailRingCap) => rdPacked_eq_of_modifies_disj hval hfr3
    L.reg_sub_fp.2.2.2.1 hd.2.2.2.1.1.symm hix hm4
  have htr_s2 := fun {ix} (hix : ix < L.tailRingCap) => rdPacked_eq_of_modifies_disj hval hfr1
    L.reg_sub_fp.2.2.2.1 (Set.disjoint_union_left.mpr ⟨hd.1.2.2.1,
      hd.2.2.2.1.1.symm⟩) hix hm2
  refine ⟨(htr_tr (BlockPoolLayout.tb_idx_lt htb_lt).2).trans htb3,
    fun tb' htb' hne => (htr_tr (BlockPoolLayout.tb_idx_lt htb').2).trans
      ((htb3_ne tb' htb' hne).trans (htr_s2 (BlockPoolLayout.tb_idx_lt htb').2)),
    fun i hi => (htr_tr (BlockPoolLayout.tb_idx_lt hi).1).trans
      ((hftb3 i hi).trans (htr_s2 (BlockPoolLayout.tb_idx_lt hi).1)),
    fun b' hb' rk hrk => (htr_tr (BlockPoolLayout.tailRing_idx_lt hb' hrk)).trans
      ((htr3 b' hb' rk hrk).trans (htr_s2 (BlockPoolLayout.tailRing_idx_lt hb' hrk)))⟩

private theorem rawPostAppend_roll_wr4_ft {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₁ s₂ s₃ : Memory.State} (hval : L.Valid w) (hw3 : Memory.WellFormed w s₃)
    (hfr1 : L.inFrontier s₁.frontier) (f2 : s₂.frontier = s₁.frontier)
    (f3 : s₃.frontier = s₂.frontier) (hm2 : Memory.Modifies (L.hdrReg ∪ L.blkReg) s₁ s₂)
    (hbfull1 : bp.bFull + 1 < L.maxBlks) (hu_lt : bp.unresLen < L.maxBlks)
    (hu2 : s₂.mem (L.hdrBase + 1) = bp.unresLen + 1)
    (h0_2 : s₂.mem (L.hdrBase + 0) = s₁.mem (L.hdrBase + 0))
    (hoth2 : ∀ j < 8, 4 ≤ j → s₂.mem (L.hdrBase + j) = s₁.mem (L.hdrBase + j))
    (hthw3 : s₃.mem (L.hdrBase + 2) = (bp.allocTbFor (bp.bFull + 1)).tbHighWater)
    (hft3 : s₃.mem (L.hdrBase + 3) = (bp.allocTbFor (bp.bFull + 1)).freeTbTop)
    (h3_ne : ∀ j < 8, j ≠ 2 → j ≠ 3 → s₃.mem (L.hdrBase + j) = s₂.mem (L.hdrBase + j))
    (hm2_3 : L.rdBlkMeta2 s₃.mem (bp.bFull + 1) =
      if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater)
    (hm2_3_ne : ∀ Q < L.maxBlks, Q ≠ bp.bFull + 1 → L.rdBlkMeta2 s₃.mem Q = L.rdBlkMeta2 s₂.mem Q)
    (hbk3 : ∀ Q < L.maxBlks, L.rdBlkTag s₃.mem Q = L.rdBlkTag s₂.mem Q ∧
      L.rdBlkMeta1 s₃.mem Q = L.rdBlkMeta1 s₂.mem Q ∧
      L.rdUnresStack s₃.mem Q = L.rdUnresStack s₂.mem Q)
    (htb_lt : (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) <
      8 * L.M)
    (htb3 : L.rdTbPhysBlk s₃.mem
      (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) =
      bp.bFull + 1)
    (htb3_ne : ∀ tb' < 8 * L.M,
      tb' ≠ (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) →
      L.rdTbPhysBlk s₃.mem tb' = L.rdTbPhysBlk s₂.mem tb')
    (hftb3 : ∀ i < 8 * L.M, L.rdFreeTbStack s₃.mem i = L.rdFreeTbStack s₂.mem i)
    (htr3 : ∀ b' < L.M, ∀ rk < 6 * L.K, L.rdTailRing s₃.mem b' rk = L.rdTailRing s₂.mem b' rk) :
    Memory.FramedTriple w s₃ (wrBlkArrProg (L, (4 * (bp.bFull + 1), 0))) 4
      (L.hdrReg ∪ L.blkReg ∪ L.tailRingReg) fun r t =>
      r = () ∧ t.frontier = s₁.frontier ∧ Memory.WellFormed w t ∧ RollPost L bp s₁ s₂ t := by
  have hd_hb := hval.disj_pairs.1.2.2.2.1
  have hfr3 : L.inFrontier s₃.frontier := f3 ▸ f2 ▸ hfr1
  have w4 := ft_wrBlk hval hw3 hfr3
    (by omega : 4 * (bp.bFull + 1) < 4 * L.maxBlks) (Nat.two_pow_pos _)
  refine w4.weaken (Set.subset_union_right.trans Set.subset_union_left)
    fun _ t ⟨_, ft, hwt, htg4, htg4_ne⟩ hm4 => ?_
  have hhd_tr := fun {j} (hj : j < 8) => hdr_eq_of_modifies_disj hfr3 hj hd_hb.symm hm4
  have htl := rawPostAppend_roll_wr4_tail hval hfr1 hfr3 hm2 hm4 htb_lt htb3 htb3_ne hftb3 htr3
  refine ⟨rfl, ft.trans (f3.trans f2), hwt, ?_⟩
  exact
    { h0 := (hhd_tr (by omega)).trans ((h3_ne 0 (by omega) (by omega) (by omega)).trans h0_2)
      h1 := (hhd_tr (by omega)).trans ((h3_ne 1 (by omega) (by omega) (by omega)).trans hu2)
      h2 := (hhd_tr (by omega)).trans hthw3
      h3 := (hhd_tr (by omega)).trans hft3
      hoth := fun j hj hj4 => (hhd_tr hj).trans ((h3_ne j hj (by omega) (by omega)).trans
        (hoth2 j hj hj4))
      htg_top := htg4
      hbk_le := fun Q hQ => ⟨(htg4_ne _ (by omega)).trans (hbk3 Q (by omega)).1,
        (htg4_ne _ (by omega)).trans (hbk3 Q (by omega)).2.1⟩
      hm2_top := (htg4_ne _ (by omega)).trans hm2_3
      hm2_le := fun Q hQ => (htg4_ne _ (by omega)).trans (hm2_3_ne Q (by omega) (by omega))
      hu_le := fun i hi => (htg4_ne _ (by omega)).trans (hbk3 i (by omega)).2.2
      htp_new := htl.1, htp_ne := htl.2.1, hftb := htl.2.2.1, htr := htl.2.2.2 }

private theorem rawPostAppend_roll_tail_ft {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₁ s₂ : Memory.State} (hval : L.Valid w) (hw2 : Memory.WellFormed w s₂)
    (hfr1 : L.inFrontier s₁.frontier) (f2 : s₂.frontier = s₁.frontier)
    (hm2 : Memory.Modifies (L.hdrReg ∪ L.blkReg) s₁ s₂) (hv : bp.CoreValid) (hM : bp.M = L.M)
    (hbfull1 : bp.bFull + 1 < L.maxBlks) (hu2 : s₂.mem (L.hdrBase + 1) = bp.unresLen + 1)
    (h0_2 : s₂.mem (L.hdrBase + 0) = s₁.mem (L.hdrBase + 0))
    (h2_2 : s₂.mem (L.hdrBase + 2) = bp.tbHighWater)
    (h3_2 : s₂.mem (L.hdrBase + 3) = bp.freeTbTop)
    (hoth2 : ∀ j < 8, 4 ≤ j → s₂.mem (L.hdrBase + j) = s₁.mem (L.hdrBase + j))
    (hftb : ∀ i < bp.freeTbTop, L.rdFreeTbStack s₁.mem i = bp.freeTbStack i) :
    Memory.FramedTriple w s₂
      (do allocTbForProg (L, bp.bFull + 1)
          wrBlkArrProg (L, (4 * (bp.bFull + 1), 0)))
      16 (L.hdrReg ∪ L.blkReg ∪ L.tailRingReg) fun r t =>
      r = () ∧ t.frontier = s₁.frontier ∧ Memory.WellFormed w t ∧ RollPost L bp s₁ s₂ t := by
  have hd := hval.disj_pairs
  have hfr2 : L.inFrontier s₂.frontier := f2 ▸ hfr1
  have hftb2 : ∀ i < 8 * L.M, L.rdFreeTbStack s₂.mem i = L.rdFreeTbStack s₁.mem i := fun i hi =>
    rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.1
      (Set.disjoint_union_left.mpr ⟨hd.1.2.2.1, hd.2.2.2.1.1.symm⟩)
      (BlockPoolLayout.tb_idx_lt hi).1 hm2
  have hftb_eq : ∀ i < bp.freeTbTop, L.rdFreeTbStack s₂.mem i = bp.freeTbStack i := fun i hi =>
    (hftb2 i (hM ▸ hi.trans_le hv.freeTbTop_le_max)).trans (hftb i hi)
  have ⟨htb_lt, htbd, hal⟩ := allocTbFor_hdr_tb_aux hv hM h2_2 h3_2 hftb_eq
  have hpop : 0 < s₂.mem (L.hdrBase + 3) →
      L.rdFreeTbStack s₂.mem (s₂.mem (L.hdrBase + 3) - 1) < 8 * L.M := fun hp => by
    rw [h3_2] at hp ⊢
    rw [hftb_eq _ (by omega)]
    exact hM ▸ hv.freeTbStack_top_lt hp
  have hnew : s₂.mem (L.hdrBase + 3) = 0 → s₂.mem (L.hdrBase + 2) < 8 * L.M := fun hz =>
    h2_2 ▸ hM ▸ hv.tbHighWater_lt_of_freeTbTop_zero (h3_2 ▸ hz)
  have c2 := allocTbForProg_framedTriple hval hw2 hfr2 hbfull1
    (h3_2 ▸ hM ▸ hv.freeTbTop_le_max) hpop hnew
  refine (show Memory.FramedTriple w s₂ _ (12 + 4) (L.hdrReg ∪ L.blkReg ∪ L.tailRingReg) _ from
    ?_).mono (by omega) fun _ _ h => h
  refine Memory.FramedTriple.call c2 Set.Subset.rfl fun _ s₃
    ⟨_, f3, hw3, hthw3, hft3, h3_ne, hm2_3, hm2_3_ne, hbk3, htb3, htb3_ne, hftb3, htr3⟩ _ =>
    rawPostAppend_roll_wr4_ft hval hw3 hfr1 f2 f3 hm2 hbfull1
      (hv.unresLen_le_bFull.trans_lt (by omega)) hu2 h0_2 hoth2
      (hthw3.trans (by rw [h2_2, h3_2, hal.1])) (hft3.trans (by rw [h3_2, hal.2])) h3_ne
      (hm2_3.trans htbd) hm2_3_ne hbk3 htb_lt (htbd ▸ htb3) (fun tb' htb' hne =>
        htb3_ne tb' htb' (htbd.symm ▸ hne)) hftb3 htr3

private structure RollFinalPost (L : BlockPoolLayout) (bp : BlockPoolState)
    (s₁ t : Memory.State) : Prop where
  h0 : t.mem (L.hdrBase + 0) = s₁.mem (L.hdrBase + 0)
  h1 : t.mem (L.hdrBase + 1) = bp.unresLen + 1
  h2 : t.mem (L.hdrBase + 2) = (bp.allocTbFor (bp.bFull + 1)).tbHighWater
  h3 : t.mem (L.hdrBase + 3) = (bp.allocTbFor (bp.bFull + 1)).freeTbTop
  hoth : ∀ j < 8, 4 ≤ j → t.mem (L.hdrBase + j) = s₁.mem (L.hdrBase + j)
  htg_top : L.rdBlkTag t.mem (bp.bFull + 1) = 0
  htg_bf : L.rdBlkTag t.mem bp.bFull = 0
  htg_old : ∀ Q < bp.bFull, L.rdBlkTag t.mem Q = L.rdBlkTag s₁.mem Q
  hm1_bf : L.rdBlkMeta1 t.mem bp.bFull = bp.unresLen
  hm1_old : ∀ Q < bp.bFull, L.rdBlkMeta1 t.mem Q = L.rdBlkMeta1 s₁.mem Q
  hm2_top : L.rdBlkMeta2 t.mem (bp.bFull + 1) =
    if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater
  hm2_old : ∀ Q ≤ bp.bFull, L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 s₁.mem Q
  hu_new : L.rdUnresStack t.mem bp.unresLen = bp.bFull
  hu_old : ∀ i < bp.unresLen, L.rdUnresStack t.mem i = L.rdUnresStack s₁.mem i
  htp_new : L.rdTbPhysBlk t.mem
    (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) =
    bp.bFull + 1
  htp_ne : ∀ tb' < 8 * L.M,
    tb' ≠ (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) →
    L.rdTbPhysBlk t.mem tb' = L.rdTbPhysBlk s₁.mem tb'
  hftb : ∀ i < 8 * L.M, L.rdFreeTbStack t.mem i = L.rdFreeTbStack s₁.mem i
  htr : ∀ b' < L.M, ∀ rk < 6 * L.K, L.rdTailRing t.mem b' rk = L.rdTailRing s₁.mem b' rk

private theorem rawPostAppend_roll_ft {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₁ : Memory.State} (hval : L.Valid w) (hw1 : Memory.WellFormed w s₁)
    (hfr1 : L.inFrontier s₁.frontier) (hv : bp.CoreValid) (hM : bp.M = L.M)
    (hbfull1 : bp.bFull + 1 < L.maxBlks) (hu1 : s₁.mem (L.hdrBase + 1) = bp.unresLen)
    (h2 : s₁.mem (L.hdrBase + 2) = bp.tbHighWater) (h3 : s₁.mem (L.hdrBase + 3) = bp.freeTbTop)
    (hftb : ∀ i < bp.freeTbTop, L.rdFreeTbStack s₁.mem i = bp.freeTbStack i) :
    Memory.FramedTriple w s₁
      (do unresPushProg (L, bp.bFull)
          allocTbForProg (L, bp.bFull + 1)
          wrBlkArrProg (L, (4 * (bp.bFull + 1), 0)))
      30 (L.hdrReg ∪ L.blkReg ∪ L.tailRingReg) fun r t =>
      r = () ∧ t.frontier = s₁.frontier ∧ Memory.WellFormed w t ∧ RollFinalPost L bp s₁ t := by
  have hu_lt : bp.unresLen < L.maxBlks := hv.unresLen_le_bFull.trans_lt (by omega)
  have c1 := unresPushProg_framedTriple hval hw1 hfr1 (P := bp.bFull) (by omega) (hu1 ▸ hu_lt)
  refine (show Memory.FramedTriple w s₁ _ (14 + 16)
    (L.hdrReg ∪ L.blkReg ∪ L.tailRingReg) _ from ?_).mono (by omega) fun _ _ h => h
  refine Memory.FramedTriple.call c1 Set.subset_union_left
    fun _ s₂ ⟨_, f2, hw2, hu2, h2_ne, hbt2, hbt2_ne, hm1_2, hm1_2_ne, hm2_2, hus2, hus2_ne⟩ hm2 =>
    ?_
  refine (rawPostAppend_roll_tail_ft hval hw2 hfr1 f2 hm2 hv hM hbfull1 (hu1 ▸ hu2)
    (h2_ne 0 (by omega) (by omega)) ((h2_ne 2 (by omega) (by omega)).trans h2)
    ((h2_ne 3 (by omega) (by omega)).trans h3) (fun j hj hj4 => h2_ne j hj (by omega))
    hftb).mono le_rfl fun _ t ⟨_, ft, hwt, rp⟩ =>
    ⟨rfl, ft, hwt,
      { h0 := rp.h0, h1 := rp.h1, h2 := rp.h2, h3 := rp.h3, hoth := rp.hoth
        htg_top := rp.htg_top, htg_bf := (rp.hbk_le bp.bFull le_rfl).1.trans hbt2
        htg_old := fun Q hQ => (rp.hbk_le Q hQ.le).1.trans (hbt2_ne Q (by omega) (by omega))
        hm1_bf := (rp.hbk_le bp.bFull le_rfl).2.trans (hm1_2.trans hu1)
        hm1_old := fun Q hQ => (rp.hbk_le Q hQ.le).2.trans (hm1_2_ne Q (by omega) (by omega))
        hm2_top := rp.hm2_top, hm2_old := fun Q hQ => (rp.hm2_le Q hQ).trans (hm2_2 Q (by omega))
        hu_new := (rp.hu_le bp.unresLen (by omega)).trans (hu1 ▸ hus2)
        hu_old := fun i hi => (rp.hu_le i (by omega)).trans (hus2_ne i (by omega) (by omega))
        htp_new := rp.htp_new, htp_ne := rp.htp_ne, hftb := rp.hftb, htr := rp.htr }⟩

private theorem rawPostAppend_rep_else_blk_arr {b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ s₁ t : Memory.State}
    (hrep : BlockPoolRep L bp s₀.mem) (hv : bp.CoreValid)
    (hel : RawPostAppendElse bp (bp.rawPostAppend b))
    (hbk_e1 : ∀ ix < 4 * L.maxBlks, readPacked L.blkBase L.ptrBits L.w s₁.mem ix =
      readPacked L.blkBase L.ptrBits L.w s₀.mem ix)
    (htg_top : L.rdBlkTag t.mem (bp.bFull + 1) = 0) (htg_bf : L.rdBlkTag t.mem bp.bFull = 0)
    (htg_old : ∀ Q < bp.bFull, L.rdBlkTag t.mem Q = L.rdBlkTag s₁.mem Q)
    (hm1_bf : L.rdBlkMeta1 t.mem bp.bFull = bp.unresLen)
    (hm1_old : ∀ Q < bp.bFull, L.rdBlkMeta1 t.mem Q = L.rdBlkMeta1 s₁.mem Q)
    (hm2_top : L.rdBlkMeta2 t.mem (bp.bFull + 1) =
      if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater)
    (hm2_old : ∀ Q ≤ bp.bFull, L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 s₁.mem Q)
    (hu_new : L.rdUnresStack t.mem bp.unresLen = bp.bFull)
    (hu_old : ∀ i < bp.unresLen, L.rdUnresStack t.mem i = L.rdUnresStack s₁.mem i) :
    let bp' := bp.rawPostAppend b
    (∀ P ≤ bp'.bFull, L.rdBlkTag t.mem P = bp'.blkTag P ∧
      (P < bp'.bFull → L.rdBlkMeta1 t.mem P = bp'.blkMeta1 P) ∧
      L.rdBlkMeta2 t.mem P = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, L.rdUnresStack t.mem i = bp'.unresStack i) := by
  have hBf_lt := hv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have h_al := bp.allocTbFor_unchanged (bp.bFull + 1)
  have h_top := bp.allocTbFor_meta2_top (bp.bFull + 1)
  unfold BlockPoolLayout.rdBlkTag BlockPoolLayout.rdBlkMeta1 BlockPoolLayout.rdBlkMeta2
    BlockPoolLayout.rdUnresStack at *
  refine ⟨fun P hP => ?_, fun i hi => ?_⟩
  · rw [hel.bFull] at hP
    rw [hel.blkTag, hel.blkMeta1, hel.blkMeta2, hel.bFull]
    rcases eq_or_ne P (bp.bFull + 1) with rfl | hne1
    · rw [Function.update_self, htg_top, hm2_top, h_top.1]
      exact ⟨rfl, fun h => absurd rfl (ne_of_lt h), rfl⟩
    · have hPle : P ≤ bp.bFull := by omega
      rw [Function.update_of_ne hne1, h_al.blkMeta2_ne P hne1]
      rcases eq_or_ne P bp.bFull with rfl | hne0
      · rw [Function.update_self, htg_bf, hm1_bf, hm2_old _ le_rfl, hv.blkTag_top]
        exact ⟨rfl, fun _ => rfl, (hbk_e1 _ (by omega)).trans (hrep.blkMeta2 bp.bFull le_rfl)⟩
      · rw [Function.update_of_ne hne0, htg_old P (by omega), hm1_old P (by omega),
          hm2_old P hPle, hbk_e1 _ (by omega), hbk_e1 _ (by omega), hbk_e1 _ (by omega)]
        exact ⟨hrep.blkTag P hPle, fun _ => hrep.blkMeta1 P (by omega), hrep.blkMeta2 P hPle⟩
  · rw [hel.unresLen] at hi
    rw [hel.unresStack]
    rcases eq_or_ne i bp.unresLen with rfl | hne
    · rw [Function.update_self, hu_new]
    · have hi_lt : i < L.maxBlks := (by omega : i < bp.unresLen).trans_le
        (hv.unresLen_le_bFull.trans hBf_lt.le)
      rw [Function.update_of_ne hne]
      exact (hu_old i (by omega)).trans ((hbk_e1 _ (by omega)).trans (hrep.unresStack i (by omega)))

private theorem rawPostAppend_rep_else_tb {b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ t : Memory.State} (hrep : BlockPoolRep L bp s₀.mem) (hv : bp.CoreValid)
    (hnfull : ¬ bp.rem + 1 < L.K)
    (hftb₁ : ∀ i < 8 * L.M, L.rdFreeTbStack s₁.mem i = L.rdFreeTbStack s₀.mem i ∧
      L.rdTbPhysBlk s₁.mem i = L.rdTbPhysBlk s₀.mem i)
    (htp_new : L.rdTbPhysBlk t.mem
      (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) =
      bp.bFull + 1)
    (htp_old : ∀ tb' < 8 * L.M, tb' ≠
      (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater) →
      L.rdTbPhysBlk t.mem tb' = L.rdTbPhysBlk s₁.mem tb')
    (hftb₂ : ∀ i < 8 * L.M, L.rdFreeTbStack t.mem i = L.rdFreeTbStack s₁.mem i) :
    let bp' := bp.rawPostAppend b
    (∀ i < bp'.freeTbTop, L.rdFreeTbStack t.mem i = bp'.freeTbStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      L.rdTbPhysBlk t.mem (bp'.blkMeta2 P) = bp'.tbPhysBlk (bp'.blkMeta2 P)) := by
  have hM := hrep.M_eq
  obtain ⟨hel, hf_tb⟩ := rawPostAppend_else_loc hv b (hrep.K_eq ▸ hnfull)
  have h_al := bp.allocTbFor_unchanged (bp.bFull + 1)
  have h_top := bp.allocTbFor_meta2_top (bp.bFull + 1)
  refine ⟨fun i hi => ?_, fun P hP ht => ?_⟩
  · rw [hel.freeTbTop] at hi
    have hi0 : i < bp.freeTbTop := hi.trans_le h_top.2.2.1
    rw [hel.freeTbStack, h_top.2.2.2]
    exact (hftb₂ i (hM ▸ hi0.trans_le hv.freeTbTop_le_max)).trans
      ((hftb₁ i (hM ▸ hi0.trans_le hv.freeTbTop_le_max)).1.trans (hrep.freeTbStack i hi0))
  · rw [hel.bFull] at hP
    rw [hel.blkTag] at ht
    rw [hel.blkMeta2, hel.tbPhysBlk]
    rcases eq_or_ne P (bp.bFull + 1) with rfl | hne
    · rw [h_top.1, h_top.2.1, htp_new]
    · have hPle : P ≤ bp.bFull := by omega
      rw [Function.update_of_ne hne] at ht
      rw [h_al.blkMeta2_ne P hne]
      have htb_lt := (hv.tbAlloc.tb_fwd P hPle ht).1.trans_le hv.tbAlloc.tbHighWater_le_max
      rw [htp_old _ (hM ▸ htb_lt) (hv.allocTbFor_tb_ne hPle ht).symm,
        (hftb₁ _ (hM ▸ htb_lt)).2, hrep.tbPhysBlk P hPle ht]
      exact (hv.tbAlloc.tb_fwd P hPle ht).2.trans (hel.tbPhysBlk ▸ hf_tb P hPle ht).symm

private theorem rawPostAppend_rep_else_blk {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hv : bp.CoreValid) (hnfull : ¬ bp.rem + 1 < L.K)
    (hm1 : Memory.Modifies (L.tailRingReg ∪ L.tailOwnerReg ∪ L.hdrReg ∪ L.bktMetaReg) s₀ s₁)
    (hftb₁ : ∀ i < 8 * L.M, L.rdFreeTbStack s₁.mem i = L.rdFreeTbStack s₀.mem i ∧
      L.rdTbPhysBlk s₁.mem i = L.rdTbPhysBlk s₀.mem i)
    (rfp : RollFinalPost L bp s₁ t) :
    let bp' := bp.rawPostAppend b
    (∀ P ≤ bp'.bFull, L.rdBlkTag t.mem P = bp'.blkTag P ∧
      (P < bp'.bFull → L.rdBlkMeta1 t.mem P = bp'.blkMeta1 P) ∧
      L.rdBlkMeta2 t.mem P = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, L.rdUnresStack t.mem i = bp'.unresStack i) ∧
    (∀ i < bp'.freeTbTop, L.rdFreeTbStack t.mem i = bp'.freeTbStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      L.rdTbPhysBlk t.mem (bp'.blkMeta2 P) = bp'.tbPhysBlk (bp'.blkMeta2 P)) := by
  have hd := hval.disj_pairs
  obtain ⟨hel, _⟩ := rawPostAppend_else_loc hv b (hrep.K_eq ▸ hnfull)
  have hbk_d1 : Disjoint (L.tailRingReg ∪ L.tailOwnerReg ∪ L.hdrReg ∪ L.bktMetaReg) L.blkReg :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨hd.2.2.2.1.1, hd.2.2.2.2.symm⟩, hd.1.2.2.2.1⟩, hd.2.1.2.2.1⟩
  have hbk_e1 := fun ix (hi : ix < 4 * L.maxBlks) =>
    rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.1 hbk_d1 hi hm1
  have hba := rawPostAppend_rep_else_blk_arr hrep hv hel hbk_e1 rfp.htg_top rfp.htg_bf
    rfp.htg_old rfp.hm1_bf rfp.hm1_old rfp.hm2_top rfp.hm2_old rfp.hu_new rfp.hu_old
  have htb := rawPostAppend_rep_else_tb (b := b) hrep hv hnfull hftb₁ rfp.htp_new rfp.htp_ne
    rfp.hftb
  exact ⟨hba.1, hba.2, htb.1, htb.2⟩

private theorem rawPostAppend_rep_else_bkt_eqs {w : ℕ} {L : BlockPoolLayout} {s₁ t : Memory.State}
    (hval : L.Valid w) (hfr1 : L.inFrontier s₁.frontier)
    (hm2 : Memory.Modifies (L.hdrReg ∪ L.blkReg ∪ L.tailRingReg) s₁ t) :
    (∀ idx < L.bktStride * L.M, L.rdBktMeta t.mem idx = L.rdBktMeta s₁.mem idx) ∧
    (∀ ix < L.M * L.maxSlabs,
      readPacked L.slabOfBase L.ptrBits L.w t.mem ix =
      readPacked L.slabOfBase L.ptrBits L.w s₁.mem ix) ∧
    (∀ t' < 8 * L.M * L.K,
      L.rdTailOwnerBkt t.mem t' = L.rdTailOwnerBkt s₁.mem t' ∧
      L.rdTailOwnerRing t.mem t' = L.rdTailOwnerRing s₁.mem t') := by
  have hd := hval.disj_pairs
  have h16 : 16 * L.M * L.K = 2 * (8 * L.M * L.K) := by ring
  refine ⟨fun idx hi => rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.1
      (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
        ⟨hd.1.1, hd.2.1.2.2.1.symm⟩, hd.2.1.2.1.symm⟩) hi hm2,
    fun ix hi => rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.1
      (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
        ⟨hd.1.2.1, hd.2.2.1.2.1.symm⟩, hd.2.2.1.1.symm⟩) hi hm2,
    fun t' ht' => ⟨rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.2.2
        (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
          ⟨hd.1.2.2.2.2, hd.2.2.2.2⟩, hd.2.2.2.1.2⟩) (by omega) hm2,
      rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.2.2
        (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
          ⟨hd.1.2.2.2.2, hd.2.2.2.2⟩, hd.2.2.2.1.2⟩) (by omega) hm2⟩⟩

private theorem rawPostAppend_rep_else_bkt_to {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ s₁ t : Memory.State} (hval : L.Valid w)
    (hfr1 : L.inFrontier s₁.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced)
    (hb : b < L.M)
    (hcap : bp.bktCount b < L.maxSlabs * L.K)
    (hm2 : Memory.Modifies (L.hdrReg ∪ L.blkReg ∪ L.tailRingReg) s₁ t)
    (htr₂ : ∀ b' < L.M, ∀ rk < 6 * L.K, L.rdTailRing t.mem b' rk = L.rdTailRing s₁.mem b' rk)
    (hbt1 : (∀ b' < L.M, let s := L.bktStride * b'
        L.rdBktMeta s₁.mem (s + 0) = (bp.rawPostAppend b).q b' ∧
        L.rdBktMeta s₁.mem (s + 1) = (bp.rawPostAppend b).r b' ∧
        L.rdBktMeta s₁.mem (s + 2) = (bp.rawPostAppend b).head b' ∧
        L.rdBktMeta s₁.mem (s + 3) = (bp.rawPostAppend b).actCode b' ∧
        ((bp.rawPostAppend b).actCode b' ≠ 0 →
          L.rdBktMeta s₁.mem (s + 4) = (bp.rawPostAppend b).actBlk b') ∧
        (∀ vp < (bp.rawPostAppend b).q b',
          L.rdSlabOf s₁.mem b' vp = (bp.rawPostAppend b).slabOf b' vp) ∧
        (∀ k, (bp.rawPostAppend b).actCur b' ≤ k → k < (bp.rawPostAppend b).r b' →
          L.rdTailRing s₁.mem b' (((bp.rawPostAppend b).head b' + k) % (6 * L.K)) =
          (bp.rawPostAppend b).tailRing b' (((bp.rawPostAppend b).head b' + k) % (6 * L.K)))) ∧
      (∀ t', (bp.rawPostAppend b).LiveTail t' →
        L.rdTailOwnerBkt s₁.mem t' = (bp.rawPostAppend b).tailOwnerBkt t' ∧
        L.rdTailOwnerRing s₁.mem t' = (bp.rawPostAppend b).tailOwnerRing t')) :
    (∀ b' < L.M, let s := L.bktStride * b'
      L.rdBktMeta t.mem (s + 0) = (bp.rawPostAppend b).q b' ∧
      L.rdBktMeta t.mem (s + 1) = (bp.rawPostAppend b).r b' ∧
      L.rdBktMeta t.mem (s + 2) = (bp.rawPostAppend b).head b' ∧
      L.rdBktMeta t.mem (s + 3) = (bp.rawPostAppend b).actCode b' ∧
      ((bp.rawPostAppend b).actCode b' ≠ 0 →
        L.rdBktMeta t.mem (s + 4) = (bp.rawPostAppend b).actBlk b') ∧
      (∀ vp < (bp.rawPostAppend b).q b',
        L.rdSlabOf t.mem b' vp = (bp.rawPostAppend b).slabOf b' vp) ∧
      (∀ k, (bp.rawPostAppend b).actCur b' ≤ k → k < (bp.rawPostAppend b).r b' →
        L.rdTailRing t.mem b' (((bp.rawPostAppend b).head b' + k) % (6 * L.K)) =
        (bp.rawPostAppend b).tailRing b' (((bp.rawPostAppend b).head b' + k) % (6 * L.K)))) ∧
    (∀ t', (bp.rawPostAppend b).LiveTail t' →
      L.rdTailOwnerBkt t.mem t' = (bp.rawPostAppend b).tailOwnerBkt t' ∧
      L.rdTailOwnerRing t.mem t' = (bp.rawPostAppend b).tailOwnerRing t') := by
  have hstep := hbal.rawPostAppend_spec (hrep.M_eq ▸ hb) (hrep.maxSlabs_eq ▸ hrep.K_eq ▸ hcap)
  have hc := rawPostAppend_common_loc bp b
  obtain ⟨hbm_e, hsl_e, hto_e⟩ := rawPostAppend_rep_else_bkt_eqs hval hfr1 hm2
  refine ⟨fun b' hb' => ?_, fun t' ht' => ?_⟩
  · obtain ⟨hq, hr, hhd, hac, hab, hsl, htr⟩ := hbt1.1 b' hb'
    have hqm := (hstep.1.core.bkt_bounds b' (hc.M ▸ hrep.M_eq.symm ▸ hb')).1
    exact ⟨(hbm_e _ (BlockPoolLayout.bktMeta_idx_lt hval hb' (by omega))).trans hq,
      (hbm_e _ (BlockPoolLayout.bktMeta_idx_lt hval hb' (by omega))).trans hr,
      (hbm_e _ (BlockPoolLayout.bktMeta_idx_lt hval hb' (by omega))).trans hhd,
      (hbm_e _ (BlockPoolLayout.bktMeta_idx_lt hval hb' (by omega))).trans hac,
      fun hn => (hbm_e _ (BlockPoolLayout.bktMeta_idx_lt hval hb' (by omega))).trans (hab hn),
      fun vp hvp => (hsl_e _ (BlockPoolLayout.slabOf_idx_lt hb'
        (hrep.maxSlabs_eq ▸ hc.maxSlabs ▸ (hvp.trans_le hqm)))).trans (hsl vp hvp),
      fun k hk1 hk2 => (htr₂ b' hb' _ (Nat.mod_lt _ (Nat.mul_pos (by decide)
        hval.K_pos))).trans (htr k hk1 hk2)⟩
  · have ht'_lt := (hstep.1.core.liveTail_lt ht').trans_eq
      (by rw [hc.M, hrep.M_eq, hc.K, hrep.K_eq])
    exact ⟨(hto_e t' ht'_lt).1.trans (hbt1.2 t' ht').1,
      (hto_e t' ht'_lt).2.trans (hbt1.2 t' ht').2⟩

private theorem rawPostAppend_rep_else {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hfr1 : L.inFrontier s₁.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced)
    (hb : b < L.M) (hcap : bp.bktCount b < L.maxSlabs * L.K) (hnfull : ¬ bp.rem + 1 < L.K)
    (hn_max : bp.nSide + 1 < L.maxBlks * L.K) (hn_fit : Fits w (bp.nSide + 1))
    (hm1 : Memory.Modifies (L.tailRingReg ∪ L.tailOwnerReg ∪ L.hdrReg ∪ L.bktMetaReg) s₀ s₁)
    (hw3 : Write3Post L s₀ s₁ b ((bp.head b + bp.r b) % (6 * L.K))
      (bp.blkMeta2 bp.bFull * L.K + bp.rem) (bp.nSide + 1) (bp.r b + 1))
    (hm2 : Memory.Modifies (L.hdrReg ∪ L.blkReg ∪ L.tailRingReg) s₁ t)
    (rfp : RollFinalPost L bp s₁ t) : BlockPoolRep L (bp.rawPostAppend b) t.mem := by
  have hv := hbal.core
  have hstep := hbal.rawPostAppend_spec (hrep.M_eq ▸ hb) (hrep.maxSlabs_eq ▸ hrep.K_eq ▸ hcap)
  have hc := rawPostAppend_common_loc bp b
  have hel := (rawPostAppend_else_loc hv b (hrep.K_eq ▸ hnfull)).1
  have hbt1 := rawPostAppend_mid_bkt_to hval hfr hrep hv hstep.1.core hb hm1 hw3.hbm_r hw3.hbm_ne
    (hw3.htr_new.trans (by rw [hrep.K_eq])) hw3.htr_ne (hrep.K_eq ▸ hw3.htob)
    (by simpa only [hrep.K_eq] using hw3.htor)
    fun t' ht' hne => hw3.hto_ne t' ht' (hrep.K_eq ▸ hne)
  have hbt2 := rawPostAppend_rep_else_bkt_to hval hfr1 hrep hbal hb hcap hm2 rfp.htr hbt1
  have hblk := rawPostAppend_rep_else_blk (b := b) hval hfr hrep hv hnfull hm1 hw3.hftb rfp
  exact
    { M_eq := hc.M.trans hrep.M_eq, K_eq := hc.K.trans hrep.K_eq
      maxSlabs_eq := hc.maxSlabs.trans hrep.maxSlabs_eq
      nSide_lt := hc.nSide ▸ hn_max, nSide_fits := hval.hwEq ▸ hc.nSide ▸ hn_fit
      hdr_nSide := (rfp.h0.trans hw3.h0).trans hc.nSide.symm
      hdr_unresLen := rfp.h1.trans hel.unresLen.symm
      hdr_tbHighWater := rfp.h2.trans hel.tbHighWater.symm
      hdr_freeTbTop := rfp.h3.trans hel.freeTbTop.symm
      hdr_topSwapAct := (rfp.hoth 4 (by omega) (by omega)).trans
        ((hw3.hj_ne 4 (by omega) (by omega)).trans (hc.topSwapAct ▸ hrep.hdr_topSwapAct))
      hdr_topSwapSrc := (rfp.hoth 5 (by omega) (by omega)).trans
        ((hw3.hj_ne 5 (by omega) (by omega)).trans (hc.topSwapSrc ▸ hrep.hdr_topSwapSrc))
      hdr_topSwapDst := (rfp.hoth 6 (by omega) (by omega)).trans
        ((hw3.hj_ne 6 (by omega) (by omega)).trans (hc.topSwapDst ▸ hrep.hdr_topSwapDst))
      hdr_topSwapCur := (rfp.hoth 7 (by omega) (by omega)).trans
        ((hw3.hj_ne 7 (by omega) (by omega)).trans (hc.topSwapCur ▸ hrep.hdr_topSwapCur))
      bkt_q := fun b' hb' => (hbt2.1 b' hb').1, bkt_r := fun b' hb' => (hbt2.1 b' hb').2.1
      bkt_head := fun b' hb' => (hbt2.1 b' hb').2.2.1
      bkt_actCode := fun b' hb' => (hbt2.1 b' hb').2.2.2.1
      bkt_actBlk := fun b' hb' => (hbt2.1 b' hb').2.2.2.2.1
      bkt_slabOf := fun b' hb' => (hbt2.1 b' hb').2.2.2.2.2.1
      bkt_tailRing := fun b' hb' => (hbt2.1 b' hb').2.2.2.2.2.2
      blkTag := fun P hP => (hblk.1 P hP).1, blkMeta1 := fun P hP => (hblk.1 P hP.le).2.1 hP
      blkMeta2 := fun P hP => (hblk.1 P hP).2.2, unresStack := hblk.2.1
      freeTbStack := hblk.2.2.1, tbPhysBlk := hblk.2.2.2
      tailOwnerBkt := fun t' ht' => (hbt2.2 t' ht').1
      tailOwnerRing := fun t' ht' => (hbt2.2 t' ht').2 }

private def rawPostAppendReadProg : BlockPoolLayout × ℕ → Memory.Prog (ℕ × (ℕ × (ℕ × ℕ)))
  | (L, b) => do
    let nSide ← Memory.read (L.hdrBase + 0)
    let tbTop ← rdBlkArrProg (L, 4 * (nSide / L.K) + 2)
    let r_b ← rdBktMetaProg (L, L.bktStride * b + 1)
    let hd_b ← rdBktMetaProg (L, L.bktStride * b + 2)
    pure (nSide, (tbTop, (r_b, hd_b)))

private def rawPostAppendRollProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, bFull) => do
    unresPushProg (L, bFull)
    allocTbForProg (L, bFull + 1)
    wrBlkArrProg (L, (4 * (bFull + 1), 0))

/-- Compile `bp.rawPostAppend b` into Word-RAM metadata operations (`cost ≤ 60`). -/
def rawPostAppendMetaProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, b) => do
    let (nSide, (tbTop, (r_b, hd_b))) ← rawPostAppendReadProg (L, b)
    let bFull := nSide / L.K
    let rem := nSide % L.K
    let t_new := tbTop * L.K + rem
    let rk_new := (hd_b + r_b) % (6 * L.K)
    bindTailSlotProg (L, (b, (rk_new, t_new)))
    Memory.write (L.hdrBase + 0) (nSide + 1)
    wrBktMetaProg (L, (L.bktStride * b + 1, r_b + 1))
    if rem + 1 < L.K then
      pure ()
    else
      rawPostAppendRollProg (L, bFull)

/-- Safety precondition for `rawPostAppendMetaProg` realization. -/
@[expose] def RawPostAppendMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s =>
    ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.Balanced ∧ b < L.M ∧ bp.bktCount b < L.maxSlabs * L.K ∧
      bp.nSide + 1 < L.maxBlks * L.K ∧ Fits w (bp.nSide + 1)

private theorem rawPostAppend_write3_frames {w b rk_new t_new n_new r_new : ℕ}
    {L : BlockPoolLayout} {s₀ s₁ s₂ t : Memory.State} (hval : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (f1 : s₁.frontier = s₀.frontier)
    (f2 : s₂.frontier = s₁.frontier) (hb : b < L.M) (hrk : rk_new < 6 * L.K)
    (ht : t_new < 8 * L.M * L.K) (hm1 : Memory.Modifies (L.tailRingReg ∪ L.tailOwnerReg) s₀ s₁)
    (htr1 : L.rdTailRing s₁.mem b rk_new = t_new)
    (htr1_ne : ∀ b' < L.M, ∀ rk' < 6 * L.K, (b' ≠ b ∨ rk' ≠ rk_new) →
      L.rdTailRing s₁.mem b' rk' = L.rdTailRing s₀.mem b' rk')
    (hftb1 : ∀ i < 8 * L.M, L.rdFreeTbStack s₁.mem i = L.rdFreeTbStack s₀.mem i ∧
      L.rdTbPhysBlk s₁.mem i = L.rdTbPhysBlk s₀.mem i)
    (htob1 : L.rdTailOwnerBkt s₁.mem t_new = b) (htor1 : L.rdTailOwnerRing s₁.mem t_new = rk_new)
    (hto1_ne : ∀ t' < 8 * L.M * L.K, t' ≠ t_new →
      L.rdTailOwnerBkt s₁.mem t' = L.rdTailOwnerBkt s₀.mem t' ∧
      L.rdTailOwnerRing s₁.mem t' = L.rdTailOwnerRing s₀.mem t')
    (hm2 : Memory.Modifies L.hdrReg s₁ s₂) (h0_2 : s₂.mem (L.hdrBase + 0) = n_new)
    (h0_2_ne : ∀ a ≠ L.hdrBase + 0, s₂.mem a = s₁.mem a)
    (hm3 : Memory.Modifies L.bktMetaReg s₂ t)
    (hbm3 : L.rdBktMeta t.mem (L.bktStride * b + 1) = r_new)
    (hbm3_ne : ∀ idx, idx ≠ L.bktStride * b + 1 → L.rdBktMeta t.mem idx = L.rdBktMeta s₂.mem idx) :
    Write3Post L s₀ t b rk_new t_new n_new r_new := by
  have hd := hval.disj_pairs
  have hfr1 : L.inFrontier s₁.frontier := f1 ▸ hfr
  have hfr2 : L.inFrontier s₂.frontier := f2 ▸ hfr1
  have hbm1 : ∀ idx < L.bktStride * L.M, L.rdBktMeta s₁.mem idx = L.rdBktMeta s₀.mem idx :=
    fun idx hi => rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.1
      (Set.disjoint_union_left.mpr ⟨hd.2.1.2.1.symm, hd.2.1.2.2.2.symm⟩) hi hm1
  have htr_e := fun {ix} (hix : ix < L.tailRingCap) =>
    (rdPacked_eq_of_modifies_disj hval hfr2 L.reg_sub_fp.2.2.2.1
      hd.2.1.2.1 hix hm3).trans (rdPacked_eq_of_modifies_disj hval hfr1
      L.reg_sub_fp.2.2.2.1 hd.1.2.2.1 hix hm2)
  have h16 : 16 * L.M * L.K = 2 * (8 * L.M * L.K) := by ring
  have hto_e : ∀ t' < 8 * L.M * L.K,
      L.rdTailOwnerBkt t.mem t' = L.rdTailOwnerBkt s₁.mem t' ∧
      L.rdTailOwnerRing t.mem t' = L.rdTailOwnerRing s₁.mem t' := fun t' ht' =>
    ⟨(rdPacked_eq_of_modifies_disj hval hfr2 L.reg_sub_fp.2.2.2.2.2
        hd.2.1.2.2.2 (by omega) hm3).trans (rdPacked_eq_of_modifies_disj hval hfr1
        L.reg_sub_fp.2.2.2.2.2 hd.1.2.2.2.2 (by omega) hm2),
      (rdPacked_eq_of_modifies_disj hval hfr2 L.reg_sub_fp.2.2.2.2.2
        hd.2.1.2.2.2 (by omega) hm3).trans (rdPacked_eq_of_modifies_disj hval hfr1
        L.reg_sub_fp.2.2.2.2.2 hd.1.2.2.2.2 (by omega) hm2)⟩
  exact
    { h0 := (hdr_eq_of_modifies_disj hfr2 (by omega) hd.1.1.symm hm3).trans h0_2
      hj_ne := fun j hj hjn => (hdr_eq_of_modifies_disj hfr2 hj hd.1.1.symm hm3).trans
        ((h0_2_ne (L.hdrBase + j) (by omega)).trans (hdr_eq_of_modifies_disj hfr hj
          (Set.disjoint_union_left.mpr ⟨hd.1.2.2.1.symm, hd.1.2.2.2.2.symm⟩) hm1))
      hbm_r := hbm3
      hbm_ne := fun idx hi hne => (hbm3_ne idx hne).trans ((rdPacked_eq_of_modifies_disj hval hfr1
        L.reg_sub_fp.2.1 hd.1.1 hi hm2).trans (hbm1 idx hi))
      htr_new := (htr_e (BlockPoolLayout.tailRing_idx_lt hb hrk)).trans htr1
      htr_ne := fun b' hb' rk' hrk' hne => (htr_e (BlockPoolLayout.tailRing_idx_lt hb' hrk')).trans
        (htr1_ne b' hb' rk' hrk' hne)
      hftb := fun i hi => ⟨(htr_e (BlockPoolLayout.tb_idx_lt hi).1).trans (hftb1 i hi).1,
        (htr_e (BlockPoolLayout.tb_idx_lt hi).2).trans (hftb1 i hi).2⟩
      htob := (hto_e t_new ht).1.trans htob1, htor := (hto_e t_new ht).2.trans htor1
      hto_ne := fun t' ht' hne => ⟨(hto_e t' ht').1.trans (hto1_ne t' ht' hne).1,
        (hto_e t' ht').2.trans (hto1_ne t' ht' hne).2⟩ }

private theorem rawPostAppend_write3_ft {w b rk_new t_new n_new r_new : ℕ}
    {L : BlockPoolLayout} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hb : b < L.M) (hrk : rk_new < 6 * L.K)
    (ht : t_new < 8 * L.M * L.K) (hn_fit : Fits w n_new) (hr_lt : r_new < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀
      (do bindTailSlotProg (L, (b, (rk_new, t_new)))
          Memory.write (L.hdrBase + 0) n_new
          wrBktMetaProg (L, (L.bktStride * b + 1, r_new)))
      17 (L.tailRingReg ∪ L.tailOwnerReg ∪ L.hdrReg ∪ L.bktMetaReg) fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      Write3Post L s₀ t b rk_new t_new n_new r_new := by
  have c1 := bindTailSlotProg_framedTriple hval hwf hfr hb hrk ht
  refine (show Memory.FramedTriple w s₀ _ (12 + (1 + 4))
    (L.tailRingReg ∪ L.tailOwnerReg ∪ L.hdrReg ∪ L.bktMetaReg) _ from ?_).mono
    (by omega) fun _ _ h => h
  refine Memory.FramedTriple.call c1
    (Set.union_subset (Set.subset_union_left.trans (Set.subset_union_left.trans
      Set.subset_union_left)) (Set.subset_union_right.trans (Set.subset_union_left.trans
      Set.subset_union_left))) fun _ s1 ⟨_, f1, hw1, htr1, htr1_ne, hftb1, htob1, htor1,
      hto1_ne⟩ hm1 => ?_
  refine Memory.FramedTriple.call (ft_wrHdr hw1 (f1 ▸ hfr) (j := 0) (by omega) hn_fit)
    (Set.subset_union_right.trans Set.subset_union_left)
    fun _ s2 ⟨_, f2, hw2, h0_2, h0_2_ne⟩ hm2 => ?_
  have w3 := ft_wrBktMeta hval hw2 (f2 ▸ f1 ▸ hfr)
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega)) hr_lt
  refine w3.weaken Set.subset_union_right fun _ t ⟨_, f3, hwt, hbm3, hbm3_ne⟩ hm3 => ?_
  exact ⟨rfl, f3.trans (f2.trans f1), hwt, rawPostAppend_write3_frames hval hfr f1 f2 hb hrk ht
    hm1 htr1 htr1_ne hftb1 htob1 htor1 hto1_ne hm2 h0_2 h0_2_ne hm3 hbm3 hbm3_ne⟩

private theorem rawPostAppend_reads_ft {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hv : bp.CoreValid) (hb : b < L.M)
    {k : ℕ → ℕ → ℕ → ℕ → Memory.Prog Unit} {c : ℕ} {S : Set ℕ}
    {Q : Unit → Memory.State → Prop}
    (hk : Memory.FramedTriple w s₀
      (k bp.nSide (bp.blkMeta2 bp.bFull) (bp.r b) (bp.head b)) c S Q) :
    Memory.FramedTriple w s₀
      (do let nSide ← Memory.read (L.hdrBase + 0)
          let tbTop ← rdBlkArrProg (L, 4 * (nSide / L.K) + 2)
          let r_b ← rdBktMetaProg (L, L.bktStride * b + 1)
          let hd_b ← rdBktMetaProg (L, L.bktStride * b + 2)
          k nSide tbTop r_b hd_b)
      (7 + c) S Q := by
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  have hK := hrep.K_eq
  have hBf_lt := hv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  have h0_lt := hrep.hdr_nSide
  have h_bf_m2 := hrep.blkMeta2 bp.bFull le_rfl
  refine (show Memory.FramedTriple w s₀ _ ((2 + (2 + (2 + c))) + 1) S Q from ?_).mono
    (by omega) fun _ _ h => h
  refine Memory.FramedTriple.read_bind (by omega) ?_
  refine Memory.FramedTriple.call_eq (ft_rdBlk hval hfr
    (h0_lt.symm ▸ (by
      rw [show bp.nSide / L.K = bp.bFull by rw [← hK, BlockPoolState.bFull]]
      omega : 4 * (bp.nSide / L.K) + 2 < 4 * L.maxBlks))) (Set.empty_subset S) ?_
  refine Memory.FramedTriple.call_eq (ft_rdBktMeta hval hfr (BlockPoolLayout.bktMeta_idx_lt hval hb
    (j := 1) (by omega))) (Set.empty_subset S) ?_
  refine Memory.FramedTriple.call_eq (ft_rdBktMeta hval hfr (BlockPoolLayout.bktMeta_idx_lt hval hb
    (j := 2) (by omega))) (Set.empty_subset S) ?_
  have h_bf2 : readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * (bp.nSide / L.K) + 2) =
      bp.blkMeta2 bp.bFull := by
    simpa only [BlockPoolState.bFull, ← hK, BlockPoolLayout.rdBlkMeta2] using h_bf_m2
  rw [h0_lt, hrep.bkt_r b hb, hrep.bkt_head b hb, h_bf2]
  exact hk

private theorem rawPostAppend_roll_branch {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ : Memory.State} (hval : L.Valid w) (hw1 : Memory.WellFormed w s₁)
    (hfr : L.inFrontier s₀.frontier) (f1 : s₁.frontier = s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced) (hb : b < L.M)
    (hcap : bp.bktCount b < L.maxSlabs * L.K) (hnfull : ¬ bp.nSide % L.K + 1 < L.K)
    (hn_max : bp.nSide + 1 < L.maxBlks * L.K) (hn_fit : Fits w (bp.nSide + 1))
    (hm1 : Memory.Modifies (L.tailRingReg ∪ L.tailOwnerReg ∪ L.hdrReg ∪ L.bktMetaReg) s₀ s₁)
    (hw3 : Write3Post L s₀ s₁ b ((bp.head b + bp.r b) % (6 * L.K))
      (bp.blkMeta2 bp.bFull * L.K + bp.rem) (bp.nSide + 1) (bp.r b + 1)) :
    Memory.FramedTriple w s₁
      (do unresPushProg (L, bp.nSide / L.K)
          allocTbForProg (L, bp.nSide / L.K + 1)
          wrBlkArrProg (L, (4 * (bp.nSide / L.K + 1), 0)))
      30 L.footprint fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
      BlockPoolRep L (bp.rawPostAppend b) t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hfr1 : L.inFrontier s₁.frontier := f1 ▸ hfr
  have hbo1 : L.BktMetaOtherFrame s₀.mem s₁.mem :=
    bktMetaOtherFrame_of_bktMeta_slot hb (by omega) hw3.hbm_ne
  have hnfull' : ¬ bp.rem + 1 < L.K := by
    simpa only [BlockPoolState.rem, ← hrep.K_eq] using hnfull
  have hbf1 := bFull_succ_lt_of_not_mid hbal.core hrep.K_eq hnfull' hn_max
  have hbf_eq : bp.nSide / L.K = bp.bFull := by rw [← hrep.K_eq, BlockPoolState.bFull]
  have c_roll := rawPostAppend_roll_ft hval hw1 hfr1 hbal.core hrep.M_eq hbf1
    ((hw3.hj_ne 1 (by omega) (by omega)).trans hrep.hdr_unresLen)
    ((hw3.hj_ne 2 (by omega) (by omega)).trans hrep.hdr_tbHighWater)
    ((hw3.hj_ne 3 (by omega) (by omega)).trans hrep.hdr_freeTbTop)
    fun i hi => (hw3.hftb i (hrep.M_eq ▸ hi.trans_le hbal.core.freeTbTop_le_max)).1.trans
      (hrep.freeTbStack i hi)
  rw [hbf_eq]
  refine c_roll.weaken (Set.union_subset (Set.union_subset L.reg_sub_fp.1
      L.reg_sub_fp.2.2.2.2.1) L.reg_sub_fp.2.2.2.1)
    fun _ t ⟨_, ft, hwt, rfp⟩ hm2 =>
      ⟨hwt, ft.trans f1, rawPostAppend_rep_else hval hfr hfr1 hrep hbal hb hcap
        hnfull' hn_max hn_fit hm1 (hrep.K_eq ▸ hw3) hm2 rfp,
        hbo1.trans (BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr1
          (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
            ⟨hval.disj_pairs.1.1, hval.disj_pairs.2.1.2.2.1.symm⟩,
            hval.disj_pairs.2.1.2.1.symm⟩) hm2)⟩

/-- `FramedTriple` specification for `rawPostAppendMetaProg` (`cost ≤ 60`). -/
theorem rawPostAppendMetaProg_framedTriple {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hval : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced)
    (hb : b < L.M) (hcap : bp.bktCount b < L.maxSlabs * L.K)
    (hn_max : bp.nSide + 1 < L.maxBlks * L.K) (hn_fit : Fits w (bp.nSide + 1)) :
    Memory.FramedTriple w s₀ (rawPostAppendMetaProg (L, b)) 60 L.footprint fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
      BlockPoolRep L (bp.rawPostAppend b) t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hrb_lt : bp.r b + 1 < 2 ^ L.ptrBits :=
    (rawAppend_common_facts_loc hbal (hrep.M_eq ▸ hb)).1.trans_le ((hrep.K_eq ▸ by
      nlinarith [hval.hM] : 6 * bp.K ≤ 8 * L.M * L.K).trans hval.htailCap)
  have c12 := rawPostAppend_write3_ft hval hwf hfr hb
    (Nat.mod_lt (bp.head b + bp.r b) (Nat.mul_pos (by decide) hval.K_pos))
    (hrep.M_eq ▸ hrep.K_eq ▸ (rawAppend_common_facts_loc hbal (hrep.M_eq ▸ hb)).2) hn_fit hrb_lt
  unfold rawPostAppendMetaProg rawPostAppendReadProg rawPostAppendRollProg
  simp only [bind_assoc, pure_bind]
  refine (rawPostAppend_reads_ft hval hfr hrep hbal.core hb
    (k := fun nSide tbTop r_b hd_b => do
      bindTailSlotProg (L, (b, ((hd_b + r_b) % (6 * L.K), tbTop * L.K + nSide % L.K)))
      Memory.write (L.hdrBase + 0) (nSide + 1)
      wrBktMetaProg (L, (L.bktStride * b + 1, r_b + 1))
      if nSide % L.K + 1 < L.K then pure () else do
        unresPushProg (L, nSide / L.K)
        allocTbForProg (L, nSide / L.K + 1)
        wrBlkArrProg (L, (4 * (nSide / L.K + 1), 0)))
    (c := 47) (S := L.footprint) (Q := _) ?_).mono (c' := 60) (by decide) fun _ _ h => h
  rw [show bp.nSide % L.K = bp.rem from hrep.K_eq ▸ rfl, ← bind_assoc, ← bind_assoc]
  refine Memory.FramedTriple.call (c₂ := 30) c12 (Set.union_subset (Set.union_subset
    (Set.union_subset L.reg_sub_fp.2.2.2.1 L.reg_sub_fp.2.2.2.2.2)
    L.reg_sub_fp.1) L.reg_sub_fp.2.1)
    fun _ s1 ⟨_, f1, hw1, hw3⟩ hm1 => ?_
  have hbo1 : L.BktMetaOtherFrame s₀.mem s1.mem :=
    bktMetaOtherFrame_of_bktMeta_slot hb (by omega) hw3.hbm_ne
  refine show Memory.FramedTriple w s1 _ 30 L.footprint _ from
    Memory.FramedTriple.ite (fun hmid => ?_) (fun hnfull => ?_)
  · have hmid' : bp.rem + 1 < L.K := by simpa only [BlockPoolState.rem, ← hrep.K_eq] using hmid
    exact (Memory.FramedTriple.pure (c := 0) ⟨hw1, f1, rawPostAppend_rep_then hval hfr hrep hbal
      hb hcap hmid' hn_max hn_fit hm1 (hrep.K_eq ▸ hw3), hbo1⟩).mono (by omega)
      fun _ _ h => h
  · exact rawPostAppend_roll_branch hval hw1 hfr f1 hrep hbal hb hcap
      (by simpa only [BlockPoolState.rem, ← hrep.K_eq] using hnfull) hn_max hn_fit hm1
      (hrep.K_eq ▸ hw3)

private theorem rawPostAppend_realize_roll_aux {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s : Memory.State} (hval : L.Valid w) (hmem : Memory.WellFormed w s)
    (hfr : L.inFrontier s.frontier) (hrep : BlockPoolRep L bp s.mem) (hv : bp.CoreValid)
    (hb : b < L.M) (hn_max : bp.nSide + 1 < L.maxBlks * L.K) (hn_fit : Fits w (bp.nSide + 1))
    (hrk : (bp.head b + bp.r b) % (6 * L.K) < 6 * L.K)
    (ht : bp.blkMeta2 bp.bFull * L.K + bp.rem < 8 * L.M * L.K)
    (hr_lt : bp.r b + 1 < 2 ^ L.ptrBits) (hnfull : ¬ bp.nSide % L.K + 1 < L.K) :
    let s1 := (Memory.spec 0).clientState s (do
      bindTailSlotProg (L, (b, ((bp.head b + bp.r b) % (6 * L.K),
        bp.blkMeta2 bp.bFull * L.K + bp.rem)))
      Memory.write (L.hdrBase + 0) (bp.nSide + 1)
      wrBktMetaProg (L, (L.bktStride * b + 1, bp.r b + 1)))
    let s2 := (Memory.spec 0).clientState s1 (unresPushProg (L, bp.nSide / L.K))
    L.inFrontier s1.frontier ∧ s1.mem (L.hdrBase + 1) < L.maxBlks ∧
      bp.nSide / L.K < L.maxBlks ∧ bp.nSide / L.K + 1 < L.maxBlks ∧
      L.inFrontier s2.frontier ∧ s2.mem (L.hdrBase + 3) ≤ 8 * L.M ∧
      (0 < s2.mem (L.hdrBase + 3) →
        L.rdFreeTbStack s2.mem (s2.mem (L.hdrBase + 3) - 1) < 8 * L.M) ∧
      (s2.mem (L.hdrBase + 3) = 0 → s2.mem (L.hdrBase + 2) < 8 * L.M) ∧
      4 * (bp.nSide / L.K + 1) < 4 * L.maxBlks := by
  have hM := hrep.M_eq
  have hK := hrep.K_eq
  have hBf_lt := hv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  have cr := framedTriple_iff_realization.mp
    (rawPostAppend_write3_ft hval hmem hfr hb hrk ht hn_fit hr_lt)
  obtain ⟨_, s1_fr, hw1, hw3⟩ := cr.2.2.2
  have hfr1 : L.inFrontier _ := s1_fr.symm ▸ hfr
  have hu_lt : bp.unresLen < L.maxBlks := hv.unresLen_le_bFull.trans_lt hBf_lt
  have h1_eq : ((Memory.spec 0).clientState s _).mem (L.hdrBase + 1) = bp.unresLen :=
    (hw3.hj_ne 1 (by omega) (by omega)).trans hrep.hdr_unresLen
  have c_up := framedTriple_iff_realization.mp (unresPushProg_framedTriple hval hw1 hfr1
    (P := bp.bFull) hBf_lt (h1_eq ▸ hu_lt))
  obtain ⟨_, s2_fr, hw2, _, hs2_ne, _⟩ := c_up.2.2.2
  have hbf : bp.nSide / L.K = bp.bFull := by rw [← hK, BlockPoolState.bFull]
  have hbf1 := bFull_succ_lt_of_not_mid hv hK
    (by simpa only [BlockPoolState.rem, hK] using hnfull) hn_max
  have h2_eq := (hs2_ne 2 (by omega) (by omega)).trans
    ((hw3.hj_ne 2 (by omega) (by omega)).trans hrep.hdr_tbHighWater)
  have h3_eq := (hs2_ne 3 (by omega) (by omega)).trans
    ((hw3.hj_ne 3 (by omega) (by omega)).trans hrep.hdr_freeTbTop)
  have hft_s2 := fun i hi => (rdPacked_eq_of_modifies_disj hval hfr1
    L.reg_sub_fp.2.2.2.1 (Set.disjoint_union_left.mpr ⟨hval.disj_pairs.1.2.2.1,
    hval.disj_pairs.2.2.2.1.1.symm⟩) (BlockPoolLayout.tb_idx_lt hi).1 c_up.2.2.1).trans
    (hw3.hftb i hi).1
  dsimp only
  rw [hbf, h3_eq, h2_eq, h1_eq]
  have hft_le := hv.freeTbTop_le_max
  refine ⟨hfr1, hu_lt, hBf_lt, hbf1, s2_fr.symm ▸ hfr1,
    hM ▸ hft_le, fun hp => ?_, fun hz => ?_, by omega⟩
  · exact ((hft_s2 (bp.freeTbTop - 1) (hM ▸ (by omega : bp.freeTbTop - 1 < 8 * bp.M))).trans
      (hrep.freeTbStack (bp.freeTbTop - 1) (by omega))).trans_lt
      (hM ▸ hv.freeTbStack_top_lt hp)
  · exact hM ▸ hv.tbHighWater_lt_of_freeTbTop_zero hz

private structure RawPostAppendPre (L : BlockPoolLayout) (bp : BlockPoolState) (s : Memory.State)
    (b : ℕ) : Prop where
  bm2 : readPacked L.blkBase L.ptrBits L.w s.mem (4 * bp.bFull + 2) = bp.blkMeta2 bp.bFull
  rb : readPacked L.bktMetaBase L.ptrBits L.w s.mem (L.bktStride * b + 1) = bp.r b
  hdb : readPacked L.bktMetaBase L.ptrBits L.w s.mem (L.bktStride * b + 2) = bp.head b
  nSide : s.mem L.hdrBase = bp.nSide
  rb_fit : bp.r b + 1 < 2 ^ L.ptrBits
  bf2 : 4 * bp.bFull + 2 < 4 * L.maxBlks
  t_lt : bp.blkMeta2 bp.bFull * L.K + bp.rem < 8 * L.M * L.K
  rk_lt : (bp.head b + bp.r b) % (6 * L.K) < 6 * L.K

private theorem rawPostAppend_realize_pre {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s : Memory.State} (hval : L.Valid w)
    (hrep : BlockPoolRep L bp s.mem) (hbal : bp.Balanced) (hb : b < L.M) :
    RawPostAppendPre L bp s b := by
  have hK := hrep.K_eq
  have hBf_lt := hbal.core.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  have hcf := rawAppend_common_facts_loc hbal (hrep.M_eq ▸ hb)
  rw [hK] at hcf
  have h_bf2 : readPacked L.blkBase L.ptrBits L.w s.mem (4 * bp.bFull + 2) = bp.blkMeta2 bp.bFull :=
    hrep.blkMeta2 bp.bFull le_rfl
  have hKM : 6 * L.K ≤ 8 * L.M * L.K := by nlinarith [hval.hM]
  exact ⟨h_bf2, hrep.bkt_r b hb, hrep.bkt_head b hb, hrep.hdr_nSide,
    hcf.1.trans_le (hKM.trans hval.htailCap), by omega, hrep.M_eq ▸ hcf.2,
    Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos)⟩

private theorem clientState_rawPostAppendRead (L : BlockPoolLayout) (b : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (rawPostAppendReadProg (L, b)) = s :=
  rfl

private theorem clientResult_rawPostAppendRead {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s : Memory.State} (hval : L.Valid w)
    (hrep : BlockPoolRep L bp s.mem) (hbal : bp.Balanced) (hb : b < L.M) :
    (Memory.spec 0).clientResult s (rawPostAppendReadProg (L, b)) =
      (bp.nSide, (bp.blkMeta2 bp.bFull, (bp.r b, bp.head b))) := by
  have hp := rawPostAppend_realize_pre hval hrep hbal hb
  unfold rawPostAppendReadProg
  dsimp only
  have h_rd0 : (Memory.spec 0).clientResult s (Memory.read (L.hdrBase + 0)) = s.mem L.hdrBase := rfl
  rw [StateTransitionSpec.clientResult_bind, cs_mem_rd, h_rd0]
  have hbf : s.mem L.hdrBase / L.K = bp.bFull := by
    rw [hp.nSide, ← hrep.K_eq, BlockPoolState.bFull]
  rw [StateTransitionSpec.clientResult_bind, clientState_rdBlkArrProg,
    clientResult_rdBlkArrProg, hbf, hp.bm2]
  rw [StateTransitionSpec.clientResult_bind, clientState_rdBktMetaProg,
    clientResult_rdBktMetaProg]
  rw [StateTransitionSpec.clientResult_bind, clientState_rdBktMetaProg,
    clientResult_rdBktMetaProg]
  unfold BlockPoolLayout.rdBktMeta
  rw [hp.rb, hp.hdb, hp.nSide]
  rfl

private theorem realizesBounded_rawPostAppendRead :
    RealizesBounded .exact rawPostAppendReadProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × ℕ))))
      RawPostAppendMetaPre (fun _ _ => 0) := by
  have hbk_r := realizesBounded_rdBlkArr
  have hbm_r := realizesBounded_rdBktMeta
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hbal, hb, hcap, hn_max, hn_fit⟩ := h
    have hp := rawPostAppend_realize_pre hval hrep hbal hb
    have hb_bd := BlockPoolLayout.inFrontier_bounds hfr
    have := hval.bounds_for_omega
    have hK := hrep.K_eq
    have hbm2_f : Fits w (bp.blkMeta2 bp.bFull) := hp.bm2 ▸ hval.fits_readPacked_ptr
    have hr_f : Fits w (bp.r b) := hp.rb ▸ hval.fits_readPacked_ptr
    have hhd_f : Fits w (bp.head b) := hp.hdb ▸ hval.fits_readPacked_ptr
    have hbf_eq : bp.nSide / L.K = bp.bFull := by rw [← hK, BlockPoolState.bFull]
    simp only [hp.nSide, hbf_eq] at *
  all_goals first
    | exact hval | exact hp.bf2
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 1) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 2) (by omega)
    | (have := hval.hwEq ▸ hrep.nSide_fits
       have := hp.bf2
       have := Nat.div_le_self bp.nSide L.K
       unfold Fits at *
       omega)

private def RawPostAppendRollPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, bf), s =>
    let s2 := (Memory.spec 0).clientState s (unresPushProg (L, bf))
    L.Valid w ∧ L.inFrontier s.frontier ∧ s.mem (L.hdrBase + 1) < L.maxBlks ∧
      bf < L.maxBlks ∧ bf + 1 < L.maxBlks ∧ L.inFrontier s2.frontier ∧
      s2.mem (L.hdrBase + 3) ≤ 8 * L.M ∧
      (0 < s2.mem (L.hdrBase + 3) →
        L.rdFreeTbStack s2.mem (s2.mem (L.hdrBase + 3) - 1) < 8 * L.M) ∧
      (s2.mem (L.hdrBase + 3) = 0 → s2.mem (L.hdrBase + 2) < 8 * L.M)

private theorem realizesBounded_rawPostAppendRoll :
    RealizesBounded .exact rawPostAppendRollProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      RawPostAppendRollPre (fun _ _ => 0) := by
  have hup := realizesBounded_unresPush
  have hat := realizesBounded_allocTbFor
  have hbk_w := realizesBounded_wrBlkArr
  realize
  all_goals
    rcases d with ⟨L, bf⟩
    dsimp only at *
    obtain ⟨hval, hfr, hu, hbf, hbf1, hfr2, h3_le, h3_pos, h3_zero⟩ := h
    have := hval.bounds_for_omega
  all_goals first
    | exact hval | exact hfr | exact hu | exact hbf | exact hbf1
    | exact h3_le | exact h3_pos | exact h3_zero
    | exact (Nat.two_pow_pos _ : Fits w 0)
    | (unfold Fits at *
       omega)

/-- Parameter-free `RealizesBounded .exact` certificate for `rawPostAppendMetaProg`. -/
theorem realizesBounded_rawPostAppendMeta :
    RealizesBounded .exact rawPostAppendMetaProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      RawPostAppendMetaPre (fun _ _ => 0) := by
  have hrd := realizesBounded_rawPostAppendRead
  have hbd := realizesBounded_bindTailSlot
  have hrl := realizesBounded_rawPostAppendRoll
  have hbm_w := realizesBounded_wrBktMeta
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hbal, hb, hcap, hn_max, hn_fit⟩ := h
    have hp := rawPostAppend_realize_pre hval hrep hbal hb
    have hb_bd := BlockPoolLayout.inFrontier_bounds hfr
    have := hval.bounds_for_omega
    have hK := hrep.K_eq
    have h_t_lt : bp.blkMeta2 bp.bFull * L.K + bp.nSide % L.K < 8 * L.M * L.K := by
      simpa only [BlockPoolState.rem, hK] using hp.t_lt
    try rw [clientState_rawPostAppendRead L b s] at *
    try simp only [clientResult_rawPostAppendRead hval hrep hbal hb] at *
  all_goals first
    | exact ⟨bp, hval, hfr, hrep, hbal, hb, hcap, hn_max, hn_fit⟩
    | exact hval | exact hb | exact hn_fit
    | exact hval.K_pos.ne' | exact (Nat.mul_ne_zero (by decide) hval.K_pos.ne')
    | exact hp.rk_lt | exact h_t_lt
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 1) (by omega)
    | (by_cases hnfull : bp.nSide % L.K + 1 < L.K
       · contradiction
       · have hax := rawPostAppend_realize_roll_aux hval hmem hfr hrep hbal.core hb hn_max
           hn_fit hp.rk_lt hp.t_lt hp.rb_fit hnfull
         simp only [BlockPoolState.rem, hK] at hax
         exact ⟨hval, hax.1, hax.2.1, hax.2.2.1, hax.2.2.2.1, hax.2.2.2.2.1,
           hax.2.2.2.2.2.1, hax.2.2.2.2.2.2.1, hax.2.2.2.2.2.2.2.1⟩)
    | (have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hval.hptrBits
       have := hp.rb_fit
       have := hval.hwEq ▸ hrep.nSide_fits
       have := h_t_lt
       have := hK
       have : 8 * L.M * L.K ≤ 16 * L.M * L.K := Nat.mul_le_mul_right L.K (by omega)
       have : 12 * L.K ≤ 16 * L.M * L.K := Nat.mul_le_mul_right L.K (by omega)
       have := hK.symm ▸ (hbal.core.bkt_bounds b (hrep.M_eq ▸ hb)).2.1
       have := hK.symm ▸ (hbal.core.bkt_bounds b (hrep.M_eq ▸ hb)).2.2.1
       have := Nat.mod_lt bp.nSide hval.K_pos
       have := Nat.div_le_self bp.nSide L.K
       have := hval.hfitRegs.1
       unfold Fits at *
       omega)

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
