/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Append
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Layout
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.PopBack
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize

/-!
# Active-Job Step Metadata Program for `BlockPoolState`

Implements `actStepOneProg`, compiling `BlockPoolState.actStepOne` (promotion step / commit and
demotion step / end) into Word-RAM metadata operations over `BlockPoolLayout` (`cost ≤ 92`),
together with `Memory.FramedTriple` (`actStepOneProg_framedTriple`, preserving
`BktMetaOtherFrame`) and parameter-free `RealizesBounded .exact` (`work = 0`) certificates
(`realizesBounded_actStepOne`).

## Main definitions & results

- `actStepOneProg`: compiles `BlockPoolState.actStepOne` (`cost ≤ 92`).
- `memoryCost_actStepOneProg`: unconditional lower bound `1 ≤ memoryCost`.
- `ActStepOneMetaPre`: safety precondition for `actStepOneProg` realization.
- `actStepOneProg_framedTriple`: `Memory.FramedTriple` preserving `BktMetaOtherFrame`.
- `realizesBounded_actStepOne`: parameter-free `RealizesBounded .exact` certificate.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.WordRAM
open Cslib.WordRAM.Realization

private theorem two_mul_K_le_pow_ptrBits {w : ℕ} {L : BlockPoolLayout} (hval : L.Valid w) :
    2 * L.K ≤ 2 ^ L.ptrBits :=
  le_trans (Nat.mul_le_mul_right L.K (Nat.le_trans (by decide : 2 ≤ 8)
    (Nat.le_mul_of_pos_right 8 hval.hM))) hval.htailCap

private theorem circOffset_inj {M hd a b : ℕ} (ha : a < M) (hb : b < M) (hab : a ≠ b) :
    (hd + a) % M ≠ (hd + b) % M := fun he =>
  hab (Nat.add_left_cancel (mod_inj_of_range (Nat.le_add_right _ _)
    (Nat.add_lt_add_left ha _) (Nat.le_add_right _ _) (Nat.add_lt_add_left hb _) he))

private def promoteCommitBkt4Prog : BlockPoolLayout × (ℕ × (ℕ × (ℕ × ℕ))) → Memory.Prog Unit
  | (L, (b, (q_b, (r_b, hd_b)))) => do
    wrBktMetaProg (L, (L.bktStride * b + 0, q_b + 1))
    wrBktMetaProg (L, (L.bktStride * b + 1, r_b - L.K))
    wrBktMetaProg (L, (L.bktStride * b + 2, (hd_b + L.K) % (6 * L.K)))
    wrBktMetaProg (L, (L.bktStride * b + 3, 0))

private def promoteCommitBlk2Prog : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (P_act, q_b)) => do
    wrBlkArrProg (L, (4 * P_act + 0, 1))
    wrBlkArrProg (L, (4 * P_act + 2, q_b))

private def promoteCommitProg : BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.Prog Unit
  | (L, (b, (r_b, (hd_b, (P_act, tb))))) => do
    let q_b ← rdBktMetaProg (L, L.bktStride * b + 0)
    wrSlabOfIdxProg (L, (b * L.maxSlabs + q_b, P_act))
    promoteCommitBkt4Prog (L, (b, (q_b, (r_b, hd_b))))
    promoteCommitBlk2Prog (L, (P_act, q_b))
    freeTbProg (L, tb)

private theorem promotes_bkt4_hd_lt {w hd_b : ℕ} {L : BlockPoolLayout} (hval : L.Valid w)
    (hhd : hd_b < 6 * L.K) :
    hd_b + L.K < 2 ^ w := by
  have := hval.bounds_for_omega
  have := hval.hM
  have : 7 ≤ 16 * L.M := by omega
  have h7 : 7 * L.K ≤ 16 * L.M * L.K := Nat.mul_le_mul_right L.K this
  omega

private theorem realizesBounded_promoteCommitBkt4 :
    RealizesBounded .exact promoteCommitBkt4Prog
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × ℕ)))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, (q_b, (r_b, hd_b)))) _ => L.Valid w ∧ b < L.M ∧
        q_b + 1 < 2 ^ L.ptrBits ∧ L.K ≤ r_b ∧ r_b < 6 * L.K ∧ hd_b < 6 * L.K)
      (fun _ _ => 0) := by
  have hbm_w := realizesBounded_wrBktMeta
  realize
  all_goals
    rcases d with ⟨L, ⟨b, ⟨q_b, ⟨r_b, hd_b⟩⟩⟩⟩
    dsimp only at *
    obtain ⟨hval, hb, hq, hKr, hr, hhd⟩ := h
    have := hval.bounds_for_omega
    have := ptr_bounds hval
    have := promotes_bkt4_hd_lt hval hhd
    have := Nat.mod_lt (hd_b + L.K) (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
    have : 2 ^ L.ptrBits ≤ 2 ^ w :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (ptr_bounds hval).2.2.2.2.2.2.2.1
  all_goals first
    | exact hval
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 0) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 1) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 2) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 3) (by omega)
    | (unfold Fits at *
       omega)

private theorem realizesBounded_promoteCommitBlk2 :
    RealizesBounded .exact promoteCommitBlk2Prog
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (P_act, q_b)) _ => L.Valid w ∧ P_act < L.maxBlks ∧ q_b < 2 ^ L.ptrBits)
      (fun _ _ => 0) := by
  have hbk_w := realizesBounded_wrBlkArr
  realize
  all_goals
    rcases d with ⟨L, ⟨P_act, q_b⟩⟩
    dsimp only at *
    obtain ⟨hval, hP, hq⟩ := h
    have := hval.bounds_for_omega
    have hpb := ptr_bounds hval
    have : 2 ^ L.ptrBits ≤ 2 ^ w :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hpb.2.2.2.2.2.2.2.1
    have : 1 < 2 ^ L.ptrBits := by omega
  all_goals first
    | exact hval
    | (unfold Fits at *
       omega)

private theorem promoteCommit_wrBkt4_ft {w b r_b hd_b q_b : ℕ} {L : BlockPoolLayout}
    {s₂ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₂)
    (hfr : L.inFrontier s₂.frontier) (hb : b < L.M) (hr : r_b - L.K < 2 ^ L.ptrBits)
    (hq_ptr : q_b + 1 < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₂ (promoteCommitBkt4Prog (L, (b, (q_b, (r_b, hd_b)))))
      16 L.bktMetaReg fun res t =>
      res = () ∧ t.frontier = s₂.frontier ∧ Memory.WellFormed w t ∧
      L.rdBktMeta t.mem (L.bktStride * b + 0) = q_b + 1 ∧
      L.rdBktMeta t.mem (L.bktStride * b + 1) = r_b - L.K ∧
      L.rdBktMeta t.mem (L.bktStride * b + 2) = (hd_b + L.K) % (6 * L.K) ∧
      L.rdBktMeta t.mem (L.bktStride * b + 3) = 0 ∧
      (∀ b' < L.M, ∀ j < 5, (b' ≠ b ∨ 4 ≤ j) →
        L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta s₂.mem (L.bktStride * b' + j)) ∧
      L.BktMetaOtherFrame s₂.mem t.mem := by
  have hhd_ptr : (hd_b + L.K) % (6 * L.K) < 2 ^ L.ptrBits :=
    (Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos)).trans_le (ptr_bounds hval).2.2.1
  have w0 := ft_wrBktMeta hval hwf hfr (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by omega))
    hq_ptr
  unfold promoteCommitBkt4Prog
  dsimp only
  refine (show Memory.FramedTriple w s₂ _ (4 + (4 + (4 + 4))) L.bktMetaReg _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call w0 le_rfl fun _ s3 ⟨_, f3, hw3, hm0, h0_ne⟩ _ => ?_
  have w1 := ft_wrBktMeta hval hw3 (f3 ▸ hfr)
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega)) hr
  refine Memory.FramedTriple.call w1 le_rfl fun _ s4 ⟨_, f4, hw4, hm1, h1_ne⟩ _ => ?_
  have w2 := ft_wrBktMeta hval hw4 (f4 ▸ f3 ▸ hfr)
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by omega)) hhd_ptr
  refine Memory.FramedTriple.call w2 le_rfl fun _ s5 ⟨_, f5, hw5, hm2, h2_ne⟩ _ => ?_
  have w3 := ft_wrBktMeta hval hw5 (f5 ▸ f4 ▸ f3 ▸ hfr)
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by omega)) (Nat.two_pow_pos L.ptrBits)
  refine w3.weaken le_rfl fun _ t ⟨_, f6, hwt, hm3, h3_ne⟩ _ => ?_
  have hne : ∀ k < 4, ∀ b' < L.M, ∀ j < 5, (b' ≠ b ∨ 4 ≤ j) →
      L.bktStride * b' + j ≠ L.bktStride * b + k := fun k hk b' _ j hj hor =>
    BlockPoolLayout.bktMeta_idx_inj hval (by omega) hj (hor.imp id fun h4 => by omega)
  have hbmo := ((bktMetaOtherFrame_of_bktMeta_slot hb (j := 0) (by omega)
    fun _ _ h => h0_ne _ h).trans (bktMetaOtherFrame_of_bktMeta_slot hb (j := 1) (by omega)
    fun _ _ h => h1_ne _ h)).trans ((bktMetaOtherFrame_of_bktMeta_slot hb (j := 2) (by omega)
    fun _ _ h => h2_ne _ h).trans (bktMetaOtherFrame_of_bktMeta_slot hb (j := 3) (by omega)
    fun _ _ h => h3_ne _ h))
  refine ⟨rfl, f6.trans (f5.trans (f4.trans f3)), hwt, ?_, ?_, ?_, hm3,
    fun b' hb' j hj hor => ?_, hbmo⟩
  · rw [h3_ne _ (by omega), h2_ne _ (by omega), h1_ne _ (by omega), hm0]
  · rw [h3_ne _ (by omega), h2_ne _ (by omega), hm1]
  · rw [h3_ne _ (by omega), hm2]
  · rw [h3_ne _ (hne 3 (by omega) b' hb' j hj hor), h2_ne _ (hne 2 (by omega) b' hb' j hj hor),
      h1_ne _ (hne 1 (by omega) b' hb' j hj hor), h0_ne _ (hne 0 (by omega) b' hb' j hj hor)]

private theorem promoteCommit_wrBlk2_ft {w P_act q_b : ℕ} {L : BlockPoolLayout}
    {s₆ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₆)
    (hfr : L.inFrontier s₆.frontier) (hP : P_act < L.maxBlks) (hq_ptr : q_b < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₆ (promoteCommitBlk2Prog (L, (P_act, q_b))) 8 L.blkReg fun res t =>
      res = () ∧ t.frontier = s₆.frontier ∧ Memory.WellFormed w t ∧
      L.rdBlkTag t.mem P_act = 1 ∧ L.rdBlkMeta2 t.mem P_act = q_b ∧
      (∀ Q < L.maxBlks, Q ≠ P_act → L.rdBlkTag t.mem Q = L.rdBlkTag s₆.mem Q ∧
        L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 s₆.mem Q) ∧
      (∀ Q < L.maxBlks, L.rdBlkMeta1 t.mem Q = L.rdBlkMeta1 s₆.mem Q ∧
        L.rdUnresStack t.mem Q = L.rdUnresStack s₆.mem Q) := by
  have h1_ptr : 1 < 2 ^ L.ptrBits := lt_of_lt_of_le (by decide) (ptr_bounds hval).1
  have w1 := ft_wrBlk hval hwf hfr (idx := 4 * P_act + 0) (by omega) h1_ptr
  unfold promoteCommitBlk2Prog
  dsimp only
  refine (show Memory.FramedTriple w s₆ _ (4 + 4) L.blkReg _ from ?_).mono
    le_rfl fun _ _ h => h
  refine Memory.FramedTriple.call w1 le_rfl fun _ s7 ⟨_, f7, hw7, htP, htP_ne⟩ _ => ?_
  have w2 := ft_wrBlk hval hw7 (f7 ▸ hfr) (idx := 4 * P_act + 2) (by omega) hq_ptr
  refine w2.weaken le_rfl fun _ t ⟨_, f8, hwt, hm2, hm2_ne⟩ _ => ?_
  refine ⟨rfl, f8.trans f7, hwt, ?_, hm2, fun Q hQ hne => ?_, fun Q hQ => ?_⟩
  · rw [BlockPoolLayout.rdBlkTag, hm2_ne _ (by omega)]
    exact htP
  · simp only [BlockPoolLayout.rdBlkTag, BlockPoolLayout.rdBlkMeta2]
    exact ⟨by rw [hm2_ne _ (by omega), htP_ne _ (by omega)],
      by rw [hm2_ne _ (by omega), htP_ne _ (by omega)]⟩
  · simp only [BlockPoolLayout.rdBlkMeta1, BlockPoolLayout.rdUnresStack]
    exact ⟨by rw [hm2_ne _ (by omega), htP_ne _ (by omega)],
      by rw [hm2_ne _ (by omega), htP_ne _ (by omega)]⟩

private theorem promoteCommit_rd_frames {w : ℕ} {L : BlockPoolLayout}
    {s₁ s₂ s₆ s₇ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₁.frontier)
    (hs2_f : s₂.frontier = s₁.frontier) (hs6_f : s₆.frontier = s₂.frontier)
    (hs7_f : s₇.frontier = s₆.frontier)
    (hm1 : Memory.Modifies L.slabOfReg s₁ s₂) (hm2 : Memory.Modifies L.bktMetaReg s₂ s₆)
    (hm3 : Memory.Modifies L.blkReg s₆ s₇)
    (hm4 : Memory.Modifies (L.hdrReg ∪ L.tailRingReg) s₇ t) :
    (∀ b' < L.M, ∀ j < 5,
      L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta s₆.mem (L.bktStride * b' + j)) ∧
    (∀ b' < L.M, ∀ j < 5,
      L.rdBktMeta s₂.mem (L.bktStride * b' + j) = L.rdBktMeta s₁.mem (L.bktStride * b' + j)) ∧
    (∀ b' < L.M, ∀ vp < L.maxSlabs,
      L.rdSlabOf t.mem b' vp = L.rdSlabOf s₂.mem b' vp) ∧
    (∀ b' < L.M, ∀ rk < 6 * L.K,
      L.rdTailRing s₇.mem b' rk = L.rdTailRing s₁.mem b' rk) ∧
    (∀ Q < L.maxBlks, L.rdBlkTag t.mem Q = L.rdBlkTag s₇.mem Q ∧
      L.rdBlkMeta1 t.mem Q = L.rdBlkMeta1 s₇.mem Q ∧
      L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 s₇.mem Q ∧
      L.rdUnresStack t.mem Q = L.rdUnresStack s₇.mem Q) := by
  have hd := hval.disj_pairs
  have hfr2 : L.inFrontier s₂.frontier := hs2_f ▸ hfr
  have hfr6 : L.inFrontier s₆.frontier := hs6_f ▸ hfr2
  have hfr7 : L.inFrontier s₇.frontier := hs7_f ▸ hfr6
  refine ⟨fun b' hb' j hj => ?_, fun b' hb' j hj => ?_, fun b' hb' vp hvp => ?_,
    fun b' hb' rk hrk => ?_, fun Q hQ => ?_⟩
  · have hidx := BlockPoolLayout.bktMeta_idx_lt hval hb' hj
    rw [BlockPoolLayout.rdBktMeta, rdPacked_eq_of_modifies_disj hval hfr7
      L.reg_sub_fp.2.1 (Disjoint.union_left hd.1.1 hd.2.1.2.1.symm) hidx hm4]
    exact rdPacked_eq_of_modifies_disj hval hfr6 L.reg_sub_fp.2.1 hd.2.1.2.2.1.symm hidx hm3
  · exact rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.1
      hd.2.1.1.symm (BlockPoolLayout.bktMeta_idx_lt hval hb' hj) hm1
  · have hidx := BlockPoolLayout.slabOf_idx_lt hb' hvp
    rw [BlockPoolLayout.rdSlabOf, rdPacked_eq_of_modifies_disj hval hfr7
      L.reg_sub_fp.2.2.1 (Disjoint.union_left hd.1.2.1 hd.2.2.1.1.symm) hidx hm4,
      rdPacked_eq_of_modifies_disj hval hfr6 L.reg_sub_fp.2.2.1 hd.2.2.1.2.1.symm hidx hm3]
    exact rdPacked_eq_of_modifies_disj hval hfr2 L.reg_sub_fp.2.2.1 hd.2.1.1 hidx hm2
  · have hidx := BlockPoolLayout.tailRing_idx_lt hb' hrk
    rw [BlockPoolLayout.rdTailRing, rdPacked_eq_of_modifies_disj hval hfr6
      L.reg_sub_fp.2.2.2.1 hd.2.2.2.1.1.symm hidx hm3,
      rdPacked_eq_of_modifies_disj hval hfr2 L.reg_sub_fp.2.2.2.1 hd.2.1.2.1 hidx hm2]
    exact rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.1 hd.2.2.1.1 hidx hm1
  · have hdisj := Disjoint.union_left hd.1.2.2.2.1 hd.2.2.2.1.1
    exact ⟨rdPacked_eq_of_modifies_disj hval hfr7 L.reg_sub_fp.2.2.2.2.1 hdisj (by omega) hm4,
      rdPacked_eq_of_modifies_disj hval hfr7 L.reg_sub_fp.2.2.2.2.1 hdisj (by omega) hm4,
      rdPacked_eq_of_modifies_disj hval hfr7 L.reg_sub_fp.2.2.2.2.1 hdisj (by omega) hm4,
      rdPacked_eq_of_modifies_disj hval hfr7 L.reg_sub_fp.2.2.2.2.1 hdisj (by omega) hm4⟩

private theorem promoteCommit_rep_bkt_eq {w b : ℕ} {L : BlockPoolLayout} {bp₁ : BlockPoolState}
    {s₁ s₂ s₆ s₇ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₁.frontier)
    (hrep : BlockPoolRep L bp₁ s₁.mem) (hb : b < L.M) (hcK : bp₁.actCode b = L.K)
    (hq : bp₁.q b < L.maxSlabs)
    (hs2_f : s₂.frontier = s₁.frontier) (hs6_f : s₆.frontier = s₂.frontier)
    (hs7_f : s₇.frontier = s₆.frontier)
    (hm1 : Memory.Modifies L.slabOfReg s₁ s₂) (hm2 : Memory.Modifies L.bktMetaReg s₂ s₆)
    (hm3 : Memory.Modifies L.blkReg s₆ s₇)
    (hm4 : Memory.Modifies (L.hdrReg ∪ L.tailRingReg) s₇ t)
    (hsl : L.rdSlabOf s₂.mem b (bp₁.q b) = bp₁.actBlk b)
    (hsl_ne : ∀ b' < L.M, ∀ vp < L.maxSlabs, (b' ≠ b ∨ vp ≠ bp₁.q b) →
      L.rdSlabOf s₂.mem b' vp = L.rdSlabOf s₁.mem b' vp)
    (hbm0 : L.rdBktMeta s₆.mem (L.bktStride * b + 0) = bp₁.q b + 1)
    (hbm1 : L.rdBktMeta s₆.mem (L.bktStride * b + 1) = bp₁.r b - L.K)
    (hbm2 : L.rdBktMeta s₆.mem (L.bktStride * b + 2) = (bp₁.head b + L.K) % (6 * L.K))
    (hbm3 : L.rdBktMeta s₆.mem (L.bktStride * b + 3) = 0)
    (htr : ∀ b' < L.M, ∀ rk < 6 * L.K, L.rdTailRing t.mem b' rk = L.rdTailRing s₇.mem b' rk) :
    let s := L.bktStride * b
    let bp' := BlockPoolState.promoteCommitState bp₁ b
    L.rdBktMeta t.mem (s + 0) = bp'.q b ∧ L.rdBktMeta t.mem (s + 1) = bp'.r b ∧
    L.rdBktMeta t.mem (s + 2) = bp'.head b ∧ L.rdBktMeta t.mem (s + 3) = bp'.actCode b ∧
    (bp'.actCode b ≠ 0 → L.rdBktMeta t.mem (s + 4) = bp'.actBlk b) ∧
    (∀ vp < bp'.q b, L.rdSlabOf t.mem b vp = bp'.slabOf b vp) ∧
    (∀ k, bp'.actCur b ≤ k → k < bp'.r b →
      L.rdTailRing t.mem b ((bp'.head b + k) % (6 * L.K)) =
        bp'.tailRing b ((bp'.head b + k) % (6 * L.K))) := by
  obtain ⟨hbm_t, _, hsl_t, htr_7, _⟩ :=
    promoteCommit_rd_frames hval hfr hs2_f hs6_f hs7_f hm1 hm2 hm3 hm4
  refine ⟨?_, ?_, ?_, ?_, fun h => ?_, fun vp hvp => ?_, fun k hk1 hk2 => ?_⟩
  · simpa [BlockPoolState.promoteCommitState, BlockPoolState.freeTb] using
      (hbm_t b hb 0 (by omega)).trans hbm0
  · simp [hbm_t b hb 1 (by omega), hbm1, BlockPoolState.promoteCommitState, BlockPoolState.freeTb,
      hrep.K_eq]
  · simp [hbm_t b hb 2 (by omega), hbm2, BlockPoolState.promoteCommitState, BlockPoolState.freeTb,
      hrep.K_eq]
  · simp [hbm_t b hb 3 (by omega), hbm3, BlockPoolState.promoteCommitState, BlockPoolState.freeTb]
  · simp [BlockPoolState.promoteCommitState, BlockPoolState.freeTb] at h
  · have hq_lt : (BlockPoolState.promoteCommitState bp₁ b).q b = bp₁.q b + 1 := by
      simp [BlockPoolState.promoteCommitState, BlockPoolState.freeTb]
    rw [hq_lt] at hvp
    rw [hsl_t b hb vp (by omega)]
    simp only [BlockPoolState.promoteCommitState, BlockPoolState.freeTb, Function.update_self]
    by_cases hv : vp = bp₁.q b
    · rw [hv, Function.update_self, hsl]
    · rw [Function.update_of_ne hv, hsl_ne b hb vp (by omega) (Or.inr hv)]
      exact hrep.bkt_slabOf b hb vp (by omega)
  · simp only [BlockPoolState.promoteCommitState, BlockPoolState.freeTb, Function.update_self,
      ← hrep.K_eq] at hk1 hk2 ⊢
    have := hval.K_pos
    have hc' : bp₁.actCur b ≤ bp₁.K + k := by
      have : bp₁.actCur b = bp₁.K - 1 := by
        rw [BlockPoolState.actCur_of_val (hrep.K_eq.symm ▸ hcK),
          ite_eq_right (hrep.K_eq ▸ hval.K_pos.ne'), ite_eq_left le_rfl]
      omega
    have hrk_lt : (bp₁.head b + (bp₁.K + k)) % (6 * L.K) < 6 * L.K :=
      Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos)
    rw [Nat.mod_add_mod, Nat.add_assoc]
    have htr1 := htr b hb _ hrk_lt
    have htr2 := htr_7 b hb _ hrk_lt
    simp only [← hrep.K_eq] at htr1 htr2
    rw [htr1, htr2]
    simpa only [← hrep.K_eq] using hrep.bkt_tailRing b hb (bp₁.K + k) hc' (by omega)

private theorem promoteCommit_rep_bkt_ne {w b b' : ℕ} {L : BlockPoolLayout} {bp₁ : BlockPoolState}
    {s₁ s₂ s₆ s₇ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₁.frontier)
    (hrep : BlockPoolRep L bp₁ s₁.mem) (hcv : bp₁.CoreValid) (hb' : b' < L.M) (hne : b' ≠ b)
    (hs2_f : s₂.frontier = s₁.frontier) (hs6_f : s₆.frontier = s₂.frontier)
    (hs7_f : s₇.frontier = s₆.frontier)
    (hm1 : Memory.Modifies L.slabOfReg s₁ s₂) (hm2 : Memory.Modifies L.bktMetaReg s₂ s₆)
    (hm3 : Memory.Modifies L.blkReg s₆ s₇)
    (hm4 : Memory.Modifies (L.hdrReg ∪ L.tailRingReg) s₇ t)
    (hsl_ne : ∀ b' < L.M, ∀ vp < L.maxSlabs, (b' ≠ b ∨ vp ≠ bp₁.q b) →
      L.rdSlabOf s₂.mem b' vp = L.rdSlabOf s₁.mem b' vp)
    (hbm_ne : ∀ b' < L.M, ∀ j < 5, (b' ≠ b ∨ 4 ≤ j) →
      L.rdBktMeta s₆.mem (L.bktStride * b' + j) = L.rdBktMeta s₂.mem (L.bktStride * b' + j))
    (htr : ∀ b' < L.M, ∀ rk < 6 * L.K, L.rdTailRing t.mem b' rk = L.rdTailRing s₇.mem b' rk) :
    let s := L.bktStride * b'
    let bp' := BlockPoolState.promoteCommitState bp₁ b
    L.rdBktMeta t.mem (s + 0) = bp'.q b' ∧ L.rdBktMeta t.mem (s + 1) = bp'.r b' ∧
    L.rdBktMeta t.mem (s + 2) = bp'.head b' ∧ L.rdBktMeta t.mem (s + 3) = bp'.actCode b' ∧
    (bp'.actCode b' ≠ 0 → L.rdBktMeta t.mem (s + 4) = bp'.actBlk b') ∧
    (∀ vp < bp'.q b', L.rdSlabOf t.mem b' vp = bp'.slabOf b' vp) ∧
    (∀ k, bp'.actCur b' ≤ k → k < bp'.r b' →
      L.rdTailRing t.mem b' ((bp'.head b' + k) % (6 * L.K)) =
        bp'.tailRing b' ((bp'.head b' + k) % (6 * L.K))) := by
  obtain ⟨hbm_t, hbm_s2, hsl_t, htr_7, _⟩ :=
    promoteCommit_rd_frames hval hfr hs2_f hs6_f hs7_f hm1 hm2 hm3 hm4
  have hb_c : (BlockPoolState.promoteCommitState bp₁ b).actCode b' = bp₁.actCode b' := by
    simp [BlockPoolState.promoteCommitState, BlockPoolState.freeTb, hne]
  have hb_q : (BlockPoolState.promoteCommitState bp₁ b).q b' = bp₁.q b' := by
    simp [BlockPoolState.promoteCommitState, BlockPoolState.freeTb, hne]
  have hcur_eq : (BlockPoolState.promoteCommitState bp₁ b).actCur b' = bp₁.actCur b' :=
    BlockPoolState.actCur_of_eq rfl hb_c
  refine ⟨?_, ?_, ?_, ?_, fun h => ?_, fun vp hvp => ?_, fun k hk1 hk2 => ?_⟩
  · rw [hbm_t b' hb' 0 (by omega), hbm_ne b' hb' 0 (by omega) (Or.inl hne),
      hbm_s2 b' hb' 0 (by omega), hrep.bkt_q b' hb', hb_q]
  · simp [hbm_t b' hb' 1 (by omega), hbm_ne b' hb' 1 (by omega) (Or.inl hne),
      hbm_s2 b' hb' 1 (by omega), hrep.bkt_r b' hb',
      BlockPoolState.promoteCommitState, BlockPoolState.freeTb, hne]
  · simp [hbm_t b' hb' 2 (by omega), hbm_ne b' hb' 2 (by omega) (Or.inl hne),
      hbm_s2 b' hb' 2 (by omega), hrep.bkt_head b' hb',
      BlockPoolState.promoteCommitState, BlockPoolState.freeTb, hne]
  · rw [hbm_t b' hb' 3 (by omega), hbm_ne b' hb' 3 (by omega) (Or.inl hne),
      hbm_s2 b' hb' 3 (by omega), hrep.bkt_actCode b' hb', hb_c]
  · rw [hbm_t b' hb' 4 (by omega), hbm_ne b' hb' 4 (by omega) (Or.inr le_rfl),
      hbm_s2 b' hb' 4 (by omega)]
    exact hrep.bkt_actBlk b' hb' (hb_c ▸ h)
  · have hq_max := hrep.maxSlabs_eq ▸ (hcv.bkt_bounds b' (hrep.M_eq ▸ hb')).1
    have hq_le : vp < L.maxSlabs := (hb_q ▸ hvp).trans_le hq_max
    rw [hsl_t b' hb' vp hq_le, hsl_ne b' hb' vp hq_le (Or.inl hne)]
    simp only [BlockPoolState.promoteCommitState, BlockPoolState.freeTb, Function.update_of_ne hne]
    exact hrep.bkt_slabOf b' hb' vp (hb_q ▸ hvp)
  · have hrk_lt : (bp₁.head b' + k) % (6 * L.K) < 6 * L.K :=
      Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos)
    have hr_eq : (BlockPoolState.promoteCommitState bp₁ b).r b' = bp₁.r b' := by
      simp [BlockPoolState.promoteCommitState, BlockPoolState.freeTb, hne]
    have hhd_eq : (BlockPoolState.promoteCommitState bp₁ b).head b' = bp₁.head b' := by
      simp [BlockPoolState.promoteCommitState, BlockPoolState.freeTb, hne]
    rw [hhd_eq, htr b' hb' _ hrk_lt, htr_7 b' hb' _ hrk_lt]
    exact hrep.bkt_tailRing b' hb' k (hcur_eq ▸ hk1) (hr_eq ▸ hk2)

private theorem promoteCommit_hdr_eq {w : ℕ} {L : BlockPoolLayout}
    {s₁ s₂ s₆ s₇ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₁.frontier)
    (hs2_f : s₂.frontier = s₁.frontier) (hs6_f : s₆.frontier = s₂.frontier)
    (hm1 : Memory.Modifies L.slabOfReg s₁ s₂) (hm2 : Memory.Modifies L.bktMetaReg s₂ s₆)
    (hm3 : Memory.Modifies L.blkReg s₆ s₇)
    (ht_ne : ∀ j < 8, j ≠ 3 → t.mem (L.hdrBase + j) = s₇.mem (L.hdrBase + j)) :
    ∀ j < 8, j ≠ 3 → t.mem (L.hdrBase + j) = s₁.mem (L.hdrBase + j) := fun j hj h3 =>
  have hd := hval.disj_pairs
  have hfr2 : L.inFrontier s₂.frontier := hs2_f ▸ hfr
  have hfr6 : L.inFrontier s₆.frontier := hs6_f ▸ hfr2
  (ht_ne j hj h3).trans ((hdr_eq_of_modifies_disj hfr6 hj hd.1.2.2.2.1.symm hm3).trans
    ((hdr_eq_of_modifies_disj hfr2 hj hd.1.1.symm hm2).trans
      (hdr_eq_of_modifies_disj hfr hj hd.1.2.1.symm hm1)))

private theorem promoteCommit_rep_hdr_ft {w b : ℕ} {L : BlockPoolLayout} {bp₁ : BlockPoolState}
    {s₁ s₂ s₆ s₇ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₁.frontier)
    (hrep : BlockPoolRep L bp₁ s₁.mem) (hcv : bp₁.CoreValid)
    (hs2_f : s₂.frontier = s₁.frontier) (hs6_f : s₆.frontier = s₂.frontier)
    (hm1 : Memory.Modifies L.slabOfReg s₁ s₂) (hm2 : Memory.Modifies L.bktMetaReg s₂ s₆)
    (hm3 : Memory.Modifies L.blkReg s₆ s₇)
    (ht3 : t.mem (L.hdrBase + 3) = bp₁.freeTbTop + 1)
    (ht_ne : ∀ j < 8, j ≠ 3 → t.mem (L.hdrBase + j) = s₇.mem (L.hdrBase + j))
    (hft_eq : L.rdFreeTbStack t.mem bp₁.freeTbTop = bp₁.blkMeta2 (bp₁.actBlk b))
    (hft_ne : ∀ i < 8 * L.M, i ≠ bp₁.freeTbTop →
      L.rdFreeTbStack t.mem i = L.rdFreeTbStack s₇.mem i)
    (htbp : ∀ tb' < 8 * L.M, L.rdTbPhysBlk t.mem tb' = L.rdTbPhysBlk s₇.mem tb') :
    let bp' := BlockPoolState.promoteCommitState bp₁ b
    (t.mem (L.hdrBase + 0) = bp'.nSide ∧ t.mem (L.hdrBase + 1) = bp'.unresLen ∧
      t.mem (L.hdrBase + 2) = bp'.tbHighWater ∧ t.mem (L.hdrBase + 3) = bp'.freeTbTop ∧
      t.mem (L.hdrBase + 4) = bp'.topSwapAct ∧ t.mem (L.hdrBase + 5) = bp'.topSwapSrc ∧
      t.mem (L.hdrBase + 6) = bp'.topSwapDst ∧ t.mem (L.hdrBase + 7) = bp'.topSwapCur) ∧
    (∀ i < bp'.freeTbTop, L.rdFreeTbStack t.mem i = bp'.freeTbStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      L.rdTbPhysBlk t.mem (bp'.blkMeta2 P) = bp'.tbPhysBlk (bp'.blkMeta2 P)) := by
  have hd := hval.disj_pairs
  have hfr2 : L.inFrontier s₂.frontier := hs2_f ▸ hfr
  have hfr6 : L.inFrontier s₆.frontier := hs6_f ▸ hfr2
  have h_hdr := promoteCommit_hdr_eq hval hfr hs2_f hs6_f hm1 hm2 hm3 ht_ne
  have h_tr7 : ∀ idx < L.tailRingCap, readPacked L.tailRingBase L.ptrBits L.w s₇.mem idx =
      readPacked L.tailRingBase L.ptrBits L.w s₁.mem idx := fun idx hidx =>
    (rdPacked_eq_of_modifies_disj hval hfr6 L.reg_sub_fp.2.2.2.1 hd.2.2.2.1.1.symm hidx hm3).trans
      ((rdPacked_eq_of_modifies_disj hval hfr2 L.reg_sub_fp.2.2.2.1 hd.2.1.2.1 hidx hm2).trans
        (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.1 hd.2.2.1.1 hidx hm1))
  refine ⟨⟨(h_hdr 0 (by omega) (by omega)).trans hrep.hdr_nSide,
      (h_hdr 1 (by omega) (by omega)).trans hrep.hdr_unresLen,
      (h_hdr 2 (by omega) (by omega)).trans hrep.hdr_tbHighWater, ht3,
      (h_hdr 4 (by omega) (by omega)).trans hrep.hdr_topSwapAct,
      (h_hdr 5 (by omega) (by omega)).trans hrep.hdr_topSwapSrc,
      (h_hdr 6 (by omega) (by omega)).trans hrep.hdr_topSwapDst,
      (h_hdr 7 (by omega) (by omega)).trans hrep.hdr_topSwapCur⟩,
    fun i hi => ?_, fun P hP ht02 => ?_⟩
  · have hft_le : bp₁.freeTbTop ≤ 8 * L.M := hrep.M_eq ▸ hcv.freeTbTop_le_max
    simp only [BlockPoolState.promoteCommitState, BlockPoolState.freeTb] at hi ⊢
    by_cases he : i = bp₁.freeTbTop
    · rw [he, Function.update_self]
      exact hft_eq
    · rw [hft_ne i (by omega) he, BlockPoolLayout.rdFreeTbStack,
        h_tr7 _ (BlockPoolLayout.tb_idx_lt (by omega)).1]
      rw [← BlockPoolLayout.rdFreeTbStack, hrep.freeTbStack i (by omega), Function.update_of_ne he]
  · have hP_ne : P ≠ bp₁.actBlk b := fun h => by
      have ht1 : (BlockPoolState.promoteCommitState bp₁ b).blkTag (bp₁.actBlk b) = 1 :=
        Function.update_self ..
      rw [h, ht1] at ht02
      omega
    have hm2_eq : (BlockPoolState.promoteCommitState bp₁ b).blkMeta2 P = bp₁.blkMeta2 P :=
      Function.update_of_ne hP_ne ..
    have htag_eq : (BlockPoolState.promoteCommitState bp₁ b).blkTag P = bp₁.blkTag P :=
      Function.update_of_ne hP_ne ..
    have htb_lt : bp₁.blkMeta2 P < 8 * L.M :=
      hrep.M_eq ▸
        (hcv.tbAlloc.tb_fwd P hP (htag_eq ▸ ht02)).1.trans_le hcv.tbAlloc.tbHighWater_le_max
    rw [hm2_eq, htbp _ htb_lt, BlockPoolLayout.rdTbPhysBlk,
      h_tr7 _ (BlockPoolLayout.tb_idx_lt htb_lt).2]
    exact hrep.tbPhysBlk P hP (htag_eq ▸ ht02)

private theorem promoteCommit_liveTail {w b idx : ℕ} {L : BlockPoolLayout} {bp₁ : BlockPoolState}
    (hval : L.Valid w) (hK : bp₁.K = L.K) (hcK : bp₁.actCode b = L.K)
    (hl : (bp₁.promoteCommitState b).LiveTail idx) :
    bp₁.LiveTail idx := by
  obtain ⟨b', hb', k, hk1, hk2, htr⟩ := hl
  by_cases he : b' = b
  · subst he
    simp only [BlockPoolState.promoteCommitState, BlockPoolState.freeTb, Function.update_self]
      at hk2 htr
    have hc' : bp₁.actCur b' ≤ bp₁.K + k := by
      have : bp₁.actCur b' = bp₁.K - 1 := by
        rw [BlockPoolState.actCur_of_val (hK.symm ▸ hcK),
          ite_eq_right (hK.symm ▸ hval.K_pos.ne'), ite_eq_left le_rfl]
      omega
    refine ⟨b', hb', bp₁.K + k, hc', by omega, ?_⟩
    rw [Nat.mod_add_mod, Nat.add_assoc] at htr
    exact htr
  · simp only [BlockPoolState.promoteCommitState, BlockPoolState.freeTb, Function.update_of_ne he]
      at hk2 htr
    have hc_eq : (bp₁.promoteCommitState b).actCur b' = bp₁.actCur b' :=
      BlockPoolState.actCur_of_eq rfl (by
        simp [BlockPoolState.promoteCommitState, BlockPoolState.freeTb, he])
    rw [hc_eq] at hk1
    exact ⟨b', hb', k, hk1, hk2, htr⟩

private theorem lt_16MK_of_lt_8MK {M K idx : ℕ} (h : idx < 8 * M * K) :
    2 * idx + 1 < 16 * M * K := by
  have h16 : 16 * M * K = 2 * (8 * M * K) := by
    calc 16 * M * K = (2 * 8) * M * K := rfl
      _ = 2 * (8 * M * K) := by simp only [Nat.mul_assoc]
  omega

private theorem promoteCommit_rep_tailOwner {w b : ℕ} {L : BlockPoolLayout}
    {bp₁ : BlockPoolState} {s₁ s₂ s₆ s₇ t : Memory.State} (hval : L.Valid w)
    (hfr : L.inFrontier s₁.frontier) (hrep : BlockPoolRep L bp₁ s₁.mem) (hcv : bp₁.CoreValid)
    (hcK : bp₁.actCode b = L.K)
    (hs2_f : s₂.frontier = s₁.frontier) (hs6_f : s₆.frontier = s₂.frontier)
    (hs7_f : s₇.frontier = s₆.frontier)
    (hm1 : Memory.Modifies L.slabOfReg s₁ s₂) (hm2 : Memory.Modifies L.bktMetaReg s₂ s₆)
    (hm3 : Memory.Modifies L.blkReg s₆ s₇)
    (hm4 : Memory.Modifies (L.hdrReg ∪ L.tailRingReg) s₇ t) :
    ∀ idx, (bp₁.promoteCommitState b).LiveTail idx →
      L.rdTailOwnerBkt t.mem idx = (bp₁.promoteCommitState b).tailOwnerBkt idx ∧
      L.rdTailOwnerRing t.mem idx = (bp₁.promoteCommitState b).tailOwnerRing idx := fun idx hl => by
  have hl₁ := promoteCommit_liveTail hval hrep.K_eq hcK hl
  have hd := hval.disj_pairs
  have hfr2 : L.inFrontier s₂.frontier := hs2_f ▸ hfr
  have hfr6 : L.inFrontier s₆.frontier := hs6_f ▸ hfr2
  have hfr7 : L.inFrontier s₇.frontier := hs7_f ▸ hfr6
  have hlt_to : 2 * idx + 1 < 16 * L.M * L.K :=
    lt_16MK_of_lt_8MK ((hcv.liveTail_lt hl₁).trans_eq (by rw [hrep.M_eq, hrep.K_eq]))
  have hto : ∀ j < 2, readPacked L.tailOwnerBase L.ptrBits L.w t.mem (2 * idx + j) =
      readPacked L.tailOwnerBase L.ptrBits L.w s₁.mem (2 * idx + j) := fun j hj =>
    (rdPacked_eq_of_modifies_disj hval hfr7 L.reg_sub_fp.2.2.2.2.2
      (Disjoint.union_left hd.1.2.2.2.2 hd.2.2.2.1.2) (by omega) hm4).trans
      ((rdPacked_eq_of_modifies_disj hval hfr6 L.reg_sub_fp.2.2.2.2.2
        hd.2.2.2.2 (by omega) hm3).trans
      ((rdPacked_eq_of_modifies_disj hval hfr2 L.reg_sub_fp.2.2.2.2.2
        hd.2.1.2.2.2 (by omega) hm2).trans
      (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.2
        hd.2.2.1.2.2 (by omega) hm1)))
  have h0 := hto 0 (by omega)
  simp only [Nat.add_zero] at h0
  exact ⟨by rw [BlockPoolLayout.rdTailOwnerBkt, h0]
            exact hrep.tailOwnerBkt idx hl₁,
    by rw [BlockPoolLayout.rdTailOwnerRing, hto 1 (by omega)]
       exact hrep.tailOwnerRing idx hl₁⟩

private theorem promoteCommit_rep_blk {w b : ℕ} {L : BlockPoolLayout}
    {bp₁ : BlockPoolState} {s₁ s₂ s₆ s₇ t : Memory.State} (hval : L.Valid w)
    (hfr : L.inFrontier s₁.frontier) (hrep : BlockPoolRep L bp₁ s₁.mem) (hcv : bp₁.CoreValid)
    (hs2_f : s₂.frontier = s₁.frontier) (hs6_f : s₆.frontier = s₂.frontier)
    (hs7_f : s₇.frontier = s₆.frontier)
    (hm1 : Memory.Modifies L.slabOfReg s₁ s₂) (hm2 : Memory.Modifies L.bktMetaReg s₂ s₆)
    (hm3 : Memory.Modifies L.blkReg s₆ s₇)
    (hm4 : Memory.Modifies (L.hdrReg ∪ L.tailRingReg) s₇ t)
    (hbt : L.rdBlkTag s₇.mem (bp₁.actBlk b) = 1)
    (hbm2 : L.rdBlkMeta2 s₇.mem (bp₁.actBlk b) = bp₁.q b)
    (hb_ne : ∀ Q < L.maxBlks, Q ≠ bp₁.actBlk b →
      L.rdBlkTag s₇.mem Q = L.rdBlkTag s₆.mem Q ∧ L.rdBlkMeta2 s₇.mem Q = L.rdBlkMeta2 s₆.mem Q)
    (hb_other : ∀ Q < L.maxBlks,
      L.rdBlkMeta1 s₇.mem Q = L.rdBlkMeta1 s₆.mem Q ∧
      L.rdUnresStack s₇.mem Q = L.rdUnresStack s₆.mem Q) :
    let bp' := BlockPoolState.promoteCommitState bp₁ b
    (∀ P ≤ bp'.bFull, L.rdBlkTag t.mem P = bp'.blkTag P ∧
      (P < bp'.bFull → L.rdBlkMeta1 t.mem P = bp'.blkMeta1 P) ∧
      L.rdBlkMeta2 t.mem P = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, L.rdUnresStack t.mem i = bp'.unresStack i) := by
  have hd := hval.disj_pairs
  have hfr2 : L.inFrontier s₂.frontier := hs2_f ▸ hfr
  have hbf_lt : bp₁.bFull < L.maxBlks := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  obtain ⟨_, _, _, _, hblk_t⟩ :=
    promoteCommit_rd_frames hval hfr hs2_f hs6_f hs7_f hm1 hm2 hm3 hm4
  have h_s6 : ∀ {idx : ℕ}, idx < 4 * L.maxBlks →
      readPacked L.blkBase L.ptrBits L.w s₆.mem idx =
        readPacked L.blkBase L.ptrBits L.w s₁.mem idx := fun hidx =>
    (rdPacked_eq_of_modifies_disj hval hfr2 L.reg_sub_fp.2.2.2.2.1 hd.2.1.2.2.1 hidx hm2).trans
      (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.1 hd.2.2.1.2.1 hidx hm1)
  refine ⟨fun P hP => ?_, fun i hi => ?_⟩
  · have hP_max : P < L.maxBlks := lt_of_le_of_lt hP hbf_lt
    obtain ⟨ht_f, hm1_f, hm2_f, _⟩ := hblk_t P hP_max
    refine ⟨?_, fun hPl => ?_, ?_⟩
    · rw [ht_f]
      simp only [BlockPoolState.promoteCommitState, BlockPoolState.freeTb]
      by_cases he : P = bp₁.actBlk b
      · rw [he, Function.update_self]
        exact hbt
      · rw [Function.update_of_ne he, (hb_ne P hP_max he).1, BlockPoolLayout.rdBlkTag,
          h_s6 (by omega)]
        exact hrep.blkTag P hP
    · rw [hm1_f, (hb_other P hP_max).1, BlockPoolLayout.rdBlkMeta1, h_s6 (by omega)]
      exact hrep.blkMeta1 P hPl
    · rw [hm2_f]
      simp only [BlockPoolState.promoteCommitState, BlockPoolState.freeTb]
      by_cases he : P = bp₁.actBlk b
      · rw [he, Function.update_self]
        exact hbm2
      · rw [Function.update_of_ne he, (hb_ne P hP_max he).2, BlockPoolLayout.rdBlkMeta2,
          h_s6 (by omega)]
        exact hrep.blkMeta2 P hP
  · have hi_max : i < L.maxBlks := lt_of_lt_of_le hi (hcv.unresLen_le_bFull.trans hbf_lt.le)
    rw [(hblk_t i hi_max).2.2.2, (hb_other i hi_max).2, BlockPoolLayout.rdUnresStack,
      h_s6 (by omega)]
    exact hrep.unresStack i hi

private theorem promoteCommit_setup_bounds {w b : ℕ} {L : BlockPoolLayout}
    {bp₁ : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w)
    (hrep : BlockPoolRep L bp₁ s₀.mem) (hcv : bp₁.CoreValid) (hb : b < L.M)
    (hcK : bp₁.actCode b = L.K) (hq : bp₁.q b < L.maxSlabs) :
    bp₁.actBlk b < L.maxBlks ∧ bp₁.blkMeta2 (bp₁.actBlk b) < 8 * L.M ∧
      bp₁.freeTbTop < 8 * L.M ∧ bp₁.r b - L.K < 2 ^ L.ptrBits ∧
      bp₁.q b + 1 < 2 ^ L.ptrBits ∧ bp₁.actBlk b < 2 ^ L.ptrBits := by
  have hpb := ptr_bounds hval
  have hK := hrep.K_eq
  have hK_pos := hval.K_pos
  have hb_bp : b < bp₁.M := hrep.M_eq ▸ hb
  obtain ⟨hP_lt, hP_tag2, _⟩ := hcv.act_fwd b hb_bp (by omega)
  have hP_max : bp₁.actBlk b < L.maxBlks :=
    hP_lt.trans (hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt))
  have htb_lt : bp₁.blkMeta2 (bp₁.actBlk b) < 8 * L.M :=
    hrep.M_eq ▸ (hcv.tbAlloc.tb_fwd _ hP_lt.le (Or.inr hP_tag2)).1.trans_le
      hcv.tbAlloc.tbHighWater_le_max
  have hft_lt : bp₁.freeTbTop < 8 * L.M :=
    hrep.M_eq ▸ hcv.freeTb_push_lt hP_lt.le (Or.inr hP_tag2)
  have hr_ptr : bp₁.r b - L.K < 2 ^ L.ptrBits :=
    ((Nat.sub_le _ _).trans_lt (hK ▸ (hcv.bkt_bounds b hb_bp).2.1)).trans_le hpb.2.2.1
  have hq_ptr : bp₁.q b + 1 < 2 ^ L.ptrBits :=
    Nat.lt_of_le_of_lt (by omega : bp₁.q b + 1 ≤ L.maxSlabs) hpb.2.2.2.2.2.1
  exact ⟨hP_max, htb_lt, hft_lt, hr_ptr, hq_ptr, hP_max.trans_le hpb.2.2.2.2.2.2.1⟩

private theorem promoteCommit_rep_assemble {w b : ℕ} {L : BlockPoolLayout} {bp₁ : BlockPoolState}
    {s₁ s₂ s₆ s₇ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₁.frontier)
    (hrep : BlockPoolRep L bp₁ s₁.mem) (hcv : bp₁.CoreValid) (hb : b < L.M)
    (hcK : bp₁.actCode b = L.K) (hq : bp₁.q b < L.maxSlabs)
    (hs2_f : s₂.frontier = s₁.frontier) (hs6_f : s₆.frontier = s₂.frontier)
    (hs7_f : s₇.frontier = s₆.frontier)
    (hm1 : Memory.Modifies L.slabOfReg s₁ s₂) (hm2 : Memory.Modifies L.bktMetaReg s₂ s₆)
    (hm3 : Memory.Modifies L.blkReg s₆ s₇)
    (hm4 : Memory.Modifies (L.hdrReg ∪ L.tailRingReg) s₇ t)
    (hsl : L.rdSlabOf s₂.mem b (bp₁.q b) = bp₁.actBlk b)
    (hsl_ne : ∀ b' < L.M, ∀ vp < L.maxSlabs, (b' ≠ b ∨ vp ≠ bp₁.q b) →
      L.rdSlabOf s₂.mem b' vp = L.rdSlabOf s₁.mem b' vp)
    (hbm0 : L.rdBktMeta s₆.mem (L.bktStride * b + 0) = bp₁.q b + 1)
    (hbm1 : L.rdBktMeta s₆.mem (L.bktStride * b + 1) = bp₁.r b - L.K)
    (hbm2 : L.rdBktMeta s₆.mem (L.bktStride * b + 2) = (bp₁.head b + L.K) % (6 * L.K))
    (hbm3 : L.rdBktMeta s₆.mem (L.bktStride * b + 3) = 0)
    (hbm_ne : ∀ b' < L.M, ∀ j < 5, (b' ≠ b ∨ 4 ≤ j) →
      L.rdBktMeta s₆.mem (L.bktStride * b' + j) = L.rdBktMeta s₂.mem (L.bktStride * b' + j))
    (hbt : L.rdBlkTag s₇.mem (bp₁.actBlk b) = 1)
    (hbm2_P : L.rdBlkMeta2 s₇.mem (bp₁.actBlk b) = bp₁.q b)
    (hb_ne : ∀ Q < L.maxBlks, Q ≠ bp₁.actBlk b →
      L.rdBlkTag s₇.mem Q = L.rdBlkTag s₆.mem Q ∧ L.rdBlkMeta2 s₇.mem Q = L.rdBlkMeta2 s₆.mem Q)
    (hb_oth : ∀ Q < L.maxBlks,
      L.rdBlkMeta1 s₇.mem Q = L.rdBlkMeta1 s₆.mem Q ∧
      L.rdUnresStack s₇.mem Q = L.rdUnresStack s₆.mem Q)
    (ht3 : t.mem (L.hdrBase + 3) = bp₁.freeTbTop + 1)
    (ht_ne : ∀ j < 8, j ≠ 3 → t.mem (L.hdrBase + j) = s₇.mem (L.hdrBase + j))
    (hft_eq : L.rdFreeTbStack t.mem bp₁.freeTbTop = bp₁.blkMeta2 (bp₁.actBlk b))
    (hft_ne : ∀ i < 8 * L.M, i ≠ bp₁.freeTbTop →
      L.rdFreeTbStack t.mem i = L.rdFreeTbStack s₇.mem i)
    (htr : ∀ b' < L.M, ∀ rk < 6 * L.K, L.rdTailRing t.mem b' rk = L.rdTailRing s₇.mem b' rk)
    (htbp : ∀ tb' < 8 * L.M, L.rdTbPhysBlk t.mem tb' = L.rdTbPhysBlk s₇.mem tb') :
    BlockPoolRep L (BlockPoolState.promoteCommitState bp₁ b) t.mem := by
  have hh := promoteCommit_rep_hdr_ft hval hfr hrep hcv hs2_f hs6_f hm1 hm2 hm3 ht3 ht_ne
    hft_eq hft_ne htbp
  have hbk := promoteCommit_rep_blk hval hfr hrep hcv hs2_f hs6_f hs7_f hm1 hm2 hm3 hm4
    hbt hbm2_P hb_ne hb_oth
  have hto := promoteCommit_rep_tailOwner hval hfr hrep hcv hcK hs2_f hs6_f hs7_f hm1 hm2 hm3 hm4
  have heq := promoteCommit_rep_bkt_eq hval hfr hrep hb hcK hq hs2_f hs6_f hs7_f
    hm1 hm2 hm3 hm4 hsl hsl_ne hbm0 hbm1 hbm2 hbm3 htr
  have hne (b' : ℕ) (hb' : b' < L.M) (he : b' ≠ b) :=
    promoteCommit_rep_bkt_ne hval hfr hrep hcv hb' he hs2_f hs6_f hs7_f
      hm1 hm2 hm3 hm4 hsl_ne hbm_ne htr
  exact
    { M_eq := hrep.M_eq, K_eq := hrep.K_eq, maxSlabs_eq := hrep.maxSlabs_eq
      nSide_lt := hrep.nSide_lt, nSide_fits := hrep.nSide_fits
      hdr_nSide := hh.1.1, hdr_unresLen := hh.1.2.1, hdr_tbHighWater := hh.1.2.2.1
      hdr_freeTbTop := hh.1.2.2.2.1, hdr_topSwapAct := hh.1.2.2.2.2.1
      hdr_topSwapSrc := hh.1.2.2.2.2.2.1, hdr_topSwapDst := hh.1.2.2.2.2.2.2.1
      hdr_topSwapCur := hh.1.2.2.2.2.2.2.2
      bkt_q := fun b' hb' => if he : b' = b then he ▸ heq.1 else (hne b' hb' he).1
      bkt_r := fun b' hb' => if he : b' = b then he ▸ heq.2.1 else (hne b' hb' he).2.1
      bkt_head := fun b' hb' => if he : b' = b then he ▸ heq.2.2.1 else (hne b' hb' he).2.2.1
      bkt_actCode := fun b' hb' =>
        if he : b' = b then he ▸ heq.2.2.2.1 else (hne b' hb' he).2.2.2.1
      bkt_actBlk := fun b' hb' =>
        if he : b' = b then he ▸ heq.2.2.2.2.1 else (hne b' hb' he).2.2.2.2.1
      bkt_slabOf := fun b' hb' =>
        if he : b' = b then he ▸ heq.2.2.2.2.2.1 else (hne b' hb' he).2.2.2.2.2.1
      bkt_tailRing := fun b' hb' =>
        if he : b' = b then he ▸ heq.2.2.2.2.2.2 else (hne b' hb' he).2.2.2.2.2.2
      blkTag := fun P hP => (hbk.1 P hP).1, blkMeta1 := fun P hP => (hbk.1 P hP.le).2.1 hP
      blkMeta2 := fun P hP => (hbk.1 P hP).2.2, unresStack := hbk.2
      freeTbStack := hh.2.1, tbPhysBlk := hh.2.2
      tailOwnerBkt := fun idx hl => (hto idx hl).1, tailOwnerRing := fun idx hl => (hto idx hl).2 }

private theorem promoteCommitProg_framedTriple {w b : ℕ} {L : BlockPoolLayout}
    {bp₁ : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp₁ s₀.mem) (hcv : bp₁.CoreValid)
    (hb : b < L.M) (hcK : bp₁.actCode b = L.K) (hq : bp₁.q b < L.maxSlabs) :
    let prog := promoteCommitProg (L, (b, (bp₁.r b, (bp₁.head b,
      (bp₁.actBlk b, bp₁.blkMeta2 (bp₁.actBlk b))))))
    Memory.FramedTriple w s₀ prog 36
      (L.hdrReg ∪ L.bktMetaReg ∪ L.slabOfReg ∪ L.blkReg ∪ L.tailRingReg) fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (BlockPoolState.promoteCommitState bp₁ b) t.mem ∧
      L.BktMetaOtherFrame s₀.mem t.mem := by
  have hd := hval.disj_pairs
  obtain ⟨hP_max, htb_lt, hft_lt, hr_ptr, hq_ptr, hP_ptr⟩ :=
    promoteCommit_setup_bounds hval hrep hcv hb hcK hq
  have hrd := (hrep.bkt_q b hb) ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by omega))
  unfold promoteCommitProg
  dsimp only
  refine (show Memory.FramedTriple w s₀ _ (2 + (4 + (16 + (8 + 6))))
    (L.hdrReg ∪ L.bktMetaReg ∪ L.slabOfReg ∪ L.blkReg ∪ L.tailRingReg) _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call_eq hrd (Set.empty_subset _) ?_
  have hw1 := ft_wrSlabOf hval hwf hfr (BlockPoolLayout.slabOf_idx_lt hb hq) hP_ptr
  refine Memory.FramedTriple.call hw1
    (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left))
    fun _ s2 ⟨_, f2, hw2, hsl, hsl_ne⟩ hm1 => ?_
  have hfr2 : L.inFrontier s2.frontier := f2 ▸ hfr
  have hsl_ne' : ∀ b' < L.M, ∀ vp < L.maxSlabs, (b' ≠ b ∨ vp ≠ bp₁.q b) →
      L.rdSlabOf s2.mem b' vp = L.rdSlabOf s₀.mem b' vp := fun b' _ vp hvp hor =>
    hsl_ne _ (BlockPoolLayout.slabOf_idx_inj hvp hq hor)
  refine Memory.FramedTriple.call (promoteCommit_wrBkt4_ft hval hw2 hfr2 hb hr_ptr hq_ptr
      (hd_b := bp₁.head b))
    (Set.subset_union_right.trans (Set.subset_union_left.trans
      (Set.subset_union_left.trans Set.subset_union_left)))
    fun _ s6 ⟨_, f6, hw6, hbm0, hbm1, hbm2, hbm3, hbm_ne, hbmo⟩ hm2 => ?_
  have hfr6 : L.inFrontier s6.frontier := f6 ▸ hfr2
  refine Memory.FramedTriple.call (promoteCommit_wrBlk2_ft hval hw6 hfr6 hP_max
      ((Nat.lt_succ_self _).trans hq_ptr))
    (Set.subset_union_right.trans Set.subset_union_left)
    fun _ s7 ⟨_, f7, hw7, hbt, hbm2_P, hb_ne, hb_oth⟩ hm3 => ?_
  have hfr7 : L.inFrontier s7.frontier := f7 ▸ hfr6
  have hft_s7 : s7.mem (L.hdrBase + 3) = bp₁.freeTbTop :=
    ((hdr_eq_of_modifies_disj hfr6 (by omega) hd.1.2.2.2.1.symm hm3).trans
      ((hdr_eq_of_modifies_disj hfr2 (by omega) hd.1.1.symm hm2).trans
        (hdr_eq_of_modifies_disj hfr (by omega) hd.1.2.1.symm hm1))).trans hrep.hdr_freeTbTop
  refine (hft_s7 ▸ freeTbProg_framedTriple hval hw7 hfr7 htb_lt (hft_s7 ▸ hft_lt)).weaken
    (Set.union_subset (Set.subset_union_left.trans (Set.subset_union_left.trans
      (Set.subset_union_left.trans Set.subset_union_left))) Set.subset_union_right)
    fun _ t ⟨_, f8, hwt, ht3, ht_ne, hft_eq, hft_ne, htr, htbp⟩ hm4 => ?_
  have hbmo_all : L.BktMetaOtherFrame s₀.mem t.mem :=
    ((BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr hd.2.1.1.symm hm1).trans
      hbmo).trans ((BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr6 hd.2.1.2.2.1.symm
        hm3).trans (BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr7
        (Disjoint.union_left hd.1.1 hd.2.1.2.1.symm) hm4))
  exact ⟨rfl, f8.trans (f7.trans (f6.trans f2)), hwt,
    promoteCommit_rep_assemble hval hfr hrep hcv hb hcK hq f2 f6 f7 hm1 hm2 hm3 hm4
      hsl hsl_ne' hbm0 hbm1 hbm2 hbm3 hbm_ne hbt hbm2_P hb_ne hb_oth ht3 ht_ne hft_eq hft_ne
      htr htbp, hbmo_all⟩

private def PromoteCommitMetaPre (w : ℕ) :
    BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.State → Prop
  | (L, (b, (r_b, (hd_b, (P_act, tb))))), s =>
    ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧ bp.CoreValid ∧
      b < L.M ∧ bp.actCode b = L.K ∧ bp.q b < L.maxSlabs ∧ L.K ≤ bp.r b ∧
      r_b = bp.r b ∧ hd_b = bp.head b ∧ P_act = bp.actBlk b ∧
      tb = bp.blkMeta2 (bp.actBlk b)

private theorem promoteCommit_pre_freeTb_aux {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s)
    (hfr : L.inFrontier s.frontier) (hrep : BlockPoolRep L bp s.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hcK : bp.actCode b = L.K) (hq : bp.q b < L.maxSlabs) :
    let s1 := (Memory.spec 0).clientState s
      (wrSlabOfIdxProg (L, (b * L.maxSlabs + bp.q b, bp.actBlk b)))
    let s2 := (Memory.spec 0).clientState s1
      (promoteCommitBkt4Prog (L, (b, (bp.q b, (bp.r b, bp.head b)))))
    let s3 := (Memory.spec 0).clientState s2
      (promoteCommitBlk2Prog (L, (bp.actBlk b, bp.q b)))
    L.inFrontier s3.frontier ∧ s3.mem (L.hdrBase + 3) = bp.freeTbTop := by
  have hd := hval.disj_pairs
  obtain ⟨hP_max, _, _, hr_ptr, hq_ptr, hP_ptr⟩ :=
    promoteCommit_setup_bounds hval hrep hcv hb hcK hq
  let s1 := (Memory.spec 0).clientState s
    (wrSlabOfIdxProg (L, (b * L.maxSlabs + bp.q b, bp.actBlk b)))
  let s2 := (Memory.spec 0).clientState s1
    (promoteCommitBkt4Prog (L, (b, (bp.q b, (bp.r b, bp.head b)))))
  obtain ⟨_, _, hm1, _, f1, hw1, _⟩ := framedTriple_iff_realization.mp
    (ft_wrSlabOf hval hwf hfr (BlockPoolLayout.slabOf_idx_lt hb hq) hP_ptr)
  have hfr1 : L.inFrontier s1.frontier := f1 ▸ hfr
  obtain ⟨_, _, hm2, _, f2, hw2, _⟩ := framedTriple_iff_realization.mp
    (promoteCommit_wrBkt4_ft hval hw1 hfr1 hb hr_ptr hq_ptr (hd_b := bp.head b))
  have hfr2 : L.inFrontier s2.frontier := f2 ▸ hfr1
  obtain ⟨_, _, hm3, _, f3, _⟩ := framedTriple_iff_realization.mp
    (promoteCommit_wrBlk2_ft hval hw2 hfr2 hP_max ((Nat.lt_succ_self _).trans hq_ptr))
  refine ⟨f3 ▸ hfr2, ?_⟩
  rw [hdr_eq_of_modifies_disj hfr2 (by omega) hd.1.2.2.2.1.symm hm3,
    hdr_eq_of_modifies_disj hfr1 (by omega) hd.1.1.symm hm2,
    hdr_eq_of_modifies_disj hfr (by omega) hd.1.2.1.symm hm1]
  exact hrep.hdr_freeTbTop

private theorem realizesBounded_promoteCommit :
    RealizesBounded .exact promoteCommitProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := Unit)) PromoteCommitMetaPre (fun _ _ => 0) := by
  have hbm_r := realizesBounded_rdBktMeta
  have hsl_w := realizesBounded_wrSlabOfIdx
  have hbk4 := realizesBounded_promoteCommitBkt4
  have hbk2 := realizesBounded_promoteCommitBlk2
  have hftb := realizesBounded_freeTb
  realize
  all_goals
    rcases d with ⟨L, ⟨b, ⟨r_b, ⟨hd_b, ⟨P_act, tb⟩⟩⟩⟩⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hcK, hq, hKr, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨hP_max, htb_lt, hft_lt, hr_ptr, hq_ptr, hP_ptr⟩ :=
      promoteCommit_setup_bounds hval hrep hcv hb hcK hq
    have hq_mem : L.rdBktMeta s.mem (L.bktStride * b) = bp.q b := by
      simpa only [Nat.add_zero] using hrep.bkt_q b hb
    have hK_eq := hrep.K_eq
    have hr_lt : bp.r b < 6 * L.K := hK_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).2.1
    have hhd_lt : bp.head b < 6 * L.K := hK_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).2.2.1
    have := hval.bounds_for_omega
    have := promotes_bkt4_hd_lt hval hhd_lt
    have : 2 ^ L.ptrBits ≤ 2 ^ w :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (ptr_bounds hval).2.2.2.2.2.2.2.1
    have hsb_fit : Fits w (b * L.maxSlabs + bp.q b) :=
      (BlockPoolLayout.slabOf_idx_lt hb hq).trans hval.hfitSlabOf
    repeat rw [clientState_rdBktMetaProg] at *
    simp only [clientResult_rdBktMetaProg, hq_mem] at *
  all_goals first
    | exact hval | exact hb | exact hP_max | exact hKr | exact hr_lt | exact hq_ptr | exact hhd_lt
    | exact htb_lt
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 0) (by omega)
    | exact BlockPoolLayout.slabOf_idx_lt hb hq
    | exact hsb_fit
    | exact ((Nat.lt_succ_self _).trans hq_ptr)
    | (have hax := promoteCommit_pre_freeTb_aux hval hmem hfr hrep hcv hb hcK hq
       first | exact hax.1 | (rw [hax.2]
                              exact hft_lt))
    | (unfold Fits at *
       omega)

private def demoteEndTailProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (b, P_act)) => do
    unresPushProg (L, P_act)
    wrBktMetaProg (L, (L.bktStride * b + 3, 0))

private theorem demoteEndTailProg_framedTriple {w b P_act : ℕ} {L : BlockPoolLayout}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hP : P_act < L.maxBlks)
    (hu : s₀.mem (L.hdrBase + 1) < L.maxBlks) (hb : b < L.M) :
    let u := s₀.mem (L.hdrBase + 1)
    Memory.FramedTriple w s₀ (demoteEndTailProg (L, (b, P_act))) 18
      (L.hdrReg ∪ L.blkReg ∪ L.bktMetaReg) fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      t.mem (L.hdrBase + 1) = u + 1 ∧
      (∀ j < 8, j ≠ 1 → t.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j)) ∧
      L.rdBlkTag t.mem P_act = 0 ∧
      (∀ Q < L.maxBlks, Q ≠ P_act → L.rdBlkTag t.mem Q = L.rdBlkTag s₀.mem Q) ∧
      L.rdBlkMeta1 t.mem P_act = u ∧
      (∀ Q < L.maxBlks, Q ≠ P_act → L.rdBlkMeta1 t.mem Q = L.rdBlkMeta1 s₀.mem Q) ∧
      (∀ Q < L.maxBlks, L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 s₀.mem Q) ∧
      L.rdUnresStack t.mem u = P_act ∧
      (∀ i < L.maxBlks, i ≠ u → L.rdUnresStack t.mem i = L.rdUnresStack s₀.mem i) ∧
      L.rdBktMeta t.mem (L.bktStride * b + 3) = 0 ∧
      (∀ b' < L.M, ∀ j < 5, (b' ≠ b ∨ j ≠ 3) →
        L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta s₀.mem (L.bktStride * b' + j)) ∧
      L.BktMetaOtherFrame s₀.mem t.mem := by
  have hd := hval.disj_pairs
  have hw1 := unresPushProg_framedTriple hval hwf hfr hP hu
  unfold demoteEndTailProg
  dsimp only
  refine (show Memory.FramedTriple w s₀ _ (14 + 4) (L.hdrReg ∪ L.blkReg ∪ L.bktMetaReg)
    _ from ?_).mono (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call hw1 Set.subset_union_left
    fun _ s1 ⟨_, f1, hw1', h1u, h1_ne, h1t, h1t_ne, h1m1, h1m1_ne, h1m2, h1us, h1us_ne⟩ hm1 => ?_
  have hfr1 : L.inFrontier s1.frontier := f1 ▸ hfr
  have hw2 := ft_wrBktMeta hval hw1' hfr1 (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3)
    (by omega)) (Nat.two_pow_pos L.ptrBits)
  refine hw2.weaken Set.subset_union_right fun _ t ⟨_, f2, hwt, hbm3, hbm_ne⟩ hm2 => ?_
  have hbm_s1 (b' : ℕ) (hb' : b' < L.M) (j : ℕ) (hj : j < 5) :=
    rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.1
      (Disjoint.union_left hd.1.1 hd.2.1.2.2.1.symm)
      (BlockPoolLayout.bktMeta_idx_lt hval hb' hj) hm1
  have hhdr_t (j : ℕ) (hj : j < 8) := hdr_eq_of_modifies_disj hfr1 hj hd.1.1.symm hm2
  have hblk_t (idx : ℕ) (hidx : idx < 4 * L.maxBlks) :=
    rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.2.1 hd.2.1.2.2.1 hidx hm2
  refine ⟨rfl, f2.trans f1, hwt, (hhdr_t 1 (by omega)).trans h1u,
    fun j hj hne => (hhdr_t j hj).trans (h1_ne j hj hne),
    (hblk_t (4 * P_act + 0) (by omega)).trans h1t,
    fun Q hQ hne => (hblk_t (4 * Q + 0) (by omega)).trans (h1t_ne Q hQ hne),
    (hblk_t (4 * P_act + 1) (by omega)).trans h1m1,
    fun Q hQ hne => (hblk_t (4 * Q + 1) (by omega)).trans (h1m1_ne Q hQ hne),
    fun Q hQ => (hblk_t (4 * Q + 2) (by omega)).trans (h1m2 Q hQ),
    (hblk_t (4 * _ + 3) (by omega)).trans h1us,
    fun i hi hne => (hblk_t (4 * i + 3) (by omega)).trans (h1us_ne i hi hne),
    hbm3, fun b' hb' j hj hor => (hbm_ne _ (BlockPoolLayout.bktMeta_idx_inj hval (by omega) hj
      hor)).trans (hbm_s1 b' hb' j hj),
    (BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr
      (Disjoint.union_left hd.1.1 hd.2.1.2.2.1.symm) hm1).trans
      (bktMetaOtherFrame_of_bktMeta_slot hb (j := 3) (by omega) fun _ _ h => hbm_ne _ h)⟩

private theorem realizesBounded_demoteEndTail :
    RealizesBounded .exact demoteEndTailProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, P_act)) s => L.Valid w ∧ L.inFrontier s.frontier ∧
        P_act < L.maxBlks ∧ s.mem (L.hdrBase + 1) < L.maxBlks ∧ b < L.M)
      (fun _ _ => 0) := by
  have hup := realizesBounded_unresPush
  have hbm_w := realizesBounded_wrBktMeta
  realize
  all_goals
    rcases d with ⟨L, ⟨b, P_act⟩⟩
    dsimp only at *
    obtain ⟨hval, hfr, hP, hu, hb⟩ := h
    have := hval.bounds_for_omega
    have := ptr_bounds hval
    have hfr1 : L.inFrontier ((Memory.spec 0).clientState s (unresPushProg (L, P_act))).frontier :=
      (framedTriple_iff_realization.mp
        (unresPushProg_framedTriple hval hmem hfr hP hu)).2.2.2.2.1 ▸ hfr
  all_goals first
    | exact hval | exact hfr | exact hP | exact hu
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 3) (by omega)
    | (unfold Fits at *
       omega)

private def demoteStepProg : BlockPoolLayout × (ℕ × (ℕ × (ℕ × ℕ))) → Memory.Prog Unit
  | (L, (b, (c, (hd_b, P_act)))) => do
    let cur' := c - L.K - 1
    let tb ← rdBlkArrProg (L, 4 * P_act + 2)
    bindTailSlotProg (L, (b, ((hd_b + cur') % (6 * L.K), tb * L.K + cur')))
    if 1 < c - L.K then
      wrBktMetaProg (L, (L.bktStride * b + 3, c - 1))
    else
      demoteEndTailProg (L, (b, P_act))

private theorem demoteStep_not_live {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    (hval : L.Valid w) (hK : bp.K = L.K) (hcv : bp.CoreValid) (hb : b < bp.M)
    (hc_gt : L.K < bp.actCode b) :
    let P_act := bp.actBlk b
    let cur' := bp.actCode b - L.K - 1
    ¬ bp.LiveTail (bp.blkMeta2 P_act * L.K + cur') := by
  have hc0 : bp.actCode b ≠ 0 := (hval.K_pos.trans hc_gt).ne'
  obtain ⟨hP_lt, hP_tag, hP_m1⟩ := hcv.act_fwd b hb hc0
  have htb_P := (hcv.tbAlloc.tb_fwd (bp.actBlk b) hP_lt.le (Or.inr hP_tag)).2
  have hcur_eq : bp.actCur b = bp.actCode b - L.K := by
    rw [BlockPoolState.actCur_of_val rfl, ite_eq_right hc0, ite_eq_right (hK ▸ hc_gt).not_ge, hK]
  have hc_le : bp.actCode b ≤ 2 * L.K := hK ▸ (hcv.bkt_bounds b hb).2.2.2.1
  dsimp only
  intro hl
  dsimp only [BlockPoolState.LiveTail] at hl
  obtain ⟨b', hb', k', hk1, hk2, htr⟩ := hl
  have htf := hcv.tail_fwd b' hb' k' hk1 hk2
  dsimp only at htf
  rw [htr, hK] at htf
  set tIdx := bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - L.K - 1)
  have hdiv : tIdx / L.K = bp.blkMeta2 (bp.actBlk b) := by
    dsimp only [tIdx]
    rw [Nat.mul_comm _ L.K, Nat.mul_add_div hval.K_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod : tIdx % L.K = bp.actCode b - L.K - 1 := by
    dsimp only [tIdx]
    rw [Nat.mul_comm _ L.K, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hdiv, htb_P, hmod] at htf
  rcases htf.2.2.2.1 with ⟨ht0, _⟩ | ⟨_, _, hcur_le'⟩
  · omega
  · rw [hP_m1, hcur_eq] at hcur_le'
    omega

private theorem demoteStep_unres_lt {b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    (hK : bp.K = L.K) (hns : bp.nSide < L.maxBlks * L.K) (hcv : bp.CoreValid) (hb : b < bp.M)
    (hc0 : bp.actCode b ≠ 0) :
    bp.unresLen < L.maxBlks := by
  obtain ⟨hP_lt, hP_tag, _⟩ := hcv.act_fwd b hb hc0
  have hbf_lt := hcv.bFull_lt_maxBlks (hK ▸ hns)
  have hinj : Set.InjOn bp.unresStack (Finset.range bp.unresLen) := fun i hi j hj heq => by
    have hi' := (hcv.unres_fwd i (Finset.mem_range.mp hi)).2.2
    have hj' := (hcv.unres_fwd j (Finset.mem_range.mp hj)).2.2
    rw [← hi', heq, hj']
  have hsub : (Finset.range bp.unresLen).image bp.unresStack ⊆
      (Finset.range bp.bFull).erase (bp.actBlk b) := by
    intro P hP
    rcases Finset.mem_image.mp hP with ⟨i, hi, rfl⟩
    have huf := hcv.unres_fwd i (Finset.mem_range.mp hi)
    refine Finset.mem_erase.mpr ⟨fun he => ?_, Finset.mem_range.mpr huf.1⟩
    rw [he, hP_tag] at huf
    exact absurd huf.2.1 (by decide)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range,
    Finset.card_erase_of_mem (Finset.mem_range.mpr hP_lt), Finset.card_range] at hle
  exact lt_of_le_of_lt hle (lt_of_le_of_lt (Nat.sub_le _ _) hbf_lt)

private theorem demoteStep_setup_facts {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    (hval : L.Valid w) (hK : bp.K = L.K) (hM : bp.M = L.M)
    (hns : bp.nSide < L.maxBlks * L.K) (hcv : bp.CoreValid) (hb : b < L.M)
    (hc_gt : L.K < bp.actCode b) :
    let cur' := bp.actCode b - L.K - 1
    let P_act := bp.actBlk b
    let tb := bp.blkMeta2 P_act
    P_act < L.maxBlks ∧ tb < 8 * L.M ∧ cur' < L.K ∧ cur' < bp.r b ∧
      bp.r b < 6 * L.K ∧ bp.head b < 6 * L.K ∧ tb * L.K + cur' < 8 * L.M * L.K ∧
      bp.unresLen < L.maxBlks ∧ ¬ bp.LiveTail (tb * L.K + cur') ∧
      bp.blkTag P_act = 2 ∧ bp.tbPhysBlk tb = P_act ∧ bp.actCur b = bp.actCode b - L.K ∧
      bp.actCode b ≤ 2 * L.K := by
  have hb_bp : b < bp.M := hM ▸ hb
  obtain ⟨_, hr_lt, hhd_lt, hc_le, hcur_le⟩ := hcv.bkt_bounds b hb_bp
  have hc0 : bp.actCode b ≠ 0 := (hval.K_pos.trans hc_gt).ne'
  obtain ⟨hP_lt, hP_tag, _⟩ := hcv.act_fwd b hb_bp hc0
  obtain ⟨htb_lt, htb_P⟩ := hcv.tbAlloc.tb_fwd (bp.actBlk b) hP_lt.le (Or.inr hP_tag)
  have htb_8M : bp.blkMeta2 (bp.actBlk b) < 8 * L.M :=
    hM ▸ htb_lt.trans_le hcv.tbAlloc.tbHighWater_le_max
  have hbf_lt := hcv.bFull_lt_maxBlks (hK ▸ hns)
  have hc_le' : bp.actCode b ≤ 2 * L.K := hK ▸ hc_le
  have hcur_eq : bp.actCur b = bp.actCode b - L.K := by
    rw [BlockPoolState.actCur_of_val rfl, ite_eq_right hc0, ite_eq_right (hK ▸ hc_gt).not_ge, hK]
  have hlt_8MK : bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - L.K - 1) < 8 * L.M * L.K := by
    have hKpos := hval.K_pos
    have hmul := Nat.mul_le_mul_right L.K (Nat.succ_le_of_lt htb_8M)
    rw [Nat.succ_mul] at hmul
    omega
  exact ⟨hP_lt.trans hbf_lt, htb_8M, by omega, by omega, hK ▸ hr_lt, hK ▸ hhd_lt, hlt_8MK,
    demoteStep_unres_lt hK hns hcv hb_bp hc0, demoteStep_not_live hval hK hcv hb_bp hc_gt,
    hP_tag, htb_P, hcur_eq, hc_le'⟩

private theorem demoteStep_fields_basic {bp : BlockPoolState} {b : ℕ}
    (hK : 0 < bp.K) (hc_gt : bp.K < bp.actCode b) :
    let bp' := (bp.actStepOne b).1
    let cur' := bp.actCode b - bp.K - 1
    let rk' := (bp.head b + cur') % (6 * bp.K)
    let tIdx := bp.blkMeta2 (bp.actBlk b) * bp.K + cur'
    bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.r = bp.r ∧ bp'.head = bp.head ∧
    bp'.tailOwnerBkt = Function.update bp.tailOwnerBkt tIdx b ∧
    bp'.tailOwnerRing = Function.update bp.tailOwnerRing tIdx rk' ∧
    bp'.tailRing = Function.update bp.tailRing b (Function.update (bp.tailRing b) rk' tIdx) ∧
    (∀ b' ≠ b, bp'.actCode b' = bp.actCode b') ∧
    bp'.actCode b = (if 1 < bp.actCode b - bp.K then bp.actCode b - 1 else 0) := by
  unfold BlockPoolState.actStepOne
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  dsimp only [BlockPoolState.demoteStepBase, BlockPoolState.bindTailSlot]
  by_cases h1 : 1 < bp.actCode b - bp.K
  · rw [ite_eq_left h1]
    dsimp only [BlockPoolState.demoteStepBase, BlockPoolState.bindTailSlot]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => by simp [h], by simp [h1]⟩
  · rw [ite_eq_right h1]
    dsimp only [BlockPoolState.demoteStepBase, BlockPoolState.bindTailSlot,
      BlockPoolState.unresPush]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => by simp [h], by simp [h1]⟩

private theorem demoteStep_liveTail {w b idx : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    (hval : L.Valid w) (hK : bp.K = L.K) (hM : bp.M = L.M)
    (hns : bp.nSide < L.maxBlks * L.K) (hcv : bp.CoreValid) (hb : b < L.M)
    (hc_gt : L.K < bp.actCode b)
    (hi : idx ≠ bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - L.K - 1))
    (hl : (bp.actStepOne b).1.LiveTail idx) :
    bp.LiveTail idx := by
  have hs := demoteStep_setup_facts hval hK hM hns hcv hb hc_gt
  have hfb := demoteStep_fields_basic hcv.K_pos (hK ▸ hc_gt)
  obtain ⟨b', hb', k', hk1, hk2, htr⟩ := hl
  have hrk_lt : k' < bp.r b' := hfb.2.2.1 ▸ hk2
  have hb'_M : b' < bp.M := hfb.1 ▸ hb'
  have hne_pair : b' ≠ b ∨ (bp.head b' + k') % (6 * L.K) ≠
      (bp.head b + (bp.actCode b - L.K - 1)) % (6 * L.K) := by
    by_cases he : b' = b
    · subst he
      right
      have hkr' : k' ≠ bp.actCode b' - L.K - 1 := fun hkc => hi (by
        rw [← htr, hfb.2.2.2.2.2.2.1, hfb.2.2.2.1, hfb.2.1, hK, hkc, Function.update_self,
          Function.update_self])
      exact circOffset_inj (hrk_lt.trans (hK ▸ (hcv.bkt_bounds b' hb'_M).2.1))
        (hs.2.2.1.trans (by omega)) hkr'
    · exact Or.inl he
  have hk_ge : bp.actCur b' ≤ k' := by
    by_cases he : b' = b
    · subst he
      have hcur' : (bp.actStepOne b').1.actCur b' =
          if 1 < bp.actCode b' - L.K then bp.actCode b' - L.K - 1 else 0 := by
        rw [BlockPoolState.actCur_of_val rfl, hfb.2.2.2.2.2.2.2.2, hfb.2.1, hK]
        by_cases h1 : 1 < bp.actCode b' - L.K
        · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega : bp.actCode b' - 1 ≠ 0),
            ite_eq_right (by omega : ¬ bp.actCode b' - 1 ≤ L.K)]
          omega
        · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left rfl]
      rw [hcur'] at hk1
      have hne_c : k' ≠ bp.actCode b' - L.K - 1 := fun hkc =>
        hne_pair.elim (fun h => h rfl) (fun h => h (by rw [hkc]))
      rw [hs.2.2.2.2.2.2.2.2.2.2.2.1]
      split_ifs at hk1 <;> omega
    · rw [BlockPoolState.actCur_of_eq hfb.2.1 (hfb.2.2.2.2.2.2.2.1 b' he)] at hk1
      exact hk1
  have htr_old : bp.tailRing b' ((bp.head b' + k') % (6 * bp.K)) = idx := by
    rw [← htr, hfb.2.2.2.1, hfb.2.1, hfb.2.2.2.2.2.2.1]
    rcases hne_pair with hne_b | hne_rk
    · rw [Function.update_of_ne hne_b]
    · rw [← hK] at hne_rk
      by_cases he : b' = b
      · subst he
        rw [Function.update_self, Function.update_of_ne hne_rk]
      · rw [Function.update_of_ne he]
  exact ⟨b', hb'_M, k', hk_ge, hrk_lt, htr_old⟩

private theorem demoteStep_rep_tailOwner {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hb : b < L.M)
    (hc_gt : L.K < bp.actCode b) (f1 : s₁.frontier = s₀.frontier)
    (hm2 : Memory.Modifies (L.hdrReg ∪ L.blkReg ∪ L.bktMetaReg) s₁ t)
    (htob_new : L.rdTailOwnerBkt s₁.mem (bp.blkMeta2 (bp.actBlk b) * L.K +
      (bp.actCode b - L.K - 1)) = b)
    (htor_new : L.rdTailOwnerRing s₁.mem (bp.blkMeta2 (bp.actBlk b) * L.K +
      (bp.actCode b - L.K - 1)) = (bp.head b + (bp.actCode b - L.K - 1)) % (6 * L.K))
    (hto_ne : ∀ idx' ≠ bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - L.K - 1),
      idx' < 8 * L.M * L.K →
      L.rdTailOwnerBkt s₁.mem idx' = L.rdTailOwnerBkt s₀.mem idx' ∧
      L.rdTailOwnerRing s₁.mem idx' = L.rdTailOwnerRing s₀.mem idx') :
    let bp' := (bp.actStepOne b).1
    ∀ idx, bp'.LiveTail idx →
      L.rdTailOwnerBkt t.mem idx = bp'.tailOwnerBkt idx ∧
      L.rdTailOwnerRing t.mem idx = bp'.tailOwnerRing idx := fun idx hl => by
  have hd := hval.disj_pairs
  have hK := hrep.K_eq
  have hfb := demoteStep_fields_basic hcv.K_pos (hK ▸ hc_gt)
  have hb_act : (bp.actStepOne b).1.CoreValid :=
    (hcv.actStepOne_spec.{0} (hrep.M_eq ▸ hb) (fun hcK => by omega)).1
  have hlt_to : 2 * idx + 1 < 16 * L.M * L.K :=
    lt_16MK_of_lt_8MK ((hb_act.liveTail_lt hl).trans_eq (by rw [hfb.1, hfb.2.1, hrep.M_eq, hK]))
  have hdisj : Disjoint (L.hdrReg ∪ L.blkReg ∪ L.bktMetaReg) L.tailOwnerReg :=
    Disjoint.union_left (Disjoint.union_left hd.1.2.2.2.2 hd.2.2.2.2) hd.2.1.2.2.2
  have hfr1 : L.inFrontier s₁.frontier := f1 ▸ hfr
  unfold BlockPoolLayout.rdTailOwnerBkt at htob_new ⊢
  unfold BlockPoolLayout.rdTailOwnerRing at htor_new ⊢
  rw [rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.2.2 hdisj (by omega) hm2,
    rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.2.2 hdisj (by omega) hm2,
    hfb.2.2.2.2.1, hfb.2.2.2.2.2.1, hK]
  set tIdx := bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - L.K - 1)
  by_cases hi : idx = tIdx
  · subst hi
    rw [htob_new, htor_new, Function.update_self, Function.update_self]
    exact ⟨rfl, rfl⟩
  · have hl_bp := demoteStep_liveTail hval hK hrep.M_eq hrep.nSide_lt hcv hb hc_gt hi hl
    have hidx_lt : idx < 8 * L.M * L.K := hrep.M_eq ▸ hK ▸ hcv.liveTail_lt hl_bp
    have hto := hto_ne idx hi hidx_lt
    unfold BlockPoolLayout.rdTailOwnerBkt BlockPoolLayout.rdTailOwnerRing at hto
    exact ⟨hto.1.trans ((hrep.tailOwnerBkt idx hl_bp).trans (Function.update_of_ne hi ..).symm),
      hto.2.trans ((hrep.tailOwnerRing idx hl_bp).trans (Function.update_of_ne hi ..).symm)⟩

private theorem demoteStep_actCur {L : BlockPoolLayout} {bp : BlockPoolState} {b b' : ℕ}
    (hK : bp.K = L.K) (hKpos : 0 < L.K) (hc_gt : L.K < bp.actCode b) :
    (bp.actStepOne b).1.actCur b' =
      if b' = b then (if 1 < bp.actCode b - L.K then bp.actCode b - L.K - 1 else 0)
      else bp.actCur b' := by
  have hfb := demoteStep_fields_basic (hK.symm ▸ hKpos) (hK ▸ hc_gt)
  by_cases he : b' = b
  · subst he
    rw [ite_eq_left rfl, BlockPoolState.actCur_of_val rfl, hfb.2.2.2.2.2.2.2.2, hfb.2.1, hK]
    by_cases h1 : 1 < bp.actCode b' - L.K
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega : bp.actCode b' - 1 ≠ 0),
        ite_eq_right (by omega : ¬ bp.actCode b' - 1 ≤ L.K)]
      omega
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left rfl]
  · rw [ite_eq_right he]
    exact BlockPoolState.actCur_of_eq hfb.2.1 (hfb.2.2.2.2.2.2.2.1 b' he)

private theorem demoteStep_rep_bkt_meta {w b b' : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hb : b < L.M) (hb' : b' < L.M)
    (hc_gt : L.K < bp.actCode b) (f1 : s₁.frontier = s₀.frontier)
    (hm1 : Memory.Modifies (L.tailRingReg ∪ L.tailOwnerReg) s₀ s₁)
    (hm2 : Memory.Modifies (L.hdrReg ∪ L.blkReg ∪ L.bktMetaReg) s₁ t)
    (hbm3 : L.rdBktMeta t.mem (L.bktStride * b + 3) =
      if 1 < bp.actCode b - L.K then bp.actCode b - 1 else 0)
    (hbm_ne : ∀ b'' < L.M, ∀ j < 5, (b'' ≠ b ∨ j ≠ 3) →
      L.rdBktMeta t.mem (L.bktStride * b'' + j) = L.rdBktMeta s₁.mem (L.bktStride * b'' + j)) :
    let s := L.bktStride * b'
    let bp' := (bp.actStepOne b).1
    L.rdBktMeta t.mem (s + 0) = bp'.q b' ∧ L.rdBktMeta t.mem (s + 1) = bp'.r b' ∧
    L.rdBktMeta t.mem (s + 2) = bp'.head b' ∧ L.rdBktMeta t.mem (s + 3) = bp'.actCode b' ∧
    (bp'.actCode b' ≠ 0 → L.rdBktMeta t.mem (s + 4) = bp'.actBlk b') ∧
    (∀ vp < bp'.q b', L.rdSlabOf t.mem b' vp = bp'.slabOf b' vp) := by
  have hd := hval.disj_pairs
  have hK := hrep.K_eq
  have hfb := demoteStep_fields_basic hcv.K_pos (hK ▸ hc_gt)
  have hfr1 : L.inFrontier s₁.frontier := f1 ▸ hfr
  have hqsh : (bp.actStepOne b).1.q = bp.q ∧ (bp.actStepOne b).1.slabOf = bp.slabOf ∧
      (bp.actStepOne b).1.actBlk = bp.actBlk := by
    unfold BlockPoolState.actStepOne
    rw [ite_eq_right (hval.K_pos.trans hc_gt).ne', ite_eq_right (hK ▸ hc_gt).not_ge]
    dsimp only [BlockPoolState.demoteStepBase, BlockPoolState.bindTailSlot]
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  have hbm_s1 (j : ℕ) (hj : j < 5) :
      L.rdBktMeta s₁.mem (L.bktStride * b' + j) = L.rdBktMeta s₀.mem (L.bktStride * b' + j) :=
    rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.1
      (Disjoint.union_left hd.2.1.2.1.symm hd.2.1.2.2.2.symm)
      (BlockPoolLayout.bktMeta_idx_lt hval hb' hj) hm1
  have hsl_t : ∀ vp < bp.q b', L.rdSlabOf t.mem b' vp = L.rdSlabOf s₀.mem b' vp := fun vp hvp => by
    have hlt := (hcv.bkt_bounds b' (hrep.M_eq ▸ hb')).1
    have hidx := BlockPoolLayout.slabOf_idx_lt hb' (hrep.maxSlabs_eq ▸ hvp.trans_le hlt)
    rw [BlockPoolLayout.rdSlabOf, rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.1
      (Disjoint.union_left (Disjoint.union_left hd.1.2.1 hd.2.2.1.2.1.symm) hd.2.1.1) hidx hm2]
    exact rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.1
      (Disjoint.union_left hd.2.2.1.1.symm hd.2.2.1.2.2.symm) hidx hm1
  refine ⟨?_, ?_, ?_, ?_, fun h => ?_, fun vp hvp => ?_⟩
  · rw [hbm_ne b' hb' 0 (by omega) (Or.inr (by omega)), hbm_s1 0 (by omega),
      hrep.bkt_q b' hb', hqsh.1]
  · rw [hbm_ne b' hb' 1 (by omega) (Or.inr (by omega)), hbm_s1 1 (by omega),
      hrep.bkt_r b' hb', hfb.2.2.1]
  · rw [hbm_ne b' hb' 2 (by omega) (Or.inr (by omega)), hbm_s1 2 (by omega),
      hrep.bkt_head b' hb', hfb.2.2.2.1]
  · by_cases he : b' = b
    · subst he
      rw [hbm3, hfb.2.2.2.2.2.2.2.2, hK]
    · rw [hbm_ne b' hb' 3 (by omega) (Or.inl he), hbm_s1 3 (by omega),
        hrep.bkt_actCode b' hb', hfb.2.2.2.2.2.2.2.1 b' he]
  · rw [hbm_ne b' hb' 4 (by omega) (Or.inr (by omega)), hbm_s1 4 (by omega), hqsh.2.2]
    by_cases he : b' = b
    · subst he
      exact hrep.bkt_actBlk b' hb' (hval.K_pos.trans hc_gt).ne'
    · rw [hfb.2.2.2.2.2.2.2.1 b' he] at h
      exact hrep.bkt_actBlk b' hb' h
  · rw [hqsh.2.1]
    exact (hsl_t vp (hqsh.1 ▸ hvp)).trans (hrep.bkt_slabOf b' hb' vp (hqsh.1 ▸ hvp))

private theorem demoteStep_rep_bkt_tail {w b b' : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hb : b < L.M) (hb' : b' < L.M)
    (hc_gt : L.K < bp.actCode b) (f1 : s₁.frontier = s₀.frontier)
    (hm2 : Memory.Modifies (L.hdrReg ∪ L.blkReg ∪ L.bktMetaReg) s₁ t)
    (htr_new : L.rdTailRing s₁.mem b ((bp.head b + (bp.actCode b - L.K - 1)) % (6 * L.K)) =
      bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - L.K - 1))
    (htr_ne : ∀ b'' < L.M, ∀ rk' < 6 * L.K,
      (b'' ≠ b ∨ rk' ≠ (bp.head b + (bp.actCode b - L.K - 1)) % (6 * L.K)) →
      L.rdTailRing s₁.mem b'' rk' = L.rdTailRing s₀.mem b'' rk') :
    ∀ k, (bp.actStepOne b).1.actCur b' ≤ k → k < (bp.actStepOne b).1.r b' →
      L.rdTailRing t.mem b' (((bp.actStepOne b).1.head b' + k) % (6 * L.K)) =
        (bp.actStepOne b).1.tailRing b' (((bp.actStepOne b).1.head b' + k) % (6 * L.K)) :=
    fun k hk1 hk2 => by
  have hd := hval.disj_pairs
  have hK := hrep.K_eq
  have hs := demoteStep_setup_facts hval hK hrep.M_eq hrep.nSide_lt hcv hb hc_gt
  have hfb := demoteStep_fields_basic hcv.K_pos (hK ▸ hc_gt)
  have hfr1 : L.inFrontier s₁.frontier := f1 ▸ hfr
  have hrk_lt : (bp.head b' + k) % (6 * L.K) < 6 * L.K :=
    Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos)
  have htr_t := rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.1
    (Disjoint.union_left (Disjoint.union_left hd.1.2.2.1 hd.2.2.2.1.1.symm) hd.2.1.2.1)
    (BlockPoolLayout.tailRing_idx_lt hb' hrk_lt) hm2
  rw [demoteStep_actCur hK hval.K_pos hc_gt] at hk1
  rw [hfb.2.2.2.1, BlockPoolLayout.rdTailRing, htr_t, ← BlockPoolLayout.rdTailRing,
    hfb.2.2.2.2.2.2.1]
  by_cases he : b' = b
  · subst he
    rw [ite_eq_left rfl] at hk1
    rw [hfb.2.2.1] at hk2
    rw [hK, Function.update_self]
    by_cases hkc : k = bp.actCode b' - L.K - 1
    · subst hkc
      rw [htr_new, Function.update_self]
    · have hne_rk := circOffset_inj (hd := bp.head b')
        (hk2.trans (hK ▸ (hcv.bkt_bounds b' (hrep.M_eq ▸ hb')).2.1))
        (hs.2.2.1.trans (by omega)) hkc
      have hk_ge : bp.actCur b' ≤ k := by
        rw [hs.2.2.2.2.2.2.2.2.2.2.2.1]
        split_ifs at hk1 <;> omega
      rw [htr_ne b' hb' _ hrk_lt (Or.inr hne_rk), Function.update_of_ne (hK ▸ hne_rk)]
      exact hrep.bkt_tailRing b' hb' k hk_ge hk2
  · rw [ite_eq_right he] at hk1
    rw [Function.update_of_ne he, htr_ne b' hb' _ hrk_lt (Or.inl he)]
    exact hrep.bkt_tailRing b' hb' k hk1 (hfb.2.2.1 ▸ hk2)

private theorem demoteStep_fields_extra {bp : BlockPoolState} {b : ℕ}
    (hK : 0 < bp.K) (hc_gt : bp.K < bp.actCode b) (hP_tag : bp.blkTag (bp.actBlk b) = 2) :
    let bp' := (bp.actStepOne b).1
    bp'.maxSlabs = bp.maxSlabs ∧ bp'.bFull = bp.bFull ∧
    bp'.tbHighWater = bp.tbHighWater ∧ bp'.freeTbTop = bp.freeTbTop ∧
    bp'.freeTbStack = bp.freeTbStack ∧ bp'.tbPhysBlk = bp.tbPhysBlk ∧
    bp'.blkMeta2 = bp.blkMeta2 ∧
    (∀ P, bp'.blkTag P = 0 ∨ bp'.blkTag P = 2 → bp.blkTag P = 0 ∨ bp.blkTag P = 2) := by
  have hc0 : bp.actCode b ≠ 0 := (hK.trans hc_gt).ne'
  unfold BlockPoolState.actStepOne
  rw [ite_eq_right hc0, ite_eq_right hc_gt.not_ge]
  dsimp only [BlockPoolState.demoteStepBase, BlockPoolState.bindTailSlot,
    BlockPoolState.unresPush]
  by_cases h1 : 1 < bp.actCode b - bp.K
  · rw [ite_eq_left h1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
  · rw [ite_eq_right h1]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun P h => ?_⟩
    by_cases hP : P = bp.actBlk b
    · subst hP
      exact Or.inr hP_tag
    · dsimp only at h
      rw [Function.update_of_ne hP] at h
      exact h

private theorem demoteStep_rep_ft_tb {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hb : b < L.M)
    (hc_gt : L.K < bp.actCode b) (f1 : s₁.frontier = s₀.frontier)
    (hft1 : ∀ i < 8 * L.M, L.rdFreeTbStack s₁.mem i = L.rdFreeTbStack s₀.mem i ∧
      L.rdTbPhysBlk s₁.mem i = L.rdTbPhysBlk s₀.mem i)
    (hm2 : Memory.Modifies (L.hdrReg ∪ L.blkReg ∪ L.bktMetaReg) s₁ t) :
    let bp' := (bp.actStepOne b).1
    bp'.M = L.M ∧ bp'.K = L.K ∧ bp'.maxSlabs = L.maxSlabs ∧
    bp'.nSide < L.maxBlks * L.K ∧ Fits L.w bp'.nSide ∧ bp'.bFull = bp.bFull ∧
    bp'.tbHighWater = bp.tbHighWater ∧ bp'.freeTbTop = bp.freeTbTop ∧
    (∀ i < bp'.freeTbTop, L.rdFreeTbStack t.mem i = bp'.freeTbStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      L.rdTbPhysBlk t.mem (bp'.blkMeta2 P) = bp'.tbPhysBlk (bp'.blkMeta2 P)) := by
  have hd := hval.disj_pairs
  have hK := hrep.K_eq
  have hs := demoteStep_setup_facts hval hK hrep.M_eq hrep.nSide_lt hcv hb hc_gt
  have hfb := demoteStep_fields_basic hcv.K_pos (hK ▸ hc_gt)
  have hfe := demoteStep_fields_extra hcv.K_pos (hK ▸ hc_gt) hs.2.2.2.2.2.2.2.2.2.1
  have hfr1 : L.inFrontier s₁.frontier := f1 ▸ hfr
  have hdisj_tr : Disjoint (L.hdrReg ∪ L.blkReg ∪ L.bktMetaReg) L.tailRingReg :=
    Disjoint.union_left (Disjoint.union_left hd.1.2.2.1 hd.2.2.2.1.1.symm) hd.2.1.2.1
  have hn : (bp.actStepOne b).1.nSide = bp.nSide :=
    (hcv.actStepOne_spec.{0} (hrep.M_eq ▸ hb)
      (fun hcK => False.elim (hc_gt.not_ge (hK ▸ hcK.le)))).2.1
  refine ⟨hfb.1.trans hrep.M_eq, hfb.2.1.trans hrep.K_eq, hfe.1.trans hrep.maxSlabs_eq,
    hn ▸ hrep.nSide_lt, hn ▸ hrep.nSide_fits, hfe.2.1, hfe.2.2.1, hfe.2.2.2.1,
    fun i hi => ?_, fun P hP htag => ?_⟩
  · have hi_lt : i < 8 * L.M := hrep.M_eq ▸ (hfe.2.2.2.1 ▸ hi).trans_le hcv.freeTbTop_le_max
    have ht_eq := rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.1 hdisj_tr
      (BlockPoolLayout.tb_idx_lt hi_lt).1 hm2
    have hft_i := hft1 i hi_lt
    unfold BlockPoolLayout.rdFreeTbStack at hft_i ⊢
    rw [ht_eq, hft_i.1, hfe.2.2.2.2.1]
    exact hrep.freeTbStack i (hfe.2.2.2.1 ▸ hi)
  · have hP' : P ≤ bp.bFull := hfe.2.1 ▸ hP
    have hm2_lt : bp.blkMeta2 P < 8 * L.M :=
      hrep.M_eq ▸ (hcv.tbAlloc.tb_fwd P hP' (hfe.2.2.2.2.2.2.2 P htag)).1.trans_le
        hcv.tbAlloc.tbHighWater_le_max
    have ht_eq := rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.1 hdisj_tr
      (BlockPoolLayout.tb_idx_lt hm2_lt).2 hm2
    have hft_p := hft1 (bp.blkMeta2 P) hm2_lt
    rw [hfe.2.2.2.2.2.2.1, hfe.2.2.2.2.2.1]
    unfold BlockPoolLayout.rdTbPhysBlk at hft_p ⊢
    rw [ht_eq, hft_p.2]
    exact hrep.tbPhysBlk P hP' (hfe.2.2.2.2.2.2.2 P htag)

private theorem demoteStep_rep_mid_blk {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hb : b < L.M)
    (hc_gt : L.K < bp.actCode b) (hc1 : 1 < bp.actCode b - L.K)
    (f1 : s₁.frontier = s₀.frontier)
    (hm1 : Memory.Modifies (L.tailRingReg ∪ L.tailOwnerReg) s₀ s₁)
    (hm2 : Memory.Modifies L.bktMetaReg s₁ t) :
    let bp' := (bp.actStepOne b).1
    t.mem (L.hdrBase + 0) = bp'.nSide ∧ t.mem (L.hdrBase + 1) = bp'.unresLen ∧
    t.mem (L.hdrBase + 2) = bp'.tbHighWater ∧ t.mem (L.hdrBase + 3) = bp'.freeTbTop ∧
    t.mem (L.hdrBase + 4) = bp'.topSwapAct ∧ t.mem (L.hdrBase + 5) = bp'.topSwapSrc ∧
    t.mem (L.hdrBase + 6) = bp'.topSwapDst ∧ t.mem (L.hdrBase + 7) = bp'.topSwapCur ∧
    (∀ P ≤ bp'.bFull, L.rdBlkTag t.mem P = bp'.blkTag P ∧
      (P < bp'.bFull → L.rdBlkMeta1 t.mem P = bp'.blkMeta1 P) ∧
      L.rdBlkMeta2 t.mem P = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, L.rdUnresStack t.mem i = bp'.unresStack i) := by
  have hd := hval.disj_pairs
  have hK := hrep.K_eq
  have hs := demoteStep_setup_facts hval hK hrep.M_eq hrep.nSide_lt hcv hb hc_gt
  have hbf := hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  have hfr1 : L.inFrontier s₁.frontier := f1 ▸ hfr
  have hm_eq : ∀ {j : ℕ}, j < 8 → t.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j) :=
    fun hj => (hdr_eq_of_modifies_disj hfr1 hj hd.1.1.symm hm2).trans
      (hdr_eq_of_modifies_disj hfr hj (Disjoint.union_left hd.1.2.2.1.symm
        hd.1.2.2.2.2.symm) hm1)
  have hdisj_bk : Disjoint (L.tailRingReg ∪ L.tailOwnerReg) L.blkReg :=
    Disjoint.union_left hd.2.2.2.1.1 hd.2.2.2.2.symm
  have hblk_eq : ∀ {idx : ℕ}, idx < 4 * L.maxBlks →
      readPacked L.blkBase L.ptrBits L.w t.mem idx =
        readPacked L.blkBase L.ptrBits L.w s₀.mem idx := fun hidx =>
    (rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.2.1 hd.2.1.2.2.1 hidx hm2).trans
      (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.1 hdisj_bk hidx hm1)
  unfold BlockPoolState.actStepOne
  rw [ite_eq_right (hval.K_pos.trans hc_gt).ne', ite_eq_right (hK ▸ hc_gt).not_ge,
    ite_eq_left (hK ▸ hc1)]
  dsimp only [BlockPoolState.demoteStepBase, BlockPoolState.bindTailSlot]
  refine ⟨(hm_eq (by omega)).trans hrep.hdr_nSide,
    (hm_eq (by omega)).trans hrep.hdr_unresLen,
    (hm_eq (by omega)).trans hrep.hdr_tbHighWater,
    (hm_eq (by omega)).trans hrep.hdr_freeTbTop,
    (hm_eq (by omega)).trans hrep.hdr_topSwapAct,
    (hm_eq (by omega)).trans hrep.hdr_topSwapSrc,
    (hm_eq (by omega)).trans hrep.hdr_topSwapDst,
    (hm_eq (by omega)).trans hrep.hdr_topSwapCur, fun P hP => ?_, fun i hi => ?_⟩
  · have hPm : P < L.maxBlks := hP.trans_lt hbf
    exact ⟨(hblk_eq (by omega)).trans (hrep.blkTag P hP),
      fun hPlt => (hblk_eq (by omega)).trans (hrep.blkMeta1 P hPlt),
      (hblk_eq (by omega)).trans (hrep.blkMeta2 P hP)⟩
  · have hu_lt := hs.2.2.2.2.2.2.2.1
    exact (hblk_eq (by omega)).trans (hrep.unresStack i hi)

private theorem demoteStep_rep_end_hdr {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hc_gt : L.K < bp.actCode b)
    (hc1 : ¬ 1 < bp.actCode b - L.K)
    (hm1 : Memory.Modifies (L.tailRingReg ∪ L.tailOwnerReg) s₀ s₁)
    (h1u : t.mem (L.hdrBase + 1) = s₁.mem (L.hdrBase + 1) + 1)
    (h1_ne : ∀ j < 8, j ≠ 1 → t.mem (L.hdrBase + j) = s₁.mem (L.hdrBase + j)) :
    let bp' := (bp.actStepOne b).1
    t.mem (L.hdrBase + 0) = bp'.nSide ∧ t.mem (L.hdrBase + 1) = bp'.unresLen ∧
    t.mem (L.hdrBase + 2) = bp'.tbHighWater ∧ t.mem (L.hdrBase + 3) = bp'.freeTbTop ∧
    t.mem (L.hdrBase + 4) = bp'.topSwapAct ∧ t.mem (L.hdrBase + 5) = bp'.topSwapSrc ∧
    t.mem (L.hdrBase + 6) = bp'.topSwapDst ∧ t.mem (L.hdrBase + 7) = bp'.topSwapCur := by
  have hd := hval.disj_pairs
  have hK := hrep.K_eq
  have hm_s1 : ∀ {j : ℕ}, j < 8 → s₁.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j) :=
    fun hj => hdr_eq_of_modifies_disj hfr hj (Disjoint.union_left hd.1.2.2.1.symm
      hd.1.2.2.2.2.symm) hm1
  unfold BlockPoolState.actStepOne
  rw [ite_eq_right (hval.K_pos.trans hc_gt).ne', ite_eq_right (hK ▸ hc_gt).not_ge,
    ite_eq_right (hK ▸ hc1)]
  dsimp only [BlockPoolState.demoteStepBase, BlockPoolState.bindTailSlot, BlockPoolState.unresPush]
  exact ⟨(h1_ne 0 (by omega) (by omega)).trans ((hm_s1 (by omega)).trans hrep.hdr_nSide),
    h1u.trans (congrArg (· + 1) ((hm_s1 (by omega)).trans hrep.hdr_unresLen)),
    (h1_ne 2 (by omega) (by omega)).trans ((hm_s1 (by omega)).trans hrep.hdr_tbHighWater),
    (h1_ne 3 (by omega) (by omega)).trans ((hm_s1 (by omega)).trans hrep.hdr_freeTbTop),
    (h1_ne 4 (by omega) (by omega)).trans ((hm_s1 (by omega)).trans hrep.hdr_topSwapAct),
    (h1_ne 5 (by omega) (by omega)).trans ((hm_s1 (by omega)).trans hrep.hdr_topSwapSrc),
    (h1_ne 6 (by omega) (by omega)).trans ((hm_s1 (by omega)).trans hrep.hdr_topSwapDst),
    (h1_ne 7 (by omega) (by omega)).trans ((hm_s1 (by omega)).trans hrep.hdr_topSwapCur)⟩

private theorem demoteStep_rep_end_blk {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hb : b < L.M)
    (hc_gt : L.K < bp.actCode b) (hc1 : ¬ 1 < bp.actCode b - L.K)
    (hm1 : Memory.Modifies (L.tailRingReg ∪ L.tailOwnerReg) s₀ s₁)
    (h1t : L.rdBlkTag t.mem (bp.actBlk b) = 0)
    (h1t_ne : ∀ Q < L.maxBlks, Q ≠ bp.actBlk b → L.rdBlkTag t.mem Q = L.rdBlkTag s₁.mem Q)
    (h1m1 : L.rdBlkMeta1 t.mem (bp.actBlk b) = s₁.mem (L.hdrBase + 1))
    (h1m1_ne : ∀ Q < L.maxBlks, Q ≠ bp.actBlk b →
      L.rdBlkMeta1 t.mem Q = L.rdBlkMeta1 s₁.mem Q)
    (h1m2 : ∀ Q < L.maxBlks, L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 s₁.mem Q)
    (h1us : L.rdUnresStack t.mem (s₁.mem (L.hdrBase + 1)) = bp.actBlk b)
    (h1us_ne : ∀ i < L.maxBlks, i ≠ s₁.mem (L.hdrBase + 1) →
      L.rdUnresStack t.mem i = L.rdUnresStack s₁.mem i) :
    let bp' := (bp.actStepOne b).1
    (∀ P ≤ bp'.bFull, L.rdBlkTag t.mem P = bp'.blkTag P ∧
      (P < bp'.bFull → L.rdBlkMeta1 t.mem P = bp'.blkMeta1 P) ∧
      L.rdBlkMeta2 t.mem P = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, L.rdUnresStack t.mem i = bp'.unresStack i) := by
  have hd := hval.disj_pairs
  have hK := hrep.K_eq
  have hs := demoteStep_setup_facts hval hK hrep.M_eq hrep.nSide_lt hcv hb hc_gt
  have hbf := hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  have hm_s1 : s₁.mem (L.hdrBase + 1) = s₀.mem (L.hdrBase + 1) :=
    hdr_eq_of_modifies_disj hfr (by omega) (Disjoint.union_left hd.1.2.2.1.symm
      hd.1.2.2.2.2.symm) hm1
  have hblk_s1 : ∀ {idx : ℕ}, idx < 4 * L.maxBlks →
      readPacked L.blkBase L.ptrBits L.w s₁.mem idx =
        readPacked L.blkBase L.ptrBits L.w s₀.mem idx := fun hidx =>
    rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.1
      (Disjoint.union_left hd.2.2.2.1.1 hd.2.2.2.2.symm) hidx hm1
  unfold BlockPoolState.actStepOne
  rw [ite_eq_right (hval.K_pos.trans hc_gt).ne', ite_eq_right (hK ▸ hc_gt).not_ge,
    ite_eq_right (hK ▸ hc1)]
  dsimp only [BlockPoolState.demoteStepBase, BlockPoolState.bindTailSlot, BlockPoolState.unresPush]
  refine ⟨fun P hP => ?_, fun i hi => ?_⟩
  · have hPm : P < L.maxBlks := hP.trans_lt hbf
    refine ⟨?_, fun hPlt => ?_,
      (h1m2 P hPm).trans ((hblk_s1 (by omega)).trans (hrep.blkMeta2 P hP))⟩
    · by_cases he : P = bp.actBlk b
      · subst he
        rw [h1t, Function.update_self]
      · rw [h1t_ne P hPm he, Function.update_of_ne he]
        exact (hblk_s1 (by omega)).trans (hrep.blkTag P hP)
    · by_cases he : P = bp.actBlk b
      · subst he
        rw [h1m1, hm_s1, hrep.hdr_unresLen, Function.update_self]
      · rw [h1m1_ne P hPm he, Function.update_of_ne he]
        exact (hblk_s1 (by omega)).trans (hrep.blkMeta1 P hPlt)
  · have him : i < L.maxBlks := hi.trans_le hs.2.2.2.2.2.2.2.1
    by_cases he : i = bp.unresLen
    · subst he
      have hus_eq : s₁.mem (L.hdrBase + 1) = bp.unresLen := hm_s1.trans hrep.hdr_unresLen
      rw [hus_eq] at h1us
      rw [h1us, Function.update_self]
    · have hne' : i ≠ s₁.mem (L.hdrBase + 1) := by rwa [hm_s1, hrep.hdr_unresLen]
      rw [h1us_ne i him hne', Function.update_of_ne he]
      exact (hblk_s1 (by omega)).trans (hrep.unresStack i (by omega))

private theorem demoteStep_rep_assemble {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hb : b < L.M)
    (hc_gt : L.K < bp.actCode b) (f1 : s₁.frontier = s₀.frontier)
    (hm1 : Memory.Modifies (L.tailRingReg ∪ L.tailOwnerReg) s₀ s₁)
    (hm2 : Memory.Modifies (L.hdrReg ∪ L.blkReg ∪ L.bktMetaReg) s₁ t)
    (htob_new : L.rdTailOwnerBkt s₁.mem (bp.blkMeta2 (bp.actBlk b) * L.K +
      (bp.actCode b - L.K - 1)) = b)
    (htor_new : L.rdTailOwnerRing s₁.mem (bp.blkMeta2 (bp.actBlk b) * L.K +
      (bp.actCode b - L.K - 1)) = (bp.head b + (bp.actCode b - L.K - 1)) % (6 * L.K))
    (hto_ne : ∀ idx' ≠ bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - L.K - 1),
      idx' < 8 * L.M * L.K →
      L.rdTailOwnerBkt s₁.mem idx' = L.rdTailOwnerBkt s₀.mem idx' ∧
      L.rdTailOwnerRing s₁.mem idx' = L.rdTailOwnerRing s₀.mem idx')
    (htr_new : L.rdTailRing s₁.mem b ((bp.head b + (bp.actCode b - L.K - 1)) % (6 * L.K)) =
      bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - L.K - 1))
    (htr_ne : ∀ b'' < L.M, ∀ rk' < 6 * L.K,
      (b'' ≠ b ∨ rk' ≠ (bp.head b + (bp.actCode b - L.K - 1)) % (6 * L.K)) →
      L.rdTailRing s₁.mem b'' rk' = L.rdTailRing s₀.mem b'' rk')
    (hft1 : ∀ i < 8 * L.M, L.rdFreeTbStack s₁.mem i = L.rdFreeTbStack s₀.mem i ∧
      L.rdTbPhysBlk s₁.mem i = L.rdTbPhysBlk s₀.mem i)
    (hbm3 : L.rdBktMeta t.mem (L.bktStride * b + 3) =
      if 1 < bp.actCode b - L.K then bp.actCode b - 1 else 0)
    (hbm_ne : ∀ b'' < L.M, ∀ j < 5, (b'' ≠ b ∨ j ≠ 3) →
      L.rdBktMeta t.mem (L.bktStride * b'' + j) = L.rdBktMeta s₁.mem (L.bktStride * b'' + j))
    (hhdr : t.mem (L.hdrBase + 0) = (bp.actStepOne b).1.nSide ∧
      t.mem (L.hdrBase + 1) = (bp.actStepOne b).1.unresLen ∧
      t.mem (L.hdrBase + 2) = (bp.actStepOne b).1.tbHighWater ∧
      t.mem (L.hdrBase + 3) = (bp.actStepOne b).1.freeTbTop ∧
      t.mem (L.hdrBase + 4) = (bp.actStepOne b).1.topSwapAct ∧
      t.mem (L.hdrBase + 5) = (bp.actStepOne b).1.topSwapSrc ∧
      t.mem (L.hdrBase + 6) = (bp.actStepOne b).1.topSwapDst ∧
      t.mem (L.hdrBase + 7) = (bp.actStepOne b).1.topSwapCur)
    (hblk : (∀ P ≤ (bp.actStepOne b).1.bFull,
        L.rdBlkTag t.mem P = (bp.actStepOne b).1.blkTag P ∧
        (P < (bp.actStepOne b).1.bFull →
          L.rdBlkMeta1 t.mem P = (bp.actStepOne b).1.blkMeta1 P) ∧
        L.rdBlkMeta2 t.mem P = (bp.actStepOne b).1.blkMeta2 P) ∧
      ∀ i < (bp.actStepOne b).1.unresLen,
        L.rdUnresStack t.mem i = (bp.actStepOne b).1.unresStack i) :
    BlockPoolRep L (bp.actStepOne b).1 t.mem :=
  have hftb := demoteStep_rep_ft_tb hval hfr hrep hcv hb hc_gt f1 hft1 hm2
  have hbm := fun _ hb' =>
    demoteStep_rep_bkt_meta hval hfr hrep hcv hb hb' hc_gt f1 hm1 hm2 hbm3 hbm_ne
  have hto := demoteStep_rep_tailOwner hval hfr hrep hcv hb hc_gt f1 hm2 htob_new htor_new hto_ne
  { M_eq := hftb.1, K_eq := hftb.2.1, maxSlabs_eq := hftb.2.2.1
    nSide_lt := hftb.2.2.2.1, nSide_fits := hftb.2.2.2.2.1
    hdr_nSide := hhdr.1, hdr_unresLen := hhdr.2.1, hdr_tbHighWater := hhdr.2.2.1
    hdr_freeTbTop := hhdr.2.2.2.1, hdr_topSwapAct := hhdr.2.2.2.2.1
    hdr_topSwapSrc := hhdr.2.2.2.2.2.1, hdr_topSwapDst := hhdr.2.2.2.2.2.2.1
    hdr_topSwapCur := hhdr.2.2.2.2.2.2.2
    bkt_q := fun b' hb' => (hbm b' hb').1, bkt_r := fun b' hb' => (hbm b' hb').2.1
    bkt_head := fun b' hb' => (hbm b' hb').2.2.1, bkt_actCode := fun b' hb' => (hbm b' hb').2.2.2.1
    bkt_actBlk := fun b' hb' => (hbm b' hb').2.2.2.2.1
    bkt_slabOf := fun b' hb' => (hbm b' hb').2.2.2.2.2
    bkt_tailRing := fun _ hb' =>
      demoteStep_rep_bkt_tail hval hfr hrep hcv hb hb' hc_gt f1 hm2 htr_new htr_ne
    blkTag := fun P hP => (hblk.1 P hP).1, blkMeta1 := fun P hP => (hblk.1 P hP.le).2.1 hP
    blkMeta2 := fun P hP => (hblk.1 P hP).2.2, unresStack := hblk.2
    freeTbStack := hftb.2.2.2.2.2.2.2.2.1, tbPhysBlk := hftb.2.2.2.2.2.2.2.2.2
    tailOwnerBkt := fun idx hl => (hto idx hl).1, tailOwnerRing := fun idx hl => (hto idx hl).2 }

private theorem demoteStep_after_bind_ft {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s1 : Memory.State} (hval : L.Valid w) (hw1 : Memory.WellFormed w s1)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc_gt : L.K < bp.actCode b) (f1 : s1.frontier = s₀.frontier)
    (hm1 : Memory.Modifies (L.tailRingReg ∪ L.tailOwnerReg) s₀ s1)
    (htr_new : L.rdTailRing s1.mem b ((bp.head b + (bp.actCode b - L.K - 1)) % (6 * L.K)) =
      bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - L.K - 1))
    (htr_ne : ∀ b'' < L.M, ∀ rk' < 6 * L.K,
      (b'' ≠ b ∨ rk' ≠ (bp.head b + (bp.actCode b - L.K - 1)) % (6 * L.K)) →
      L.rdTailRing s1.mem b'' rk' = L.rdTailRing s₀.mem b'' rk')
    (hft1 : ∀ i < 8 * L.M, L.rdFreeTbStack s1.mem i = L.rdFreeTbStack s₀.mem i ∧
      L.rdTbPhysBlk s1.mem i = L.rdTbPhysBlk s₀.mem i)
    (htob_new : L.rdTailOwnerBkt s1.mem (bp.blkMeta2 (bp.actBlk b) * L.K +
      (bp.actCode b - L.K - 1)) = b)
    (htor_new : L.rdTailOwnerRing s1.mem (bp.blkMeta2 (bp.actBlk b) * L.K +
      (bp.actCode b - L.K - 1)) = (bp.head b + (bp.actCode b - L.K - 1)) % (6 * L.K))
    (hto_ne : ∀ idx' ≠ bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - L.K - 1),
      idx' < 8 * L.M * L.K →
      L.rdTailOwnerBkt s1.mem idx' = L.rdTailOwnerBkt s₀.mem idx' ∧
      L.rdTailOwnerRing s1.mem idx' = L.rdTailOwnerRing s₀.mem idx') :
    let prog := if 1 < bp.actCode b - L.K then wrBktMetaProg (L, (L.bktStride * b + 3,
        bp.actCode b - 1))
      else demoteEndTailProg (L, (b, bp.actBlk b))
    Memory.FramedTriple w s1 prog 18 L.footprint fun r t =>
      r = () ∧ t.frontier = s1.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (bp.actStepOne b).1 t.mem ∧ L.BktMetaOtherFrame s1.mem t.mem := by
  have hd := hval.disj_pairs
  have hs := demoteStep_setup_facts hval hrep.K_eq hrep.M_eq hrep.nSide_lt hcv hb hc_gt
  have hfr1 : L.inFrontier s1.frontier := f1 ▸ hfr
  have hsub_u : L.hdrReg ∪ L.blkReg ∪ L.bktMetaReg ⊆ L.footprint :=
    Set.union_subset (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.2.2.2.1) L.reg_sub_fp.2.1
  refine Memory.FramedTriple.ite (fun hc1 => ?_) (fun hc1 => ?_)
  · have hlt_cap := lt_of_lt_of_le (Nat.sub_lt (hval.K_pos.trans hc_gt) (by decide : 0 < 1))
      (le_trans hs.2.2.2.2.2.2.2.2.2.2.2.2 (two_mul_K_le_pow_ptrBits hval))
    have hw2 := ft_wrBktMeta hval hw1 hfr1 (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3)
      (by omega)) hlt_cap
    refine (hw2.mono (by omega : 4 ≤ 18) fun _ _ h => h).weaken L.reg_sub_fp.2.1
      fun _ t ⟨_, f2, hwt, hbm3, hbm_ne⟩ hm2 => ?_
    have hmid := demoteStep_rep_mid_blk hval hfr hrep hcv hb hc_gt hc1 f1 hm1 hm2
    refine ⟨rfl, f2, hwt, demoteStep_rep_assemble hval hfr hrep hcv hb hc_gt f1 hm1
      (hm2.mono Set.subset_union_right) htob_new htor_new hto_ne htr_new htr_ne hft1
      (by rw [hbm3, ite_eq_left hc1]) (fun b'' _ j hj hor =>
        hbm_ne _ (BlockPoolLayout.bktMeta_idx_inj hval (by omega) hj hor))
      ⟨hmid.1, hmid.2.1, hmid.2.2.1, hmid.2.2.2.1, hmid.2.2.2.2.1, hmid.2.2.2.2.2.1,
        hmid.2.2.2.2.2.2.1, hmid.2.2.2.2.2.2.2.1⟩ ⟨hmid.2.2.2.2.2.2.2.2.1,
        hmid.2.2.2.2.2.2.2.2.2⟩,
      bktMetaOtherFrame_of_bktMeta_slot hb (j := 3) (by omega) fun _ _ h => hbm_ne _ h⟩
  · have hu_s1 : s1.mem (L.hdrBase + 1) < L.maxBlks := by
      rw [hdr_eq_of_modifies_disj hfr (by omega : 1 < 8)
        (Disjoint.union_left hd.1.2.2.1.symm hd.1.2.2.2.2.symm) hm1, hrep.hdr_unresLen]
      exact hs.2.2.2.2.2.2.2.1
    refine (demoteEndTailProg_framedTriple hval hw1 hfr1 hs.1 hu_s1 hb).weaken hsub_u
      fun _ t ⟨_, f2, hwt, h1u, h1_ne, h1t, h1t_ne, h1m1, h1m1_ne, h1m2, h1us, h1us_ne,
        hbm3, hbm_ne, hbmo2⟩ hm2 => ?_
    exact ⟨rfl, f2, hwt, demoteStep_rep_assemble hval hfr hrep hcv hb hc_gt f1 hm1 hm2
      htob_new htor_new hto_ne htr_new htr_ne hft1 (by rw [hbm3, ite_eq_right hc1]) hbm_ne
      (demoteStep_rep_end_hdr hval hfr hrep hc_gt hc1 hm1 h1u h1_ne)
      (demoteStep_rep_end_blk hval hfr hrep hcv hb hc_gt hc1 hm1 h1t h1t_ne h1m1 h1m1_ne
        h1m2 h1us h1us_ne), hbmo2⟩

private theorem demoteStepProg_framedTriple {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc_gt : L.K < bp.actCode b) :
    let prog := demoteStepProg (L, (b, (bp.actCode b, (bp.head b, bp.actBlk b))))
    Memory.FramedTriple w s₀ prog 32 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (bp.actStepOne b).1 t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hd := hval.disj_pairs
  have hs := demoteStep_setup_facts hval hrep.K_eq hrep.M_eq hrep.nSide_lt hcv hb hc_gt
  have hP_lt := hs.1
  have hrk : (bp.head b + (bp.actCode b - L.K - 1)) % (6 * L.K) < 6 * L.K :=
    Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
  have htb_eq : readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * bp.actBlk b + 2) =
      bp.blkMeta2 (bp.actBlk b) :=
    hrep.blkMeta2 (bp.actBlk b) (hcv.act_fwd b (hrep.M_eq ▸ hb) (hval.K_pos.trans hc_gt).ne').1.le
  have hrd := htb_eq ▸ ft_rdBlk hval hfr (by omega)
  unfold demoteStepProg
  dsimp only
  refine (show Memory.FramedTriple w s₀ _ (2 + (12 + 18)) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call_eq hrd (Set.empty_subset _) ?_
  have hbd := bindTailSlotProg_framedTriple hval hwf hfr hb hrk hs.2.2.2.2.2.2.1
  refine Memory.FramedTriple.call hbd (Set.union_subset L.reg_sub_fp.2.2.2.1
    L.reg_sub_fp.2.2.2.2.2)
    fun _ s1 ⟨_, f1, hw1, htr_new, htr_ne, hft1, htob_new, htor_new, hto_ne⟩ hm1 => ?_
  have hm1_bmo := BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr
    (Disjoint.union_left hd.2.1.2.1.symm hd.2.1.2.2.2.symm) hm1
  exact (demoteStep_after_bind_ft hval hw1 hfr hrep hcv hb hc_gt f1 hm1 htr_new htr_ne hft1
    htob_new htor_new (fun idx' hne hlt => hto_ne idx' hlt hne)).mono le_rfl
    fun _ _ ⟨hr, ft, hwt, hrep', hbmo2⟩ => ⟨hr, ft.trans f1, hwt, hrep', hm1_bmo.trans hbmo2⟩

private theorem demoteStep_pre_end_aux {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s)
    (hfr : L.inFrontier s.frontier) (hrep : BlockPoolRep L bp s.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc_gt : L.K < bp.actCode b) :
    let cur' := bp.actCode b - L.K - 1
    let rk' := (bp.head b + cur') % (6 * L.K)
    let tIdx := bp.blkMeta2 (bp.actBlk b) * L.K + cur'
    let s1 := (Memory.spec 0).clientState s (bindTailSlotProg (L, (b, (rk', tIdx))))
    L.inFrontier s1.frontier ∧ s1.mem (L.hdrBase + 1) < L.maxBlks := by
  have hd := hval.disj_pairs
  have hs := demoteStep_setup_facts hval hrep.K_eq hrep.M_eq hrep.nSide_lt hcv hb hc_gt
  have hrk : (bp.head b + (bp.actCode b - L.K - 1)) % (6 * L.K) < 6 * L.K :=
    Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
  have hbd := bindTailSlotProg_framedTriple hval hwf hfr hb hrk hs.2.2.2.2.2.2.1
  have hm_s1 := hdr_eq_of_modifies_disj hfr (by omega : 1 < 8)
    (Disjoint.union_left hd.1.2.2.1.symm hd.1.2.2.2.2.symm) hbd.modifies
  exact ⟨hbd.post.2.1 ▸ hfr, (hm_s1.trans hrep.hdr_unresLen) ▸ hs.2.2.2.2.2.2.2.1⟩

private theorem realizesBounded_demoteStep :
    RealizesBounded .exact demoteStepProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × ℕ)))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, (c, (hd_b, P_act)))) s =>
        ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧ bp.CoreValid ∧
          b < L.M ∧ L.K < bp.actCode b ∧ c = bp.actCode b ∧ hd_b = bp.head b ∧
          P_act = bp.actBlk b)
      (fun _ _ => 0) := by
  have hbk := realizesBounded_rdBlkArr
  have hbd := realizesBounded_bindTailSlot
  have hbm_w := realizesBounded_wrBktMeta
  have hde := realizesBounded_demoteEndTail
  realize
  all_goals
    rcases d with ⟨L, ⟨b, ⟨c, ⟨hd_b, P_act⟩⟩⟩⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hc_gt, rfl, rfl, rfl⟩ := h
    have hs := demoteStep_setup_facts hval hrep.K_eq hrep.M_eq hrep.nSide_lt hcv hb hc_gt
    have htb_eq : readPacked L.blkBase L.ptrBits L.w s.mem (4 * bp.actBlk b + 2) =
        bp.blkMeta2 (bp.actBlk b) :=
      hrep.blkMeta2 (bp.actBlk b) (hcv.act_fwd b (hrep.M_eq ▸ hb) (hval.K_pos.trans hc_gt).ne').1.le
    have := hval.bounds_for_omega
    have := ptr_bounds hval
    have : 2 ^ L.ptrBits ≤ 2 ^ w :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (ptr_bounds hval).2.2.2.2.2.2.2.1
    have hlt_2p : 2 * L.K ≤ 2 ^ L.ptrBits := two_mul_K_le_pow_ptrBits hval
    have h8_16 : 8 * L.M * L.K ≤ 16 * L.M * L.K :=
      Nat.mul_le_mul_right L.K (Nat.mul_le_mul_right L.M (by decide : 8 ≤ 16))
    have h8M_le : 8 * L.M ≤ 8 * L.M * L.K := Nat.le_mul_of_pos_right (8 * L.M) hval.K_pos
    have h16K_le : 16 * L.K ≤ 16 * L.M * L.K :=
      Nat.mul_le_mul_right L.K (Nat.le_mul_of_pos_right 16 hval.hM)
    have := hval.fits_tailRingCap
    have := hs.1
    have := hs.2.1
    have := hs.2.2.2.2.1
    have := hs.2.2.2.2.2.1
    have := hs.2.2.2.2.2.2.1
    have := hs.2.2.2.2.2.2.2.2.2.2.2.2
    repeat rw [clientState_rdBlkArrProg] at *
    simp only [clientResult_rdBlkArrProg, htb_eq] at *
  all_goals first
    | exact hval | exact hb | exact hfr | exact hs.1
    | exact Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 3) (by omega)
    | exact (demoteStep_pre_end_aux hval hmem hfr hrep hcv hb hc_gt).2
    | (unfold Fits at *
       omega)

private theorem promoteMid_rep_rest {w b : ℕ} {L : BlockPoolLayout} {bp₁ : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp₁ s₀.mem) (hcv : bp₁.CoreValid)
    (hcur_le : bp₁.actCur b ≤ (BlockPoolState.promoteMidState bp₁ b).actCur b)
    (hm : Memory.Modifies L.bktMetaReg s₀ t) :
    let bp' := BlockPoolState.promoteMidState bp₁ b
    (∀ P ≤ bp'.bFull, L.rdBlkTag t.mem P = bp'.blkTag P ∧
      (P < bp'.bFull → L.rdBlkMeta1 t.mem P = bp'.blkMeta1 P) ∧
      L.rdBlkMeta2 t.mem P = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, L.rdUnresStack t.mem i = bp'.unresStack i) ∧
    (∀ i < bp'.freeTbTop, L.rdFreeTbStack t.mem i = bp'.freeTbStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      L.rdTbPhysBlk t.mem (bp'.blkMeta2 P) = bp'.tbPhysBlk (bp'.blkMeta2 P)) ∧
    (∀ idx, bp'.LiveTail idx →
      L.rdTailOwnerBkt t.mem idx = bp'.tailOwnerBkt idx ∧
      L.rdTailOwnerRing t.mem idx = bp'.tailOwnerRing idx) := by
  have hd := hval.disj_pairs
  have hK := hrep.K_eq
  have hbf := hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  refine ⟨fun P hP => ?_, fun i hi => ?_, fun i hi => ?_, fun P hP htag => ?_, fun idx hl => ?_⟩
  · have hPm : P < L.maxBlks := hP.trans_lt hbf
    have hbeq := fun j hj => rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.1
      hd.2.1.2.2.1 (idx := 4 * P + j) (by omega) hm
    exact ⟨(hbeq 0 (by omega)).trans (hrep.blkTag P hP),
      fun hlt => (hbeq 1 (by omega)).trans (hrep.blkMeta1 P hlt),
      (hbeq 2 (by omega)).trans (hrep.blkMeta2 P hP)⟩
  · have him : i < L.maxBlks := (hi.trans_le hcv.unresLen_le_bFull).trans hbf
    exact (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.1
      hd.2.1.2.2.1 (by omega) hm).trans (hrep.unresStack i hi)
  · have hi_lt : i < 8 * L.M := hrep.M_eq ▸ hi.trans_le hcv.freeTbTop_le_max
    exact (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.1 hd.2.1.2.1
      (BlockPoolLayout.tb_idx_lt hi_lt).1 hm).trans (hrep.freeTbStack i hi)
  · have hm2_lt : bp₁.blkMeta2 P < 8 * L.M :=
      hrep.M_eq ▸ (hcv.tbAlloc.tb_fwd P hP htag).1.trans_le hcv.tbAlloc.tbHighWater_le_max
    exact (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.1 hd.2.1.2.1
      (BlockPoolLayout.tb_idx_lt hm2_lt).2 hm).trans (hrep.tbPhysBlk P hP htag)
  · obtain ⟨b', hb', k', hk1, hk2, htr⟩ := hl
    have hl_old : bp₁.LiveTail idx := ⟨b', hb', k', by
      by_cases he : b' = b
      · subst he
        exact hcur_le.trans hk1
      · have hac : (BlockPoolState.promoteMidState bp₁ b).actCode b' = bp₁.actCode b' :=
          Function.update_of_ne he _ bp₁.actCode
        rw [@BlockPoolState.actCur_of_eq
          (BlockPoolState.promoteMidState bp₁ b) bp₁ b' rfl hac] at hk1
        exact hk1, hk2, htr⟩
    have hlt := lt_16MK_of_lt_8MK (hrep.M_eq ▸ hK ▸ hcv.liveTail_lt hl_old)
    unfold BlockPoolLayout.rdTailOwnerBkt BlockPoolLayout.rdTailOwnerRing
    exact ⟨(rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.2 hd.2.1.2.2.2
        (by omega) hm).trans (hrep.tailOwnerBkt idx hl_old),
      (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.2 hd.2.1.2.2.2
        (by omega) hm).trans (hrep.tailOwnerRing idx hl_old)⟩

private theorem promoteMid_rep_bkt {w b b' : ℕ} {L : BlockPoolLayout} {bp₁ : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp₁ s₀.mem) (hcv : bp₁.CoreValid) (hb' : b' < L.M)
    (hc0 : bp₁.actCode b ≠ 0)
    (hcur_lt : bp₁.actCur b ≤ (BlockPoolState.promoteMidState bp₁ b).actCur b)
    (hbm3 : L.rdBktMeta t.mem (L.bktStride * b + 3) = bp₁.actCode b + 1)
    (hbm_ne : ∀ b' < L.M, ∀ j < 5, (b' ≠ b ∨ j ≠ 3) →
      L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta s₀.mem (L.bktStride * b' + j))
    (hm : Memory.Modifies L.bktMetaReg s₀ t) :
    let bp' := BlockPoolState.promoteMidState bp₁ b
    let s := L.bktStride * b'
    L.rdBktMeta t.mem (s + 0) = bp'.q b' ∧ L.rdBktMeta t.mem (s + 1) = bp'.r b' ∧
    L.rdBktMeta t.mem (s + 2) = bp'.head b' ∧ L.rdBktMeta t.mem (s + 3) = bp'.actCode b' ∧
    (bp'.actCode b' ≠ 0 → L.rdBktMeta t.mem (s + 4) = bp'.actBlk b') ∧
    (∀ vp < bp'.q b', L.rdSlabOf t.mem b' vp = bp'.slabOf b' vp) ∧
    (∀ k, bp'.actCur b' ≤ k → k < bp'.r b' →
      L.rdTailRing t.mem b' ((bp'.head b' + k) % (6 * L.K)) =
        bp'.tailRing b' ((bp'.head b' + k) % (6 * L.K))) := by
  have hd := hval.disj_pairs
  have htr : ∀ rk < 6 * L.K, L.rdTailRing t.mem b' rk = L.rdTailRing s₀.mem b' rk :=
    fun rk hrk => rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.1
      hd.2.1.2.1 (BlockPoolLayout.tailRing_idx_lt hb' hrk) hm
  refine ⟨(hbm_ne b' hb' 0 (by omega) (Or.inr (by omega))).trans (hrep.bkt_q b' hb'),
    (hbm_ne b' hb' 1 (by omega) (Or.inr (by omega))).trans (hrep.bkt_r b' hb'),
    (hbm_ne b' hb' 2 (by omega) (Or.inr (by omega))).trans (hrep.bkt_head b' hb'), ?_,
    fun h => ?_, fun vp hvp => (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.1
      hd.2.1.1 (BlockPoolLayout.slabOf_idx_lt hb' (hvp.trans_le
        (hrep.maxSlabs_eq ▸ (hcv.bkt_bounds b' (hrep.M_eq ▸ hb')).1))) hm).trans
      (hrep.bkt_slabOf b' hb' vp hvp), fun k hk1 hk2 => ?_⟩
  · by_cases he : b' = b
    · subst he
      exact hbm3.trans (Function.update_self b' (bp₁.actCode b' + 1) bp₁.actCode).symm
    · exact (hbm_ne b' hb' 3 (by omega) (Or.inl he)).trans
        ((hrep.bkt_actCode b' hb').trans (Function.update_of_ne he ..).symm)
  · have hne0 : bp₁.actCode b' ≠ 0 := by
      by_cases he : b' = b
      · subst he
        exact hc0
      · dsimp only [BlockPoolState.promoteMidState] at h
        rwa [Function.update_of_ne he] at h
    exact (hbm_ne b' hb' 4 (by omega) (Or.inr (by omega))).trans (hrep.bkt_actBlk b' hb' hne0)
  · have hrk : (bp₁.head b' + k) % (6 * L.K) < 6 * L.K :=
      Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos)
    by_cases he : b' = b
    · subst he
      exact (htr _ hrk).trans (hrep.bkt_tailRing b' hb' k (hcur_lt.trans hk1) hk2)
    · have hac : (BlockPoolState.promoteMidState bp₁ b).actCode b' = bp₁.actCode b' :=
        Function.update_of_ne he _ bp₁.actCode
      have heq := @BlockPoolState.actCur_of_eq (BlockPoolState.promoteMidState bp₁ b) bp₁ b' rfl hac
      exact (htr _ hrk).trans (hrep.bkt_tailRing b' hb' k (heq ▸ hk1) hk2)

private theorem promoteMid_rep {w b : ℕ} {L : BlockPoolLayout} {bp₁ : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp₁ s₀.mem) (hcv : bp₁.CoreValid)
    (hc0 : bp₁.actCode b ≠ 0) (hc_lt : bp₁.actCode b < L.K)
    (hbm3 : L.rdBktMeta t.mem (L.bktStride * b + 3) = bp₁.actCode b + 1)
    (hbm_ne : ∀ b' < L.M, ∀ j < 5, (b' ≠ b ∨ j ≠ 3) →
      L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta s₀.mem (L.bktStride * b' + j))
    (hm : Memory.Modifies L.bktMetaReg s₀ t) :
    BlockPoolRep L (BlockPoolState.promoteMidState bp₁ b) t.mem := by
  have hd := hval.disj_pairs
  have hcur_lt : bp₁.actCur b ≤ (BlockPoolState.promoteMidState bp₁ b).actCur b := by
    rw [BlockPoolState.actCur_of_val rfl, BlockPoolState.actCur_of_val rfl]
    simp only [BlockPoolState.promoteMidState, Function.update_self]
    rw [hrep.K_eq, ite_eq_right hc0, ite_eq_left hc_lt.le,
      ite_eq_right (Nat.add_one_ne_zero _), ite_eq_left (Nat.succ_le_of_lt hc_lt)]
    omega
  have hr := promoteMid_rep_rest hval hfr hrep hcv hcur_lt hm
  have hbkt (b' : ℕ) (hb' : b' < L.M) :=
    promoteMid_rep_bkt hval hfr hrep hcv hb' hc0 hcur_lt hbm3 hbm_ne hm
  exact
    { M_eq := hrep.M_eq, K_eq := hrep.K_eq, maxSlabs_eq := hrep.maxSlabs_eq
      nSide_lt := hrep.nSide_lt, nSide_fits := hrep.nSide_fits
      hdr_nSide := (hdr_eq_of_modifies_disj hfr (by omega) hd.1.1.symm hm).trans hrep.hdr_nSide
      hdr_unresLen := (hdr_eq_of_modifies_disj hfr (by omega) hd.1.1.symm hm).trans
        hrep.hdr_unresLen
      hdr_tbHighWater := (hdr_eq_of_modifies_disj hfr (by omega) hd.1.1.symm hm).trans
        hrep.hdr_tbHighWater
      hdr_freeTbTop := (hdr_eq_of_modifies_disj hfr (by omega) hd.1.1.symm hm).trans
        hrep.hdr_freeTbTop
      hdr_topSwapAct := (hdr_eq_of_modifies_disj hfr (by omega) hd.1.1.symm hm).trans
        hrep.hdr_topSwapAct
      hdr_topSwapSrc := (hdr_eq_of_modifies_disj hfr (by omega) hd.1.1.symm hm).trans
        hrep.hdr_topSwapSrc
      hdr_topSwapDst := (hdr_eq_of_modifies_disj hfr (by omega) hd.1.1.symm hm).trans
        hrep.hdr_topSwapDst
      hdr_topSwapCur := (hdr_eq_of_modifies_disj hfr (by omega) hd.1.1.symm hm).trans
        hrep.hdr_topSwapCur
      bkt_q := fun b' hb' => (hbkt b' hb').1, bkt_r := fun b' hb' => (hbkt b' hb').2.1
      bkt_head := fun b' hb' => (hbkt b' hb').2.2.1
      bkt_actCode := fun b' hb' => (hbkt b' hb').2.2.2.1
      bkt_actBlk := fun b' hb' => (hbkt b' hb').2.2.2.2.1
      bkt_slabOf := fun b' hb' => (hbkt b' hb').2.2.2.2.2.1
      bkt_tailRing := fun b' hb' => (hbkt b' hb').2.2.2.2.2.2
      blkTag := fun P hP => (hr.1 P hP).1, blkMeta1 := fun P hP => (hr.1 P hP.le).2.1 hP
      blkMeta2 := fun P hP => (hr.1 P hP).2.2, unresStack := hr.2.1
      freeTbStack := hr.2.2.1, tbPhysBlk := hr.2.2.2.1
      tailOwnerBkt := fun idx hl => (hr.2.2.2.2 idx hl).1
      tailOwnerRing := fun idx hl => (hr.2.2.2.2 idx hl).2 }

private def promoteStepProg :
    BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, (b, (c, (r_b, (hd_b, P_act))))) => do
    let cur := c - 1
    if r_b ≤ cur then
      pure (0, (0, 0))
    else
      let tb ← rdBlkArrProg (L, 4 * P_act + 2)
      let t_cur ← rdTailRingIdxProg (L, b * (6 * L.K) + (hd_b + cur) % (6 * L.K))
      let osw ← swapTailCoordsProg (L, (t_cur, tb * L.K + cur))
      if cur + 1 < L.K then
        wrBktMetaProg (L, (L.bktStride * b + 3, c + 1))
        pure osw
      else
        promoteCommitProg (L, (b, (r_b, (hd_b, (P_act, tb)))))
        pure osw

private theorem promoteStep_live_facts {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (_hval : L.Valid w) (hrep : BlockPoolRep L bp m) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc0 : bp.actCode b ≠ 0) (hcK : bp.actCode b ≤ L.K)
    (hcur_r : bp.actCode b - 1 < bp.r b) :
    let cur := bp.actCode b - 1
    let t_cur := bp.tailRing b ((bp.head b + cur) % (6 * L.K))
    let t_act := bp.blkMeta2 (bp.actBlk b) * L.K + cur
    bp.actBlk b < L.maxBlks ∧ bp.blkMeta2 (bp.actBlk b) < 8 * L.M ∧ bp.LiveTail t_cur ∧
      bp.LiveTail t_act ∧ t_act < 8 * L.M * L.K ∧
      readPacked L.blkBase L.ptrBits L.w m (4 * bp.actBlk b + 2) = bp.blkMeta2 (bp.actBlk b) ∧
      readPacked L.tailRingBase L.ptrBits L.w m (b * (6 * L.K) + (bp.head b + cur) % (6 * L.K)) =
        t_cur := by
  have hK := hrep.K_eq
  have hbf := hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  obtain ⟨hP_lt, hP_tag, hP_m1⟩ := hcv.act_fwd b (hrep.M_eq ▸ hb) hc0
  obtain ⟨htb_lt, _⟩ := hcv.tbAlloc.tb_fwd (bp.actBlk b) hP_lt.le (Or.inr hP_tag)
  have htb_8M : bp.blkMeta2 (bp.actBlk b) < 8 * L.M :=
    hrep.M_eq ▸ htb_lt.trans_le hcv.tbAlloc.tbHighWater_le_max
  have hcur_eq : bp.actCur b = bp.actCode b - 1 := by
    rw [BlockPoolState.actCur_of_val rfl, ite_eq_right hc0, ite_eq_left (hK ▸ hcK)]
  have hl_cur : bp.LiveTail (bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * L.K))) :=
    ⟨b, hrep.M_eq ▸ hb, bp.actCode b - 1, hcur_eq.le, hcur_r, hK ▸ rfl⟩
  have hl_act : bp.LiveTail (bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - 1)) := by
    obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hcv.tail_bwd (bp.actBlk b) hP_lt.le (bp.actCode b - 1)
      (by omega) (Or.inl hP_lt) (Or.inr ⟨hP_tag, by rw [hP_m1, hcur_eq]⟩)
    refine ⟨_, hbo, _, hge, hlt', ?_⟩
    rw [← hK, add_circOffset_mod hrko]
    exact htr
  have hlt_8MK := hcv.liveTail_lt hl_act
  rw [hrep.M_eq, hK] at hlt_8MK
  exact ⟨hP_lt.trans hbf, htb_8M, hl_cur, hl_act, hlt_8MK,
    hrep.blkMeta2 (bp.actBlk b) hP_lt.le,
    hrep.bkt_tailRing b hb (bp.actCode b - 1) hcur_eq.le hcur_r⟩

private theorem promoteStep_after_swap_ft {w b c r_b hd_b P_act tb : ℕ} {r1 : ℕ × (ℕ × ℕ)}
    {L : BlockPoolLayout} {bp₁ : BlockPoolState} {osw : Option PhysSwap} {s1 : Memory.State}
    (hval : L.Valid w) (hw1 : Memory.WellFormed w s1) (hfr1 : L.inFrontier s1.frontier)
    (hrep1 : BlockPoolRep L bp₁ s1.mem) (hcv1 : bp₁.CoreValid) (hb : b < L.M)
    (hc0 : bp₁.actCode b ≠ 0) (hcK : bp₁.actCode b ≤ L.K) (hprom_q : bp₁.actCode b = L.K →
      bp₁.q b < L.maxSlabs)
    (hc_eq : c = bp₁.actCode b) (hr_eq : r_b = bp₁.r b) (hhd_eq : hd_b = bp₁.head b)
    (hP_eq : P_act = bp₁.actBlk b) (htb_eq : tb = bp₁.blkMeta2 (bp₁.actBlk b))
    (hr1 : r1 = encOptSwap osw) :
    let prog : Memory.Prog (ℕ × (ℕ × ℕ)) :=
      if c - 1 + 1 < L.K then wrBktMetaProg (L, (L.bktStride * b + 3, c + 1)) *> pure r1
      else promoteCommitProg (L, (b, (r_b, (hd_b, (P_act, tb))))) *> pure r1
    Memory.FramedTriple w s1 prog 36 L.footprint fun r t =>
      r = encOptSwap osw ∧ t.frontier = s1.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (if c - 1 + 1 < L.K then BlockPoolState.promoteMidState bp₁ b
        else BlockPoolState.promoteCommitState bp₁ b) t.mem ∧ L.BktMetaOtherFrame s1.mem t.mem := by
  subst hc_eq hr_eq hhd_eq hP_eq htb_eq
  dsimp only
  refine Memory.FramedTriple.ite (fun hmid => ?_) (fun hmid => ?_)
  · rw [ite_eq_left hmid]
    have := hval.K_pos
    have hlt_cap : bp₁.actCode b + 1 < 2 ^ L.ptrBits :=
      lt_of_lt_of_le (by omega : bp₁.actCode b + 1 < 2 * L.K) (two_mul_K_le_pow_ptrBits hval)
    have hw2 := ft_wrBktMeta hval hw1 hfr1 (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3)
      (by omega)) hlt_cap
    refine Memory.FramedTriple.bind_same ((hw2.mono (by omega : 4 ≤ 36 + 0) fun _ _ h => h).weaken
      L.reg_sub_fp.2.1 fun _ t ⟨_, f2, hwt, hbm3, hbm_ne⟩ hm2 =>
      Memory.FramedTriple.pure (c := 0) ⟨hr1, f2, hwt,
        promoteMid_rep hval hfr1 hrep1 hcv1 hc0 (by omega) hbm3
          (fun b'' _ j hj hor => hbm_ne _ (BlockPoolLayout.bktMeta_idx_inj hval (by omega) hj
            hor)) hm2,
        bktMetaOtherFrame_of_bktMeta_slot hb (j := 3) (by omega) fun _ _ h => hbm_ne _ h⟩)
  · rw [ite_eq_right hmid]
    have hc_eq : bp₁.actCode b = L.K := by omega
    have hpc := promoteCommitProg_framedTriple hval hw1 hfr1 hrep1 hcv1 hb hc_eq (hprom_q hc_eq)
    have hsub : L.hdrReg ∪ L.bktMetaReg ∪ L.slabOfReg ∪ L.blkReg ∪ L.tailRingReg ⊆ L.footprint :=
      Set.union_subset (Set.union_subset (Set.union_subset (Set.union_subset
        L.reg_sub_fp.1 L.reg_sub_fp.2.1) L.reg_sub_fp.2.2.1) L.reg_sub_fp.2.2.2.2.1)
        L.reg_sub_fp.2.2.2.1
    refine Memory.FramedTriple.bind_same ((hpc.mono (by omega : 36 ≤ 36 + 0)
      fun _ _ h => h).weaken hsub fun _ t ⟨_, f2, hwt, hrep', hbmo⟩ _ =>
      Memory.FramedTriple.pure (c := 0) ⟨hr1, f2, hwt, hrep', hbmo⟩)

private theorem promoteStepProg_framedTriple {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc0 : bp.actCode b ≠ 0) (hcK : bp.actCode b ≤ L.K)
    (hprom_q : bp.actCode b = L.K → bp.q b < L.maxSlabs) :
    let prog := promoteStepProg (L, (b, (bp.actCode b, (bp.r b, (bp.head b, bp.actBlk b)))))
    Memory.FramedTriple w s₀ prog 84 L.footprint fun r t =>
      r = encOptSwap (bp.actStepOne b).2 ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (bp.actStepOne b).1 t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hd := hval.disj_pairs
  have hK := hrep.K_eq
  have hrk_lt : (bp.head b + (bp.actCode b - 1)) % (6 * L.K) < 6 * L.K :=
    Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
  unfold promoteStepProg
  dsimp only
  refine Memory.FramedTriple.ite (fun hr_le => ?_) (fun hr_gt => ?_)
  · unfold BlockPoolState.actStepOne
    rw [ite_eq_right hc0, ite_eq_left (hK ▸ hcK), ite_eq_left hr_le]
    exact (Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl, hwf, hrep,
      BlockPoolLayout.BktMetaOtherFrame.refl L _⟩).mono (by decide) fun _ _ h => h
  · have hcur_r : bp.actCode b - 1 < bp.r b := Nat.lt_of_not_le hr_gt
    have hf := promoteStep_live_facts hval hrep hcv hb hc0 hcK hcur_r
    have hP_max := hf.1
    have hrd1 := hf.2.2.2.2.2.1 ▸ ft_rdBlk hval hfr (by omega)
    have hrd2 := (show readPacked L.tailRingBase L.ptrBits L.w s₀.mem
        (b * (6 * L.K) + (bp.head b + (bp.actCode b - 1)) % (6 * L.K)) = _ from
      hf.2.2.2.2.2.2) ▸ ft_rdTailRing hval hfr (BlockPoolLayout.tailRing_idx_lt hb hrk_lt)
    refine (show Memory.FramedTriple w s₀ _ (2 + (2 + (44 + 36))) L.footprint _ from ?_).mono
      (by decide) fun _ _ h => h
    refine Memory.FramedTriple.call_eq hrd1 (Set.empty_subset _)
      (Memory.FramedTriple.call_eq hrd2 (Set.empty_subset _) ?_)
    refine Memory.FramedTriple.call (swapTailCoordsProg_framedTriple hval hwf hfr hrep hcv
        hf.2.2.1 hf.2.2.2.1) (Set.union_subset L.reg_sub_fp.2.2.2.1 L.reg_sub_fp.2.2.2.2.2)
      fun r1 s1 ⟨hr1, f1, hw1, hrep1⟩ hm1 => ?_
    have hm1_bmo := BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr
      (Disjoint.union_left hd.2.1.2.1.symm hd.2.1.2.2.2.symm) hm1
    have hcv1 := (hcv.swapTailCoords_coreValid hf.2.2.1 hf.2.2.2.1).1
    have huf := bp.swapTailCoords_unchanged
      (bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * L.K)))
      (bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - 1))
    rcases hsw_eq : bp.swapTailCoords _ _ with ⟨bp₁, osw⟩
    rw [hsw_eq] at hcv1 huf hr1 hrep1
    have hcK' : bp.actCode b ≤ bp.K := hK ▸ hcK
    unfold BlockPoolState.actStepOne
    rw [ite_eq_right hc0, ite_eq_left hcK', ite_eq_right hr_gt]
    dsimp only
    rw [hK, hsw_eq]
    refine (promoteStep_after_swap_ft hval hw1 (f1 ▸ hfr) hrep1 hcv1 hb
      ((congrFun huf.actCode.symm b) ▸ hc0) ((congrFun huf.actCode.symm b) ▸ hcK)
      (fun h => (congrFun huf.q.symm b) ▸ hprom_q ((congrFun huf.actCode b) ▸ h))
      (congrFun huf.actCode.symm b)
      (congrFun huf.r.symm b) (congrFun huf.head.symm b) (congrFun huf.actBlk.symm b)
      (by rw [huf.blkMeta2, huf.actBlk]) hr1).mono le_rfl
      fun _ _ ⟨hr, ft, hwt, hrep', hbmo2⟩ => by
        split_ifs at hrep' ⊢ <;> exact ⟨hr, ft.trans f1, hwt, hrep', hm1_bmo.trans hbmo2⟩

private theorem promoteStep_pre_after_swap_aux {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s)
    (hfr : L.inFrontier s.frontier) (hrep : BlockPoolRep L bp s.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc0 : bp.actCode b ≠ 0) (hcK : bp.actCode b ≤ L.K)
    (hcur_r : bp.actCode b - 1 < bp.r b) (hprom_q : bp.actCode b = L.K → bp.q b < L.maxSlabs) :
    let t_cur := bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * L.K))
    let t_act := bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - 1)
    let s1 := (Memory.spec 0).clientState s (swapTailCoordsProg (L, (t_cur, t_act)))
    let osw := (Memory.spec 0).clientResult s (swapTailCoordsProg (L, (t_cur, t_act)))
    L.inFrontier s1.frontier ∧ Fits w osw.1 ∧ Fits w osw.2.1 ∧ Fits w osw.2.2 ∧
      (bp.actCode b = L.K → PromoteCommitMetaPre w
        (L, (b, (bp.r b, (bp.head b, (bp.actBlk b, bp.blkMeta2 (bp.actBlk b)))))) s1) := by
  let t_cur := bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * L.K))
  let t_act := bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - 1)
  have hf := promoteStep_live_facts hval hrep hcv hb hc0 hcK hcur_r
  obtain ⟨hr1, f1, _, hrep1⟩ := (framedTriple_iff_realization.mp
    (swapTailCoordsProg_framedTriple hval hwf hfr hrep hcv hf.2.2.1 hf.2.2.2.1)).2.2.2
  have hcv1 := (hcv.swapTailCoords_coreValid hf.2.2.1 hf.2.2.2.1).1
  have hsw_lt := (hcv.swapTailCoords_spec.{0} hf.2.2.1 hf.2.2.2.1).2.1
  have huf := bp.swapTailCoords_unchanged t_cur t_act
  have hfr1 : L.inFrontier
      ((Memory.spec 0).clientState s (swapTailCoordsProg (L, (t_cur, t_act)))).frontier :=
    f1.symm ▸ hfr
  have hfit_n : Fits w bp.nSide := hval.hwEq ▸ hrep.nSide_fits
  have h1_lt : 1 < 2 ^ w :=
    Nat.one_lt_two_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 11) hval.eleven_le_w))
  refine ⟨hfr1, ?_, ?_, ?_, fun hc_eq => ?_⟩
  · cases hsw : (bp.swapTailCoords _ _).2 with
    | none =>
      rw [hr1, hsw]
      exact Nat.two_pow_pos w
    | some sw =>
      rw [hr1, hsw]
      exact h1_lt
  · cases hsw : (bp.swapTailCoords _ _).2 with
    | none =>
      rw [hr1, hsw]
      exact Nat.two_pow_pos w
    | some sw =>
      rw [hr1, hsw]
      exact (hsw_lt sw hsw).1.trans hfit_n
  · cases hsw : (bp.swapTailCoords _ _).2 with
    | none =>
      rw [hr1, hsw]
      exact Nat.two_pow_pos w
    | some sw =>
      rw [hr1, hsw]
      exact (hsw_lt sw hsw).2.trans hfit_n
  · have := hval.hK
    have hr_le : L.K ≤ (bp.swapTailCoords t_cur t_act).1.r b := by
      rw [congrFun huf.r b]
      omega
    exact ⟨(bp.swapTailCoords t_cur t_act).1, hval, hfr1, hrep1, hcv1, hb,
      (congrFun huf.actCode.symm b) ▸ hc_eq, (congrFun huf.q.symm b) ▸ hprom_q hc_eq,
      hr_le, congrFun huf.r.symm b, congrFun huf.head.symm b,
      congrFun huf.actBlk.symm b, by rw [huf.blkMeta2, huf.actBlk]⟩

private theorem realizesBounded_promoteStep :
    RealizesBounded .exact promoteStepProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w (L, (b, (c, (r_b, (hd_b, P_act))))) s =>
        ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧ bp.CoreValid ∧
          b < L.M ∧ bp.actCode b ≠ 0 ∧ bp.actCode b ≤ L.K ∧
          c = bp.actCode b ∧ r_b = bp.r b ∧ hd_b = bp.head b ∧ P_act = bp.actBlk b ∧
          (bp.actCode b = L.K → bp.q b < L.maxSlabs))
      (fun _ _ => 0) := by
  have hbk := realizesBounded_rdBlkArr
  have htr := realizesBounded_rdTailRingIdx
  have hsw := realizesBounded_swapTailCoords
  have hbm_w := realizesBounded_wrBktMeta
  have hpc := realizesBounded_promoteCommit
  realize
  all_goals
    rcases d with ⟨L, ⟨b, ⟨c, ⟨r_b, ⟨hd_b, P_act⟩⟩⟩⟩⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hc0, hcK, rfl, rfl, rfl, rfl, hprom_q⟩ := h
    have hK := hrep.K_eq
    have hr_lt : bp.r b < 6 * L.K := hK ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).2.1
    have hhd_lt : bp.head b < 6 * L.K := hK ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).2.2.1
    have hrk_lt : (bp.head b + (bp.actCode b - 1)) % (6 * L.K) < 6 * L.K :=
      Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
    have h1_lt : 1 < 2 ^ w :=
      Nat.one_lt_two_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 11) hval.eleven_le_w))
    have := hval.bounds_for_omega
    have := ptr_bounds hval
    have : 2 ^ L.ptrBits ≤ 2 ^ w :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (ptr_bounds hval).2.2.2.2.2.2.2.1
    have hlt_2p : 2 * L.K ≤ 2 ^ L.ptrBits := two_mul_K_le_pow_ptrBits hval
    have h8_16 : 8 * L.M * L.K ≤ 16 * L.M * L.K :=
      Nat.mul_le_mul_right L.K (Nat.mul_le_mul_right L.M (by decide : 8 ≤ 16))
    have h8M_le : 8 * L.M ≤ 8 * L.M * L.K := Nat.le_mul_of_pos_right (8 * L.M) hval.K_pos
    have h16K_le : 16 * L.K ≤ 16 * L.M * L.K :=
      Nat.mul_le_mul_right L.K (Nat.le_mul_of_pos_right 16 hval.hM)
    have := hval.fits_tailRingCap
    have := BlockPoolLayout.tailRing_idx_lt hb hrk_lt
    repeat rw [clientState_rdBlkArrProg] at *
    repeat rw [clientState_rdTailRingIdxProg] at *
  all_goals first
    | exact hval | (unfold Fits at *
                    omega)
    | (have hcur_r : bp.actCode b - 1 < bp.r b := by omega
       have hf := promoteStep_live_facts hval hrep hcv hb hc0 hcK hcur_r
       simp only [clientResult_rdBlkArrProg, hf.2.2.2.2.2.1,
         clientResult_rdTailRingIdxProg, hf.2.2.2.2.2.2] at *
       have hax := promoteStep_pre_after_swap_aux hval hmem hfr hrep hcv hb hc0 hcK hcur_r hprom_q
       first
       | exact ⟨bp, hval, hfr, hrep, hcv, hf.2.2.1, hf.2.2.2.1⟩
       | exact hax.2.2.2.2 (by omega)
       | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by omega)
       | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 3) (by omega)
       | (have ht_cur_lt : bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * L.K)) <
              8 * L.M * L.K := hrep.M_eq ▸ hK ▸ hcv.liveTail_lt (hK ▸ hf.2.2.1)
          have htr_cap : 6 * L.M * L.K ≤ L.tailRingCap := Nat.le_add_right _ _
          have := hf.1
          have := hf.2.1
          have := hf.2.2.2.2.1
          unfold Fits at *
          omega))

/-- Compile one active promotion/demotion job step `bp.actStepOne b` (`cost ≤ 92`). -/
def actStepOneProg : BlockPoolLayout × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, b) => do
    let c ← rdBktMetaProg (L, L.bktStride * b + 3)
    if c = 0 then
      pure (0, (0, 0))
    else
      let r_b ← rdBktMetaProg (L, L.bktStride * b + 1)
      let hd_b ← rdBktMetaProg (L, L.bktStride * b + 2)
      let P_act ← rdBktMetaProg (L, L.bktStride * b + 4)
      if c ≤ L.K then
        promoteStepProg (L, (b, (c, (r_b, (hd_b, P_act)))))
      else
        demoteStepProg (L, (b, (c, (hd_b, P_act))))
        pure (0, (0, 0))

/-- Unconditional query-cost lower bound `1 ≤ memoryCost` for `actStepOneProg`. -/
theorem memoryCost_actStepOneProg (x : BlockPoolLayout × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (actStepOneProg x) s := by
  rcases x with ⟨L, b⟩
  unfold actStepOneProg rdBktMetaProg readPackedGenProg
  rw [memoryCost_bind', memoryCost_readPackedProg]
  exact Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_right 2 _)

/-- Safety precondition for `actStepOneProg` realization. -/
@[expose] def ActStepOneMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s =>
    ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧ bp.CoreValid ∧
      b < L.M ∧ (bp.actCode b = L.K → bp.q b < L.maxSlabs)

/-- `FramedTriple` specification for `actStepOneProg` (`cost ≤ 92`, preserving `BktMetaOtherFrame`
and `frontier`). -/
theorem actStepOneProg_framedTriple {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hprom_q : bp.actCode b = L.K → bp.q b < L.maxSlabs) :
    Memory.FramedTriple w s₀ (actStepOneProg (L, b)) 92 L.footprint fun r t =>
      r = encOptSwap (bp.actStepOne b).2 ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (bp.actStepOne b).1 t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hr_c := (hrep.bkt_actCode b hb) ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by omega))
  unfold actStepOneProg
  dsimp only
  refine (show Memory.FramedTriple w s₀ _ (2 + 90) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call_eq hr_c (Set.empty_subset _) ?_
  refine Memory.FramedTriple.ite (fun hc0 => ?_) (fun hc0 => ?_)
  · unfold BlockPoolState.actStepOne
    rw [ite_eq_left hc0]
    exact (Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl, hwf, hrep,
      BlockPoolLayout.BktMetaOtherFrame.refl L _⟩).mono (by decide) fun _ _ h => h
  · have hr_r := (hrep.bkt_r b hb) ▸ ft_rdBktMeta hval hfr
      (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega))
    have hr_hd := (hrep.bkt_head b hb) ▸ ft_rdBktMeta hval hfr
      (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by omega))
    have hr_P := (hrep.bkt_actBlk b hb hc0) ▸ ft_rdBktMeta hval hfr
      (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 4) (by omega))
    refine (show Memory.FramedTriple w s₀ _ (2 + (2 + (2 + 84))) L.footprint _ from ?_).mono
      (by decide) fun _ _ h => h
    refine Memory.FramedTriple.call_eq hr_r (Set.empty_subset _)
      (Memory.FramedTriple.call_eq hr_hd (Set.empty_subset _)
      (Memory.FramedTriple.call_eq hr_P (Set.empty_subset _) ?_))
    refine Memory.FramedTriple.ite (fun hcK => ?_) (fun hcK => ?_)
    · exact (promoteStepProg_framedTriple hval hwf hfr hrep hcv hb hc0 hcK hprom_q).mono
        (by decide) fun _ _ h => h
    · have hds := demoteStepProg_framedTriple hval hwf hfr hrep hcv hb (lt_of_not_ge hcK)
      rcases hst : bp.actStepOne b with ⟨bp', osw⟩
      have hosw : osw = none := by
        unfold BlockPoolState.actStepOne at hst
        rw [ite_eq_right hc0, ite_eq_right (hrep.K_eq ▸ hcK)] at hst
        dsimp only at hst
        split_ifs at hst <;> exact (Prod.mk.inj hst).2.symm
      subst hosw
      exact Memory.FramedTriple.bind_same ((hds.mono (by omega : 32 ≤ 84)
        fun _ _ h => h).mono le_rfl fun _ t ⟨_, ft, hwt, hrep', hbmo⟩ =>
        Memory.FramedTriple.pure (c := 0) ⟨rfl, ft, hwt, by
          rw [hst] at hrep'
          exact hrep', hbmo⟩)

/-- Parameter-free `RealizesBounded .exact` certificate for `actStepOneProg`. -/
theorem realizesBounded_actStepOne :
    RealizesBounded .exact actStepOneProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ))) ActStepOneMetaPre (fun _ _ => 0) := by
  have hbm_r := realizesBounded_rdBktMeta
  have hps := realizesBounded_promoteStep
  have hds := realizesBounded_demoteStep
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hprom_q⟩ := h
    have hK := hrep.K_eq
    have h1_lt : 1 < 2 ^ w :=
      Nat.one_lt_two_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 11) hval.eleven_le_w))
    have hpb := ptr_bounds hval
    have : 2 ^ L.ptrBits ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hpb.2.2.2.2.2.2.2.1
    have hlt_2p : 2 * L.K ≤ 2 ^ L.ptrBits := two_mul_K_le_pow_ptrBits hval
    have := hval.bounds_for_omega
    repeat rw [clientState_rdBktMetaProg] at *
    try simp only [clientResult_rdBktMetaProg, hrep.bkt_actCode b hb] at *
  all_goals first
    | exact hval
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 3) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 1) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 2) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 4) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 4) (by omega)
    | (simp only [hrep.bkt_r b hb, hrep.bkt_head b hb,
          hrep.bkt_actBlk b hb (by omega : bp.actCode b ≠ 0)] at *
       first
       | exact ⟨bp, hval, hfr, hrep, hcv, hb, (by omega : bp.actCode b ≠ 0),
           (by omega : bp.actCode b ≤ L.K), rfl, rfl, rfl, rfl, hprom_q⟩
       | exact ⟨bp, hval, hfr, hrep, hcv, hb, by omega, rfl, rfl, rfl⟩)

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
