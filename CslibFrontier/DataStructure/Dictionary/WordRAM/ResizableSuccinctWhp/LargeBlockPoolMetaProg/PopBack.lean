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
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Queries
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pop-Back Metadata Programs for `BlockPoolState`

Implements the two-stage pop-back metadata transition (`prepPopBktBackMetaProg` and
`commitPopBktBackMetaProg`) over `BlockPoolLayout`, together with `Memory.FramedTriple`
specifications (preserving `BktMetaOtherFrame`) and parameter-free `RealizesBounded .exact`
(`work = 0`) certificates.

## Main definitions & results

- `encOptSwap`: encodes `Option PhysSwap` as `ℕ × (ℕ × ℕ)`.
- `swapTailCoordsProg`, `swapTailCoordsProg_framedTriple`, `realizesBounded_swapTailCoords`:
  swap two live tail coordinates in `tailRingReg` / `tailOwnerReg` (`cost ≤ 44`).
- `freeTbProg`, `freeTbProg_framedTriple`, `realizesBounded_freeTb`: push a tail-block ID
  back onto `freeTbStack` (`cost ≤ 6`).
- `prepPopBktBackMetaProg`: compiles `BlockPoolState.prepPopBktBack` (`cost ≤ 56`).
- `memoryCost_prepPopBktBackMetaProg`: unconditional lower bound `1 ≤ memoryCost`.
- `PrepPopBktBackMetaPre`: safety precondition for `prepPopBktBackMetaProg` realization.
- `prepPopBktBackMetaProg_framedTriple`: `Memory.FramedTriple` preserving `BktMetaOtherFrame`.
- `realizesBounded_prepPopBktBackMeta`: parameter-free `RealizesBounded .exact` certificate.
- `commitPopBktBackMetaProg`: compiles `BlockPoolState.commitPopBktBack` (`cost ≤ 32`).
- `CommitPopBktBackMetaPre`: safety precondition for `commitPopBktBackMetaProg` realization.
- `commitPopBktBackMetaProg_framedTriple`: `Memory.FramedTriple` preserving `BktMetaOtherFrame`.
- `realizesBounded_commitPopBktBackMeta`: parameter-free `RealizesBounded .exact` certificate.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-- Encodes `Option PhysSwap` into `ℕ × (ℕ × ℕ)` (`0` for `none`, `(1, (p₁, p₂))` for `some`). -/
@[expose] def encOptSwap : Option PhysSwap → ℕ × (ℕ × ℕ)
  | none => (0, (0, 0))
  | some sw => (1, (sw.p₁, sw.p₂))

private def swapTailReadProg :
    BlockPoolLayout × (ℕ × ℕ) → Memory.Prog (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))
  | (L, (t₁, t₂)) => do
    let b₁ ← rdTailOwnerProg (L, 2 * t₁)
    let rk₁ ← rdTailOwnerProg (L, 2 * t₁ + 1)
    let b₂ ← rdTailOwnerProg (L, 2 * t₂)
    let rk₂ ← rdTailOwnerProg (L, 2 * t₂ + 1)
    let P₁ ← rdTailRingIdxProg (L, 6 * L.M * L.K + 2 * (t₁ / L.K) + 1)
    let P₂ ← rdTailRingIdxProg (L, 6 * L.M * L.K + 2 * (t₂ / L.K) + 1)
    let ep₁ ← effBlkProg (L, (P₁, t₁ % L.K))
    let ep₂ ← effBlkProg (L, (P₂, t₂ % L.K))
    pure (b₁, (rk₁, (b₂, (rk₂, (ep₁ * L.K + t₁ % L.K, ep₂ * L.K + t₂ % L.K)))))

/-- Swap two live tail-slot coordinates `(t₁, t₂)` in `tailRingReg` and `tailOwnerReg`. -/
def swapTailCoordsProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, (t₁, t₂)) => do
    if t₁ = t₂ then
      pure (0, (0, 0))
    else
      let (b₁, (rk₁, (b₂, (rk₂, ps)))) ← swapTailReadProg (L, (t₁, t₂))
      bindTailSlotProg (L, (b₁, (rk₁, t₂)))
      bindTailSlotProg (L, (b₂, (rk₂, t₁)))
      pure (1, ps)

private theorem liveTail_coords_aux {w t : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hval : L.Valid w) (hrep : BlockPoolRep L bp m) (hcv : bp.CoreValid)
    (ht : bp.LiveTail t) :
    t < 8 * L.M * L.K ∧ bp.tailOwnerBkt t < L.M ∧ bp.tailOwnerRing t < 6 * L.K ∧
    L.rdTailOwnerBkt m t = bp.tailOwnerBkt t ∧ L.rdTailOwnerRing m t = bp.tailOwnerRing t ∧
    readPacked L.tailRingBase L.ptrBits L.w m (6 * L.M * L.K + 2 * (t / L.K) + 1) =
      bp.tbPhysBlk (t / bp.K) ∧
    (∀ t₂, bp.LiveTail t₂ → t ≠ t₂ →
      bp.tailOwnerBkt t ≠ bp.tailOwnerBkt t₂ ∨ bp.tailOwnerRing t ≠ bp.tailOwnerRing t₂) ∧
    Fits w (bp.effBlk (bp.tbPhysBlk (t / bp.K)) (t % bp.K) * L.K + t % L.K) ∧
    t / L.K < 8 * L.M ∧ bp.tbPhysBlk (t / bp.K) ≤ bp.bFull := by
  have hK := hrep.K_eq
  have hM := hrep.M_eq
  obtain ⟨b, hb, k, hk1, hk2, htr⟩ := ht
  have htf := hcv.tail_fwd b hb k hk1 hk2
  dsimp only at htf
  rw [htr] at htf
  have h_rb := (hcv.bkt_bounds b hb).2.1
  have hbo : bp.tailOwnerBkt t = b := htf.2.2.2.2.1
  have hrko : bp.tailOwnerRing t = (bp.head b + k) % (6 * bp.K) := htf.2.2.2.2.2
  have htb_p0 := hrep.tbPhysBlk _ htf.2.1 (htf.2.2.2.1.imp And.left (fun h => h.2.1))
  unfold BlockPoolLayout.rdTbPhysBlk at htb_p0
  rw [htf.2.2.1] at htb_p0
  have htb_p : readPacked L.tailRingBase L.ptrBits L.w m (6 * L.M * L.K + 2 * (t / L.K) + 1) =
      bp.tbPhysBlk (t / bp.K) := by
    simpa only [← hK] using htb_p0
  have ht_lt : t < 8 * L.M * L.K := hM ▸ hK ▸ htf.1
  have hdiv_lt : t / L.K < 8 * L.M := (Nat.div_lt_iff_lt_mul hval.K_pos).mpr ht_lt
  have hphys_lt : bp.physOfTail t < 2 ^ w := by
    have hp := hcv.toPhys_lt hb
      (by unfold BlockPoolState.bktCount
          omega : bp.q b * bp.K + k < bp.bktCount b)
    rw [bp.toPhys_tailRing hk1, htr] at hp
    exact hp.trans (hval.hwEq ▸ hrep.nSide_fits)
  have heff_lt : Fits w (bp.effBlk (bp.tbPhysBlk (t / bp.K)) (t % bp.K) * L.K + t % L.K) := by
    unfold Fits
    simpa only [BlockPoolState.physOfTail, ← hK] using hphys_lt
  refine ⟨ht_lt, hM ▸ hbo ▸ hb, hK ▸ hrko ▸ Nat.mod_lt _ (Nat.mul_pos (by decide) hcv.K_pos),
    hrep.tailOwnerBkt t ⟨b, hb, k, hk1, hk2, htr⟩,
    hrep.tailOwnerRing t ⟨b, hb, k, hk1, hk2, htr⟩, htb_p, fun t₂ ht₂ hne => ?_,
    heff_lt, hdiv_lt, htf.2.1⟩
  by_contra hcon
  rw [not_or, not_ne_iff, not_ne_iff] at hcon
  obtain ⟨b₂, hb₂, k₂, hk1₂, hk2₂, htr₂⟩ := ht₂
  have htf₂ := hcv.tail_fwd b₂ hb₂ k₂ hk1₂ hk2₂
  dsimp only at htf₂
  rw [htr₂] at htf₂
  rw [htf₂.2.2.2.2.1, htf₂.2.2.2.2.2, hbo, hrko] at hcon
  obtain ⟨hb_eq, hrk_eq⟩ := hcon
  subst hb_eq
  exact hne (by rw [← htr, ← htr₂, hrk_eq])

private theorem swapTail_pres_bkt {w t₁ t₂ : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ t : Memory.State} (hval : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hm : Memory.Modifies (L.tailRingReg ∪ L.tailOwnerReg) s₀ t)
    (htr_new : ∀ b < L.M, ∀ k, (bp.swapTailCoords t₁ t₂).1.actCur b ≤ k →
      k < (bp.swapTailCoords t₁ t₂).1.r b →
      L.rdTailRing t.mem b (((bp.swapTailCoords t₁ t₂).1.head b + k) % (6 * L.K)) =
        (bp.swapTailCoords t₁ t₂).1.tailRing b
          (((bp.swapTailCoords t₁ t₂).1.head b + k) % (6 * L.K))) :
    let bp' := (bp.swapTailCoords t₁ t₂).1
    (∀ b < L.M, L.rdBktMeta t.mem (L.bktStride * b + 0) = bp'.q b) ∧
    (∀ b < L.M, L.rdBktMeta t.mem (L.bktStride * b + 1) = bp'.r b) ∧
    (∀ b < L.M, L.rdBktMeta t.mem (L.bktStride * b + 2) = bp'.head b) ∧
    (∀ b < L.M, L.rdBktMeta t.mem (L.bktStride * b + 3) = bp'.actCode b) ∧
    (∀ b < L.M, bp'.actCode b ≠ 0 → L.rdBktMeta t.mem (L.bktStride * b + 4) = bp'.actBlk b) ∧
    (∀ b < L.M, ∀ vp < bp'.q b, L.rdSlabOf t.mem b vp = bp'.slabOf b vp) ∧
    (∀ b < L.M, ∀ k, bp'.actCur b ≤ k → k < bp'.r b →
      L.rdTailRing t.mem b ((bp'.head b + k) % (6 * L.K)) =
        bp'.tailRing b ((bp'.head b + k) % (6 * L.K))) := by
  have hd := hval.disj_pairs
  have huf := bp.swapTailCoords_unchanged t₁ t₂
  have hbm_e : ∀ {idx : ℕ}, idx < L.bktStride * L.M →
      L.rdBktMeta t.mem idx = L.rdBktMeta s₀.mem idx := fun hi =>
    rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.1
      (Set.disjoint_union_left.mpr ⟨hd.2.1.2.1.symm, hd.2.1.2.2.2.symm⟩) hi hm
  have hsl_e : ∀ {idx : ℕ}, idx < L.M * L.maxSlabs →
      readPacked L.slabOfBase L.ptrBits L.w t.mem idx =
        readPacked L.slabOfBase L.ptrBits L.w s₀.mem idx := fun hi =>
    rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.1
      (Set.disjoint_union_left.mpr ⟨hd.2.2.1.1.symm, hd.2.2.1.2.2.symm⟩) hi hm
  refine ⟨fun b hb => (hbm_e (BlockPoolLayout.bktMeta_idx_lt hval hb (by omega))).trans
      ((hrep.bkt_q b hb).trans (congrFun huf.q b).symm),
    fun b hb => (hbm_e (BlockPoolLayout.bktMeta_idx_lt hval hb (by omega))).trans
      ((hrep.bkt_r b hb).trans (congrFun huf.r b).symm),
    fun b hb => (hbm_e (BlockPoolLayout.bktMeta_idx_lt hval hb (by omega))).trans
      ((hrep.bkt_head b hb).trans (congrFun huf.head b).symm),
    fun b hb => (hbm_e (BlockPoolLayout.bktMeta_idx_lt hval hb (by omega))).trans
      ((hrep.bkt_actCode b hb).trans (congrFun huf.actCode b).symm),
    fun b hb hn => (hbm_e (BlockPoolLayout.bktMeta_idx_lt hval hb (by omega))).trans
      ((hrep.bkt_actBlk b hb (huf.actCode ▸ hn)).trans (congrFun huf.actBlk b).symm),
    fun b hb vp hvp => (hsl_e (BlockPoolLayout.slabOf_idx_lt hb (hrep.maxSlabs_eq ▸
      (huf.q ▸ hvp).trans_le (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).1))).trans
      ((hrep.bkt_slabOf b hb vp (huf.q ▸ hvp)).trans (congrFun (congrFun huf.slabOf b) vp).symm),
    htr_new⟩

private theorem swapTail_pres_blk {w t₁ t₂ : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ t : Memory.State} (hval : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hm : Memory.Modifies (L.tailRingReg ∪ L.tailOwnerReg) s₀ t) :
    let bp' := (bp.swapTailCoords t₁ t₂).1
    (∀ P ≤ bp'.bFull, L.rdBlkTag t.mem P = bp'.blkTag P) ∧
    (∀ P < bp'.bFull, L.rdBlkMeta1 t.mem P = bp'.blkMeta1 P) ∧
    (∀ P ≤ bp'.bFull, L.rdBlkMeta2 t.mem P = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, L.rdUnresStack t.mem i = bp'.unresStack i) := by
  have hd := hval.disj_pairs
  have huf := bp.swapTailCoords_unchanged t₁ t₂
  have hbk_e : ∀ {idx : ℕ}, idx < 4 * L.maxBlks →
      readPacked L.blkBase L.ptrBits L.w t.mem idx =
        readPacked L.blkBase L.ptrBits L.w s₀.mem idx := fun hi =>
    rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.1
      (Set.disjoint_union_left.mpr ⟨hd.2.2.2.1.1, hd.2.2.2.2.symm⟩) hi hm
  have hBf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have hbf_eq : (bp.swapTailCoords t₁ t₂).1.bFull = bp.bFull := by
    simp only [BlockPoolState.bFull, huf.nSide, huf.K]
  exact ⟨fun P hP => (hbk_e (by omega)).trans ((hrep.blkTag P (hbf_eq ▸ hP)).trans
      (congrFun huf.blkTag P).symm),
    fun P hP => (hbk_e (by omega)).trans ((hrep.blkMeta1 P (hbf_eq ▸ hP)).trans
      (congrFun huf.blkMeta1 P).symm),
    fun P hP => (hbk_e (by omega)).trans ((hrep.blkMeta2 P (hbf_eq ▸ hP)).trans
      (congrFun huf.blkMeta2 P).symm),
    fun i hi => by
      have hi' : i < bp.unresLen := huf.unresLen ▸ hi
      have hi_lt : i < L.maxBlks := hi'.trans_le
        (hcv.unresLen_le_bFull.trans (hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)).le)
      exact (hbk_e (by omega)).trans
        ((hrep.unresStack i hi').trans (congrFun huf.unresStack i).symm)⟩

private theorem swapTailCoords_ring_case {w t₁ t₂ b k : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ t : Memory.State} (hval : L.Valid w)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (ht₁ : bp.LiveTail t₁)
    (ht₂ : bp.LiveTail t₂) (hne : t₁ ≠ t₂) (hb : b < L.M)
    (htr : ∀ b' < L.M, ∀ rk < 6 * L.K, L.rdTailRing t.mem b' rk =
      if b' = bp.tailOwnerBkt t₂ ∧ rk = bp.tailOwnerRing t₂ then t₁
      else if b' = bp.tailOwnerBkt t₁ ∧ rk = bp.tailOwnerRing t₁ then t₂
      else L.rdTailRing s₀.mem b' rk)
    (hk1 : (bp.swapTailCoords t₁ t₂).1.actCur b ≤ k)
    (hk2 : k < (bp.swapTailCoords t₁ t₂).1.r b) :
    L.rdTailRing t.mem b (((bp.swapTailCoords t₁ t₂).1.head b + k) % (6 * L.K)) =
      (bp.swapTailCoords t₁ t₂).1.tailRing b
        (((bp.swapTailCoords t₁ t₂).1.head b + k) % (6 * L.K)) := by
  have huf := bp.swapTailCoords_unchanged t₁ t₂
  obtain ⟨_, htr_live, _, _⟩ := hcv.swapTailCoords_coreValid ht₁ ht₂
  rw [huf.r] at hk2
  rw [huf.head]
  rw [BlockPoolState.actCur_of_eq huf.K (congrFun huf.actCode b)] at hk1
  have hrk_lt : (bp.head b + k) % (6 * L.K) < 6 * L.K :=
    Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos)
  rw [htr b hb _ hrk_lt, ← hrep.K_eq,
    htr_live b (hrep.M_eq ▸ hb) k hk1 hk2, Equiv.swap_apply_def]
  have htf := hcv.tail_fwd b (hrep.M_eq ▸ hb) k hk1 hk2
  dsimp only at htf
  by_cases h2 : b = bp.tailOwnerBkt t₂ ∧ (bp.head b + k) % (6 * bp.K) = bp.tailOwnerRing t₂
  · have heq : bp.tailRing b ((bp.head b + k) % (6 * bp.K)) = t₂ := by
      rw [h2.2, h2.1]
      exact hcv.liveTail_owner_ring_eq ht₂
    rw [ite_eq_left h2, ite_eq_right (fun h => hne (h.symm.trans heq)), ite_eq_left heq]
  · rw [ite_eq_right h2]
    by_cases h1 : b = bp.tailOwnerBkt t₁ ∧ (bp.head b + k) % (6 * bp.K) = bp.tailOwnerRing t₁
    · have heq : bp.tailRing b ((bp.head b + k) % (6 * bp.K)) = t₁ := by
        rw [h1.2, h1.1]
        exact hcv.liveTail_owner_ring_eq ht₁
      rw [ite_eq_left h1, ite_eq_left heq]
    · have hne1 : bp.tailRing b ((bp.head b + k) % (6 * bp.K)) ≠ t₁ := fun hs =>
        h1 ⟨(hs ▸ htf.2.2.2.2.1).symm, (hs ▸ htf.2.2.2.2.2).symm⟩
      have hne2 : bp.tailRing b ((bp.head b + k) % (6 * bp.K)) ≠ t₂ := fun hs =>
        h2 ⟨(hs ▸ htf.2.2.2.2.1).symm, (hs ▸ htf.2.2.2.2.2).symm⟩
      rw [ite_eq_right h1, ite_eq_right hne1, ite_eq_right hne2]
      simpa only [← hrep.K_eq] using hrep.bkt_tailRing b hb k hk1 hk2

private theorem swapTail_rep_tailOwner {t₁ t₂ : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (ht₁ : bp.LiveTail t₁) (ht₂ : bp.LiveTail t₂)
    (htob : ∀ x < 8 * L.M * L.K, L.rdTailOwnerBkt t.mem x =
      if x = t₁ then bp.tailOwnerBkt t₂ else if x = t₂ then bp.tailOwnerBkt t₁
      else L.rdTailOwnerBkt s₀.mem x)
    (htor : ∀ x < 8 * L.M * L.K, L.rdTailOwnerRing t.mem x =
      if x = t₁ then bp.tailOwnerRing t₂ else if x = t₂ then bp.tailOwnerRing t₁
      else L.rdTailOwnerRing s₀.mem x) :
    let bp' := (bp.swapTailCoords t₁ t₂).1
    (∀ x, bp'.LiveTail x → L.rdTailOwnerBkt t.mem x = bp'.tailOwnerBkt x) ∧
    (∀ x, bp'.LiveTail x → L.rdTailOwnerRing t.mem x = bp'.tailOwnerRing x) := by
  have huf := bp.swapTailCoords_unchanged t₁ t₂
  obtain ⟨hcv', htr_live, hob', hor'⟩ := hcv.swapTailCoords_coreValid ht₁ ht₂
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  all_goals
    have hx_lt := (hcv'.liveTail_lt hx).trans_eq (by rw [huf.M, hrep.M_eq, huf.K, hrep.K_eq])
    try rw [hob']
    try rw [hor']
    rw [Equiv.swap_apply_def]
    split_ifs with hx1 hx2
    · first
      | exact (htob x hx_lt).trans (ite_eq_left hx1)
      | exact (htor x hx_lt).trans (ite_eq_left hx1)
    · first
      | exact (htob x hx_lt).trans ((ite_eq_right hx1).trans (ite_eq_left hx2))
      | exact (htor x hx_lt).trans ((ite_eq_right hx1).trans (ite_eq_left hx2))
    · have hx0 : bp.LiveTail x := by
        obtain ⟨b, hb, k, hk1, hk2, htr_x⟩ := hx
        rw [huf.M] at hb
        rw [huf.r] at hk2
        rw [BlockPoolState.actCur_of_eq huf.K (congrFun huf.actCode b)] at hk1
        have hr_eq := htr_live b hb k hk1 hk2
        rw [huf.K, huf.head] at htr_x
        rw [htr_x, Equiv.swap_apply_def] at hr_eq
        split_ifs at hr_eq
        · exact absurd hr_eq hx2
        · exact absurd hr_eq hx1
        · exact ⟨b, hb, k, hk1, hk2, hr_eq.symm⟩
      first
      | exact (htob x hx_lt).trans ((ite_eq_right hx1).trans ((ite_eq_right hx2).trans
          (hrep.tailOwnerBkt x hx0)))
      | exact (htor x hx_lt).trans ((ite_eq_right hx1).trans ((ite_eq_right hx2).trans
          (hrep.tailOwnerRing x hx0)))

private theorem swapTailCoordsProg_rep_aux {w t₁ t₂ : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (ht₁ : bp.LiveTail t₁)
    (ht₂ : bp.LiveTail t₂) (hne : t₁ ≠ t₂)
    (hm : Memory.Modifies (L.tailRingReg ∪ L.tailOwnerReg) s₀ t)
    (htr : ∀ b < L.M, ∀ rk < 6 * L.K, L.rdTailRing t.mem b rk =
      if b = bp.tailOwnerBkt t₂ ∧ rk = bp.tailOwnerRing t₂ then t₁
      else if b = bp.tailOwnerBkt t₁ ∧ rk = bp.tailOwnerRing t₁ then t₂
      else L.rdTailRing s₀.mem b rk)
    (hftb : ∀ i < 8 * L.M, L.rdFreeTbStack t.mem i = L.rdFreeTbStack s₀.mem i ∧
      L.rdTbPhysBlk t.mem i = L.rdTbPhysBlk s₀.mem i)
    (htob : ∀ x < 8 * L.M * L.K, L.rdTailOwnerBkt t.mem x =
      if x = t₁ then bp.tailOwnerBkt t₂ else if x = t₂ then bp.tailOwnerBkt t₁
      else L.rdTailOwnerBkt s₀.mem x)
    (htor : ∀ x < 8 * L.M * L.K, L.rdTailOwnerRing t.mem x =
      if x = t₁ then bp.tailOwnerRing t₂ else if x = t₂ then bp.tailOwnerRing t₁
      else L.rdTailOwnerRing s₀.mem x) :
    BlockPoolRep L (bp.swapTailCoords t₁ t₂).1 t.mem := by
  have hd := hval.disj_pairs
  have huf := bp.swapTailCoords_unchanged t₁ t₂
  have hpr := swapTail_pres_bkt (t₁ := t₁) (t₂ := t₂) hval hfr hrep hcv hm
    fun b hb k hk1 hk2 => swapTailCoords_ring_case hval hrep hcv ht₁ ht₂ hne hb htr hk1 hk2
  have hpb := swapTail_pres_blk (t₁ := t₁) (t₂ := t₂) hval hfr hrep hcv hm
  have hpto := swapTail_rep_tailOwner hrep hcv ht₁ ht₂ htob htor
  have he : ∀ {j : ℕ}, j < 8 → t.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j) := fun hj =>
    hdr_eq_of_modifies_disj hfr hj (Set.disjoint_union_left.mpr
      ⟨hd.1.2.2.1.symm, hd.1.2.2.2.2.symm⟩) hm
  refine ⟨huf.M.trans hrep.M_eq, huf.K.trans hrep.K_eq, huf.maxSlabs.trans hrep.maxSlabs_eq,
    huf.nSide ▸ hrep.nSide_lt, huf.nSide ▸ hrep.nSide_fits,
    (he (by omega)).trans (hrep.hdr_nSide.trans huf.nSide.symm),
    (he (by omega)).trans (hrep.hdr_unresLen.trans huf.unresLen.symm),
    (he (by omega)).trans (hrep.hdr_tbHighWater.trans huf.tbHighWater.symm),
    (he (by omega)).trans (hrep.hdr_freeTbTop.trans huf.freeTbTop.symm),
    (he (by omega)).trans (hrep.hdr_topSwapAct.trans huf.topSwapAct.symm),
    (he (by omega)).trans (hrep.hdr_topSwapSrc.trans huf.topSwapSrc.symm),
    (he (by omega)).trans (hrep.hdr_topSwapDst.trans huf.topSwapDst.symm),
    (he (by omega)).trans (hrep.hdr_topSwapCur.trans huf.topSwapCur.symm),
    hpr.1, hpr.2.1, hpr.2.2.1, hpr.2.2.2.1, hpr.2.2.2.2.1, hpr.2.2.2.2.2.1,
    hpr.2.2.2.2.2.2, hpb.1, hpb.2.1, hpb.2.2.1, hpb.2.2.2, fun i hi => ?_, fun P hP ht => ?_,
    hpto.1, hpto.2⟩
  · have hi' : i < bp.freeTbTop := huf.freeTbTop ▸ hi
    exact (hftb i (hrep.M_eq ▸ hi'.trans_le hcv.freeTbTop_le_max)).1.trans
      ((hrep.freeTbStack i hi').trans (congrFun huf.freeTbStack i).symm)
  · have hP' : P ≤ bp.bFull := by simpa only [BlockPoolState.bFull, huf.nSide, huf.K] using hP
    have ht' : bp.blkTag P = 0 ∨ bp.blkTag P = 2 := by rwa [← huf.blkTag]
    have htb_lt := (hcv.tbAlloc.tb_fwd P hP' ht').1.trans_le hcv.tbAlloc.tbHighWater_le_max
    rw [huf.blkMeta2, huf.tbPhysBlk]
    exact (hftb (bp.blkMeta2 P) (hrep.M_eq ▸ htb_lt)).2.trans (hrep.tbPhysBlk P hP' ht')

private theorem swapTail_combine_ite {P₁ P₂ : Prop} [Decidable P₁] [Decidable P₂]
    {α : Type*} {a₁ a₂ b₁ b₂ b₃ : α}
    (ha1 : P₁ → a₁ = b₁) (ha1n : ¬P₁ → a₁ = a₂)
    (ha2 : P₂ → a₂ = b₂) (ha2n : ¬P₂ → a₂ = b₃) :
    a₁ = if P₁ then b₁ else if P₂ then b₂ else b₃ := by
  by_cases h1 : P₁
  · rw [ite_eq_left h1]
    exact ha1 h1
  · rw [ite_eq_right h1, ha1n h1]
    by_cases h2 : P₂
    · rw [ite_eq_left h2]
      exact ha2 h2
    · rw [ite_eq_right h2]
      exact ha2n h2

private theorem swapTailRead_ft {w t₁ t₂ : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (ht₁ : bp.LiveTail t₁) (ht₂ : bp.LiveTail t₂) :
    Memory.FramedTriple w s₀ (swapTailReadProg (L, (t₁, t₂))) 20 ∅ fun r t =>
      r = (bp.tailOwnerBkt t₁, (bp.tailOwnerRing t₁, (bp.tailOwnerBkt t₂, (bp.tailOwnerRing t₂,
        (bp.physOfTail t₁, bp.physOfTail t₂))))) ∧ t = s₀ := by
  have hK := hrep.K_eq
  have c1 := liveTail_coords_aux hval hrep hcv ht₁
  have c2 := liveTail_coords_aux hval hrep hcv ht₂
  have hb_tr := (BlockPoolLayout.inFrontier_bounds hfr).2.2.2.1
  have h_16 : 16 * L.M * L.K = 2 * (8 * L.M * L.K) := by ring
  have r1 := ft_rdTailOwner hval hfr (by omega : 2 * t₁ < 16 * L.M * L.K)
  have r2 := ft_rdTailOwner hval hfr (by omega : 2 * t₁ + 1 < 16 * L.M * L.K)
  have r3 := ft_rdTailOwner hval hfr (by omega : 2 * t₂ < 16 * L.M * L.K)
  have r4 := ft_rdTailOwner hval hfr (by omega : 2 * t₂ + 1 < 16 * L.M * L.K)
  have r5 := ft_rdPacked hval hb_tr (BlockPoolLayout.tb_idx_lt c1.2.2.2.2.2.2.2.2.1).2
  have r6 := ft_rdPacked hval hb_tr (BlockPoolLayout.tb_idx_lt c2.2.2.2.2.2.2.2.2.1).2
  unfold BlockPoolLayout.rdTailOwnerBkt BlockPoolLayout.rdTailOwnerRing at c1 c2
  rw [c1.2.2.2.1] at r1
  rw [c1.2.2.2.2.1] at r2
  rw [c2.2.2.2.1] at r3
  rw [c2.2.2.2.2.1] at r4
  rw [c1.2.2.2.2.2.1] at r5
  rw [c2.2.2.2.2.2.1] at r6
  unfold swapTailReadProg
  dsimp only
  refine (show Memory.FramedTriple w s₀ _
    (2 + (2 + (2 + (2 + (2 + (2 + (4 + (4 + 0)))))))) ∅ _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call_eq r1 (Set.empty_subset _) (Memory.FramedTriple.call_eq r2
    (Set.empty_subset _) (Memory.FramedTriple.call_eq r3 (Set.empty_subset _)
    (Memory.FramedTriple.call_eq r4 (Set.empty_subset _) (Memory.FramedTriple.call_eq r5
    (Set.empty_subset _) (Memory.FramedTriple.call_eq r6 (Set.empty_subset _)
    (Memory.FramedTriple.call_eq (effBlkProg_framedTriple hfr hrep
      (bp.tbPhysBlk (t₁ / bp.K)) (t₁ % L.K)) (Set.empty_subset _)
    (Memory.FramedTriple.call_eq (effBlkProg_framedTriple hfr hrep
      (bp.tbPhysBlk (t₂ / bp.K)) (t₂ % L.K)) (Set.empty_subset _) ?_)))))))
  exact Memory.FramedTriple.pure ⟨by simp only [BlockPoolState.physOfTail, ← hK], rfl⟩

/-- `FramedTriple` specification for `swapTailCoordsProg` (`cost ≤ 44`). -/
theorem swapTailCoordsProg_framedTriple {w t₁ t₂ : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w)
    (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (ht₁ : bp.LiveTail t₁)
    (ht₂ : bp.LiveTail t₂) :
    Memory.FramedTriple w s₀ (swapTailCoordsProg (L, (t₁, t₂))) 44
      (L.tailRingReg ∪ L.tailOwnerReg) fun r t =>
      r = encOptSwap (bp.swapTailCoords t₁ t₂).2 ∧ t.frontier = s₀.frontier ∧
      Memory.WellFormed w t ∧ BlockPoolRep L (bp.swapTailCoords t₁ t₂).1 t.mem := by
  have c1 := liveTail_coords_aux hval hrep hcv ht₁
  have c2 := liveTail_coords_aux hval hrep hcv ht₂
  unfold swapTailCoordsProg
  refine Memory.FramedTriple.ite (fun heq => ?_) (fun hne => ?_)
  · subst heq
    rw [bp.swapTailCoords_self]
    exact (Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl, hwf, hrep⟩).mono (by omega) fun _ _ h => h
  · rw [bp.swapTailCoords_snd, ite_eq_right hne]
    refine (show Memory.FramedTriple w s₀ _ (20 + (12 + (12 + 0)))
      (L.tailRingReg ∪ L.tailOwnerReg) _ from ?_).mono (by decide) fun _ _ h => h
    refine Memory.FramedTriple.call_eq (swapTailRead_ft hval hfr hrep hcv ht₁ ht₂)
      (Set.empty_subset _) ?_
    refine Memory.FramedTriple.call (bindTailSlotProg_framedTriple hval hwf hfr c1.2.1 c1.2.2.1
      c2.1) Set.Subset.rfl fun _ s1 ⟨_, f1, hw1, ht1r, ht1_ne, hft1, hob1, hor1, ho1_ne⟩ hm1 => ?_
    have hfr1 : L.inFrontier s1.frontier := f1 ▸ hfr
    refine Memory.FramedTriple.call (bindTailSlotProg_framedTriple hval hw1 hfr1 c2.2.1 c2.2.2.1
      c1.1) Set.Subset.rfl fun _ t ⟨_, ft, hwt, ht2r, ht2_ne, hft2, hob2, hor2, ho2_ne⟩ hm2 =>
      Memory.FramedTriple.pure (c := 0) ⟨rfl, ft.trans f1, hwt, ?_⟩
    exact swapTailCoordsProg_rep_aux hval hfr hrep hcv ht₁ ht₂ hne (hm1.trans hm2)
      (fun b hb rk hrk => swapTail_combine_ite
        (fun h => by rw [h.1, h.2, ht2r]) (fun h => ht2_ne b hb rk hrk (not_and_or.mp h))
        (fun h => by rw [h.1, h.2, ht1r]) (fun h => ht1_ne b hb rk hrk (not_and_or.mp h)))
      (fun i hi => ⟨(hft2 i hi).1.trans (hft1 i hi).1, (hft2 i hi).2.trans (hft1 i hi).2⟩)
      (fun x hx => swapTail_combine_ite
        (fun h => h ▸ hob2) (fun h => (ho2_ne x hx h).1)
        (fun h => h ▸ hob1) (fun h => (ho1_ne x hx h).1))
      (fun x hx => swapTail_combine_ite
        (fun h => h ▸ hor2) (fun h => (ho2_ne x hx h).2)
        (fun h => h ▸ hor1) (fun h => (ho1_ne x hx h).2))

private structure SwapTailPre (L : BlockPoolLayout) (bp : BlockPoolState) (s : Memory.State)
    (w t₁ t₂ : ℕ) : Prop where
  t1_lt : t₁ < 8 * L.M * L.K
  t2_lt : t₂ < 8 * L.M * L.K
  b1_lt : bp.tailOwnerBkt t₁ < L.M
  rk1_lt : bp.tailOwnerRing t₁ < 6 * L.K
  b2_lt : bp.tailOwnerBkt t₂ < L.M
  rk2_lt : bp.tailOwnerRing t₂ < 6 * L.K
  tob1 : readPacked L.tailOwnerBase L.ptrBits L.w s.mem (2 * t₁) = bp.tailOwnerBkt t₁
  tor1 : readPacked L.tailOwnerBase L.ptrBits L.w s.mem (2 * t₁ + 1) = bp.tailOwnerRing t₁
  tob2 : readPacked L.tailOwnerBase L.ptrBits L.w s.mem (2 * t₂) = bp.tailOwnerBkt t₂
  tor2 : readPacked L.tailOwnerBase L.ptrBits L.w s.mem (2 * t₂ + 1) = bp.tailOwnerRing t₂
  tb1 : readPacked L.tailRingBase L.ptrBits L.w s.mem (6 * L.M * L.K + 2 * (t₁ / L.K) + 1) =
    bp.tbPhysBlk (t₁ / bp.K)
  tb2 : readPacked L.tailRingBase L.ptrBits L.w s.mem (6 * L.M * L.K + 2 * (t₂ / L.K) + 1) =
    bp.tbPhysBlk (t₂ / bp.K)
  idx1_lt : 6 * L.M * L.K + 2 * (t₁ / L.K) + 1 < L.tailRingCap
  idx2_lt : 6 * L.M * L.K + 2 * (t₂ / L.K) + 1 < L.tailRingCap
  p1_fit : Fits w (bp.tbPhysBlk (t₁ / bp.K))
  p2_fit : Fits w (bp.tbPhysBlk (t₂ / bp.K))
  eff1_fit : Fits w (bp.effBlk (bp.tbPhysBlk (t₁ / bp.K)) (t₁ % L.K) * L.K + t₁ % L.K)
  eff2_fit : Fits w (bp.effBlk (bp.tbPhysBlk (t₂ / bp.K)) (t₂ % L.K) * L.K + t₂ % L.K)

private theorem swapTailCoords_realize_pre {w t₁ t₂ : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s : Memory.State} (hval : L.Valid w)
    (hrep : BlockPoolRep L bp s.mem) (hcv : bp.CoreValid) (ht₁ : bp.LiveTail t₁)
    (ht₂ : bp.LiveTail t₂) : SwapTailPre L bp s w t₁ t₂ := by
  have hK := hrep.K_eq
  have c1 := liveTail_coords_aux hval hrep hcv ht₁
  have c2 := liveTail_coords_aux hval hrep hcv ht₂
  unfold BlockPoolLayout.rdTailOwnerBkt BlockPoolLayout.rdTailOwnerRing at c1 c2
  have hBf_lt := hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  exact ⟨c1.1, c2.1, c1.2.1, c1.2.2.1, c2.2.1, c2.2.2.1, c1.2.2.2.1, c1.2.2.2.2.1, c2.2.2.2.1,
    c2.2.2.2.2.1, c1.2.2.2.2.2.1, c2.2.2.2.2.2.1,
    (BlockPoolLayout.tb_idx_lt c1.2.2.2.2.2.2.2.2.1).2,
    (BlockPoolLayout.tb_idx_lt c2.2.2.2.2.2.2.2.2.1).2,
    (c1.2.2.2.2.2.2.2.2.2.trans_lt hBf_lt).trans hval.fits_maxBlks,
    (c2.2.2.2.2.2.2.2.2.2.trans_lt hBf_lt).trans hval.fits_maxBlks,
    by simpa only [hK] using c1.2.2.2.2.2.2.2.1,
    by simpa only [hK] using c2.2.2.2.2.2.2.2.1⟩

private theorem realizesBounded_swapTailRead :
    RealizesBounded .exact swapTailReadProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (fun w (L, (t₁, t₂)) s =>
        ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
          bp.CoreValid ∧ bp.LiveTail t₁ ∧ bp.LiveTail t₂)
      (fun _ _ => 0) := by
  have hto := realizesBounded_rdTailOwner
  have htr := realizesBounded_rdTailRingIdx
  have heff := realizesBounded_effBlk
  realize
  all_goals
    rcases d with ⟨L, ⟨t₁, t₂⟩⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, ht₁, ht₂⟩ := h
    have hp := swapTailCoords_realize_pre hval hrep hcv ht₁ ht₂
    repeat first | rw [clientState_rdTailOwnerProg] at * | rw [clientState_rdTailRingIdxProg] at * |
      rw [clientState_effBlkProg] at *
    try simp only [clientResult_rdTailRingIdxProg, clientResult_effBlkProg hrep, hp.tb1, hp.tb2]
  all_goals first
    | exact hval | exact hp.idx1_lt | exact hp.idx2_lt
    | exact hp.eff1_fit | exact hp.eff2_fit
    | exact ⟨hval, hfr, hp.p1_fit, (Nat.mod_lt _ hval.K_pos).trans hval.fits_K⟩
    | exact ⟨hval, hfr, hp.p2_fit, (Nat.mod_lt _ hval.K_pos).trans hval.fits_K⟩
    | (have := hval.bounds_for_omega
       have := hval.fit_tailOwner
       have := hval.fits_tailRingCap
       have : 8 * L.M * L.K * 2 = 16 * L.M * L.K := by ring
       have := hp.t1_lt
       have := hp.t2_lt
       have := hp.idx1_lt
       have := hp.idx2_lt
       have := Nat.mod_lt t₁ hval.K_pos
       have := Nat.mod_lt t₂ hval.K_pos
       have := Nat.div_le_self t₁ L.K
       have := Nat.div_le_self t₂ L.K
       have := hp.p1_fit
       have := hp.p2_fit
       have := hp.eff1_fit
       have := hp.eff2_fit
       have := Nat.le_mul_of_pos_right (bp.effBlk (bp.tbPhysBlk (t₁ / bp.K)) (t₁ % L.K)) hval.K_pos
       have := Nat.le_mul_of_pos_right (bp.effBlk (bp.tbPhysBlk (t₂ / bp.K)) (t₂ % L.K)) hval.K_pos
       unfold Fits at *
       omega)

private theorem clientResult_swapTailRead {w t₁ t₂ : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s : Memory.State} (hval : L.Valid w)
    (hrep : BlockPoolRep L bp s.mem) (hcv : bp.CoreValid) (ht₁ : bp.LiveTail t₁)
    (ht₂ : bp.LiveTail t₂) :
    (Memory.spec 0).clientResult s (swapTailReadProg (L, (t₁, t₂))) =
      (bp.tailOwnerBkt t₁, (bp.tailOwnerRing t₁, (bp.tailOwnerBkt t₂, (bp.tailOwnerRing t₂,
        (bp.effBlk (bp.tbPhysBlk (t₁ / bp.K)) (t₁ % L.K) * L.K + t₁ % L.K,
         bp.effBlk (bp.tbPhysBlk (t₂ / bp.K)) (t₂ % L.K) * L.K + t₂ % L.K))))) := by
  have hp := swapTailCoords_realize_pre hval hrep hcv ht₁ ht₂
  unfold swapTailReadProg
  dsimp only
  rw [StateTransitionSpec.clientResult_bind, clientState_rdTailOwnerProg,
    clientResult_rdTailOwnerProg, hp.tob1]
  rw [StateTransitionSpec.clientResult_bind, clientState_rdTailOwnerProg,
    clientResult_rdTailOwnerProg, hp.tor1]
  rw [StateTransitionSpec.clientResult_bind, clientState_rdTailOwnerProg,
    clientResult_rdTailOwnerProg, hp.tob2]
  rw [StateTransitionSpec.clientResult_bind, clientState_rdTailOwnerProg,
    clientResult_rdTailOwnerProg, hp.tor2]
  rw [StateTransitionSpec.clientResult_bind, clientState_rdTailRingIdxProg,
    clientResult_rdTailRingIdxProg, hp.tb1]
  rw [StateTransitionSpec.clientResult_bind, clientState_rdTailRingIdxProg,
    clientResult_rdTailRingIdxProg, hp.tb2]
  rw [StateTransitionSpec.clientResult_bind, clientState_effBlkProg, clientResult_effBlkProg hrep]
  rw [StateTransitionSpec.clientResult_bind, clientState_effBlkProg, clientResult_effBlkProg hrep]
  rfl

/-- Bounded realization for `swapTailCoordsProg`. -/
theorem realizesBounded_swapTailCoords :
    RealizesBounded .exact swapTailCoordsProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w (L, (t₁, t₂)) s =>
        ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
          bp.CoreValid ∧ bp.LiveTail t₁ ∧ bp.LiveTail t₂)
      (fun _ _ => 0) := by
  have hrd := realizesBounded_swapTailRead
  have hbd := realizesBounded_bindTailSlot
  realize
  all_goals
    rcases d with ⟨L, ⟨t₁, t₂⟩⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, ht₁, ht₂⟩ := h
    have hp := swapTailCoords_realize_pre hval hrep hcv ht₁ ht₂
    try simp only [clientResult_swapTailRead hval hrep hcv ht₁ ht₂] at *
  all_goals first
    | exact ⟨bp, hval, hfr, hrep, hcv, ht₁, ht₂⟩
    | exact hval
    | exact Nat.one_lt_two_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 11) hval.eleven_le_w))
    | (have := hval.bounds_for_omega
       have := hval.fits_tailRingCap
       have := hp.b1_lt
       have := hp.b2_lt
       have := hp.t1_lt
       have := hp.t2_lt
       have := hp.rk1_lt
       have := hp.rk2_lt
       have := hp.p1_fit
       have := hp.p2_fit
       have := hp.eff1_fit
       have := hp.eff2_fit
       unfold Fits at *
       omega)

/-- Remove index `idx` from `unresStack` via swap-with-last (`cost ≤ 14`). -/
def unresRemoveAtProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, idx) => do
    let ulen ← Memory.read (L.hdrBase + 1)
    let lastIdx := ulen - 1
    let P_last ← rdBlkArrProg (L, 4 * lastIdx + 3)
    Memory.write (L.hdrBase + 1) lastIdx
    wrBlkArrProg (L, (4 * idx + 3, P_last))
    if idx < lastIdx then
      wrBlkArrProg (L, (4 * P_last + 1, idx))
    else
      pure ()

private structure UnresRmStepPost (L : BlockPoolLayout) (idx : ℕ) (s₀ s₁ s₂ : Memory.State) :
    Prop where
  hm1 : Memory.Modifies L.hdrReg s₀ s₁
  f1 : s₁.frontier = s₀.frontier
  h1 : s₁.mem (L.hdrBase + 1) = s₀.mem (L.hdrBase + 1) - 1
  h1_ne : ∀ a ≠ L.hdrBase + 1, s₁.mem a = s₀.mem a
  hm2 : Memory.Modifies L.blkReg s₁ s₂
  f2 : s₂.frontier = s₁.frontier
  h2 : readPacked L.blkBase L.ptrBits L.w s₂.mem (4 * idx + 3) =
    L.rdUnresStack s₀.mem (s₀.mem (L.hdrBase + 1) - 1)
  h2_ne : ∀ ix ≠ 4 * idx + 3, readPacked L.blkBase L.ptrBits L.w s₂.mem ix =
    readPacked L.blkBase L.ptrBits L.w s₁.mem ix

private theorem unresRemoveAt_tail_ft {w idx : ℕ} {L : BlockPoolLayout}
    {s₀ s₁ s₂ : Memory.State} (hval : L.Valid w) (hw2 : Memory.WellFormed w s₂)
    (hfr : L.inFrontier s₀.frontier) (hu_le : s₀.mem (L.hdrBase + 1) ≤ L.maxBlks)
    (hidx : idx < s₀.mem (L.hdrBase + 1))
    (hPl : L.rdUnresStack s₀.mem (s₀.mem (L.hdrBase + 1) - 1) < L.maxBlks)
    (up : UnresRmStepPost L idx s₀ s₁ s₂) :
    let lastIdx := s₀.mem (L.hdrBase + 1) - 1
    let P_last := L.rdUnresStack s₀.mem lastIdx
    Memory.FramedTriple w s₂ (if idx < lastIdx then wrBlkArrProg (L, (4 * P_last + 1, idx))
      else pure ()) 4 (L.hdrReg ∪ L.blkReg) fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      t.mem (L.hdrBase + 1) = lastIdx ∧
      (∀ j < 8, j ≠ 1 → t.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j)) ∧
      (∀ Q < L.maxBlks, L.rdBlkTag t.mem Q = L.rdBlkTag s₀.mem Q ∧
        L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 s₀.mem Q) ∧
      L.rdUnresStack t.mem idx = P_last ∧
      (∀ i < L.maxBlks, i ≠ idx → L.rdUnresStack t.mem i = L.rdUnresStack s₀.mem i) ∧
      (∀ Q < L.maxBlks, L.rdBlkMeta1 t.mem Q =
        if idx < lastIdx ∧ Q = P_last then idx else L.rdBlkMeta1 s₀.mem Q) := by
  have hd := hval.disj_pairs
  have hfr1 : L.inFrontier s₁.frontier := up.f1 ▸ hfr
  have hfr2 : L.inFrontier s₂.frontier := up.f2 ▸ hfr1
  have hb2_rd : ∀ {ix : ℕ}, ix < 4 * L.maxBlks →
      readPacked L.blkBase L.ptrBits L.w s₁.mem ix =
        readPacked L.blkBase L.ptrBits L.w s₀.mem ix := fun hix =>
    rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.1 hd.1.2.2.2.1 hix up.hm1
  refine Memory.FramedTriple.ite (fun hlt => ?_) (fun hnl => ?_)
  · have w3 := ft_wrBlk hval hw2 hfr2
      (by omega : 4 * L.rdUnresStack s₀.mem (s₀.mem (L.hdrBase + 1) - 1) + 1 < 4 * L.maxBlks)
      ((hidx.trans_le hu_le).trans_le (ptr_bounds hval).2.2.2.2.2.2.1)
    refine w3.weaken Set.subset_union_right fun _ t ⟨_, ft, hwt, h3, h3_ne⟩ hm3 => by
      unfold BlockPoolLayout.rdBlkTag BlockPoolLayout.rdBlkMeta1 BlockPoolLayout.rdBlkMeta2
        BlockPoolLayout.rdUnresStack
      exact ⟨rfl, ft.trans (up.f2.trans up.f1), hwt,
        (hdr_eq_of_modifies_disj hfr2 (by omega) hd.1.2.2.2.1.symm hm3).trans
          ((hdr_eq_of_modifies_disj hfr1 (by omega) hd.1.2.2.2.1.symm up.hm2).trans up.h1),
        fun j hj _ => (hdr_eq_of_modifies_disj hfr2 hj hd.1.2.2.2.1.symm hm3).trans
          ((hdr_eq_of_modifies_disj hfr1 hj hd.1.2.2.2.1.symm up.hm2).trans
            (up.h1_ne _ (by omega))),
        fun Q hQ => ⟨(h3_ne _ (by omega)).trans ((up.h2_ne _ (by omega)).trans (hb2_rd (by omega))),
          (h3_ne _ (by omega)).trans ((up.h2_ne _ (by omega)).trans (hb2_rd (by omega)))⟩,
        (h3_ne _ (by omega)).trans up.h2,
        fun i hi _ => (h3_ne _ (by omega)).trans ((up.h2_ne _ (by omega)).trans
          (hb2_rd (by omega))),
        fun Q hQ => if hqp : Q = L.rdUnresStack s₀.mem (s₀.mem (L.hdrBase + 1) - 1) then
          by rw [ite_eq_left ⟨hlt, hqp⟩, hqp, h3]
        else by rw [ite_eq_right (fun h => hqp h.2), h3_ne _ (by omega), up.h2_ne _ (by omega),
          hb2_rd (by omega)]⟩
  · refine (Memory.FramedTriple.pure (c := 0) ?_).mono (by omega) fun _ _ h => h
    unfold BlockPoolLayout.rdBlkTag BlockPoolLayout.rdBlkMeta1 BlockPoolLayout.rdBlkMeta2
      BlockPoolLayout.rdUnresStack
    exact ⟨rfl, up.f2.trans up.f1, hw2,
      (hdr_eq_of_modifies_disj hfr1 (by omega) hd.1.2.2.2.1.symm up.hm2).trans up.h1,
      fun j hj _ => (hdr_eq_of_modifies_disj hfr1 hj hd.1.2.2.2.1.symm up.hm2).trans
        (up.h1_ne _ (by omega)),
      fun Q hQ => ⟨(up.h2_ne _ (by omega)).trans (hb2_rd (by omega)),
        (up.h2_ne _ (by omega)).trans (hb2_rd (by omega))⟩,
      up.h2, fun i hi _ => (up.h2_ne _ (by omega)).trans (hb2_rd (by omega)), fun Q hQ => by
        rw [ite_eq_right (fun h => hnl h.1), up.h2_ne _ (by omega), hb2_rd (by omega)]⟩

/-- `FramedTriple` specification for `unresRemoveAtProg` (`cost ≤ 14`). -/
theorem unresRemoveAtProg_framedTriple {w idx : ℕ} {L : BlockPoolLayout}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hu_pos : 0 < s₀.mem (L.hdrBase + 1))
    (hu_le : s₀.mem (L.hdrBase + 1) ≤ L.maxBlks) (hidx : idx < s₀.mem (L.hdrBase + 1))
    (hPl : L.rdUnresStack s₀.mem (s₀.mem (L.hdrBase + 1) - 1) < L.maxBlks) :
    let lastIdx := s₀.mem (L.hdrBase + 1) - 1
    let P_last := L.rdUnresStack s₀.mem lastIdx
    Memory.FramedTriple w s₀ (unresRemoveAtProg (L, idx)) 14 (L.hdrReg ∪ L.blkReg) fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      t.mem (L.hdrBase + 1) = lastIdx ∧
      (∀ j < 8, j ≠ 1 → t.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j)) ∧
      (∀ Q < L.maxBlks, L.rdBlkTag t.mem Q = L.rdBlkTag s₀.mem Q ∧
        L.rdBlkMeta2 t.mem Q = L.rdBlkMeta2 s₀.mem Q) ∧
      L.rdUnresStack t.mem idx = P_last ∧
      (∀ i < L.maxBlks, i ≠ idx → L.rdUnresStack t.mem i = L.rdUnresStack s₀.mem i) ∧
      (∀ Q < L.maxBlks, L.rdBlkMeta1 t.mem Q =
        if idx < lastIdx ∧ Q = P_last then idx else L.rdBlkMeta1 s₀.mem Q) := by
  have hpb := ptr_bounds hval
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  set lastIdx := s₀.mem (L.hdrBase + 1) - 1
  unfold unresRemoveAtProg
  dsimp only
  refine (show Memory.FramedTriple w s₀ _ ((2 + (1 + (4 + 4))) + 1) (L.hdrReg ∪ L.blkReg) _ from
    ?_).mono (by omega) fun _ _ h => h
  refine Memory.FramedTriple.read_bind (by omega) ?_
  have r1 := ft_rdBlk hval hfr (by omega : 4 * lastIdx + 3 < 4 * L.maxBlks)
  refine Memory.FramedTriple.call_eq r1 (Set.empty_subset _) ?_
  have w1 := ft_wrHdr hwf hfr (j := 1) (by omega)
    (lt_trans (by omega : lastIdx < L.maxBlks) hval.fits_maxBlks)
  refine Memory.FramedTriple.call (c₂ := 8) w1 Set.subset_union_left
    fun _ s1 ⟨_, f1, hw1, h1, h1_ne⟩ hm1 => ?_
  have hfr1 : L.inFrontier s1.frontier := f1 ▸ hfr
  have w2 := ft_wrBlk hval hw1 hfr1 (by omega : 4 * idx + 3 < 4 * L.maxBlks)
    (hPl.trans_le hpb.2.2.2.2.2.2.1)
  refine Memory.FramedTriple.call (c₂ := 4) w2 Set.subset_union_right
    fun _ s2 ⟨_, f2, hw2, h2, h2_ne⟩ hm2 => ?_
  exact unresRemoveAt_tail_ft hval hw2 hfr hu_le hidx hPl ⟨hm1, f1, h1, h1_ne, hm2, f2, h2, h2_ne⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `unresRemoveAtProg`. -/
theorem realizesBounded_unresRemoveAt :
    RealizesBounded .exact unresRemoveAtProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, idx) s => L.Valid w ∧ L.inFrontier s.frontier ∧ 0 < s.mem (L.hdrBase + 1) ∧
        s.mem (L.hdrBase + 1) ≤ L.maxBlks ∧ idx < s.mem (L.hdrBase + 1) ∧
        L.rdUnresStack s.mem (s.mem (L.hdrBase + 1) - 1) < L.maxBlks) (fun _ _ => 0) := by
  have hbk_r := realizesBounded_rdBlkArr
  have hbk_w := realizesBounded_wrBlkArr
  realize
  all_goals
    rcases d with ⟨L, idx⟩
    obtain ⟨hval, hfr, hu0, hu_le, hidx, hPl⟩ := h
    have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
    have h11 := hval.eleven_le_w
    have hf : L.hdrBase + 8 < 2 ^ w := hval.hwEq ▸ hval.hfitRegs.1
    have := hval.bounds_for_omega
    have hP_fit : Fits w (L.rdUnresStack s.mem (s.mem (L.hdrBase + 1) - 1)) :=
      hPl.trans hval.fits_maxBlks
    simp only [clientResult_rdBlkArrProg] at *
    dsimp only [BlockPoolLayout.rdUnresStack] at *
  all_goals
    have h16 : 16 * L.M * L.K = 2 * (8 * L.M * L.K) := by ring
    unfold Fits at *
    omega

/-- Push tail-block ID `tb` back onto `freeTbStack` (`cost ≤ 6`). -/
def freeTbProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, tb) => do
    let ft ← Memory.read (L.hdrBase + 3)
    wrTailRingIdxProg (L, (6 * L.M * L.K + 2 * ft, tb))
    Memory.write (L.hdrBase + 3) (ft + 1)

/-- `FramedTriple` specification for `freeTbProg` (`cost ≤ 6`). -/
theorem freeTbProg_framedTriple {w tb : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (htb : tb < 8 * L.M) (hft : s₀.mem (L.hdrBase + 3) < 8 * L.M) :
    let ft := s₀.mem (L.hdrBase + 3)
    Memory.FramedTriple w s₀ (freeTbProg (L, tb)) 6 (L.hdrReg ∪ L.tailRingReg) fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      t.mem (L.hdrBase + 3) = ft + 1 ∧
      (∀ j < 8, j ≠ 3 → t.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j)) ∧
      L.rdFreeTbStack t.mem ft = tb ∧
      (∀ i < 8 * L.M, i ≠ ft → L.rdFreeTbStack t.mem i = L.rdFreeTbStack s₀.mem i) ∧
      (∀ b < L.M, ∀ rk < 6 * L.K, L.rdTailRing t.mem b rk = L.rdTailRing s₀.mem b rk) ∧
      (∀ tb' < 8 * L.M, L.rdTbPhysBlk t.mem tb' = L.rdTbPhysBlk s₀.mem tb') := by
  have hd := hval.disj_pairs
  have hpb := ptr_bounds hval
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  have hft_fit : Fits w (s₀.mem (L.hdrBase + 3) + 1) := by
    have hK8 : 8 * L.M ≤ 8 * L.M * L.K := Nat.le_mul_of_pos_right _ hval.K_pos
    have h816 : 8 * L.M * L.K ≤ 16 * L.M * L.K := Nat.mul_le_mul_right L.K (by omega)
    have h16 : 8 * L.M * L.K < 2 ^ w := h816.trans_lt hval.fit_tailOwner
    exact (by omega : s₀.mem (L.hdrBase + 3) + 1 ≤ 8 * L.M).trans_lt (hK8.trans_lt h16)
  unfold freeTbProg
  dsimp only
  refine (show Memory.FramedTriple w s₀ _ ((4 + 1) + 1) (L.hdrReg ∪ L.tailRingReg) _ from
    ?_).mono (by omega) fun _ _ h => h
  refine Memory.FramedTriple.read_bind (by omega) ?_
  have w1 := ft_wrTailRing hval hwf hfr (BlockPoolLayout.tb_idx_lt hft).1
    (htb.trans_le hpb.2.2.2.1)
  refine Memory.FramedTriple.call w1 Set.subset_union_right
    fun _ s1 ⟨_, f1, hw1, h1, h1_ne⟩ hm1 => ?_
  have hfr1 : L.inFrontier s1.frontier := f1 ▸ hfr
  have w2 := ft_wrHdr hw1 hfr1 (j := 3) (by omega) hft_fit
  refine w2.weaken Set.subset_union_left fun _ t ⟨_, ft, hwt, h2, h2_ne⟩ hm2 =>
    ⟨rfl, ft.trans f1, hwt, h2,
      fun j hj _ => (h2_ne _ (by omega)).trans
        (hdr_eq_of_modifies_disj hfr hj hd.1.2.2.1.symm hm1),
      (rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.1
        hd.1.2.2.1 (BlockPoolLayout.tb_idx_lt hft).1 hm2).trans h1,
      fun i hi hift =>
        (rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.1
          hd.1.2.2.1 (BlockPoolLayout.tb_idx_lt hi).1 hm2).trans (h1_ne _ (by omega)),
      fun b hb rk hrk => by
        have hlt : b * (6 * L.K) + rk < 6 * L.M * L.K := by
          have : (b + 1) * (6 * L.K) ≤ L.M * (6 * L.K) := Nat.mul_le_mul_right _ hb
          nlinarith
        exact (rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.1
          hd.1.2.2.1 (BlockPoolLayout.tailRing_idx_lt hb hrk) hm2).trans
          (h1_ne _ (by omega)),
      fun tb' htb' => (rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.1
        hd.1.2.2.1 (BlockPoolLayout.tb_idx_lt htb').2 hm2).trans (h1_ne _ (by omega))⟩

/-- Bounded realization for `freeTbProg`. -/
theorem realizesBounded_freeTb :
    RealizesBounded .exact freeTbProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, tb) s => L.Valid w ∧ L.inFrontier s.frontier ∧ tb < 8 * L.M ∧
        s.mem (L.hdrBase + 3) < 8 * L.M) (fun _ _ => 0) := by
  have htr := realizesBounded_wrTailRingIdx
  realize
  all_goals
    rcases d with ⟨L, tb⟩
    obtain ⟨hval, hfr, htb, hft⟩ := h
    have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
    have h11 := hval.eleven_le_w
    have hf : L.hdrBase + 8 < 2 ^ w := hval.hwEq ▸ hval.hfitRegs.1
    have := hval.bounds_for_omega
    have := hval.fits_tailRingCap
    have htr_lt := (BlockPoolLayout.tb_idx_lt hft).1
    dsimp only at *
  all_goals
    have hK8 : 8 * L.M ≤ 8 * L.M * L.K := Nat.le_mul_of_pos_right _ hval.K_pos
    have h816 : 8 * L.M * L.K ≤ 16 * L.M * L.K := Nat.mul_le_mul_right L.K (by omega)
    have := Nat.le_add_right (6 * L.M * L.K) (2 * s.mem (L.hdrBase + 3))
    have htr_fit := htr_lt.trans hval.fits_tailRingCap
    unfold Fits at *
    omega

private def prepPopT2Prog : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (L, nSide) =>
    let bFull := nSide / L.K
    let rem := nSide % L.K
    if 0 < rem then do
      let tb ← rdBlkArrProg (L, 4 * bFull + 2)
      pure (tb * L.K + (rem - 1))
    else do
      let tb ← rdBlkArrProg (L, 4 * (bFull - 1) + 2)
      pure (tb * L.K + (L.K - 1))

/-- Compile `bp.prepPopBktBack b` into Word-RAM metadata operations (`cost ≤ 56`). -/
def prepPopBktBackMetaProg : BlockPoolLayout × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, b) => do
    let nSide ← Memory.read (L.hdrBase + 0)
    let r_b ← rdBktMetaProg (L, L.bktStride * b + 1)
    let hd_b ← rdBktMetaProg (L, L.bktStride * b + 2)
    let rk := (hd_b + (r_b - 1)) % (6 * L.K)
    let t₁ ← rdTailRingIdxProg (L, b * (6 * L.K) + rk)
    let t₂ ← prepPopT2Prog (L, nSide)
    swapTailCoordsProg (L, (t₁, t₂))

/-- Unconditional query-cost lower bound `1 ≤ memoryCost` for `prepPopBktBackMetaProg`. -/
theorem memoryCost_prepPopBktBackMetaProg (x : BlockPoolLayout × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (prepPopBktBackMetaProg x) s := by
  rcases x with ⟨L, b⟩
  unfold prepPopBktBackMetaProg
  rw [memoryCost_bind']
  exact Nat.le_add_right 1 _

/-- Safety precondition for `prepPopBktBackMetaProg` realization. -/
@[expose] def PrepPopBktBackMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s =>
    ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.Balanced ∧ b < L.M ∧ 0 < bp.bktCount b

private theorem bkt_pos_r_and_actCur_lt {bp : BlockPoolState} {b : ℕ} (hcv : bp.CoreValid)
    (hh : bp.BktHyst b 0) (hb : b < bp.M) (hcnt : 0 < bp.bktCount b) :
    1 ≤ bp.r b ∧ bp.actCur b ≤ bp.r b - 1 := by
  have hK := hcv.K_ge
  have hc_le := (hcv.bkt_bounds b hb).2.2.2.1
  have hcur_le := BlockPoolState.actCur_le_K hc_le
  unfold BlockPoolState.BktHyst at hh
  by_cases hc0 : bp.actCode b = 0
  · rw [ite_eq_left hc0] at hh
    have hac0 : bp.actCur b = 0 := by rw [BlockPoolState.actCur_of_val hc0, ite_eq_left rfl]
    rw [hac0]
    by_cases hq0 : bp.q b = 0
    · unfold BlockPoolState.bktCount at hcnt
      rw [hq0] at hcnt
      omega
    · have := hh.2 (Nat.pos_of_ne_zero hq0)
      omega
  · rw [ite_eq_right hc0] at hh
    by_cases hcK : bp.actCode b ≤ bp.K
    · rw [ite_eq_left hcK] at hh
      have hcur_lt : bp.actCur b < bp.K := by
        rw [BlockPoolState.actCur_of_val rfl, ite_eq_right hc0, ite_eq_left hcK]
        omega
      omega
    · rw [ite_eq_right hcK] at hh
      omega

private theorem popEnd_live_facts {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hval : L.Valid w) (hrep : BlockPoolRep L bp m) (hbal : bp.Balanced)
    (hb : b < L.M) (hcnt : 0 < bp.bktCount b) :
    1 ≤ bp.r b ∧ bp.actCur b ≤ bp.r b - 1 ∧
    bp.LiveTail (bp.popEndCoord b) ∧ 0 < bp.nSide ∧
    bp.bktCount b ≤ bp.nSide ∧
    b * (6 * L.K) + (bp.head b + (bp.r b - 1)) % (6 * L.K) < L.tailRingCap ∧
    L.rdTailRing m b ((bp.head b + (bp.r b - 1)) % (6 * L.K)) = bp.popEndCoord b := by
  have hcv := hbal.core
  have hK := hrep.K_eq
  have hb_bp : b < bp.M := hrep.M_eq ▸ hb
  obtain ⟨hr_pos, hcur_le⟩ := bkt_pos_r_and_actCur_lt hcv (hbal.hyst b hb_bp) hb_bp hcnt
  have hrm1 : bp.r b - 1 < bp.r b := Nat.sub_lt hr_pos Nat.one_pos
  have hlive : bp.LiveTail (bp.popEndCoord b) := ⟨b, hb_bp, bp.r b - 1, hcur_le, hrm1, rfl⟩
  have hbc_le := hrep.bktCount_le_nSide hcv hb
  have hn_pos : 0 < bp.nSide := lt_of_lt_of_le hcnt hbc_le
  have hrk := BlockPoolLayout.tailRing_idx_lt hb
    (rk := (bp.head b + (bp.r b - 1)) % (6 * L.K))
    (Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos))
  have htr := hrep.bkt_tailRing b hb (bp.r b - 1) hcur_le hrm1
  refine ⟨hr_pos, hcur_le, hlive, hn_pos, hbc_le, hrk, ?_⟩
  simpa only [BlockPoolState.popEndCoord, hK] using htr

private theorem popTopCoord_live_facts {bp : BlockPoolState} (hbal : bp.Balanced)
    (hn : 0 < bp.nSide) :
    bp.LiveTail bp.popTopCoord ∧
    (0 < bp.rem → bp.blkTag bp.bFull = 0 ∨ bp.blkTag bp.bFull = 2) ∧
    (bp.rem = 0 → 1 ≤ bp.bFull ∧ bp.blkTag (bp.bFull - 1) = 0) := by
  have hcv := hbal.core
  have hrem_lt : bp.rem < bp.K := Nat.mod_lt bp.nSide hcv.K_pos
  have htop := hcv.blkTag_top
  refine ⟨?_, fun _ => Or.inl htop, fun hrem0 => ?_⟩
  · by_cases hr : 0 < bp.rem
    · have htb := hcv.tail_bwd bp.bFull le_rfl (bp.rem - 1) (by omega) (Or.inr (by omega))
        (Or.inl htop)
      have hlive : bp.LiveTail (bp.blkMeta2 bp.bFull * bp.K + (bp.rem - 1)) :=
        ⟨_, htb.1, _, htb.2.2.1, htb.2.2.2.1, by rw [add_circOffset_mod htb.2.1, htb.2.2.2.2]⟩
      simpa only [BlockPoolState.popTopCoord, ite_eq_left hr] using hlive
    · have hrem0 : bp.rem = 0 := Nat.eq_zero_of_not_pos hr
      have hBf : 1 ≤ bp.bFull := by
        have hns := bp.nSide_eq
        by_contra h0
        have hbf0 : bp.bFull = 0 := by omega
        rw [hbf0, zero_mul, hrem0, add_zero] at hns
        omega
      have ht0 : bp.blkTag (bp.bFull - 1) = 0 := by
        by_contra hne
        have := hbal.low_blk (bp.bFull - 1) (by omega) hne
        omega
      have htb := hcv.tail_bwd (bp.bFull - 1) (by omega) (bp.K - 1) (by omega)
        (Or.inl (by omega)) (Or.inl ht0)
      have hlive : bp.LiveTail (bp.blkMeta2 (bp.bFull - 1) * bp.K + (bp.K - 1)) :=
        ⟨_, htb.1, _, htb.2.2.1, htb.2.2.2.1, by rw [add_circOffset_mod htb.2.1, htb.2.2.2.2]⟩
      simpa only [BlockPoolState.popTopCoord, ite_eq_right hr] using hlive
  · have hBf : 1 ≤ bp.bFull := by
      have hns := bp.nSide_eq
      by_contra h0
      have hbf0 : bp.bFull = 0 := by omega
      rw [hbf0, zero_mul, hrem0, add_zero] at hns
      omega
    have ht0 : bp.blkTag (bp.bFull - 1) = 0 := by
      by_contra hne
      have := hbal.low_blk (bp.bFull - 1) (by omega) hne
      omega
    exact ⟨hBf, ht0⟩

private theorem popTop_read_aux {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hval : L.Valid w) (hrep : BlockPoolRep L bp m) (hbal : bp.Balanced)
    (hn : 0 < bp.nSide) :
    (0 < bp.rem → 4 * bp.bFull + 2 < 4 * L.maxBlks ∧ Fits w (4 * bp.bFull + 2) ∧
      readPacked L.blkBase L.ptrBits L.w m (4 * bp.bFull + 2) = bp.blkMeta2 bp.bFull ∧
      bp.blkMeta2 bp.bFull * L.K + (bp.rem - 1) < 2 ^ w ∧
      Fits w (bp.blkMeta2 bp.bFull)) ∧
    (bp.rem = 0 → 1 ≤ bp.bFull ∧ 4 * (bp.bFull - 1) + 2 < 4 * L.maxBlks ∧
      Fits w (4 * (bp.bFull - 1) + 2) ∧
      readPacked L.blkBase L.ptrBits L.w m (4 * (bp.bFull - 1) + 2) = bp.blkMeta2 (bp.bFull - 1) ∧
      bp.blkMeta2 (bp.bFull - 1) * L.K + (L.K - 1) < 2 ^ w ∧
      Fits w (bp.blkMeta2 (bp.bFull - 1))) := by
  have hK := hrep.K_eq
  have hcv := hbal.core
  have hbf_lt : bp.bFull < L.maxBlks := hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  have htop := popTopCoord_live_facts hbal hn
  have hns_fit : bp.nSide < 2 ^ w := hval.hwEq ▸ hrep.nSide_fits
  have hrem_lt : bp.rem < L.K := hK ▸ Nat.mod_lt bp.nSide hcv.K_pos
  refine ⟨fun hr => ?_, fun hr0 => ?_⟩
  · have hm2 : readPacked L.blkBase L.ptrBits L.w m (4 * bp.bFull + 2) = bp.blkMeta2 bp.bFull :=
      hrep.blkMeta2 bp.bFull le_rfl
    have htb_lt := (hcv.tbAlloc.tb_fwd bp.bFull le_rfl (htop.2.1 hr)).1.trans_le
      hcv.tbAlloc.tbHighWater_le_max
    have hrm : bp.rem - 1 < bp.K :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt bp.nSide hcv.K_pos)
    have h_le : bp.blkMeta2 bp.bFull * bp.K + (bp.rem - 1) < 8 * bp.M * bp.K := by
      rw [Nat.mul_comm (bp.blkMeta2 bp.bFull)]
      exact Nat.mul_add_lt_mul_of_lt_of_lt htb_lt hrm
    have h8_16 : 8 * bp.M * bp.K ≤ 16 * L.M * L.K := by
      rw [hrep.M_eq, hK]
      exact Nat.mul_le_mul_right L.K (by omega)
    have hslot_w : bp.blkMeta2 bp.bFull * L.K + (bp.rem - 1) < 2 ^ w := by
      rw [← hK]
      exact (h_le.trans_le h8_16).trans (hval.hwEq ▸ hval.fit_tailOwner)
    exact ⟨by omega, (by omega : 4 * bp.bFull + 2 < 4 * L.maxBlks).trans hval.hfitBlk, hm2,
      hslot_w, hm2 ▸ hval.fits_readPacked_ptr⟩
  · obtain ⟨hBf, ht0⟩ := htop.2.2 hr0
    have hm2 : readPacked L.blkBase L.ptrBits L.w m (4 * (bp.bFull - 1) + 2) =
        bp.blkMeta2 (bp.bFull - 1) := hrep.blkMeta2 (bp.bFull - 1) (by omega)
    have htb_lt := (hcv.tbAlloc.tb_fwd (bp.bFull - 1) (by omega) (Or.inl ht0)).1.trans_le
      hcv.tbAlloc.tbHighWater_le_max
    have hkm : bp.K - 1 < bp.K := Nat.sub_lt hcv.K_pos Nat.one_pos
    have h_le : bp.blkMeta2 (bp.bFull - 1) * bp.K + (bp.K - 1) < 8 * bp.M * bp.K := by
      rw [Nat.mul_comm (bp.blkMeta2 (bp.bFull - 1))]
      exact Nat.mul_add_lt_mul_of_lt_of_lt htb_lt hkm
    have h8_16 : 8 * bp.M * bp.K ≤ 16 * L.M * L.K := by
      rw [hrep.M_eq, hK]
      exact Nat.mul_le_mul_right L.K (by omega)
    have hslot_w : bp.blkMeta2 (bp.bFull - 1) * L.K + (L.K - 1) < 2 ^ w := by
      rw [← hK]
      exact (h_le.trans_le h8_16).trans (hval.hwEq ▸ hval.fit_tailOwner)
    exact ⟨hBf, by omega, (by omega : 4 * (bp.bFull - 1) + 2 < 4 * L.maxBlks).trans hval.hfitBlk,
      hm2, hslot_w, hm2 ▸ hval.fits_readPacked_ptr⟩

private theorem prepPop_read_t2_ft {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced) (hn : 0 < bp.nSide) :
    Memory.FramedTriple w s₀ (prepPopT2Prog (L, bp.nSide)) 2 ∅ fun r t =>
      r = bp.popTopCoord ∧ t = s₀ := by
  have hK := hrep.K_eq
  have hax := popTop_read_aux hval hrep hbal hn
  have hbf_eq : bp.nSide / L.K = bp.bFull := by rw [← hK, BlockPoolState.bFull]
  unfold prepPopT2Prog
  dsimp only
  rw [hbf_eq]
  by_cases hr : 0 < bp.nSide % L.K
  · have hr' : 0 < bp.rem := by simpa only [BlockPoolState.rem, hK] using hr
    obtain ⟨hlt, _, hrd, _, _⟩ := hax.1 hr'
    rw [ite_eq_left hr]
    refine Memory.FramedTriple.call_eq (c₂ := 0) (hrd ▸ ft_rdBlk hval hfr hlt) Set.Subset.rfl ?_
    apply Memory.FramedTriple.pure
    refine ⟨?_, rfl⟩
    unfold BlockPoolState.popTopCoord BlockPoolState.rem
    rw [ite_eq_left (hK ▸ hr), hK]
  · have hr0 : bp.rem = 0 := by
      have : bp.rem = bp.nSide % L.K := by rw [BlockPoolState.rem, hK]
      omega
    obtain ⟨_, hlt, _, hrd, _, _⟩ := hax.2 hr0
    rw [ite_eq_right hr]
    refine Memory.FramedTriple.call_eq (c₂ := 0) (hrd ▸ ft_rdBlk hval hfr hlt) Set.Subset.rfl ?_
    apply Memory.FramedTriple.pure
    refine ⟨?_, rfl⟩
    unfold BlockPoolState.popTopCoord BlockPoolState.rem
    rw [ite_eq_right (hK ▸ hr), hK]

/-- Framed correctness-and-cost triple for `prepPopBktBackMetaProg` (`cost ≤ 56`). -/
theorem prepPopBktBackMetaProg_framedTriple {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced)
    (hb : b < L.M) (hcnt : 0 < bp.bktCount b) :
    Memory.FramedTriple w s₀ (prepPopBktBackMetaProg (L, b)) 56 L.footprint fun r t =>
      r = encOptSwap (bp.prepPopBktBack b).2 ∧ t.frontier = s₀.frontier ∧
      Memory.WellFormed w t ∧ BlockPoolRep L (bp.prepPopBktBack b).1 t.mem ∧
      L.BktMetaOtherFrame s₀.mem t.mem := by
  have hd := hval.disj_pairs
  have hpe := popEnd_live_facts hval hrep hbal hb hcnt
  have hpt := popTopCoord_live_facts hbal hpe.2.2.2.1
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  have hrd1 := (hrep.bkt_r b hb) ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega))
  have hrd2 := (hrep.bkt_head b hb) ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by omega))
  have htr_e : readPacked L.tailRingBase L.ptrBits L.w s₀.mem
      (b * (6 * L.K) + (bp.head b + (bp.r b - 1)) % (6 * L.K)) = bp.popEndCoord b :=
    hpe.2.2.2.2.2.2
  have hrd3 := htr_e ▸ ft_rdTailRing hval hfr hpe.2.2.2.2.2.1
  have ht2 := prepPop_read_t2_ft hval hfr hrep hbal hpe.2.2.2.1
  have hsw := swapTailCoordsProg_framedTriple hval hwf hfr hrep hbal.core hpe.2.2.1 hpt.1
  unfold prepPopBktBackMetaProg
  dsimp only
  refine (show Memory.FramedTriple w s₀ _ (1 + (2 + (2 + (2 + (2 + 44)))))
    L.footprint _ from ?_).mono (by decide) fun _ _ h => h
  refine Memory.FramedTriple.read_bind (by omega) ?_
  rw [hrep.hdr_nSide]
  refine (show Memory.FramedTriple w s₀ _ (2 + (2 + (2 + (2 + 44)))) L.footprint _ from ?_).mono
    le_rfl fun _ _ h => h
  refine Memory.FramedTriple.call_eq (c₁ := 2) (c₂ := 50) hrd1 (Set.empty_subset _)
    (Memory.FramedTriple.call_eq (c₁ := 2) (c₂ := 48) hrd2 (Set.empty_subset _)
    (Memory.FramedTriple.call_eq (c₁ := 2) (c₂ := 46) hrd3 (Set.empty_subset _)
    (Memory.FramedTriple.call_eq (c₁ := 2) (c₂ := 44) ht2 (Set.empty_subset _) ?_)))
  have hdisj : Disjoint (L.tailRingReg ∪ L.tailOwnerReg) L.bktMetaReg :=
    Disjoint.union_left hd.2.1.2.1.symm hd.2.1.2.2.2.symm
  have hsub : L.tailRingReg ∪ L.tailOwnerReg ⊆ L.footprint :=
    Set.union_subset L.reg_sub_fp.2.2.2.1 L.reg_sub_fp.2.2.2.2.2
  exact hsw.weaken hsub fun r t ⟨h1, h2, h3, h4⟩ hm =>
    ⟨h1, h2, h3, h4, BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr hdisj hm⟩

private theorem prepPop_realize_pre_aux {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hval : L.Valid w) (hrep : BlockPoolRep L bp m) (hbal : bp.Balanced)
    (hb : b < L.M) (hcnt : 0 < bp.bktCount b) :
    Fits w (bp.r b) ∧ Fits w (bp.head b) ∧ Fits w (6 * L.K) ∧
    Fits w (b * (6 * L.K) + (bp.head b + (bp.r b - 1)) % (6 * L.K)) ∧
    Fits w bp.nSide ∧ Fits w bp.bFull ∧
    Fits w (bp.popEndCoord b) ∧ Fits w bp.popTopCoord ∧
    bp.LiveTail (bp.popEndCoord b) ∧ bp.LiveTail bp.popTopCoord := by
  have hK := hrep.K_eq
  have hpe := popEnd_live_facts hval hrep hbal hb hcnt
  have hpt := popTopCoord_live_facts hbal hpe.2.2.2.1
  have hax := popTop_read_aux hval hrep hbal hpe.2.2.2.1
  have hr_f : Fits w (bp.r b) := hrep.bkt_r b hb ▸ hval.fits_readPacked_ptr
  have hhd_f : Fits w (bp.head b) := hrep.bkt_head b hb ▸ hval.fits_readPacked_ptr
  have he_f : Fits w (bp.popEndCoord b) := hpe.2.2.2.2.2.2 ▸ hval.fits_readPacked_ptr
  have ht_f : Fits w bp.popTopCoord := by
    by_cases hr : 0 < bp.rem
    · unfold Fits
      rw [BlockPoolState.popTopCoord, ite_eq_left hr, hK]
      exact (hax.1 hr).2.2.2.1
    · have hr0 : bp.rem = 0 := Nat.eq_zero_of_not_pos hr
      unfold Fits
      rw [BlockPoolState.popTopCoord, ite_eq_right hr, hK]
      exact (hax.2 hr0).2.2.2.2.1
  have hns_f : Fits w bp.nSide := hval.hwEq ▸ hrep.nSide_fits
  have hbf_f : Fits w bp.bFull := (Nat.div_le_self bp.nSide bp.K).trans_lt hns_f
  exact ⟨hr_f, hhd_f, hval.fits_6K, hpe.2.2.2.2.2.1.trans hval.fits_tailRingCap, hns_f, hbf_f,
    he_f, ht_f, hpe.2.2.1, hpt.1⟩

private theorem clientState_prepPopT2Prog (L : BlockPoolLayout) (nSide : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (prepPopT2Prog (L, nSide)) = s := by
  unfold prepPopT2Prog
  dsimp only
  by_cases hr : 0 < nSide % L.K
  · rw [ite_eq_left hr, StateTransitionSpec.clientState_bind, clientState_rdBlkArrProg,
      StateTransitionSpec.clientState_pure]
  · rw [ite_eq_right hr, StateTransitionSpec.clientState_bind, clientState_rdBlkArrProg,
      StateTransitionSpec.clientState_pure]

private theorem realizesBounded_prepPopT2 :
    RealizesBounded .exact prepPopT2Prog
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (L, nSide) s => ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧
        BlockPoolRep L bp s.mem ∧ bp.Balanced ∧ nSide = bp.nSide ∧ 0 < bp.nSide)
      (fun _ _ => 0) := by
  have hbk := realizesBounded_rdBlkArr
  realize
  all_goals
    rcases d with ⟨L, nSide⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hbal, rfl, hn_pos⟩ := h
    have hK := hrep.K_eq
    have hax := popTop_read_aux hval hrep hbal hn_pos
    have hbf_eq : bp.nSide / L.K = bp.bFull := by rw [← hK, BlockPoolState.bFull]
    have hns_f : Fits w bp.nSide := hval.hwEq ▸ hrep.nSide_fits
    have := hval.bounds_for_omega
    have := Nat.mod_lt bp.nSide hval.K_pos
    try simp only [clientResult_rdBlkArrProg] at *
    rw [hbf_eq] at *
  all_goals first
    | exact hval | exact hval.K_pos.ne'
    | (unfold Fits at *
       omega)
    | (have hrem : 0 < bp.rem := by simpa only [BlockPoolState.rem, hK] using hc
       obtain ⟨hlt, _, hrd, hlt_w, _⟩ := hax.1 hrem
       rw [BlockPoolState.rem, hK] at hlt_w
       rw [hrd] at *
       unfold Fits at *
       omega)
    | (have hr0 : bp.rem = 0 := by
         rw [BlockPoolState.rem, hK]
         omega
       obtain ⟨_, hlt, _, hrd, hlt_w, _⟩ := hax.2 hr0
       rw [hrd] at *
       unfold Fits at *
       omega)

/-- Parameter-free `RealizesBounded .exact` certificate for `prepPopBktBackMetaProg`. -/
theorem realizesBounded_prepPopBktBackMeta :
    RealizesBounded .exact prepPopBktBackMetaProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      PrepPopBktBackMetaPre (fun _ _ => 0) := by
  have hbm := realizesBounded_rdBktMeta
  have htr := realizesBounded_rdTailRingIdx
  have ht2 := realizesBounded_prepPopT2
  have hsw := realizesBounded_swapTailCoords
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hbal, hb, hcnt⟩ := h
    have hK := hrep.K_eq
    have hpe := popEnd_live_facts hval hrep hbal hb hcnt
    have hp := prepPop_realize_pre_aux hval hrep hbal hb hcnt
    have hpe_r : readPacked L.tailRingBase L.ptrBits L.w s.mem (b * (6 * L.K) +
        (bp.head b + (bp.r b - 1)) % (6 * L.K)) = bp.popEndCoord b := hpe.2.2.2.2.2.2
    have ht2_res : (Memory.spec 0).clientResult s (prepPopT2Prog (L, bp.nSide)) = bp.popTopCoord :=
      (framedTriple_iff_realization.mp (prepPop_read_t2_ft hval hfr hrep hbal hpe.2.2.2.1)).2.2.2.1
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    have : L.hdrBase + 8 < 2 ^ w := hval.hwEq ▸ hval.hfitRegs.1
    have := hval.bounds_for_omega
    have := hK.symm ▸ (hbal.core.bkt_bounds b (hrep.M_eq ▸ hb)).2.1
    have := hK.symm ▸ (hbal.core.bkt_bounds b (hrep.M_eq ▸ hb)).2.2.1
    have : 12 * L.K ≤ 16 * L.M * L.K := Nat.mul_le_mul_right L.K (by omega)
    repeat rw [clientState_rdBktMetaProg] at *
    repeat rw [clientState_rdTailRingIdxProg] at *
    repeat rw [clientState_prepPopT2Prog] at *
    try simp only [clientResult_rdBktMetaProg, clientResult_rdTailRingIdxProg] at *
    try rw [show s.mem L.hdrBase = bp.nSide from by
      simpa only [Nat.add_zero] using hrep.hdr_nSide] at *
    try rw [hrep.bkt_r b hb] at *
    try rw [hrep.bkt_head b hb] at *
    rw [hpe_r] at *
    rw [ht2_res] at *
  all_goals first
    | exact hval | exact hval.fits_6K | exact (Nat.mul_ne_zero (by decide) hval.K_pos.ne')
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 1) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 2) (by omega)
    | exact hpe.2.2.2.2.2.1 | exact hp.2.2.2.1
    | exact ⟨bp, hval, hfr, hrep, hbal, rfl, hpe.2.2.2.1⟩
    | exact ⟨bp, hval, hfr, hrep, hbal.core, hpe.2.2.1,
        (popTopCoord_live_facts hbal hpe.2.2.2.1).1⟩
    | (have := hval.fit_tailOwner
       have := hpe.1
       have := hp.1
       have := hp.2.1
       have := hp.2.2.2.1
       have := hp.2.2.2.2.1
       unfold Fits at *
       omega)

/-- Compile `bp.commitPopBktBack b` into Word-RAM metadata operations (`cost ≤ 32`). -/
def commitPopBktBackMetaProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, b) => do
    let nSide ← Memory.read (L.hdrBase + 0)
    let r_b ← rdBktMetaProg (L, L.bktStride * b + 1)
    if 0 < nSide % L.K then
      Memory.write (L.hdrBase + 0) (nSide - 1)
      wrBktMetaProg (L, (L.bktStride * b + 1, r_b - 1))
    else
      let bFull := nSide / L.K
      let tb ← rdBlkArrProg (L, 4 * bFull + 2)
      freeTbProg (L, tb)
      let pos ← rdBlkArrProg (L, 4 * (bFull - 1) + 1)
      unresRemoveAtProg (L, pos)
      Memory.write (L.hdrBase + 0) (nSide - 1)
      wrBktMetaProg (L, (L.bktStride * b + 1, r_b - 1))

/-- Safety precondition for `commitPopBktBackMetaProg` realization. -/
@[expose] def CommitPopBktBackMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s =>
    ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.Balanced ∧ b < L.M ∧ 0 < bp.bktCount b ∧ bp.toPhys b (bp.bktCount b - 1) = bp.nSide - 1

private theorem commitPop_liveTail_back {bp : BlockPoolState} (b t' : ℕ)
    (ht : (bp.commitPopBktBack b).LiveTail t') : bp.LiveTail t' := by
  rcases ht with ⟨b', hb', k', hk1, hk2, htr⟩
  by_cases hr : 0 < bp.rem
  · unfold BlockPoolState.commitPopBktBack at hb' hk1 hk2 htr
    rw [ite_eq_left hr] at hb' hk1 hk2 htr
    dsimp only at hb' hk1 hk2 htr
    rw [BlockPoolState.actCur_of_eq rfl rfl] at hk1
    by_cases he : b' = b
    · subst he
      rw [Function.update_self] at hk2
      exact ⟨b', hb', k', hk1, by omega, htr⟩
    · rw [Function.update_of_ne he] at hk2
      exact ⟨b', hb', k', hk1, hk2, htr⟩
  · unfold BlockPoolState.commitPopBktBack at hb' hk1 hk2 htr
    rw [ite_eq_right hr] at hb' hk1 hk2 htr
    dsimp only at hb' hk1 hk2 htr
    rw [BlockPoolState.actCur_of_eq rfl rfl] at hk1
    by_cases he : b' = b
    · subst he
      rw [Function.update_self] at hk2
      exact ⟨b', hb', k', hk1, by omega, htr⟩
    · rw [Function.update_of_ne he] at hk2
      exact ⟨b', hb', k', hk1, hk2, htr⟩

private theorem commitPop_pre_facts {b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hrep : BlockPoolRep L bp m) (hbal : bp.Balanced)
    (hb : b < L.M) (hcnt : 0 < bp.bktCount b) :
    1 ≤ bp.r b ∧ 0 < bp.nSide ∧
    (0 < bp.rem → (bp.commitPopBktBack b).bFull = bp.bFull) ∧
    (bp.rem = 0 → 1 ≤ bp.bFull ∧ bp.blkTag (bp.bFull - 1) = 0 ∧
      bp.blkMeta1 (bp.bFull - 1) < bp.unresLen ∧ 0 < bp.unresLen ∧
      bp.unresLen ≤ L.maxBlks ∧ bp.unresStack (bp.unresLen - 1) < L.maxBlks ∧
      bp.blkMeta2 bp.bFull < 8 * L.M ∧ bp.freeTbTop < 8 * L.M ∧
      (bp.commitPopBktBack b).bFull = bp.bFull - 1) := by
  have hcv := hbal.core
  have hK := hrep.K_eq
  have hb_bp : b < bp.M := hrep.M_eq ▸ hb
  obtain ⟨hr_pos, _⟩ := bkt_pos_r_and_actCur_lt hcv (hbal.hyst b hb_bp) hb_bp hcnt
  have hn_pos : 0 < bp.nSide := lt_of_lt_of_le hcnt (hrep.bktCount_le_nSide hcv hb)
  have hpt := popTopCoord_live_facts hbal hn_pos
  have hbf_lt : bp.bFull < L.maxBlks := hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  refine ⟨hr_pos, hn_pos, ?_, ?_⟩
  · intro hr
    unfold BlockPoolState.commitPopBktBack BlockPoolState.bFull
    rw [ite_eq_left hr]
    dsimp only
    have := bp.nSide_eq
    have hrm : bp.rem < bp.K := Nat.mod_lt _ hcv.K_pos
    have h1 : bp.nSide - 1 = bp.bFull * bp.K + (bp.rem - 1) := by omega
    rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ hcv.K_pos, Nat.div_eq_of_lt (by omega)]
    exact Nat.zero_add _
  · intro hr0
    obtain ⟨hBf, ht0⟩ := hpt.2.2 hr0
    have hpos := (hcv.unres_bwd (bp.bFull - 1) (by omega) ht0).1
    have hu_le : bp.unresLen ≤ L.maxBlks := hcv.unresLen_le_bFull.trans hbf_lt.le
    have hPl : bp.unresStack (bp.unresLen - 1) < L.maxBlks :=
      (hcv.unres_fwd _ (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hpos) Nat.one_pos)).1.trans
        hbf_lt
    have htb_lt : bp.blkMeta2 bp.bFull < 8 * L.M :=
      hrep.M_eq ▸ ((hcv.tbAlloc.tb_fwd bp.bFull le_rfl (Or.inl hcv.blkTag_top)).1.trans_le
        hcv.tbAlloc.tbHighWater_le_max)
    have hft_lt : bp.freeTbTop < 8 * L.M :=
      hrep.M_eq ▸ hcv.freeTb_push_lt le_rfl (Or.inl hcv.blkTag_top)
    have hbf' : (bp.commitPopBktBack b).bFull = bp.bFull - 1 := by
      have hKp := hcv.K_pos
      have hns := bp.nSide_eq
      have hsub := Nat.sub_add_cancel hBf
      have h1 : bp.nSide - 1 = (bp.bFull - 1) * bp.K + (bp.K - 1) := by
        rw [← hsub, Nat.add_mul, one_mul, hr0, add_zero] at hns
        omega
      unfold BlockPoolState.commitPopBktBack BlockPoolState.bFull at h1 ⊢
      rw [ite_eq_right (by omega : ¬ 0 < bp.rem)]
      dsimp only [BlockPoolState.freeTb, BlockPoolState.unresRemoveAt]
      rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ hcv.K_pos,
        Nat.div_eq_of_lt (Nat.sub_lt hcv.K_pos Nat.one_pos), zero_add]
    exact ⟨hBf, ht0, hpos, Nat.lt_of_le_of_lt (Nat.zero_le _) hpos, hu_le, hPl, htb_lt,
      hft_lt, hbf'⟩

private theorem commitPop_write2_ft {w b n_new r_new : ℕ} {L : BlockPoolLayout}
    {s₁ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₁)
    (hfr : L.inFrontier s₁.frontier) (hb : b < L.M)
    (hn : Fits w n_new) (hr : r_new < 2 ^ L.ptrBits) :
    let prog : Memory.Prog Unit := do
      Memory.write (L.hdrBase + 0) n_new
      wrBktMetaProg (L, (L.bktStride * b + 1, r_new))
    Memory.FramedTriple w s₁ prog 5 (L.hdrReg ∪ L.bktMetaReg) fun res t =>
      res = () ∧ t.frontier = s₁.frontier ∧ Memory.WellFormed w t ∧
      t.mem (L.hdrBase + 0) = n_new ∧
      (∀ j < 8, j ≠ 0 → t.mem (L.hdrBase + j) = s₁.mem (L.hdrBase + j)) ∧
      L.rdBktMeta t.mem (L.bktStride * b + 1) = r_new ∧
      (∀ b' < L.M, ∀ j < 5, (b' ≠ b ∨ j ≠ 1) →
        L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta s₁.mem (L.bktStride * b' + j)) ∧
      L.BktMetaOtherFrame s₁.mem t.mem := by
  have hd := hval.disj_pairs
  have hbm_lt := BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega)
  have h1 := ft_wrHdr hwf hfr (j := 0) (by omega) hn
  refine (show Memory.FramedTriple w s₁ _ (1 + 4) (L.hdrReg ∪ L.bktMetaReg) _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call h1 Set.subset_union_left
    fun _ s2 ⟨_, f2, hw2, hh0, hh_ne⟩ hm1 => ?_
  have hfr2 : L.inFrontier s2.frontier := f2 ▸ hfr
  have h2 := ft_wrBktMeta hval hw2 hfr2 hbm_lt hr
  refine h2.weaken Set.subset_union_right fun _ t ⟨_, ft, hwt, hbm, hbm_ne⟩ hm2 => ?_
  have hbmo := bktMetaOtherFrame_of_bktMeta_slot hb (j := 1) (by omega)
    fun idx _ hne => hbm_ne idx hne
  have hbmo_hdr := BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr hd.1.1 hm1
  have h_all : ∀ b' < L.M, ∀ j < 5, (b' ≠ b ∨ j ≠ 1) →
      L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta s₁.mem (L.bktStride * b' + j) := by
    intro b' hb' j hj hne
    have hidx := BlockPoolLayout.bktMeta_idx_lt hval hb' (by omega : j < 5)
    have hne' := BlockPoolLayout.bktMeta_idx_inj hval (by omega) (by omega) hne
    rw [hbm_ne _ hne']
    exact rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.1 hd.1.1 hidx hm1
  refine ⟨rfl, ft.trans f2, hwt, ?_, ?_, hbm, h_all, hbmo_hdr.trans hbmo⟩
  · rw [hdr_eq_of_modifies_disj hfr2 (by omega) hd.1.1.symm hm2, hh0]
  · intro j hj _
    rw [hdr_eq_of_modifies_disj hfr2 hj hd.1.1.symm hm2, hh_ne (L.hdrBase + j) (by omega)]

private theorem commitPopBktBack_bkt_fields (bp : BlockPoolState) (b : ℕ) :
    (bp.commitPopBktBack b).q = bp.q ∧
    (bp.commitPopBktBack b).r = Function.update bp.r b (bp.r b - 1) ∧
    (bp.commitPopBktBack b).head = bp.head ∧
    (bp.commitPopBktBack b).actCode = bp.actCode ∧
    (bp.commitPopBktBack b).actBlk = bp.actBlk ∧
    (bp.commitPopBktBack b).slabOf = bp.slabOf ∧
    (bp.commitPopBktBack b).tailRing = bp.tailRing ∧
    (∀ b', (bp.commitPopBktBack b).actCur b' = bp.actCur b') := by
  unfold BlockPoolState.commitPopBktBack
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => BlockPoolState.actCur_of_eq rfl rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => BlockPoolState.actCur_of_eq rfl rfl⟩

private theorem commitPop_rep_bkt_common {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced) (hb : b < L.M)
    (hbm : L.rdBktMeta t.mem (L.bktStride * b + 1) = bp.r b - 1)
    (hbm_ne : ∀ b' < L.M, ∀ j < 5, (b' ≠ b ∨ j ≠ 1) →
      L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta s₀.mem (L.bktStride * b' + j))
    (htr_e : ∀ b' < L.M, ∀ rk < 6 * L.K, L.rdTailRing t.mem b' rk = L.rdTailRing s₀.mem b' rk)
    (hm : Memory.Modifies (L.hdrReg ∪ L.tailRingReg ∪ L.blkReg ∪ L.bktMetaReg) s₀ t) :
    let bp' := bp.commitPopBktBack b
    (∀ b' < L.M, L.rdBktMeta t.mem (L.bktStride * b' + 0) = bp'.q b') ∧
    (∀ b' < L.M, L.rdBktMeta t.mem (L.bktStride * b' + 1) = bp'.r b') ∧
    (∀ b' < L.M, L.rdBktMeta t.mem (L.bktStride * b' + 2) = bp'.head b') ∧
    (∀ b' < L.M, L.rdBktMeta t.mem (L.bktStride * b' + 3) = bp'.actCode b') ∧
    (∀ b' < L.M, bp'.actCode b' ≠ 0 → L.rdBktMeta t.mem (L.bktStride * b' + 4) = bp'.actBlk b') ∧
    (∀ b' < L.M, ∀ vp < bp'.q b', L.rdSlabOf t.mem b' vp = bp'.slabOf b' vp) ∧
    (∀ b' < L.M, ∀ k, bp'.actCur b' ≤ k → k < bp'.r b' →
      L.rdTailRing t.mem b' ((bp'.head b' + k) % (6 * L.K)) =
        bp'.tailRing b' ((bp'.head b' + k) % (6 * L.K))) := by
  have hd := hval.disj_pairs
  have h_sl : Disjoint (L.hdrReg ∪ L.tailRingReg ∪ L.blkReg ∪ L.bktMetaReg) L.slabOfReg :=
    Disjoint.union_left (Disjoint.union_left (Disjoint.union_left hd.1.2.1 hd.2.2.1.1.symm)
      hd.2.2.1.2.1.symm) hd.2.1.1
  have hf := commitPopBktBack_bkt_fields bp b
  refine ⟨fun b' hb' => ?_, fun b' hb' => ?_, fun b' hb' => ?_, fun b' hb' => ?_,
    fun b' hb' hne => ?_, fun b' hb' vp hvp => ?_, fun b' hb' k hk1 hk2 => ?_⟩
  · exact hf.1.symm ▸ (hbm_ne b' hb' 0 (by omega) (Or.inr (by omega))).trans (hrep.bkt_q b' hb')
  · rw [hf.2.1]
    by_cases he : b' = b
    · subst he
      rw [Function.update_self]
      exact hbm
    · rw [Function.update_of_ne he]
      exact (hbm_ne b' hb' 1 (by omega) (Or.inl he)).trans (hrep.bkt_r b' hb')
  · exact hf.2.2.1.symm ▸ (hbm_ne b' hb' 2 (by omega) (Or.inr (by omega))).trans
      (hrep.bkt_head b' hb')
  · exact hf.2.2.2.1.symm ▸ (hbm_ne b' hb' 3 (by omega) (Or.inr (by omega))).trans
      (hrep.bkt_actCode b' hb')
  · rw [hf.2.2.2.1] at hne
    exact hf.2.2.2.2.1.symm ▸ (hbm_ne b' hb' 4 (by omega) (Or.inr (by omega))).trans
      (hrep.bkt_actBlk b' hb' hne)
  · rw [hf.1] at hvp
    have hidx := BlockPoolLayout.slabOf_idx_lt hb'
      (lt_of_lt_of_le hvp (hrep.maxSlabs_eq ▸ (hbal.core.bkt_bounds b' (hrep.M_eq ▸ hb')).1))
    exact hf.2.2.2.2.2.1.symm ▸ (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.1 h_sl
      hidx hm).trans (hrep.bkt_slabOf b' hb' vp hvp)
  · rw [hf.2.2.1, hf.2.2.2.2.2.2.1]
    rw [hf.2.2.2.2.2.2.2 b'] at hk1
    rw [hf.2.1] at hk2
    have hrk_lt : k < bp.r b' := by
      by_cases he : b' = b
      · subst he
        rw [Function.update_self] at hk2
        omega
      · rw [Function.update_of_ne he] at hk2
        exact hk2
    have h6K : 0 < 6 * L.K := Nat.mul_pos (by decide) hval.K_pos
    exact (htr_e b' hb' _ (Nat.mod_lt _ h6K)).trans (hrep.bkt_tailRing b' hb' k hk1 hrk_lt)

private theorem commitPop_rep_tailOwner {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced)
    (hm : Memory.Modifies (L.hdrReg ∪ L.tailRingReg ∪ L.blkReg ∪ L.bktMetaReg) s₀ t) :
    let bp' := bp.commitPopBktBack b
    (∀ t', bp'.LiveTail t' → L.rdTailOwnerBkt t.mem t' = bp'.tailOwnerBkt t') ∧
    (∀ t', bp'.LiveTail t' → L.rdTailOwnerRing t.mem t' = bp'.tailOwnerRing t') := by
  have hd := hval.disj_pairs
  have h_to : Disjoint (L.hdrReg ∪ L.tailRingReg ∪ L.blkReg ∪ L.bktMetaReg) L.tailOwnerReg :=
    Disjoint.union_left (Disjoint.union_left (Disjoint.union_left hd.1.2.2.2.2 hd.2.2.2.1.2)
      hd.2.2.2.2) hd.2.1.2.2.2
  refine ⟨fun t' ht' => ?_, fun t' ht' => ?_⟩
  all_goals
    have hlive : bp.LiveTail t' := commitPop_liveTail_back b t' ht'
    have ht_lt : t' < 8 * L.M * L.K :=
      hbal.core.liveTail_lt hlive |>.trans_eq (by rw [hrep.M_eq, hrep.K_eq])
    have h16 : 16 * L.M * L.K = 2 * (8 * L.M * L.K) := by ring
    unfold BlockPoolState.commitPopBktBack
    split_ifs
    dsimp only
    all_goals first
    | exact (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.2 h_to
        (by omega : 2 * t' < 16 * L.M * L.K) hm).trans (hrep.tailOwnerBkt t' hlive)
    | exact (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.2 h_to
        (by omega : 2 * t' + 1 < 16 * L.M * L.K) hm).trans (hrep.tailOwnerRing t' hlive)

private theorem commitPop_rep_then_blk {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced) (hr : 0 < bp.rem)
    (hBf : (bp.commitPopBktBack b).bFull = bp.bFull)
    (hm : Memory.Modifies (L.hdrReg ∪ L.bktMetaReg) s₀ t) :
    let bp' := bp.commitPopBktBack b
    (∀ P ≤ bp'.bFull, L.rdBlkTag t.mem P = bp'.blkTag P) ∧
    (∀ P < bp'.bFull, L.rdBlkMeta1 t.mem P = bp'.blkMeta1 P) ∧
    (∀ P ≤ bp'.bFull, L.rdBlkMeta2 t.mem P = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, L.rdUnresStack t.mem i = bp'.unresStack i) := by
  have hd := hval.disj_pairs
  have h_bl : Disjoint (L.hdrReg ∪ L.bktMetaReg) L.blkReg :=
    Disjoint.union_left hd.1.2.2.2.1 hd.2.1.2.2.1
  have hBf_lt := hbal.core.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have hBf' : (({ bp with nSide := bp.nSide - 1, r := Function.update bp.r b (bp.r b - 1) } :
      BlockPoolState).bFull) = bp.bFull := by
    simpa only [BlockPoolState.commitPopBktBack, ite_eq_left hr] using hBf
  refine ⟨fun P hP => ?_, fun P hP => ?_, fun P hP => ?_, fun i hi => ?_⟩
  all_goals unfold BlockPoolState.commitPopBktBack at *
  all_goals rw [ite_eq_left hr] at *
  all_goals dsimp only at *
  · rw [hBf'] at hP
    exact (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.1 h_bl
      (by omega) hm).trans (hrep.blkTag P hP)
  · rw [hBf'] at hP
    exact (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.1 h_bl
      (by omega) hm).trans (hrep.blkMeta1 P hP)
  · rw [hBf'] at hP
    exact (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.1 h_bl
      (by omega) hm).trans (hrep.blkMeta2 P hP)
  · have hi_lt := hi.trans_le (hbal.core.unresLen_le_bFull.trans hBf_lt.le)
    exact (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.1 h_bl
      (by omega) hm).trans (hrep.unresStack i hi)

private theorem commitPop_rep_then_tail {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced) (hr : 0 < bp.rem)
    (hBf : (bp.commitPopBktBack b).bFull = bp.bFull)
    (hm : Memory.Modifies (L.hdrReg ∪ L.bktMetaReg) s₀ t) :
    let bp' := bp.commitPopBktBack b
    (∀ i < bp'.freeTbTop, L.rdFreeTbStack t.mem i = bp'.freeTbStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      L.rdTbPhysBlk t.mem (bp'.blkMeta2 P) = bp'.tbPhysBlk (bp'.blkMeta2 P)) := by
  have hd := hval.disj_pairs
  have h_tr : Disjoint (L.hdrReg ∪ L.bktMetaReg) L.tailRingReg :=
    Disjoint.union_left hd.1.2.2.1 hd.2.1.2.1
  have hBf' : (({ bp with nSide := bp.nSide - 1, r := Function.update bp.r b (bp.r b - 1) } :
      BlockPoolState).bFull) = bp.bFull := by
    simpa only [BlockPoolState.commitPopBktBack, ite_eq_left hr] using hBf
  refine ⟨fun i hi => ?_, fun P hP ht => ?_⟩
  all_goals unfold BlockPoolState.commitPopBktBack at *
  all_goals rw [ite_eq_left hr] at *
  all_goals dsimp only at *
  · have hi_lt := hi.trans_le (hrep.M_eq ▸ hbal.core.freeTbTop_le_max)
    have hidx : 6 * L.M * L.K + 2 * i < L.tailRingCap := by
      unfold BlockPoolLayout.tailRingCap
      omega
    exact (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.1 h_tr hidx hm).trans
      (hrep.freeTbStack i hi)
  · rw [hBf'] at hP
    have htb_lt := hrep.M_eq ▸ ((hbal.core.tbAlloc.tb_fwd P hP ht).1.trans_le
      hbal.core.tbAlloc.tbHighWater_le_max)
    have hidx : 6 * L.M * L.K + 2 * bp.blkMeta2 P + 1 < L.tailRingCap := by
      unfold BlockPoolLayout.tailRingCap
      omega
    exact (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.1 h_tr hidx hm).trans
      (hrep.tbPhysBlk P hP ht)

private theorem commitPop_rep_then {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced) (hb : b < L.M) (hr : 0 < bp.rem)
    (hcnt : 0 < bp.bktCount b) (hh0 : t.mem (L.hdrBase + 0) = bp.nSide - 1)
    (hh_ne : ∀ j < 8, j ≠ 0 → t.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j))
    (hbm : L.rdBktMeta t.mem (L.bktStride * b + 1) = bp.r b - 1)
    (hbm_ne : ∀ b' < L.M, ∀ j < 5, (b' ≠ b ∨ j ≠ 1) →
      L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta s₀.mem (L.bktStride * b' + j))
    (hm : Memory.Modifies (L.hdrReg ∪ L.bktMetaReg) s₀ t) :
    BlockPoolRep L (bp.commitPopBktBack b) t.mem := by
  have hd := hval.disj_pairs
  have hm_all : Memory.Modifies (L.hdrReg ∪ L.tailRingReg ∪ L.blkReg ∪ L.bktMetaReg) s₀ t :=
    hm.mono (Set.union_subset
      (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
      Set.subset_union_right)
  have h_tr : Disjoint (L.hdrReg ∪ L.bktMetaReg) L.tailRingReg :=
    Disjoint.union_left hd.1.2.2.1 hd.2.1.2.1
  have htr_e : ∀ b' < L.M, ∀ rk < 6 * L.K, L.rdTailRing t.mem b' rk = L.rdTailRing s₀.mem b' rk :=
    fun b' hb' rk hrk => rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.1 h_tr
      (BlockPoolLayout.tailRing_idx_lt hb' hrk) hm
  have hpf := commitPop_pre_facts hrep hbal hb hcnt
  have hbkt := commitPop_rep_bkt_common hval hfr hrep hbal hb hbm hbm_ne htr_e hm_all
  have hblk := commitPop_rep_then_blk hval hfr hrep hbal hr (hpf.2.2.1 hr) hm
  have htl := commitPop_rep_then_tail hval hfr hrep hbal hr (hpf.2.2.1 hr) hm
  have hto := commitPop_rep_tailOwner (b := b) hval hfr hrep hbal hm_all
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hbkt.1, hbkt.2.1, hbkt.2.2.1, hbkt.2.2.2.1, hbkt.2.2.2.2.1, hbkt.2.2.2.2.2.1,
    hbkt.2.2.2.2.2.2, hblk.1, hblk.2.1, hblk.2.2.1, hblk.2.2.2,
    htl.1, htl.2, hto.1, hto.2⟩
  all_goals unfold BlockPoolState.commitPopBktBack
  all_goals rw [ite_eq_left hr]
  all_goals dsimp only
  · exact hrep.M_eq
  · exact hrep.K_eq
  · exact hrep.maxSlabs_eq
  · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hrep.nSide_lt
  · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hrep.nSide_fits
  · exact hh0
  · exact (hh_ne 1 (by omega) (by omega)).trans hrep.hdr_unresLen
  · exact (hh_ne 2 (by omega) (by omega)).trans hrep.hdr_tbHighWater
  · exact (hh_ne 3 (by omega) (by omega)).trans hrep.hdr_freeTbTop
  · exact (hh_ne 4 (by omega) (by omega)).trans hrep.hdr_topSwapAct
  · exact (hh_ne 5 (by omega) (by omega)).trans hrep.hdr_topSwapSrc
  · exact (hh_ne 6 (by omega) (by omega)).trans hrep.hdr_topSwapDst
  · exact (hh_ne 7 (by omega) (by omega)).trans hrep.hdr_topSwapCur

private theorem commitPop_rep_else_blk_arr {b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀_mem t_mem : ℕ → ℕ} (hrep : BlockPoolRep L bp s₀_mem) (hbal : bp.Balanced) (hb : b < L.M)
    (hr0 : bp.rem = 0) (hcnt : 0 < bp.bktCount b)
    (hblk_tg : ∀ Q < L.maxBlks, L.rdBlkTag t_mem Q = L.rdBlkTag s₀_mem Q ∧
      L.rdBlkMeta2 t_mem Q = L.rdBlkMeta2 s₀_mem Q)
    (hur_eq : L.rdUnresStack t_mem (bp.blkMeta1 (bp.bFull - 1)) = bp.unresStack (bp.unresLen - 1))
    (hur_ne : ∀ i < L.maxBlks, i ≠ bp.blkMeta1 (bp.bFull - 1) →
      L.rdUnresStack t_mem i = L.rdUnresStack s₀_mem i)
    (hm1_eq : ∀ Q < L.maxBlks, L.rdBlkMeta1 t_mem Q =
      if bp.blkMeta1 (bp.bFull - 1) < bp.unresLen - 1 ∧ Q = bp.unresStack (bp.unresLen - 1) then
        bp.blkMeta1 (bp.bFull - 1)
      else L.rdBlkMeta1 s₀_mem Q) :
    let bp' := bp.commitPopBktBack b
    (∀ P ≤ bp'.bFull, L.rdBlkTag t_mem P = bp'.blkTag P) ∧
    (∀ P < bp'.bFull, L.rdBlkMeta1 t_mem P = bp'.blkMeta1 P) ∧
    (∀ P ≤ bp'.bFull, L.rdBlkMeta2 t_mem P = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, L.rdUnresStack t_mem i = bp'.unresStack i) := by
  have hpf := commitPop_pre_facts hrep hbal hb hcnt
  obtain ⟨hBf, _, hpos, _, hu_le, _, _, _, hbf'⟩ := hpf.2.2.2 hr0
  have hbf_lt : bp.bFull < L.maxBlks := hbal.core.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  refine ⟨fun P hP => ?_, fun P hP => ?_, fun P hP => ?_, fun i hi => ?_⟩
  all_goals
    try rw [hbf'] at hP
    unfold BlockPoolState.commitPopBktBack at *
    rw [ite_eq_right (by omega : ¬ 0 < bp.rem)] at *
    dsimp only [BlockPoolState.freeTb, BlockPoolState.unresRemoveAt] at *
  · exact (hblk_tg P (by omega)).1.trans (hrep.blkTag P (by omega))
  · rw [hm1_eq P (by omega)]
    by_cases h_lt : bp.blkMeta1 (bp.bFull - 1) < bp.unresLen - 1
    · rw [ite_eq_left h_lt]
      by_cases he : P = bp.unresStack (bp.unresLen - 1)
      · rw [ite_eq_left ⟨h_lt, he⟩, he, Function.update_self]
      · rw [ite_eq_right (fun h => he h.2), Function.update_of_ne he]
        exact hrep.blkMeta1 P (by omega)
    · rw [ite_eq_right h_lt, ite_eq_right (fun h => h_lt h.1)]
      exact hrep.blkMeta1 P (by omega)
  · exact (hblk_tg P (by omega)).2.trans (hrep.blkMeta2 P (by omega))
  · by_cases h_eq : i = bp.blkMeta1 (bp.bFull - 1)
    · subst h_eq
      rw [Function.update_self]
      exact hur_eq
    · rw [Function.update_of_ne h_eq]
      exact (hur_ne i (by omega) h_eq).trans (hrep.unresStack i (by omega))

private theorem modifies_htbb_frame {L : BlockPoolLayout} {s₀ s₁ s₂ t : Memory.State}
    (hm1 : Memory.Modifies (L.hdrReg ∪ L.tailRingReg) s₀ s₁)
    (hm2 : Memory.Modifies (L.hdrReg ∪ L.blkReg) s₁ s₂)
    (hm3 : Memory.Modifies (L.hdrReg ∪ L.bktMetaReg) s₂ t) :
    Memory.Modifies (L.hdrReg ∪ L.tailRingReg ∪ L.blkReg ∪ L.bktMetaReg) s₀ t :=
  ((hm1.mono (Set.union_subset
      (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
      (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)))).trans
    (hm2.mono (Set.union_subset
      (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
      (Set.subset_union_right.trans Set.subset_union_left)))).trans
    (hm3.mono (Set.union_subset
      (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
      Set.subset_union_right))

private theorem commitPop_rep_else_tb {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ s₂ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced) (hr0 : bp.rem = 0)
    (hbf' : (bp.commitPopBktBack b).bFull = bp.bFull - 1)
    (hm1 : Memory.Modifies (L.hdrReg ∪ L.tailRingReg) s₀ s₁)
    (hm2 : Memory.Modifies (L.hdrReg ∪ L.blkReg) s₁ s₂)
    (hm3 : Memory.Modifies (L.hdrReg ∪ L.bktMetaReg) s₂ t)
    (hft_eq : L.rdFreeTbStack s₁.mem bp.freeTbTop = bp.blkMeta2 bp.bFull)
    (hft_ne : ∀ i < 8 * L.M, i ≠ bp.freeTbTop →
      L.rdFreeTbStack s₁.mem i = L.rdFreeTbStack s₀.mem i)
    (htb_s1 : ∀ tb < 8 * L.M, L.rdTbPhysBlk s₁.mem tb = L.rdTbPhysBlk s₀.mem tb) :
    let bp' := bp.commitPopBktBack b
    (∀ i < bp'.freeTbTop, L.rdFreeTbStack t.mem i = bp'.freeTbStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      L.rdTbPhysBlk t.mem (bp'.blkMeta2 P) = bp'.tbPhysBlk (bp'.blkMeta2 P)) := by
  have hd := hval.disj_pairs
  have hfr1 : L.inFrontier s₁.frontier := fun a ha => lt_of_lt_of_le (hfr a ha) hm1.1
  have hfr2 : L.inFrontier s₂.frontier := fun a ha => lt_of_lt_of_le (hfr1 a ha) hm2.1
  have h_tr_23 : ∀ idx < L.tailRingCap, readPacked L.tailRingBase L.ptrBits L.w t.mem idx =
      readPacked L.tailRingBase L.ptrBits L.w s₁.mem idx := fun idx hi =>
    (rdPacked_eq_of_modifies_disj hval hfr2 L.reg_sub_fp.2.2.2.1
      (Disjoint.union_left hd.1.2.2.1 hd.2.1.2.1) hi hm3).trans
      (rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.1
        (Disjoint.union_left hd.1.2.2.1 hd.2.2.2.1.1.symm) hi hm2)
  refine ⟨fun i hi => ?_, fun P hP ht => ?_⟩
  · unfold BlockPoolState.commitPopBktBack at hi ⊢
    rw [ite_eq_right (by omega : ¬ 0 < bp.rem)] at hi ⊢
    dsimp only [BlockPoolState.freeTb, BlockPoolState.unresRemoveAt] at hi ⊢
    have hft_lt := hbal.core.freeTb_push_lt le_rfl (Or.inl hbal.core.blkTag_top)
    have hi_lt : i < 8 * L.M := by
      rw [← hrep.M_eq]
      omega
    unfold BlockPoolLayout.rdFreeTbStack
    rw [h_tr_23 _ (BlockPoolLayout.tb_idx_lt hi_lt).1]
    by_cases he : i = bp.freeTbTop
    · subst he
      rw [Function.update_self]
      exact hft_eq
    · rw [Function.update_of_ne he]
      exact (hft_ne i hi_lt he).trans (hrep.freeTbStack i (by omega))
  · rw [hbf'] at hP
    unfold BlockPoolState.commitPopBktBack at ht ⊢
    rw [ite_eq_right (by omega : ¬ 0 < bp.rem)] at ht ⊢
    dsimp only [BlockPoolState.freeTb, BlockPoolState.unresRemoveAt] at ht ⊢
    have htb_lt := hrep.M_eq ▸ ((hbal.core.tbAlloc.tb_fwd P (by omega) ht).1.trans_le
      hbal.core.tbAlloc.tbHighWater_le_max)
    unfold BlockPoolLayout.rdTbPhysBlk
    exact (h_tr_23 _ (BlockPoolLayout.tb_idx_lt htb_lt).2).trans
      ((htb_s1 _ htb_lt).trans (hrep.tbPhysBlk P (by omega) ht))

private structure CommitPopElsePrepPost (L : BlockPoolLayout) (bp : BlockPoolState)
    (s₀ s₁ s₂ : Memory.State) : Prop where
  hm1 : Memory.Modifies (L.hdrReg ∪ L.tailRingReg) s₀ s₁
  hm2 : Memory.Modifies (L.hdrReg ∪ L.blkReg) s₁ s₂
  hh1 : s₂.mem (L.hdrBase + 1) = bp.unresLen - 1
  hh3 : s₁.mem (L.hdrBase + 3) = bp.freeTbTop + 1
  hh_ne1 : ∀ j < 8, j ≠ 3 → s₁.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j)
  hh_ne2 : ∀ j < 8, j ≠ 1 → s₂.mem (L.hdrBase + j) = s₁.mem (L.hdrBase + j)
  hft_eq : L.rdFreeTbStack s₁.mem bp.freeTbTop = bp.blkMeta2 bp.bFull
  hft_ne : ∀ i < 8 * L.M, i ≠ bp.freeTbTop → L.rdFreeTbStack s₁.mem i = L.rdFreeTbStack s₀.mem i
  htb_s1 : ∀ tb < 8 * L.M, L.rdTbPhysBlk s₁.mem tb = L.rdTbPhysBlk s₀.mem tb
  htr_s1 : ∀ b' < L.M, ∀ rk < 6 * L.K, L.rdTailRing s₁.mem b' rk = L.rdTailRing s₀.mem b' rk
  hblk_tg : ∀ Q < L.maxBlks, L.rdBlkTag s₂.mem Q = L.rdBlkTag s₁.mem Q ∧
    L.rdBlkMeta2 s₂.mem Q = L.rdBlkMeta2 s₁.mem Q
  hur_eq : L.rdUnresStack s₂.mem (bp.blkMeta1 (bp.bFull - 1)) = bp.unresStack (bp.unresLen - 1)
  hur_ne : ∀ i < L.maxBlks, i ≠ bp.blkMeta1 (bp.bFull - 1) →
    L.rdUnresStack s₂.mem i = L.rdUnresStack s₁.mem i
  hm1_eq : ∀ Q < L.maxBlks, L.rdBlkMeta1 s₂.mem Q =
    if bp.blkMeta1 (bp.bFull - 1) < bp.unresLen - 1 ∧ Q = bp.unresStack (bp.unresLen - 1) then
      bp.blkMeta1 (bp.bFull - 1)
    else L.rdBlkMeta1 s₁.mem Q

private structure CommitPopElsePost (L : BlockPoolLayout) (bp : BlockPoolState)
    (s₀ s₁ s₂ t : Memory.State) : Prop where
  prep : CommitPopElsePrepPost L bp s₀ s₁ s₂
  hm3 : Memory.Modifies (L.hdrReg ∪ L.bktMetaReg) s₂ t
  hh0 : t.mem (L.hdrBase + 0) = bp.nSide - 1
  hh_ne3 : ∀ j < 8, j ≠ 0 → t.mem (L.hdrBase + j) = s₂.mem (L.hdrBase + j)

private theorem commitPop_rep_else_bkt_eqs {w b : ℕ} {L : BlockPoolLayout}
    {s₀ s₁ s₂ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hm1 : Memory.Modifies (L.hdrReg ∪ L.tailRingReg) s₀ s₁)
    (hm2 : Memory.Modifies (L.hdrReg ∪ L.blkReg) s₁ s₂)
    (hm3 : Memory.Modifies (L.hdrReg ∪ L.bktMetaReg) s₂ t)
    (htr_s1 : ∀ b' < L.M, ∀ rk < 6 * L.K, L.rdTailRing s₁.mem b' rk = L.rdTailRing s₀.mem b' rk)
    (hbm_ne : ∀ b' < L.M, ∀ j < 5, (b' ≠ b ∨ j ≠ 1) →
      L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta s₂.mem (L.bktStride * b' + j)) :
    (∀ b' < L.M, ∀ j < 5, (b' ≠ b ∨ j ≠ 1) →
      L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta s₀.mem (L.bktStride * b' + j)) ∧
    (∀ b' < L.M, ∀ rk < 6 * L.K, L.rdTailRing t.mem b' rk = L.rdTailRing s₀.mem b' rk) := by
  have hd := hval.disj_pairs
  have hfr1 : L.inFrontier s₁.frontier := fun a ha => lt_of_lt_of_le (hfr a ha) hm1.1
  have hfr2 : L.inFrontier s₂.frontier := fun a ha => lt_of_lt_of_le (hfr1 a ha) hm2.1
  refine ⟨fun b' hb' j hj hne => (hbm_ne b' hb' j hj hne).trans ?_, fun b' hb' rk hrk => ?_⟩
  · exact (rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.1
      (Disjoint.union_left hd.1.1 hd.2.1.2.2.1.symm)
      (BlockPoolLayout.bktMeta_idx_lt hval hb' hj) hm2).trans
      (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.1
        (Disjoint.union_left hd.1.1 hd.2.1.2.1.symm)
        (BlockPoolLayout.bktMeta_idx_lt hval hb' hj) hm1)
  · have hidx := BlockPoolLayout.tailRing_idx_lt hb' hrk
    exact (rdPacked_eq_of_modifies_disj hval hfr2 L.reg_sub_fp.2.2.2.1
        (Disjoint.union_left hd.1.2.2.1 hd.2.1.2.1) hidx hm3).trans
      ((rdPacked_eq_of_modifies_disj hval hfr1 L.reg_sub_fp.2.2.2.1
        (Disjoint.union_left hd.1.2.2.1 hd.2.2.2.1.1.symm) hidx hm2).trans (htr_s1 b' hb' rk hrk))

private theorem commitPop_else_blk_prep {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ s₂ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced) (hb : b < L.M) (hr0 : bp.rem = 0)
    (hcnt : 0 < bp.bktCount b) (cep : CommitPopElsePost L bp s₀ s₁ s₂ t) :
    let bp' := bp.commitPopBktBack b
    (∀ P ≤ bp'.bFull, L.rdBlkTag t.mem P = bp'.blkTag P) ∧
    (∀ P < bp'.bFull, L.rdBlkMeta1 t.mem P = bp'.blkMeta1 P) ∧
    (∀ P ≤ bp'.bFull, L.rdBlkMeta2 t.mem P = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, L.rdUnresStack t.mem i = bp'.unresStack i) := by
  have hd := hval.disj_pairs
  have p := cep.prep
  have hpf := commitPop_pre_facts hrep hbal hb hcnt
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := hpf.2.2.2 hr0
  have hfr2 : L.inFrontier s₂.frontier := fun a ha =>
    lt_of_lt_of_le (lt_of_lt_of_le (hfr a ha) p.hm1.1) p.hm2.1
  have h_s1_bl : ∀ idx < 4 * L.maxBlks, readPacked L.blkBase L.ptrBits L.w s₁.mem idx =
      readPacked L.blkBase L.ptrBits L.w s₀.mem idx := fun idx hi =>
    rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.1
      (Disjoint.union_left hd.1.2.2.2.1 hd.2.2.2.1.1) hi p.hm1
  have h_t_bl : ∀ idx < 4 * L.maxBlks, readPacked L.blkBase L.ptrBits L.w t.mem idx =
      readPacked L.blkBase L.ptrBits L.w s₂.mem idx := fun idx hi =>
    rdPacked_eq_of_modifies_disj hval hfr2 L.reg_sub_fp.2.2.2.2.1
      (Disjoint.union_left hd.1.2.2.2.1 hd.2.1.2.2.1) hi cep.hm3
  exact commitPop_rep_else_blk_arr hrep hbal hb hr0 hcnt
    (fun Q hQ => ⟨(h_t_bl _ (by omega)).trans ((p.hblk_tg Q hQ).1.trans (h_s1_bl _ (by omega))),
      (h_t_bl _ (by omega)).trans ((p.hblk_tg Q hQ).2.trans (h_s1_bl _ (by omega)))⟩)
    ((h_t_bl _ (by omega)).trans p.hur_eq)
    (fun i hi hne => (h_t_bl _ (by omega)).trans ((p.hur_ne i hi hne).trans (h_s1_bl _ (by omega))))
    (fun Q hQ => by
      have h0 := (h_t_bl _ (by omega)).trans (p.hm1_eq Q hQ)
      unfold BlockPoolLayout.rdBlkMeta1 at h0 ⊢
      rw [h0]
      split_ifs
      · rfl
      · exact h_s1_bl _ (by omega))

private theorem commitPop_rep_else {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ s₂ t : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced) (hb : b < L.M) (hr0 : bp.rem = 0)
    (hcnt : 0 < bp.bktCount b) (cep : CommitPopElsePost L bp s₀ s₁ s₂ t)
    (hbm : L.rdBktMeta t.mem (L.bktStride * b + 1) = bp.r b - 1)
    (hbm_ne : ∀ b' < L.M, ∀ j < 5, (b' ≠ b ∨ j ≠ 1) →
      L.rdBktMeta t.mem (L.bktStride * b' + j) = L.rdBktMeta s₂.mem (L.bktStride * b' + j)) :
    BlockPoolRep L (bp.commitPopBktBack b) t.mem := by
  have p := cep.prep
  have hpf := commitPop_pre_facts hrep hbal hb hcnt
  have hblk_u := commitPop_else_blk_prep hval hfr hrep hbal hb hr0 hcnt cep
  have hm_all := modifies_htbb_frame p.hm1 p.hm2 cep.hm3
  obtain ⟨hbm_all, htr_all⟩ := commitPop_rep_else_bkt_eqs hval hfr p.hm1 p.hm2 cep.hm3
    p.htr_s1 hbm_ne
  have hbkt := commitPop_rep_bkt_common hval hfr hrep hbal hb hbm hbm_all htr_all hm_all
  have htb := commitPop_rep_else_tb hval hfr hrep hbal hr0 (hpf.2.2.2 hr0).2.2.2.2.2.2.2.2
    p.hm1 p.hm2 cep.hm3 p.hft_eq p.hft_ne p.htb_s1
  have hto := commitPop_rep_tailOwner (b := b) hval hfr hrep hbal hm_all
  have hh_eq : ∀ j < 8, j ≠ 0 → j ≠ 1 → j ≠ 3 → t.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j) :=
    fun j hj h0 h1 h3 => (cep.hh_ne3 j hj h0).trans ((p.hh_ne2 j hj h1).trans (p.hh_ne1 j hj h3))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hbkt.1, hbkt.2.1, hbkt.2.2.1, hbkt.2.2.2.1, hbkt.2.2.2.2.1, hbkt.2.2.2.2.2.1,
    hbkt.2.2.2.2.2.2, hblk_u.1, hblk_u.2.1, hblk_u.2.2.1, hblk_u.2.2.2,
    htb.1, htb.2, hto.1, hto.2⟩
  all_goals unfold BlockPoolState.commitPopBktBack
  all_goals rw [ite_eq_right (by omega : ¬ 0 < bp.rem)]
  all_goals dsimp only
  · exact hrep.M_eq
  · exact hrep.K_eq
  · exact hrep.maxSlabs_eq
  · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hrep.nSide_lt
  · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hrep.nSide_fits
  · exact cep.hh0
  · exact (cep.hh_ne3 1 (by omega) (by omega)).trans p.hh1
  · exact (hh_eq 2 (by omega) (by omega) (by omega) (by omega)).trans hrep.hdr_tbHighWater
  · exact (cep.hh_ne3 3 (by omega) (by omega)).trans ((p.hh_ne2 3 (by omega) (by omega)).trans
      p.hh3)
  · exact (hh_eq 4 (by omega) (by omega) (by omega) (by omega)).trans hrep.hdr_topSwapAct
  · exact (hh_eq 5 (by omega) (by omega) (by omega) (by omega)).trans hrep.hdr_topSwapSrc
  · exact (hh_eq 6 (by omega) (by omega) (by omega) (by omega)).trans hrep.hdr_topSwapDst
  · exact (hh_eq 7 (by omega) (by omega) (by omega) (by omega)).trans hrep.hdr_topSwapCur

private theorem commitPop_else_free_step {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced)
    (hb : b < L.M) (hcnt : 0 < bp.bktCount b) (hr0 : bp.rem = 0) :
    let prog : Memory.Prog Unit := do
      let tb ← rdBlkArrProg (L, 4 * bp.bFull + 2)
      freeTbProg (L, tb)
    Memory.FramedTriple w s₀ prog 8 (L.hdrReg ∪ L.tailRingReg) fun res s₁ =>
      res = () ∧ s₁.frontier = s₀.frontier ∧ Memory.WellFormed w s₁ ∧
      s₁.mem (L.hdrBase + 1) = bp.unresLen ∧ s₁.mem (L.hdrBase + 3) = bp.freeTbTop + 1 ∧
      (∀ j < 8, j ≠ 3 → s₁.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j)) ∧
      L.rdFreeTbStack s₁.mem bp.freeTbTop = bp.blkMeta2 bp.bFull ∧
      (∀ i < 8 * L.M, i ≠ bp.freeTbTop → L.rdFreeTbStack s₁.mem i = L.rdFreeTbStack s₀.mem i) ∧
      (∀ tb < 8 * L.M, L.rdTbPhysBlk s₁.mem tb = L.rdTbPhysBlk s₀.mem tb) ∧
      (∀ b' < L.M, ∀ rk < 6 * L.K, L.rdTailRing s₁.mem b' rk = L.rdTailRing s₀.mem b' rk) ∧
      L.rdBlkMeta1 s₁.mem (bp.bFull - 1) = bp.blkMeta1 (bp.bFull - 1) ∧
      L.rdUnresStack s₁.mem (bp.unresLen - 1) = bp.unresStack (bp.unresLen - 1) := by
  have hd := hval.disj_pairs
  have hpf := commitPop_pre_facts hrep hbal hb hcnt
  obtain ⟨hBf, _, _, _, _, _, htb_lt, hft_lt, _⟩ := hpf.2.2.2 hr0
  have hbf_lt : bp.bFull < L.maxBlks := hbal.core.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have hm2_e : readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * bp.bFull + 2) =
      bp.blkMeta2 bp.bFull := hrep.blkMeta2 bp.bFull le_rfl
  have hrd2 := hm2_e ▸ ft_rdBlk hval hfr (show 4 * bp.bFull + 2 < 4 * L.maxBlks by omega)
  refine (show Memory.FramedTriple w s₀ _ (2 + 6) (L.hdrReg ∪ L.tailRingReg) _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call_eq hrd2 (Set.empty_subset _) ?_
  refine (freeTbProg_framedTriple hval hwf hfr htb_lt
    (hrep.hdr_freeTbTop ▸ hft_lt)).weaken Set.Subset.rfl
    fun res s1 ⟨hr, f1, hw1, hh3, hh_ne1, hft_eq, hft_ne, htr_s1, htb_s1⟩ hm1 => ?_
  have h_bl1 : ∀ idx < 4 * L.maxBlks, readPacked L.blkBase L.ptrBits L.w s1.mem idx =
      readPacked L.blkBase L.ptrBits L.w s₀.mem idx := fun idx hi =>
    rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.1
      (Disjoint.union_left hd.1.2.2.2.1 hd.2.2.2.1.1) hi hm1
  rw [hrep.hdr_freeTbTop] at hh3 hft_eq hft_ne
  exact ⟨hr, f1, hw1, (hh_ne1 1 (by omega) (by omega)).trans hrep.hdr_unresLen, hh3, hh_ne1,
    hft_eq, hft_ne, htb_s1, htr_s1,
    (h_bl1 _ (by omega)).trans (hrep.blkMeta1 (bp.bFull - 1) (by omega)),
    (h_bl1 _ (by omega)).trans (hrep.unresStack _ (by omega))⟩

private theorem commitPop_else_prep_ft {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced)
    (hb : b < L.M) (hcnt : 0 < bp.bktCount b) (hr0 : bp.rem = 0) :
    let prog : Memory.Prog Unit := do
      let tb ← rdBlkArrProg (L, 4 * bp.bFull + 2)
      freeTbProg (L, tb)
      let pos ← rdBlkArrProg (L, 4 * (bp.bFull - 1) + 1)
      unresRemoveAtProg (L, pos)
    Memory.FramedTriple w s₀ prog 24 L.footprint fun res s₂ =>
      res = () ∧ s₂.frontier = s₀.frontier ∧ Memory.WellFormed w s₂ ∧
      L.BktMetaOtherFrame s₀.mem s₂.mem ∧
      ∃ s₁ : Memory.State, CommitPopElsePrepPost L bp s₀ s₁ s₂ := by
  have hd := hval.disj_pairs
  have hpf := commitPop_pre_facts hrep hbal hb hcnt
  obtain ⟨_, _, _, hu_pos, hu_le, hPl, _, _, _⟩ := hpf.2.2.2 hr0
  have hbf_lt : bp.bFull < L.maxBlks := hbal.core.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  refine (show Memory.FramedTriple w s₀ _ (8 + (2 + 14)) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  rw [← bind_assoc]
  refine Memory.FramedTriple.call (commitPop_else_free_step hval hwf hfr hrep hbal hb hcnt hr0)
    (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.2.2.1)
    fun _ s1 ⟨_, f1, hw1, h_u1, hh3, hh_ne1, hft_eq, hft_ne, htb_s1, htr_s1, hs1_b1, hs1_ust⟩
      hm1 => ?_
  have hfr1 : L.inFrontier s1.frontier := f1 ▸ hfr
  unfold BlockPoolLayout.rdBlkMeta1 at hs1_b1
  have hrd3 := hs1_b1 ▸ ft_rdBlk hval hfr1 (show 4 * (bp.bFull - 1) + 1 < 4 * L.maxBlks by omega)
  refine Memory.FramedTriple.call_eq (hrd3.frame_mono (Set.empty_subset _)) Set.Subset.rfl ?_
  have hft_u := unresRemoveAtProg_framedTriple hval hw1 hfr1 (idx := bp.blkMeta1 (bp.bFull - 1))
    (by omega) (by omega) (by omega) (h_u1 ▸ hs1_ust ▸ hPl)
  refine hft_u.weaken (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.2.2.2.1)
    fun _ s2 ⟨_, f2, hw2, hh1, hh_ne2, hblk_tg, hur_eq, hur_ne, hm1_eq⟩ hm2 => ?_
  have h_bm_12 : L.BktMetaOtherFrame s₀.mem s2.mem :=
    (BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr
      (Disjoint.union_left hd.1.1 hd.2.1.2.1.symm) hm1).trans
      (BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr1
        (Disjoint.union_left hd.1.1 hd.2.1.2.2.1.symm) hm2)
  rw [h_u1] at hh1 hur_eq hm1_eq
  rw [hs1_ust] at hur_eq hm1_eq
  exact ⟨rfl, f2.trans f1, hw2, h_bm_12, s1,
    ⟨hm1, hm2, hh1, hh3, hh_ne1, hh_ne2, hft_eq, hft_ne, htb_s1, htr_s1,
      hblk_tg, hur_eq, hur_ne, hm1_eq⟩⟩

private theorem commitPop_else_ft {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced)
    (hb : b < L.M) (hcnt : 0 < bp.bktCount b) (hr0 : bp.rem = 0) :
    let prog : Memory.Prog Unit := do
      let tb ← rdBlkArrProg (L, 4 * bp.bFull + 2)
      freeTbProg (L, tb)
      let pos ← rdBlkArrProg (L, 4 * (bp.bFull - 1) + 1)
      unresRemoveAtProg (L, pos)
      Memory.write (L.hdrBase + 0) (bp.nSide - 1)
      wrBktMetaProg (L, (L.bktStride * b + 1, bp.r b - 1))
    Memory.FramedTriple w s₀ prog 29 L.footprint fun res t =>
      res = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (bp.commitPopBktBack b) t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hns_f : Fits w (bp.nSide - 1) :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hval.hwEq ▸ hrep.nSide_fits)
  have hr_lt : bp.r b - 1 < 2 ^ L.ptrBits :=
    ((Nat.sub_le _ _).trans_lt (hrep.K_eq ▸ (hbal.core.bkt_bounds b (hrep.M_eq ▸ hb)).2.1)).trans_le
      (ptr_bounds hval).2.2.1
  have hprep := commitPop_else_prep_ft hval hwf hfr hrep hbal hb hcnt hr0
  dsimp only at hprep ⊢
  rw [← bind_assoc, ← bind_assoc] at hprep
  rw [← bind_assoc, ← bind_assoc, ← bind_assoc]
  refine (show Memory.FramedTriple w s₀ _ (24 + 5) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call hprep Set.Subset.rfl
    fun _ s2 ⟨_, f12, hw2, h_bm_12, s1, p⟩ _ => ?_
  have hfr2 : L.inFrontier s2.frontier := f12 ▸ hfr
  refine (commitPop_write2_ft hval hw2 hfr2 hb hns_f hr_lt).weaken
    (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.1)
    fun _ t ⟨hr_u, ft, hwt, hh0, hh_ne3, hbm, hbm_ne, hbmo3⟩ hm3 => ?_
  exact ⟨hr_u, ft.trans f12, hwt, commitPop_rep_else hval hfr hrep hbal hb hr0 hcnt
    ⟨p, hm3, hh0, hh_ne3⟩ hbm hbm_ne, h_bm_12.trans hbmo3⟩

/-- Framed correctness-and-cost triple for `commitPopBktBackMetaProg` (`cost ≤ 32`). -/
theorem commitPopBktBackMetaProg_framedTriple {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced)
    (hb : b < L.M) (hcnt : 0 < bp.bktCount b) :
    Memory.FramedTriple w s₀ (commitPopBktBackMetaProg (L, b)) 32 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (bp.commitPopBktBack b) t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hK := hrep.K_eq
  have hpf := commitPop_pre_facts hrep hbal hb hcnt
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  have hns_f : Fits w (bp.nSide - 1) :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hval.hwEq ▸ hrep.nSide_fits)
  have hr_lt : bp.r b - 1 < 2 ^ L.ptrBits :=
    ((Nat.sub_le _ _).trans_lt (hK ▸ (hbal.core.bkt_bounds b (hrep.M_eq ▸ hb)).2.1)).trans_le
      (ptr_bounds hval).2.2.1
  have hrd1 := (hrep.bkt_r b hb) ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega))
  unfold commitPopBktBackMetaProg
  dsimp only
  refine (show Memory.FramedTriple w s₀ _ (1 + (2 + 29)) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.read_bind (by omega) ?_
  rw [hrep.hdr_nSide]
  refine (show Memory.FramedTriple w s₀ _ (2 + 29) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call_eq (c₁ := 2) (c₂ := 29) hrd1 (Set.empty_subset _) ?_
  by_cases hr : 0 < bp.nSide % L.K
  · have hr' : 0 < bp.rem := by simpa only [BlockPoolState.rem, hK] using hr
    rw [ite_eq_left hr]
    refine ((commitPop_write2_ft hval hwf hfr hb hns_f hr_lt).weaken
      (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.1)
      fun _ t ⟨hr_u, ft, hwt, hh0, hh_ne, hbm, hbm_ne, hbmo⟩ hm =>
        ⟨hr_u, ft, hwt,
          commitPop_rep_then hval hfr hrep hbal hb hr' hcnt hh0 hh_ne hbm hbm_ne hm,
          hbmo⟩).mono (by decide) fun _ _ h => h
  · have hr0 : bp.rem = 0 := by
      rw [BlockPoolState.rem, hK]
      omega
    rw [ite_eq_right hr]
    have hbf_eq : bp.nSide / L.K = bp.bFull := by rw [← hK, BlockPoolState.bFull]
    rw [hbf_eq]
    exact commitPop_else_ft hval hwf hfr hrep hbal hb hcnt hr0

private theorem commitPop_else_realize_aux {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s)
    (hfr : L.inFrontier s.frontier) (hrep : BlockPoolRep L bp s.mem) (hbal : bp.Balanced)
    (hb : b < L.M) (hcnt : 0 < bp.bktCount b) (hr0 : bp.rem = 0) :
    let s1 := (Memory.spec 0).clientState s (freeTbProg (L, bp.blkMeta2 bp.bFull))
    let s2 := (Memory.spec 0).clientState s1 (unresRemoveAtProg (L, bp.blkMeta1 (bp.bFull - 1)))
    L.inFrontier s1.frontier ∧ s1.mem (L.hdrBase + 1) = bp.unresLen ∧
    L.rdBlkMeta1 s1.mem (bp.bFull - 1) = bp.blkMeta1 (bp.bFull - 1) ∧
    L.rdUnresStack s1.mem (bp.unresLen - 1) = bp.unresStack (bp.unresLen - 1) ∧
    L.inFrontier s2.frontier ∧ s2.frontier = s.frontier := by
  have hd := hval.disj_pairs
  have hpf := commitPop_pre_facts hrep hbal hb hcnt
  obtain ⟨_, _, hpos, hu_pos, hu_le, hPl, htb_lt, hft_lt, _⟩ := hpf.2.2.2 hr0
  have hbf_lt : bp.bFull < L.maxBlks := hbal.core.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have hfb := framedTriple_iff_realization.mp
    (freeTbProg_framedTriple hval hwf hfr htb_lt (hrep.hdr_freeTbTop ▸ hft_lt))
  obtain ⟨_, _, hm1, _, f1, hw1, _, hh_ne1, _, _, _, _⟩ := hfb
  have hfr1 : L.inFrontier ((Memory.spec 0).clientState s
      (freeTbProg (L, bp.blkMeta2 bp.bFull))).frontier := f1 ▸ hfr
  have h_u1 : ((Memory.spec 0).clientState s (freeTbProg (L, bp.blkMeta2 bp.bFull))).mem
      (L.hdrBase + 1) = bp.unresLen :=
    (hh_ne1 1 (by omega) (by omega)).trans hrep.hdr_unresLen
  have hs1_b1 : L.rdBlkMeta1 _ (bp.bFull - 1) = bp.blkMeta1 (bp.bFull - 1) :=
    (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.1
      (Disjoint.union_left hd.1.2.2.2.1 hd.2.2.2.1.1) (by omega) hm1).trans
      (hrep.blkMeta1 (bp.bFull - 1) (by omega))
  have hs1_ust : L.rdUnresStack _ (bp.unresLen - 1) = bp.unresStack (bp.unresLen - 1) :=
    (rdPacked_eq_of_modifies_disj hval hfr L.reg_sub_fp.2.2.2.2.1
      (Disjoint.union_left hd.1.2.2.2.1 hd.2.2.2.1.1) (by omega) hm1).trans
      (hrep.unresStack _ (by omega))
  have hur := framedTriple_iff_realization.mp (unresRemoveAtProg_framedTriple hval hw1
    hfr1 (idx := bp.blkMeta1 (bp.bFull - 1)) (by omega) (by omega) (by omega)
    (by
      rw [h_u1, hs1_ust]
      exact hPl))
  obtain ⟨_, _, _, _, f2, _, _, _, _, _, _, _⟩ := hur
  exact ⟨hfr1, h_u1, hs1_b1, hs1_ust, (f2.trans f1) ▸ hfr, f2.trans f1⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `commitPopBktBackMetaProg`. -/
theorem realizesBounded_commitPopBktBackMeta :
    RealizesBounded .exact commitPopBktBackMetaProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      CommitPopBktBackMetaPre (fun _ _ => 0) := by
  have hbm_r := realizesBounded_rdBktMeta
  have hbm_w := realizesBounded_wrBktMeta
  have hbk := realizesBounded_rdBlkArr
  have hftb := realizesBounded_freeTb
  have hurm := realizesBounded_unresRemoveAt
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hbal, hb, hcnt, _⟩ := h
    have hK := hrep.K_eq
    have hpf := commitPop_pre_facts hrep hbal hb hcnt
    have : Fits w bp.bFull := (Nat.div_le_self bp.nSide bp.K).trans_lt (hval.hwEq ▸ hrep.nSide_fits)
    have hr_b := hrep.bkt_r b hb
    unfold BlockPoolLayout.rdBktMeta at hr_b
    have : Fits w (bp.r b) := hr_b ▸ hval.fits_readPacked_ptr
    have := hval.bounds_for_omega
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    have hbf_lt : bp.bFull < L.maxBlks := hbal.core.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
    repeat rw [clientState_rdBktMetaProg] at *
    simp only [clientResult_rdBktMetaProg, BlockPoolLayout.rdBktMeta, hr_b] at *
    try simp only [show s.mem L.hdrBase = bp.nSide from by
      simpa only [Nat.add_zero] using hrep.hdr_nSide] at *
  all_goals first
    | exact hval | exact hfr | exact hval.K_pos.ne'
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 1) (by omega)
    | (unfold Fits at *
       omega)
    | (by_cases hr : 0 < bp.nSide % L.K
       · exact absurd (by simpa only [← hrep.hdr_nSide, Nat.add_zero] using hr) hc
       · have hr0 : bp.rem = 0 := by
           rw [BlockPoolState.rem, hK]
           omega
         obtain ⟨_, _, _, _, _, _, htb_lt, hft_lt, _⟩ := hpf.2.2.2 hr0
         have hbf_eq : bp.nSide / L.K = bp.bFull := by rw [← hK, BlockPoolState.bFull]
         have hblk_bf := hrep.blkMeta2 bp.bFull le_rfl
         have hax := commitPop_else_realize_aux hval hmem hfr hrep hbal hb hcnt hr0
         have hb1 := hax.2.2.1
         unfold BlockPoolLayout.rdBlkMeta1 at hb1
         unfold BlockPoolLayout.rdBlkMeta2 at hblk_bf
         repeat rw [clientState_rdBlkArrProg] at *
         repeat rw [clientResult_rdBlkArrProg] at *
         simp only [hbf_eq, hblk_bf, hb1, hax.2.1, hax.2.2.2.1] at *
         first
         | exact (by omega : 4 * bp.bFull + 2 < 4 * L.maxBlks)
         | exact (by omega : 4 * bp.bFull + 2 < 4 * L.maxBlks).trans hval.hfitBlk
         | exact (by omega : 4 * (bp.bFull - 1) + 1 < 4 * L.maxBlks)
         | exact (by omega : 4 * (bp.bFull - 1) + 1 < 4 * L.maxBlks).trans hval.hfitBlk
         | (rw [hax.2.2.2.2.2] at *
            simp only [hrep.hdr_freeTbTop] at *
            unfold Fits at *
            omega))

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
