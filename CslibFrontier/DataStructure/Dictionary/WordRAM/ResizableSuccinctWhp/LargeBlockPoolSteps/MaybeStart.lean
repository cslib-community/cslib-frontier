/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolSteps.Frame
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Logic.Function.UpdateKernel

/-!
# Job-Startup Preservation for `BlockPoolState`

All definitions and theorems in this module are **original**. They prove `CoreValid` and live
`toPhys` preservation when `BlockPoolState.maybeStartBktJob` starts a promotion or demotion job
on an idle bucket (performing zero physical swaps).

## Main definitions

* `BlockPoolState.MaybeStartPromoteFrame`: named metadata-frame facts when starting a promotion
  job on an idle bucket via `maybeStartPromoteState`.

## Main results

* `BlockPoolState.CoreValid.maybeStartPromote_frame`: shared metadata-frame facts when starting a
  promotion job on an idle bucket (`unresStack findPromoteIdx` lies at least three blocks below
  `bFull`, avoids active top-swap endpoints, and is the sole retagged block).
* `BlockPoolState.CoreValid.maybeStartBktJob_spec`: starting a promotion or demotion job on an
  idle bucket satisfies `PureStepPreserves`, preserving `CoreValid`, `nSide`, `bktCount`, and
  every live `toPhys` coordinate with zero swaps.

## Implementation notes

Packaging promotion startup metadata as `MaybeStartPromoteFrame` and the top-level specification as
`PureStepPreserves` replaces positional conjunction projection chains in downstream metadata-program
and hysteresis proofs with named field projections. Demotion startup factors its shared
`allocTbFor` field-preservation facts into a private `MaybeStartDemoteMeta` structure so the
tail-block allocator, tail-ring bijection, `CoreValid`, and `toPhys` proofs reuse one clean frame.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure

namespace BlockPoolState

/-- Shared metadata-frame facts for `maybeStartPromoteState bp b`: `findPromoteIdx` selects an
unreserved block `P_act = bp.unresStack bp.findPromoteIdx` with `P_act + 3 ≤ bp.bFull`, avoids
active top-swap endpoints, retags only `P_act` from `0` to `2`, preserves `blkMeta1` on all
non-unreserved blocks, and preserves `actCur`. -/
structure MaybeStartPromoteFrame (bp : BlockPoolState) (b : ℕ) : Prop where
  /-- The selected unreserved-stack index lies below `bp.unresLen`. -/
  idx_lt : bp.findPromoteIdx < bp.unresLen
  /-- The selected physical block is a full block `< bp.bFull`. -/
  blk_lt : bp.unresStack bp.findPromoteIdx < bp.bFull
  /-- The selected block stays at least three blocks below `bp.bFull`. -/
  blk_add_three_le : bp.unresStack bp.findPromoteIdx + 3 ≤ bp.bFull
  /-- The selected block is initially unreserved (`blkTag = 0`). -/
  blkTag_old : bp.blkTag (bp.unresStack bp.findPromoteIdx) = 0
  /-- The selected block avoids active top-swap endpoints. -/
  avoids_topSwap : bp.topSwapAct = 0 ∨
    (bp.unresStack bp.findPromoteIdx ≠ bp.topSwapDst ∧
      bp.unresStack bp.findPromoteIdx ≠ bp.topSwapSrc)
  /-- The selected block is retagged to active (`2`). -/
  blkTag_new : (maybeStartPromoteState bp b).blkTag (bp.unresStack bp.findPromoteIdx) = 2
  /-- Every other block keeps its original tag. -/
  blkTag_ne : ∀ P ≠ bp.unresStack bp.findPromoteIdx,
    (maybeStartPromoteState bp b).blkTag P = bp.blkTag P
  /-- Every non-unreserved block keeps its original `blkMeta1`. -/
  blkMeta1_ne_zero : ∀ P, bp.blkTag P ≠ 0 →
    (maybeStartPromoteState bp b).blkMeta1 P = bp.blkMeta1 P
  /-- Every bucket keeps its original `actCur`. -/
  actCur : ∀ b', (maybeStartPromoteState bp b).actCur b' = bp.actCur b'

section MaybeStartHelpers

variable {bp bp' : BlockPoolState}

private theorem CoreValid.retag_act_add (hv : bp.CoreValid) (bp' : BlockPoolState)
    {b P_act : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0)
    (hP_lt : P_act < bp.bFull) (hP_ne2 : bp.blkTag P_act ≠ 2)
    (hM : bp'.M = bp.M) (hBf : bp'.bFull = bp.bFull)
    (hab_b : bp'.actBlk b = P_act) (hab_ne : ∀ b' ≠ b, bp'.actBlk b' = bp.actBlk b')
    (hac_b : bp'.actCode b ≠ 0) (hac_ne : ∀ b' ≠ b, bp'.actCode b' = bp.actCode b')
    (hbt_P : bp'.blkTag P_act = 2) (hbt_ne : ∀ P ≠ P_act, bp'.blkTag P = bp.blkTag P)
    (hm1_P : bp'.blkMeta1 P_act = b)
    (hm1_2 : ∀ P < bp.bFull, bp.blkTag P = 2 → bp'.blkMeta1 P = bp.blkMeta1 P) :
    (∀ b' < bp'.M, bp'.actCode b' ≠ 0 →
      bp'.actBlk b' < bp'.bFull ∧ bp'.blkTag (bp'.actBlk b') = 2 ∧
      bp'.blkMeta1 (bp'.actBlk b') = b') ∧
    (∀ P < bp'.bFull, bp'.blkTag P = 2 →
      bp'.blkMeta1 P < bp'.M ∧ bp'.actCode (bp'.blkMeta1 P) ≠ 0 ∧
      bp'.actBlk (bp'.blkMeta1 P) = P) := by
  refine ⟨fun b' hb' hne => ?_, fun P hP ht2 => ?_⟩
  · rw [hM] at hb'
    rw [hBf]
    by_cases he : b' = b
    · obtain rfl := he
      rw [hab_b]
      exact ⟨hP_lt, hbt_P, hm1_P⟩
    · rw [hac_ne b' he] at hne
      rw [hab_ne b' he]
      obtain ⟨hP_lt', ht2', hm1'⟩ := hv.act_fwd b' hb' hne
      have hneP : bp.actBlk b' ≠ P_act := fun h => hP_ne2 (h ▸ ht2')
      rw [hbt_ne _ hneP, hm1_2 _ hP_lt' ht2']
      exact ⟨hP_lt', ht2', hm1'⟩
  · rw [hBf] at hP
    rw [hM]
    by_cases hPe : P = P_act
    · obtain rfl := hPe
      rw [hm1_P]
      exact ⟨hb, hac_b, hab_b⟩
    · rw [hbt_ne P hPe] at ht2
      obtain ⟨hb_lt, hact_ne, hab_eq⟩ := hv.act_bwd P hP ht2
      have hbm : bp.blkMeta1 P ≠ b := fun h => hact_ne (h ▸ hc0)
      rw [hm1_2 P hP ht2, hac_ne _ hbm, hab_ne _ hbm]
      exact ⟨hb_lt, hact_ne, hab_eq⟩

private theorem CoreValid.blkMeta1_ne_of_idle (hv : bp.CoreValid)
    {b P : ℕ} (hP : P ≤ bp.bFull) (ht2 : bp.blkTag P = 2) (hc0 : bp.actCode b = 0) :
    bp.blkMeta1 P ≠ b := by
  have hPl : P < bp.bFull := lt_of_le_of_ne hP fun he => by
    rw [he, hv.blkTag_top] at ht2
    omega
  obtain ⟨_, hact_ne, _⟩ := hv.act_bwd P hPl ht2
  exact fun h => hact_ne (h ▸ hc0)

end MaybeStartHelpers

section MaybeStartPromote

variable {bp : BlockPoolState}

/-- Shared metadata-frame facts for `maybeStartPromoteState bp b`: retags only
`P_act = unresStack findPromoteIdx` from `0` to `2` with `P_act + 3 ≤ bFull`, avoids active
top-swap endpoints, preserves `blkMeta1` on all non-unreserved blocks, and preserves `actCur`. -/
theorem CoreValid.maybeStartPromote_frame (hv : bp.CoreValid)
    {b : ℕ} (hc0 : bp.actCode b = 0) (h5 : 5 ≤ bp.unresLen) :
    MaybeStartPromoteFrame bp b := by
  have hK := hv.K_pos
  obtain ⟨_, hidx_lt, hP_add3, hP_avoids⟩ := hv.findPromoteIdx_spec h5
  obtain ⟨hP_lt, hP_tag0, _⟩ := hv.unres_fwd bp.findPromoteIdx hidx_lt
  exact
    { idx_lt := hidx_lt
      blk_lt := hP_lt
      blk_add_three_le := hP_add3
      blkTag_old := hP_tag0
      avoids_topSwap := hP_avoids
      blkTag_new := Function.update_self ..
      blkTag_ne := fun _ h => Function.update_of_ne h ..
      blkMeta1_ne_zero := fun P ht => by
        have hne : P ≠ bp.unresStack bp.findPromoteIdx := fun h => ht (h.symm ▸ hP_tag0)
        exact (Function.update_of_ne hne ..).trans (hv.unresRemoveAt_blkMeta1_ne0 ht)
      actCur := fun b' => by
        by_cases he : b' = b
        · subst he
          have h1_le : 1 ≤ (maybeStartPromoteState bp b').K := by
            change 1 ≤ bp.K
            omega
          rw [actCur_of_val (Function.update_self ..), actCur_of_val hc0, ite_eq_left rfl,
            ite_eq_right (by decide), ite_eq_left h1_le]
        · exact actCur_of_eq rfl (Function.update_of_ne he ..) }

private theorem CoreValid.maybeStart_promote_spec (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0) (h5 : 5 ≤ bp.unresLen) :
    PureStepPreserves bp (maybeStartPromoteState bp b) := by
  have hK := hv.K_pos
  have hpf := hv.maybeStartPromote_frame hc0 h5
  let P_act := bp.unresStack bp.findPromoteIdx
  let bp' := maybeStartPromoteState bp b
  have hc'_b : bp'.actCode b = 1 := Function.update_self ..
  have hdom_u := retag_dom_remove (bp := bp) (bp' := bp') (P₀ := P_act)
    (bnd := fun s P => P < s.bFull) (pred := fun t => t = 0)
    (fun _ => Iff.rfl) (hpf.blkTag_new ▸ by decide) hpf.blkTag_ne
  obtain ⟨hu_f, hu_b⟩ := hv.unresRemoveAt_unres (bp' := bp') hpf.idx_lt rfl rfl
    (fun P hP ht0 => by
      obtain ⟨_, _, hneP⟩ := (hdom_u P).mp ⟨hP, ht0⟩
      exact Function.update_of_ne hneP ..) hdom_u
  obtain ⟨hs_f, hs_b⟩ := hv.retag_preserves_slab bp' (P₀ := P_act) (hpf.blkTag_old ▸ by decide)
    (hpf.blkTag_new ▸ by decide) hpf.blkTag_ne (fun P _ ht1 => hpf.blkMeta1_ne_zero P (by omega))
  obtain ⟨ha_f, ha_b⟩ := hv.retag_act_add bp' hb hc0 hpf.blk_lt (hpf.blkTag_old ▸ by decide) rfl rfl
    (Function.update_self ..) (fun _ h => Function.update_of_ne h ..)
    (hc'_b ▸ by decide) (fun _ h => Function.update_of_ne h ..) hpf.blkTag_new hpf.blkTag_ne
    (Function.update_self ..) (fun P _ ht2 => hpf.blkMeta1_ne_zero P (by omega))
  obtain ⟨hbt_lt, hbt_top⟩ :=
    hv.blkTag_lt_top_of_retag bp' hpf.blk_lt (hpf.blkTag_new ▸ by decide) hpf.blkTag_ne
  obtain ⟨hq_le, hr_lt, hhd_lt, _, hcur_le_r⟩ := hv.bkt_bounds b hb
  -- Assemble `PureStepPreserves`, leaving only the tail-ring forward/backward checks.
  refine
    { coreValid :=
        { hv with
          blkTag_lt := hbt_lt, blkTag_top := hbt_top, unres_fwd := hu_f, unres_bwd := hu_b,
          slab_fwd := hs_f, slab_bwd := hs_b, act_fwd := ha_f, act_bwd := ha_b,
          bkt_bounds := hv.bkt_bounds_of_single_bkt bp'
            ⟨hq_le, hr_lt, hhd_lt,
              by
                change bp'.actCode b ≤ 2 * bp.K
                omega,
              hpf.actCur b ▸ hcur_le_r⟩
            (fun _ h => Function.update_of_ne h ..),
          tbAlloc := hv.tb_inv_of_same_tag02 (bp' := bp') rfl rfl rfl rfl rfl rfl rfl fun P _ =>
            if hPe : P = P_act then
              hPe ▸ ⟨fun _ => Or.inl hpf.blkTag_old, fun _ => Or.inr hpf.blkTag_new⟩
            else by rw [hpf.blkTag_ne P hPe],
          topSwap_valid := fun ha => by
            change bp.topSwapAct = 1 at ha
            obtain ⟨hcur, hsrc, hdst, hdst0, hsd⟩ := hv.topSwap_valid ha
            have hne : bp.topSwapDst ≠ P_act :=
              hpf.avoids_topSwap.elim (fun h0 => by omega) (fun h => h.1.symm)
            exact ⟨hcur, hsrc, hdst, (hpf.blkTag_ne _ hne).trans hdst0, hsd⟩,
          tail_fwd := fun b' hb' k hge hlt => ?_,
          tail_bwd := fun P hP off hoff hdom hor => ?_ }
      nSide := rfl
      bktCount := fun _ => rfl
      toPhys := fun b' _ loc' _ => toPhys_eq_of_same_layout (hpf.actCur b') fun h2 =>
        Function.update_of_ne (fun (h : b' = b) => actCode_ne_zero_of_lt_actCur h2 (h ▸ hc0)) .. }
  · rw [hpf.actCur] at hge
    obtain ⟨ht_lt, hP_le, hm2, hkind, hob, hor_eq⟩ := hv.tail_fwd b' hb' k hge hlt
    refine ⟨ht_lt, hP_le, hm2, ?_, hob, hor_eq⟩
    set P := bp.tbPhysBlk (bp.tailRing b' ((bp.head b' + k) % (6 * bp.K)) / bp.K)
    change (bp'.blkTag P = 0 ∧ _) ∨ (P < _ ∧ bp'.blkTag P = 2 ∧ bp'.actCur (bp'.blkMeta1 P) ≤ _)
    by_cases hPe : P = P_act
    · rw [hPe]
      have hm1_P : bp'.blkMeta1 P_act = b := Function.update_self ..
      refine Or.inr ⟨hpf.blk_lt, hpf.blkTag_new, ?_⟩
      rw [hm1_P, hpf.actCur, actCur_of_val hc0, ite_eq_left rfl]
      exact Nat.zero_le _
    · rw [hpf.blkTag_ne P hPe]
      exact hkind.imp id fun ⟨hPl, ht2, hgo⟩ =>
        ⟨hPl, ht2, by
          rw [hpf.blkMeta1_ne_zero P (by omega), hpf.actCur]
          exact hgo⟩
  · have hor₁ : bp.blkTag P = 0 ∨ (bp.blkTag P = 2 ∧ bp.actCur (bp.blkMeta1 P) ≤ off) :=
      if hPe : P = P_act then Or.inl (hPe ▸ hpf.blkTag_old)
      else hor.imp (fun h0 => by rwa [hpf.blkTag_ne P hPe] at h0) fun ⟨h2, hgo⟩ => by
        rw [hpf.blkTag_ne P hPe] at h2
        rw [hpf.blkMeta1_ne_zero P (by omega), hpf.actCur] at hgo
        exact ⟨h2, hgo⟩
    have htb := hv.tail_bwd P hP off hoff hdom hor₁
    change _ ∧ _ ∧ bp'.actCur _ ≤ _ ∧ _
    rwa [hpf.actCur]

end MaybeStartPromote

section MaybeStartDemote

variable {bp : BlockPoolState}

/-- Bundled metadata-frame facts for `maybeStartDemoteState bp b` on `slabOf b (q b - 1)`. -/
private structure MaybeStartDemoteMeta (bp : BlockPoolState) (b : ℕ) : Prop where
  blk_lt : bp.slabOf b (bp.q b - 1) < bp.bFull
  blkTag_old : bp.blkTag (bp.slabOf b (bp.q b - 1)) = 1
  blkMeta1_old : bp.blkMeta1 (bp.slabOf b (bp.q b - 1)) = b
  blkMeta2_old : bp.blkMeta2 (bp.slabOf b (bp.q b - 1)) = bp.q b - 1
  M : (maybeStartDemoteState bp b).M = bp.M
  K : (maybeStartDemoteState bp b).K = bp.K
  bFull : (maybeStartDemoteState bp b).bFull = bp.bFull
  rem : (maybeStartDemoteState bp b).rem = bp.rem
  tailRing : (maybeStartDemoteState bp b).tailRing = bp.tailRing
  tailOwnerBkt : (maybeStartDemoteState bp b).tailOwnerBkt = bp.tailOwnerBkt
  tailOwnerRing : (maybeStartDemoteState bp b).tailOwnerRing = bp.tailOwnerRing
  actCur_self : (maybeStartDemoteState bp b).actCur b = bp.K
  actCur_ne : ∀ b' ≠ b, (maybeStartDemoteState bp b).actCur b' = bp.actCur b'
  q_ne : ∀ b' ≠ b, (maybeStartDemoteState bp b).q b' = bp.q b'
  r_ne : ∀ b' ≠ b, (maybeStartDemoteState bp b).r b' = bp.r b'
  head_ne : ∀ b' ≠ b, (maybeStartDemoteState bp b).head b' = bp.head b'
  actCode_ne : ∀ b' ≠ b, (maybeStartDemoteState bp b).actCode b' = bp.actCode b'
  blkTag_new : (maybeStartDemoteState bp b).blkTag (bp.slabOf b (bp.q b - 1)) = 2
  blkTag_ne : ∀ P ≠ bp.slabOf b (bp.q b - 1), (maybeStartDemoteState bp b).blkTag P = bp.blkTag P
  blkMeta1_ne : ∀ P ≠ bp.slabOf b (bp.q b - 1),
    (maybeStartDemoteState bp b).blkMeta1 P = bp.blkMeta1 P
  blkMeta2_ne : ∀ P ≠ bp.slabOf b (bp.q b - 1),
    (maybeStartDemoteState bp b).blkMeta2 P = bp.blkMeta2 P
  effBlk : ∀ P o, (maybeStartDemoteState bp b).effBlk P o = bp.effBlk P o

private theorem CoreValid.maybeStart_demote_meta (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hq_pos : 0 < bp.q b) :
    MaybeStartDemoteMeta bp b := by
  have hK := hv.K_pos
  set P_act := bp.slabOf b (bp.q b - 1)
  obtain ⟨hP_lt, hP_tag1, hP_m1, hP_m2⟩ := hv.slab_fwd b hb (bp.q b - 1) (by omega)
  have hf := bp.allocTbFor_unchanged P_act
  set bp' := maybeStartDemoteState bp b
  have hK' : bp'.K = bp.K := hf.K
  have htsa' : bp'.topSwapAct = bp.topSwapAct := hf.topSwapAct
  have htsc' : bp'.topSwapCur = bp.topSwapCur := hf.topSwapCur
  have htss' : bp'.topSwapSrc = bp.topSwapSrc := hf.topSwapSrc
  have htsd' : bp'.topSwapDst = bp.topSwapDst := hf.topSwapDst
  exact
    { blk_lt := hP_lt
      blkTag_old := hP_tag1
      blkMeta1_old := hP_m1
      blkMeta2_old := hP_m2
      M := hf.M
      K := hK'
      bFull := by
        dsimp only [bFull, bp', maybeStartDemoteState]
        rw [hf.nSide, hf.K]
      rem := by
        dsimp only [rem, bp', maybeStartDemoteState]
        rw [hf.nSide, hf.K]
      tailRing := hf.tailRing
      tailOwnerBkt := hf.tailOwnerBkt
      tailOwnerRing := hf.tailOwnerRing
      actCur_self := by
        rw [actCur_of_val (Function.update_self ..), hK',
          ite_eq_right (by omega), ite_eq_right (by omega)]
        omega
      actCur_ne := fun b' hne =>
        actCur_of_eq hf.K ((Function.update_of_ne hne ..).trans (congrFun hf.actCode b'))
      q_ne := fun b' hne => (Function.update_of_ne hne ..).trans (congrFun hf.q b')
      r_ne := fun b' hne => (Function.update_of_ne hne ..).trans (congrFun hf.r b')
      head_ne := fun b' hne => (Function.update_of_ne hne ..).trans (congrFun hf.head b')
      actCode_ne := fun b' hne => (Function.update_of_ne hne ..).trans (congrFun hf.actCode b')
      blkTag_new := Function.update_self ..
      blkTag_ne := fun P hne => (Function.update_of_ne hne ..).trans (congrFun hf.blkTag P)
      blkMeta1_ne := fun P hne => (Function.update_of_ne hne ..).trans (congrFun hf.blkMeta1 P)
      blkMeta2_ne := hf.blkMeta2_ne
      effBlk := fun P o => by
        unfold effBlk
        rw [htsa', htsc', htss', htsd'] }

private theorem CoreValid.maybeStart_demote_tbAlloc (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hq_pos : 0 < bp.q b) :
    (maybeStartDemoteState bp b).TbAllocInv := by
  set P_act := bp.slabOf b (bp.q b - 1)
  have hm := hv.maybeStart_demote_meta hb hq_pos
  set bp' := maybeStartDemoteState bp b
  have hdom_tb := retag_dom_add (bp := bp) (bp' := bp') (P₀ := P_act)
    (bnd := fun s P => P ≤ s.bFull) (pred := fun t => t = 0 ∨ t = 2)
    (fun _ => by rw [hm.bFull]) ⟨hm.bFull.symm ▸ hm.blk_lt.le, Or.inr hm.blkTag_new⟩ hm.blkTag_ne
  have hnot_old : ¬(P_act ≤ bp.bFull ∧ (bp.blkTag P_act = 0 ∨ bp.blkTag P_act = 2)) :=
    fun ⟨_, h⟩ => by
      rw [hm.blkTag_old] at h
      omega
  exact hv.allocTbFor_inv (bp' := bp') (P_in := P_act) hnot_old
    hm.M rfl rfl rfl rfl (fun _ _ _ => rfl) hdom_tb

private theorem CoreValid.maybeStart_demote_tbPhysBlk_live (hv : bp.CoreValid)
    {b bi ki : ℕ} (hb : b < bp.M) (hq_pos : 0 < bp.q b)
    (hbi : bi < bp.M) (hge : bp.actCur bi ≤ ki) (hlt : ki < bp.r bi) :
    bp.tbPhysBlk (bp.tailRing bi ((bp.head bi + ki) % (6 * bp.K)) / bp.K) ≠
      bp.slabOf b (bp.q b - 1) ∧
    (maybeStartDemoteState bp b).tbPhysBlk
      (bp.tailRing bi ((bp.head bi + ki) % (6 * bp.K)) / bp.K) =
      bp.tbPhysBlk (bp.tailRing bi ((bp.head bi + ki) % (6 * bp.K)) / bp.K) := by
  set P_act := bp.slabOf b (bp.q b - 1)
  have hm := hv.maybeStart_demote_meta hb hq_pos
  have htb_inv := hv.maybeStart_demote_tbAlloc hb hq_pos
  set bp' := maybeStartDemoteState bp b
  have hdom_tb := retag_dom_add (bp := bp) (bp' := bp') (P₀ := P_act)
    (bnd := fun s P => P ≤ s.bFull) (pred := fun t => t = 0 ∨ t = 2)
    (fun _ => by rw [hm.bFull]) ⟨hm.bFull.symm ▸ hm.blk_lt.le, Or.inr hm.blkTag_new⟩ hm.blkTag_ne
  obtain ⟨_, hP_le, hm2_eq, hkind, _, _⟩ := hv.tail_fwd bi hbi ki hge hlt
  have hP02 : bp.blkTag (bp.tbPhysBlk
      (bp.tailRing bi ((bp.head bi + ki) % (6 * bp.K)) / bp.K)) = 0 ∨
      bp.blkTag (bp.tbPhysBlk
      (bp.tailRing bi ((bp.head bi + ki) % (6 * bp.K)) / bp.K)) = 2 :=
    hkind.imp And.left fun ⟨_, ht2, _⟩ => ht2
  have hne : bp.tbPhysBlk (bp.tailRing bi ((bp.head bi + ki) % (6 * bp.K)) / bp.K) ≠ P_act :=
    fun h => by
      rw [h, hm.blkTag_old] at hP02
      omega
  obtain ⟨_, hdom_tag⟩ := (hdom_tb _).mpr (Or.inl ⟨hP_le, hP02⟩)
  obtain ⟨_, htb_eq⟩ := htb_inv.tb_fwd _ (hm.bFull.symm ▸ hP_le) hdom_tag
  exact ⟨hne, by rwa [hm.blkMeta2_ne _ hne, hm2_eq] at htb_eq⟩

private theorem CoreValid.maybeStart_demote_tailInv (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0) (hq_pos : 0 < bp.q b)
    (hr_le : 2 * bp.r b ≤ 7 * bp.K) :
    TailInv (maybeStartDemoteState bp b) := by
  set P_act := bp.slabOf b (bp.q b - 1)
  set bp' := maybeStartDemoteState bp b
  have hm := hv.maybeStart_demote_meta hb hq_pos
  have hr_b : bp'.r b = bp.r b + bp.K := Function.update_self ..
  have hhd_b : bp'.head b = (bp.head b + 5 * bp.K) % (6 * bp.K) := Function.update_self ..
  have hcur0 : bp.actCur b = 0 := by rw [actCur_of_val hc0, ite_eq_left rfl]
  refine ⟨fun b' hb' k hge hlt => ?_, fun P hP off hoff hdom hor => ?_⟩
  -- Forward tail bijection: shift bucket `b`'s tail ring index back by `K`.
  · rw [hm.M] at hb'
    have hcall : ∃ k₀, bp.actCur b' ≤ k₀ ∧ k₀ < bp.r b' ∧
        (bp'.head b' + k) % (6 * bp.K) = (bp.head b' + k₀) % (6 * bp.K) := by
      by_cases he : b' = b
      · obtain rfl := he
        rw [hr_b] at hlt
        rw [hm.actCur_self] at hge
        rw [hhd_b, Nat.mod_add_mod, Nat.add_assoc]
        have hsum : bp.head b' + (5 * bp.K + k) = 6 * bp.K + (bp.head b' + (k - bp.K)) := by
          omega
        refine ⟨k - bp.K, hcur0.symm ▸ Nat.zero_le _, by omega, ?_⟩
        rw [hsum, Nat.add_mod_left]
      · rw [hm.r_ne b' he] at hlt
        rw [hm.actCur_ne b' he] at hge
        exact ⟨k, hge, hlt, by rw [hm.head_ne b' he]⟩
    obtain ⟨k₀, hge₀, hlt₀, hrk_eq⟩ := hcall
    obtain ⟨ht_lt, hP_le, hm2_eq, hkind, hob_eq, hor_eq⟩ := hv.tail_fwd b' hb' k₀ hge₀ hlt₀
    obtain ⟨hneP, htb_e⟩ := hv.maybeStart_demote_tbPhysBlk_live hb hq_pos hb' hge₀ hlt₀
    dsimp only
    rw [hm.M, hm.K, hm.bFull, hm.rem, hm.tailRing, hm.tailOwnerBkt, hm.tailOwnerRing, hrk_eq,
      htb_e, hm.blkMeta2_ne _ hneP, hm.blkTag_ne _ hneP, hm.blkMeta1_ne _ hneP]
    refine ⟨ht_lt, hP_le, hm2_eq, ?_, hob_eq, hor_eq⟩
    exact hkind.imp id fun ⟨hPl, ht2, hgo⟩ =>
      ⟨hPl, ht2, by rwa [hm.actCur_ne _ (hv.blkMeta1_ne_of_idle hPl.le ht2 hc0)]⟩
  -- Backward tail bijection: shift bucket `b`'s circular offset up by `K`.
  · rw [hm.bFull] at hP
    rw [hm.K] at hoff
    rw [hm.bFull, hm.rem] at hdom
    have hneP : P ≠ P_act := fun h => by
      subst h
      have hmP : bp'.blkMeta1 P_act = b := Function.update_self ..
      rw [hm.blkTag_new, hmP, hm.actCur_self] at hor
      omega
    rw [hm.blkTag_ne P hneP, hm.blkMeta1_ne P hneP] at hor
    have hor₁ : bp.blkTag P = 0 ∨ (bp.blkTag P = 2 ∧ bp.actCur (bp.blkMeta1 P) ≤ off) :=
      hor.imp id fun ⟨h2, hgo⟩ =>
        ⟨h2, by rwa [hm.actCur_ne _ (hv.blkMeta1_ne_of_idle hP h2 hc0)] at hgo⟩
    obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hv.tail_bwd P hP off hoff hdom hor₁
    dsimp only
    rw [hm.M, hm.K, hm.tailRing, hm.tailOwnerBkt, hm.tailOwnerRing, hm.blkMeta2_ne P hneP]
    set t := bp.blkMeta2 P * bp.K + off
    by_cases hbe : bp.tailOwnerBkt t = b
    · have hk'_lt : bp.K + circOffset (6 * bp.K) (bp.head b) (bp.tailOwnerRing t) < 6 * bp.K := by
        rw [hbe] at hlt'
        omega
      have hsum : bp.head b + 5 * bp.K +
          (bp.K + circOffset (6 * bp.K) (bp.head b) (bp.tailOwnerRing t)) =
          6 * bp.K + (bp.head b + circOffset (6 * bp.K) (bp.head b) (bp.tailOwnerRing t)) := by
        omega
      have hco := circOffset_add_shift (hd := bp.head b) (shift := 5 * bp.K) hrko hk'_lt
        (by rw [hsum, Nat.add_mod_left]) rfl
      rw [hbe, hhd_b, hr_b, hm.actCur_self, hco]
      rw [hbe] at hlt'
      exact ⟨hb, hrko, by omega, by omega, hbe ▸ htr⟩
    · rw [hm.head_ne _ hbe, hm.r_ne _ hbe, hm.actCur_ne _ hbe]
      exact ⟨hbo, hrko, hge, hlt', htr⟩

private theorem CoreValid.maybeStart_demote_coreValid (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0) (hq_pos : 0 < bp.q b)
    (hr_le : 2 * bp.r b ≤ 7 * bp.K) :
    (maybeStartDemoteState bp b).CoreValid := by
  have hK := hv.K_pos
  set vp := bp.q b - 1
  set P_act := bp.slabOf b vp
  set bp' := maybeStartDemoteState bp b
  have hm := hv.maybeStart_demote_meta hb hq_pos
  have hf := bp.allocTbFor_unchanged P_act
  have hq_b : bp'.q b = vp := Function.update_self ..
  have hr_b : bp'.r b = bp.r b + bp.K := Function.update_self ..
  have hhd_b : bp'.head b = (bp.head b + 5 * bp.K) % (6 * bp.K) := Function.update_self ..
  have hc_b : bp'.actCode b = 2 * bp.K := Function.update_self ..
  have hms' : bp'.maxSlabs = bp.maxSlabs := hf.maxSlabs
  have hsl' : bp'.slabOf = bp.slabOf := hf.slabOf
  have hP_ne0 : bp.blkTag P_act ≠ 0 := by
    rw [hm.blkTag_old]
    decide
  have hP_ne2 : bp.blkTag P_act ≠ 2 := by
    rw [hm.blkTag_old]
    decide
  obtain ⟨hu_f, hu_b⟩ := hv.retag_preserves_unres bp' (P₀ := P_act) hP_ne0
    (hm.blkTag_new ▸ by decide) hm.bFull hf.unresLen hf.unresStack hm.blkTag_ne hm.blkMeta1_ne
  obtain ⟨ha_f, ha_b⟩ := hv.retag_act_add bp' hb hc0 hm.blk_lt hP_ne2 hm.M hm.bFull
    (Function.update_self ..)
    (fun b' hne => (Function.update_of_ne hne ..).trans (congrFun hf.actBlk b'))
    (by omega) hm.actCode_ne hm.blkTag_new hm.blkTag_ne (Function.update_self ..)
    (fun P _ ht2 => hm.blkMeta1_ne P (fun h => by
      rw [h, hm.blkTag_old] at ht2
      omega))
  obtain ⟨hbt_lt, hbt_top⟩ :=
    hv.blkTag_lt_top_of_retag bp' hm.blk_lt (hm.blkTag_new ▸ by decide) hm.blkTag_ne hm.bFull
  obtain ⟨htf, htb⟩ := hv.maybeStart_demote_tailInv hb hc0 hq_pos hr_le
  obtain ⟨hq_le, _, _, _, _⟩ := hv.bkt_bounds b hb
  -- Assemble `CoreValid` from the shared retagging frames, then verify the narrowed slab bijection.
  refine
    { M_pos := hm.M.symm ▸ hv.M_pos, K_ge := hm.K.symm ▸ hv.K_ge,
      blkTag_lt := hbt_lt, blkTag_top := hbt_top, unres_fwd := hu_f, unres_bwd := hu_b,
      act_fwd := ha_f, act_bwd := ha_b, tbAlloc := hv.maybeStart_demote_tbAlloc hb hq_pos,
      topSwap_act_le := hf.topSwapAct.symm ▸ hv.topSwap_act_le,
      tail_fwd := htf, tail_bwd := htb,
      bkt_bounds := hv.bkt_bounds_of_single_bkt bp'
        ⟨by
            rw [hq_b, hms']
            omega,
          by
            rw [hr_b, hm.K]
            omega,
          by
            rw [hhd_b, hm.K]
            exact Nat.mod_lt _ (by omega),
          by rw [hc_b, hm.K],
          by
            rw [hm.actCur_self, hr_b]
            omega⟩
        hm.actCode_ne hm.M hm.K hf.maxSlabs hm.q_ne hm.r_ne hm.head_ne,
      topSwap_valid := hv.retag_preserves_topSwap bp' (P₀ := P_act) hP_ne0
        hm.blkTag_ne hm.K hm.bFull hf.topSwapAct hf.topSwapSrc hf.topSwapDst hf.topSwapCur,
      slab_fwd := fun b' hb' v hv_lt => ?_,
      slab_bwd := fun P hP ht1 => ?_ }
  · rw [hm.M] at hb'
    have hv_lt' : v < bp.q b' ∧ ¬(b' = b ∧ v = vp) := by
      by_cases he : b' = b
      · subst he
        rw [hq_b] at hv_lt
        omega
      · rw [hm.q_ne b' he] at hv_lt
        exact ⟨hv_lt, fun h => he h.1⟩
    obtain ⟨hP_lt', ht1', hm1', hm2'⟩ := hv.slab_fwd b' hb' v hv_lt'.1
    have hne : bp.slabOf b' v ≠ P_act :=
      fun h => hv_lt'.2 ⟨hm1'.symm.trans (h ▸ hm.blkMeta1_old),
        hm2'.symm.trans (h ▸ hm.blkMeta2_old)⟩
    rw [hsl', hm.bFull, hm.blkTag_ne _ hne, hm.blkMeta1_ne _ hne, hm.blkMeta2_ne _ hne]
    exact ⟨hP_lt', ht1', hm1', hm2'⟩
  · rw [hm.bFull] at hP
    have hne : P ≠ P_act := fun h => by
      subst h
      rw [hm.blkTag_new] at ht1
      exact absurd ht1 (by decide)
    rw [hm.blkTag_ne P hne] at ht1
    obtain ⟨hb_lt', hvp_lt', hsl_eq⟩ := hv.slab_bwd P hP ht1
    rw [hm.M, hsl', hm.blkMeta1_ne P hne, hm.blkMeta2_ne P hne]
    refine ⟨hb_lt', ?_, hsl_eq⟩
    by_cases he : bp.blkMeta1 P = b
    · rw [he, hq_b]
      rw [he] at hvp_lt'
      have hvne : bp.blkMeta2 P ≠ vp := fun h => hne (hsl_eq.symm.trans (by rw [he, h]))
      omega
    · rw [hm.q_ne _ he]
      exact hvp_lt'

private theorem CoreValid.maybeStart_demote_spec (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0) (hq_pos : 0 < bp.q b)
    (hr_le : 2 * bp.r b ≤ 7 * bp.K) :
    PureStepPreserves bp (maybeStartDemoteState bp b) := by
  set vp := bp.q b - 1
  set P_act := bp.slabOf b vp
  set bp' := maybeStartDemoteState bp b
  have hm := hv.maybeStart_demote_meta hb hq_pos
  have hf := bp.allocTbFor_unchanged P_act
  have hcur0 : bp.actCur b = 0 := by rw [actCur_of_val hc0, ite_eq_left rfl]
  have hq_b : bp'.q b = vp := Function.update_self ..
  have hr_b : bp'.r b = bp.r b + bp.K := Function.update_self ..
  have hhd_b : bp'.head b = (bp.head b + 5 * bp.K) % (6 * bp.K) := Function.update_self ..
  have hab_b : bp'.actBlk b = P_act := Function.update_self ..
  have hsl' : bp'.slabOf = bp.slabOf := hf.slabOf
  have hpot_old : ∀ bi ki, bi < bp.M → bp.actCur bi ≤ ki → ki < bp.r bi →
      bp'.physOfTail (bp.tailRing bi ((bp.head bi + ki) % (6 * bp.K))) =
        bp.physOfTail (bp.tailRing bi ((bp.head bi + ki) % (6 * bp.K))) :=
    fun bi ki hbi hge hlt => by
      unfold physOfTail
      rw [hm.K, hm.effBlk, (hv.maybeStart_demote_tbPhysBlk_live hb hq_pos hbi hge hlt).2]
  have hq_eq : vp * bp.K + bp.K = bp.q b * bp.K := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hq_pos]
  refine
    { coreValid := hv.maybeStart_demote_coreValid hb hc0 hq_pos hr_le
      nSide := hf.nSide
      bktCount := fun b' => ?_
      toPhys := fun b' hb' loc' hloc' => ?_ }
  · unfold bktCount
    rw [hm.K]
    by_cases he : b' = b
    · subst he
      rw [hq_b, hr_b]
      omega
    · rw [hm.q_ne b' he, hm.r_ne b' he]
  · unfold toPhys
    dsimp only
    rw [hm.K, hsl', hm.tailRing]
    by_cases he : b' = b
    -- Bucket `b`: top pure slab `vp` becomes the active prefix `[0, K)` and tail shifts by `K`.
    · obtain rfl := he
      rw [hq_b, hhd_b, hab_b, hm.actCur_self, hcur0]
      by_cases h1 : loc' < vp * bp.K
      · rw [ite_eq_left h1, ite_eq_left (by omega : loc' < bp.q b' * bp.K), hm.effBlk]
      · by_cases h2 : loc' < bp.q b' * bp.K
        · have hlt_vp1 : loc' < (vp + 1) * bp.K := by
            rw [Nat.add_one_mul]
            omega
          have hdv : loc' / bp.K = vp := Nat.div_eq_of_lt_le (Nat.le_of_not_lt h1) hlt_vp1
          have hmd : loc' % bp.K = loc' - vp * bp.K := by rw [Nat.mod_eq_sub_div_mul, hdv]
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by omega : loc' - vp * bp.K < bp.K),
            hdv, hmd, hm.effBlk]
        · have hsum : bp.head b' + (5 * bp.K + (loc' - vp * bp.K)) =
              6 * bp.K + (bp.head b' + (loc' - bp.q b' * bp.K)) := by
            omega
          rw [ite_eq_right h1, ite_eq_right h2,
            ite_eq_right (by omega : ¬(loc' - vp * bp.K < bp.K)), ite_eq_right (Nat.not_lt_zero _),
            Nat.mod_add_mod, Nat.add_assoc, hsum, Nat.add_mod_left]
          have hlt_r : loc' - bp.q b' * bp.K < bp.r b' := by
            unfold bktCount at hloc'
            omega
          exact hpot_old b' _ hb' (hcur0.symm ▸ Nat.zero_le _) hlt_r
    -- Every other bucket keeps all layout fields and live tail-block IDs unchanged.
    · have hab_ne : bp'.actBlk b' = bp.actBlk b' :=
        (Function.update_of_ne he ..).trans (congrFun hf.actBlk b')
      rw [hm.q_ne b' he, hm.head_ne b' he, hm.actCur_ne b' he, hab_ne]
      split_ifs with h1 h2
      · exact congrArg (· * bp.K + loc' % bp.K) (hm.effBlk _ _)
      · exact congrArg (· * bp.K + _) (hm.effBlk _ _)
      · have hlt_r : loc' - bp.q b' * bp.K < bp.r b' := by
          unfold bktCount at hloc'
          omega
        exact hpot_old b' _ hb' (Nat.le_of_not_lt h2) hlt_r

end MaybeStartDemote

section MaybeStartMain

variable {bp : BlockPoolState}

/-- `maybeStartBktJob` preserves `CoreValid`, `nSide`, `bktCount`, and every live `toPhys`
coordinate (`0` physical swaps). -/
theorem CoreValid.maybeStartBktJob_spec (hv : bp.CoreValid) {b : ℕ} (hb : b < bp.M) :
    PureStepPreserves bp (bp.maybeStartBktJob b) := by
  unfold maybeStartBktJob
  by_cases hc : bp.actCode b ≠ 0
  · rw [ite_eq_left hc]
    exact .refl hv
  · rw [ite_eq_right hc]
    push Not at hc
    by_cases hp : 5 * bp.K ≤ bp.r b ∧ bp.q b < bp.maxSlabs ∧ 5 ≤ bp.unresLen
    · rw [ite_eq_left hp]
      obtain ⟨_, _, h5⟩ := hp
      exact hv.maybeStart_promote_spec hb hc h5
    · rw [ite_eq_right hp]
      by_cases hd : 0 < bp.q b ∧ 2 * bp.r b ≤ 7 * bp.K
      · rw [ite_eq_left hd]
        obtain ⟨hq_pos, hr_le⟩ := hd
        exact hv.maybeStart_demote_spec hb hc hq_pos hr_le
      · rw [ite_eq_right hd]
        exact .refl hv

end MaybeStartMain

end BlockPoolState

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
