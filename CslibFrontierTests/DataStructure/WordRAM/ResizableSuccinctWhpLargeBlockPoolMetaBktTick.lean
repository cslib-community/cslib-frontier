/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Append
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.BktTick
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Queries
public import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaPopBack
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Tactic.Realize

/-!
# Tests for `LargeBlockPoolMetaProg.BktTick`

Exercises `bktTickOneMetaProg` over `popTestLayout` (`bktStride = 16`, `w = 14`), verifying framed
client execution (`initMetaProg` → `rawPostAppendMetaProg` → `bktTickOneMetaProg`),
`BktMetaOtherFrame` preservation of caller-owned bucket slots (`26 ↦ 13`),
`memoryCost_bktTickOneMetaProg`, `RealizesBounded .exact` composition (`bktTickThenCountProg`),
and a concrete demotion start-boundary fixture (`demoteStartLayout`, `w = 12`) satisfying
`BktTickOneMetaPre` where `bktTickOneMetaProg` starts and advances the demotion job.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaBktTick

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaPopBack

private theorem tick_append_idle_facts :
    let bp₂ := (BlockPoolState.empty 2 64 2).rawPostAppend 1
    bp₂.actCode 1 = 0 ∧ bp₂.r 1 = 1 ∧ bp₂.q 1 = 0 ∧ bp₂.bktTickOne 1 = (bp₂, none) := by
  have hc0 : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).actCode 1 = 0 := by
    unfold BlockPoolState.rawPostAppend BlockPoolState.rem BlockPoolState.bindTailSlot
      BlockPoolState.empty
    dsimp only
    decide
  have hr1 : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).r 1 = 1 := by
    unfold BlockPoolState.rawPostAppend BlockPoolState.rem BlockPoolState.bindTailSlot
      BlockPoolState.empty
    dsimp only
    decide
  have hq0 : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).q 1 = 0 := by
    unfold BlockPoolState.rawPostAppend BlockPoolState.rem BlockPoolState.bindTailSlot
      BlockPoolState.empty
    dsimp only
    decide
  refine ⟨hc0, hr1, hq0, ?_⟩
  have hK64 : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).K = 64 := by
    unfold BlockPoolState.rawPostAppend BlockPoolState.rem BlockPoolState.bindTailSlot
      BlockPoolState.empty
    rfl
  have hm : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).maybeStartBktJob 1 =
      (BlockPoolState.empty 2 64 2).rawPostAppend 1 := by
    unfold BlockPoolState.maybeStartBktJob
    rw [ite_eq_right (not_not.mpr hc0), hr1, hq0, hK64, ite_eq_right (by omega),
      ite_eq_right (by omega)]
  unfold BlockPoolState.bktTickOne
  rw [hm]
  unfold BlockPoolState.actStepOne
  rw [ite_eq_left hc0]

/-- Seed caller sentinel `26 ↦ 13` in bucket `1`, run `initMetaProg` → `rawPostAppendMetaProg` →
`bktTickOneMetaProg`, and verify result `(0, (0, 0))`, `BlockPoolRep`, `BktMetaOtherFrame`,
post-step queries (`nSide = 1`, `bktCount 1 = 1`), and `1 ≤ memoryCost`. -/
theorem init_append_bktTickOne_idle_framed_client :
    let s₁ := (Memory.spec 14).clientState popTestInitState (initMetaProg popTestLayout)
    let s₂ := (Memory.spec 14).clientState s₁ (rawPostAppendMetaProg (popTestLayout, 1))
    let s₃ := (Memory.spec 14).clientState s₂ (bktTickOneMetaProg (popTestLayout, 1))
    let bp₂ := (BlockPoolState.empty 2 64 2).rawPostAppend 1
    let res₃ := (Memory.spec 14).clientResult s₂ (bktTickOneMetaProg (popTestLayout, 1))
    1 ≤ memoryCost (bktTickOneMetaProg (popTestLayout, 1)) s₂ ∧
    res₃ = (0, (0, 0)) ∧
    s₃.frontier = 3500 ∧ BlockPoolRep popTestLayout (bp₂.bktTickOne 1).1 s₃.mem ∧
    popTestLayout.BktMetaOtherFrame popTestInitState.mem s₃.mem ∧
    popTestLayout.rdBktMeta s₃.mem 26 = 13 ∧
    (Memory.spec 14).clientResult s₃ (readNSideProg popTestLayout) = 1 ∧
    (Memory.spec 14).clientResult s₃ (readBktCountProg (popTestLayout, 1)) = 1 := by
  obtain ⟨hw1, f1, hrep1, hbo1, hsent⟩ := pop_init_step
  have hbal0 := BlockPoolState.empty_balanced (M := 2) (K := 64) (maxSlabs := 2)
    (by decide) (by decide)
  have hfr1 := f1.symm ▸ popTestLayout_inFrontier (fr := 3500) (by decide)
  obtain ⟨hw2, f2, hrep2, hbo2⟩ := (framedTriple_iff_realization.mp
    (rawPostAppendMetaProg_framedTriple hw1 popTestLayout_valid hfr1 hrep1 hbal0
      (b := 1) (by decide) (by decide) (by decide) (by decide))).2.2.2
  have hstep := hbal0.rawPostAppend_spec (b := 1) (by decide) (by decide)
  have hfr2 := f2.symm ▸ hfr1
  obtain ⟨_, _, _, hbt_eq⟩ := tick_append_idle_facts
  have hft3 := bktTickOneMetaProg_framedTriple popTestLayout_valid hw2 hfr2 hrep2
    hstep.1 (b := 1) (by decide)
  obtain ⟨hr3, ft3, _, hrep3, hbo3⟩ := (framedTriple_iff_realization.mp hft3).2.2.2
  have hfr3 := ft3.symm ▸ hfr2
  have hns := (framedTriple_iff_realization.mp (readNSideProg_framedTriple (w := 14)
    ((ft3.trans (f2.trans f1)) ▸ (by decide : popTestLayout.hdrBase < 3500)))).2.2.2.1
  have hrc := (framedTriple_iff_realization.mp (readBktCountProg_framedTriple
    popTestLayout_valid hfr3 hrep3 (b := 1) (by decide))).2.2.2.1
  have hbo13 := hbo2.trans hbo3
  have hns2 : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).nSide = 1 := by
    simpa [BlockPoolState.empty] using hstep.2.2.2.2.1
  have hcnt2 : ((BlockPoolState.empty 2 64 2).rawPostAppend 1).bktCount 1 = 1 := by
    simpa [BlockPoolState.bktCount, BlockPoolState.empty] using hstep.2.2.2.2.2.1
  dsimp only
  rw [clientState_width 14 (bktTickOneMetaProg (popTestLayout, 1)),
    clientState_width 14 (rawPostAppendMetaProg (popTestLayout, 1)),
    clientResult_width 14 (bktTickOneMetaProg (popTestLayout, 1))]
  refine ⟨memoryCost_bktTickOneMetaProg _ _,
    (hr3.trans (congrArg (fun p => encOptSwap p.2) hbt_eq)).trans rfl,
    ft3.trans (f2.trans f1), hrep3, hbo1.trans hbo13,
    (hbo13 1 (by decide) 10 (by decide) (by decide)).trans hsent,
    (clientResult_width 14 _ _).trans
      (hns.trans (hrep3.hdr_nSide.trans ((congrArg (fun p => p.1.nSide) hbt_eq).trans hns2))),
    (clientResult_width 14 _ _).trans
      (hrc.trans ((congrArg (fun p => p.1.bktCount 1) hbt_eq).trans hcnt2))⟩

/-- Composed client performing `bktTickOneMetaProg` then `readBktCountProg` on bucket `b`. -/
@[expose] def bktTickThenCountProg : BlockPoolLayout × ℕ → Memory.Prog ((ℕ × (ℕ × ℕ)) × ℕ)
  | (L, b) => do
    let r ← bktTickOneMetaProg (L, b)
    let c ← readBktCountProg (L, b)
    pure (r, c)

/-- End-to-end `RealizesBounded .exact` (`work = 0`) composition for `bktTickThenCountProg`. -/
theorem realizesBounded_bktTickThenCount :
    RealizesBounded .exact bktTickThenCountProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × ℕ))
      BktTickOneMetaPre (fun _ _ => 0) := by
  have hb := realizesBounded_bktTickOneMeta
  have hc := realizesBounded_readBktCount
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, t, hval, hfr, hrep, hsi, hb_lt⟩ := h
    obtain ⟨_, ft, _, hrep', _⟩ := (framedTriple_iff_realization.mp
      (bktTickOneMetaProg_framedTriple hval hmem hfr hrep hsi hb_lt)).2.2.2
    have hbt := hsi.bktTickOne_spec.{0} (hrep.M_eq ▸ hb_lt)
    rcases hst : bp.bktTickOne b with ⟨bp', osw⟩
    rw [hst] at hbt hrep'
    dsimp only at hbt hrep'
    first
    | exact ⟨bp, t, hval, hfr, hrep, hsi, hb_lt⟩
    | exact ⟨bp', hval, ft.symm ▸ hfr, hrep', hbt.1.core, hb_lt⟩

private theorem ico_disj_list :
    ∀ {rs : List (ℕ × ℕ)},
      rs.Pairwise (fun x y => x.2 ≤ y.1) →
      List.Pairwise Disjoint (rs.map fun x => Set.Ico x.1 x.2)
  | [], _ => List.Pairwise.nil
  | _ :: _, .cons h₀ hrest =>
    List.Pairwise.cons
      (fun _ hm => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
        exact Set.disjoint_left.mpr fun _ hx₁ hx₂ => by
          have := h₀ y hy
          simp only [Set.mem_Ico] at hx₁ hx₂
          omega)
      (ico_disj_list hrest)

/-- Concrete `w = 12`, `bktStride = 16` layout exercising a demotion start boundary. -/
@[expose] def demoteStartLayout : BlockPoolLayout :=
  { M := 2, K := 64, bktStride := 16, maxSlabs := 5, maxBlks := 6, ptrBits := 12, w := 12
    hdrBase := 0, bktMetaBase := 8, slabOfBase := 42, tailRingBase := 54, blkBase := 856,
    tailOwnerBase := 882 }

private theorem demoteStartLayout_valid : demoteStartLayout.Valid 12 := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_, ?_⟩
  · dsimp only [demoteStartLayout, BlockPoolLayout.hdrReg, BlockPoolLayout.bktMetaReg,
      BlockPoolLayout.slabOfReg, BlockPoolLayout.tailRingReg, BlockPoolLayout.blkReg,
      BlockPoolLayout.tailOwnerReg, BlockPoolLayout.reg, BlockPoolLayout.endOf,
      BlockPoolLayout.tailRingCap, packedWords]
    exact ico_disj_list
      (rs := [(0, 8), (8, 42), (42, 54), (54, 856), (856, 882), (882, 2932)]) (by decide)
  · dsimp only [demoteStartLayout, BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap, packedWords]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem demoteStartLayout_inFrontier {fr : ℕ} (hfr : 2932 ≤ fr) :
    demoteStartLayout.inFrontier fr := by
  intro a ha
  simp only [BlockPoolLayout.footprint, Set.mem_union] at ha
  have hlt : ∀ {lo hi}, a ∈ Set.Ico lo hi → hi ≤ 2932 → a < fr := fun h hh =>
    (Set.mem_Ico.mp h).2.trans_le (hh.trans hfr)
  rcases ha with ((((ha | ha) | ha) | ha) | ha) | ha
  · exact hlt ha (by decide)
  · exact hlt ha (by decide)
  · exact hlt ha (by decide)
  · exact hlt ha (by decide)
  · exact hlt ha (by decide)
  · exact hlt ha (by decide)

/-- Abstract `BlockPoolState` at a demotion start boundary on bucket `1` (`q 1 = 1`, `r 1 = 224`,
`actCode 1 = 0`, `unresLen = 3`). -/
def demoteStartBP : BlockPoolState where
  M := 2
  K := 64
  maxSlabs := 5
  nSide := 288
  q := fun b => if b = 1 then 1 else 0
  r := fun b => if b = 1 then 224 else 0
  head := fun _ => 0
  actCode := fun _ => 0
  actBlk := fun _ => 0
  slabOf := fun _ _ => 0
  tailRing := fun b rk => if b = 1 then rk else 0
  blkTag := fun P => if P = 0 then 1 else 0
  blkMeta1 := fun P => if P = 0 then 1 else if P ≤ 3 then P - 1 else 0
  blkMeta2 := fun P => if P = 0 then 0 else if P ≤ 4 then P - 1 else 0
  unresLen := 3
  unresStack := fun i => i + 1
  tbHighWater := 4
  freeTbTop := 0
  freeTbStack := fun _ => 0
  tbPhysBlk := fun tb => tb + 1
  tailOwnerBkt := fun _ => 1
  tailOwnerRing := fun t => t
  topSwapAct := 0
  topSwapSrc := 0
  topSwapDst := 0
  topSwapCur := 0

private theorem demoteStartBP_tbAlloc : demoteStartBP.TbAllocInv where
  tb_fwd := fun P hP ht => by
    have hbf : demoteStartBP.bFull = 4 := by decide
    rw [hbf] at hP
    rcases (by omega : P = 0 ∨ P = 1 ∨ P = 2 ∨ P = 3 ∨ P = 4) with rfl | rfl | rfl | rfl | rfl
    · simp [demoteStartBP] at ht
    all_goals decide
  freeTb_valid := fun _ hi => absurd hi (Nat.not_lt_zero _)
  freeTb_inj := fun _ hi => absurd hi (Nat.not_lt_zero _)
  tbHighWater_supply := by decide
  tbHighWater_le_max := by decide

private theorem demoteStartBP_tailInv : demoteStartBP.TailFwdInv ∧ demoteStartBP.TailBwdInv := by
  have hbf : demoteStartBP.bFull = 4 := by decide
  have hrem : demoteStartBP.rem = 32 := by decide
  refine ⟨fun b hb k hk0 hk => ?_, fun P hP off hoff hremP htag => ?_⟩
  · have hklt : k < 224 := by
      dsimp only [demoteStartBP] at hb hk
      split_ifs at hk
      all_goals omega
    have hb1 : b = 1 := by
      dsimp only [demoteStartBP] at hb hk
      split_ifs at hk
      all_goals omega
    subst hb1
    have htr : demoteStartBP.tailRing 1 ((demoteStartBP.head 1 + k) % (6 * demoteStartBP.K)) =
        k := by
      dsimp only [demoteStartBP]
      rw [ite_eq_left (rfl : (1 : ℕ) = 1)]
      omega
    have hbm2 : demoteStartBP.blkMeta2 (k / 64 + 1) = k / 64 := by
      dsimp only [demoteStartBP]
      rw [ite_eq_right (by omega : ¬(k / 64 + 1 = 0)),
        ite_eq_left (by omega : k / 64 + 1 ≤ 4)]
      omega
    have hbt0 : demoteStartBP.blkTag (k / 64 + 1) = 0 := by
      dsimp only [demoteStartBP]
      rw [ite_eq_right (by omega : ¬(k / 64 + 1 = 0))]
    have htp : demoteStartBP.tbPhysBlk (k / 64) = k / 64 + 1 := rfl
    have hK64 : demoteStartBP.K = 64 := rfl
    dsimp only
    rw [htr, hK64, htp]
    have hk_bound : k < 8 * demoteStartBP.M * 64 := by
      dsimp only [demoteStartBP]
      omega
    have htr_eq : demoteStartBP.tailOwnerRing k = (demoteStartBP.head 1 + k) % (6 * 64) := by
      dsimp only [demoteStartBP]
      omega
    have hP_le : k / 64 + 1 ≤ demoteStartBP.bFull := by
      rw [hbf]
      omega
    refine ⟨hk_bound, hP_le, hbm2, Or.inl ⟨hbt0, ?_⟩, rfl, htr_eq⟩
    rw [hbf, hrem]
    by_cases hk192 : k < 192
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rw [hbf] at hP hremP
    rw [hrem] at hremP
    rcases (by omega : P = 0 ∨ P = 1 ∨ P = 2 ∨ P = 3 ∨ P = 4) with rfl | rfl | rfl | rfl | rfl
    · simp [demoteStartBP] at htag
    all_goals
      dsimp only [demoteStartBP, BlockPoolState.actCur, circOffset] at hoff hremP htag ⊢
      split_ifs at hremP htag ⊢
      all_goals omega

private theorem demoteStartBP_coreValid : demoteStartBP.CoreValid where
  M_pos := by decide
  K_ge := by decide
  bkt_bounds := fun b hb => by
    dsimp only [demoteStartBP, BlockPoolState.actCur] at hb ⊢
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    all_goals decide
  blkTag_lt := fun P _ => by
    dsimp only [demoteStartBP]
    split_ifs
    all_goals omega
  blkTag_top := by decide
  unres_fwd := fun i hi => by
    dsimp only [demoteStartBP] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    all_goals decide
  unres_bwd := fun P hP ht => by
    have hbf : demoteStartBP.bFull = 4 := by decide
    rw [hbf] at hP
    rcases (by omega : P = 0 ∨ P = 1 ∨ P = 2 ∨ P = 3) with rfl | rfl | rfl | rfl
    · simp [demoteStartBP] at ht
    all_goals decide
  slab_fwd := fun b hb vp hvp => by
    dsimp only [demoteStartBP] at hb hvp
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · simp at hvp
    · have hv0 : vp = 0 := by simpa using hvp
      subst hv0
      decide
  slab_bwd := fun P hP ht => by
    have hbf : demoteStartBP.bFull = 4 := by decide
    rw [hbf] at hP
    rcases (by omega : P = 0 ∨ P = 1 ∨ P = 2 ∨ P = 3) with rfl | rfl | rfl | rfl
    · decide
    all_goals simp [demoteStartBP] at ht
  act_fwd := fun _ _ h => absurd rfl h
  act_bwd := fun P _ ht => by
    dsimp only [demoteStartBP] at ht
    split_ifs at ht
    omega
  tbAlloc := demoteStartBP_tbAlloc
  topSwap_act_le := by decide
  topSwap_valid := fun h => by simp [demoteStartBP] at h
  tail_fwd := demoteStartBP_tailInv.1
  tail_bwd := demoteStartBP_tailInv.2

private theorem demoteStartBP_stepInv : demoteStartBP.StepInv 1 16 where
  core := demoteStartBP_coreValid
  bktCount_le := fun b hb => by
    dsimp only [BlockPoolState.bktCount, demoteStartBP] at hb ⊢
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    all_goals decide
  t_le := le_rfl
  hyst_tick := fun _ => by
    unfold BlockPoolState.BktHyst
    have hac : demoteStartBP.actCode 1 = 0 := rfl
    rw [ite_eq_left hac]
    dsimp only [demoteStartBP]
    exact ⟨Or.inl (by decide), fun _ => Or.inr ⟨rfl, by decide, by decide⟩⟩
  hyst_other := fun b hb hne => by
    have hb0 : b = 0 := by
      dsimp only [demoteStartBP] at hb
      omega
    subst hb0
    unfold BlockPoolState.BktHyst
    have hac : demoteStartBP.actCode 0 = 0 := rfl
    rw [ite_eq_left hac]
    dsimp only [demoteStartBP]
    exact ⟨Or.inl (by decide), fun h => absurd h (by decide)⟩
  low_blk := fun P hP ht => by
    have hbf : demoteStartBP.bFull = 4 := by decide
    rw [hbf] at hP ⊢
    dsimp only [demoteStartBP] at ht
    split_ifs at ht
    all_goals omega
  low_swap := fun h => by simp [demoteStartBP] at h

private def demoteStartBktMetaMem : ℕ → ℕ
  | 16 => 1
  | 17 => 224
  | 21 => 13
  | _ => 0

private def demoteStartTailRingMem (off : ℕ) : ℕ :=
  if 384 ≤ off ∧ off < 608 then off - 384
  else match off with
  | 769 => 1
  | 771 => 2
  | 773 => 3
  | 775 => 4
  | _ => 0

private def demoteStartBlkMem : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 3 => 1
  | 7 => 2
  | 9 => 1
  | 10 => 1
  | 11 => 3
  | 13 => 2
  | 14 => 2
  | 18 => 3
  | _ => 0

private def demoteStartMem (a : ℕ) : ℕ :=
  if a < 8 then
    match a with
    | 0 => 288
    | 1 => 3
    | 2 => 4
    | _ => 0
  else if a < 42 then demoteStartBktMetaMem (a - 8)
  else if a < 54 then 0
  else if a < 856 then demoteStartTailRingMem (a - 54)
  else if a < 882 then demoteStartBlkMem (a - 856)
  else if a < 1330 then if (a - 882) % 2 = 0 then 1 else (a - 882) / 2
  else 0

/-- Concrete WordRAM machine state encoding `demoteStartBP` plus caller sentinel `21 ↦ 13`
under `demoteStartLayout`. -/
def demoteStartState : Memory.State :=
  { mem := demoteStartMem, frontier := 3000 }

private theorem demoteStartMem_lt (a : ℕ) : demoteStartMem a < 2 ^ 12 := by
  dsimp only [demoteStartMem, demoteStartBktMetaMem, demoteStartTailRingMem, demoteStartBlkMem]
  split_ifs
  all_goals first | omega | (
    split
    all_goals omega)

private theorem demoteStartState_wf : Memory.WellFormed 12 demoteStartState :=
  ⟨by decide, fun a => demoteStartMem_lt a⟩

private theorem readPacked_eq_self {base : ℕ} {m : ℕ → ℕ} {idx : ℕ}
    (hm : m (base + idx) < 2 ^ 12) :
    readPacked base 12 12 m idx = m (base + idx) := by
  unfold readPacked wordOffset bitOffset readBitSlice
  rw [Nat.mul_div_left _ (by decide), Nat.mul_mod_left]
  simp only [Nat.sub_self, min_self, Nat.sub_zero, pow_zero, Nat.shiftRight_zero,
    Nat.and_zero, Nat.zero_shiftLeft, Nat.xor_zero, Nat.and_two_pow_sub_one_eq_mod,
    Nat.div_add_mod']
  exact Nat.mod_eq_of_lt hm

private theorem demoteStart_liveTail_lt {t : ℕ} (ht : demoteStartBP.LiveTail t) : t < 224 := by
  obtain ⟨b, hb, k, _, hk, htr⟩ := ht
  dsimp only [demoteStartBP] at hb hk htr
  have hb1 : b = 1 := by
    split_ifs at hk
    all_goals omega
  subst hb1
  have hklt : k < 224 := by simpa using hk
  have hmod : (0 + k) % (6 * 64) = k := by omega
  rw [hmod, ite_eq_left rfl] at htr
  omega

private theorem demoteStart_bkt_tailRing (b : ℕ) (hb : b < demoteStartLayout.M) (k : ℕ)
    (hk0 : demoteStartBP.actCur b ≤ k) (hk : k < demoteStartBP.r b) :
    demoteStartLayout.rdTailRing demoteStartState.mem b
      ((demoteStartBP.head b + k) % (6 * demoteStartLayout.K)) =
    demoteStartBP.tailRing b ((demoteStartBP.head b + k) % (6 * demoteStartLayout.K)) := by
  dsimp only [demoteStartBP] at hb hk0 hk
  have hb1 : b = 1 := by
    split_ifs at hk
    all_goals omega
  subst hb1
  have hklt : k < 224 := by simpa using hk
  dsimp only [BlockPoolLayout.rdTailRing, demoteStartState, demoteStartLayout, demoteStartBP]
  rw [readPacked_eq_self (demoteStartMem_lt _)]
  have hmod : (0 + k) % (6 * 64) = k := by omega
  rw [hmod, ite_eq_left rfl]
  dsimp only [demoteStartMem, demoteStartTailRingMem]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), ite_eq_left (by omega)]
  omega

private theorem demoteStart_bkt_slots :
    (∀ b < demoteStartLayout.M,
      demoteStartLayout.rdBktMeta demoteStartState.mem (demoteStartLayout.bktStride * b + 0) =
      demoteStartBP.q b) ∧
    (∀ b < demoteStartLayout.M,
      demoteStartLayout.rdBktMeta demoteStartState.mem (demoteStartLayout.bktStride * b + 1) =
      demoteStartBP.r b) ∧
    (∀ b < demoteStartLayout.M,
      demoteStartLayout.rdBktMeta demoteStartState.mem (demoteStartLayout.bktStride * b + 2) =
      demoteStartBP.head b) ∧
    (∀ b < demoteStartLayout.M,
      demoteStartLayout.rdBktMeta demoteStartState.mem (demoteStartLayout.bktStride * b + 3) =
      demoteStartBP.actCode b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro b hb
    dsimp only [BlockPoolLayout.rdBktMeta, demoteStartState, demoteStartLayout, demoteStartBP]
      at hb ⊢
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    all_goals decide

private theorem demoteStart_blk_rep :
    (∀ P ≤ demoteStartBP.bFull,
      demoteStartLayout.rdBlkTag demoteStartState.mem P = demoteStartBP.blkTag P) ∧
    (∀ P < demoteStartBP.bFull,
      demoteStartLayout.rdBlkMeta1 demoteStartState.mem P = demoteStartBP.blkMeta1 P) ∧
    (∀ P ≤ demoteStartBP.bFull,
      demoteStartLayout.rdBlkMeta2 demoteStartState.mem P = demoteStartBP.blkMeta2 P) := by
  have hbf : demoteStartBP.bFull = 4 := by decide
  refine ⟨fun P hP => ?_, fun P hP => ?_, fun P hP => ?_⟩
  · rw [hbf] at hP
    dsimp only [BlockPoolLayout.rdBlkTag, demoteStartState, demoteStartLayout, demoteStartBP]
    rcases (by omega : P = 0 ∨ P = 1 ∨ P = 2 ∨ P = 3 ∨ P = 4) with rfl | rfl | rfl | rfl | rfl
    all_goals decide
  · rw [hbf] at hP
    dsimp only [BlockPoolLayout.rdBlkMeta1, demoteStartState, demoteStartLayout, demoteStartBP]
    rcases (by omega : P = 0 ∨ P = 1 ∨ P = 2 ∨ P = 3) with rfl | rfl | rfl | rfl
    all_goals decide
  · rw [hbf] at hP
    dsimp only [BlockPoolLayout.rdBlkMeta2, demoteStartState, demoteStartLayout, demoteStartBP]
    rcases (by omega : P = 0 ∨ P = 1 ∨ P = 2 ∨ P = 3 ∨ P = 4) with rfl | rfl | rfl | rfl | rfl
    all_goals decide

private theorem demoteStart_tailOwner {t : ℕ} (ht : demoteStartBP.LiveTail t) :
    demoteStartLayout.rdTailOwnerBkt demoteStartState.mem t = demoteStartBP.tailOwnerBkt t ∧
    demoteStartLayout.rdTailOwnerRing demoteStartState.mem t = demoteStartBP.tailOwnerRing t := by
  have htlt := demoteStart_liveTail_lt ht
  dsimp only [BlockPoolLayout.rdTailOwnerBkt, BlockPoolLayout.rdTailOwnerRing,
    demoteStartState, demoteStartLayout, demoteStartBP]
  rw [readPacked_eq_self (demoteStartMem_lt _), readPacked_eq_self (demoteStartMem_lt _)]
  dsimp only [demoteStartMem]
  refine ⟨?_, ?_⟩
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega)]
    omega

private theorem demoteStartState_rep :
    BlockPoolRep demoteStartLayout demoteStartBP demoteStartState.mem where
  M_eq := rfl
  K_eq := rfl
  maxSlabs_eq := rfl
  nSide_lt := by decide
  nSide_fits := by decide
  hdr_nSide := by decide
  hdr_unresLen := by decide
  hdr_tbHighWater := by decide
  hdr_freeTbTop := by decide
  hdr_topSwapAct := by decide
  hdr_topSwapSrc := by decide
  hdr_topSwapDst := by decide
  hdr_topSwapCur := by decide
  bkt_q := demoteStart_bkt_slots.1
  bkt_r := demoteStart_bkt_slots.2.1
  bkt_head := demoteStart_bkt_slots.2.2.1
  bkt_actCode := demoteStart_bkt_slots.2.2.2
  bkt_actBlk := fun _ _ h => absurd rfl h
  bkt_slabOf := fun b hb vp hvp => by
    dsimp only [demoteStartBP] at hb hvp
    have hb1 : b = 1 := by
      split_ifs at hvp
      all_goals omega
    subst hb1
    have hv0 : vp = 0 := by
      rw [ite_eq_left rfl] at hvp
      omega
    subst hv0
    dsimp only [BlockPoolLayout.rdSlabOf, demoteStartState, demoteStartLayout, demoteStartBP]
    decide
  bkt_tailRing := demoteStart_bkt_tailRing
  blkTag := demoteStart_blk_rep.1
  blkMeta1 := demoteStart_blk_rep.2.1
  blkMeta2 := demoteStart_blk_rep.2.2
  unresStack := fun i hi => by
    dsimp only [demoteStartBP] at hi
    dsimp only [BlockPoolLayout.rdUnresStack, demoteStartState, demoteStartLayout, demoteStartBP]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    all_goals decide
  freeTbStack := fun _ hi => absurd hi (Nat.not_lt_zero _)
  tbPhysBlk := fun P hP ht => by
    have hbf : demoteStartBP.bFull = 4 := by decide
    rw [hbf] at hP
    dsimp only [BlockPoolLayout.rdTbPhysBlk, demoteStartState, demoteStartLayout, demoteStartBP]
      at ht ⊢
    rcases (by omega : P = 0 ∨ P = 1 ∨ P = 2 ∨ P = 3 ∨ P = 4) with rfl | rfl | rfl | rfl | rfl
    · simp at ht
    all_goals decide
  tailOwnerBkt := fun t ht => (demoteStart_tailOwner ht).1
  tailOwnerRing := fun t ht => (demoteStart_tailOwner ht).2

private theorem demoteStart_bktTickOne_spec :
    (demoteStartBP.bktTickOne 1).2 = none ∧
    (demoteStartBP.bktTickOne 1).1.actCode 1 = 127 ∧
    (demoteStartBP.bktTickOne 1).1.q 1 = 0 ∧
    (demoteStartBP.bktTickOne 1).1.r 1 = 288 ∧
    (demoteStartBP.bktTickOne 1).1.head 1 = 320 ∧
    (demoteStartBP.bktTickOne 1).1.actBlk 1 = 0 ∧
    (demoteStartBP.bktTickOne 1).1.bktCount 1 = 288 := by
  have hms : demoteStartBP.maybeStartBktJob 1 = demoteStartBP.maybeStartDemoteState 1 := by
    unfold BlockPoolState.maybeStartBktJob
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  have hac : (demoteStartBP.maybeStartDemoteState 1).actCode 1 = 128 := by decide
  have hK : (demoteStartBP.maybeStartDemoteState 1).K = 64 := rfl
  unfold BlockPoolState.bktTickOne
  rw [hms]
  unfold BlockPoolState.actStepOne
  rw [hac, hK]
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [demoteStartBP, BlockPoolState.maybeStartDemoteState, BlockPoolState.demoteStepBase,
      BlockPoolState.bindTailSlot, BlockPoolState.allocTbFor, BlockPoolState.bktCount,
      Function.update]
    decide

/-- Exercise `bktTickOneMetaProg` and `bktTickThenCountProg` at a concrete demotion start boundary
(`demoteStartLayout`, `w = 12`) satisfying `BktTickOneMetaPre`, verifying job start and first
step advance via resulting bucket metadata (`actCode`: `0 → 128 → 127`, `q`: `1 → 0`,
`r`: `224 → 288`, `head`: `0 → 320`, `actBlk`: `0`, `bktCount`: `288`), `BlockPoolRep`,
`BktMetaOtherFrame` caller-sentinel preservation (`21 ↦ 13`), and `1 ≤ memoryCost`. -/
theorem tick_demote_start_facts :
    let s₁ := (Memory.spec 12).clientState demoteStartState
      (bktTickOneMetaProg (demoteStartLayout, 1))
    BktTickOneMetaPre 12 (demoteStartLayout, 1) demoteStartState ∧
    Memory.WellFormed 12 s₁ ∧ s₁.frontier = 3000 ∧
    BlockPoolRep demoteStartLayout (demoteStartBP.bktTickOne 1).1 s₁.mem ∧
    (Memory.spec 12).clientResult demoteStartState (bktTickOneMetaProg (demoteStartLayout, 1)) =
      (0, (0, 0)) ∧
    demoteStartLayout.rdBktMeta s₁.mem 16 = 0 ∧
    demoteStartLayout.rdBktMeta s₁.mem 17 = 288 ∧
    demoteStartLayout.rdBktMeta s₁.mem 18 = 320 ∧
    demoteStartLayout.rdBktMeta s₁.mem 19 = 127 ∧
    demoteStartLayout.rdBktMeta s₁.mem 20 = 0 ∧
    demoteStartLayout.BktMetaOtherFrame demoteStartState.mem s₁.mem ∧
    demoteStartLayout.rdBktMeta s₁.mem 21 = 13 ∧
    1 ≤ memoryCost (bktTickOneMetaProg (demoteStartLayout, 1)) demoteStartState ∧
    (Memory.spec 12).clientResult demoteStartState
      (bktTickThenCountProg (demoteStartLayout, 1)) = ((0, (0, 0)), 288) := by
  have hpre : BktTickOneMetaPre 12 (demoteStartLayout, 1) demoteStartState :=
    ⟨demoteStartBP, 16, demoteStartLayout_valid,
      demoteStartLayout_inFrontier (by decide : 2932 ≤ demoteStartState.frontier),
      demoteStartState_rep, demoteStartBP_stepInv, by decide⟩
  obtain ⟨hr, ft, hw₁, hrep₁, hbo⟩ := (framedTriple_iff_realization.mp
    (bktTickOneMetaProg_framedTriple demoteStartLayout_valid demoteStartState_wf
      (demoteStartLayout_inFrontier (by decide : 2932 ≤ demoteStartState.frontier))
      demoteStartState_rep demoteStartBP_stepInv (by decide : 1 < demoteStartLayout.M))).2.2.2
  obtain ⟨hsw, hac, hq, hr_b, hhd, hab, hcnt⟩ := demoteStart_bktTickOne_spec
  have hsent : demoteStartLayout.rdBktMeta demoteStartState.mem 21 = 13 := by decide
  have hrc := (framedTriple_iff_realization.mp (readBktCountProg_framedTriple
    demoteStartLayout_valid (demoteStartLayout_inFrontier (ft ▸ by decide : 2932 ≤ _))
    hrep₁ (by decide : 1 < demoteStartLayout.M))).2.2.2
  rw [clientResult_width 12 (bktTickOneMetaProg (demoteStartLayout, 1)),
    clientState_width 12 (bktTickOneMetaProg (demoteStartLayout, 1)),
    clientResult_width 12 (bktTickThenCountProg (demoteStartLayout, 1))]
  refine ⟨hpre, hw₁, ft, hrep₁, ?_, ?_, ?_, ?_, ?_, ?_, hbo, ?_,
    memoryCost_bktTickOneMetaProg .., ?_⟩
  · simpa [hsw, encOptSwap] using hr
  · exact hq ▸ hrep₁.bkt_q 1 (by decide)
  · exact hr_b ▸ hrep₁.bkt_r 1 (by decide)
  · exact hhd ▸ hrep₁.bkt_head 1 (by decide)
  · exact hac ▸ hrep₁.bkt_actCode 1 (by decide)
  · exact hab ▸ hrep₁.bkt_actBlk 1 (by decide) (by
      rw [hac]
      decide)
  · exact (hbo 1 (by decide) 5 (by decide) (by decide)).trans hsent
  · unfold bktTickThenCountProg
    rw [StateTransitionSpec.clientResult_bind, hr, StateTransitionSpec.clientResult_bind,
      hrc.1, StateTransitionSpec.clientResult_pure]
    simp [hsw, hcnt, encOptSwap]

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpLargeBlockPoolMetaBktTick
