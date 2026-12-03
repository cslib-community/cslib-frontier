/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.Frame
-- `import all`: shares private internal helpers within the `TailSlabOps` split.
import all CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.WindowHelpers
import all CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.TailRemove
import all CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.DemoteSlab
import all CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Accessors
import all CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctTailOps
import all CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctSlabDemote
import all CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctSlabOps
import CslibFrontier.DataStructure.StateTransition.ClientMap

/-!
# Amortized `O(1)` Compacted Slot Pop (`compPopBackSlotGenProg`)

Implements and certifies `compPopBackSlotGenProg`, removing the last logical slot
`bCount N gm b - 1` of non-empty bucket `b` and demoting the top full slab into `K` tail items when
`r_b - 1 = 0 ∧ 0 < q_b`, with `O(1)` amortized `memoryCost` against `98 * slotPotential N gm`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.compPopBackSlotGenProg`,
  `CompPopBackSlotPre`: compacted bucket-pop operation and its parameter-free realization
  precondition.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.compPopBackSlotGenProg_effect`,
  `realizesBounded_compPopBackSlotGen`, `validProg_compPopBackSlotGen`: `FixedCoupled` equivalence
  to `popBackSlotProg`, `O(1)` amortized cost bound, `RealizesBounded .exact` certificate, and
  `ValidProg` admissibility.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.HashFamily.WordRAM

attribute [local simp] Realization.memoryCost_bind'
attribute [local simp] prog_clientResult_bind prog_runClient_state_bind prog_clientResult_pure
attribute [local simp] prog_runClient_state_pure StateTransitionSpec.clientResult_map
  StateTransitionSpec.fst_snd_runClient_map
attribute [local simp] Realization.memoryCost_map prog_clientResult_read prog_runClient_state_read
attribute [local simp] prog_memoryCost_read prog_clientResult_write prog_runClient_state_write
attribute [local simp] prog_memoryCost_write

private def compPopBackSingleGenProg : CompParams × ℕ → Memory.Prog Unit
  | (cp, metaBase) => do
    let c ← readCompGMGenProg ((cp, metaBase), 0)
    writeCompGMGenProg (((cp, metaBase), 0), c - 1)

private def compPopBackFinishProg :
    ((CompParams × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | (((cp, (metaBase, itemBase)), b), (r_b_new, q_b)) =>
    if r_b_new = 0 then
      if 0 < q_b then
        compDemoteSlabGenProg ((cp, (metaBase, itemBase)), b)
      else
        pure ()
    else
      pure ()

private def compPopBackMultiGenProg : (CompParams × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((cp, (metaBase, itemBase)), b) => do
    compRemoveLastTailItemGenProg ((cp, (metaBase, itemBase)), b)
    let q_idx := 4 + (b + b + b)
    let r_b_new ← readCompGMGenProg ((cp, metaBase), q_idx + 1)
    let q_b ← readCompGMGenProg ((cp, metaBase), q_idx)
    compPopBackFinishProg (((cp, (metaBase, itemBase)), b), (r_b_new, q_b))

/-- Remove the last logical slot `bCount N gm b - 1` of non-empty bucket `b` in compacted layout
`(metaBase, itemBase)`, demoting the top full slab into `K = slabSize N` tail items when
`r_b - 1 = 0 ∧ 0 < q_b` (`¬ReadsWidth`). -/
def compPopBackSlotGenProg : (CompParams × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((cp, (metaBase, itemBase)), b) =>
    if cpBucketBits cp = 0 then
      compPopBackSingleGenProg (cp, metaBase)
    else
      compPopBackMultiGenProg ((cp, (metaBase, itemBase)), b)

/-- Precondition for `compPopBackSlotGenProg`. -/
@[expose] def CompPopBackSlotPre (w : ℕ) : (CompParams × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((cp, (metaBase, itemBase)), b), s =>
    ∃ U V N m_cap s_fix,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_cap s ∧
      FixedCoupled metaBase itemBase U V w N s_fix s ∧
      SlotStoreInv N (compGmAt metaBase U w N s.mem) ∧
      b < numBuckets N ∧
      1 ≤ bCount N (compGmAt metaBase U w N s.mem) b ∧
      totalSlots N (compGmAt metaBase U w N s.mem) ≤ m_cap

-- Removing the last tail item exposes the same metadata in both layouts. The
-- effect proof and the realization precondition demote using that metadata.
private theorem demoteSlabInv_and_cap_of_removeTail {metaBase itemBase U V w N m_cap b : ℕ}
    {gm : ℕ → ℕ} {s_fix s : Memory.State}
    (hb_pos : 0 < bucketBits N) (hslot : SlotStoreInv N gm) (hb : b < numBuckets N)
    (hr_pos : 1 ≤ gm (gmRIdx b)) (hm_cap : totalSlots N gm ≤ m_cap)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hgm : compGmAt metaBase U w N s.mem = gmRemoveTail N gm b)
    (hr0 : compGmAt metaBase U w N s.mem (gmRIdx b) = 0)
    (hq_pos : 0 < compGmAt metaBase U w N s.mem (gmQIdx b)) :
    DemoteSlabInv U V (ghostW w) N (epochHashSpace U (ghostW w) N) 0 b s_fix ∧
      totalSlots N (compGmAt metaBase U w N s.mem) ≤ m_cap := by
  have htail := hslot.multi_tail hb_pos
  obtain ⟨hslabs, htails, _, hotherR, hotherQ, _⟩ := gmRemoveTail_preserves_nonTail hb hr_pos htail
  have hsize := hslot.multi_total_le hb_pos
  unfold DemoteSlabInv
  rw [← hcpl.gm_eq]
  refine ⟨⟨hb, ?_, ?_, hr0, hq_pos, ?_, ?_⟩, ?_⟩
  · rw [hgm]; exact tailBijection_gmRemoveTail hb hr_pos htail
  · rw [hgm]; exact (slabBijection_gmRemoveTail hb hr_pos htail (hslot.multi_slab hb_pos)).2
  · intro b' hb' hne
    rw [hgm, hotherR b' hb' hne, hotherQ b' hb']
    exact hslot.multi_r_bounds hb_pos b' hb'
  · rw [hgm, hslabs, htails]; omega
  · rw [totalSlots_multi_eq hb_pos] at hm_cap ⊢
    rw [hgm, hslabs, htails]; omega

/-- `compPopBackSlotGenProg` maintains `FixedCoupled` with `popBackSlotProg`, preserves outside
memory via `CompOpFrame`, and satisfies the `O(1)` amortized `memoryCost` bound against
`98 * slotPotential N gm`. -/
theorem compPopBackSlotGenProg_effect {metaBase itemBase U V w N m_cap b : ℕ}
    {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hb : b < numBuckets N)
    (hbc : 1 ≤ bCount N (compGmAt metaBase U w N s.mem) b)
    (hm_cap : totalSlots N (compGmAt metaBase U w N s.mem) ≤ m_cap) :
    let d := ((mkCompParams U V w N, (metaBase, itemBase)), b)
    let s' := (Memory.spec 0).clientState s (compPopBackSlotGenProg d)
    let s_fix' := (Memory.spec 0).clientState s_fix
      (popBackSlotProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (0, b))
    CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
    FixedCoupled metaBase itemBase U V w N s_fix' s' ∧
    memoryCost (compPopBackSlotGenProg d) s +
      98 * slotPotential N (compGmAt metaBase U w N s'.mem) ≤
      98 * slotPotential N (compGmAt metaBase U w N s.mem) + 242 := by
  intro d s' s_fix'
  have hwg : 0 < ghostW w := by unfold ghostW; omega
  set gm₀ := compGmAt metaBase U w N s.mem
  have hslot_fix : SlotStoreInv N (gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N)
      s_fix.mem) := slotStoreInv_of_gm_eq hcpl.gm_eq.symm hslot
  by_cases hb0 : bucketBits N = 0
  · obtain rfl : b = 0 := Nat.lt_one_iff.mp (by simpa [numBuckets, hb0] using hb)
    unfold bCount at hbc; simp only [hb0, ↓reduceIte] at hbc
    have hgm0_le : gm₀ 0 ≤ N := hslot.single_valid hb0
    have h0_lt : 0 < globalMetaLen N := by unfold globalMetaLen; omega
    have hc_pow : gm₀ 0 - 1 < 2 ^ globalPtrBits N :=
      lt_two_pow_globalPtrBits_of_le_n_max (by omega)
    set s₁ := (Memory.spec 0).clientState s
      (writeCompGMGenProg (((mkCompParams U V w N, metaBase), 0), gm₀ 0 - 1))
    have hs'_eq : s' = s₁ := by
      dsimp only [s', d, compPopBackSlotGenProg, compPopBackSingleGenProg]
      simp only [cpBucketBits_mk, hb0, ↓reduceIte]
      rw [StateTransitionSpec.clientState_bind, clientResult_readCompGMGenProg h0_lt,
        clientState_readCompGMGenProg]
    obtain ⟨hfr1, hgm1⟩ := compGmFrame_writeCompGMGenProg (metaBase := metaBase)
      (itemBase := itemBase) (U := U) (V := V) (w := w) (N := N) (m_items := gm₀ 0)
      (idx := 0) (val := gm₀ 0 - 1) henv.pos_w henv.meta_le_item h0_lt hc_pow s
    obtain ⟨_, _, hq_f1, hv_f1, hl_f1, hg_f1⟩ :=
      writeGMProg_effect (base := 0) (U := U) (V := V) (w := ghostW w) (n_max := N)
        (h_space := epochHashSpace U (ghostW w) N) hwg h0_lt hc_pow s_fix
    have hgm_fix0 : gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem 0 =
        gm₀ 0 := congrFun hcpl.gm_eq.symm 0
    have hs_fix'_eq : s_fix' = (Memory.spec 0).clientState s_fix
        (writeGMProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) ((0, 0), gm₀ 0 - 1)) := by
      dsimp only [s_fix', popBackSlotProg, popBackSlotGenProg]
      simp only [p_bucketBits_mk, hb0, ↓reduceIte, readGMGenProg_mk, writeGMGenProg_mk]
      rw [StateTransitionSpec.clientState_bind, clientState_readGMProg,
        clientResult_readGMProg s_fix h0_lt, hgm_fix0]
    refine ⟨by rw [hs'_eq]; exact CompOpFrame.of_gmFrame hfr1, ?_, ?_⟩
    · rw [hs'_eq, hs_fix'_eq]
      unfold FixedCoupled
      have htot1 : epochTotalSlots N (compGmAt metaBase U w N s₁.mem) = gm₀ 0 - 1 := by
        rw [epochTotalSlots, ite_eq_left hb0, hgm1, Function.update_self]
      refine ⟨hgm1.trans (by rw [hg_f1, ← hcpl.gm_eq]),
        hfr1.lm_eq.trans (by rw [hl_f1, ← hcpl.lm_eq]),
        by simp only [hb0, ↓reduceIte]; exact windowInv_zero _ _ _ _,
        fun i => by rw [hfr1.td_eq]; exact hcpl.td_lt i,
        fun i => by rw [hfr1.dt_eq]; exact hcpl.dt_lt i,
        fun idx hidx => ?_,
        fun idx hidx => ?_⟩
      · rw [htot1] at hidx ⊢
        rw [compQuotAt_of_lt s₁.mem hidx (Nat.lt_of_lt_of_le hidx (Nat.sub_le _ _)),
          congrFun hfr1.quot_eq idx, hq_f1]
        simpa only [epochTotalSlots, physByBase, hb0, ↓reduceIte] using
          hcpl.quot_eq idx (by simpa only [epochTotalSlots, hb0, ↓reduceIte] using
              Nat.lt_of_lt_of_le hidx (Nat.sub_le _ _))
      · rw [htot1] at hidx ⊢
        rw [compValAt_of_lt s₁.mem hidx (Nat.lt_of_lt_of_le hidx (Nat.sub_le _ _)),
          congrFun hfr1.val_eq idx, hv_f1]
        simpa only [epochTotalSlots, physByBase, hb0, ↓reduceIte] using
          hcpl.val_eq idx (by simpa only [epochTotalSlots, hb0, ↓reduceIte] using
              Nat.lt_of_lt_of_le hidx (Nat.sub_le _ _))
    · simp [d, compPopBackSlotGenProg, compPopBackSingleGenProg, hb0, slotPotential]
  · have hb_pos : 0 < bucketBits N := Nat.pos_of_ne_zero hb0
    have hr_pos : 1 ≤ gm₀ (gmRIdx b) := pos_gmRIdx_of_pos_bCount hb_pos hslot hb hbc
    obtain ⟨hfr1, hcpl1, hgm1_eq⟩ :=
      compRemoveLastTailItem_effect henv hb_pos hcpl hslot hb hr_pos hm_cap
    set s₁ := (Memory.spec 0).clientState s (compRemoveLastTailItemGenProg d)
    set s_fix₁ := (Memory.spec 0).clientState s_fix
      (removeLastTailItemProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (0, b))
    obtain ⟨_, _, hr1, _, hq1, _⟩ :=
      gmRemoveTail_preserves_nonTail hb hr_pos (hslot.multi_tail hb_pos)
    have hq_idx_lt : gmQIdx b < globalMetaLen N := gmQIdx_lt hb_pos hb
    have hr_idx_lt : gmRIdx b < globalMetaLen N := gmRIdx_lt hb_pos hb
    have hq_eq : 4 + (b + b + b) = gmQIdx b := by unfold gmQIdx; omega
    have hr_eq : gmQIdx b + 1 = gmRIdx b := rfl
    have hrb1_s : compGmAt metaBase U w N s₁.mem (gmRIdx b) = gm₀ (gmRIdx b) - 1 := by
      rw [hgm1_eq, hr1]
    have hqb1_s : compGmAt metaBase U w N s₁.mem (gmQIdx b) = gm₀ (gmQIdx b) := by
      rw [hgm1_eq, hq1 b hb]
    have hrb1_f : gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix₁.mem (gmRIdx b) =
        gm₀ (gmRIdx b) - 1 := by rw [← hcpl1.gm_eq, hrb1_s]
    have hqb1_f : gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix₁.mem (gmQIdx b) =
        gm₀ (gmQIdx b) := by rw [← hcpl1.gm_eq, hqb1_s]
    let finish := compPopBackFinishProg (d, (gm₀ (gmRIdx b) - 1, gm₀ (gmQIdx b)))
    have hstate : s' = (Memory.spec 0).clientState s₁ finish := by
      dsimp only [s', d, finish, compPopBackSlotGenProg, compPopBackMultiGenProg]
      simp only [cpBucketBits_mk, hb0, ↓reduceIte, hq_eq, hr_eq]
      rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
        clientResult_readCompGMGenProg hr_idx_lt, clientState_readCompGMGenProg,
        StateTransitionSpec.clientState_bind, clientResult_readCompGMGenProg hq_idx_lt,
        clientState_readCompGMGenProg, hrb1_s, hqb1_s]
    have hstateFix := (popBackSlotProg_execution s_fix s_fix₁ hb0 rfl _ _
      ((readGM_r_result hb_pos hb s_fix₁).trans hrb1_f)
      ((readGM_q_result hb_pos hb s_fix₁).trans hqb1_f)).1
    have hcost : memoryCost (compPopBackSlotGenProg d) s = 76 + memoryCost finish s₁ := by
      dsimp only [d, finish, compPopBackSlotGenProg, compPopBackMultiGenProg]
      simp only [cpBucketBits_mk, hb0, ↓reduceIte, hq_eq, hr_eq, Realization.memoryCost_bind',
        memoryCost_compRemoveLastTailItemGenProg, memoryCost_readCompGMGenProg]
      rw [clientResult_readCompGMGenProg hr_idx_lt, clientState_readCompGMGenProg,
        clientResult_readCompGMGenProg hq_idx_lt, clientState_readCompGMGenProg, hrb1_s, hqb1_s]
      dsimp only [s₁, d]
      omega
    -- The ghost run accounts for the potential in both branches. Only the
    -- compacted program's frame, coupling, and charge depend on demotion.
    suffices hrun : CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
        FixedCoupled metaBase itemBase U V w N s_fix' s' ∧
        memoryCost (compPopBackSlotGenProg d) s ≤
          58 * popBackWork (slabSize N) (gm₀ (gmQIdx b)) (gm₀ (gmRIdx b)) + 144 by
      obtain ⟨hframe, hcpl', hcharge⟩ := hrun
      have hpotential := (popBackSlotProg_effect_multi hwg hb_pos s_fix hslot_fix hb
        (hcpl.gm_eq ▸ hbc) s_fix' rfl).2
      rw [← hcpl.gm_eq, ← hcpl'.gm_eq] at hpotential
      exact ⟨hframe, hcpl', by dsimp only [gm₀] at hcharge ⊢; omega⟩
    by_cases hdem : gm₀ (gmRIdx b) - 1 = 0 ∧ 0 < gm₀ (gmQIdx b)
    · obtain ⟨hr0, hq_pos⟩ := hdem
      have hs'_eq : s' = (Memory.spec 0).clientState s₁ (compDemoteSlabGenProg d) := by
        simpa only [finish, d, compPopBackFinishProg, hr0, hq_pos, ↓reduceIte] using hstate
      have hs_fix'_eq : s_fix' = (Memory.spec 0).clientState s_fix₁
          (demoteSlabProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (0, b)) :=
        hstateFix.trans (ite_eq_left ⟨hr0, hq_pos⟩)
      obtain ⟨hpre_dem, hm_cap1⟩ := demoteSlabInv_and_cap_of_removeTail hb_pos hslot hb
        hr_pos hm_cap hcpl1 hgm1_eq (hrb1_s.trans hr0) (hqb1_s ▸ hq_pos)
      obtain ⟨hfr2, hcpl2, hcost2⟩ :=
        compDemoteSlab_effect (henv.of_mem_eq (s' := s₁) (by rw [hfr1.frontier_eq]))
          hb_pos hpre_dem hcpl1 hm_cap1
      have hcost_tot : memoryCost (compPopBackSlotGenProg d) s ≤ 76 + (58 * slabSize N + 68) := by
        rw [hcost]
        simpa only [finish, d, s₁, compPopBackFinishProg, hr0, hq_pos, ↓reduceIte] using
          Nat.add_le_add_left hcost2 76
      have hr1_eq : gm₀ (gmRIdx b) = 1 := by omega
      refine ⟨hs'_eq ▸ hfr1.trans hfr2, hs'_eq ▸ hs_fix'_eq ▸ hcpl2, ?_⟩
      rw [popBackWork, ite_eq_left ⟨hr1_eq, hq_pos⟩]; omega
    · have hndem1 : ¬ (gm₀ (gmRIdx b) = 1 ∧ 0 < gm₀ (gmQIdx b)) :=
        fun ⟨h1, h2⟩ => hdem ⟨by omega, h2⟩
      have hs'_eq : s' = s₁ := by
        rw [hstate]
        dsimp only [finish, d, compPopBackFinishProg]
        rw [← ite_and, ite_eq_right hdem, StateTransitionSpec.clientState_pure]
      have hs_fix'_eq : s_fix' = s_fix₁ := hstateFix.trans (ite_eq_right hdem)
      have hcost_tot : memoryCost (compPopBackSlotGenProg d) s = 76 := by
        simp only [hcost, finish, d, compPopBackFinishProg, ← ite_and, ite_eq_right hdem,
          memoryCost_pure, Nat.add_zero]
      refine ⟨hs'_eq ▸ hfr1, hs'_eq ▸ hs_fix'_eq ▸ hcpl1, ?_⟩
      simp [hcost_tot, popBackWork, hndem1]

private def CompPopBackFinishPre (w : ℕ) :
    ((CompParams × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | (((cp, (metaBase, itemBase)), b), (r_b_new, q_b)), s =>
    CompMetaEnv w cp metaBase s ∧
    (r_b_new = 0 → 0 < q_b → CompDemoteSlabPre w ((cp, (metaBase, itemBase)), b) s)

private theorem realizesBounded_compPopBackFinish :
    RealizesBounded .exact compPopBackFinishProg
      (WordEncoding.encode (α := ((CompParams × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      CompPopBackFinishPre (fun _ _ => 0) := by
  realize [realizesBounded_compDemoteSlabGen]
  rcases d with ⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩, ⟨r_b_new, q_b⟩⟩
  dsimp only at *
  exact h.2 ‹r_b_new = 0› ‹0 < q_b›

private theorem realizesBounded_compPopBackMultiGen :
    RealizesBounded .exact compPopBackMultiGenProg
      (WordEncoding.encode (α := (CompParams × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      CompRemoveLastTailPre (fun _ _ => 0) := by
  realize [realizesBounded_compRemoveLastTailItemGen, realizesBounded_readCompGMGen,
    realizesBounded_compPopBackFinish]
  all_goals (
    rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩
    dsimp only at *
    obtain ⟨U, V, N, m_cap, s_fix, rfl, henv, hb_pos, hcpl, hslot, hb, hr_pos, hm_cap⟩ := h
    have hr_lt := gmRIdx_lt hb_pos hb
    have hq_lt := gmQIdx_lt hb_pos hb
    have hq_eq : 4 + (b + b + b) = gmQIdx b := by unfold gmQIdx; omega
    have hr_eq : gmQIdx b + 1 = gmRIdx b := rfl
    obtain ⟨hfr1, hcpl1, hgm1⟩ :=
      compRemoveLastTailItem_effect henv hb_pos hcpl hslot hb hr_pos hm_cap
    have henv1 := henv.of_mem_eq (s' := (Memory.spec 0).clientState s
      (compRemoveLastTailItemGenProg ((mkCompParams U V w N, (metaBase, itemBase)), b)))
      (by rw [hfr1.frontier_eq]))
  · exact ⟨U, V, N, m_cap, s_fix, rfl, henv, hb_pos, hcpl, hslot, hb, hr_pos, hm_cap⟩
  all_goals try {
    change Fits w _
    refine fits_of_le_globalMetaLen_comp hb_pos henv.pos_w henv.le_U henv.lt_pow_U ?_
    unfold gmRIdx gmQIdx at *; omega
  }
  · exact ⟨henv1.compMetaEnv, by simpa only [cpN_mk, hq_eq, hr_eq] using hr_lt⟩
  · exact ⟨(henv.of_mem_eq (by rw [clientState_readCompGMGenProg, hfr1.frontier_eq])).compMetaEnv,
      by simpa only [cpN_mk, hq_eq] using hq_lt⟩
  · simp only [hq_eq, hr_eq]
    rw [clientResult_readCompGMGenProg hr_lt, clientState_readCompGMGenProg,
      clientResult_readCompGMGenProg hq_lt, clientState_readCompGMGenProg]
    refine ⟨henv1.compMetaEnv, fun hr0 hq => ?_⟩
    obtain ⟨hpre, hcap⟩ := demoteSlabInv_and_cap_of_removeTail hb_pos hslot hb hr_pos hm_cap
      hcpl1 hgm1 hr0 hq
    exact ⟨U, V, N, m_cap, _, rfl, henv1, hb_pos, hpre, hcpl1, hcap⟩

private def CompPopBackSinglePre (w : ℕ) : CompParams × ℕ → Memory.State → Prop
  | (cp, metaBase), s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧
      metaBase + offCompItems U w N ≤ s.frontier ∧
      1 ≤ compGmAt metaBase U w N s.mem 0

private theorem realizesBounded_compPopBackSingleGen :
    RealizesBounded .exact compPopBackSingleGenProg
      (WordEncoding.encode (α := CompParams × ℕ)) (WordEncoding.encode (α := Unit))
      CompPopBackSinglePre (fun _ _ => 0) := by
  realize [realizesBounded_readCompGMGen, realizesBounded_writeCompGMGen]
  all_goals (
    rcases d with ⟨cp, metaBase⟩
    dsimp only at *
    obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hc_pos⟩ := h
    have h0_lt : 0 < globalMetaLen N := by unfold globalMetaLen; omega)
  · exact ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, by simp only [cpN_mk]; exact h0_lt⟩
  · rw [clientResult_readCompGMGenProg h0_lt]; exact hc_pos
  · rw [clientState_readCompGMGenProg]
    exact ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, by simp only [cpN_mk]; exact h0_lt⟩

theorem realizesBounded_compPopBackSlotGen :
    RealizesBounded .exact compPopBackSlotGenProg
      (WordEncoding.encode (α := (CompParams × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      CompPopBackSlotPre (fun _ _ => 0) := by
  realize [realizesBounded_compPopBackSingleGen, realizesBounded_compPopBackMultiGen]
  all_goals (
    rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩
    dsimp only at *
    obtain ⟨U, V, N, m_cap, s_fix, rfl, henv, hcpl, hslot, hb, hbc, hm_cap⟩ := h)
  · rw [cpBucketBits_mk] at hc
    obtain rfl : b = 0 := Nat.lt_one_iff.mp (by simpa [numBuckets, hc] using hb)
    unfold bCount at hbc; simp only [hc, ↓reduceIte] at hbc
    exact ⟨U, V, N, henv.pos_w, henv.pos_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V,
      rfl, henv.meta_le_frontier, hbc⟩
  · rw [cpBucketBits_mk] at hc
    have hb_pos : 0 < bucketBits N := Nat.pos_of_ne_zero hc
    exact ⟨U, V, N, m_cap, s_fix, rfl, henv, hb_pos, hcpl, hslot, hb,
      pos_gmRIdx_of_pos_bCount hb_pos hslot hb hbc, hm_cap⟩

theorem validProg_compPopBackSlotGen {w : ℕ} {d : (CompParams × (ℕ × ℕ)) × ℕ}
    {s : Memory.State} (h : CompPopBackSlotPre w d s) :
    ValidProg w 0 s (compPopBackSlotGenProg d) := by
  rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩
  obtain ⟨U, V, N, m_cap, s_fix, rfl, henv, hcpl, hslot, hb, hbc, hm_cap⟩ := h
  have h0_lt : 0 < globalMetaLen N := by unfold globalMetaLen; omega
  dsimp only [compPopBackSlotGenProg, compPopBackSingleGenProg, compPopBackMultiGenProg,
    compPopBackFinishProg]
  simp only [cpBucketBits_mk]
  refine validProg_ite (fun _ => ?_) (fun hb0 => ?_)
  · refine validProg_bind (validProg_readCompGMGen ⟨henv.compMetaEnv, h0_lt⟩) ?_
    rw [clientState_readCompGMGenProg]
    exact validProg_writeCompGMGen ⟨henv.compMetaEnv, h0_lt⟩
  · have hb_pos : 0 < bucketBits N := Nat.pos_of_ne_zero hb0
    have hr_pos := pos_gmRIdx_of_pos_bCount hb_pos hslot hb hbc
    obtain ⟨hfr1, hcpl1, hgm1⟩ :=
      compRemoveLastTailItem_effect henv hb_pos hcpl hslot hb hr_pos hm_cap
    refine validProg_bind
      (validProg_compRemoveLastTailItemGen
        ⟨U, V, N, m_cap, s_fix, rfl, henv, hb_pos, hcpl, hslot, hb, hr_pos, hm_cap⟩)
      ?_
    set s₁ := (Memory.spec 0).clientState s
      (compRemoveLastTailItemGenProg ((mkCompParams U V w N, (metaBase, itemBase)), b))
    have henv1 := henv.of_mem_eq (s' := s₁) (by rw [hfr1.frontier_eq])
    have hq_lt := gmQIdx_lt hb_pos hb
    have hr_lt := gmRIdx_lt hb_pos hb
    have hqr : 4 + (b + b + b) + 1 = gmRIdx b ∧ 4 + (b + b + b) = gmQIdx b := by
      simp only [gmRIdx, gmQIdx]; omega
    rw [hqr.1, hqr.2]
    refine validProg_bind (validProg_readCompGMGen ⟨henv1.compMetaEnv, hr_lt⟩) ?_
    rw [clientState_readCompGMGenProg, clientResult_readCompGMGenProg hr_lt]
    refine validProg_bind (validProg_readCompGMGen ⟨henv1.compMetaEnv, hq_lt⟩) ?_
    rw [clientState_readCompGMGenProg, clientResult_readCompGMGenProg hq_lt]
    refine validProg_ite (fun hr0_eq => ?_) (fun _ => validProg_pure ())
    refine validProg_ite (fun hq_pos_eq => ?_) (fun _ => validProg_pure ())
    obtain ⟨hpre, hcap⟩ := demoteSlabInv_and_cap_of_removeTail hb_pos hslot hb hr_pos hm_cap
      hcpl1 hgm1 hr0_eq hq_pos_eq
    exact validProg_compDemoteSlabGen ⟨U, V, N, m_cap, _, rfl, henv1, hb_pos, hpre, hcpl1, hcap⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

end
