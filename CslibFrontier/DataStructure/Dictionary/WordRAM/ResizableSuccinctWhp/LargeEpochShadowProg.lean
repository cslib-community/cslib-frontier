/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochShadowCommitProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBpOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBTreeOpsProg

/-!
# Large-Epoch Deamortized Shadow Compaction (`LargeEpochShadowProg`)

Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 4–6) built on
`LargeEpochShadowCommitProg`, `LargeEpochBpOpsProg`, and `LargeEpochBTreeOpsProg`: deamortized
per-bucket shadow-slice compaction (`fastShadowStepProg`, `fastShadowSteps8Prog`), certified with
`Memory.FramedTriple` specs preserving `FastEpochInvGen` on **100%** of hash seeds and
parameter-free `RealizesBounded .exact` certificates (`¬ReadsWidth`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastShadowStepPre`,
  `FastShadowPost`: parameter-free safety precondition and step/batch preservation postcondition
  for per-bucket shadow compaction.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastShadowStepCost`,
  `fastShadowStepProg`, `fastShadowSteps8Prog`: single-step (`cost ≤ fastShadowStepCost c`) and
  `8`-step batched (`cost ≤ 8 * fastShadowStepCost c`) deamortized shadow-compaction programs
  (`¬ReadsWidth`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochInvGen.of_shadowStep`:
  `FastEpochInvGen` and amortized slack preservation for a non-committing shadow-compaction step.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastShadowStepProg_framedTriple`,
  `realizesBounded_fastShadowStep`: `Memory.FramedTriple` specification and
  `RealizesBounded .exact` certificate for `fastShadowStepProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastShadowSteps8Prog_framedTriple`,
  `fastShadowSteps8Prog_eq_of_shadowZero`, `realizesBounded_fastShadowSteps8`: `Memory.FramedTriple`
  specification, inactive-bucket state-preservation equation, and `RealizesBounded .exact`
  certificate for `fastShadowSteps8Prog`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.HashFamily Cslib.DataStructure.HashFamily.WordRAM

private theorem eight_slabScale_le_N {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    8 * slabScale fl.N ^ 12 ≤ fl.N := by
  have h8L12 : 8 * slabScale fl.N ^ 12 ≤ qEpochWhp fl.N :=
    (Nat.mul_le_mul_right _ ((by decide : 8 ≤ 2 ^ 6).trans
      (Nat.pow_le_pow_left (two_le_slabScale fl.N) 6))).trans_eq
      (by rw [qEpochWhp, show 18 = 6 + 12 from rfl, pow_add])
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h6q, _, _⟩ :=
    largeEpoch_param_bounds hv.thresh_le (hv.fits_U.of_le hv.N_le_U)
  omega

private theorem capMax_le_N {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    capMaxWhp fl.N ≤ fl.N := by
  have h8 := eight_slabScale_le_N hv
  unfold capMaxWhp
  omega

private structure FastShadowBodyTailArgs where
  pBase : ℕ
  b : ℕ
  shPos : ℕ
  cnt : ℕ
  fp : ℕ
  deriving DecidableEq

private word_enc_structure encFastShadowBodyTailArgs : FastShadowBodyTailArgs where
  pBase : wordWords, b : wordWords, shPos : wordWords, cnt : wordWords, fp : wordWords

private instance : WordEncoding FastShadowBodyTailArgs := ⟨5, encFastShadowBodyTailArgs⟩

private def shadowRoleProg (r : ℕ) : Memory.Prog ℕ :=
  if r = 0 then pure 1 else if r = 1 then pure 2 else pure 0

private def fastShadowBodyTailProg : FastShadowBodyTailArgs → Memory.Prog Unit
  | args => do
    let nCap ← Memory.read (args.pBase + 0)
    let cRole ← fastReadBktLaneProg (args.pBase, (args.b, 12))
    let (lkHit, lkLoc) ← fastBTreeLookupProg ⟨args.pBase, args.b, cRole, args.fp⟩
    let shRole ← shadowRoleProg cRole
    let shIns ← fastReadBktLaneProg (args.pBase, (args.b, 14))
    let shIns' ←
      if lkHit = 1 ∧ lkLoc = args.shPos ∧ shIns < nCap then do
        fastBTreeInsertProg ⟨args.pBase, args.b, shRole, args.fp, args.shPos⟩
        pure (shIns + 1)
      else
        pure shIns
    if args.shPos + 1 < args.cnt ∧ args.cnt ≤ nCap then do
      fastWriteBktLaneProg ⟨args.pBase, args.b, 14, shIns'⟩
      fastWriteBktLaneProg ⟨args.pBase, args.b, 15, args.shPos + 2⟩
    else
      fastCommitShadowProg ⟨args.pBase, args.b, shRole, shIns'⟩

private def FastShadowBodyTailPre (w : ℕ) (args : FastShadowBodyTailArgs) (s : Memory.State) :
    Prop :=
  ∃ (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)),
    fl.pBase = args.pBase ∧ fl.Valid w s.frontier ∧
    FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs ∧
    args.b < numBucketsWhp fl.N ∧
    (extractFastMeta fl s.mem).shadowCode args.b ≠ 0 ∧
    args.shPos < capMaxWhp fl.N ∧ args.fp < 2 ^ fpBitsWhp fl.N

private def extractFastMetaStep (fm : FastEpochMeta) (b shPos cnt shIns₁ : ℕ) : FastEpochMeta :=
  if shPos + 1 < cnt then
    { fm with
      shadowIns := Function.update fm.shadowIns b shIns₁
      shadowCode := Function.update fm.shadowCode b (shPos + 2) }
  else
    { fm with
      curRole := Function.update fm.curRole b (shadowRoleOf (fm.curRole b))
      curIns := Function.update fm.curIns b shIns₁
      shadowIns := Function.update fm.shadowIns b 0
      shadowCode := Function.update fm.shadowCode b 0 }

private def ShMapTrunc (mapBTree : ℕ → ℕ → Option ℕ) (b shPos : ℕ)
    (shMap₁ : ℕ → Option ℕ) : Prop :=
  ∀ fp', shMap₁ fp' = match mapBTree b fp' with
    | some loc => if loc < shPos + 1 then some loc else none
    | none => none

private theorem readBktLane_client {fl : FastEpochLayout} {w b lane : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) (hb : b < numBucketsWhp fl.N) (hlane : lane < 16) :
    (Memory.spec 0).clientResult s (fastReadBktLaneProg (fl.pBase, (b, lane))) =
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s.mem
        (16 * b + lane) ∧
    (Memory.spec 0).clientState s (fastReadBktLaneProg (fl.pBase, (b, lane))) = s := by
  obtain ⟨_, _, hr_eq, hs_eq, _, _, hrl_res, hrl_st⟩ :=
    (fastReadBktLaneProg_framedTriple hr hb hlane).exists_eq
  exact ⟨hr_eq.trans hrl_res, hs_eq.trans hrl_st⟩

private theorem shadowRoleProg_ft {w r : ℕ} {s : Memory.State} :
    Memory.FramedTriple w s (shadowRoleProg r) 0 ∅ fun res t =>
      res = shadowRoleOf r ∧ t = s := by
  unfold shadowRoleProg shadowRoleOf
  split_ifs <;> exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private theorem shadowRole_client {w r : ℕ} {s : Memory.State} :
    (Memory.spec 0).clientResult s (shadowRoleProg r) = shadowRoleOf r ∧
    (Memory.spec 0).clientState s (shadowRoleProg r) = s := by
  obtain ⟨_, _, hr, hs, _, _, hr', hs'⟩ := (shadowRoleProg_ft (w := w) (r := r) (s := s)).exists_eq
  exact ⟨hr.trans hr', hs.trans hs'⟩

private theorem realizesBounded_shadowRole :
    RealizesBounded .exact shadowRoleProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := ℕ)) (fun w _ _ => 2 < 2 ^ w) (fun _ _ => 0) := by
  realize
  all_goals
    dsimp only [Fits]
    omega

private theorem btLookup_client {fl : FastEpochLayout} {w b role insCount fp : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) (hb : b < numBucketsWhp fl.N) (hrole : role < 3)
    (hins : insCount ≤ 8 * slabScale fl.N ^ 12)
    (hrep : (fl.btL.toSliceRef b role).MemRep fl.btL.nSlice sl s.mem)
    (hv_sl : ValidWhpSlice fl.N insCount sl mapFn) (hfp : fp < 2 ^ fpBitsWhp fl.N) :
    (Memory.spec 0).clientResult s (fastBTreeLookupProg ⟨fl.pBase, b, role, fp⟩) =
      (match mapFn fp with | some v => (1, v) | none => (0, 0)) ∧
    (Memory.spec 0).clientState s (fastBTreeLookupProg ⟨fl.pBase, b, role, fp⟩) = s := by
  obtain ⟨_, _, hr_eq, hs_eq, _, _, hl_res, hl_st⟩ :=
    (fastBTreeLookupProg_framedTriple (args := ⟨fl.pBase, b, role, fp⟩)
      hr rfl hb hrole hins hrep hv_sl hfp).exists_eq
  exact ⟨hr_eq.trans hl_res, hs_eq.trans hl_st⟩

private theorem fastShadowBodyTail_steps_ready {fl : FastEpochLayout} {w b shRole fp shPos ins : ℕ}
    {slSh : BTreeSlice} {shMap : ℕ → Option ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hr : FastLayoutReady w fl s) (hb : b < numBucketsWhp fl.N)
    (hrole : shRole < 3) (hins : ins ≤ 8 * slabScale fl.N ^ 12)
    (hrep : (fl.btL.toSliceRef b shRole).MemRep fl.btL.nSlice slSh s.mem)
    (hv_sl : ValidWhpSlice fl.N ins slSh shMap) (hfp : fp < 2 ^ fpBitsWhp fl.N)
    (hval : shPos < 2 ^ valLaneBitsWhp fl.N) (hins_N : ins < fl.N) :
    let s₁ := (Memory.spec 0).clientState s (fastBTreeInsertProg ⟨fl.pBase, b, shRole, fp, shPos⟩)
    FastProgPre w fl.pBase s₁ ∧
    FastProgPre w fl.pBase ((Memory.spec 0).clientState s₁
      (fastWriteBktLaneProg ⟨fl.pBase, b, 14, ins + 1⟩)) ∧
    FastProgPre w fl.pBase ((Memory.spec 0).clientState s
      (fastWriteBktLaneProg ⟨fl.pBase, b, 14, ins⟩)) := by
  obtain ⟨_, _, _, hbi_st, -, -, hwf₁, -, hr₁, -⟩ := (fastBTreeInsertProg_framedTriple
    (args := ⟨fl.pBase, b, shRole, fp, shPos⟩)
    hwf hr rfl hb hrole hins hrep hv_sl hfp hval).exists_eq
  obtain ⟨_, _, _, hs₁, -, -, -, -, -, hr₂⟩ := (fastWriteBktLaneProg_framedTriple
    (args := ⟨fl.pBase, b, 14, ins + 1⟩) hr₁ hwf₁ rfl hb
    (Or.inr (by decide : 12 ≤ 14 ∧ 14 < 16)) hins_N).exists_eq
  obtain ⟨_, _, _, hs₀, -, -, -, -, -, hr₀⟩ := (fastWriteBktLaneProg_framedTriple
    (args := ⟨fl.pBase, b, 14, ins⟩) hr hwf rfl hb
    (Or.inr (by decide : 12 ≤ 14 ∧ 14 < 16)) hins_N.le).exists_eq
  refine ⟨hbi_st ▸ ⟨fl, rfl, hr₁⟩, ?_, ?_⟩
  · rw [hbi_st, hs₁]
    exact ⟨fl, rfl, hr₂⟩
  · rw [hs₀]
    exact ⟨fl, rfl, hr₀⟩

private theorem shadowBodyTail_pre_bounds {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack b shPos : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)} {s : Memory.State}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (hb : b < numBucketsWhp fl.N) (hsc : (extractFastMeta fl s.mem).shadowCode b ≠ 0)
    (hsh_lt : shPos < capMaxWhp fl.N) :
    let fm := extractFastMeta fl s.mem
    shPos < 2 ^ valLaneBitsWhp fl.N ∧ fm.shadowIns b < fl.N ∧
    fm.shadowIns b ≤ 8 * slabScale fl.N ^ 12 ∧ shPos + 2 < 2 ^ w := by
  obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
  have hs_inv := htiers.shadow b hb hsc
  have h5 := Nat.le_mul_of_pos_right 5 (Nat.sub_pos_of_lt hs_inv.shPos_lt)
  have h45 := (Nat.add_le_add_left h5 _).trans hs_inv.work_le
  have h8 := eight_slabScale_le_N hv
  have hN_fit : fl.N < 2 ^ w := hv.fits_U.of_le hv.N_le_U
  have h12 : 2 ≤ slabScale fl.N ^ 12 :=
    (by decide : 2 ≤ 2 ^ 12).trans (Nat.pow_le_pow_left (two_le_slabScale fl.N) 12)
  rw [two_pow_valLaneBitsWhp]
  unfold capMaxWhp at hsh_lt
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem realizesBounded_fastShadowBodyTail :
    RealizesBounded .exact fastShadowBodyTailProg
      (WordEncoding.encode (α := FastShadowBodyTailArgs)) (WordEncoding.encode (α := Unit))
      FastShadowBodyTailPre (fun _ _ => 0) := by
  have hrl := realizesBounded_fastReadBktLane
  have hlk := realizesBounded_fastBTreeLookup
  have hsr := realizesBounded_shadowRole
  have hbi := realizesBounded_fastBTreeInsert
  have hwl := realizesBounded_fastWriteBktLane
  have hcm := realizesBounded_fastCommitShadow
  realize
  all_goals
    rcases d with ⟨pBase, b, shPos, cnt, fp⟩
    obtain ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv, hb, hsc, hsh_lt, hfp⟩ := h
    dsimp only at *
    have hr := hinv.ready hv rfl
    obtain ⟨hval_lt, hshIns_N, hshIns_le, hsh2_fit⟩ :=
      shadowBodyTail_pre_bounds hv hinv hb hsc hsh_lt
    have h0 : s.mem fl.pBase = fl.N := by
      simpa only [Nat.add_zero, FastEpochLayout.paramWord] using hinv.param_table 0 (by decide)
    obtain ⟨hcRole_r, hcRole_st⟩ := readBktLane_client hr hb (by decide : 12 < 16)
    have hcRole_eq : (Memory.spec 0).clientResult s (fastReadBktLaneProg (fl.pBase, (b, 12))) =
        (extractFastMeta fl s.mem).curRole b := by
      simpa only [extractFastMeta, hb, ↓reduceIte] using hcRole_r
    have hcr_lt := (hinv.bkt_meta_bounds b hb).curRole_lt
    have hci_le := (hinv.bkt_meta_bounds b hb).curIns_le
    obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
    obtain ⟨sl, hrep_sl, hv_sl⟩ := (htiers.bt_tier b hb).slice
    obtain ⟨_, hlk_st⟩ := btLookup_client hr hb hcr_lt hci_le hrep_sl hv_sl hfp
    have hs_inv := htiers.shadow b hb hsc
    obtain ⟨slSh, shMap, hrep_sh, hv_sh, _⟩ := hs_inv.slice_refines
    have hshRole_lt := (shadowRoleOf_lt_and_ne ((extractFastMeta fl s.mem).curRole b)).1
    obtain ⟨hsR_r, hsR_st⟩ := @shadowRole_client w ((extractFastMeta fl s.mem).curRole b) s
    obtain ⟨h14_r, h14_st⟩ := readBktLane_client hr hb (by decide : 14 < 16)
    have h14_eq : (Memory.spec 0).clientResult s (fastReadBktLaneProg (fl.pBase, (b, 14))) =
        (extractFastMeta fl s.mem).shadowIns b := by
      simpa only [extractFastMeta, hb, ↓reduceIte] using h14_r
    simp only [StateTransitionSpec.clientState] at hcRole_st hlk_st hsR_st h14_st
    simp only [StateTransitionSpec.clientResult] at hcRole_eq hsR_r h14_eq
    try dsimp only [Fits]
    first
    | exact hmem.fits_of_lt_frontier (lt_of_lt_of_le (by omega)
        (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2)
    | exact hsh2_fit
    | exact Nat.lt_trans (Nat.lt_succ_self _) hsh2_fit
    | exact ⟨fl, rfl, hr⟩
    | (simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, hcRole_st,
         hcRole_eq, hlk_st, hsR_st, hsR_r, h14_st, h14_eq, h0] at *
       first
       | exact ⟨fl, rfl, hr⟩
       | exact ⟨fl, _, sl, _, rfl, hr, hb, hcr_lt, hci_le, hrep_sl, hv_sl, hfp⟩
       | exact ⟨fl, _, _, shMap, rfl, hr, hb, hshRole_lt, hshIns_le, hrep_sh, hv_sh, hfp, hval_lt⟩
       | exact Nat.lt_of_le_of_lt hshIns_N (hv.fits_U.of_le hv.N_le_U)
       | (obtain ⟨hp1, hp2, hp3⟩ := fastShadowBodyTail_steps_ready hmem hr hb hshRole_lt hshIns_le
            hrep_sh hv_sh hfp hval_lt hshIns_N
          simp only [StateTransitionSpec.clientState] at hp1 hp2 hp3
          first | exact hp1 | exact hp2 | exact hp3))

private theorem extractFastMeta_congr_bt {fl : FastEpochLayout} {w b role : ℕ}
    {s t : Memory.State} (hv : fl.Valid w s.frontier) (hrole : role < 3)
    (hmod : Memory.Modifies ((fl.btL.toSliceRef b role).ownedSet fl.btL.toPoolBounds) s t)
    (hslots : ∀ slot < 16 * numBucketsWhp fl.N,
      slot ≠ 16 * b + 6 + 2 * role → slot ≠ 16 * b + 7 + 2 * role →
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w t.mem slot =
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s.mem slot) :
    extractFastMeta fl t.mem = extractFastMeta fl s.mem := by
  have hsc (k : ℕ) (hk : k < 32) : t.mem (fl.metaBase + k) = s.mem (fl.metaBase + k) :=
    hmod.2 _ (lt_of_lt_of_le (by omega) (meta_add_le_frontier hv (by omega : 32 ≤ 36)).1)
      fun ha => by rcases shadow_owned_mem_bounds hv (Or.inl ha) with h1 | h2 <;> wram_omega
  have hl (l0 : ℕ) (hl0 : l0 = 5 ∨ (12 ≤ l0 ∧ l0 < 16)) :
      (fun x => if x < numBucketsWhp fl.N then readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N)
        (globalPtrBits fl.N) fl.w t.mem (16 * x + l0) else 0) =
      fun x => if x < numBucketsWhp fl.N then readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N)
        (globalPtrBits fl.N) fl.w s.mem (16 * x + l0) else 0 := by
    ext x
    by_cases hx : x < numBucketsWhp fl.N
    · simp only [hx, ↓reduceIte]
      exact hslots (16 * x + l0) (by omega) (by omega) (by omega)
    · simp only [hx, ↓reduceIte]
  dsimp only [extractFastMeta]
  congr 1
  · exact hsc 2 (by decide)
  · exact hsc 3 (by decide)
  · exact hsc 4 (by decide)
  · exact hsc 5 (by decide)
  · exact hsc 6 (by decide)
  · exact hsc 7 (by decide)
  · exact hsc 8 (by decide)
  · exact hsc 9 (by decide)
  · exact hl 5 (Or.inl rfl)
  · exact hl 12 (Or.inr ⟨by decide, by decide⟩)
  · exact hl 13 (Or.inr ⟨by decide, by decide⟩)
  · exact hl 14 (Or.inr ⟨by decide, by decide⟩)
  · exact hl 15 (Or.inr ⟨by decide, by decide⟩)

private theorem bktMeta_ub_le_btreeMeta {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    offBktMeta fl.c fl.w fl.N + packedWords (16 * numBucketsWhp fl.N) (globalPtrBits fl.N) fl.w ≤
      offBTreeMeta fl.c fl.w fl.N := by
  have := hv.bt_valid
  wram_omega

private theorem btreeVals_end_le_frontier {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    fl.metaBase + offBTreeVals fl.c fl.w fl.N +
      packedWords (totalBTreeNodesWhp fl.N) (valsWordBitsWhp fl.N) fl.w ≤ fr := by
  have hend := offEpochEnd_eq_epochMetaWordsWhp (c := fl.c) (w := fl.w) hv.thresh_le
  have hmf := hv.meta_frontier
  rw [← hend] at hmf
  wram_omega

private theorem bktMeta_mod_preserves_btree {fl : FastEpochLayout} {w b' role' fr : ℕ}
    {sl : BTreeSlice} {s t : Memory.State} (hfr : s.frontier = fr) (hv : fl.Valid w fr)
    (hb' : b' < numBucketsWhp fl.N) (hrole' : role' < 3)
    (hmod : Memory.Modifies fl.mp.bktMetaReg s t) (hslots : BktSlotsPres fl 12 s.mem t.mem)
    (hrep : (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl s.mem) :
    (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl t.mem := by
  let r := fl.btL.toSliceRef b' role'
  have hrv := hv.bt_valid.toSliceRefValid hb' hrole'
  obtain ⟨halloc, h0, h1, hnd⟩ := hrep
  dsimp only [BTreeSliceRef.rdHdr, BTreeEpochLayout.toSliceRef, FastEpochLayout.btL,
    epochBTreeLayout] at h0 h1
  have hdisj1 := hrv.hdisj1
  have hdisj2 := hrv.hdisj2
  have hbm_ub := bktMeta_ub_le_btreeMeta hv
  have hbv := btreeVals_end_le_frontier hv
  have hidx0 : r.hdrIdx = 16 * b' + 6 + 2 * role' := rfl
  have hidx1 : r.hdrIdx + 1 = 16 * b' + 7 + 2 * role' := by omega
  have hout (a : ℕ) (ha : a ∈ r.nodeOwnedSet fl.btL.toPoolBounds) : t.mem a = s.mem a := by
    dsimp only [r, BTreeSliceRef.nodeOwnedSet, BTreeSliceRef.seg, BTreeEpochLayout.toSliceRef,
      BTreeEpochLayout.toPoolBounds, BTreeEpochLayout.totalNodes, totalBTreeNodesWhp,
      FastEpochLayout.btL, epochBTreeLayout] at ha hdisj1 hdisj2
    dsimp only [totalBTreeNodesWhp] at hbv
    have hbd : fl.metaBase + offBTreeMeta fl.c fl.w fl.N ≤ a ∧ a < s.frontier := by
      rw [hfr]
      rcases ha with (h | h) | h <;> rw [Set.mem_Ico] at h <;> omega
    exact hmod.2 a hbd.2 fun hbm => by
      dsimp only [BlockPoolLayout.bktMetaReg, BlockPoolLayout.reg, BlockPoolLayout.endOf,
        FastEpochLayout.mp, epochBpMetaLayout] at hbm
      rw [Set.mem_Ico] at hbm
      omega
  refine ⟨halloc, (hslots r.hdrIdx (by omega) (by omega)).trans h0,
    (hslots (r.hdrIdx + 1) (by omega) (by omega)).trans h1, fun u hu => ?_⟩
  have hnod : r.nodeBase + u < fl.btL.toPoolBounds.totalNodes := by
    have hu_lt := lt_of_lt_of_le hu halloc
    dsimp only [r, BTreeEpochLayout.toSliceRef, BTreeEpochLayout.toPoolBounds,
      BTreeEpochLayout.totalNodes]
    have hmul : (3 * b' + role' + 1) * fl.btL.nSlice ≤ 3 * fl.btL.numBuckets * fl.btL.nSlice :=
      Nat.mul_le_mul_right _ (by
        dsimp only [FastEpochLayout.btL, epochBTreeLayout]
        omega)
    nlinarith
  have hM : r.rdMeta t.mem (r.nodeBase + u) = r.rdMeta s.mem (r.nodeBase + u) :=
    readPacked_congr hrv.w_pos (hidx := hnod) fun a ha => hout a (Or.inl (Or.inl ⟨ha.1, ha.2⟩))
  have hK : r.rdKeys t.mem (r.nodeBase + u) = r.rdKeys s.mem (r.nodeBase + u) :=
    readPacked_congr hrv.w_pos (hidx := hnod) fun a ha => hout a (Or.inl (Or.inr ⟨ha.1, ha.2⟩))
  have hV : r.rdVals t.mem (r.nodeBase + u) = r.rdVals s.mem (r.nodeBase + u) :=
    readPacked_congr hrv.w_pos (hidx := hnod) fun a ha => hout a (Or.inr ⟨ha.1, ha.2⟩)
  have heq : r.rdNode t.mem (r.nodeBase + u) = r.rdNode s.mem (r.nodeBase + u) := by
    dsimp only [BTreeSliceRef.rdNode]
    rw [hM, hK, hV]
  exact heq.trans (hnd u hu)

private theorem shMap_step_eq {fl : FastEpochLayout} {bp : BlockPoolState}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N} {mem : ℕ → ℕ}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ} {b shPos : ℕ}
    {shMap : ℕ → Option ℕ} {hsalt : (extractFastMeta fl mem).bktSalt b < sMaxWhp fl.c fl.N}
    (hsound : ∀ fp loc, mapBTree b fp = some loc →
      loc < bp.bktCount b ∧ ∃ u : Fin fl.U,
        fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl mem).bktSalt b, hsalt⟩ u = fp ∧
        fastKeyAt fl bp θ_bkt mem b loc = u.val ∧
        (∀ b₁ loc₁, mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b₁, loc₁) →
          fastKeyAt fl bp θ_bkt mem b₁ loc₁ ≠ u.val) ∧
        (∀ b₂ loc₂, mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b₂, loc₂) →
          fastKeyAt fl bp θ_bkt mem b₂ loc₂ ≠ u.val))
    (u : Fin fl.U) (hu_val : fastKeyAt fl bp θ_bkt mem b shPos = u.val)
    (hsh_eq : ∀ fp', shMap fp' = match mapBTree b fp' with
      | some loc => if loc < shPos then some loc else none | none => none)
    (fp_u : ℕ) (hfp_def : fp_u = fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl mem).bktSalt b, hsalt⟩ u) :
    ShMapTrunc mapBTree b shPos
      (if mapBTree b fp_u = some shPos then Function.update shMap fp_u (some shPos)
        else shMap) := by
  intro fp'
  have hne (h : fp' ≠ fp_u ∨ mapBTree b fp_u ≠ some shPos) (hm : mapBTree b fp' = some shPos) :
      False := by
    obtain ⟨_, u', hfp', hk', _⟩ := hsound fp' shPos hm
    have hu' : u' = u := Fin.ext (hk'.symm.trans hu_val)
    subst hu'
    exact h.elim (· (hfp'.symm.trans hfp_def.symm)) (· ((hfp'.symm.trans hfp_def.symm) ▸ hm))
  by_cases hhit : mapBTree b fp_u = some shPos
  · rw [ite_eq_left hhit]
    by_cases hfp : fp' = fp_u
    · subst hfp
      rw [Function.update_self, hhit]
      exact (ite_eq_left (Nat.lt_succ_self _)).symm
    · rw [Function.update_of_ne hfp, hsh_eq fp']
      cases hm : mapBTree b fp' with
      | none => rfl
      | some loc =>
        have hloc : loc ≠ shPos := fun he => hne (Or.inl hfp) (he ▸ hm)
        exact if_congr (by omega) rfl rfl
  · rw [ite_eq_right hhit, hsh_eq fp']
    cases hm : mapBTree b fp' with
    | none => rfl
    | some loc =>
      have hloc : loc ≠ shPos := fun he => hne (Or.inr hhit) (he ▸ hm)
      exact if_congr (by omega) rfl rfl

private theorem shadow_tail_write_ft {fl : FastEpochLayout} {w b shPos cnt shRole shIns' : ℕ}
    {s₁ : Memory.State} (hwf₁ : Memory.WellFormed w s₁) (hr₁ : FastLayoutReady w fl s₁)
    (hb : b < numBucketsWhp fl.N)
    (hrole : shRole = shadowRoleOf ((extractFastMeta fl s₁.mem).curRole b))
    (hrole_N : shRole ≤ fl.N) (hins : shIns' ≤ fl.N) (hcnt : cnt ≤ fl.N) :
    Memory.FramedTriple w s₁
      (if shPos + 1 < cnt ∧ cnt ≤ s₁.mem (fl.pBase + 0) then do
         fastWriteBktLaneProg ⟨fl.pBase, b, 14, shIns'⟩
         fastWriteBktLaneProg ⟨fl.pBase, b, 15, shPos + 2⟩
       else
         fastCommitShadowProg ⟨fl.pBase, b, shRole, shIns'⟩) 42 fl.mp.bktMetaReg fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s₁.frontier ∧ FastLayoutReady w fl t ∧
      BktSlotsPres fl 12 s₁.mem t.mem ∧
      extractFastMeta fl t.mem =
        extractFastMetaStep (extractFastMeta fl s₁.mem) b shPos cnt shIns' := by
  rw [hr₁.2.1 0 (by decide)]
  by_cases hadv : shPos + 1 < cnt
  · rw [ite_eq_left ⟨hadv, hcnt⟩]
    exact (Memory.FramedTriple.bind_same (c₂ := 10)
      ((writeBktLane_shadow_step hr₁ hwf₁ hb ⟨by decide, by decide⟩ hins).mono le_rfl
        fun _ s₂ ⟨hwf₂, hfr₂, hr₂, hsl₂, hfm₂⟩ =>
          (writeBktLane_shadow_step hr₂ hwf₂ hb ⟨by decide, by decide⟩
            (by omega : shPos + 2 ≤ fl.N)).mono le_rfl
            fun _ t ⟨hwf₃, hfr₃, hr₃, hsl₃, hfm₃⟩ => by
              simp only [setBktLaneMeta, Nat.reduceEqDiff, ↓reduceIte] at hfm₂ hfm₃
              exact ⟨hwf₃, hfr₃.trans hfr₂, hr₃,
                fun slot hs hm => (hsl₃ slot hs (by omega)).trans (hsl₂ slot hs (by omega)),
                by simp only [extractFastMetaStep, ite_eq_left hadv, hfm₃, hfm₂]⟩)).mono
      (by omega) fun _ _ h => h
  · rw [ite_eq_right fun h => hadv h.1]
    exact (fastCommitShadowProg_framedTriple hwf₁ hr₁ rfl hb hrole_N hins).mono le_rfl
      fun _ t ⟨hwt, hft, hrt, hfm, hsl⟩ => ⟨hwt, hft, hrt,
        fun slot hs hm => hsl slot hs (by omega) (by omega) (by omega) (by omega),
        by simp only [extractFastMetaStep, ite_eq_right hadv, ← hrole, hfm]⟩

private def ShadowBodyOut (fl : FastEpochLayout) (bp : BlockPoolState) (w b shPos : ℕ)
    (mapBTree : ℕ → ℕ → Option ℕ) (s₀ t : Memory.State) : Prop :=
  let fm := extractFastMeta fl s₀.mem
  let shRole := shadowRoleOf (fm.curRole b)
  Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
  BktSlotsPres fl 6 s₀.mem t.mem ∧
  ∃ (shIns₁ : ℕ) (shMap₁ : ℕ → Option ℕ) (slSh₁ : BTreeSlice),
    shIns₁ ≤ fm.shadowIns b + 1 ∧
    (fl.btL.toSliceRef b shRole).MemRep fl.btL.nSlice slSh₁ t.mem ∧
    ValidWhpSlice fl.N shIns₁ slSh₁ shMap₁ ∧ ShMapTrunc mapBTree b shPos shMap₁ ∧
    BtOtherPres fl b shRole s₀.mem t.mem ∧
    extractFastMeta fl t.mem = extractFastMetaStep fm b shPos (bp.bktCount b) shIns₁

private def ShadowSlackOk (fl : FastEpochLayout) (bp : BlockPoolState) (b k : ℕ)
    (mem : ℕ → ℕ) : Prop :=
  (extractFastMeta fl mem).shadowCode b ≠ 0 →
    let fm := extractFastMeta fl mem
    4 * fm.shadowIns b + 5 * (bp.bktCount b - (fm.shadowCode b - 1)) + k ≤
      20 * slabScale fl.N ^ 12 ∧
    8 * (fm.curIns b - 6 * slabScale fl.N ^ 12) +
      (bp.bktCount b - (fm.shadowCode b - 1)) + k ≤ 4 * slabScale fl.N ^ 12

section ShadowStepCtx

variable {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState} {w slack b : ℕ}
  {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
  {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State} {curTr oldTr : BufTrie}
  {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}

private theorem fastShadowBodyTail_write_ft (hv : fl.Valid w s₀.frontier)
    (hb : b < numBucketsWhp fl.N) (hcnt_le : bp.bktCount b ≤ fl.N) {shIns₁ : ℕ}
    {s₁ : Memory.State} (hfr₁ : s₁.frontier = s₀.frontier) (hwf₁ : Memory.WellFormed w s₁)
    (hr₁ : FastLayoutReady w fl s₁)
    (hfm₁ : extractFastMeta fl s₁.mem = extractFastMeta fl s₀.mem)
    (hins_le : shIns₁ ≤ (extractFastMeta fl s₀.mem).shadowIns b + 1) (hins_N : shIns₁ ≤ fl.N)
    (hsl₁ : BktSlotsPres fl 6 s₀.mem s₁.mem) {shMap₁ : ℕ → Option ℕ} {slSh₁ : BTreeSlice}
    (hrep₁ : (fl.btL.toSliceRef b (shadowRoleOf ((extractFastMeta fl s₀.mem).curRole b))).MemRep
      fl.btL.nSlice slSh₁ s₁.mem)
    (hv₁ : ValidWhpSlice fl.N shIns₁ slSh₁ shMap₁)
    (hsmap₁ : ShMapTrunc mapBTree b ((extractFastMeta fl s₀.mem).shadowCode b - 1) shMap₁)
    (hbt_o₁ : BtOtherPres fl b (shadowRoleOf ((extractFastMeta fl s₀.mem).curRole b)) s₀.mem
      s₁.mem) :
    let fm := extractFastMeta fl s₀.mem
    let shPos := fm.shadowCode b - 1
    let shRole := shadowRoleOf (fm.curRole b)
    Memory.FramedTriple w s₁
      (if shPos + 1 < bp.bktCount b ∧ bp.bktCount b ≤ fl.N then do
         fastWriteBktLaneProg ⟨fl.pBase, b, 14, shIns₁⟩
         fastWriteBktLaneProg ⟨fl.pBase, b, 15, shPos + 2⟩
       else
         fastCommitShadowProg ⟨fl.pBase, b, shRole, shIns₁⟩) 42
      ((fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg)
      fun _ t => ShadowBodyOut fl bp w b shPos mapBTree s₀ t := by
  dsimp only
  have hshRole_lt := (shadowRoleOf_lt_and_ne ((extractFastMeta fl s₀.mem).curRole b)).1
  have h8L := eight_slabScale_le_N hv
  have h12_pow : 2 ≤ slabScale fl.N ^ 12 :=
    (by decide : 2 ≤ 2 ^ 12).trans (Nat.pow_le_pow_left (two_le_slabScale fl.N) 12)
  have h3N : 3 ≤ fl.N := by omega
  have htw := shadow_tail_write_ft (shPos := (extractFastMeta fl s₀.mem).shadowCode b - 1)
    hwf₁ hr₁ hb (by rw [hfm₁]) (hshRole_lt.le.trans h3N) hins_N hcnt_le
  rw [hr₁.2.1 0 (by decide)] at htw
  exact Memory.FramedTriple.weaken htw Set.subset_union_right
    fun _ t ⟨hwf₂, hfr₂, hr₂, hsl₂, hfm₂⟩ hmod₂ =>
      ⟨hwf₂, hfr₂.trans hfr₁, hr₂,
        fun slot hs hm => (hsl₂ slot hs (by omega)).trans (hsl₁ slot hs hm),
        shIns₁, shMap₁, slSh₁, hins_le,
        bktMeta_mod_preserves_btree hfr₁ hv hb hshRole_lt hmod₂ hsl₂ hrep₁, hv₁, hsmap₁,
        fun b' hb' r' hr' hne sl₂ hrep₂ => bktMeta_mod_preserves_btree hfr₁ hv hb' hr' hmod₂ hsl₂
          (hbt_o₁ b' hb' r' hr' hne sl₂ hrep₂),
        by rw [hfm₂, hfm₁]⟩

private theorem fastShadowBodyTail_seq
    {w pBase b shPos cnt fp nCap cRole shRole shIns lkHit lkLoc : ℕ}
    {s₀ : Memory.State} {S : Set ℕ} {Q : Unit → Memory.State → Prop}
    (hfr : pBase + 0 < s₀.frontier) (h0 : s₀.mem (pBase + 0) = nCap)
    (hrl12 : Memory.FramedTriple w s₀ (fastReadBktLaneProg (pBase, (b, 12))) 7 ∅
      fun r t => r = cRole ∧ t = s₀)
    (hlk : Memory.FramedTriple w s₀ (fastBTreeLookupProg ⟨pBase, b, cRole, fp⟩) 277 ∅
      fun r t => r = (lkHit, lkLoc) ∧ t = s₀)
    (hsr : Memory.FramedTriple w s₀ (shadowRoleProg cRole) 0 ∅ fun r t => r = shRole ∧ t = s₀)
    (hrl14 : Memory.FramedTriple w s₀ (fastReadBktLaneProg (pBase, (b, 14))) 7 ∅
      fun r t => r = shIns ∧ t = s₀)
    (htail : Memory.FramedTriple w s₀
      (do
        let shIns' ←
          if lkHit = 1 ∧ lkLoc = shPos ∧ shIns < nCap then do
            fastBTreeInsertProg ⟨pBase, b, shRole, fp, shPos⟩
            pure (shIns + 1)
          else
            pure shIns
        if shPos + 1 < cnt ∧ cnt ≤ nCap then do
          fastWriteBktLaneProg ⟨pBase, b, 14, shIns'⟩
          fastWriteBktLaneProg ⟨pBase, b, 15, shPos + 2⟩
        else
          fastCommitShadowProg ⟨pBase, b, shRole, shIns'⟩) 2483 S Q) :
    Memory.FramedTriple w s₀
      (fastShadowBodyTailProg ⟨pBase, b, shPos, cnt, fp⟩) 2775 S Q := by
  unfold fastShadowBodyTailProg
  dsimp only
  refine Memory.FramedTriple.read_bind (c := 2774) hfr ?_
  rw [h0]
  refine Memory.FramedTriple.call_eq (c₂ := 2767) hrl12 (Set.empty_subset _) ?_
  refine Memory.FramedTriple.call_eq (c₂ := 2490) hlk (Set.empty_subset _) ?_
  refine Memory.FramedTriple.call_eq (c₂ := 2490) hsr (Set.empty_subset _) ?_
  refine Memory.FramedTriple.call_eq (c₂ := 2483) hrl14 (Set.empty_subset _) ?_
  exact htail

private theorem fastShadowBodyTail_tail_ft (hwf : Memory.WellFormed w s₀)
    (hv : fl.Valid w s₀.frontier) (hr : FastLayoutReady w fl s₀)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hb : b < numBucketsWhp fl.N) (hsc : (extractFastMeta fl s₀.mem).shadowCode b ≠ 0)
    (hcnt_le : bp.bktCount b ≤ fl.N) (u : Fin fl.U)
    (hu_val : fastKeyAt fl bp θ_bkt s₀.mem b ((extractFastMeta fl s₀.mem).shadowCode b - 1) =
      u.val)
    {lkHit lkLoc : ℕ}
    (hlk_iff : (lkHit = 1 ∧ lkLoc = (extractFastMeta fl s₀.mem).shadowCode b - 1) ↔
      mapBTree b (fpHash fl.c fl.U fl.N θ_fp
        ⟨(extractFastMeta fl s₀.mem).bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u) =
        some ((extractFastMeta fl s₀.mem).shadowCode b - 1)) :
    let fm := extractFastMeta fl s₀.mem
    let shPos := fm.shadowCode b - 1
    let shRole := shadowRoleOf (fm.curRole b)
    let fp_u := fpHash fl.c fl.U fl.N θ_fp ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u
    Memory.FramedTriple w s₀
      (do
        let shIns₁ ←
          if lkHit = 1 ∧ lkLoc = shPos ∧ fm.shadowIns b < fl.N then do
            fastBTreeInsertProg ⟨fl.pBase, b, shRole, fp_u, shPos⟩
            pure (fm.shadowIns b + 1)
          else
            pure (fm.shadowIns b)
        if shPos + 1 < bp.bktCount b ∧ bp.bktCount b ≤ fl.N then do
          fastWriteBktLaneProg ⟨fl.pBase, b, 14, shIns₁⟩
          fastWriteBktLaneProg ⟨fl.pBase, b, 15, shPos + 2⟩
        else
          fastCommitShadowProg ⟨fl.pBase, b, shRole, shIns₁⟩) 2483
      ((fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg)
      fun _ t => ShadowBodyOut fl bp w b shPos mapBTree s₀ t := by
  dsimp only
  have hs_inv := htiers.shadow b hb hsc
  have hsh_lt := hs_inv.shPos_lt
  have hwork := hs_inv.work_le
  obtain ⟨slSh, shMap, hrep_sh, hv_sh, hsh_eq⟩ := hs_inv.slice_refines
  have hrem := Nat.sub_pos_of_lt hsh_lt
  have h5 := Nat.le_mul_of_pos_right 5 hrem
  have h8 := eight_slabScale_le_N hv
  have h45 := (Nat.add_le_add_left h5 _).trans hwork
  have hshIns_N : (extractFastMeta fl s₀.mem).shadowIns b < fl.N := by omega
  have hsmap := shMap_step_eq (htiers.bt_tier b hb).sound u hu_val hsh_eq _ rfl
  have hshRole_lt := (shadowRoleOf_lt_and_ne ((extractFastMeta fl s₀.mem).curRole b)).1
  by_cases hhit : mapBTree b (fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl s₀.mem).bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u) =
      some ((extractFastMeta fl s₀.mem).shadowCode b - 1)
  · obtain ⟨hlk1, hlk2⟩ := hlk_iff.mpr hhit
    rw [ite_eq_left ⟨hlk1, hlk2, hshIns_N⟩]
    have hval_lt : (extractFastMeta fl s₀.mem).shadowCode b - 1 < 2 ^ valLaneBitsWhp fl.N := by
      rw [two_pow_valLaneBitsWhp]
      have := hinv.bkt_le_capMax b hb
      unfold capMaxWhp at this
      omega
    have hbi := fastBTreeInsertProg_framedTriple
      (args := ⟨fl.pBase, b, shadowRoleOf ((extractFastMeta fl s₀.mem).curRole b),
        fpHash fl.c fl.U fl.N θ_fp
          ⟨(extractFastMeta fl s₀.mem).bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u,
        (extractFastMeta fl s₀.mem).shadowCode b - 1⟩)
      hwf hr rfl hb hshRole_lt (by omega) hrep_sh hv_sh (fpHash_lt fl.c fl.U fl.N θ_fp _ u)
      hval_lt
    refine Memory.FramedTriple.call hbi (c₂ := 42) Set.subset_union_left
      fun _ s₁ h₁ hmod₁ => ?_
    obtain ⟨hwf₁, hfr₁, hr₁, hrep₁, hv₁, hbt_o₁, hsl₁⟩ := h₁
    dsimp only at hsl₁ hrep₁ hv₁ hbt_o₁
    exact fastShadowBodyTail_write_ft hv hb hcnt_le hfr₁ hwf₁ hr₁
      (extractFastMeta_congr_bt hv hshRole_lt hmod₁ hsl₁) le_rfl (by omega)
      (fun slot hs hm => hsl₁ slot hs (by omega) (by omega)) hrep₁ hv₁
      (fun fp' => by simpa only [hhit, ↓reduceIte] using hsmap fp') hbt_o₁
  · rw [ite_eq_right fun h => hhit (hlk_iff.mp ⟨h.1, h.2.1⟩)]
    exact (fastShadowBodyTail_write_ft hv hb hcnt_le rfl hwf hr rfl (Nat.le_succ _) hshIns_N.le
      (fun _ _ _ => rfl) hrep_sh hv_sh
      (fun fp' => by simpa only [hhit, ↓reduceIte] using hsmap fp')
      fun _ _ _ _ _ _ h => h).mono (by omega) fun _ _ h => h

private theorem fastShadowBodyTailProg_framedTriple (hwf : Memory.WellFormed w s₀)
    (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hb : b < numBucketsWhp fl.N) (hsc : (extractFastMeta fl s₀.mem).shadowCode b ≠ 0)
    (u : Fin fl.U)
    (hu_val : fastKeyAt fl bp θ_bkt s₀.mem b ((extractFastMeta fl s₀.mem).shadowCode b - 1) =
      u.val) :
    let fm := extractFastMeta fl s₀.mem
    let shPos := fm.shadowCode b - 1
    let shRole := shadowRoleOf (fm.curRole b)
    let fp_u := fpHash fl.c fl.U fl.N θ_fp ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u
    Memory.FramedTriple w s₀
      (fastShadowBodyTailProg ⟨fl.pBase, b, shPos, bp.bktCount b, fp_u⟩) 2775
      ((fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg)
      fun _ t => ShadowBodyOut fl bp w b shPos mapBTree s₀ t := by
  dsimp only
  have hr := hinv.ready hv rfl
  have hcr_lt := (hinv.bkt_meta_bounds b hb).curRole_lt
  obtain ⟨sl, hrep_sl, hv_sl⟩ := (htiers.bt_tier b hb).slice
  have hcnt_le : bp.bktCount b ≤ fl.N := (hinv.bkt_le_capMax b hb).trans (capMax_le_N hv)
  have h0 : s₀.mem (fl.pBase + 0) = fl.N := hinv.param_table 0 (by decide)
  have h12 : readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s₀.mem
      (16 * b + 12) = (extractFastMeta fl s₀.mem).curRole b := by
    simp only [extractFastMeta, hb, ↓reduceIte]
  have h14 : readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s₀.mem
      (16 * b + 14) = (extractFastMeta fl s₀.mem).shadowIns b := by
    simp only [extractFastMeta, hb, ↓reduceIte]
  have hrl12 := fastReadBktLaneProg_framedTriple hr hb (by decide : 12 < 16)
  rw [h12] at hrl12
  have hsr := shadowRoleProg_ft (w := w) (r := (extractFastMeta fl s₀.mem).curRole b) (s := s₀)
  have hrl14 := fastReadBktLaneProg_framedTriple hr hb (by decide : 14 < 16)
  rw [h14] at hrl14
  have hlk := fastBTreeLookupProg_framedTriple
    (args := ⟨fl.pBase, b, (extractFastMeta fl s₀.mem).curRole b, fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl s₀.mem).bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u⟩)
    hr rfl hb hcr_lt (hinv.bkt_meta_bounds b hb).curIns_le hrep_sl hv_sl
    (fpHash_lt fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl s₀.mem).bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u)
  have hfr := hv.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hv.meta_frontier)
  cases hmap : mapBTree b (fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl s₀.mem).bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u) with
  | none =>
    rw [hmap] at hlk
    exact fastShadowBodyTail_seq (by omega) h0 hrl12 hlk hsr hrl14
      (fastShadowBodyTail_tail_ft hwf hv hr hinv htiers hb hsc hcnt_le u hu_val
        (by simp only [hmap, Nat.zero_ne_one, false_and, reduceCtorEq]))
  | some v =>
    rw [hmap] at hlk
    exact fastShadowBodyTail_seq (by omega) h0 hrl12 hlk hsr hrl14
      (fastShadowBodyTail_tail_ft hwf hv hr hinv htiers hb hsc hcnt_le u hu_val
        (by simp only [hmap, Option.some.injEq, true_and]))

private theorem fastShadowBody_eval_setup (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hb : b < numBucketsWhp fl.N) {shPos : ℕ} (hsh_lt : shPos < bp.bktCount b) :
    let qv := fl.sysL.bpPairAt bp s₀.mem b shPos
    let salt_fin : Fin (sMaxWhp fl.c fl.N) :=
      ⟨(extractFastMeta fl s₀.mem).bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩
    ∃ u : Fin fl.U,
      u.val = fastKeyAt fl bp θ_bkt s₀.mem b shPos ∧ qv.1 < 2 ^ quotBitsWhp fl.U fl.N ∧
      (Memory.spec 0).clientResult s₀ (fastBpReadAtProg (fl.pBase, (b, shPos))) = qv ∧
      (Memory.spec 0).clientState s₀ (fastBpReadAtProg (fl.pBase, (b, shPos))) = s₀ ∧
      (Memory.spec 0).clientResult s₀ (fastFeistelReconProg (fl.pBase, (b, qv.1))) = u.val ∧
      (Memory.spec 0).clientState s₀ (fastFeistelReconProg (fl.pBase, (b, qv.1))) = s₀ ∧
      (Memory.spec 0).clientResult s₀ (fastReadBktLaneProg (fl.pBase, (b, 5))) = salt_fin.val ∧
      (Memory.spec 0).clientState s₀ (fastReadBktLaneProg (fl.pBase, (b, 5))) = s₀ ∧
      (Memory.spec 0).clientResult s₀ (fastFpHashProg (fl.pBase, (salt_fin.val, u.val))) =
        fpHash fl.c fl.U fl.N θ_fp salt_fin u ∧
      (Memory.spec 0).clientState s₀ (fastFpHashProg (fl.pBase, (salt_fin.val, u.val))) = s₀ := by
  dsimp only
  have hr := hinv.ready hv rfl
  obtain ⟨u, _, hu_val, _, _, hq_u, _⟩ := hinv.bktSlot_refines hb hsh_lt
  have hq_lt : (fl.sysL.bpPairAt bp s₀.mem b shPos).1 < 2 ^ quotBitsWhp fl.U fl.N :=
    hq_u ▸ keyQuotient_lt_two_pow_quotBitsWhp hv.N_le_U u
  obtain ⟨_, _, hr1, hs1, -, -, h1_r, h1_s⟩ :=
    (fastBpReadAtProg_framedTriple hr hinv.bp_inv hb hsh_lt).exists_eq
  obtain ⟨_, _, hr2, hs2, -, -, h2_r, h2_s⟩ :=
    (fastFeistelReconProg_framedTriple hr hq_lt hinv.seed_bkt
      (bkt := b) (q_val := (fl.sysL.bpPairAt bp s₀.mem b shPos).1)).exists_eq
  obtain ⟨h3_r, h3_s⟩ := readBktLane_client hr hb (by decide : 5 < 16)
  have hs5 : (Memory.spec 0).clientResult s₀ (fastReadBktLaneProg (fl.pBase, (b, 5))) =
      (extractFastMeta fl s₀.mem).bktSalt b := by
    simpa only [extractFastMeta, hb, ↓reduceIte] using h3_r
  obtain ⟨_, _, hr4, hs4, -, -, h4_r, h4_s⟩ :=
    (fastFpHashProg_framedTriple hr hinv.seed_fp
      ⟨(extractFastMeta fl s₀.mem).bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u).exists_eq
  exact ⟨u, hu_val, hq_lt, hr1.trans h1_r, hs1.trans h1_s,
    hr2.trans (h2_r.trans hu_val.symm), hs2.trans h2_s, hs5, h3_s, hr4.trans h4_r, hs4.trans h4_s⟩

end ShadowStepCtx

/-- Worst-case Word-RAM step bound for `fastShadowStepProg` as a function of `c`. -/
@[expose] def fastShadowStepCost (c : ℕ) : ℕ :=
  2901 + 4 * dTabWhp c * (cTabWhp c + 2)

/-- Deamortized single-item shadow-compaction step on bucket `b` addressed via `pBase`
(`cost ≤ fastShadowStepCost c`, `¬ReadsWidth`). -/
def fastShadowStepProg : ℕ × ℕ → Memory.Prog Unit
  | (pBase, b) => do
    let M ← Memory.read (pBase + 11)
    if b < M then do
      let sc ← fastReadBktLaneProg (pBase, (b, 15))
      if sc ≠ 0 then do
        let cnt ← fastReadBktCntProg (pBase, b)
        let nCap ← Memory.read (pBase + 0)
        if sc - 1 < cnt ∧ cnt ≤ nCap then do
          let (qv, _) ← fastBpReadAtProg (pBase, (b, sc - 1))
          let u_val ← fastFeistelReconProg (pBase, (b, qv))
          let salt ← fastReadBktLaneProg (pBase, (b, 5))
          let fp ← fastFpHashProg (pBase, (salt, u_val))
          fastShadowBodyTailProg ⟨pBase, b, sc - 1, cnt, fp⟩
        else
          pure ()
      else
        pure ()
    else
      pure ()

/-- Parameter-free Word-RAM safety precondition for `fastShadowStepProg` and
`fastShadowSteps8Prog`: a valid `FastEpochLayout` at `pBase` satisfying `FastEpochInvGen`. -/
@[expose] def FastShadowStepPre (w : ℕ) : ℕ × ℕ → Memory.State → Prop
  | (pBase, _), s =>
    ∃ (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
      (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
      (s_abs : Fin fl.U → Option (Fin fl.V)),
      fl.pBase = pBase ∧ fl.Valid w s.frontier ∧
      FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs

/-- Postcondition preserved across `fastShadowStepProg` and `fastShadowSteps8Prog`, recording
`FastEpochInvGen`, unchanged frontier, preserved lower-6 bucket slots (`BktSlotsPres fl 6`),
unchanged global scalars and non-`b` buckets, and updated shadow slack (`k'`). -/
@[expose] def FastShadowPost (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (slack b k' : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (s₀ t : Memory.State) : Prop :=
  let fm := extractFastMeta fl s₀.mem
  let fm' := extractFastMeta fl t.mem
  t.frontier = s₀.frontier ∧ FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs ∧
  BktSlotsPres fl 6 s₀.mem t.mem ∧
  fm'.curBufRole = fm.curBufRole ∧ fm'.subStep = fm.subStep ∧ fm'.drainPos = fm.drainPos ∧
  fm'.tryAct = fm.tryAct ∧ fm'.tryBkt = fm.tryBkt ∧ fm'.trySalt = fm.trySalt ∧
  fm'.tryPos = fm.tryPos ∧ fm'.tryIns = fm.tryIns ∧ fm'.bktSalt = fm.bktSalt ∧
  (∀ b' ≠ b, fm'.curRole b' = fm.curRole b' ∧ fm'.curIns b' = fm.curIns b' ∧
    fm'.shadowIns b' = fm.shadowIns b' ∧ fm'.shadowCode b' = fm.shadowCode b') ∧
  (fm'.shadowCode b ≠ 0 →
    fm'.curRole b = fm.curRole b ∧
    4 * fm'.shadowIns b + 5 * (bp.bktCount b - (fm'.shadowCode b - 1)) + k' ≤
      20 * slabScale fl.N ^ 12 ∧
    8 * (fm'.curIns b - 6 * slabScale fl.N ^ 12) +
      (bp.bktCount b - (fm'.shadowCode b - 1)) + k' ≤ 4 * slabScale fl.N ^ 12)

private theorem shadowScalarsPres_of_step {fl : FastEpochLayout} {b si sc : ℕ} {m₀ m₁ : ℕ → ℕ}
    (h : extractFastMeta fl m₁ =
      { extractFastMeta fl m₀ with
        shadowIns := Function.update (extractFastMeta fl m₀).shadowIns b si
        shadowCode := Function.update (extractFastMeta fl m₀).shadowCode b sc }) :
    ShadowScalarsPres fl b m₀ m₁ := by
  refine shadowScalarsPres_of_bktUpd
    (cr := (extractFastMeta fl m₀).curRole b) (ci := (extractFastMeta fl m₀).curIns b)
    (si := si) (sc := sc) ?_
  rw [h]
  simp only [Function.update_eq_self]

/-- `FastEpochInvGen` and slack-accounting preservation bridge for a non-committing
shadow-compaction step (`shadowCode b` advancing from `shPos + 1` to `shPos + 2`). -/
theorem FastEpochInvGen.of_shadowStep {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack b k shIns₁ : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s t : Memory.State} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree : ℕ → ℕ → Option ℕ} {shMap₁ : ℕ → Option ℕ} {slSh₁ : BTreeSlice}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hb : b < numBucketsWhp fl.N) (hsc : (extractFastMeta fl s.mem).shadowCode b ≠ 0)
    (hadv : (extractFastMeta fl s.mem).shadowCode b - 1 + 1 < bp.bktCount b)
    (hmod : Memory.Modifies
      ((fl.btL.toSliceRef b (shadowRoleOf ((extractFastMeta fl s.mem).curRole b))).ownedSet
        fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg) s t)
    (hslots : BktSlotsPres fl 6 s.mem t.mem)
    (hfm : extractFastMeta fl t.mem =
      { extractFastMeta fl s.mem with
        shadowIns := Function.update (extractFastMeta fl s.mem).shadowIns b shIns₁
        shadowCode := Function.update (extractFastMeta fl s.mem).shadowCode b
          ((extractFastMeta fl s.mem).shadowCode b - 1 + 2) })
    (hbt_other : BtOtherPres fl b (shadowRoleOf ((extractFastMeta fl s.mem).curRole b)) s.mem t.mem)
    (hsh_rep : (fl.btL.toSliceRef b (shadowRoleOf ((extractFastMeta fl s.mem).curRole b))).MemRep
      fl.btL.nSlice slSh₁ t.mem)
    (hsh_valid : ValidWhpSlice fl.N shIns₁ slSh₁ shMap₁)
    (hsh_eq : ∀ fp', shMap₁ fp' =
      match mapBTree b fp' with
      | some loc => if loc < (extractFastMeta fl s.mem).shadowCode b - 1 + 1 then some loc else none
      | none => none)
    (hins_le : shIns₁ ≤ (extractFastMeta fl s.mem).shadowIns b + 1)
    (hslack1 : 4 * (extractFastMeta fl s.mem).shadowIns b +
      5 * (bp.bktCount b - ((extractFastMeta fl s.mem).shadowCode b - 1)) + k ≤
      20 * slabScale fl.N ^ 12)
    (hslack2 : 8 * ((extractFastMeta fl s.mem).curIns b - 6 * slabScale fl.N ^ 12) +
      (bp.bktCount b - ((extractFastMeta fl s.mem).shadowCode b - 1)) + k ≤
      4 * slabScale fl.N ^ 12) :
    FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs ∧
    4 * (extractFastMeta fl t.mem).shadowIns b +
      5 * (bp.bktCount b - ((extractFastMeta fl t.mem).shadowCode b - 1)) + (k + 1) ≤
      20 * slabScale fl.N ^ 12 ∧
    8 * ((extractFastMeta fl t.mem).curIns b - 6 * slabScale fl.N ^ 12) +
      (bp.bktCount b - ((extractFastMeta fl t.mem).shadowCode b - 1)) + (k + 1) ≤
      4 * slabScale fl.N ^ 12 := by
  have hs_inv := htiers.shadow b hb hsc
  have hnot_try := hs_inv.not_try
  have hnot_try' : ¬((extractFastMeta fl s.mem).tryAct = 1 ∧
      (extractFastMeta fl s.mem).tryBkt = b) := by
    simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hnot_try
  have hbm_in := hinv.bkt_meta_bounds b hb
  have hshRole_lt_ne := shadowRoleOf_lt_and_ne ((extractFastMeta fl s.mem).curRole b)
  obtain ⟨sl, hrep_sl, hv_sl⟩ := (htiers.bt_tier b hb).slice
  have hsi' : (extractFastMeta fl t.mem).shadowIns b = shIns₁ := by
    simp only [hfm, Function.update_self]
  have hsc' : (extractFastMeta fl t.mem).shadowCode b =
      (extractFastMeta fl s.mem).shadowCode b - 1 + 2 := by
    simp only [hfm, Function.update_self]
  have hcr' : (extractFastMeta fl t.mem).curRole b = (extractFastMeta fl s.mem).curRole b :=
    congrArg (·.curRole b) hfm
  have hci' : (extractFastMeta fl t.mem).curIns b = (extractFastMeta fl s.mem).curIns b :=
    congrArg (·.curIns b) hfm
  have hnot_try_t : ¬((extractFastMeta fl t.mem).tryAct = 1 ∧
      (extractFastMeta fl t.mem).tryBkt = b) := by
    rw [hfm]
    exact hnot_try
  have hsub : bp.bktCount b - ((extractFastMeta fl s.mem).shadowCode b - 1) =
      bp.bktCount b - ((extractFastMeta fl t.mem).shadowCode b - 1) + 1 := by omega
  rw [hsub, Nat.mul_add] at hslack1
  rw [hsub] at hslack2
  exact ⟨shadow_tiers_preserve hv hinv htiers hnot_try' hmod
      (fun slot hs hl => hslots slot hs (Nat.lt_trans hl (by decide)))
      (shadowScalarsPres_of_step hfm) hbt_other
      ⟨hfm ▸ hbm_in.bktSalt_lt, hcr'.symm ▸ hbm_in.curRole_lt, hci'.symm ▸ hbm_in.curIns_le,
        fun h0 => absurd h0 (by omega)⟩
      ⟨sl, hcr'.symm ▸ hbt_other b hb _ hbm_in.curRole_lt (Or.inr hshRole_lt_ne.2.symm) sl hrep_sl,
        hci'.symm ▸ hv_sl⟩
      fun _ => ⟨by omega, hnot_try_t, by omega, by omega,
        ⟨slSh₁, shMap₁, hcr'.symm ▸ hsh_rep, hsi'.symm ▸ hsh_valid, fun fp' => by
          rw [hsc']
          exact hsh_eq fp'⟩⟩,
    by omega, by omega⟩

private theorem fastShadowStepProg_zero_framedTriple {fl : FastEpochLayout} {w b : ℕ}
    {s₀ : Memory.State} (hr : FastLayoutReady w fl s₀)
    (hzero : b < numBucketsWhp fl.N → (extractFastMeta fl s₀.mem).shadowCode b = 0) :
    Memory.FramedTriple w s₀ (fastShadowStepProg (fl.pBase, b)) 10 ∅ fun _ t => t = s₀ := by
  have h11 : s₀.mem (fl.pBase + 11) = numBucketsWhp fl.N := hr.2.1 11 (by decide)
  have hfr := hr.1.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hr.1.meta_frontier)
  have h11_fit : Fits w (fl.pBase + 11) := hr.1.fits_frontier.of_le (by omega)
  unfold fastShadowStepProg
  dsimp only
  by_cases hb : b < numBucketsWhp fl.N
  · have h15 : readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s₀.mem
        (16 * b + 15) = 0 := by simpa only [extractFastMeta, hb, ↓reduceIte] using hzero hb
    have hne : ¬((0 : ℕ) ≠ 0) := fun h => h rfl
    have hrl15 := fastReadBktLaneProg_framedTriple hr hb (by decide : 15 < 16)
    eapply Memory.FramedTriple.mono (Q := fun _ t => t = s₀)
    · framed_triple_step
      framed_triple_step [h11, eq_true hb]
      framed_triple_step
      framed_triple_step [h15, eq_false hne]
      exact Memory.FramedTriple.pure (c := 0) rfl
    · omega
    · exact fun _ _ h => h
  · eapply Memory.FramedTriple.mono (Q := fun _ t => t = s₀)
    · framed_triple_step
      framed_triple_step [h11, eq_false hb]
      exact Memory.FramedTriple.pure (c := 0) rfl
    · omega
    · exact fun _ _ h => h

private theorem fastShadowStep_finish_post {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack b k : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s₀ t : Memory.State} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree : ℕ → ℕ → Option ℕ}
    (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hb : b < numBucketsWhp fl.N) (hsc : (extractFastMeta fl s₀.mem).shadowCode b ≠ 0)
    (hsl_in : ShadowSlackOk fl bp b k s₀.mem)
    (hmod : Memory.Modifies
      ((fl.btL.toSliceRef b (shadowRoleOf ((extractFastMeta fl s₀.mem).curRole b))).ownedSet
        fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg) s₀ t)
    (hout : ShadowBodyOut fl bp w b ((extractFastMeta fl s₀.mem).shadowCode b - 1) mapBTree s₀ t) :
    Memory.WellFormed w t ∧
    FastShadowPost slackCur fl bp slack b (k + 1) θ_bkt θ_fp s_abs s₀ t := by
  obtain ⟨hwf', hfr', -, hsl', shIns₁, shMap₁, slSh₁, hins_le, hsh_rep, hsh_valid, hsh_eq,
    hbt_o, hfm'⟩ := hout
  obtain ⟨hsl_in1, hsl_in2⟩ := hsl_in hsc
  refine ⟨hwf', ?_⟩
  by_cases hadv : (extractFastMeta fl s₀.mem).shadowCode b - 1 + 1 < bp.bktCount b
  · simp only [extractFastMetaStep, ite_eq_left hadv] at hfm'
    obtain ⟨hinv', hs1', hs2'⟩ := FastEpochInvGen.of_shadowStep hv hinv htiers hb hsc hadv
      hmod hsl' hfm' hbt_o hsh_rep hsh_valid hsh_eq hins_le hsl_in1 hsl_in2
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hne⟩ := shadowScalarsPres_of_step hfm'
    exact ⟨hfr', hinv', hsl', h1, h2, h3, h4, h5, h6, h7, h8, h9, hne,
      fun _ => ⟨hfm' ▸ rfl, hs1', hs2'⟩⟩
  · simp only [extractFastMetaStep, ite_eq_right hadv] at hfm'
    have hs_inv := htiers.shadow b hb hsc
    have hnot_try := hs_inv.not_try
    have hsh_lt := hs_inv.shPos_lt
    have hrem1 : bp.bktCount b - ((extractFastMeta fl s₀.mem).shadowCode b - 1) = 1 := by omega
    rw [hrem1] at hsl_in1
    have hinv' := FastEpochInvGen.of_commitShadow hv hinv htiers hb hmod
      (fun slot hs hl => hsl' slot hs (Nat.lt_trans hl (by decide))) hfm' hbt_o
      ⟨slSh₁, hsh_rep, (funext fun fp' => by
        rw [hsh_eq fp']
        cases hm' : mapBTree b fp' with
        | none => rfl
        | some _ => exact ite_eq_left (((htiers.bt_tier b hb).sound fp' _ hm').1.trans_le
            (Nat.not_lt.mp hadv)) :
        shMap₁ = mapBTree b) ▸ hsh_valid⟩
      (by simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hnot_try) (by
        have : 0 < slabScale fl.N ^ 12 :=
          pow_pos (lt_of_lt_of_le (by decide) (two_le_slabScale fl.N)) 12
        omega)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hne⟩ := shadowScalarsPres_of_bktUpd hfm'
    exact ⟨hfr', hinv', hsl', h1, h2, h3, h4, h5, h6, h7, h8, h9, hne,
      fun hnz => absurd (by
        rw [hfm']
        dsimp only
        rw [Function.update_self] : (extractFastMeta fl t.mem).shadowCode b = 0) hnz⟩

/-- `Memory.FramedTriple` specification for `fastShadowStepProg` (`cost ≤ fastShadowStepCost fl.c`,
`S = (fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg`). -/
theorem fastShadowStepProg_framedTriple {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack b k : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hb : b < numBucketsWhp fl.N)
    (hslack_in : (extractFastMeta fl s₀.mem).shadowCode b ≠ 0 →
      let fm := extractFastMeta fl s₀.mem
      4 * fm.shadowIns b + 5 * (bp.bktCount b - (fm.shadowCode b - 1)) + k ≤
        20 * slabScale fl.N ^ 12 ∧
      8 * (fm.curIns b - 6 * slabScale fl.N ^ 12) + (bp.bktCount b - (fm.shadowCode b - 1)) + k ≤
        4 * slabScale fl.N ^ 12) :
    let shRole := shadowRoleOf ((extractFastMeta fl s₀.mem).curRole b)
    Memory.FramedTriple w s₀ (fastShadowStepProg (fl.pBase, b)) (fastShadowStepCost fl.c)
      ((fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg) fun _ t =>
        Memory.WellFormed w t ∧
        FastShadowPost slackCur fl bp slack b (k + 1) θ_bkt θ_fp s_abs s₀ t := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  by_cases hsc : fm.shadowCode b = 0
  · exact ((fastShadowStepProg_zero_framedTriple (hinv.ready hv rfl) (fun _ => hsc)).frame_mono
      (Set.empty_subset _)).mono (by
        unfold fastShadowStepCost
        omega) fun _ t ht => by
      subst ht
      exact ⟨hwf, rfl, hinv, fun _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun hnz => absurd hsc hnz⟩
  · have hr := hinv.ready hv rfl
    have h11 : s₀.mem (fl.pBase + 11) = numBucketsWhp fl.N := hinv.param_table 11 (by decide)
    have h0 : s₀.mem (fl.pBase + 0) = fl.N := hinv.param_table 0 (by decide)
    have h15 : readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
        s₀.mem (16 * b + 15) = fm.shadowCode b := by simp only [fm, extractFastMeta, hb, ↓reduceIte]
    have h5 : readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
        s₀.mem (16 * b + 5) = fm.bktSalt b := by simp only [fm, extractFastMeta, hb, ↓reduceIte]
    have hfr := hv.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hv.meta_frontier)
    obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
    have hsh_lt := (htiers.shadow b hb hsc).shPos_lt
    have hcnt_le : bp.bktCount b ≤ fl.N := (hinv.bkt_le_capMax b hb).trans (capMax_le_N hv)
    obtain ⟨u, hu_val, hq_lt, _, _, _, _, _, _, _, _⟩ := fastShadowBody_eval_setup hv hinv hb hsh_lt
    have hrl15 := fastReadBktLaneProg_framedTriple hr hb (by decide : 15 < 16)
    have hcnt := fastReadBktCntProg_framedTriple hr hinv.bp_inv.1 hb
    have hrp := fastBpReadAtProg_framedTriple hr hinv.bp_inv hb hsh_lt
    have hrc := fastFeistelReconProg_framedTriple hr hq_lt hinv.seed_bkt
      (bkt := b) (q_val := (fl.sysL.bpPairAt bp s₀.mem b (fm.shadowCode b - 1)).1)
    have hrl5 := fastReadBktLaneProg_framedTriple hr hb (by decide : 5 < 16)
    have hfp := fastFpHashProg_framedTriple hr hinv.seed_fp
      ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u
    have htl := fastShadowBodyTailProg_framedTriple hwf hv hinv htiers hb hsc u hu_val.symm
    have hcond : fm.shadowCode b - 1 < bp.bktCount b ∧ bp.bktCount b ≤ fl.N := ⟨hsh_lt, hcnt_le⟩
    unfold fastShadowStepProg
    dsimp only
    eapply Memory.FramedTriple.mono (Q := fun _ t => Memory.WellFormed w t ∧
      FastShadowPost slackCur fl bp slack b (k + 1) θ_bkt θ_fp s_abs s₀ t)
    · framed_triple_step
      framed_triple_step [h11, eq_true hb]
      framed_triple_step
      framed_triple_step [h15, eq_true hsc]
      framed_triple_step
      framed_triple_step
      framed_triple_step [h0, eq_true hcond]
      framed_triple_step
      framed_triple_step
      framed_triple_step
      framed_triple_step [h5, show feistelReconstruct (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
        b (fl.sysL.bpPairAt bp s₀.mem b (fm.shadowCode b - 1)).1 = u.val from hu_val.symm]
      framed_triple_step
      exact Memory.FramedTriple.weaken htl Set.Subset.rfl fun _ _ hout hmod =>
        fastShadowStep_finish_post hv hinv htiers hb hsc hslack_in hmod hout
    · unfold fastShadowStepCost
      simp only [Nat.mul_assoc]
      omega
    · exact fun _ _ h => h

private theorem fastShadowStepProg_pre {w : ℕ} {x : ℕ × ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h : FastShadowStepPre w x s) :
    Memory.WellFormed w ((Memory.spec 0).clientState s (fastShadowStepProg x)) ∧
    FastShadowStepPre w x ((Memory.spec 0).clientState s (fastShadowStepProg x)) := by
  rcases x with ⟨pBase, b⟩
  obtain ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
  by_cases hb : b < numBucketsWhp fl.N
  · obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
    obtain ⟨_, _, _, hs_eq, -, -, hwf', hfr', hinv', -⟩ := (fastShadowStepProg_framedTriple (k := 0)
      hwf hv hinv hb fun hsc => by
        have hs_sh := htiers.shadow b hb hsc
        exact ⟨by simpa only [Nat.add_zero] using hs_sh.work_le, hs_sh.cur_excess_le⟩).exists_eq
    exact ⟨hs_eq ▸ hwf', hs_eq ▸ ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl,
      hfr'.symm ▸ hv, hinv'⟩⟩
  · obtain ⟨_, _, _, hs_eq, -, -, hst⟩ :=
      (fastShadowStepProg_zero_framedTriple (hinv.ready hv rfl) (fun h => absurd h hb)).exists_eq
    exact (hs_eq.trans hst).symm ▸
      ⟨hwf, ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `fastShadowStepProg`. -/
theorem realizesBounded_fastShadowStep :
    RealizesBounded .exact fastShadowStepProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := Unit))
      FastShadowStepPre (fun _ _ => 0) := by
  have hrl := realizesBounded_fastReadBktLane
  have hbc := realizesBounded_fastReadBktCnt
  have hra := realizesBounded_fastBpReadAt
  have hrc := realizesBounded_fastFeistelRecon
  have hfp := realizesBounded_fastFpHash
  have htl := realizesBounded_fastShadowBodyTail
  realize
  all_goals
    rcases d with ⟨pBase, b⟩
    obtain ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
    dsimp only at *
    have hr := hinv.ready hv rfl
    have h11 : s.mem (fl.pBase + 11) = numBucketsWhp fl.N := hinv.param_table 11 (by decide)
    have h0 : s.mem fl.pBase = fl.N := by
      simpa only [Nat.add_zero, FastEpochLayout.paramWord] using hinv.param_table 0 (by decide)
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, h11] at *
    first
    | exact hmem.fits_of_lt_frontier (lt_of_lt_of_le (by omega)
        (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2)
    | exact ⟨fl, rfl, hr⟩
    | (have hb : b < numBucketsWhp fl.N := by assumption
       obtain ⟨hl_r, hl_st⟩ := readBktLane_client hr hb (by decide : 15 < 16)
       have h15 : (Memory.spec 0).clientResult s (fastReadBktLaneProg (fl.pBase, (b, 15))) =
           (extractFastMeta fl s.mem).shadowCode b := by
         simpa only [extractFastMeta, hb, ↓reduceIte] using hl_r
       simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hl_st h15
       obtain ⟨hbp_rep, hbp_bal, -⟩ := hinv.bp_inv
       simp only [hl_st, h15] at *
       first
       | exact ⟨fl, bp, rfl, hr, hbp_rep, hbp_bal.core, hb⟩
       | (have hsc : (extractFastMeta fl s.mem).shadowCode b ≠ 0 := by assumption
          obtain ⟨_, _, hr_cnt, hs_cnt, -, -, hcnt_r, hcnt_s⟩ :=
            (fastReadBktCntProg_framedTriple hr hbp_rep hb).exists_eq
          have hcnt_r' := hr_cnt.trans hcnt_r
          have hcnt_s' := hs_cnt.trans hcnt_s
          obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
          have hsh_lt := (htiers.shadow b hb hsc).shPos_lt
          obtain ⟨u, _, _, hr1, hs1, hr2, hs2, hr3, hs3, hr4, hs4⟩ :=
            fastShadowBody_eval_setup hv hinv hb hsh_lt
          simp only [StateTransitionSpec.clientState] at hcnt_s' hs1 hs2 hs3 hs4
          simp only [StateTransitionSpec.clientResult] at hcnt_r' hr1 hr2 hr3 hr4
          simp only [hcnt_s', hcnt_r', h0, hr1, hs1, hr2, hs2, hr3, hs3, hr4, hs4] at *
          first
          | omega
          | exact ⟨fl, bp, rfl, hr, hbp_rep, hbp_bal.core, hb, hsh_lt⟩
          | exact ⟨fl, rfl, hr⟩
          | exact ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv, hb, hsc,
              hsh_lt.trans_le (hinv.bkt_le_capMax b hb), fpHash_lt fl.c fl.U fl.N θ_fp _ _⟩))

private def fastShadowSteps2Prog : ℕ × ℕ → Memory.Prog Unit
  | x => do
    fastShadowStepProg x
    fastShadowStepProg x

private def fastShadowSteps4Prog : ℕ × ℕ → Memory.Prog Unit
  | x => do
    fastShadowSteps2Prog x
    fastShadowSteps2Prog x

/-- Batch of `8` consecutive shadow-compaction steps on bucket `b` addressed via `pBase`
(`cost ≤ 8 * fastShadowStepCost c`, `¬ReadsWidth`). -/
def fastShadowSteps8Prog : ℕ × ℕ → Memory.Prog Unit
  | x => do
    fastShadowSteps4Prog x
    fastShadowSteps4Prog x

private theorem double_shadow_zero_ft {p : ℕ × ℕ → Memory.Prog Unit} {c : ℕ}
    (hp0 : ∀ {w fl b s₀}, FastLayoutReady w fl s₀ →
      (b < numBucketsWhp fl.N → (extractFastMeta fl s₀.mem).shadowCode b = 0) →
      Memory.FramedTriple w s₀ (p (fl.pBase, b)) c ∅ fun _ t => t = s₀)
    {w fl b s₀} (hr : FastLayoutReady w fl s₀)
    (hzero : b < numBucketsWhp fl.N → (extractFastMeta fl s₀.mem).shadowCode b = 0) :
    Memory.FramedTriple w s₀ (do
      p (fl.pBase, b)
      p (fl.pBase, b)) (c + c) ∅ fun _ t => t = s₀ :=
  Memory.FramedTriple.bind_same (c₂ := c)
    ((hp0 hr hzero).mono le_rfl fun _ s₁ hs₁ => by
      subst hs₁
      exact hp0 hr hzero)

private theorem double_shadow_framedTriple (p : ℕ × ℕ → Memory.Prog Unit)
    {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState} {w slack b k c₀ c m : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State}
    (hp0 : ∀ {s}, FastLayoutReady w fl s →
      (b < numBucketsWhp fl.N → (extractFastMeta fl s.mem).shadowCode b = 0) →
      Memory.FramedTriple w s (p (fl.pBase, b)) c₀ ∅ fun _ t => t = s)
    (hp_step : ∀ {k' s}, Memory.WellFormed w s → fl.Valid w s.frontier →
      FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs → b < numBucketsWhp fl.N →
      ShadowSlackOk fl bp b k' s.mem →
      Memory.FramedTriple w s (p (fl.pBase, b)) c
        ((fl.btL.toSliceRef b (shadowRoleOf ((extractFastMeta fl s.mem).curRole b))).ownedSet
          fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg) fun _ t =>
          Memory.WellFormed w t ∧
          FastShadowPost slackCur fl bp slack b (k' + m) θ_bkt θ_fp s_abs s t)
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hb : b < numBucketsWhp fl.N) (hslack_in : ShadowSlackOk fl bp b k s₀.mem) (hc0 : c₀ ≤ c) :
    Memory.FramedTriple w s₀ (do
      p (fl.pBase, b)
      p (fl.pBase, b)) (c + c)
      ((fl.btL.toSliceRef b (shadowRoleOf ((extractFastMeta fl s₀.mem).curRole b))).ownedSet
        fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg) fun _ t =>
        Memory.WellFormed w t ∧
        FastShadowPost slackCur fl bp slack b (k + (m + m)) θ_bkt θ_fp s_abs s₀ t := by
  refine Memory.FramedTriple.bind_same (c₂ := c)
    ((hp_step hwf hv hinv hb hslack_in).mono le_rfl fun _ s₁ ⟨hwf₁, hpost₁⟩ => ?_)
  obtain ⟨hfr₁, hinv₁, hsl₁, e1, e2, e3, e4, e5, e6, e7, e8, e9, hne₁, hsurv₁⟩ := hpost₁
  have hv₁ : fl.Valid w s₁.frontier := hfr₁.symm ▸ hv
  by_cases hsc₁ : (extractFastMeta fl s₁.mem).shadowCode b = 0
  · exact (((hp0 (hinv₁.ready hv₁ rfl) (fun _ => hsc₁)).mono hc0 fun _ t ht => ht).frame_mono
      (Set.empty_subset _)).mono le_rfl fun _ t ht =>
        ht ▸ ⟨hwf₁, hfr₁, hinv₁, hsl₁, e1, e2, e3, e4, e5, e6, e7, e8, e9, hne₁,
          fun hnz => absurd hsc₁ hnz⟩
  · obtain ⟨hcr₁, hs1₁, hs2₁⟩ := hsurv₁ hsc₁
    rw [← hcr₁]
    exact (hp_step hwf₁ hv₁ hinv₁ hb (fun _ => ⟨hs1₁, hs2₁⟩)).mono le_rfl
      fun _ t ⟨hwf₂, hfr₂, hinv₂, hsl₂, f1, f2, f3, f4, f5, f6, f7, f8, f9, hne₂, hsurv₂⟩ =>
        ⟨hwf₂, hfr₂.trans hfr₁, hinv₂, fun slot hs hm => (hsl₂ slot hs hm).trans (hsl₁ slot hs hm),
          f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, f6.trans e6,
          f7.trans e7, f8.trans e8, f9.trans e9, fun b' hb_ne =>
            let ⟨b1, b2, b3, b4⟩ := hne₂ b' hb_ne
            let ⟨a1, a2, a3, a4⟩ := hne₁ b' hb_ne
            ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩,
          fun hnz => let ⟨hcr₂, g1, g2⟩ := hsurv₂ hnz
            ⟨hcr₂.trans hcr₁, by omega, by omega⟩⟩

private theorem fastShadowSteps2Prog_zero_ft {fl : FastEpochLayout} {w b : ℕ} {s₀ : Memory.State}
    (hr : FastLayoutReady w fl s₀)
    (hzero : b < numBucketsWhp fl.N → (extractFastMeta fl s₀.mem).shadowCode b = 0) :
    Memory.FramedTriple w s₀ (fastShadowSteps2Prog (fl.pBase, b)) 20 ∅ fun _ t => t = s₀ := by
  rw [fastShadowSteps2Prog]
  exact double_shadow_zero_ft fastShadowStepProg_zero_framedTriple hr hzero

private theorem fastShadowSteps4Prog_zero_ft {fl : FastEpochLayout} {w b : ℕ} {s₀ : Memory.State}
    (hr : FastLayoutReady w fl s₀)
    (hzero : b < numBucketsWhp fl.N → (extractFastMeta fl s₀.mem).shadowCode b = 0) :
    Memory.FramedTriple w s₀ (fastShadowSteps4Prog (fl.pBase, b)) 40 ∅ fun _ t => t = s₀ := by
  rw [fastShadowSteps4Prog]
  exact double_shadow_zero_ft fastShadowSteps2Prog_zero_ft hr hzero

private theorem fastShadowSteps8Prog_zero_ft {fl : FastEpochLayout} {w b : ℕ} {s₀ : Memory.State}
    (hr : FastLayoutReady w fl s₀)
    (hzero : b < numBucketsWhp fl.N → (extractFastMeta fl s₀.mem).shadowCode b = 0) :
    Memory.FramedTriple w s₀ (fastShadowSteps8Prog (fl.pBase, b)) 80 ∅ fun _ t => t = s₀ := by
  rw [fastShadowSteps8Prog]
  exact double_shadow_zero_ft fastShadowSteps4Prog_zero_ft hr hzero

private theorem fastShadowSteps2Prog_ft {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack b k : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hb : b < numBucketsWhp fl.N) (hslack_in : ShadowSlackOk fl bp b k s₀.mem) :
    let shRole := shadowRoleOf ((extractFastMeta fl s₀.mem).curRole b)
    Memory.FramedTriple w s₀ (fastShadowSteps2Prog (fl.pBase, b))
      (fastShadowStepCost fl.c + fastShadowStepCost fl.c)
      ((fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg) fun _ t =>
        Memory.WellFormed w t ∧
        FastShadowPost slackCur fl bp slack b (k + 2) θ_bkt θ_fp s_abs s₀ t := by
  rw [fastShadowSteps2Prog]
  exact double_shadow_framedTriple fastShadowStepProg (m := 1)
    (fun hr h => fastShadowStepProg_zero_framedTriple hr h)
    (fun hwf hv hinv hb hsl => fastShadowStepProg_framedTriple hwf hv hinv hb hsl)
    hwf hv hinv hb hslack_in (by
      unfold fastShadowStepCost
      omega)

private theorem fastShadowSteps4Prog_ft {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack b k : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hb : b < numBucketsWhp fl.N) (hslack_in : ShadowSlackOk fl bp b k s₀.mem) :
    let shRole := shadowRoleOf ((extractFastMeta fl s₀.mem).curRole b)
    Memory.FramedTriple w s₀ (fastShadowSteps4Prog (fl.pBase, b))
      ((fastShadowStepCost fl.c + fastShadowStepCost fl.c) +
        (fastShadowStepCost fl.c + fastShadowStepCost fl.c))
      ((fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg) fun _ t =>
        Memory.WellFormed w t ∧
        FastShadowPost slackCur fl bp slack b (k + 4) θ_bkt θ_fp s_abs s₀ t := by
  rw [fastShadowSteps4Prog]
  exact double_shadow_framedTriple fastShadowSteps2Prog (m := 2)
    (fun hr h => fastShadowSteps2Prog_zero_ft hr h)
    (fun hwf hv hinv hb hsl => fastShadowSteps2Prog_ft hwf hv hinv hb hsl)
    hwf hv hinv hb hslack_in (by
      unfold fastShadowStepCost
      omega)

/-- `Memory.FramedTriple` specification for `fastShadowSteps8Prog`
(`cost ≤ 8 * fastShadowStepCost fl.c`,
`S = (fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg`). -/
theorem fastShadowSteps8Prog_framedTriple {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack b k : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hb : b < numBucketsWhp fl.N)
    (hslack_in : (extractFastMeta fl s₀.mem).shadowCode b ≠ 0 →
      let fm := extractFastMeta fl s₀.mem
      4 * fm.shadowIns b + 5 * (bp.bktCount b - (fm.shadowCode b - 1)) + k ≤
        20 * slabScale fl.N ^ 12 ∧
      8 * (fm.curIns b - 6 * slabScale fl.N ^ 12) + (bp.bktCount b - (fm.shadowCode b - 1)) + k ≤
        4 * slabScale fl.N ^ 12) :
    let shRole := shadowRoleOf ((extractFastMeta fl s₀.mem).curRole b)
    Memory.FramedTriple w s₀ (fastShadowSteps8Prog (fl.pBase, b)) (8 * fastShadowStepCost fl.c)
      ((fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg) fun _ t =>
        Memory.WellFormed w t ∧
        FastShadowPost slackCur fl bp slack b (k + 8) θ_bkt θ_fp s_abs s₀ t := by
  rw [fastShadowSteps8Prog]
  exact (double_shadow_framedTriple fastShadowSteps4Prog (m := 4)
    (fun hr h => fastShadowSteps4Prog_zero_ft hr h)
    (fun hwf hv hinv hb hsl => fastShadowSteps4Prog_ft hwf hv hinv hb hsl)
    hwf hv hinv hb hslack_in (by
      unfold fastShadowStepCost
      omega)).mono (by omega) fun _ _ h => h

/-- Inactive-bucket (`shadowCode b = 0`) state-preservation equation for `fastShadowSteps8Prog`. -/
theorem fastShadowSteps8Prog_eq_of_shadowZero {fl : FastEpochLayout} {w b : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s)
    (hsc0 : (extractFastMeta fl s.mem).shadowCode b = 0) :
    (Memory.spec 0).clientState s (fastShadowSteps8Prog (fl.pBase, b)) = s := by
  obtain ⟨_, _, _, hs_eq, -, -, hst⟩ :=
    (fastShadowSteps8Prog_zero_ft hr (fun _ => hsc0)).exists_eq
  exact hs_eq.trans hst

private theorem realizesBounded_dup {p : ℕ × ℕ → Memory.Prog Unit}
    (hp : RealizesBounded .exact p
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := Unit))
      FastShadowStepPre (fun _ _ => 0))
    (hpre : ∀ {w x s}, Memory.WellFormed w s → FastShadowStepPre w x s →
      Memory.WellFormed w ((Memory.spec 0).clientState s (p x)) ∧
      FastShadowStepPre w x ((Memory.spec 0).clientState s (p x))) :
    RealizesBounded .exact (fun x => do
        p x
        p x)
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := Unit))
      FastShadowStepPre (fun _ _ => 0) := by
  realize
  all_goals
    first | exact h | exact (hpre hmem h).2

private theorem fastShadowSteps2Prog_pre {w : ℕ} {x : ℕ × ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h : FastShadowStepPre w x s) :
    Memory.WellFormed w ((Memory.spec 0).clientState s (fastShadowSteps2Prog x)) ∧
    FastShadowStepPre w x ((Memory.spec 0).clientState s (fastShadowSteps2Prog x)) := by
  have h1 := fastShadowStepProg_pre hwf h
  rw [fastShadowSteps2Prog, (Memory.spec 0).clientState_bind (fastShadowStepProg x)
    (fun _ => fastShadowStepProg x)]
  exact fastShadowStepProg_pre h1.1 h1.2

private theorem fastShadowSteps4Prog_pre {w : ℕ} {x : ℕ × ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h : FastShadowStepPre w x s) :
    Memory.WellFormed w ((Memory.spec 0).clientState s (fastShadowSteps4Prog x)) ∧
    FastShadowStepPre w x ((Memory.spec 0).clientState s (fastShadowSteps4Prog x)) := by
  have h1 := fastShadowSteps2Prog_pre hwf h
  rw [fastShadowSteps4Prog, (Memory.spec 0).clientState_bind (fastShadowSteps2Prog x)
    (fun _ => fastShadowSteps2Prog x)]
  exact fastShadowSteps2Prog_pre h1.1 h1.2

/-- Parameter-free `RealizesBounded .exact` certificate for `fastShadowSteps8Prog`. -/
theorem realizesBounded_fastShadowSteps8 :
    RealizesBounded .exact fastShadowSteps8Prog
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := Unit))
      FastShadowStepPre (fun _ _ => 0) :=
  realizesBounded_dup (realizesBounded_dup (realizesBounded_dup realizesBounded_fastShadowStep
    fastShadowStepProg_pre) fastShadowSteps2Prog_pre) fastShadowSteps4Prog_pre

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₀ : Memory.State),
      FastShadowStepPre w (fl.pBase, 0) s₀ ∧
      (Memory.spec 0).clientState s₀ (fastShadowSteps8Prog (fl.pBase, 0)) = s₀ := by
  obtain ⟨w, fl, bp, θ_bkt, θ_fp, s₀, hv, hinv, hge⟩ := FastEpochInv.exists_zero_witness
  have hb0 : 0 < numBucketsWhp fl.N := Nat.two_pow_pos _
  have hbm0 : readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
      s₀.mem 15 = 0 := by
    have hw_fl : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
    exact readPacked_eq_zero_of_zero_range hw_fl (by omega : 15 < 16 * numBucketsWhp fl.N)
      fun _ ha1 ha2 => hge _ ha1 (Nat.lt_of_lt_of_le ha2 (by wram_omega))
  have hsc0 : (extractFastMeta fl s₀.mem).shadowCode 0 = 0 := by
    simpa only [extractFastMeta, hb0, ↓reduceIte, Nat.mul_zero, Nat.zero_add] using hbm0
  exact ⟨w, fl, s₀, ⟨0, fl, bp, 0, θ_bkt, θ_fp, fun _ => none, rfl, hv, hinv⟩,
    fastShadowSteps8Prog_eq_of_shadowZero (hinv.ready hv rfl) hsc0⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
