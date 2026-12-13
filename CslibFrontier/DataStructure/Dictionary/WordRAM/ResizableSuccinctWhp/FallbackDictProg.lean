/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackBaseProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackDrainProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega

/-!
# Deterministic `1 · OPT` Fallback Pool Dictionary Operations (`FallbackDictProg`)

Implements and certifies the four public dictionary operations on `FallbackLayout`
(`fallbackMode = 1`, [BenderFarachColtonKuszmaulKuszmaul2024], Sections 4–6) atop
`FallbackBaseProg` and `FallbackDrainProg`:

1. **Named wire contexts and argument/result records (`FallbackOpCtx`, `FallbackKeyArgs`,
   `FallbackInsertArgs`, `FallbackQueryResult`, `FallbackPopAnyResult`):** structured
   `WordEncoding` wire types avoiding nested pair projections across register encodings.
2. **`fallbackQueryProg`:** Read-only lookup via `feistelSplitBoundedProg` and `fbScanProg`
   (`RealizesBounded .exact`, `¬ReadsWidth`, `clientState_fallbackQueryProg`, frame `∅`, returning
   `⟨0, 0⟩` on miss and `⟨1, v.val⟩` on hit,
   `cost ≤ 22 * fb.nSide + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 2`).
3. **`fallbackInsertProg`:** Hit overwrite via `slotIoWriteProg`, and miss insertion via
   `fbMaybePromoteProg`, `slotIoAppendProg`, `wrTailOwnerProg`, and `hdrBase` increment
   (`RealizesBounded .exact`, `¬ReadsWidth`, `frontier_fallbackInsertProg`, frame
   `fl.sysL.OwnsAddr`).
4. **`fallbackDeleteProg` & `fallbackPopAnyProg`:** Slot deletion and arbitrary-entry pop via
   `fbOwnerOfProg`, `slotIoReadProg`, `feistelReconBoundedProg`, and `fbDeleteSlotProg`
   (`RealizesBounded .exact`, `¬ReadsWidth`, `frontier_fallbackDeleteProg`,
   `frontier_fallbackPopAnyProg`, frame `fl.sysL.OwnsAddr`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackOpCtx`,
  `FallbackLayout.toCtx`, `FallbackKeyArgs`, `FallbackInsertArgs`, `FallbackQueryResult`,
  `FallbackPopAnyResult`: wire context, input arguments, and result records with `WordEncoding`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fallbackQueryProg`,
  `fallbackInsertProg`, `fallbackDeleteProg`, `fallbackPopAnyProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.clientState_fallbackQueryProg`,
  `realizesBounded_fallbackQuery`, `fallbackQueryProg_ctx_framedTriple`,
  `fallbackQueryProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.frontier_fallbackInsertProg`,
  `realizesBounded_fallbackInsert`, `fallbackInsertProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.frontier_fallbackDeleteProg`,
  `realizesBounded_fallbackDelete`, `fallbackDeleteProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.frontier_fallbackPopAnyProg`,
  `realizesBounded_fallbackPopAny`, `fallbackPopAnyProg_framedTriple`.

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
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.HashFamily.WordRAM

/-! ## Section 1: Wire Records and Shared Preservation Helpers -/

/-- Wire context pairing `FeistelHashLayout` (`9` words) and `BlockPoolSysLayout` (`27` words)
(`36` words total) for `FallbackPool` dictionary operations. -/
structure FallbackOpCtx where
  /-- Bucket Feistel double-tabulation layout (`9` words). -/
  feistelL : FeistelHashLayout
  /-- Backing block-pool system layout (`27` words). -/
  sysL : BlockPoolSysLayout

/-- Faithful 36-word register encoding of `FallbackOpCtx`. -/
word_enc_structure encFallbackOpCtx : FallbackOpCtx where
  feistelL : encFeistelHashLayout, sysL : encBlockPoolSysLayout

instance : WordEncoding FallbackOpCtx := ⟨36, encFallbackOpCtx⟩

/-- Serialize `fl : FallbackLayout` to `FallbackOpCtx`. -/
@[expose] def FallbackLayout.toCtx (fl : FallbackLayout) : FallbackOpCtx :=
  ⟨fl.feistelLayout, fl.sysL⟩

/-- Input wire arguments `(ctx, key)` (`37` words) for `fallbackQueryProg` and
`fallbackDeleteProg`. -/
structure FallbackKeyArgs where
  /-- Fallback pool wire context (`36` words). -/
  ctx : FallbackOpCtx
  /-- Key value `u.val < U`. -/
  key : ℕ

/-- Faithful 37-word register encoding of `FallbackKeyArgs`. -/
word_enc_structure encFallbackKeyArgs : FallbackKeyArgs where
  ctx : encFallbackOpCtx, key : wordWords

instance : WordEncoding FallbackKeyArgs := ⟨37, encFallbackKeyArgs⟩

/-- Input wire arguments `(ctx, key, val)` (`38` words) for `fallbackInsertProg`. -/
structure FallbackInsertArgs where
  /-- Fallback pool wire context (`36` words). -/
  ctx : FallbackOpCtx
  /-- Key value `u.val < U`. -/
  key : ℕ
  /-- Payload value `v.val < V`. -/
  val : ℕ

/-- Faithful 38-word register encoding of `FallbackInsertArgs`. -/
word_enc_structure encFallbackInsertArgs : FallbackInsertArgs where
  ctx : encFallbackOpCtx, key : wordWords, val : wordWords

instance : WordEncoding FallbackInsertArgs := ⟨38, encFallbackInsertArgs⟩

/-- Two-word result returned by `fallbackQueryProg` (`⟨0, 0⟩` on miss, `⟨1, v.val⟩` on hit). -/
structure FallbackQueryResult where
  /-- Hit indicator (`1` if present, `0` if absent). -/
  found : ℕ
  /-- Payload value (`0` on miss). -/
  val : ℕ
  deriving DecidableEq

/-- Faithful 2-word register encoding of `FallbackQueryResult`. -/
word_enc_structure encFallbackQueryResult : FallbackQueryResult where
  found : wordWords, val : wordWords

instance : WordEncoding FallbackQueryResult := ⟨2, encFallbackQueryResult⟩

/-- Two-word key/value pair returned by `fallbackPopAnyProg`. -/
structure FallbackPopAnyResult where
  /-- Reconstructed key `u.val < U`. -/
  key : ℕ
  /-- Stored payload value `v.val < V`. -/
  val : ℕ
  deriving DecidableEq

/-- Faithful 2-word register encoding of `FallbackPopAnyResult`. -/
word_enc_structure encFallbackPopAnyResult : FallbackPopAnyResult where
  key : wordWords, val : wordWords

instance : WordEncoding FallbackPopAnyResult := ⟨2, encFallbackPopAnyResult⟩

private theorem bWhp_pos_of_valid {fl : FallbackLayout} {w : ℕ} (hv : fl.Valid w) :
    0 < bWhp fl.N := by
  have hlog := log_ge_mul_ell hv.thresh_le
  have hce := le_codeExpWhp fl.c
  have hell := Dynamic.one_le_logLogFactor fl.N
  have h12 : 12 * Dynamic.logLogFactor fl.N < codeExpWhp fl.c * Dynamic.logLogFactor fl.N :=
    Nat.mul_lt_mul_of_pos_right (by omega) hell
  wram_omega

private theorem keyQuotient_lt_pow {fl : FallbackLayout} {w : ℕ} (hv : fl.Valid w)
    (u : Fin fl.U) : keyQuotient (bWhp fl.N) u.val < 2 ^ quotBitsWhp fl.U fl.N := by
  have hmul : u.val < 2 ^ bWhp fl.N * 2 ^ quotBitsWhp fl.U fl.N := by
    rw [← Nat.pow_add, Nat.add_comm, quotBitsWhp_add_bWhp hv.N_le_U]
    exact u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two fl.U)
  exact Nat.div_lt_of_lt_mul hmul

private theorem fallback_sys_stateInv {fl : FallbackLayout} {w slack slack' : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {s_abs s_abs' : Fin fl.U → Option (Fin fl.V)}
    {s₀ t : Memory.State} (hv : fl.Valid w) (hfr : fl.inFrontier s₀.frontier)
    (hinv : fl.StateInv slack θ_bkt s₀.mem s_abs)
    (hm : Memory.Modifies fl.sysL.OwnsAddr s₀ t)
    (hfb : (extractFallback fl.sysL.mp t.mem).Valid)
    (hns : (extractFallback fl.sysL.mp t.mem).nSide ≤ fl.N)
    (hio : fl.sysL.io.StateInvWithSlack t.mem (extractFallback fl.sysL.mp t.mem).nSide slack')
    (href : PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
      (extractFallback fl.sysL.mp t.mem).nSide (extractFallback fl.sysL.mp t.mem).owner
      (slotIoPairAt fl.sysL.io t.mem) s_abs') :
    fl.StateInv slack' θ_bkt t.mem s_abs' := by
  obtain ⟨hmeta, hhash, _⟩ := hfr
  exact
    { hdr_N := (hm.2 fl.metaBase (by omega) (Set.disjoint_left.mp hv.disjoint_hdr_sys
        ⟨le_rfl, by omega⟩)).trans hinv.hdr_N
      mode_eq := (hm.2 (fl.metaBase + 1) (by omega) (Set.disjoint_left.mp hv.disjoint_hdr_sys
        ⟨by omega, by omega⟩)).trans hinv.mode_eq
      seed_bkt := hinv.seed_bkt.congr_on hv.sys_valid.mp_valid.w_pos fun a h1 h2 =>
        hm.2 a (lt_of_lt_of_le h2 hhash) (Set.disjoint_left.mp hv.disjoint_hash_sys ⟨h1, h2⟩)
      fb_valid := hfb, nSide_le := hns, io_inv := hio, refines := href }

private theorem fl_feistelSplit {fl : FallbackLayout} {w slack : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s₀ : Memory.State} (hv : fl.Valid w) (hfr : fl.inFrontier s₀.frontier)
    (hinv : fl.StateInv slack θ_bkt s₀.mem s_abs) (u : Fin fl.U) :
    Memory.FramedTriple w s₀ (feistelSplitBoundedProg (fl.feistelLayout, u.val))
      (1 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun r t =>
        r = (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val,
          keyQuotient (bWhp fl.N) u.val) ∧ t = s₀ := by
  obtain ⟨_, hhash, _⟩ := hfr
  have hwFl : fl.feistelLayout.w = w := hv.sys_valid.mp_valid.hwEq.symm
  have hfs := hwFl ▸ feistelSplitBoundedProg_framedTriple (U := fl.U) (L := fl.feistelLayout)
    (s := s₀) hv.sys_valid.mp_valid.w_pos (w0Whp_pos fl.U) rfl hinv.seed_bkt hhash u
  dsimp only [FallbackLayout.feistelLayout] at hfs
  exact hfs

/-! ## Section 2: `fallbackQueryProg` -/

/-- `FallbackPool` `query(u)` returning `⟨0, 0⟩` on `none` and `⟨1, v.val⟩` on `some v`
(`¬ReadsWidth`, `cost ≤ 22 * nSide + 2 * dTabWhp c * (cTabWhp c + 2) + 2`, frame `∅`). -/
def fallbackQueryProg : FallbackKeyArgs → Memory.Prog FallbackQueryResult
  | ⟨ctx, uVal⟩ => do
    let bq ← feistelSplitBoundedProg (ctx.feistelL, uVal)
    let r ← fbScanProg (ctx.sysL, bq)
    pure ⟨r.found, r.val⟩

/-- `fallbackQueryProg` is read-only and leaves any memory state `s` unchanged when
`0 < a.ctx.sysL.io.pgL.w`. -/
theorem clientState_fallbackQueryProg (a : FallbackKeyArgs) (s : Memory.State)
    (hw : 0 < a.ctx.sysL.io.pgL.w) :
    (Memory.spec 0).clientState s (fallbackQueryProg a) = s := by
  unfold fallbackQueryProg
  dsimp only
  rw [StateTransitionSpec.clientState_bind, clientState_feistelSplitBoundedProg,
    StateTransitionSpec.clientState_bind, clientState_fbScanProg _ s hw,
    StateTransitionSpec.clientState_pure]

/-- Parameter-free `RealizesBounded .exact` certificate for `fallbackQueryProg` (`¬ReadsWidth`). -/
theorem realizesBounded_fallbackQuery :
    RealizesBounded .exact fallbackQueryProg
      (WordEncoding.encode (α := FallbackKeyArgs))
      (WordEncoding.encode (α := FallbackQueryResult))
      (fun w a s => FeistelSplitPre w (a.ctx.feistelL, a.key) s ∧
        a.ctx.sysL.Valid w ∧ a.ctx.sysL.inFrontier s.frontier)
      (fun _ _ => 0) := by
  have hfs := realizesBounded_feistelSplit
  have hsc := realizesBounded_fbScan
  realize
  all_goals
    rcases d with ⟨⟨fL, sysL⟩, uVal⟩
    obtain ⟨hpre, hv, hfr⟩ := h
    try rw [clientState_feistelSplitBoundedProg]
    first | exact hpre | exact hv | exact hfr

/-- Read-only `Memory.FramedTriple` specification for `fallbackQueryProg` over arbitrary
`FeistelHashLayout` and `BlockPoolSysLayout` (`S = ∅`,
`cost ≤ 22 * fb.nSide + 2 * fL.dTab * (fL.cTab + 2) + 2`). -/
theorem fallbackQueryProg_ctx_framedTriple {U w slack : ℕ} {fL : FeistelHashLayout}
    {sysL : BlockPoolSysLayout}
    {θ : BitPackedDoubleTabulation.Seed fL.w₀ fL.cTab fL.dTab fL.bChar fL.bBits}
    {s₀ : Memory.State} (hw_eq : fL.w = w) (hv : sysL.Valid w) (hfr : sysL.inFrontier s₀.frontier)
    (hw₀ : 0 < fL.w₀)
    (hoff : fL.offBot = BitPackedDoubleTabulation.offBot fL.w fL.cTab fL.dTab fL.bChar)
    (hrep : BitPackedDoubleTabulation.SeedRep fL.hashBase fL.w fL.w₀ fL.cTab fL.dTab fL.bChar
      fL.bBits θ s₀.mem)
    (hhash : fL.hashBase +
      BitPackedDoubleTabulation.space fL.w fL.cTab fL.dTab fL.bChar fL.bBits ≤ s₀.frontier)
    (hio : sysL.io.StateInvWithSlack s₀.mem (extractFallback sysL.mp s₀.mem).nSide slack)
    (u : Fin U) :
    let fb := extractFallback sysL.mp s₀.mem
    let bkt := feistelBucket fL.bBits
      (BitPackedDoubleTabulation.evalSaltedZero U fL.w₀ fL.rBits fL.cTab fL.dTab fL.bChar
        fL.bBits θ) u.val
    let qU := keyQuotient fL.bBits u.val
    Memory.FramedTriple w s₀ (fallbackQueryProg ⟨⟨fL, sysL⟩, u.val⟩)
      (22 * fb.nSide + 2 * fL.dTab * (fL.cTab + 2) + 2) ∅ fun r t =>
        t = s₀ ∧
        ((r = ⟨0, 0⟩ ∧
            ∀ p < fb.nSide, ¬(fb.owner p = bkt ∧ (slotIoPairAt sysL.io s₀.mem p).1 = qU)) ∨
         (r.found = 1 ∧ ∃ p < fb.nSide,
            fb.owner p = bkt ∧ slotIoPairAt sysL.io s₀.mem p = (qU, r.val))) := by
  dsimp only
  have hfs := hw_eq ▸
    feistelSplitBoundedProg_framedTriple (U := U) (L := fL) (s := s₀)
      (hw_eq ▸ hv.mp_valid.hwEq ▸ hv.mp_valid.w_pos) hw₀ hoff hrep hhash u
  have hsc := fbScanProg_framedTriple
    (bkt := feistelBucket fL.bBits (BitPackedDoubleTabulation.evalSaltedZero U fL.w₀ fL.rBits
      fL.cTab fL.dTab fL.bChar fL.bBits θ) u.val)
    (qU := keyQuotient fL.bBits u.val) hv hfr hio
  obtain ⟨res, t₂, -, -, hsc', _, ht₂, hres⟩ := hsc.exists_eq
  unfold fallbackQueryProg
  framed_walk
  refine ⟨ht₂, ?_⟩
  rcases hres with ⟨rfl, hall⟩ | ⟨hr1, hp, how, hpair⟩
  · exact Or.inl ⟨rfl, hall⟩
  · exact Or.inr ⟨hr1, res.pos, hp, how, hpair⟩

/-- Read-only `Memory.FramedTriple` specification for `fallbackQueryProg`
(`cost ≤ 22 * fb.nSide + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 2`, `S = ∅`). -/
theorem fallbackQueryProg_framedTriple {fl : FallbackLayout} {w slack : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s₀ : Memory.State} (hv : fl.Valid w) (hfr : fl.inFrontier s₀.frontier)
    (hinv : fl.StateInv slack θ_bkt s₀.mem s_abs) (u : Fin fl.U) :
    let fb := extractFallback fl.sysL.mp s₀.mem
    Memory.FramedTriple w s₀ (fallbackQueryProg ⟨fl.toCtx, u.val⟩)
      (22 * fb.nSide + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 2) ∅ fun r t =>
        t = s₀ ∧ r = match s_abs u with | none => ⟨0, 0⟩ | some v => ⟨1, v.val⟩ := by
  dsimp only
  have ⟨_, hhash, hsysFr⟩ := hfr
  have hwFl : fl.feistelLayout.w = w := hv.sys_valid.mp_valid.hwEq.symm
  have hctx := fallbackQueryProg_ctx_framedTriple hwFl
    hv.sys_valid hsysFr (w0Whp_pos fl.U) rfl hinv.seed_bkt hhash hinv.io_inv u
  dsimp only [FallbackLayout.feistelLayout] at hctx
  refine hctx.mono le_rfl fun r t ⟨ht, hres⟩ => ⟨ht, ?_⟩
  rcases hres with ⟨hr0, hall⟩ | ⟨hr1, p, hp, how, hpair⟩
  · rw [hinv.refines.lookup_eq_none hall]
    exact hr0
  · rw [hinv.refines.lookup_eq_some hp how (congrArg Prod.fst hpair)]
    cases r
    dsimp only at hr1 hpair
    subst hr1
    exact congrArg (FallbackQueryResult.mk 1) (congrArg Prod.snd hpair).symm

/-! ## Section 3: `fallbackInsertProg` -/

private structure FbInsertNewArgs where
  sysL : BlockPoolSysLayout
  bkt : ℕ
  qU : ℕ
  vVal : ℕ

private word_enc_structure encFbInsertNewArgs : FbInsertNewArgs where
  sysL : encBlockPoolSysLayout, bkt : wordWords, qU : wordWords, vVal : wordWords

private instance : WordEncoding FbInsertNewArgs := ⟨30, encFbInsertNewArgs⟩

private def fbInsertNewProg : FbInsertNewArgs → Memory.Prog Unit
  | ⟨L, bkt, qU, vVal⟩ => do
    fbMaybePromoteProg L
    let nSide ← Memory.read L.mp.hdrBase
    let fb0 ← Memory.read (L.mp.hdrBase + 1)
    if nSide < L.io.pgL.nCap then
      if fb0 ≤ L.io.pgL.nCap / L.mp.K then
        if fb0 * L.mp.K ≤ nSide then do
          let t := nSide - fb0 * L.mp.K
          if t < 8 * L.mp.M * L.mp.K then do
            slotIoAppendProg (L.io, (nSide, (qU, vVal)))
            wrTailOwnerProg (L.mp, (2 * t, bkt))
            Memory.write L.mp.hdrBase (nSide + 1)
          else pure ()
        else pure ()
      else pure ()
    else pure ()

private theorem realizesBounded_fbInsertNew :
    RealizesBounded .exact fbInsertNewProg
      (WordEncoding.encode (α := FbInsertNewArgs)) (WordEncoding.encode (α := Unit))
      (fun w a s => a.sysL.Valid w ∧ a.sysL.inFrontier s.frontier)
      (fun _ _ => 0) := by
  have hmp := realizesBounded_fbMaybePromote
  have hap := realizesBounded_slotIoAppend
  have hwt := realizesBounded_wrTailOwner
  realize
  all_goals
    rcases d with ⟨L, bkt, qU, vVal⟩
    dsimp only at *
    obtain ⟨hv, hfr⟩ := h
    have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
    have hbd := meta_tail_step_bounds hv.mp_valid hfr.1 hmem
    have hfrMp := frontier_fbMaybePromoteProg L s hwIo
    have hnsW := hmem.mem_fits L.mp.hdrBase
    -- Word 21 of `FbInsertNewArgs` (`BlockPoolSysLayout`) encodes `L.io.pgL.nCap`.
    have hnc : L.io.pgL.nCap < 2 ^ w := hwords 21
    have hKpos := hv.mp_valid.K_pos
    have h28 : 2 * (8 * L.mp.M * L.mp.K) = 16 * L.mp.M * L.mp.K := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    -- Word 27 holds `bkt`, immediately following the 27-word `BlockPoolSysLayout` encoding.
    have hbktW : bkt < 2 ^ w := hwords 27
    unfold wrTailOwnerProg writePackedGenProg at *
    rw [hfrMp] at *
    dsimp only at *
    first | exact hv | exact hfr | exact hv.io_valid | exact hfr.2 | exact hv.mp_valid |
      exact hKpos.ne' | stride_omega

private theorem fbInsertNew_valid {mp : BlockPoolLayout} {fb₁ : FallbackState} {bkt : ℕ}
    (hval₁ : fb₁.Valid) (hM₁ : fb₁.M = mp.M) (hK₁ : fb₁.K = mp.K)
    (htl_plus : fb₁.tailLen + mp.K ≤ 6 * mp.M * mp.K) (hK : 0 < mp.K) (hbkt : bkt < mp.M)
    {mem : ℕ → ℕ} (hex : extractFallback mp mem = ⟨fb₁.M, fb₁.K, fb₁.nSide + 1,
      fb₁.fullBlocks, fb₁.ownerBlk, Function.update fb₁.ownerTail fb₁.tailLen bkt⟩) :
    (extractFallback mp mem).Valid := by
  have hbl := hval₁.blocks_le
  dsimp only [FallbackState.tailLen] at htl_plus
  rw [hK₁] at hbl htl_plus
  rw [hex]
  refine ⟨?_, ?_, hval₁.blk_lt, fun i hi => ?_⟩
  · dsimp only
    rw [hK₁]
    exact Nat.le_add_right_of_le hbl
  · dsimp only [FallbackState.tailLen]
    rw [hM₁, hK₁]
    omega
  dsimp only [FallbackState.tailLen] at hi ⊢
  rw [hK₁] at hi ⊢
  rcases eq_or_lt_of_le (show i ≤ fb₁.nSide - fb₁.fullBlocks * mp.K by omega) with rfl | hlt
  · rw [Function.update_self, hM₁]
    exact hbkt
  · rw [Function.update_of_ne hlt.ne]
    refine hval₁.tail_lt i ?_
    dsimp only [FallbackState.tailLen]
    rw [hK₁]
    omega

private theorem fbInsertNew_post {L : BlockPoolSysLayout}
    {U V bBits w slack : ℕ} {hBkt : ℕ → ℕ} {s_abs : Fin U → Option (Fin V)}
    {s₀ s₁ s₂ s₃ : Memory.State} (u : Fin U) (v : Fin V) (hv : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hfb₁ : (extractFallback L.mp s₁.mem).Valid)
    (htl_plus : (extractFallback L.mp s₁.mem).tailLen + L.mp.K ≤ 6 * L.mp.M * L.mp.K)
    (ht_lt8 : (extractFallback L.mp s₁.mem).nSide -
      (extractFallback L.mp s₁.mem).fullBlocks * L.mp.K < 8 * L.mp.M * L.mp.K)
    (hns_eq : (extractFallback L.mp s₁.mem).nSide = (extractFallback L.mp s₀.mem).nSide)
    (hfr₁ : s₁.frontier = s₀.frontier) (hfr₂ : s₂.frontier = s₁.frontier)
    (hm₃ : Memory.Modifies L.mp.tailOwnerReg s₂ s₃)
    (hs₃ : s₃ = ⟨writePacked L.mp.tailOwnerBase L.mp.ptrBits L.mp.w s₂.mem
        (2 * ((extractFallback L.mp s₁.mem).nSide -
          (extractFallback L.mp s₁.mem).fullBlocks * L.mp.K))
        (feistelBucket bBits hBkt u.val),
      s₂.frontier⟩)
    (hio₂ : L.io.StateInvWithSlack s₂.mem ((extractFallback L.mp s₁.mem).nSide + 1) slack)
    (harr₂ : ∀ idx < (extractFallback L.mp s₁.mem).nSide + 1, slotIoPairAt L.io s₂.mem idx =
      if idx = (extractFallback L.mp s₁.mem).nSide then (keyQuotient bBits u.val, v.val)
      else slotIoPairAt L.io s₁.mem idx)
    (hpg₁ : L.io.usePaged ≠ 0 → extractPageUnperm L.io.pgL s₁.mem =
      extractPageUnperm L.io.pgL s₀.mem ∧
      ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
        slotIoPairAt L.io.partner s₁.mem idx = slotIoPairAt L.io.partner s₀.mem idx)
    (hpg₂ : L.io.usePaged ≠ 0 →
      (extractPagePair L.io.pgL s₂.mem).virtLen L.io.partner.side =
        (extractPagePair L.io.pgL s₁.mem).virtLen L.io.partner.side ∧
      (extractPagePair L.io.pgL s₂.mem).totalItems =
        (extractPagePair L.io.pgL s₁.mem).totalItems + 1 ∧
      ∀ idx < (extractPagePair L.io.pgL s₁.mem).virtLen L.io.partner.side,
        slotIoPairAt L.io.partner s₂.mem idx = slotIoPairAt L.io.partner s₁.mem idx)
    (hfb₂ : extractFallback L.mp s₂.mem = extractFallback L.mp s₁.mem)
    (href₁ : PoolItemsRefines U V bBits hBkt (extractFallback L.mp s₁.mem).nSide
      (extractFallback L.mp s₁.mem).owner (slotIoPairAt L.io s₁.mem) s_abs)
    (habs : s_abs u = none) (hbkt_M : feistelBucket bBits hBkt u.val < L.mp.M) :
    let fb := extractFallback L.mp s₀.mem
    let s₄ : Memory.State := ⟨Function.update s₃.mem L.mp.hdrBase (fb.nSide + 1), s₃.frontier⟩
    let fb' := extractFallback L.mp s₄.mem
    s₄.frontier = s₀.frontier ∧ fb'.nSide = fb.nSide + 1 ∧ fb'.Valid ∧
    L.io.StateInvWithSlack s₄.mem (fb.nSide + 1) slack ∧
    PoolItemsRefines U V bBits hBkt (fb.nSide + 1) fb'.owner (slotIoPairAt L.io s₄.mem)
      (Function.update s_abs u (some v)) ∧
    (L.io.usePaged ≠ 0 →
      (extractPagePair L.io.pgL s₄.mem).virtLen L.io.partner.side =
        (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side ∧
      (extractPagePair L.io.pgL s₄.mem).totalItems =
        (extractPagePair L.io.pgL s₀.mem).totalItems + 1 ∧
      ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
        slotIoPairAt L.io.partner s₄.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  dsimp only
  set fb₁ := extractFallback L.mp s₁.mem
  set bkt := feistelBucket bBits hBkt u.val
  set t := fb₁.nSide - fb₁.fullBlocks * L.mp.K
  set mem₄ := Function.update s₃.mem L.mp.hdrBase (fb₁.nSide + 1)
  obtain ⟨hhdrSub, _, _, _, _, hto⟩ := L.mp.reg_sub_fp
  have hbkt_ptr : bkt < 2 ^ L.mp.ptrBits := hbkt_M.trans_le
    ((Nat.le_mul_of_pos_left L.mp.M (by decide)).trans
      ((Nat.le_mul_of_pos_right _ hv.mp_valid.K_pos).trans hv.mp_valid.htailCap))
  have hex₄ : extractFallback L.mp mem₄ =
      { fb₁ with nSide := fb₁.nSide + 1, ownerTail := Function.update fb₁.ownerTail t bkt } := by
    rw [show mem₄ = Function.update s₃.mem L.mp.hdrBase (fb₁.nSide + 1) from rfl,
      extractFallback_writeNSide hv.mp_valid, congrArg Memory.State.mem hs₃,
      extractFallback_writeOwnerTail hv.mp_valid ht_lt8 hbkt_ptr, hfb₂]
  have hio_eq (a : ℕ) (ha : a ∈ L.io.ownedSet) : mem₄ a = s₂.mem a :=
    (Function.update_of_ne (fun h => Set.disjoint_left.mp hv.disjoint
      (hhdrSub ⟨h ▸ le_rfl, h ▸ Nat.lt_add_of_pos_right (by decide)⟩) ha) _ _).trans
      (hm₃.2 a (hfr₂.symm ▸ hfr₁.symm ▸ hfr.2.mem_owned_lt ha) fun h =>
        Set.disjoint_left.mp hv.disjoint (hto h) ha)
  have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
  obtain ⟨hio₄, harr₄⟩ := L.io.congr_of_outside hwIo hio₂ hio_eq
  have how_new : (extractFallback L.mp mem₄).owner fb₁.nSide = bkt := by
    have hbl : fb₁.fullBlocks * L.mp.K ≤ fb₁.nSide := hfb₁.blocks_le
    simp only [FallbackState.owner, hex₄, show fb₁.K = L.mp.K from rfl]
    rw [ite_eq_right (not_lt.mpr hbl), Function.update_self]
  have how_old (p : ℕ) (hp : p < fb₁.nSide) :
      (extractFallback L.mp mem₄).owner p = fb₁.owner p := by
    simp only [FallbackState.owner, hex₄, show fb₁.K = L.mp.K from rfl]
    by_cases hplo : p < fb₁.fullBlocks * L.mp.K
    · rw [ite_eq_left hplo, ite_eq_left hplo]
    · rw [ite_eq_right hplo, ite_eq_right hplo, Function.update_of_ne (by omega)]
  have href₄ := href₁.append_new (ow' := (extractFallback L.mp mem₄).owner)
    (pr' := slotIoPairAt L.io mem₄) v habs how_new
    ((harr₄ _ (Nat.lt_succ_self _)).trans ((harr₂ _ (Nat.lt_succ_self _)).trans (ite_eq_left rfl)))
    how_old fun p hp => (harr₄ p (Nat.lt_succ_of_lt hp)).trans
      ((harr₂ p (Nat.lt_succ_of_lt hp)).trans (ite_eq_right hp.ne))
  refine ⟨(congrArg Memory.State.frontier hs₃).trans (hfr₂.trans hfr₁),
    by rw [← hns_eq, hex₄], fbInsertNew_valid hfb₁ rfl rfl htl_plus hv.mp_valid.K_pos hbkt_M
      ((congrArg (fun k => extractFallback L.mp (Function.update s₃.mem L.mp.hdrBase (k + 1)))
        hns_eq.symm).trans hex₄),
    hns_eq ▸ hio₄, hns_eq ▸ href₄, fun hnz => ?_⟩
  obtain ⟨hu₄, hp₄⟩ := L.io.partner_congr_of_outside hwIo hio₂ hio_eq hnz
  obtain ⟨hvl₂, hti₂, hp₂⟩ := hpg₂ hnz
  obtain ⟨hu₁, hp₁⟩ := hpg₁ hnz
  have hst₁ : extractPagePair L.io.pgL s₁.mem = extractPagePair L.io.pgL s₀.mem :=
    congrArg (·.st) hu₁
  rw [← hns_eq]
  exact ⟨(congrArg (fun u => u.st.virtLen L.io.partner.side) hu₄).trans
      (hvl₂.trans (congrArg (fun st => st.virtLen L.io.partner.side) hst₁)),
    (congrArg (fun u => u.st.totalItems) hu₄).trans
      (hti₂.trans (congrArg (fun st => st.totalItems + 1) hst₁)),
    fun idx hidx => (hp₄ idx (hvl₂.symm ▸ hst₁.symm ▸ hidx)).trans
      ((hp₂ idx (hst₁.symm ▸ hidx)).trans (hp₁ idx hidx))⟩

private theorem frontier_fbInsertNewProg (a : FbInsertNewArgs) (s : Memory.State)
    (hw : 0 < a.sysL.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbInsertNewProg a)).frontier = s.frontier := by
  rcases a with ⟨L, bkt, qU, vVal⟩
  unfold fbInsertNewProg
  dsimp only
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind, clientState_read,
    StateTransitionSpec.clientState_bind, clientState_read]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      clientState_write]
    unfold wrTailOwnerProg writePackedGenProg
    dsimp only
    rw [show ∀ st idx val, ((Memory.spec 0).clientState st
        (writePackedProg L.mp.tailOwnerBase 0 L.mp.ptrBits L.mp.w idx val)).frontier =
        st.frontier from fun _ _ _ => rfl,
      (rwConfined_slotIoAppendProg hw Set.Subset.rfl Set.Subset.rfl).frontier_eq,
      frontier_fbMaybePromoteProg L s hw]
  all_goals exact frontier_fbMaybePromoteProg L s hw

private theorem fbInsertNewProg_framedTriple {L : BlockPoolSysLayout}
    {U V bBits w : ℕ} {hBkt : ℕ → ℕ} {s_abs : Fin U → Option (Fin V)}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hfb : (extractFallback L.mp s₀.mem).Valid)
    (hcap_max : L.io.pgL.nCap ≤ L.mp.maxBlks * L.mp.K) (hncW : Fits w L.io.pgL.nCap)
    (hio : L.io.StateInv s₀.mem (extractFallback L.mp s₀.mem).nSide)
    (hcap : L.io.AppendCap s₀.mem (extractFallback L.mp s₀.mem).nSide)
    (href : PoolItemsRefines U V bBits hBkt (extractFallback L.mp s₀.mem).nSide
      (extractFallback L.mp s₀.mem).owner (slotIoPairAt L.io s₀.mem) s_abs)
    (u : Fin U) (v : Fin V) (habs : s_abs u = none)
    (hbkt_M : feistelBucket bBits hBkt u.val < L.mp.M)
    (hq_lt : keyQuotient bBits u.val < 2 ^ L.io.pgL.qBits)
    (hv_lt : v.val < 2 ^ L.io.pgL.vBits) :
    let fb := extractFallback L.mp s₀.mem
    let tl := fb.tailLen
    let slack := if L.io.usePaged = 0 ∨
      (extractPageUnperm L.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple w s₀
      (fbInsertNewProg ⟨L, feistelBucket bBits hBkt u.val, keyQuotient bBits u.val, v.val⟩)
      ((3 * tl + 1) * L.mp.M + (3 * tl + 93) * L.mp.K + 7 * (tl - L.mp.K) + 1416) L.OwnsAddr
      fun _ t =>
        let fb' := extractFallback L.mp t.mem
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        fb'.nSide = fb.nSide + 1 ∧ fb'.Valid ∧
        L.io.StateInvWithSlack t.mem (fb.nSide + 1) slack ∧
        PoolItemsRefines U V bBits hBkt (fb.nSide + 1) fb'.owner (slotIoPairAt L.io t.mem)
          (Function.update s_abs u (some v)) ∧
        (L.io.usePaged ≠ 0 →
          (extractPagePair L.io.pgL t.mem).virtLen L.io.partner.side =
            (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side ∧
          (extractPagePair L.io.pgL t.mem).totalItems =
            (extractPagePair L.io.pgL s₀.mem).totalItems + 1 ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  dsimp only
  have hns_lt := hio.lt_nCap_of_appendCap hcap
  have hmp := fbMaybePromoteProg_spec hwf hv hfr hfb
    (fun _ => Nat.lt_of_mul_lt_mul_right (a := L.mp.K)
      (hfb.blocks_le.trans_lt (hns_lt.trans_le hcap_max)))
    hio href
  unfold fbInsertNewProg
  refine (hmp.call (c₂ := 1407) Set.Subset.rfl
    fun _ s₁ ⟨_, hwf₁, hfr₁, hns₁, _, htl₁, hval₁, hio₁, href₁, _, hpg₁⟩ _ => ?_).mono
      (by omega) fun _ _ h => h
  obtain ⟨hhdrSub, _, _, _, _, hto⟩ := L.mp.reg_sub_fp
  obtain ⟨hhdrFr, _, _, _, _, htoFr⟩ := BlockPoolLayout.inFrontier_bounds hfr.1
  have hhdrFr₁ : L.mp.hdrBase + 8 ≤ s₁.frontier := hfr₁.symm ▸ hhdrFr
  iterate 2 framed_triple_step
  dsimp only
  set fb₁ := extractFallback L.mp s₁.mem
  have hfb0_div : fb₁.fullBlocks ≤ L.io.pgL.nCap / L.mp.K :=
    (Nat.le_div_iff_mul_le hv.mp_valid.K_pos).mpr (hval₁.blocks_le.trans (hns₁ ▸ hns_lt.le))
  have ht_lt8 : fb₁.nSide - fb₁.fullBlocks * L.mp.K < 8 * L.mp.M * L.mp.K := by
    have hK := hv.mp_valid.K_pos
    have hM := hv.mp_valid.hM
    have htl : fb₁.nSide - fb₁.fullBlocks * L.mp.K + L.mp.K ≤ 6 * L.mp.M * L.mp.K := htl₁
    stride_omega
  have hbl : fb₁.fullBlocks * L.mp.K ≤ fb₁.nSide := hval₁.blocks_le
  rw [show s₁.mem L.mp.hdrBase = fb₁.nSide from rfl,
    show s₁.mem (L.mp.hdrBase + 1) = fb₁.fullBlocks from rfl, ite_eq_left (hns₁ ▸ hns_lt),
    ite_eq_left hfb0_div, ite_eq_left hbl, ite_eq_left ht_lt8]
  have hcap₁ : L.io.AppendCap s₁.mem fb₁.nSide := by
    by_cases h0 : L.io.usePaged = 0
    · simpa only [SlotIoLayout.AppendCap, h0, ↓reduceIte, hns₁] using hcap
    · have hst₁ : extractPagePair L.io.pgL s₁.mem = extractPagePair L.io.pgL s₀.mem :=
        congrArg (·.st) (hpg₁ h0).1
      simpa only [SlotIoLayout.AppendCap, h0, ↓reduceIte, hst₁] using hcap
  have hsl₁ : (if L.io.usePaged = 0 ∨ (extractPageUnperm L.io.pgL s₀.mem).cleanPhase = 0
      then 0 else 24) = if L.io.usePaged = 0 ∨
      (extractPageUnperm L.io.pgL s₁.mem).cleanPhase = 0 then 0 else 24 :=
    if h0 : L.io.usePaged = 0 then by simp only [h0, true_or, ↓reduceIte]
    else by simp only [h0, false_or, (hpg₁ h0).1]
  have hap := hv.io_valid.hwEq ▸ slotIoAppendProg_framedTriple (hwf := hv.io_valid.hwEq ▸ hwf₁)
    (hv.io_valid.hwEq ▸ hv.io_valid) (hfr₁.symm ▸ hfr.2) (hns₁ ▸ hio₁) hcap₁ hq_lt hv_lt
  refine (hap.call (c₂ := 5) Set.subset_union_right
    fun _ s₂ ⟨_, hwf₂, hfr₂, hio₂, harr₂, hpg₂⟩ hm₂ => ?_).mono (by omega) fun _ _ h => h
  have hfb₂ : extractFallback L.mp s₂.mem = fb₁ := extractFallback_congr hv.mp_valid.w_pos
    fun a ha => hm₂.2 a (hfr₁.symm ▸ hfr.1 a ha) (Set.disjoint_left.mp hv.disjoint ha)
  have h2t : 2 * (fb₁.nSide - fb₁.fullBlocks * L.mp.K) < 16 * L.mp.M * L.mp.K :=
    ((Nat.mul_lt_mul_left Nat.zero_lt_two).mpr ht_lt8).trans_eq
      (by rw [← Nat.mul_assoc, ← Nat.mul_assoc])
  refine (((ft_wrPacked hv.mp_valid (val := feistelBucket bBits hBkt u.val) hwf₂
    (hfr₂.symm ▸ hfr₁.symm ▸ htoFr) h2t Set.Subset.rfl).wellFormed hwf₂).call (c₂ := 1)
      (fun _ ha => Or.inl (hto ha)) fun _ s₃ ⟨⟨_, hs₃⟩, hwf₃⟩ hm₃ => ?_).mono
        (by omega) fun _ _ h => h
  have hfr₃ : L.mp.hdrBase < s₃.frontier :=
    (congrArg Memory.State.frontier hs₃).symm ▸ hfr₂.symm ▸ by omega
  have hfit_ns : Fits w (fb₁.nSide + 1) := (Nat.succ_le_of_lt (hns₁ ▸ hns_lt)).trans_lt hncW
  refine (Memory.FramedTriple.wellFormed hwf₃ ?_).mono le_rfl fun _ _ ⟨hr, hwf₄⟩ => ⟨hwf₄, hr⟩
  framed_triple
  · exact Or.inl (hhdrSub ⟨le_rfl, by omega⟩)
  simpa only [hns₁] using fbInsertNew_post u v hv hfr hval₁ htl₁ ht_lt8 hns₁ hfr₁ hfr₂ hm₃ hs₃
    (hsl₁ ▸ hio₂) harr₂ hpg₁ (fun hnz => (hpg₂ hnz).2) hfb₂ (hns₁ ▸ href₁) habs hbkt_M

/-- `FallbackPool` `insert(u, v)` (`¬ReadsWidth`, overwrites on hit via `slotIoWriteProg`,
appends on miss via `fbMaybePromoteProg`, `slotIoAppendProg`, `wrTailOwnerProg`, and `hdrBase`
increment, framing `fl.sysL.OwnsAddr`). -/
def fallbackInsertProg : FallbackInsertArgs → Memory.Prog Unit
  | ⟨ctx, uVal, vVal⟩ => do
    let bq ← feistelSplitBoundedProg (ctx.feistelL, uVal)
    let r ← fbScanProg (ctx.sysL, bq)
    if r.found = 1 then
      slotIoWriteProg (ctx.sysL.io, (r.pos, (bq.2, vVal)))
    else
      fbInsertNewProg ⟨ctx.sysL, bq.1, bq.2, vVal⟩

/-- `fallbackInsertProg` preserves the memory frontier when `0 < a.ctx.sysL.io.pgL.w`. -/
theorem frontier_fallbackInsertProg (a : FallbackInsertArgs) (s : Memory.State)
    (hw : 0 < a.ctx.sysL.io.pgL.w) :
    ((Memory.spec 0).clientState s (fallbackInsertProg a)).frontier = s.frontier := by
  unfold fallbackInsertProg
  dsimp only
  rw [StateTransitionSpec.clientState_bind, clientState_feistelSplitBoundedProg,
    StateTransitionSpec.clientState_bind, clientState_fbScanProg _ s hw]
  split_ifs
  · exact (rwConfined_slotIoWriteProg hw Set.Subset.rfl Set.Subset.rfl).frontier_eq
  · exact frontier_fbInsertNewProg _ s hw

/-- Parameter-free `RealizesBounded .exact` certificate for `fallbackInsertProg` (`¬ReadsWidth`). -/
theorem realizesBounded_fallbackInsert :
    RealizesBounded .exact fallbackInsertProg
      (WordEncoding.encode (α := FallbackInsertArgs)) (WordEncoding.encode (α := Unit))
      (fun w a s => FeistelSplitPre w (a.ctx.feistelL, a.key) s ∧
        a.ctx.sysL.Valid w ∧ a.ctx.sysL.inFrontier s.frontier)
      (fun _ _ => 0) := by
  have hfs := realizesBounded_feistelSplit
  have hsc := realizesBounded_fbScan
  have hwr := realizesBounded_slotIoWrite
  have hin := realizesBounded_fbInsertNew
  realize
  all_goals
    rcases d with ⟨⟨fL, sysL⟩, uVal, vVal⟩
    obtain ⟨hpre, hv, hfr⟩ := h
    have hwIo : 0 < sysL.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
    try rw [clientState_feistelSplitBoundedProg] at *
    try rw [clientState_fbScanProg _ s hwIo] at *
    first | exact hpre | exact hv | exact hfr | exact hv.io_valid | exact hfr.2 |
      exact Nat.one_lt_two_pow (hv.mp_valid.hwEq ▸ hv.mp_valid.w_pos).ne'

private theorem fb_split_scan_bind {fl : FallbackLayout} {w slack : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s₀ : Memory.State} (hv : fl.Valid w) (hfr : fl.inFrontier s₀.frontier)
    (hinv : fl.StateInv slack θ_bkt s₀.mem s_abs) (u : Fin fl.U)
    {c₂ : ℕ} {k : ℕ × ℕ → FallbackScanResult → Memory.Prog Unit}
    {Q : Unit → Memory.State → Prop}
    (hk : ∀ res : FallbackScanResult,
      (match s_abs u with
       | none => res = { found := 0, pos := 0, val := 0 }
       | some v => res.found = 1 ∧ res.pos < (extractFallback fl.sysL.mp s₀.mem).nSide ∧
           res.val = v.val ∧
           (extractFallback fl.sysL.mp s₀.mem).owner res.pos =
             feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val ∧
           slotIoPairAt fl.sysL.io s₀.mem res.pos = (keyQuotient (bWhp fl.N) u.val, v.val)) →
      Memory.FramedTriple w s₀
        (k (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val,
          keyQuotient (bWhp fl.N) u.val) res)
        c₂ fl.sysL.OwnsAddr Q) :
    Memory.FramedTriple w s₀
      (do
        let bq ← feistelSplitBoundedProg (fl.feistelLayout, u.val)
        let r ← fbScanProg (fl.sysL, bq)
        k bq r)
      (22 * (extractFallback fl.sysL.mp s₀.mem).nSide +
        2 * dTabWhp fl.c * (cTabWhp fl.c + 2) + c₂ + 2)
      fl.sysL.OwnsAddr Q := by
  have hfs := fl_feistelSplit hv hfr hinv u
  have hsc := fbScanProg_spec hv hfr hinv u
  dsimp only at hsc
  obtain ⟨res, t₂, -, -, hsc', _, ht₂, hres⟩ := hsc.exists_eq
  refine Memory.FramedTriple.mono (c := (1 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) +
      ((22 * (extractFallback fl.sysL.mp s₀.mem).nSide + 1) + c₂)) ?_ (by omega) fun _ _ h => h
  iterate 2 framed_triple_step
  rw [ht₂]
  exact hk res hres

/-- `Memory.FramedTriple` specification for `fallbackInsertProg` (frame `fl.sysL.OwnsAddr`). -/
theorem fallbackInsertProg_framedTriple {fl : FallbackLayout} {w : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w)
    (hfr : fl.inFrontier s₀.frontier) (hinv : fl.StateInv 0 θ_bkt s₀.mem s_abs)
    (u : Fin fl.U) (v : Fin fl.V)
    (hcap_new : s_abs u = none →
      fl.sysL.io.AppendCap s₀.mem (extractFallback fl.sysL.mp s₀.mem).nSide) :
    let fb := extractFallback fl.sysL.mp s₀.mem
    let tl := fb.tailLen
    let slack' :=
      if s_abs u ≠ none ∨ fl.sysL.io.usePaged = 0 ∨
        (extractPageUnperm fl.sysL.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple w s₀ (fallbackInsertProg ⟨fl.toCtx, u.val, v.val⟩)
      (22 * fb.nSide + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2) +
        (3 * tl + 1) * fl.sysL.mp.M + (3 * tl + 93) * fl.sysL.mp.K +
        7 * (tl - fl.sysL.mp.K) + 1418)
      fl.sysL.OwnsAddr fun _ t =>
        let fb' := extractFallback fl.sysL.mp t.mem
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        fb'.nSide = (if s_abs u = none then fb.nSide + 1 else fb.nSide) ∧
        fl.StateInv slack' θ_bkt t.mem (Function.update s_abs u (some v)) ∧
        (fl.sysL.io.usePaged ≠ 0 →
          (extractPagePair fl.sysL.io.pgL t.mem).virtLen fl.sysL.io.partner.side =
            (extractPagePair fl.sysL.io.pgL s₀.mem).virtLen fl.sysL.io.partner.side ∧
          (extractPagePair fl.sysL.io.pgL t.mem).totalItems =
            (if s_abs u = none then (extractPagePair fl.sysL.io.pgL s₀.mem).totalItems + 1
             else (extractPagePair fl.sysL.io.pgL s₀.mem).totalItems) ∧
          ∀ idx < (extractPagePair fl.sysL.io.pgL s₀.mem).virtLen fl.sysL.io.partner.side,
            slotIoPairAt fl.sysL.io.partner t.mem idx =
              slotIoPairAt fl.sysL.io.partner s₀.mem idx) := by
  dsimp only
  set fb := extractFallback fl.sysL.mp s₀.mem
  set cIns := (3 * fb.tailLen + 1) * fl.sysL.mp.M + (3 * fb.tailLen + 93) * fl.sysL.mp.K +
    7 * (fb.tailLen - fl.sysL.mp.K) + 1416
  have hq_u : keyQuotient (bWhp fl.N) u.val < 2 ^ fl.sysL.io.pgL.qBits :=
    (keyQuotient_lt_pow hv u).trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le hv.qBits_le)
  have hv_v : v.val < 2 ^ fl.sysL.io.pgL.vBits :=
    hv.vBits_eq ▸ v.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two fl.V)
  have ⟨_, _, hfrMp, hfrIo⟩ := hfr
  unfold fallbackInsertProg FallbackLayout.toCtx
  dsimp only
  refine (fb_split_scan_bind hv hfr hinv u
    (k := fun bq r => if r.found = 1 then slotIoWriteProg (fl.sysL.io, (r.pos, (bq.2, v.val)))
      else fbInsertNewProg ⟨fl.sysL, bq.1, bq.2, v.val⟩) (c₂ := cIns) fun res hres => ?_).mono
      (by
        dsimp only [fb, cIns]
        omega)
      fun _ _ h => h
  cases hsu : s_abs u with
  | some v_old =>
    simp only [hsu] at hres
    obtain ⟨hr1, hlt, _, how, hpr⟩ := hres
    rw [ite_eq_left hr1]
    simp only [reduceCtorEq, ne_eq, not_false_eq_true, true_or, ↓reduceIte]
    have hwr := hv.sys_valid.io_valid.hwEq ▸ slotIoWriteProg_framedTriple
      (hwf := hv.sys_valid.io_valid.hwEq ▸ hwf) (hv.sys_valid.io_valid.hwEq ▸ hv.sys_valid.io_valid)
      hfrIo hinv.io_inv hlt hq_u hv_v
    refine (hwr.weaken Set.subset_union_right fun _ t ⟨_, hwft, hfrt, hio', harr',
        hpg'⟩ hm => ?_).mono (by omega) fun _ _ h => h
    have hfb' : extractFallback fl.sysL.mp t.mem = fb := extractFallback_congr
      hv.sys_valid.mp_valid.w_pos fun a ha =>
        hm.2 a (hfrMp a ha) (Set.disjoint_left.mp hv.sys_valid.disjoint ha)
    have href' := hinv.refines.update_at (pr' := slotIoPairAt fl.sysL.io t.mem)
      v hlt how (congrArg Prod.fst hpr) (by rw [harr' res.pos hlt, ite_eq_left rfl])
      fun q hq hne => by rw [harr' q hq, ite_eq_right hne]
    refine ⟨hwft, hfrt, congrArg FallbackState.nSide hfb',
      fallback_sys_stateInv hv hfr hinv (hm.mono Set.subset_union_right)
        (hfb'.symm ▸ hinv.fb_valid) (hfb'.symm ▸ hinv.nSide_le) (hfb'.symm ▸ hio')
        (hfb'.symm ▸ href'),
      fun hnz => let ⟨hu', hp'⟩ := hpg' hnz
        ⟨congrArg (fun u => u.st.virtLen fl.sysL.io.partner.side) hu',
         congrArg (·.st.totalItems) hu', hp'⟩⟩
  | none =>
    simp only [hsu] at hres
    rw [hres, ite_eq_right (by decide : (0 : ℕ) ≠ 1), ite_eq_left rfl]
    simp only [ne_eq, not_true_eq_false, false_or, ↓reduceIte]
    have hcap := hcap_new hsu
    have hns_lt : fb.nSide < fl.N := hinv.io_inv.lt_nCap_of_appendCap hcap
    exact (fbInsertNewProg_framedTriple hwf hv.sys_valid ⟨hfrMp, hfrIo⟩ hinv.fb_valid
      hv.N_lt_maxBlks_K.le (hv.N_le_U.trans_lt hv.fits_U) hinv.io_inv hcap hinv.refines
      u v hsu (hv.M_eq.symm ▸ feistelBucket_lt (bWhp fl.N) _ u.val) hq_u hv_v).weaken
        Set.Subset.rfl fun _ t ⟨hwft, hfrt, hns', hval', hio', href', hpg'⟩ hm =>
          ⟨hwft, hfrt, hns', fallback_sys_stateInv hv hfr hinv hm hval'
            (hns'.symm ▸ Nat.succ_le_of_lt hns_lt) (hns'.symm ▸ hio') (hns'.symm ▸ href'),
          hpg'⟩

/-! ## Section 4: `fallbackDeleteProg` -/

/-- `FallbackPool` `delete(u)` (`¬ReadsWidth`, framing `fl.sysL.OwnsAddr`). -/
def fallbackDeleteProg : FallbackKeyArgs → Memory.Prog Unit
  | ⟨ctx, uVal⟩ => do
    let bq ← feistelSplitBoundedProg (ctx.feistelL, uVal)
    let r ← fbScanProg (ctx.sysL, bq)
    if r.found = 1 then
      fbDeleteSlotProg (ctx.sysL, r.pos)
    else
      pure ()

/-- `fallbackDeleteProg` preserves the memory frontier when `0 < a.ctx.sysL.io.pgL.w`. -/
theorem frontier_fallbackDeleteProg (a : FallbackKeyArgs) (s : Memory.State)
    (hw : 0 < a.ctx.sysL.io.pgL.w) :
    ((Memory.spec 0).clientState s (fallbackDeleteProg a)).frontier = s.frontier := by
  unfold fallbackDeleteProg
  dsimp only
  rw [StateTransitionSpec.clientState_bind, clientState_feistelSplitBoundedProg,
    StateTransitionSpec.clientState_bind, clientState_fbScanProg _ s hw]
  split_ifs
  · exact frontier_fbDeleteSlotProg _ s hw
  · rfl

/-- Parameter-free `RealizesBounded .exact` certificate for `fallbackDeleteProg` (`¬ReadsWidth`). -/
theorem realizesBounded_fallbackDelete :
    RealizesBounded .exact fallbackDeleteProg
      (WordEncoding.encode (α := FallbackKeyArgs)) (WordEncoding.encode (α := Unit))
      (fun w a s => FeistelSplitPre w (a.ctx.feistelL, a.key) s ∧
        a.ctx.sysL.Valid w ∧ a.ctx.sysL.inFrontier s.frontier)
      (fun _ _ => 0) := by
  have hfs := realizesBounded_feistelSplit
  have hsc := realizesBounded_fbScan
  have hds := realizesBounded_fbDeleteSlot
  realize
  all_goals
    rcases d with ⟨⟨fL, sysL⟩, uVal⟩
    obtain ⟨hpre, hv, hfr⟩ := h
    have hwIo : 0 < sysL.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
    try rw [clientState_feistelSplitBoundedProg] at *
    try rw [clientState_fbScanProg _ s hwIo] at *
    first | exact hpre | exact hv | exact hfr |
      exact Nat.one_lt_two_pow (hv.mp_valid.hwEq ▸ hv.mp_valid.w_pos).ne'

/-- `Memory.FramedTriple` specification for `fallbackDeleteProg` (frame `fl.sysL.OwnsAddr`). -/
theorem fallbackDeleteProg_framedTriple {fl : FallbackLayout} {w : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w)
    (hfr : fl.inFrontier s₀.frontier) (hinv : fl.StateInv 0 θ_bkt s₀.mem s_abs)
    (u : Fin fl.U) :
    let fb := extractFallback fl.sysL.mp s₀.mem
    let tl := fb.tailLen
    let slack' :=
      if s_abs u = none ∨ fl.sysL.io.usePaged = 0 ∨
        (extractPageUnperm fl.sysL.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple w s₀ (fallbackDeleteProg ⟨fl.toCtx, u.val⟩)
      (22 * fb.nSide + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2) +
        (3 * tl + 1) * fl.sysL.mp.M + (3 * tl + 179) * fl.sysL.mp.K +
        7 * (tl - fl.sysL.mp.K) + 7 * tl + 1524)
      fl.sysL.OwnsAddr fun _ t =>
        let fb' := extractFallback fl.sysL.mp t.mem
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        fb'.nSide = (if s_abs u = none then fb.nSide else fb.nSide - 1) ∧
        fl.StateInv slack' θ_bkt t.mem (Function.update s_abs u none) ∧
        (fl.sysL.io.usePaged ≠ 0 →
          (extractPagePair fl.sysL.io.pgL t.mem).virtLen fl.sysL.io.partner.side =
            (extractPagePair fl.sysL.io.pgL s₀.mem).virtLen fl.sysL.io.partner.side ∧
          (extractPagePair fl.sysL.io.pgL t.mem).totalItems + (if s_abs u = none then 0 else 1) =
            (extractPagePair fl.sysL.io.pgL s₀.mem).totalItems ∧
          ∀ idx < (extractPagePair fl.sysL.io.pgL s₀.mem).virtLen fl.sysL.io.partner.side,
            slotIoPairAt fl.sysL.io.partner t.mem idx =
              slotIoPairAt fl.sysL.io.partner s₀.mem idx) := by
  dsimp only
  set fb := extractFallback fl.sysL.mp s₀.mem
  set cDel := (3 * fb.tailLen + 1) * fl.sysL.mp.M + (3 * fb.tailLen + 179) * fl.sysL.mp.K +
    7 * (fb.tailLen - fl.sysL.mp.K) + 7 * fb.tailLen + 1522
  have ⟨_, _, hsysFr⟩ := hfr
  unfold fallbackDeleteProg FallbackLayout.toCtx
  dsimp only
  refine (fb_split_scan_bind hv hfr hinv u
    (k := fun _ r => if r.found = 1 then fbDeleteSlotProg (fl.sysL, r.pos) else pure ())
    (c₂ := cDel) fun res hres => ?_).mono
      (by
        dsimp only [fb, cDel]
        omega)
      fun _ _ h => h
  cases hsu : s_abs u with
  | none =>
    simp only [hsu] at hres
    rw [hres, ite_eq_right (by decide : (0 : ℕ) ≠ 1), ite_eq_left rfl, ite_eq_left rfl,
      ite_eq_left (Or.inl rfl)]
    refine (Memory.FramedTriple.pure ⟨hwf, rfl, rfl,
      by
        rw [← hsu, Function.update_eq_self]
        exact hinv,
      fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩⟩).mono (Nat.zero_le cDel) fun _ _ h => h
  | some v_old =>
    simp only [hsu] at hres
    obtain ⟨hr1, hlt, _, how, hpr⟩ := hres
    rw [ite_eq_left hr1]
    simp only [reduceCtorEq, false_or, ↓reduceIte]
    exact (fbDeleteSlotProg_spec hwf hv.sys_valid hsysFr hinv.fb_valid
      (fun _ => hinv.nSide_le.trans hv.N_lt_maxBlks_K.le) hinv.io_inv hinv.refines
      hlt u how (congrArg Prod.fst hpr)).weaken Set.Subset.rfl
        fun _ t ⟨_, hwft, hfrt, hns', hval', hio', href', hpg'⟩ hm =>
          ⟨hwft, hfrt, hns', fallback_sys_stateInv hv hfr hinv hm hval'
            (hns'.symm ▸ (Nat.sub_le _ 1).trans hinv.nSide_le) (hns'.symm ▸ hio')
            (hns'.symm ▸ href'), hpg'⟩

/-! ## Section 5: `fallbackPopAnyProg` -/

/-- `FallbackPool` `popAny` (`0 < nSide`), returning `⟨u.val, v.val⟩` and deleting slot
`nSide - 1` (`¬ReadsWidth`, framing `fl.sysL.OwnsAddr`). -/
def fallbackPopAnyProg : FallbackOpCtx → Memory.Prog FallbackPopAnyResult
  | ctx => do
    let nSide ← Memory.read ctx.sysL.mp.hdrBase
    if 0 < nSide then do
      let last := nSide - 1
      let bLast ← fbOwnerOfProg (ctx.sysL.mp, last)
      let qv ← slotIoReadProg (ctx.sysL.io, last)
      if ctx.feistelL.bBits ≤ ctx.feistelL.w₀ then do
        let qLim := ctx.feistelL.w₀ - ctx.feistelL.bBits
        if qLim < ctx.feistelL.w then
          if qv.1 < 1 <<< qLim then do
            let uVal ← feistelReconBoundedProg (ctx.feistelL, (bLast, qv.1))
            fbDeleteSlotProg (ctx.sysL, last)
            pure ⟨uVal, qv.2⟩
          else pure ⟨0, 0⟩
        else pure ⟨0, 0⟩
      else pure ⟨0, 0⟩
    else pure ⟨0, 0⟩

/-- `fallbackPopAnyProg` preserves the memory frontier when `0 < ctx.sysL.io.pgL.w`. -/
theorem frontier_fallbackPopAnyProg (ctx : FallbackOpCtx) (s : Memory.State)
    (hw : 0 < ctx.sysL.io.pgL.w) :
    ((Memory.spec 0).clientState s (fallbackPopAnyProg ctx)).frontier = s.frontier := by
  unfold fallbackPopAnyProg
  rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
  dsimp only
  split_ifs
  · have hio := (rwConfined_slotIoReadProg (L := ctx.sysL.io)
      (idx := s.mem ctx.sysL.mp.hdrBase - 1) hw Set.Subset.rfl).clientState_eq_of_empty
      (w := 0) (s := s)
    rw [StateTransitionSpec.clientState_bind, clientState_fbOwnerOfProg,
      StateTransitionSpec.clientState_bind, hio]
    split_ifs
    · rw [StateTransitionSpec.clientState_bind, clientState_feistelReconBoundedProg,
        StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
      exact frontier_fbDeleteSlotProg _ s hw
    · rfl
  all_goals
    first
    | rfl
    | (rw [StateTransitionSpec.clientState_bind, clientState_fbOwnerOfProg,
        StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
       exact (rwConfined_slotIoReadProg hw Set.Subset.rfl).frontier_eq)

private theorem feistelReconPre_of_popAny {w bkt qVal : ℕ} {fL : FeistelHashLayout}
    {s : Memory.State} (hpre : FeistelReconPre w (fL, (0, 0)) s)
    (hq : qVal < 2 ^ (fL.w₀ - fL.bBits)) :
    FeistelReconPre w (fL, (bkt, qVal)) s := by
  obtain ⟨hbb, _, rfl, hw₀, hw₀_le, hbc, hM, hoff, hα, hs_lt, _, hc1, htop, hfit⟩ := hpre
  exact ⟨hbb, hq.trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le
      (Nat.sub_le_sub_right hw₀_le _)), rfl, hw₀, hw₀_le, hbc, hM, hoff, hα, hs_lt,
    hq.trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.sub_le _ _)), hc1, htop, hfit⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `fallbackPopAnyProg` (`¬ReadsWidth`). -/
theorem realizesBounded_fallbackPopAny :
    RealizesBounded .exact fallbackPopAnyProg
      (WordEncoding.encode (α := FallbackOpCtx))
      (WordEncoding.encode (α := FallbackPopAnyResult))
      (fun w ctx s => ctx.sysL.Valid w ∧ ctx.sysL.inFrontier s.frontier ∧
        FeistelReconPre w (ctx.feistelL, (0, 0)) s)
      (fun _ _ => 0) := by
  have hfo := realizesBounded_fbOwnerOf
  have hsr := realizesBounded_slotIoRead
  have hfr := realizesBounded_feistelRecon
  have hds := realizesBounded_fbDeleteSlot
  realize
  all_goals
    rcases d with ⟨fL, sysL⟩
    obtain ⟨hv, hfr, hpre⟩ := h
    have hpre' := hpre
    obtain ⟨_, _, rfl, _⟩ := hpre'
    have hhb := (BlockPoolLayout.inFrontier_bounds hfr.1).1
    have hfrW := hmem.frontier_fits
    have hnsW := hmem.mem_fits sysL.mp.hdrBase
    have hwIo : 0 < sysL.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
    have hioS := (rwConfined_slotIoReadProg (L := sysL.io) (idx := s.mem sysL.mp.hdrBase - 1)
      hwIo Set.Subset.rfl).clientState_eq_of_empty (w := 0) (s := s)
    dsimp only at *
    try rw [clientState_fbOwnerOfProg] at *
    rw [hioS] at *
    try rw [clientState_feistelReconBoundedProg] at *
    simp only [Nat.shiftLeft_eq, one_mul] at *
    first
    | exact ⟨hv.mp_valid, hfr.1⟩ | exact hv.io_valid | exact hfr.2 | exact hv | exact hfr
    | exact Nat.pow_lt_pow_right Nat.one_lt_two ‹fL.w₀ - fL.bBits < fL.w›
    | exact feistelReconPre_of_popAny hpre (by assumption)
    | omega

/-- `Memory.FramedTriple` specification for `fallbackPopAnyProg` (`0 < nSide`, frame
`fl.sysL.OwnsAddr`). -/
theorem fallbackPopAnyProg_framedTriple {fl : FallbackLayout} {w : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w)
    (hfr : fl.inFrontier s₀.frontier) (hinv : fl.StateInv 0 θ_bkt s₀.mem s_abs)
    (hpos : 0 < (extractFallback fl.sysL.mp s₀.mem).nSide) :
    let fb := extractFallback fl.sysL.mp s₀.mem
    let tl := fb.tailLen
    let slack' :=
      if fl.sysL.io.usePaged = 0 ∨
        (extractPageUnperm fl.sysL.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple w s₀ (fallbackPopAnyProg fl.toCtx)
      ((3 * tl + 1) * fl.sysL.mp.M + (3 * tl + 179) * fl.sysL.mp.K + 7 * (tl - fl.sysL.mp.K) +
        7 * tl + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 1545)
      fl.sysL.OwnsAddr fun uv t =>
        let fb' := extractFallback fl.sysL.mp t.mem
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        fb'.nSide = fb.nSide - 1 ∧
        (∃ (u : Fin fl.U) (v : Fin fl.V),
          uv = ⟨u.val, v.val⟩ ∧ s_abs u = some v ∧
          fl.StateInv slack' θ_bkt t.mem (Function.update s_abs u none)) ∧
        (fl.sysL.io.usePaged ≠ 0 →
          (extractPagePair fl.sysL.io.pgL t.mem).virtLen fl.sysL.io.partner.side =
            (extractPagePair fl.sysL.io.pgL s₀.mem).virtLen fl.sysL.io.partner.side ∧
          (extractPagePair fl.sysL.io.pgL t.mem).totalItems + 1 =
            (extractPagePair fl.sysL.io.pgL s₀.mem).totalItems ∧
          ∀ idx < (extractPagePair fl.sysL.io.pgL s₀.mem).virtLen fl.sysL.io.partner.side,
            slotIoPairAt fl.sysL.io.partner t.mem idx =
              slotIoPairAt fl.sysL.io.partner s₀.mem idx) := by
  dsimp only
  have ⟨_, hhash, hsysFr⟩ := hfr
  set fb := extractFallback fl.sysL.mp s₀.mem
  set last := fb.nSide - 1
  have hlast_lt : last < fb.nSide := Nat.sub_lt hpos Nat.one_pos
  have hhdrFr := (BlockPoolLayout.inFrontier_bounds hsysFr.1).1
  have hbw_pos := bWhp_pos_of_valid hv
  have hbw_le_kb := bWhp_le_keyBits hv.N_le_U
  have hkb_le_w : keyBits fl.U ≤ w := Nat.clog_le_of_le_pow hv.fits_U.le
  have hrw_eq : w0Whp fl.U = keyBits fl.U := max_eq_right (hbw_pos.trans_le hbw_le_kb)
  obtain ⟨hu_lt, hv_lt, hfb_u, hkq_u, hs_top⟩ := hinv.refines.slot_key_val hlast_lt
  let u_top : Fin fl.U :=
    ⟨feistelReconstruct (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
      (fb.owner last) (slotIoPairAt fl.sysL.io s₀.mem last).1, hu_lt⟩
  have hq_sh : (slotIoPairAt fl.sysL.io s₀.mem last).1 < 1 <<< (w0Whp fl.U - bWhp fl.N) := by
    rw [congrArg (· - bWhp fl.N) hrw_eq, Nat.shiftLeft_eq, one_mul, ← hkq_u,
      ← Nat.eq_sub_of_add_eq (quotBitsWhp_add_bWhp hv.N_le_U)]
    exact keyQuotient_lt_pow hv u_top
  have how := fbOwnerOfProg_framedTriple (p := last) hv.sys_valid.mp_valid hsysFr.1
  have hsr := hv.sys_valid.io_valid.hwEq ▸ slotIoReadProg_framedTriple
    (hv.sys_valid.io_valid.hwEq ▸ hv.sys_valid.io_valid) hsysFr.2 hinv.io_inv hlast_lt
  have hwFl : fl.feistelLayout.w = w := hv.sys_valid.mp_valid.hwEq.symm
  have hrc := hwFl ▸ feistelReconBoundedProg_framedTriple (U := fl.U) (L := fl.feistelLayout)
    (s := s₀) (bkt := fb.owner last) (qVal := (slotIoPairAt fl.sysL.io s₀.mem last).1)
    hv.sys_valid.mp_valid.w_pos (w0Whp_pos fl.U) (hkq_u ▸ (Nat.div_le_self _ _).trans_lt hu_lt)
    rfl hinv.seed_bkt hhash
  dsimp only [FallbackLayout.feistelLayout] at hrc
  have hds := fbDeleteSlotProg_spec hwf hv.sys_valid hsysFr hinv.fb_valid
    (fun _ => hinv.nSide_le.trans hv.N_lt_maxBlks_K.le) hinv.io_inv hinv.refines hlast_lt
    u_top hfb_u.symm hkq_u.symm
  obtain ⟨_, t, -, -, hds', hm, _, hwft, hfrt, hns', hval', hio', href', hpg'⟩ := hds.exists_eq
  have hw_lt : w0Whp fl.U - bWhp fl.N < fl.sysL.mp.w := by
    rw [← hv.sys_valid.mp_valid.hwEq, hrw_eq]
    exact Nat.lt_of_lt_of_le (Nat.sub_lt (hbw_pos.trans_le hbw_le_kb) hbw_pos) hkb_le_w
  set cDel := (3 * fb.tailLen + 1) * fl.sysL.mp.M + (3 * fb.tailLen + 179) * fl.sysL.mp.K +
    7 * (fb.tailLen - fl.sysL.mp.K) + 7 * fb.tailLen + 1522
  unfold fallbackPopAnyProg FallbackLayout.toCtx FallbackLayout.feistelLayout
  dsimp only at *
  refine Memory.FramedTriple.mono
    (c := (3 + (18 + ((1 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) + (cDel + 0)))) + 1) ?_
    (by
      dsimp only [fb, cDel]
      omega)
    fun _ _ h => h
  repeat' framed_triple_step [show s₀.mem fl.sysL.mp.hdrBase = fb.nSide from rfl, hpos,
    hrw_eq ▸ hbw_le_kb, hw_lt, hq_sh]
  exact ⟨hwft, hfrt, hns', ⟨u_top, ⟨(slotIoPairAt fl.sysL.io s₀.mem last).2, hv_lt⟩, rfl,
    hs_top, fallback_sys_stateInv hv hfr hinv hm hval'
      (hns'.symm ▸ (Nat.sub_le _ 1).trans hinv.nSide_le) (hns'.symm ▸ hio')
      (hns'.symm ▸ href')⟩, hpg'⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
