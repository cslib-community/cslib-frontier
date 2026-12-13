/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTierProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Large-Epoch 3-Tier Probe and Query Programs (`LargeEpochProbeProg`)

Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 4–6) stacked atop
`LargeEpochTierProg`: full read-only 3-tier `fastProbeProg` (`BufCur` → `BufOld` during
`subStep < Q / 2` → `BTree`) and `fastQueryProg`, certified with `Memory.FramedTriple`
(`S = ∅`, exact on all hash seeds) and parameter-free `RealizesBounded .exact` (`¬ReadsWidth`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochKeyArgs`,
  `FastProbeResult`, `FastQueryResult`: word-encoded input/result records for `fastProbeProg` and
  `fastQueryProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastProbeProg`,
  `fastQueryProg`: read-only 3-tier probe and dictionary query programs (`S = ∅`, `¬ReadsWidth`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastProbeProg_framedTriple`,
  `realizesBounded_fastProbe`, `clientState_fastProbeProg`: exact `Memory.FramedTriple` (`S = ∅`),
  parameter-free `RealizesBounded .exact`, and state-preservation certificates for `fastProbeProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastQueryProg_framedTriple`,
  `realizesBounded_fastQuery`, `clientState_fastQueryProg`: exact `Memory.FramedTriple` (`S = ∅`),
  parameter-free `RealizesBounded .exact`, and state-preservation certificates for `fastQueryProg`.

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

/-! ## Section 1: Tier-3 Tail and Miss-`BufCur` Helpers -/

/-- Two-word key-operation arguments `(pBase, key)` for `fastProbeProg` and `fastQueryProg`. -/
structure FastEpochKeyArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Abstract key word `u_val` (possibly out of bounds `≥ U`, guarded at runtime). -/
  key : ℕ
  deriving DecidableEq

/-- Faithful 2-word register encoding of `FastEpochKeyArgs`. -/
word_enc_structure encFastEpochKeyArgs : FastEpochKeyArgs where
  pBase : wordWords, key : wordWords

instance : WordEncoding FastEpochKeyArgs := ⟨2, encFastEpochKeyArgs⟩

/-- Five-word 3-tier probe result `(tierHit, rKeyColl, bkt, hitLoc, hitVal)`. -/
structure FastProbeResult where
  /-- Hit tier indicator (`0` = miss, `1` = `BufCur`, `2` = `BufOld`, `3` = `BTree`). -/
  tierHit : ℕ
  /-- Reduced-key collision flag (`1` if a reduced-key collision occurred in `BufCur`/`BufOld`). -/
  rKeyColl : ℕ
  /-- Feistel bucket index `b` (`0` when `key ≥ U`). -/
  bkt : ℕ
  /-- Matched bucket-local slot index (`0` on miss). -/
  hitLoc : ℕ
  /-- Matched value word (`0` on miss). -/
  hitVal : ℕ
  deriving DecidableEq

/-- Faithful 5-word register encoding of `FastProbeResult`. -/
word_enc_structure encFastProbeResult : FastProbeResult where
  tierHit : wordWords, rKeyColl : wordWords, bkt : wordWords,
  hitLoc : wordWords, hitVal : wordWords

instance : WordEncoding FastProbeResult := ⟨5, encFastProbeResult⟩

/-- Two-word dictionary lookup result `(found, val)` returned by `fastQueryProg`. -/
structure FastQueryResult where
  /-- Membership flag (`0` = `none`, `1` = `some val`). -/
  found : ℕ
  /-- Stored value word (`0` when `found = 0`). -/
  val : ℕ
  deriving DecidableEq

/-- Faithful 2-word register encoding of `FastQueryResult`. -/
word_enc_structure encFastQueryResult : FastQueryResult where
  found : wordWords, val : wordWords

instance : WordEncoding FastQueryResult := ⟨2, encFastQueryResult⟩

private structure FastProbeBTreeTailArgs where
  pBase : ℕ
  key : ℕ
  b : ℕ
  qU : ℕ
  coll : ℕ
  deriving DecidableEq

private word_enc_structure encFastProbeBTreeTailArgs : FastProbeBTreeTailArgs where
  pBase : wordWords, key : wordWords, b : wordWords, qU : wordWords, coll : wordWords

private instance : WordEncoding FastProbeBTreeTailArgs := ⟨5, encFastProbeBTreeTailArgs⟩

private def fastProbeBTreeTailProg : FastProbeBTreeTailArgs → Memory.Prog FastProbeResult
  | args => do
    let c3 ← fastCheckBTreeProg ⟨args.pBase, args.key, args.b, args.qU⟩
    if c3.found = 1 then
      pure ⟨3, args.coll, args.b, c3.loc, c3.val⟩
    else
      pure ⟨0, args.coll, args.b, 0, 0⟩

private theorem realizesBounded_fastProbeBTreeTail :
    RealizesBounded .exact fastProbeBTreeTailProg
      (WordEncoding.encode (α := FastProbeBTreeTailArgs))
      (WordEncoding.encode (α := FastProbeResult))
      (fun w args s => FastEpochQueryPre w args.pBase s) (fun _ _ => 0) := by
  have hcb := realizesBounded_fastCheckBTree
  realize
  all_goals
    rcases d with ⟨pBase, u_val, b, q_u, coll⟩
    obtain ⟨fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
    first
    | exact ⟨fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩
    | (obtain ⟨hw11, _⟩ := FastProgPre.pBase_bound ⟨fl, rfl, hinv.ready hv rfl⟩
       have hpow2 : 4 ≤ 2 ^ w :=
         (by decide : 4 ≤ 2 ^ 11).trans (Nat.pow_le_pow_right (by decide) hw11)
       wram_omega)

private structure FastProbeMissCurArgs where
  pBase : ℕ
  key : ℕ
  curRole : ℕ
  c1Coll : ℕ
  b : ℕ
  qU : ℕ
  rk : ℕ
  deriving DecidableEq

private word_enc_structure encFastProbeMissCurArgs : FastProbeMissCurArgs where
  pBase : wordWords, key : wordWords, curRole : wordWords, c1Coll : wordWords,
  b : wordWords, qU : wordWords, rk : wordWords

private instance : WordEncoding FastProbeMissCurArgs := ⟨7, encFastProbeMissCurArgs⟩

private def fastProbeMissCurProg : FastProbeMissCurArgs → Memory.Prog FastProbeResult
  | args => do
    let sub ← fastReadMetaProg (args.pBase, 4)
    let qMax ← Memory.read (args.pBase + 23)
    if sub < (qMax >>> 1) then do
      let c2 ← fastCheckTrieRoleProg ⟨args.pBase, 1 - args.curRole, args.rk, args.b, args.qU⟩
      if c2.found = 1 then
        pure ⟨2, 0, args.b, c2.loc, c2.val⟩
      else if args.c1Coll = 1 then
        fastProbeBTreeTailProg ⟨args.pBase, args.key, args.b, args.qU, 1⟩
      else if c2.coll = 1 then
        fastProbeBTreeTailProg ⟨args.pBase, args.key, args.b, args.qU, 1⟩
      else
        fastProbeBTreeTailProg ⟨args.pBase, args.key, args.b, args.qU, 0⟩
    else
      fastProbeBTreeTailProg ⟨args.pBase, args.key, args.b, args.qU, args.c1Coll⟩

private def FastProbeMissCurPre (w : ℕ) (args : FastProbeMissCurArgs)
    (s : Memory.State) : Prop :=
  ∃ (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (hu : args.key < fl.U),
    fl.pBase = args.pBase ∧ fl.Valid w s.frontier ∧
    FastEpochInv fl bp slack θ_bkt θ_fp s.mem s_abs ∧
    args.curRole = (extractFastMeta fl s.mem).curBufRole ∧
    args.b = feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) args.key ∧
    args.qU = keyQuotient (bWhp fl.N) args.key ∧
    args.rk = fpReducedKey fl.c fl.U fl.N θ_fp ⟨args.key, hu⟩

private theorem realizesBounded_fastProbeMissCur :
    RealizesBounded .exact fastProbeMissCurProg
      (WordEncoding.encode (α := FastProbeMissCurArgs))
      (WordEncoding.encode (α := FastProbeResult))
      FastProbeMissCurPre (fun _ _ => 0) := by
  have hrm := realizesBounded_fastReadMeta
  have hct := realizesBounded_fastCheckTrieRole
  have htl := realizesBounded_fastProbeBTreeTail
  realize
  all_goals
    rcases d with ⟨pBase, u_val, curRole, c1Coll, b, q_u, rk⟩
    dsimp only [FastProbeMissCurPre] at h
    obtain ⟨fl, bp, slack, θ_bkt, θ_fp, s_abs, hu, rfl, hv, hinv, rfl, rfl, rfl, rfl⟩ := h
    have hr := hinv.ready hv rfl
    obtain ⟨hw11, hp⟩ := FastProgPre.pBase_bound ⟨fl, rfl, hr⟩
    have hpow2 : 4 ≤ 2 ^ w :=
      (by decide : 4 ≤ 2 ^ 11).trans (Nat.pow_le_pow_right (by decide) hw11)
    have h23 : s.mem (fl.pBase + 23) = qEpochWhp fl.N := hinv.param_table 23 (by decide)
    have hsub : s.mem (fl.metaBase + 4) = (extractFastMeta fl s.mem).subStep := rfl
    obtain ⟨_, _, _, hrm_res, hrm_st⟩ :=
      framedTriple_iff_realization.mp (fastReadMetaProg_framedTriple hr (by decide : 4 < 18))
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq6, _, _⟩ :=
      largeEpoch_param_bounds hv.thresh_le (hv.N_le_U.trans_lt hv.fits_U)
    have hq_lt : qEpochWhp fl.N < 2 ^ w :=
      (by omega : qEpochWhp fl.N < fl.N).trans (hv.N_le_U.trans_lt hv.fits_U)
    have hrole_lt := hinv.role_lt
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      hrm_st, hrm_res, h23, hsub, Nat.shiftRight_one] at *
    first
    | exact ⟨fl, rfl, hr⟩
    | exact hmem.fits_of_lt_frontier (lt_of_lt_of_le (by omega) hp)
    | omega
    | wram_omega
    | exact ⟨fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩
    | (obtain ⟨curTr, oldTr, mapCur, mapOld, mapBTree, htiers⟩ := hinv.tiers
       have hsub_lt : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2 := by omega
       obtain ⟨hv_old, _, _, _, _, hold_snd⟩ := by
         simpa only [hsub_lt, ↓reduceIte] using htiers.old_half
       obtain ⟨hbp_rep, hbp_bal, _⟩ := hinv.bp_inv
       have hsnd_old := fun rk' b' loc' hm' => (hold_snd rk' b' loc' hm').2
       first
       | exact ⟨fl, bp, oldTr, mapOld, rfl, hr, fpReducedKey_lt fl.c fl.U fl.N θ_fp ⟨u_val, hu⟩,
           hbp_rep, hbp_bal.core, htiers.old_mem_rep, hv_old,
           fun _ _ _ hm' =>
             let ⟨hb', hloc', _⟩ := hsnd_old _ _ _ hm'
             ⟨hb', hloc'⟩⟩
       | (obtain ⟨_, _, _, hct_st, _⟩ := framedTriple_iff_realization.mp
            (fastCheckTrieRoleProg_framedTriple (role := 1 - (extractFastMeta fl s.mem).curBufRole)
              hv hinv htiers.old_mem_rep hv_old hsnd_old ⟨u_val, hu⟩)
          simp only [StateTransitionSpec.clientState, hct_st] at *
          exact ⟨fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩))

private theorem fastProbeBTreeTail_hit_ft {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack loc_u : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s : Memory.State} {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (u : Fin fl.U)
    (hbt_tier : FastBTreeSliceInv fl bp θ_bkt θ_fp s.mem mapCur mapOld
      (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val)
      (hinv.bkt_meta_bounds _ (feistelBucket_lt (bWhp fl.N) _ u.val)).bktSalt_lt
      (mapBTree (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val)))
    (hkey_u : fastKeyAt fl bp θ_bkt s.mem
      (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val) loc_u = u.val)
    (hm_bt : mapBTree (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val)
      (fpHash fl.c fl.U fl.N θ_fp
        ⟨(extractFastMeta fl s.mem).bktSalt
            (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val),
          (hinv.bkt_meta_bounds _ (feistelBucket_lt (bWhp fl.N) _ u.val)).bktSalt_lt⟩ u) =
      some loc_u)
    (coll : ℕ) :
    let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    let q_u := keyQuotient (bWhp fl.N) u.val
    Memory.FramedTriple w s
      (fastProbeBTreeTailProg ⟨fl.pBase, u.val, b, q_u, coll⟩)
      (365 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun res t =>
        t = s ∧ loc_u < bp.bktCount b ∧
        res = ⟨3, coll, b, loc_u, (fl.sysL.bpPairAt bp s.mem b loc_u).2⟩ := by
  have hbt := fastCheckBTreeProg_framedTriple hv hinv u hbt_tier
  dsimp only at hbt ⊢
  rw [hm_bt] at hbt
  dsimp only at hbt
  simp only [hkey_u, ↓reduceIte] at hbt
  unfold fastProbeBTreeTailProg
  refine (Memory.FramedTriple.bind_same (c₂ := 0)
    (hbt.mono le_rfl fun c3 t ⟨ht, hloc, hc3⟩ => ?_)).mono le_rfl fun _ _ h => h
  rw [ht, hc3]
  exact Memory.FramedTriple.pure ⟨rfl, hloc, rfl⟩

private theorem fastProbeBTreeTail_miss_ft {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s : Memory.State} {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (u : Fin fl.U)
    (hbt_tier : FastBTreeSliceInv fl bp θ_bkt θ_fp s.mem mapCur mapOld
      (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val)
      (hinv.bkt_meta_bounds _ (feistelBucket_lt (bWhp fl.N) _ u.val)).bktSalt_lt
      (mapBTree (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val)))
    (hno : ∀ loc' < bp.bktCount
        (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val),
      fastKeyAt fl bp θ_bkt s.mem
        (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val) loc' ≠ u.val)
    (coll : ℕ) :
    let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    let q_u := keyQuotient (bWhp fl.N) u.val
    Memory.FramedTriple w s
      (fastProbeBTreeTailProg ⟨fl.pBase, u.val, b, q_u, coll⟩)
      (365 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun res t =>
        t = s ∧ res = ⟨0, coll, b, 0, 0⟩ := by
  have hbt := fastCheckBTreeProg_framedTriple hv hinv u hbt_tier
  dsimp only at hbt ⊢
  set b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
  set salt_fin : Fin (sMaxWhp fl.c fl.N) :=
    ⟨(extractFastMeta fl s.mem).bktSalt b,
      (hinv.bkt_meta_bounds b (feistelBucket_lt (bWhp fl.N) _ u.val)).bktSalt_lt⟩
  have hcb_zero : Memory.FramedTriple w s
      (fastCheckBTreeProg ⟨fl.pBase, u.val, b, keyQuotient (bWhp fl.N) u.val⟩)
      (365 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun res t =>
        t = s ∧ res = (⟨0, 0, 0⟩ : FastCheckBTreeResult) := by
    cases hm : mapBTree b (fpHash fl.c fl.U fl.N θ_fp salt_fin u) with
    | none =>
      rw [hm] at hbt
      exact hbt
    | some loc' =>
      obtain ⟨hloc', _⟩ := hbt_tier.sound _ loc' hm
      rw [hm] at hbt
      dsimp only at hbt
      by_cases hkeq : fastKeyAt fl bp θ_bkt s.mem b loc' = u.val
      · exact absurd hkeq (hno loc' hloc')
      · simp only [b, hkeq, ↓reduceIte] at hbt
        exact hbt
  unfold fastProbeBTreeTailProg
  refine (Memory.FramedTriple.bind_same (c₂ := 0)
    (hcb_zero.mono le_rfl fun c3 t ⟨ht, hc3⟩ => ?_)).mono le_rfl fun _ _ h => h
  rw [ht, hc3]
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private theorem fastProbeMissCur_prefix_ft {fl : FastEpochLayout}
    {w u_val curRole c1Coll b q_u rk : ℕ} {s : Memory.State} {c : ℕ}
    {Q : FastProbeResult → Memory.State → Prop}
    (hr : FastLayoutReady w fl s)
    (hthen : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2 →
      Memory.FramedTriple w s
        (do let c2 ← fastCheckTrieRoleProg ⟨fl.pBase, 1 - curRole, rk, b, q_u⟩
            if c2.found = 1 then pure ⟨2, 0, b, c2.loc, c2.val⟩
            else if c1Coll = 1 then fastProbeBTreeTailProg ⟨fl.pBase, u_val, b, q_u, 1⟩
            else if c2.coll = 1 then fastProbeBTreeTailProg ⟨fl.pBase, u_val, b, q_u, 1⟩
            else fastProbeBTreeTailProg ⟨fl.pBase, u_val, b, q_u, 0⟩) c ∅ Q)
    (helse : ¬ (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2 →
      Memory.FramedTriple w s (fastProbeBTreeTailProg ⟨fl.pBase, u_val, b, q_u, c1Coll⟩) c ∅ Q) :
    Memory.FramedTriple w s
      (fastProbeMissCurProg ⟨fl.pBase, u_val, curRole, c1Coll, b, q_u, rk⟩)
      (3 + c) ∅ Q := by
  have hp_fr : fl.pBase + 64 ≤ s.frontier :=
    hr.1.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hr.1.meta_frontier)
  have h23 : s.mem (fl.pBase + 23) = qEpochWhp fl.N := by
    obtain ⟨_, hpt, _⟩ := hr
    exact hpt 23 (by decide)
  have hrm4 := fastReadMetaProg_framedTriple hr (by decide : 4 < 18)
  unfold fastProbeMissCurProg
  refine (Memory.FramedTriple.bind_same (c₂ := c + 1) (hrm4.mono le_rfl fun sub t ⟨hsub, ht⟩ => by
    rw [ht, hsub]
    refine Memory.FramedTriple.read_bind (c := c) (a := fl.pBase + 23) (by omega) ?_
    rw [h23, Nat.shiftRight_one]
    exact Memory.FramedTriple.ite hthen helse)).mono (by omega) fun _ _ h => h

private theorem fastProbeMissCur_hit_ft {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s : Memory.State} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree : ℕ → ℕ → Option ℕ}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (u : Fin fl.U) {v : Fin fl.V} {loc_u : ℕ}
    (hloc_u : loc_u < bp.bktCount (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val))
    (hkey_u : fastKeyAt fl bp θ_bkt s.mem
      (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val) loc_u = u.val)
    (hpair_u : fl.sysL.bpPairAt bp s.mem
      (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val) loc_u =
      (keyQuotient (bWhp fl.N) u.val, v.val))
    (hnot_cur : mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) ≠ some
      (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val, loc_u))
    (c1Coll : ℕ) :
    let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    let q_u := keyQuotient (bWhp fl.N) u.val
    let rk := fpReducedKey fl.c fl.U fl.N θ_fp u
    Memory.FramedTriple w s
      (fastProbeMissCurProg
        ⟨fl.pBase, u.val, (extractFastMeta fl s.mem).curBufRole, c1Coll, b, q_u, rk⟩)
      (444 + 2 * cTabWhp fl.c + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun res t =>
        t = s ∧ res.bkt = b ∧
        (res.tierHit = 2 ∨ res.tierHit = 3) ∧
        res.hitLoc < bp.bktCount b ∧ res.hitVal = v.val ∧
        fastKeyAt fl bp θ_bkt s.mem b res.hitLoc = u.val ∧
        fl.sysL.bpPairAt bp s.mem b res.hitLoc = (q_u, v.val) := by
  dsimp only
  set b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
  have hb_lt := feistelBucket_lt (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
  have hr := hinv.ready hv rfl
  obtain ⟨u_w, hkey_w, htier_w⟩ := htiers.complete _ hb_lt loc_u hloc_u
  rw [Fin.ext (hkey_w.symm.trans hkey_u)] at htier_w
  rcases htier_w with hm_c | hm_o | hm_b
  · exact absurd hm_c hnot_cur
  · have hsub_lt : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2 := by
      by_contra hge
      have hhalf := htiers.old_half
      simp only [hge, ↓reduceIte] at hhalf
      exact Option.some_ne_none _ (hm_o.symm.trans (congrFun hhalf.1 _))
    obtain ⟨hv_old, _, _, _, _, hold_snd⟩ := by
      simpa only [hsub_lt, ↓reduceIte] using htiers.old_half
    have hchk := (fastCheckTrieRoleProg_framedTriple
      (role := 1 - (extractFastMeta fl s.mem).curBufRole) hv hinv htiers.old_mem_rep hv_old
      (fun rk' b' loc' hm' => (hold_snd rk' b' loc' hm').2) u).mono le_rfl
      fun res t ⟨ht, hres⟩ =>
        show res = (⟨1, 0, loc_u, (fl.sysL.bpPairAt bp s.mem b loc_u).2⟩ : FastCheckTrieResult) ∧
            t = s by
          rw [hm_o] at hres
          simp only [b, hkey_u, ↓reduceIte] at hres
          obtain ⟨_, _, hres_hit⟩ := hres
          exact ⟨hres_hit, ht⟩
    refine (fastProbeMissCur_prefix_ft hr (c := 76 + 2 * cTabWhp fl.c) (fun _ =>
      Memory.FramedTriple.bind_same (c₂ := 0) (hchk.mono le_rfl fun c2 t ⟨hc2, ht⟩ => by
        simp only [ht, hc2, ↓reduceIte]
        exact Memory.FramedTriple.pure
          ⟨rfl, rfl, Or.inl rfl, hloc_u, congrArg Prod.snd hpair_u, hkey_u, hpair_u⟩))
      (fun hge => absurd hsub_lt hge)).mono (by omega) fun _ _ h => h
  · have hbt_i := htiers.bt_tier _ hb_lt
    have htail' (c : ℕ) := (fastProbeBTreeTail_hit_ft hv hinv u hbt_i hkey_u hm_b c).mono
      (Q' := fun res t => t = s ∧ res.bkt = b ∧ (res.tierHit = 2 ∨ res.tierHit = 3) ∧
        res.hitLoc < bp.bktCount b ∧ res.hitVal = v.val ∧
        fastKeyAt fl bp θ_bkt s.mem b res.hitLoc = u.val ∧
        fl.sysL.bpPairAt bp s.mem b res.hitLoc = (keyQuotient (bWhp fl.N) u.val, v.val))
      le_rfl fun _ _ ⟨ht', hloc', hres'⟩ => by
        rw [hres']
        exact ⟨ht', rfl, Or.inr rfl, hloc', congrArg Prod.snd hpair_u, hkey_u, hpair_u⟩
    by_cases hsub_lt : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2
    · obtain ⟨hv_old, _, _, _, _, hold_snd⟩ := by
        simpa only [hsub_lt, ↓reduceIte] using htiers.old_half
      obtain ⟨_, u_bt, _, hkey_bt, _, hm_o_disj⟩ := hbt_i.sound _ loc_u hm_b
      have hchk := (fastCheckTrieRoleProg_miss_or_coll
        (role := 1 - (extractFastMeta fl s.mem).curBufRole) hv hinv htiers.old_mem_rep hv_old
        (fun rk' b' loc' hm' => (hold_snd rk' b' loc' hm').2) u
        (Fin.ext (hkey_bt.symm.trans hkey_u) ▸ hm_o_disj)).mono
        (Q' := fun res t => ∃ coll, res = (⟨0, coll, 0, 0⟩ : FastCheckTrieResult) ∧ t = s)
        le_rfl fun res t ⟨ht, hdisj⟩ =>
          hdisj.elim (fun h => ⟨0, h.1, ht⟩) (fun h => ⟨1, h.1, ht⟩)
      refine (fastProbeMissCur_prefix_ft hr (fun _ =>
        Memory.FramedTriple.bind_same (hchk.mono le_rfl fun c2 t ⟨coll, hc2, ht⟩ => by
          simp only [ht, hc2, Nat.zero_ne_one, ↓reduceIte]
          exact Memory.FramedTriple.ite (fun _ => htail' 1)
            (fun _ => Memory.FramedTriple.ite (fun _ => htail' 1) (fun _ => htail' 0))))
        (fun hge => absurd hsub_lt hge)).mono (by omega) fun _ _ h => h
    · refine (fastProbeMissCur_prefix_ft hr (fun hlt => absurd hlt hsub_lt)
        (fun _ => htail' c1Coll)).mono (by omega) fun _ _ h => h

private theorem collWitness_of_slot {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {slack b' loc' : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {mem : ℕ → ℕ} {s_abs : Fin fl.U → Option (Fin fl.V)}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp mem s_abs) {u : Fin fl.U}
    (hsnd : b' < numBucketsWhp fl.N ∧ loc' < bp.bktCount b' ∧
      ∃ u' : Fin fl.U, fpReducedKey fl.c fl.U fl.N θ_fp u' = fpReducedKey fl.c fl.U fl.N θ_fp u ∧
        fastKeyAt fl bp θ_bkt mem b' loc' = u'.val)
    (hkey_ne : fastKeyAt fl bp θ_bkt mem b' loc' ≠ u.val) :
    ∃ u' : Fin fl.U, u' ≠ u ∧ s_abs u' ≠ none ∧
      fpReducedKey fl.c fl.U fl.N θ_fp u' = fpReducedKey fl.c fl.U fl.N θ_fp u := by
  obtain ⟨hb', hloc', u', hfp', hkey'⟩ := hsnd
  obtain ⟨u_s, _, hu_s, _, _, _, hs_u_s⟩ := hinv.bktSlot_refines hb' hloc'
  have hu_eq : u' = u_s := Fin.ext (hkey'.symm.trans hu_s.symm)
  refine ⟨u', fun h => hkey_ne (h ▸ hkey'), ?_, hfp'⟩
  rw [hu_eq, hs_u_s]
  exact Option.some_ne_none _

private theorem fastProbeMissCur_none_ft {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s : Memory.State} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree : ℕ → ℕ → Option ℕ}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (u : Fin fl.U) (hs_u : s_abs u = none) (c1Coll : ℕ)
    (hc1 : c1Coll = 0 ∨
      (c1Coll = 1 ∧ ∃ u' : Fin fl.U, u' ≠ u ∧ s_abs u' ≠ none ∧
        fpReducedKey fl.c fl.U fl.N θ_fp u' = fpReducedKey fl.c fl.U fl.N θ_fp u)) :
    let fm := extractFastMeta fl s.mem
    let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    let q_u := keyQuotient (bWhp fl.N) u.val
    let rk := fpReducedKey fl.c fl.U fl.N θ_fp u
    Memory.FramedTriple w s
      (fastProbeMissCurProg ⟨fl.pBase, u.val, fm.curBufRole, c1Coll, b, q_u, rk⟩)
      (444 + 2 * cTabWhp fl.c + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun res t =>
        t = s ∧ res.bkt = b ∧ res.tierHit = 0 ∧ res.hitLoc = 0 ∧ res.hitVal = 0 ∧
        res.rKeyColl ≤ 1 ∧
        (res.rKeyColl = 0 →
          c1Coll = 0 ∧ (fm.subStep < qEpochWhp fl.N / 2 → mapOld rk = none)) ∧
        (res.rKeyColl = 1 →
          ∃ u' : Fin fl.U, u' ≠ u ∧ s_abs u' ≠ none ∧
            fpReducedKey fl.c fl.U fl.N θ_fp u' = rk) := by
  dsimp only
  have hb_lt := feistelBucket_lt (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
  have hr := hinv.ready hv rfl
  have hno := hinv.no_bktSlot_of_none hs_u
  have htail := fastProbeBTreeTail_miss_ft hv hinv u (htiers.bt_tier _ hb_lt) (hno _ hb_lt)
  let Q' : FastProbeResult → Memory.State → Prop := fun res t =>
    t = s ∧ res.bkt = feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val ∧
    res.tierHit = 0 ∧ res.hitLoc = 0 ∧ res.hitVal = 0 ∧ res.rKeyColl ≤ 1 ∧
    (res.rKeyColl = 0 → c1Coll = 0 ∧ ((extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2 →
      mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) = none)) ∧
    (res.rKeyColl = 1 → ∃ u' : Fin fl.U, u' ≠ u ∧ s_abs u' ≠ none ∧
      fpReducedKey fl.c fl.U fl.N θ_fp u' = fpReducedKey fl.c fl.U fl.N θ_fp u)
  have htail' (c : ℕ) (hle : c ≤ 1)
      (h0 : c = 0 → c1Coll = 0 ∧ ((extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2 →
        mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) = none))
      (h1 : c = 1 → ∃ u' : Fin fl.U, u' ≠ u ∧ s_abs u' ≠ none ∧
        fpReducedKey fl.c fl.U fl.N θ_fp u' = fpReducedKey fl.c fl.U fl.N θ_fp u) :
      Memory.FramedTriple w s _ (365 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ Q' :=
    (htail c).mono le_rfl fun _ _ ⟨ht, hres⟩ => hres ▸ ⟨ht, rfl, rfl, rfl, rfl, hle, h0, h1⟩
  by_cases hsub_lt : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2
  · obtain ⟨hv_old, _, _, _, _, hold_snd⟩ := by
      simpa only [hsub_lt, ↓reduceIte] using htiers.old_half
    have hchk_base := fastCheckTrieRoleProg_framedTriple
      (role := 1 - (extractFastMeta fl s.mem).curBufRole) hv hinv htiers.old_mem_rep hv_old
      (fun rk' b' loc' hm' => (hold_snd rk' b' loc' hm').2) u
    cases hm_o : mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) with
    | none =>
      refine (fastProbeMissCur_prefix_ft hr (Q := Q') (fun _ =>
        Memory.FramedTriple.bind_same (hchk_base.mono le_rfl fun res t ⟨ht, hres⟩ => by
          rw [hm_o] at hres
          simp only [ht, hres, Nat.zero_ne_one, ↓reduceIte]
          rcases hc1 with rfl | ⟨rfl, hw1⟩
          · simp only [Nat.zero_ne_one, ↓reduceIte]
            exact htail' 0 (by decide) (fun _ => ⟨rfl, fun _ => hm_o⟩)
              (fun h => absurd h (by decide))
          · simp only [↓reduceIte]
            exact htail' 1 le_rfl (fun h => absurd h (by decide)) (fun _ => hw1)))
        (fun hge => absurd hsub_lt hge)).mono (by omega) fun _ _ h => by
          simpa only [Q', hm_o] using h
    | some p' =>
      rcases p' with ⟨b', loc'⟩
      obtain ⟨_, hb', hloc', hsnd_rest⟩ := hold_snd _ b' loc' hm_o
      have hkey_ne := hno b' hb' loc' hloc'
      have hw1 := collWitness_of_slot hinv ⟨hb', hloc', hsnd_rest⟩ hkey_ne
      refine (fastProbeMissCur_prefix_ft hr (Q := Q') (fun _ =>
        Memory.FramedTriple.bind_same (hchk_base.mono le_rfl fun res t ⟨ht, hres⟩ => by
          rw [hm_o] at hres
          dsimp only at hres
          rw [ite_eq_right hkey_ne] at hres
          simp only [ht, hres.1, Nat.zero_ne_one, ↓reduceIte]
          have ht1 := htail' 1 le_rfl (fun h => absurd h (by decide)) (fun _ => hw1)
          exact Memory.FramedTriple.ite (fun _ => ht1) (fun _ => ht1)))
        (fun hge => absurd hsub_lt hge)).mono (by omega) fun _ _ h => by
          simpa only [Q', hm_o] using h
  · exact (fastProbeMissCur_prefix_ft hr (Q := Q') (fun hlt => absurd hlt hsub_lt) (fun _ => by
      rcases hc1 with rfl | ⟨rfl, hw1⟩
      · exact htail' 0 (by decide) (fun _ => ⟨rfl, fun hlt => absurd hlt hsub_lt⟩)
          fun h => absurd h (by decide)
      · exact htail' 1 le_rfl (fun h => absurd h (by decide)) fun _ => hw1)).mono
      (by omega) fun _ _ h => h

/-! ## Section 2: Full 3-Tier `fastProbeProg` and `fastQueryProg` -/

/-- Full read-only 3-tier probe `fastProbeProg args` (`S = ∅`, `¬ReadsWidth`). -/
def fastProbeProg : FastEpochKeyArgs → Memory.Prog FastProbeResult
  | args => do
    let uMax ← Memory.read (args.pBase + 46)
    if args.key ≤ uMax then do
      let bq ← fastFeistelSplitProg (args.pBase, args.key)
      let rk ← fastRKeyProg (args.pBase, args.key)
      let curRole ← fastReadMetaProg (args.pBase, 3)
      if curRole < 2 then do
        let c1 ← fastCheckTrieRoleProg ⟨args.pBase, curRole, rk, bq.1, bq.2⟩
        if c1.found = 1 then
          pure ⟨1, 0, bq.1, c1.loc, c1.val⟩
        else
          fastProbeMissCurProg ⟨args.pBase, args.key, curRole, c1.coll, bq.1, bq.2, rk⟩
      else
        pure ⟨0, 0, bq.1, 0, 0⟩
    else
      pure ⟨0, 0, 0, 0, 0⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `fastProbeProg`. -/
theorem realizesBounded_fastProbe :
    RealizesBounded .exact fastProbeProg
      (WordEncoding.encode (α := FastEpochKeyArgs))
      (WordEncoding.encode (α := FastProbeResult))
      (fun w args s => FastEpochQueryPre w args.pBase s) (fun _ _ => 0) := by
  have hfs := realizesBounded_fastFeistelSplit
  have hrk := realizesBounded_fastRKey
  have hrm := realizesBounded_fastReadMeta
  have hct := realizesBounded_fastCheckTrieRole
  have hmc := realizesBounded_fastProbeMissCur
  realize
  all_goals
    rcases d with ⟨pBase, u_val⟩
    obtain ⟨fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
    have hr := hinv.ready hv rfl
    have h46 : s.mem (fl.pBase + 46) = fl.U - 1 := hinv.param_table 46 (by decide)
    have hU_pos : 0 < fl.U := (whpThreshold_pos fl.c).trans_le (hv.thresh_le.trans hv.N_le_U)
    simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState, h46] at *
    first
    | exact ⟨fl, rfl, hr⟩
    | exact hmem.fits_of_lt_frontier
        (lt_of_lt_of_le (by omega) (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2)
    | (have hu : u_val < fl.U := by omega
       obtain ⟨_, _, _, hfs_res, hfs_st⟩ := framedTriple_iff_realization.mp
         (fastFeistelSplitProg_framedTriple hr hinv.seed_bkt ⟨u_val, hu⟩)
       obtain ⟨_, _, _, hrk_res, hrk_st⟩ := framedTriple_iff_realization.mp
         (fastRKeyProg_framedTriple hr hinv.seed_fp ⟨u_val, hu⟩)
       obtain ⟨_, _, _, hrm_res, hrm_st⟩ := framedTriple_iff_realization.mp
         (fastReadMetaProg_framedTriple hr (by decide : 3 < 18))
       obtain ⟨curTr, oldTr, mapCur, mapOld, mapBTree, htiers⟩ := hinv.tiers
       obtain ⟨_, _, _, hct_st, _⟩ := framedTriple_iff_realization.mp
         (fastCheckTrieRoleProg_framedTriple (role := (extractFastMeta fl s.mem).curBufRole)
           hr.1 hinv htiers.cur_tier.mem_rep htiers.cur_tier.valid htiers.cur_tier.sound
           ⟨u_val, hu⟩)
       have hrole : s.mem (fl.metaBase + 3) = (extractFastMeta fl s.mem).curBufRole := rfl
       simp only [StateTransitionSpec.clientResult, hfs_st, hrk_st, hrm_st, hct_st,
         hfs_res, hrk_res, hrm_res, hrole] at *
       obtain ⟨hbp_rep, hbp_bal, _⟩ := hinv.bp_inv
       first
       | exact ⟨fl, rfl, hr⟩
       | exact ⟨fl, bp, curTr, mapCur, rfl, hr, fpReducedKey_lt fl.c fl.U fl.N θ_fp ⟨u_val, hu⟩,
           hbp_rep, hbp_bal.core, htiers.cur_tier.mem_rep, htiers.cur_tier.valid,
           fun _ _ _ hm' => by
             obtain ⟨hb', hloc', _⟩ := htiers.cur_tier.sound _ _ _ hm'
             exact ⟨hb', hloc'⟩⟩
       | exact ⟨fl, bp, slack, θ_bkt, θ_fp, s_abs, hu, rfl, hv, hinv, rfl, rfl, rfl, rfl⟩)

private theorem fastProbe_prefix_ft {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s : Memory.State} (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs) (u : Fin fl.U)
    {c : ℕ} {Q : FastProbeResult → Memory.State → Prop}
    (hcont :
      let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
      let q_u := keyQuotient (bWhp fl.N) u.val
      let rk := fpReducedKey fl.c fl.U fl.N θ_fp u
      let curRole := (extractFastMeta fl s.mem).curBufRole
      Memory.FramedTriple w s
        (do let c1 ← fastCheckTrieRoleProg ⟨fl.pBase, curRole, rk, b, q_u⟩
            if c1.found = 1 then pure ⟨1, 0, b, c1.loc, c1.val⟩
            else fastProbeMissCurProg ⟨fl.pBase, u.val, curRole, c1.coll, b, q_u, rk⟩)
        c ∅ Q) :
    Memory.FramedTriple w s (fastProbeProg ⟨fl.pBase, u.val⟩)
      (19 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2) + c) ∅ Q := by
  have hr := hinv.ready hv rfl
  have hp_fr : fl.pBase + 64 ≤ s.frontier :=
    hv.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hv.meta_frontier)
  have h46 : s.mem (fl.pBase + 46) = fl.U - 1 := hinv.param_table 46 (by decide)
  have hrole_eq : s.mem (fl.metaBase + 3) = (extractFastMeta fl s.mem).curBufRole := rfl
  unfold fastProbeProg
  rw [show 19 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2) + c =
      ((11 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) + (5 + (2 + c))) + 1 from by ring]
  refine Memory.FramedTriple.read_bind (a := fl.pBase + 46) (by omega) ?_
  rw [h46, ite_eq_left (Nat.le_sub_one_of_lt u.isLt)]
  refine Memory.FramedTriple.bind_same
    ((fastFeistelSplitProg_framedTriple hr hinv.seed_bkt u).mono le_rfl fun bq t ⟨hbq, ht⟩ => by
      rw [ht, hbq]
      refine Memory.FramedTriple.bind_same
        ((fastRKeyProg_framedTriple hr hinv.seed_fp u).mono le_rfl fun rk t ⟨hrk, ht⟩ => by
          rw [ht, hrk]
          refine Memory.FramedTriple.bind_same
            ((fastReadMetaProg_framedTriple hr (by decide : 3 < 18)).mono le_rfl
              fun role t ⟨hrole, ht⟩ => by
                rw [ht, hrole, hrole_eq, ite_eq_left hinv.role_lt]
                exact hcont)))

private theorem fastProbe_some_missCur {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s : Memory.State} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree : ℕ → ℕ → Option ℕ}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (u : Fin fl.U) {v : Fin fl.V} {loc_u c1Coll : ℕ}
    (hloc_u : loc_u < bp.bktCount (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val))
    (hkey_u : fastKeyAt fl bp θ_bkt s.mem
      (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val) loc_u = u.val)
    (hpair_u : fl.sysL.bpPairAt bp s.mem
      (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val) loc_u =
      (keyQuotient (bWhp fl.N) u.val, v.val))
    (hnot_cur : mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) ≠ some
      (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val, loc_u))
    (hchk : Memory.FramedTriple w s
      (fastCheckTrieRoleProg ⟨fl.pBase, (extractFastMeta fl s.mem).curBufRole,
        fpReducedKey fl.c fl.U fl.N θ_fp u,
        feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val,
        keyQuotient (bWhp fl.N) u.val⟩)
      (76 + 2 * cTabWhp fl.c) ∅ fun res t =>
        res = (⟨0, c1Coll, 0, 0⟩ : FastCheckTrieResult) ∧ t = s) :
    let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    Memory.FramedTriple w s (fastProbeProg ⟨fl.pBase, u.val⟩)
      (539 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 4 * cTabWhp fl.c) ∅ fun res t =>
        t = s ∧ res.bkt = b ∧
        (res.tierHit = 1 ∨ res.tierHit = 2 ∨ res.tierHit = 3) ∧
        res.hitLoc < bp.bktCount b ∧ res.hitVal = v.val ∧
        fastKeyAt fl bp θ_bkt s.mem b res.hitLoc = u.val ∧
        fl.sysL.bpPairAt bp s.mem b res.hitLoc =
          (keyQuotient (bWhp fl.N) u.val, v.val) := by
  dsimp only
  have hmiss := fastProbeMissCur_hit_ft hv hinv htiers u hloc_u hkey_u hpair_u hnot_cur c1Coll
  dsimp only at hchk hmiss
  rw [show 539 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 4 * cTabWhp fl.c =
      19 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2) +
        ((76 + 2 * cTabWhp fl.c) + (444 + 2 * cTabWhp fl.c + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)))
    from by ring]
  refine fastProbe_prefix_ft hv hinv u (Memory.FramedTriple.bind_same
    (hchk.mono le_rfl fun c1 t ⟨hc1, ht⟩ => by
      simp only [ht, hc1, Nat.zero_ne_one, ↓reduceIte]
      exact hmiss.mono le_rfl fun _ _ ⟨ht', hb, htier, hloc, hv', hk, hp⟩ =>
        ⟨ht', hb, Or.inr htier, hloc, hv', hk, hp⟩))

private theorem fastProbe_some_ft {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s : Memory.State} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree : ℕ → ℕ → Option ℕ}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (u : Fin fl.U) {v : Fin fl.V} (hs_u : s_abs u = some v) :
    let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    Memory.FramedTriple w s (fastProbeProg ⟨fl.pBase, u.val⟩)
      (539 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 4 * cTabWhp fl.c) ∅ fun res t =>
        t = s ∧ res.bkt = b ∧
        (res.tierHit = 1 ∨ res.tierHit = 2 ∨ res.tierHit = 3) ∧
        res.hitLoc < bp.bktCount b ∧ res.hitVal = v.val ∧
        fastKeyAt fl bp θ_bkt s.mem b res.hitLoc = u.val ∧
        fl.sysL.bpPairAt bp s.mem b res.hitLoc =
          (keyQuotient (bWhp fl.N) u.val, v.val) := by
  dsimp only
  set fm := extractFastMeta fl s.mem
  set b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
  set rk := fpReducedKey fl.c fl.U fl.N θ_fp u
  have hcur := htiers.cur_tier
  obtain ⟨loc_u, hloc_u, hkey_u, hpair_u⟩ := hinv.bktSlot_of_some u hs_u
  have hchk := fastCheckTrieRoleProg_framedTriple (role := fm.curBufRole) hv hinv
    hcur.mem_rep hcur.valid hcur.sound u
  cases hm_c : mapCur rk with
  | none =>
    refine fastProbe_some_missCur hv hinv htiers u hloc_u hkey_u hpair_u (c1Coll := 0)
      (fun h => Option.some_ne_none _ (h.symm.trans hm_c))
      (hchk.mono le_rfl fun res t ⟨ht, hres⟩ => by
        rw [hm_c] at hres
        exact ⟨hres, ht⟩)
  | some p' =>
    rcases p' with ⟨b', loc'⟩
    by_cases hk' : fastKeyAt fl bp θ_bkt s.mem b' loc' = u.val
    · have hb_lt := feistelBucket_lt (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
      obtain ⟨hb', hloc', _⟩ := hcur.sound rk b' loc' hm_c
      obtain ⟨hb_eq, _⟩ := (fastKeyAt_eq_iff (loc := loc') hb' u.val).mpr hk'
      subst hb_eq
      obtain ⟨u', v', hu', hv', _, hq', hs_u'⟩ := hinv.bktSlot_refines hb_lt hloc'
      have hu_eq : u' = u := Fin.ext (hu'.trans hk')
      rw [hu_eq] at hq' hs_u'
      rw [hs_u, Option.some.injEq] at hs_u'
      have hv_eq : v'.val = v.val := congrArg Fin.val hs_u'.symm
      have hchk' := hchk.mono le_rfl fun res t ⟨ht, hres⟩ =>
        show res = (⟨1, 0, loc', (fl.sysL.bpPairAt bp s.mem b loc').2⟩ : FastCheckTrieResult) ∧
            t = s by
          rw [hm_c] at hres
          dsimp only at hres
          simp only [hk', ↓reduceIte] at hres
          obtain ⟨_, _, hres_hit⟩ := hres
          exact ⟨hres_hit, ht⟩
      exact (fastProbe_prefix_ft hv hinv u (c := 76 + 2 * cTabWhp fl.c)
        (Memory.FramedTriple.bind_same (c₁ := 76 + 2 * cTabWhp fl.c) (c₂ := 0)
          (hchk'.mono le_rfl fun c1 t ⟨hc1, ht⟩ => by
            simp only [ht, hc1]
            exact Memory.FramedTriple.pure ⟨rfl, rfl, Or.inl rfl, hloc', hv'.symm.trans hv_eq,
              hk', Prod.ext hq'.symm (hv'.symm.trans hv_eq)⟩))).mono
        (Nat.le_trans (by omega) (Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (by omega : 2 * dTabWhp fl.c ≤ 4 * dTabWhp fl.c)) _) _))
        fun _ _ h => h
    · have hnot_cur : mapCur rk ≠ some (b, loc_u) := fun h => by
        rw [hm_c, Option.some.injEq, Prod.mk.injEq] at h
        rw [h.1, h.2] at hk'
        exact hk' hkey_u
      refine fastProbe_some_missCur hv hinv htiers u hloc_u hkey_u hpair_u (c1Coll := 1) hnot_cur
        (hchk.mono le_rfl fun res t ⟨ht, hres⟩ => by
          rw [hm_c] at hres
          dsimp only at hres
          rw [ite_eq_right hk'] at hres
          exact ⟨hres.1, ht⟩)

/-- Exact `Memory.FramedTriple` specification of `fastProbeProg` (`S = ∅`). -/
theorem fastProbeProg_framedTriple {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s : Memory.State} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree : ℕ → ℕ → Option ℕ}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (u : Fin fl.U) :
    let fm := extractFastMeta fl s.mem
    let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    let rk := fpReducedKey fl.c fl.U fl.N θ_fp u
    Memory.FramedTriple w s (fastProbeProg ⟨fl.pBase, u.val⟩)
      (539 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 4 * cTabWhp fl.c) ∅ fun res t =>
        t = s ∧ res.bkt = b ∧
        match s_abs u with
        | some v =>
          (res.tierHit = 1 ∨ res.tierHit = 2 ∨ res.tierHit = 3) ∧
          res.hitLoc < bp.bktCount b ∧
          res.hitVal = v.val ∧
          fastKeyAt fl bp θ_bkt s.mem b res.hitLoc = u.val ∧
          fl.sysL.bpPairAt bp s.mem b res.hitLoc = (keyQuotient (bWhp fl.N) u.val, v.val)
        | none =>
          res.tierHit = 0 ∧ res.hitLoc = 0 ∧ res.hitVal = 0 ∧ res.rKeyColl ≤ 1 ∧
          (res.rKeyColl = 0 →
            mapCur rk = none ∧
            (fm.subStep < qEpochWhp fl.N / 2 → mapOld rk = none)) ∧
          (res.rKeyColl = 1 →
            ∃ u' : Fin fl.U, u' ≠ u ∧ s_abs u' ≠ none ∧
              fpReducedKey fl.c fl.U fl.N θ_fp u' = rk) := by
  dsimp only
  cases hs_u : s_abs u with
  | some v => exact (fastProbe_some_ft hv hinv htiers u hs_u).mono le_rfl fun _ _ h => h
  | none =>
    have hcur := htiers.cur_tier
    have hno := hinv.no_bktSlot_of_none hs_u
    have hchk_base := fastCheckTrieRoleProg_framedTriple
      (role := (extractFastMeta fl s.mem).curBufRole) hv hinv hcur.mem_rep hcur.valid
      hcur.sound u
    rw [show 539 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 4 * cTabWhp fl.c =
        19 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2) +
          ((76 + 2 * cTabWhp fl.c) +
            (444 + 2 * cTabWhp fl.c + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2))) from by ring]
    cases hm_c : mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) with
    | none =>
      have hchk := hchk_base.mono le_rfl fun res t ⟨ht, hres⟩ =>
        show res = (⟨0, 0, 0, 0⟩ : FastCheckTrieResult) ∧ t = s by
          rw [hm_c] at hres
          exact ⟨hres, ht⟩
      have hmiss := fastProbeMissCur_none_ft hv hinv htiers u hs_u 0 (Or.inl rfl)
      dsimp only at hchk hmiss
      refine fastProbe_prefix_ft hv hinv u (Memory.FramedTriple.bind_same
        (hchk.mono le_rfl fun c1 t ⟨hc1, ht⟩ => by
          simp only [ht, hc1, Nat.zero_ne_one, ↓reduceIte]
          exact hmiss.mono le_rfl fun _ _ ⟨ht', hb, ht0, hl0, hv0, hc_le, hc0, hc1'⟩ =>
            ⟨ht', hb, ht0, hl0, hv0, hc_le, fun h0 => ⟨trivial, (hc0 h0).2⟩, hc1'⟩))
    | some p' =>
      rcases p' with ⟨b', loc'⟩
      obtain ⟨hb', hloc', hsnd_rest⟩ := hcur.sound _ b' loc' hm_c
      have hkey_ne := hno b' hb' loc' hloc'
      have hw1 := collWitness_of_slot hinv ⟨hb', hloc', hsnd_rest⟩ hkey_ne
      have hchk := hchk_base.mono le_rfl fun res t ⟨ht, hres⟩ =>
        show res = (⟨0, 1, 0, 0⟩ : FastCheckTrieResult) ∧ t = s by
          rw [hm_c] at hres
          dsimp only at hres
          rw [ite_eq_right hkey_ne] at hres
          exact ⟨hres.1, ht⟩
      have hmiss := fastProbeMissCur_none_ft hv hinv htiers u hs_u 1 (Or.inr ⟨rfl, hw1⟩)
      dsimp only at hchk hmiss
      refine fastProbe_prefix_ft hv hinv u (Memory.FramedTriple.bind_same
        (hchk.mono le_rfl fun c1 t ⟨hc1, ht⟩ => by
          simp only [ht, hc1, Nat.zero_ne_one, ↓reduceIte]
          exact hmiss.mono le_rfl fun _ _ ⟨ht', hb, ht0, hl0, hv0, hc_le, hc0, hc1'⟩ =>
            ⟨ht', hb, ht0, hl0, hv0, hc_le, fun h0 => absurd (hc0 h0).1 (by decide), hc1'⟩))

/-- `fastProbeProg` preserves the memory state unchanged whenever `FastEpochQueryPre` holds. -/
theorem clientState_fastProbeProg {w : ℕ} (args : FastEpochKeyArgs) {s : Memory.State}
    (h : FastEpochQueryPre w args.pBase s) :
    (Memory.spec 0).clientState s (fastProbeProg args) = s := by
  rcases args with ⟨pBase, key⟩
  dsimp only [FastEpochQueryPre] at h
  obtain ⟨fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
  have h46 : s.mem (fl.pBase + 46) = fl.U - 1 := hinv.param_table 46 (by decide)
  have hU_pos : 0 < fl.U := (whpThreshold_pos fl.c).trans_le (hv.thresh_le.trans hv.N_le_U)
  by_cases hle : key ≤ fl.U - 1
  · obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
    have hft := fastProbeProg_framedTriple hv hinv htiers ⟨key, by omega⟩
    obtain ⟨_, _, _, hst, _⟩ := framedTriple_iff_realization.mp hft
    exact hst
  · rw [fastProbeProg, (Memory.spec 0).clientState_bind, clientState_read,
      clientResult_read, h46, ite_eq_right hle]
    rfl

/-- Read-only `FastEpoch` query `fastQueryProg args`, returning `⟨0, 0⟩` on `none` and
`⟨1, v.val⟩` on `some v` (`S = ∅`, `¬ReadsWidth`). -/
def fastQueryProg : FastEpochKeyArgs → Memory.Prog FastQueryResult
  | args => do
    let pr ← fastProbeProg args
    if pr.tierHit = 0 then
      pure ⟨0, 0⟩
    else
      pure ⟨1, pr.hitVal⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `fastQueryProg`. -/
theorem realizesBounded_fastQuery :
    RealizesBounded .exact fastQueryProg
      (WordEncoding.encode (α := FastEpochKeyArgs))
      (WordEncoding.encode (α := FastQueryResult))
      (fun w args s => FastEpochQueryPre w args.pBase s) (fun _ _ => 0) := by
  have hp := realizesBounded_fastProbe
  realize
  all_goals
    rcases d with ⟨pBase, u_val⟩
    obtain ⟨fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
    obtain ⟨hw11, _⟩ := FastProgPre.pBase_bound ⟨fl, rfl, hinv.ready hv rfl⟩
    have hpow2 : 2 ≤ 2 ^ w :=
      (by decide : 2 ≤ 2 ^ 11).trans (Nat.pow_le_pow_right (by decide) hw11)
    first | exact ⟨fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ | wram_omega

/-- Exact `Memory.FramedTriple` specification of `fastQueryProg` (`S = ∅`). -/
theorem fastQueryProg_framedTriple {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s : Memory.State} (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs) (u : Fin fl.U) :
    Memory.FramedTriple w s (fastQueryProg ⟨fl.pBase, u.val⟩)
      (539 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 4 * cTabWhp fl.c) ∅ fun res t =>
        t = s ∧ res = match s_abs u with | none => ⟨0, 0⟩ | some v => ⟨1, v.val⟩ := by
  obtain ⟨curTr, oldTr, mapCur, mapOld, mapBTree, htiers⟩ := hinv.tiers
  have hp := fastProbeProg_framedTriple hv hinv htiers u
  unfold fastQueryProg
  refine (Memory.FramedTriple.bind_same (c₂ := 0) (hp.mono le_rfl fun pr t ⟨ht, _, hpr⟩ => ?_)).mono
    (by omega) fun _ _ h => h
  rw [ht]
  cases hs_u : s_abs u with
  | none =>
    rw [hs_u] at hpr
    obtain ⟨htier, _⟩ := hpr
    rw [ite_eq_left htier]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  | some v =>
    rw [hs_u] at hpr
    obtain ⟨htier, _, hval, _⟩ := hpr
    have hne : pr.tierHit ≠ 0 := by omega
    rw [ite_eq_right hne, hval]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- `fastQueryProg` preserves the memory state unchanged whenever `FastEpochQueryPre` holds. -/
theorem clientState_fastQueryProg {w : ℕ} (args : FastEpochKeyArgs) {s : Memory.State}
    (h : FastEpochQueryPre w args.pBase s) :
    (Memory.spec 0).clientState s (fastQueryProg args) = s := by
  rw [fastQueryProg, (Memory.spec 0).clientState_bind, clientState_fastProbeProg args h]
  by_cases h0 : ((Memory.spec 0).clientResult s (fastProbeProg args)).tierHit = 0
  · rw [ite_eq_left h0]
    rfl
  · rw [ite_eq_right h0]
    rfl

/-! ## Section 3: Unconditional Non-Vacuity & `fastQueryProg` Witness -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
      (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N) (s : Memory.State),
      fl.Valid w s.frontier ∧ FastEpochInv fl bp 0 θ_bkt θ_fp s.mem (fun _ => none) ∧
      Memory.FramedTriple w s (fastQueryProg ⟨fl.pBase, 0⟩)
        (539 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 4 * cTabWhp fl.c) ∅ fun res t =>
          t = s ∧ res = ⟨0, 0⟩ := by
  obtain ⟨w, fl, frW, hp0, hmb, hup, _, _, hv⟩ := FastEpochLayout.exists_valid_witness
  let m₀ : ℕ → ℕ := fun a =>
    if a < 64 then fl.paramWord a else if a = 64 then fl.N
    else if a = 76 ∨ a = 96 ∨ a = 98 then 1 else 0
  let θ_bkt := BitPackedDoubleTabulation.extractSeed fl.bktHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) m₀
  let θ_fp := BitPackedDoubleTabulation.extractSeed fl.fpHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) m₀
  have hm_zero : ∀ a, 64 ≤ a → a ≠ 64 → a ≠ 76 → a ≠ 96 → a ≠ 98 → m₀ a = 0 :=
    fun a h1 h2 h3 h4 h5 => by
      simp only [m₀, show ¬(a < 64) by omega, h2, h3, h4, h5, or_self, ↓reduceIte]
  have hoff : 36 ≤ offBktMeta fl.c fl.w fl.N ∧
      offBktMeta fl.c fl.w fl.N ≤ offSlabDir fl.c fl.w fl.N ∧
      offSlabDir fl.c fl.w fl.N ≤ offTailDir fl.c fl.w fl.N ∧
      offTailDir fl.c fl.w fl.N ≤ offSlabOwner fl.c fl.w fl.N ∧
      offSlabOwner fl.c fl.w fl.N ≤ offTailOwner fl.c fl.w fl.N := by wram_omega
  have h100 : ∀ a, 100 ≤ a → m₀ a = 0 := fun a ha =>
    hm_zero a (by omega) (by omega) (by omega) (by omega) (by omega)
  have hge : ∀ a, fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ a →
      a < fl.metaBase + offPageDir fl.c fl.w fl.N → m₀ a = 0 := fun a ha _ => h100 a (by omega)
  have hmp_zero : ∀ a ∈ fl.mp.footprint, a ≠ fl.mp.hdrBase + 2 → m₀ a = 0 := fun a ha hne => by
    simp only [FastEpochLayout.mp, epochBpMetaLayout, hmb] at hne
    dsimp only [BlockPoolLayout.footprint] at ha
    rcases ha with ((((h | h) | h) | h) | h) | h
    all_goals
      simp only [BlockPoolLayout.hdrReg, BlockPoolLayout.bktMetaReg, BlockPoolLayout.slabOfReg,
        BlockPoolLayout.tailRingReg, BlockPoolLayout.blkReg, BlockPoolLayout.tailOwnerReg,
        BlockPoolLayout.reg, BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap,
        FastEpochLayout.mp, epochBpMetaLayout, hmb, Set.mem_Ico] at h
    all_goals exact hm_zero a (by omega) (by omega) (by omega) (by omega) (by omega)
  have hat (a : ℕ) (h1 : a = 76 ∨ a = 96 ∨ a = 98) : m₀ a = 1 := by
    simp only [m₀, show ¬(a < 64) by omega, show a ≠ 64 by omega, h1, ↓reduceIte]
  have hinv := FastEpochInv.of_zero hv
    (fun k hk => by simp only [m₀, hp0, Nat.zero_add, hk, ↓reduceIte])
    (BitPackedDoubleTabulation.seedRep_extractSeed
      (h100 fl.bktHashBase (by wram_omega) ▸ Nat.two_pow_pos _))
    (BitPackedDoubleTabulation.seedRep_extractSeed
      (h100 fl.fpHashBase (by wram_omega) ▸ Nat.two_pow_pos _))
    (by simp only [m₀, hmb, show ¬(64 < 64) by decide, ↓reduceIte])
    (fun j _ _ => hm_zero (fl.metaBase + j) (by omega) (by omega) (by omega) (by omega) (by omega))
    (hat (fl.metaBase + 10 + 2) (by omega)) hmp_zero
    (hat (fl.metaBase + 32) (by omega)) (hat (fl.metaBase + 34) (by omega))
    (hm_zero _ (by omega) (by omega) (by omega) (by omega) (by omega))
    (hm_zero _ (by omega) (by omega) (by omega) (by omega) (by omega)) hge
    (by simpa only [SlotIoLayout.StateInvWithSlack, hup, ↓reduceIte] using Nat.zero_le _)
  let s₀ : Memory.State := ⟨m₀, frW⟩
  let u₀ : Fin fl.U := ⟨0, (whpThreshold_pos fl.c).trans_le (hv.thresh_le.trans hv.N_le_U)⟩
  exact ⟨w, fl, _, θ_bkt, θ_fp, s₀, hv, hinv,
    by simpa only [u₀] using fastQueryProg_framedTriple (s := s₀) hv hinv u₀⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
