/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSwarProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Rt
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg.RWConfined

/-!
# Shared Internal `BufRt` Arithmetic, `mkBufRtGenProg`, and `bufReadItemPairRtProg`

Internal module imported privately by `SuccinctWhpBufferTrieProg` submodules; never re-exported
through the public facade.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.mkBufRtGenProg`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufReadItemPairRtProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_mkBufRtGen`,
  `mkBufRtGenProg_spec`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.rt_child_slot_safe`,
  `rt_child_step_safe`, `rt_meta_slot_safe`, `rt_items_slot_safe`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_bufBindMkRt`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_bufReadItemPairRt`,
  `rwConfined_bufReadItemPairRt`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local simp] clientResult_pure_whp clientState_pure_whp

theorem laneGet_zero_eq_mod (bChar r : ℕ) :
    laneGet bChar r 0 = r % 2 ^ bChar := by
  rw [laneGet_eq_div_mod, Nat.zero_mul, pow_zero, Nat.div_one]

private theorem laneGet_succ_eq (bChar r off : ℕ) :
    laneGet bChar r (off + 1) = laneGet bChar (r / 2 ^ bChar) off := by
  rw [laneGet_eq_div_mod, laneGet_eq_div_mod, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 2
  ring

/-- Shift-offset invariance of `bufWalk`: stepping `off + 1` is identical to shifting `r` right by
`bChar` and stepping `off`. -/
theorem bufWalk_add_off (bChar : ℕ) (child : ℕ → ℕ → ℕ) :
    ∀ rem off r cur,
      bufWalk bChar child r rem (off + 1) cur =
        bufWalk bChar child (r / 2 ^ bChar) rem off cur := by
  intro rem
  induction rem with
  | zero =>
    intros
    rfl
  | succ rem ih =>
    intro off r cur
    dsimp only [bufWalk]
    rw [laneGet_succ_eq]
    split_ifs with h0
    · rfl
    · exact ih (off + 1) r _

/-- Shift-offset invariance of `bufEnsurePath`: stepping `off + 1` is identical to shifting `r`
right by `bChar` and stepping `off`. -/
theorem bufEnsurePath_add_off (bChar : ℕ) :
    ∀ rem off r tr cur,
      bufEnsurePath bChar r rem (off + 1) tr cur =
        bufEnsurePath bChar (r / 2 ^ bChar) rem off tr cur := by
  intro rem
  induction rem with
  | zero =>
    intros
    rfl
  | succ rem ih =>
    intro off r tr cur
    dsimp only [bufEnsurePath]
    rw [laneGet_succ_eq]
    split_ifs with h0
    · exact ih (off + 1) r _ _
    · exact ih (off + 1) r _ _

/-- Unique `(v, c)` decomposition of `v * 2 ^ bChar + c` when `c < 2 ^ bChar`. -/
theorem child_idx_eq_iff {bChar v₁ c₁ v₂ c₂ : ℕ}
    (hc₁ : c₁ < 2 ^ bChar) (hc₂ : c₂ < 2 ^ bChar) :
    v₁ * 2 ^ bChar + c₁ = v₂ * 2 ^ bChar + c₂ ↔ v₁ = v₂ ∧ c₁ = c₂ := by
  constructor
  · intro heq
    have hpos : 0 < 2 ^ bChar := Nat.two_pow_pos bChar
    have hv : v₁ = v₂ := by
      have hd₁ : (v₁ * 2 ^ bChar + c₁) / 2 ^ bChar = v₁ := by
        rw [Nat.mul_comm v₁ (2 ^ bChar), Nat.mul_add_div hpos, Nat.div_eq_of_lt hc₁, Nat.add_zero]
      have hd₂ : (v₂ * 2 ^ bChar + c₂) / 2 ^ bChar = v₂ := by
        rw [Nat.mul_comm v₂ (2 ^ bChar), Nat.mul_add_div hpos, Nat.div_eq_of_lt hc₂, Nat.add_zero]
      rw [← hd₁, heq, hd₂]
    exact ⟨hv, by
      subst hv
      omega⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Extract flat `BufRt` from `((cp, base), ep)` in zero memory operations. -/
def mkBufRtGenProg : (WhpCoreParams × ℕ) × ℕ → Memory.Prog BufRt
  | ((cp, base_in), ep) => do
    let base ← pure base_in
    if ep = 0 then
      pure {
        base := base, w := wpW cp, gBits := wpGlobalPtrBits cp, bChar := wpBChar cp,
        powBChar := wpPowBChar cp, maskBChar := wpMaskBChar cp, cTab := wpCTab cp,
        qEp := wpQEpoch cp, maxNodes := wpMaxTrieNodes cp, offChild := wpOffTrieChild0 cp,
        offMeta := wpOffTrieMeta0 cp, offItems := wpOffTrieItems0 cp,
        hdrNA := hdrBuf0NodeAlloc, hdrIA := hdrBuf0ItemAlloc }
    else
      pure {
        base := base, w := wpW cp, gBits := wpGlobalPtrBits cp, bChar := wpBChar cp,
        powBChar := wpPowBChar cp, maskBChar := wpMaskBChar cp, cTab := wpCTab cp,
        qEp := wpQEpoch cp, maxNodes := wpMaxTrieNodes cp, offChild := wpOffTrieChild1 cp,
        offMeta := wpOffTrieMeta1 cp, offItems := wpOffTrieItems1 cp,
        hdrNA := hdrBuf1NodeAlloc, hdrIA := hdrBuf1ItemAlloc }

private theorem rwConfined_mkBufRtGen (d : (WhpCoreParams × ℕ) × ℕ) (s : Memory.State) :
    Memory.RWConfined ∅ ∅ s (mkBufRtGenProg d) := by
  rcases d with ⟨⟨cp, base_in⟩, ep⟩
  dsimp only [mkBufRtGenProg, pure_bind]
  split_ifs <;> exact Memory.RWConfined.pure _

theorem mkBufRtGenProg_spec {c U V w n_max base ep : ℕ} (hth : whpThreshold c ≤ n_max)
    (s : Memory.State) :
    let prog := mkBufRtGenProg ((mkWhpCoreParams c U V w n_max, base), ep)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = mkBufRt c U V w n_max base ep ∧
    memoryCost prog s = 0 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  unfold mkBufRtGenProg mkBufRt
  simp only [pure_bind, wp_large_w hth, wp_large_globalPtrBits hth, wp_large_bChar hth,
    wp_large_powBChar hth, wp_large_maskBChar hth, wp_large_cTab hth, wp_large_qEpoch hth,
    wp_large_maxTrieNodes hth, wp_large_offTrieChild0 hth, wp_large_offTrieChild1 hth,
    wp_large_offTrieMeta0 hth, wp_large_offTrieMeta1 hth, wp_large_offTrieItems0 hth,
    wp_large_offTrieItems1 hth]
  split_ifs with h0 <;> exact ⟨rfl, rfl, rfl, validProg_pure _⟩

theorem realizesBounded_mkBufRtGen :
    RealizesBounded .exact mkBufRtGenProg
      (WordEncoding.encode (α := (WhpCoreParams × ℕ) × ℕ))
      (WordEncoding.encode (α := BufRt))
      (fun w ((cp, base), _) _ => WhpLargeEnvGen w cp base)
      (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨⟨cp, base⟩, ep⟩
    obtain ⟨c, U, V, w₀, n_max, henv, rfl⟩ := h
    exact henv.fits_const (by decide)

section RtSafety

/-- For any child-table slot `idx < rt.childEntries`, `idx` fits in `w` bits and accessing
`idx` in `rt`'s child table is packed-array safe. -/
theorem rt_child_slot_safe {w idx : ℕ} {rt : BufRt} (hv : rt.Valid w)
    (hidx : idx < rt.childEntries) :
    Fits w idx ∧
    ∃ N, w = rt.w ∧ 0 < w ∧ rt.gBits ≤ w ∧ idx < N ∧
      Fits w (rt.base + rt.offChild + packedWords N rt.gBits w) :=
  ⟨hv.hfitChild.of_le hidx.le, hv.child_safe hidx⟩

/-- For a node `cur < rt.maxNodes` and masked character `ch = r_cur &&& rt.maskBChar`, the
character is below `rt.powBChar`, the flat index `cur * rt.powBChar + ch` fits in `w` bits, and
accessing that index in `rt`'s child table is packed-array safe. -/
theorem rt_child_step_safe {w cur : ℕ} {rt : BufRt} (hv : rt.Valid w)
    (hcur : cur < rt.maxNodes) (r_cur : ℕ) :
    let ch := r_cur &&& rt.maskBChar
    let idx := cur * rt.powBChar + ch
    ch < rt.powBChar ∧
    Fits w idx ∧
    ∃ N, w = rt.w ∧ 0 < w ∧ rt.gBits ≤ w ∧ idx < N ∧
      Fits w (rt.base + rt.offChild + packedWords N rt.gBits w) := by
  have hch_lt : r_cur &&& rt.maskBChar < rt.powBChar := by
    rw [hv.hmaskBChar, hv.hpowBChar, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  exact ⟨hch_lt, rt_child_slot_safe hv (mul_add_lt_mul_bound hcur hch_lt)⟩

/-- For any metadata-table slot `idx < 4 * rt.maxNodes`, `idx` fits in `w` bits and accessing
`idx` in `rt`'s metadata table is packed-array safe. -/
theorem rt_meta_slot_safe {w idx : ℕ} {rt : BufRt} (hv : rt.Valid w)
    (hidx : idx < 4 * rt.maxNodes) :
    Fits w idx ∧
    ∃ N, w = rt.w ∧ 0 < w ∧ rt.gBits ≤ w ∧ idx < N ∧
      Fits w (rt.base + rt.offMeta + packedWords N rt.gBits w) :=
  ⟨hv.fits_four_maxNodes.of_le hidx.le, hv.meta_safe (show idx < 6 * rt.maxNodes by omega)⟩

/-- For any item-table slot `idx < 3 * rt.qEp`, `idx` fits in `w` bits and accessing `idx` in
`rt`'s item table is packed-array safe. -/
theorem rt_items_slot_safe {w idx : ℕ} {rt : BufRt} (hv : rt.Valid w) (hidx : idx < 3 * rt.qEp) :
    Fits w idx ∧
    ∃ N, w = rt.w ∧ 0 < w ∧ rt.gBits ≤ w ∧ idx < N ∧
      Fits w (rt.base + rt.offItems + packedWords N rt.gBits w) :=
  ⟨hv.fits_three_qEp.of_le hidx.le, hv.items_safe (show idx < 6 * rt.qEp + 6 by omega)⟩

end RtSafety

/-- General `RealizesBounded` wrapper lifting any `BufRt × ℕ` realization over `mkBufRtGenProg`. -/
theorem realizesBounded_bufBindMkRt_of {α : Type} {l : ℕ}
    {encOut : α ↪ (Fin l → ℕ)} {rtProg : BufRt × ℕ → Memory.Prog α}
    {rtPre : ℕ → BufRt × ℕ → Memory.State → Prop}
    {genPre : ℕ → ((WhpCoreParams × ℕ) × ℕ) × ℕ → Memory.State → Prop}
    (h_rt : RealizesBounded .exact rtProg
      (WordEncoding.encode (α := BufRt × ℕ)) encOut rtPre (fun _ _ => 0))
    (hpre : ∀ w cp base ep a s, genPre w (((cp, base), ep), a) s →
      ∃ c U V n_max, WhpLargeEnv c U V w n_max w base ∧ cp = mkWhpCoreParams c U V w n_max ∧
        rtPre w (mkBufRt c U V w n_max base ep, a) s) :
    RealizesBounded .exact
      (fun (d : ((WhpCoreParams × ℕ) × ℕ) × ℕ) => do
        let rt ← mkBufRtGenProg d.1
        rtProg (rt, d.2))
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      encOut genPre (fun _ _ => 0) := by
  have hmrt := realizesBounded_mkBufRtGen
  realize
  all_goals
    rcases d with ⟨⟨⟨cp, base⟩, ep⟩, a⟩
    obtain ⟨c, U, V, n_max, henv, rfl, hrt⟩ := hpre w cp base ep a s h
    obtain ⟨hrt_st, hrt_res, _, _⟩ := mkBufRtGenProg_spec (c := c) (U := U) (V := V)
      (w := w) (n_max := n_max) (base := base) (ep := ep) henv.2.2.2.1 s
    first
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | (rw [hrt_st, hrt_res]; exact hrt)

/-- Shared `RealizesBounded` wrapper lifting any `BufRt × ℕ` read-only/delete realization over
`mkBufRtGenProg`. -/
theorem realizesBounded_bufBindMkRt {α : Type} {l : ℕ} {encOut : α ↪ (Fin l → ℕ)}
    {rtProg : BufRt × ℕ → Memory.Prog α}
    (h_rt : RealizesBounded .exact rtProg
      (WordEncoding.encode (α := BufRt × ℕ)) encOut BufRtReadPre (fun _ _ => 0)) :
    RealizesBounded .exact
      (fun (d : ((WhpCoreParams × ℕ) × ℕ) × ℕ) => do
        let rt ← mkBufRtGenProg d.1
        rtProg (rt, d.2))
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      encOut BufReadGenPre (fun _ _ => 0) :=
  realizesBounded_bufBindMkRt_of h_rt fun _ _ _ _ _ _
      ⟨c, U, V, _, n_max, tr, mapFn, henv, hcp, hep, hrep, hv⟩ => by
    have hw_eq := henv.2.2.1; subst hw_eq
    exact ⟨c, U, V, n_max, henv, hcp, mkBufRt_valid henv hep, tr, mapFn,
      mkBufRt_memRep_iff.mp hrep, hv⟩

/-- `BufRt` active-item reader for `bufLookup` and `bufCheckSlot`: given `(rt, id)` (`id < rt.qEp`),
reads `(1, (b, loc))`. -/
@[irreducible] def bufReadItemPairRtProg (d : BufRt × ℕ) :
    Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let rt := d.1
  let idxB ← pure (rt.qEp + d.2)
  let idxL ← pure (2 * rt.qEp + d.2)
  let b ← readPackedGenProg (((rt.base, rt.offItems), (rt.gBits, rt.w)), idxB)
  let loc ← readPackedGenProg (((rt.base, rt.offItems), (rt.gBits, rt.w)), idxL)
  pure (1, (b, loc))

theorem bufReadItemPairRtProg_eq (d : BufRt × ℕ) :
    bufReadItemPairRtProg d = (do
      let rt := d.1
      let idxB ← pure (rt.qEp + d.2)
      let idxL ← pure (2 * rt.qEp + d.2)
      let b ← readPackedGenProg (((rt.base, rt.offItems), (rt.gBits, rt.w)), idxB)
      let loc ← readPackedGenProg (((rt.base, rt.offItems), (rt.gBits, rt.w)), idxL)
      pure (1, (b, loc))) := by
  unfold bufReadItemPairRtProg
  rfl

theorem rwConfined_bufReadItemPairRt {w : ℕ} {rt : BufRt} {id : ℕ} {s : Memory.State}
    (hv : rt.Valid w) (hid : id < rt.qEp) :
    Memory.RWConfined rt.itemsSet ∅ s (bufReadItemPairRtProg (rt, id)) := by
  rw [bufReadItemPairRtProg_eq]
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind]
  refine Memory.RWConfined.bind_same
    (rwConfined_readPackedGen hv.hw_pos (show rt.qEp + id < 6 * rt.qEp + 6 by omega)
      Set.Subset.rfl) ?_
  refine Memory.RWConfined.bind_same
    (rwConfined_readPackedGen hv.hw_pos (show 2 * rt.qEp + id < 6 * rt.qEp + 6 by omega)
      Set.Subset.rfl) ?_
  exact Memory.RWConfined.pure _

theorem realizesBounded_bufReadItemPairRt :
    RealizesBounded .exact bufReadItemPairRtProg
      (WordEncoding.encode (α := BufRt × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ => d.1.Valid w ∧ d.2 < d.1.qEp)
      (fun _ _ => 0) := by
  have hcs : ∀ x s', (Memory.spec 0).clientState s' (readPackedGenProg x) = s' := fun _ _ => rfl
  have hrp := realizesBounded_readPackedGen
  unfold bufReadItemPairRtProg
  realize
  all_goals
    rcases d with ⟨rt, id⟩
    simp only [hcs] at *
    first
    | exact (rt_items_slot_safe h.1 (by omega)).1
    | exact (rt_items_slot_safe h.1 (by omega)).2

theorem bufBindMkRt_spec {α : Type} {c U V w n_max base ep cost : ℕ}
    {s s' : Memory.State} {res : α} {rtProg : BufRt → Memory.Prog α}
    (henv : WhpLargeEnv c U V w n_max w base) (hep : ep = 0 ∨ ep = 1)
    (hcs : (Memory.spec 0).clientState s (rtProg (mkBufRt c U V w n_max base ep)) = s')
    (hres : (Memory.spec 0).clientResult s (rtProg (mkBufRt c U V w n_max base ep)) = res)
    (hmc : memoryCost (rtProg (mkBufRt c U V w n_max base ep)) s ≤ cost)
    (hvp : ValidProg w (mkBufRt c U V w n_max base ep).endAddr s
      (rtProg (mkBufRt c U V w n_max base ep))) :
    let prog := mkBufRtGenProg ((mkWhpCoreParams c U V w n_max, base), ep) >>= rtProg
    (Memory.spec 0).clientState s prog = s' ∧
    (Memory.spec 0).clientResult s prog = res ∧
    memoryCost prog s ≤ cost ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  obtain ⟨hrt_st, hrt_res, hrt_mc, hrt_vp⟩ := mkBufRtGenProg_spec (c := c) (U := U) (V := V)
    (w := w) (n_max := n_max) (base := base) (ep := ep) henv.2.2.2.1 s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [StateTransitionSpec.clientState_bind, hrt_st, hrt_res, hcs]
  · rw [StateTransitionSpec.clientResult_bind, hrt_st, hrt_res, hres]
  · simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
    rw [hrt_st, hrt_res, hrt_mc, Nat.zero_add]
    exact hmc
  · exact validProg_bind hrt_vp (by
      rw [hrt_st, hrt_res]
      exact fun hm => hvp ⟨hm.1, (mkBufRt_endAddr_le hep).trans hm.2⟩)

private theorem bufBindMkRt_rwConfined {α : Type} {c U V w n_max base ep : ℕ}
    {R W : Set ℕ} {s : Memory.State} {rtProg : BufRt → Memory.Prog α}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hrw : Memory.RWConfined R W s (rtProg (mkBufRt c U V w n_max base ep))) :
    Memory.RWConfined R W s (mkBufRtGenProg ((mkWhpCoreParams c U V w n_max, base), ep) >>=
      rtProg) := by
  obtain ⟨hrt_st, hrt_res, -, -⟩ := mkBufRtGenProg_spec (c := c) (U := U) (V := V)
    (w := w) (n_max := n_max) (base := base) (ep := ep) henv.2.2.2.1 s
  simp only [← PFunctor.FreeM.bind_eq_bind]
  exact Memory.RWConfined.bind_same
    ((rwConfined_mkBufRtGen _ _).mono (Set.empty_subset _) (Set.empty_subset _))
    (by
      rw [hrt_st, hrt_res]
      exact hrw)

/-- Lift a mutating `BufRt`-parameterized program specification (`frontier`, `memoryCost`,
`ValidProg`, `MemRep`, `RWConfined`, and `ItemsTailFrame`) across `mkBufRtGenProg`. -/
theorem bufBindMkRt_mut_spec {c U V w n_max base ep cost : ℕ}
    {tr' : BufTrie} {R W : Set ℕ} {s : Memory.State} {rtProg : BufRt → Memory.Prog Unit}
    (henv : WhpLargeEnv c U V w n_max w base) (hep : ep = 0 ∨ ep = 1)
    (hW : W ⊆ (mkBufRt c U V w n_max base ep).ownedSet)
    (hfr : ((Memory.spec 0).clientState s (rtProg (mkBufRt c U V w n_max base ep))).frontier =
      s.frontier)
    (hmc : memoryCost (rtProg (mkBufRt c U V w n_max base ep)) s ≤ cost)
    (hvp : ValidProg w (mkBufRt c U V w n_max base ep).endAddr s
      (rtProg (mkBufRt c U V w n_max base ep)))
    (hrep' : (mkBufRt c U V w n_max base ep).MemRep tr'
      ((Memory.spec 0).clientState s (rtProg (mkBufRt c U V w n_max base ep))).mem)
    (hrw : Memory.RWConfined R W s (rtProg (mkBufRt c U V w n_max base ep)))
    (htail : (mkBufRt c U V w n_max base ep).ItemsTailFrame s.mem
      ((Memory.spec 0).clientState s (rtProg (mkBufRt c U V w n_max base ep))).mem) :
    let prog := mkBufRtGenProg ((mkWhpCoreParams c U V w n_max, base), ep) >>= rtProg
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧ memoryCost prog s ≤ cost ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    BufTrieMemRep base c U V w n_max ep tr' s'.mem ∧
    BufEpFrame base c U V w n_max ep s.mem s'.mem := by
  have hrw_gen := bufBindMkRt_rwConfined henv hrw
  obtain ⟨hst_g, -, hmc_g, hvp_g⟩ :=
    bufBindMkRt_spec (rtProg := rtProg) henv hep rfl rfl hmc hvp
  exact ⟨hst_g ▸ hfr, hmc_g, hvp_g, hst_g ▸ mkBufRt_memRep_iff.mpr hrep',
    bufEpFrame_of_rwConfined henv.2.1 hep hrw_gen hW (hst_g ▸ htail)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
