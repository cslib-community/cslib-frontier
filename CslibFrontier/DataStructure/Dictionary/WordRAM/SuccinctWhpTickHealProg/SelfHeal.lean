/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSeedCheckProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpTickHealProg.HealRt
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpTickHealProg.PrefixBackPtr
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpTickHealProg.PoolLocSlices
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpTickHealProg.BucketRebuild
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpTickHealProg.MetaFinalize
import CslibFrontier.Tactic.Realize

/-!
# In-Place `csrToFastGenProg` and `trySelfHealGenProg` Subroutines for `SuccinctWhp`

This internal module composes the parallel array/slice phase loops into:
* **`csrToFastGenProg`**: converts `CsrMemRep` in place into `FastMemRep` for
  `csrToFast c U n_max θ csr salts` when `GoodSeedOnState` holds and candidate salts occupy
  `offBktMeta[16 * b + 1]`.
* **`trySelfHealGenProg`**: chains `checkGoodSeedOnStateGenProg` with `csrToFastGenProg`,
  refining `trySelfHeal c U n_max θ csr` into `WhpMemRep`.

* **`csrToFastGenProg`** and **`trySelfHealGenProg`**, remaining completely decoupled from
  `SuccinctWhpFastOpProg` and `SuccinctWhpEpochTickProg`, while the four underlying array/slice
  phase modules remain decoupled from `SuccinctWhpSeedCheckProg` and `SuccinctWhpFastBaseProg` as
  well.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.csrToFastGenProg`, `trySelfHealGenProg`,
  `TrySelfHealPre`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_trySelfHealGen`,
  `trySelfHealGenProg_spec`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.Dynamic (logLogFactor)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-! ## Section 1: `csrToFastGenProg` (`CsrMemRep → FastMemRep`) -/

@[irreducible] private def csrToFastPart1aProg (d : WhpCoreParams × ℕ) : Memory.Prog ℕ := do
  let cp := d.1
  let base ← pure d.2
  let rt ← mkHealRtGenProg (cp, base)
  let prt ← mkPermRtGenProg (cp, base)
  let zero_v ← pure 0
  let two_v ← pure 2
  let _ ← writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), zero_v), zero_v)
  let _ ← bpPrefixLoopProg ((rt, (zero_v, zero_v)), hlM rt)
  let idxM2 ← pure (2 * hlM rt)
  let totalBack ← readPackedGenProg (((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), idxM2)
  let _ ← fillBackPtrOuterLoopProg ((rt, zero_v), hlM rt)
  let _ ← permuteByTargetProg (prt, two_v)
  pure totalBack

@[irreducible] private def csrToFastPart1bProg (d : (WhpCoreParams × ℕ) × ℕ) :
    Memory.Prog ℕ := do
  let cp := d.1.1
  let base ← pure d.1.2
  let totalBack ← pure d.2
  let rt ← mkHealRtGenProg (cp, base)
  let zero_v ← pure 0
  let freeTop ← clampSubProg (hlPoolSize rt, totalBack)
  let _ ← fillPoolOwnerLoopProg (((rt, totalBack), zero_v), hlPoolSize rt)
  let _ ← fillFreeStackLoopProg (((rt, (totalBack, freeTop)), zero_v), hlPoolSize rt)
  let _ ← fillLocStateOuterLoopProg ((rt, zero_v), hlM rt)
  let threeM ← pure (3 * hlM rt)
  let _ ← resetAllSlicesLoopProg (((cp, base), zero_v), threeM)
  pure freeTop

@[irreducible] private def csrToFastPart1Prog (d : WhpCoreParams × ℕ) : Memory.Prog ℕ := do
  let cp := d.1
  let base ← pure d.2
  let totalBack ← csrToFastPart1aProg (cp, base)
  csrToFastPart1bProg ((cp, base), totalBack)

/-- Convert `CsrMemRep` in place to `FastMemRep` for `csrToFast c U n_max θ csr salts` when
`GoodSeedOnState` holds and `salts b` is stored at `offBktMeta[16 * b + 1]` (`d = (wp, base)`). -/
@[irreducible] def csrToFastGenProg : WhpParams × ℕ → Memory.Prog Unit
  | (wp, base_in) => do
    let base ← pure base_in
    let cp := wp.1
    let freeTop ← csrToFastPart1Prog (cp, base)
    let rt ← mkHealRtGenProg (cp, base)
    let hrt ← mkHashRtGenProg (wp, base)
    let zero_v ← pure 0
    let _ ← buildAllBucketsOuterLoopProg ((((cp, base), (rt, hrt)), zero_v), hlM rt)
    let _ ← fillFinalBktMetaLoopProg ((rt, zero_v), hlM rt)
    let _ ← zeroTrieChildrenLoopProg
      (((rt, (wpOffTrieChild0 cp, wpOffTrieChild1 cp)), zero_v), hlTcEntries rt)
    writeHealHdrsAndTrieMetaProg ((rt, (wpOffTrieMeta0 cp, wpOffTrieMeta1 cp)), freeTop)

/-- Phases A–E1 of `csrToFastGenProg`, i.e. `csrToFastPart1Prog` (backyard prefix sums, back
pointers, the in-place permutation, pool owner and free stack, local-state bits, zeroed slices),
stated against the fields of `fs = csrToFast c U n_max θ csr salts`. -/
private theorem csrToFastPart1_spec {c U V w n_max base : ℕ}
    {θ : SeedWhp c U n_max} {csr : CsrState} {dict : Dictionary.State U} {salts : ℕ → ℕ}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : CsrMemRep base c U V w n_max csr s.mem)
    (hcsr : ValidCsrState U V n_max (bktHash c U n_max θ.1) csr dict)
    (hqv : ∀ p, csr.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr.vArr p < max V 1)
    (hgood : GoodSeedOnState c U n_max θ dict)
    (hsalts_mem : ∀ b < numBucketsWhp n_max,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem (16 * b + 1) =
        salts b) :
    let fs := csrToFast c U n_max θ csr salts
    ∃ s₁ : Memory.State,
      StepSpec w (base + largeSpaceWhp c U V w n_max) s
        (csrToFastPart1Prog (mkWhpCoreParams c U V w n_max, base)) s₁ fs.poolFreeTop ∧
      s₁.frontier = s.frontier ∧
      SeedWhpMemRep base c U w n_max θ s₁.mem ∧
      (∀ x ≤ numBucketsWhp n_max, readPacked (base + offFbStart c U V w n_max)
        (globalPtrBits n_max) w s₁.mem x = csr.fbStart x) ∧
      (∀ i < n_max,
        readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s₁.mem i = fs.quotArr i ∧
        readPacked (base + offValWhp c U w n_max) (valBits V) w s₁.mem i = fs.valArr i) ∧
      (∀ b < numBucketsWhp n_max, ∀ loc < totalLocalCoordsWhp n_max,
        readPacked (base + offLocState c U V w n_max) 2 w s₁.mem
          (b * totalLocalCoordsWhp n_max + loc) = fs.locState b loc) ∧
      (∀ b < numBucketsWhp n_max, ∀ k < capBackWhp n_max,
        readPacked (base + offBackPtr c U V w n_max) (globalPtrBits n_max) w s₁.mem
          (b * capBackWhp n_max + k) = fs.backPtr b k) ∧
      (∀ j < poolSizeWhp n_max,
        readPacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w s₁.mem j =
          fs.poolFreeStack j ∧
        readPacked (base + offPoolOwner c U V w n_max) (globalPtrBits n_max) w s₁.mem j =
          fs.poolOwner j) ∧
      (∀ sIdx < 3 * numBucketsWhp n_max,
        BTreeSliceMemRep base c U V w n_max sIdx zeroBTreeSlice s₁.mem) ∧
      (∀ b < numBucketsWhp n_max, readPacked (base + offBktMeta c U V w n_max)
        (globalPtrBits n_max) w s₁.mem (16 * b + 1) = salts b) ∧
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offBtMeta c U V w n_max ≤ a) →
        s₁.mem a = s.mem a) := by
  intro fs
  have hw := henv.2.1
  have hth := henv.2.2.2.1
  -- the layout chain from `offQuotWhp` to `offBtMeta` for `omega`, and where `offFbStart` ends
  obtain ⟨-, -, -, -, -, -, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -⟩ :=
    largeOffsetChain c U V w n_max
  have := (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.1
  obtain ⟨_, h16M, _, hps_le, _, _, _, hgk⟩ := hl_bounds henv
  obtain ⟨hbnd_good, htb_le⟩ := csrToFast_bounds_of_good hth hcsr hgood
  have hM_pos : 0 < numBucketsWhp n_max := Nat.two_pow_pos _
  set rt := mkHealRt c U V w n_max base
  set bp := buildBackPrefix (numBucketsWhp n_max) (capFrontWhp n_max) csr.fbStart
  set s_w0 := (Memory.spec 0).clientState s (writePackedGenProg
    ((((base, offBktMeta c U V w n_max), (globalPtrBits n_max, w)), 0), 0))
  have hvp_w0 : ValidProg w (base + largeSpaceWhp c U V w n_max) s (writePackedGenProg
      ((((base, offBktMeta c U V w n_max), (globalPtrBits n_max, w)), 0), 0)) :=
    validProg_writePacked hw hgk (show 0 < 16 * numBucketsWhp n_max by omega) (by omega)
  have hw0_out : ∀ a, (a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a) →
      s_w0.mem a = s.mem a := fun a ha =>
    writePacked_outside hw _ (show 0 < 16 * numBucketsWhp n_max by omega) _ (by omega)
  -- Phase A: `bp` into the even entries of `offBktMeta`
  obtain ⟨hfr_bp, hvp_bp, hbp_ev, hbp_odd, hout_bp⟩ :=
    bpPrefixLoop_spec (s₀ := s) henv hcsr.2.1 (htb_le.trans hps_le) hrep.2.1 (numBucketsWhp n_max)
      0 s_w0 (by omega)
      (fun x hx => by
        obtain rfl : x = 0 := by omega
        exact readPacked_writePacked_self _ _ _ _ _ (Nat.two_pow_pos _))
      (fun idx _ hmod => readPacked_writePacked_of_ne hw _ (by omega) 0) hw0_out
  rw [Nat.zero_add] at hbp_ev
  set s_bp := (Memory.spec 0).clientState s_w0
    (bpPrefixLoopProg ((rt, (0, 0)), numBucketsWhp n_max))
  have hfb_bp : ∀ x ≤ numBucketsWhp n_max,
      readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s_bp.mem x =
        csr.fbStart x := fun x hx =>
    (readPacked_congr hw (hidx := show x < numBucketsWhp n_max + 1 by omega)
      fun a ⟨ha1, _⟩ => hout_bp a (Or.inr ha1)).trans (hrep.2.1 x hx)
  -- Phase B: back pointers
  obtain ⟨hfr_fbp, hvp_fbp, hfbp_k, hout_fbp⟩ :=
    fillBackPtrOuterLoop_spec (s₀ := s_bp) henv hcsr.2.1 (htb_le.trans hps_le) hfb_bp hbp_ev
      (numBucketsWhp n_max) 0 s_bp (by omega) (fun _ h _ _ => absurd h (Nat.not_lt_zero _))
      (fun _ _ => rfl)
  rw [Nat.zero_add] at hfbp_k
  set s_fbp := (Memory.spec 0).clientState s_bp
    (fillBackPtrOuterLoopProg ((rt, 0), numBucketsWhp n_max))
  have hfb_fbp : ∀ x ≤ numBucketsWhp n_max,
      readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s_fbp.mem x =
        csr.fbStart x := fun x hx =>
    (readPacked_congr hw (hidx := show x < numBucketsWhp n_max + 1 by omega)
      fun a ⟨_, ha2⟩ => hout_fbp a (by omega)).trans (hfb_bp x hx)
  -- Phase C: in-place permutation of the quotient and value arrays
  have hv_pow : ∀ p, csr.vArr p < 2 ^ valBits V := fun p =>
    (hqv p).2.trans_le (max_le (Nat.le_pow_clog Nat.one_lt_two V) Nat.one_le_two_pow)
  have hfbp_s : ∀ a, (a < base + offBktMeta c U V w n_max ∨ base + offBackAux c U V w n_max ≤ a) →
      s_fbp.mem a = s.mem a := fun a ha =>
    (hout_fbp a (by omega)).trans (hout_bp a (by omega))
  obtain ⟨hpt_qv, hout_pt, hfr_pt, hvp_pt⟩ :=
    permuteByTargetProg_spec (mode := 2) (s := s_fbp) henv
      (fun i hi => ⟨(readPacked_congr hw (hidx := hi) fun a ⟨_, ha2⟩ => hfbp_s a (by omega)).trans
        (hrep.2.2 i hi).1, (hqv i).1⟩)
      (fun i hi => ⟨(readPacked_congr hw (hidx := hi) fun a ⟨_, ha2⟩ => hfbp_s a (by omega)).trans
        (hrep.2.2 i hi).2, hv_pow i⟩)
      (csrPermute_eval_spec (s₀ := s_fbp) henv hcsr.1 hcsr.2.1 (fun b hb => (hbnd_good b hb).1)
        htb_le hfb_fbp hfbp_k)
  set s_pt := (Memory.spec 0).clientState s_fbp
    (permuteByTargetProg (mkPermRt c U V w n_max base, 2))
  -- Phase D1: pool owners
  obtain ⟨hfr_po, hvp_po, hpo_j, hout_po⟩ :=
    fillPoolOwnerLoop_spec (s₀ := s_pt) henv (fun b hb => (hbnd_good b hb).1)
      (fun x hx => (readPacked_congr hw (hidx := show 2 * x < 16 * numBucketsWhp n_max by omega)
        fun a ⟨ha1, ha2⟩ => (hout_pt a (by omega)).trans (hout_fbp a (by omega))).trans
          (hbp_ev x hx))
      (poolSizeWhp n_max) 0 s_pt (by omega) (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun _ _ => rfl)
  rw [Nat.zero_add] at hpo_j
  set s_po := (Memory.spec 0).clientState s_pt
    (fillPoolOwnerLoopProg (((rt, bp (numBucketsWhp n_max)), 0), poolSizeWhp n_max))
  -- Phase D2: free stack
  obtain ⟨hfr_fs, hvp_fs, hfs_j, hout_fs⟩ :=
    fillFreeStackLoop_spec (totalBack := bp (numBucketsWhp n_max)) henv htb_le (poolSizeWhp n_max)
      0 s_po (by omega) (fun _ h => absurd h (Nat.not_lt_zero _))
  rw [Nat.zero_add] at hfs_j
  set s_fs := (Memory.spec 0).clientState s_po (fillFreeStackLoopProg
    (((rt, (bp (numBucketsWhp n_max), fs.poolFreeTop)), 0), poolSizeWhp n_max))
  have hfs_pt : ∀ a, (a < base + offPoolFreeStack c U V w n_max ∨
      base + offBtMeta c U V w n_max ≤ a) → s_fs.mem a = s_pt.mem a := fun a ha =>
    (hout_fs a (by omega)).trans (hout_po a (by omega))
  -- Phase D3: local-state bits
  obtain ⟨hfr_ls, hvp_ls, hls_loc, hout_ls⟩ :=
    fillLocStateOuterLoop_spec (s₀ := s_fs) henv hcsr.2.1
      (fun x hx => (readPacked_congr hw (hidx := show x < numBucketsWhp n_max + 1 by omega)
        fun a ⟨ha1, ha2⟩ => (hfs_pt a (by omega)).trans (hout_pt a (by omega))).trans
          (hfb_fbp x hx))
      (numBucketsWhp n_max) 0 s_fs (by omega) (fun _ h _ _ => absurd h (Nat.not_lt_zero _))
      (fun _ _ => rfl)
  rw [Nat.zero_add] at hls_loc
  set s_ls := (Memory.spec 0).clientState s_fs
    (fillLocStateOuterLoopProg ((rt, 0), numBucketsWhp n_max))
  -- Phase E1: zero all slices
  obtain ⟨hfr_ras, hvp_ras, hras_sl, hras_salt, hout_ras⟩ :=
    resetAllSlicesLoop_spec henv (3 * numBucketsWhp n_max) 0 s_ls (by omega)
      (fun _ h => absurd h (Nat.not_lt_zero _))
  rw [Nat.zero_add] at hras_sl
  set s_ras := (Memory.spec 0).clientState s_ls (resetAllSlicesLoopProg
    (((mkWhpCoreParams c U V w n_max, base), 0), 3 * numBucketsWhp n_max))
  have hras_pt : ∀ a, (a < base + offLocState c U V w n_max ∨
      (base + offFbStart c U V w n_max ≤ a ∧ a < base + offPoolFreeStack c U V w n_max) ∨
      base + offBtMeta c U V w n_max ≤ a) → s_ras.mem a = s_pt.mem a := fun a ha =>
    (hout_ras a (by omega)).trans ((hout_ls a (by omega)).trans (hfs_pt a (by omega)))
  -- The program: `csrToFastPart1aProg` then `csrToFastPart1bProg`
  have hstep : StepSpec w (base + largeSpaceWhp c U V w n_max) s
      (csrToFastPart1Prog (mkWhpCoreParams c U V w n_max, base)) s_ras fs.poolFreeTop := by
    obtain ⟨hmr_st, hmr_res, hmr_vp⟩ := mkHealRtGenProg_spec (c := c) (U := U) (V := V) (w := w)
      (n_max := n_max) (base := base) hth s
    obtain ⟨hmp_st, hmp_res, _, hmp_vp⟩ := mkPermRtGenProg_spec (c := c) (U := U) (V := V)
      (w := w) (n_max := n_max) (base := base) hth s
    obtain ⟨hmr_pt_st, hmr_pt_res, hmr_pt_vp⟩ := mkHealRtGenProg_spec (c := c) (U := U) (V := V)
      (w := w) (n_max := n_max) (base := base) hth s_pt
    have h1a : StepSpec w (base + largeSpaceWhp c U V w n_max) s
        (csrToFastPart1aProg (mkWhpCoreParams c U V w n_max, base)) s_pt
          (bp (numBucketsWhp n_max)) := by
      unfold csrToFastPart1aProg
      simp only [pure_bind]
      refine StepSpec.bind ⟨hmr_st, hmr_res, hmr_vp⟩ (StepSpec.bind ⟨hmp_st, hmp_res, hmp_vp⟩ ?_)
      simp only [hlBase_mk, hlW_mk, hlM_mk, hlGBits_mk, hlOffBm_mk]
      exact StepSpec.bind ⟨rfl, rfl, hvp_w0⟩ <| StepSpec.bind ⟨rfl, rfl, hvp_bp⟩ <|
        (StepSpec.readPackedGen_eq (N := 16 * numBucketsWhp n_max) hw (by omega) (by omega)
          (hbp_ev _ le_rfl)).bind <|
        StepSpec.bind ⟨rfl, rfl, hvp_fbp⟩ <| StepSpec.bind ⟨rfl, rfl, hvp_pt⟩ (StepSpec.pure _ _)
    unfold csrToFastPart1Prog csrToFastPart1bProg
    simp only [pure_bind]
    refine h1a.bind (StepSpec.bind ⟨hmr_pt_st, hmr_pt_res, hmr_pt_vp⟩ ?_)
    simp only [hlM_mk, hlPoolSize_mk]
    exact StepSpec.bind (clampSubProg_spec htb_le s_pt) <| StepSpec.bind ⟨rfl, rfl, hvp_po⟩ <|
      StepSpec.bind ⟨rfl, rfl, hvp_fs⟩ <| StepSpec.bind ⟨rfl, rfl, hvp_ls⟩ <|
      StepSpec.bind ⟨rfl, rfl, hvp_ras⟩ (StepSpec.pure _ _)
  refine ⟨s_ras, hstep,
    hfr_ras.trans <| hfr_ls.trans <| hfr_fs.trans <| hfr_po.trans <| hfr_pt.trans <|
      hfr_fbp.trans hfr_bp,
    SeedWhpMemRep.congr_hash hw (fun a _ ha2 => ((hras_pt a (by omega)).trans
      ((hout_pt a (by omega)).trans (hfbp_s a (by omega)))).symm) hseed,
    fun x hx => ?_, fun i hi => ?_, fun b hb loc hloc => ?_, fun b hb k hk => ?_,
    fun j hj => ?_, hras_sl, fun b hb => ?_, fun a ha => ?_⟩
  · exact (readPacked_congr hw (hidx := show x < numBucketsWhp n_max + 1 by omega)
      fun a ⟨ha1, ha2⟩ => (hras_pt a (by omega)).trans (hout_pt a (by omega))).trans (hfb_fbp x hx)
  · exact ⟨(readPacked_congr hw (hidx := hi) fun a ⟨_, ha2⟩ => hras_pt a (by omega)).trans
        (hpt_qv i hi).1,
      (readPacked_congr hw (hidx := hi) fun a ⟨_, ha2⟩ => hras_pt a (by omega)).trans
        (hpt_qv i hi).2⟩
  · rw [readPacked_congr hw (hidx := mul_add_lt_mul_bound hb hloc)
      fun a ⟨_, ha2⟩ => hout_ras a (by omega), hls_loc b hb loc hloc]
    simp only [fs, csrToFast, hb, true_and, ↓reduceIte]
  · rw [readPacked_congr hw (hidx := mul_add_lt_mul_bound hb hk)
      fun a ⟨ha1, ha2⟩ => (hras_pt a (by omega)).trans (hout_pt a (by omega)), hfbp_k b hb k hk]
    simp only [fs, csrToFast, hb, true_and, ↓reduceIte]
  · dsimp only [fs, csrToFast]
    exact ⟨(readPacked_congr hw (hidx := hj) fun a ⟨ha1, _⟩ =>
        (hout_ras a (by omega)).trans (hout_ls a (by omega))).trans (hfs_j j hj),
      (readPacked_congr hw (hidx := hj) fun a ⟨ha1, _⟩ =>
        (hout_ras a (by omega)).trans ((hout_ls a (by omega)).trans (hout_fs a (by omega)))).trans
        (hpo_j j hj)⟩
  · have hidx : 16 * b + 1 < 16 * numBucketsWhp n_max := by omega
    rw [hras_salt _ hidx (by omega), readPacked_congr hw (hidx := hidx) fun a ⟨ha1, ha2⟩ =>
      (hout_ls a (by omega)).trans ((hfs_pt a (by omega)).trans
        ((hout_pt a (by omega)).trans (hout_fbp a (by omega))))]
    exact (hbp_odd _ hidx (by omega)).trans (hsalts_mem b hb)
  · exact (hras_pt a (by omega)).trans ((hout_pt a (by omega)).trans (hfbp_s a (by omega)))

private def CsrToFastPart1Pre (w : ℕ) (d : WhpCoreParams × ℕ) (_s : Memory.State) : Prop :=
  WhpLargeEnvGen w d.1 d.2

private theorem realizes_csrToFastPart1a :
    Realizes .exact csrToFastPart1aProg
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := ℕ))
      CsrToFastPart1Pre
      (fun _ _ => 0) := by
  unfold csrToFastPart1aProg
  have hcs_rp : ∀ y s', (Memory.spec 0).clientState s' (readPackedGenProg y) = s' :=
    fun _ _ => rfl
  realize [realizes_mkHealRtGen, realizes_mkPermRtGen, realizes_readPackedGen,
    realizes_writePackedGen, realizes_bpPrefixLoop, realizes_fillBackPtrOuterLoop,
    realizes_permuteByTarget]
  all_goals (
    rcases d with ⟨cp, base⟩
    dsimp only [CsrToFastPart1Pre, WhpLargeEnvGen] at h
    obtain ⟨c, U, V, w₀, n_max, henv, rfl⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    have hth := henv.2.2.2.1
    have hM_pos : 0 < numBucketsWhp n_max := Nat.two_pow_pos _
    obtain ⟨hM_lt, h16M, _, _, _, _, _, _⟩ := hl_bounds henv
    obtain ⟨hmr_st, hmr_res, _⟩ := mkHealRtGenProg_spec (c := c) (U := U) (V := V) (w := w)
      (n_max := n_max) (base := base) hth s
    obtain ⟨hmp_st, hmp_res, _, _⟩ := mkPermRtGenProg_spec (c := c) (U := U) (V := V) (w := w)
      (n_max := n_max) (base := base) hth s
    simp only [hmr_st, hmr_res, hmp_st, hmp_res, hcs_rp,
      hlBase_mk, hlW_mk, hlM_mk, hlGBits_mk, hlOffBm_mk, Prod.mk.eta] at *
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_of_le_n_max (by omega)
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | exact to_true_exists (henv.bktMeta_safe (idx := 0) (by omega))
    | exact to_true_exists (henv.bktMeta_safe (idx := 2 * numBucketsWhp n_max) (by omega))
    | exact bpPrefixLoop_safe henv (numBucketsWhp n_max) 0 0 _ (by omega)
    | exact fillBackPtrOuterLoop_safe henv (numBucketsWhp n_max) 0 _ (by omega)
  )

private theorem realizes_csrToFastPart1b :
    Realizes .exact csrToFastPart1bProg
      (WordEncoding.encode (α := (WhpCoreParams × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => WhpLargeEnvGen w d.1.1 d.1.2)
      (fun _ _ => 0) := by
  unfold csrToFastPart1bProg
  have hcs_cl : ∀ y s', (Memory.spec 0).clientState s' (clampSubProg y) = s' :=
    clientState_clampSubProg
  realize [realizes_mkHealRtGen, realizes_clampSub, realizes_fillPoolOwnerLoop,
    realizes_fillFreeStackLoop, realizes_fillLocStateOuterLoop, realizes_resetAllSlicesLoop]
  all_goals (
    rcases d with ⟨⟨cp, base⟩, tb⟩
    dsimp only [WhpLargeEnvGen] at h
    obtain ⟨c, U, V, w₀, n_max, henv, rfl⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    have hth := henv.2.2.2.1
    obtain ⟨_, h16M, _, _, _, _, _, _⟩ := hl_bounds henv
    obtain ⟨hmr_st, hmr_res, _⟩ := mkHealRtGenProg_spec (c := c) (U := U) (V := V) (w := w)
      (n_max := n_max) (base := base) hth s
    simp only [hmr_st, hmr_res, hcs_cl, hlM_mk, hlPoolSize_mk, Prod.mk.eta] at *
    first
    | exact henv.fits_of_le_n_max (by omega)
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | exact fillPoolOwnerLoop_safe henv (poolSizeWhp n_max) 0 _ (by omega)
    | exact fillFreeStackLoop_safe henv (poolSizeWhp n_max) 0 _ (by omega)
    | exact fillLocStateOuterLoop_safe henv (numBucketsWhp n_max) 0 _ (by omega)
    | exact resetAllSlicesLoop_safe henv (3 * numBucketsWhp n_max) 0 _ (by omega)
  )

private theorem realizes_csrToFastPart1 :
    Realizes .exact csrToFastPart1Prog
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := ℕ))
      CsrToFastPart1Pre
      (fun _ _ => 0) := by
  unfold csrToFastPart1Prog
  realize [realizes_csrToFastPart1a, realizes_csrToFastPart1b]
  all_goals
    rcases d with ⟨cp, base⟩
    exact h

/-- Precondition for `csrToFastGenProg` (`d = (wp, base)`). -/
@[expose] def CsrToFastPre (w : ℕ) (d : WhpParams × ℕ) (s : Memory.State) : Prop :=
  ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (csr : CsrState) (dict : Dictionary.State U)
      (salts : ℕ → ℕ),
    WhpLargeEnv c U V w₀ n_max w d.2 ∧
    d.1 = mkWhpParams c U V w₀ n_max ∧
    SeedWhpMemRep d.2 c U w₀ n_max θ s.mem ∧
    CsrMemRep d.2 c U V w₀ n_max csr s.mem ∧
    ValidCsrState U V n_max (bktHash c U n_max θ.1) csr dict ∧
    (∀ p, csr.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr.vArr p < max V 1) ∧
    GoodSeedOnState c U n_max θ dict ∧
    (∀ b < numBucketsWhp n_max,
      readPacked (d.2 + offBktMeta c U V w₀ n_max) (globalPtrBits n_max) w s.mem (16 * b + 1) =
        salts b)

/-- `Realizes .exact` certificate for `csrToFastGenProg`. -/
theorem realizes_csrToFastGen :
    Realizes .exact csrToFastGenProg
      (WordEncoding.encode (α := WhpParams × ℕ))
      (WordEncoding.encode (α := Unit))
      CsrToFastPre
      (fun _ _ => 0) := by
  unfold csrToFastGenProg
  realize [realizes_csrToFastPart1, realizes_mkHealRtGen, realizes_mkHashRtGen,
    realizes_buildAllBucketsOuterLoop, realizes_fillFinalBktMetaLoop,
    realizes_zeroTrieChildrenLoop, realizes_writeHealHdrsAndTrieMeta]
  all_goals (
    rcases d with ⟨wp, base⟩
    dsimp only [CsrToFastPre] at h
    obtain ⟨c, U, V, w₀, n_max, θ, csr, dict, salts, henv, rfl, hseed, hrep, hcsr, hqv, hgood,
      hsalts_mem⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    have hth := henv.2.2.2.1
    have hwp1 : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
      unfold mkWhpParams; rw [ite_eq_right (Nat.not_lt.mpr hth)]
    obtain ⟨s_ras, ⟨hp1_st, hp1_res, -⟩, -, hseed_ras, -, -, -, -, -, hras_sl, -, -⟩ :=
      csrToFastPart1_spec henv hseed hrep hcsr hqv hgood hsalts_mem
    obtain ⟨hmr_st, hmr_res, _⟩ := mkHealRtGenProg_spec (c := c) (U := U) (V := V) (w := w)
      (n_max := n_max) (base := base) hth s_ras
    obtain ⟨hmh_st, hmh_res, _, _⟩ := mkHashRtGenProg_spec (c := c) (U := U) (V := V) (w := w)
      (n_max := n_max) (base := base) hth s_ras
    simp only [hwp1] at *
    simp only [hp1_st, hp1_res, hmr_st, hmr_res, hmh_st, hmh_res, Prod.mk.eta,
      wp_large_offTrieChild0 hth, wp_large_offTrieChild1 hth,
      wp_large_offTrieMeta0 hth, wp_large_offTrieMeta1 hth, mkHealRt, hlM, hlTcEntries] at *
    first
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | exact buildAllBucketsOuterLoop_safe henv (numBucketsWhp n_max) 0 _ (by omega) hseed_ras
        (fun sIdx hsIdx _ => hras_sl sIdx hsIdx)
    | exact fillFinalBktMetaLoop_safe henv (numBucketsWhp n_max) 0 _ (by omega)
    | exact zeroTrieChildrenLoop_safe henv (trieChildEntriesWhp c n_max) 0 _ (by omega)
    | exact ⟨c, U, V, w, n_max, henv, rfl, rfl, rfl⟩
  )

/-- Exact specification of `csrToFastGenProg`: refines `csrToFast c U n_max θ csr salts` into
`FastMemRep` while preserving `SeedWhpMemRep`, `frontier`, and caller memory outside
`[base, base + largeSpaceWhp c U V w n_max)`. -/
theorem csrToFastGenProg_spec {c U V w n_max base : ℕ}
    {θ : SeedWhp c U n_max} {csr : CsrState} {dict : Dictionary.State U} {salts : ℕ → ℕ}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : CsrMemRep base c U V w n_max csr s.mem)
    (hcsr : ValidCsrState U V n_max (bktHash c U n_max θ.1) csr dict)
    (hqv : ∀ p, csr.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr.vArr p < max V 1)
    (hgood : GoodSeedOnState c U n_max θ dict)
    (hsalts_mem : ∀ b < numBucketsWhp n_max,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem (16 * b + 1) =
        salts b) :
    let prog := csrToFastGenProg (mkWhpParams c U V w n_max, base)
    let s' := (Memory.spec 0).clientState s prog
    SeedWhpMemRep base c U w n_max θ s'.mem ∧
    FastMemRep base c U V w n_max (csrToFast c U n_max θ csr salts) s'.mem ∧
    s'.frontier = s.frontier ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    (∀ a, (a < base ∨ base + largeSpaceWhp c U V w n_max ≤ a) → s'.mem a = s.mem a) := by
  have hw := henv.2.1
  have hth := henv.2.2.2.1
  -- the layout chain for `omega`, minus the hash-table widths it never needs
  obtain ⟨_, -, -, -, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    largeOffsetChain c U V w n_max
  obtain ⟨_, h16M, _, hps_le, _, _, _, _⟩ := hl_bounds henv
  obtain ⟨hbnd_good, _⟩ := csrToFast_bounds_of_good hth hcsr hgood
  obtain ⟨_, hbp_adj, _, hbp_mono⟩ := backPrefix_spec (numBucketsWhp n_max) (capFrontWhp n_max)
    csr.fbStart
  set fs := csrToFast c U n_max θ csr salts with hfs
  -- Phases A–E1: `csrToFastPart1Prog`
  obtain ⟨s_ras, hp1_step, hfr_ras, hseed_ras, hfb_ras, hqv_ras, hls_ras, hbp_ras, hpool_ras,
    hras_sl, hsalts_ras, hout_ras⟩ :=
    csrToFastPart1_spec henv hseed hrep hcsr hqv hgood hsalts_mem
  set rt := mkHealRt c U V w n_max base
  set hrt := mkHashRt c U w n_max base
  -- Phase E2: `buildAllBucketsOuterLoopProg`
  have hbp_ps : ∀ b < numBucketsWhp n_max,
      ∀ k < (csr.fbStart (b + 1) - csr.fbStart b) - capFrontWhp n_max,
        fs.backPtr b k < poolSizeWhp n_max := by
    intro b hb k hk
    have hcnt : fs.bktCount b = csr.fbStart (b + 1) - csr.fbStart b := ite_eq_left hb
    rw [show fs.backPtr b k = _ from ite_eq_left (⟨hb, hcnt ▸ hk⟩ :
      b < numBucketsWhp n_max ∧ k < fs.bktCount b - capFrontWhp n_max)]
    have := hbp_mono (b + 1) (numBucketsWhp n_max) hb le_rfl
    have := hbp_adj b hb
    omega
  obtain ⟨hfr_bab, hvp_bab, hbab_sl, hbab_salts, hout_bab⟩ :=
    buildAllBucketsOuterLoop_spec (salts := salts) (s₀ := s_ras)
      henv hcsr.2.1 hbnd_good hbp_ps hseed_ras hfb_ras (fun i hi => (hqv_ras i hi).1) hbp_ras
      (numBucketsWhp n_max) 0 s_ras (by omega)
      (fun sIdx hsIdx => by simp only [Nat.not_lt_zero, ↓reduceIte]; exact hras_sl sIdx hsIdx)
      hsalts_ras (fun _ _ => rfl)
  rw [Nat.zero_add] at hbab_sl
  set s_bab := (Memory.spec 0).clientState s_ras (buildAllBucketsOuterLoopProg
    ((((mkWhpCoreParams c U V w n_max, base), (rt, hrt)), 0), numBucketsWhp n_max))
  -- Phase F: `fillFinalBktMetaLoopProg`
  have hfb_mono := fbStart_mono_of_adj hcsr.2.1
  obtain ⟨hfr_ffm, hvp_ffm, hffm_bm, hffm_keep, hout_ffm⟩ :=
    fillFinalBktMetaLoop_spec (s₀ := s_bab) henv
      (fun b hb => ⟨hcsr.2.1 b hb, Nat.sub_le_of_le_add
        ((hfb_mono (b + 1) _ hb le_rfl).trans hcsr.2.2.1 |>.trans (Nat.le_add_right _ _))⟩)
      (fun x hx => (readPacked_congr hw (hidx := show x < numBucketsWhp n_max + 1 by omega)
        fun a ⟨ha1, ha2⟩ => hout_bab a (by omega)).trans (hfb_ras x hx))
      (numBucketsWhp n_max) 0 s_bab (by omega) (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun _ _ _ => rfl) (fun _ _ => rfl)
  rw [Nat.zero_add] at hffm_bm
  set s_ffm := (Memory.spec 0).clientState s_bab (fillFinalBktMetaLoopProg ((rt, 0),
    numBucketsWhp n_max))
  -- Phase G1: `zeroTrieChildrenLoopProg`
  obtain ⟨hfr_ztc, hvp_ztc, hztc_ch, hout_ztc⟩ :=
    zeroTrieChildrenLoop_spec henv (trieChildEntriesWhp c n_max) 0 s_ffm (by omega)
      (fun _ h => absurd h (Nat.not_lt_zero _))
  rw [Nat.zero_add] at hztc_ch
  set s_ztc := (Memory.spec 0).clientState s_ffm (zeroTrieChildrenLoopProg
    (((rt, (offTrieChild0 c U V w n_max, offTrieChild1 c U V w n_max)), 0),
      trieChildEntriesWhp c n_max))
  -- Phase G2: `writeHealHdrsAndTrieMetaProg`
  obtain ⟨hfr_whd, hvp_whd, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11,
    hm12, hm13, hm14, hm15, htm0_2, htm1_2, hout_whd⟩ :=
    writeHealHdrsAndTrieMetaProg_spec (freeTop := fs.poolFreeTop) henv
      (henv.fits_of_le_n_max ((Nat.sub_le _ _).trans hps_le)) s_ztc
  set s_fin := (Memory.spec 0).clientState s_ztc (writeHealHdrsAndTrieMetaProg
    ((rt, (offTrieMeta0 c U V w n_max, offTrieMeta1 c U V w n_max)), fs.poolFreeTop))
  have htot_step : StepSpec w (base + largeSpaceWhp c U V w n_max) s
      (csrToFastGenProg (mkWhpParams c U V w n_max, base)) s_fin () := by
    obtain ⟨hmr_st, hmr_res, hmr_vp⟩ := mkHealRtGenProg_spec (c := c) (U := U) (V := V)
      (w := w) (n_max := n_max) (base := base) hth s_ras
    obtain ⟨hmh_st, hmh_res, _, hmh_vp⟩ := mkHashRtGenProg_spec (c := c) (U := U) (V := V)
      (w := w) (n_max := n_max) (base := base) hth s_ras
    unfold csrToFastGenProg
    simp only [pure_bind, show (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max from
      congrArg Prod.fst (ite_eq_right (Nat.not_lt.mpr hth))]
    refine hp1_step.bind <| StepSpec.bind ⟨hmr_st, hmr_res, hmr_vp⟩ <|
      StepSpec.bind ⟨hmh_st, hmh_res, hmh_vp⟩ ?_
    dsimp only [mkHealRt, hlM, hlTcEntries, rt, hrt] at hvp_bab hvp_ffm hvp_ztc hvp_whd ⊢
    simp only [wp_large_offTrieChild0 hth, wp_large_offTrieChild1 hth,
      wp_large_offTrieMeta0 hth, wp_large_offTrieMeta1 hth]
    exact StepSpec.bind ⟨rfl, rfl, hvp_bab⟩ <| StepSpec.bind ⟨rfl, rfl, hvp_ffm⟩ <|
      StepSpec.bind ⟨rfl, rfl, hvp_ztc⟩ ⟨rfl, rfl, hvp_whd⟩
  -- Frame facts from the final state back to the phase that last wrote each segment
  have hfin_ffm : ∀ a, base + 16 ≤ a → a < base + offTrieChild0 c U V w n_max →
      s_fin.mem a = s_ffm.mem a := fun a ha1 ha2 =>
    (hout_whd a (by omega)).trans (hout_ztc a (by omega))
  have hfin_ras : ∀ a, base + 16 ≤ a → (a < base + offBktMeta c U V w n_max ∨
      (base + offFbStart c U V w n_max ≤ a ∧ a < base + offBtMeta c U V w n_max)) →
      s_fin.mem a = s_ras.mem a := fun a ha1 ha2 =>
    (hfin_ffm a ha1 (by omega)).trans ((hout_ffm a (by omega)).trans (hout_bab a (by omega)))
  have htc : ∀ idx < trieChildEntriesWhp c n_max,
      readPacked (base + offTrieChild0 c U V w n_max) (globalPtrBits n_max) w s_fin.mem idx = 0 ∧
      readPacked (base + offTrieChild1 c U V w n_max) (globalPtrBits n_max) w s_fin.mem idx = 0 :=
    fun idx hidx =>
      ⟨(readPacked_congr hw (hidx := hidx) fun a ⟨_, ha2⟩ => hout_whd a (by omega)).trans
        (hztc_ch idx hidx).1,
      (readPacked_congr hw (hidx := hidx) fun a ⟨_, ha2⟩ => hout_whd a (by omega)).trans
        (hztc_ch idx hidx).2⟩
  dsimp only
  rw [htot_step.1]
  refine ⟨SeedWhpMemRep.congr_hash hw (fun a ha1 ha2 => (hfin_ras a (by omega) (by omega)).symm)
    hseed_ras, ?_, hfr_whd.trans (hfr_ztc.trans (hfr_ffm.trans (hfr_bab.trans hfr_ras))),
    htot_step.2.2, fun a ha => ?_⟩
  · have rp : ∀ {off k N idx val}, idx < N → 16 ≤ off →
        (off + packedWords N k w ≤ offBktMeta c U V w n_max ∨ (offFbStart c U V w n_max ≤ off ∧
          off + packedWords N k w ≤ offBtMeta c U V w n_max)) →
        readPacked (base + off) k w s_ras.mem idx = val →
        readPacked (base + off) k w s_fin.mem idx = val := fun hidx h16 hreg h =>
      (readPacked_congr hw (hidx := hidx) fun a ⟨ha1, ha2⟩ =>
        hfin_ras a (by omega) (by omega)).trans h
    have hmt_pos : 1 ≤ maxTrieNodesWhp c n_max := by unfold maxTrieNodesWhp; omega
    have htrie_idx : ∀ {u ch}, u < maxTrieNodesWhp c n_max → ch < 2 ^ bCharWhp n_max →
        u * 2 ^ bCharWhp n_max + ch < trieChildEntriesWhp c n_max := fun hu hch => by
      unfold trieChildEntriesWhp; exact mul_add_lt_mul_bound hu hch
    dsimp only [FastMemRep, BufTrieMemRep, emptyBufTrie]
    refine ⟨Nat.zero_le _, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11,
      fun i hi => ⟨rp hi (by omega) (by omega) (hqv_ras i hi).1,
        rp hi (by omega) (by omega) (hqv_ras i hi).2⟩,
      fun b hb loc hloc => rp (mul_add_lt_mul_bound hb hloc) (by omega) (by omega)
        (hls_ras b hb loc hloc),
      fun b hb => ?_,
      fun b hb k hk => rp (mul_add_lt_mul_bound hb hk) (by omega) (by omega) (hbp_ras b hb k hk),
      fun j hj => ⟨rp hj (by omega) (by omega) (hpool_ras j hj).1,
        rp hj (by omega) (by omega) (hpool_ras j hj).2⟩,
      fun sIdx hsIdx => ?_,
      ⟨hmt_pos, Nat.zero_le _, hm12, hm13, fun u hu ch hch => (htc _ (htrie_idx hu hch)).1,
        fun _ h1 h2 => absurd h1 (Nat.not_le.mpr h2),
        fun u hu => by obtain rfl := Nat.lt_one_iff.mp hu; exact ⟨htm0_2, fun h => absurd rfl h⟩,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      ⟨hmt_pos, Nat.zero_le _, hm14, hm15, fun u hu ch hch => (htc _ (htrie_idx hu hch)).2,
        fun _ h1 h2 => absurd h1 (Nat.not_le.mpr h2),
        fun u hu => by obtain rfl := Nat.lt_one_iff.mp hu; exact ⟨htm1_2, fun h => absurd rfl h⟩,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · have hbm : ∀ idx < 16 * numBucketsWhp n_max,
          readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s_fin.mem idx =
            readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s_ffm.mem idx :=
        fun idx hidx => readPacked_congr hw (hidx := hidx) fun a ⟨ha1, ha2⟩ =>
          hfin_ffm a (by omega) (by omega)
      have hs_b := (hffm_keep (16 * b + 1) (by omega) (Or.inl (by omega))).trans
        (hbab_salts b hb)
      obtain ⟨_, _, _, _, _, _, _, _, _⟩ := hffm_bm b hb
      rw [show fs.bktCount b = _ from ite_eq_left hb, show fs.liveInsCount b = _ from
        ite_eq_left hb, show fs.bktSalt b = salts b from ite_eq_left hb]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact (hbm _ (by omega)).trans (by assumption)
    · have hdiv_lt : sIdx / 3 < numBucketsWhp n_max := by omega
      have hsl_bab := hbab_sl sIdx hsIdx
      rw [ite_eq_left hdiv_lt] at hsl_bab
      have hbm_bab : ∀ idx < 16 * numBucketsWhp n_max, 10 ≤ idx % 16 →
          readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s_fin.mem idx =
            readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s_bab.mem idx :=
        fun idx hidx h10 => (readPacked_congr hw (hidx := hidx) fun a ⟨ha1, ha2⟩ =>
          hfin_ffm a (by omega) (by omega)).trans (hffm_keep idx hidx (Or.inr h10))
      simpa only [hfs, csrToFast, hdiv_lt, true_and, ↓reduceIte] using
        bTreeSliceMemRep_congr hw hsIdx
          ⟨hbm_bab _ (by omega) (by omega), hbm_bab _ (by omega) (by omega)⟩
          (fun a ha1 ha2 => (hfin_ffm a (by omega) ha2).trans (hout_ffm a (by omega))) hsl_bab
  · exact (hout_whd a (by omega)).trans <| (hout_ztc a (by omega)).trans <|
      (hout_ffm a (by omega)).trans <| (hout_bab a (by omega)).trans (hout_ras a (by omega))

/-! ## Section 2: `trySelfHealGenProg` (`CsrMemRep → WhpMemRep`) -/

/-- Check `GoodSeedOnState` on `CsrMemRep` and immediately convert in place to `FastMemRep` if
`ok = 1` (`d = (wp, base)`). -/
@[irreducible] def trySelfHealGenProg : WhpParams × ℕ → Memory.Prog Unit
  | d => do
    let one_v ← pure 1
    let ok ← checkGoodSeedOnStateGenProg d
    if ok = one_v then
      csrToFastGenProg d
    else
      pure ()

/-- Precondition for `trySelfHealGenProg` (`d = (wp, base)`). -/
@[expose] def TrySelfHealPre (w : ℕ) (d : WhpParams × ℕ) (s : Memory.State) : Prop :=
  ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (csr : CsrState) (dict : Dictionary.State U),
    WhpLargeEnv c U V w₀ n_max w d.2 ∧
    d.1 = mkWhpParams c U V w₀ n_max ∧
    SeedWhpMemRep d.2 c U w₀ n_max θ s.mem ∧
    CsrMemRep d.2 c U V w₀ n_max csr s.mem ∧
    ValidCsrState U V n_max (bktHash c U n_max θ.1) csr dict ∧
    (∀ p, csr.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr.vArr p < max V 1)

/-- `Realizes .exact` certificate for `trySelfHealGenProg`. -/
theorem realizes_trySelfHealGen :
    Realizes .exact trySelfHealGenProg
      (WordEncoding.encode (α := WhpParams × ℕ))
      (WordEncoding.encode (α := Unit))
      TrySelfHealPre
      (fun _ _ => 0) := by
  unfold trySelfHealGenProg
  realize [realizes_checkGoodSeedOnStateGen, realizes_csrToFastGen]
  all_goals (
    rcases d with ⟨wp, base⟩
    dsimp only [TrySelfHealPre] at h
    obtain ⟨c, U, V, w₀, n_max, θ, csr, dict, henv, rfl, hseed, hrep, hcsr, hqv⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    first
    | exact henv.fits_const (by decide)
    | exact ⟨c, U, V, w, n_max, θ, henv, rfl, hseed⟩
    | (obtain ⟨hck_res, hck_seed, hck_rep, hck_salts, _, _, _⟩ :=
         checkGoodSeedOnStateGenProg_spec henv hseed hrep hcsr (s := s)
       have hok_eq : (checkGoodSeedOnState c U n_max θ csr).1 = true := by
         cases hok : (checkGoodSeedOnState c U n_max θ csr).1
         · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hck_res
           omega
         · rfl
       have hgood : GoodSeedOnState c U n_max θ dict :=
         (checkGoodSeedOnState_spec hcsr).1.mp hok_eq
       exact ⟨c, U, V, w, n_max, θ, csr, dict, (checkGoodSeedOnState c U n_max θ csr).2,
         henv, rfl, hck_seed, hck_rep, hcsr, hqv, hgood, hck_salts⟩)
  )

/-- Exact specification of `trySelfHealGenProg`: refines `trySelfHeal c U n_max θ csr` into
`WhpMemRep` while preserving `frontier` and memory outside `[base, base + largeSpaceWhp)`. -/
theorem trySelfHealGenProg_spec {c U V w n_max base : ℕ}
    {θ : SeedWhp c U n_max} {csr : CsrState} {dict : Dictionary.State U}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : CsrMemRep base c U V w n_max csr s.mem)
    (hcsr : ValidCsrState U V n_max (bktHash c U n_max θ.1) csr dict)
    (hqv : ∀ p, csr.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr.vArr p < max V 1) :
    let prog := trySelfHealGenProg (mkWhpParams c U V w n_max, base)
    let s' := (Memory.spec 0).clientState s prog
    WhpMemRep base c U V w n_max θ (trySelfHeal c U n_max θ csr) s'.mem ∧
    s'.frontier = s.frontier ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    (∀ a, (a < base ∨ base + largeSpaceWhp c U V w n_max ≤ a) → s'.mem a = s.mem a) := by
  have hth := henv.2.2.2.1
  obtain ⟨hck_res, hck_seed, hck_rep, hck_salts, hck_fr, hck_vp, hck_out⟩ :=
    checkGoodSeedOnStateGenProg_spec henv hseed hrep hcsr (s := s)
  set prog := trySelfHealGenProg (mkWhpParams c U V w n_max, base)
  set s1 := (Memory.spec 0).clientState s
    (checkGoodSeedOnStateGenProg (mkWhpParams c U V w n_max, base))
  dsimp only [trySelfHeal]
  cases hok : (checkGoodSeedOnState c U n_max θ csr).1
  · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hck_res ⊢
    have hstep : StepSpec w (base + largeSpaceWhp c U V w n_max) s prog s1 () := by
      dsimp only [prog]
      unfold trySelfHealGenProg
      simpa only [pure_bind] using StepSpec.bind ⟨rfl, hck_res, hck_vp⟩
        (by simpa only [Nat.zero_ne_one, ↓reduceIte] using StepSpec.pure _ _)
    rw [hstep.1]
    exact ⟨⟨hth, hck_seed, hck_rep⟩, hck_fr, hstep.2.2, hck_out⟩
  · obtain ⟨hcf_seed, hcf_rep, hcf_fr, hcf_vp, hcf_out⟩ := csrToFastGenProg_spec henv
      hck_seed hck_rep hcsr hqv ((checkGoodSeedOnState_spec hcsr).1.mp hok) hck_salts (s := s1)
    simp only [hok, ↓reduceIte] at hck_res ⊢
    have hstep : StepSpec w (base + largeSpaceWhp c U V w n_max) s prog
        ((Memory.spec 0).clientState s1 (csrToFastGenProg (mkWhpParams c U V w n_max, base)))
        () := by
      dsimp only [prog]
      unfold trySelfHealGenProg
      simpa only [pure_bind] using StepSpec.bind ⟨rfl, hck_res, hck_vp⟩
        (ite_eq_left rfl ▸ ⟨rfl, rfl, hcf_vp⟩)
    rw [hstep.1]
    exact ⟨⟨hth, hcf_seed, hcf_rep⟩, hcf_fr.trans hck_fr, hstep.2.2,
      fun a ha => (hcf_out a ha).trans (hck_out a ha)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
