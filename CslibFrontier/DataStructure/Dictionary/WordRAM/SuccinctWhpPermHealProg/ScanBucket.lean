/-
Copyright (c) 2026 Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSmallCsrProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Internal
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.WramOmega

/-!
# `PermRt` Runtime Bundle and `scanBucketLoopProg` Interval Scanner

This module defines the 19-word `PermRt` parameter bundle, its segment-safety lemmas, and the
bucket-interval scanner `scanBucketLoopProg` shared by `permuteByTargetProg`, `fastToCsrGenProg`,
and `checkGoodSeedOnStateGenProg`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.PermRt`, `mkPermRt`, `PermRtEnvGen`,
  `mkPermRtGenProg`: runtime bundle for permutation and self-healing loops.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.scanBucketLoopProg`, `ScanBucketLoopSafe`:
  certified bucket-interval scanner.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_mkPermRtGen`,
  `mkPermRtGenProg_spec`, `realizes_scanBucketLoop`, `scanBucketLoop_invariant`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open scoped BigOperators
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.Dynamic (logLogFactor one_le_logLogFactor)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local wram_arith] offPoolOwner offPoolFreeStack offBackAux offQuotWhp offHashFp
  offHashBkt

/-! ## Section 2: `PermRt`, `scanBucketProg`, `permuteByTargetProg`, and `fastToCsrGenProg` -/

/-- Compact 19-word runtime parameter bundle for `permuteByTarget`, `fastToCsr`, and `csrToFast`
array loops:
`(((base, w), (n_max, M)), (((cf, cb), (frontTotal, poolSize)),`
`(((gBits, quotBits), (valBits, permActBits)),`
`((offQuot, offVal), ((offPermAct, offBktMeta), (offFbStart, (offBackPtr, offPoolOwner)))))))`. -/
abbrev PermRt : Type :=
  ((ℕ × ℕ) × (ℕ × ℕ)) ×
    (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (((ℕ × ℕ) × (ℕ × ℕ)) ×
        ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))))))

/-- Base word address extracted from `PermRt`. -/
@[expose] def prBase (p : PermRt) : ℕ := p.1.1.1
/-- Machine word width `w` extracted from `PermRt`. -/
@[expose] def prW (p : PermRt) : ℕ := p.1.1.2
/-- Capacity `n_max` extracted from `PermRt`. -/
@[expose] def prNMax (p : PermRt) : ℕ := p.1.2.1
/-- Bucket count `numBucketsWhp n_max` extracted from `PermRt`. -/
@[expose] def prM (p : PermRt) : ℕ := p.1.2.2
/-- Front-yard capacity `capFrontWhp n_max` extracted from `PermRt`. -/
@[expose] def prCF (p : PermRt) : ℕ := p.2.1.1.1
/-- Backyard pointer capacity `capBackWhp n_max` extracted from `PermRt`. -/
@[expose] def prCB (p : PermRt) : ℕ := p.2.1.1.2
/-- Total front-yard slot count `M * cf` extracted from `PermRt`. -/
@[expose] def prFrontTotal (p : PermRt) : ℕ := p.2.1.2.1
/-- Backyard pool size `poolSizeWhp n_max` extracted from `PermRt`. -/
@[expose] def prPoolSize (p : PermRt) : ℕ := p.2.1.2.2
/-- Global pointer bit-width `globalPtrBits n_max` extracted from `PermRt`. -/
@[expose] def prGBits (p : PermRt) : ℕ := p.2.2.1.1.1
/-- Quotient bit-width `quotBitsWhp U n_max` extracted from `PermRt`. -/
@[expose] def prQuotBits (p : PermRt) : ℕ := p.2.2.1.1.2
/-- Value bit-width `valBits V` extracted from `PermRt`. -/
@[expose] def prValBits (p : PermRt) : ℕ := p.2.2.1.2.1
/-- Permutation active-flag bit-width extracted from `PermRt`. -/
@[expose] def prPermActBits (p : PermRt) : ℕ := p.2.2.1.2.2
/-- Offset `offQuotWhp` extracted from `PermRt`. -/
@[expose] def prOffQuot (p : PermRt) : ℕ := p.2.2.2.1.1
/-- Offset `offValWhp` extracted from `PermRt`. -/
@[expose] def prOffVal (p : PermRt) : ℕ := p.2.2.2.1.2
/-- Offset `offPermAct` extracted from `PermRt`. -/
@[expose] def prOffPermAct (p : PermRt) : ℕ := p.2.2.2.2.1.1
/-- Offset `offBktMeta` extracted from `PermRt`. -/
@[expose] def prOffBktMeta (p : PermRt) : ℕ := p.2.2.2.2.1.2
/-- Offset `offFbStart` extracted from `PermRt`. -/
@[expose] def prOffFbStart (p : PermRt) : ℕ := p.2.2.2.2.2.1
/-- Offset `offBackPtr` extracted from `PermRt`. -/
@[expose] def prOffBackPtr (p : PermRt) : ℕ := p.2.2.2.2.2.2.1
/-- Offset `offPoolOwner` extracted from `PermRt`. -/
@[expose] def prOffPoolOwner (p : PermRt) : ℕ := p.2.2.2.2.2.2.2

/-- Pure constructor for `PermRt` (19 words). -/
@[expose] def mkPermRt (c U V w n_max base : ℕ) : PermRt :=
  (((base, w), (n_max, numBucketsWhp n_max)),
   (((capFrontWhp n_max, capBackWhp n_max),
     (numBucketsWhp n_max * capFrontWhp n_max, poolSizeWhp n_max)),
    (((globalPtrBits n_max, quotBitsWhp U n_max),
      (valBits V, 12 * logLogFactor n_max + 4)),
     ((offQuotWhp c w n_max, offValWhp c U w n_max),
      ((offPermAct c U V w n_max, offBktMeta c U V w n_max),
       (offFbStart c U V w n_max,
        (offBackPtr c U V w n_max, offPoolOwner c U V w n_max)))))))

/-- Runtime envelope for `PermRt` in the large regime. -/
@[expose] def PermRtEnvGen (w : ℕ) (prt : PermRt) : Prop :=
  ∃ c U V w₀ n_max,
    WhpLargeEnv c U V w₀ n_max w (prBase prt) ∧
    prt = mkPermRt c U V w₀ n_max (prBase prt)

/-- Extract `PermRt` from `(cp, base)` in 0 memory operations. -/
@[irreducible] def mkPermRtGenProg (d : WhpCoreParams × ℕ) : Memory.Prog PermRt := do
  let cp := d.1
  let base ← pure d.2
  pure (((base, wpW cp), (wpNMax cp, wpM cp)),
    (((wpCapFront cp, wpCapBack cp), (wpFrontTotal cp, wpPoolSize cp)),
     (((wpGlobalPtrBits cp, wpQuotBits cp), (wpValBits cp, wpPermActBits cp)),
      ((wpOffQuot cp, wpOffVal cp),
       ((wpOffPermAct cp, wpOffBktMeta cp),
        (wpOffFbStart cp, (wpOffBackPtr cp, wpOffPoolOwner cp)))))))

theorem realizes_mkPermRtGen :
    Realizes .exact mkPermRtGenProg
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := PermRt))
      (fun _ _ _ => True)
      (fun _ _ => 0) := by
  unfold mkPermRtGenProg
  realize

theorem mkPermRtGenProg_spec {c U V w n_max base : ℕ} (hth : whpThreshold c ≤ n_max)
    (s : Memory.State) :
    let prog := mkPermRtGenProg (mkWhpCoreParams c U V w n_max, base)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = mkPermRt c U V w n_max base ∧
    memoryCost prog s = 0 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  unfold mkPermRtGenProg mkPermRt
  simp only [pure_bind, wp_large_w hth, wp_large_nMax hth, wp_large_M hth,
    wp_large_capFront hth, wp_large_capBack hth, wp_large_frontTotal hth, wp_large_poolSize hth,
    wp_large_globalPtrBits hth, wp_large_quotBits hth, wp_large_valBits hth,
    wp_large_permActBits hth, wp_large_offQuot hth, wp_large_offVal hth,
    wp_large_offPermAct hth, wp_large_offBktMeta hth, wp_large_offFbStart hth,
    wp_large_offBackPtr hth, wp_large_offPoolOwner hth]
  exact ⟨rfl, rfl, rfl, validProg_pure _⟩

section PermSafety

theorem perm_bounds {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let M := numBucketsWhp n_max
    M < n_max ∧
    M + 1 ≤ n_max ∧
    16 * M ≤ n_max ∧
    M * capBackWhp n_max ≤ n_max ∧
    poolSizeWhp n_max ≤ n_max ∧
    12 * logLogFactor n_max + 4 ≤ w ∧
    quotBitsWhp U n_max ≤ w ∧
    valBits V ≤ w ∧
    globalPtrBits n_max ≤ w := by
  have hth := henv.2.2.2.1
  have hL2 := two_le_slabScale n_max
  have hML12 := numBucketsWhp_mul_scale_pow12_le hth
  have hM_ge := (large_bounds_lt_n_max hth).1
  have h16M := sixteen_mul_numBuckets_le_n_max hth
  have hM_lt : numBucketsWhp n_max < n_max := by omega
  have hcb_le : capBackWhp n_max ≤ (slabScale n_max) ^ 12 := by
    unfold capBackWhp
    calc 2 * (slabScale n_max) ^ 11 ≤ slabScale n_max * (slabScale n_max) ^ 11 :=
          Nat.mul_le_mul_right _ hL2
      _ = (slabScale n_max) ^ 12 := by ring
  have hMcb : numBucketsWhp n_max * capBackWhp n_max ≤ n_max :=
    (Nat.mul_le_mul_left _ hcb_le).trans hML12
  have hps : poolSizeWhp n_max ≤ n_max := Nat.sub_le _ _
  have hlog_w := henv.log_lt_w
  have hlog_ge := log_ge_mul_ell hth
  have hell1 := one_le_logLogFactor n_max
  have hpa_w : 12 * logLogFactor n_max + 4 ≤ w := by omega
  have hqk : quotBitsWhp U n_max ≤ w :=
    (Nat.sub_le _ _).trans (keyBits_le_w henv.2.2.2.2.2.1)
  exact ⟨hM_lt, by omega, h16M, hMcb, hps, hpa_w, hqk,
    valBits_le_w henv.2.2.2.2.2.2.1,
    globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1⟩

theorem pr_act_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (idx : ℕ) (hidx : idx < n_max) :
    ∃ N, w = w ∧ 0 < w ∧ 12 * logLogFactor n_max + 4 ≤ w ∧ idx < N ∧
      Fits w (base + offPermAct c U V w n_max + packedWords N (12 * logLogFactor n_max + 4) w) :=
  henv.packed_safe_of_le (perm_bounds henv).2.2.2.2.2.1 hidx
    (WhpLargeEnv.seg_end_le c U V w n_max).2.2.1

theorem pr_bp_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (idx : ℕ)
    (hidx : idx < numBucketsWhp n_max * capBackWhp n_max) :
    ∃ N, w = w ∧ 0 < w ∧ globalPtrBits n_max ≤ w ∧ idx < N ∧
      Fits w (base + offBackPtr c U V w n_max + packedWords N (globalPtrBits n_max) w) :=
  henv.packed_safe_of_le (perm_bounds henv).2.2.2.2.2.2.2.2 hidx
    (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.1

theorem pr_po_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (idx : ℕ) (hidx : idx < poolSizeWhp n_max) :
    ∃ N, w = w ∧ 0 < w ∧ globalPtrBits n_max ≤ w ∧ idx < N ∧
      Fits w (base + offPoolOwner c U V w n_max + packedWords N (globalPtrBits n_max) w) :=
  henv.packed_safe_of_le (perm_bounds henv).2.2.2.2.2.2.2.2 hidx
    (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.2.2.1

end PermSafety

/-- Step of `csrBucketOfIdx` over a packed `globalPtrBits` array at `offArr` with index multiplier
`stride ∈ {1, 2}` (`d = ((((base, offArr), (gBits, w)), (stride, target)), (k, acc))`). -/
@[irreducible] private def scanBucketStepProg :
    (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((((base_in, offArr_in), (gBits_in, w_in)), (stride_in, target_in)), (k_in, acc_in)) => do
    let base ← pure base_in
    let offArr ← pure offArr_in
    let gBits ← pure gBits_in
    let w ← pure w_in
    let stride ← pure stride_in
    let target ← pure target_in
    let k ← pure k_in
    let acc ← pure acc_in
    let one_v ← pure 1
    let k1 ← pure (k + one_v)
    let idx0 ← pure (stride * k)
    let idx1 ← pure (stride * k1)
    let lo ← readPackedGenProg (((base, offArr), (gBits, w)), idx0)
    let hi ← readPackedGenProg (((base, offArr), (gBits, w)), idx1)
    if target < lo then
      pure (k1, acc)
    else if target < hi then
      pure (k1, k)
    else
      pure (k1, acc)

private theorem memoryCost_scanBucketStep_pos
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    0 < memoryCost (scanBucketStepProg d) s := by
  rcases d with ⟨⟨⟨⟨base, offArr⟩, gBits, w⟩, stride, target⟩, k, acc⟩
  unfold scanBucketStepProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  change 0 < 2 + _
  omega

/-- Precondition for `scanBucketStepProg` (`stride = 1` on `offFbStart` or `stride = 2` on
`offBktMeta`, with `k < M`). -/
private def ScanBucketStepPre (w : ℕ) :
    (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.State → Prop
  | ((((base, offArr), (gBits, w_in)), (stride, _)), (k, _)), _ =>
    ∃ c U V w₀ n_max,
      WhpLargeEnv c U V w₀ n_max w base ∧
      gBits = globalPtrBits n_max ∧
      w_in = w₀ ∧
      k < numBucketsWhp n_max ∧
      ((stride = 1 ∧ offArr = offFbStart c U V w₀ n_max) ∨
       (stride = 2 ∧ offArr = offBktMeta c U V w₀ n_max))

private theorem realizes_scanBucketStep :
    Realizes .exact scanBucketStepProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      ScanBucketStepPre
      (fun _ _ => 0) := by
  unfold scanBucketStepProg
  have hcs : ∀ x s', (Memory.spec 0).clientState s' (readPackedGenProg x) = s' := fun _ _ => rfl
  realize [realizes_readPackedGen]
  all_goals (
    rcases d with ⟨⟨⟨⟨base, offArr⟩, gBits, w_in⟩, stride, target⟩, k, acc⟩
    clear hwords hmem
    dsimp only [ScanBucketStepPre] at h
    obtain ⟨c, U, V, w₀, n_max, henv, rfl, rfl, hk_lt, hmode⟩ := h
    have hw_eq := henv.2.2.1
    subst hw_eq
    obtain ⟨hM_lt, hM1_le, h16M, _, _, _, _, _, _⟩ := perm_bounds henv
    simp only [hcs] at *
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_of_le_n_max (by omega)
    | (rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
       · exact henv.fits_of_le_n_max (by omega)
       · exact henv.fits_of_le_n_max (by omega))
    | (rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
       · apply to_true_exists (w := w); refine henv.fbStart_safe ?_; omega
       · apply to_true_exists (w := w); refine henv.bktMeta_safe ?_; omega)
  )

/-- `iterate` wrapper for `scanBucketStepProg` computing `csrBucketOfIdx` across `0 .. rem - 1`. -/
@[irreducible] def scanBucketLoopProg :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((cfg, acc), rem) => iterate scanBucketStepProg cfg rem acc

/-- Entry precondition for `scanBucketLoopProg`. -/
def ScanBucketLoopSafe (w : ℕ) :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((cfg, acc), rem), s => iterationSafe scanBucketStepProg ScanBucketStepPre w cfg rem acc s

theorem realizes_scanBucketLoop :
    Realizes .exact scanBucketLoopProg
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      ScanBucketLoopSafe
      (fun _ _ => 0) := by
  unfold scanBucketLoopProg ScanBucketLoopSafe
  exact Realizes.iterate₀
    (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
    (WordEncoding.encode (α := ℕ × ℕ))
    realizes_scanBucketStep
    memoryCost_scanBucketStep_pos

theorem scanBucketLoop_invariant {c U V w n_max base offArr stride target : ℕ}
    {s : Memory.State} (henv : WhpLargeEnv c U V w n_max w base)
    (hmode : (stride = 1 ∧ offArr = offFbStart c U V w n_max) ∨
             (stride = 2 ∧ offArr = offBktMeta c U V w n_max)) :
    let arr := fun x => readPacked (base + offArr) (globalPtrBits n_max) w s.mem (stride * x)
    let cfg := (((base, offArr), (globalPtrBits n_max, w)), (stride, target))
    let prog := scanBucketLoopProg ((cfg, (0, 0)), numBucketsWhp n_max)
    ScanBucketLoopSafe w ((cfg, (0, 0)), numBucketsWhp n_max) s ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (numBucketsWhp n_max, csrBucketOfIdx arr target (numBucketsWhp n_max)) ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  intro arr cfg
  have hw := henv.2.1
  have h16M := (perm_bounds henv).2.2.1
  have hseg := WhpLargeEnv.seg_end_le c U V w n_max
  unfold scanBucketLoopProg
  obtain ⟨hsf, hvp, hst, hres⟩ := validProg_iterate_readOnly (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := scanBucketStepProg)
    (safe := ScanBucketStepPre) (d := cfg) (n := numBucketsWhp n_max) (s := s)
    (fun k => (k, csrBucketOfIdx arr target k)) fun k hk => by
      have hstep : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
          (scanBucketStepProg (cfg, (k, csrBucketOfIdx arr target k))) s
          (k + 1, csrBucketOfIdx arr target (k + 1)) 4 := by
        unfold scanBucketStepProg; dsimp only [cfg]; simp only [pure_bind]
        have hr (idx : ℕ) (hidx : idx < if stride = 1 then numBucketsWhp n_max + 1
            else 16 * numBucketsWhp n_max) :
            CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
              (readPackedGenProg (((base, offArr), (globalPtrBits n_max, w)), idx)) s
              (readPacked (base + offArr) (globalPtrBits n_max) w s.mem idx) 2 := by
          rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .readPackedGen hw (by simpa using hidx)
              (seg_add_le (base := base) hseg.2.2.2.2.2.1) rfl
          · exact .readPackedGen hw (by simpa using hidx)
              (seg_add_le (base := base) hseg.2.2.2.2.1) rfl
        have hlt0 : stride * k < if stride = 1 then numBucketsWhp n_max + 1
            else 16 * numBucketsWhp n_max := by
          rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega
        have hlt1 : stride * (k + 1) < if stride = 1 then numBucketsWhp n_max + 1
            else 16 * numBucketsWhp n_max := by
          rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega
        refine ((hr _ hlt0).bind ((hr _ hlt1).bind
          (.ite (.pure s _) (.ite (.pure s _) (.pure s _))))).weaken ?_
        simp only [csrBucketOfIdx, arr, Bool.and_eq_true, decide_eq_true_eq]
        split_ifs <;> first | rfl | (congr 1; omega)
      exact ⟨⟨c, U, V, w, n_max, henv, rfl, rfl, hk, hmode⟩, hstep.validProg,
        hstep.clientState_eq, hstep.clientResult_eq⟩
  exact ⟨hsf, hst, hres, hvp⟩


end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
