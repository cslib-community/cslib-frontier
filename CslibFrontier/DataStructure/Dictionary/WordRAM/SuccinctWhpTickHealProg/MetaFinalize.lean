/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpTickHealProg.HealRt
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctStepSpec
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Internal
import CslibFrontier.Tactic.Realize

/-!
# Final Bucket Metadata, Trie-Child Zeroing, and Header Finalization for `csrToFastGenProg`

This internal module implements Phases F and G of `csrToFastGenProg`:
* **`fillFinalBktMetaLoopProg`** (Phase F): writes final per-bucket scalar fields `0` and `2..9`
  in `offBktMeta` while preserving candidate salts at `16 * b + 1` and B+-tree root/alloc metadata
  at `16 * b + 10..15`.
* **`zeroTrieChildrenLoopProg`** (Phase G1): clears both epoch buffer tries' child arrays
  `offTrieChild0` and `offTrieChild1`.
* **`writeHealHdrsAndTrieMetaProg`** (Phase G2): clears root `nodeActive` flags in `offTrieMeta0`
  and `offTrieMeta1` and writes the fast-mode header words `base .. base + 15`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.fillFinalBktMetaLoopProg`,
  `zeroTrieChildrenLoopProg`, `writeHealHdrsAndTrieMetaProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_fillFinalBktMetaLoop`,
  `fillFinalBktMetaLoop_safe`, `fillFinalBktMetaLoop_spec`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_zeroTrieChildrenLoop`,
  `zeroTrieChildrenLoop_safe`, `zeroTrieChildrenLoop_spec`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_writeHealHdrsAndTrieMeta`,
  `writeHealHdrsAndTrieMetaProg_spec`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-! ## Phase F: `fillFinalBktMetaLoopProg` (write final bucket scalar fields `0, 2..9`) -/

@[irreducible] private def clampBktCntProg : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((lo, hi), n_max) => do
    let zero_v ← pure 0
    if lo ≤ hi then
      let d_cnt ← pure (hi - lo)
      if d_cnt ≤ n_max then pure d_cnt else pure zero_v
    else pure zero_v

private theorem realizes_clampBktCnt :
    Realizes .exact clampBktCntProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w _ _ => 0 < w) (fun _ _ => 0) := by
  unfold clampBktCntProg; realize
  exact Nat.le_of_not_lt hc

private theorem clampBktCntProg_spec {w F lo hi n_max : ℕ} (s : Memory.State)
    (hlo : lo ≤ hi) (hd : hi - lo ≤ n_max) :
    StepSpec w F s (clampBktCntProg ((lo, hi), n_max)) s (hi - lo) := by
  unfold clampBktCntProg; simp only [pure_bind, hlo, hd, ↓reduceIte]; exact StepSpec.pure s _

private theorem clientState_clampBktCnt (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (clampBktCntProg d) = s := by
  rcases d with ⟨⟨lo, hi⟩, n_max⟩; unfold clampBktCntProg; simp only [pure_bind]; split_ifs <;> rfl

/-- Single bucket step of `fillFinalBktMetaLoopProg`. -/
@[irreducible] def fillFinalBktMetaStepProg : HealRt × ℕ → Memory.Prog ℕ
  | (rt, b_in) => do
    let b ← pure b_in; let zero_v ← pure 0; let one_v ← pure 1; let b1 ← pure (b + one_v)
    let lo ← readPackedGenProg (((hlBase rt, hlOffFb rt), (hlGBits rt, hlW rt)), b)
    let hi ← readPackedGenProg (((hlBase rt, hlOffFb rt), (hlGBits rt, hlW rt)), b1)
    let cnt_v ← clampBktCntProg ((lo, hi), hlNMax rt)
    let i0 ← pure (16 * b); let i2 ← pure (16 * b + 2); let i3 ← pure (16 * b + 3)
    let i4 ← pure (16 * b + 4); let i5 ← pure (16 * b + 5); let i6 ← pure (16 * b + 6)
    let i7 ← pure (16 * b + 7); let i8 ← pure (16 * b + 8); let i9 ← pure (16 * b + 9)
    writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), i2), zero_v)
    writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), i4), one_v)
    writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), i5), zero_v)
    writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), i6), zero_v)
    writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), i7), zero_v)
    writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), i8), zero_v)
    writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), i9), zero_v)
    writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), i0), cnt_v)
    writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), i3), cnt_v)
    pure b1

private theorem memoryCost_fillFinalBktMetaStep_pos (d : HealRt × ℕ) (s : Memory.State) :
    0 < memoryCost (fillFinalBktMetaStepProg d) s := by
  rcases d with ⟨rt, b⟩
  unfold fillFinalBktMetaStepProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  change 0 < 2 + _
  omega

private theorem fillFinalBktMetaStep_goals {w b : ℕ} {rt : HealRt} {s : Memory.State}
    (h : HealBktStepPre w (rt, b) s) :
    0 < w ∧ Fits w 1 ∧ Fits w (b + 1) ∧ Fits w (16 * b) ∧ (∀ r < 10, Fits w (16 * b + r)) ∧
    (∃ N, w = hlW rt ∧ 0 < w ∧ hlGBits rt ≤ w ∧ b < N ∧
      Fits w (hlBase rt + hlOffFb rt + packedWords N (hlGBits rt) w)) ∧
    (∃ N, w = hlW rt ∧ 0 < w ∧ hlGBits rt ≤ w ∧ b + 1 < N ∧
      Fits w (hlBase rt + hlOffFb rt + packedWords N (hlGBits rt) w)) ∧
    (∃ N, w = hlW rt ∧ 0 < w ∧ hlGBits rt ≤ w ∧ 16 * b < N ∧
      Fits w (hlBase rt + hlOffBm rt + packedWords N (hlGBits rt) w)) ∧
    (∀ r < 10, ∃ N, w = hlW rt ∧ 0 < w ∧ hlGBits rt ≤ w ∧ 16 * b + r < N ∧
      Fits w (hlBase rt + hlOffBm rt + packedWords N (hlGBits rt) w)) := by
  dsimp only [HealBktStepPre] at h
  obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_rt⟩, hb_lt⟩ := h
  obtain rfl := henv.2.2.1; generalize hlBase rt = base at henv heq_rt; subst heq_rt
  obtain ⟨hM_lt, h16M, _, _, _, _, _, hgk⟩ := hl_bounds henv
  have hseg := WhpLargeEnv.seg_end_le c U V w n_max
  dsimp only [mkHealRt, hlBase, hlW, hlM, hlGBits, hlOffBm, hlOffFb] at hb_lt ⊢
  exact ⟨henv.2.1, henv.fits_const (by decide), henv.fits_of_le_n_max (by omega),
    henv.fits_of_le_n_max (by omega), fun r hr => henv.fits_of_le_n_max (by omega),
    henv.packed_safe_of_le hgk (idx := b) (by omega) hseg.2.2.2.2.2.1,
    henv.packed_safe_of_le hgk (idx := b + 1) (by omega) hseg.2.2.2.2.2.1,
    henv.bktMeta_safe (idx := 16 * b) (by omega),
    fun r hr => henv.bktMeta_safe (idx := 16 * b + r) (by omega)⟩

private theorem realizes_fillFinalBktMetaStep :
    Realizes .exact fillFinalBktMetaStepProg
      (WordEncoding.encode (α := HealRt × ℕ)) (WordEncoding.encode (α := ℕ))
      HealBktStepPre (fun _ _ => 0) := by
  unfold fillFinalBktMetaStepProg
  realize [realizes_readPackedGen, realizes_clampBktCnt, realizes_writePackedGen]
  all_goals (
    rcases d with ⟨rt, b⟩; have hg := fillFinalBktMetaStep_goals h
    first
    | exact hg.1 | exact hg.2.1 | exact hg.2.2.1 | exact hg.2.2.2.1
    | (apply hg.2.2.2.2.1; decide)
    | exact hg.2.2.2.2.2.1 | exact hg.2.2.2.2.2.2.1 | exact hg.2.2.2.2.2.2.2.1
    | (apply hg.2.2.2.2.2.2.2.2; decide))

/-- Loop writing final bucket scalar metadata across `rem` buckets. -/
@[irreducible] def fillFinalBktMetaLoopProg : (HealRt × ℕ) × ℕ → Memory.Prog ℕ
  | ((rt, b₀), rem) => iterate fillFinalBktMetaStepProg rt rem b₀

/-- `Realizes .exact` certificate for `fillFinalBktMetaLoopProg`. -/
theorem realizes_fillFinalBktMetaLoop :
    Realizes .exact fillFinalBktMetaLoopProg
      (WordEncoding.encode (α := (HealRt × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((rt, b₀), rem) s =>
        iterationSafe fillFinalBktMetaStepProg HealBktStepPre w rt rem b₀ s) (fun _ _ => 0) := by
  unfold fillFinalBktMetaLoopProg
  exact Realizes.iterate₀ (WordEncoding.encode (α := HealRt)) (WordEncoding.encode (α := ℕ))
    realizes_fillFinalBktMetaStep memoryCost_fillFinalBktMetaStep_pos

/-- Loop-safety invariant for `fillFinalBktMetaLoopProg`. -/
theorem fillFinalBktMetaLoop_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let rt := mkHealRt c U V w n_max base
    ∀ rem b₀ (s : Memory.State),
      b₀ + rem ≤ numBucketsWhp n_max →
      iterationSafe fillFinalBktMetaStepProg HealBktStepPre w rt rem b₀ s :=
  iterationSafe_of_stateless_step fillFinalBktMetaStepProg HealBktStepPre
    (fun _ hb _ => ⟨⟨c, U, V, w, n_max, henv, rfl⟩, hb⟩)
    (fun _ _ _ => by
      unfold fillFinalBktMetaStepProg
      dsimp only [readPackedGenProg, writePackedGenProg]; simp only [pure_bind]
      rw [clientResult_bind, clientState_readPackedProg,
        clientResult_bind, clientState_readPackedProg,
        clientResult_bind, clientState_clampBktCnt]
      repeat rw [clientResult_bind, clientState_writePackedProg]
      rfl)

private def bktMeta9Mem (base bm gBits w : ℕ) (m : ℕ → ℕ) (b cnt : ℕ) : ℕ → ℕ :=
  let wp := writePacked (base + bm) gBits w
  wp (wp (wp (wp (wp (wp (wp (wp (wp m
    (16 * b + 2) 0) (16 * b + 4) 1) (16 * b + 5) 0) (16 * b + 6) 0)
    (16 * b + 7) 0) (16 * b + 8) 0) (16 * b + 9) 0) (16 * b) cnt) (16 * b + 3) cnt

private abbrev BktMetaInit (base bm gBits w : ℕ) (m : ℕ → ℕ) (b cnt : ℕ) : Prop :=
  let r := readPacked (base + bm) gBits w m
  r (16 * b + 0) = cnt ∧ r (16 * b + 2) = 0 ∧ r (16 * b + 3) = cnt ∧
  r (16 * b + 4) = 1 ∧ r (16 * b + 5) = 0 ∧ r (16 * b + 6) = 0 ∧
  r (16 * b + 7) = 0 ∧ r (16 * b + 8) = 0 ∧ r (16 * b + 9) = 0

private theorem bktMeta9_mem_spec {base bm gBits w M b cnt : ℕ} {m : ℕ → ℕ}
    (hw : 0 < w) (hb_lt : b < M)
    (h0_pow : 0 < 2 ^ gBits) (h1_pow : 1 < 2 ^ gBits) (hcnt_pow : cnt < 2 ^ gBits) :
    let m1 := bktMeta9Mem base bm gBits w m b cnt
    BktMetaInit base bm gBits w m1 b cnt ∧
    (∀ idx, (∀ r < 10, r ≠ 1 → idx ≠ 16 * b + r) →
      readPacked (base + bm) gBits w m1 idx = readPacked (base + bm) gBits w m idx) ∧
    (∀ a, (a < base + bm ∨ base + bm + packedWords (16 * M) gBits w ≤ a) → m1 a = m a) := by
  intro m1
  have hne (r₁ r₂ : ℕ) (hr : r₁ ≠ r₂ := by decide) : 16 * b + r₁ ≠ 16 * b + r₂ :=
    fun h => hr (Nat.add_left_cancel h)
  have hne0 (r : ℕ) (hr : r ≠ 0 := by decide) : 16 * b + r ≠ 16 * b :=
    fun h => hr (Nat.add_left_cancel h)
  have hlt16 (r : ℕ) (hr : r < 10 := by decide) : 16 * b + r < 16 * M := by omega
  have rne := fun {m' i j v} (h : i ≠ j) =>
    readPacked_writePacked_of_ne (base := base + bm) (k := gBits) hw m' h v
  have rself := fun {m' i v} (hv : v < 2 ^ gBits) =>
    readPacked_writePacked_self (base + bm) gBits w m' i hv
  refine ⟨?_, fun idx hidx => ?_, fun a ha => ?_⟩
  · dsimp only [m1, bktMeta9Mem]
    refine ⟨(rne (hne 0 3)).trans (rself hcnt_pow),
      by rw [rne (hne 2 3), rne (hne0 2), rne (hne 2 9), rne (hne 2 8), rne (hne 2 7),
        rne (hne 2 6), rne (hne 2 5), rne (hne 2 4), rself h0_pow],
      rself hcnt_pow,
      by rw [rne (hne 4 3), rne (hne0 4), rne (hne 4 9), rne (hne 4 8), rne (hne 4 7),
        rne (hne 4 6), rne (hne 4 5), rself h1_pow],
      by rw [rne (hne 5 3), rne (hne0 5), rne (hne 5 9), rne (hne 5 8), rne (hne 5 7),
        rne (hne 5 6), rself h0_pow],
      by rw [rne (hne 6 3), rne (hne0 6), rne (hne 6 9), rne (hne 6 8), rne (hne 6 7),
        rself h0_pow],
      by rw [rne (hne 7 3), rne (hne0 7), rne (hne 7 9), rne (hne 7 8), rself h0_pow],
      by rw [rne (hne 8 3), rne (hne0 8), rne (hne 8 9), rself h0_pow],
      by rw [rne (hne 9 3), rne (hne0 9), rself h0_pow]⟩
  · dsimp only [m1, bktMeta9Mem]
    rw [rne (hidx 3 (by decide) (by decide)), rne (by simpa using hidx 0 (by decide) (by decide)),
      rne (hidx 9 (by decide) (by decide)), rne (hidx 8 (by decide) (by decide)),
      rne (hidx 7 (by decide) (by decide)), rne (hidx 6 (by decide) (by decide)),
      rne (hidx 5 (by decide) (by decide)), rne (hidx 4 (by decide) (by decide)),
      rne (hidx 2 (by decide) (by decide))]
  · dsimp only [m1, bktMeta9Mem]
    have ha' : ¬(base + bm ≤ a ∧ a < base + bm + packedWords (16 * M) gBits w) := by omega
    have wo := fun {m' i v} (hi : i < 16 * M) =>
      writePacked_outside (base := base + bm) (N := 16 * M) (k := gBits) hw m' hi v ha'
    rw [wo (hlt16 3), wo (by simpa using hlt16 0), wo (hlt16 9), wo (hlt16 8), wo (hlt16 7),
      wo (hlt16 6), wo (hlt16 5), wo (hlt16 4), wo (hlt16 2)]

/-- Exact memory specification of `fillFinalBktMetaLoopProg`. -/
theorem fillFinalBktMetaLoop_spec {c U V w n_max base : ℕ} {fbStart : ℕ → ℕ}
    {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hfb_adj : ∀ b < numBucketsWhp n_max,
      fbStart b ≤ fbStart (b + 1) ∧ fbStart (b + 1) - fbStart b ≤ n_max)
    (hfb_mem : ∀ x ≤ numBucketsWhp n_max,
      readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s₀.mem x = fbStart x) :
    let rt := mkHealRt c U V w n_max base
    let M := numBucketsWhp n_max
    let gBits := globalPtrBits n_max
    let bm := offBktMeta c U V w n_max
    ∀ rem b₀ (s : Memory.State),
      b₀ + rem ≤ M →
      (∀ b < b₀,
        let cnt := fbStart (b + 1) - fbStart b
        readPacked (base + bm) gBits w s.mem (16 * b + 0) = cnt ∧
        readPacked (base + bm) gBits w s.mem (16 * b + 2) = 0 ∧
        readPacked (base + bm) gBits w s.mem (16 * b + 3) = cnt ∧
        readPacked (base + bm) gBits w s.mem (16 * b + 4) = 1 ∧
        readPacked (base + bm) gBits w s.mem (16 * b + 5) = 0 ∧
        readPacked (base + bm) gBits w s.mem (16 * b + 6) = 0 ∧
        readPacked (base + bm) gBits w s.mem (16 * b + 7) = 0 ∧
        readPacked (base + bm) gBits w s.mem (16 * b + 8) = 0 ∧
        readPacked (base + bm) gBits w s.mem (16 * b + 9) = 0) →
      (∀ idx < 16 * M, (idx % 16 = 1 ∨ 10 ≤ idx % 16) →
        readPacked (base + bm) gBits w s.mem idx = readPacked (base + bm) gBits w s₀.mem idx) →
      (∀ a, (a < base + bm ∨ base + offFbStart c U V w n_max ≤ a) → s.mem a = s₀.mem a) →
      let prog := fillFinalBktMetaLoopProg ((rt, b₀), rem)
      let s' := (Memory.spec 0).clientState s prog
      s'.frontier = s.frontier ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      (∀ b < b₀ + rem,
        let cnt := fbStart (b + 1) - fbStart b
        readPacked (base + bm) gBits w s'.mem (16 * b + 0) = cnt ∧
        readPacked (base + bm) gBits w s'.mem (16 * b + 2) = 0 ∧
        readPacked (base + bm) gBits w s'.mem (16 * b + 3) = cnt ∧
        readPacked (base + bm) gBits w s'.mem (16 * b + 4) = 1 ∧
        readPacked (base + bm) gBits w s'.mem (16 * b + 5) = 0 ∧
        readPacked (base + bm) gBits w s'.mem (16 * b + 6) = 0 ∧
        readPacked (base + bm) gBits w s'.mem (16 * b + 7) = 0 ∧
        readPacked (base + bm) gBits w s'.mem (16 * b + 8) = 0 ∧
        readPacked (base + bm) gBits w s'.mem (16 * b + 9) = 0) ∧
      (∀ idx < 16 * M, (idx % 16 = 1 ∨ 10 ≤ idx % 16) →
        readPacked (base + bm) gBits w s'.mem idx = readPacked (base + bm) gBits w s₀.mem idx) ∧
      (∀ a, (a < base + bm ∨ base + offFbStart c U V w n_max ≤ a) → s'.mem a = s₀.mem a) := by
  intro rt M gBits bm rem b₀ s hle hprev hkeep hout
  have hw := henv.2.1; have hth := henv.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, hgk⟩ := hl_bounds henv
  have hbm_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.1
  have hfb_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.1
  have hbm_end : bm + packedWords (16 * M) gBits w = offFbStart c U V w n_max := rfl
  have h0_pow : 0 < 2 ^ gBits := Nat.two_pow_pos _
  have h1_pow : 1 < 2 ^ gBits := Nat.one_lt_two_pow (globalPtrBits_pos_of_large hth).ne'
  let BktOk (m : ℕ → ℕ) (b' : ℕ) : Prop :=
    BktMetaInit base bm gBits w m b' (fbStart (b' + 1) - fbStart b')
  unfold fillFinalBktMetaLoopProg
  obtain ⟨-, hvp, hb_eq, hprev', hkeep', hout', hfr'⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := fillFinalBktMetaStepProg) (d := rt)
    (n := rem) (safe := fun _ _ _ => True) (a := b₀) (s := s)
    (fun k b t => b = b₀ + k ∧ (∀ b' < b, BktOk t.mem b') ∧
      (∀ idx < 16 * M, (idx % 16 = 1 ∨ 10 ≤ idx % 16) →
        readPacked (base + bm) gBits w t.mem idx = readPacked (base + bm) gBits w s₀.mem idx) ∧
      (∀ a, (a < base + bm ∨ base + offFbStart c U V w n_max ≤ a) → t.mem a = s₀.mem a) ∧
      t.frontier = s.frontier)
    (fun k hk b t ⟨hb, hprev, hkeep, hout, hfr⟩ => by
      have hb_lt : b < M := by omega
      have hfb_s : ∀ x ≤ M,
          readPacked (base + offFbStart c U V w n_max) gBits w t.mem x = fbStart x :=
        fun x hx => (readPacked_congr hw (fun a ⟨ha1, _⟩ => hout a (Or.inr ha1))
          (Nat.lt_succ_of_le hx)).trans (hfb_mem x hx)
      obtain ⟨hlo_hi, hcnt_le⟩ := hfb_adj b hb_lt
      have hcnt_pow : fbStart (b + 1) - fbStart b < 2 ^ gBits :=
        lt_two_pow_globalPtrBits_of_le_n_max hcnt_le
      have hlt16 (r : ℕ) (hr : r < 10 := by decide) : 16 * b + r < 16 * M := by omega
      have hlt0 : 16 * b < 16 * M := by omega
      set m1 := bktMeta9Mem base bm gBits w t.mem b (fbStart (b + 1) - fbStart b)
      have hs1 : StepSpec w (base + largeSpaceWhp c U V w n_max) t
          (fillFinalBktMetaStepProg (rt, b)) { mem := m1, frontier := t.frontier } (b + 1) := by
        unfold fillFinalBktMetaStepProg
        dsimp only [rt, mkHealRt, hlBase, hlW, hlNMax, hlGBits, hlOffBm, hlOffFb]
        simp only [pure_bind]
        refine (StepSpec.readPackedGen_eq hw (Nat.lt_succ_of_lt hb_lt) hfb_b
          (hfb_s b hb_lt.le)).bind ?_
        refine (StepSpec.readPackedGen_eq hw (Nat.add_lt_add_right hb_lt 1) hfb_b
          (hfb_s (b + 1) hb_lt)).bind ?_
        refine (clampBktCntProg_spec t hlo_hi hcnt_le).bind ?_
        refine (StepSpec.writePackedGen (N := 16 * M) hw hgk (hlt16 2) hbm_b).bind ?_
        refine (StepSpec.writePackedGen (N := 16 * M) hw hgk (hlt16 4) hbm_b).bind ?_
        refine (StepSpec.writePackedGen (N := 16 * M) hw hgk (hlt16 5) hbm_b).bind ?_
        refine (StepSpec.writePackedGen (N := 16 * M) hw hgk (hlt16 6) hbm_b).bind ?_
        refine (StepSpec.writePackedGen (N := 16 * M) hw hgk (hlt16 7) hbm_b).bind ?_
        refine (StepSpec.writePackedGen (N := 16 * M) hw hgk (hlt16 8) hbm_b).bind ?_
        refine (StepSpec.writePackedGen (N := 16 * M) hw hgk (hlt16 9) hbm_b).bind ?_
        refine (StepSpec.writePackedGen (N := 16 * M) hw hgk hlt0 hbm_b).bind ?_
        refine (StepSpec.writePackedGen (N := 16 * M) hw hgk (hlt16 3) hbm_b).bind ?_
        dsimp only [m1, bktMeta9Mem, bm, gBits]
        exact StepSpec.pure _ _
      obtain ⟨hself_m1, hne_m1, hout_m1⟩ :=
        bktMeta9_mem_spec (base := base) (bm := bm) (m := t.mem) hw hb_lt h0_pow h1_pow hcnt_pow
      refine ⟨trivial, hs1.valid, ?_⟩
      rw [hs1.state_eq, hs1.result_eq]
      refine ⟨by omega, fun b' hb' => ?_, fun idx hidx hmod => ?_, fun a ha => ?_, hfr⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hlt | rfl
        · have hp := hprev b' hlt
          have hne_b : ∀ r < 10,
              readPacked (base + bm) gBits w m1 (16 * b' + r) =
                readPacked (base + bm) gBits w t.mem (16 * b' + r) :=
            fun r hr => hne_m1 _ (fun r' hr' _ => by omega)
          exact ⟨(hne_b 0 (by decide)).trans hp.1, (hne_b 2 (by decide)).trans hp.2.1,
            (hne_b 3 (by decide)).trans hp.2.2.1, (hne_b 4 (by decide)).trans hp.2.2.2.1,
            (hne_b 5 (by decide)).trans hp.2.2.2.2.1, (hne_b 6 (by decide)).trans hp.2.2.2.2.2.1,
            (hne_b 7 (by decide)).trans hp.2.2.2.2.2.2.1,
            (hne_b 8 (by decide)).trans hp.2.2.2.2.2.2.2.1,
            (hne_b 9 (by decide)).trans hp.2.2.2.2.2.2.2.2⟩
        · exact hself_m1
      · exact (hne_m1 idx (fun r hr hr1 => by omega)).trans (hkeep idx hidx hmod)
      · have hdisj : a < base + bm ∨ base + bm + packedWords (16 * M) gBits w ≤ a := by
          dsimp only [M, gBits, bm] at ha hbm_end ⊢; omega
        exact (hout_m1 a hdisj).trans (hout a ha))
    ⟨rfl, hprev, hkeep, hout, rfl⟩
  exact ⟨hfr', hvp, fun b' hb' => hprev' b' (by omega), hkeep', hout'⟩

/-! ## Phase G: `zeroTrieChildrenLoopProg` and `writeHealHdrsAndTrieMetaProg` -/

/-- Single index step of `zeroTrieChildrenLoopProg`. -/
@[irreducible] def zeroTrieChildrenStepProg : (HealRt × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | ((rt, (tc0_in, tc1_in)), idx_in) => do
    let tc0 ← pure tc0_in; let tc1 ← pure tc1_in; let idx ← pure idx_in
    let zero_v ← pure 0; let one_v ← pure 1
    writePackedGenProg ((((hlBase rt, tc0), (hlGBits rt, hlW rt)), idx), zero_v)
    writePackedGenProg ((((hlBase rt, tc1), (hlGBits rt, hlW rt)), idx), zero_v)
    pure (idx + one_v)

private theorem memoryCost_zeroTrieChildrenStep_pos
    (d : (HealRt × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    0 < memoryCost (zeroTrieChildrenStepProg d) s := by
  rcases d with ⟨⟨rt, tc0, tc1⟩, idx⟩
  unfold zeroTrieChildrenStepProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  change 0 < 4 + (4 + 0)
  omega

/-- Precondition for `zeroTrieChildrenStepProg`. -/
@[expose] def ZeroTrieChildrenPre (w : ℕ) : (HealRt × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((rt, (tc0, tc1)), idx), _s =>
    ∃ c U V w₀ n_max,
      WhpLargeEnv c U V w₀ n_max w (hlBase rt) ∧ rt = mkHealRt c U V w₀ n_max (hlBase rt) ∧
      tc0 = offTrieChild0 c U V w₀ n_max ∧ tc1 = offTrieChild1 c U V w₀ n_max ∧
      idx < trieChildEntriesWhp c n_max

private theorem realizes_zeroTrieChildrenStep :
    Realizes .exact zeroTrieChildrenStepProg
      (WordEncoding.encode (α := (HealRt × (ℕ × ℕ)) × ℕ)) (WordEncoding.encode (α := ℕ))
      ZeroTrieChildrenPre (fun _ _ => 0) := by
  unfold zeroTrieChildrenStepProg; realize [realizes_writePackedGen]
  all_goals (
    rcases d with ⟨⟨rt, tc0, tc1⟩, idx⟩; dsimp only [ZeroTrieChildrenPre] at h
    obtain ⟨c, U, V, w₀, n_max, henv, heq_rt, rfl, rfl, hidx_lt⟩ := h
    obtain rfl := henv.2.2.1; generalize hlBase rt = base at henv heq_rt; subst heq_rt
    obtain ⟨_, _, _, _, _, htc_le, _, hgk⟩ := hl_bounds henv
    have hseg := WhpLargeEnv.seg_end_le c U V w n_max
    dsimp only [mkHealRt, hlBase, hlW, hlGBits] at *
    first
    | exact henv.fits_const (by decide) | exact henv.fits_of_le_n_max (by omega)
    | exact henv.packed_safe_of_le hgk hidx_lt hseg.2.2.2.2.2.2.2.2.2.2.2.2.1
    | exact henv.packed_safe_of_le hgk hidx_lt hseg.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

/-- Loop zeroing `offTrieChild0` and `offTrieChild1`. -/
@[irreducible] def zeroTrieChildrenLoopProg :
    ((HealRt × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog ℕ
  | ((cfg, i₀), rem) => iterate zeroTrieChildrenStepProg cfg rem i₀

/-- `Realizes .exact` certificate for `zeroTrieChildrenLoopProg`. -/
theorem realizes_zeroTrieChildrenLoop :
    Realizes .exact zeroTrieChildrenLoopProg
      (WordEncoding.encode (α := ((HealRt × (ℕ × ℕ)) × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((cfg, i₀), rem) s =>
        iterationSafe zeroTrieChildrenStepProg ZeroTrieChildrenPre w cfg rem i₀ s)
      (fun _ _ => 0) := by
  unfold zeroTrieChildrenLoopProg
  exact Realizes.iterate₀ (WordEncoding.encode (α := HealRt × (ℕ × ℕ)))
    (WordEncoding.encode (α := ℕ)) realizes_zeroTrieChildrenStep memoryCost_zeroTrieChildrenStep_pos

/-- Loop-safety invariant for `zeroTrieChildrenLoopProg`. -/
theorem zeroTrieChildrenLoop_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let rt := mkHealRt c U V w n_max base
    let tc0 := offTrieChild0 c U V w n_max
    let tc1 := offTrieChild1 c U V w n_max
    ∀ rem i₀ (s : Memory.State),
      i₀ + rem ≤ trieChildEntriesWhp c n_max →
      iterationSafe zeroTrieChildrenStepProg ZeroTrieChildrenPre w (rt, (tc0, tc1)) rem i₀ s :=
  iterationSafe_of_stateless_step zeroTrieChildrenStepProg ZeroTrieChildrenPre
    (fun _ hi _ => ⟨c, U, V, w, n_max, henv, rfl, rfl, rfl, hi⟩)
    (fun _ _ _ => by
      unfold zeroTrieChildrenStepProg; dsimp only [writePackedGenProg]; simp only [pure_bind]
      rw [clientResult_bind, clientState_writePackedProg, clientResult_bind]; rfl)

/-- Exact memory specification of `zeroTrieChildrenLoopProg`. -/
theorem zeroTrieChildrenLoop_spec {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let rt := mkHealRt c U V w n_max base
    let tc0 := offTrieChild0 c U V w n_max
    let tc1 := offTrieChild1 c U V w n_max
    let tce := trieChildEntriesWhp c n_max
    let gBits := globalPtrBits n_max
    ∀ rem i₀ (s : Memory.State),
      i₀ + rem ≤ tce →
      (∀ idx < i₀,
        readPacked (base + tc0) gBits w s.mem idx = 0 ∧
        readPacked (base + tc1) gBits w s.mem idx = 0) →
      let prog := zeroTrieChildrenLoopProg (((rt, (tc0, tc1)), i₀), rem)
      let s' := (Memory.spec 0).clientState s prog
      s'.frontier = s.frontier ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      (∀ idx < i₀ + rem,
        readPacked (base + tc0) gBits w s'.mem idx = 0 ∧
        readPacked (base + tc1) gBits w s'.mem idx = 0) ∧
      (∀ a, (a < base + tc0 ∨ base + offTrieMeta0 c U V w n_max ≤ a) → s'.mem a = s.mem a) := by
  intro rt tc0 tc1 tce gBits rem i₀ s hle hprev
  have hw := henv.2.1
  obtain ⟨_, _, _, _, _, _, _, hgk⟩ := hl_bounds henv
  have hseg := WhpLargeEnv.seg_end_le c U V w n_max
  have htc0_b := seg_add_le (base := base) hseg.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htc1_b := seg_add_le (base := base) hseg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htc0_end : tc0 + packedWords tce gBits w = tc1 := rfl
  have htc1_end : tc1 + packedWords tce gBits w = offTrieMeta0 c U V w n_max := rfl
  have h0_pow : 0 < 2 ^ gBits := Nat.two_pow_pos _
  unfold zeroTrieChildrenLoopProg
  obtain ⟨-, hvp, hi_eq, hprev', hout', hfr'⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := zeroTrieChildrenStepProg)
    (d := (rt, (tc0, tc1))) (n := rem) (safe := fun _ _ _ => True) (a := i₀) (s := s)
    (fun k i t => i = i₀ + k ∧
      (∀ idx < i, readPacked (base + tc0) gBits w t.mem idx = 0 ∧
        readPacked (base + tc1) gBits w t.mem idx = 0) ∧
      (∀ a, (a < base + tc0 ∨ base + offTrieMeta0 c U V w n_max ≤ a) → t.mem a = s.mem a) ∧
      t.frontier = s.frontier)
    (fun k hk i t ⟨hi, hprev, hout, hfr⟩ => by
      have hi_lt : i < tce := by omega
      set m1 := writePacked (base + tc0) gBits w t.mem i 0
      set m2 := writePacked (base + tc1) gBits w m1 i 0
      have hs1 : StepSpec w (base + largeSpaceWhp c U V w n_max) t
          (zeroTrieChildrenStepProg ((rt, (tc0, tc1)), i))
          { mem := m2, frontier := t.frontier } (i + 1) := by
        unfold zeroTrieChildrenStepProg
        dsimp only [rt, mkHealRt, hlBase, hlW, hlGBits]
        simp only [pure_bind]
        refine (StepSpec.writePackedGen hw hgk hi_lt htc0_b).bind ?_
        exact (StepSpec.writePackedGen hw hgk hi_lt htc1_b).bind (StepSpec.pure _ _)
      refine ⟨trivial, hs1.valid, ?_⟩
      rw [hs1.state_eq, hs1.result_eq]
      refine ⟨by omega, fun idx hidx => ?_, fun a ha => ?_, hfr⟩
      · dsimp only [m2, m1]
        have hidx_tce : idx < tce := by omega
        rw [readPacked_writePacked_disjoint hw hidx_tce hi_lt (Or.inl (by omega))]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
        · refine ⟨(readPacked_writePacked_of_ne hw _ (by omega) _).trans (hprev idx hlt).1, ?_⟩
          rw [readPacked_writePacked_of_ne hw _ (by omega),
            readPacked_writePacked_disjoint hw hidx_tce hi_lt (Or.inr (by omega))]
          exact (hprev idx hlt).2
        · exact ⟨readPacked_writePacked_self _ _ _ _ _ h0_pow,
            readPacked_writePacked_self _ _ _ _ _ h0_pow⟩
      · rw [← hout a ha]
        dsimp only [m2, m1, tc0, tc1, tce, gBits] at hi_lt htc0_end htc1_end ha ⊢
        rw [writePacked_outside hw _ hi_lt _ (by omega),
          writePacked_outside hw _ hi_lt _ (by omega)])
    ⟨rfl, hprev, fun _ _ => rfl, rfl⟩
  exact ⟨hfr', hvp, fun idx hidx => hprev' idx (by omega), hout'⟩

/-- Compact 2-word subroutine writing the 16 fast-mode header words at `base .. base + 15`. -/
@[irreducible] private def writeHealHdrs16Prog : ℕ × ℕ → Memory.Prog Unit
  | (base, freeTop) => do
    let zero_v ← pure 0; let one_v ← pure 1; let five_v ← pure 5
    let a1 ← pure (base + 1); let a2 ← pure (base + 2); let a3 ← pure (base + 3)
    let a4 ← pure (base + 4); let a5 ← pure (base + 5); let a6 ← pure (base + 6)
    let a7 ← pure (base + 7); let a8 ← pure (base + 8); let a9 ← pure (base + 9)
    let a10 ← pure (base + 10); let a11 ← pure (base + 11); let a12 ← pure (base + 12)
    let a13 ← pure (base + 13); let a14 ← pure (base + 14); let a15 ← pure (base + 15)
    Memory.write base one_v; Memory.write a1 freeTop; Memory.write a2 zero_v; Memory.write a3 zero_v
    Memory.write a4 five_v; Memory.write a5 zero_v; Memory.write a6 zero_v; Memory.write a7 zero_v
    Memory.write a8 zero_v; Memory.write a9 zero_v; Memory.write a10 zero_v; Memory.write a11 zero_v
    Memory.write a12 one_v; Memory.write a13 zero_v; Memory.write a14 one_v; Memory.write a15 zero_v

private theorem realizes_writeHealHdrs16 :
    Realizes .exact writeHealHdrs16Prog
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (base, _) _ => 3 ≤ w ∧ Fits w (base + 15)) (fun _ _ => 0) := by
  unfold writeHealHdrs16Prog; realize
  all_goals (
    rcases d with ⟨base, freeTop⟩
    have hpow8 : 8 ≤ 2 ^ w :=
      (by decide : 8 = 2 ^ 3).le.trans (Nat.pow_le_pow_right (by decide) h.1)
    first
    | exact Nat.lt_of_lt_of_le (by decide) hpow8
    | exact Nat.lt_of_le_of_lt (by omega) h.2)

private def healHdrVal (freeTop : ℕ) : ℕ → ℕ
  | 0 => 1 | 1 => freeTop | 4 => 5 | 12 => 1 | 14 => 1 | _ => 0

private theorem stepWriteHdr {w F base : ℕ} (k : ℕ) {v : ℕ} {m g : ℕ → ℕ} {s : Memory.State}
    {fr : ℕ} (hfr : s.frontier = fr)
    (h : ∀ a, s.mem a = if base ≤ a ∧ a < base + k then g (a - base) else m a)
    (ha : base + k < F) (hv : Fits w v) (hg : g k = v)
    {p : Memory.Prog Unit}
    (hk : ∀ s1 : Memory.State, s1.frontier = fr →
      (∀ a, s1.mem a = if base ≤ a ∧ a < base + (k + 1) then g (a - base) else m a) →
      let s' := (Memory.spec 0).clientState s1 p
      s'.frontier = fr ∧ ValidProg w F s1 p ∧
      ∀ a, s'.mem a = if base ≤ a ∧ a < base + 16 then g (a - base) else m a) :
    let s' := (Memory.spec 0).clientState s (Memory.write (base + k) v >>= fun _ => p)
    s'.frontier = fr ∧ ValidProg w F s (Memory.write (base + k) v >>= fun _ => p) ∧
    ∀ a, s'.mem a = if base ≤ a ∧ a < base + 16 then g (a - base) else m a := by
  have hw := StepSpec.write (w := w) (F := F) (s := s) ha hv
  have h1 : ∀ a, Function.update s.mem (base + k) v a =
      if base ≤ a ∧ a < base + (k + 1) then g (a - base) else m a := fun a => by
    by_cases heq : a = base + k
    · subst heq; rw [Function.update_self, ite_eq_left (by omega), Nat.add_sub_cancel_left, hg]
    · rw [Function.update_of_ne heq, h a]
      by_cases hlt : base ≤ a ∧ a < base + k
      · rw [ite_eq_left hlt, ite_eq_left (by omega)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  obtain ⟨hfr', hvp', hm'⟩ := hk ⟨Function.update s.mem (base + k) v, s.frontier⟩ hfr h1
  dsimp only; rw [clientState_bind, hw.state_eq]
  exact ⟨hfr', validProg_bind hw.valid (hw.state_eq ▸ hvp'), hm'⟩

private theorem writeHealHdrs16Prog_spec {w F : ℕ} (base freeTop : ℕ)
    (hw3 : 3 ≤ w) (hF : base + 16 ≤ F) (hft : Fits w freeTop) (s : Memory.State) :
    let prog := writeHealHdrs16Prog (base, freeTop)
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧ ValidProg w F s prog ∧
    ∀ a, s'.mem a =
      if base ≤ a ∧ a < base + 16 then healHdrVal freeTop (a - base) else s.mem a := by
  have hpow8 : 8 ≤ 2 ^ w := (by decide : 8 = 2 ^ 3).le.trans (Nat.pow_le_pow_right (by decide) hw3)
  have hf (c : ℕ) (hc : c < 8 := by decide) : Fits w c := Nat.lt_of_lt_of_le hc hpow8
  have ha (k : ℕ) (hk : k < 16 := by decide) : base + k < F := by omega
  have hm0 : ∀ a, s.mem a =
      if base ≤ a ∧ a < base + 0 then healHdrVal freeTop (a - base) else s.mem a :=
    fun a => (ite_eq_right (by omega)).symm
  dsimp only
  unfold writeHealHdrs16Prog
  simp only [pure_bind]
  refine stepWriteHdr 0 rfl hm0 (ha 0) (hf 1) rfl fun _ hfr hm =>
    stepWriteHdr 1 hfr hm (ha 1) hft rfl fun _ hfr hm =>
    stepWriteHdr 2 hfr hm (ha 2) (hf 0) rfl fun _ hfr hm =>
    stepWriteHdr 3 hfr hm (ha 3) (hf 0) rfl fun _ hfr hm =>
    stepWriteHdr 4 hfr hm (ha 4) (hf 5) rfl fun _ hfr hm =>
    stepWriteHdr 5 hfr hm (ha 5) (hf 0) rfl fun _ hfr hm =>
    stepWriteHdr 6 hfr hm (ha 6) (hf 0) rfl fun _ hfr hm =>
    stepWriteHdr 7 hfr hm (ha 7) (hf 0) rfl fun _ hfr hm =>
    stepWriteHdr 8 hfr hm (ha 8) (hf 0) rfl fun _ hfr hm =>
    stepWriteHdr 9 hfr hm (ha 9) (hf 0) rfl fun _ hfr hm =>
    stepWriteHdr 10 hfr hm (ha 10) (hf 0) rfl fun _ hfr hm =>
    stepWriteHdr 11 hfr hm (ha 11) (hf 0) rfl fun _ hfr hm =>
    stepWriteHdr 12 hfr hm (ha 12) (hf 1) rfl fun _ hfr hm =>
    stepWriteHdr 13 hfr hm (ha 13) (hf 0) rfl fun _ hfr hm =>
    stepWriteHdr 14 hfr hm (ha 14) (hf 1) rfl fun s15 hfr hm => ?_
  have hp : Memory.write (base + 15) 0 = (Memory.write (base + 15) 0 >>= fun _ => pure ()) := by
    rw [show (fun _ : Unit => (pure () : Memory.Prog Unit)) = pure from funext fun () => rfl,
      bind_pure]
  rw [hp]
  exact stepWriteHdr 15 hfr hm (ha 15) (hf 0) rfl fun _ hfr hm =>
    ⟨hfr, (StepSpec.pure _ _).valid, hm⟩

/-- Clear root `nodeActive` flags in `offTrieMeta0`/`offTrieMeta1` and write the 16 fast-mode
header words at `base .. base + 15`. -/
@[irreducible] def writeHealHdrsAndTrieMetaProg :
    (HealRt × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((rt, (tm0_in, tm1_in)), freeTop_in) => do
    let base ← pure (hlBase rt)
    let tm0 ← pure tm0_in; let tm1 ← pure tm1_in; let freeTop ← pure freeTop_in
    let zero_v ← pure 0; let two_v ← pure 2
    writePackedGenProg ((((base, tm0), (hlGBits rt, hlW rt)), two_v), zero_v)
    writePackedGenProg ((((base, tm1), (hlGBits rt, hlW rt)), two_v), zero_v)
    writeHealHdrs16Prog (base, freeTop)

/-- Precondition for `writeHealHdrsAndTrieMetaProg`. -/
@[expose] def WriteHealHdrsPre (w : ℕ) :
    (HealRt × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((rt, (tm0, tm1)), _freeTop), _s =>
    ∃ c U V w₀ n_max,
      WhpLargeEnv c U V w₀ n_max w (hlBase rt) ∧ rt = mkHealRt c U V w₀ n_max (hlBase rt) ∧
      tm0 = offTrieMeta0 c U V w₀ n_max ∧ tm1 = offTrieMeta1 c U V w₀ n_max

/-- `Realizes .exact` certificate for `writeHealHdrsAndTrieMetaProg`. -/
theorem realizes_writeHealHdrsAndTrieMeta :
    Realizes .exact writeHealHdrsAndTrieMetaProg
      (WordEncoding.encode (α := (HealRt × (ℕ × ℕ)) × ℕ)) (WordEncoding.encode (α := Unit))
      WriteHealHdrsPre (fun _ _ => 0) := by
  unfold writeHealHdrsAndTrieMetaProg; realize [realizes_writePackedGen, realizes_writeHealHdrs16]
  all_goals (
    rcases d with ⟨⟨rt, tm0, tm1⟩, freeTop⟩; dsimp only [WriteHealHdrsPre] at h
    obtain ⟨c, U, V, w₀, n_max, henv, heq_rt, rfl, rfl⟩ := h
    obtain rfl := henv.2.2.1; generalize hlBase rt = base at henv heq_rt; subst heq_rt
    obtain ⟨_, _, _, _, _, _, hw3, hgk⟩ := hl_bounds henv
    have h2_lt : 2 < 6 * maxTrieNodesWhp c n_max := by unfold maxTrieNodesWhp; omega
    have hseg := WhpLargeEnv.seg_end_le c U V w n_max
    dsimp only [mkHealRt, hlBase, hlW, hlGBits] at *
    first
    | exact hw3 | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr (off := 15) (by decide)
    | exact henv.packed_safe_of_le hgk h2_lt hseg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | exact henv.packed_safe_of_le hgk h2_lt hseg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

/-- Exact memory specification of `writeHealHdrsAndTrieMetaProg`. -/
theorem writeHealHdrsAndTrieMetaProg_spec {c U V w n_max base freeTop : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hft_fit : Fits w freeTop) (s : Memory.State) :
    let rt := mkHealRt c U V w n_max base
    let tm0 := offTrieMeta0 c U V w n_max
    let tm1 := offTrieMeta1 c U V w n_max
    let gBits := globalPtrBits n_max
    let prog := writeHealHdrsAndTrieMetaProg ((rt, (tm0, tm1)), freeTop)
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    s'.mem (base + hdrMode) = 1 ∧
    s'.mem (base + hdrPoolFreeTop) = freeTop ∧
    s'.mem (base + hdrCurEp) = 0 ∧
    s'.mem (base + hdrEpochClock) = 0 ∧
    s'.mem (base + hdrRebStage) = 5 ∧
    s'.mem (base + hdrStageCursor) = 0 ∧
    s'.mem (base + hdrDirtyCount) = 0 ∧
    s'.mem (base + hdrDirtyIdx) = 0 ∧
    s'.mem (base + hdrRebCandSalt) = 0 ∧
    s'.mem (base + hdrRebScanCursor) = 0 ∧
    s'.mem (base + hdrRebInsCount) = 0 ∧
    s'.mem (base + hdrRebCollision) = 0 ∧
    s'.mem (base + hdrBuf0NodeAlloc) = 1 ∧
    s'.mem (base + hdrBuf0ItemAlloc) = 0 ∧
    s'.mem (base + hdrBuf1NodeAlloc) = 1 ∧
    s'.mem (base + hdrBuf1ItemAlloc) = 0 ∧
    readPacked (base + tm0) gBits w s'.mem 2 = 0 ∧
    readPacked (base + tm1) gBits w s'.mem 2 = 0 ∧
    (∀ a, (a < base ∨ (base + 16 ≤ a ∧ a < base + tm0) ∨
        base + offTrieItems0 c U V w n_max ≤ a) → s'.mem a = s.mem a) := by
  intro rt tm0 tm1 gBits
  have hw := henv.2.1
  obtain ⟨_, _, _, _, _, _, hw3, hgk⟩ := hl_bounds henv
  have h2_lt : 2 < 6 * maxTrieNodesWhp c n_max := by unfold maxTrieNodesWhp; omega
  have hseg := WhpLargeEnv.seg_end_le c U V w n_max
  have htm0_b := seg_add_le (base := base) hseg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htm1_b := seg_add_le (base := base) hseg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htm0_end : tm0 + packedWords (6 * maxTrieNodesWhp c n_max) gBits w = tm1 := rfl
  have htm1_end : tm1 + packedWords (6 * maxTrieNodesWhp c n_max) gBits w =
      offTrieItems0 c U V w n_max := rfl
  have h32_tm0 : 32 ≤ tm0 := by
    have : offHashBkt = 32 := rfl
    unfold tm0 offTrieMeta0 offTrieChild1 offTrieChild0 offBtVals offBtKeys offBtMeta offPoolOwner
      offPoolFreeStack offBackAux offBackPtr offFbStart offBktMeta offLocState offPermAct
      offValWhp offQuotWhp offHashFp
    omega
  have h32_sp : 32 ≤ largeSpaceWhp c U V w n_max := headerWords_le_largeSpaceWhp c U V w n_max
  set m_tm0 := writePacked (base + tm0) gBits w s.mem 2 0
  set m_tm1 := writePacked (base + tm1) gBits w m_tm0 2 0
  set s16 := (Memory.spec 0).clientState { mem := m_tm1, frontier := s.frontier }
    (writeHealHdrs16Prog (base, freeTop))
  obtain ⟨hfr16, hvp16, hmem16⟩ :=
    writeHealHdrs16Prog_spec (F := base + largeSpaceWhp c U V w n_max) base freeTop hw3 (by omega)
      hft_fit { mem := m_tm1, frontier := s.frontier }
  have hstep : StepSpec w (base + largeSpaceWhp c U V w n_max) s
      (writeHealHdrsAndTrieMetaProg ((rt, (tm0, tm1)), freeTop)) s16 () := by
    unfold writeHealHdrsAndTrieMetaProg
    dsimp only [rt, mkHealRt, hlBase, hlW, hlGBits]
    simp only [pure_bind]
    exact (StepSpec.writePackedGen hw hgk h2_lt htm0_b).bind
      ((StepSpec.writePackedGen hw hgk h2_lt htm1_b).bind ⟨rfl, rfl, hvp16⟩)
  have hm_at (k : ℕ) (hk : k < 16 := by decide) : s16.mem (base + k) = healHdrVal freeTop k := by
    rw [hmem16, ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have hm_ge16 (a : ℕ) (ha : a < base ∨ base + 16 ≤ a) : s16.mem a = m_tm1 a := by
    rw [hmem16, ite_eq_right (by omega)]
  have h0_pow : 0 < 2 ^ gBits := Nat.two_pow_pos _
  refine ⟨hstep.state_eq ▸ hfr16, hstep.valid, ?_⟩
  rw [hstep.state_eq]
  refine ⟨hm_at _, hm_at _, hm_at _, hm_at _, hm_at _, hm_at _, hm_at _, hm_at _, hm_at _, hm_at _,
    hm_at _, hm_at _, hm_at _, hm_at _, hm_at _, hm_at _, ?_, ?_, fun a ha => ?_⟩
  · rw [readPacked_congr hw (fun a ⟨ha1, _⟩ => hm_ge16 a (Or.inr (by omega))) h2_lt]
    dsimp only [m_tm1, m_tm0]
    rw [readPacked_writePacked_disjoint hw h2_lt h2_lt (Or.inl (by omega))]
    exact readPacked_writePacked_self _ _ _ _ _ h0_pow
  · rw [readPacked_congr hw (fun a ⟨ha1, _⟩ => hm_ge16 a (Or.inr (by omega))) h2_lt]
    exact readPacked_writePacked_self _ _ _ _ _ h0_pow
  · rw [hm_ge16 a (by
      rcases ha with h1 | ⟨h1, _⟩ | h1
      · exact Or.inl h1
      · exact Or.inr h1
      · exact Or.inr (by omega))]
    dsimp only [m_tm1, m_tm0]
    rw [writePacked_outside hw _ h2_lt _ (by omega), writePacked_outside hw _ h2_lt _ (by omega)]

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
