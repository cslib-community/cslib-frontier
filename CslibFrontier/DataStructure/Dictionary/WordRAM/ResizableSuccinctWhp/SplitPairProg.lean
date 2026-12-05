/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PairStreamProg
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame

/-!
# Batched Split-Pair Sliding (`SplitPairProg`)

This module is an **intermediate building block toward `#3167` and `#5356`**, implementing
parameter-free (`¬ReadsWidth`) `RealizesBounded .exact` batched split-pair sliding on 2-slice
`(q_bits, v_bits)` streams (`V ≤ 2 ^ w`, including `V = 2 ^ w`); full deamortized migration phases
and top-level dynamic dictionary operations remain open under `#3167` and `#5356`.

All definitions and theorems in this module are **original** Word-RAM `Memory.Prog` adaptations,
motivated by [Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul, SOSA
2024][BenderFarachColtonKuszmaulKuszmaul2024].

Each batched routine (`slideUpBatchProg`, `slideDownBatchProg`) is certified with
`RealizesBounded .exact` (`¬ReadsWidth`) via `RealizesBounded.iterate₀` and specified via
`Memory.FramedTriple` and `Memory.FramedTriple.iterate`, yielding admissibility (`ValidHistory`),
exact frame preservation (`Memory.Modifies`), frontier invariance, `Memory.WellFormed` propagation,
and a worst-case memory cost bound of at most `12 * fuel` memory operations.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.SplitPairCfg.Valid`: validity
  structure bundling bit-width, separation, and frontier bounds for `SplitPairCfg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.slideUpStepProg`,
  `SlideUpStepPre`, `slideUpBatchProg`: Phase 1 single-step and batched upward pair slide.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.slideDownStepProg`,
  `SlideDownStepPre`, `slideDownBatchProg`: Phase 3 single-step and batched downward pair slide.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_slideUpBatch`,
  `slideUpBatchProg_spec`: frontier-bounded realization and `Memory.FramedTriple` specification for
  `slideUpBatchProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_slideDownBatch`,
  `slideDownBatchProg_spec`: frontier-bounded realization and `Memory.FramedTriple` specification
  for `slideDownBatchProg`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made
  Simple*][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

/-! ## Section 1: Split-Pair Configuration Validity -/

/-- Frontier, separation, and bit-width validity predicate for `SplitPairCfg` over `n_tot` pair
slots. -/
structure SplitPairCfg.Valid (cfg : SplitPairCfg) (w_mach n_tot frontier : ℕ) : Prop where
  /-- Ambient machine word width is strictly positive. -/
  hw : 0 < w_mach
  /-- Ambient machine word width agrees with `cfg.w`. -/
  hwEq : w_mach = cfg.w
  /-- Low-slice quotient bit-width fits in a machine word. -/
  hqLo : cfg.qBitsLo ≤ w_mach
  /-- Low-slice value bit-width fits in a machine word. -/
  hvLo : cfg.vBitsLo ≤ w_mach
  /-- High-slice quotient bit-width fits in a machine word. -/
  hqHi : cfg.qBitsHi ≤ w_mach
  /-- High-slice value bit-width fits in a machine word. -/
  hvHi : cfg.vBitsHi ≤ w_mach
  /-- Combined high-slice pair width is at least the low-slice pair width. -/
  hsum : cfg.qBitsLo + cfg.vBitsLo ≤ cfg.qBitsHi + cfg.vBitsHi
  /-- High-slice base starts at least two words above the low-slice base. -/
  hbase : cfg.baseLo + 2 ≤ cfg.baseHi
  /-- High-slice pair stream fits below `frontier`. -/
  hfr : cfg.baseHi + packedWords n_tot (cfg.qBitsHi + cfg.vBitsHi) cfg.w ≤ frontier

private theorem valid_lo_stream_frontier {cfg : SplitPairCfg} {w n_tot frontier : ℕ}
    (hv : cfg.Valid w n_tot frontier) :
    cfg.baseLo + packedWords n_tot (cfg.qBitsLo + cfg.vBitsLo) cfg.w ≤ frontier := by
  have hpw : packedWords n_tot (cfg.qBitsLo + cfg.vBitsLo) cfg.w ≤
      packedWords n_tot (cfg.qBitsHi + cfg.vBitsHi) cfg.w := by
    unfold packedWords
    have hm := Nat.mul_le_mul_left n_tot hv.hsum
    have hd := Nat.div_le_div_right (c := cfg.w)
      (show n_tot * (cfg.qBitsLo + cfg.vBitsLo) + cfg.w - 1 ≤
        n_tot * (cfg.qBitsHi + cfg.vBitsHi) + cfg.w - 1 by omega)
    omega
  have := hv.hbase
  have := hv.hfr
  omega

private theorem valid_lo_frontier {cfg : SplitPairCfg} {w n_tot frontier d : ℕ}
    (hv : cfg.Valid w n_tot frontier) (hd : d < n_tot) :
    cfg.baseLo + wOffV cfg.qBitsLo cfg.vBitsLo w d + 1 < frontier := by
  have h1 := valid_lo_stream_frontier hv
  have h2 := wOffV_add_one_lt_packedWords
    (q_bits := cfg.qBitsLo) (v_bits := cfg.vBitsLo) (hv.hwEq ▸ hv.hw) hd
  rw [hv.hwEq]
  omega

private theorem valid_hi_frontier {cfg : SplitPairCfg} {w n_tot frontier d : ℕ}
    (hv : cfg.Valid w n_tot frontier) (hd : d < n_tot) :
    cfg.baseHi + wOffV cfg.qBitsHi cfg.vBitsHi w d + 1 < frontier := by
  have h2 := wOffV_add_one_lt_packedWords
    (q_bits := cfg.qBitsHi) (v_bits := cfg.vBitsHi) (hv.hwEq ▸ hv.hw) hd
  have := hv.hfr
  rw [hv.hwEq]
  omega

/-! ## Section 2: Batched Phase-1 Upward Pair Slide (`slideUpBatchProg`) -/

/-- Single-step upward pair slide (`s_cur ↦ s_cur - 1`, `1 ≤ memoryCost` unconditionally). -/
def slideUpStepProg : SplitPairCfg × ℕ → Memory.Prog ℕ
  | (cfg, s_cur) =>
    if s_cur = 0 then do
      let _ ← Memory.read cfg.baseLo
      pure 0
    else do
      let idx ← pure (s_cur - 1)
      let qv ← readPairGenProg (⟨cfg.baseLo, cfg.qBitsLo, cfg.vBitsLo, cfg.w⟩, idx)
      writePairGenProg ((⟨cfg.baseHi, cfg.qBitsHi, cfg.vBitsHi, cfg.w⟩, idx), qv)
      pure idx

private theorem memoryCost_slideUpStepProg_pos (x : SplitPairCfg × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (slideUpStepProg x) s := by
  rcases x with ⟨cfg, s_cur⟩
  unfold slideUpStepProg
  dsimp only
  split_ifs <;>
    simp only [pure_bind, Realization.memoryCost_bind', memoryCost_read,
      memoryCost_readPairGenProg, memoryCost_writePairGenProg, memoryCost_pure] <;>
    omega

/-- Precondition for `slideUpStepProg`. -/
@[expose] def SlideUpStepPre (w : ℕ) : SplitPairCfg × ℕ → Memory.State → Prop
  | (cfg, s_cur), s => ∃ n_tot, s_cur ≤ n_tot ∧ cfg.Valid w n_tot s.frontier

private theorem realizesBounded_slideUpStep :
    RealizesBounded .exact slideUpStepProg
      (WordEncoding.encode (α := SplitPairCfg × ℕ))
      (WordEncoding.encode (α := ℕ))
      SlideUpStepPre (fun _ _ => 0) := by
  have hrp := realizesBounded_readPairGen
  have hwp := realizesBounded_writePairGen
  realize
  all_goals (
    rcases d with ⟨cfg, s_cur⟩
    obtain ⟨n_tot, hle, hv⟩ := h
    have hw := hv.hw
    have hwv := hv.hwEq
    have hqL := hv.hqLo
    have hvL := hv.hvLo
    have hqH := hv.hqHi
    have hvH := hv.hvHi
    have hA := hv.hbase
    have hfr := hv.hfr
    subst hwv
    dsimp only [Fits] at *)
  all_goals try exact (by
    unfold packedWords at hfr
    omega)
  all_goals try exact ⟨hw, rfl, hqL, hvL, valid_lo_frontier hv (by omega)⟩
  · rw [clientState_readPairGenProg]
    exact ⟨hw, rfl, hqH, hvH, valid_hi_frontier hv (by omega)⟩

/-- Batched Phase-1 upward pair slide parameterized explicitly by `fuel : ℕ` (`¬ReadsWidth`). -/
def slideUpBatchProg : (SplitPairCfg × ℕ) × ℕ → Memory.Prog ℕ
  | ((cfg, s_split), fuel) => iterate slideUpStepProg cfg fuel s_split

/-- Parameter-free frontier-bounded Word-RAM realization (`¬ReadsWidth`) for
`slideUpBatchProg`. -/
theorem realizesBounded_slideUpBatch :
    RealizesBounded .exact slideUpBatchProg
      (WordEncoding.encode (α := (SplitPairCfg × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((cfg, s_split), fuel) s =>
        iterationSafe slideUpStepProg SlideUpStepPre w cfg fuel s_split s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀
    (WordEncoding.encode (α := SplitPairCfg))
    (WordEncoding.encode (α := ℕ))
    realizesBounded_slideUpStep
    memoryCost_slideUpStepProg_pos

/-- `Memory.FramedTriple` specification and `iterationSafe` certificate for `slideUpBatchProg`:
moves `min s_split fuel` items upward in at most `12 * fuel` memory operations, modifying at most
`[cfg.baseHi, cfg.baseHi + packedWords n_tot (cfg.qBitsHi + cfg.vBitsHi) cfg.w)`, preserving
`s.frontier`, `Memory.WellFormed`, and `splitPairRead` at every index. -/
theorem slideUpBatchProg_spec {cfg : SplitPairCfg} {n_tot s_split : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed cfg.w s)
    (hv : cfg.Valid cfg.w n_tot s.frontier) (hq_le : cfg.qBitsLo ≤ cfg.qBitsHi)
    (hv_le : cfg.vBitsLo ≤ cfg.vBitsHi) (hs : s_split ≤ n_tot) (fuel : ℕ) :
    iterationSafe slideUpStepProg SlideUpStepPre cfg.w cfg fuel s_split s ∧
    Memory.FramedTriple cfg.w s (slideUpBatchProg ((cfg, s_split), fuel)) (12 * fuel)
      (Set.Ico cfg.baseHi (cfg.baseHi + packedWords n_tot (cfg.qBitsHi + cfg.vBitsHi) cfg.w))
      fun res t =>
        res = s_split - fuel ∧
        t.frontier = s.frontier ∧
        Memory.WellFormed cfg.w t ∧
        ∀ idx, splitPairRead cfg (s_split - fuel) t.mem idx =
          splitPairRead cfg s_split s.mem idx := by
  unfold slideUpBatchProg
  refine Memory.FramedTriple.iterate
    (fun k cur t => cur = s_split - k ∧ t.frontier = s.frontier ∧ Memory.WellFormed cfg.w t ∧
      ∀ idx, splitPairRead cfg (s_split - k) t.mem idx = splitPairRead cfg s_split s.mem idx)
    ⟨(Nat.sub_zero s_split).symm, rfl, hwf, fun _ => by rw [Nat.sub_zero]⟩
    (fun k hk cur t ⟨hcur, hfr_t, hwf_t, hread_t⟩ _ => by
      subst cur
      have hvt : cfg.Valid cfg.w n_tot t.frontier := hfr_t ▸ hv
      refine ⟨⟨n_tot, by omega, hvt⟩, ?_⟩
      unfold slideUpStepProg
      by_cases hs0 : s_split - k = 0
      · have hb_lt : cfg.baseLo < t.frontier := by
          have h1 := valid_lo_stream_frontier hvt
          have h2 : 2 ≤ packedWords n_tot (cfg.qBitsLo + cfg.vBitsLo) cfg.w := Nat.le_add_left 2 _
          omega
        framed_triple [hs0]
        refine ⟨by omega, hfr_t, hwf_t, fun idx => ?_⟩
        rw [show s_split - (k + 1) = s_split - k by omega]
        exact hread_t idx
      · have hs_pos : 0 < s_split - k := Nat.pos_of_ne_zero hs0
        have hr := readPairGenProg_framedTriple (cfg := ⟨cfg.baseLo, cfg.qBitsLo, cfg.vBitsLo,
          cfg.w⟩) (d := s_split - k - 1) (s := t) (valid_lo_frontier hvt (by omega))
        have hw := writePairGenProg_framedTriple (cfg := ⟨cfg.baseHi, cfg.qBitsHi, cfg.vBitsHi,
          cfg.w⟩) (n := n_tot) (d := s_split - k - 1)
          (q := pairQuotAt cfg.baseLo cfg.qBitsLo cfg.vBitsLo cfg.w t.mem (s_split - k - 1))
          (v := pairValAt cfg.baseLo cfg.qBitsLo cfg.vBitsLo cfg.w t.mem (s_split - k - 1))
          hwf_t hvt.hw hvt.hqHi hvt.hvHi (by omega) hvt.hfr
        have hwf' : Memory.WellFormed cfg.w ⟨slideUpPair cfg (s_split - k) t.mem, t.frontier⟩ :=
          wellFormed_writePair (cfg := ⟨cfg.baseHi, cfg.qBitsHi, cfg.vBitsHi, cfg.w⟩)
            hwf_t hvt.hqHi hvt.hvHi
        framed_triple [pure_bind, hs0]
        refine ⟨by omega, hfr_t, hwf', fun idx => ?_⟩
        rw [show s_split - (k + 1) = s_split - k - 1 by omega]
        exact (splitPair_slideUpPair hvt.hw hq_le hv_le hvt.hbase hs_pos t.mem idx).trans
          (hread_t idx))
    fun _ _ h _ => h

/-! ## Section 3: Batched Phase-3 Downward Pair Slide (`slideDownBatchProg`) -/

/-- Single-step downward pair slide (`s_cur ↦ min n_tot (s_cur + 1)` when `s_cur ≤ n_tot`,
no-op read otherwise; `1 ≤ memoryCost` unconditionally). -/
def slideDownStepProg : (SplitPairCfg × ℕ) × ℕ → Memory.Prog ℕ
  | ((cfg, n_tot), s_cur) =>
    if s_cur < n_tot then do
      let qv ← readPairGenProg (⟨cfg.baseHi, cfg.qBitsHi, cfg.vBitsHi, cfg.w⟩, s_cur)
      writePairGenProg ((⟨cfg.baseLo, cfg.qBitsLo, cfg.vBitsLo, cfg.w⟩, s_cur), qv)
      pure (s_cur + 1)
    else do
      let _ ← Memory.read cfg.baseLo
      pure s_cur

private theorem memoryCost_slideDownStepProg_pos (x : (SplitPairCfg × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (slideDownStepProg x) s := by
  rcases x with ⟨⟨cfg, n_tot⟩, s_cur⟩
  unfold slideDownStepProg
  dsimp only
  split_ifs <;>
    simp only [Realization.memoryCost_bind', memoryCost_read,
      memoryCost_readPairGenProg, memoryCost_writePairGenProg, memoryCost_pure] <;>
    omega

/-- Precondition for `slideDownStepProg`. -/
@[expose] def SlideDownStepPre (w : ℕ) : (SplitPairCfg × ℕ) × ℕ → Memory.State → Prop
  | ((cfg, n_tot), _s_cur), s => cfg.Valid w n_tot s.frontier

private theorem realizesBounded_slideDownStep :
    RealizesBounded .exact slideDownStepProg
      (WordEncoding.encode (α := (SplitPairCfg × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      SlideDownStepPre (fun _ _ => 0) := by
  have hrp := realizesBounded_readPairGen
  have hwp := realizesBounded_writePairGen
  realize
  all_goals (
    rcases d with ⟨⟨cfg, n_tot⟩, s_cur⟩
    have hv : cfg.Valid w n_tot s.frontier := h
    have hw := hv.hw
    have hwv := hv.hwEq
    have hqL := hv.hqLo
    have hvL := hv.hvLo
    have hqH := hv.hqHi
    have hvH := hv.hvHi
    have hA := hv.hbase
    have hfr := hv.hfr
    subst hwv
    dsimp only [Fits] at *)
  all_goals try exact ⟨hw, rfl, hqH, hvH, valid_hi_frontier hv ‹s_cur < n_tot›⟩
  · rw [clientState_readPairGenProg]
    exact ⟨hw, rfl, hqL, hvL, valid_lo_frontier hv ‹s_cur < n_tot›⟩
  · have hlt : s_cur < n_tot := ‹s_cur < n_tot›
    have hn_w : n_tot < 2 ^ cfg.w := by
      have h7 : appendWords (appendWords encSplitPairCfg wordWords) wordWords
          ((cfg, n_tot), s_cur) (Fin.castAdd 1 (Fin.natAdd 7 0)) < 2 ^ cfg.w :=
        hwords (Fin.castAdd 1 (Fin.natAdd 7 0))
      rw [appendWords_castAdd, appendWords_natAdd] at h7
      exact h7
    omega

/-- Batched Phase-3 downward pair slide parameterized explicitly by `fuel : ℕ` (`¬ReadsWidth`). -/
def slideDownBatchProg : ((SplitPairCfg × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((cfg, n_tot), s_split), fuel) => iterate slideDownStepProg (cfg, n_tot) fuel s_split

/-- Parameter-free frontier-bounded Word-RAM realization (`¬ReadsWidth`) for
`slideDownBatchProg`. -/
theorem realizesBounded_slideDownBatch :
    RealizesBounded .exact slideDownBatchProg
      (WordEncoding.encode (α := ((SplitPairCfg × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w (((cfg, n_tot), s_split), fuel) s =>
        iterationSafe slideDownStepProg SlideDownStepPre w (cfg, n_tot) fuel s_split s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀
    (WordEncoding.encode (α := SplitPairCfg × ℕ))
    (WordEncoding.encode (α := ℕ))
    realizesBounded_slideDownStep
    memoryCost_slideDownStepProg_pos

/-- `Memory.FramedTriple` specification and `iterationSafe` certificate for `slideDownBatchProg`:
moves `min (n_tot - s_split) fuel` items downward in at most `12 * fuel` memory operations
(leaving `s` unchanged and returning `s_split` whenever `n_tot ≤ s_split`), modifying at most
`[cfg.baseLo, cfg.baseLo + packedWords n_tot (cfg.qBitsLo + cfg.vBitsLo) cfg.w)`, preserving
`s.frontier`, `Memory.WellFormed`, and `splitPairRead` at every index. -/
theorem slideDownBatchProg_spec {cfg : SplitPairCfg} {n_tot s_split : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed cfg.w s)
    (hv : cfg.Valid cfg.w n_tot s.frontier) (fuel : ℕ)
    (hfit : ∀ d, s_split ≤ d → d < min n_tot (s_split + fuel) →
      (splitPairRead cfg s_split s.mem d).1 < 2 ^ cfg.qBitsLo ∧
      (splitPairRead cfg s_split s.mem d).2 < 2 ^ cfg.vBitsLo) :
    iterationSafe slideDownStepProg SlideDownStepPre cfg.w (cfg, n_tot) fuel s_split s ∧
    Memory.FramedTriple cfg.w s (slideDownBatchProg (((cfg, n_tot), s_split), fuel)) (12 * fuel)
      (Set.Ico cfg.baseLo (cfg.baseLo + packedWords n_tot (cfg.qBitsLo + cfg.vBitsLo) cfg.w))
      fun res t =>
        res = min (max n_tot s_split) (s_split + fuel) ∧
        t.frontier = s.frontier ∧
        Memory.WellFormed cfg.w t ∧
        (n_tot ≤ s_split → t = s) ∧
        ∀ idx, splitPairRead cfg (min (max n_tot s_split) (s_split + fuel)) t.mem idx =
          splitPairRead cfg s_split s.mem idx := by
  unfold slideDownBatchProg
  refine Memory.FramedTriple.iterate
    (fun k cur t => cur = min (max n_tot s_split) (s_split + k) ∧ t.frontier = s.frontier ∧
      Memory.WellFormed cfg.w t ∧ (n_tot ≤ s_split → t = s) ∧
      ∀ idx, splitPairRead cfg (min (max n_tot s_split) (s_split + k)) t.mem idx =
        splitPairRead cfg s_split s.mem idx)
    ⟨by omega, rfl, hwf, fun _ => rfl, fun _ => by
      rw [show min (max n_tot s_split) (s_split + 0) = s_split by omega]⟩
    (fun k hk cur t ⟨hcur, hfr_t, hwf_t, ht_eq, hread_t⟩ _ => by
      subst cur
      have hvt : cfg.Valid cfg.w n_tot t.frontier := hfr_t ▸ hv
      refine ⟨hvt, ?_⟩
      unfold slideDownStepProg
      by_cases hlt : min (max n_tot s_split) (s_split + k) < n_tot
      · set c := min (max n_tot s_split) (s_split + k)
        have hr := readPairGenProg_framedTriple (cfg := ⟨cfg.baseHi, cfg.qBitsHi, cfg.vBitsHi,
          cfg.w⟩) (d := c) (s := t) (valid_hi_frontier hvt hlt)
        have hw := writePairGenProg_framedTriple (cfg := ⟨cfg.baseLo, cfg.qBitsLo, cfg.vBitsLo,
          cfg.w⟩) (n := n_tot) (d := c)
          (q := pairQuotAt cfg.baseHi cfg.qBitsHi cfg.vBitsHi cfg.w t.mem c)
          (v := pairValAt cfg.baseHi cfg.qBitsHi cfg.vBitsHi cfg.w t.mem c)
          hwf_t hvt.hw hvt.hqLo hvt.hvLo hlt (valid_lo_stream_frontier hvt)
        have hwf' : Memory.WellFormed cfg.w ⟨slideDownPair cfg c t.mem, t.frontier⟩ :=
          wellFormed_writePair (cfg := ⟨cfg.baseLo, cfg.qBitsLo, cfg.vBitsLo, cfg.w⟩)
            hwf_t hvt.hqLo hvt.hvLo
        have hfit_c := hfit c (by omega) (by omega)
        rw [← hread_t c] at hfit_c
        simp only [splitPairRead, lt_irrefl, ↓reduceIte] at hfit_c
        framed_triple [hlt]
        refine ⟨by omega, hfr_t, hwf', fun hge => by omega, fun idx => ?_⟩
        rw [show min (max n_tot s_split) (s_split + (k + 1)) = c + 1 by omega]
        exact (splitPair_slideDownPair hvt.hw hvt.hsum hvt.hbase t.mem hfit_c.1 hfit_c.2 idx).trans
          (hread_t idx)
      · have hb_lt : cfg.baseLo < t.frontier := by
          have h1 := valid_lo_stream_frontier hvt
          have h2 : 2 ≤ packedWords n_tot (cfg.qBitsLo + cfg.vBitsLo) cfg.w := Nat.le_add_left 2 _
          omega
        framed_triple [hlt]
        refine ⟨by omega, hfr_t, hwf_t, ht_eq, fun idx => ?_⟩
        rw [show min (max n_tot s_split) (s_split + (k + 1)) =
          min (max n_tot s_split) (s_split + k) by omega]
        exact hread_t idx)
    fun _ _ h _ => h

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
