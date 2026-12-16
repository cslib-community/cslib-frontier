/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayWriteBase
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Swap-Compacted Dynamic `VarBitArray` Insertion and Top-Level Write Subroutines

Implements the Word-RAM dynamic `VarBitArray` sub-chunk size-class classifier
(`vbaSubChunkClassGenProg`), global and cubby-local free-page allocators
(`vbaAllocGlobalPageGenProg`, `vbaAllocLocalPageGenProg`), swap-compacted slab insertion
pipeline (`vbaLinkNewPageGenProg`, `vbaPrepareInsertSlotGenProg`, `vbaCommitSlabGenProg`,
`vbaInsertCoreGenProg`), and the top-level write routine (`vbaWriteGenProg`, composing
`vbaReadSubChunkWordsGenProg`, `MiniArraySlice.spliceSubChunkGenProg`, `vbaSubChunkClassGenProg`,
`vbaRemoveCoreGenProg`, and `vbaInsertCoreGenProg`) with `*_eq` unfolding equations and uniform
width-free `RealizesBounded .exact` (`¬ReadsWidth`) compilation certificates.

For `vbaSubChunkClassGenProg`, this module also establishes the read-only (`∅`-frame)
`Memory.FramedTriple` and `vbaSubChunkClassGenProg_spec` correctness specification. For the
page-allocator, insertion, and top-level write subroutines, this module supplies program
definitions, unfolding equations, and `RealizesBounded .exact` compilation certificates only;
`ValidHistory`, `Memory.FramedTriple`, `VarBitArrayRep` preservation, and constant `memoryCost`
bounds remain tracked under `#5186`.

## Main definitions

* `VBASubChunkClassInput`, `vbaSubChunkClassWords`, `vbaSubChunkClassGenProg`,
  `vbaSubChunkClassGenProg_eq`: `O(1)` target size-class classifier over `lookupSelect1Prog`.
* `VBAAllocGlobalInput`, `vbaAllocGlobalPageGenProg`, `vbaAllocGlobalPageGenProg_eq`,
  `VBAAllocLocalInput`, `vbaAllocLocalPageGenProg`, `vbaAllocLocalPageGenProg_eq`: global and
  per-cubby local free-page allocators.
* `VBALinkNewPageInput`, `vbaLinkNewPageGenProg`, `vbaLinkNewPageGenProg_eq`,
  `VBAPreparedSlot`, `vbaPrepareInsertSlotGenProg`, `vbaPrepareInsertSlotGenProg_eq`,
  `VBACommitInput`, `vbaCommitSlabGenProg`, `vbaCommitSlabGenProg_eq`: modular insertion stages.
* `VBAInsertInput`, `vbaInsertWords`, `VBAInsertPre`, `vbaInsertCoreGenProg`,
  `vbaInsertCoreGenProg_eq`: top-level sub-chunk insertion subroutine.
* `VBAWriteInput`, `vbaWriteWords`, `VBAWritePre`, `vbaWriteGenProg`, `vbaWriteGenProg_eq`:
  top-level swap-compacted dynamic `VarBitArray` write subroutine.

## Main results

* `realizesBounded_vbaSubChunkClassGen`, `framedTriple_vbaSubChunkClassGen`,
  `vbaSubChunkClassGenProg_spec`: compilation certificate (`RealizesBounded .exact`), `∅`-frame
  `Memory.FramedTriple` (`cost ≤ 2`), and exact `cNew` specification for
  `vbaSubChunkClassGenProg`.
* `realizesBounded_vbaInsertCoreGen`, `realizesBounded_vbaWriteGen`: uniform width-free
  `RealizesBounded .exact` compilation certificates for `vbaInsertCoreGenProg` and
  `vbaWriteGenProg`.

## Implementation notes

* Reuses `MiniArraySlice.spliceSubChunkGenProg` directly rather than wrapping it, matching
  `BitPackedArray.readPageSliceGenProg` / `writePageSliceGenProg` reuse across sibling modules.
* `vbaInsert_bounds` gathers shared pool and power-of-two capacity bounds tailored to insertion.
* An inline checked `private example` unpacks `VBAPre.exists_witness` at `w = 266369` to inhabit
  `VBAWritePre` and `Memory.WellFormed` alongside `realizesBounded_vbaWriteGen`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, Sections 4.1–4.2 and 5.1, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians
open Cslib.DataStructure.Dictionary.WordRAM.MiniArraySlice

/-! ## Section 1: Size-Class Computation (`vbaSubChunkClassGenProg`) -/

/-- Input record for `vbaSubChunkClassGenProg`. -/
structure VBASubChunkClassInput where
  /-- Precomputed Four-Russians table parameters. -/
  frp : FRTablesParams
  /-- Sub-chunk entry count `G`. -/
  G : ℕ
  /-- Packed unary delimiter word. -/
  delimNew : ℕ
  /-- Packed nibble data word. -/
  dataNew : ℕ
deriving Repr, DecidableEq

/-- Explicit `11`-word balanced encoding of `VBASubChunkClassInput`. -/
word_enc_structure vbaSubChunkClassWords : VBASubChunkClassInput where
  frp : frTablesParamsWords, G : wordWords, delimNew : wordWords, dataNew : wordWords

/-- `O(1)` computation of the target size class `cNew` (`0` if `dataNew = 0`, else
`select1(delimNew, G - 1) / 8 + 1`). -/
def vbaSubChunkClassGenProg (d : VBASubChunkClassInput) : Memory.Prog ℕ := do
  if d.dataNew = 0 then
    pure 0
  else if 2 ≤ d.G ∧ d.G ≤ d.frp.b then
    let maskB ← pure ((1 <<< d.frp.b) - 1)
    let dw ← pure (d.delimNew &&& maskB)
    let gm1 ← pure (d.G - 1)
    let pLast ← lookupSelect1Prog (d.frp, (dw, gm1))
    if pLast < d.frp.b then
      pure (pLast / 8 + 1)
    else pure 0
  else pure 0

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`vbaSubChunkClassGenProg`. -/
theorem realizesBounded_vbaSubChunkClassGen :
    RealizesBounded .exact vbaSubChunkClassGenProg vbaSubChunkClassWords
      (WordEncoding.encode (α := ℕ))
      (fun w d s => d.frp.w = w ∧ d.frp.Valid s.frontier) (fun _ _ => 0) := by
  unfold vbaSubChunkClassGenProg
  realize [realizesBounded_lookupSelect1]
  all_goals simp only [Nat.one_shiftLeft] at *
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hv⟩ := h
    subst hEq
    have hb_pos := hv.b_pos
    have h2b := hv.two_le_b
    have hb_le_w := hv.b_le_w
    have h4b_w := hv.four_b_lt_w
    have hw_lt : d.frp.w < 2 ^ d.frp.w := Nat.lt_two_pow_self
    have h8_w : 8 < 2 ^ d.frp.w := by omega
    have h2b_w := hv.two_pow_b_lt_two_pow_w
    have h1b : 1 ≤ 2 ^ d.frp.b := Nat.one_le_two_pow
    have hdw_lt : d.delimNew &&& (2 ^ d.frp.b - 1) < d.frp.powB := by
      rw [hv.powB_eq]
      exact Nat.and_two_pow_sub_one_lt _ _
    have hdw_w : d.delimNew &&& (2 ^ d.frp.b - 1) < 2 ^ d.frp.w :=
      (Nat.and_two_pow_sub_one_lt _ _).trans h2b_w
    try unfold Fits)
  all_goals first
    | exact hv
    | omega

private theorem packData4_eq_zero_iff {G : ℕ} (A : MiniArray ℕ G) :
    packData4 A = 0 ↔ A = MiniArray.init 0 := by
  refine ⟨fun h0 => ?_, fun h => h ▸ packData4_init_zero G⟩
  cases A with
  | mk data =>
    congr
    funext i
    refine Nat.eq_of_testBit_eq fun t => ?_
    rw [Nat.zero_testBit]
    by_cases ht : t < 4 * nibbleSize (data i)
    · rw [← testBit_packData4 ⟨data⟩ i ht, h0, Nat.zero_testBit]
    · exact Nat.testBit_lt_two_pow ((lt_two_pow_four_mul_nibbleSize (data i)).trans_le
        (Nat.pow_le_pow_right two_pos (by omega)))

/-- Read-only (`∅`-frame, `cost ≤ 2`) `Memory.FramedTriple` specification for
`vbaSubChunkClassGenProg`. -/
theorem framedTriple_vbaSubChunkClassGen {frp : FRTablesParams} {s : Memory.State} {G : ℕ}
    (hv : frp.Valid s.frontier) (hrep : FRTablesRep frp s.mem)
    (hG2 : 2 ≤ G) (A : MiniArray ℕ G) (hfit : G + nibblePref A G ≤ frp.b / 2) :
    Memory.FramedTriple frp.w s
      (vbaSubChunkClassGenProg ⟨frp, G, packDelim4 A, packData4 A⟩) 2 ∅ fun cNew t =>
        t = s ∧ (cNew = 0 ↔ A = MiniArray.init 0) ∧
        (cNew ≠ 0 →
          1 ≤ cNew ∧ cNew ≤ vbaCMax frp.b ∧
          8 * (cNew - 1) ≤ G + nibblePref A G ∧
          packDelim4 A < 2 ^ (8 * cNew) ∧
          packData4 A < 2 ^ (32 * cNew)) := by
  have hb := hv.b_pos
  have hfit_b : G + nibblePref A G ≤ frp.b := hfit.trans (Nat.div_le_self _ _)
  have hG_le_b : G ≤ frp.b := (Nat.le_add_right _ _).trans hfit_b
  by_cases hdat0 : packData4 A = 0
  · have hA0 : A = MiniArray.init 0 := (packData4_eq_zero_iff A).mp hdat0
    unfold vbaSubChunkClassGenProg
    dsimp only
    simp only [hdat0, ite_true]
    framed_triple
    exact ⟨rfl, ⟨fun _ => hA0, fun _ => rfl⟩, fun hne => (hne rfl).elim⟩
  · have hA_ne : A ≠ MiniArray.init 0 := fun h0 => hdat0 ((packData4_eq_zero_iff A).mpr h0)
    have hd_lt : packDelim4 A < frp.powB :=
      hv.powB_eq ▸ (packDelim4_lt A).trans_le (Nat.pow_le_pow_right two_pos hfit_b)
    have hmaskD : packDelim4 A &&& (1 <<< frp.b - 1) = packDelim4 A := by
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (hv.powB_eq ▸ hd_lt)]
    have hpLast_sel : select1Entry frp.b (packDelim4 A) (G - 1) = (G - 1) + nibblePref A G := by
      have hs := select1_packDelim4_eq (b := frp.b) A hfit_b ⟨G - 1, by omega⟩
      dsimp only at hs
      rw [show G - 1 + 1 = G by omega] at hs
      exact hs
    have hpLast_lt : (G - 1) + nibblePref A G < frp.b := by omega
    have hsel_ft := (framedTriple_lookupSelect1 hv hrep hd_lt (k := G - 1) (by omega)).mono
      (Q' := fun res t => res = (G - 1) + nibblePref A G ∧ t = s) le_rfl
      fun _ _ h => ⟨h.2.trans hpLast_sel, h.1⟩
    unfold vbaSubChunkClassGenProg
    dsimp only
    simp only [hdat0, ite_false, hG2, hG_le_b, and_self, ite_true, pure_bind, hmaskD]
    refine Memory.FramedTriple.call_eq hsel_ft (Set.empty_subset _) (c₂ := 0) ?_
    simp only [hpLast_lt, ite_true]
    framed_triple
    set cNew := ((G - 1) + nibblePref A G) / 8 + 1
    have hdel_lt : packDelim4 A < 2 ^ (8 * cNew) :=
      (packDelim4_lt A).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    have hdat_lt : packData4 A < 2 ^ (32 * cNew) :=
      (packData4_lt A).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    refine ⟨rfl, ⟨fun h0 => (by omega : False).elim, fun h0 => (hA_ne h0).elim⟩, fun _ => ?_⟩
    refine ⟨by omega, ?_, by omega, hdel_lt, hdat_lt⟩
    unfold vbaCMax
    omega

/-- Pure correctness corollary of `framedTriple_vbaSubChunkClassGen`. -/
theorem vbaSubChunkClassGenProg_spec {frp : FRTablesParams} {s : Memory.State} {G : ℕ}
    (hv : frp.Valid s.frontier) (hrep : FRTablesRep frp s.mem)
    (hG2 : 2 ≤ G) (A : MiniArray ℕ G) (hfit : G + nibblePref A G ≤ frp.b / 2) :
    let prog := vbaSubChunkClassGenProg ⟨frp, G, packDelim4 A, packData4 A⟩
    let cNew := (Memory.spec 0).clientResult s prog
    (Memory.spec frp.w).ValidHistory s ((Memory.spec frp.w).clientHistory s prog) ∧
      memoryCost prog s ≤ 2 ∧
      (Memory.spec 0).clientState s prog = s ∧
      (cNew = 0 ↔ A = MiniArray.init 0) ∧
      (cNew ≠ 0 →
        1 ≤ cNew ∧ cNew ≤ vbaCMax frp.b ∧
        8 * (cNew - 1) ≤ G + nibblePref A G ∧
        packDelim4 A < 2 ^ (8 * cNew) ∧
        packData4 A < 2 ^ (32 * cNew)) := by
  have hft := framedTriple_vbaSubChunkClassGen hv hrep hG2 A hfit
  have hst := (clientState_width frp.w _ _).symm.trans hft.post.1
  have hres_eq := clientResult_width frp.w
    (vbaSubChunkClassGenProg ⟨frp, G, packDelim4 A, packData4 A⟩) s
  have hpost := hft.post
  rw [hres_eq] at hpost
  exact ⟨hft.validHistory, memoryCost_eq_totalCost frp.w _ s ▸ hft.cost_le, hst,
    hpost.2.1, hpost.2.2⟩

/-- Unfolding equation for `vbaSubChunkClassGenProg`. -/
theorem vbaSubChunkClassGenProg_eq (d : VBASubChunkClassInput) :
    vbaSubChunkClassGenProg d = (do
      if d.dataNew = 0 then
        pure 0
      else if 2 ≤ d.G ∧ d.G ≤ d.frp.b then
        let maskB ← pure ((1 <<< d.frp.b) - 1)
        let dw ← pure (d.delimNew &&& maskB)
        let gm1 ← pure (d.G - 1)
        let pLast ← lookupSelect1Prog (d.frp, (dw, gm1))
        if pLast < d.frp.b then
          pure (pLast / 8 + 1)
        else pure 0
      else pure 0) := by
  rfl

attribute [irreducible] vbaSubChunkClassGenProg

/-! ## Section 2: Shared Bounds and Free-Page Allocators -/

private theorem frTablesValid_mono {p : FRTablesParams} {f₁ f₂ : ℕ}
    (hv : p.Valid f₁) (hle : f₁ ≤ f₂) : p.Valid f₂ :=
  ⟨hv.two_le_b, hv.b_even, hv.four_b_lt_w, hv.powB_eq, hv.powBHalf_eq,
    hv.pop_in_bounds.trans hle, hv.sel_in_bounds.trans hle, hv.kick_in_bounds.trans hle,
    hv.disj_pop_sel, hv.disj_pop_kick, hv.disj_sel_kick⟩

private theorem vbaInsert_bounds {w b ell numCubbies instIdx maxPages base offMeta : ℕ}
    (hell65 : 65 ≤ ell) (h64e : 64 * ell < b) (h64b : 64 * b < w)
    (hb_pow : b ≤ 2 ^ ell / 64) (hiI : instIdx < 3) (hmP : maxPages + 1 < 2 ^ (64 * b))
    (hcub : (numCubbies + 1) * 2 ^ (6 * ell) < 2 ^ w)
    (hfM : Fits w (base + offMeta + (((instIdx + 1) * maxPages) * vbaPageBits ell) / w + 2)) :
    2 ≤ w ∧ 10 * ell < w ∧ vbaPageBits ell < 2 ^ w ∧ 2 * vbaPLocal ell < 2 ^ w ∧
      2 ^ (5 * ell) < 2 ^ (10 * ell) ∧ 2 ^ (6 * ell) < 2 ^ w ∧ 2 * 2 ^ (10 * ell) ≤ 2 ^ w ∧
      (instIdx + 1) * maxPages < 2 ^ w ∧ numCubbies * (2 * vbaPLocal ell) < 2 ^ w ∧
      numCubbies * vbaPLocal ell < 2 ^ w ∧ 2 ^ ell < 2 ^ (6 * ell) := by
  have hpg : vbaPageBits ell < 2 ^ w := by
    unfold vbaPageBits
    stride_omega
  have h2pl : 2 * vbaPLocal ell < 2 ^ w := by
    unfold vbaPLocal
    stride_omega
  have hm_lt := vbaInstMaxPages_lt_two_pow_w (by omega) hell65 hb_pow hiI hmP hfM
  have hn1 : numCubbies * (2 * vbaPLocal ell) < 2 ^ w := by
    unfold vbaPLocal
    have hmul := Nat.mul_le_mul_left numCubbies
      (by stride_omega : 2 * 2 ^ (4 * ell) ≤ 2 ^ (6 * ell))
    exact (hmul.trans (Nat.mul_le_mul_right _ (Nat.le_succ numCubbies))).trans_lt hcub
  have hn2 : numCubbies * vbaPLocal ell < 2 ^ w := by
    unfold vbaPLocal at hn1 ⊢
    stride_omega
  exact ⟨by omega, by omega, hpg, h2pl, by stride_omega, by stride_omega,
    by stride_omega, hm_lt, hn1, hn2, by stride_omega⟩

private theorem vbaInsertLink_bounds {w b ell numCubbies maxPages : ℕ}
    (hell65 : 65 ≤ ell) (h64e : 64 * ell < b) (h64b : 64 * b < w)
    (hmP : maxPages + 1 < 2 ^ (64 * b)) (hcub : (numCubbies + 1) * 2 ^ (6 * ell) < 2 ^ w) :
    2 * 2 ^ (10 * ell) ≤ 2 ^ w ∧ 2 ^ (6 * ell) < 2 ^ w ∧ 2 * 2 ^ (4 * ell) < 2 ^ w ∧
      maxPages < 2 ^ w ∧ numCubbies * (2 * 2 ^ (4 * ell)) < 2 ^ w ∧
      numCubbies * 2 ^ (4 * ell) < 2 ^ w ∧ 2 ^ (6 * ell) + 2 ^ (10 * ell) ≤ 2 ^ w := by
  have hm_w : maxPages < 2 ^ w :=
    Nat.lt_of_succ_lt (hmP.trans_le (by stride_omega : 2 ^ (64 * b) ≤ 2 ^ w))
  have hn1 : numCubbies * (2 * 2 ^ (4 * ell)) < 2 ^ w := by
    have hmul := Nat.mul_le_mul_left numCubbies
      (by stride_omega : 2 * 2 ^ (4 * ell) ≤ 2 ^ (6 * ell))
    exact (hmul.trans (Nat.mul_le_mul_right _ (Nat.le_succ numCubbies))).trans_lt hcub
  have hn2 : numCubbies * 2 ^ (4 * ell) < 2 ^ w := by stride_omega
  exact ⟨by stride_omega, by stride_omega, by stride_omega, hm_w, hn1, hn2, by stride_omega⟩

private theorem vbaIns_fit_a1 {w base offAux regWords numCubbies ell : ℕ}
    (hr1 : packedWords (numCubbies * (2 * vbaPLocal ell)) (10 * ell) w ≤ regWords)
    (hfitA : Fits w (base + offAux + 3 * regWords)) :
    Fits w (base + (offAux + regWords) +
      packedWords (numCubbies * (2 * 2 ^ (4 * ell))) (10 * ell) w) := by
  unfold vbaPLocal at hr1
  fits

private theorem vbaIns_fit_a2 {w base offAux regWords numCubbies ell b : ℕ}
    (hr2 : packedWords (numCubbies * vbaPLocal ell) (64 * b) w ≤ regWords)
    (hfitA : Fits w (base + offAux + 3 * regWords)) :
    Fits w (base + (offAux + 2 * regWords) +
      packedWords (numCubbies * 2 ^ (4 * ell)) (64 * b) w) := by
  unfold vbaPLocal at hr2
  fits

private theorem vbaIns_fc2 {fc numCubbies ell : ℕ} (hfc : fc < numCubbies) :
    fc * (2 * 2 ^ (4 * ell)) + 2 * 2 ^ (4 * ell) ≤ numCubbies * (2 * 2 ^ (4 * ell)) := by
  stride_omega

private theorem vbaCMax_of_le {c b : ℕ} (h : c ≤ b / 16 + 1) : c ≤ vbaCMax b := h

private theorem vbaPageSlice_fits_frontier {w ell instIdx maxPages base offMeta frontier g bOff : ℕ}
    (hw : 0 < w) (hg : g < maxPages) (hbOff : bOff ≤ 2 ^ (3 * ell))
    (hfM : base + offMeta + (((instIdx + 1) * maxPages) * 2 ^ (3 * ell)) / w + 2 < 2 ^ w)
    (hfr : base + offMeta + (((instIdx + 1) * maxPages) * 2 ^ (3 * ell)) / w + 2 ≤ frontier) :
    Fits w (pageSliceWordOff w (2 ^ (3 * ell)) (instIdx * maxPages + g) bOff) ∧
      base + offMeta +
          pageSliceWordOff w (2 ^ (3 * ell)) (instIdx * maxPages + g) bOff + 1 < frontier := by
  have hdiv := pageSliceWordOff_page_le hw (pageBits := 2 ^ (3 * ell)) (instIdx := instIdx) hg hbOff
  rw [pageSliceWordOff_eq_div hw] at hdiv
  rw [pageSliceWordOff_eq_div hw]
  refine ⟨?_, by omega⟩
  unfold Fits
  omega

private theorem vbaCommit_arith {w b ell c locSc targetLocP newSlot delimNew dataNew : ℕ}
    (hell65 : 65 ≤ ell) (h64e : 64 * ell < b) (h64b : 64 * b < w)
    (hb_pow : b ≤ 2 ^ ell / 64) (h6ell_w : 2 ^ (6 * ell) < 2 ^ w)
    (hc1 : 1 ≤ c) (hcb : c ≤ b / 16 + 1) (hloc : locSc < 2 ^ (6 * ell))
    (hlocP : targetLocP < 2 ^ (4 * ell)) (hns : newSlot < 2 ^ (3 * ell))
    (hmul : newSlot * (40 * c + 6 * ell) + (40 * c + 6 * ell) < 2 ^ w) :
    40 * c + 6 * ell < 2 ^ ell ∧
      (delimNew &&& (2 ^ (8 * c) - 1)) +
        (((dataNew &&& (2 ^ (32 * c) - 1)) <<< (8 * c)) + (locSc <<< (40 * c))) < 2 ^ w ∧
      c + ((targetLocP <<< ell) + (newSlot <<< (5 * ell))) < 2 ^ w ∧
      2 ^ (8 * c) < 2 ^ w ∧ 2 ^ (32 * c) < 2 ^ w ∧ 2 ^ (40 * c) < 2 ^ w ∧
      40 * c + 6 * ell ≤ w ∧ 1 ≤ 2 ^ (8 * c) ∧ 1 ≤ 2 ^ (32 * c) := by
  have hslab_lt : 40 * c + 6 * ell < 2 ^ ell := by
    have := vbaSlabBits_lt_two_pow_ell hell65 hb_pow (by
      unfold vbaCMax
      omega)
    unfold vbaSlabBits at this
    exact this
  have h1_8c : 1 ≤ 2 ^ (8 * c) := Nat.one_le_two_pow
  have h1_32c : 1 ≤ 2 ^ (32 * c) := Nat.one_le_two_pow
  have hdw_lt : delimNew &&& (2 ^ (8 * c) - 1) < 2 ^ (8 * c) := Nat.and_two_pow_sub_one_lt _ _
  have hpw_lt : (dataNew &&& (2 ^ (32 * c) - 1)) <<< (8 * c) < 2 ^ (40 * c) :=
    shiftLeft_lt_two_pow_of_lt (Nat.and_two_pow_sub_one_lt _ _) (by omega)
  have hloc_sh : locSc <<< (40 * c) < 2 ^ (40 * c + 6 * ell) :=
    shiftLeft_lt_two_pow_of_lt hloc (by omega)
  have h8_sl : 2 ^ (8 * c) ≤ 2 ^ (40 * c + 6 * ell) := by stride_omega
  have h32_sl : 2 ^ (32 * c) ≤ 2 ^ (40 * c + 6 * ell) := by stride_omega
  have h40_sl : 2 ^ (40 * c) ≤ 2 ^ (40 * c + 6 * ell) := by stride_omega
  have h40_w : 40 * c + 6 * ell + 2 ≤ w := by omega
  have hsl_w : 4 * 2 ^ (40 * c + 6 * ell) ≤ 2 ^ w := by
    calc 4 * 2 ^ (40 * c + 6 * ell) = 2 ^ (40 * c + 6 * ell) * 2 ^ 2 := Nat.mul_comm _ _
      _ = 2 ^ (40 * c + 6 * ell + 2) := (Nat.pow_add 2 (40 * c + 6 * ell) 2).symm
      _ ≤ 2 ^ w := Nat.pow_le_pow_right two_pos h40_w
  have hsh1 : targetLocP <<< ell < 2 ^ (8 * ell) := shiftLeft_lt_two_pow_of_lt hlocP (by omega)
  have hsh2 : newSlot <<< (5 * ell) < 2 ^ (8 * ell) := shiftLeft_lt_two_pow_of_lt hns (by omega)
  have h1_8 : 2 ^ ell ≤ 2 ^ (8 * ell) := by stride_omega
  have h8e_w : 8 * ell + 2 ≤ w := by omega
  have h8_10_w : 4 * 2 ^ (8 * ell) ≤ 2 ^ w := by
    calc 4 * 2 ^ (8 * ell) = 2 ^ (8 * ell) * 2 ^ 2 := Nat.mul_comm _ _
      _ = 2 ^ (8 * ell + 2) := (Nat.pow_add 2 (8 * ell) 2).symm
      _ ≤ 2 ^ w := Nat.pow_le_pow_right two_pos h8e_w
  exact ⟨hslab_lt, by omega, by omega, by stride_omega, by stride_omega, by stride_omega,
    by omega, h1_8c, h1_32c⟩

/-- Input record for `vbaAllocGlobalPageGenProg`. -/
structure VBAAllocGlobalInput where
  /-- Word address of the per-instance global free-page list head. -/
  hdrFreeAddr : ℕ
  /-- Base word address of the paged `SlotMeta` region (`base + offMeta`). -/
  metaAddr : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Page bit capacity `vbaPageBits ell`. -/
  sPage : ℕ
  /-- First global page index owned by this instance (`instIdx * maxPages`). -/
  instPageBase : ℕ
  /-- Global page capacity `maxPages` allocated to this instance. -/
  maxPages : ℕ
  /-- Global page pointer width `64 * b`. -/
  ptrBits : ℕ
deriving Repr, DecidableEq

private word_enc_structure vbaAllocGlobalWords : VBAAllocGlobalInput where
  hdrFreeAddr : wordWords, metaAddr : wordWords, w : wordWords, sPage : wordWords,
  instPageBase : wordWords, maxPages : wordWords, ptrBits : wordWords

private def VBAAllocGlobalPre (w : ℕ) (d : VBAAllocGlobalInput) (s : Memory.State) : Prop :=
  d.w = w ∧ 2 ≤ w ∧ d.ptrBits < w ∧ Fits w (d.hdrFreeAddr + 1) ∧
    d.hdrFreeAddr + 1 < s.frontier ∧ Fits w (d.instPageBase + d.maxPages) ∧
    ∀ g < d.maxPages, Fits w (pageSliceWordOff w d.sPage (d.instPageBase + g) 0) ∧
      d.metaAddr + pageSliceWordOff w d.sPage (d.instPageBase + g) 0 + 1 < s.frontier

/-- Pop or bump-allocate a global `SlotMeta` page offset in `0 .. d.maxPages - 1`. -/
def vbaAllocGlobalPageGenProg (d : VBAAllocGlobalInput) : Memory.Prog ℕ := do
  let globHead ← Memory.read d.hdrFreeAddr
  if globHead = 0 then
    let bumpAddr ← pure (d.hdrFreeAddr + 1)
    let globBump ← Memory.read bumpAddr
    if globBump < d.maxPages then
      let nextBump ← pure (globBump + 1)
      Memory.write bumpAddr nextBump
      pure globBump
    else pure 0
  else
    let newGOff ← pure (globHead - 1)
    if newGOff < d.maxPages ∧ d.ptrBits ≤ d.w ∧ d.ptrBits ≤ d.sPage then
      let gPage ← pure (d.instPageBase + newGOff)
      let z0 ← pure 0
      let nextH ← readPageSliceGenProg ⟨d.metaAddr, d.w, d.sPage, gPage, z0, d.ptrBits⟩
      Memory.write d.hdrFreeAddr nextH
      pure newGOff
    else pure 0

private theorem realizesBounded_vbaAllocGlobalPageGen :
    RealizesBounded .exact vbaAllocGlobalPageGenProg vbaAllocGlobalWords
      (WordEncoding.encode (α := ℕ)) VBAAllocGlobalPre (fun _ _ => 0) := by
  unfold vbaAllocGlobalPageGenProg
  realize [realizesBounded_readPageSliceGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hw2, hpw, hfHdr, hfrHdr, hfPg, hfMeta⟩ := h
    subst hEq
    have hfHdr_raw : d.hdrFreeAddr + 1 < 2 ^ d.w := hfHdr
    have hfPg_raw : d.instPageBase + d.maxPages < 2 ^ d.w := hfPg
    try unfold Fits)
  all_goals try omega
  · obtain ⟨hfit, hfr⟩ := hfMeta (s.mem d.hdrFreeAddr - 1) (by omega)
    exact ⟨rfl, hw2, hpw.le, hfit, hfr⟩

/-- Unfolding equation for `vbaAllocGlobalPageGenProg`. -/
theorem vbaAllocGlobalPageGenProg_eq (d : VBAAllocGlobalInput) :
    vbaAllocGlobalPageGenProg d = (do
      let globHead ← Memory.read d.hdrFreeAddr
      if globHead = 0 then
        let bumpAddr ← pure (d.hdrFreeAddr + 1)
        let globBump ← Memory.read bumpAddr
        if globBump < d.maxPages then
          let nextBump ← pure (globBump + 1)
          Memory.write bumpAddr nextBump
          pure globBump
        else pure 0
      else
        let newGOff ← pure (globHead - 1)
        if newGOff < d.maxPages ∧ d.ptrBits ≤ d.w ∧ d.ptrBits ≤ d.sPage then
          let gPage ← pure (d.instPageBase + newGOff)
          let z0 ← pure 0
          let nextH ← readPageSliceGenProg ⟨d.metaAddr, d.w, d.sPage, gPage, z0, d.ptrBits⟩
          Memory.write d.hdrFreeAddr nextH
          pure newGOff
        else pure 0) := by
  rfl

attribute [irreducible] vbaAllocGlobalPageGenProg

/-- Input record for `vbaAllocLocalPageGenProg`. -/
structure VBAAllocLocalInput where
  /-- Base word address of the data structure. -/
  base : ℕ
  /-- Word offset of `Aux1` (`offAux + regWords`). -/
  offA1 : ℕ
  /-- Scale exponent `ell`. -/
  ell : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Total number of cubbies. -/
  numCubbies : ℕ
  /-- Target cubby index `fc`. -/
  fc : ℕ
deriving Repr, DecidableEq

private word_enc_structure vbaAllocLocalWords : VBAAllocLocalInput where
  base : wordWords, offA1 : wordWords, ell : wordWords, w : wordWords,
  numCubbies : wordWords, fc : wordWords

private def VBAAllocLocalPre (w : ℕ) (d : VBAAllocLocalInput) (_ : Memory.State) : Prop :=
  d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < w ∧ (d.numCubbies + 1) * 2 ^ (6 * d.ell) < 2 ^ w ∧
    Fits w (d.base + d.offA1 + packedWords (d.numCubbies * (2 * vbaPLocal d.ell)) (10 * d.ell) w)

/-- Pop or bump-allocate a cubby-local page ID `newLocP < vbaPLocal d.ell` for cubby `d.fc`. -/
def vbaAllocLocalPageGenProg (d : VBAAllocLocalInput) : Memory.Prog ℕ := do
  let e10 ← pure (10 * d.ell)
  if e10 < d.w ∧ d.fc < d.numCubbies then
    let pLocal ← pure (1 <<< (4 * d.ell))
    let mask5 ← pure ((1 <<< (5 * d.ell)) - 1)
    let hdrIdx ← pure (d.fc * (2 * pLocal))
    let hdr ← readPackedGenProg (((d.base, d.offA1), (e10, d.w)), hdrIdx)
    let locHead ← pure (hdr &&& mask5)
    let locBump ← pure ((hdr >>> (5 * d.ell)) &&& mask5)
    if locHead = 0 then
      if locBump < pLocal then
        let newHdr ← pure ((locBump + 1) <<< (5 * d.ell))
        writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), hdrIdx), newHdr)
        pure locBump
      else pure 0
    else
      let newLocP ← pure (locHead - 1)
      if newLocP < pLocal then
        let metaIdx ← pure (hdrIdx + pLocal + newLocP)
        let metaEntry ← readPackedGenProg (((d.base, d.offA1), (e10, d.w)), metaIdx)
        let newHdr ← pure (((metaEntry >>> (4 * d.ell)) &&& mask5) + (locBump <<< (5 * d.ell)))
        writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), hdrIdx), newHdr)
        pure newLocP
      else pure 0
  else pure 0

private theorem realizesBounded_vbaAllocLocalPageGen :
    RealizesBounded .exact vbaAllocLocalPageGenProg vbaAllocLocalWords
      (WordEncoding.encode (α := ℕ)) VBAAllocLocalPre (fun _ _ => 0) := by
  unfold vbaAllocLocalPageGenProg
  realize [realizesBounded_readPackedGen, realizesBounded_writePackedGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hell65, h64e, hcub_lt, hfit⟩ := h
    subst hEq
    simp only [Nat.one_shiftLeft] at *
    unfold vbaPLocal at *
    have h1_4 : 1 ≤ 2 ^ (4 * d.ell) := Nat.one_le_two_pow
    have h1_5 : 1 ≤ 2 ^ (5 * d.ell) := Nat.one_le_two_pow
    have h4_5 : 2 ^ (4 * d.ell) < 2 ^ (5 * d.ell) := by stride_omega
    have h5_10 : 2 ^ (5 * d.ell) < 2 ^ (10 * d.ell) := by stride_omega
    have h2_10_w : 2 * 2 ^ (10 * d.ell) ≤ 2 ^ d.w := by stride_omega
    have h10_w : 2 ^ (10 * d.ell) < 2 ^ d.w := by stride_omega
    have hw_lt : d.w < 2 ^ d.w := Nat.lt_two_pow_self
    have hn1 : d.numCubbies * (2 * 2 ^ (4 * d.ell)) < 2 ^ d.w := by
      have hmul := Nat.mul_le_mul_left d.numCubbies
        (by stride_omega : 2 * 2 ^ (4 * d.ell) ≤ 2 ^ (6 * d.ell))
      exact (hmul.trans (Nat.mul_le_mul_right _ (Nat.le_succ d.numCubbies))).trans_lt hcub_lt
    have hfit_raw : d.base + d.offA1 +
        packedWords (d.numCubbies * (2 * 2 ^ (4 * d.ell))) (10 * d.ell) d.w < 2 ^ d.w := hfit
    have hsh_b : ∀ x, x < 2 ^ (5 * d.ell) → x <<< (5 * d.ell) < 2 ^ (10 * d.ell) :=
      fun _ hx => shiftLeft_lt_two_pow_of_lt hx (by omega)
    have h_sh5 : ∀ x, ((x >>> (5 * d.ell)) &&& (2 ^ (5 * d.ell) - 1)) <<< (5 * d.ell) <
        2 ^ (10 * d.ell) :=
      fun x => shiftLeft_lt_two_pow_of_lt (Nat.and_two_pow_sub_one_lt _ _) (by omega)
    have h_m4 : ∀ x, (x >>> (4 * d.ell)) &&& (2 ^ (5 * d.ell) - 1) < 2 ^ (5 * d.ell) :=
      fun x => Nat.and_two_pow_sub_one_lt _ _
    try unfold Fits)
  all_goals try omega
  all_goals try
    have hfc2 : d.fc * (2 * 2 ^ (4 * d.ell)) + 2 * 2 ^ (4 * d.ell) ≤
        d.numCubbies * (2 * 2 ^ (4 * d.ell)) := by stride_omega
    omega
  all_goals try
    exact (hsh_b _ (by omega)).trans h10_w
  all_goals try
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add (h_m4 _) (h_sh5 _)) (by omega)
  all_goals
    have hfc2 : d.fc * (2 * 2 ^ (4 * d.ell)) + 2 * 2 ^ (4 * d.ell) ≤
        d.numCubbies * (2 * 2 ^ (4 * d.ell)) := by stride_omega
    exact ⟨d.numCubbies * (2 * 2 ^ (4 * d.ell)), trivial, by omega, by omega, by omega, hfit⟩

/-- Unfolding equation for `vbaAllocLocalPageGenProg`. -/
theorem vbaAllocLocalPageGenProg_eq (d : VBAAllocLocalInput) :
    vbaAllocLocalPageGenProg d = (do
      let e10 ← pure (10 * d.ell)
      if e10 < d.w ∧ d.fc < d.numCubbies then
        let pLocal ← pure (1 <<< (4 * d.ell))
        let mask5 ← pure ((1 <<< (5 * d.ell)) - 1)
        let hdrIdx ← pure (d.fc * (2 * pLocal))
        let hdr ← readPackedGenProg (((d.base, d.offA1), (e10, d.w)), hdrIdx)
        let locHead ← pure (hdr &&& mask5)
        let locBump ← pure ((hdr >>> (5 * d.ell)) &&& mask5)
        if locHead = 0 then
          if locBump < pLocal then
            let newHdr ← pure ((locBump + 1) <<< (5 * d.ell))
            writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), hdrIdx), newHdr)
            pure locBump
          else pure 0
        else
          let newLocP ← pure (locHead - 1)
          if newLocP < pLocal then
            let metaIdx ← pure (hdrIdx + pLocal + newLocP)
            let metaEntry ← readPackedGenProg (((d.base, d.offA1), (e10, d.w)), metaIdx)
            let newHdr ← pure (((metaEntry >>> (4 * d.ell)) &&& mask5) +
              (locBump <<< (5 * d.ell)))
            writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), hdrIdx), newHdr)
            pure newLocP
          else pure 0
      else pure 0) := by
  rfl

attribute [irreducible] vbaAllocLocalPageGenProg

/-! ## Section 3: Swap-Compact `Insert` Pipeline -/

/-- Input record for `vbaLinkNewPageGenProg`. -/
structure VBALinkNewPageInput where
  /-- Base word address of the data structure. -/
  base : ℕ
  /-- Word offset of the `VarBitArray` auxiliary directory regions. -/
  offAux : ℕ
  /-- Words per auxiliary region. -/
  regWords : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Four-Russians parameter `b`. -/
  b : ℕ
  /-- Scale exponent `ell`. -/
  ell : ℕ
  /-- Total number of cubbies. -/
  numCubbies : ℕ
  /-- Global page budget per `VarBitArray` instance. -/
  maxPages : ℕ
  /-- Target cubby index `fc`. -/
  fc : ℕ
  /-- Target size class `c`. -/
  c : ℕ
  /-- Active slab count `cnt` prior to linking the new tail page. -/
  cnt : ℕ
  /-- Previous tail local page ID `oldTail`. -/
  oldTail : ℕ
  /-- Newly allocated local page ID `newLocP`. -/
  newLocP : ℕ
  /-- Newly allocated global page offset `newGOff`. -/
  newGOff : ℕ
deriving Repr, DecidableEq

private word_enc_structure vbaLinkNewPageWords : VBALinkNewPageInput where
  base : wordWords, offAux : wordWords, regWords : wordWords, w : wordWords, b : wordWords,
  ell : wordWords, numCubbies : wordWords, maxPages : wordWords, fc : wordWords, c : wordWords,
  cnt : wordWords, oldTail : wordWords, newLocP : wordWords, newGOff : wordWords

private def VBALinkNewPagePre (w : ℕ) (d : VBALinkNewPageInput) (_ : Memory.State) : Prop :=
  d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < d.b ∧ 64 * d.b < w ∧
    d.maxPages + 1 < 2 ^ (64 * d.b) ∧ (d.numCubbies + 1) * 2 ^ (6 * d.ell) < 2 ^ w ∧
    packedWords (d.numCubbies * (2 * vbaPLocal d.ell)) (10 * d.ell) w ≤ d.regWords ∧
    packedWords (d.numCubbies * vbaPLocal d.ell) (64 * d.b) w ≤ d.regWords ∧
    Fits w (d.base + d.offAux + 3 * d.regWords)

/-- Link newly allocated `(d.newLocP, d.newGOff)` as the new tail page of class `(d.fc, d.c)`. -/
def vbaLinkNewPageGenProg (d : VBALinkNewPageInput) : Memory.Prog Unit := do
  let e10 ← pure (10 * d.ell)
  if e10 < d.w ∧ d.fc < d.numCubbies then
    let pLocal ← pure (1 <<< (4 * d.ell))
    let p6 ← pure (1 <<< (6 * d.ell))
    if d.c < pLocal ∧ 1 + d.c < pLocal ∧ d.cnt < p6 ∧ d.cnt + 1 < p6 ∧
        d.oldTail < pLocal ∧ d.newLocP < pLocal ∧ d.newGOff < d.maxPages then
      let offA1 ← pure (d.offAux + d.regWords)
      let offA2 ← pure (d.offAux + 2 * d.regWords)
      let ptrBits ← pure (64 * d.b)
      let hdrIdx ← pure (d.fc * (2 * pLocal))
      let metaIdx ← pure (hdrIdx + pLocal + d.newLocP)
      let gIdx ← pure (d.fc * pLocal + d.newLocP)
      let clsIdx ← pure (hdrIdx + (1 + d.c))
      let newCls ← pure ((d.cnt + 1) + (d.newLocP <<< (6 * d.ell)))
      writePackedGenProg ((((d.base, offA1), (e10, d.w)), metaIdx), d.oldTail)
      writePackedGenProg ((((d.base, offA2), (ptrBits, d.w)), gIdx), d.newGOff)
      writePackedGenProg ((((d.base, offA1), (e10, d.w)), clsIdx), newCls)
    else pure ()
  else pure ()

private theorem realizesBounded_vbaLinkNewPageGen :
    RealizesBounded .exact vbaLinkNewPageGenProg vbaLinkNewPageWords
      (WordEncoding.encode (α := Unit)) VBALinkNewPagePre (fun _ _ => 0) := by
  unfold vbaLinkNewPageGenProg
  realize [realizesBounded_writePackedGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hell65, h64e, h64b, hmP, hcub, hr1, hr2, hfitA⟩ := h
    subst hEq
    simp only [Nat.one_shiftLeft] at *
    obtain ⟨h2_10_w, h6_w, h2pl_w, hm_w, hn1, hn2, h6_10_w⟩ :=
      vbaInsertLink_bounds hell65 h64e h64b hmP hcub
    have h1_4 : 1 ≤ 2 ^ (4 * d.ell) := Nat.one_le_two_pow
    have h1_6 : 1 ≤ 2 ^ (6 * d.ell) := Nat.one_le_two_pow
    have hw_lt : d.w < 2 ^ d.w := Nat.lt_two_pow_self
    have hfitA_raw : d.base + d.offAux + 3 * d.regWords < 2 ^ d.w := hfitA
    have hfit_a1 := vbaIns_fit_a1 hr1 hfitA
    have hfit_a2 := vbaIns_fit_a2 hr2 hfitA
    unfold Fits)
  all_goals try omega
  all_goals try
    have hfc2 := vbaIns_fc2 (ell := d.ell) (by omega : d.fc < d.numCubbies)
    omega
  all_goals first
    | (rw [Nat.mul_comm d.fc]
       exact (Nat.mul_add_lt_mul_of_lt_of_lt
         (by omega : d.fc < d.numCubbies) (by omega : d.newLocP < 2 ^ (4 * d.ell))).trans
         (Nat.mul_comm d.numCubbies _ ▸ hn2))
    | (have hsh6 : d.newLocP <<< (6 * d.ell) < 2 ^ (10 * d.ell) :=
         shiftLeft_lt_two_pow_of_lt (by omega) (by omega)
       omega)
    | (have hfc2 := vbaIns_fc2 (ell := d.ell) (by omega : d.fc < d.numCubbies)
       exact ⟨d.numCubbies * (2 * 2 ^ (4 * d.ell)), trivial,
         by omega, by omega, by omega, hfit_a1⟩)
    | (refine ⟨d.numCubbies * 2 ^ (4 * d.ell), trivial,
         by omega, by omega, ?_, hfit_a2⟩
       rw [Nat.mul_comm d.fc]
       exact Nat.mul_add_lt_mul_of_lt_of_lt
         (by omega : d.fc < d.numCubbies) (by omega : d.newLocP < 2 ^ (4 * d.ell)))

/-- Unfolding equation for `vbaLinkNewPageGenProg`. -/
theorem vbaLinkNewPageGenProg_eq (d : VBALinkNewPageInput) :
    vbaLinkNewPageGenProg d = (do
      let e10 ← pure (10 * d.ell)
      if e10 < d.w ∧ d.fc < d.numCubbies then
        let pLocal ← pure (1 <<< (4 * d.ell))
        let p6 ← pure (1 <<< (6 * d.ell))
        if d.c < pLocal ∧ 1 + d.c < pLocal ∧ d.cnt < p6 ∧ d.cnt + 1 < p6 ∧
            d.oldTail < pLocal ∧ d.newLocP < pLocal ∧ d.newGOff < d.maxPages then
          let offA1 ← pure (d.offAux + d.regWords)
          let offA2 ← pure (d.offAux + 2 * d.regWords)
          let ptrBits ← pure (64 * d.b)
          let hdrIdx ← pure (d.fc * (2 * pLocal))
          let metaIdx ← pure (hdrIdx + pLocal + d.newLocP)
          let gIdx ← pure (d.fc * pLocal + d.newLocP)
          let clsIdx ← pure (hdrIdx + (1 + d.c))
          let newCls ← pure ((d.cnt + 1) + (d.newLocP <<< (6 * d.ell)))
          writePackedGenProg ((((d.base, offA1), (e10, d.w)), metaIdx), d.oldTail)
          writePackedGenProg ((((d.base, offA2), (ptrBits, d.w)), gIdx), d.newGOff)
          writePackedGenProg ((((d.base, offA1), (e10, d.w)), clsIdx), newCls)
        else pure ()
      else pure ()) := by
  rfl

attribute [irreducible] vbaLinkNewPageGenProg

/-- Return bundle `(targetLocP, targetGOff, newSlot)` from `vbaPrepareInsertSlotGenProg`. -/
structure VBAPreparedSlot where
  /-- Target cubby-local page ID. -/
  targetLocP : ℕ
  /-- Target global page offset. -/
  targetGOff : ℕ
  /-- Intra-page slab slot index. -/
  newSlot : ℕ
deriving Repr, DecidableEq

private word_enc_structure vbaPreparedSlotWords : VBAPreparedSlot where
  targetLocP : wordWords, targetGOff : wordWords, newSlot : wordWords

private word_enc_structure vbaInsertCubbyClassWords : VBACubbyClassInput where
  base : wordWords, offAux : wordWords, regWords : wordWords, offMeta : wordWords,
  w : wordWords, b : wordWords, ell : wordWords, numCubbies : wordWords,
  instIdx : wordWords, maxPages : wordWords, fc : wordWords, c : wordWords

private def VBAPrepareInsertPre (w : ℕ) (d : VBACubbyClassInput) (s : Memory.State) : Prop :=
  d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < d.b ∧ 64 * d.b < w ∧
    d.b ≤ 2 ^ d.ell / 64 ∧ d.instIdx < 3 ∧ d.maxPages + 1 < 2 ^ (64 * d.b) ∧
    (d.numCubbies + 1) * 2 ^ (6 * d.ell) < 2 ^ w ∧ Fits w (d.base + 32) ∧
    packedWords (d.numCubbies * (2 * vbaPLocal d.ell)) (10 * d.ell) w ≤ d.regWords ∧
    packedWords (d.numCubbies * vbaPLocal d.ell) (64 * d.b) w ≤ d.regWords ∧
    Fits w (d.base + d.offAux + 3 * d.regWords) ∧
    Fits w (d.base + d.offMeta +
      (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2) ∧
    d.base + 32 ≤ s.frontier ∧
    d.base + d.offAux + 3 * d.regWords ≤ s.frontier ∧
    d.base + d.offMeta + (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2 ≤
      s.frontier

/-- Reserve the next slab slot `(targetLocP, targetGOff, newSlot)` in class `(d.fc, d.c)`,
allocating and linking a new local/global page when `cnt % cap = 0`. -/
def vbaPrepareInsertSlotGenProg (d : VBACubbyClassInput) : Memory.Prog VBAPreparedSlot := do
  let e10 ← pure (10 * d.ell)
  if e10 < d.w ∧ d.fc < d.numCubbies ∧ 1 ≤ d.c ∧ d.c ≤ d.b / 16 + 1 then
    let sPage ← pure (1 <<< (3 * d.ell))
    let cap ← pure (sPage / (40 * d.c + 6 * d.ell))
    if 0 < cap then
      let offA1 ← pure (d.offAux + d.regWords)
      let clsIdx ← pure (d.fc * (2 * (1 <<< (4 * d.ell))) + 1 + d.c)
      let raw ← readPackedGenProg (((d.base, offA1), (e10, d.w)), clsIdx)
      let cnt ← pure (raw &&& ((1 <<< (6 * d.ell)) - 1))
      let oldTail ← pure ((raw >>> (6 * d.ell)) &&& ((1 <<< (4 * d.ell)) - 1))
      if cnt + 1 < 1 <<< (6 * d.ell) then
        let newSlot ← pure (cnt % cap)
        if newSlot ≠ 0 then
          let newCls ← pure ((cnt + 1) + (oldTail <<< (6 * d.ell)))
          writePackedGenProg ((((d.base, offA1), (e10, d.w)), clsIdx), newCls)
          let offA2 ← pure (d.offAux + 2 * d.regWords)
          let ptrBits ← pure (64 * d.b)
          let gIdx ← pure (d.fc * (1 <<< (4 * d.ell)) + oldTail)
          let gOff ← readPackedGenProg (((d.base, offA2), (ptrBits, d.w)), gIdx)
          pure ⟨oldTail, gOff, newSlot⟩
        else
          let newLocP ← vbaAllocLocalPageGenProg ⟨d.base, offA1, d.ell, d.w, d.numCubbies, d.fc⟩
          let hdrFreeAddr ← pure (d.base + 16 + 2 * d.instIdx)
          let metaAddr ← pure (d.base + d.offMeta)
          let instPageBase ← pure (d.instIdx * d.maxPages)
          let ptrBits ← pure (64 * d.b)
          let newGOff ← vbaAllocGlobalPageGenProg
            ⟨hdrFreeAddr, metaAddr, d.w, sPage, instPageBase, d.maxPages, ptrBits⟩
          vbaLinkNewPageGenProg
            ⟨d.base, d.offAux, d.regWords, d.w, d.b, d.ell, d.numCubbies, d.maxPages,
              d.fc, d.c, cnt, oldTail, newLocP, newGOff⟩
          pure ⟨newLocP, newGOff, 0⟩
      else pure ⟨0, 0, 0⟩
    else pure ⟨0, 0, 0⟩
  else pure ⟨0, 0, 0⟩

private theorem realizesBounded_vbaPrepareInsertSlotGen :
    RealizesBounded .exact vbaPrepareInsertSlotGenProg vbaInsertCubbyClassWords
      vbaPreparedSlotWords VBAPrepareInsertPre (fun _ _ => 0) := by
  unfold vbaPrepareInsertSlotGenProg
  realize [realizesBounded_readPackedGen, realizesBounded_writePackedGen,
    realizesBounded_vbaAllocLocalPageGen, realizesBounded_vbaAllocGlobalPageGen,
    realizesBounded_vbaLinkNewPageGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub, hf32,
      hr1, hr2, hfitA, hfitM, hfr32, hfrA, hfrM⟩ := h
    subst hEq
    obtain ⟨hw2, _, hpg_w, h2pl_w, _, h6ell_w, h2_10_w, hm_lt, hn1, hn2, _⟩ :=
      vbaInsert_bounds hell65 h64e h64b hb_pow hiI hmP hcub hfitM
    simp only [Nat.one_shiftLeft] at *
    have ⟨h1_3, h1_4, h1_6, hw_lt⟩ : 1 ≤ 2 ^ (3 * d.ell) ∧ 1 ≤ 2 ^ (4 * d.ell) ∧
        1 ≤ 2 ^ (6 * d.ell) ∧ d.w < 2 ^ d.w :=
      ⟨Nat.one_le_two_pow, Nat.one_le_two_pow, Nat.one_le_two_pow, Nat.lt_two_pow_self⟩
    have hfit32_raw : d.base + 32 < 2 ^ d.w := hf32
    have hfitA_raw : d.base + d.offAux + 3 * d.regWords < 2 ^ d.w := hfitA
    have hfitM_raw : d.base + d.offMeta +
        (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / d.w + 2 < 2 ^ d.w := hfitM
    have hmeta_lt : d.base + d.offMeta < 2 ^ d.w :=
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 2)).trans_lt hfitM_raw
    have hinst_lt :=
      ((Nat.le_add_right _ _).trans_eq (Nat.succ_mul d.instIdx d.maxPages).symm).trans_lt hm_lt
    have ⟨hfit_a1, hfit_a2⟩ := And.intro (vbaIns_fit_a1 hr1 hfitA) (vbaIns_fit_a2 hr2 hfitA)
    unfold vbaPLocal vbaPageBits at *
    try unfold Fits)
  all_goals try omega
  all_goals first
    | exact (Nat.add_lt_add_right (Nat.and_two_pow_sub_one_lt _ _) 1).trans_le (by omega)
    | (have h10 : 2 ^ (6 * d.ell) + 2 ^ (10 * d.ell) ≤ 2 ^ d.w := by stride_omega
       refine (Nat.add_lt_add ?_ (shiftLeft_lt_two_pow_of_lt (w := 10 * d.ell)
         (Nat.and_two_pow_sub_one_lt _ _) (by omega))).trans_le h10
       omega)
    | (rw [Nat.mul_comm d.fc]
       exact (Nat.mul_add_lt_mul_of_lt_of_lt (by omega : d.fc < d.numCubbies)
         (Nat.and_two_pow_sub_one_lt _ _)).trans (Nat.mul_comm d.numCubbies _ ▸ hn2))
    | exact (vbaAux1_cls_idx_lt (c := d.c) hell65 hb_pow (by omega)
        (vbaCMax_of_le (by omega))).trans hn1
    | exact ⟨d.numCubbies * (2 * 2 ^ (4 * d.ell)), trivial, by omega, by omega,
        vbaAux1_cls_idx_lt (c := d.c) hell65 hb_pow (by omega) (vbaCMax_of_le (by omega)), hfit_a1⟩
    | (refine ⟨d.numCubbies * 2 ^ (4 * d.ell), trivial, by omega, by omega, ?_, hfit_a2⟩
       rw [Nat.mul_comm d.fc]
       exact Nat.mul_add_lt_mul_of_lt_of_lt
         (by omega : d.fc < d.numCubbies) (Nat.and_two_pow_sub_one_lt _ _))
    | (unfold VBAAllocLocalPre
       dsimp only
       exact ⟨rfl, hell65, by omega, hcub, hfit_a1⟩)
    | exact ⟨rfl, hell65, h64e, h64b, hmP, hcub, hr1, hr2, hfitA⟩
    | (unfold VBAAllocGlobalPre
       dsimp only
       refine ⟨rfl, hw2, h64b, ?_, ?_, ?_, fun g hg =>
         vbaPageSlice_fits_frontier (by omega : 0 < d.w) hg (Nat.zero_le _) hfitM_raw ?_⟩
       · unfold Fits
         omega
       · exact lt_of_lt_of_le (by omega : d.base + 16 + 2 * d.instIdx + 1 < s.frontier)
           (le_trans (Memory.frontier_le_clientState _ _) (Memory.frontier_le_clientState _ _))
       · rw [← Nat.succ_mul]
         exact hm_lt
       · exact le_trans hfrM
           (le_trans (Memory.frontier_le_clientState _ _) (Memory.frontier_le_clientState _ _)))

/-- Unfolding equation for `vbaPrepareInsertSlotGenProg`. -/
theorem vbaPrepareInsertSlotGenProg_eq (d : VBACubbyClassInput) :
    vbaPrepareInsertSlotGenProg d = (do
      let e10 ← pure (10 * d.ell)
      if e10 < d.w ∧ d.fc < d.numCubbies ∧ 1 ≤ d.c ∧ d.c ≤ d.b / 16 + 1 then
        let sPage ← pure (1 <<< (3 * d.ell))
        let cap ← pure (sPage / (40 * d.c + 6 * d.ell))
        if 0 < cap then
          let offA1 ← pure (d.offAux + d.regWords)
          let clsIdx ← pure (d.fc * (2 * (1 <<< (4 * d.ell))) + 1 + d.c)
          let raw ← readPackedGenProg (((d.base, offA1), (e10, d.w)), clsIdx)
          let cnt ← pure (raw &&& ((1 <<< (6 * d.ell)) - 1))
          let oldTail ← pure ((raw >>> (6 * d.ell)) &&& ((1 <<< (4 * d.ell)) - 1))
          if cnt + 1 < 1 <<< (6 * d.ell) then
            let newSlot ← pure (cnt % cap)
            if newSlot ≠ 0 then
              let newCls ← pure ((cnt + 1) + (oldTail <<< (6 * d.ell)))
              writePackedGenProg ((((d.base, offA1), (e10, d.w)), clsIdx), newCls)
              let offA2 ← pure (d.offAux + 2 * d.regWords)
              let ptrBits ← pure (64 * d.b)
              let gIdx ← pure (d.fc * (1 <<< (4 * d.ell)) + oldTail)
              let gOff ← readPackedGenProg (((d.base, offA2), (ptrBits, d.w)), gIdx)
              pure ⟨oldTail, gOff, newSlot⟩
            else
              let newLocP ← vbaAllocLocalPageGenProg ⟨d.base, offA1, d.ell, d.w, d.numCubbies, d.fc⟩
              let hdrFreeAddr ← pure (d.base + 16 + 2 * d.instIdx)
              let metaAddr ← pure (d.base + d.offMeta)
              let instPageBase ← pure (d.instIdx * d.maxPages)
              let ptrBits ← pure (64 * d.b)
              let newGOff ← vbaAllocGlobalPageGenProg
                ⟨hdrFreeAddr, metaAddr, d.w, sPage, instPageBase, d.maxPages, ptrBits⟩
              vbaLinkNewPageGenProg
                ⟨d.base, d.offAux, d.regWords, d.w, d.b, d.ell, d.numCubbies, d.maxPages,
                  d.fc, d.c, cnt, oldTail, newLocP, newGOff⟩
              pure ⟨newLocP, newGOff, 0⟩
          else pure ⟨0, 0, 0⟩
        else pure ⟨0, 0, 0⟩
      else pure ⟨0, 0, 0⟩) := by
  rfl

attribute [irreducible] vbaPrepareInsertSlotGenProg

/-- Input record for `vbaCommitSlabGenProg`. -/
structure VBACommitInput where
  /-- Base word address of the data structure. -/
  base : ℕ
  /-- Word offset of the `VarBitArray` auxiliary directory regions. -/
  offAux : ℕ
  /-- Absolute base address `base + offMeta` of the `SlotMeta` page pool. -/
  metaAddr : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Four-Russians parameter `b`. -/
  b : ℕ
  /-- Scale exponent `ell`. -/
  ell : ℕ
  /-- Global page base `instIdx * maxPages`. -/
  instPageBase : ℕ
  /-- Global page budget per `VarBitArray` instance. -/
  maxPages : ℕ
  /-- Global sub-chunk index `sc`. -/
  sc : ℕ
  /-- Cubby-local sub-chunk index `sc % scPerC`. -/
  locSc : ℕ
  /-- Target size class `c ≥ 1`. -/
  c : ℕ
  /-- Intra-page slab index `newSlot`. -/
  newSlot : ℕ
  /-- Packed unary delimiter bits. -/
  delimNew : ℕ
  /-- Packed nibble data bits. -/
  dataNew : ℕ
  /-- Target cubby-local page ID `targetLocP`. -/
  targetLocP : ℕ
  /-- Target global page offset `targetGOff`. -/
  targetGOff : ℕ
deriving Repr, DecidableEq

private word_enc_structure vbaCommitWords : VBACommitInput where
  base : wordWords, offAux : wordWords, metaAddr : wordWords, w : wordWords, b : wordWords,
  ell : wordWords, instPageBase : wordWords, maxPages : wordWords, sc : wordWords,
  locSc : wordWords, c : wordWords, newSlot : wordWords, delimNew : wordWords,
  dataNew : wordWords, targetLocP : wordWords, targetGOff : wordWords

private def VBACommitPre (w : ℕ) (d : VBACommitInput) (s : Memory.State) : Prop :=
  ∃ N, d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < d.b ∧ 64 * d.b < w ∧
    d.b ≤ 2 ^ d.ell / 64 ∧ 2 ^ (6 * d.ell) < 2 ^ w ∧
    d.sc < N ∧ Fits w (d.base + d.offAux + packedWords N (8 * d.ell) w) ∧
    Fits w (d.instPageBase + d.maxPages) ∧
    ∀ g < d.maxPages, ∀ bOff ≤ vbaPageBits d.ell,
      Fits w (pageSliceWordOff w (vbaPageBits d.ell) (d.instPageBase + g) bOff) ∧
      d.metaAddr + pageSliceWordOff w (vbaPageBits d.ell) (d.instPageBase + g) bOff + 1 < s.frontier

/-- Write the packed `(d.delimNew, d.dataNew, d.locSc)` slab and update the sub-chunk directory
header at `d.sc`. -/
def vbaCommitSlabGenProg (d : VBACommitInput) : Memory.Prog Unit := do
  let e8 ← pure (8 * d.ell)
  if e8 < d.w ∧ 1 ≤ d.c ∧ d.c ≤ d.b / 16 + 1 then
    let sPage ← pure (1 <<< (3 * d.ell))
    if d.locSc < 1 <<< (6 * d.ell) ∧ d.targetLocP < 1 <<< (4 * d.ell) ∧
        d.targetGOff < d.maxPages ∧ d.newSlot < sPage then
      let slabW ← pure (40 * d.c + 6 * d.ell)
      let bitOff ← pure (d.newSlot * slabW)
      if bitOff + slabW ≤ sPage then
        let newSlab ← pure
          ((d.delimNew &&& ((1 <<< (8 * d.c)) - 1)) +
            (((d.dataNew &&& ((1 <<< (32 * d.c)) - 1)) <<< (8 * d.c)) +
              (d.locSc <<< (40 * d.c))))
        let gPage ← pure (d.instPageBase + d.targetGOff)
        writePageSliceGenProg (⟨d.metaAddr, d.w, sPage, gPage, bitOff, slabW⟩, newSlab)
        let newHdr ← pure (d.c + ((d.targetLocP <<< d.ell) + (d.newSlot <<< (5 * d.ell))))
        writePackedGenProg ((((d.base, d.offAux), (e8, d.w)), d.sc), newHdr)
      else pure ()
    else pure ()
  else pure ()

private theorem realizesBounded_vbaCommitSlabGen :
    RealizesBounded .exact vbaCommitSlabGenProg vbaCommitWords
      (WordEncoding.encode (α := Unit)) VBACommitPre (fun _ _ => 0) := by
  unfold vbaCommitSlabGenProg
  realize [realizesBounded_writePageSliceGen, realizesBounded_writePackedGen]
  all_goals (
    clear hmem hwords
    obtain ⟨N, hEq, hell65, h64e, h64b, hb_pow, h6ell_w, hsc_N, hfit0, hfitPg, hfitM⟩ := h
    subst hEq
    simp only [Nat.one_shiftLeft] at *
    have h1_3 : 1 ≤ 2 ^ (3 * d.ell) := Nat.one_le_two_pow
    have h1_4 : 1 ≤ 2 ^ (4 * d.ell) := Nat.one_le_two_pow
    have h1_6 : 1 ≤ 2 ^ (6 * d.ell) := Nat.one_le_two_pow
    have h1_8c : 1 ≤ 2 ^ (8 * d.c) := Nat.one_le_two_pow
    have h1_32c : 1 ≤ 2 ^ (32 * d.c) := Nat.one_le_two_pow
    have hpg_w : 2 ^ (3 * d.ell) < 2 ^ d.w := by stride_omega
    have h4_w : 2 ^ (4 * d.ell) < 2 ^ d.w := by stride_omega
    have hw_lt : d.w < 2 ^ d.w := Nat.lt_two_pow_self
    have hfitPg_raw : d.instPageBase + d.maxPages < 2 ^ d.w := hfitPg
    try unfold Fits)
  all_goals try omega
  all_goals first
    | (have hmul_lt := vbaSlotInP_mul_le hell65 hb_pow h6ell_w (c := d.c) (slotInP := d.newSlot)
         (vbaCMax_of_le (by omega))
         (by
           unfold vbaPageBits
           omega)
       have hcb := vbaCommit_arith hell65 h64e h64b hb_pow h6ell_w (by omega) (by omega)
         (by omega) (by omega) (by omega) hmul_lt (delimNew := d.delimNew) (dataNew := d.dataNew)
       omega)
    | (unfold PageSlicePre
       dsimp only
       have hmul_lt := vbaSlotInP_mul_le hell65 hb_pow h6ell_w (c := d.c) (slotInP := d.newSlot)
         (vbaCMax_of_le (by omega))
         (by
           unfold vbaPageBits
           omega)
       have hcb := vbaCommit_arith hell65 h64e h64b hb_pow h6ell_w (by omega) (by omega)
         (by omega) (by omega) (by omega) hmul_lt (delimNew := d.delimNew) (dataNew := d.dataNew)
       have hle : d.newSlot * (40 * d.c + 6 * d.ell) ≤ vbaPageBits d.ell := by
         unfold vbaPageBits
         exact (Nat.le_add_right _ _).trans (Nat.le_of_not_lt hc)
       obtain ⟨hf, hfr⟩ := hfitM d.targetGOff (by omega) (d.newSlot * (40 * d.c + 6 * d.ell)) hle
       unfold vbaPageBits at hf hfr
       exact ⟨rfl, by omega, by omega, hf, hfr⟩)
    | exact ⟨N, trivial, by omega, by omega, hsc_N, hfit0⟩

/-- Unfolding equation for `vbaCommitSlabGenProg`. -/
theorem vbaCommitSlabGenProg_eq (d : VBACommitInput) :
    vbaCommitSlabGenProg d = (do
      let e8 ← pure (8 * d.ell)
      if e8 < d.w ∧ 1 ≤ d.c ∧ d.c ≤ d.b / 16 + 1 then
        let sPage ← pure (1 <<< (3 * d.ell))
        if d.locSc < 1 <<< (6 * d.ell) ∧ d.targetLocP < 1 <<< (4 * d.ell) ∧
            d.targetGOff < d.maxPages ∧ d.newSlot < sPage then
          let slabW ← pure (40 * d.c + 6 * d.ell)
          let bitOff ← pure (d.newSlot * slabW)
          if bitOff + slabW ≤ sPage then
            let newSlab ← pure
              ((d.delimNew &&& ((1 <<< (8 * d.c)) - 1)) +
                (((d.dataNew &&& ((1 <<< (32 * d.c)) - 1)) <<< (8 * d.c)) +
                  (d.locSc <<< (40 * d.c))))
            let gPage ← pure (d.instPageBase + d.targetGOff)
            writePageSliceGenProg (⟨d.metaAddr, d.w, sPage, gPage, bitOff, slabW⟩, newSlab)
            let newHdr ← pure (d.c + ((d.targetLocP <<< d.ell) + (d.newSlot <<< (5 * d.ell))))
            writePackedGenProg ((((d.base, d.offAux), (e8, d.w)), d.sc), newHdr)
          else pure ()
        else pure ()
      else pure ()) := by
  rfl

attribute [irreducible] vbaCommitSlabGenProg

/-- Input record for `vbaInsertCoreGenProg`. -/
structure VBAInsertInput where
  /-- Base word address of the data structure. -/
  base : ℕ
  /-- Word offset of the `VarBitArray` auxiliary directory regions. -/
  offAux : ℕ
  /-- Words per auxiliary region. -/
  regWords : ℕ
  /-- Word offset of the global `SlotMeta` page pool. -/
  offMeta : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Four-Russians parameter `b`. -/
  b : ℕ
  /-- Sub-chunk entry count `G`. -/
  G : ℕ
  /-- Scale exponent `ell`. -/
  ell : ℕ
  /-- Total number of cubbies. -/
  numCubbies : ℕ
  /-- `VarBitArray` instance index (`< 3`). -/
  instIdx : ℕ
  /-- Global page budget per `VarBitArray` instance. -/
  maxPages : ℕ
  /-- Global sub-chunk index `sc`. -/
  sc : ℕ
  /-- New target size class `cNew` (`0` if all-zero sub-chunk). -/
  cNew : ℕ
  /-- Packed unary delimiter bits. -/
  delimNew : ℕ
  /-- Packed nibble data bits. -/
  dataNew : ℕ
deriving Repr, DecidableEq

/-- Explicit `15`-word register encoding of `VBAInsertInput`. -/
word_enc_structure vbaInsertWords : VBAInsertInput where
  base : wordWords, offAux : wordWords, regWords : wordWords, offMeta : wordWords,
  w : wordWords, b : wordWords, G : wordWords, ell : wordWords, numCubbies : wordWords,
  instIdx : wordWords, maxPages : wordWords, sc : wordWords, cNew : wordWords,
  delimNew : wordWords, dataNew : wordWords

/-- Frontier-bounded safety domain for `vbaInsertCoreGenProg`. -/
@[expose] def VBAInsertPre (w : ℕ) (d : VBAInsertInput) (s : Memory.State) : Prop :=
  d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < d.b ∧ 64 * d.b < w ∧
    d.b ≤ 2 ^ d.ell / 64 ∧ d.instIdx < 3 ∧ d.maxPages + 1 < 2 ^ (64 * d.b) ∧
    (d.numCubbies + 1) * 2 ^ (6 * d.ell) < 2 ^ w ∧ Fits w (d.base + 32) ∧
    packedWords (d.numCubbies * (2 ^ (6 * d.ell) / d.G)) (8 * d.ell) w ≤ d.regWords ∧
    packedWords (d.numCubbies * (2 * vbaPLocal d.ell)) (10 * d.ell) w ≤ d.regWords ∧
    packedWords (d.numCubbies * vbaPLocal d.ell) (64 * d.b) w ≤ d.regWords ∧
    Fits w (d.base + d.offAux + 3 * d.regWords) ∧
    Fits w (d.base + d.offMeta +
      (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2) ∧
    d.base + 32 ≤ s.frontier ∧
    d.base + d.offAux + 3 * d.regWords ≤ s.frontier ∧
    d.base + d.offMeta + (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2 ≤
      s.frontier

/-- Insert sub-chunk `d.sc` with `(d.delimNew, d.dataNew)` into target size class `d.cNew`. -/
def vbaInsertCoreGenProg (d : VBAInsertInput) : Memory.Prog Unit := do
  if d.cNew = 0 then
    pure ()
  else
    let e6 ← pure (6 * d.ell)
    if d.cNew ≤ d.b / 16 + 1 ∧ e6 < d.w ∧ 0 < d.G then
      let scPerC ← pure ((1 <<< e6) / d.G)
      if 0 < scPerC ∧ d.sc < d.numCubbies * scPerC then
        let fc ← pure (d.sc / scPerC)
        let locSc ← pure (d.sc % scPerC)
        let prep ← vbaPrepareInsertSlotGenProg
          ⟨d.base, d.offAux, d.regWords, d.offMeta, d.w, d.b, d.ell,
            d.numCubbies, d.instIdx, d.maxPages, fc, d.cNew⟩
        let metaAddr ← pure (d.base + d.offMeta)
        let instPageBase ← pure (d.instIdx * d.maxPages)
        vbaCommitSlabGenProg
          ⟨d.base, d.offAux, metaAddr, d.w, d.b, d.ell,
            instPageBase, d.maxPages, d.sc, locSc, d.cNew, prep.newSlot,
            d.delimNew, d.dataNew, prep.targetLocP, prep.targetGOff⟩
      else pure ()
    else pure ()

/-- Uniform width-free `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`vbaInsertCoreGenProg`. -/
theorem realizesBounded_vbaInsertCoreGen :
    RealizesBounded .exact vbaInsertCoreGenProg vbaInsertWords (WordEncoding.encode (α := Unit))
      VBAInsertPre (fun _ _ => 0) := by
  unfold vbaInsertCoreGenProg
  realize [realizesBounded_vbaPrepareInsertSlotGen, realizesBounded_vbaCommitSlabGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub, hf32,
      hr0, hr1, hr2, hfitA, hfitM, hfr32, hfrA, hfrM⟩ := h
    subst hEq
    obtain ⟨_, _, _, _, _, h6ell_w, _, hm_lt, _, _, _⟩ :=
      vbaInsert_bounds hell65 h64e h64b hb_pow hiI hmP hcub hfitM
    try simp only [Nat.one_shiftLeft] at *
    have hnSc := vbaNumSc_lt_two_pow_w (G := d.G) hcub
    have hw_lt : d.w < 2 ^ d.w := Nat.lt_two_pow_self
    have h1_6 : 1 ≤ 2 ^ (6 * d.ell) := Nat.one_le_two_pow
    have hfitM_raw : d.base + d.offMeta +
        (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / d.w + 2 < 2 ^ d.w := hfitM
    have hfit_a0 : Fits d.w (d.base + d.offAux +
        packedWords (d.numCubbies * (2 ^ (6 * d.ell) / d.G)) (8 * d.ell) d.w) := by fits
    have hmeta_lt : d.base + d.offMeta < 2 ^ d.w :=
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 2)).trans_lt hfitM_raw
    have hinst_lt : d.instIdx * d.maxPages < 2 ^ d.w := by
      rw [Nat.succ_mul] at hm_lt
      omega
    try unfold Fits)
  all_goals try omega
  all_goals first
    | exact ⟨rfl, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub, hf32, hr1, hr2, hfitA, hfitM,
        hfr32, hfrA, hfrM⟩
    | (unfold VBACommitPre
       dsimp only
       unfold vbaPageBits at *
       refine ⟨d.numCubbies * (2 ^ (6 * d.ell) / d.G), rfl, hell65, h64e, h64b, hb_pow, h6ell_w,
         by omega, hfit_a0, ?_, fun g hg bOff hbOff =>
         vbaPageSlice_fits_frontier (by omega) hg hbOff hfitM_raw
           (le_trans hfrM (Memory.frontier_le_clientState _ _))⟩
       rw [← Nat.succ_mul]
       exact hm_lt)

/-- Unfolding equation for `vbaInsertCoreGenProg`. -/
theorem vbaInsertCoreGenProg_eq (d : VBAInsertInput) :
    vbaInsertCoreGenProg d = (do
      if d.cNew = 0 then
        pure ()
      else
        let e6 ← pure (6 * d.ell)
        if d.cNew ≤ d.b / 16 + 1 ∧ e6 < d.w ∧ 0 < d.G then
          let scPerC ← pure ((1 <<< e6) / d.G)
          if 0 < scPerC ∧ d.sc < d.numCubbies * scPerC then
            let fc ← pure (d.sc / scPerC)
            let locSc ← pure (d.sc % scPerC)
            let prep ← vbaPrepareInsertSlotGenProg
              ⟨d.base, d.offAux, d.regWords, d.offMeta, d.w, d.b, d.ell,
                d.numCubbies, d.instIdx, d.maxPages, fc, d.cNew⟩
            let metaAddr ← pure (d.base + d.offMeta)
            let instPageBase ← pure (d.instIdx * d.maxPages)
            vbaCommitSlabGenProg
              ⟨d.base, d.offAux, metaAddr, d.w, d.b, d.ell,
                instPageBase, d.maxPages, d.sc, locSc, d.cNew, prep.newSlot,
                d.delimNew, d.dataNew, prep.targetLocP, prep.targetGOff⟩
          else pure ()
        else pure ()) := by
  rfl

attribute [irreducible] vbaInsertCoreGenProg

/-! ## Section 4: Top-Level `vbaWriteGenProg` and Non-Vacuous Concrete Witness -/

/-- Input record for `vbaWriteGenProg`. -/
structure VBAWriteInput where
  /-- Dynamic `VarBitArray` parameter bundle. -/
  vp : VBAParams
  /-- Global logical entry index `idx < vbaNumSc vp * vp.G`. -/
  idx : ℕ
  /-- New entry value to store at `idx`. -/
  newVal : ℕ
deriving Repr, DecidableEq

/-- Explicit `18`-word register encoding of `VBAWriteInput`. -/
word_enc_structure vbaWriteWords : VBAWriteInput where
  vp : vbaParamsWords, idx : wordWords, newVal : wordWords

/-- Frontier-bounded safety domain for `vbaWriteGenProg`. -/
@[expose] def VBAWritePre (w : ℕ) (d : VBAWriteInput) (s : Memory.State) : Prop :=
  VBAPre w d.vp s ∧ Fits w (d.vp.frp.base + 32) ∧ d.vp.frp.base + 32 ≤ s.frontier

/-- Swap-compacted Word-RAM dynamic `VarBitArray` write subroutine updating entry `d.idx` of
`d.vp` to `d.newVal` via sub-chunk splicing, size-class removal, and size-class insertion. -/
def vbaWriteGenProg (d : VBAWriteInput) : Memory.Prog Unit := do
  let vp := d.vp
  if 0 < vp.G then
    let sc ← pure (d.idx / vp.G)
    let inSc ← pure (d.idx % vp.G)
    let words ← vbaReadSubChunkWordsGenProg (vp, sc)
    let (delimOld, dataOld) := words
    let wordsNew ← spliceSubChunkGenProg ⟨⟨vp.frp, delimOld, dataOld, inSc⟩, d.newVal⟩
    let (delimNew, dataNew) := wordsNew
    let cNew ← vbaSubChunkClassGenProg ⟨vp.frp, vp.G, delimNew, dataNew⟩
    vbaRemoveCoreGenProg
      ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.G, vp.ell,
        vp.numCubbies, vp.instIdx, vp.maxPages, sc⟩
    vbaInsertCoreGenProg
      ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.G, vp.ell,
        vp.numCubbies, vp.instIdx, vp.maxPages, sc, cNew, delimNew, dataNew⟩
  else pure ()

/-- Uniform width-free `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`vbaWriteGenProg`. -/
theorem realizesBounded_vbaWriteGen :
    RealizesBounded .exact vbaWriteGenProg vbaWriteWords (WordEncoding.encode (α := Unit))
      VBAWritePre (fun _ _ => 0) := by
  unfold vbaWriteGenProg
  realize [realizesBounded_vbaReadSubChunkWordsGen, realizesBounded_spliceSubChunkGen,
    realizesBounded_vbaSubChunkClassGen, realizesBounded_vbaRemoveCoreGen,
    realizesBounded_vbaInsertCoreGen]
  all_goals (
    have hidx_w : Fits w d.idx := hwords 16
    clear hmem hwords
    obtain ⟨hpre, hf32, hfr32⟩ := h
    obtain ⟨henv, hv, hfrA, hfrM⟩ := hpre
    have hEq := henv.w_eq
    have hg2 := henv.G_ge
    subst hEq
    try unfold Fits at hidx_w ⊢)
  all_goals first
    | omega
    | exact ⟨henv, hv, hfrA, hfrM⟩
    | exact frTablesValid_mono hv (Memory.frontier_le_clientState _ _)
    | exact frTablesValid_mono
        (frTablesValid_mono hv (Memory.frontier_le_clientState _ _))
        (Memory.frontier_le_clientState _ _)
    | refine ⟨rfl, henv.ell_ge, henv.ell_mul_lt_b, henv.ptrBits_lt_w, henv.b_le_pow_div,
        henv.instIdx_lt, henv.maxPages_succ_lt, henv.cubby_mul_lt_w, hf32,
        henv.dir_le_reg, henv.aux1_le_reg, henv.pgoff_le_reg, henv.fits_aux, henv.fits_meta,
        ?_, ?_, ?_⟩
  all_goals
    iterate 4
      try refine le_trans ?_ (Memory.frontier_le_clientState _ _)
    first | exact hfr32 | exact hfrA | exact hfrM

/-- Unfolding equation for `vbaWriteGenProg`. -/
theorem vbaWriteGenProg_eq (d : VBAWriteInput) :
    vbaWriteGenProg d = (do
      let vp := d.vp
      if 0 < vp.G then
        let sc ← pure (d.idx / vp.G)
        let inSc ← pure (d.idx % vp.G)
        let words ← vbaReadSubChunkWordsGenProg (vp, sc)
        let (delimOld, dataOld) := words
        let wordsNew ← spliceSubChunkGenProg ⟨⟨vp.frp, delimOld, dataOld, inSc⟩, d.newVal⟩
        let (delimNew, dataNew) := wordsNew
        let cNew ← vbaSubChunkClassGenProg ⟨vp.frp, vp.G, delimNew, dataNew⟩
        vbaRemoveCoreGenProg
          ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.G, vp.ell,
            vp.numCubbies, vp.instIdx, vp.maxPages, sc⟩
        vbaInsertCoreGenProg
          ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.G, vp.ell,
            vp.numCubbies, vp.instIdx, vp.maxPages, sc, cNew, delimNew, dataNew⟩
      else pure ()) := by
  rfl

attribute [irreducible] vbaWriteGenProg

/-! ## Section 5: Non-Vacuous Concrete Witness -/

private example : ∃ (d : VBAWriteInput) (s : Memory.State),
    VBAWritePre 266369 d s ∧ Memory.WellFormed 266369 s ∧
    RealizesBounded .exact vbaWriteGenProg vbaWriteWords (WordEncoding.encode (α := Unit))
      VBAWritePre (fun _ _ => 0) := by
  obtain ⟨vp, s, hpre, hwf, h32_aux⟩ := VBAPre.exists_witness
  have hf32 : Fits 266369 (vp.frp.base + 32) := by fits [hpre.1.fits_aux]
  have hfr32 : vp.frp.base + 32 ≤ s.frontier := by
    have hfrA := hpre.2.2.1
    omega
  exact ⟨⟨vp, 0, 0⟩, s, ⟨hpre, hf32, hfr32⟩, hwf, realizesBounded_vbaWriteGen⟩

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
end
