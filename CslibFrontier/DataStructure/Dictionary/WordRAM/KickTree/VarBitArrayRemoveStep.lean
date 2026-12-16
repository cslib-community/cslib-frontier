/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayWriteBase
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Tactic.Ring

/-!
# Frame Preservation and Stage Specifications for Dynamic `VarBitArray` Removal

Develops the word- and bit-level framing infrastructure (`VBADisjoint`, `vbaOwnedWords`,
`VBAModifiesOnly`, `VBAWriteCtx`) and `Memory.FramedTriple` correctness-and-cost specifications for
the global/local page-recycling leaves and swap-compact removal subroutines defined in
`VarBitArrayWriteBase` toward `#5186`.

## Main definitions

* `VBADisjoint`: non-overlap between header words (`[base, base + 32)`), the three `AuxRegion`s,
  and the paged `SlotMeta` region.
* `vbaOwnedWords`: set of machine words owned by a dynamic `VarBitArray` instance `vp`.
* `VBAModifiesOnly`: frontier-invariant word- and bit-level frame predicate over `vbaOwnedWords`
  and `vp`'s `[instIdx * maxPages, (instIdx + 1) * maxPages)` `SlotMeta` bit slice.
* `VBAWriteCtx`: combined `VBAEnv`, `VBADisjoint`, and frontier safety envelope.

## Main results

* `VBAModifiesOnly.refl`, `VBAModifiesOnly.trans`, `VBAWriteCtx.of_mod`: frame composition.
* `vba_readPacked_of_write_hdr`, `vba_readSlice_of_write_hdr`, `vba_hdr_of_write_aux`,
  `vba_readPacked_diff_aux`, `mul_add_ne_of_lt`, `vba_aux1_of_write_scDir`,
  `vba_pageGOff_of_write_scDir`, `vba_scDir_of_write_aux1`, `vba_scDir_of_write_aux2`,
  `vba_readSlice_of_write_aux`, `vba_hdr_of_write_slice`, `vba_readPacked_of_write_slice`,
  `vba_readSlice_diff_page`: disjoint-region read/write non-interference across header,
  `AuxRegion`s, and `SlotMeta`.
* `poolInv_head_le`, `pred_div_eq_ceil_div_sub_one`, `ceil_div_pred_of_mod_ne_zero`,
  `ceil_div_pred_of_mod_eq_zero`, `ceil_div_succ_of_mod_ne_zero`,
  `ceil_div_succ_of_mod_eq_zero`, `scDir_pack_decode`: pool, ceiling-division, and directory
  pack/decode lemmas.
* `vbaFreeGlobalPageGenProg_framedTriple`, `vbaRecycleTailLocalGenProg_framedTriple`,
  `vbaReadTailInfoGenProg_framedTriple`, `vbaSwapAndClearScGenProg_framedTriple`:
  `Memory.FramedTriple` stage specifications over `vbaOwnedWords vp` (and `∅` for pure reads).

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, Sections 4.1–4.2 and 5.1, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory Finset
open Cslib.DataStructure.Dictionary.KickTree BitPackedArray FourRussians IntrusiveDListPool

/-! ## Section 1: Disjoint Footprint, `VBAModifiesOnly`, and `VBAWriteCtx` -/

/-- Non-overlap invariant among header words (`[base, base + 32)`), the three `AuxRegion`s
(`offAux`), and the paged `SlotMeta` region (`offMeta`). -/
@[expose] def VBADisjoint (w : ℕ) (vp : VBAParams) : Prop :=
  32 ≤ vp.offAux ∧
    32 ≤ vp.offMeta ∧
    (vp.offAux + 3 * vp.regWords ≤ vp.offMeta ∨
      vp.offMeta + (((vp.instIdx + 1) * vp.maxPages) * vbaPageBits vp.ell) / w + 2 ≤
        vp.offAux)

/-- Set of machine words owned by dynamic `VarBitArray` instance `vp`: per-instance global
freelist header `[base + 16 + 2 * instIdx, base + 18 + 2 * instIdx)`, three `AuxRegion`s
`[base + offAux, base + offAux + 3 * regWords)`, and the `SlotMeta` prefix up through instance
`vp.instIdx`. -/
@[expose] def vbaOwnedWords (vp : VBAParams) : Set ℕ :=
  Set.Ico (vp.frp.base + 16 + 2 * vp.instIdx) (vp.frp.base + 18 + 2 * vp.instIdx) ∪
    Set.Ico (vp.frp.base + vp.offAux) (vp.frp.base + vp.offAux + 3 * vp.regWords) ∪
    Set.Ico (vp.frp.base + vp.offMeta)
      (vp.frp.base + vp.offMeta +
        (((vp.instIdx + 1) * vp.maxPages) * vbaPageBits vp.ell) / vp.frp.w + 2)

/-- Frontier-invariant word- and bit-level frame predicate for dynamic `VarBitArray` updates on
`vp`: all words outside `vbaOwnedWords vp` and all `SlotMeta` bits outside instance `vp.instIdx`
(and outside `AuxRegion`s) are preserved. -/
@[expose] def VBAModifiesOnly (vp : VBAParams) (s s' : Memory.State) : Prop :=
  s'.frontier = s.frontier ∧
  (∀ a, a ∉ vbaOwnedWords vp → s'.mem a = s.mem a) ∧
  (∀ p, ¬(vp.instIdx * vp.maxPages * vbaPageBits vp.ell ≤ p ∧
      p < (vp.instIdx + 1) * vp.maxPages * vbaPageBits vp.ell) →
    ¬(vp.frp.base + vp.offAux ≤ vp.frp.base + vp.offMeta + p / vp.frp.w ∧
      vp.frp.base + vp.offMeta + p / vp.frp.w < vp.frp.base + vp.offAux + 3 * vp.regWords) →
    (s'.mem (vp.frp.base + vp.offMeta + p / vp.frp.w)).testBit (p % vp.frp.w) =
      (s.mem (vp.frp.base + vp.offMeta + p / vp.frp.w)).testBit (p % vp.frp.w))

/-- Combined `VBAEnv`, `VBADisjoint`, and frontier safety envelope for `VarBitArray` updates. -/
structure VBAWriteCtx (w : ℕ) (vp : VBAParams) (frontier : ℕ) : Prop where
  /-- Embedded Four-Russians and `VarBitArray` parameter envelope. -/
  env : VBAEnv w vp
  /-- Non-overlap among header words, `AuxRegion`s, and `SlotMeta`. -/
  disj : VBADisjoint w vp
  /-- Header words `[base, base + 32)` lie below `frontier`. -/
  haH : vp.frp.base + 32 ≤ frontier
  /-- The three `AuxRegion`s lie below `frontier`. -/
  haA : vp.frp.base + vp.offAux + 3 * vp.regWords ≤ frontier
  /-- Instance's `SlotMeta` slice lies below `frontier`. -/
  haM : vp.frp.base + vp.offMeta +
    (((vp.instIdx + 1) * vp.maxPages) * vbaPageBits vp.ell) / w + 2 ≤ frontier

/-- Reflexivity of `VBAModifiesOnly`. -/
theorem VBAModifiesOnly.refl (vp : VBAParams) (s : Memory.State) :
    VBAModifiesOnly vp s s :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Transitivity of `VBAModifiesOnly`. -/
theorem VBAModifiesOnly.trans {vp : VBAParams} {s₁ s₂ s₃ : Memory.State}
    (h12 : VBAModifiesOnly vp s₁ s₂) (h23 : VBAModifiesOnly vp s₂ s₃) :
    VBAModifiesOnly vp s₁ s₃ :=
  ⟨h23.1.trans h12.1,
    fun a ha => (h23.2.1 a ha).trans (h12.2.1 a ha),
    fun p hp hna => (h23.2.2 p hp hna).trans (h12.2.2 p hp hna)⟩

/-- Transport `VBAWriteCtx` across a `VBAModifiesOnly` transition. -/
theorem VBAWriteCtx.of_mod {w : ℕ} {vp : VBAParams} {s s₁ : Memory.State}
    (hctx : VBAWriteCtx w vp s.frontier) (hmod : VBAModifiesOnly vp s s₁) :
    VBAWriteCtx w vp s₁.frontier :=
  hmod.1.symm ▸ hctx

private theorem vba_hdr_mem_owned {vp : VBAParams} {off : ℕ} (hoff : off < 2) :
    vp.frp.base + 16 + 2 * vp.instIdx + off ∈ vbaOwnedWords vp :=
  Set.mem_union_left _ (Set.mem_union_left _ ⟨by omega, by omega⟩)

private theorem vba_aux_subset_owned {vp : VBAParams} {r N k : ℕ} (hr : r ≤ 2)
    (hpw : packedWords N k vp.frp.w ≤ vp.regWords) :
    Set.Ico (vp.frp.base + vp.offAux + r * vp.regWords)
        (vp.frp.base + vp.offAux + r * vp.regWords + packedWords N k vp.frp.w) ⊆
      vbaOwnedWords vp := by
  intro a ⟨hlo, hhi⟩
  have hle : r * vp.regWords + vp.regWords ≤ 3 * vp.regWords := by
    calc r * vp.regWords + vp.regWords = (r + 1) * vp.regWords := by ring
      _ ≤ 3 * vp.regWords := Nat.mul_le_mul_right _ (by omega)
  exact Set.mem_union_left _ (Set.mem_union_right _ ⟨by omega, by omega⟩)

private theorem vba_meta_subset_owned {vp : VBAParams} (hw : 0 < vp.frp.w) {gOff bitOff : ℕ}
    (hg : gOff < vp.maxPages) (hb : bitOff ≤ vbaPageBits vp.ell) :
    let wOff := pageSliceWordOff vp.frp.w (vbaPageBits vp.ell)
      (vp.instIdx * vp.maxPages + gOff) bitOff
    Set.Ico (vp.frp.base + vp.offMeta + wOff) (vp.frp.base + vp.offMeta + wOff + 2) ⊆
      vbaOwnedWords vp := by
  intro wOff a ⟨hlo, hhi⟩
  have hdiv := pageSliceWordOff_page_le hw (instIdx := vp.instIdx) hg hb
  exact Set.mem_union_right _ ⟨by omega, by omega⟩

private theorem VBAModifiesOnly.of_write_hdr {vp : VBAParams} {s : Memory.State}
    (hdisj : VBADisjoint vp.frp.w vp) (hiI : vp.instIdx < 3) {off val : ℕ} (hoff : off < 2) :
    VBAModifiesOnly vp s
      { mem := Function.update s.mem (vp.frp.base + 16 + 2 * vp.instIdx + off) val
        frontier := s.frontier } := by
  refine ⟨rfl,
    fun a ha => Function.update_of_ne (fun heq => ha (by
      rw [heq]
      exact vba_hdr_mem_owned hoff)) _ _,
    fun p _ _ => ?_⟩
  have h32 := hdisj.2.1
  have hne : vp.frp.base + vp.offMeta + p / vp.frp.w ≠
      vp.frp.base + 16 + 2 * vp.instIdx + off := by
    have := Nat.zero_le (p / vp.frp.w)
    omega
  dsimp only
  rw [Function.update_of_ne hne]

private theorem VBAModifiesOnly.of_writePacked_aux {vp : VBAParams} {s : Memory.State}
    (hw : 0 < vp.frp.w) {r N k idx val : ℕ} (hr : r ≤ 2) (hidx : idx < N)
    (hpw : packedWords N k vp.frp.w ≤ vp.regWords) :
    VBAModifiesOnly vp s
      { mem := writePacked (vp.frp.base + vp.offAux + r * vp.regWords) k vp.frp.w s.mem idx val
        frontier := s.frontier } := by
  have hle : r * vp.regWords + vp.regWords ≤ 3 * vp.regWords := by
    calc r * vp.regWords + vp.regWords = (r + 1) * vp.regWords := by ring
      _ ≤ 3 * vp.regWords := Nat.mul_le_mul_right _ (by omega)
  have hsub : ∀ a, vp.frp.base + vp.offAux + r * vp.regWords ≤ a ∧
      a < vp.frp.base + vp.offAux + r * vp.regWords + packedWords N k vp.frp.w →
      vp.frp.base + vp.offAux ≤ a ∧ a < vp.frp.base + vp.offAux + 3 * vp.regWords :=
    fun a ⟨hlo, hhi⟩ => ⟨by omega, by omega⟩
  refine ⟨rfl,
    fun a ha => writePacked_outside hw s.mem hidx val
      (fun hin => ha (Set.mem_union_left _ (Set.mem_union_right _ (hsub a hin)))),
    fun p _ hna => congrArg (·.testBit (p % vp.frp.w))
      (writePacked_outside hw s.mem hidx val (fun hin => hna (hsub _ hin)))⟩

private theorem VBAModifiesOnly.of_writePageSlice {vp : VBAParams} {s : Memory.State}
    (hw2 : 2 ≤ vp.frp.w) {gOff bitOff len val : ℕ} (hg : gOff < vp.maxPages)
    (hbEnd : bitOff + len ≤ vbaPageBits vp.ell) :
    let wOff := pageSliceWordOff vp.frp.w (vbaPageBits vp.ell)
      (vp.instIdx * vp.maxPages + gOff) bitOff
    let bOff := pageSliceBitOff vp.frp.w (vbaPageBits vp.ell)
      (vp.instIdx * vp.maxPages + gOff) bitOff
    VBAModifiesOnly vp s
      { mem := writeBitSlice (vp.frp.base + vp.offMeta) wOff bOff len vp.frp.w s.mem val
        frontier := s.frontier } := by
  intro wOff bOff
  have hw : 0 < vp.frp.w := by omega
  have hsub := vba_meta_subset_owned hw hg (Nat.le_trans (Nat.le_add_right _ _) hbEnd)
  have hmem0 : vp.frp.base + vp.offMeta + wOff ∈ vbaOwnedWords vp := hsub ⟨le_rfl, by omega⟩
  have hmem1 : vp.frp.base + vp.offMeta + wOff + 1 ∈ vbaOwnedWords vp :=
    hsub ⟨by omega, by omega⟩
  refine ⟨rfl, fun a ha => writeBitSlice_outside (fun heq => ha (heq ▸ hmem0))
    (fun heq => ha (heq ▸ hmem1)),
    fun p hnp _ => ?_⟩
  have hbOff := (pageSliceBitOff_eq_mod hw (vbaPageBits vp.ell)
    (vp.instIdx * vp.maxPages + gOff) bitOff).symm ▸ Nat.mod_lt _ hw
  have hmul := pageSliceWordOff_mul_add_bitOff vp.frp.w (vbaPageBits vp.ell)
    (vp.instIdx * vp.maxPages + gOff) bitOff
  have hdiv_mod : (p / vp.frp.w) * vp.frp.w + p % vp.frp.w = p := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod p vp.frp.w
  have hdisj : (wOff * vp.frp.w + bOff) + len ≤ (p / vp.frp.w) * vp.frp.w + p % vp.frp.w ∨
      ((p / vp.frp.w) * vp.frp.w + p % vp.frp.w) + 1 ≤ wOff * vp.frp.w + bOff := by
    rw [hmul, hdiv_mod]
    have hlo : vp.instIdx * vp.maxPages * vbaPageBits vp.ell ≤
        (vp.instIdx * vp.maxPages + gOff) * vbaPageBits vp.ell + bitOff :=
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    have hhi : (vp.instIdx * vp.maxPages + gOff) * vbaPageBits vp.ell + bitOff + len ≤
        (vp.instIdx + 1) * vp.maxPages * vbaPageBits vp.ell := by
      have h1 : (vp.instIdx * vp.maxPages + gOff) * vbaPageBits vp.ell + (bitOff + len) ≤
          (vp.instIdx * vp.maxPages + (gOff + 1)) * vbaPageBits vp.ell := by
        calc (vp.instIdx * vp.maxPages + gOff) * vbaPageBits vp.ell + (bitOff + len)
            ≤ (vp.instIdx * vp.maxPages + gOff) * vbaPageBits vp.ell + vbaPageBits vp.ell :=
              Nat.add_le_add_left hbEnd _
          _ = (vp.instIdx * vp.maxPages + (gOff + 1)) * vbaPageBits vp.ell := by ring
      have h2 := Nat.mul_le_mul_right (vbaPageBits vp.ell)
        (by
          rw [Nat.add_mul, Nat.one_mul]
          omega : vp.instIdx * vp.maxPages + (gOff + 1) ≤ (vp.instIdx + 1) * vp.maxPages)
      omega
    omega
  have hrd := congrArg (·.testBit 0) (readBitSlice_writeBitSlice_of_disjoint
    (base := vp.frp.base + vp.offMeta) hbOff (Nat.mod_lt p hw) hdisj s.mem val)
  rw [testBit_readBitSlice (Nat.mod_lt p hw) (by omega) _ Nat.zero_lt_one,
    testBit_readBitSlice (Nat.mod_lt p hw) (by omega) _ Nat.zero_lt_one,
    Nat.add_zero, hdiv_mod] at hrd
  exact hrd

/-! ## Section 2: Region Non-Interference Lemmas -/

/-- Updating a per-instance global freelist header word preserves every packed read in all three
`AuxRegion`s. -/
theorem vba_readPacked_of_write_hdr {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    (hdisj : VBADisjoint vp.frp.w vp) {off val r N k idx : ℕ} (hoff : off < 2) (hidx : idx < N)
    (mem : ℕ → ℕ) :
    readPacked (vp.frp.base + vp.offAux + r * vp.regWords) k vp.frp.w
        (Function.update mem (vp.frp.base + 16 + 2 * vp.instIdx + off) val) idx =
      readPacked (vp.frp.base + vp.offAux + r * vp.regWords) k vp.frp.w mem idx := by
  have hiI := henv.instIdx_lt
  have h32 := hdisj.1
  exact readPacked_update_outside henv.w_pos hidx (Or.inl (by omega))

/-- Updating a per-instance global freelist header word preserves `vbaReadPageSlice`. -/
theorem vba_readSlice_of_write_hdr {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    (hdisj : VBADisjoint vp.frp.w vp) {off val gOff bitOff len : ℕ} (hoff : off < 2)
    (mem : ℕ → ℕ) :
    vbaReadPageSlice vp (Function.update mem (vp.frp.base + 16 + 2 * vp.instIdx + off) val)
        (vp.instIdx * vp.maxPages + gOff) bitOff len =
      vbaReadPageSlice vp mem (vp.instIdx * vp.maxPages + gOff) bitOff len := by
  have hiI := henv.instIdx_lt
  have h32 := hdisj.2.1
  exact readBitSlice_congr
    (Function.update_of_ne (by omega) val mem)
    (Function.update_of_ne (by omega) val mem)

/-- Writing inside any `AuxRegion` preserves both per-instance header words. -/
theorem vba_hdr_of_write_aux {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    (hdisj : VBADisjoint vp.frp.w vp) {r N k idx val off : ℕ} (hidx : idx < N) (hoff : off < 2)
    (mem : ℕ → ℕ) :
    writePacked (vp.frp.base + vp.offAux + r * vp.regWords) k vp.frp.w mem idx val
        (vp.frp.base + 16 + 2 * vp.instIdx + off) =
      mem (vp.frp.base + 16 + 2 * vp.instIdx + off) := by
  have hiI := henv.instIdx_lt
  have h32 := hdisj.1
  exact writePacked_outside henv.w_pos mem hidx val (by omega)

/-- Writing to `AuxRegion r₁` preserves packed reads in any distinct `AuxRegion r₂ ≠ r₁`. -/
theorem vba_readPacked_diff_aux {vp : VBAParams} (henv : VBAEnv vp.frp.w vp) {r₁ r₂ : ℕ}
    (hne : r₁ ≠ r₂) {N₁ k₁ idx₁ val N₂ k₂ idx₂ : ℕ} (h1 : idx₁ < N₁)
    (hpw1 : packedWords N₁ k₁ vp.frp.w ≤ vp.regWords) (h2 : idx₂ < N₂)
    (hpw2 : packedWords N₂ k₂ vp.frp.w ≤ vp.regWords) (mem : ℕ → ℕ) :
    readPacked (vp.frp.base + vp.offAux + r₂ * vp.regWords) k₂ vp.frp.w
        (writePacked (vp.frp.base + vp.offAux + r₁ * vp.regWords) k₁ vp.frp.w mem idx₁ val)
        idx₂ =
      readPacked (vp.frp.base + vp.offAux + r₂ * vp.regWords) k₂ vp.frp.w mem idx₂ := by
  refine readPacked_writePacked_disjoint henv.w_pos h2 h1 ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · right
    have hmul : (r₁ + 1) * vp.regWords ≤ r₂ * vp.regWords := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · left
    have hmul : (r₂ + 1) * vp.regWords ≤ r₁ * vp.regWords := Nat.mul_le_mul_right _ hgt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

/-- Mixed-radix index inequality: `(a, r₁) ≠ (b, r₂)` implies `a * m + r₁ ≠ b * m + r₂` when
`r₁, r₂ < m`. -/
theorem mul_add_ne_of_lt {m a r₁ b r₂ : ℕ} (hr₁ : r₁ < m) (hr₂ : r₂ < m)
    (hne : a ≠ b ∨ r₁ ≠ r₂) : a * m + r₁ ≠ b * m + r₂ := by
  intro heq
  rw [Nat.mul_comm a m, Nat.mul_comm b m] at heq
  have hq : a = b := by
    have hd := congrArg (· / m) heq
    rwa [Nat.mul_add_div (by omega : 0 < m), Nat.mul_add_div (by omega : 0 < m),
      Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂, Nat.add_zero, Nat.add_zero] at hd
  have hr : r₁ = r₂ := by
    have hm := congrArg (· % m) heq
    rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hm
  exact hne.elim (· hq) (· hr)

/-- Writing to `vbaScDir` (`Aux0`) preserves `vbaAux1` (`Aux1`). -/
theorem vba_aux1_of_write_scDir {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    {sc val idx : ℕ} (hsc : sc < vbaNumSc vp)
    (hidx : idx < vp.numCubbies * (2 * vbaPLocal vp.ell)) (mem : ℕ → ℕ) :
    vbaAux1 vp (writePacked (vp.frp.base + vp.offAux) (8 * vp.ell) vp.frp.w mem sc val) idx =
      vbaAux1 vp mem idx := by
  simpa only [vbaAux1, Nat.zero_mul, Nat.add_zero, Nat.one_mul] using
    vba_readPacked_diff_aux henv (r₁ := 0) (r₂ := 1) (val := val) (by decide) hsc
      (henv.w_eq ▸ henv.dir_le_reg) hidx (henv.w_eq ▸ henv.aux1_le_reg) mem

/-- Writing to `vbaScDir` (`Aux0`) preserves `vbaPageGOff` (`Aux2`). -/
theorem vba_pageGOff_of_write_scDir {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    {sc val fc lp : ℕ} (hsc : sc < vbaNumSc vp) (hfc : fc < vp.numCubbies)
    (hlp : lp < vbaPLocal vp.ell) (mem : ℕ → ℕ) :
    vbaPageGOff vp (writePacked (vp.frp.base + vp.offAux) (8 * vp.ell) vp.frp.w mem sc val) fc
        lp =
      vbaPageGOff vp mem fc lp := by
  have hgI : fc * vbaPLocal vp.ell + lp < vp.numCubbies * vbaPLocal vp.ell := by
    rw [Nat.mul_comm fc]
    exact Nat.mul_add_lt_mul_of_lt_of_lt hfc hlp
  simpa only [vbaPageGOff, Nat.zero_mul, Nat.add_zero] using
    vba_readPacked_diff_aux henv (r₁ := 0) (r₂ := 2) (val := val) (by decide) hsc
      (henv.w_eq ▸ henv.dir_le_reg) hgI (henv.w_eq ▸ henv.pgoff_le_reg) mem

/-- Writing to `Aux1` preserves `vbaScDir` (`Aux0`). -/
theorem vba_scDir_of_write_aux1 {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    {idx val sc : ℕ} (hidx : idx < vp.numCubbies * (2 * vbaPLocal vp.ell))
    (hsc : sc < vbaNumSc vp) (mem : ℕ → ℕ) :
    vbaScDir vp (writePacked (vp.frp.base + vp.offAux + vp.regWords) (10 * vp.ell) vp.frp.w mem
        idx val) sc =
      vbaScDir vp mem sc := by
  simpa only [vbaScDir, Nat.zero_mul, Nat.add_zero, Nat.one_mul] using
    vba_readPacked_diff_aux henv (r₁ := 1) (r₂ := 0) (val := val) (by decide) hidx
      (henv.w_eq ▸ henv.aux1_le_reg) hsc (henv.w_eq ▸ henv.dir_le_reg) mem

/-- Writing to `Aux2` preserves `vbaScDir` (`Aux0`). -/
theorem vba_scDir_of_write_aux2 {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    {idx val sc : ℕ} (hidx : idx < vp.numCubbies * vbaPLocal vp.ell)
    (hsc : sc < vbaNumSc vp) (mem : ℕ → ℕ) :
    vbaScDir vp (writePacked (vp.frp.base + vp.offAux + 2 * vp.regWords) (vbaPtrBits vp)
        vp.frp.w mem idx val) sc =
      vbaScDir vp mem sc := by
  simpa only [vbaScDir, Nat.zero_mul, Nat.add_zero] using
    vba_readPacked_diff_aux henv (r₁ := 2) (r₂ := 0) (val := val) (by decide) hidx
      (henv.w_eq ▸ henv.pgoff_le_reg) hsc (henv.w_eq ▸ henv.dir_le_reg) mem

private theorem vba_aux_meta_word_ne {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    (hdisj : VBADisjoint vp.frp.w vp) {r N k a gOff bitOff d : ℕ} (hr : r ≤ 2)
    (hpw : packedWords N k vp.frp.w ≤ vp.regWords) (hg : gOff < vp.maxPages)
    (hb : bitOff ≤ vbaPageBits vp.ell)
    (ha : vp.frp.base + vp.offAux + r * vp.regWords ≤ a ∧
      a < vp.frp.base + vp.offAux + r * vp.regWords + packedWords N k vp.frp.w)
    (hd : d < 2) : vp.frp.base + vp.offMeta +
      pageSliceWordOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + gOff) bitOff +
        d ≠ a := by
  have hw := henv.w_pos
  have hdiv := pageSliceWordOff_page_le hw (instIdx := vp.instIdx) hg hb
  have hle : r * vp.regWords + vp.regWords ≤ 3 * vp.regWords := by
    calc r * vp.regWords + vp.regWords = (r + 1) * vp.regWords := by ring
      _ ≤ 3 * vp.regWords := Nat.mul_le_mul_right _ (by omega)
  rcases henv.w_eq ▸ hdisj.2.2 with h | h
  · omega
  · omega

/-- Writing inside any `AuxRegion` preserves `vbaReadPageSlice`. -/
theorem vba_readSlice_of_write_aux {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    (hdisj : VBADisjoint vp.frp.w vp) {r N k idx val gOff bitOff len : ℕ} (hr : r ≤ 2)
    (hidx : idx < N) (hpw : packedWords N k vp.frp.w ≤ vp.regWords) (hg : gOff < vp.maxPages)
    (hb : bitOff ≤ vbaPageBits vp.ell) (mem : ℕ → ℕ) :
    vbaReadPageSlice vp (writePacked (vp.frp.base + vp.offAux + r * vp.regWords) k vp.frp.w mem idx
        val) (vp.instIdx * vp.maxPages + gOff) bitOff len =
      vbaReadPageSlice vp mem (vp.instIdx * vp.maxPages + gOff) bitOff len :=
  have hw := henv.w_pos
  readBitSlice_congr
    (writePacked_outside hw mem hidx val fun ha =>
      (vba_aux_meta_word_ne henv hdisj hr hpw hg hb ha (d := 0) (by decide)).symm
        (Nat.add_zero _))
    (writePacked_outside hw mem hidx val fun ha =>
      (vba_aux_meta_word_ne henv hdisj hr hpw hg hb ha (d := 1) (by decide)).symm rfl)

/-- Writing a `SlotMeta` slice preserves both per-instance header words. -/
theorem vba_hdr_of_write_slice {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    (hdisj : VBADisjoint vp.frp.w vp) {gOff bitOff len val off : ℕ} (hoff : off < 2)
    (mem : ℕ → ℕ) :
    writeBitSlice (vp.frp.base + vp.offMeta)
        (pageSliceWordOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + gOff) bitOff)
        (pageSliceBitOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + gOff) bitOff)
        len vp.frp.w mem val (vp.frp.base + 16 + 2 * vp.instIdx + off) =
      mem (vp.frp.base + 16 + 2 * vp.instIdx + off) := by
  have hiI := henv.instIdx_lt
  have h32 := hdisj.2.1
  exact writeBitSlice_outside (by omega) (by omega)

/-- Writing a `SlotMeta` slice preserves packed reads in all three `AuxRegion`s. -/
theorem vba_readPacked_of_write_slice {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    (hdisj : VBADisjoint vp.frp.w vp) {gOff bitOff len val r N k idx : ℕ} (hg : gOff < vp.maxPages)
    (hb : bitOff ≤ vbaPageBits vp.ell) (hr : r ≤ 2) (hidx : idx < N)
    (hpw : packedWords N k vp.frp.w ≤ vp.regWords) (mem : ℕ → ℕ) :
    readPacked (vp.frp.base + vp.offAux + r * vp.regWords) k vp.frp.w
        (writeBitSlice (vp.frp.base + vp.offMeta)
          (pageSliceWordOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + gOff) bitOff)
          (pageSliceBitOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + gOff) bitOff)
          len vp.frp.w mem val) idx =
      readPacked (vp.frp.base + vp.offAux + r * vp.regWords) k vp.frp.w mem idx := by
  refine readPacked_congr henv.w_pos (fun _ ha => writeBitSlice_outside ?_ ?_) hidx
  · exact (Nat.add_zero _ ▸
      vba_aux_meta_word_ne henv hdisj hr hpw hg hb ha (d := 0) (by decide)).symm
  · exact (vba_aux_meta_word_ne henv hdisj hr hpw hg hb ha (d := 1) (by decide)).symm

private theorem vba_pageSlice_disjoint_of_lt {P g₁ g₂ b₁ l₁ b₂ : ℕ} (hlt : g₁ < g₂)
    (hb₁ : b₁ + l₁ ≤ P) : g₁ * P + b₁ + l₁ ≤ g₂ * P + b₂ := by
  have hmul := Nat.mul_le_mul_right P (by omega : g₁ + 1 ≤ g₂)
  calc g₁ * P + b₁ + l₁ ≤ g₁ * P + P := by omega
    _ = (g₁ + 1) * P := by ring
    _ ≤ g₂ * P := hmul
    _ ≤ g₂ * P + b₂ := Nat.le_add_right _ _

/-- Writing a `SlotMeta` slice on page `g₂` preserves `vbaReadPageSlice` on any distinct page
`g₁ ≠ g₂`. -/
theorem vba_readSlice_diff_page {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    {g₁ g₂ b₁ len₁ b₂ len₂ val : ℕ} (hne : g₁ ≠ g₂) (hb₁ : b₁ + len₁ ≤ vbaPageBits vp.ell)
    (hb₂ : b₂ + len₂ ≤ vbaPageBits vp.ell) (mem : ℕ → ℕ) :
    vbaReadPageSlice vp
        (writeBitSlice (vp.frp.base + vp.offMeta)
          (pageSliceWordOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + g₂) b₂)
          (pageSliceBitOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + g₂) b₂)
          len₂ vp.frp.w mem val)
        (vp.instIdx * vp.maxPages + g₁) b₁ len₁ =
      vbaReadPageSlice vp mem (vp.instIdx * vp.maxPages + g₁) b₁ len₁ := by
  have hw := henv.w_pos
  have hbo₁ := (pageSliceBitOff_eq_mod hw (vbaPageBits vp.ell)
    (vp.instIdx * vp.maxPages + g₁) b₁).symm ▸ Nat.mod_lt _ hw
  have hbo₂ := (pageSliceBitOff_eq_mod hw (vbaPageBits vp.ell)
    (vp.instIdx * vp.maxPages + g₂) b₂).symm ▸ Nat.mod_lt _ hw
  refine readBitSlice_writeBitSlice_of_disjoint hbo₂ hbo₁ ?_ mem val
  rw [pageSliceWordOff_mul_add_bitOff, pageSliceWordOff_mul_add_bitOff]
  rcases lt_or_gt_of_ne hne with h1 | h2
  · exact Or.inr (vba_pageSlice_disjoint_of_lt (by omega) hb₁)
  · exact Or.inl (vba_pageSlice_disjoint_of_lt (by omega) hb₂)

/-! ## Section 3: Pool, Ceiling-Division, and Directory Pack/Decode Helpers -/

/-- Bounds on free-list head, bump pointer, and next-head link under `PoolInv`. -/
theorem poolInv_head_le {cap : ℕ} {active : Finset ℕ} {hd bp : ℕ} {nextFn : ℕ → ℕ}
    (hinv : PoolInv cap active hd bp nextFn) :
    hd ≤ bp ∧ bp ≤ cap ∧ (hd ≠ 0 → nextFn (hd - 1) ≤ bp) := by
  refine ⟨hinv.freeHead_le, hinv.bp_le, fun hne => ?_⟩
  obtain ⟨L, _, hL, _, _, _, hch⟩ := hinv
  cases L with
  | nil => exact (hne hch).elim
  | cons x₀ xs =>
    obtain ⟨hhd, htl⟩ := hch
    rw [show hd - 1 = x₀ by omega]
    cases xs with
    | nil =>
      have hn0 : nextFn x₀ = 0 := htl
      omega
    | cons x₁ _ =>
      have hx₁ : x₁ < bp := (hL x₁ (List.mem_cons_of_mem x₀ List.mem_cons_self)).1
      have hn1 : nextFn x₀ = x₁ + 1 := htl.1
      omega

/-- Relates `(cnt - 1) / cap` to `⌈cnt / cap⌉ - 1` when `0 < cnt` and `0 < cap`. -/
theorem pred_div_eq_ceil_div_sub_one {cnt cap : ℕ} (hcnt : 0 < cnt) (hcap : 0 < cap) :
    1 ≤ (cnt + cap - 1) / cap ∧ (cnt - 1) / cap = (cnt + cap - 1) / cap - 1 := by
  have heq : cnt + cap - 1 = (cnt - 1) + cap := by omega
  rw [heq, Nat.add_div_right _ hcap]
  exact ⟨Nat.le_add_left 1 _, (Nat.add_sub_cancel _ 1).symm⟩

/-- Ceiling division after decrement when `(cnt - 1) % cap ≠ 0`. -/
theorem ceil_div_pred_of_mod_ne_zero {cnt cap : ℕ} (hcnt : 0 < cnt) (hcap : 0 < cap)
    (hne : (cnt - 1) % cap ≠ 0) :
    ((cnt - 1) + cap - 1) / cap = (cnt + cap - 1) / cap := by
  have hd := Nat.div_add_mod (cnt - 1) cap
  set q := (cnt - 1) / cap
  set r := (cnt - 1) % cap
  change cap * q + r = cnt - 1 at hd
  have hr_lt : r < cap := Nat.mod_lt (cnt - 1) hcap
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hne
  have h1 : (cnt - 1) + cap - 1 = (r - 1) + cap * (q + 1) := by
    calc (cnt - 1) + cap - 1 = (cap * q + r) + cap - 1 := by rw [hd]
      _ = (r - 1) + (cap * q + cap) := by omega
      _ = (r - 1) + cap * (q + 1) := by ring
  have h2 : cnt + cap - 1 = r + cap * (q + 1) := by
    calc cnt + cap - 1 = (cnt - 1) + cap := by omega
      _ = (cap * q + r) + cap := by rw [hd]
      _ = r + cap * (q + 1) := by ring
  rw [h1, h2, Nat.add_mul_div_left _ _ hcap, Nat.add_mul_div_left _ _ hcap,
    Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt hr_lt]

/-- Ceiling division after decrement when `(cnt - 1) % cap = 0`. -/
theorem ceil_div_pred_of_mod_eq_zero {cnt cap : ℕ} (hcnt : 0 < cnt) (hcap : 0 < cap)
    (heq : (cnt - 1) % cap = 0) :
    ((cnt - 1) + cap - 1) / cap + 1 = (cnt + cap - 1) / cap := by
  have hd := Nat.div_add_mod (cnt - 1) cap
  set q := (cnt - 1) / cap
  change cap * q + (cnt - 1) % cap = cnt - 1 at hd
  rw [heq, add_zero] at hd
  have h1 : (cnt - 1) + cap - 1 = (cap - 1) + cap * q := by
    calc (cnt - 1) + cap - 1 = cap * q + cap - 1 := by rw [hd]
      _ = (cap - 1) + cap * q := by omega
  have h2 : cnt + cap - 1 = 0 + cap * (q + 1) := by
    calc cnt + cap - 1 = (cnt - 1) + cap := by omega
      _ = cap * q + cap := by rw [hd]
      _ = 0 + cap * (q + 1) := by ring
  rw [h1, h2, Nat.add_mul_div_left _ _ hcap, Nat.add_mul_div_left _ _ hcap,
    Nat.div_eq_of_lt (by omega), Nat.zero_div, zero_add, zero_add]

/-- Ceiling division after increment when `cnt % cap ≠ 0`. -/
theorem ceil_div_succ_of_mod_ne_zero {cnt cap : ℕ} (hcap : 0 < cap) (hne : cnt % cap ≠ 0) :
    0 < cnt ∧ ((cnt + 1) + cap - 1) / cap = (cnt + cap - 1) / cap := by
  have hpos : 0 < cnt := by
    by_contra h0
    simp only [not_lt, Nat.le_zero] at h0
    subst h0
    exact hne (Nat.zero_mod cap)
  refine ⟨hpos, ?_⟩
  have h := ceil_div_pred_of_mod_ne_zero (cnt := cnt + 1) (Nat.succ_pos _) hcap
    (Nat.add_sub_cancel cnt 1 ▸ hne)
  exact Nat.add_sub_cancel cnt 1 ▸ h.symm

/-- Ceiling division after increment when `cnt % cap = 0`. -/
theorem ceil_div_succ_of_mod_eq_zero {cnt cap : ℕ} (hcap : 0 < cap) (heq : cnt % cap = 0) :
    cnt / cap = (cnt + cap - 1) / cap ∧
      ((cnt + 1) + cap - 1) / cap = (cnt + cap - 1) / cap + 1 := by
  have hd := Nat.div_add_mod cnt cap
  set q := cnt / cap
  change cap * q + cnt % cap = cnt at hd
  rw [heq, add_zero] at hd
  have h1 : cnt + cap - 1 = (cap - 1) + cap * q := by
    calc cnt + cap - 1 = cap * q + cap - 1 := by rw [hd]
      _ = (cap - 1) + cap * q := by omega
  have h2 : (cnt + 1) + cap - 1 = 0 + cap * (q + 1) := by
    calc (cnt + 1) + cap - 1 = cnt + cap := by omega
      _ = cap * q + cap := by rw [hd]
      _ = 0 + cap * (q + 1) := by ring
  rw [h1, h2, Nat.add_mul_div_left _ _ hcap, Nat.add_mul_div_left _ _ hcap,
    Nat.div_eq_of_lt (by omega), Nat.zero_div, zero_add, zero_add]
  exact ⟨rfl, rfl⟩

/-- Bound and decode a 3-field `vbaScDir` word `c + lp * 2 ^ ell + sl * 2 ^ (5 * ell)`. -/
theorem scDir_pack_decode {ell c lp sl : ℕ}
    (hc : c < 2 ^ ell) (hlp : lp < vbaPLocal ell) (hsl : sl < vbaPageBits ell) :
    let h := c + lp * 2 ^ ell + sl * 2 ^ (5 * ell)
    h < 2 ^ (8 * ell) ∧
      h % 2 ^ ell = c ∧
      (h / 2 ^ ell) % vbaPLocal ell = lp ∧
      (h / 2 ^ (5 * ell)) % vbaPageBits ell = sl := by
  intro h
  have hlow_lt : c + lp * 2 ^ ell < 2 ^ (5 * ell) := by
    have hl : lp < 2 ^ (4 * ell) := hlp
    calc c + lp * 2 ^ ell < 2 ^ ell + lp * 2 ^ ell := Nat.add_lt_add_right hc _
      _ = (lp + 1) * 2 ^ ell := by ring
      _ ≤ 2 ^ (4 * ell) * 2 ^ ell := Nat.mul_le_mul_right _ hl
      _ = 2 ^ (5 * ell) := by
        rw [← Nat.pow_add]
        congr 1
        omega
  have hh_lt : h < 2 ^ (8 * ell) := by
    have hs : sl < 2 ^ (3 * ell) := hsl
    calc c + lp * 2 ^ ell + sl * 2 ^ (5 * ell)
        < 2 ^ (5 * ell) + sl * 2 ^ (5 * ell) := Nat.add_lt_add_right hlow_lt _
      _ = (sl + 1) * 2 ^ (5 * ell) := by ring
      _ ≤ 2 ^ (3 * ell) * 2 ^ (5 * ell) := Nat.mul_le_mul_right _ hs
      _ = 2 ^ (8 * ell) := by
        rw [← Nat.pow_add]
        congr 1
        omega
  have hrew : h = c + (lp + sl * 2 ^ (4 * ell)) * 2 ^ ell := by
    dsimp only [h]
    rw [show 5 * ell = ell + 4 * ell by omega, Nat.pow_add]
    ring
  have hmod_c : h % 2 ^ ell = c := by
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  obtain ⟨hdiv_e, hdiv_5⟩ := vbaScDir_unpack_eq (sl := sl) hc hlp
  refine ⟨hh_lt, hmod_c, hdiv_e, ?_⟩
  rw [hdiv_5, Nat.mod_eq_of_lt hsl]

/-! ## Section 4: `Memory.FramedTriple` Stage Specifications -/

private theorem vbaEnv_arith {w : ℕ} {vp : VBAParams} (henv : VBAEnv w vp) :
    2 ≤ vp.frp.w ∧ 10 * vp.ell < vp.frp.w ∧ 2 ^ (10 * vp.ell) < 2 ^ vp.frp.w ∧
      vbaPtrBits vp < vp.frp.w ∧ vbaPtrBits vp ≤ vbaPageBits vp.ell ∧
      0 < vbaPLocal vp.ell ∧ 2 * vbaPLocal vp.ell < 2 ^ vp.frp.w ∧
      vbaCMax vp.frp.b < vbaPLocal vp.ell ∧ vbaCMax vp.frp.b < 2 ^ vp.ell := by
  have hw_eq := henv.w_eq
  have hell := henv.ell_ge
  have hell_b := henv.ell_mul_lt_b
  have hptr := henv.ptrBits_lt_w
  have hb_pow := henv.b_le_pow_div
  have hw2 : 2 ≤ vp.frp.w := by omega
  have h10 : 10 * vp.ell < vp.frp.w := by omega
  have h10p : 2 ^ (10 * vp.ell) < 2 ^ vp.frp.w := Nat.pow_lt_pow_right Nat.one_lt_two h10
  have hptr_w : vbaPtrBits vp < vp.frp.w := by
    unfold vbaPtrBits
    omega
  have hb_le_e : 64 * vp.frp.b ≤ 2 ^ vp.ell := by
    have := (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mp hb_pow
    omega
  have hptr_pg : vbaPtrBits vp ≤ vbaPageBits vp.ell := by
    unfold vbaPtrBits vbaPageBits
    exact hb_le_e.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hpL_pos : 0 < vbaPLocal vp.ell := Nat.two_pow_pos _
  have h2pL_w : 2 * vbaPLocal vp.ell < 2 ^ vp.frp.w := by
    unfold vbaPLocal
    have : 2 * 2 ^ (4 * vp.ell) ≤ 2 ^ (10 * vp.ell) := by stride_omega
    omega
  have hcMax_e : vbaCMax vp.frp.b < 2 ^ vp.ell := by
    unfold vbaCMax
    have h4 : 4 ≤ 2 ^ vp.ell :=
      (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
    omega
  have hcMax_pL : vbaCMax vp.frp.b < vbaPLocal vp.ell :=
    hcMax_e.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
  exact ⟨hw2, h10, h10p, hptr_w, hptr_pg, hpL_pos, h2pL_w, hcMax_pL, hcMax_e⟩

private theorem vbaSlabBits_lt_pageBits {w : ℕ} {vp : VBAParams} (henv : VBAEnv w vp)
    {c : ℕ} (hcM : c ≤ vbaCMax vp.frp.b) :
    vbaSlabBits vp.ell c ≤ vbaPageBits vp.ell ∧ vbaSlabBits vp.ell c ≤ vp.frp.w ∧
      0 < vbaPageBits vp.ell / vbaSlabBits vp.ell c := by
  have hell := henv.ell_ge
  have hell_b := henv.ell_mul_lt_b
  have hptr := henv.ptrBits_lt_w
  have hw_eq := henv.w_eq
  have hb_le_e : 64 * vp.frp.b ≤ 2 ^ vp.ell := by
    have := (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mp henv.b_le_pow_div
    omega
  have hsl_b : vbaSlabBits vp.ell c ≤ 64 * vp.frp.b := by
    unfold vbaSlabBits vbaCMax at *
    omega
  have hsl_pg : vbaSlabBits vp.ell c ≤ vbaPageBits vp.ell :=
    hsl_b.trans (hb_le_e.trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
  have hsl_pos : 0 < vbaSlabBits vp.ell c := by
    unfold vbaSlabBits
    omega
  exact ⟨hsl_pg, hsl_b.trans (by omega), Nat.div_pos hsl_pg hsl_pos⟩

private theorem vba_aux_frontier_le {vp : VBAParams} {frontier r N k : ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp frontier) (hr : r ≤ 2)
    (hpw : packedWords N k vp.frp.w ≤ vp.regWords) :
    vp.frp.base + (vp.offAux + r * vp.regWords) + packedWords N k vp.frp.w ≤ frontier := by
  have hle : r * vp.regWords + vp.regWords ≤ 3 * vp.regWords := by
    calc r * vp.regWords + vp.regWords = (r + 1) * vp.regWords := by ring
      _ ≤ 3 * vp.regWords := Nat.mul_le_mul_right _ (by omega)
  have := hctx.haA
  omega

private theorem ft_readAux {vp : VBAParams} {s : Memory.State} {r N k idx : ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hr : r ≤ 2) (hidx : idx < N)
    (hpw : packedWords N k vp.frp.w ≤ vp.regWords) :
    Memory.FramedTriple vp.frp.w s
      (readPackedGenProg (((vp.frp.base, vp.offAux + r * vp.regWords), (k, vp.frp.w)), idx))
      2 ∅ fun res t =>
        res = readPacked (vp.frp.base + vp.offAux + r * vp.regWords) k vp.frp.w s.mem idx ∧
          t = s := by
  simpa only [Nat.add_assoc] using framedTriple_readPackedGen (s := s) (base := vp.frp.base)
    (offset := vp.offAux + r * vp.regWords) (N := N) (k := k) hctx.env.w_pos hidx
    (vba_aux_frontier_le hctx hr hpw)

private theorem ft_writeAux {vp : VBAParams} {s : Memory.State} {r N k idx val : ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    (hr : r ≤ 2) (hkw : k ≤ vp.frp.w) (hidx : idx < N)
    (hpw : packedWords N k vp.frp.w ≤ vp.regWords) :
    Memory.FramedTriple vp.frp.w s
      (writePackedGenProg
        ((((vp.frp.base, vp.offAux + r * vp.regWords), (k, vp.frp.w)), idx), val))
      4 (vbaOwnedWords vp) fun res t =>
        res = () ∧
          t = ⟨writePacked (vp.frp.base + vp.offAux + r * vp.regWords) k vp.frp.w s.mem idx val,
            s.frontier⟩ := by
  have hsub := vba_aux_subset_owned (vp := vp) hr hpw
  rw [Nat.add_assoc] at hsub
  have hft := framedTriple_writePackedGen (s := s) (base := vp.frp.base)
    (offset := vp.offAux + r * vp.regWords) (N := N) (k := k) (val := val)
    hctx.env.w_pos hkw hidx hwf (vba_aux_frontier_le hctx hr hpw) hsub
  simpa only [Nat.add_assoc] using hft

private theorem ft_readAux1 {vp : VBAParams} {s : Memory.State} {N idx : ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hidx : idx < N)
    (hpw : packedWords N (10 * vp.ell) vp.frp.w ≤ vp.regWords) :
    Memory.FramedTriple vp.frp.w s
      (readPackedGenProg (((vp.frp.base, vp.offAux + vp.regWords), (10 * vp.ell, vp.frp.w)),
        idx))
      2 ∅ fun res t => res = vbaAux1 vp s.mem idx ∧ t = s := by
  simpa only [Nat.one_mul] using ft_readAux hctx (r := 1) (by decide) hidx hpw

private theorem ft_writeAux1 {vp : VBAParams} {s : Memory.State} {N idx val : ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    (h10e : 10 * vp.ell ≤ vp.frp.w) (hidx : idx < N)
    (hpw : packedWords N (10 * vp.ell) vp.frp.w ≤ vp.regWords) :
    let m' := writePacked (vp.frp.base + vp.offAux + vp.regWords) (10 * vp.ell) vp.frp.w
      s.mem idx val
    VBAModifiesOnly vp s ⟨m', s.frontier⟩ ∧
      Memory.WellFormed vp.frp.w ⟨m', s.frontier⟩ ∧
      Memory.FramedTriple vp.frp.w s
        (writePackedGenProg ((((vp.frp.base, vp.offAux + vp.regWords),
          (10 * vp.ell, vp.frp.w)), idx), val))
        4 (vbaOwnedWords vp) fun res t => res = () ∧ t = ⟨m', s.frontier⟩ := by
  intro m'
  have hmod : VBAModifiesOnly vp s ⟨m', s.frontier⟩ := by
    simpa only [Nat.one_mul] using
      VBAModifiesOnly.of_writePacked_aux (s := s) hctx.env.w_pos (r := 1) (val := val)
        (by decide) hidx hpw
  have hft : Memory.FramedTriple vp.frp.w s
      (writePackedGenProg ((((vp.frp.base, vp.offAux + vp.regWords),
        (10 * vp.ell, vp.frp.w)), idx), val))
      4 (vbaOwnedWords vp) fun res t => res = () ∧ t = ⟨m', s.frontier⟩ := by
    simpa only [Nat.one_mul] using
      ft_writeAux hctx hwf (r := 1) (val := val) (by decide) h10e hidx hpw
  have hwf' : Memory.WellFormed vp.frp.w ⟨m', s.frontier⟩ := by
    obtain ⟨⟨_, hs'⟩, h⟩ := (hft.wellFormed hwf).post
    rwa [hs'] at h
  exact ⟨hmod, hwf', hft⟩

private theorem ft_writeMetaSlice {vp : VBAParams} {s : Memory.State} {gOff bitOff len val : ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    (hg : gOff < vp.maxPages) (hlen : len ≤ vp.frp.w) (hbEnd : bitOff + len ≤ vbaPageBits vp.ell) :
    let wOff := pageSliceWordOff vp.frp.w (vbaPageBits vp.ell)
      (vp.instIdx * vp.maxPages + gOff) bitOff
    let bOff := pageSliceBitOff vp.frp.w (vbaPageBits vp.ell)
      (vp.instIdx * vp.maxPages + gOff) bitOff
    Memory.FramedTriple vp.frp.w s
      (writePageSliceGenProg
        (⟨vp.frp.base + vp.offMeta, vp.frp.w, vbaPageBits vp.ell,
          vp.instIdx * vp.maxPages + gOff, bitOff, len⟩, val))
      4 (vbaOwnedWords vp) fun res t =>
        res = () ∧ t = ⟨writeBitSlice (vp.frp.base + vp.offMeta) wOff bOff len vp.frp.w s.mem val,
          s.frontier⟩ := by
  have hw := hctx.env.w_pos
  have hdiv := pageSliceWordOff_page_le hw (instIdx := vp.instIdx) hg
    ((Nat.le_add_right _ _).trans hbEnd)
  have haM := hctx.haM
  rw [← hctx.env.w_eq] at haM
  have hfr : (vp.frp.base + vp.offMeta) +
      pageSliceWordOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + gOff) bitOff + 1 <
      s.frontier := by
    have := hdiv
    omega
  exact ((framedTriple_writePageSliceGen (s := s) hwf rfl hw hlen hfr).frame_mono
    (vba_meta_subset_owned hw hg ((Nat.le_add_right _ _).trans hbEnd))).mono le_rfl
    fun _ _ h => ⟨rfl, h⟩

/-- `Memory.FramedTriple` specification for `vbaFreeGlobalPageGenProg`: pushes `tailGOff` onto
the per-instance global free list with `memoryCost ≤ 6` (`O(memoryCost + 1)` native instructions
via `RealizesBounded` in `VarBitArrayWriteBase`), preserving `VBAModifiesOnly vp s s'`. -/
theorem vbaFreeGlobalPageGenProg_framedTriple {vp : VBAParams} {s : Memory.State}
    {tailGOff : ℕ} (hctx : VBAWriteCtx vp.frp.w vp s.frontier)
    (hwf : Memory.WellFormed vp.frp.w s) (htg : tailGOff < vp.maxPages)
    (hhd_ptr : s.mem (vp.frp.base + 16 + 2 * vp.instIdx) < 2 ^ (vbaPtrBits vp)) :
    Memory.FramedTriple vp.frp.w s
      (vbaFreeGlobalPageGenProg
        ⟨vp.frp.base + 16 + 2 * vp.instIdx, vp.frp.base + vp.offMeta,
          vp.frp.w, vbaPageBits vp.ell, vp.instIdx * vp.maxPages, vp.maxPages,
          vbaPtrBits vp, tailGOff⟩)
      6 (vbaOwnedWords vp)
      fun _ s' =>
        VBAModifiesOnly vp s s' ∧
        s'.mem = Function.update
          (writeBitSlice (vp.frp.base + vp.offMeta)
            (pageSliceWordOff vp.frp.w (vbaPageBits vp.ell)
              (vp.instIdx * vp.maxPages + tailGOff) 0)
            (pageSliceBitOff vp.frp.w (vbaPageBits vp.ell)
              (vp.instIdx * vp.maxPages + tailGOff) 0)
            (vbaPtrBits vp) vp.frp.w s.mem (s.mem (vp.frp.base + 16 + 2 * vp.instIdx)))
          (vp.frp.base + 16 + 2 * vp.instIdx) (tailGOff + 1) := by
  obtain ⟨hw2, _, _, hptr_w, hptr_pg, _, _, _, _⟩ := vbaEnv_arith hctx.env
  have hiI := hctx.env.instIdx_lt
  have haH := hctx.haH
  have hhdr_mem : vp.frp.base + 16 + 2 * vp.instIdx ∈ vbaOwnedWords vp := by
    simpa only [Nat.add_zero] using vba_hdr_mem_owned (vp := vp) (off := 0) (by decide)
  have hnext_fit : Fits vp.frp.w (tailGOff + 1) := by
    have hmP := hctx.env.maxPages_succ_lt
    have hpow : 2 ^ vbaPtrBits vp < 2 ^ vp.frp.w := Nat.pow_lt_pow_right Nat.one_lt_two hptr_w
    unfold Fits
    omega
  have hmask : s.mem (vp.frp.base + 16 + 2 * vp.instIdx) &&& ((1 <<< vbaPtrBits vp) - 1) =
      s.mem (vp.frp.base + 16 + 2 * vp.instIdx) := by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hhd_ptr]
  rw [vbaFreeGlobalPageGenProg_eq]
  simp only [pure_bind, htg, hptr_w, hptr_pg, and_self, ↓reduceIte]
  have hws := ft_writeMetaSlice hctx hwf (gOff := tailGOff) (bitOff := 0) (len := vbaPtrBits vp)
    (val := s.mem (vp.frp.base + 16 + 2 * vp.instIdx) &&& ((1 <<< vbaPtrBits vp) - 1))
    htg hptr_w.le ((Nat.zero_add _).symm ▸ hptr_pg)
  have hmod : VBAModifiesOnly vp s
      { mem := Function.update
          (writeBitSlice (vp.frp.base + vp.offMeta)
            (pageSliceWordOff vp.frp.w (vbaPageBits vp.ell)
              (vp.instIdx * vp.maxPages + tailGOff) 0)
            (pageSliceBitOff vp.frp.w (vbaPageBits vp.ell)
              (vp.instIdx * vp.maxPages + tailGOff) 0)
            (vbaPtrBits vp) vp.frp.w s.mem (s.mem (vp.frp.base + 16 + 2 * vp.instIdx)))
          (vp.frp.base + 16 + 2 * vp.instIdx) (tailGOff + 1)
        frontier := s.frontier } := by
    refine VBAModifiesOnly.trans
      (VBAModifiesOnly.of_writePageSlice hw2 (bitOff := 0) (len := vbaPtrBits vp)
        (val := s.mem (vp.frp.base + 16 + 2 * vp.instIdx)) htg
        ((Nat.zero_add _).symm ▸ hptr_pg)) ?_
    simpa only [Nat.add_zero] using
      VBAModifiesOnly.of_write_hdr hctx.disj hiI (off := 0) (by decide)
  framed_triple
  rw [hmask]
  exact ⟨hmod, rfl⟩

private theorem vbaRecycleTailLocalGenProg_bounds {vp : VBAParams} {mem : ℕ → ℕ}
    {fc c cntNew tailLoc : ℕ} {frontier : ℕ} (hctx : VBAWriteCtx vp.frp.w vp frontier)
    (hfc : fc < vp.numCubbies) (hcM : c ≤ vbaCMax vp.frp.b) (hcntNew : cntNew < 2 ^ (6 * vp.ell))
    (htl_lt : tailLoc < vbaPLocal vp.ell) :
    let pL := vbaPLocal vp.ell
    let hdrIdx := fc * (2 * pL)
    let clsIdx := hdrIdx + (1 + c)
    let metaIdx := hdrIdx + pL + tailLoc
    let prevLoc := vbaAux1 vp mem metaIdx % pL
    let newMeta := prevLoc + (vbaAux1 vp mem hdrIdx % 2 ^ (5 * vp.ell)) * pL
    let newHdr := (tailLoc + 1) + (vbaAux1 vp mem hdrIdx / 2 ^ (5 * vp.ell)) * 2 ^ (5 * vp.ell)
    let clsVal := if cntNew = 0 then 0 else cntNew + prevLoc * 2 ^ (6 * vp.ell)
    newMeta < 2 ^ (10 * vp.ell) ∧ newHdr < 2 ^ (10 * vp.ell) ∧ clsVal < 2 ^ (10 * vp.ell) ∧
      metaIdx < vp.numCubbies * (2 * pL) ∧ hdrIdx < vp.numCubbies * (2 * pL) ∧
      clsIdx < vp.numCubbies * (2 * pL) ∧ 1 + c < pL := by
  intro pL hdrIdx clsIdx metaIdx prevLoc newMeta newHdr clsVal
  have hell := hctx.env.ell_ge
  obtain ⟨_, _, _, _, _, hpL_pos, _, hcMax_pL, _⟩ := vbaEnv_arith hctx.env
  have hhdr_lt : vbaAux1 vp mem hdrIdx < 2 ^ (10 * vp.ell) := readPacked_lt _ _ _ _ _
  have hprev_lt : prevLoc < pL := Nat.mod_lt _ hpL_pos
  have hc_pL : 1 + c < pL := by
    unfold pL vbaPLocal
    exact (by omega : 1 + c ≤ 2 ^ vp.ell).trans_lt
      (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have hfc_2pL : fc * (2 * pL) + 2 * pL ≤ vp.numCubbies * (2 * pL) := by
    calc fc * (2 * pL) + 2 * pL = (fc + 1) * (2 * pL) := by ring
      _ ≤ vp.numCubbies * (2 * pL) := Nat.mul_le_mul_right _ hfc
  refine ⟨?_, ?_, ?_, by
      dsimp only [metaIdx, hdrIdx]
      have : tailLoc < pL := htl_lt
      omega,
    Nat.mul_lt_mul_of_pos_right hfc (by omega), by
      dsimp only [clsIdx, hdrIdx]
      omega, hc_pL⟩
  · have hlo := Nat.mod_lt (vbaAux1 vp mem hdrIdx) (Nat.two_pow_pos (5 * vp.ell))
    have hpL : prevLoc < 2 ^ (4 * vp.ell) := hprev_lt
    have hmul := Nat.mul_add_lt_mul_of_lt_of_lt hlo hpL
    rw [Nat.mul_comm (2 ^ (4 * vp.ell))] at hmul
    have hpow : 2 ^ (5 * vp.ell) * 2 ^ (4 * vp.ell) ≤ 2 ^ (10 * vp.ell) := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right Nat.two_pos (by omega)
    dsimp only [newMeta, pL, vbaPLocal]
    omega
  · have hhi : vbaAux1 vp mem hdrIdx / 2 ^ (5 * vp.ell) < 2 ^ (5 * vp.ell) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      exact hhdr_lt.trans_eq (congrArg (2 ^ ·) (by omega))
    have htl4 : tailLoc < 2 ^ (4 * vp.ell) := htl_lt
    have htl5 : tailLoc + 1 < 2 ^ (5 * vp.ell) :=
      (by omega : tailLoc + 1 ≤ 2 ^ (4 * vp.ell)).trans_lt
        (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
    have hmul := Nat.mul_add_lt_mul_of_lt_of_lt hhi htl5
    rw [Nat.mul_comm (2 ^ (5 * vp.ell))] at hmul
    have hpow : 2 ^ (5 * vp.ell) * 2 ^ (5 * vp.ell) = 2 ^ (10 * vp.ell) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpow] at hmul
    dsimp only [newHdr]
    rwa [Nat.add_comm]
  · by_cases h0 : cntNew = 0
    · simp only [clsVal, h0, ↓reduceIte]
      exact Nat.two_pow_pos _
    · have hpL : prevLoc < 2 ^ (4 * vp.ell) := hprev_lt
      have hmul := Nat.mul_add_lt_mul_of_lt_of_lt hpL hcntNew
      rw [Nat.mul_comm (2 ^ (6 * vp.ell)), ← Nat.pow_add,
        show 4 * vp.ell + 6 * vp.ell = 10 * vp.ell by omega] at hmul
      simp only [clsVal, h0, ↓reduceIte]
      omega

private theorem vbaRecycleTailLocalGenProg_frame {vp : VBAParams} {mem : ℕ → ℕ}
    {i₁ i₂ i₃ v₁ v₂ v₃ : ℕ} {frontier : ℕ} (hctx : VBAWriteCtx vp.frp.w vp frontier)
    (hi₁ : i₁ < vp.numCubbies * (2 * vbaPLocal vp.ell))
    (hi₂ : i₂ < vp.numCubbies * (2 * vbaPLocal vp.ell))
    (hi₃ : i₃ < vp.numCubbies * (2 * vbaPLocal vp.ell)) :
    let baseA1 := vp.frp.base + vp.offAux + vp.regWords
    let m₁ := writePacked baseA1 (10 * vp.ell) vp.frp.w mem i₁ v₁
    let m₂ := writePacked baseA1 (10 * vp.ell) vp.frp.w m₁ i₂ v₂
    let m₃ := writePacked baseA1 (10 * vp.ell) vp.frp.w m₂ i₃ v₃
    (∀ off < 2,
      m₃ (vp.frp.base + 16 + 2 * vp.instIdx + off) =
        mem (vp.frp.base + 16 + 2 * vp.instIdx + off)) ∧
    (∀ sc < vbaNumSc vp, vbaScDir vp m₃ sc = vbaScDir vp mem sc) ∧
    (∀ fc' < vp.numCubbies, ∀ lp < vbaPLocal vp.ell,
      vbaPageGOff vp m₃ fc' lp = vbaPageGOff vp mem fc' lp) ∧
    (∀ g < vp.maxPages, ∀ bOff len, len ≤ vp.frp.w → bOff + len ≤ vbaPageBits vp.ell →
      vbaReadPageSlice vp m₃ (vp.instIdx * vp.maxPages + g) bOff len =
        vbaReadPageSlice vp mem (vp.instIdx * vp.maxPages + g) bOff len) := by
  intro baseA1 m₁ m₂ m₃
  have hr1 := hctx.env.w_eq ▸ hctx.env.aux1_le_reg
  have hr2 := hctx.env.w_eq ▸ hctx.env.pgoff_le_reg
  have hb1 : baseA1 = vp.frp.base + vp.offAux + 1 * vp.regWords := by
    dsimp only [baseA1]
    rw [Nat.one_mul]
  refine ⟨fun off hoff => ?_, fun sc hsc => ?_, fun fc' hfc' lp hlp => ?_,
    fun g hg bOff len _ hbE => ?_⟩
  · dsimp only [m₃, m₂, m₁]
    rw [hb1, vba_hdr_of_write_aux hctx.env hctx.disj hi₃ hoff,
      vba_hdr_of_write_aux hctx.env hctx.disj hi₂ hoff,
      vba_hdr_of_write_aux hctx.env hctx.disj hi₁ hoff]
  · exact (vba_scDir_of_write_aux1 hctx.env hi₃ hsc m₂).trans
      ((vba_scDir_of_write_aux1 hctx.env hi₂ hsc m₁).trans
        (vba_scDir_of_write_aux1 hctx.env hi₁ hsc mem))
  · have hgI : fc' * vbaPLocal vp.ell + lp < vp.numCubbies * vbaPLocal vp.ell := by
      rw [Nat.mul_comm fc']
      exact Nat.mul_add_lt_mul_of_lt_of_lt hfc' hlp
    unfold vbaPageGOff
    dsimp only [m₃, m₂, m₁]
    rw [hb1]
    exact (vba_readPacked_diff_aux hctx.env (r₁ := 1) (r₂ := 2) (by decide) hi₃ hr1 hgI hr2 _).trans
      ((vba_readPacked_diff_aux hctx.env (r₁ := 1) (r₂ := 2) (by decide) hi₂ hr1 hgI hr2 _).trans
      (vba_readPacked_diff_aux hctx.env (r₁ := 1) (r₂ := 2) (by decide) hi₁ hr1 hgI hr2 mem))
  · have hb_le : bOff ≤ vbaPageBits vp.ell := (Nat.le_add_right _ _).trans hbE
    dsimp only [m₃, m₂, m₁]
    rw [hb1]
    exact (vba_readSlice_of_write_aux hctx.env hctx.disj (r := 1) (by decide) hi₃ hr1 hg hb_le
        _).trans
      ((vba_readSlice_of_write_aux hctx.env hctx.disj (r := 1) (by decide) hi₂ hr1 hg hb_le
        _).trans
      (vba_readSlice_of_write_aux hctx.env hctx.disj (r := 1) (by decide) hi₁ hr1 hg hb_le mem))

private theorem vbaRecycleTailLocalGenProg_post {vp : VBAParams} {s : Memory.State}
    {fc c cntNew tailLoc : ℕ} {activeLoc : Finset ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hfc : fc < vp.numCubbies)
    (hcM : c ≤ vbaCMax vp.frp.b) (hcntNew : cntNew < 2 ^ (6 * vp.ell))
    (htl_act : tailLoc ∈ activeLoc)
    (hpoolL : PoolInv (vbaPLocal vp.ell) activeLoc
      (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell)) % 2 ^ (5 * vp.ell))
      (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell)) / 2 ^ (5 * vp.ell))
      (fun lp => vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) /
        vbaPLocal vp.ell)) :
    let pL := vbaPLocal vp.ell
    let hdrIdx := fc * (2 * pL)
    let clsIdx := hdrIdx + (1 + c)
    let metaIdx := hdrIdx + pL + tailLoc
    let baseA1 := vp.frp.base + vp.offAux + vp.regWords
    let prevLoc := vbaAux1 vp s.mem metaIdx % pL
    let newMeta := prevLoc + (vbaAux1 vp s.mem hdrIdx % 2 ^ (5 * vp.ell)) * pL
    let newHdr := (tailLoc + 1) + (vbaAux1 vp s.mem hdrIdx / 2 ^ (5 * vp.ell)) * 2 ^ (5 * vp.ell)
    let clsVal := if cntNew = 0 then 0 else cntNew + prevLoc * 2 ^ (6 * vp.ell)
    let m₁ := writePacked baseA1 (10 * vp.ell) vp.frp.w s.mem metaIdx newMeta
    let m₂ := writePacked baseA1 (10 * vp.ell) vp.frp.w m₁ hdrIdx newHdr
    let m₃ := writePacked baseA1 (10 * vp.ell) vp.frp.w m₂ clsIdx clsVal
    PoolInv pL (activeLoc.erase tailLoc)
      (vbaAux1 vp m₃ hdrIdx % 2 ^ (5 * vp.ell))
      (vbaAux1 vp m₃ hdrIdx / 2 ^ (5 * vp.ell))
      (fun lp => vbaAux1 vp m₃ (hdrIdx + pL + lp) / pL) ∧
    (∀ lp < pL, vbaAux1 vp m₃ (hdrIdx + pL + lp) % pL = vbaAux1 vp s.mem (hdrIdx + pL + lp) % pL) ∧
    vbaAux1 vp m₃ clsIdx = clsVal ∧
    (∀ idx < vp.numCubbies * (2 * pL),
      idx ≠ metaIdx → idx ≠ hdrIdx → idx ≠ clsIdx → vbaAux1 vp m₃ idx = vbaAux1 vp s.mem idx) ∧
    (∀ off < 2,
      m₃ (vp.frp.base + 16 + 2 * vp.instIdx + off) =
        s.mem (vp.frp.base + 16 + 2 * vp.instIdx + off)) ∧
    (∀ sc < vbaNumSc vp, vbaScDir vp m₃ sc = vbaScDir vp s.mem sc) ∧
    (∀ fc' < vp.numCubbies, ∀ lp < pL, vbaPageGOff vp m₃ fc' lp = vbaPageGOff vp s.mem fc' lp) ∧
    (∀ g < vp.maxPages, ∀ bOff len, len ≤ vp.frp.w → bOff + len ≤ vbaPageBits vp.ell →
      vbaReadPageSlice vp m₃ (vp.instIdx * vp.maxPages + g) bOff len =
        vbaReadPageSlice vp s.mem (vp.instIdx * vp.maxPages + g) bOff len) := by
  intro pL hdrIdx clsIdx metaIdx baseA1 prevLoc newMeta newHdr clsVal m₁ m₂ m₃
  have hw := hctx.env.w_pos
  have hpL_pos : 0 < pL := Nat.two_pow_pos _
  have hprev_lt : prevLoc < pL := Nat.mod_lt _ hpL_pos
  have htl_lt : tailLoc < pL := hpoolL.mem_lt htl_act
  obtain ⟨hnewMeta_lt, hnewHdr_lt, hclsVal_lt, hmeta_lt_N, hhdr_lt_N, hcls_lt_N, _⟩ :=
    vbaRecycleTailLocalGenProg_bounds hctx hfc hcM hcntNew htl_lt
  have hne_hm : hdrIdx ≠ metaIdx := by
    dsimp only [metaIdx]
    omega
  have hne_hc : hdrIdx ≠ clsIdx := by
    dsimp only [clsIdx]
    omega
  have hne_mc : metaIdx ≠ clsIdx := by
    dsimp only [metaIdx, clsIdx]
    omega
  have hm3_cls : vbaAux1 vp m₃ clsIdx = clsVal :=
    readPacked_writePacked_self baseA1 (10 * vp.ell) vp.frp.w m₂ clsIdx hclsVal_lt
  have hm3_hdr : vbaAux1 vp m₃ hdrIdx = newHdr :=
    (readPacked_writePacked_of_ne hw _ hne_hc _).trans
      (readPacked_writePacked_self baseA1 (10 * vp.ell) vp.frp.w m₁ hdrIdx hnewHdr_lt)
  have hm3_meta : vbaAux1 vp m₃ metaIdx = newMeta :=
    (readPacked_writePacked_of_ne hw _ hne_mc _).trans
      ((readPacked_writePacked_of_ne hw _ hne_hm.symm _).trans
        (readPacked_writePacked_self baseA1 (10 * vp.ell) vp.frp.w s.mem metaIdx hnewMeta_lt))
  have hm3_oth : ∀ idx, idx ≠ metaIdx → idx ≠ hdrIdx → idx ≠ clsIdx →
      vbaAux1 vp m₃ idx = vbaAux1 vp s.mem idx := fun idx h1 h2 h3 =>
    (readPacked_writePacked_of_ne hw _ h3 _).trans
      ((readPacked_writePacked_of_ne hw _ h2 _).trans
        (readPacked_writePacked_of_ne hw _ h1 _))
  have hell := hctx.env.ell_ge
  have htl5 : tailLoc + 1 < 2 ^ (5 * vp.ell) := by
    have : tailLoc < 2 ^ (4 * vp.ell) := htl_lt
    exact (by omega : tailLoc + 1 ≤ 2 ^ (4 * vp.ell)).trans_lt
      (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have hoth_lp : ∀ lp, lp ≠ tailLoc →
      vbaAux1 vp m₃ (hdrIdx + pL + lp) = vbaAux1 vp s.mem (hdrIdx + pL + lp) := fun lp hl =>
    hm3_oth (hdrIdx + pL + lp) (by
      dsimp only [metaIdx]
      omega) (by omega) (by
      dsimp only [clsIdx]
      omega)
  have hpool_new : PoolInv pL (activeLoc.erase tailLoc)
      (vbaAux1 vp m₃ hdrIdx % 2 ^ (5 * vp.ell)) (vbaAux1 vp m₃ hdrIdx / 2 ^ (5 * vp.ell))
      (fun lp => vbaAux1 vp m₃ (hdrIdx + pL + lp) / pL) := by
    obtain ⟨_, hfree⟩ := hpoolL.free htl_act
    rw [hm3_hdr, (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt htl5),
      (Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)).trans
        (by rw [Nat.div_eq_of_lt htl5, zero_add])]
    refine hfree.congr_next fun lp _ _ => ?_
    by_cases hl : lp = tailLoc
    · rw [hl, Function.update_self, hm3_meta, (Nat.add_mul_div_right _ _ hpL_pos).trans
        (by rw [Nat.div_eq_of_lt hprev_lt, zero_add])]
    · rw [Function.update_of_ne hl, hoth_lp lp hl]
  refine ⟨hpool_new, fun lp hlp => ?_, hm3_cls, fun idx _ h1 h2 h3 => hm3_oth idx h1 h2 h3,
    vbaRecycleTailLocalGenProg_frame hctx hmeta_lt_N hhdr_lt_N hcls_lt_N⟩
  by_cases hl : lp = tailLoc
  · rw [hl, hm3_meta]
    exact (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt hprev_lt)
  · rw [hoth_lp lp hl]

/-- `Memory.FramedTriple` specification for `vbaRecycleTailLocalGenProg`: unlinks `tailLoc` from
class `c`, pushes it onto cubby `fc`'s local free list, and updates the class count/tail descriptor
with `memoryCost ≤ 16` (`O(memoryCost + 1)` native instructions via `RealizesBounded`) over
`vbaOwnedWords vp`. -/
theorem vbaRecycleTailLocalGenProg_framedTriple {vp : VBAParams} {s : Memory.State}
    {fc c cntNew tailLoc : ℕ} {activeLoc : Finset ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    (hfc : fc < vp.numCubbies) (hcM : c ≤ vbaCMax vp.frp.b) (hcntNew : cntNew < 2 ^ (6 * vp.ell))
    (htl_act : tailLoc ∈ activeLoc)
    (hpoolL : PoolInv (vbaPLocal vp.ell) activeLoc
      (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell)) % 2 ^ (5 * vp.ell))
      (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell)) / 2 ^ (5 * vp.ell))
      (fun lp => vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) /
        vbaPLocal vp.ell)) :
    let pL := vbaPLocal vp.ell
    let hdrIdx := fc * (2 * pL)
    let clsIdx := hdrIdx + (1 + c)
    let metaIdx := hdrIdx + pL + tailLoc
    Memory.FramedTriple vp.frp.w s
      (vbaRecycleTailLocalGenProg
        ⟨vp.frp.base, vp.offAux + vp.regWords, vp.ell, vp.frp.w, vp.numCubbies, fc, c,
          cntNew, tailLoc⟩)
      16 (vbaOwnedWords vp)
      fun _ s' =>
        VBAModifiesOnly vp s s' ∧
        PoolInv pL (activeLoc.erase tailLoc)
          (vbaAux1 vp s'.mem hdrIdx % 2 ^ (5 * vp.ell))
          (vbaAux1 vp s'.mem hdrIdx / 2 ^ (5 * vp.ell))
          (fun lp => vbaAux1 vp s'.mem (hdrIdx + pL + lp) / pL) ∧
        (∀ lp < pL,
          vbaAux1 vp s'.mem (hdrIdx + pL + lp) % pL =
            vbaAux1 vp s.mem (hdrIdx + pL + lp) % pL) ∧
        vbaAux1 vp s'.mem clsIdx =
          (if cntNew = 0 then 0 else cntNew + (vbaAux1 vp s.mem metaIdx % pL) * 2 ^ (6 * vp.ell)) ∧
        (∀ idx < vp.numCubbies * (2 * pL),
          idx ≠ metaIdx → idx ≠ hdrIdx → idx ≠ clsIdx →
          vbaAux1 vp s'.mem idx = vbaAux1 vp s.mem idx) ∧
        (∀ off < 2,
          s'.mem (vp.frp.base + 16 + 2 * vp.instIdx + off) =
            s.mem (vp.frp.base + 16 + 2 * vp.instIdx + off)) ∧
        (∀ sc < vbaNumSc vp, vbaScDir vp s'.mem sc = vbaScDir vp s.mem sc) ∧
        (∀ fc' < vp.numCubbies, ∀ lp < pL,
          vbaPageGOff vp s'.mem fc' lp = vbaPageGOff vp s.mem fc' lp) ∧
        (∀ g < vp.maxPages, ∀ bOff len, len ≤ vp.frp.w → bOff + len ≤ vbaPageBits vp.ell →
          vbaReadPageSlice vp s'.mem (vp.instIdx * vp.maxPages + g) bOff len =
            vbaReadPageSlice vp s.mem (vp.instIdx * vp.maxPages + g) bOff len) := by
  intro pL hdrIdx clsIdx metaIdx
  obtain ⟨_, h10e, _, _, _, _, _, _, _⟩ := vbaEnv_arith hctx.env
  have hr1 := hctx.env.w_eq ▸ hctx.env.aux1_le_reg
  have htl_lt := hpoolL.mem_lt htl_act
  obtain ⟨_, _, _, hmeta_lt, hhdr_lt, hcls_lt, hc_pL⟩ :=
    vbaRecycleTailLocalGenProg_bounds hctx hfc hcM hcntNew htl_lt (mem := s.mem)
  have h_hi5 : vbaAux1 vp s.mem hdrIdx >>> (5 * vp.ell) &&& (2 ^ (5 * vp.ell) - 1) =
      vbaAux1 vp s.mem hdrIdx / 2 ^ (5 * vp.ell) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact (readPacked_lt _ _ _ _ _).trans_eq (congrArg (2 ^ ·) (by omega))
  rw [vbaRecycleTailLocalGenProg_eq]
  simp only [pure_bind, Nat.one_shiftLeft, h10e, hfc,
    show c < 2 ^ (4 * vp.ell) from lt_of_lt_of_le (by omega) hc_pL.le,
    show 1 + c < 2 ^ (4 * vp.ell) from hc_pL, hcntNew,
    show tailLoc < 2 ^ (4 * vp.ell) from htl_lt, and_self, ↓reduceIte]
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  · have hr_meta := ft_readAux1 hctx hmeta_lt hr1
    have hr_hdr := ft_readAux1 hctx hhdr_lt hr1
    framed_triple_step
    framed_triple_step
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
      h_hi5, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    let v₁ := vbaAux1 vp s.mem metaIdx % pL +
      vbaAux1 vp s.mem hdrIdx % 2 ^ (5 * vp.ell) * 2 ^ (4 * vp.ell)
    let v₂ := tailLoc + 1 + vbaAux1 vp s.mem hdrIdx / 2 ^ (5 * vp.ell) * 2 ^ (5 * vp.ell)
    let v₃ := if cntNew = 0 then 0 else cntNew + vbaAux1 vp s.mem metaIdx % pL * 2 ^ (6 * vp.ell)
    obtain ⟨hmod₁, hwf₁, hw₁⟩ := ft_writeAux1 hctx hwf h10e.le hmeta_lt hr1 (val := v₁)
    obtain ⟨hmod₂, hwf₂, hw₂⟩ :=
      ft_writeAux1 (hctx.of_mod hmod₁) hwf₁ h10e.le hhdr_lt hr1 (val := v₂)
    obtain ⟨hmod₃, -, hw₃⟩ :=
      ft_writeAux1 ((hctx.of_mod hmod₁).of_mod hmod₂) hwf₂ h10e.le hcls_lt hr1 (val := v₃)
    have hmod := (hmod₁.trans hmod₂).trans hmod₃
    have hpost := vbaRecycleTailLocalGenProg_post hctx hfc hcM hcntNew htl_act hpoolL
    framed_triple_step
    framed_triple_step
    have hif : (if cntNew = 0 then
          writePackedGenProg ((((vp.frp.base, vp.offAux + vp.regWords), (10 * vp.ell, vp.frp.w)),
            fc * (2 * 2 ^ (4 * vp.ell)) + (1 + c)), 0)
        else
          writePackedGenProg ((((vp.frp.base, vp.offAux + vp.regWords), (10 * vp.ell, vp.frp.w)),
            fc * (2 * 2 ^ (4 * vp.ell)) + (1 + c)),
            cntNew + vbaAux1 vp s.mem metaIdx % 2 ^ (4 * vp.ell) * 2 ^ (6 * vp.ell))) =
        writePackedGenProg ((((vp.frp.base, vp.offAux + vp.regWords), (10 * vp.ell, vp.frp.w)),
          clsIdx), v₃) := by
      by_cases h0 : cntNew = 0 <;> simp only [h0, ↓reduceIte, v₃, clsIdx, hdrIdx, pL, vbaPLocal]
    rw [hif]
    exact hw₃.mono le_rfl fun _ _ ⟨_, ht⟩ => ht ▸ ⟨hmod, hpost⟩
  · omega

/-- `Memory.FramedTriple` specification for `vbaReadTailInfoGenProg`: reads
`((cnt, tailLoc), (tailGOff, tailSlab))` for size class `c` in cubby `fc` with `memoryCost ≤ 6`
(`O(memoryCost + 1)` native instructions via `RealizesBounded`) and frame `∅`. -/
theorem vbaReadTailInfoGenProg_framedTriple {vp : VBAParams} {s : Memory.State} {fc c : ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hfc : fc < vp.numCubbies) (hc1 : 1 ≤ c)
    (hcM : c ≤ vbaCMax vp.frp.b)
    (hcnt_pos : 0 < vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell))
    (htg_lt : vbaPageGOff vp s.mem fc
      (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) / 2 ^ (6 * vp.ell)) <
      vp.maxPages) :
    let raw := vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c)
    let cnt := raw % 2 ^ (6 * vp.ell)
    let tailLoc := raw / 2 ^ (6 * vp.ell)
    let tailGOff := vbaPageGOff vp s.mem fc tailLoc
    let slabW := vbaSlabBits vp.ell c
    let cap := vbaPageBits vp.ell / slabW
    Memory.FramedTriple vp.frp.w s
      (vbaReadTailInfoGenProg
        ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.ell,
          vp.numCubbies, vp.instIdx, vp.maxPages, fc, c⟩)
      6 ∅
      fun res s' =>
        s' = s ∧
        res = ((cnt, tailLoc), (tailGOff,
          vbaReadPageSlice vp s.mem (vp.instIdx * vp.maxPages + tailGOff)
            (((cnt - 1) % cap) * slabW) slabW)) := by
  intro raw cnt tailLoc tailGOff slabW cap
  obtain ⟨_, h10e, _, _, _, _, _, _, _⟩ := vbaEnv_arith hctx.env
  obtain ⟨_, _, hcap_pos⟩ := vbaSlabBits_lt_pageBits hctx.env hcM
  have hw := hctx.env.w_pos
  have hr1 := hctx.env.w_eq ▸ hctx.env.aux1_le_reg
  have hr2 := hctx.env.w_eq ▸ hctx.env.pgoff_le_reg
  have hcls_lt := vbaAux1_cls_idx_lt hctx.env.ell_ge hctx.env.b_le_pow_div hfc hcM
  have htl_lt : tailLoc < vbaPLocal vp.ell := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    exact (readPacked_lt _ _ _ _ _).trans_eq (by
      unfold vbaPLocal
      rw [← Nat.pow_add]
      congr 1
      omega)
  have hg_lt : fc * vbaPLocal vp.ell + tailLoc < vp.numCubbies * vbaPLocal vp.ell := by
    rw [Nat.mul_comm fc]
    exact Nat.mul_add_lt_mul_of_lt_of_lt hfc htl_lt
  have hbitEnd : ((cnt - 1) % cap) * slabW + slabW ≤ vbaPageBits vp.ell := by
    calc ((cnt - 1) % cap) * slabW + slabW = ((cnt - 1) % cap + 1) * slabW := by ring
      _ ≤ cap * slabW := Nat.mul_le_mul_right _ (Nat.mod_lt _ hcap_pos)
      _ ≤ vbaPageBits vp.ell := Nat.div_mul_le_self _ _
  have hdiv := pageSliceWordOff_page_le hw (instIdx := vp.instIdx) htg_lt
    (Nat.le_trans (Nat.le_add_right _ _) hbitEnd)
  have haM := hctx.env.w_eq ▸ hctx.haM
  have hfr_slice : (vp.frp.base + vp.offMeta) +
      pageSliceWordOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + tailGOff)
        (((cnt - 1) % cap) * slabW) + 1 < s.frontier := by
    have hdiv' := hdiv
    dsimp only [tailGOff, tailLoc, raw] at hdiv' ⊢
    omega
  have hrs := (framedTriple_readPageSliceGen (s := s) (d := ⟨vp.frp.base + vp.offMeta, vp.frp.w,
    vbaPageBits vp.ell, vp.instIdx * vp.maxPages + tailGOff,
    ((cnt - 1) % cap) * slabW, slabW⟩) rfl hfr_slice).mono le_rfl fun _ _ (h : _ ∧ _) =>
      And.intro h.2 h.1
  rw [vbaReadTailInfoGenProg_eq]
  simp only [pure_bind, Nat.one_shiftLeft, h10e, hfc, hc1, show c ≤ vp.frp.b / 16 + 1 from hcM,
    and_self, ↓reduceIte]
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  · have hr_cls := ft_readAux1 hctx hcls_lt hr1
    framed_triple_step
    rw [show vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) = raw from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (show raw / 2 ^ (6 * vp.ell) < 2 ^ (4 * vp.ell) from htl_lt)]
    simp only [show 0 < raw % 2 ^ (6 * vp.ell) from hcnt_pos,
      show 0 < 2 ^ (3 * vp.ell) / (40 * c + 6 * vp.ell) from hcap_pos, and_self, ↓reduceIte]
    have hr_g := ft_readAux hctx (r := 2) (by decide) hg_lt hr2
    framed_triple_step
    rw [show readPacked (vp.frp.base + vp.offAux + 2 * vp.regWords) (vbaPtrBits vp) vp.frp.w
        s.mem (fc * vbaPLocal vp.ell + tailLoc) = tailGOff from rfl]
    simp only [show tailGOff < vp.maxPages from htg_lt,
      show ((raw % 2 ^ (6 * vp.ell) - 1) % (2 ^ (3 * vp.ell) / (40 * c + 6 * vp.ell))) *
          (40 * c + 6 * vp.ell) + (40 * c + 6 * vp.ell) ≤ 2 ^ (3 * vp.ell) from hbitEnd,
      and_self, ↓reduceIte]
    framed_triple
  · omega

private theorem vba_tailSc_lt {vp : VBAParams} {sc tailOwn : ℕ}
    (hsc : sc < vbaNumSc vp) (htailOwn_lt : tailOwn < vbaScPerCubby vp) :
    (sc / vbaScPerCubby vp) * vbaScPerCubby vp + tailOwn < vbaNumSc vp := by
  rw [vbaNumSc, Nat.mul_comm (sc / vbaScPerCubby vp)]
  exact Nat.mul_add_lt_mul_of_lt_of_lt
    (Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hsc)) htailOwn_lt

private theorem vbaSwapAndClearScGenProg_post_frame {vp : VBAParams} {s : Memory.State}
    {sc hOld tailSlab : ℕ} (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hsc : sc < vbaNumSc vp)
    (hgOff_lt : vbaPageGOff vp s.mem (sc / vbaScPerCubby vp)
      ((hOld / 2 ^ vp.ell) % vbaPLocal vp.ell) < vp.maxPages)
    (hbitEnd : ((hOld / 2 ^ (5 * vp.ell)) % vbaPageBits vp.ell) *
      vbaSlabBits vp.ell (hOld % 2 ^ vp.ell) + vbaSlabBits vp.ell (hOld % 2 ^ vp.ell) ≤
      vbaPageBits vp.ell)
    (htailOwn_lt : tailSlab / 2 ^ (40 * (hOld % 2 ^ vp.ell)) < vbaScPerCubby vp) :
    let scPerC := vbaScPerCubby vp
    let fc := sc / scPerC
    let c := hOld % 2 ^ vp.ell
    let locP := (hOld / 2 ^ vp.ell) % vbaPLocal vp.ell
    let sl := (hOld / 2 ^ (5 * vp.ell)) % vbaPageBits vp.ell
    let slabW := vbaSlabBits vp.ell c
    let gOff := vbaPageGOff vp s.mem fc locP
    let tailSc := fc * scPerC + tailSlab / 2 ^ (40 * c)
    let m₁ := writeBitSlice (vp.frp.base + vp.offMeta)
      (pageSliceWordOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + gOff)
        (sl * slabW))
      (pageSliceBitOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + gOff)
        (sl * slabW))
      slabW vp.frp.w s.mem tailSlab
    let m₂ := writePacked (vp.frp.base + vp.offAux) (8 * vp.ell) vp.frp.w m₁ tailSc hOld
    let m₃ := writePacked (vp.frp.base + vp.offAux) (8 * vp.ell) vp.frp.w m₂ sc 0
    (∀ off < 2,
      m₃ (vp.frp.base + 16 + 2 * vp.instIdx + off) =
        s.mem (vp.frp.base + 16 + 2 * vp.instIdx + off)) ∧
    (∀ idx < vp.numCubbies * (2 * vbaPLocal vp.ell), vbaAux1 vp m₃ idx = vbaAux1 vp s.mem idx) ∧
    (∀ fc' < vp.numCubbies, ∀ lp < vbaPLocal vp.ell,
      vbaPageGOff vp m₃ fc' lp = vbaPageGOff vp s.mem fc' lp) := by
  intro scPerC fc c locP sl slabW gOff tailSc m₁ m₂ m₃
  have hfc : fc < vp.numCubbies := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hsc)
  have htailSc_lt : tailSc < vbaNumSc vp := vba_tailSc_lt hsc htailOwn_lt
  have hbit_le : sl * slabW ≤ vbaPageBits vp.ell := (Nat.le_add_right _ _).trans hbitEnd
  have h0_aux : vp.frp.base + vp.offAux = vp.frp.base + vp.offAux + 0 * vp.regWords := by
    rw [Nat.zero_mul, Nat.add_zero]
  refine ⟨fun off hoff => ?_, fun idx hidx => ?_, fun fc' hfc' lp hlp => ?_⟩
  · dsimp only [m₃, m₂, m₁]
    rw [h0_aux, vba_hdr_of_write_aux hctx.env hctx.disj hsc hoff,
      vba_hdr_of_write_aux hctx.env hctx.disj htailSc_lt hoff,
      vba_hdr_of_write_slice hctx.env hctx.disj hoff]
  · dsimp only [m₃, m₂, m₁]
    exact (vba_aux1_of_write_scDir hctx.env hsc hidx m₂).trans
      ((vba_aux1_of_write_scDir hctx.env htailSc_lt hidx m₁).trans
        (by
          unfold vbaAux1
          rw [show vp.frp.base + vp.offAux + vp.regWords =
            vp.frp.base + vp.offAux + 1 * vp.regWords by ring]
          exact vba_readPacked_of_write_slice hctx.env hctx.disj hgOff_lt hbit_le (r := 1)
            (by decide) hidx (hctx.env.w_eq ▸ hctx.env.aux1_le_reg) s.mem))
  · dsimp only [m₃, m₂, m₁]
    have hgI : fc' * vbaPLocal vp.ell + lp < vp.numCubbies * vbaPLocal vp.ell := by
      rw [Nat.mul_comm fc']
      exact Nat.mul_add_lt_mul_of_lt_of_lt hfc' hlp
    exact (vba_pageGOff_of_write_scDir hctx.env hsc hfc' hlp m₂).trans
      ((vba_pageGOff_of_write_scDir hctx.env htailSc_lt hfc' hlp m₁).trans
        (by
          unfold vbaPageGOff
          exact vba_readPacked_of_write_slice hctx.env hctx.disj hgOff_lt hbit_le (r := 2)
            (by decide) hgI (hctx.env.w_eq ▸ hctx.env.pgoff_le_reg) s.mem))

private theorem vbaSwapAndClearScGenProg_post_swap {vp : VBAParams} {s : Memory.State}
    {sc hOld tailSlab : ℕ} (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hsc : sc < vbaNumSc vp)
    (hhOld_lt : hOld < 2 ^ (8 * vp.ell))
    (hgOff_lt : vbaPageGOff vp s.mem (sc / vbaScPerCubby vp)
      ((hOld / 2 ^ vp.ell) % vbaPLocal vp.ell) < vp.maxPages)
    (hbitEnd : ((hOld / 2 ^ (5 * vp.ell)) % vbaPageBits vp.ell) *
      vbaSlabBits vp.ell (hOld % 2 ^ vp.ell) + vbaSlabBits vp.ell (hOld % 2 ^ vp.ell) ≤
      vbaPageBits vp.ell)
    (htailSlab_lt : tailSlab < 2 ^ vbaSlabBits vp.ell (hOld % 2 ^ vp.ell))
    (htailOwn_lt : tailSlab / 2 ^ (40 * (hOld % 2 ^ vp.ell)) < vbaScPerCubby vp)
    (hne_sc : tailSlab / 2 ^ (40 * (hOld % 2 ^ vp.ell)) ≠ sc % vbaScPerCubby vp) :
    let scPerC := vbaScPerCubby vp
    let fc := sc / scPerC
    let c := hOld % 2 ^ vp.ell
    let locP := (hOld / 2 ^ vp.ell) % vbaPLocal vp.ell
    let sl := (hOld / 2 ^ (5 * vp.ell)) % vbaPageBits vp.ell
    let slabW := vbaSlabBits vp.ell c
    let gOff := vbaPageGOff vp s.mem fc locP
    let tailSc := fc * scPerC + tailSlab / 2 ^ (40 * c)
    let m₁ := writeBitSlice (vp.frp.base + vp.offMeta)
      (pageSliceWordOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + gOff)
        (sl * slabW))
      (pageSliceBitOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + gOff)
        (sl * slabW))
      slabW vp.frp.w s.mem tailSlab
    let m₂ := writePacked (vp.frp.base + vp.offAux) (8 * vp.ell) vp.frp.w m₁ tailSc hOld
    let m₃ := writePacked (vp.frp.base + vp.offAux) (8 * vp.ell) vp.frp.w m₂ sc 0
    vbaScDir vp m₃ sc = 0 ∧
    vbaReadPageSlice vp m₃ (vp.instIdx * vp.maxPages + gOff) (sl * slabW) slabW = tailSlab ∧
    vbaScDir vp m₃ tailSc = hOld ∧
    (∀ sc' < vbaNumSc vp, sc' ≠ sc → sc' ≠ tailSc → vbaScDir vp m₃ sc' = vbaScDir vp s.mem sc') ∧
    (∀ g' < vp.maxPages, ∀ bOff len, len ≤ vp.frp.w → bOff + len ≤ vbaPageBits vp.ell →
      (g' ≠ gOff ∨ bOff + len ≤ sl * slabW ∨ sl * slabW + slabW ≤ bOff) →
      vbaReadPageSlice vp m₃ (vp.instIdx * vp.maxPages + g') bOff len =
        vbaReadPageSlice vp s.mem (vp.instIdx * vp.maxPages + g') bOff len) := by
  intro scPerC fc c locP sl slabW gOff tailSc m₁ m₂ m₃
  have hw := hctx.env.w_pos
  have hscPerC := hctx.env.scPerCubby_pos
  have hfc : fc < vp.numCubbies := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hsc)
  have hsc_eq : fc * scPerC + sc % scPerC = sc := by
    dsimp only [fc]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod sc scPerC
  have htailSc_lt : tailSc < vbaNumSc vp := vba_tailSc_lt hsc htailOwn_lt
  have hne_t : tailSc ≠ sc := by
    rw [← hsc_eq]
    exact mul_add_ne_of_lt htailOwn_lt (Nat.mod_lt sc hscPerC) (Or.inr hne_sc)
  have hr0 := hctx.env.w_eq ▸ hctx.env.dir_le_reg
  have hbit_le : sl * slabW ≤ vbaPageBits vp.ell := (Nat.le_add_right _ _).trans hbitEnd
  refine ⟨readPacked_writePacked_self _ _ _ _ _ (Nat.two_pow_pos _), ?_, ?_,
    fun sc' hsc' h1 h2 => ?_, fun g' hg' bOff len _ hbE' hdisj => ?_⟩
  · dsimp only [m₃, m₂, m₁]
    rw [← Nat.add_zero (vp.frp.base + vp.offAux), ← Nat.zero_mul vp.regWords,
      vba_readSlice_of_write_aux hctx.env hctx.disj (r := 0) (by decide) hsc hr0 hgOff_lt
        hbit_le _,
      vba_readSlice_of_write_aux hctx.env hctx.disj (r := 0) (by decide) htailSc_lt hr0 hgOff_lt
        hbit_le _]
    exact readBitSlice_writeBitSlice_self _ _ _ _ _ _ htailSlab_lt
  · unfold vbaScDir
    dsimp only [m₃, m₂]
    rw [readPacked_writePacked_of_ne hw _ hne_t,
      readPacked_writePacked_self _ _ _ _ _ hhOld_lt]
  · unfold vbaScDir
    dsimp only [m₃, m₂, m₁]
    rw [readPacked_writePacked_of_ne hw _ h1, readPacked_writePacked_of_ne hw _ h2,
      ← Nat.add_zero (vp.frp.base + vp.offAux), ← Nat.zero_mul vp.regWords]
    exact vba_readPacked_of_write_slice hctx.env hctx.disj hgOff_lt hbit_le (r := 0) (by decide)
      hsc' hr0 s.mem
  · dsimp only [m₃, m₂, m₁]
    rw [← Nat.add_zero (vp.frp.base + vp.offAux), ← Nat.zero_mul vp.regWords,
      vba_readSlice_of_write_aux hctx.env hctx.disj (r := 0) (by decide) hsc hr0 hg'
        ((Nat.le_add_right _ _).trans hbE') _,
      vba_readSlice_of_write_aux hctx.env hctx.disj (r := 0) (by decide) htailSc_lt hr0 hg'
        ((Nat.le_add_right _ _).trans hbE') _]
    by_cases hgg : g' = gOff
    · subst hgg
      have hdisj_b : bOff + len ≤ sl * slabW ∨ sl * slabW + slabW ≤ bOff :=
        hdisj.resolve_left (not_not.mpr rfl)
      have hbo₁ := (pageSliceBitOff_eq_mod hw (vbaPageBits vp.ell)
        (vp.instIdx * vp.maxPages + gOff) bOff).symm ▸ Nat.mod_lt _ hw
      have hbo₂ := (pageSliceBitOff_eq_mod hw (vbaPageBits vp.ell)
        (vp.instIdx * vp.maxPages + gOff) (sl * slabW)).symm ▸ Nat.mod_lt _ hw
      refine readBitSlice_writeBitSlice_of_disjoint hbo₂ hbo₁ ?_ s.mem tailSlab
      rw [pageSliceWordOff_mul_add_bitOff, pageSliceWordOff_mul_add_bitOff]
      rcases hdisj_b with h1 | h2
      · right
        omega
      · left
        omega
    · exact vba_readSlice_diff_page hctx.env hgg hbE' hbitEnd s.mem

private theorem vbaSwapAndClearScGenProg_swap_branch {vp : VBAParams} {s : Memory.State}
    {sc hOld tailSlab : ℕ} (hctx : VBAWriteCtx vp.frp.w vp s.frontier)
    (hwf : Memory.WellFormed vp.frp.w s) (hsc : sc < vbaNumSc vp)
    (hhOld_lt : hOld < 2 ^ (8 * vp.ell)) (hcM : hOld % 2 ^ vp.ell ≤ vbaCMax vp.frp.b)
    (hgOff_lt : vbaPageGOff vp s.mem (sc / vbaScPerCubby vp)
      ((hOld / 2 ^ vp.ell) % vbaPLocal vp.ell) < vp.maxPages)
    (hbitEnd : ((hOld / 2 ^ (5 * vp.ell)) % vbaPageBits vp.ell) *
      vbaSlabBits vp.ell (hOld % 2 ^ vp.ell) + vbaSlabBits vp.ell (hOld % 2 ^ vp.ell) ≤
      vbaPageBits vp.ell)
    (htailSlab_lt : tailSlab < 2 ^ vbaSlabBits vp.ell (hOld % 2 ^ vp.ell))
    (htailOwn_lt : tailSlab / 2 ^ (40 * (hOld % 2 ^ vp.ell)) < vbaScPerCubby vp)
    (hne : tailSlab / 2 ^ (40 * (hOld % 2 ^ vp.ell)) ≠ sc % vbaScPerCubby vp) :
    let scPerC := vbaScPerCubby vp
    let fc := sc / scPerC
    let c := hOld % 2 ^ vp.ell
    let locP := (hOld / 2 ^ vp.ell) % vbaPLocal vp.ell
    let sl := (hOld / 2 ^ (5 * vp.ell)) % vbaPageBits vp.ell
    let slabW := vbaSlabBits vp.ell c
    let gOff := vbaPageGOff vp s.mem fc locP
    let tailSc := fc * scPerC + tailSlab / 2 ^ (40 * c)
    Memory.FramedTriple vp.frp.w s
      (do
        let gOffV ← readPackedGenProg (((vp.frp.base, vp.offAux + 2 * vp.regWords),
          (64 * vp.frp.b, vp.frp.w)), fc * 2 ^ (4 * vp.ell) + locP)
        if gOffV < vp.maxPages ∧ sl * slabW + slabW ≤ 2 ^ (3 * vp.ell) then do
          writePageSliceGenProg (⟨vp.frp.base + vp.offMeta, vp.frp.w, 2 ^ (3 * vp.ell),
            vp.instIdx * vp.maxPages + gOffV, sl * slabW, slabW⟩, tailSlab)
          writePackedGenProg ((((vp.frp.base, vp.offAux), (8 * vp.ell, vp.frp.w)),
            tailSc), hOld)
          writePackedGenProg ((((vp.frp.base, vp.offAux), (8 * vp.ell, vp.frp.w)), sc), 0)
        else
          writePackedGenProg ((((vp.frp.base, vp.offAux), (8 * vp.ell, vp.frp.w)), sc), 0))
      14 (vbaOwnedWords vp)
      fun _ s' =>
        VBAModifiesOnly vp s s' ∧
        (∀ off < 2,
          s'.mem (vp.frp.base + 16 + 2 * vp.instIdx + off) =
            s.mem (vp.frp.base + 16 + 2 * vp.instIdx + off)) ∧
        (∀ idx < vp.numCubbies * (2 * vbaPLocal vp.ell),
          vbaAux1 vp s'.mem idx = vbaAux1 vp s.mem idx) ∧
        (∀ fc' < vp.numCubbies, ∀ lp < vbaPLocal vp.ell,
          vbaPageGOff vp s'.mem fc' lp = vbaPageGOff vp s.mem fc' lp) ∧
        vbaScDir vp s'.mem sc = 0 ∧
        (vbaReadPageSlice vp s'.mem (vp.instIdx * vp.maxPages + gOff) (sl * slabW) slabW =
          tailSlab ∧ vbaScDir vp s'.mem tailSc = hOld) ∧
        (∀ sc' < vbaNumSc vp, sc' ≠ sc → sc' ≠ tailSc →
          vbaScDir vp s'.mem sc' = vbaScDir vp s.mem sc') ∧
        (∀ g' < vp.maxPages, ∀ bOff len, len ≤ vp.frp.w → bOff + len ≤ vbaPageBits vp.ell →
          (g' ≠ gOff ∨ bOff + len ≤ sl * slabW ∨ sl * slabW + slabW ≤ bOff) →
          vbaReadPageSlice vp s'.mem (vp.instIdx * vp.maxPages + g') bOff len =
            vbaReadPageSlice vp s.mem (vp.instIdx * vp.maxPages + g') bOff len) := by
  intro scPerC fc c locP sl slabW gOff tailSc
  obtain ⟨hw2, _, _, _, _, _, _, _, _⟩ := vbaEnv_arith hctx.env
  obtain ⟨_, hsl_w, _⟩ := vbaSlabBits_lt_pageBits hctx.env hcM
  have hw := hctx.env.w_pos
  have he8_w : 8 * vp.ell < vp.frp.w := by
    have := hctx.env.ell_mul_lt_b
    have := hctx.env.ptrBits_lt_w
    have := hctx.env.w_eq
    omega
  have hfc : fc < vp.numCubbies := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hsc)
  have hr0 := hctx.env.w_eq ▸ hctx.env.dir_le_reg
  have hr2 := hctx.env.w_eq ▸ hctx.env.pgoff_le_reg
  have hlocP_lt : locP < vbaPLocal vp.ell := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hgI : fc * vbaPLocal vp.ell + locP < vp.numCubbies * vbaPLocal vp.ell := by
    rw [Nat.mul_comm fc]
    exact Nat.mul_add_lt_mul_of_lt_of_lt hfc hlocP_lt
  have htailSc_lt : tailSc < vbaNumSc vp := vba_tailSc_lt hsc htailOwn_lt
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  · have hr_gOff := ft_readAux hctx (r := 2) (by decide) hgI hr2
    framed_triple_step
    rw [show readPacked (vp.frp.base + vp.offAux + 2 * vp.regWords) (vbaPtrBits vp) vp.frp.w
      s.mem (fc * vbaPLocal vp.ell + locP) = gOff from rfl]
    simp only [show gOff < vp.maxPages from hgOff_lt,
      show sl * slabW + slabW ≤ 2 ^ (3 * vp.ell) from hbitEnd, and_self, ↓reduceIte]
    let wOff := pageSliceWordOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + gOff)
      (sl * slabW)
    let bOff := pageSliceBitOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + gOff)
      (sl * slabW)
    let s₁ : Memory.State := ⟨writeBitSlice (vp.frp.base + vp.offMeta) wOff bOff slabW vp.frp.w
      s.mem tailSlab, s.frontier⟩
    let s₂ : Memory.State := ⟨writePacked (vp.frp.base + vp.offAux + 0 * vp.regWords) (8 * vp.ell)
      vp.frp.w s₁.mem tailSc hOld, s.frontier⟩
    have hw₁ := ft_writeMetaSlice hctx hwf (val := tailSlab) hgOff_lt hsl_w hbitEnd
    have hmod₁ := VBAModifiesOnly.of_writePageSlice (s := s) hw2 (val := tailSlab) hgOff_lt hbitEnd
    have hwf₁ : Memory.WellFormed vp.frp.w s₁ := by
      obtain ⟨⟨_, hs₁⟩, h⟩ := (hw₁.wellFormed hwf).post
      rwa [hs₁] at h
    have hctx₂ := hctx.of_mod hmod₁
    rw [show vp.offAux = vp.offAux + 0 * vp.regWords by rw [Nat.zero_mul, Nat.add_zero]]
    have hw₂ := ft_writeAux hctx₂ hwf₁ (r := 0) (val := hOld) (by decide) he8_w.le htailSc_lt hr0
    have hmod₂ := VBAModifiesOnly.of_writePacked_aux (s := s₁) hw (r := 0) (val := hOld) (by decide)
      htailSc_lt hr0
    have hwf₂ : Memory.WellFormed vp.frp.w s₂ := by
      obtain ⟨⟨_, hs₂⟩, h⟩ := (hw₂.wellFormed hwf₁).post
      rwa [hs₂] at h
    have hw₃ := ft_writeAux (hctx₂.of_mod hmod₂) hwf₂ (r := 0) (val := 0) (by decide)
      he8_w.le hsc hr0
    have hfr := vbaSwapAndClearScGenProg_post_frame hctx hsc hgOff_lt hbitEnd htailOwn_lt
    have hp := vbaSwapAndClearScGenProg_post_swap hctx hsc hhOld_lt hgOff_lt hbitEnd
      htailSlab_lt htailOwn_lt hne
    have hmod : VBAModifiesOnly vp s _ := (hmod₁.trans hmod₂).trans
      (VBAModifiesOnly.of_writePacked_aux (s := s₂) hw (r := 0) (val := 0) (by decide) hsc hr0)
    framed_triple
    dsimp only [s₂] at hmod
    simp only [Nat.zero_mul, Nat.add_zero] at hfr hp hmod ⊢
    exact ⟨hmod, hfr.1, hfr.2.1, hfr.2.2, hp.1, ⟨hp.2.1, hp.2.2.1⟩, hp.2.2.2.1, hp.2.2.2.2⟩
  · omega

/-- `Memory.FramedTriple` specification for `vbaSwapAndClearScGenProg`: when
`tailOwnerLoc ≠ locSc`, moves `tailSlab` into `sc`'s slot and updates `vbaScDir` at `tailSc`,
then clears `vbaScDir` at `sc` to `0` with `memoryCost ≤ 14` (`O(memoryCost + 1)` native
instructions via `RealizesBounded`) over `vbaOwnedWords vp`. -/
theorem vbaSwapAndClearScGenProg_framedTriple {vp : VBAParams} {s : Memory.State}
    {sc hOld tailSlab : ℕ} (hctx : VBAWriteCtx vp.frp.w vp s.frontier)
    (hwf : Memory.WellFormed vp.frp.w s) (hsc : sc < vbaNumSc vp)
    (hhOld_lt : hOld < 2 ^ (8 * vp.ell)) (hc1 : 1 ≤ hOld % 2 ^ vp.ell)
    (hcM : hOld % 2 ^ vp.ell ≤ vbaCMax vp.frp.b)
    (hgOff_lt : vbaPageGOff vp s.mem (sc / vbaScPerCubby vp)
      ((hOld / 2 ^ vp.ell) % vbaPLocal vp.ell) < vp.maxPages)
    (hbitEnd : ((hOld / 2 ^ (5 * vp.ell)) % vbaPageBits vp.ell) *
      vbaSlabBits vp.ell (hOld % 2 ^ vp.ell) + vbaSlabBits vp.ell (hOld % 2 ^ vp.ell) ≤
      vbaPageBits vp.ell)
    (htailSlab_lt : tailSlab < 2 ^ vbaSlabBits vp.ell (hOld % 2 ^ vp.ell))
    (htailOwn_lt : tailSlab / 2 ^ (40 * (hOld % 2 ^ vp.ell)) < vbaScPerCubby vp) :
    let scPerC := vbaScPerCubby vp
    let fc := sc / scPerC
    let locSc := sc % scPerC
    let c := hOld % 2 ^ vp.ell
    let locP := (hOld / 2 ^ vp.ell) % vbaPLocal vp.ell
    let sl := (hOld / 2 ^ (5 * vp.ell)) % vbaPageBits vp.ell
    let slabW := vbaSlabBits vp.ell c
    let gOff := vbaPageGOff vp s.mem fc locP
    let tailOwn := tailSlab / 2 ^ (40 * c)
    let tailSc := fc * scPerC + tailOwn
    Memory.FramedTriple vp.frp.w s
      (vbaSwapAndClearScGenProg
        ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.G, vp.ell,
          vp.numCubbies, vp.instIdx, vp.maxPages, sc, hOld, tailSlab⟩)
      14 (vbaOwnedWords vp)
      fun _ s' =>
        VBAModifiesOnly vp s s' ∧
        (∀ off < 2,
          s'.mem (vp.frp.base + 16 + 2 * vp.instIdx + off) =
            s.mem (vp.frp.base + 16 + 2 * vp.instIdx + off)) ∧
        (∀ idx < vp.numCubbies * (2 * vbaPLocal vp.ell),
          vbaAux1 vp s'.mem idx = vbaAux1 vp s.mem idx) ∧
        (∀ fc' < vp.numCubbies, ∀ lp < vbaPLocal vp.ell,
          vbaPageGOff vp s'.mem fc' lp = vbaPageGOff vp s.mem fc' lp) ∧
        vbaScDir vp s'.mem sc = 0 ∧
        (tailOwn ≠ locSc →
          vbaReadPageSlice vp s'.mem (vp.instIdx * vp.maxPages + gOff) (sl * slabW) slabW =
            tailSlab ∧
          vbaScDir vp s'.mem tailSc = hOld) ∧
        (∀ sc' < vbaNumSc vp, sc' ≠ sc → (tailOwn ≠ locSc → sc' ≠ tailSc) →
          vbaScDir vp s'.mem sc' = vbaScDir vp s.mem sc') ∧
        (∀ g' < vp.maxPages, ∀ bOff len, len ≤ vp.frp.w → bOff + len ≤ vbaPageBits vp.ell →
          (tailOwn ≠ locSc → g' ≠ gOff ∨ bOff + len ≤ sl * slabW ∨ sl * slabW + slabW ≤ bOff) →
          vbaReadPageSlice vp s'.mem (vp.instIdx * vp.maxPages + g') bOff len =
            vbaReadPageSlice vp s.mem (vp.instIdx * vp.maxPages + g') bOff len) := by
  intro scPerC fc locSc c locP sl slabW gOff tailOwn tailSc
  have hw := hctx.env.w_pos
  have he8_w : 8 * vp.ell < vp.frp.w := by
    have := hctx.env.ell_mul_lt_b
    have := hctx.env.ptrBits_lt_w
    have := hctx.env.w_eq
    omega
  have hG_pos : 0 < vp.G := by
    have := hctx.env.G_ge
    omega
  have hscPerC := hctx.env.scPerCubby_pos
  have hfc : fc < vp.numCubbies := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hsc)
  have hr0 := hctx.env.w_eq ▸ hctx.env.dir_le_reg
  rw [vbaSwapAndClearScGenProg_eq]
  simp only [pure_bind, Nat.one_shiftLeft, he8_w, hG_pos,
    show 0 < 2 ^ (6 * vp.ell) / vp.G from hscPerC,
    show sc < vp.numCubbies * (2 ^ (6 * vp.ell) / vp.G) from hsc,
    Nat.and_two_pow_sub_one_eq_mod,
    show sc / (2 ^ (6 * vp.ell) / vp.G) < vp.numCubbies from hfc,
    show 1 ≤ hOld % 2 ^ vp.ell from hc1,
    show hOld % 2 ^ vp.ell ≤ vp.frp.b / 16 + 1 from hcM,
    and_self, ↓reduceIte, Nat.shiftRight_eq_div_pow,
    show tailSlab / 2 ^ (40 * (hOld % 2 ^ vp.ell)) < 2 ^ (6 * vp.ell) / vp.G from htailOwn_lt,
    and_true]
  by_cases hne : tailOwn ≠ locSc
  · simp only [eq_true (show tailSlab / 2 ^ (40 * (hOld % 2 ^ vp.ell)) ≠
        sc % (2 ^ (6 * vp.ell) / vp.G) from hne), ↓reduceIte, Nat.mod_eq_of_lt hhOld_lt]
    exact (vbaSwapAndClearScGenProg_swap_branch hctx hwf hsc hhOld_lt hcM hgOff_lt hbitEnd
      htailSlab_lt htailOwn_lt hne).mono le_rfl fun _ _ h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun _ => h.2.2.2.2.2.1,
        fun sc' h1 h2 h3 => h.2.2.2.2.2.2.1 sc' h1 h2 (h3 hne),
        fun g' hg' bOff len hl hb hd => h.2.2.2.2.2.2.2 g' hg' bOff len hl hb (hd hne)⟩
  · simp only [eq_false (show ¬(tailSlab / 2 ^ (40 * (hOld % 2 ^ vp.ell)) ≠
        sc % (2 ^ (6 * vp.ell) / vp.G)) from hne), ↓reduceIte]
    rw [show vp.offAux = vp.offAux + 0 * vp.regWords by rw [Nat.zero_mul, Nat.add_zero]]
    have hw_c := ft_writeAux hctx hwf (r := 0) (val := 0) (by decide) he8_w.le hsc hr0
    have hmod := VBAModifiesOnly.of_writePacked_aux (s := s) hw (r := 0) (val := 0) (by decide)
      hsc hr0
    framed_triple
    refine ⟨hmod, fun off hoff => vba_hdr_of_write_aux hctx.env hctx.disj hsc hoff s.mem,
      fun idx hidx => by
        rw [Nat.zero_mul, Nat.add_zero]
        exact vba_aux1_of_write_scDir hctx.env hsc hidx s.mem,
      fun fc' hfc' lp hlp => by
        rw [Nat.zero_mul, Nat.add_zero]
        exact vba_pageGOff_of_write_scDir hctx.env hsc hfc' hlp s.mem,
      by
        rw [Nat.zero_mul, Nat.add_zero]
        exact readPacked_writePacked_self _ _ _ _ _ (Nat.two_pow_pos _),
      fun hne' => (hne hne').elim,
      fun sc' hsc' h1 _ => by
        rw [Nat.zero_mul, Nat.add_zero]
        exact readPacked_writePacked_of_ne hw s.mem h1 0,
      fun g' hg' bOff len _ hbE _ => vba_readSlice_of_write_aux hctx.env hctx.disj (r := 0)
        (by decide) hsc hr0 hg' ((Nat.le_add_right _ _).trans hbE) s.mem⟩

/-- Closed non-vacuity check exercising `vbaFreeGlobalPageGenProg_framedTriple`. -/
private example : ∃ (vp : VBAParams) (s : Memory.State),
    Memory.FramedTriple 266369 s
      (vbaFreeGlobalPageGenProg
        ⟨vp.frp.base + 16 + 2 * vp.instIdx, vp.frp.base + vp.offMeta,
          vp.frp.w, vbaPageBits vp.ell, vp.instIdx * vp.maxPages, vp.maxPages,
          vbaPtrBits vp, 0⟩)
      6 (vbaOwnedWords vp) (fun _ s' => VBAModifiesOnly vp s s') := by
  let frp : FRTablesParams := ⟨0, 0, 0, 0, 4162, 0, 0, 266369⟩
  let vp : VBAParams := ⟨frp, 2, 65, 1, 64, 2 ^ 402, 64 + 3 * 2 ^ 402, 0, 1⟩
  let s : Memory.State := ⟨fun _ => 0, 64 + 3 * 2 ^ 402 + vbaPageBits 65 / 266369 + 2⟩
  have hpw : ∀ N k, N * k ≤ 2 ^ 400 → packedWords (1 * N) k 266369 ≤ 2 ^ 402 := by
    intro N k hNk
    have h4 : 4 ≤ 2 ^ 400 := (by decide : 4 ≤ 2 ^ 2).trans (by stride_omega)
    have h400 : 2 ^ 400 + 2 ^ 400 ≤ 2 ^ 402 := by stride_omega
    unfold packedWords
    rw [Nat.one_mul]
    have hdiv : (N * k + 266369 - 1) / 266369 ≤ N * k + 1 := Nat.div_le_of_le_mul (by omega)
    omega
  have hdiv : vbaPageBits 65 / 266369 ≤ 2 ^ 401 := (Nat.div_le_self _ _).trans (by
    unfold vbaPageBits
    stride_omega)
  have hs_lt : s.frontier < 2 ^ 266369 := by
    have h66 : 66 ≤ 2 ^ 401 := (by decide : 66 ≤ 2 ^ 7).trans (by stride_omega)
    have h401 : 2 ^ 401 + 2 ^ 401 = 2 ^ 402 := by stride_omega
    have h402 : 64 + 3 * 2 ^ 402 + vbaPageBits 65 / 266369 + 2 ≤ 4 * 2 ^ 402 := by omega
    have h1 : 1 ≤ 2 ^ 402 := (by decide : 1 ≤ 2 ^ 1).trans (by stride_omega)
    have h8 : 8 * 2 ^ 402 ≤ 2 ^ 266369 := by stride_omega
    have h48 : 4 * 2 ^ 402 < 8 * 2 ^ 402 := by
      generalize 2 ^ 402 = q at h1 ⊢
      omega
    exact h402.trans_lt (h48.trans_le h8)
  have henv : VBAEnv 266369 vp := by
    refine ⟨rfl, le_rfl, by decide, by decide, by decide, le_rfl, by decide,
      dvd_pow_self 2 (by decide), by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only [vp, frp, vbaNumSc, vbaScPerCubby, vbaPLocal, vbaPtrBits]
    all_goals try unfold Fits
    · exact (by decide : 1 + 1 < 2 ^ 2).trans_le (by stride_omega)
    · exact (Nat.mul_lt_mul_of_pos_right (by decide : 1 + 1 < 4)
        ((by decide : 0 < 2 ^ 1).trans_le (by stride_omega))).trans_le (by stride_omega)
    · exact hpw _ _
        ((Nat.mul_le_mul (Nat.div_le_self _ _) (by decide : 8 * 65 ≤ 2 ^ 10)).trans
          (by stride_omega))
    · exact hpw _ _
        ((Nat.mul_le_mul_left _ (by decide : 10 * 65 ≤ 2 ^ 10)).trans (by stride_omega))
    · exact hpw _ _
        ((Nat.mul_le_mul_left _ (by decide : 64 * 4162 ≤ 2 ^ 19)).trans (by stride_omega))
    · rw [Nat.zero_add]
      exact Nat.lt_of_le_of_lt ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) hs_lt
    · rw [Nat.zero_add, Nat.zero_add, Nat.one_mul]
      exact hs_lt
  have hctx : VBAWriteCtx 266369 vp s.frontier := by
    refine ⟨henv, ⟨by decide, (by decide : 32 ≤ 64).trans (Nat.le_add_right 64 _),
      Or.inl le_rfl⟩, ?_, ?_, ?_⟩
    all_goals dsimp only [vp, frp, s]
    all_goals generalize 2 ^ 402 = q
    all_goals omega
  have hwf : Memory.WellFormed 266369 s :=
    ⟨hs_lt, fun _ => (by decide : 0 < 2 ^ 1).trans_le (by stride_omega)⟩
  have hptr : s.mem (vp.frp.base + 16 + 2 * vp.instIdx) < 2 ^ (vbaPtrBits vp) := by
    dsimp only [vp, frp, vbaPtrBits]
    exact (by decide : 0 < 2 ^ 1).trans_le (by stride_omega)
  exact ⟨vp, s, (vbaFreeGlobalPageGenProg_framedTriple hctx hwf (by decide) hptr).mono le_rfl
    fun _ _ h => h.1⟩

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
end
