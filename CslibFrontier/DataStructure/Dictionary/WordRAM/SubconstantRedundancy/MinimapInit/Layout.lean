/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.PackedSlice
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Tactic.StrideOmega

/-!
# Shared `Minimap` Initialization Layout, Representation, and Validity

Defines the persistent Pascal table representation (`ChooseTabRep`), the 16-word initialization
environment descriptor (`MinimapInitEnv`) with `WordEncoding` (`encMinimapInitEnv`), and its
layout/bit-width validity predicate (`MinimapInitEnv.Valid`) for the shared `powK` and `chooseTab`
initialization stages.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ChooseTabRep`: invariant for the
  persistent Pascal table `chooseTab`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInitEnv`: 16-word layout
  descriptor for shared minimap `powK` and `chooseTab` initialization.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.encMinimapInitEnv`: faithful
  16-word embedding for `WordEncoding MinimapInitEnv`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapElemEnv`: 18-word layout
  descriptor extending `MinimapInitEnv` with `idBits` and `elemOff`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.encMinimapElemEnv`: faithful
  18-word embedding for `WordEncoding MinimapElemEnv`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInitEnv.writeRegion`:
  conservative word range covering the allocated shared-table and `chooseTab` bitstream.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInitEnv.Valid`: parameter,
  bit-width, and slice-disjointness validity predicate extending `MinimapTablesCtx.Valid`, with
  `MinimapInitEnv.Valid.chooseUn_lt_pow_w`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ChooseTabRep.subBits_pos`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ChooseTabRep.congr`: positivity
  of `l.subBits` and bit-interval congruence for `ChooseTabRep`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace

/-- Representation invariant for the precomputed Pascal table
`chooseTab[m * (n'+1) + j] = m.choose j` stored at bit offset `chooseOff`; disjoint placement
outside `[mmTabBitOff, mmTablesEndOff)` is enforced by `MinimapInitEnv.Valid`. -/
structure ChooseTabRep (e : MinimapEnv) (l : MinimapReplaceLayout) (chooseOff : ℕ)
    (mem : ℕ → ℕ) : Prop where
  /-- Every entry `(m, j)` with `m ≤ e.uLeaf` and `j ≤ e.nLeaf` stores `m.choose j`. -/
  choose_eq : ∀ m ≤ e.uLeaf, ∀ j ≤ e.nLeaf,
    readBitsAt e.streamBase (chooseOff + (m * (e.nLeaf + 1) + j) * l.subBits) l.subBits e.w mem =
      m.choose j

/-- Sub-index width `l.subBits` is positive whenever `ChooseTabRep` holds. -/
theorem ChooseTabRep.subBits_pos {e : MinimapEnv} {l : MinimapReplaceLayout} {chooseOff : ℕ}
    {mem : ℕ → ℕ} (hch : ChooseTabRep e l chooseOff mem) : 1 ≤ l.subBits := by
  refine Nat.pos_of_ne_zero fun hb0 => ?_
  have h0 := hch.choose_eq 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  have hlt := readBitsAt_lt e.streamBase
    (chooseOff + (0 * (e.nLeaf + 1) + 0) * l.subBits) l.subBits e.w mem
  rw [h0, Nat.choose_zero_right, hb0, pow_zero] at hlt
  omega

/-- `ChooseTabRep` depends only on bits inside
`[chooseOff, chooseOff + (e.uLeaf + 1) * (e.nLeaf + 1) * l.subBits)`. -/
theorem ChooseTabRep.congr {e : MinimapEnv} {l : MinimapReplaceLayout} {chooseOff : ℕ}
    {mem mem' : ℕ → ℕ} (h : ChooseTabRep e l chooseOff mem)
    (heq : ∀ off width, chooseOff ≤ off →
      off + width ≤ chooseOff + (e.uLeaf + 1) * (e.nLeaf + 1) * l.subBits →
      readBitsAt e.streamBase off width e.w mem' = readBitsAt e.streamBase off width e.w mem) :
    ChooseTabRep e l chooseOff mem' :=
  ⟨fun m hm j hj => by
    have h1 := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := e.nLeaf + 1)
      (by omega : m < e.uLeaf + 1)
    have h2 := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := l.subBits)
      (by omega : m * (e.nLeaf + 1) + j < (e.uLeaf + 1) * (e.nLeaf + 1))
    exact (heq _ _ (Nat.le_add_right _ _) (by omega)).trans (h.choose_eq m hm j hj)⟩

/-- Runtime descriptor for shared leaf minimap table initialization (`powK` and persistent
`chooseTab`). -/
structure MinimapInitEnv where
  /-- Shared lookup, transition, and relocation table context (`14` words). -/
  ctx : MinimapTablesCtx
  /-- Cached binomial count `uLeaf.choose nLeaf`. -/
  chooseUn : ℕ
  /-- Bit offset of persistent `(uLeaf + 1) * (nLeaf + 1)` Pascal table (`subBits` bits). -/
  chooseOff : ℕ
  deriving DecidableEq

/-- Faithful 16-word encoding of `MinimapInitEnv`. -/
word_enc_structure encMinimapInitEnv : MinimapInitEnv where
  ctx : encMinimapTablesCtx, chooseUn : wordWords, chooseOff : wordWords

instance : WordEncoding MinimapInitEnv := ⟨16, encMinimapInitEnv⟩

/-- Runtime descriptor extending `MinimapInitEnv` with element identifier width `idBits` and
`elemTab` offset `elemOff` for Stage 3 (`initElemProg`). -/
structure MinimapElemEnv where
  /-- Shared `powK` and `chooseTab` initialization environment (`16` words). -/
  base : MinimapInitEnv
  /-- Element identifier bit width `idBits` (`uLeaf ≤ 2 ^ idBits`, `idBits ≤ w`). -/
  idBits : ℕ
  /-- Bit offset of the unranked element table `elemTab`. -/
  elemOff : ℕ
  deriving DecidableEq

/-- Faithful 18-word encoding of `MinimapElemEnv`. -/
word_enc_structure encMinimapElemEnv : MinimapElemEnv where
  base : encMinimapInitEnv, idBits : wordWords, elemOff : wordWords

instance : WordEncoding MinimapElemEnv := ⟨18, encMinimapElemEnv⟩

/-- End bit offset of the persistent Pascal table `chooseTab`. -/
@[expose] def MinimapInitEnv.chooseEndBit (env : MinimapInitEnv) : ℕ :=
  env.chooseOff + (env.ctx.env.uLeaf + 1) * (env.ctx.env.nLeaf + 1) * env.ctx.layout.subBits

/-- Conservative upper bit bound in the allocated bitstream covering both `[mmTabBitOff,
mmTablesEndOff)` and `[chooseOff, chooseEndBit)`. -/
@[expose] def MinimapInitEnv.writeEndBit (env : MinimapInitEnv) : ℕ :=
  max (mmTablesEndOff env.ctx.env env.ctx.layout) env.chooseEndBit

/-- Conservative word range `[streamBase, streamBase + packedWords env.writeEndBit 1 w)` covering
the allocated shared-table and `chooseTab` bitstream (a superset of the words actually written by
`initPowKProg` and `initChooseProg`). -/
@[expose] def MinimapInitEnv.writeRegion (env : MinimapInitEnv) : Set ℕ :=
  Set.Ico env.ctx.env.streamBase
    (env.ctx.env.streamBase + packedWords env.writeEndBit 1 env.ctx.env.w)

/-- Layout, parameter, bit-width, and slice-disjointness validity predicate for shared `powK`
and `chooseTab` initialization. -/
structure MinimapInitEnv.Valid (env : MinimapInitEnv) (X : ℕ) (frontier : ℕ) : Prop extends
    toCtxValid : MinimapTablesCtx.Valid env.ctx X where
  /-- Half-universe invariant `2 * nLeaf ≤ uLeaf` ensuring `m.choose j ≤ chooseUn`. -/
  two_mul_nLeaf_le_uLeaf : 2 * env.ctx.env.nLeaf ≤ env.ctx.env.uLeaf
  /-- Cached `chooseUn` equals `uLeaf.choose nLeaf`. -/
  chooseUn_eq : env.chooseUn = env.ctx.env.uLeaf.choose env.ctx.env.nLeaf
  /-- Subset count `chooseUn` fits strictly in `subBits` bits. -/
  chooseUn_lt_pow : env.chooseUn < 2 ^ env.ctx.layout.subBits
  /-- Lookup/transition/relocation tables and persistent `chooseTab` occupy disjoint bit
  intervals. -/
  tables_choose_disjoint :
    DisjointIntervals env.ctx.env.mmTabBitOff (mmTablesEndOff env.ctx.env env.ctx.layout)
      env.chooseOff env.chooseEndBit
  /-- Conservative bit-length upper bound fits in a machine word. -/
  writeEndBit_fits : Fits env.ctx.env.w env.writeEndBit
  /-- Allocated bitstream words lie strictly below `frontier`. -/
  frontier_le : env.ctx.env.streamBase + packedWords env.writeEndBit 1 env.ctx.env.w ≤ frontier

/-- Machine word width `w` is at least `6` under `MinimapInitEnv.Valid`. -/
theorem MinimapInitEnv.Valid.six_le_w {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : 6 ≤ env.ctx.env.w := by
  have := hv.toReplaceValid.two_le_slotBits hv.nLeaf_pos
  have := hv.three_slotBits_le_w
  omega

/-- Machine word width `w` is positive under `MinimapInitEnv.Valid`. -/
theorem MinimapInitEnv.Valid.w_pos {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : 0 < env.ctx.env.w := by
  have := hv.six_le_w
  omega

private theorem MinimapInitEnv.Valid.chooseUn_ge_two {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : 2 ≤ env.chooseUn := by
  rw [hv.chooseUn_eq]
  have h1 : 1 ≤ env.ctx.env.nLeaf := hv.nLeaf_pos
  have h2 : 2 ≤ env.ctx.env.uLeaf := by
    have := hv.two_mul_nLeaf_le_uLeaf
    omega
  have h3 := Cslib.choose_le_choose_of_le_of_le_half (n := env.ctx.env.uLeaf) h1 (by
    have := hv.two_mul_nLeaf_le_uLeaf
    omega)
  rw [Nat.choose_one_right] at h3
  omega

/-- Subset count `chooseUn` fits strictly in a `w`-bit machine word. -/
theorem MinimapInitEnv.Valid.chooseUn_lt_pow_w {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : env.chooseUn < 2 ^ env.ctx.env.w :=
  hv.chooseUn_lt_pow.trans_le (Nat.pow_le_pow_right two_pos hv.subBits_le_w)

/-- Subset index width `subBits` is positive under `MinimapInitEnv.Valid`. -/
theorem MinimapInitEnv.Valid.subBits_pos {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : 1 ≤ env.ctx.layout.subBits := by
  by_contra h0
  have : env.ctx.layout.subBits = 0 := by omega
  have hlt := hv.chooseUn_lt_pow
  rw [this, pow_zero] at hlt
  have := hv.chooseUn_ge_two
  omega

/-- `uLeaf + nLeaf` fits strictly in a `w`-bit machine word. -/
theorem MinimapInitEnv.Valid.uLeaf_add_nLeaf_lt_pow {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : env.ctx.env.uLeaf + env.ctx.env.nLeaf < 2 ^ env.ctx.env.w := by
  have hfit : env.writeEndBit < 2 ^ env.ctx.env.w := hv.writeEndBit_fits
  have hsub : 1 ≤ env.ctx.layout.subBits := hv.subBits_pos
  have h1 : env.ctx.env.uLeaf + env.ctx.env.nLeaf <
      (env.ctx.env.uLeaf + 1) * (env.ctx.env.nLeaf + 1) := by nlinarith
  have hmul : env.ctx.env.uLeaf + env.ctx.env.nLeaf <
      (env.ctx.env.uLeaf + 1) * (env.ctx.env.nLeaf + 1) * env.ctx.layout.subBits :=
    lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ hsub)
  have hle : (env.ctx.env.uLeaf + 1) * (env.ctx.env.nLeaf + 1) * env.ctx.layout.subBits ≤
      env.writeEndBit :=
    le_trans (Nat.le_add_left _ _) (le_max_right _ _)
  omega

/-- Header bit width `hdrBits` is positive under `MinimapInitEnv.Valid`. -/
theorem MinimapInitEnv.Valid.hdrBits_pos {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : 1 ≤ env.ctx.env.hdrBits := by
  by_contra h0
  have hhb : env.ctx.env.hdrBits = 0 := by omega
  have hu : 2 ≤ Minimap.headerUniv env.ctx.env.uLeaf env.ctx.env.nLeaf X env.ctx.env.nLeaf := by
    dsimp only [Minimap.headerUniv]
    have hc : 2 ≤ env.ctx.env.uLeaf.choose env.ctx.env.nLeaf :=
      hv.chooseUn_eq ▸ hv.chooseUn_ge_two
    have hp : 1 ≤ (Spillover.spillUniv X env.ctx.env.nLeaf) ^ env.ctx.env.nLeaf :=
      Nat.one_le_pow _ _ (hv.spillRadix_eq ▸ hv.spillRadix_pos)
    nlinarith
  have := hv.hdrUniv_le_pow
  rw [hhb, pow_zero] at this
  omega

/-- Powers `spillRadix ^ r` for `r ≤ nLeaf` fit strictly inside `hdrBits` bits. -/
theorem MinimapInitEnv.Valid.spillRadix_pow_lt_hdrBits {env : MinimapInitEnv} {X fr r : ℕ}
    (hv : env.Valid X fr) (hr : r ≤ env.ctx.env.nLeaf) :
    env.ctx.env.spillRadix ^ r < 2 ^ env.ctx.env.hdrBits := by
  have hc : 2 ≤ env.ctx.env.uLeaf.choose env.ctx.env.nLeaf := hv.chooseUn_eq ▸ hv.chooseUn_ge_two
  have hp : env.ctx.env.spillRadix ^ r ≤ env.ctx.env.spillRadix ^ env.ctx.env.nLeaf :=
    Nat.pow_le_pow_right hv.spillRadix_pos hr
  have hpos : 1 ≤ env.ctx.env.spillRadix ^ env.ctx.env.nLeaf :=
    Nat.one_le_pow _ _ hv.spillRadix_pos
  have hhu : Minimap.headerUniv env.ctx.env.uLeaf env.ctx.env.nLeaf X env.ctx.env.nLeaf =
      env.ctx.env.uLeaf.choose env.ctx.env.nLeaf *
        env.ctx.env.spillRadix ^ env.ctx.env.nLeaf := by
    simp [Minimap.headerUniv, hv.spillRadix_eq]
  have := hv.hdrUniv_le_pow
  nlinarith

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
