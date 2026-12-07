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
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInitEnv.writeRegion`: word
  footprint modified during `powK` and `chooseTab` initialization.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInitEnv.Valid`: parameter,
  bit-width, and slice-disjointness validity predicate extending `MinimapEnv.Valid` and
  `MinimapReplaceLayout.Valid`.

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

/-- Runtime descriptor for shared leaf minimap table initialization (`powK` and persistent
`chooseTab`). -/
structure MinimapInitEnv where
  /-- Base lookup-table descriptor (`9` words). -/
  mm : MinimapEnv
  /-- Transition/relocation layout descriptor (`5` words). -/
  rep : MinimapReplaceLayout
  /-- Cached binomial count `uLeaf.choose nLeaf`. -/
  chooseUn : ℕ
  /-- Bit offset of persistent `(uLeaf + 1) * (nLeaf + 1)` Pascal table (`subBits` bits). -/
  chooseOff : ℕ
  deriving DecidableEq

/-- Faithful 16-word encoding of `MinimapInitEnv`. -/
word_enc_structure encMinimapInitEnv : MinimapInitEnv where
  mm : encMinimapEnv, rep : encMinimapReplaceLayout, chooseUn : wordWords, chooseOff : wordWords

instance : WordEncoding MinimapInitEnv := ⟨16, encMinimapInitEnv⟩

/-- End bit offset of the persistent Pascal table `chooseTab`. -/
@[expose] def MinimapInitEnv.chooseEndBit (env : MinimapInitEnv) : ℕ :=
  env.chooseOff + (env.mm.uLeaf + 1) * (env.mm.nLeaf + 1) * env.rep.subBits

/-- Highest bit offset touched by shared `powK` and `chooseTab` initialization. -/
@[expose] def MinimapInitEnv.writeEndBit (env : MinimapInitEnv) : ℕ :=
  max (mmTablesEndOff env.mm env.rep) env.chooseEndBit

/-- Word footprint modified during shared `powK` and `chooseTab` initialization. -/
@[expose] def MinimapInitEnv.writeRegion (env : MinimapInitEnv) : Set ℕ :=
  Set.Ico env.mm.streamBase (env.mm.streamBase + packedWords env.writeEndBit 1 env.mm.w)

/-- Layout, parameter, bit-width, and slice-disjointness validity predicate for shared `powK`
and `chooseTab` initialization. -/
structure MinimapInitEnv.Valid (env : MinimapInitEnv) (X : ℕ) (frontier : ℕ) : Prop extends
    toEnvValid : MinimapEnv.Valid env.mm X,
    toReplaceValid : MinimapReplaceLayout.Valid env.mm env.rep where
  /-- Half-universe invariant `2 * nLeaf ≤ uLeaf` ensuring `m.choose j ≤ chooseUn`. -/
  two_mul_nLeaf_le_uLeaf : 2 * env.mm.nLeaf ≤ env.mm.uLeaf
  /-- Cached `chooseUn` equals `uLeaf.choose nLeaf`. -/
  chooseUn_eq : env.chooseUn = env.mm.uLeaf.choose env.mm.nLeaf
  /-- Binomial indices `< chooseUn` fit strictly in `subBits` bits. -/
  chooseUn_lt_pow : env.chooseUn < 2 ^ env.rep.subBits
  /-- `uLeaf + nLeaf` fits strictly in a `w`-bit machine word. -/
  uLeaf_add_nLeaf_lt_pow : env.mm.uLeaf + env.mm.nLeaf < 2 ^ env.mm.w
  /-- Lookup/transition/relocation tables and persistent `chooseTab` occupy disjoint bit
  intervals. -/
  tables_choose_disjoint :
    DisjointIntervals env.mm.mmTabBitOff (mmTablesEndOff env.mm env.rep)
      env.chooseOff env.chooseEndBit
  /-- Total bit length fits in a machine word. -/
  writeEndBit_fits : Fits env.mm.w env.writeEndBit
  /-- Allocated bitstream words lie strictly below `frontier`. -/
  frontier_le : env.mm.streamBase + packedWords env.writeEndBit 1 env.mm.w ≤ frontier

/-- Machine word width `w` is at least `6` under `MinimapInitEnv.Valid`. -/
theorem MinimapInitEnv.Valid.six_le_w {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : 6 ≤ env.mm.w := by
  have := hv.toReplaceValid.two_le_slotBits hv.nLeaf_pos
  have := hv.three_slotBits_le_w
  omega

/-- Machine word width `w` is positive under `MinimapInitEnv.Valid`. -/
theorem MinimapInitEnv.Valid.w_pos {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : 0 < env.mm.w := by
  have := hv.six_le_w
  omega

private theorem MinimapInitEnv.Valid.chooseUn_ge_two {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : 2 ≤ env.chooseUn := by
  rw [hv.chooseUn_eq]
  have h1 : 1 ≤ env.mm.nLeaf := hv.nLeaf_pos
  have h2 : 2 ≤ env.mm.uLeaf := by
    have := hv.two_mul_nLeaf_le_uLeaf
    omega
  have h3 := Cslib.choose_le_choose_of_le_of_le_half (n := env.mm.uLeaf) h1 (by
    have := hv.two_mul_nLeaf_le_uLeaf
    omega)
  rw [Nat.choose_one_right] at h3
  omega

/-- Subset index width `subBits` is positive under `MinimapInitEnv.Valid`. -/
theorem MinimapInitEnv.Valid.subBits_pos {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : 1 ≤ env.rep.subBits := by
  by_contra h0
  have : env.rep.subBits = 0 := by omega
  have hlt := hv.chooseUn_lt_pow
  rw [this, pow_zero] at hlt
  have := hv.chooseUn_ge_two
  omega

/-- Header bit width `hdrBits` is positive under `MinimapInitEnv.Valid`. -/
theorem MinimapInitEnv.Valid.hdrBits_pos {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : 1 ≤ env.mm.hdrBits := by
  by_contra h0
  have hhb : env.mm.hdrBits = 0 := by omega
  have hu : 2 ≤ Minimap.headerUniv env.mm.uLeaf env.mm.nLeaf X env.mm.nLeaf := by
    dsimp only [Minimap.headerUniv]
    have hc : 2 ≤ env.mm.uLeaf.choose env.mm.nLeaf := hv.chooseUn_eq ▸ hv.chooseUn_ge_two
    have hp : 1 ≤ (Spillover.spillUniv X env.mm.nLeaf) ^ env.mm.nLeaf :=
      Nat.one_le_pow _ _ (hv.spillRadix_eq ▸ hv.spillRadix_pos)
    nlinarith
  have := hv.hdrUniv_le_pow
  rw [hhb, pow_zero] at this
  omega

/-- Powers `spillRadix ^ r` for `r ≤ nLeaf` fit strictly inside `hdrBits` bits. -/
theorem MinimapInitEnv.Valid.spillRadix_pow_lt_hdrBits {env : MinimapInitEnv} {X fr r : ℕ}
    (hv : env.Valid X fr) (hr : r ≤ env.mm.nLeaf) :
    env.mm.spillRadix ^ r < 2 ^ env.mm.hdrBits := by
  have hc : 2 ≤ env.mm.uLeaf.choose env.mm.nLeaf := hv.chooseUn_eq ▸ hv.chooseUn_ge_two
  have hp : env.mm.spillRadix ^ r ≤ env.mm.spillRadix ^ env.mm.nLeaf :=
    Nat.pow_le_pow_right hv.spillRadix_pos hr
  have hpos : 1 ≤ env.mm.spillRadix ^ env.mm.nLeaf := Nat.one_le_pow _ _ hv.spillRadix_pos
  have hhu : Minimap.headerUniv env.mm.uLeaf env.mm.nLeaf X env.mm.nLeaf =
      env.mm.uLeaf.choose env.mm.nLeaf * env.mm.spillRadix ^ env.mm.nLeaf := by
    simp [Minimap.headerUniv, hv.spillRadix_eq]
  have := hv.hdrUniv_le_pow
  nlinarith

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
