/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace

/-!
# Shared `Minimap` Initialization Layout, Representation, and Validity

Defines the persistent Pascal table representation (`ChooseTabRep`), bit-interval disjointness
(`BitDisjoint`), the 21-word initialization environment descriptor (`MinimapInitEnv`) with flat
`WordEncoding` (`minimapInitEnvWords`), and its layout/bit-width validity predicate
(`MinimapInitEnv.Valid`) together with shared bitstream write-step framing helpers.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ChooseTabRep`: invariant for the
  persistent Pascal table `chooseTab`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitDisjoint`: half-open bit-interval
  disjointness `[lo₁, hi₁) ∩ [lo₂, hi₂) = ∅`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInitEnv`: 21-word layout
  descriptor for shared minimap table initialization.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.minimapInitEnvWords`: flat 21-word
  embedding for `WordEncoding MinimapInitEnv`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInitEnv.writeRegion`: word
  footprint modified during initialization (disjoint from the sampled scheme slice).
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInitEnv.Valid`: parameter,
  bit-width, and pairwise slice-disjointness validity predicate.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ChooseTabRep.congr`: frame
  congruence for `ChooseTabRep`.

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
`chooseTab[m * (n'+1) + j] = m.choose j` stored at bit offset `chooseOff`
(outside `[mmTabBitOff, mmTablesEndOff)`), reused downstream. -/
structure ChooseTabRep (e : MinimapEnv) (l : MinimapReplaceLayout) (chooseOff : ℕ)
    (mem : ℕ → ℕ) : Prop where
  /-- Every entry `(m, j)` with `m ≤ e.uLeaf` and `j ≤ e.nLeaf` stores `m.choose j`. -/
  choose_eq : ∀ m ≤ e.uLeaf, ∀ j ≤ e.nLeaf,
    readBitsAt e.streamBase (chooseOff + (m * (e.nLeaf + 1) + j) * l.subBits) l.subBits e.w mem =
      m.choose j

/-- Slot end-bit bound `idx * width + width ≤ count * width` for `idx < count`. -/
theorem add_mul_le_mul_choose {idx count width : ℕ} (hidx : idx < count) :
    idx * width + width ≤ count * width := by
  have := Nat.mul_le_mul_right width hidx
  rwa [Nat.succ_mul] at this

/-- `ChooseTabRep` depends only on bits inside
`[chooseOff, chooseOff + (e.uLeaf + 1) * (e.nLeaf + 1) * l.subBits)`. -/
theorem ChooseTabRep.congr {e : MinimapEnv} {l : MinimapReplaceLayout} {chooseOff : ℕ}
    {mem mem' : ℕ → ℕ} (h : ChooseTabRep e l chooseOff mem)
    (heq : ∀ off width, chooseOff ≤ off →
      off + width ≤ chooseOff + (e.uLeaf + 1) * (e.nLeaf + 1) * l.subBits →
      readBitsAt e.streamBase off width e.w mem' = readBitsAt e.streamBase off width e.w mem) :
    ChooseTabRep e l chooseOff mem' :=
  ⟨fun m hm j hj => by
    have h1 : m * (e.nLeaf + 1) + j < (e.uLeaf + 1) * (e.nLeaf + 1) := by
      have hmul := Nat.mul_le_mul_right (e.nLeaf + 1) (Nat.add_le_add_right hm 1)
      rw [Nat.succ_mul] at hmul
      omega
    have hbd := add_mul_le_mul_choose (width := l.subBits) h1
    exact (heq _ _ (by omega) (by omega)).trans (h.choose_eq m hm j hj)⟩

/-- Bit-interval disjointness predicate `[lo₁, hi₁) ∩ [lo₂, hi₂) = ∅`. -/
@[expose] def BitDisjoint (lo₁ hi₁ lo₂ hi₂ : ℕ) : Prop :=
  hi₁ ≤ lo₂ ∨ hi₂ ≤ lo₁

/-- Runtime descriptor for initializing all shared leaf minimap tables (`powK`, `subTab`,
`transSub`, `transMeta`, `relocTab`, persistent `chooseTab`) using disjoint scratch slices
(`elemOff`, `actOff`, `bufOff`) and an already-sampled `DynamicMatching.Scheme` at `schemeOff`. -/
structure MinimapInitEnv where
  /-- Base lookup-table descriptor (`9` words). -/
  mm : MinimapEnv
  /-- Transition/relocation layout descriptor (`5` words). -/
  rep : MinimapReplaceLayout
  /-- Binary logarithm `log₂ uLeaf` (`uLeaf = 2 ^ idBits`, `scheme` uses `idBits + 1` bits). -/
  idBits : ℕ
  /-- Cached binomial count `uLeaf.choose nLeaf`. -/
  chooseUn : ℕ
  /-- Bit offset of `uLeaf` pre-sampled `RoundPerm uLeaf nLeaf` tables (`idBits + 1` bits). -/
  schemeOff : ℕ
  /-- Bit offset of persistent `(uLeaf + 1) * (nLeaf + 1)` Pascal table (`subBits` bits). -/
  chooseOff : ℕ
  /-- Bit offset of scratch `chooseUn * nLeaf` element-list table (`idBits` bits/entry). -/
  elemOff : ℕ
  /-- Bit offset of scratch `uLeaf + nLeaf` active-item bitmask (`1` bit/entry). -/
  actOff : ℕ
  /-- Bit offset of scratch `nLeaf` slot/target buffer (`slotBits` bits/entry). -/
  bufOff : ℕ
  deriving DecidableEq

/-- Flat 21-word embedding of `MinimapInitEnv` avoiding nested `WordEncoding` projection chains. -/
@[expose] def minimapInitEnvWords : MinimapInitEnv ↪ (Fin 21 → ℕ) where
  toFun env i := match i.val with
    | 0 => env.mm.w
    | 1 => env.mm.streamBase
    | 2 => env.mm.uLeaf
    | 3 => env.mm.nLeaf
    | 4 => env.mm.spillRadix
    | 5 => env.mm.hdrBits
    | 6 => env.mm.subEntryBits
    | 7 => env.mm.mmTabBitOff
    | 8 => env.mm.subTabOff
    | 9 => env.rep.subBits
    | 10 => env.rep.slotBits
    | 11 => env.rep.transSubOff
    | 12 => env.rep.transMetaOff
    | 13 => env.rep.relocOff
    | 14 => env.idBits
    | 15 => env.chooseUn
    | 16 => env.schemeOff
    | 17 => env.chooseOff
    | 18 => env.elemOff
    | 19 => env.actOff
    | 20 => env.bufOff
    | _ => 0
  inj' a b h := by
    rcases a with ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨a9, a10, a11, a12, a13⟩,
      a14, a15, a16, a17, a18, a19, a20⟩
    rcases b with ⟨⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩, ⟨b9, b10, b11, b12, b13⟩,
      b14, b15, b16, b17, b18, b19, b20⟩
    have h0 : a0 = b0 := congrFun h (0 : Fin 21)
    have h1 : a1 = b1 := congrFun h (1 : Fin 21)
    have h2 : a2 = b2 := congrFun h (2 : Fin 21)
    have h3 : a3 = b3 := congrFun h (3 : Fin 21)
    have h4 : a4 = b4 := congrFun h (4 : Fin 21)
    have h5 : a5 = b5 := congrFun h (5 : Fin 21)
    have h6 : a6 = b6 := congrFun h (6 : Fin 21)
    have h7 : a7 = b7 := congrFun h (7 : Fin 21)
    have h8 : a8 = b8 := congrFun h (8 : Fin 21)
    have h9 : a9 = b9 := congrFun h (9 : Fin 21)
    have h10 : a10 = b10 := congrFun h (10 : Fin 21)
    have h11 : a11 = b11 := congrFun h (11 : Fin 21)
    have h12 : a12 = b12 := congrFun h (12 : Fin 21)
    have h13 : a13 = b13 := congrFun h (13 : Fin 21)
    have h14 : a14 = b14 := congrFun h (14 : Fin 21)
    have h15 : a15 = b15 := congrFun h (15 : Fin 21)
    have h16 : a16 = b16 := congrFun h (16 : Fin 21)
    have h17 : a17 = b17 := congrFun h (17 : Fin 21)
    have h18 : a18 = b18 := congrFun h (18 : Fin 21)
    have h19 : a19 = b19 := congrFun h (19 : Fin 21)
    have h20 : a20 = b20 := congrFun h (20 : Fin 21)
    subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    rfl

instance : WordEncoding MinimapInitEnv := ⟨21, minimapInitEnvWords⟩

/-- End bit offset of the sampled `DynamicMatching.Scheme` slice. -/
@[expose] def MinimapInitEnv.schemeEndBit (env : MinimapInitEnv) : ℕ :=
  env.schemeOff + env.mm.uLeaf * (env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)

/-- End bit offset of the persistent Pascal table `chooseTab`. -/
@[expose] def MinimapInitEnv.chooseEndBit (env : MinimapInitEnv) : ℕ :=
  env.chooseOff + (env.mm.uLeaf + 1) * (env.mm.nLeaf + 1) * env.rep.subBits

/-- End bit offset of the scratch element table `elemTab`. -/
@[expose] def MinimapInitEnv.elemEndBit (env : MinimapInitEnv) : ℕ :=
  env.elemOff + env.chooseUn * env.mm.nLeaf * env.idBits

/-- End bit offset of the scratch active-item bitmask `actTab`. -/
@[expose] def MinimapInitEnv.actEndBit (env : MinimapInitEnv) : ℕ :=
  env.actOff + (env.mm.uLeaf + env.mm.nLeaf)

/-- End bit offset of the scratch buffer `bufTab`. -/
@[expose] def MinimapInitEnv.bufEndBit (env : MinimapInitEnv) : ℕ :=
  env.bufOff + env.mm.nLeaf * env.rep.slotBits

/-- Highest bit offset written by shared table initialization (tables, `choose`, and scratch). -/
@[expose] def MinimapInitEnv.writeEndBit (env : MinimapInitEnv) : ℕ :=
  max (mmTablesEndOff env.mm env.rep)
    (max env.chooseEndBit (max env.elemEndBit (max env.actEndBit env.bufEndBit)))

/-- Highest bit offset touched (read or written) by shared table initialization. -/
@[expose] def MinimapInitEnv.endBit (env : MinimapInitEnv) : ℕ :=
  max env.schemeEndBit env.writeEndBit

/-- Word footprint written during shared table initialization (tables + `choose` + scratch;
disjoint from the sampled scheme slice). -/
@[expose] def MinimapInitEnv.writeRegion (env : MinimapInitEnv) : Set ℕ :=
  Set.Ico env.mm.streamBase (env.mm.streamBase + packedWords env.writeEndBit 1 env.mm.w)

/-- Tight layout, parameter, bit-width, and pairwise slice-disjointness validity predicate for
shared `Minimap` table initialization. -/
structure MinimapInitEnv.Valid (env : MinimapInitEnv) (X : ℕ) (frontier : ℕ) : Prop where
  /-- Key-ID bit width is positive. -/
  idBits_pos : 1 ≤ env.idBits
  /-- Key-ID universe `uLeaf` is `2 ^ idBits`. -/
  uLeaf_eq : env.mm.uLeaf = 2 ^ env.idBits
  /-- Leaf capacity `nLeaf` is positive. -/
  nLeaf_pos : 1 ≤ env.mm.nLeaf
  /-- Half-universe invariant `2 * nLeaf ≤ uLeaf` ensuring `m.choose j ≤ chooseUn`. -/
  two_mul_nLeaf_le_uLeaf : 2 * env.mm.nLeaf ≤ env.mm.uLeaf
  /-- Cached `chooseUn` equals `uLeaf.choose nLeaf`. -/
  chooseUn_eq : env.chooseUn = env.mm.uLeaf.choose env.mm.nLeaf
  /-- Cached `spillRadix` equals `Spillover.spillUniv X nLeaf`. -/
  spillRadix_eq : env.mm.spillRadix = Spillover.spillUniv X env.mm.nLeaf
  /-- Spillover radix is positive. -/
  spillRadix_pos : 1 ≤ env.mm.spillRadix
  /-- Header universe fits in `hdrBits` bits. -/
  hdrUniv_le_pow : Minimap.headerUniv env.mm.uLeaf env.mm.nLeaf X env.mm.nLeaf ≤ 2 ^ env.mm.hdrBits
  /-- `subTab` entry values `≤ nLeaf * nLeaf` fit strictly in `subEntryBits` bits. -/
  subEntry_lt_pow : env.mm.nLeaf * env.mm.nLeaf < 2 ^ env.mm.subEntryBits
  /-- Binomial indices `< chooseUn` fit strictly in `subBits` bits. -/
  chooseUn_lt_pow : env.chooseUn < 2 ^ env.rep.subBits
  /-- Metadata radix `2 * nLeaf + 1` fits strictly in `slotBits` bits. -/
  two_nLeaf_lt_slotBits : 2 * env.mm.nLeaf + 1 < 2 ^ env.rep.slotBits
  /-- Sampled permutation entry width `idBits + 1` fits in a machine word. -/
  idBits_succ_le_w : env.idBits + 1 ≤ env.mm.w
  /-- Header bit width fits in a machine word. -/
  hdrBits_le_w : env.mm.hdrBits ≤ env.mm.w
  /-- `subTab` entry bit width fits in a machine word. -/
  subEntryBits_le_w : env.mm.subEntryBits ≤ env.mm.w
  /-- Subset index bit width fits in a machine word. -/
  subBits_le_w : env.rep.subBits ≤ env.mm.w
  /-- Packed triple metadata width `3 * slotBits` fits in a machine word. -/
  three_slotBits_le_w : 3 * env.rep.slotBits ≤ env.mm.w
  /-- Cached `subTabOff` matches `mmSubTabOff`. -/
  subTabOff_eq : env.mm.subTabOff = mmSubTabOff env.mm
  /-- Cached `transSubOff` matches `mmLookupEndOff`. -/
  transSubOff_eq : env.rep.transSubOff = mmLookupEndOff env.mm
  /-- Cached `transMetaOff` matches `mmTransMetaOff`. -/
  transMetaOff_eq : env.rep.transMetaOff = mmTransMetaOff env.mm env.rep
  /-- Cached `relocOff` matches `mmRelocOff`. -/
  relocOff_eq : env.rep.relocOff = mmRelocOff env.mm env.rep
  /-- Pairwise disjointness of the 6 regions
  (`scheme`, `tables`, `choose`, `elem`, `act`, `buf`). -/
  disjoint_slices :
    BitDisjoint env.schemeOff env.schemeEndBit env.mm.mmTabBitOff (mmTablesEndOff env.mm env.rep) ∧
    BitDisjoint env.schemeOff env.schemeEndBit env.chooseOff env.chooseEndBit ∧
    BitDisjoint env.schemeOff env.schemeEndBit env.elemOff env.elemEndBit ∧
    BitDisjoint env.schemeOff env.schemeEndBit env.actOff env.actEndBit ∧
    BitDisjoint env.schemeOff env.schemeEndBit env.bufOff env.bufEndBit ∧
    BitDisjoint env.mm.mmTabBitOff (mmTablesEndOff env.mm env.rep) env.chooseOff env.chooseEndBit ∧
    BitDisjoint env.mm.mmTabBitOff (mmTablesEndOff env.mm env.rep) env.elemOff env.elemEndBit ∧
    BitDisjoint env.mm.mmTabBitOff (mmTablesEndOff env.mm env.rep) env.actOff env.actEndBit ∧
    BitDisjoint env.mm.mmTabBitOff (mmTablesEndOff env.mm env.rep) env.bufOff env.bufEndBit ∧
    BitDisjoint env.chooseOff env.chooseEndBit env.elemOff env.elemEndBit ∧
    BitDisjoint env.chooseOff env.chooseEndBit env.actOff env.actEndBit ∧
    BitDisjoint env.chooseOff env.chooseEndBit env.bufOff env.bufEndBit ∧
    BitDisjoint env.elemOff env.elemEndBit env.actOff env.actEndBit ∧
    BitDisjoint env.elemOff env.elemEndBit env.bufOff env.bufEndBit ∧
    BitDisjoint env.actOff env.actEndBit env.bufOff env.bufEndBit
  /-- Total bit length fits in a machine word. -/
  endBit_fits : Fits env.mm.w env.endBit
  /-- Allocated bitstream words lie strictly below `frontier`. -/
  frontier_le : env.mm.streamBase + packedWords env.endBit 1 env.mm.w ≤ frontier

private theorem MinimapInitEnv.Valid.two_le_slotBits {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : 2 ≤ env.rep.slotBits := by
  by_contra hlt
  have h1 : env.rep.slotBits ≤ 1 := by omega
  have hpow := Nat.pow_le_pow_right two_pos h1
  have := hv.two_nLeaf_lt_slotBits
  have := hv.nLeaf_pos
  omega

/-- Machine word width `w` is at least `6` under `MinimapInitEnv.Valid`. -/
theorem MinimapInitEnv.Valid.six_le_w {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : 6 ≤ env.mm.w := by
  have := hv.two_le_slotBits
  have := hv.three_slotBits_le_w
  omega

/-- Machine word width `w` is positive under `MinimapInitEnv.Valid`. -/
theorem MinimapInitEnv.Valid.w_pos {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : 0 < env.mm.w := by
  have := hv.six_le_w
  omega

private theorem choose_mono_half {U k : ℕ} (hk : 2 * (k + 1) ≤ U) :
    U.choose k ≤ U.choose (k + 1) := by
  have h1 := Nat.choose_succ_right_eq U k
  have hle : U.choose k * (k + 1) ≤ U.choose k * (U - k) :=
    Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right (hle.trans_eq h1.symm) (by omega)

/-- Any binomial coefficient `m.choose j` with `m ≤ U` and `j ≤ n ≤ U / 2` is bounded by
`U.choose n`. -/
theorem choose_le_choose_of_two_mul_le {U n m j : ℕ} (h2n : 2 * n ≤ U)
    (hm : m ≤ U) (hj : j ≤ n) : m.choose j ≤ U.choose n := by
  have h1 : m.choose j ≤ U.choose j := Nat.choose_le_choose j hm
  suffices h2 : ∀ b ≤ n, ∀ k ≤ b, U.choose k ≤ U.choose b from h1.trans (h2 n le_rfl j hj)
  intro b hb
  induction b with
  | zero =>
    intro k hk
    rw [Nat.le_zero.mp hk]
  | succ b ih =>
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) k (by omega)).trans (choose_mono_half (by omega))

private theorem MinimapInitEnv.Valid.chooseUn_ge_two {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : 2 ≤ env.chooseUn := by
  rw [hv.chooseUn_eq]
  have h1 : 1 ≤ env.mm.nLeaf := hv.nLeaf_pos
  have h2 : 2 ≤ env.mm.uLeaf := by
    have := hv.two_mul_nLeaf_le_uLeaf
    omega
  have h3 := choose_le_choose_of_two_mul_le hv.two_mul_nLeaf_le_uLeaf le_rfl h1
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

private theorem packedWords_mono {n m k w : ℕ} (h : n ≤ m) :
    packedWords n k w ≤ packedWords m k w := by
  unfold packedWords
  exact Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right k h) w) 1)) 2

/-- The modified bitstream word block up to `writeEndBit` lies below `frontier`. -/
theorem MinimapInitEnv.Valid.frontier_writeEnd {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) :
    env.mm.streamBase + packedWords env.writeEndBit 1 env.mm.w ≤ fr :=
  (Nat.add_le_add_left (packedWords_mono (le_max_right _ _)) _).trans hv.frontier_le

/-- The lookup/transition/relocation tables end at or before `writeEndBit`. -/
theorem MinimapInitEnv.Valid.tables_bd {env : MinimapInitEnv} {X fr : ℕ}
    (_hv : env.Valid X fr) : mmTablesEndOff env.mm env.rep ≤ env.writeEndBit :=
  le_max_left _ _

/-- The `chooseTab` region ends at or before `writeEndBit`. -/
theorem MinimapInitEnv.Valid.choose_bd {env : MinimapInitEnv} {X fr : ℕ}
    (_hv : env.Valid X fr) : env.chooseEndBit ≤ env.writeEndBit :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- `writeEndBit` is bounded above by `endBit`. -/
theorem MinimapInitEnv.Valid.writeEnd_le_endBit {env : MinimapInitEnv} {X fr : ℕ}
    (_hv : env.Valid X fr) : env.writeEndBit ≤ env.endBit :=
  le_max_right _ _

/-- `uLeaf + nLeaf` fits strictly in a `w`-bit machine word. -/
theorem MinimapInitEnv.Valid.uLeaf_add_nLeaf_lt_pow {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : env.mm.uLeaf + env.mm.nLeaf < 2 ^ env.mm.w := by
  have h1 := Nat.pow_le_pow_right two_pos hv.idBits_succ_le_w
  have h2 : 2 ^ (env.idBits + 1) = 2 * 2 ^ env.idBits := by rw [Nat.pow_succ, Nat.mul_comm]
  have := hv.uLeaf_eq
  have := hv.two_mul_nLeaf_le_uLeaf
  have := hv.nLeaf_pos
  omega

/-- `uLeaf` fits strictly in a `w`-bit machine word. -/
theorem MinimapInitEnv.Valid.uLeaf_lt_pow {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : env.mm.uLeaf < 2 ^ env.mm.w := by
  have := hv.uLeaf_add_nLeaf_lt_pow
  omega

/-- `nLeaf` fits strictly in a `w`-bit machine word. -/
theorem MinimapInitEnv.Valid.nLeaf_lt_pow {env : MinimapInitEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : env.mm.nLeaf < 2 ^ env.mm.w := by
  have := hv.uLeaf_add_nLeaf_lt_pow
  omega

/-- Single `writeBitsAt` step inside `[lo, hi) ⊆ [0, writeEndBit)` preserves `WellFormed`,
frontier, readback, and all bit intervals disjoint from `[bitPos, bitPos + width)` or `[lo, hi)`. -/
theorem writeBitsAt_region_step {env : MinimapInitEnv} {X : ℕ} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    {lo hi bitPos width val : ℕ} (hkw : width ≤ env.mm.w)
    (hlo : lo ≤ bitPos) (hhi : bitPos + width ≤ hi) (_hwe : hi ≤ env.writeEndBit)
    (_hwp : 1 ≤ width) :
    let t : Memory.State :=
      { mem := writeBitsAt env.mm.streamBase bitPos width env.mm.w s.mem val
        frontier := s.frontier }
    Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
    (val < 2 ^ width → readBitsAt env.mm.streamBase bitPos width env.mm.w t.mem = val) ∧
    (∀ bp len, (bp + len ≤ bitPos ∨ bitPos + width ≤ bp) →
      readBitsAt env.mm.streamBase bp len env.mm.w t.mem =
        readBitsAt env.mm.streamBase bp len env.mm.w s.mem) ∧
    (∀ bp len, (bp + len ≤ lo ∨ hi ≤ bp) →
      readBitsAt env.mm.streamBase bp len env.mm.w t.mem =
        readBitsAt env.mm.streamBase bp len env.mm.w s.mem) := by
  refine ⟨⟨hwf.frontier_fits, fun a => writeBitsAt_lt_two_pow hkw hwf.mem_fits val a⟩, rfl,
    fun hval => readBitsAt_writeBitsAt_self _ _ _ _ _ hval,
    fun _ _ h => readBitsAt_writeBitsAt_of_disjoint hv.w_pos (by omega) s.mem val,
    fun _ _ h => readBitsAt_writeBitsAt_of_disjoint hv.w_pos (by omega) s.mem val⟩

/-- `Memory.FramedTriple` for a single `writeBitsAtGenProg` write within `env.writeRegion`. -/
theorem writeBitsAt_init_ft {env : MinimapInitEnv} {X : ℕ} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    {bitPos width val : ℕ} (hkw : width ≤ env.mm.w) (hpos : bitPos < env.writeEndBit) :
    Memory.FramedTriple env.mm.w s
      (writeBitsAtGenProg (⟨env.mm.streamBase, bitPos, width, env.mm.w⟩, val))
      4 env.writeRegion fun r t =>
      r = () ∧ t =
        { mem := writeBitsAt env.mm.streamBase bitPos width env.mm.w s.mem val
          frontier := s.frontier } :=
  (writeBitsAtGenProg_framedTriple rfl hkw hpos hwf hv.frontier_writeEnd).mono le_rfl
    fun _ _ h => ⟨rfl, h⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
