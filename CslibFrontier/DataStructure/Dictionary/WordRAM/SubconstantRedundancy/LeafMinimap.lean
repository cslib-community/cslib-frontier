/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.DynamicMatching
public import CslibFrontier.DataStructure.Dictionary.Minimap
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Radix
import CslibFrontier.Foundations.Data.Nat.RadixUpdate
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Leaf Minimap Lookup, Query, and Overwrite on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024]; [Patrascu2008]). Over
`Bitstream` and `LeafSpillover`, this module defines the shared lookup-table and leaf invariants
(`MinimapEnv`, `MinimapTablesRep`, `LeafMinimapRep`, `LeafCtxValid`) and compiles header lookup
(`minimapLookupHeaderGenProg`), full query (`minimapQueryGenProg`), and in-place overwrite
(`minimapOverwriteGenProg`) into parameter-free (`¬ReadsWidth`) `Memory.Prog` subroutines certified
via `Memory.FramedTriple` and `Realizes .exact`. Atomic key replacement with relocation
(`Minimap.replace`) is realized in `LeafMinimapReplace`; the full dynamic dictionary tree remains
open under `#5349`.

The bitstream layout, register records, and Word-RAM realizations are original formalization
infrastructure over `Minimap`.

## Main definitions

* `MinimapEnv`, `MinimapEnv.Valid`, `mmSubTabOff`, `mmLookupEndOff`, `MinimapTablesRep`: shared
  lookup-table parameters, validity predicate, contiguous offsets (`powK` and `subTab`), and
  invariant.
* `LeafLoc`, `MinimapLeafCtx`, `LeafEntry`, `MinimapLookupResult`, `MinimapQueryResult`,
  `LeafMinimapRep`, `LeafCtxValid`: leaf register records and invariants.
* `minimapLookupHeaderGenProg`, `MinimapLookupHeaderPre`, `minimapQueryGenProg`, `MinimapQueryPre`,
  `minimapOverwriteGenProg`, `MinimapOverwritePre`: `Memory.Prog` operations and safety domains.

## Main results

* `MinimapTablesRep.congr`, `LeafMinimapRep.congr`: frame congruence for shared lookup tables and
  leaves.
* `minimapLookupHeader_framedTriple` (`≤ 6`), `realizes_minimapLookupHeaderGen`,
  `minimapQuery_framedTriple` (`≤ 12`), `realizes_minimapQueryGen`,
  `minimapOverwrite_framedTriple` (`≤ 22`), `minimapOverwrite_framedTriple_of_notMem` (`≤ 8`),
  `realizes_minimapOverwriteGen`: framed specifications and uniform `Realizes .exact` certificates.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
* [M. Pătrașcu, *Succincter*][Patrascu2008]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
open Cslib.Tactic
open Finset

private theorem replaceDigitBaseK_spec {n K : ℕ} (sv : Fin n → Fin K) (r : Fin n) (kNew : Fin K) :
    (sv r).val * K ^ r.val ≤ (finFunctionFinEquiv sv).val ∧
    ((finFunctionFinEquiv sv).val - (sv r).val * K ^ r.val) + kNew.val * K ^ r.val =
      (finFunctionFinEquiv (Function.update sv r kNew)).val := by
  have hle : (sv r).val * K ^ r.val ≤ (finFunctionFinEquiv sv).val :=
    (finFunctionFinEquiv_apply sv).symm ▸ Finset.single_le_sum
      (f := fun j : Fin n => (sv j).val * K ^ j.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  have := Nat.finFunctionFinEquiv_update_add sv r kNew
  exact ⟨hle, by omega⟩

/-- Runtime parameter record for shared `Minimap` lookup tables and leaf operations. -/
structure MinimapEnv where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Leaf ID universe size `U'`. -/
  uLeaf : ℕ
  /-- Leaf slot capacity `n'`. -/
  nLeaf : ℕ
  /-- Spillover radix `K = Spillover.spillUniv X nLeaf`. -/
  spillRadix : ℕ
  /-- Leaf header bit width `hdrBits` (`≤ w`). -/
  hdrBits : ℕ
  /-- Entry bit width `subEntryBits` of `subTab` (`≤ w`). -/
  subEntryBits : ℕ
  /-- Starting bit offset of `powK` (and of the contiguous shared lookup-table block). -/
  mmTabBitOff : ℕ
  /-- Precomputed bit offset of `subTab`. -/
  subTabOff : ℕ
  deriving DecidableEq

/-- Faithful 9-word encoding of `MinimapEnv`. -/
word_enc_structure encMinimapEnv : MinimapEnv where
  w : wordWords, streamBase : wordWords, uLeaf : wordWords, nLeaf : wordWords,
  spillRadix : wordWords, hdrBits : wordWords, subEntryBits : wordWords, mmTabBitOff : wordWords,
  subTabOff : wordWords

instance : WordEncoding MinimapEnv := ⟨9, encMinimapEnv⟩

/-- Starting bit offset of the `subTab` sub-table. -/
@[expose] def mmSubTabOff (e : MinimapEnv) : ℕ := e.mmTabBitOff + (e.nLeaf + 1) * e.hdrBits

/-- End bit offset of the contiguous shared lookup-table block (`powK` and `subTab`). -/
@[expose] def mmLookupEndOff (e : MinimapEnv) : ℕ :=
  mmSubTabOff e + (e.uLeaf.choose e.nLeaf) * e.uLeaf * e.subEntryBits

/-- Shared parameter, bit-width, and layout-offset validity predicate for `MinimapEnv`. -/
structure MinimapEnv.Valid (e : MinimapEnv) (X : ℕ) : Prop where
  /-- Leaf capacity `n'` is positive. -/
  nLeaf_pos : 1 ≤ e.nLeaf
  /-- Leaf capacity does not exceed the key-ID universe. -/
  nLeaf_le_uLeaf : e.nLeaf ≤ e.uLeaf
  /-- Cached `spillRadix` equals `Spillover.spillUniv X nLeaf`. -/
  spillRadix_eq : e.spillRadix = Spillover.spillUniv X e.nLeaf
  /-- Spillover radix is positive. -/
  spillRadix_pos : 1 ≤ e.spillRadix
  /-- Header universe fits in `e.hdrBits` bits. -/
  hdrUniv_le_pow : Minimap.headerUniv e.uLeaf e.nLeaf X e.nLeaf ≤ 2 ^ e.hdrBits
  /-- Header bit width fits in a machine word. -/
  hdrBits_le_w : e.hdrBits ≤ e.w
  /-- `subTab` entry width fits in a machine word. -/
  subEntryBits_le_w : e.subEntryBits ≤ e.w
  /-- Cached `subTabOff` matches `mmSubTabOff e`. -/
  subTabOff_eq : e.subTabOff = mmSubTabOff e

/-- Pure representation invariant certifying that the shared lookup tables (`powK` and `subTab`)
at `e.mmTabBitOff` encode exact powers of `K` and `DynamicMatching.matching` lookup entries for
`scheme`. -/
structure MinimapTablesRep (e : MinimapEnv) (X : ℕ)
    (scheme : DynamicMatching.Scheme e.uLeaf e.nLeaf) (mem : ℕ → ℕ) extends
    MinimapEnv.Valid e X where
  /-- `powK` stores `e.spillRadix ^ r` for every `0 ≤ r ≤ e.nLeaf`. -/
  powK_eq : ∀ r ≤ e.nLeaf,
    readBitsAt e.streamBase (e.mmTabBitOff + r * e.hdrBits) e.hdrBits e.w mem = e.spillRadix ^ r
  /-- `subTab` stores `0` for inactive `u`, or `1 + rank + n' * slot` for active `u`. -/
  subTab_eq : ∀ (subIdx : Fin (e.uLeaf.choose e.nLeaf)) (u : Fin e.uLeaf),
    let S := (Cslib.BitString.subsetEquiv e.uLeaf e.nLeaf).symm subIdx
    readBitsAt e.streamBase (e.subTabOff + (subIdx.val * e.uLeaf + u.val) * e.subEntryBits)
      e.subEntryBits e.w mem =
      if hu : u ∈ S.val then
        1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, hu⟩).val +
          e.nLeaf * (DynamicMatching.matching scheme S.val S.property.le ⟨u, hu⟩).val
      else 0

section
variable {e : MinimapEnv} {X : ℕ} {scheme : DynamicMatching.Scheme e.uLeaf e.nLeaf} {mem : ℕ → ℕ}

private theorem mm_congr_read {mem' : ℕ → ℕ}
    (heq : ∀ off width, e.mmTabBitOff ≤ off → off + width ≤ mmLookupEndOff e →
      readBitsAt e.streamBase off width e.w mem' = readBitsAt e.streamBase off width e.w mem)
    {off₀ idx count width : ℕ} (hbase : e.mmTabBitOff ≤ off₀) (hidx : idx < count)
    (hend : off₀ + count * width ≤ mmLookupEndOff e) :
    readBitsAt e.streamBase (off₀ + idx * width) width e.w mem' =
      readBitsAt e.streamBase (off₀ + idx * width) width e.w mem :=
  heq _ _ (by omega) (by
    have := StrideOmega.mul_add_le_of_lt (s := width) hidx
    omega)

/-- `MinimapTablesRep` depends only on bits inside `[e.mmTabBitOff, mmLookupEndOff e)`. -/
theorem MinimapTablesRep.congr {mem' : ℕ → ℕ} (h : MinimapTablesRep e X scheme mem)
    (heq : ∀ off width, e.mmTabBitOff ≤ off → off + width ≤ mmLookupEndOff e →
      readBitsAt e.streamBase off width e.w mem' = readBitsAt e.streamBase off width e.w mem) :
    MinimapTablesRep e X scheme mem' :=
  have htab : e.mmTabBitOff + (e.nLeaf + 1) * e.hdrBits = mmSubTabOff e ∧
      mmSubTabOff e + (e.uLeaf.choose e.nLeaf) * e.uLeaf * e.subEntryBits = mmLookupEndOff e :=
    ⟨rfl, rfl⟩
  { h with
    powK_eq := fun r hr =>
      (mm_congr_read heq (count := e.nLeaf + 1) le_rfl (by omega) (by omega)).trans (h.powK_eq r hr)
    subTab_eq := fun subIdx u =>
      have hsub := h.subTabOff_eq
      (mm_congr_read heq (count := (e.uLeaf.choose e.nLeaf) * e.uLeaf) (by omega)
        (Nat.mul_comm subIdx.val e.uLeaf ▸ Nat.mul_add_lt_mul_of_lt_of_lt subIdx.isLt u.isLt)
        (by omega)).trans (h.subTab_eq subIdx u) }

private theorem MinimapTablesRep.subEntryBits_pos (htab : MinimapTablesRep e X scheme mem) :
    1 ≤ e.subEntryBits := by
  let subIdx : Fin (e.uLeaf.choose e.nLeaf) := ⟨0, Nat.choose_pos htab.nLeaf_le_uLeaf⟩
  let S := (Cslib.BitString.subsetEquiv e.uLeaf e.nLeaf).symm subIdx
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (S.property.symm ▸ htab.nLeaf_pos)
  have hst := htab.subTab_eq subIdx u
  dsimp only at hst
  rw [dite_eq_left hu] at hst
  have hlt := hst ▸ readBitsAt_lt e.streamBase
    (e.subTabOff + (subIdx.val * e.uLeaf + u.val) * e.subEntryBits) e.subEntryBits e.w mem
  by_contra h0
  have hb0 : e.subEntryBits = 0 := by omega
  rw [hb0, pow_zero] at hlt
  omega

/-- The leaf header width `e.hdrBits` is positive whenever `MinimapTablesRep` holds. -/
theorem MinimapTablesRep.hdrBits_pos (htab : MinimapTablesRep e X scheme mem) :
    0 < e.hdrBits := by
  by_contra h0
  have hb0 : e.hdrBits = 0 := by omega
  have hlt := readBitsAt_lt e.streamBase (e.mmTabBitOff + 0 * e.hdrBits) e.hdrBits e.w mem
  rw [htab.powK_eq 0 (Nat.zero_le _), pow_zero, hb0, pow_zero] at hlt
  omega

private theorem MinimapTablesRep.valBound_pos {Q V : ℕ}
    (htab : MinimapTablesRep e (Q * V) scheme mem) : 1 ≤ V := by
  have hpos : 1 ≤ Spillover.spillUniv (Q * V) e.nLeaf := htab.spillRadix_eq ▸ htab.spillRadix_pos
  by_contra h0
  have hV0 : V = 0 := by omega
  subst hV0
  rw [mul_zero, Spillover.spillUniv_of_le (Nat.zero_le _)] at hpos
  omega

/-- Mixed-radix leaf header `sp + K ^ n' * sub` fits in `e.hdrBits` bits. -/
theorem MinimapTablesRep.header_add_mul_lt_pow (htab : MinimapTablesRep e X scheme mem)
    {sp sub : ℕ} (hsp : sp < (Spillover.spillUniv X e.nLeaf) ^ e.nLeaf)
    (hsub : sub < e.uLeaf.choose e.nLeaf) :
    sp + (Spillover.spillUniv X e.nLeaf) ^ e.nLeaf * sub < 2 ^ e.hdrBits :=
  (Nat.add_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hsub hsp).trans_le htab.hdrUniv_le_pow

private theorem minimap_hdr_update_spec (htab : MinimapTablesRep e X scheme mem)
    (hdr : Fin (Minimap.headerUniv e.uLeaf e.nLeaf X e.nLeaf))
    (rU : Fin e.nLeaf) (kNew : Fin (Spillover.spillUniv X e.nLeaf)) :
    let K := Spillover.spillUniv X e.nLeaf
    let dec := (Minimap.headerEquiv e.uLeaf e.nLeaf K).symm hdr
    (dec.2 rU).val * K ^ rU.val ≤ hdr.val ∧
    (hdr.val - (dec.2 rU).val * K ^ rU.val) + kNew.val * K ^ rU.val =
      (Minimap.headerEquiv e.uLeaf e.nLeaf K (dec.1, Function.update dec.2 rU kNew)).val ∧
    (hdr.val - (dec.2 rU).val * K ^ rU.val) + kNew.val * K ^ rU.val < 2 ^ e.hdrBits := by
  intro K dec
  have hval : hdr.val = (finFunctionFinEquiv dec.2).val +
      K ^ e.nLeaf * (Cslib.BitString.subsetEquiv _ _ dec.1).val :=
    Minimap.val_eq_headerEquiv_symm hdr
  obtain ⟨hle, hrep⟩ := replaceDigitBaseK_spec dec.2 rU kNew
  have heq : (hdr.val - (dec.2 rU).val * K ^ rU.val) + kNew.val * K ^ rU.val =
      (Minimap.headerEquiv e.uLeaf e.nLeaf K (dec.1, Function.update dec.2 rU kNew)).val := by
    rw [Minimap.val_headerEquiv, hval, ← hrep]
    omega
  refine ⟨by omega, heq, ?_⟩
  rw [heq, Minimap.val_headerEquiv]
  exact htab.header_add_mul_lt_pow (finFunctionFinEquiv _).isLt
    (Cslib.BitString.subsetEquiv _ _ dec.1).isLt

end

/-- Bitstream location `(hdrBitOff, slotsBitOff)` of a single fixed-capacity leaf minimap. -/
structure LeafLoc where
  /-- Global bit offset of the leaf header field in `streamBase`. -/
  hdrBitOff : ℕ
  /-- Global bit offset of the `nLeaf` packed `memBits`-bit payload slots in `streamBase`. -/
  slotsBitOff : ℕ
  deriving DecidableEq

/-- Faithful 2-word encoding of `LeafLoc`. -/
word_enc_structure encLeafLoc : LeafLoc where hdrBitOff : wordWords, slotsBitOff : wordWords

instance : WordEncoding LeafLoc := ⟨2, encLeafLoc⟩

/-- Bundled runtime context `(env, spill, loc)` for leaf `Minimap` operations. -/
structure MinimapLeafCtx where
  /-- Shared `Minimap` lookup-table parameters and offsets. -/
  env : MinimapEnv
  /-- Leaf spillover packing/unpacking parameters. -/
  spill : LeafSpillParams
  /-- Bitstream bit offsets of the leaf header and payload slots. -/
  loc : LeafLoc
  deriving DecidableEq

/-- Faithful 16-word encoding of `MinimapLeafCtx`. -/
word_enc_structure encMinimapLeafCtx : MinimapLeafCtx where
  env : encMinimapEnv, spill : encLeafSpillParams, loc : encLeafLoc

instance : WordEncoding MinimapLeafCtx := ⟨16, encMinimapLeafCtx⟩

/-- Leaf key-payload triple `(key, quot, val)` for `Minimap` overwrite and replacement. -/
structure LeafEntry where
  /-- Local leaf key ID `u ∈ Fin uLeaf`. -/
  key : ℕ
  /-- Quotient part `q < Q`. -/
  quot : ℕ
  /-- Value part `v < V`. -/
  val : ℕ
  deriving DecidableEq

/-- Faithful 3-word encoding of `LeafEntry`. -/
word_enc_structure encLeafEntry : LeafEntry where
  key : wordWords, quot : wordWords, val : wordWords

instance : WordEncoding LeafEntry := ⟨3, encLeafEntry⟩

/-- Return record `(found, rank, spill, slot)` of `minimapLookupHeaderGenProg`. -/
structure MinimapLookupResult where
  /-- Indicator `1` if the key is active in the header, `0` otherwise. -/
  found : ℕ
  /-- Sorted rank of the key in the active set (`0` when `found = 0`). -/
  rank : ℕ
  /-- Spillover digit `k_u` of the key (`0` when `found = 0`). -/
  spill : ℕ
  /-- Matched payload slot index `b_u` of the key (`0` when `found = 0`). -/
  slot : ℕ
  deriving DecidableEq

/-- Faithful 4-word encoding of `MinimapLookupResult`. -/
word_enc_structure encMinimapLookupResult : MinimapLookupResult where
  found : wordWords, rank : wordWords, spill : wordWords, slot : wordWords

instance : WordEncoding MinimapLookupResult := ⟨4, encMinimapLookupResult⟩

/-- Return record `(found, quot, val)` of `minimapQueryGenProg`. -/
structure MinimapQueryResult where
  /-- Indicator `1` if the key is present in the leaf, `0` otherwise. -/
  found : ℕ
  /-- Decoded quotient `q < Q` (`0` when `found = 0`). -/
  quot : ℕ
  /-- Decoded value `v < V` (`0` when `found = 0`). -/
  val : ℕ
  deriving DecidableEq

/-- Faithful 3-word encoding of `MinimapQueryResult`. -/
word_enc_structure encMinimapQueryResult : MinimapQueryResult where
  found : wordWords, quot : wordWords, val : wordWords

instance : WordEncoding MinimapQueryResult := ⟨3, encMinimapQueryResult⟩

/-- Pure bitstream representation invariant tying `loc` in `mem` to a well-formed
`Minimap.FixedEncoded e.uLeaf e.nLeaf X`. -/
structure LeafMinimapRep (e : MinimapEnv) (mSp X : ℕ)
    (scheme : DynamicMatching.Scheme e.uLeaf e.nLeaf) (loc : LeafLoc)
    (enc : Minimap.FixedEncoded e.uLeaf e.nLeaf X) (mem : ℕ → ℕ) : Prop where
  /-- Encoded leaf is well-formed under `scheme`. -/
  wf : Minimap.WellFormed le_rfl scheme enc
  /-- Header bits at `loc.hdrBitOff` equal `enc.header.val`. -/
  hdr_eq : readBitsAt e.streamBase loc.hdrBitOff e.hdrBits e.w mem = enc.header.val
  /-- Slot `b` at `loc.slotsBitOff + b * mSp` stores `(enc.slots b).val`. -/
  slots_eq : ∀ b : Fin e.nLeaf,
    readLeafSlotVal e.streamBase (loc.slotsBitOff + b.val * mSp) mSp e.w mem = (enc.slots b).val

/-- `LeafMinimapRep` depends only on the header field and the `nLeaf` spillover slots. -/
theorem LeafMinimapRep.congr {e : MinimapEnv} {mSp X : ℕ}
    {scheme : DynamicMatching.Scheme e.uLeaf e.nLeaf} {loc : LeafLoc}
    {enc : Minimap.FixedEncoded e.uLeaf e.nLeaf X} {mem mem' : ℕ → ℕ}
    (h : LeafMinimapRep e mSp X scheme loc enc mem)
    (hhdr : readBitsAt e.streamBase loc.hdrBitOff e.hdrBits e.w mem' =
      readBitsAt e.streamBase loc.hdrBitOff e.hdrBits e.w mem)
    (hslots : ∀ b : Fin e.nLeaf,
      readLeafSlot e.streamBase (loc.slotsBitOff + b.val * mSp) mSp e.w mem' =
        readLeafSlot e.streamBase (loc.slotsBitOff + b.val * mSp) mSp e.w mem) :
    LeafMinimapRep e mSp X scheme loc enc mem' where
  wf := h.wf
  hdr_eq := hhdr.trans h.hdr_eq
  slots_eq b := by
    dsimp only [readLeafSlotVal]
    rw [hslots b]
    exact h.slots_eq b

/-- Shared validity bundle for leaf `Minimap` operations on `ctx` against bitstream state `s`. -/
structure LeafCtxValid (w totalBits Q V : ℕ) (ctx : MinimapLeafCtx)
    (scheme : DynamicMatching.Scheme ctx.env.uLeaf ctx.env.nLeaf)
    (enc : Minimap.FixedEncoded ctx.env.uLeaf ctx.env.nLeaf (Q * V)) (s : Memory.State) : Prop where
  /-- Environment word width equals machine word width `w`. -/
  env_w : ctx.env.w = w
  /-- Spillover word width equals machine word width `w`. -/
  spill_w : ctx.spill.w = w
  /-- Machine word width satisfies `11 ≤ w` (for two-word spillover arithmetic). -/
  w_ge : 11 ≤ w
  /-- Spillover value bound equals `V`. -/
  valBound_eq : ctx.spill.valBound = V
  /-- Value bound `V` fits in `w` bits. -/
  valBound_lt : V < 2 ^ w
  /-- Spillover memory width equals `Spillover.memBits (Q * V) nLeaf`. -/
  memBits_eq : ctx.spill.memBits = Spillover.memBits (Q * V) ctx.env.nLeaf
  /-- Quotient bound `Q` fits within `2 ^ w`. -/
  quot_le : Q ≤ 2 ^ w
  /-- Header bits lie inside `[0, totalBits)`. -/
  hdr_bd : ctx.loc.hdrBitOff + ctx.env.hdrBits ≤ totalBits
  /-- Packed payload slots lie inside `[0, totalBits)`. -/
  slots_bd : ctx.loc.slotsBitOff + ctx.env.nLeaf * ctx.spill.memBits ≤ totalBits
  /-- Shared lookup tables (`powK` and `subTab`) lie inside `[0, totalBits)`. -/
  tables_bd : mmLookupEndOff ctx.env ≤ totalBits
  /-- Unified bitstream is allocated below `s.frontier`. -/
  frontier_le : ctx.env.streamBase + packedWords totalBits 1 w ≤ s.frontier
  /-- Shared lookup tables are valid in `s.mem`. -/
  tables_rep : MinimapTablesRep ctx.env (Q * V) scheme s.mem
  /-- Leaf header and slots represent `enc` in `s.mem`. -/
  leaf_rep : LeafMinimapRep ctx.env ctx.spill.memBits (Q * V) scheme ctx.loc enc s.mem

/-- Parameter-free `Memory.Prog` realizing `Minimap.lookupHeader` against shared lookup tables. -/
def minimapLookupHeaderGenProg : MinimapEnv × (ℕ × ℕ) → Memory.Prog MinimapLookupResult
  | (e, (hdr, u)) => do
    let kPowN ← readBitsAtGenProg
      ⟨e.streamBase, e.mmTabBitOff + e.nLeaf * e.hdrBits, e.hdrBits, e.w⟩
    let subIdx ← pure (hdr / kPowN)
    let spillIdx ← pure (hdr % kPowN)
    let entry ← readBitsAtGenProg
      ⟨e.streamBase, e.subTabOff + (subIdx * e.uLeaf + u) * e.subEntryBits, e.subEntryBits, e.w⟩
    if entry = 0 then pure ⟨0, 0, 0, 0⟩
    else
      let dec ← pure (entry - 1)
      let rU ← pure (dec % e.nLeaf)
      let bU ← pure (dec / e.nLeaf)
      let kPowR ← readBitsAtGenProg ⟨e.streamBase, e.mmTabBitOff + rU * e.hdrBits, e.hdrBits, e.w⟩
      let kU ← pure ((spillIdx / kPowR) % e.spillRadix)
      pure ⟨1, rU, kU, bU⟩

/-- Visible safety domain for `minimapLookupHeaderGenProg`. -/
@[expose] def MinimapLookupHeaderPre (w : ℕ) : MinimapEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (hdr, u)), s =>
    ∃ totalBits,
      e.w = w ∧ 1 ≤ e.nLeaf ∧ 1 ≤ e.spillRadix ∧ e.hdrBits ≤ w ∧ 1 ≤ e.subEntryBits ∧
      e.subEntryBits ≤ w ∧ u < e.uLeaf ∧
      hdr < (e.uLeaf.choose e.nLeaf) *
        readBitsAt e.streamBase (e.mmTabBitOff + e.nLeaf * e.hdrBits) e.hdrBits w s.mem ∧
      (∀ r ≤ e.nLeaf,
        1 ≤ readBitsAt e.streamBase (e.mmTabBitOff + r * e.hdrBits) e.hdrBits w s.mem) ∧
      e.subTabOff = mmSubTabOff e ∧ mmLookupEndOff e ≤ totalBits ∧
      Fits w totalBits ∧ e.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- Every entry `r ≤ e.nLeaf` of the `powK` table lies strictly inside `[0, totalBits)`. -/
theorem minimap_powK_off_lt {totalBits r : ℕ} {e : MinimapEnv}
    (hhb_pos : 0 < e.hdrBits) (hr : r ≤ e.nLeaf) (htab_bd : mmLookupEndOff e ≤ totalBits) :
    e.mmTabBitOff + r * e.hdrBits < totalBits := by
  have := StrideOmega.mul_add_le_of_lt (s := e.hdrBits) (show r < e.nLeaf + 1 by omega)
  unfold mmLookupEndOff mmSubTabOff at htab_bd
  omega

private theorem mm_subTab_off_lt {totalBits subIdx u : ℕ} {e : MinimapEnv}
    (hsub_lt : subIdx < e.uLeaf.choose e.nLeaf) (hu_lt : u < e.uLeaf) (hseb1 : 1 ≤ e.subEntryBits)
    (hso_eq : e.subTabOff = mmSubTabOff e) (htab_bd : mmLookupEndOff e ≤ totalBits) :
    e.subTabOff + (subIdx * e.uLeaf + u) * e.subEntryBits < totalBits := by
  have := StrideOmega.mul_add_le_of_lt (s := e.subEntryBits)
    (Nat.mul_comm subIdx e.uLeaf ▸ Nat.mul_add_lt_mul_of_lt_of_lt hsub_lt hu_lt)
  unfold mmLookupEndOff at htab_bd
  rw [← hso_eq] at htab_bd
  omega

/-- Uniform parameter-free `Realizes .exact` certificate for `minimapLookupHeaderGenProg`. -/
theorem realizes_minimapLookupHeaderGen :
    Realizes .exact minimapLookupHeaderGenProg WordEncoding.encode WordEncoding.encode
      MinimapLookupHeaderPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨e, ⟨hdr, u⟩⟩
    dsimp only at *
    obtain ⟨totalBits, hew, hn1, hK1, hhb_w, hseb1, hseb_w, hu_lt, hhdr_lt,
      hpow_pos, hso_eq, htab_bd, hfit_tb, hfr⟩ := h
    subst hew
    have hw : 0 < e.w := by omega
    set kPowN := readBitsAt e.streamBase (e.mmTabBitOff + e.nLeaf * e.hdrBits) e.hdrBits e.w s.mem
    have hkPowN_pos : 1 ≤ kPowN := hpow_pos e.nLeaf le_rfl
    have hhb_pos : 0 < e.hdrBits := by
      by_contra h0
      have hb0 : e.hdrBits = 0 := by omega
      have hlt : kPowN < 2 ^ e.hdrBits := readBitsAt_lt _ _ _ _ _
      rw [hb0, pow_zero] at hlt
      omega
    have hpowN_off := minimap_powK_off_lt hhb_pos le_rfl htab_bd
    have hsub_off := mm_subTab_off_lt (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) hu_lt hseb1
      hso_eq htab_bd
    have hidx_le := Nat.le_mul_of_pos_right ((hdr / kPowN) * e.uLeaf + u) hseb1
    have hsub_le := Nat.le_mul_of_pos_right (hdr / kPowN) (by omega : 0 < e.uLeaf)
    have hsp_lt : hdr % kPowN < 2 ^ e.w := (Nat.mod_lt hdr hkPowN_pos).trans
      ((readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hhb_w))
    have h1_lt : 1 < 2 ^ e.w := Nat.one_lt_two_pow hw.ne'
    set entry := readBitsAt e.streamBase
      (e.subTabOff + ((hdr / kPowN) * e.uLeaf + u) * e.subEntryBits) e.subEntryBits e.w s.mem
    have hent_lt_w : entry < 2 ^ e.w :=
      (readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hseb_w)
    have hrU_lt : (entry - 1) % e.nLeaf < e.nLeaf := Nat.mod_lt _ hn1
    have hbU_le := Nat.div_le_self (entry - 1) e.nLeaf
    have hpowR_off := minimap_powK_off_lt hhb_pos hrU_lt.le htab_bd
    set kPowR := readBitsAt e.streamBase
      (e.mmTabBitOff + ((entry - 1) % e.nLeaf) * e.hdrBits) e.hdrBits e.w s.mem
    have hkPowR_pos : 1 ≤ kPowR := hpow_pos ((entry - 1) % e.nLeaf) hrU_lt.le
    have hdiv_sp := Nat.div_le_self (hdr % kPowN) kPowR
    have hmod_sp := Nat.mod_le ((hdr % kPowN) / kPowR) e.spillRadix
    repeat rw [clientState_readBitsAtGenProg] at *
    try simp only [clientResult_readBitsAtGenProg] at *
    dsimp only [kPowN, entry, kPowR, BitAccessPre, Fits] at *
  all_goals first
    | exact ⟨totalBits, rfl, hw, hhb_w, hpowN_off, hfr⟩
    | exact ⟨totalBits, rfl, hw, hseb_w, hsub_off, hfr⟩
    | exact ⟨totalBits, rfl, hw, hhb_w, hpowR_off, hfr⟩
    | omega

/-- `Memory.FramedTriple` specification for `minimapLookupHeaderGenProg`, proving cost `≤ 6`,
empty modifies-set, and exact agreement with `Minimap.lookupHeader`. -/
theorem minimapLookupHeader_framedTriple {w totalBits X : ℕ} {e : MinimapEnv}
    {scheme : DynamicMatching.Scheme e.uLeaf e.nLeaf} {s : Memory.State}
    (hew : e.w = w) (htab_bd : mmLookupEndOff e ≤ totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hrep : MinimapTablesRep e X scheme s.mem)
    (hdr : Fin (Minimap.headerUniv e.uLeaf e.nLeaf X e.nLeaf)) (u : Fin e.uLeaf) :
    Memory.FramedTriple w s (minimapLookupHeaderGenProg (e, (hdr.val, u.val))) 6 ∅ fun out t =>
      t = s ∧
      match Minimap.lookupHeader scheme hdr u with
      | none => out = ⟨0, 0, 0, 0⟩
      | some (kU, bU) =>
        let dec := (Minimap.headerEquiv e.uLeaf e.nLeaf (Spillover.spillUniv X e.nLeaf)).symm hdr
        ∃ (hu : u ∈ dec.1.val),
          out = ⟨1, ((dec.1.val.orderIsoOfFin dec.1.property).symm ⟨u, hu⟩).val,
            kU.val, bU.val⟩ := by
  have hw : 0 < w := hew ▸ hrep.hdrBits_pos.trans_le hrep.hdrBits_le_w
  set K := Spillover.spillUniv X e.nLeaf
  set dec := (Minimap.headerEquiv e.uLeaf e.nLeaf K).symm hdr
  set subIdx := Cslib.BitString.subsetEquiv e.uLeaf e.nLeaf dec.1
  set spillIdx := finFunctionFinEquiv dec.2
  have hK_eq : e.spillRadix = K := hrep.spillRadix_eq
  have hrt (off width : ℕ) (hlt : off < totalBits) :=
    readBitsAtGenProg_framedTriple (w := w) (totalBits := totalBits)
      (a := ⟨e.streamBase, off, width, e.w⟩) (s := s) hew hw hlt hfr
  have hpowK (r : ℕ) (hr : r ≤ e.nLeaf) :
      readBitsAt e.streamBase (e.mmTabBitOff + r * e.hdrBits) e.hdrBits w s.mem = K ^ r := by
    rw [← hew, hrep.powK_eq r hr, hK_eq]
  have hsubTab : readBitsAt e.streamBase (e.subTabOff + (subIdx.val * e.uLeaf + u.val) *
      e.subEntryBits) e.subEntryBits w s.mem =
      if hu : u ∈ dec.1.val then
        1 + ((dec.1.val.orderIsoOfFin dec.1.property).symm ⟨u, hu⟩).val +
          e.nLeaf * (DynamicMatching.matching scheme dec.1.val dec.1.property.le ⟨u, hu⟩).val
      else 0 := by
    have h := hrep.subTab_eq subIdx u
    dsimp only at h
    rwa [Equiv.symm_apply_apply, hew] at h
  dsimp only [minimapLookupHeaderGenProg]
  simp only [pure_bind]
  refine (hrt _ _ (minimap_powK_off_lt hrep.hdrBits_pos le_rfl htab_bd)).call_eq (c₂ := 4)
    subset_rfl ?_
  rw [hpowK e.nLeaf le_rfl, show hdr.val / K ^ e.nLeaf = subIdx.val by
      rw [Minimap.val_eq_headerEquiv_symm hdr, Nat.mul_comm (K ^ e.nLeaf),
        Nat.add_mul_div_right _ _ (Nat.pow_pos (hK_eq ▸ hrep.spillRadix_pos)),
        Nat.div_eq_zero_iff.mpr (.inr spillIdx.isLt), zero_add],
    show hdr.val % K ^ e.nLeaf = spillIdx.val by
      rw [Minimap.val_eq_headerEquiv_symm hdr, Nat.mul_comm (K ^ e.nLeaf),
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt spillIdx.isLt]]
  refine (hrt _ _ (mm_subTab_off_lt subIdx.isLt u.isLt hrep.subEntryBits_pos
    hrep.subTabOff_eq htab_bd)).call_eq (c₂ := 2) subset_rfl ?_
  rw [hsubTab]
  by_cases hu : u ∈ dec.1.val
  · rw [dite_eq_left hu]
    set rU := (dec.1.val.orderIsoOfFin dec.1.property).symm ⟨u, hu⟩
    set bU := DynamicMatching.matching scheme dec.1.val dec.1.property.le ⟨u, hu⟩
    rw [ite_eq_right (by omega : 1 + rU.val + e.nLeaf * bU.val ≠ 0),
      show 1 + rU.val + e.nLeaf * bU.val - 1 = rU.val + bU.val * e.nLeaf by
        rw [Nat.mul_comm]
        omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt rU.isLt,
      Nat.add_mul_div_right _ _ hrep.nLeaf_pos, Nat.div_eq_zero_iff.mpr (.inr rU.isLt), zero_add]
    refine (hrt _ _ (minimap_powK_off_lt hrep.hdrBits_pos rU.isLt.le htab_bd)).call_eq (c₂ := 0)
      subset_rfl ?_
    rw [hpowK rU.val rU.isLt.le, hK_eq, ← Cslib.Radix.digit_eq_div_pow_mod,
      Cslib.Radix.digit_finFunctionFinEquiv dec.2 rU]
    exact Memory.FramedTriple.pure
      ⟨rfl, (Minimap.lookupHeader_of_mem le_rfl scheme hdr hu).symm ▸ ⟨hu, rfl⟩⟩
  · rw [dite_eq_right hu, ite_eq_left rfl]
    exact (Memory.FramedTriple.pure
      ⟨rfl, (Minimap.lookupHeader_of_notMem scheme hu).symm ▸ rfl⟩).mono (Nat.zero_le _)
      fun _ _ h => h

/-- Parameter-free `Memory.Prog` leaf query realizing `Minimap.queryFin`. -/
def minimapQueryGenProg : MinimapLeafCtx × ℕ → Memory.Prog MinimapQueryResult
  | (ctx, u) => do
    let hdr ← readBitsAtGenProg ⟨ctx.env.streamBase, ctx.loc.hdrBitOff, ctx.env.hdrBits, ctx.env.w⟩
    let lkp ← minimapLookupHeaderGenProg (ctx.env, (hdr, u))
    if lkp.found = 0 then pure ⟨0, 0, 0⟩
    else
      let slotOff ← pure (ctx.loc.slotsBitOff + lkp.slot * ctx.spill.memBits)
      let (mLo, mHi) ← readLeafSlotGenProg
        ⟨ctx.env.streamBase, slotOff, ctx.spill.memBits, ctx.env.w⟩
      let (q, v) ← unpackLeafSpilloverGenProg (ctx.spill, ⟨lkp.spill, mLo, mHi⟩)
      pure ⟨1, q, v⟩

/-- Visible safety domain for `minimapQueryGenProg`. -/
@[expose] def MinimapQueryPre (w : ℕ) : MinimapLeafCtx × ℕ → Memory.State → Prop
  | (ctx, u), s =>
    ∃ totalBits Q scheme enc,
      LeafCtxValid w totalBits Q ctx.spill.valBound ctx scheme enc s ∧
      ctx.spill.muLo = barrettMuLo w ctx.spill.valBound ∧
      ctx.spill.muHi = barrettMuHi w ctx.spill.valBound ∧ u < ctx.env.uLeaf ∧ Fits w totalBits

/-- Parameter-free `Memory.Prog` in-place leaf value overwrite realizing `Minimap.overwrite`. -/
def minimapOverwriteGenProg : MinimapLeafCtx × LeafEntry → Memory.Prog Unit
  | (ctx, entry) => do
    let hdr ← readBitsAtGenProg ⟨ctx.env.streamBase, ctx.loc.hdrBitOff, ctx.env.hdrBits, ctx.env.w⟩
    let lkp ← minimapLookupHeaderGenProg (ctx.env, (hdr, entry.key))
    if lkp.found = 0 then pure ()
    else
      let sw ← packLeafSpilloverGenProg (ctx.spill, (entry.quot, entry.val))
      let kPowR ← readBitsAtGenProg
        ⟨ctx.env.streamBase, ctx.env.mmTabBitOff + lkp.rank * ctx.env.hdrBits,
          ctx.env.hdrBits, ctx.env.w⟩
      let oldTerm ← pure (lkp.spill * kPowR)
      let newTerm ← pure (sw.spill * kPowR)
      let hdr' ← pure ((hdr - oldTerm) + newTerm)
      let slotOff ← pure (ctx.loc.slotsBitOff + lkp.slot * ctx.spill.memBits)
      writeLeafSlotGenProg (⟨ctx.env.streamBase, slotOff, ctx.spill.memBits, ctx.env.w⟩,
        (sw.mLo, sw.mHi))
      writeBitsAtGenProg (⟨ctx.env.streamBase, ctx.loc.hdrBitOff, ctx.env.hdrBits, ctx.env.w⟩, hdr')

/-- Visible safety domain for `minimapOverwriteGenProg`. -/
@[expose] def MinimapOverwritePre (w : ℕ) : MinimapLeafCtx × LeafEntry → Memory.State → Prop
  | (ctx, entry), s =>
    ∃ totalBits Q scheme enc,
      LeafCtxValid w totalBits Q ctx.spill.valBound ctx scheme enc s ∧
      entry.quot < Q ∧ entry.val < ctx.spill.valBound ∧ entry.key < ctx.env.uLeaf ∧ Fits w totalBits

section
variable {w totalBits Q V : ℕ} {ctx : MinimapLeafCtx}
  {scheme : DynamicMatching.Scheme ctx.env.uLeaf ctx.env.nLeaf}
  {enc : Minimap.FixedEncoded ctx.env.uLeaf ctx.env.nLeaf (Q * V)} {s : Memory.State}

/-- Spillover radix `Spillover.spillUniv (Q * V) nLeaf` fits within `2 ^ w`. -/
theorem LeafCtxValid.spillUniv_le (hc : LeafCtxValid w totalBits Q V ctx scheme enc s) :
    Spillover.spillUniv (Q * V) ctx.env.nLeaf ≤ 2 ^ w := by
  have hch : 1 ≤ ctx.env.uLeaf.choose ctx.env.nLeaf := Nat.choose_pos hc.tables_rep.nLeaf_le_uLeaf
  have hpow : Spillover.spillUniv (Q * V) ctx.env.nLeaf ≤
      (Spillover.spillUniv (Q * V) ctx.env.nLeaf) ^ ctx.env.nLeaf :=
    Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hc.tables_rep.nLeaf_pos) _
  exact (hpow.trans (Nat.le_mul_of_pos_left _ hch)).trans
    (hc.tables_rep.hdrUniv_le_pow.trans
      (Nat.pow_le_pow_right two_pos (hc.env_w ▸ hc.tables_rep.hdrBits_le_w)))

/-- Payload slot width `ctx.spill.memBits` fits strictly below `2 * w`. -/
theorem LeafCtxValid.memBits_lt (hc : LeafCtxValid w totalBits Q V ctx scheme enc s) :
    ctx.spill.memBits < 2 * w := by
  rw [hc.memBits_eq]
  have hw := hc.w_ge
  have hprod : Q * V < 2 ^ (2 * w) := by
    rw [two_mul, Nat.pow_add]
    exact (Nat.mul_le_mul_right V hc.quot_le).trans_lt
      (Nat.mul_lt_mul_of_pos_left hc.valBound_lt (Nat.two_pow_pos w))
  exact memBits_lt_of_lt_two_pow (by omega) hprod

/-- Every slot `b : Fin ctx.env.nLeaf` fits inside `[0, totalBits)`. -/
theorem LeafCtxValid.slot_bd (hc : LeafCtxValid w totalBits Q V ctx scheme enc s)
    (b : Fin ctx.env.nLeaf) :
    ctx.loc.slotsBitOff + b.val * ctx.spill.memBits + ctx.spill.memBits ≤ totalBits := by
  have := StrideOmega.mul_add_le_of_lt (s := ctx.spill.memBits) b.isLt
  have := hc.slots_bd
  omega

/-- Shared safety setup for reading a leaf header and invoking `minimapLookupHeaderGenProg`. -/
theorem minimap_leaf_setup (hc : LeafCtxValid w totalBits Q V ctx scheme enc s) {u : ℕ}
    (hu_lt : u < ctx.env.uLeaf) (hfit_tb : Fits w totalBits) :
    BitAccessPre w ⟨ctx.env.streamBase, ctx.loc.hdrBitOff, ctx.env.hdrBits, ctx.env.w⟩ s ∧
    MinimapLookupHeaderPre w (ctx.env, (enc.header.val, u)) s := by
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le (by decide) hc.w_ge
  have hhdr_lt : ctx.loc.hdrBitOff < totalBits :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hc.tables_rep.hdrBits_pos) hc.hdr_bd
  have hhb_w : ctx.env.hdrBits ≤ w := hc.env_w ▸ hc.tables_rep.hdrBits_le_w
  exact ⟨⟨totalBits, hc.env_w, hw_pos, hhb_w, hhdr_lt, hc.frontier_le⟩,
    ⟨totalBits, hc.env_w, hc.tables_rep.nLeaf_pos, hc.tables_rep.spillRadix_pos, hhb_w,
      hc.tables_rep.subEntryBits_pos, hc.env_w ▸ hc.tables_rep.subEntryBits_le_w, hu_lt,
      by rw [← hc.env_w, hc.tables_rep.powK_eq ctx.env.nLeaf le_rfl, hc.tables_rep.spillRadix_eq]
         exact enc.header.isLt,
      fun r hr => by rw [← hc.env_w, hc.tables_rep.powK_eq r hr]
                     exact Nat.pow_pos hc.tables_rep.spillRadix_pos,
      hc.tables_rep.subTabOff_eq, hc.tables_bd, hfit_tb, hc.frontier_le⟩⟩

private theorem minimap_slot_decodeVal_lt (hwf : Minimap.WellFormed le_rfl scheme enc)
    {u : Fin ctx.env.uLeaf} {kU : Fin (Spillover.spillUniv (Q * V) ctx.env.nLeaf)}
    {bU : Fin ctx.env.nLeaf} (hopt : Minimap.lookupHeader scheme enc.header u = some (kU, bU))
    (hu_dec : u ∈ ((Minimap.headerEquiv ctx.env.uLeaf ctx.env.nLeaf
      (Spillover.spillUniv (Q * V) ctx.env.nLeaf)).symm enc.header).1.val) :
    Spillover.decodeVal (kU, enc.slots bU) < Q * V := by
  have his := (Minimap.wellFormed_iff_queryFin_isSome le_rfl scheme enc).mp hwf u
    (by rwa [Minimap.activeSet_eq_headerEquiv_symm])
  dsimp only [Minimap.queryFin] at his
  rw [hopt] at his
  dsimp only [Option.bind, Spillover.decode?] at his
  by_contra hdv
  rw [dite_eq_right hdv] at his
  simp at his

private theorem minimap_unpack_slot (hc : LeafCtxValid w totalBits Q V ctx scheme enc s)
    (hmuLo : ctx.spill.muLo = barrettMuLo w V) (hmuHi : ctx.spill.muHi = barrettMuHi w V)
    {u : Fin ctx.env.uLeaf} {kU : Fin (Spillover.spillUniv (Q * V) ctx.env.nLeaf)}
    {bU : Fin ctx.env.nLeaf} (hopt : Minimap.lookupHeader scheme enc.header u = some (kU, bU))
    (hu_dec : u ∈ ((Minimap.headerEquiv ctx.env.uLeaf ctx.env.nLeaf
      (Spillover.spillUniv (Q * V) ctx.env.nLeaf)).symm enc.header).1.val) :
    let slOff := ctx.loc.slotsBitOff + bU.val * ctx.spill.memBits
    let sw : LeafSpillWord := ⟨kU.val,
      (readLeafSlot ctx.env.streamBase slOff ctx.spill.memBits w s.mem).1,
      (readLeafSlot ctx.env.streamBase slOff ctx.spill.memBits w s.mem).2⟩
    UnpackLeafSpilloverPre w (ctx.spill, sw) s ∧
    Memory.FramedTriple w s (unpackLeafSpilloverGenProg (ctx.spill, sw)) 0 ∅ fun qv t =>
      t = s ∧ qv.1 = Spillover.decodeVal (kU, enc.slots bU) / V ∧
      qv.2 = Spillover.decodeVal (kU, enc.slots bU) % V ∧
      qv.1 < Q ∧ qv.2 < V ∧ qv.1 * V + qv.2 = Spillover.decodeVal (kU, enc.slots bU) := by
  have hwf_u := minimap_slot_decodeVal_lt hc.leaf_rep.wf hopt hu_dec
  have hlo_w :=
    (readLeafSlot_bounds ctx.env.streamBase (ctx.loc.slotsBitOff + bU.val * ctx.spill.memBits)
      ctx.spill.memBits w s.mem).1.trans_le (Nat.pow_le_pow_right two_pos (Nat.min_le_right _ _))
  exact unpackLeafSpillover_framedTriple (sp := ctx.spill) (s := s) hc.spill_w hc.w_ge
    hc.valBound_eq hc.valBound_lt hmuLo hmuHi hc.memBits_eq hc.quot_le rfl
    (hc.env_w ▸ hc.leaf_rep.slots_eq bU) hlo_w hwf_u

/-- `Memory.FramedTriple` specification for `minimapQueryGenProg`, proving cost `≤ 12`, empty
modifies-set, and exact agreement with `Minimap.queryFin`. -/
theorem minimapQuery_framedTriple (hc : LeafCtxValid w totalBits Q V ctx scheme enc s)
    (hmuLo : ctx.spill.muLo = barrettMuLo w V) (hmuHi : ctx.spill.muHi = barrettMuHi w V)
    (u : Fin ctx.env.uLeaf) :
    Memory.FramedTriple w s (minimapQueryGenProg (ctx, u.val)) 12 ∅ fun out t =>
      t = s ∧
      match (Minimap.queryFin scheme enc u).map finProdFinEquiv.symm with
      | none => out = ⟨0, 0, 0⟩
      | some (q, v) => out = ⟨1, q.val, v.val⟩ := by
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le (by decide) hc.w_ge
  have hhdr_lt : ctx.loc.hdrBitOff < totalBits :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hc.tables_rep.hdrBits_pos) hc.hdr_bd
  dsimp only [minimapQueryGenProg]
  refine (readBitsAtGenProg_framedTriple (w := w) (totalBits := totalBits)
    (a := ⟨ctx.env.streamBase, ctx.loc.hdrBitOff, ctx.env.hdrBits, ctx.env.w⟩) (s := s)
    hc.env_w hw_pos hhdr_lt hc.frontier_le).call_eq (c₂ := 10) subset_rfl ?_
  rw [show readBitsAt ctx.env.streamBase ctx.loc.hdrBitOff ctx.env.hdrBits w s.mem = enc.header.val
    from hc.env_w ▸ hc.leaf_rep.hdr_eq]
  refine (minimapLookupHeader_framedTriple hc.env_w hc.tables_bd hc.frontier_le
    hc.tables_rep enc.header u).call (c₂ := 4) subset_rfl fun lkp t₂ ⟨ht₂, hlkp₂⟩ _ => ?_
  rw [ht₂]
  rcases hopt : Minimap.lookupHeader scheme enc.header u with _ | ⟨kU, bU⟩
  · rw [hopt] at hlkp₂
    rw [hlkp₂, ite_eq_left rfl]
    exact (Memory.FramedTriple.pure ⟨rfl, by simp [Minimap.queryFin, hopt]⟩).mono (Nat.zero_le _)
      fun _ _ h => h
  · rw [hopt] at hlkp₂
    obtain ⟨hu_act, hlkp_eq⟩ := hlkp₂
    rw [hlkp_eq]
    dsimp only
    rw [ite_eq_right Nat.one_ne_zero]
    simp only [pure_bind]
    have hwf_u := minimap_slot_decodeVal_lt hc.leaf_rep.wf hopt hu_act
    obtain ⟨_, hunp⟩ := minimap_unpack_slot hc hmuLo hmuHi hopt hu_act
    refine (readLeafSlotGenProg_framedTriple (w := w) (totalBits := totalBits)
      (a := ⟨ctx.env.streamBase, ctx.loc.slotsBitOff + bU.val * ctx.spill.memBits,
        ctx.spill.memBits, ctx.env.w⟩) (s := s)
      hc.env_w hw_pos (hc.slot_bd bU) hc.frontier_le).call_eq (c₂ := 0) subset_rfl ?_
    refine hunp.call (c₂ := 0) subset_rfl fun qv t₄ ⟨ht₄, hq, hv, _, _, _⟩ _ =>
      ht₄ ▸ Memory.FramedTriple.pure ⟨rfl, ?_⟩
    dsimp only [Minimap.queryFin]
    rw [hopt]
    dsimp only [Option.bind, Spillover.decode?]
    rw [dite_eq_left hwf_u]
    have hfp : finProdFinEquiv.symm ⟨Spillover.decodeVal (kU, enc.slots bU), hwf_u⟩ =
        (⟨Spillover.decodeVal (kU, enc.slots bU) / V,
          Nat.div_lt_of_lt_mul (Nat.mul_comm Q V ▸ hwf_u)⟩,
         ⟨Spillover.decodeVal (kU, enc.slots bU) % V,
           Nat.mod_lt _ hc.tables_rep.valBound_pos⟩) := by
      apply finProdFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simpa only [finProdFinEquiv_apply_val] using (Nat.mod_add_div _ V).symm
    dsimp only [Option.map_some]
    rw [hfp, hq, hv]

end

/-- Uniform parameter-free `Realizes .exact` certificate for `minimapQueryGenProg`. -/
theorem realizes_minimapQueryGen :
    Realizes .exact minimapQueryGenProg WordEncoding.encode WordEncoding.encode
      MinimapQueryPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_minimapLookupHeaderGen, realizes_readLeafSlotGen,
    realizes_unpackLeafSpilloverGen]
  all_goals
    clear hwords
    rcases d with ⟨ctx, u⟩
    dsimp only at *
    obtain ⟨totalBits, Q, scheme, enc, hctx, hmuLo, hmuHi, hu_lt, hfit_tb⟩ := h
    have hw_pos : 0 < w := Nat.lt_of_lt_of_le (by decide) hctx.w_ge
    have h1_lt : 1 < 2 ^ w := Nat.one_lt_two_pow hw_pos.ne'
    obtain ⟨hhdr_pre, hlkp_pre⟩ := minimap_leaf_setup hctx hu_lt hfit_tb
    obtain ⟨hlkp_st, hlkp_res⟩ := (framedTriple_iff_realization.mp
      (minimapLookupHeader_framedTriple hctx.env_w hctx.tables_bd hctx.frontier_le
        hctx.tables_rep enc.header ⟨u, hu_lt⟩)).2.2.2
    dsimp only [LeafSlotPre, Fits] at *
  all_goals first
    | exact hhdr_pre
    | (rw [clientState_readBitsAtGenProg]
       simp only [clientResult_readBitsAtGenProg, hctx.leaf_rep.hdr_eq]
       exact hlkp_pre)
    | (repeat rw [clientState_readBitsAtGenProg] at *
       simp only [clientResult_readBitsAtGenProg, hctx.leaf_rep.hdr_eq, hlkp_st] at *
       rcases hopt : Minimap.lookupHeader scheme enc.header ⟨u, hu_lt⟩ with _ | ⟨kU, bU⟩
       · rw [hopt] at hlkp_res
         exact absurd (congrArg MinimapLookupResult.found hlkp_res) hc
       · rw [hopt] at hlkp_res
         obtain ⟨hu_act, hres⟩ := hlkp_res
         rw [hres] at *
         try dsimp only at *
         have hb_bd := hctx.slot_bd bU
         have := hctx.quot_le
         have := hctx.valBound_lt
         obtain ⟨hunp_pre, hunp_ft⟩ := minimap_unpack_slot hctx hmuLo hmuHi hopt hu_act
         have hunp_out := (framedTriple_iff_realization.mp hunp_ft).2.2.2
         first
           | exact ⟨totalBits, hctx.env_w, hw_pos, hctx.memBits_lt.le, hb_bd, fun _ => by omega,
               hctx.frontier_le⟩
           | omega
           | (rw [clientState_readLeafSlotGenProg]
              simp only [clientResult_readLeafSlotGenProg, hctx.env_w]
              exact hunp_pre))

private theorem minimap_overwrite_eq_mk {U' n' X : ℕ} (scheme : DynamicMatching.Scheme U' n')
    {enc : Minimap.FixedEncoded U' n' X} (hwf : Minimap.WellFormed le_rfl scheme enc)
    {u : Fin U'} (hu : u ∈ Minimap.activeSet enc) {v : ℕ} (hv : v < X) :
    let dec := (Minimap.headerEquiv U' n' (Spillover.spillUniv X n')).symm enc.header
    have hu_dec : u ∈ dec.1.val := by rwa [Minimap.activeSet_eq_headerEquiv_symm] at hu
    let ep := Spillover.encode n' (⟨v, hv⟩ : Fin X)
    Minimap.Encoded.mk (Minimap.headerEquiv U' n' (Spillover.spillUniv X n') (dec.1,
      Function.update dec.2 ((dec.1.val.orderIsoOfFin dec.1.property).symm ⟨u, hu_dec⟩) ep.1))
      (Function.update enc.slots (DynamicMatching.matching scheme dec.1.val dec.1.property.le
        ⟨u, hu_dec⟩) ep.2) = Minimap.overwrite le_rfl scheme enc u v hv := by
  intro dec hu_dec ep
  set rU := (dec.1.val.orderIsoOfFin dec.1.property).symm ⟨u, hu_dec⟩
  set bU := DynamicMatching.matching scheme dec.1.val dec.1.property.le ⟨u, hu_dec⟩
  let enc' : Minimap.FixedEncoded U' n' X :=
    ⟨Minimap.headerEquiv U' n' _ (dec.1, Function.update dec.2 rU ep.1),
      Function.update enc.slots bU ep.2⟩
  have hsymm : (Minimap.headerEquiv U' n' (Spillover.spillUniv X n')).symm enc'.header =
      (dec.1, Function.update dec.2 rU ep.1) := Equiv.symm_apply_apply _ _
  have hact' : Minimap.activeSet enc' = Minimap.activeSet enc := by
    rw [Minimap.activeSet_eq_headerEquiv_symm, hsymm, ← Minimap.activeSet_eq_headerEquiv_symm]
  have hq : Minimap.query scheme enc' =
      Minimap.query scheme (Minimap.overwrite le_rfl scheme enc u v hv) := funext fun a => by
    rw [Minimap.query_overwrite le_rfl scheme enc u v hv hu]
    by_cases ha : a ∈ dec.1.val
    · have hlkp' : Minimap.lookupHeader scheme enc'.header a =
          some (Function.update dec.2 rU ep.1 ((dec.1.val.orderIsoOfFin dec.1.property).symm
            ⟨a, ha⟩), DynamicMatching.matching scheme dec.1.val dec.1.property.le ⟨a, ha⟩) := by
        rw [Minimap.lookupHeader_eq, hsymm]
        dsimp only
        rw [dite_eq_left ha, DynamicMatching.matching_apply scheme _ _ ⟨a, ha⟩]
        rfl
      by_cases hau : a = u
      · subst hau
        dsimp only [Minimap.query, Minimap.queryFin]
        rw [hlkp']
        dsimp only [enc']
        rw [Function.update_self, Function.update_self, Function.update_self,
          Spillover.decode?_encode]
        rfl
      · have hr_ne : (dec.1.val.orderIsoOfFin dec.1.property).symm ⟨a, ha⟩ ≠ rU := fun h =>
          hau (congrArg Subtype.val ((dec.1.val.orderIsoOfFin dec.1.property).symm.injective h))
        have hb_ne : DynamicMatching.matching scheme dec.1.val dec.1.property.le ⟨a, ha⟩ ≠ bU :=
          fun h => hau (congrArg Subtype.val
            ((DynamicMatching.matching scheme dec.1.val dec.1.property.le).injective h))
        rw [Function.update_of_ne hau]
        dsimp only [Minimap.query, Minimap.queryFin]
        rw [hlkp', Minimap.lookupHeader_of_mem le_rfl scheme enc.header ha]
        dsimp only [enc']
        rw [Function.update_of_ne hr_ne, Function.update_of_ne hb_ne]
    · have ha' : a ∉ Minimap.activeSet enc := by rwa [Minimap.activeSet_eq_headerEquiv_symm]
      rw [Function.update_of_ne (fun (h : a = u) => ha' (h ▸ hu))]
      dsimp only [Minimap.query]
      rw [Minimap.queryFin_of_notMem scheme enc' (hact'.symm ▸ ha'),
        Minimap.queryFin_of_notMem scheme enc ha']
  have hwf_ov := Minimap.wellFormed_overwrite le_rfl scheme hwf u v hv
  exact Minimap.eq_of_query_eq_fixed scheme
    ((Minimap.wellFormed_iff_query_isSome le_rfl scheme enc').mpr fun a ha =>
      hq ▸ (Minimap.wellFormed_iff_query_isSome le_rfl scheme _).mp hwf_ov a
        (by
          rw [Minimap.activeSet_overwrite, ← hact']
          exact ha)) hwf_ov hq

section
variable {w totalBits Q V : ℕ} {ctx : MinimapLeafCtx}
  {scheme : DynamicMatching.Scheme ctx.env.uLeaf ctx.env.nLeaf}
  {enc : Minimap.FixedEncoded ctx.env.uLeaf ctx.env.nLeaf (Q * V)} {s : Memory.State}

private theorem minimapOverwrite_leafRep (hc : LeafCtxValid w totalBits Q V ctx scheme enc s)
    (hdisj_hdr : ctx.loc.hdrBitOff + ctx.env.hdrBits ≤ ctx.loc.slotsBitOff ∨
      ctx.loc.slotsBitOff + ctx.env.nLeaf * ctx.spill.memBits ≤ ctx.loc.hdrBitOff)
    {u : Fin ctx.env.uLeaf} (hu : u ∈ Minimap.activeSet enc) {q : Fin Q} {v : Fin V}
    {sw : LeafSpillWord} (hv : q.val * V + v.val < Q * V)
    (hsp_eq : sw.spill = (Spillover.encode ctx.env.nLeaf ⟨q.val * V + v.val, hv⟩).1.val)
    (hm_eq : sw.mLo + sw.mHi * 2 ^ w =
      (Spillover.encode ctx.env.nLeaf ⟨q.val * V + v.val, hv⟩).2.val)
    (hmlo : sw.mLo < 2 ^ min ctx.spill.memBits w) (hmhi : sw.mHi < 2 ^ (ctx.spill.memBits - w)) :
    let K := Spillover.spillUniv (Q * V) ctx.env.nLeaf
    let dec := (Minimap.headerEquiv ctx.env.uLeaf ctx.env.nLeaf K).symm enc.header
    have hu_dec : u ∈ dec.1.val := by rwa [Minimap.activeSet_eq_headerEquiv_symm] at hu
    let rU := (dec.1.val.orderIsoOfFin dec.1.property).symm ⟨u, hu_dec⟩
    let bU := DynamicMatching.matching scheme dec.1.val dec.1.property.le ⟨u, hu_dec⟩
    LeafMinimapRep ctx.env ctx.spill.memBits (Q * V) scheme ctx.loc
      (Minimap.overwrite le_rfl scheme enc u (q.val * V + v.val) hv)
      (writeBitsAt ctx.env.streamBase ctx.loc.hdrBitOff ctx.env.hdrBits w
        (writeLeafSlot ctx.env.streamBase (ctx.loc.slotsBitOff + bU.val * ctx.spill.memBits)
          ctx.spill.memBits w s.mem sw.mLo sw.mHi)
        ((enc.header.val - (dec.2 rU).val * K ^ rU.val) + sw.spill * K ^ rU.val)) := by
  intro K dec hu_dec rU bU
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le (by decide) hc.w_ge
  set encPair := Spillover.encode ctx.env.nLeaf (⟨q.val * V + v.val, hv⟩ : Fin (Q * V))
  have hmk := minimap_overwrite_eq_mk scheme hc.leaf_rep.wf hu hv
  obtain ⟨_, hhdr'_eq, hhdr'_lt⟩ := minimap_hdr_update_spec hc.tables_rep enc.header rU encPair.1
  refine ⟨Minimap.wellFormed_overwrite le_rfl scheme hc.leaf_rep.wf u _ hv, ?_, fun b => ?_⟩
  · rw [← hmk, hc.env_w, hsp_eq, readBitsAt_writeBitsAt_self _ _ _ _ _ hhdr'_lt]
    exact hhdr'_eq
  · set bOff := ctx.loc.slotsBitOff + b.val * ctx.spill.memBits
    have hdb : ctx.loc.hdrBitOff + ctx.env.hdrBits ≤ bOff ∨
        bOff + ctx.spill.memBits ≤ ctx.loc.hdrBitOff := by
      have := StrideOmega.mul_add_le_of_lt (s := ctx.spill.memBits) b.isLt
      rcases hdisj_hdr with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rw [← hmk]
    dsimp only [readLeafSlotVal]
    rw [hc.env_w, readLeafSlot_writeBitsAt_of_disjoint hw_pos hdb]
    by_cases hb : b = bU
    · subst hb
      rw [Function.update_self, readLeafSlot_writeLeafSlot_self hw_pos hmlo hmhi s.mem]
      exact hm_eq
    · rw [Function.update_of_ne hb]
      have hdisj : ctx.loc.slotsBitOff + bU.val * ctx.spill.memBits + ctx.spill.memBits ≤ bOff ∨
          bOff + ctx.spill.memBits ≤ ctx.loc.slotsBitOff + bU.val * ctx.spill.memBits := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hb) with hlt | hgt
        · right
          have := StrideOmega.mul_add_le_of_lt (s := ctx.spill.memBits) hlt
          omega
        · left
          have := StrideOmega.mul_add_le_of_lt (s := ctx.spill.memBits) hgt
          omega
      rw [readLeafSlot_writeLeafSlot_of_disjoint hw_pos hdisj]
      exact hc.env_w ▸ hc.leaf_rep.slots_eq b

/-- `Memory.FramedTriple` specification for `minimapOverwriteGenProg`, proving cost `≤ 22`,
bitstream-confined frame, exact `Minimap.overwrite` refinement, and disjoint-bit preservation. -/
theorem minimapOverwrite_framedTriple (hc : LeafCtxValid w totalBits Q V ctx scheme enc s)
    (hdisj_hdr : ctx.loc.hdrBitOff + ctx.env.hdrBits ≤ ctx.loc.slotsBitOff ∨
      ctx.loc.slotsBitOff + ctx.env.nLeaf * ctx.spill.memBits ≤ ctx.loc.hdrBitOff)
    (hwf_s : Memory.WellFormed w s)
    (u : Fin ctx.env.uLeaf) (hu : u ∈ Minimap.activeSet enc) (q : Fin Q) (v : Fin V) :
    have hv : q.val * V + v.val < Q * V :=
      Nat.mul_comm q.val V ▸ Nat.mul_add_lt_mul_of_lt_of_lt q.isLt v.isLt
    Memory.FramedTriple w s (minimapOverwriteGenProg (ctx, ⟨u.val, q.val, v.val⟩)) 22
      (Set.Ico ctx.env.streamBase (ctx.env.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      LeafMinimapRep ctx.env ctx.spill.memBits (Q * V) scheme ctx.loc
        (Minimap.overwrite le_rfl scheme enc u (q.val * V + v.val) hv) t.mem ∧
      (∀ off width,
        (off + width ≤ ctx.loc.hdrBitOff ∨ ctx.loc.hdrBitOff + ctx.env.hdrBits ≤ off) →
        (off + width ≤ ctx.loc.slotsBitOff ∨
          ctx.loc.slotsBitOff + ctx.env.nLeaf * ctx.spill.memBits ≤ off) →
        readBitsAt ctx.env.streamBase off width w t.mem =
          readBitsAt ctx.env.streamBase off width w s.mem) := by
  intro hv
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le (by decide) hc.w_ge
  have hhdr_pos := hc.tables_rep.hdrBits_pos
  have hhdr_lt : ctx.loc.hdrBitOff < totalBits :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hhdr_pos) hc.hdr_bd
  set K := Spillover.spillUniv (Q * V) ctx.env.nLeaf
  set dec := (Minimap.headerEquiv ctx.env.uLeaf ctx.env.nLeaf K).symm enc.header
  have hu_dec : u ∈ dec.1.val := by rwa [Minimap.activeSet_eq_headerEquiv_symm] at hu
  set rU := (dec.1.val.orderIsoOfFin dec.1.property).symm ⟨u, hu_dec⟩
  set bU := DynamicMatching.matching scheme dec.1.val dec.1.property.le ⟨u, hu_dec⟩
  set slOff := ctx.loc.slotsBitOff + bU.val * ctx.spill.memBits
  have hrt (off : ℕ) (hlt : off < totalBits) :=
    readBitsAtGenProg_framedTriple (w := w) (totalBits := totalBits)
      (a := ⟨ctx.env.streamBase, off, ctx.env.hdrBits, ctx.env.w⟩) (s := s)
      hc.env_w hw_pos hlt hc.frontier_le
  obtain ⟨_, hpck⟩ := packLeafSpillover_framedTriple (sp := ctx.spill) (s := s) hc.spill_w hc.w_ge
    hc.valBound_eq hc.valBound_lt hc.memBits_eq hc.quot_le q.isLt v.isLt hc.spillUniv_le
  have hbU_sl : slOff + ctx.spill.memBits ≤
      ctx.loc.slotsBitOff + ctx.env.nLeaf * ctx.spill.memBits :=
    Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt
      (s := ctx.spill.memBits) bU.isLt) _
  dsimp only [minimapOverwriteGenProg]
  refine (hrt _ hhdr_lt).call_eq (c₂ := 20) (Set.empty_subset _) ?_
  rw [show readBitsAt ctx.env.streamBase ctx.loc.hdrBitOff ctx.env.hdrBits w s.mem = enc.header.val
    from hc.env_w ▸ hc.leaf_rep.hdr_eq]
  refine (minimapLookupHeader_framedTriple hc.env_w hc.tables_bd hc.frontier_le hc.tables_rep
    enc.header u).call (c₂ := 14) (Set.empty_subset _) fun lkp t₂ ⟨ht₂, hlkp₂⟩ _ => ?_
  rw [Minimap.lookupHeader_of_mem le_rfl scheme enc.header hu_dec] at hlkp₂
  obtain ⟨_, hlkp_eq⟩ := hlkp₂
  rw [ht₂, hlkp_eq]
  dsimp only
  rw [ite_eq_right Nat.one_ne_zero]
  refine hpck.call (c₂ := 14) (Set.empty_subset _)
    fun sw t₃ ⟨ht₃, hsp_eq, hm_eq, hmlo, hmhi⟩ _ => ?_
  rw [ht₃]
  refine (hrt _ (minimap_powK_off_lt hhdr_pos rU.isLt.le hc.tables_bd)).call_eq (c₂ := 12)
    (Set.empty_subset _) ?_
  rw [show readBitsAt ctx.env.streamBase (ctx.env.mmTabBitOff + rU.val * ctx.env.hdrBits)
    ctx.env.hdrBits w s.mem = K ^ rU.val by
      rw [← hc.env_w, hc.tables_rep.powK_eq rU.val rU.isLt.le, hc.tables_rep.spillRadix_eq]]
  simp only [pure_bind]
  refine (writeLeafSlotGenProg_framedTriple (w := w) (totalBits := totalBits)
    (a := ⟨ctx.env.streamBase, slOff, ctx.spill.memBits, ctx.env.w⟩) (mLo := sw.mLo)
    (mHi := sw.mHi) (s := s) hc.env_w hc.memBits_lt.le (hc.slot_bd bU) hwf_s
    hc.frontier_le).call (c₂ := 4) subset_rfl fun _ t₅ ht₅ _ => ?_
  rw [ht₅]
  refine (writeBitsAtGenProg_framedTriple (w := w) (totalBits := totalBits)
    (a := ⟨ctx.env.streamBase, ctx.loc.hdrBitOff, ctx.env.hdrBits, ctx.env.w⟩)
    (val := (enc.header.val - (dec.2 rU).val * K ^ rU.val) + sw.spill * K ^ rU.val)
    (s := ⟨writeLeafSlot ctx.env.streamBase slOff ctx.spill.memBits w s.mem sw.mLo sw.mHi,
      s.frontier⟩) hc.env_w (hc.env_w ▸ hc.tables_rep.hdrBits_le_w) hhdr_lt
    ⟨hwf_s.frontier_fits, writeLeafSlot_lt_two_pow hc.memBits_lt.le hwf_s.mem_fits⟩
    hc.frontier_le).mono le_rfl fun _ t₆ ht₆ => ht₆ ▸ ⟨rfl,
      minimapOverwrite_leafRep hc hdisj_hdr hu hv hsp_eq hm_eq hmlo hmhi,
      fun off width hdh hds => ?_⟩
  rw [readBitsAt_writeBitsAt_of_disjoint hw_pos hdh.symm]
  exact readBitsAt_writeLeafSlot_of_disjoint (base := ctx.env.streamBase) (slotBitOff := slOff)
    (mSp := ctx.spill.memBits) hw_pos (hds.symm.imp (fun _ => by omega) (fun _ => by omega)) s.mem

end

/-- Shared `Memory.FramedTriple` short-circuit for leaf updates that read the header, call
`minimapLookupHeaderGenProg`, and return `()` when `lkp.found = 0`. -/
theorem minimapGuard_framedTriple_of_notMem {w totalBits X : ℕ} {ctx : MinimapLeafCtx}
    {scheme : DynamicMatching.Scheme ctx.env.uLeaf ctx.env.nLeaf} {s : Memory.State}
    (hew : ctx.env.w = w) (hhdr_bd : ctx.loc.hdrBitOff + ctx.env.hdrBits ≤ totalBits)
    (htab_bd : mmLookupEndOff ctx.env ≤ totalBits)
    (hfr : ctx.env.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (htab : MinimapTablesRep ctx.env X scheme s.mem)
    (hdr : Fin (Minimap.headerUniv ctx.env.uLeaf ctx.env.nLeaf X ctx.env.nLeaf))
    (hhdr : readBitsAt ctx.env.streamBase ctx.loc.hdrBitOff ctx.env.hdrBits w s.mem = hdr.val)
    (u : Fin ctx.env.uLeaf)
    (hu : u ∉ ((Minimap.headerEquiv ctx.env.uLeaf ctx.env.nLeaf
      (Spillover.spillUniv X ctx.env.nLeaf)).symm hdr).1.val)
    (body : ℕ → MinimapLookupResult → Memory.Prog Unit) :
    Memory.FramedTriple w s
      (do
        let h ← readBitsAtGenProg
          ⟨ctx.env.streamBase, ctx.loc.hdrBitOff, ctx.env.hdrBits, ctx.env.w⟩
        let lkp ← minimapLookupHeaderGenProg (ctx.env, (h, u.val))
        if lkp.found = 0 then pure () else body h lkp)
      8 ∅ fun _ t => t = s := by
  have hhdr_pos := htab.hdrBits_pos
  have hw : 0 < w := hew ▸ hhdr_pos.trans_le htab.hdrBits_le_w
  refine (readBitsAtGenProg_framedTriple (w := w) (totalBits := totalBits)
    (a := ⟨ctx.env.streamBase, ctx.loc.hdrBitOff, ctx.env.hdrBits, ctx.env.w⟩) (s := s)
    hew hw (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hhdr_pos) hhdr_bd) hfr).call_eq
    (c₂ := 6) subset_rfl ?_
  rw [hhdr]
  refine (minimapLookupHeader_framedTriple hew htab_bd hfr htab hdr u).call (c₂ := 0)
    subset_rfl fun lkp t₂ ⟨ht₂, hlkp₂⟩ _ => ?_
  rw [Minimap.lookupHeader_of_notMem scheme hu] at hlkp₂
  rw [ht₂, hlkp₂, ite_eq_left rfl]
  exact Memory.FramedTriple.pure rfl

/-- `Memory.FramedTriple` specification for `minimapOverwriteGenProg` on an absent key
(`u` outside the decoded active set of `hdr`), proving cost `≤ 8`, empty modifies-set, and exact
state preservation (`t = s`). -/
theorem minimapOverwrite_framedTriple_of_notMem {w totalBits X : ℕ} {ctx : MinimapLeafCtx}
    {scheme : DynamicMatching.Scheme ctx.env.uLeaf ctx.env.nLeaf} {s : Memory.State}
    (hew : ctx.env.w = w) (hhdr_bd : ctx.loc.hdrBitOff + ctx.env.hdrBits ≤ totalBits)
    (htab_bd : mmLookupEndOff ctx.env ≤ totalBits)
    (hfr : ctx.env.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (htab : MinimapTablesRep ctx.env X scheme s.mem)
    (hdr : Fin (Minimap.headerUniv ctx.env.uLeaf ctx.env.nLeaf X ctx.env.nLeaf))
    (hhdr : readBitsAt ctx.env.streamBase ctx.loc.hdrBitOff ctx.env.hdrBits w s.mem = hdr.val)
    (u : Fin ctx.env.uLeaf)
    (hu : u ∉ ((Minimap.headerEquiv ctx.env.uLeaf ctx.env.nLeaf
      (Spillover.spillUniv X ctx.env.nLeaf)).symm hdr).1.val) (q v : ℕ) :
    Memory.FramedTriple w s (minimapOverwriteGenProg (ctx, ⟨u.val, q, v⟩)) 8 ∅ fun _ t =>
      t = s :=
  minimapGuard_framedTriple_of_notMem hew hhdr_bd htab_bd hfr htab hdr hhdr u hu _

/-- Uniform parameter-free `Realizes .exact` certificate for `minimapOverwriteGenProg`. -/
theorem realizes_minimapOverwriteGen :
    Realizes .exact minimapOverwriteGenProg WordEncoding.encode WordEncoding.encode
      MinimapOverwritePre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_minimapLookupHeaderGen, realizes_packLeafSpilloverGen,
    realizes_writeLeafSlotGen, realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨ctx, entry⟩
    dsimp only at *
    obtain ⟨totalBits, Q, scheme, enc, hctx, hq_lt, hv_lt, hu_lt, hfit_tb⟩ := h
    have hw_pos : 0 < w := Nat.lt_of_lt_of_le (by decide) hctx.w_ge
    obtain ⟨hhdr_pre, hlkp_pre⟩ := minimap_leaf_setup hctx hu_lt hfit_tb
    obtain ⟨hlkp_st, hlkp_res⟩ := (framedTriple_iff_realization.mp
      (minimapLookupHeader_framedTriple hctx.env_w hctx.tables_bd hctx.frontier_le
        hctx.tables_rep enc.header ⟨entry.key, hu_lt⟩)).2.2.2
    dsimp only [BitAccessPre, LeafSlotPre, Fits] at *
  all_goals first
    | exact hhdr_pre
    | (rw [clientState_readBitsAtGenProg]
       simp only [clientResult_readBitsAtGenProg, hctx.leaf_rep.hdr_eq]
       exact hlkp_pre)
    | (repeat rw [clientState_readBitsAtGenProg] at *
       simp only [clientResult_readBitsAtGenProg, hctx.leaf_rep.hdr_eq, hlkp_st] at *
       rcases hopt : Minimap.lookupHeader scheme enc.header ⟨entry.key, hu_lt⟩ with _ | ⟨kOld', bU⟩
       · rw [hopt] at hlkp_res
         exact absurd (congrArg MinimapLookupResult.found hlkp_res) hc
       · rw [hopt] at hlkp_res
         obtain ⟨hu_act, hres⟩ := hlkp_res
         rw [hres] at *
         let K := Spillover.spillUniv (Q * ctx.spill.valBound) ctx.env.nLeaf
         let dec := (Minimap.headerEquiv ctx.env.uLeaf ctx.env.nLeaf K).symm enc.header
         let rU := (dec.1.val.orderIsoOfFin dec.1.property).symm ⟨⟨entry.key, hu_lt⟩, hu_act⟩
         have hkOld_eq : kOld' = dec.2 rU := (Prod.mk.inj (Option.some.inj
           (hopt.symm.trans (Minimap.lookupHeader_of_mem le_rfl scheme enc.header hu_act)))).1
         obtain ⟨hpck_pre, hpck_ft⟩ := packLeafSpillover_framedTriple (sp := ctx.spill) (s := s)
           hctx.spill_w hctx.w_ge rfl hctx.valBound_lt hctx.memBits_eq hctx.quot_le hq_lt hv_lt
           hctx.spillUniv_le
         have hpck_out := (framedTriple_iff_realization.mp hpck_ft).2.2.2
         have hhdr_w : ctx.env.hdrBits ≤ w := hctx.env_w ▸ hctx.tables_rep.hdrBits_le_w
         have hpowR_off := minimap_powK_off_lt hctx.tables_rep.hdrBits_pos rU.isLt.le hctx.tables_bd
         have hbU_bd := hctx.slot_bd bU
         obtain ⟨hold_le, _, hhdr'_lt⟩ := minimap_hdr_update_spec hctx.tables_rep enc.header rU
           (Spillover.encode ctx.env.nLeaf ⟨entry.quot * ctx.spill.valBound + entry.val,
             Nat.mul_comm entry.quot ctx.spill.valBound ▸
               Nat.mul_add_lt_mul_of_lt_of_lt hq_lt hv_lt⟩).1
         have h2w : 2 ^ ctx.env.hdrBits ≤ 2 ^ w := Nat.pow_le_pow_right two_pos hhdr_w
         have hpowR_val := (hctx.tables_rep.powK_eq rU.val rU.isLt.le).trans
           (congrArg (· ^ rU.val) hctx.tables_rep.spillRadix_eq)
         have hhdr_lt_w : enc.header.val < 2 ^ w :=
           (hctx.leaf_rep.hdr_eq ▸ readBitsAt_lt _ _ _ _ _).trans_le h2w
         dsimp only [rU, dec, K] at *
         simp only [hpck_out.1, hpowR_val, hkOld_eq] at *
         first
           | exact hpck_pre
           | exact ⟨totalBits, hctx.env_w, hw_pos, hhdr_w, hpowR_off, hctx.frontier_le⟩
           | exact ⟨totalBits, hctx.env_w, hw_pos, hctx.memBits_lt.le, hbU_bd, fun _ => by omega,
               hctx.frontier_le⟩
           | (rw [clientState_writeLeafSlotGenProg]
              exact hhdr_pre)
           | (rw [hpck_out.2.1]
              omega)
           | omega)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap

end
