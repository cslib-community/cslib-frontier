/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSwarProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Helpers
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame

/-!
# Buffer-Trie Table Views and Single-Access Cost-Bounded Steps

Internal module imported privately by `SuccinctWhpBufferTrieProg` submodules.

A buffer-trie update program writes a few header words and packed-table entries. Its spec has to
show that the final memory represents the updated `BufTrie`. `BufTables` records what the memory
holds in each of the five regions of the trie (two header words, child table, metadata table and
item table) as plain functions; each write updates exactly one of them by `Function.update`
(`BufTables.writeHdrNA`, …, `BufTables.writeItems`), and `BufTables.bufTrieMemRep` reads the
representation of the final trie off the final functions.

The single memory accesses of such programs are packaged as `CostBoundedStep`s
(`CostBoundedStep.memRead`, `.memWrite`, `.readPackedGen`, `.writePackedGen`), so a program spec
is one `CostBoundedStep.bind` chain.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufTables`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufTables.of_rep`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufTables.bufTrieMemRep`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-! ## Single-access cost-bounded steps -/

namespace CostBoundedStep

variable {w F : ℕ} {s : Memory.State}

/-- Reading a word known to hold `val` is a state-preserving step of cost `1`. -/
theorem memRead {addr val : ℕ} (ha : addr < F) (hval : s.mem addr = val) :
    CostBoundedStep w F s (Memory.read addr) s val 1 :=
  ⟨clientState_memRead addr s, (clientResult_memRead addr s).trans hval,
    (memoryCost_memRead_and_write.1 addr s).le, validProg_read ha⟩

/-- Writing a word is a step of cost `1`. -/
theorem memWrite {addr val : ℕ} (ha : addr < F) (hv : Fits w val) :
    CostBoundedStep w F s (Memory.write addr val)
      { mem := Function.update s.mem addr val, frontier := s.frontier } () 1 :=
  ⟨clientState_memWrite addr val s, rfl, (memoryCost_memRead_and_write.2 addr val s).le,
    validProg_write ha hv⟩

/-- Reading a packed entry known to be `val` is a state-preserving step of cost `2`. -/
theorem readPackedGen {N base off k idx val : ℕ} (hw : 0 < w) (hidx : idx < N)
    (hbnd : base + off + packedWords N k w ≤ F)
    (hval : readPacked (base + off) k w s.mem idx = val) :
    CostBoundedStep w F s (readPackedGenProg (((base, off), (k, w)), idx)) s val 2 :=
  ⟨clientState_readPackedGen _ s, (clientResult_readPackedGen _ _ _ _ _ s).trans hval,
    (memoryCost_readPackedGen _ s).le, validProg_readPacked hw hidx hbnd⟩

/-- Writing a packed entry is a step of cost `4`. -/
theorem writePackedGen {N base off k idx v : ℕ} (hw : 0 < w) (hk : k ≤ w) (hidx : idx < N)
    (hbnd : base + off + packedWords N k w ≤ F) :
    CostBoundedStep w F s (writePackedGenProg ((((base, off), (k, w)), idx), v))
      { mem := writePacked (base + off) k w s.mem idx v, frontier := s.frontier } () 4 :=
  ⟨clientState_writePackedGen _ _ _ _ _ _ s, rfl, (memoryCost_writePackedGen _ s).le,
    validProg_writePacked hw hk hidx hbnd⟩

/-- The frontier, cost, validity and final-memory conclusions of a program spec, read off a
cost-bounded run that ends in memory `m` with the frontier unchanged. -/
theorem runSpec {α : Type} {C : ℕ} {p : Memory.Prog α} {r : α} {m : ℕ → ℕ}
    {P Q : (ℕ → ℕ) → Prop} (h : CostBoundedStep w F s p { mem := m, frontier := s.frontier } r C)
    (hP : P m) (hQ : Q m) :
    ((Memory.spec 0).clientState s p).frontier = s.frontier ∧ memoryCost p s ≤ C ∧
      ValidProg w F s p ∧ P ((Memory.spec 0).clientState s p).mem ∧
      Q ((Memory.spec 0).clientState s p).mem := by
  rw [h.clientState_eq]
  exact ⟨rfl, h.memoryCost_le, h.validProg, hP, hQ⟩

end CostBoundedStep

/-! ## Table views of a buffer trie -/

/-- Reading a packed array after writing `val < 2 ^ k` at `idx` reads the old contents updated at
`idx`. -/
private theorem readPacked_writePacked_update {base k w idx val i : ℕ} {f : ℕ → ℕ}
    {mem : ℕ → ℕ} (hw : 0 < w) (hval : val < 2 ^ k) (hf : readPacked base k w mem i = f i) :
    readPacked base k w (writePacked base k w mem idx val) i = Function.update f idx val i := by
  rcases eq_or_ne i idx with rfl | hne
  · rw [readPacked_writePacked_self _ _ _ _ _ hval, Function.update_self]
  · rw [readPacked_writePacked_of_ne hw _ hne, Function.update_of_ne hne, hf]

/-- The flat child-table index of node `u` and character `ch` is in range. -/
theorem child_idx_lt {c n_max u ch : ℕ} (hu : u < maxTrieNodesWhp c n_max)
    (hch : ch < 2 ^ bCharWhp n_max) :
    u * 2 ^ bCharWhp n_max + ch < trieChildEntriesWhp c n_max :=
  mul_add_lt_mul_bound hu hch

/-- `mem` holds the header words `na`, `ia`, the child table `cht` (indexed by node and
character) and the flat metadata and item tables `mdt`, `itt` of the buffer trie laid out by `rt`
at `base`. -/
structure BufTables (base c w n_max : ℕ) (rt : BufRt) (na ia : ℕ) (cht : ℕ → ℕ → ℕ)
    (mdt itt : ℕ → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The node-allocation header word. -/
  hdrNA_eq : mem (base + brHdrNA rt) = na
  /-- The item-allocation header word. -/
  hdrIA_eq : mem (base + brHdrIA rt) = ia
  /-- The child table. -/
  child_eq : ∀ u < maxTrieNodesWhp c n_max, ∀ ch < 2 ^ bCharWhp n_max,
    readPacked (base + brOffChild rt) (globalPtrBits n_max) w mem (u * 2 ^ bCharWhp n_max + ch) =
      cht u ch
  /-- The metadata table. -/
  meta_eq : ∀ i < 6 * maxTrieNodesWhp c n_max,
    readPacked (base + brOffMeta rt) (globalPtrBits n_max) w mem i = mdt i
  /-- The item table. -/
  items_eq : ∀ i < 6 * qEpochWhp n_max + 6,
    readPacked (base + brOffItems rt) (globalPtrBits n_max) w mem i = itt i

namespace BufTables

variable {base c w n_max na ia : ℕ} {rt : BufRt} {cht : ℕ → ℕ → ℕ} {mdt itt mem : ℕ → ℕ}

/-- The tables of a represented trie: its header counters and child table, and the raw metadata
and item tables. -/
theorem of_rep {U V ep : ℕ} {tr : BufTrie} (hrep : BufTrieMemRep base c U V w n_max ep tr mem) :
    let rt := mkBufRt c U V w n_max base ep
    BufTables base c w n_max rt tr.nodeAlloc tr.itemAlloc tr.trieChild
      (readPacked (base + brOffMeta rt) (globalPtrBits n_max) w mem)
      (readPacked (base + brOffItems rt) (globalPtrBits n_max) w mem) mem :=
  have h := bufTrieMemRep_iff_rt.mp hrep
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Writing the node-allocation header word. -/
theorem writeHdrNA (hd : BufRtDisj c w n_max rt) (hw : 0 < w)
    (hT : BufTables base c w n_max rt na ia cht mdt itt mem) (v : ℕ) :
    BufTables base c w n_max rt v ia cht mdt itt (Function.update mem (base + brHdrNA rt) v) := by
  obtain ⟨hna, -, hne, h32, hcm, hmi⟩ := hd
  exact ⟨Function.update_self .., (Function.update_of_ne (by omega) _ _).trans hT.hdrIA_eq,
    fun u hu ch hch => (readPacked_update_outside hw (child_idx_lt hu hch)
      (Or.inl (by omega))).trans (hT.child_eq u hu ch hch),
    fun i hi => (readPacked_update_outside hw hi (Or.inl (by omega))).trans (hT.meta_eq i hi),
    fun i hi => (readPacked_update_outside hw hi (Or.inl (by omega))).trans (hT.items_eq i hi)⟩

/-- Writing the item-allocation header word. -/
theorem writeHdrIA (hd : BufRtDisj c w n_max rt) (hw : 0 < w)
    (hT : BufTables base c w n_max rt na ia cht mdt itt mem) (v : ℕ) :
    BufTables base c w n_max rt na v cht mdt itt (Function.update mem (base + brHdrIA rt) v) := by
  obtain ⟨-, hia, hne, h32, hcm, hmi⟩ := hd
  exact ⟨(Function.update_of_ne (by omega) _ _).trans hT.hdrNA_eq, Function.update_self ..,
    fun u hu ch hch => (readPacked_update_outside hw (child_idx_lt hu hch)
      (Or.inl (by omega))).trans (hT.child_eq u hu ch hch),
    fun i hi => (readPacked_update_outside hw hi (Or.inl (by omega))).trans (hT.meta_eq i hi),
    fun i hi => (readPacked_update_outside hw hi (Or.inl (by omega))).trans (hT.items_eq i hi)⟩

/-- Writing child entry `(u, ch)`. -/
theorem writeChild (hd : BufRtDisj c w n_max rt) (hw : 0 < w)
    (hT : BufTables base c w n_max rt na ia cht mdt itt mem) {u ch v : ℕ}
    (hu : u < maxTrieNodesWhp c n_max) (hch : ch < 2 ^ bCharWhp n_max)
    (hv : v < 2 ^ globalPtrBits n_max) :
    BufTables base c w n_max rt na ia (Function.update cht u (Function.update (cht u) ch v)) mdt itt
      (writePacked (base + brOffChild rt) (globalPtrBits n_max) w mem
        (u * 2 ^ bCharWhp n_max + ch) v) := by
  obtain ⟨hna, hia, -, h32, hcm, hmi⟩ := hd
  have hidx := child_idx_lt hu hch
  refine ⟨(writePacked_outside hw _ hidx _ (by omega)).trans hT.hdrNA_eq,
    (writePacked_outside hw _ hidx _ (by omega)).trans hT.hdrIA_eq, fun u' hu' ch' hch' => ?_,
    fun i hi => (readPacked_writePacked_disjoint hw hi hidx (Or.inr (by omega))).trans
      (hT.meta_eq i hi),
    fun i hi => (readPacked_writePacked_disjoint hw hi hidx (Or.inr (by omega))).trans
      (hT.items_eq i hi)⟩
  by_cases h : u' = u ∧ ch' = ch
  · obtain ⟨rfl, rfl⟩ := h
    rw [readPacked_writePacked_self _ _ _ _ _ hv, Function.update_self, Function.update_self]
  · rw [readPacked_writePacked_of_ne hw _ (mt (child_idx_eq_iff hch' hch).mp h),
      hT.child_eq u' hu' ch' hch']
    by_cases hu' : u' = u
    · subst hu'
      rw [Function.update_self, Function.update_of_ne fun h' => h ⟨rfl, h'⟩]
    · rw [Function.update_of_ne hu']

/-- Writing metadata entry `i`. -/
theorem writeMeta (hd : BufRtDisj c w n_max rt) (hw : 0 < w)
    (hT : BufTables base c w n_max rt na ia cht mdt itt mem) {i v : ℕ}
    (hi : i < 6 * maxTrieNodesWhp c n_max) (hv : v < 2 ^ globalPtrBits n_max) :
    BufTables base c w n_max rt na ia cht (Function.update mdt i v) itt
      (writePacked (base + brOffMeta rt) (globalPtrBits n_max) w mem i v) := by
  obtain ⟨hna, hia, -, h32, hcm, hmi⟩ := hd
  exact ⟨(writePacked_outside hw _ hi _ (by omega)).trans hT.hdrNA_eq,
    (writePacked_outside hw _ hi _ (by omega)).trans hT.hdrIA_eq,
    fun u hu ch hch => (readPacked_writePacked_disjoint hw (child_idx_lt hu hch) hi
      (Or.inl (by omega))).trans (hT.child_eq u hu ch hch),
    fun j hj => readPacked_writePacked_update hw hv (hT.meta_eq j hj),
    fun j hj => (readPacked_writePacked_disjoint hw hj hi (Or.inr (by omega))).trans
      (hT.items_eq j hj)⟩

/-- Writing item-table entry `i`. -/
theorem writeItems (hd : BufRtDisj c w n_max rt) (hw : 0 < w)
    (hT : BufTables base c w n_max rt na ia cht mdt itt mem) {i v : ℕ}
    (hi : i < 6 * qEpochWhp n_max + 6) (hv : v < 2 ^ globalPtrBits n_max) :
    BufTables base c w n_max rt na ia cht mdt (Function.update itt i v)
      (writePacked (base + brOffItems rt) (globalPtrBits n_max) w mem i v) := by
  obtain ⟨hna, hia, -, h32, hcm, hmi⟩ := hd
  exact ⟨(writePacked_outside hw _ hi _ (by omega)).trans hT.hdrNA_eq,
    (writePacked_outside hw _ hi _ (by omega)).trans hT.hdrIA_eq,
    fun u hu ch hch => (readPacked_writePacked_disjoint hw (child_idx_lt hu hch) hi
      (Or.inl (by omega))).trans (hT.child_eq u hu ch hch),
    fun j hj => (readPacked_writePacked_disjoint hw hj hi (Or.inl (by omega))).trans
      (hT.meta_eq j hj),
    fun j hj => readPacked_writePacked_update hw hv (hT.items_eq j hj)⟩

/-- A memory whose tables agree with `tr` on its allocated nodes and items represents `tr`. -/
theorem bufTrieMemRep {U V ep : ℕ} {tr : BufTrie}
    (hT : BufTables base c w n_max (mkBufRt c U V w n_max base ep) tr.nodeAlloc tr.itemAlloc cht
      mdt itt mem)
    (hna : tr.nodeAlloc ≤ maxTrieNodesWhp c n_max) (hia : tr.itemAlloc ≤ qEpochWhp n_max)
    (hch : ∀ u < maxTrieNodesWhp c n_max, ∀ ch < 2 ^ bCharWhp n_max, cht u ch = tr.trieChild u ch)
    (hpar : ∀ u, 1 ≤ u → u < tr.nodeAlloc →
      mdt (4 * u + 0) = tr.nodeParent u ∧ mdt (4 * u + 1) = tr.nodeChar u)
    (hlf : ∀ u < tr.nodeAlloc, mdt (4 * u + 2) = tr.nodeLeafItem u ∧
      (tr.nodeLeafItem u ≠ 0 → mdt (4 * u + 3) = tr.nodeActive u))
    (hit : ∀ id < tr.itemAlloc, itt id = tr.itemLeaf id ∧
      itt (qEpochWhp n_max + id) = tr.itemBucket id ∧
      itt (2 * qEpochWhp n_max + id) = tr.itemLoc id) :
    BufTrieMemRep base c U V w n_max ep tr mem := by
  rw [bufTrieMemRep_iff_rt]
  refine ⟨hna, hia, hT.hdrNA_eq, hT.hdrIA_eq,
    fun u hu ch hc => (hT.child_eq u hu ch hc).trans (hch u hu ch hc), fun u hu1 hu => ?_,
    fun u hu => ?_, fun j hj => ?_⟩
  · rw [hT.meta_eq _ (by omega), hT.meta_eq _ (by omega)]
    exact hpar u hu1 hu
  · rw [hT.meta_eq _ (by omega), hT.meta_eq _ (by omega)]
    exact hlf u hu
  · rw [hT.items_eq _ (by omega), hT.items_eq _ (by omega), hT.items_eq _ (by omega)]
    exact hit j hj

end BufTables

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
