/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.AddressSpace.Pack
public import CslibFrontier.Computability.WordRAM.Randomized.BoundedDist
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.PackFlat
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Realize
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.StoreTriple
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.RegisterReduce.ExactAdditive

/-!
# Seven-Port Address-Space Signatures and Flat Lowering for the Small-Redundancy Layout

Original Word-RAM formalization infrastructure for the seven-port small-redundancy dynamic
dictionary layout ([LiLiangYuZhou2024], `arXiv:2310.20536v1`, Section 4.4, PDF pp. 21–23 /
printed pp. 20–22). Defines the seven physical ports (`SmallPort`), their three capability
signatures (`initSig`, `opSig`, `querySig`), and port-specialized `cfg` loaders and `k = 6`
flat-lowering wrappers built atop `Layout.PackFlat`.

Placing `.scratch` in the tail slot `.inr ()` of `Fin 6 ⊕ Unit` keeps `.cfg`, `.tab`, and `.rehash`
in the six fixed prefix slots, so a single `compileSmallToFlat` preserves:

* `.cfg` under `initSig` (`.tab` writable during initialization),
* `.cfg` and `.tab` under `opSig` (updates and root/global rehashing), and
* `.cfg`, `.tab`, and `.rehash` under `querySig` (queries).

## Main definitions

* `SmallPort`, `SmallPort.toPack`: the seven physical ports and their injective map into
  `Fin 6 ⊕ Unit`.
* `initSig`, `opSig`, `querySig`: capability signatures for initialization, updates, and queries.
* `emitSmallCfgWords`, `loadSmallCfgSlice`: width-free `SmallPort.cfg` loaders reading
  constant-index words (`2 * m` steps) and contiguous `[off, off + m)` slices (`m` store reads).
* `decodeSmallStoreOf`, `decodeSmallDataOf`, `SmallFlatFrame`: flat-to-seven-port decoding and
  shared exit-framing predicate parameterized by prefix lengths `lp : Fin 6 → ℕ`.
* `compileSmallToFlat`: signature-parametric lowering of any fixed-capability `SmallPort` code to
  flat `WordRAM.Code` via `Layout.compileToFlat`.

## Main results

* `emitSmallCfgWords_not_readsWidth`, `emitSmallCfgWords_exec`: width-freedom and `2 * m`-step
  soundness of `emitSmallCfgWords`.
* `loadSmallCfgSlice_run`, `loadSmallCfgSlice_triple`, `realizes_loadSmallCfgSlice`:
  exact evaluation, `StoreTriple` (`cost ≤ m`), and zero-work exact-basis realization of
  `loadSmallCfgSlice`.
* `loadSmallCfgWidth_exec`: `3`-step flat soundness of `Layout.loadCfgWidthCode` when `.cfg` slot
  `2` holds `w`.
* `exists_pack_decodeSmallStoreOf`: round-trip packing of any bounded seven-port store into flat
  memory with a valid `6`-word header.
* `compileSmallToFlat_not_readsWidth`, `compileSmallToFlat_execBounded`,
  `compileSmallToFlat_execDist`: width-freedom, deterministic (`26 + 3 * T`), and distributional
  (`26 + 3 * T`) flat soundness of `compileSmallToFlat`.

## Implementation notes

* `Layout.PackFlat` provides the shared register layout (`CoreFlatRegs`,
  `CoreFlatRegs.mkContiguous`), generic width prologue (`loadCfgWidthCode`,
  `loadCfgWidth_not_readsWidth`), and `k = 6` packing/lowering bridge reused here without importing
  `Layout.Ports`.
* `decodeSmallStoreOf`, `decodeSmallDataOf`, `SmallFlatFrame`, `exists_pack_decodeSmallStoreOf`,
  `compileSmallToFlat_execBounded`, and `compileSmallToFlat_execDist` leave `lp : Fin 6 → ℕ`
  explicit so this module stays independent of downstream small-regime configuration schemas
  (`#5349`); `compileSmallToFlat` itself does not depend on `lp`.
* Interface and capability-order helpers: `SmallPort.toPack_injective`, `querySig_le_opSig`,
  `opSig_le_initSig`, `initSig_le_fixed`, `opSig_le_fixed`, and `querySig_le_fixed`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Small.Layout

open Cslib.Probability.PMF (RepInv)
open Cslib.WordRAM
open Cslib.WordRAM.AddressSpace (CodeExecDist CodeExecPeak HasPackHeaderAt packOffset)
open Cslib.WordRAM.RegisterReduce (exactAdditive exactAdditiveSimExact)
open Cslib.WordRAM.Realization
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open scoped ENNReal

/-! ## Ports and capability signatures -/

/-- The seven physical address-space ports of the small-redundancy dictionary layout. -/
inductive SmallPort where
  /-- Read-only constant-size configuration table (with `w` at slot `2`). -/
  | cfg
  /-- Shared static lookup tables and sampled static-seed slices (writable in `initSig` only). -/
  | tab
  /-- Real-key counter `numReal` and `N_1` fixed-stride root adapter-tree slots. -/
  | forest
  /-- Shared `2 * N_1`-bucket `RootPool` storing `M_v`-bit raw value words. -/
  | valPool
  /-- Trinomial scratch, `clmul` table, hash/bridge seeds, counters, item buffer, and radix sort. -/
  | seeds
  /-- Open-path frames and `rmw` walker stack (placed as the packed tail slice). -/
  | scratch
  /-- Bulk unpack/pack arenas, rebuild scratch, radix sort, and global-rehash overflow stacks. -/
  | rehash
  deriving DecidableEq, Repr

/-- Map the seven `SmallPort`s injectively into `Fin 6 ⊕ Unit`, placing `.scratch` as the tail so
`.cfg`, `.tab`, and `.rehash` all occupy fixed prefix slots. -/
@[expose] def SmallPort.toPack : SmallPort → Fin 6 ⊕ Unit
  | .cfg => .inl 0
  | .tab => .inl 1
  | .forest => .inl 2
  | .valPool => .inl 3
  | .seeds => .inl 4
  | .rehash => .inl 5
  | .scratch => .inr ()

/-- `SmallPort.toPack` is injective. -/
theorem SmallPort.toPack_injective : Function.Injective SmallPort.toPack := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Initialization capability signature: `.cfg` read-only, all other six ports fixed read-write. -/
@[expose] def initSig : AddressSpaceSig SmallPort
  | .cfg => .readOnly
  | _ => .readWrite .fixed

/-- Update and rehash capability signature: `.cfg` and `.tab` read-only, others fixed read-write. -/
@[expose] def opSig : AddressSpaceSig SmallPort
  | .cfg | .tab => .readOnly
  | _ => .readWrite .fixed

/-- Query capability signature: `.cfg`, `.tab`, and `.rehash` read-only, others fixed read-write. -/
@[expose] def querySig : AddressSpaceSig SmallPort
  | .cfg | .tab | .rehash => .readOnly
  | _ => .readWrite .fixed

/-- `querySig` weakens into `opSig`. -/
theorem querySig_le_opSig (p : SmallPort) : querySig p ≤ opSig p := by
  cases p <;> decide

/-- `opSig` weakens into `initSig`. -/
theorem opSig_le_initSig (p : SmallPort) : opSig p ≤ initSig p := by
  cases p <;> decide

/-- Every port of `initSig` is at most `.readWrite .fixed`. -/
theorem initSig_le_fixed (p : SmallPort) : initSig p ≤ .readWrite .fixed := by
  cases p <;> decide

/-- Every port of `opSig` is at most `.readWrite .fixed`. -/
theorem opSig_le_fixed (p : SmallPort) : opSig p ≤ .readWrite .fixed := by
  cases p <;> decide

/-- Every port of `querySig` is at most `.readWrite .fixed`. -/
theorem querySig_le_fixed (p : SmallPort) : querySig p ≤ .readWrite .fixed := by
  cases p <;> decide

private def smallPOf : Fin 6 → SmallPort
  | ⟨0, _⟩ => .cfg | ⟨1, _⟩ => .tab | ⟨2, _⟩ => .forest
  | ⟨3, _⟩ => .valPool | ⟨4, _⟩ => .seeds | ⟨5, _⟩ => .rehash

private def smallPackSpec : PackSpec SmallPort where
  pOf := smallPOf
  tail := .scratch
  toPack := SmallPort.toPack
  toPack_pOf := fun j => by
    match j with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
  toPack_tail := rfl
  toPack_injective := SmallPort.toPack_injective

/-! ## Configuration-port loaders -/

/-- Emit `2 * m` instructions loading `m` constant-index words from `SmallPort.cfg` into `dst`
with no extra scratch registers. -/
abbrev emitSmallCfgWords {σ : AddressSpaceSig SmallPort} {r : ℕ} :
    (m : ℕ) → (Fin m → ℕ) → (Fin m → Fin r) →
      Cslib.WordRAM.AddressSpace.Code σ .exact r :=
  emitCfgWordsAt SmallPort.cfg

/-- `emitSmallCfgWords` does not read the CPU word width. -/
theorem emitSmallCfgWords_not_readsWidth {σ : AddressSpaceSig SmallPort} {r : ℕ}
    (m : ℕ) (slots : Fin m → ℕ) (dst : Fin m → Fin r) :
    ¬(emitSmallCfgWords (σ := σ) m slots dst).ReadsWidth :=
  emitCfgWordsAt_not_readsWidth SmallPort.cfg m slots dst

/-- Soundness of `emitSmallCfgWords` in at most `2 * m` steps with unchanged address spaces. -/
theorem emitSmallCfgWords_exec {σ : AddressSpaceSig SmallPort} {r w : ℕ}
    (m : ℕ) (slots : Fin m → ℕ) (dst : Fin m → Fin r)
    (x : Cslib.WordRAM.AddressSpace.Data SmallPort r)
    (hdst : Function.Injective dst)
    (hfit : ∀ i : Fin m, Fits w (slots i))
    (hok : ∀ i : Fin m, slots i < (x.addressSpaces .cfg).frontier ∧
      Fits w ((x.addressSpaces .cfg).mem (slots i))) :
    ∃ y : Cslib.WordRAM.AddressSpace.Data SmallPort r,
      CodeExecPeak w (emitSmallCfgWords (σ := σ) m slots dst) x
        (fun z pk => z = y ∧ ∀ t, pk t = (x.addressSpaces t).frontier) (2 * m) ∧
      y.addressSpaces = x.addressSpaces ∧
      (∀ i : Fin m, y.regs (dst i) = (x.addressSpaces .cfg).mem (slots i)) ∧
      ∀ j, (∀ i, dst i ≠ j) → y.regs j = x.regs j :=
  emitCfgWordsAt_exec SmallPort.cfg m slots dst x hdst hfit hok

/-- Read `m` contiguous words `[off, off + m)` from `SmallPort.cfg` (`m` store operations). -/
abbrev loadSmallCfgSlice {σ : AddressSpaceSig SmallPort} :
    (m : ℕ) → ℕ → Store.Prog σ (Fin m → ℕ) :=
  loadCfgSliceAt SmallPort.cfg

/-- Exact result, state, unit-charge cost (`m`), and peak-frontier equations for
`loadSmallCfgSlice`. -/
theorem loadSmallCfgSlice_run {σ : AddressSpaceSig SmallPort}
    (m off : ℕ) (s : AddressSpaceStore SmallPort) :
    (Store.spec σ 0).clientResult s (loadSmallCfgSlice (σ := σ) m off) =
      (fun i : Fin m => (s .cfg).mem (off + i.val)) ∧
    (Store.spec σ 0).clientState s (loadSmallCfgSlice (σ := σ) m off) = s ∧
    Store.cost (loadSmallCfgSlice (σ := σ) m off) s = m ∧
    ∀ t, Store.peak (loadSmallCfgSlice (σ := σ) m off) s t = (s t).frontier :=
  loadCfgSliceAt_run SmallPort.cfg m off s

/-- Read-only `Store.StoreTriple` (`cost ≤ m`, empty footprint) for `loadSmallCfgSlice`. -/
theorem loadSmallCfgSlice_triple {σ : AddressSpaceSig SmallPort} {w : ℕ}
    (m off : ℕ) (s : AddressSpaceStore SmallPort)
    (hfr : off + m ≤ (s .cfg).frontier)
    (hfit : ∀ i < m, Fits w ((s .cfg).mem (off + i))) :
    Store.StoreTriple w s (loadSmallCfgSlice (σ := σ) m off) m (StoreFootprint.only ∅)
      fun c s' => c = (fun i : Fin m => (s .cfg).mem (off + i.val)) ∧ s' = s :=
  loadCfgSliceAt_triple SmallPort.cfg m off s hfr hfit

/-- Zero-work exact-basis realization of `loadSmallCfgSlice (m + 1) off`. -/
theorem realizes_loadSmallCfgSlice {σ : AddressSpaceSig SmallPort} (m off : ℕ) :
    Store.Realizes σ .exact (fun _ : Unit => loadSmallCfgSlice (σ := σ) (m + 1) off)
      (WordEncoding.encode (α := Unit)) (Function.Embedding.refl (Fin (m + 1) → ℕ))
      (fun w _ _ => Fits w (off + m)) (fun _ _ => 0) :=
  realizes_loadCfgSliceAt SmallPort.cfg m off

/-! ## Flat decoding and signature-parametric lowering -/

/-- Decode the seven `SmallPort` banks from flat memory `[0, L)` packed at `base` with prefix
lengths `lp`. When `L ≥ base + packOffset lp 6`, each prefix port `j` has frontier `lp j` and
`.scratch` covers `[base + packOffset lp 6, L)`; when `L < base + packOffset lp 6`, `.scratch` has
frontier `0` and `AddressSpace.slice` likewise truncates any prefix port extending past `L`. -/
@[expose] def decodeSmallStoreOf (lp : Fin 6 → ℕ) (w base L : ℕ) (mem : ℕ → ℕ) :
    AddressSpaceStore SmallPort :=
  decodeStoreOf SmallPort.toPack lp w base L mem

/-- Decode a flat machine state into a seven-port `SmallPort` machine state along `rg`. -/
abbrev decodeSmallDataOf {r_c r_p r' : ℕ} (lp : Fin 6 → ℕ) (w base L : ℕ)
    (rg : CoreFlatRegs r_c r_p r') (z : Cslib.WordRAM.Data r') :
    Cslib.WordRAM.AddressSpace.Data SmallPort r_c :=
  decodeDataOf SmallPort.toPack lp w base L rg z

/-- Shared flat exit-framing predicate for `compileSmallToFlat`: boundedness, writes inside
`Finset.range L`, preservation of `[0, base)`, the `6`-word header, every read-only prefix port of
`σ`, and every flat register outside `Set.range (rg.rm ∘ rg.pack.slot)`. -/
abbrev SmallFlatFrame {r_c r_p r' : ℕ} (σ : AddressSpaceSig SmallPort) (lp : Fin 6 → ℕ)
    (w base L : ℕ) (rg : CoreFlatRegs r_c r_p r') (x₀ z : Cslib.WordRAM.Data r') : Prop :=
  FlatFrame SmallPort.toPack σ lp w base L rg x₀ z

/-- Soundness of `Layout.loadCfgWidthCode` whenever `.cfg` slot `2` (`base + 8`) holds `w`. -/
theorem loadSmallCfgWidth_exec {r' w base L : ℕ} {lp : Fin 6 → ℕ}
    {rBase rW : Fin r'} {x₀ : Cslib.WordRAM.Data r'}
    (hne : rBase ≠ rW) (hfit8 : Fits w (base + 8)) (hb0 : x₀.regs rBase = base)
    (hfr : 3 ≤ (decodeSmallStoreOf lp w base L x₀.mem .cfg).frontier)
    (hslot : (decodeSmallStoreOf lp w base L x₀.mem .cfg).mem 2 = w) :
    ExecBounded w L (loadCfgWidthCode rBase rW) x₀ (x₀.set rW w) 3 :=
  loadCfgWidth_execStore SmallPort.cfg rfl hne hfit8 hb0 hfr hslot

/-- Pack any bounded seven-port store whose prefix frontiers match `lp` and whose `.scratch`
frontier is `tailLen` into flat memory at `[base, base + packOffset lp 6 + tailLen)`. -/
theorem exists_pack_decodeSmallStoreOf {w base tailLen : ℕ} (lp : Fin 6 → ℕ)
    (st : AddressSpaceStore SmallPort) (pre : Fin base → ℕ) (rest : ℕ → ℕ)
    (hfit : ∀ i : Fin 6, Fits w (lp i))
    (hpre : ∀ j : Fin base, Fits w (pre j))
    (hw : ∀ p : SmallPort, (st p).width = w)
    (hbd : ∀ p : SmallPort, (st p).Bounded)
    (hfr : ∀ p : SmallPort, (st p).frontier =
      match p.toPack with | .inl j => lp j | .inr () => tailLen) :
    let L := base + (packOffset lp 6 + tailLen)
    ∃ mem : ℕ → ℕ,
      (∀ a < L, Fits w (mem a)) ∧
      (∀ j : Fin base, mem j.val = pre j) ∧
      (∀ a, L ≤ a → mem a = rest a) ∧
      HasPackHeaderAt base lp (Cslib.WordRAM.AddressSpace.ofMem w L mem) ∧
      decodeSmallStoreOf lp w base L mem = st :=
  exists_pack_decodeStoreOf smallPackSpec lp st pre rest hfit hpre hw hbd hfr

/-- Lower a fixed-capability seven-port `SmallPort` program to flat `WordRAM.Code` via
`Layout.compileToFlat`. -/
def compileSmallToFlat {σ : AddressSpaceSig SmallPort} {B : Basis} {r_c r_p r' : ℕ}
    (hfix : ∀ p, σ p ≤ .readWrite .fixed)
    (φ : exactAdditive.Simulates B) (rg : CoreFlatRegs r_c r_p r')
    (code : Cslib.WordRAM.AddressSpace.Code σ B r_c) : Cslib.WordRAM.Code B r' :=
  compileToFlat smallPackSpec hfix φ rg code

/-- `compileSmallToFlat` preserves `¬ReadsWidth`. -/
theorem compileSmallToFlat_not_readsWidth {σ : AddressSpaceSig SmallPort} {B : Basis}
    {r_c r_p r' : ℕ} (hfix : ∀ p, σ p ≤ .readWrite .fixed)
    (φ : exactAdditive.Simulates B) (rg : CoreFlatRegs r_c r_p r')
    {code : Cslib.WordRAM.AddressSpace.Code σ B r_c} (hc : ¬code.ReadsWidth) :
    ¬(compileSmallToFlat hfix φ rg code).ReadsWidth :=
  compileToFlat_not_readsWidth smallPackSpec hfix φ rg hc

/-- Deterministic flat soundness of `compileSmallToFlat` in at most `26 + 3 * T` steps. -/
theorem compileSmallToFlat_execBounded {σ : AddressSpaceSig SmallPort} {B : Basis}
    {r_c r_p r' w base L T : ℕ} (hfix : ∀ p, σ p ≤ .readWrite .fixed)
    (lp : Fin 6 → ℕ) (φ : exactAdditive.Simulates B) (rg : CoreFlatRegs r_c r_p r')
    {code : Cslib.WordRAM.AddressSpace.Code σ B r_c} {x₀ : Cslib.WordRAM.Data r'}
    {post : Cslib.WordRAM.AddressSpace.Data SmallPort r_c → (SmallPort → ℕ) → Prop}
    (hx₀ : x₀.Bounded w) (hb0 : x₀.regs (rg.rm rg.rBase0) = base)
    (hLen : x₀.regs rg.rLen = L) (hW : x₀.regs rg.rW = w)
    (hhdr : HasPackHeaderAt base lp (Cslib.WordRAM.AddressSpace.ofMem w L x₀.mem))
    (hcode : CodeExecPeak w code (decodeSmallDataOf lp w base L rg x₀) post T) :
    ∃ (y_p : Cslib.WordRAM.AddressSpace.Data SmallPort r_c) (pk : SmallPort → ℕ)
      (z : Cslib.WordRAM.Data r'),
      post y_p pk ∧
      ExecBounded w L (compileSmallToFlat hfix φ rg code) x₀ z (26 + 3 * T) ∧
      decodeSmallDataOf lp w base L rg z = y_p ∧
      SmallFlatFrame σ lp w base L rg x₀ z :=
  compileToFlat_execBounded smallPackSpec hfix lp φ rg hx₀ hb0 hLen hW hhdr hcode

/-- Distributional flat soundness of `compileSmallToFlat` in at most `26 + 3 * T` expected steps. -/
theorem compileSmallToFlat_execDist {σ : AddressSpaceSig SmallPort} {B : Basis}
    {r_c r_p r' w base L : ℕ} (hfix : ∀ p, σ p ≤ .readWrite .fixed)
    (lp : Fin 6 → ℕ) (φ : exactAdditive.Simulates B) (rg : CoreFlatRegs r_c r_p r')
    {code : Cslib.WordRAM.AddressSpace.Code σ B r_c} {x₀ : Cslib.WordRAM.Data r'}
    {peakBound : SmallPort → ℕ} {T : ℝ≥0∞}
    {μ : PMF (Cslib.WordRAM.AddressSpace.Data SmallPort r_c)}
    (hx₀ : x₀.Bounded w) (hb0 : x₀.regs (rg.rm rg.rBase0) = base)
    (hLen : x₀.regs rg.rLen = L) (hW : x₀.regs rg.rW = w)
    (hhdr : HasPackHeaderAt base lp (Cslib.WordRAM.AddressSpace.ofMem w L x₀.mem))
    (hcode : CodeExecDist w code (decodeSmallDataOf lp w base L rg x₀) peakBound T μ) :
    ∃ ν : PMF (Cslib.WordRAM.Data r'),
      ExecCodeDistBounded w L (compileSmallToFlat hfix φ rg code) x₀ ν (26 + 3 * T) ∧
      RepInv ν μ (decodeSmallDataOf lp w base L rg) (SmallFlatFrame σ lp w base L rg x₀) :=
  compileToFlat_execDist smallPackSpec hfix lp φ rg hx₀ hb0 hLen hW hhdr hcode

/-! ## Non-vacuity and boundary witnesses -/

/-- Non-vacuity and boundary witness exercising `exists_pack_decodeSmallStoreOf`,
`loadSmallCfgWidth_exec` at `w = 4, base = 0`, `.scratch` frontier truncation at `L < 14`, and
signature inclusions (`querySig ≤ opSig ≤ initSig`). -/
private example :
    let lp : Fin 6 → ℕ := fun | ⟨0, _⟩ => 3 | _ => 1
    let st : AddressSpaceStore SmallPort := fun
      | .cfg => AddressSpace.ofMem 4 3 (fun i => if i = 2 then 4 else 1)
      | _ => AddressSpace.ofMem 4 1 (fun _ => 2)
    let rg := CoreFlatRegs.mkContiguous 1
    (∀ p, querySig p ≤ initSig p) ∧
    ∃ mem,
      HasPackHeaderAt 0 lp (AddressSpace.ofMem 4 15 mem) ∧
      decodeSmallStoreOf lp 4 0 15 mem = st ∧
      (decodeSmallStoreOf lp 4 0 10 mem .scratch).frontier = 0 ∧
      ExecBounded 4 15 (loadCfgWidthCode (rg.rm rg.rBase0) rg.rW)
        ⟨fun _ => 0, mem⟩ ((⟨fun _ => 0, mem⟩ : Cslib.WordRAM.Data 18).set rg.rW 4) 3 := by
  intro lp st rg
  have hfit : ∀ i : Fin 6, Fits 4 (lp i) := by decide
  have hw : ∀ p : SmallPort, (st p).width = 4 := fun p => by cases p <;> rfl
  have hbd : ∀ p : SmallPort, (st p).Bounded := fun p => by
    cases p with
    | cfg => exact AddressSpace.ofMem_bounded fun a _ => by split_ifs <;> decide
    | tab | forest | valPool | seeds | scratch | rehash =>
      exact AddressSpace.ofMem_bounded fun _ _ => by decide
  have hfr : ∀ p : SmallPort, (st p).frontier =
      match p.toPack with | .inl j => lp j | .inr () => 1 := fun p => by
    cases p <;> rfl
  obtain ⟨mem, -, -, -, hhdr, hdec⟩ :=
    exists_pack_decodeSmallStoreOf lp st Fin.elim0 (fun _ => 0) hfit (fun j => j.elim0) hw hbd hfr
  refine ⟨fun p => (querySig_le_opSig p).trans (opSig_le_initSig p), mem, hhdr, hdec, ?_, ?_⟩
  · dsimp only [decodeSmallStoreOf, decodeStoreOf, SmallPort.toPack, AddressSpace.slice,
      AddressSpace.ofMem]
    exact min_eq_right (Nat.zero_le _)
  · have hfr0 : 3 ≤ (st .cfg).frontier := by decide
    have hm2 : (st .cfg).mem 2 = 4 := rfl
    exact loadSmallCfgWidth_exec (fun he => rg.rW_notMem ⟨_, he⟩) (by decide : Fits 4 (0 + 8)) rfl
      (hdec ▸ hfr0) (hdec ▸ hm2)

/-- Non-vacuity witness checking `emitSmallCfgWords`, `loadSmallCfgSlice_run`, and
`compileSmallToFlat_execBounded` under `querySig` (preserving `.cfg`, `.tab`, `.rehash` and
`¬ReadsWidth`). -/
private example :
    let lp : Fin 6 → ℕ := fun | ⟨0, _⟩ => 3 | _ => 1
    let st : AddressSpaceStore SmallPort := fun
      | .cfg => AddressSpace.ofMem 5 3 (fun i => i + 2)
      | _ => AddressSpace.ofMem 5 1 (fun _ => 1)
    let rg := CoreFlatRegs.mkContiguous 1
    let code : AddressSpace.Code querySig .exact 1 := .op (.const 0 7)
    (Store.spec querySig 0).clientResult st (loadSmallCfgSlice 2 1) 0 = 3 ∧
    ¬(emitSmallCfgWords (σ := opSig) (r := 1) 1 (fun _ => 0) (fun _ => 0)).ReadsWidth ∧
    ¬(compileSmallToFlat querySig_le_fixed exactAdditiveSimExact rg code).ReadsWidth ∧
    ∃ x₀ : Cslib.WordRAM.Data 18, ∃ z : Cslib.WordRAM.Data 18,
      ExecBounded 5 17
        (compileSmallToFlat querySig_le_fixed exactAdditiveSimExact rg code) x₀ z 29 ∧
      (decodeSmallDataOf lp 5 2 17 rg z).regs 0 = 7 ∧
      decodeSmallStoreOf lp 5 2 17 z.mem .cfg = decodeSmallStoreOf lp 5 2 17 x₀.mem .cfg ∧
      decodeSmallStoreOf lp 5 2 17 z.mem .tab = decodeSmallStoreOf lp 5 2 17 x₀.mem .tab ∧
      decodeSmallStoreOf lp 5 2 17 z.mem .rehash =
        decodeSmallStoreOf lp 5 2 17 x₀.mem .rehash := by
  intro lp st rg code
  obtain ⟨hr, -, -, -⟩ := loadSmallCfgSlice_run (σ := querySig) 2 1 st
  have hnw : ¬(compileSmallToFlat querySig_le_fixed exactAdditiveSimExact rg code).ReadsWidth :=
    compileSmallToFlat_not_readsWidth querySig_le_fixed exactAdditiveSimExact rg (by decide)
  have hfit : ∀ i : Fin 6, Fits 5 (lp i) := by decide
  have hw : ∀ p : SmallPort, (st p).width = 5 := fun p => by cases p <;> rfl
  have hbd : ∀ p : SmallPort, (st p).Bounded := fun p => by
    cases p with
    | cfg =>
      refine AddressSpace.ofMem_bounded fun a ha => ?_
      dsimp only [Fits]
      omega
    | tab | forest | valPool | seeds | scratch | rehash =>
      exact AddressSpace.ofMem_bounded fun _ _ => by decide
  have hfr : ∀ p : SmallPort, (st p).frontier =
      match p.toPack with | .inl j => lp j | .inr () => 1 := fun p => by
    cases p <;> rfl
  obtain ⟨mem, hfitm, -, hge, hhdr, -⟩ :=
    exists_pack_decodeSmallStoreOf (base := 2) (tailLen := 1) lp st (fun _ => 0) (fun _ => 0)
      hfit (fun _ => by decide) hw hbd hfr
  have hhdr17 : HasPackHeaderAt 2 lp (AddressSpace.ofMem 5 17 mem) := hhdr
  let regs : Fin 18 → ℕ := fun r =>
    if r = rg.rm rg.rBase0 then 2 else if r = rg.rLen then 17 else if r = rg.rW then 5 else 0
  let x₀ : Cslib.WordRAM.Data 18 := ⟨regs, mem⟩
  have hm_fit : ∀ a, Fits 5 (mem a) := fun a =>
    (Nat.lt_or_ge a (2 + (packOffset lp 6 + 1))).elim (hfitm a)
      fun ha => (hge a ha).symm ▸ (by decide : Fits 5 0)
  have hreg_fit : ∀ r, Fits 5 (regs r) := fun r => by
    dsimp only [regs]
    split_ifs <;> decide
  have hx₀ : x₀.Bounded 5 := ⟨hreg_fit, hm_fit⟩
  let x_p := decodeSmallDataOf lp 5 2 17 rg x₀
  have hcode : CodeExecPeak 5 code x_p (fun y _ => y.regs 0 = 7) 1 :=
    (CodeExecPeak.const (B := .exact) (w := 5) (σ := querySig) (d := 0) (v := 7)
      (by decide)).mono
      (fun _ _ ⟨hy, _⟩ => hy ▸ (Function.update_self 0 7 x_p.regs : (x_p.set 0 7).regs 0 = 7))
      le_rfl
  obtain ⟨y_p, -, z, hy0, hex, hdec', hfrm⟩ :=
    compileSmallToFlat_execBounded querySig_le_fixed lp exactAdditiveSimExact rg hx₀
      (by decide : regs (rg.rm rg.rBase0) = 2) (by decide : regs rg.rLen = 17)
      (by decide : regs rg.rW = 5) hhdr17 hcode
  refine ⟨congrFun hr 0, emitSmallCfgWords_not_readsWidth _ _ _, hnw, x₀, z, hex, ?_,
    hfrm.ro_eq .cfg (by decide) rfl, hfrm.ro_eq .tab (by decide) rfl,
    hfrm.ro_eq .rehash (by decide) rfl⟩
  rw [hdec']
  exact hy0

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Small.Layout

end
