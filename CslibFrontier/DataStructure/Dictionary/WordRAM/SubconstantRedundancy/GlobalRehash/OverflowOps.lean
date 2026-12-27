/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Ports
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.ScanCommon
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Pop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Global Rehash: Overflow-Stack Invariant, Port Steps, and Active Pop

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, global-rehash bridge migration). Defines the register records, `poolOnlyFp`,
`OverflowRep`, `OvfStoreReady`, and `OvfFrame` for the `P.numNodes 1` bounded per-root LIFO
overflow stacks, proves `OverflowRep.congr_pool` and `OverflowRep.push`, builds the shared
single-port `Memory.Prog` steps (counter increment, counter decrement, slot read/unpack, and
overflow-bucket `RootPool` push/pop) with their `RealizesBounded .exact` certificates and
canonical geometry/framing helpers, and certifies the active-pop body `ovfPopActiveProg` consumed by
`GlobalRehash.Overflow`.

## Main definitions

* `OvfEnv`, `encOvfEnv`, `OvfPushArgs`, `encOvfPushArgs`, `OvfPopArgs`, `encOvfPopArgs`,
  `OvfPopOut`, `encOvfPopOut`: register records and faithful `15`-, `18`-, `16`-, and `4`-word
  encodings (with `WordEncoding` instances).
* `poolOnlyFp`: non-resizing `CoreRegion` footprint covering `CoreRegion.rootPoolDir` and
  `(rootPoolValSpan h).bits` inside `CoreRegion.valStore`, empty on the other `25` regions.
* `OverflowRep`, `OvfStoreReady`, `OvfFrame`: per-root overflow-stack invariant, three-port
  readiness precondition, and shared store/core framing postcondition.
* `ovfCntAcc`, `ovfSlotAcc`, `OvfSlotOk`, `ovfPorts`, `OvfOnPortOk`, `OvfPoolDisj`, `ovfCoreReg`,
  `OvfPoolAt`, `ovfPopActiveProg`, `OvfPopPost`: shared bit-access, footprint, `onPort`-safety,
  pool-framing, and active-pop abbreviations.
* `ovfIncCntProg`, `OvfIncCntPre`, `ovfPoolPushProg`, `OvfPoolPushPre`, `ovfDecCntProg`,
  `OvfDecCntPre`, `ovfReadSlotProg`, `OvfReadSlotPre`, `ovfPoolPopProg`, `OvfPoolPopPre`:
  non-exposed single-port `Memory.Prog` steps and their realization safety domains.

## Main results

* `OverflowRep.congr_pool`: transports `OverflowRep` across pool-count and pool-value updates
  preserving overflow buckets' counts and live entries.
* `OverflowRep.push`: updates `OverflowRep` after appending one `(PrimId 1, value)` entry to root
  `u₁`'s counter, packed slot, and overflow `RootPool` bucket.
* `realizesBounded_ovfIncCnt`, `realizesBounded_ovfPoolPush`, `realizesBounded_ovfDecCnt`,
  `realizesBounded_ovfReadSlot`, `realizesBounded_ovfPoolPop`: uniform `RealizesBounded .exact`
  (`work = 0`) certificates for the five shared single-port steps.
* `ovf_cnt_valid`, `ovf_cnt_acc_ok`, `ovf_slot_ok`, `ovf_le_tc_lt_pow`, `ovf_two_mul_numRoots_lt`,
  `OvfStoreReady.of_ports`, `OvfFrame.of_pool`: canonical counter/slot bounds, `RootForestEnvValid`
  width bounds, and three-port readiness/frame constructors.
* `ovfIncCnt_spec`, `ovfPoolPush_spec`, `ovfPopActive_spec`: canonical specifications for counter
  increment (`6` ops), overflow-bucket pool push (`46 * P.rootSlabSize + 46` ops), and the
  three-port active-pop body (`36 * P.rootSlabSize + 14` ops).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

open Cslib.Tactic
open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace.Store.StoreTriple (bind_eq_only onPort_step)
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open BitPackedArray Bitstream Layout Ops RootPool RootStorage SeedSampleBase
open SubtreeSample SubtreeSpace
open scoped BigOperators

/-! ## Section 1: Register Records, Footprint, and Representation Invariant -/

/-- Fifteen-word runtime environment for the global-rehash overflow stacks: the canonical
`14`-word `RootForestEnv` followed by `P.delta 1`. -/
structure OvfEnv where
  /-- Canonical level-`1` root-forest environment (`14` words, `base = 0`). -/
  fe : RootForestEnv
  /-- Level-`1` load slack `P.delta 1` (each overflow stack holds at most `2 * delta1` entries). -/
  delta1 : ℕ
  deriving DecidableEq

/-- Faithful `15`-word register encoding of `OvfEnv`. -/
word_enc_structure encOvfEnv : OvfEnv where
  fe : encRootForestEnv, delta1 : wordWords

instance : WordEncoding OvfEnv := ⟨15, encOvfEnv⟩

/-- Eighteen-word argument record `(env, u1, z, val)` for `pushBridgeOvf`. -/
structure OvfPushArgs where
  /-- Overflow-stack environment (`15` words). -/
  env : OvfEnv
  /-- Target level-`1` root bucket index (`< P.numNodes 1`). -/
  u1 : ℕ
  /-- Packed level-`1` primitive identifier `(prim1ToRouterRight P p).val`. -/
  z : ℕ
  /-- Associated value (`< P.valBound`). -/
  val : ℕ
  deriving DecidableEq

/-- Faithful `18`-word register encoding of `OvfPushArgs`. -/
word_enc_structure encOvfPushArgs : OvfPushArgs where
  env : encOvfEnv, u1 : wordWords, z : wordWords, val : wordWords

instance : WordEncoding OvfPushArgs := ⟨18, encOvfPushArgs⟩

/-- Sixteen-word argument record `(env, u1)` for `popBridgeOvfIfRoom`. -/
structure OvfPopArgs where
  /-- Overflow-stack environment (`15` words). -/
  env : OvfEnv
  /-- Target level-`1` root bucket index (`< P.numNodes 1`). -/
  u1 : ℕ
  deriving DecidableEq

/-- Faithful `16`-word register encoding of `OvfPopArgs`. -/
word_enc_structure encOvfPopArgs : OvfPopArgs where
  env : encOvfEnv, u1 : wordWords

instance : WordEncoding OvfPopArgs := ⟨16, encOvfPopArgs⟩

/-- Four-word result record `(popped, xL, xR, val)` returned by `popBridgeOvfIfRoom`. -/
structure OvfPopOut where
  /-- Tag: `1` when an entry was popped, `0` when the stack was empty or the root table was full. -/
  popped : ℕ
  /-- Unpacked left coordinate `primXL p` (or `0` when `popped = 0`). -/
  xL : ℕ
  /-- Unpacked right coordinate `primXR p` (or `0` when `popped = 0`). -/
  xR : ℕ
  /-- Popped value (or `0` when `popped = 0`). -/
  val : ℕ
  deriving DecidableEq

/-- Faithful `4`-word register encoding of `OvfPopOut`. -/
word_enc_structure encOvfPopOut : OvfPopOut where
  popped : wordWords, xL : wordWords, xR : wordWords, val : wordWords

instance : WordEncoding OvfPopOut := ⟨4, encOvfPopOut⟩

/-- Non-resizing `CoreRegion` write footprint of a shared `RootPool` push or pop: all of
`CoreRegion.rootPoolDir` and `(rootPoolValSpan h).bits` inside `CoreRegion.valStore`, leaving the
other `25` of the `27` `CoreRegion` ports empty. -/
@[expose] def poolOnlyFp {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) : StoreFootprint CoreRegion where
  bits
    | .rootPoolDir => Set.univ
    | .valStore => (rootPoolValSpan h).bits
    | _ => ∅
  resize := ∅

/-- Representation invariant of the `P.numNodes 1` per-root global-rehash overflow stacks across
`PhysPort.overflowCnt`, `PhysPort.overflowSlots`, and `RootPool` buckets
`[P.numNodes 1, 2 * P.numNodes 1)`. Each slot stores a single packed
`(prim1ToRouterRight P p).val` of width `P.idBits 1 + Nat.clog 2 (P.quotUniv 1)` bits; values live
in the shared `RootPool` rather than in `PhysPort.overflowSlots`. -/
structure OverflowRep (P : TreeSchedule) (w : ℕ) (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ)
    (ovf : Fin (P.numNodes 1) → List (P.PrimId 1 × Fin P.valBound))
    (cntMem slotMem : ℕ → ℕ) : Prop where
  /-- Each overflow stack holds at most `2 * P.delta 1` entries. -/
  len_le : ∀ u : Fin (P.numNodes 1), (ovf u).length ≤ 2 * P.delta 1
  /-- Overflow `RootPool` bucket `P.numNodes 1 + u.val` has active count `(ovf u).length`. -/
  cnt_eq : ∀ u : Fin (P.numNodes 1), cnts (P.numNodes 1 + u.val) = (ovf u).length
  /-- Packed counter `u` in `cntMem` equals `(ovf u).length`. -/
  cnt_read : ∀ u : Fin (P.numNodes 1),
    readBitsAt 0 (u.val * ptrBitsOf P) (ptrBitsOf P) w cntMem = (ovf u).length
  /-- Packed slot `(u, i)` in `slotMem` stores `(prim1ToRouterRight P p).val`. -/
  slot_read : ∀ (u : Fin (P.numNodes 1)) (i : ℕ) (hi : i < (ovf u).length),
    readBitsAt 0
      ((u.val * (2 * P.delta 1) + i) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)))
      (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) w slotMem =
      (prim1ToRouterRight P ((ovf u)[i]'hi).1).val
  /-- Overflow `RootPool` bucket `P.numNodes 1 + u.val` stores entry `i`'s value at index `i`. -/
  val_eq : ∀ (u : Fin (P.numNodes 1)) (i : ℕ) (hi : i < (ovf u).length),
    vals (P.numNodes 1 + u.val) i = ((ovf u)[i]'hi).2.val

/-- Transport `OverflowRep` across updates to `cnts` and `vals` that preserve every overflow
bucket's count and its live values below `cnts (P.numNodes 1 + u.val)`. -/
theorem OverflowRep.congr_pool {P : TreeSchedule} {w : ℕ}
    {cnts cnts' : ℕ → ℕ} {vals vals' : ℕ → ℕ → ℕ}
    {ovf : Fin (P.numNodes 1) → List (P.PrimId 1 × Fin P.valBound)}
    {cntMem slotMem : ℕ → ℕ}
    (hovf : OverflowRep P w cnts vals ovf cntMem slotMem)
    (hcnt : ∀ u : Fin (P.numNodes 1),
      cnts' (P.numNodes 1 + u.val) = cnts (P.numNodes 1 + u.val))
    (hval : ∀ (u : Fin (P.numNodes 1)) (i : ℕ), i < cnts (P.numNodes 1 + u.val) →
      vals' (P.numNodes 1 + u.val) i = vals (P.numNodes 1 + u.val) i) :
    OverflowRep P w cnts' vals' ovf cntMem slotMem where
  len_le := hovf.len_le
  cnt_eq u := (hcnt u).trans (hovf.cnt_eq u)
  cnt_read := hovf.cnt_read
  slot_read := hovf.slot_read
  val_eq u i hi := (hval u i (hi.trans_eq (hovf.cnt_eq u).symm)).trans (hovf.val_eq u i hi)

/-- Width, frontier, and well-formedness preconditions on the three physical ports accessed by
`pushBridgeOvf` and `popBridgeOvfIfRoom` (`.core`, `.overflowCnt`, and `.overflowSlots`), together
with the weak word-fit bounds `U ≤ 2 ^ w` and `V ≤ 2 ^ w`. No assumptions are placed on `.cfg`,
`.rootPref`, `.bridgeSeed`, or `.rKeys`. -/
structure OvfStoreReady {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (s : AddressSpaceStore PhysPort) : Prop where
  /-- Weak key-universe word-fit bound `U ≤ 2 ^ w`. -/
  u_le : U ≤ 2 ^ w
  /-- Weak value-universe word-fit bound `V ≤ 2 ^ w`. -/
  v_le : V ≤ 2 ^ w
  /-- `PhysPort.core` has cell width `w`. -/
  core_width : (s .core).width = w
  /-- `PhysPort.core` covers the canonical dictionary block `[0, totalSpaceWords h w)`. -/
  core_fr : totalSpaceWords h w ≤ (s .core).frontier
  /-- `PhysPort.core` is `w`-bit well-formed (including `Fits w (s .core).frontier`). -/
  core_wf : Memory.WellFormed w ⟨(s .core).mem, (s .core).frontier⟩
  /-- `PhysPort.overflowCnt` has cell width `w`. -/
  cnt_width : (s .overflowCnt).width = w
  /-- `PhysPort.overflowCnt` covers `physPortWords h w .overflowCnt` words. -/
  cnt_fr : physPortWords h w .overflowCnt ≤ (s .overflowCnt).frontier
  /-- `PhysPort.overflowCnt` is `w`-bit well-formed (including `Fits w` on its frontier). -/
  cnt_wf : Memory.WellFormed w ⟨(s .overflowCnt).mem, (s .overflowCnt).frontier⟩
  /-- `PhysPort.overflowSlots` has cell width `w`. -/
  slots_width : (s .overflowSlots).width = w
  /-- `PhysPort.overflowSlots` covers `physPortWords h w .overflowSlots` words. -/
  slots_fr : physPortWords h w .overflowSlots ≤ (s .overflowSlots).frontier
  /-- `PhysPort.overflowSlots` is `w`-bit well-formed (including `Fits w` on its frontier). -/
  slots_wf : Memory.WellFormed w ⟨(s .overflowSlots).mem, (s .overflowSlots).frontier⟩

/-- Store- and core-framing postcondition shared by `pushBridgeOvf` and the active branch of
`popBridgeOvfIfRoom`: preserves `OvfStoreReady`, leaves the four untouched physical ports verbatim,
confines `coreView` writes to `poolOnlyFp h`, preserves `readBitsAt` for slices ending at
`≤ rootPoolOff fe`, and leaves the core suffix `[totalSpaceWords h w, (s .core).frontier)`
unchanged. -/
structure OvfFrame {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (s s' : AddressSpaceStore PhysPort) : Prop where
  /-- Port readiness is preserved for subsequent overflow operations. -/
  ready : OvfStoreReady h w s'
  /-- Every port other than `.core`, `.overflowCnt`, and `.overflowSlots` is unchanged verbatim. -/
  other_ports : ∀ q : PhysPort,
    q ≠ .core → q ≠ .overflowCnt → q ≠ .overflowSlots → s' q = s q
  /-- Projected `CoreRegion` writes lie inside `poolOnlyFp h`. -/
  core_mod : ModifiesStore (poolOnlyFp h) (coreView h w 0 (s .core).mem)
    (coreView h w 0 (s' .core).mem)
  /-- Every bitstream slice ending at or before `rootPoolOff fe` is preserved unchanged. -/
  core_pre_eq : ∀ off width, off + width ≤ rootPoolOff (canonicalTreeLayout h w 0).fe →
    readBitsAt (canonicalTreeLayout h w 0).fe.streamBase off width w (s' .core).mem =
      readBitsAt (canonicalTreeLayout h w 0).fe.streamBase off width w (s .core).mem
  /-- Every word in the core suffix `[totalSpaceWords h w, (s .core).frontier)` is unchanged. -/
  core_tail : ∀ idx, totalSpaceWords h w ≤ idx → idx < (s .core).frontier →
    (s' .core).mem idx = (s .core).mem idx


/-! ## Section 2: Single-Port `Memory.Prog` Steps and `RealizesBounded` Certificates -/

private abbrev ovfMRes {α : Type} (s : Memory.State) (p : Memory.Prog α) : α :=
  (Memory.spec 0).clientResult s p

private abbrev ovfMSt {α : Type} (s : Memory.State) (p : Memory.Prog α) : Memory.State :=
  (Memory.spec 0).clientState s p

/-- Bit-access descriptor for overflow counter `u1` on `PhysPort.overflowCnt`. -/
abbrev ovfCntAcc (e : OvfEnv) (u1 : ℕ) : BitAccess :=
  ⟨0, u1 * e.fe.ptrBits, e.fe.ptrBits, e.fe.w⟩

/-- Bit-access descriptor for overflow slot `(u1, idx)` on `PhysPort.overflowSlots`. -/
abbrev ovfSlotAcc (e : OvfEnv) (u1 idx : ℕ) : BitAccess :=
  ⟨0, (u1 * (2 * e.delta1) + idx) * (e.fe.fpBits + e.fe.quot1Bits),
    e.fe.fpBits + e.fe.quot1Bits, e.fe.w⟩

/-- Word-fit and `BitAccessPre` side conditions for accessing overflow slot `(u1, idx)`. -/
abbrev OvfSlotOk (w : ℕ) (e : OvfEnv) (u1 idx : ℕ) (s : Memory.State) : Prop :=
  Fits w ((u1 * (2 * e.delta1) + idx) * (e.fe.fpBits + e.fe.quot1Bits)) ∧
    Fits w (u1 * (2 * e.delta1) + idx) ∧
    Fits w (2 * e.delta1) ∧
    Fits w 2 ∧
    Fits w (e.fe.fpBits + e.fe.quot1Bits) ∧
    BitAccessPre w (ovfSlotAcc e u1 idx) s

/-- Read overflow counter `a.u1`, write `c + 1`, and return the old count `c`. -/
def ovfIncCntProg (a : OvfPushArgs) : Memory.Prog ℕ := do
  let c ← readBitsAtGenProg (ovfCntAcc a.env a.u1)
  writeBitsAtGenProg (ovfCntAcc a.env a.u1, c + 1)
  pure c

/-- Non-exposed safety domain for `ovfIncCntProg`, discharged by `ovfIncCnt_spec`. -/
def OvfIncCntPre (w : ℕ) (a : OvfPushArgs) (s : Memory.State) : Prop :=
  let acc := ovfCntAcc a.env a.u1
  Fits w (a.u1 * a.env.fe.ptrBits) ∧
    BitAccessPre w acc s ∧
    Fits w (ovfMRes s (readBitsAtGenProg acc) + 1) ∧
    BitAccessPre w acc (ovfMSt s (readBitsAtGenProg acc))

/-- Uniform `RealizesBounded .exact` (`work = 0`) certificate for `ovfIncCntProg`. -/
theorem realizesBounded_ovfIncCnt :
    RealizesBounded .exact ovfIncCntProg encode encode OvfIncCntPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen, realizesBounded_writeBitsAtGen]
  all_goals
    obtain ⟨h1, h2, h3, h4⟩ := h
    first | exact h1 | exact h2 | exact h3 | exact h4

/-- Append `a.val` at index `c` of overflow `RootPool` bucket `numRoots + a.u1`. -/
def ovfPoolPushProg : OvfPushArgs × ℕ → Memory.Prog Unit
  | (a, c) => do
    let pe ← mkRootPoolEnvGenProg a.env.fe
    poolPushBackGenProg (pe, (a.env.fe.numRoots + a.u1, (c, a.val)))

/-- Non-exposed safety domain for `ovfPoolPushProg`, discharged by `ovfPoolPush_spec`. -/
def OvfPoolPushPre (w : ℕ) : OvfPushArgs × ℕ → Memory.State → Prop
  | (a, c), s =>
    MkRootPoolEnvPre w a.env.fe s ∧
      Fits w (a.env.fe.numRoots + a.u1) ∧
      PoolPushBackPre w
        (ovfMRes s (mkRootPoolEnvGenProg a.env.fe), (a.env.fe.numRoots + a.u1, (c, a.val)))
        (ovfMSt s (mkRootPoolEnvGenProg a.env.fe))

/-- Uniform `RealizesBounded .exact` (`work = 0`) certificate for `ovfPoolPushProg`. -/
theorem realizesBounded_ovfPoolPush :
    RealizesBounded .exact ovfPoolPushProg encode encode OvfPoolPushPre (fun _ _ => 0) := by
  realize [realizesBounded_mkRootPoolEnvGen, realizesBounded_poolPushBackGen]
  all_goals
    rcases d with ⟨a, c⟩
    obtain ⟨h1, h2, h3⟩ := h
    first | exact h1 | exact h2 | exact h3

/-- Write `c - 1` to overflow counter `a.u1` on `PhysPort.overflowCnt`. -/
def ovfDecCntProg : OvfPopArgs × ℕ → Memory.Prog Unit
  | (a, c) => writeBitsAtGenProg (ovfCntAcc a.env a.u1, c - 1)

/-- Non-exposed safety domain for `ovfDecCntProg`, discharged by `ovfPopActive_spec`. -/
def OvfDecCntPre (w : ℕ) : OvfPopArgs × ℕ → Memory.State → Prop
  | (a, c), s =>
    Fits w (a.u1 * a.env.fe.ptrBits) ∧ 1 ≤ c ∧ BitAccessPre w (ovfCntAcc a.env a.u1) s

/-- Uniform `RealizesBounded .exact` (`work = 0`) certificate for `ovfDecCntProg`. -/
theorem realizesBounded_ovfDecCnt :
    RealizesBounded .exact ovfDecCntProg encode encode OvfDecCntPre (fun _ _ => 0) := by
  realize [realizesBounded_writeBitsAtGen]
  all_goals
    rcases d with ⟨a, c⟩
    obtain ⟨_, _, hpre⟩ := h
    first
      | exact hpre
      | dsimp only [Fits] at *
        omega

/-- Read and unpack slot `(a.u1, c - 1)` into `(primXL, primXR)` on `PhysPort.overflowSlots`. -/
def ovfReadSlotProg : OvfPopArgs × ℕ → Memory.Prog (ℕ × ℕ)
  | (a, c) => do
    let z ← readBitsAtGenProg (ovfSlotAcc a.env a.u1 (c - 1))
    pure (z &&& ((1 <<< a.env.fe.fpBits) - 1), z >>> a.env.fe.fpBits)

/-- Non-exposed safety domain for `ovfReadSlotProg`, discharged by `ovfPopActive_spec`. -/
def OvfReadSlotPre (w : ℕ) : OvfPopArgs × ℕ → Memory.State → Prop
  | (a, c), s =>
    1 ≤ c ∧ 1 ≤ 1 <<< a.env.fe.fpBits ∧ Fits w (1 <<< a.env.fe.fpBits) ∧
      OvfSlotOk w a.env a.u1 (c - 1) s

/-- Uniform `RealizesBounded .exact` (`work = 0`) certificate for `ovfReadSlotProg`. -/
theorem realizesBounded_ovfReadSlot :
    RealizesBounded .exact ovfReadSlotProg encode encode OvfReadSlotPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen]
  all_goals
    rcases d with ⟨a, c⟩
    obtain ⟨_, _, _, _, _, _, _, _, hpre⟩ := h
    first
      | exact hpre
      | dsimp only [Fits] at *
        omega

/-- Pop and return the top value (index `c - 1`) of overflow `RootPool` bucket `numRoots + a.u1`. -/
def ovfPoolPopProg : OvfPopArgs × ℕ → Memory.Prog ℕ
  | (a, c) => do
    let pe ← mkRootPoolEnvGenProg a.env.fe
    poolPopBackGenProg (pe, (a.env.fe.numRoots + a.u1, c))

/-- Non-exposed safety domain for `ovfPoolPopProg`, discharged by `ovfPopActive_spec`. -/
def OvfPoolPopPre (w : ℕ) : OvfPopArgs × ℕ → Memory.State → Prop
  | (a, c), s =>
    MkRootPoolEnvPre w a.env.fe s ∧
      Fits w (a.env.fe.numRoots + a.u1) ∧
      PoolPopBackPre w
        (ovfMRes s (mkRootPoolEnvGenProg a.env.fe), (a.env.fe.numRoots + a.u1, c))
        (ovfMSt s (mkRootPoolEnvGenProg a.env.fe))

/-- Uniform `RealizesBounded .exact` (`work = 0`) certificate for `ovfPoolPopProg`. -/
theorem realizesBounded_ovfPoolPop :
    RealizesBounded .exact ovfPoolPopProg encode encode OvfPoolPopPre (fun _ _ => 0) := by
  realize [realizesBounded_mkRootPoolEnvGen, realizesBounded_poolPopBackGen]
  all_goals
    rcases d with ⟨a, c⟩
    obtain ⟨h1, h2, h3⟩ := h
    first | exact h1 | exact h2 | exact h3

/-! ## Section 3: Packing, `OverflowRep` Updates, and Port-Step Specifications -/

/-- The three physical ports touched by overflow push and pop. -/
abbrev ovfPorts : Set PhysPort := {.core, .overflowCnt, .overflowSlots}

/-- Width-`0` `Store.onPort` realization side conditions on port `t` of `s`. -/
abbrev OvfOnPortOk {α : Type} (w : ℕ) (t : PhysPort) (s : AddressSpaceStore PhysPort)
    (p : Memory.Prog α) (pre : Prop) : Prop :=
  (s t).width = w ∧ Fits w (s t).frontier ∧ pre ∧
    ((Memory.spec 0).clientState ⟨(s t).mem, (s t).frontier⟩ p).frontier ≤ (s t).frontier

private abbrev ovfMem (b : Cslib.WordRAM.AddressSpace) : Memory.State := ⟨b.mem, b.frontier⟩

private abbrev ovfNext {α : Type} (s : AddressSpaceStore PhysPort)
    (p : Store.Prog physSig α) : AddressSpaceStore PhysPort :=
  (Store.spec physSig 0).clientState s p

private theorem ovf_prim_lt_pow (P : TreeSchedule) (p : P.PrimId 1) :
    (prim1ToRouterRight P p).val < 2 ^ (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) := by
  have hle : P.routerRightUniv 0 ≤ 2 ^ (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) := by
    change 2 ^ P.idBits 1 * P.quotOne ≤ 2 ^ (P.idBits 1 + Nat.clog 2 P.quotOne)
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog Nat.one_lt_two P.quotOne)
  exact (prim1ToRouterRight P p).isLt.trans_le hle

private theorem ovf_prim_unpack (P : TreeSchedule) (p : P.PrimId 1) :
    (prim1ToRouterRight P p).val &&& ((1 <<< P.idBits 1) - 1) = primXL p ∧
    (prim1ToRouterRight P p).val >>> P.idBits 1 = primXR p := by
  have hlt : primXL p < 2 ^ P.idBits 1 := primXL_lt le_rfl p
  rw [val_prim1ToRouterRight_eq, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add]
  exact ⟨rfl, rfl⟩

private theorem ovf_rep_update_one {P : TreeSchedule} {w newLen : ℕ}
    {cnts : ℕ → ℕ} {vals vals' : ℕ → ℕ → ℕ}
    {ovf : Fin (P.numNodes 1) → List (P.PrimId 1 × Fin P.valBound)}
    {cntMem slotMem slotMem' : ℕ → ℕ} (hw : 0 < w)
    (hovf : OverflowRep P w cnts vals ovf cntMem slotMem)
    (u₁ : Fin (P.numNodes 1)) (l' : List (P.PrimId 1 × Fin P.valBound))
    (hlen : l'.length = newLen) (hle : newLen ≤ 2 * P.delta 1)
    (hpow : newLen < 2 ^ ptrBitsOf P)
    (hslot_self : ∀ (i : ℕ) (hi : i < l'.length),
      readBitsAt 0 ((u₁.val * (2 * P.delta 1) + i) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)))
        (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) w slotMem' =
        (prim1ToRouterRight P (l'[i]'hi).1).val)
    (hslot_oth : ∀ (u : Fin (P.numNodes 1)), u ≠ u₁ → ∀ (i : ℕ) (hi : i < (ovf u).length),
      readBitsAt 0 ((u.val * (2 * P.delta 1) + i) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)))
        (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) w slotMem' =
        (prim1ToRouterRight P ((ovf u)[i]'hi).1).val)
    (hval_self : ∀ (i : ℕ) (hi : i < l'.length),
      vals' (P.numNodes 1 + u₁.val) i = (l'[i]'hi).2.val)
    (hval_oth : ∀ (u : Fin (P.numNodes 1)), u ≠ u₁ → ∀ (i : ℕ) (hi : i < (ovf u).length),
      vals' (P.numNodes 1 + u.val) i = ((ovf u)[i]'hi).2.val) :
    OverflowRep P w (Function.update cnts (P.numNodes 1 + u₁.val) newLen) vals'
      (Function.update ovf u₁ l')
      (writeBitsAt 0 (u₁.val * ptrBitsOf P) (ptrBitsOf P) w cntMem newLen) slotMem' := by
  have hlen_self : (Function.update ovf u₁ l' u₁).length = newLen :=
    (congrArg List.length (Function.update_self u₁ l' ovf)).trans hlen
  have hlen_oth (u : Fin (P.numNodes 1)) (hu : u ≠ u₁) :
      (Function.update ovf u₁ l' u).length = (ovf u).length :=
    congrArg List.length (Function.update_of_ne hu l' ovf)
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, ?_, ?_⟩
  · by_cases hu : u = u₁
    · subst u
      exact hlen_self.le.trans hle
    · exact (hlen_oth u hu).le.trans (hovf.len_le u)
  · by_cases hu : u = u₁
    · subst u
      exact (Function.update_self (P.numNodes 1 + u₁.val) newLen cnts).trans hlen_self.symm
    · have hne : P.numNodes 1 + u.val ≠ P.numNodes 1 + u₁.val :=
        fun he => hu (Fin.ext (Nat.add_left_cancel he))
      exact (Function.update_of_ne hne newLen cnts).trans
        ((hovf.cnt_eq u).trans (hlen_oth u hu).symm)
  · by_cases hu : u = u₁
    · subst u
      exact (readBitsAt_writeBitsAt_self 0 (u₁.val * ptrBitsOf P) (ptrBitsOf P) w cntMem
        hpow).trans hlen_self.symm
    · have hne : u₁.val ≠ u.val := fun he => hu (Fin.ext he.symm)
      exact (readBitsAt_writeBitsAt_of_disjoint (base := 0) hw
        ((Nat.lt_or_gt_of_ne hne).imp (StrideOmega.mul_add_le_of_lt (s := ptrBitsOf P))
          StrideOmega.mul_add_le_of_lt) cntMem newLen).trans
        ((hovf.cnt_read u).trans (hlen_oth u hu).symm)
  · have hsr := (Function.forall_update_iff ovf (a := u₁) (b := l')
      (fun (u : Fin (P.numNodes 1)) (l : List (P.PrimId 1 × Fin P.valBound)) =>
        ∀ (i : ℕ) (hi : i < l.length),
          readBitsAt 0 ((u.val * (2 * P.delta 1) + i) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)))
            (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) w slotMem' =
            (prim1ToRouterRight P (l[i]'hi).1).val)).mpr ⟨hslot_self, hslot_oth⟩
    exact hsr
  · have hvr := (Function.forall_update_iff ovf (a := u₁) (b := l')
      (fun (u : Fin (P.numNodes 1)) (l : List (P.PrimId 1 × Fin P.valBound)) =>
        ∀ (i : ℕ) (hi : i < l.length),
          vals' (P.numNodes 1 + u.val) i = (l[i]'hi).2.val)).mpr ⟨hval_self, hval_oth⟩
    exact hvr

/-- Update `OverflowRep` after appending `(p, v)` to root `u₁`'s overflow stack, writing `c + 1`
to counter `u₁`, and writing `(prim1ToRouterRight P p).val` to slot `(u₁, c)`. -/
theorem OverflowRep.push {P : TreeSchedule} {w : ℕ}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {ovf : Fin (P.numNodes 1) → List (P.PrimId 1 × Fin P.valBound)}
    {cntMem slotMem : ℕ → ℕ} (hw : 0 < w)
    (hovf : OverflowRep P w cnts vals ovf cntMem slotMem)
    (u₁ : Fin (P.numNodes 1)) (p : P.PrimId 1) (v : Fin P.valBound)
    (hroom : (ovf u₁).length < 2 * P.delta 1)
    (hpow : (ovf u₁).length + 1 < 2 ^ ptrBitsOf P) :
    let st := P.idBits 1 + Nat.clog 2 (P.quotUniv 1)
    let c := (ovf u₁).length
    OverflowRep P w
      (Function.update cnts (P.numNodes 1 + u₁.val) (c + 1))
      (Function.update vals (P.numNodes 1 + u₁.val)
        (Function.update (vals (P.numNodes 1 + u₁.val)) c v.val))
      (Function.update ovf u₁ (ovf u₁ ++ [(p, v)]))
      (writeBitsAt 0 (u₁.val * ptrBitsOf P) (ptrBitsOf P) w cntMem (c + 1))
      (writeBitsAt 0 ((u₁.val * (2 * P.delta 1) + c) * st) st w slotMem
        (prim1ToRouterRight P p).val) := by
  have hlen : (ovf u₁ ++ [(p, v)]).length = (ovf u₁).length + 1 := by
    rw [List.length_append, List.length_singleton]
  refine ovf_rep_update_one hw hovf u₁ (ovf u₁ ++ [(p, v)]) hlen hroom hpow ?_ ?_ ?_ ?_
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hi.trans_eq hlen) with hlt | rfl
    · rw [List.getElem_append_left hlt,
        readBitsAt_writeBitsAt_of_disjoint hw
          (Or.inr (StrideOmega.mul_add_le_of_lt (Nat.add_lt_add_left hlt _)))]
      exact hovf.slot_read u₁ i hlt
    · rw [List.getElem_concat_length rfl,
        readBitsAt_writeBitsAt_self _ _ _ _ _ (ovf_prim_lt_pow P p)]
  · intro u hu i hi
    have hi_lt : i < 2 * P.delta 1 := hi.trans_le (hovf.len_le u)
    have hlin_ne : u₁.val * (2 * P.delta 1) + (ovf u₁).length ≠ u.val * (2 * P.delta 1) + i := by
      have hne : u₁.val ≠ u.val := fun he => hu (Fin.ext he.symm)
      have hd := StrideOmega.mul_trichotomy u₁.val u.val (2 * P.delta 1)
      omega
    rw [readBitsAt_writeBitsAt_of_disjoint hw ((Nat.lt_or_gt_of_ne hlin_ne).imp
      (StrideOmega.mul_add_le_of_lt (s := P.idBits 1 + Nat.clog 2 (P.quotUniv 1)))
      StrideOmega.mul_add_le_of_lt)]
    exact hovf.slot_read u i hi
  · intro i hi
    rw [Function.update_self]
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hi.trans_eq hlen) with hlt | rfl
    · rw [Function.update_of_ne (Nat.ne_of_lt hlt), List.getElem_append_left hlt]
      exact hovf.val_eq u₁ i hlt
    · rw [Function.update_self, List.getElem_concat_length rfl]
  · intro u hu i hi
    have hne : P.numNodes 1 + u.val ≠ P.numNodes 1 + u₁.val :=
      fun he => hu (Fin.ext (Nat.add_left_cancel he))
    rw [Function.update_of_ne hne]
    exact hovf.val_eq u i hi

private theorem ovf_rep_pop {P : TreeSchedule} {w : ℕ}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {ovf : Fin (P.numNodes 1) → List (P.PrimId 1 × Fin P.valBound)}
    {cntMem slotMem : ℕ → ℕ} (hw : 0 < w)
    (hovf : OverflowRep P w cnts vals ovf cntMem slotMem)
    (u₁ : Fin (P.numNodes 1))
    (hpow : (ovf u₁).length - 1 < 2 ^ ptrBitsOf P) :
    OverflowRep P w
      (Function.update cnts (P.numNodes 1 + u₁.val) ((ovf u₁).length - 1)) vals
      (Function.update ovf u₁ (ovf u₁).dropLast)
      (writeBitsAt 0 (u₁.val * ptrBitsOf P) (ptrBitsOf P) w cntMem ((ovf u₁).length - 1))
      slotMem :=
  ovf_rep_update_one hw hovf u₁ (ovf u₁).dropLast List.length_dropLast
    ((Nat.sub_le _ 1).trans (hovf.len_le u₁)) hpow
    (fun i hi => by
      rw [List.getElem_dropLast]
      exact hovf.slot_read u₁ i ((hi.trans_eq List.length_dropLast).trans_le (Nat.sub_le _ 1)))
    (fun u _ i hi => hovf.slot_read u i hi)
    (fun i hi => by
      rw [List.getElem_dropLast]
      exact hovf.val_eq u₁ i ((hi.trans_eq List.length_dropLast).trans_le (Nat.sub_le _ 1)))
    (fun u _ i hi => hovf.val_eq u i hi)

section Specs

variable {U V n R p_min q_min p_max q_max : ℕ}

private theorem ovf_port_bits_lt {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    let P := canonicalSchedule h
    Fits w (P.numNodes 1 * ptrBitsOf P) ∧
    Fits w (P.numNodes 1 * (2 * P.delta 1) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1))) := by
  obtain ⟨-, -, hfbo⟩ := forestBitOff_slack_and_lt h
  have hlt : forestBitOffOf (canonicalSchedule h) < 2 ^ w := hfbo.trans_le hU
  dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf] at hlt
  dsimp only [Fits]
  omega

/-- Canonical `BucketCntValid` certificate for the overflow counter array. -/
theorem ovf_cnt_valid {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {m : Memory.State} (hfr : physPortWords h w .overflowCnt ≤ m.frontier) :
    let P := canonicalSchedule h
    BucketCntValid w (P.numNodes 1 * ptrBitsOf P) ⟨w, 0, 0, ptrBitsOf P, P.numNodes 1⟩ m := by
  obtain ⟨hpb1, hpbw⟩ := canonical_ptrBits_bounds h hU
  refine ⟨rfl, hpb1, hpbw, (ovf_port_bits_lt h hU).1, (Nat.zero_add _).le, ?_⟩
  dsimp only [packedWords]
  rw [Nat.zero_add, Nat.mul_one]
  exact hfr

/-- Canonical bounds and `BitAccessPre` for overflow counter `u₁`. -/
theorem ovf_cnt_acc_ok {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {m : Memory.State} (hfr : physPortWords h w .overflowCnt ≤ m.frontier)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) :
    let P := canonicalSchedule h
    0 < w ∧ ptrBitsOf P ≤ w ∧ u₁.val * ptrBitsOf P < P.numNodes 1 * ptrBitsOf P ∧
    0 + packedWords (P.numNodes 1 * ptrBitsOf P) 1 w ≤ m.frontier ∧
    Fits w (u₁.val * ptrBitsOf P) ∧
    BitAccessPre w ⟨0, u₁.val * ptrBitsOf P, ptrBitsOf P, w⟩ m := by
  obtain ⟨-, hw, hpbw, hpos, hfr', hfit, -⟩ := (ovf_cnt_valid h hU hfr).step_bounds u₁.isLt
  simp only [Nat.zero_add] at hpos hfit
  exact ⟨hw, hpbw, hpos, hfr', hfit, ⟨_, rfl, hw, hpbw, hpos, hfr'⟩⟩

private theorem ovf_stride_lt_w {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    let P := canonicalSchedule h
    P.idBits 1 + Nat.clog 2 (P.quotUniv 1) < w := by
  let P := canonicalSchedule h
  have hq : 2 ^ Nat.clog 2 P.quotOne ≤ 2 * P.quotOne :=
    Nat.pow_clog_le_mul Nat.one_lt_two (Nat.ne_of_gt P.quotOne_pos)
  have hpow : 2 ^ (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) ≤ 2 * P.routerRightUniv 0 := by
    change 2 ^ (P.idBits 1 + Nat.clog 2 P.quotOne) ≤ 2 * (2 ^ P.idBits 1 * P.quotOne)
    rw [Nat.pow_add]
    exact (Nat.mul_le_mul_left (2 ^ P.idBits 1) hq).trans_eq
      (Nat.mul_left_comm (2 ^ P.idBits 1) 2 P.quotOne)
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    ((hpow.trans_lt (two_mul_routerRightUniv_zero_lt_univ h)).trans_le hU)

/-- Canonical stride bound, offset bound, and `OvfSlotOk` for overflow slot `(u₁, idx)`. -/
theorem ovf_slot_ok {w idx : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {m : Memory.State} (hfr : physPortWords h w .overflowSlots ≤ m.frontier)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (hidx : idx < 2 * (canonicalSchedule h).delta 1) :
    let P := canonicalSchedule h
    let st := P.idBits 1 + Nat.clog 2 (P.quotUniv 1)
    let tot := P.numNodes 1 * (2 * P.delta 1) * st
    st < w ∧
    (u₁.val * (2 * P.delta 1) + idx) * st < tot ∧
    0 + packedWords tot 1 w ≤ m.frontier ∧
    OvfSlotOk w ⟨(canonicalTreeLayout h w 0).fe, P.delta 1⟩ u₁.val idx m := by
  intro P st tot
  have hfp : 1 ≤ P.idBits 1 :=
    (P.branchBits_pos 1 (Nat.one_lt_two.trans_le P.two_le_depth)).trans
      ((Nat.le_add_right _ _).trans
        (P.idBits_step_le 1 le_rfl (Nat.one_lt_two.trans_le P.two_le_depth)))
  have hst_lt : st < w := ovf_stride_lt_w h hU
  have hst_pos : 1 ≤ st := hfp.trans (Nat.le_add_right _ _)
  have htot_fit : tot < 2 ^ w := (ovf_port_bits_lt h hU).2
  have hrow : u₁.val * (2 * P.delta 1) + 2 * P.delta 1 ≤ P.numNodes 1 * (2 * P.delta 1) :=
    Cslib.Tactic.StrideOmega.mul_add_le_of_lt u₁.isLt
  have hlin : u₁.val * (2 * P.delta 1) + idx < P.numNodes 1 * (2 * P.delta 1) :=
    (Nat.add_lt_add_left hidx _).trans_le hrow
  have hpos_end : (u₁.val * (2 * P.delta 1) + idx) * st + st ≤ tot :=
    Cslib.Tactic.StrideOmega.mul_add_le_of_lt hlin
  have hpos_lt : (u₁.val * (2 * P.delta 1) + idx) * st < tot := by omega
  have hcap_le : P.numNodes 1 * (2 * P.delta 1) ≤ tot :=
    Nat.le_mul_of_pos_right _ hst_pos
  have hfr' : 0 + packedWords tot 1 w ≤ m.frontier := by
    dsimp only [tot, packedWords]
    rw [Nat.zero_add, Nat.mul_one]
    exact hfr
  have h2_lt : 2 < 2 ^ w :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos (by omega : 2 ≤ w))
  exact ⟨hst_lt, hpos_lt, hfr',
    hpos_lt.trans htot_fit,
    (hlin.trans_le hcap_le).trans htot_fit,
    ((Nat.le_add_left _ _).trans (hrow.trans hcap_le)).trans_lt htot_fit,
    h2_lt, hst_lt.trans Nat.lt_two_pow_self,
    ⟨tot, rfl, by omega, hst_lt.le, hpos_lt, hfr'⟩⟩

/-- Any count at most `fe.tableCap1` fits strictly below `2 ^ fe.ptrBits`. -/
theorem ovf_le_tc_lt_pow {w totalBits k : ℕ} {fe : RootForestEnv}
    {m : Memory.State} (hv : RootForestEnvValid w totalBits V fe m)
    (hk : k ≤ fe.tableCap1) : k < 2 ^ fe.ptrBits :=
  (hk.trans ((Nat.le_mul_of_pos_left _ Nat.two_pos).trans (Nat.le_add_right _ 2))).trans_lt
    hv.two_tableCap1_add_two_lt_pow

/-- Both `2 * fe.numRoots` and `2` fit strictly below `2 ^ w` under `RootForestEnvValid`. -/
theorem ovf_two_mul_numRoots_lt {w totalBits : ℕ} {fe : RootForestEnv}
    {m : Memory.State} (hv : RootForestEnvValid w totalBits V fe m) :
    2 * fe.numRoots < 2 ^ w ∧ 2 < 2 ^ w := by
  obtain ⟨-, h2N, -⟩ := rootForest_subterms_lt_pow hv
  exact ⟨h2N.trans_eq (congrArg (2 ^ ·) hv.w_eq.symm),
    (by decide : 2 < 2 ^ 2).trans_le
      (Nat.pow_le_pow_right Nat.two_pos ((by decide : 2 ≤ 96).trans hv.w_ge))⟩

/-- Bitstream-read preservation outside the canonical `RootPool` directory and value array. -/
abbrev OvfPoolDisj (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (mem mem' : ℕ → ℕ) : Prop :=
  let pe := rootPoolEnv (canonicalTreeLayout h w 0).fe
  ∀ off width,
    (off + width ≤ pe.dirBitOff ∨
      (pe.dirBitOff + poolDirBits pe ≤ off ∧ off + width ≤ pe.valPoolBitOff) ∨
      pe.valPoolBitOff + poolValBits pe ≤ off) →
    readBitsAt pe.streamBase off width w mem' = readBitsAt pe.streamBase off width w mem

/-- Canonical `base = 0` bitstream word interval inside `PhysPort.core`. -/
abbrev ovfCoreReg (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : Set ℕ :=
  Set.Ico (canonicalTreeLayout h w 0).fe.streamBase
    ((canonicalTreeLayout h w 0).fe.streamBase + packedWords (layoutTotalBits h) 1 w)

/-- Shorthand for `SharedRootPoolRep` evaluated on `coreView h w 0 mem`. -/
abbrev OvfPoolAt (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (mem : ℕ → ℕ) : Prop :=
  SharedRootPoolRep h w cnts vals (coreView h w 0 mem .rootPoolDir)
    ((rootPoolValSpan h).get (coreView h w 0 mem))

/-- Assemble `OvfStoreReady` from equalities identifying the three active physical ports. -/
theorem OvfStoreReady.of_ports {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s' : AddressSpaceStore PhysPort} {b0 bc bs : Cslib.WordRAM.AddressSpace}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hb0 : s' .core = b0) (hcw : b0.width = w) (hcfr : totalSpaceWords h w ≤ b0.frontier)
    (hcwf : Memory.WellFormed w ⟨b0.mem, b0.frontier⟩)
    (hbc : s' .overflowCnt = bc) (hnw : bc.width = w)
    (hnfr : physPortWords h w .overflowCnt ≤ bc.frontier)
    (hnwf : Memory.WellFormed w ⟨bc.mem, bc.frontier⟩)
    (hbs : s' .overflowSlots = bs) (hsw : bs.width = w)
    (hsfr : physPortWords h w .overflowSlots ≤ bs.frontier)
    (hswf : Memory.WellFormed w ⟨bs.mem, bs.frontier⟩) : OvfStoreReady h w s' := by
  subst b0 bc bs
  exact ⟨hU, hV, hcw, hcfr, hcwf, hnw, hnfr, hnwf, hsw, hsfr, hswf⟩

/-- Assemble `OvfFrame` from a canonical `RootPool` bitstream mutation via
`coreModifies_of_rootPool`. -/
theorem OvfFrame.of_pool {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s s' : AddressSpaceStore PhysPort}
    (hfr : totalSpaceWords h w ≤ (s .core).frontier)
    (hrdy' : OvfStoreReady h w s')
    (hoth : ∀ q : PhysPort, q ≠ .core → q ≠ .overflowCnt → q ≠ .overflowSlots → s' q = s q)
    (hmod : Memory.Modifies (ovfCoreReg h w)
      ⟨(s .core).mem, (s .core).frontier⟩ ⟨(s' .core).mem, (s' .core).frontier⟩)
    (hdisj : OvfPoolDisj h w (s .core).mem (s' .core).mem) :
    OvfFrame h w s s' := by
  have hst_eq := (canonical_streamBase_add_eq (w := w) (base := 0) h).trans (Nat.zero_add _)
  exact ⟨hrdy', hoth,
    coreModifies_of_rootPool h (poolOnlyFp h) hmod ((Nat.zero_add _).le.trans hfr)
      (fun _ => Set.mem_univ _) (fun _ hx => hx) hdisj,
    fun off width hle => hdisj off width (Or.inl hle),
    fun idx hlo hhi => hmod.mem_eq_of_not_mem hhi fun hm =>
      Nat.not_lt_of_ge hlo (hm.2.trans_eq hst_eq)⟩

/-- Canonical safety precondition and `6`-op `Memory.FramedTriple` for `ovfIncCntProg`. -/
theorem ovfIncCnt_spec {w z val c : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {m : Memory.State} (hwf : Memory.WellFormed w m)
    (hfr : physPortWords h w .overflowCnt ≤ m.frontier)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (hread : readBitsAt 0 (u₁.val * ptrBitsOf (canonicalSchedule h))
      (ptrBitsOf (canonicalSchedule h)) w m.mem = c)
    (hc_fit : Fits w (c + 1)) :
    let P := canonicalSchedule h
    let a : OvfPushArgs := ⟨⟨(canonicalTreeLayout h w 0).fe, P.delta 1⟩, u₁.val, z, val⟩
    OvfIncCntPre w a m ∧
    Memory.FramedTriple w m (ovfIncCntProg a) 6
      (Set.Ico 0 (0 + packedWords (P.numNodes 1 * ptrBitsOf P) 1 w)) fun r t =>
      r = c ∧ t =
        { mem := writeBitsAt 0 (u₁.val * ptrBitsOf P) (ptrBitsOf P) w m.mem (c + 1)
          frontier := m.frontier } := by
  intro P a
  obtain ⟨hw_pos, hpbw, hcpos, hcfr, hcfit, hcpre⟩ := ovf_cnt_acc_ok (m := m) h hU hfr u₁
  refine ⟨⟨hcfit, hcpre, ?_, ?_⟩, ?_⟩
  · dsimp only [ovfMRes]
    rw [clientResult_readBitsAtGenProg]
    change Fits w (readBitsAt 0 (u₁.val * ptrBitsOf (canonicalSchedule h))
      (ptrBitsOf (canonicalSchedule h)) w m.mem + 1)
    rw [hread]
    exact hc_fit
  · dsimp only [ovfMSt]
    rw [clientState_readBitsAtGenProg]
    exact hcpre
  · dsimp only [ovfIncCntProg, ovfCntAcc]
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 4) hw_pos 0
      (u₁.val * ptrBitsOf P) (ptrBitsOf P) hcpos hcfr ?_
    dsimp only [P]
    rw [hread]
    exact Memory.FramedTriple.bind_same (c₂ := 0)
      ((writeBitsAtGenProg_framedTriple (a := ⟨0, u₁.val * ptrBitsOf P, ptrBitsOf P, w⟩)
        (val := c + 1) rfl hpbw hcpos hwf hcfr).mono
        le_rfl fun _ _ ht => Memory.FramedTriple.pure (a := c) (And.intro rfl ht))

private theorem ovf_read_slot_spec {w c : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {m : Memory.State} (hfr : physPortWords h w .overflowSlots ≤ m.frontier)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) (p : (canonicalSchedule h).PrimId 1)
    (hc_pos : 1 ≤ c) (hc_le : c ≤ 2 * (canonicalSchedule h).delta 1)
    (hslot : let P := canonicalSchedule h
      let st := P.idBits 1 + Nat.clog 2 (P.quotUniv 1)
      readBitsAt 0 ((u₁.val * (2 * P.delta 1) + (c - 1)) * st) st w m.mem =
        (prim1ToRouterRight P p).val) :
    let P := canonicalSchedule h
    let a : OvfPopArgs := ⟨⟨(canonicalTreeLayout h w 0).fe, P.delta 1⟩, u₁.val⟩
    OvfReadSlotPre w (a, c) m ∧
    Memory.FramedTriple w m (ovfReadSlotProg (a, c)) 2 ∅ fun xy t =>
      xy = (primXL p, primXR p) ∧ t = m := by
  intro P a
  obtain ⟨hst_lt, hspos, hsfr, hslok⟩ := ovf_slot_ok (idx := c - 1) h hU hfr u₁ (by omega)
  have hfp_lt : P.idBits 1 < w := (Nat.le_add_right _ _).trans_lt hst_lt
  refine ⟨⟨hc_pos, Nat.one_le_two_pow.trans_eq (Nat.one_shiftLeft _).symm,
    (Nat.one_shiftLeft _).trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two hfp_lt), hslok⟩, ?_⟩
  dsimp only [ovfReadSlotProg, ovfSlotAcc]
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 0) (Nat.zero_lt_of_lt hst_lt) 0
    ((u₁.val * (2 * P.delta 1) + (c - 1)) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)))
    (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) hspos hsfr ?_
  dsimp only at hslot
  dsimp only [P]
  rw [hslot]
  obtain ⟨hxL, hxR⟩ := ovf_prim_unpack P p
  exact Memory.FramedTriple.pure ⟨Prod.ext hxL hxR, rfl⟩

private theorem ovf_pool_op_spec {α : Type} {w c : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {m : Memory.State}
    (hv : RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w 0).fe m)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (op : RootPoolEnv → Memory.Prog α) (pre : RootPoolEnv → Memory.State → Prop)
    {Q : α → Memory.State → Prop}
    (hbody : (canonicalSchedule h).numNodes 1 + u₁.val < 2 * (canonicalSchedule h).numNodes 1 →
      pre (rootPoolEnv (canonicalTreeLayout h w 0).fe) m ∧
        Memory.FramedTriple w m (op (rootPoolEnv (canonicalTreeLayout h w 0).fe))
          c (ovfCoreReg h w) Q) :
    let fe := (canonicalTreeLayout h w 0).fe
    (MkRootPoolEnvPre w fe m ∧ Fits w (fe.numRoots + u₁.val) ∧
      pre (ovfMRes m (mkRootPoolEnvGenProg fe)) (ovfMSt m (mkRootPoolEnvGenProg fe))) ∧
    Memory.FramedTriple w m (mkRootPoolEnvGenProg fe >>= op) c (ovfCoreReg h w) Q := by
  have hu_lt : (canonicalSchedule h).numNodes 1 + u₁.val <
      2 * (canonicalSchedule h).numNodes 1 :=
    (Nat.add_lt_add_left u₁.isLt _).trans_eq (Nat.two_mul _).symm
  obtain ⟨hp, hft⟩ := hbody hu_lt
  refine ⟨⟨⟨layoutTotalBits h, V, hv⟩, hu_lt.trans (ovf_two_mul_numRoots_lt hv).1, ?_⟩, ?_⟩
  · dsimp only [ovfMRes, ovfMSt]
    rw [clientResult_mkRootPoolEnvGenProg, clientState_mkRootPoolEnvGenProg]
    exact hp
  · rw [mkRootPoolEnvGenProg_eq, pure_bind]
    exact hft

/-- Canonical safety precondition and `46 * P.rootSlabSize + 46` `Memory.FramedTriple` for
`ovfPoolPushProg`. -/
theorem ovfPoolPush_spec {w z val c : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {m : Memory.State} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    (hv : RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w 0).fe m)
    (hwf : Memory.WellFormed w m)
    (hrep : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w 0).fe) cnts vals m.mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (hc_eq : c = cnts ((canonicalSchedule h).numNodes 1 + u₁.val))
    (hc_tc : c + 1 ≤ (canonicalSchedule h).tableCap 1)
    (hcap : (∑ u ∈ Finset.range (2 * (canonicalSchedule h).numNodes 1), cnts u) + 1 ≤
      (canonicalSchedule h).rootValPoolCap)
    (hval : val < V) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let a : OvfPushArgs := ⟨⟨fe, P.delta 1⟩, u₁.val, z, val⟩
    OvfPoolPushPre w (a, c) m ∧
    Memory.FramedTriple w m (ovfPoolPushProg (a, c)) (46 * P.rootSlabSize + 46)
      (ovfCoreReg h w) fun _ t =>
      t.frontier = m.frontier ∧ Memory.WellFormed w t ∧
      RootPoolRep V (rootPoolEnv fe)
        (Function.update cnts (P.numNodes 1 + u₁.val) (c + 1))
        (Function.update vals (P.numNodes 1 + u₁.val)
          (Function.update (vals (P.numNodes 1 + u₁.val)) c val)) t.mem ∧
      OvfPoolDisj h w m.mem t.mem := by
  let fe := (canonicalTreeLayout h w 0).fe
  have hptr := rootPoolPtrBounds_of_valid hv
  exact ovf_pool_op_spec h hv u₁
    (fun pe => poolPushBackGenProg (pe, (fe.numRoots + u₁.val, (c, val))))
    (fun pe s => PoolPushBackPre w (pe, (fe.numRoots + u₁.val, (c, val))) s) fun hu_lt =>
    ⟨⟨layoutTotalBits h, V, cnts, vals, hv.pool, hv.frontier_le, hptr, hrep, hu_lt,
        hc_eq, hc_tc, hcap, hval⟩,
      (poolPushBack_framedTriple hv.pool hwf hv.frontier_le hptr hrep hu_lt hc_eq hc_tc
        hcap hval).mono le_rfl fun () _ ⟨hfr', hwf', _, hrep', hdisj⟩ =>
          ⟨hfr', hwf', hrep', hdisj⟩⟩

private theorem ovf_pool_pop_spec {w c : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {m : Memory.State} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    (hv : RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w 0).fe m)
    (hwf : Memory.WellFormed w m)
    (hrep : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w 0).fe) cnts vals m.mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (hc_eq : c = cnts ((canonicalSchedule h).numNodes 1 + u₁.val))
    (hc_pos : 1 ≤ c) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let a : OvfPopArgs := ⟨⟨fe, P.delta 1⟩, u₁.val⟩
    OvfPoolPopPre w (a, c) m ∧
    Memory.FramedTriple w m (ovfPoolPopProg (a, c)) (36 * P.rootSlabSize + 8)
      (ovfCoreReg h w) fun r t =>
      r = vals (P.numNodes 1 + u₁.val) (c - 1) ∧
      t.frontier = m.frontier ∧ Memory.WellFormed w t ∧
      RootPoolRep V (rootPoolEnv fe)
        (Function.update cnts (P.numNodes 1 + u₁.val) (c - 1)) vals t.mem ∧
      OvfPoolDisj h w m.mem t.mem := by
  let fe := (canonicalTreeLayout h w 0).fe
  have hptr := rootPoolPtrBounds_of_valid hv
  exact ovf_pool_op_spec h hv u₁ (fun pe => poolPopBackGenProg (pe, (fe.numRoots + u₁.val, c)))
    (fun pe s => PoolPopBackPre w (pe, (fe.numRoots + u₁.val, c)) s) fun hu_lt =>
    ⟨⟨layoutTotalBits h, V, cnts, vals, hv.pool, hv.frontier_le, hptr, hrep, hu_lt, hc_eq, hc_pos⟩,
      (poolPopBack_framedTriple hv.pool hwf hv.frontier_le hptr hrep hu_lt hc_eq hc_pos).mono le_rfl
        fun _ _ ⟨hr, hfr', hwf', _, hrep', hdisj⟩ => ⟨hr, hfr', hwf', hrep', hdisj⟩⟩

/-- Three-port active-pop body executed when `0 < c` and `rc < tableCap1`. -/
abbrev ovfPopActiveProg (a : OvfPopArgs) (c : ℕ) : Store.Prog physSig OvfPopOut := do
  Store.onPort (σ := physSig) .overflowCnt rfl (ovfDecCntProg (a, c))
  let xy ← Store.onPort (σ := physSig) .overflowSlots rfl (ovfReadSlotProg (a, c))
  let val ← Store.onPort (σ := physSig) .core rfl (ovfPoolPopProg (a, c))
  pure ⟨1, xy.1, xy.2, val⟩

/-- Conditional postcondition shared by `ovfPopActive_spec` and `popBridgeOvfIfRoom_storeTriple`. -/
abbrev OvfPopPost (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (s : AddressSpaceStore PhysPort) (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ)
    (ovf : Fin ((canonicalSchedule h).numNodes 1) →
      List ((canonicalSchedule h).PrimId 1 × Fin (canonicalSchedule h).valBound))
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (out : OvfPopOut) (s' : AddressSpaceStore PhysPort) : Prop :=
  let P := canonicalSchedule h
  let fe := (canonicalTreeLayout h w 0).fe
  let cnts' := Function.update cnts (P.numNodes 1 + u₁.val) ((ovf u₁).length - 1)
  if hpop : 0 < (ovf u₁).length ∧ readRootCount fe (s .core).mem u₁.val < P.tableCap 1 then
    let pv := (ovf u₁).getLast (List.ne_nil_of_length_pos hpop.1)
    out = ⟨1, primXL pv.1, primXR pv.1, pv.2.val⟩ ∧
    OvfFrame h w s s' ∧ OvfPoolAt h w cnts' vals (s' .core).mem ∧
    OverflowRep P w cnts' vals (Function.update ovf u₁ (ovf u₁).dropLast)
      (s' .overflowCnt).mem (s' .overflowSlots).mem
  else out = ⟨0, 0, 0, 0⟩ ∧ s' = s

/-- Safety side conditions and `36 * P.rootSlabSize + 14` `Store.StoreTriple` for the active-pop
body `ovfPopActiveProg` when root `u₁`'s overflow stack is nonempty and its root table has room. -/
theorem ovfPopActive_spec {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s : AddressSpaceStore PhysPort} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {ovf : Fin ((canonicalSchedule h).numNodes 1) →
      List ((canonicalSchedule h).PrimId 1 × Fin (canonicalSchedule h).valBound)}
    (hrdy : OvfStoreReady h w s)
    (hpool : OvfPoolAt h w cnts vals (s .core).mem)
    (hovf : OverflowRep (canonicalSchedule h) w cnts vals ovf
      (s .overflowCnt).mem (s .overflowSlots).mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (hc_pos : 0 < (ovf u₁).length)
    (hrc : readRootCount (canonicalTreeLayout h w 0).fe (s .core).mem u₁.val <
      (canonicalSchedule h).tableCap 1) :
    let P := canonicalSchedule h
    let a : OvfPopArgs := ⟨⟨(canonicalTreeLayout h w 0).fe, P.delta 1⟩, u₁.val⟩
    let c := (ovf u₁).length
    let s₃ := (Store.spec physSig 0).clientState s
      (Store.onPort (σ := physSig) .overflowCnt rfl (ovfDecCntProg (a, c)))
    let s₄ := (Store.spec physSig 0).clientState s₃
      (Store.onPort (σ := physSig) .overflowSlots rfl (ovfReadSlotProg (a, c)))
    (OvfOnPortOk w .overflowCnt s (ovfDecCntProg (a, c))
        (OvfDecCntPre w (a, c) ⟨(s .overflowCnt).mem, (s .overflowCnt).frontier⟩) ∧
      OvfOnPortOk w .overflowSlots s₃ (ovfReadSlotProg (a, c))
        (OvfReadSlotPre w (a, c) ⟨(s₃ .overflowSlots).mem, (s₃ .overflowSlots).frontier⟩) ∧
      OvfOnPortOk w .core s₄ (ovfPoolPopProg (a, c))
        (OvfPoolPopPre w (a, c) ⟨(s₄ .core).mem, (s₄ .core).frontier⟩) ∧
      Fits w 1) ∧
    Store.StoreTriple w s (ovfPopActiveProg a c)
      (36 * P.rootSlabSize + 14) (StoreFootprint.only ovfPorts)
      (OvfPopPost h w s cnts vals ovf u₁) := by
  intro P a c s₃ s₄
  have hv := canonical_rootForestEnvValid (base := 0) (s := ovfMem (s .core)) h
    hrdy.u_le hrdy.v_le ((Nat.zero_add _).le.trans hrdy.core_fr)
  let pv := (ovf u₁).getLast (List.ne_nil_of_length_pos hc_pos)
  have hc_lt : c - 1 < (ovf u₁).length := Nat.sub_lt hc_pos Nat.one_pos
  have hpv : (ovf u₁)[c - 1]'hc_lt = pv := (List.getLast_eq_getElem _).symm
  have hc_pow : c - 1 < 2 ^ ptrBitsOf P := ovf_le_tc_lt_pow hv
    ((Nat.sub_le _ 1).trans ((hovf.len_le u₁).trans (canonical_bridge_pool_params h).2))
  obtain ⟨hw_pos, hpbw, hcpos, hcfr, hcfit, hcpre⟩ :=
    ovf_cnt_acc_ok (m := ovfMem (s .overflowCnt)) h hrdy.u_le hrdy.cnt_fr u₁
  have hft₃ := writeBitsAtGenProg_framedTriple (a := ovfCntAcc a.env a.u1) (val := c - 1)
    rfl hpbw hcpos hrdy.cnt_wf hcfr
  obtain ⟨hok₃, htr₃, hw₃, hfe₃, hoth₃, -, hm₃⟩ := onPort_step (σ := physSig) (s := s)
    .overflowCnt rfl rfl (ovfDecCntProg (a, c)) (OvfDecCntPre w (a, c)) hrdy.cnt_width
    hrdy.cnt_wf ⟨hcfit, hc_pos, hcpre⟩ hft₃ (fun _ _ hq => congrArg Memory.State.frontier hq)
  have hs₃_sl : s₃ .overflowSlots = s .overflowSlots := hoth₃ .overflowSlots (by decide)
  obtain ⟨hpre₄, hft₄⟩ := ovf_read_slot_spec (m := ovfMem (s .overflowSlots)) h hrdy.u_le
    hrdy.slots_fr u₁ pv.1 hc_pos (hovf.len_le u₁)
    ((hovf.slot_read u₁ (c - 1) hc_lt).trans
      (congrArg (fun x : P.PrimId 1 × Fin P.valBound => (prim1ToRouterRight P x.1).val) hpv))
  obtain ⟨hok₄, htr₄, hw₄, -, hoth₄, -, hr₄, hm₄⟩ := onPort_step (σ := physSig) (s := s₃)
    .overflowSlots rfl hs₃_sl (ovfReadSlotProg (a, c)) (OvfReadSlotPre w (a, c)) hrdy.slots_width
    hrdy.slots_wf hpre₄ hft₄ (fun _ _ hq => congrArg Memory.State.frontier hq.2)
  have hs₄_eq : (Store.spec physSig 0).clientState s₃ _ = s₃ :=
    Store.store_eq_of_port hs₃_sl (hw₄.trans hrdy.slots_width.symm) hoth₄ hm₄
  have hpi := sharedRootPoolRep_core_iff (w := w) (fr := 0 + totalSpaceWords h w) (base := 0)
    h hrdy.u_le hrdy.v_le le_rfl
  obtain ⟨hpre₅, hft₅⟩ := ovf_pool_pop_spec h hv hrdy.core_wf
    ((hpi cnts vals (s .core).mem).mpr hpool) u₁ (hovf.cnt_eq u₁).symm hc_pos
  let s₅ := ovfNext s₃ (Store.onPort (σ := physSig) .core rfl (ovfPoolPopProg (a, c)))
  obtain ⟨hok₅, htr₅, hw₅, hfe₅, hoth₅, hmod₅, hr₅, -, hwf₅, hrep₅, hdisj₅⟩ :=
    onPort_step (σ := physSig) (s := s₃) (c := 36 * P.rootSlabSize + 8) .core rfl
      (hoth₃ .core (by decide)) (ovfPoolPopProg (a, c)) (OvfPoolPopPre w (a, c)) hrdy.core_width
      hrdy.core_wf hpre₅ hft₅ (fun _ _ ⟨_, hfr, _⟩ => hfr)
  have hval₅ := hr₅.trans ((hovf.val_eq u₁ (c - 1) hc_lt).trans
    (congrArg (fun x : P.PrimId 1 × Fin P.valBound => x.2.val) hpv))
  refine ⟨⟨hok₃, hok₄, by rwa [show s₄ = s₃ from hs₄_eq],
    Nat.one_lt_two.trans (ovf_two_mul_numRoots_lt hv).2⟩, ?_⟩
  rw [hr₄, hs₄_eq] at htr₄
  rw [hval₅] at htr₅
  refine bind_eq_only (c₂ := 36 * P.rootSlabSize + 10)
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) htr₃ ?_ (by omega)
  refine bind_eq_only (c₂ := 36 * P.rootSlabSize + 8)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) htr₄ ?_ (by omega)
  refine bind_eq_only (c₂ := 0) (Set.mem_insert _ _) htr₅ (Store.StoreTriple.pure ?_) le_rfl
  dsimp only [OvfPopPost]
  rw [dite_eq_left (And.intro hc_pos hrc)]
  have hs₅_cnt : s₅ .overflowCnt = s₃ .overflowCnt := hoth₅ .overflowCnt (by decide)
  have hs₅_sl := (hoth₅ .overflowSlots (by decide)).trans hs₃_sl
  have hrdy' := OvfStoreReady.of_ports (s' := s₅) h hrdy.u_le hrdy.v_le rfl hw₅
    (hrdy.core_fr.trans_eq hfe₅.symm) hwf₅ hs₅_cnt hw₃ (hrdy.cnt_fr.trans_eq hfe₃.symm)
    (Eq.mpr (congrArg (Memory.WellFormed w) hm₃) (hrdy.cnt_wf.writeBitsAt hpbw (c - 1)))
    hs₅_sl hrdy.slots_width hrdy.slots_fr hrdy.slots_wf
  refine ⟨rfl, OvfFrame.of_pool h hrdy.core_fr hrdy'
      (fun q hc hn _ => (hoth₅ q hc).trans (hoth₃ q hn)) hmod₅ hdisj₅,
    (hpi (Function.update cnts (P.numNodes 1 + u₁.val) (c - 1)) vals (s₅ .core).mem).mp hrep₅, ?_⟩
  exact Eq.mpr (congrArg₂ (OverflowRep P w _ vals (Function.update ovf u₁ (ovf u₁).dropLast))
    ((congrArg Cslib.WordRAM.AddressSpace.mem hs₅_cnt).trans (congrArg Memory.State.mem hm₃))
    (congrArg Cslib.WordRAM.AddressSpace.mem hs₅_sl)) (ovf_rep_pop hw_pos hovf u₁ hc_pow)

end Specs

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

end
