/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.OverflowOps
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.ScanCommon
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
import CslibFrontier.Tactic.RealizeStore

/-!
# Global Rehash: Per-Root Overflow Stacks over `physSig`

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, global-rehash bridge migration). Implements the `P.numNodes 1` bounded per-root LIFO
overflow stacks (capacity `2 * P.delta 1` each) as parameter-free `Store.Prog physSig` clients
backed by `PhysPort.overflowCnt`, `PhysPort.overflowSlots`, and the overflow half
`[P.numNodes 1, 2 * P.numNodes 1)` of the shared `RootPool` inside `PhysPort.core`.

Register records, `poolOnlyFp`, `OverflowRep` (with `OverflowRep.congr_pool` and
`OverflowRep.push`), `OvfStoreReady`, `OvfFrame`, the shared single-port steps, and the active-pop
body live in `GlobalRehash.OverflowOps` (publicly re-exported here). All three operations run under
the weak word-fit bounds `U ≤ 2 ^ w` and (for push and pop) `V ≤ 2 ^ w`, require no
`RootSubtreeRep` or `TreeMemRep`, and leave `.cfg`, `.rootPref`, `.bridgeSeed`, and `.rKeys`
untouched verbatim.

## Main definitions

* `initBridgeOvf`, `InitBridgeOvfPre`, `pushBridgeOvf`, `PushBridgeOvfPre`,
  `popBridgeOvfIfRoom`, `PopBridgeOvfPre`: zero-initialization, push, and room-guarded pop
  `Store.Prog physSig` clients and their non-exposed realization safety domains.

## Main results

* `realizes_initBridgeOvf`, `realizes_pushBridgeOvf`, `realizes_popBridgeOvfIfRoom`: uniform
  width-blind `Store.Realizes physSig .exact` certificates with zero residual local work.
* `initBridgeOvf_storeTriple`, `pushBridgeOvf_storeTriple`, `popBridgeOvfIfRoom_storeTriple`:
  canonical precondition discharge and framed `Store.StoreTriple` specifications with budgets
  `4 * P.numNodes 1`, `46 * P.rootSlabSize + 56`, and `36 * P.rootSlabSize + 18`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace.Store.StoreTriple (bind_eq_only onPort_step)
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open BitPackedArray Bitstream Layout Ops RootPool RootStorage SeedSampleBase
open SubtreeSample SubtreeSpace
open scoped BigOperators

/-! ## Section 1: Local Single-Port Steps and Multi-Port `Store.Prog physSig` Clients -/

private def ovfInitCntProg (e : OvfEnv) : Memory.Prog Unit := do
  let _ ← zeroBucketLoopProg ((⟨e.fe.w, 0, 0, e.fe.ptrBits, e.fe.numRoots⟩, 0), e.fe.numRoots)
  pure ()

private def OvfInitCntPre (w : ℕ) (e : OvfEnv) (s : Memory.State) : Prop :=
  ZeroBucketLoopPre w ((⟨e.fe.w, 0, 0, e.fe.ptrBits, e.fe.numRoots⟩, 0), e.fe.numRoots) s

private theorem realizesBounded_ovfInitCnt :
    RealizesBounded .exact ovfInitCntProg encode encode OvfInitCntPre (fun _ _ => 0) := by
  realize [realizesBounded_zeroBucketLoop]
  exact h

private def ovfWriteSlotProg : OvfPushArgs × ℕ → Memory.Prog Unit
  | (a, c) => writeBitsAtGenProg (ovfSlotAcc a.env a.u1 c, a.z)

private def OvfWriteSlotPre (w : ℕ) : OvfPushArgs × ℕ → Memory.State → Prop
  | (a, c), s => OvfSlotOk w a.env a.u1 c s

private theorem realizesBounded_ovfWriteSlot :
    RealizesBounded .exact ovfWriteSlotProg encode encode OvfWriteSlotPre (fun _ _ => 0) := by
  realize [realizesBounded_writeBitsAtGen]
  all_goals
    rcases d with ⟨a, c⟩
    obtain ⟨_, _, _, _, _, hpre⟩ := h
    first
      | exact hpre
      | dsimp only [Fits] at *
        omega

private def ovfReadCntProg (a : OvfPopArgs) : Memory.Prog ℕ :=
  readBitsAtGenProg (ovfCntAcc a.env a.u1)

private def OvfReadCntPre (w : ℕ) (a : OvfPopArgs) (s : Memory.State) : Prop :=
  Fits w (a.u1 * a.env.fe.ptrBits) ∧ BitAccessPre w (ovfCntAcc a.env a.u1) s

private theorem realizesBounded_ovfReadCnt :
    RealizesBounded .exact ovfReadCntProg encode encode OvfReadCntPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen]
  all_goals
    obtain ⟨h1, h2⟩ := h
    first | exact h1 | exact h2

private def ovfReadRootCntProg (a : OvfPopArgs) : Memory.Prog ℕ :=
  readRootHdrGenProg (a.env.fe, 2 * a.u1)

private def OvfReadRootCntPre (w : ℕ) (a : OvfPopArgs) (s : Memory.State) : Prop :=
  Fits w (2 * a.u1) ∧ Fits w 2 ∧ ReadRootHdrPre w (a.env.fe, 2 * a.u1) s

private theorem realizesBounded_ovfReadRootCnt :
    RealizesBounded .exact ovfReadRootCntProg encode encode OvfReadRootCntPre (fun _ _ => 0) := by
  realize [realizesBounded_readRootHdrGen]
  all_goals
    obtain ⟨_, _, hpre⟩ := h
    first
      | exact hpre
      | dsimp only [Fits] at *
        omega

private theorem ovfCanWrite_core : (physSig .core).canWrite = true := rfl
private theorem ovfCanWrite_cnt : (physSig .overflowCnt).canWrite = true := rfl
private theorem ovfCanWrite_slots : (physSig .overflowSlots).canWrite = true := rfl

private abbrev ovfMem (b : Cslib.WordRAM.AddressSpace) : Memory.State := ⟨b.mem, b.frontier⟩

private abbrev ovfRes {α : Type} (s : AddressSpaceStore PhysPort) (p : Store.Prog physSig α) : α :=
  (Store.spec physSig 0).clientResult s p

private abbrev ovfNext {α : Type} (s : AddressSpaceStore PhysPort)
    (p : Store.Prog physSig α) : AddressSpaceStore PhysPort :=
  (Store.spec physSig 0).clientState s p

/-- Zero-initialize all `e.fe.numRoots` packed `e.fe.ptrBits`-bit overflow counters on
`PhysPort.overflowCnt`. -/
def initBridgeOvf (e : OvfEnv) : Store.Prog physSig Unit :=
  Store.onPort .overflowCnt ovfCanWrite_cnt (ovfInitCntProg e)

/-- Non-exposed safety domain for `initBridgeOvf`, discharged by `initBridgeOvf_storeTriple`. -/
def InitBridgeOvfPre (w : ℕ) (e : OvfEnv) (s : AddressSpaceStore PhysPort) : Prop :=
  OvfOnPortOk w .overflowCnt s (ovfInitCntProg e) (OvfInitCntPre w e (ovfMem (s .overflowCnt)))

/-- Uniform width-blind `Store.Realizes physSig .exact` certificate (`work = 0`) for
`initBridgeOvf`. -/
theorem realizes_initBridgeOvf :
    Store.Realizes physSig .exact initBridgeOvf encode encode
      InitBridgeOvfPre (fun _ _ => 0) :=
  Store.Realizes.of_realizesBounded (σ := physSig) PhysPort.overflowCnt ovfCanWrite_cnt
    realizesBounded_ovfInitCnt

/-- Push packed primitive identifier `a.z` and value `a.val` onto root `a.u1`'s overflow stack:
increment counter `a.u1` on `PhysPort.overflowCnt`, write `a.z` to `PhysPort.overflowSlots`, and
append `a.val` to `RootPool` bucket `numRoots + a.u1` on `PhysPort.core`. -/
def pushBridgeOvf (a : OvfPushArgs) : Store.Prog physSig Unit := do
  let c ← Store.onPort .overflowCnt ovfCanWrite_cnt (ovfIncCntProg a)
  Store.onPort .overflowSlots ovfCanWrite_slots (ovfWriteSlotProg (a, c))
  Store.onPort .core ovfCanWrite_core (ovfPoolPushProg (a, c))

/-- Non-exposed safety domain for `pushBridgeOvf`, discharged by `pushBridgeOvf_storeTriple`. -/
def PushBridgeOvfPre (w : ℕ) (a : OvfPushArgs) (s : AddressSpaceStore PhysPort) : Prop :=
  let p₁ := Store.onPort .overflowCnt ovfCanWrite_cnt (ovfIncCntProg a)
  let c := ovfRes s p₁
  let s₁ := ovfNext s p₁
  let s₂ := ovfNext s₁ (Store.onPort .overflowSlots ovfCanWrite_slots (ovfWriteSlotProg (a, c)))
  OvfOnPortOk w .overflowCnt s (ovfIncCntProg a) (OvfIncCntPre w a (ovfMem (s .overflowCnt))) ∧
  OvfOnPortOk w .overflowSlots s₁ (ovfWriteSlotProg (a, c))
    (OvfWriteSlotPre w (a, c) (ovfMem (s₁ .overflowSlots))) ∧
  OvfOnPortOk w .core s₂ (ovfPoolPushProg (a, c))
    (OvfPoolPushPre w (a, c) (ovfMem (s₂ .core)))

/-- Uniform width-blind `Store.Realizes physSig .exact` certificate (`work = 0`) for
`pushBridgeOvf`. -/
theorem realizes_pushBridgeOvf :
    Store.Realizes physSig .exact pushBridgeOvf encode encode
      PushBridgeOvfPre (fun _ _ => 0) := by
  realize [realizesBounded_ovfIncCnt, realizesBounded_ovfWriteSlot, realizesBounded_ovfPoolPush]

/-- Pop and unpack the top entry of root `a.u1`'s overflow stack when its count is positive and
root `a.u1`'s active table count `readRootCount` is strictly below `a.env.fe.tableCap1`; otherwise
return `⟨0, 0, 0, 0⟩` without modifying the store. -/
def popBridgeOvfIfRoom (a : OvfPopArgs) : Store.Prog physSig OvfPopOut := do
  let c ← Store.onPort .overflowCnt ovfCanWrite_cnt (ovfReadCntProg a)
  let rc ← Store.onPort .core ovfCanWrite_core (ovfReadRootCntProg a)
  if 0 < c then
    if rc < a.env.fe.tableCap1 then
      Store.onPort .overflowCnt ovfCanWrite_cnt (ovfDecCntProg (a, c))
      let xy ← Store.onPort .overflowSlots ovfCanWrite_slots (ovfReadSlotProg (a, c))
      let val ← Store.onPort .core ovfCanWrite_core (ovfPoolPopProg (a, c))
      pure ⟨1, xy.1, xy.2, val⟩
    else
      pure ⟨0, 0, 0, 0⟩
  else
    pure ⟨0, 0, 0, 0⟩

/-- Non-exposed safety domain for `popBridgeOvfIfRoom`, discharged by
`popBridgeOvfIfRoom_storeTriple`. -/
def PopBridgeOvfPre (w : ℕ) (a : OvfPopArgs) (s : AddressSpaceStore PhysPort) : Prop :=
  let p₁ := Store.onPort .overflowCnt ovfCanWrite_cnt (ovfReadCntProg a)
  let c := ovfRes s p₁
  let s₁ := ovfNext s p₁
  let p₂ := Store.onPort .core ovfCanWrite_core (ovfReadRootCntProg a)
  let rc := ovfRes s₁ p₂
  let s₂ := ovfNext s₁ p₂
  OvfOnPortOk w .overflowCnt s (ovfReadCntProg a) (OvfReadCntPre w a (ovfMem (s .overflowCnt))) ∧
  OvfOnPortOk w .core s₁ (ovfReadRootCntProg a) (OvfReadRootCntPre w a (ovfMem (s₁ .core))) ∧
  if 0 < c then
    if rc < a.env.fe.tableCap1 then
      let s₃ := ovfNext s₂ (Store.onPort .overflowCnt ovfCanWrite_cnt (ovfDecCntProg (a, c)))
      let s₄ := ovfNext s₃ (Store.onPort .overflowSlots ovfCanWrite_slots (ovfReadSlotProg (a, c)))
      OvfOnPortOk w .overflowCnt s₂ (ovfDecCntProg (a, c))
        (OvfDecCntPre w (a, c) (ovfMem (s₂ .overflowCnt))) ∧
      OvfOnPortOk w .overflowSlots s₃ (ovfReadSlotProg (a, c))
        (OvfReadSlotPre w (a, c) (ovfMem (s₃ .overflowSlots))) ∧
      OvfOnPortOk w .core s₄ (ovfPoolPopProg (a, c))
        (OvfPoolPopPre w (a, c) (ovfMem (s₄ .core))) ∧
      Fits w 1
    else True
  else True

/-- Uniform width-blind `Store.Realizes physSig .exact` certificate (`work = 0`) for
`popBridgeOvfIfRoom`. -/
theorem realizes_popBridgeOvfIfRoom :
    Store.Realizes physSig .exact popBridgeOvfIfRoom encode encode
      PopBridgeOvfPre (fun _ _ => 0) := by
  realize [realizesBounded_ovfReadCnt, realizesBounded_ovfReadRootCnt,
    realizesBounded_ovfDecCnt, realizesBounded_ovfReadSlot, realizesBounded_ovfPoolPop]
  all_goals
    simp only [PopBridgeOvfPre, OvfOnPortOk, ovfMem, ovfRes, ovfNext] at h
    split_ifs at h <;> first | contradiction | realize_close_domain

/-! ## Section 2: Canonical `Store.StoreTriple` Specifications -/

private abbrev OvfList (P : TreeSchedule) : Type :=
  Fin (P.numNodes 1) → List (P.PrimId 1 × Fin P.valBound)

private theorem ovf_mem_core : PhysPort.core ∈ ovfPorts := Set.mem_insert _ _

private theorem ovf_mem_cnt : PhysPort.overflowCnt ∈ ovfPorts :=
  Set.mem_insert_of_mem _ (Set.mem_insert _ _)

section Specs

variable {U V n R p_min q_min p_max q_max : ℕ}

private theorem ovf_pool_iff {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (mem : ℕ → ℕ) :
    RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w 0).fe) cnts vals mem ↔
      OvfPoolAt h w cnts vals mem :=
  sharedRootPoolRep_core_iff (w := w) (fr := 0 + totalSpaceWords h w) (base := 0)
    h hU hV le_rfl cnts vals mem

private theorem ovf_pool_congr {w : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (hm : mem₁ = mem₂) (hp : OvfPoolAt h w cnts vals mem₂) :
    OvfPoolAt h w cnts vals mem₁ := by
  rw [hm]
  exact hp

/-- Canonical safety precondition and framed `Store.StoreTriple` (`cost ≤ 4 * P.numNodes 1`) for
`initBridgeOvf`. Accesses only `PhysPort.overflowCnt` and establishes `OverflowRep` with all
stacks empty from `RootPoolOverflowEmpty`. -/
theorem initBridgeOvf_storeTriple {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s : AddressSpaceStore PhysPort} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    (hU : U ≤ 2 ^ w)
    (hw_cnt : (s .overflowCnt).width = w)
    (hfr_cnt : physPortWords h w .overflowCnt ≤ (s .overflowCnt).frontier)
    (hwf_cnt : Memory.WellFormed w ⟨(s .overflowCnt).mem, (s .overflowCnt).frontier⟩)
    (hempty : RootPoolOverflowEmpty (canonicalSchedule h) cnts) :
    let P := canonicalSchedule h
    let env : OvfEnv := ⟨(canonicalTreeLayout h w 0).fe, P.delta 1⟩
    InitBridgeOvfPre w env s ∧
    Store.StoreTriple w s (initBridgeOvf env) (4 * P.numNodes 1)
      (StoreFootprint.only {.overflowCnt}) fun _ s' =>
        (∀ q : PhysPort, q ≠ .overflowCnt → s' q = s q) ∧
        Memory.WellFormed w ⟨(s' .overflowCnt).mem, (s' .overflowCnt).frontier⟩ ∧
        OverflowRep P w cnts vals (fun _ => [])
          (s' .overflowCnt).mem (s' .overflowSlots).mem := by
  intro P env
  obtain ⟨hzpre, hzft⟩ := zeroBucketLoop_spec (ovf_cnt_valid h hU hfr_cnt) hwf_cnt
  have hft : Memory.FramedTriple w (ovfMem (s .overflowCnt)) (ovfInitCntProg env)
      (4 * P.numNodes 1) (Set.Ico 0 (0 + packedWords (P.numNodes 1 * ptrBitsOf P) 1 w))
      fun _ t => t.frontier = (s .overflowCnt).frontier ∧ Memory.WellFormed w t ∧
        ∀ b < P.numNodes 1, readBitsAt 0 (0 + b * ptrBitsOf P) (ptrBitsOf P) w t.mem = 0 :=
    Memory.FramedTriple.bind_same (c₂ := 0)
      (hzft.mono le_rfl fun _ _ ⟨hfr, hwf, hz, _⟩ => Memory.FramedTriple.pure ⟨hfr, hwf, hz⟩)
  obtain ⟨hok, htr, -, -, hoth, -, -, hwf', hz⟩ :=
    onPort_step (σ := physSig) (s := s) .overflowCnt ovfCanWrite_cnt rfl
      (ovfInitCntProg env)
      (OvfInitCntPre w env) hw_cnt hwf_cnt hzpre hft (fun _ _ hq => hq.1)
  refine ⟨hok, htr.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
    fun _ s' _ ⟨_, hs'⟩ => ?_⟩
  subst s'
  exact ⟨hoth, hwf', ⟨fun _ => Nat.zero_le _,
    fun u => hempty _ (Nat.le_add_right _ _)
      ((Nat.add_lt_add_left u.isLt _).trans_eq (Nat.two_mul _).symm),
    fun u => by simpa only [Nat.zero_add, List.length_nil] using hz u.val u.isLt,
    fun _ _ hi => absurd hi (Nat.not_lt_zero _),
    fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩⟩

/-- Canonical safety precondition and framed `Store.StoreTriple`
(`cost ≤ 46 * P.rootSlabSize + 56`) for `pushBridgeOvf`, appending `(p, v)` to root `u₁`'s overflow
stack and updating `RootPool` bucket `P.numNodes 1 + u₁.val`. -/
theorem pushBridgeOvf_storeTriple {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s : AddressSpaceStore PhysPort} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {ovf : Fin ((canonicalSchedule h).numNodes 1) →
      List ((canonicalSchedule h).PrimId 1 × Fin (canonicalSchedule h).valBound)}
    (hrdy : OvfStoreReady h w s)
    (hpool : SharedRootPoolRep h w cnts vals
      (coreView h w 0 (s .core).mem .rootPoolDir)
      ((rootPoolValSpan h).get (coreView h w 0 (s .core).mem)))
    (hovf : OverflowRep (canonicalSchedule h) w cnts vals ovf
      (s .overflowCnt).mem (s .overflowSlots).mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (p : (canonicalSchedule h).PrimId 1) (v : Fin (canonicalSchedule h).valBound)
    (hroom : (ovf u₁).length < 2 * (canonicalSchedule h).delta 1)
    (hcap : (∑ u ∈ Finset.range (2 * (canonicalSchedule h).numNodes 1), cnts u) + 1 ≤
      (canonicalSchedule h).rootValPoolCap) :
    let P := canonicalSchedule h
    let a : OvfPushArgs := ⟨⟨(canonicalTreeLayout h w 0).fe, P.delta 1⟩,
      u₁.val, (prim1ToRouterRight P p).val, v.val⟩
    let c := (ovf u₁).length
    let cnts' := Function.update cnts (P.numNodes 1 + u₁.val) (c + 1)
    let vals' := Function.update vals (P.numNodes 1 + u₁.val)
      (Function.update (vals (P.numNodes 1 + u₁.val)) c v.val)
    PushBridgeOvfPre w a s ∧
    Store.StoreTriple w s (pushBridgeOvf a) (46 * P.rootSlabSize + 56)
      (StoreFootprint.only {.core, .overflowCnt, .overflowSlots}) fun _ s' =>
        OvfFrame h w s s' ∧
        SharedRootPoolRep h w cnts' vals'
          (coreView h w 0 (s' .core).mem .rootPoolDir)
          ((rootPoolValSpan h).get (coreView h w 0 (s' .core).mem)) ∧
        OverflowRep P w cnts' vals' (Function.update ovf u₁ (ovf u₁ ++ [(p, v)]))
          (s' .overflowCnt).mem (s' .overflowSlots).mem := by
  intro P a c cnts' vals'
  have hv := canonical_rootForestEnvValid (base := 0) (s := ovfMem (s .core)) h hrdy.u_le hrdy.v_le
    ((Nat.zero_add _).le.trans hrdy.core_fr)
  have hc_tc : c + 1 ≤ P.tableCap 1 := Nat.le_trans hroom (canonical_bridge_pool_params h).2
  have hc_pow : c + 1 < 2 ^ ptrBitsOf P := ovf_le_tc_lt_pow hv hc_tc
  obtain ⟨hpre₁, hft₁⟩ := ovfIncCnt_spec (m := ovfMem (s .overflowCnt))
    (z := (prim1ToRouterRight P p).val) (val := v.val) (c := c) h hrdy.u_le hrdy.cnt_wf
    hrdy.cnt_fr u₁ (hovf.cnt_read u₁)
    (hc_pow.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.ptrBits_le))
  let s₁ := ovfNext s (Store.onPort .overflowCnt ovfCanWrite_cnt (ovfIncCntProg a))
  obtain ⟨hok₁, htr₁, hw₁, hfe₁, hoth₁, -, hr₁, hm₁⟩ := onPort_step (σ := physSig) (s := s)
    .overflowCnt ovfCanWrite_cnt rfl (ovfIncCntProg a) (OvfIncCntPre w a) hrdy.cnt_width
    hrdy.cnt_wf hpre₁ hft₁ (fun _ _ hq => congrArg Memory.State.frontier hq.2)
  obtain ⟨hst_lt, hspos, hsfr, hslok⟩ :=
    ovf_slot_ok (m := ovfMem (s .overflowSlots)) h hrdy.u_le hrdy.slots_fr u₁ hroom
  have hft₂ := writeBitsAtGenProg_framedTriple (a := ovfSlotAcc a.env a.u1 c) (val := a.z)
    rfl hst_lt.le hspos hrdy.slots_wf hsfr
  let s₂ := ovfNext s₁ (Store.onPort .overflowSlots ovfCanWrite_slots (ovfWriteSlotProg (a, c)))
  obtain ⟨hok₂, htr₂, hw₂, hfe₂, hoth₂, -, hm₂⟩ :=
    onPort_step (σ := physSig) (s := s₁) .overflowSlots ovfCanWrite_slots
      (hoth₁ .overflowSlots (by decide)) (ovfWriteSlotProg (a, c)) (OvfWriteSlotPre w (a, c))
      hrdy.slots_width hrdy.slots_wf hslok hft₂ (fun _ _ hq => congrArg Memory.State.frontier hq)
  have hrep := (ovf_pool_iff h hrdy.u_le hrdy.v_le cnts vals (s .core).mem).mpr hpool
  obtain ⟨hpre₃, hft₃⟩ := ovfPoolPush_spec (z := (prim1ToRouterRight P p).val) h hv hrdy.core_wf
    hrep u₁ (hovf.cnt_eq u₁).symm hc_tc hcap (v.isLt.trans_eq (canonicalSchedule_valBound h))
  let s₃ := ovfNext s₂ (Store.onPort .core ovfCanWrite_core (ovfPoolPushProg (a, c)))
  obtain ⟨hok₃, htr₃, hw₃, hfe₃, hoth₃, hmod₃, -, hwf₃, hrep₃, hdisj₃⟩ :=
    onPort_step (σ := physSig) (s := s₂) (c := 46 * P.rootSlabSize + 46) .core
      ovfCanWrite_core ((hoth₂ .core (by decide)).trans (hoth₁ .core (by decide)))
      (ovfPoolPushProg (a, c)) (OvfPoolPushPre w (a, c)) hrdy.core_width hrdy.core_wf hpre₃ hft₃
      (fun _ _ hq => hq.1)
  refine ⟨by
    dsimp only [PushBridgeOvfPre, ovfRes, ovfNext]
    rw [hr₁]
    exact ⟨hok₁, hok₂, hok₃⟩, ?_⟩
  rw [hr₁] at htr₁
  dsimp only [pushBridgeOvf]
  refine bind_eq_only (c₂ := 46 * P.rootSlabSize + 50) ovf_mem_cnt htr₁ ?_ (by omega)
  refine bind_eq_only (c₂ := 46 * P.rootSlabSize + 46)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) htr₂ ?_ (by omega)
  refine htr₃.mono le_rfl (fun _ _ hm => by
      simp only [StoreFootprint.only, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hm ⊢
      exact Eq.mpr (congrArg (· ∈ ovfPorts) hm) ovf_mem_core) Set.Subset.rfl
    fun _ s' _ ⟨_, hs'⟩ => ?_
  rw [show s' = s₃ from hs']
  have hs₃_cnt := (hoth₃ .overflowCnt (by decide)).trans (hoth₂ .overflowCnt (by decide))
  have hs₃_sl : s₃ .overflowSlots = s₂ .overflowSlots := hoth₃ .overflowSlots (by decide)
  have hrdy' := OvfStoreReady.of_ports (s' := s₃) h hrdy.u_le hrdy.v_le rfl hw₃
    (hrdy.core_fr.trans_eq hfe₃.symm) hwf₃ hs₃_cnt hw₁ (hrdy.cnt_fr.trans_eq hfe₁.symm)
    (Eq.mpr (congrArg (Memory.WellFormed w) hm₁) (hrdy.cnt_wf.writeBitsAt hv.ptrBits_le (c + 1)))
    hs₃_sl hw₂ (hrdy.slots_fr.trans_eq hfe₂.symm)
    (Eq.mpr (congrArg (Memory.WellFormed w) hm₂) (hrdy.slots_wf.writeBitsAt hst_lt.le a.z))
  refine ⟨OvfFrame.of_pool h hrdy.core_fr hrdy'
      (fun q hc hn hs => (hoth₃ q hc).trans ((hoth₂ q hs).trans (hoth₁ q hn))) hmod₃ hdisj₃,
    (ovf_pool_iff h hrdy.u_le hrdy.v_le cnts' vals' (s₃ .core).mem).mp hrep₃, ?_⟩
  exact Eq.mpr (congrArg₂ (OverflowRep P w cnts' vals' (Function.update ovf u₁ _))
    ((congrArg Cslib.WordRAM.AddressSpace.mem hs₃_cnt).trans (congrArg Memory.State.mem hm₁))
    ((congrArg Cslib.WordRAM.AddressSpace.mem hs₃_sl).trans (congrArg Memory.State.mem hm₂)))
    (hovf.push (Nat.zero_lt_of_lt hst_lt) u₁ p v hroom hc_pow)

private theorem ovf_pop_noop {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s : AddressSpaceStore PhysPort} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {ovf : OvfList (canonicalSchedule h)} {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    (hno : ¬(0 < (ovf u₁).length ∧
      readRootCount (canonicalTreeLayout h w 0).fe (s .core).mem u₁.val <
        (canonicalSchedule h).tableCap 1)) :
    Store.StoreTriple (σ := physSig) w s (pure (⟨0, 0, 0, 0⟩ : OvfPopOut))
      (36 * (canonicalSchedule h).rootSlabSize + 14)
      (StoreFootprint.only ovfPorts) (OvfPopPost h w s cnts vals ovf u₁) :=
  (Store.StoreTriple.pure (σ := physSig) (w := w) (s := s) (a := (⟨0, 0, 0, 0⟩ : OvfPopOut))
    (F := StoreFootprint.only ovfPorts) (Q := OvfPopPost h w s cnts vals ovf u₁) (by
      dsimp only [OvfPopPost]
      rw [dite_eq_right hno]
      exact ⟨rfl, rfl⟩)).mono (Nat.zero_le _) (fun _ => Set.Subset.rfl) Set.Subset.rfl
    fun _ _ _ hq => hq

/-- Canonical safety precondition and framed `Store.StoreTriple`
(`cost ≤ 36 * P.rootSlabSize + 18`) for `popBridgeOvfIfRoom`. When root `u₁`'s overflow stack is
nonempty and `readRootCount fe (s .core).mem u₁.val < P.tableCap 1`, pops and unpacks its last
entry; otherwise returns `⟨0, 0, 0, 0⟩` and leaves the entire store equal to `s`. -/
theorem popBridgeOvfIfRoom_storeTriple {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s : AddressSpaceStore PhysPort} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {ovf : Fin ((canonicalSchedule h).numNodes 1) →
      List ((canonicalSchedule h).PrimId 1 × Fin (canonicalSchedule h).valBound)}
    (hrdy : OvfStoreReady h w s)
    (hpool : SharedRootPoolRep h w cnts vals
      (coreView h w 0 (s .core).mem .rootPoolDir)
      ((rootPoolValSpan h).get (coreView h w 0 (s .core).mem)))
    (hovf : OverflowRep (canonicalSchedule h) w cnts vals ovf
      (s .overflowCnt).mem (s .overflowSlots).mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let a : OvfPopArgs := ⟨⟨fe, P.delta 1⟩, u₁.val⟩
    let cnts' := Function.update cnts (P.numNodes 1 + u₁.val) ((ovf u₁).length - 1)
    PopBridgeOvfPre w a s ∧
    Store.StoreTriple w s (popBridgeOvfIfRoom a) (36 * P.rootSlabSize + 18)
      (StoreFootprint.only {.core, .overflowCnt, .overflowSlots}) fun out s' =>
        if hpop : 0 < (ovf u₁).length ∧ readRootCount fe (s .core).mem u₁.val < P.tableCap 1 then
          let pv := (ovf u₁).getLast (List.ne_nil_of_length_pos hpop.1)
          out = ⟨1, primXL pv.1, primXR pv.1, pv.2.val⟩ ∧
          OvfFrame h w s s' ∧
          SharedRootPoolRep h w cnts' vals
            (coreView h w 0 (s' .core).mem .rootPoolDir)
            ((rootPoolValSpan h).get (coreView h w 0 (s' .core).mem)) ∧
          OverflowRep P w cnts' vals (Function.update ovf u₁ (ovf u₁).dropLast)
            (s' .overflowCnt).mem (s' .overflowSlots).mem
        else
          out = ⟨0, 0, 0, 0⟩ ∧ s' = s := by
  intro P fe a cnts'
  have hv := canonical_rootForestEnvValid (base := 0) (s := ovfMem (s .core)) h hrdy.u_le hrdy.v_le
    ((Nat.zero_add _).le.trans hrdy.core_fr)
  obtain ⟨hw_pos, -, hcpos, hcfr, hcfit, hcpre⟩ :=
    ovf_cnt_acc_ok (m := ovfMem (s .overflowCnt)) h hrdy.u_le hrdy.cnt_fr u₁
  have hft₁ := readBitsAtGenProg_framedTriple (a := ovfCntAcc a.env a.u1) rfl hw_pos hcpos hcfr
  obtain ⟨hok₁, htr₁, hw₁, -, hoth₁, -, hr₁', hm₁⟩ := onPort_step (σ := physSig) (s := s)
    .overflowCnt ovfCanWrite_cnt rfl (ovfReadCntProg a) (OvfReadCntPre w a) hrdy.cnt_width
    hrdy.cnt_wf ⟨hcfit, hcpre⟩ hft₁ (fun _ _ hq => congrArg Memory.State.frontier hq.2)
  have hr₁ : ovfRes s (Store.onPort .overflowCnt ovfCanWrite_cnt (ovfReadCntProg a)) =
      (ovf u₁).length := hr₁'.trans (hovf.cnt_read u₁)
  have hs₁ : ovfNext s (Store.onPort .overflowCnt ovfCanWrite_cnt (ovfReadCntProg a)) = s :=
    Store.store_eq_of_port (t := .overflowCnt) rfl (hw₁.trans hrdy.cnt_width.symm) hoth₁ hm₁
  have h2u : 2 * u₁.val < 2 * fe.numRoots := Nat.mul_lt_mul_of_pos_left u₁.isLt Nat.two_pos
  obtain ⟨h2N, h2⟩ := ovf_two_mul_numRoots_lt hv
  obtain ⟨hok₂, htr₂, hw₂, -, hoth₂, -, hr₂', hm₂⟩ :=
    onPort_step (σ := physSig) (s := s) .core ovfCanWrite_core rfl
      (ovfReadRootCntProg a) (OvfReadRootCntPre w a) hrdy.core_width hrdy.core_wf
      ⟨h2u.trans h2N, h2, ⟨layoutTotalBits h, V, hv, h2u⟩⟩
      (readRootHdr_framedTriple hv h2u) (fun _ _ hq => congrArg Memory.State.frontier hq.2)
  have hr₂ : ovfRes s (Store.onPort .core ovfCanWrite_core (ovfReadRootCntProg a)) =
      readRootCount fe (s .core).mem u₁.val := hr₂'
  have hs₂ : ovfNext s (Store.onPort .core ovfCanWrite_core (ovfReadRootCntProg a)) = s :=
    Store.store_eq_of_port (t := .core) rfl (hw₂.trans hrdy.core_width.symm) hoth₂ hm₂
  refine ⟨?_, ?_⟩
  · dsimp only [PopBridgeOvfPre]
    rw [hs₁, hr₁, hs₂, hr₂]
    refine ⟨hok₁, hok₂, ?_⟩
    by_cases hc : 0 < (ovf u₁).length
    · rw [ite_eq_left hc]
      by_cases hrc : readRootCount fe (s .core).mem u₁.val < a.env.fe.tableCap1
      · rw [ite_eq_left hrc]
        dsimp only [ovfNext, ovfMem]
        exact (ovfPopActive_spec h hrdy hpool hovf u₁ hc hrc).1
      · rw [ite_eq_right hrc]
        trivial
    · rw [ite_eq_right hc]
      trivial
  · dsimp only [ovfRes, ovfNext] at hr₁ hs₁ hr₂ hs₂
    rw [hr₁, hs₁] at htr₁
    rw [hr₂, hs₂] at htr₂
    dsimp only [popBridgeOvfIfRoom]
    refine bind_eq_only (c₂ := 36 * P.rootSlabSize + 16) ovf_mem_cnt htr₁ ?_ (by omega)
    refine bind_eq_only (c₂ := 36 * P.rootSlabSize + 14) ovf_mem_core htr₂ ?_ (by omega)
    change Store.StoreTriple (σ := physSig) w s
      (if 0 < (ovf u₁).length then
        if readRootCount fe (s .core).mem u₁.val < a.env.fe.tableCap1 then
          ovfPopActiveProg a (ovf u₁).length
        else pure ⟨0, 0, 0, 0⟩
      else pure ⟨0, 0, 0, 0⟩)
      (36 * P.rootSlabSize + 14) (StoreFootprint.only ovfPorts) (OvfPopPost h w s cnts vals ovf u₁)
    by_cases hc : 0 < (ovf u₁).length
    · rw [ite_eq_left hc]
      by_cases hrc : readRootCount fe (s .core).mem u₁.val < a.env.fe.tableCap1
      · rw [ite_eq_left hrc]
        exact (ovfPopActive_spec h hrdy hpool hovf u₁ hc hrc).2
      · rw [ite_eq_right hrc]
        exact ovf_pop_noop h fun hp => hrc hp.2
    · rw [ite_eq_right hc]
      exact ovf_pop_noop h fun hp => hc hp.1

/-! ## Section 3: Closed Non-Vacuity Witnesses -/

attribute [local irreducible] initBridgeOvf pushBridgeOvf popBridgeOvfIfRoom

private def ovfSetCore (s : AddressSpaceStore PhysPort) (b : Cslib.WordRAM.AddressSpace) :
    AddressSpaceStore PhysPort
  | .core => b
  | q => s q

private theorem ovf_witness_geom (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    1 ≤ P.delta 1 ∧ 1 ≤ P.rootValPoolCap ∧ 3 ≤ P.numNodes 1 := by
  intro P
  have hd1 : 1 ≤ P.delta 1 := delta_pos_of_le_depth h (Nat.one_le_of_lt P.two_le_depth)
  have hwm : 2 * workMaxSubtreeItems P ≤ P.numNodes 1 :=
    SubtreeHarvest.canonical_two_mul_workMax_le_numNodes_one h
  dsimp only [workMaxSubtreeItems] at hwm
  exact ⟨hd1, (canonical_root_caps_pos h).2, by omega⟩

private theorem ovf_witness_init {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    ∃ (s₁ : AddressSpaceStore PhysPort) (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ),
      OvfStoreReady h w s₁ ∧ OvfPoolAt h w cnts vals (s₁ .core).mem ∧
      OverflowRep P w cnts vals (fun _ => []) (s₁ .overflowCnt).mem (s₁ .overflowSlots).mem ∧
      (∀ u : Fin (P.numNodes 1), readRootCount fe (s₁ .core).mem u.val = 0) ∧
      (∑ u ∈ Finset.range (2 * P.numNodes 1), cnts u) = 0 := by
  intro P fe
  have hfs := (fits_fullSpaceWords (w := w) h hU hV).2
  have hcw_fit : Fits w (coreWords h w) :=
    (physPrefixLens_le_fullSpaceWords h w ⟨1, by decide⟩).trans_lt hfs
  have hcnt_fit : Fits w (physPortWords h w .overflowCnt) :=
    (physPrefixLens_le_fullSpaceWords h w ⟨4, by decide⟩).trans_lt hfs
  have hsl_fit : Fits w (physPortWords h w .overflowSlots) :=
    (physPrefixLens_le_fullSpaceWords h w ⟨5, by decide⟩).trans_lt hfs
  have hsp_le : totalSpaceWords h w ≤ coreWords h w := by
    dsimp only [coreWords]
    omega
  let m₀ : Memory.State := ⟨fun _ => 0, coreWords h w⟩
  have hv₀ := canonical_rootForestEnvValid (base := 0) (s := m₀) h hU hV
    ((Nat.zero_add _).le.trans hsp_le)
  have hwf₀ : Memory.WellFormed w m₀ := ⟨hcw_fit, fun _ => fits_zero w⟩
  obtain ⟨r_i, m_i, -, -, -, -, hq_i⟩ :=
    (rootInitAllGenProg_framedTriple (h := h) hv₀ hwf₀ rfl).exists_eq
  cases r_i
  obtain ⟨hwf_i, -, -, hrep_i, -⟩ := hq_i
  have hrc0 (u : Fin (P.numNodes 1)) : readRootCount fe m_i.mem u.val = 0 :=
    (hrep_i.count_eq_card_dom u).trans
      ((congrArg Finset.card (StorageTable.dom_empty (I := P.idBits 1) (m := P.tableCap 1)
        (P.quotUniv_pos 1) P.val_pos)).trans Finset.card_empty)
  obtain ⟨vals₀, hcore₀, -⟩ := hrep_i
  have hcnt0 (u : ℕ) : rootCountsOf fe m_i.mem u = 0 := by
    by_cases hu : u < fe.numRoots
    · rw [rootCountsOf, ite_eq_left hu]
      exact hrc0 ⟨u, hu⟩
    · rw [rootCountsOf, ite_eq_right hu]
  let s₀ : AddressSpaceStore PhysPort :=
    ovfSetCore (fun q => ⟨w, physPortWords h w q, fun _ => 0⟩) ⟨w, coreWords h w, m_i.mem⟩
  obtain ⟨-, htr₁⟩ := initBridgeOvf_storeTriple (s := s₀) (cnts := rootCountsOf fe m_i.mem)
    (vals := vals₀) h hU rfl le_rfl ⟨hcnt_fit, fun _ => fits_zero w⟩ (fun u _ _ => hcnt0 u)
  obtain ⟨-, s₁, hms₁, hoth₁, hwf₁, hovf₁⟩ := htr₁.exists_post
  have hco : s₁ .core = ⟨w, coreWords h w, m_i.mem⟩ := hoth₁ .core (by decide)
  have hco_mem : (s₁ .core).mem = m_i.mem := congrArg Cslib.WordRAM.AddressSpace.mem hco
  have hsl : s₁ .overflowSlots = ⟨w, physPortWords h w .overflowSlots, fun _ => 0⟩ :=
    hoth₁ .overflowSlots (by decide)
  have hpool₀ : OvfPoolAt h w (rootCountsOf fe m_i.mem) vals₀ m_i.mem :=
    (ovf_pool_iff h hU hV (rootCountsOf fe m_i.mem) vals₀ m_i.mem).mp hcore₀.pool
  refine ⟨s₁, rootCountsOf fe m_i.mem, vals₀,
    OvfStoreReady.of_ports (s' := s₁) h hU hV hco rfl hsp_le ⟨hcw_fit, hwf_i.mem_fits⟩
      rfl (hms₁.width_eq .overflowCnt)
      (hms₁.frontier_eq .overflowCnt (Set.notMem_empty PhysPort.overflowCnt)).symm.le hwf₁
      hsl rfl le_rfl ⟨hsl_fit, fun _ => fits_zero w⟩,
    ovf_pool_congr hco_mem hpool₀, hovf₁, ?_, Finset.sum_eq_zero fun u _ => hcnt0 u⟩
  intro u
  rw [hco_mem]
  exact hrc0 u

private theorem ovf_witness_nopop {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s : AddressSpaceStore PhysPort} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {ovf : OvfList (canonicalSchedule h)} (hrdy : OvfStoreReady h w s)
    (hpool : OvfPoolAt h w cnts vals (s .core).mem)
    (hovf : OverflowRep (canonicalSchedule h) w cnts vals ovf
      (s .overflowCnt).mem (s .overflowSlots).mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (hno : ¬(0 < (ovf u₁).length ∧
      readRootCount (canonicalTreeLayout h w 0).fe (s .core).mem u₁.val <
        (canonicalSchedule h).tableCap 1)) :
    let a : OvfPopArgs := ⟨⟨(canonicalTreeLayout h w 0).fe, (canonicalSchedule h).delta 1⟩, u₁.val⟩
    (Store.spec physSig w).clientResult s (popBridgeOvfIfRoom a) = ⟨0, 0, 0, 0⟩ ∧
    (Store.spec physSig w).clientState s (popBridgeOvfIfRoom a) = s := by
  obtain ⟨-, htr⟩ := popBridgeOvfIfRoom_storeTriple (s := s) h hrdy hpool hovf u₁
  obtain ⟨-, -, -, hq⟩ := Store.storeTriple_iff.mp htr
  rwa [dite_eq_right hno] at hq

private theorem ovf_witness_push {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    P.idBits 1 + Nat.clog 2 (P.quotUniv 1) < w ∧
    ∃ (hN3 : 3 ≤ P.numNodes 1) (s₂ : AddressSpaceStore PhysPort) (cnts₂ : ℕ → ℕ)
      (vals₂ : ℕ → ℕ → ℕ) (ovf₂ : OvfList P) (p : P.PrimId 1) (v : Fin P.valBound),
      OvfStoreReady h w s₂ ∧ OvfPoolAt h w cnts₂ vals₂ (s₂ .core).mem ∧
      OverflowRep P w cnts₂ vals₂ ovf₂ (s₂ .overflowCnt).mem (s₂ .overflowSlots).mem ∧
      ovf₂ ⟨1, by omega⟩ = [(p, v)] ∧
      primXL p = 1 ∧ primXR p = P.quotOne - 1 ∧ v.val = P.valBound - 1 ∧
      readRootCount fe (s₂ .core).mem 1 < P.tableCap 1 := by
  intro P fe
  obtain ⟨hd1, hpc, hN3⟩ : 1 ≤ P.delta 1 ∧ 1 ≤ P.rootValPoolCap ∧ 3 ≤ P.numNodes 1 :=
    ovf_witness_geom h
  obtain ⟨s₁, cnts₀, vals₀, hrdy₁, hpool₁, hovf₁, hrc₁, hsum₀⟩ := ovf_witness_init h hU hV
  have hv₁ := canonical_rootForestEnvValid (base := 0) (s := ovfMem (s₁ .core)) h hU hV
    ((Nat.zero_add _).le.trans hrdy₁.core_fr)
  let u₁ : Fin (P.numNodes 1) := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hN3⟩
  have hroom : 0 < 2 * P.delta 1 := by omega
  obtain ⟨hst_lt, -⟩ := ovf_slot_ok (m := ovfMem (s₁ .overflowSlots)) h hU hrdy₁.slots_fr
    u₁ hroom
  let p : P.PrimId 1 :=
    (⟨1, lt_of_lt_of_le Nat.one_lt_two (Nat.pow_le_pow_right Nat.two_pos hv₁.fpBits_pos)⟩,
      ⟨P.quotOne - 1, Nat.sub_lt P.quotOne_pos Nat.one_pos⟩)
  let v : Fin P.valBound := ⟨P.valBound - 1, Nat.sub_lt P.val_pos Nat.one_pos⟩
  obtain ⟨-, htr₂⟩ := pushBridgeOvf_storeTriple h hrdy₁ hpool₁ hovf₁ u₁ p v hroom
    ((congrArg (· + 1) hsum₀).le.trans hpc)
  obtain ⟨-, s₂, -, hfrm₂, hpool₂, hovf₂⟩ := htr₂.exists_post
  obtain ⟨-, hhdr₂, -, -⟩ := pool_write_frame (fe := fe) rfl fun o wd _ hh =>
    hfrm₂.core_pre_eq o wd hh
  have hrc₂ : readRootCount fe (s₂ .core).mem 1 < P.tableCap 1 :=
    ((hhdr₂ u₁.val u₁.isLt).1.trans (hrc₁ u₁)).le.trans_lt
      (hroom.trans_le (canonical_bridge_pool_params h).2)
  exact ⟨hst_lt, hN3, s₂, _, _, Function.update (fun _ => []) u₁ [(p, v)], p, v,
    hfrm₂.ready, hpool₂, hovf₂, Function.update_self u₁ _ _, rfl, rfl, rfl, hrc₂⟩

private abbrev OvfFullWitnessOk (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : Prop :=
  let P := canonicalSchedule h
  let a : OvfPopArgs := ⟨⟨(canonicalTreeLayout h w 0).fe, P.delta 1⟩, 1⟩
  ∃ (hN3 : 3 ≤ P.numNodes 1) (s₂ s_f : AddressSpaceStore PhysPort) (cnts₂ : ℕ → ℕ)
    (vals₂ : ℕ → ℕ → ℕ) (ovf₂ : OvfList P),
    0 < (ovf₂ ⟨1, by omega⟩).length ∧
    OverflowRep P w cnts₂ vals₂ ovf₂ (s₂ .overflowCnt).mem (s₂ .overflowSlots).mem ∧
    OvfStoreReady h w s_f ∧
    readRootCount (canonicalTreeLayout h w 0).fe (s_f .core).mem 1 = P.tableCap 1 ∧
    s_f .overflowCnt = s₂ .overflowCnt ∧ s_f .overflowSlots = s₂ .overflowSlots ∧
    (Store.spec physSig w).clientResult s_f (popBridgeOvfIfRoom a) = ⟨0, 0, 0, 0⟩ ∧
    (Store.spec physSig w).clientState s_f (popBridgeOvfIfRoom a) = s_f

private theorem ovf_witness_full_root {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) : OvfFullWitnessOk h w := by
  let P := canonicalSchedule h
  let fe := (canonicalTreeLayout h w 0).fe
  obtain ⟨-, hN3, s₂, cnts₂, vals₂, ovf₂, p, v, hrdy, hpool, hovf, hu, -, -, -, -⟩ :=
    ovf_witness_push h hU hV
  let u₁ : Fin (P.numNodes 1) := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hN3⟩
  have hv := canonical_rootForestEnvValid (base := 0) (s := ovfMem (s₂ .core)) h hU hV
    ((Nat.zero_add _).le.trans hrdy.core_fr)
  have htc_pow : P.tableCap 1 < 2 ^ fe.ptrBits := ovf_le_tc_lt_pow hv le_rfl
  obtain ⟨r_f, m_f, -, -, -, -, hq_f⟩ :=
    (writeRootHdr_framedTriple (v := P.tableCap 1) hv hrdy.core_wf
      (Nat.mul_lt_mul_of_pos_left u₁.isLt Nat.two_pos) htc_pow).exists_eq
  cases r_f
  obtain ⟨hwf_f, -, hcnt_f, -, hdis_f⟩ := hq_f
  obtain ⟨-, -, hpf, -⟩ :=
    hdr_write_frame (V := V) (fe := fe) rfl fun o wd hl => hdis_f o wd (.inr hl)
  let s_f : AddressSpaceStore PhysPort := ovfSetCore s₂ ⟨w, (s₂ .core).frontier, m_f.mem⟩
  have hrep := (ovf_pool_iff h hU hV cnts₂ vals₂ (s₂ .core).mem).mpr hpool
  have hpool_f : OvfPoolAt h w cnts₂ vals₂ (s_f .core).mem :=
    ovf_pool_congr (rfl : (s_f .core).mem = m_f.mem)
      ((ovf_pool_iff h hU hV cnts₂ vals₂ m_f.mem).mp (hpf cnts₂ vals₂ hrep))
  have hrdy_f : OvfStoreReady h w s_f :=
    ⟨hU, hV, rfl, hrdy.core_fr, ⟨hrdy.core_wf.frontier_fits, hwf_f.mem_fits⟩,
      hrdy.cnt_width, hrdy.cnt_fr, hrdy.cnt_wf, hrdy.slots_width, hrdy.slots_fr, hrdy.slots_wf⟩
  have hrc_f : readRootCount fe (s_f .core).mem u₁.val = P.tableCap 1 := hcnt_f
  exact ⟨hN3, s₂, s_f, cnts₂, vals₂, ovf₂,
    Nat.zero_lt_one.trans_eq (congrArg List.length hu).symm, hovf, hrdy_f, hrc_f, rfl, rfl,
    ovf_witness_nopop (s := s_f) h hrdy_f hpool_f hovf u₁
      (fun hp => Nat.ne_of_lt hp.2 hrc_f)⟩

private abbrev OvfPopWitnessOk (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : Prop :=
  let P := canonicalSchedule h
  let a : OvfPopArgs := ⟨⟨(canonicalTreeLayout h w 0).fe, P.delta 1⟩, 1⟩
  P.idBits 1 + Nat.clog 2 (P.quotUniv 1) < w ∧ 3 ≤ P.numNodes 1 ∧
  (poolOnlyFp h).bits .hdr = ∅ ∧ (poolOnlyFp h).bits .tabs = ∅ ∧
  (poolOnlyFp h).bits .altSeeds = ∅ ∧ (poolOnlyFp h).bits .bridgeSeed = ∅ ∧
  ∃ (s₂ s₃ : AddressSpaceStore PhysPort) (cnts' : ℕ → ℕ) (vals' : ℕ → ℕ → ℕ) (ovf₂ : OvfList P),
    cnts' 0 = 1 ∧
    OverflowRep P w cnts' vals' ovf₂ (s₂ .overflowCnt).mem (s₂ .overflowSlots).mem ∧
    (Store.spec physSig w).clientResult s₂ (popBridgeOvfIfRoom a) =
      ⟨1, 1, P.quotOne - 1, P.valBound - 1⟩ ∧
    (Store.spec physSig w).clientState s₂ (popBridgeOvfIfRoom a) = s₃ ∧
    (Store.spec physSig w).clientResult s₃ (popBridgeOvfIfRoom a) = ⟨0, 0, 0, 0⟩ ∧
    (Store.spec physSig w).clientState s₃ (popBridgeOvfIfRoom a) = s₃

private theorem ovf_witness_pop_run {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) : OvfPopWitnessOk h w := by
  let P := canonicalSchedule h
  let fe := (canonicalTreeLayout h w 0).fe
  obtain ⟨hst_lt, hN3, s₂, cnts₂, vals₂, ovf₂, p, v, hrdy₂, hpool₂, hovf₂,
    hovf₂_u, hxL, hxR, hv_eq, hrc₂⟩ := ovf_witness_push h hU hV
  let u₁ : Fin (P.numNodes 1) := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hN3⟩
  have hne0 (u : Fin (P.numNodes 1)) : P.numNodes 1 + u.val ≠ 0 :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (P.numNodes_pos 1) (Nat.le_add_right _ _))
  have hovf_c := hovf₂.congr_pool (cnts' := Function.update cnts₂ 0 1)
    (vals' := Function.update vals₂ 0 (fun _ => 1))
    (fun u => Function.update_of_ne (hne0 u) 1 cnts₂)
    (fun u i _ => congrFun (Function.update_of_ne (hne0 u) (fun _ => 1) vals₂) i)
  have hc₂ : 0 < (ovf₂ u₁).length :=
    Nat.zero_lt_one.trans_eq (congrArg List.length hovf₂_u).symm
  obtain ⟨-, htr₃⟩ := popBridgeOvfIfRoom_storeTriple (s := s₂) h hrdy₂ hpool₂ hovf₂ u₁
  let s₃ := (Store.spec physSig w).clientState s₂ (popBridgeOvfIfRoom ⟨⟨fe, P.delta 1⟩, 1⟩)
  obtain ⟨-, -, -, hq₃⟩ := Store.storeTriple_iff.mp htr₃
  have hpop : 0 < (ovf₂ u₁).length ∧
      readRootCount (canonicalTreeLayout h w 0).fe (s₂ .core).mem u₁.val <
        (canonicalSchedule h).tableCap 1 := ⟨hc₂, hrc₂⟩
  rw [dite_eq_left hpop] at hq₃
  obtain ⟨hout₃, hfrm₃, hpool₃, hovf₃⟩ := hq₃
  have hovf₂_u' : ovf₂ u₁ = [(p, v)] := hovf₂_u
  have hlast : (ovf₂ u₁).getLast (List.ne_nil_of_length_pos hpop.1) = (p, v) := by
    simp only [hovf₂_u', List.getLast_singleton]
  rw [hlast] at hout₃
  dsimp only at hout₃
  rw [hxL, hxR, hv_eq] at hout₃
  have hovf₃_u : Function.update ovf₂ u₁ (ovf₂ u₁).dropLast u₁ = [] := by
    rw [Function.update_self, hovf₂_u', List.dropLast_singleton]
  obtain ⟨hr₄, hs₄⟩ := ovf_witness_nopop (s := s₃) h hfrm₃.ready hpool₃ hovf₃ u₁
    (fun hp => Nat.not_lt_zero _ (hp.1.trans_eq (congrArg List.length hovf₃_u)))
  exact ⟨hst_lt, hN3, rfl, rfl, rfl, rfl, s₂, s₃,
    Function.update cnts₂ 0 1, Function.update vals₂ 0 (fun _ => 1), ovf₂,
    Function.update_self 0 1 cnts₂, hovf_c, hout₃, rfl, hr₄, hs₄⟩

end Specs

private abbrev OvfBlindOf {k l : ℕ} {δ α : Type} (p : δ → Store.Prog physSig α)
    (inp : δ ↪ (Fin k → ℕ)) (out : α ↪ (Fin l → ℕ))
    (sf : ℕ → δ → AddressSpaceStore PhysPort → Prop) : Prop :=
  ∃ (ns C : ℕ)
    (emit : ∀ {r : ℕ}, (Fin k → Fin r) → (Fin (l + ns + 1) → Fin r) →
      Cslib.WordRAM.AddressSpace.Code physSig .exact r),
    Store.Realizes.Spec physSig .exact p inp out sf (fun _ _ => 0) ns C emit ∧
    ¬(emit (r := k + (l + ns + 1)) (Fin.castAdd (l + ns + 1))
      (fun j => ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩)).ReadsWidth

/-- Closed boundary witnesses exercising `initBridgeOvf`, `pushBridgeOvf`, `OverflowRep.congr_pool`,
and all three `popBridgeOvfIfRoom` branches (nonempty full-root no-pop, active pop, and empty-stack
no-pop) at `U = 2 ^ w, V = 2` (`4 ≤ depth`) and at `U = 2 ^ w - 1` (`depth = 2`, `¬Fits w (U + n)`)
for `V ∈ {1, 2 ^ w - 1, 2 ^ w}`, together with `¬ReadsWidth` on all three `Store.Realizes`
certificates. -/
private example :
    let s := thresholdLogN 1 2
    let L₂ := 2 ^ (10 * s)
    let w₂ := 2 * L₂ + 1
    let U₂ := 2 ^ w₂ - 1
    let n₂ := 2 ^ L₂
    let R₂ := 2 ^ (L₂ - s)
    ¬Fits w₂ (U₂ + n₂) ∧
    (∃ (L₁ : ℕ) (h : ValidRegime (2 ^ (2 * L₁)) 2 (2 ^ L₁) (2 ^ L₁) 1 1 1 1),
      4 ≤ (canonicalSchedule h).depth ∧
        OvfPopWitnessOk h (2 * L₁) ∧ OvfFullWitnessOk h (2 * L₁)) ∧
    (∃ h : ValidRegime U₂ 1 n₂ R₂ 1 1 2 1,
      (canonicalSchedule h).depth = 2 ∧ OvfPopWitnessOk h w₂ ∧ OvfFullWitnessOk h w₂) ∧
    (∃ h : ValidRegime U₂ (2 ^ w₂ - 1) n₂ R₂ 1 1 2 1,
      OvfPopWitnessOk h w₂ ∧ OvfFullWitnessOk h w₂) ∧
    (∃ h : ValidRegime U₂ (2 ^ w₂) n₂ R₂ 1 1 2 1,
      OvfPopWitnessOk h w₂ ∧ OvfFullWitnessOk h w₂) ∧
    OvfBlindOf initBridgeOvf encode encode InitBridgeOvfPre ∧
    OvfBlindOf pushBridgeOvf encode encode PushBridgeOvfPre ∧
    OvfBlindOf popBridgeOvfIfRoom encode encode PopBridgeOvfPre := by
  intro s L₂ w₂ U₂ n₂ R₂
  have hblind {k l : ℕ} {δ α : Type} {p : δ → Store.Prog physSig α}
      {inp : δ ↪ (Fin k → ℕ)} {out : α ↪ (Fin l → ℕ)}
      {sf : ℕ → δ → AddressSpaceStore PhysPort → Prop}
      (hr : Store.Realizes physSig .exact p inp out sf (fun _ _ => 0)) :
      OvfBlindOf p inp out sf := by
    obtain ⟨ns, C, emit, hsp⟩ := hr
    exact ⟨ns, C, emit, hsp,
      (hsp (Fin.castAdd (l + ns + 1)) (fun j => ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩)
        (fun i j he => Fin.ext (Nat.add_left_cancel
          (show k + i.val = k + j.val from congrArg Fin.val he)))
        (fun i j he => absurd (congrArg Fin.val he)
          (Nat.ne_of_lt ((show i.val < k from i.isLt).trans_le (Nat.le_add_right k j.val))))).1⟩
  obtain ⟨L₁, h0, hL₁, hd4⟩ := Ops.exists_validRegime_four_le_depth
  have h2_w₁ : 2 ≤ 2 ^ (2 * L₁) :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.two_pos (by omega : 1 ≤ 2 * L₁))
  have h2_w₂ : 2 ≤ 2 ^ w₂ :=
    (by decide : 2 ≤ 2 ^ 1).trans
      (Nat.pow_le_pow_right Nat.two_pos (show 1 ≤ 2 * L₂ + 1 by omega))
  obtain ⟨h1, hd2, hU1, hnf⟩ := Ops.exists_validRegime_depth_two_overflow (V := 1) le_rfl
  obtain ⟨hm, -, hUm, -⟩ :=
    Ops.exists_validRegime_depth_two_overflow (V := 2 ^ w₂ - 1) (by omega)
  obtain ⟨hw, -, hUw, -⟩ :=
    Ops.exists_validRegime_depth_two_overflow (V := 2 ^ w₂) (Nat.two_pow_pos w₂)
  exact ⟨hnf,
    ⟨L₁, h0, hd4, ovf_witness_pop_run h0 le_rfl h2_w₁, ovf_witness_full_root h0 le_rfl h2_w₁⟩,
    ⟨h1, hd2, ovf_witness_pop_run h1 hU1.le (by omega), ovf_witness_full_root h1 hU1.le (by omega)⟩,
    ⟨hm, ovf_witness_pop_run hm hUm.le (Nat.sub_le _ 1),
      ovf_witness_full_root hm hUm.le (Nat.sub_le _ 1)⟩,
    ⟨hw, ovf_witness_pop_run hw hUw.le le_rfl, ovf_witness_full_root hw hUw.le le_rfl⟩,
    hblind realizes_initBridgeOvf, hblind realizes_pushBridgeOvf,
    hblind realizes_popBridgeOvfIfRoom⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

end
