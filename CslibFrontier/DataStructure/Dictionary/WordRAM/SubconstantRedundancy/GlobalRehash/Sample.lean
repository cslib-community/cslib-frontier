/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.Scan
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Ports
import CslibFrontier.Computability.WordRAM.AddressSpace.MapPort
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.CoreStep
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Tactic.StrideOmega.Facts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Global Rehash: Two-Port Root-Seed and Bridge-Seed Las Vegas Sampling

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, global-rehash root-seed and bridge-seed sampling). Composes the unified filtered
histogram scanner `scanFilteredProg` from `GlobalRehash.Scan` with `seedSample_rejectionLoop` and
`sampleBits_rejectionLoop` into a single `3`-word, width-free (`¬ReadsWidth`) two-port `coreSig`
emitter `exists_sampleGlobalSeeds_core`:

1. **Stage 1 (`s₀'`)**: samples `P.nodeHashSeedBits 0` uniform bits into `CoreRegion.altSeeds`
   level `0` and checks `IsGoodNodeSeed 0 s₀' (primSetZero P c.S')` in `CoreRegion.bucketCnt`,
   yielding the exact `OracleComp.evalWith (P.goodSeedLaw _) (P.queryGoodOrArb 0 _ _)` law.
2. **Stage 2 (`θ`)**: samples `bridgeSeedBitsOf P` uniform bits into `CoreRegion.bridgeSeed` and
   checks `IsGoodBridgeSeed P θ Ao An` across all `2 ^ bridgeStepBits P` rounds using
   `CoreRegion.bucketCnt` (for `An` totals) and `CoreRegion.rootPref` (for per-round `An` prefixes),
   leaving `CoreRegion.altSeeds` and the `s₀'` marginal unchanged.

## Main definitions

* `globalSampleFootprint`: non-resizing `CoreRegion` footprint covering `.scratch`,
  `.altSeeds` on `[0, P.nodeHashSeedBits 0)`, `.items`, `.bucketCnt`, `.rootPref`, and
  `.bridgeSeed`.
* `GlobalSampleArgs`, `encGlobalSampleArgs`: `3`-word runtime trigger-key argument record
  (`opMode`, `tag`, `idx`) and its faithful register encoding.
* `GlobalSampleMemPost`: memory-only postcondition bundling `ModifiesStore`, tail equality at and
  above `totalSpaceWords h c.w`, preserved `TreeMemRep` and `rootForestPot`, `IsGoodNodeSeed` on
  `s₀'`, and `IsGoodBridgeSeed` on `θ`.

## Main results

* `exists_sampleGlobalSeeds_core`: parameter-free, width-free (`¬ReadsWidth`) `coreSig` emitter
  running in at most `cTot * (n * n)` expected steps with exact initial-frontier peaks, exact
  `s₀'` marginal law, and `GlobalSampleMemPost` on every supported outcome.

## Implementation notes

* All sampling and checking runs purely inside `CorePort.core` (`base = 0`, frontier set to
  `canonicalCfgWord h c.w 33 = totalSpaceWords h c.w`) after a `129`-step `CorePort.cfg` prologue
  (`64` configuration slots plus one zero register) and a `48`-op read-only preparation pass.
  Because `CoreRegion.bridgeSeed`, `CoreRegion.rootPref`, and `CoreRegion.altSeeds` stay untouched
  by downstream Pass 3 footprints, no cross-port copying to `PhysPort.rootPref` or
  `PhysPort.bridgeSeed` is needed.
* Downstream Stage 3 migration recovers each departing key's full value (including the deleted
  key's value when `opMode = 2`) via a `TreeMemRep`-free level-`1` delete probe rather than
  full-tree `query`, because overflow buckets in `[N₁, 2 * N₁)` may be non-empty.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.WordRAM.AddressSpace (CodeExecDist CodeExecPeak HasPackHeaderAt ofMem_bounded)
open Cslib.WordRAM.AddressSpace.Code (readsWidth_mapPort readsWidth_ofCode readsWidth_op)
open Cslib.WordRAM.AddressSpace.Data (embedWordRAM_addressSpaces_self)
open Cslib.WordRAM.RegisterReduce (exactAdditiveSimExact)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.Probability
open Cslib.Probability.PMF (RepInv)
open BitPackedArray Bitstream BitstreamSample ClmulTabProg DfsLevelDesc Layout LeafSpillover Ops
open RootStorage RouterEvalProg SeedSampleBase SubtreeHarvest SubtreePrePass SubtreeRebuild
open LeafMinimap SubtreeSample SubtreeSpace TrinomialEvalProg
open Cslib.Tactic.StrideOmega (mul_add_le_of_lt)
open TreeSchedule.SeedAssignment (mem_activeAt_iff)
open scoped ENNReal

/-! ## Section 1: Footprints and Deterministic Stage 1 / Stage 2 Checkers -/

/-- Non-resizing `CoreRegion` footprint of `exists_sampleGlobalSeeds_core`: `.scratch`,
`.altSeeds` on `[0, P.nodeHashSeedBits 0)`, `.items`, `.bucketCnt`, `.rootPref`, and
`.bridgeSeed`. -/
@[expose] def globalSampleFootprint (P : TreeSchedule) : StoreFootprint CoreRegion where
  bits rg := Set.ofPred fun i =>
    rg = .scratch ∨ (rg = .altSeeds ∧ i < P.nodeHashSeedBits 0) ∨ rg = .items ∨
      rg = .bucketCnt ∨ rg = .rootPref ∨ rg = .bridgeSeed
  resize := ∅

private def gmStage1Fp (P : TreeSchedule) : StoreFootprint CoreRegion where
  bits rg := Set.ofPred fun i =>
    rg = .scratch ∨ (rg = .altSeeds ∧ i < P.nodeHashSeedBits 0) ∨ rg = .items ∨ rg = .bucketCnt
  resize := ∅

private def gmStage2Fp : StoreFootprint CoreRegion where
  bits rg := Set.ofPred fun _ =>
    rg = .scratch ∨ rg = .items ∨ rg = .bucketCnt ∨ rg = .rootPref ∨ rg = .bridgeSeed
  resize := ∅

private theorem gmStage1ToGlobal {P : TreeSchedule} {r r' : AddressSpaceStore CoreRegion}
    (hm : ModifiesStore (gmStage1Fp P) r r') : ModifiesStore (globalSampleFootprint P) r r' :=
  hm.mono (fun _ _ hi => Set.mem_ofPred_eq.mpr <| by
    rcases Set.mem_ofPred_eq.mp hi with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))) subset_rfl

private theorem gmStage2ToGlobal {P : TreeSchedule} {r r' : AddressSpaceStore CoreRegion}
    (hm : ModifiesStore gmStage2Fp r r') : ModifiesStore (globalSampleFootprint P) r r' :=
  hm.mono (fun _ _ hi => Set.mem_ofPred_eq.mpr <|
    (Set.mem_ofPred_eq.mp hi).imp id Or.inr) subset_rfl

private theorem gmScanToStage1 {P : TreeSchedule} {r r' : AddressSpaceStore CoreRegion}
    (hm : ModifiesStore (scanFootprint .bucketCnt) r r') : ModifiesStore (gmStage1Fp P) r r' :=
  hm.mono (fun _ _ hi => Set.mem_ofPred_eq.mpr <|
    (Set.mem_ofPred_eq.mp hi).imp id Or.inr) subset_rfl

private theorem gmScanToStage2 {cntReg : CoreRegion} {r r' : AddressSpaceStore CoreRegion}
    (hreg : cntReg = .bucketCnt ∨ cntReg = .rootPref)
    (hm : ModifiesStore (scanFootprint cntReg) r r') : ModifiesStore gmStage2Fp r r' :=
  hm.mono (fun _ _ hi => Set.mem_ofPred_eq.mpr <| by
    rcases Set.mem_ofPred_eq.mp hi with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact hreg.elim (fun hr => Or.inr (Or.inr (Or.inl (h.trans hr))))
        (fun hr => Or.inr (Or.inr (Or.inr (Or.inl (h.trans hr)))))) subset_rfl

private abbrev gmMkRangeEnv (e : GlobalScanEnv) : BucketRangeEnv :=
  { cnt :=
      { w := e.hv.fe.w, streamBase := e.hv.fe.streamBase, cntBitOff := e.bucketCntOff,
        cntBits := e.hv.fe.ptrBits, numBuckets := e.hv.fe.numRoots },
    lo := e.nLow1, hi := e.nHigh1 }

private def gmCheckTopAltProg (e : GlobalScanEnv) : Memory.Prog ℕ := do
  let _ ← scanFilteredProg ⟨e, e.bucketCntOff, 0⟩
  let res ← checkBucketRangeLoopProg ((gmMkRangeEnv e, (0, 1)), e.hv.fe.numRoots)
  pure res.2

private def GmCheckTopAltPre (w : ℕ) (e : GlobalScanEnv) (s : Memory.State) : Prop :=
  1 ≤ w ∧ ScanFilteredPre w ⟨e, e.bucketCntOff, 0⟩ s ∧
  CheckBucketLoopPre w ((gmMkRangeEnv e, (0, 1)), e.hv.fe.numRoots)
    ((Memory.spec 0).clientState s (scanFilteredProg ⟨e, e.bucketCntOff, 0⟩))

private theorem realizesBounded_gmCheckTopAlt :
    RealizesBounded .exact gmCheckTopAltProg encode encode GmCheckTopAltPre (fun _ _ => 0) := by
  realize [realizesBounded_scanFiltered, realizesBounded_checkBucketRangeLoop]
  all_goals
    obtain ⟨hw1, hsc, hchk⟩ := h
    have h2 : 2 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw1
    first | exact hsc | exact hchk | wram_omega [h2]

private structure CheckPrefEnv where
  (w streamBase bucketCntOff rootPrefOff ptrBits q tBr t1 : ℕ)
  deriving DecidableEq
private word_enc_structure encCheckPrefEnv : CheckPrefEnv where
  w : wordWords, streamBase : wordWords, bucketCntOff : wordWords, rootPrefOff : wordWords,
  ptrBits : wordWords, q : wordWords, tBr : wordWords, t1 : wordWords
private instance : WordEncoding CheckPrefEnv := ⟨8, encCheckPrefEnv⟩

private def gmCheckPrefStepProg : (CheckPrefEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, v), ok) => do
    let tot ← readBitsAtGenProg ⟨e.streamBase, e.bucketCntOff + v * e.ptrBits, e.ptrBits, e.w⟩
    let pf ← readBitsAtGenProg ⟨e.streamBase, e.rootPrefOff + v * e.ptrBits, e.ptrBits, e.w⟩
    checkPrefBalProg ⟨tot, pf, e.q, e.tBr, e.t1, ok⟩

private def GmCheckPrefStepPre (w : ℕ) : (CheckPrefEnv × ℕ) × ℕ → Memory.State → Prop
  | ((e, v), ok), s =>
    let aB : BitAccess := ⟨e.streamBase, e.bucketCntOff + v * e.ptrBits, e.ptrBits, e.w⟩
    let aR : BitAccess := ⟨e.streamBase, e.rootPrefOff + v * e.ptrBits, e.ptrBits, e.w⟩
    let s1 := (Memory.spec 0).clientState s (readBitsAtGenProg aB)
    Fits w (e.bucketCntOff + v * e.ptrBits) ∧ Fits w (e.rootPrefOff + v * e.ptrBits) ∧
    BitAccessPre w aB s ∧ BitAccessPre w aR s1 ∧
    PrefBalPre w ⟨(Memory.spec 0).clientResult s (readBitsAtGenProg aB),
      (Memory.spec 0).clientResult s1 (readBitsAtGenProg aR),
      e.q, e.tBr, e.t1, ok⟩ ((Memory.spec 0).clientState s1 (readBitsAtGenProg aR))

private theorem realizesBounded_gmCheckPrefStep :
    RealizesBounded .exact gmCheckPrefStepProg encode encode GmCheckPrefStepPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen, realizesBounded_checkPrefBal]
  all_goals
    rcases d with ⟨⟨e, v⟩, ok⟩
    obtain ⟨hfb, hfr, haB, haR, hpb⟩ := h
    first | exact haB | exact haR | exact hpb | wram_omega [hfb, hfr]

private abbrev gmMkPrefEnv (e : GlobalScanEnv) (t1 : ℕ) : CheckPrefEnv :=
  ⟨e.hv.fe.w, e.hv.fe.streamBase, e.bucketCntOff, e.rootPrefOff, e.hv.fe.ptrBits, e.q, e.tBr, t1⟩

private def gmBridgeRoundStepProg : (GlobalScanEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, t), ok) => do
    let t1 := t + 1
    let okOld ← scanFilteredProg ⟨e, e.rootPrefOff, t1⟩
    let okNew ← forRangeFoldProg gmCheckPrefStepProg (gmMkPrefEnv e t1) e.hv.fe.numRoots okOld
    if ok = 1 then pure okNew else pure 0

private def GmBridgeRoundStepPre (w : ℕ) : (GlobalScanEnv × ℕ) × ℕ → Memory.State → Prop
  | ((e, t), _), s =>
    let pS := scanFilteredProg ⟨e, e.rootPrefOff, t + 1⟩
    1 ≤ w ∧ Fits w (t + 1) ∧ ScanFilteredPre w ⟨e, e.rootPrefOff, t + 1⟩ s ∧
    forRangeFoldSafe gmCheckPrefStepProg GmCheckPrefStepPre w (gmMkPrefEnv e (t + 1))
      e.hv.fe.numRoots ((Memory.spec 0).clientResult s pS) ((Memory.spec 0).clientState s pS)

private theorem realizesBounded_gmBridgeRoundStep :
    RealizesBounded .exact gmBridgeRoundStepProg encode encode
      GmBridgeRoundStepPre (fun _ _ => 0) := by
  have hLoop := realizesBounded_forRangeFoldProg realizesBounded_gmCheckPrefStep
    fun ⟨⟨_, _⟩, _⟩ _ => one_le_memoryCost_bind_left (by
      rw [memoryCost_readBitsAtGenProg]
      omega)
  realize [realizesBounded_scanFiltered, hLoop]
  all_goals
    rcases d with ⟨⟨e, t⟩, ok⟩
    obtain ⟨hw1, hft, hsc, hsafe⟩ := h
    have h2 : 2 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw1
    first | exact hsc | exact hsafe | wram_omega [h2, hft]

private def gmCheckBridgeProg (e : GlobalScanEnv) : Memory.Prog ℕ := do
  let _ ← scanFilteredProg ⟨e, e.bucketCntOff, 0⟩
  forRangeFoldProg gmBridgeRoundStepProg e e.tBr 1

private def GmCheckBridgePre (w : ℕ) (e : GlobalScanEnv) (s : Memory.State) : Prop :=
  1 ≤ w ∧ ScanFilteredPre w ⟨e, e.bucketCntOff, 0⟩ s ∧
  forRangeFoldSafe gmBridgeRoundStepProg GmBridgeRoundStepPre w e e.tBr 1
    ((Memory.spec 0).clientState s (scanFilteredProg ⟨e, e.bucketCntOff, 0⟩))

private theorem realizesBounded_gmCheckBridge :
    RealizesBounded .exact gmCheckBridgeProg encode encode GmCheckBridgePre (fun _ _ => 0) := by
  have hLoop := realizesBounded_forRangeFoldProg realizesBounded_gmBridgeRoundStep
    fun ⟨⟨_, _⟩, _⟩ _ => one_le_memoryCost_bind_left (memoryCost_scanFiltered_pos _ _)
  realize [realizesBounded_scanFiltered, hLoop]
  all_goals
    obtain ⟨hw1, hsc, hsafe⟩ := h
    have h2 : 2 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw1
    first | exact hsc | exact hsafe | wram_omega [h2]

section CheckerSpecs

variable {U V n R p_min q_min p_max q_max : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}

private abbrev gmSb (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : ℕ :=
  (canonicalTreeLayout h w 0).mm.streamBase

private abbrev gmAltTop (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (mem : ℕ → ℕ) : (canonicalSchedule h).NodeSeed 0 :=
  let P := canonicalSchedule h
  extractNodeSeed P 0 (gmSb h w) (altSeedBaseOffOf P 0) P.cap w mem

private abbrev gmTheta (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (mem : ℕ → ℕ) : BridgeSeed (canonicalSchedule h) :=
  let P := canonicalSchedule h
  extractBridgeSeed P (gmSb h w) (workBridgeSeedOffOf P) P.cap w mem

private abbrev gmGAlt (c : GlobalSampleCtx h) (mem : ℕ → ℕ) :
    (canonicalSchedule h).SeedAssignment :=
  replaceSeedRow c.st.seeds 0 fun _ => gmAltTop h c.w mem

private noncomputable abbrev gmAo (c : GlobalSampleCtx h)
    (u : Fin ((canonicalSchedule h).numNodes 1)) : Finset ((canonicalSchedule h).PrimId 1) :=
  let P := canonicalSchedule h
  c.st.seeds.primSetAt (P.paddedDom c.d) 1 (Nat.one_le_of_lt P.two_le_depth) u

private noncomputable abbrev gmAn (c : GlobalSampleCtx h) (mem : ℕ → ℕ)
    (u : Fin ((canonicalSchedule h).numNodes 1)) : Finset ((canonicalSchedule h).PrimId 1) :=
  (gmGAlt c mem).primSetAt c.S' 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u

private abbrev gmBalAt (P : TreeSchedule) (θ : BridgeSeed P) (A : Finset (P.PrimId 1))
    (t1 : ℕ) : Prop :=
  prefBalIneq A.card (prefixRoundLoad P θ A t1) (P.delta 1 / 4) (2 ^ bridgeStepBits P) t1

private abbrev gmCntAt (h : ValidRegime U V n R p_min q_min p_max q_max) (w off : ℕ)
    (mem : ℕ → ℕ) (v : Fin ((canonicalSchedule h).numNodes 1)) : ℕ :=
  readBitsAt (gmSb h w) (off + v.val * ptrBitsOf (canonicalSchedule h))
    (ptrBitsOf (canonicalSchedule h)) w mem

private theorem gmGlobal_rep (c : GlobalSampleCtx h) {m₀ m : ℕ → ℕ}
    (hrep : TreeMemRep h c.w 0 c.scheme c.st c.padCard m₀)
    (hmod : ModifiesStore (globalSampleFootprint (canonicalSchedule h))
      (coreView h c.w 0 m₀) (coreView h c.w 0 m)) :
    TreeMemRep h c.w 0 c.scheme c.st c.padCard m ∧
    rootForestPot (canonicalTreeLayout h c.w 0).fe m =
      rootForestPot (canonicalTreeLayout h c.w 0).fe m₀ :=
  treeMemRep_of_coreModifies c.u_fit.le hrep hmod (fun _ => Set.notMem_empty _)
    (fun _ hi => by
      rcases Set.mem_ofPred_eq.mp hi with he | ⟨he, _⟩ | he | he | he | he <;>
        exact absurd he (by decide))
    fun _ _ hi => by
      rcases Set.mem_ofPred_eq.mp hi with rfl | ⟨rfl, _⟩ | rfl | rfl | rfl | rfl <;>
        exact Set.mem_ofPred_eq.mpr (by decide)

private theorem gmActiveOne_eq_load (c : GlobalSampleCtx h) {mem : ℕ → ℕ}
    {r₀ : (canonicalSchedule h).RouterSeed 0} (hs0 : gmAltTop h c.w mem = .top r₀)
    (u : Fin ((canonicalSchedule h).numNodes 1)) :
    let P := canonicalSchedule h
    ((gmGAlt c mem).activeAt c.S' 1 (Nat.one_le_of_lt P.two_le_depth) u).card =
      FeistelPerm.bucketLoad (P.routerRound 0 r₀) (primSetZero P c.S') (P.childBranch 0 u) := by
  dsimp only
  rw [(gmGAlt c mem).card_activeAt_one_eq_bucketLoad c.S' u
    ((replaceSeedRow_seed_self _ _ _ _).trans hs0), primSetAt_zero]

private theorem gmCardAn_eq_active (c : GlobalSampleCtx h) (mem : ℕ → ℕ)
    (u : Fin ((canonicalSchedule h).numNodes 1)) :
    (gmAn c mem u).card =
      ((gmGAlt c mem).activeAt c.S' 1
        (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u).card := by
  have hf := card_primSetAt_one_filter_eq (gmGAlt c mem) c.S'
    (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u (fun _ => True)
  rw [Finset.filter_true] at hf
  refine hf.trans (congrArg Finset.card ?_)
  ext y
  simp only [Finset.mem_filter, mem_activeAt_iff, and_true]

private theorem gmCardAn_le_of_good (c : GlobalSampleCtx h) {mem : ℕ → ℕ}
    (hgood : (canonicalSchedule h).IsGoodNodeSeed 0 (gmAltTop h c.w mem)
      (primSetZero (canonicalSchedule h) c.S'))
    (u : Fin ((canonicalSchedule h).numNodes 1)) :
    (gmAn c mem u).card ≤ (canonicalSchedule h).nHigh 1 := by
  cases hs0 : gmAltTop h c.w mem with
  | top r₀ =>
    rw [hs0] at hgood
    rw [gmCardAn_eq_active, gmActiveOne_eq_load c hs0 u]
    exact (hgood ((canonicalSchedule h).childBranch 0 u)).2

private theorem gmFilterKeepZero (c : GlobalSampleCtx h) (mem : ℕ → ℕ)
    (θ : BridgeSeed (canonicalSchedule h)) (u : Fin ((canonicalSchedule h).numNodes 1)) :
    let P := canonicalSchedule h
    let h1d := Nat.one_le_of_lt P.two_le_depth
    (c.S'.filter fun y => (gmGAlt c mem).nodeAt 1 h1d y = u ∧ keepKey P θ 0 y) =
      (gmGAlt c mem).activeAt c.S' 1 h1d u := by
  ext y
  simp only [Finset.mem_filter, mem_activeAt_iff, keepKey, true_or, and_true]

private theorem gmCheckTopAlt_spec (c : GlobalSampleCtx h) {s₁ : Memory.State}
    (hfr : 0 + totalSpaceWords h c.w ≤ s₁.frontier) (hwf : Memory.WellFormed c.w s₁)
    (hrep : TreeMemRep h c.w 0 c.scheme c.st c.padCard s₁.mem) :
    let P := canonicalSchedule h
    let e := canonicalGlobalScanEnv c 0
    GmCheckTopAltPre c.w e s₁ ∧
    Memory.FramedTriple c.w s₁ (gmCheckTopAltProg e) (stage1CheckCost P)
      (queryModSet h c.w 0) fun res s₂ =>
        s₂.frontier = s₁.frontier ∧
        ModifiesStore (gmStage1Fp P) (coreView h c.w 0 s₁.mem) (coreView h c.w 0 s₂.mem) ∧
        (res = 0 ∨ res = 1) ∧
        (res = 1 ↔ P.IsGoodNodeSeed 0 (gmAltTop h c.w s₂.mem) (primSetZero P c.S')) ∧
        gmAltTop h c.w s₂.mem = gmAltTop h c.w s₁.mem := by
  intro P e
  obtain ⟨hsc_p, hsc_ft⟩ := scanFiltered_spec c (cntReg := .bucketCnt) (t1 := 0)
    (Or.inl rfl) (Nat.zero_le _) hfr hwf hrep
  obtain ⟨_, s₂, _, hs_sc, hsc_eq, _, hp⟩ := hsc_ft.exists_eq
  obtain ⟨_, hcv⟩ := canonical_cntRegion_valid h c.u_fit.le
    (hfr.trans_eq hp.frontier_eq.symm) (Or.inl rfl)
  let re : BucketRangeEnv :=
    { cnt :=
        { w := c.w, streamBase := gmSb h c.w,
          cntBitOff := coreStreamCut h CoreRegion.bucketCnt.toFin.val,
          cntBits := ptrBitsOf P, numBuckets := P.numNodes 1 },
      lo := P.nLow 1, hi := P.nHigh 1 }
  obtain ⟨hchk_p, hchk_ft⟩ := checkBucketRangeLoop_spec (r := re) hcv
  refine ⟨?_, ?_⟩
  · rw [← hs_sc] at hchk_p
    exact ⟨(canonical_preForest_ctx h c.u_fit.le).w_pos, hsc_p, hchk_p⟩
  · dsimp only [gmCheckTopAltProg, stage1CheckCost]
    refine hsc_eq.call_eq subset_rfl ?_
    refine hchk_ft.call (c₂ := 0) (Set.empty_subset _)
      fun res t ⟨ht, h01, hiff⟩ _ => Memory.FramedTriple.pure ?_
    subst t
    have halt : gmAltTop h c.w s₂.mem = gmAltTop h c.w s₁.mem := hp.alt_eq
    refine ⟨hp.frontier_eq, gmScanToStage1 hp.mod_store, h01, ?_, halt⟩
    rw [halt, hiff]
    cases hs0 : gmAltTop h c.w s₁.mem with
    | top r₀ =>
      have hcnt (u : Fin (P.numNodes 1)) :
          readBitsAt re.cnt.streamBase (re.cnt.cntBitOff + u.val * re.cnt.cntBits)
            re.cnt.cntBits c.w s₂.mem =
            FeistelPerm.bucketLoad (P.routerRound 0 r₀) (primSetZero P c.S')
              (P.childBranch 0 u) :=
        (hp.cnt_eq u).trans ((congrArg Finset.card (gmFilterKeepZero c s₁.mem _ u)).trans
          (gmActiveOne_eq_load c hs0 u))
      refine ⟨fun hall b => ?_, fun hg b hb => ?_⟩
      · let u : Fin (P.numNodes 1) := P.childNodeEquiv 0 (⟨0, P.numNodes_pos 0⟩, b)
        have hu := hall u.val u.isLt
        dsimp only [re] at hu hcnt
        rw [hcnt u] at hu
        dsimp only [u] at hu
        rwa [P.childBranch_childNodeEquiv] at hu
      · have hu := hcnt ⟨b, hb⟩
        dsimp only [re] at hu ⊢
        rw [hu]
        exact hg (P.childBranch 0 ⟨b, hb⟩)

private theorem gmCheckPrefAn_spec (c : GlobalSampleCtx h) {s₁ s : Memory.State} {t1 ok0 : ℕ}
    (ht1_pos : t1 ≠ 0) (ht1 : t1 ≤ 2 ^ bridgeStepBits (canonicalSchedule h))
    (hfr : 0 + totalSpaceWords h c.w ≤ s.frontier) (hok0 : ok0 = 0 ∨ ok0 = 1)
    (hAn_le : ∀ u, (gmAn c s₁.mem u).card ≤ (canonicalSchedule h).nHigh 1)
    (htot : ∀ u, gmCntAt h c.w (workBucketCntOffOf (canonicalSchedule h)) s.mem u =
      (gmAn c s₁.mem u).card)
    (hpf : ∀ u, gmCntAt h c.w (workRootPrefOffOf (canonicalSchedule h)) s.mem u =
      prefixRoundLoad (canonicalSchedule h) (gmTheta h c.w s₁.mem) (gmAn c s₁.mem u) t1) :
    let P := canonicalSchedule h
    let pe := gmMkPrefEnv (canonicalGlobalScanEnv c 0) t1
    forRangeFoldSafe gmCheckPrefStepProg GmCheckPrefStepPre c.w pe (P.numNodes 1) ok0 s ∧
    Memory.FramedTriple c.w s (forRangeFoldProg gmCheckPrefStepProg pe (P.numNodes 1) ok0)
      (4 * P.numNodes 1) ∅ fun ok' t =>
        t = s ∧ (ok' = 0 ∨ ok' = 1) ∧
        (ok' = 1 ↔ ok0 = 1 ∧ ∀ u : Fin (P.numNodes 1),
          gmBalAt P (gmTheta h c.w s₁.mem) (gmAn c s₁.mem u) t1) := by
  intro P pe
  obtain ⟨_, hcvB⟩ := canonical_cntRegion_valid h c.u_fit.le hfr (Or.inl rfl)
  obtain ⟨_, hcvR⟩ := canonical_cntRegion_valid h c.u_fit.le hfr (Or.inr rfl)
  refine forRangeFoldProg_framed
    (fun k ok t => t = s ∧ (ok = 0 ∨ ok = 1) ∧
      (ok = 1 ↔ ok0 = 1 ∧ ∀ u : Fin (P.numNodes 1), u.val < k →
        gmBalAt P (gmTheta h c.w s₁.mem) (gmAn c s₁.mem u) t1))
    ⟨rfl, hok0, ⟨fun h1 => ⟨h1, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩, And.left⟩⟩
    (fun k hk ok t ⟨ht, h01, hiff⟩ _ => ?_)
    (fun ok t ⟨ht, h01, hiff⟩ _ => ⟨ht, h01, hiff.trans
      ⟨fun ⟨h1, ha⟩ => ⟨h1, fun u => ha u u.isLt⟩, fun ⟨h1, ha⟩ => ⟨h1, fun u _ => ha u⟩⟩⟩)
  subst t
  let u : Fin (P.numNodes 1) := ⟨k, hk⟩
  obtain ⟨_, hw, hpbw, hposB, hfr_fbo, hfcB, _⟩ := hcvB.step_bounds hk
  obtain ⟨_, _, _, hposR, _, hfcR, _⟩ := hcvR.step_bounds hk
  have hpe_eq : pe = ⟨c.w, gmSb h c.w, workBucketCntOffOf P, workRootPrefOffOf P,
      ptrBitsOf P, P.delta 1 / 4, 2 ^ bridgeStepBits P, t1⟩ := rfl
  have htu : readBitsAt (gmSb h c.w) (workBucketCntOffOf P + k * ptrBitsOf P)
      (ptrBitsOf P) c.w s.mem = (gmAn c s₁.mem u).card := htot u
  have hpu : readBitsAt (gmSb h c.w) (workRootPrefOffOf P + k * ptrBitsOf P)
      (ptrBitsOf P) c.w s.mem =
      prefixRoundLoad P (gmTheta h c.w s₁.mem) (gmAn c s₁.mem u) t1 := hpf u
  have hpb : PrefBalPre c.w ⟨(gmAn c s₁.mem u).card,
      prefixRoundLoad P (gmTheta h c.w s₁.mem) (gmAn c s₁.mem u) t1,
      P.delta 1 / 4, 2 ^ bridgeStepBits P, t1, ok⟩ s := fun _ =>
    ⟨by rw [prefixRoundLoad]
        exact Finset.card_filter_le _ _, ht1, Nat.one_le_two_pow,
      ((Nat.mul_le_mul_right _ (Nat.add_le_add_right (hAn_le u) _)).trans
        (prefBal_mul_le_cap h)).trans_lt
          (((Nat.le_mul_of_pos_left n Nat.two_pos).trans h.two_mul_n_le_univ).trans_lt c.u_fit)⟩
  refine ⟨?_, ?_⟩
  · rw [hpe_eq]
    dsimp only [GmCheckPrefStepPre]
    rw [clientState_readBitsAtGenProg, clientState_readBitsAtGenProg,
      clientResult_readBitsAtGenProg, clientResult_readBitsAtGenProg]
    dsimp only
    rw [htu, hpu]
    exact ⟨hfcB, hfcR, ⟨forestBitOffOf P, rfl, hw, hpbw, hposB, hfr_fbo⟩,
      ⟨forestBitOffOf P, rfl, hw, hpbw, hposR, hfr_fbo⟩, hpb⟩
  · rw [hpe_eq]
    dsimp only [gmCheckPrefStepProg]
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 2) hw _ _ _ hposB hfr_fbo
      (readBitsAtGenProg_framedTriple_bind (c₂ := 0) hw _ _ _ hposR hfr_fbo ?_)
    rw [htu, hpu]
    refine (checkPrefBal_framedTriple _ s).mono le_rfl fun r t' ⟨hr, ht'⟩ => ?_
    subst r t'
    simp only [ht1_pos, false_or]
    by_cases hb : gmBalAt P (gmTheta h c.w s₁.mem) (gmAn c s₁.mem u) t1
    · dsimp only [gmBalAt] at hb
      rw [ite_eq_left hb]
      exact ⟨trivial, h01, hiff.trans ⟨fun ⟨h1, ha⟩ => ⟨h1, fun v hv =>
          (Nat.lt_succ_iff_lt_or_eq.mp hv).elim (ha v) fun he =>
            Eq.mpr (congrArg (fun x => gmBalAt P (gmTheta h c.w s₁.mem) (gmAn c s₁.mem x) t1)
              (show v = u from Fin.ext he)) hb⟩,
        fun ⟨h1, ha⟩ => ⟨h1, fun v hv => ha v (Nat.lt_succ_of_lt hv)⟩⟩⟩
    · dsimp only [gmBalAt] at hb
      rw [ite_eq_right hb]
      exact ⟨trivial, Or.inl rfl, ⟨fun h => absurd h Nat.zero_ne_one,
        fun ⟨_, ha⟩ => (hb (ha u (Nat.lt_succ_self k))).elim⟩⟩

private abbrev GmRoundInv (c : GlobalSampleCtx h) (s₁ sB : Memory.State)
    (k ok : ℕ) (t : Memory.State) : Prop :=
  let P := canonicalSchedule h
  let θ := gmTheta h c.w s₁.mem
  t.frontier = s₁.frontier ∧ Memory.WellFormed c.w t ∧
    ModifiesStore (scanFootprint .rootPref) (coreView h c.w 0 sB.mem) (coreView h c.w 0 t.mem) ∧
    (ok = 0 ∨ ok = 1) ∧
    (ok = 1 ↔ ∀ r < k, ∀ u : Fin (P.numNodes 1),
      gmBalAt P θ (gmAo c u) (r + 1) ∧ gmBalAt P θ (gmAn c s₁.mem u) (r + 1))

private theorem gmRootPref_ne {rg : CoreRegion} (h1 : rg ≠ .scratch) (h2 : rg ≠ .items)
    (h3 : rg ≠ .rootPref) : ∀ i, i ∉ (scanFootprint .rootPref).bits rg :=
  fun _ hi => (Set.mem_ofPred_eq.mp hi).elim h1 fun ho => ho.elim h2 h3

private theorem gmRootPref_frame (c : GlobalSampleCtx h) {mB m : ℕ → ℕ}
    (hrepB : TreeMemRep h c.w 0 c.scheme c.st c.padCard mB)
    (hmod : ModifiesStore (scanFootprint .rootPref) (coreView h c.w 0 mB) (coreView h c.w 0 m)) :
    TreeMemRep h c.w 0 c.scheme c.st c.padCard m ∧
    gmAltTop h c.w m = gmAltTop h c.w mB ∧
    gmTheta h c.w m = gmTheta h c.w mB ∧
    ∀ u, gmCntAt h c.w (workBucketCntOffOf (canonicalSchedule h)) m u =
      gmCntAt h c.w (workBucketCntOffOf (canonicalSchedule h)) mB u := by
  obtain ⟨hhiB, _⟩ := canonical_cntRegion_valid (s := ⟨mB, 0 + totalSpaceWords h c.w⟩)
    h c.u_fit.le le_rfl (Or.inl rfl)
  refine ⟨(gmGlobal_rep c hrepB (gmStage2ToGlobal (gmScanToStage2 (Or.inr rfl) hmod))).1,
    extractAltTop_eq_of_coreModifies h c.u_fit.le hmod
      (gmRootPref_ne (by decide) (by decide) (by decide)),
    extractBridgeSeed_eq_of_coreModifies h c.u_fit.le hmod
      (gmRootPref_ne (by decide) (by decide) (by decide)), fun u => ?_⟩
  have hslot := mul_add_le_of_lt (s := ptrBitsOf (canonicalSchedule h)) u.isLt
  exact readBitsAt_eq_of_coreView
    (off := coreStreamCut h CoreRegion.bucketCnt.toFin.val +
      u.val * ptrBitsOf (canonicalSchedule h))
    h .bucketCnt hmod (canonical_ptrBits_bounds h c.u_fit.le).2 (Nat.le_add_right _ _) (by omega)
    (fun _ _ => gmRootPref_ne (by decide) (by decide) (by decide) _)

private theorem gmBridgeRoundStep_spec (c : GlobalSampleCtx h) {s₁ sB t : Memory.State} {k ok : ℕ}
    (hfr1 : 0 + totalSpaceWords h c.w ≤ s₁.frontier)
    (hrepB : TreeMemRep h c.w 0 c.scheme c.st c.padCard sB.mem)
    (haltB : gmAltTop h c.w sB.mem = gmAltTop h c.w s₁.mem)
    (hθB : gmTheta h c.w sB.mem = gmTheta h c.w s₁.mem)
    (hAn_le : ∀ u, (gmAn c s₁.mem u).card ≤ (canonicalSchedule h).nHigh 1)
    (htotB : ∀ u, gmCntAt h c.w (workBucketCntOffOf (canonicalSchedule h)) sB.mem u =
      (gmAn c s₁.mem u).card)
    (hk : k < 2 ^ bridgeStepBits (canonicalSchedule h))
    (hinv : GmRoundInv c s₁ sB k ok t) :
    let P := canonicalSchedule h
    let e := canonicalGlobalScanEnv c 0
    GmBridgeRoundStepPre c.w ((e, k), ok) t ∧
    Memory.FramedTriple c.w t (gmBridgeRoundStepProg ((e, k), ok))
      (scanFilteredCost P + 4 * P.numNodes 1) (queryModSet h c.w 0)
      (GmRoundInv c s₁ sB (k + 1)) := by
  intro P e
  obtain ⟨hfrt, hwft, hmodt, _, hok⟩ := hinv
  obtain ⟨hrept, halt0, hθ0, _⟩ := gmRootPref_frame c hrepB hmodt
  have ⟨halt_t, hθ_t⟩ := And.intro (halt0.trans haltB) (hθ0.trans hθB)
  have hfr_t := hfr1.trans_eq hfrt.symm
  obtain ⟨hsc_p, hsc_ft⟩ := scanFiltered_spec c (cntReg := .rootPref) (t1 := k + 1)
    (Or.inr rfl) hk hfr_t hwft hrept
  obtain ⟨okOld, sR, hr_sc, hs_sc, hsc_eq, _, hp⟩ := hsc_ft.exists_eq
  have hmodR := hmodt.trans hp.mod_store
  obtain ⟨_, _, _, hbcR⟩ := gmRootPref_frame c hrepB hmodR
  have htotR (u : Fin (P.numNodes 1)) := (hbcR u).trans (htotB u)
  have hpfR (u : Fin (P.numNodes 1)) :
      gmCntAt h c.w (workRootPrefOffOf P) sR.mem u =
        prefixRoundLoad P (gmTheta h c.w s₁.mem) (gmAn c s₁.mem u) (k + 1) := by
    have hc := hp.cnt_eq u
    dsimp only [gmAltTop, gmTheta, gmSb] at halt_t hθ_t
    rw [halt_t, hθ_t] at hc
    rw [prefixRoundLoad]
    refine hc.trans ((congrArg Finset.card ?_).trans
      (card_primSetAt_one_filter_eq (gmGAlt c s₁.mem) c.S' _ u _).symm)
    ext y
    simp only [Finset.mem_filter, keepKey, Nat.succ_ne_zero, false_or]
    exact Iff.rfl
  obtain ⟨hsafe, hloop⟩ := gmCheckPrefAn_spec c (Nat.succ_ne_zero k) hk
    (hfr_t.trans_eq hp.frontier_eq.symm) hp.ok_bool hAn_le htotR hpfR
  have hfit_t1 : Fits c.w (k + 1) :=
    Nat.lt_of_le_of_lt (hk.trans (canonical_two_pow_bridgeStepBits_lt_n h))
      (((Nat.le_mul_of_pos_left n Nat.two_pos).trans h.two_mul_n_le_univ).trans_lt c.u_fit)
  refine ⟨?_, ?_⟩
  · have harg : (⟨e, e.rootPrefOff, k + 1⟩ : ScanFilteredArgs) =
        ⟨canonicalGlobalScanEnv c 0, coreStreamCut h CoreRegion.rootPref.toFin.val, k + 1⟩ := rfl
    dsimp only [GmBridgeRoundStepPre]
    rw [harg, hr_sc, hs_sc]
    exact ⟨(canonical_preForest_ctx h c.u_fit.le).w_pos, hfit_t1, hsc_p, hsafe⟩
  · dsimp only [gmBridgeRoundStepProg]
    refine hsc_eq.call_eq subset_rfl ?_
    refine hloop.call (c₂ := 0) (Set.empty_subset _) fun okNew s' ⟨hs', hn01, hniff⟩ _ => ?_
    subst hs'
    have hold : okOld = 1 ↔ ∀ u, gmBalAt P (gmTheta h c.w s₁.mem) (gmAo c u) (k + 1) := by
      have ho := hp.ok_iff
      dsimp only [gmTheta, gmSb] at hθ_t
      dsimp only at ho
      rw [hθ_t] at ho
      simpa only [Nat.succ_ne_zero, false_or] using ho
    by_cases hok1 : ok = 1
    · rw [ite_eq_left hok1]
      exact Memory.FramedTriple.pure ⟨hp.frontier_eq.trans hfrt, hp.wf, hmodR, hn01,
        ⟨fun h1 r hr u => (Nat.lt_succ_iff_lt_or_eq.mp hr).elim (fun hlt => hok.mp hok1 r hlt u)
            fun he => he ▸ ⟨hold.mp (hniff.mp h1).1 u, (hniff.mp h1).2 u⟩,
          fun ha => hniff.mpr ⟨hold.mpr fun u => (ha k (Nat.lt_succ_self k) u).1,
            fun u => (ha k (Nat.lt_succ_self k) u).2⟩⟩⟩
    · rw [ite_eq_right hok1]
      exact Memory.FramedTriple.pure ⟨hp.frontier_eq.trans hfrt, hp.wf, hmodR, Or.inl rfl,
        ⟨fun h01 => absurd h01 Nat.zero_ne_one,
          fun ha => (hok1 (hok.mpr fun r hr => ha r (Nat.lt_succ_of_lt hr))).elim⟩⟩

private theorem gmCheckBridge_spec (c : GlobalSampleCtx h) {s₁ : Memory.State}
    (hfr : 0 + totalSpaceWords h c.w ≤ s₁.frontier) (hwf : Memory.WellFormed c.w s₁)
    (hrep : TreeMemRep h c.w 0 c.scheme c.st c.padCard s₁.mem)
    (hgood : (canonicalSchedule h).IsGoodNodeSeed 0 (gmAltTop h c.w s₁.mem)
      (primSetZero (canonicalSchedule h) c.S')) :
    let P := canonicalSchedule h
    let e := canonicalGlobalScanEnv c 0
    GmCheckBridgePre c.w e s₁ ∧
    Memory.FramedTriple c.w s₁ (gmCheckBridgeProg e) (stage2CheckCost P)
      (queryModSet h c.w 0) fun res s₂ =>
        s₂.frontier = s₁.frontier ∧
        ModifiesStore gmStage2Fp (coreView h c.w 0 s₁.mem) (coreView h c.w 0 s₂.mem) ∧
        (res = 0 ∨ res = 1) ∧
        (res = 1 ↔ IsGoodBridgeSeed P (gmTheta h c.w s₂.mem) (gmAo c) (gmAn c s₁.mem)) ∧
        gmTheta h c.w s₂.mem = gmTheta h c.w s₁.mem := by
  intro P e
  obtain ⟨hsc_p, hsc_ft⟩ := scanFiltered_spec c (cntReg := .bucketCnt) (t1 := 0)
    (Or.inl rfl) (Nat.zero_le _) hfr hwf hrep
  obtain ⟨_, sB, _, hs_sc, hsc_eq, _, hpB⟩ := hsc_ft.exists_eq
  have htotB (u : Fin (P.numNodes 1)) :
      gmCntAt h c.w (workBucketCntOffOf P) sB.mem u = (gmAn c s₁.mem u).card :=
    (hpB.cnt_eq u).trans ((congrArg Finset.card (gmFilterKeepZero c s₁.mem _ u)).trans
      (gmCardAn_eq_active c s₁.mem u).symm)
  obtain ⟨hsafe, hloop⟩ := forRangeFoldProg_framed
    (body := gmBridgeRoundStepProg) (bodySafe := GmBridgeRoundStepPre)
    (env := e) (n := 2 ^ bridgeStepBits P) (init := 1) (s := sB) (GmRoundInv c s₁ sB)
    ⟨hpB.frontier_eq, hpB.wf, ModifiesStore.refl _ _, Or.inr rfl,
      ⟨fun _ _ hr => absurd hr (Nat.not_lt_zero _), fun _ => rfl⟩⟩
    (fun _ hk _ _ hI _ => gmBridgeRoundStep_spec c hfr hpB.tree_rep hpB.alt_eq hpB.bridge_eq
      (gmCardAn_le_of_good c hgood) htotB hk hI)
    (fun _ _ hI _ => hI)
  refine ⟨?_, ?_⟩
  · rw [← hs_sc] at hsafe
    exact ⟨(canonical_preForest_ctx h c.u_fit.le).w_pos, hsc_p, hsafe⟩
  · dsimp only [gmCheckBridgeProg, stage2CheckCost]
    refine hsc_eq.call_eq subset_rfl ?_
    refine hloop.mono le_rfl fun res s₂ ⟨hfr2, _, hmod2, h01, hiff⟩ => ?_
    have hθ2 : gmTheta h c.w s₂.mem = gmTheta h c.w s₁.mem :=
      (extractBridgeSeed_eq_of_coreModifies h c.u_fit.le hmod2
        (gmRootPref_ne (by decide) (by decide) (by decide))).trans hpB.bridge_eq
    refine ⟨hfr2, (gmScanToStage2 (Or.inl rfl) hpB.mod_store).trans
      (gmScanToStage2 (Or.inr rfl) hmod2), h01, ?_, hθ2⟩
    rw [hθ2, hiff]
    exact ⟨fun ha u => ⟨fun t => (ha t.val t.isLt u).1, fun t => (ha t.val t.isLt u).2⟩,
      fun hg r hr u => ⟨(hg u).1 ⟨r, hr⟩, (hg u).2 ⟨r, hr⟩⟩⟩

end CheckerSpecs

/-! ## Section 2: Runtime Arguments and Read-Only Preparation Pass -/

/-- Three-word runtime trigger-key argument record for `exists_sampleGlobalSeeds_core`. -/
structure GlobalSampleArgs where
  /-- Trigger operation mode (`1` = insert, `2` = delete). -/
  opMode : ℕ
  /-- Trigger key tag (`0` = real key, `1` = sentinel key). -/
  tag : ℕ
  /-- Trigger key index (`< U` when `tag = 0`, `< n` when `tag = 1`). -/
  idx : ℕ
  deriving DecidableEq

/-- Faithful `3`-word register encoding of `GlobalSampleArgs`. -/
word_enc_structure encGlobalSampleArgs : GlobalSampleArgs where
  opMode : wordWords, tag : wordWords, idx : wordWords

instance : WordEncoding GlobalSampleArgs := ⟨3, encGlobalSampleArgs⟩

private structure GlobalRawIn where
  fe : RootForestEnv
  ls : LeafStageEnv
  de : DescLookupEnv
  spRaw : LeafSpillParams
  br : BridgeTriScalars
  (uMinus1 branchBits0 itemsBitOff payloadBaseOff wpOff chooseOff altSeedOff bucketCntOff
    rootPrefOff cap nLow1 nHigh1 delta1 bridgeSeedBits : ℕ)
  args : GlobalSampleArgs
  deriving DecidableEq
private word_enc_structure encGlobalRawIn : GlobalRawIn where
  fe : encRootForestEnv, ls : encLeafStageEnv, de : encDescLookupEnv, spRaw : encLeafSpillParams,
  br : encBridgeTriScalars, uMinus1 : wordWords, branchBits0 : wordWords, itemsBitOff : wordWords,
  payloadBaseOff : wordWords, wpOff : wordWords, chooseOff : wordWords, altSeedOff : wordWords,
  bucketCntOff : wordWords, rootPrefOff : wordWords, cap : wordWords, nLow1 : wordWords,
  nHigh1 : wordWords, delta1 : wordWords, bridgeSeedBits : wordWords, args : encGlobalSampleArgs
private instance : WordEncoding GlobalRawIn := ⟨72, encGlobalRawIn⟩

private structure GlobalPrepOut where
  env : GlobalScanEnv
  (sbStream sbW sbOne topSeedBits bridgeSeedBits : ℕ)
  deriving DecidableEq
private word_enc_structure encGlobalPrepOut : GlobalPrepOut where
  env : encGlobalScanEnv, sbStream : wordWords, sbW : wordWords, sbOne : wordWords,
  topSeedBits : wordWords, bridgeSeedBits : wordWords
private instance : WordEncoding GlobalPrepOut := ⟨80, encGlobalPrepOut⟩

private structure GlobalTrialInput where
  env : GlobalScanEnv
  sb : SampleBitEnv
  (seedBitOff seedBits : ℕ)
  deriving DecidableEq
private word_enc_structure encGlobalTrialInput : GlobalTrialInput where
  env : encGlobalScanEnv, sb : encSampleBitEnv, seedBitOff : wordWords, seedBits : wordWords
private instance : WordEncoding GlobalTrialInput := ⟨80, encGlobalTrialInput⟩

private def gmMinProg : ℕ × ℕ → Memory.Prog ℕ
  | (a, b) => if a ≤ b then pure a else pure b

private theorem realizesBounded_gmMin :
    RealizesBounded .exact gmMinProg encode encode (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private theorem gmMin_framedTriple {w : ℕ} (a b : ℕ) (s : Memory.State) :
    Memory.FramedTriple w s (gmMinProg (a, b)) 0 ∅ fun r t => r = min a b ∧ t = s := by
  dsimp only [gmMinProg]
  by_cases h : a ≤ b
  · rw [ite_eq_left h, Nat.min_eq_left h]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · rw [ite_eq_right h, Nat.min_eq_right (Nat.le_of_not_le h)]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private abbrev gmPrepLoc (r : GlobalRawIn) : LevelDescLoc :=
  { streamBase := r.de.sc.streamBase, descBaseOff := r.de.descBaseOff,
    fieldBits := r.de.descFieldBits, wordBits := r.de.sc.w, level := 0 }

private abbrev gmMkPrepOut (r : GlobalRawIn)
    (vVal stride q tBr vLow xL xR topBits : ℕ) : GlobalPrepOut :=
  { env :=
      { hv :=
          { fe := r.fe, ls := r.ls,
            sp :=
              { w := r.spRaw.w, valBound := vVal, muLo := r.spRaw.muLo,
                muHi := r.spRaw.muHi, memBits := r.spRaw.memBits },
            de := r.de,
            buf :=
              { w := r.fe.w, streamBase := r.fe.streamBase, itemsBitOff := r.itemsBitOff,
                fieldBits := r.de.descFieldBits, stride := stride },
            payloadBaseOff := r.payloadBaseOff, wpOff := r.wpOff,
            chooseOff := r.chooseOff, valLowBits := vLow },
        br := r.br, altSeedOff := r.altSeedOff, bucketCntOff := r.bucketCntOff,
        rootPrefOff := r.rootPrefOff, cap := r.cap, nLow1 := r.nLow1, nHigh1 := r.nHigh1,
        q := q, tBr := tBr, opMode := r.args.opMode, xL := xL, xR := xR },
    sbStream := r.fe.streamBase, sbW := r.fe.w, sbOne := 1,
    topSeedBits := topBits, bridgeSeedBits := r.bridgeSeedBits }

private def gmPrepProg (r : GlobalRawIn) : Memory.Prog GlobalPrepOut := do
  let uVal := r.uMinus1 + 1
  let vVal := r.spRaw.valBound + 1
  let stride := 6 * r.de.descFieldBits + 1
  let q := r.delta1 >>> 2
  let tBr := 1 <<< r.br.sOut
  let vLow ← gmMinProg (r.fe.valBits, r.spRaw.memBits)
  let sp0 ← paddedSplitZeroGenProg ((uVal, r.branchBits0), (r.args.tag, r.args.idx))
  let d0 ← readLevelDescGenProg (gmPrepLoc r)
  pure (gmMkPrepOut r vVal stride q tBr vLow sp0.1 sp0.2 d0.nodeHashSeedBits)

private def GmPrepPre (w : ℕ) (r : GlobalRawIn) (s : Memory.State) : Prop :=
  let s1 := (Memory.spec 0).clientState s (gmMinProg (r.fe.valBits, r.spRaw.memBits))
  let s2 := (Memory.spec 0).clientState s1 (paddedSplitZeroGenProg
    ((r.uMinus1 + 1, r.branchBits0), (r.args.tag, r.args.idx)))
  3 ≤ w ∧ Fits w (r.uMinus1 + 1) ∧ Fits w (r.spRaw.valBound + 1) ∧
  Fits w (6 * r.de.descFieldBits + 1) ∧ Fits w (1 <<< r.br.sOut) ∧
  PaddedSplitZeroPre w ((r.uMinus1 + 1, r.branchBits0), (r.args.tag, r.args.idx)) s1 ∧
  LevelDescAccessPre w (gmPrepLoc r) s2

private theorem realizesBounded_gmPrep :
    RealizesBounded .exact gmPrepProg encode encode GmPrepPre (fun _ _ => 0) := by
  realize [realizesBounded_gmMin, realizesBounded_paddedSplitZeroGen,
    realizesBounded_readLevelDescGen]
  all_goals
    obtain ⟨hw3, hu, hv, hst, ht, hps, hld⟩ := h
    have h8 : 8 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw3
    first | exact hps | exact hld | wram_omega [h8, hu, hv, hst, ht]

private def gmCanRawIn {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h) : GlobalRawIn :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h c.w 0
  { fe := tl.fe, ls := tl.leafStageEnv, de := descEnvOf tl,
    spRaw :=
      { w := tl.sp.w, valBound := V - 1, muLo := tl.sp.muLo,
        muHi := tl.sp.muHi, memBits := tl.sp.memBits },
    br := canonicalBridgeTriScalars P, uMinus1 := U - 1, branchBits0 := P.branchBits 0,
    itemsBitOff := workSubtreeItemsOffOf P, payloadBaseOff := payloadBaseOffOf h,
    wpOff := workPathOffOf P, chooseOff := chooseTabOffOf P,
    altSeedOff := altSeedRegionOffOf P, bucketCntOff := workBucketCntOffOf P,
    rootPrefOff := workRootPrefOffOf P, cap := P.cap, nLow1 := P.nLow 1, nHigh1 := P.nHigh 1,
    delta1 := P.delta 1, bridgeSeedBits := bridgeSeedBitsOf P,
    args := ⟨c.opMode, c.tag, c.idx⟩ }

private def gmCanPrepOut {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h) : GlobalPrepOut :=
  let P := canonicalSchedule h
  { env := canonicalGlobalScanEnv c 0, sbStream := gmSb h c.w, sbW := c.w, sbOne := 1,
    topSeedBits := P.nodeHashSeedBits 0, bridgeSeedBits := bridgeSeedBitsOf P }

private theorem gmPrep_spec {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h) {s : Memory.State}
    (hfr : 0 + totalSpaceWords h c.w ≤ s.frontier)
    (hrep : TreeMemRep h c.w 0 c.scheme c.st c.padCard s.mem) :
    let r := gmCanRawIn c
    GmPrepPre c.w r s ∧
    Memory.FramedTriple c.w s (gmPrepProg r) 48 ∅ fun out t => out = gmCanPrepOut c ∧ t = s := by
  intro r
  let P := canonicalSchedule h
  have hpf := canonical_preForest_ctx h c.u_fit.le
  have hfr_fbo := canonical_forest_frontier hfr
  have ⟨hn, h2n⟩ := And.intro h.two_le_n h.two_mul_n_le_univ
  have hU_eq : U - 1 + 1 = U := Nat.sub_add_cancel (by omega)
  have hV_eq : V - 1 + 1 = V := Nat.sub_add_cancel h.val_pos
  have hV_p : V - 1 + 1 = P.valBound := hV_eq.trans (canonicalSchedule_valBound h).symm
  have hq : P.delta 1 >>> 2 = P.delta 1 / 4 := Nat.shiftRight_eq_div_pow _ 2
  have htBr : 1 <<< bridgeStepBits P = 2 ^ bridgeStepBits P := Nat.one_shiftLeft _
  have htBr_fit : Fits c.w (2 ^ bridgeStepBits P) :=
    (canonical_two_pow_bridgeStepBits_lt_n h).trans
      (((Nat.le_mul_of_pos_left n Nat.two_pos).trans h2n).trans_lt c.u_fit)
  have hw11 := harvest_eleven_le_w h c.u_fit.le
  obtain ⟨hd_bd, hd_pre⟩ := levelDesc_access_of_le (wordBits := c.w) rfl hpf.fb_pos hpf.fb_le_w
    hpf.desc_le_fbo hpf.fit_fbo hfr_fbo (Nat.zero_le P.depth)
  have hm_ft := gmMin_framedTriple (w := c.w) r.fe.valBits r.spRaw.memBits s
  obtain ⟨_, _, _, hs_m, hm_eq, _, hmv, ht_m⟩ := hm_ft.exists_eq
  rw [ht_m] at hs_m hm_eq
  obtain ⟨hps_p, hps_v⟩ := paddedSplitZero_of_keyEnc h c.u_fit c.key_enc s
  have hps_ft := paddedSplitZero_framedTriple c.w U (P.branchBits 0) c.tag c.idx s
  obtain ⟨_, _, _, hs_p, hps_eq, _, hpsv, ht_p⟩ := hps_ft.exists_eq
  rw [ht_p] at hs_p hps_eq
  have hd_ft := readLevelDesc_framedTriple (w := c.w) (loc := gmPrepLoc r) rfl hpf.fb_pos hd_bd
    hpf.w_pos hfr_fbo
  have hd_bits : (readLevelDescPure (gmPrepLoc r) s.mem).nodeHashSeedBits =
      P.nodeHashSeedBits 0 := by
    have hrow : readLevelDescPure (gmPrepLoc r) s.mem =
        mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap 0 :=
      hrep.descRep 0 (Nat.zero_le _)
    rw [hrow]
    rfl
  have harg : ((r.uMinus1 + 1, r.branchBits0), (r.args.tag, r.args.idx)) =
      ((U, P.branchBits 0), (c.tag, c.idx)) := by
    dsimp only [r, gmCanRawIn]
    rw [hU_eq]
  refine ⟨?_, ?_⟩
  · dsimp only [GmPrepPre]
    rw [hs_m, harg, hs_p]
    exact ⟨by omega, hU_eq.trans_lt c.u_fit, hV_eq.trans_lt c.v_fit, hpf.fits_stride,
      htBr.trans_lt htBr_fit, hps_p, hd_pre⟩
  · dsimp only [gmPrepProg]
    refine hm_eq.call_eq (c₂ := 48) subset_rfl ?_
    rw [harg]
    refine hps_eq.call_eq (c₂ := 48) subset_rfl ?_
    refine hd_ft.call_eq (c₂ := 0) subset_rfl ?_
    refine Memory.FramedTriple.pure ⟨?_, rfl⟩
    rw [hmv, hpsv, hps_v, hd_bits]
    dsimp only [gmMkPrepOut, r, gmCanRawIn, canonicalBridgeTriScalars, P] at hq htBr hV_p ⊢
    rw [hV_p, hq, htBr]
    rfl

/-! ## Section 3: Flat Stage 1 and Stage 2 Las Vegas Loops -/

private theorem gmLoopCostLe {C sBits n : ℕ} (hn : 2 ≤ n) (hs : sBits ≤ n) :
    2 * (C * (sBits * 7 + n * n + 1 + 1)) + 8 ≤ (20 * C + 8) * (n * n) := by
  have hn_sq : n ≤ n * n := Nat.le_mul_self n
  have h1 : sBits * 7 + n * n + 1 + 1 ≤ 10 * (n * n) := by omega
  have h2 : 2 * (C * (sBits * 7 + n * n + 1 + 1)) ≤ 20 * C * (n * n) :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C h1)).trans_eq (by ring)
  rw [Nat.add_mul]
  omega

private theorem gmTopSeedBits_le_cap {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    (canonicalSchedule h).nodeHashSeedBits 0 ≤ n :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    ((routerSeedBits_sq_le_nFloor h
      (Nat.zero_lt_two.trans_le (canonicalSchedule h).two_le_depth)).trans_eq
      ((canonicalSchedule h).nFloor_zero.trans (canonicalSchedule_cap h)))

private theorem gmSampleBridgeSeed_law (P : TreeSchedule) {n_clmul w off : ℕ}
    {env : SampleBitEnv} {s₀ : Memory.State}
    (hw_eq : env.w = w) (hoc_eq : env.oneConst = 1)
    (hc : effChunkBits n_clmul (trinomialStep (P.routerRightUniv 0) (bridgeStepBits P)) ≤ w) :
    (((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoop env (bridgeSeedBitsOf P) off) s₀).map
      fun p => extractBridgeSeed P env.streamBase off n_clmul w p.2.mem) =
      PMF.uniformOfFintype (BridgeSeed P) := by
  subst hw_eq
  let t := trinomialStep (P.routerRightUniv 0) (bridgeStepBits P)
  let k := 2 * FeistelPerm.childRouterHalfInd (P.nHigh 0)
  have hw_pos : 0 < env.w := (effChunkBits_pos n_clmul t).trans_le hc
  have hcomp :
      (fun p : ℕ × Memory.State => extractBridgeSeed P env.streamBase off n_clmul env.w p.2.mem) =
      trinomialBitsEquiv k t ∘
        fun p : ℕ × Memory.State =>
          extractBits env.streamBase off (k * (2 * 3 ^ t)) env.w p.2.mem :=
    funext fun p => extractTrinomialSeed_eq_trinomialBitsEquiv hc
      (two_mul_effHalfLimbs_mul_effChunkBits n_clmul t) p.2.mem
  have hbits : bridgeSeedBitsOf P = k * (2 * 3 ^ t) := rfl
  rw [hbits, hcomp, ← PMF.map_comp]
  exact (congrArg (PMF.map (trinomialBitsEquiv k t))
    (sampleBitsLoop_law (w := env.w) hw_pos hoc_eq (k * (2 * 3 ^ t)) off s₀)).trans
    (PMF.uniformOfFintype_map_equiv (trinomialBitsEquiv k t))

private structure GmLoopDisj {r nT : ℕ} (fr one : Fin r) (src : Fin 80 → Fin r)
    (tmp : Fin (1 + nT + 1) → Fin r) : Prop where
  tmp_inj : Function.Injective tmp
  src_tmp : ∀ i j, src i ≠ tmp j
  tmp_fr : ∀ j, tmp j ≠ fr
  src_fr : ∀ i, src i ≠ fr
  one_fr : one ≠ fr
  src_one : ∀ i, src i ≠ one
  tmp_one : ∀ j, tmp j ≠ one

private abbrev gmTrialIn {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h)
    (off bits : ℕ) : GlobalTrialInput :=
  ⟨canonicalGlobalScanEnv c 0, { streamBase := gmSb h c.w, w := c.w, oneConst := 1 }, off, bits⟩

private theorem gmSampleBits_mod {U V n R p_min q_min p_max q_max w off bits a : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (G : StoreFootprint CoreRegion)
    (rg : CoreRegion) {s₀ s₁ : Memory.State}
    (hscr : ∀ j, j ∈ G.bits .scratch) (hwf : Memory.WellFormed w s₀)
    (hfr : 0 + totalSpaceWords h w ≤ s₀.frontier)
    (hlo : coreStreamCut h rg.toFin.val ≤ off)
    (hhi : off + bits ≤ coreStreamCut h (rg.toFin.val + 1))
    (hfbo : off + bits ≤ forestBitOffOf (canonicalSchedule h))
    (hin : ∀ j, off ≤ coreStreamCut h rg.toFin.val + j →
      coreStreamCut h rg.toFin.val + j < off + bits → j ∈ G.bits rg)
    (hmem : (a, s₁) ∈ ((Memory.spec w).toRandomized.withCoins.run
      (sampleBitsLoopGenProg (({ streamBase := gmSb h w, w := w, oneConst := 1 }, off), bits))
      s₀).support) :
    s₁.frontier = s₀.frontier ∧ Memory.WellFormed w s₁ ∧
    ModifiesStore G (coreView h w 0 s₀.mem) (coreView h w 0 s₁.mem) := by
  rw [sampleBitsLoopGenProg_apply] at hmem
  obtain ⟨_, hfr1, hwf1, hout, hbits⟩ :=
    (sampleBitsLoop_support rfl bits off s₀ hwf hfbo (canonical_forest_frontier hfr)).2 a s₁ hmem
  exact ⟨hfr1, hwf1, coreModifies_of_region_slice h G rg hscr
    ⟨hfr1.ge, fun _ _ ha => hout _ fun hs => ha (Or.inr hs)⟩ hfr hlo hhi hin hbits⟩

private theorem gmPrimSetZero_bounds {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h) :
    (canonicalSchedule h).validPrimBounds 0 (primSetZero (canonicalSchedule h) c.S') := by
  obtain ⟨hlo, hhi⟩ := c.wf_pad.goodSeeds.1
  rw [← primSetAt_zero (canonicalSchedule h) c.st.seeds c.S'
    ⟨0, (canonicalSchedule h).numNodes_pos 0⟩]
  refine c.st.seeds.card_primSetAt_bounds_of_ancestorsGood ?_ (Nat.zero_le _) _
    fun _ hj => absurd hj (Nat.not_lt_zero _)
  rcases c.trigger with ⟨_, _, hS', hSc⟩ | ⟨_, _, hS', hSc⟩
  · exact ⟨hlo.trans ((Finset.card_le_card (Finset.subset_insert _ _)).trans_eq
      (congrArg Finset.card hS').symm), hSc⟩
  · exact ⟨hSc, ((congrArg Finset.card hS').trans_le
      (Finset.card_le_card (Finset.erase_subset _ _))).trans hhi⟩

private theorem gmStage2_alt_eq {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {m m' : ℕ → ℕ} (hU : U ≤ 2 ^ w)
    (hmod : ModifiesStore gmStage2Fp (coreView h w 0 m) (coreView h w 0 m')) :
    gmAltTop h w m' = gmAltTop h w m :=
  extractAltTop_eq_of_coreModifies h hU hmod fun _ hi => by
    rcases Set.mem_ofPred_eq.mp hi with he | he | he | he | he <;> exact absurd he (by decide)

private def gmTrialProg (checkProg : GlobalScanEnv → Memory.Prog ℕ)
    (d : GlobalTrialInput) : ProbOracleComp Memory.Op.Result ℕ := do
  let _ ← sampleBitsLoopGenProg ((d.sb, d.seedBitOff), d.seedBits)
  OracleComp.liftRight (checkProg d.env)

private def GmTrialPre (checkProg : GlobalScanEnv → Memory.Prog ℕ)
    (CheckPre : ℕ → GlobalScanEnv → Memory.State → Prop)
    (w : ℕ) (d : GlobalTrialInput) (s : Memory.State) : Prop :=
  SampleBitsLoopPre w ((d.sb, d.seedBitOff), d.seedBits) s ∧
  ∀ a s', (a, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
      (sampleBitsLoopGenProg ((d.sb, d.seedBitOff), d.seedBits)) s).support →
    CheckPre w d.env s' ∧ memoryCost (checkProg d.env) s' ≤ d.env.cap * d.env.cap

private theorem gmTrialRealizes {checkProg : GlobalScanEnv → Memory.Prog ℕ}
    {CheckPre : ℕ → GlobalScanEnv → Memory.State → Prop}
    (hchk : RealizesBounded .exact checkProg encGlobalScanEnv encode CheckPre (fun _ _ => 0)) :
    RealizesRandBounded .exact (gmTrialProg checkProg) encGlobalTrialInput encode
      (GmTrialPre checkProg CheckPre)
      (fun d _ => d.seedBits * 7 + d.env.cap * d.env.cap + 1) (fun d _ => d.seedBits) :=
  realizesRandBounded_sampleBits_then_check (k := 75) encGlobalTrialInput encGlobalScanEnv
    (·.env) (·.sb) (·.seedBitOff) (·.seedBits) (fun _ => rfl) (fun e => e.cap * e.cap) hchk

private theorem gmExistsSampleTopAlt :
    ∃ (nT C : ℕ) (emit : ∀ {r : ℕ}, Fin r → Fin r → (Fin 80 → Fin r) →
        (Fin (1 + nT + 1) → Fin r) → Cslib.WordRAM.Code .exact r),
      ∀ {r : ℕ} (fr one : Fin r) (src : Fin 80 → Fin r) (tmp : Fin (1 + nT + 1) → Fin r),
        GmLoopDisj fr one src tmp → ¬(emit fr one src tmp).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
          (c : GlobalSampleCtx h) (x : Cslib.WordRAM.Data r),
          let P := canonicalSchedule h
          x.Bounded c.w → 0 + totalSpaceWords h c.w ≤ x.regs fr →
          x.regs ∘ src = encode (gmTrialIn c (altSeedBaseOffOf P 0) (P.nodeHashSeedBits 0)) →
          TreeMemRep h c.w 0 c.scheme c.st c.padCard x.mem →
          ∃ μ : PMF (Cslib.WordRAM.Data r),
            ExecCodeDistBounded c.w (x.regs fr) (emit fr one src tmp) x μ
              (((20 * C + 8) * (n * n) : ℕ) : ℝ≥0∞) ∧
            μ.map (fun y => gmAltTop h c.w y.mem) =
              Cslib.OracleComp.evalWith (P.goodSeedLaw (canonicalSchedule_concentrationReady h))
                (P.queryGoodOrArb 0 (Nat.zero_le _) (primSetZero P c.S')) ∧
            ∀ y ∈ μ.support, y.Bounded c.w ∧ y.regs fr = x.regs fr ∧
              (∀ i, i ≠ fr → i ≠ one → (∀ j, tmp j ≠ i) → y.regs i = x.regs i) ∧
              ModifiesStore (gmStage1Fp P) (coreView h c.w 0 x.mem) (coreView h c.w 0 y.mem) ∧
              P.IsGoodNodeSeed 0 (gmAltTop h c.w y.mem) (primSetZero P c.S') := by
  obtain ⟨nT, C, emitT, hT⟩ := gmTrialRealizes realizesBounded_gmCheckTopAlt
  refine ⟨nT, C, fun fr one src tmp =>
    rejectionLoopCode (tmp (Fin.castAdd (nT + 1) 0)) one (emitT fr src tmp),
    fun {r} fr one src tmp hd => ?_⟩
  obtain ⟨hnw, hrun⟩ := hT fr src tmp hd.tmp_inj hd.src_tmp hd.tmp_fr hd.src_fr
  refine ⟨rejectionLoopCode_not_readsWidth hnw,
    fun {_ _ n _ _ _ _ _ h} c x hxb hfr hin hrep => ?_⟩
  let P := canonicalSchedule h
  let d := gmTrialIn c (altSeedBaseOffOf P 0) (P.nodeHashSeedBits 0)
  have hfr_fbo := canonical_forest_frontier (s := memoryState fr x) hfr
  have hpf := canonical_preForest_ctx h c.u_fit.le
  obtain ⟨hcl_w, hdt_w⟩ := canonical_seed_widths_le_w h c.u_fit.le
  have halt0 : altSeedBaseOffOf P 0 = altSeedRegionOffOf P := by
    simp only [altSeedBaseOffOf, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
  have halt_end : altSeedBaseOffOf P 0 + P.nodeHashSeedBits 0 ≤ waitRegionOffOf P := by
    simpa only [Nat.zero_mul, Nat.add_zero] using
      (seedBaseOffOf_add_nodeHashSeedBits_le P (Nat.zero_le _) (P.numNodes_pos 0)).2
  have hseed_bd : altSeedBaseOffOf P 0 + P.nodeHashSeedBits 0 ≤ forestBitOffOf P :=
    halt_end.trans (coreStreamCut_mono h (by decide : 6 ≤ 23))
  have hvb := gmPrimSetZero_bounds c
  have hcap : P.cap = n := canonicalSchedule_cap h
  have hcr := canonicalSchedule_concentrationReady h
  obtain ⟨hE, μ, hex, hlaw, hsup⟩ := seedSample_rejectionLoop (P := P) (ℓ := 0)
    (trialProg := gmTrialProg gmCheckTopAltProg) (checkProg := gmCheckTopAltProg)
    (TrialPre := GmTrialPre gmCheckTopAltProg GmCheckTopAltPre) (CheckPre := GmCheckTopAltPre)
    (totalBits := forestBitOffOf P) (streamBase := gmSb h c.w) (seedBitOff := altSeedBaseOffOf P 0)
    (n_clmul := P.cap) (budget := P.cap * P.cap) emitT fr one src tmp hd.src_tmp (hd.tmp_fr _)
    hd.one_fr hd.src_one hd.tmp_one d (canonicalGlobalScanEnv c 0) x hxb hin rfl
    (fun _ h1 h2 => ⟨h1, h2⟩) (fun x' hb' hi' hp' hv' => hrun c.w d x' hb' hi' hp' hv')
    hseed_bd (hseed_bd.trans_lt hpf.fit_fbo) hfr_fbo (fun h0 => absurd rfl h0)
    (fun _ _ => (effChunkBits_le_clmulChunkBits P.cap _).trans hcl_w)
    (fun hlt _ => (hdt_w 0 hlt).1)
    (primSetZero P c.S') (card_le_two_mul_card_goodNodeSeeds hcr (Nat.zero_le _) hvb.1 hvb.2)
    (fun s => ModifiesStore (gmStage1Fp P) (coreView h c.w 0 x.mem) (coreView h c.w 0 s.mem))
    (ModifiesStore.refl _ _) fun s₀ hwf₀ hm₀ hfr₀ _ s₁ hs₁ => by
      have hfr_0 := hfr.trans_eq hfr₀.symm
      obtain ⟨hfr1, hwf1, hm1⟩ := gmSampleBits_mod h (gmStage1Fp P) .altSeeds
        (fun _ => Set.mem_ofPred_eq.mpr (Or.inl rfl)) hwf₀ hfr_0 halt0.ge halt_end hseed_bd
        (fun j _ hj => Set.mem_ofPred_eq.mpr (Or.inr (Or.inl ⟨rfl, by
          have hj' : altSeedRegionOffOf P + j < altSeedBaseOffOf P 0 + P.nodeHashSeedBits 0 := hj
          omega⟩))) hs₁
      have hmod1 := hm₀.trans hm1
      obtain ⟨hpre, hft⟩ := gmCheckTopAlt_spec c (hfr_0.trans_eq hfr1.symm) hwf1
        (gmGlobal_rep c hrep (gmStage1ToGlobal hmod1)).1
      obtain ⟨hvh, hcost, _, hfr2, hm2, h01, hiff, halt⟩ := framedTriple_iff_realization.mp hft
      exact ⟨hpre, hvh, hcost.trans ((stage1CheckCost_le_sq h).trans_eq (by rw [hcap])),
        hfr2.trans (hfr1.trans hfr₀), hmod1.trans hm2, h01, hiff, halt⟩
  refine ⟨μ, hex.mono (Nat.cast_le.mpr ?_),
    hlaw.trans (uniformOfFinset_goodNodeSeeds_eq_queryGoodOrArb hcr (Nat.zero_le _) hvb hE), hsup⟩
  rw [hcap]
  exact gmLoopCostLe h.two_le_n (gmTopSeedBits_le_cap h)

open scoped Classical in
private theorem gmExistsSampleBridge :
    ∃ (nT C : ℕ) (emit : ∀ {r : ℕ}, Fin r → Fin r → (Fin 80 → Fin r) →
        (Fin (1 + nT + 1) → Fin r) → Cslib.WordRAM.Code .exact r),
      ∀ {r : ℕ} (fr one : Fin r) (src : Fin 80 → Fin r) (tmp : Fin (1 + nT + 1) → Fin r),
        GmLoopDisj fr one src tmp → ¬(emit fr one src tmp).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
          (c : GlobalSampleCtx h) (x : Cslib.WordRAM.Data r),
          let P := canonicalSchedule h
          x.Bounded c.w → 0 + totalSpaceWords h c.w ≤ x.regs fr →
          x.regs ∘ src = encode (gmTrialIn c (workBridgeSeedOffOf P) (bridgeSeedBitsOf P)) →
          TreeMemRep h c.w 0 c.scheme c.st c.padCard x.mem →
          P.IsGoodNodeSeed 0 (gmAltTop h c.w x.mem) (primSetZero P c.S') →
          ∃ μ : PMF (Cslib.WordRAM.Data r),
            ExecCodeDistBounded c.w (x.regs fr) (emit fr one src tmp) x μ
              (((20 * C + 8) * (n * n) : ℕ) : ℝ≥0∞) ∧
            ∀ y ∈ μ.support, y.Bounded c.w ∧ y.regs fr = x.regs fr ∧
              (∀ i, i ≠ fr → i ≠ one → (∀ j, tmp j ≠ i) → y.regs i = x.regs i) ∧
              ModifiesStore gmStage2Fp (coreView h c.w 0 x.mem) (coreView h c.w 0 y.mem) ∧
              gmAltTop h c.w y.mem = gmAltTop h c.w x.mem ∧
              IsGoodBridgeSeed P (gmTheta h c.w y.mem) (gmAo c) (gmAn c y.mem) := by
  obtain ⟨nT, C, emitT, hT⟩ := gmTrialRealizes realizesBounded_gmCheckBridge
  refine ⟨nT, C, fun fr one src tmp =>
    rejectionLoopCode (tmp (Fin.castAdd (nT + 1) 0)) one (emitT fr src tmp),
    fun {r} fr one src tmp hd => ?_⟩
  obtain ⟨hnw, hrun⟩ := hT fr src tmp hd.tmp_inj hd.src_tmp hd.tmp_fr hd.src_fr
  refine ⟨rejectionLoopCode_not_readsWidth hnw,
    fun {_ _ n _ _ _ _ _ h} c x hxb hfr hin hrep hgood => ?_⟩
  let P := canonicalSchedule h
  let d := gmTrialIn c (workBridgeSeedOffOf P) (bridgeSeedBitsOf P)
  have hfr_fbo := canonical_forest_frontier (s := memoryState fr x) hfr
  obtain ⟨hcl_w, _⟩ := canonical_seed_widths_le_w h c.u_fit.le
  have hseed_bd : workBridgeSeedOffOf P + bridgeSeedBitsOf P ≤ forestBitOffOf P :=
    coreStreamCut_mono h (by decide : 20 ≤ 23)
  have hcap : P.cap = n := canonicalSchedule_cap h
  have hAn_eq {m : ℕ → ℕ} (ha : gmAltTop h c.w m = gmAltTop h c.w x.mem) :
      gmAn c m = gmAn c x.mem := funext fun u => by
    dsimp only [gmAn, gmGAlt]
    rw [ha]
  obtain ⟨_, μ, hex, _, hsup⟩ := sampleBits_rejectionLoop
    (trialProg := gmTrialProg gmCheckBridgeProg) (checkProg := gmCheckBridgeProg)
    (TrialPre := GmTrialPre gmCheckBridgeProg GmCheckBridgePre) (CheckPre := GmCheckBridgePre)
    (totalBits := forestBitOffOf P) (streamBase := gmSb h c.w) (seedBitOff := workBridgeSeedOffOf P)
    (seedBits := bridgeSeedBitsOf P) (budget := P.cap * P.cap) emitT fr one src tmp hd.src_tmp
    (hd.tmp_fr _) hd.one_fr hd.src_one hd.tmp_one d (canonicalGlobalScanEnv c 0) x hxb hin rfl
    (fun _ h1 h2 => ⟨h1, h2⟩) (fun x' hb' hi' hp' hv' => hrun c.w d x' hb' hi' hp' hv')
    hseed_bd (hseed_bd.trans_lt (canonical_preForest_ctx h c.u_fit.le).fit_fbo) hfr_fbo
    (gmTheta h c.w) (goodBridgeSeeds P (gmAo c) (gmAn c x.mem))
    (fun _ => gmSampleBridgeSeed_law P (w := c.w) rfl rfl
      ((effChunkBits_le_clmulChunkBits P.cap _).trans hcl_w))
    (uniform_goodBridgeSeeds_ge_half h (gmAo c) (gmAn c x.mem)
      (fun u => (c.st.seeds.card_primSetAt_eq c.wf_pad.goodSeeds _ u).trans_le
        (c.st.seeds.load_bounds_of_allGoodSeeds c.wf_pad.goodSeeds _ u).2)
      (gmCardAn_le_of_good c hgood))
    (fun s => ModifiesStore gmStage2Fp (coreView h c.w 0 x.mem) (coreView h c.w 0 s.mem))
    (ModifiesStore.refl _ _) fun s₀ hwf₀ hm₀ hfr₀ _ s₁ hs₁ => by
      have hfr_0 := hfr.trans_eq hfr₀.symm
      obtain ⟨hfr1, hwf1, hm1⟩ := gmSampleBits_mod h gmStage2Fp .bridgeSeed
        (fun _ => Set.mem_ofPred_eq.mpr (Or.inl rfl)) hwf₀ hfr_0 le_rfl le_rfl hseed_bd
        (fun _ _ _ => Set.mem_ofPred_eq.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) hs₁
      have hmod1 := hm₀.trans hm1
      have halt1 := gmStage2_alt_eq h c.u_fit.le hmod1
      obtain ⟨hpre, hft⟩ := gmCheckBridge_spec c (hfr_0.trans_eq hfr1.symm) hwf1
        (gmGlobal_rep c hrep (gmStage2ToGlobal hmod1)).1 (by rwa [halt1])
      obtain ⟨hvh, hcost, _, hfr2, hm2, h01, hiff, hθ2⟩ := framedTriple_iff_realization.mp hft
      refine ⟨hpre, hvh, hcost.trans ((stage2CheckCost_le_sq h).trans_eq (by rw [hcap])),
        hfr2.trans (hfr1.trans hfr₀), hmod1.trans hm2, h01, ?_, hθ2⟩
      rw [goodBridgeSeeds, Finset.mem_filter]
      rw [hAn_eq halt1] at hiff
      exact hiff.trans (and_iff_right (Finset.mem_univ _)).symm
  refine ⟨μ, hex.mono (Nat.cast_le.mpr (by
      rw [hcap]
      exact gmLoopCostLe h.two_le_n (bridgeSeedBits_le_cap h))), fun y hy => ?_⟩
  obtain ⟨hyb, hyfr, hyreg, hymod, hymem⟩ := hsup y hy
  have halt_y := gmStage2_alt_eq h c.u_fit.le hymod
  exact ⟨hyb, hyfr, hyreg, hymod, halt_y,
    Eq.mpr (congrArg (IsGoodBridgeSeed P (gmTheta h c.w y.mem) (gmAo c)) (hAn_eq halt_y))
      (Finset.mem_filter.mp hymem).2⟩

private def gmSrcTrial {r nTail : ℕ} (work : Fin (81 + nTail) → Fin r)
    (offIdx bitsIdx : Fin 80) (i : Fin 80) : Fin r :=
  if i.val < 78 then work ⟨i.val, by omega⟩
  else if i.val = 78 then work ⟨offIdx.val, by omega⟩
  else work ⟨bitsIdx.val, by omega⟩

private theorem gmSrcTrial_eq {r nTail off bits : ℕ} {regs : Fin r → ℕ}
    {work : Fin (81 + nTail) → Fin r} {po : GlobalPrepOut} {offIdx bitsIdx : Fin 80}
    (hout : ∀ j : Fin 80, regs (work ⟨j.val, by omega⟩) = encGlobalPrepOut po j)
    (hoff : encGlobalPrepOut po offIdx = off) (hbits : encGlobalPrepOut po bitsIdx = bits) :
    regs ∘ gmSrcTrial work offIdx bitsIdx =
      encGlobalTrialInput ⟨po.env, ⟨po.sbStream, po.sbW, po.sbOne⟩, off, bits⟩ := by
  let ti : GlobalTrialInput := ⟨po.env, ⟨po.sbStream, po.sbW, po.sbOne⟩, off, bits⟩
  funext i
  change regs (gmSrcTrial work offIdx bitsIdx i) = encGlobalTrialInput ti i
  by_cases hi : i.val < 75
  · dsimp only [gmSrcTrial]
    rw [ite_eq_left (by omega : i.val < 78)]
    have hki : i = Fin.castAdd 5 ⟨i.val, hi⟩ := Fin.ext rfl
    exact (hout i).trans ((congrArg (encGlobalPrepOut po) hki).trans
      ((encGlobalPrepOut_env po ⟨i.val, hi⟩).trans
        ((encGlobalTrialInput_env ti ⟨i.val, hi⟩).symm.trans
          (congrArg (encGlobalTrialInput ti) hki.symm))))
  · have hsb {k : Fin 80} (j : Fin 3) {v : ℕ} (h1 : encGlobalPrepOut po k = v)
        (h2 : encSampleBitEnv ti.sb j = v) (hk : k = Fin.castAdd 2 (Fin.natAdd 75 j)) :
        encGlobalPrepOut po k = encGlobalTrialInput ti k :=
      h1.trans ((congrArg (encGlobalTrialInput ti) hk).trans
        ((encGlobalTrialInput_sb ti j).trans h2)).symm
    have hcases : i.val = 75 ∨ i.val = 76 ∨ i.val = 77 ∨ i.val = 78 ∨ i.val = 79 := by omega
    rcases hcases with he | he | he | he | he
    · rw [show i = 75 from Fin.ext he]
      exact (hout 75).trans (hsb 0 (encGlobalPrepOut_coord_75 po) rfl rfl)
    · rw [show i = 76 from Fin.ext he]
      exact (hout 76).trans (hsb 1 (encGlobalPrepOut_coord_76 po) rfl rfl)
    · rw [show i = 77 from Fin.ext he]
      exact (hout 77).trans (hsb 2 (encGlobalPrepOut_coord_77 po) rfl rfl)
    · rw [show i = 78 from Fin.ext he]
      exact (hout offIdx).trans (hoff.trans (encGlobalTrialInput_coord_78 ti).symm)
    · rw [show i = 79 from Fin.ext he]
      exact (hout bitsIdx).trans (hbits.trans (encGlobalTrialInput_coord_79 ti).symm)

private theorem gmCanSrcTrial_eq {U V n R p_min q_min p_max q_max r nTail off bits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h)
    {regs : Fin r → ℕ} {work : Fin (81 + nTail) → Fin r} {offIdx bitsIdx : Fin 80}
    (hout : ∀ j : Fin 80,
      regs (work ⟨j.val, by omega⟩) = encGlobalPrepOut (gmCanPrepOut c) j)
    (hoff : encGlobalPrepOut (gmCanPrepOut c) offIdx = off)
    (hbits : encGlobalPrepOut (gmCanPrepOut c) bitsIdx = bits) :
    regs ∘ gmSrcTrial work offIdx bitsIdx = encode (gmTrialIn c off bits) := by
  have h0 := gmSrcTrial_eq (po := gmCanPrepOut c) hout hoff hbits
  have hti : (⟨(gmCanPrepOut c).env,
      ⟨(gmCanPrepOut c).sbStream, (gmCanPrepOut c).sbW, (gmCanPrepOut c).sbOne⟩,
      off, bits⟩ : GlobalTrialInput) = gmTrialIn c off bits := rfl
  have henc (t : GlobalTrialInput) : encGlobalTrialInput t = encode t := rfl
  exact h0.trans ((congrArg encGlobalTrialInput hti).trans (henc (gmTrialIn c off bits)))

private theorem gmCanPrepOut_slots {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h) :
    let P := canonicalSchedule h
    let po := gmCanPrepOut c
    encGlobalPrepOut po 64 = altSeedBaseOffOf P 0 ∧
    encGlobalPrepOut po 78 = P.nodeHashSeedBits 0 ∧
    encGlobalPrepOut po 59 = workBridgeSeedOffOf P ∧
    encGlobalPrepOut po 79 = bridgeSeedBitsOf P := by
  intro P po
  have halt0 : altSeedBaseOffOf P 0 = altSeedRegionOffOf P := by
    simp only [altSeedBaseOffOf, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
  have h78 : po.topSeedBits = P.nodeHashSeedBits 0 := rfl
  have h79 : po.bridgeSeedBits = bridgeSeedBitsOf P := rfl
  exact ⟨(encGlobalPrepOut_env po 64).trans
      ((encGlobalScanEnv_coord_64 po.env).trans halt0.symm),
    (encGlobalPrepOut_coord_78 po).trans h78,
    (encGlobalPrepOut_env po (Fin.castAdd 11 (Fin.natAdd 59 (0 : Fin 5)))).trans
      ((encGlobalScanEnv_br po.env 0).trans (encBridgeTriScalars_coord_0 po.env.br)),
    (encGlobalPrepOut_coord_79 po).trans h79⟩

private theorem gmWorkLoopDisj {r nTail nT : ℕ} (hle : nT + 2 ≤ nTail) {fr : Fin r}
    {work : Fin (81 + nTail) → Fin r} (hwinj : Function.Injective work)
    (hwf : ∀ j, work j ≠ fr) (offIdx bitsIdx : Fin 80) :
    GmLoopDisj fr (work ⟨80, by omega⟩) (gmSrcTrial work offIdx bitsIdx)
      (fun j : Fin (1 + nT + 1) => work ⟨81 + j.val, by omega⟩) := by
  have hne {a b : Fin (81 + nTail)} (h : a.val ≠ b.val) : work a ≠ work b :=
    fun he => h (congrArg Fin.val (hwinj he))
  have hsne (i : Fin 80) (k : Fin (81 + nTail)) (hk : 80 ≤ k.val) :
      gmSrcTrial work offIdx bitsIdx i ≠ work k := by
    dsimp only [gmSrcTrial]
    split_ifs <;> exact hne (by
      dsimp only
      omega)
  exact ⟨slice_inj (off := 81) (k := 1 + nT + 1) hwinj (by omega),
    fun i j => hsne i ⟨81 + j.val, by omega⟩ (show 80 ≤ 81 + j.val by omega), fun _ => hwf _,
    fun i => by
      dsimp only [gmSrcTrial]
      split_ifs <;> exact hwf _,
    hwf _, fun i => hsne i ⟨80, by omega⟩ le_rfl,
    fun j => hne (show 81 + j.val ≠ 80 by omega)⟩

private theorem gmSeqChoose {r w L : ℕ} {β : Type*} {c₁ c₂ : Cslib.WordRAM.Code .exact r}
    {x : Cslib.WordRAM.Data r} {μ₁ : PMF (Cslib.WordRAM.Data r)} {T₁ B₂ : ℝ≥0∞}
    {Q : Cslib.WordRAM.Data r → Prop} (f : Cslib.WordRAM.Data r → β)
    (h₁ : ExecCodeDistBounded w L c₁ x μ₁ T₁)
    (h₂ : ∀ u ∈ μ₁.support, ∃ ν, ExecCodeDistBounded w L c₂ u ν B₂ ∧
      ∀ z ∈ ν.support, f z = f u ∧ Q z) :
    ∃ μ, ExecCodeDistBounded w L (.seq c₁ c₂) x μ (T₁ + B₂) ∧
      μ.map f = μ₁.map f ∧ ∀ z ∈ μ.support, Q z := by
  classical
  let μ₂ (u : Cslib.WordRAM.Data r) := if hu : u ∈ μ₁.support then (h₂ u hu).choose else PMF.pure u
  have hsp (u : Cslib.WordRAM.Data r) (hu : u ∈ μ₁.support) :
      ExecCodeDistBounded w L c₂ u (μ₂ u) B₂ ∧ ∀ z ∈ (μ₂ u).support, f z = f u ∧ Q z := by
    dsimp only [μ₂]
    rw [dite_eq_left hu]
    exact (h₂ u hu).choose_spec
  refine ⟨μ₁.bind μ₂, h₁.seq_const (fun u hu => (hsp u hu).1) (fun _ _ => le_rfl),
    (PMF.map_bind μ₁ μ₂ f).trans
      ((Cslib.Probability.PMF.bind_congr_on_support μ₁ _ (fun u => (μ₂ u).map fun _ => f u)
        fun u hu => Cslib.Probability.PMF.map_congr_on_support (μ₂ u) f (fun _ => f u)
          fun z hz => ((hsp u hu).2 z hz).1).trans
        (Cslib.Probability.PMF.bind_map_const μ₁ μ₂ f)), fun z hz => ?_⟩
  obtain ⟨u, hu, hzu⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  exact ((hsp u hu).2 z hzu).2

private theorem gmExistsPrepCode :
    ∃ (nP Cp : ℕ) (emit : ∀ {r : ℕ}, Fin r → (Fin 72 → Fin r) →
        (Fin (80 + nP + 1) → Fin r) → Cslib.WordRAM.Code .exact r),
      ∀ {r : ℕ} (fr : Fin r) (src : Fin 72 → Fin r) (tmp : Fin (80 + nP + 1) → Fin r),
        Function.Injective tmp → (∀ i j, src i ≠ tmp j) →
        (∀ j, tmp j ≠ fr) → (∀ i, src i ≠ fr) →
        ¬(emit fr src tmp).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
          (c : GlobalSampleCtx h) (x : Cslib.WordRAM.Data r),
          x.Bounded c.w → 0 + totalSpaceWords h c.w ≤ x.regs fr →
          x.regs ∘ src = encode (gmCanRawIn c) →
          TreeMemRep h c.w 0 c.scheme c.st c.padCard x.mem →
          ∃ y : Cslib.WordRAM.Data r,
            ExecBounded c.w (x.regs fr) (emit fr src tmp) x y (49 * Cp) ∧
            y.regs fr = x.regs fr ∧ y.mem = x.mem ∧
            (∀ j : Fin 80, y.regs (tmp (Fin.castAdd (nP + 1) j)) =
              encGlobalPrepOut (gmCanPrepOut c) j) ∧
            ∀ i, i ≠ fr → (∀ j, tmp j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨nP, Cp, emitP, hP⟩ := realizesBounded_gmPrep
  refine ⟨nP, Cp, emitP, fun {r} fr src tmp hti hst htf hsf => ?_⟩
  obtain ⟨hnw, hrun⟩ := hP fr src tmp hti hst htf hsf
  refine ⟨hnw, fun {_ _ _ _ _ _ _ _ h} c x hxb hfr hin hrep => ?_⟩
  obtain ⟨hpre, hft⟩ := gmPrep_spec c (s := memoryState fr x) hfr hrep
  obtain ⟨hvh, hcost, _, hres, hst'⟩ := framedTriple_iff_realization.mp hft
  obtain ⟨y, hex, hms, hout, hreg⟩ := hrun c.w (gmCanRawIn c) x hxb hin hpre hvh
  have hms' : memoryState fr y = memoryState fr x :=
    hms.trans ((Realization.clientState_width c.w _ _).trans hst')
  have hy_fr : y.regs fr = x.regs fr := congrArg Memory.State.frontier hms'
  exact ⟨y, (hex.mono_bound hy_fr.le).mono ((Nat.mul_le_mul_left Cp
      (Nat.add_le_add_right (Nat.add_le_add_right hcost 0) 1)).trans_eq (Nat.mul_comm Cp 49)),
    hy_fr, congrArg Memory.State.mem hms',
    fun j => (hout j).trans (congrArg (fun o => encGlobalPrepOut o j)
      ((Realization.clientResult_width c.w _ _).trans hres)), hreg⟩

private theorem gmExistsSampleGlobalFlat :
    ∃ (nTail cFlat : ℕ) (emit : ∀ {r : ℕ}, Fin r → (Fin 72 → Fin r) →
        (Fin (81 + nTail) → Fin r) → Cslib.WordRAM.Code .exact r),
      ∀ {r : ℕ} (fr : Fin r) (srcP : Fin 72 → Fin r) (work : Fin (81 + nTail) → Fin r),
        Function.Injective work → (∀ i j, srcP i ≠ work j) →
        (∀ j, work j ≠ fr) → (∀ i, srcP i ≠ fr) →
        ¬(emit fr srcP work).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
          (c : GlobalSampleCtx h) (x : Cslib.WordRAM.Data r),
          let P := canonicalSchedule h
          x.Bounded c.w → 0 + totalSpaceWords h c.w ≤ x.regs fr →
          x.regs ∘ srcP = encode (gmCanRawIn c) →
          TreeMemRep h c.w 0 c.scheme c.st c.padCard x.mem →
          ∃ μ : PMF (Cslib.WordRAM.Data r),
            ExecCodeDistBounded c.w (x.regs fr) (emit fr srcP work) x μ
              ((cFlat * (n * n) : ℕ) : ℝ≥0∞) ∧
            μ.map (fun z => gmAltTop h c.w z.mem) =
              Cslib.OracleComp.evalWith (P.goodSeedLaw (canonicalSchedule_concentrationReady h))
                (P.queryGoodOrArb 0 (Nat.zero_le _) (primSetZero P c.S')) ∧
            ∀ z ∈ μ.support,
              (∀ i, i ≠ fr → (∀ j, work j ≠ i) → z.regs i = x.regs i) ∧
              ModifiesStore (globalSampleFootprint P)
                (coreView h c.w 0 x.mem) (coreView h c.w 0 z.mem) ∧
              P.IsGoodNodeSeed 0 (gmAltTop h c.w z.mem) (primSetZero P c.S') ∧
              IsGoodBridgeSeed P (gmTheta h c.w z.mem) (gmAo c) (gmAn c z.mem) := by
  obtain ⟨nP, Cp, emitP, hP⟩ := gmExistsPrepCode
  obtain ⟨nT1, C1, emit1, h1⟩ := gmExistsSampleTopAlt
  obtain ⟨nT2, C2, emit2, h2⟩ := gmExistsSampleBridge
  let nTail := max nP (max (nT1 + 2) (nT2 + 2))
  refine ⟨nTail, 49 * Cp + (20 * C1 + 8) + (20 * C2 + 8), fun fr srcP work =>
    .seq (emitP fr srcP fun j => work ⟨j.val, by omega⟩)
      (.seq (emit1 fr (work ⟨80, by omega⟩) (gmSrcTrial work 64 78)
          fun j => work ⟨81 + j.val, by omega⟩)
        (emit2 fr (work ⟨80, by omega⟩) (gmSrcTrial work 59 79)
          fun j => work ⟨81 + j.val, by omega⟩)),
    fun {r} fr srcP work hwinj hsw hwf hsf => ?_⟩
  obtain ⟨hnwP, hrunP⟩ := hP fr srcP (fun j => work ⟨j.val, by omega⟩)
    (fun _ _ he => Fin.ext (Fin.mk.inj (hwinj he)))
    (fun i j => hsw i _) (fun _ => hwf _) hsf
  obtain ⟨hnw1, hrun1⟩ := h1 fr (work ⟨80, by omega⟩) (gmSrcTrial work 64 78)
    (fun j => work ⟨81 + j.val, by omega⟩) (gmWorkLoopDisj (by omega) hwinj hwf 64 78)
  obtain ⟨hnw2, hrun2⟩ := h2 fr (work ⟨80, by omega⟩) (gmSrcTrial work 59 79)
    (fun j => work ⟨81 + j.val, by omega⟩) (gmWorkLoopDisj (by omega) hwinj hwf 59 79)
  refine ⟨fun hr => hr.elim hnwP fun ho => ho.elim hnw1 hnw2,
    fun {_ _ n _ _ _ _ _ h} c x hxb hfr hin hrep => ?_⟩
  let P := canonicalSchedule h
  obtain ⟨y, hexP', hy_fr, hy_mem, hout', hregP⟩ := hrunP c x hxb hfr hin hrep
  have hrep_y : TreeMemRep h c.w 0 c.scheme c.st c.padCard y.mem := by rwa [hy_mem]
  have hout0 (j : Fin 80) :
      y.regs (work ⟨j.val, by omega⟩) = encGlobalPrepOut (gmCanPrepOut c) j := hout' j
  obtain ⟨h64, h78, h59, h79⟩ := gmCanPrepOut_slots c
  have hin1 := gmCanSrcTrial_eq c (regs := y.regs) (work := work) hout0 h64 h78
  obtain ⟨μ₁, hex1, hlaw1, hsup1⟩ := hrun1 c y (hexP'.bounded hxb) (hfr.trans_eq hy_fr.symm)
    hin1 hrep_y
  obtain ⟨μ, hex12, hlaw12, hsup12⟩ := gmSeqChoose (B₂ := (((20 * C2 + 8) * (n * n) : ℕ) : ℝ≥0∞))
    (c₂ := emit2 fr (work ⟨80, by omega⟩) (gmSrcTrial work 59 79)
      fun j => work ⟨81 + j.val, by omega⟩)
    (Q := fun z => (∀ i, i ≠ fr → (∀ j, work j ≠ i) → z.regs i = x.regs i) ∧
      ModifiesStore (globalSampleFootprint P) (coreView h c.w 0 x.mem) (coreView h c.w 0 z.mem) ∧
      P.IsGoodNodeSeed 0 (gmAltTop h c.w z.mem) (primSetZero P c.S') ∧
      IsGoodBridgeSeed P (gmTheta h c.w z.mem) (gmAo c) (gmAn c z.mem))
    (fun z => gmAltTop h c.w z.mem) (hex1.mono_bound hy_fr.le) fun u hu => by
      obtain ⟨hub, hufr, hru, hmu, hgu⟩ := hsup1 u hu
      have hin2 := gmCanSrcTrial_eq c (regs := u.regs) (work := work)
        (fun j => (hru (work ⟨j.val, by omega⟩) (hwf _)
          (fun he => absurd (Fin.mk.inj (hwinj he)) (show j.val ≠ 80 by omega))
          (fun k he => absurd (Fin.mk.inj (hwinj he)) (show 81 + k.val ≠ j.val by omega))).trans
          (hout0 j)) h59 h79
      obtain ⟨ν, hex2, hsup2⟩ := hrun2 c u hub (hfr.trans_eq (hufr.trans hy_fr).symm) hin2
        (gmGlobal_rep c hrep_y (gmStage1ToGlobal hmu)).1 hgu
      rw [hy_mem] at hmu
      refine ⟨ν, hex2.mono_bound (hufr.trans hy_fr).le, fun z hz => ?_⟩
      obtain ⟨_, _, hrz, hmz, haz, hbz⟩ := hsup2 z hz
      exact ⟨haz, fun i hif hiw => (hrz i hif (hiw _).symm fun _ => hiw _).trans
          ((hru i hif (hiw _).symm fun _ => hiw _).trans (hregP i hif fun _ => hiw _)),
        (gmStage1ToGlobal hmu).trans (gmStage2ToGlobal hmz), by rwa [haz], hbz⟩
  refine ⟨μ, ((ExecCodeDistBounded.of_execBounded hexP').seq_pure hex12).mono ?_,
    hlaw12.trans hlaw1, hsup12⟩
  rw [← Nat.cast_add, ← Nat.cast_add]
  have hcp := Nat.le_mul_of_pos_right (49 * Cp)
    ((Nat.one_le_of_lt h.two_le_n).trans (Nat.le_mul_self n))
  exact Nat.cast_le.mpr (by
    simp only [Nat.add_mul]
    omega)

/-! ## Section 4: Two-Port `coreSig` Prologue and Public Emitter -/

private def gmCfgSlots (i : Fin 64) : ℕ :=
  match i.val with
  | 0 => 33 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 7 | 7 => 8
  | 8 => 9 | 9 => 10 | 10 => 11 | 11 => 12 | 12 => 13 | 13 => 14 | 14 => 15 | 15 => 42
  | 16 => 24 | 17 => 43 | 18 => 44 | 19 => 45 | 20 => 46 | 21 => 47 | 22 => 16 | 23 => 48
  | 24 => 71 | 25 => 57 | 26 => 58 | 27 => 74 | 28 => 55 | 29 => 17 | 30 => 75 | 31 => 72
  | k + 32 =>
    match k with
    | 0 => 73 | 1 => 79 | 2 => 23 | 3 => 37 | 4 => 38 | 5 => 39 | 6 => 40 | 7 => 18
    | 8 => 19 | 9 => 1 | 10 => 53 | 11 => 54 | 12 => 25 | 13 => 82 | 14 => 89 | 15 => 90
    | 16 => 91 | 17 => 83 | 18 => 0 | 19 => 64 | 20 => 31 | 21 => 22 | 22 => 80 | 23 => 92
    | 24 => 41 | 25 => 29 | 26 => 81 | 27 => 65 | 28 => 86 | 29 => 87 | 30 => 88 | _ => 84

private def gmSrcPrep {r nTail : ℕ} (src : Fin 3 → Fin r) (tmp : Fin (146 + nTail) → Fin r)
    (i : Fin 72) : Fin r :=
  if i.val < 14 then tmp ⟨i.val + 1, by omega⟩
  else if i.val = 14 ∨ i.val = 36 ∨ i.val = 45 then tmp ⟨1, by omega⟩
  else if i.val = 15 ∨ i.val = 37 then tmp ⟨2, by omega⟩
  else if i.val < 36 then tmp ⟨i.val - 1, by omega⟩
  else if i.val = 38 then tmp ⟨35, by omega⟩
  else if i.val = 39 then tmp ⟨64, by omega⟩
  else if i.val < 45 then tmp ⟨i.val - 4, by omega⟩
  else if i.val < 69 then tmp ⟨i.val - 5, by omega⟩
  else src ⟨i.val - 69, by omega⟩

private theorem gmSrcPrep_lo {U V n R p_min q_min p_max q_max r nTail : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h)
    {regs : Fin r → ℕ} {src : Fin 3 → Fin r} {tmp : Fin (146 + nTail) → Fin r}
    (ht : ∀ k : Fin 64, regs (tmp ⟨k.val, by omega⟩) = canonicalCfgWord h c.w (gmCfgSlots k))
    (j : Fin 36) :
    regs (gmSrcPrep src tmp ⟨j.val, by omega⟩) =
      encGlobalRawIn (gmCanRawIn c) ⟨j.val, by omega⟩ := by
  let p := gmCanRawIn c
  have hfe {k : Fin 72} {i : Fin 14} {v} (h1 : encRootForestEnv p.fe i = v)
      (hk : k = Fin.castAdd 58 i) : v = encGlobalRawIn p k :=
    ((congrArg (encGlobalRawIn p) hk).trans ((encGlobalRawIn_fe p i).trans h1)).symm
  have hls {k : Fin 72} {i : Fin 22} {v} (h1 : encLeafStageEnv p.ls i = v)
      (hk : k = Fin.castAdd 36 (Fin.natAdd 14 i)) : v = encGlobalRawIn p k :=
    ((congrArg (encGlobalRawIn p) hk).trans ((encGlobalRawIn_ls p i).trans h1)).symm
  have hmm {k : Fin 72} {i : Fin 9} {v} (h1 : encMinimapEnv p.ls.mm i = v)
      (hk : k = Fin.castAdd 49 (Fin.natAdd 14 i)) : v = encGlobalRawIn p k :=
    hls ((encLeafStageEnv_mm p.ls i).trans h1) hk
  change regs (gmSrcPrep src tmp ⟨j.val, by omega⟩) = encGlobalRawIn p ⟨j.val, by omega⟩
  exact match j with
    | ⟨0, _⟩ => (ht 1).trans (hfe (encRootForestEnv_coord_0 p.fe) rfl)
    | ⟨1, _⟩ => (ht 2).trans (hfe (encRootForestEnv_coord_1 p.fe) rfl)
    | ⟨2, _⟩ => (ht 3).trans (hfe (encRootForestEnv_coord_2 p.fe) rfl)
    | ⟨3, _⟩ => (ht 4).trans (hfe (encRootForestEnv_coord_3 p.fe) rfl)
    | ⟨4, _⟩ => (ht 5).trans (hfe (encRootForestEnv_coord_4 p.fe) rfl)
    | ⟨5, _⟩ => (ht 6).trans (hfe (encRootForestEnv_coord_5 p.fe) rfl)
    | ⟨6, _⟩ => (ht 7).trans (hfe (encRootForestEnv_coord_6 p.fe) rfl)
    | ⟨7, _⟩ => (ht 8).trans (hfe (encRootForestEnv_coord_7 p.fe) rfl)
    | ⟨8, _⟩ => (ht 9).trans (hfe (encRootForestEnv_coord_8 p.fe) rfl)
    | ⟨9, _⟩ => (ht 10).trans (hfe (encRootForestEnv_coord_9 p.fe) rfl)
    | ⟨10, _⟩ => (ht 11).trans (hfe (encRootForestEnv_coord_10 p.fe) rfl)
    | ⟨11, _⟩ => (ht 12).trans (hfe (encRootForestEnv_coord_11 p.fe) rfl)
    | ⟨12, _⟩ => (ht 13).trans (hfe (encRootForestEnv_coord_12 p.fe) rfl)
    | ⟨13, _⟩ => (ht 14).trans (hfe (encRootForestEnv_coord_13 p.fe) rfl)
    | ⟨14, _⟩ => (ht 1).trans (hmm (encMinimapEnv_coord_0 p.ls.mm) rfl)
    | ⟨15, _⟩ => (ht 2).trans (hmm (encMinimapEnv_coord_1 p.ls.mm) rfl)
    | ⟨16, _⟩ => (ht 15).trans (hmm (encMinimapEnv_coord_2 p.ls.mm) rfl)
    | ⟨17, _⟩ => (ht 16).trans (hmm (encMinimapEnv_coord_3 p.ls.mm) rfl)
    | ⟨18, _⟩ => (ht 17).trans (hmm (encMinimapEnv_coord_4 p.ls.mm) rfl)
    | ⟨19, _⟩ => (ht 18).trans (hmm (encMinimapEnv_coord_5 p.ls.mm) rfl)
    | ⟨20, _⟩ => (ht 19).trans (hmm (encMinimapEnv_coord_6 p.ls.mm) rfl)
    | ⟨21, _⟩ => (ht 20).trans (hmm (encMinimapEnv_coord_7 p.ls.mm) rfl)
    | ⟨22, _⟩ => (ht 21).trans (hmm (encMinimapEnv_coord_8 p.ls.mm) rfl)
    | ⟨23, _⟩ => (ht 22).trans (hls (encLeafStageEnv_coord_9 p.ls) rfl)
    | ⟨24, _⟩ => (ht 23).trans (hls (encLeafStageEnv_coord_10 p.ls) rfl)
    | ⟨25, _⟩ => (ht 24).trans (hls (encLeafStageEnv_coord_11 p.ls) rfl)
    | ⟨26, _⟩ => (ht 25).trans (hls (encLeafStageEnv_coord_12 p.ls) rfl)
    | ⟨27, _⟩ => (ht 26).trans (hls (encLeafStageEnv_coord_13 p.ls) rfl)
    | ⟨28, _⟩ => (ht 27).trans (hls (encLeafStageEnv_coord_14 p.ls) rfl)
    | ⟨29, _⟩ => (ht 28).trans (hls (encLeafStageEnv_coord_15 p.ls) rfl)
    | ⟨30, _⟩ => (ht 29).trans (hls (encLeafStageEnv_coord_16 p.ls) rfl)
    | ⟨31, _⟩ => (ht 30).trans (hls (encLeafStageEnv_coord_17 p.ls) rfl)
    | ⟨32, _⟩ => (ht 31).trans (hls (encLeafStageEnv_coord_18 p.ls) rfl)
    | ⟨33, _⟩ => (ht 32).trans (hls (encLeafStageEnv_coord_19 p.ls) rfl)
    | ⟨34, _⟩ => (ht 33).trans (hls (encLeafStageEnv_coord_20 p.ls) rfl)
    | ⟨35, _⟩ => (ht 34).trans (hls (encLeafStageEnv_coord_21 p.ls) rfl)
    | ⟨m + 36, hj⟩ => absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 36 m))

private theorem gmSrcPrep_hi {U V n R p_min q_min p_max q_max r nTail : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h)
    {regs : Fin r → ℕ} {src : Fin 3 → Fin r} {tmp : Fin (146 + nTail) → Fin r}
    (ht : ∀ k : Fin 64, regs (tmp ⟨k.val, by omega⟩) = canonicalCfgWord h c.w (gmCfgSlots k))
    (hz : regs (tmp ⟨64, by omega⟩) = 0)
    (hs : ∀ k : Fin 3, regs (src k) = encGlobalSampleArgs ⟨c.opMode, c.tag, c.idx⟩ k)
    (j : Fin 36) :
    regs (gmSrcPrep src tmp ⟨36 + j.val, by omega⟩) =
      encGlobalRawIn (gmCanRawIn c) ⟨36 + j.val, by omega⟩ := by
  let p := gmCanRawIn c
  have hde {k : Fin 72} {i : Fin 9} {v} (h1 : encDescLookupEnv p.de i = v)
      (hk : k = Fin.castAdd 27 (Fin.natAdd 36 i)) : v = encGlobalRawIn p k :=
    ((congrArg (encGlobalRawIn p) hk).trans ((encGlobalRawIn_de p i).trans h1)).symm
  have hsc := encSharedEvalScalars_of_cfg h
    (fun i : Fin 7 => regs (gmSrcPrep src tmp ⟨36 + i.val, by omega⟩))
    (ht 1) (ht 2) (ht 35) hz (ht 36) (ht 37) (ht 38)
  have hsc' (i : Fin 7) {k : Fin 72} (hk : k = Fin.castAdd 29 (Fin.natAdd 36 i)) :
      regs (gmSrcPrep src tmp ⟨36 + i.val, by omega⟩) = encGlobalRawIn p k :=
    (hsc i).trans (hde (encDescLookupEnv_sc p.de i) hk)
  have hsp {k : Fin 72} {i : Fin 5} {v} (h1 : encLeafSpillParams p.spRaw i = v)
      (hk : k = Fin.castAdd 22 (Fin.natAdd 45 i)) : v = encGlobalRawIn p k :=
    ((congrArg (encGlobalRawIn p) hk).trans ((encGlobalRawIn_spRaw p i).trans h1)).symm
  have hbr {k : Fin 72} {i : Fin 5} {v} (h1 : encBridgeTriScalars p.br i = v)
      (hk : k = Fin.castAdd 17 (Fin.natAdd 50 i)) : v = encGlobalRawIn p k :=
    ((congrArg (encGlobalRawIn p) hk).trans ((encGlobalRawIn_br p i).trans h1)).symm
  have hc (s : Fin 64) {k : Fin 72}
      (he : encGlobalRawIn p k = canonicalCfgWord h c.w (gmCfgSlots s)) :
      regs (tmp ⟨s.val, by omega⟩) = encGlobalRawIn p k := (ht s).trans he.symm
  have ha (i : Fin 3) {k : Fin 72} (hk : k = Fin.natAdd 69 i) :
      regs (src i) = encGlobalRawIn p k :=
    (hs i).trans ((congrArg (encGlobalRawIn p) hk).trans (encGlobalRawIn_args p i)).symm
  change regs (gmSrcPrep src tmp ⟨36 + j.val, by omega⟩) = encGlobalRawIn p ⟨36 + j.val, by omega⟩
  exact match j with
    | ⟨0, _⟩ => hsc' 0 rfl | ⟨1, _⟩ => hsc' 1 rfl | ⟨2, _⟩ => hsc' 2 rfl | ⟨3, _⟩ => hsc' 3 rfl
    | ⟨4, _⟩ => hsc' 4 rfl | ⟨5, _⟩ => hsc' 5 rfl | ⟨6, _⟩ => hsc' 6 rfl
    | ⟨7, _⟩ => (ht 39).trans (hde (encDescLookupEnv_coord_7 p.de) rfl)
    | ⟨8, _⟩ => (ht 40).trans (hde (encDescLookupEnv_coord_8 p.de) rfl)
    | ⟨9, _⟩ => (ht 1).trans (hsp (encLeafSpillParams_coord_0 p.spRaw) rfl)
    | ⟨10, _⟩ => (ht 41).trans (hsp (encLeafSpillParams_coord_1 p.spRaw) rfl)
    | ⟨11, _⟩ => (ht 42).trans (hsp (encLeafSpillParams_coord_2 p.spRaw) rfl)
    | ⟨12, _⟩ => (ht 43).trans (hsp (encLeafSpillParams_coord_3 p.spRaw) rfl)
    | ⟨13, _⟩ => (ht 44).trans (hsp (encLeafSpillParams_coord_4 p.spRaw) rfl)
    | ⟨14, _⟩ => (ht 45).trans (hbr (encBridgeTriScalars_coord_0 p.br) rfl)
    | ⟨15, _⟩ => (ht 46).trans (hbr (encBridgeTriScalars_coord_1 p.br) rfl)
    | ⟨16, _⟩ => (ht 47).trans (hbr (encBridgeTriScalars_coord_2 p.br) rfl)
    | ⟨17, _⟩ => (ht 48).trans (hbr (encBridgeTriScalars_coord_3 p.br) rfl)
    | ⟨18, _⟩ => (ht 49).trans (hbr (encBridgeTriScalars_coord_4 p.br) rfl)
    | ⟨19, _⟩ => hc 50 (encGlobalRawIn_coord_55 p) | ⟨20, _⟩ => hc 51 (encGlobalRawIn_coord_56 p)
    | ⟨21, _⟩ => hc 52 (encGlobalRawIn_coord_57 p) | ⟨22, _⟩ => hc 53 (encGlobalRawIn_coord_58 p)
    | ⟨23, _⟩ => hc 54 (encGlobalRawIn_coord_59 p) | ⟨24, _⟩ => hc 55 (encGlobalRawIn_coord_60 p)
    | ⟨25, _⟩ => hc 56 (encGlobalRawIn_coord_61 p) | ⟨26, _⟩ => hc 57 (encGlobalRawIn_coord_62 p)
    | ⟨27, _⟩ => hc 58 (encGlobalRawIn_coord_63 p) | ⟨28, _⟩ => hc 59 (encGlobalRawIn_coord_64 p)
    | ⟨29, _⟩ => hc 60 (encGlobalRawIn_coord_65 p) | ⟨30, _⟩ => hc 61 (encGlobalRawIn_coord_66 p)
    | ⟨31, _⟩ => hc 62 (encGlobalRawIn_coord_67 p) | ⟨32, _⟩ => hc 63 (encGlobalRawIn_coord_68 p)
    | ⟨33, _⟩ => ha 0 rfl | ⟨34, _⟩ => ha 1 rfl | ⟨35, _⟩ => ha 2 rfl
    | ⟨m + 36, hj⟩ => absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 36 m))

private def gmPrologue {r nTail : ℕ} (tmp : Fin (146 + nTail) → Fin r) :
    AddressSpace.Code coreSig .exact r :=
  .seq (emitCfgWords 64 gmCfgSlots (fun i => tmp ⟨i.val, by omega⟩))
    (.op (.const (tmp ⟨64, by omega⟩) 0))

private theorem gmPrologue_exec {U V n R p_min q_min p_max q_max r nTail : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h)
    {src : Fin 3 → Fin r} {tmp : Fin (146 + nTail) → Fin r}
    (htmp : Function.Injective tmp) (hdisj : ∀ i j, src i ≠ tmp j)
    (x : AddressSpace.Data CorePort r) (hx : x.Bounded c.w)
    (hcfg : CfgRep h c.w (x.addressSpaces .cfg))
    (hin : x.regs ∘ src = encode (⟨c.opMode, c.tag, c.idx⟩ : GlobalSampleArgs)) :
    ∃ x₁ : AddressSpace.Data CorePort r,
      CoreStep c.w (totalSpaceWords h c.w) tmp (gmPrologue tmp) x x₁ 129 ∧
      x₁.addressSpaces = x.addressSpaces ∧
      x₁.regs (tmp ⟨0, by omega⟩) = totalSpaceWords h c.w ∧
      x₁.regs ∘ gmSrcPrep src tmp = encode (gmCanRawIn c) := by
  obtain ⟨mid, hload, hmid_as, hmid_out⟩ := loadCfg_step (L := totalSpaceWords h c.w)
    h c.u_fit.le c.v_fit.le gmCfgSlots (by decide) htmp (by omega) hx hcfg
  let i64 : Fin (146 + nTail) := ⟨64, by omega⟩
  let x₁ := mid.set (tmp i64) 0
  have hstep := hload.setOp i64 (CodeExecPeak.const (d := tmp i64) (fits_zero c.w))
  have ht (k : Fin 64) : x₁.regs (tmp ⟨k.val, by omega⟩) =
      canonicalCfgWord h c.w (gmCfgSlots k) :=
    (Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne k.isLt.ne)) _ _).trans (hmid_out k)
  have hsrc : x₁.regs ∘ gmSrcPrep src tmp = encode (gmCanRawIn c) := funext fun i => by
    change x₁.regs (gmSrcPrep src tmp i) = encGlobalRawIn (gmCanRawIn c) i
    by_cases h36 : i.val < 36
    · exact gmSrcPrep_lo c ht ⟨i.val, h36⟩
    · rw [show i = ⟨36 + (i.val - 36), by omega⟩ from Fin.ext (by
        dsimp only
        omega)]
      exact gmSrcPrep_hi c ht (Function.update_self (tmp i64) 0 _)
        (fun k => (hstep.regs_eq (src k) fun j => (hdisj k j).symm).trans (congrFun hin k))
        ⟨i.val - 36, by omega⟩
  exact ⟨x₁, hstep, hmid_as, ht 0, hsrc⟩

/-- Memory-only postcondition of `exists_sampleGlobalSeeds_core` on `CorePort.core` (`base = 0`). -/
structure GlobalSampleMemPost {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    (c : GlobalSampleCtx h) (mem mem' : ℕ → ℕ) : Prop where
  /-- Writes inside `coreView h c.w 0` are confined to `globalSampleFootprint P`. -/
  mod_store : ModifiesStore (globalSampleFootprint (canonicalSchedule h))
    (coreView h c.w 0 mem) (coreView h c.w 0 mem')
  /-- Every word at or above `totalSpaceWords h c.w` is untouched. -/
  tail_eq : ∀ a, totalSpaceWords h c.w ≤ a → mem' a = mem a
  /-- Full-tree `TreeMemRep` is preserved. -/
  tree_rep : TreeMemRep h c.w 0 c.scheme c.st c.padCard mem'
  /-- Root-forest amortized potential is unchanged. -/
  pot_eq : rootForestPot (canonicalTreeLayout h c.w 0).fe mem' =
    rootForestPot (canonicalTreeLayout h c.w 0).fe mem
  /-- Sampled alternate level-`0` seed is good for `primSetZero P c.S'`. -/
  top_good :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h c.w 0).mm.streamBase
    P.IsGoodNodeSeed 0 (extractNodeSeed P 0 sb (altSeedBaseOffOf P 0) P.cap c.w mem')
      (primSetZero P c.S')
  /-- Sampled bridge seed balances every old root set `Ao u` (from `P.paddedDom c.d` under
  `c.st.seeds`) and every new root set `An u` (from `c.S'` under `s₀'`). -/
  bridge_good :
    let P := canonicalSchedule h
    let h1d := Nat.one_le_of_lt P.two_le_depth
    let sb := (canonicalTreeLayout h c.w 0).mm.streamBase
    let gAlt := replaceSeedRow c.st.seeds 0 fun _ =>
      extractNodeSeed P 0 sb (altSeedBaseOffOf P 0) P.cap c.w mem'
    IsGoodBridgeSeed P (extractBridgeSeed P sb (workBridgeSeedOffOf P) P.cap c.w mem')
      (fun u => c.st.seeds.primSetAt (P.paddedDom c.d) 1 h1d u)
      (fun u => gAlt.primSetAt c.S' 1 h1d u)

/-- Parameter-free, width-free (`¬ReadsWidth`) two-port `coreSig` emitter for global-rehash Stage 1
(`s₀'` into `CoreRegion.altSeeds` level `0`) and Stage 2 (`θ` into `CoreRegion.bridgeSeed`). Loads
`totalSpaceWords h c.w` (slot `33`) and `63` static `base = 0` configuration words from
`CorePort.cfg` in `129` steps, runs with exact initial-frontier peaks in at most `cTot * (n * n)`
expected steps, realizes the exact `queryGoodOrArb` law on `s₀'`, and establishes
`GlobalSampleMemPost` on every supported outcome. Source registers in `src` may alias. -/
theorem exists_sampleGlobalSeeds_core :
    ∃ (nScr cTot : ℕ)
      (emit : ∀ {r : ℕ}, (Fin 3 → Fin r) → (Fin nScr → Fin r) →
        Cslib.WordRAM.AddressSpace.Code coreSig .exact r),
      ∀ {r : ℕ} (src : Fin 3 → Fin r) (tmp : Fin nScr → Fin r),
        Function.Injective tmp → (∀ i j, src i ≠ tmp j) →
        ¬(emit src tmp).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max : ℕ}
          {h : ValidRegime U V n R p_min q_min p_max q_max}
          (c : GlobalSampleCtx h) (x : Cslib.WordRAM.AddressSpace.Data CorePort r),
          let P := canonicalSchedule h
          let sb := (canonicalTreeLayout h c.w 0).mm.streamBase
          let xc := x.addressSpaces .core
          x.Bounded c.w → CfgRep h c.w (x.addressSpaces .cfg) →
          xc.width = c.w → totalSpaceWords h c.w ≤ xc.frontier →
          x.regs ∘ src = encode (⟨c.opMode, c.tag, c.idx⟩ : GlobalSampleArgs) →
          TreeMemRep h c.w 0 c.scheme c.st c.padCard xc.mem →
          ∃ μ : PMF (Cslib.WordRAM.AddressSpace.Data CorePort r),
            CodeExecDist c.w (emit src tmp) x (fun t => (x.addressSpaces t).frontier)
              ((cTot * (n * n) : ℕ) : ℝ≥0∞) μ ∧
            μ.map (fun z => extractNodeSeed P 0 sb (altSeedBaseOffOf P 0) P.cap c.w
                (z.addressSpaces .core).mem) =
              Cslib.OracleComp.evalWith (P.goodSeedLaw (canonicalSchedule_concentrationReady h))
                (P.queryGoodOrArb 0 (Nat.zero_le _) (primSetZero P c.S')) ∧
            ∀ z ∈ μ.support,
              let zc := z.addressSpaces .core
              z.Bounded c.w ∧ z.addressSpaces .cfg = x.addressSpaces .cfg ∧
              zc.width = c.w ∧ zc.frontier = xc.frontier ∧
              (∀ i, (∀ j, tmp j ≠ i) → z.regs i = x.regs i) ∧
              GlobalSampleMemPost c xc.mem zc.mem := by
  obtain ⟨nTail, cFlat, emitF, hF⟩ := gmExistsSampleGlobalFlat
  refine ⟨146 + nTail, 129 + cFlat, fun src tmp =>
    .seq (gmPrologue tmp) (AddressSpace.Code.ofCode .core rfl
      (emitF (tmp ⟨0, by omega⟩) (gmSrcPrep src tmp) (fun j => tmp ⟨65 + j.val, by omega⟩))),
    fun {r} src tmp htmp hdisj => ?_⟩
  have hsne (i : Fin 72) (k : Fin (146 + nTail)) (hk : k.val = 0 ∨ 65 ≤ k.val) :
      gmSrcPrep src tmp i ≠ tmp k := by
    dsimp only [gmSrcPrep]
    split_ifs <;> first | exact hdisj _ _ | exact htmp.ne (Fin.ne_of_val_ne (by
      dsimp only
      omega))
  obtain ⟨hnw, hrun⟩ := hF (tmp ⟨0, by omega⟩) (gmSrcPrep src tmp)
    (fun j => tmp ⟨65 + j.val, by omega⟩)
    (slice_inj (off := 65) (k := 81 + nTail) htmp (by omega))
    (fun i j => hsne i ⟨65 + j.val, by omega⟩ (Or.inr (Nat.le_add_right _ _)))
    (fun j => htmp.ne (Fin.ne_of_val_ne (show 65 + j.val ≠ 0 by omega)))
    (fun i => hsne i ⟨0, by omega⟩ (Or.inl rfl))
  refine ⟨nrw_seq (nrw_seq (emitCfgWords_not_readsWidth _ _ _) (mt (readsWidth_op _).mp id))
      (mt (readsWidth_ofCode ..).mp hnw),
    fun {_ _ n _ _ _ _ _ h} c x hx hcfg hwidth hfr_ge hin hrep => ?_⟩
  obtain ⟨x₁, hstep, hx₁s, hfr_eq, hsrc_eq⟩ := gmPrologue_exec c htmp hdisj x hx hcfg hin
  have hx₁m : (x₁.toWordRAMData CorePort.core).mem = (x.addressSpaces CorePort.core).mem :=
    congrArg AddressSpace.mem (congrFun hx₁s CorePort.core)
  have hx₁f := hstep.bounded.toWordRAMData (hstep.width_eq.trans hwidth).le
  obtain ⟨μ₀, hex, hlaw, hsup⟩ := hrun c (x₁.toWordRAMData CorePort.core) hx₁f
    ((Nat.zero_add _).trans_le hfr_eq.ge) hsrc_eq (by rwa [hx₁m])
  obtain ⟨hcore, hfrm⟩ := liftRandCore hwidth (hfr_eq.le.trans hfr_ge) hstep hfr_eq.le hex
    fun y hy i hi => (hsup y hy).1 i (hi ⟨0, by omega⟩).symm fun j => hi ⟨65 + j.val, by omega⟩
  have h1n : 1 ≤ n * n := (Nat.one_le_of_lt h.two_le_n).trans (Nat.le_mul_self n)
  refine ⟨μ₀.map (x₁.embedWordRAM .core),
    hcore.mono (Nat.cast_le.mpr ((Nat.add_le_add_right
      (Nat.le_mul_of_pos_right 129 h1n) _).trans_eq (Nat.add_mul 129 cFlat (n * n)).symm)),
    ?_, fun z hz => ?_⟩
  · let g (z : AddressSpace.Data CorePort r) := gmAltTop h c.w (z.addressSpaces CorePort.core).mem
    have hf : g ∘ x₁.embedWordRAM CorePort.core = fun y => gmAltTop h c.w y.mem := funext fun y =>
      congrArg (fun b : AddressSpace => gmAltTop h c.w b.mem)
        (embedWordRAM_addressSpaces_self CorePort.core x₁ y)
    exact ((PMF.map_comp (x₁.embedWordRAM CorePort.core) μ₀ g).trans
      (congrArg (fun f => μ₀.map f) hf)).trans hlaw
  · obtain ⟨hbd, hce, hwe, hfe, hre, hte⟩ := hfrm z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨_, hmod, htop, hbr⟩ := hsup y hy
    rw [hx₁m] at hmod
    obtain ⟨hrep', hpot⟩ := gmGlobal_rep c hrep hmod
    have hzm : ((x₁.embedWordRAM CorePort.core y).addressSpaces .core).mem = y.mem :=
      congrArg AddressSpace.mem (embedWordRAM_addressSpaces_self CorePort.core x₁ y)
    refine ⟨hbd, hce, hwe, hfe, hre, ?_⟩
    rw [hzm]
    exact ⟨hmod, fun a ha => (congrFun hzm a).symm.trans (hte a ha), hrep', hpot, htop, hbr⟩

/-! ## Section 5: Non-Vacuity Witnesses -/

/-- Unconditional `V = 1`, `Fits w U`, `¬ Fits w (U + n)` witness exercising
`exists_sampleGlobalSeeds_core` width-freedom, `compilePhysToFlat_not_readsWidth` on
`CoreFlatRegs.mkContiguous`, packed `CfgRep`, both sentinel `opMode = 1` and `opMode = 2`
`GlobalRehashTrigger` contracts, and nonemptiness of `goodBridgeSeeds`. -/
private example :
    let k := thresholdLogN 1 2
    let w := 2 * k + 1
    let n := 2 ^ k
    let U := 2 ^ w - 1
    ∃ (nScr : ℕ) (flat : Cslib.WordRAM.Code .exact ((3 + nScr) + 2 * 6 + 2 + 1 + 2))
      (h : ValidRegime U 1 n n 1 1 2 1) (mem : ℕ → ℕ)
      (S_full : Finset (Fin (canonicalSchedule h).paddedUniv))
      (x : Fin (canonicalSchedule h).paddedUniv),
      let P := canonicalSchedule h
      Fits w U ∧ Fits w 1 ∧ ¬ Fits w (U + n) ∧ ¬flat.ReadsWidth ∧
      CfgRep h w (decodePhysStore h w 0 (fullSpaceWords h w) mem .cfg) ∧
      PaddedKeyEnc U n 1 (n - 1) x ∧
      GlobalRehashTrigger P 1 (S_full.erase x) S_full x ∧
      GlobalRehashTrigger P 2 S_full (S_full.erase x) x ∧
      (goodBridgeSeeds P (fun _ => ∅) (fun _ => ∅)).Nonempty := by
  intro k w n U
  obtain ⟨nScr, _, emitC, hspec⟩ := exists_sampleGlobalSeeds_core
  obtain ⟨hnw, _⟩ := hspec (Fin.castAdd nScr) (Fin.natAdd 3)
    (fun _ _ he => Fin.ext (Nat.add_left_cancel (Fin.mk.inj he)))
    (fun i j he => (show i.val ≠ 3 + j.val by omega) (congrArg (Fin.val (n := 3 + nScr)) he))
  have hk4 : 4 ≤ k := ValidRegime.four_le_thresholdLogN 1 2
  have ⟨h2k, hn1⟩ : 1 ≤ 2 ^ (2 * k) ∧ 1 ≤ n := ⟨Nat.one_le_two_pow, Nat.one_le_two_pow⟩
  have hw_eq : 2 ^ w = 2 ^ (2 * k) * 2 := Nat.pow_succ 2 (2 * k)
  have hpow (m : ℕ) : n ^ m = 2 ^ (m * k) := (Nat.pow_mul 2 k m).symm.trans
    (congrArg (2 ^ ·) (Nat.mul_comm k m))
  have h : ValidRegime U 1 n n 1 1 2 1 :=
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, (thresholdN_eq 1 2).le,
      by rw [pow_one, show 1 + 1 = 2 from rfl, hpow 2]
         omega,
      (pow_one U).trans_le ((Nat.sub_le _ 1).trans
        ((Nat.pow_le_pow_right Nat.two_pos (show w ≤ 3 * k by omega)).trans_eq (hpow 3).symm)),
      hn1, le_rfl, (Nat.le_mul_of_pos_right _ (by omega : 0 < k)).trans_eq
        (congrArg (n ^ 10 * ·) (Nat.log_pow Nat.one_lt_two k).symm)⟩
  let P := canonicalSchedule h
  have ⟨hU, hV⟩ : Fits w U ∧ Fits w 1 := ⟨show U < 2 ^ w by omega, show 1 < 2 ^ w by omega⟩
  have hfs_fit := (fits_fullSpaceWords h hU.le hV.le).2
  let st (p : PhysPort) := AddressSpace.ofMem w (physPortWords h w p)
    (if p = .cfg then canonicalCfgWord h w else fun _ => 0)
  obtain ⟨mem, _, _, _, _, hdec⟩ := exists_pack_decodePhysStore (base := 0) h
    (fun _ => 0) (fun _ => 0) st (fun _ => fits_zero w)
    (fun i => (physPrefixLens_le_fullSpaceWords h w i).trans_lt hfs_fit) (fun _ => rfl)
    (fun _ => rfl) (fun p => ofMem_bounded fun a _ => by
      cases p <;> first | exact fits_zero w | exact canonicalCfgWord_fits h hU.le hV.le a)
  rw [Nat.zero_add] at hdec
  have hpad : U + n ≤ P.paddedUniv := by
    have hp := P.univ_add_cap_le_paddedUniv
    rwa [canonicalSchedule_univ h, canonicalSchedule_cap h] at hp
  let emb (i : Fin n) : Fin P.paddedUniv := ⟨U + i.val, by omega⟩
  let S_full : Finset (Fin P.paddedUniv) := Finset.univ.image emb
  let x := emb ⟨n - 1, by omega⟩
  have hx_mem : x ∈ S_full := Finset.mem_image.mpr ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, rfl⟩
  have hcard : S_full.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ he =>
      Fin.ext (Nat.add_left_cancel (Fin.mk.inj he))), Finset.card_univ, Fintype.card_fin]
  have hcap : P.cap = n := canonicalSchedule_cap h
  have hbr_ne : (goodBridgeSeeds P (fun _ => ∅) (fun _ => ∅)).Nonempty := by
    have hhalf := uniform_goodBridgeSeeds_ge_half h (fun _ => ∅) (fun _ => ∅)
      (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
    by_contra hne
    dsimp only [P] at hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.coe_empty,
      MeasureTheory.measure_empty] at hhalf
    exact not_lt_of_ge hhalf (by norm_num)
  let flat := compilePhysToFlat exactAdditiveSimExact (CoreFlatRegs.mkContiguous (3 + nScr))
    ((emitC (Fin.castAdd nScr) (Fin.natAdd 3)).mapPort CorePort.toPhys coreSig_le_physSig)
  exact ⟨nScr, flat, h, mem, S_full, x, hU, hV, show ¬ U + n < 2 ^ w by omega,
    compilePhysToFlat_not_readsWidth _ _ (mt (readsWidth_mapPort ..).mp hnw),
    Eq.mpr (congrArg (CfgRep h w) (congrFun hdec .cfg)) ⟨le_rfl, fun _ hi => ite_eq_left hi⟩,
    Or.inr ⟨rfl, by omega, rfl⟩,
    Or.inl ⟨rfl, Finset.notMem_erase _ _, (Finset.insert_erase hx_mem).symm,
      hcard.trans_le hcap.ge⟩,
    Or.inr ⟨rfl, hx_mem, rfl, by
      dsimp only [TreeSchedule.nLow]
      rw [ite_eq_left rfl, hcap, Finset.card_erase_of_mem hx_mem, hcard]⟩, hbr_ne⟩

/-- Conditional flat-lowering witness invoking `compilePhysToFlat_execDist` on
`exists_sampleGlobalSeeds_core` via `CoreFlatRegs.mkContiguous` and `CoreFlatRegs.loadCfgWidth_core`
given a packed state carrying `GlobalSampleCtx` and `TreeMemRep` (a closed `TreeMemRep` witness
awaits the dictionary initializer). -/
private example :
    ∃ (nScr cTot : ℕ) (flat : Cslib.WordRAM.Code .exact ((3 + nScr) + 2 * 6 + 2 + 1 + 2)),
      let rg := CoreFlatRegs.mkContiguous (3 + nScr)
      ¬flat.ReadsWidth ∧
      ∀ {U V n R p_min q_min p_max q_max : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
        (c : GlobalSampleCtx h) (x₀ : Cslib.WordRAM.Data ((3 + nScr) + 2 * 6 + 2 + 1 + 2)),
        let L := fullSpaceWords h c.w
        let st₀ := decodePhysStore h c.w 0 L x₀.mem
        x₀.Bounded c.w → x₀.regs (rg.rm rg.rBase0) = 0 → x₀.regs rg.rLen = L →
        (∀ i : Fin 3, x₀.regs (rg.rm (rg.pack.regMap (Fin.castAdd nScr i))) =
          encode (⟨c.opMode, c.tag, c.idx⟩ : GlobalSampleArgs) i) →
        HasPackHeaderAt 0 (physPrefixLens h c.w) (AddressSpace.ofMem c.w L x₀.mem) →
        CfgRep h c.w (st₀ .cfg) →
        TreeMemRep h c.w 0 c.scheme c.st c.padCard (st₀ .core).mem →
        ∃ (μ_p : PMF (AddressSpace.Data PhysPort (3 + nScr)))
          (ν : PMF (Cslib.WordRAM.Data ((3 + nScr) + 2 * 6 + 2 + 1 + 2))),
          ExecCodeDistBounded c.w L flat x₀ ν ((29 + 3 * (cTot * (n * n)) : ℕ) : ℝ≥0∞) ∧
          RepInv ν μ_p (decodePhysData h c.w 0 L rg)
            (PhysFlatFrame h c.w 0 L rg (x₀.set rg.rW c.w)) := by
  obtain ⟨nScr, cTot, emitC, hspec⟩ := exists_sampleGlobalSeeds_core
  let rg := CoreFlatRegs.mkContiguous (3 + nScr)
  obtain ⟨hnw, hrun⟩ := hspec (Fin.castAdd nScr) (Fin.natAdd 3)
    (fun _ _ he => Fin.ext (Nat.add_left_cancel (Fin.mk.inj he)))
    (fun i j he => (show i.val ≠ 3 + j.val by omega) (congrArg (Fin.val (n := 3 + nScr)) he))
  let body := compilePhysToFlat exactAdditiveSimExact rg
    ((emitC (Fin.castAdd nScr) (Fin.natAdd 3)).mapPort CorePort.toPhys coreSig_le_physSig)
  refine ⟨nScr, cTot, .seq (loadCfgWidthCode (rg.rm rg.rBase0) rg.rW) body,
    fun hr => hr.elim (loadCfgWidth_not_readsWidth _ _)
      (compilePhysToFlat_not_readsWidth _ _ (mt (readsWidth_mapPort ..).mp hnw)),
    fun {_ _ _ _ _ _ _ _ h} c x₀ hx₀ hb0 hLen hin hhdr hcfg hrep => ?_⟩
  have hrW_ne : rg.rW ≠ rg.rLen := fun he => by
    have hv := congrArg Fin.val he
    dsimp only [rg, CoreFlatRegs.mkContiguous] at hv
    omega
  obtain ⟨hpre3, hx₃_bd, hx₃_rm, hx₃_Len, hxc_bd, hcw_le, hext⟩ :=
    CoreFlatRegs.loadCfgWidth_core h rg hrW_ne hx₀ hb0 hLen hhdr.1 hcfg
  have hts_le : totalSpaceWords h c.w ≤ coreWords h c.w :=
    (Nat.zero_add _).symm.trans_le (canonical_coreForestGeom h c.u_fit.le).sp_le_cw
  let st₀ := decodePhysStore h c.w 0 (fullSpaceWords h c.w) x₀.mem
  let x_c : AddressSpace.Data CorePort (3 + nScr) :=
    ⟨(x₀.set rg.rW c.w).regs ∘ rg.rm ∘ rg.pack.regMap, st₀ ∘ CorePort.toPhys⟩
  obtain ⟨μ_c, hcore, _, _⟩ := hrun c x_c hxc_bd hcfg rfl (hts_le.trans hcw_le)
    (funext fun i => (hx₃_rm _).trans (hin i)) hrep
  have hmap := hcore.mapPort CorePort.toPhys CorePort.toPhys_injective coreSig_le_physSig st₀
  rw [show x_c.embedPort CorePort.toPhys st₀ =
      decodePhysData h c.w 0 (fullSpaceWords h c.w) rg (x₀.set rg.rW c.w)
    from AddressSpace.Data.ext rfl hext] at hmap
  obtain ⟨ν, hflat, hri⟩ := compilePhysToFlat_execDist (base := 0) (L := fullSpaceWords h c.w) h
    exactAdditiveSimExact rg hx₃_bd ((hx₃_rm _).trans hb0) hx₃_Len (Function.update_self _ _ _)
    hhdr hmap
  refine ⟨_, ν, ((ExecCodeDistBounded.of_execBounded hpre3).seq_pure hflat).mono ?_, hri⟩
  rw [← (Nat.cast_ofNat : ((26 : ℕ) : ℝ≥0∞) = 26), ← (Nat.cast_ofNat : ((3 : ℕ) : ℝ≥0∞) = 3),
    ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
  exact Nat.cast_le.mpr (by omega)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

end
