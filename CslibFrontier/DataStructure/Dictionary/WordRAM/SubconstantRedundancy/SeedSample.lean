/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleCheck
import CslibFrontier.Computability.WordRAM.Randomized.RejectionLoop
import CslibFrontier.Tactic.RealizeRand
import CslibFrontier.Tactic.StrideOmega

/-!
# Non-Root Node-Seed Rejection Sampler on the Word RAM

Realizes the non-root (`1 ≤ ℓ ≤ depth`) Las Vegas node-seed rejection sampler on the Word RAM
([LiLiangYuZhou2024], Section 5.5, Algorithm 4, `arXiv:2310.20536v1`, PDF p. 34 / printed p. 33).
Builds atop `SeedSampleCheck`, `SeedSampleBase`, `DfsCoordSpec`, `BitstreamSample`, and
`RejectionLoop`:

1. **Trial program and safety certificate (`nodeSeedTrialBudget`, `NodeSeedTrialInput`,
   `trialNodeSeedGenProg`, `realizesRand_trialNodeSeed`)**: packages the `62`-word trial input
   combining `NodeSeedCheckEnv` with `SampleBitEnv` and `(seedBitOff, seedBits)`, defines the
   randomized trial sampling `seedBits` uniform coins into `[seedBitOff, seedBitOff + seedBits)`
   followed by `checkNodeSeedGenProg`, and proves a parameter-free `RealizesRand .exact`
   certificate.
2. **Las Vegas rejection sampler (`exists_sampleNodeSeed_code`)**: wraps `trialNodeSeedGenProg`
   with `rejectionLoopCode` to produce a width-free (`¬ReadsWidth`) `Code .standard` program
   returning a uniformly distributed good node seed from `goodNodeSeeds P (j + 1) S_prim` in
   expected time `O(nodeHashSeedBits (j + 1) + checkNodeSeedCost P (j + 1) n_clmul env)`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSample.nodeSeedTrialBudget`:
  pure ghost deterministic cost bound for `checkNodeSeedGenProg env`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSample.NodeSeedTrialInput`,
  `trialNodeSeedGenProg`, `TrialNodeSeedPre`: `62`-word trial input record, randomized trial
  program, and safety domain.

## Main results

* `realizesRand_trialNodeSeed`: parameter-free `RealizesRand .exact` certificate for
  `trialNodeSeedGenProg`.
* `exists_sampleNodeSeed_code`: unconditional width-free (`¬ReadsWidth`) `Code .standard` Las Vegas
  rejection sampler returning a uniformly distributed good node seed for `1 ≤ j + 1 ≤ depth`.

## Implementation notes

An inline checked `private example` in Section 3 inhabits `NodeSeedCheckValid`, `CheckNodeSeedPre`,
`NodeSeedTrialInput`, `TrialNodeSeedPre`, and `checkNodeSeed_spec` on a concrete `2`-level
`TreeSchedule` via `initClmulTabGenProg_framedTriple`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSample

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy Cslib.DataStructure.Dictionary.WordRAM
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleCheck
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.Probability Finset
open scoped ENNReal

/-! ## Section 1: Trial Input, Budget, and `RealizesRand` Certificate -/

/-- Pure ghost deterministic `memoryCost` bound for `checkNodeSeedGenProg env`. -/
@[expose] def nodeSeedTrialBudget (env : NodeSeedCheckEnv) : ℕ :=
  env.rs.len * (trinomialEvalCost env.tp.halfLimbs env.tp.kDeg + 114) + 4 * env.rs.cntWords +
    24 * 2 ^ env.rs.radBits + if env.isInner = 1 then
      6 * env.cnt.numBuckets + env.rs.len * (routerRoundCost env.rp + 8) else 0

private theorem nodeSeedTrialBudget_eq {P : TreeSchedule}
    {j w streamBase nodeBitOff clmulBase scratchBase n_clmul : ℕ}
    {env : NodeSeedCheckEnv}
    (htp : env.tp = mkIdTriParams P (j + 1) w streamBase nodeBitOff clmulBase scratchBase n_clmul)
    (his : env.isInner = if j + 1 < P.depth then 1 else 0)
    (hrp : j + 1 < P.depth → env.rp = mkRouterEvalParams P (j + 1) w streamBase
      (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits (j + 1))
        (P.idCompRightUniv (j + 1))) clmulBase scratchBase n_clmul)
    (hnb : j + 1 < P.depth → env.cnt.numBuckets = 2 ^ P.branchBits (j + 1)) :
    nodeSeedTrialBudget env = checkNodeSeedCost P (j + 1) n_clmul env := by
  dsimp only [nodeSeedTrialBudget, checkNodeSeedCost]
  have htr : trinomialEvalCost env.tp.halfLimbs env.tp.kDeg =
      idCompressorCostBound P (j + 1) n_clmul := by
    rw [htp]
    rfl
  rw [htr]
  by_cases hlt : j + 1 < P.depth
  · rw [ite_eq_left (his.trans (ite_eq_left hlt)), ite_eq_left hlt, hnb hlt, hrp hlt,
      routerRoundCost_eq_bound]
  · rw [ite_eq_right ((his.trans (ite_eq_right hlt)).symm ▸ zero_ne_one), ite_eq_right hlt]

/-- `62`-word input record for a single randomized non-root node-seed trial (`1 ≤ ℓ ≤ depth`). -/
structure NodeSeedTrialInput where
  /-- Deterministic non-root node-seed checker environment. -/
  env : NodeSeedCheckEnv
  /-- Bitstream sampler environment. -/
  sb : SampleBitEnv
  /-- Starting bit offset of the sampled node hash seed (`nodeBitOff`). -/
  seedBitOff : ℕ
  /-- Number of bits to sample (`P.nodeHashSeedBits ℓ`). -/
  seedBits : ℕ
  deriving DecidableEq

/-- Faithful `62`-word register encoding of `NodeSeedTrialInput`. -/
word_enc_structure encNodeSeedTrialInput : NodeSeedTrialInput where
  env : encNodeSeedCheckEnv,
  sb : encSampleBitEnv,
  seedBitOff : wordWords,
  seedBits : wordWords

instance : WordEncoding NodeSeedTrialInput := ⟨62, encNodeSeedTrialInput⟩

/-- Single randomized trial sampling `seedBits` uniform coins into `[seedBitOff, seedBitOff +
seedBits)` and checking `checkNodeSeedGenProg env`. -/
def trialNodeSeedGenProg : NodeSeedTrialInput → ProbOracleComp Memory.Op.Result ℕ
  | d => do
    let _ ← sampleBitsLoopGenProg ((d.sb, d.seedBitOff), d.seedBits)
    OracleComp.liftRight (checkNodeSeedGenProg d.env)

/-- Safety domain for `trialNodeSeedGenProg`. -/
@[expose] def TrialNodeSeedPre (w : ℕ) : NodeSeedTrialInput → Memory.State → Prop
  | d, s =>
    SampleBitsLoopPre w ((d.sb, d.seedBitOff), d.seedBits) s ∧
    ∀ a s', (a, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoopGenProg ((d.sb, d.seedBitOff), d.seedBits)) s).support →
      CheckNodeSeedPre w d.env s' ∧
      memoryCost (checkNodeSeedGenProg d.env) s' ≤ nodeSeedTrialBudget d.env

/-- Parameter-free `RealizesRand .exact` certificate for `trialNodeSeedGenProg`. -/
theorem realizesRand_trialNodeSeed :
    RealizesRand .exact trialNodeSeedGenProg
      (WordEncoding.encode (α := NodeSeedTrialInput))
      (WordEncoding.encode (α := ℕ))
      TrialNodeSeedPre
      (fun d _ => d.seedBits * 7 + nodeSeedTrialBudget d.env + 1)
      (fun d _ => d.seedBits) := by
  have hs := realizesRand_sampleBitsLoopGen
  have hc := realizes_checkNodeSeed.toRand
  realize
  all_goals (
    first
      | exact (fun a s' hsup => (h.2 a s' hsup).1)
      | exact Nat.le_trans (Nat.add_le_add_left
          (pathMax_le_iff (w := w).mpr fun a s' hsup => (h.2 a s' hsup).2) _) (Nat.le_succ _))

/-! ## Section 2: Uniform Rejection Sampler via `rejectionLoopCode` -/

private def NodeTrialInv {r : ℕ} (P : TreeSchedule)
    (n w totalBits streamBase nodeBitOff clmulBase scratchBase n_clmul
      cntBitOff cntBits j : ℕ) (rs : RadixSortEnv)
    (frontier oneReg : Fin r) (tmp : Fin (1 + n + 1) → Fin r) (x z' : Data r) : Prop :=
  let idB := FeistelPerm.idCompressorSeedBits (P.idBits (j + 1)) (P.idCompRightUniv (j + 1))
  let tp := mkIdTriParams P (j + 1) w streamBase nodeBitOff clmulBase scratchBase n_clmul
  let rp := mkRouterEvalParams P (j + 1) w streamBase (nodeBitOff + idB)
    clmulBase scratchBase n_clmul
  let S_mem : Set ℕ :=
    triScratchSet w tp ∪ rs.workReg ∪ Set.Ico streamBase (streamBase + packedWords totalBits 1 w) ∪
      if j + 1 < P.depth then routerScratchSet w rp else ∅
  z'.regs frontier = x.regs frontier ∧
  (∀ i, i ≠ frontier → i ≠ oneReg → (∀ j', tmp j' ≠ i) → z'.regs i = x.regs i) ∧
  SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul (memoryState frontier z') ∧
  (∀ a < x.regs frontier, a ∉ S_mem → z'.mem a = x.mem a) ∧
  (∀ off width, off < totalBits → width ≤ w →
    (off + width ≤ nodeBitOff ∨ nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ off) →
    (j + 1 < P.depth → off + width ≤ cntBitOff ∨
      cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ off) →
    readBitsAt streamBase off width w z'.mem = readBitsAt streamBase off width w x.mem)

private theorem nodeTrial_rt_bd {P : TreeSchedule} {j nodeBitOff totalBits : ℕ}
    (hseed_bd : nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ totalBits) (hlt : j + 1 < P.depth) :
    nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits (j + 1))
      (P.idCompRightUniv (j + 1)) + P.routerSeedBits (j + 1) ≤ totalBits := by
  dsimp only [TreeSchedule.nodeHashSeedBits] at hseed_bd
  rw [ite_eq_right (Nat.succ_ne_zero j), ite_eq_left hlt] at hseed_bd
  omega

private theorem nodeTrial_items_at {P : TreeSchedule}
    {w totalBits streamBase nodeBitOff clmulBase scratchBase n_clmul
      itemsBitOff itemStride xRRelOff xRBits cntBitOff cntBits len j : ℕ} {s₁ : Memory.State}
    {mem_x : ℕ → ℕ}
    (hℓ : j + 1 ≤ P.depth) (hxr_w : xRBits ≤ w)
    (hxl_le : P.idBits (j + 1) ≤ itemStride) (hxr_le : xRRelOff + xRBits ≤ itemStride)
    (hitems_bd : itemsBitOff + len * itemStride < totalBits)
    (hdisj_seed_it : nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ itemsBitOff ∨
      itemsBitOff + len * itemStride ≤ nodeBitOff)
    (hdisj_items_cnt : j + 1 < P.depth → itemsBitOff + len * itemStride ≤ cntBitOff ∨
      cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ itemsBitOff)
    (hs1_rdy : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₁)
    (hs1_bits : ∀ off width, off < totalBits → width ≤ w →
      (off + width ≤ nodeBitOff ∨ nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ off) →
      (j + 1 < P.depth → off + width ≤ cntBitOff ∨
        cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ off) →
      readBitsAt streamBase off width w s₁.mem = readBitsAt streamBase off width w mem_x)
    (items : Fin len → P.PrimId (j + 1))
    (hitems_x : ∀ i : Fin len,
      readBitsAt streamBase (itemsBitOff + i.val * itemStride) (P.idBits (j + 1)) w mem_x =
        (items i).1.val ∧
      readBitsAt streamBase (itemsBitOff + i.val * itemStride + xRRelOff) xRBits w mem_x =
        (items i).2.val) :
    ∀ i : Fin len,
      readBitsAt streamBase (itemsBitOff + i.val * itemStride) (P.idBits (j + 1)) w s₁.mem =
        (items i).1.val ∧
      readBitsAt streamBase (itemsBitOff + i.val * itemStride + xRRelOff) xRBits w s₁.mem =
        (items i).2.val := fun i => by
  have hi_end : i.val * itemStride + itemStride ≤ len * itemStride := by
    have hi := i.isLt
    stride_omega
  have hid_w : P.idBits (j + 1) ≤ w := (hs1_rdy.idBits_lt (Nat.succ_pos _) hℓ).le
  have h1 := hs1_bits (itemsBitOff + i.val * itemStride) (P.idBits (j + 1)) (by omega) hid_w
    (by rcases hdisj_seed_it with h | h <;> [right; left] <;> omega)
    (fun hlt => by rcases hdisj_items_cnt hlt with h | h <;> [left; right] <;> omega)
  have h2 := hs1_bits (itemsBitOff + i.val * itemStride + xRRelOff) xRBits (by omega) hxr_w
    (by rcases hdisj_seed_it with h | h <;> [right; left] <;> omega)
    (fun hlt => by rcases hdisj_items_cnt hlt with h | h <;> [left; right] <;> omega)
  exact ⟨h1.trans (hitems_x i).1, h2.trans (hitems_x i).2⟩

private theorem nodeTrial_mkValid {P : TreeSchedule}
    {w totalBits streamBase nodeBitOff clmulBase scratchBase n_clmul
      itemsBitOff itemStride xRRelOff xRBits cntBitOff cntBits len j : ℕ}
    {rs : RadixSortEnv} {s₁ : Memory.State}
    (hℓ : j + 1 ≤ P.depth)
    (hdisj_st_cl : Disjoint (Set.Ico streamBase (streamBase + packedWords totalBits 1 w))
      (Set.Ico clmulBase (clmulBase + packedWords (2 ^ (2 * clmulChunkBits n_clmul))
        (2 * clmulChunkBits n_clmul) w)))
    (hseed_bd : nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ totalBits)
    (hxr_w : xRBits ≤ w) (hxr_le : xRRelOff + xRBits ≤ itemStride)
    (hitems_bd : itemsBitOff + len * itemStride < totalBits)
    (hrs_len : rs.len = len) (hrs_kb : rs.keyBits = P.idBits (j + 1))
    (hrs_cov : rs.keyBits ≤ 4 * rs.radBits)
    (hdisj_cl_rs : Disjoint rs.workReg (Set.Ico clmulBase (clmulBase + packedWords
      (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)))
    (hdisj_st_rs : Disjoint rs.workReg
      (Set.Ico streamBase (streamBase + packedWords totalBits 1 w)))
    (hdisj_tri_rs : Disjoint rs.keysReg (triScratchSet w (mkIdTriParams P (j + 1) w streamBase
      nodeBitOff clmulBase scratchBase n_clmul)))
    (hdisj_rt_rs : j + 1 < P.depth → Disjoint rs.keysReg (routerScratchSet w
      (mkRouterEvalParams P (j + 1) w streamBase (nodeBitOff + FeistelPerm.idCompressorSeedBits
        (P.idBits (j + 1)) (P.idCompRightUniv (j + 1))) clmulBase scratchBase n_clmul)))
    (hcb1 : j + 1 < P.depth → 1 ≤ cntBits) (hcbw : j + 1 < P.depth → cntBits ≤ w)
    (hcnt_bd : j + 1 < P.depth → cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ totalBits)
    (hdisj_seed_cnt : j + 1 < P.depth → nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ cntBitOff ∨
      cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ nodeBitOff)
    (hlen_cb : j + 1 < P.depth → len < 2 ^ cntBits)
    (hs1_rdy : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₁)
    (hrs_val1 : RadixSortValid w rs s₁)
    (items : Fin len → P.PrimId (j + 1))
    (hitems_rep : ∀ i : Fin len,
      readBitsAt streamBase (itemsBitOff + i.val * itemStride) (P.idBits (j + 1)) w s₁.mem =
        (items i).1.val ∧
      readBitsAt streamBase (itemsBitOff + i.val * itemStride + xRRelOff) xRBits w s₁.mem =
        (items i).2.val) :
    let idB := FeistelPerm.idCompressorSeedBits (P.idBits (j + 1)) (P.idCompRightUniv (j + 1))
    let cnt : BucketCntEnv :=
      { w := w, streamBase := streamBase, cntBitOff := cntBitOff, cntBits := cntBits,
        numBuckets := if j + 1 < P.depth then 2 ^ P.branchBits (j + 1) else 0 }
    let env : NodeSeedCheckEnv :=
      { tp := mkIdTriParams P (j + 1) w streamBase nodeBitOff clmulBase scratchBase n_clmul
        rs := rs
        rp := mkRouterEvalParams P (j + 1) w streamBase (nodeBitOff + idB)
          clmulBase scratchBase n_clmul
        cnt := cnt
        w := w, streamBase := streamBase, isInner := if j + 1 < P.depth then 1 else 0,
        itemsBitOff := itemsBitOff, itemStride := itemStride, xRRelOff := xRRelOff,
        xLBits := P.idBits (j + 1), xRBits := xRBits,
        branchBits := if j + 1 < P.depth then P.branchBits (j + 1) else 0,
        maskBranch := if j + 1 < P.depth then 2 ^ P.branchBits (j + 1) - 1 else 0,
        nLowNext := if j + 1 < P.depth then P.nLow (j + 2) else 0,
        nHighNext := if j + 1 < P.depth then P.nHigh (j + 2) else 0 }
    NodeSeedCheckValid P (j + 1) w totalBits nodeBitOff clmulBase scratchBase n_clmul env s₁ :=
  { hw_eq := rfl, h1ℓ := Nat.succ_pos _, hℓd := hℓ, hr := hs1_rdy, hrs_keyBits := hrs_kb,
    hdisj_cl_rs := hdisj_cl_rs, hdisj_st_rs := hdisj_st_rs, hdisj_tri_rs := hdisj_tri_rs,
    hdisj_rt_rs := hdisj_rt_rs, hdisj_st_cl := fun _ => hdisj_st_cl, hisInner := rfl,
    hxLBits := rfl, hxR_w := hxr_w, hxR_rel := Nat.le_trans (Nat.le_add_right _ _) hxr_le,
    hitems_bd := hrs_len ▸ hitems_bd,
    hitems_xR := fun i hi => (hitems_rep ⟨i, hrs_len ▸ hi⟩).2 ▸ (items ⟨i, hrs_len ▸ hi⟩).2.isLt,
    htp := rfl, hseed_bd := hseed_bd, hrad := hrs_val1, hrs_cov := hrs_cov,
    hrp := fun _ => rfl,
    hcnt_valid := fun hlt => ⟨rfl, hcb1 hlt, hcbw hlt, hs1_rdy.hfit_tb, by
      dsimp only
      rw [ite_eq_left hlt]
      exact hcnt_bd hlt, hs1_rdy.hfr_st⟩,
    hcnt_sb := fun _ => rfl, hcnt_nb := fun hlt => ite_eq_left hlt,
    hcnt_len := fun hlt => hrs_len ▸ hlen_cb hlt,
    hdisj_rt_cnt := fun hlt => by
      have hseed_eq : P.nodeHashSeedBits (j + 1) =
          FeistelPerm.idCompressorSeedBits (P.idBits (j + 1)) (P.idCompRightUniv (j + 1)) +
            P.routerSeedBits (j + 1) := by
        dsimp only [TreeSchedule.nodeHashSeedBits]
        rw [ite_eq_right (Nat.succ_ne_zero j), ite_eq_left hlt, Nat.add_comm]
      dsimp only
      rw [ite_eq_left hlt]
      rcases hdisj_seed_cnt hlt with h1 | h2
      · left
        omega
      · right
        exact h2.trans (Nat.le_add_right _ _),
    hbb := fun hlt => ite_eq_left hlt, hmb := fun hlt => ite_eq_left hlt,
    hnl := fun hlt => ite_eq_left hlt, hnh := fun hlt => ite_eq_left hlt }

private theorem nodeTrial_leaf_stream_eq {P : TreeSchedule}
    {w totalBits streamBase nodeBitOff clmulBase scratchBase n_clmul j : ℕ}
    {rs : RadixSortEnv} {rp : RouterEvalParams} {s₁ s₂ : Memory.State}
    (hℓ : j + 1 ≤ P.depth) (hlt : ¬j + 1 < P.depth)
    (hs1_rdy : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₁)
    (hdisj_st_rs : Disjoint rs.workReg
      (Set.Ico streamBase (streamBase + packedWords totalBits 1 w)))
    (hmod : Memory.Modifies (triScratchSet w
        (mkIdTriParams P (j + 1) w streamBase nodeBitOff clmulBase scratchBase n_clmul) ∪
        rs.workReg ∪ if j + 1 < P.depth then
          routerScratchSet w rp ∪ Set.Ico streamBase (streamBase + packedWords totalBits 1 w)
        else ∅) s₁ s₂)
    {addr : ℕ} (ha1 : streamBase ≤ addr) (ha2 : addr < streamBase + packedWords totalBits 1 w) :
    s₂.mem addr = s₁.mem addr := by
  have hna : addr ∉ triScratchSet w (mkIdTriParams P (j + 1) w streamBase nodeBitOff clmulBase
      scratchBase n_clmul) ∪ rs.workReg ∪ if j + 1 < P.depth then
      routerScratchSet w rp ∪ Set.Ico streamBase (streamBase + packedWords totalBits 1 w)
      else ∅ := by
    rw [ite_eq_right hlt, Set.union_empty]
    rintro (h_tri | h_rs)
    · obtain ⟨_, _, _, hst_s⟩ := hs1_rdy.hid_tri_ready (j + 1) (Nat.succ_pos _) hℓ
      dsimp only [triScratchSet, mkIdTriParams] at h_tri
      obtain ⟨_, _⟩ := Set.mem_Ico.mp h_tri
      rcases hst_s with h | h <;> omega
    · exact Set.disjoint_left.mp hdisj_st_rs h_rs ⟨ha1, ha2⟩
  exact hmod.mem_eq_of_not_mem (lt_of_lt_of_le ha2 hs1_rdy.hfr_st) hna

private theorem nodeTrial_not_mem_chk {P : TreeSchedule}
    {w totalBits streamBase nodeBitOff clmulBase scratchBase n_clmul j : ℕ}
    {rs : RadixSortEnv} {rp : RouterEvalParams} {addr : ℕ}
    (hna : addr ∉ triScratchSet w (mkIdTriParams P (j + 1) w streamBase nodeBitOff clmulBase
        scratchBase n_clmul) ∪ rs.workReg ∪
      Set.Ico streamBase (streamBase + packedWords totalBits 1 w) ∪
      if j + 1 < P.depth then routerScratchSet w rp else ∅) :
    addr ∉ triScratchSet w (mkIdTriParams P (j + 1) w streamBase nodeBitOff clmulBase
        scratchBase n_clmul) ∪ rs.workReg ∪
      if j + 1 < P.depth then
        routerScratchSet w rp ∪ Set.Ico streamBase (streamBase + packedWords totalBits 1 w)
      else ∅ := by
  intro hmem
  rcases hmem with (h1 | h2) | h3
  · exact hna (Or.inl (Or.inl (Or.inl h1)))
  · exact hna (Or.inl (Or.inl (Or.inr h2)))
  · split_ifs at h3 with hlt
    · rcases h3 with h3a | h3b
      · exact hna (Or.inr (ite_eq_left hlt ▸ h3a))
      · exact hna (Or.inl (Or.inr h3b))
    · exact h3

private theorem nodeTrial_seed_same {P : TreeSchedule}
    {w totalBits streamBase nodeBitOff clmulBase scratchBase n_clmul cntBitOff cntBits j : ℕ}
    {rs : RadixSortEnv} {rp : RouterEvalParams} {s₁ s₂ : Memory.State}
    (hℓ : j + 1 ≤ P.depth) (hseed_bd : nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ totalBits)
    (hdisj_st_rs : Disjoint rs.workReg
      (Set.Ico streamBase (streamBase + packedWords totalBits 1 w)))
    (hdisj_seed_cnt : j + 1 < P.depth → nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ cntBitOff ∨
      cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ nodeBitOff)
    (hs1_rdy : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₁)
    (hmod : Memory.Modifies (triScratchSet w
        (mkIdTriParams P (j + 1) w streamBase nodeBitOff clmulBase scratchBase n_clmul) ∪
        rs.workReg ∪ if j + 1 < P.depth then
          routerScratchSet w rp ∪ Set.Ico streamBase (streamBase + packedWords totalBits 1 w)
        else ∅) s₁ s₂)
    (hc_bits : j + 1 < P.depth → ∀ off width, off < totalBits →
      (off + width ≤ cntBitOff ∨ cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ off) →
      readBitsAt streamBase off width w s₂.mem = readBitsAt streamBase off width w s₁.mem) :
    extractNodeSeed P (j + 1) streamBase nodeBitOff n_clmul w s₂.mem =
      extractNodeSeed P (j + 1) streamBase nodeBitOff n_clmul w s₁.mem := by
  have hcl_le_w : clmulChunkBits n_clmul ≤ w :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans_lt hs1_rdy.h2bTri_lt |>.le
  refine extractNodeSeed_congr_bits P
    (fun _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_le_w)
    (fun _ _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_le_w)
    (fun hlt hdt => ⟨(hs1_rdy.dt_charBits_lt_w (nodeTrial_rt_bd hseed_bd hlt) hdt).le,
      (hs1_rdy.branchBits_lt hlt).le⟩) fun pos hp1 hp2 => ?_
  by_cases hlt : j + 1 < P.depth
  · exact hc_bits hlt pos 1 (by omega)
      (by rcases hdisj_seed_cnt hlt with h | h <;> [left; right] <;> omega)
  · exact readBitsAt_congr (Nat.zero_lt_of_lt hs1_rdy.h2bTri_lt) (by omega) fun addr ha1 ha2 =>
      nodeTrial_leaf_stream_eq hℓ hlt hs1_rdy hdisj_st_rs hmod ha1 ha2

private theorem nodeTrial_step_support {P : TreeSchedule} {r : ℕ}
    {w totalBits streamBase nodeBitOff clmulBase scratchBase n_clmul
      itemsBitOff itemStride xRRelOff xRBits cntBitOff cntBits len j : ℕ}
    {rs : RadixSortEnv} {frontier : Fin r} {x : Data r} {sz : Memory.State}
    (hℓ : j + 1 ≤ P.depth)
    (hdisj_st_cl : Disjoint (Set.Ico streamBase (streamBase + packedWords totalBits 1 w))
      (Set.Ico clmulBase (clmulBase + packedWords (2 ^ (2 * clmulChunkBits n_clmul))
        (2 * clmulChunkBits n_clmul) w)))
    (hseed_bd : nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ totalBits)
    (hxr_w : xRBits ≤ w) (hxl_le : P.idBits (j + 1) ≤ itemStride)
    (hxr_le : xRRelOff + xRBits ≤ itemStride)
    (hitems_bd : itemsBitOff + len * itemStride < totalBits)
    (hdisj_seed_it : nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ itemsBitOff ∨
      itemsBitOff + len * itemStride ≤ nodeBitOff)
    (hrs_len : rs.len = len) (hrs_kb : rs.keyBits = P.idBits (j + 1))
    (hrs_cov : rs.keyBits ≤ 4 * rs.radBits)
    (hdisj_cl_rs : Disjoint rs.workReg (Set.Ico clmulBase (clmulBase + packedWords
      (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)))
    (hdisj_st_rs : Disjoint rs.workReg
      (Set.Ico streamBase (streamBase + packedWords totalBits 1 w)))
    (hdisj_tri_rs : Disjoint rs.keysReg (triScratchSet w (mkIdTriParams P (j + 1) w streamBase
      nodeBitOff clmulBase scratchBase n_clmul)))
    (hdisj_rt_rs : j + 1 < P.depth → Disjoint rs.keysReg (routerScratchSet w
      (mkRouterEvalParams P (j + 1) w streamBase (nodeBitOff + FeistelPerm.idCompressorSeedBits
        (P.idBits (j + 1)) (P.idCompRightUniv (j + 1))) clmulBase scratchBase n_clmul)))
    (hcb1 : j + 1 < P.depth → 1 ≤ cntBits) (hcbw : j + 1 < P.depth → cntBits ≤ w)
    (hcnt_bd : j + 1 < P.depth → cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ totalBits)
    (hdisj_seed_cnt : j + 1 < P.depth → nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ cntBitOff ∨
      cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ nodeBitOff)
    (hdisj_items_cnt : j + 1 < P.depth → itemsBitOff + len * itemStride ≤ cntBitOff ∨
      cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ itemsBitOff)
    (hlen_cb : j + 1 < P.depth → len < 2 ^ cntBits)
    (items : Fin len → P.PrimId (j + 1)) (hinj : Function.Injective items)
    (hsrz : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul sz)
    (hwfz : Memory.WellFormed w sz) (hrs_valz : RadixSortValid w rs sz)
    (hfrz : sz.frontier = x.regs frontier)
    (hlowz : ∀ a < x.regs frontier, a ∉ (triScratchSet w (mkIdTriParams P (j + 1) w streamBase
        nodeBitOff clmulBase scratchBase n_clmul) ∪ rs.workReg ∪
      Set.Ico streamBase (streamBase + packedWords totalBits 1 w) ∪
      if j + 1 < P.depth then routerScratchSet w (mkRouterEvalParams P (j + 1) w streamBase
        (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits (j + 1))
          (P.idCompRightUniv (j + 1))) clmulBase scratchBase n_clmul) else ∅) →
      sz.mem a = x.mem a)
    (hbitsz : ∀ off width, off < totalBits → width ≤ w →
      (off + width ≤ nodeBitOff ∨ nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ off) →
      (j + 1 < P.depth → off + width ≤ cntBitOff ∨
        cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ off) →
      readBitsAt streamBase off width w sz.mem = readBitsAt streamBase off width w x.mem)
    (hitems_x : ∀ i : Fin len,
      readBitsAt streamBase (itemsBitOff + i.val * itemStride) (P.idBits (j + 1)) w x.mem =
        (items i).1.val ∧
      readBitsAt streamBase (itemsBitOff + i.val * itemStride + xRRelOff) xRBits w x.mem =
        (items i).2.val) :
    let idB := FeistelPerm.idCompressorSeedBits (P.idBits (j + 1)) (P.idCompRightUniv (j + 1))
    let cnt : BucketCntEnv :=
      { w := w, streamBase := streamBase, cntBitOff := cntBitOff, cntBits := cntBits,
        numBuckets := if j + 1 < P.depth then 2 ^ P.branchBits (j + 1) else 0 }
    let env : NodeSeedCheckEnv :=
      { tp := mkIdTriParams P (j + 1) w streamBase nodeBitOff clmulBase scratchBase n_clmul
        rs := rs
        rp := mkRouterEvalParams P (j + 1) w streamBase (nodeBitOff + idB)
          clmulBase scratchBase n_clmul
        cnt := cnt
        w := w, streamBase := streamBase, isInner := if j + 1 < P.depth then 1 else 0,
        itemsBitOff := itemsBitOff, itemStride := itemStride, xRRelOff := xRRelOff,
        xLBits := P.idBits (j + 1), xRBits := xRBits,
        branchBits := if j + 1 < P.depth then P.branchBits (j + 1) else 0,
        maskBranch := if j + 1 < P.depth then 2 ^ P.branchBits (j + 1) - 1 else 0,
        nLowNext := if j + 1 < P.depth then P.nLow (j + 2) else 0,
        nHighNext := if j + 1 < P.depth then P.nHigh (j + 2) else 0 }
    let S_mem : Set ℕ :=
      triScratchSet w env.tp ∪ rs.workReg ∪
        Set.Ico streamBase (streamBase + packedWords totalBits 1 w) ∪
        if j + 1 < P.depth then routerScratchSet w env.rp else ∅
    let sb : SampleBitEnv := { w := w, streamBase := streamBase, oneConst := 1 }
    let S_prim : Finset (P.PrimId (j + 1)) := Finset.univ.image items
    ∀ a s₁, (a, s₁) ∈ ((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoopGenProg ((sb, nodeBitOff), P.nodeHashSeedBits (j + 1))) sz).support →
      CheckNodeSeedPre w env s₁ ∧
      (Memory.spec w).ValidHistory s₁
        ((Memory.spec w).clientHistory s₁ (checkNodeSeedGenProg env)) ∧
      memoryCost (checkNodeSeedGenProg env) s₁ ≤ nodeSeedTrialBudget env ∧
      (let s₂ := (Memory.spec 0).clientState s₁ (checkNodeSeedGenProg env)
       let res := (Memory.spec 0).clientResult s₁ (checkNodeSeedGenProg env)
       s₂.frontier = sz.frontier ∧
       SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₂ ∧
       (res = 0 ∨ res = 1) ∧
       (res = 1 ↔ P.IsGoodNodeSeed (j + 1)
         (extractNodeSeed P (j + 1) streamBase nodeBitOff n_clmul w s₂.mem) S_prim) ∧
       extractNodeSeed P (j + 1) streamBase nodeBitOff n_clmul w s₂.mem =
         extractNodeSeed P (j + 1) streamBase nodeBitOff n_clmul w s₁.mem ∧
       (∀ addr < x.regs frontier, addr ∉ S_mem → s₂.mem addr = x.mem addr) ∧
       (∀ off width, off < totalBits → width ≤ w →
         (off + width ≤ nodeBitOff ∨ nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ off) →
         (j + 1 < P.depth → off + width ≤ cntBitOff ∨
           cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ off) →
         readBitsAt streamBase off width w s₂.mem = readBitsAt streamBase off width w x.mem)) := by
  intro idB cnt env S_mem sb S_prim a s₁ hsup₁
  have hw_pos : 0 < w := Nat.zero_lt_of_lt hsrz.h2bTri_lt
  have hsb_sup := sampleBitsLoop_support (w := w) (env := sb) rfl (P.nodeHashSeedBits (j + 1))
    nodeBitOff sz hwfz hseed_bd hsrz.hfr_st
  rw [sampleBitsLoopGenProg_apply] at hsup₁
  obtain ⟨_, hs1_fr, hs1_wf, hs1_out, hs1_bits⟩ := hsb_sup.2 a s₁ hsup₁
  have hs1_rdy : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₁ :=
    hsrz.congr_outside hs1_fr.symm.le fun addr ha1 ha2 =>
      hs1_out addr (Set.disjoint_right.mp hdisj_st_cl ⟨ha1, ha2⟩)
  have hs1_bits_x : ∀ off width, off < totalBits → width ≤ w →
      (off + width ≤ nodeBitOff ∨ nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ off) →
      (j + 1 < P.depth → off + width ≤ cntBitOff ∨
        cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ off) →
      readBitsAt streamBase off width w s₁.mem = readBitsAt streamBase off width w x.mem :=
    fun off width hlt hkw hob_s hob_c =>
      (readBitsAt_congr_single_bits hkw fun k hk => hs1_bits (off + k)
        (by rcases hob_s with h | h <;> [left; right] <;> omega)).trans
        (hbitsz off width hlt hkw hob_s hob_c)
  have hitems_s1 := nodeTrial_items_at hℓ hxr_w hxl_le hxr_le hitems_bd hdisj_seed_it
    hdisj_items_cnt hs1_rdy hs1_bits_x items hitems_x
  have hv₁ := nodeTrial_mkValid hℓ hdisj_st_cl hseed_bd hxr_w hxr_le hitems_bd hrs_len hrs_kb
    hrs_cov hdisj_cl_rs hdisj_st_rs hdisj_tri_rs hdisj_rt_rs hcb1 hcbw hcnt_bd hdisj_seed_cnt
    hlen_cb hs1_rdy (hrs_valz.of_frontier hs1_fr) items hitems_s1
  obtain ⟨hc_pre, hc_ft⟩ := checkNodeSeed_spec hv₁ hs1_wf (fun i => items ⟨i.val, hrs_len ▸ i.isLt⟩)
    (fun a b hab => Fin.ext (Fin.mk.inj (hinj hab))) (fun i => hitems_s1 ⟨i.val, hrs_len ▸ i.isLt⟩)
  have hc_mc : memoryCost (checkNodeSeedGenProg env) s₁ ≤ nodeSeedTrialBudget env := by
    have h1 := memoryCost_eq_totalCost w (checkNodeSeedGenProg env) s₁ ▸ hc_ft.cost_le
    rwa [nodeSeedTrialBudget_eq rfl rfl (fun _ => rfl) (fun hlt => ite_eq_left hlt)]
  have hc_mod := hc_ft.modifies
  have hc_post := hc_ft.post
  rw [clientState_width w] at hc_mod hc_post
  rw [clientResult_width w] at hc_post
  obtain ⟨hc_fr, -, hc_rdy, hc_01, hc_iff, hc_bits⟩ := hc_post
  have hS_img : Finset.univ.image (fun i : Fin env.rs.len => items ⟨i.val, hrs_len ▸ i.isLt⟩) =
      S_prim := Finset.ext fun _ => by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, S_prim]
    exact ⟨fun ⟨i, hi⟩ => ⟨⟨i.val, hrs_len ▸ i.isLt⟩, hi⟩,
      fun ⟨i, hi⟩ => ⟨⟨i.val, hrs_len.symm ▸ i.isLt⟩, hi⟩⟩
  dsimp only [env, cnt] at hc_pre hc_mod hc_iff hc_bits
  have hc_bits' : j + 1 < P.depth → ∀ off width, off < totalBits →
      (off + width ≤ cntBitOff ∨ cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ off) →
      readBitsAt streamBase off width w ((Memory.spec 0).clientState s₁
        (checkNodeSeedGenProg env)).mem = readBitsAt streamBase off width w s₁.mem :=
    fun hlt off width hoff hdis => hc_bits hlt off width hoff ((ite_eq_left hlt).symm ▸ hdis)
  have hseed_same := nodeTrial_seed_same hℓ hseed_bd hdisj_st_rs hdisj_seed_cnt hs1_rdy hc_mod
    hc_bits'
  refine ⟨hc_pre, hc_ft.validHistory, hc_mc, hc_fr.trans hs1_fr, hc_rdy, hc_01,
    hseed_same ▸ hS_img ▸ hc_iff, hseed_same, ?_, ?_⟩
  · intro addr hlt hna
    exact (hc_mod.mem_eq_of_not_mem (hs1_fr.symm ▸ hfrz.symm ▸ hlt)
      (nodeTrial_not_mem_chk hna)).trans
      ((hs1_out addr fun hst => hna (Or.inl (Or.inr hst))).trans (hlowz addr hlt hna))
  · intro off width hoff hkw hob_s hob_c
    by_cases hlt : j + 1 < P.depth
    · exact (hc_bits' hlt off width hoff (hob_c hlt)).trans
        (hs1_bits_x off width hoff hkw hob_s hob_c)
    · exact (readBitsAt_congr hw_pos hoff fun addr ha1 ha2 =>
        nodeTrial_leaf_stream_eq hℓ hlt hs1_rdy hdisj_st_rs hc_mod ha1 ha2).trans
        (hs1_bits_x off width hoff hkw hob_s hob_c)

private theorem nodeTrial_run_eq {w seedBitOff seedBits : ℕ} (env : NodeSeedCheckEnv)
    (sb : SampleBitEnv) (sz : Memory.State) :
    ((Memory.spec w).toRandomized.withCoins.run
      (trialNodeSeedGenProg
        { env := env, sb := sb, seedBitOff := seedBitOff, seedBits := seedBits }) sz) =
    ((Memory.spec w).toRandomized.withCoins.run
      (sampleBitsLoop sb seedBits seedBitOff) sz).map fun (_, s₁) =>
        ((Memory.spec 0).clientResult s₁ (checkNodeSeedGenProg env),
         (Memory.spec 0).clientState s₁ (checkNodeSeedGenProg env)) := by
  dsimp only [trialNodeSeedGenProg]
  rw [RandomizedSpec.run_bind, sampleBitsLoopGenProg_apply]
  congr 1
  funext ⟨_, _⟩
  dsimp only
  rw [RandomizedSpec.withCoins_run_liftRight, StateTransitionSpec.run_toRandomized]
  unfold Cslib.DataStructure.eval
  rw [clientResult_width, clientState_width]
  rfl

private theorem nodeTrial_obs_law {P : TreeSchedule} {r n w streamBase
    seedBitOff n_clmul j : ℕ}
    (tmp : Fin (1 + n + 1) → Fin r) (frontier : Fin r) (env : NodeSeedCheckEnv)
    (sb : SampleBitEnv) (hsb_w : sb.w = w) (hsb_oc : sb.oneConst = 1)
    (hsb_base : sb.streamBase = streamBase)
    (hcl_id : effChunkBits n_clmul (trinomialStep (P.idCompRightUniv (j + 1))
      (P.idBits (j + 1))) ≤ w)
    (hcl_rt : j + 1 < P.depth → ¬P.usesDoubleTabRouter (j + 1) →
      effChunkBits n_clmul (trinomialStep (P.routerRightUniv (j + 1)) (P.branchBits (j + 1))) ≤ w)
    (hb_dt : j + 1 < P.depth → P.usesDoubleTabRouter (j + 1) →
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv (j + 1)) ≤ w ∧ P.branchBits (j + 1) ≤ w)
    {sz : Memory.State} {ν : PMF (Data r)}
    (hmap : (ν.map fun y : Data r => (fun i : Fin 1 => y.regs (tmp (Fin.castAdd (n + 1) i)),
      memoryState frontier y)) =
      ((Memory.spec w).toRandomized.withCoins.run
        (trialNodeSeedGenProg
          { env := env, sb := sb, seedBitOff := seedBitOff,
            seedBits := P.nodeHashSeedBits (j + 1) })
        sz).map fun p => (WordEncoding.encode p.1, p.2))
    (hsame : ∀ a s₁, (a, s₁) ∈ ((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoopGenProg ((sb, seedBitOff), P.nodeHashSeedBits (j + 1))) sz).support →
      extractNodeSeed P (j + 1) streamBase seedBitOff n_clmul w
        ((Memory.spec 0).clientState s₁ (checkNodeSeedGenProg env)).mem =
        extractNodeSeed P (j + 1) streamBase seedBitOff n_clmul w s₁.mem) :
    ν.map (fun y => extractNodeSeed P (j + 1) streamBase seedBitOff n_clmul w y.mem) =
      PMF.uniformOfFintype (P.NodeSeed (j + 1)) := by
  have hfc : ν.map (fun y => extractNodeSeed P (j + 1) streamBase seedBitOff n_clmul w y.mem) =
      (ν.map fun y : Data r => (fun i : Fin 1 => y.regs (tmp (Fin.castAdd (n + 1) i)),
        memoryState frontier y)).map
        (fun p : (Fin 1 → ℕ) × Memory.State =>
          extractNodeSeed P (j + 1) streamBase seedBitOff n_clmul w p.2.mem) := by
    rw [PMF.map_comp]
    rfl
  rw [hfc, hmap, nodeTrial_run_eq, PMF.map_comp, PMF.map_comp]
  have hmc :
      ((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoop sb (P.nodeHashSeedBits (j + 1)) seedBitOff) sz).map
        (fun p : ℕ × Memory.State =>
          extractNodeSeed P (j + 1) streamBase seedBitOff n_clmul w
            ((Memory.spec 0).clientState p.2 (checkNodeSeedGenProg env)).mem) =
      ((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoop sb (P.nodeHashSeedBits (j + 1)) seedBitOff) sz).map
        (fun p : ℕ × Memory.State =>
          extractNodeSeed P (j + 1) streamBase seedBitOff n_clmul w p.2.mem) :=
    Cslib.Probability.PMF.map_congr_on_support _ _ _ fun ⟨a, s₁⟩ hsup₁ =>
      hsame a s₁ (by simpa only [sampleBitsLoopGenProg_apply] using hsup₁)
  change ((Memory.spec w).toRandomized.withCoins.run
      (sampleBitsLoop sb (P.nodeHashSeedBits (j + 1)) seedBitOff) sz).map
      (fun p : ℕ × Memory.State =>
        extractNodeSeed P (j + 1) streamBase seedBitOff n_clmul w
          ((Memory.spec 0).clientState p.2 (checkNodeSeedGenProg env)).mem) = _
  rw [hmc, ← hsb_base]
  exact sampleNodeSeed_law P hsb_w hsb_oc (fun _ => hcl_id) hcl_rt hb_dt

private theorem nodeTrial_hstep {P : TreeSchedule} {r n C : ℕ}
    (emitT : Fin r → (Fin (WordEncoding.width NodeSeedTrialInput) → Fin r) →
      (Fin (1 + n + 1) → Fin r) → Code .exact r)
    (frontier oneReg : Fin r)
    (src : Fin (WordEncoding.width NodeSeedTrialInput) → Fin r)
    (tmp : Fin (1 + n + 1) → Fin r)
    (hdisj : ∀ i j', src i ≠ tmp j') (hsf : ∀ i, src i ≠ frontier) (hso : ∀ i, src i ≠ oneReg)
    (hof : oneReg ≠ frontier) (hto : ∀ j', tmp j' ≠ oneReg)
    (hrun : ∀ (w : ℕ) (d : NodeSeedTrialInput) (x : Data r), x.Bounded w →
      x.regs ∘ src = WordEncoding.encode d → TrialNodeSeedPre w d (memoryState frontier x) →
      (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid (memoryState frontier x)
        (trialNodeSeedGenProg d) →
      ExecRandLaw w (emitT frontier src tmp) x
        (fun y => ∀ i, i ≠ frontier → (∀ j', tmp j' ≠ i) → y.regs i = x.regs i)
        (C * (d.seedBits * 7 + nodeSeedTrialBudget d.env + 1 + 1)) d.seedBits
        (fun y => (fun i : Fin 1 => y.regs (tmp (Fin.castAdd (n + 1) i)),
          memoryState frontier y))
        (((Memory.spec w).toRandomized.withCoins.run
          (trialNodeSeedGenProg d) (memoryState frontier x)).map
          fun (a, s') => (WordEncoding.encode a, s')))
    {w totalBits streamBase nodeBitOff clmulBase scratchBase n_clmul
      itemsBitOff itemStride xRRelOff xRBits cntBitOff cntBits len j : ℕ}
    {rs : RadixSortEnv}
    (hℓ : j + 1 ≤ P.depth)
    (hdisj_st_cl : Disjoint (Set.Ico streamBase (streamBase + packedWords totalBits 1 w))
      (Set.Ico clmulBase (clmulBase + packedWords (2 ^ (2 * clmulChunkBits n_clmul))
        (2 * clmulChunkBits n_clmul) w)))
    (hseed_bd : nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ totalBits)
    (hxr_w : xRBits ≤ w) (hxl_le : P.idBits (j + 1) ≤ itemStride)
    (hxr_le : xRRelOff + xRBits ≤ itemStride)
    (hitems_bd : itemsBitOff + len * itemStride < totalBits)
    (hdisj_seed_it : nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ itemsBitOff ∨
      itemsBitOff + len * itemStride ≤ nodeBitOff)
    (hrs_len : rs.len = len) (hrs_kb : rs.keyBits = P.idBits (j + 1))
    (hrs_cov : rs.keyBits ≤ 4 * rs.radBits)
    (hdisj_cl_rs : Disjoint rs.workReg (Set.Ico clmulBase (clmulBase + packedWords
      (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)))
    (hdisj_st_rs : Disjoint rs.workReg
      (Set.Ico streamBase (streamBase + packedWords totalBits 1 w)))
    (hdisj_tri_rs : Disjoint rs.keysReg (triScratchSet w (mkIdTriParams P (j + 1) w streamBase
      nodeBitOff clmulBase scratchBase n_clmul)))
    (hdisj_rt_rs : j + 1 < P.depth → Disjoint rs.keysReg (routerScratchSet w
      (mkRouterEvalParams P (j + 1) w streamBase (nodeBitOff + FeistelPerm.idCompressorSeedBits
        (P.idBits (j + 1)) (P.idCompRightUniv (j + 1))) clmulBase scratchBase n_clmul)))
    (hcb1 : j + 1 < P.depth → 1 ≤ cntBits) (hcbw : j + 1 < P.depth → cntBits ≤ w)
    (hcnt_bd : j + 1 < P.depth → cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ totalBits)
    (hdisj_seed_cnt : j + 1 < P.depth → nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ cntBitOff ∨
      cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ nodeBitOff)
    (hdisj_items_cnt : j + 1 < P.depth → itemsBitOff + len * itemStride ≤ cntBitOff ∨
      cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ itemsBitOff)
    (hlen_cb : j + 1 < P.depth → len < 2 ^ cntBits)
    (items : Fin len → P.PrimId (j + 1)) (hinj : Function.Injective items)
    (x z : Data r) (hzb : z.Bounded w) (hrs_valx : RadixSortValid w rs (memoryState frontier x))
    (hin : x.regs ∘ src = WordEncoding.encode
      { env :=
          { tp := mkIdTriParams P (j + 1) w streamBase nodeBitOff clmulBase scratchBase n_clmul
            rs := rs
            rp := mkRouterEvalParams P (j + 1) w streamBase
              (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits (j + 1))
                (P.idCompRightUniv (j + 1))) clmulBase scratchBase n_clmul
            cnt := ⟨w, streamBase, cntBitOff, cntBits,
              if j + 1 < P.depth then 2 ^ P.branchBits (j + 1) else 0⟩
            w := w, streamBase := streamBase, isInner := if j + 1 < P.depth then 1 else 0,
            itemsBitOff := itemsBitOff, itemStride := itemStride, xRRelOff := xRRelOff,
            xLBits := P.idBits (j + 1), xRBits := xRBits,
            branchBits := if j + 1 < P.depth then P.branchBits (j + 1) else 0,
            maskBranch := if j + 1 < P.depth then 2 ^ P.branchBits (j + 1) - 1 else 0,
            nLowNext := if j + 1 < P.depth then P.nLow (j + 2) else 0,
            nHighNext := if j + 1 < P.depth then P.nHigh (j + 2) else 0 }
        sb := { w := w, streamBase := streamBase, oneConst := 1 }
        seedBitOff := nodeBitOff, seedBits := P.nodeHashSeedBits (j + 1) })
    (hfrz : z.regs frontier = x.regs frontier)
    (hregz : ∀ i, i ≠ frontier → i ≠ oneReg → (∀ j', tmp j' ≠ i) → z.regs i = x.regs i)
    (hsrz : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul
      (memoryState frontier z))
    (hlowz : ∀ a < x.regs frontier, a ∉ (triScratchSet w (mkIdTriParams P (j + 1) w streamBase
        nodeBitOff clmulBase scratchBase n_clmul) ∪ rs.workReg ∪
      Set.Ico streamBase (streamBase + packedWords totalBits 1 w) ∪
      if j + 1 < P.depth then routerScratchSet w (mkRouterEvalParams P (j + 1) w streamBase
        (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits (j + 1))
          (P.idCompRightUniv (j + 1))) clmulBase scratchBase n_clmul) else ∅) →
      z.mem a = x.mem a)
    (hbitsz : ∀ off width, off < totalBits → width ≤ w →
      (off + width ≤ nodeBitOff ∨ nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ off) →
      (j + 1 < P.depth → off + width ≤ cntBitOff ∨
        cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ off) →
      readBitsAt streamBase off width w z.mem = readBitsAt streamBase off width w x.mem)
    (hitems_x : ∀ i : Fin len,
      readBitsAt streamBase (itemsBitOff + i.val * itemStride) (P.idBits (j + 1)) w x.mem =
        (items i).1.val ∧
      readBitsAt streamBase (itemsBitOff + i.val * itemStride + xRRelOff) xRBits w x.mem =
        (items i).2.val)
    (hz_one : z.regs oneReg = 1) :
    let idB := FeistelPerm.idCompressorSeedBits (P.idBits (j + 1)) (P.idCompRightUniv (j + 1))
    let cnt : BucketCntEnv :=
      { w := w, streamBase := streamBase, cntBitOff := cntBitOff, cntBits := cntBits,
        numBuckets := if j + 1 < P.depth then 2 ^ P.branchBits (j + 1) else 0 }
    let env : NodeSeedCheckEnv :=
      { tp := mkIdTriParams P (j + 1) w streamBase nodeBitOff clmulBase scratchBase n_clmul
        rs := rs
        rp := mkRouterEvalParams P (j + 1) w streamBase (nodeBitOff + idB)
          clmulBase scratchBase n_clmul
        cnt := cnt
        w := w, streamBase := streamBase, isInner := if j + 1 < P.depth then 1 else 0,
        itemsBitOff := itemsBitOff, itemStride := itemStride, xRRelOff := xRRelOff,
        xLBits := P.idBits (j + 1), xRBits := xRBits,
        branchBits := if j + 1 < P.depth then P.branchBits (j + 1) else 0,
        maskBranch := if j + 1 < P.depth then 2 ^ P.branchBits (j + 1) - 1 else 0,
        nLowNext := if j + 1 < P.depth then P.nLow (j + 2) else 0,
        nHighNext := if j + 1 < P.depth then P.nHigh (j + 2) else 0 }
    let budget := checkNodeSeedCost P (j + 1) n_clmul env
    let S_prim : Finset (P.PrimId (j + 1)) := Finset.univ.image items
    let flagReg : Fin r := tmp (Fin.castAdd (n + 1) 0)
    let obs : Data r → P.NodeSeed (j + 1) :=
      fun y => extractNodeSeed P (j + 1) streamBase nodeBitOff n_clmul w y.mem
    let Inv := NodeTrialInv P n w totalBits streamBase nodeBitOff clmulBase scratchBase n_clmul
      cntBitOff cntBits j rs frontier oneReg tmp x
    ∃ ν : PMF (Data r),
      ExecCodeDist w (emitT frontier src tmp) z ν
        ((C * (P.nodeHashSeedBits (j + 1) * 7 + budget + 1 + 1) : ℕ) : ℝ≥0∞) ∧
      ν.map obs = PMF.uniformOfFintype (P.NodeSeed (j + 1)) ∧
      (∀ y ∈ ν.support, y.Bounded w ∧ y.regs oneReg = 1 ∧
        (y.regs flagReg = 0 ∨ y.regs flagReg = 1) ∧
        (y.regs flagReg = 1 ↔ obs y ∈ goodNodeSeeds P (j + 1) S_prim) ∧
        (y.regs flagReg = 0 → Inv y) ∧ (y.regs flagReg = 1 → Inv y)) := by
  classical
  intro idB cnt env budget S_prim flagReg obs Inv
  let sb : SampleBitEnv := ⟨streamBase, w, 1⟩
  let d : NodeSeedTrialInput := ⟨env, sb, nodeBitOff, P.nodeHashSeedBits (j + 1)⟩
  set sz := memoryState frontier z
  have hwfz : Memory.WellFormed w sz := wellFormed_memoryState hzb
  have hchk_sup := nodeTrial_step_support hℓ hdisj_st_cl hseed_bd hxr_w hxl_le hxr_le hitems_bd
    hdisj_seed_it hrs_len hrs_kb hrs_cov hdisj_cl_rs hdisj_st_rs hdisj_tri_rs hdisj_rt_rs
    hcb1 hcbw hcnt_bd hdisj_seed_cnt hdisj_items_cnt hlen_cb items hinj hsrz hwfz
    (hrs_valx.of_frontier hfrz) hfrz hlowz hbitsz hitems_x
  have hlaw_z := hrun w d z hzb (funext fun i =>
      (hregz (src i) (hsf i) (hso i) (fun j' h => (hdisj i j') h.symm)).trans (congrFun hin i))
    ⟨⟨totalBits, rfl, hseed_bd, hsrz.hfit_tb.of_le hseed_bd, hsrz.hfr_st⟩,
      fun a s₁ hs => ⟨(hchk_sup a s₁ hs).1, (hchk_sup a s₁ hs).2.2.1⟩⟩
    (StateTransitionSpec.DemonicValid.bind (sampleBitsLoopGenProg_apply .. ▸
        (sampleBitsLoop_support (w := w) (env := sb) rfl (P.nodeHashSeedBits (j + 1)) nodeBitOff sz
          hwfz hseed_bd hsrz.hfr_st).1)
      fun a s₁ _ hrun₁ => by
        rw [RandomizedSpec.demonicValid_liftRight_iff,
          StateTransitionSpec.toRandomized_demonicValid_iff,
          (Memory.spec w).demonicValid_iff_validHistory_runClient]
        exact (hchk_sup a s₁
          ((Memory.spec w).toRandomized.withCoins.mem_support_run_of_clientRun hrun₁)).2.1)
  dsimp only [d] at hlaw_z
  rw [nodeSeedTrialBudget_eq rfl rfl (fun _ => rfl) (fun hlt => ite_eq_left hlt)] at hlaw_z
  obtain ⟨ν, hex, hsupp, hmap⟩ := execCodeDist_of_execRandLaw hzb hlaw_z
  refine ⟨ν, hex, nodeTrial_obs_law tmp frontier env sb rfl rfl rfl
      ((effChunkBits_le_clmulChunkBits _ _).trans
        ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans_lt hsrz.h2bTri_lt |>.le))
      (fun _ _ => (effChunkBits_le_clmulChunkBits _ _).trans
        ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans_lt hsrz.h2bTri_lt |>.le))
      (fun hlt hdt => ⟨(hsrz.dt_charBits_lt_w (nodeTrial_rt_bd hseed_bd hlt) hdt).le,
        (hsrz.branchBits_lt hlt).le⟩)
      hmap fun a s₁ hs₁ => (fun ⟨_, _, _, _, _, _, _, hsame, _⟩ => hsame) (hchk_sup a s₁ hs₁),
    fun y hy => ?_⟩
  obtain ⟨hfr_y, hy_b⟩ := hsupp y hy
  have h0 : (fun i : Fin 1 => y.regs (tmp (Fin.castAdd (n + 1) i)), memoryState frontier y) ∈
      (ν.map fun y : Data r =>
        (fun i : Fin 1 => y.regs (tmp (Fin.castAdd (n + 1) i)), memoryState frontier y)).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy, rfl⟩
  rw [hmap, nodeTrial_run_eq, PMF.map_comp] at h0
  obtain ⟨⟨a₁, s₁⟩, hsup₁, hpeq⟩ := (PMF.mem_support_map_iff _ _ _).mp h0
  have hres_eq : y.regs flagReg = (Memory.spec 0).clientResult s₁ (checkNodeSeedGenProg env) :=
    (congrFun (congrArg Prod.fst hpeq) 0).symm
  have hmem_eq : memoryState frontier y =
      (Memory.spec 0).clientState s₁ (checkNodeSeedGenProg env) :=
    (congrArg Prod.snd hpeq).symm
  have heqm : y.mem = _ := congrArg Memory.State.mem hmem_eq
  obtain ⟨_, _, _, hs2_fr, hs2_rdy, hs2_01, hs2_iff, _, hs2_low, hs2_bits⟩ :=
    hchk_sup a₁ s₁ (by rwa [sampleBitsLoopGenProg_apply])
  have hInv_y : Inv y :=
    ⟨(congrArg Memory.State.frontier hmem_eq).trans (hs2_fr.trans hfrz),
      fun i hif hio htmp' => (hfr_y i hif htmp').trans (hregz i hif hio htmp'), hmem_eq ▸ hs2_rdy,
      fun addr hlt hna => (congrFun heqm addr).trans (hs2_low addr hlt hna),
      fun off width hlt hkw hob_s hob_c => heqm ▸ hs2_bits off width hlt hkw hob_s hob_c⟩
  refine ⟨hy_b, (hfr_y oneReg hof hto).trans hz_one, hres_eq ▸ hs2_01, ?_, fun _ => hInv_y,
    fun _ => hInv_y⟩
  dsimp only [obs]
  rw [goodNodeSeeds, Finset.mem_filter, hres_eq, heqm]
  exact hs2_iff.trans (and_iff_right (Finset.mem_univ _)).symm

/-- Unconditional parameter-free (`¬ReadsWidth`) randomized `Code .standard` rejection sampler
at non-root levels `1 ≤ j + 1 ≤ depth`: draws a good node seed `g : P.NodeSeed (j + 1)` uniformly
from `goodNodeSeeds P (j + 1) S_prim` in expected time
`O(nodeHashSeedBits (j + 1) + checkNodeSeedCost P (j + 1) n_clmul env)`. -/
theorem exists_sampleNodeSeed_code :
    ∃ n C : ℕ,
      ∃ emit : ∀ {r : ℕ}, (frontier oneReg : Fin r) →
          (Fin (WordEncoding.width NodeSeedTrialInput) → Fin r) →
          (Fin (1 + n + 1) → Fin r) → Code .standard r,
        ∀ {r : ℕ} (frontier oneReg : Fin r)
          (src : Fin (WordEncoding.width NodeSeedTrialInput) → Fin r)
          (tmp : Fin (1 + n + 1) → Fin r),
          Function.Injective tmp →
          (∀ i j', src i ≠ tmp j') →
          (∀ j', tmp j' ≠ frontier) →
          (∀ i, src i ≠ frontier) →
          oneReg ≠ frontier →
          (∀ i, src i ≠ oneReg) →
          (∀ j', tmp j' ≠ oneReg) →
          ¬ (emit frontier oneReg src tmp).ReadsWidth ∧
          ∀ {P : TreeSchedule}, P.ConcentrationReady →
            ∀ {w totalBits streamBase nodeBitOff clmulBase scratchBase n_clmul
              itemsBitOff itemStride xRRelOff xRBits cntBitOff cntBits len j : ℕ}
            {rs : RadixSortEnv},
            j + 1 ≤ P.depth →
            Disjoint (Set.Ico streamBase (streamBase + packedWords totalBits 1 w))
              (Set.Ico clmulBase (clmulBase + packedWords (2 ^ (2 * clmulChunkBits n_clmul))
                (2 * clmulChunkBits n_clmul) w)) →
            nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ totalBits →
            xRBits ≤ w →
            P.idBits (j + 1) ≤ itemStride →
            xRRelOff + xRBits ≤ itemStride →
            itemsBitOff + len * itemStride < totalBits →
            (nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ itemsBitOff ∨
              itemsBitOff + len * itemStride ≤ nodeBitOff) →
            rs.len = len →
            rs.keyBits = P.idBits (j + 1) →
            rs.keyBits ≤ 4 * rs.radBits →
            Disjoint rs.workReg (Set.Ico clmulBase (clmulBase + packedWords
              (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)) →
            Disjoint rs.workReg (Set.Ico streamBase (streamBase + packedWords totalBits 1 w)) →
            Disjoint rs.keysReg (triScratchSet w (mkIdTriParams P (j + 1) w streamBase nodeBitOff
              clmulBase scratchBase n_clmul)) →
            (j + 1 < P.depth → Disjoint rs.keysReg (routerScratchSet w (mkRouterEvalParams P (j + 1)
              w streamBase (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits (j + 1))
                (P.idCompRightUniv (j + 1))) clmulBase scratchBase n_clmul))) →
            (j + 1 < P.depth → cntBits ≤ w) →
            (j + 1 < P.depth → cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ totalBits) →
            (j + 1 < P.depth →
              (nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ cntBitOff ∨
                cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ nodeBitOff)) →
            (j + 1 < P.depth →
              (itemsBitOff + len * itemStride ≤ cntBitOff ∨
                cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ itemsBitOff)) →
            (j + 1 < P.depth → len < 2 ^ cntBits) →
            P.nLow (j + 1) ≤ len → len ≤ P.nHigh (j + 1) →
            ∀ (items : Fin len → P.PrimId (j + 1)), Function.Injective items →
            ∀ (x : Data r), x.Bounded w →
            let s₀ := memoryState frontier x
            let idB := FeistelPerm.idCompressorSeedBits (P.idBits (j + 1))
              (P.idCompRightUniv (j + 1))
            let cnt : BucketCntEnv :=
              { w := w, streamBase := streamBase, cntBitOff := cntBitOff, cntBits := cntBits,
                numBuckets := if j + 1 < P.depth then 2 ^ P.branchBits (j + 1) else 0 }
            let env : NodeSeedCheckEnv :=
              { tp := mkIdTriParams P (j + 1) w streamBase nodeBitOff clmulBase scratchBase n_clmul
                rs := rs
                rp := mkRouterEvalParams P (j + 1) w streamBase (nodeBitOff + idB)
                  clmulBase scratchBase n_clmul
                cnt := cnt
                w := w, streamBase := streamBase, isInner := if j + 1 < P.depth then 1 else 0,
                itemsBitOff := itemsBitOff, itemStride := itemStride, xRRelOff := xRRelOff,
                xLBits := P.idBits (j + 1), xRBits := xRBits,
                branchBits := if j + 1 < P.depth then P.branchBits (j + 1) else 0,
                maskBranch := if j + 1 < P.depth then 2 ^ P.branchBits (j + 1) - 1 else 0,
                nLowNext := if j + 1 < P.depth then P.nLow (j + 2) else 0,
                nHighNext := if j + 1 < P.depth then P.nHigh (j + 2) else 0 }
            let S_mem : Set ℕ :=
              triScratchSet w env.tp ∪ rs.workReg ∪
                Set.Ico streamBase (streamBase + packedWords totalBits 1 w) ∪
                if j + 1 < P.depth then routerScratchSet w env.rp else ∅
            let sb : SampleBitEnv := { w := w, streamBase := streamBase, oneConst := 1 }
            let budget := checkNodeSeedCost P (j + 1) n_clmul env
            let d : NodeSeedTrialInput :=
              { env := env, sb := sb, seedBitOff := nodeBitOff,
                seedBits := P.nodeHashSeedBits (j + 1) }
            let S_prim : Finset (P.PrimId (j + 1)) := Finset.univ.image items
            RadixSortValid w rs s₀ →
            (x.regs ∘ src = WordEncoding.encode d) →
            SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀ →
            (∀ i : Fin len,
              readBitsAt streamBase (itemsBitOff + i.val * itemStride) (P.idBits (j + 1)) w x.mem =
                (items i).1.val ∧
              readBitsAt streamBase (itemsBitOff + i.val * itemStride + xRRelOff) xRBits w x.mem =
                (items i).2.val) →
            ∃ hE : (goodNodeSeeds P (j + 1) S_prim).Nonempty,
            ∃ μ : PMF (Data r),
              ExecCodeDist w (emit frontier oneReg src tmp) x μ
                ((2 * (C * (P.nodeHashSeedBits (j + 1) * 7 + budget + 1 + 1)) + 8 : ℕ) : ℝ≥0∞) ∧
              μ.map (fun y =>
                extractNodeSeed P (j + 1) streamBase nodeBitOff n_clmul w y.mem) =
                PMF.uniformOfFinset (goodNodeSeeds P (j + 1) S_prim) hE ∧
              ∀ y ∈ μ.support,
                y.Bounded w ∧
                y.regs frontier = x.regs frontier ∧
                (∀ i, i ≠ frontier → i ≠ oneReg → (∀ j', tmp j' ≠ i) →
                  y.regs i = x.regs i) ∧
                SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul
                  (memoryState frontier y) ∧
                P.IsGoodNodeSeed (j + 1)
                  (extractNodeSeed P (j + 1) streamBase nodeBitOff n_clmul w y.mem) S_prim ∧
                (∀ addr < x.regs frontier, addr ∉ S_mem → y.mem addr = x.mem addr) ∧
                (∀ off width, off < totalBits → width ≤ w →
                  (off + width ≤ nodeBitOff ∨
                    nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ off) →
                  (j + 1 < P.depth → off + width ≤ cntBitOff ∨
                    cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ off) →
                  readBitsAt streamBase off width w y.mem =
                    readBitsAt streamBase off width w x.mem) := by
  classical
  obtain ⟨n, C, emitT, hT⟩ := realizesRand_trialNodeSeed
  refine ⟨n, C, fun frontier oneReg src tmp => rejectionLoopCode (tmp (Fin.castAdd (n + 1) 0))
    oneReg ((emitT frontier src tmp).mapSimulates .exactStandard), ?_⟩
  intro r frontier oneReg src tmp htmp hdisj htf hsf hof hso hto
  obtain ⟨hnw, hrun⟩ := hT frontier src tmp htmp hdisj htf hsf
  refine ⟨rejectionLoopCode_not_readsWidth fun h =>
    hnw (Code.readsWidth_of_mapSimulates .exactStandard h), ?_⟩
  intro P hcr w totalBits streamBase nodeBitOff clmulBase scratchBase n_clmul
    itemsBitOff itemStride xRRelOff xRBits cntBitOff cntBits len j rs
    hℓ hdisj_st_cl hseed_bd hxr_w hxl_le hxr_le hitems_bd hdisj_seed_it
    hrs_len hrs_kb hrs_cov hdisj_cl_rs hdisj_st_rs hdisj_tri_rs hdisj_rt_rs
    hcbw hcnt_bd hdisj_seed_cnt hdisj_items_cnt hlen_cb hlo hhi items hinj x hx_b
    s₀ idB cnt env S_mem sb budget d S_prim hrs_val hin hsr₀ hitems_x
  have hcb1 : j + 1 < P.depth → 1 ≤ cntBits := fun hlt => Nat.pos_of_ne_zero
    (Nat.one_lt_two_pow_iff.mp (lt_of_le_of_lt (le_trans (P.nLow_pos hℓ) hlo) (hlen_cb hlt)))
  have hcard_S : #S_prim = len := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hE : (goodNodeSeeds P (j + 1) S_prim).Nonempty :=
    goodNodeSeeds_nonempty hcr hℓ (hcard_S ▸ hlo) (hcard_S ▸ hhi)
  have hp_half : (1 : ℝ≥0∞) / 2 ≤
      (PMF.uniformOfFintype (P.NodeSeed (j + 1))).toOuterMeasure
        {g | g ∈ goodNodeSeeds P (j + 1) S_prim} :=
    uniform_goodNodeSeeds_ge_half hcr hℓ (hcard_S ▸ hlo) (hcard_S ▸ hhi)
  let flagReg : Fin r := tmp (Fin.castAdd (n + 1) 0)
  let obs : Data r → P.NodeSeed (j + 1) :=
    fun y => extractNodeSeed P (j + 1) streamBase nodeBitOff n_clmul w y.mem
  let Inv := NodeTrialInv P n w totalBits streamBase nodeBitOff clmulBase scratchBase n_clmul
    cntBitOff cntBits j rs frontier oneReg tmp x
  have hfr_init : ((x.set flagReg 0).set oneReg 1).regs frontier = x.regs frontier := by
    simp only [Data.set, Function.update]
    rw [dite_eq_right hof.symm, dite_eq_right (htf _).symm]
  have hinit_I : Inv ((x.set flagReg 0).set oneReg 1) :=
    ⟨hfr_init, fun i _ hio htmp' => by
       simp only [Data.set, Function.update]
       rw [dite_eq_right hio, dite_eq_right (fun he => htmp' (Fin.castAdd (n + 1) 0) he.symm)],
     (Memory.State.ext rfl hfr_init :
       memoryState frontier ((x.set flagReg 0).set oneReg 1) = s₀) ▸ hsr₀,
     fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨μ, hex_loop, hlaw_loop, hsup_loop⟩ := execCodeDist_rejectionLoop (hto _)
    (Nat.zero_lt_of_lt hsr₀.h2bTri_lt) hE
    (fun z hzb ⟨hfrz, hregz, hsrz, hlowz, hbitsz⟩ _ hz_one => by
      obtain ⟨ν, hex, hobs, hsup⟩ := nodeTrial_hstep emitT frontier oneReg src tmp hdisj hsf
        hso hof hto hrun hℓ hdisj_st_cl hseed_bd hxr_w hxl_le hxr_le hitems_bd hdisj_seed_it
        hrs_len hrs_kb hrs_cov hdisj_cl_rs hdisj_st_rs hdisj_tri_rs hdisj_rt_rs hcb1 hcbw hcnt_bd
        hdisj_seed_cnt hdisj_items_cnt hlen_cb items hinj x z hzb hrs_val hin hfrz hregz hsrz
        hlowz hbitsz hitems_x hz_one
      exact ⟨ν, hex.mapSimulates .exactStandard, hobs, hsup⟩)
    hp_half hx_b hinit_I
  refine ⟨hE, μ, hex_loop, hlaw_loop, fun y hy => ?_⟩
  obtain ⟨⟨hfr_y, hreg_y, hrdy_y, hlow_y, hbits_y⟩, hyb, _, _⟩ := hsup_loop y hy
  have hg_y : P.IsGoodNodeSeed (j + 1) (obs y) S_prim := by
    have hmem_s : obs y ∈ (μ.map obs).support := (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy, rfl⟩
    rw [hlaw_loop, PMF.mem_support_iff, PMF.uniformOfFinset_apply] at hmem_s
    by_contra hn
    have hn' : obs y ∉ goodNodeSeeds P (j + 1) S_prim := fun hm => hn (Finset.mem_filter.mp hm).2
    rw [ite_eq_right hn'] at hmem_s
    exact hmem_s rfl
  exact ⟨hyb, hfr_y, hreg_y, hrdy_y, hg_y, hlow_y, hbits_y⟩

/-! ## Section 3: Non-Vacuous Concrete Witness -/

private def nsTestSched : TreeSchedule :=
  { univ := 8, valBound := 1, cap := 8, depth := 2, branchBits := fun _ => 1,
    nFloor := fun | 0 => 8 | 1 => 4 | _ => 2, delta := fun _ => 1,
    idBits := fun | 1 => 4 | _ => 2, quotOne := 2, epsInv := 12, alphaInv := 2,
    val_pos := by decide, two_le_cap := by decide, two_le_depth := by decide,
    quotOne_pos := by decide, nFloor_zero := rfl, inner_cap_le := fun _ _ _ => by omega,
    root_cap_le := by decide, univ_le_padded := by decide, branchBits_pos := fun _ _ => le_rfl,
    nFloor_pos := fun ℓ _ => by match ℓ with | 0 | 1 => decide | _ + 2 => exact Nat.le_succ 1,
    delta_lt_nFloor := fun ℓ _ _ => by match ℓ with | 0 | 1 | 2 => decide | _ + 3 => omega,
    nFloor_step_le := fun ℓ _ => by match ℓ with | 0 | 1 => decide | _ + 2 => omega,
    idBits_step_le := fun ℓ _ _ => by match ℓ with | 0 => omega | 1 => decide | _ + 2 => omega,
    nHigh_le_two_pow_idBits := fun ℓ _ _ => by
      match ℓ with | 0 => omega | 1 | 2 => decide | _ + 3 => omega }

private theorem nsTest_ready {s₀ : Memory.State} (hfr₀ : s₀.frontier = 512)
    (htab₀ : ClmulTabRep 0 (clmulChunkBits 1) 64 s₀.mem) :
    SeedEvalReady nsTestSched 64 4096 64 0 32 1 s₀ := by
  have hsafe {U M : ℕ} (hU : U ≤ 32) (hM : M ≤ 4) :
      ScratchSafeAt 64 4096 64 0 32 1 (effHalfLimbs 1 (trinomialStep U M))
        (effChunkBits 1 (trinomialStep U M)) s₀ := by
    have hcl : Nat.clog 2 (max U 2) ≤ 5 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
    have hdeg : 2 * 3 ^ trinomialStep U M ≤ 15 :=
      (trinomialDeg_le_three_mul U M).trans (by omega)
    have hmul := effHalfLimbs_mul_effChunkBits 1 (trinomialStep U M)
    have hhl : effHalfLimbs 1 (trinomialStep U M) ≤ 9 := by
      have hle : effHalfLimbs 1 (trinomialStep U M) ≤ 3 ^ trinomialStep U M :=
        (Nat.le_mul_of_pos_right _ (effChunkBits_pos _ _)).trans_eq hmul
      omega
    have hpk : packedWords (6 * effHalfLimbs 1 (trinomialStep U M))
        (effChunkBits 1 (trinomialStep U M)) 64 ≤ 3 := by
      have hdiv : (6 * 3 ^ trinomialStep U M + 64 - 1) / 64 ≤ 1 :=
        Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
      dsimp only [packedWords]
      rw [Nat.mul_assoc, hmul]
      exact Nat.add_le_add_right hdiv 2
    exact ⟨(Nat.mul_le_mul_left 6 hhl).trans_lt (by decide : 6 * 9 < 2 ^ 64),
      le_trans (Nat.add_le_add_left hpk 32) (hfr₀ ▸ (by decide : _ ≤ 512)),
      Or.inl (by decide), Or.inr ((Nat.add_le_add_left hpk 32).trans (by decide : 32 + 3 ≤ 64))⟩
  exact
    { h2bTri_lt := by decide, htab := htab₀, hfit_tb := by decide,
      hfr_st := hfr₀ ▸ by decide, hfr_cl := hfr₀ ▸ by decide, hid1_lt := by decide,
      hnumNodes_fit := by decide,
      hid_tri_ready := fun ℓ _ hℓ => by
        dsimp only [TreeSchedule.idCompRightUniv, nsTestSched] at hℓ ⊢
        rcases ℓ with _ | _ | _ | _ <;> first | omega | exact hsafe (by decide) (by decide)
      hrouter_tri_ready := fun ℓ hℓ _ => by
        dsimp only [nsTestSched] at hℓ
        rcases ℓ with _ | _ | _ <;> first | exact hsafe (by decide) (by decide) | omega }

private theorem nsTest_no_dt_and_seed_le :
    ¬nsTestSched.usesDoubleTabRouter 1 ∧ nsTestSched.nodeHashSeedBits 1 ≤ 512 := by
  have hnt : ¬FeistelPerm.childRouterThreshold nsTestSched.epsInv nsTestSched.alphaInv ≤
      nsTestSched.nLow 1 := fun hle => by
    have hn : nsTestSched.nLow 1 < 2 ^ 4 := by decide
    rw [FeistelPerm.childRouterThreshold_eq] at hle
    have hD : 4 ≤ 4 * (2 * FeistelPerm.childRouterChars nsTestSched.epsInv *
        FeistelPerm.childRouterRep nsTestSched.epsInv nsTestSched.alphaInv + 1) ^ 2 :=
      Nat.le_mul_of_pos_right 4 (Nat.pow_pos (Nat.succ_pos _))
    have hA : 1 ≤ FeistelPerm.childRouterChars nsTestSched.epsInv *
        max nsTestSched.alphaInv 1 := by
      rw [FeistelPerm.childRouterChars_eq]
      decide
    refine absurd (lt_of_lt_of_le hn (le_trans ?_ hle)) (lt_irrefl _)
    exact Nat.pow_le_pow_right Nat.two_pos
      ((hD.trans (le_max_right _ _)).trans (Nat.le_mul_of_pos_left _ hA))
  have hhi : FeistelPerm.childRouterHalfInd (nsTestSched.nHigh 1) ≤ 16 := by
    have hlog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (by decide : max (nsTestSched.nHigh 1) 2 ≤ 2 ^ 4)
    rw [FeistelPerm.childRouterHalfInd_eq]
    omega
  have hcl_rt : Nat.clog 2 (max (nsTestSched.routerRightUniv 1) 2) ≤ 5 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by decide)
  have hcl_id : Nat.clog 2 (max (nsTestSched.idCompRightUniv 1) 2) ≤ 5 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by decide)
  have hmb_rt : max (nsTestSched.branchBits 1) 1 ≤ 4 := by decide
  have hmb_id : max (nsTestSched.idBits 1) 1 ≤ 4 := by decide
  have hdeg_rt : trinomialDeg (nsTestSched.routerRightUniv 1) (nsTestSched.branchBits 1) ≤ 15 :=
    (trinomialDeg_le_three_mul _ _).trans (by omega)
  have hdeg_id : trinomialDeg (nsTestSched.idCompRightUniv 1) (nsTestSched.idBits 1) ≤ 15 :=
    (trinomialDeg_le_three_mul _ _).trans (by omega)
  dsimp only [TreeSchedule.nodeHashSeedBits, TreeSchedule.routerSeedBits]
  rw [ite_eq_right one_ne_zero, ite_eq_left (by decide : 1 < nsTestSched.depth), ite_eq_right hnt,
    FeistelPerm.idCompressorSeedBits_eq]
  exact ⟨hnt, (Nat.add_le_add ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 hhi) hdeg_rt).trans
    (by decide : 2 * 16 * 15 ≤ 480)) ((Nat.mul_le_mul_left 2 hdeg_id).trans
    (by decide : 2 * 15 ≤ 30))).trans (by decide : 480 + 30 ≤ 512)⟩

private def nsTestRs : RadixSortEnv := ⟨240, 0, 250, 0, 260, 3, 1, 4, 0, 1, 1, 64⟩

private theorem nsTest_rs_valid {s₀ : Memory.State} (hfr : s₀.frontier = 512) :
    nsTestRs.workReg ⊆ Set.Ico 240 263 ∧ RadixSortValid 64 nsTestRs s₀ := by
  have hp : packedWords 1 4 64 = 3 := by decide
  have hsub : nsTestRs.workReg ⊆ Set.Ico 240 263 := by
    dsimp only [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
      RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg,
      nsTestRs]
    rw [hp, ite_eq_right (Nat.lt_irrefl 0)]
    intro a ha
    rw [Set.mem_union, Set.mem_union, Set.mem_union, Set.mem_union] at ha
    rcases ha with (((ha | ha) | ha) | ha) | ha <;>
      first
      | exact absurd ha (Set.notMem_empty _)
      | exact Set.Ico_subset_Ico (by decide) (by decide) ha
  refine ⟨hsub, rfl, by decide, by decide, by decide, by decide, by decide, rfl, fun _ ha =>
    (hsub ha).2.trans_le (hfr ▸ by decide), ?_⟩
  simp only [RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg, RadixSortEnv.valsReg,
    RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg, nsTestRs, Nat.lt_irrefl,
    ite_false, List.pairwise_cons, List.mem_cons, List.mem_nil_iff, false_implies, implies_true,
    forall_eq_or_imp, Set.empty_disjoint, Set.Ico_disjoint_Ico, List.Pairwise.nil, and_true, hp]
  exact ⟨⟨by decide, (Set.empty_disjoint _).symm, (Set.empty_disjoint _).symm, by decide⟩,
    (Set.empty_disjoint _).symm, (Set.empty_disjoint _).symm, by decide⟩

private def nsTestEnv : NodeSeedCheckEnv :=
  { tp := mkIdTriParams nsTestSched 1 64 64 0 0 32 1
    rs := nsTestRs
    rp := mkRouterEvalParams nsTestSched 1 64 64
      (0 + FeistelPerm.idCompressorSeedBits (nsTestSched.idBits 1)
        (nsTestSched.idCompRightUniv 1)) 0 32 1
    cnt := ⟨64, 64, 2048, 1, 2⟩
    w := 64, streamBase := 64, isInner := 1, itemsBitOff := 1024, itemStride := 8,
    xRRelOff := 4, xLBits := 4, xRBits := 1, branchBits := 1, maskBranch := 1,
    nLowNext := nsTestSched.nLow 2, nHighNext := nsTestSched.nHigh 2 }

private theorem nsTest_disj_scratch {U M : ℕ} {s : Memory.State}
    (hsub : nsTestRs.workReg ⊆ Set.Ico 240 263)
    (hsafe : ScratchSafeAt 64 4096 64 0 32 1 (effHalfLimbs 1 (trinomialStep U M))
      (effChunkBits 1 (trinomialStep U M)) s) :
    Disjoint nsTestRs.keysReg (Set.Ico 32 (32 + packedWords
      (6 * effHalfLimbs 1 (trinomialStep U M))
      (effChunkBits 1 (trinomialStep U M)) 64)) :=
  Set.disjoint_left.mpr fun _ ha1 ha2 => by
    have h2 := Set.mem_Ico.mp (hsub (Or.inl (Or.inl (Or.inl (Or.inl ha1)))))
    have h1 := Set.mem_Ico.mp ha2
    rcases hsafe.2.2.2 with h | h <;> omega

private example : ∃ (d : NodeSeedTrialInput) (s₀ s₁ : Memory.State),
    CheckNodeSeedPre 64 d.env s₀ ∧
    TrialNodeSeedPre 64 d s₀ ∧
    s₁ = (Memory.spec 0).clientState s₀ (checkNodeSeedGenProg d.env) ∧
    s₁.frontier = s₀.frontier ∧
    ((Memory.spec 0).clientResult s₀ (checkNodeSeedGenProg d.env) = 0 ∨
      (Memory.spec 0).clientResult s₀ (checkNodeSeedGenProg d.env) = 1) := by
  obtain ⟨hfr₀, hwf₀, htab₀⟩ := (initClmulTabGenProg_framedTriple (w := 64) (clmulBase := 0)
    (b_tri := 1) (s₀ := ⟨fun _ => 0, 512⟩) ⟨by decide, fun _ => Nat.two_pow_pos 64⟩
    (by decide)).post
  set s₀ := (Memory.spec 64).clientState ⟨fun _ => 0, 512⟩
    (initClmulTabGenProg (1, ClmulTabProg.clmulLayout 0 1 64))
  obtain ⟨hno_dt, hseed_le⟩ := nsTest_no_dt_and_seed_le
  obtain ⟨hsub, hrad⟩ := nsTest_rs_valid hfr₀
  have hready := nsTest_ready hfr₀ htab₀
  let items : Fin 1 → nsTestSched.PrimId 1 := fun _ =>
    (⟨readBitsAt 64 1024 4 64 s₀.mem, readBitsAt_lt _ _ _ _ _⟩,
     ⟨readBitsAt 64 1028 1 64 s₀.mem, readBitsAt_lt _ _ _ _ _⟩)
  have hinj : Function.Injective items := fun _ _ _ => Fin.ext (by omega)
  have htri_disj : Disjoint nsTestRs.keysReg (triScratchSet 64 nsTestEnv.tp) :=
    nsTest_disj_scratch hsub (hready.hid_tri_ready 1 (by decide) (by decide))
  have hrt_disj : Disjoint nsTestRs.keysReg (routerScratchSet 64 nsTestEnv.rp) := by
    dsimp only [nsTestEnv, routerScratchSet, mkRouterEvalParams, triScratchSet]
    rw [ite_eq_right hno_dt, ite_eq_right zero_ne_one]
    exact nsTest_disj_scratch hsub (hready.hrouter_tri_ready 1 (by decide) hno_dt)
  have mkV : ∀ {s : Memory.State}, SeedEvalReady nsTestSched 64 4096 64 0 32 1 s →
      RadixSortValid 64 nsTestRs s →
      (∀ i : Fin 1, readBitsAt 64 1024 4 64 s.mem = (items i).1.val ∧
        readBitsAt 64 1028 1 64 s.mem = (items i).2.val) →
      NodeSeedCheckValid nsTestSched 1 64 4096 0 0 32 1 nsTestEnv s := fun hr hrs hrep =>
    nodeTrial_mkValid (streamBase := 64) (nodeBitOff := 0) (itemsBitOff := 1024) (itemStride := 8)
      (xRRelOff := 4) (xRBits := 1) (cntBitOff := 2048) (cntBits := 1) (len := 1) (j := 0)
      (by decide) (Set.Ico_disjoint_Ico.mpr (by decide))
      ((Nat.zero_add _).symm ▸ hseed_le.trans (by decide : 512 ≤ 4096)) (by decide) (by decide)
      (by decide) rfl rfl (by decide) ((Set.Ico_disjoint_Ico.mpr (by decide)).mono_left hsub)
      ((Set.Ico_disjoint_Ico.mpr (by decide)).mono_left hsub) htri_disj (fun _ => hrt_disj)
      (fun _ => le_rfl) (fun _ => by decide) (fun _ => by decide)
      (fun _ => Or.inl ((Nat.zero_add _).symm ▸ hseed_le.trans (by decide : 512 ≤ 2048)))
      (fun _ => by decide) hr hrs items fun (i : Fin 1) => Subsingleton.elim i 0 ▸ hrep 0
  obtain ⟨hc_pre, hc_ft⟩ := checkNodeSeed_spec (m := 0) (mkV hready hrad fun _ => ⟨rfl, rfl⟩)
    hwf₀ items hinj fun (i : Fin 1) => Subsingleton.elim i 0 ▸ ⟨rfl, rfl⟩
  have hc_post := hc_ft.post
  rw [clientResult_width 64, clientState_width 64] at hc_post
  obtain ⟨hs₁_fr, _, _, h01, _⟩ := hc_post
  let d : NodeSeedTrialInput :=
    { env := nsTestEnv, sb := ⟨64, 64, 1⟩, seedBitOff := 0,
      seedBits := nsTestSched.nodeHashSeedBits 1 }
  have htr_pre : TrialNodeSeedPre 64 d s₀ := by
    have hbd₀ : 0 + nsTestSched.nodeHashSeedBits 1 ≤ 4096 :=
      (Nat.zero_add _).symm ▸ hseed_le.trans (by decide : 512 ≤ 4096)
    refine ⟨⟨4096, rfl, hbd₀, (Nat.zero_add _).symm ▸ hseed_le.trans_lt (by decide : 512 < 2 ^ 64),
      hready.hfr_st⟩, fun a s' hs' => ?_⟩
    rw [sampleBitsLoopGenProg_apply] at hs'
    obtain ⟨_, hs'_fr, hs'_wf, hs'_out, hs'_bits⟩ := (sampleBitsLoop_support (w := 64)
      (totalBits := 4096) (env := ⟨64, 64, 1⟩) rfl _ 0 s₀ hwf₀ hbd₀ hready.hfr_st).2 a s' hs'
    have hs'_rdy := hready.congr_outside hs'_fr.symm.le fun addr h1 h2 =>
      hs'_out addr (Set.disjoint_right.mp (Set.Ico_disjoint_Ico.mpr (by decide)) ⟨h1, h2⟩)
    have hrep' : ∀ i : Fin 1, readBitsAt 64 1024 4 64 s'.mem = (items i).1.val ∧
        readBitsAt 64 1028 1 64 s'.mem = (items i).2.val := fun _ =>
      ⟨readBitsAt_congr_single_bits (by decide) fun k hk => hs'_bits (1024 + k) (Or.inr (by omega)),
       readBitsAt_congr_single_bits (by decide) fun k hk => hs'_bits (1028 + k) (Or.inr (by omega))⟩
    obtain ⟨hsp_pre, hsp_ft⟩ := checkNodeSeed_spec (m := 0) (mkV hs'_rdy (hrad.of_frontier hs'_fr)
      hrep') hs'_wf items hinj fun (i : Fin 1) => Subsingleton.elim i 0 ▸ hrep' 0
    have hmc := memoryCost_eq_totalCost 64 (checkNodeSeedGenProg nsTestEnv) s' ▸ hsp_ft.cost_le
    rw [← nodeSeedTrialBudget_eq (j := 0) rfl rfl (fun _ => rfl) (fun _ => rfl)] at hmc
    exact ⟨hsp_pre, hmc⟩
  exact ⟨d, s₀, _, hc_pre, htr_pre, rfl, hs₁_fr, h01⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSample
end
