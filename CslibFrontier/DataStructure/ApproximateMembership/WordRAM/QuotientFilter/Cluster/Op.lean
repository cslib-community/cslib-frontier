/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.ApproximateMembership.WordRAM.QuotientFilter.Cluster.Basic
import CslibFrontier.DataStructure.ApproximateMembership.WordRAM.QuotientFilter.Cluster.Find
import CslibFrontier.DataStructure.ApproximateMembership.WordRAM.QuotientFilter.Cluster.Mutate
import CslibFrontier.DataStructure.ApproximateMembership.WordRAM.QuotientFilter.Cluster.Scan
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# Unified Cluster Operation (`clusterOpProg`) and Refinement Specifications

This module assembles the unified deterministic `Memory.Prog` cluster operation `clusterOpProg`
from the extent-discovery (`findClusterProg`), scanning (`scanClusterProg`), and post-scan
mutation (`insertAfterScanProg`, `deleteAfterScanProg`) phases, and establishes its top-level
`Realizes .exact`, `ValidHistory`, `memoryCost`, and `FilterState` / `SlotFrame` refinement
theorems.

## Main definitions

* `clusterOpProg`: unified deterministic `Memory.Prog ℕ` cluster operation
  (`0` = insert, `1` = delete, `2` = query).

## Main results

* `realizes_clusterOp`, `validHistory_clusterOp_mk`, `memoryCost_clusterOp_mk_le`:
  width-independent `Realizes .exact` certificate, memory admissibility, and `11 * ℓ + 13`
  memory-operation cost bound for `clusterOpProg`.
* `clusterOpProg_mk_insert`, `clusterOpProg_mk_delete`, `clusterOpProg_mk_query`: pure
  `FilterState` refinement and `SlotFrame` specifications coupling `clusterOpProg` to
  `FilterInv.insertState`, `FilterInv.deleteState`, and `bucketRun` membership.

## Implementation notes

* `Cluster.Find`, `Cluster.Scan`, and `Cluster.Mutate` are imported privately so this module
  exposes only `clusterOpProg` and its top-level realization, admissibility, cost, and refinement
  theorems.
* `ClusterDispatchArgs` and `ClusterDispatchArgs.Safe` package the post-scan dispatch inputs into
  named records, eliminating positional tuple projections in `realizes_clusterDispatch` and
  `memoryCost_clusterOp_le`.
-/

public section

namespace Cslib.DataStructure.ApproximateMembership.QuotientFilter

open Finset
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.StateTransitionSpec
  (clientResult_bind clientState_bind clientResult_pure clientState_pure)
open Cslib.DataStructure.Dictionary.WordRAM.LinearProbing

attribute [local simp] Cslib.WordRAM.Realization.memoryCost_bind'
attribute [local simp] Cslib.DataStructure.StateTransitionSpec.clientResult_pure

/-! ## Section 1: Post-scan dispatch and `clusterOpProg` -/

/-- Inputs to the post-scan operation dispatcher `clusterDispatchProg`. -/
private structure ClusterDispatchArgs where
  d : ClusterInput
  ext : ClusterExtent
  scan : ScanResult

private def ClusterDispatchArgs.equiv :
    ClusterDispatchArgs ≃ (ClusterInput × ClusterExtent) × ScanResult where
  toFun a := ((a.d, a.ext), a.scan)
  invFun := fun ((d, ext), scan) => ⟨d, ext, scan⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding ClusterDispatchArgs := .ofEquiv ClusterDispatchArgs.equiv

/-- Safety envelope for `clusterDispatchProg` at word width `w`. -/
private structure ClusterDispatchArgs.Safe (w : ℕ) (x : ClusterDispatchArgs) : Prop where
  clusterSafe : ClusterSafe w x.d
  o_lt : x.ext.o < x.d.slotCap
  len_le : x.ext.ℓ ≤ x.d.slotCap
  scanBounds : x.scan.Bounds x.ext.ℓ

/-- Dispatch after `findClusterProg` and `scanClusterProg` based on `x.d.opTag`
(`0 = insert`, `1 = delete`, `2 = query`). Every value of `x.d.opTag` other than `0` and `1` takes
the query branch. -/
private def clusterDispatchProg (x : ClusterDispatchArgs) : Memory.Prog ℕ :=
  if x.d.opTag = 0 then
    insertAfterScanProg ⟨x.d, x.ext.o, x.scan.occQ, x.ext.ℓ, x.scan.s₀, x.scan.s⟩
  else if x.d.opTag = 1 then
    deleteAfterScanProg ⟨x.d, x.ext.o, x.scan.s₀, x.scan.s, x.scan.e⟩
  else
    pure (x.scan.occQ * x.scan.qFound)

private theorem realizes_clusterDispatch :
    Realizes .exact clusterDispatchProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => x.Safe w) (fun _ _ => 0) := by
  realize [realizes_insertAfterScan, realizes_deleteAfterScan] <;> {
    rcases d with ⟨d0, ⟨o, a, ℓ⟩, ⟨occQ, s₀, s_idx, e, qFound⟩⟩
    rcases h with ⟨hcs, ho, hℓ, ⟨hoccQ, hs₀, hs, he, hqFound⟩⟩
    have h1w := hcs.one_lt_two_pow
    dsimp only at *
    first
    | exact h1w
    | exact ⟨hcs, ho, hs₀, hs, hℓ⟩
    | exact ⟨hcs, ho, hs₀.trans hℓ, hs.trans hℓ, he.trans hℓ⟩
    | {
        have := Nat.mul_le_mul hoccQ hqFound
        fits
      }
  }

/-- Unified deterministic cluster operation (`0 = insert`, `1 = delete`, `2 = query`). -/
def clusterOpProg (d : ClusterInput) : Memory.Prog ℕ := do
  let ext ← findClusterProg d
  let scan ← scanClusterProg (d, ext)
  clusterDispatchProg ⟨d, ext, scan⟩

/-- Width-independent `Realizes .exact` certificate for `clusterOpProg`. -/
theorem realizes_clusterOp :
    Realizes .exact clusterOpProg WordEncoding.encode WordEncoding.encode
      (fun w d _ => ClusterSafe w d) (fun _ _ => 0) := by
  realize [realizes_findCluster, realizes_scanCluster, realizes_clusterDispatch] <;> {
    have hcs := h
    have h_ext := clientResult_findCluster_bounds s d h
    have h_scan := clientResult_scanCluster_bounds s
      (d, (Memory.spec 0).clientResult s (findClusterProg d))
    try rw [clientState_findCluster]
    first
    | exact hcs
    | exact h_ext
    | exact ⟨hcs, h_ext.o_lt, h_ext.len_le_cap, h_scan⟩
  }

/-! ## Section 2: Memory admissibility and `memoryCost` bound -/

private theorem validHistory_clusterOp {w : ℕ} {d : ClusterInput} {s : Memory.State}
    (hcs : ClusterSafe w d) (hms : ClusterMemSafe w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (clusterOpProg d)) := by
  refine validHistory_bind_inv hms (validHistory_findCluster hms) fun _ _ hms1 =>
    validHistory_bind_inv hms1 (validHistory_scanCluster hms1) fun _ _ hms2 => ?_
  dsimp only [clusterDispatchProg]
  exact validHistory_ite (fun _ => validHistory_insertAfterScan hcs hms2)
    fun _ => validHistory_ite (fun _ => validHistory_deleteAfterScan hcs hms2)
      fun _ => validHistory_pure _ _ _

private theorem memoryCost_clusterOp_le (d : ClusterInput) (s : Memory.State) :
    memoryCost (clusterOpProg d) s ≤
      11 * ((Memory.spec 0).clientResult s (findClusterProg d)).ℓ + 13 := by
  set ext := (Memory.spec 0).clientResult s (findClusterProg d)
  set scan := (Memory.spec 0).clientResult s (scanClusterProg (d, ext))
  have hf := memoryCost_findCluster_le d s
  have ha : ext.a ≤ ext.ℓ := clientResult_findCluster_a_le_len s d
  have hsc := memoryCost_scanCluster_le (d, ext) s ha
  have hdisp : memoryCost (clusterDispatchProg ⟨d, ext, scan⟩) s ≤ 6 * ext.ℓ + 10 := by
    dsimp only [clusterDispatchProg]
    split_ifs
    · exact memoryCost_insertAfterScan_le ⟨d, ext.o, scan.occQ, ext.ℓ, scan.s₀, scan.s⟩ s
    · have hd := memoryCost_deleteAfterScan_le ⟨d, ext.o, scan.s₀, scan.s, scan.e⟩ s
      have he : scan.e ≤ ext.ℓ := (clientResult_scanCluster_bounds s (d, ext)).e_le
      dsimp only at hd
      omega
    · simp
  prog_cost [clusterOpProg, clientState_findCluster, clientState_scanCluster]
  dsimp only [ext, scan] at hf hsc hdisp ⊢
  omega

/-- Memory admissibility (`ValidHistory`) of `clusterOpProg` on `mkClusterInput`. -/
theorem validHistory_clusterOp_mk {base w w₀ n k : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hfront : base + space w w₀ n k ≤ s.frontier)
    (q : Fin (2 ^ quotBits w₀ n)) (r : Fin (2 ^ remBits w₀ k)) {opTag : ℕ}
    (hcs : ClusterSafe w (mkClusterInput base w w₀ n k q r opTag)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (clusterOpProg (mkClusterInput base w w₀ n k q r opTag))) :=
  validHistory_clusterOp hcs (clusterMemSafe_mkClusterInput hwf hfront q r opTag)

/-! ## Section 3: Top-level semantic and cost specifications on `mkClusterInput` -/

/-- Canonical `ScanResult` computed from a pure `FilterState` and cluster extent. -/
private def scanResultOf {b f : ℕ} (st : FilterState b f)
    (q o : Fin (2 ^ b)) (a ℓ : ℕ) (r : Fin (2 ^ f)) : ScanResult :=
  ⟨(st.isOcc q).toNat, calcRunStart st o a ℓ, calcTargetSlot st o a ℓ r,
    calcDeleteStop st o a ℓ, (queryAnyPrefix st o a ℓ r).toNat⟩

section Spec

variable {U : ℕ} {S : Finset (Fin U)} (base w w₀ n k : ℕ)
  {quot : Fin U → Fin (2 ^ quotBits w₀ n)} {rem : Fin U → Fin (2 ^ remBits w₀ k)}

private theorem clusterOpProg_mk_eq (u : Fin U) (opTag : ℕ) (s : Memory.State)
    (hinv : FilterInv n S quot rem (extractFilterState base w w₀ n k s.mem))
    (hS_lt : #S < 2 ^ quotBits w₀ n) :
    probeSlot (quotBits w₀ n) (hinv.clusterStart hS_lt (quot u)) (hinv.backLen hS_lt (quot u)) =
      quot u ∧
    (Memory.spec 0).clientResult s
        (clusterOpProg (mkClusterInput base w w₀ n k (quot u) (rem u) opTag)) =
      (Memory.spec 0).clientResult s
        (clusterDispatchProg ⟨mkClusterInput base w w₀ n k (quot u) (rem u) opTag,
          ⟨(hinv.clusterStart hS_lt (quot u)).val, hinv.backLen hS_lt (quot u),
            hinv.clusterLen hS_lt (quot u)⟩,
          scanResultOf (extractFilterState base w w₀ n k s.mem) (quot u)
            (hinv.clusterStart hS_lt (quot u)) (hinv.backLen hS_lt (quot u))
            (hinv.clusterLen hS_lt (quot u)) (rem u)⟩) ∧
    (Memory.spec 0).clientState s
        (clusterOpProg (mkClusterInput base w w₀ n k (quot u) (rem u) opTag)) =
      (Memory.spec 0).clientState s
        (clusterDispatchProg ⟨mkClusterInput base w w₀ n k (quot u) (rem u) opTag,
          ⟨(hinv.clusterStart hS_lt (quot u)).val, hinv.backLen hS_lt (quot u),
            hinv.clusterLen hS_lt (quot u)⟩,
          scanResultOf (extractFilterState base w w₀ n k s.mem) (quot u)
            (hinv.clusterStart hS_lt (quot u)) (hinv.backLen hS_lt (quot u))
            (hinv.clusterLen hS_lt (quot u)) (rem u)⟩) := by
  set o := hinv.clusterStart hS_lt (quot u)
  set a := hinv.backLen hS_lt (quot u)
  have hq : probeSlot (quotBits w₀ n) o a = quot u := by
    simpa [o, FilterInv.clusterStart] using probeSlot_backSlot_add (quot u) a 0
  unfold clusterOpProg
  rw [clientResult_bind, clientState_findCluster,
    clientResult_findCluster_mk base w w₀ n k (quot u) (rem u) opTag s hinv hS_lt,
    clientResult_bind, clientState_scanCluster,
    clientResult_scanCluster_mk base w w₀ n k (quot u) o (rem u) opTag s a
      (hinv.clusterLen hS_lt (quot u)) hq,
    clientState_bind, clientState_findCluster,
    clientResult_findCluster_mk base w w₀ n k (quot u) (rem u) opTag s hinv hS_lt,
    clientState_bind, clientState_scanCluster,
    clientResult_scanCluster_mk base w w₀ n k (quot u) o (rem u) opTag s a
      (hinv.clusterLen hS_lt (quot u)) hq]
  exact ⟨hq, rfl, rfl⟩

/-- Insert (`opTag = 0`) specification for `clusterOpProg` on `mkClusterInput`. -/
theorem clusterOpProg_mk_insert (u : Fin U) (s : Memory.State)
    (hinv : FilterInv n S quot rem (extractFilterState base w w₀ n k s.mem))
    (hS_lt : #S < 2 ^ quotBits w₀ n) :
    (Memory.spec 0).clientResult s
        (clusterOpProg (mkClusterInput base w w₀ n k (quot u) (rem u) 0)) = 0 ∧
    extractFilterState base w w₀ n k
        ((Memory.spec 0).clientState s
          (clusterOpProg (mkClusterInput base w w₀ n k (quot u) (rem u) 0))).mem =
      hinv.insertState hS_lt u ∧
    SlotFrame base w w₀ n k s
      ((Memory.spec 0).clientState s
        (clusterOpProg (mkClusterInput base w w₀ n k (quot u) (rem u) 0))) := by
  obtain ⟨hq, hres, hst⟩ := clusterOpProg_mk_eq base w w₀ n k u 0 s hinv hS_lt
  rw [hres, hst]
  unfold clusterDispatchProg
  simp only [mkClusterInput_opTag, ↓reduceIte]
  exact extractFilterState_insertAfterScan_mk base w w₀ n k (quot u)
    (hinv.clusterStart hS_lt (quot u)) (rem u) 0 s
    (hinv.backLen hS_lt (quot u)) (hinv.clusterLen hS_lt (quot u)) hq

/-- Delete (`opTag = 1`) specification for `clusterOpProg` on `mkClusterInput`. -/
theorem clusterOpProg_mk_delete {u : Fin U} (hu : u ∈ S) (s : Memory.State)
    (hinv : FilterInv n S quot rem (extractFilterState base w w₀ n k s.mem))
    (hS_lt : #S < 2 ^ quotBits w₀ n) :
    (Memory.spec 0).clientResult s
        (clusterOpProg (mkClusterInput base w w₀ n k (quot u) (rem u) 1)) = 0 ∧
    extractFilterState base w w₀ n k
        ((Memory.spec 0).clientState s
          (clusterOpProg (mkClusterInput base w w₀ n k (quot u) (rem u) 1))).mem =
      hinv.deleteState hS_lt u ∧
    SlotFrame base w w₀ n k s
      ((Memory.spec 0).clientState s
        (clusterOpProg (mkClusterInput base w w₀ n k (quot u) (rem u) 1))) := by
  obtain ⟨hq, hres, hst⟩ := clusterOpProg_mk_eq base w w₀ n k u 1 s hinv hS_lt
  rw [hres, hst]
  unfold clusterDispatchProg
  simp only [mkClusterInput_opTag, one_ne_zero, ↓reduceIte]
  exact extractFilterState_deleteAfterScan_mk base w w₀ n k (quot u)
    (hinv.clusterStart hS_lt (quot u)) (rem u) 1 s
    (hinv.backLen hS_lt (quot u)) (hinv.clusterLen hS_lt (quot u)) hq
    (hinv.calcTargetSlot_lt_calcDeleteStop_of_mem hS_lt hu)

/-- Query (`opTag = 2`) specification for `clusterOpProg` on `mkClusterInput`. -/
theorem clusterOpProg_mk_query (u : Fin U) (s : Memory.State)
    (hinv : FilterInv n S quot rem (extractFilterState base w w₀ n k s.mem))
    (hS_lt : #S < 2 ^ quotBits w₀ n) :
    (Memory.spec 0).clientResult s
        (clusterOpProg (mkClusterInput base w w₀ n k (quot u) (rem u) 2)) =
      (decide (rem u ∈ bucketRun S quot rem (quot u))).toNat ∧
    (Memory.spec 0).clientState s
        (clusterOpProg (mkClusterInput base w w₀ n k (quot u) (rem u) 2)) = s := by
  obtain ⟨hq, hres, hst⟩ := clusterOpProg_mk_eq base w w₀ n k u 2 s hinv hS_lt
  rw [hres, hst]
  simp only [clusterDispatchProg, mkClusterInput_opTag, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
    ↓reduceIte]
  refine ⟨?_, rfl⟩
  have hq_eq : queryCluster (extractFilterState base w w₀ n k s.mem)
      (hinv.clusterStart hS_lt (quot u)) (hinv.backLen hS_lt (quot u))
      (hinv.clusterLen hS_lt (quot u)) (rem u) =
      decide (rem u ∈ bucketRun S quot rem (quot u)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact (hinv.querySlot_eq_true_iff hS_lt u).trans (mem_bucketRun_iff S quot rem ..).symm
  rw [← hq_eq]
  dsimp only [queryCluster, scanResultOf]
  rw [hq]
  cases (extractFilterState base w w₀ n k s.mem).isOcc (quot u) <;>
    cases queryAnyPrefix (extractFilterState base w w₀ n k s.mem)
      (hinv.clusterStart hS_lt (quot u)) (hinv.backLen hS_lt (quot u))
      (hinv.clusterLen hS_lt (quot u)) (rem u) <;> rfl

/-- On any `FilterInv`-valid state, `clusterOpProg` performs at most `11 * ℓ + 13` memory
operations on a cluster of length `ℓ = hinv.clusterLen hS_lt q`. -/
theorem memoryCost_clusterOp_mk_le (q : Fin (2 ^ quotBits w₀ n)) (r : Fin (2 ^ remBits w₀ k))
    (opTag : ℕ) (s : Memory.State)
    (hinv : FilterInv n S quot rem (extractFilterState base w w₀ n k s.mem))
    (hS_lt : #S < 2 ^ quotBits w₀ n) :
    memoryCost (clusterOpProg (mkClusterInput base w w₀ n k q r opTag)) s ≤
      11 * hinv.clusterLen hS_lt q + 13 := by
  have hmc := memoryCost_clusterOp_le (mkClusterInput base w w₀ n k q r opTag) s
  rw [clientResult_findCluster_mk base w w₀ n k q r opTag s hinv hS_lt] at hmc
  exact hmc

end Spec

end Cslib.DataStructure.ApproximateMembership.QuotientFilter
