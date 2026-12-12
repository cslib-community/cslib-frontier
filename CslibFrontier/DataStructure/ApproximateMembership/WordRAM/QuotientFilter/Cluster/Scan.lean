/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.ApproximateMembership.WordRAM.QuotientFilter.Cluster.Basic
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# Prefix Occupancy Count and Single-Pass Cluster Scan (`scanClusterProg`)

This module implements and certifies the prefix occupancy count (`occBeforeProg`) and single-pass
cluster scan (`scanLoopProg`, `scanClusterProg`) for the Word-RAM quotient filter. Given a cluster
extent `⟨o, a, ℓ⟩`, the scan computes the target occupancy flag `occQ`, run start `s₀`, sorted
insertion slot `s`, delete stop `e`, and membership query flag `qFound`.

## Main definitions

* `ScanEnv`, `ScanEnv.equiv`, `ScanState`, `ScanState.equiv`, `ScanStepCtx`, `ScanStepCtx.equiv`:
  named word-encoded records for the cluster scan environment, loop state, and per-step context.
* `scanStepTargetProg`, `scanStepStopProg`, `scanStepQueryProg`: pure per-slot update programs for
  `(s₀, s)`, `e`, and `qFound`.
* `ScanResult`, `ScanResult.equiv`, `ScanResult.Bounds`: 5-word scan output record and its bounds
  structure.
* `scanClusterProg`: full read-only cluster scan `Memory.Prog ScanResult`.

## Main results

* `realizes_scanStepQuery`, `validHistory_scanStepQuery`, `memoryCost_scanStepQuery`:
  width-independent realization, admissibility, and zero memory cost for `scanStepQueryProg`.
* `realizes_scanCluster`, `clientResult_scanCluster_bounds`, `clientState_scanCluster`,
  `validHistory_scanCluster`, `memoryCost_scanCluster_le`: realization, bounds, read-only framing,
  admissibility, and `4 * ℓ + 1` memory-operation bound for `scanClusterProg`.
* `clientResult_scanCluster_mk`: exact semantic specification linking `scanClusterProg` to
  `calcRunStart`, `calcTargetSlot`, `calcDeleteStop`, and `queryAnyPrefix`.

## Implementation notes

* `ScanEnv.Safe`, `ScanState.Bounds`, `ScanStepSafe`, and `ScanResult.Bounds` are `Prop`-valued
  structures with named fields, eliminating nested conjunction projections.
* `ScanEnv`, `ScanState`, and `ScanStepCtx` preserve their exact word layouts (`20`, `7`, and `29`
  words) via `WordEncoding.ofEquiv`.
* `scanStepTargetProg` and `scanStepQueryProg` stay `@[expose]` so external guard-realization
  regression checks can evaluate them directly.
-/

public section

namespace Cslib.DataStructure.ApproximateMembership.QuotientFilter

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.StateTransitionSpec
  (clientResult_bind clientState_bind clientResult_pure clientState_pure)
open Cslib.DataStructure.Dictionary.WordRAM.LinearProbing

attribute [local simp] Cslib.WordRAM.Realization.memoryCost_bind'
attribute [local simp] Cslib.DataStructure.StateTransitionSpec.clientResult_pure
attribute [local valid_prog] validHistory_readOcc validHistory_readRunStart validHistory_readRem

/-! ## Section 1: Prefix occupancy scan (`occBeforeProg`) -/

/-- Environment `(d, o)` for the prefix occupancy scan. -/
@[ext] private structure OccEnv where
  /-- Cluster operation input. -/
  d : ClusterInput
  /-- Cluster start slot `o`. -/
  o : ℕ

private def OccEnv.equiv : OccEnv ≃ ClusterInput × ℕ where
  toFun e := (e.d, e.o)
  invFun := fun (d, o) => ⟨d, o⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding OccEnv := .ofEquiv OccEnv.equiv

/-- Loop state `(m, occ)` of `occBeforeProg`. -/
@[ext] private structure OccScanState where
  /-- Slots scanned so far. -/
  m : ℕ
  /-- Number of occupied slots seen among `0 .. m - 1`. -/
  occ : ℕ

private def OccScanState.equiv : OccScanState ≃ ℕ × ℕ where
  toFun st := (st.m, st.occ)
  invFun := fun (m, occ) => ⟨m, occ⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding OccScanState := .ofEquiv OccScanState.equiv

/-- Arguments `(d, o, a)` for `occBeforeProg`. -/
@[ext] private structure OccBeforeArgs where
  /-- Cluster operation input. -/
  d : ClusterInput
  /-- Cluster start slot `o`. -/
  o : ℕ
  /-- Prefix length `a`. -/
  a : ℕ

private def OccBeforeArgs.equiv : OccBeforeArgs ≃ ClusterInput × (ℕ × ℕ) where
  toFun x := (x.d, (x.o, x.a))
  invFun := fun (d, (o, a)) => ⟨d, o, a⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding OccBeforeArgs := .ofEquiv OccBeforeArgs.equiv

/-- Safety envelope for `occBeforeProg` at word width `w`. -/
private structure OccBeforeArgs.Safe (w : ℕ) (x : OccBeforeArgs) : Prop where
  clusterSafe : ClusterSafe w x.d
  o_lt : x.o < x.d.slotCap
  a_le : x.a ≤ x.d.slotCap

/-- One step of `occBefore` prefix scan: reads `isOcc` at `o + m` and increments `(m, occ)`. -/
private def occBeforeStep (x : OccEnv × OccScanState) : Memory.Prog OccScanState := do
  let rawIdx ← pure (x.1.o + x.2.m)
  let occBit ← readBitProg (bitCfg x.1.d.occBase x.1.d, rawIdx)
  pure ⟨x.2.m + 1, x.2.occ + occBit⟩

private theorem occBeforeStep_eq (x : OccEnv × OccScanState) :
    occBeforeStep x =
      readBitProg (bitCfg x.1.d.occBase x.1.d, x.1.o + x.2.m) >>=
        fun occBit => pure ⟨x.2.m + 1, x.2.occ + occBit⟩ :=
  rfl

private theorem clientResult_occBeforeStep (t : Memory.State) (x : OccEnv × OccScanState) :
    (Memory.spec 0).clientResult t (occBeforeStep x) =
      ⟨x.2.m + 1, x.2.occ + (Memory.spec 0).clientResult t
        (readBitProg (bitCfg x.1.d.occBase x.1.d, x.1.o + x.2.m))⟩ := by
  rw [occBeforeStep_eq, clientResult_bind, clientResult_pure]

private theorem clientState_occBeforeStep (t : Memory.State) (x : OccEnv × OccScanState) :
    (Memory.spec 0).clientState t (occBeforeStep x) = t := by
  rw [occBeforeStep_eq, clientState_bind, clientState_pure, clientState_readBit]

/-- Compute `⟨a, occBefore st o a⟩` by iterating `occBeforeStep` `a` times from `⟨0, 0⟩`. -/
private def occBeforeProg (x : OccBeforeArgs) : Memory.Prog OccScanState :=
  iterate occBeforeStep ⟨x.d, x.o⟩ x.a ⟨0, 0⟩

private theorem realizes_occBefore :
    Realizes .exact occBeforeProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => x.Safe w) (fun _ _ => 0) := by
  realize [realizes_readBit]
  rcases d with ⟨d0, o, a⟩
  obtain ⟨hcs, ho, ha⟩ := h
  have h2w := hcs.two_cap_lt
  dsimp only at h2w ho ha
  refine iterationSafe_of_stepInv _ _ w _
    (fun j (st : OccScanState) _ => st.m + j = a ∧ st.occ ≤ st.m) ?_ ⟨by simp, by simp⟩
  rintro j ⟨m, occ⟩ t ⟨hmj, hocc⟩
  have hb := clientResult_readBit_le t (bitCfg d0.occBase d0, o + m)
  refine ⟨⟨?_, ⟨hcs.one_lt_two_pow, hcs.occ_lt⟩, ?_, ?_⟩, ?_⟩
  · dsimp only at *
    fits
  · dsimp only at *
    fits
  · dsimp only at *
    fits
  · rw [clientResult_occBeforeStep]
    dsimp only at *
    omega

private theorem clientResult_occBefore_bounds (s : Memory.State) (x : OccBeforeArgs) :
    ((Memory.spec 0).clientResult s (occBeforeProg x)).m = x.a ∧
    ((Memory.spec 0).clientResult s (occBeforeProg x)).occ ≤ x.a := by
  rcases x with ⟨d, o, a⟩
  have h := iterate_invariant_of occBeforeStep ⟨d, o⟩
    (fun j (st : OccScanState) _ => st.m + j = a ∧ st.occ ≤ st.m)
    (fun j ⟨m, occ⟩ t ⟨hmj, hocc⟩ => by
      have hb := clientResult_readBit_le t (bitCfg d.occBase d, o + m)
      rw [clientResult_occBeforeStep]
      dsimp only at hmj hocc ⊢
      omega)
    (n := a) (a := ⟨0, 0⟩) (s := s) ⟨Nat.zero_add a, le_rfl⟩
  dsimp only [occBeforeProg]
  omega

private theorem clientState_occBefore (s : Memory.State) (x : OccBeforeArgs) :
    (Memory.spec 0).clientState s (occBeforeProg x) = s :=
  clientState_iterate_eq_of occBeforeStep ⟨x.d, x.o⟩
    (fun _ t => clientState_occBeforeStep t _) _ _ s

/-! ## Section 2: Scan records, invariants, and per-slot step programs -/

/-- Environment of the cluster scan `scanLoopProg`. The words are listed in the order
`((d, (o, (a, ℓ))), (occA, occA1))`. -/
@[ext] structure ScanEnv where
  /-- Cluster operation input. -/
  d : ClusterInput
  /-- Cluster start slot. -/
  o : ℕ
  /-- Offset of the target quotient within the cluster. -/
  a : ℕ
  /-- Cluster length. -/
  ℓ : ℕ
  /-- Occupied quotients before the target, `occBefore st o a`. -/
  occA : ℕ
  /-- Occupied quotients up to and including the target, `occBefore st o (a + 1)`. -/
  occA1 : ℕ

/-- The word layout of a `ScanEnv`. -/
@[expose] def ScanEnv.equiv : ScanEnv ≃ (ClusterInput × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ) where
  toFun env := ((env.d, (env.o, (env.a, env.ℓ))), (env.occA, env.occA1))
  invFun := fun ((d, (o, (a, ℓ))), (occA, occA1)) => ⟨d, o, a, ℓ, occA, occA1⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding ScanEnv := .ofEquiv ScanEnv.equiv

/-- Loop state of the cluster scan after `i` slots. The words are listed in the order
`((i, (runs, occI)), ((s₀, s), (e, qFound)))`. -/
@[ext] structure ScanState where
  /-- Slots scanned so far. -/
  i : ℕ
  /-- Run starts among the scanned slots. -/
  runs : ℕ
  /-- Occupied quotients among the scanned slots. -/
  occI : ℕ
  /-- Start of the target run, `calcRunStart`. -/
  s₀ : ℕ
  /-- Insertion target slot, `calcTargetSlot`. -/
  s : ℕ
  /-- End of the shift for a delete, `calcDeleteStop`. -/
  e : ℕ
  /-- Whether the target remainder was found (`0` or `1`), `queryAnyPrefix`. -/
  qFound : ℕ

/-- The word layout of a `ScanState`. -/
@[expose] def ScanState.equiv : ScanState ≃ (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) where
  toFun m := ((m.i, (m.runs, m.occI)), ((m.s₀, m.s), (m.e, m.qFound)))
  invFun := fun ((i, (runs, occI)), ((s₀, s), (e, qFound))) => ⟨i, runs, occI, s₀, s, e, qFound⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding ScanState := .ofEquiv ScanState.equiv

/-- Bounds on the scan environment at word width `w`. -/
private structure ScanEnv.Safe (w : ℕ) (env : ScanEnv) : Prop where
  clusterSafe : ClusterSafe w env.d
  o_lt : env.o < env.d.slotCap
  a_le_len : env.a ≤ env.ℓ
  len_le_cap : env.ℓ ≤ env.d.slotCap
  occA_le : env.occA ≤ env.d.slotCap
  occA1_le : env.occA1 ≤ env.d.slotCap + 1

/-- Bounds kept by the scan state: the counters and targets are at most the slots scanned, the
delete stop is at most the cluster length, and `qFound` is a bit. -/
private structure ScanState.Bounds (env : ScanEnv) (m : ScanState) : Prop where
  runs_le : m.runs ≤ m.i
  occI_le : m.occI ≤ m.i
  s₀_le : m.s₀ ≤ m.i
  s_le : m.s ≤ m.i
  e_le : m.e ≤ env.ℓ
  qFound_le : m.qFound ≤ 1

/-- Safety predicate for one step of `scanLoopProg`. -/
private structure ScanStepSafe (w : ℕ) (x : ScanEnv × ScanState) : Prop where
  envSafe : x.1.Safe w
  i_lt : x.2.i < x.1.ℓ
  stateBounds : x.2.Bounds x.1

/-- The three bits and fields read at one slot of the scan. The words are listed in the order
`(occ, (run, rem))`. -/
@[ext] private structure ScanReads where
  /-- Occupied bit. -/
  occ : ℕ
  /-- Run-start bit. -/
  run : ℕ
  /-- Stored remainder. -/
  rem : ℕ

/-- The word layout of a `ScanReads`. -/
private def ScanReads.equiv : ScanReads ≃ ℕ × (ℕ × ℕ) where
  toFun r := (r.occ, (r.run, r.rem))
  invFun := fun (occ, (run, rem)) => ⟨occ, run, rem⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding ScanReads := .ofEquiv ScanReads.equiv

/-- Read the occupied bit, run-start bit and remainder at slot offset `o + i`. -/
private def scanStepReadsProg (x : ScanEnv × ScanState) : Memory.Prog ScanReads := do
  let rawIdx ← pure (x.1.o + x.2.i)
  let occBit ← readBitProg (bitCfg x.1.d.occBase x.1.d, rawIdx)
  let runBit ← readBitProg (bitCfg x.1.d.runBase x.1.d, rawIdx)
  let remVal ← readRemProg (x.1.d, rawIdx)
  pure ⟨occBit, runBit, remVal⟩

private theorem realizes_scanStepReads :
    Realizes .exact scanStepReadsProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1.d ∧ x.1.o + x.2.i < 2 ^ w) (fun _ _ => 0) := by
  realize [realizes_readBit, realizes_readRem]
  · exact h.2
  · exact h.1.one_lt_two_pow
  · exact h.1.occ_lt
  · exact h.1.run_lt
  · exact h.1

private theorem clientResult_scanStepReads (t : Memory.State) (x : ScanEnv × ScanState) :
    (Memory.spec 0).clientResult t (scanStepReadsProg x) =
      ⟨(Memory.spec 0).clientResult t (readBitProg (bitCfg x.1.d.occBase x.1.d, x.1.o + x.2.i)),
        (Memory.spec 0).clientResult t (readBitProg (bitCfg x.1.d.runBase x.1.d, x.1.o + x.2.i)),
        (Memory.spec 0).clientResult t (readRemProg (x.1.d, x.1.o + x.2.i))⟩ := by
  unfold scanStepReadsProg
  rw [clientResult_bind, clientResult_pure, clientState_pure,
    clientResult_bind, clientState_readBit,
    clientResult_bind, clientState_readBit,
    clientResult_bind, clientState_readRem, clientResult_pure]

private theorem clientState_scanStepReads (t : Memory.State) (x : ScanEnv × ScanState) :
    (Memory.spec 0).clientState t (scanStepReadsProg x) = t := by
  unfold scanStepReadsProg
  rw [clientState_bind, clientResult_pure, clientState_pure,
    clientState_bind, clientState_readBit,
    clientState_bind, clientState_readBit,
    clientState_bind, clientState_readRem, clientState_pure]

/-- Input of the target, stop and query updates in one step of `scanLoopProg`: the environment,
the state before the step, the run count including the current slot, and the current slot's
remainder. The words are listed in the order `((env, st), (runs, rem))`. -/
structure ScanStepCtx where
  /-- Scan environment. -/
  env : ScanEnv
  /-- State before the step. -/
  st : ScanState
  /-- Run starts up to and including the current slot. -/
  runs : ℕ
  /-- Remainder stored at the current slot. -/
  rem : ℕ

/-- The word layout of a `ScanStepCtx`. -/
@[expose] def ScanStepCtx.equiv : ScanStepCtx ≃ (ScanEnv × ScanState) × (ℕ × ℕ) where
  toFun c := ((c.env, c.st), (c.runs, c.rem))
  invFun := fun ((env, st), (runs, rem)) => ⟨env, st, runs, rem⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding ScanStepCtx := .ofEquiv ScanStepCtx.equiv

/-- Update `(s₀, s)` during one step of `scanLoopProg`. -/
@[expose] def scanStepTargetProg (c : ScanStepCtx) : Memory.Prog (ℕ × ℕ) :=
  if c.runs ≤ c.env.occA then
    pure (c.st.s₀ + 1, c.st.s + 1)
  else if c.runs ≤ c.env.occA1 then
    if c.rem < c.env.d.rVal then pure (c.st.s₀, c.st.s + 1) else pure (c.st.s₀, c.st.s)
  else
    pure (c.st.s₀, c.st.s)

private theorem realizes_scanStepTarget :
    Realizes .exact scanStepTargetProg WordEncoding.encode WordEncoding.encode
      (fun w c _ => c.st.s₀ + 1 < 2 ^ w ∧ c.st.s + 1 < 2 ^ w)
      (fun _ _ => 0) := by
  realize <;> fits [h.1, h.2]

private theorem clientResult_scanStepTarget (t : Memory.State) (c : ScanStepCtx) :
    (Memory.spec 0).clientResult t (scanStepTargetProg c) =
      (if c.runs ≤ c.env.occA then c.st.s₀ + 1 else c.st.s₀,
        if c.runs ≤ c.env.occA ∨ (c.runs ≤ c.env.occA1 ∧ c.rem < c.env.d.rVal)
        then c.st.s + 1 else c.st.s) := by
  unfold scanStepTargetProg
  split_ifs <;> simp only [clientResult_pure, Prod.mk.injEq] <;> omega

private theorem clientState_scanStepTarget (t : Memory.State) (c : ScanStepCtx) :
    (Memory.spec 0).clientState t (scanStepTargetProg c) = t := by
  unfold scanStepTargetProg
  split_ifs <;> rfl

/-- Update `e` (`calcDeleteStop`) during one step of `scanLoopProg`. -/
private def scanStepStopProg (c : ScanStepCtx) : Memory.Prog ℕ :=
  if c.env.a < c.st.i then
    if c.st.occI < c.runs then
      if c.st.e = c.env.ℓ then pure c.st.i else pure c.st.e
    else pure c.st.e
  else pure c.st.e

private theorem realizes_scanStepStop :
    Realizes .exact scanStepStopProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private theorem clientResult_scanStepStop (t : Memory.State) (c : ScanStepCtx) :
    (Memory.spec 0).clientResult t (scanStepStopProg c) =
      if c.env.a < c.st.i ∧ c.st.occI < c.runs ∧ c.st.e = c.env.ℓ
      then c.st.i else c.st.e := by
  unfold scanStepStopProg
  split_ifs <;> simp only [clientResult_pure] <;> tauto

private theorem clientState_scanStepStop (t : Memory.State) (c : ScanStepCtx) :
    (Memory.spec 0).clientState t (scanStepStopProg c) = t := by
  unfold scanStepStopProg
  split_ifs <;> rfl

/-- Update `qFound` (`queryAnyPrefix`) during one step of `scanLoopProg`. -/
@[expose] def scanStepQueryProg (c : ScanStepCtx) : Memory.Prog ℕ :=
  if c.env.occA < c.runs then
    if c.runs ≤ c.env.occA1 then
      if c.rem = c.env.d.rVal then pure 1 else pure c.st.qFound
    else pure c.st.qFound
  else pure c.st.qFound

theorem realizes_scanStepQuery :
    Realizes .exact scanStepQueryProg WordEncoding.encode WordEncoding.encode
      (fun w _ _ => 1 < 2 ^ w) (fun _ _ => 0) := by
  realize
  exact h

private theorem clientResult_scanStepQuery (t : Memory.State) (c : ScanStepCtx) :
    (Memory.spec 0).clientResult t (scanStepQueryProg c) =
      if (c.env.occA < c.runs ∧ c.runs ≤ c.env.occA1) ∧ c.rem = c.env.d.rVal
      then 1 else c.st.qFound := by
  unfold scanStepQueryProg
  split_ifs <;> simp only [clientResult_pure] <;> omega

private theorem clientState_scanStepQuery (t : Memory.State) (c : ScanStepCtx) :
    (Memory.spec 0).clientState t (scanStepQueryProg c) = t := by
  unfold scanStepQueryProg
  split_ifs <;> rfl

@[local valid_prog]
private theorem validHistory_scanStepTarget (w : ℕ) (s : Memory.State) (x : ScanStepCtx) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (scanStepTargetProg x)) := by
  unfold scanStepTargetProg
  split_ifs <;> trivial

@[local valid_prog]
private theorem validHistory_scanStepStop (w : ℕ) (s : Memory.State) (x : ScanStepCtx) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (scanStepStopProg x)) := by
  unfold scanStepStopProg
  split_ifs <;> trivial

@[local valid_prog]
theorem validHistory_scanStepQuery (w : ℕ) (s : Memory.State) (x : ScanStepCtx) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (scanStepQueryProg x)) := by
  unfold scanStepQueryProg
  split_ifs <;> trivial

@[simp] private theorem memoryCost_scanStepTarget (x : ScanStepCtx) (s : Memory.State) :
    memoryCost (scanStepTargetProg x) s = 0 := by
  unfold scanStepTargetProg
  split_ifs <;> rfl

@[simp] private theorem memoryCost_scanStepStop (x : ScanStepCtx) (s : Memory.State) :
    memoryCost (scanStepStopProg x) s = 0 := by
  unfold scanStepStopProg
  split_ifs <;> rfl

@[simp] theorem memoryCost_scanStepQuery (x : ScanStepCtx) (s : Memory.State) :
    memoryCost (scanStepQueryProg x) s = 0 := by
  unfold scanStepQueryProg
  split_ifs <;> rfl

/-! ## Section 3: Cluster scan loop (`scanLoopProg`) and full scan (`scanClusterProg`) -/

/-- One step of the cluster scan over `i ∈ [0, ℓ)`. -/
private def scanLoopStep (x : ScanEnv × ScanState) : Memory.Prog ScanState := do
  let reads ← scanStepReadsProg x
  let runs ← pure (x.2.runs + reads.run)
  let tgt ← scanStepTargetProg ⟨x.1, x.2, runs, reads.rem⟩
  let e ← scanStepStopProg ⟨x.1, x.2, runs, reads.rem⟩
  let qFound ← scanStepQueryProg ⟨x.1, x.2, runs, reads.rem⟩
  pure ⟨x.2.i + 1, runs, x.2.occI + reads.occ, tgt.1, tgt.2, e, qFound⟩

private theorem realizes_scanLoopStep :
    Realizes .exact scanLoopStep WordEncoding.encode WordEncoding.encode
      (fun w x _ => ScanStepSafe w x) (fun _ _ => 0) := by
  realize [realizes_scanStepReads, realizes_scanStepTarget, realizes_scanStepStop,
      realizes_scanStepQuery] <;> {
    rcases h with ⟨⟨hcs, ho, ha, hℓ, hoccA, hoccA1⟩, hi, hruns, hoccI, hs₀, hs, he, hq⟩
    have h2w := hcs.two_cap_lt
    have h1w := hcs.one_lt_two_pow
    first
    | exact hcs
    | exact h1w
    | {
        have hb_occ := clientResult_readBit_le s (bitCfg d.1.d.occBase d.1.d, d.1.o + d.2.i)
        have hb_run := clientResult_readBit_le s (bitCfg d.1.d.runBase d.1.d, d.1.o + d.2.i)
        try rw [clientResult_scanStepReads]
        try dsimp only at *
        fits
      }
  }

private theorem clientState_scanLoopStep (t : Memory.State) (x : ScanEnv × ScanState) :
    (Memory.spec 0).clientState t (scanLoopStep x) = t := by
  unfold scanLoopStep
  rw [clientState_bind, clientState_scanStepReads,
    clientState_bind, clientResult_pure, clientState_pure,
    clientState_bind, clientState_scanStepTarget,
    clientState_bind, clientState_scanStepStop,
    clientState_bind, clientState_scanStepQuery, clientState_pure]

/-- One scan step advances `i` and preserves `ScanState.Bounds`. -/
private theorem clientResult_scanLoopStep_bounds (t : Memory.State) (x : ScanEnv × ScanState)
    (hi : x.2.i < x.1.ℓ) (hb : x.2.Bounds x.1) :
    ((Memory.spec 0).clientResult t (scanLoopStep x)).i = x.2.i + 1 ∧
    ((Memory.spec 0).clientResult t (scanLoopStep x)).Bounds x.1 := by
  rcases hb with ⟨hruns, hoccI, hs₀, hs, he, hq⟩
  unfold scanLoopStep
  rw [clientResult_bind, clientState_scanStepReads,
    clientResult_bind, clientResult_pure, clientState_pure,
    clientResult_bind, clientState_scanStepTarget,
    clientResult_bind, clientState_scanStepStop,
    clientResult_bind, clientState_scanStepQuery, clientResult_pure,
    clientResult_scanStepTarget, clientResult_scanStepStop, clientResult_scanStepQuery,
    clientResult_scanStepReads]
  have hb_occ := clientResult_readBit_le t (bitCfg x.1.d.occBase x.1.d, x.1.o + x.2.i)
  have hb_run := clientResult_readBit_le t (bitCfg x.1.d.runBase x.1.d, x.1.o + x.2.i)
  refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · dsimp only
    omega
  · dsimp only
    omega
  · dsimp only
    split_ifs <;> omega
  · dsimp only
    split_ifs <;> omega
  · dsimp only
    split_ifs <;> omega
  · dsimp only
    split_ifs <;> omega

/-- Iterate `scanLoopStep` `ℓ` times from `⟨0, 0, 0, 0, 0, ℓ, 0⟩`. -/
private def scanLoopProg (env : ScanEnv) : Memory.Prog ScanState :=
  iterate scanLoopStep env env.ℓ ⟨0, 0, 0, 0, 0, env.ℓ, 0⟩

private theorem realizes_scanLoop :
    Realizes .exact scanLoopProg WordEncoding.encode WordEncoding.encode
      (fun w env _ => env.Safe w) (fun _ _ => 0) := by
  realize [realizes_scanLoopStep]
  refine iterationSafe_of_stepInv _ _ w _
    (fun j (m : ScanState) _ => m.i + j = d.ℓ ∧ m.Bounds d) ?_
    ⟨Nat.zero_add _, ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, Nat.zero_le 1⟩⟩
  rintro j m t ⟨hij, hb⟩
  have hi : m.i < d.ℓ := by omega
  obtain ⟨hi', hb'⟩ := clientResult_scanLoopStep_bounds t (d, m) hi hb
  dsimp only at hi'
  exact ⟨⟨h, hi, hb⟩, by omega, hb'⟩

private theorem clientResult_scanLoop_bounds (s : Memory.State) (env : ScanEnv) :
    ((Memory.spec 0).clientResult s (scanLoopProg env)).i = env.ℓ ∧
    ((Memory.spec 0).clientResult s (scanLoopProg env)).Bounds env := by
  dsimp only [scanLoopProg]
  have h := iterate_invariant_of scanLoopStep env
    (fun j (m : ScanState) _ => m.i + j = env.ℓ ∧ m.Bounds env)
    (fun j m t ⟨hij, hb⟩ => by
      have hi : m.i < env.ℓ := by omega
      obtain ⟨hi', hb'⟩ := clientResult_scanLoopStep_bounds t (env, m) hi hb
      dsimp only at hi'
      exact ⟨by omega, hb'⟩)
    (n := env.ℓ) (a := ⟨0, 0, 0, 0, 0, env.ℓ, 0⟩) (s := s)
    ⟨Nat.zero_add _, ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, Nat.zero_le 1⟩⟩
  exact ⟨h.1, h.2⟩

private theorem clientState_scanLoop (s : Memory.State) (env : ScanEnv) :
    (Memory.spec 0).clientState s (scanLoopProg env) = s :=
  clientState_iterate_eq_of scanLoopStep env (fun _ t => clientState_scanLoopStep t _) _ _ s

/-- Result of the full cluster scan `scanClusterProg`. The words are listed in the order
`(occQ, ((s₀, s), (e, qFound)))`. -/
@[ext] structure ScanResult where
  /-- Whether the target quotient is occupied (`0` or `1`). -/
  occQ : ℕ
  /-- Start of the target run, `calcRunStart`. -/
  s₀ : ℕ
  /-- Insertion target slot, `calcTargetSlot`. -/
  s : ℕ
  /-- End of the shift for a delete, `calcDeleteStop`. -/
  e : ℕ
  /-- Whether the target remainder was found (`0` or `1`), `queryAnyPrefix`. -/
  qFound : ℕ

/-- The word layout of a `ScanResult`. -/
@[expose] def ScanResult.equiv : ScanResult ≃ ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) where
  toFun r := (r.occQ, ((r.s₀, r.s), (r.e, r.qFound)))
  invFun := fun (occQ, ((s₀, s), (e, qFound))) => ⟨occQ, s₀, s, e, qFound⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding ScanResult := .ofEquiv ScanResult.equiv

/-- Bounds on a scan of a cluster of length `ℓ`: the two flags are bits and the run start,
target slot and delete stop are at most `ℓ`. -/
structure ScanResult.Bounds (ℓ : ℕ) (r : ScanResult) : Prop where
  /-- Target occupancy flag is a bit (`0` or `1`). -/
  occQ_le : r.occQ ≤ 1
  /-- Run-start offset does not exceed `ℓ`. -/
  s₀_le : r.s₀ ≤ ℓ
  /-- Target insertion offset does not exceed `ℓ`. -/
  s_le : r.s ≤ ℓ
  /-- Delete-stop offset does not exceed `ℓ`. -/
  e_le : r.e ≤ ℓ
  /-- Query-found flag is a bit (`0` or `1`). -/
  qFound_le : r.qFound ≤ 1

/-- Full cluster scan of the cluster at `x = (d, ext)`. -/
def scanClusterProg (x : ClusterInput × ClusterExtent) : Memory.Prog ScanResult := do
  let occRes ← occBeforeProg ⟨x.1, x.2.o, x.2.a⟩
  let occQ ← readBitProg (bitCfg x.1.occBase x.1, x.1.qVal)
  let occA1 ← pure (occRes.occ + occQ)
  let m ← scanLoopProg ⟨x.1, x.2.o, x.2.a, x.2.ℓ, occRes.occ, occA1⟩
  pure ⟨occQ, m.s₀, m.s, m.e, m.qFound⟩

/-- Width-independent `Realizes .exact` certificate for `scanClusterProg`. -/
theorem realizes_scanCluster :
    Realizes .exact scanClusterProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1 ∧ x.2.Bounds x.1) (fun _ _ => 0) := by
  realize [realizes_occBefore, realizes_readBit, realizes_scanLoop] <;> {
    rcases d with ⟨d0, o, a, ℓ⟩
    rcases h with ⟨hcs, ho, ha, hℓ⟩
    first
    | exact ⟨hcs, ho, ha.trans hℓ⟩
    | exact hcs.one_lt_two_pow
    | exact hcs.occ_lt
    | {
        have h_occ := (clientResult_occBefore_bounds s ⟨d0, o, a⟩).2
        have h_occQ := clientResult_readBit_le s (bitCfg d0.occBase d0, d0.qVal)
        rw [clientState_occBefore]
        have h2w := hcs.two_cap_lt
        first
        | {
            dsimp only at h2w ha hℓ h_occ h_occQ ⊢
            fits
          }
        | {
            refine ⟨hcs, ho, ha, hℓ, ?_, ?_⟩
            · dsimp only at *
              omega
            · dsimp only at *
              omega
          }
      }
  }

theorem clientResult_scanCluster_bounds (s : Memory.State) (x : ClusterInput × ClusterExtent) :
    ((Memory.spec 0).clientResult s (scanClusterProg x)).Bounds x.2.ℓ := by
  rcases x with ⟨d, o, a, ℓ⟩
  unfold scanClusterProg
  rw [clientResult_bind, clientState_occBefore,
    clientResult_bind, clientState_readBit,
    clientResult_bind, clientResult_pure, clientState_pure,
    clientResult_bind, clientState_scanLoop, clientResult_pure]
  have h_occQ := clientResult_readBit_le s (bitCfg d.occBase d, d.qVal)
  obtain ⟨hi, ⟨_, _, hs₀, hs, he, hq⟩⟩ := clientResult_scanLoop_bounds s
    ⟨d, o, a, ℓ,
      ((Memory.spec 0).clientResult s (occBeforeProg ⟨d, o, a⟩)).occ,
      ((Memory.spec 0).clientResult s (occBeforeProg ⟨d, o, a⟩)).occ +
        (Memory.spec 0).clientResult s (readBitProg (bitCfg d.occBase d, d.qVal))⟩
  refine ⟨h_occQ, ?_, ?_, he, hq⟩
  · dsimp only at hi hs₀ ⊢
    omega
  · dsimp only at hi hs ⊢
    omega

theorem clientState_scanCluster (s : Memory.State) (x : ClusterInput × ClusterExtent) :
    (Memory.spec 0).clientState s (scanClusterProg x) = s := by
  unfold scanClusterProg
  rw [clientState_bind, clientState_occBefore,
    clientState_bind, clientState_readBit,
    clientState_bind, clientResult_pure, clientState_pure,
    clientState_bind, clientState_scanLoop, clientState_pure]

/-! ## Section 4: Admissibility (`ValidHistory`) and `memoryCost` bound -/

theorem validHistory_scanCluster {w : ℕ} {x : ClusterInput × ClusterExtent}
    {s : Memory.State} (hms : ClusterMemSafe w x.1 s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (scanClusterProg x)) := by
  unfold scanClusterProg occBeforeProg occBeforeStep scanLoopProg scanLoopStep scanStepReadsProg
  valid_prog

theorem memoryCost_scanCluster_le (x : ClusterInput × ClusterExtent) (s : Memory.State)
    (ha : x.2.a ≤ x.2.ℓ) :
    memoryCost (scanClusterProg x) s ≤ 4 * x.2.ℓ + 1 := by
  rcases x with ⟨d, o, a, ℓ⟩
  unfold scanClusterProg
  simp only [pure_bind, memoryCost_bind', memoryCost_readBit, memoryCost_pure]
  rw [clientState_occBefore, clientState_readBit]
  have hocc : memoryCost (occBeforeProg ⟨d, o, a⟩) s ≤ 1 * a :=
    memoryCost_iterate_le_of occBeforeStep 1 _
      (fun _ _ => by
        simp only [occBeforeStep, pure_bind, memoryCost_bind', memoryCost_readBit, memoryCost_pure]
        omega) _ _ s
  have hloop : memoryCost (scanLoopProg
      ⟨d, o, a, ℓ, ((Memory.spec 0).clientResult s (occBeforeProg ⟨d, o, a⟩)).occ,
        ((Memory.spec 0).clientResult s (occBeforeProg ⟨d, o, a⟩)).occ +
          (Memory.spec 0).clientResult s (readBitProg (bitCfg d.occBase d, d.qVal))⟩) s ≤ 3 * ℓ :=
    memoryCost_iterate_le_of scanLoopStep 3 _ (fun _ _ => by
      simp only [scanLoopStep, scanStepReadsProg, pure_bind, memoryCost_bind', memoryCost_readBit,
        memoryCost_readRem, memoryCost_scanStepTarget, memoryCost_scanStepStop,
        memoryCost_scanStepQuery, memoryCost_pure]
      omega) _ _ s
  dsimp only at ha ⊢
  omega

/-! ## Section 5: Pure prefix recurrences and semantic specification -/

section PrefixRecurrences

variable {b f : ℕ} (st : FilterState b f) (o : Fin (2 ^ b)) (a m : ℕ)

private theorem calcRunStart_succ :
    calcRunStart st o a (m + 1) =
      calcRunStart st o a m + (decide (runsBefore st o (m + 1) ≤ occBefore st o a)).toNat := by
  simp only [calcRunStart, List.range_succ, List.filter_append, List.length_append,
    List.filter_cons, List.filter_nil]
  cases decide (runsBefore st o (m + 1) ≤ occBefore st o a) <;> rfl

private theorem calcTargetSlot_succ (r : Fin (2 ^ f)) :
    calcTargetSlot st o a (m + 1) r =
      calcTargetSlot st o a m r +
        (decide (runsBefore st o (m + 1) ≤ occBefore st o a) ||
          (decide (runsBefore st o (m + 1) ≤ occBefore st o (a + 1)) &&
            decide (st.remAt (probeSlot b o m) < r))).toNat := by
  simp only [calcTargetSlot, List.range_succ, List.filter_append, List.length_append,
    List.filter_cons, List.filter_nil, Bool.decide_or, Bool.decide_and]
  cases (decide (runsBefore st o (m + 1) ≤ occBefore st o a) ||
    (decide (runsBefore st o (m + 1) ≤ occBefore st o (a + 1)) &&
      decide (st.remAt (probeSlot b o m) < r))) <;> rfl

private theorem calcDeleteStopPrefix_succ (ℓ : ℕ) (hm : m < ℓ) :
    calcDeleteStopPrefix st o a ℓ (m + 1) =
      if (decide (calcDeleteStopPrefix st o a ℓ m = ℓ) && decide (a < m) &&
          decide (occBefore st o m < runsBefore st o (m + 1))) then m
      else calcDeleteStopPrefix st o a ℓ m := by
  let P : ℕ → Bool := fun k => decide (a < k ∧ occBefore st o k < runsBefore st o (k + 1))
  have hcond_P : (decide (a < m) && decide (occBefore st o m < runsBefore st o (m + 1))) = P m := by
    simp [P, Bool.decide_and]
  change ((List.range (m + 1)).filter P).head?.getD ℓ =
    if (decide (((List.range m).filter P).head?.getD ℓ = ℓ) &&
      decide (a < m) && decide (occBefore st o m < runsBefore st o (m + 1))) = true then m
    else ((List.range m).filter P).head?.getD ℓ
  rw [Bool.and_assoc, hcond_P, List.range_succ, List.filter_append]
  cases hL : List.filter P (List.range m) with
  | nil =>
    simp only [List.nil_append, List.head?_nil, Option.getD_none, decide_true, Bool.true_and,
      List.filter_cons, List.filter_nil]
    cases P m <;> rfl
  | cons x xs =>
    have hx_mem : x ∈ List.filter P (List.range m) := by simp [hL]
    have hx_lt : x < m := List.mem_range.mp (List.mem_of_mem_filter hx_mem)
    have hne : x ≠ ℓ := by omega
    simp [hne]

private theorem queryAnyPrefix_succ (r : Fin (2 ^ f)) :
    queryAnyPrefix st o a (m + 1) r =
      (queryAnyPrefix st o a m r ||
        (decide (occBefore st o a < runsBefore st o (m + 1)) &&
          decide (runsBefore st o (m + 1) ≤ occBefore st o (a + 1)) &&
          decide (st.remAt (probeSlot b o m) = r))) := by
  simp [queryAnyPrefix, List.range_succ, List.any_append, Bool.decide_and, Bool.and_assoc]

end PrefixRecurrences

section Semantics

variable (base w w₀ n k : ℕ) (q o : Fin (2 ^ quotBits w₀ n)) (r : Fin (2 ^ remBits w₀ k))
  (opTag : ℕ) (s : Memory.State)

private theorem clientResult_occBefore_mk (a : ℕ) :
    (Memory.spec 0).clientResult s
      (occBeforeProg ⟨mkClusterInput base w w₀ n k q r opTag, o.val, a⟩) =
      ⟨a, occBefore (extractFilterState base w w₀ n k s.mem) o a⟩ := by
  dsimp only [occBeforeProg]
  obtain ⟨_, hm0, hocc⟩ := iterate_invariant_of occBeforeStep
    ⟨mkClusterInput base w w₀ n k q r opTag, o.val⟩
    (fun j st t => t = s ∧ st.m + j = a ∧
      st.occ = occBefore (extractFilterState base w w₀ n k s.mem) o st.m)
    (fun j ⟨m, occ⟩ t ⟨ht, hmj, hocc⟩ => by
      subst t
      rw [clientResult_occBeforeStep, clientState_occBeforeStep, clientResult_readBit_mk,
        maskedSlot_probeSlot o m]
      refine ⟨rfl, ?_, ?_⟩
      · dsimp only at hmj ⊢
        omega
      · dsimp only at hocc ⊢
        rw [hocc, occBefore_succ]
        change occBefore (extractFilterState base w w₀ n k s.mem) o m +
          ((extractFilterState base w w₀ n k s.mem).isOcc (probeSlot (quotBits w₀ n) o m)).toNat = _
        cases (extractFilterState base w w₀ n k s.mem).isOcc (probeSlot (quotBits w₀ n) o m) <;>
          simp)
    (n := a) (a := ⟨0, 0⟩) (s := s) ⟨rfl, Nat.zero_add a, rfl⟩
  have hm : ((Memory.spec 0).clientResult s
      (iterate occBeforeStep ⟨mkClusterInput base w w₀ n k q r opTag, o.val⟩ a ⟨0, 0⟩)).m = a := by
    simpa only [Nat.add_zero] using hm0
  ext
  · exact hm
  · rw [hocc, hm]

/-- Loop snapshot of `ScanState` after scanning `i` slots of a cluster of length `ℓ`. -/
private def scanSnapshot {b f : ℕ} (st : FilterState b f) (o : Fin (2 ^ b))
    (a ℓ : ℕ) (r : Fin (2 ^ f)) (i : ℕ) : ScanState :=
  ⟨i, runsBefore st o i, occBefore st o i, calcRunStart st o a i, calcTargetSlot st o a i r,
    calcDeleteStopPrefix st o a ℓ i, (queryAnyPrefix st o a i r).toNat⟩

private theorem clientResult_scanLoop_mk (a ℓ : ℕ) :
    (Memory.spec 0).clientResult s
      (scanLoopProg ⟨mkClusterInput base w w₀ n k q r opTag, o.val, a, ℓ,
        occBefore (extractFilterState base w w₀ n k s.mem) o a,
        occBefore (extractFilterState base w w₀ n k s.mem) o (a + 1)⟩) =
      scanSnapshot (extractFilterState base w w₀ n k s.mem) o a ℓ r ℓ := by
  set d := mkClusterInput base w w₀ n k q r opTag
  set st := extractFilterState base w w₀ n k s.mem
  set env : ScanEnv := ⟨d, o.val, a, ℓ, occBefore st o a, occBefore st o (a + 1)⟩
  obtain ⟨_, _, hfinal⟩ := iterate_invariant_of scanLoopStep env
    (fun j m t => t = s ∧ j ≤ ℓ ∧ m = scanSnapshot st o a ℓ r (ℓ - j))
    (fun j m t ⟨ht, hj, hm⟩ => by
      subst ht hm
      set i := ℓ - (j + 1)
      have hij : ℓ - j = i + 1 := by omega
      rw [clientState_scanLoopStep, hij]
      refine ⟨rfl, by omega, ?_⟩
      -- Phase 1: unfold one step of `scanLoopStep` and evaluate its read/update helpers.
      unfold scanLoopStep
      rw [clientResult_bind, clientState_scanStepReads,
        clientResult_bind, clientResult_pure, clientState_pure,
        clientResult_bind, clientState_scanStepTarget,
        clientResult_bind, clientState_scanStepStop,
        clientResult_bind, clientState_scanStepQuery, clientResult_pure,
        clientResult_scanStepTarget, clientResult_scanStepStop, clientResult_scanStepQuery,
        clientResult_scanStepReads]
      simp only [scanSnapshot, env, d, mkClusterInput_rVal, clientResult_readBit_mk,
        clientResult_readRem_mk, maskedSlot_probeSlot o i]
      -- Phase 2: advance the `runsBefore` and `occBefore` prefix counters by one slot.
      have hruns : runsBefore st o i +
          (extractBit (mkClusterInput base w w₀ n k q r opTag).runBase (quotBits w₀ n) w t.mem
            (probeSlot (quotBits w₀ n) o i)).toNat = runsBefore st o (i + 1) := by
        rw [runsBefore_succ]
        change runsBefore st o i + (st.isRunStart (probeSlot (quotBits w₀ n) o i)).toNat = _
        cases st.isRunStart _ <;> simp
      have hocc : occBefore st o i +
          (extractBit (mkClusterInput base w w₀ n k q r opTag).occBase (quotBits w₀ n) w t.mem
            (probeSlot (quotBits w₀ n) o i)).toNat = occBefore st o (i + 1) := by
        rw [occBefore_succ]
        change occBefore st o i + (st.isOcc (probeSlot (quotBits w₀ n) o i)).toNat = _
        cases st.isOcc _ <;> simp
      rw [hruns, hocc]
      -- Phase 3: match each of the seven `ScanState` fields against its recurrence.
      ext
      iterate 3 rfl
      · rw [calcRunStart_succ]
        split_ifs <;> simp [*]
      · rw [calcTargetSlot_succ]
        dsimp only [scanSnapshot]
        change (if runsBefore st o (i + 1) ≤ occBefore st o a ∨
            runsBefore st o (i + 1) ≤ occBefore st o (a + 1) ∧
              st.remAt (probeSlot (quotBits w₀ n) o i) < r then
            calcTargetSlot st o a i r + 1 else calcTargetSlot st o a i r) = _
        by_cases h1 : runsBefore st o (i + 1) ≤ occBefore st o a <;>
          by_cases h2 : runsBefore st o (i + 1) ≤ occBefore st o (a + 1) <;>
          by_cases h3 : st.remAt (probeSlot (quotBits w₀ n) o i) < r <;> simp [h1, h2, h3]
      · rw [calcDeleteStopPrefix_succ st o a i ℓ (by omega)]
        dsimp only [scanSnapshot]
        by_cases h1 : a < i <;>
          by_cases h2 : occBefore st o i < runsBefore st o (i + 1) <;>
          by_cases h3 : calcDeleteStopPrefix st o a ℓ i = ℓ <;>
          simp [h1, h2, h3]
      · rw [queryAnyPrefix_succ]
        dsimp only [st]
        simp only [← Fin.ext_iff]
        cases queryAnyPrefix (extractFilterState base w w₀ n k t.mem) o a i r <;>
          by_cases h1 : occBefore (extractFilterState base w w₀ n k t.mem) o a <
            runsBefore (extractFilterState base w w₀ n k t.mem) o (i + 1) <;>
          by_cases h2 : runsBefore (extractFilterState base w w₀ n k t.mem) o (i + 1) ≤
            occBefore (extractFilterState base w w₀ n k t.mem) o (a + 1) <;>
          by_cases h3 : (extractFilterState base w w₀ n k t.mem).remAt
              (probeSlot (quotBits w₀ n) o i) = r <;> simp [h1, h2, h3])
    (n := ℓ) (a := ⟨0, 0, 0, 0, 0, ℓ, 0⟩) (s := s)
    ⟨rfl, le_rfl, by
      rw [Nat.sub_self]
      rfl⟩
  rw [Nat.sub_zero] at hfinal
  exact hfinal

/-- Exact semantic specification of `scanClusterProg` on `mkClusterInput`. -/
theorem clientResult_scanCluster_mk (a ℓ : ℕ) (hq : probeSlot (quotBits w₀ n) o a = q) :
    (Memory.spec 0).clientResult s
      (scanClusterProg (mkClusterInput base w w₀ n k q r opTag, ⟨o.val, a, ℓ⟩)) =
      ⟨((extractFilterState base w w₀ n k s.mem).isOcc q).toNat,
        calcRunStart (extractFilterState base w w₀ n k s.mem) o a ℓ,
        calcTargetSlot (extractFilterState base w w₀ n k s.mem) o a ℓ r,
        calcDeleteStop (extractFilterState base w w₀ n k s.mem) o a ℓ,
        (queryAnyPrefix (extractFilterState base w w₀ n k s.mem) o a ℓ r).toNat⟩ := by
  set st := extractFilterState base w w₀ n k s.mem
  unfold scanClusterProg
  rw [clientResult_bind, clientState_occBefore, clientResult_occBefore_mk,
    clientResult_bind, clientState_readBit,
    clientResult_bind, clientResult_pure, clientState_pure,
    clientResult_bind, clientState_scanLoop, clientResult_pure]
  rw [mkClusterInput_qVal, clientResult_readBit_mk, maskedSlot_fin q]
  have hocc_a1 : occBefore st o a +
      (extractBit (mkClusterInput base w w₀ n k q r opTag).occBase (quotBits w₀ n) w
        s.mem q).toNat =
      occBefore st o (a + 1) := by
    rw [occBefore_succ, hq]
    change occBefore st o a + (st.isOcc q).toNat = _
    cases st.isOcc q <;> rfl
  rw [hocc_a1, clientResult_scanLoop_mk]
  rfl

end Semantics

end Cslib.DataStructure.ApproximateMembership.QuotientFilter
