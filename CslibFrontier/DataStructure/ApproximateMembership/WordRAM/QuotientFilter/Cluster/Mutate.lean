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
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg

/-!
# Cluster Slot Shifts and Post-Scan Insert / Delete Mutations

This module implements and certifies the mutating post-scan phases of the Word-RAM quotient
filter: slot copying (`copySlotProg`), right-shift insertion (`insertAfterScanProg`), and
left-shift deletion (`deleteAfterScanProg`), together with their width-independent `Realizes .exact`
certificates, memory admissibility, `memoryCost` bounds, and `FilterState` / `SlotFrame`
refinement theorems.

## Main definitions

* `InsertArgs`, `InsertArgs.equiv`, `InsertArgs.Safe`: named 6-field input record and safety
  envelope for post-scan insertion.
* `DeleteArgs`, `DeleteArgs.equiv`, `DeleteArgs.Safe`: named 5-field input record and safety
  envelope for post-scan deletion.
* `insertAfterScanProg`, `deleteAfterScanProg`: `Memory.Prog ℕ` mutators implementing
  `insertCluster` and `deleteCluster` after cluster extent discovery and scanning.

## Main results

* `realizes_insertAfterScan`, `realizes_deleteAfterScan`: width-independent `Realizes .exact`
  certificates for both mutators.
* `validHistory_insertAfterScan`, `validHistory_deleteAfterScan`, `memoryCost_insertAfterScan_le`,
  `memoryCost_deleteAfterScan_le`: memory admissibility and linear memory-cost bounds
  (`6 * ℓ + 10` for insert, `6 * e + 9` for delete).
* `extractFilterState_insertAfterScan_mk`, `extractFilterState_deleteAfterScan_mk`: pure
  `FilterState` refinement and `SlotFrame` preservation theorems matching `insertCluster` and
  `deleteCluster`.
* `FilterInv.calcTargetSlot_lt_calcDeleteStop_of_mem`: proves `s < e` for every active key
  `u ∈ S`, ensuring the non-empty shift branch of `deleteAfterScanProg` is always taken.

## Implementation notes

* All internal helper programs (`copySlotProg`, `shiftRightProg`, `shiftLeftProg`,
  `insertClearOldProg`, `insertWriteNewProg`, `deleteHasMoreProg`, `deleteUpdateRunProg`,
  `deleteClearEndProg`) take named `WordEncoding` structures so statements and proofs stay free
  of nested positional tuple projections.
* `InsertArgs.Safe` and `DeleteArgs.Safe` are `Prop`-valued structures with named fields.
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
attribute [local valid_prog] validHistory_readRunStart validHistory_readRem
  validHistory_writeFull validHistory_writeOcc validHistory_writeRunStart validHistory_writeRem

/-! ## Section 1: Shared slot copy and shift parameter records -/

/-- Arguments `(d, src, dst)` for copying `(isRunStart, remAt)` from slot `src` to `dst`. -/
@[ext] private structure CopySlotArgs where
  d : ClusterInput
  src : ℕ
  dst : ℕ

private def CopySlotArgs.equiv : CopySlotArgs ≃ ClusterInput × (ℕ × ℕ) where
  toFun a := (a.d, (a.src, a.dst))
  invFun := fun (d, (src, dst)) => ⟨d, src, dst⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding CopySlotArgs := .ofEquiv CopySlotArgs.equiv

/-- Shared loop environment `(d, o)` for cluster shift and mutation steps. -/
@[ext] private structure ShiftEnv where
  d : ClusterInput
  o : ℕ

private def ShiftEnv.equiv : ShiftEnv ≃ ClusterInput × ℕ where
  toFun e := (e.d, e.o)
  invFun := fun (d, o) => ⟨d, o⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding ShiftEnv := .ofEquiv ShiftEnv.equiv

/-- Arguments `(env, pos, count)` for right- or left-shift iteration loops. -/
@[ext] private structure ShiftArgs where
  env : ShiftEnv
  pos : ℕ
  count : ℕ

private def ShiftArgs.equiv : ShiftArgs ≃ ShiftEnv × (ℕ × ℕ) where
  toFun a := (a.env, (a.pos, a.count))
  invFun := fun (env, (pos, count)) => ⟨env, pos, count⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding ShiftArgs := .ofEquiv ShiftArgs.equiv

/-- Copy `(isRunStart, remAt)` from slot `x.src` to slot `x.dst`. -/
private def copySlotProg (x : CopySlotArgs) : Memory.Prog Unit := do
  let runBit ← readBitProg (bitCfg x.d.runBase x.d, x.src)
  let remVal ← readRemProg (x.d, x.src)
  let _ ← writeBitProg ⟨bitCfg x.d.runBase x.d, x.dst, runBit⟩
  writeRemProg ⟨x.d, x.dst, remVal⟩

private theorem realizes_copySlot :
    Realizes .exact copySlotProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.d) (fun _ _ => 0) := by
  realize [realizes_readBit, realizes_readRem, realizes_writeBit, realizes_writeRem]
  · exact h.one_lt_two_pow
  · exact h.run_lt
  · exact h
  · exact ⟨h.one_lt_two_pow, h.run_lt, h.pBitMask_lt,
      Nat.lt_succ_of_le (clientResult_readBit_le _ _)⟩
  · exact clientResult_readRem_le _ _

@[local valid_prog]
private theorem validHistory_copySlot {w : ℕ} {x : CopySlotArgs} {s : Memory.State}
    (hcs : ClusterSafe w x.d) (hms : ClusterMemSafe w x.d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (copySlotProg x)) := by
  rcases x with ⟨d, src, dst⟩
  unfold copySlotProg
  valid_prog [clientResult_readBit_le, clientResult_readRem_le]

private theorem memoryCost_copySlot (x : CopySlotArgs) (t : Memory.State) :
    memoryCost (copySlotProg x) t = 6 := by
  rcases x with ⟨d, src, dst⟩
  simp only [copySlotProg, memoryCost_bind', memoryCost_readBit, memoryCost_readRem,
    memoryCost_writeBit, memoryCost_writeRem]

/-! ## Section 2: Right-shift loop and `insertAfterScanProg` -/

/-- One step of the right-shift loop: copies `(isRunStart, remAt)` from `o + (pos - 1)` to
`o + pos` and decrements `pos`. -/
private def shiftRightStep (x : ShiftEnv × ℕ) : Memory.Prog ℕ := do
  let src ← pure (x.1.o + (x.2 - 1))
  let dst ← pure (x.1.o + x.2)
  let _ ← copySlotProg ⟨x.1.d, src, dst⟩
  pure (x.2 - 1)

private theorem realizes_shiftRightStep :
    Realizes .exact shiftRightStep WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1.d ∧ x.1.o < x.1.d.slotCap ∧ 1 ≤ x.2 ∧ x.2 ≤ x.1.d.slotCap)
      (fun _ _ => 0) := by
  realize [realizes_copySlot] <;> {
    rcases d with ⟨⟨d0, o⟩, pos⟩
    rcases h with ⟨hcs, ho, h1, hpos⟩
    have h2w := hcs.two_cap_lt
    first
    | exact hcs
    | {
        dsimp only at *
        first | fits | omega
      }
  }

private theorem clientResult_shiftRightStep (t : Memory.State) (x : ShiftEnv × ℕ) :
    (Memory.spec 0).clientResult t (shiftRightStep x) = x.2 - 1 := by
  unfold shiftRightStep
  simp only [pure_bind, clientResult_bind, clientResult_pure]

/-- Iterate `shiftRightStep` `x.count` times starting at `x.pos`. -/
private def shiftRightProg (x : ShiftArgs) : Memory.Prog ℕ :=
  iterate shiftRightStep x.env x.count x.pos

/-- Safety predicate for `shiftRightProg` at word width `w`. -/
private structure ShiftRightSafe (w : ℕ) (x : ShiftArgs) : Prop where
  clusterSafe : ClusterSafe w x.env.d
  o_lt : x.env.o < x.env.d.slotCap
  count_le : x.count ≤ x.pos
  pos_le : x.pos ≤ x.env.d.slotCap

private theorem realizes_shiftRight :
    Realizes .exact shiftRightProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ShiftRightSafe w x) (fun _ _ => 0) := by
  realize [realizes_shiftRightStep]
  refine iterationSafe_of_stepInv _ _ w _
    (fun j (pos : ℕ) _ => j ≤ pos ∧ pos ≤ d.pos)
    ?_ ⟨h.count_le, le_rfl⟩
  rintro j pos t ⟨hj, hpos⟩
  rcases h with ⟨hcs, ho, hle, hmax⟩
  refine ⟨⟨hcs, ho, ?_, ?_⟩, ?_⟩
  · change 1 ≤ pos
    omega
  · change pos ≤ d.env.d.slotCap
    omega
  · rw [clientResult_shiftRightStep]
    dsimp only
    omega

/-- Arguments for `insertClearOldProg`. -/
@[ext] private structure InsertClearArgs where
  env : ShiftEnv
  occQ : ℕ
  s₀ : ℕ
  s : ℕ

private def InsertClearArgs.equiv : InsertClearArgs ≃ ShiftEnv × (ℕ × (ℕ × ℕ)) where
  toFun a := (a.env, (a.occQ, (a.s₀, a.s)))
  invFun := fun (env, (occQ, (s₀, s))) => ⟨env, occQ, s₀, s⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding InsertClearArgs := .ofEquiv InsertClearArgs.equiv

/-- Clear old `isRunStart` at `o + s₀` when `occQ = 1` and `s = s₀`. -/
private def insertClearOldProg (x : InsertClearArgs) : Memory.Prog Unit := do
  let idx ← pure (x.env.o + x.s₀)
  let z ← pure 0
  if x.occQ = 1 then
    if x.s = x.s₀ then
      writeBitProg ⟨bitCfg x.env.d.runBase x.env.d, idx, z⟩
    else
      pure ()
  else
    pure ()

private theorem realizes_insertClearOld :
    Realizes .exact insertClearOldProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.env.d ∧ x.env.o + x.s₀ < 2 ^ w) (fun _ _ => 0) := by
  realize [realizes_writeBit]
  · exact h.2
  · exact h.1.one_lt_two_pow
  · exact ⟨h.1.one_lt_two_pow, h.1.run_lt, h.1.pBitMask_lt, Nat.zero_lt_two⟩

/-- Arguments for `insertWriteNewProg`. -/
@[ext] private structure InsertWriteArgs where
  env : ShiftEnv
  s₀ : ℕ
  s : ℕ
  ℓ : ℕ

private def InsertWriteArgs.equiv : InsertWriteArgs ≃ ShiftEnv × ((ℕ × ℕ) × ℕ) where
  toFun a := (a.env, ((a.s₀, a.s), a.ℓ))
  invFun := fun (env, ((s₀, s), ℓ)) => ⟨env, s₀, s, ℓ⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding InsertWriteArgs := .ofEquiv InsertWriteArgs.equiv

/-- Safety envelope for `insertWriteNewProg` at word width `w`. -/
private structure InsertWriteArgs.Safe (w : ℕ) (x : InsertWriteArgs) : Prop where
  clusterSafe : ClusterSafe w x.env.d
  o_lt : x.env.o < x.env.d.slotCap
  s_le : x.s ≤ x.ℓ
  len_le : x.ℓ ≤ x.env.d.slotCap

/-- Write the newly inserted slot at `o + s`, set `isOcc` at `q`, and set `isFull` at `o + ℓ`. -/
private def insertWriteNewProg (x : InsertWriteArgs) : Memory.Prog ℕ := do
  let isStart ← pure (if x.s = x.s₀ then 1 else 0)
  let dstS ← pure (x.env.o + x.s)
  let dstL ← pure (x.env.o + x.ℓ)
  let one ← pure 1
  let _ ← writeBitProg ⟨bitCfg x.env.d.runBase x.env.d, dstS, isStart⟩
  let _ ← writeRemProg ⟨x.env.d, dstS, x.env.d.rVal⟩
  let _ ← writeBitProg ⟨bitCfg x.env.d.occBase x.env.d, x.env.d.qVal, one⟩
  let _ ← writeBitProg ⟨bitCfg x.env.d.fullBase x.env.d, dstL, one⟩
  pure 0

private theorem realizes_insertWriteNew :
    Realizes .exact insertWriteNewProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => x.Safe w) (fun _ _ => 0) := by
  realize [realizes_writeBit, realizes_writeRem] <;> {
    rcases d with ⟨⟨d0, o⟩, s₀, s_idx, ℓ⟩
    rcases h with ⟨hcs, ho, hs, hℓ⟩
    have h2w := hcs.two_cap_lt
    have h1w := hcs.one_lt_two_pow
    first
    | exact h1w
    | exact hcs
    | exact hcs.r_le
    | exact ⟨h1w, hcs.occ_lt, hcs.pBitMask_lt, Nat.one_lt_two⟩
    | exact ⟨h1w, hcs.full_lt, hcs.pBitMask_lt, Nat.one_lt_two⟩
    | {
        refine ⟨h1w, hcs.run_lt, hcs.pBitMask_lt, ?_⟩
        dsimp only at *
        split_ifs <;> omega
      }
    | {
        dsimp only at *
        fits
      }
  }

/-- Input record for the post-scan insertion phase `insertAfterScanProg`. -/
@[ext] structure InsertArgs where
  /-- Cluster operation input parameters. -/
  d : ClusterInput
  /-- Cluster start slot `o`. -/
  o : ℕ
  /-- Whether the target quotient is already occupied (`0` or `1`). -/
  occQ : ℕ
  /-- Cluster length `ℓ`. -/
  ℓ : ℕ
  /-- Start of the target run `s₀`. -/
  s₀ : ℕ
  /-- Target insertion offset `s`. -/
  s : ℕ

/-- The word layout of `InsertArgs`. -/
@[expose] def InsertArgs.equiv : InsertArgs ≃ (ClusterInput × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) where
  toFun a := ((a.d, a.o), ((a.occQ, a.ℓ), (a.s₀, a.s)))
  invFun := fun ((d, o), ((occQ, ℓ), (s₀, s))) => ⟨d, o, occQ, ℓ, s₀, s⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding InsertArgs := .ofEquiv InsertArgs.equiv

/-- Safety envelope for `insertAfterScanProg` at word width `w`. -/
structure InsertArgs.Safe (w : ℕ) (x : InsertArgs) : Prop where
  /-- Underlying `ClusterInput` is safe at word width `w`. -/
  clusterSafe : ClusterSafe w x.d
  /-- Cluster start slot lies below `slotCap`. -/
  o_lt : x.o < x.d.slotCap
  /-- Run-start offset does not exceed cluster length. -/
  s₀_le : x.s₀ ≤ x.ℓ
  /-- Target insertion offset does not exceed cluster length. -/
  s_le : x.s ≤ x.ℓ
  /-- Cluster length does not exceed `slotCap`. -/
  len_le : x.ℓ ≤ x.d.slotCap

/-- Post-scan phase of `insertCluster`: clear old run-start if superseded, right-shift
`[s .. ℓ)`, and write the new entry and metadata bits. -/
def insertAfterScanProg (x : InsertArgs) : Memory.Prog ℕ := do
  let env : ShiftEnv := ⟨x.d, x.o⟩
  let _ ← insertClearOldProg ⟨env, x.occQ, x.s₀, x.s⟩
  let count ← pure (x.ℓ - x.s)
  let _ ← shiftRightProg ⟨env, x.ℓ, count⟩
  insertWriteNewProg ⟨env, x.s₀, x.s, x.ℓ⟩

/-- Width-independent `Realizes .exact` certificate for `insertAfterScanProg`. -/
theorem realizes_insertAfterScan :
    Realizes .exact insertAfterScanProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => x.Safe w) (fun _ _ => 0) := by
  realize [realizes_insertClearOld, realizes_shiftRight, realizes_insertWriteNew] <;> {
    rcases d with ⟨d0, o, occQ, ℓ, s₀, s_idx⟩
    rcases h with ⟨hcs, ho, hs₀, hs, hℓ⟩
    have h2w := hcs.two_cap_lt
    first
    | exact hcs
    | {
        refine ⟨hcs, ho, ?_, hℓ⟩
        dsimp only at *
        omega
      }
    | {
        dsimp only at *
        first | fits | omega
      }
  }

theorem validHistory_insertAfterScan {w : ℕ} {x : InsertArgs} {s : Memory.State}
    (hcs : ClusterSafe w x.d) (hms : ClusterMemSafe w x.d s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (insertAfterScanProg x)) := by
  unfold insertAfterScanProg insertClearOldProg shiftRightProg shiftRightStep insertWriteNewProg
  valid_prog [hcs.r_le]
  split_ifs
  · exact Nat.one_lt_two
  · exact Nat.zero_lt_two

theorem memoryCost_insertAfterScan_le (x : InsertArgs) (s : Memory.State) :
    memoryCost (insertAfterScanProg x) s ≤ 6 * x.ℓ + 10 := by
  rcases x with ⟨d, o, occQ, ℓ, s₀, s_idx⟩
  simp only [insertAfterScanProg, pure_bind, memoryCost_bind']
  set env : ShiftEnv := ⟨d, o⟩
  set s₁ := (Memory.spec 0).clientState s (insertClearOldProg ⟨env, occQ, s₀, s_idx⟩)
  set s₂ := (Memory.spec 0).clientState s₁ (shiftRightProg ⟨env, ℓ, ℓ - s_idx⟩)
  have hclear : memoryCost (insertClearOldProg ⟨env, occQ, s₀, s_idx⟩) s ≤ 2 := by
    dsimp only [insertClearOldProg, pure_bind]
    split_ifs <;> simp [memoryCost_writeBit]
  have hshift : memoryCost (shiftRightProg ⟨env, ℓ, ℓ - s_idx⟩) s₁ ≤ 6 * (ℓ - s_idx) :=
    memoryCost_iterate_le_of shiftRightStep 6 _ (fun _ _ => by
      simp only [shiftRightStep, pure_bind, memoryCost_bind', memoryCost_copySlot, memoryCost_pure]
      omega) _ _ s₁
  have hwrite : memoryCost (insertWriteNewProg ⟨env, s₀, s_idx, ℓ⟩) s₂ = 8 := by
    simp only [insertWriteNewProg, pure_bind, memoryCost_bind', memoryCost_writeBit,
      memoryCost_writeRem, memoryCost_pure]
  stride_omega

/-! ## Section 3: Left-shift loop and `deleteAfterScanProg` -/

/-- One step of the left-shift loop: copies `(isRunStart, remAt)` from `o + (pos + 1)` to
`o + pos` and increments `pos`. -/
private def shiftLeftStep (x : ShiftEnv × ℕ) : Memory.Prog ℕ := do
  let src ← pure (x.1.o + (x.2 + 1))
  let dst ← pure (x.1.o + x.2)
  let _ ← copySlotProg ⟨x.1.d, src, dst⟩
  pure (x.2 + 1)

private theorem realizes_shiftLeftStep :
    Realizes .exact shiftLeftStep WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1.d ∧ x.1.o < x.1.d.slotCap ∧ x.2 + 1 ≤ x.1.d.slotCap)
      (fun _ _ => 0) := by
  realize [realizes_copySlot] <;> {
    rcases d with ⟨⟨d0, o⟩, pos⟩
    rcases h with ⟨hcs, ho, hpos⟩
    have h2w := hcs.two_cap_lt
    first
    | exact hcs
    | {
        dsimp only at *
        fits
      }
  }

private theorem clientResult_shiftLeftStep (t : Memory.State) (x : ShiftEnv × ℕ) :
    (Memory.spec 0).clientResult t (shiftLeftStep x) = x.2 + 1 := by
  unfold shiftLeftStep
  simp only [pure_bind, clientResult_bind, clientResult_pure]

/-- Iterate `shiftLeftStep` `x.count` times starting at `x.pos`. -/
private def shiftLeftProg (x : ShiftArgs) : Memory.Prog ℕ :=
  iterate shiftLeftStep x.env x.count x.pos

/-- Safety predicate for `shiftLeftProg` at word width `w`. -/
private structure ShiftLeftSafe (w : ℕ) (x : ShiftArgs) : Prop where
  clusterSafe : ClusterSafe w x.env.d
  o_lt : x.env.o < x.env.d.slotCap
  sum_le : x.pos + x.count ≤ x.env.d.slotCap

private theorem realizes_shiftLeft :
    Realizes .exact shiftLeftProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ShiftLeftSafe w x) (fun _ _ => 0) := by
  realize [realizes_shiftLeftStep]
  refine iterationSafe_of_stepInv _ _ w _
    (fun j (pos : ℕ) _ => pos + j ≤ d.env.d.slotCap)
    ?_ h.sum_le
  rintro j pos t hpos
  rcases h with ⟨hcs, ho, _⟩
  refine ⟨⟨hcs, ho, ?_⟩, ?_⟩
  · change pos + 1 ≤ d.env.d.slotCap
    omega
  · rw [clientResult_shiftLeftStep]
    dsimp only at *
    omega

/-- Arguments for `deleteHasMoreProg`. -/
@[ext] private structure DeleteHasMoreArgs where
  env : ShiftEnv
  s₀ : ℕ
  e : ℕ

private def DeleteHasMoreArgs.equiv : DeleteHasMoreArgs ≃ ShiftEnv × (ℕ × ℕ) where
  toFun a := (a.env, (a.s₀, a.e))
  invFun := fun (env, (s₀, e)) => ⟨env, s₀, e⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding DeleteHasMoreArgs := .ofEquiv DeleteHasMoreArgs.equiv

/-- Safety envelope for `deleteHasMoreProg` at word width `w`. -/
private structure DeleteHasMoreArgs.Safe (w : ℕ) (x : DeleteHasMoreArgs) : Prop where
  clusterSafe : ClusterSafe w x.env.d
  o_lt : x.env.o < x.env.d.slotCap
  s₀_le : x.s₀ ≤ x.env.d.slotCap
  e_le : x.e ≤ x.env.d.slotCap

/-- Compute `hasMore = (decide (s₀ + 1 < e) && !st.isRunStart (probeSlot b o (s₀ + 1))).toNat`. -/
private def deleteHasMoreProg (x : DeleteHasMoreArgs) : Memory.Prog ℕ :=
  if x.s₀ + 1 < x.e then do
    let rNext ← readBitProg (bitCfg x.env.d.runBase x.env.d, x.env.o + (x.s₀ + 1))
    if rNext = 0 then pure 1 else pure 0
  else
    pure 0

private theorem realizes_deleteHasMore :
    Realizes .exact deleteHasMoreProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => x.Safe w) (fun _ _ => 0) := by
  realize [realizes_readBit] <;> {
    rcases d with ⟨⟨d0, o⟩, s₀, e⟩
    rcases h with ⟨hcs, ho, hs₀, he⟩
    have h2w := hcs.two_cap_lt
    have h1w := hcs.one_lt_two_pow
    dsimp only at *
    first | exact h1w | exact hcs.run_lt | fits
  }

/-- Arguments for `deleteUpdateRunProg`. -/
@[ext] private structure DeleteUpdateRunArgs where
  env : ShiftEnv
  hasMore : ℕ
  s₀ : ℕ
  s : ℕ

private def DeleteUpdateRunArgs.equiv : DeleteUpdateRunArgs ≃ ShiftEnv × (ℕ × (ℕ × ℕ)) where
  toFun a := (a.env, (a.hasMore, (a.s₀, a.s)))
  invFun := fun (env, (hasMore, (s₀, s))) => ⟨env, hasMore, s₀, s⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding DeleteUpdateRunArgs := .ofEquiv DeleteUpdateRunArgs.equiv

/-- Update `isOcc` at `q` or `isRunStart` at `o + s₀` after `shiftLeft`. -/
private def deleteUpdateRunProg (x : DeleteUpdateRunArgs) : Memory.Prog Unit := do
  let idx ← pure (x.env.o + x.s₀)
  let z ← pure 0
  let one ← pure 1
  if x.hasMore = 0 then
    writeBitProg ⟨bitCfg x.env.d.occBase x.env.d, x.env.d.qVal, z⟩
  else if x.s = x.s₀ then
    writeBitProg ⟨bitCfg x.env.d.runBase x.env.d, idx, one⟩
  else
    pure ()

private theorem realizes_deleteUpdateRun :
    Realizes .exact deleteUpdateRunProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.env.d ∧ x.env.o + x.s₀ < 2 ^ w) (fun _ _ => 0) := by
  realize [realizes_writeBit]
  · exact h.2
  · exact h.1.one_lt_two_pow
  · exact ⟨h.1.one_lt_two_pow, h.1.occ_lt, h.1.pBitMask_lt, Nat.zero_lt_two⟩
  · exact ⟨h.1.one_lt_two_pow, h.1.run_lt, h.1.pBitMask_lt, Nat.one_lt_two⟩

/-- Clear `(isFull, isRunStart, remAt)` at `o + (e - 1)`. -/
private def deleteClearEndProg (x : ShiftEnv × ℕ) : Memory.Prog Unit := do
  let rawEnd ← pure (x.1.o + (x.2 - 1))
  let z ← pure 0
  let _ ← writeBitProg ⟨bitCfg x.1.d.fullBase x.1.d, rawEnd, z⟩
  let _ ← writeBitProg ⟨bitCfg x.1.d.runBase x.1.d, rawEnd, z⟩
  writeRemProg ⟨x.1.d, rawEnd, z⟩

private theorem realizes_deleteClearEnd :
    Realizes .exact deleteClearEndProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1.d ∧ x.1.o < x.1.d.slotCap ∧ 1 ≤ x.2 ∧ x.2 ≤ x.1.d.slotCap)
      (fun _ _ => 0) := by
  realize [realizes_writeBit, realizes_writeRem] <;> {
    rcases d with ⟨⟨d0, o⟩, e⟩
    rcases h with ⟨hcs, ho, h1, he⟩
    have h2w := hcs.two_cap_lt
    dsimp only at *
    first
    | exact hcs
    | exact ⟨hcs.one_lt_two_pow, hcs.full_lt, hcs.pBitMask_lt, Nat.zero_lt_two⟩
    | exact ⟨hcs.one_lt_two_pow, hcs.run_lt, hcs.pBitMask_lt, Nat.zero_lt_two⟩
    | exact Nat.zero_le _
    | fits | omega
  }

/-- Input record for the post-scan deletion phase `deleteAfterScanProg`. -/
@[ext] structure DeleteArgs where
  /-- Cluster operation input parameters. -/
  d : ClusterInput
  /-- Cluster start slot `o`. -/
  o : ℕ
  /-- Start of the target run `s₀`. -/
  s₀ : ℕ
  /-- Target deletion offset `s`. -/
  s : ℕ
  /-- Delete-stop offset `e`. -/
  e : ℕ

/-- The word layout of `DeleteArgs`. -/
@[expose] def DeleteArgs.equiv : DeleteArgs ≃ (ClusterInput × ℕ) × ((ℕ × ℕ) × ℕ) where
  toFun a := ((a.d, a.o), ((a.s₀, a.s), a.e))
  invFun := fun ((d, o), ((s₀, s), e)) => ⟨d, o, s₀, s, e⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding DeleteArgs := .ofEquiv DeleteArgs.equiv

/-- Safety envelope for `deleteAfterScanProg` at word width `w`. -/
structure DeleteArgs.Safe (w : ℕ) (x : DeleteArgs) : Prop where
  /-- Underlying `ClusterInput` is safe at word width `w`. -/
  clusterSafe : ClusterSafe w x.d
  /-- Cluster start slot lies below `slotCap`. -/
  o_lt : x.o < x.d.slotCap
  /-- Run-start offset does not exceed `slotCap`. -/
  s₀_le : x.s₀ ≤ x.d.slotCap
  /-- Target deletion offset does not exceed `slotCap`. -/
  s_le : x.s ≤ x.d.slotCap
  /-- Delete-stop offset does not exceed `slotCap`. -/
  e_le : x.e ≤ x.d.slotCap

/-- Post-scan phase of `deleteCluster`: compute `hasMore`, left-shift `[s + 1 .. e)`, update
`isOcc` / `isRunStart`, and clear `o + (e - 1)`. -/
def deleteAfterScanProg (x : DeleteArgs) : Memory.Prog ℕ :=
  if x.s < x.e then do
    let env : ShiftEnv := ⟨x.d, x.o⟩
    let hasMore ← deleteHasMoreProg ⟨env, x.s₀, x.e⟩
    let count ← pure (x.e - 1 - x.s)
    let _ ← shiftLeftProg ⟨env, x.s, count⟩
    let _ ← deleteUpdateRunProg ⟨env, hasMore, x.s₀, x.s⟩
    let _ ← deleteClearEndProg (env, x.e)
    pure 0
  else
    pure 0

/-- Width-independent `Realizes .exact` certificate for `deleteAfterScanProg`. -/
theorem realizes_deleteAfterScan :
    Realizes .exact deleteAfterScanProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => x.Safe w) (fun _ _ => 0) := by
  realize [realizes_deleteHasMore, realizes_shiftLeft, realizes_deleteUpdateRun,
      realizes_deleteClearEnd] <;> {
    rcases d with ⟨d0, o, s₀, s_idx, e⟩
    rcases h with ⟨hcs, ho, hs₀, hs, he⟩
    have h2w := hcs.two_cap_lt
    first
    | exact hcs
    | exact ho
    | exact he
    | exact ⟨hcs, ho, hs₀, he⟩
    | {
        refine ⟨hcs, ho, ?_⟩
        dsimp only at *
        omega
      }
    | {
        dsimp only at *
        first | fits | omega
      }
  }

theorem validHistory_deleteAfterScan {w : ℕ} {x : DeleteArgs} {s : Memory.State}
    (hcs : ClusterSafe w x.d) (hms : ClusterMemSafe w x.d s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (deleteAfterScanProg x)) := by
  unfold deleteAfterScanProg deleteHasMoreProg shiftLeftProg shiftLeftStep
    deleteUpdateRunProg deleteClearEndProg
  valid_prog

theorem memoryCost_deleteAfterScan_le (x : DeleteArgs) (s : Memory.State) :
    memoryCost (deleteAfterScanProg x) s ≤ 6 * x.e + 9 := by
  rcases x with ⟨d, o, s₀, s_idx, e⟩
  dsimp only [deleteAfterScanProg]
  split_ifs
  · simp only [pure_bind, memoryCost_bind', memoryCost_pure]
    set env : ShiftEnv := ⟨d, o⟩
    set a := (Memory.spec 0).clientResult s (deleteHasMoreProg ⟨env, s₀, e⟩)
    set s₁ := (Memory.spec 0).clientState s (deleteHasMoreProg ⟨env, s₀, e⟩)
    set s₂ := (Memory.spec 0).clientState s₁ (shiftLeftProg ⟨env, s_idx, e - 1 - s_idx⟩)
    set s₃ := (Memory.spec 0).clientState s₂ (deleteUpdateRunProg ⟨env, a, s₀, s_idx⟩)
    have hmore : memoryCost (deleteHasMoreProg ⟨env, s₀, e⟩) s ≤ 1 := by
      dsimp only [deleteHasMoreProg]
      split_ifs
      · rw [memoryCost_bind', memoryCost_readBit]
        split_ifs <;> simp
      · simp
    have hshift : memoryCost (shiftLeftProg ⟨env, s_idx, e - 1 - s_idx⟩) s₁ ≤
        6 * (e - 1 - s_idx) :=
      memoryCost_iterate_le_of shiftLeftStep 6 _ (fun _ _ => by
        simp only [shiftLeftStep, pure_bind, memoryCost_bind', memoryCost_copySlot, memoryCost_pure]
        omega) _ _ s₁
    have hupd : memoryCost (deleteUpdateRunProg ⟨env, a, s₀, s_idx⟩) s₂ ≤ 2 := by
      dsimp only [deleteUpdateRunProg, pure_bind]
      split_ifs <;> simp [memoryCost_writeBit]
    have hclr : memoryCost (deleteClearEndProg (env, e)) s₃ = 6 := by
      simp only [deleteClearEndProg, pure_bind, memoryCost_bind', memoryCost_writeBit,
        memoryCost_writeRem]
    stride_omega
  · simp

/-! ## Section 4: Semantic refinement and `SlotFrame` specifications -/

section Semantics

variable (base w w₀ n k : ℕ) (q o : Fin (2 ^ quotBits w₀ n)) (r : Fin (2 ^ remBits w₀ k))
  (opTag : ℕ) (s : Memory.State)

private theorem copySlot_spec_mk (srcIdx dstIdx : ℕ) :
    extractFilterState base w w₀ n k
      ((Memory.spec 0).clientState s
        (copySlotProg ⟨mkClusterInput base w w₀ n k q r opTag,
          o.val + srcIdx, o.val + dstIdx⟩)).mem =
      ((extractFilterState base w w₀ n k s.mem).setRunStart
          (probeSlot (quotBits w₀ n) o dstIdx)
          ((extractFilterState base w w₀ n k s.mem).isRunStart
            (probeSlot (quotBits w₀ n) o srcIdx))).setRem
        (probeSlot (quotBits w₀ n) o dstIdx)
        ((extractFilterState base w w₀ n k s.mem).remAt
          (probeSlot (quotBits w₀ n) o srcIdx)) ∧
    SlotFrame base w w₀ n k s
      ((Memory.spec 0).clientState s
        (copySlotProg ⟨mkClusterInput base w w₀ n k q r opTag,
          o.val + srcIdx, o.val + dstIdx⟩)) := by
  dsimp only [copySlotProg]
  rw [clientState_bind, clientState_readBit,
    clientState_bind, clientState_readRem,
    clientState_bind,
    clientResult_readBit_mk, clientResult_readRem_mk, maskedSlot_probeSlot o srcIdx]
  refine ⟨?_, (slotFrame_writeRunStart_mk base w w₀ n k q r opTag s _ _).trans
    (slotFrame_writeRem_mk base w w₀ n k q r opTag _ _ _)⟩
  rw [extractFilterState_writeRem_mk, extractFilterState_writeRunStart_mk,
    maskedSlot_probeSlot o dstIdx]
  rfl

private theorem extractFilterState_shiftRight_aux (s_idx rem : ℕ) :
    extractFilterState base w w₀ n k
      ((Memory.spec 0).clientState s
        (iterate shiftRightStep ⟨mkClusterInput base w w₀ n k q r opTag, o.val⟩ rem
          (s_idx + rem))).mem =
      shiftRight (extractFilterState base w w₀ n k s.mem) o s_idx rem ∧
    SlotFrame base w w₀ n k s
      ((Memory.spec 0).clientState s
        (iterate shiftRightStep ⟨mkClusterInput base w w₀ n k q r opTag, o.val⟩ rem
          (s_idx + rem))) := by
  set d := mkClusterInput base w w₀ n k q r opTag
  induction rem generalizing s with
  | zero => exact ⟨rfl, SlotFrame.refl _ _ _ _ _ _⟩
  | succ rem ih =>
    change extractFilterState _ _ _ _ _
      ((Memory.spec 0).clientState s
        (shiftRightStep (⟨d, o.val⟩, s_idx + (rem + 1)) >>=
          iterate shiftRightStep ⟨d, o.val⟩ rem)).mem = _ ∧ _
    have hstep := copySlot_spec_mk base w w₀ n k q o r opTag s (s_idx + rem) (s_idx + rem + 1)
    have hsub : s_idx + (rem + 1) - 1 = s_idx + rem := by omega
    have hadd : s_idx + (rem + 1) = s_idx + rem + 1 := by omega
    have hst_eq : (Memory.spec 0).clientState s (shiftRightStep (⟨d, o.val⟩, s_idx + (rem + 1))) =
        (Memory.spec 0).clientState s
          (copySlotProg ⟨d, o.val + (s_idx + rem), o.val + (s_idx + rem + 1)⟩) := by
      unfold shiftRightStep
      simp only [pure_bind]
      rw [clientState_bind, clientState_pure, hsub, hadd]
    rw [clientState_bind, clientResult_shiftRightStep, hst_eq]
    have hres : ((ShiftEnv.mk d o.val), s_idx + (rem + 1)).2 - 1 = s_idx + rem := by
      dsimp only
      omega
    rw [hres]
    have ih' := ih ((Memory.spec 0).clientState s
      (copySlotProg ⟨d, o.val + (s_idx + rem), o.val + (s_idx + rem + 1)⟩))
    refine ⟨?_, hstep.2.trans ih'.2⟩
    rw [ih'.1, hstep.1]
    rfl

private theorem extractFilterState_shiftRight_mk {s_idx ℓ : ℕ} (hs_le : s_idx ≤ ℓ) :
    extractFilterState base w w₀ n k
      ((Memory.spec 0).clientState s
        (shiftRightProg ⟨⟨mkClusterInput base w w₀ n k q r opTag, o.val⟩, ℓ, ℓ - s_idx⟩)).mem =
      shiftRight (extractFilterState base w w₀ n k s.mem) o s_idx (ℓ - s_idx) ∧
    SlotFrame base w w₀ n k s
      ((Memory.spec 0).clientState s
        (shiftRightProg ⟨⟨mkClusterInput base w w₀ n k q r opTag, o.val⟩, ℓ, ℓ - s_idx⟩)) := by
  dsimp only [shiftRightProg]
  have h := extractFilterState_shiftRight_aux base w w₀ n k q o r opTag s s_idx (ℓ - s_idx)
  rwa [Nat.add_sub_of_le hs_le] at h

private theorem extractFilterState_insertClearOld_mk (s₀ s_idx : ℕ) :
    extractFilterState base w w₀ n k
      ((Memory.spec 0).clientState s
        (insertClearOldProg ⟨⟨mkClusterInput base w w₀ n k q r opTag, o.val⟩,
          ((extractFilterState base w w₀ n k s.mem).isOcc q).toNat, s₀, s_idx⟩)).mem =
      (if (extractFilterState base w w₀ n k s.mem).isOcc q && decide (s_idx = s₀) then
        (extractFilterState base w w₀ n k s.mem).setRunStart (probeSlot (quotBits w₀ n) o s₀) false
      else extractFilterState base w w₀ n k s.mem) ∧
    SlotFrame base w w₀ n k s
      ((Memory.spec 0).clientState s
        (insertClearOldProg ⟨⟨mkClusterInput base w w₀ n k q r opTag, o.val⟩,
          ((extractFilterState base w w₀ n k s.mem).isOcc q).toNat, s₀, s_idx⟩)) := by
  set d := mkClusterInput base w w₀ n k q r opTag
  simp only [insertClearOldProg, pure_bind]
  cases hocc : (extractFilterState base w w₀ n k s.mem).isOcc q <;> by_cases hs : s_idx = s₀
  · simp only [Bool.toNat_false, Bool.false_and]
    exact ⟨rfl, SlotFrame.refl _ _ _ _ _ _⟩
  · simp only [Bool.toNat_false, Bool.false_and]
    exact ⟨rfl, SlotFrame.refl _ _ _ _ _ _⟩
  · simp only [Bool.toNat_true, ↓reduceIte, hs, Bool.true_and, decide_true]
    have hz : writeBitProg ⟨bitCfg d.runBase d, o.val + s₀, 0⟩ =
        writeBitProg ⟨bitCfg d.runBase d, o.val + s₀, false.toNat⟩ := rfl
    rw [hz, extractFilterState_writeRunStart_mk, maskedSlot_probeSlot o s₀]
    exact ⟨rfl, slotFrame_writeRunStart_mk base w w₀ n k q r opTag s _ _⟩
  · simp only [Bool.toNat_true, ↓reduceIte, hs, Bool.true_and, decide_false, Bool.false_eq_true]
    exact ⟨rfl, SlotFrame.refl _ _ _ _ _ _⟩

private theorem extractFilterState_insertWriteNew_mk (s₀ s_idx ℓ : ℕ) :
    (Memory.spec 0).clientResult s
      (insertWriteNewProg ⟨⟨mkClusterInput base w w₀ n k q r opTag, o.val⟩, s₀, s_idx, ℓ⟩) = 0 ∧
    extractFilterState base w w₀ n k
      ((Memory.spec 0).clientState s
        (insertWriteNewProg
          ⟨⟨mkClusterInput base w w₀ n k q r opTag, o.val⟩, s₀, s_idx, ℓ⟩)).mem =
      ((((extractFilterState base w w₀ n k s.mem).setRunStart
          (probeSlot (quotBits w₀ n) o s_idx) (decide (s_idx = s₀))).setRem
        (probeSlot (quotBits w₀ n) o s_idx) r).setOcc q true).setFull
        (probeSlot (quotBits w₀ n) o ℓ) true ∧
    SlotFrame base w w₀ n k s
      ((Memory.spec 0).clientState s
        (insertWriteNewProg
          ⟨⟨mkClusterInput base w w₀ n k q r opTag, o.val⟩, s₀, s_idx, ℓ⟩)) := by
  set d := mkClusterInput base w w₀ n k q r opTag
  unfold insertWriteNewProg
  simp only [pure_bind]
  have hisStart : (if s_idx = s₀ then 1 else 0) = (decide (s_idx = s₀)).toNat := by
    by_cases h : s_idx = s₀ <;> simp [h]
  rw [hisStart,
    clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind, clientResult_pure,
    clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_pure,
    mkClusterInput_qVal, mkClusterInput_rVal]
  refine ⟨rfl, ?_, (((slotFrame_writeRunStart_mk base w w₀ n k q r opTag s _ _).trans
      (slotFrame_writeRem_mk base w w₀ n k q r opTag _ _ _)).trans
      (slotFrame_writeOcc_mk base w w₀ n k q r opTag _ _ _)).trans
      (slotFrame_writeFull_mk base w w₀ n k q r opTag _ _ _)⟩
  have h1 : writeBitProg ⟨bitCfg d.occBase d, q.val, 1⟩ =
      writeBitProg ⟨bitCfg d.occBase d, q.val, true.toNat⟩ := rfl
  have h2 : writeBitProg ⟨bitCfg d.fullBase d, o.val + ℓ, 1⟩ =
      writeBitProg ⟨bitCfg d.fullBase d, o.val + ℓ, true.toNat⟩ := rfl
  rw [h2, extractFilterState_writeFull_mk, h1, extractFilterState_writeOcc_mk,
    extractFilterState_writeRem_mk, extractFilterState_writeRunStart_mk,
    maskedSlot_probeSlot o s_idx, maskedSlot_fin q, maskedSlot_probeSlot o ℓ]

/-- Post-scan insertion refines `insertCluster` and preserves `SlotFrame`. -/
theorem extractFilterState_insertAfterScan_mk (a ℓ : ℕ)
    (hq : probeSlot (quotBits w₀ n) o a = q) :
    (Memory.spec 0).clientResult s
      (insertAfterScanProg ⟨mkClusterInput base w w₀ n k q r opTag, o.val,
        ((extractFilterState base w w₀ n k s.mem).isOcc q).toNat, ℓ,
        calcRunStart (extractFilterState base w w₀ n k s.mem) o a ℓ,
        calcTargetSlot (extractFilterState base w w₀ n k s.mem) o a ℓ r⟩) = 0 ∧
    extractFilterState base w w₀ n k
      ((Memory.spec 0).clientState s
        (insertAfterScanProg ⟨mkClusterInput base w w₀ n k q r opTag, o.val,
          ((extractFilterState base w w₀ n k s.mem).isOcc q).toNat, ℓ,
          calcRunStart (extractFilterState base w w₀ n k s.mem) o a ℓ,
          calcTargetSlot (extractFilterState base w w₀ n k s.mem) o a ℓ r⟩)).mem =
      insertCluster (extractFilterState base w w₀ n k s.mem) o a ℓ r ∧
    SlotFrame base w w₀ n k s
      ((Memory.spec 0).clientState s
        (insertAfterScanProg ⟨mkClusterInput base w w₀ n k q r opTag, o.val,
          ((extractFilterState base w w₀ n k s.mem).isOcc q).toNat, ℓ,
          calcRunStart (extractFilterState base w w₀ n k s.mem) o a ℓ,
          calcTargetSlot (extractFilterState base w w₀ n k s.mem) o a ℓ r⟩)) := by
  set d := mkClusterInput base w w₀ n k q r opTag
  set st := extractFilterState base w w₀ n k s.mem
  set s₀ := calcRunStart st o a ℓ
  set s_idx := calcTargetSlot st o a ℓ r
  have hs_le : s_idx ≤ ℓ := (List.length_filter_le _ _).trans (by simp)
  unfold insertAfterScanProg
  rw [clientResult_bind, clientResult_bind,
    clientResult_pure, clientState_pure, clientResult_bind,
    clientState_bind, clientState_bind,
    clientResult_pure, clientState_pure, clientState_bind]
  have h1 := extractFilterState_insertClearOld_mk base w w₀ n k q o r opTag s s₀ s_idx
  set s₁ := (Memory.spec 0).clientState s
    (insertClearOldProg ⟨⟨d, o.val⟩, (st.isOcc q).toNat, s₀, s_idx⟩)
  have h2 := extractFilterState_shiftRight_mk base w w₀ n k q o r opTag s₁ hs_le
  set s₂ := (Memory.spec 0).clientState s₁ (shiftRightProg ⟨⟨d, o.val⟩, ℓ, ℓ - s_idx⟩)
  obtain ⟨h3_res, h3_st, h3_fr⟩ :=
    extractFilterState_insertWriteNew_mk base w w₀ n k q o r opTag s₂ s₀ s_idx ℓ
  refine ⟨h3_res, ?_, (h1.2.trans h2.2).trans h3_fr⟩
  rw [h3_st, h2.1, h1.1]
  dsimp only [insertCluster, s₀, s_idx]
  rw [hq]

private theorem clientResult_deleteHasMore_mk (s₀ e : ℕ) :
    (Memory.spec 0).clientResult s
      (deleteHasMoreProg ⟨⟨mkClusterInput base w w₀ n k q r opTag, o.val⟩, s₀, e⟩) =
      (decide (s₀ + 1 < e) &&
        !(extractFilterState base w w₀ n k s.mem).isRunStart
          (probeSlot (quotBits w₀ n) o (s₀ + 1))).toNat := by
  unfold deleteHasMoreProg
  by_cases hlt : s₀ + 1 < e
  · simp only [hlt, ↓reduceIte, clientResult_bind, decide_true, Bool.true_and]
    rw [clientState_readBit, clientResult_readBit_mk, maskedSlot_probeSlot o (s₀ + 1)]
    change (Memory.spec 0).clientResult s
      (if ((extractFilterState base w w₀ n k s.mem).isRunStart
          (probeSlot (quotBits w₀ n) o (s₀ + 1))).toNat = 0
        then pure 1 else pure 0) = _
    cases (extractFilterState base w w₀ n k s.mem).isRunStart
      (probeSlot (quotBits w₀ n) o (s₀ + 1)) <;> simp
  · simp [hlt]

private theorem clientState_deleteHasMore (x : DeleteHasMoreArgs) :
    (Memory.spec 0).clientState s (deleteHasMoreProg x) = s := by
  rcases x with ⟨⟨d, o⟩, s₀, e⟩
  unfold deleteHasMoreProg
  by_cases hlt : s₀ + 1 < e
  · simp only [hlt, ↓reduceIte]
    rw [clientState_bind, clientState_readBit]
    split_ifs <;> rfl
  · simp only [hlt, ↓reduceIte]
    rfl

private theorem extractFilterState_shiftLeft_mk (rem s_idx : ℕ) :
    extractFilterState base w w₀ n k
      ((Memory.spec 0).clientState s
        (shiftLeftProg ⟨⟨mkClusterInput base w w₀ n k q r opTag, o.val⟩, s_idx, rem⟩)).mem =
      shiftLeft (extractFilterState base w w₀ n k s.mem) o s_idx rem ∧
    SlotFrame base w w₀ n k s
      ((Memory.spec 0).clientState s
        (shiftLeftProg ⟨⟨mkClusterInput base w w₀ n k q r opTag, o.val⟩, s_idx, rem⟩)) := by
  set d := mkClusterInput base w w₀ n k q r opTag
  dsimp only [shiftLeftProg]
  induction rem generalizing s s_idx with
  | zero => exact ⟨rfl, SlotFrame.refl _ _ _ _ _ _⟩
  | succ rem ih =>
    change extractFilterState _ _ _ _ _
      ((Memory.spec 0).clientState s
        (shiftLeftStep (⟨d, o.val⟩, s_idx) >>= iterate shiftLeftStep ⟨d, o.val⟩ rem)).mem = _ ∧ _
    rw [clientState_bind, clientResult_shiftLeftStep]
    have hstep := copySlot_spec_mk base w w₀ n k q o r opTag s (s_idx + 1) s_idx
    have hst_eq : (Memory.spec 0).clientState s (shiftLeftStep (⟨d, o.val⟩, s_idx)) =
        (Memory.spec 0).clientState s
          (copySlotProg ⟨d, o.val + (s_idx + 1), o.val + s_idx⟩) := by
      unfold shiftLeftStep
      simp only [pure_bind]
      rw [clientState_bind, clientState_pure]
    rw [hst_eq]
    have ih' := ih ((Memory.spec 0).clientState s
      (copySlotProg ⟨d, o.val + (s_idx + 1), o.val + s_idx⟩)) (s_idx + 1)
    refine ⟨?_, hstep.2.trans ih'.2⟩
    rw [ih'.1, hstep.1]
    rfl

private theorem extractFilterState_deleteUpdateRun_mk (hasMore : Bool) (s₀ s_idx : ℕ) :
    extractFilterState base w w₀ n k
      ((Memory.spec 0).clientState s
        (deleteUpdateRunProg ⟨⟨mkClusterInput base w w₀ n k q r opTag, o.val⟩,
          hasMore.toNat, s₀, s_idx⟩)).mem =
      (if !hasMore then
        (extractFilterState base w w₀ n k s.mem).setOcc q false
      else if s_idx = s₀ then
        (extractFilterState base w w₀ n k s.mem).setRunStart (probeSlot (quotBits w₀ n) o s₀) true
      else extractFilterState base w w₀ n k s.mem) ∧
    SlotFrame base w w₀ n k s
      ((Memory.spec 0).clientState s
        (deleteUpdateRunProg ⟨⟨mkClusterInput base w w₀ n k q r opTag, o.val⟩,
          hasMore.toNat, s₀, s_idx⟩)) := by
  set d := mkClusterInput base w w₀ n k q r opTag
  simp only [deleteUpdateRunProg, pure_bind]
  cases hasMore
  · simp only [Bool.toNat_false, ↓reduceIte, Bool.not_false]
    have hz : writeBitProg ⟨bitCfg d.occBase d, q.val, 0⟩ =
        writeBitProg ⟨bitCfg d.occBase d, q.val, false.toNat⟩ := rfl
    rw [mkClusterInput_qVal, hz, extractFilterState_writeOcc_mk, maskedSlot_fin q]
    exact ⟨rfl, slotFrame_writeOcc_mk base w w₀ n k q r opTag s _ _⟩
  · by_cases hs : s_idx = s₀
    · simp only [Bool.toNat_true, one_ne_zero, ↓reduceIte, hs, Bool.not_true, Bool.false_eq_true]
      have h1 : writeBitProg ⟨bitCfg d.runBase d, o.val + s₀, 1⟩ =
          writeBitProg ⟨bitCfg d.runBase d, o.val + s₀, true.toNat⟩ := rfl
      rw [h1, extractFilterState_writeRunStart_mk, maskedSlot_probeSlot o s₀]
      exact ⟨rfl, slotFrame_writeRunStart_mk base w w₀ n k q r opTag s _ _⟩
    · simp only [Bool.toNat_true, one_ne_zero, ↓reduceIte, hs, Bool.not_true, Bool.false_eq_true]
      exact ⟨rfl, SlotFrame.refl _ _ _ _ _ _⟩

private theorem extractFilterState_deleteClearEnd_mk (e : ℕ) :
    extractFilterState base w w₀ n k
      ((Memory.spec 0).clientState s
        (deleteClearEndProg (⟨mkClusterInput base w w₀ n k q r opTag, o.val⟩, e))).mem =
      (((extractFilterState base w w₀ n k s.mem).setFull
          (probeSlot (quotBits w₀ n) o (e - 1)) false).setRunStart
          (probeSlot (quotBits w₀ n) o (e - 1)) false).setRem
        (probeSlot (quotBits w₀ n) o (e - 1)) ⟨0, Nat.two_pow_pos (remBits w₀ k)⟩ ∧
    SlotFrame base w w₀ n k s
      ((Memory.spec 0).clientState s
        (deleteClearEndProg (⟨mkClusterInput base w w₀ n k q r opTag, o.val⟩, e))) := by
  set d := mkClusterInput base w w₀ n k q r opTag
  unfold deleteClearEndProg
  rw [clientState_bind, clientResult_pure, clientState_pure,
    clientState_bind, clientResult_pure, clientState_pure,
    clientState_bind, clientState_bind]
  refine ⟨?_, ((slotFrame_writeFull_mk base w w₀ n k q r opTag s _ _).trans
    (slotFrame_writeRunStart_mk base w w₀ n k q r opTag _ _ _)).trans
    (slotFrame_writeRem_mk base w w₀ n k q r opTag _ _ _)⟩
  let zeroRem : Fin (2 ^ remBits w₀ k) := ⟨0, Nat.two_pow_pos _⟩
  have hrm : writeRemProg ⟨d, o.val + (e - 1), 0⟩ =
      writeRemProg ⟨d, o.val + (e - 1), zeroRem.val⟩ := rfl
  have hrs : writeBitProg ⟨bitCfg d.runBase d, o.val + (e - 1), 0⟩ =
      writeBitProg ⟨bitCfg d.runBase d, o.val + (e - 1), false.toNat⟩ := rfl
  have hfl : writeBitProg ⟨bitCfg d.fullBase d, o.val + (e - 1), 0⟩ =
      writeBitProg ⟨bitCfg d.fullBase d, o.val + (e - 1), false.toNat⟩ := rfl
  rw [hrm, extractFilterState_writeRem_mk, hrs, extractFilterState_writeRunStart_mk,
    hfl, extractFilterState_writeFull_mk, maskedSlot_probeSlot o (e - 1)]

/-- Post-scan deletion refines `deleteCluster` and preserves `SlotFrame` whenever `s < e`. -/
theorem extractFilterState_deleteAfterScan_mk (a ℓ : ℕ)
    (hq : probeSlot (quotBits w₀ n) o a = q)
    (hs_lt_e :
      calcTargetSlot (extractFilterState base w w₀ n k s.mem) o a ℓ r <
        calcDeleteStop (extractFilterState base w w₀ n k s.mem) o a ℓ) :
    (Memory.spec 0).clientResult s
      (deleteAfterScanProg ⟨mkClusterInput base w w₀ n k q r opTag, o.val,
        calcRunStart (extractFilterState base w w₀ n k s.mem) o a ℓ,
        calcTargetSlot (extractFilterState base w w₀ n k s.mem) o a ℓ r,
        calcDeleteStop (extractFilterState base w w₀ n k s.mem) o a ℓ⟩) = 0 ∧
    extractFilterState base w w₀ n k
      ((Memory.spec 0).clientState s
        (deleteAfterScanProg ⟨mkClusterInput base w w₀ n k q r opTag, o.val,
          calcRunStart (extractFilterState base w w₀ n k s.mem) o a ℓ,
          calcTargetSlot (extractFilterState base w w₀ n k s.mem) o a ℓ r,
          calcDeleteStop (extractFilterState base w w₀ n k s.mem) o a ℓ⟩)).mem =
      deleteCluster (extractFilterState base w w₀ n k s.mem) o a ℓ r ∧
    SlotFrame base w w₀ n k s
      ((Memory.spec 0).clientState s
        (deleteAfterScanProg ⟨mkClusterInput base w w₀ n k q r opTag, o.val,
          calcRunStart (extractFilterState base w w₀ n k s.mem) o a ℓ,
          calcTargetSlot (extractFilterState base w w₀ n k s.mem) o a ℓ r,
          calcDeleteStop (extractFilterState base w w₀ n k s.mem) o a ℓ⟩)) := by
  set d := mkClusterInput base w w₀ n k q r opTag
  set st := extractFilterState base w w₀ n k s.mem
  set s₀ := calcRunStart st o a ℓ
  set s_idx := calcTargetSlot st o a ℓ r
  set e := calcDeleteStop st o a ℓ
  set hasMore := decide (s₀ + 1 < e) && !st.isRunStart (probeSlot (quotBits w₀ n) o (s₀ + 1))
  unfold deleteAfterScanProg
  simp only [hs_lt_e, ↓reduceIte, pure_bind]
  rw [clientResult_bind, clientState_deleteHasMore,
    clientResult_deleteHasMore_mk, clientResult_bind,
    clientResult_bind, clientResult_bind, clientResult_pure,
    clientState_bind, clientState_deleteHasMore,
    clientResult_deleteHasMore_mk, clientState_bind,
    clientState_bind, clientState_bind, clientState_pure]
  have h1 := extractFilterState_shiftLeft_mk base w w₀ n k q o r opTag s (e - 1 - s_idx) s_idx
  set s₁ := (Memory.spec 0).clientState s (shiftLeftProg ⟨⟨d, o.val⟩, s_idx, e - 1 - s_idx⟩)
  have h2 := extractFilterState_deleteUpdateRun_mk base w w₀ n k q o r opTag s₁ hasMore s₀ s_idx
  set s₂ := (Memory.spec 0).clientState s₁
    (deleteUpdateRunProg ⟨⟨d, o.val⟩, hasMore.toNat, s₀, s_idx⟩)
  have h3 := extractFilterState_deleteClearEnd_mk base w w₀ n k q o r opTag s₂ e
  refine ⟨rfl, ?_, (h1.2.trans h2.2).trans h3.2⟩
  rw [h3.1, h2.1, h1.1]
  simp only [deleteCluster, hq, s₀, s_idx, e, hasMore, st]

end Semantics

/-- For every active key `u ∈ S`, its target deletion offset `calcTargetSlot` lies strictly before
the delete stop `calcDeleteStop`. -/
theorem FilterInv.calcTargetSlot_lt_calcDeleteStop_of_mem {U b f n : ℕ}
    {S : Finset (Fin U)} {quot : Fin U → Fin (2 ^ b)} {rem : Fin U → Fin (2 ^ f)}
    {st : FilterState b f} (hinv : FilterInv n S quot rem st)
    (hS_lt : #S < 2 ^ b) {u : Fin U} (hu : u ∈ S) :
    calcTargetSlot st (hinv.clusterStart hS_lt (quot u)) (hinv.backLen hS_lt (quot u))
        (hinv.clusterLen hS_lt (quot u)) (rem u) <
      calcDeleteStop st (hinv.clusterStart hS_lt (quot u)) (hinv.backLen hS_lt (quot u))
        (hinv.clusterLen hS_lt (quot u)) := by
  set q := quot u
  set o := hinv.clusterStart hS_lt q
  set a := hinv.backLen hS_lt q
  set ℓ := hinv.clusterLen hS_lt q
  have hq_probe : q = probeSlot b o a := by
    simpa [o, FilterInv.clusterStart] using (probeSlot_backSlot_add q a 0).symm
  have ha_lt : a < ℓ := Nat.lt_add_of_pos_right (hinv.fwdLen_pos_of_mem hS_lt hu)
  have hvalid₀ := hinv.intervalValid_cluster hS_lt q
  obtain ⟨ha_lt_e, _, he_run, _⟩ := hvalid₀.calcDeleteStop_spec hinv.isOcc_eq ha_lt
  have hs_eq := hvalid₀.calcTargetSlot_eq hinv.isOcc_eq ha_lt (rem u)
  have hr_mem : rem u ∈ bucketRun S quot rem (probeSlot b o a) :=
    (mem_bucketRun_iff S quot rem _ (rem u)).mpr ⟨u, hu, hq_probe, rfl⟩
  have hcnt_lt : (bucketRun S quot rem (probeSlot b o a)).countP (· < rem u) <
      (bucketRun S quot rem (probeSlot b o a)).length :=
    Nat.lt_of_le_of_ne List.countP_le_length fun h =>
      lt_irrefl (rem u) (by simpa using List.countP_eq_length.mp h (rem u) hr_mem)
  rw [hs_eq]
  refine (Nat.add_lt_add_left hcnt_lt _).trans_le ?_
  rw [← runOffset_succ, ← he_run]
  exact runOffset_mono S quot rem o ha_lt_e

end Cslib.DataStructure.ApproximateMembership.QuotientFilter
