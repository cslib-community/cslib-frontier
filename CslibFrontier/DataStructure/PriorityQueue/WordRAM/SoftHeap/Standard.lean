/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Params
public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Program
public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Model
public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Insert
public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.ExtractMin
public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Collect
public import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Equiv
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.Loop
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Memory.Frame -- shake: keep
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.Perm
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Flat `Program .standard` Batch Driver for the Parametric Word-RAM Soft Heap

Single-heap Word-RAM batch driver step toward Pettie–Ramachandran MSF, after [Chazelle2000],
Theorem 1.1 and Section 5.1, Lemmas 5.1-5.2 (NECI TR 99-097 preprint, pp. 2, 12-13), and
[PettieRamachandran2002], Section 2.4, p. 19, Lemma 2.2 and Section 3.2, pp. 21-22, Figure 1 and
Lemma 3.3. Packages `shInsert`, `shExtractMin`, and a single post-batch `shCollectCorrupted` pass
over surviving items (without `meld` or arbitrary-handle `delete`) into a single flat deterministic
width-blind standard-basis program (`Program .standard r`, `¬prog.ReadsWidth`, `prog.IsRandFree`)
operating directly on `State.init I.encode` under `Fits w I.wordBound`, hiding `shFuelBound`
internally and certifying `O(N * (r + 1) + M + 1)` (and
`O(N * (rankThresholdForEps ε + 1) + M + 1)` for arbitrary `0 < ε : ℚ` when `I` supplies
`I.rankThreshold = rankThresholdForEps ε`, where
`rankThresholdForEps ε = Nat.log 2 (Nat.ceil (12 / ε)) + 1`) native Word-RAM step counts alongside
per-step corruption bounds, step-coupled `extractedEntries`, multiset-coupled `ckey` monotonicity,
and online prefix-consistency (causality) of extraction outputs across operation prefixes.

## Main definitions

* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.SHOp`, `SHBatchInput`: batch operation type
  and flat input encoding (`[rankThreshold, ops.length] ++ ops.flatMap SHOp.encode`) with fit
  envelope `SHBatchInput.wordBound`.
* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.SHBatchResult`, `SHBatchExtract`,
  `SHBatchEntry`, `SHBatchStepRel`, `SHBatchTrace`: named output/trace structures
  (`SHBatchResult.equiv`), single-step transition relation coupling `extractedEntries`, and trace
  witness.
* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.shBatchProg`, `SHBatchProgSafe`:
  self-contained `Memory.Prog` batch driver hiding `shFuelBound` internally and running
  `shCollectCorrupted` once post-batch on surviving items.

## Main results

* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.realizes_shBatchProg`: uniform
  `Realizes .exact` (`work := 0`) certificate for `shBatchProg`.
* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.shBatchProg_spec`: end-to-end correctness,
  exact extract/corrupted output array layout, step-coupled trace minimality/permutation/`ckey`
  monotonicity, per-step corruption bound, and amortized `memoryCost` bound for `shBatchProg`.
* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.shBatchProg_prefix_consistent`: online
  prefix-consistency (causality) showing `shBatchProg` extraction outputs depend only on the
  operation prefix and never look ahead at later operations.
* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.exists_singleSoftHeap_batch_standard_program`
  and `exists_singleSoftHeap_batch_standard_program_eps`: single-heap batch step
  `Program .standard r` for arbitrary `rankThreshold : ℕ` or `0 < ε : ℚ` (taking
  `I.rankThreshold = rankThresholdForEps ε` in `I`, extending PR02 Lemma 2.2's `0 < ε < 1 / 2`)
  with exact `shBatchProg` `clientState`/`clientResult` realization, native online
  prefix-consistency, `O(N * (r + 1) + M + 1)` native steps, and per-step corruption bounds.

## References

* [B. Chazelle, *The Soft Heap: An Approximate Priority Queue with Optimal Error Rate*,
  Journal of the ACM 47(6), 2000][Chazelle2000], Theorem 1.1 and Section 5.1, Lemmas 5.1–5.2
  (NECI TR 99-097 preprint, pp. 2, 12–13).
* [S. Pettie and V. Ramachandran, *An Optimal Minimum Spanning Tree Algorithm*,
  Journal of the ACM 49(1), 2002][PettieRamachandran2002], Section 2.4, p. 19, Lemma 2.2 and
  Section 3.2, pp. 21–22, Figure 1 and Lemma 3.3.
-/

namespace Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory

public section

/-! ### Batch Input and Output Types -/

/-- Batch operation for a Word-RAM soft heap: insert `(val, origKey)` or extract minimum. -/
inductive SHOp where
  /-- Insert payload `val` with original key `origKey`. -/
  | insert (val origKey : ℕ)
  /-- Extract an item with minimum corrupted key. -/
  | extractMin
  deriving DecidableEq

/-- 3-word flat encoding of a batch operation (`[0, val, origKey]` or `[1, 0, 0]`). -/
@[expose, simp] def SHOp.encode : SHOp → List ℕ
  | .insert v k => [0, v, k]
  | .extractMin => [1, 0, 0]

/-- `true` iff the operation is an insertion. -/
@[expose, simp] def SHOp.isInsert : SHOp → Bool
  | .insert _ _ => true
  | .extractMin => false

/-- `true` iff the operation is a minimum extraction. -/
@[expose, simp] def SHOp.isExtract : SHOp → Bool
  | .insert _ _ => false
  | .extractMin => true

/-- Batch Soft-Heap problem instance with corruption rank threshold `rankThreshold` and operation
list `ops`. -/
structure SHBatchInput where
  /-- Corruption rank threshold `r` (corrupted items bounded by `12 / 2 ^ r` times inserts). -/
  rankThreshold : ℕ
  /-- Sequence of `insert` and `extractMin` operations. -/
  ops : List SHOp

namespace SHBatchInput

/-- Number of insert operations in `I.ops`. -/
@[expose] def numInserts (I : SHBatchInput) : ℕ :=
  I.ops.countP SHOp.isInsert

/-- Number of extract-min operations in `I.ops`. -/
@[expose] def numExtracts (I : SHBatchInput) : ℕ :=
  I.ops.countP SHOp.isExtract

/-- Sequence of `(val, origKey)` pairs inserted by `I.ops`. -/
@[expose] def insertedItems (I : SHBatchInput) : List (ℕ × ℕ) :=
  I.ops.filterMap fun
    | .insert v k => some (v, k)
    | .extractMin => none

/-- Flat Word-RAM input word list `[rankThreshold, ops.length] ++ ops.flatMap SHOp.encode`. -/
@[expose] def encode (I : SHBatchInput) : List ℕ :=
  [I.rankThreshold, I.ops.length] ++ I.ops.flatMap SHOp.encode

/-- Maximum payload value or original key occurring in `I.ops`. -/
@[expose] def maxWord (I : SHBatchInput) : ℕ :=
  I.ops.foldl
    (fun acc op => match op with
      | .insert v k => max acc (max v k)
      | .extractMin => acc)
    0

/-- Word-value envelope sufficient for `I.encode`, internal pools, `shFuelBound`, and output
arrays (`w = O(log maxWord + log (r + 1) + log (ops.length + 1))`). -/
@[expose] def wordBound (I : SHBatchInput) : ℕ :=
  I.maxWord + shFuelBound I.rankThreshold I.ops.length + 34 * I.ops.length + 34

private theorem flatMap_encode_length (ops : List SHOp) :
    (ops.flatMap SHOp.encode).length = 3 * ops.length := by
  rw [Nat.mul_comm]
  exact List.length_flatMap_of_forall_length_eq fun op _ => by cases op <;> rfl

/-- Length of `I.encode` (`2 + 3 * I.ops.length`). -/
theorem encode_length (I : SHBatchInput) :
    I.encode.length = 2 + 3 * I.ops.length := by
  simp only [encode, List.length_append, List.length_cons, List.length_nil,
    flatMap_encode_length]

/-- Insert count plus extract count equals total operation count. -/
theorem numInserts_add_numExtracts (I : SHBatchInput) :
    I.numInserts + I.numExtracts = I.ops.length := by
  dsimp only [numInserts, numExtracts]
  induction I.ops with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simp [List.countP_cons] <;> omega

/-- Number of inserted items equals `I.numInserts`. -/
theorem insertedItems_length (I : SHBatchInput) :
    I.insertedItems.length = I.numInserts := by
  dsimp only [insertedItems, numInserts]
  induction I.ops with
  | nil => rfl
  | cons op rest ih => cases op <;> simp [List.countP_cons, ih]

/-- Every inserted `(val, origKey)` in `I.ops` is bounded by `I.maxWord`. -/
theorem le_maxWord_of_mem {I : SHBatchInput} {v k : ℕ} (hmem : SHOp.insert v k ∈ I.ops) :
    v ≤ I.maxWord ∧ k ≤ I.maxWord := by
  let words : SHOp → Option ℕ
    | .insert v k => some (max v k)
    | .extractMin => none
  have hword : max v k ∈ I.ops.filterMap words :=
    List.mem_filterMap.mpr ⟨.insert v k, hmem, rfl⟩
  have hmax : (I.ops.filterMap words).foldl max 0 = I.maxWord := by
    rw [List.foldl_filterMap, maxWord]
    congr 1
    funext acc op
    cases op <;> rfl
  have hle := hmax ▸ List.mem_le_foldl_max (a := 0) hword
  exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

/-- Every word and length of `I.encode` fits in `w` bits when `Fits w I.wordBound`. -/
theorem inputFits_encode {w : ℕ} (I : SHBatchInput) (hw : Fits w I.wordBound) :
    InputFits w I.encode := by
  have := rank_le_shFuelBound I.rankThreshold I.ops.length
  have hlen := I.encode_length
  dsimp only [wordBound] at hw
  refine ⟨by fits, fun x hx => ?_⟩
  simp only [encode, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    List.mem_flatMap] at hx
  rcases hx with (rfl | rfl) | ⟨op, hop, hxin⟩
  · fits
  · fits
  · cases op with
    | insert v k =>
      have := le_maxWord_of_mem hop
      simp only [SHOp.encode, List.mem_cons, List.mem_nil_iff, or_false] at hxin
      rcases hxin with rfl | rfl | rfl <;> fits
    | extractMin =>
      simp only [SHOp.encode, List.mem_cons, List.mem_nil_iff, or_false] at hxin
      rcases hxin with rfl | rfl | rfl <;> fits

private theorem flatMap_encode_getD (ops : List SHOp) (j c : ℕ) (hj : j < ops.length)
    (hc : c < 3) :
    (ops.flatMap SHOp.encode).getD (3 * j + c) 0 = (ops[j].encode).getD c 0 := by
  induction ops generalizing j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons op rest ih =>
    have hlen : op.encode.length = 3 := by cases op <;> rfl
    cases j with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      exact List.getD_append _ _ _ _ (by omega)
    | succ j' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hge : op.encode.length ≤ 3 * (j' + 1) + c := by omega
      rw [List.getD_append_right _ _ _ _ hge, hlen,
        show 3 * (j' + 1) + c - 3 = 3 * j' + c by omega]
      exact ih j' (Nat.lt_of_succ_lt_succ hj)

/-- Initial memory readout for operation `j < I.ops.length` at offset `c < 3`. -/
private theorem mem_init_op (I : SHBatchInput) (j c : ℕ) (hj : j < I.ops.length) (hc : c < 3) :
    (Memory.State.init I.encode).mem (3 + 3 * j + c) = (I.ops[j].encode).getD c 0 := by
  rw [show 3 + 3 * j + c = (2 + 3 * j + c) + 1 by omega]
  change (Data.init (r := 0) I.encode).mem ((2 + 3 * j + c) + 1) = _
  rw [Data.init_mem_succ]
  dsimp only [encode]
  rw [List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
  simp only [List.length_cons, List.length_nil, show 2 + 3 * j + c - 2 = 3 * j + c by omega]
  exact flatMap_encode_getD I.ops j c hj hc

end SHBatchInput

/-- Output summary returned by `shBatchProg`: base address `extBase` of the `numExtracts`
3-word extract records `(found, val, key)`, base address `corBase` of the harvested corrupted
payload array, and its length `corCount`. -/
structure SHBatchResult where
  /-- Base address of the extract records array (`(found, val, key)` of stride `3`). -/
  extBase : ℕ
  /-- Base address of the harvested corrupted item payloads array. -/
  corBase : ℕ
  /-- Number of corrupted items written to `corBase[0..corCount)`. -/
  corCount : ℕ
  deriving DecidableEq

/-- Canonical 3-word tuple equivalence for `SHBatchResult`. -/
@[expose] def SHBatchResult.equiv : SHBatchResult ≃ ℕ × ℕ × ℕ where
  toFun r := (r.extBase, r.corBase, r.corCount)
  invFun := fun (extBase, corBase, corCount) => ⟨extBase, corBase, corCount⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding SHBatchResult := .ofEquiv SHBatchResult.equiv

/-- Single extraction outcome `(found, val, key)` stored at `extBase + 3 * j`. -/
structure SHBatchExtract where
  /-- `1` if an item was extracted, `0` if the heap was empty at that operation. -/
  found : ℕ
  /-- Extracted payload value (`0` if empty). -/
  val : ℕ
  /-- Extracted corrupted key (`0` if empty). -/
  key : ℕ
  deriving DecidableEq

/-- Read the `j`-th 3-word extraction record from `mem` at base address `base`. -/
@[expose] def SHBatchExtract.readFrom (mem : ℕ → ℕ) (base j : ℕ) : SHBatchExtract :=
  ⟨mem (base + 3 * j), mem (base + 3 * j + 1), mem (base + 3 * j + 2)⟩

/-- Surviving or extracted soft-heap entry `(val, origKey, ckey)`. -/
structure SHBatchEntry where
  /-- Item payload value. -/
  val : ℕ
  /-- Original key at insertion time. -/
  origKey : ℕ
  /-- Current (possibly corrupted) upper-bound key. -/
  ckey : ℕ
  deriving DecidableEq

/-- Single-step algebraic transition relation for `I.ops[j]?` from heap state `st` to `st'`,
with extraction sequence `extracts` and non-empty extracted entries `extractedEntries`. Enforces
multiset-coupled `ckey` non-decrease (`List.Forall₂` on a permutation) across both `.insert` and
`.extractMin`, non-degradation (`origKey ≤ ckey`), minimum-`ckey` extraction, and step-by-step
coupling of each non-empty extracted entry `e` to `extractedEntries` at its non-empty extraction
index. -/
@[expose] def SHBatchStepRel (I : SHBatchInput) (extracts : List SHBatchExtract)
    (extractedEntries : List SHBatchEntry) (j : ℕ)
    (st st' : List SHBatchEntry) : Prop :=
  match I.ops[j]? with
  | some (.insert v k) =>
      ∃ (e_new : SHBatchEntry) (st'_rest : List SHBatchEntry),
        e_new.val = v ∧ e_new.origKey = k ∧
        st'.Perm (e_new :: st'_rest) ∧
        List.Forall₂ (fun a b => a.val = b.val ∧ a.origKey = b.origKey ∧ a.ckey ≤ b.ckey)
          st st'_rest ∧
        ∀ e ∈ st', e.origKey ≤ e.ckey
  | some .extractMin =>
      let extIdx := (I.ops.take j).countP SHOp.isExtract
      ∃ ex : SHBatchExtract,
        extracts[extIdx]? = some ex ∧
        (st = [] → ex = ⟨0, 0, 0⟩ ∧ st' = []) ∧
        (st ≠ [] →
          let foundIdx := (extracts.take extIdx).countP (fun x => decide (x.found = 1))
          ∃ (e : SHBatchEntry) (st_rest st'_perm : List SHBatchEntry),
            extractedEntries[foundIdx]? = some e ∧
            st.Perm (e :: st_rest) ∧
            ex = ⟨1, e.val, e.ckey⟩ ∧ e.origKey ≤ e.ckey ∧
            (∀ p ∈ st, e.ckey ≤ p.ckey) ∧
            st'.Perm st'_perm ∧
            List.Forall₂ (fun a b => a.val = b.val ∧ a.origKey = b.origKey ∧ a.ckey ≤ b.ckey)
              st_rest st'_perm)
  | none => False

/-- Full algebraic execution trace for `I : SHBatchInput`, certifying extract-min minimality,
key non-degradation (`origKey ≤ ckey`), multiset-coupled `ckey` monotonicity (`SHBatchStepRel`),
item conservation (`Perm I.insertedItems`), and the per-step corruption bound
`2 ^ I.rankThreshold * #corrupted ≤ 12 * #inserts`. -/
structure SHBatchTrace (I : SHBatchInput) where
  /-- Sequence of extraction outcomes in operation order. -/
  extracts : List SHBatchExtract
  /-- Items returned by non-empty extractions (`found = 1`). -/
  extractedEntries : List SHBatchEntry
  /-- Surviving items remaining in the soft heap after all operations. -/
  remaining : List SHBatchEntry
  /-- Payload values of surviving corrupted items (`origKey < ckey`). -/
  corrupted : List ℕ
  /-- Step-by-step heap entry states of length `I.ops.length + 1`. -/
  states : List (List SHBatchEntry)
  /-- Extract list length equals `I.numExtracts`. -/
  extracts_length : extracts.length = I.numExtracts
  /-- Non-empty extract records match `extractedEntries` in order. -/
  extracts_found :
    (extracts.filter (fun ex => decide (ex.found = 1))).map (fun ex => (ex.val, ex.key)) =
      extractedEntries.map (fun e => (e.val, e.ckey))
  /-- Extracted items satisfy `origKey ≤ ckey`. -/
  extracted_origKey_le : ∀ e ∈ extractedEntries, e.origKey ≤ e.ckey
  /-- Surviving items satisfy `origKey ≤ ckey`. -/
  remaining_origKey_le : ∀ e ∈ remaining, e.origKey ≤ e.ckey
  /-- Harvested corrupted list consists of `val` for surviving items with `origKey < ckey`. -/
  corrupted_eq :
    corrupted = (remaining.filter (fun e => decide (e.origKey < e.ckey))).map SHBatchEntry.val
  /-- All extracted and surviving `(val, origKey)` pairs form a permutation of `I.insertedItems`. -/
  items_perm :
    ((extractedEntries ++ remaining).map (fun e => (e.val, e.origKey))).Perm I.insertedItems
  /-- Final corruption bound after all operations. -/
  corrupted_bound : 2 ^ I.rankThreshold * corrupted.length ≤ 12 * I.numInserts
  /-- State trace length equals `I.ops.length + 1`. -/
  states_length : states.length = I.ops.length + 1
  /-- Initial heap state is empty. -/
  states_head : states.head? = some []
  /-- Final heap state equals `remaining`. -/
  states_last : states.getLast? = some remaining
  /-- Every intermediate heap state satisfies `origKey ≤ ckey` on all surviving items. -/
  states_origKey_le : ∀ j ≤ I.ops.length, ∀ st : List SHBatchEntry,
    states[j]? = some st → ∀ e ∈ st, e.origKey ≤ e.ckey
  /-- Per-step corruption bound at every step `j ≤ I.ops.length`. -/
  states_corrupted_bound : ∀ j ≤ I.ops.length, ∀ st : List SHBatchEntry,
    states[j]? = some st →
    2 ^ I.rankThreshold * (st.filter (fun e => decide (e.origKey < e.ckey))).length ≤
      12 * (I.ops.take j).countP SHOp.isInsert
  /-- Every operation step preserves heap membership with non-decreasing `ckey`, extracts a
  minimum `ckey`, and couples each non-empty extraction directly to `extractedEntries`. -/
  step_spec : ∀ j : ℕ, j < I.ops.length →
    ∃ st st' : List SHBatchEntry,
      states[j]? = some st ∧ states[j + 1]? = some st' ∧
      SHBatchStepRel I extracts extractedEntries j st st'

/-- Rational per-step corruption bound when `I.rankThreshold = rankThresholdForEps ε`
with `0 < ε`. -/
theorem SHBatchTrace.states_corrupted_le_eps {I : SHBatchInput} (trace : SHBatchTrace I)
    {ε : ℚ} (hε : 0 < ε) (hrt : I.rankThreshold = rankThresholdForEps ε)
    {j : ℕ} (hj : j ≤ I.ops.length) {st : List SHBatchEntry}
    (hst : trace.states[j]? = some st) :
    ((st.filter (fun e => decide (e.origKey < e.ckey))).length : ℚ) ≤
      ε * (((I.ops.take j).countP SHOp.isInsert : ℕ) : ℚ) :=
  rat_le_eps_mul_of_pow_mul_le hε (hrt ▸ trace.states_corrupted_bound j hj st hst)

end

/-! ### Private Batch Driver and `realize` Certificates -/

private structure SHBatchEnv where
  fuel : ℕ
  extBase : ℕ
  deriving DecidableEq

private def SHBatchEnv.equiv : SHBatchEnv ≃ ℕ × ℕ where
  toFun e := (e.fuel, e.extBase)
  invFun := fun (fuel, extBase) => ⟨fuel, extBase⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding SHBatchEnv := .ofEquiv SHBatchEnv.equiv

private structure SHBatchState where
  opIdx : ℕ
  extCount : ℕ
  handle : SHHandle
  deriving DecidableEq

private def SHBatchState.equiv : SHBatchState ≃ ℕ × ℕ × SHHandle where
  toFun s := (s.opIdx, s.extCount, s.handle)
  invFun := fun (opIdx, extCount, handle) => ⟨opIdx, extCount, handle⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding SHBatchState := .ofEquiv SHBatchState.equiv

private theorem realizes_allocPool_pair : Realizes .exact
    (fun p : ℕ × ℕ => allocPool p.1 p.2)
    (WordEncoding.encode (α := ℕ × ℕ))
    (WordEncoding.encode (α := ℕ × ℕ))
    (fun w p s => Fits w (s.frontier + 3 * (p.1 + 1) + 12 * (p.2 + 1) + 16))
    (fun _ _ => 0) :=
  realizes_allocPool.reindex
    (fun p : ℕ × ℕ => fun i : Fin 2 => if i.val = 0 then p.1 else p.2)
    (WordEncoding.encode (α := ℕ × ℕ)) id
    (fun p i => by fin_cases i <;> rfl)

private def shBatchStep (x : SHBatchEnv × SHBatchState) : Memory.Prog SHBatchState := do
  let env := x.1
  let st := x.2
  let tag ← Memory.read (3 + 3 * st.opIdx)
  if tag = 0 then
    let val ← Memory.read (3 + 3 * st.opIdx + 1)
    let origKey ← Memory.read (3 + 3 * st.opIdx + 2)
    let h' ← shInsert (st.handle, val, origKey, env.fuel)
    pure ⟨st.opIdx + 1, st.extCount, h'⟩
  else
    let res ← shExtractMin (st.handle, env.fuel)
    Memory.write (env.extBase + 3 * st.extCount) res.found
    Memory.write (env.extBase + 3 * st.extCount + 1) res.val
    Memory.write (env.extBase + 3 * st.extCount + 2) res.key
    pure ⟨st.opIdx + 1, st.extCount + 1, res.handle⟩

private def SHBatchStepSafe (w : ℕ) (x : SHBatchEnv × SHBatchState) (s : Memory.State) : Prop :=
  let env := x.1
  let st := x.2
  Fits w (3 + 3 * st.opIdx + 2) ∧
  Fits w (st.opIdx + 1) ∧
  (s.mem (3 + 3 * st.opIdx) = 0 →
    shInsertSafe w (st.handle, s.mem (3 + 3 * st.opIdx + 1),
      s.mem (3 + 3 * st.opIdx + 2), env.fuel) s) ∧
  (s.mem (3 + 3 * st.opIdx) ≠ 0 →
    shExtractMinSafe w (st.handle, env.fuel) s ∧
    Fits w (env.extBase + 3 * st.extCount + 2) ∧
    Fits w (st.extCount + 1))

private theorem realizes_shBatchStep : Realizes .exact
    shBatchStep
    (appendWords (WordEncoding.encode (α := SHBatchEnv))
      (WordEncoding.encode (α := SHBatchState)))
    (WordEncoding.encode (α := SHBatchState))
    SHBatchStepSafe (fun _ _ => 0) := by
  realize [realizes_shInsert, realizes_shExtractMin] rewriting [shBatchStep]
  all_goals
    obtain ⟨hop, hidx, hins, hext⟩ := h
    first | fits | exact hins (by assumption) | exact (hext (by assumption)).1

/-! ### Public Batch Program and Certificates -/

public section

/-- Self-contained `Memory.Prog` batch Soft-Heap driver (`d = (rankThreshold, ops.length)`),
hiding `shFuelBound` internally and returning `(extBase, corBase, corCount)`. -/
def shBatchProg (d : ℕ × ℕ) : Memory.Prog SHBatchResult := do
  let pool ← allocPool d.2 (2 * d.2)
  let extBase ← Memory.allocDirty (3 * d.2)
  let corBase ← Memory.allocDirty d.2
  let fuel := shFuelBound d.1 d.2
  let initHandle : SHHandle := ⟨pool.1, pool.2, 0, 0, 0, d.1⟩
  let st ← iterate shBatchStep ⟨fuel, extBase⟩ d.2 ⟨0, 0, initHandle⟩
  let corCount ← shCollectCorrupted (st.handle, 0, corBase, 0, fuel)
  pure ⟨extBase, corBase, corCount⟩

/-- Native safety domain for `shBatchProg`. -/
def SHBatchProgSafe (w : ℕ) (d : ℕ × ℕ) (s : Memory.State) : Prop :=
  let pool := (Memory.spec 0).clientResult s (allocPool d.2 (2 * d.2))
  let s₁ := (Memory.spec 0).clientState s (allocPool d.2 (2 * d.2))
  let extBase := s₁.frontier
  let s₂ : Memory.State := ⟨s₁.mem, s₁.frontier + 3 * d.2⟩
  let corBase := s₂.frontier
  let s₃ : Memory.State := ⟨s₂.mem, s₂.frontier + d.2⟩
  let fuel := shFuelBound d.1 d.2
  let env : SHBatchEnv := ⟨fuel, extBase⟩
  let initSt : SHBatchState := ⟨0, 0, ⟨pool.1, pool.2, 0, 0, 0, d.1⟩⟩
  let st := (Memory.spec 0).clientResult s₃ (iterate shBatchStep env d.2 initSt)
  let s₄ := (Memory.spec 0).clientState s₃ (iterate shBatchStep env d.2 initSt)
  Fits w 16 ∧
  Fits w (s.frontier + 3 * (d.2 + 1) + 12 * (2 * d.2 + 1) + 16) ∧
  Fits w fuel ∧
  iterationSafe shBatchStep SHBatchStepSafe w env d.2 initSt s₃ ∧
  shCollectCorruptedSafe w (st.handle, 0, corBase, 0, fuel) s₄

/-- `shBatchProg` admits a uniform `Realizes .exact` compilation certificate (`work := 0`). -/
theorem realizes_shBatchProg : Realizes .exact
    shBatchProg
    (WordEncoding.encode (α := ℕ × ℕ))
    (WordEncoding.encode (α := SHBatchResult))
    SHBatchProgSafe (fun _ _ => 0) := by
  set_option realize.stageLoopEnv true in
  realize [realizes_allocPool_pair, realizes_shBatchStep, realizes_shCollectCorrupted]
    rewriting [shBatchProg, shFuelBound]
  all_goals
    obtain ⟨h16, hpool, hfuel, hiter, hcol⟩ := h
    dsimp only [shFuelBound] at hfuel
    first | exact hiter | exact hcol | fits

end

/-! ### Framing and Proof Helpers for `shBatchProg_spec` -/

private theorem itemListRep_fits {w itemBase : ℕ} {mem : ℕ → ℕ} {head tail : ℕ}
    {items : List SHItem} (hmem_fits : ∀ a, Fits w (mem a))
    (hrep : ItemListRep itemBase mem head tail items) :
    ∀ it ∈ items, Fits w it.val := by
  induction items generalizing head tail with
  | nil => exact fun _ h => nomatch h
  | cons it rest ih =>
    obtain ⟨_, h0, _, hrest⟩ := ItemListRep.pop hrep
    rintro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h0 ▸ hmem_fits _
    · exact ih hrest x hx'

private theorem treeMemRep_fits {w rt itemBase nodeBase : ℕ} {s : Memory.State} {t : SHTree}
    (hwf : Memory.WellFormed w s) (hrep : TreeMemRep rt itemBase nodeBase s.mem t) :
    ∀ p ∈ t.allEntries, Fits w p.1.val ∧ Fits w p.2 := by
  induction hrep with
  | @node id r ck items l r' _ h0 _ _ _ h45 _ _ _ _ ihL ihR =>
    intro p hp
    simp only [SHTree.allEntries_node, List.mem_append, List.mem_map] at hp
    rcases hp with (⟨it, hit, rfl⟩ | hL) | hR
    · exact ⟨itemListRep_fits hwf.mem_fits h45 it hit, h0 ▸ hwf.mem_fits _⟩
    · cases l with | none => simp at hL | some c => exact ihL c rfl p hL
    · cases r' with | none => simp at hR | some c => exact ihR c rfl p hR

private theorem shInv_fits_entry {w ic₀ nc₀ maxItems maxNodes : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s) :
    ∀ p ∈ forestEntries roots, Fits w p.1.val ∧ Fits w p.2 := by
  intro p hp
  rcases List.mem_flatMap.mp hp with ⟨t, ht, hpt⟩
  exact treeMemRep_fits hinv.wf (hinv.trees_mem t ht) p hpt

/-- Batch entry `(val, origKey, ckey)` of a forest entry `(item, ckey)`. -/
private def SHBatchEntry.ofPair (p : SHItem × ℕ) : SHBatchEntry :=
  ⟨p.1.val, p.1.origKey, p.2⟩

private def rootsToEntries (roots : List SHTree) : List SHBatchEntry :=
  (forestEntries roots).map SHBatchEntry.ofPair

private theorem rootsToEntries_map_pair (roots : List SHTree) :
    (rootsToEntries roots).map (fun e => (e.val, e.origKey)) =
      (forestItems roots).map (fun it => (it.val, it.origKey)) := by
  simp only [rootsToEntries, forestItems, List.map_map]
  rfl

private theorem forestItems_nodup {w ic₀ nc₀ maxItems maxNodes : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s) :
    (forestItems roots).Nodup := by
  refine List.Nodup.of_map SHItem.id ?_
  have hmap : (forestItems roots).map SHItem.id = forestItemIds roots := by
    simp only [forestItems, forestEntries, forestItemIds, List.map_flatMap]
    rfl
  rw [hmap]
  exact hinv.itemIds_nodup

private theorem rootsToEntries_origKey_le {w ic₀ nc₀ maxItems maxNodes : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s) :
    ∀ e ∈ rootsToEntries roots, e.origKey ≤ e.ckey := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  exact hinv.origKey_le_ckey p hp

private theorem rootsToEntries_corrupted_le {w nc₀ maxItems maxNodes : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w 0 nc₀ maxItems maxNodes h roots created s) :
    2 ^ h.rankThreshold *
      ((rootsToEntries roots).filter (fun e => decide (e.origKey < e.ckey))).length ≤
      12 * h.itemCount := by
  have hcb := shInv_corrupted_le hinv
  rw [Nat.sub_zero] at hcb
  rw [rootsToEntries, List.filter_map, List.length_map]
  exact hcb

/-- Entry coupling across a soft-heap operation: if the items of `B` permute those of `A`, the
items of some `C ⊇ A` are distinct, and every entry of `B` dominates the key of its item in `C`,
then a permutation of the batch entries of `B` is coupled entrywise to those of `A`, with equal
payloads and non-decreasing keys. -/
private theorem exists_forall₂_entries {A B C : List (SHItem × ℕ)}
    (hperm : (B.map Prod.fst).Perm (A.map Prod.fst)) (hsub : A ⊆ C)
    (hnd : (C.map Prod.fst).Nodup) (hle : ∀ p ∈ B, ∃ c₀, (p.1, c₀) ∈ C ∧ c₀ ≤ p.2) :
    ∃ B' : List SHBatchEntry, (B.map SHBatchEntry.ofPair).Perm B' ∧
      List.Forall₂ (fun a b => a.val = b.val ∧ a.origKey = b.origKey ∧ a.ckey ≤ b.ckey)
        (A.map SHBatchEntry.ofPair) B' := by
  obtain ⟨B₁, hperm', hmap⟩ := hperm.symm.exists_perm_map_eq
  refine ⟨B₁.map SHBatchEntry.ofPair, hperm'.symm.map _, List.forall₂_map_left_iff.mpr
    (List.forall₂_map_right_iff.mpr (List.forall₂_of_length_eq_of_get ?_ fun i hi₀ hi₁ => ?_))⟩
  · simpa only [List.length_map] using (congrArg List.length hmap).symm
  have hk : (A.get ⟨i, hi₀⟩).1 = (B₁.get ⟨i, hi₁⟩).1 := by
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hi₀, List.getElem?_eq_getElem hi₁,
      Option.map_some, Option.some.injEq, List.get_eq_getElem] using
      (congrArg (fun l => l[i]?) hmap).symm
  obtain ⟨c, hc, hcb⟩ := hle _ (hperm'.subset (List.get_mem B₁ ⟨i, hi₁⟩))
  have hpair : ((B₁.get ⟨i, hi₁⟩).1, c) = A.get ⟨i, hi₀⟩ :=
    List.inj_on_of_nodup_map hnd hc (hsub (List.get_mem A ⟨i, hi₀⟩)) hk.symm
  exact ⟨congrArg SHItem.val hk, congrArg SHItem.origKey hk,
    show (A.get ⟨i, hi₀⟩).2 ≤ (B₁.get ⟨i, hi₁⟩).2 from (congrArg Prod.snd hpair) ▸ hcb⟩

private theorem shBatchStepRel_mono_extracts {I : SHBatchInput}
    {extracts₀ extracts₁ : List SHBatchExtract} {entries₀ entries₁ : List SHBatchEntry}
    {m' j extCount : ℕ} {st st' : List SHBatchEntry}
    (hj_lt : j < I.ops.length) (hm_lt : m' < j)
    (hext_cnt : (I.ops.take j).countP SHOp.isExtract = extCount)
    (hext_sub : ∀ k < extCount, extracts₁[k]? = extracts₀[k]?)
    (hent_sub : ∀ k < entries₀.length, entries₁[k]? = entries₀[k]?)
    (hrel : SHBatchStepRel I extracts₀ entries₀ m' st st') :
    SHBatchStepRel I extracts₁ entries₁ m' st st' := by
  dsimp only [SHBatchStepRel] at hrel ⊢
  cases hop : I.ops[m']? with
  | none => rwa [hop] at hrel
  | some op =>
    rw [hop] at hrel
    cases op with
    | insert v k => exact hrel
    | extractMin =>
      rcases hrel with ⟨ex, hex_m, h1, h2⟩
      have hcnt_lt : (I.ops.take m').countP SHOp.isExtract < extCount := by
        have hm_lt_len : m' < I.ops.length := by omega
        have hpre : I.ops.take (m' + 1) <+: I.ops.take j := by
          rw [show m' + 1 = min (m' + 1) j by omega, ← List.take_take]
          exact List.take_prefix _ _
        rcases (List.take_append_getElem hm_lt_len).symm ▸ hpre with ⟨tail, htail⟩
        have hget : I.ops[m'] = SHOp.extractMin :=
          Option.some.inj ((List.getElem?_eq_getElem hm_lt_len).symm.trans hop)
        rw [← hext_cnt, ← htail, hget]
        simp only [List.countP_append, List.countP_singleton, SHOp.isExtract, ↓reduceIte]
        omega
      have htake_eq :
          extracts₁.take ((I.ops.take m').countP SHOp.isExtract) =
            extracts₀.take ((I.ops.take m').countP SHOp.isExtract) := by
        refine List.ext_getElem? fun i => ?_
        by_cases hi : i < (I.ops.take m').countP SHOp.isExtract
        · simp only [List.getElem?_take_of_lt hi, hext_sub i (by omega)]
        · simp only [List.getElem?_take, hi, ↓reduceIte]
      refine ⟨ex, (hext_sub _ hcnt_lt).trans hex_m, h1, fun hne => ?_⟩
      obtain ⟨e, st_rest, st'_perm, hent_m, hrest⟩ := h2 hne
      have hlt_ent := (List.getElem?_eq_some_iff.mp hent_m).1
      exact ⟨e, st_rest, st'_perm, by rw [htake_eq, hent_sub _ hlt_ent, hent_m], hrest⟩

private theorem SHBatchExtract.readFrom_congr {m₁ m₂ : ℕ → ℕ} {base j : ℕ}
    (h : ∀ a, base + 3 * j ≤ a → a < base + 3 * j + 3 → m₁ a = m₂ a) :
    SHBatchExtract.readFrom m₁ base j = SHBatchExtract.readFrom m₂ base j := by
  simp only [SHBatchExtract.readFrom]
  congr 1 <;> exact h _ (by omega) (by omega)

/-! ### Loop Invariant of the Batch Driver -/

/-- Constant address-layout bounds of the batch driver: the item and node pools sit above the
encoded input and below `extBase`. -/
private structure SHBatchLayout (I : SHBatchInput) (ib nb extBase : ℕ) : Prop where
  item_ge : I.encode.length + 1 ≤ ib
  node_ge : I.encode.length + 1 ≤ nb
  item_ext : ib + 3 * (I.ops.length + 1) ≤ extBase
  node_ext : nb + 12 * (2 * I.ops.length + 1) ≤ extBase

/-- Cells below the input frontier or at or above the extraction records lie outside the pools. -/
private theorem SHBatchLayout.not_inPool {I : SHBatchInput} {ib nb extBase : ℕ}
    (hL : SHBatchLayout I ib nb extBase) {h : SHHandle}
    (hib : h.itemBase = ib) (hnb : h.nodeBase = nb) {a : ℕ}
    (ha : a < I.encode.length + 1 ∨ extBase ≤ a) :
    ¬ InSHPool 0 0 I.ops.length (2 * I.ops.length) h a := by
  rcases hL with ⟨_, _, _, _⟩
  rw [InSHPool, hib, hnb]
  omega

/-- Ghost state of the batch loop: the soft-heap forest and its rank birth counts, the extraction
records and extracted entries so far, and the heap state after each operation so far. -/
private structure SHBatchGhost where
  roots : List SHTree
  created : ℕ → ℕ
  extracts : List SHBatchExtract
  entries : List SHBatchEntry
  states : List (List SHBatchEntry)

/-- Invariant of the batch loop after `k` operations, with item pool `ib`, node pool `nb` and
extraction records at `extBase`: memory below the input frontier still holds the input, the soft
heap meets `SHInv`, the records written so far read back as `g.extracts`, and `g` is a prefix of
the trace of `SHBatchTrace`. -/
private structure SHBatchIterInv (w : ℕ) (I : SHBatchInput) (ib nb extBase k : ℕ)
    (g : SHBatchGhost) (st : SHBatchState) (s : Memory.State) : Prop where
  opIdx_eq : st.opIdx = k
  ib_eq : st.handle.itemBase = ib
  nb_eq : st.handle.nodeBase = nb
  rt_eq : st.handle.rankThreshold = I.rankThreshold
  fr_eq : s.frontier = extBase + 3 * I.ops.length + I.ops.length
  s_mem : ∀ a < I.encode.length + 1, s.mem a = (Memory.State.init I.encode).mem a
  ext_cnt : st.extCount = (I.ops.take k).countP SHOp.isExtract
  ic_cnt : st.handle.itemCount = (I.ops.take k).countP SHOp.isInsert
  inv : SHInv w 0 0 I.ops.length (2 * I.ops.length) st.handle g.roots g.created s
  exts_eq : (List.range st.extCount).map (SHBatchExtract.readFrom s.mem extBase) = g.extracts
  exts_found :
    (g.extracts.filter (fun ex => decide (ex.found = 1))).map (fun ex => (ex.val, ex.key)) =
      g.entries.map (fun e => (e.val, e.ckey))
  exts_orig : ∀ e ∈ g.entries, e.origKey ≤ e.ckey
  perm :
    ((g.entries ++ rootsToEntries g.roots).map (fun e => (e.val, e.origKey))).Perm
      (SHBatchInput.insertedItems ⟨I.rankThreshold, I.ops.take k⟩)
  states_len : g.states.length = k + 1
  states_head : g.states.head? = some []
  states_last : g.states[k]? = some (rootsToEntries g.roots)
  states_orig : ∀ m ≤ k, ∀ st : List SHBatchEntry,
    g.states[m]? = some st → ∀ e ∈ st, e.origKey ≤ e.ckey
  states_cor : ∀ m ≤ k, ∀ st : List SHBatchEntry,
    g.states[m]? = some st →
    2 ^ I.rankThreshold * (st.filter (fun e => decide (e.origKey < e.ckey))).length ≤
      12 * (I.ops.take m).countP SHOp.isInsert
  step : ∀ m < k,
    ∃ st st' : List SHBatchEntry,
      g.states[m]? = some st ∧ g.states[m + 1]? = some st' ∧
      SHBatchStepRel I g.extracts g.entries m st st'

/-- One batch operation re-establishes the loop invariant. From the invariant after `k`
operations, the new loop state and memory, the step's frame, the new soft-heap invariant and the
new trace facts, it gives the invariant after `k + 1` operations. -/
private theorem SHBatchIterInv.next {w : ℕ} {I : SHBatchInput} {ib nb extBase k : ℕ}
    {g : SHBatchGhost} {st st' : SHBatchState} {s s' : Memory.State}
    (hL : SHBatchLayout I ib nb extBase)
    (hI : SHBatchIterInv w I ib nb extBase k g st s) (hk : k < I.ops.length)
    (hop : st'.opIdx = k + 1)
    (hib : st'.handle.itemBase = st.handle.itemBase)
    (hnb : st'.handle.nodeBase = st.handle.nodeBase)
    (hrt : st'.handle.rankThreshold = st.handle.rankThreshold)
    (hic : st'.handle.itemCount = st.handle.itemCount + if I.ops[k].isInsert then 1 else 0)
    (new : List SHBatchExtract)
    (hext : st'.extCount = st.extCount + new.length)
    (hnew_len : new.length = if I.ops[k].isExtract then 1 else 0)
    (added : List (ℕ × ℕ))
    (hadded : SHBatchInput.insertedItems ⟨I.rankThreshold, [I.ops[k]]⟩ = added)
    (hfr : s'.frontier = s.frontier)
    (hmod : Memory.Modifies ({a | InSHPool 0 0 I.ops.length (2 * I.ops.length) st.handle a} ∪
      Set.Ico (extBase + 3 * st.extCount) (extBase + 3 * st.extCount + 3)) s s')
    (hnew : (List.range new.length).map
      (fun j => SHBatchExtract.readFrom s'.mem extBase (st.extCount + j)) = new)
    (g' : SHBatchGhost)
    (hexts : g'.extracts = g.extracts ++ new)
    (hent_sub : ∀ j < g.entries.length, g'.entries[j]? = g.entries[j]?)
    (hstates : g'.states = g.states ++ [rootsToEntries g'.roots])
    (hinv : SHInv w 0 0 I.ops.length (2 * I.ops.length) st'.handle g'.roots g'.created s')
    (hfound :
      (g'.extracts.filter (fun ex => decide (ex.found = 1))).map (fun ex => (ex.val, ex.key)) =
        g'.entries.map (fun e => (e.val, e.ckey)))
    (horig : ∀ e ∈ g'.entries, e.origKey ≤ e.ckey)
    (hperm : ((g'.entries ++ rootsToEntries g'.roots).map (fun e => (e.val, e.origKey))).Perm
      ((g.entries ++ rootsToEntries g.roots).map (fun e => (e.val, e.origKey)) ++ added))
    (hrel : SHBatchStepRel I g'.extracts g'.entries k
      (rootsToEntries g.roots) (rootsToEntries g'.roots)) :
    SHBatchIterInv w I ib nb extBase (k + 1) g' st' s' := by
  have htake : I.ops.take (k + 1) = I.ops.take k ++ [I.ops[k]] :=
    (List.take_append_getElem hk).symm
  have hcnt (p : SHOp → Bool) : (I.ops.take (k + 1)).countP p =
      (I.ops.take k).countP p + if p I.ops[k] then 1 else 0 := by
    rw [htake, List.countP_append, List.countP_singleton]
  have hext_le : st.extCount ≤ k :=
    hI.ext_cnt ▸ List.countP_le_length.trans (List.length_take_le _ _)
  have hlen : g.extracts.length = st.extCount := by
    rw [← hI.exts_eq, List.length_map, List.length_range]
  have hslen := hI.states_len
  have hold : ∀ a, a < I.encode.length + 1 ∨ (extBase ≤ a ∧ a < extBase + 3 * st.extCount) →
      s'.mem a = s.mem a := fun a ha => by
    have ⟨_, _, _⟩ : _ ∧ _ ∧ _ := ⟨hI.fr_eq, hL.item_ge, hL.item_ext⟩
    refine hmod.mem_eq_of_not_mem (by omega) ?_
    rintro (hp | ⟨h1, h2⟩)
    · exact hL.not_inPool hI.ib_eq hI.nb_eq (by omega) hp
    · omega
  have hstate : ∀ m ≤ k + 1, ∀ x, g'.states[m]? = some x →
      (m ≤ k ∧ g.states[m]? = some x) ∨ (m = k + 1 ∧ x = rootsToEntries g'.roots) :=
    fun m hm x hx => by
      rw [hstates] at hx
      rcases Nat.lt_or_ge m (k + 1) with hm' | hm'
      · exact .inl ⟨by omega, (List.getElem?_append_left (by omega)).symm.trans hx⟩
      · obtain rfl : m = k + 1 := by omega
        exact .inr ⟨rfl, Eq.symm (by simpa [hI.states_len] using hx)⟩
  refine ⟨hop, hib.trans hI.ib_eq, hnb.trans hI.nb_eq, hrt.trans hI.rt_eq, hfr.trans hI.fr_eq,
    fun a ha => (hold a (.inl ha)).trans (hI.s_mem a ha),
    by rw [hext, hnew_len, hcnt, hI.ext_cnt], by rw [hic, hcnt, hI.ic_cnt], hinv, ?_, hfound,
    horig, ?_, by rw [hstates, List.length_append, hI.states_len, List.length_singleton],
    by simp [hstates, hI.states_head], by simp [hstates, hI.states_len],
    fun m hm x hx => (hstate m hm x hx).elim (fun ⟨hm', hx'⟩ => hI.states_orig m hm' x hx')
      fun ⟨_, hx'⟩ => hx' ▸ rootsToEntries_origKey_le hinv,
    fun m hm x hx => (hstate m hm x hx).elim (fun ⟨hm', hx'⟩ => hI.states_cor m hm' x hx')
      fun ⟨hm', hx'⟩ => by
        rw [hm', hx', hcnt, ← hI.ic_cnt, ← hic, ← hI.rt_eq, ← hrt]
        exact rootsToEntries_corrupted_le hinv,
    fun m hm => ?_⟩
  · rw [hexts, hext, List.range_add, List.map_append, ← hI.exts_eq, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun j hj => ?_) hnew
    rw [List.mem_range] at hj
    exact SHBatchExtract.readFrom_congr fun a h1 h2 => hold a (.inr ⟨by omega, by omega⟩)
  · rw [htake]
    exact hperm.trans ((hI.perm.append_right added).trans
      (.of_eq (hadded ▸ (List.filterMap_append ..).symm)))
  · have hsub : ∀ j < st.extCount, g'.extracts[j]? = g.extracts[j]? := fun j hj => by
      rw [hexts, List.getElem?_append_left (by omega)]
    rw [hstates]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | rfl
    · obtain ⟨x, x', hx, hx', hrel'⟩ := hI.step m hm'
      exact ⟨x, x', (List.getElem?_append_left (by omega)).trans hx,
        (List.getElem?_append_left (by omega)).trans hx',
        shBatchStepRel_mono_extracts hk hm' hI.ext_cnt.symm hsub hent_sub hrel'⟩
    · exact ⟨rootsToEntries g.roots, rootsToEntries g'.roots,
        (List.getElem?_append_left (by omega)).trans hI.states_last,
        by simp [hI.states_len], hrel⟩

/-- Operation `k` of `I` occupies cells `3 + 3 * k + c` for `c < 3` below the input frontier, and
the loop invariant bounds the word sizes the step needs. -/
private theorem shBatch_op_setup {w : ℕ} (I : SHBatchInput) (hw : Fits w I.wordBound)
    {ib nb extBase k : ℕ} {g : SHBatchGhost} {st : SHBatchState} {s : Memory.State}
    (hL : SHBatchLayout I ib nb extBase)
    (hI : SHBatchIterInv w I ib nb extBase k g st s) (hk : k < I.ops.length) :
    3 + 3 * st.opIdx + 2 < s.frontier ∧ Fits w (3 + 3 * st.opIdx + 2) ∧
    Fits w (st.opIdx + 1) ∧ Fits w (st.extCount + 1) ∧
    extBase + 3 * st.extCount + 3 ≤ s.frontier ∧ Fits w (extBase + 3 * st.extCount + 2) ∧
    shFuelBound st.handle.rankThreshold I.ops.length ≤
      shFuelBound I.rankThreshold I.ops.length ∧
    Fits w (shFuelBound I.rankThreshold I.ops.length) ∧
    ∀ c < 3, s.mem (3 + 3 * st.opIdx + c) = (I.ops[k].encode).getD c 0 := by
  have ⟨hlen, hext_le, _, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨I.encode_length, hI.ext_cnt ▸ List.countP_le_length.trans (List.length_take_le _ _),
      hI.fr_eq, hL.item_ge, hL.item_ext, hI.opIdx_eq⟩
  dsimp only [SHBatchInput.wordBound] at hw
  exact ⟨by omega, by fits, by fits, by fits, by omega, hI.inv.wf.fits_of_lt_frontier (by omega),
    hI.rt_eq ▸ le_rfl, hI.rt_eq ▸ hI.inv.fits_fuel,
    fun c hc => (hI.s_mem _ (by omega)).trans (hI.opIdx_eq ▸ I.mem_init_op k c hk hc)⟩

/-- An insert operation: the step runs `shInsert` on the operation's words and re-establishes the
loop invariant, at amortized cost `240 * r + 523`. -/
private theorem shBatch_insert_step {w v key : ℕ} (I : SHBatchInput) (hw : Fits w I.wordBound)
    {ib nb extBase k : ℕ} {g : SHBatchGhost} {st : SHBatchState} {s : Memory.State}
    (hL : SHBatchLayout I ib nb extBase)
    (hI : SHBatchIterInv w I ib nb extBase k g st s) (hk : k < I.ops.length)
    (hop : I.ops[k] = .insert v key) :
    let env : SHBatchEnv := ⟨shFuelBound I.rankThreshold I.ops.length, extBase⟩
    SHBatchStepSafe w (env, st) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (shBatchStep (env, st))) ∧
    ∃ g', SHBatchIterInv w I ib nb extBase (k + 1) g'
        ((Memory.spec 0).clientResult s (shBatchStep (env, st)))
        ((Memory.spec 0).clientState s (shBatchStep (env, st))) ∧
      g.extracts <+: g'.extracts ∧
      (memoryCost (shBatchStep (env, st)) s : ℚ) + totalPhi I.rankThreshold g'.roots ≤
        totalPhi I.rankThreshold g.roots + (240 * (I.rankThreshold : ℚ) + 523) := by
  intro env
  obtain ⟨haddr_lt, haddr_fit, hidx_fit, -, -, -, hfuel_ge, hfuel_fit, hmem_op⟩ :=
    shBatch_op_setup I hw hL hI hk
  have htag : s.mem (3 + 3 * st.opIdx) = 0 := by simpa [hop] using hmem_op 0 (by decide)
  have hval : s.mem (3 + 3 * st.opIdx + 1) = v := by simpa [hop] using hmem_op 1 (by decide)
  have hkey : s.mem (3 + 3 * st.opIdx + 2) = key := by simpa [hop] using hmem_op 2 (by decide)
  obtain ⟨hv_le, hk_le⟩ := SHBatchInput.le_maxWord_of_mem (hop ▸ List.getElem_mem hk)
  dsimp only [SHBatchInput.wordBound] at hw
  obtain ⟨hv_ins, hsafe_ins, hib, hnb, hic, _, hrt, hfr, hmem_ins, roots₁, created₁, hinv₁,
      hperm₁, hentries₁, hcost_ins⟩ :=
    shInsert_spec (val := v) (origKey := key) hI.inv
      (hI.ic_cnt ▸ List.countP_le_length.trans_lt ((List.length_take_le _ _).trans_lt hk))
      (by fits) (by fits) hfuel_ge hfuel_fit
  let d := (st.handle, v, key, shFuelBound I.rankThreshold I.ops.length)
  let h₁ := (Memory.spec 0).clientResult s (shInsert d)
  obtain ⟨hv, hc, hmod, hr, hs'⟩ := framedTriple_iff_realization.mp (show
      Memory.FramedTriple w s (shBatchStep (env, st)) (memoryCost (shInsert d) s + 1 + 1 + 1)
        {a | InSHPool 0 0 I.ops.length (2 * I.ops.length) st.handle a}
        fun r t => r = ⟨st.opIdx + 1, st.extCount, h₁⟩ ∧ t = (Memory.spec 0).clientState s
          (shInsert d) by
    have := FramedTriple.of_realization
      (S := {a | InSHPool 0 0 I.ops.length (2 * I.ops.length) st.handle a}) hv_ins hfr hmem_ins
    dsimp only [shBatchStep, env]
    framed_triple [htag, hval, hkey])
  refine ⟨⟨haddr_fit, hidx_fit, fun _ => hval ▸ hkey ▸ hsafe_ins,
    fun hne => absurd htag hne⟩, hv, ?_⟩
  rw [hs'] at hmod
  rw [hr, hs']
  obtain ⟨B', hB', hF⟩ := exists_forall₂_entries (A := (⟨st.handle.itemCount + 1, v, key⟩, 0) ::
    forestEntries g.roots) (C := (⟨st.handle.itemCount + 1, v, key⟩, 0) :: forestEntries g.roots)
    (B := forestEntries roots₁) hperm₁ (List.Subset.refl _)
    (hperm₁.nodup_iff.mp (forestItems_nodup hinv₁)) fun p hp =>
      (hentries₁ p hp).elim (fun h => ⟨0, h.1 ▸ List.mem_cons_self, Nat.zero_le _⟩)
        fun ⟨c, hc, hle⟩ => ⟨c, List.mem_cons_of_mem _ hc, hle⟩
  obtain ⟨b, B'', hb, hF', rfl⟩ := List.forall₂_cons_left_iff.mp hF
  refine ⟨⟨roots₁, created₁, g.extracts, g.entries, g.states ++ [rootsToEntries roots₁]⟩,
    hI.next hL hk (st' := ⟨st.opIdx + 1, st.extCount, h₁⟩) (by rw [hI.opIdx_eq]) hib hnb hrt
      (by simpa [h₁, d, hop, SHOp.isInsert] using hic) [] rfl (by simp [hop, SHOp.isExtract])
      [(v, key)] (by simp [hop, SHBatchInput.insertedItems]) hfr (hmod.mono Set.subset_union_left)
      rfl _ (List.append_nil _).symm (fun _ _ => rfl) rfl hinv₁ hI.exts_found hI.exts_orig ?_ ?_,
    List.prefix_rfl, ?_⟩
  · simpa only [List.map_append, rootsToEntries_map_pair, List.append_assoc] using
      ((hperm₁.map fun it => (it.val, it.origKey)).trans
        (List.perm_append_singleton _ _).symm).append_left
        (g.entries.map fun e => (e.val, e.origKey))
  · dsimp only [SHBatchStepRel]
    rw [List.getElem?_eq_getElem hk, hop]
    exact ⟨b, B'', hb.1.symm, hb.2.1.symm, hB', hF', rootsToEntries_origKey_le hinv₁⟩
  · rw [hI.rt_eq] at hcost_ins
    cast_linarith

/-- An extract-min operation: the step runs `shExtractMin`, writes the 3-word record, and
re-establishes the loop invariant, at amortized cost `254`. -/
private theorem shBatch_extract_step {w : ℕ} (I : SHBatchInput) (hw : Fits w I.wordBound)
    {ib nb extBase k : ℕ} {g : SHBatchGhost} {st : SHBatchState} {s : Memory.State}
    (hL : SHBatchLayout I ib nb extBase)
    (hI : SHBatchIterInv w I ib nb extBase k g st s) (hk : k < I.ops.length)
    (hop : I.ops[k] = .extractMin) :
    let env : SHBatchEnv := ⟨shFuelBound I.rankThreshold I.ops.length, extBase⟩
    SHBatchStepSafe w (env, st) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (shBatchStep (env, st))) ∧
    ∃ g', SHBatchIterInv w I ib nb extBase (k + 1) g'
        ((Memory.spec 0).clientResult s (shBatchStep (env, st)))
        ((Memory.spec 0).clientState s (shBatchStep (env, st))) ∧
      g.extracts <+: g'.extracts ∧
      (memoryCost (shBatchStep (env, st)) s : ℚ) + totalPhi I.rankThreshold g'.roots ≤
        totalPhi I.rankThreshold g.roots + 254 := by
  intro env
  obtain ⟨haddr_lt, haddr_fit, hidx_fit, hcnt_fit, hslot, hslot_fit, hfuel_ge, hfuel_fit,
    hmem_op⟩ := shBatch_op_setup I hw hL hI hk
  have htag : s.mem (3 + 3 * st.opIdx) ≠ 0 :=
    (by simpa [hop, SHOp.encode] using hmem_op 0 (by decide) : _ = 1) ▸ Nat.one_ne_zero
  obtain ⟨hv_ext, hsafe_ext, hib, hnb, hic, -, hrt, hfr, hmem_ext, hemp_ext, hne_ext⟩ :=
    shExtractMin_spec hI.inv hfuel_ge hfuel_fit
  let d := (st.handle, shFuelBound I.rankThreshold I.ops.length)
  let res := (Memory.spec 0).clientResult s (shExtractMin d)
  let s_mid := (Memory.spec 0).clientState s (shExtractMin d)
  let a₀ := extBase + 3 * st.extCount
  obtain ⟨hf_fit, hv_fit, hk_fit⟩ : Fits w res.found ∧ Fits w res.val ∧ Fits w res.key := by
    by_cases hemp : g.roots = []
    · obtain ⟨hf0, hv0, hk0, _⟩ := hemp_ext hemp
      exact ⟨hf0.symm ▸ fits_zero w, hv0.symm ▸ fits_zero w, hk0.symm ▸ fits_zero w⟩
    · obtain ⟨hf1, it₀, -, hit_in, hval_it, _⟩ := hne_ext hemp
      have hfits := shInv_fits_entry hI.inv (it₀, res.key) hit_in
      exact ⟨hf1.symm ▸ hI.inv.fits16.of_le (by decide), hval_it ▸ hfits.1, hfits.2⟩
  let s₁ : Memory.State :=
    ⟨Function.update (Function.update (Function.update s_mid.mem a₀ res.found)
      (a₀ + 1) res.val) (a₀ + 2) res.key, s_mid.frontier⟩
  obtain ⟨hv, hc, hmod, ⟨hr, hs'⟩, hwf₁⟩ := framedTriple_iff_realization.mp ((show
      Memory.FramedTriple w s (shBatchStep (env, st))
        (memoryCost (shExtractMin d) s + (0 + 1 + 1 + 1) + 1)
        ({a | InSHPool 0 0 I.ops.length (2 * I.ops.length) st.handle a} ∪ Set.Ico a₀ (a₀ + 3))
        fun r t => r = ⟨st.opIdx + 1, st.extCount + 1, res.handle⟩ ∧ t = s₁ by
    have := FramedTriple.of_realization
      (S := {a | InSHPool 0 0 I.ops.length (2 * I.ops.length) st.handle a}) hv_ext hfr hmem_ext
    dsimp only [shBatchStep, env]
    framed_triple [htag]
    exact Set.subset_union_left).wellFormed hI.inv.wf)
  refine ⟨⟨haddr_fit, hidx_fit, (absurd · htag), fun _ => ⟨hsafe_ext, hslot_fit, hcnt_fit⟩⟩, hv, ?_⟩
  rw [hs'] at hmod hwf₁
  rw [hr, hs']
  have hagree : ∀ a, InSHPool 0 0 I.ops.length (2 * I.ops.length) res.handle a →
      s₁.mem a = s_mid.mem a := fun a ha => by
    have : a < extBase := Nat.lt_of_not_le fun hge =>
      hL.not_inPool (hib.trans hI.ib_eq) (hnb.trans hI.nb_eq) (.inr hge) ha
    dsimp only [s₁]
    update_simp
  let ex_cur : SHBatchExtract := ⟨res.found, res.val, res.key⟩
  have hnext := hI.next hL hk (st' := ⟨st.opIdx + 1, st.extCount + 1, res.handle⟩) (s' := s₁)
    (by rw [hI.opIdx_eq]) hib hnb hrt (by simpa [res, d, hop, SHOp.isInsert] using hic) [ex_cur]
    rfl (by simp [hop, SHOp.isExtract]) [] (by simp [hop, SHBatchInput.insertedItems]) hfr hmod
    (by simp [ex_cur, s₁, a₀, SHBatchExtract.readFrom])
  have hlen_ext : g.extracts.length = (I.ops.take k).countP SHOp.isExtract := by
    simp only [← hI.exts_eq, List.length_map, List.length_range, hI.ext_cnt]
  have hex_idx : (g.extracts ++ [ex_cur])[(I.ops.take k).countP SHOp.isExtract]? = some ex_cur :=
    hlen_ext ▸ List.getElem?_concat_length
  by_cases hemp : g.roots = []
  · obtain ⟨hf0, hv0, hk0, hh_eq, hs_mid_eq, hm0⟩ := hemp_ext hemp
    refine ⟨⟨g.roots, g.created, g.extracts ++ [ex_cur], g.entries,
        g.states ++ [rootsToEntries g.roots]⟩,
      hnext _ rfl (fun _ _ => rfl) rfl (((show res.handle = st.handle from hh_eq) ▸
            (show s_mid = s from hs_mid_eq) ▸ hI.inv).congr_outside hwf₁ rfl hagree)
        (by simp [ex_cur, show res.found = 0 from hf0, hI.exts_found]) hI.exts_orig
        (by rw [List.append_nil]) ?_, List.prefix_append _ _,
      hemp ▸ by cast_linarith only [hc, hm0]⟩
    simpa [SHBatchStepRel, List.getElem?_eq_getElem hk, hop, hemp, rootsToEntries, ex_cur,
      show res.found = 0 from hf0, show res.val = 0 from hv0, show res.key = 0 from hk0] using
      hex_idx
  · obtain ⟨hf1, it₀, roots₁, hit_in, hval_it, horig_it, hmin_it, hinv_mid,
        hperm_it, hentries_ext, hcost_ext⟩ := hne_ext hemp
    let e_pop : SHBatchEntry := ⟨it₀.val, it₀.origKey, res.key⟩
    refine ⟨⟨roots₁, g.created, g.extracts ++ [ex_cur], g.entries ++ [e_pop],
        g.states ++ [rootsToEntries roots₁]⟩,
      hnext _ rfl (fun _ hj => List.getElem?_append_left hj) rfl
        (hinv_mid.congr_outside hwf₁ rfl hagree)
        (by simp [ex_cur, e_pop, show res.found = 1 from hf1, show it₀.val = res.val from hval_it,
          hI.exts_found])
        (by simpa [or_imp, forall_and, e_pop] using ⟨hI.exts_orig, horig_it⟩)
        (by simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
            List.singleton_append, List.append_nil, rootsToEntries_map_pair] using
            (hperm_it.map fun it => (it.val, it.origKey)).append_left
              (g.entries.map fun e => (e.val, e.origKey))) ?_,
      List.prefix_append _ _, by
        rw [hI.rt_eq] at hcost_ext
        cast_linarith only [hc, hcost_ext]⟩
    rw [SHBatchStepRel, List.getElem?_eq_getElem hk, hop]
    refine ⟨ex_cur, hex_idx, fun hemp' => absurd ((List.map_eq_nil_iff.mp hemp') ▸ hit_in)
      List.not_mem_nil, fun _ => ?_⟩
    obtain ⟨pre₀, suf₀, hfe₀⟩ := List.append_of_mem hit_in
    have hfe₀_perm : (forestEntries g.roots).Perm ((it₀, res.key) :: (pre₀ ++ suf₀)) :=
      hfe₀ ▸ List.perm_middle
    obtain ⟨B', hB', hF⟩ := exists_forall₂_entries
      ((hperm_it.trans (hfe₀_perm.map Prod.fst)).cons_inv)
      (fun _ hp => hfe₀_perm.symm.subset (List.mem_cons_of_mem _ hp)) (forestItems_nodup hI.inv)
      hentries_ext
    have hfound_idx : ((g.extracts ++ [ex_cur]).take ((I.ops.take k).countP SHOp.isExtract)).countP
        (fun x => decide (x.found = 1)) = g.entries.length := by
      simpa only [← hlen_ext, List.take_left, List.countP_eq_length_filter, List.length_map] using
        congrArg List.length hI.exts_found
    exact ⟨e_pop, (pre₀ ++ suf₀).map SHBatchEntry.ofPair, B',
      hfound_idx ▸ List.getElem?_concat_length, hfe₀_perm.map SHBatchEntry.ofPair,
      by simp [ex_cur, e_pop, show res.found = 1 from hf1, show it₀.val = res.val from hval_it],
      horig_it, fun p hp => match List.mem_map.mp hp with | ⟨q, hq, hEq⟩ => hEq ▸ hmin_it q hq,
      hB', hF⟩

/-- Potential of the batch loop after `k` operations: the soft-heap potential plus the amortized
credit of the remaining operations. -/
private def shBatchPot (I : SHBatchInput) (k : ℕ) (g : SHBatchGhost) : ℚ :=
  totalPhi I.rankThreshold g.roots +
    ((240 * (I.rankThreshold : ℚ) + 523) * ((I.ops.drop k).countP SHOp.isInsert : ℕ) +
      254 * ((I.ops.drop k).countP SHOp.isExtract : ℕ))

/-- One step of the batch loop in the form `iterate_rat_witness_spec` takes. -/
private theorem shBatch_step {w : ℕ} (I : SHBatchInput) (hw : Fits w I.wordBound)
    {ib nb extBase k : ℕ} {g : SHBatchGhost} {st : SHBatchState} {s : Memory.State}
    (hL : SHBatchLayout I ib nb extBase)
    (hI : SHBatchIterInv w I ib nb extBase k g st s) (hk : k < I.ops.length) :
    let env : SHBatchEnv := ⟨shFuelBound I.rankThreshold I.ops.length, extBase⟩
    SHBatchStepSafe w (env, st) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (shBatchStep (env, st))) ∧
    let st' := (Memory.spec 0).clientResult s (shBatchStep (env, st))
    let s' := (Memory.spec 0).clientState s (shBatchStep (env, st))
    ∃ g', SHBatchIterInv w I ib nb extBase (k + 1) g' st' s' ∧
      (memoryCost (shBatchStep (env, st)) s : ℚ) + shBatchPot I (k + 1) g' ≤
        shBatchPot I k g + 0 ∧
      Memory.Modifies Set.univ s s' := by
  intro env
  have hmod : Memory.Modifies Set.univ s ((Memory.spec 0).clientState s (shBatchStep (env, st))) :=
    ⟨frontier_le_clientState s _, fun _ _ h => (h trivial).elim⟩
  simp only [shBatchPot, List.drop_eq_getElem_cons hk, List.countP_cons]
  cases hop : I.ops[k] with
  | insert v key =>
    obtain ⟨hsafe, hv, g', hI', _, hcost⟩ := shBatch_insert_step I hw hL hI hk hop
    refine ⟨hsafe, hv, g', hI', ?_, hmod⟩
    simp only [SHOp.isInsert, SHOp.isExtract, ↓reduceIte, Bool.false_eq_true]
    cast_linarith
  | extractMin =>
    obtain ⟨hsafe, hv, g', hI', _, hcost⟩ := shBatch_extract_step I hw hL hI hk hop
    refine ⟨hsafe, hv, g', hI', ?_, hmod⟩
    simp only [SHOp.isInsert, SHOp.isExtract, ↓reduceIte, Bool.false_eq_true]
    cast_linarith

private theorem shBatch_init_inv {w : ℕ} (I : SHBatchInput) (hw : Fits w I.wordBound)
    {ib nb extBase : ℕ} {s : Memory.State}
    (hmem : ∀ a < I.encode.length + 1, s.mem a = (Memory.State.init I.encode).mem a)
    (hfr : s.frontier = extBase + 3 * I.ops.length + I.ops.length)
    (hwf : Memory.WellFormed w s) (hL : SHBatchLayout I ib nb extBase)
    (hdisj : ib + 3 * (I.ops.length + 1) ≤ nb) :
    SHBatchIterInv w I ib nb extBase 0 ⟨[], fun _ => 0, [], [], [[]]⟩
      ⟨0, 0, ⟨ib, nb, 0, 0, 0, I.rankThreshold⟩⟩ s := by
  dsimp only [SHBatchInput.wordBound] at hw
  have ⟨_, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨hL.item_ext, hL.node_ext, hdisj, I.encode_length⟩
  exact ⟨rfl, rfl, rfl, rfl, hfr, hmem, rfl, rfl,
    shInit_inv (by fits) hwf (Nat.zero_le _) (by omega)
      (by omega) (by omega) (.inl hdisj) (by fits),
    rfl, rfl, fun _ h => (nomatch h),
    by simp [rootsToEntries, forestEntries, SHBatchInput.insertedItems], rfl, rfl, rfl,
    (fun m hm _ hx _ he => by
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
      cases Option.some.inj hx
      cases he),
    (fun m hm _ hx => by
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
      cases Option.some.inj hx
      simp),
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

public section

/-- Full end-to-end specification of `shBatchProg` on `Memory.State.init I.encode` whenever
`Fits w I.wordBound`: proves `SHBatchProgSafe`, `ValidHistory`, output array bounds, exact trace
existence (`SHBatchTrace I` with step-coupled `extractedEntries`), single post-batch
`shCollectCorrupted` harvesting on surviving items, per-step corruption bounds and `ckey`
monotonicity, and `O(N * (r + 1) + M + 1)` amortized `memoryCost`. -/
theorem shBatchProg_spec {w : ℕ} (I : SHBatchInput) (hw : Fits w I.wordBound) :
    let d := (I.rankThreshold, I.ops.length)
    let s₀ := Memory.State.init I.encode
    let res := (Memory.spec 0).clientResult s₀ (shBatchProg d)
    let s' := (Memory.spec 0).clientState s₀ (shBatchProg d)
    SHBatchProgSafe w d s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (shBatchProg d)) ∧
    memoryCost (shBatchProg d) s₀ ≤
      4 + (240 * I.rankThreshold + 531) * I.numInserts + 254 * I.numExtracts ∧
    res.extBase + 3 * I.numExtracts ≤ s'.frontier ∧
    res.corBase + res.corCount ≤ s'.frontier ∧
    ∃ trace : SHBatchTrace I,
      (List.range I.numExtracts).map (SHBatchExtract.readFrom s'.mem res.extBase) =
        trace.extracts ∧
      ((List.range res.corCount).map (fun i => s'.mem (res.corBase + i))).Perm
        trace.corrupted ∧
      res.corCount = trace.corrupted.length ∧
      2 ^ I.rankThreshold * res.corCount ≤ 12 * I.numInserts := by
  have hfr₀ : (Memory.State.init I.encode).frontier = I.encode.length + 1 := rfl
  have hlen := I.encode_length
  have hin := I.inputFits_encode hw
  dsimp only [SHBatchInput.wordBound] at hw
  have hwf₀ := Memory.wellFormed_init hin (by fits)
  obtain ⟨hv_alloc, hmc_alloc, hpool1, hpool2, hs₁_fr, hs₁_mem, hwf₁⟩ :=
    allocPool_spec (maxItems := I.ops.length) (maxNodes := 2 * I.ops.length) hwf₀ (by fits)
  set pool := (Memory.spec 0).clientResult (Memory.State.init I.encode)
    (allocPool I.ops.length (2 * I.ops.length))
  set s₁ := (Memory.spec 0).clientState (Memory.State.init I.encode)
    (allocPool I.ops.length (2 * I.ops.length))
  let extBase := s₁.frontier
  let corBase := extBase + 3 * I.ops.length
  let s₃ : Memory.State := ⟨s₁.mem, corBase + I.ops.length⟩
  let initHandle : SHHandle := ⟨pool.1, pool.2, 0, 0, 0, I.rankThreshold⟩
  let env : SHBatchEnv := ⟨shFuelBound I.rankThreshold I.ops.length, extBase⟩
  have hL : SHBatchLayout I pool.1 pool.2 extBase := ⟨by omega, by omega, by omega, by omega⟩
  have hs₂_fit : Fits w (s₁.frontier + 3 * I.ops.length) := by fits
  have hs₃_fit : Fits w (corBase + I.ops.length) := by
    dsimp only [corBase, extBase]
    fits
  have hs₃_fr : s₃.frontier = s₁.frontier + 3 * I.ops.length + I.ops.length := rfl
  have hI₀ := shBatch_init_inv (s := s₃) I hw hs₁_mem hs₃_fr ⟨hs₃_fit, hwf₁.mem_fits⟩ hL (by omega)
  obtain ⟨hsafe_it, hv_it, -, g, hI, hcost_it⟩ :=
    iterate_rat_witness_spec shBatchStep SHBatchStepSafe w env 0 I.ops.length
      (SHBatchIterInv w I pool.1 pool.2 extBase) (shBatchPot I) Set.univ
      (fun _ hk _ _ _ hI => shBatch_step I hw hL hI hk) _ _ s₃ hI₀
  set st_end := (Memory.spec 0).clientResult s₃
    (iterate shBatchStep env I.ops.length ⟨0, 0, initHandle⟩)
  set s₄ := (Memory.spec 0).clientState s₃
    (iterate shBatchStep env I.ops.length ⟨0, 0, initHandle⟩)
  have htake : I.ops.take I.ops.length = I.ops := List.take_length
  have hic_end : st_end.handle.itemCount = I.numInserts :=
    hI.ic_cnt.trans (congrArg (List.countP SHOp.isInsert) htake)
  have hext_end : st_end.extCount = I.numExtracts :=
    hI.ext_cnt.trans (congrArg (List.countP SHOp.isExtract) htake)
  have hit_cost : memoryCost (iterate shBatchStep env I.ops.length ⟨0, 0, initHandle⟩) s₃ ≤
      (240 * I.rankThreshold + 523) * I.numInserts + 254 * I.numExtracts := by
    have hnn := totalPhi_nonneg I.rankThreshold g.roots
    simp only [shBatchPot, List.drop_zero, List.drop_length, List.countP_nil, totalPhi_nil,
      Nat.cast_zero, mul_zero, add_zero, zero_add, zero_mul] at hcost_it
    dsimp only [SHBatchInput.numInserts, SHBatchInput.numExtracts]
    exact_mod_cast (show (memoryCost
        (iterate shBatchStep env I.ops.length ⟨0, 0, initHandle⟩) s₃ : ℚ) ≤
      (240 * I.rankThreshold + 523) * (I.ops.countP SHOp.isInsert : ℕ) +
        254 * (I.ops.countP SHOp.isExtract : ℕ) by linarith)
  have hcor_len_le : ((forestEntries g.roots).filter
      (fun p => decide (p.1.origKey < p.2))).length ≤ I.ops.length :=
    (List.length_filter_le _ _).trans
      (hI.inv.forestEntries_length_le.trans (Nat.sub_le .. |>.trans hI.inv.ic_max))
  obtain ⟨hv_col, hsafe_col, hnewOut, hs₅_fr, hmem_col, hinv₅, hperm_col, hcost_col⟩ :=
    shCollectCorrupted_spec (outBase := corBase) (outCount := 0) (outCap := I.ops.length)
      (fuel := shFuelBound I.rankThreshold I.ops.length) hI.inv
      ((Nat.sub_le ..).trans <| hI.inv.ic_max.trans <|
        (by omega : I.ops.length ≤ 100 * (I.ops.length + 1)).trans (mul_le_shFuelBound ..))
      (by simpa only [Nat.zero_add] using hcor_len_le) hI.fr_eq.ge (by fits)
      fun a h1 _ => hL.not_inPool hI.ib_eq hI.nb_eq (.inr (by omega))
  set corCount := (Memory.spec 0).clientResult s₄
    (shCollectCorrupted (st_end.handle, 0, corBase, 0, shFuelBound I.rankThreshold I.ops.length))
  set s₅ := (Memory.spec 0).clientState s₄
    (shCollectCorrupted (st_end.handle, 0, corBase, 0, shFuelBound I.rankThreshold I.ops.length))
  obtain ⟨hv, hc, -, hr, hs⟩ := framedTriple_iff_realization.mp (show
      Memory.FramedTriple w (Memory.State.init I.encode)
        (shBatchProg (I.rankThreshold, I.ops.length))
        (2 + ((memoryCost (iterate shBatchStep env I.ops.length ⟨0, 0, initHandle⟩) s₃ +
          (8 * (st_end.handle.itemCount - 0) + 0)) + 1 + 1)) Set.univ
        fun r t => r = ⟨extBase, corBase, corCount⟩ ∧ t = s₅ by
    have hft_alloc := FramedTriple.univ_of_realization hv_alloc hmc_alloc.le rfl rfl
    have hft_it := FramedTriple.univ_of_realization hv_it le_rfl rfl rfl
    have hft_col := FramedTriple.univ_of_realization hv_col hcost_col rfl rfl
    dsimp only [shBatchProg]
    framed_triple)
  have hext_s₅ : (List.range I.numExtracts).map (SHBatchExtract.readFrom s₅.mem extBase) =
      g.extracts := by
    rw [← hI.exts_eq, ← hext_end]
    refine List.map_congr_left fun j hj => SHBatchExtract.readFrom_congr fun a h1 h2 =>
      by_contra fun hne => by
        have ⟨_, _⟩ : _ ∧ _ := ⟨(hmem_col a hne).1, I.numInserts_add_numExtracts⟩
        rw [List.mem_range] at hj
        omega
  let corList := ((rootsToEntries g.roots).filter
    (fun e => decide (e.origKey < e.ckey))).map SHBatchEntry.val
  have hcor_list_eq : corList =
      ((forestEntries g.roots).filter (fun p => decide (p.1.origKey < p.2))).map (·.1.val) := by
    simp only [corList, rootsToEntries, List.filter_map, List.map_map, Function.comp_def,
      SHBatchEntry.ofPair]
    rfl
  have hcor_bound : 2 ^ I.rankThreshold * corList.length ≤ 12 * I.numInserts := by
    have hcb := rootsToEntries_corrupted_le hinv₅
    rwa [hI.rt_eq, hic_end, ← List.length_map (f := SHBatchEntry.val)] at hcb
  let trace : SHBatchTrace I :=
    ⟨g.extracts, g.entries, rootsToEntries g.roots, corList, g.states,
      by rw [← hI.exts_eq, List.length_map, List.length_range, hext_end], hI.exts_found,
      hI.exts_orig, rootsToEntries_origKey_le hinv₅, rfl, by simpa only [htake] using hI.perm,
      hcor_bound, hI.states_len, hI.states_head,
      by
        rw [List.getLast?_eq_getElem?, hI.states_len, Nat.add_sub_cancel]
        exact hI.states_last,
      hI.states_orig, hI.states_cor, hI.step⟩
  have hcount : corCount = corList.length := by
    rw [hnewOut, Nat.zero_add, hcor_list_eq, List.length_map]
  have ⟨_, _⟩ : _ ∧ _ := ⟨I.numInserts_add_numExtracts, hI.fr_eq⟩
  dsimp only
  rw [hr, hs]
  dsimp only
  refine ⟨⟨by fits, by fits, by fits, hsafe_it, hsafe_col⟩, hv, ?_, by omega, by omega,
    trace, hext_s₅,
    by simpa only [trace, hcor_list_eq, Nat.sub_zero, Nat.add_zero] using hperm_col,
    hcount, hcount ▸ hcor_bound⟩
  have : (240 * I.rankThreshold + 523) * I.numInserts + 8 * I.numInserts =
      (240 * I.rankThreshold + 531) * I.numInserts := by ring
  rw [hic_end] at hc
  omega

end

/-! ### Pool-Relocation Simulation and Online Prefix-Consistency -/

section PoolSim

variable {w M N ib₁ nb₁ ib₂ nb₂ : ℕ}

/-- Agreement of two memory functions across item and node pool offsets of capacities `(M, N)`. -/
private structure PoolMatch (M N ib₁ nb₁ ib₂ nb₂ : ℕ) (m₁ m₂ : ℕ → ℕ) : Prop where
  item : ∀ off < 3 * (M + 1), m₁ (ib₁ + off) = m₂ (ib₂ + off)
  node : ∀ off < 12 * (N + 1), m₁ (nb₁ + off) = m₂ (nb₂ + off)

private theorem PoolMatch.writeItem {off v : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hd₁ : ib₁ + 3 * (M + 1) ≤ nb₁ ∨ nb₁ + 12 * (N + 1) ≤ ib₁)
    (hd₂ : ib₂ + 3 * (M + 1) ≤ nb₂ ∨ nb₂ + 12 * (N + 1) ≤ ib₂)
    (hoff : off < 3 * (M + 1)) (hm : PoolMatch M N ib₁ nb₁ ib₂ nb₂ m₁ m₂) :
    PoolMatch M N ib₁ nb₁ ib₂ nb₂ (Function.update m₁ (ib₁ + off) v)
      (Function.update m₂ (ib₂ + off) v) := by
  refine ⟨fun o ho => ?_, fun o ho => ?_⟩
  · by_cases h : o = off
    · subst h
      update_simp
    · update_simp
      exact hm.item o ho
  · have h1 : nb₁ + o ≠ ib₁ + off := by rcases hd₁ with h | h <;> omega
    have h2 : nb₂ + o ≠ ib₂ + off := by rcases hd₂ with h | h <;> omega
    update_simp
    exact hm.node o ho

private theorem PoolMatch.writeNode {off v : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hd₁ : ib₁ + 3 * (M + 1) ≤ nb₁ ∨ nb₁ + 12 * (N + 1) ≤ ib₁)
    (hd₂ : ib₂ + 3 * (M + 1) ≤ nb₂ ∨ nb₂ + 12 * (N + 1) ≤ ib₂)
    (hoff : off < 12 * (N + 1)) (hm : PoolMatch M N ib₁ nb₁ ib₂ nb₂ m₁ m₂) :
    PoolMatch M N ib₁ nb₁ ib₂ nb₂ (Function.update m₁ (nb₁ + off) v)
      (Function.update m₂ (nb₂ + off) v) := by
  refine ⟨fun o ho => ?_, fun o ho => ?_⟩
  · have h1 : ib₁ + o ≠ nb₁ + off := by rcases hd₁ with h | h <;> omega
    have h2 : ib₂ + o ≠ nb₂ + off := by rcases hd₂ with h | h <;> omega
    update_simp
    exact hm.item o ho
  · by_cases h : o = off
    · subst h
      update_simp
    · update_simp
      exact hm.node o ho

/-- Four-state pool relation: `(s₁, s₂)` agree on both pools while tight canonical states
`sA` (nodes above items) and `sB` (items above nodes) enforce pool bounds via `ValidHistory`. -/
private structure PoolRel (M N ib₁ nb₁ ib₂ nb₂ : ℕ) (s₁ s₂ sA sB : Memory.State) : Prop where
  disj₁ : ib₁ + 3 * (M + 1) ≤ nb₁ ∨ nb₁ + 12 * (N + 1) ≤ ib₁
  disj₂ : ib₂ + 3 * (M + 1) ≤ nb₂ ∨ nb₂ + 12 * (N + 1) ≤ ib₂
  frA : sA.frontier = 3 * (M + 1) + 12 * (N + 1)
  frB : sB.frontier = 12 * (N + 1) + 3 * (M + 1)
  m12 : PoolMatch M N ib₁ nb₁ ib₂ nb₂ s₁.mem s₂.mem
  m1A : PoolMatch M N ib₁ nb₁ 0 (3 * (M + 1)) s₁.mem sA.mem
  m1B : PoolMatch M N ib₁ nb₁ (12 * (N + 1)) 0 s₁.mem sB.mem

private def PoolSimOn {α : Type} (w M N ib₁ nb₁ ib₂ nb₂ : ℕ)
    (p₁ p₂ pA pB : Memory.Prog α) (s₁ s₂ sA sB : Memory.State) : Prop :=
  PoolRel M N ib₁ nb₁ ib₂ nb₂ s₁ s₂ sA sB →
  (Memory.spec w).ValidHistory sA ((Memory.spec w).clientHistory sA pA) →
  (Memory.spec w).ValidHistory sB ((Memory.spec w).clientHistory sB pB) →
  (Memory.spec 0).clientResult s₁ p₁ = (Memory.spec 0).clientResult s₂ p₂ ∧
  (Memory.spec 0).clientResult s₁ p₁ = (Memory.spec 0).clientResult sA pA ∧
  (Memory.spec 0).clientResult s₁ p₁ = (Memory.spec 0).clientResult sB pB ∧
  PoolRel M N ib₁ nb₁ ib₂ nb₂
    ((Memory.spec 0).clientState s₁ p₁) ((Memory.spec 0).clientState s₂ p₂)
    ((Memory.spec 0).clientState sA pA) ((Memory.spec 0).clientState sB pB)

private theorem PoolSimOn.pure {α : Type} {a : α} {s₁ s₂ sA sB : Memory.State} :
    PoolSimOn w M N ib₁ nb₁ ib₂ nb₂ (Pure.pure a) (Pure.pure a) (Pure.pure a) (Pure.pure a)
      s₁ s₂ sA sB :=
  fun hrel _ _ => ⟨rfl, rfl, rfl, hrel⟩

private theorem PoolSimOn.readItem {off : ℕ} {s₁ s₂ sA sB : Memory.State} :
    PoolSimOn w M N ib₁ nb₁ ib₂ nb₂ (Memory.read (ib₁ + off)) (Memory.read (ib₂ + off))
      (Memory.read (0 + off)) (Memory.read (12 * (N + 1) + off)) s₁ s₂ sA sB := by
  intro hrel _ hvB
  have hlt : 12 * (N + 1) + off < sB.frontier := by
    simpa [Memory.read, StateTransitionSpec.clientHistory, StateTransitionSpec.runClient_lift,
      StateTransitionSpec.validHistory_cons, Memory.valid] using hvB
  have hfrB := hrel.frB
  have hoff : off < 3 * (M + 1) := by omega
  exact ⟨hrel.m12.item off hoff, hrel.m1A.item off hoff, hrel.m1B.item off hoff, hrel⟩

private theorem validHistory_write_lt {w a v : ℕ} {s : Memory.State}
    (hv : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (Memory.write a v))) :
    a < s.frontier :=
  (by simpa [Memory.write, StateTransitionSpec.clientHistory, StateTransitionSpec.runClient_lift,
    StateTransitionSpec.validHistory_cons, Memory.valid] using hv :
    a < s.frontier ∧ Fits w v).1

private theorem PoolSimOn.writeItem {off v : ℕ} {s₁ s₂ sA sB : Memory.State} :
    PoolSimOn w M N ib₁ nb₁ ib₂ nb₂ (Memory.write (ib₁ + off) v) (Memory.write (ib₂ + off) v)
      (Memory.write (0 + off) v) (Memory.write (12 * (N + 1) + off) v) s₁ s₂ sA sB := by
  intro hrel _ hvB
  have hoff : off < 3 * (M + 1) := by
    have ⟨_, _⟩ : _ ∧ _ := ⟨validHistory_write_lt hvB, hrel.frB⟩
    omega
  exact ⟨rfl, rfl, rfl, hrel.disj₁, hrel.disj₂, hrel.frA, hrel.frB,
    hrel.m12.writeItem hrel.disj₁ hrel.disj₂ hoff,
    hrel.m1A.writeItem hrel.disj₁ (.inl (by omega)) hoff,
    hrel.m1B.writeItem hrel.disj₁ (.inr (by omega)) hoff⟩

private theorem PoolSimOn.readNode {off : ℕ} {s₁ s₂ sA sB : Memory.State} :
    PoolSimOn w M N ib₁ nb₁ ib₂ nb₂ (Memory.read (nb₁ + off)) (Memory.read (nb₂ + off))
      (Memory.read (3 * (M + 1) + off)) (Memory.read (0 + off)) s₁ s₂ sA sB := by
  intro hrel hvA _
  have hlt : 3 * (M + 1) + off < sA.frontier := by
    simpa [Memory.read, StateTransitionSpec.clientHistory, StateTransitionSpec.runClient_lift,
      StateTransitionSpec.validHistory_cons, Memory.valid] using hvA
  have hfrA := hrel.frA
  have hoff : off < 12 * (N + 1) := by omega
  exact ⟨hrel.m12.node off hoff, hrel.m1A.node off hoff, hrel.m1B.node off hoff, hrel⟩

private theorem PoolSimOn.writeNode {off v : ℕ} {s₁ s₂ sA sB : Memory.State} :
    PoolSimOn w M N ib₁ nb₁ ib₂ nb₂ (Memory.write (nb₁ + off) v) (Memory.write (nb₂ + off) v)
      (Memory.write (3 * (M + 1) + off) v) (Memory.write (0 + off) v) s₁ s₂ sA sB := by
  intro hrel hvA _
  have hoff : off < 12 * (N + 1) := by
    have ⟨_, _⟩ : _ ∧ _ := ⟨validHistory_write_lt hvA, hrel.frA⟩
    omega
  exact ⟨rfl, rfl, rfl, hrel.disj₁, hrel.disj₂, hrel.frA, hrel.frB,
    hrel.m12.writeNode hrel.disj₁ hrel.disj₂ hoff,
    hrel.m1A.writeNode hrel.disj₁ (.inl (by omega)) hoff,
    hrel.m1B.writeNode hrel.disj₁ (.inr (by omega)) hoff⟩

private theorem PoolSimOn.bind {α β : Type}
    {p₁ p₂ pA pB : Memory.Prog α} {q₁ q₂ qA qB : α → Memory.Prog β}
    {s₁ s₂ sA sB : Memory.State}
    (hp : PoolSimOn w M N ib₁ nb₁ ib₂ nb₂ p₁ p₂ pA pB s₁ s₂ sA sB)
    (hq : ∀ a, a = (Memory.spec 0).clientResult sA pA →
      PoolSimOn w M N ib₁ nb₁ ib₂ nb₂ (q₁ a) (q₂ a) (qA a) (qB a)
        ((Memory.spec 0).clientState s₁ p₁) ((Memory.spec 0).clientState s₂ p₂)
        ((Memory.spec 0).clientState sA pA) ((Memory.spec 0).clientState sB pB)) :
    PoolSimOn w M N ib₁ nb₁ ib₂ nb₂ (p₁ >>= q₁) (p₂ >>= q₂) (pA >>= qA) (pB >>= qB)
      s₁ s₂ sA sB := by
  intro hrel hvA hvB
  obtain ⟨hvAp, hvAq⟩ := (validHistory_bind w pA qA sA).mp hvA
  obtain ⟨hvBp, hvBq⟩ := (validHistory_bind w pB qB sB).mp hvB
  rw [clientResult_width w, clientState_width w] at hvAq hvBq
  obtain ⟨hr12, hr1A, hr1B, hrel'⟩ := hp hrel hvAp hvBp
  rw [← hr1B, hr1A] at hvBq
  simpa only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
    ← hr12, hr1A, ← hr1B] using hq _ rfl hrel' hvAq hvBq

private theorem PoolSimOn.ite {α : Type} (c : Prop) [Decidable c]
    {p₁ p₂ pA pB q₁ q₂ qA qB : Memory.Prog α} {s₁ s₂ sA sB : Memory.State}
    (ht : c → PoolSimOn w M N ib₁ nb₁ ib₂ nb₂ p₁ p₂ pA pB s₁ s₂ sA sB)
    (hf : ¬c → PoolSimOn w M N ib₁ nb₁ ib₂ nb₂ q₁ q₂ qA qB s₁ s₂ sA sB) :
    PoolSimOn w M N ib₁ nb₁ ib₂ nb₂ (if c then p₁ else q₁) (if c then p₂ else q₂)
      (if c then pA else qA) (if c then pB else qB) s₁ s₂ sA sB := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact ht hc
  · exact hf hc

private theorem PoolSimOn.whileLoop {δ σ : Type} (guard : σ → Prop) [∀ a, Decidable (guard a)]
    {body₁ body₂ bodyA bodyB : δ × σ → Memory.Prog σ} {safeA : ℕ → δ × σ → Memory.State → Prop}
    {d₁ d₂ dA dB : δ} {f₁ f₂ : ℕ} {a : σ} {s₁ s₂ sA sB : Memory.State} (hf : f₁ ≤ f₂)
    (hsafe : whileSafe (fun _ => guard) bodyA safeA w dA f₁ a sA)
    (hbody : ∀ x t₁ t₂ tA tB, guard x → safeA w (dA, x) tA →
      PoolSimOn w M N ib₁ nb₁ ib₂ nb₂
        (body₁ (d₁, x)) (body₂ (d₂, x)) (bodyA (dA, x)) (bodyB (dB, x)) t₁ t₂ tA tB) :
    PoolSimOn w M N ib₁ nb₁ ib₂ nb₂
      (boundedWhile (fun _ => guard) body₁ d₁ f₁ a)
      (boundedWhile (fun _ => guard) body₂ d₂ f₂ a)
      (boundedWhile (fun _ => guard) bodyA dA f₁ a)
      (boundedWhile (fun _ => guard) bodyB dB f₁ a) s₁ s₂ sA sB := by
  induction f₁ generalizing f₂ a s₁ s₂ sA sB with
  | zero =>
    have hng : ¬ guard a := hsafe
    rw [boundedWhile_of_not _ _ d₁ 0 a hng, boundedWhile_of_not _ _ d₂ f₂ a hng,
      boundedWhile_of_not _ _ dA 0 a hng, boundedWhile_of_not _ _ dB 0 a hng]
    exact PoolSimOn.pure
  | succ f₁ ih =>
    by_cases hg : guard a
    · obtain ⟨f₂', rfl⟩ : ∃ f₂', f₂ = f₂' + 1 := ⟨f₂ - 1, by omega⟩
      simp only [boundedWhile, hg, ↓reduceIte]
      simp only [whileSafe, hg, ↓reduceIte] at hsafe
      exact PoolSimOn.bind (hbody a s₁ s₂ sA sB hg hsafe.1) fun a' ha' =>
        ha' ▸ ih (by omega) hsafe.2
    · rw [boundedWhile_of_not _ _ d₁ (f₁ + 1) a hg, boundedWhile_of_not _ _ d₂ f₂ a hg,
        boundedWhile_of_not _ _ dA (f₁ + 1) a hg, boundedWhile_of_not _ _ dB (f₁ + 1) a hg]
      exact PoolSimOn.pure

local macro "pool_sim_step" : tactic => `(tactic|
  first
  | exact PoolSimOn.pure
  | exact PoolSimOn.readItem
  | exact PoolSimOn.writeItem
  | exact PoolSimOn.readNode
  | exact PoolSimOn.writeNode
  | refine PoolSimOn.bind ?_ fun _ _ => ?_
  | refine PoolSimOn.ite _ (fun _ => ?_) (fun _ => ?_))

private theorem poolSim_defillStep {cur : ℕ} {s₁ s₂ sA sB : Memory.State} :
    PoolSimOn w M N ib₁ nb₁ ib₂ nb₂
      (defillStep ![ib₁, nb₁, cur]) (defillStep ![ib₂, nb₂, cur])
      (defillStep ![0, 3 * (M + 1), cur]) (defillStep ![12 * (N + 1), 0, cur]) s₁ s₂ sA sB := by
  simp +decide only [defillStep, defillPickChild, defillSplice, defillFinish,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [Nat.add_assoc]
  repeat pool_sim_step

private theorem poolSim_defill {rootIdx f₁ f₂ : ℕ} {s₁ s₂ sA sB : Memory.State} (hf : f₁ ≤ f₂)
    (hsafe : defillSafe w ![0, 3 * (M + 1), rootIdx, f₁] sA) :
    PoolSimOn w M N ib₁ nb₁ ib₂ nb₂
      (defill ![ib₁, nb₁, rootIdx, f₁]) (defill ![ib₂, nb₂, rootIdx, f₂])
      (defill ![0, 3 * (M + 1), rootIdx, f₁]) (defill ![12 * (N + 1), 0, rootIdx, f₁])
      s₁ s₂ sA sB := by
  simp +decide only [defill_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [Nat.add_assoc]
  refine PoolSimOn.bind PoolSimOn.writeNode fun _ _ => PoolSimOn.bind ?_ fun _ _ => PoolSimOn.pure
  have hw := ((defillSafe_iff ..).mp hsafe).2
  change whileSafe _ _ _ _ _ _ _ ⟨Function.update sA.mem (3 * (M + 1) + (12 * rootIdx + 8)) 0,
    sA.frontier⟩ at hw
  exact PoolSimOn.whileLoop (fun cur => cur ≠ 0) hf hw fun _ _ _ _ _ _ _ => poolSim_defillStep

private theorem poolSim_updateSuffixMinUp {startIdx f₁ f₂ : ℕ} {s₁ s₂ sA sB : Memory.State}
    (hf : f₁ ≤ f₂) (hsafe : updateSuffixMinSafe w ![3 * (M + 1), startIdx, f₁] sA) :
    PoolSimOn w M N ib₁ nb₁ ib₂ nb₂
      (updateSuffixMinUp ![nb₁, startIdx, f₁]) (updateSuffixMinUp ![nb₂, startIdx, f₂])
      (updateSuffixMinUp ![3 * (M + 1), startIdx, f₁]) (updateSuffixMinUp ![0, startIdx, f₁])
      s₁ s₂ sA sB := by
  simp +decide only [updateSuffixMinUp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine PoolSimOn.bind ?_ fun _ _ => PoolSimOn.pure
  refine PoolSimOn.whileLoop (fun cur => cur ≠ 0) hf hsafe.2 fun _ _ _ _ _ _ _ => ?_
  simp +decide only [updateSuffixMinStep, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [Nat.add_assoc]
  repeat pool_sim_step

private theorem poolSim_combineStep {rt f₁ f₂ : ℕ} {a : ℕ × ℕ × ℕ × ℕ}
    {s₁ s₂ sA sB : Memory.State} (hf : f₁ ≤ f₂)
    (hsafe : combineStepSafe w ((0, 3 * (M + 1), rt, f₁), a) sA) :
    PoolSimOn w M N ib₁ nb₁ ib₂ nb₂
      (combineStep ((ib₁, nb₁, rt, f₁), a)) (combineStep ((ib₂, nb₂, rt, f₂), a))
      (combineStep ((0, 3 * (M + 1), rt, f₁), a)) (combineStep ((12 * (N + 1), 0, rt, f₁), a))
      s₁ s₂ sA sB := by
  simp only [combineStep, combineItemBase, combineNodeBase, combineRankThreshold, combineFuel,
    combineZ, combineFirstRoot, combineNodeCount, Nat.add_assoc]
  refine PoolSimOn.bind PoolSimOn.readNode fun zRank hzRank => PoolSimOn.ite _
    (fun _ => PoolSimOn.pure) fun hfr => PoolSimOn.bind PoolSimOn.readNode fun yRank hyRank =>
      PoolSimOn.ite _ (fun _ => PoolSimOn.pure) fun hneq => PoolSimOn.bind ?_ fun _ _ =>
        PoolSimOn.pure
  have hco := hsafe.2 hfr (show sA.mem (3 * (M + 1) + 12 * a.2.1 + 1) =
      sA.mem (3 * (M + 1) + 12 * a.1 + 1) by
    simpa only [clientResult_read, clientState_read, Nat.add_assoc] using
      hyRank.symm.trans ((Classical.not_not.mp hneq).trans hzRank))
  simp +decide only [combineOne, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine PoolSimOn.bind ?_ fun _ _ => PoolSimOn.bind (poolSim_defill hf hco.2.2.2)
    fun _ _ => PoolSimOn.pure
  simp +decide only [combinePreInit, combinePopFront, combineInitParent, combineWriteParent,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [Nat.add_assoc]
  repeat pool_sim_step

private def shInsertCore (ib nb fr ic nc rt val origKey f : ℕ) : Memory.Prog (ℕ × ℕ × ℕ × ℕ) := do
  shInsertInit ![ib, nb, ic + 1, nc + 1, val, origKey]
  let st ← boundedWhile (fun (_ : ℕ × ℕ × ℕ × ℕ) (a : ℕ × ℕ × ℕ × ℕ) => combineStateCont a ≠ 0)
    combineStep (ib, nb, rt, f) f (nc + 1, fr, nc + 1, 1)
  shInsertLinkRoot ![nb, st.1, combineStateFirstRoot st]
  pure st

private theorem poolSim_shInsert {fr ic nc rt val origKey f₁ f₂ : ℕ}
    {s₁ s₂ sA sB : Memory.State} (hf : f₁ ≤ f₂) (hrel : PoolRel M N ib₁ nb₁ ib₂ nb₂ s₁ s₂ sA sB)
    (hsafeA : shInsertSafe w (⟨0, 3 * (M + 1), fr, ic, nc, rt⟩, val, origKey, f₁) sA)
    (hvA : (Memory.spec w).ValidHistory sA ((Memory.spec w).clientHistory sA
      (shInsert (⟨0, 3 * (M + 1), fr, ic, nc, rt⟩, val, origKey, f₁))))
    (hvB : (Memory.spec w).ValidHistory sB ((Memory.spec w).clientHistory sB
      (shInsert (⟨12 * (N + 1), 0, fr, ic, nc, rt⟩, val, origKey, f₁)))) :
    let r₁ := (Memory.spec 0).clientResult s₁
      (shInsert (⟨ib₁, nb₁, fr, ic, nc, rt⟩, val, origKey, f₁))
    let r₂ := (Memory.spec 0).clientResult s₂
      (shInsert (⟨ib₂, nb₂, fr, ic, nc, rt⟩, val, origKey, f₂))
    r₁.firstRoot = r₂.firstRoot ∧ r₁.itemCount = r₂.itemCount ∧
    r₁.nodeCount = r₂.nodeCount ∧ r₁.rankThreshold = r₂.rankThreshold ∧
    PoolMatch M N ib₁ nb₁ ib₂ nb₂
      ((Memory.spec 0).clientState s₁
        (shInsert (⟨ib₁, nb₁, fr, ic, nc, rt⟩, val, origKey, f₁))).mem
      ((Memory.spec 0).clientState s₂
        (shInsert (⟨ib₂, nb₂, fr, ic, nc, rt⟩, val, origKey, f₂))).mem := by
  have hsh (ib nb f : ℕ) : shInsert (⟨ib, nb, fr, ic, nc, rt⟩, val, origKey, f) =
      shInsertCore ib nb fr ic nc rt val origKey f >>= fun st =>
        pure ⟨ib, nb, st.1, ic + 1, combineStateNodeCount st, rt⟩ := by
    simp only [shInsert_eq, shInsertCore, bind_assoc, pure_bind]
  rw [hsh] at hvA hvB
  have hsim : PoolSimOn w M N ib₁ nb₁ ib₂ nb₂
      (shInsertCore ib₁ nb₁ fr ic nc rt val origKey f₁)
      (shInsertCore ib₂ nb₂ fr ic nc rt val origKey f₂)
      (shInsertCore 0 (3 * (M + 1)) fr ic nc rt val origKey f₁)
      (shInsertCore (12 * (N + 1)) 0 fr ic nc rt val origKey f₁) s₁ s₂ sA sB := by
    refine PoolSimOn.bind ?_ fun _ _ => PoolSimOn.bind
      (PoolSimOn.whileLoop (fun a => combineStateCont a ≠ 0) hf
        ((shInsertSafe_iff ..).mp hsafeA).2.2.2 fun _ _ _ _ _ _ hs => poolSim_combineStep hf hs)
      fun _ _ => PoolSimOn.bind ?_ fun _ _ => PoolSimOn.pure
    · simp +decide only [shInsertInit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [Nat.add_assoc]
      repeat pool_sim_step
    · simp +decide only [shInsertLinkRoot, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      simp only [Nat.add_assoc]
      repeat pool_sim_step
  obtain ⟨hr12, _, _, hrel'⟩ :=
    hsim hrel ((validHistory_bind w _ _ sA).mp hvA).1 ((validHistory_bind w _ _ sB).mp hvB).1
  simpa only [hsh, StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
    StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure, hr12,
    true_and] using hrel'.m12

private theorem poolSim_extractFixup {fr x f₁ f₂ : ℕ} {s₁ s₂ sA sB : Memory.State} (hf : f₁ ≤ f₂)
    (hsafe : extractFixupSafe w ![0, 3 * (M + 1), fr, x, f₁] sA) :
    PoolSimOn w M N ib₁ nb₁ ib₂ nb₂
      (extractFixup ![ib₁, nb₁, fr, x, f₁]) (extractFixup ![ib₂, nb₂, fr, x, f₂])
      (extractFixup ![0, 3 * (M + 1), fr, x, f₁]) (extractFixup ![12 * (N + 1), 0, fr, x, f₁])
      s₁ s₂ sA sB := by
  simp +decide only [extractFixupSafe, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hsafe
  simp +decide only [extractFixup, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [Nat.add_assoc]
  refine PoolSimOn.bind PoolSimOn.readNode fun xl hxl =>
    PoolSimOn.bind PoolSimOn.readNode fun xr hxr =>
    PoolSimOn.bind PoolSimOn.readNode fun xSz hxSz =>
    PoolSimOn.bind PoolSimOn.readNode fun xTgt hxTgt =>
    PoolSimOn.ite _ (fun hleaf => PoolSimOn.ite _ (fun hsz0 => ?_) fun _ => PoolSimOn.pure)
      fun hnl => PoolSimOn.ite _ (fun hlt => ?_) fun _ => PoolSimOn.pure
  · have hul := hsafe.2.2.1
      ⟨by simpa only [clientResult_read, clientState_read, Nat.add_assoc] using
          hxl.symm.trans hleaf.1,
       by simpa only [clientResult_read, clientState_read, Nat.add_assoc] using
          hxr.symm.trans hleaf.2⟩
      (by simpa only [clientResult_read, clientState_read, Nat.add_assoc] using
        hxSz.symm.trans hsz0)
    simp +decide only [extractUnlinkLeaf, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine PoolSimOn.bind ?_ fun res hres =>
      PoolSimOn.bind (hres ▸ poolSim_updateSuffixMinUp hf hul.2) fun _ _ => PoolSimOn.pure
    simp +decide only [unlinkLinks, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [Nat.add_assoc]
    repeat pool_sim_step
  · have hnlA : ¬ (sA.mem (3 * (M + 1) + 12 * x + 6) = 0 ∧
        sA.mem (3 * (M + 1) + 12 * x + 7) = 0) := by
      have h6 : xl = sA.mem (3 * (M + 1) + 12 * x + 6) := by
        simpa only [clientResult_read, clientState_read, Nat.add_assoc] using hxl
      have h7 : xr = sA.mem (3 * (M + 1) + 12 * x + 7) := by
        simpa only [clientResult_read, clientState_read, Nat.add_assoc] using hxr
      rw [← h6, ← h7]
      exact hnl
    have hltA : sA.mem (3 * (M + 1) + 12 * x + 3) + sA.mem (3 * (M + 1) + 12 * x + 3) <
        sA.mem (3 * (M + 1) + 12 * x + 2) := by
      have h3 : xSz = sA.mem (3 * (M + 1) + 12 * x + 3) := by
        simpa only [clientResult_read, clientState_read, Nat.add_assoc] using hxSz
      have h2 : xTgt = sA.mem (3 * (M + 1) + 12 * x + 2) := by
        simpa only [clientResult_read, clientState_read, Nat.add_assoc] using hxTgt
      rw [← h3, ← h2]
      exact hlt
    have ⟨hdf, hup⟩ := hsafe.2.2.2 hnlA hltA
    have hdf' : defillSafe w ![0, 3 * (M + 1), x, f₁]
        ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState
            ((Memory.spec 0).clientState
              ((Memory.spec 0).clientState sA (Memory.read (3 * (M + 1) + (12 * x + 6))))
              (Memory.read (3 * (M + 1) + (12 * x + 7))))
            (Memory.read (3 * (M + 1) + (12 * x + 3))))
          (Memory.read (3 * (M + 1) + (12 * x + 2)))) := by
      simpa only [clientState_read] using hdf
    exact PoolSimOn.bind (poolSim_defill hf hdf') fun _ _ =>
      PoolSimOn.bind (poolSim_updateSuffixMinUp hf (by simpa only [clientState_read] using hup))
        fun _ _ => PoolSimOn.pure

private def shExtractCore (ib nb fr f : ℕ) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let x ← Memory.read (nb + 12 * fr + 11)
  let popped ← extractPopItem ![ib, nb, x]
  let nf ← extractFixup ![ib, nb, fr, x, f]
  pure (nf, popped.1, popped.2)

private theorem poolSim_shExtractMin {fr ic nc rt f₁ f₂ : ℕ} {s₁ s₂ sA sB : Memory.State}
    (hf : f₁ ≤ f₂) (hrel : PoolRel M N ib₁ nb₁ ib₂ nb₂ s₁ s₂ sA sB)
    (hsafeA : shExtractMinSafe w (⟨0, 3 * (M + 1), fr, ic, nc, rt⟩, f₁) sA)
    (hvA : (Memory.spec w).ValidHistory sA ((Memory.spec w).clientHistory sA
      (shExtractMin (⟨0, 3 * (M + 1), fr, ic, nc, rt⟩, f₁))))
    (hvB : (Memory.spec w).ValidHistory sB ((Memory.spec w).clientHistory sB
      (shExtractMin (⟨12 * (N + 1), 0, fr, ic, nc, rt⟩, f₁)))) :
    let r₁ := (Memory.spec 0).clientResult s₁ (shExtractMin (⟨ib₁, nb₁, fr, ic, nc, rt⟩, f₁))
    let r₂ := (Memory.spec 0).clientResult s₂ (shExtractMin (⟨ib₂, nb₂, fr, ic, nc, rt⟩, f₂))
    r₁.found = r₂.found ∧ r₁.val = r₂.val ∧ r₁.key = r₂.key ∧
    r₁.handle.firstRoot = r₂.handle.firstRoot ∧ r₁.handle.itemCount = r₂.handle.itemCount ∧
    r₁.handle.nodeCount = r₂.handle.nodeCount ∧ r₁.handle.rankThreshold = r₂.handle.rankThreshold ∧
    PoolMatch M N ib₁ nb₁ ib₂ nb₂
      ((Memory.spec 0).clientState s₁ (shExtractMin (⟨ib₁, nb₁, fr, ic, nc, rt⟩, f₁))).mem
      ((Memory.spec 0).clientState s₂ (shExtractMin (⟨ib₂, nb₂, fr, ic, nc, rt⟩, f₂))).mem := by
  by_cases h0 : fr = 0
  · simpa only [shExtractMin_eq, h0, ↓reduceIte, StateTransitionSpec.clientResult_pure,
      StateTransitionSpec.clientState_pure, true_and] using hrel.m12
  · have hsh (ib nb f : ℕ) : shExtractMin (⟨ib, nb, fr, ic, nc, rt⟩, f) =
        shExtractCore ib nb fr f >>= fun r =>
          pure ⟨⟨ib, nb, r.1, ic, nc, rt⟩, 1, r.2.1, r.2.2⟩ := by
      simp only [shExtractMin_eq, h0, ↓reduceIte, shExtractCore, bind_assoc, pure_bind]
    rw [hsh] at hvA hvB
    have hsim : PoolSimOn w M N ib₁ nb₁ ib₂ nb₂
        (shExtractCore ib₁ nb₁ fr f₁) (shExtractCore ib₂ nb₂ fr f₂)
        (shExtractCore 0 (3 * (M + 1)) fr f₁)
        (shExtractCore (12 * (N + 1)) 0 fr f₁) s₁ s₂ sA sB := by
      simp only [shExtractCore, Nat.add_assoc]
      refine PoolSimOn.bind PoolSimOn.readNode fun x hx => PoolSimOn.bind ?_ fun _ _ =>
        PoolSimOn.bind ?_ fun _ _ => PoolSimOn.pure
      · simp +decide only [extractPopItem, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        simp only [Nat.add_assoc]
        repeat pool_sim_step
      · have hx' : x = sA.mem (3 * (M + 1) + 12 * fr + 11) := by
          simpa only [clientResult_read, Nat.add_assoc] using hx
        rw [hx']
        simpa only [clientState_read] using
          poolSim_extractFixup hf (((shExtractMinSafe_iff ..).mp hsafeA).2 h0).2
    obtain ⟨hr12, _, _, hrel'⟩ :=
      hsim hrel ((validHistory_bind w _ _ sA).mp hvA).1 ((validHistory_bind w _ _ sB).mp hvB).1
    simpa only [hsh, StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure, hr12,
      true_and] using hrel'.m12

private theorem itemListRep_relocate {head tail : ℕ} {m₁ m₂ : ℕ → ℕ} {items : List SHItem}
    (hrng : ∀ it ∈ items, it.id ≤ M)
    (hm : ∀ off < 3 * (M + 1), m₁ (ib₁ + off) = m₂ (ib₂ + off))
    (hrep : ItemListRep ib₁ m₁ head tail items) :
    ItemListRep ib₂ m₂ head tail items := by
  induction items generalizing head with
  | nil => exact hrep
  | cons it rest ih =>
    have hit := hrng it List.mem_cons_self
    have h0 := (hm (3 * it.id) (by omega)).symm
    have h1 := (Nat.add_assoc ib₁ _ 1 ▸ Nat.add_assoc ib₂ _ 1 ▸ hm (3 * it.id + 1) (by omega)).symm
    have h2 := (Nat.add_assoc ib₁ _ 2 ▸ Nat.add_assoc ib₂ _ 2 ▸ hm (3 * it.id + 2) (by omega)).symm
    cases rest with
    | nil =>
      rcases hrep with ⟨hh, ht, hid, r0, r1, r2⟩
      exact ⟨hh, ht, hid, h0.trans r0, h1.trans r1, h2.trans r2⟩
    | cons it2 rest2 =>
      rcases hrep with ⟨hh, hid, r0, r1, r2, htail⟩
      exact ⟨hh, hid, h0.trans r0, h1.trans r1, h2.trans r2,
        ih (fun x hx => hrng x (List.mem_cons_of_mem _ hx)) htail⟩

private theorem treeMemRep_relocate {rt : ℕ} {m₁ m₂ : ℕ → ℕ} {t : SHTree}
    (hnrng : ∀ id ∈ t.nodeIds, id ≤ N) (hirng : ∀ it ∈ t.allItems, it.id ≤ M)
    (hm : PoolMatch M N ib₁ nb₁ ib₂ nb₂ m₁ m₂) (hrep : TreeMemRep rt ib₁ nb₁ m₁ t) :
    TreeMemRep rt ib₂ nb₂ m₂ t := by
  induction t using SHTree.ind with
  | node id r ck items l r' ihL ihR =>
    rcases hrep with ⟨hid, h0, h1, h2, h3, h45, h6, h7, hl, hr⟩
    have hid_le := hnrng id (by simp)
    have hn (j : ℕ) (hj : j < 12) : m₂ (nb₂ + 12 * id + j) = m₁ (nb₁ + 12 * id + j) := by
      simpa only [Nat.add_assoc] using (hm.node (12 * id + j) (by omega)).symm
    exact .node hid ((hm.node (12 * id) (by omega)).symm.trans h0)
      ((hn 1 (by decide)).trans h1) ((hn 2 (by decide)).trans h2) ((hn 3 (by decide)).trans h3)
      (by rw [hn 4 (by decide), hn 5 (by decide)]
          exact itemListRep_relocate (fun it hit => hirng it (by simp [hit])) hm.item h45)
      ((hn 6 (by decide)).trans h6) ((hn 7 (by decide)).trans h7)
      (fun c hc => ihL c hc (fun x hx => hnrng x (by simp [hc, hx]))
        (fun x hx => hirng x (by simp [hc, hx])) (hl c hc))
      (fun c hc => ihR c hc (fun x hx => hnrng x (by simp [hc, hx]))
        (fun x hx => hirng x (by simp [hc, hx])) (hr c hc))

private theorem rootListRep_relocate {prev : ℕ} {m₁ m₂ : ℕ → ℕ} {roots : List SHTree}
    (hrng : ∀ t ∈ roots, t.rootId ≤ N)
    (hm : ∀ off < 12 * (N + 1), m₁ (nb₁ + off) = m₂ (nb₂ + off))
    (hrep : RootListRep nb₁ m₁ prev roots) :
    RootListRep nb₂ m₂ prev roots := by
  induction roots generalizing prev with
  | nil => trivial
  | cons t rest ih =>
    rcases hrep with ⟨hrank, h9, h10, h11, hrest⟩
    have ht := hrng t List.mem_cons_self
    have hn (j : ℕ) (hj : j < 12) :
        m₂ (nb₂ + 12 * t.rootId + j) = m₁ (nb₁ + 12 * t.rootId + j) := by
      simpa only [Nat.add_assoc] using (hm (12 * t.rootId + j) (by omega)).symm
    exact ⟨hrank, (hn 9 (by decide)).trans h9, (hn 10 (by decide)).trans h10,
      (hn 11 (by decide)).trans h11, ih (fun u hu => hrng u (List.mem_cons_of_mem _ hu)) hrest⟩

private theorem SHInv.relocate {ib' nb' : ℕ} {h : SHHandle} {roots : List SHTree}
    {created : ℕ → ℕ} {s s' : Memory.State}
    (hinv : SHInv w 0 0 M N h roots created s) (hwf' : Memory.WellFormed w s')
    (hi_lt : ib' + 3 * (M + 1) ≤ s'.frontier) (hn_lt : nb' + 12 * (N + 1) ≤ s'.frontier)
    (hdisj : ib' + 3 * (M + 1) ≤ nb' ∨ nb' + 12 * (N + 1) ≤ ib')
    (hm : PoolMatch M N h.itemBase h.nodeBase ib' nb' s.mem s'.mem) :
    SHInv w 0 0 M N ⟨ib', nb', h.firstRoot, h.itemCount, h.nodeCount, h.rankThreshold⟩
      roots created s' := by
  refine ⟨hinv.fits16, hwf', hinv.ic_le, hinv.ic_max, hinv.nc_le, hinv.nc_max, hinv.pool_cap,
    hinv.nc_roots_le, hi_lt, hn_lt, hdisj, hinv.fits_fuel, hinv.nodeIds_nodup, hinv.nodeIds_range,
    hinv.itemIds_nodup, hinv.itemIds_range, fun idx h1 h2 hnot => ?_, hinv.trees_valid,
    fun t ht => treeMemRep_relocate
      (fun id hid => (hinv.nodeIds_range id (mem_forestNodeIds ht hid)).2.trans hinv.nc_max)
      (fun it hit => (hinv.itemIds_range it.id (mem_forestItemIds ht hit)).2.trans hinv.ic_max)
      hm (hinv.trees_mem t ht),
    rootListRep_relocate (fun t ht => (hinv.nodeIds_range t.rootId
      (mem_forestNodeIds ht t.rootId_mem_nodeIds)).2.trans hinv.nc_max) hm.node hinv.rootList,
    hinv.firstRoot_eq, hinv.created_zero, hinv.created_step, hinv.live_rank_le, hinv.rank_le⟩
  have hle : idx ≤ N := h2.trans hinv.nc_max
  have h4 : s'.mem (nb' + 12 * idx + 4) = s.mem (h.nodeBase + 12 * idx + 4) := by
    simpa only [Nat.add_assoc] using (hm.node (12 * idx + 4) (by omega)).symm
  exact h4.trans (hinv.dead_nodes_empty idx h1 h2 hnot)

private theorem shInv_canonicalRel {h : SHHandle} {roots : List SHTree}
    {created : ℕ → ℕ} {s₁ s₂ : Memory.State}
    (hinv : SHInv w 0 0 M N h roots created s₁)
    (hsz : 3 * (M + 1) + 12 * (N + 1) ≤ s₁.frontier)
    (hdisj₂ : ib₂ + 3 * (M + 1) ≤ nb₂ ∨ nb₂ + 12 * (N + 1) ≤ ib₂)
    (hm12 : PoolMatch M N h.itemBase h.nodeBase ib₂ nb₂ s₁.mem s₂.mem) :
    ∃ sA sB : Memory.State,
      SHInv w 0 0 M N ⟨0, 3 * (M + 1), h.firstRoot, h.itemCount, h.nodeCount, h.rankThreshold⟩
        roots created sA ∧
      SHInv w 0 0 M N ⟨12 * (N + 1), 0, h.firstRoot, h.itemCount, h.nodeCount, h.rankThreshold⟩
        roots created sB ∧
      PoolRel M N h.itemBase h.nodeBase ib₂ nb₂ s₁ s₂ sA sB := by
  let sA : Memory.State :=
    ⟨fun a => if a < 3 * (M + 1) then s₁.mem (h.itemBase + a)
      else if a < 3 * (M + 1) + 12 * (N + 1) then s₁.mem (h.nodeBase + (a - 3 * (M + 1)))
      else 0, 3 * (M + 1) + 12 * (N + 1)⟩
  let sB : Memory.State :=
    ⟨fun a => if a < 12 * (N + 1) then s₁.mem (h.nodeBase + a)
      else if a < 12 * (N + 1) + 3 * (M + 1) then s₁.mem (h.itemBase + (a - 12 * (N + 1)))
      else 0, 12 * (N + 1) + 3 * (M + 1)⟩
  have hmA : PoolMatch M N h.itemBase h.nodeBase 0 (3 * (M + 1)) s₁.mem sA.mem :=
    ⟨fun o ho => by simp only [sA, Nat.zero_add, ho, ↓reduceIte],
     fun o ho => by
       simp only [sA, show ¬ 3 * (M + 1) + o < 3 * (M + 1) by omega,
         show 3 * (M + 1) + o < 3 * (M + 1) + 12 * (N + 1) by omega, ↓reduceIte,
         Nat.add_sub_cancel_left]⟩
  have hmB : PoolMatch M N h.itemBase h.nodeBase (12 * (N + 1)) 0 s₁.mem sB.mem :=
    ⟨fun o ho => by
       simp only [sB, show ¬ 12 * (N + 1) + o < 12 * (N + 1) by omega,
         show 12 * (N + 1) + o < 12 * (N + 1) + 3 * (M + 1) by omega, ↓reduceIte,
         Nat.add_sub_cancel_left],
     fun o ho => by simp only [sB, Nat.zero_add, ho, ↓reduceIte]⟩
  have hwfA : Memory.WellFormed w sA :=
    ⟨hinv.wf.frontier_fits.of_le hsz, fun a => by
      dsimp only [sA]
      split_ifs <;> first | exact hinv.wf.mem_fits _ | exact fits_zero w⟩
  have hwfB : Memory.WellFormed w sB :=
    ⟨hinv.wf.frontier_fits.of_le (by
      dsimp only [sB]
      omega), fun a => by
      dsimp only [sB]
      split_ifs <;> first | exact hinv.wf.mem_fits _ | exact fits_zero w⟩
  exact ⟨sA, sB,
    hinv.relocate hwfA (by
      dsimp only [sA]
      omega) le_rfl (.inl (by omega)) hmA,
    hinv.relocate hwfB le_rfl (by
      dsimp only [sB]
      omega) (.inr (by omega)) hmB,
    ⟨hinv.pools_disj, hdisj₂, rfl, rfl, hm12, hmA, hmB⟩⟩

end PoolSim

private theorem readFrom_eq_of_extracts_prefix {w : ℕ} {I : SHBatchInput} {ib nb extBase k k' : ℕ}
    {g g' : SHBatchGhost} {st st' : SHBatchState} {s s' : Memory.State}
    (hI : SHBatchIterInv w I ib nb extBase k g st s)
    (hI' : SHBatchIterInv w I ib nb extBase k' g' st' s')
    (hpre : g.extracts <+: g'.extracts) {j : ℕ} (hj : j < st.extCount) :
    SHBatchExtract.readFrom s'.mem extBase j = SHBatchExtract.readFrom s.mem extBase j := by
  obtain ⟨tail, htail⟩ := hpre
  have hlen : g.extracts.length = st.extCount := by
    rw [← hI.exts_eq, List.length_map, List.length_range]
  have hj' : j < st'.extCount := by
    have hle : g.extracts.length ≤ g'.extracts.length := by
      rw [← htail, List.length_append]
      omega
    rw [← hI'.exts_eq, List.length_map, List.length_range, hlen] at hle
    omega
  have hget : g'.extracts[j]? = g.extracts[j]? := by
    rw [← htail, List.getElem?_append_left (hlen.symm ▸ hj)]
  rw [← hI'.exts_eq, ← hI.exts_eq] at hget
  simpa only [List.getElem?_map, List.getElem?_range, hj, hj', ↓reduceIte,
    Option.map_some, Option.some.injEq] using hget

private theorem shBatchStep_insert_eval {env : SHBatchEnv} {st : SHBatchState} {s : Memory.State}
    {v key : ℕ} (htag : s.mem (3 + 3 * st.opIdx) = 0)
    (hval : s.mem (3 + 3 * st.opIdx + 1) = v) (hkey : s.mem (3 + 3 * st.opIdx + 2) = key) :
    (Memory.spec 0).clientResult s (shBatchStep (env, st)) =
      ⟨st.opIdx + 1, st.extCount,
        (Memory.spec 0).clientResult s (shInsert (st.handle, v, key, env.fuel))⟩ ∧
    (Memory.spec 0).clientState s (shBatchStep (env, st)) =
      (Memory.spec 0).clientState s (shInsert (st.handle, v, key, env.fuel)) := by
  simp only [shBatchStep, StateTransitionSpec.clientResult_bind,
    StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_pure,
    StateTransitionSpec.clientState_pure, clientResult_read, clientState_read,
    htag, hval, hkey, ↓reduceIte, true_and]

private theorem shBatchStep_extract_eval {env : SHBatchEnv} {st : SHBatchState} {s : Memory.State}
    (htag : s.mem (3 + 3 * st.opIdx) ≠ 0) :
    let res := (Memory.spec 0).clientResult s (shExtractMin (st.handle, env.fuel))
    let sm := (Memory.spec 0).clientState s (shExtractMin (st.handle, env.fuel))
    (Memory.spec 0).clientResult s (shBatchStep (env, st)) =
      ⟨st.opIdx + 1, st.extCount + 1, res.handle⟩ ∧
    (Memory.spec 0).clientState s (shBatchStep (env, st)) =
      ⟨Function.update (Function.update (Function.update sm.mem (env.extBase + 3 * st.extCount)
        res.found) (env.extBase + 3 * st.extCount + 1) res.val)
        (env.extBase + 3 * st.extCount + 2) res.key, sm.frontier⟩ := by
  simp only [shBatchStep, StateTransitionSpec.clientResult_bind,
    StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_pure,
    StateTransitionSpec.clientState_pure, clientResult_read, clientState_read,
    clientState_write, htag, ↓reduceIte, true_and]

/-- Two batch-loop states stay synchronized over a common operation prefix: same `opIdx`,
`extCount`, relative handle fields, pool contents, and extraction outputs. -/
private structure SHPrefixSync (n₁ ib₁ nb₁ extBase₁ ib₂ nb₂ extBase₂ : ℕ)
    (st₁ st₂ : SHBatchState) (s₁ s₂ : Memory.State) : Prop where
  opIdx : st₁.opIdx = st₂.opIdx
  extCount : st₁.extCount = st₂.extCount
  firstRoot : st₁.handle.firstRoot = st₂.handle.firstRoot
  itemCount : st₁.handle.itemCount = st₂.handle.itemCount
  nodeCount : st₁.handle.nodeCount = st₂.handle.nodeCount
  rt : st₁.handle.rankThreshold = st₂.handle.rankThreshold
  pool : PoolMatch n₁ (2 * n₁) ib₁ nb₁ ib₂ nb₂ s₁.mem s₂.mem
  exts : ∀ j < st₁.extCount,
    SHBatchExtract.readFrom s₁.mem extBase₁ j = SHBatchExtract.readFrom s₂.mem extBase₂ j

private theorem SHPrefixSync.exts_of_prefix {w n₁ ib₁ nb₁ extBase₁ ib₂ nb₂ extBase₂ k k' : ℕ}
    {I₁ I₂ : SHBatchInput} {g₁ g₁' g₂ g₂' : SHBatchGhost}
    {st₁ st₁' st₂ st₂' : SHBatchState} {s₁ s₁' s₂ s₂' : Memory.State}
    (hI₁ : SHBatchIterInv w I₁ ib₁ nb₁ extBase₁ k g₁ st₁ s₁)
    (hI₁' : SHBatchIterInv w I₁ ib₁ nb₁ extBase₁ k' g₁' st₁' s₁')
    (hI₂ : SHBatchIterInv w I₂ ib₂ nb₂ extBase₂ k g₂ st₂ s₂)
    (hI₂' : SHBatchIterInv w I₂ ib₂ nb₂ extBase₂ k' g₂' st₂' s₂')
    (hp₁ : g₁.extracts <+: g₁'.extracts) (hp₂ : g₂.extracts <+: g₂'.extracts)
    (hsync : SHPrefixSync n₁ ib₁ nb₁ extBase₁ ib₂ nb₂ extBase₂ st₁ st₂ s₁ s₂)
    {j : ℕ} (hj : j < st₁.extCount) :
    SHBatchExtract.readFrom s₁'.mem extBase₁ j = SHBatchExtract.readFrom s₂'.mem extBase₂ j :=
  (readFrom_eq_of_extracts_prefix hI₁ hI₁' hp₁ hj).trans
    ((hsync.exts j hj).trans
      (readFrom_eq_of_extracts_prefix hI₂ hI₂' hp₂ (hsync.extCount ▸ hj)).symm)

private theorem shBatch_prefix_insert {w : ℕ} {I₁ I₂ : SHBatchInput}
    (hw₁ : Fits w I₁.wordBound) (hw₂ : Fits w I₂.wordBound)
    {ib₁ nb₁ extBase₁ ib₂ nb₂ extBase₂ k v key : ℕ} {g₁ g₂ : SHBatchGhost}
    {st₁ st₂ : SHBatchState} {s₁ s₂ sA sB : Memory.State}
    (hL₁ : SHBatchLayout I₁ ib₁ nb₁ extBase₁) (hL₂ : SHBatchLayout I₂ ib₂ nb₂ extBase₂)
    (hI₁ : SHBatchIterInv w I₁ ib₁ nb₁ extBase₁ k g₁ st₁ s₁)
    (hI₂ : SHBatchIterInv w I₂ ib₂ nb₂ extBase₂ k g₂ st₂ s₂)
    (hsync : SHPrefixSync I₁.ops.length ib₁ nb₁ extBase₁ ib₂ nb₂ extBase₂ st₁ st₂ s₁ s₂)
    (hk : k < I₁.ops.length) (hk₂ : k < I₂.ops.length)
    (hop : I₁.ops[k] = .insert v key) (hop₂ : I₂.ops[k] = .insert v key)
    (hfuel_le : shFuelBound I₁.rankThreshold I₁.ops.length ≤
      shFuelBound I₂.rankThreshold I₂.ops.length)
    (hinvA : SHInv w 0 0 I₁.ops.length (2 * I₁.ops.length)
      ⟨0, 3 * (I₁.ops.length + 1), st₁.handle.firstRoot, st₁.handle.itemCount,
        st₁.handle.nodeCount, st₁.handle.rankThreshold⟩ g₁.roots g₁.created sA)
    (hinvB : SHInv w 0 0 I₁.ops.length (2 * I₁.ops.length)
      ⟨12 * (2 * I₁.ops.length + 1), 0, st₁.handle.firstRoot, st₁.handle.itemCount,
        st₁.handle.nodeCount, st₁.handle.rankThreshold⟩ g₁.roots g₁.created sB)
    (hrel' : PoolRel I₁.ops.length (2 * I₁.ops.length) ib₁ nb₁ ib₂ nb₂ s₁ s₂ sA sB)
    (hst₁_h : st₁.handle = ⟨ib₁, nb₁, st₁.handle.firstRoot, st₁.handle.itemCount,
      st₁.handle.nodeCount, st₁.handle.rankThreshold⟩)
    (hst₂_h : st₂.handle = ⟨ib₂, nb₂, st₁.handle.firstRoot, st₁.handle.itemCount,
      st₁.handle.nodeCount, st₁.handle.rankThreshold⟩) :
    let env₁ : SHBatchEnv := ⟨shFuelBound I₁.rankThreshold I₁.ops.length, extBase₁⟩
    let env₂ : SHBatchEnv := ⟨shFuelBound I₂.rankThreshold I₂.ops.length, extBase₂⟩
    (∃ g₁', SHBatchIterInv w I₁ ib₁ nb₁ extBase₁ (k + 1) g₁'
      ((Memory.spec 0).clientResult s₁ (shBatchStep (env₁, st₁)))
      ((Memory.spec 0).clientState s₁ (shBatchStep (env₁, st₁)))) ∧
    (∃ g₂', SHBatchIterInv w I₂ ib₂ nb₂ extBase₂ (k + 1) g₂'
      ((Memory.spec 0).clientResult s₂ (shBatchStep (env₂, st₂)))
      ((Memory.spec 0).clientState s₂ (shBatchStep (env₂, st₂)))) ∧
    SHPrefixSync I₁.ops.length ib₁ nb₁ extBase₁ ib₂ nb₂ extBase₂
      ((Memory.spec 0).clientResult s₁ (shBatchStep (env₁, st₁)))
      ((Memory.spec 0).clientResult s₂ (shBatchStep (env₂, st₂)))
      ((Memory.spec 0).clientState s₁ (shBatchStep (env₁, st₁)))
      ((Memory.spec 0).clientState s₂ (shBatchStep (env₂, st₂))) := by
  intro env₁ env₂
  obtain ⟨-, -, -, -, -, -, hfuel_ge₁, hfuel_fit₁, hm₁⟩ := shBatch_op_setup I₁ hw₁ hL₁ hI₁ hk
  obtain ⟨-, -, -, -, -, -, -, -, hm₂⟩ := shBatch_op_setup I₂ hw₂ hL₂ hI₂ hk₂
  obtain ⟨_, _, g₁', hI₁', hpre₁, _⟩ := shBatch_insert_step I₁ hw₁ hL₁ hI₁ hk hop
  obtain ⟨_, _, g₂', hI₂', hpre₂, _⟩ := shBatch_insert_step I₂ hw₂ hL₂ hI₂ hk₂ hop₂
  obtain ⟨hv_le, hk_le⟩ := SHBatchInput.le_maxWord_of_mem (hop ▸ List.getElem_mem hk)
  dsimp only [SHBatchInput.wordBound] at hw₁
  have hcapA := hI₁.ic_cnt ▸
    List.countP_le_length.trans_lt ((List.length_take_le _ _).trans_lt hk)
  obtain ⟨hvA, hsafeA, _⟩ := shInsert_spec (val := v) (origKey := key) hinvA hcapA
    (by fits) (by fits) hfuel_ge₁ hfuel_fit₁
  obtain ⟨hvB, _⟩ := shInsert_spec (val := v) (origKey := key) hinvB hcapA
    (by fits) (by fits) hfuel_ge₁ hfuel_fit₁
  have hsim := poolSim_shInsert hfuel_le hrel' hsafeA hvA hvB
  have hs₁ := shBatchStep_insert_eval (env := env₁) (by simpa [hop] using hm₁ 0 (by decide))
    (by simpa [hop] using hm₁ 1 (by decide)) (by simpa [hop] using hm₁ 2 (by decide))
  have hs₂ := shBatchStep_insert_eval (env := env₂) (by simpa [hop₂] using hm₂ 0 (by decide))
    (by simpa [hop₂] using hm₂ 1 (by decide)) (by simpa [hop₂] using hm₂ 2 (by decide))
  refine ⟨⟨g₁', hI₁'⟩, ⟨g₂', hI₂'⟩, ?_⟩
  rw [← hst₁_h, ← hst₂_h] at hsim
  rw [hs₁.1, hs₂.1]
  exact ⟨congrArg (· + 1) hsync.opIdx, hsync.extCount, hsim.1, hsim.2.1, hsim.2.2.1,
    hsim.2.2.2.1, hs₁.2.symm ▸ hs₂.2.symm ▸ hsim.2.2.2.2,
    fun _ hj => hsync.exts_of_prefix hI₁ hI₁' hI₂ hI₂' hpre₁ hpre₂ hj⟩

private theorem shBatch_prefix_extract {w : ℕ} {I₁ I₂ : SHBatchInput}
    (hpre : I₁.ops <+: I₂.ops) (hw₁ : Fits w I₁.wordBound) (hw₂ : Fits w I₂.wordBound)
    {ib₁ nb₁ extBase₁ ib₂ nb₂ extBase₂ k : ℕ} {g₁ g₂ : SHBatchGhost}
    {st₁ st₂ : SHBatchState} {s₁ s₂ sA sB : Memory.State}
    (hL₁ : SHBatchLayout I₁ ib₁ nb₁ extBase₁) (hL₂ : SHBatchLayout I₂ ib₂ nb₂ extBase₂)
    (hI₁ : SHBatchIterInv w I₁ ib₁ nb₁ extBase₁ k g₁ st₁ s₁)
    (hI₂ : SHBatchIterInv w I₂ ib₂ nb₂ extBase₂ k g₂ st₂ s₂)
    (hsync : SHPrefixSync I₁.ops.length ib₁ nb₁ extBase₁ ib₂ nb₂ extBase₂ st₁ st₂ s₁ s₂)
    (hk : k < I₁.ops.length) (hk₂ : k < I₂.ops.length)
    (hop : I₁.ops[k] = .extractMin) (hop₂ : I₂.ops[k] = .extractMin)
    (hfuel_le : shFuelBound I₁.rankThreshold I₁.ops.length ≤
      shFuelBound I₂.rankThreshold I₂.ops.length)
    (hinvA : SHInv w 0 0 I₁.ops.length (2 * I₁.ops.length)
      ⟨0, 3 * (I₁.ops.length + 1), st₁.handle.firstRoot, st₁.handle.itemCount,
        st₁.handle.nodeCount, st₁.handle.rankThreshold⟩ g₁.roots g₁.created sA)
    (hinvB : SHInv w 0 0 I₁.ops.length (2 * I₁.ops.length)
      ⟨12 * (2 * I₁.ops.length + 1), 0, st₁.handle.firstRoot, st₁.handle.itemCount,
        st₁.handle.nodeCount, st₁.handle.rankThreshold⟩ g₁.roots g₁.created sB)
    (hrel' : PoolRel I₁.ops.length (2 * I₁.ops.length) ib₁ nb₁ ib₂ nb₂ s₁ s₂ sA sB)
    (hst₁_h : st₁.handle = ⟨ib₁, nb₁, st₁.handle.firstRoot, st₁.handle.itemCount,
      st₁.handle.nodeCount, st₁.handle.rankThreshold⟩)
    (hst₂_h : st₂.handle = ⟨ib₂, nb₂, st₁.handle.firstRoot, st₁.handle.itemCount,
      st₁.handle.nodeCount, st₁.handle.rankThreshold⟩) :
    let env₁ : SHBatchEnv := ⟨shFuelBound I₁.rankThreshold I₁.ops.length, extBase₁⟩
    let env₂ : SHBatchEnv := ⟨shFuelBound I₂.rankThreshold I₂.ops.length, extBase₂⟩
    (∃ g₁', SHBatchIterInv w I₁ ib₁ nb₁ extBase₁ (k + 1) g₁'
      ((Memory.spec 0).clientResult s₁ (shBatchStep (env₁, st₁)))
      ((Memory.spec 0).clientState s₁ (shBatchStep (env₁, st₁)))) ∧
    (∃ g₂', SHBatchIterInv w I₂ ib₂ nb₂ extBase₂ (k + 1) g₂'
      ((Memory.spec 0).clientResult s₂ (shBatchStep (env₂, st₂)))
      ((Memory.spec 0).clientState s₂ (shBatchStep (env₂, st₂)))) ∧
    SHPrefixSync I₁.ops.length ib₁ nb₁ extBase₁ ib₂ nb₂ extBase₂
      ((Memory.spec 0).clientResult s₁ (shBatchStep (env₁, st₁)))
      ((Memory.spec 0).clientResult s₂ (shBatchStep (env₂, st₂)))
      ((Memory.spec 0).clientState s₁ (shBatchStep (env₁, st₁)))
      ((Memory.spec 0).clientState s₂ (shBatchStep (env₂, st₂))) := by
  intro env₁ env₂
  obtain ⟨-, -, -, -, -, -, hfuel_ge₁, hfuel_fit₁, hm₁⟩ := shBatch_op_setup I₁ hw₁ hL₁ hI₁ hk
  obtain ⟨-, -, -, -, -, -, -, -, hm₂⟩ := shBatch_op_setup I₂ hw₂ hL₂ hI₂ hk₂
  obtain ⟨_, _, g₁', hI₁', hpre₁, _⟩ := shBatch_extract_step I₁ hw₁ hL₁ hI₁ hk hop
  obtain ⟨_, _, g₂', hI₂', hpre₂, _⟩ := shBatch_extract_step I₂ hw₂ hL₂ hI₂ hk₂ hop₂
  obtain ⟨hvA, hsafeA, _⟩ := shExtractMin_spec hinvA hfuel_ge₁ hfuel_fit₁
  obtain ⟨hvB, _⟩ := shExtractMin_spec hinvB hfuel_ge₁ hfuel_fit₁
  have hsim := poolSim_shExtractMin hfuel_le hrel' hsafeA hvA hvB
  have hs₁ := shBatchStep_extract_eval (env := env₁)
    ((by simpa [hop, SHOp.encode] using hm₁ 0 (by decide) : _ = 1) ▸ Nat.one_ne_zero)
  have hs₂ := shBatchStep_extract_eval (env := env₂)
    ((by simpa [hop₂, SHOp.encode] using hm₂ 0 (by decide) : _ = 1) ▸ Nat.one_ne_zero)
  refine ⟨⟨g₁', hI₁'⟩, ⟨g₂', hI₂'⟩, ?_⟩
  rw [← hst₁_h, ← hst₂_h] at hsim
  have hpool' : PoolMatch I₁.ops.length (2 * I₁.ops.length) ib₁ nb₁ ib₂ nb₂
      ((Memory.spec 0).clientState s₁ (shBatchStep (env₁, st₁))).mem
      ((Memory.spec 0).clientState s₂ (shBatchStep (env₂, st₂))).mem := by
    rw [hs₁.2, hs₂.2]
    have ⟨_, _, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ :=
      ⟨hL₁.item_ext, hL₁.node_ext, hL₂.item_ext, hL₂.node_ext, hpre.length_le⟩
    refine ⟨fun o ho => ?_, fun o ho => ?_⟩
    · dsimp only [env₁, env₂]
      update_simp
      exact hsim.2.2.2.2.2.2.2.item o ho
    · dsimp only [env₁, env₂]
      update_simp
      exact hsim.2.2.2.2.2.2.2.node o ho
  have hexts' : ∀ j < st₁.extCount + 1,
      SHBatchExtract.readFrom ((Memory.spec 0).clientState s₁ (shBatchStep (env₁, st₁))).mem
          extBase₁ j =
        SHBatchExtract.readFrom ((Memory.spec 0).clientState s₂ (shBatchStep (env₂, st₂))).mem
          extBase₂ j := fun j hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · exact hsync.exts_of_prefix hI₁ hI₁' hI₂ hI₂' hpre₁ hpre₂ hj'
    · rw [hs₁.2, hs₂.2, ← hsync.extCount]
      simp only [SHBatchExtract.readFrom, env₁, env₂]
      congr 1
      · update_simp
        exact hsim.1
      · update_simp
        exact hsim.2.1
      · update_simp
        exact hsim.2.2.1
  rw [hs₁.1, hs₂.1]
  exact ⟨congrArg (· + 1) hsync.opIdx, congrArg (· + 1) hsync.extCount,
    hsim.2.2.2.1, hsim.2.2.2.2.1, hsim.2.2.2.2.2.1, hsim.2.2.2.2.2.2.1, hpool', hexts'⟩

private theorem shBatch_prefix_step {w : ℕ} {I₁ I₂ : SHBatchInput}
    (hrt : I₁.rankThreshold = I₂.rankThreshold) (hpre : I₁.ops <+: I₂.ops)
    (hw₁ : Fits w I₁.wordBound) (hw₂ : Fits w I₂.wordBound)
    {ib₁ nb₁ extBase₁ ib₂ nb₂ extBase₂ k : ℕ} {g₁ g₂ : SHBatchGhost}
    {st₁ st₂ : SHBatchState} {s₁ s₂ : Memory.State}
    (hL₁ : SHBatchLayout I₁ ib₁ nb₁ extBase₁) (hL₂ : SHBatchLayout I₂ ib₂ nb₂ extBase₂)
    (hI₁ : SHBatchIterInv w I₁ ib₁ nb₁ extBase₁ k g₁ st₁ s₁)
    (hI₂ : SHBatchIterInv w I₂ ib₂ nb₂ extBase₂ k g₂ st₂ s₂)
    (hsync : SHPrefixSync I₁.ops.length ib₁ nb₁ extBase₁ ib₂ nb₂ extBase₂ st₁ st₂ s₁ s₂)
    (hk : k < I₁.ops.length) :
    let env₁ : SHBatchEnv := ⟨shFuelBound I₁.rankThreshold I₁.ops.length, extBase₁⟩
    let env₂ : SHBatchEnv := ⟨shFuelBound I₂.rankThreshold I₂.ops.length, extBase₂⟩
    (∃ g₁', SHBatchIterInv w I₁ ib₁ nb₁ extBase₁ (k + 1) g₁'
      ((Memory.spec 0).clientResult s₁ (shBatchStep (env₁, st₁)))
      ((Memory.spec 0).clientState s₁ (shBatchStep (env₁, st₁)))) ∧
    (∃ g₂', SHBatchIterInv w I₂ ib₂ nb₂ extBase₂ (k + 1) g₂'
      ((Memory.spec 0).clientResult s₂ (shBatchStep (env₂, st₂)))
      ((Memory.spec 0).clientState s₂ (shBatchStep (env₂, st₂)))) ∧
    SHPrefixSync I₁.ops.length ib₁ nb₁ extBase₁ ib₂ nb₂ extBase₂
      ((Memory.spec 0).clientResult s₁ (shBatchStep (env₁, st₁)))
      ((Memory.spec 0).clientResult s₂ (shBatchStep (env₂, st₂)))
      ((Memory.spec 0).clientState s₁ (shBatchStep (env₁, st₁)))
      ((Memory.spec 0).clientState s₂ (shBatchStep (env₂, st₂))) := by
  have hk₂ : k < I₂.ops.length := hk.trans_le hpre.length_le
  have hop_eq : I₂.ops[k] = I₁.ops[k] := by
    obtain ⟨_, htail⟩ := hpre
    have h1 := congrArg (fun l => l[k]?) htail
    rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem hk₂] at h1
    exact (Option.some.inj h1).symm
  have hfuel_le : shFuelBound I₁.rankThreshold I₁.ops.length ≤
      shFuelBound I₂.rankThreshold I₂.ops.length :=
    hrt ▸ Nat.mul_le_mul_left _ (Nat.add_le_add_right hpre.length_le 1)
  have hsz₁ : 3 * (I₁.ops.length + 1) + 12 * (2 * I₁.ops.length + 1) ≤ s₁.frontier := by
    have ⟨_, _, _⟩ : _ ∧ _ ∧ _ := ⟨hI₁.inv.item_pool_lt, hI₁.inv.node_pool_lt, hI₁.inv.pools_disj⟩
    omega
  have hdisj₂ : ib₂ + 3 * (I₁.ops.length + 1) ≤ nb₂ ∨ nb₂ + 12 * (2 * I₁.ops.length + 1) ≤ ib₂ := by
    have hle := hpre.length_le
    have hdj := hI₂.inv.pools_disj
    rw [hI₂.ib_eq, hI₂.nb_eq] at hdj
    rcases hdj with hd | hd
    · exact .inl (by omega)
    · exact .inr (by omega)
  obtain ⟨sA, sB, hinvA, hinvB, hrel⟩ := shInv_canonicalRel hI₁.inv hsz₁ hdisj₂
    (hI₁.ib_eq.symm ▸ hI₁.nb_eq.symm ▸ hsync.pool)
  have hrel' : PoolRel I₁.ops.length (2 * I₁.ops.length) ib₁ nb₁ ib₂ nb₂ s₁ s₂ sA sB :=
    hI₁.ib_eq ▸ hI₁.nb_eq ▸ hrel
  have hst₁_h : st₁.handle = ⟨ib₁, nb₁, st₁.handle.firstRoot, st₁.handle.itemCount,
      st₁.handle.nodeCount, st₁.handle.rankThreshold⟩ := by
    have ⟨hib, hnb⟩ := And.intro hI₁.ib_eq hI₁.nb_eq
    cases hh : st₁.handle
    rw [hh] at hib hnb
    exact (SHHandle.mk.injEq ..).mpr ⟨hib, hnb, rfl, rfl, rfl, rfl⟩
  have hst₂_h : st₂.handle = ⟨ib₂, nb₂, st₁.handle.firstRoot, st₁.handle.itemCount,
      st₁.handle.nodeCount, st₁.handle.rankThreshold⟩ := by
    have ⟨hib, hnb, hfr, hic, hnc, hrt'⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
      ⟨hI₂.ib_eq, hI₂.nb_eq, hsync.firstRoot, hsync.itemCount, hsync.nodeCount, hsync.rt⟩
    cases hh : st₂.handle
    rw [hh] at hib hnb hfr hic hnc hrt'
    exact (SHHandle.mk.injEq ..).mpr ⟨hib, hnb, hfr.symm, hic.symm, hnc.symm, hrt'.symm⟩
  cases hop : I₁.ops[k] with
  | insert v key =>
    exact shBatch_prefix_insert hw₁ hw₂ hL₁ hL₂ hI₁ hI₂ hsync hk hk₂ hop (hop_eq.trans hop)
      hfuel_le hinvA hinvB hrel' hst₁_h hst₂_h
  | extractMin =>
    exact shBatch_prefix_extract hpre hw₁ hw₂ hL₁ hL₂ hI₁ hI₂ hsync hk hk₂ hop (hop_eq.trans hop)
      hfuel_le hinvA hinvB hrel' hst₁_h hst₂_h

private theorem shBatch_tail_preserves_extracts {w : ℕ} {I : SHBatchInput} (hw : Fits w I.wordBound)
    {ib nb extBase k m : ℕ} {g : SHBatchGhost} {st : SHBatchState} {s : Memory.State}
    (hL : SHBatchLayout I ib nb extBase)
    (hI : SHBatchIterInv w I ib nb extBase k g st s) (hkm : k + m ≤ I.ops.length) :
    let env : SHBatchEnv := ⟨shFuelBound I.rankThreshold I.ops.length, extBase⟩
    ∃ g', SHBatchIterInv w I ib nb extBase (k + m) g'
        ((Memory.spec 0).clientResult s (iterate shBatchStep env m st))
        ((Memory.spec 0).clientState s (iterate shBatchStep env m st)) ∧
      g.extracts <+: g'.extracts := by
  induction m generalizing k g st s with
  | zero =>
    exact ⟨g, by simpa only [Nat.add_zero, iterate, StateTransitionSpec.clientResult_pure,
      StateTransitionSpec.clientState_pure] using hI, List.prefix_rfl⟩
  | succ m ih =>
    have hk : k < I.ops.length := by omega
    have ⟨g₁, hI₁, hp₁⟩ : ∃ g₁, SHBatchIterInv w I ib nb extBase (k + 1) g₁
        ((Memory.spec 0).clientResult s
          (shBatchStep (⟨shFuelBound I.rankThreshold I.ops.length, extBase⟩, st)))
        ((Memory.spec 0).clientState s
          (shBatchStep (⟨shFuelBound I.rankThreshold I.ops.length, extBase⟩, st))) ∧
        g.extracts <+: g₁.extracts := by
      cases hop : I.ops[k] with
      | insert v key =>
        obtain ⟨_, _, g₁, hI₁, hp₁, _⟩ := shBatch_insert_step I hw hL hI hk hop
        exact ⟨g₁, hI₁, hp₁⟩
      | extractMin =>
        obtain ⟨_, _, g₁, hI₁, hp₁, _⟩ := shBatch_extract_step I hw hL hI hk hop
        exact ⟨g₁, hI₁, hp₁⟩
    obtain ⟨g₂, hI₂, hp₂⟩ := ih hI₁ (by omega)
    refine ⟨g₂, ?_, hp₁.trans hp₂⟩
    rw [show k + 1 + m = k + (m + 1) by omega] at hI₂
    have hstep_it : iterate shBatchStep ⟨shFuelBound I.rankThreshold I.ops.length, extBase⟩
        (m + 1) st =
        shBatchStep (⟨shFuelBound I.rankThreshold I.ops.length, extBase⟩, st) >>=
          iterate shBatchStep ⟨shFuelBound I.rankThreshold I.ops.length, extBase⟩ m := rfl
    simpa only [hstep_it, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientState_bind] using hI₂

private theorem shBatchInput_wordBound_le_of_prefix {I₁ I₂ : SHBatchInput}
    (hrt : I₁.rankThreshold = I₂.rankThreshold) (hpre : I₁.ops <+: I₂.ops) :
    I₁.wordBound ≤ I₂.wordBound := by
  obtain ⟨tail, htail⟩ := hpre
  have hmax : I₁.maxWord ≤ I₂.maxWord := by
    have hfold : ∀ (xs : List SHOp) (acc : ℕ), acc ≤ xs.foldl
        (fun a op => match op with | .insert v k => max a (max v k) | .extractMin => a) acc := by
      intro xs
      induction xs with
      | nil => exact fun _ => le_rfl
      | cons op rest ih =>
        intro acc
        dsimp only [List.foldl_cons]
        exact le_trans (by cases op <;> simp) (ih _)
    dsimp only [SHBatchInput.maxWord]
    rw [← htail, List.foldl_append]
    exact hfold tail _
  have hlen : I₁.ops.length ≤ I₂.ops.length := by
    rw [← htail, List.length_append]
    omega
  have hfuel : shFuelBound I₂.rankThreshold I₁.ops.length ≤
      shFuelBound I₂.rankThreshold I₂.ops.length :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hlen 1)
  dsimp only [SHBatchInput.wordBound]
  rw [hrt]
  omega

private abbrev shIB (I : SHBatchInput) : ℕ := I.encode.length + 1
private abbrev shNB (I : SHBatchInput) : ℕ := shIB I + 3 * (I.ops.length + 1)
private abbrev shEB (I : SHBatchInput) : ℕ := shNB I + 12 * (2 * I.ops.length + 1)
private abbrev shS3 (I : SHBatchInput) : Memory.State :=
  ⟨(Memory.State.init I.encode).mem, shEB I + 3 * I.ops.length + I.ops.length⟩
private abbrev shInitSt (I : SHBatchInput) : SHBatchState :=
  ⟨0, 0, ⟨shIB I, shNB I, 0, 0, 0, I.rankThreshold⟩⟩
private abbrev shEnv (I : SHBatchInput) : SHBatchEnv :=
  ⟨shFuelBound I.rankThreshold I.ops.length, shEB I⟩

private theorem shBatchProg_setup {w : ℕ} (I : SHBatchInput) (hw : Fits w I.wordBound) :
    let s₀ := Memory.State.init I.encode
    let s₄ := (Memory.spec 0).clientState (shS3 I)
      (iterate shBatchStep (shEnv I) I.ops.length (shInitSt I))
    let res := (Memory.spec 0).clientResult s₀ (shBatchProg (I.rankThreshold, I.ops.length))
    let s' := (Memory.spec 0).clientState s₀ (shBatchProg (I.rankThreshold, I.ops.length))
    SHBatchLayout I (shIB I) (shNB I) (shEB I) ∧
    SHBatchIterInv w I (shIB I) (shNB I) (shEB I) 0 ⟨[], fun _ => 0, [], [], [[]]⟩
      (shInitSt I) (shS3 I) ∧
    res.extBase = shEB I ∧
    ∀ j < I.numExtracts,
      SHBatchExtract.readFrom s'.mem res.extBase j = SHBatchExtract.readFrom s₄.mem (shEB I) j := by
  have hlen := I.encode_length
  have hin := I.inputFits_encode hw
  have hwf₀ := Memory.wellFormed_init hin (by
    dsimp only [SHBatchInput.wordBound] at hw
    fits)
  have hL : SHBatchLayout I (shIB I) (shNB I) (shEB I) :=
    ⟨le_rfl, Nat.le_add_right _ _, Nat.le_add_right _ _, le_rfl⟩
  have hfr3 : Fits w (shS3 I).frontier := by
    dsimp only [SHBatchInput.wordBound] at hw
    dsimp only [shS3, shEB, shNB, shIB]
    fits
  have hI₀ :=
    shBatch_init_inv (s := shS3 I) I hw (fun _ _ => rfl) rfl ⟨hfr3, hwf₀.mem_fits⟩ hL le_rfl
  obtain ⟨g, hI_end, _⟩ :=
    shBatch_tail_preserves_extracts (m := I.ops.length) hw hL hI₀ (by omega)
  rw [Nat.zero_add] at hI_end
  have hcor_len_le : ((forestEntries g.roots).filter
      (fun p => decide (p.1.origKey < p.2))).length ≤ I.ops.length :=
    (List.length_filter_le _ _).trans
      (hI_end.inv.forestEntries_length_le.trans (Nat.sub_le .. |>.trans hI_end.inv.ic_max))
  dsimp only [SHBatchInput.wordBound] at hw
  obtain ⟨-, -, -, -, hmem_col, -, -, -⟩ :=
    shCollectCorrupted_spec (outBase := shEB I + 3 * I.ops.length) (outCount := 0)
      (outCap := I.ops.length) (fuel := shFuelBound I.rankThreshold I.ops.length) hI_end.inv
      ((Nat.sub_le ..).trans <| hI_end.inv.ic_max.trans <|
        (by omega : I.ops.length ≤ 100 * (I.ops.length + 1)).trans (mul_le_shFuelBound ..))
      (by simpa only [Nat.zero_add] using hcor_len_le) hI_end.fr_eq.ge (by fits)
      fun a h1 _ => hL.not_inPool hI_end.ib_eq hI_end.nb_eq (.inr (by omega))
  have hprog_eval :
      ((Memory.spec 0).clientResult (Memory.State.init I.encode)
        (shBatchProg (I.rankThreshold, I.ops.length))).extBase = shEB I ∧
      (Memory.spec 0).clientState (Memory.State.init I.encode)
        (shBatchProg (I.rankThreshold, I.ops.length)) =
        (Memory.spec 0).clientState
          ((Memory.spec 0).clientState (shS3 I)
            (iterate shBatchStep (shEnv I) I.ops.length (shInitSt I)))
          (shCollectCorrupted (((Memory.spec 0).clientResult (shS3 I)
            (iterate shBatchStep (shEnv I) I.ops.length (shInitSt I))).handle, 0,
            shEB I + 3 * I.ops.length, 0, shFuelBound I.rankThreshold I.ops.length)) := by
    simp only [shBatchProg, allocPool_eq, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_pure,
      StateTransitionSpec.clientState_pure, clientResult_allocDirty, clientState_allocDirty,
      Memory.State.init, shIB, shNB, shEB, shS3, shInitSt, shEnv, true_and]
  refine ⟨hL, hI₀, hprog_eval.1, fun j hj => ?_⟩
  rw [hprog_eval.1, hprog_eval.2]
  exact SHBatchExtract.readFrom_congr fun a h1 h2 => by_contra fun hne => by
    have ⟨_, _⟩ : _ ∧ _ := ⟨(hmem_col a hne).1, I.numInserts_add_numExtracts⟩
    omega

public section

/-- Online prefix-consistency (causality) of `shBatchProg`: whenever `I₁` and `I₂` share the same
`rankThreshold` and `I₁.ops` is a prefix of `I₂.ops`, every extraction output produced during
`I₁.ops` (`j < I₁.numExtracts`) is identical between running `shBatchProg` on `I₁` and running
`shBatchProg` on `I₂`. Thus `shBatchProg` never looks ahead at future operations. -/
theorem shBatchProg_prefix_consistent (I₁ I₂ : SHBatchInput)
    (hrt : I₁.rankThreshold = I₂.rankThreshold) (hpre : I₁.ops <+: I₂.ops) :
    let s₁ := (Memory.spec 0).clientState (Memory.State.init I₁.encode)
      (shBatchProg (I₁.rankThreshold, I₁.ops.length))
    let r₁ := (Memory.spec 0).clientResult (Memory.State.init I₁.encode)
      (shBatchProg (I₁.rankThreshold, I₁.ops.length))
    let s₂ := (Memory.spec 0).clientState (Memory.State.init I₂.encode)
      (shBatchProg (I₂.rankThreshold, I₂.ops.length))
    let r₂ := (Memory.spec 0).clientResult (Memory.State.init I₂.encode)
      (shBatchProg (I₂.rankThreshold, I₂.ops.length))
    ∀ j < I₁.numExtracts,
      SHBatchExtract.readFrom s₁.mem r₁.extBase j =
        SHBatchExtract.readFrom s₂.mem r₂.extBase j := by
  let w := Nat.log 2 I₂.wordBound + 1
  have hw₂ : Fits w I₂.wordBound := Nat.lt_pow_succ_log_self (by decide) I₂.wordBound
  have hw₁ : Fits w I₁.wordBound := hw₂.of_le (shBatchInput_wordBound_le_of_prefix hrt hpre)
  obtain ⟨hL₁, hI₁₀, _, hcol₁⟩ := shBatchProg_setup I₁ hw₁
  obtain ⟨hL₂, hI₂₀, _, hcol₂⟩ := shBatchProg_setup I₂ hw₂
  have hzero (a b : ℕ) (ha : I₁.encode.length + 1 ≤ a) (hb : I₂.encode.length + 1 ≤ b) :
      (Memory.State.init I₁.encode).mem a = (Memory.State.init I₂.encode).mem b :=
    (Memory.zeroAbove_init I₁.encode a ha).trans (Memory.zeroAbove_init I₂.encode b hb).symm
  have hsync_k : ∀ k ≤ I₁.ops.length,
      (∃ g₁, SHBatchIterInv w I₁ (shIB I₁) (shNB I₁) (shEB I₁) k g₁
        ((Memory.spec 0).clientResult (shS3 I₁) (iterate shBatchStep (shEnv I₁) k (shInitSt I₁)))
        ((Memory.spec 0).clientState (shS3 I₁) (iterate shBatchStep (shEnv I₁) k (shInitSt I₁)))) ∧
      (∃ g₂, SHBatchIterInv w I₂ (shIB I₂) (shNB I₂) (shEB I₂) k g₂
        ((Memory.spec 0).clientResult (shS3 I₂) (iterate shBatchStep (shEnv I₂) k (shInitSt I₂)))
        ((Memory.spec 0).clientState (shS3 I₂) (iterate shBatchStep (shEnv I₂) k (shInitSt I₂)))) ∧
      SHPrefixSync I₁.ops.length (shIB I₁) (shNB I₁) (shEB I₁) (shIB I₂) (shNB I₂) (shEB I₂)
        ((Memory.spec 0).clientResult (shS3 I₁) (iterate shBatchStep (shEnv I₁) k (shInitSt I₁)))
        ((Memory.spec 0).clientResult (shS3 I₂) (iterate shBatchStep (shEnv I₂) k (shInitSt I₂)))
        ((Memory.spec 0).clientState (shS3 I₁) (iterate shBatchStep (shEnv I₁) k (shInitSt I₁)))
        ((Memory.spec 0).clientState (shS3 I₂)
          (iterate shBatchStep (shEnv I₂) k (shInitSt I₂))) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨⟨_, hI₁₀⟩, ⟨_, hI₂₀⟩, rfl, rfl, rfl, rfl, rfl, hrt,
        ⟨fun o _ => hzero _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _),
         fun o _ => hzero _ _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
           ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))⟩,
        fun _ h => (nomatch h)⟩
    | succ k ih =>
      obtain ⟨⟨g₁, hI₁⟩, ⟨g₂, hI₂⟩, hsy⟩ := ih (by omega)
      have hone (env : SHBatchEnv) (st : SHBatchState) : iterate shBatchStep env 1 st =
          shBatchStep (env, st) := by simp only [iterate, bind_pure]
      simpa only [iterate_add shBatchStep (shEnv I₁) k 1 (shInitSt I₁),
        iterate_add shBatchStep (shEnv I₂) k 1 (shInitSt I₂), hone,
        StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind] using
        shBatch_prefix_step hrt hpre hw₁ hw₂ hL₁ hL₂ hI₁ hI₂ hsy (by omega)
  obtain ⟨⟨_, hI₁_end⟩, ⟨_, hI₂_mid⟩, hsync_end⟩ := hsync_k I₁.ops.length le_rfl
  obtain ⟨_, hI₂_end, hpre_ext⟩ := shBatch_tail_preserves_extracts hw₂ hL₂ hI₂_mid
    (Nat.add_sub_of_le hpre.length_le).le
  have hnum_le : I₁.numExtracts ≤ I₂.numExtracts := by
    obtain ⟨_, htail⟩ := hpre
    simpa only [SHBatchInput.numExtracts, ← htail, List.countP_append] using Nat.le_add_right _ _
  intro _ _ _ _ j hj
  rw [hcol₁ j hj, hcol₂ j (hj.trans_le hnum_le)]
  have hj₁ : j < ((Memory.spec 0).clientResult (shS3 I₁)
      (iterate shBatchStep (shEnv I₁) I₁.ops.length (shInitSt I₁))).extCount := by
    simpa only [hI₁_end.ext_cnt, List.take_length, SHBatchInput.numExtracts] using hj
  have hiter := iterate_add shBatchStep (shEnv I₂) I₁.ops.length
    (I₂.ops.length - I₁.ops.length) (shInitSt I₂)
  rw [Nat.add_sub_of_le hpre.length_le] at hiter
  rw [hiter, StateTransitionSpec.clientState_bind]
  exact (hsync_end.exts j hj₁).trans
    (readFrom_eq_of_extracts_prefix hI₂_mid hI₂_end hpre_ext (hsync_end.extCount ▸ hj₁)).symm

end

private theorem runs_unique {B : Basis} {r w n : ℕ} {p : Program B r} {s t₁ t₂ : State r}
    (hr₁ : Runs w p s t₁ n) (hr₂ : Runs w p s t₂ n) : t₁ = t₂ := by
  induction hr₁ generalizing t₂ with
  | refl =>
    cases hr₂
    rfl
  | tail b c m hprev hstep ih =>
    match hr₂ with
    | .tail _ _ _ _ hprev₂ hstep₂ =>
      obtain rfl := ih hprev₂
      exact Outcome.next.inj (hstep.symm.trans hstep₂)

private theorem runs_halt_unique {B : Basis} {r w v₁ v₂ n₁ n₂ : ℕ} {p : Program B r}
    {s t₁ t₂ : State r} (hr₁ : Runs w p s t₁ n₁) (hh₁ : step w p t₁ = .halt v₁)
    (hr₂ : Runs w p s t₂ n₂) (hh₂ : step w p t₂ = .halt v₂) : t₁ = t₂ := by
  have ⟨_, hn⟩ := Executes.unique ⟨t₁, n₁, hr₁, hh₁, rfl⟩ ⟨t₂, n₂, hr₂, hh₂, rfl⟩
  obtain rfl : n₁ = n₂ := by omega
  exact runs_unique hr₁ hr₂

private theorem shBatch_realize_state {r C₁ pc : ℕ} {prog₀ : Program .standard r}
    {frontier : Fin r} {out : Fin 3 → Fin r}
    (he : ∀ w d words, (∀ j : Fin 2, words.getD j.val 0 = WordEncoding.encode (α := ℕ × ℕ) d j) →
      2 ≤ words.length → Fits w (words.length + 1) → InputFits w words →
      SHBatchProgSafe w d (Memory.State.init words) →
      (Memory.spec w).ValidHistory (Memory.State.init words)
        ((Memory.spec w).clientHistory (Memory.State.init words) (shBatchProg d)) →
      ∃ y n, Runs w prog₀ (State.init words) ⟨pc, y⟩ n ∧
        step w prog₀ ⟨pc, y⟩ = .halt (WordEncoding.encode (α := SHBatchResult)
          ((Memory.spec w).clientResult (Memory.State.init words) (shBatchProg d)) 0) ∧
        memoryState frontier y =
          (Memory.spec w).clientState (Memory.State.init words) (shBatchProg d) ∧
        (∀ j, y.regs (out j) = WordEncoding.encode (α := SHBatchResult)
          ((Memory.spec w).clientResult (Memory.State.init words) (shBatchProg d)) j) ∧
        n + 1 ≤ C₁ * (memoryCost (shBatchProg d) (Memory.State.init words) + 0 + 1) + 1)
    {w : ℕ} (I : SHBatchInput) (hw : Fits w I.wordBound) :
    ∃ y n, Runs w (stripRand prog₀) (State.init I.encode) ⟨pc, y⟩ n ∧
      let res : SHBatchResult := ⟨y.regs (out 0), y.regs (out 1), y.regs (out 2)⟩
      step w (stripRand prog₀) ⟨pc, y⟩ = .halt res.extBase ∧
      memoryState frontier y =
        (Memory.spec 0).clientState (Memory.State.init I.encode)
          (shBatchProg (I.rankThreshold, I.ops.length)) ∧
      res =
        (Memory.spec 0).clientResult (Memory.State.init I.encode)
          (shBatchProg (I.rankThreshold, I.ops.length)) ∧
      Memory.WellFormed w (memoryState frontier y) ∧
      n + 1 ≤ (531 * C₁ + 1) * (I.numInserts * (I.rankThreshold + 1) + I.numExtracts + 1) := by
  have hin : InputFits w I.encode := I.inputFits_encode hw
  have hlen := I.encode_length
  have hfit_len : Fits w (I.encode.length + 1) := by
    dsimp only [SHBatchInput.wordBound] at hw
    fits
  have hlayout : ∀ j : Fin 2,
      I.encode.getD j.val 0 =
        WordEncoding.encode (α := ℕ × ℕ) (I.rankThreshold, I.ops.length) j := by
    rintro ⟨_ | _ | _, hj⟩ <;> first | rfl | omega
  obtain ⟨hsafe, hv, hmc, _⟩ := shBatchProg_spec I hw
  obtain ⟨y, n, hruns₀, hhalt₀, hmem, hout, hsteps⟩ :=
    he w (I.rankThreshold, I.ops.length) I.encode hlayout
      (I.encode_length ▸ Nat.le_add_right 2 _) hfit_len hin hsafe hv
  rw [clientState_width w] at hmem
  rw [clientResult_width w] at hhalt₀ hout
  have hsteps_bound : n + 1 ≤
      (531 * C₁ + 1) * (I.numInserts * (I.rankThreshold + 1) + I.numExtracts + 1) := by
    have : (240 * I.rankThreshold + 531) * I.numInserts ≤
        531 * (I.numInserts * (I.rankThreshold + 1)) := by nlinarith only
    have := Nat.mul_le_mul_left C₁ (show memoryCost (shBatchProg (I.rankThreshold, I.ops.length))
        (Memory.State.init I.encode) + 0 + 1 ≤
        531 * (I.numInserts * (I.rankThreshold + 1) + I.numExtracts + 1) by omega)
    nlinarith only [hsteps, this]
  refine ⟨y, n, runs_stripRand hruns₀, ?_⟩
  dsimp only
  rw [hout 0, hout 1, hout 2, hmem]
  exact ⟨step_stripRand_of_halt hhalt₀, rfl, rfl,
    wellFormed_clientState (Memory.wellFormed_init hin hfit_len) hv, hsteps_bound⟩

public section

/-! ### Uniform Standard-Basis Lowered Theorems -/

/-- Single-heap batch step toward Pettie–Ramachandran MSF (supporting `insert`, `extractMin`, and
a single post-batch `collectCorrupted` pass on surviving items, without `meld` or arbitrary-handle
`delete`, matching `[PettieRamachandran2002]`, Section 3.2, pp. 21-22, Figure 1 and the remark
after Lemma 3.3 on p. 22), after `[Chazelle2000]`, Theorem 1.1 and Section 5.1, Lemmas 5.1-5.2
(NECI TR 99-097 preprint, pp. 2, 12-13), and `[PettieRamachandran2002]`, Section 2.4, p. 19,
Lemma 2.2. There is a fixed deterministic width-blind standard-basis program
(`¬prog.ReadsWidth`, `prog.IsRandFree`) that, given `State.init I.encode` for any
`I : SHBatchInput` and any word width `w` satisfying `Fits w I.wordBound`, realizes `shBatchProg`
with exact `clientState` and `clientResult` equality in
`n + 1 ≤ C * (I.numInserts * (I.rankThreshold + 1) + I.numExtracts + 1)` native instructions,
produces the exact extraction array at `res.extBase` and post-batch harvested corrupted array at
`res.corBase[0..res.corCount)` in `memoryState frontier y`, admits a step-coupled trace witness
`trace` with per-step corruption bounds (`12 / 2 ^ r` self-contained `sizeCap` recurrence) and
`ckey` monotonicity, and satisfies online prefix-consistency (extraction outputs on prefixes
`I₁.ops <+: I₂.ops` with equal `rankThreshold` agree for all `j < I₁.numExtracts`). -/
theorem exists_singleSoftHeap_batch_standard_program :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r,
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∃ frontier : Fin r, ∃ out : Fin 3 → Fin r,
      (∀ {w : ℕ} (I : SHBatchInput), Fits w I.wordBound →
        ∃ y n, Runs w prog (State.init I.encode) ⟨pc, y⟩ n ∧
          let res : SHBatchResult := ⟨y.regs (out 0), y.regs (out 1), y.regs (out 2)⟩
          step w prog ⟨pc, y⟩ = .halt res.extBase ∧
          memoryState frontier y =
            (Memory.spec 0).clientState (Memory.State.init I.encode)
              (shBatchProg (I.rankThreshold, I.ops.length)) ∧
          res =
            (Memory.spec 0).clientResult (Memory.State.init I.encode)
              (shBatchProg (I.rankThreshold, I.ops.length)) ∧
          Memory.WellFormed w (memoryState frontier y) ∧
          res.extBase + 3 * I.numExtracts ≤ (memoryState frontier y).frontier ∧
          res.corBase + res.corCount ≤ (memoryState frontier y).frontier ∧
          (∃ trace : SHBatchTrace I,
            (List.range I.numExtracts).map
              (SHBatchExtract.readFrom (memoryState frontier y).mem res.extBase) =
              trace.extracts ∧
            ((List.range res.corCount).map
              (fun i => (memoryState frontier y).mem (res.corBase + i))).Perm
              trace.corrupted ∧
            res.corCount = trace.corrupted.length ∧
            2 ^ I.rankThreshold * res.corCount ≤ 12 * I.numInserts) ∧
          n + 1 ≤ C * (I.numInserts * (I.rankThreshold + 1) + I.numExtracts + 1)) ∧
      (∀ {w₁ w₂ : ℕ} (I₁ I₂ : SHBatchInput) {y₁ y₂ : Data r} {n₁ n₂ : ℕ},
        I₁.rankThreshold = I₂.rankThreshold → I₁.ops <+: I₂.ops →
        Fits w₁ I₁.wordBound → Fits w₂ I₂.wordBound →
        Runs w₁ prog (State.init I₁.encode) ⟨pc, y₁⟩ n₁ →
        step w₁ prog ⟨pc, y₁⟩ = .halt (y₁.regs (out 0)) →
        Runs w₂ prog (State.init I₂.encode) ⟨pc, y₂⟩ n₂ →
        step w₂ prog ⟨pc, y₂⟩ = .halt (y₂.regs (out 0)) →
        ∀ j < I₁.numExtracts,
          SHBatchExtract.readFrom (memoryState frontier y₁).mem (y₁.regs (out 0)) j =
            SHBatchExtract.readFrom (memoryState frontier y₂).mem (y₂.regs (out 0)) j) := by
  obtain ⟨r, C₁, pc, prog₀, hnw₀, frontier, out, he⟩ :=
    realizes_shBatchProg.exists_standard_basis_init_program_state_from_words (0 : Fin 3)
  refine ⟨r, 531 * C₁ + 1, pc, stripRand prog₀, not_readsWidth_stripRand hnw₀,
    isRandFree_stripRand prog₀, frontier, out, ?_, ?_⟩
  · intro w I hw
    obtain ⟨y, n, hr, hh, hmem, hres, hwf, hsteps⟩ := shBatch_realize_state he I hw
    obtain ⟨-, -, -, hext_lt, hcor_lt, trace, hexts, hcor, hlen, hbnd⟩ := shBatchProg_spec I hw
    have h0 : y.regs (out 0) = ((Memory.spec 0).clientResult (Memory.State.init I.encode)
        (shBatchProg (I.rankThreshold, I.ops.length))).extBase :=
      congrArg SHBatchResult.extBase hres
    have h1 : y.regs (out 1) = ((Memory.spec 0).clientResult (Memory.State.init I.encode)
        (shBatchProg (I.rankThreshold, I.ops.length))).corBase :=
      congrArg SHBatchResult.corBase hres
    have h2 : y.regs (out 2) = ((Memory.spec 0).clientResult (Memory.State.init I.encode)
        (shBatchProg (I.rankThreshold, I.ops.length))).corCount :=
      congrArg SHBatchResult.corCount hres
    refine ⟨y, n, hr, hh, hmem, hres, hwf, ?_, ?_, ⟨trace, ?_, ?_, ?_, ?_⟩, hsteps⟩
    · simpa only [hmem, h0] using hext_lt
    · simpa only [hmem, h1, h2] using hcor_lt
    · simpa only [hmem, h0] using hexts
    · simpa only [hmem, h1, h2] using hcor
    · simpa only [h2] using hlen
    · simpa only [h2] using hbnd
  · intro w₁ w₂ I₁ I₂ y₁ y₂ n₁ n₂ hrt hpre hw₁ hw₂ hr₁ hh₁ hr₂ hh₂ j hj
    obtain ⟨y₁', n₁', hr₁', hh₁', hmem₁, hres₁, _⟩ := shBatch_realize_state he I₁ hw₁
    obtain ⟨y₂', n₂', hr₂', hh₂', hmem₂, hres₂, _⟩ := shBatch_realize_state he I₂ hw₂
    obtain rfl : y₁ = y₁' := congrArg State.data (runs_halt_unique hr₁ hh₁ hr₁' hh₁')
    obtain rfl : y₂ = y₂' := congrArg State.data (runs_halt_unique hr₂ hh₂ hr₂' hh₂')
    have he₁ : y₁.regs (out 0) = ((Memory.spec 0).clientResult (Memory.State.init I₁.encode)
        (shBatchProg (I₁.rankThreshold, I₁.ops.length))).extBase :=
      congrArg SHBatchResult.extBase hres₁
    have he₂ : y₂.regs (out 0) = ((Memory.spec 0).clientResult (Memory.State.init I₂.encode)
        (shBatchProg (I₂.rankThreshold, I₂.ops.length))).extBase :=
      congrArg SHBatchResult.extBase hres₂
    rw [hmem₁, hmem₂, he₁, he₂]
    exact shBatchProg_prefix_consistent I₁ I₂ hrt hpre j hj

/-- Single-heap batch step toward Pettie–Ramachandran MSF (supporting `insert`, `extractMin`, and
a single post-batch `collectCorrupted` pass on surviving items, without `meld` or arbitrary-handle
`delete`, matching `[PettieRamachandran2002]`, Section 3.2, pp. 21-22, Figure 1 and the remark
after Lemma 3.3 on p. 22), after `[Chazelle2000]`, Theorem 1.1 and Section 5.1, Lemmas 5.1-5.2
(NECI TR 99-097 preprint, pp. 2, 12-13), and `[PettieRamachandran2002]`, Section 2.4, p. 19,
Lemma 2.2. Specializes `exists_singleSoftHeap_batch_standard_program` to any rational `0 < ε`
when `I` supplies `I.rankThreshold = rankThresholdForEps ε` (extending Chazelle Theorem 1.1's
`0 < ε ≤ 1 / 2` and PR02 Lemma 2.2's `0 < ε < 1 / 2` via this module's self-contained
`rankThresholdForEps ε` parameterization), retaining exact `shBatchProg` `clientState` and
`clientResult` realization, native online prefix-consistency, at most `ε * #inserts` corrupted
items at every step, and `O(I.numInserts * (rankThresholdForEps ε + 1) + I.numExtracts + 1)`
instructions. -/
theorem exists_singleSoftHeap_batch_standard_program_eps :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r,
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∃ frontier : Fin r, ∃ out : Fin 3 → Fin r,
      (∀ (ε : ℚ), 0 < ε → ∀ {w : ℕ} (I : SHBatchInput),
        I.rankThreshold = rankThresholdForEps ε → Fits w I.wordBound →
        ∃ y n, Runs w prog (State.init I.encode) ⟨pc, y⟩ n ∧
          let res : SHBatchResult := ⟨y.regs (out 0), y.regs (out 1), y.regs (out 2)⟩
          step w prog ⟨pc, y⟩ = .halt res.extBase ∧
          memoryState frontier y =
            (Memory.spec 0).clientState (Memory.State.init I.encode)
              (shBatchProg (I.rankThreshold, I.ops.length)) ∧
          res =
            (Memory.spec 0).clientResult (Memory.State.init I.encode)
              (shBatchProg (I.rankThreshold, I.ops.length)) ∧
          Memory.WellFormed w (memoryState frontier y) ∧
          res.extBase + 3 * I.numExtracts ≤ (memoryState frontier y).frontier ∧
          res.corBase + res.corCount ≤ (memoryState frontier y).frontier ∧
          (∃ trace : SHBatchTrace I,
            (List.range I.numExtracts).map
              (SHBatchExtract.readFrom (memoryState frontier y).mem res.extBase) =
              trace.extracts ∧
            ((List.range res.corCount).map
              (fun i => (memoryState frontier y).mem (res.corBase + i))).Perm
              trace.corrupted ∧
            res.corCount = trace.corrupted.length ∧
            (res.corCount : ℚ) ≤ ε * (I.numInserts : ℚ) ∧
            (∀ j ≤ I.ops.length, ∀ st : List SHBatchEntry,
              trace.states[j]? = some st →
              ((st.filter (fun e => decide (e.origKey < e.ckey))).length : ℚ) ≤
                ε * (((I.ops.take j).countP SHOp.isInsert : ℕ) : ℚ))) ∧
          n + 1 ≤ C * (I.numInserts * (rankThresholdForEps ε + 1) + I.numExtracts + 1)) ∧
      (∀ {w₁ w₂ : ℕ} (I₁ I₂ : SHBatchInput) {y₁ y₂ : Data r} {n₁ n₂ : ℕ},
        I₁.rankThreshold = I₂.rankThreshold → I₁.ops <+: I₂.ops →
        Fits w₁ I₁.wordBound → Fits w₂ I₂.wordBound →
        Runs w₁ prog (State.init I₁.encode) ⟨pc, y₁⟩ n₁ →
        step w₁ prog ⟨pc, y₁⟩ = .halt (y₁.regs (out 0)) →
        Runs w₂ prog (State.init I₂.encode) ⟨pc, y₂⟩ n₂ →
        step w₂ prog ⟨pc, y₂⟩ = .halt (y₂.regs (out 0)) →
        ∀ j < I₁.numExtracts,
          SHBatchExtract.readFrom (memoryState frontier y₁).mem (y₁.regs (out 0)) j =
            SHBatchExtract.readFrom (memoryState frontier y₂).mem (y₂.regs (out 0)) j) := by
  obtain ⟨r, C, pc, prog, hnw, hrf, frontier, out, hmain, hpre⟩ :=
    exists_singleSoftHeap_batch_standard_program
  refine ⟨r, C, pc, prog, hnw, hrf, frontier, out, ?_, hpre⟩
  intro ε hε w I hrt hw
  obtain ⟨y, n, hruns, hhalt, hmem, hres, hwf, hext_lt, hcor_lt,
      ⟨trace, hexts, hcor_perm, hcor_len, hcor_bnd⟩, hsteps⟩ := hmain I hw
  exact ⟨y, n, hruns, hhalt, hmem, hres, hwf, hext_lt, hcor_lt,
    ⟨trace, hexts, hcor_perm, hcor_len, rat_le_eps_mul_of_pow_mul_le hε (hrt ▸ hcor_bnd),
      fun _ hj _ hst => trace.states_corrupted_le_eps hε hrt hj hst⟩,
    hrt ▸ hsteps⟩

end

end Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap
