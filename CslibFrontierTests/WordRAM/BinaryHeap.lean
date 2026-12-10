/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.PriorityQueue.BinaryHeap.Native.Certificate
import CslibFrontier.DataStructure.PriorityQueue.BinaryHeap.Native.Program
import CslibFrontier.DataStructure.PriorityQueue.WordRAM.Decode

set_option linter.privateModule false
/-! ## WordRAMBinaryHeapCertificate -/

section WordRAMBinaryHeapCertificateSection

/-! The retained adaptive insert/tie/decrease/extract client runs through the new single raw
heap program, after actual compact initialization. Each operation pays its canonical-result
identity suffix and
final halt; host
continuations and external argument delivery retain the existing DynamicProgram convention. -/

namespace CslibFrontierTests.WordRAMBinaryHeapCertificate

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.DataStructure.PriorityQueue
open Cslib.DataStructure.PriorityQueue.BinaryHeap.Native
open Cslib.DataStructure.PriorityQueue.BinaryHeap (space)

noncomputable section

private def sampleClient : (indexedMinPQSpec 4 20).Client (Option (Fin 4 × ℕ)) := do
  (indexedMinPQSpec 4 20).call (.insert 2 8)
  (indexedMinPQSpec 4 20).call (.insert 1 8)
  (indexedMinPQSpec 4 20).call (.decreaseKey 2 0)
  (indexedMinPQSpec 4 20).call .extractMin

private def outsideMemory (a : ℕ) : ℕ := if a = 100 then 7 else 0

-- The same source client as the legacy regression, using the replacement fixed program.
example :
    ∃ y₀ y traces,
      ExecWithin 10 Program.code.initFresh ⟨Program.code.initRegs 4 10, outsideMemory⟩ y₀
        (2 * Initialize.realizes_reserve.factor + Initialize.realizes_metadata.factor) ∧
      y₀.mem 100 = 7 ∧
      (certificate (n := 4) (base := 10) (show Fits 10 (10 + space 4) by decide)
        (show Fits 10 20 by decide)).rep (IndexedMinPQ.empty 4) y₀ ∧
      Executes ((dynamicProgram 4 20).ExecOp 10) sampleClient y₀ (some (2, 0)) y traces ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤
        (indexedMinPQSpec 4 20).totalCost (fun _ o => operationTime o + 2)
          (IndexedMinPQ.empty 4) ((indexedMinPQSpec 4 20).clientHistory
            (IndexedMinPQ.empty 4) sampleClient) := by
  have hS : Fits 10 (10 + space 4) := by decide
  have hK : Fits 10 20 := by decide
  have hm : ∀ a, Fits 10 (outsideMemory a) := fun a => by unfold outsideMemory; split <;> decide
  have hz : ∀ a, (Block.mk 10 (space 4)).Owns a → outsideMemory a = 0 := by
    intro a ha
    have hne : a ≠ 100 := by dsimp only [Block.Owns, space] at ha; omega
    simp only [outsideMemory, ite_eq_right hne]
  obtain ⟨y₀, he, hm', _, hr₀⟩ := Representation.initFresh_rep
    (show Fits 10 4 by decide) hK ⟨Program.code.initRegs 4 10, outsideMemory⟩
    (Program.code.initRegs_bounded (by decide) (by decide) hm)
    (Program.code.initRegs_frontierReg 4 10) (Program.code.initRegs_nReg 4 10) hS hz
  have hhist : (indexedMinPQSpec 4 20).clientHistory (IndexedMinPQ.empty 4) sampleClient =
      [.insert 2 8, .insert 1 8, .decreaseKey 2 0, .extractMin] := rfl
  have hv : (indexedMinPQSpec 4 20).ValidHistory (IndexedMinPQ.empty 4)
      ((indexedMinPQSpec 4 20).clientHistory (IndexedMinPQ.empty 4) sampleClient) := by
    rw [hhist]
    simp [IndexedMinPQ.valid, IndexedMinPQ.step, IndexedMinPQ.empty]
  have hres : (indexedMinPQSpec 4 20).clientResult (IndexedMinPQ.empty 4) sampleClient =
      some (2, 0) := by decide
  obtain ⟨y, traces, hex, _, hcost⟩ := run_client_bound hS hK sampleClient hr₀ hv
  rw [hres] at hex
  refine ⟨y₀, y, traces, he, ?_, (certificate_rep_iff hS hK _ _).mpr hr₀, hex, hcost⟩
  rw [hm']
  rfl

/-- Lookup reads the retained first payload slot, independently of the extraction-key slot. -/
example (regs : Fin Program.registers → ℕ) (v : Fin 4)
    (hf : regs Program.code.outFlag = 1) (hv : regs Program.code.outV = 7) :
    nativeObservation (K := 20) (.getKey v) regs = some (some 7) := by
  simp only [nativeObservation, WordRAM.PQCode.nativeResultType, ResultType.decode,
    Function.comp_apply, WordRAM.PQCode.nativeResultBank, ↓reduceIte, hf, one_ne_zero,
    zero_add, hv, Option.map_some, Option.some.injEq]
  exact cast_eq _ _

/-- A noncanonical presence tag cannot be interpreted as a successful native lookup. -/
example (regs : Fin Program.registers → ℕ) (v : Fin 4)
    (hf : regs Program.code.outFlag = 2) :
    nativeObservation (K := 20) (.getKey v) regs = none := by
  simp only [nativeObservation, WordRAM.PQCode.nativeResultType, ResultType.decode,
    Function.comp_apply, WordRAM.PQCode.nativeResultBank, ↓reduceIte, hf,
    OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Option.map_none]

/-- Extraction rejects an out-of-range handle even when its presence flag is well formed. -/
example (regs : Fin Program.registers → ℕ)
    (hf : regs Program.code.outFlag = 1) (hv : regs Program.code.outV = 4) :
    nativeObservation (n := 4) (K := 20) .extractMin regs = none := by
  simp only [nativeObservation, WordRAM.PQCode.nativeResultType, ResultType.decode,
    Function.comp_apply, WordRAM.PQCode.nativeResultBank, ↓reduceIte, hf, one_ne_zero,
    zero_add, hv, Nat.lt_irrefl, ↓reduceDIte, Option.bind_eq_bind, Option.bind_none,
    Option.map_none]

-- The domain is meaningful: decreasing an absent handle is not an admissible history.
example : ¬(indexedMinPQSpec 4 20).ValidHistory (IndexedMinPQ.empty 4) [.decreaseKey 2 0] := by
  simp [IndexedMinPQ.valid, IndexedMinPQ.empty]

/-- Non-vacuity of `BinaryHeap.Native.run_ops_exact_fresh` and `run_ops_exact_reusable` sharing
`PQCode.RunsOps` and `IndexedMinPQ.num*` with `FibonacciHeap`. -/
example :
    let ops : List (IndexedMinPQ.Op 4) :=
      [.insert 2 8, .insert 1 8, .decreaseKey 2 0, .getKey 2, .extractMin, .isEmpty]
    (∃ pc₀ x₀ t_init z t_ops,
      Runs 10 Program.code.initFreshProg ⟨0, ⟨Program.code.initRegs 4 10, outsideMemory⟩⟩
        ⟨pc₀, x₀⟩ t_init ∧
      (∃ out, step 10 Program.code.initFreshProg ⟨pc₀, x₀⟩ = .halt out) ∧
      Program.code.RunsOps (K_max := 20) (space 4) 10 10 (IndexedMinPQ.empty 4) x₀ ops z t_ops ∧
      x₀.mem 100 = 7 ∧
      t_ops ≤ 146 * Backend.factor Program.family + 54) ∧
    (∃ pc₀ x₀ t_init z t_ops,
      Runs 10 Program.code.initClearProg ⟨0, ⟨Program.code.initRegs 4 10, fun _ => 77⟩⟩
        ⟨pc₀, x₀⟩ t_init ∧
      (∃ out, step 10 Program.code.initClearProg ⟨pc₀, x₀⟩ = .halt out) ∧
      Program.code.RunsOps (K_max := 20) (space 4) 10 10 (IndexedMinPQ.empty 4) x₀ ops z t_ops ∧
      x₀.mem 100 = 77 ∧
      t_ops ≤ 146 * Backend.factor Program.family + 54) := by
  intro ops
  have hS : Fits 10 (10 + space 4) := by decide
  have hK : Fits 10 20 := by decide
  have hv : (indexedMinPQSpec 4 20).ValidHistory (IndexedMinPQ.empty 4) ops := by
    simp [ops, StateTransitionSpec.ValidHistory, IndexedMinPQ.valid, IndexedMinPQ.step,
      IndexedMinPQ.empty]
  have hlog : Nat.log 2 4 = 2 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  have hnot : 100 ∉ (Block.mk 10 (space 4)).footprint := by
    rw [Block.mem_footprint, Block.Owns]; dsimp only [space]; omega
  constructor
  · have hm : ∀ a, Fits 10 (outsideMemory a) := fun a => by unfold outsideMemory; split <;> decide
    have hz : ∀ a ∈ (Block.mk 10 (space 4)).footprint, outsideMemory a = 0 := by
      intro a ha
      rw [Block.mem_footprint, Block.Owns] at ha
      have hne : a ≠ 100 := by dsimp only [space] at ha; omega
      simp only [outsideMemory, ite_eq_right hne]
    obtain ⟨pc₀, x₀, t_init, z, t_ops, hr₀, hh₀, hmod₀, hruns, _, ht_ops⟩ :=
      run_ops_exact_fresh hS hK hm hz ops hv
    refine ⟨pc₀, x₀, t_init, z, t_ops, hr₀, hh₀, hruns, hmod₀ 100 hnot, ?_⟩
    simp only [ops, IndexedMinPQ.numQueries, IndexedMinPQ.numInserts,
      IndexedMinPQ.numDecreaseKeys, IndexedMinPQ.numExtractMins, hlog] at ht_ops
    omega
  · obtain ⟨pc₀, x₀, t_init, z, t_ops, hr₀, hh₀, hmod₀, hruns, _, ht_ops⟩ :=
      run_ops_exact_reusable hS hK (fun _ => show Fits 10 77 by decide) ops hv
    refine ⟨pc₀, x₀, t_init, z, t_ops, hr₀, hh₀, hruns, hmod₀ 100 hnot, ?_⟩
    simp only [ops, IndexedMinPQ.numQueries, IndexedMinPQ.numInserts,
      IndexedMinPQ.numDecreaseKeys, IndexedMinPQ.numExtractMins, hlog] at ht_ops
    omega

end

end CslibFrontierTests.WordRAMBinaryHeapCertificate

end WordRAMBinaryHeapCertificateSection

/-! ## WordRAMPriorityQueue -/

section WordRAMPriorityQueueSection

/-! The original operation sequence and dirty-initialization cases, through the replacement
fixed program. These are actual executions, with conversion and halt included in the bounds. The
old interpreter's implementation-specific instruction/register constants are not retained.
External argument delivery and host continuations have the existing operation-call semantics. -/


namespace WordRAMPriorityQueueTests

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.DataStructure.PriorityQueue
open Cslib.DataStructure.PriorityQueue.BinaryHeap.Native
open Cslib.DataStructure.PriorityQueue.BinaryHeap (space)

/-- The existing indexed-priority-queue specification for this four-handle fixture. -/
abbrev spec := indexedMinPQSpec 4 20
private abbrev SequenceResult := List (Option ℕ) × List (Option (Fin 4 × ℕ)) × Bool

/-- The retained sequence checks absent/present lookup, zero key, decrease, strict key/handle
ties, extraction down to empty and the empty test on both sides. -/
private def sequence : spec.Client SequenceResult := do
  let emp₀ ← spec.call .isEmpty
  let gk₀ ← spec.call (.getKey 2)
  spec.call (.insert 2 0)
  let emp₁ ← spec.call .isEmpty
  let gk₂ ← spec.call (.getKey 2)
  let gk₁ ← spec.call (.getKey 1)
  spec.call (.insert 3 5)
  spec.call (.insert 1 5)
  spec.call (.insert 0 9)
  spec.call (.decreaseKey 0 5)
  let e₁ ← spec.call .extractMin
  let e₂ ← spec.call .extractMin
  let e₃ ← spec.call .extractMin
  let e₄ ← spec.call .extractMin
  let e₅ ← spec.call .extractMin
  let emp₂ ← spec.call .isEmpty
  pure ([gk₀, gk₂, gk₁], [e₁, e₂, e₃, e₄, e₅], emp₀ && !emp₁ && emp₂)

private def sequenceResult : SequenceResult :=
  ([none, some 0, none], [some (2, 0), some (0, 5), some (1, 5), some (3, 5), none], true)

/-- Clearing stale words really yields an empty queue before a new insertion/extraction. -/
private def clearedClient : spec.Client (Bool × Option ℕ × Option (Fin 4 × ℕ)) := do
  let emp ← spec.call .isEmpty
  let key ← spec.call (.getKey 1)
  spec.call (.insert 1 7)
  let entry ← spec.call .extractMin
  pure (emp, key, entry)

private theorem sequence_valid : spec.ValidHistory (IndexedMinPQ.empty 4)
    (spec.clientHistory (IndexedMinPQ.empty 4) sequence) := by
  change spec.ValidHistory (IndexedMinPQ.empty 4)
    [.isEmpty, .getKey 2, .insert 2 0, .isEmpty, .getKey 2, .getKey 1, .insert 3 5,
      .insert 1 5, .insert 0 9, .decreaseKey 0 5, .extractMin, .extractMin, .extractMin,
      .extractMin, .extractMin, .isEmpty]
  simp [StateTransitionSpec.ValidHistory, spec, IndexedMinPQ.valid, IndexedMinPQ.step,
    IndexedMinPQ.empty]

private theorem sequence_result :
    spec.clientResult (IndexedMinPQ.empty 4) sequence = sequenceResult := by decide +kernel

private theorem cleared_valid : spec.ValidHistory (IndexedMinPQ.empty 4)
    (spec.clientHistory (IndexedMinPQ.empty 4) clearedClient) := by
  change spec.ValidHistory (IndexedMinPQ.empty 4)
    [.isEmpty, .getKey 1, .insert 1 7, .extractMin]
  simp [StateTransitionSpec.ValidHistory, spec, IndexedMinPQ.valid, IndexedMinPQ.step,
    IndexedMinPQ.empty]

private theorem cleared_result : spec.clientResult (IndexedMinPQ.empty 4) clearedClient =
    (true, none, some (1, 7)) := by decide +kernel

noncomputable section

example : ∃ y₀ y traces,
    ExecWithin 10 Program.code.initFresh ⟨Program.code.initRegs 4 10, fun _ => 0⟩ y₀
      (2 * Initialize.realizes_reserve.factor + Initialize.realizes_metadata.factor) ∧
    Executes ((dynamicProgram 4 20).ExecOp 10) sequence y₀ sequenceResult y traces ∧
    Representation.Rep 10 (show Fits 10 4 by decide) (show Fits 10 20 by decide)
      (IndexedMinPQ.empty 4) y ∧
    DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤
      spec.totalCost (fun _ o => operationTime o + 2) (IndexedMinPQ.empty 4)
        (spec.clientHistory (IndexedMinPQ.empty 4) sequence) := by
  have hS : Fits 10 (10 + space 4) := by decide
  have hK : Fits 10 20 := by decide
  obtain ⟨y₀, he, _, _, hr₀⟩ := Representation.initFresh_rep
    (show Fits 10 4 by decide) hK ⟨Program.code.initRegs 4 10, fun _ => 0⟩
    (Program.code.initRegs_bounded (by decide) (by decide) (fun _ => fits_zero _))
    (Program.code.initRegs_frontierReg 4 10) (Program.code.initRegs_nReg 4 10) hS (fun _ _ => rfl)
  obtain ⟨y, tr, hex, hr, ht⟩ := run_client_bound hS hK sequence hr₀ sequence_valid
  have hempty : spec.clientState (IndexedMinPQ.empty 4) sequence = IndexedMinPQ.empty 4 :=
    by decide +kernel
  rw [sequence_result] at hex
  rw [hempty] at hr
  exact ⟨y₀, y, tr, he, hex, hr, ht⟩

private def dirtyMemory (a : ℕ) : ℕ := if a = 0 then 7 else if a = 100 then 9 else 42

example : ∃ y₀ y traces,
    ExecWithin 10 Program.code.initClear ⟨Program.code.initRegs 4 4, dirtyMemory⟩ y₀
      (2 * Initialize.realizes_reserve.factor + Initialize.realizes_metadata.factor +
        4 * space 4 + 6) ∧
    Executes ((dynamicProgram 4 20).ExecOp 10) clearedClient y₀ (true, none, some (1, 7)) y
      traces ∧
    DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤
      spec.totalCost (fun _ o => operationTime o + 2) (IndexedMinPQ.empty 4)
        (spec.clientHistory (IndexedMinPQ.empty 4) clearedClient) := by
  have hS : Fits 10 (4 + space 4) := by decide
  have hK : Fits 10 20 := by decide
  let C := subroutineImpl hS hK
  have hm : ∀ a, Fits 10 (dirtyMemory a) := by
    intro a
    unfold dirtyMemory
    split_ifs <;> decide
  obtain ⟨y₀, he, _, hr₀, _, _⟩ := C.initClear_exec
    (Program.code.initRegs_bounded (by decide) (by decide) hm)
    (Program.code.initRegs_frontierReg 4 4) (Program.code.initRegs_params 4 4)
  have hrep : Representation.Rep 4 (show Fits 10 4 by decide) hK (IndexedMinPQ.empty 4) y₀ := by
    rw [subroutineImpl_toBase] at hr₀
    exact (subroutineBase_rep_iff hS hK _ _).mp hr₀
  have htime : C.initTime =
      2 * Initialize.realizes_reserve.factor + Initialize.realizes_metadata.factor := by
    rw [subroutineImpl_toBase, subroutineBase_initTime]
  have hspace : C.space = space 4 := by
    rw [subroutineImpl_toBase, subroutineBase_space]
  rw [htime, hspace] at he
  obtain ⟨y, tr, hex, _, ht⟩ := run_client_bound hS hK clearedClient hrep cleared_valid
  rw [cleared_result] at hex
  exact ⟨y₀, y, tr, he, hex, ht⟩

end

end WordRAMPriorityQueueTests

end WordRAMPriorityQueueSection

/-! ## WordRAMPriorityQueueDecode -/

section WordRAMPriorityQueueDecodeSection

/-! Concrete observations through the actual uniform heap ABI. Constant register vectors make
the decoding tests independent of private register geometry. These are decoder tests, not
assertions that a native operation produced the register values. -/

namespace CslibFrontierTests.WordRAMPriorityQueueDecode

open Cslib.WordRAM Cslib.DataStructure.PriorityQueue
open Cslib.DataStructure.PriorityQueue.WordRAM
open Cslib.DataStructure.PriorityQueue.BinaryHeap.Native

-- The actual code's zero flag ignores payload registers even with an empty handle universe.
example : Program.code.decode (n := 0) (K_max := 0) .extractMin (fun _ => 0) = some none :=
  PQCode.decode_extractMin_none _ _ rfl

example : Program.code.decode (n := 1) (K_max := 7) (.getKey 0) (fun _ => 0) = some none :=
  PQCode.decode_getKey_none _ _ _ rfl

-- Starting with garbage in every register, replacing only the flag by zero reports absence.
example : Program.code.decode (n := 0) (K_max := 7) .extractMin
    (Function.update (fun _ => 7) Program.code.outFlag 0) = some none :=
  PQCode.decode_extractMin_none _ _ (Function.update_self _ _ _)

-- Any nonzero flag is accepted; the maximal three-bit payload stays 7, with no successor shift.
example : Fits 3 7 ∧
    Program.code.decode (n := 1) (K_max := 7) (.getKey 0) (fun _ => 7) = some (some 7) :=
  ⟨by decide, PQCode.decode_getKey_some _ _ _ (by decide) rfl⟩

example : Program.code.decode (n := 2) (K_max := 1) .extractMin (fun _ => 1) =
    some (some ((1 : Fin 2), 1)) :=
  PQCode.decode_extractMin_some _ _ _ (by decide) rfl rfl

-- A present flag does not bypass the typed handle-range check.
example : Program.code.decode (n := 1) (K_max := 7) .extractMin (fun _ => 7) = none := by
  simp [PQCode.decode]

example : Program.code.decode (n := 0) (K_max := 1) .extractMin (fun _ => 1) = none := by
  simp [PQCode.decode]

example : Program.code.decode (n := 0) (K_max := 0) .isEmpty (fun _ => 0) = some false :=
  PQCode.decode_isEmpty _ _ rfl

example : Program.code.decode (n := 0) (K_max := 0) .isEmpty (fun _ => 1) = some true :=
  PQCode.decode_isEmpty _ _ rfl

end CslibFrontierTests.WordRAMPriorityQueueDecode

end WordRAMPriorityQueueDecodeSection
