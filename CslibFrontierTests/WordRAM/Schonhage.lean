/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

-- module: exempt (executable #guard interpreter checks)
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxBatch
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable.Flat
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.CallableBox.Pointer.Exec
import CslibFrontier.Computability.WordRAM.Structured.FastEval

set_option linter.hashCommand false
/-! ## WordRAMSchonhageBoxBatch -/

section WordRAMSchonhageBoxBatchSection

/-!
Actual complete batch executions: empty and repeated wanted arrays, distinct output
codes, signed values, cancellation, dirty workspace and a nonvacuous initialized
execution theorem. Every VM fixture builds its own real geometry and retained values.
-/


namespace CslibFrontierTests.WordRAMSchonhageBoxBatch

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxBatch

private def emptyCode : OutStr 0 := PrunedQuery.queryAt 0

-- A zero-length wanted array performs preparation and leaves the first result word untouched.
#guard match program.eval 24 1000
    (((State.init (input 0 0 ([] : List (OutStr 0)) (fun _ => 2) (fun _ => -3))).data).write
      (outputBase 0 0 0 0) 777) with
  | some (y, _) => y.regs Reg.next == queryBase 0 &&
      y.regs Reg.output == outputBase 0 0 0 0 && y.mem (outputBase 0 0 0 0) == 777
  | none => false

-- Repeated occurrences consume one constructed table and each receive their own answer word.
#guard match program.eval 24 1000
    (State.init (input 0 0 [emptyCode, emptyCode, emptyCode]
      (fun _ => 2) (fun _ => -3))).data with
  | some (y, _) => y.regs Reg.next == queryBase 0 + 3 &&
      y.regs Reg.output == memoryEnd 0 0 0 3 &&
      (List.range 3).all (fun i => y.mem (outputBase 0 0 0 3 + i) == encode (-6))
  | none => false

private def privateCodes : List (OutStr 1) :=
  [PrunedQuery.queryAt 0, PrunedQuery.queryAt 8, PrunedQuery.queryAt 0]

private def leftValues (i : Fin 10) : ℤ := if i.val = 0 then 2 else 5
private def rightValues (i : Fin 10) : ℤ := if i.val = 0 then -3 else 7

private def dirtyInput : Data registers :=
  let x := (State.init (input 0 0 privateCodes leftValues rightValues) : State registers).data
  { x with mem := fun p => if directoryBase 1 3 ≤ p then 777 else x.mem p }

-- Distinct private outputs and a repeated output retain their original order. Dirty
-- geometry, value, stack and result words are overwritten; the far sentinel is framed.
#guard match program.eval 24 1000 dirtyInput with
  | some (y, _) => y.mem (outputBase 1 0 0 3) == encode (-6) &&
      y.mem (outputBase 1 0 0 3 + 1) == encode 35 &&
      y.mem (outputBase 1 0 0 3 + 2) == encode (-6) &&
      y.mem 20000 == 777 &&
      (List.range (directoryBase 1 3)).all (fun p => y.mem p == dirtyInput.mem p)
  | none => false

private def innerCode : OutStr 1 := PrunedQuery.queryAt 9
private def cancellingRight (i : Fin 10) : ℤ :=
  if i.val = 0 then -3 else if i.val = 1 then 3 else 0

-- Both repeated inner queries sum signed nonzero terms to zero. Threshold zero uses
-- retained starred values; threshold one exercises low products and singleton table reads.
#guard match program.eval 24 1000
    (State.init (input 1 0 [innerCode, innerCode] (fun _ => 1) cancellingRight)).data with
  | some (y, _) => y.mem (outputBase 1 1 0 2) == encode 0 &&
      y.mem (outputBase 1 1 0 2 + 1) == encode 0
  | none => false

#guard match program.eval 24 1000
    (State.init (input 1 1 [innerCode, innerCode] (fun _ => 1) cancellingRight)).data with
  | some (y, _) => y.mem (outputBase 1 1 1 2) == encode 0 &&
      y.mem (outputBase 1 1 1 2 + 1) == encode 0
  | none => false

private def depthTwoCodes : List (OutStr 2) :=
  [PrunedQuery.queryAt 9, PrunedQuery.queryAt 90, PrunedQuery.queryAt 9]

private def depthTwoRight (i : Fin 100) : ℤ := if i.val = 0 then -3 else i.val

-- Different inner-coordinate positions exercise real least-significant-first code loads.
-- This fixture constructs the entire depth-two geometry/value table once for all three queries.
#guard match program.eval 24 1000
    (State.init (input 1 1 depthTwoCodes (fun _ => 1) depthTwoRight)).data with
  | some (y, _) => y.mem (outputBase 2 1 1 3) == encode 42 &&
      y.mem (outputBase 2 1 1 3 + 1) == encode 447 &&
      y.mem (outputBase 2 1 1 3 + 2) == encode 42
  | none => false

-- Every original-input fit and magnitude premise is discharged for a nonzero signed batch.
example : ∃ y : Data registers,
    ExecWithin 24 program
      (State.init (input 0 0 [emptyCode, emptyCode] (fun _ => 2) (fun _ => -3))).data y
      (preparationTime 0 0 0 + queryTime 0 0 [emptyCode, emptyCode]) ∧
    y.mem (outputBase 0 0 0 2) = encode (-6) ∧
    y.mem (outputBase 0 0 0 2 + 1) = encode (-6) ∧
    y.regs Reg.output = memoryEnd 0 0 0 2 := by
  obtain ⟨_, y, he, _, _, _, _, hy, hv, _⟩ :=
    exec_input (w := 22) (L := 0) (m := 0) (t := 0) (A := 2) (B := 3)
      (by decide) [emptyCode, emptyCode] (by
        intro η hη
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hη
        rcases hη with rfl | rfl <;> decide +kernel)
      (fun _ => 2) (fun _ => -3)
      (by intro i; decide +kernel) (by intro i; decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hvalue : BoxQuery.queryValue 0 0 emptyCode (fun _ => 2) (fun _ => -3) = -6 := by
    decide +kernel
  have h0 := hv ⟨0, by decide⟩
  have h1 := hv ⟨1, by decide⟩
  change y.mem (outputBase 0 0 0 2 + 0) =
    encode (BoxQuery.queryValue 0 0 emptyCode (fun _ => 2) (fun _ => -3)) at h0
  change y.mem (outputBase 0 0 0 2 + 1) =
    encode (BoxQuery.queryValue 0 0 emptyCode (fun _ => 2) (fun _ => -3)) at h1
  exact ⟨y, he, by simpa only [Nat.add_zero, hvalue] using h0,
    by simpa only [hvalue] using h1, hy⟩

-- Even an empty batch has a fully admitted same-state prefix and charged halt at its
-- exact minimum width; the scalar return is the exclusive answer-array end.
example : ∃ (y : Data registers) (n : ℕ),
    Runs (admissionWidth 0 0 0 0 0 0) (program.program Reg.output)
      (State.init (input 0 0 ([] : List (OutStr 0)) (fun _ => 0) (fun _ => 0)))
      ⟨program.size, y⟩ n ∧
    Executes (admissionWidth 0 0 0 0 0 0) (program.program Reg.output)
      (State.init (input 0 0 ([] : List (OutStr 0)) (fun _ => 0) (fun _ => 0)))
      (memoryEnd 0 0 0 0) (n + 1) ∧
    y.regs Reg.output = memoryEnd 0 0 0 0 := by
  obtain ⟨_, y, n, _, hp, he, _, ho, _⟩ :=
    runs_wide (W := admissionWidth 0 0 0 0 0 0) (L := 0) (m := 0) (t := 0)
      (A := 0) (B := 0) (by decide) [] (by simp)
      (fun _ => 0) (fun _ => 0) (by intro i; decide +kernel)
      (by intro i; decide +kernel) le_rfl
  exact ⟨y, n, hp, he, ho⟩

-- Canonical depth-zero encodings connect repeated native answers to the original
-- bilinear product, with every encoding, magnitude and width premise discharged.
example : ∃ (y : Data registers) (n : ℕ),
    Runs 32 (program.program Reg.output)
      (State.init (input 0 0 [emptyCode, emptyCode] (fun _ => 2) (fun _ => -3)))
      ⟨program.size, y⟩ n ∧
    Executes 32 (program.program Reg.output)
      (State.init (input 0 0 [emptyCode, emptyCode] (fun _ => 2) (fun _ => -3)))
      (memoryEnd 0 0 0 2) (n + 1) ∧
    y.mem (outputBase 0 0 0 2) = encode (-6) ∧
    y.mem (outputBase 0 0 0 2 + 1) = encode (-6) := by
  obtain ⟨_, y, n, _, hp, he, _, hv, _⟩ :=
    runs_bilinear (W := 32) (L := 0) (m := 0) (t := 0) (A := 2) (B := 3)
      (by decide) (by decide) [emptyCode, emptyCode] (by
        intro η hη
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hη
        rcases hη with rfl | rfl <;> decide +kernel)
      (fun _ => 2) (fun _ => -3) (fun _ => 2) (fun _ => -3)
      (by intro τ; decide +kernel +revert) (by intro τ; decide +kernel +revert)
      (by intro i; decide +kernel) (by intro i; decide +kernel) (by decide +kernel)
  have hvalue : bilinearProduct (fun _ : LeftStr 0 => 2) (fun _ => -3) emptyCode = -6 := by
    decide +kernel
  have h0 := hv ⟨0, by decide⟩
  have h1 := hv ⟨1, by decide⟩
  change y.mem (outputBase 0 0 0 2 + 0) =
    encode (bilinearProduct (fun _ : LeftStr 0 => 2) (fun _ => -3) emptyCode) at h0
  change y.mem (outputBase 0 0 0 2 + 1) =
    encode (bilinearProduct (fun _ : LeftStr 0 => 2) (fun _ => -3) emptyCode) at h1
  exact ⟨y, n, hp, he, by simpa only [Nat.add_zero, hvalue] using h0,
    by simpa only [hvalue] using h1⟩

end CslibFrontierTests.WordRAMSchonhageBoxBatch

end WordRAMSchonhageBoxBatchSection

/-! ## WordRAMSchonhageBoxProduct -/

section WordRAMSchonhageBoxProductSection

/-!
Complete native routed box-product regressions. Original matrices and coordinates are
routed and encoded by the real producers, one shared geometry is built, and every tile
runs the retained-value/sparse-query kernels. Input restoration includes the ordinary
appended threshold and native length header.
-/


namespace CslibFrontierTests.WordRAMSchonhageBoxProduct

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct

private def X : Matrix (Fin 2) (Fin (D 0)) ℤ := fun i _ => ![-3, 4] i
private def Y : Matrix (Fin (D 0)) (Fin 2) ℤ := fun _ j => ![2, -5] j
private def queries : List (Fin 2 × Fin 2) := [(1, 0), (0, 1), (1, 0), (0, 0)]

private def dirtyInput : Data 160 :=
  let x := (State.init (input false 0 0 X Y queries) : State 160).data
  { x with mem := fun p =>
      if QueriedProduct.inputEnd 0 2 queries.length < p then 777 else x.mem p }

-- Four different tiles reuse one real geometry; request order and repetitions survive.
-- Every original word is restored, and a far dirty sentinel lies outside the allocation.
#guard match (program false).eval 64 10000 dirtyInput with
  | some (y, _) =>
      y.mem (QueriedProduct.outputBase 0 0 2 4) == encode 8 &&
      y.mem (QueriedProduct.outputBase 0 0 2 4 + 1) == encode 15 &&
      y.mem (QueriedProduct.outputBase 0 0 2 4 + 2) == encode 8 &&
      y.mem (QueriedProduct.outputBase 0 0 2 4 + 3) == encode (-6) &&
      y.mem 100000 == 777 &&
      (List.range (QueriedProduct.inputEnd 0 2 4 + 1)).all
        (fun p => y.mem p == dirtyInput.mem p)
  | none => false

private def emptyX : Matrix (Fin 0) (Fin (D 0)) ℤ := fun i _ => Fin.elim0 i
private def emptyY : Matrix (Fin (D 0)) (Fin 0) ℤ := fun _ j => Fin.elim0 j

-- With no bands or wanted coordinates, the tile loop exits before any division by zero.
#guard match (program false).eval 64 10000
    (State.init (input false 0 0 emptyX emptyY [])).data with
  | some (y, _) => y.regs QueriedProduct.Reg.index == 0 &&
      y.mem (QueriedProduct.inputEnd 0 0 0) == 0
  | none => false

private def innerX : Matrix (Fin 1) (Fin (D 1)) ℤ := fun _ k => ![1, -2, 3, 0] k
private def innerY : Matrix (Fin (D 1)) (Fin 1) ℤ := fun k _ => ![4, 5, -1, 2] k

-- Positive depth and signed cancellation, using retained starred values at threshold zero.
#guard match (program false).eval 64 10000
    (State.init (input false 1 0 innerX innerY [(0, 0), (0, 0)])).data with
  | some (y, _) => y.mem (QueriedProduct.outputBase 1 1 1 2) == encode (-9) &&
      y.mem (QueriedProduct.outputBase 1 1 1 2 + 1) == encode (-9) &&
      y.mem (QueriedProduct.inputEnd 1 1 2) == 0
  | none => false

-- The same source product through low-order multiplication and singleton box lookups.
#guard match (program false).eval 64 10000
    (State.init (input false 1 1 innerX innerY [(0, 0)])).data with
  | some (y, _) => y.mem (QueriedProduct.outputBase 1 1 1 1) == encode (-9) &&
      y.mem (QueriedProduct.inputEnd 1 1 1) == 1
  | none => false

private def rawX : Matrix (Fin 2) (Fin (D 0)) ℤ := fun i _ => ![1, 0] i
private def rawY : Matrix (Fin (D 0)) (Fin 2) ℤ := fun _ j => ![0, 1] j

-- Actual raw-word conversion is part of the native program, as needed by the ET frontend.
#guard match (program true).eval 64 10000
    (State.init (input true 0 0 rawX rawY [(0, 1), (1, 0), (0, 1)])).data with
  | some (y, _) => y.mem (QueriedProduct.outputBase 0 0 2 3) == encode 1 &&
      y.mem (QueriedProduct.outputBase 0 0 2 3 + 1) == encode 0 &&
      y.mem (QueriedProduct.outputBase 0 0 2 3 + 2) == encode 1
  | none => false

-- Original signed matrices, four raw coordinate occurrences and every admission premise
-- instantiate the finite thin-product endpoint. Prefix, halt, charge and answers share y.
example : ∃ (y : Data 160) (n : ℕ),
    n + 1 ≤ 10485760 ∧
    Runs 64 ((program false).program QueriedProduct.Reg.output)
      (State.init (input false 0 0 X Y queries)) ⟨(program false).size, y⟩ n ∧
    Executes 64 ((program false).program QueriedProduct.Reg.output)
      (State.init (input false 0 0 X Y queries)) (QueriedProduct.outputBase 0 0 2 4) (n + 1) ∧
    y.mem (QueriedProduct.outputBase 0 0 2 4) = encode 8 ∧
    y.mem (QueriedProduct.outputBase 0 0 2 4 + 3) = encode (-6) ∧
    y.mem 0 = (input false 0 0 X Y queries).length := by
  obtain ⟨_, y, n, hn, hp, he, _, hv, hf⟩ :=
    runs_thin (W := 64) (k := 0) (N := 2) (A := 5) false X Y queries
      (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hn' : n + 1 ≤ 10485760 := by
    norm_num [D] at hn
    exact_mod_cast hn
  have h0 := hv ⟨0, by decide⟩
  have h3 := hv ⟨3, by decide⟩
  have v0 : (X * Y) (queries.get ⟨0, by decide⟩).1 (queries.get ⟨0, by decide⟩).2 = 8 := by
    decide +kernel
  have v3 : (X * Y) (queries.get ⟨3, by decide⟩).1 (queries.get ⟨3, by decide⟩).2 = -6 := by
    decide +kernel
  refine ⟨y, n, hn', hp, he, ?_, ?_, ?_⟩
  · simpa only [v0, Fin.val_zero, Nat.add_zero, Nat.mul_zero,
      show queries.length = 4 from rfl] using h0
  · simpa only [v3, Nat.mul_zero, show queries.length = 4 from rfl] using h3
  · rw [hf 0 (by unfold QueriedProduct.inputEnd; omega)]
    rfl

-- Empty matrices and requests also instantiate the complete minimum-width initialized run.
example : ∃ (y : Data 160) (n : ℕ),
    Runs (admissionWidth 0 0 0 0 0 0) ((program false).program QueriedProduct.Reg.output)
      (State.init (input false 0 0 emptyX emptyY [])) ⟨(program false).size, y⟩ n ∧
    Executes (admissionWidth 0 0 0 0 0 0)
      ((program false).program QueriedProduct.Reg.output)
      (State.init (input false 0 0 emptyX emptyY [])) (QueriedProduct.outputBase 0 0 0 0) (n + 1) ∧
    y.mem (QueriedProduct.inputEnd 0 0 0) = 0 := by
  obtain ⟨_, y, n, _, hp, he, _, _, hf⟩ :=
    runs_wide (W := admissionWidth 0 0 0 0 0 0) (L := 0) (m := 0) (t := 0) (A := 0)
      (by decide) (by decide) false emptyX emptyY []
      (by intro i; exact Fin.elim0 i) (by intro _ j; exact Fin.elim0 j) (by simp) le_rfl
  refine ⟨y, n, hp, he, ?_⟩
  rw [hf _ (by simp only [List.length_nil]; omega)]
  exact input_threshold false emptyX emptyY []

end CslibFrontierTests.WordRAMSchonhageBoxProduct

end WordRAMSchonhageBoxProductSection

/-! ## WordRAMSchonhageBoxTable -/

section WordRAMSchonhageBoxTableSection

/-!
Actual native constructor/lookup regressions. These execute code from State.init and
check observable words, including dirty scratch and invalid directory slots. They do
not replace the general execution, finite-meaning, frame or resource proofs.
-/


namespace CslibFrontierTests.WordRAMSchonhageBoxTable

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable

private def a (u : LeftStr 1) : ℤ :=
  match u 0 with
  | .x i => ![1, 2, -1] i
  | .p i j => !![-3, 2; 0, 5] i j

private def b (u : RightStr 1) : ℤ :=
  match u 0 with
  | .y j => ![3, -2, 1] j
  | .q i j => !![2, -1; 4, 0] i j

private def leftValues (i : Fin 10) : ℤ := encodeLeft (fun _ : Fin 1 =>
  Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Encoding.termDigits i) a

private def rightValues (i : Fin 10) : ℤ := encodeRight (fun _ : Fin 1 =>
  Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Encoding.termDigits i) b

-- The only depth-zero cube is a fully fixed empty leaf; both signed reads are real.
#guard match program.eval 12 100 ((State.init (input 0 0 0 (fun _ => 2) (fun _ => -3))).data) with
  | some (y, _) => y.regs Reg.count == 1 && y.mem (y.regs Reg.values) == encode (-6)
  | none => false

-- Complete memoized construction, with one shared starred box after ten fixed leaves.
private def signedState : Data registers :=
  let x := (State.init (input 1 1 0 leftValues rightValues) : State registers).data
  { x with mem := fun a => if 24 ≤ a ∧ a < 88 then 99 else if a = 88 then 777 else x.mem a }

#guard match program.eval 16 10000 signedState with
  | some (y, _) => y.regs Reg.count == 11 && y.regs Reg.values == 77 &&
      y.mem 86 == encode (-4) && y.mem 87 == encode (-8) && y.mem 88 == 777 &&
      (List.range 24).all (fun a => y.mem a == signedState.mem a) &&
      (List.range 9).all (fun i => y.mem (34 + i) == 0)
  | none => false

private def request : Code .standard registers :=
  .seq program (.seq (ram[ Reg.cube ← #100 ]) lookup)

private def queryState (digits : List ℕ) : Data registers :=
  { signedState with mem := fun a =>
      if 100 ≤ a then digits[a - 100]?.getD 0 else signedState.mem a }

-- Real lookup reads the computed compact table, including the digit-nine child of the sum.
#guard match request.eval 16 10000 (queryState [10]) with
  | some (y, _) => y.regs Reg.found == 1 && y.regs Reg.answer == encode (-8) && y.mem 88 == 777
  | none => false

-- Out-of-alphabet words are rejected by actual code before digit multiplication.
#guard match request.eval 16 10000 (queryState [999]) with
  | some (y, _) => y.regs Reg.found == 0 && y.regs Reg.answer == 0
  | none => false

-- At threshold m, only the nine non-P0 fixed leaves remain; a star is rejected.
#guard match program.eval 16 10000
    ((State.init (input 1 1 1 leftValues rightValues)).data) with
  | some (y, _) => y.regs Reg.count == 9 && y.regs Reg.values == 61 && y.mem 33 == 0
  | none => false

#guard match request.eval 16 10000 ((queryState [10]).write 3 1) with
  | some (y, _) => y.regs Reg.found == 0 && y.regs Reg.answer == 0
  | none => false

private def depthTwoState (digits : List ℕ) : Data registers :=
  let x := (State.init (input 2 2 0 (fun _ => 1) (fun _ => 1)) : State registers).data
  { x with mem := fun p => if 204 ≤ p ∧ p < 984 then 99 else
      if p = 1050 then 777 else if 1100 ≤ p then digits[p - 1100]?.getD 0 else x.mem p }

private def depthTwoRequest : Code .standard registers :=
  .seq program (.seq (ram[ Reg.cube ← #1100 ]) lookup)

-- Both star layers use real earlier ranks; the full two-star cube sums 100 leaf products.
#guard match depthTwoRequest.eval 20 10000 (depthTwoState [10, 10]) with
  | some (y, _) => y.regs Reg.count == 120 && y.regs Reg.values == 864 &&
      y.regs Reg.found == 1 && y.regs Reg.answer == encode 100 && y.mem 1050 == 777
  | none => false

#guard match depthTwoRequest.eval 20 10000 (depthTwoState [10, 9]) with
  | some (y, _) => y.regs Reg.found == 1 && y.regs Reg.answer == encode 10
  | none => false

-- Reversing those symbols puts a fixed P0 below a star and is not a canonical box.
#guard match depthTwoRequest.eval 20 10000 (depthTwoState [9, 10]) with
  | some (y, _) => y.regs Reg.found == 0 && y.regs Reg.answer == 0 && y.mem 1050 == 777
  | none => false

-- Fully admitted compilation client: the observed word belongs to the same native
-- pre-halt witness as the initialized prefix and charged halt.
example : ∃ y n,
    Runs 20 (program.program Reg.values) (State.init (input 0 0 0 (fun _ => 2) (fun _ => -3)))
      ⟨program.size, y⟩ n ∧
    Executes 20 (program.program Reg.values)
      (State.init (input 0 0 0 (fun _ => 2) (fun _ => -3))) (valueBase 0 0 0) (n + 1) ∧
    n + 1 ≤ timeBound 0 0 0 ∧ y.mem (y.regs Reg.values) = encode (-6) := by
  obtain ⟨_, y, n, hn, hr, he, _, _, _, _, _, hV, _, _, hvalues, _⟩ :=
    runs_wide (A := 2) (B := 3) (fun _ : Fin 1 => (2 : ℤ)) (fun _ => (-3 : ℤ))
      (by decide) (by decide) (by decide : admissionWidth 0 0 0 2 3 ≤ 20)
  refine ⟨y, n, hr, he, hn, ?_⟩
  have hv := hvalues 0 (by decide) (by decide)
  have hvalue : slotValue (fun _ : Leaf 0 => (2 : ℤ)) (fun _ => (-3 : ℤ)) 0 = -6 :=
    by decide
  rw [hV]
  simpa only [Nat.count_zero, Nat.add_zero, hvalue] using hv

private theorem left_magnitude : ∀ i, (leftValues i).natAbs ≤ 20 := by decide
private theorem right_magnitude : ∀ i, (rightValues i).natAbs ≤ 20 := by decide

-- Positive depth has a real ten-child sum. All hypotheses of the general native
-- constructor are discharged, including the original-array bounds and width.
example : ∃ y n,
    Runs 20 (program.program Reg.values) (State.init (input 1 1 0 leftValues rightValues))
      ⟨program.size, y⟩ n ∧
    Executes 20 (program.program Reg.values) (State.init (input 1 1 0 leftValues rightValues))
      77 (n + 1) ∧ n + 1 ≤ timeBound 1 1 0 ∧
    y.regs Reg.count = 11 ∧ y.regs Reg.values = 77 ∧ y.mem 87 = encode (-8) := by
  obtain ⟨_, y, n, hn, hr, he, _, _, _, _, _, hV, hK, _, hvalues, _⟩ :=
    runs_wide leftValues rightValues left_magnitude right_magnitude
      (by decide : admissionWidth 1 1 0 20 20 ≤ 20)
  have hbase : valueBase 1 1 0 = 77 := by decide
  have hcard : (boxes 1 1 0).card = 11 := by decide
  have hv := hvalues 19 (by decide) (by decide)
  have hindex : valueBase 1 1 0 + Nat.count (Eligible 1 1) 19 = 87 := by decide
  have hvalue : slotValue
      (fun τ : Leaf 1 => leftValues
        (Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Encoding.leafIndex τ))
      (fun τ : Leaf 1 => rightValues
        (Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Encoding.leafIndex τ)) 19 = -8 :=
    by decide
  refine ⟨y, n, hr, by simpa only [hbase] using he, hn,
    hK.trans hcard, hV.trans hbase, ?_⟩
  simpa only [hindex, hvalue] using hv

private def lookupCaller (y : Data registers) : Data registers :=
  (y.set Reg.cube 100).write 100 10

-- A genuine callable lookup consumes the table produced by the same initialized
-- constructor witness. Only the new query word and its pointer are supplied by the caller.
example : ∃ y n z,
    Runs 20 (program.program Reg.values) (State.init (input 1 1 0 leftValues rightValues))
      ⟨program.size, y⟩ n ∧
    Executes 20 (program.program Reg.values) (State.init (input 1 1 0 leftValues rightValues))
      77 (n + 1) ∧
    ExecWithin 20 lookup (lookupCaller y) z 50 ∧ z.regs Reg.found = 1 ∧
      z.regs Reg.answer = encode (-8) ∧ z.mem = (lookupCaller y).mem := by
  obtain ⟨_, y, n, _, hr, he, _, yL, yH, yT, yD, yV, _, hdir, hvalues, _⟩ :=
    runs_wide leftValues rightValues left_magnitude right_magnitude
      (by decide : admissionWidth 1 1 0 20 20 ≤ 20)
  let π : Cube 1 := fun _ => .star
  let encA (τ : Leaf 1) := leftValues
    (Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Encoding.leafIndex τ)
  let encB (τ : Leaf 1) := rightValues
    (Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Encoding.leafIndex τ)
  have hbase : valueBase 1 1 0 = 77 := by decide
  have hmem (q : ℕ) (hq : q ≠ 100) : (lookupCaller y).mem q = y.mem q := by
    simp only [lookupCaller, Data.write_mem, Data.set_mem, Function.update_of_ne hq]
  obtain ⟨z, hz, hzm, hfound, hanswer, _⟩ := exec_lookup (lookupCaller y) π encA encB
    (by decide : IsBox 1 0 π)
    (by simpa [lookupCaller, Reg.levels, Reg.cube] using yL)
    (by simpa [lookupCaller, Reg.height, Reg.cube] using yH)
    (by simpa [lookupCaller, Reg.span, Reg.cube] using yT)
    (by simp [lookupCaller])
    (by simpa [lookupCaller, Reg.directory, Reg.cube, directoryBase] using yD)
    (by simpa [lookupCaller, Reg.values, Reg.cube, hbase] using yV)
    (fun i hi => by
      have hi0 : i = 0 := by omega
      subst i
      simp [lookupCaller, rawCubeDigit, cubeDigit, π])
    (fun s hs => by
      rw [hmem _ (by omega)]
      simpa [directoryBase] using hdir s hs)
    (fun s hs hv => by
      have hc : Nat.count (Eligible 1 1) s ≤ s := Nat.count_le _
      rw [hmem _ (by
        change 77 + Nat.count (Eligible 1 1) s ≠ 100
        change s < 20 at hs
        omega)]
      simpa only [hbase, encA, encB] using hvalues s hs hv)
    (by decide : Fits 20 (100 + 24 + 77 + (1 - 0 + 1) * 10 ^ 1 + 10 ^ 1 + 1 + 30))
  have hvalue : boxValue encA encB π.starLevels.card π = -8 := by decide
  exact ⟨y, n, z, hr, by simpa only [hbase] using he, hz, hfound,
    by simpa only [hvalue] using hanswer, hzm⟩

end CslibFrontierTests.WordRAMSchonhageBoxTable

end WordRAMSchonhageBoxTableSection

/-! ## WordRAMSchonhagePointerBox -/

section WordRAMSchonhagePointerBoxSection

-- VM fixtures check adapters; the symbolic endpoint separately checks admitted geometry.

namespace CslibFrontierTests.WordRAMSchonhagePointerBox

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage

private def physical : ℕ := 2 ^ 400
private def base : ℕ := physical + 100
private def left : ℕ := physical + 10
private def right : ℕ := physical + 20
private def queries : ℕ := physical + 30
private def X : Matrix (Fin 1) (Fin (D 0)) ℤ := fun _ _ => 1
private def Y : Matrix (Fin (D 0)) (Fin 1) ℤ := fun _ _ => 1
private def requests (Q : ℕ) : List (Fin 1 × Fin 1) := List.replicate Q (0, 0)

private def initial (Q : ℕ) (leftWord rightWord : ℕ := 1) : Data 173 :=
  let original := (State.init (BoxProduct.input true 0 0 X Y (requests Q)) : State 160).data
  let M := CallableProduct.windowSize 1 Q
  let I := QueriedProduct.inputEnd 0 1 Q
  let mem := fun a =>
    if a = left then leftWord else if a = right then rightWord else
    if queries ≤ a ∧ a < queries + 2 * Q then 0 else
    if base ≤ a ∧ a < base + 5 then original.mem (a - base) else
    if a = base + I then 0 else
    if base ≤ a ∧ a < base + M then 2 * M + 27 else
    if a = base + M then 91 else 0
  let x : Data 173 := ⟨fun _ => 777, mem⟩
  x.set PointerBoxProduct.Reg.base base |>.set PointerBoxProduct.Reg.left left |>.set
    PointerBoxProduct.Reg.right right |>.set PointerBoxProduct.Reg.queries queries

private def observe (Q : ℕ) (leftWord rightWord : ℕ := 1) : Option (List ℕ × Bool) :=
  let x := initial Q leftWord rightWord
  (PointerBoxProduct.program.eval 1024 1024 x).map fun (y, _) =>
    let out := y.regs (PointerBoxProduct.callableBank CallableProduct.Reg.result)
    ((List.range Q).map (fun i => y.mem (out + i)),
      decide (out = base + QueriedProduct.outputBase 0 0 1 Q ∧
        y.mem left = leftWord ∧ y.mem right = rightWord ∧
        (∀ i < 2 * Q, y.mem (queries + i) = x.mem (queries + i)) ∧
        y.regs PointerBoxProduct.Reg.left = left ∧
        y.regs PointerBoxProduct.Reg.right = right ∧
        y.regs PointerBoxProduct.Reg.queries = queries ∧
        y.mem (base + CallableProduct.windowSize 1 Q) = 91 ∧
        y.mem (base + QueriedProduct.inputEnd 0 1 Q) = 0 ∧
        y.mem (base + 5) = leftWord ∧ y.mem (base + 6) = rightWord))

-- External pointers exceed the actual virtual modulus; source and physical offsets differ.
example : CallableProduct.windowSize 1 3 < left := by decide +kernel

-- Actual raw one/one multiplication returns exact Signed.encode 1 = 2, in duplicate order.
#guard observe 3 == some ([2, 2, 2], true)
#guard observe 1 1 0 == some ([0], true)
#guard observe 0 == some ([], true)

-- Reuse the same dirty private window after changing the occurrence count.
private def reuse : Option (List ℕ × Bool) := do
  let (first, _) ← PointerBoxProduct.program.eval 1024 1024 (initial 3)
  let fresh := initial 1 0 1
  let x : Data 173 := ⟨fresh.regs, fun a =>
    if base ≤ a ∧ a < base + CallableProduct.windowSize 1 1 ∧
        ¬(a < base + 5 ∨ a = base + QueriedProduct.inputEnd 0 1 1)
      then first.mem a else fresh.mem a⟩
  let (y, _) ← PointerBoxProduct.program.eval 1024 1024 x
  let out := y.regs (PointerBoxProduct.callableBank CallableProduct.Reg.result)
  pure ([y.mem out], decide (y.mem left = 0 ∧ y.mem right = 1 ∧
    y.mem queries = 0 ∧ y.mem (queries + 1) = 0))

#guard reuse == some ([0], true)

-- Distinct coordinates distinguish occurrence order from a grouped or deduplicated answer list.
private def mixed : Option (List ℕ × Bool) :=
  let qs : List (Fin 2 × Fin 2) := [(1, 0), (0, 1), (1, 0)]
  let X : Matrix (Fin 2) (Fin (D 0)) ℤ := fun i _ => if i = 0 then 1 else 0
  let Y : Matrix (Fin (D 0)) (Fin 2) ℤ := fun _ j => if j = 1 then 1 else 0
  let original := (State.init (BoxProduct.input true 0 0 X Y qs) : State 160).data
  let M := CallableProduct.windowSize 2 3
  let I := QueriedProduct.inputEnd 0 2 3
  let words := [1, 0, 0, 1, 1, 0]
  let mem := fun a =>
    if a = left then 1 else if a = left + 1 then 0 else
    if a = right then 0 else if a = right + 1 then 1 else
    if queries ≤ a ∧ a < queries + 6 then words.getD (a - queries) 0 else
    if base ≤ a ∧ a < base + 5 then original.mem (a - base) else
    if a = base + I then 0 else
    if base ≤ a ∧ a < base + M then 2 * M + 27 else 0
  let x : Data 173 := ⟨fun _ => 777, mem⟩
  let x := x.set PointerBoxProduct.Reg.base base |>.set PointerBoxProduct.Reg.left left |>.set
    PointerBoxProduct.Reg.right right |>.set PointerBoxProduct.Reg.queries queries
  (PointerBoxProduct.program.eval 1024 1024 x).map fun (y, _) =>
    let out := y.regs (PointerBoxProduct.callableBank CallableProduct.Reg.result)
    ((List.range 3).map (fun i => y.mem (out + i)),
      decide (y.mem (base + 5) = 1 ∧ y.mem (base + 6) = 0 ∧
        y.mem (base + 7) = 0 ∧ y.mem (base + 8) = 1) &&
        (List.range 6).all (fun i => y.mem (queries + i) == words.getD i 0))

#guard mixed == some ([0, 2, 0], true)

end CslibFrontierTests.WordRAMSchonhagePointerBox

end WordRAMSchonhagePointerBoxSection
