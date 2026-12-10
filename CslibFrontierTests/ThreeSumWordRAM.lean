/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.ThreeSum.Cell
import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.Count
import CslibFrontier.Algorithms.WordRAM.ThreeSum.Fill
import CslibFrontier.Algorithms.WordRAM.ThreeSum.Host.ExecuteAt
meta import CslibFrontier.Algorithms.WordRAM.ThreeSum.Host.ExecuteAt
import CslibFrontier.Algorithms.WordRAM.ThreeSum.Host.Slow
meta import CslibFrontier.Algorithms.WordRAM.ThreeSum.Host.Slow
import CslibFrontier.Algorithms.WordRAM.ThreeSum.Weight
import Mathlib.Tactic.IntervalCases

/-!
# Word-RAM 3SUM reduction, kernel, histogram, and host-caller tests

Concrete executable Word-RAM regressions covering Convolution-3SUM weight storage, matrix cell
and fill builders, Chan–He residue/histogram/count kernels, and finite host/callee execution.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ThreeSumWordRAM

open Cslib
open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.WordRAM
open Cslib.Algorithms.WordRAM.ThreeSum

/-! ### Convolution-3SUM graph weights and `Weight.store` -/

section WeightSection

open Algorithms.ThreeSum
open Algorithms.ExactTriangle (HasZeroTriangle)

private def values (i : ℕ) : ℤ := [9, -2, -4].getD i 0

example :
    Convolution 3 values ∧
    (¬∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ values i + values j + values k = 0) ∧
    Convolution 3 (fun i => if i = 0 then 0 else 1) ∧
    HasZeroTriangle (fun _ _ : Fin 1 => -2) (fun _ _ => 3) (fun _ _ => -1) ∧
    ¬HasZeroTriangle (fun _ _ : Fin 1 => 1) (fun _ _ => 1) (fun _ _ => 1) ∧
    weightAB 3 values 19 (0 : Fin 2) 1 = -2 ∧
    weightBC 3 2 values 19 (1 : Fin 2) 0 = -2 ∧
    weightAC 3 2 values 19 (0 : Fin 2) 0 = 4 ∧
    (¬Convolution 1 (fun _ => 1) ∧ HasZeroTriangle
      (weightAB (t := 2) 1 (fun _ => 1) 0) (weightBC 1 3 (fun _ => 1) 0)
      (weightAC 1 3 (fun _ => 1) 0)) := by
  refine ⟨⟨1, 1, by decide, by decide⟩, by decide, ⟨0, 0, by decide, by decide⟩,
    ⟨0, 0, 0, by decide⟩, fun ⟨_, _, _, h⟩ => (by decide : (1 : ℤ) + 1 + 1 ≠ 0) h,
    by decide, by decide, by decide,
    fun ⟨_, _, _, h⟩ => (by decide : (1 : ℤ) + 1 ≠ 1) h, ⟨1, 1, 1, by decide⟩⟩

private def weightArgs (z fill : ℤ) (d : ℕ := 20) : WordRAM.Data 14 :=
  ⟨fun i => if i.val = 9 then encode z else if i.val = 10 then 3
    else if i.val = 11 then 5 else if i.val = 12 then encode fill
    else if i.val = 13 then d else 37,
    fun a => if 5 ≤ a ∧ a < 8 then encode (values (a - 5)) else 41⟩

example :
    WordRAM.run 8 ((Weight.store false).program result) 50 ⟨0, weightArgs 1 19⟩ = some (5, 13) ∧
    WordRAM.run 8 ((Weight.store false).program result) 50 ⟨0, weightArgs (-1) 19⟩ = some (38, 12) ∧
    WordRAM.run 8 ((Weight.store true).program result) 50 ⟨0, weightArgs 2 (-19)⟩ = some (8, 26) ∧
    WordRAM.run 8 ((Weight.store true).program result) 50 ⟨0, weightArgs 4 (-19)⟩ = some (38, 26) ∧
    (WordRAM.Code.eval 8 0 (Weight.store true) (weightArgs (-1) 0)).map
      (fun yn => yn.1.mem 20) = some 0 ∧
    (WordRAM.Code.eval 8 0 (Weight.store true) (weightArgs (-1) (-32))).map
      (fun yn => yn.1.mem 20) = some 64 ∧
    (WordRAM.Code.eval 8 0 (Weight.store true) (weightArgs 0 (-19) 5)).map
      (fun yn => (yn.1.mem 5, yn.1.mem 6)) = some (19, 5) := by decide

example : ∃ y, WordRAM.ExecWithin 8 (Weight.store true) (weightArgs 2 (-19)) y 28 ∧
    y.mem 20 = encode (weightAC 3 2 values 19 (0 : Fin 2) 0) ∧
    y.mem 6 = encode (-2) ∧ y.regs Weight.dest = 20 := by
  obtain ⟨y, he, hm, hr⟩ := Weight.exec_store (w := 6) (N := 3) (b := 5) (d := 20)
    (μ := values) (fill := -19) (z := 2) true (weightArgs 2 (-19))
    rfl rfl rfl rfl rfl (by
      intro i hi
      have h : 5 ≤ 5 + i ∧ 5 + i < 8 := by omega
      simp only [weightArgs, h, true_and, ↓reduceIte, Nat.add_sub_cancel_left])
    (by decide) (by decide)
    (by
      intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide)
    (by decide)
  exact ⟨y, he, by rw [hm]; rfl, by rw [hm]; rfl, hr Weight.dest (by decide)⟩

/-! ### Cell and Fill matrix builders -/

private def cellArgs (q s : ℕ) : WordRAM.Data 28 :=
  ⟨fun i => if i.val = 10 then 3 else if i.val = 11 then 5
    else if i.val = 12 then encode 19 else if i.val = 14 then q
    else if i.val = 15 then 2 else if i.val = 16 then s
    else if i.val = 17 then 20 else if i.val = 18 then 24
    else if i.val = 19 then 28 else 37,
    fun a => if 5 ≤ a ∧ a < 8 then encode (values (a - 5)) else 41⟩

example :
    (WordRAM.Code.eval 8 0 Cell.step (cellArgs 0 2)).map
      (fun yn => (yn.1.mem 20, yn.1.mem 24, yn.1.mem 28)) = some (18, 9, 8) ∧
    (WordRAM.Code.eval 8 0 Cell.step (cellArgs 2 0)).map
      (fun yn => (yn.1.mem 22, yn.1.mem 26, yn.1.mem 30, yn.1.mem 6,
        yn.1.regs Cell.filler)) = some (9, 38, 8, 5, 38) ∧
    (WordRAM.Code.eval 8 0 Cell.step (cellArgs 1 2)).map
      (fun yn => (yn.1.mem 21, yn.1.mem 25, yn.1.mem 29)) = some (5, 38, 38) ∧
    (WordRAM.run 8 (Cell.step.program result) 129 ⟨0, cellArgs 0 2⟩).isSome := by decide

private def fillLayout : Fill.Args := ⟨3, 2, 2, 5, 20, 24, 28, values, 19⟩

private def fillInput : Data 28 :=
  ⟨fun i => if i.val = 10 then 3 else if i.val = 11 then 5
    else if i.val = 12 then encode 19 else if i.val = 15 then 2
    else if i.val = 16 then 2 else if i.val = 17 then 20
    else if i.val = 18 then 24 else if i.val = 19 then 28 else 0,
    fun a => if 5 ≤ a ∧ a < 8 then encode (values (a - 5)) else 0⟩

example :
    (Code.eval 10 4 Fill.program fillInput).map
      (fun yn => (List.range 12).map fun i => yn.1.mem (20 + i)) =
        some [18, 5, 9, 38, 9, 38, 5, 38, 8, 38, 38, 38] ∧
    (Code.eval 10 0 Fill.program (fillInput.set Cell.side 0)).map
      (fun yn => (yn.1.regs Cell.cell, yn.2)) = some (0, 5) := by decide

attribute [local irreducible] WordRAM.run in
example : (WordRAM.run 10 (Fill.program.program Cell.cell) (131 * 4 + 6)
    ⟨0, fillInput⟩).map Prod.fst = some 4 := by decide +kernel

example : ∃ y, ExecWithin 10 Fill.program fillInput y 529 ∧
    y.mem = fillLayout.filled fillInput.mem 4 ∧ y.mem 5 = encode 9 ∧ y.mem 32 = 0 := by
  obtain ⟨y, he, hm, -⟩ := Fill.exec (w := 8) fillLayout fillInput
    rfl rfl rfl rfl rfl rfl rfl rfl
    (by
      intro i hi; change i < 3 at hi
      have h : 5 ≤ 5 + i ∧ 5 + i < 8 := by omega
      simp only [fillInput, fillLayout, h, true_and, ↓reduceIte, Nat.add_sub_cancel_left])
    (by decide) (by decide) (by decide)
    (by intro i hi; change i < 3 at hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl <;> decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ⟨y, he, hm, by rw [hm]; decide, by rw [hm]; decide⟩

end WeightSection

/-! ### Histogram, Euclidean residues, and Chan–He Count kernels -/

private def histInput : Data 11 :=
  (((Data.init [0, 1, 0, 0]).set Histogram.src 1).set Histogram.dst 10).set Histogram.len 4
    |>.set Histogram.bins 3

private def signedValues (i : ℕ) : ℤ := [-5, -2, 1, 4].getD i 0

private def signedInput : Data 16 :=
  (((Data.init ([-5, -2, 1, 4].map encode)).set ThreeSum.ChanHe.Residues.src 1).set
    ThreeSum.ChanHe.Residues.dst 10).set ThreeSum.ChanHe.Residues.len 4
    |>.set ThreeSum.ChanHe.Residues.modulus (encode 3)

private def countInput : Data 28 :=
  (((((Data.init ([-5, -2, 1, 4].map encode)).set ThreeSum.ChanHe.Count.src 1).set
    ThreeSum.ChanHe.Count.scratch 10).set ThreeSum.ChanHe.Count.len 4).set
    ThreeSum.ChanHe.Count.modulus (encode 3)).set ThreeSum.ChanHe.Count.dst 20

example :
    (Code.eval 8 4 Histogram.program (histInput.write 10 77)).map
      (fun yn => (yn.1.mem 10, yn.1.mem 11, yn.1.mem 12, yn.1.regs Histogram.total, yn.2)) =
        some (3, 1, 0, 6, 66) ∧
    (Code.eval 8 0 Histogram.program
      ((histInput.set Histogram.len 0).set Histogram.bins 0)).map
        (fun yn => (yn.1.regs Histogram.total, yn.2)) = some (0, 10) ∧
    Histogram.pairs (fun _ => 0) 0 = 0 ∧ Histogram.pairs (fun _ => 0) 1 = 0 ∧
    Histogram.pairs (fun _ => 0) 2 = 2 ∧ Histogram.pairs id 4 = 0 ∧
    (Code.eval 8 4 ThreeSum.ChanHe.Residues.program signedInput).map
      (fun yn => (List.range 4).map fun i => yn.1.mem (10 + i)) = some [1, 1, 1, 1] ∧
    Cslib.Algorithms.ThreeSum.ChanHe.coll {-5, -2, 1, 4} 3 = 12 ∧
    Histogram.pairs (fun i => (signedValues i % 3).toNat) 4 = 12 ∧
    (Code.eval 8 4 ThreeSum.ChanHe.Count.program countInput).map
      (fun yn => [yn.1.mem 1, yn.1.mem 10, yn.1.mem 13, yn.1.mem 20, yn.1.mem 21,
        yn.1.mem 22, yn.1.regs ThreeSum.ChanHe.Count.total]) =
          some [encode (-5), 1, 1, 0, 4, 0, 12] ∧
    ((Code.eval 8 3 ThreeSum.ChanHe.Count.program
      (countInput.set ThreeSum.ChanHe.Count.len 0)).map
        (fun yn => yn.1.regs ThreeSum.ChanHe.Count.total)) = some 0 ∧
    ((Code.eval 8 3 ThreeSum.ChanHe.Count.program
      (countInput.set ThreeSum.ChanHe.Count.len 2)).map
        (fun yn => yn.1.regs ThreeSum.ChanHe.Count.total)) = some 2 := by
  decide +kernel

example : ∃ y, ExecWithin 8 ThreeSum.ChanHe.Count.program countInput y 169 ∧
    y.regs ThreeSum.ChanHe.Count.total = 12 ∧ y.mem 21 = 4 ∧ y.mem 1 = encode (-5) := by
  obtain ⟨y, hy, hm, ht, -⟩ := ThreeSum.ChanHe.Count.exec (w := 6) (M := 3)
    countInput signedValues (by decide) (by decide) rfl
    (by intro i hi; change i < 4 at hi; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i hi; change i < 4 at hi; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide)
  exact ⟨y, hy, by rw [ht]; decide, by rw [hm]; decide, by rw [hm]; decide⟩

/-! ### Finite callee runs and caller-owned source/workspace regressions -/

private def slowInput (a b c : ℤ) : Data 24 where
  regs i := if i = 0 then 1 else if i = 1 then 1 else if i = 2 then 10
    else if i = 3 then 11 else if i = 4 then 12 else if i = 5 then 13 else 99
  mem p := if p = 10 then encode a else if p = 11 then encode b
    else if p = 12 then encode c else 77

private def callerInput : Data 88 where
  regs i := if i = Host.hostRegisters (r := 24) Host.len then 1
    else if i = Host.hostRegisters (r := 24) Host.upper then 1
    else if i = Host.hostRegisters (r := 24) Host.base then 20
    else if i = Host.hostRegisters (r := 24) Host.matAB then 100 else 77
  mem p := if p = 0 then 999 else if p = 20 then encode 0 else if p = 40 then 123 else 777

/-- info: true -/
#guard_msgs in
#eval decide (
  let si (a b c : ℤ) : Data 24 :=
    { regs := fun i => if i = 0 then 1 else if i = 1 then 1 else if i = 2 then 10
        else if i = 3 then 11 else if i = 4 then 12 else if i = 5 then 13 else 99
      mem := fun p => if p = 10 then encode a else if p = 11 then encode b
        else if p = 12 then encode c else 77 }
  let ci : Data 88 :=
    { regs := fun i => if i = Host.hostRegisters (r := 24) Host.len then 1
        else if i = Host.hostRegisters (r := 24) Host.upper then 1
        else if i = Host.hostRegisters (r := 24) Host.base then 20
        else if i = Host.hostRegisters (r := 24) Host.matAB then 100 else 77
      mem := fun p => if p = 0 then 999 else if p = 20 then encode 0
        else if p = 40 then 123 else 777 }
  ((Host.Slow.program.eval 40 3 (si 1 (-1) 0)).map
    (fun (y, _) => (y.regs 6, y.mem 0, y.mem 13)) = some (1, 77, 77)) &&
  ((Host.Slow.program.eval 40 3 (si 1 1 1)).map (fun (y, _) => y.regs 6) = some 0) &&
  ((Host.Slow.program.eval 40 3 (si (-1) (-1) (-1))).map
    (fun (y, _) => y.regs 6) = some 0) &&
  (((Host.bodyAt Host.Slow.callee.code).eval 64 16 ci).map
    (fun (y, _) =>
      (y.regs (Host.hostRegisters (r := 24) Host.found), y.mem 0, y.mem 20, y.mem 40)) =
    some (1, 999, 0, 123)) &&
  (((Host.bodyAt Host.Slow.callee.code).eval 4 16 ci).isNone))

example : ∃ y, ExecWithin 40 Host.Slow.callee.code (slowInput 1 (-1) 0) y 56 ∧
    y.regs 6 = 1 ∧ ∀ p < 10, y.mem p = (slowInput 1 (-1) 0).mem p := by
  obtain ⟨y, he, _, hans, hm⟩ := Host.Slow.callee.exec 40 1 1 10 11 12 13
    (slowInput 1 (-1) 0) (fun _ _ => 1) (fun _ _ => -1) (fun _ _ => 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; fin_cases i; fin_cases j; rfl)
    (by intro i j; fin_cases i; fin_cases j; rfl)
    (by intro i j; fin_cases i; fin_cases j; rfl)
    (by intro _ _; decide) (by intro _ _; decide) (by intro _ _; decide)
  exact ⟨y, he, hans.mpr ⟨0, 0, 0, by decide⟩, hm⟩

example : ∃ y, ExecWithin 64 (Host.bodyAt Host.Slow.callee.code) callerInput y
      (Host.callerTime 1 (Host.Slow.callee.time 2 3)) ∧
    y.regs (Host.hostRegisters (r := 24) Host.found) = 1 ∧
    y.mem 0 = 999 ∧ y.mem 20 = 0 ∧ y.mem 40 = 123 := by
  obtain ⟨y, he, _, hans, hm⟩ := Host.exec_at (w := 62) (N := 1) (U := 1)
    (src := 20) (workspace := 100) Host.Slow.callee (fun _ => 0) callerInput
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro _ _; decide)
    (by
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      rfl)
    (by intro s hs; norm_num [Host.sideLength] at hs; interval_cases s <;> decide)
    (by decide) (by intro _ _; decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨y, he, hans.mpr ⟨0, 0, by decide, by decide⟩,
    (hm 0 (by decide)).trans rfl, (hm 20 (by decide)).trans rfl, (hm 40 (by decide)).trans rfl⟩

end CslibFrontierTests.ThreeSumWordRAM
