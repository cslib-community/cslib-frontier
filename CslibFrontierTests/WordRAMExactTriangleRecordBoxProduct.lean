/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordBoxProduct.Patch

/-!
# Actual threshold patch prefix at positive-block geometry

The VM fixture executes the real descriptor/log/header/threshold prefix with a
nonzero ordinal at valid `m=9`, `N=D^18` geometry, without allocating its matrices.
-/

set_option linter.hashCommand false

namespace CslibFrontierTests.WordRAMExactTriangleRecordBoxProduct

open Cslib.WordRAM Cslib.Algorithms.WordRAM.ExactTriangle
open Cslib.Algorithms.MatrixMultiplication.Schonhage

private def side : ℕ := (D 9) ^ 18
private def area : ℕ := side * D 9
private def stride : ℕ := 6 + 2 * area
private def record : ℕ := 100 + stride
private def heap : ℕ := 100 + 2 * stride

private def fixture : Data 320 :=
  { regs := fun i => if i.val = 39 then 100 else if i.val = 42 then heap
      else if i.val = 64 then 1 else 73
    mem := fun a => if a = 1 then D 9 else if a = 3 then side
      else if record ≤ a && a < record + 6 then
        [3, 1, 50, 2, record + 6, record + 6 + area].getD (a - record) 0
      else if a = 50 then side - 1 else if a = 51 then 7
      else if a = 52 then 8 else if a = 53 then side - 2 else 0 }

private def decodePrefix : Code .standard 320 :=
  .seq (.seq RecordProduct.readRecord
    (.seq RecordProduct.logarithm RecordProduct.writeHeader)) RecordBoxProduct.patchInput

private def observe : Option (List ℕ × List ℕ × Bool × ℕ) :=
  (decodePrefix.eval 32768 512 fixture).map fun (y, steps) =>
    ((List.range 5).map (fun i => y.mem (heap + i)) ++
        [y.mem (heap + 5 + 2 * area + 4)],
      (List.range 4).map (fun i => y.mem (50 + i)),
      decide (∀ i : Fin 64, y.regs (RecordProduct.producerBank i) =
        fixture.regs (RecordProduct.producerBank i)), steps)

-- Actual second record, recovered m=9, level189, new payload length and nonzero threshold1.
#guard observe == some ([5 + 2 * area + 4, 189, 9, side, 2, 1],
  [side - 1, 7, 8, side - 2], true, 136)

-- Geometry is fully admitted; the smaller tempting VM dimension would violate it.
#guard side ≥ (D 9) ^ 18
#guard ¬(D 9 ≥ (D 9) ^ 18)

end CslibFrontierTests.WordRAMExactTriangleRecordBoxProduct
