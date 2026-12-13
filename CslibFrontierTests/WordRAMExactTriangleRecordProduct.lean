/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.Program

/-!
# Real record-decoder prefixes at admitted positive-depth geometry

Full positive-depth multiplication is too large for a concrete VM regression: its smallest
producer middle dimension is sixteen and the thin geometry requires `n≥16^18`. These tests
execute actual descriptor/log/header code at that valid geometry, without allocating matrices
or claiming a complete producer run for the fixture.
-/

set_option linter.hashCommand false

namespace CslibFrontierTests.WordRAMExactTriangleRecordProduct

open Cslib.WordRAM Cslib.Algorithms.WordRAM.ExactTriangle

private def side : ℕ := 16 ^ 18
private def area : ℕ := side * 16
private def stride : ℕ := 6 + 2 * area
private def record : ℕ := 100 + stride
private def heap : ℕ := 100 + 2 * stride

private def fixture : Data 320 :=
  { regs := fun i => if i.val = 39 then 100 else if i.val = 42 then heap
      else if i.val = 64 then 1 else 73
    mem := fun a => if a = 1 then 16 else if a = 3 then side
      else if record ≤ a && a < record + 6 then
        [3, 1, 50, 2, record + 6, record + 6 + area].getD (a - record) 0
      else if a = 50 then side - 1 else if a = 51 then 7
      else if a = 52 then 8 else if a = 53 then side - 2 else 0 }

private def decodePrefix : Code .standard 320 :=
  .seq RecordProduct.readRecord (.seq RecordProduct.logarithm RecordProduct.writeHeader)

private def observe : Option (List ℕ × List ℕ × Bool × ℕ) :=
  (decodePrefix.eval 32768 512 fixture).map fun (y, steps) =>
    ((List.range 5).map (fun i => y.mem (heap + i)),
      (List.range 4).map (fun i => y.mem (50 + i)),
      decide (∀ i : Fin 64, y.regs (RecordProduct.producerBank i) =
        fixture.regs (RecordProduct.producerBank i)), steps)

-- Actual nonzero ordinal selects the second six-word record, recovers m=2 and writes L=38.
#guard observe == some ([4 + 2 * area + 4, 38, 2, side, 2],
  [side - 1, 7, 8, side - 2], true, 64)

-- Geometry is fully admitted; the smaller tempting VM dimension would violate it.
#guard side ≥ 16 ^ 18
#guard ¬(16 ≥ 16 ^ 18)

-- Actual source words are not doubled by the adapter's copy routine.
private def copyFixture : Data 320 :=
  { regs := fun i => if i.val = 96 then 10 else if i.val = 97 then 30
      else if i.val = 98 then 2 else 91
    mem := fun a => if a = 10 then 1 else if a = 11 then 0 else 77 }

#guard (RecordProduct.copy.eval 16 8 copyFixture).map (fun (y, steps) =>
    (y.mem 30, y.mem 31, y.mem 29, y.mem 32, y.regs 39, steps)) ==
  some (1, 0, 77, 77, 91, 18)

end CslibFrontierTests.WordRAMExactTriangleRecordProduct
