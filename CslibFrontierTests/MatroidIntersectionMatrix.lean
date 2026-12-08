/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.TableSearch

/-!
# Executing exchange-table conversion

A nonzero initial matrix makes missing clears visible. Two adjacent sentinels check that the
matrix builder preserves data outside its output block. A second-matroid pair and its reverse
occupy different cells.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.MatroidIntersectionMatrix

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.WordRAM.MatroidIntersection

private def input {n : ℕ} (T : ExchTables (Fin n)) : Data 12 :=
  let N := 2 + n
  let start := 2 + N * N
  let a := start + T.sources.length
  let b := a + T.sinks.length
  let c := b + 2 * T.arcs₁.length
  let endPos := c + 2 * T.arcs₂.length
  let raw := T.sources.map Fin.val ++ T.sinks.map Fin.val ++
    (T.arcs₁ ++ T.arcs₂).flatMap fun e => [e.1.val, e.2.val]
  ⟨![1, start, a, b, c, endPos, N, 1, 2, 0, 0, 0], fun j =>
    if j < start then 7 else raw.getD (j - start) 0⟩

private def run {n : ℕ} (T : ExchTables (Fin n)) : Option (ℕ × List ℕ × ℕ × ℕ × ℕ) :=
  let N := 2 + n
  let start := 2 + N * N
  (buildMatrix.eval 8 (N * N + (input T).regs 5) (input T)).map fun (z, t) =>
    (t, (List.range (N * N)).map fun j => z.mem (1 + j), z.mem 0, z.mem (start - 1), z.regs 1)

private def table : ExchTables (Fin 3) := ⟨[2], [0], [(1, 0)], [(1, 2)]⟩

/-- The concrete evaluator fixture meets the input layout of the matrix and search theorems. -/
example : MatrixInput 8 1 table (input table) := by
  constructor <;> first | decide | unfold Block.HoldsList Block.Realizes; decide

/-- The generated edges are precisely source → 2 → 1 → 0 → sink. All other matrix words
are cleared even when the initial buffer is dirty. -/
example : run table = some (157,
    [0, 0, 0, 0, 1,
     0, 0, 0, 0, 0,
     0, 1, 0, 0, 0,
     0, 0, 1, 0, 0,
     0, 0, 0, 1, 0], 7, 7, 33) := by decide

/-- A phase produced by the verified solver has two endpoints and four exchange pairs. -/
example : (run (exchTables (α := Fin 3)
    (fun S => decide (¬(0 ∈ S ∧ 2 ∈ S))) (fun S => decide (¬(0 ∈ S ∧ 1 ∈ S)))
    (List.finRange 3) {0})).map Prod.fst = some 181 := by decide

/-- With no candidates the two virtual vertices still require a cleared 2 × 2 matrix. -/
example : run (⟨[], [], [], []⟩ : ExchTables (Fin 0)) = some (29, [0, 0, 0, 0], 7, 7, 6) := by
  decide

end CslibFrontierTests.MatroidIntersectionMatrix
