/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.ArrayFill

/-!
# Layered residual-graph breadth-first search

The Edmonds–Karp and minimum-separator solvers compose these search steps. `visitNeighbor` consults
the solver's residual capacity reader. `visitVertex`, `visitLayer` and `search` each take the
preceding step as an argument so the solver can reuse its Word-RAM realization.
`ResidualBfs.search_spec` proves that this composition records residual distances and
predecessor edges when the reader returns the residual capacities without changing memory
and the contiguous distance range ends at or before the start of the predecessor range.
-/

public section

namespace Cslib.Algorithms.WordRAM.ResidualBfs

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

variable {Ctx : Type}
variable (size : Ctx → ℕ) (distAddr predAddr : Ctx → ℕ → ℕ)
variable (readCap : (Ctx × ℕ) × ℕ → Memory.Prog ℕ)

/-- Visit a candidate neighbor of the current vertex. -/
@[expose] def visitNeighbor (d : ((Ctx × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((c, layer), u), v) := d
  let dv ← Memory.read (distAddr c v)
  let rc ← readCap ((c, u), v)
  if dv = size c ∧ 0 < rc then
    Memory.write (distAddr c v) (layer + 1)
    Memory.write (predAddr c v) u
    pure (v + 1)
  else
    pure (v + 1)

/-- When the vertex is on the current layer, iterate the supplied neighbor step from index zero. -/
@[expose] def visitVertex (neighbor : ((Ctx × ℕ) × ℕ) × ℕ → Memory.Prog ℕ)
    (d : (Ctx × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((c, layer), u) := d
  let du ← Memory.read (distAddr c u)
  if du = layer then
    let _ ← iterate neighbor ((c, layer), u) (size c) 0
    pure (u + 1)
  else
    pure (u + 1)

/-- Iterate the supplied vertex step `size c` times, starting at vertex zero, and advance the layer.
The initial read pays for the layer-loop control in the Word-RAM realization. -/
@[expose] def visitLayer (vertex : (Ctx × ℕ) × ℕ → Memory.Prog ℕ)
    (d : Ctx × ℕ) : Memory.Prog ℕ := do
  let (c, layer) := d
  let _ ← Memory.read 0
  let _ ← iterate vertex (c, layer) (size c) 0
  pure (layer + 1)

/-- Fill the contiguous distance range starting at `distAddr c 0` with the sentinel `size c`,
set the source's distance and predecessor, then run the supplied layer step `size c - 1` times. -/
@[expose] def search (layer : Ctx × ℕ → Memory.Prog ℕ)
    (d : Ctx × ℕ) : Memory.Prog Unit := do
  let (c, src) := d
  fillConstProg (distAddr c 0) (size c) (size c)
  Memory.write (distAddr c src) 0
  Memory.write (predAddr c src) src
  let _ ← iterate layer c (size c - 1) 0
  pure ()

end Cslib.Algorithms.WordRAM.ResidualBfs
