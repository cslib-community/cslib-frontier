/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame

/-!
# Layered residual-graph breadth-first search

The search uses contiguous distance and predecessor arrays. The caller supplies a residual
capacity reader because the capacities may be stored in memory or computed as needed.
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

/-- Visit all candidate neighbors of a vertex on the current layer. -/
@[expose] def visitVertex (neighbor : ((Ctx × ℕ) × ℕ) × ℕ → Memory.Prog ℕ)
    (d : (Ctx × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((c, layer), u) := d
  let du ← Memory.read (distAddr c u)
  if du = layer then
    let _ ← iterate neighbor ((c, layer), u) (size c) 0
    pure (u + 1)
  else
    pure (u + 1)

/-- Scan one distance layer and return the next layer index. The initial read retains the
nonempty layer-step execution used by the Word-RAM realization. -/
@[expose] def visitLayer (vertex : (Ctx × ℕ) × ℕ → Memory.Prog ℕ)
    (d : Ctx × ℕ) : Memory.Prog ℕ := do
  let (c, layer) := d
  let _ ← Memory.read 0
  let _ ← iterate vertex (c, layer) (size c) 0
  pure (layer + 1)

/-- Initialize the search arrays and visit all layers reachable from the source. -/
@[expose] def search (layer : Ctx × ℕ → Memory.Prog ℕ)
    (fillRange : (ℕ × ℕ) × ℕ → Memory.Prog Unit)
    (d : Ctx × ℕ) : Memory.Prog Unit := do
  let (c, src) := d
  fillRange ((distAddr c 0, size c), size c)
  Memory.write (distAddr c src) 0
  Memory.write (predAddr c src) src
  let _ ← iterate layer c (size c - 1) 0
  pure ()

end Cslib.Algorithms.WordRAM.ResidualBfs
