/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Equiv

/-!
# Core layout for dense Edmonds–Karp

The solver context records the vertex count, the capacity matrix and scratch addresses, and
the bound on edge capacities. It determines the scratch size and word-width requirements.
-/

public section

namespace Cslib.Algorithms.WordRAM.EdmondsKarp

open Cslib.WordRAM Cslib.WordRAM.Realization

/-! ### Layout -/

/-- Solver context: `n` vertices, capacity matrix at `matBase`, scratch area at `scratchBase`,
and a bound `capBound` on the capacities. -/
structure Ctx where
  /-- Number of vertices. -/
  n : ℕ
  /-- Base address of the row-major capacity matrix. -/
  matBase : ℕ
  /-- Base address of the solver's scratch area. -/
  scratchBase : ℕ
  /-- Upper bound on edge capacities. -/
  capBound : ℕ

/-- Equivalence between `Ctx` and its four `ℕ` fields for word encoding. -/
@[expose] def Ctx.equiv : Ctx ≃ ℕ × ℕ × ℕ × ℕ where
  toFun c := (c.n, c.matBase, c.scratchBase, c.capBound)
  invFun := fun (n, matBase, scratchBase, capBound) => ⟨n, matBase, scratchBase, capBound⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding Ctx := .ofEquiv Ctx.equiv

/-- Address of the breadth-first-search distance of `x` (`n` when `x` is not reached). -/
@[scoped grind =]
abbrev distAddr (c : Ctx) (x : ℕ) : ℕ := c.scratchBase + c.n * c.n + x

/-- Address of the breadth-first-search parent of `x`. -/
@[scoped grind =]
abbrev predAddr (c : Ctx) (x : ℕ) : ℕ := c.scratchBase + c.n * c.n + c.n + x

/-- Words of scratch memory used by the solver: the flow matrix, distances and parents. -/
@[scoped grind =]
abbrev ekScratch (n : ℕ) : ℕ := n * n + 2 * n

/-- Every word the solver computes or stores is at most `ekBound n B`: round counts below `n ^ 3`,
cut sums up to `n * n * B`, residual capacities up to `2 * B`, flow updates up to `3 * B`. -/
abbrev ekBound (n B : ℕ) : ℕ := n * n * n + n * n * B + 3 * B + 1

/-- Memory-operation budget of `ekProg` on `n` vertices, `O(n ^ 5)`. -/
abbrev ekCost (n : ℕ) : ℕ := 20 * (n + 1) ^ 5

/-- Layout and word-size requirements on a context: the matrix lies below the scratch area and
both the scratch area and `ekBound` fit a word. -/
abbrev CtxFits (w : ℕ) (c : Ctx) : Prop :=
  c.matBase + c.n * c.n ≤ c.scratchBase ∧ Fits w (c.scratchBase + ekScratch c.n) ∧
    Fits w (ekBound c.n c.capBound)

end Cslib.Algorithms.WordRAM.EdmondsKarp
