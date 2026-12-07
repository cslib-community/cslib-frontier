/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

/-!
# General-alphabet adaptive query decision trees

Defines `Cslib.Complexity.QueryDecisionTree Q R Ans`, representing an adaptive decision tree that
queries an oracle `f : Q → R` and returns a value in `Ans`, together with evaluation (`eval`),
structural worst-case depth over finite answer alphabets (`depth`), leaf post-composition (`map`),
and sequential composition (`bind`).

Kept strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
so it can be shared between `TFNP` query-complexity separations and pure integer/ordered-ring
property-testing lower bounds.

## Main definitions

* `Cslib.Complexity.QueryDecisionTree`: adaptive decision tree over query type `Q` and answer type
  `R`.
* `Cslib.Complexity.QueryDecisionTree.eval`: evaluation against an oracle `Q → R`.
* `Cslib.Complexity.QueryDecisionTree.depth`: structural worst-case query depth (`[Fintype R]`).
* `Cslib.Complexity.QueryDecisionTree.map`: post-composition of leaf outputs.
* `Cslib.Complexity.QueryDecisionTree.bind`: sequential composition of query trees.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Complexity

/-- An adaptive query decision tree querying an oracle `Q → R` and outputting a value in `Ans`. -/
inductive QueryDecisionTree (Q R Ans : Type*) where
  /-- Output `out` without making any further oracle queries. -/
  | leaf (out : Ans) : QueryDecisionTree Q R Ans
  /-- Query `q : Q` and branch on the returned answer `r : R`. -/
  | branch (q : Q) (next : R → QueryDecisionTree Q R Ans) : QueryDecisionTree Q R Ans

namespace QueryDecisionTree

variable {Q R Ans Ans' : Type*}

/-- Evaluate a query decision tree on an oracle `f : Q → R`. -/
@[expose] def eval : QueryDecisionTree Q R Ans → (Q → R) → Ans
  | .leaf out, _ => out
  | .branch q next, f => (next (f q)).eval f

/-- Worst-case query depth of a decision tree over a finite answer alphabet `R`. -/
@[expose] def depth [Fintype R] : QueryDecisionTree Q R Ans → ℕ
  | .leaf _ => 0
  | .branch _ next => 1 + Finset.univ.sup fun r => (next r).depth

/-- Post-compose the output of a query decision tree with `g`. -/
@[expose] def map (g : Ans → Ans') : QueryDecisionTree Q R Ans → QueryDecisionTree Q R Ans'
  | .leaf out => .leaf (g out)
  | .branch q next => .branch q fun r => (next r).map g

/-- Sequentially compose two query decision trees. -/
@[expose] def bind :
    QueryDecisionTree Q R Ans → (Ans → QueryDecisionTree Q R Ans') → QueryDecisionTree Q R Ans'
  | .leaf out, k => k out
  | .branch q next, k => .branch q fun r => (next r).bind k

@[simp] theorem eval_leaf (out : Ans) (f : Q → R) :
    (leaf out : QueryDecisionTree Q R Ans).eval f = out := rfl

@[simp] theorem eval_branch (q : Q) (next : R → QueryDecisionTree Q R Ans) (f : Q → R) :
    (branch q next).eval f = (next (f q)).eval f := rfl

@[simp] theorem eval_map (g : Ans → Ans') (t : QueryDecisionTree Q R Ans) (f : Q → R) :
    (t.map g).eval f = g (t.eval f) := by
  induction t with
  | leaf out => rfl
  | branch q next ih => exact ih (f q)

@[simp] theorem eval_bind (t : QueryDecisionTree Q R Ans)
    (k : Ans → QueryDecisionTree Q R Ans') (f : Q → R) :
    (t.bind k).eval f = (k (t.eval f)).eval f := by
  induction t with
  | leaf out => rfl
  | branch q next ih => exact ih (f q)

@[simp] theorem depth_leaf [Fintype R] (out : Ans) :
    (leaf out : QueryDecisionTree Q R Ans).depth = 0 := rfl

theorem depth_branch_le [Fintype R] {q : Q} {next : R → QueryDecisionTree Q R Ans} {d : ℕ}
    (h : ∀ r, (next r).depth ≤ d) : (branch q next).depth ≤ d + 1 := by
  simp only [depth]
  have hsup : Finset.univ.sup (fun r => (next r).depth) ≤ d :=
    Finset.sup_le fun r _ => h r
  omega

theorem depth_next_lt [Fintype R] (q : Q) (next : R → QueryDecisionTree Q R Ans) (r : R) :
    (next r).depth + 1 ≤ (branch q next).depth := by
  have hle : (next r).depth ≤ Finset.univ.sup fun r' => (next r').depth :=
    Finset.le_sup (f := fun r' => (next r').depth) (Finset.mem_univ r)
  simp only [depth]
  omega

@[simp] theorem depth_map [Fintype R] (g : Ans → Ans') (t : QueryDecisionTree Q R Ans) :
    (t.map g).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | branch _ next ih =>
    simp only [map, depth]
    congr 1
    exact Finset.sup_congr rfl fun r _ => ih r

theorem depth_bind_le [Fintype R] (t : QueryDecisionTree Q R Ans)
    (k : Ans → QueryDecisionTree Q R Ans') {d₂ : ℕ} (hk : ∀ a, (k a).depth ≤ d₂) :
    (t.bind k).depth ≤ t.depth + d₂ := by
  induction t with
  | leaf out =>
    simp only [bind, depth_leaf, zero_add]
    exact hk out
  | branch q next ih =>
    simp only [bind, depth]
    have hsup : Finset.univ.sup (fun r => ((next r).bind k).depth) ≤
        Finset.univ.sup (fun r => (next r).depth) + d₂ :=
      Finset.sup_le fun r _ =>
        (ih r).trans (Nat.add_le_add_right
          (Finset.le_sup (f := fun r' => (next r').depth) (Finset.mem_univ r)) d₂)
    omega

end QueryDecisionTree

end Cslib.Complexity
