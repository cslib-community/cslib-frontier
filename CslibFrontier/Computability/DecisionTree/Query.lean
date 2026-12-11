/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic

/-!
# General-alphabet adaptive query decision trees

This module defines adaptive query decision trees `Cslib.QueryDecisionTree Q R Ans` over an
arbitrary query type `Q`, answer alphabet `R`, and output type `Ans`, extending Boolean decision
trees (`Cslib.DecisionTree`) to multi-valued oracle alphabets such as partner maps or function
oracles. As a type, `QueryDecisionTree Q R Ans` is isomorphic to the free query monad
`(PFunctor.monomial Q R).FreeM Ans` (`Cslib.Foundations.Data.PFunctor.Free`); this dedicated
inductive provides direct structural recursion for finite-alphabet worst-case query depth
(`depth`) and reachable leaf sets (`leaves`).

## Main definitions

* `Cslib.QueryDecisionTree`: adaptive query decision trees over `Q → R` with outputs in `Ans`.
* `Cslib.QueryDecisionTree.eval`: evaluate a tree against an oracle `f : Q → R`.
* `Cslib.QueryDecisionTree.depth`: worst-case query depth over a finite answer alphabet `R`.
* `Cslib.QueryDecisionTree.map`, `Cslib.QueryDecisionTree.bind`: output relabeling and sequential
  composition.
* `Cslib.QueryDecisionTree.leaves`: finite set of leaf labels occurring in a tree over a finite
  answer alphabet `R`.

## Main results

* `Cslib.QueryDecisionTree.eval_map`, `Cslib.QueryDecisionTree.eval_bind`: evaluation laws for
  `map` and `bind`.
* `Cslib.QueryDecisionTree.map_eq_bind`: `map` as a special case of `bind`.
* `Cslib.QueryDecisionTree.depth_branch_le`, `Cslib.QueryDecisionTree.depth_next_lt`,
  `Cslib.QueryDecisionTree.depth_map`, `Cslib.QueryDecisionTree.depth_bind_le`: depth bounds.
-/

public section

namespace Cslib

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

/-- The finite set of leaf labels occurring in a query decision tree over a finite answer
alphabet. -/
@[expose] def leaves [Fintype R] [DecidableEq Ans] : QueryDecisionTree Q R Ans → Finset Ans
  | .leaf out => {out}
  | .branch _ next => Finset.univ.biUnion fun r => (next r).leaves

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

/-- Relabeling leaves with `map` agrees with `bind` followed by `leaf`. -/
theorem map_eq_bind (g : Ans → Ans') (t : QueryDecisionTree Q R Ans) :
    t.map g = t.bind fun a => .leaf (g a) := by
  induction t with
  | leaf _ => rfl
  | branch q next ih =>
    simp only [map, bind]
    congr 1
    funext r
    exact ih r

@[simp] theorem depth_leaf [Fintype R] (out : Ans) :
    (leaf out : QueryDecisionTree Q R Ans).depth = 0 := rfl

theorem depth_branch_le [Fintype R] {q : Q} {next : R → QueryDecisionTree Q R Ans} {d : ℕ}
    (h : ∀ r, (next r).depth ≤ d) : (branch q next).depth ≤ d + 1 := by
  simp only [depth]
  have hsup : Finset.univ.sup (fun r => (next r).depth) ≤ d := Finset.sup_le fun r _ => h r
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

@[simp] theorem leaves_leaf [Fintype R] [DecidableEq Ans] (out : Ans) :
    (leaf out : QueryDecisionTree Q R Ans).leaves = {out} := rfl

@[simp] theorem leaves_branch [Fintype R] [DecidableEq Ans] (q : Q)
    (next : R → QueryDecisionTree Q R Ans) :
    (branch q next).leaves = Finset.univ.biUnion fun r => (next r).leaves := rfl

end QueryDecisionTree

end Cslib
