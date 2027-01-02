/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Interval and generalized prefix distribution trees for segment extraction

Internal combinatorial tree structures representing binary interval aggregation trees
(`IntervalTree`) and bounded-fanout segment distribution trees (`GenPrefixTree`) extracted along the
principal chain of a zero-deficiency prefix circuit [Sergeev2025PrefixDepth].

## Main definitions

* `Cslib.Circuits.Prefix.IntervalTree`: binary aggregation tree partitioning `[a, b)` into
  contiguous subintervals.
* `Cslib.Circuits.Prefix.GenPrefixTree`: bounded-fanout distribution tree over interval states with
  output and `mul`-transition counters.

## Main results

* `Cslib.Circuits.Prefix.IntervalTree.width_le_two_pow`: width bound `b - a ≤ 2 ^ depth`.
* `Cslib.Circuits.Prefix.GenPrefixTree.outCount_le_pow`: output count bound from the root budget,
  fanout and height alone, even when several outputs have the same state.

## References

* [I. S. Sergeev, *A Note on the Depth of Optimal Fanout-Bounded Prefix
  Circuits*][Sergeev2025PrefixDepth]
-/

public section

namespace Cslib.Circuits.Prefix

/-- Binary aggregation tree partitioning `[a, b)` into contiguous subintervals. -/
inductive IntervalTree : ℕ → ℕ → Type
  | leaf (a : ℕ) : IntervalTree a (a + 1)
  | node {a m b : ℕ} (left : IntervalTree a m) (right : IntervalTree m b) : IntervalTree a b

/-- Every `IntervalTree a b` spans a nonempty interval `a < b`. -/
theorem IntervalTree.lt {a b : ℕ} (t : IntervalTree a b) : a < b := by
  induction t with
  | leaf a => exact Nat.lt_succ_self a
  | node _ _ ihL ihR => exact ihL.trans ihR


/-- Depth of a binary interval aggregation tree. -/
@[expose] def IntervalTree.depth : {a b : ℕ} → IntervalTree a b → ℕ
  | _, _, .leaf _ => 0
  | _, _, .node L R => max L.depth R.depth + 1

/-- Set of subintervals `(p, q)` represented by nodes of an `IntervalTree`. -/
@[expose] def IntervalTree.intervals : {a b : ℕ} → IntervalTree a b → Finset (ℕ × ℕ)
  | _, _, .leaf a => {(a, a + 1)}
  | a, b, .node L R => insert (a, b) (L.intervals ∪ R.intervals)

/-- An interval tree over `[a, b)` has span `b - a ≤ 2 ^ t.depth`. -/
theorem IntervalTree.width_le_two_pow {a b : ℕ} (t : IntervalTree a b) :
    b - a ≤ 2 ^ t.depth := by
  induction t with
  | leaf a => simp only [IntervalTree.depth, pow_zero, Nat.add_sub_cancel_left, le_rfl]
  | node L R ihL ihR =>
    have := L.lt
    have := R.lt
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left L.depth R.depth)
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right L.depth R.depth)
    simp only [IntervalTree.depth, Nat.pow_succ]
    omega


/-- Every interval `(p, q) ∈ t.intervals` satisfies `a ≤ p < q ≤ b`. -/
theorem IntervalTree.mem_intervals_bounds {a b : ℕ} (t : IntervalTree a b) :
    ∀ {p q : ℕ}, (p, q) ∈ t.intervals → a ≤ p ∧ p < q ∧ q ≤ b := by
  induction t with
  | leaf a =>
    intro p q hpq
    simp only [IntervalTree.intervals, Finset.mem_singleton, Prod.mk.injEq] at hpq
    omega
  | node L R ihL ihR =>
    intro p q hpq
    have hL := L.lt
    have hR := R.lt
    simp only [IntervalTree.intervals, Finset.mem_insert, Finset.mem_union, Prod.mk.injEq] at hpq
    rcases hpq with ⟨rfl, rfl⟩ | hpL | hpR
    · exact ⟨le_rfl, hL.trans hR, le_rfl⟩
    · obtain ⟨h1, h2, h3⟩ := ihL hpL
      exact ⟨h1, h2, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := ihR hpR
      exact ⟨by omega, h2, h3⟩

/-- Every unit interval `(p, p + 1)` inside `[a, b)` belongs to `t.intervals`. -/
theorem IntervalTree.unit_mem_intervals {a b : ℕ} (t : IntervalTree a b) :
    ∀ p, a ≤ p → p < b → (p, p + 1) ∈ t.intervals := by
  induction t with
  | leaf a =>
    intro p hp1 hp2
    obtain rfl : p = a := by omega
    simp [IntervalTree.intervals]
  | @node _ m _ L R ihL ihR =>
    intro p hp1 hp2
    simp only [IntervalTree.intervals, Finset.mem_insert, Finset.mem_union]
    by_cases hpm : p < m
    · exact Or.inr (Or.inl (ihL p hp1 hpm))
    · exact Or.inr (Or.inr (ihR p (by omega) hp2))

/-- Erasing the root interval `(a, b)` of `.node L R` leaves `L.intervals ∪ R.intervals`. -/
theorem IntervalTree.erase_root_eq_union {a m b : ℕ} (L : IntervalTree a m)
    (R : IntervalTree m b) :
    (IntervalTree.node L R).intervals.erase (a, b) = L.intervals ∪ R.intervals := by
  have hL := L.lt
  have hR := R.lt
  refine Finset.erase_insert fun h => ?_
  rcases Finset.mem_union.mp h with h1 | h2
  · have := L.mem_intervals_bounds h1; omega
  · have := R.mem_intervals_bounds h2; omega

/-- Generalized bounded-fanout prefix distribution tree extracted from a DAG segment. -/
inductive GenPrefixTree : Type
  | node (state : ℕ) (hasOut : Bool) (r : ℕ) (isMul : Fin r → Bool)
      (child : Fin r → GenPrefixTree) : GenPrefixTree

/-- Prefix state label at the root of a `GenPrefixTree`. -/
@[expose] def GenPrefixTree.state : GenPrefixTree → ℕ
  | .node s _ _ _ _ => s

/-- Root fanout budget `r + (1 if hasOut else 0)` of a `GenPrefixTree`. -/
@[expose] def GenPrefixTree.rootBudget : GenPrefixTree → ℕ
  | .node _ hasOut r _ _ => r + if hasOut then 1 else 0

/-- Tree height of a `GenPrefixTree`. -/
@[expose] def GenPrefixTree.depth : GenPrefixTree → ℕ
  | .node _ _ r _ child => Finset.univ.sup fun i : Fin r => (child i).depth + 1

/-- Every node in the `GenPrefixTree` uses total fanout budget at most `k`. -/
@[expose] def GenPrefixTree.FanoutAtMost (k : ℕ) : GenPrefixTree → Prop
  | .node _ hasOut r _ child =>
      r + (if hasOut then 1 else 0) ≤ k ∧ ∀ i : Fin r, (child i).FanoutAtMost k

/-- Every node in the `GenPrefixTree` carries state strictly below `b`. -/
@[expose] def GenPrefixTree.MaxStateLt (b : ℕ) : GenPrefixTree → Prop
  | .node s _ r _ child => s < b ∧ ∀ i : Fin r, (child i).MaxStateLt b

/-- Validity of `GenPrefixTree` transitions against an allowed interval set `iv`. -/
@[expose] def GenPrefixTree.Valid (iv : Finset (ℕ × ℕ)) : GenPrefixTree → Prop
  | .node s _ r isMul child =>
      (∀ i : Fin r,
        if isMul i then s < (child i).state ∧ (s, (child i).state) ∈ iv
        else (child i).state = s) ∧
        ∀ i : Fin r, (child i).Valid iv

/-- Total number of output-bearing nodes in a `GenPrefixTree`. -/
@[expose] def GenPrefixTree.outCount : GenPrefixTree → ℕ
  | .node _ hasOut r _ child => (if hasOut then 1 else 0) + ∑ i : Fin r, (child i).outCount

/-- Number of output-bearing nodes at state `s` in a `GenPrefixTree`. -/
@[expose] def GenPrefixTree.outAt (s : ℕ) : GenPrefixTree → ℕ
  | .node st hasOut r _ child =>
      (if hasOut ∧ st = s then 1 else 0) + ∑ i : Fin r, (child i).outAt s

/-- Number of `mul` child transitions landing at state `m` in a `GenPrefixTree`. -/
@[expose] def GenPrefixTree.mulCount (m : ℕ) : GenPrefixTree → ℕ
  | .node _ _ r isMul child =>
      ∑ i : Fin r,
        ((if isMul i ∧ (child i).state = m then 1 else 0) + (child i).mulCount m)

/-- Every child subtree has depth strictly smaller than its parent node. -/
theorem GenPrefixTree.child_depth_lt {st : ℕ} {hasOut : Bool} {r : ℕ}
    {isMul : Fin r → Bool} {child : Fin r → GenPrefixTree} (i : Fin r) :
    (child i).depth + 1 ≤ (GenPrefixTree.node st hasOut r isMul child).depth :=
  Finset.le_sup (f := fun j : Fin r => (child j).depth + 1) (Finset.mem_univ i)

/-- A tree of height at most `h` has at most `k ^ h` outputs. At positive height each root use
accounts for at most `k ^ (h - 1)` outputs, including a possible output at the root itself. -/
theorem GenPrefixTree.outCount_le_pow {k h : ℕ} (t : GenPrefixTree)
    (hfan : t.FanoutAtMost k) (hd : t.depth ≤ h) :
    t.outCount ≤ min (k ^ h) (t.rootBudget * k ^ (h - 1)) := by
  induction h generalizing t with
  | zero =>
    rcases t with ⟨st, hasOut, _ | r, isMul, child⟩
    · cases hasOut <;> simp [GenPrefixTree.outCount, GenPrefixTree.rootBudget]
    · have := (GenPrefixTree.child_depth_lt (st := st) (hasOut := hasOut)
        (isMul := isMul) (child := child) 0).trans hd
      omega
  | succ h ih =>
    rcases t with ⟨st, hasOut, r, isMul, child⟩
    obtain ⟨hroot, hch⟩ := hfan
    have hi (i : Fin r) : (child i).outCount ≤ k ^ h :=
      (ih (child i) (hch i) (Nat.le_of_succ_le_succ
        ((GenPrefixTree.child_depth_lt i).trans hd))).trans (min_le_left _ _)
    have hsum : (∑ i : Fin r, (child i).outCount) ≤ r * k ^ h := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ (k ^ h) fun i _ => hi i
    rw [Nat.add_sub_cancel, pow_succ', GenPrefixTree.rootBudget,
      min_eq_right (Nat.mul_le_mul_right _ hroot), Nat.add_mul, GenPrefixTree.outCount]
    cases hasOut <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul, Nat.zero_mul] at hroot ⊢
    · omega
    · have : 1 ≤ k ^ h := Nat.one_le_pow _ _ (by omega)
      omega


end Cslib.Circuits.Prefix
