/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.ByContra

/-!
# Four-agent maximin-share impossibility for goods and chores

[EzraGarbuz2027], Theorem 2, PDF p. 13: eleven strictly positive indivisible
goods, two agents of each additive valuation, maximin share 21 for every agent,
and no complete allocation giving everyone more than 20. Goods are indexed
in the source order a,...,k. Allocations assign each good to exactly one of four
agents; empty bundles are permitted. `Guarantees` is the actual maximin-share
feasibility predicate, maximizing over all four-way partitions, not just the
partitions displayed in the paper.

Theorem 4 (PDF pp. 6 and 14) uses the same item indices and agent types, with
positive costs and least attainable cap 90 for each type. Some agent incurs
cost at least 93 in every allocation, and the first source partition attains
that cap. The resulting ratio is 31/30.

The proofs replace Appendix B's enumeration of 4^11 allocations by a certificate
on unions S of the two type-1 agents' bundles. Necessary inequalities leave only
85 out of 2048 subsets in the goods case. Each remaining subset is checked for possible two-way
splits of S and its complement. The subset masks are checked in blocks using
kernel `decide`.

## Main definitions

* `itemValue`, `value`: the positive source table and complete-allocation utilities.
* `Guarantees`: a threshold attainable in an arbitrary four-way partition.

## Main results

* `MMSImpossibility.guarantees_iff` and `MMSImpossibility.unavoidable_loss`: exact goods share 21
  and unavoidable utility at most 20.
* `MMSChores.caps_iff` and `MMSChores.allocation_cap_iff`: exact chores share 90 and optimal
  allocation cap 93.

## References

* [T. Ezra and T. Garbuz, *Improved Impossibility Bounds for Maximin Share Allocations*]
  [EzraGarbuz2027],
  Theorems 2 and 4, PDF pp. 6 and 13–14, with the enumeration in Appendix B (PDF pp. 17–18).
-/

public section

namespace Cslib.GameTheory.FairDivision.Indivisible

private def bundleOfMask (mask : Fin (32 * 64)) : Finset (Fin 11) :=
  Finset.univ.filter fun i => finFunctionFinEquiv.symm mask i = (1 : Fin 2)

private theorem bundleOfMask_surjective : Function.Surjective bundleOfMask := by
  intro s
  refine ⟨finFunctionFinEquiv (fun i => if i ∈ s then (1 : Fin 2) else 0), ?_⟩
  ext i
  simp [bundleOfMask]

private theorem secondGroup_complement (a : Fin 11 → Fin 4) :
    Finset.univ \ (assignmentFiber a 0 ∪ assignmentFiber a 1) =
      assignmentFiber a 2 ∪ assignmentFiber a 3 := by
  ext g
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, mem_assignmentFiber]
  generalize a g = j
  fin_cases j <;> simp

private theorem group_sum (a : Fin 11 → Fin 4) {i j : Fin 4} (hne : i ≠ j)
    (value : Fin 11 → ℕ) :
    ∑ g ∈ assignmentFiber a i ∪ assignmentFiber a j, value g =
      (∑ g ∈ assignmentFiber a i, value g) + ∑ g ∈ assignmentFiber a j, value g :=
  Finset.sum_union ((BundleAllocation.ofAssignment a).pairwiseDisjoint hne)

private theorem group_split (a : Fin 11 → Fin 4) {i j : Fin 4} (hne : i ≠ j)
    {P : Finset (Fin 11) → Prop} (hi : P (assignmentFiber a i)) (hj : P (assignmentFiber a j)) :
    ∃ u ∈ (assignmentFiber a i ∪ assignmentFiber a j).powerset,
      P u ∧ P ((assignmentFiber a i ∪ assignmentFiber a j) \ u) :=
  ⟨_, Finset.mem_powerset.mpr Finset.subset_union_left, hi,
    (Finset.union_sdiff_cancel_left ((BundleAllocation.ofAssignment a).pairwiseDisjoint hne)).symm ▸
      hj⟩

namespace MMSImpossibility

/-- The source's type-1 and type-2 valuations, respectively. -/
@[expose] def itemValue (t : Bool) : Fin 11 → ℕ :=
  if t then ![1, 14, 5, 10, 1, 9, 6, 7, 7, 5, 19]
  else ![1, 17, 3, 10, 1, 10, 7, 7, 7, 3, 18]

/-- Additive value of a bundle. -/
@[expose] def value (t : Bool) (s : Finset (Fin 11)) : ℕ :=
  ∑ g ∈ s, itemValue t g

/-- A complete allocation of all eleven goods. -/
abbrev Allocation := Fin 11 → Fin 4

/-- A threshold attainable simultaneously in a four-way partition for one valuation.
The greatest attainable threshold is that valuation's maximin share. -/
@[expose] def Guarantees (t : Bool) (n : ℕ) : Prop :=
  ∃ a : Allocation, ∀ i, n ≤ value t ((BundleAllocation.ofAssignment a).bundle i)

/-- All goods have strictly positive value for either type. -/
theorem positive : ∀ t g, 0 < itemValue t g := by decide

/-- Each valuation has total 84. -/
theorem total : ∀ t, value t Finset.univ = 84 := by decide

private theorem split_value (t : Bool) (s : Finset (Fin 11)) :
    value t s + value t (Finset.univ \ s) = 84 := by
  unfold value
  rw [Nat.add_comm, Finset.sum_sdiff (Finset.subset_univ s)]
  exact total t

/-- A bundle can be divided into two bundles of value at least 21. -/
private def Splits (t : Bool) (s : Finset (Fin 11)) : Prop :=
  ∃ u ∈ s.powerset, 21 ≤ value t u ∧ 21 ≤ value t (s \ u)

private instance (t : Bool) (s : Finset (Fin 11)) : Decidable (Splits t s) :=
  inferInstanceAs (Decidable (∃ u ∈ s.powerset,
    21 ≤ value t u ∧ 21 ≤ value t (s \ u)))

private theorem split_certificate (s : Finset (Fin 11)) :
    42 ≤ value false s → value true s ≤ 42 →
    ¬ (Splits false s ∧ Splits true (Finset.univ \ s)) := by
  have blocks (high : Fin 32) : ∀ low : Fin 64,
      let s := bundleOfMask (finProdFinEquiv (high, low))
      42 ≤ value false s → value true s ≤ 42 →
      ¬ (Splits false s ∧ Splits true (Finset.univ \ s)) := by
    fin_cases high <;> decide +kernel
  obtain ⟨mask, rfl⟩ := bundleOfMask_surjective s
  obtain ⟨⟨high, low⟩, rfl⟩ := finProdFinEquiv.surjective mask
  exact blocks high low

/-- The explicit MMS partitions in the source, as assignment functions. -/
@[expose] def witness (t : Bool) : Allocation :=
  if t then ![1, 2, 3, 0, 1, 3, 0, 2, 3, 0, 1]
  else ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3]

/-- Every cell in the corresponding witness partition has value exactly 21. -/
theorem witness_value : ∀ t i, value t ((BundleAllocation.ofAssignment (witness t)).bundle i) =
    21 := by decide

private theorem allocation_total (t : Bool) (a : Allocation) :
    ∑ i, value t ((BundleAllocation.ofAssignment a).bundle i) = 84 := by
  rw [← total t]
  exact Finset.sum_fiberwise Finset.univ a (itemValue t)

/-- Exact maximin-share semantics: a threshold is attainable iff it is at most 21. -/
theorem guarantees_iff (t : Bool) (n : ℕ) : Guarantees t n ↔ n ≤ 21 := by
  constructor
  · rintro ⟨a, ha⟩
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)
    simp only [allocation_total, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    omega
  · intro h
    exact ⟨witness t, fun i => (witness_value t i).symm ▸ h⟩

/-- Agents 0 and 1 use type 1; agents 2 and 3 use type 2. -/
@[expose] def agentType (i : Fin 4) : Bool := decide (2 ≤ i.val)

/-- Every complete allocation leaves an agent with value at most 20. -/
theorem unavoidable_loss (a : Allocation) :
    ∃ i, value (agentType i) ((BundleAllocation.ofAssignment a).bundle i) ≤ 20 := by
  by_contra! h
  let s := assignmentFiber a 0 ∪ assignmentFiber a 1
  have hb (i : Fin 4) : 21 ≤ value (agentType i) (assignmentFiber a i) := Nat.succ_le_of_lt (h i)
  have hs : value false s = value false (assignmentFiber a 0) +
      value false (assignmentFiber a 1) :=
    group_sum a (i := 0) (j := 1) (by decide) (itemValue false)
  have hc : value true (Finset.univ \ s) = value true (assignmentFiber a 2) +
      value true (assignmentFiber a 3) := by
    rw [secondGroup_complement a]
    exact group_sum a (i := 2) (j := 3) (by decide) (itemValue true)
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  change 21 ≤ value false (assignmentFiber a 0) at h0
  change 21 ≤ value false (assignmentFiber a 1) at h1
  change 21 ≤ value true (assignmentFiber a 2) at h2
  change 21 ≤ value true (assignmentFiber a 3) at h3
  have hfirst : 42 ≤ value false s := by omega
  have hsecond : value true s ≤ 42 := by
    have := split_value true s
    omega
  apply split_certificate s hfirst hsecond
  refine ⟨group_split a (i := 0) (j := 1) (by decide)
    (P := fun b => 21 ≤ value false b) h0 h1, ?_⟩
  rw [secondGroup_complement a]
  exact group_split a (i := 2) (j := 3) (by decide)
    (P := fun b => 21 ≤ value true b) h2 h3

end MMSImpossibility

namespace MMSChores

open MMSImpossibility (Allocation witness agentType)

/-- The source's type-1 and type-2 cost functions, respectively. -/
@[expose] def itemCost (t : Bool) : Fin 11 → ℕ :=
  if t then ![21, 45, 27, 39, 15, 39, 24, 45, 24, 27, 54]
  else ![19, 40, 31, 37, 16, 37, 25, 40, 25, 31, 59]

/-- Additive cost of a bundle. -/
@[expose] def cost (t : Bool) (s : Finset (Fin 11)) : ℕ :=
  ∑ g ∈ s, itemCost t g

/-- A cost cap attainable in a four-way partition for one cost function.
The least attainable cap is the chores maximin share. -/
@[expose] def Caps (t : Bool) (n : ℕ) : Prop :=
  ∃ a : Allocation, ∀ i, cost t ((BundleAllocation.ofAssignment a).bundle i) ≤ n

/-- All chores have strictly positive cost for either type. -/
theorem positive : ∀ t g, 0 < itemCost t g := by decide

/-- Each cost function has total 360. -/
theorem total : ∀ t, cost t Finset.univ = 360 := by decide

private theorem split_cost (t : Bool) (s : Finset (Fin 11)) :
    cost t s + cost t (Finset.univ \ s) = 360 := by
  unfold cost
  rw [Nat.add_comm, Finset.sum_sdiff (Finset.subset_univ s)]
  exact total t

/-- A bundle can be divided into two bundles of cost at most 92. -/
private def Splits (t : Bool) (s : Finset (Fin 11)) : Prop :=
  ∃ u ∈ s.powerset, cost t u ≤ 92 ∧ cost t (s \ u) ≤ 92

private instance (t : Bool) (s : Finset (Fin 11)) : Decidable (Splits t s) :=
  inferInstanceAs (Decidable (∃ u ∈ s.powerset,
    cost t u ≤ 92 ∧ cost t (s \ u) ≤ 92))

private theorem split_certificate (s : Finset (Fin 11)) :
    cost false s ≤ 184 → 176 ≤ cost true s →
    ¬ (Splits false s ∧ Splits true (Finset.univ \ s)) := by
  have blocks (high : Fin 32) : ∀ low : Fin 64,
      let s := bundleOfMask (finProdFinEquiv (high, low))
      cost false s ≤ 184 → 176 ≤ cost true s →
      ¬ (Splits false s ∧ Splits true (Finset.univ \ s)) := by
    fin_cases high <;> decide +kernel
  obtain ⟨mask, rfl⟩ := bundleOfMask_surjective s
  obtain ⟨⟨high, low⟩, rfl⟩ := finProdFinEquiv.surjective mask
  exact blocks high low

/-- Every cell in the corresponding witness partition has cost exactly 90. -/
theorem witness_cost : ∀ t i, cost t ((BundleAllocation.ofAssignment (witness t)).bundle i) =
    90 := by decide

private theorem allocation_total (t : Bool) (a : Allocation) :
    ∑ i, cost t ((BundleAllocation.ofAssignment a).bundle i) = 360 := by
  rw [← total t]
  exact Finset.sum_fiberwise Finset.univ a (itemCost t)

/-- Exact maximin-share semantics: a cost cap is attainable iff it is at least 90. -/
theorem caps_iff (t : Bool) (n : ℕ) : Caps t n ↔ 90 ≤ n := by
  constructor
  · rintro ⟨a, ha⟩
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)
    simp only [allocation_total, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    omega
  · intro h
    exact ⟨witness t, fun i => (witness_cost t i).symm ▸ h⟩

/-- Every complete allocation gives an agent cost at least 93. -/
theorem unavoidable_loss (a : Allocation) :
    ∃ i, 93 ≤ cost (agentType i) ((BundleAllocation.ofAssignment a).bundle i) := by
  by_contra! h
  let s := assignmentFiber a 0 ∪ assignmentFiber a 1
  have hb (i : Fin 4) : cost (agentType i) (assignmentFiber a i) ≤ 92 :=
    Nat.le_of_lt_succ (h i)
  have hs : cost false s = cost false (assignmentFiber a 0) +
      cost false (assignmentFiber a 1) :=
    group_sum a (i := 0) (j := 1) (by decide) (itemCost false)
  have hc : cost true (Finset.univ \ s) = cost true (assignmentFiber a 2) +
      cost true (assignmentFiber a 3) := by
    rw [secondGroup_complement a]
    exact group_sum a (i := 2) (j := 3) (by decide) (itemCost true)
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  change cost false (assignmentFiber a 0) ≤ 92 at h0
  change cost false (assignmentFiber a 1) ≤ 92 at h1
  change cost true (assignmentFiber a 2) ≤ 92 at h2
  change cost true (assignmentFiber a 3) ≤ 92 at h3
  have hfirst : cost false s ≤ 184 := by omega
  have hsecond : 176 ≤ cost true s := by
    have := split_cost true s
    omega
  apply split_certificate s hfirst hsecond
  refine ⟨group_split a (i := 0) (j := 1) (by decide)
    (P := fun b => cost false b ≤ 92) h0 h1, ?_⟩
  rw [secondGroup_complement a]
  exact group_split a (i := 2) (j := 3) (by decide)
    (P := fun b => cost true b ≤ 92) h2 h3

/-- Appendix B.2's minimum possible maximum cost is exactly 93. -/
theorem allocation_cap_iff (c : ℕ) :
    (∃ a : Allocation, ∀ i, cost (agentType i) ((BundleAllocation.ofAssignment a).bundle i) ≤ c) ↔
      93 ≤ c := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨i, hi⟩ := unavoidable_loss a
    exact hi.trans (ha i)
  · intro hc
    refine ⟨witness false, fun i => le_trans ?_ hc⟩
    have hw : ∀ i,
        cost (agentType i) ((BundleAllocation.ofAssignment (witness false)).bundle i) ≤ 93 := by
      decide
    exact hw i

end MMSChores

end Cslib.GameTheory.FairDivision.Indivisible
