/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Powerset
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

private theorem group_split (a : Fin 11 → Fin 4) {i j : Fin 4} (hne : i ≠ j)
    {P : Finset (Fin 11) → Prop} (hi : P (assignmentFiber a i)) (hj : P (assignmentFiber a j)) :
    ∃ u ∈ (assignmentFiber a i ∪ assignmentFiber a j).powerset,
      P u ∧ P ((assignmentFiber a i ∪ assignmentFiber a j) \ u) :=
  ⟨_, Finset.mem_powerset.mpr Finset.subset_union_left, hi,
    (Finset.union_sdiff_cancel_left ((BundleAllocation.ofAssignment a).pairwiseDisjoint hne)).symm ▸
      hj⟩

private def SplitsBy (P : Finset (Fin 11) → Prop) (s : Finset (Fin 11)) : Prop :=
  ∃ u ∈ s.powerset, P u ∧ P (s \ u)

private theorem allocation_splits (a : Fin 11 → Fin 4)
    (P : Bool → Finset (Fin 11) → Prop)
    (h : ∀ i : Fin 4, P (decide (2 ≤ i.val)) (assignmentFiber a i)) :
    let s := assignmentFiber a 0 ∪ assignmentFiber a 1
    SplitsBy (P false) s ∧ SplitsBy (P true) (Finset.univ \ s) := by
  dsimp only
  rw [secondGroup_complement]
  exact ⟨group_split a (i := 0) (j := 1) (by decide) (h 0) (h 1),
    group_split a (i := 2) (j := 3) (by decide) (h 2) (h 3)⟩

/-- Bounds on the two bundles in each split give bounds on the corresponding group totals. -/
private theorem split_weights (v : Bool → Fin 11 → ℕ) {P Q : ℕ → Prop} {s : Finset (Fin 11)}
    (h : SplitsBy (fun b => P (∑ g ∈ b, v false g)) s ∧
      SplitsBy (fun b => P (∑ g ∈ b, v true g)) (Finset.univ \ s))
    (combine : ∀ x y, P x → P y → Q (x + y)) :
    Q (∑ g ∈ s, v false g) ∧ Q (∑ g ∈ Finset.univ \ s, v true g) := by
  have weight_of_split (t : Bool) (group : Finset (Fin 11))
      (hsplit : SplitsBy (fun b => P (∑ g ∈ b, v t g)) group) :
      Q (∑ g ∈ group, v t g) := by
    obtain ⟨u, hu, hleft, hright⟩ := hsplit
    have hsum : (∑ g ∈ u, v t g) + (∑ g ∈ group \ u, v t g) = ∑ g ∈ group, v t g := by
      rw [add_comm, Finset.sum_sdiff (Finset.mem_powerset.mp hu)]
    exact hsum ▸ combine _ _ hleft hright
  exact ⟨weight_of_split false s h.1, weight_of_split true _ h.2⟩

/-- The explicit MMS partitions in the source, as assignment functions. -/
private def witness (t : Bool) : Fin 11 → Fin 4 :=
  if t then ![1, 2, 3, 0, 1, 3, 0, 2, 3, 0, 1]
  else ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3]

namespace MMSImpossibility

/-- The source's additive valuations, with `false` for type 1 and `true` for type 2. -/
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

private abbrev Splits (t : Bool) := SplitsBy (fun b => 21 ≤ value t b)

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

/-- Every cell in the corresponding witness partition has value exactly 21. -/
private theorem witness_value : ∀ t i,
    value t ((BundleAllocation.ofAssignment (witness t)).bundle i) =
      21 := by decide

/-- Exact maximin-share semantics: a threshold is attainable iff it is at most 21. -/
theorem guarantees_iff (t : Bool) (n : ℕ) : Guarantees t n ↔ n ≤ 21 := by
  constructor
  · rintro ⟨a, ha⟩
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)
    have htotal : (∑ i, value t ((BundleAllocation.ofAssignment a).bundle i)) = 84 :=
      (Finset.sum_fiberwise Finset.univ a (itemValue t)).trans (total t)
    simp only [htotal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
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
  have hsplit : Splits false s ∧ Splits true (Finset.univ \ s) :=
    allocation_splits a (fun t b => 21 ≤ value t b) fun i => Nat.succ_le_of_lt (h i)
  obtain ⟨hfirst, hrest⟩ : 42 ≤ value false s ∧ 42 ≤ value true (Finset.univ \ s) :=
    split_weights itemValue (P := (21 ≤ ·)) (Q := (42 ≤ ·)) hsplit (fun _ _ => Nat.add_le_add)
  have htotal : value true s + value true (Finset.univ \ s) = 84 :=
    (s.sum_add_sum_compl (itemValue true)).trans (total true)
  have hsecond : value true s ≤ 42 := by omega
  exact split_certificate s hfirst hsecond hsplit

end MMSImpossibility

namespace MMSChores

open MMSImpossibility (Allocation agentType)

/-- The source's additive costs, with `false` for type 1 and `true` for type 2. -/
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

private abbrev Splits (t : Bool) := SplitsBy (fun b => cost t b ≤ 92)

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
private theorem witness_cost : ∀ t i,
    cost t ((BundleAllocation.ofAssignment (witness t)).bundle i) =
      90 := by decide

/-- Exact maximin-share semantics: a cost cap is attainable iff it is at least 90. -/
theorem caps_iff (t : Bool) (n : ℕ) : Caps t n ↔ 90 ≤ n := by
  constructor
  · rintro ⟨a, ha⟩
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)
    have htotal : (∑ i, cost t ((BundleAllocation.ofAssignment a).bundle i)) = 360 :=
      (Finset.sum_fiberwise Finset.univ a (itemCost t)).trans (total t)
    simp only [htotal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    omega
  · intro h
    exact ⟨witness t, fun i => (witness_cost t i).symm ▸ h⟩

/-- Every complete allocation gives an agent cost at least 93. -/
theorem unavoidable_loss (a : Allocation) :
    ∃ i, 93 ≤ cost (agentType i) ((BundleAllocation.ofAssignment a).bundle i) := by
  by_contra! h
  let s := assignmentFiber a 0 ∪ assignmentFiber a 1
  have hsplit : Splits false s ∧ Splits true (Finset.univ \ s) :=
    allocation_splits a (fun t b => cost t b ≤ 92) fun i => Nat.le_of_lt_succ (h i)
  obtain ⟨hfirst, hrest⟩ : cost false s ≤ 184 ∧ cost true (Finset.univ \ s) ≤ 184 :=
    split_weights itemCost (P := (· ≤ 92)) (Q := (· ≤ 184)) hsplit (fun _ _ => Nat.add_le_add)
  have htotal : cost true s + cost true (Finset.univ \ s) = 360 :=
    (s.sum_add_sum_compl (itemCost true)).trans (total true)
  have hsecond : 176 ≤ cost true s := by omega
  exact split_certificate s hfirst hsecond hsplit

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
