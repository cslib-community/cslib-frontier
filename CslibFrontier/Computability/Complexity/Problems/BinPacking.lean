/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.BinPacking
public import CslibFrontier.Computability.Complexity.Problems.Partition
public import CslibFrontier.Computability.Complexity.Problems.ThreePartition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length -- shake: keep (fun_prop rules)
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List -- shake: keep (fun_prop rules)
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership -- shake: keep (fun_prop rules)
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Bin packing is strongly NP-complete

`BinPacking` is the decision problem `BIN PACKING` of [Garey and Johnson, Problem
SR1][GareyJohnson1979]. An instance (`Cslib.Complexity.BinPackingDecisionInstance`) is a
`BinPackingInstance` (item sizes and a bin capacity) with a number of bins. It is in the problem
when its items have a packing (`Cslib.Algorithms.Lean.BinPacking.IsPacking`) into at most that
many bins of the capacity. Equivalently (`Cslib.Complexity.BinPacking.mem_iff`), the items, the
positions of the list, can be put into bins below the number of bins so that no bin's load, the
sum of the sizes of its items (`Cslib.Complexity.BinPacking.load`), exceeds the capacity; the
proofs work with this form. Items of equal size are different items, and any natural numbers are
allowed.

The problem is `NP`-complete in the strong sense: with every number in unary
(`Cslib.Complexity.encBinPackingDecisionUnary`, `BinPacking_npComplete_unary`), and so also in
binary (`Cslib.Complexity.encBinPackingDecision`, `BinPacking_npComplete`).

* `NP` membership uses one bin number per item as the witness. Bin numbers are taken below the
  number of items, so the witness stays short even when the number of bins is large: with at
  least as many bins as items, every item can go into its own bin.
* Strong hardness reduces `ThreePartition` in unary (`ThreePartition_npComplete_unary`) to the
  instance with the same items, `numGroups` bins and capacity `target`
  (`Cslib.Complexity.ThreePartition.toBinPacking`). In a valid instance the items sum to
  `numGroups * target`, so bins of load at most `target` all have load exactly `target`, which is a
  3-partition. An invalid instance goes to an instance without a packing. Every instance the
  reduction produces has positive sizes, capacity and number of bins, as in Garey and Johnson
  (`Cslib.Complexity.BinPackingDecisionInstance.Positive`), so hardness holds on those instances
  (`BinPacking_positive_npHard_unary`).
* Two bins already suffice: `Partition` reduces to the instances with two bins, by doubling the
  sizes and taking their original total as the capacity (`Cslib.Complexity.Partition.toBinPacking`).

## Main definitions

* `Cslib.Complexity.BinPackingDecisionInstance`, `Cslib.Complexity.encBinPackingDecision`,
  `Cslib.Complexity.encBinPackingDecisionUnary`.
* `Cslib.Complexity.BinPacking`, `Cslib.Complexity.BinPacking.load`: the decision problem.
* `Cslib.Complexity.BinPackingDecisionInstance.Positive`: the instances of Garey and Johnson.
* `Cslib.Complexity.ThreePartition.toBinPacking`, `Cslib.Complexity.Partition.toBinPacking`: the
  reductions.

## Main results

* `Cslib.Complexity.BinPacking.mem_iff`: packings as assignments of bins to items.
* `Cslib.Complexity.BinPacking.mem_NP`, `Cslib.Complexity.BinPacking.mem_NP_unary`.
* `Cslib.Complexity.polyTimeReducible_ThreePartition_BinPacking_unary`,
  `Cslib.Complexity.BinPacking_npComplete_unary`: strong `NP`-completeness.
* `Cslib.Complexity.BinPacking_positive_npHard_unary`: strong hardness on positive instances.
* `Cslib.Complexity.BinPacking_npComplete`: `NP`-completeness in binary.
* `Cslib.Complexity.polyTimeReducible_Partition_BinPacking_two`,
  `Cslib.Complexity.BinPacking_two_npHard`: hardness with two bins.

## References

* [M. R. Garey and D. S. Johnson, *Computers and Intractability*][GareyJohnson1979], Problem SR1.
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

/-- An instance of the decision problem **bin packing**: the items and the bin capacity, and the
number of bins. -/
@[ext]
structure BinPackingDecisionInstance where
  /-- The item sizes and the bin capacity. -/
  packing : BinPackingInstance
  /-- The number of bins. -/
  bins : ℕ
  deriving DecidableEq, Repr

/-- `BinPacking.encBinPacking` (sizes and capacity in binary), then the number of bins in binary. -/
enc_structure encBinPackingDecision : BinPackingDecisionInstance where
  packing : BinPacking.encBinPacking,
  bins : encNat

namespace BinPacking

/-- The item sizes and the capacity in unary. -/
enc_structure encBinPackingUnary : BinPackingInstance where
  items : (encList encUnary),
  capacity : encUnary

end BinPacking

/-- Every number in unary: `BinPacking.encBinPackingUnary`, then the number of bins in unary. -/
enc_structure encBinPackingDecisionUnary : BinPackingDecisionInstance where
  packing : BinPacking.encBinPackingUnary,
  bins : encUnary

namespace BinPacking

/-- The load of the bin `b` when the item at position `i` goes into the bin `f i`: the sum of the
sizes of the items of the bin. -/
def load (items : List ℕ) (f : ℕ → ℕ) (b : ℕ) : ℕ :=
  (((List.range items.length).filter fun i => decide (f i = b)).map fun i => items.getD i 0).sum

end BinPacking

/-- **Bin packing** [Garey and Johnson, Problem SR1][GareyJohnson1979]: the instances whose items
have a packing (`Cslib.Algorithms.Lean.BinPacking.IsPacking`) into at most `bins` bins of the
capacity. `Cslib.Complexity.BinPacking.mem_iff` states it with an assignment of bins to items. -/
def BinPacking : Set BinPackingDecisionInstance :=
  {x | ∃ Q, Algorithms.Lean.BinPacking.IsPacking x.packing.capacity x.packing.items Q ∧
    Q.length ≤ x.bins}

/-- The instances of [Garey and Johnson, Problem SR1][GareyJohnson1979]: positive item sizes, a
positive capacity and a positive number of bins. -/
def BinPackingDecisionInstance.Positive (x : BinPackingDecisionInstance) : Prop :=
  (∀ s ∈ x.packing.items, 0 < s) ∧ 0 < x.packing.capacity ∧ 0 < x.bins

namespace BinPacking

theorem load_congr {items : List ℕ} {f g : ℕ → ℕ} (h : ∀ i < items.length, f i = g i) (b : ℕ) :
    load items f b = load items g b := by
  unfold load
  congr 2
  exact List.filter_congr fun i hi => by simp only [h i (List.mem_range.1 hi)]

/-- A bin that no item uses is empty. -/
theorem load_eq_zero {items : List ℕ} {f : ℕ → ℕ} {b : ℕ} (h : ∀ i < items.length, f i ≠ b) :
    load items f b = 0 := by
  unfold load
  rw [List.filter_eq_nil_iff.2 fun i hi => by simpa using h i (List.mem_range.1 hi)]
  rfl

/-- The size of an item is at most the load of its bin. -/
theorem size_le_load {items : List ℕ} {f : ℕ → ℕ} {i : ℕ} (hi : i < items.length) :
    items.getD i 0 ≤ load items f (f i) := by
  unfold load
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_range.2 hi, by simp⟩, rfl⟩)

/-- Putting every item into its own bin loads each bin with at most one item. -/
theorem load_id_le {items : List ℕ} {f : ℕ → ℕ} {i : ℕ} :
    load items id i ≤ load items f (f i) := by
  unfold load
  refine List.Sublist.sum_le_sum ((List.monotone_filter_right _ fun j hj => ?_).map _)
    fun _ _ => Nat.zero_le _
  simp only [id, decide_eq_true_eq] at hj ⊢
  rw [hj]

/-- The load as a sum over the positions of the items. -/
theorem load_eq_sum (items : List ℕ) (f : ℕ → ℕ) (b : ℕ) :
    load items f b = ∑ i : Fin items.length, if f i = b then items[i] else 0 := by
  classical
  rw [load, ← List.sum_toFinset _ (List.nodup_range.filter _)]
  rw [show ((List.range items.length).filter fun i => decide (f i = b)).toFinset =
      (Finset.range items.length).filter fun i => f i = b by ext; simp]
  rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range (fun i => if f i = b then
    items.getD i 0 else 0)]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- The loads of the bins below `m` add up to the total size when every item goes into one of
them. -/
theorem sum_load {items : List ℕ} {f : ℕ → ℕ} {m : ℕ} (hf : ∀ i < items.length, f i < m) :
    ∑ b ∈ Finset.range m, load items f b = items.sum := by
  calc ∑ b ∈ Finset.range m, load items f b
      = ∑ i : Fin items.length, ∑ b ∈ Finset.range m, if f i = b then items[i] else 0 := by
        simp only [load_eq_sum]
        exact Finset.sum_comm
    _ = ∑ i : Fin items.length, items[i.val] :=
        Finset.sum_congr rfl fun i _ => by simp [Finset.sum_ite_eq, hf i i.isLt]
    _ = items.sum := Fin.sum_univ_getElem items

private theorem map_getD_range (l : List ℕ) :
    (List.range l.length).map (fun i => l.getD i 0) = l := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

private theorem load_cons (a : ℕ) (l : List ℕ) (f : ℕ → ℕ) (b : ℕ) :
    load (a :: l) f b = (if f 0 = b then a else 0) + load l (fun i => f (i + 1)) b := by
  unfold load
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  split <;> simp_all [Function.comp_def, List.map_map]

/-! ### Packings and assignments -/

/-- The bins of an assignment `f` of bins below `m` to the items: bin `b` holds the items that `f`
puts into it. -/
private def binsOf (items : List ℕ) (f : ℕ → ℕ) (m : ℕ) : List (List ℕ) :=
  (List.range m).map fun b =>
    ((List.range items.length).filter fun i => decide (f i = b)).map fun i => items.getD i 0

private theorem isPacking_binsOf {items : List ℕ} {f : ℕ → ℕ} {m C : ℕ}
    (hf : ∀ i < items.length, f i < m) (hload : ∀ b, load items f b ≤ C) :
    Algorithms.Lean.BinPacking.IsPacking C items (binsOf items f m) := by
  refine ⟨?_, fun B hB => ?_⟩
  · -- Each position lies in exactly one bin.
    have hP : ((List.range m).flatMap fun b =>
        (List.range items.length).filter fun i => decide (f i = b)).Perm
          (List.range items.length) := by
      refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).2 fun i => ?_
      · refine List.nodup_flatMap.2 ⟨fun b _ => List.nodup_range.filter _, ?_⟩
        refine List.nodup_range.pairwise_of_forall_ne fun b _ c _ hbc => ?_
        exact List.disjoint_left.2 fun {i} hi hc => by
          simp only [List.mem_filter, decide_eq_true_eq] at hi hc
          exact hbc (hi.2.symm.trans hc.2)
      · simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨f i, hf i h, h, rfl⟩⟩
    unfold binsOf
    rw [← List.flatMap_def]
    simpa only [List.map_flatMap, map_getD_range] using hP.map fun i => items.getD i 0
  · unfold binsOf at hB
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hB
    exact hload b

/-- Items that the bins `Q` hold can be assigned to bins below `Q.length`, each bin `b` loaded by
at most the size of `Q`'s bin `b`. -/
private theorem exists_assignment :
    ∀ (items : List ℕ) (Q : List (List ℕ)), Q.flatten.Perm items →
      ∃ f : ℕ → ℕ, (∀ i < items.length, f i < Q.length) ∧ ∀ b, load items f b ≤ (Q.getD b []).sum
  | [], _, _ => ⟨fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _), fun _ => by simp [load]⟩
  | a :: l, Q, hQ => by
    obtain ⟨B, hB, haB⟩ := List.mem_flatten.1 (hQ.mem_iff.2 List.mem_cons_self)
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hB
    -- Take `a` out of bin `c` and assign the rest.
    have hperm : Q.flatten.Perm (a :: (Q.set c (Q[c].erase a)).flatten) := by
      conv_lhs => rw [← List.take_append_drop c Q, List.drop_eq_getElem_cons hc]
      rw [List.set_eq_take_append_cons_drop, ite_eq_left hc]
      simp only [List.flatten_append, List.flatten_cons]
      exact (((List.perm_cons_erase haB).append_right _).append_left _).trans List.perm_middle
    obtain ⟨f, hf, hload⟩ := exists_assignment l _ ((List.perm_cons a).1 (hperm.symm.trans hQ))
    refine ⟨fun | 0 => c | j + 1 => f j, fun i hi => ?_, fun b => ?_⟩
    · rcases i with - | j
      · exact hc
      · simpa using hf j (by simpa using hi)
    · rw [load_cons]
      by_cases hb : c = b
      · subst hb
        have e₁ : (Q.set c (Q[c].erase a)).getD c [] = Q[c].erase a := by simp [hc]
        have e₂ : Q.getD c [] = Q[c] := by simp [hc]
        have h := hload c
        rw [e₁] at h
        rw [e₂, ← List.sum_erase haB, ite_eq_left rfl]
        exact Nat.add_le_add_left h a
      · have e : (Q.set c (Q[c].erase a)).getD b [] = Q.getD b [] := by
          simp [hb]
        have h := hload b
        rw [e] at h
        rw [ite_eq_right hb, Nat.zero_add]
        exact h

/-- **Packings are assignments**: an instance is in `BinPacking` exactly when its items can be put
into bins below `bins`, each of load at most the capacity. -/
theorem mem_iff {x : BinPackingDecisionInstance} :
    x ∈ BinPacking ↔ ∃ f : ℕ → ℕ, (∀ i < x.packing.items.length, f i < x.bins) ∧
      ∀ b, load x.packing.items f b ≤ x.packing.capacity := by
  constructor
  · rintro ⟨Q, hQ, hlen⟩
    obtain ⟨f, hf, hload⟩ := exists_assignment _ Q hQ.perm
    refine ⟨f, fun i hi => (hf i hi).trans_le hlen, fun b => (hload b).trans ?_⟩
    rw [List.getD_eq_getElem?_getD]
    cases h : Q[b]? with
    | none => simp
    | some B => simpa using hQ.sum_le B (List.mem_iff_getElem?.2 ⟨b, h⟩)
  · rintro ⟨f, hf, hload⟩
    exact ⟨_, isPacking_binsOf hf hload, by simp [binsOf]⟩

/-! ### Membership in `NP` -/

/-- The numbers of an instance side by side, for the check. -/
private structure Flat where
  items : List ℕ
  capacity : ℕ
  bins : ℕ

private enc_structure encFlat : Flat where
  items : (encList encNat), capacity : encNat, bins : encNat

/-- The check of a list of bin numbers on the numbers side by side: every item goes into a bin
below the number of bins, and the load of that bin is at most the capacity. -/
private def checkFlat (q : Flat × List ℕ) : Bool :=
  (List.range q.1.items.length).all fun i =>
    decide (q.2.getD i 0 < q.1.bins) &&
      decide ((((List.range q.1.items.length).filter fun j =>
        decide (q.2.getD j 0 = q.2.getD i 0)).map fun j => q.1.items.getD j 0).sum ≤
          q.1.capacity)

/-- The check of a list of bin numbers. -/
private def check (q : BinPackingDecisionInstance × List ℕ) : Bool :=
  checkFlat (⟨q.1.packing.items, q.1.packing.capacity, q.1.bins⟩, q.2)

private theorem computableInPolyTime_check :
    ComputableInPolyTime check (encProd encBinPackingDecision (encList encNat)) encBool := by
  have hc : ComputableInPolyTime checkFlat (encProd encFlat (encList encNat)) encBool := by
    unfold checkFlat
    fun_prop
  unfold check
  fun_prop

private theorem check_eq_true_iff (x : BinPackingDecisionInstance) (cs : List ℕ) :
    check (x, cs) = true ↔ ∀ i < x.packing.items.length, cs.getD i 0 < x.bins ∧
      load x.packing.items (fun j => cs.getD j 0) (cs.getD i 0) ≤ x.packing.capacity := by
  simp only [check, checkFlat, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, load]

/-- **`BinPacking` is in `NP`** in binary, with a list of bin numbers, one for each item, as the
witness. -/
theorem mem_NP : BinPacking ∈ NP encBinPackingDecision := by
  refine mem_NP_of_check (p := 2 * Polynomial.X ^ 2 + Polynomial.X) (.list .nat)
    computableInPolyTime_check ?_ ?_
  · intro x cs h
    have h := (check_eq_true_iff x cs).1 h
    refine mem_iff.2 ⟨fun j => cs.getD j 0, fun i hi => (h i hi).1, fun b => ?_⟩
    by_cases hb : ∃ i < x.packing.items.length, cs.getD i 0 = b
    · obtain ⟨i, hi, rfl⟩ := hb
      exact (h i hi).2
    · push Not at hb
      rw [load_eq_zero hb]
      exact Nat.zero_le _
  · intro x hx
    obtain ⟨f, hf, hload⟩ := mem_iff.1 hx
    have hlen₁ : x.packing.items.length ≤ (encBinPacking x.packing).length := by
      rw [encBinPacking_apply]
      exact (length_le_length_encList _ _).trans
        (length_le_encProd_left _ _ (x.packing.items, x.packing.capacity))
    have hlen : x.packing.items.length ≤ (encBinPackingDecision x).length := by
      rw [encBinPackingDecision_apply]
      exact hlen₁.trans (length_le_encProd_left _ _ (x.packing, x.bins))
    obtain ⟨f', hf'n, hf'bins, hf'load⟩ : ∃ f' : ℕ → ℕ,
        (∀ i < x.packing.items.length, f' i ≤ x.packing.items.length) ∧
        (∀ i < x.packing.items.length, f' i < x.bins) ∧
        ∀ i < x.packing.items.length, load x.packing.items f' (f' i) ≤ x.packing.capacity := by
      by_cases hb : x.bins ≤ x.packing.items.length
      · exact ⟨f, fun i hi => (hf i hi).le.trans hb, hf, fun i _ => hload _⟩
      · exact ⟨id, fun i hi => hi.le, fun i hi => hi.trans (not_le.1 hb),
          fun i _ => load_id_le.trans (hload _)⟩
    have hg : ∀ j < x.packing.items.length,
        ((List.range x.packing.items.length).map f').getD j 0 = f' j := fun j hj => by
      simp [List.getD_eq_getElem?_getD, hj]
    refine ⟨(List.range x.packing.items.length).map f', ?_, ?_⟩
    · rw [check_eq_true_iff]
      intro i hi
      rw [hg i hi, load_congr (g := f') hg]
      exact ⟨hf'bins i hi, hf'load i hi⟩
    · have h := length_encList_le encNat ((List.range x.packing.items.length).map f') fun a ha => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
        exact (length_encNat_le_self _).trans (hf'n i (List.mem_range.1 hi))
      rw [List.length_map, List.length_range] at h
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      nlinarith

private theorem computableInPolyTime_id_unary_to_binary :
    ComputableInPolyTime (fun x : BinPackingDecisionInstance => x)
      encBinPackingDecisionUnary encBinPackingDecision := by
  have h1 : ComputableInPolyTime (fun x : BinPackingDecisionInstance => x.packing.items)
      encBinPackingDecisionUnary (encList encNat) := by
    simpa only [Function.comp_def, List.map_id'] using
      (ComputableInPolyTime.map unary_to_binary).comp
        (encBinPackingUnary_items_polyTime (encBinPackingDecisionUnary_packing_polyTime id'))
  exact encBinPackingDecision_mk_polyTime (encBinPacking_mk_polyTime h1 (by polytime))
    (by polytime)

/-- **`BinPacking` is in `NP`** with every number in unary. -/
theorem mem_NP_unary : BinPacking ∈ NP encBinPackingDecisionUnary :=
  PolyTimeReducible.mem_NP ⟨id, computableInPolyTime_id_unary_to_binary, fun _ => Iff.rfl⟩ mem_NP

end BinPacking

/-! ### Strong hardness: the reduction from 3-partition -/

namespace ThreePartition

/-- Whether a 3-partition instance is valid (`ThreePartitionInstance.Valid`): positive group
count, `3 * numGroups` items summing to `numGroups * target`, and every item strictly between
`target / 4` and `target / 2`. -/
def validBool (x : ThreePartitionInstance) : Bool :=
  decide (0 < x.numGroups) && decide (x.numbers.length = 3 * x.numGroups) &&
    decide (x.numbers.sum = x.numGroups * x.target) &&
    x.numbers.all fun s => decide (x.target < 4 * s) && decide (2 * s < x.target)

theorem validBool_eq_true_iff (x : ThreePartitionInstance) :
    validBool x = true ↔ x.Valid := by
  simp only [validBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

/-- **The reduction from `ThreePartition`**: the same items, `numGroups` bins and capacity
`target` for a valid instance, and otherwise one bin of capacity `1` and one item of size `2`,
which has no packing. -/
def toBinPacking (x : ThreePartitionInstance) : BinPackingDecisionInstance :=
  if validBool x then ⟨⟨x.numbers, x.target⟩, x.numGroups⟩ else ⟨⟨[2], 1⟩, 1⟩

private theorem computableInPolyTime_id_unary_to_binary :
    ComputableInPolyTime (fun x : ThreePartitionInstance => x)
      encThreePartitionUnary encThreePartition := by
  have h1 : ComputableInPolyTime (fun x : ThreePartitionInstance => x.numbers)
      encThreePartitionUnary (encList encNat) := by
    simpa only [Function.comp_def, List.map_id'] using
      (ComputableInPolyTime.map unary_to_binary).comp
        (encThreePartitionUnary_numbers_polyTime id')
  exact encThreePartition_mk_polyTime h1 (by polytime) (by polytime)

open scoped BinPacking in
/-- The reduction is polynomial-time in unary. -/
theorem computableInPolyTime_toBinPacking :
    ComputableInPolyTime toBinPacking encThreePartitionUnary encBinPackingDecisionUnary := by
  have hv : ComputableInPolyTime validBool encThreePartition encBool := by
    polytime [validBool]
  have hv' : ComputableInPolyTime validBool encThreePartitionUnary encBool :=
    hv.comp computableInPolyTime_id_unary_to_binary
  unfold toBinPacking
  fun_prop

/-- **Correctness of the reduction**: a valid instance has a 3-partition exactly when its items go
into `numGroups` bins of capacity `target`. -/
theorem toBinPacking_mem_iff (x : ThreePartitionInstance) :
    toBinPacking x ∈ BinPacking ↔ x ∈ ThreePartition := by
  unfold toBinPacking
  by_cases hv : validBool x
  · have hV := (validBool_eq_true_iff x).1 hv
    rw [ite_eq_left hv]
    rw [BinPacking.mem_iff]
    constructor
    · rintro ⟨f, hf, hload⟩
      -- The loads are at most `target` and add up to `numGroups * target`, so all equal `target`.
      have hsum := BinPacking.sum_load (m := x.numGroups) hf
      rw [hV.sum_eq] at hsum
      have heq : ∀ b < x.numGroups, BinPacking.load x.numbers f b = x.target := by
        by_contra hne
        push Not at hne
        obtain ⟨b, hb, hlt⟩ := hne
        have hlt' : BinPacking.load x.numbers f b < x.target := lt_of_le_of_ne (hload b) hlt
        have := Finset.sum_lt_sum (s := Finset.range x.numGroups)
          (fun c _ => hload c) ⟨b, Finset.mem_range.2 hb, hlt'⟩
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
        rw [hsum, mul_comm] at this
        exact lt_irrefl _ this
      refine ⟨hV, fun i => ⟨f i, hf i i.isLt⟩, fun j => ?_⟩
      rw [← heq j j.isLt, BinPacking.load_eq_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by simp [Fin.ext_iff]
    · rintro ⟨-, assign, hassign⟩
      refine ⟨fun i => if h : i < x.numbers.length then (assign ⟨i, h⟩).val else 0,
        fun i hi => by simp [hi], fun b => ?_⟩
      by_cases hb : b < x.numGroups
      · refine le_of_eq ?_
        rw [← hassign ⟨b, hb⟩, BinPacking.load_eq_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ => by simp [Fin.ext_iff]
      · rw [BinPacking.load_eq_zero fun i hi => by simp only [hi, dite_true]; omega]
        exact Nat.zero_le _
  · rw [ite_eq_right hv]
    refine ⟨fun h => ?_, fun h => absurd ((validBool_eq_true_iff x).2 h.1) hv⟩
    obtain ⟨f, -, hload⟩ := BinPacking.mem_iff.1 h
    have := (BinPacking.size_le_load (items := [2]) (f := f) (i := 0) (by simp)).trans (hload _)
    simp at this

/-- The reduction produces only instances of Garey and Johnson: positive sizes, capacity and
number of bins. -/
theorem toBinPacking_positive (x : ThreePartitionInstance) : (toBinPacking x).Positive := by
  unfold toBinPacking
  by_cases hv : validBool x
  · obtain ⟨hpos, hlen, -, hb⟩ := (validBool_eq_true_iff x).1 hv
    rw [ite_eq_left hv]
    refine ⟨fun s hs => ?_, show 0 < x.target from ?_, hpos⟩
    · have := hb s hs
      omega
    · obtain ⟨s, hs⟩ := List.exists_mem_of_length_pos (by omega : 0 < x.numbers.length)
      have := hb s hs
      omega
  · rw [ite_eq_right hv]
    exact ⟨by simp, by simp, by simp⟩

end ThreePartition

/-- `ThreePartition` reduces to `BinPacking` in polynomial time with every number in unary. -/
theorem polyTimeReducible_ThreePartition_BinPacking_unary :
    PolyTimeReducible encThreePartitionUnary encBinPackingDecisionUnary ThreePartition BinPacking :=
  ⟨ThreePartition.toBinPacking, ThreePartition.computableInPolyTime_toBinPacking,
    fun x => (ThreePartition.toBinPacking_mem_iff x).symm⟩

/-- **`BinPacking` is strongly `NP`-hard on the instances of Garey and Johnson**: with every number
in unary, and positive sizes, capacity and number of bins. -/
theorem BinPacking_positive_npHard_unary :
    NPHard encBinPackingDecisionUnary {x | x ∈ BinPacking ∧ x.Positive} :=
  ThreePartition_npHard_unary.trans ⟨ThreePartition.toBinPacking,
    ThreePartition.computableInPolyTime_toBinPacking, fun x =>
      ⟨fun h => ⟨(ThreePartition.toBinPacking_mem_iff x).2 h,
        ThreePartition.toBinPacking_positive x⟩,
      fun h => (ThreePartition.toBinPacking_mem_iff x).1 h.1⟩⟩

/-- **`BinPacking` is strongly `NP`-complete** [Garey and Johnson, Problem
SR1][GareyJohnson1979]: `NP`-complete with every number in unary. -/
theorem BinPacking_npComplete_unary : NPComplete encBinPackingDecisionUnary BinPacking :=
  ⟨BinPacking.mem_NP_unary,
    ThreePartition_npHard_unary.trans polyTimeReducible_ThreePartition_BinPacking_unary⟩

/-- **`BinPacking` is `NP`-complete** with every number in binary. -/
theorem BinPacking_npComplete : NPComplete encBinPackingDecision BinPacking :=
  ⟨BinPacking.mem_NP, BinPacking_npComplete_unary.2.trans
    ⟨id, BinPacking.computableInPolyTime_id_unary_to_binary, fun _ => Iff.rfl⟩⟩

/-! ### Two bins: the reduction from partition -/

namespace BinPacking

private theorem sum_map_filter_add_sum_map_filter_not (L : List ℕ) (h : ℕ → ℕ) (p : ℕ → Bool) :
    ((L.filter p).map h).sum + ((L.filter fun i => !p i).map h).sum = (L.map h).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases hp : p a <;> simp only [List.filter_cons, hp, Bool.not_true, Bool.not_false, ite_true,
      ite_false, Bool.false_eq_true, List.map_cons, List.sum_cons] <;> omega

/-- With two bins, the loads of the two bins add up to the total size. -/
private theorem load_zero_add_load_one {items : List ℕ} {f : ℕ → ℕ}
    (hf : ∀ i < items.length, f i < 2) : load items f 0 + load items f 1 = items.sum := by
  have h := sum_map_filter_add_sum_map_filter_not (List.range items.length)
    (fun i => items.getD i 0) fun i => decide (f i = 0)
  rw [map_getD_range] at h
  unfold load
  rw [← h]
  congr 3
  refine List.filter_congr fun i hi => ?_
  rcases (by have := hf i (List.mem_range.1 hi); omega : f i = 0 ∨ f i = 1) with h | h <;>
    simp [h]

end BinPacking

namespace Partition

/-- **The reduction from `Partition`**: double every number, take two bins, and let the capacity
be the total of the original numbers. -/
def toBinPacking (l : List ℕ) : BinPackingDecisionInstance := ⟨⟨l.map (2 * ·), l.sum⟩, 2⟩

/-- The reduction to `BinPacking` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_toBinPacking :
    ComputableInPolyTime toBinPacking (encList encNat) encBinPackingDecision := by
  unfold toBinPacking
  fun_prop

private theorem getD_toBinPacking (l : List ℕ) (i : ℕ) :
    (toBinPacking l).packing.items.getD i 0 = 2 * l.getD i 0 := by
  cases h : l[i]? <;> simp [toBinPacking, List.getD_eq_getElem?_getD, List.getElem?_map, h]

private theorem load_toBinPacking (l : List ℕ) (f : ℕ → ℕ) (b : ℕ) :
    BinPacking.load (toBinPacking l).packing.items f b = 2 * BinPacking.load l f b := by
  have hlen : (toBinPacking l).packing.items.length = l.length := by simp [toBinPacking]
  unfold BinPacking.load
  rw [hlen]
  simp only [getD_toBinPacking]
  rw [List.sum_map_mul_left]

/-- **Correctness of the reduction to `BinPacking`**: two loads of at most the total, on the
doubled numbers, are both exactly half of it. -/
theorem toBinPacking_mem_iff (l : List ℕ) : toBinPacking l ∈ BinPacking ↔ l ∈ Partition := by
  rw [BinPacking.mem_iff, mem_Partition_iff_sublist]
  constructor
  · rintro ⟨f, hf, hload⟩
    have hf2 : ∀ i < l.length, f i < 2 := by simpa [toBinPacking] using hf
    have h0 := hload 0
    have h1 := hload 1
    rw [load_toBinPacking] at h0 h1
    have hsum := BinPacking.load_zero_add_load_one hf2
    let w : List Bool := (List.range l.length).map fun i => decide (f i = 0)
    refine ⟨maskSelect l w, maskSelect_sublist l w, ?_⟩
    have hsel : (maskSelect l w).sum = BinPacking.load l f 0 := by
      rw [maskSelect_eq_map_filter_range l w 0]
      unfold BinPacking.load
      congr 2
      refine List.filter_congr fun i hi => ?_
      simp [w, List.getD_eq_getElem?_getD, List.mem_range.1 hi]
    simp only [toBinPacking] at h0 h1
    omega
  · rintro ⟨s, hs, hsum⟩
    obtain ⟨w, -, rfl⟩ := exists_maskSelect_eq hs
    let f : ℕ → ℕ := fun i => if w.getD i false then 0 else 1
    have hf2 : ∀ i < l.length, f i < 2 := fun i _ => by simp only [f]; split <;> omega
    have hsel : (maskSelect l w).sum = BinPacking.load l f 0 := by
      rw [maskSelect_eq_map_filter_range l w 0]
      unfold BinPacking.load
      congr 2
      refine List.filter_congr fun i _ => ?_
      simp [f]
    have hadd := BinPacking.load_zero_add_load_one hf2
    refine ⟨f, fun i hi => ?_, fun b => ?_⟩
    · simpa [toBinPacking] using hf2 i (by simpa [toBinPacking] using hi)
    · rw [load_toBinPacking]
      simp only [toBinPacking]
      obtain rfl | rfl | hb : b = 0 ∨ b = 1 ∨ 2 ≤ b := by omega
      · omega
      · omega
      · rw [BinPacking.load_eq_zero (fun i hi => ?_)]
        · omega
        · have := hf2 i hi
          omega

end Partition

/-- `Partition` reduces in polynomial time to `BinPacking` restricted to two bins. -/
theorem polyTimeReducible_Partition_BinPacking_two :
    PolyTimeReducible (encList encNat) encBinPackingDecision Partition
      {x | x ∈ BinPacking ∧ x.bins = 2} :=
  ⟨Partition.toBinPacking, Partition.computableInPolyTime_toBinPacking,
    fun l => ⟨fun h => ⟨(Partition.toBinPacking_mem_iff l).2 h, rfl⟩,
      fun h => (Partition.toBinPacking_mem_iff l).1 h.1⟩⟩

/-- **`BinPacking` is `NP`-hard already with two bins**, in binary. -/
theorem BinPacking_two_npHard : NPHard encBinPackingDecision {x | x ∈ BinPacking ∧ x.bins = 2} :=
  Partition_npHard.trans polyTimeReducible_Partition_BinPacking_two

end Cslib.Complexity
