/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Partition
public import CslibFrontier.Computability.Complexity.Problems.SubsetSum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import Mathlib.Data.List.GetD

/-!
# Pseudo-polynomial tractability of `SubsetSum` and `Partition`

`SubsetSum` and `Partition` are `NP`-complete when all integers are encoded in binary
(`Cslib.Complexity.SubsetSum_npComplete`, `Cslib.Complexity.Partition_npComplete`), but neither
problem is strongly `NP`-complete [Garey and Johnson, Section 4.2 and Appendix A3.2, Problems SP12
and SP13][GareyJohnson1979]. The standard Boolean dynamic program
(`Cslib.Complexity.SubsetSum.boolTable`) [Kleinberg and Tardos, Section 6.4][KleinbergTardos2006]
maintains a reachability vector of length `target + 1` and places `SubsetSum` in `P` as soon as
the target is encoded in unary, even with candidate numbers still in binary
(`Cslib.Complexity.SubsetSum.targetUnary_mem_P`). Clamping any binary target to the unary sum of
the candidates gives polynomial-time solvability when the candidate numbers are in unary and the
target is in binary (`Cslib.Complexity.SubsetSum.numbersUnary_mem_P`), when both are in unary
(`Cslib.Complexity.SubsetSum.unary_mem_P`), and for unary-encoded `Partition`
(`Cslib.Complexity.Partition.unary_mem_P`).

## Main definitions

* `Cslib.Complexity.encSubsetSumTargetUnary`: `SubsetSumInstance` with binary candidate numbers
  and unary target.
* `Cslib.Complexity.encSubsetSumNumbersUnary`: `SubsetSumInstance` with unary candidate numbers
  and binary target.
* `Cslib.Complexity.encSubsetSumUnary`: `SubsetSumInstance` with unary candidate numbers and
  unary target.
* `Cslib.Complexity.SubsetSum.boolStep`, `Cslib.Complexity.SubsetSum.boolTable`,
  `Cslib.Complexity.SubsetSum.targetUnaryDecider`: Boolean reachability dynamic program and
  polynomial-time decider.

## Main results

* `Cslib.Complexity.SubsetSum.boolTable_getD_iff`: entry `j ≤ target` of `boolTable xs target` is
  `true` iff some subsequence of `xs` sums to `j`.
* `Cslib.Complexity.SubsetSum.targetUnaryDecider_eq_true_iff`: `targetUnaryDecider` decides
  `SubsetSum`.
* `Cslib.Complexity.SubsetSum.computableInPolyTime_boolTable`: `boolTable` is computable in
  polynomial time on unary inputs.
* `Cslib.Complexity.SubsetSum.targetUnary_mem_P`: `SubsetSum ∈ P encSubsetSumTargetUnary`.
* `Cslib.Complexity.SubsetSum.numbersUnary_mem_P`: `SubsetSum ∈ P encSubsetSumNumbersUnary`.
* `Cslib.Complexity.SubsetSum.unary_mem_P`: `SubsetSum ∈ P encSubsetSumUnary`.
* `Cslib.Complexity.Partition.unary_mem_P`: `Partition ∈ P (encList encUnary)`.

## References

* [M. R. Garey and D. S. Johnson, *Computers and Intractability*, Section 4.2 and Appendix A3.2,
  Problems SP12 and SP13][GareyJohnson1979]
* [J. Kleinberg and E. Tardos, *Algorithm Design*, Section 6.4][KleinbergTardos2006]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime
open scoped List

/-- Encoding of `SubsetSumInstance` with candidate numbers in binary and target in unary. -/
enc_structure encSubsetSumTargetUnary : SubsetSumInstance where
  numbers : (encList encNat), target : encUnary

attribute [fun_prop] encSubsetSumTargetUnary_numbers_polyTime
  encSubsetSumTargetUnary_target_polyTime encSubsetSumTargetUnary_mk_polyTime

/-- Encoding of `SubsetSumInstance` with candidate numbers in unary and target in binary. -/
enc_structure encSubsetSumNumbersUnary : SubsetSumInstance where
  numbers : (encList encUnary), target : encNat

attribute [fun_prop] encSubsetSumNumbersUnary_numbers_polyTime
  encSubsetSumNumbersUnary_target_polyTime encSubsetSumNumbersUnary_mk_polyTime

/-- Encoding of `SubsetSumInstance` with both candidate numbers and target in unary. -/
enc_structure encSubsetSumUnary : SubsetSumInstance where
  numbers : (encList encUnary), target : encUnary

attribute [fun_prop] encSubsetSumUnary_numbers_polyTime encSubsetSumUnary_target_polyTime
  encSubsetSumUnary_mk_polyTime

namespace SubsetSum

/-- One Boolean dynamic-programming step for subset sum: given target `target`, reachability table
`dp` of length `target + 1`, and a candidate weight `a`, entry `j` becomes `true` iff `j` was
already reachable or `a ≤ j` and `j - a` was reachable. -/
@[expose] def boolStep (target : ℕ) (dp : List Bool) (a : ℕ) : List Bool :=
  (List.range (target + 1)).map fun j =>
    dp.getD j false || (decide (a ≤ j) && dp.getD (j - a) false)

/-- Boolean reachability table of length `target + 1` after processing candidate numbers `xs` from
the initial table `[true, false, …, false]`. -/
@[expose] def boolTable (xs : List ℕ) (target : ℕ) : List Bool :=
  xs.foldl (boolStep target) (true :: List.replicate target false)

/-- Dynamic-programming decider for `SubsetSum` with unary target: clamp each candidate `a` to
`min a (x.target + 1)` (preserving all reachable sums `≤ x.target`) and read entry `x.target`. -/
@[expose] def targetUnaryDecider (x : SubsetSumInstance) : Bool :=
  (boolTable (x.numbers.map fun a => min a (x.target + 1)) x.target).getD x.target false

theorem boolTable_length (xs : List ℕ) (target : ℕ) :
    (boolTable xs target).length = target + 1 := by
  induction xs using List.reverseRecOn with
  | nil => simp [boolTable]
  | append_singleton rest a _ => simp [boolTable, boolStep]

/-- Entry `j ≤ target` of `boolTable xs target` is `true` iff some subsequence of `xs` sums to `j`
[Kleinberg and Tardos, Section 6.4][KleinbergTardos2006]. -/
theorem boolTable_getD_iff (xs : List ℕ) (target j : ℕ) (hj : j ≤ target) :
    (boolTable xs target).getD j false = true ↔ ∃ s, s <+ xs ∧ s.sum = j := by
  induction xs using List.reverseRecOn generalizing j with
  | nil =>
    cases j with
    | zero => simp [boolTable]
    | succ k =>
      have hfalse : (boolTable [] target).getD (k + 1) false = false := by
        simp only [boolTable, List.foldl_nil, List.getD_cons_succ]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
      rw [hfalse]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨s, hs, hsum⟩
      obtain rfl := List.sublist_nil.mp hs
      simp at hsum
  | append_singleton rest a ih =>
    have hstep : (boolTable (rest ++ [a]) target).getD j false =
        ((boolTable rest target).getD j false ||
          (decide (a ≤ j) && (boolTable rest target).getD (j - a) false)) := by
      simp only [boolTable, List.foldl_append, List.foldl_cons, List.foldl_nil, boolStep]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    rw [hstep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih j hj]
    constructor
    · rintro (⟨s, hs, hsum⟩ | ⟨haj, hprev⟩)
      · exact ⟨s, hs.trans (List.sublist_append_left rest [a]), hsum⟩
      · obtain ⟨s, hs, hsum⟩ := (ih (j - a) (by omega)).mp hprev
        exact ⟨s ++ [a], hs.append (List.Sublist.refl [a]), by simp [hsum]; omega⟩
    · rintro ⟨s, hs, hsum⟩
      obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := List.sublist_append_iff.mp hs
      rcases List.sublist_singleton.mp hs₂ with rfl | rfl
      · exact Or.inl ⟨s₁, hs₁, by simpa using hsum⟩
      · simp only [List.sum_append, List.sum_singleton] at hsum
        exact Or.inr ⟨by omega, (ih (j - a) (by omega)).mpr ⟨s₁, hs₁, by omega⟩⟩

/-- Clamping every candidate weight `a` to `min a (target + 1)` does not change whether some
subsequence sums to `target`. -/
private theorem exists_sublist_map_min_iff (xs : List ℕ) (target : ℕ) :
    (∃ s, s <+ (xs.map fun a => min a (target + 1)) ∧ s.sum = target) ↔
      ∃ s, s <+ xs ∧ s.sum = target := by
  constructor
  · rintro ⟨_, hs, hsum⟩
    obtain ⟨s, hs', rfl⟩ := List.sublist_map_iff.mp hs
    have hsmall : ∀ a ∈ s, min a (target + 1) = a := fun a ha => by
      have hle : min a (target + 1) ≤ target :=
        (List.single_le_sum (fun _ _ => Nat.zero_le _) (min a (target + 1))
          (List.mem_map_of_mem (f := fun b => min b (target + 1)) ha)).trans_eq hsum
      omega
    exact ⟨s, hs', by rwa [List.map_congr_left hsmall, List.map_id'] at hsum⟩
  · rintro ⟨s, hs, hsum⟩
    have hsmall : ∀ a ∈ s, min a (target + 1) = a := fun a ha => by
      have hle : a ≤ target :=
        (List.single_le_sum (fun _ _ => Nat.zero_le _) a ha).trans_eq hsum
      omega
    refine ⟨s.map fun a => min a (target + 1), hs.map _, ?_⟩
    rwa [List.map_congr_left hsmall, List.map_id']

/-- **Correctness of `targetUnaryDecider`**: clamping candidate weights to `target + 1` and running
the Boolean dynamic program decides `SubsetSum`. -/
theorem targetUnaryDecider_eq_true_iff (x : SubsetSumInstance) :
    targetUnaryDecider x = true ↔ x ∈ SubsetSum := by
  rw [targetUnaryDecider, boolTable_getD_iff _ x.target x.target le_rfl,
    exists_sublist_map_min_iff, mem_SubsetSum_iff_sublist]

private theorem computableInPolyTime_boolStep :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => boolStep p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encBits) encUnary) encBits := by
  let encStep := encProd (encProd encUnary encBits) encUnary
  let encItem := encProd encStep encUnary
  have hlist : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ =>
        (List.range (p.1.1 + 1)).map fun j =>
          p.1.2.getD j false || (decide (p.2 ≤ j) && p.1.2.getD (j - p.2) false))
      encStep (encList encBool) := by
    refine mapWith (encP := encStep) (encA := encUnary) (encB := encBool)
      (par := id) (list := fun p => List.range (p.1.1 + 1))
      (f := fun q =>
        let ((_, dp), a) := q.1
        dp.getD q.2 false || (decide (a ≤ q.2) && dp.getD (q.2 - a) false))
      ?_ id' (by fun_prop)
    have hdp : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ =>
        let ((_, dp), _) := q.1; dp) encItem encBits := by fun_prop
    have hj : ComputableInPolyTime Prod.snd encItem encUnary := by fun_prop
    have ha : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ =>
        let (_, a) := q.1; a) encItem encUnary := by fun_prop
    have h1 := bitsGetDWithInput hdp hj false
    have h2 := unary_le' ha hj
    have h3 := bitsGetDWithInput hdp (unary_sub' hj ha) false
    fun_prop
  exact (bits_encList_polyTime encBool).2.comp hlist

/-- `boolTable` is computable in polynomial time when the candidate numbers and target are encoded
in unary. -/
@[fun_prop]
theorem computableInPolyTime_boolTable :
    ComputableInPolyTime (fun p : List ℕ × ℕ => boolTable p.1 p.2)
      (encProd (encList encUnary) encUnary) encBits := by
  have hpar : ComputableInPolyTime Prod.snd (encProd (encList encUnary) encUnary) encUnary := by
    fun_prop
  have hlist : ComputableInPolyTime Prod.fst
      (encProd (encList encUnary) encUnary) (encList encUnary) := by fun_prop
  have hinit : ComputableInPolyTime (fun p : List ℕ × ℕ => true :: List.replicate p.2 false)
      (encProd (encList encUnary) encUnary) encBits :=
    bitsCons (const true) ((bitsReplicate false).comp hpar)
  refine foldlWith (encA := encUnary) (encL := encList encUnary) (encB := encBits)
    (encP := encUnary) hpar hlist hinit computableInPolyTime_boolStep (B := fun p => p.2 + 1) ?_ ?_
  · refine PolyBounded.of_forall_le 1 1 fun p => ?_
    have hlen := length_le_encProd_right (encList encUnary) encUnary p
    simp only [encUnary_apply, List.length_replicate, pow_one, Nat.one_mul] at hlen ⊢
    omega
  · intro p i _
    simp only [encBits_apply]
    have hlen := boolTable_length (p.1.take i) p.2
    unfold boolTable at hlen
    omega

/-- `targetUnaryDecider` runs in polynomial time with binary candidate numbers and unary target. -/
@[fun_prop]
theorem computableInPolyTime_targetUnaryDecider :
    ComputableInPolyTime targetUnaryDecider encSubsetSumTargetUnary encBool := by
  have ht : ComputableInPolyTime SubsetSumInstance.target encSubsetSumTargetUnary encUnary := by
    fun_prop
  have hclamp : ComputableInPolyTime
      (fun x : SubsetSumInstance => x.numbers.map fun a => min a (x.target + 1))
      encSubsetSumTargetUnary (encList encUnary) :=
    (mapWith (encP := encUnary) (encA := encNat) (encB := encUnary)
      (par := fun x : SubsetSumInstance => x.target + 1) (list := SubsetSumInstance.numbers)
      (f := fun q => min q.1 q.2)
      (binary_min_unary' (fst encUnary encNat) (snd encUnary encNat))
      (unary_add' ht (const 1)) (by fun_prop)).of_enc_eq fun x =>
      congrArg (encList encUnary) (by simp [Nat.min_comm])
  exact bitsGetDWithInput (computableInPolyTime_boolTable.comp (hclamp.prod ht)) ht false

/-- **Subset sum with unary target is in `P`**: `SubsetSum` is decidable in polynomial time when
the target is encoded in unary, even with candidate numbers in binary [Garey and Johnson,
Section 4.2][GareyJohnson1979], [Kleinberg and Tardos, Section 6.4][KleinbergTardos2006]. -/
theorem targetUnary_mem_P : SubsetSum ∈ P encSubsetSumTargetUnary :=
  ⟨targetUnaryDecider, computableInPolyTime_targetUnaryDecider,
    fun x => (targetUnaryDecider_eq_true_iff x).symm⟩

/-- **Subset sum with unary candidate numbers is in `P`**: `SubsetSum` is decidable in polynomial
time when the candidate numbers are encoded in unary, even with the target in binary [Garey and
Johnson, Section 4.2 and Appendix A3.2, Problem SP13][GareyJohnson1979]. -/
theorem numbersUnary_mem_P : SubsetSum ∈ P encSubsetSumNumbersUnary := by
  let reduce : SubsetSumInstance → SubsetSumInstance := fun x =>
    if x.target ≤ x.numbers.sum then ⟨x.numbers, min x.numbers.sum x.target⟩ else ⟨[], 1⟩
  refine PolyTimeReducible.mem_P ⟨reduce, ?_, fun x => ?_⟩ targetUnary_mem_P
  · have hnums_u : ComputableInPolyTime SubsetSumInstance.numbers
        encSubsetSumNumbersUnary (encList encUnary) := by fun_prop
    have hnums_b : ComputableInPolyTime SubsetSumInstance.numbers
        encSubsetSumNumbersUnary (encList encNat) :=
      ((map unary_to_binary).comp hnums_u).of_enc_eq fun x =>
        congrArg (encList encNat) (by simp)
    have ht_b : ComputableInPolyTime SubsetSumInstance.target
        encSubsetSumNumbersUnary encNat := by fun_prop
    have hsum_u : ComputableInPolyTime (fun x : SubsetSumInstance => x.numbers.sum)
        encSubsetSumNumbersUnary encUnary := unary_sum.comp hnums_u
    have hcond : ComputableInPolyTime
        (fun x : SubsetSumInstance => decide (x.target ≤ x.numbers.sum))
        encSubsetSumNumbersUnary encBool := binary_le' ht_b (unary_to_binary.comp hsum_u)
    have hthen : ComputableInPolyTime
        (fun x : SubsetSumInstance =>
          SubsetSumInstance.mk x.numbers (min x.numbers.sum x.target))
        encSubsetSumNumbersUnary encSubsetSumTargetUnary :=
      encSubsetSumTargetUnary_mk_polyTime hnums_b (binary_min_unary' hsum_u ht_b)
    exact (ComputableInPolyTime.ite hcond hthen (const ⟨[], 1⟩)).of_enc_eq fun x =>
      congrArg encSubsetSumTargetUnary (by simp [reduce])
  · dsimp only [reduce]
    split_ifs with hle
    · rw [Nat.min_eq_right hle]
    · simp only [mem_SubsetSum_iff_sublist, List.sublist_nil]
      constructor
      · rintro ⟨s, hs, hsum⟩
        obtain ⟨r, hr⟩ := hs.exists_perm_append
        have hperm := hr.sum_eq
        simp only [List.sum_append] at hperm
        omega
      · rintro ⟨_, rfl, hsum⟩
        simp at hsum

/-- **Unary subset sum is in `P`**: `SubsetSum` is decidable in polynomial time when both candidate
numbers and target are encoded in unary [Garey and Johnson, Section 4.2][GareyJohnson1979]. -/
theorem unary_mem_P : SubsetSum ∈ P encSubsetSumUnary := by
  refine PolyTimeReducible.mem_P ⟨id, ?_, fun _ => Iff.rfl⟩ targetUnary_mem_P
  have hnums_u : ComputableInPolyTime SubsetSumInstance.numbers
      encSubsetSumUnary (encList encUnary) := by fun_prop
  have hnums_b : ComputableInPolyTime SubsetSumInstance.numbers
      encSubsetSumUnary (encList encNat) :=
    ((map unary_to_binary).comp hnums_u).of_enc_eq fun x =>
      congrArg (encList encNat) (by simp)
  exact encSubsetSumTargetUnary_mk_polyTime hnums_b (by fun_prop)

end SubsetSum

namespace Partition

/-- **Unary partition is in `P`**: `Partition` is solvable in pseudo-polynomial time, so with its
input list encoded in unary it belongs to `P` [Garey and Johnson, Section 4.2 and Appendix A3.2,
Problem SP12][GareyJohnson1979]. -/
theorem unary_mem_P : Partition ∈ P (encList encUnary) := by
  refine PolyTimeReducible.mem_P ⟨fun l => ⟨l.map (2 * ·), l.sum⟩, ?_, fun l => ?_⟩
    SubsetSum.targetUnary_mem_P
  · have hdouble : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encNat :=
      unary_to_binary.comp ((unary_add' id' id').of_enc_eq fun n =>
        congrArg encUnary (by omega))
    exact encSubsetSumTargetUnary_mk_polyTime (map hdouble) unary_sum
  · simp only [mem_Partition_iff_sublist, mem_SubsetSum_iff_sublist]
    have hmap : ∀ s : List ℕ, (s.map (2 * ·)).sum = 2 * s.sum := fun s => by
      simpa using List.sum_map_mul_left s id 2
    constructor
    · rintro ⟨s, hs, hsum⟩
      exact ⟨s.map (2 * ·), hs.map _, (hmap s).trans hsum⟩
    · rintro ⟨_, hs, hsum⟩
      obtain ⟨s, hs', rfl⟩ := List.sublist_map_iff.mp hs
      exact ⟨s, hs', (hmap s).symm.trans hsum⟩

end Partition

end Cslib.Complexity
