/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.HittingSet
public import CslibFrontier.Computability.Complexity.Problems.Knapsack
public import CslibFrontier.Computability.Complexity.Problems.MaxCut
public import CslibFrontier.Computability.Complexity.Problems.SAT.Paddable
public import CslibFrontier.Computability.Complexity.Problems.ThreeExactCover
import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.NatPadding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum -- shake: keep
import CslibFrontier.Tactic.PolyTime

/-!
# Paddability of the `NP`-complete number and set problems

Each padding records a positive number `n` in an instance by new items that do not affect whether it
has a solution, and leaves the target, capacity or budget unchanged:

| Problem | New item | Effect |
| --- | --- | --- |
| `SubsetSum` | the number `target + n` | too large for a solution |
| `Partition` | the number `sum + n`, twice | the two copies lie on different sides |
| `Knapsack` | weight `n`, value `0` | can be left out |
| `MaxCut` | a loop at `n` of weight `0` | never crosses a cut |
| `HittingSet` | a ground element in none of the sets | can be left out |
| `ThreeExactCover` | a set disjoint from the others | belongs to every exact cover |

In the last two rows the new elements exceed the sum of the elements of the given sets, so they lie
in none of them. There, and for `SubsetSum` and `Partition`, `n` is read back by subtracting the sum
or the target.

With the Berman–Hartmanis theorem for paddable languages
(`Cslib.Complexity.NPComplete.polyTimeIsomorphic_SAT_iff_paddable`), each of these `NP`-complete
problems is polynomial-time isomorphic to `SAT`, and hence to every other one.

## Source and adaptations

The isomorphism theorem is [Berman and Hartmanis][BermanHartmanis1975], §III, Theorem 1 combined
with Lemmas 3 and 5. The padding constructions are chosen for the instance types of this library and
are not taken from the report.

## Main results

* Paddability: `Cslib.Complexity.SubsetSum_paddable`, `Cslib.Complexity.Partition_paddable`,
  `Cslib.Complexity.Knapsack_paddable`, `Cslib.Complexity.MaxCut_paddable`,
  `Cslib.Complexity.HittingSet_paddable`, `Cslib.Complexity.ThreeExactCover_paddable`.
* Isomorphism with `SAT`: `Cslib.Complexity.polyTimeIsomorphic_SAT_SubsetSum`,
  `Cslib.Complexity.polyTimeIsomorphic_SAT_Partition`,
  `Cslib.Complexity.polyTimeIsomorphic_SAT_Knapsack`,
  `Cslib.Complexity.polyTimeIsomorphic_SAT_MaxCut`,
  `Cslib.Complexity.polyTimeIsomorphic_SAT_HittingSet`,
  `Cslib.Complexity.polyTimeIsomorphic_SAT_ThreeExactCover`.

## References

* [L. Berman, J. Hartmanis, *On isomorphisms and density of NP and other complete
  sets*][BermanHartmanis1975], Cornell TR75-260 (1975), §III, Theorem 1 and Lemmas 3 and 5
* [L. Berman, J. Hartmanis, *On isomorphisms and density of NP and other complete
  sets*][BermanHartmanis1977], journal version (numbering not checked)
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-! ### Number problems -/

namespace SubsetSum

/-- Record `n` in a subset-sum instance: prepend the number `x.target + n`, which for `0 < n` is
too large for a solution. -/
@[expose] def pad (x : SubsetSumInstance) (n : ℕ) : SubsetSumInstance :=
  ⟨(x.target + n) :: x.numbers, x.target⟩

/-- Read back the number recorded by `SubsetSum.pad`. -/
@[expose] def unpad (x : SubsetSumInstance) : ℕ := x.numbers.headD 0 - x.target

theorem unpad_pad (x : SubsetSumInstance) (n : ℕ) : unpad (pad x n) = n :=
  Nat.add_sub_cancel_left _ _

/-- Padding preserves `SubsetSum`: no solution uses the new number. -/
theorem pad_mem_iff {x : SubsetSumInstance} {n : ℕ} (hn : 0 < n) :
    pad x n ∈ SubsetSum ↔ x ∈ SubsetSum := by
  simp only [mem_SubsetSum_iff_sublist, pad]
  refine exists_congr fun s => and_congr_left fun hs => ?_
  rw [List.sublist_cons_iff, or_iff_left]
  rintro ⟨r, rfl, -⟩
  rw [List.sum_cons] at hs
  lia

end SubsetSum

/-- `SubsetSum` is paddable. -/
theorem SubsetSum_paddable : Paddable encSubsetSum SubsetSum :=
  .of_nat (pad := SubsetSum.pad) (unpad := SubsetSum.unpad) (by unfold SubsetSum.pad; fun_prop)
    (by unfold SubsetSum.unpad; fun_prop) (fun x n _ => SubsetSum.unpad_pad x n)
    fun _ _ => SubsetSum.pad_mem_iff

namespace Partition

/-- Record `n` in a partition instance: prepend the number `l.sum + n` twice. For `0 < n` the two
copies must lie on different sides of an equal split. -/
@[expose] def pad (l : List ℕ) (n : ℕ) : List ℕ := (l.sum + n) :: (l.sum + n) :: l

/-- Read back the number recorded by `Partition.pad`. -/
@[expose] def unpad (l : List ℕ) : ℕ := l.headD 0 - l.tail.tail.sum

theorem unpad_pad (l : List ℕ) (n : ℕ) : unpad (pad l n) = n := Nat.add_sub_cancel_left _ _

/-- Padding preserves `Partition`: an equal split separates the two new numbers. -/
theorem pad_mem_iff {l : List ℕ} {n : ℕ} (hn : 0 < n) : pad l n ∈ Partition ↔ l ∈ Partition := by
  simp only [mem_Partition_iff_sublist, pad, List.sum_cons]
  constructor
  · rintro ⟨s, hs, hsum⟩
    rcases List.sublist_cons_iff.1 hs with hs | ⟨r, rfl, hr⟩
    · rcases List.sublist_cons_iff.1 hs with hs | ⟨r, rfl, hr⟩
      · have := hs.sum_le_sum fun _ _ => Nat.zero_le _
        lia
      · exact ⟨r, hr, by rw [List.sum_cons] at hsum; lia⟩
    · rcases List.sublist_cons_iff.1 hr with hr | ⟨r, rfl, hr⟩
      · exact ⟨r, hr, by rw [List.sum_cons] at hsum; lia⟩
      · simp only [List.sum_cons] at hsum
        lia
  · rintro ⟨s, hs, hsum⟩
    exact ⟨(l.sum + n) :: s, (hs.cons _).cons_cons _, by rw [List.sum_cons]; lia⟩

end Partition

/-- `Partition` is paddable. -/
theorem Partition_paddable : Paddable (encList encNat) Partition :=
  .of_nat (pad := Partition.pad) (unpad := Partition.unpad) (by unfold Partition.pad; fun_prop)
    (by unfold Partition.unpad; fun_prop) (fun l n _ => Partition.unpad_pad l n)
    fun _ _ => Partition.pad_mem_iff

namespace Knapsack

/-- Record `n` in a knapsack instance: prepend an item of weight `n` and value `0`. -/
@[expose] def pad (x : KnapsackInstance) (n : ℕ) : KnapsackInstance :=
  ⟨⟨n, 0⟩ :: x.items, x.capacity, x.goal⟩

/-- Read back the number recorded by `Knapsack.pad`. -/
@[expose] def unpad (x : KnapsackInstance) : ℕ := (x.items.headD ⟨0, 0⟩).weight

theorem unpad_pad (x : KnapsackInstance) (n : ℕ) : unpad (pad x n) = n := rfl

/-- Padding preserves `Knapsack`: a solution can leave out the worthless item. -/
theorem pad_mem_iff (x : KnapsackInstance) (n : ℕ) : pad x n ∈ Knapsack ↔ x ∈ Knapsack := by
  simp only [mem_Knapsack_iff_sublist, pad]
  constructor
  · rintro ⟨s, hs, hcap, hgoal⟩
    rcases List.sublist_cons_iff.1 hs with hs | ⟨r, rfl, hr⟩
    · exact ⟨s, hs, hcap, hgoal⟩
    · simp only [List.map_cons, List.sum_cons] at hcap hgoal
      exact ⟨r, hr, by lia, by lia⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs.cons _, h⟩

end Knapsack

/-- `Knapsack` is paddable. -/
theorem Knapsack_paddable : Paddable encKnapsack Knapsack :=
  .of_nat (pad := Knapsack.pad) (unpad := Knapsack.unpad) (by unfold Knapsack.pad; fun_prop)
    (by unfold Knapsack.unpad; fun_prop) (fun x n _ => Knapsack.unpad_pad x n)
    fun x n _ => Knapsack.pad_mem_iff x n

namespace MaxCut

/-- Record `n` in a weighted graph: prepend a loop of weight `0` at the vertex `n`. -/
@[expose] def pad (x : MaxCutInstance) (n : ℕ) : MaxCutInstance :=
  ⟨⟨n, n, 0⟩ :: x.edges, x.bound⟩

/-- Read back the number recorded by `MaxCut.pad`. -/
@[expose] def unpad (x : MaxCutInstance) : ℕ := (x.edges.headD ⟨0, 0, 0⟩).u

theorem unpad_pad (x : MaxCutInstance) (n : ℕ) : unpad (pad x n) = n := rfl

/-- Padding preserves the weight of every cut: a loop never crosses. -/
theorem cutWeight_pad (x : MaxCutInstance) (n : ℕ) (side : ℕ → Bool) :
    cutWeight (pad x n).edges side = cutWeight x.edges side := by
  simp [cutWeight, crosses, pad]

end MaxCut

/-- `MaxCut` is paddable. -/
theorem MaxCut_paddable : Paddable encMaxCut MaxCut :=
  .of_nat (pad := MaxCut.pad) (unpad := MaxCut.unpad) (by unfold MaxCut.pad; fun_prop)
    (by unfold MaxCut.unpad; fun_prop) (fun x n _ => MaxCut.unpad_pad x n)
    fun x n _ => exists_congr fun S => by rw [MaxCut.cutWeight_pad]; rfl

/-! ### Set problems -/

namespace HittingSet

/-- Record `n` in a hitting-set instance: prepend the ground element
`x.system.sets.flatten.sum + n`, which for `0 < n` lies in none of the sets to hit. -/
@[expose] def pad (x : HittingSetInstance) (n : ℕ) : HittingSetInstance :=
  ⟨⟨(x.system.sets.flatten.sum + n) :: x.system.ground, x.system.sets⟩, x.k⟩

/-- Read back the number recorded by `HittingSet.pad`. -/
@[expose] def unpad (x : HittingSetInstance) : ℕ :=
  x.system.ground.headD 0 - x.system.sets.flatten.sum

theorem unpad_pad (x : HittingSetInstance) (n : ℕ) : unpad (pad x n) = n :=
  Nat.add_sub_cancel_left _ _

/-- Padding preserves `HittingSet`: a hitting set can leave out the new element. -/
theorem pad_mem_iff {x : HittingSetInstance} {n : ℕ} (hn : 0 < n) :
    pad x n ∈ HittingSet ↔ x ∈ HittingSet := by
  simp only [mem_HittingSet_iff, pad, List.mem_cons]
  constructor
  · rintro ⟨H, hH, hcard, hhit⟩
    refine ⟨H.erase (x.system.sets.flatten.sum + n), fun u hu => ?_,
      (Finset.card_erase_le).trans hcard, fun S hS => ?_⟩
    · obtain ⟨hne, hu⟩ := Finset.mem_erase.1 hu
      exact (hH u hu).resolve_left hne
    · obtain ⟨u, hu, huS⟩ := hhit S hS
      refine ⟨u, Finset.mem_erase.2 ⟨?_, hu⟩, huS⟩
      rintro rfl
      exact notMem_of_sum_lt (by lia) (List.mem_flatten_of_mem hS huS)
  · rintro ⟨H, hH, h⟩
    exact ⟨H, fun u hu => .inr (hH u hu), h⟩

end HittingSet

/-- `HittingSet` is paddable. -/
theorem HittingSet_paddable : Paddable encHittingSet HittingSet :=
  .of_nat (pad := HittingSet.pad) (unpad := HittingSet.unpad) (by unfold HittingSet.pad; fun_prop)
    (by unfold HittingSet.unpad; fun_prop) (fun x n _ => HittingSet.unpad_pad x n)
    fun _ _ => HittingSet.pad_mem_iff

namespace ThreeExactCover

/-- The set `{m, m + 1, m + 2}` with `m = C.flatten.sum + n`, which for `0 < n` is disjoint from
every set of `C`. -/
@[expose] def padSet (C : List (List ℕ)) (n : ℕ) : List ℕ :=
  [C.flatten.sum + n, C.flatten.sum + n + 1, C.flatten.sum + n + 2]

/-- Record `n` in an instance of exact cover by 3-sets: prepend a set disjoint from the others,
which every exact cover must contain. -/
@[expose] def pad (C : List (List ℕ)) (n : ℕ) : List (List ℕ) := padSet C n :: C

/-- Read back the number recorded by `ThreeExactCover.pad`. -/
@[expose] def unpad (C : List (List ℕ)) : ℕ := (C.headD []).headD 0 - C.tail.flatten.sum

theorem unpad_pad (C : List (List ℕ)) (n : ℕ) : unpad (pad C n) = n := Nat.add_sub_cancel_left _ _

/-- The new set is disjoint from the others. -/
theorem notMem_flatten_of_mem_padSet {C : List (List ℕ)} {n u : ℕ} (hn : 0 < n)
    (hu : u ∈ padSet C n) : u ∉ C.flatten := by
  refine notMem_of_sum_lt ?_
  simp only [padSet, List.mem_cons, List.not_mem_nil, or_false] at hu
  lia

/-- Padding preserves `ThreeExactCover`: exact covers of the padded instance are those of `C` with
the new set added. -/
theorem pad_mem_iff {C : List (List ℕ)} {n : ℕ} (hn : 0 < n) :
    pad C n ∈ ThreeExactCover ↔ C ∈ ThreeExactCover := by
  refine and_congr ?_ ⟨?_, ?_⟩
  · rw [pad, List.forall_mem_cons, and_iff_right]
    simp [padSet]
  · rintro ⟨D, hDC, hD⟩
    refine ⟨D.erase (padSet C n), fun S hS => ?_, fun u hu => ?_⟩
    · obtain ⟨hne, hS⟩ := Finset.mem_erase.1 hS
      exact (List.mem_cons.1 (hDC S hS)).resolve_left hne
    · rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
      · exact hD u (List.mem_append_right _ hu)
      · exact fun h => notMem_flatten_of_mem_padSet hn (Finset.mem_filter.1 h).2 hu
  · rintro ⟨D, hDC, hD⟩
    refine ⟨insert (padSet C n) D, fun S hS => ?_, fun u hu => ?_⟩
    · exact List.mem_cons.2 ((Finset.mem_insert.1 hS).imp id (hDC S))
    · rw [Finset.filter_insert]
      split_ifs with hu'
      · rw [Finset.filter_eq_empty_iff.2 fun S hS huS => notMem_flatten_of_mem_padSet hn hu'
          (List.mem_flatten_of_mem (hDC S hS) huS)]
        rfl
      · exact hD u ((List.mem_append.1 hu).resolve_left hu')

end ThreeExactCover

/-- `ThreeExactCover` is paddable. -/
theorem ThreeExactCover_paddable : Paddable encNatSetList ThreeExactCover :=
  .of_nat (pad := ThreeExactCover.pad) (unpad := ThreeExactCover.unpad)
    (by unfold ThreeExactCover.pad ThreeExactCover.padSet; fun_prop)
    (by unfold ThreeExactCover.unpad; fun_prop) (fun C n _ => ThreeExactCover.unpad_pad C n)
    fun _ _ => ThreeExactCover.pad_mem_iff

/-! ### Isomorphisms with `SAT`

Each combines paddability with `NP`-completeness by the Berman–Hartmanis theorem
([Berman and Hartmanis][BermanHartmanis1975], §III, Theorem 1 combined with Lemmas 3 and 5). -/

/-- `SAT` and `SubsetSum` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_SubsetSum : PolyTimeIsomorphic encCNF encSubsetSum SAT SubsetSum :=
  ((SubsetSum_npComplete.polyTimeIsomorphic_SAT_iff_paddable
    ((Decoder.pair (.list .nat) .nat).map (fun p => ⟨p.1, p.2⟩)
      (fun x => (x.numbers, x.target)) (fun _ => rfl) fun _ => rfl)).2 SubsetSum_paddable).symm

/-- `SAT` and `Partition` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_Partition :
    PolyTimeIsomorphic encCNF (encList encNat) SAT Partition :=
  ((Partition_npComplete.polyTimeIsomorphic_SAT_iff_paddable
    (.list .nat)).2 Partition_paddable).symm

/-- The total decoder of `Knapsack.encItem`. -/
private def itemDecoder : Decoder Knapsack.encItem :=
  (Decoder.pair .nat .nat).map (fun p => ⟨p.1, p.2⟩) (fun i => (i.weight, i.value))
    (fun _ => rfl) fun _ => rfl

/-- `SAT` and `Knapsack` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_Knapsack : PolyTimeIsomorphic encCNF encKnapsack SAT Knapsack :=
  ((Knapsack_npComplete.polyTimeIsomorphic_SAT_iff_paddable
    ((Decoder.pair (.list itemDecoder) (.pair .nat .nat)).map (fun p => ⟨p.1, p.2.1, p.2.2⟩)
      (fun x => (x.items, x.capacity, x.goal)) (fun _ => rfl) fun _ => rfl)).2
    Knapsack_paddable).symm

/-- The total decoder of `MaxCut.encWeightedEdge`. -/
private def weightedEdgeDecoder : Decoder MaxCut.encWeightedEdge :=
  (Decoder.pair .nat (.pair .nat .nat)).map (fun p => ⟨p.1, p.2.1, p.2.2⟩)
    (fun e => (e.u, e.v, e.weight)) (fun _ => rfl) fun _ => rfl

/-- `SAT` and `MaxCut` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_MaxCut : PolyTimeIsomorphic encCNF encMaxCut SAT MaxCut :=
  ((MaxCut_npComplete.polyTimeIsomorphic_SAT_iff_paddable
    ((Decoder.pair (.list weightedEdgeDecoder) .nat).map (fun p => ⟨p.1, p.2⟩)
      (fun x => (x.edges, x.bound)) (fun _ => rfl) fun _ => rfl)).2 MaxCut_paddable).symm

/-- `SAT` and `HittingSet` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_HittingSet :
    PolyTimeIsomorphic encCNF encHittingSet SAT HittingSet :=
  ((HittingSet_npComplete.polyTimeIsomorphic_SAT_iff_paddable
    ((Decoder.pair (.pair (.list .nat) (.list (.list .nat))) .nat).map
      (fun p => ⟨⟨p.1.1, p.1.2⟩, p.2⟩) (fun x => ((x.system.ground, x.system.sets), x.k))
      (fun _ => rfl) fun _ => rfl)).2 HittingSet_paddable).symm

/-- `SAT` and `ThreeExactCover` are polynomial-time isomorphic. -/
theorem polyTimeIsomorphic_SAT_ThreeExactCover :
    PolyTimeIsomorphic encCNF encNatSetList SAT ThreeExactCover :=
  ((ThreeExactCover_npComplete.polyTimeIsomorphic_SAT_iff_paddable
    (.list (.list .nat))).2 ThreeExactCover_paddable).symm

end Cslib.Complexity
