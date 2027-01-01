/-
Copyright (c) 2027 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SetCover.IncidenceDual
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Set Cover is NP-complete

`SetCover` (`Cslib.Complexity.SetCover`) asks whether at most `budget` of the listed sets cover
every element of a ground list. It is Problem SP5 (`MINIMUM COVER`) of
[Garey and Johnson][GareyJohnson1979]. Karp's `SET COVERING` [Karp1972] has no separate ground
list: it asks for at most `k` members of a family `{Sⱼ}` whose union is `⋃ Sⱼ`. These are the
instances whose ground list consists of exactly the elements of the listed sets
(`Cslib.Complexity.SetSystem.GroundIsUnion`).

Membership in `NP` is `Cslib.Complexity.SetCover_mem_NP`. Hardness composes `HittingSet_npHard`
with the incidence dual `Cslib.Complexity.HittingSet.toSetCover`, whose elements to cover are the
positions of the listed subsets. Its candidate sets contain only such positions, so its ground
list is the union of its sets as soon as every position lies in some candidate set. Otherwise the
dual has no cover, and `Cslib.Complexity.HittingSet.toUnionSetCover` replaces it by a fixed
instance of Karp's form without a cover. This proves Karp's theorem for his form of the problem.

## Main definitions

* `Cslib.Complexity.SetSystem.GroundIsUnion`, `Cslib.Complexity.SetSystem.groundIsUnionBool`:
  the ground list consists of exactly the elements of the listed sets.
* `Cslib.Complexity.HittingSet.toUnionSetCover`: the reduction to instances of Karp's form.

## Main results

* `Cslib.Complexity.polyTimeReducible_HittingSet_SetCover`, `Cslib.Complexity.SetCover_npHard`,
  `Cslib.Complexity.SetCover_npComplete`: Set Cover is `NP`-complete.
* `Cslib.Complexity.SetCover_inter_groundIsUnion_npComplete`: Set Cover is `NP`-complete on the
  instances of Karp's form.

## References

* [R. M. Karp, *Reducibility among Combinatorial Problems*][Karp1972]
* [M. R. Garey and D. S. Johnson, *Computers and Intractability*][GareyJohnson1979], Problem SP5.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- `HittingSet` reduces to `SetCover` in polynomial time via the incidence dual
`HittingSet.toSetCover`. -/
theorem polyTimeReducible_HittingSet_SetCover :
    PolyTimeReducible encHittingSet encSetCover HittingSet SetCover :=
  ⟨HittingSet.toSetCover, HittingSet.computableInPolyTime_toSetCover,
    fun x => (HittingSet.toSetCover_mem_iff x).symm⟩

/-- `SetCover` is `NP`-hard. -/
theorem SetCover_npHard : NPHard encSetCover SetCover :=
  HittingSet_npHard.trans polyTimeReducible_HittingSet_SetCover

/-- **`SetCover` is `NP`-complete** [Garey and Johnson, Problem SP5][GareyJohnson1979], with the
budget in binary. -/
theorem SetCover_npComplete : NPComplete encSetCover SetCover :=
  ⟨SetCover_mem_NP, SetCover_npHard⟩

namespace SetSystem

/-- The ground list consists of exactly the elements of the listed sets, as in Karp's
`SET COVERING`, where a cover must cover the union of the family [Karp1972]. -/
@[expose] def GroundIsUnion (S : SetSystem) : Prop :=
  ∀ u, u ∈ S.ground ↔ ∃ A ∈ S.sets, u ∈ A

/-- Boolean test for `GroundIsUnion`: every ground element lies in a listed set, and every
element of a listed set is in the ground list. -/
@[expose] def groundIsUnionBool (S : SetSystem) : Bool :=
  S.coverableBool && S.sets.all fun A => A.all fun u => decide (u ∈ S.ground)

theorem groundIsUnionBool_eq_true_iff (S : SetSystem) :
    S.groundIsUnionBool = true ↔ S.GroundIsUnion := by
  simp only [groundIsUnionBool, coverableBool, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, GroundIsUnion]
  exact ⟨fun h u => ⟨h.1 u, fun ⟨A, hA, hu⟩ => h.2 A hA u hu⟩,
    fun h => ⟨fun u hu => (h u).1 hu, fun A hA u hu => (h u).2 ⟨A, hA, hu⟩⟩⟩

@[fun_prop] theorem computableInPolyTime_groundIsUnionBool :
    ComputableInPolyTime groundIsUnionBool encSetSystem encBool := by
  fun_prop [groundIsUnionBool]

end SetSystem

/-- The instances of Karp's form are decidable in polynomial time. -/
theorem setOf_groundIsUnion_mem_P :
    {x : SetCoverInstance | x.system.GroundIsUnion} ∈ P encSetCover :=
  ⟨fun x => x.system.groundIsUnionBool, by fun_prop,
    fun x => (x.system.groundIsUnionBool_eq_true_iff).symm⟩

namespace HittingSet

/-- The candidate sets of the incidence dual contain only positions of the listed subsets, its
ground list. -/
theorem mem_ground_toSetCover {x : HittingSetInstance} {A : List ℕ}
    (hA : A ∈ (toSetCover x).system.sets) {j : ℕ} (hj : j ∈ A) :
    j ∈ (toSetCover x).system.ground := by
  simp only [toSetCover, SetSystem.incidenceDual, List.mem_map] at hA ⊢
  obtain ⟨v, -, rfl⟩ := hA
  exact List.mem_of_mem_filter hj

/-- **The reduction to Karp's form**: the incidence dual `toSetCover x` when every element to
cover lies in a candidate set, and otherwise the instance with ground list `[0]`, the single set
`[0]` and budget `0`, which has no cover. -/
@[expose] def toUnionSetCover (x : HittingSetInstance) : SetCoverInstance :=
  if (toSetCover x).system.coverableBool then toSetCover x else ⟨⟨[0], [[0]]⟩, 0⟩

/-- The reduction `toUnionSetCover` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_toUnionSetCover :
    ComputableInPolyTime toUnionSetCover encHittingSet encSetCover := by
  fun_prop [toUnionSetCover]

/-- The reduction `toUnionSetCover` produces only instances of Karp's form. -/
theorem groundIsUnion_toUnionSetCover (x : HittingSetInstance) :
    (toUnionSetCover x).system.GroundIsUnion := by
  unfold toUnionSetCover
  split_ifs with h
  · intro u
    refine ⟨fun hu => ?_, fun ⟨A, hA, hu⟩ => mem_ground_toSetCover hA hu⟩
    obtain ⟨C, hC⟩ := (SetSystem.coverableBool_eq_true_iff _).1 h
    obtain ⟨i, -, hui⟩ := hC u hu
    exact ⟨_, List.getElem_mem i.isLt, hui⟩
  · intro u
    simp

/-- `toUnionSetCover` preserves membership: `x` has a hitting set within budget exactly when its
image has a cover within budget. -/
theorem toUnionSetCover_mem_iff (x : HittingSetInstance) :
    toUnionSetCover x ∈ SetCover ↔ x ∈ HittingSet := by
  unfold toUnionSetCover
  split_ifs with h
  · exact toSetCover_mem_iff x
  · rw [← toSetCover_mem_iff x]
    refine ⟨fun ⟨C, hC, hk⟩ => ?_, fun ⟨C, hC, _⟩ => ?_⟩
    · obtain rfl : C = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hk)
      obtain ⟨i, hi, -⟩ := hC 0 (List.mem_singleton_self 0)
      exact absurd hi (Finset.notMem_empty i)
    · exact absurd ((SetSystem.coverableBool_eq_true_iff _).2 ⟨C, hC⟩) h

end HittingSet

/-- **Karp's `SET COVERING` is `NP`-complete** [Karp1972]: Set Cover remains `NP`-complete on the
instances whose ground list consists of exactly the elements of the listed sets, so that a cover
covers the union of the family. -/
theorem SetCover_inter_groundIsUnion_npComplete :
    NPComplete encSetCover (SetCover ∩ {x | x.system.GroundIsUnion}) :=
  ⟨inter_mem_NP SetCover_mem_NP (P_subset_NP setOf_groundIsUnion_mem_P),
    HittingSet_npHard.trans ⟨HittingSet.toUnionSetCover,
      HittingSet.computableInPolyTime_toUnionSetCover, fun x =>
        ⟨fun hx => ⟨(HittingSet.toUnionSetCover_mem_iff x).2 hx,
          HittingSet.groundIsUnion_toUnionSetCover x⟩,
        fun hx => (HittingSet.toUnionSetCover_mem_iff x).1 hx.1⟩⟩⟩

end Cslib.Complexity
