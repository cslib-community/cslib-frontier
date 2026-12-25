/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.Conjecture
import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.GraphProblems
import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.NumberSetProblems
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Tests for the Berman–Hartmanis isomorphism theory

* A concrete use of the polynomial-time Cantor–Schröder–Bernstein theorem: words of even length
  and words of odd length are polynomial-time isomorphic, through `true :: w` and `List.tail`.
* A positive and a negative instance of paddability: the words of even length are paddable, a
  nonempty finite language is not.
* Concrete runs of the SAT padding: the padding clause, read-back, and the preservation of
  satisfiability on a satisfiable and an unsatisfiable formula.
* Client use of the SAT-variant isomorphisms through transitivity.
* Concrete runs of the graph, number and set paddings, with the boundary cases that explain the
  undeclared vertex and the positivity of the recorded number, and client use of the resulting
  isomorphisms.
-/

open Turing.MultiTapeTM Cslib.Complexity Cslib.Logic.PL

namespace CslibFrontierTests.BermanHartmanis

/-! ### Cantor–Schröder–Bernstein on a concrete pair of languages -/

theorem computableInPolyTime_cons_true :
    ComputableInPolyTime (fun w : List Bool => true :: w) encBits encBits :=
  (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true)
    ComputableInPolyTime.id')

theorem computableInPolyTime_tail : ComputableInPolyTime List.tail encBits encBits :=
  ComputableInPolyTime.bitsTail

/-- Words of even length. -/
def EvenWords : Set (List Bool) := {w | Even w.length}

/-- Words of odd length. -/
def OddWords : Set (List Bool) := {w | Odd w.length}

/-- Prepending `true` is a length-increasing invertible one-one reduction between even-length
and odd-length words, in either direction. -/
theorem consTrue_reduces (A B : Set (List Bool))
    (h : ∀ w : List Bool, w ∈ A ↔ (true :: w) ∈ B) :
    PolyTimeInvertibleLengthIncreasingOneOneReducible encBits encBits A B :=
  ⟨fun w => true :: w, ⟨List.tail, computableInPolyTime_cons_true, computableInPolyTime_tail,
    fun _ => rfl, fun w => by simp only [encBits_apply, List.length_cons, Nat.lt_add_one]⟩, h⟩

/-- Even-length and odd-length words are polynomial-time isomorphic, by the polynomial-time
Cantor–Schröder–Bernstein theorem: neither `true :: ·` is onto, but the chain construction still
produces a bijection. -/
theorem polyTimeIsomorphic_even_odd : PolyTimeIsomorphic encBits encBits EvenWords OddWords :=
  (consTrue_reduces _ _ fun w => by
      simp only [EvenWords, OddWords, Set.mem_ofPred_eq, List.length_cons, Nat.odd_add_one,
        Nat.not_odd_iff_even]).polyTimeIsomorphic
    (consTrue_reduces _ _ fun w => by
      simp only [EvenWords, OddWords, Set.mem_ofPred_eq, List.length_cons, Nat.even_add_one,
        Nat.not_even_iff_odd])

/-- The isomorphism produced by `polyTime_schroeder_bernstein` is either `true :: ·` or the
inverse of `true :: ·` at every word, so on the empty word, which has no preimage, it is
`[true]`. -/
example : ∃ e : List Bool ≃ List Bool, e [] = [true] := by
  obtain ⟨e, -, he⟩ := polyTime_schroeder_bernstein computableInPolyTime_cons_true
    computableInPolyTime_tail computableInPolyTime_cons_true computableInPolyTime_tail
    (fun _ => rfl) (fun _ => rfl) (fun w => by simp only [encBits_apply, List.length_cons,
      Nat.lt_add_one]) (fun w => by simp only [encBits_apply, List.length_cons, Nat.lt_add_one])
  refine ⟨e, ?_⟩
  rcases he [] with h | h
  · exact h
  · exact absurd h (List.cons_ne_nil _ _)

/-! ### Paddability: a positive and a negative instance -/

/-- The words of even length are paddable: append the doubled framed padding,
`delimit y ++ delimit y`, whose length is even. -/
theorem evenWords_paddable : Paddable encBits EvenWords := by
  refine ⟨fun w y => delimit y ++ delimit y ++ w, fun w => undelimit w, ?_,
    ComputableInPolyTime.undelimit, fun w y => by simp only [List.append_assoc,
      undelimit_delimit_append], fun w y => ?_⟩
  · have hy : ComputableInPolyTime (fun p : List Bool × List Bool => delimit p.2)
        (encProd encBits encBits) encBits :=
      ComputableInPolyTime.delimit.comp (ComputableInPolyTime.snd encBits encBits)
    exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hy hy)
      (ComputableInPolyTime.fst encBits encBits)
  · simp only [EvenWords, Set.mem_ofPred_eq, List.length_append, length_delimit]
    constructor
    · intro h
      rcases h with ⟨k, hk⟩
      exact ⟨k - (2 * y.length + 1), by omega⟩
    · intro h
      rcases h with ⟨k, hk⟩
      exact ⟨k + (2 * y.length + 1), by omega⟩

/-- A nonempty finite language is not paddable: padding a member is injective in the padding. -/
example : ¬Paddable encBits ({[]} : Set (List Bool)) := fun h =>
  (h.infinite ⟨[], rfl⟩) (Set.finite_singleton [])

/-- Padding the empty language is possible; together with the previous example, paddability
distinguishes `∅` from `{[]}`. -/
example : Paddable encBits (∅ : Set (List Bool)) :=
  ⟨fun _ y => y, id, ComputableInPolyTime.snd encBits encBits, ComputableInPolyTime.id',
    fun _ _ => rfl, fun _ _ => Iff.rfl⟩

/-! ### Concrete runs of the SAT padding -/

/-- Padding with `[true, false]` prepends the tautological clause on variable `5 = 0b101`. -/
example :
    SAT.pad [[(0, true)]] [true, false] = [[(5, true), (5, false), (5, true)], [(0, true)]] := by
  decide

/-- The padding is read back from the first clause. -/
example : SAT.unpad (SAT.pad [[(0, true)], [(1, false)]] [false, false, true, true, false]) =
    [false, false, true, true, false] := by
  decide

/-- A satisfiable formula stays satisfiable after padding. -/
example : SAT.pad [[(0, true)]] [true] ∈ SAT :=
  (SAT.satisfiable_pad _ _).2 ⟨fun _ => true, rfl⟩

/-- The empty clause stays unsatisfiable after padding. -/
example : SAT.pad [[]] [false, true] ∉ SAT := fun h =>
  absurd ((SAT.satisfiable_pad _ _).1 h) fun ⟨σ, hσ⟩ => by simp at hσ

/-- A width-four clause is not in `ThreeSAT`, and padding cannot change that. -/
example : SAT.pad [[(0, true), (1, true), (2, true), (3, true)]] [] ∉ ThreeSAT := fun h =>
  absurd (h.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by decide)

/-! ### Clients of the SAT-variant isomorphisms -/

/-- `ThreeSAT` and `NAEThreeSAT` are polynomial-time isomorphic, through `SAT`. -/
example : PolyTimeIsomorphic encCNF encCNF ThreeSAT NAEThreeSAT :=
  polyTimeIsomorphic_SAT_ThreeSAT.symm.trans polyTimeIsomorphic_SAT_NAEThreeSAT

/-- `ThreeSAT ∈ P ↔ ExactThreeSAT ∈ P`, from the isomorphisms. -/
example : ThreeSAT ∈ P encCNF ↔ ExactThreeSAT ∈ P encCNF :=
  (polyTimeIsomorphic_SAT_ThreeSAT.symm.trans polyTimeIsomorphic_SAT_ExactThreeSAT).mem_P_iff

/-- `UNSAT` is paddable, and so is its word language read through the formula decoder. -/
example : Paddable encBits (cnfDecoder.decode ⁻¹' UNSAT) :=
  UNSAT_paddable.preimage_decode cnfDecoder

/-- The typed and word models of `SAT` are polynomial-time isomorphic. -/
example : PolyTimeIsomorphic encCNF encBits SAT (cnfDecoder.decode ⁻¹' SAT) :=
  SAT_paddable.polyTimeIsomorphic_preimage_decode cnfDecoder

/-- Under the Berman–Hartmanis conjecture, `NAEThreeSAT` is not in `P`. -/
example (h : BermanHartmanisConjecture) : NAEThreeSAT ∉ P encCNF := fun hN =>
  h.SAT_notMem_P (polyTimeIsomorphic_SAT_NAEThreeSAT.mem_P_iff.2 hN)

/-- The conjecture hypothesis applies directly to particular `NP`-complete word languages. -/
example (h : BermanHartmanisConjecture) :
    PolyTimeIsomorphic encBits encBits (cnfDecoder.decode ⁻¹' SAT)
      (cnfDecoder.decode ⁻¹' ThreeSAT) :=
  h _ _ (CookLevin.SAT_npComplete.preimage_decode cnfDecoder)
    (ThreeSAT_npComplete.preimage_decode cnfDecoder)

/-! ### Concrete runs of the graph, number and set paddings -/

/-- Padding a graph records `5` as a loop at the undeclared vertex `1 + 2 + 5`. -/
example : (⟨[1, 2], [(1, 2)]⟩ : Graph).pad 5 = ⟨[1, 2], [(8, 8), (1, 2)]⟩ ∧
    ((⟨[1, 2], [(1, 2)]⟩ : Graph).pad 5).unpad = 5 := by
  decide

/-- A loop at the declared vertex `5` is a directed Hamiltonian cycle, so a directed padding must
avoid the declared vertices. -/
example : (⟨[5], [(5, 5)]⟩ : Graph) ∈ DirHamCycle :=
  ⟨[5], by simp, by simp, by simp, by simp⟩

/-- `Graph.pad` does avoid them: recording `5` creates no directed Hamiltonian cycle. -/
example : (⟨[5], []⟩ : Graph).pad 5 ∉ DirHamCycle := by
  rintro ⟨p, -, hp, hne, hch⟩
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have ha : a = 5 := by simpa using hp a
  cases l <;> simp [ha, Graph.pad] at hch

/-- Padding a subset-sum instance records `2` as a number above the target. -/
example : SubsetSum.pad ⟨[3, 4], 7⟩ 2 = ⟨[9, 3, 4], 7⟩ ∧
    SubsetSum.unpad ⟨[9, 3, 4], 7⟩ = 2 := by
  decide

/-- Padding preserves a solvable and an unsolvable subset-sum instance. -/
example : SubsetSum.pad ⟨[3, 4], 7⟩ 2 ∈ SubsetSum ∧ SubsetSum.pad ⟨[1], 2⟩ 1 ∉ SubsetSum := by
  rw [SubsetSum.pad_mem_iff (by decide), SubsetSum.pad_mem_iff (by decide)]
  constructor
  · exact mem_SubsetSum_iff_sublist.2 ⟨[3, 4], .refl _, rfl⟩
  · rw [mem_SubsetSum_iff_sublist]
    rintro ⟨s, hs, hsum⟩
    rcases List.sublist_singleton.1 hs with rfl | rfl <;> simp at hsum

/-- Recording `0` could create a solution, so the recorded number must be positive. -/
example : SubsetSum.pad ⟨[1], 2⟩ 0 ∈ SubsetSum :=
  mem_SubsetSum_iff_sublist.2 ⟨[2], by decide, rfl⟩

/-- The partition, knapsack, cut, hitting-set and exact-cover paddings, and their read-back. -/
example : Partition.pad [1, 3] 2 = [6, 6, 1, 3] ∧ Partition.unpad [6, 6, 1, 3] = 2 ∧
    Knapsack.pad ⟨[⟨1, 1⟩], 1, 1⟩ 2 = ⟨[⟨2, 0⟩, ⟨1, 1⟩], 1, 1⟩ ∧
    MaxCut.pad ⟨[⟨0, 1, 3⟩], 3⟩ 2 = ⟨[⟨2, 2, 0⟩, ⟨0, 1, 3⟩], 3⟩ ∧
    HittingSet.pad ⟨⟨[1, 2], [[1, 2]]⟩, 1⟩ 2 = ⟨⟨[5, 1, 2], [[1, 2]]⟩, 1⟩ ∧
    HittingSet.unpad ⟨⟨[5, 1, 2], [[1, 2]]⟩, 1⟩ = 2 ∧
    ThreeExactCover.pad [[0, 1, 2]] 2 = [[5, 6, 7], [0, 1, 2]] ∧
    ThreeExactCover.unpad [[5, 6, 7], [0, 1, 2]] = 2 := by
  decide

/-- `Clique` and `SubsetSum` are polynomial-time isomorphic, through `SAT`. -/
example : PolyTimeIsomorphic encCliqueInstance encSubsetSum Clique SubsetSum :=
  polyTimeIsomorphic_SAT_Clique.symm.trans polyTimeIsomorphic_SAT_SubsetSum

/-- `HamCycle` and `ThreeExactCover` are in `P` together, from the isomorphisms. -/
example : HamCycle ∈ P encGraph ↔ ThreeExactCover ∈ P encNatSetList :=
  (polyTimeIsomorphic_SAT_HamCycle.symm.trans polyTimeIsomorphic_SAT_ThreeExactCover).mem_P_iff

end CslibFrontierTests.BermanHartmanis
