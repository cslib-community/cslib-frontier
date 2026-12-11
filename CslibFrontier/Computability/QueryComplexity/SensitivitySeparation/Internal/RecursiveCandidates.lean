/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.RecursiveFailures
public import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.RecursiveSets
import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.RecursiveRepair
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Superquadratic sensitivity separation: recursive candidates

Characterizes the witnesses chosen for candidate rows: the target witness of a target candidate is
its unique rejected target column, and the gate witness of a gate candidate is its unique outgoing
neighbor whose labeled gate child is accepted. It also introduces the sinks of the set of gate
candidates, shows that there is at most one, and proves that the gate witness of a non-sink gate
candidate is itself a gate candidate whose target children are all accepted. Finally, it bounds the
raw coordinates that can repair the target condition of a target candidate and packages the common
repair dispatch used by the zero-side recurrences.

## Main definitions

* `gateSinks`: gate candidates with no outgoing edge to another gate candidate.
* `targetCandidateChanges`: raw coordinates whose flip changes the final predicate on the target
  witness child of some target candidate.

## Main results

* `mem_gateSinks`: membership characterization for `gateSinks`.
* `targetWitness_unique`: the target witness is the unique rejected target column of a target
  candidate.
* `gateWitness_spec`: the gate witness is an outgoing neighbor with accepted gate child.
* `gateWitness_unique`: the gate witness is the unique such neighbor.
* `gateSinks_card`: there is at most one gate sink.
* `nonsink_gateWitness_mem`: the gate witness of a non-sink gate candidate is a gate candidate.
* `nonsink_gateWitness_target_true`: every target child of a non-sink gate candidate's gate witness
  is accepted by the final predicate.
* `targetCandidateChanges_card_le`: `targetCandidateChanges` has at most
  `15 * sideSensitivity F false` elements.
* `rowClause_repair_mem_targetCandidates_or_gateWitness`: a repairing flip of a false next-level
  predicate either lies in `targetCandidateChanges` or flips the gate witness child of a gate
  candidate.

## References

* Adapted from OpenAI's formalization [OpenAI2026Sensitivity] at revision
  adc7f1241b42e322a6451854ab7e4b4c146bf78a (file
  lean/OAI/Combinatorics/Sensitivity/RecursiveCandidates.lean), via the complexitylib port
  [Schlesinger2026Sensitivity] at revision add0aca8ee0d71e68969f2cb45cf91554a50f787.
-/

public section

namespace Cslib.QueryComplexity.SensitivitySeparation

noncomputable section

namespace Internal

/-- For a target candidate `i`, the final predicate rejects the child of row `i` at the column
`targetWitness F x hr i`. -/
private theorem targetWitness_false {k r h : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (h + 1) → (I → Bool) → Bool)
    (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool) (hr : 0 < r) (i : Fin k)
    (hi : i ∈ targetCandidates T label F q x) :
    F (Fin.last h) (recursiveChild x i (targetWitness F x hr i)) = false := by
  have hm : targetWitness F x hr i ∈ targetFailures F x i := by
    rw [targetFailures_singleton T label F q x hr i hi]
    exact Finset.mem_singleton_self _
  exact mem_targetFailures.mp hm

/-- For a target candidate `i`, every column `c` whose target child is rejected by the final
predicate equals `targetWitness F x hr i`. -/
theorem targetWitness_unique {k r h : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (h + 1) → (I → Bool) → Bool)
    (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool) (hr : 0 < r) (i : Fin k)
    (hi : i ∈ targetCandidates T label F q x) (c : Fin r)
    (hc : F (Fin.last h) (recursiveChild x i c) = false) : c = targetWitness F x hr i := by
  have hm : c ∈ targetFailures F x i := mem_targetFailures.mpr hc
  rwa [targetFailures_singleton T label F q x hr i hi, Finset.mem_singleton] at hm

/-- For a gate candidate `i`, the gate witness is an outgoing neighbor of `i`, and the gate
predicate `F (gateIndex q)` accepts its child labeled by the edge from `i`. -/
theorem gateWitness_spec {k r h : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (h + 1) → (I → Bool) → Bool)
    (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool) (i : Fin k)
    (hi : i ∈ gateCandidates T label F q x) :
    T.Adj i (gateWitness T label F q x i) ∧
      F (gateIndex q) (recursiveChild x (gateWitness T label F q x i)
        (label i (gateWitness T label F q x i))) = true := by
  have hm : gateWitness T label F q x i ∈ gateFailures T label F q x i := by
    rw [gateFailures_singleton T label F q x i hi]
    exact Finset.mem_singleton_self _
  exact mem_gateFailures.mp hm

/-- For a gate candidate `i`, every outgoing neighbor `j` whose child `(j, label i j)` is accepted
by the gate predicate equals the gate witness of `i`. -/
theorem gateWitness_unique {k r h : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (h + 1) → (I → Bool) → Bool)
    (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool) (i : Fin k)
    (hi : i ∈ gateCandidates T label F q x) (j : Fin k) (hij : T.Adj i j)
    (hj : F (gateIndex q) (recursiveChild x j (label i j)) = true) :
    j = gateWitness T label F q x i := by
  have hm : j ∈ gateFailures T label F q x i := mem_gateFailures.mpr ⟨hij, hj⟩
  rwa [gateFailures_singleton T label F q x i hi, Finset.mem_singleton] at hm

open scoped Classical in
/-- Gate candidates with no outgoing edge to another gate candidate. -/
def gateSinks {k r h : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (h + 1) → (I → Bool) → Bool)
    (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool) : Finset (Fin k) :=
  (gateCandidates T label F q x).filter fun i =>
    ∀ j ∈ gateCandidates T label F q x, ¬ T.Adj i j

/-- A row `i` is a gate sink iff it is a gate candidate with no outgoing edge to another gate
candidate. -/
@[simp] theorem mem_gateSinks {k r h : ℕ} {I : Type} {T : Tournament k}
    {label : Fin k → Fin k → Fin r} {F : Fin (h + 1) → (I → Bool) → Bool}
    {q : Fin h} {x : ((Fin k × Fin r) × I) → Bool} {i : Fin k} :
    i ∈ gateSinks T label F q x ↔
      i ∈ gateCandidates T label F q x ∧ ∀ j ∈ gateCandidates T label F q x, ¬ T.Adj i j := by
  classical
  simp [gateSinks]

/-- There is at most one gate sink. -/
theorem gateSinks_card {k r h : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (h + 1) → (I → Bool) → Bool)
    (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool) :
    (gateSinks T label F q x).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  exact T.internal_sink_unique (mem_gateSinks.mp hi).1 (mem_gateSinks.mp hj).1
    (mem_gateSinks.mp hi).2 (mem_gateSinks.mp hj).2

/-- If `F` is nested, the gate witness of a gate candidate that is not a gate sink is again a gate
candidate. -/
theorem nonsink_gateWitness_mem {k r h : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (h + 1) → (I → Bool) → Bool)
    (hF : NestedFamily F) (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool)
    (i : Fin k) (hi : i ∈ gateCandidates T label F q x)
    (hs : i ∉ gateSinks T label F q x) :
    gateWitness T label F q x i ∈ gateCandidates T label F q x := by
  obtain ⟨j, hj, hij⟩ : ∃ j ∈ gateCandidates T label F q x, T.Adj i j := by
    contrapose! hs
    exact mem_gateSinks.mpr ⟨hi, hs⟩
  rwa [← gateCandidates_neighbor T label F hF q x i j hi hj hij]

/-- If `F` is nested, then the final predicate accepts every target child of the gate witness of a
non-sink gate candidate. -/
theorem nonsink_gateWitness_target_true {k r h : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (h + 1) → (I → Bool) → Bool)
    (hF : NestedFamily F) (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool)
    (i : Fin k) (hi : i ∈ gateCandidates T label F q x)
    (hs : i ∉ gateSinks T label F q x) (c : Fin r) :
    F (Fin.last h) (recursiveChild x (gateWitness T label F q x i) c) = true :=
  (targetFailures_empty_iff F x _).mp
    (mem_gateCandidates.mp (nonsink_gateWitness_mem T label F hF q x i hi hs)).1 c

/-- Raw coordinates whose flip changes the final predicate on the target witness child of some
target candidate. -/
def targetCandidateChanges {k r h : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (T : Tournament k) (label : Fin k → Fin k → Fin r)
    (F : Fin (h + 1) → (I → Bool) → Bool) (hr : 0 < r)
    (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool) : Finset ((Fin k × Fin r) × I) :=
  (targetCandidates T label F q x).biUnion fun i =>
    childChanges F (Fin.last h) x i (targetWitness F x hr i)

/-- Membership characterization for `targetCandidateChanges`. -/
@[simp] theorem mem_targetCandidateChanges {k r h : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {T : Tournament k} {label : Fin k → Fin k → Fin r}
    {F : Fin (h + 1) → (I → Bool) → Bool} {hr : 0 < r}
    {q : Fin h} {x : ((Fin k × Fin r) × I) → Bool} {p : (Fin k × Fin r) × I} :
    p ∈ targetCandidateChanges T label F hr q x ↔
      ∃ i ∈ targetCandidates T label F q x,
        p ∈ childChanges F (Fin.last h) x i (targetWitness F x hr i) := by
  simp [targetCandidateChanges]

/-- For a good labeling `A`, a nested family `F` and `0 < r`, the raw coordinates whose flip changes
the final predicate on the target witness child of some target candidate number at most
`15 * sideSensitivity F false`: there are at most `15` target candidates (`targetCandidates_card`),
and each target witness child is rejected by the final predicate. -/
theorem targetCandidateChanges_card_le {k r h : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (T : Tournament k) (A : GoodLabeling T r)
    (F : Fin (h + 1) → (I → Bool) → Bool) (hF : NestedFamily F) (hr : 0 < r)
    (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool) :
    (targetCandidateChanges T A.label F hr q x).card ≤
      15 * sideSensitivity F false := by
  calc
    _ ≤ (targetCandidates T A.label F q x).card * sideSensitivity F false :=
      Finset.card_biUnion_le_card_mul _ _ _ fun i hi => by
        rw [childChanges_card]
        exact sensitivityAt_le_sideSensitivity F false _ _
          (targetWitness_false T A.label F q x hr i hi)
    _ ≤ 15 * sideSensitivity F false :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (targetCandidates_card T A F hF q x hr))

/-- A flip that changes the final predicate on a rejected target child `(i, c)` of a target
candidate `i` lies in `targetCandidateChanges`. -/
private theorem mem_targetCandidateChanges_of_flip {k r h : ℕ} {I : Type}
    [Fintype I] [DecidableEq I]
    (T : Tournament k) (label : Fin k → Fin k → Fin r) (F : Fin (h + 1) → (I → Bool) → Bool)
    (hr : 0 < r) (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool) {i : Fin k} {c : Fin r} {a : I}
    (hi : i ∈ targetCandidates T label F q x)
    (hoff : F (Fin.last h) (recursiveChild x i c) = false)
    (hon : F (Fin.last h) (BitString.flipOn {a} (recursiveChild x i c)) = true) :
    ((i, c), a) ∈ targetCandidateChanges T label F hr q x := by
  have hc := targetWitness_unique T label F q x hr i hi c hoff
  refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
  have hn : F (Fin.last h) (BitString.flipOn {a} (recursiveChild x i c)) ≠
      F (Fin.last h) (recursiveChild x i c) := by simp [hon, hoff]
  simpa [hc] using hn

/-- If `recursiveFamily T label F q x = false` and flipping `((j, c), a)` makes row clause `i`
hold, then either `((j, c), a)` belongs to `targetCandidateChanges`, or `i` is a gate candidate
whose gate witness is `j`, `T.Adj i j`, `c = label i j`, and the flip turns the gate predicate at
`(j, c)` from `true` to `false`. -/
theorem rowClause_repair_mem_targetCandidates_or_gateWitness {k r h : ℕ} {I : Type}
    [Fintype I] [DecidableEq I]
    (T : Tournament k) (label : Fin k → Fin k → Fin r)
    (F : Fin (h + 1) → (I → Bool) → Bool) (hr : 0 < r)
    (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool) {i j : Fin k} {c : Fin r} {a : I}
    (hx : recursiveFamily T label F q x = false)
    (hi : rowClause T label F q (BitString.flipOn {((j, c), a)} x) i = true) :
    ((j, c), a) ∈ targetCandidateChanges T label F hr q x ∨
      (i ∈ gateCandidates T label F q x ∧ T.Adj i j ∧ c = label i j ∧
        j = gateWitness T label F q x i ∧
        F (gateIndex q) (recursiveChild x j c) = true ∧
        F (gateIndex q) (BitString.flipOn {a} (recursiveChild x j c)) = false) := by
  have hioff := (recursiveFamily_eq_false_iff T label F q x).mp hx i
  rcases rowClause_repair_cases T label F q x i j c a hioff hi with
    ⟨hit, rfl, htoff, hton⟩ | ⟨hig, hij, rfl, hgon, hgoff⟩
  · exact Or.inl (mem_targetCandidateChanges_of_flip T label F hr q x hit htoff hton)
  · exact Or.inr ⟨hig, hij, rfl, gateWitness_unique T label F q x i hig j hij hgon, hgon, hgoff⟩

end Internal

end

end Cslib.QueryComplexity.SensitivitySeparation
