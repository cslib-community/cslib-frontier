/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.RecursiveDefinitions
import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.TournamentCounts

/-!
# Superquadratic sensitivity separation: recursive failures

For a fixed input `x` of the recursive construction, a row clause `i` fails either because the final
predicate rejects a target child in row `i` or because a gate predicate accepts the labeled child
along an outgoing edge of `i`. This file collects these failures, singles out the rows with exactly
one failed condition (target candidates and gate candidates) together with a chosen witness, and
shows that there are fewer than `16` target candidates (by the good-labeling property) and at most
`3` gate candidates (by an internal edge count).

## Main definitions

* `targetFailures`: columns of a row whose target child is rejected by the final predicate.
* `gateFailures`: outgoing neighbors whose labeled gate child is accepted.
* `targetCandidates`: rows with exactly one failed target and no failed gate.
* `gateCandidates`: rows with no failed target and exactly one failed gate.
* `targetWitness`: a chosen failed target column of a row.
* `gateWitness`: a chosen failed gate neighbor of a row.

## Main results

* `mem_targetFailures`, `mem_gateFailures`, `mem_targetCandidates`, `mem_gateCandidates`:
  membership characterizations for failure and candidate finsets.
* `targetFailures_singleton`: a target candidate has exactly one failed column, its witness.
* `gateFailures_singleton`: a gate candidate has exactly one failed neighbor, its witness.
* `targetCandidates_card`: for a good labeling and a nested family there are fewer than `16` target
  candidates.
* `gateCandidates_neighbor`: an edge between two gate candidates points to the witness of its
  source.
* `gateCandidates_card`: for a nested family there are at most `3` gate candidates.

## References

* Adapted from OpenAI's formalization [OpenAI2026Sensitivity] at revision
  adc7f1241b42e322a6451854ab7e4b4c146bf78a (file
  lean/OAI/Combinatorics/Sensitivity/RecursiveFailures.lean), via the complexitylib port
  [Schlesinger2026Sensitivity] at revision add0aca8ee0d71e68969f2cb45cf91554a50f787.
-/

public section

namespace Cslib.QueryComplexity.SensitivitySeparation

noncomputable section

namespace Internal

/-- The columns of a row whose target predicates reject. -/
def targetFailures {k r h : ℕ} {I : Type}
    (F : Fin (h + 1) → (I → Bool) → Bool)
    (x : ((Fin k × Fin r) × I) → Bool) (i : Fin k) : Finset (Fin r) :=
  Finset.univ.filter fun c => F (Fin.last h) (recursiveChild x i c) = false

/-- Column `c` lies in `targetFailures F x i` iff the final predicate rejects child `(i, c)`. -/
@[simp] theorem mem_targetFailures {k r h : ℕ} {I : Type}
    {F : Fin (h + 1) → (I → Bool) → Bool}
    {x : ((Fin k × Fin r) × I) → Bool} {i : Fin k} {c : Fin r} :
    c ∈ targetFailures F x i ↔ F (Fin.last h) (recursiveChild x i c) = false := by
  simp [targetFailures]

open scoped Classical in
/-- Outgoing neighbors whose gate predicates accept, violating their row conditions. -/
def gateFailures {k r h : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (h + 1) → (I → Bool) → Bool)
    (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool) (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun j => T.Adj i j ∧
    F (gateIndex q) (recursiveChild x j (label i j)) = true

/-- Vertex `j` lies in `gateFailures T label F q x i` iff `T.Adj i j` and the gate predicate
accepts child `(j, label i j)`. -/
@[simp] theorem mem_gateFailures {k r h : ℕ} {I : Type} {T : Tournament k}
    {label : Fin k → Fin k → Fin r} {F : Fin (h + 1) → (I → Bool) → Bool}
    {q : Fin h} {x : ((Fin k × Fin r) × I) → Bool} {i j : Fin k} :
    j ∈ gateFailures T label F q x i ↔
      T.Adj i j ∧ F (gateIndex q) (recursiveChild x j (label i j)) = true := by
  classical
  simp [gateFailures]

/-- Rows with exactly one failed target and no failed gate condition. -/
def targetCandidates {k r h : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (h + 1) → (I → Bool) → Bool)
    (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool) : Finset (Fin k) :=
  Finset.univ.filter fun i => (targetFailures F x i).card = 1 ∧ gateFailures T label F q x i = ∅

/-- Row `i` is a target candidate iff it has exactly one failed target and no failed gate. -/
@[simp] theorem mem_targetCandidates {k r h : ℕ} {I : Type} {T : Tournament k}
    {label : Fin k → Fin k → Fin r} {F : Fin (h + 1) → (I → Bool) → Bool}
    {q : Fin h} {x : ((Fin k × Fin r) × I) → Bool} {i : Fin k} :
    i ∈ targetCandidates T label F q x ↔
      (targetFailures F x i).card = 1 ∧ gateFailures T label F q x i = ∅ := by
  simp [targetCandidates]

/-- Rows with no failed target and exactly one failed gate condition. -/
def gateCandidates {k r h : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (h + 1) → (I → Bool) → Bool)
    (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool) : Finset (Fin k) :=
  Finset.univ.filter fun i => targetFailures F x i = ∅ ∧ (gateFailures T label F q x i).card = 1

/-- Row `i` is a gate candidate iff it has no failed target and exactly one failed gate. -/
@[simp] theorem mem_gateCandidates {k r h : ℕ} {I : Type} {T : Tournament k}
    {label : Fin k → Fin k → Fin r} {F : Fin (h + 1) → (I → Bool) → Bool}
    {q : Fin h} {x : ((Fin k × Fin r) × I) → Bool} {i : Fin k} :
    i ∈ gateCandidates T label F q x ↔
      targetFailures F x i = ∅ ∧ (gateFailures T label F q x i).card = 1 := by
  simp [gateCandidates]

/-- Choose a failed target column, with column zero as fallback. -/
def targetWitness {k r h : ℕ} {I : Type}
    (F : Fin (h + 1) → (I → Bool) → Bool)
    (x : ((Fin k × Fin r) × I) → Bool) (hr : 0 < r) (i : Fin k) : Fin r :=
  if hi : (targetFailures F x i).Nonempty then hi.choose else ⟨0, hr⟩

/-- Choose a failed gate neighbor, with the row itself as fallback. -/
def gateWitness {k r h : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (h + 1) → (I → Bool) → Bool)
    (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool) (i : Fin k) : Fin k :=
  if hi : (gateFailures T label F q x i).Nonempty then hi.choose else i

/-- A row `i` has no failed target if and only if the final predicate `F (Fin.last h)` accepts every
child `recursiveChild x i c` of that row. -/
theorem targetFailures_empty_iff {k r h : ℕ} {I : Type}
    (F : Fin (h + 1) → (I → Bool) → Bool)
    (x : ((Fin k × Fin r) × I) → Bool) (i : Fin k) :
    targetFailures F x i = ∅ ↔ ∀ c, F (Fin.last h) (recursiveChild x i c) = true := by
  simp [Finset.eq_empty_iff_forall_notMem]

/-- A row `i` has no failed gate if and only if, for every outgoing neighbor `j` of `i`, the gate
predicate `F (gateIndex q)` rejects the child `recursiveChild x j (label i j)`. -/
private theorem gateFailures_empty_iff {k r h : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (h + 1) → (I → Bool) → Bool)
    (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool) (i : Fin k) :
    gateFailures T label F q x i = ∅ ↔
      ∀ j, T.Adj i j → F (gateIndex q) (recursiveChild x j (label i j)) = false := by
  simp [Finset.eq_empty_iff_forall_notMem]

/-- For a target candidate `i`, the set of failed target columns is exactly
`{targetWitness F x hr i}`. -/
theorem targetFailures_singleton {k r h : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (h + 1) → (I → Bool) → Bool)
    (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool) (hr : 0 < r) (i : Fin k)
    (hi : i ∈ targetCandidates T label F q x) :
    targetFailures F x i = {targetWitness F x hr i} := by
  obtain ⟨c, hc'⟩ := Finset.card_eq_one.mp (mem_targetCandidates.mp hi).1
  have hne : (targetFailures F x i).Nonempty := hc' ▸ Finset.singleton_nonempty c
  have hm : targetWitness F x hr i ∈ targetFailures F x i := by grind [targetWitness]
  simpa [Finset.mem_singleton.mp (hc' ▸ hm)] using hc'

/-- For a gate candidate `i`, the set of failed gate neighbors is exactly
`{gateWitness T label F q x i}`. -/
theorem gateFailures_singleton {k r h : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (h + 1) → (I → Bool) → Bool)
    (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool) (i : Fin k)
    (hi : i ∈ gateCandidates T label F q x) :
    gateFailures T label F q x i = {gateWitness T label F q x i} := by
  obtain ⟨j, hc'⟩ := Finset.card_eq_one.mp (mem_gateCandidates.mp hi).2
  have hne : (gateFailures T label F q x i).Nonempty := hc' ▸ Finset.singleton_nonempty j
  have hm : gateWitness T label F q x i ∈ gateFailures T label F q x i := by grind [gateWitness]
  simpa [Finset.mem_singleton.mp (hc' ▸ hm)] using hc'

/-- For a good labeling `A` and a nested family `F`, there are fewer than `16` target candidates:
their witnesses form a target assignment that `A.label` respects on all internal edges. -/
theorem targetCandidates_card {k r h : ℕ} {I : Type} (T : Tournament k)
    (A : GoodLabeling T r) (F : Fin (h + 1) → (I → Bool) → Bool) (hF : NestedFamily F)
    (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool) (hr : 0 < r) :
    (targetCandidates T A.label F q x).card < 16 := by
  refine A.good_implies_card_lt_sixteen _ (targetWitness F x hr) fun i hi j hj hij => ?_
  have hgate := (gateFailures_empty_iff T A.label F q x i).mp (mem_targetCandidates.mp hi).2
  have hm : A.label i j ∈ targetFailures F x j :=
    mem_targetFailures.mpr (hF.rejects_of_le (gateIndex_lt_last q).le (hgate j hij))
  rwa [targetFailures_singleton T A.label F q x hr j hj, Finset.mem_singleton] at hm

/-- If `F` is nested and `i → j` is an edge between two gate candidates, then `j` is the gate
witness of `i`. -/
theorem gateCandidates_neighbor {k r h : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (h + 1) → (I → Bool) → Bool)
    (hF : NestedFamily F) (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool)
    (i j : Fin k) (hi : i ∈ gateCandidates T label F q x)
    (hj : j ∈ gateCandidates T label F q x) (hij : T.Adj i j) :
    j = gateWitness T label F q x i := by
  have ht := (targetFailures_empty_iff F x j).mp (mem_gateCandidates.mp hj).1
  have hm : j ∈ gateFailures T label F q x i :=
    mem_gateFailures.mpr ⟨hij, hF.accepts_of_le (gateIndex_lt_last q).le (ht (label i j))⟩
  rwa [gateFailures_singleton T label F q x i hi, Finset.mem_singleton] at hm

/-- If `F` is nested, there are at most `3` gate candidates, since each has internal outdegree at
most one among them. -/
theorem gateCandidates_card {k r h : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (h + 1) → (I → Bool) → Bool)
    (hF : NestedFamily F) (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool) :
    (gateCandidates T label F q x).card ≤ 3 := by
  classical
  refine T.card_le_three_of_outdegree_le_one _ fun i hi =>
    (Finset.card_le_card (t := {gateWitness T label F q x i}) fun j hj => ?_).trans (by simp)
  obtain ⟨hj', hij⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_singleton.mpr (gateCandidates_neighbor T label F hF q x i j hi hj' hij)

end Internal

end

end Cslib.QueryComplexity.SensitivitySeparation
