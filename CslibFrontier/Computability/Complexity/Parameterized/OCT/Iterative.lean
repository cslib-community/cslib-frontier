/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Compression
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Finset.Sort
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.OddCycleTransversal

/-!
# Iterative compression for Odd Cycle Transversal

Process the vertex list from the end. Adding one vertex to a feasible prefix grows the
deletion set by at most one. A call to the compression procedure is needed only when the
new deletion set exceeds the budget. The procedure may be any correct compressor.

## Main definitions

* `Cslib.Complexity.OCT.Iterative.Correct` specifies the success and failure cases required of the
  one-step compression procedure.
* `Cslib.Complexity.OCT.Iterative.Result` certifies a witness or infeasibility.

## Main results

* `Cslib.Complexity.OCT.Iterative.valid_iff_bipartite` relates a coloring witness to bipartiteness
  of the induced graph on the surviving vertices.
* `Cslib.Complexity.OCT.Iterative.solve_iff` characterizes when the search succeeds,
  given a correct one-step procedure.

## References

Adapted from SiliconRaven's
[OCT/Iterative.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Iterative.lean).
-/

public section

namespace Cslib.Complexity.OCT.Iterative

variable {V : Type}

/-- A one-step compression procedure returning an optional assignment. -/
abbrev Oracle := (W H : Type) → [DecidableEq W] → [DecidableEq H] →
  [Fintype W] → [Fintype H] → (G : Instance W H) →
  [DecidableRel G.inside] → [DecidableRel G.cross] → [DecidableRel G.outside] →
  ℕ → Option (Assignment W H)

/-- On a complete enumeration of a boundary of size `k + 1` and its interior, every answer is
valid and failure certifies infeasibility. -/
@[expose] def Correct (o : Oracle) : Prop :=
  ∀ (W H : Type) [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
    (G : Instance W H) [DecidableRel G.inside] [DecidableRel G.cross]
    [DecidableRel G.outside] (k : ℕ), Network.Enumerates G → Fintype.card W = k + 1 →
    (∀ a, o W H G k = some a → Good G k a) ∧ (o W H G k = none → ¬ Solves G k)

-- The contract is satisfiable. This witness chooses assignments without a running-time claim.
private example : ∃ o : Oracle, Correct o := by
  classical
  let o : Oracle := fun _ _ _ _ _ _ G _ _ _ k =>
    if h : Solves G k then some h.choose else none
  refine ⟨o, ?_⟩
  intro W H _ _ _ _ G _ _ _ k _ _
  by_cases h : Solves G k
  · simpa [o, h] using h.choose_spec
  · simp [o, h]

/-- A deletion set and a coloring of the surviving graph. The deleted labels are vertices
by default. Edge bipartization uses a separate type of edge labels. -/
structure Solution (V : Type) (L : Type := V) where
  /-- Deleted vertices or edge labels. -/
  deleted : Finset L
  /-- A color at each vertex, used only on surviving edges. -/
  color : V → Bool

/-- Quantify separately over the two components of a candidate solution. -/
theorem Solution.exists_iff {L : Type} {p : Solution V L → Prop} :
    (∃ a, p a) ↔ ∃ d c, p ⟨d, c⟩ :=
  ⟨fun ⟨a, h⟩ => ⟨a.deleted, a.color, h⟩, fun ⟨d, c, h⟩ => ⟨⟨d, c⟩, h⟩⟩

/-- The deletions lie in the prefix, respect the budget and leave a proper coloring there. -/
@[expose] def Valid (G : SimpleGraph V) (S : Finset V) (k : ℕ) (a : Solution V) : Prop :=
  a.deleted ⊆ S ∧ a.deleted.card ≤ k ∧
    ∀ u v, G.Adj u v → u ∈ S → v ∈ S → u ∉ a.deleted → v ∉ a.deleted → a.color u ≠ a.color v

variable {G : SimpleGraph V} {S : Finset V} {k : ℕ}

theorem Valid.restrict [DecidableEq V] {T : Finset V} (sub : T ⊆ S) {a : Solution V}
    (h : Valid G S k a) : Valid G T k ⟨a.deleted ∩ T, a.color⟩ := by
  refine ⟨Finset.inter_subset_right, (Finset.card_le_card Finset.inter_subset_left).trans
    h.2.1, ?_⟩
  exact fun u v e hu hv du dv => h.2.2 u v e (sub hu) (sub hv)
    (fun d => du (Finset.mem_inter.mpr ⟨d, hu⟩)) (fun d => dv (Finset.mem_inter.mpr ⟨d, hv⟩))

/-- The deletion predicate is exactly bipartiteness of the induced graph on
the remaining vertices, including when there are no remaining vertices. -/
theorem valid_iff_bipartite (D : Finset V) :
    (∃ c, Valid G S k ⟨D, c⟩) ↔ D ⊆ S ∧ D.card ≤ k ∧
      (G.induce {u | u ∈ S ∧ u ∉ D}).IsBipartite := by
  let T : Set V := {u | u ∈ S ∧ u ∉ D}
  have h := (Cslib.ForMathlib.SimpleGraph.isOddCycleTransversal_empty_iff
    (G := G.induce T)).symm.trans
      Cslib.ForMathlib.SimpleGraph.isOddCycleTransversal_iff_exists_bool
  simp only [Set.mem_empty_iff_false, not_false_eq_true, forall_const] at h
  rw [h]
  constructor
  · rintro ⟨c, sub, hb, hc⟩
    exact ⟨sub, hb, fun u => c u, fun u v e =>
      hc u v e u.property.1 v.property.1 u.property.2 v.property.2⟩
  · rintro ⟨sub, hb, c, hc⟩
    obtain ⟨b, rfl⟩ := (Function.factorsThrough_iff (f := (Subtype.val : T → V)) c).mp
      (Subtype.val_injective.factorsThrough c)
    exact ⟨b, sub, hb, fun u v e hu hv du dv =>
      hc (u := ⟨u, hu, du⟩) (v := ⟨v, hv, dv⟩) e⟩

section

variable [LinearOrder V]

/-- The prefix S is split into the enlarged transversal A and the
previously colored vertices. Sorting provides executable enumerations. -/
@[expose] def split (G : SimpleGraph V) (S A : Finset V) (c : V → Bool)
    (hc : ∀ u v, G.Adj u v → u ∈ S \ A → v ∈ S \ A → c u ≠ c v) :
    Instance ↥A ↥(S \ A) where
  w := Finset.univ.sort (· ≤ ·)
  h := Finset.univ.sort (· ≤ ·)
  inside u v := G.Adj u v
  outside u v := G.Adj u v
  cross u v := G.Adj u v
  base u := c u
  bipartite u v e := hc u v e u.property v.property

/-- Sorting each part gives a complete enumeration with no duplicates. -/
theorem enumerates_split (G : SimpleGraph V) (S A : Finset V) (c : V → Bool) (hc) :
    Network.Enumerates (split G S A c hc) :=
  ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, Finset.sort_toFinset _ _,
    Finset.sort_toFinset _ _⟩

end

section

variable [DecidableEq V]

/-- Extend two functions on the partition to the full vertex type. -/
@[expose] def join (S A : Finset V) (c : ↥A → Bool) (t : ↥(S \ A) → Bool) (v : V) : Bool :=
  if h : v ∈ A then c ⟨v, h⟩ else if h : v ∈ S \ A then t ⟨v, h⟩ else false

@[simp] theorem join_left (S A : Finset V) (c : ↥A → Bool) (t : ↥(S \ A) → Bool) (v : ↥A) :
    join S A c t v = c v := by simp [join, v.property]

@[simp] theorem join_right (S A : Finset V) (c : ↥A → Bool) (t : ↥(S \ A) → Bool)
    (v : ↥(S \ A)) : join S A c t v = t v := by
  simp [join, v.property, (Finset.mem_sdiff.mp v.property).2]

/-- Materialize the coloring once so queries in the next compression
do not recursively evaluate earlier prefixes. -/
@[expose] def assemble (S A : Finset V) (a : Assignment ↥A ↥(S \ A)) : Solution V :=
  let blue := S.filter (fun v => join S A a.colorBoundary a.colorInterior v = true)
  { deleted := S.filter (fun v => join S A a.deleteBoundary a.deleteInterior v = true)
    color := fun v => decide (v ∈ blue) }

end

variable [LinearOrder V]

private theorem cost_part (A : Finset V) (d : V → Bool) :
    ((Finset.univ : Finset ↥A).sort (· ≤ ·)).countP (fun v => d v.val) =
      (A.filter (fun v => d v = true)).card := by
  have h := (Finset.sort_nodup (Finset.univ : Finset ↥A) (· ≤ ·)).card_eq_countP
    (P := fun v => d v.val = true)
  rw [Finset.sort_toFinset, Finset.univ_eq_attach, Finset.filter_attach (fun v => d v = true)] at h
  simpa using h.symm

private theorem cost_split (G : SimpleGraph V) (S A : Finset V)
    (c : V → Bool) (hc) (d : V → Bool) :
    (split G S A c hc).w.countP (fun v => d v.val) +
      (split G S A c hc).h.countP (fun v => d v.val) =
      ((A ∪ S).filter (fun v => d v = true)).card := by
  simp only [split, cost_part]
  have dis : Disjoint (A.filter (fun v => d v = true))
      ((S \ A).filter (fun v => d v = true)) :=
    Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← Finset.card_union_of_disjoint dis, ← Finset.filter_union, Finset.union_sdiff_self_eq_union]

private theorem Valid.solves_split (A : Finset V) (sub : A ⊆ S) (c : V → Bool) (hc)
    {a : Solution V} (ha : Valid G S k a) : Solves (split G S A c hc) k := by
  let d := fun u => decide (u ∈ a.deleted)
  have eq : S.filter (fun v => d v = true) = a.deleted := by
    ext v
    simp only [Finset.mem_filter, d, decide_eq_true_eq]
    exact ⟨And.right, fun hv => ⟨ha.1 hv, hv⟩⟩
  have good u v (e : G.Adj u v) (hu : u ∈ S) (hv : v ∈ S)
      (du : d u = false) (dv : d v = false) : a.color u ≠ a.color v :=
    ha.2.2 u v e hu hv (by simpa [d] using du) (by simpa [d] using dv)
  refine ⟨⟨fun u => d u, fun u => a.color u, fun v => d v, fun v => a.color v⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [cost_split G S A, Finset.union_eq_right.mpr sub, eq]
    exact ha.2.1
  · exact fun u v e => good u v e (sub u.property) (sub v.property)
  · exact fun u v e => good u v e (Finset.mem_sdiff.mp u.property).1
      (Finset.mem_sdiff.mp v.property).1
  · exact fun u v e => good u v e (sub u.property) (Finset.mem_sdiff.mp v.property).1

/-- Combining a feasible assignment gives a solution on the whole current prefix. -/
theorem Good.valid_assemble (A : Finset V) (base : V → Bool) (hc)
    {a : Assignment ↥A ↥(S \ A)} (ha : Good (split G S A base hc) k a) :
    Valid G S k (assemble S A a) := by
  obtain ⟨d, c, x, t⟩ := a
  obtain ⟨hb, hi, ho, he⟩ := ha
  dsimp only at hb hi ho he
  refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
  · have h := cost_split G S A base hc (join S A d x)
    simp only [join_left, join_right] at h
    refine le_trans ?_ (h.symm.le.trans hb)
    exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right)
  · intro u v e hu hv du dv
    have liveu : join S A d x u = false := by simpa [assemble, hu] using du
    have livev : join S A d x v = false := by simpa [assemble, hv] using dv
    suffices h : join S A c t u ≠ join S A c t v by simpa [assemble, hu, hv] using h
    by_cases eu : u ∈ A <;> by_cases ev : v ∈ A <;>
      simp only [join, Finset.mem_sdiff, hu, hv, eu, ev, true_and, not_false_eq_true,
        dite_true, dite_false] at liveu livev ⊢
    · exact hi _ _ e liveu livev
    · exact he _ _ e liveu livev
    · exact (he ⟨v, ev⟩ ⟨u, Finset.mem_sdiff.mpr ⟨hu, eu⟩⟩ e.symm livev liveu).symm
    · exact ho _ _ e liveu livev

/-- Compression at this boundary preserves feasibility at the given budget. -/
theorem split_iff (A : Finset V) (sub : A ⊆ S) (c : V → Bool) (hc) :
    Solves (split G S A c hc) k ↔ ∃ a, Valid G S k a := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨assemble S A a, ha.valid_assemble A c hc⟩
  · rintro ⟨a, ha⟩
    exact ha.solves_split A sub c hc

omit [LinearOrder V] in
theorem Valid.enlarge [DecidableEq V] {a : Solution V} (ha : Valid G S k a) (v : V) :
    Valid G (insert v S) (k + 1) ⟨insert v a.deleted, a.color⟩ := by
  refine ⟨Finset.insert_subset_insert v ha.1,
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ha.2.1 1), ?_⟩
  intro u w e hu hw du dw
  simp only [Finset.mem_insert, not_or] at du dw
  exact ha.2.2 u w e ((Finset.mem_insert.mp hu).resolve_left du.1)
    ((Finset.mem_insert.mp hw).resolve_left dw.1) du.2 dw.2

/-- A certified answer for a prefix. -/
structure Result (G : SimpleGraph V) (S : Finset V) (k : ℕ) where
  /-- A feasible witness if one exists. -/
  found : Option (Solution V)
  /-- Every returned witness is valid. -/
  sound : ∀ a, found = some a → Valid G S k a
  /-- A negative answer rules out every feasible witness. -/
  complete : found = none → ¬ ∃ a, Valid G S k a

namespace Result

/-- Return a valid prefix solution. -/
@[expose] def yes (a : Solution V) (ha : Valid G S k a) : Result G S k :=
  ⟨some a, fun _ eq => Option.some.inj eq ▸ ha, by simp⟩

/-- Return a certificate of infeasibility. -/
@[expose] def no (ha : ¬ ∃ a, Valid G S k a) : Result G S k :=
  ⟨none, by simp, fun _ => ha⟩

omit [LinearOrder V] in
theorem isSome_iff (r : Result G S k) :
    r.found.isSome = true ↔ ∃ a, Valid G S k a := by
  cases h : r.found with
  | none => simpa using r.complete h
  | some a => simpa using (show ∃ a, Valid G S k a from ⟨a, r.sound a h⟩)

end Result

/-- Either the enlarged solution still fits or its size is exactly k + 1. -/
@[expose] def advance (o : Oracle) (ok : Correct o) (G : SimpleGraph V) [dec : DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (a : Solution V) (ha : Valid G S k a) (v : V) :
    Result G (insert v S) k :=
  let T := insert v S
  let A := insert v a.deleted
  have enlarged : Valid G T (k + 1) ⟨A, a.color⟩ := ha.enlarge v
  if h : A.card ≤ k then
    .yes ⟨A, a.color⟩ ⟨enlarged.1, h, enlarged.2.2⟩
  else
    have hc : ∀ u w, G.Adj u w → u ∈ T \ A → w ∈ T \ A → a.color u ≠ a.color w := by
      intro u w e hu hw
      exact enlarged.2.2 u w e (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hw).1
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hw).2
    let I := split G T A a.color hc
    letI : DecidableRel I.inside := fun u w => dec u w
    letI : DecidableRel I.cross := fun u w => dec u w
    letI : DecidableRel I.outside := fun u w => dec u w
    have size : Fintype.card ↥A = k + 1 := by
      rw [Fintype.card_coe]
      have h' : A.card ≤ k + 1 := enlarged.2.1
      omega
    have spec := ok _ _ I k (enumerates_split _ _ _ _ _) size
    match eq : o _ _ I k with
    | some b => .yes (assemble T A b)
        ((spec.1 b eq).valid_assemble A a.color hc)
    | none => .no (fun yes => spec.2 eq ((split_iff A enlarged.1 a.color hc).mpr yes))

/-- Process the tail first. A failed tail rules out the enlarged graph by restriction. -/
@[expose] def prefixes (o : Oracle) (ok : Correct o) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : (vs : List V) → Result G vs.toFinset k
  | [] => .yes ⟨∅, fun _ => false⟩ (by simp [Valid])
  | v :: vs =>
    let r := prefixes o ok G k vs
    have h : Result G (v :: vs).toFinset k = Result G (insert v vs.toFinset) k := by simp
    Eq.mpr h <|
      match e : r.found with
      | none => .no (by
          rintro ⟨a, ha⟩
          exact r.complete e ⟨_, ha.restrict (Finset.subset_insert _ _)⟩)
      | some a => advance o ok G k vs.toFinset a (r.sound a e) v

/-- Search and decision for a finite, ordered presentation of a simple graph.
When k is zero, a successful answer must itself color the full graph. -/
@[expose] def solve [Fintype V] (o : Oracle) (ok : Correct o) (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : Result G Finset.univ k :=
  if h : Fintype.card V ≤ k then
    .yes ⟨Finset.univ, fun _ => false⟩ (by simp [Valid, h])
  else
    let r := prefixes o ok G k ((Finset.univ : Finset V).sort (· ≤ ·))
    Eq.mp (by simp only [Finset.sort_toFinset]) r

/-- Given a correct compressor, the search succeeds exactly when the graph has
a transversal of size at most the budget. -/
theorem solve_iff [Fintype V] (o : Oracle) (ok : Correct o)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (solve o ok G k).found.isSome = true ↔ ∃ D : Finset V, D.card ≤ k ∧
      (G.induce {u | u ∉ D}).IsBipartite := by
  rw [Result.isSome_iff]
  simp only [Solution.exists_iff, valid_iff_bipartite, Finset.subset_univ, true_and]
  refine exists_congr fun D => ?_
  have eq : {u | u ∈ (Finset.univ : Finset V) ∧ u ∉ D} = {u | u ∉ D} := by ext; simp
  rw [eq]

end Cslib.Complexity.OCT.Iterative
