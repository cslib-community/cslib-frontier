/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PRAM.Block
public import CslibFrontier.Computability.PRAM.Specification
public import Mathlib.Logic.Relation
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# Synchronous component labeling of flagged edges

The labeler accepts a current partition as an idempotent map to vertex IDs.
It computes the components of the representative edges and enabled input edges.
The final labeler snapshot agrees with the initial one outside the label
column and scratch. A fresh call on an ordinary edge list first initializes
both labels and edge flags, enabling every edge.

## Main results

* `Layout.initialize_spec` sets the labels to identity and enables every edge
  in at most eight steps and `O(n + e + 1)` work for *n* vertices and *e* edges.
* `Backend.run_from_edges` turns these input columns into a flat map whose kernel
  is the equivalence closure of the edge list. `initializationLimit` is added
  once to the backend's bound.
-/

public section

namespace Cslib.PRAM.ComponentLabeling

open Relation
open WordRAM (Fits)

variable {n e M P w : ℕ}

/-- Address blocks for vertices and indexed edge records. -/
structure Layout (n e M : ℕ) where
  /-- The current labels, overwritten with the resulting flat labels. -/
  labels : Block n M
  /-- The source vertex ID of each edge. -/
  left : Block e M
  /-- The target vertex ID of each edge. -/
  right : Block e M
  /-- Whether each edge participates in component labeling. -/
  flags : Block e M

/-- The label column represents an idempotent representative map. -/
@[expose] def Layout.ReadsFlatLabels (layout : Layout n e M) (memory : Memory M w)
    (label : Fin n → Fin n) : Prop :=
  (∀ i, (memory (layout.labels.cell i)).val = (label i).val) ∧ ∀ i, label (label i) = label i

/-- Each edge record holds two vertex IDs and a Boolean flag. -/
@[expose] def Layout.ValidEdges (layout : Layout n e M) (memory : Memory M w) : Prop :=
  ∀ j, (memory (layout.left.cell j)).val < n ∧ (memory (layout.right.cell j)).val < n ∧
    (memory (layout.flags.cell j)).val ≤ 1

/-- An edge is enabled when its flag is one. -/
@[expose] def Layout.EnabledEdge (layout : Layout n e M) (memory : Memory M w)
    (a b : Fin n) : Prop :=
  ∃ j, (memory (layout.flags.cell j)).val = 1 ∧ (memory (layout.left.cell j)).val = a.val ∧
    (memory (layout.right.cell j)).val = b.val

/-- A fixed machine program that labels the components of a flagged edge list and
the edges from each vertex to its current representative. -/
structure Backend (layout : Layout n e M) (scratch : Set (Fin M)) (rule : WriteRule)
    (P w : ℕ) where
  /-- The component-labeling code. -/
  code : Program P
  /-- A bound on time, work and live words for every valid input. -/
  limit : Usage
  /-- The returned flat labels represent exactly the new components. -/
  correct : ∀ {memory : Memory M w} {label : Fin n → Fin n},
    Fits w M → layout.ReadsFlatLabels memory label → layout.ValidEdges memory →
    code.FramedSpec rule memory (Set.range layout.labels.cell ∪ scratch) limit
      (fun after => ∃ next, layout.ReadsFlatLabels after next ∧
        Setoid.ker next = EqvGen.setoid (fun a b => label a = b ∨ layout.EnabledEdge memory a b))

/-- Initialize from an ordinary edge list by writing identity labels and all-one flags. -/
def Layout.initialize (layout : Layout n e M) : Program P :=
  (Program.stage (layout.labels.write fun i => .literal i.val)).seq
    (Program.stage (layout.flags.write fun _ => .literal 1))

/-- The bound for both initialization stages, including their barriers. -/
@[expose] def initializationLimit (n e M : ℕ) : Usage :=
  (⟨4, 1 + n * 3, M + n * 2⟩ : Usage).thenDo ⟨4, 1 + e * 3, M + e * 2⟩

/-- The initialization writes identity labels and enables every edge, leaving the
two endpoint columns intact. -/
theorem Layout.initialize_spec (layout : Layout n e M) (hVertices : n ≤ P) (hEdges : e ≤ P)
    (width : Fits w M) (rule : WriteRule) (memory : Memory M w)
    (separate : Disjoint (Set.range layout.labels.cell) (Set.range layout.flags.cell))
    (endpoints : Disjoint (Set.range layout.labels.cell ∪ Set.range layout.flags.cell)
      (Set.range layout.left.cell ∪ Set.range layout.right.cell)) :
    (layout.initialize : Program P).FramedSpec rule memory
      (Set.range layout.labels.cell ∪ Set.range layout.flags.cell) (initializationLimit n e M)
      (fun after => layout.ReadsFlatLabels after id ∧ ∀ j,
        (after (layout.flags.cell j)).val = 1 ∧
          after (layout.left.cell j) = memory (layout.left.cell j) ∧
          after (layout.right.cell j) = memory (layout.right.cell j)) := by
  have hVertex (i : Fin n) : Fits w i.val := width.of_le <|
    (Nat.le_add_left _ _).trans (layout.labels.cell i).isLt.le
  have hFlag (j : Fin e) : Fits w 1 := width.of_le <| by
    have := j.isLt
    have := layout.flags.bounds
    omega
  obtain ⟨first, run₁, frame₁, cost₁, hLabels⟩ :=
    layout.labels.write_spec hVertices (fun _ => Fin.val_lt_of_le _ width.le)
      (fun i => Evaluates.literal memory (hVertex i)) rule
  obtain ⟨out, run₂, frame₂, cost₂, hFlags⟩ :=
    layout.flags.write_spec hEdges (fun _ => Fin.val_lt_of_le _ width.le)
      (fun j => Evaluates.literal first.memory (hFlag j)) rule
  have frame := frame₁.union frame₂
  refine ⟨_, Program.run_seq run₁ run₂, frame, Usage.thenDo_mono cost₁ cost₂,
    ⟨?_, fun _ => rfl⟩, ?_⟩
  · intro i
    rw [frame₂.eqOn separate.symm ⟨i, rfl⟩]
    exact hLabels i
  · intro j
    exact ⟨hFlags j,
      frame.eqOn endpoints (Or.inl ⟨j, rfl⟩),
      frame.eqOn endpoints (Or.inr ⟨j, rfl⟩)⟩

/-- Starting with identity labels and all-one flags gives the components
of the original unflagged edge list. -/
theorem Backend.run_from_edges {layout : Layout n e M} {scratch : Set (Fin M)}
    {rule : WriteRule} (backend : Backend layout scratch rule P w)
    (hVertices : n ≤ P) (hEdges : e ≤ P) (width : Fits w M) (memory : Memory M w)
    (separate : Disjoint (Set.range layout.labels.cell) (Set.range layout.flags.cell))
    (endpoints : Disjoint (Set.range layout.labels.cell ∪ Set.range layout.flags.cell)
      (Set.range layout.left.cell ∪ Set.range layout.right.cell))
    (bounded : ∀ j, (memory (layout.left.cell j)).val < n ∧
      (memory (layout.right.cell j)).val < n) :
    (layout.initialize.seq backend.code).FramedSpec rule memory
      (Set.range layout.labels.cell ∪ Set.range layout.flags.cell ∪ scratch)
      ((initializationLimit n e M).thenDo backend.limit)
      (fun after => ∃ next, layout.ReadsFlatLabels after next ∧
        Setoid.ker next = EqvGen.setoid (fun a b => ∃ j,
          (memory (layout.left.cell j)).val = a.val ∧
            (memory (layout.right.cell j)).val = b.val)) := by
  have initialized := layout.initialize_spec hVertices hEdges width rule memory separate endpoints
  refine (initialized.seq (right := Set.range layout.labels.cell ∪ scratch) ?_).mono ?_
    le_rfl (fun {_} h => h)
  · intro prepared hp
    obtain ⟨labels, edges⟩ := hp
    have valid : layout.ValidEdges prepared := by
      intro j
      obtain ⟨flag, left, right⟩ := edges j
      rw [flag, left, right]
      exact ⟨(bounded j).1, (bounded j).2, le_rfl⟩
    refine (backend.correct width labels valid).map ?_
    rintro after ⟨next, reads, components⟩
    refine ⟨next, reads, components.trans ?_⟩
    have edge (a b : Fin n) : layout.EnabledEdge prepared a b ↔ ∃ j,
        (memory (layout.left.cell j)).val = a.val ∧ (memory (layout.right.cell j)).val = b.val := by
      simp only [Layout.EnabledEdge, (fun j => (edges j).1), (fun j => (edges j).2.1),
        (fun j => (edges j).2.2), true_and]
    refine le_antisymm (Setoid.eqvGen_le ?_) (Setoid.eqvGen_le ?_)
    · rintro a b (h | h)
      · subst b
        exact EqvGen.refl _
      · exact EqvGen.rel _ _ ((edge a b).mp h)
    · intro a b h
      exact EqvGen.rel _ _ (.inr ((edge a b).mpr h))
  · rintro a (h | h)
    · exact .inl h
    · exact h.elim (fun h => .inl (.inl h)) Or.inr

end Cslib.PRAM.ComponentLabeling
