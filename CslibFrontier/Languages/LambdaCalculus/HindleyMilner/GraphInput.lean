/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Pool
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ResolvedRows

/-!
# Preparing a region for the binary solver

The descriptor table of the inputs occupies a prefix of the solver's rows.
The remaining rows contain the scope-resolved term, one row per occurrence.
An unused descriptor of a previous solve need not occur in any source type.
The proof therefore works directly with the numerical constraints.

## Main results

* `Pool.prepare_spec` certifies the executable table construction.
* `Pool.assignment_iff` reads a solution as a simultaneous type assignment of
  the region and a compatible valuation of the supplied descriptors.
* `Pool.solution_iff` projects this result to the root.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open LocallyNameless.Untyped ScopedRow

/-- The solver input for one type vertex at the given row addresses. -/
@[expose] def Arrows.row {n N : ℕ} (edges : Arrows n) (atRow : Fin n → Fin N) (i : Fin n) :
    ScopedRow N :=
  match edges i with
  | none => .leaf (atRow i)
  | some (a, c) => .arrow (atRow a) (atRow c)

namespace Pool

universe u v

variable {Base : Type u} {X : Type v} {n : ℕ} {t : Term Empty}

private def initial (p : Pool) (l : ℕ) :
    Fin (p.size + l) → ScopedRow (p.size + l) :=
  Fin.addCases
    (p.edges.row (Fin.castAdd l))
    (fun i => .leaf (i.natAdd p.size))

/-- Populate the input table. The resolver uses distinct rows after the input
descriptors and points to each call's own root. -/
def prepare (p : Pool) (t : Term Empty) : Option (ResolvedLayout.Input (p.size + t.nodeCount)) :=
  ResolvedLayout.resolve (p.roots.map (Fin.castAdd t.nodeCount)) t
    (List.ofFn (Fin.natAdd p.size : Fin t.nodeCount → _)) (p.initial t.nodeCount)

/-- The term rows and the input prefix are disjoint and account for the table. -/
structure Layout (p : Pool) (t : Term Empty)
    (data : ResolvedLayout.Input (p.size + t.nodeCount)) where
  /-- The scope has one entry per use. -/
  src : ResolvedLayout data.rows (p.roots.map (Fin.castAdd t.nodeCount)) data.root t
  /-- Resolved term rows are consecutive, in preorder. -/
  preorder : src.preorder = List.ofFn (Fin.natAdd p.size : Fin t.nodeCount → _)
  /-- Type rows preserve the input descriptors. -/
  graph : ∀ i : Fin p.size, data.rows (i.castAdd t.nodeCount) =
    p.edges.row (Fin.castAdd t.nodeCount) i

variable {p : Pool} {data : ResolvedLayout.Input (p.size + t.nodeCount)}

theorem Layout.order (lay : p.Layout t data) :
    (lay.src.preorder ++ (List.finRange p.size).map (Fin.castAdd t.nodeCount)).Perm
      (List.finRange (p.size + t.nodeCount)) := by
  rw [lay.preorder]
  exact ResolvedLayout.split_rows p.size t.nodeCount

theorem Layout.port_eq {p : Pool} {u : Term Empty}
    {data : ResolvedLayout.Input (p.size + u.nodeCount)}
    (lay : p.Layout u data) (s : TypeSlot u) :
    (lay.src.ports s).val = 2 * p.size + TypeSlot.position 0 s := by
  rw [← TypeSlot.add_position, Nat.add_zero]
  apply ResolvedLayout.ports_position
  rw [lay.preorder, List.map_ofFn]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem_range', Fin.natAdd]

theorem prepare_spec (ok : t.LcAt p.roots.length) :
    ∃ data, p.prepare t = some data ∧ Nonempty (p.Layout t data) := by
  let first := (List.finRange p.size).map (Fin.castAdd t.nodeCount)
  let rest := List.ofFn (Fin.natAdd p.size : Fin t.nodeCount → _)
  have perm : (rest ++ first).Perm (List.finRange (p.size + t.nodeCount)) :=
    ResolvedLayout.split_rows p.size t.nodeCount
  obtain ⟨unique, _, apart⟩ := List.nodup_append'.mp (perm.nodup_iff.mpr (List.nodup_finRange _))
  have free : t.fv = ∅ := Finset.eq_empty_of_forall_notMem fun x => nomatch x
  have indices : t.LcAt (p.roots.map (Fin.castAdd t.nodeCount)).length := by simpa
  obtain ⟨rows, root, src, ran, pre, keep⟩ := ResolvedLayout.resolve_spec free indices
    rest unique List.length_ofFn (p.initial t.nodeCount)
  refine ⟨⟨rows, root⟩, ?_, ⟨⟨src, pre, ?_⟩⟩⟩
  · exact ran
  · intro i
    have h : i.castAdd t.nodeCount ∈ first := List.mem_map_of_mem (List.mem_finRange i)
    change rows _ = _
    rw [keep _ (List.disjoint_right.mp apart h), initial, Fin.addCases_left]

private theorem initial_iff (lay : p.Layout t data)
    {τ : Fin (2 * (p.size + t.nodeCount)) → Mono Base X} :
    (∀ i : Fin p.size, ((data.rows (i.castAdd t.nodeCount)).constraint
      (i.castAdd t.nodeCount)).Holds τ) ↔
      p.edges.Holds (τ ∘ binderPort ∘ Fin.castAdd t.nodeCount) ∧
      ∀ i, p.edges i = none → τ (resultPort (i.castAdd t.nodeCount)) =
        τ (binderPort (i.castAdd t.nodeCount)) := by
  constructor
  · intro h
    constructor
    · intro i j k eq
      simpa only [lay.graph, Arrows.row, eq, constraint, TypeConstraint.Holds] using! h i
    · intro i eq
      simpa only [lay.graph, Arrows.row, eq, leaf, constraint, TypeConstraint.Holds] using! h i
  · rintro ⟨edges, leaves⟩ i
    rw [lay.graph, Arrows.row]
    cases eq : p.edges i with
    | none => exact leaves _ eq
    | some pair =>
      obtain ⟨j, k⟩ := pair
      exact edges i j k eq

/-- Combine a valuation of the supplied graph with a compatible source
assignment. Every numerical port gets a type from one of these two inputs. -/
theorem Layout.extend (lay : p.Layout t data)
    {σ : Fin p.size → Mono Base X} (edge : p.edges.Holds σ)
    {ann : TypeAssignment (Base ⊕ X) t} (valid : ann.Satisfies [] (p.roots.map σ)) :
    ∃ τ, (∀ i, ((data.rows i).constraint i).Holds τ) ∧
      τ ∘ lay.src.ports = ann.atSlot ∧
      ∀ q, (∃ s, τ q = ann.atSlot s) ∨ ∃ i, τ q = σ i := by
  let first := (List.finRange p.size).map (Fin.castAdd t.nodeCount)
  obtain ⟨uniq, _, apart⟩ := List.nodup_append'.mp
    (lay.order.nodup_iff.mpr (List.nodup_finRange _))
  let outer := Fin.addCases (motive := fun _ : Fin (p.size + t.nodeCount) => Mono Base X)
    σ (fun _ => ann.root)
  have scopeOK : p.roots.map (Fin.castAdd t.nodeCount) ⊆ first :=
    List.map_subset _ (fun _ _ => List.mem_finRange _)
  have ok : ann.Satisfies [] ((p.roots.map (Fin.castAdd t.nodeCount)).map outer) := by
    simpa [outer, Function.comp_def] using valid
  obtain ⟨τ, slots, both, source, used⟩ := lay.src.extend_assignment uniq apart scopeOK outer ann ok
  have values (i : Fin p.size) :
      τ (resultPort (i.castAdd t.nodeCount)) = σ i ∧
      τ (binderPort (i.castAdd t.nodeCount)) = σ i := by
    simpa only [outer, Fin.addCases_left] using both (i.castAdd t.nodeCount)
      (List.mem_map_of_mem (List.mem_finRange i))
  refine ⟨τ, fun i => ?_, funext slots, fun q => ?_⟩
  · rcases List.mem_append.mp (lay.order.symm.subset (List.mem_finRange i)) with hi | hi
    · exact source _ hi
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hi
      refine (initial_iff (τ := τ) lay).mpr ⟨?_, fun j _ => (values j).1.trans (values j).2.symm⟩ i
      rw [show τ ∘ binderPort ∘ Fin.castAdd t.nodeCount = σ from funext fun i => (values i).2]
      exact edge
  · rcases used q with pos | ⟨i, hi, eq⟩
    · exact .inl pos
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      exact .inr ⟨j, by simpa only [outer, Fin.addCases_left] using eq⟩

/-- Restriction of a numerical solution to the copied input values and
syntax slots. Both projections use the very same valuation. -/
theorem Layout.restrict (lay : p.Layout t data)
    {τ : Fin (2 * (p.size + t.nodeCount)) → Mono Base X}
    (sol : ∀ i, ((data.rows i).constraint i).Holds τ) :
    let σ := τ ∘ binderPort ∘ Fin.castAdd t.nodeCount
    p.edges.Holds σ ∧
      (TypeAssignment.ofSlots t (τ ∘ lay.src.ports)).Satisfies [] (p.roots.map σ) := by
  have prefixOK := (initial_iff (τ := τ) lay).mp (fun _ => sol _)
  have src := (lay.src.satisfies_iff_source_solves τ).mpr (fun i _ => sol i)
  refine ⟨prefixOK.1, ?_⟩
  simpa only [List.map_map] using! src

/-- The entire source annotation shares the same interpretation of every
callee. A choice of input types need only satisfy the copied graphs. -/
theorem assignment_iff (lay : p.Layout t data) (ann : TypeAssignment (Base ⊕ X) t) :
    (∃ τ, (∀ i, ((data.rows i).constraint i).Holds τ) ∧
      TypeAssignment.ofSlots t (τ ∘ lay.src.ports) = ann) ↔
      ∃ ts, p.Admits ts ∧ ann.Satisfies [] ts := by
  constructor
  · rintro ⟨τ, sol, rfl⟩
    obtain ⟨edge, src⟩ := lay.restrict sol
    exact ⟨_, ⟨_, edge, rfl⟩, src⟩
  · rintro ⟨ts, ⟨σ, edge, rfl⟩, valid⟩
    obtain ⟨τ, sol, ports, _⟩ := lay.extend edge valid
    exact ⟨τ, sol, by rw [ports, TypeAssignment.ofSlots_atSlot]⟩

theorem solution_iff (lay : p.Layout t data) {a : Mono Base X} :
    (∃ τ : Fin (2 * (p.size + t.nodeCount)) → Mono Base X,
      (∀ i, ((data.rows i).constraint i).Holds τ) ∧ τ (resultPort data.root) = a) ↔
      ∃ ts, p.Admits ts ∧ HasAssignment [] ts t a := by
  constructor
  · rintro ⟨τ, sol, rfl⟩
    obtain ⟨_, ok, src⟩ := (assignment_iff (Base := Base) (X := X) lay _).mp ⟨τ, sol, rfl⟩
    refine ⟨_, ok, _, ?_, src⟩
    rw [TypeAssignment.ofSlots_root, Function.comp_apply, lay.src.ports_result]
  · rintro ⟨ts, ok, ann, rfl, valid⟩
    obtain ⟨τ, sol, rfl⟩ := (assignment_iff lay ann).mpr ⟨_, ok, valid⟩
    refine ⟨τ, sol, ?_⟩
    rw [TypeAssignment.ofSlots_root, Function.comp_apply, lay.src.ports_result]

end Pool

end Cslib.LambdaCalculus.HindleyMilner
