/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.ModelTheory.Semantics

/-!
# Dynamic first-order programs and the class DynFO
-/

@[expose] public section

open FirstOrder Language

namespace Cslib.Logic.FO.Dynamic

universe u v w

/-- The two kinds of changes of a database: a tuple enters a relation or leaves it. -/
inductive Op
  /-- Add a tuple to a relation. -/
  | insert
  /-- Remove a tuple from a relation. -/
  | delete

/-- A change of a structure with universe `A`: the insertion of one tuple into one relation, or its
deletion. Inserting a tuple that is present, or deleting one that is absent, is allowed. -/
structure Change (L : Language.{u, v}) (A : Type w) where
  /-- Insertion or deletion. -/
  op : Op
  /-- The arity of the changed relation. -/
  {arity : ℕ}
  /-- The symbol of the changed relation. -/
  rel : L.Relations arity
  /-- The tuple that is inserted or deleted. -/
  tuple : Fin arity → A

/-- A dynamic program for input structures over `L` and a `k`-ary query, with auxiliary relations
over `Aux`. For each kind of change, each input symbol `R` and each auxiliary symbol `T` it has one
first-order formula. The formula defines the new relation `T` from the tuple of the change (the
variables on the left) and the input and auxiliary relations before the change. -/
structure Program (L : Language.{u, v}) (Aux : Language.{0, 0}) (k : ℕ) where
  /-- The update formulas. -/
  update : Op → ∀ {n : ℕ}, L.Relations n → ∀ {m : ℕ}, Aux.Relations m →
    (L.sum Aux).Formula (Fin n ⊕ Fin m)
  /-- The formula that reads the answer to the query from the current state. -/
  answer : (L.sum Aux).Formula (Fin k)

/-- A state of a dynamic program: an input structure and auxiliary relations on one universe. -/
structure State (L : Language.{u, v}) (Aux : Language.{0, 0}) (A : Type w) where
  /-- The input structure. -/
  input : L.Structure A
  /-- The auxiliary relations. -/
  aux : Aux.Structure A

/-- A `k`-ary query: a set of `k`-tuples for each structure. Only its values on finite structures
matter for `DynFO`. -/
abbrev Query (L : Language.{u, v}) (k : ℕ) :=
  ∀ (A : Type w) [L.Structure A], Set (Fin k → A)

variable {L : Language.{u, v}} {Aux : Language.{0, 0}} {A : Type w} {k : ℕ}

/-- The structure in which every relation is empty. -/
@[instance_reducible]
def noFacts (L : Language.{u, v}) [L.IsRelational] (A : Type w) : L.Structure A where
  funMap f := isEmptyElim f
  RelMap _ _ := False

/-- The structure after a change. -/
@[instance_reducible]
def Change.apply (d : Change L A) (I : L.Structure A) : L.Structure A where
  funMap := I.funMap
  RelMap {n} R x :=
    let fact : Σ m, L.Relations m × (Fin m → A) := ⟨n, R, x⟩
    match d.op with
    | .insert => I.RelMap R x ∨ fact = ⟨d.arity, d.rel, d.tuple⟩
    | .delete => I.RelMap R x ∧ fact ≠ ⟨d.arity, d.rel, d.tuple⟩

/-- The structure after a list of changes, the first one first. -/
@[instance_reducible]
def inputAfter (I : L.Structure A) (ds : List (Change L A)) : L.Structure A :=
  ds.foldl (fun I d => d.apply I) I

/-- The formula `φ` holds in the state `s` under the assignment `x`. -/
def State.Holds (s : State L Aux A) {α : Type*} (φ : (L.sum Aux).Formula α) (x : α → A) : Prop :=
  letI := s.input
  letI := s.aux
  φ.Realize x

namespace Program

variable [Aux.IsRelational] (P : Program L Aux k)

/-- One step of a program: the change is applied to the input, and all auxiliary relations are
replaced at once by the relations that the update formulas define in the old state. -/
def step (s : State L Aux A) (d : Change L A) : State L Aux A where
  input := d.apply s.input
  aux :=
    { funMap := fun f => isEmptyElim f
      RelMap := fun T x => s.Holds (P.update d.op d.rel T) (Sum.elim d.tuple x) }

/-- The state after a list of changes, the first one first. -/
def runFrom (s : State L Aux A) (ds : List (Change L A)) : State L Aux A :=
  ds.foldl P.step s

/-- From the state `s` on, `P` answers the query `q` correctly after every list of changes in `H`.
The initial state `s` and the allowed histories `H` are parameters. -/
def MaintainsOn (q : Query.{u, v, w} L k) (s : State L Aux A) (H : Set (List (Change L A))) :
    Prop :=
  ∀ ds ∈ H, ∀ x : Fin k → A,
    (P.runFrom s ds).Holds P.answer x ↔ x ∈ @q A (inputAfter s.input ds)

/-- A program does not influence its input. -/
theorem input_runFrom (s : State L Aux A) (ds : List (Change L A)) :
    (P.runFrom s ds).input = inputAfter s.input ds := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => exact ih (P.step s d)

/-- The invariant rule: -/
theorem MaintainsOn.of_invariant {P : Program L Aux k} {q : Query.{u, v, w} L k}
    {s : State L Aux A} {H : Set (List (Change L A))} (Inv : State L Aux A → Prop) (init : Inv s)
    (prefixes : ∀ ds d, ds ++ [d] ∈ H → ds ∈ H)
    (step : ∀ ds d, ds ++ [d] ∈ H → Inv (P.runFrom s ds) → Inv (P.step (P.runFrom s ds) d))
    (answer : ∀ s, Inv s → ∀ x, s.Holds P.answer x ↔ x ∈ @q A s.input) : P.MaintainsOn q s H := by
  intro ds hds
  rw [← P.input_runFrom]
  refine answer _ ?_
  induction ds using List.reverseRecOn with
  | nil => exact init
  | append_singleton ds d ih =>
    rw [runFrom, List.foldl_append]
    exact step ds d hds (ih (prefixes ds d hds))

end Program

/-- DynFO -/
def DynFO (L : Language.{u, v}) [L.IsRelational] (k : ℕ) : Set (Query.{u, v, w} L k) :=
  {q | ∃ (Aux : Language.{0, 0}) (_ : Aux.IsRelational) (_ : Finite (Σ n, Aux.Relations n))
    (P : Program L Aux k), ∀ (A : Type w) [Finite A],
      P.MaintainsOn q ⟨noFacts L A, noFacts Aux A⟩ Set.univ}

end Cslib.Logic.FO.Dynamic
