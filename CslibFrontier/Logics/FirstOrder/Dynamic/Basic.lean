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

A static query is asked once about a fixed structure. In the dynamic setting the structure changes
by one tuple at a time, and the query must be answered after every change. A *dynamic first-order
program* stores auxiliary relations next to the input. At each change it replaces every auxiliary
relation by a relation that a first-order formula defines from the changed tuple, the old input and
the old auxiliary relations. A first-order formula then reads the answer from the new state. So
first-order logic only has to repair the answer, and it can use the work of the earlier steps.

`DynFO` is the class of queries that such a program answers correctly after every list of changes
that starts with empty relations. It follows the definition of Datta, Kulkarni, Mukherjee,
Schwentick and Zeume [Datta et al., §3.1, pp. 7–9][DattaEtAl2018]. The conventions are as follows.

* The universe is an arbitrary finite type, possibly empty, and it does not change. One program
  serves all universes.
* A change inserts or deletes one tuple. It may insert a tuple that is present or delete one that is
  absent. The update formulas can read in the old input whether the tuple was present.
* All update formulas read the state before the change, and all auxiliary relations are replaced
  at once.
* At the start, the input relations and the auxiliary relations are empty.
* There is no built-in order and no built-in arithmetic.
* The input vocabulary consists of relation symbols. The source also allows constant symbols.
* The answer is read by a formula, which must be correct also before the first change. The source
  has a designated auxiliary relation in its place, which must be correct after each nonempty list
  of changes; its footnote 3 (p. 8) names the formula as the alternative.

The class Dyn-FO that Patnaik and Immerman introduced
[Patnaik and Immerman, §3.1, p. 6][PatnaikImmerman1997] consists of Boolean queries on nonempty
universes, and its programs are more powerful. There the formulas can use a built-in order and the
relation `BIT` (§2, p. 3), the initial auxiliary relations are computed by first-order formulas from
the size of the universe, and requests can also set constants. The built-in relations make a
difference. With `BIT` a first-order sentence says whether the number of
elements is even, and no program of the kind defined here answers this query
[Datta et al., p. 21][DattaEtAl2018].

## Main definitions

* `Cslib.Logic.FO.Dynamic.Change`, `Cslib.Logic.FO.Dynamic.Change.apply`,
  `Cslib.Logic.FO.Dynamic.inputAfter`: changes of one tuple and their effect on a structure.
* `Cslib.Logic.FO.Dynamic.Program`, `Cslib.Logic.FO.Dynamic.Program.step`,
  `Cslib.Logic.FO.Dynamic.Program.runFrom`: dynamic programs and their runs.
* `Cslib.Logic.FO.Dynamic.Program.MaintainsOn`: a program answers a query after every list of
  changes in a given set, from a given initial state.
* `Cslib.Logic.FO.Dynamic.DynFO`: the class DynFO.

## Main results

* `Cslib.Logic.FO.Dynamic.Program.MaintainsOn.of_invariant`: a property of states that every
  allowed change preserves, and that makes the answer correct, proves a program correct.

## References

* [S. Datta, R. Kulkarni, A. Mukherjee, T. Schwentick, T. Zeume,
  *Reachability is in DynFO*][DattaEtAl2018]
* [S. Patnaik, N. Immerman, *Dyn-FO: A Parallel, Dynamic Complexity Class*][PatnaikImmerman1997]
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

/-- A `k`-ary query: a set of `k`-tuples for each structure. Membership in `DynFO` depends only on
the values at finite structures. Closure under isomorphisms, which the source requires
[Datta et al., §2.1, p. 6][DattaEtAl2018], is not part of the definition. If `L` has finitely many
symbols, the members of `DynFO` have this property on finite structures. -/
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
The set `H` of allowed lists can express a promise about the changes, for example that the input is
an acyclic graph at every time. -/
def MaintainsOn (q : Query.{u, v, w} L k) (s : State L Aux A) (H : Set (List (Change L A))) :
    Prop :=
  ∀ ds ∈ H, ∀ x : Fin k → A,
    (P.runFrom s ds).Holds P.answer x ↔ x ∈ @q A (inputAfter s.input ds)

/-- A program does not influence its input. -/
private theorem input_runFrom (s : State L Aux A) (ds : List (Change L A)) :
    (P.runFrom s ds).input = inputAfter s.input ds := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => exact ih (P.step s d)

/-- **The invariant rule.** A program answers `q` after every allowed list of changes if some
property `Inv` of states holds initially, is preserved by each allowed change, and makes the answer
formula correct. Each initial part of an allowed list must be allowed. -/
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

/-- The class DynFO of `k`-ary queries: some program with finitely many auxiliary relations answers
the query on every finite universe, after every list of changes that starts with empty input and
auxiliary relations [Datta et al., §3.1][DattaEtAl2018]. The formulas have no built-in order, in
contrast to [Patnaik and Immerman, §2][PatnaikImmerman1997].

The definition is meant for input vocabularies `L` with finitely many relation symbols. A program
has one update formula for each kind of change, each input symbol and each auxiliary symbol. So for
infinitely many input symbols it is an infinite object, and the class can then contain queries that
are not computable. -/
def DynFO (L : Language.{u, v}) [L.IsRelational] (k : ℕ) : Set (Query.{u, v, w} L k) :=
  {q | ∃ (Aux : Language.{0, 0}) (_ : Aux.IsRelational) (_ : Finite (Σ n, Aux.Relations n))
    (P : Program L Aux k), ∀ (A : Type w) [Finite A],
      P.MaintainsOn q ⟨noFacts L A, noFacts Aux A⟩ Set.univ}

end Cslib.Logic.FO.Dynamic
