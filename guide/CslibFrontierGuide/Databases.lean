/-
Copyright (c) 2026 Ved Bhatawadekar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ved Bhatawadekar
-/
import VersoManual
import CslibFrontier.Databases.Relational.GYO

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Finite Relational Queries" =>
%%%
tag := "databases"
%%%

A database relation has finitely many rows even when its columns range over infinite types.
{name}`Cslib.Database.Row` assigns each attribute in a finite schema a value of its column type;
{name}`Cslib.Database.Table` is a finite set of these rows. Different columns can have different
value types. Duplicate rows have no multiplicity: these are set semantics, not SQL bag semantics.

```lean -show
open Cslib.Database
```

# Join and Semijoin
%%%
tag := "relational-joins"
%%%

{name}`Cslib.Database.join` combines pairs that agree on shared attributes.
Its result has the union of the input schemas. {name}`Cslib.Database.mem_join` characterizes
membership independently: both restrictions of a result row must belong to the input tables.
{name}`Cslib.Database.semijoin` only filters the left input, retaining a row when a compatible
right row exists. The result therefore keeps the left schema.

Consider tables on attributes `{0, 1}` and `{1, 2}`. The rows with shared value 20 match, while
the left row with shared value 99 is discarded. Values range over the infinite type `Nat`.

```lean
def leftSchema : Finset Nat := {0, 1}
def rightSchema : Finset Nat := {1, 2}

def leftRow (a b : Nat) : Row (fun _ : Nat => Nat) leftSchema :=
  fun i => if i.val = 0 then a else b

def rightRow (b c : Nat) : Row (fun _ : Nat => Nat) rightSchema :=
  fun i => if i.val = 1 then b else c

def leftTable : Table (fun _ : Nat => Nat) leftSchema :=
  {leftRow 10 20, leftRow 11 99}

def rightTable : Table (fun _ : Nat => Nat) rightSchema :=
  {rightRow 20 30}

example : semijoin leftTable rightTable = {leftRow 10 20} := by
  decide

example : join (semijoin leftTable rightTable) rightTable =
    join leftTable rightTable :=
  join_semijoin_left leftTable rightTable
```

The last proof applies a general identity: filtering away unmatched left rows cannot change the
join result. It does not depend on the particular natural-number values in this example.

An empty right input removes every left row. Disjoint schemas impose no equality conditions,
but a matching right row must still exist. The
[complete test client](https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/Databases/Relational.lean)
also checks these cases, nullary schemas, and heterogeneous column types.

# Join Trees and Yannakakis' Algorithm
%%%
tag := "yannakakis"
%%%

Joining many tables in an arbitrary order can build large intermediate results whose rows
disappear later. This motivates the algorithm: when the query has a join tree, semijoins first
remove every input row that contributes to no result. The theorems below concern the rows of the
input tables, not the sizes of intermediate joins.

A {name}`Cslib.Database.JoinTree` is built from single schemas by attaching child subtrees to the
root. Each attachment asks for a proof that attributes shared by the two parts lie in both
endpoint schemas. This is the running-intersection property:
{name}`Cslib.Database.JoinTree.preconnected_bag` shows that the nodes containing a given attribute
form a subgraph that is empty or connected, and
{name}`Cslib.Database.JoinTree.exists_iso_of_isTree` shows that every finite tree
with that property arises this way.

{name}`Cslib.Database.JoinTree.Tables` is the input of a query: one table for each node. It is
built along the tree, and its `table` field reads the table at a node.

```lean
abbrev pair : JoinTree leftSchema (leftSchema ∪ rightSchema) :=
  .attach (.leaf leftSchema) (.leaf rightSchema) (by decide)

def tables : pair.Tables (fun _ => Nat) :=
  .attach (.leaf leftTable) (.leaf {rightRow 20 30, rightRow 50 60})

example : (pair.reduce tables).table (.inl ()) = {leftRow 10 20} := by
  decide

example : (pair.reduce tables).table (.inr ()) = {rightRow 20 30} := by
  decide
```

{name}`Cslib.Database.JoinTree.reduce` filters parents by their children from the leaves up, then
children by their parents from the root down. Here it removes the unmatched row on each side.
{name}`Cslib.Database.JoinTree.mem_evaluate_reduce` states that joining the reduced tables returns
exactly the rows whose restriction to every node lies in that node's input table.
{name}`Cslib.Database.JoinTree.table_reduce` states that the table left at each node after the two
passes is exactly the projection of the full result.

# Can pairwise-consistent tables have an empty join?
%%%
tag := "relational-cyclic-join"
%%%

Yes. Every row may have a match in every other table separately, yet none of those
matches need agree on a single full row. Consider three tables on numeric attributes
`A = 0`, `B = 1`, `C = 2`, with the following rows:

* `R(A,B) = {(0,0), (1,1)}` (require `A = B`).
* `S(B,C) = {(0,0), (1,1)}` (require `B = C`).
* `T(A,C) = {(0,1), (1,0)}` (require `A ≠ C`).

Every value of each shared attribute is supported on both sides. All six directed semijoins
therefore leave their input tables unchanged. But the first two tables force `A = C`,
contradicting the third. The full natural join is empty. Dropping the third table restores
two full rows, `(0,0,0)` and `(1,1,1)`.

These are finite tables over `Nat`, not tables with an assumed two-element value domain.
The following example adapts the existing database test client. The row helper restricts a
three-coordinate assignment to a given schema.

```lean
def rowOn (S : Finset Nat) (a b c : Nat) : Row (fun _ : Nat => Nat) S :=
  S.restrict fun i => if i = 0 then a else if i = 1 then b else c

def r01 : Table (fun _ : Nat => Nat) {0, 1} :=
  {rowOn _ 0 0 0, rowOn _ 1 1 0}
def r12 : Table (fun _ : Nat => Nat) {1, 2} :=
  {rowOn _ 0 0 0, rowOn _ 0 1 1}
def r02 : Table (fun _ : Nat => Nat) {0, 2} :=
  {rowOn _ 0 0 1, rowOn _ 1 0 0}

example : semijoin r01 r12 = r01 ∧ semijoin r12 r01 = r12 ∧
    semijoin r01 r02 = r01 ∧ semijoin r02 r01 = r02 ∧
    semijoin r12 r02 = r12 ∧ semijoin r02 r12 = r02 ∧
    join (join r01 r12) r02 = ∅ := by decide

example : (join r01 r12).card = 2 := by decide
```

This is why the running-intersection condition matters in
{name}`Cslib.Database.JoinTree.table_reduce`. In a tree of tables with schemas
`{A,B}`, `{B,C}`, `{A,C}`, attribute `A` requires the first and third nodes to be adjacent
(the second lacks `A`), and similarly `B` and `C` require the other two edges.
Those three edges would form a cycle, not a tree. For a query that *does* have a join tree,
the two semijoin passes in the preceding section leave exactly the projections of the full
answer. In particular every surviving row extends to a full answer.

## How can we recognize acyclic queries?
%%%
tag := "relational-gyo-recognition"
%%%

The Graham–Yu–Ozsoyoglu (GYO) reduction tests the schemas, independently of their contents.
Think of a relation occurrence as removable when all attributes that it shares with the
remaining occurrences occur together in one other occurrence, its parent. Such a pair is
called an ear ({name}`Cslib.Database.IsEar`). Removing any ear preserves join-tree existence
in both directions ({name}`Cslib.Database.hasJoinTree_erase_iff_of_isEar`), and every finite
join tree with more than one node supplies an ear
({name}`Cslib.Database.exists_ear_of_isJoinTree`). If we reduce to a singleton, we can
reconstruct a join tree by attaching the removed ears in reverse order. Getting stuck with
more than one occurrence certifies that there is no join tree.

Compare the chain of schemas `{A,B}`, `{B,C}`, `{C,D}` with the earlier triangle.
Here the three relation occurrences have distinct indices of type `Fin 3`; repeated
schemas would still count as distinct occurrences.

```lean
def chainBag : Fin 3 → Finset Nat
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {2, 3}

def triangleBag : Fin 3 → Finset Nat
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {0, 2}

example : isAcyclicQuery chainBag = true := by decide
example : isAcyclicQuery triangleBag = false := by decide
```

{name}`Cslib.Database.isAcyclicQuery_eq_true_iff` proves that this executable Boolean
test is equivalent to {name}`Cslib.Database.HasJoinTree`. It requires finite occurrence
indices and decidable equality on indices and attributes; it does not require the table
data. {name}`Cslib.Database.buildJoinTree_isSome_iff` also characterizes when a tree can be
constructed using a linear order on the occurrence indices.

{name}`Cslib.Database.evaluateAcyclic` combines tree construction with Yannakakis' algorithm.
It returns an option: `some R` means the evaluator succeeded and computed the entire full
answer `R`, possibly empty; `none` means the schemas have no join tree, not that the
natural join is empty. Even three mutually compatible singleton tables on the triangle
are rejected by this evaluator.

```lean
def triangleTables : (i : Fin 3) →
    Table (fun _ : Nat => Nat) (triangleBag i)
  | 0 => {rowOn {0, 1} 0 0 0}
  | 1 => {rowOn {1, 2} 0 0 0}
  | 2 => {rowOn {0, 2} 0 0 0}

example : evaluateAcyclic triangleBag triangleTables = none := by decide
```

{name}`Cslib.Database.evaluateAcyclic_isSome_iff` proves the success criterion, and
{name}`Cslib.Database.mem_evaluateAcyclic` characterizes each row of a successful result
by membership of its restrictions in every original table. The
[database test client][relational-tests] also checks the contrasting `some ∅` case on
an acyclic chain with an empty leaf. An empty family of relation occurrences is rejected
by convention; a nonempty family may contain a zero-attribute relation.

See the [GYO acyclic query recognition result record][gyo-result] for the full statement
scope and formal proof connections. This is set semantics; for duplicate-preserving joins and
nulls, compare {ref "sql-query-semantics"}[SQL Query Semantics].

[relational-tests]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/Databases/Yannakakis.lean
[gyo-result]: https://www.cslib.io/cslib-frontier/viz/results.html#r=gyo-acyclic-query-join-tree

# Source and Scope
%%%
tag := "relational-source"
%%%

The algorithm is due to Yannakakis, *Algorithms for Acyclic Database Schemes* (VLDB 1981). The
statements are this library's own formulation; the paper's text was not consulted. The development
covers full queries, in which every attribute is part of the output. The reducer takes a
join tree as input; the GYO construction supplies one when it exists. The classical GYO
algorithm is credited in the [library bibliography][gyo-source] to Graham, Yu and Ozsoyoglu,
and Beeri, Fagin, Maier and Yannakakis. No correspondence to a particular numbered theorem
in those papers is claimed. The development proves correctness only: there is no running-time
or intermediate-size bound.

[gyo-source]: https://github.com/cslib-community/cslib-frontier/blob/main/bib/gyo-acyclic-queries.bib
