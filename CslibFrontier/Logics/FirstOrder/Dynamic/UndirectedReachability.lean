/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Dynamic.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.ModelTheory.Graph
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.EdgeChange
import CslibFrontier.Logics.FirstOrder.Basic

/-!
# Undirected reachability is in DynFO

Which pairs of vertices does a graph connect? No first-order formula answers this question on all
finite graphs (`Cslib.Logic.FO.Locality.not_exists_formula_reachable`). This module proves that
first-order formulas can *maintain* the answer while arcs are inserted and deleted
(`undirectedReach_mem_DynFO`), with finitely many auxiliary relations, which are empty at the
start, and without a built-in order.

The result is a variant of [Patnaik and Immerman, Theorem 4.1, pp. 7–9][PatnaikImmerman1997]
without a built-in order; for that case their footnote 2 (p. 8) orders the edges by time of
insertion, and the program here orders the vertices. The input model differs. Their graph is
undirected, one request changes `(a, b)` and `(b, a)` together, and the query is Boolean, for two
constants `s` and `t` that requests can set. Here the input is an arbitrary binary relation, one
change inserts or deletes one arc, and the query is the set of all pairs that are connected if the
direction of the arcs is ignored. So the deletion of `(a, b)` keeps `a` and `b` adjacent as long as
the arc `(b, a)` is present.

## The program

The difficult change is the deletion of an edge of a spanning forest. Some other edge may reconnect
the two parts, and a formula has to find it. The program has two auxiliary relations.

* `before x y` orders the vertices by the time of their first appearance in an inserted arc. The
  vertices that have not appeared yet come last, and no two of them are ordered. This is a variant
  of the order of activation in [Datta et al., proof of Proposition 7, p. 20][DattaEtAl2018], which
  contains only the vertices that have appeared. They take this order from Etessami (1998), as
  cited there.
* `joined c d x y` records a spanning forest `F` of the input graph: for `x ≠ y` it says that `F`
  without the edge `cd` connects `x` and `y`. For `c = d` no edge is removed, so `joined x x x y`
  gives the answer to the query.

At a change of the arc `(a, b)`, let `T` be `joined` for an insertion. For a deletion, let `T` be
`joined a b x y ∧ joined c d x y`, which records the forest without the edge `ab`, because the path
between two vertices of a forest is unique. In both cases `T` records a forest in the new graph, and
at most the edge `ab` is missing to connect everything that the new graph connects. Hence, if some
arc of the new graph joins two different trees, any one such arc repairs the forest. The program
adds the least one, in the lexicographic order of `before`.

The program is a variant of the one in the source, which stores the forest and the relation "the
path of the forest from `x` to `y` goes through `z`", and which has separate rules for insertions
and deletions.

## Main definitions

* `Cslib.Logic.FO.Dynamic.undirectedReach`: undirected reachability as a binary query.

## Main results

* `Cslib.Logic.FO.Dynamic.undirectedReach_mem_DynFO`: undirected reachability is in DynFO.
* `Cslib.Logic.FO.Dynamic.mem_undirectedReach_iff`: undirected reachability is the equivalence
  relation that the arcs generate.

## References

* [S. Patnaik, N. Immerman, *Dyn-FO: A Parallel, Dynamic Complexity Class*][PatnaikImmerman1997]
* [S. Datta, R. Kulkarni, A. Mukherjee, T. Schwentick, T. Zeume,
  *Reachability is in DynFO*][DattaEtAl2018]
-/

open FirstOrder Language Structure SimpleGraph
open Cslib.ForMathlib.SimpleGraph

namespace Cslib.Logic.FO.Dynamic

universe w

variable {V : Type w}

/-! ### The query -/

/-- The pairs of vertices that are connected if the direction of the arcs is ignored. The arcs form
an arbitrary binary relation. Loops have no effect, and every vertex is connected to itself. -/
@[expose] public def undirectedReach : Query.{0, 0, w} Language.graph 2 := fun A _ =>
  {x | (SimpleGraph.fromRel fun a b : A => RelMap adj ![a, b]).Reachable (x 0) (x 1)}

/-- Undirected reachability is the equivalence relation that the arcs generate. -/
public theorem mem_undirectedReach_iff [Language.graph.Structure V] {x : Fin 2 → V} :
    x ∈ undirectedReach V ↔ Relation.EqvGen (fun a b : V => RelMap adj ![a, b]) (x 0) (x 1) := by
  rw [← reachable_fromRel_eq_eqvGen]
  rfl

/-- After the arc `(false, true)` is deleted, the opposite arc still connects its two ends. -/
private example :
    let I := inputAfter (noFacts Language.graph Bool) [⟨.insert, adj, ![false, true]⟩,
      ⟨.insert, adj, ![true, false]⟩, ⟨.delete, adj, ![false, true]⟩]
    ![false, true] ∈ @undirectedReach Bool I := by
  intro I
  exact mem_undirectedReach_iff.2 (.symm _ _ (.rel _ _ ⟨.inr rfl, by simp [funext_iff]⟩))

/-! ### Forests and their codes -/

/-- `S` is the code of the forest `F`: `S c d x y` says that `F` without the edge `cd` connects `x`
and `y`. -/
private structure Codes (F : SimpleGraph V) (S : V → V → V → V → Prop) : Prop where
  acyclic : F.IsAcyclic
  iff : ∀ c d x y, S c d x y ↔ (F.deleteEdges {s(c, d)}).Reachable x y

/-- The code of a forest after the edge `uv` is added, in terms of the code `T` before. A new path
uses `uv` once, so it exists only if `uv` is not the edge `cd` that is taken out. -/
private def Link (T : V → V → V → V → Prop) (u v c d x y : V) : Prop :=
  T c d x y ∨ s(c, d) ≠ s(u, v) ∧ (T c d x u ∧ T c d v y ∨ T c d x v ∧ T c d u y)

/-- Taking out a loop changes nothing, so the code of a forest contains its reachability. -/
private theorem Codes.reachable_iff {F : SimpleGraph V} {S} (h : Codes F S) (z x y : V) :
    S z z x y ↔ F.Reachable x y := by
  rw [h.iff, deleteEdges_of_subset_diagSet]
  simp

private theorem Codes.link {F : SimpleGraph V} {T} (h : Codes F T) {u v : V}
    (huv : ¬ F.Reachable u v) : Codes (F ⊔ edge u v) (Link T u v) := by
  refine ⟨h.acyclic.sup_edge_of_not_reachable huv, fun c d x y => ?_⟩
  rw [deleteEdges_sup, Link, h.iff]
  by_cases hcd : s(c, d) = s(u, v)
  · simp [hcd]
  · have : (edge u v).deleteEdges {s(c, d)} = edge u v := by
      rw [deleteEdges_eq_self, Set.disjoint_singleton_right]
      exact fun he => hcd (edgeSet_edge_subset he)
    simp only [this, reachable_sup_edge_iff, ← h.iff, ne_eq, hcd, not_false_eq_true, true_and]

private theorem Codes.deleteEdge {F : SimpleGraph V} {S} (h : Codes F S) (a b : V) :
    Codes (F.deleteEdges {s(a, b)}) (fun c d x y => S a b x y ∧ S c d x y) :=
  ⟨h.acyclic.anti (F.deleteEdges_le _), fun c d x y => by
    rw [deleteEdges_deleteEdges, reachable_deleteEdges_union_iff_of_isAcyclic h.acyclic, h.iff,
      h.iff]⟩

/-! ### The repair of a forest

Below, `E` is the relation of the arcs, `R` is the order of the vertices, and `T` is the code of a
forest whose edges come from arcs. -/

/-- The arc `uv`, in one direction or the other, joins two different trees of the forest. -/
private def Cross (E : V → V → Prop) (T : V → V → V → V → Prop) (u v : V) : Prop :=
  (E u v ∨ E v u) ∧ ¬ T u u u v

/-- `uv` is the least crossing pair in the lexicographic order. -/
private def Least (E R : V → V → Prop) (T : V → V → V → V → Prop) (u v : V) : Prop :=
  Cross E T u v ∧ ∀ p q, Cross E T p q → ¬ R p u ∧ (p = u → ¬ R q v)

/-- `R` is a strict weak order, and an end of an arc is comparable with every other vertex. -/
private structure IsOrder (E R : V → V → Prop) : Prop where
  asymm : ∀ x y, R x y → ¬ R y x
  split : ∀ x y z, R x z → R x y ∨ R y z
  total : ∀ x y z, E x y ∨ E y x → x = z ∨ R x z ∨ R z x

/-- If there is a crossing pair, then there is a unique least one. -/
private theorem IsOrder.exists_least [Finite V] {E R : V → V → Prop} (h : IsOrder E R)
    {T : V → V → V → V → Prop} {x y : V} (hxy : Cross E T x y) :
    ∃ u v, Least E R T u v ∧ ∀ p q, Least E R T p q → p = u ∧ q = v := by
  have : IsTrans V R := ⟨fun x y z hxy hyz =>
    (h.split x z y hxy).resolve_right fun hzy => h.asymm _ _ hyz hzy⟩
  have : Std.Irrefl R := ⟨fun x hx => h.asymm x x hx hx⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl R
  obtain ⟨⟨u, v⟩, huv, hmin⟩ :=
    (wf.prod_lex wf).has_min {z : V × V | Cross E T z.1 z.2} ⟨(x, y), hxy⟩
  have hl : Least E R T u v := ⟨huv, fun p q hpq => ⟨fun hp => hmin (p, q) hpq (.left _ _ hp), by
    rintro rfl hq
    exact hmin (p, q) hpq (.right _ hq)⟩⟩
  refine ⟨u, v, hl, fun p q hpq => ?_⟩
  obtain rfl : p = u := by
    have := h.total p q u hpq.1.1
    have := hl.2 p q hpq.1
    have := hpq.2 u v hl.1
    tauto
  have := h.total q p v hpq.1.1.symm
  have := hl.2 p q hpq.1
  have := hpq.2 p v hl.1
  tauto

/-- The code of the forest after the least crossing edge is added, if there is one. -/
private def Repair (E R : V → V → Prop) (T : V → V → V → V → Prop) (c d x y : V) : Prop :=
  T c d x y ∨ ∃ u v, Least E R T u v ∧ Link T u v c d x y

/-- `F` consists of arcs, and it connects the two ends of every arc. -/
private structure Spans (F : SimpleGraph V) (E : V → V → Prop) : Prop where
  le : ∀ x y, F.Adj x y → E x y ∨ E y x
  reachable : ∀ x y, E x y → F.Reachable x y

/-- If one additional edge `ab` is enough to make a forest spanning, then adding the least crossing
edge makes it spanning. The edge `ab` itself need not be an arc. -/
private theorem exists_spans_repair [Finite V] {E R : V → V → Prop} (hR : IsOrder E R)
    {F : SimpleGraph V} {T} (hT : Codes F T) (hF : ∀ x y, F.Adj x y → E x y ∨ E y x) {a b : V}
    (hab : ∀ x y, E x y → (F ⊔ edge a b).Reachable x y) :
    ∃ F', Codes F' (Repair E R T) ∧ Spans F' E := by
  by_cases hex : ∃ x y, Cross E T x y
  · obtain ⟨x, y, hxy⟩ := hex
    obtain ⟨u, v, huv, huniq⟩ := hR.exists_least hxy
    have hnot : ¬ F.Reachable u v := fun h => huv.1.2 ((hT.reachable_iff u u v).2 h)
    have hle : F ≤ F ⊔ edge u v := le_sup_left
    have huv' : (F ⊔ edge u v).Reachable u v := reachable_sup_edge_iff.2 (.inr (.inl ⟨.rfl, .rfl⟩))
    have hab' : (F ⊔ edge u v).Reachable a b := by
      have : (F ⊔ edge a b).Reachable u v := huv.1.1.elim (hab u v) fun h => (hab v u h).symm
      obtain h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := reachable_sup_edge_iff.1 this
      · exact (hnot h).elim
      · exact (h₁.symm.mono hle).trans (huv'.trans (h₂.symm.mono hle))
      · exact (h₂.mono hle).trans (huv'.symm.trans (h₁.mono hle))
    refine ⟨F ⊔ edge u v, ⟨(hT.link hnot).acyclic, fun c d x y => ?_⟩, fun x y h => ?_, ?_⟩
    · rw [← (hT.link hnot).iff]
      refine ⟨?_, fun h => .inr ⟨u, v, huv, h⟩⟩
      rintro (h | ⟨p, q, hpq, h⟩)
      · exact .inl h
      · obtain ⟨rfl, rfl⟩ := huniq p q hpq
        exact h
    · rw [sup_adj, edge_adj] at h
      obtain h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ := h
      exacts [hF x y h, huv.1.1, huv.1.1.symm]
    · intro x y h
      obtain h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := reachable_sup_edge_iff.1 (hab x y h)
      · exact h.mono hle
      · exact (h₁.mono hle).trans (hab'.trans (h₂.mono hle))
      · exact (h₁.mono hle).trans (hab'.symm.trans (h₂.mono hle))
  · refine ⟨F, ⟨hT.acyclic, fun c d x y => ?_⟩, hF, fun x y h => ?_⟩
    · rw [← hT.iff]
      exact or_iff_left fun ⟨u, v, h, _⟩ => hex ⟨u, v, h.1⟩
    · exact (hT.reachable_iff x x y).1 (by_contra fun hn => hex ⟨x, y, .inl h, hn⟩)

/-! ### One change -/

/-- The invariant: `R` orders the vertices, and `S` is the code of a spanning forest. -/
private structure Inv (E R : V → V → Prop) (S : V → V → V → V → Prop) : Prop where
  order : IsOrder E R
  forest : ∃ F, Codes F S ∧ Spans F E

/-- The order after the vertex `a` has appeared: `a` comes before every vertex that was not before
`a`. This changes nothing if `a` was comparable with every other vertex. -/
private def Appear (R : V → V → Prop) (a x y : V) : Prop := R x y ∨ x = a ∧ y ≠ a ∧ ¬ R y a

/-- The arcs after a change of the arc `(a, b)`. -/
private def NewArc (op : Op) (E : V → V → Prop) (a b x y : V) : Prop :=
  match op with
  | .insert => E x y ∨ x = a ∧ y = b
  | .delete => E x y ∧ ¬ (x = a ∧ y = b)

/-- The order of the vertices after a change of the arc `(a, b)`. -/
private def NewBefore (op : Op) (R : V → V → Prop) (a b x y : V) : Prop :=
  match op with
  | .insert => Appear (Appear R a) b x y
  | .delete => R x y

/-- The code of the forest that a change of the arc `(a, b)` leaves, before the repair. -/
private def Kept (op : Op) (S : V → V → V → V → Prop) (a b c d x y : V) : Prop :=
  match op with
  | .insert => S c d x y
  | .delete => S a b x y ∧ S c d x y

/-- One change, followed by the repair, preserves the invariant. -/
private theorem Inv.step [Finite V] {E R : V → V → Prop} {S} (h : Inv E R S) (op : Op) (a b : V) :
    Inv (NewArc op E a b) (NewBefore op R a b)
      (Repair (NewArc op E a b) (NewBefore op R a b) (Kept op S a b)) := by
  obtain ⟨⟨h₁, h₂, h₃⟩, F, hF, hle, hr⟩ := h
  cases op with
  | insert =>
    have hR : IsOrder (NewArc .insert E a b) (NewBefore .insert R a b) := by
      refine ⟨fun x y => ?_, fun x y z => ?_, fun x y z => ?_⟩ <;>
        grind [NewArc, NewBefore, Appear]
    refine ⟨hR, exists_spans_repair hR hF (fun x y h => (hle x y h).imp .inl .inl) (a := a)
      (b := b) ?_⟩
    rintro x y (h | ⟨rfl, rfl⟩)
    · exact (hr x y h).mono le_sup_left
    · exact reachable_sup_edge_iff.2 (.inr (.inl ⟨.rfl, .rfl⟩))
  | delete =>
    have hR : IsOrder (NewArc .delete E a b) (NewBefore .delete R a b) :=
      ⟨h₁, h₂, fun x y z h => h₃ x y z (h.imp And.left And.left)⟩
    refine ⟨hR, exists_spans_repair hR (hF.deleteEdge a b) (fun x y h => ?_) (a := a) (b := b)
      fun x y h => (hr x y h.1).mono le_sdiff_sup⟩
    rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h
    have := hle x y h.1
    grind [NewArc]

/-! ### The program

The formulas `arcF`, `beforeF` and `joinedF` define the predicates `Arc`, `Before` and `Joined`,
which are introduced after the program. Each other formula defines the predicate above that its
docstring names. The arguments are variables. -/

/-- The auxiliary relation symbols. -/
private inductive AuxRel : ℕ → Type
  | before : AuxRel 2
  | joined : AuxRel 4

/-- The auxiliary vocabulary. -/
private abbrev auxLanguage : Language := ⟨fun _ => Empty, AuxRel⟩

private instance : auxLanguage.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

/-- Formulas over the arcs and the auxiliary relations, with variables in `α`. -/
private abbrev Fml (α : Type) := (Language.graph.sum auxLanguage).Formula α

section Formulas

variable {α : Type} (op : Op) (a b c d u v x y : α)

/-- There is an arc from `x` to `y`. -/
private def arcF : Fml α := rel₂ (LHom.sumInl.onRelation adj) x y

/-- `x` is before `y`. -/
private def beforeF : Fml α := rel₂ (LHom.sumInr.onRelation AuxRel.before) x y

/-- The stored code of the forest. The relation symbol says nothing about equal vertices, so that it
can be empty at the start. -/
private def joinedF : Fml α := varEq x y ⊔
  (LHom.sumInr.onRelation AuxRel.joined).formula ![.var c, .var d, .var x, .var y]

/-- Formula for `NewArc`. -/
private def newArcF : Fml α :=
  match op with
  | .insert => arcF x y ⊔ varEq x a ⊓ varEq y b
  | .delete => arcF x y ⊓ ∼(varEq x a ⊓ varEq y b)

/-- Formula for `Appear`. -/
private def appearF (R : α → α → Fml α) : Fml α := R x y ⊔ varEq x a ⊓ ∼(varEq y a) ⊓ ∼(R y a)

/-- Formula for `NewBefore`. -/
private def newBeforeF : Fml α :=
  match op with
  | .insert => appearF b x y (appearF a · · beforeF)
  | .delete => beforeF x y

/-- Formula for `Kept`. -/
private def keptF : Fml α :=
  match op with
  | .insert => joinedF c d x y
  | .delete => joinedF a b x y ⊓ joinedF c d x y

/-- Formula for `Cross`. -/
private def crossF : Fml α :=
  (newArcF op a b u v ⊔ newArcF op a b v u) ⊓ ∼(keptF op a b u u u v)

/-- Formula for `Least`. -/
private noncomputable def leastF : Fml α :=
  crossF op a b u v ⊓ Formula.iAlls (Fin 2)
    (crossF op (.inl a) (.inl b) (.inr 0) (.inr 1) ⟹
      ∼(newBeforeF op (.inl a) (.inl b) (.inr 0) (.inl u)) ⊓
        (varEq (.inr 0) (.inl u) ⟹ ∼(newBeforeF op (.inl a) (.inl b) (.inr 1) (.inl v))))

/-- Formula for `Link`. -/
private def linkF : Fml α :=
  keptF op a b c d x y ⊔ ∼(varEq c u ⊓ varEq d v ⊔ varEq c v ⊓ varEq d u) ⊓
    (keptF op a b c d x u ⊓ keptF op a b c d v y ⊔ keptF op a b c d x v ⊓ keptF op a b c d u y)

/-- Formula for `Repair`. -/
private noncomputable def newJoinedF : Fml α :=
  keptF op a b c d x y ⊔ Formula.iExs (Fin 2)
    (leastF op (.inl a) (.inl b) (.inr 0) (.inr 1) ⊓
      linkF op (.inl a) (.inl b) (.inl c) (.inl d) (.inr 0) (.inr 1) (.inl x) (.inl y))

end Formulas

/-- The program for undirected reachability. -/
private noncomputable def program : Program Language.graph auxLanguage 2 where
  update op _ R _ T := match R, T with
    | .adj, .before => newBeforeF op (.inl 0) (.inl 1) (.inr 0) (.inr 1)
    | .adj, .joined => newJoinedF op (.inl 0) (.inl 1) (.inr 0) (.inr 1) (.inr 2) (.inr 3)
  answer := joinedF 0 0 0 1

/-! ### The meaning of the formulas -/

section Realize

variable [Language.graph.Structure V] [auxLanguage.Structure V] {α : Type} (f : α → V)
  (op : Op) (a b c d u v x y : α)

/-- The relation that `arcF` defines. -/
private def Arc (x y : V) : Prop := RelMap adj ![x, y]

/-- The relation that `beforeF` defines. -/
private def Before (x y : V) : Prop := RelMap (L := auxLanguage) AuxRel.before ![x, y]

/-- The relation that `joinedF` defines. -/
private def Joined (c d x y : V) : Prop :=
  x = y ∨ RelMap (L := auxLanguage) AuxRel.joined ![c, d, x, y]

private theorem realize_arcF : (arcF x y).Realize f ↔ Arc (f x) (f y) := by
  rw [arcF, realize_rel₂, LHom.map_onRelation, Arc]

private theorem realize_beforeF : (beforeF x y).Realize f ↔ Before (f x) (f y) := by
  rw [beforeF, realize_rel₂, LHom.map_onRelation, Before]

private theorem realize_joinedF :
    (joinedF c d x y).Realize f ↔ Joined (f c) (f d) (f x) (f y) := by
  rw [joinedF, Formula.realize_sup, realize_varEq, Formula.realize_rel, LHom.map_onRelation, Joined]
  refine or_congr_right (iff_of_eq (congrArg _ ?_))
  ext i
  fin_cases i <;> rfl

private theorem realize_newArcF :
    (newArcF op a b x y).Realize f ↔ NewArc op Arc (f a) (f b) (f x) (f y) := by
  cases op <;> simp [newArcF, NewArc, realize_arcF]

private theorem realize_newBeforeF :
    (newBeforeF op a b x y).Realize f ↔ NewBefore op Before (f a) (f b) (f x) (f y) := by
  cases op <;> simp [newBeforeF, NewBefore, appearF, Appear, realize_beforeF, and_assoc]

private theorem realize_keptF :
    (keptF op a b c d x y).Realize f ↔ Kept op Joined (f a) (f b) (f c) (f d) (f x) (f y) := by
  cases op <;> simp [keptF, Kept, realize_joinedF]

private theorem realize_crossF : (crossF op a b u v).Realize f ↔
    Cross (NewArc op Arc (f a) (f b)) (Kept op Joined (f a) (f b)) (f u) (f v) := by
  simp [crossF, Cross, realize_newArcF, realize_keptF]

private theorem realize_leastF : (leastF op a b u v).Realize f ↔
    Least (NewArc op Arc (f a) (f b)) (NewBefore op Before (f a) (f b))
      (Kept op Joined (f a) (f b)) (f u) (f v) := by
  simp [leastF, Least, Fin.forall_fin_succ_pi, realize_crossF, realize_newBeforeF]

private theorem realize_newJoinedF : (newJoinedF op a b c d x y).Realize f ↔
    Repair (NewArc op Arc (f a) (f b)) (NewBefore op Before (f a) (f b))
      (Kept op Joined (f a) (f b)) (f c) (f d) (f x) (f y) := by
  simp [newJoinedF, Repair, linkF, Link, Fin.exists_fin_succ_pi, realize_leastF, realize_keptF]

end Realize

/-! ### The invariant of the program -/

/-- The invariant as a property of states. -/
private def Good (s : State Language.graph auxLanguage V) : Prop :=
  letI := s.input
  letI := s.aux
  Inv (V := V) Arc Before Joined

private theorem Good.step [Finite V] {s : State Language.graph auxLanguage V} (h : Good s)
    (d : Change Language.graph V) : Good (program.step s d) := by
  obtain ⟨op, ⟨⟩, t⟩ := d
  let := s.input
  let := s.aux
  obtain ⟨hR, F, ⟨hF, hS⟩, hE⟩ := Inv.step (V := V) h op (t 0) (t 1)
  have hArc : (letI := (program.step s ⟨op, .adj, t⟩).input; Arc (V := V)) =
      NewArc op Arc (t 0) (t 1) := by
    funext x y
    have : (⟨2, adj, ![x, y]⟩ : Σ m, Language.graph.Relations m × (Fin m → V)) = ⟨2, adj, t⟩ ↔
        x = t 0 ∧ y = t 1 := by
      simp [funext_iff, Fin.forall_fin_two]
    cases op
    exacts [propext (or_congr_right this), propext (and_congr_right' (not_congr this))]
  have hBefore : (letI := (program.step s ⟨op, .adj, t⟩).aux; Before (V := V)) =
      NewBefore op Before (t 0) (t 1) := by
    funext x y
    exact propext (realize_newBeforeF (Sum.elim t ![x, y]) op _ _ _ _)
  unfold Good
  simp only [hArc, hBefore]
  refine ⟨hR, F, ⟨hF, fun c d x y => ?_⟩, hE⟩
  rw [← hS]
  refine (or_congr_right (realize_newJoinedF (Sum.elim t ![c, d, x, y]) op _ _ _ _ _ _)).trans
    (or_iff_right_of_imp ?_)
  rintro rfl
  exact (hS c d x x).2 .rfl

private theorem good_init : Good ⟨noFacts Language.graph V, noFacts auxLanguage V⟩ :=
  ⟨⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim id id |>.elim⟩, ⊥,
    ⟨isAcyclic_bot, fun c d x y => by
      rw [deleteEdges_eq_bot.2 (by simp), reachable_bot]
      exact or_iff_left id⟩,
    ⟨fun _ _ h => h.elim, fun _ _ h => h.elim⟩⟩

/-- **Undirected reachability is in DynFO.** A variant of
[Patnaik and Immerman, Theorem 4.1][PatnaikImmerman1997] without a built-in order, as in their
footnote 2, and with another input model. The query is binary and answers all pairs `(s, t)`, where
the source has constants `s` and `t` that requests can set. The input is an arbitrary directed
graph, of which the query reads the symmetric closure. One change inserts or deletes one arc
`(a, b)`, where the source changes `(a, b)` and `(b, a)` together. -/
public theorem undirectedReach_mem_DynFO :
    undirectedReach.{w} ∈ DynFO.{0, 0, w} Language.graph 2 := by
  refine ⟨auxLanguage, inferInstance, ?_, program, fun A _ => .of_invariant Good good_init
    (fun _ _ _ => trivial) (fun _ d _ h => h.step d) fun s hs x => ?_⟩
  · refine Finite.of_surjective (fun b : Bool => (bif b then ⟨2, .before⟩ else ⟨4, .joined⟩ :
      Σ n, auxLanguage.Relations n)) ?_
    rintro ⟨_, _ | _⟩
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  · obtain ⟨-, F, hF, hE⟩ := hs
    let := s.input
    let := s.aux
    refine (realize_joinedF x 0 0 0 1).trans ((hF.reachable_iff _ _ _).trans
      ⟨fun h => h.mono fun x y h => ⟨h.ne, hE.le x y h⟩, fun h => ?_⟩)
    exact Relation.eqvGen_le hE.reachable _ _ (mem_undirectedReach_iff.1 h)

end Cslib.Logic.FO.Dynamic
