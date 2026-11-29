/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Circuit.Boolean.FirstOrder.Ordered
public import CslibFrontier.Logics.FirstOrder.Basic
public import CslibFrontier.Logics.FirstOrder.Ordered.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Tactic.FirstOrder.Simp
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Dynamic First-Order Logic (`DynFO`) and `AC⁰` Circuit Compilation

This module formalizes the dynamic descriptive complexity class `DynFO`
 over finite simple graphs on `Fin n` (`2 ≤ n`) using ordered first-order logic with `BIT`
(`Cslib.Logic.FO.Ordered`).

## Main definitions

* `Cslib.Logics.FirstOrder.Ordered.DynFO.graphLang`: first-order relational language with
  a single binary adjacency relation symbol for simple undirected graphs.
* `Cslib.Logics.FirstOrder.Ordered.DynFO.GraphChange`, `applyChange`, `applyChanges`,
  `ValidChangeSeq`: single-edge insertions and deletions preserving a graph class invariant.
* `Cslib.Logics.FirstOrder.Ordered.DynFO.DynFOProgram`: a dynamic program over a finite
  relational auxiliary schema with `FO(≤, BIT)` initialization and update formulas.
* `Cslib.Logics.FirstOrder.Ordered.DynFO.InDynFORel`, `InDynFOQuery`: dynamic relational
  and Boolean graph queries maintainable in `DynFO`.

## Main results

* `Cslib.Logics.FirstOrder.Ordered.DynFO.DynFOProgram.exists_ac0_update_circuits`: every
  `DynFO` program compiles to constant-depth, polynomial-size unbounded fan-in Boolean circuits
  (`AC⁰`) over polynomial-size auxiliary bit tables.
* `Cslib.Logics.FirstOrder.Ordered.DynFO.inDynFORel_of_fo_view`: closure of `DynFO` under
  `FO(≤, BIT)`-definable derived relations.
* `Cslib.Logics.FirstOrder.Ordered.DynFO.DynFOProgram.prod`: parallel composition of two
  `DynFO` programs.
-/

public section

namespace Cslib.Logics.FirstOrder.Ordered.DynFO

universe u v

open _root_.FirstOrder _root_.FirstOrder.Language
open Cslib.Logic.FO (Atom atomsOf)
open Cslib.Logic.FO.Ordered (language)
open Cslib.Circuits (Circuit)
open Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.ModelChecking (foDepth foSize)

/-! ### Graph language and dynamic edge updates -/

/-- Relation symbols for a simple undirected graph (a single binary adjacency relation). -/
inductive GraphRel : ℕ → Type
  /-- Undirected graph adjacency. -/
  | edge : GraphRel 2
  deriving DecidableEq

/-- Finite enumeration of the relation symbols of `GraphRel`. -/
instance instFintypeSigmaGraphRel : Fintype (Σ k, GraphRel k) where
  elems := {⟨2, .edge⟩}
  complete := by
    rintro ⟨k, r⟩
    cases r
    simp

/-- First-order relational language for simple undirected graphs. -/
abbrev graphLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := GraphRel

/-- `graphLang` has no function symbols. -/
instance instIsRelationalGraphLang : graphLang.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- The canonical `graphLang`-structure induced by a simple graph on `V`. -/
@[instance_reducible]
def graphStructure {V : Type*} (G : SimpleGraph V) : graphLang.Structure V where
  funMap f := Empty.elim f
  RelMap r t := match r with
    | .edge => G.Adj (t 0) (t 1)

/-- Semantic evaluation of the binary edge relation in `graphStructure G`. -/
@[simp]
theorem graphStructure_relMap_edge {V : Type*} (G : SimpleGraph V) (t : Fin 2 → V) :
    (graphStructure G).RelMap GraphRel.edge t ↔ G.Adj (t 0) (t 1) :=
  Iff.rfl

/-- Single-edge dynamic graph update: inserting or deleting an undirected edge `{u, v}`. -/
inductive GraphChange (n : ℕ) : Type
  /-- Insert the undirected edge `{u, v}` (no-op if `u = v`). -/
  | ins (u v : Fin n) : GraphChange n
  /-- Delete the undirected edge `{u, v}`. -/
  | del (u v : Fin n) : GraphChange n
  deriving DecidableEq

/-- Apply a single edge insertion or deletion to a simple graph on `Fin n`. -/
def applyChange {n : ℕ} (G : SimpleGraph (Fin n)) : GraphChange n → SimpleGraph (Fin n)
  | .ins u v => G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  | .del u v => G \ SimpleGraph.fromEdgeSet {s(u, v)}

/-- Edge insertion equals taking the supremum with `{s(u, v)}`. -/
theorem applyChange_ins_eq {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    applyChange G (.ins u v) = G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := by
  rfl

/-- Edge deletion equals removing `{s(u, v)}`. -/
theorem applyChange_del_eq {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    applyChange G (.del u v) = G \ SimpleGraph.fromEdgeSet {s(u, v)} := by
  rfl

/-- Adjacency characterization after an edge insertion. -/
@[simp]
theorem applyChange_ins_adj {n : ℕ} (G : SimpleGraph (Fin n)) (u v x y : Fin n) :
    (applyChange G (.ins u v)).Adj x y ↔
      G.Adj x y ∨ ((x = u ∧ y = v ∨ x = v ∧ y = u) ∧ x ≠ y) := by
  simp only [applyChange, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
    Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]

/-- Adjacency characterization after an edge deletion. -/
@[simp]
theorem applyChange_del_adj {n : ℕ} (G : SimpleGraph (Fin n)) (u v x y : Fin n) :
    (applyChange G (.del u v)).Adj x y ↔
      G.Adj x y ∧ ¬(x = u ∧ y = v ∨ x = v ∧ y = u) := by
  simp only [applyChange, SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
  constructor
  · rintro ⟨hxy, hnot⟩
    exact ⟨hxy, fun h => hnot ⟨h, hxy.ne⟩⟩
  · rintro ⟨hxy, hnot⟩
    exact ⟨hxy, fun h => hnot h.1⟩

/-- Apply a sequence of single-edge changes from left to right. -/
def applyChanges {n : ℕ} (G : SimpleGraph (Fin n)) : List (GraphChange n) → SimpleGraph (Fin n)
  | [] => G
  | δ :: rest => applyChanges (applyChange G δ) rest

/-- Applying an empty sequence leaves the graph unchanged. -/
@[simp]
theorem applyChanges_nil {n : ℕ} (G : SimpleGraph (Fin n)) : applyChanges G [] = G := by
  rfl

/-- Applying a cons sequence applies the head change first. -/
@[simp]
theorem applyChanges_cons {n : ℕ} (G : SimpleGraph (Fin n)) (δ : GraphChange n)
    (rest : List (GraphChange n)) :
    applyChanges G (δ :: rest) = applyChanges (applyChange G δ) rest := by
  rfl

/-- Applying concatenated change sequences composes `applyChanges`. -/
@[simp]
theorem applyChanges_append {n : ℕ} (G : SimpleGraph (Fin n)) (xs ys : List (GraphChange n)) :
    applyChanges G (xs ++ ys) = applyChanges (applyChanges G xs) ys := by
  induction xs generalizing G with
  | nil => rfl
  | cons δ rest ih => exact ih (applyChange G δ)

/-- A change sequence is valid for a graph invariant `P` starting from `G` if `G` and every
intermediate graph reached along the sequence satisfy `P`. -/
def ValidChangeSeq {n : ℕ} (P : SimpleGraph (Fin n) → Prop) (G : SimpleGraph (Fin n)) :
    List (GraphChange n) → Prop
  | [] => P G
  | δ :: rest => P G ∧ ValidChangeSeq P (applyChange G δ) rest

/-- Validity of the empty change sequence is just `P G`. -/
@[simp]
theorem validChangeSeq_nil {n : ℕ} (P : SimpleGraph (Fin n) → Prop) (G : SimpleGraph (Fin n)) :
    ValidChangeSeq P G [] ↔ P G := by
  rfl

/-- Validity of a cons sequence checks `P G` and validity of the tail after `δ`. -/
@[simp]
theorem validChangeSeq_cons {n : ℕ} (P : SimpleGraph (Fin n) → Prop) (G : SimpleGraph (Fin n))
    (δ : GraphChange n) (rest : List (GraphChange n)) :
    ValidChangeSeq P G (δ :: rest) ↔ P G ∧ ValidChangeSeq P (applyChange G δ) rest := by
  rfl

/-- Validity of an appended sequence splits at the intermediate graph. -/
theorem validChangeSeq_append_iff {n : ℕ} (P : SimpleGraph (Fin n) → Prop)
    (G : SimpleGraph (Fin n)) (xs ys : List (GraphChange n)) :
    ValidChangeSeq P G (xs ++ ys) ↔
      ValidChangeSeq P G xs ∧ ValidChangeSeq P (applyChanges G xs) ys := by
  induction xs generalizing G with
  | nil =>
    simp only [List.nil_append, validChangeSeq_nil, applyChanges_nil]
    constructor
    · intro h
      cases ys with
      | nil => exact ⟨h, h⟩
      | cons δ rest => exact ⟨h.1, h⟩
    · exact fun h => h.2
  | cons δ rest ih =>
    simp only [List.cons_append, validChangeSeq_cons, applyChanges_cons, ih]
    tauto

/-- The final graph of a valid change sequence satisfies the invariant `P`. -/
theorem ValidChangeSeq.final_satisfies {n : ℕ} {P : SimpleGraph (Fin n) → Prop}
    {G : SimpleGraph (Fin n)} {xs : List (GraphChange n)} (h : ValidChangeSeq P G xs) :
    P (applyChanges G xs) := by
  induction xs generalizing G with
  | nil => exact h
  | cons δ rest ih => exact ih h.2

/-! ### Formula shifting and substitution helpers -/

private theorem fin_snoc_append {M : Type*} {k m : ℕ} (xs : Fin k → M) (ys : Fin m → M) (a : M) :
    Fin.snoc (Fin.append xs ys) a = Fin.append xs (Fin.snoc ys a) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    have hlast : Fin.last (k.add m) = Fin.natAdd k (Fin.last m) := by ext; simp
    rw [hlast, Fin.append_right, Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) j
    · have h1 : (Fin.castAdd m i₁).castSucc = Fin.castAdd (m + 1) i₁ := by
        ext; simp
      rw [h1, Fin.append_left, Fin.append_left]
    · have h2 : (Fin.natAdd k i₂).castSucc = Fin.natAdd k i₂.castSucc := by
        ext; simp
      rw [h2, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

private theorem fin_append_elim0 {M : Type*} {k : ℕ} (xs : Fin k → M) :
    Fin.append xs (Fin.elim0 : Fin 0 → M) = xs := by
  funext i
  have hi : i = Fin.castAdd 0 i := by ext; rfl
  conv_lhs => rw [hi]
  exact Fin.append_left xs Fin.elim0 i

/-- Shift free variables `Fin k` into the first `k` bound variable positions of a bounded formula
over `Empty`. -/
def shiftTermToBound {L : Language.{u, v}} {k m : ℕ} :
    L.Term (Fin k ⊕ Fin m) → L.Term (Empty ⊕ Fin (k + m))
  | .var (.inl i) => .var (.inr (Fin.castAdd m i))
  | .var (.inr j) => .var (.inr (Fin.natAdd k j))
  | .func f ts => .func f fun i => shiftTermToBound (ts i)

/-- Realization of `shiftTermToBound` evaluates free and bound variables through `Fin.append`. -/
theorem realize_shiftTermToBound {L : Language.{u, v}} {M : Type*} [L.Structure M] {k m : ℕ}
    (t : L.Term (Fin k ⊕ Fin m)) (xs : Fin k → M) (ys : Fin m → M) :
    (shiftTermToBound t).realize (Sum.elim Empty.elim (Fin.append xs ys)) =
      t.realize (Sum.elim xs ys) := by
  induction t with
  | var x =>
    rcases x with i | j
    · simp [shiftTermToBound]
    · simp [shiftTermToBound]
  | func f ts ih =>
    simp only [shiftTermToBound, Term.realize_func]
    congr 1
    funext i
    exact ih i

/-- Shift free variables `Fin k` of a bounded formula into the first `k` bound variable slots. -/
def shiftFormulaToBound {L : Language.{u, v}} {k : ℕ} :
    ∀ {m : ℕ}, L.BoundedFormula (Fin k) m → L.BoundedFormula Empty (k + m)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (shiftTermToBound t₁) (shiftTermToBound t₂)
  | _, .rel R ts => .rel R fun i => shiftTermToBound (ts i)
  | _, .imp φ ψ => .imp (shiftFormulaToBound (k := k) φ) (shiftFormulaToBound (k := k) ψ)
  | _, .all φ => .all (shiftFormulaToBound (k := k) φ)

/-- Realization of `shiftFormulaToBound` agrees with the original bounded formula under
`Fin.append`. -/
theorem realize_shiftFormulaToBound {L : Language.{u, v}} {M : Type*} [L.Structure M] {k : ℕ} :
    ∀ {m : ℕ} (φ : L.BoundedFormula (Fin k) m) (xs : Fin k → M) (ys : Fin m → M),
      (shiftFormulaToBound φ).Realize Empty.elim (Fin.append xs ys) ↔ φ.Realize xs ys
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, xs, ys => by
    simp only [shiftFormulaToBound, BoundedFormula.Realize, realize_shiftTermToBound]
  | _, .rel R ts, xs, ys => by
    simp only [shiftFormulaToBound, BoundedFormula.Realize]
    refine iff_of_eq (congrArg (Structure.RelMap R) (funext fun i => ?_))
    exact realize_shiftTermToBound (ts i) xs ys
  | _, .imp φ ψ, xs, ys => by
    simp only [shiftFormulaToBound, BoundedFormula.Realize,
      realize_shiftFormulaToBound φ, realize_shiftFormulaToBound ψ]
  | _, .all φ, xs, ys => by
    simp only [shiftFormulaToBound, BoundedFormula.Realize]
    constructor <;> intro h a
    · exact (realize_shiftFormulaToBound φ xs (Fin.snoc ys a)).1 (by
        rw [← fin_snoc_append]; exact h a)
    · rw [fin_snoc_append]
      exact (realize_shiftFormulaToBound φ xs (Fin.snoc ys a)).2 (h a)

/-- Convert an `L`-formula on `Fin k` into a `k`-variable bounded formula over `Empty`. -/
def formulaToBounded {L : Language.{u, v}} {k : ℕ} (φ : L.Formula (Fin k)) :
    L.BoundedFormula Empty k :=
  shiftFormulaToBound (m := 0) φ

/-- `formulaToBounded` preserves satisfaction on every `k`-tuple. -/
theorem realize_formulaToBounded {L : Language.{u, v}} {M : Type*} [L.Structure M] {k : ℕ}
    (φ : L.Formula (Fin k)) (xs : Fin k → M) :
    (formulaToBounded φ).Realize Empty.elim xs ↔ φ.Realize xs := by
  have h := realize_shiftFormulaToBound (m := 0) φ xs Fin.elim0
  have hdef : (default : Fin 0 → M) = Fin.elim0 := Subsingleton.elim _ _
  simpa only [formulaToBounded, fin_append_elim0, Formula.Realize, hdef] using h

/-- Substitute terms over `β ⊕ Fin b` for free variables `α` inside a term over `α ⊕ Fin d`. -/
def substTermIntoBounded {L : Language.{u, v}} {α β : Type*} {b d : ℕ}
    (sub : α → L.Term (β ⊕ Fin b)) : L.Term (α ⊕ Fin d) → L.Term (β ⊕ Fin (b + d))
  | .var (.inl a) => (sub a).relabel (Sum.map id (Fin.castAdd d))
  | .var (.inr j) => .var (.inr (Fin.natAdd b j))
  | .func f ts => .func f fun i => substTermIntoBounded sub (ts i)

private theorem realize_substTermIntoBounded {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {α β : Type*} {b d : ℕ} (sub : α → L.Term (β ⊕ Fin b)) (t : L.Term (α ⊕ Fin d))
    (v : β → M) (xs : Fin b → M) (ys : Fin d → M) :
    (substTermIntoBounded sub t).realize (Sum.elim v (Fin.append xs ys)) =
      t.realize (Sum.elim (fun a => (sub a).realize (Sum.elim v xs)) ys) := by
  induction t with
  | var x =>
    rcases x with a | j
    · simp only [substTermIntoBounded, Term.realize_relabel, Term.realize_var, Sum.elim_inl]
      congr 1
      funext z
      rcases z with b₀ | j₀
      · rfl
      · simp
    · simp [substTermIntoBounded]
  | func f ts ih =>
    simp only [substTermIntoBounded, Term.realize_func]
    congr 1
    funext i
    exact ih i

/-- Substitute terms over `β ⊕ Fin b` for free variables `α` inside a bounded formula over
`α` with `d` bound variables, producing a bounded formula over `β` with `b + d` bound variables. -/
def substFormulaIntoBounded {L : Language.{u, v}} {α β : Type*} {b : ℕ}
    (sub : α → L.Term (β ⊕ Fin b)) :
    ∀ {d : ℕ}, L.BoundedFormula α d → L.BoundedFormula β (b + d)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (substTermIntoBounded sub t₁) (substTermIntoBounded sub t₂)
  | _, .rel R ts => .rel R fun i => substTermIntoBounded sub (ts i)
  | _, .imp φ ψ => .imp (substFormulaIntoBounded sub φ) (substFormulaIntoBounded sub ψ)
  | _, .all φ => .all (substFormulaIntoBounded sub φ)

private theorem realize_substFormulaIntoBounded {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {α β : Type*} {b : ℕ} (sub : α → L.Term (β ⊕ Fin b)) :
    ∀ {d : ℕ} (φ : L.BoundedFormula α d) (v : β → M) (xs : Fin b → M) (ys : Fin d → M),
      (substFormulaIntoBounded sub φ).Realize v (Fin.append xs ys) ↔
        φ.Realize (fun a => (sub a).realize (Sum.elim v xs)) ys
  | _, .falsum, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs, ys => by
    simp only [substFormulaIntoBounded, BoundedFormula.Realize, realize_substTermIntoBounded]
  | _, .rel R ts, v, xs, ys => by
    simp only [substFormulaIntoBounded, BoundedFormula.Realize]
    refine iff_of_eq (congrArg (Structure.RelMap R) (funext fun i => ?_))
    exact realize_substTermIntoBounded sub (ts i) v xs ys
  | _, .imp φ ψ, v, xs, ys => by
    simp only [substFormulaIntoBounded, BoundedFormula.Realize,
      realize_substFormulaIntoBounded sub φ, realize_substFormulaIntoBounded sub ψ]
  | _, .all φ, v, xs, ys => by
    simp only [substFormulaIntoBounded, BoundedFormula.Realize]
    constructor <;> intro h a
    · exact (realize_substFormulaIntoBounded sub φ v xs (Fin.snoc ys a)).1 (by
        rw [← fin_snoc_append]; exact h a)
    · rw [fin_snoc_append]
      exact (realize_substFormulaIntoBounded sub φ v xs (Fin.snoc ys a)).2 (h a)

/-! ### Dynamic First-Order Programs (`DynFO`) -/

/-- Combined relational language of the input graph and auxiliary schema `L_aux`. -/
abbrev stateLang (L_aux : Language.{0, 0}) : Language.{0, 0} :=
  graphLang.sum L_aux

/-- `stateLang L_aux` is relational whenever `L_aux` is relational. -/
instance instIsRelationalStateLang (L_aux : Language.{0, 0}) [h : L_aux.IsRelational] :
    (stateLang L_aux).IsRelational := fun n =>
  let _ := h n
  inferInstanceAs (IsEmpty (Empty ⊕ L_aux.Functions n))

/-- Finite enumeration of relation symbols in `stateLang L_aux`. -/
instance instFintypeSigmaStateLang (L_aux : Language.{0, 0}) [Fintype (Σ k, L_aux.Relations k)] :
    Fintype (Σ k, (stateLang L_aux).Relations k) :=
  Fintype.ofEquiv ((Σ k, graphLang.Relations k) ⊕ (Σ k, L_aux.Relations k))
    { toFun := Sum.elim (fun p => ⟨p.1, .inl p.2⟩) (fun p => ⟨p.1, .inr p.2⟩)
      invFun := fun p => match p with
        | ⟨k, .inl r⟩ => Sum.inl ⟨k, r⟩
        | ⟨k, .inr r⟩ => Sum.inr ⟨k, r⟩
      left_inv := by rintro (⟨k, r⟩ | ⟨k, r⟩) <;> rfl
      right_inv := by rintro ⟨k, r | r⟩ <;> rfl }

/-- A `DynFO` program over a finite relational auxiliary schema `L_aux` with `FO(≤, BIT)`
initialization and update formulas for edge insertions and deletions. -/
structure DynFOProgram (L_aux : Language.{0, 0}) [L_aux.IsRelational] where
  /-- Initialization formula for each auxiliary relation on the empty graph. -/
  init : ∀ {k : ℕ}, L_aux.Relations k → (language graphLang).Formula (Fin k)
  /-- Update formula for each auxiliary relation on `ins u v` (evaluated before the change). -/
  updateIns : ∀ {k : ℕ}, L_aux.Relations k →
    (language (stateLang L_aux)).Formula (Fin k ⊕ Fin 2)
  /-- Update formula for each auxiliary relation on `del u v` (evaluated before the change). -/
  updateDel : ∀ {k : ℕ}, L_aux.Relations k →
    (language (stateLang L_aux)).Formula (Fin k ⊕ Fin 2)

namespace DynFOProgram

variable {L_aux : Language.{0, 0}} [L_aux.IsRelational]

/-- Combined `(stateLang L_aux)`-structure of a graph `G` and auxiliary structure `A` on `Fin n`. -/
@[instance_reducible]
def stateStructure {n : ℕ} (G : SimpleGraph (Fin n)) (A : L_aux.Structure (Fin n)) :
    (stateLang L_aux).Structure (Fin n) :=
  @Language.sumStructure graphLang L_aux (Fin n) (graphStructure G) A

omit [L_aux.IsRelational] in
/-- Edge relation evaluation in `stateStructure G A`. -/
@[simp]
theorem stateStructure_relMap_edge {n : ℕ} (G : SimpleGraph (Fin n)) (A : L_aux.Structure (Fin n))
    (t : Fin 2 → Fin n) :
    (stateStructure G A).RelMap (.inl GraphRel.edge) t ↔ G.Adj (t 0) (t 1) :=
  Iff.rfl

omit [L_aux.IsRelational] in
/-- Auxiliary relation evaluation in `stateStructure G A`. -/
@[simp]
theorem stateStructure_relMap_aux {n : ℕ} (G : SimpleGraph (Fin n)) (A : L_aux.Structure (Fin n))
    {k : ℕ} (R : L_aux.Relations k) (t : Fin k → Fin n) :
    (stateStructure G A).RelMap (.inr R) t ↔ A.RelMap R t :=
  Iff.rfl

/-- Initial auxiliary structure produced by `prog` on the empty graph
`⊥ : SimpleGraph (Fin n)`. -/
@[instance_reducible]
def initAux (prog : DynFOProgram L_aux) (n : ℕ) [Fact (2 ≤ n)] : L_aux.Structure (Fin n) where
  funMap f := isEmptyElim f
  RelMap R t :=
    let _ : graphLang.Structure (Fin n) := graphStructure (⊥ : SimpleGraph (Fin n))
    (prog.init R).Realize t

/-- Relation evaluation in `prog.initAux n`. -/
@[simp]
theorem initAux_relMap (prog : DynFOProgram L_aux) (n : ℕ) [Fact (2 ≤ n)]
    {k : ℕ} (R : L_aux.Relations k) (t : Fin k → Fin n) :
    (prog.initAux n).RelMap R t ↔
      (let _ : graphLang.Structure (Fin n) := graphStructure (⊥ : SimpleGraph (Fin n))
       (prog.init R).Realize t) :=
  Iff.rfl

/-- Single-step update of the auxiliary structure under a graph change `δ`. -/
@[instance_reducible]
def stepAux (prog : DynFOProgram L_aux) {n : ℕ} [Fact (2 ≤ n)] (G : SimpleGraph (Fin n))
    (A : L_aux.Structure (Fin n)) (δ : GraphChange n) : L_aux.Structure (Fin n) where
  funMap f := isEmptyElim f
  RelMap R t :=
    let _ : (stateLang L_aux).Structure (Fin n) := stateStructure G A
    match δ with
      | .ins u v => (prog.updateIns R).Realize (Sum.elim t ![u, v])
      | .del u v => (prog.updateDel R).Realize (Sum.elim t ![u, v])

/-- Relation evaluation in `prog.stepAux G A (.ins u v)`. -/
@[simp]
theorem stepAux_ins_relMap (prog : DynFOProgram L_aux) {n : ℕ} [Fact (2 ≤ n)]
    (G : SimpleGraph (Fin n)) (A : L_aux.Structure (Fin n)) (u v : Fin n)
    {k : ℕ} (R : L_aux.Relations k) (t : Fin k → Fin n) :
    (prog.stepAux G A (.ins u v)).RelMap R t ↔
      (let _ : (stateLang L_aux).Structure (Fin n) := stateStructure G A
       (prog.updateIns R).Realize (Sum.elim t ![u, v])) :=
  Iff.rfl

/-- Relation evaluation in `prog.stepAux G A (.del u v)`. -/
@[simp]
theorem stepAux_del_relMap (prog : DynFOProgram L_aux) {n : ℕ} [Fact (2 ≤ n)]
    (G : SimpleGraph (Fin n)) (A : L_aux.Structure (Fin n)) (u v : Fin n)
    {k : ℕ} (R : L_aux.Relations k) (t : Fin k → Fin n) :
    (prog.stepAux G A (.del u v)).RelMap R t ↔
      (let _ : (stateLang L_aux).Structure (Fin n) := stateStructure G A
       (prog.updateDel R).Realize (Sum.elim t ![u, v])) :=
  Iff.rfl

/-- Run `prog` along a sequence of changes from an arbitrary starting graph and auxiliary state. -/
@[instance_reducible]
def runAuxFrom (prog : DynFOProgram L_aux) {n : ℕ} [Fact (2 ≤ n)] (G : SimpleGraph (Fin n))
    (A : L_aux.Structure (Fin n)) : List (GraphChange n) → L_aux.Structure (Fin n)
  | [] => A
  | δ :: rest => prog.runAuxFrom (applyChange G δ) (prog.stepAux G A δ) rest

/-- Run `prog` from the empty graph `⊥` and its `FO(≤, BIT)`-initialized auxiliary state. -/
@[instance_reducible]
def runAux (prog : DynFOProgram L_aux) {n : ℕ} [Fact (2 ≤ n)] (changes : List (GraphChange n)) :
    L_aux.Structure (Fin n) :=
  prog.runAuxFrom (⊥ : SimpleGraph (Fin n)) (prog.initAux n) changes

/-- Running along an empty change list keeps the current state. -/
@[simp]
theorem runAuxFrom_nil (prog : DynFOProgram L_aux) {n : ℕ} [Fact (2 ≤ n)]
    (G : SimpleGraph (Fin n)) (A : L_aux.Structure (Fin n)) :
    prog.runAuxFrom G A [] = A := by
  rfl

/-- Running along a cons list performs one step and recurses. -/
@[simp]
theorem runAuxFrom_cons (prog : DynFOProgram L_aux) {n : ℕ} [Fact (2 ≤ n)]
    (G : SimpleGraph (Fin n)) (A : L_aux.Structure (Fin n))
    (δ : GraphChange n) (rest : List (GraphChange n)) :
    prog.runAuxFrom G A (δ :: rest) =
      prog.runAuxFrom (applyChange G δ) (prog.stepAux G A δ) rest := by
  rfl

/-- Running along an appended sequence composes `runAuxFrom`. -/
@[simp]
theorem runAuxFrom_append (prog : DynFOProgram L_aux) {n : ℕ} [Fact (2 ≤ n)]
    (G : SimpleGraph (Fin n)) (A : L_aux.Structure (Fin n))
    (xs ys : List (GraphChange n)) :
    prog.runAuxFrom G A (xs ++ ys) =
      prog.runAuxFrom (applyChanges G xs) (prog.runAuxFrom G A xs) ys := by
  induction xs generalizing G A with
  | nil => rfl
  | cons δ rest ih => exact ih (applyChange G δ) (prog.stepAux G A δ)

/-- Induction principle for proving a state invariant `Inv G A` is preserved by `prog.runAux` along
all `P`-valid change sequences. -/
theorem invariant_runAux (prog : DynFOProgram L_aux)
    (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop)
    (Inv : ∀ {n : ℕ}, SimpleGraph (Fin n) → L_aux.Structure (Fin n) → Prop)
    (hinit : ∀ (n : ℕ) [Fact (2 ≤ n)], P (⊥ : SimpleGraph (Fin n)) → Inv ⊥ (prog.initAux n))
    (hstep : ∀ (n : ℕ) [Fact (2 ≤ n)] (G : SimpleGraph (Fin n)) (A : L_aux.Structure (Fin n))
      (δ : GraphChange n), P G → P (applyChange G δ) → Inv G A →
        Inv (applyChange G δ) (prog.stepAux G A δ))
    {n : ℕ} [Fact (2 ≤ n)] {changes : List (GraphChange n)}
    (hvalid : ValidChangeSeq P (⊥ : SimpleGraph (Fin n)) changes) :
    Inv (applyChanges ⊥ changes) (prog.runAux changes) := by
  suffices h : ∀ (G : SimpleGraph (Fin n)) (A : L_aux.Structure (Fin n))
      (xs : List (GraphChange n)), ValidChangeSeq P G xs → Inv G A →
        Inv (applyChanges G xs) (prog.runAuxFrom G A xs) by
    have hP0 : P (⊥ : SimpleGraph (Fin n)) := by
      cases changes with
      | nil => exact hvalid
      | cons _ _ => exact hvalid.1
    exact h ⊥ (prog.initAux n) changes hvalid (hinit n hP0)
  intro G A xs
  induction xs generalizing G A with
  | nil => intro _ hA; exact hA
  | cons δ rest ih =>
    intro hval hA
    have hP1 : P (applyChange G δ) := by
      cases rest with
      | nil => exact hval.2
      | cons _ _ => exact hval.2.1
    exact ih (applyChange G δ) (prog.stepAux G A δ) hval.2 (hstep n G A δ hval.1 hP1 hA)

/-- `prog` maintains a `k`-ary dynamic graph relation `Q` via designated symbol `ans` under
invariant `P` if `ans` always evaluates to `Q` after every `P`-valid sequence of edge changes from
`⊥`. -/
def MaintainsRel (prog : DynFOProgram L_aux) {k : ℕ} (ans : L_aux.Relations k)
    (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop)
    (Q : ∀ {n : ℕ}, SimpleGraph (Fin n) → (Fin k → Fin n) → Prop) : Prop :=
  ∀ (n : ℕ) [Fact (2 ≤ n)] (changes : List (GraphChange n)),
    ValidChangeSeq P (⊥ : SimpleGraph (Fin n)) changes →
      ∀ t : Fin k → Fin n,
        (prog.runAux changes).RelMap ans t ↔ Q (applyChanges ⊥ changes) t

end DynFOProgram

/-- A `k`-ary dynamic graph relation `Q` is in `DynFO` (under graph invariant `P`) if some `DynFO`
program over a finite relational auxiliary schema maintains it. -/
def InDynFORel {k : ℕ} (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop)
    (Q : ∀ {n : ℕ}, SimpleGraph (Fin n) → (Fin k → Fin n) → Prop) : Prop :=
  ∃ (L_aux : Language.{0, 0}) (_ : L_aux.IsRelational) (_ : Fintype (Σ m, L_aux.Relations m))
    (prog : DynFOProgram L_aux) (ans : L_aux.Relations k),
      prog.MaintainsRel ans P Q

/-- A Boolean dynamic graph query `Q` is in `DynFO` (under invariant `P`) if its nullary relation is
in `DynFO`. -/
def InDynFOQuery (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop)
    (Q : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) : Prop :=
  InDynFORel (k := 0) P (fun G _ => Q G)

/-! ### Parallel composition and `FO(≤, BIT)` view closure -/

/-- Auxiliary schema extending `L_aux` with one additional `k`-ary output relation symbol. -/
inductive ExtendRel (L_aux : Language.{0, 0}) (k : ℕ) : ℕ → Type
  /-- Original auxiliary relation symbol. -/
  | old {m : ℕ} (R : L_aux.Relations m) : ExtendRel L_aux k m
  /-- Designated `k`-ary derived relation symbol. -/
  | view : ExtendRel L_aux k k

/-- Extended relational language adding one `k`-ary view symbol to `L_aux`. -/
abbrev extendLang (L_aux : Language.{0, 0}) (k : ℕ) : Language.{0, 0} where
  Functions _ := Empty
  Relations := ExtendRel L_aux k

/-- `extendLang L_aux k` is relational. -/
instance instIsRelationalExtendLang (L_aux : Language.{0, 0}) (k : ℕ) :
    (extendLang L_aux k).IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- Finite enumeration of relation symbols in `extendLang L_aux k`. -/
instance instFintypeSigmaExtendLang (L_aux : Language.{0, 0}) (k : ℕ)
    [Fintype (Σ m, L_aux.Relations m)] :
    Fintype (Σ m, (extendLang L_aux k).Relations m) :=
  Fintype.ofEquiv (Option (Σ m, L_aux.Relations m))
    { toFun := fun o => match o with
        | none => ⟨k, .view⟩
        | some ⟨m, R⟩ => ⟨m, .old R⟩
      invFun := fun p => match p with
        | ⟨_, .view⟩ => none
        | ⟨m, .old R⟩ => some ⟨m, R⟩
      left_inv := by rintro (_ | ⟨m, R⟩) <;> rfl
      right_inv := by rintro ⟨m, R | _⟩ <;> rfl }

/-- Language inclusion from `stateLang L_aux` into `stateLang (extendLang L_aux k)`. -/
def extendStateHom (L_aux : Language.{0, 0}) [h : L_aux.IsRelational] (k : ℕ) :
    stateLang L_aux →ᴸ stateLang (extendLang L_aux k) where
  onFunction {n} f := match f with
    | .inl e => Empty.elim e
    | .inr f => let _ := h n; isEmptyElim f
  onRelation {_} r := match r with
    | .inl e => .inl e
    | .inr R => .inr (.old R)

/-- Ordered language inclusion lifting `extendStateHom`. -/
def extendOrderedHom (L_aux : Language.{0, 0}) [L_aux.IsRelational] (k : ℕ) :
    language (stateLang L_aux) →ᴸ language (stateLang (extendLang L_aux k)) :=
  LHom.sumMap (extendStateHom L_aux k) (LHom.id _)

/-- Lift an ordered term over `stateLang L₁` with variables `α ⊕ Fin b` to `stateLang L₂` with
variables `(α ⊕ Fin 2) ⊕ Fin b`. -/
def relabelStateTerm {L₁ L₂ : Language.{0, 0}} [L₁.IsRelational]
    {α : Type*} {b : ℕ} :
    (language (stateLang L₁)).Term (α ⊕ Fin b) →
    (language (stateLang L₂)).Term ((α ⊕ Fin 2) ⊕ Fin b)
  | .var (.inl a) => .var (.inl (.inl a))
  | .var (.inr j) => .var (.inr j)
  | .func (.inl f) _ => isEmptyElim f
  | .func (.inr c) _ => .func (.inr c) (fun i =>
      match c with
      | .zero => Fin.elim0 i
      | .one => Fin.elim0 i
      | .max => Fin.elim0 i)

private theorem realize_relabelStateTerm {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] {n : ℕ} [Fact (2 ≤ n)]
    [(stateLang L₁).Structure (Fin n)] [(stateLang L₂).Structure (Fin n)]
    {α : Type*} {b : ℕ} (t : (language (stateLang L₁)).Term (α ⊕ Fin b))
    (v : α → Fin n) (e : Fin 2 → Fin n) (xs : Fin b → Fin n) :
    (relabelStateTerm (L₁ := L₁) (L₂ := L₂) t).realize (Sum.elim (Sum.elim v e) xs) =
      t.realize (Sum.elim v xs) := by
  induction t with
  | var x => rcases x with a | j <;> rfl
  | func f _ =>
    rcases f with f | c
    · exact isEmptyElim f
    · cases c <;> rfl

/-- Substitute relation symbols in an ordered `(stateLang L₁)` formula by formulas over
`stateLang L₂` parameterized by the two change vertices `Fin 2`. -/
def substStateFormula {L₁ L₂ : Language.{0, 0}} [L₁.IsRelational]
    (sub : ∀ (m : ℕ), (stateLang L₁).Relations m →
      (language (stateLang L₂)).Formula (Fin m ⊕ Fin 2)) :
    ∀ {α : Type*} {b : ℕ},
      (language (stateLang L₁)).BoundedFormula α b →
      (language (stateLang L₂)).BoundedFormula (α ⊕ Fin 2) b
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ => .equal (relabelStateTerm t₁) (relabelStateTerm t₂)
  | _, _, .rel R ts =>
      match R with
      | .inl R₀ =>
        substFormulaIntoBounded (d := 0)
          (Sum.elim (fun i => relabelStateTerm (ts i)) (fun j => .var (.inl (.inr j))))
          (sub _ R₀)
      | .inr r => .rel (.inr r) fun i => relabelStateTerm (ts i)
  | _, _, .imp φ ψ => .imp (substStateFormula sub φ) (substStateFormula sub ψ)
  | _, _, .all φ => .all (substStateFormula sub φ)

/-- Semantic correctness of `substStateFormula`: when each substituted formula realizes the target
relation of `M₁` in `M₂`, the substituted formula realizes the same truth value. -/
theorem realize_substStateFormula {L₁ L₂ : Language.{0, 0}}
    (sub : ∀ (m : ℕ), (stateLang L₁).Relations m →
      (language (stateLang L₂)).Formula (Fin m ⊕ Fin 2))
    [L₁.IsRelational] {n : ℕ} [Fact (2 ≤ n)]
    [M₁ : (stateLang L₁).Structure (Fin n)] [M₂ : (stateLang L₂).Structure (Fin n)]
    (e : Fin 2 → Fin n)
    (hsub : ∀ {m : ℕ} (R : (stateLang L₁).Relations m) (xs : Fin m → Fin n),
      (sub m R).Realize (Sum.elim xs e) ↔ M₁.RelMap R xs)
    {α : Type*} {b : ℕ} (φ : (language (stateLang L₁)).BoundedFormula α b)
    (v : α → Fin n) (xs : Fin b → Fin n) :
    (substStateFormula sub φ).Realize (Sum.elim v e) xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => simp [substStateFormula, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp only [substStateFormula, BoundedFormula.Realize, realize_relabelStateTerm]
  | rel R ts =>
    rw [substStateFormula.eq_def]
    rcases R with R | r
    · dsimp only
      have h := realize_substFormulaIntoBounded (d := 0)
        (Sum.elim (fun i => relabelStateTerm (L₁ := L₁) (L₂ := L₂) (ts i))
          (fun j => Term.var (Sum.inl (Sum.inr j))))
        (sub _ R) (Sum.elim v e) xs Fin.elim0
      rw [fin_append_elim0] at h
      refine h.trans ?_
      have harg : (fun a : Fin _ ⊕ Fin 2 =>
          (Sum.elim (fun i => relabelStateTerm (L₁ := L₁) (L₂ := L₂) (ts i))
            (fun j => Term.var (Sum.inl (Sum.inr j))) a).realize (Sum.elim (Sum.elim v e) xs)) =
          Sum.elim (fun i => (ts i).realize (Sum.elim v xs)) e := by
        funext a
        rcases a with i | j
        · exact realize_relabelStateTerm (ts i) v e xs
        · rfl
      have hdef : (default : Fin 0 → Fin n) = Fin.elim0 := Subsingleton.elim _ _
      change (sub _ R).Realize _ ↔ M₁.RelMap R _
      rw [harg]
      exact hsub R (fun i => (ts i).realize (Sum.elim v xs))
    · cases r <;>
        simp only [BoundedFormula.Realize, realize_relabelStateTerm] <;>
        rfl
  | imp φ ψ ih₁ ih₂ =>
    simp only [substStateFormula, BoundedFormula.Realize, ih₁, ih₂]
  | all φ ih =>
    simp only [substStateFormula, BoundedFormula.Realize]
    exact forall_congr' fun a => ih (Fin.snoc xs a)

/-- `FO(≤, BIT)` formula expressing the updated edge relation after `ins u v`. -/
def edgeAfterInsFormula (L_aux : Language.{0, 0}) :
    (language (stateLang L_aux)).Formula (Fin 2 ⊕ Fin 2) :=
  let edgeAtom : (language (stateLang L_aux)).Formula (Fin 2 ⊕ Fin 2) :=
    Relations.formula₂ (.inl (.inl GraphRel.edge)) (.var (.inl 0)) (.var (.inl 1))
  let eqUV : (language (stateLang L_aux)).Formula (Fin 2 ⊕ Fin 2) :=
    (Term.equal (.var (.inl 0)) (.var (.inr 0)) ⊓ Term.equal (.var (.inl 1)) (.var (.inr 1))) ⊔
    (Term.equal (.var (.inl 0)) (.var (.inr 1)) ⊓ Term.equal (.var (.inl 1)) (.var (.inr 0)))
  let neXY : (language (stateLang L_aux)).Formula (Fin 2 ⊕ Fin 2) :=
    ∼(Term.equal (.var (.inl 0)) (.var (.inl 1)))
  edgeAtom ⊔ (eqUV ⊓ neXY)

/-- `FO(≤, BIT)` formula expressing the updated edge relation after `del u v`. -/
def edgeAfterDelFormula (L_aux : Language.{0, 0}) :
    (language (stateLang L_aux)).Formula (Fin 2 ⊕ Fin 2) :=
  let edgeAtom : (language (stateLang L_aux)).Formula (Fin 2 ⊕ Fin 2) :=
    Relations.formula₂ (.inl (.inl GraphRel.edge)) (.var (.inl 0)) (.var (.inl 1))
  let eqUV : (language (stateLang L_aux)).Formula (Fin 2 ⊕ Fin 2) :=
    (Term.equal (.var (.inl 0)) (.var (.inr 0)) ⊓ Term.equal (.var (.inl 1)) (.var (.inr 1))) ⊔
    (Term.equal (.var (.inl 0)) (.var (.inr 1)) ⊓ Term.equal (.var (.inl 1)) (.var (.inr 0)))
  edgeAtom ⊓ ∼eqUV

private theorem realize_edgeAfterInsFormula {L_aux : Language.{0, 0}}
    {n : ℕ} [Fact (2 ≤ n)] (G : SimpleGraph (Fin n)) (A : L_aux.Structure (Fin n))
    (xs : Fin 2 → Fin n) (u v : Fin n) :
    let _ : (stateLang L_aux).Structure (Fin n) := DynFOProgram.stateStructure G A
    (edgeAfterInsFormula L_aux).Realize (Sum.elim xs ![u, v]) ↔
      (applyChange G (.ins u v)).Adj (xs 0) (xs 1) := by
  let _ : (stateLang L_aux).Structure (Fin n) := DynFOProgram.stateStructure G A
  fo_simp [edgeAfterInsFormula, applyChange_ins_adj]
  rfl

private theorem realize_edgeAfterDelFormula {L_aux : Language.{0, 0}}
    {n : ℕ} [Fact (2 ≤ n)] (G : SimpleGraph (Fin n)) (A : L_aux.Structure (Fin n))
    (xs : Fin 2 → Fin n) (u v : Fin n) :
    let _ : (stateLang L_aux).Structure (Fin n) := DynFOProgram.stateStructure G A
    (edgeAfterDelFormula L_aux).Realize (Sum.elim xs ![u, v]) ↔
      (applyChange G (.del u v)).Adj (xs 0) (xs 1) := by
  let _ : (stateLang L_aux).Structure (Fin n) := DynFOProgram.stateStructure G A
  fo_simp [edgeAfterDelFormula, applyChange_del_adj]
  rfl

/-- Lift an ordered term over `stateLang L_aux` to `graphLang`. -/
def relabelInitTerm {L_aux : Language.{0, 0}} [L_aux.IsRelational] {α : Type*} {b : ℕ} :
    (language (stateLang L_aux)).Term (α ⊕ Fin b) → (language graphLang).Term (α ⊕ Fin b)
  | .var x => .var x
  | .func (.inl f) _ => isEmptyElim f
  | .func (.inr c) _ => .func (.inr c) (fun i =>
      match c with
      | .zero => Fin.elim0 i
      | .one => Fin.elim0 i
      | .max => Fin.elim0 i)

/-- Substitute relation symbols in an ordered `(stateLang L_aux)` formula by `(language graphLang)`
formulas (used for `FO`-definable initialization of derived views). -/
def substInitFormula {L_aux : Language.{0, 0}} [L_aux.IsRelational]
    (initF : ∀ (m : ℕ), L_aux.Relations m → (language graphLang).Formula (Fin m)) :
    ∀ {α : Type*} {b : ℕ},
      (language (stateLang L_aux)).BoundedFormula α b →
      (language graphLang).BoundedFormula α b
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ => .equal (relabelInitTerm t₁) (relabelInitTerm t₂)
  | _, _, .rel R ts =>
      match R with
      | .inl (.inl r) => .rel (.inl r) fun i => relabelInitTerm (ts i)
      | .inl (.inr R₀) =>
        substFormulaIntoBounded (d := 0) (fun i => relabelInitTerm (ts i)) (initF _ R₀)
      | .inr r => .rel (.inr r) fun i => relabelInitTerm (ts i)
  | _, _, .imp φ ψ => .imp (substInitFormula initF φ) (substInitFormula initF ψ)
  | _, _, .all φ => .all (substInitFormula initF φ)

private theorem realize_relabelInitTerm {L_aux : Language.{0, 0}} [L_aux.IsRelational]
    {n : ℕ} [Fact (2 ≤ n)] [graphLang.Structure (Fin n)] [(stateLang L_aux).Structure (Fin n)]
    {α : Type*} {b : ℕ} (t : (language (stateLang L_aux)).Term (α ⊕ Fin b))
    (v : α → Fin n) (xs : Fin b → Fin n) :
    (relabelInitTerm (L_aux := L_aux) t).realize (Sum.elim v xs) =
      t.realize (Sum.elim v xs) := by
  induction t with
  | var x => rfl
  | func f _ =>
    rcases f with f | c
    · exact isEmptyElim f
    · cases c <;> rfl

private theorem realize_substInitFormula {L_aux : Language.{0, 0}} [L_aux.IsRelational]
    {n : ℕ} [Fact (2 ≤ n)] (prog : DynFOProgram L_aux) {α : Type*} {b : ℕ}
    (φ : (language (stateLang L_aux)).BoundedFormula α b)
    (v : α → Fin n) (xs : Fin b → Fin n) :
    let _ : graphLang.Structure (Fin n) := graphStructure (⊥ : SimpleGraph (Fin n))
    let _ : (stateLang L_aux).Structure (Fin n) :=
      DynFOProgram.stateStructure ⊥ (prog.initAux n)
    (substInitFormula (fun _ => prog.init) φ).Realize v xs ↔ φ.Realize v xs := by
  let _ : graphLang.Structure (Fin n) := graphStructure (⊥ : SimpleGraph (Fin n))
  let _ : (stateLang L_aux).Structure (Fin n) := DynFOProgram.stateStructure ⊥ (prog.initAux n)
  induction φ with
  | falsum => simp [substInitFormula, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp only [substInitFormula, BoundedFormula.Realize, realize_relabelInitTerm]
  | rel R ts =>
    rw [substInitFormula.eq_def]
    rcases R with (r | R) | r
    · cases r
      simp only [BoundedFormula.Realize, realize_relabelInitTerm]
      rfl
    · dsimp only
      have h := realize_substFormulaIntoBounded (d := 0)
        (fun i => relabelInitTerm (L_aux := L_aux) (ts i)) (prog.init R) v xs Fin.elim0
      rw [fin_append_elim0] at h
      refine h.trans ?_
      have harg : (fun i => (relabelInitTerm (L_aux := L_aux) (ts i)).realize
          (Sum.elim v xs)) = fun i => (ts i).realize (Sum.elim v xs) :=
        funext fun i => realize_relabelInitTerm (L_aux := L_aux) (ts i) v xs
      change (prog.init R).Realize _ ↔ (prog.init R).Realize _
      rw [harg]
    · cases r <;>
        simp only [BoundedFormula.Realize, realize_relabelInitTerm] <;>
        rfl
  | imp φ ψ ih₁ ih₂ =>
    simp only [substInitFormula, BoundedFormula.Realize, ih₁, ih₂]
  | all φ ih =>
    simp only [substInitFormula, BoundedFormula.Realize]
    exact forall_congr' fun a => ih (Fin.snoc xs a)

private theorem realize_orderedSumMap {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] (f : L₁ →ᴸ L₂) {n : ℕ} [Fact (2 ≤ n)]
    (M₁ : L₁.Structure (Fin n)) (M₂ : L₂.Structure (Fin n))
    (hrel : ∀ {m : ℕ} (R : L₁.Relations m) (t : Fin m → Fin n),
      M₂.RelMap (f.onRelation R) t ↔ M₁.RelMap R t)
    {α : Type} {b : ℕ} (θ : (language L₁).BoundedFormula α b)
    (v : α → Fin n) (xs : Fin b → Fin n) :
    (let _ := M₂; ((LHom.sumMap f (LHom.id _)).onBoundedFormula θ).Realize v xs) ↔
      (let _ := M₁; θ.Realize v xs) := by
  let _ := M₁
  let _ := M₂
  have hterm : ∀ {k : ℕ} (t : (language L₁).Term (α ⊕ Fin k)) (ys : Fin k → Fin n),
      ((LHom.sumMap f (LHom.id _)).onTerm t).realize (Sum.elim v ys) =
        t.realize (Sum.elim v ys) := by
    intro k t ys
    induction t with
    | var _ => rfl
    | func g _ =>
      rcases g with g | c
      · exact isEmptyElim g
      · cases c <;> rfl
  induction θ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [LHom.onBoundedFormula, BoundedFormula.realize_bdEqual, BoundedFormula.Realize, hterm]
  | rel R ts =>
    simp only [LHom.onBoundedFormula, Relations.boundedFormula, BoundedFormula.Realize,
      Function.comp_apply]
    have hts : (fun i => ((LHom.sumMap f (LHom.id _)).onTerm (ts i)).realize (Sum.elim v xs)) =
        fun i => (ts i).realize (Sum.elim v xs) :=
      funext fun i => hterm (ts i) xs
    rw [hts]
    rcases R with R | r
    · exact hrel R _
    · cases r <;> rfl
  | imp θ₁ θ₂ ih₁ ih₂ =>
    simp only [LHom.onBoundedFormula, BoundedFormula.Realize, ih₁, ih₂]
  | all θ ih =>
    simp only [LHom.onBoundedFormula, BoundedFormula.Realize]
    exact forall_congr' fun a => ih (Fin.snoc xs a)

/-- Extend a `DynFOProgram` with an additional `FO(≤, BIT)`-definable `k`-ary derived relation
`φ`, keeping it synchronized after every change by substituting the update formulas into `φ`. -/
def DynFOProgram.addFOView {L_aux : Language.{0, 0}} [L_aux.IsRelational]
    (prog : DynFOProgram L_aux) {k : ℕ}
    (φ : (language (stateLang L_aux)).Formula (Fin k)) :
    DynFOProgram (extendLang L_aux k) where
  init := fun R => match R with
    | .old R₀ => prog.init R₀
    | .view => substInitFormula (fun _ => prog.init) φ
  updateIns := fun R => match R with
    | .old R₀ => (extendOrderedHom L_aux k).onFormula (prog.updateIns R₀)
    | .view => (extendOrderedHom L_aux k).onFormula <|
        substStateFormula (fun _ r => match r with
          | .inl .edge => edgeAfterInsFormula L_aux
          | .inr R₀ => prog.updateIns R₀) φ
  updateDel := fun R => match R with
    | .old R₀ => (extendOrderedHom L_aux k).onFormula (prog.updateDel R₀)
    | .view => (extendOrderedHom L_aux k).onFormula <|
        substStateFormula (fun _ r => match r with
          | .inl .edge => edgeAfterDelFormula L_aux
          | .inr R₀ => prog.updateDel R₀) φ

private theorem addFOView_invariant {L_aux : Language.{0, 0}} [L_aux.IsRelational]
    (prog : DynFOProgram L_aux) {k : ℕ} (φ : (language (stateLang L_aux)).Formula (Fin k))
    (n : ℕ) [Fact (2 ≤ n)] (changes : List (GraphChange n)) :
    (∀ {m : ℕ} (R : L_aux.Relations m) (t : Fin m → Fin n),
      ((prog.addFOView φ).runAux changes).RelMap (.old R) t ↔ (prog.runAux changes).RelMap R t) ∧
    (∀ (t : Fin k → Fin n),
      let _ : (stateLang L_aux).Structure (Fin n) :=
        DynFOProgram.stateStructure (applyChanges ⊥ changes) (prog.runAux changes)
      ((prog.addFOView φ).runAux changes).RelMap .view t ↔ φ.Realize t) := by
  let Inv : SimpleGraph (Fin n) →
      (extendLang L_aux k).Structure (Fin n) → L_aux.Structure (Fin n) → Prop :=
    fun G Aext A =>
      (∀ {m : ℕ} (R : L_aux.Relations m) (t : Fin m → Fin n),
        Aext.RelMap (.old R) t ↔ A.RelMap R t) ∧
      (∀ (t : Fin k → Fin n),
        let _ : (stateLang L_aux).Structure (Fin n) := DynFOProgram.stateStructure G A
        Aext.RelMap .view t ↔ φ.Realize t)
  suffices h : ∀ (G : SimpleGraph (Fin n)) (Aext : (extendLang L_aux k).Structure (Fin n))
      (A : L_aux.Structure (Fin n)) (xs : List (GraphChange n)),
      Inv G Aext A → Inv (applyChanges G xs) ((prog.addFOView φ).runAuxFrom G Aext xs)
        (prog.runAuxFrom G A xs) by
    refine h ⊥ ((prog.addFOView φ).initAux n) (prog.initAux n) changes ⟨?_, ?_⟩
    · intro m R t; rfl
    · intro t
      have h0 := realize_substInitFormula prog φ t default
      exact h0
  intro G Aext A xs
  induction xs generalizing G Aext A with
  | nil => exact id
  | cons δ rest ih =>
    intro hInv
    refine ih (applyChange G δ) ((prog.addFOView φ).stepAux G Aext δ) (prog.stepAux G A δ) ?_
    have hHom : ∀ {α : Type} (ψ : (language (stateLang L_aux)).Formula α) (v : α → Fin n),
        let _ : (stateLang (extendLang L_aux k)).Structure (Fin n) :=
          DynFOProgram.stateStructure G Aext
        let _ : (stateLang L_aux).Structure (Fin n) := DynFOProgram.stateStructure G A
        ((extendOrderedHom L_aux k).onFormula ψ).Realize v ↔ ψ.Realize v := by
      intro α ψ v
      exact realize_orderedSumMap (extendStateHom L_aux k)
        (DynFOProgram.stateStructure G A) (DynFOProgram.stateStructure G Aext)
        (fun {m} R xs => by
          rcases R with r | R₀
          · cases r; rfl
          · exact hInv.1 R₀ xs)
        ψ v default
    constructor
    · intro m R t
      cases δ with
      | ins u v => exact hHom (prog.updateIns R) (Sum.elim t ![u, v])
      | del u v => exact hHom (prog.updateDel R) (Sum.elim t ![u, v])
    · intro t
      cases δ with
      | ins u v =>
        refine (hHom _ (Sum.elim t ![u, v])).trans ?_
        let M₂ : (stateLang L_aux).Structure (Fin n) := DynFOProgram.stateStructure G A
        let M₁ : (stateLang L_aux).Structure (Fin n) :=
          DynFOProgram.stateStructure (applyChange G (.ins u v)) (prog.stepAux G A (.ins u v))
        exact @realize_substStateFormula L_aux L_aux
          (fun _ r => match r with
            | .inl .edge => edgeAfterInsFormula L_aux
            | .inr R₀ => prog.updateIns R₀)
          _ n _ M₁ M₂
          ![u, v]
          (fun {m} R xs => by
            rcases R with r | R₀
            · cases r; exact realize_edgeAfterInsFormula G A xs u v
            · rfl)
          (Fin k) 0 φ t default
      | del u v =>
        refine (hHom _ (Sum.elim t ![u, v])).trans ?_
        let M₂ : (stateLang L_aux).Structure (Fin n) := DynFOProgram.stateStructure G A
        let M₁ : (stateLang L_aux).Structure (Fin n) :=
          DynFOProgram.stateStructure (applyChange G (.del u v)) (prog.stepAux G A (.del u v))
        exact @realize_substStateFormula L_aux L_aux
          (fun _ r => match r with
            | .inl .edge => edgeAfterDelFormula L_aux
            | .inr R₀ => prog.updateDel R₀)
          _ n _ M₁ M₂
          ![u, v]
          (fun {m} R xs => by
            rcases R with r | R₀
            · cases r; exact realize_edgeAfterDelFormula G A xs u v
            · rfl)
          (Fin k) 0 φ t default

/-- Closure of `DynFO` under `FO(≤, BIT)` views: any `k`-ary relation `Q` definable by an
`FO(≤, BIT)` formula over the graph and auxiliary relations of a `DynFO` program `prog` is itself
in `DynFO`. -/
theorem inDynFORel_of_fo_view {L_aux : Language.{0, 0}} [L_aux.IsRelational]
    [Finite (Σ m, L_aux.Relations m)] (prog : DynFOProgram L_aux)
    {k : ℕ} (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop)
    (Q : ∀ {n : ℕ}, SimpleGraph (Fin n) → (Fin k → Fin n) → Prop)
    (φ : (language (stateLang L_aux)).Formula (Fin k))
    (hφ : ∀ (n : ℕ) [Fact (2 ≤ n)] (changes : List (GraphChange n)),
      ValidChangeSeq P (⊥ : SimpleGraph (Fin n)) changes →
        ∀ t : Fin k → Fin n,
          let _ : (stateLang L_aux).Structure (Fin n) :=
            DynFOProgram.stateStructure (applyChanges ⊥ changes) (prog.runAux changes)
          φ.Realize t ↔ Q (applyChanges ⊥ changes) t) :
    InDynFORel P Q := by
  have _ : Fintype (Σ m, L_aux.Relations m) := Fintype.ofFinite _
  refine ⟨extendLang L_aux k, inferInstance, inferInstance, prog.addFOView φ, .view, ?_⟩
  intro n _ changes hval t
  exact ((addFOView_invariant prog φ n changes).2 t).trans (hφ n changes hval t)

/-- Closure of `DynFO` Boolean queries under `FO(≤, BIT)` views. -/
theorem inDynFOQuery_of_fo_view {L_aux : Language.{0, 0}} [L_aux.IsRelational]
    [Finite (Σ m, L_aux.Relations m)] (prog : DynFOProgram L_aux)
    (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop)
    (Q : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop)
    (φ : (language (stateLang L_aux)).Formula (Fin 0))
    (hφ : ∀ (n : ℕ) [Fact (2 ≤ n)] (changes : List (GraphChange n)),
      ValidChangeSeq P (⊥ : SimpleGraph (Fin n)) changes →
        ∀ t : Fin 0 → Fin n,
          let _ : (stateLang L_aux).Structure (Fin n) :=
            DynFOProgram.stateStructure (applyChanges ⊥ changes) (prog.runAux changes)
          φ.Realize t ↔ Q (applyChanges ⊥ changes)) :
    InDynFOQuery P Q :=
  inDynFORel_of_fo_view prog P (fun G _ => Q G) φ hφ

/-- Language embedding of `stateLang L₁` into `stateLang (L₁.sum L₂)`. -/
def prodLeftStateHom (L₁ L₂ : Language.{0, 0}) :
    stateLang L₁ →ᴸ stateLang (L₁.sum L₂) where
  onFunction {_} f := match f with
    | .inl e => Empty.elim e
    | .inr f => .inr (.inl f)
  onRelation {_} r := match r with
    | .inl e => .inl e
    | .inr R => .inr (.inl R)

/-- Ordered language embedding of `stateLang L₁` into `stateLang (L₁.sum L₂)`. -/
def prodLeftHom (L₁ L₂ : Language.{0, 0}) :
    language (stateLang L₁) →ᴸ language (stateLang (L₁.sum L₂)) :=
  LHom.sumMap (prodLeftStateHom L₁ L₂) (LHom.id _)

/-- Language embedding of `stateLang L₂` into `stateLang (L₁.sum L₂)`. -/
def prodRightStateHom (L₁ L₂ : Language.{0, 0}) :
    stateLang L₂ →ᴸ stateLang (L₁.sum L₂) where
  onFunction {_} f := match f with
    | .inl e => Empty.elim e
    | .inr f => .inr (.inr f)
  onRelation {_} r := match r with
    | .inl e => .inl e
    | .inr R => .inr (.inr R)

/-- Ordered language embedding of `stateLang L₂` into `stateLang (L₁.sum L₂)`. -/
def prodRightHom (L₁ L₂ : Language.{0, 0}) :
    language (stateLang L₂) →ᴸ language (stateLang (L₁.sum L₂)) :=
  LHom.sumMap (prodRightStateHom L₁ L₂) (LHom.id _)

/-- `L₁.sum L₂` is relational when both `L₁` and `L₂` are relational. -/
instance instIsRelationalSumAux (L₁ L₂ : Language.{0, 0})
    [h₁ : L₁.IsRelational] [h₂ : L₂.IsRelational] :
    (L₁.sum L₂).IsRelational := fun n =>
  let _ := h₁ n
  let _ := h₂ n
  inferInstanceAs (IsEmpty (L₁.Functions n ⊕ L₂.Functions n))

/-- Finite enumeration of relation symbols in `L₁.sum L₂`. -/
instance instFintypeSigmaSumAux (L₁ L₂ : Language.{0, 0})
    [Fintype (Σ k, L₁.Relations k)] [Fintype (Σ k, L₂.Relations k)] :
    Fintype (Σ k, (L₁.sum L₂).Relations k) :=
  Fintype.ofEquiv ((Σ k, L₁.Relations k) ⊕ (Σ k, L₂.Relations k))
    { toFun := Sum.elim (fun p => ⟨p.1, .inl p.2⟩) (fun p => ⟨p.1, .inr p.2⟩)
      invFun := fun p => match p with
        | ⟨k, .inl r⟩ => Sum.inl ⟨k, r⟩
        | ⟨k, .inr r⟩ => Sum.inr ⟨k, r⟩
      left_inv := by rintro (⟨k, r⟩ | ⟨k, r⟩) <;> rfl
      right_inv := by rintro ⟨k, r | r⟩ <;> rfl }

/-- Parallel product of two `DynFO` programs maintaining both auxiliary schemas simultaneously. -/
def DynFOProgram.prod {L₁ L₂ : Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational]
    (prog₁ : DynFOProgram L₁) (prog₂ : DynFOProgram L₂) : DynFOProgram (L₁.sum L₂) where
  init := fun R => match R with
    | .inl R₁ => prog₁.init R₁
    | .inr R₂ => prog₂.init R₂
  updateIns := fun R => match R with
    | .inl R₁ => (prodLeftHom L₁ L₂).onFormula (prog₁.updateIns R₁)
    | .inr R₂ => (prodRightHom L₁ L₂).onFormula (prog₂.updateIns R₂)
  updateDel := fun R => match R with
    | .inl R₁ => (prodLeftHom L₁ L₂).onFormula (prog₁.updateDel R₁)
    | .inr R₂ => (prodRightHom L₁ L₂).onFormula (prog₂.updateDel R₂)

/-- Running the product `prog₁.prod prog₂` agrees componentwise with `prog₁` and `prog₂`. -/
theorem DynFOProgram.prod_runAux {L₁ L₂ : Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational]
    (prog₁ : DynFOProgram L₁) (prog₂ : DynFOProgram L₂) (n : ℕ) [Fact (2 ≤ n)]
    (changes : List (GraphChange n)) :
    (∀ {m : ℕ} (R₁ : L₁.Relations m) (t : Fin m → Fin n),
      ((prog₁.prod prog₂).runAux changes).RelMap (.inl R₁) t ↔
        (prog₁.runAux changes).RelMap R₁ t) ∧
    (∀ {m : ℕ} (R₂ : L₂.Relations m) (t : Fin m → Fin n),
      ((prog₁.prod prog₂).runAux changes).RelMap (.inr R₂) t ↔
        (prog₂.runAux changes).RelMap R₂ t) := by
  let Inv : (L₁.sum L₂).Structure (Fin n) →
      L₁.Structure (Fin n) → L₂.Structure (Fin n) → Prop :=
    fun A A₁ A₂ =>
      (∀ {m : ℕ} (R₁ : L₁.Relations m) (t : Fin m → Fin n),
        A.RelMap (.inl R₁) t ↔ A₁.RelMap R₁ t) ∧
      (∀ {m : ℕ} (R₂ : L₂.Relations m) (t : Fin m → Fin n),
        A.RelMap (.inr R₂) t ↔ A₂.RelMap R₂ t)
  suffices h : ∀ (G : SimpleGraph (Fin n)) (A : (L₁.sum L₂).Structure (Fin n))
      (A₁ : L₁.Structure (Fin n)) (A₂ : L₂.Structure (Fin n)) (xs : List (GraphChange n)),
      Inv A A₁ A₂ →
        Inv ((prog₁.prod prog₂).runAuxFrom G A xs)
          (prog₁.runAuxFrom G A₁ xs) (prog₂.runAuxFrom G A₂ xs) by
    exact h ⊥ ((prog₁.prod prog₂).initAux n) (prog₁.initAux n) (prog₂.initAux n) changes
      ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  intro G A A₁ A₂ xs
  induction xs generalizing G A A₁ A₂ with
  | nil => exact id
  | cons δ rest ih =>
    intro hInv
    refine ih (applyChange G δ) ((prog₁.prod prog₂).stepAux G A δ)
      (prog₁.stepAux G A₁ δ) (prog₂.stepAux G A₂ δ) ?_
    constructor
    · intro m R₁ t
      let _ : (stateLang (L₁.sum L₂)).Structure (Fin n) := DynFOProgram.stateStructure G A
      let _ : (stateLang L₁).Structure (Fin n) := DynFOProgram.stateStructure G A₁
      have hrelL : ∀ {l : ℕ} (R : (stateLang L₁).Relations l) (ys : Fin l → Fin n),
          (DynFOProgram.stateStructure G A).RelMap ((prodLeftStateHom L₁ L₂).onRelation R) ys ↔
            (DynFOProgram.stateStructure G A₁).RelMap R ys := by
        intro l R ys
        rcases R with r | R₀
        · cases r; rfl
        · exact hInv.1 R₀ ys
      cases δ with
      | ins u v =>
        exact realize_orderedSumMap (prodLeftStateHom L₁ L₂)
          (DynFOProgram.stateStructure G A₁) (DynFOProgram.stateStructure G A) hrelL
          (prog₁.updateIns R₁) (Sum.elim t ![u, v]) default
      | del u v =>
        exact realize_orderedSumMap (prodLeftStateHom L₁ L₂)
          (DynFOProgram.stateStructure G A₁) (DynFOProgram.stateStructure G A) hrelL
          (prog₁.updateDel R₁) (Sum.elim t ![u, v]) default
    · intro m R₂ t
      have hrelR : ∀ {l : ℕ} (R : (stateLang L₂).Relations l) (ys : Fin l → Fin n),
          (DynFOProgram.stateStructure G A).RelMap ((prodRightStateHom L₁ L₂).onRelation R) ys ↔
            (DynFOProgram.stateStructure G A₂).RelMap R ys := by
        intro l R ys
        rcases R with r | R₀
        · cases r; rfl
        · exact hInv.2 R₀ ys
      cases δ with
      | ins u v =>
        exact realize_orderedSumMap (prodRightStateHom L₁ L₂)
          (DynFOProgram.stateStructure G A₂) (DynFOProgram.stateStructure G A) hrelR
          (prog₂.updateIns R₂) (Sum.elim t ![u, v]) default
      | del u v =>
        exact realize_orderedSumMap (prodRightStateHom L₁ L₂)
          (DynFOProgram.stateStructure G A₂) (DynFOProgram.stateStructure G A) hrelR
          (prog₂.updateDel R₂) (Sum.elim t ![u, v]) default

/-! ### `AC⁰` circuit compilation for `DynFO` programs -/

/-- Equivalence between `Fin k ⊕ Fin 2` and `Fin (k + 2)` matching `Fin.append`. -/
def sumFinTwoEquiv (k : ℕ) : (Fin k ⊕ Fin 2) ≃ Fin (k + 2) :=
  finSumFinEquiv

/-- Convert a `DynFO` update formula over `Fin k ⊕ Fin 2` into a `(k + 2)`-variable bounded
formula over `Empty`. -/
def updateFormulaToBounded {L : Language.{0, 0}} {k : ℕ}
    (φ : (language L).Formula (Fin k ⊕ Fin 2)) :
    (language L).BoundedFormula Empty (k + 2) :=
  formulaToBounded (φ.relabel (sumFinTwoEquiv k).toFun)

/-- `updateFormulaToBounded` agrees with the original update formula on `Fin.append t ![u, v]`. -/
theorem realize_updateFormulaToBounded {L : Language.{0, 0}} {k : ℕ}
    (φ : (language L).Formula (Fin k ⊕ Fin 2))
    {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    (t : Fin k → Fin n) (u v : Fin n) :
    (updateFormulaToBounded φ).Realize Empty.elim (Fin.append t ![u, v]) ↔
      φ.Realize (Sum.elim t ![u, v]) := by
  rw [updateFormulaToBounded, realize_formulaToBounded, Formula.realize_relabel]
  refine iff_of_eq (congrArg φ.Realize (funext fun x => ?_))
  rcases x with i | j
  · simp [sumFinTwoEquiv]
  · simp [sumFinTwoEquiv]

/-- Polynomial upper bound on the number of atomic facts of any finite relational schema `L` on
`Fin n`. -/
theorem card_atom_le_poly (L : Language.{0, 0})
    [Fintype (Σ k, L.Relations k)] :
    ∃ (c d : ℕ), ∀ n : ℕ, 1 ≤ n → Fintype.card (Atom L n) ≤ c * n ^ d := by
  classical
  let s : Finset (Σ k, L.Relations k) := Finset.univ
  let d : ℕ := s.sup Sigma.fst
  refine ⟨s.card, d, fun n hn => ?_⟩
  change Fintype.card (Σ R : Σ k, L.Relations k, Fin R.1 → Fin n) ≤ s.card * n ^ d
  rw [Fintype.card_sigma]
  calc ∑ R ∈ s, Fintype.card (Fin R.1 → Fin n)
      = ∑ R ∈ s, n ^ R.1 := by
        refine Finset.sum_congr rfl fun R _ => ?_
        simp
    _ ≤ ∑ _R ∈ s, n ^ d := by
        refine Finset.sum_le_sum fun R hR => ?_
        exact Nat.pow_le_pow_right hn (Finset.le_sup (f := Sigma.fst) hR)
    _ = s.card * n ^ d := by simp

/-- Compilation of `DynFO` into constant-depth, polynomial-size unbounded fan-in Boolean circuits
(`AC⁰`) with polynomial-size auxiliary bit tables. -/
theorem DynFOProgram.exists_ac0_update_circuits {L_aux : Language.{0, 0}} [L_aux.IsRelational]
    [Fintype (Σ k, L_aux.Relations k)] (prog : DynFOProgram L_aux) :
    ∃ (depthBound sizeCoeff sizeDeg auxCoeff auxDeg : ℕ),
      (∀ n : ℕ, 1 ≤ n → Fintype.card (Atom L_aux n) ≤ auxCoeff * n ^ auxDeg) ∧
      (∀ (n : ℕ) [Fact (2 ≤ n)] {N : ℕ} (e : Atom (stateLang L_aux) n ≃ Fin N)
        {k : ℕ} (R : L_aux.Relations k) (t : Fin k → Fin n) (δ : GraphChange n),
        ∃ C : Circuit Unbounded.signature N 1,
          C.depth ≤ depthBound ∧
          C.size ≤ sizeCoeff * (n + 2) ^ sizeDeg ∧
          ∀ (G : SimpleGraph (Fin n)) (A : L_aux.Structure (Fin n)),
            let _ : (stateLang L_aux).Structure (Fin n) := DynFOProgram.stateStructure G A
            C.eval Unbounded.interpretation (atomsOf (L := stateLang L_aux) (Equiv.refl _) ∘
              e.symm) 0 = true ↔ (prog.stepAux G A δ).RelMap R t) := by
  classical
  obtain ⟨auxCoeff, auxDeg, haux⟩ := card_atom_le_poly L_aux
  let syms : Finset (Σ k, L_aux.Relations k) := Finset.univ
  let depthIns : ℕ := syms.sup fun p => foDepth (updateFormulaToBounded (prog.updateIns p.2))
  let depthDel : ℕ := syms.sup fun p => foDepth (updateFormulaToBounded (prog.updateDel p.2))
  let sizeIns : ℕ := syms.sup fun p => foSize (updateFormulaToBounded (prog.updateIns p.2))
  let sizeDel : ℕ := syms.sup fun p => foSize (updateFormulaToBounded (prog.updateDel p.2))
  let depthBound : ℕ := max depthIns depthDel
  let sizeBound : ℕ := max sizeIns sizeDel
  refine ⟨depthBound, sizeBound, sizeBound, auxCoeff, auxDeg, haux, ?_⟩
  intro n _ N e k R t δ
  cases δ with
  | ins u v =>
    let ψ := updateFormulaToBounded (prog.updateIns R)
    let F := Cslib.Circuits.Boolean.ModelChecking.Ordered.toUnbounded e ψ (Fin.append t ![u, v])
    refine ⟨F.toCircuit, ?_, ?_, ?_⟩
    · calc F.toCircuit.depth ≤ F.depth := F.depth_toCircuit_le
        _ ≤ foDepth ψ :=
            Cslib.Circuits.Boolean.ModelChecking.Ordered.depth_toUnbounded_le e ψ _
        _ ≤ depthIns := Finset.le_sup (f := fun p : Σ k, L_aux.Relations k =>
            foDepth (updateFormulaToBounded (prog.updateIns p.2))) (Finset.mem_univ ⟨k, R⟩)
        _ ≤ depthBound := le_max_left _ _
    · have hsz : foSize ψ ≤ sizeBound :=
        (Finset.le_sup (f := fun p : Σ k, L_aux.Relations k =>
          foSize (updateFormulaToBounded (prog.updateIns p.2)))
          (Finset.mem_univ ⟨k, R⟩)).trans (le_max_left _ _)
      calc F.toCircuit.size = F.size := F.size_toCircuit
        _ ≤ foSize ψ * (n + 2) ^ foSize ψ :=
            Cslib.Circuits.Boolean.ModelChecking.Ordered.size_toUnbounded_le e ψ _
        _ ≤ sizeBound * (n + 2) ^ sizeBound :=
            Nat.mul_le_mul hsz (Nat.pow_le_pow_right (by omega) hsz)
    · intro G A _
      rw [Cslib.Circuits.Formula.eval_toCircuit]
      exact (Cslib.Circuits.Boolean.ModelChecking.Ordered.eval_toUnbounded_atomsOf
        e ψ (Fin.append t ![u, v])).trans
        (realize_updateFormulaToBounded (prog.updateIns R) t u v)
  | del u v =>
    let ψ := updateFormulaToBounded (prog.updateDel R)
    let F := Cslib.Circuits.Boolean.ModelChecking.Ordered.toUnbounded e ψ (Fin.append t ![u, v])
    refine ⟨F.toCircuit, ?_, ?_, ?_⟩
    · calc F.toCircuit.depth ≤ F.depth := F.depth_toCircuit_le
        _ ≤ foDepth ψ :=
            Cslib.Circuits.Boolean.ModelChecking.Ordered.depth_toUnbounded_le e ψ _
        _ ≤ depthDel := Finset.le_sup (f := fun p : Σ k, L_aux.Relations k =>
            foDepth (updateFormulaToBounded (prog.updateDel p.2))) (Finset.mem_univ ⟨k, R⟩)
        _ ≤ depthBound := le_max_right _ _
    · have hsz : foSize ψ ≤ sizeBound :=
        (Finset.le_sup (f := fun p : Σ k, L_aux.Relations k =>
          foSize (updateFormulaToBounded (prog.updateDel p.2)))
          (Finset.mem_univ ⟨k, R⟩)).trans (le_max_right _ _)
      calc F.toCircuit.size = F.size := F.size_toCircuit
        _ ≤ foSize ψ * (n + 2) ^ foSize ψ :=
            Cslib.Circuits.Boolean.ModelChecking.Ordered.size_toUnbounded_le e ψ _
        _ ≤ sizeBound * (n + 2) ^ sizeBound :=
            Nat.mul_le_mul hsz (Nat.pow_le_pow_right (by omega) hsz)
    · intro G A _
      rw [Cslib.Circuits.Formula.eval_toCircuit]
      exact (Cslib.Circuits.Boolean.ModelChecking.Ordered.eval_toUnbounded_atomsOf
        e ψ (Fin.append t ![u, v])).trans
        (realize_updateFormulaToBounded (prog.updateDel R) t u v)

/-- Dynamic graph adjacency is maintainable in `DynFO`. -/
theorem adj_inDynFORel :
    InDynFORel (k := 2) (fun _ => True) (fun G t => G.Adj (t 0) (t 1)) := by
  let prog : DynFOProgram graphLang :=
    { init := fun R => match R with | .edge => ⊥
      updateIns := fun R => match R with | .edge => edgeAfterInsFormula graphLang
      updateDel := fun R => match R with | .edge => edgeAfterDelFormula graphLang }
  refine ⟨graphLang, inferInstance, inferInstance, prog, .edge, ?_⟩
  intro n _ changes _ t
  have hInv : ∀ G : SimpleGraph (Fin n), ∀ A : graphLang.Structure (Fin n),
      (∀ x : Fin 2 → Fin n, A.RelMap .edge x ↔ G.Adj (x 0) (x 1)) →
      ∀ xs : List (GraphChange n),
        ∀ x : Fin 2 → Fin n,
          (prog.runAuxFrom G A xs).RelMap .edge x ↔ (applyChanges G xs).Adj (x 0) (x 1) := by
    intro G A hA xs
    induction xs generalizing G A with
    | nil => exact hA
    | cons δ rest ih =>
      refine ih (applyChange G δ) (prog.stepAux G A δ) (fun x => ?_)
      cases δ with
      | ins u v => exact realize_edgeAfterInsFormula G A x u v
      | del u v => exact realize_edgeAfterDelFormula G A x u v
  exact hInv ⊥ (prog.initAux n) (fun x => by
    change False ↔ (⊥ : SimpleGraph (Fin n)).Adj (x 0) (x 1)
    simp) changes t

end Cslib.Logics.FirstOrder.Ordered.DynFO
