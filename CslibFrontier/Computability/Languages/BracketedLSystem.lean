/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Tree.Basic
public import Cslib.Computability.Languages.LanguageHom
import CslibFrontier.Computability.Automata.Tree.Ogden
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bracketed L-Systems and Axial-Tree Interpretation

Bracketed L-systems model branching plant architectures by adjoining matched branch delimiters
`[` and `]` to a module alphabet and applying parallel word homomorphisms
[PrusinkiewiczHammelHananMech1997]. This module formalizes the symbolic and ranked-tree
foundations of bracketed D0L-systems directly atop CSLib's language homomorphisms (`Language.Hom`)
and Frontier's ranked trees and bottom-up tree automata (`Cslib.Automata.Tree`):

* **Bracketed strings and parallel rewriting** (`BracketSymbol`, `WellBracketed`, `bracketDepth`,
  `bracketHom`): well-bracketed strings over an arbitrary module alphabet `α`, their pushdown
  stack-depth characterization, decidability, and bracket balance
  (`wellBracketed_iff_bracketDepth`, `WellBracketed.count_openBranch_eq_count_closeBranch`), and
  bracket-preserving word homomorphisms via `Language.Hom.lift` that preserve well-bracketedness
  under iteration (`WellBracketed.map_bracketHom`, `WellBracketed.iterate_bracketHom`).
* **Axial trees as ranked trees** (`AxialOp`, `axialAlphabet`, `toBracketWord`, `parseAxial`,
  `axialEquiv`): an axial tree distinguishes at most one straight continuation along the current
  axis from lateral side branches [PrusinkiewiczHammelHananMech1997]. Over a finite module
  alphabet `α`, axial trees are represented directly as ranked trees `RTree (axialAlphabet α)` over
  the signature `tip` (rank `0`), `step a` (rank `1`), and `branch` (rank `2`), in bijection with
  well-bracketed strings (`axialEquiv`), with exact size and symbol-count correspondences
  (`size_toBracketWord`, `countSym_step_eq_count`, `countSym_branch_eq_count_open`).
* **Axial-tree rewriting and growth recurrences** (`appendAxis`, `rewriteTree`): parallel rewriting
  directly on `RTree (axialAlphabet α)` commutes with iterated `bracketHom`
  (`toBracketWord_rewriteTree`, `toBracketWord_iterate_rewriteTree`,
  `parseAxial_iterate_bracketHom`) and satisfies exact symbol-count, linear module-count, and
  lateral-branch-count recurrences (`countSym_rewriteTree`, `countSym_step_rewriteTree`,
  `countSym_branch_rewriteTree`).
* **Stack-based turtle interpretation** (`TurtleResult`, `turtleTrace`, `evalMainAxis`,
  `evalTreeTrace`): for an arbitrary turtle state transition `step : State → α → State`, linear
  push/pop execution on a bracketed string never underflows on well-bracketed input, restores the
  initial stack, and matches direct recursive traversal of the axial tree
  (`turtleTrace_toBracketWord`).
* **Dichotomous branching plant model** (`BinaryPlantSym`, `binaryPlantTreeRule`,
  `binaryPlantTree`, `binaryPlantWord`, `validShootAutomaton`): the bracketed D0L-system with axiom
  `A` and productions `I ↦ II`, `A ↦ I[A]A`. We prove its exact recursive axial-tree structure
  (`binaryPlantTree_succ`), exact apex, branch, internode, main-axis, and tree-size formulas,
  acceptance of every developmental stage by an explicit bottom-up `TreeAutomaton` enforcing
  well-formed shoot syntax (`binaryPlantTree_mem_validShootAutomaton`), and non-regularity of the
  exact developmental tree sequence via the tree pumping lemma
  (`not_isRegular_range_binaryPlantTree`).

Scope note: this module covers the symbolic bracketed D0L, axial-tree, and abstract turtle-stack
aspects of [PrusinkiewiczHammelHananMech1997] (Vol. 3, Ch. 9, pp. 535–597); continuous 3D
geometric turtle coordinates, context-sensitive/parametric/stochastic L-systems, and rendering are
outside scope.

## Main definitions

* `Cslib.Language.BracketSymbol`, `Cslib.Language.WellBracketed`, `Cslib.Language.bracketDepth`:
  bracketed alphabets, well-bracketed words, and pushdown stack depth.
* `Cslib.Language.bracketHom`: bracket-preserving `Language.Hom` lifting module productions.
* `Cslib.Language.AxialOp`, `Cslib.Language.axialAlphabet`, `Cslib.Language.toBracketWord`,
  `Cslib.Language.parseAxial`, `Cslib.Language.axialEquiv`: ranked-tree representation of axial
  trees and its bijection with well-bracketed strings.
* `Cslib.Language.appendAxis`, `Cslib.Language.rewriteTree`: axial concatenation and parallel
  rewriting on ranked axial trees.
* `Cslib.Language.TurtleResult`, `Cslib.Language.turtleTrace`, `Cslib.Language.evalMainAxis`,
  `Cslib.Language.evalTreeTrace`: abstract stack-based turtle semantics and recursive tree
  evaluation.
* `Cslib.Language.BinaryPlantSym`, `Cslib.Language.binaryPlantTreeRule`,
  `Cslib.Language.binaryPlantTree`, `Cslib.Language.binaryPlantWord`,
  `Cslib.Language.validShootAutomaton`: dichotomous branching plant D0L-system and shoot-syntax
  bottom-up tree automaton.

## Main results

* `Cslib.Language.wellBracketed_iff_bracketDepth`,
  `Cslib.Language.WellBracketed.count_openBranch_eq_count_closeBranch`: well-bracketedness is
  equivalent to zero terminal stack depth with no underflow and implies equal `[` and `]` counts.
* `Cslib.Language.WellBracketed.iterate_bracketHom`: bracket-preserving D0L iteration preserves
  well-bracketedness.
* `Cslib.Language.parseAxial_toBracketWord`, `Cslib.Language.toBracketWord_of_parseAxial`,
  `Cslib.Language.parseAxial_isSome_iff`: exact parser soundness, completeness, and round-trip.
* `Cslib.Language.toBracketWord_iterate_rewriteTree`,
  `Cslib.Language.parseAxial_iterate_bracketHom`: iterated axial-tree rewriting commutes with
  iterated bracketed string rewriting.
* `Cslib.Language.countSym_rewriteTree`, `Cslib.Language.countSym_step_rewriteTree`,
  `Cslib.Language.countSym_branch_rewriteTree`: exact symbol-count, module-count, and branch-count
  recurrences under parallel axial-tree rewriting.
* `Cslib.Language.turtleTrace_toBracketWord`, `Cslib.Language.turtleTrace_binaryPlantWord`:
  stack-based turtle execution matches direct recursive axial-tree interpretation and preserves the
  stack.
* `Cslib.Language.binaryPlantTree_succ`, `Cslib.Language.binaryPlant_apexCount`,
  `Cslib.Language.binaryPlant_branchCount`, `Cslib.Language.binaryPlant_internodeCount`,
  `Cslib.Language.binaryPlant_size`, `Cslib.Language.binaryPlant_mainAxis_length`: structural
  recurrence and exact growth laws of the dichotomous branching plant.
* `Cslib.Language.binaryPlantTree_mem_validShootAutomaton`,
  `Cslib.Language.not_isRegular_range_binaryPlantTree`: every stage lies in a regular shoot
  language, while the exact developmental tree sequence is not regular.

## References

* [P. Prusinkiewicz, M. Hammel, J. Hanan, R. Měch, *Visual Models of Plant Development*]
  [PrusinkiewiczHammelHananMech1997] (Handbook of Formal Languages, Vol. 3, Ch. 9, pp. 535–597)
-/

public section

universe u

namespace Cslib.Language

open Cslib.Automata.Tree

/-! ### Bracketed strings, stack depth, and bracket-preserving homomorphisms -/

/-- A symbol of a bracketed L-system over a module alphabet `α`: either a module symbol, an
opening branch delimiter `[`, or a closing branch delimiter `]`
[PrusinkiewiczHammelHananMech1997]. -/
inductive BracketSymbol (α : Type u) : Type u
  /-- A module symbol from `α`. -/
  | sym (a : α) : BracketSymbol α
  /-- Opening branch bracket `[`. -/
  | openBranch : BracketSymbol α
  /-- Closing branch bracket `]`. -/
  | closeBranch : BracketSymbol α
  deriving DecidableEq, Repr

/-- A bracketed word is well-bracketed when every opening bracket `[` matches a closing bracket
`]` with proper nesting [PrusinkiewiczHammelHananMech1997]. -/
inductive WellBracketed {α : Type u} : List (BracketSymbol α) → Prop
  /-- The empty word is well-bracketed. -/
  | nil : WellBracketed []
  /-- Prepending a module symbol preserves well-bracketedness. -/
  | sym (a : α) {w : List (BracketSymbol α)} :
      WellBracketed w → WellBracketed (.sym a :: w)
  /-- Enclosing a well-bracketed lateral branch in `[` and `]` before a well-bracketed
  continuation is well-bracketed. -/
  | branch {b w : List (BracketSymbol α)} :
      WellBracketed b → WellBracketed w →
      WellBracketed (.openBranch :: b ++ .closeBranch :: w)

namespace WellBracketed

variable {α : Type u}

/-- Well-bracketed words are closed under concatenation. -/
theorem append {u v : List (BracketSymbol α)} (hu : WellBracketed u) (hv : WellBracketed v) :
    WellBracketed (u ++ v) := by
  induction hu with
  | nil => exact hv
  | sym a _ ih => exact .sym a ih
  | branch hb _ _ ih =>
    simp only [List.cons_append, List.append_assoc]
    exact .branch hb ih

end WellBracketed

/-- Track the bracket nesting depth starting from `d`, returning `none` if a closing bracket `]`
underflows depth `0`. -/
@[expose] def bracketDepth {α : Type u} : ℕ → List (BracketSymbol α) → Option ℕ
  | d, [] => some d
  | d, .sym _ :: w => bracketDepth d w
  | d, .openBranch :: w => bracketDepth (d + 1) w
  | 0, .closeBranch :: _ => none
  | d + 1, .closeBranch :: w => bracketDepth d w

/-- Bracket nesting depth composes sequentially across word concatenation. -/
theorem bracketDepth_append {α : Type u} (d : ℕ) (u v : List (BracketSymbol α)) :
    bracketDepth d (u ++ v) = (bracketDepth d u).bind (fun d' => bracketDepth d' v) := by
  induction u generalizing d with
  | nil => rfl
  | cons x u ih =>
    cases x with
    | sym a => exact ih d
    | openBranch => exact ih (d + 1)
    | closeBranch =>
      cases d with
      | zero => rfl
      | succ d => exact ih d

private theorem bracketDepth_of_wellBracketed {α : Type u} {w : List (BracketSymbol α)}
    (hw : WellBracketed w) : ∀ d, bracketDepth d w = some d := by
  induction hw with
  | nil => intro d; rfl
  | sym a _ ih => exact ih
  | branch _ _ ihb ihw =>
    intro d
    simp only [bracketDepth, bracketDepth_append, ihb (d + 1), Option.bind_some, ihw d]

/-- Split a word immediately after the matching closing bracket `]` that returns nesting depth `d`
to `0` (counting one unmatched opening bracket already consumed). -/
private def splitBranchAux {α : Type u} :
    ℕ → List (BracketSymbol α) → Option (List (BracketSymbol α) × List (BracketSymbol α))
  | _, [] => none
  | d, .sym a :: rest => do
    let (b, r) ← splitBranchAux d rest
    return (.sym a :: b, r)
  | d, .openBranch :: rest => do
    let (b, r) ← splitBranchAux (d + 1) rest
    return (.openBranch :: b, r)
  | 0, .closeBranch :: rest => some ([], rest)
  | d + 1, .closeBranch :: rest => do
    let (b, r) ← splitBranchAux d rest
    return (.closeBranch :: b, r)

private theorem splitBranchAux_spec {α : Type u} :
    ∀ {d : ℕ} {w b r : List (BracketSymbol α)},
      splitBranchAux d w = some (b, r) →
      w = b ++ .closeBranch :: r ∧ bracketDepth d b = some 0
  | _, [], _, _, h => by simp [splitBranchAux] at h
  | d, .sym a :: rest, b, r, h => by
    simp only [splitBranchAux, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    rcases h with ⟨b', r', hrec, rfl, rfl⟩
    obtain ⟨hw, hd⟩ := splitBranchAux_spec hrec
    exact ⟨by simp [hw], hd⟩
  | d, .openBranch :: rest, b, r, h => by
    simp only [splitBranchAux, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    rcases h with ⟨b', r', hrec, rfl, rfl⟩
    obtain ⟨hw, hd⟩ := splitBranchAux_spec hrec
    exact ⟨by simp [hw], hd⟩
  | 0, .closeBranch :: rest, b, r, h => by
    simp only [splitBranchAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | d + 1, .closeBranch :: rest, b, r, h => by
    simp only [splitBranchAux, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    rcases h with ⟨b', r', hrec, rfl, rfl⟩
    obtain ⟨hw, hd⟩ := splitBranchAux_spec hrec
    exact ⟨by simp [hw], hd⟩

private theorem splitBranchAux_length {α : Type u} {d : ℕ} {w b r : List (BracketSymbol α)}
    (h : splitBranchAux d w = some (b, r)) : b.length + 1 + r.length = w.length := by
  have hw := (splitBranchAux_spec h).1
  have hlen := congrArg List.length hw
  simp only [List.length_append, List.length_cons] at hlen
  omega

private theorem splitBranchAux_of_bracketDepth {α : Type u} :
    ∀ {w : List (BracketSymbol α)} {d : ℕ},
      bracketDepth (d + 1) w = some 0 →
      ∃ b r, splitBranchAux d w = some (b, r) ∧ bracketDepth 0 r = some 0
  | [], _, h => by simp [bracketDepth] at h
  | .sym a :: rest, d, h => by
    obtain ⟨b, r, hs, hr⟩ := splitBranchAux_of_bracketDepth (w := rest) (d := d) h
    exact ⟨.sym a :: b, r, by simp [splitBranchAux, hs], hr⟩
  | .openBranch :: rest, d, h => by
    obtain ⟨b, r, hs, hr⟩ := splitBranchAux_of_bracketDepth (w := rest) (d := d + 1) h
    exact ⟨.openBranch :: b, r, by simp [splitBranchAux, hs], hr⟩
  | .closeBranch :: rest, 0, h => ⟨[], rest, rfl, h⟩
  | .closeBranch :: rest, d + 1, h => by
    obtain ⟨b, r, hs, hr⟩ := splitBranchAux_of_bracketDepth (w := rest) (d := d) h
    exact ⟨.closeBranch :: b, r, by simp [splitBranchAux, hs], hr⟩

private theorem splitBranchAux_append_close {α : Type u} :
    ∀ {b r : List (BracketSymbol α)} {d : ℕ},
      bracketDepth d b = some 0 →
      splitBranchAux d (b ++ .closeBranch :: r) = some (b, r)
  | [], _, 0, _ => rfl
  | [], _, _ + 1, h => by simp [bracketDepth] at h
  | .sym a :: b, r, d, h => by
    have ih := splitBranchAux_append_close (b := b) (r := r) (d := d) h
    simp only [List.cons_append, splitBranchAux, ih, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
  | .openBranch :: b, r, d, h => by
    have ih := splitBranchAux_append_close (b := b) (r := r) (d := d + 1) h
    simp only [List.cons_append, splitBranchAux, ih, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
  | .closeBranch :: _, _, 0, h => by simp [bracketDepth] at h
  | .closeBranch :: b, r, d + 1, h => by
    have ih := splitBranchAux_append_close (b := b) (r := r) (d := d) h
    simp only [List.cons_append, splitBranchAux, ih, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]

private theorem wellBracketed_of_bracketDepth {α : Type u} :
    ∀ (n : ℕ) (w : List (BracketSymbol α)),
      w.length ≤ n → bracketDepth 0 w = some 0 → WellBracketed w
  | _, [], _, _ => .nil
  | 0, _ :: _, hlen, _ => by simp at hlen
  | n + 1, .sym a :: rest, hlen, hd =>
    .sym a (wellBracketed_of_bracketDepth n rest (by simpa using hlen) hd)
  | _ + 1, .closeBranch :: _, _, hd => by simp [bracketDepth] at hd
  | n + 1, .openBranch :: rest, hlen, hd => by
    obtain ⟨b, r, hs, hr⟩ := splitBranchAux_of_bracketDepth (d := 0) hd
    obtain ⟨hrest, hb⟩ := splitBranchAux_spec hs
    have hsplitLen := splitBranchAux_length hs
    simp only [List.length_cons] at hlen
    rw [hrest]
    exact .branch
      (wellBracketed_of_bracketDepth n b (by omega) hb)
      (wellBracketed_of_bracketDepth n r (by omega) hr)

/-- A bracketed word is well-bracketed if and only if scanning from stack depth `0` never
underflows and finishes at depth `0`. -/
theorem wellBracketed_iff_bracketDepth {α : Type u} (w : List (BracketSymbol α)) :
    WellBracketed w ↔ bracketDepth 0 w = some 0 :=
  ⟨fun hw => bracketDepth_of_wellBracketed hw 0, wellBracketed_of_bracketDepth w.length w le_rfl⟩

/-- Well-bracketedness is decidable for any module alphabet `α`. -/
instance {α : Type u} : DecidablePred (@WellBracketed α) :=
  fun w => decidable_of_iff (bracketDepth 0 w = some 0) (wellBracketed_iff_bracketDepth w).symm

/-- Every well-bracketed word contains equally many opening and closing brackets. -/
theorem WellBracketed.count_openBranch_eq_count_closeBranch {α : Type u} [DecidableEq α]
    {w : List (BracketSymbol α)} (hw : WellBracketed w) :
    w.count .openBranch = w.count .closeBranch := by
  induction hw with
  | nil => rfl
  | sym a _ ih => simp [ih]
  | branch _ _ ihb ihw =>
    simp only [List.count_cons, List.count_append, beq_self_eq_true, reduceCtorEq, beq_iff_eq,
      ite_true, ite_false]
    omega

/-- Lift a module production map `p : α → List (BracketSymbol β)` to a language homomorphism on
bracketed words that fixes `[` and `]` (a single parallel step of a bracketed D0L-system when
`α = β`) [PrusinkiewiczHammelHananMech1997]. -/
@[expose] def bracketHom {α β : Type u} (p : α → List (BracketSymbol β)) :
    _root_.Language.Hom (BracketSymbol α) (BracketSymbol β) :=
  _root_.Language.Hom.lift fun
    | .sym a => p a
    | .openBranch => [.openBranch]
    | .closeBranch => [.closeBranch]

@[simp] theorem bracketHom_sym {α β : Type u} (p : α → List (BracketSymbol β)) (a : α) :
    bracketHom p [.sym a] = p a := by
  simp [bracketHom, _root_.Language.Hom.lift_eq_flatMap]

@[simp] theorem bracketHom_openBranch {α β : Type u} (p : α → List (BracketSymbol β)) :
    bracketHom p [.openBranch] = [.openBranch] := by
  simp [bracketHom, _root_.Language.Hom.lift_eq_flatMap]

@[simp] theorem bracketHom_closeBranch {α β : Type u} (p : α → List (BracketSymbol β)) :
    bracketHom p [.closeBranch] = [.closeBranch] := by
  simp [bracketHom, _root_.Language.Hom.lift_eq_flatMap]

/-- A bracket-preserving homomorphism sends well-bracketed words to well-bracketed words whenever
every module production is well-bracketed. -/
theorem WellBracketed.map_bracketHom {α β : Type u} {p : α → List (BracketSymbol β)}
    (hp : ∀ a, WellBracketed (p a)) {w : List (BracketSymbol α)} (hw : WellBracketed w) :
    WellBracketed (bracketHom p w) := by
  induction hw with
  | nil => simp only [_root_.Language.Hom.map_nil]; exact .nil
  | sym a _ ih =>
    rw [_root_.Language.Hom.map_cons, bracketHom_sym]
    exact (hp a).append ih
  | branch _ _ ihb ihw =>
    rw [List.cons_append, _root_.Language.Hom.map_cons, bracketHom_openBranch,
      _root_.Language.Hom.map_append, _root_.Language.Hom.map_cons, bracketHom_closeBranch,
      List.singleton_append, List.singleton_append]
    exact .branch ihb ihw

/-- Iterating a bracket-preserving D0L homomorphism preserves well-bracketedness at every
developmental step [PrusinkiewiczHammelHananMech1997]. -/
theorem WellBracketed.iterate_bracketHom {α : Type u} {p : α → List (BracketSymbol α)}
    (hp : ∀ a, WellBracketed (p a)) {w : List (BracketSymbol α)} (hw : WellBracketed w)
    (n : ℕ) : WellBracketed ((bracketHom p)^[n] w) := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.map_bracketHom hp

/-! ### Axial trees as III.1 ranked trees -/

/-- Ranked signature for axial trees over a module alphabet `α`: an axis tip (rank `0`), a module
step along the current axis (rank `1`), and a branching junction pairing a lateral branch with the
continuing main axis (rank `2`) [PrusinkiewiczHammelHananMech1997]. -/
inductive AxialOp (α : Type u) : Type u
  /-- Termination of an axis (rank `0`). -/
  | tip : AxialOp α
  /-- A module `a` followed by its straight continuation along the current axis (rank `1`). -/
  | step (a : α) : AxialOp α
  /-- A branching junction with child `0` a lateral branch and child `1` the main-axis
  continuation (rank `2`). -/
  | branch : AxialOp α
  deriving DecidableEq, Repr

instance {α : Type u} [Fintype α] : Fintype (AxialOp α) :=
  Fintype.ofEquiv (Option (Option α))
    { toFun
        | none => .tip
        | some none => .branch
        | some (some a) => .step a
      invFun
        | .tip => none
        | .branch => some none
        | .step a => some (some a)
      left_inv x := by rcases x with _ | _ | _ <;> rfl
      right_inv x := by cases x <;> rfl }

/-- The finite ranked alphabet of axial trees over a finite module alphabet `α`, instantiating
`Cslib.Automata.Tree.RankedAlphabet`. -/
abbrev axialAlphabet (α : Type u) [Fintype α] [DecidableEq α] : RankedAlphabet.{u} where
  Symbol := AxialOp α
  rank
    | .tip => 0
    | .step _ => 1
    | .branch => 2

section AxialTrees

variable {α β : Type u} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Empty axis tip in `RTree (axialAlphabet α)`. -/
abbrev axialTip : RTree (axialAlphabet α) :=
  .node .tip Fin.elim0

/-- Prepend a module `a` along the current axis in `RTree (axialAlphabet α)`. -/
abbrev axialStep (a : α) (t : RTree (axialAlphabet α)) : RTree (axialAlphabet α) :=
  .node (.step a) fun _ => t

/-- Attach a lateral branch `b` (child `0`) and continue along the main axis `c` (child `1`) in
`RTree (axialAlphabet α)`. -/
abbrev axialBranch (b c : RTree (axialAlphabet α)) : RTree (axialAlphabet α) :=
  .node .branch fun i => if i.val = 0 then b else c

/-- Serialize an axial ranked tree into its canonical bracketed string
[PrusinkiewiczHammelHananMech1997]. -/
@[expose] def toBracketWord : RTree (axialAlphabet α) → List (BracketSymbol α)
  | .node .tip _ => []
  | .node (.step a) ch => .sym a :: toBracketWord (ch 0)
  | .node .branch ch =>
      .openBranch :: toBracketWord (ch 0) ++ .closeBranch :: toBracketWord (ch 1)

@[simp] theorem toBracketWord_tip :
    toBracketWord (axialTip : RTree (axialAlphabet α)) = [] := rfl

@[simp] theorem toBracketWord_step (a : α) (t : RTree (axialAlphabet α)) :
    toBracketWord (axialStep a t) = .sym a :: toBracketWord t := rfl

@[simp] theorem toBracketWord_branch (b c : RTree (axialAlphabet α)) :
    toBracketWord (axialBranch b c) =
      .openBranch :: toBracketWord b ++ .closeBranch :: toBracketWord c := rfl

/-- Every axial ranked tree serializes to a well-bracketed string. -/
theorem wellBracketed_toBracketWord (t : RTree (axialAlphabet α)) :
    WellBracketed (toBracketWord t) := by
  induction t with
  | node f ch ih =>
    cases f with
    | tip => exact .nil
    | step a => exact .sym a (ih 0)
    | branch => exact .branch (ih 0) (ih 1)

/-- Parse a bracketed string into its axial ranked tree, returning `none` if brackets are
unbalanced. -/
def parseAxial (w : List (BracketSymbol α)) : Option (RTree (axialAlphabet α)) :=
  match w with
  | [] => some axialTip
  | .sym a :: rest => do
    let t ← parseAxial rest
    return axialStep a t
  | .openBranch :: rest =>
    match _h : splitBranchAux 0 rest with
    | none => none
    | some (b, r) => do
      let tb ← parseAxial b
      let tr ← parseAxial r
      return axialBranch tb tr
  | .closeBranch :: _ => none
termination_by w.length
decreasing_by
  · simp
  · have := splitBranchAux_length _h; simp; omega
  · have := splitBranchAux_length _h; simp; omega

private theorem axial_node_tip_eq (ch : Fin 0 → RTree (axialAlphabet α)) :
    RTree.node (A := axialAlphabet α) .tip ch = axialTip := by
  congr 1
  funext i
  exact Fin.elim0 i

private theorem axial_node_step_eq (a : α) (ch : Fin 1 → RTree (axialAlphabet α)) :
    RTree.node (A := axialAlphabet α) (.step a) ch = axialStep a (ch 0) := by
  congr 1
  funext i
  fin_cases i
  rfl

private theorem axial_node_branch_eq (ch : Fin 2 → RTree (axialAlphabet α)) :
    RTree.node (A := axialAlphabet α) .branch ch = axialBranch (ch 0) (ch 1) := by
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Parsing the bracketed serialization of an axial tree recovers the exact tree. -/
@[simp] theorem parseAxial_toBracketWord (t : RTree (axialAlphabet α)) :
    parseAxial (toBracketWord t) = some t := by
  induction t with
  | node f ch ih =>
    cases f with
    | tip =>
      rw [toBracketWord, parseAxial, axial_node_tip_eq]
    | step a =>
      rw [toBracketWord, parseAxial, ih 0]
      simp [axial_node_step_eq]
    | branch =>
      have hbd : bracketDepth 0 (toBracketWord (ch 0)) = some 0 :=
        (wellBracketed_iff_bracketDepth _).mp (wellBracketed_toBracketWord (ch 0))
      have hsplit :
          splitBranchAux 0 (toBracketWord (ch 0) ++ .closeBranch :: toBracketWord (ch 1)) =
            some (toBracketWord (ch 0), toBracketWord (ch 1)) :=
        splitBranchAux_append_close hbd
      rw [toBracketWord, List.cons_append, parseAxial]
      split
      · next heq => rw [hsplit] at heq; cases heq
      · next b r heq =>
        rw [hsplit] at heq
        cases heq
        simp only [ih 0, ih 1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [axial_node_branch_eq]

/-- Any tree returned by `parseAxial` serializes back to the original bracketed string. -/
theorem toBracketWord_of_parseAxial {w : List (BracketSymbol α)} {t : RTree (axialAlphabet α)}
    (h : parseAxial w = some t) : toBracketWord t = w := by
  fun_induction parseAxial w generalizing t with
  | case1 =>
    cases h
    rfl
  | case2 a rest ih =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨t', ht', rfl⟩
    simp [ih ht']
  | case3 rest hsplit => cases h
  | case4 rest b r hsplit ihb ihr =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨tb, htb, tr, htr, rfl⟩
    have hrest := (splitBranchAux_spec hsplit).1
    simp [ihb htb, ihr htr, hrest]
  | case5 rest => cases h

/-- `parseAxial` succeeds on a bracketed string if and only if the string is well-bracketed. -/
theorem parseAxial_isSome_iff (w : List (BracketSymbol α)) :
    (parseAxial w).isSome ↔ WellBracketed w := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
    rw [← toBracketWord_of_parseAxial ht]
    exact wellBracketed_toBracketWord t
  · intro hw
    induction hw with
    | nil => rw [parseAxial]; rfl
    | sym a _ ih =>
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ih
      rw [parseAxial, ht]
      rfl
    | @branch b w hb _ ihb ihw =>
      obtain ⟨tb, htb⟩ := Option.isSome_iff_exists.mp ihb
      obtain ⟨tw, htw⟩ := Option.isSome_iff_exists.mp ihw
      have hsplit : splitBranchAux 0 (b ++ .closeBranch :: w) = some (b, w) :=
        splitBranchAux_append_close ((wellBracketed_iff_bracketDepth b).mp hb)
      rw [List.cons_append, parseAxial]
      split
      · next heq => rw [hsplit] at heq; cases heq
      · next b' r' heq =>
        rw [hsplit] at heq
        cases heq
        simp [htb, htw]

/-- Exact bijection between well-bracketed strings over `α` and ranked axial trees
`RTree (axialAlphabet α)` [PrusinkiewiczHammelHananMech1997]. -/
@[expose] def axialEquiv :
    { w : List (BracketSymbol α) // WellBracketed w } ≃ RTree (axialAlphabet α) where
  toFun w := (parseAxial w.val).get ((parseAxial_isSome_iff w.val).mpr w.property)
  invFun t := ⟨toBracketWord t, wellBracketed_toBracketWord t⟩
  left_inv w := by
    apply Subtype.ext
    exact toBracketWord_of_parseAxial (Option.some_get _).symm
  right_inv t := by
    simp

@[simp] theorem axialEquiv_symm_apply (t : RTree (axialAlphabet α)) :
    (axialEquiv.symm t).val = toBracketWord t := rfl

@[simp] theorem toBracketWord_axialEquiv (w : { w : List (BracketSymbol α) // WellBracketed w }) :
    toBracketWord (axialEquiv w) = w.val :=
  congrArg Subtype.val (axialEquiv.left_inv w)

/-- The ranked-tree node count of an axial tree equals one plus the length of its bracketed
string. -/
theorem size_toBracketWord (t : RTree (axialAlphabet α)) :
    t.size = (toBracketWord t).length + 1 := by
  induction t with
  | node f ch ih =>
    cases f with
    | tip => simp [toBracketWord]
    | step a =>
      have h0 := ih 0
      simp only [RTree.size_node, toBracketWord, List.length_cons, Fin.sum_univ_one] at h0 ⊢
      omega
    | branch =>
      have h0 := ih 0
      have h1 := ih 1
      simp only [RTree.size_node, toBracketWord, List.length_cons, List.length_append,
        Fin.sum_univ_two] at h0 h1 ⊢
      omega

/-- The number of `step a` nodes in an axial tree equals the number of occurrences of `.sym a` in
its bracketed string. -/
theorem countSym_step_eq_count (t : RTree (axialAlphabet α)) (a : α) :
    t.countSym (fun s => decide (s = AxialOp.step a)) = (toBracketWord t).count (.sym a) := by
  induction t with
  | node f ch ih =>
    cases f with
    | tip => simp [toBracketWord]
    | step x =>
      by_cases hxa : x = a
      · subst hxa
        simp [toBracketWord, ih 0, Nat.add_comm]
      · simp [toBracketWord, hxa, ih 0]
    | branch =>
      simp only [RTree.countSym_node, toBracketWord, List.count_cons, List.count_append,
        Fin.sum_univ_two, reduceCtorEq, decide_false, beq_iff_eq, ite_false, ih 0, ih 1]
      omega

/-- The number of `branch` nodes in an axial tree equals the number of opening brackets `[` in its
bracketed string. -/
theorem countSym_branch_eq_count_open (t : RTree (axialAlphabet α)) :
    t.countSym (fun s => decide (s = AxialOp.branch)) = (toBracketWord t).count .openBranch := by
  induction t with
  | node f ch ih =>
    cases f with
    | tip => simp [toBracketWord]
    | step a =>
      simp [toBracketWord, ih 0]
    | branch =>
      simp only [RTree.countSym_node, toBracketWord, List.count_cons, List.count_append,
        Fin.sum_univ_two, decide_true, beq_self_eq_true, reduceCtorEq, beq_iff_eq, ite_true,
        ite_false, ih 0, ih 1]
      omega

/-! ### Axial concatenation, parallel tree rewriting, and growth recurrences -/

/-- Concatenate two axial trees along the main axis, splicing `t₂` at the tip of `t₁`'s main
axis while preserving all lateral branches of `t₁`. -/
@[expose] def appendAxis :
    RTree (axialAlphabet α) → RTree (axialAlphabet α) → RTree (axialAlphabet α)
  | .node .tip _, t₂ => t₂
  | .node (.step a) ch, t₂ => axialStep a (appendAxis (ch 0) t₂)
  | .node .branch ch, t₂ => axialBranch (ch 0) (appendAxis (ch 1) t₂)

@[simp] theorem appendAxis_tip (t : RTree (axialAlphabet α)) :
    appendAxis axialTip t = t := rfl

@[simp] theorem appendAxis_step (a : α) (t₁ t₂ : RTree (axialAlphabet α)) :
    appendAxis (axialStep a t₁) t₂ = axialStep a (appendAxis t₁ t₂) := rfl

@[simp] theorem appendAxis_branch (b c t₂ : RTree (axialAlphabet α)) :
    appendAxis (axialBranch b c) t₂ = axialBranch b (appendAxis c t₂) := rfl

/-- Axial concatenation corresponds to concatenation of bracketed strings. -/
theorem toBracketWord_appendAxis (t₁ t₂ : RTree (axialAlphabet α)) :
    toBracketWord (appendAxis t₁ t₂) = toBracketWord t₁ ++ toBracketWord t₂ := by
  induction t₁ with
  | node f ch ih =>
    cases f with
    | tip => rfl
    | step a => simp [appendAxis, toBracketWord, ih 0]
    | branch => simp [appendAxis, toBracketWord, ih 1]

/-- Any symbol predicate ignoring `.tip` is additive across axial concatenation. -/
theorem countSym_appendAxis (p : AxialOp α → Bool) (hp : p .tip = false)
    (t₁ t₂ : RTree (axialAlphabet α)) :
    (appendAxis t₁ t₂).countSym p = t₁.countSym p + t₂.countSym p := by
  induction t₁ with
  | node f ch ih =>
    cases f with
    | tip => simp [appendAxis, hp]
    | step a =>
      simp only [appendAxis, RTree.countSym_node, Fin.sum_univ_one, ih 0]
      omega
    | branch =>
      simp only [appendAxis, RTree.countSym_node, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
        ↓reduceIte, one_ne_zero, ih 1]
      omega

/-- Parallel axial-tree rewriting: replace every module step `a` by the axial tree `r a` spliced
into the continuation, while recursively rewriting all lateral branches and continuations. -/
@[expose] def rewriteTree (r : α → RTree (axialAlphabet β)) :
    RTree (axialAlphabet α) → RTree (axialAlphabet β)
  | .node .tip _ => axialTip
  | .node (.step a) ch => appendAxis (r a) (rewriteTree r (ch 0))
  | .node .branch ch => axialBranch (rewriteTree r (ch 0)) (rewriteTree r (ch 1))

@[simp] theorem rewriteTree_tip (r : α → RTree (axialAlphabet β)) :
    rewriteTree r axialTip = axialTip := rfl

@[simp] theorem rewriteTree_step (r : α → RTree (axialAlphabet β)) (a : α)
    (t : RTree (axialAlphabet α)) :
    rewriteTree r (axialStep a t) = appendAxis (r a) (rewriteTree r t) := rfl

@[simp] theorem rewriteTree_branch (r : α → RTree (axialAlphabet β))
    (b c : RTree (axialAlphabet α)) :
    rewriteTree r (axialBranch b c) = axialBranch (rewriteTree r b) (rewriteTree r c) := rfl

/-- Parallel axial-tree rewriting commutes with bracketed string rewriting via `bracketHom`. -/
theorem toBracketWord_rewriteTree (r : α → RTree (axialAlphabet β))
    (t : RTree (axialAlphabet α)) :
    toBracketWord (rewriteTree r t) =
      bracketHom (fun a => toBracketWord (r a)) (toBracketWord t) := by
  induction t with
  | node f ch ih =>
    cases f with
    | tip => simp [rewriteTree, toBracketWord]
    | step a =>
      rw [rewriteTree, toBracketWord_appendAxis, ih 0, toBracketWord,
        _root_.Language.Hom.map_cons, bracketHom_sym]
    | branch =>
      rw [rewriteTree, toBracketWord_branch, ih 0, ih 1, toBracketWord,
        _root_.Language.Hom.map_append, _root_.Language.Hom.map_cons, bracketHom_openBranch,
        _root_.Language.Hom.map_cons, bracketHom_closeBranch]
      simp

/-- Iterated parallel axial-tree rewriting commutes with iterated bracketed D0L string rewriting. -/
theorem toBracketWord_iterate_rewriteTree (r : α → RTree (axialAlphabet α))
    (t : RTree (axialAlphabet α)) (n : ℕ) :
    toBracketWord ((rewriteTree r)^[n] t) =
      (bracketHom (fun a => toBracketWord (r a)))^[n] (toBracketWord t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', toBracketWord_rewriteTree, ih]

/-- Parsing the `n`-th bracketed D0L string recovers the exact `n`-th axial tree. -/
theorem parseAxial_iterate_bracketHom (r : α → RTree (axialAlphabet α))
    (t : RTree (axialAlphabet α)) (n : ℕ) :
    parseAxial ((bracketHom (fun a => toBracketWord (r a)))^[n] (toBracketWord t)) =
      some ((rewriteTree r)^[n] t) := by
  rw [← toBracketWord_iterate_rewriteTree, parseAxial_toBracketWord]

/-- General symbol-count recurrence under parallel axial-tree rewriting: for any symbol predicate
`p` ignoring `.tip`, each existing `.branch` contributes `1` iff `p .branch = true`, and each
module occurrence `a` introduces `(r a).countSym p`. -/
theorem countSym_rewriteTree (r : α → RTree (axialAlphabet β)) (p : AxialOp β → Bool)
    (hp : p .tip = false) (t : RTree (axialAlphabet α)) :
    (rewriteTree r t).countSym p =
      (if p .branch then t.countSym (fun s => decide (s = AxialOp.branch)) else 0) +
        ∑ a : α, t.countSym (fun s => decide (s = AxialOp.step a)) * (r a).countSym p := by
  induction t with
  | node f ch ih =>
    cases f with
    | tip => simp [rewriteTree, hp]
    | step a₀ =>
      rw [rewriteTree, countSym_appendAxis p hp, ih 0]
      simp only [RTree.countSym_node, Fin.sum_univ_one, reduceCtorEq, decide_false,
        Bool.false_eq_true, ↓reduceIte, zero_add, AxialOp.step.injEq, decide_eq_true_eq, add_mul,
        Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
      omega
    | branch =>
      simp only [rewriteTree, RTree.countSym_node, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
        ↓reduceIte, one_ne_zero, decide_true, reduceCtorEq, decide_false, Bool.false_eq_true,
        zero_add, ih 0, ih 1, add_mul, Finset.sum_add_distrib]
      cases p .branch
      · simp
      · simp
        omega

/-- Linear Parikh-matrix recurrence for module counts under parallel axial-tree rewriting. -/
theorem countSym_step_rewriteTree (r : α → RTree (axialAlphabet β))
    (t : RTree (axialAlphabet α)) (b : β) :
    (rewriteTree r t).countSym (fun s => decide (s = AxialOp.step b)) =
      ∑ a : α, t.countSym (fun s => decide (s = AxialOp.step a)) *
        (r a).countSym (fun s => decide (s = AxialOp.step b)) := by
  simpa using countSym_rewriteTree r (fun s => decide (s = AxialOp.step b)) rfl t

/-- Exact lateral-branch count recurrence under parallel axial-tree rewriting: existing branches
are preserved and each occurrence of module `a` introduces
`(r a).countSym (fun s => decide (s = AxialOp.branch))` new branches. -/
theorem countSym_branch_rewriteTree (r : α → RTree (axialAlphabet β))
    (t : RTree (axialAlphabet α)) :
    (rewriteTree r t).countSym (fun s => decide (s = AxialOp.branch)) =
      t.countSym (fun s => decide (s = AxialOp.branch)) +
        ∑ a : α, t.countSym (fun s => decide (s = AxialOp.step a)) *
          (r a).countSym (fun s => decide (s = AxialOp.branch)) := by
  simpa using countSym_rewriteTree r (fun s => decide (s = AxialOp.branch)) rfl t

end AxialTrees

/-! ### Abstract stack-based turtle interpretation -/

/-- Outcome of executing a stack-based turtle interpreter on a bracketed string: the recorded
state-tagged module trace, the final turtle state, and the remaining pushdown stack
[PrusinkiewiczHammelHananMech1997] (Vol. 3, Ch. 9, pp. 535–597). -/
structure TurtleResult (State : Type*) (α : Type u) where
  /-- Sequence of `(state, module)` pairs visited in execution order. -/
  trace : List (State × α)
  /-- Final turtle state after scanning the string. -/
  state : State
  /-- Remaining pushdown stack of saved branch states. -/
  stack : List State
  deriving DecidableEq, Repr

/-- Execute a stack-based turtle with transition `step : State → α → State` on a bracketed string
from initial state `s` and stack `st`, returning `none` on stack underflow
[PrusinkiewiczHammelHananMech1997] (Vol. 3, Ch. 9, pp. 535–597). -/
@[expose] def turtleTrace {State : Type*} {α : Type u} (step : State → α → State) :
    List (BracketSymbol α) → State → List State → Option (TurtleResult State α)
  | [], s, st => some ⟨[], s, st⟩
  | .sym a :: w, s, st => do
    let res ← turtleTrace step w (step s a) st
    return ⟨(s, a) :: res.trace, res.state, res.stack⟩
  | .openBranch :: w, s, st => turtleTrace step w s (s :: st)
  | .closeBranch :: _, _, [] => none
  | .closeBranch :: w, _, s' :: st => turtleTrace step w s' st

private theorem turtleTrace_append {State : Type*} {α : Type u} (step : State → α → State)
    (u v : List (BracketSymbol α)) (s : State) (st : List State)
    {r₁ : TurtleResult State α} (h₁ : turtleTrace step u s st = some r₁) :
    turtleTrace step (u ++ v) s st =
      (turtleTrace step v r₁.state r₁.stack).map
        (fun r₂ => ⟨r₁.trace ++ r₂.trace, r₂.state, r₂.stack⟩) := by
  induction u generalizing s st r₁ with
  | nil =>
    cases h₁
    cases h₂ : turtleTrace step v s st <;> simp [h₂]
  | cons x u ih =>
    cases x with
    | sym a =>
      simp only [turtleTrace, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h₁
      rcases h₁ with ⟨r₁', hr₁', rfl⟩
      simp only [List.cons_append, turtleTrace, ih (step s a) st hr₁']
      cases turtleTrace step v r₁'.state r₁'.stack <;> simp
    | openBranch => exact ih s (s :: st) h₁
    | closeBranch =>
      cases st with
      | nil => cases h₁
      | cons s' st => exact ih s' st h₁

section TurtleAxial

variable {State : Type*} {α : Type u} [Fintype α] [DecidableEq α]

/-- Final turtle state along the main axis of an axial tree (lateral branches push and pop the
state without altering the main axis). -/
@[expose] def evalMainAxis (step : State → α → State) :
    RTree (axialAlphabet α) → State → State
  | .node .tip _, s => s
  | .node (.step a) ch, s => evalMainAxis step (ch 0) (step s a)
  | .node .branch ch, s => evalMainAxis step (ch 1) s

/-- Preorder list of `(state, module)` actions produced by direct recursive turtle interpretation of
an axial tree. -/
@[expose] def evalTreeTrace (step : State → α → State) :
    RTree (axialAlphabet α) → State → List (State × α)
  | .node .tip _, _ => []
  | .node (.step a) ch, s => (s, a) :: evalTreeTrace step (ch 0) (step s a)
  | .node .branch ch, s => evalTreeTrace step (ch 0) s ++ evalTreeTrace step (ch 1) s

/-- Stack-based turtle execution on the bracketed string of an axial tree never underflows,
restores the initial stack, and produces the exact preorder trace and main-axis final state of
recursive axial-tree interpretation [PrusinkiewiczHammelHananMech1997]
(Vol. 3, Ch. 9, pp. 535–597). -/
theorem turtleTrace_toBracketWord (step : State → α → State) (t : RTree (axialAlphabet α))
    (s : State) (st : List State) :
    turtleTrace step (toBracketWord t) s st =
      some ⟨evalTreeTrace step t s, evalMainAxis step t s, st⟩ := by
  induction t generalizing s st with
  | node f ch ih =>
    cases f with
    | tip => rfl
    | step a =>
      simp only [toBracketWord, turtleTrace, ih 0 (step s a) st, evalTreeTrace, evalMainAxis,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    | branch =>
      simp only [toBracketWord, List.cons_append, turtleTrace]
      rw [turtleTrace_append step (toBracketWord (ch 0)) (.closeBranch :: toBracketWord (ch 1))
        s (s :: st) (ih 0 s (s :: st))]
      simp only [turtleTrace, ih 1 s st, Option.map_some, evalTreeTrace, evalMainAxis]

end TurtleAxial

/-! ### Canonical branching plant development example -/

/-- Module alphabet for a dichotomous branching plant model: stem internodes `I` and growing
apices `A` [PrusinkiewiczHammelHananMech1997] (Vol. 3, Ch. 9, pp. 535–597). -/
inductive BinaryPlantSym : Type
  /-- An elongated stem segment (internode `I`). -/
  | internode : BinaryPlantSym
  /-- A growing shoot tip (apex `A`). -/
  | apex : BinaryPlantSym
  deriving DecidableEq, Repr, Fintype

/-- Axial-tree production rules of the dichotomous branching plant:
`I ↦ I I` (internode elongation) and `A ↦ I [ A ] A` (apical branching). -/
@[expose] def binaryPlantTreeRule : BinaryPlantSym → RTree (axialAlphabet BinaryPlantSym)
  | .internode => axialStep .internode (axialStep .internode axialTip)
  | .apex =>
      axialStep .internode (axialBranch (axialStep .apex axialTip) (axialStep .apex axialTip))

/-- Bracketed D0L word homomorphism of the dichotomous branching plant, lifted directly via
`bracketHom`. -/
@[expose] def binaryPlantHom :
    _root_.Language.Hom (BracketSymbol BinaryPlantSym) (BracketSymbol BinaryPlantSym) :=
  bracketHom fun a => toBracketWord (binaryPlantTreeRule a)

/-- The `n`-th developmental axial tree of the dichotomous branching plant starting from a single
apex `A`. -/
@[expose] def binaryPlantTree (n : ℕ) : RTree (axialAlphabet BinaryPlantSym) :=
  (rewriteTree binaryPlantTreeRule)^[n] (axialStep .apex axialTip)

/-- The `n`-th developmental bracketed string of the dichotomous branching plant starting from
`A`. -/
@[expose] def binaryPlantWord (n : ℕ) : List (BracketSymbol BinaryPlantSym) :=
  binaryPlantHom^[n] [.sym .apex]

/-- The `n`-th bracketed string equals the serialization of the `n`-th axial tree. -/
theorem binaryPlantWord_eq_toBracketWord (n : ℕ) :
    binaryPlantWord n = toBracketWord (binaryPlantTree n) :=
  (toBracketWord_iterate_rewriteTree binaryPlantTreeRule (axialStep .apex axialTip) n).symm

/-- Parsing the `n`-th bracketed string recovers the exact `n`-th axial tree. -/
theorem parseAxial_binaryPlantWord (n : ℕ) :
    parseAxial (binaryPlantWord n) = some (binaryPlantTree n) :=
  parseAxial_iterate_bracketHom binaryPlantTreeRule (axialStep .apex axialTip) n

/-- Executing a stack-based turtle on `binaryPlantWord n` never underflows, preserves the stack,
and matches recursive traversal of `binaryPlantTree n`. -/
theorem turtleTrace_binaryPlantWord {State : Type*} (step : State → BinaryPlantSym → State)
    (n : ℕ) (s : State) (st : List State) :
    turtleTrace step (binaryPlantWord n) s st =
      some ⟨evalTreeTrace step (binaryPlantTree n) s,
        evalMainAxis step (binaryPlantTree n) s, st⟩ := by
  rw [binaryPlantWord_eq_toBracketWord, turtleTrace_toBracketWord]

private theorem binaryPlantTree_step (n : ℕ) :
    binaryPlantTree (n + 1) = rewriteTree binaryPlantTreeRule (binaryPlantTree n) :=
  Function.iterate_succ_apply' (rewriteTree binaryPlantTreeRule) n (axialStep .apex axialTip)

private theorem rewriteTree_iterate_internode (k : ℕ) (t : RTree (axialAlphabet BinaryPlantSym)) :
    rewriteTree binaryPlantTreeRule ((axialStep .internode)^[k] t) =
      (axialStep .internode)^[2 * k] (rewriteTree binaryPlantTreeRule t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', rewriteTree_step, binaryPlantTreeRule, appendAxis_step,
      appendAxis_step, appendAxis_tip, ih]
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- Exact recursive axial-tree decomposition of the dichotomous branching plant: stage `n + 1`
consists of a basal stem of `2 ^ n` internodes branching into two copies of stage `n`. -/
theorem binaryPlantTree_succ (n : ℕ) :
    binaryPlantTree (n + 1) =
      (axialStep .internode)^[2 ^ n] (axialBranch (binaryPlantTree n) (binaryPlantTree n)) := by
  induction n with
  | zero =>
    simp [binaryPlantTree, binaryPlantTreeRule]
  | succ n ih =>
    rw [binaryPlantTree_step, ih, rewriteTree_iterate_internode, rewriteTree_branch]
    have hpow : 2 * 2 ^ n = 2 ^ (n + 1) := by ring
    rw [hpow, ← binaryPlantTree_step, ← ih]

private theorem sum_binaryPlantSym (f : BinaryPlantSym → ℕ) :
    ∑ a : BinaryPlantSym, f a = f .internode + f .apex := by
  have huniv : (Finset.univ : Finset BinaryPlantSym) = {.internode, .apex} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

/-- Generation `n` of the dichotomous branching plant has exactly `2 ^ n` growing apices. -/
theorem binaryPlant_apexCount (n : ℕ) :
    (binaryPlantTree n).countSym (fun s => decide (s = AxialOp.step .apex)) = 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [binaryPlantTree_step, countSym_step_rewriteTree, sum_binaryPlantSym]
    have hI :
        (binaryPlantTreeRule .internode).countSym (fun s => decide (s = AxialOp.step .apex)) = 0 :=
      by decide
    have hA :
        (binaryPlantTreeRule .apex).countSym (fun s => decide (s = AxialOp.step .apex)) = 2 := by
      decide
    rw [hI, hA, ih]
    ring

/-- Generation `n` of the dichotomous branching plant has exactly `2 ^ n - 1` lateral branches. -/
theorem binaryPlant_branchCount (n : ℕ) :
    (binaryPlantTree n).countSym (fun s => decide (s = AxialOp.branch)) = 2 ^ n - 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [binaryPlantTree_step, countSym_branch_rewriteTree, sum_binaryPlantSym]
    have hI :
        (binaryPlantTreeRule .internode).countSym (fun s => decide (s = AxialOp.branch)) = 0 := by
      decide
    have hA :
        (binaryPlantTreeRule .apex).countSym (fun s => decide (s = AxialOp.branch)) = 1 := by
      decide
    rw [hI, hA, ih, binaryPlant_apexCount]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega

/-- Generation `n` of the dichotomous branching plant has `n * 2 ^ (n - 1)` internodes, stated
without division as `2 * internodes = n * 2 ^ n`. -/
theorem binaryPlant_internodeCount (n : ℕ) :
    2 * (binaryPlantTree n).countSym (fun s => decide (s = AxialOp.step .internode)) =
      n * 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [binaryPlantTree_step, countSym_step_rewriteTree, sum_binaryPlantSym]
    have hI :
        (binaryPlantTreeRule .internode).countSym
          (fun s => decide (s = AxialOp.step .internode)) = 2 := by decide
    have hA :
        (binaryPlantTreeRule .apex).countSym
          (fun s => decide (s = AxialOp.step .internode)) = 1 := by decide
    rw [hI, hA, binaryPlant_apexCount]
    have hmul :
        2 * ((binaryPlantTree n).countSym (fun s => decide (s = AxialOp.step .internode)) * 2 +
            2 ^ n * 1) =
          2 * (2 * (binaryPlantTree n).countSym (fun s => decide (s = AxialOp.step .internode))) +
            2 * 2 ^ n := by ring
    rw [hmul, ih]
    ring

private theorem size_iterate_internode (k : ℕ) (t : RTree (axialAlphabet BinaryPlantSym)) :
    ((axialStep .internode)^[k] t).size = k + t.size := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [axialStep, RTree.size_node, Fin.sum_univ_one, ih]
    omega

/-- Exact ranked-tree size of generation `n` of the dichotomous branching plant:
`2 * size + 2 = (n + 6) * 2 ^ n`. -/
theorem binaryPlant_size (n : ℕ) :
    2 * (binaryPlantTree n).size + 2 = (n + 6) * 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [binaryPlantTree_succ, size_iterate_internode]
    simp only [axialBranch, RTree.size_node, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      ↓reduceIte, one_ne_zero]
    have hlin :
        2 * (2 ^ n + (1 + ((binaryPlantTree n).size + (binaryPlantTree n).size))) + 2 =
          2 ^ (n + 1) + 2 * (2 * (binaryPlantTree n).size + 2) := by ring
    rw [hlin, ih]
    ring

private theorem evalMainAxis_iterate_internode (k m : ℕ)
    (t : RTree (axialAlphabet BinaryPlantSym)) :
    evalMainAxis (fun c _ => c + 1) ((axialStep .internode)^[k] t) m =
      evalMainAxis (fun c _ => c + 1) t (m + k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', evalMainAxis, ih (m + 1)]
    congr 1
    omega

/-- Along the main axis of generation `n`, the turtle traverses exactly `2 ^ n` modules, including
the terminal apex. -/
theorem binaryPlant_mainAxis_length (n : ℕ) :
    evalMainAxis (fun c _ => c + 1) (binaryPlantTree n) 0 = 2 ^ n := by
  have hshift : ∀ m, evalMainAxis (fun c _ => c + 1) (binaryPlantTree n) m = m + 2 ^ n := by
    induction n with
    | zero => intro m; rfl
    | succ n ih =>
      intro m
      rw [binaryPlantTree_succ, evalMainAxis_iterate_internode, evalMainAxis]
      simp only [Fin.val_one, one_ne_zero, ↓reduceIte, ih]
      ring
  simpa using hshift 0

/-! ### III.1 tree-automaton verification and non-regularity separation -/

/-- States of the bottom-up tree automaton recognizing well-formed branching shoots over
`BinaryPlantSym`. -/
inductive ShootState : Type
  /-- Empty axis tip `.tip`. -/
  | empty : ShootState
  /-- A well-formed shoot: every axis ends in a single `.apex` followed by `.tip`, and every
  branch splits into two well-formed shoots. -/
  | shoot : ShootState
  /-- Any malformed axial tree. -/
  | dead : ShootState
  deriving DecidableEq, Repr, Fintype

/-- Bottom-up deterministic finite tree automaton (III.1 `TreeAutomaton`) recognizing the regular
tree language of well-formed branching shoots over `BinaryPlantSym`. -/
@[expose] def validShootAutomaton : TreeAutomaton (axialAlphabet BinaryPlantSym) where
  State := ShootState
  delta
    | .tip, _ => .empty
    | .step .apex, qs => if qs 0 = .empty then .shoot else .dead
    | .step .internode, qs => if qs 0 = .shoot then .shoot else .dead
    | .branch, qs => if qs 0 = .shoot ∧ qs 1 = .shoot then .shoot else .dead
  accept := {.shoot}

private theorem validShootAutomaton_eval_iterate_internode (k : ℕ)
    {t : RTree (axialAlphabet BinaryPlantSym)} (ht : validShootAutomaton.eval t = .shoot) :
    validShootAutomaton.eval ((axialStep .internode)^[k] t) = .shoot := by
  induction k with
  | zero => exact ht
  | succ k ih =>
    rw [Function.iterate_succ_apply', TreeAutomaton.eval_node]
    have hch :
        (fun _ : Fin 1 => validShootAutomaton.eval ((axialStep .internode)^[k] t)) =
          fun _ => ShootState.shoot :=
      funext fun _ => ih
    rw [hch]
    rfl

private theorem validShootAutomaton_eval (n : ℕ) :
    validShootAutomaton.eval (binaryPlantTree n) = .shoot := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binaryPlantTree_succ]
    refine validShootAutomaton_eval_iterate_internode (2 ^ n) ?_
    rw [TreeAutomaton.eval_node]
    have hch :
        (fun i : Fin 2 =>
          validShootAutomaton.eval (if i.val = 0 then binaryPlantTree n else binaryPlantTree n)) =
          fun _ => ShootState.shoot :=
      funext fun i => by split_ifs <;> exact ih
    rw [hch]
    rfl

/-- Every developmental axial tree of the dichotomous branching plant is accepted by
`validShootAutomaton`. -/
theorem binaryPlantTree_mem_validShootAutomaton (n : ℕ) :
    binaryPlantTree n ∈ validShootAutomaton.language := by
  rw [TreeAutomaton.mem_language_iff, validShootAutomaton_eval]
  exact Finset.mem_singleton_self _

private theorem binaryPlant_size_step_ge (n : ℕ) :
    (binaryPlantTree n).size + 2 ^ n ≤ (binaryPlantTree (n + 1)).size := by
  have h1 := binaryPlant_size n
  have h2 := binaryPlant_size (n + 1)
  have hsplit : (n + 1 + 6) * 2 ^ (n + 1) = (n + 6) * 2 ^ n + (n + 8) * 2 ^ n := by ring
  have hmul : 2 * 2 ^ n ≤ (n + 8) * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem binaryPlant_size_strictMono : StrictMono fun n => (binaryPlantTree n).size :=
  strictMono_nat_of_lt_succ fun n => by
    have hstep := binaryPlant_size_step_ge n
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-- Although every stage belongs to the regular shoot language `validShootAutomaton.language`, the
exact developmental tree sequence `{ binaryPlantTree n | n : ℕ }` is not a regular tree language
(by the III.1 tree pumping lemma `Cslib.Automata.Tree.IsRegular.pumping`). -/
theorem not_isRegular_range_binaryPlantTree :
    ¬ IsRegular (Set.range binaryPlantTree) := by
  intro hreg
  obtain ⟨p, hp, hpump⟩ := hreg.pumping
  have hp_le : p ≤ (binaryPlantTree p).size := by
    have hsz := binaryPlant_size p
    have hmul : 6 * 2 ^ p ≤ (p + 6) * 2 ^ p := Nat.mul_le_mul_right _ (by omega)
    have hlt : p < 2 ^ p := Nat.lt_two_pow_self
    omega
  obtain ⟨c', c, t', _, hc_pos, _, hiter⟩ := hpump (binaryPlantTree p) ⟨p, rfl⟩ hp_le
  set a := c'.size + t'.size
  set d := c.size
  have hmem : ∀ m : ℕ, ∃ k : ℕ, (binaryPlantTree k).size = a + m * d := by
    intro m
    obtain ⟨k, hk⟩ := hiter m
    refine ⟨k, ?_⟩
    rw [hk, Context.size_subst, Context.size_iter]
    dsimp only [a, d]
    omega
  set m₀ := (binaryPlantTree (d + 1)).size
  obtain ⟨k₁, hk₁⟩ := hmem m₀
  obtain ⟨k₂, hk₂⟩ := hmem (m₀ + 1)
  have hle_m₀ : (binaryPlantTree (d + 1)).size ≤ (binaryPlantTree k₁).size := by
    rw [hk₁]
    have : m₀ ≤ m₀ * d := Nat.le_mul_of_pos_right m₀ hc_pos
    omega
  have hd1_le : d + 1 ≤ k₁ := binaryPlant_size_strictMono.le_iff_le.mp hle_m₀
  have hlt12 : (binaryPlantTree k₁).size < (binaryPlantTree k₂).size := by
    rw [hk₁, hk₂, Nat.add_mul, Nat.one_mul]
    omega
  have hk1_lt : k₁ + 1 ≤ k₂ := binaryPlant_size_strictMono.lt_iff_lt.mp hlt12
  have hgap : (binaryPlantTree k₁).size + 2 ^ k₁ ≤ (binaryPlantTree k₂).size :=
    (binaryPlant_size_step_ge k₁).trans (binaryPlant_size_strictMono.monotone hk1_lt)
  have hpow_gt : d < 2 ^ k₁ := lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := k₁)).le
  rw [hk₁, hk₂, Nat.add_mul, Nat.one_mul] at hgap
  omega

/-! ### Boundary and non-vacuity witnesses -/

private example :
    binaryPlantWord 1 = [.sym .internode, .openBranch, .sym .apex, .closeBranch, .sym .apex] :=
  rfl

private example (n : ℕ) :
    (binaryPlantWord n).count .openBranch = (binaryPlantWord n).count .closeBranch := by
  have hw : WellBracketed (binaryPlantWord n) := by
    rw [binaryPlantWord, binaryPlantHom]
    exact WellBracketed.iterate_bracketHom (fun a => wellBracketed_toBracketWord _)
      (.sym BinaryPlantSym.apex .nil) n
  exact hw.count_openBranch_eq_count_closeBranch

private example : ¬ WellBracketed ([.openBranch] : List (BracketSymbol BinaryPlantSym)) := by
  decide

private example : ¬ WellBracketed ([.closeBranch] : List (BracketSymbol BinaryPlantSym)) := by
  decide

private example :
    ¬ WellBracketed ([.closeBranch, .openBranch] : List (BracketSymbol BinaryPlantSym)) := by
  decide

private example :
    turtleTrace (fun k (_ : BinaryPlantSym) => k + 1) [.closeBranch] 0 [] = none :=
  rfl

private example :
    turtleTrace (fun k (_ : BinaryPlantSym) => k + 1) (binaryPlantWord 1) 0 [] =
      some ⟨[(0, .internode), (1, .apex), (1, .apex)], 2, []⟩ :=
  rfl

private example :
    (axialTip : RTree (axialAlphabet BinaryPlantSym)) ∉ validShootAutomaton.language := by
  rw [TreeAutomaton.mem_language_iff]
  decide

private example :
    axialBranch (axialTip : RTree (axialAlphabet BinaryPlantSym)) (axialStep .apex axialTip) ∉
      validShootAutomaton.language := by
  rw [TreeAutomaton.mem_language_iff]
  decide

private example :
    axialStep .apex (axialStep .internode axialTip) ∉ validShootAutomaton.language := by
  rw [TreeAutomaton.mem_language_iff]
  decide

end Cslib.Language
