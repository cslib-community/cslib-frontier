/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Computability.ContextFreeGrammar

/-!
# Production trees and context-free derivations

A *production tree* (derivation tree) of a Mathlib `ContextFreeGrammar` `g` over terminals `T`
represents a complete derivation from a single symbol `s : Symbol T g.NT` to a terminal word:

* a terminal symbol `.terminal a` is a leaf yielding `[a]`;
* a nonterminal symbol `.nonterminal A` is an internal node applying a rule `r ∈ g.rules` with
  `r.input = A` to a family of child production trees indexed by `Fin r.output.length` (a
  `ProductionForest g r.output`).

Nullary and `ε`-productions require no special cases: a rule `A → ε` (`r.output = []`) has an
empty child family (`Fin 0`) and yields `[]`, while a rule whose right-hand side consists solely
of terminals (`A → a₁ ⋯ aₖ`) has only `.leaf` children and yields `[a₁, …, aₖ]`.

This file provides the single grammar-side production-tree, forest, and yield API shared by
downstream parsing (such as Earley recognition, via prefix/suffix forest slicing and
`ProductionTree.derives_child_context`) and tree-language yield results (via the `Fin`-indexed
children matching ranked trees and `language_eq_range_yield`).

## Main definitions

* `Cslib.Language.ProductionTree`: complete production trees of a `ContextFreeGrammar`, indexed by
  their root `Symbol T g.NT`.
* `Cslib.Language.ProductionForest`: a `Fin u.length`-indexed family of production trees for a list
  of symbols `u`.
* `Cslib.Language.ProductionTree.yield`, `Cslib.Language.ProductionForest.yield`: the terminal word
  at the frontier of a production tree or forest.
* `Cslib.Language.ProductionForest.nil`, `Cslib.Language.ProductionForest.singleton`,
  `Cslib.Language.ProductionForest.head`, `Cslib.Language.ProductionForest.cons`,
  `Cslib.Language.ProductionForest.append`, `Cslib.Language.ProductionForest.left`,
  `Cslib.Language.ProductionForest.right`, `Cslib.Language.ProductionForest.take`,
  `Cslib.Language.ProductionForest.drop`, `Cslib.Language.ProductionForest.ofTerminals`:
  constructors and prefix/suffix slicing on forests.

## Main results

* `Cslib.Language.ProductionTree.derives`, `Cslib.Language.ProductionForest.derives`,
  `Cslib.Language.ProductionTree.mem_language`: every production tree or forest witnesses a
  `ContextFreeGrammar.Derives` derivation of its terminal yield.
* `Cslib.Language.ProductionTree.derives_child_context`: the top-down sentential derivation from a
  node's nonterminal to its `k`-th child after deriving the prefix `r.output.take k`.
* `Cslib.Language.derives_append_map_terminal_iff`,
  `Cslib.Language.derives_nonterminal_map_terminal_iff`: terminal-word specializations of the
  append and single-nonterminal derivation decompositions.
* `Cslib.Language.derives_iff_exists_productionForest`: `g.Derives u (w.map .terminal)` iff there
  is a `ProductionForest g u` with yield `w`.
* `Cslib.Language.derives_iff_exists_productionTree`: `g.Derives [s] (w.map .terminal)` iff there
  is a `ProductionTree g s` with yield `w`.
* `Cslib.Language.mem_language_iff_exists_productionTree`,
  `Cslib.Language.language_eq_range_yield`: `g.language` is exactly the set of yields of production
  trees rooted at `g.initial`.
-/

public section

namespace Cslib.Language

universe u

/-- A complete production tree (derivation tree) of a context-free grammar `g`, indexed by the
symbol at its root.

Terminal symbols form leaves yielding a singleton word; nonterminal symbols expand by a rule
`r ∈ g.rules` whose children match `r.output` position by position. When `r.output = []` (an
`ε`-production), the child family is indexed by `Fin 0` and the node yields `[]`. -/
inductive ProductionTree {T : Type u} (g : ContextFreeGrammar T) : Symbol T g.NT → Type u
  /-- A terminal leaf labeled by `a : T`, yielding `[a]`. -/
  | leaf (a : T) : ProductionTree g (.terminal a)
  /-- An internal node applying a grammar rule `r ∈ g.rules` with `r.input = A` to a `Fin`-indexed
  family of child production trees matching `r.output`. -/
  | node {A : g.NT} (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) (hinput : r.input = A)
      (children : (i : Fin r.output.length) → ProductionTree g r.output[i]) :
      ProductionTree g (.nonterminal A)

/-- A forest of production trees for a list of grammar symbols `u`, assigning a production tree to
each position `i : Fin u.length`. -/
abbrev ProductionForest {T : Type u} (g : ContextFreeGrammar T) (u : List (Symbol T g.NT)) :=
  (i : Fin u.length) → ProductionTree g u[i]

section Basic

variable {T : Type u} {g : ContextFreeGrammar T}

namespace ProductionTree

/-- Every production tree rooted at a terminal `.terminal a` is the leaf `.leaf a`. -/
theorem eq_leaf {a : T} (t : ProductionTree g (.terminal a)) : t = .leaf a := by
  cases t
  rfl

/-- The terminal yield (frontier) of a production tree, read left to right. -/
@[expose] def yield : {s : Symbol T g.NT} → ProductionTree g s → List T
  | _, .leaf a => [a]
  | _, .node _ _ _ children => (List.ofFn fun i => (children i).yield).flatten

/-- Any production tree rooted at `.terminal a` has yield `[a]`. -/
@[simp] theorem yield_terminal {a : T} (t : ProductionTree g (.terminal a)) : t.yield = [a] := by
  rw [t.eq_leaf]
  rfl

/-- Reindexing a production tree along an equality of root symbols preserves its yield. -/
@[simp] theorem yield_cast {s₁ s₂ : Symbol T g.NT} (h : s₁ = s₂) (t : ProductionTree g s₁) :
    (h ▸ t).yield = t.yield := by
  subst h
  rfl

end ProductionTree

namespace ProductionForest

/-- The concatenated terminal yield of a production forest, read left to right. -/
@[expose] def yield {u : List (Symbol T g.NT)} (ts : ProductionForest g u) : List T :=
  (List.ofFn fun i => (ts i).yield).flatten

/-- Reindexing a production forest along an equality of symbol lists preserves its yield. -/
@[simp] theorem yield_cast {u v : List (Symbol T g.NT)} (h : u = v) (ts : ProductionForest g u) :
    yield (h ▸ ts) = yield ts := by
  subst h
  rfl

/-- The empty production forest for `[]` (used for `ε`-productions). -/
@[expose] def nil : ProductionForest g [] :=
  fun i => i.elim0

/-- Any production forest for `[]` has empty yield. -/
@[simp] theorem yield_nil (ts : ProductionForest g []) : yield ts = [] := by
  simp [yield]

/-- A singleton production forest for `[s]`. -/
@[expose] def singleton {s : Symbol T g.NT} (t : ProductionTree g s) : ProductionForest g [s] :=
  fun i => (List.getElem_singleton i.isLt).symm ▸ t

/-- The first tree of a nonempty production forest. -/
@[expose] def head {s : Symbol T g.NT} {u : List (Symbol T g.NT)}
    (ts : ProductionForest g (s :: u)) : ProductionTree g s :=
  List.getElem_cons_zero s u (Nat.zero_lt_succ _) ▸ ts 0

/-- The yield of a singleton production forest is the yield of its tree. -/
@[simp] theorem yield_singleton {s : Symbol T g.NT} (t : ProductionTree g s) :
    yield (singleton t) = t.yield := by
  simp [yield, singleton]

/-- Any production forest for `[s]` yields the yield of its sole tree. -/
theorem yield_singleton_list {s : Symbol T g.NT} (ts : ProductionForest g [s]) :
    yield ts = (head ts).yield := by
  simp [yield, head]

/-- Prepend a production tree to a production forest. -/
@[expose] def cons {s : Symbol T g.NT} {u : List (Symbol T g.NT)}
    (t : ProductionTree g s) (ts : ProductionForest g u) : ProductionForest g (s :: u) :=
  fun i => i.cases t ts

/-- Prepending a tree prepends its yield to the forest yield. -/
@[simp] theorem yield_cons {s : Symbol T g.NT} {u : List (Symbol T g.NT)}
    (t : ProductionTree g s) (ts : ProductionForest g u) :
    yield (cons t ts) = t.yield ++ yield ts := by
  simp only [yield, cons, List.ofFn_succ, List.flatten_cons]
  rfl

/-- Concatenate two production forests along `u ++ v`. -/
@[expose] def append {u v : List (Symbol T g.NT)}
    (ts₁ : ProductionForest g u) (ts₂ : ProductionForest g v) : ProductionForest g (u ++ v) :=
  fun i =>
    if h : i.val < u.length then
      (List.getElem_append_left h).symm ▸ ts₁ ⟨i.val, h⟩
    else
      have hv : i.val - u.length < v.length := by
        have hi : i.val < u.length + v.length := by
          simpa only [List.length_append] using i.isLt
        omega
      (List.getElem_append_right (Nat.le_of_not_lt h)).symm ▸ ts₂ ⟨i.val - u.length, hv⟩

/-- Concatenating forests concatenates their yields. -/
@[simp] theorem yield_append {u v : List (Symbol T g.NT)}
    (ts₁ : ProductionForest g u) (ts₂ : ProductionForest g v) :
    yield (append ts₁ ts₂) = yield ts₁ ++ yield ts₂ := by
  unfold yield
  rw [← List.flatten_append]
  congr 1
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [List.getElem_ofFn, List.getElem_append]
  by_cases h : i < u.length
  · simp [append, h]
  · simp [append, h]

/-- The left prefix of a production forest for `u ++ v`. -/
@[expose] def left {u v : List (Symbol T g.NT)} (ts : ProductionForest g (u ++ v)) :
    ProductionForest g u :=
  fun i =>
    have hi : i.val < (u ++ v).length := by
      rw [List.length_append]
      omega
    List.getElem_append_left i.isLt ▸ ts ⟨i.val, hi⟩

/-- The right suffix of a production forest for `u ++ v`. -/
@[expose] def right {u v : List (Symbol T g.NT)} (ts : ProductionForest g (u ++ v)) :
    ProductionForest g v :=
  fun i =>
    have hi : u.length + i.val < (u ++ v).length := by
      rw [List.length_append]
      omega
    have hget : (u ++ v)[u.length + i.val] = v[i.val] := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp
    hget ▸ ts ⟨u.length + i.val, hi⟩

/-- Splitting a forest for `u ++ v` into its left and right halves splits its yield. -/
theorem yield_left_append_right {u v : List (Symbol T g.NT)} (ts : ProductionForest g (u ++ v)) :
    yield (left ts) ++ yield (right ts) = yield ts := by
  unfold yield
  rw [← List.flatten_append]
  congr 1
  refine List.ext_getElem (by simp) fun i _ hi' => ?_
  rw [List.getElem_append]
  by_cases h : i < u.length
  · simp [left, h]
  · simp only [List.length_ofFn, h, ↓reduceDIte, List.getElem_ofFn, right,
      ProductionTree.yield_cast]
    have hiuv : i < (u ++ v).length := by
      simpa only [List.length_ofFn] using hi'
    have hidx :
        (⟨u.length + (i - u.length), by omega⟩ : Fin (u ++ v).length) = ⟨i, hiuv⟩ :=
      Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt h))
    exact congrArg (fun j => (ts j).yield) hidx

/-- The prefix forest for the first `k` symbols `u.take k`. -/
@[expose] def take {u : List (Symbol T g.NT)} (k : ℕ) (ts : ProductionForest g u) :
    ProductionForest g (u.take k) :=
  fun i =>
    have hi : i.val < u.length := lt_of_lt_of_le i.isLt (by simp)
    (List.getElem_take (i := i.val) (h := i.isLt)).symm ▸ ts ⟨i.val, hi⟩

/-- The suffix forest after dropping the first `k` symbols `u.drop k`. -/
@[expose] def drop {u : List (Symbol T g.NT)} (k : ℕ) (ts : ProductionForest g u) :
    ProductionForest g (u.drop k) :=
  fun i =>
    have hi : k + i.val < u.length := by
      have hdrop : i.val < u.length - k := by
        simpa only [List.length_drop] using i.isLt
      omega
    (List.getElem_drop (i := k) (j := i.val) (h := i.isLt)).symm ▸ ts ⟨k + i.val, hi⟩

private theorem ofFn_yield_take {u : List (Symbol T g.NT)} (k : ℕ) (ts : ProductionForest g u) :
    (List.ofFn fun i : Fin (u.take k).length => (take k ts i).yield) =
      (List.ofFn fun i : Fin u.length => (ts i).yield).take k := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [take]

private theorem ofFn_yield_drop {u : List (Symbol T g.NT)} (k : ℕ) (ts : ProductionForest g u) :
    (List.ofFn fun i : Fin (u.drop k).length => (drop k ts i).yield) =
      (List.ofFn fun i : Fin u.length => (ts i).yield).drop k := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [drop]

/-- Taking `0` trees from a forest yields `[]`. -/
@[simp] theorem yield_take_zero {u : List (Symbol T g.NT)} (ts : ProductionForest g u) :
    yield (take 0 ts) = [] := by
  rw [yield, ofFn_yield_take]
  simp

/-- Taking at least `u.length` trees preserves the entire forest yield. -/
theorem yield_take_of_le {u : List (Symbol T g.NT)} {k : ℕ} (hk : u.length ≤ k)
    (ts : ProductionForest g u) : yield (take k ts) = yield ts := by
  rw [yield, ofFn_yield_take, List.take_of_length_le (by simpa using hk)]
  rfl

/-- Advancing a prefix slice by one symbol appends that child's yield. -/
theorem yield_take_succ {u : List (Symbol T g.NT)} (ts : ProductionForest g u)
    {k : ℕ} (hk : k < u.length) :
    yield (take (k + 1) ts) = yield (take k ts) ++ (ts ⟨k, hk⟩).yield := by
  have hk' : k < (List.ofFn fun i : Fin u.length => (ts i).yield).length := by simpa using hk
  rw [yield, yield, ofFn_yield_take, ofFn_yield_take, List.take_add_one,
    List.getElem?_eq_getElem hk']
  simp

/-- Dropping `0` trees from a forest preserves its yield. -/
@[simp] theorem yield_drop_zero {u : List (Symbol T g.NT)} (ts : ProductionForest g u) :
    yield (drop 0 ts) = yield ts := by
  rw [yield, ofFn_yield_drop]
  rfl

/-- Dropping at least `u.length` trees yields `[]`. -/
theorem yield_drop_of_le {u : List (Symbol T g.NT)} {k : ℕ} (hk : u.length ≤ k)
    (ts : ProductionForest g u) : yield (drop k ts) = [] := by
  rw [yield, ofFn_yield_drop, List.drop_of_length_le (by simpa using hk)]
  rfl

/-- Splitting a forest at index `k` splits its yield into prefix and suffix yields. -/
theorem yield_take_append_drop {u : List (Symbol T g.NT)} (k : ℕ) (ts : ProductionForest g u) :
    yield (take k ts) ++ yield (drop k ts) = yield ts := by
  rw [yield, yield, yield, ofFn_yield_take, ofFn_yield_drop, ← List.flatten_append,
    List.take_append_drop]

/-- Every production forest for a terminal word `w.map .terminal` yields `w` (covering both
`ε`-productions when `w = []` and nullary-in-nonterminals terminal right-hand sides). -/
@[simp] theorem yield_map_terminal {w : List T}
    (ts : ProductionForest g (w.map Symbol.terminal)) : yield ts = w := by
  unfold yield
  have hof : (List.ofFn fun i : Fin (w.map Symbol.terminal).length => (ts i).yield) =
      w.map fun a => [a] := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi' : i < (w.map (Symbol.terminal (N := g.NT))).length := by
      simpa only [List.length_ofFn] using hi
    have hiw : i < w.length := by
      simpa only [List.length_map] using hi'
    have ht : ((List.getElem_map (f := Symbol.terminal (N := g.NT)) (h := hi')) ▸
        ts ⟨i, hi'⟩).yield = [w[i]'hiw] :=
      ProductionTree.yield_terminal _
    simpa only [List.getElem_ofFn, ProductionTree.yield_cast, List.getElem_map] using ht
  rw [hof]
  clear hof ts
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The leaf forest for a word of terminals `w.map .terminal` (covering `ε` when `w = []` as well
as arbitrary nullary-in-nonterminals terminal right-hand sides). -/
@[expose] def ofTerminals (w : List T) : ProductionForest g (w.map Symbol.terminal) :=
  fun i =>
    have hi : i.val < w.length := by simpa only [List.length_map] using i.isLt
    (List.getElem_map (f := Symbol.terminal) (h := i.isLt)).symm ▸ .leaf w[i.val]

end ProductionForest

namespace ProductionTree

/-- The yield of an internal node is the yield of its child forest. -/
@[simp] theorem yield_node {A : g.NT} (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules)
    (hinput : r.input = A) (children : ProductionForest g r.output) :
    (node r hr hinput children).yield = ProductionForest.yield children := rfl

/-- An internal node whose rule has purely terminal right-hand side `w.map .terminal` (including
`ε`-productions when `w = []`) yields `w`. -/
theorem yield_node_of_output_map_terminal {A : g.NT} {r : ContextFreeRule T g.NT}
    (hr : r ∈ g.rules) (hinput : r.input = A) {w : List T}
    (houtput : r.output = w.map Symbol.terminal) (children : ProductionForest g r.output) :
    (node r hr hinput children).yield = w := by
  rw [yield_node, ← ProductionForest.yield_cast houtput children]
  exact ProductionForest.yield_map_terminal _

end ProductionTree

/-! ### Derivations and production trees -/

/-- `u ++ v` derives a terminal word `w` iff `w = w₁ ++ w₂` with `u` deriving `w₁` and `v`
deriving `w₂` (the terminal specialization of `ContextFreeGrammar.derives_append_iff`). -/
theorem derives_append_map_terminal_iff {u v : List (Symbol T g.NT)} {w : List T} :
    g.Derives (u ++ v) (w.map Symbol.terminal) ↔
      ∃ w₁ w₂, g.Derives u (w₁.map Symbol.terminal) ∧
        g.Derives v (w₂.map Symbol.terminal) ∧ w = w₁ ++ w₂ := by
  rw [ContextFreeGrammar.derives_append_iff]
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    obtain ⟨w₁, w₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
    exact ⟨w₁, w₂, hx, hy, rfl⟩
  · rintro ⟨w₁, w₂, h₁, h₂, rfl⟩
    exact ⟨_, _, h₁, h₂, List.map_append⟩

/-- A single nonterminal `A` derives a terminal word `w` iff some rule with input `A` has an
output deriving `w`. -/
theorem derives_nonterminal_map_terminal_iff {A : g.NT} {w : List T} :
    g.Derives [.nonterminal A] (w.map Symbol.terminal) ↔
      ∃ r ∈ g.rules, r.input = A ∧ g.Derives r.output (w.map Symbol.terminal) := by
  rw [ContextFreeGrammar.derives_nonterminal_iff]
  refine or_iff_right fun h => ?_
  obtain ⟨a, -, ha⟩ := List.map_eq_singleton_iff.mp h
  cases ha

private theorem derives_of_forall {u : List (Symbol T g.NT)} {ws : Fin u.length → List T}
    (h : ∀ i, g.Derives [u[i]] ((ws i).map Symbol.terminal)) :
    g.Derives u (((List.ofFn ws).flatten).map Symbol.terminal) := by
  induction u with
  | nil =>
    simp only [List.length_nil, List.ofFn_zero, List.flatten_nil, List.map_nil]
    exact .refl []
  | cons s u ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.map_append]
    exact ContextFreeGrammar.Derives.append (u := [s]) (v := u)
      (h 0) (ih fun i => h i.succ)

/-- Soundness: every production tree rooted at `s` witnesses a derivation of its terminal yield
from `[s]`. -/
theorem ProductionTree.derives {s : Symbol T g.NT} (t : ProductionTree g s) :
    g.Derives [s] (t.yield.map Symbol.terminal) := by
  induction t with
  | leaf a => exact .refl _
  | node r hr hinput children ih =>
    exact (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨r, hr, hinput, rfl⟩).trans_derives
      (derives_of_forall ih)

/-- Soundness for forests: every production forest for `u` witnesses a derivation of its terminal
yield from `u`. -/
theorem ProductionForest.derives {u : List (Symbol T g.NT)} (ts : ProductionForest g u) :
    g.Derives u ((ProductionForest.yield ts).map Symbol.terminal) :=
  derives_of_forall fun i => (ts i).derives

/-- Every production tree rooted at the start nonterminal yields a word in `g.language`. -/
theorem ProductionTree.mem_language (t : ProductionTree g (.nonterminal g.initial)) :
    t.yield ∈ g.language :=
  t.derives

/-- Top-down context step for a rule node: `A` derives the terminal yield of the first `k` children,
followed by `r.output[k]` and the remaining suffix `r.output.drop (k + 1)`. -/
theorem ProductionTree.derives_child_context {A : g.NT} {r : ContextFreeRule T g.NT}
    (hr : r ∈ g.rules) (hinput : r.input = A) (children : ProductionForest g r.output)
    {k : ℕ} (hk : k < r.output.length) :
    g.Derives [.nonterminal A]
      ((ProductionForest.yield (ProductionForest.take k children)).map Symbol.terminal ++
        [r.output[k]] ++ r.output.drop (k + 1)) := by
  have hstep : g.Produces [.nonterminal A] r.output :=
    ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨r, hr, hinput, rfl⟩
  have hsplit : r.output = r.output.take k ++ ([r.output[k]] ++ r.output.drop (k + 1)) := by
    simp
  rw [hsplit] at hstep
  have hpref := (ProductionForest.take k children).derives.append_right
    ([r.output[k]] ++ r.output.drop (k + 1))
  simpa only [List.append_assoc] using hstep.trans_derives hpref

private theorem exists_productionForest_of_derives {u : List (Symbol T g.NT)} {w : List T}
    (h : g.Derives u (w.map Symbol.terminal)) :
    ∃ ts : ProductionForest g u, ProductionForest.yield ts = w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨ProductionForest.ofTerminals w, ProductionForest.yield_map_terminal _⟩
  | head hp _ ih =>
    obtain ⟨ts', hts'⟩ := ih
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    have hassoc : p ++ r.output ++ q = p ++ (r.output ++ q) := List.append_assoc p r.output q
    let ts'' : ProductionForest g (p ++ (r.output ++ q)) := hassoc ▸ ts'
    let tsP : ProductionForest g p := ProductionForest.left ts''
    let tsRQ : ProductionForest g (r.output ++ q) := ProductionForest.right ts''
    let tsR : ProductionForest g r.output := ProductionForest.left tsRQ
    let tsQ : ProductionForest g q := ProductionForest.right tsRQ
    let tNode : ProductionTree g (.nonterminal r.input) := .node r hr rfl tsR
    refine ⟨ProductionForest.append (ProductionForest.append tsP (.singleton tNode)) tsQ, ?_⟩
    rw [ProductionForest.yield_append, ProductionForest.yield_append,
      ProductionForest.yield_singleton, ProductionTree.yield_node, List.append_assoc,
      ProductionForest.yield_left_append_right tsRQ,
      ProductionForest.yield_left_append_right ts'']
    simpa [ts''] using hts'

/-- A symbol list `u` derives a terminal word `w` iff there is a production forest for `u` with
yield `w`. -/
theorem derives_iff_exists_productionForest {u : List (Symbol T g.NT)} {w : List T} :
    g.Derives u (w.map Symbol.terminal) ↔
      ∃ ts : ProductionForest g u, ProductionForest.yield ts = w :=
  ⟨exists_productionForest_of_derives, fun ⟨ts, hts⟩ => hts ▸ ts.derives⟩

/-- A symbol `s` derives a terminal word `w` iff there is a production tree rooted at `s` with
yield `w`. -/
theorem derives_iff_exists_productionTree {s : Symbol T g.NT} {w : List T} :
    g.Derives [s] (w.map Symbol.terminal) ↔ ∃ t : ProductionTree g s, t.yield = w := by
  rw [derives_iff_exists_productionForest]
  exact ⟨fun ⟨ts, hts⟩ =>
      ⟨ProductionForest.head ts, by rw [← ProductionForest.yield_singleton_list, hts]⟩,
    fun ⟨t, ht⟩ => ⟨ProductionForest.singleton t, by simpa using ht⟩⟩

/-- **Production-tree characterization of context-free languages**: a word `w` is derived from the
start nonterminal (`w ∈ g.language`) iff there is a production tree rooted at `g.initial` with
yield `w`. -/
theorem mem_language_iff_exists_productionTree {w : List T} :
    w ∈ g.language ↔ ∃ t : ProductionTree g (.nonterminal g.initial), t.yield = w :=
  derives_iff_exists_productionTree

/-- The language of `g` is the range of `ProductionTree.yield` on trees rooted at `g.initial`. -/
theorem language_eq_range_yield :
    g.language = Set.range (ProductionTree.yield (g := g) (s := .nonterminal g.initial)) := by
  ext w
  exact mem_language_iff_exists_productionTree

end Basic

/-! ### Boundary witnesses -/

-- Witness 1: `ε`-production (`S → ε`) has a 0-child production tree yielding `[]`.
private example :
    let g : ContextFreeGrammar Bool := ⟨Unit, (), {⟨(), []⟩}⟩
    ∃ t : ProductionTree g (.nonterminal g.initial), t.yield = [] ∧ [] ∈ g.language := by
  intro g
  let t : ProductionTree g (.nonterminal g.initial) :=
    .node ⟨(), []⟩ (Finset.mem_singleton_self _) rfl ProductionForest.nil
  exact ⟨t, by simp [t], t.mem_language⟩

-- Witness 2: multi-terminal (nullary-in-nonterminals) production (`S → [false, true]`) yields
-- `[false, true]`, while `[]` has no production tree.
private example :
    let g : ContextFreeGrammar Bool :=
      ⟨Unit, (), {⟨(), [.terminal false, .terminal true]⟩}⟩
    (∃ t : ProductionTree g (.nonterminal g.initial), t.yield = [false, true]) ∧
      ¬ ∃ t : ProductionTree g (.nonterminal g.initial), t.yield = [] := by
  intro g
  refine ⟨⟨.node ⟨(), [.terminal false, .terminal true]⟩ (Finset.mem_singleton_self _) rfl
      (ProductionForest.ofTerminals [false, true]), by simp⟩, ?_⟩
  rintro ⟨t, ht⟩
  cases t with
  | node r hr hinput children =>
    obtain rfl : r = ⟨(), [.terminal false, .terminal true]⟩ := Finset.mem_singleton.mp hr
    have hch := ProductionTree.yield_node_of_output_map_terminal hr hinput
      (w := [false, true]) rfl children
    simp [hch] at ht

-- Witness 3: left-recursive and nullable grammar (`S → S true | B`, `B → ε`) yields `[true, true]`
-- and exercises Earley-style prefix slicing (`derives_child_context`) on the left-recursive node.
private example :
    let rRec : ContextFreeRule Bool Bool := ⟨true, [.nonterminal true, .terminal true]⟩
    let rUnit : ContextFreeRule Bool Bool := ⟨true, [.nonterminal false]⟩
    let rEps : ContextFreeRule Bool Bool := ⟨false, []⟩
    let g : ContextFreeGrammar Bool := ⟨Bool, true, {rRec, rUnit, rEps}⟩
    (∃ t : ProductionTree g (.nonterminal g.initial), t.yield = [true, true]) ∧
      g.Derives [.nonterminal true] [.terminal true, .terminal true] := by
  intro rRec rUnit rEps g
  have hRec : rRec ∈ g.rules := by simp [g]
  have hUnit : rUnit ∈ g.rules := by simp [g]
  have hEps : rEps ∈ g.rules := by simp [g]
  let tEps : ProductionTree g (.nonterminal false) :=
    .node rEps hEps rfl ProductionForest.nil
  let t0 : ProductionTree g (.nonterminal true) :=
    .node rUnit hUnit rfl (ProductionForest.singleton tEps)
  let t1 : ProductionTree g (.nonterminal true) :=
    .node rRec hRec rfl (ProductionForest.cons t0 (ProductionForest.singleton (.leaf true)))
  let ch2 : ProductionForest g rRec.output :=
    ProductionForest.cons t1 (ProductionForest.singleton (.leaf true))
  let t2 : ProductionTree g (.nonterminal true) := .node rRec hRec rfl ch2
  have hctx := ProductionTree.derives_child_context hRec rfl ch2 (k := 1) (by decide)
  have hpref : ProductionForest.yield (ProductionForest.take 1 ch2) = [true] := by
    rw [ProductionForest.yield_take_succ ch2 (k := 0) (by decide),
      ProductionForest.yield_take_zero, List.nil_append]
    change t1.yield = [true]
    simp [t1, t0, tEps]
  rw [hpref] at hctx
  exact ⟨⟨t2, by simp [t2, ch2, t1, t0, tEps]⟩, by simpa [rRec] using hctx⟩

-- Witness 4: an unproductive grammar with no rules has no start-symbol production tree.
private example :
    let g : ContextFreeGrammar Bool := ⟨Unit, (), ∅⟩
    IsEmpty (ProductionTree g (.nonterminal g.initial)) := by
  intro g
  refine ⟨fun t => ?_⟩
  cases t with
  | node _ hr _ _ => exact Finset.notMem_empty _ hr

end Cslib.Language
