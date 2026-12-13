/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.TreeKEval

/-!
# Threshold De Morgan formulas (`TCFormula`) and `DMFormula` embedding

This module defines unbounded-fan-in threshold De Morgan formulas (`Cslib.Logic.PL.TCFormula`)
with ordered input lists, pushed-down negation `TCFormula.neg`, tree-node count
`TCFormula.subSize`, connective depth `TCFormula.depth`, and the exact depth- and size-preserving
embedding `TCFormula.ofDM` from `PHP.DMFormula` (together with CNF clause encoding
`TCFormula.ofClause`).

## Main definitions

* `Cslib.Logic.PL.TCFormula`: threshold De Morgan formulas (`lit`, `or`, `and`, `atLeast`).
* `Cslib.Logic.PL.TCFormula.eval`: Boolean evaluation under an assignment `σ : V → Bool`.
* `Cslib.Logic.PL.TCFormula.neg`: pushed-down De Morgan and threshold negation.
* `Cslib.Logic.PL.TCFormula.subSize`: syntax-tree node count treating each `atLeast` gate as one
  symbol.
* `Cslib.Logic.PL.TCFormula.depth`: connective nesting depth (`0` for literals and nullary gates).
* `Cslib.Logic.PL.TCFormula.ofDM`: exact embedding of `PHP.DMFormula` into `TCFormula`.
* `Cslib.Logic.PL.TCFormula.ofClause`: CNF clause encoded as a depth-`≤ 1` `TCFormula.or`.

## Main results

* `Cslib.Logic.PL.TCFormula.eval_neg`: exact Boolean duality `f.neg.eval σ = !f.eval σ`.
* `Cslib.Logic.PL.TCFormula.subSize_neg`, `Cslib.Logic.PL.TCFormula.depth_neg`: negation
  preserves both `subSize` and `depth`.
* `Cslib.Logic.PL.TCFormula.ofDM_neg`, `Cslib.Logic.PL.TCFormula.eval_ofDM`,
  `Cslib.Logic.PL.TCFormula.subSize_ofDM`, `Cslib.Logic.PL.TCFormula.depth_ofDM`: `ofDM`
  preserves negation, semantics, `subSize`, and `depth`.
-/

public section

namespace Cslib.Logic.PL

open Cslib.Logic.PL.PHP

/-! ### Threshold De Morgan formulas (`TCFormula`) -/

/-- Unbounded-fan-in De Morgan formulas over ordered input lists augmented with exact threshold
gates `Th_k(fs)`. The empty disjunction `.or []` represents `⊥` and the empty conjunction
`.and []` represents `⊤`. `atLeast k fs` holds iff at least `k` formulas in `fs` (counted with
multiplicity) evaluate to `true`. -/
inductive TCFormula (V : Type*) where
  /-- A literal `(v, true)` (positive) or `(v, false)` (negated). -/
  | lit (v : V) (pos : Bool)
  /-- Unbounded-fan-in disjunction. -/
  | or (fs : List (TCFormula V))
  /-- Unbounded-fan-in conjunction. -/
  | and (fs : List (TCFormula V))
  /-- Threshold gate: at least `k` formulas in `fs` evaluate to `true`. -/
  | atLeast (k : ℕ) (fs : List (TCFormula V))

namespace TCFormula

variable {V : Type*}

private theorem map_attach_eq_map {α β : Type*} (l : List α) (g : α → β) :
    (l.attach.map fun ⟨x, _⟩ => g x) = l.map g := by
  have h : (fun x : {y // y ∈ l} => match x with | ⟨y, _⟩ => g y) = g ∘ Subtype.val :=
    funext fun ⟨_, _⟩ => rfl
  simp [h, ← List.map_map]

private theorem any_attach_eq_any {α : Type*} (l : List α) (p : α → Bool) :
    (l.attach.any fun ⟨x, _⟩ => p x) = l.any p := by
  have h : (fun x : {y // y ∈ l} => match x with | ⟨y, _⟩ => p y) = p ∘ Subtype.val :=
    funext fun ⟨_, _⟩ => rfl
  simp [h, ← List.any_map]

private theorem all_attach_eq_all {α : Type*} (l : List α) (p : α → Bool) :
    (l.attach.all fun ⟨x, _⟩ => p x) = l.all p := by
  have h : (fun x : {y // y ∈ l} => match x with | ⟨y, _⟩ => p y) = p ∘ Subtype.val :=
    funext fun ⟨_, _⟩ => rfl
  simp [h, ← List.all_map]

private theorem countP_attach_eq_countP {α : Type*} (l : List α) (p : α → Bool) :
    (l.attach.countP fun ⟨x, _⟩ => p x) = l.countP p := by
  have h : (fun x : {y // y ∈ l} => match x with | ⟨y, _⟩ => p y) = p ∘ Subtype.val :=
    funext fun ⟨_, _⟩ => rfl
  simp [h, ← List.countP_map]

/-- Boolean evaluation of a threshold De Morgan formula. -/
def eval (σ : V → Bool) : TCFormula V → Bool
  | .lit v pos => if pos then σ v else !σ v
  | .or fs => fs.attach.any fun ⟨f, _⟩ => f.eval σ
  | .and fs => fs.attach.all fun ⟨f, _⟩ => f.eval σ
  | .atLeast k fs => decide (k ≤ fs.attach.countP fun ⟨f, _⟩ => f.eval σ)

@[simp] theorem eval_lit (σ : V → Bool) (v : V) (pos : Bool) :
    (TCFormula.lit v pos).eval σ = if pos then σ v else !σ v := by
  rw [eval]

@[simp] theorem eval_or (σ : V → Bool) (fs : List (TCFormula V)) :
    (TCFormula.or fs).eval σ = fs.any (eval σ) := by
  rw [eval, any_attach_eq_any]

@[simp] theorem eval_and (σ : V → Bool) (fs : List (TCFormula V)) :
    (TCFormula.and fs).eval σ = fs.all (eval σ) := by
  rw [eval, all_attach_eq_all]

@[simp] theorem eval_atLeast (σ : V → Bool) (k : ℕ) (fs : List (TCFormula V)) :
    (TCFormula.atLeast k fs).eval σ = decide (k ≤ fs.countP (eval σ)) := by
  rw [eval, countP_attach_eq_countP]

/-- Negation pushed down to literals via De Morgan's laws and threshold duality:
`¬(Th_k(fs)) = Th_{|fs| + 1 - k}(fs.map neg)`.

Exact Boolean duality (`TCFormula.eval_neg`) holds for every threshold `k : ℕ`. Syntactic
involution `f.neg.neg = f` holds when every threshold satisfies `k ≤ fs.length + 1`; above arity,
truncated `ℕ` subtraction clamps the dual threshold to `0` and double negation normalizes it to
`fs.length + 1` (for example, `(TCFormula.atLeast 2 []).neg.neg = TCFormula.atLeast 1 []`),
preserving Boolean equivalence. -/
def neg : TCFormula V → TCFormula V
  | .lit v pos => .lit v (!pos)
  | .or fs => .and (fs.attach.map fun ⟨f, _⟩ => f.neg)
  | .and fs => .or (fs.attach.map fun ⟨f, _⟩ => f.neg)
  | .atLeast k fs => .atLeast (fs.length + 1 - k) (fs.attach.map fun ⟨f, _⟩ => f.neg)

@[simp] theorem neg_lit (v : V) (pos : Bool) : (lit v pos).neg = lit v (!pos) := by
  rw [neg]

@[simp] theorem neg_or (fs : List (TCFormula V)) : (TCFormula.or fs).neg = .and (fs.map neg) := by
  rw [neg, map_attach_eq_map]

@[simp] theorem neg_and (fs : List (TCFormula V)) : (TCFormula.and fs).neg = .or (fs.map neg) := by
  rw [neg, map_attach_eq_map]

@[simp] theorem neg_atLeast (k : ℕ) (fs : List (TCFormula V)) :
    (TCFormula.atLeast k fs).neg = .atLeast (fs.length + 1 - k) (fs.map neg) := by
  rw [neg, map_attach_eq_map]

/-- Exact Boolean duality of `TCFormula.neg`, including all threshold parameters `k : ℕ`. -/
@[simp] theorem eval_neg (σ : V → Bool) : ∀ f : TCFormula V, f.neg.eval σ = !f.eval σ
  | .lit v pos => by cases pos <;> cases σ v <;> simp
  | .or fs => by
    rw [neg_or, eval_and, eval_or, List.all_map, Bool.eq_iff_iff]
    simp only [List.all_eq_true, Function.comp_apply, Bool.not_eq_true', List.any_eq_false]
    exact forall_congr' fun g => imp_congr_right fun hg => by simp [eval_neg σ g]
  | .and fs => by
    rw [neg_and, eval_or, eval_and, List.any_map, Bool.eq_iff_iff]
    simp only [List.any_eq_true, Function.comp_apply, Bool.not_eq_true', List.all_eq_false]
    exact exists_congr fun g => and_congr_right fun hg => by simp [eval_neg σ g]
  | .atLeast k fs => by
    rw [neg_atLeast, eval_atLeast, eval_atLeast, List.countP_map]
    have hcongr : fs.countP (eval σ ∘ neg) = fs.countP (fun a => !eval σ a) :=
      List.countP_congr fun g _ => by rw [Function.comp_apply, eval_neg σ g]
    have hsum : fs.length = fs.countP (eval σ) + fs.countP (fun a => !eval σ a) := by
      simpa [Bool.not_eq_true'] using List.length_eq_countP_add_countP (eval σ) (l := fs)
    have hle : fs.countP (eval σ) ≤ fs.length := List.countP_le_length
    rw [hcongr]
    by_cases hk : k ≤ fs.countP (eval σ) <;> simp [hk] <;> omega

/-- Syntax-tree size (number of nodes) of a `TCFormula`, counting each indexed threshold gate
`atLeast k fs` as a single symbol. -/
def subSize : TCFormula V → ℕ
  | .lit _ _ => 1
  | .or fs => 1 + (fs.attach.map fun ⟨f, _⟩ => f.subSize).sum
  | .and fs => 1 + (fs.attach.map fun ⟨f, _⟩ => f.subSize).sum
  | .atLeast _ fs => 1 + (fs.attach.map fun ⟨f, _⟩ => f.subSize).sum

@[simp] theorem subSize_lit (v : V) (pos : Bool) : (TCFormula.lit v pos).subSize = 1 := by
  rw [subSize]

@[simp] theorem subSize_or (fs : List (TCFormula V)) :
    (TCFormula.or fs).subSize = 1 + (fs.map subSize).sum := by
  rw [subSize, map_attach_eq_map]

@[simp] theorem subSize_and (fs : List (TCFormula V)) :
    (TCFormula.and fs).subSize = 1 + (fs.map subSize).sum := by
  rw [subSize, map_attach_eq_map]

@[simp] theorem subSize_atLeast (k : ℕ) (fs : List (TCFormula V)) :
    (TCFormula.atLeast k fs).subSize = 1 + (fs.map subSize).sum := by
  rw [subSize, map_attach_eq_map]

theorem subSize_pos (f : TCFormula V) : 0 < f.subSize := by
  cases f <;> simp

@[simp] theorem subSize_neg : ∀ f : TCFormula V, f.neg.subSize = f.subSize
  | .lit _ _ => by simp
  | .or fs => by
    rw [neg_or, subSize_and, subSize_or, List.map_map]
    exact congrArg (1 + List.sum ·) (List.map_congr_left fun g _ => subSize_neg g)
  | .and fs => by
    rw [neg_and, subSize_or, subSize_and, List.map_map]
    exact congrArg (1 + List.sum ·) (List.map_congr_left fun g _ => subSize_neg g)
  | .atLeast k fs => by
    rw [neg_atLeast, subSize_atLeast, subSize_atLeast, List.map_map]
    exact congrArg (1 + List.sum ·) (List.map_congr_left fun g _ => subSize_neg g)

/-- Connective depth of a `TCFormula` (literals and nullary connectives have depth `0`). -/
def depth : TCFormula V → ℕ
  | .lit _ _ => 0
  | .or [] => 0
  | .or (f :: fs) => 1 + ((f :: fs).attach.map fun ⟨g, _⟩ => g.depth).foldr max 0
  | .and [] => 0
  | .and (f :: fs) => 1 + ((f :: fs).attach.map fun ⟨g, _⟩ => g.depth).foldr max 0
  | .atLeast _ [] => 0
  | .atLeast _ (f :: fs) => 1 + ((f :: fs).attach.map fun ⟨g, _⟩ => g.depth).foldr max 0

/-- Maximum connective depth across a list of `TCFormula`s (`0` for `[]`). -/
private def listDepth (fs : List (TCFormula V)) : ℕ :=
  (fs.map depth).foldr max 0

@[simp] theorem depth_lit (v : V) (pos : Bool) : (TCFormula.lit v pos).depth = 0 := by
  rw [depth]

@[simp] theorem depth_or_nil : (TCFormula.or ([] : List (TCFormula V))).depth = 0 := by
  rw [depth]

@[simp] theorem depth_and_nil : (TCFormula.and ([] : List (TCFormula V))).depth = 0 := by
  rw [depth]

@[simp] theorem depth_atLeast_nil (k : ℕ) :
    (TCFormula.atLeast k ([] : List (TCFormula V))).depth = 0 := by
  rw [depth]

@[simp] theorem depth_or_cons (f : TCFormula V) (fs : List (TCFormula V)) :
    (TCFormula.or (f :: fs)).depth = 1 + ((f :: fs).map depth).foldr max 0 := by
  rw [depth, map_attach_eq_map]

@[simp] theorem depth_and_cons (f : TCFormula V) (fs : List (TCFormula V)) :
    (TCFormula.and (f :: fs)).depth = 1 + ((f :: fs).map depth).foldr max 0 := by
  rw [depth, map_attach_eq_map]

@[simp] theorem depth_atLeast_cons (k : ℕ) (f : TCFormula V) (fs : List (TCFormula V)) :
    (TCFormula.atLeast k (f :: fs)).depth = 1 + ((f :: fs).map depth).foldr max 0 := by
  rw [depth, map_attach_eq_map]

private theorem listDepth_le_iff {fs : List (TCFormula V)} {k : ℕ} :
    listDepth fs ≤ k ↔ ∀ f ∈ fs, f.depth ≤ k := by
  induction fs with
  | nil => simp [listDepth]
  | cons a l ih =>
    simp only [listDepth, List.map_cons, List.foldr_cons, max_le_iff, List.mem_cons,
      forall_eq_or_imp]
    exact and_congr_right fun _ => ih

theorem depth_or_le {fs : List (TCFormula V)} {d : ℕ} (h : ∀ f ∈ fs, f.depth ≤ d) :
    (TCFormula.or fs).depth ≤ d + 1 := by
  cases fs with
  | nil => simp
  | cons a l =>
    rw [depth_or_cons]
    exact Nat.add_comm 1 d ▸ Nat.add_le_add_left (listDepth_le_iff.mpr h) 1

theorem depth_and_le {fs : List (TCFormula V)} {d : ℕ} (h : ∀ f ∈ fs, f.depth ≤ d) :
    (TCFormula.and fs).depth ≤ d + 1 := by
  cases fs with
  | nil => simp
  | cons a l =>
    rw [depth_and_cons]
    exact Nat.add_comm 1 d ▸ Nat.add_le_add_left (listDepth_le_iff.mpr h) 1

theorem depth_atLeast_le {k : ℕ} {fs : List (TCFormula V)} {d : ℕ}
    (h : ∀ f ∈ fs, f.depth ≤ d) : (TCFormula.atLeast k fs).depth ≤ d + 1 := by
  cases fs with
  | nil => simp
  | cons a l =>
    rw [depth_atLeast_cons]
    exact Nat.add_comm 1 d ▸ Nat.add_le_add_left (listDepth_le_iff.mpr h) 1

theorem depth_lt_of_mem_or {f : TCFormula V} {fs : List (TCFormula V)} (h : f ∈ fs) :
    f.depth < (TCFormula.or fs).depth := by
  cases fs with
  | nil => cases h
  | cons a l =>
    rw [depth_or_cons]
    have := listDepth_le_iff.mp le_rfl f h
    unfold listDepth at this
    omega

@[simp] theorem depth_neg : ∀ f : TCFormula V, f.neg.depth = f.depth
  | .lit _ _ => by simp
  | .or [] => by simp
  | .or (g :: gs) => by
    rw [neg_or, List.map_cons, depth_and_cons, depth_or_cons]
    simp only [List.map_cons, List.map_map]
    rw [depth_neg g, List.map_congr_left (f := depth ∘ neg) fun h _ => depth_neg h]
  | .and [] => by simp
  | .and (g :: gs) => by
    rw [neg_and, List.map_cons, depth_or_cons, depth_and_cons]
    simp only [List.map_cons, List.map_map]
    rw [depth_neg g, List.map_congr_left (f := depth ∘ neg) fun h _ => depth_neg h]
  | .atLeast k [] => by simp
  | .atLeast k (g :: gs) => by
    rw [neg_atLeast, List.map_cons, depth_atLeast_cons, depth_atLeast_cons]
    simp only [List.map_cons, List.map_map]
    rw [depth_neg g, List.map_congr_left (f := depth ∘ neg) fun h _ => depth_neg h]

/-! ### Exact embedding of `DMFormula` and CNF clauses -/

/-- Exact embedding of an unbounded-fan-in De Morgan formula (`PHP.DMFormula`) into
`TCFormula`. -/
def ofDM : DMFormula V → TCFormula V
  | .lit v pos => .lit v pos
  | .or fs => .or (fs.attach.map fun ⟨f, _⟩ => ofDM f)
  | .and fs => .and (fs.attach.map fun ⟨f, _⟩ => ofDM f)

@[simp] theorem ofDM_lit (v : V) (pos : Bool) : ofDM (.lit v pos) = .lit v pos := by
  rw [ofDM]

@[simp] theorem ofDM_or (fs : List (DMFormula V)) : ofDM (.or fs) = .or (fs.map ofDM) := by
  rw [ofDM, map_attach_eq_map]

@[simp] theorem ofDM_and (fs : List (DMFormula V)) : ofDM (.and fs) = .and (fs.map ofDM) := by
  rw [ofDM, map_attach_eq_map]

@[simp] theorem ofDM_neg : ∀ f : DMFormula V, ofDM f.neg = (ofDM f).neg
  | .lit _ _ => by simp
  | .or fs => by
    rw [DMFormula.neg_or, ofDM_and, ofDM_or, neg_or, List.map_map, List.map_map]
    exact congrArg TCFormula.and (List.map_congr_left fun g _ => ofDM_neg g)
  | .and fs => by
    rw [DMFormula.neg_and, ofDM_or, ofDM_and, neg_and, List.map_map, List.map_map]
    exact congrArg TCFormula.or (List.map_congr_left fun g _ => ofDM_neg g)

@[simp] theorem eval_ofDM (σ : V → Bool) : ∀ f : DMFormula V, (ofDM f).eval σ = f.eval σ
  | .lit v pos => by simp
  | .or fs => by
    rw [ofDM_or, eval_or, DMFormula.eval_or, List.any_map, Bool.eq_iff_iff]
    simp only [List.any_eq_true, Function.comp_apply]
    exact exists_congr fun g => and_congr_right fun hg => by rw [eval_ofDM σ g]
  | .and fs => by
    rw [ofDM_and, eval_and, DMFormula.eval_and, List.all_map, Bool.eq_iff_iff]
    simp only [List.all_eq_true, Function.comp_apply]
    exact forall_congr' fun g => imp_congr_right fun hg => by rw [eval_ofDM σ g]

@[simp] theorem subSize_ofDM : ∀ f : DMFormula V, (ofDM f).subSize = f.subSize
  | .lit _ _ => by simp
  | .or fs => by
    rw [ofDM_or, subSize_or, DMFormula.subSize_or, List.map_map]
    exact congrArg (1 + List.sum ·) (List.map_congr_left fun g _ => subSize_ofDM g)
  | .and fs => by
    rw [ofDM_and, subSize_and, DMFormula.subSize_and, List.map_map]
    exact congrArg (1 + List.sum ·) (List.map_congr_left fun g _ => subSize_ofDM g)

private theorem listDepth_map_ofDM_eq {fs : List (DMFormula V)}
    (ih : ∀ h ∈ fs, (ofDM h).depth = h.depth) :
    listDepth (fs.map ofDM) = DMFormula.listDepth fs :=
  le_antisymm
    (listDepth_le_iff.mpr fun _ hx => by
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
      rw [ih h hh]
      exact DMFormula.depth_le_listDepth hh)
    (DMFormula.listDepth_le_iff.mpr fun h hh => by
      rw [← ih h hh]
      exact listDepth_le_iff.mp le_rfl _ (List.mem_map_of_mem hh))

@[simp] theorem depth_ofDM : ∀ f : DMFormula V, (ofDM f).depth = f.depth
  | .lit _ _ => by simp
  | .or [] => by simp
  | .or (g :: gs) => by
    rw [ofDM_or, List.map_cons, depth_or_cons, DMFormula.depth_or_cons, ← List.map_cons]
    exact congrArg (1 + ·) (listDepth_map_ofDM_eq fun h hh => depth_ofDM h)
  | .and [] => by simp
  | .and (g :: gs) => by
    rw [ofDM_and, List.map_cons, depth_and_cons, DMFormula.depth_and_cons, ← List.map_cons]
    exact congrArg (1 + ·) (listDepth_map_ofDM_eq fun h hh => depth_ofDM h)

/-- A CNF clause encoded as a depth-`≤ 1` disjunction of `TCFormula` literals via
`TCFormula.ofDM ∘ DMFormula.ofClause`. -/
@[expose] def ofClause (c : Clause V) : TCFormula V :=
  ofDM (DMFormula.ofClause c)

theorem ofClause_eq_or (c : Clause V) :
    ofClause c = .or (c.map fun l => .lit l.1 l.2) := by
  simp [ofClause, DMFormula.ofClause, List.map_map, Function.comp_def]

@[simp] theorem eval_ofClause (σ : V → Bool) (c : Clause V) :
    (ofClause c).eval σ = c.eval σ := by
  rw [ofClause, eval_ofDM, DMFormula.eval_ofClause]

theorem depth_ofClause_le (c : Clause V) : (ofClause c).depth ≤ 1 := by
  rw [ofClause, depth_ofDM]
  exact DMFormula.depth_ofClause_le c

theorem subSize_ofClause (c : Clause V) : (ofClause c).subSize = 1 + c.length := by
  rw [ofClause_eq_or, subSize_or, List.map_map]
  have hconst : (subSize ∘ fun l : Literal V => TCFormula.lit l.1 l.2) = fun _ => 1 :=
    funext fun _ => subSize_lit _ _
  rw [hconst, List.map_const', List.sum_replicate_nat, Nat.mul_one]

end TCFormula

end Cslib.Logic.PL
