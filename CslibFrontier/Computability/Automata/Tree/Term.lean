/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Tree.Basic

/-!
# Open Ranked Terms

This module defines finite open ranked terms (`RTreeTerm`) over a finite ranked alphabet `A` with
variable leaves in `α`, providing the shared term representation used by tree homomorphisms and
regular tree grammars [ComonEtAl2008, GecsegSteinby1997]:

* **Open ranked terms and ground embedding** (`RTreeTerm`, `RTreeTerm.instDecidableEq`,
  `RTreeTerm.ofRTree`, `RTreeTerm.ofRTree_injective`): ranked trees extended with variable leaves,
  decidable equality, and the injective embedding of ground trees `RTree A`.
* **Ground substitution and linearity** (`RTreeTerm.subst`, `RTreeTerm.subst_ofRTree`,
  `RTreeTerm.OccursIn`, `RTreeTerm.IsLinear`, `RTreeTerm.subst_congr`): simultaneous substitution
  of ground trees for variables, variable occurrence, syntactic linearity (no variable occurs more
  than once), and congruence of substitution on occurring variables.

## Main definitions

* `Cslib.Automata.Tree.RTreeTerm`: finite open ranked terms over a ranked alphabet `A` with
  variables in `α`.
* `Cslib.Automata.Tree.RTreeTerm.ofRTree`: injective embedding of ground ranked trees into
  `RTreeTerm`.
* `Cslib.Automata.Tree.RTreeTerm.subst`: simultaneous ground substitution for variables.
* `Cslib.Automata.Tree.RTreeTerm.OccursIn`, `Cslib.Automata.Tree.RTreeTerm.IsLinear`: variable
  occurrence and syntactic linearity predicates.

## Main results

* `Cslib.Automata.Tree.RTreeTerm.ofRTree_injective`: ground-tree embedding into open terms is
  injective.
* `Cslib.Automata.Tree.RTreeTerm.subst_ofRTree`: substitution leaves embedded ground trees
  unchanged.
* `Cslib.Automata.Tree.RTreeTerm.subst_congr`: ground substitution depends only on values assigned
  to occurring variables.

## References

* [H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison, M. Tommasi,
  *Tree Automata Techniques and Applications*][ComonEtAl2008]
* [F. Gécseg, M. Steinby, *Tree Languages*, in *Handbook of Formal Languages, Volume 3: Beyond
  Words*][GecsegSteinby1997]
-/

public section

universe u v

namespace Cslib.Automata.Tree

/-- A finite open ranked term over a ranked alphabet `A` with variables in `α`
[ComonEtAl2008, GecsegSteinby1997]. -/
inductive RTreeTerm (A : RankedAlphabet.{u}) (α : Type v) : Type (max u v)
  /-- A variable leaf. -/
  | var (x : α) : RTreeTerm A α
  /-- A node labeled by `f` with `A.rank f` ordered child terms. -/
  | node (f : A.Symbol) (children : Fin (A.rank f) → RTreeTerm A α) : RTreeTerm A α

namespace RTreeTerm

variable {A : RankedAlphabet.{u}} {α : Type v}

/-- Decidable equality on open ranked terms when equality on variables is decidable. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (RTreeTerm A α)
  | .var x, .var y =>
    decidable_of_iff (x = y) ⟨congrArg var, var.inj⟩
  | .var _, .node _ _ => isFalse fun h => nomatch h
  | .node _ _, .var _ => isFalse fun h => nomatch h
  | .node f₁ c₁, .node f₂ c₂ =>
    if hf : f₁ = f₂ then
      match f₂, c₂, hf with
      | _, c₂, rfl =>
        letI : ∀ i, Decidable (c₁ i = c₂ i) := fun i => instDecidableEq (c₁ i) (c₂ i)
        decidable_of_iff (∀ i, c₁ i = c₂ i)
          ⟨fun h => congrArg (node f₁) (funext h),
            fun h i => congrFun (eq_of_heq (node.inj h).2) i⟩
    else isFalse fun h => hf (node.inj h).1

/-- Embed a ground ranked tree `t : RTree A` as a variable-free open ranked term. -/
@[expose] def ofRTree : RTree A → RTreeTerm A α
  | .node f children => .node f fun i => ofRTree (children i)

/-- Unfolding lemma for `ofRTree` on a node. -/
@[simp] theorem ofRTree_node (f : A.Symbol) (children : Fin (A.rank f) → RTree A) :
    (ofRTree (.node f children) : RTreeTerm A α) = .node f fun i => ofRTree (children i) := rfl

/-- An embedded ground tree is never a variable leaf. -/
@[simp] theorem ofRTree_ne_var (t : RTree A) (x : α) :
    (ofRTree t : RTreeTerm A α) ≠ .var x := by
  cases t
  intro h
  cases h

/-- Embedding ground trees into open ranked terms is injective. -/
theorem ofRTree_injective : Function.Injective (ofRTree (A := A) (α := α)) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | node f₁ c₁ ih =>
    cases t₂ with
    | node f₂ c₂ =>
      simp only [ofRTree_node] at h
      obtain ⟨rfl, hc⟩ := node.inj h
      exact congrArg (RTree.node f₁) (funext fun i => ih i (congrFun (eq_of_heq hc) i))

/-- Simultaneous ground substitution `u.subst σ`, replacing each variable `x` in `u` by the ranked
tree `σ x`. -/
@[expose] def subst : RTreeTerm A α → (α → RTree A) → RTree A
  | .var x, σ => σ x
  | .node f children, σ => .node f fun i => (children i).subst σ

/-- Unfolding lemma for substituting into a variable term. -/
@[simp] theorem subst_var (x : α) (σ : α → RTree A) :
    (var x : RTreeTerm A α).subst σ = σ x := rfl

/-- Unfolding lemma for substituting into a node term. -/
@[simp] theorem subst_node (f : A.Symbol) (children : Fin (A.rank f) → RTreeTerm A α)
    (σ : α → RTree A) :
    (node f children).subst σ = .node f fun i => (children i).subst σ := rfl

/-- Substituting into an embedded ground tree leaves it unchanged. -/
@[simp] theorem subst_ofRTree (t : RTree A) (σ : α → RTree A) :
    (ofRTree t : RTreeTerm A α).subst σ = t := by
  induction t with
  | node f children ih =>
    simp only [ofRTree_node, subst_node]
    exact congrArg (RTree.node f) (funext ih)

/-- Variable occurrence predicate: `u.OccursIn x` holds when variable `x` appears at least once in
the open term `u`. -/
inductive OccursIn (x : α) : RTreeTerm A α → Prop
  /-- `x` occurs in `.var x`. -/
  | var : OccursIn x (.var x)
  /-- `x` occurs in `.node f children` if it occurs in some child `children i`. -/
  | node (f : A.Symbol) (children : Fin (A.rank f) → RTreeTerm A α) (i : Fin (A.rank f))
      (h : OccursIn x (children i)) : OccursIn x (.node f children)

/-- `x` occurs in `.var y` if and only if `x = y`. -/
@[simp] theorem occursIn_var_iff (x y : α) :
    OccursIn (A := A) x (.var y) ↔ x = y :=
  ⟨fun | .var => rfl, fun h => h ▸ .var⟩

/-- Syntactic linearity of an open term: no variable occurs more than once in `u`
[ComonEtAl2008, §1.4; GecsegSteinby1997]. -/
inductive IsLinear : RTreeTerm A α → Prop
  /-- A single variable is linear. -/
  | var (x : α) : IsLinear (.var x)
  /-- A compound term is linear if every child is linear and distinct children share no variables.
  -/
  | node (f : A.Symbol) (children : Fin (A.rank f) → RTreeTerm A α)
      (hchildren : ∀ i, IsLinear (children i))
      (hdisj : ∀ i j, i ≠ j → ∀ x, ¬ (OccursIn x (children i) ∧ OccursIn x (children j))) :
      IsLinear (.node f children)

/-- Ground substitution depends only on the values of `σ` at variables occurring in `u`. -/
theorem subst_congr {u : RTreeTerm A α} {σ₁ σ₂ : α → RTree A}
    (h : ∀ x, u.OccursIn x → σ₁ x = σ₂ x) :
    u.subst σ₁ = u.subst σ₂ := by
  induction u with
  | var x => exact h x .var
  | node f children ih =>
    simp only [subst_node]
    exact congrArg (RTree.node f) (funext fun i => ih i fun x hx => h x (.node f children i hx))

end RTreeTerm

end Cslib.Automata.Tree
