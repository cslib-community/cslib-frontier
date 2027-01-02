/-
Copyright (c) 2027 Anthropic, PBC, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Words.DefectEquations
public import Mathlib.Computability.Primrec.List

import Mathlib.Tactic.Linarith

/-!
# Word equations with linear length constraints

A *word equation with constants* over the alphabet `α` is an equation between two strings of
letters `a : α` and variables `X₀, X₁, …`. We write it as a constant-free word equation
`Cslib.Combinatorics.Words.WordEquation (α ⊕ ℕ)` over the letters and the variables, as in
[ChoffrutKarhumaki1997, §4.5]: a substitution `σ : ℕ → List α` solves it when the morphism
`substitute σ`, which fixes the letters and sends `Xₙ` to `σ n`, is a solution. A *length
constraint* is an affine equation with integer coefficients in the lengths `|Xₙ|`
(`AffineForm ℕ`). A `ConstrainedEquation` is one word equation with a finite list of length
constraints; this is the problem of [AnthropicCryptoNotes2026WordEquations, §1].

An equation is *regular* if each variable occurs at most once on each side, and *strictly regular*
if moreover both sides have the same variables.

## Main definitions

* `Cslib.WordEquations.substitute`: the morphism of a substitution, fixing the letters.
* `Cslib.Combinatorics.Words.WordEquation.IsRegular`,
  `Cslib.Combinatorics.Words.WordEquation.IsStrictlyRegular`: regular word equations.
* `Cslib.WordEquations.AffineForm`: an affine form `∑ cᵢ xᵢ + c` with integer coefficients.
* `Cslib.WordEquations.ConstrainedEquation`: a word equation with length constraints, with its
  solutions `ConstrainedEquation.IsSolution` and its `Primcodable` encoding.
* `Cslib.WordEquations.ConstrainedEquation.pad`: puts the variables that only the constraints
  mention in front of both sides.

## Main results

* `Cslib.Combinatorics.Words.WordEquation.isSolution_concat_iff`: a system of equations is
  equivalent to the concatenated equation together with the constraints `|Eᵢ| = |Fᵢ|`.
* `Cslib.WordEquations.ConstrainedEquation.isSolution_pad`,
  `Cslib.WordEquations.ConstrainedEquation.isStrictlyRegular_pad`: padding keeps the solutions
  and makes every constrained variable occur in a strictly regular equation.

## References

* [Anthropic, *Word equations with length constraints are undecidable*, note 000192 of
  crypto-notes][AnthropicCryptoNotes2026WordEquations]
* [C. Choffrut and J. Karhumäki, *Combinatorics of Words*, Handbook of Formal Languages, Vol. 1,
  Chapter 6][ChoffrutKarhumaki1997]
-/

public section

namespace Cslib

open Combinatorics.Words (WordEquation)

namespace WordEquations

variable {α ι κ : Type*}

/-! ### Strings of letters and variables -/

/-- A string of letters `Sum.inl a` and variables `Sum.inr n`, the variable `n` standing for
`Xₙ`. -/
abbrev Pattern (α : Type*) := List (α ⊕ ℕ)

/-- The morphism of the substitution `σ`: it fixes each letter and sends `Xₙ` to `σ n`. -/
@[expose] def substitute (σ : ℕ → List α) : Language.Hom (α ⊕ ℕ) α :=
  Language.Hom.lift (Sum.elim (fun a => [a]) σ)

/-- The indices of the variables in a string, listed once for each occurrence. -/
@[expose] def occurrences (E : Pattern α) : List ℕ := E.filterMap Sum.getRight?

variable {σ : ℕ → List α} {ρ : ℕ → ℕ} {E F : Pattern α}

@[simp] theorem substitute_nil : substitute σ [] = [] := rfl

@[simp] theorem substitute_cons_inl (a : α) : substitute σ (.inl a :: E) = a :: substitute σ E :=
  rfl

@[simp] theorem substitute_cons_inr (n : ℕ) :
    substitute σ (.inr n :: E) = σ n ++ substitute σ E := rfl

@[simp] theorem occurrences_nil : occurrences ([] : Pattern α) = [] := rfl

@[simp] theorem occurrences_cons_inl (a : α) : occurrences (.inl a :: E) = occurrences E := rfl

@[simp] theorem occurrences_cons_inr (n : ℕ) :
    occurrences (.inr n :: E : Pattern α) = n :: occurrences E := rfl

@[simp] theorem occurrences_append : occurrences (E ++ F) = occurrences E ++ occurrences F :=
  List.filterMap_append

@[simp] theorem occurrences_map_inr (l : List ℕ) : occurrences (l.map (.inr) : Pattern α) = l := by
  induction l <;> simp [*]

/-- Puts the variable `ρ n` in place of the variable `n`. -/
@[expose] def renameVars (ρ : ℕ → ℕ) (E : Pattern α) : Pattern α := E.map (Sum.map id ρ)

@[simp] theorem substitute_renameVars :
    substitute σ (renameVars ρ E) = substitute (fun n => σ (ρ n)) E := by
  induction E with
  | nil => rfl
  | cons s E ih => cases s <;> simp_all [renameVars]

@[simp] theorem occurrences_renameVars : occurrences (renameVars ρ E) = (occurrences E).map ρ := by
  induction E with
  | nil => rfl
  | cons s E ih => cases s <;> simp_all [renameVars]

/-! ### Affine forms -/

/-- An affine form with integer coefficients in unknowns indexed by `ι`: the pair `(c, i)` stands
for the term `c * x i`, and `const` is the constant term. -/
structure AffineForm (ι : Type*) where
  /-- The terms `c * x i`, as pairs `(c, i)`. -/
  terms : List (ℤ × ι)
  /-- The constant term. -/
  const : ℤ

namespace AffineForm

/-- The value of an affine form at a vector of natural numbers. -/
@[expose] def eval (f : AffineForm ι) (x : ι → ℕ) : ℤ :=
  (f.terms.map fun t => t.1 * (x t.2 : ℤ)).sum + f.const

/-- The form `x i`. -/
@[expose] def unknown (i : ι) : AffineForm ι := ⟨[(1, i)], 0⟩

/-- The difference of two forms. -/
@[expose] def sub (f g : AffineForm ι) : AffineForm ι :=
  ⟨f.terms ++ g.terms.map fun t => (-t.1, t.2), f.const - g.const⟩

/-- Puts the unknown `φ i` in place of the unknown `i`. -/
@[expose] def rename (φ : ι → κ) (f : AffineForm ι) : AffineForm κ :=
  ⟨f.terms.map fun t => (t.1, φ t.2), f.const⟩

@[simp] theorem eval_nil (c : ℤ) (x : ι → ℕ) : eval ⟨[], c⟩ x = c := by simp [eval]

@[simp] theorem eval_cons (t : ℤ × ι) (l : List (ℤ × ι)) (c : ℤ) (x : ι → ℕ) :
    eval ⟨t :: l, c⟩ x = t.1 * x t.2 + eval ⟨l, c⟩ x := by simp [eval, add_assoc]

@[simp] theorem eval_unknown (i : ι) (x : ι → ℕ) : (unknown i).eval x = x i := by simp [unknown]

@[simp] theorem eval_sub (f g : AffineForm ι) (x : ι → ℕ) :
    (f.sub g).eval x = f.eval x - g.eval x := by
  obtain ⟨l, c⟩ := g
  induction l <;> simp [sub, eval, neg_mul] at * <;> linarith

@[simp] theorem eval_rename (φ : ι → κ) (f : AffineForm ι) (x : κ → ℕ) :
    (f.rename φ).eval x = f.eval fun i => x (φ i) := by
  simp [rename, eval, Function.comp_def]

/-- A form depends only on the unknowns that it mentions. -/
theorem eval_congr {f : AffineForm ι} {x y : ι → ℕ} (h : ∀ t ∈ f.terms, x t.2 = y t.2) :
    f.eval x = f.eval y := by
  unfold eval
  congr 2
  exact List.map_congr_left fun t ht => by simp only [h t ht]

end AffineForm

/-- The length of a string, as an affine form in the lengths of the variables. -/
@[expose] def lengthForm (E : Pattern α) : AffineForm ℕ :=
  ⟨(occurrences E).map fun n => (1, n), (E.length : ℤ) - (occurrences E).length⟩

@[simp] theorem eval_lengthForm :
    (lengthForm E).eval (fun n => (σ n).length) = (substitute σ E).length := by
  induction E with
  | nil => simp [lengthForm, AffineForm.eval]
  | cons s E ih =>
    cases s <;> simp only [lengthForm, AffineForm.eval, List.map_map] at ih ⊢ <;>
      simp only [Function.comp_def, occurrences_cons_inl, occurrences_cons_inr,
        substitute_cons_inl, substitute_cons_inr, List.map_cons, List.sum_cons, List.length_cons,
        List.length_append] at ih ⊢ <;> push_cast at ih ⊢ <;> omega

end WordEquations

/-! ### Regular equations and systems -/

namespace Combinatorics.Words.WordEquation

open WordEquations

variable {α : Type*} {σ : ℕ → List α} {ρ : ℕ → ℕ}

/-- Each variable occurs at most once on each side. -/
@[expose] def IsRegular (E : WordEquation (α ⊕ ℕ)) : Prop :=
  (occurrences E.lhs).Nodup ∧ (occurrences E.rhs).Nodup

/-- The two sides have the same variables, and each of them occurs exactly once on each side. -/
@[expose] def IsStrictlyRegular (E : WordEquation (α ⊕ ℕ)) : Prop :=
  (occurrences E.lhs).Nodup ∧ (occurrences E.lhs).Perm (occurrences E.rhs)

/-- The indices of the variables that occur in the equation. -/
@[expose] def vars (E : WordEquation (α ⊕ ℕ)) : List ℕ :=
  occurrences E.lhs ++ occurrences E.rhs

/-- Renames the variables on both sides. -/
@[expose] def rename (ρ : ℕ → ℕ) (E : WordEquation (α ⊕ ℕ)) : WordEquation (α ⊕ ℕ) :=
  ⟨renameVars ρ E.lhs, renameVars ρ E.rhs⟩

/-- The system `E₁ = F₁, …, Eᵣ = Fᵣ` gives the equation `E₁⋯Eᵣ = F₁⋯Fᵣ`. A system is called
(strictly) regular if this equation is. -/
@[expose] def concat (system : List (WordEquation (α ⊕ ℕ))) : WordEquation (α ⊕ ℕ) :=
  ⟨system.flatMap fun E => E.lhs, system.flatMap fun E => E.rhs⟩

variable {E : WordEquation (α ⊕ ℕ)} {system system' : List (WordEquation (α ⊕ ℕ))}

theorem isSolution_substitute_iff :
    E.IsSolution (substitute σ) ↔ substitute σ E.lhs = substitute σ E.rhs := Iff.rfl

@[simp] theorem isSolution_rename :
    (E.rename ρ).IsSolution (substitute σ) ↔ E.IsSolution (substitute fun n => σ (ρ n)) := by
  simp [isSolution_substitute_iff, rename]

@[simp] theorem vars_rename : (E.rename ρ).vars = E.vars.map ρ := by
  simp [vars, rename]

theorem IsStrictlyRegular.isRegular (h : E.IsStrictlyRegular) : E.IsRegular :=
  ⟨h.1, h.2.nodup_iff.1 h.1⟩

theorem IsStrictlyRegular.rename (h : E.IsStrictlyRegular) (inj : ρ.Injective) :
    (E.rename ρ).IsStrictlyRegular := by
  simpa only [IsStrictlyRegular, WordEquation.rename, occurrences_renameVars] using
    ⟨h.1.map inj, h.2.map ρ⟩

theorem concat_map_rename : concat (system.map (rename ρ)) = (concat system).rename ρ := by
  simp [concat, rename, renameVars, List.flatMap_map, List.map_flatMap]

/-- Two strictly regular systems with no variable in common form a strictly regular system. -/
theorem IsStrictlyRegular.append (h : (concat system).IsStrictlyRegular)
    (h' : (concat system').IsStrictlyRegular)
    (disjoint : ∀ m ∈ (concat system).vars, ∀ n ∈ (concat system').vars, m ≠ n) :
    (concat (system ++ system')).IsStrictlyRegular := by
  simp only [IsStrictlyRegular, concat, List.flatMap_append, occurrences_append,
    List.nodup_append]
  exact ⟨⟨h.1, h'.1, fun m hm n hn => disjoint m (List.mem_append_left _ hm) n
    (List.mem_append_left _ hn)⟩, h.2.append h'.2⟩

/-- A system is equivalent to its concatenation together with the constraints `|Eᵢ| = |Fᵢ|`. -/
theorem isSolution_concat_iff :
    ((concat system).IsSolution (substitute σ) ∧
        ∀ E ∈ system, (substitute σ E.lhs).length = (substitute σ E.rhs).length) ↔
      ∀ E ∈ system, E.IsSolution (substitute σ) := by
  induction system with
  | nil => simp [concat, isSolution_substitute_iff]
  | cons E system ih =>
    simp only [List.forall_mem_cons, ← ih]
    simp only [concat, isSolution_substitute_iff, List.flatMap_cons, Language.Hom.map_append]
    exact ⟨fun ⟨h, first, rest⟩ => ⟨(List.append_inj h first).1, (List.append_inj h first).2,
      rest⟩, fun ⟨first, h, rest⟩ => ⟨by rw [first, h], by rw [first], rest⟩⟩

end Combinatorics.Words.WordEquation

namespace WordEquations

variable {α ι : Type*}

/-! ### Constrained equations -/

/-- One word equation with finitely many length constraints. The form `f` stands for the
constraint `f(|X₀|, |X₁|, …) = 0`. A constraint may mention variables that the equation does not
(`ConstrainedEquation.pad` removes them without changing the solutions). -/
structure ConstrainedEquation (α : Type*) where
  /-- The word equation. -/
  equation : WordEquation (α ⊕ ℕ)
  /-- The length constraints `f(|X₀|, |X₁|, …) = 0`. -/
  constraints : List (AffineForm ℕ)

namespace ConstrainedEquation

/-- The substitution `σ` solves the equation and satisfies the constraints. -/
@[expose] def IsSolution (I : ConstrainedEquation α) (σ : ℕ → List α) : Prop :=
  I.equation.IsSolution (substitute σ) ∧ ∀ f ∈ I.constraints, f.eval (fun n => (σ n).length) = 0

/-- Every variable of the equation or of the constraints occurs exactly once on each side of the
equation. -/
@[expose] def IsStrictlyRegular (I : ConstrainedEquation α) : Prop :=
  I.equation.IsStrictlyRegular ∧ ∀ f ∈ I.constraints, ∀ t ∈ f.terms, t.2 ∈ I.equation.vars

/-- Puts each variable that occurs only in the constraints in front of both sides. -/
@[expose] def pad (I : ConstrainedEquation α) : ConstrainedEquation α :=
  let mentioned := I.constraints.flatMap fun f => f.terms.map fun t => t.2
  let new := (List.range (mentioned.sum + 1)).filter
    fun n => decide (n ∈ mentioned ∧ n ∉ I.equation.vars)
  ⟨⟨new.map .inr ++ I.equation.lhs, new.map .inr ++ I.equation.rhs⟩, I.constraints⟩

variable {I : ConstrainedEquation α} {σ : ℕ → List α}

private theorem le_sum_of_mem {l : List ℕ} {n : ℕ} (h : n ∈ l) : n ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

theorem isSolution_pad : I.pad.IsSolution σ ↔ I.IsSolution σ := by
  simp [pad, IsSolution, WordEquation.isSolution_substitute_iff]

theorem vars_subset_pad : I.equation.vars ⊆ I.pad.equation.vars := by
  intro n
  simp only [pad, WordEquation.vars, occurrences_append, List.mem_append]
  tauto

theorem isStrictlyRegular_pad (h : I.equation.IsStrictlyRegular) : I.pad.IsStrictlyRegular := by
  refine ⟨⟨?_, ?_⟩, fun f hf t ht => ?_⟩
  · simp only [pad, occurrences_append, occurrences_map_inr, List.nodup_append]
    refine ⟨List.nodup_range.filter _, h.1, fun m hm n hn same => ?_⟩
    exact (of_decide_eq_true (List.mem_filter.1 hm).2).2
      (List.mem_append_left _ (same ▸ hn))
  · simpa only [pad, occurrences_append] using h.2.append_left _
  · by_cases old : t.2 ∈ I.equation.vars
    · exact vars_subset_pad old
    · have mentioned : t.2 ∈ I.constraints.flatMap fun f => f.terms.map fun t => t.2 :=
        List.mem_flatMap.2 ⟨f, hf, List.mem_map_of_mem ht⟩
      refine List.mem_append_left _ ?_
      simp only [pad, occurrences_append, occurrences_map_inr]
      exact List.mem_append_left _ (List.mem_filter.2 ⟨List.mem_range.2
        (Nat.lt_succ_of_le (le_sum_of_mem mentioned)),
        decide_eq_true ⟨mentioned, old⟩⟩)

/-- The equation `X₀X₀ = abab` over `Bool` (with `a = true`, `b = false`) with the constraint
`|X₀| = 2`: its variable is repeated on the left. -/
private def repeated : ConstrainedEquation Bool :=
  ⟨⟨[.inr 0, .inr 0], [.inl true, .inl false, .inl true, .inl false]⟩, [⟨[(1, 0)], -2⟩]⟩

/-- `X₀ = ab` solves it, `X₀ = aa` does not, and the equation is not regular. -/
private example : repeated.IsSolution fun _ => [true, false] := by
  simp [repeated, IsSolution, WordEquation.isSolution_substitute_iff, AffineForm.eval]

private example : ¬repeated.IsSolution fun _ => [true, true] := by
  simp [repeated, IsSolution, WordEquation.isSolution_substitute_iff]

private example : ¬repeated.equation.IsRegular := by
  simp [repeated, WordEquation.IsRegular]

end ConstrainedEquation

/-! ### Encodings

Each structure is encoded as the pair of its fields. -/

/-- Word equations as pairs of their sides. -/
def _root_.Cslib.Combinatorics.Words.WordEquation.equivProd (Ξ : Type*) :
    WordEquation Ξ ≃ List Ξ × List Ξ where
  toFun E := (E.lhs, E.rhs)
  invFun p := ⟨p.1, p.2⟩

instance {Ξ : Type*} [Primcodable Ξ] : Primcodable (WordEquation Ξ) :=
  Primcodable.ofEquiv _ (WordEquation.equivProd Ξ)

/-- Affine forms as pairs of their terms and their constant. -/
def AffineForm.equivProd (ι : Type*) : AffineForm ι ≃ List (ℤ × ι) × ℤ where
  toFun f := (f.terms, f.const)
  invFun p := ⟨p.1, p.2⟩

instance [Primcodable ι] : Primcodable (AffineForm ι) :=
  Primcodable.ofEquiv _ (AffineForm.equivProd ι)

/-- Constrained equations as pairs of their equation and their constraints. -/
def ConstrainedEquation.equivProd (α : Type*) :
    ConstrainedEquation α ≃ WordEquation (α ⊕ ℕ) × List (AffineForm ℕ) where
  toFun I := (I.equation, I.constraints)
  invFun p := ⟨p.1, p.2⟩

instance [Primcodable α] : Primcodable (ConstrainedEquation α) :=
  Primcodable.ofEquiv _ (ConstrainedEquation.equivProd α)

section Primrec

variable {Ξ : Type*} [Primcodable Ξ] [Primcodable ι] [Primcodable α]

theorem _root_.Cslib.Combinatorics.Words.WordEquation.primrec_lhs :
    Primrec (WordEquation.lhs : WordEquation Ξ → List Ξ) :=
  Primrec.fst.comp (Primrec.of_equiv (e := WordEquation.equivProd Ξ))

theorem _root_.Cslib.Combinatorics.Words.WordEquation.primrec_rhs :
    Primrec (WordEquation.rhs : WordEquation Ξ → List Ξ) :=
  Primrec.snd.comp (Primrec.of_equiv (e := WordEquation.equivProd Ξ))

theorem _root_.Cslib.Combinatorics.Words.WordEquation.primrec₂_mk :
    Primrec₂ (WordEquation.mk : List Ξ → List Ξ → WordEquation Ξ) :=
  (Primrec.of_equiv_symm (e := WordEquation.equivProd Ξ)).comp₂ Primrec₂.pair

theorem AffineForm.primrec_terms : Primrec (AffineForm.terms : AffineForm ι → List (ℤ × ι)) :=
  Primrec.fst.comp (Primrec.of_equiv (e := AffineForm.equivProd ι))

theorem AffineForm.primrec_const : Primrec (AffineForm.const : AffineForm ι → ℤ) :=
  Primrec.snd.comp (Primrec.of_equiv (e := AffineForm.equivProd ι))

theorem AffineForm.primrec₂_mk :
    Primrec₂ (AffineForm.mk : List (ℤ × ι) → ℤ → AffineForm ι) :=
  (Primrec.of_equiv_symm (e := AffineForm.equivProd ι)).comp₂ Primrec₂.pair

theorem ConstrainedEquation.primrec_equation :
    Primrec (ConstrainedEquation.equation : ConstrainedEquation α → WordEquation (α ⊕ ℕ)) :=
  Primrec.fst.comp (Primrec.of_equiv (e := ConstrainedEquation.equivProd α))

theorem ConstrainedEquation.primrec_constraints :
    Primrec (ConstrainedEquation.constraints : ConstrainedEquation α → List (AffineForm ℕ)) :=
  Primrec.snd.comp (Primrec.of_equiv (e := ConstrainedEquation.equivProd α))

theorem ConstrainedEquation.primrec₂_mk : Primrec₂ (ConstrainedEquation.mk :
    WordEquation (α ⊕ ℕ) → List (AffineForm ℕ) → ConstrainedEquation α) :=
  (Primrec.of_equiv_symm (e := ConstrainedEquation.equivProd α)).comp₂ Primrec₂.pair

end Primrec

end WordEquations

end Cslib
