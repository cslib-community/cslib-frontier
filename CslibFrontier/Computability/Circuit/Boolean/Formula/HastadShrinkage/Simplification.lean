/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
import Mathlib.Tactic.FinCases

/-!
# Håstad's formula simplification and restriction commutativity

To analyze Håstad's `p²` shrinkage for De Morgan formulas [Hastad1998], we represent formulas
in negation normal form over `{const, lit, and, or}` (`DMFormula`) and implement Håstad's
bottom-up restriction-simplification operator (`simplifyRestrict`), which propagates constants and
applies the one-variable simplification rules (`x_i ∧ ψ(x_i) ↦ x_i ∧ ψ(true)` and
`x_i ∨ ψ(x_i) ↦ x_i ∨ ψ(false)`).

Separating `DMFormula` from `Formula Boolean.signature n` (whose `gate` children live in
`Fin (signature.Arity op) → Formula`) allows direct structural pattern matching on literals and
binary connectives during bottom-up simplification and syntactic De Morgan duality.

We prove all structural invariants of `simplifyRestrict`: semantic correctness
(`eval_simplifyRestrict`), leaf-size monotonicity (`leafSize_simplifyRestrict_le`), commutativity of
compatible restrictions (`simplifyRestrict_simplifyRestrict`, [Hastad1998, Lemma 3.1]), duality
(`simplifyRestrict_dual`), and the bridge from native `Formula Boolean.signature n` to `DMFormula`
(`formulaSize_comp_fill_le_simplifyRestrict`).

## Main definitions

* `Cslib.Circuits.Formula.Hastad.DMFormula`: De Morgan formulas with negations at the leaves.
* `Cslib.Circuits.Formula.Hastad.Compatible`, `Cslib.Circuits.Formula.Hastad.union`,
  `Cslib.Circuits.Formula.Hastad.single`: compatibility and combination of partial assignments.
* `Cslib.Circuits.Formula.Hastad.simplifyRestrict`: Håstad's bottom-up simplification with
  one-variable rules.

## Main results

* `Cslib.Circuits.Formula.Hastad.eval_simplifyRestrict`: simplification preserves the restricted
  Boolean function.
* `Cslib.Circuits.Formula.Hastad.simplifyRestrict_simplifyRestrict`: Håstad's commutativity lemma
  for compatible restrictions [Hastad1998, Lemma 3.1].
* `Cslib.Circuits.Formula.Hastad.formulaSize_comp_fill_le_simplifyRestrict`: native formula size
  of `f ∘ ρ.fill` is at most `(simplifyRestrict ρ φ).leafSize`.

## References

* [J. Håstad, *The Shrinkage Exponent of de Morgan Formulas is 2*][Hastad1998]
-/

public section

namespace Cslib.Circuits.Formula.Hastad

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Finset Function

variable {n : ℕ}

/-! ### De Morgan formulas with literals at the leaves -/

/-- A De Morgan formula in negation normal form on `n` Boolean inputs, with literals `lit i neg`
(`x_i` when `neg = false`, `¬ x_i` when `neg = true`), constants, binary conjunctions, and binary
disjunctions. -/
inductive DMFormula (n : ℕ) : Type
  | const (b : Bool) : DMFormula n
  | lit (i : Fin n) (neg : Bool) : DMFormula n
  | and (φ₁ φ₂ : DMFormula n) : DMFormula n
  | or (φ₁ φ₂ : DMFormula n) : DMFormula n
  deriving DecidableEq, Repr

namespace DMFormula

/-- Evaluating a `DMFormula` on an input string `x`. -/
@[expose] def eval : DMFormula n → BitString n → Bool
  | const b, _ => b
  | lit i neg, x => x i != neg
  | and φ₁ φ₂, x => φ₁.eval x && φ₂.eval x
  | or φ₁ φ₂, x => φ₁.eval x || φ₂.eval x

@[simp] theorem eval_const (b : Bool) (x : BitString n) :
    (const b : DMFormula n).eval x = b := rfl
@[simp] theorem eval_lit (i : Fin n) (neg : Bool) (x : BitString n) :
    (lit i neg : DMFormula n).eval x = (x i != neg) := rfl
@[simp] theorem eval_and (φ₁ φ₂ : DMFormula n) (x : BitString n) :
    (and φ₁ φ₂).eval x = (φ₁.eval x && φ₂.eval x) := rfl
@[simp] theorem eval_or (φ₁ φ₂ : DMFormula n) (x : BitString n) :
    (or φ₁ φ₂).eval x = (φ₁.eval x || φ₂.eval x) := rfl

/-- Number of literal leaves of a `DMFormula` (`L(φ)`). -/
@[expose] def leafSize : DMFormula n → ℕ
  | const _ => 0
  | lit _ _ => 1
  | and φ₁ φ₂ => φ₁.leafSize + φ₂.leafSize
  | or φ₁ φ₂ => φ₁.leafSize + φ₂.leafSize

@[simp] theorem leafSize_const (b : Bool) : (const b : DMFormula n).leafSize = 0 := rfl
@[simp] theorem leafSize_lit (i : Fin n) (neg : Bool) :
    (lit i neg : DMFormula n).leafSize = 1 := rfl
@[simp] theorem leafSize_and (φ₁ φ₂ : DMFormula n) :
    (and φ₁ φ₂).leafSize = φ₁.leafSize + φ₂.leafSize := rfl
@[simp] theorem leafSize_or (φ₁ φ₂ : DMFormula n) :
    (or φ₁ φ₂).leafSize = φ₁.leafSize + φ₂.leafSize := rfl

/-- Total tree node count, strictly positive and strictly decreasing on proper subformulas. -/
private def nodeSize : DMFormula n → ℕ
  | const _ => 1
  | lit _ _ => 1
  | and φ₁ φ₂ => 1 + φ₁.nodeSize + φ₂.nodeSize
  | or φ₁ φ₂ => 1 + φ₁.nodeSize + φ₂.nodeSize

@[simp] private theorem nodeSize_const (b : Bool) : (const b : DMFormula n).nodeSize = 1 := rfl
@[simp] private theorem nodeSize_lit (i : Fin n) (neg : Bool) :
    (lit i neg : DMFormula n).nodeSize = 1 := rfl
@[simp] private theorem nodeSize_and (φ₁ φ₂ : DMFormula n) :
    (and φ₁ φ₂).nodeSize = 1 + φ₁.nodeSize + φ₂.nodeSize := rfl
@[simp] private theorem nodeSize_or (φ₁ φ₂ : DMFormula n) :
    (or φ₁ φ₂).nodeSize = 1 + φ₁.nodeSize + φ₂.nodeSize := rfl

private theorem one_le_nodeSize (φ : DMFormula n) : 1 ≤ φ.nodeSize := by
  cases φ <;> simp <;> omega

/-- Variables appearing at leaves of `φ`. -/
@[expose] def vars : DMFormula n → Finset (Fin n)
  | const _ => ∅
  | lit i _ => {i}
  | and φ₁ φ₂ => φ₁.vars ∪ φ₂.vars
  | or φ₁ φ₂ => φ₁.vars ∪ φ₂.vars

@[simp] theorem vars_const (b : Bool) : (const b : DMFormula n).vars = ∅ := rfl
@[simp] theorem vars_lit (i : Fin n) (neg : Bool) :
    (lit i neg : DMFormula n).vars = {i} := rfl
@[simp] theorem vars_and (φ₁ φ₂ : DMFormula n) :
    (and φ₁ φ₂).vars = φ₁.vars ∪ φ₂.vars := rfl
@[simp] theorem vars_or (φ₁ φ₂ : DMFormula n) :
    (or φ₁ φ₂).vars = φ₁.vars ∪ φ₂.vars := rfl

theorem card_vars_le_leafSize (φ : DMFormula n) : φ.vars.card ≤ φ.leafSize := by
  induction φ with
  | const _ => simp
  | lit _ _ => simp
  | and _ _ ih₁ ih₂ => exact (card_union_le _ _).trans (Nat.add_le_add ih₁ ih₂)
  | or _ _ ih₁ ih₂ => exact (card_union_le _ _).trans (Nat.add_le_add ih₁ ih₂)

/-- `NoConst φ` means `φ` contains no constant nodes. -/
@[expose] def NoConst : DMFormula n → Prop
  | const _ => False
  | lit _ _ => True
  | and φ₁ φ₂ => φ₁.NoConst ∧ φ₂.NoConst
  | or φ₁ φ₂ => φ₁.NoConst ∧ φ₂.NoConst

@[simp] theorem noConst_const (b : Bool) : (const b : DMFormula n).NoConst ↔ False := Iff.rfl
@[simp] theorem noConst_lit (i : Fin n) (neg : Bool) :
    (lit i neg : DMFormula n).NoConst := trivial
@[simp] theorem noConst_and {φ₁ φ₂ : DMFormula n} :
    (and φ₁ φ₂).NoConst ↔ φ₁.NoConst ∧ φ₂.NoConst := Iff.rfl
@[simp] theorem noConst_or {φ₁ φ₂ : DMFormula n} :
    (or φ₁ φ₂).NoConst ↔ φ₁.NoConst ∧ φ₂.NoConst := Iff.rfl

theorem NoConst.one_le_leafSize {φ : DMFormula n} (hφ : φ.NoConst) : 1 ≤ φ.leafSize := by
  induction φ with
  | const _ => exact hφ.elim
  | lit _ _ => simp
  | and _ _ ih₁ _ => simp; have := ih₁ hφ.1; omega
  | or _ _ ih₁ _ => simp; have := ih₁ hφ.1; omega

theorem NoConst.eq_lit_of_leafSize_eq_one {φ : DMFormula n} (hφ : φ.NoConst)
    (h1 : φ.leafSize = 1) : ∃ i neg, φ = lit i neg := by
  cases φ with
  | const _ => exact hφ.elim
  | lit i neg => exact ⟨i, neg, rfl⟩
  | and φ₁ φ₂ =>
    have := hφ.1.one_le_leafSize
    have := hφ.2.one_le_leafSize
    simp at h1; omega
  | or φ₁ φ₂ =>
    have := hφ.1.one_le_leafSize
    have := hφ.2.one_le_leafSize
    simp at h1; omega

theorem NoConst.ne_const {φ : DMFormula n} (hφ : φ.NoConst) (b : Bool) : φ ≠ const b := by
  intro h; subst h; exact hφ

/-- A formula is either a constant or contains no constants. -/
@[expose] def IsConstOrNoConst (φ : DMFormula n) : Prop :=
  (∃ b, φ = const b) ∨ φ.NoConst

theorem IsConstOrNoConst.leafSize_eq_zero_iff {φ : DMFormula n} (hφ : φ.IsConstOrNoConst) :
    φ.leafSize = 0 ↔ ∃ b, φ = const b := by
  constructor
  · intro h0
    rcases hφ with h | h
    · exact h
    · exact absurd h.one_le_leafSize (by omega)
  · rintro ⟨b, rfl⟩; rfl

theorem IsConstOrNoConst.eq_lit_of_leafSize_eq_one {φ : DMFormula n} (hφ : φ.IsConstOrNoConst)
    (h1 : φ.leafSize = 1) : ∃ i neg, φ = lit i neg := by
  rcases hφ with ⟨b, rfl⟩ | h
  · simp at h1
  · exact h.eq_lit_of_leafSize_eq_one h1

theorem IsConstOrNoConst.noConst_of_one_le_leafSize {φ : DMFormula n} (hφ : φ.IsConstOrNoConst)
    (h1 : 1 ≤ φ.leafSize) : φ.NoConst := by
  rcases hφ with ⟨b, rfl⟩ | h
  · simp at h1
  · exact h

theorem IsConstOrNoConst.noConst_of_ne_const {φ : DMFormula n} (hφ : φ.IsConstOrNoConst)
    (hne : ∀ b, φ ≠ const b) : φ.NoConst := by
  rcases hφ with ⟨b, hb⟩ | h
  · exact absurd hb (hne b)
  · exact h

/-- Normal form for outputs of `simplifyRestrict`: no interior constants and no active
one-variable rule at any gate. -/
private def IsReduced : DMFormula n → Prop
  | const _ => True
  | lit _ _ => True
  | and φ₁ φ₂ =>
    φ₁.NoConst ∧ φ₂.NoConst ∧ φ₁.IsReduced ∧ φ₂.IsReduced ∧
    (∀ i neg, φ₁ = lit i neg → i ∉ φ₂.vars) ∧
    (∀ j neg, φ₂ = lit j neg → j ∉ φ₁.vars)
  | or φ₁ φ₂ =>
    φ₁.NoConst ∧ φ₂.NoConst ∧ φ₁.IsReduced ∧ φ₂.IsReduced ∧
    (∀ i neg, φ₁ = lit i neg → i ∉ φ₂.vars) ∧
    (∀ j neg, φ₂ = lit j neg → j ∉ φ₁.vars)

/-- Syntactic De Morgan dual `¬ φ`. -/
@[expose] def dual : DMFormula n → DMFormula n
  | const b => const (!b)
  | lit i neg => lit i (!neg)
  | and φ₁ φ₂ => or φ₁.dual φ₂.dual
  | or φ₁ φ₂ => and φ₁.dual φ₂.dual

@[simp] theorem dual_const (b : Bool) : (const b : DMFormula n).dual = const (!b) := rfl
@[simp] theorem dual_lit (i : Fin n) (neg : Bool) :
    (lit i neg : DMFormula n).dual = lit i (!neg) := rfl
@[simp] theorem dual_and (φ₁ φ₂ : DMFormula n) :
    (and φ₁ φ₂).dual = or φ₁.dual φ₂.dual := rfl
@[simp] theorem dual_or (φ₁ φ₂ : DMFormula n) :
    (or φ₁ φ₂).dual = and φ₁.dual φ₂.dual := rfl

@[simp] theorem dual_dual (φ : DMFormula n) : φ.dual.dual = φ := by
  induction φ with
  | const b => simp
  | lit i neg => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

@[simp] theorem leafSize_dual (φ : DMFormula n) : φ.dual.leafSize = φ.leafSize := by
  induction φ <;> simp [*]

@[simp] private theorem nodeSize_dual (φ : DMFormula n) : φ.dual.nodeSize = φ.nodeSize := by
  induction φ <;> simp [*]

/-- Helper indicator for `.or` nodes, used to strictly decrease induction rank on De Morgan dual. -/
private def isOrNat : DMFormula n → ℕ
  | or _ _ => 1
  | _ => 0

private theorem isOrNat_le (φ : DMFormula n) : φ.isOrNat ≤ 1 := by
  cases φ <;> simp [isOrNat]

/-- Auxiliary induction measure that decreases both for proper subformulas and from `.or φ₁ φ₂`
to `.and φ₁.dual φ₂.dual`. -/
private def rank (φ : DMFormula n) : ℕ :=
  2 * (φ.leafSize + φ.nodeSize) + φ.isOrNat

private theorem rank_and_dual_lt_or (φ₁ φ₂ : DMFormula n) :
    (and φ₁.dual φ₂.dual).rank < (or φ₁ φ₂).rank := by
  simp [rank, isOrNat]

private theorem rank_lt_of_size_lt {ψ φ : DMFormula n}
    (h : ψ.leafSize + ψ.nodeSize < φ.leafSize + φ.nodeSize) : ψ.rank < φ.rank := by
  have h1 := ψ.isOrNat_le
  have h2 := φ.isOrNat_le
  unfold rank
  omega

@[simp] theorem vars_dual (φ : DMFormula n) : φ.dual.vars = φ.vars := by
  induction φ <;> simp [*]

@[simp] theorem noConst_dual {φ : DMFormula n} : φ.dual.NoConst ↔ φ.NoConst := by
  induction φ <;> simp [*]

@[simp] theorem eval_dual (φ : DMFormula n) (x : BitString n) : φ.dual.eval x = !φ.eval x := by
  induction φ with
  | const b => simp
  | lit i neg =>
    simp only [dual_lit, eval_lit]
    cases x i <;> cases neg <;> simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, Bool.not_and]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂, Bool.not_or]

private theorem IsReduced.dual {φ : DMFormula n} (hφ : φ.IsReduced) : φ.dual.IsReduced := by
  induction φ with
  | const _ | lit _ _ => trivial
  | and φ₁ φ₂ ih₁ ih₂ =>
    rcases hφ with ⟨hc₁, hc₂, hr₁, hr₂, hl₁, hl₂⟩
    refine ⟨noConst_dual.mpr hc₁, noConst_dual.mpr hc₂, ih₁ hr₁, ih₂ hr₂, ?_, ?_⟩
    · intro i neg heq
      have h1 : φ₁ = lit i (!neg) := by simpa using congrArg DMFormula.dual heq
      simpa using hl₁ i (!neg) h1
    · intro j neg heq
      have h2 : φ₂ = lit j (!neg) := by simpa using congrArg DMFormula.dual heq
      simpa using hl₂ j (!neg) h2
  | or φ₁ φ₂ ih₁ ih₂ =>
    rcases hφ with ⟨hc₁, hc₂, hr₁, hr₂, hl₁, hl₂⟩
    refine ⟨noConst_dual.mpr hc₁, noConst_dual.mpr hc₂, ih₁ hr₁, ih₂ hr₂, ?_, ?_⟩
    · intro i neg heq
      have h1 : φ₁ = lit i (!neg) := by simpa using congrArg DMFormula.dual heq
      simpa using hl₁ i (!neg) h1
    · intro j neg heq
      have h2 : φ₂ = lit j (!neg) := by simpa using congrArg DMFormula.dual heq
      simpa using hl₂ j (!neg) h2

/-! ### Bridge to native `Formula Boolean.signature n` -/

/-- Translate a `DMFormula` to a native `Formula Boolean.signature n`. -/
private def toFormula : DMFormula n → Formula signature n
  | const b => Formula.const b
  | lit i false => Formula.input i
  | lit i true => (Formula.input i).not
  | and φ₁ φ₂ => φ₁.toFormula.and φ₂.toFormula
  | or φ₁ φ₂ => φ₁.toFormula.or φ₂.toFormula

private theorem eval_toFormula (φ : DMFormula n) (x : BitString n) :
    φ.toFormula.eval interpretation x = φ.eval x := by
  induction φ with
  | const b => simp [toFormula]
  | lit i neg => cases neg <;> simp [toFormula]
  | and _ _ ih₁ ih₂ => simp [toFormula, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [toFormula, ih₁, ih₂]

private theorem leafSize_toFormula (φ : DMFormula n) : φ.toFormula.leafSize = φ.leafSize := by
  induction φ with
  | const _ => simp [toFormula]
  | lit _ neg => cases neg <;> simp [toFormula]
  | and _ _ ih₁ ih₂ => simp [toFormula, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [toFormula, ih₁, ih₂]

/-- Constant-propagating conjunction helper. -/
private def mkAndConst (φ ψ : DMFormula n) : DMFormula n :=
  match φ with
  | const false => const false
  | const true => ψ
  | _ =>
    match ψ with
    | const false => const false
    | const true => φ
    | _ => and φ ψ

/-- Constant-propagating disjunction helper. -/
private def mkOrConst (φ ψ : DMFormula n) : DMFormula n :=
  match φ with
  | const true => const true
  | const false => ψ
  | _ =>
    match ψ with
    | const true => const true
    | const false => φ
    | _ => or φ ψ

private theorem eval_mkAndConst (φ ψ : DMFormula n) (x : BitString n) :
    (mkAndConst φ ψ).eval x = (φ.eval x && ψ.eval x) := by
  cases φ with
  | const b => cases b <;> simp [mkAndConst]
  | lit _ _ | and _ _ | or _ _ =>
    cases ψ with
    | const b₂ => cases b₂ <;> simp [mkAndConst]
    | lit _ _ | and _ _ | or _ _ => rfl

private theorem eval_mkOrConst (φ ψ : DMFormula n) (x : BitString n) :
    (mkOrConst φ ψ).eval x = (φ.eval x || ψ.eval x) := by
  cases φ with
  | const b => cases b <;> simp [mkOrConst]
  | lit _ _ | and _ _ | or _ _ =>
    cases ψ with
    | const b₂ => cases b₂ <;> simp [mkOrConst]
    | lit _ _ | and _ _ | or _ _ => rfl

private theorem leafSize_mkAndConst_le (φ ψ : DMFormula n) :
    (mkAndConst φ ψ).leafSize ≤ φ.leafSize + ψ.leafSize := by
  cases φ with
  | const b => cases b <;> simp [mkAndConst]
  | lit _ _ | and _ _ | or _ _ =>
    cases ψ with
    | const b₂ => cases b₂ <;> simp [mkAndConst]
    | lit _ _ | and _ _ | or _ _ => simp [mkAndConst]

private theorem leafSize_mkOrConst_le (φ ψ : DMFormula n) :
    (mkOrConst φ ψ).leafSize ≤ φ.leafSize + ψ.leafSize := by
  cases φ with
  | const b => cases b <;> simp [mkOrConst]
  | lit _ _ | and _ _ | or _ _ =>
    cases ψ with
    | const b₂ => cases b₂ <;> simp [mkOrConst]
    | lit _ _ | and _ _ | or _ _ => simp [mkOrConst]

private theorem IsConstOrNoConst.mkAndConst {φ ψ : DMFormula n}
    (hφ : φ.IsConstOrNoConst) (hψ : ψ.IsConstOrNoConst) :
    (DMFormula.mkAndConst φ ψ).IsConstOrNoConst := by
  rcases hφ with ⟨b, rfl⟩ | hφ
  · cases b
    · exact Or.inl ⟨false, rfl⟩
    · simpa [DMFormula.mkAndConst] using hψ
  · cases φ with
    | const _ => exact absurd hφ (by simp)
    | lit _ _ | and _ _ | or _ _ =>
      rcases hψ with ⟨c, rfl⟩ | hψ
      · cases c
        · exact Or.inl ⟨false, rfl⟩
        · exact Or.inr (by simp [DMFormula.mkAndConst, hφ])
      · cases ψ with
        | const _ => exact absurd hψ (by simp)
        | lit _ _ | and _ _ | or _ _ =>
          exact Or.inr (by simp [DMFormula.mkAndConst, hφ, hψ])

private theorem IsConstOrNoConst.mkOrConst {φ ψ : DMFormula n}
    (hφ : φ.IsConstOrNoConst) (hψ : ψ.IsConstOrNoConst) :
    (DMFormula.mkOrConst φ ψ).IsConstOrNoConst := by
  rcases hφ with ⟨b, rfl⟩ | hφ
  · cases b
    · simpa [DMFormula.mkOrConst] using hψ
    · exact Or.inl ⟨true, rfl⟩
  · cases φ with
    | const _ => exact absurd hφ (by simp)
    | lit _ _ | and _ _ | or _ _ =>
      rcases hψ with ⟨c, rfl⟩ | hψ
      · cases c
        · exact Or.inr (by simp [DMFormula.mkOrConst, hφ])
        · exact Or.inl ⟨true, rfl⟩
      · cases ψ with
        | const _ => exact absurd hψ (by simp)
        | lit _ _ | and _ _ | or _ _ =>
          exact Or.inr (by simp [DMFormula.mkOrConst, hφ, hψ])

/-- Convert a native `Formula Boolean.signature n` into an equivalent constant-propagated
`DMFormula n` without increasing `leafSize`. -/
private def ofFormulaAux : Formula signature n → Bool → DMFormula n
  | Formula.input i, neg => lit i neg
  | Formula.gate (.const c) _, neg => const (c ^^ neg)
  | Formula.gate .not args, neg => ofFormulaAux (args 0) (!neg)
  | Formula.gate .and args, false =>
    mkAndConst (ofFormulaAux (args 0) false) (ofFormulaAux (args 1) false)
  | Formula.gate .and args, true =>
    mkOrConst (ofFormulaAux (args 0) true) (ofFormulaAux (args 1) true)
  | Formula.gate .or args, false =>
    mkOrConst (ofFormulaAux (args 0) false) (ofFormulaAux (args 1) false)
  | Formula.gate .or args, true =>
    mkAndConst (ofFormulaAux (args 0) true) (ofFormulaAux (args 1) true)

/-- Convert a native `Formula Boolean.signature n` into a `DMFormula n`. -/
def ofFormula (F : Formula signature n) : DMFormula n :=
  ofFormulaAux F false

private theorem eval_ofFormulaAux (F : Formula signature n) (neg : Bool) (x : BitString n) :
    (ofFormulaAux F neg).eval x = (F.eval interpretation x ^^ neg) := by
  induction F generalizing neg with
  | input i => cases h : x i <;> cases neg <;> simp [ofFormulaAux, h]
  | gate op args ih =>
    cases op with
    | const c => cases c <;> cases neg <;> rfl
    | not =>
      simp only [ofFormulaAux, ih 0 (!neg), Formula.eval_gate]
      cases neg <;> simp [interpretation]
    | and =>
      cases neg
      · simp [ofFormulaAux, eval_mkAndConst, ih 0 false, ih 1 false, interpretation]
      · simp [ofFormulaAux, eval_mkOrConst, ih 0 true, ih 1 true, interpretation, Bool.not_and]
    | or =>
      cases neg
      · simp [ofFormulaAux, eval_mkOrConst, ih 0 false, ih 1 false, interpretation]
      · simp [ofFormulaAux, eval_mkAndConst, ih 0 true, ih 1 true, interpretation, Bool.not_or]

theorem eval_ofFormula (F : Formula signature n) (x : BitString n) :
    (ofFormula F).eval x = F.eval interpretation x := by
  simpa [ofFormula] using eval_ofFormulaAux F false x

private theorem leafSize_ofFormulaAux_le (F : Formula signature n) (neg : Bool) :
    (ofFormulaAux F neg).leafSize ≤ F.leafSize := by
  induction F generalizing neg with
  | input _ => simp [ofFormulaAux]
  | gate op args ih =>
    cases op with
    | const _ => simp [ofFormulaAux]
    | not =>
      simpa [ofFormulaAux, Formula.leafSize, Fin.sum_univ_one] using ih 0 (!neg)
    | and | or =>
      cases neg <;> simp only [ofFormulaAux, Formula.leafSize, Fin.sum_univ_two] <;>
        first
        | exact (leafSize_mkAndConst_le _ _).trans (Nat.add_le_add (ih 0 _) (ih 1 _))
        | exact (leafSize_mkOrConst_le _ _).trans (Nat.add_le_add (ih 0 _) (ih 1 _))

theorem leafSize_ofFormula_le (F : Formula signature n) :
    (ofFormula F).leafSize ≤ F.leafSize :=
  leafSize_ofFormulaAux_le F false

private theorem isConstOrNoConst_ofFormulaAux (F : Formula signature n) (neg : Bool) :
    (ofFormulaAux F neg).IsConstOrNoConst := by
  induction F generalizing neg with
  | input _ => exact Or.inr trivial
  | gate op _ ih =>
    cases op with
    | const c => exact Or.inl ⟨_, rfl⟩
    | not => exact ih 0 (!neg)
    | and =>
      cases neg with
      | false => exact (ih 0 false).mkAndConst (ih 1 false)
      | true => exact (ih 0 true).mkOrConst (ih 1 true)
    | or =>
      cases neg with
      | false => exact (ih 0 false).mkOrConst (ih 1 false)
      | true => exact (ih 0 true).mkAndConst (ih 1 true)

theorem isConstOrNoConst_ofFormula (F : Formula signature n) :
    (ofFormula F).IsConstOrNoConst :=
  isConstOrNoConst_ofFormulaAux F false

end DMFormula

/-! ### Compatibility and union of partial assignments -/

/-- Partial assignment fixing a single variable `i` to `b`. -/
@[expose] def single (i : Fin n) (b : Bool) : PartialAssignment (Fin n) :=
  update PartialAssignment.empty i (some b)

@[simp] theorem single_self (i : Fin n) (b : Bool) : single i b i = some b := by
  simp [single]

@[simp] theorem single_of_ne {i j : Fin n} (h : j ≠ i) (b : Bool) : single i b j = none := by
  simp [single, h]

/-- Two partial assignments are compatible if they never assign opposite constants to the same
variable [Hastad1998, Section 3]. -/
@[expose] def Compatible (ρ₁ ρ₂ : PartialAssignment (Fin n)) : Prop :=
  ∀ i b₁ b₂, ρ₁ i = some b₁ → ρ₂ i = some b₂ → b₁ = b₂

/-- Combined partial assignment `ρ₁ ∘ ρ₂` fixing every variable fixed by either `ρ₁` or `ρ₂`. -/
@[expose] def union (ρ₁ ρ₂ : PartialAssignment (Fin n)) : PartialAssignment (Fin n) :=
  fun i => (ρ₁ i).or (ρ₂ i)

@[simp] theorem union_apply (ρ₁ ρ₂ : PartialAssignment (Fin n)) (i : Fin n) :
    union ρ₁ ρ₂ i = (ρ₁ i).or (ρ₂ i) :=
  rfl

theorem Compatible.symm {ρ₁ ρ₂ : PartialAssignment (Fin n)} (h : Compatible ρ₁ ρ₂) :
    Compatible ρ₂ ρ₁ :=
  fun i b₂ b₁ h₂ h₁ => (h i b₁ b₂ h₁ h₂).symm

private theorem compatible_single_iff {i : Fin n} {b : Bool} {ρ : PartialAssignment (Fin n)} :
    Compatible (single i b) ρ ↔ ρ i ≠ some (!b) := by
  constructor
  · intro h hρ
    have := h i b (!b) (single_self i b) hρ
    cases b <;> cases this
  · intro hρ j b₁ b₂ hj₁ hj₂
    by_cases hji : j = i
    · subst hji; simp only [single_self, Option.some.injEq] at hj₁; subst hj₁
      cases b₂ <;> cases b <;> simp_all
    · simp [single, hji] at hj₁

theorem compatible_single_of_eq_none {i : Fin n} {b : Bool} {ρ : PartialAssignment (Fin n)}
    (h : ρ i = none) : Compatible (single i b) ρ :=
  compatible_single_iff.mpr (by simp [h])

private theorem compatible_single_of_eq_some {i : Fin n} {b : Bool} {ρ : PartialAssignment (Fin n)}
    (h : ρ i = some b) : Compatible (single i b) ρ :=
  compatible_single_iff.mpr (by cases b <;> simp [h])

theorem Compatible.union_comm {ρ₁ ρ₂ : PartialAssignment (Fin n)} (h : Compatible ρ₁ ρ₂) :
    union ρ₁ ρ₂ = union ρ₂ ρ₁ := by
  funext i
  simp only [union_apply]
  cases h₁ : ρ₁ i with
  | none => cases h₂ : ρ₂ i <;> rfl
  | some b₁ => cases h₂ : ρ₂ i with
    | none => rfl
    | some b₂ => simp [h i b₁ b₂ h₁ h₂]

private theorem union_assoc (ρ₁ ρ₂ ρ₃ : PartialAssignment (Fin n)) :
    union (union ρ₁ ρ₂) ρ₃ = union ρ₁ (union ρ₂ ρ₃) := by
  funext i
  simp only [union_apply]
  cases ρ₁ i <;> cases ρ₂ i <;> cases ρ₃ i <;> rfl

@[simp] private theorem union_self (ρ : PartialAssignment (Fin n)) : union ρ ρ = ρ := by
  funext i; simp only [union_apply]; cases ρ i <;> rfl

@[simp] private theorem empty_union (ρ : PartialAssignment (Fin n)) :
    union PartialAssignment.empty ρ = ρ :=
  rfl

@[simp] private theorem union_empty (ρ : PartialAssignment (Fin n)) :
    union ρ PartialAssignment.empty = ρ := by
  funext i; simp only [union_apply]; cases ρ i <;> rfl

private theorem union_single_of_eq_some {ρ : PartialAssignment (Fin n)} {i : Fin n} {b : Bool}
    (h : ρ i = some b) : union (single i b) ρ = ρ := by
  funext j
  simp only [union_apply]
  by_cases hji : j = i
  · subst hji; simp [h]
  · simp [single, hji]

theorem union_single_eq_update {ρ : PartialAssignment (Fin n)} {i : Fin n} {b : Bool}
    (h : ρ i = none) : union ρ (single i b) = update ρ i (some b) := by
  funext j
  simp only [union_apply]
  by_cases hji : j = i
  · subst hji; simp [h]
  · simp [single, hji]

private theorem Compatible.union_left {ρ₁ ρ₂ ρ₃ : PartialAssignment (Fin n)}
    (h₁₃ : Compatible ρ₁ ρ₃) (h₂₃ : Compatible ρ₂ ρ₃) : Compatible (union ρ₁ ρ₂) ρ₃ := by
  intro i b₁ b₃ h12 h3
  simp only [union_apply] at h12
  cases h1 : ρ₁ i with
  | none =>
    simp only [h1, Option.none_or] at h12
    exact h₂₃ i b₁ b₃ h12 h3
  | some c =>
    simp only [h1, Option.some_or, Option.some.injEq] at h12
    subst h12
    exact h₁₃ i c b₃ h1 h3

private theorem Compatible.union_right {ρ₁ ρ₂ ρ₃ : PartialAssignment (Fin n)}
    (h₁₂ : Compatible ρ₁ ρ₂) (h₁₃ : Compatible ρ₁ ρ₃) : Compatible ρ₁ (union ρ₂ ρ₃) :=
  (Compatible.union_left h₁₂.symm h₁₃.symm).symm

theorem Compatible.fill_union (ρ₁ ρ₂ : PartialAssignment (Fin n))
    (x : BitString n) :
    (union ρ₁ ρ₂).fill x = ρ₁.fill (ρ₂.fill x) := by
  funext i
  cases h1 : ρ₁ i with
  | none =>
    cases h2 : ρ₂ i with
    | none => simp [PartialAssignment.fill, h1, h2]
    | some b2 => simp [PartialAssignment.fill, h1, h2]
  | some b1 =>
    simp [PartialAssignment.fill, h1]

/-! ### Håstad's simplification with one-variable rules -/

private def wrapLit (isLeft : Bool) (i : Fin n) (neg : Bool) (ψ : DMFormula n) : DMFormula n :=
  match ψ with
  | .const false => .const false
  | .const true => .lit i neg
  | _ => if isLeft then .and (.lit i neg) ψ else .and ψ (.lit i neg)

private def combineOp (isOr : Bool)
    (rec_fn : PartialAssignment (Fin n) → (φ : DMFormula n) →
      { ψ : DMFormula n // ψ.leafSize ≤ φ.leafSize ∧ ψ.nodeSize ≤ φ.nodeSize })
    (ψ₁ ψ₂ : DMFormula n) : DMFormula n :=
  let mk (a b : DMFormula n) := if isOr then .or a b else .and a b
  let pol (neg : Bool) := if isOr then neg else !neg
  match ψ₁ with
  | .const b => if b == isOr then DMFormula.const isOr else ψ₂
  | .lit i neg =>
    match ψ₂ with
    | .const b => if b == isOr then DMFormula.const isOr else .lit i neg
    | _ =>
      match (rec_fn (single i (pol neg)) ψ₂).val with
      | .const b => if b == isOr then DMFormula.const isOr else .lit i neg
      | ψ₂' => mk (.lit i neg) ψ₂'
  | _ =>
    match ψ₂ with
    | .const b => if b == isOr then DMFormula.const isOr else ψ₁
    | .lit j neg =>
      match (rec_fn (single j (pol neg)) ψ₁).val with
      | .const b => if b == isOr then DMFormula.const isOr else .lit j neg
      | ψ₁' => mk ψ₁' (.lit j neg)
    | _ => mk ψ₁ ψ₂

private theorem combineOp_rec_bounds (isOr isLeft : Bool)
    (rec_fn : PartialAssignment (Fin n) → (φ : DMFormula n) →
      { ψ : DMFormula n // ψ.leafSize ≤ φ.leafSize ∧ ψ.nodeSize ≤ φ.nodeSize })
    (σ : PartialAssignment (Fin n)) (θ c : DMFormula n)
    (hcL : c.leafSize = 1) (hcN : c.nodeSize = 1) :
    let m := match (rec_fn σ θ).val with
      | .const b => if b == isOr then DMFormula.const isOr else c
      | ψ' => if isLeft then (if isOr then .or c ψ' else .and c ψ')
              else (if isOr then .or ψ' c else .and ψ' c)
    m.leafSize ≤ 1 + θ.leafSize ∧ m.nodeSize ≤ 2 + θ.nodeSize := by
  dsimp only
  rcases rec_fn σ θ with ⟨v, hv₁, hv₂⟩
  have hθ := θ.one_le_nodeSize
  cases v with
  | const b => cases b <;> cases isOr <;> simp [hcL, hcN] <;> omega
  | lit _ _ | and _ _ | or _ _ =>
    cases isLeft <;> cases isOr <;> simp [hcL, hcN] at hv₁ hv₂ ⊢ <;> omega

private theorem combineOp_bounds (isOr : Bool)
    (rec_fn : PartialAssignment (Fin n) → (φ : DMFormula n) →
      { ψ : DMFormula n // ψ.leafSize ≤ φ.leafSize ∧ ψ.nodeSize ≤ φ.nodeSize })
    (ψ₁ ψ₂ : DMFormula n) :
    (combineOp isOr rec_fn ψ₁ ψ₂).leafSize ≤ ψ₁.leafSize + ψ₂.leafSize ∧
      (combineOp isOr rec_fn ψ₁ ψ₂).nodeSize ≤ 1 + ψ₁.nodeSize + ψ₂.nodeSize := by
  have hnw : 1 ≤ ψ₁.nodeSize := ψ₁.one_le_nodeSize
  have hnw2 : 1 ≤ ψ₂.nodeSize := ψ₂.one_le_nodeSize
  have hstep : ∀ {θ : DMFormula n} {j neg₂},
      (match (rec_fn (single j (if isOr then neg₂ else !neg₂)) θ).val with
        | .const b => if b == isOr then DMFormula.const isOr else .lit j neg₂
        | ψ₁' => if isOr then .or ψ₁' (.lit j neg₂) else .and ψ₁' (.lit j neg₂)).leafSize ≤
        θ.leafSize + 1 ∧
      (match (rec_fn (single j (if isOr then neg₂ else !neg₂)) θ).val with
        | .const b => if b == isOr then DMFormula.const isOr else .lit j neg₂
        | ψ₁' => if isOr then .or ψ₁' (.lit j neg₂) else .and ψ₁' (.lit j neg₂)).nodeSize ≤
        1 + θ.nodeSize + 1 := fun {θ} {j} {neg₂} => by
    have h := combineOp_rec_bounds isOr false rec_fn
      (single j (if isOr then neg₂ else !neg₂)) θ (.lit j neg₂) rfl rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    omega
  cases ψ₁ with
  | const b₁ => cases b₁ <;> cases isOr <;> simp [combineOp] <;> omega
  | lit i neg₁ => cases hψ₂ : ψ₂ with
    | const b₂ => cases b₂ <;> cases isOr <;> simp [combineOp]
    | lit _ _ | and _ _ | or _ _ =>
      have h := combineOp_rec_bounds isOr true rec_fn (single i (if isOr then neg₁ else !neg₁))
        ψ₂ (.lit i neg₁) rfl rfl
      rw [hψ₂] at h
      simpa [combineOp, Nat.add_comm] using h
  | and _ _ | or _ _ => cases ψ₂ with
    | const b₂ => cases b₂ <;> cases isOr <;> simp [combineOp] <;> omega
    | lit _ _ => exact hstep
    | and _ _ | or _ _ => cases isOr <;> simp [combineOp]

/-- Håstad's restriction-simplification returning the simplified formula bundled with its size
bounds so well-founded recursion on `leafSize + nodeSize` is unconditional. -/
private def simplifyRestrictAux (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
    { ψ : DMFormula n // ψ.leafSize ≤ φ.leafSize ∧ ψ.nodeSize ≤ φ.nodeSize } :=
  match φ with
  | .const b => ⟨.const b, by simp⟩
  | .lit i neg =>
    match ρ i with
    | none => ⟨.lit i neg, by simp⟩
    | some b => ⟨.const (b != neg), by simp⟩
  | .and φ₁ φ₂ =>
    let r₁ := simplifyRestrictAux ρ φ₁
    let r₂ := simplifyRestrictAux ρ φ₂
    let recFn (σ : PartialAssignment (Fin n)) (θ : DMFormula n) :
        { ψ : DMFormula n // ψ.leafSize ≤ θ.leafSize ∧ ψ.nodeSize ≤ θ.nodeSize } :=
      if hlt :
          θ.leafSize + θ.nodeSize < φ₁.leafSize + φ₂.leafSize + (1 + φ₁.nodeSize + φ₂.nodeSize)
      then simplifyRestrictAux σ θ
      else ⟨θ, le_rfl, le_rfl⟩
    ⟨combineOp false recFn r₁.val r₂.val,
      (combineOp_bounds false recFn r₁.val r₂.val).1.trans
        (Nat.add_le_add r₁.property.1 r₂.property.1),
      (combineOp_bounds false recFn r₁.val r₂.val).2.trans
        (by simpa [DMFormula.nodeSize_and] using
          Nat.add_le_add (Nat.add_le_add_left r₁.property.2 1) r₂.property.2)⟩
  | .or φ₁ φ₂ =>
    let r₁ := simplifyRestrictAux ρ φ₁
    let r₂ := simplifyRestrictAux ρ φ₂
    let recFn (σ : PartialAssignment (Fin n)) (θ : DMFormula n) :
        { ψ : DMFormula n // ψ.leafSize ≤ θ.leafSize ∧ ψ.nodeSize ≤ θ.nodeSize } :=
      if hlt :
          θ.leafSize + θ.nodeSize < φ₁.leafSize + φ₂.leafSize + (1 + φ₁.nodeSize + φ₂.nodeSize)
      then simplifyRestrictAux σ θ
      else ⟨θ, le_rfl, le_rfl⟩
    ⟨combineOp true recFn r₁.val r₂.val,
      (combineOp_bounds true recFn r₁.val r₂.val).1.trans
        (Nat.add_le_add r₁.property.1 r₂.property.1),
      (combineOp_bounds true recFn r₁.val r₂.val).2.trans
        (by simpa [DMFormula.nodeSize_or] using
          Nat.add_le_add (Nat.add_le_add_left r₁.property.2 1) r₂.property.2)⟩
termination_by φ.leafSize + φ.nodeSize
decreasing_by
  all_goals
    simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and,
      DMFormula.leafSize_or, DMFormula.nodeSize_or]
  · have := φ₂.one_le_nodeSize; omega
  · have := φ₁.one_le_nodeSize; omega
  · exact hlt
  · have := φ₂.one_le_nodeSize; omega
  · have := φ₁.one_le_nodeSize; omega
  · exact hlt

/-- Håstad's restriction and bottom-up simplification with one-variable rules (`φ ⌈ ρ`). -/
def simplifyRestrict (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) : DMFormula n :=
  (simplifyRestrictAux ρ φ).val

theorem leafSize_simplifyRestrict_le (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
    (simplifyRestrict ρ φ).leafSize ≤ φ.leafSize :=
  (simplifyRestrictAux ρ φ).property.1

private theorem nodeSize_simplifyRestrict_le (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
    (simplifyRestrict ρ φ).nodeSize ≤ φ.nodeSize :=
  (simplifyRestrictAux ρ φ).property.2

@[simp] theorem simplifyRestrict_const (ρ : PartialAssignment (Fin n)) (b : Bool) :
    simplifyRestrict ρ (.const b) = .const b := by
  simp [simplifyRestrict, simplifyRestrictAux]

@[simp] theorem simplifyRestrict_lit (ρ : PartialAssignment (Fin n)) (i : Fin n) (neg : Bool) :
    simplifyRestrict ρ (.lit i neg) =
      match ρ i with
      | none => .lit i neg
      | some b => .const (b != neg) := by
  unfold simplifyRestrict
  rw [simplifyRestrictAux]
  cases ρ i <;> rfl

private theorem recFn_eq_of_lt {N : ℕ} (σ : PartialAssignment (Fin n)) (θ : DMFormula n)
    (hlt : θ.leafSize + θ.nodeSize < N) :
    (if _h : θ.leafSize + θ.nodeSize < N
      then simplifyRestrictAux σ θ else ⟨θ, le_rfl, le_rfl⟩).val = simplifyRestrict σ θ := by
  split_ifs; rfl

private theorem simplifyRestrict_op_eq (isOr : Bool) (ρ : PartialAssignment (Fin n))
    (φ₁ φ₂ : DMFormula n) :
    simplifyRestrict ρ (if isOr then .or φ₁ φ₂ else .and φ₁ φ₂) =
      combineOp isOr
        (fun σ θ => ⟨simplifyRestrict σ θ, leafSize_simplifyRestrict_le σ θ,
          nodeSize_simplifyRestrict_le σ θ⟩)
        (simplifyRestrict ρ φ₁) (simplifyRestrict ρ φ₂) := by
  set r₁ := simplifyRestrictAux ρ φ₁
  set r₂ := simplifyRestrictAux ρ φ₂
  have h₁ := r₁.property; have h₂ := r₂.property
  have hn₁ := φ₁.one_le_nodeSize; have hn₂ := φ₂.one_le_nodeSize
  have hlt₁ : r₁.val.leafSize + r₁.val.nodeSize <
      φ₁.leafSize + φ₂.leafSize + (1 + φ₁.nodeSize + φ₂.nodeSize) := by omega
  have hlt₂ : r₂.val.leafSize + r₂.val.nodeSize <
      φ₁.leafSize + φ₂.leafSize + (1 + φ₁.nodeSize + φ₂.nodeSize) := by omega
  have hstep :
      (if isOr then simplifyRestrict ρ (.or φ₁ φ₂) else simplifyRestrict ρ (.and φ₁ φ₂)) =
        combineOp isOr
          (fun σ θ => if hlt : θ.leafSize + θ.nodeSize <
              φ₁.leafSize + φ₂.leafSize + (1 + φ₁.nodeSize + φ₂.nodeSize)
            then simplifyRestrictAux σ θ else ⟨θ, le_rfl, le_rfl⟩)
          r₁.val r₂.val := by
    cases isOr
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold simplifyRestrict; rw [simplifyRestrictAux]
    · simp only [↓reduceIte]; unfold simplifyRestrict; rw [simplifyRestrictAux]
  have hgoal : simplifyRestrict ρ (if isOr then .or φ₁ φ₂ else .and φ₁ φ₂) =
      if isOr then simplifyRestrict ρ (.or φ₁ φ₂) else simplifyRestrict ρ (.and φ₁ φ₂) := by
    cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hgoal, hstep]
  change combineOp isOr _ r₁.val r₂.val = combineOp isOr _ r₁.val r₂.val
  cases hr₁ : r₁.val with
  | const b₁ => rfl
  | lit i neg₁ => cases hr₂ : r₂.val with
    | const b₂ => rfl
    | lit _ _ | and _ _ | or _ _ =>
      dsimp only [combineOp]
      rw [recFn_eq_of_lt _ _ (hr₂ ▸ hlt₂)]
  | and _ _ | or _ _ => cases hr₂ : r₂.val with
    | const b₂ => rfl
    | lit j neg₂ =>
      dsimp only [combineOp]
      rw [recFn_eq_of_lt _ _ (hr₁ ▸ hlt₁)]
    | and _ _ | or _ _ => rfl

theorem simplifyRestrict_and (ρ : PartialAssignment (Fin n)) (φ₁ φ₂ : DMFormula n) :
    simplifyRestrict ρ (.and φ₁ φ₂) =
      match simplifyRestrict ρ φ₁ with
      | .const false => .const false
      | .const true => simplifyRestrict ρ φ₂
      | .lit i neg =>
        match simplifyRestrict ρ φ₂ with
        | .const false => .const false
        | .const true => .lit i neg
        | ψ₂ =>
          match simplifyRestrict (single i (!neg)) ψ₂ with
          | .const false => .const false
          | .const true => .lit i neg
          | ψ₂' => .and (.lit i neg) ψ₂'
      | ψ₁ =>
        match simplifyRestrict ρ φ₂ with
        | .const false => .const false
        | .const true => ψ₁
        | .lit j neg =>
          match simplifyRestrict (single j (!neg)) ψ₁ with
          | .const false => .const false
          | .const true => .lit j neg
          | ψ₁' => .and ψ₁' (.lit j neg)
        | ψ₂ => .and ψ₁ ψ₂ := by
  have h := simplifyRestrict_op_eq false ρ φ₁ φ₂
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [h]
  cases simplifyRestrict ρ φ₁ with
  | const b₁ => cases b₁ <;> rfl
  | lit i neg₁ => cases simplifyRestrict ρ φ₂ with
    | const b₂ => cases b₂ <;> rfl
    | lit _ _ | and _ _ | or _ _ =>
      simp only [combineOp, Bool.false_eq_true, ↓reduceIte]
      cases simplifyRestrict (single i (!neg₁)) _ with
      | const c => cases c <;> rfl
      | lit _ _ | and _ _ | or _ _ => rfl
  | and _ _ | or _ _ => cases simplifyRestrict ρ φ₂ with
    | const b₂ => cases b₂ <;> rfl
    | lit j neg₂ =>
      simp only [combineOp, Bool.false_eq_true, ↓reduceIte]
      cases simplifyRestrict (single j (!neg₂)) _ with
      | const c => cases c <;> rfl
      | lit _ _ | and _ _ | or _ _ => rfl
    | and _ _ | or _ _ => rfl

private theorem simplifyRestrict_or (ρ : PartialAssignment (Fin n)) (φ₁ φ₂ : DMFormula n) :
    simplifyRestrict ρ (.or φ₁ φ₂) =
      match simplifyRestrict ρ φ₁ with
      | .const true => .const true
      | .const false => simplifyRestrict ρ φ₂
      | .lit i neg =>
        match simplifyRestrict ρ φ₂ with
        | .const true => .const true
        | .const false => .lit i neg
        | ψ₂ =>
          match simplifyRestrict (single i neg) ψ₂ with
          | .const true => .const true
          | .const false => .lit i neg
          | ψ₂' => .or (.lit i neg) ψ₂'
      | ψ₁ =>
        match simplifyRestrict ρ φ₂ with
        | .const true => .const true
        | .const false => ψ₁
        | .lit j neg =>
          match simplifyRestrict (single j neg) ψ₁ with
          | .const true => .const true
          | .const false => .lit j neg
          | ψ₁' => .or ψ₁' (.lit j neg)
        | ψ₂ => .or ψ₁ ψ₂ := by
  have h := simplifyRestrict_op_eq true ρ φ₁ φ₂
  simp only [↓reduceIte] at h
  rw [h]
  cases simplifyRestrict ρ φ₁ with
  | const b₁ => cases b₁ <;> rfl
  | lit i neg₁ => cases simplifyRestrict ρ φ₂ with
    | const b₂ => cases b₂ <;> rfl
    | lit _ _ | and _ _ | or _ _ =>
      simp only [combineOp, ↓reduceIte]
      cases simplifyRestrict (single i neg₁) _ with
      | const c => cases c <;> rfl
      | lit _ _ | and _ _ | or _ _ => rfl
  | and _ _ | or _ _ => cases simplifyRestrict ρ φ₂ with
    | const b₂ => cases b₂ <;> rfl
    | lit j neg₂ =>
      simp only [combineOp, ↓reduceIte]
      cases simplifyRestrict (single j neg₂) _ with
      | const c => cases c <;> rfl
      | lit _ _ | and _ _ | or _ _ => rfl
    | and _ _ | or _ _ => rfl

theorem simplifyRestrict_and_of_right_eq_false {ρ : PartialAssignment (Fin n)}
    {φ₁ φ₂ : DMFormula n} (h2 : simplifyRestrict ρ φ₂ = .const false) :
    simplifyRestrict ρ (.and φ₁ φ₂) = .const false := by
  rw [simplifyRestrict_and, h2]
  cases simplifyRestrict ρ φ₁ with
  | const b => cases b <;> rfl
  | lit _ _ | and _ _ | or _ _ => rfl

theorem simplifyRestrict_and_of_right_eq_true {ρ : PartialAssignment (Fin n)}
    {φ₁ φ₂ : DMFormula n} (h2 : simplifyRestrict ρ φ₂ = .const true) :
    simplifyRestrict ρ (.and φ₁ φ₂) = simplifyRestrict ρ φ₁ := by
  rw [simplifyRestrict_and, h2]
  cases simplifyRestrict ρ φ₁ with
  | const b => cases b <;> rfl
  | lit _ _ | and _ _ | or _ _ => rfl

theorem simplifyRestrict_and_lit_nonconst {ρ : PartialAssignment (Fin n)} {φ₁ φ₂ : DMFormula n}
    {i : Fin n} {neg : Bool} (h1 : simplifyRestrict ρ φ₁ = .lit i neg)
    (hne : ∀ b, simplifyRestrict ρ φ₂ ≠ .const b) :
    simplifyRestrict ρ (.and φ₁ φ₂) =
      match simplifyRestrict (single i (!neg)) (simplifyRestrict ρ φ₂) with
      | .const false => .const false
      | .const true => .lit i neg
      | ψ₂' => .and (.lit i neg) ψ₂' := by
  rw [simplifyRestrict_and, h1]
  cases h2 : simplifyRestrict ρ φ₂ with
  | const b => exact absurd h2 (hne b)
  | lit _ _ | and _ _ | or _ _ => rfl

theorem simplifyRestrict_and_nonconst_lit {ρ : PartialAssignment (Fin n)} {φ₁ φ₂ : DMFormula n}
    {j : Fin n} {neg : Bool} (hne : ∀ b, simplifyRestrict ρ φ₁ ≠ .const b)
    (hnl : ∀ i neg₁, simplifyRestrict ρ φ₁ ≠ .lit i neg₁)
    (h2 : simplifyRestrict ρ φ₂ = .lit j neg) :
    simplifyRestrict ρ (.and φ₁ φ₂) =
      match simplifyRestrict (single j (!neg)) (simplifyRestrict ρ φ₁) with
      | .const false => .const false
      | .const true => .lit j neg
      | ψ₁' => .and ψ₁' (.lit j neg) := by
  rw [simplifyRestrict_and, h2]
  cases h1 : simplifyRestrict ρ φ₁ with
  | const b => exact absurd h1 (hne b)
  | lit i neg₁ => exact absurd h1 (hnl i neg₁)
  | and _ _ | or _ _ => rfl

private theorem simplifyRestrict_and_wrapLit {isLeft : Bool} {ρ : PartialAssignment (Fin n)}
    {φ₁ φ₂ : DMFormula n} {i : Fin n} {neg : Bool}
    (hside : if isLeft then simplifyRestrict ρ φ₁ = .lit i neg ∧
        ∀ b, simplifyRestrict ρ φ₂ ≠ .const b
      else (∀ b, simplifyRestrict ρ φ₁ ≠ .const b) ∧
        (∀ k n₁, simplifyRestrict ρ φ₁ ≠ .lit k n₁) ∧ simplifyRestrict ρ φ₂ = .lit i neg) :
    simplifyRestrict ρ (.and φ₁ φ₂) =
      wrapLit isLeft i neg (simplifyRestrict (single i (!neg))
        (if isLeft then simplifyRestrict ρ φ₂ else simplifyRestrict ρ φ₁)) := by
  cases isLeft
  · simp only [Bool.false_eq_true, ↓reduceIte] at hside ⊢
    obtain ⟨hc, hl, h2⟩ := hside
    rw [simplifyRestrict_and_nonconst_lit hc hl h2]
    cases simplifyRestrict (single i (!neg)) (simplifyRestrict ρ φ₁) with
    | const b => cases b <;> rfl
    | lit _ _ | and _ _ | or _ _ => rfl
  · simp only [↓reduceIte] at hside ⊢
    obtain ⟨h1, hc⟩ := hside
    rw [simplifyRestrict_and_lit_nonconst h1 hc]
    cases simplifyRestrict (single i (!neg)) (simplifyRestrict ρ φ₂) with
    | const b => cases b <;> rfl
    | lit _ _ | and _ _ | or _ _ => rfl

private theorem simplifyRestrict_and_lit_nonconst_wrap {ρ : PartialAssignment (Fin n)}
    {φ₁ φ₂ : DMFormula n} {i : Fin n} {neg : Bool}
    (h1 : simplifyRestrict ρ φ₁ = .lit i neg) (hne : ∀ b, simplifyRestrict ρ φ₂ ≠ .const b) :
    simplifyRestrict ρ (.and φ₁ φ₂) =
      wrapLit true i neg (simplifyRestrict (single i (!neg)) (simplifyRestrict ρ φ₂)) :=
  simplifyRestrict_and_wrapLit (isLeft := true) (by simp only [↓reduceIte]; exact ⟨h1, hne⟩)

private theorem simplifyRestrict_and_nonconst_lit_wrap {ρ : PartialAssignment (Fin n)}
    {φ₁ φ₂ : DMFormula n} {j : Fin n} {neg : Bool}
    (hne : ∀ b, simplifyRestrict ρ φ₁ ≠ .const b)
    (hnl : ∀ i neg₁, simplifyRestrict ρ φ₁ ≠ .lit i neg₁)
    (h2 : simplifyRestrict ρ φ₂ = .lit j neg) :
    simplifyRestrict ρ (.and φ₁ φ₂) =
      wrapLit false j neg (simplifyRestrict (single j (!neg)) (simplifyRestrict ρ φ₁)) :=
  simplifyRestrict_and_wrapLit (isLeft := false)
    (by simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hne, hnl, h2⟩)

private theorem rank_left_lt_and (φ₁ φ₂ : DMFormula n) :
    φ₁.rank < (DMFormula.and φ₁ φ₂).rank :=
  DMFormula.rank_lt_of_size_lt (by
    have := φ₂.one_le_nodeSize
    simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)

private theorem rank_right_lt_and (φ₁ φ₂ : DMFormula n) :
    φ₂.rank < (DMFormula.and φ₁ φ₂).rank :=
  DMFormula.rank_lt_of_size_lt (by
    have := φ₁.one_le_nodeSize
    simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)

private theorem rank_simplifyRestrict_left_lt_and (ρ : PartialAssignment (Fin n))
    (φ₁ φ₂ : DMFormula n) :
    (simplifyRestrict ρ φ₁).rank < (DMFormula.and φ₁ φ₂).rank :=
  DMFormula.rank_lt_of_size_lt (by
    have := leafSize_simplifyRestrict_le ρ φ₁
    have := nodeSize_simplifyRestrict_le ρ φ₁
    have := φ₂.one_le_nodeSize
    simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)

private theorem rank_simplifyRestrict_right_lt_and (ρ : PartialAssignment (Fin n))
    (φ₁ φ₂ : DMFormula n) :
    (simplifyRestrict ρ φ₂).rank < (DMFormula.and φ₁ φ₂).rank :=
  DMFormula.rank_lt_of_size_lt (by
    have := leafSize_simplifyRestrict_le ρ φ₂
    have := nodeSize_simplifyRestrict_le ρ φ₂
    have := φ₁.one_le_nodeSize
    simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)

@[simp] theorem simplifyRestrict_dual (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
    simplifyRestrict ρ φ.dual = (simplifyRestrict ρ φ).dual := by
  induction hN : φ.rank using Nat.strong_induction_on generalizing ρ φ with
  | _ N ih =>
    subst hN
    cases φ with
    | const b => simp
    | lit i neg =>
      cases hρ : ρ i with
      | none => simp [hρ]
      | some b => cases b <;> cases neg <;> simp [hρ]
    | or φ₁ φ₂ =>
      have h := ih _ (DMFormula.rank_and_dual_lt_or φ₁ φ₂) ρ (.and φ₁.dual φ₂.dual) rfl
      rw [DMFormula.dual_or]
      simpa using (congrArg DMFormula.dual h).symm
    | and φ₁ φ₂ =>
      have ih₁ := ih _ (rank_left_lt_and φ₁ φ₂) ρ φ₁ rfl
      have ih₂ := ih _ (rank_right_lt_and φ₁ φ₂) ρ φ₂ rfl
      rw [DMFormula.dual_and, simplifyRestrict_or, simplifyRestrict_and, ih₁, ih₂]
      cases h1 : simplifyRestrict ρ φ₁ with
      | const b₁ => cases b₁ <;> simp
      | lit i neg₁ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => cases b₂ <;> simp
        | lit _ _ | and _ _ | or _ _ =>
          have ih2' := ih _ (rank_simplifyRestrict_right_lt_and ρ φ₁ φ₂)
            (single i (!neg₁)) (simplifyRestrict ρ φ₂) rfl
          rw [h2] at ih2'
          simp only [DMFormula.dual_lit, DMFormula.dual_and, DMFormula.dual_or] at ih2' ⊢
          rw [ih2', ← h2]
          cases simplifyRestrict (single i (!neg₁)) (simplifyRestrict ρ φ₂) with
          | const c => cases c <;> simp
          | lit _ _ | and _ _ | or _ _ => simp
      | and _ _ | or _ _ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => cases b₂ <;> simp
        | lit j neg₂ =>
          have ih1' := ih _ (rank_simplifyRestrict_left_lt_and ρ φ₁ φ₂)
            (single j (!neg₂)) (simplifyRestrict ρ φ₁) rfl
          rw [h1] at ih1'
          simp only [DMFormula.dual_lit, DMFormula.dual_and, DMFormula.dual_or] at ih1' ⊢
          rw [ih1', ← h1]
          cases simplifyRestrict (single j (!neg₂)) (simplifyRestrict ρ φ₁) with
          | const c => cases c <;> simp
          | lit _ _ | and _ _ | or _ _ => simp
        | and _ _ | or _ _ => simp

private theorem simplifyRestrict_or_eq_dual (ρ : PartialAssignment (Fin n)) (φ₁ φ₂ : DMFormula n) :
    simplifyRestrict ρ (.or φ₁ φ₂) = (simplifyRestrict ρ (.and φ₁.dual φ₂.dual)).dual := by
  have h := simplifyRestrict_dual ρ (.or φ₁ φ₂)
  simpa [DMFormula.dual_or, DMFormula.dual_dual] using (congrArg DMFormula.dual h).symm

private theorem isConstOrNoConst_wrapLit (isLeft : Bool) (i : Fin n) (neg : Bool)
    {ψ : DMFormula n} (hψ : ψ.IsConstOrNoConst) :
    (wrapLit isLeft i neg ψ).IsConstOrNoConst := by
  cases h : ψ with
  | const b => cases b <;> [exact Or.inl ⟨false, rfl⟩; exact Or.inr trivial]
  | lit _ _ | and _ _ | or _ _ =>
    have hnc := (h ▸ hψ).noConst_of_ne_const (fun b hb => by cases hb)
    cases isLeft <;> exact Or.inr ⟨by simp [hnc], by simp [hnc]⟩

theorem isConstOrNoConst_simplifyRestrict (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
    (simplifyRestrict ρ φ).IsConstOrNoConst := by
  induction hN : φ.rank using Nat.strong_induction_on generalizing ρ φ with
  | _ N ih =>
    subst hN
    cases φ with
    | const b => exact Or.inl ⟨b, by simp⟩
    | lit i neg => cases hρ : ρ i <;> simp [DMFormula.IsConstOrNoConst, hρ]
    | or φ₁ φ₂ =>
      rw [simplifyRestrict_or_eq_dual]
      rcases ih _ (DMFormula.rank_and_dual_lt_or φ₁ φ₂) ρ (.and φ₁.dual φ₂.dual) rfl with
        ⟨b, hb⟩ | hnc
      · rw [hb]; exact Or.inl ⟨!b, rfl⟩
      · exact Or.inr (DMFormula.noConst_dual.mpr hnc)
    | and φ₁ φ₂ =>
      have hψ₁ := ih _ (rank_left_lt_and φ₁ φ₂) ρ φ₁ rfl
      have hψ₂ := ih _ (rank_right_lt_and φ₁ φ₂) ρ φ₂ rfl
      cases h1 : simplifyRestrict ρ φ₁ with
      | const b₁ =>
        rw [simplifyRestrict_and, h1]
        cases b₁ <;> [exact Or.inl ⟨false, rfl⟩; simpa [h1] using hψ₂]
      | lit i neg₁ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ =>
          rw [simplifyRestrict_and, h1, h2]
          cases b₂ <;> [exact Or.inl ⟨false, rfl⟩; exact Or.inr trivial]
        | lit _ _ | and _ _ | or _ _ =>
          rw [simplifyRestrict_and_lit_nonconst_wrap h1 (fun _ hb => by cases (h2.symm.trans hb))]
          exact isConstOrNoConst_wrapLit true i neg₁
            (ih _ (rank_simplifyRestrict_right_lt_and ρ φ₁ φ₂) (single i (!neg₁)) _ rfl)
      | and _ _ | or _ _ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ =>
          rw [simplifyRestrict_and, h1, h2]
          cases b₂ <;> [exact Or.inl ⟨false, rfl⟩; exact by dsimp only; exact h1 ▸ hψ₁]
        | lit j neg₂ =>
          rw [simplifyRestrict_and_nonconst_lit_wrap
            (fun _ hb => by cases (h1.symm.trans hb))
            (fun _ _ hb => by cases (h1.symm.trans hb)) h2]
          exact isConstOrNoConst_wrapLit false j neg₂
            (ih _ (rank_simplifyRestrict_left_lt_and ρ φ₁ φ₂) (single j (!neg₂)) _ rfl)
        | and _ _ | or _ _ =>
          rw [simplifyRestrict_and, h1, h2]; rw [h1] at hψ₁; rw [h2] at hψ₂
          exact Or.inr ⟨hψ₁.noConst_of_ne_const (fun _ hb => by cases hb),
            hψ₂.noConst_of_ne_const (fun _ hb => by cases hb)⟩

private theorem eval_wrapLit (isLeft : Bool) (i : Fin n) (neg : Bool) (ψ ψ' : DMFormula n)
    (x : BitString n) (hupd : ψ'.eval x = ψ.eval (update x i (!neg))) :
    (wrapLit isLeft i neg ψ').eval x =
      if isLeft then (x i != neg) && ψ.eval x else ψ.eval x && (x i != neg) := by
  by_cases hxi : x i = !neg
  · have hup : update x i (!neg) = x := by funext k; by_cases hk : k = i <;> simp [hk, hxi]
    rw [hup] at hupd
    have hlit : (x i != neg) = true := by cases neg <;> simp_all
    cases ψ' with
    | const c => cases c <;> cases isLeft <;> simp [wrapLit, ← hupd, hlit]
    | lit _ _ | and _ _ | or _ _ => cases isLeft <;> simp [wrapLit, ← hupd, hlit]
  · have hlit : (x i != neg) = false := by cases neg <;> cases hx : x i <;> simp_all
    cases ψ' with
    | const c => cases c <;> cases isLeft <;> simp [wrapLit, hlit]
    | lit _ _ | and _ _ | or _ _ => cases isLeft <;> simp [wrapLit, hlit]

/-- Semantically, `simplifyRestrict ρ φ` evaluates to `φ.eval (ρ.fill x)`. -/
theorem eval_simplifyRestrict (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) (x : BitString n) :
    (simplifyRestrict ρ φ).eval x = φ.eval (ρ.fill x) := by
  induction hN : φ.rank using Nat.strong_induction_on generalizing ρ φ with
  | _ N ih =>
    subst hN
    cases φ with
    | const b => simp
    | lit i neg =>
      cases hρ : ρ i <;>
        simp [hρ, PartialAssignment.fill_of_eq_none, PartialAssignment.fill_of_eq_some]
    | or φ₁ φ₂ =>
      rw [simplifyRestrict_or_eq_dual, DMFormula.eval_dual]
      simp [ih _ (DMFormula.rank_and_dual_lt_or φ₁ φ₂) ρ (.and φ₁.dual φ₂.dual) rfl, Bool.not_and]
    | and φ₁ φ₂ =>
      have ih₁ := ih _ (rank_left_lt_and φ₁ φ₂) ρ φ₁ rfl
      have ih₂ := ih _ (rank_right_lt_and φ₁ φ₂) ρ φ₂ rfl
      rw [DMFormula.eval_and, ← ih₁, ← ih₂]
      cases h1 : simplifyRestrict ρ φ₁ with
      | const b₁ => rw [simplifyRestrict_and, h1]; cases b₁ <;> simp
      | lit i neg₁ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => rw [simplifyRestrict_and, h1, h2]; cases b₂ <;> simp
        | lit _ _ | and _ _ | or _ _ =>
          have ih2' := ih _ (rank_simplifyRestrict_right_lt_and ρ φ₁ φ₂)
            (single i (!neg₁)) (simplifyRestrict ρ φ₂) rfl
          rw [show (single i (!neg₁)).fill x = update x i (!neg₁)
            from PartialAssignment.fill_update_empty _ _ _] at ih2'
          rw [simplifyRestrict_and_lit_nonconst_wrap h1 (fun _ hb => by cases (h2.symm.trans hb))]
          simpa [h2] using eval_wrapLit true i neg₁ _ _ x ih2'
      | and _ _ | or _ _ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => rw [simplifyRestrict_and, h1, h2]; cases b₂ <;> simp
        | lit j neg₂ =>
          have ih1' := ih _ (rank_simplifyRestrict_left_lt_and ρ φ₁ φ₂)
            (single j (!neg₂)) (simplifyRestrict ρ φ₁) rfl
          rw [show (single j (!neg₂)).fill x = update x j (!neg₂)
            from PartialAssignment.fill_update_empty _ _ _] at ih1'
          rw [simplifyRestrict_and_nonconst_lit_wrap
            (fun _ hb => by cases (h1.symm.trans hb))
            (fun _ _ hb => by cases (h1.symm.trans hb)) h2]
          simpa [h1] using eval_wrapLit false j neg₂ _ _ x ih1'
        | and _ _ | or _ _ => rw [simplifyRestrict_and, h1, h2]; rfl

private theorem vars_wrapLit_subset (isLeft : Bool) (i : Fin n) (neg : Bool)
    {ψ' : DMFormula n} {V : Finset (Fin n)} (hsub : ψ'.vars ⊆ V) (hi : i ∈ V) :
    (wrapLit isLeft i neg ψ').vars ⊆ V := by
  cases ψ' with
  | const b => cases b <;> simp [wrapLit, hi]
  | lit _ _ | and _ _ | or _ _ =>
    cases isLeft <;> simp_all [wrapLit, Finset.union_subset_iff, Finset.insert_subset_iff]

theorem vars_simplifyRestrict_subset (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
    (simplifyRestrict ρ φ).vars ⊆ φ.vars := by
  induction hN : φ.rank using Nat.strong_induction_on generalizing ρ φ with
  | _ N ih =>
    subst hN
    cases φ with
    | const _ => simp
    | lit i neg => cases hρ : ρ i <;> simp [hρ]
    | or φ₁ φ₂ =>
      rw [simplifyRestrict_or_eq_dual, DMFormula.vars_dual]
      simpa using ih _ (DMFormula.rank_and_dual_lt_or φ₁ φ₂) ρ (.and φ₁.dual φ₂.dual) rfl
    | and φ₁ φ₂ =>
      have hψ₁ := ih _ (rank_left_lt_and φ₁ φ₂) ρ φ₁ rfl
      have hψ₂ := ih _ (rank_right_lt_and φ₁ φ₂) ρ φ₂ rfl
      rw [DMFormula.vars_and]
      cases h1 : simplifyRestrict ρ φ₁ with
      | const b₁ =>
        rw [simplifyRestrict_and, h1]
        cases b₁ <;> [simp; exact hψ₂.trans subset_union_right]
      | lit i neg₁ =>
        have hi : i ∈ φ₁.vars ∪ φ₂.vars :=
          subset_union_left (hψ₁ (by simp [h1] : i ∈ (simplifyRestrict ρ φ₁).vars))
        cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ =>
          rw [simplifyRestrict_and, h1, h2]
          cases b₂ <;> [simp; exact fun k hk => subset_union_left (hψ₁ (h1 ▸ hk))]
        | lit _ _ | and _ _ | or _ _ =>
          have h2' := ih _ (rank_simplifyRestrict_right_lt_and ρ φ₁ φ₂)
            (single i (!neg₁)) (simplifyRestrict ρ φ₂) rfl
          rw [simplifyRestrict_and_lit_nonconst_wrap h1 (fun _ hb => by cases (h2.symm.trans hb))]
          exact vars_wrapLit_subset true i neg₁ (h2'.trans (hψ₂.trans subset_union_right)) hi
      | and _ _ | or _ _ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ =>
          rw [simplifyRestrict_and, h1, h2]
          cases b₂ <;> [simp; exact by dsimp only; exact (h1 ▸ hψ₁).trans subset_union_left]
        | lit j neg₂ =>
          have hj : j ∈ φ₁.vars ∪ φ₂.vars :=
            subset_union_right (hψ₂ (by simp [h2] : j ∈ (simplifyRestrict ρ φ₂).vars))
          have h1' := ih _ (rank_simplifyRestrict_left_lt_and ρ φ₁ φ₂)
            (single j (!neg₂)) (simplifyRestrict ρ φ₁) rfl
          rw [simplifyRestrict_and_nonconst_lit_wrap
            (fun _ hb => by cases (h1.symm.trans hb))
            (fun _ _ hb => by cases (h1.symm.trans hb)) h2]
          exact vars_wrapLit_subset false j neg₂ (h1'.trans (hψ₁.trans subset_union_left)) hj
        | and _ _ | or _ _ =>
          rw [simplifyRestrict_and, h1, h2]
          exact union_subset ((h1 ▸ hψ₁).trans subset_union_left)
            ((h2 ▸ hψ₂).trans subset_union_right)

private theorem not_mem_vars_wrapLit (isLeft : Bool) (k i : Fin n) (neg : Bool)
    {ψ' : DMFormula n} (hk : i ∉ ({k} : Finset (Fin n))) (hψ' : i ∉ ψ'.vars) :
    i ∉ (wrapLit isLeft k neg ψ').vars := by
  cases ψ' with
  | const b => cases b <;> simp [wrapLit, hk]
  | lit _ _ | and _ _ | or _ _ =>
    cases isLeft <;> simp_all [wrapLit]

theorem not_mem_vars_simplifyRestrict_of_eq_some
    {ρ : PartialAssignment (Fin n)} {i : Fin n} {b : Bool} (hρ : ρ i = some b)
    (φ : DMFormula n) : i ∉ (simplifyRestrict ρ φ).vars := by
  induction hN : φ.rank using Nat.strong_induction_on generalizing φ with
  | _ N ih =>
    subst hN
    cases φ with
    | const _ => simp
    | lit k neg =>
      by_cases hki : k = i
      · subst hki; simp [hρ]
      · cases hρk : ρ k <;> simp [hρk, Ne.symm hki]
    | or φ₁ φ₂ =>
      rw [simplifyRestrict_or_eq_dual, DMFormula.vars_dual]
      exact ih _ (DMFormula.rank_and_dual_lt_or φ₁ φ₂) (.and φ₁.dual φ₂.dual) rfl
    | and φ₁ φ₂ =>
      have ih₁ := ih _ (rank_left_lt_and φ₁ φ₂) φ₁ rfl
      have ih₂ := ih _ (rank_right_lt_and φ₁ φ₂) φ₂ rfl
      cases h1 : simplifyRestrict ρ φ₁ with
      | const b₁ => rw [simplifyRestrict_and, h1]; cases b₁ <;> [simp; exact ih₂]
      | lit k neg₁ =>
        have hk : i ∉ ({k} : Finset (Fin n)) := by simpa [h1] using ih₁
        cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => rw [simplifyRestrict_and, h1, h2]; cases b₂ <;> [simp; simpa [h1] using ih₁]
        | lit _ _ | and _ _ | or _ _ =>
          have hsub := vars_simplifyRestrict_subset (single k (!neg₁)) (simplifyRestrict ρ φ₂)
          rw [simplifyRestrict_and_lit_nonconst_wrap h1 (fun _ hb => by cases (h2.symm.trans hb))]
          exact not_mem_vars_wrapLit true k i neg₁ hk (fun hi => ih₂ (hsub hi))
      | and _ _ | or _ _ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ =>
          rw [simplifyRestrict_and, h1, h2]
          cases b₂ <;> [simp; exact by dsimp only; simpa [h1] using ih₁]
        | lit j neg₂ =>
          have hj : i ∉ ({j} : Finset (Fin n)) := by simpa [h2] using ih₂
          have hsub := vars_simplifyRestrict_subset (single j (!neg₂)) (simplifyRestrict ρ φ₁)
          rw [simplifyRestrict_and_nonconst_lit_wrap
            (fun _ hb => by cases (h1.symm.trans hb))
            (fun _ _ hb => by cases (h1.symm.trans hb)) h2]
          exact not_mem_vars_wrapLit false j i neg₂ hj (fun hi => ih₁ (hsub hi))
        | and _ _ | or _ _ =>
          rw [simplifyRestrict_and, h1, h2]; rw [h1] at ih₁; rw [h2] at ih₂; simp_all

private theorem isReduced_wrapLit (isLeft : Bool) {i : Fin n} (neg : Bool) {ψ' : DMFormula n}
    (hr' : ψ'.IsReduced) (hnc' : ψ'.IsConstOrNoConst) (hnotin : i ∉ ψ'.vars) :
    (wrapLit isLeft i neg ψ').IsReduced := by
  cases hψ' : ψ' with
  | const b => cases b <;> trivial
  | lit j neg₂ =>
    rw [hψ'] at hnotin
    have hji : j ≠ i := fun h => hnotin (by simp [h])
    cases isLeft <;> simp [wrapLit, DMFormula.IsReduced, hji, hji.symm]
  | and _ _ | or _ _ =>
    rw [hψ'] at hr' hnc' hnotin
    have hnc := hnc'.noConst_of_ne_const (fun _ hb => by cases hb)
    cases isLeft <;> simp only [wrapLit, Bool.false_eq_true, ↓reduceIte, DMFormula.IsReduced]
    · refine ⟨hnc, trivial, hr', trivial, (fun _ _ heq => nomatch heq), ?_⟩
      rintro k _ hlit; cases hlit; exact hnotin
    · refine ⟨trivial, hnc, trivial, hr', ?_, (fun _ _ heq => nomatch heq)⟩
      rintro k _ hlit; cases hlit; exact hnotin

private theorem isReduced_simplifyRestrict (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
    (simplifyRestrict ρ φ).IsReduced := by
  induction hN : φ.rank using Nat.strong_induction_on generalizing ρ φ with
  | _ N ih =>
    subst hN
    cases φ with
    | const _ => simp [DMFormula.IsReduced]
    | lit i neg => cases hρ : ρ i <;> simp [DMFormula.IsReduced, hρ]
    | or φ₁ φ₂ =>
      rw [simplifyRestrict_or_eq_dual]
      exact (ih _ (DMFormula.rank_and_dual_lt_or φ₁ φ₂) ρ (.and φ₁.dual φ₂.dual) rfl).dual
    | and φ₁ φ₂ =>
      have hr₁ := ih _ (rank_left_lt_and φ₁ φ₂) ρ φ₁ rfl
      have hr₂ := ih _ (rank_right_lt_and φ₁ φ₂) ρ φ₂ rfl
      have hnc₁ := isConstOrNoConst_simplifyRestrict ρ φ₁
      have hnc₂ := isConstOrNoConst_simplifyRestrict ρ φ₂
      cases h1 : simplifyRestrict ρ φ₁ with
      | const b₁ => rw [simplifyRestrict_and, h1]; cases b₁ <;> [trivial; exact hr₂]
      | lit i neg₁ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => rw [simplifyRestrict_and, h1, h2]; cases b₂ <;> trivial
        | lit _ _ | and _ _ | or _ _ =>
          rw [simplifyRestrict_and_lit_nonconst_wrap h1 (fun _ hb => by cases (h2.symm.trans hb))]
          exact isReduced_wrapLit true neg₁
            (ih _ (rank_simplifyRestrict_right_lt_and ρ φ₁ φ₂) (single i (!neg₁)) _ rfl)
            (isConstOrNoConst_simplifyRestrict _ _)
            (not_mem_vars_simplifyRestrict_of_eq_some (single_self i (!neg₁)) _)
      | and _ _ | or _ _ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ =>
          rw [simplifyRestrict_and, h1, h2]
          cases b₂ <;> [trivial; exact by dsimp only; exact h1 ▸ hr₁]
        | lit j neg₂ =>
          rw [simplifyRestrict_and_nonconst_lit_wrap
            (fun _ hb => by cases (h1.symm.trans hb))
            (fun _ _ hb => by cases (h1.symm.trans hb)) h2]
          exact isReduced_wrapLit false neg₂
            (ih _ (rank_simplifyRestrict_left_lt_and ρ φ₁ φ₂) (single j (!neg₂)) _ rfl)
            (isConstOrNoConst_simplifyRestrict _ _)
            (not_mem_vars_simplifyRestrict_of_eq_some (single_self j (!neg₂)) _)
        | and _ _ | or _ _ =>
          rw [simplifyRestrict_and, h1, h2]; rw [h1] at hr₁ hnc₁; rw [h2] at hr₂ hnc₂
          dsimp only [DMFormula.IsReduced]
          exact ⟨hnc₁.noConst_of_ne_const (fun _ hb => by cases hb),
            hnc₂.noConst_of_ne_const (fun _ hb => by cases hb), hr₁, hr₂,
            (fun _ _ heq => nomatch heq), (fun _ _ heq => nomatch heq)⟩

private theorem isReduced_and_simplifyRestrict_eq_self
    {φ₁ φ₂ : DMFormula n} (hφ : (DMFormula.and φ₁ φ₂).IsReduced)
    {ρ : PartialAssignment (Fin n)}
    (e₁ : simplifyRestrict ρ φ₁ = φ₁) (e₂ : simplifyRestrict ρ φ₂ = φ₂)
    (ih1 : ∀ i, i ∉ φ₁.vars → simplifyRestrict (single i true) φ₁ = φ₁ ∧
      simplifyRestrict (single i false) φ₁ = φ₁)
    (ih2 : ∀ i, i ∉ φ₂.vars → simplifyRestrict (single i true) φ₂ = φ₂ ∧
      simplifyRestrict (single i false) φ₂ = φ₂) :
    simplifyRestrict ρ (.and φ₁ φ₂) = .and φ₁ φ₂ := by
  rcases hφ with ⟨hc₁, hc₂, _, _, hl₁, hl₂⟩
  cases φ₁ with
  | const _ => exact absurd rfl (hc₁.ne_const _)
  | lit i neg₁ =>
    have hs : simplifyRestrict (single i (!neg₁)) φ₂ = φ₂ := by
      cases hb : !neg₁ <;> [exact (ih2 i (hl₁ i neg₁ rfl)).2; exact (ih2 i (hl₁ i neg₁ rfl)).1]
    cases φ₂ with
    | const _ => exact absurd rfl (hc₂.ne_const _)
    | lit _ _ | and _ _ | or _ _ =>
      rw [simplifyRestrict_and_lit_nonconst e₁ (fun b heq => hc₂.ne_const b (e₂.symm.trans heq)),
        e₂, hs]
  | and _ _ | or _ _ => cases φ₂ with
    | const _ => exact absurd rfl (hc₂.ne_const _)
    | lit j neg₂ =>
      have hnc₁ : ∀ b, simplifyRestrict ρ _ ≠ .const b :=
        fun b heq => hc₁.ne_const b (e₁.symm.trans heq)
      have hnl₁ : ∀ i n, simplifyRestrict ρ _ ≠ .lit i n :=
        fun i n heq => by cases (e₁.symm.trans heq)
      cases hb : !neg₂
      · rw [simplifyRestrict_and_nonconst_lit hnc₁ hnl₁ e₂, e₁, hb, (ih1 j (hl₂ j neg₂ rfl)).2]
      · rw [simplifyRestrict_and_nonconst_lit hnc₁ hnl₁ e₂, e₁, hb, (ih1 j (hl₂ j neg₂ rfl)).1]
    | and _ _ | or _ _ => rw [simplifyRestrict_and, e₁, e₂]

private theorem DMFormula.IsReduced.simplifyRestrict_eq_self {φ : DMFormula n} (hφ : φ.IsReduced)
    {ρ : PartialAssignment (Fin n)} (hdisj : ∀ i ∈ φ.vars, ρ i = none) :
    simplifyRestrict ρ φ = φ := by
  induction φ generalizing ρ with
  | const b => simp
  | lit i neg => simp [hdisj i (by simp)]
  | and φ₁ φ₂ ih₁ ih₂ =>
    refine isReduced_and_simplifyRestrict_eq_self hφ
      (ih₁ hφ.2.2.1 (fun i hi => hdisj i (by simp [hi])))
      (ih₂ hφ.2.2.2.1 (fun i hi => hdisj i (by simp [hi])))
      (fun i hi => ⟨ih₁ hφ.2.2.1 (fun k hk => single_of_ne (by rintro rfl; exact hi hk) true),
        ih₁ hφ.2.2.1 (fun k hk => single_of_ne (by rintro rfl; exact hi hk) false)⟩)
      (fun i hi => ⟨ih₂ hφ.2.2.2.1 (fun k hk => single_of_ne (by rintro rfl; exact hi hk) true),
        ih₂ hφ.2.2.2.1 (fun k hk => single_of_ne (by rintro rfl; exact hi hk) false)⟩)
  | or φ₁ φ₂ ih₁ ih₂ =>
    rw [simplifyRestrict_or_eq_dual]
    have e₁ : simplifyRestrict ρ φ₁.dual = φ₁.dual := by
      rw [simplifyRestrict_dual, ih₁ hφ.2.2.1 (fun i hi => hdisj i (by simp [hi]))]
    have e₂ : simplifyRestrict ρ φ₂.dual = φ₂.dual := by
      rw [simplifyRestrict_dual, ih₂ hφ.2.2.2.1 (fun i hi => hdisj i (by simp [hi]))]
    have heq := isReduced_and_simplifyRestrict_eq_self (by simpa using hφ.dual) e₁ e₂
      (fun i hi => by
        have hi' : i ∉ φ₁.vars := by simpa using hi
        refine ⟨?_, ?_⟩ <;> rw [simplifyRestrict_dual, ih₁ hφ.2.2.1] <;>
          intro k hk <;> exact single_of_ne (by rintro rfl; exact hi' hk) _)
      (fun i hi => by
        have hi' : i ∉ φ₂.vars := by simpa using hi
        refine ⟨?_, ?_⟩ <;> rw [simplifyRestrict_dual, ih₂ hφ.2.2.2.1] <;>
          intro k hk <;> exact single_of_ne (by rintro rfl; exact hi' hk) _)
    rw [heq]; simp

theorem simplifyRestrict_single_of_not_mem_vars {ρ : PartialAssignment (Fin n)} {φ : DMFormula n}
    {i : Fin n} (b : Bool) (hnotin : i ∉ (simplifyRestrict ρ φ).vars) :
    simplifyRestrict (single i b) (simplifyRestrict ρ φ) = simplifyRestrict ρ φ :=
  (isReduced_simplifyRestrict ρ φ).simplifyRestrict_eq_self fun k hk =>
    single_of_ne (by rintro rfl; exact hnotin hk) b

/-- Commutativity of `leafSize` and constant collapse for `simplifyRestrict ρ (.and φ₁ φ₂)`. -/
theorem simplifyRestrict_and_comm_leafSize (ρ : PartialAssignment (Fin n)) (φ₁ φ₂ : DMFormula n) :
    (simplifyRestrict ρ (.and φ₁ φ₂)).leafSize = (simplifyRestrict ρ (.and φ₂ φ₁)).leafSize ∧
      ∀ b, (simplifyRestrict ρ (.and φ₁ φ₂) = .const b ↔
        simplifyRestrict ρ (.and φ₂ φ₁) = .const b) := by
  rw [simplifyRestrict_and, simplifyRestrict_and]
  cases h1 : simplifyRestrict ρ φ₁ with
  | const b₁ => cases b₁ <;> cases simplifyRestrict ρ φ₂ with
    | const b₂ => cases b₂ <;> simp
    | lit _ _ | and _ _ | or _ _ => simp
  | lit i neg₁ => cases h2 : simplifyRestrict ρ φ₂ with
    | const b₂ => cases b₂ <;> simp
    | lit j neg₂ =>
      by_cases hij : i = j
      · subst hij; cases neg₁ <;> cases neg₂ <;> simp [single]
      · simp [single, hij, Ne.symm hij]
    | and _ _ | or _ _ =>
      dsimp only; rw [← h2]
      cases simplifyRestrict (single i (!neg₁)) (simplifyRestrict ρ φ₂) with
      | const c => cases c <;> simp
      | lit _ _ | and _ _ | or _ _ => simp [Nat.add_comm]
  | and _ _ | or _ _ => cases h2 : simplifyRestrict ρ φ₂ with
    | const b₂ => cases b₂ <;> simp
    | lit j neg₂ =>
      dsimp only; rw [← h1]
      cases simplifyRestrict (single j (!neg₂)) (simplifyRestrict ρ φ₁) with
      | const c => cases c <;> simp
      | lit _ _ | and _ _ | or _ _ => simp [Nat.add_comm]
    | and _ _ | or _ _ => simp [Nat.add_comm]

private theorem simplifyRestrict_wrapLit_some (isLeft : Bool)
    {ρ₂ : PartialAssignment (Fin n)} (X : DMFormula n) {i : Fin n} {neg b₂ : Bool}
    (hρ₂ : ρ₂ i = some b₂) :
    simplifyRestrict ρ₂ (wrapLit isLeft i neg X) =
      if b₂ == neg then .const false else simplifyRestrict ρ₂ X := by
  by_cases hb : b₂ = neg
  · subst hb
    have hfalse : simplifyRestrict ρ₂ (.lit i b₂) = .const false := by simp [hρ₂]
    cases X with
    | const c => cases c <;> cases b₂ <;> simp [wrapLit, hρ₂]
    | lit _ _ | and _ _ | or _ _ =>
      cases isLeft <;> simp only [wrapLit, Bool.false_eq_true, ↓reduceIte]
      · rw [simplifyRestrict_and_of_right_eq_false hfalse]; simp
      · rw [simplifyRestrict_and, hfalse]; simp
  · have hb' : b₂ = !neg := by cases b₂ <;> cases neg <;> simp_all
    subst hb'
    have htrue : simplifyRestrict ρ₂ (.lit i neg) = .const true := by
      cases neg <;> simp [hρ₂]
    cases X with
    | const c => cases c <;> cases neg <;> simp [wrapLit, hρ₂]
    | lit _ _ | and _ _ | or _ _ =>
      have hif : (((!neg) == neg) = true) ↔ False := by cases neg <;> decide
      simp only [hif, ↓reduceIte]
      cases isLeft
      · simp only [wrapLit, Bool.false_eq_true, ↓reduceIte]
        exact simplifyRestrict_and_of_right_eq_true htrue
      · simp only [wrapLit, ↓reduceIte]; rw [simplifyRestrict_and, htrue]

private theorem simplifyRestrict_wrapLit_none_const (isLeft : Bool)
    {ρ₂ : PartialAssignment (Fin n)} {ψ θ : DMFormula n} {i : Fin n} {neg : Bool}
    (hρ₂ : ρ₂ i = none) (c : Bool) (hXc : simplifyRestrict (single i (!neg)) ψ = .const c)
    (heq : simplifyRestrict ρ₂ (simplifyRestrict (single i (!neg)) ψ) =
      simplifyRestrict (single i (!neg)) θ) :
    simplifyRestrict ρ₂ (wrapLit isLeft i neg (simplifyRestrict (single i (!neg)) ψ)) =
      combineOp false (fun σ χ => ⟨simplifyRestrict σ χ, leafSize_simplifyRestrict_le σ χ,
        nodeSize_simplifyRestrict_le σ χ⟩)
        (if isLeft then .lit i neg else θ) (if isLeft then θ else .lit i neg) := by
  rw [hXc, simplifyRestrict_const] at heq
  rw [hXc]
  cases c
  · cases θ with
    | const b => cases b <;> cases isLeft <;> simp [wrapLit, combineOp] at heq ⊢
    | lit k negk =>
      by_cases hki : k = i
      · subst hki; cases negk <;> cases neg <;> cases isLeft <;>
          simp [wrapLit, combineOp] at heq ⊢
      · simp [hki] at heq
    | and _ _ | or _ _ => cases isLeft <;> simp [wrapLit, combineOp, heq.symm]
  · cases θ with
    | const b => cases b <;> cases isLeft <;> simp [wrapLit, combineOp, hρ₂] at heq ⊢
    | lit k negk =>
      by_cases hki : k = i
      · subst hki; cases negk <;> cases neg <;> cases isLeft <;>
          simp [wrapLit, combineOp, hρ₂] at heq ⊢
      · simp [hki] at heq
    | and _ _ | or _ _ => cases isLeft <;> simp [wrapLit, combineOp, hρ₂, heq.symm]

private theorem simplifyRestrict_wrapLit_none (isLeft : Bool)
    {ρ₂ : PartialAssignment (Fin n)} {ψ θ : DMFormula n} {i : Fin n} {neg : Bool}
    (hρ₂ : ρ₂ i = none)
    (heq : simplifyRestrict ρ₂ (simplifyRestrict (single i (!neg)) ψ) =
      simplifyRestrict (single i (!neg)) θ)
    (hnotin : i ∉ (simplifyRestrict ρ₂ (simplifyRestrict (single i (!neg)) ψ)).vars) :
    simplifyRestrict ρ₂ (wrapLit isLeft i neg (simplifyRestrict (single i (!neg)) ψ)) =
      combineOp false (fun σ χ => ⟨simplifyRestrict σ χ, leafSize_simplifyRestrict_le σ χ,
        nodeSize_simplifyRestrict_le σ χ⟩)
        (if isLeft then .lit i neg else θ) (if isLeft then θ else .lit i neg) := by
  cases hXc : simplifyRestrict (single i (!neg)) ψ with
  | const c =>
    have h0 := simplifyRestrict_wrapLit_none_const isLeft hρ₂ c hXc heq
    rwa [hXc] at h0
  | lit _ _ | and _ _ | or _ _ =>
    set X := simplifyRestrict (single i (!neg)) ψ
    rw [← hXc]
    have hinv : simplifyRestrict (single i (!neg)) (simplifyRestrict ρ₂ X) =
        simplifyRestrict ρ₂ X :=
      simplifyRestrict_single_of_not_mem_vars (!neg) hnotin
    have hwrap : wrapLit isLeft i neg X =
        if isLeft then .and (.lit i neg) X else .and X (.lit i neg) := by
      cases isLeft <;> simp [wrapLit, hXc]
    rw [hwrap]
    cases hξ : simplifyRestrict ρ₂ X with
    | const b =>
      rw [hξ] at heq
      cases b <;> cases θ with
      | const b₂ =>
        cases b₂ <;> cases isLeft <;> simp [simplifyRestrict_and, combineOp, hρ₂, hξ] at heq ⊢
      | lit k negk =>
        by_cases hki : k = i
        · subst hki; cases negk <;> cases neg <;> cases isLeft <;>
            simp [simplifyRestrict_and, combineOp, hρ₂, hξ] at heq ⊢
        · simp [hki] at heq
      | and _ _ | or _ _ =>
        cases isLeft <;> simp [simplifyRestrict_and, combineOp, hρ₂, hξ, heq.symm]
    | lit j neg₂ =>
      rw [hξ] at heq hnotin
      have hji : j ≠ i := fun h => hnotin (h ▸ by simp)
      cases θ with
      | const b₂ => cases b₂ <;> simp at heq
      | lit k negk =>
        by_cases hki : k = i
        · subst hki; cases negk <;> cases neg <;> simp at heq
        · simp only [simplifyRestrict_lit, single_of_ne hki, DMFormula.lit.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          cases isLeft <;> simp [simplifyRestrict_and, combineOp, hρ₂, hξ, hji, hji.symm]
      | and _ _ | or _ _ =>
        cases isLeft <;> simp [simplifyRestrict_and, combineOp, hρ₂, hξ, hji, hji.symm, heq.symm]
    | and _ _ | or _ _ =>
      rw [hξ] at hinv heq
      cases θ with
      | const b₂ => cases b₂ <;> simp at heq
      | lit k negk => by_cases hki : k = i <;> simp [hki] at heq
      | and _ _ | or _ _ =>
        cases isLeft <;> simp [simplifyRestrict_and, combineOp, hρ₂, hξ, hinv, heq.symm]

private theorem simplifyRestrict_simplifyRestrict_lit_branch (isLeft : Bool)
    {ρ₁ ρ₂ : PartialAssignment (Fin n)} {φ₁ φ₂ ψ : DMFormula n} {i : Fin n} {neg : Bool}
    (h12 : if isLeft then simplifyRestrict ρ₁ φ₁ = .lit i neg ∧
        ∀ b, simplifyRestrict ρ₁ φ₂ ≠ .const b
      else (∀ b, simplifyRestrict ρ₁ φ₁ ≠ .const b) ∧
        (∀ k n₁, simplifyRestrict ρ₁ φ₁ ≠ .lit k n₁) ∧ simplifyRestrict ρ₁ φ₂ = .lit i neg)
    (hψ : ψ = if isLeft then simplifyRestrict ρ₁ φ₂ else simplifyRestrict ρ₁ φ₁)
    (ihs : simplifyRestrict ρ₂ (if isLeft then simplifyRestrict ρ₁ φ₂ else simplifyRestrict ρ₁ φ₁) =
      simplifyRestrict (union ρ₁ ρ₂) (if isLeft then φ₂ else φ₁))
    (ihother : simplifyRestrict ρ₂
        (if isLeft then simplifyRestrict ρ₁ φ₁ else simplifyRestrict ρ₁ φ₂) =
      simplifyRestrict (union ρ₁ ρ₂) (if isLeft then φ₁ else φ₂))
    (ihrec : ∀ σ, Compatible σ ρ₂ → simplifyRestrict ρ₂ (simplifyRestrict σ ψ) =
      simplifyRestrict (union σ ρ₂) ψ)
    (ihrec' : ∀ σ, Compatible ρ₂ σ → simplifyRestrict σ (simplifyRestrict ρ₂ ψ) =
      simplifyRestrict (union ρ₂ σ) ψ) :
    simplifyRestrict ρ₂ (simplifyRestrict ρ₁ (.and φ₁ φ₂)) =
      simplifyRestrict (union ρ₁ ρ₂) (.and φ₁ φ₂) := by
  rw [simplifyRestrict_and_wrapLit (isLeft := isLeft) h12, ← hψ]
  cases hρ₂i : ρ₂ i with
  | some b₂ =>
    rw [simplifyRestrict_wrapLit_some isLeft _ hρ₂i]
    have hlit : simplifyRestrict (union ρ₁ ρ₂) (if isLeft then φ₁ else φ₂) =
        simplifyRestrict ρ₂ (.lit i neg) := by
      rw [← ihother]
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at h12 ⊢; rw [h12.2.2]
      · simp only [↓reduceIte] at h12 ⊢; rw [h12.1]
    by_cases hb : b₂ = neg
    · subst hb
      have hif : (b₂ == b₂) = true := beq_self_eq_true b₂
      simp only [hif, ↓reduceIte]
      have hf : simplifyRestrict (union ρ₁ ρ₂) (if isLeft then φ₁ else φ₂) = .const false := by
        rw [hlit, simplifyRestrict_lit, hρ₂i]; cases b₂ <;> rfl
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at hf
        exact (simplifyRestrict_and_of_right_eq_false hf).symm
      · simp only [↓reduceIte] at hf
        rw [simplifyRestrict_and, hf]
    · have hb' : b₂ = !neg := by cases b₂ <;> cases neg <;> first | rfl | exact absurd rfl hb
      subst hb'
      have hif : (((!neg) == neg) = true) ↔ False := by cases neg <;> decide
      simp only [hif, ↓reduceIte]
      have ht : simplifyRestrict (union ρ₁ ρ₂) (if isLeft then φ₁ else φ₂) = .const true := by
        rw [hlit, simplifyRestrict_lit, hρ₂i]; cases neg <;> rfl
      rw [ihrec _ (compatible_single_of_eq_some hρ₂i), union_single_of_eq_some hρ₂i, hψ, ihs]
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
        exact (simplifyRestrict_and_of_right_eq_true ht).symm
      · simp only [↓reduceIte] at ht ⊢
        rw [simplifyRestrict_and, ht]
  | none =>
    have hc := compatible_single_of_eq_none (b := !neg) hρ₂i
    have heq := ihrec _ hc
    have heq' : simplifyRestrict ρ₂ (simplifyRestrict (single i (!neg)) ψ) =
        simplifyRestrict (single i (!neg))
          (simplifyRestrict (union ρ₁ ρ₂) (if isLeft then φ₂ else φ₁)) := by
      rw [← ihs, ← hψ, ihrec' _ hc.symm, hc.symm.union_comm, ← heq]
    have hnotin : i ∉ (simplifyRestrict ρ₂ (simplifyRestrict (single i (!neg)) ψ)).vars := by
      rw [heq]
      exact not_mem_vars_simplifyRestrict_of_eq_some
        (by simp [union, hρ₂i] : union (single i (!neg)) ρ₂ i = some (!neg)) _
    have hrop := simplifyRestrict_op_eq false (union ρ₁ ρ₂) φ₁ φ₂
    simp only [Bool.false_eq_true, ↓reduceIte] at hrop
    rw [simplifyRestrict_wrapLit_none isLeft hρ₂i heq' hnotin, hrop]
    have hlit : simplifyRestrict (union ρ₁ ρ₂) (if isLeft then φ₁ else φ₂) = .lit i neg := by
      rw [← ihother]
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at h12 ⊢
        rw [h12.2.2, simplifyRestrict_lit, hρ₂i]
      · simp only [↓reduceIte] at h12 ⊢; rw [h12.1, simplifyRestrict_lit, hρ₂i]
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hlit ⊢; rw [hlit]
    · simp only [↓reduceIte] at hlit ⊢; rw [hlit]

private theorem simplifyRestrict_simplifyRestrict_const_right
    {ρ₁ ρ₂ : PartialAssignment (Fin n)} {φ₁ φ₂ : DMFormula n} {b₂ : Bool}
    (hψ₂ : simplifyRestrict ρ₁ φ₂ = .const b₂)
    (ih₁ : simplifyRestrict ρ₂ (simplifyRestrict ρ₁ φ₁) = simplifyRestrict (union ρ₁ ρ₂) φ₁)
    (ih₂ : simplifyRestrict ρ₂ (simplifyRestrict ρ₁ φ₂) = simplifyRestrict (union ρ₁ ρ₂) φ₂) :
    simplifyRestrict ρ₂ (simplifyRestrict ρ₁ (.and φ₁ φ₂)) =
      simplifyRestrict (union ρ₁ ρ₂) (.and φ₁ φ₂) := by
  cases b₂
  · rw [simplifyRestrict_and_of_right_eq_false hψ₂, simplifyRestrict_const]
    exact (simplifyRestrict_and_of_right_eq_false (by rw [← ih₂, hψ₂]; simp)).symm
  · rw [simplifyRestrict_and_of_right_eq_true hψ₂, ih₁]
    exact (simplifyRestrict_and_of_right_eq_true (by rw [← ih₂, hψ₂]; simp)).symm

/-- Håstad's commutativity lemma for `simplifyRestrict` under compatible restrictions
[Hastad1998, Lemma 3.1]. -/
theorem simplifyRestrict_simplifyRestrict {ρ₁ ρ₂ : PartialAssignment (Fin n)}
    (hcomp : Compatible ρ₁ ρ₂) (φ : DMFormula n) :
    simplifyRestrict ρ₂ (simplifyRestrict ρ₁ φ) = simplifyRestrict (union ρ₁ ρ₂) φ := by
  induction hN : φ.rank using Nat.strong_induction_on generalizing ρ₁ ρ₂ φ with
  | _ N ih =>
    subst hN
    cases φ with
    | const b => simp
    | lit i neg =>
      cases h1 : ρ₁ i with
      | none => cases h2 : ρ₂ i <;> simp [h1, h2]
      | some b₁ => cases h2 : ρ₂ i with
        | none => simp [h1, h2]
        | some b₂ => obtain rfl := hcomp i b₁ b₂ h1 h2; simp [h1]
    | or φ₁ φ₂ =>
      have hand := ih _ (DMFormula.rank_and_dual_lt_or φ₁ φ₂) hcomp (.and φ₁.dual φ₂.dual) rfl
      rw [simplifyRestrict_or_eq_dual, simplifyRestrict_dual, hand, simplifyRestrict_or_eq_dual]
    | and φ₁ φ₂ =>
      have ih₁ := ih _ (rank_left_lt_and φ₁ φ₂) hcomp φ₁ rfl
      have ih₂ := ih _ (rank_right_lt_and φ₁ φ₂) hcomp φ₂ rfl
      cases hψ₁ : simplifyRestrict ρ₁ φ₁ with
      | const b₁ =>
        cases b₁
        · rw [simplifyRestrict_and, hψ₁]
          conv_rhs => rw [simplifyRestrict_and, ← ih₁, hψ₁]
          simp
        · rw [simplifyRestrict_and, hψ₁]
          conv_rhs => rw [simplifyRestrict_and, ← ih₁, hψ₁, simplifyRestrict_const]
          exact ih₂
      | lit i neg₁ => cases hψ₂ : simplifyRestrict ρ₁ φ₂ with
        | const _ => exact simplifyRestrict_simplifyRestrict_const_right hψ₂ ih₁ ih₂
        | lit _ _ | and _ _ | or _ _ =>
          have hne₂ : ∀ b, simplifyRestrict ρ₁ φ₂ ≠ .const b :=
            fun b hb => by cases (hψ₂.symm.trans hb)
          exact simplifyRestrict_simplifyRestrict_lit_branch true
            (by simp only [↓reduceIte]; exact ⟨hψ₁, hne₂⟩)
            rfl ih₂ ih₁
            (fun σ hc => ih _ (rank_simplifyRestrict_right_lt_and ρ₁ φ₁ φ₂) hc _ rfl)
            (fun σ hc => ih _ (rank_simplifyRestrict_right_lt_and ρ₁ φ₁ φ₂) hc _ rfl)
      | and _ _ | or _ _ => cases hψ₂ : simplifyRestrict ρ₁ φ₂ with
        | const _ => exact simplifyRestrict_simplifyRestrict_const_right hψ₂ ih₁ ih₂
        | lit j neg₂ =>
          have hne₁ : ∀ b, simplifyRestrict ρ₁ φ₁ ≠ .const b :=
            fun b hb => by cases (hψ₁.symm.trans hb)
          have hnl₁ : ∀ k n₁, simplifyRestrict ρ₁ φ₁ ≠ .lit k n₁ :=
            fun k n₁ hb => by cases (hψ₁.symm.trans hb)
          exact simplifyRestrict_simplifyRestrict_lit_branch false
            (by simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hne₁, hnl₁, hψ₂⟩)
            rfl ih₁ ih₂
            (fun σ hc => ih _ (rank_simplifyRestrict_left_lt_and ρ₁ φ₁ φ₂) hc _ rfl)
            (fun σ hc => ih _ (rank_simplifyRestrict_left_lt_and ρ₁ φ₁ φ₂) hc _ rfl)
        | and _ _ | or _ _ =>
          rw [simplifyRestrict_and, hψ₁, hψ₂]; rw [simplifyRestrict_and]
          conv_rhs => rw [simplifyRestrict_and, ← ih₁, ← ih₂, hψ₁, hψ₂]

/-- Leaf-size subadditivity for conjunction under `simplifyRestrict`. -/
theorem leafSize_simplifyRestrict_and_le (ρ : PartialAssignment (Fin n)) (φ₁ φ₂ : DMFormula n) :
    (simplifyRestrict ρ (.and φ₁ φ₂)).leafSize ≤
      (simplifyRestrict ρ φ₁).leafSize + (simplifyRestrict ρ φ₂).leafSize := by
  have hwrap : ∀ isLeft i neg (ψ : DMFormula n),
      (wrapLit isLeft i neg ψ).leafSize ≤ 1 + ψ.leafSize := fun isLeft i neg ψ => by
    cases ψ with
    | const b => cases b <;> cases isLeft <;> simp [wrapLit]
    | lit _ _ | and _ _ | or _ _ => cases isLeft <;> simp [wrapLit]
  cases h1 : simplifyRestrict ρ φ₁ with
  | const b₁ => rw [simplifyRestrict_and, h1]; cases b₁ <;> simp
  | lit i neg =>
    have hb := leafSize_simplifyRestrict_le (single i (!neg)) (simplifyRestrict ρ φ₂)
    cases h2 : simplifyRestrict ρ φ₂ with
    | const b₂ => rw [simplifyRestrict_and, h1, h2]; cases b₂ <;> simp
    | lit _ _ | and _ _ | or _ _ =>
      rw [simplifyRestrict_and_lit_nonconst_wrap h1 (fun _ hb => by cases (h2.symm.trans hb))]
      have h := hwrap true i neg (simplifyRestrict (single i (!neg)) (simplifyRestrict ρ φ₂))
      rw [← h2]; simp only [DMFormula.leafSize_lit]; omega
  | and _ _ | or _ _ => cases h2 : simplifyRestrict ρ φ₂ with
    | const b₂ => rw [simplifyRestrict_and, h1, h2]; cases b₂ <;> simp
    | lit j neg =>
      have hb := leafSize_simplifyRestrict_le (single j (!neg)) (simplifyRestrict ρ φ₁)
      rw [simplifyRestrict_and_nonconst_lit_wrap
        (fun _ hb => by cases (h1.symm.trans hb))
        (fun _ _ hb => by cases (h1.symm.trans hb)) h2]
      have h := hwrap false j neg (simplifyRestrict (single j (!neg)) (simplifyRestrict ρ φ₁))
      rw [← h1]; simp only [DMFormula.leafSize_lit]; omega
    | and _ _ | or _ _ => rw [simplifyRestrict_and, h1, h2]; simp

private theorem leafSize_simplifyRestrict_or_le (ρ : PartialAssignment (Fin n))
    (φ₁ φ₂ : DMFormula n) :
    (simplifyRestrict ρ (.or φ₁ φ₂)).leafSize ≤
      (simplifyRestrict ρ φ₁).leafSize + (simplifyRestrict ρ φ₂).leafSize := by
  rw [simplifyRestrict_or_eq_dual, DMFormula.leafSize_dual]
  simpa [simplifyRestrict_dual] using leafSize_simplifyRestrict_and_le ρ φ₁.dual φ₂.dual

/-- Bridge from `simplifyRestrict` back to native `Boolean.formulaSize`. -/
theorem formulaSize_comp_fill_le_simplifyRestrict {f : BooleanFunction n} {φ : DMFormula n}
    (hφ : ∀ x, φ.eval x = f x) (ρ : PartialAssignment (Fin n)) :
    formulaSize (f ∘ ρ.fill) ≤ (simplifyRestrict ρ φ).leafSize := by
  have hcomp : (simplifyRestrict ρ φ).toFormula.Computes interpretation (f ∘ ρ.fill) := by
    intro x
    simp [DMFormula.eval_toFormula, eval_simplifyRestrict, hφ]
  simpa [DMFormula.leafSize_toFormula] using formulaSize_le hcomp

/-- Restricting a constant-free formula on one of its occurring variables strictly decreases its
leaf size. -/
theorem leafSize_simplifyRestrict_single_lt_of_mem_vars {φ : DMFormula n} (hφ : φ.NoConst)
    {i : Fin n} (hi : i ∈ φ.vars) (b : Bool) :
    (simplifyRestrict (single i b) φ).leafSize < φ.leafSize := by
  induction φ with
  | const _ => exact hφ.elim
  | lit k neg =>
    have hki : k = i := by simpa [eq_comm] using hi
    subst hki; simp
  | and φ₁ φ₂ ih₁ ih₂ =>
    have hle₁ := leafSize_simplifyRestrict_le (single i b) φ₁
    have hle₂ := leafSize_simplifyRestrict_le (single i b) φ₂
    have hsub := leafSize_simplifyRestrict_and_le (single i b) φ₁ φ₂
    rcases mem_union.mp (by simpa using hi) with hi₁ | hi₂
    · have := ih₁ hφ.1 hi₁; simp only [DMFormula.leafSize_and]; omega
    · have := ih₂ hφ.2 hi₂; simp only [DMFormula.leafSize_and]; omega
  | or φ₁ φ₂ ih₁ ih₂ =>
    have hle₁ := leafSize_simplifyRestrict_le (single i b) φ₁
    have hle₂ := leafSize_simplifyRestrict_le (single i b) φ₂
    have hsub := leafSize_simplifyRestrict_or_le (single i b) φ₁ φ₂
    rcases mem_union.mp (by simpa using hi) with hi₁ | hi₂
    · have := ih₁ hφ.1 hi₁; simp only [DMFormula.leafSize_or]; omega
    · have := ih₂ hφ.2 hi₂; simp only [DMFormula.leafSize_or]; omega

private theorem simplifyRestrict_eq_of_vars_eq {ρ₁ ρ₂ : PartialAssignment (Fin n)} {φ : DMFormula n}
    (h : ∀ i ∈ φ.vars, ρ₁ i = ρ₂ i) :
    simplifyRestrict ρ₁ φ = simplifyRestrict ρ₂ φ := by
  induction φ with
  | const b => simp
  | lit i neg => simp [h i (by simp)]
  | and φ₁ φ₂ ih₁ ih₂ =>
    have e₁ := ih₁ (fun i hi => h i (by simp [hi]))
    have e₂ := ih₂ (fun i hi => h i (by simp [hi]))
    simp only [simplifyRestrict_and, e₁, e₂]
  | or φ₁ φ₂ ih₁ ih₂ =>
    have e₁ := ih₁ (fun i hi => h i (by simp [hi]))
    have e₂ := ih₂ (fun i hi => h i (by simp [hi]))
    simp only [simplifyRestrict_or, e₁, e₂]

/-- Updating a coordinate outside `φ.vars` does not change `simplifyRestrict ρ φ`. -/
theorem simplifyRestrict_update_of_not_mem_vars (ρ : PartialAssignment (Fin n))
    {φ : DMFormula n} {i : Fin n} (hi : i ∉ φ.vars) (x : Option Bool) :
    simplifyRestrict (update ρ i x) φ = simplifyRestrict ρ φ :=
  simplifyRestrict_eq_of_vars_eq fun k hk => by
    simp [Function.update, show k ≠ i from fun hki => hi (hki ▸ hk)]

end Cslib.Circuits.Formula.Hastad
