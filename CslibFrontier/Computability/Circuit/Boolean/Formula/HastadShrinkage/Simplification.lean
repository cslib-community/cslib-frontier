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

@[expose] public section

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
def eval : DMFormula n → BitString n → Bool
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
def leafSize : DMFormula n → ℕ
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
def nodeSize : DMFormula n → ℕ
  | const _ => 1
  | lit _ _ => 1
  | and φ₁ φ₂ => 1 + φ₁.nodeSize + φ₂.nodeSize
  | or φ₁ φ₂ => 1 + φ₁.nodeSize + φ₂.nodeSize

@[simp] theorem nodeSize_const (b : Bool) : (const b : DMFormula n).nodeSize = 1 := rfl
@[simp] theorem nodeSize_lit (i : Fin n) (neg : Bool) :
    (lit i neg : DMFormula n).nodeSize = 1 := rfl
@[simp] theorem nodeSize_and (φ₁ φ₂ : DMFormula n) :
    (and φ₁ φ₂).nodeSize = 1 + φ₁.nodeSize + φ₂.nodeSize := rfl
@[simp] theorem nodeSize_or (φ₁ φ₂ : DMFormula n) :
    (or φ₁ φ₂).nodeSize = 1 + φ₁.nodeSize + φ₂.nodeSize := rfl

theorem one_le_nodeSize (φ : DMFormula n) : 1 ≤ φ.nodeSize := by
  cases φ <;> simp <;> omega

/-- Variables appearing at leaves of `φ`. -/
def vars : DMFormula n → Finset (Fin n)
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
def NoConst : DMFormula n → Prop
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
def IsConstOrNoConst (φ : DMFormula n) : Prop :=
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
def IsReduced : DMFormula n → Prop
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
def dual : DMFormula n → DMFormula n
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

@[simp] theorem nodeSize_dual (φ : DMFormula n) : φ.dual.nodeSize = φ.nodeSize := by
  induction φ <;> simp [*]

/-- Helper indicator for `.or` nodes, used to strictly decrease induction rank on De Morgan dual. -/
def isOrNat : DMFormula n → ℕ
  | or _ _ => 1
  | _ => 0

theorem isOrNat_le (φ : DMFormula n) : φ.isOrNat ≤ 1 := by
  cases φ <;> simp [isOrNat]

/-- Auxiliary induction measure that decreases both for proper subformulas and from `.or φ₁ φ₂`
to `.and φ₁.dual φ₂.dual`. -/
def rank (φ : DMFormula n) : ℕ :=
  2 * (φ.leafSize + φ.nodeSize) + φ.isOrNat

theorem rank_and_dual_lt_or (φ₁ φ₂ : DMFormula n) :
    (and φ₁.dual φ₂.dual).rank < (or φ₁ φ₂).rank := by
  simp [rank, isOrNat]

theorem rank_lt_of_size_lt {ψ φ : DMFormula n}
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

theorem IsReduced.dual {φ : DMFormula n} (hφ : φ.IsReduced) : φ.dual.IsReduced := by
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
def toFormula : DMFormula n → Formula signature n
  | const b => Formula.const b
  | lit i false => Formula.input i
  | lit i true => (Formula.input i).not
  | and φ₁ φ₂ => φ₁.toFormula.and φ₂.toFormula
  | or φ₁ φ₂ => φ₁.toFormula.or φ₂.toFormula

theorem eval_toFormula (φ : DMFormula n) (x : BitString n) :
    φ.toFormula.eval interpretation x = φ.eval x := by
  induction φ with
  | const b => simp [toFormula]
  | lit i neg => cases neg <;> simp [toFormula]
  | and _ _ ih₁ ih₂ => simp [toFormula, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [toFormula, ih₁, ih₂]

theorem leafSize_toFormula (φ : DMFormula n) : φ.toFormula.leafSize = φ.leafSize := by
  induction φ with
  | const _ => simp [toFormula]
  | lit _ neg => cases neg <;> simp [toFormula]
  | and _ _ ih₁ ih₂ => simp [toFormula, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [toFormula, ih₁, ih₂]

/-- Constant-propagating conjunction helper. -/
def mkAndConst (φ ψ : DMFormula n) : DMFormula n :=
  match φ with
  | const false => const false
  | const true => ψ
  | _ =>
    match ψ with
    | const false => const false
    | const true => φ
    | _ => and φ ψ

/-- Constant-propagating disjunction helper. -/
def mkOrConst (φ ψ : DMFormula n) : DMFormula n :=
  match φ with
  | const true => const true
  | const false => ψ
  | _ =>
    match ψ with
    | const true => const true
    | const false => φ
    | _ => or φ ψ

theorem eval_mkAndConst (φ ψ : DMFormula n) (x : BitString n) :
    (mkAndConst φ ψ).eval x = (φ.eval x && ψ.eval x) := by
  cases φ with
  | const b => cases b <;> simp [mkAndConst]
  | lit _ _ | and _ _ | or _ _ =>
    cases ψ with
    | const b₂ => cases b₂ <;> simp [mkAndConst]
    | lit _ _ | and _ _ | or _ _ => rfl

theorem eval_mkOrConst (φ ψ : DMFormula n) (x : BitString n) :
    (mkOrConst φ ψ).eval x = (φ.eval x || ψ.eval x) := by
  cases φ with
  | const b => cases b <;> simp [mkOrConst]
  | lit _ _ | and _ _ | or _ _ =>
    cases ψ with
    | const b₂ => cases b₂ <;> simp [mkOrConst]
    | lit _ _ | and _ _ | or _ _ => rfl

theorem leafSize_mkAndConst_le (φ ψ : DMFormula n) :
    (mkAndConst φ ψ).leafSize ≤ φ.leafSize + ψ.leafSize := by
  cases φ with
  | const b => cases b <;> simp [mkAndConst]
  | lit _ _ | and _ _ | or _ _ =>
    cases ψ with
    | const b₂ => cases b₂ <;> simp [mkAndConst]
    | lit _ _ | and _ _ | or _ _ => simp [mkAndConst]

theorem leafSize_mkOrConst_le (φ ψ : DMFormula n) :
    (mkOrConst φ ψ).leafSize ≤ φ.leafSize + ψ.leafSize := by
  cases φ with
  | const b => cases b <;> simp [mkOrConst]
  | lit _ _ | and _ _ | or _ _ =>
    cases ψ with
    | const b₂ => cases b₂ <;> simp [mkOrConst]
    | lit _ _ | and _ _ | or _ _ => simp [mkOrConst]

theorem IsConstOrNoConst.mkAndConst {φ ψ : DMFormula n}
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

theorem IsConstOrNoConst.mkOrConst {φ ψ : DMFormula n}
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
def ofFormulaAux : Formula signature n → Bool → DMFormula n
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

theorem eval_ofFormulaAux (F : Formula signature n) (neg : Bool) (x : BitString n) :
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

theorem leafSize_ofFormulaAux_le (F : Formula signature n) (neg : Bool) :
    (ofFormulaAux F neg).leafSize ≤ F.leafSize := by
  induction F generalizing neg with
  | input _ => simp [ofFormulaAux]
  | gate op args ih =>
    cases op with
    | const _ => simp [ofFormulaAux]
    | not =>
      simpa [ofFormulaAux, Formula.leafSize, Fin.sum_univ_one] using ih 0 (!neg)
    | and =>
      cases neg <;> simp only [ofFormulaAux, Formula.leafSize, Fin.sum_univ_two]
      · exact (leafSize_mkAndConst_le _ _).trans (Nat.add_le_add (ih 0 false) (ih 1 false))
      · exact (leafSize_mkOrConst_le _ _).trans (Nat.add_le_add (ih 0 true) (ih 1 true))
    | or =>
      cases neg <;> simp only [ofFormulaAux, Formula.leafSize, Fin.sum_univ_two]
      · exact (leafSize_mkOrConst_le _ _).trans (Nat.add_le_add (ih 0 false) (ih 1 false))
      · exact (leafSize_mkAndConst_le _ _).trans (Nat.add_le_add (ih 0 true) (ih 1 true))

theorem leafSize_ofFormula_le (F : Formula signature n) :
    (ofFormula F).leafSize ≤ F.leafSize :=
  leafSize_ofFormulaAux_le F false

theorem isConstOrNoConst_ofFormulaAux (F : Formula signature n) (neg : Bool) :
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
def single (i : Fin n) (b : Bool) : PartialAssignment (Fin n) :=
  update PartialAssignment.empty i (some b)

@[simp] theorem single_self (i : Fin n) (b : Bool) : single i b i = some b := by
  simp [single]

@[simp] theorem single_of_ne {i j : Fin n} (h : j ≠ i) (b : Bool) : single i b j = none := by
  simp [single, h]

/-- Two partial assignments are compatible if they never assign opposite constants to the same
variable [Hastad1998, Section 3]. -/
def Compatible (ρ₁ ρ₂ : PartialAssignment (Fin n)) : Prop :=
  ∀ i b₁ b₂, ρ₁ i = some b₁ → ρ₂ i = some b₂ → b₁ = b₂

/-- Combined partial assignment `ρ₁ ∘ ρ₂` fixing every variable fixed by either `ρ₁` or `ρ₂`. -/
def union (ρ₁ ρ₂ : PartialAssignment (Fin n)) : PartialAssignment (Fin n) :=
  fun i => (ρ₁ i).or (ρ₂ i)

@[simp] theorem union_apply (ρ₁ ρ₂ : PartialAssignment (Fin n)) (i : Fin n) :
    union ρ₁ ρ₂ i = (ρ₁ i).or (ρ₂ i) :=
  rfl

theorem Compatible.symm {ρ₁ ρ₂ : PartialAssignment (Fin n)} (h : Compatible ρ₁ ρ₂) :
    Compatible ρ₂ ρ₁ :=
  fun i b₂ b₁ h₂ h₁ => (h i b₁ b₂ h₁ h₂).symm

theorem compatible_single_iff {i : Fin n} {b : Bool} {ρ : PartialAssignment (Fin n)} :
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

theorem compatible_single_of_eq_some {i : Fin n} {b : Bool} {ρ : PartialAssignment (Fin n)}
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

theorem union_assoc (ρ₁ ρ₂ ρ₃ : PartialAssignment (Fin n)) :
    union (union ρ₁ ρ₂) ρ₃ = union ρ₁ (union ρ₂ ρ₃) := by
  funext i
  simp only [union_apply]
  cases ρ₁ i <;> cases ρ₂ i <;> cases ρ₃ i <;> rfl

@[simp] theorem union_self (ρ : PartialAssignment (Fin n)) : union ρ ρ = ρ := by
  funext i; simp only [union_apply]; cases ρ i <;> rfl

@[simp] theorem empty_union (ρ : PartialAssignment (Fin n)) :
    union PartialAssignment.empty ρ = ρ :=
  rfl

@[simp] theorem union_empty (ρ : PartialAssignment (Fin n)) :
    union ρ PartialAssignment.empty = ρ := by
  funext i; simp only [union_apply]; cases ρ i <;> rfl

theorem union_single_of_eq_some {ρ : PartialAssignment (Fin n)} {i : Fin n} {b : Bool}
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

theorem Compatible.union_left {ρ₁ ρ₂ ρ₃ : PartialAssignment (Fin n)}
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

theorem Compatible.union_right {ρ₁ ρ₂ ρ₃ : PartialAssignment (Fin n)}
    (h₁₂ : Compatible ρ₁ ρ₂) (h₁₃ : Compatible ρ₁ ρ₃) : Compatible ρ₁ (union ρ₂ ρ₃) :=
  (Compatible.union_left h₁₂.symm h₁₃.symm).symm

theorem Compatible.fill_union {ρ₁ ρ₂ : PartialAssignment (Fin n)} (_h : Compatible ρ₁ ρ₂)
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

/-- Conjunction combining helper applying constant propagation and the one-variable rule. -/
def combineAnd (rec_fn : PartialAssignment (Fin n) → (φ : DMFormula n) →
      { ψ : DMFormula n // ψ.leafSize ≤ φ.leafSize ∧ ψ.nodeSize ≤ φ.nodeSize })
    (ψ₁ ψ₂ : DMFormula n) : DMFormula n :=
  match ψ₁ with
  | .const false => .const false
  | .const true => ψ₂
  | .lit i neg =>
    match ψ₂ with
    | .const false => .const false
    | .const true => .lit i neg
    | _ =>
      match (rec_fn (single i (!neg)) ψ₂).val with
      | .const false => .const false
      | .const true => .lit i neg
      | ψ₂' => .and (.lit i neg) ψ₂'
  | _ =>
    match ψ₂ with
    | .const false => .const false
    | .const true => ψ₁
    | .lit j neg =>
      match (rec_fn (single j (!neg)) ψ₁).val with
      | .const false => .const false
      | .const true => .lit j neg
      | ψ₁' => .and ψ₁' (.lit j neg)
    | _ => .and ψ₁ ψ₂

/-- Disjunction combining helper applying constant propagation and the one-variable rule. -/
def combineOr (rec_fn : PartialAssignment (Fin n) → (φ : DMFormula n) →
      { ψ : DMFormula n // ψ.leafSize ≤ φ.leafSize ∧ ψ.nodeSize ≤ φ.nodeSize })
    (ψ₁ ψ₂ : DMFormula n) : DMFormula n :=
  match ψ₁ with
  | .const true => .const true
  | .const false => ψ₂
  | .lit i neg =>
    match ψ₂ with
    | .const true => .const true
    | .const false => .lit i neg
    | _ =>
      match (rec_fn (single i neg) ψ₂).val with
      | .const true => .const true
      | .const false => .lit i neg
      | ψ₂' => .or (.lit i neg) ψ₂'
  | _ =>
    match ψ₂ with
    | .const true => .const true
    | .const false => ψ₁
    | .lit j neg =>
      match (rec_fn (single j neg) ψ₁).val with
      | .const true => .const true
      | .const false => .lit j neg
      | ψ₁' => .or ψ₁' (.lit j neg)
    | _ => .or ψ₁ ψ₂

theorem combineAnd_bounds
    (rec_fn : PartialAssignment (Fin n) → (φ : DMFormula n) →
      { ψ : DMFormula n // ψ.leafSize ≤ φ.leafSize ∧ ψ.nodeSize ≤ φ.nodeSize })
    (ψ₁ ψ₂ : DMFormula n) :
    (combineAnd rec_fn ψ₁ ψ₂).leafSize ≤ ψ₁.leafSize + ψ₂.leafSize ∧
      (combineAnd rec_fn ψ₁ ψ₂).nodeSize ≤ 1 + ψ₁.nodeSize + ψ₂.nodeSize := by
  have hnw : 1 ≤ ψ₁.nodeSize := ψ₁.one_le_nodeSize
  have hnw2 : 1 ≤ ψ₂.nodeSize := ψ₂.one_le_nodeSize
  cases ψ₁ with
  | const b₁ => cases b₁ with
    | false => simp only [combineAnd, DMFormula.leafSize_const, DMFormula.nodeSize_const]; omega
    | true => simp only [combineAnd, DMFormula.leafSize_const, DMFormula.nodeSize_const]; omega
  | lit i neg₁ => cases ψ₂ with
    | const b₂ => cases b₂ with
      | false => simp only [combineAnd, DMFormula.leafSize_const, DMFormula.nodeSize_const]; omega
      | true => simp only [combineAnd, DMFormula.leafSize_const, DMFormula.nodeSize_lit,
          DMFormula.nodeSize_const]; omega
    | lit j neg₂ =>
      simp only [combineAnd]
      rcases rec_fn (single i (!neg₁)) (.lit j neg₂) with ⟨v, hv₁, hv₂⟩
      cases v with
      | const b => cases b <;> simp
      | lit _ _ => simp
      | and _ _ | or _ _ => simp at hv₁ hv₂ ⊢; omega
    | and a b =>
      simp only [combineAnd]
      rcases rec_fn (single i (!neg₁)) (.and a b) with ⟨v, hv₁, hv₂⟩
      cases v with
      | const c => cases c <;> simp <;> omega
      | lit _ _ | and _ _ | or _ _ => simp at hv₁ hv₂ ⊢; omega
    | or a b =>
      simp only [combineAnd]
      rcases rec_fn (single i (!neg₁)) (.or a b) with ⟨v, hv₁, hv₂⟩
      cases v with
      | const c => cases c <;> simp <;> omega
      | lit _ _ | and _ _ | or _ _ => simp at hv₁ hv₂ ⊢; omega
  | and a₁ b₁ => cases ψ₂ with
    | const b₂ => cases b₂ with
      | false => simp only [combineAnd, DMFormula.leafSize_const, DMFormula.nodeSize_const]; omega
      | true => simp only [combineAnd, DMFormula.leafSize_const, DMFormula.nodeSize_const]; omega
    | lit j neg₂ =>
      simp only [combineAnd]
      rcases rec_fn (single j (!neg₂)) (.and a₁ b₁) with ⟨v, hv₁, hv₂⟩
      cases v with
      | const c => cases c <;> simp
      | lit _ _ | and _ _ | or _ _ => simp at hv₁ hv₂ ⊢; omega
    | and _ _ | or _ _ => simp [combineAnd]
  | or a₁ b₁ => cases ψ₂ with
    | const b₂ => cases b₂ with
      | false => simp only [combineAnd, DMFormula.leafSize_const, DMFormula.nodeSize_const]; omega
      | true => simp only [combineAnd, DMFormula.leafSize_const, DMFormula.nodeSize_const]; omega
    | lit j neg₂ =>
      simp only [combineAnd]
      rcases rec_fn (single j (!neg₂)) (.or a₁ b₁) with ⟨v, hv₁, hv₂⟩
      cases v with
      | const c => cases c <;> simp
      | lit _ _ | and _ _ | or _ _ => simp at hv₁ hv₂ ⊢; omega
    | and _ _ | or _ _ => simp [combineAnd]

theorem combineOr_bounds
    (rec_fn : PartialAssignment (Fin n) → (φ : DMFormula n) →
      { ψ : DMFormula n // ψ.leafSize ≤ φ.leafSize ∧ ψ.nodeSize ≤ φ.nodeSize })
    (ψ₁ ψ₂ : DMFormula n) :
    (combineOr rec_fn ψ₁ ψ₂).leafSize ≤ ψ₁.leafSize + ψ₂.leafSize ∧
      (combineOr rec_fn ψ₁ ψ₂).nodeSize ≤ 1 + ψ₁.nodeSize + ψ₂.nodeSize := by
  have hnw : 1 ≤ ψ₁.nodeSize := ψ₁.one_le_nodeSize
  have hnw2 : 1 ≤ ψ₂.nodeSize := ψ₂.one_le_nodeSize
  cases ψ₁ with
  | const b₁ => cases b₁ with
    | false => simp only [combineOr, DMFormula.leafSize_const, DMFormula.nodeSize_const]; omega
    | true => simp only [combineOr, DMFormula.leafSize_const, DMFormula.nodeSize_const]; omega
  | lit i neg₁ => cases ψ₂ with
    | const b₂ => cases b₂ with
      | false => simp only [combineOr, DMFormula.leafSize_const, DMFormula.nodeSize_lit,
          DMFormula.nodeSize_const]; omega
      | true => simp only [combineOr, DMFormula.leafSize_const, DMFormula.nodeSize_const]; omega
    | lit j neg₂ =>
      simp only [combineOr]
      rcases rec_fn (single i neg₁) (.lit j neg₂) with ⟨v, hv₁, hv₂⟩
      cases v with
      | const b => cases b <;> simp
      | lit _ _ => simp
      | and _ _ | or _ _ => simp at hv₁ hv₂ ⊢; omega
    | and a b =>
      simp only [combineOr]
      rcases rec_fn (single i neg₁) (.and a b) with ⟨v, hv₁, hv₂⟩
      cases v with
      | const c => cases c <;> simp <;> omega
      | lit _ _ | and _ _ | or _ _ => simp at hv₁ hv₂ ⊢; omega
    | or a b =>
      simp only [combineOr]
      rcases rec_fn (single i neg₁) (.or a b) with ⟨v, hv₁, hv₂⟩
      cases v with
      | const c => cases c <;> simp <;> omega
      | lit _ _ | and _ _ | or _ _ => simp at hv₁ hv₂ ⊢; omega
  | and a₁ b₁ => cases ψ₂ with
    | const b₂ => cases b₂ with
      | false => simp only [combineOr, DMFormula.leafSize_const, DMFormula.nodeSize_const]; omega
      | true => simp only [combineOr, DMFormula.leafSize_const, DMFormula.nodeSize_const]; omega
    | lit j neg₂ =>
      simp only [combineOr]
      rcases rec_fn (single j neg₂) (.and a₁ b₁) with ⟨v, hv₁, hv₂⟩
      cases v with
      | const c => cases c <;> simp
      | lit _ _ | and _ _ | or _ _ => simp at hv₁ hv₂ ⊢; omega
    | and _ _ | or _ _ => simp [combineOr]
  | or a₁ b₁ => cases ψ₂ with
    | const b₂ => cases b₂ with
      | false => simp only [combineOr, DMFormula.leafSize_const, DMFormula.nodeSize_const]; omega
      | true => simp only [combineOr, DMFormula.leafSize_const, DMFormula.nodeSize_const]; omega
    | lit j neg₂ =>
      simp only [combineOr]
      rcases rec_fn (single j neg₂) (.or a₁ b₁) with ⟨v, hv₁, hv₂⟩
      cases v with
      | const c => cases c <;> simp
      | lit _ _ | and _ _ | or _ _ => simp at hv₁ hv₂ ⊢; omega
    | and _ _ | or _ _ => simp [combineOr]

/-- Håstad's restriction-simplification returning the simplified formula bundled with its size
bounds so well-founded recursion on `leafSize + nodeSize` is unconditional. -/
def simplifyRestrictAux (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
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
    ⟨combineAnd recFn r₁.val r₂.val,
      (combineAnd_bounds recFn r₁.val r₂.val).1.trans (Nat.add_le_add r₁.property.1 r₂.property.1),
      (combineAnd_bounds recFn r₁.val r₂.val).2.trans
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
    ⟨combineOr recFn r₁.val r₂.val,
      (combineOr_bounds recFn r₁.val r₂.val).1.trans (Nat.add_le_add r₁.property.1 r₂.property.1),
      (combineOr_bounds recFn r₁.val r₂.val).2.trans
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

theorem nodeSize_simplifyRestrict_le (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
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
  split_ifs
  rfl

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
  unfold simplifyRestrict
  conv_lhs => rw [simplifyRestrictAux]
  dsimp only [combineAnd]
  set r₁ := simplifyRestrictAux ρ φ₁
  set r₂ := simplifyRestrictAux ρ φ₂
  have h₁ := r₁.property
  have h₂ := r₂.property
  have hn₁ := φ₁.one_le_nodeSize
  have hn₂ := φ₂.one_le_nodeSize
  have hlt₁ : r₁.val.leafSize + r₁.val.nodeSize <
      φ₁.leafSize + φ₂.leafSize + (1 + φ₁.nodeSize + φ₂.nodeSize) := by omega
  have hlt₂ : r₂.val.leafSize + r₂.val.nodeSize <
      φ₁.leafSize + φ₂.leafSize + (1 + φ₁.nodeSize + φ₂.nodeSize) := by omega
  cases hr₁ : r₁.val with
  | const b₁ => cases b₁ <;> rfl
  | lit i neg₁ =>
    cases hr₂ : r₂.val with
    | const b₂ => cases b₂ <;> rfl
    | lit _ _ | and _ _ | or _ _ =>
      have hr := recFn_eq_of_lt (single i (!neg₁)) r₂.val hlt₂
      rw [hr₂] at hr
      unfold simplifyRestrict at hr
      simp only [hr]
  | and _ _ | or _ _ =>
    cases hr₂ : r₂.val with
    | const b₂ => cases b₂ <;> rfl
    | lit j neg₂ =>
      have hr := recFn_eq_of_lt (single j (!neg₂)) r₁.val hlt₁
      rw [hr₁] at hr
      unfold simplifyRestrict at hr
      simp only [hr]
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

theorem simplifyRestrict_and_lit_nonconst_of_eq_false {ρ : PartialAssignment (Fin n)}
    {φ₁ φ₂ : DMFormula n} {i : Fin n} {neg : Bool}
    (h1 : simplifyRestrict ρ φ₁ = .lit i neg) (hne : ∀ b, simplifyRestrict ρ φ₂ ≠ .const b)
    (h3 : simplifyRestrict (single i (!neg)) (simplifyRestrict ρ φ₂) = .const false) :
    simplifyRestrict ρ (.and φ₁ φ₂) = .const false := by
  rw [simplifyRestrict_and_lit_nonconst h1 hne, h3]

theorem simplifyRestrict_and_lit_nonconst_of_eq_true {ρ : PartialAssignment (Fin n)}
    {φ₁ φ₂ : DMFormula n} {i : Fin n} {neg : Bool}
    (h1 : simplifyRestrict ρ φ₁ = .lit i neg) (hne : ∀ b, simplifyRestrict ρ φ₂ ≠ .const b)
    (h3 : simplifyRestrict (single i (!neg)) (simplifyRestrict ρ φ₂) = .const true) :
    simplifyRestrict ρ (.and φ₁ φ₂) = .lit i neg := by
  rw [simplifyRestrict_and_lit_nonconst h1 hne, h3]

theorem simplifyRestrict_and_lit_nonconst_of_ne_const {ρ : PartialAssignment (Fin n)}
    {φ₁ φ₂ : DMFormula n} {i : Fin n} {neg : Bool}
    (h1 : simplifyRestrict ρ φ₁ = .lit i neg) (hne : ∀ b, simplifyRestrict ρ φ₂ ≠ .const b)
    (h3 : ∀ b, simplifyRestrict (single i (!neg)) (simplifyRestrict ρ φ₂) ≠ .const b) :
    simplifyRestrict ρ (.and φ₁ φ₂) =
      .and (.lit i neg) (simplifyRestrict (single i (!neg)) (simplifyRestrict ρ φ₂)) := by
  rw [simplifyRestrict_and_lit_nonconst h1 hne]
  cases hu : simplifyRestrict (single i (!neg)) (simplifyRestrict ρ φ₂) with
  | const b => exact absurd hu (h3 b)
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

theorem simplifyRestrict_and_nonconst_lit_of_eq_false {ρ : PartialAssignment (Fin n)}
    {φ₁ φ₂ : DMFormula n} {j : Fin n} {neg : Bool}
    (hne : ∀ b, simplifyRestrict ρ φ₁ ≠ .const b)
    (hnl : ∀ i neg₁, simplifyRestrict ρ φ₁ ≠ .lit i neg₁)
    (h2 : simplifyRestrict ρ φ₂ = .lit j neg)
    (h3 : simplifyRestrict (single j (!neg)) (simplifyRestrict ρ φ₁) = .const false) :
    simplifyRestrict ρ (.and φ₁ φ₂) = .const false := by
  rw [simplifyRestrict_and_nonconst_lit hne hnl h2, h3]

theorem simplifyRestrict_and_nonconst_lit_of_eq_true {ρ : PartialAssignment (Fin n)}
    {φ₁ φ₂ : DMFormula n} {j : Fin n} {neg : Bool}
    (hne : ∀ b, simplifyRestrict ρ φ₁ ≠ .const b)
    (hnl : ∀ i neg₁, simplifyRestrict ρ φ₁ ≠ .lit i neg₁)
    (h2 : simplifyRestrict ρ φ₂ = .lit j neg)
    (h3 : simplifyRestrict (single j (!neg)) (simplifyRestrict ρ φ₁) = .const true) :
    simplifyRestrict ρ (.and φ₁ φ₂) = .lit j neg := by
  rw [simplifyRestrict_and_nonconst_lit hne hnl h2, h3]

theorem simplifyRestrict_and_nonconst_lit_of_ne_const {ρ : PartialAssignment (Fin n)}
    {φ₁ φ₂ : DMFormula n} {j : Fin n} {neg : Bool}
    (hne : ∀ b, simplifyRestrict ρ φ₁ ≠ .const b)
    (hnl : ∀ i neg₁, simplifyRestrict ρ φ₁ ≠ .lit i neg₁)
    (h2 : simplifyRestrict ρ φ₂ = .lit j neg)
    (h3 : ∀ b, simplifyRestrict (single j (!neg)) (simplifyRestrict ρ φ₁) ≠ .const b) :
    simplifyRestrict ρ (.and φ₁ φ₂) =
      .and (simplifyRestrict (single j (!neg)) (simplifyRestrict ρ φ₁)) (.lit j neg) := by
  rw [simplifyRestrict_and_nonconst_lit hne hnl h2]
  cases hu : simplifyRestrict (single j (!neg)) (simplifyRestrict ρ φ₁) with
  | const b => exact absurd hu (h3 b)
  | lit _ _ | and _ _ | or _ _ => rfl

theorem simplifyRestrict_and_of_nonconst_nonlit {ρ : PartialAssignment (Fin n)}
    {φ₁ φ₂ : DMFormula n}
    (hc₁ : ∀ b, simplifyRestrict ρ φ₁ ≠ .const b)
    (hl₁ : ∀ i n₁, simplifyRestrict ρ φ₁ ≠ .lit i n₁)
    (hc₂ : ∀ b, simplifyRestrict ρ φ₂ ≠ .const b)
    (hl₂ : ∀ j n₂, simplifyRestrict ρ φ₂ ≠ .lit j n₂) :
    simplifyRestrict ρ (.and φ₁ φ₂) =
      .and (simplifyRestrict ρ φ₁) (simplifyRestrict ρ φ₂) := by
  rw [simplifyRestrict_and]
  cases h1 : simplifyRestrict ρ φ₁ with
  | const b => exact absurd h1 (hc₁ b)
  | lit i n₁ => exact absurd h1 (hl₁ i n₁)
  | and _ _ | or _ _ =>
    cases h2 : simplifyRestrict ρ φ₂ with
    | const b => exact absurd h2 (hc₂ b)
    | lit j n₂ => exact absurd h2 (hl₂ j n₂)
    | and _ _ | or _ _ => rfl

theorem simplifyRestrict_or (ρ : PartialAssignment (Fin n)) (φ₁ φ₂ : DMFormula n) :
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
  unfold simplifyRestrict
  conv_lhs => rw [simplifyRestrictAux]
  dsimp only [combineOr]
  set r₁ := simplifyRestrictAux ρ φ₁
  set r₂ := simplifyRestrictAux ρ φ₂
  have h₁ := r₁.property
  have h₂ := r₂.property
  have hn₁ := φ₁.one_le_nodeSize
  have hn₂ := φ₂.one_le_nodeSize
  have hlt₁ : r₁.val.leafSize + r₁.val.nodeSize <
      φ₁.leafSize + φ₂.leafSize + (1 + φ₁.nodeSize + φ₂.nodeSize) := by omega
  have hlt₂ : r₂.val.leafSize + r₂.val.nodeSize <
      φ₁.leafSize + φ₂.leafSize + (1 + φ₁.nodeSize + φ₂.nodeSize) := by omega
  cases hr₁ : r₁.val with
  | const b₁ => cases b₁ <;> rfl
  | lit i neg₁ =>
    cases hr₂ : r₂.val with
    | const b₂ => cases b₂ <;> rfl
    | lit _ _ | and _ _ | or _ _ =>
      have hr := recFn_eq_of_lt (single i neg₁) r₂.val hlt₂
      rw [hr₂] at hr
      unfold simplifyRestrict at hr
      simp only [hr]
  | and _ _ | or _ _ =>
    cases hr₂ : r₂.val with
    | const b₂ => cases b₂ <;> rfl
    | lit j neg₂ =>
      have hr := recFn_eq_of_lt (single j neg₂) r₁.val hlt₁
      rw [hr₁] at hr
      unfold simplifyRestrict at hr
      simp only [hr]
    | and _ _ | or _ _ => rfl

@[simp] theorem simplifyRestrict_dual (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
    simplifyRestrict ρ φ.dual = (simplifyRestrict ρ φ).dual := by
  induction hN : φ.leafSize + φ.nodeSize using Nat.strong_induction_on generalizing ρ φ with
  | _ N ih =>
    cases φ with
    | const b => simp
    | lit i neg =>
      cases hρ : ρ i with
      | none => simp [hρ]
      | some b => cases b <;> cases neg <;> simp [hρ]
    | and φ₁ φ₂ =>
      have ih₁ : simplifyRestrict ρ φ₁.dual = (simplifyRestrict ρ φ₁).dual := by
        apply ih _ _ ρ φ₁ rfl
        have := φ₂.one_le_nodeSize
        simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and] at hN; omega
      have ih₂ : simplifyRestrict ρ φ₂.dual = (simplifyRestrict ρ φ₂).dual := by
        apply ih _ _ ρ φ₂ rfl
        have := φ₁.one_le_nodeSize
        simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and] at hN; omega
      have hψ₁_sz : (simplifyRestrict ρ φ₁).leafSize + (simplifyRestrict ρ φ₁).nodeSize < N := by
        have := leafSize_simplifyRestrict_le ρ φ₁
        have := nodeSize_simplifyRestrict_le ρ φ₁
        have := φ₂.one_le_nodeSize
        simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and] at hN; omega
      have hψ₂_sz : (simplifyRestrict ρ φ₂).leafSize + (simplifyRestrict ρ φ₂).nodeSize < N := by
        have := leafSize_simplifyRestrict_le ρ φ₂
        have := nodeSize_simplifyRestrict_le ρ φ₂
        have := φ₁.one_le_nodeSize
        simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and] at hN; omega
      rw [DMFormula.dual_and, simplifyRestrict_or, simplifyRestrict_and, ih₁, ih₂]
      cases h1 : simplifyRestrict ρ φ₁ with
      | const b₁ => cases b₁ <;> simp
      | lit i neg₁ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => cases b₂ <;> simp
        | lit _ _ | and _ _ | or _ _ =>
          have ih2' := ih _ hψ₂_sz (single i (!neg₁)) (simplifyRestrict ρ φ₂) rfl
          dsimp only [combineOr, combineAnd]
          rw [h2] at ih2'
          simp only [DMFormula.dual_lit, DMFormula.dual_and, DMFormula.dual_or] at ih2' ⊢
          rw [ih2', ← h2]
          cases simplifyRestrict (single i (!neg₁)) (simplifyRestrict ρ φ₂) with
          | const c => cases c <;> simp
          | lit _ _ | and _ _ | or _ _ => simp
      | and a b | or a b => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => cases b₂ <;> simp
        | lit j neg₂ =>
          have ih1' := ih _ hψ₁_sz (single j (!neg₂)) (simplifyRestrict ρ φ₁) rfl
          dsimp only [combineOr, combineAnd]
          rw [h1] at ih1'
          simp only [DMFormula.dual_lit, DMFormula.dual_and, DMFormula.dual_or] at ih1' ⊢
          rw [ih1', ← h1]
          cases simplifyRestrict (single j (!neg₂)) (simplifyRestrict ρ φ₁) with
          | const c => cases c <;> simp
          | lit _ _ | and _ _ | or _ _ => simp
        | and _ _ | or _ _ => simp
    | or φ₁ φ₂ =>
      have ih₁ : simplifyRestrict ρ φ₁.dual = (simplifyRestrict ρ φ₁).dual := by
        apply ih _ _ ρ φ₁ rfl
        have := φ₂.one_le_nodeSize
        simp only [DMFormula.leafSize_or, DMFormula.nodeSize_or] at hN; omega
      have ih₂ : simplifyRestrict ρ φ₂.dual = (simplifyRestrict ρ φ₂).dual := by
        apply ih _ _ ρ φ₂ rfl
        have := φ₁.one_le_nodeSize
        simp only [DMFormula.leafSize_or, DMFormula.nodeSize_or] at hN; omega
      have hψ₁_sz : (simplifyRestrict ρ φ₁).leafSize + (simplifyRestrict ρ φ₁).nodeSize < N := by
        have := leafSize_simplifyRestrict_le ρ φ₁
        have := nodeSize_simplifyRestrict_le ρ φ₁
        have := φ₂.one_le_nodeSize
        simp only [DMFormula.leafSize_or, DMFormula.nodeSize_or] at hN; omega
      have hψ₂_sz : (simplifyRestrict ρ φ₂).leafSize + (simplifyRestrict ρ φ₂).nodeSize < N := by
        have := leafSize_simplifyRestrict_le ρ φ₂
        have := nodeSize_simplifyRestrict_le ρ φ₂
        have := φ₁.one_le_nodeSize
        simp only [DMFormula.leafSize_or, DMFormula.nodeSize_or] at hN; omega
      rw [DMFormula.dual_or, simplifyRestrict_and, simplifyRestrict_or, ih₁, ih₂]
      cases h1 : simplifyRestrict ρ φ₁ with
      | const b₁ => cases b₁ <;> simp
      | lit i neg₁ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => cases b₂ <;> simp
        | lit _ _ | and _ _ | or _ _ =>
          have ih2' := ih _ hψ₂_sz (single i neg₁) (simplifyRestrict ρ φ₂) rfl
          dsimp only [combineAnd, combineOr]
          rw [h2] at ih2'
          simp only [DMFormula.dual_lit, DMFormula.dual_and, DMFormula.dual_or,
            Bool.not_not] at ih2' ⊢
          rw [ih2', ← h2]
          cases simplifyRestrict (single i neg₁) (simplifyRestrict ρ φ₂) with
          | const c => cases c <;> simp
          | lit _ _ | and _ _ | or _ _ => simp
      | and a b | or a b => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => cases b₂ <;> simp
        | lit j neg₂ =>
          have ih1' := ih _ hψ₁_sz (single j neg₂) (simplifyRestrict ρ φ₁) rfl
          dsimp only [combineAnd, combineOr]
          rw [h1] at ih1'
          simp only [DMFormula.dual_lit, DMFormula.dual_and, DMFormula.dual_or,
            Bool.not_not] at ih1' ⊢
          rw [ih1', ← h1]
          cases simplifyRestrict (single j neg₂) (simplifyRestrict ρ φ₁) with
          | const c => cases c <;> simp
          | lit _ _ | and _ _ | or _ _ => simp
        | and _ _ | or _ _ => simp

theorem simplifyRestrict_or_eq_dual (ρ : PartialAssignment (Fin n)) (φ₁ φ₂ : DMFormula n) :
    simplifyRestrict ρ (.or φ₁ φ₂) = (simplifyRestrict ρ (.and φ₁.dual φ₂.dual)).dual := by
  have h := simplifyRestrict_dual ρ (.or φ₁ φ₂)
  simpa [DMFormula.dual_or, DMFormula.dual_dual] using (congrArg DMFormula.dual h).symm

theorem isConstOrNoConst_simplifyRestrict (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
    (simplifyRestrict ρ φ).IsConstOrNoConst := by
  induction hN : φ.rank using Nat.strong_induction_on generalizing ρ φ with
  | _ N ih =>
    subst hN
    cases φ with
    | const b => simp [DMFormula.IsConstOrNoConst]
    | lit i neg =>
      cases hρ : ρ i with
      | none => simp [DMFormula.IsConstOrNoConst, hρ]
      | some b => simp [DMFormula.IsConstOrNoConst, hρ]
    | or φ₁ φ₂ =>
      have hand := ih _ (DMFormula.rank_and_dual_lt_or φ₁ φ₂) ρ (.and φ₁.dual φ₂.dual) rfl
      rw [simplifyRestrict_or_eq_dual]
      rcases hand with ⟨b, hb⟩ | hnc
      · rw [hb]; exact Or.inl ⟨!b, rfl⟩
      · exact Or.inr (DMFormula.noConst_dual.mpr hnc)
    | and φ₁ φ₂ =>
      have hψ₁ : (simplifyRestrict ρ φ₁).IsConstOrNoConst :=
        ih _ (DMFormula.rank_lt_of_size_lt (by
          have := φ₂.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)) ρ φ₁ rfl
      have hψ₂ : (simplifyRestrict ρ φ₂).IsConstOrNoConst :=
        ih _ (DMFormula.rank_lt_of_size_lt (by
          have := φ₁.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)) ρ φ₂ rfl
      have hψ₁_rk : (simplifyRestrict ρ φ₁).rank < (DMFormula.and φ₁ φ₂).rank :=
        DMFormula.rank_lt_of_size_lt (by
          have := leafSize_simplifyRestrict_le ρ φ₁
          have := nodeSize_simplifyRestrict_le ρ φ₁
          have := φ₂.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)
      have hψ₂_rk : (simplifyRestrict ρ φ₂).rank < (DMFormula.and φ₁ φ₂).rank :=
        DMFormula.rank_lt_of_size_lt (by
          have := leafSize_simplifyRestrict_le ρ φ₂
          have := nodeSize_simplifyRestrict_le ρ φ₂
          have := φ₁.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)
      rw [simplifyRestrict_and]
      cases h1 : simplifyRestrict ρ φ₁ with
      | const b₁ => cases b₁ with
        | false => exact Or.inl ⟨false, rfl⟩
        | true => simpa [h1] using hψ₂
      | lit i neg₁ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => cases b₂ with
          | false => exact Or.inl ⟨false, rfl⟩
          | true => exact Or.inr trivial
        | lit _ _ | and _ _ | or _ _ =>
          have h2' := ih _ hψ₂_rk (single i (!neg₁)) (simplifyRestrict ρ φ₂) rfl
          dsimp only [combineAnd]
          rw [← h2]
          cases h3 : simplifyRestrict (single i (!neg₁)) (simplifyRestrict ρ φ₂) with
          | const b => cases b with
            | false => exact Or.inl ⟨false, rfl⟩
            | true => exact Or.inr trivial
          | lit _ _ | and _ _ | or _ _ =>
            rw [h3] at h2'
            exact Or.inr ⟨trivial, h2'.noConst_of_ne_const (by intro b hb; cases hb)⟩
      | and _ _ | or _ _ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => cases b₂ with
          | false => exact Or.inl ⟨false, rfl⟩
          | true => rw [h1] at hψ₁; exact hψ₁
        | lit j neg₂ =>
          have h1' := ih _ hψ₁_rk (single j (!neg₂)) (simplifyRestrict ρ φ₁) rfl
          dsimp only [combineAnd]
          rw [← h1]
          cases h3 : simplifyRestrict (single j (!neg₂)) (simplifyRestrict ρ φ₁) with
          | const b => cases b with
            | false => exact Or.inl ⟨false, rfl⟩
            | true => exact Or.inr trivial
          | lit _ _ | and _ _ | or _ _ =>
            rw [h3] at h1'
            exact Or.inr ⟨h1'.noConst_of_ne_const (by intro b hb; cases hb), trivial⟩
        | and _ _ | or _ _ =>
          rw [h1] at hψ₁; rw [h2] at hψ₂
          exact Or.inr ⟨hψ₁.noConst_of_ne_const (by intro b hb; cases hb),
            hψ₂.noConst_of_ne_const (by intro b hb; cases hb)⟩

/-- Semantically, `simplifyRestrict ρ φ` evaluates to `φ.eval (ρ.fill x)`. -/
theorem eval_simplifyRestrict (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) (x : BitString n) :
    (simplifyRestrict ρ φ).eval x = φ.eval (ρ.fill x) := by
  induction hN : φ.rank using Nat.strong_induction_on generalizing ρ φ with
  | _ N ih =>
    subst hN
    cases φ with
    | const b => simp
    | lit i neg =>
      cases hρ : ρ i with
      | none => simp [hρ, PartialAssignment.fill_of_eq_none]
      | some b => simp [hρ, PartialAssignment.fill_of_eq_some]
    | or φ₁ φ₂ =>
      rw [simplifyRestrict_or_eq_dual, DMFormula.eval_dual]
      have hand := ih _ (DMFormula.rank_and_dual_lt_or φ₁ φ₂) ρ (.and φ₁.dual φ₂.dual) rfl
      simp [hand, Bool.not_and]
    | and φ₁ φ₂ =>
      have ih₁ : (simplifyRestrict ρ φ₁).eval x = φ₁.eval (ρ.fill x) :=
        ih _ (DMFormula.rank_lt_of_size_lt (by
          have := φ₂.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)) ρ φ₁ rfl
      have ih₂ : (simplifyRestrict ρ φ₂).eval x = φ₂.eval (ρ.fill x) :=
        ih _ (DMFormula.rank_lt_of_size_lt (by
          have := φ₁.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)) ρ φ₂ rfl
      have hψ₁_rk : (simplifyRestrict ρ φ₁).rank < (DMFormula.and φ₁ φ₂).rank :=
        DMFormula.rank_lt_of_size_lt (by
          have := leafSize_simplifyRestrict_le ρ φ₁
          have := nodeSize_simplifyRestrict_le ρ φ₁
          have := φ₂.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)
      have hψ₂_rk : (simplifyRestrict ρ φ₂).rank < (DMFormula.and φ₁ φ₂).rank :=
        DMFormula.rank_lt_of_size_lt (by
          have := leafSize_simplifyRestrict_le ρ φ₂
          have := nodeSize_simplifyRestrict_le ρ φ₂
          have := φ₁.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)
      rw [simplifyRestrict_and, DMFormula.eval_and, ← ih₁, ← ih₂]
      cases h1 : simplifyRestrict ρ φ₁ with
      | const b₁ => cases b₁ <;> simp
      | lit i neg₁ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => cases b₂ <;> simp
        | lit _ _ | and _ _ | or _ _ =>
          have ih2' := ih _ hψ₂_rk (single i (!neg₁)) (simplifyRestrict ρ φ₂) rfl
          rw [h2] at ih2'
          have hfill : (single i (!neg₁)).fill x = update x i (!neg₁) := by
            funext k; by_cases hki : k = i
            · subst hki; simp [PartialAssignment.fill]
            · simp [PartialAssignment.fill, hki]
          rw [hfill] at ih2'
          dsimp only
          by_cases hxi : x i = !neg₁
          · have hupd : update x i (!neg₁) = x := by
              funext k; by_cases hk : k = i <;> simp [hk, hxi]
            rw [hupd] at ih2'
            have hlit : (x i != neg₁) = true := by cases neg₁ <;> simp_all
            split <;> simp_all
          · have hlit : (x i != neg₁) = false := by cases neg₁ <;> cases hx : x i <;> simp_all
            split <;> simp_all
      | and _ _ | or _ _ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => cases b₂ <;> simp
        | lit j neg₂ =>
          have ih1' := ih _ hψ₁_rk (single j (!neg₂)) (simplifyRestrict ρ φ₁) rfl
          rw [h1] at ih1'
          have hfill : (single j (!neg₂)).fill x = update x j (!neg₂) := by
            funext k; by_cases hkj : k = j
            · subst hkj; simp [PartialAssignment.fill]
            · simp [PartialAssignment.fill, hkj]
          rw [hfill] at ih1'
          dsimp only
          by_cases hxj : x j = !neg₂
          · have hupd : update x j (!neg₂) = x := by
              funext k; by_cases hk : k = j <;> simp [hk, hxj]
            rw [hupd] at ih1'
            have hlit : (x j != neg₂) = true := by cases neg₂ <;> simp_all
            split <;> simp_all
          · have hlit : (x j != neg₂) = false := by cases neg₂ <;> cases hx : x j <;> simp_all
            split <;> simp_all
        | and _ _ | or _ _ => rfl

theorem vars_simplifyRestrict_subset (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
    (simplifyRestrict ρ φ).vars ⊆ φ.vars := by
  induction hN : φ.rank using Nat.strong_induction_on generalizing ρ φ with
  | _ N ih =>
    subst hN
    cases φ with
    | const _ => simp
    | lit i neg =>
      cases hρ : ρ i <;> simp [hρ]
    | or φ₁ φ₂ =>
      rw [simplifyRestrict_or_eq_dual, DMFormula.vars_dual]
      simpa using ih _ (DMFormula.rank_and_dual_lt_or φ₁ φ₂) ρ (.and φ₁.dual φ₂.dual) rfl
    | and φ₁ φ₂ =>
      have hψ₁ := ih _ (DMFormula.rank_lt_of_size_lt (by
        have := φ₂.one_le_nodeSize
        simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)) ρ φ₁ rfl
      have hψ₂ := ih _ (DMFormula.rank_lt_of_size_lt (by
        have := φ₁.one_le_nodeSize
        simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)) ρ φ₂ rfl
      have hψ₁_rk : (simplifyRestrict ρ φ₁).rank < (DMFormula.and φ₁ φ₂).rank :=
        DMFormula.rank_lt_of_size_lt (by
          have := leafSize_simplifyRestrict_le ρ φ₁
          have := nodeSize_simplifyRestrict_le ρ φ₁
          have := φ₂.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)
      have hψ₂_rk : (simplifyRestrict ρ φ₂).rank < (DMFormula.and φ₁ φ₂).rank :=
        DMFormula.rank_lt_of_size_lt (by
          have := leafSize_simplifyRestrict_le ρ φ₂
          have := nodeSize_simplifyRestrict_le ρ φ₂
          have := φ₁.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)
      rw [simplifyRestrict_and, DMFormula.vars_and]
      cases h1 : simplifyRestrict ρ φ₁ with
      | const b₁ => cases b₁ with
        | false => simp
        | true => exact hψ₂.trans subset_union_right
      | lit i neg₁ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => cases b₂ with
          | false => simp
          | true => dsimp only; rw [← h1]; exact hψ₁.trans subset_union_left
        | lit _ _ | and _ _ | or _ _ =>
          have h2' := ih _ hψ₂_rk (single i (!neg₁)) (simplifyRestrict ρ φ₂) rfl
          rw [h2] at h2' hψ₂
          dsimp only
          split
          · simp
          · rw [← h1]; exact hψ₁.trans subset_union_left
          · simp only [DMFormula.vars_and]
            refine union_subset ?_ (h2'.trans (hψ₂.trans subset_union_right))
            rw [← h1]; exact hψ₁.trans subset_union_left
      | and _ _ | or _ _ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => cases b₂ with
          | false => simp
          | true => rw [h1] at hψ₁; exact hψ₁.trans subset_union_left
        | lit j neg₂ =>
          have h1' := ih _ hψ₁_rk (single j (!neg₂)) (simplifyRestrict ρ φ₁) rfl
          rw [h1] at h1' hψ₁
          dsimp only
          split
          · simp
          · rw [← h2]; exact hψ₂.trans subset_union_right
          · simp only [DMFormula.vars_and]
            refine union_subset (h1'.trans (hψ₁.trans subset_union_left)) ?_
            rw [← h2]; exact hψ₂.trans subset_union_right
        | and _ _ | or _ _ =>
          rw [h1] at hψ₁; rw [h2] at hψ₂
          exact union_subset (hψ₁.trans subset_union_left) (hψ₂.trans subset_union_right)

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
      have ih₁ : i ∉ (simplifyRestrict ρ φ₁).vars :=
        ih _ (DMFormula.rank_lt_of_size_lt (by
          have := φ₂.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)) φ₁ rfl
      have ih₂ : i ∉ (simplifyRestrict ρ φ₂).vars :=
        ih _ (DMFormula.rank_lt_of_size_lt (by
          have := φ₁.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)) φ₂ rfl
      rw [simplifyRestrict_and]
      cases h1 : simplifyRestrict ρ φ₁ with
      | const b₁ => cases b₁ with
        | false => simp
        | true => exact ih₂
      | lit k neg₁ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => cases b₂ with
          | false => simp
          | true => simpa [h1] using ih₁
        | lit _ _ | and _ _ | or _ _ =>
          have hsub := vars_simplifyRestrict_subset (single k (!neg₁)) (simplifyRestrict ρ φ₂)
          rw [h2] at hsub ih₂
          dsimp only
          split
          · simp
          · simpa [h1] using ih₁
          · simp only [DMFormula.vars_and, mem_union, not_or]
            refine ⟨by simpa [h1] using ih₁, ?_⟩
            intro hi
            exact ih₂ (hsub hi)
      | and _ _ | or _ _ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => cases b₂ with
          | false => simp
          | true => simpa [h1] using ih₁
        | lit j neg₂ =>
          have hsub := vars_simplifyRestrict_subset (single j (!neg₂)) (simplifyRestrict ρ φ₁)
          rw [h1] at hsub ih₁
          dsimp only
          split
          · simp
          · simpa [h2] using ih₂
          · simp only [DMFormula.vars_and, mem_union, not_or]
            refine ⟨?_, by simpa [h2] using ih₂⟩
            intro hi
            exact ih₁ (hsub hi)
        | and _ _ | or _ _ =>
          rw [h1] at ih₁; rw [h2] at ih₂
          simp_all

theorem isReduced_simplifyRestrict (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
    (simplifyRestrict ρ φ).IsReduced := by
  induction hN : φ.rank using Nat.strong_induction_on generalizing ρ φ with
  | _ N ih =>
    subst hN
    cases φ with
    | const _ => simp [DMFormula.IsReduced]
    | lit i neg =>
      cases hρ : ρ i <;> simp [DMFormula.IsReduced, hρ]
    | or φ₁ φ₂ =>
      rw [simplifyRestrict_or_eq_dual]
      exact (ih _ (DMFormula.rank_and_dual_lt_or φ₁ φ₂) ρ (.and φ₁.dual φ₂.dual) rfl).dual
    | and φ₁ φ₂ =>
      have hr₁ : (simplifyRestrict ρ φ₁).IsReduced :=
        ih _ (DMFormula.rank_lt_of_size_lt (by
          have := φ₂.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)) ρ φ₁ rfl
      have hr₂ : (simplifyRestrict ρ φ₂).IsReduced :=
        ih _ (DMFormula.rank_lt_of_size_lt (by
          have := φ₁.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)) ρ φ₂ rfl
      have hnc₁ := isConstOrNoConst_simplifyRestrict ρ φ₁
      have hnc₂ := isConstOrNoConst_simplifyRestrict ρ φ₂
      have hψ₁_rk : (simplifyRestrict ρ φ₁).rank < (DMFormula.and φ₁ φ₂).rank :=
        DMFormula.rank_lt_of_size_lt (by
          have := leafSize_simplifyRestrict_le ρ φ₁
          have := nodeSize_simplifyRestrict_le ρ φ₁
          have := φ₂.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)
      have hψ₂_rk : (simplifyRestrict ρ φ₂).rank < (DMFormula.and φ₁ φ₂).rank :=
        DMFormula.rank_lt_of_size_lt (by
          have := leafSize_simplifyRestrict_le ρ φ₂
          have := nodeSize_simplifyRestrict_le ρ φ₂
          have := φ₁.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)
      rw [simplifyRestrict_and]
      cases h1 : simplifyRestrict ρ φ₁ with
      | const b₁ => cases b₁ with
        | false => trivial
        | true => exact hr₂
      | lit i neg₁ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => cases b₂ <;> trivial
        | lit _ _ | and _ _ | or _ _ =>
          have hr2' :
              (simplifyRestrict (single i (!neg₁)) (simplifyRestrict ρ φ₂)).IsReduced :=
            ih _ hψ₂_rk (single i (!neg₁)) (simplifyRestrict ρ φ₂) rfl
          have hnc2' :=
            isConstOrNoConst_simplifyRestrict (single i (!neg₁)) (simplifyRestrict ρ φ₂)
          have hnotin := not_mem_vars_simplifyRestrict_of_eq_some
            (single_self i (!neg₁)) (simplifyRestrict ρ φ₂)
          dsimp only [combineAnd]
          rw [← h2]
          cases h3 : simplifyRestrict (single i (!neg₁)) (simplifyRestrict ρ φ₂) with
          | const b => cases b <;> trivial
          | lit j neg₂ =>
            rw [h3] at hnotin
            simp only [DMFormula.vars_lit, Finset.mem_singleton] at hnotin
            simp only [DMFormula.IsReduced, DMFormula.noConst_lit, true_and,
              DMFormula.lit.injEq, DMFormula.vars_lit, Finset.mem_singleton]
            refine ⟨?_, ?_⟩
            · rintro k nk ⟨rfl, _⟩ hki; subst hki; exact hnotin rfl
            · rintro k nk ⟨rfl, _⟩ hki; subst hki; exact hnotin rfl
          | and _ _ | or _ _ =>
            rw [h3] at hr2' hnc2' hnotin
            have hnc' := hnc2'.noConst_of_ne_const (by intro b hb; cases hb)
            refine ⟨trivial, hnc', trivial, hr2', ?_, ?_⟩
            · rintro k nk ⟨rfl, _⟩; exact hnotin
            · intro j nj heq; cases heq
      | and _ _ | or _ _ => cases h2 : simplifyRestrict ρ φ₂ with
        | const b₂ => cases b₂ with
          | false => trivial
          | true => rw [h1] at hr₁; exact hr₁
        | lit j neg₂ =>
          have hr1' :
              (simplifyRestrict (single j (!neg₂)) (simplifyRestrict ρ φ₁)).IsReduced :=
            ih _ hψ₁_rk (single j (!neg₂)) (simplifyRestrict ρ φ₁) rfl
          have hnc1' :=
            isConstOrNoConst_simplifyRestrict (single j (!neg₂)) (simplifyRestrict ρ φ₁)
          have hnotin := not_mem_vars_simplifyRestrict_of_eq_some
            (single_self j (!neg₂)) (simplifyRestrict ρ φ₁)
          dsimp only [combineAnd]
          rw [← h1]
          cases h3 : simplifyRestrict (single j (!neg₂)) (simplifyRestrict ρ φ₁) with
          | const b => cases b <;> trivial
          | lit i neg₁ =>
            rw [h3] at hnotin
            simp only [DMFormula.vars_lit, Finset.mem_singleton] at hnotin
            simp only [DMFormula.IsReduced, DMFormula.noConst_lit, true_and,
              DMFormula.lit.injEq, DMFormula.vars_lit, Finset.mem_singleton]
            refine ⟨?_, ?_⟩
            · rintro k nk ⟨rfl, _⟩ hkj; subst hkj; exact hnotin rfl
            · rintro k nk ⟨rfl, _⟩ hkj; subst hkj; exact hnotin rfl
          | and _ _ | or _ _ =>
            rw [h3] at hr1' hnc1' hnotin
            have hnc' := hnc1'.noConst_of_ne_const (by intro b hb; cases hb)
            refine ⟨hnc', trivial, hr1', trivial, ?_, ?_⟩
            · intro k nk heq; cases heq
            · rintro k nk ⟨rfl, _⟩; exact hnotin
        | and _ _ | or _ _ =>
          rw [h1] at hr₁ hnc₁; rw [h2] at hr₂ hnc₂
          have hc₁ := hnc₁.noConst_of_ne_const (by intro b hb; cases hb)
          have hc₂ := hnc₂.noConst_of_ne_const (by intro b hb; cases hb)
          refine ⟨hc₁, hc₂, hr₁, hr₂, ?_, ?_⟩
          · intro _ _ heq; cases heq
          · intro _ _ heq; cases heq

private theorem isReduced_and_simplifyRestrict_eq_self
    {φ₁ φ₂ : DMFormula n} (hφ : (DMFormula.and φ₁ φ₂).IsReduced)
    {ρ : PartialAssignment (Fin n)} (_hdisj : ∀ i ∈ (DMFormula.and φ₁ φ₂).vars, ρ i = none)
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
    have hi2 : i ∉ φ₂.vars := hl₁ i neg₁ rfl
    have hs : simplifyRestrict (single i (!neg₁)) φ₂ = φ₂ := by
      cases hb : !neg₁
      · exact (ih2 i hi2).2
      · exact (ih2 i hi2).1
    cases φ₂ with
    | const _ => exact absurd rfl (hc₂.ne_const _)
    | lit _ _ | and _ _ | or _ _ =>
      rw [simplifyRestrict_and_lit_nonconst e₁ (fun b heq => hc₂.ne_const b (e₂.symm.trans heq))]
      rw [e₂, hs]
  | and a₁ b₁ =>
    cases φ₂ with
    | const _ => exact absurd rfl (hc₂.ne_const _)
    | lit j neg₂ =>
      have hj1 : j ∉ (DMFormula.and a₁ b₁).vars := hl₂ j neg₂ rfl
      have hs : simplifyRestrict (single j (!neg₂)) (.and a₁ b₁) = .and a₁ b₁ := by
        cases hb : !neg₂
        · exact (ih1 j hj1).2
        · exact (ih1 j hj1).1
      rw [simplifyRestrict_and_nonconst_lit (fun b heq => hc₁.ne_const b (e₁.symm.trans heq))
        (fun i n heq => by cases (e₁.symm.trans heq)) e₂, e₁, hs]
    | and _ _ | or _ _ => rw [simplifyRestrict_and, e₁, e₂]
  | or a₁ b₁ =>
    cases φ₂ with
    | const _ => exact absurd rfl (hc₂.ne_const _)
    | lit j neg₂ =>
      have hj1 : j ∉ (DMFormula.or a₁ b₁).vars := hl₂ j neg₂ rfl
      have hs : simplifyRestrict (single j (!neg₂)) (.or a₁ b₁) = .or a₁ b₁ := by
        cases hb : !neg₂
        · exact (ih1 j hj1).2
        · exact (ih1 j hj1).1
      rw [simplifyRestrict_and_nonconst_lit (fun b heq => hc₁.ne_const b (e₁.symm.trans heq))
        (fun i n heq => by cases (e₁.symm.trans heq)) e₂, e₁, hs]
    | and _ _ | or _ _ => rw [simplifyRestrict_and, e₁, e₂]

theorem DMFormula.IsReduced.simplifyRestrict_eq_self {φ : DMFormula n} (hφ : φ.IsReduced)
    {ρ : PartialAssignment (Fin n)} (hdisj : ∀ i ∈ φ.vars, ρ i = none) :
    simplifyRestrict ρ φ = φ := by
  induction φ generalizing ρ with
  | const b => simp
  | lit i neg =>
    have hi : ρ i = none := hdisj i (by simp)
    simp [hi]
  | and φ₁ φ₂ ih₁ ih₂ =>
    refine isReduced_and_simplifyRestrict_eq_self hφ hdisj
      (ih₁ hφ.2.2.1 (fun i hi => hdisj i (by simp [hi])))
      (ih₂ hφ.2.2.2.1 (fun i hi => hdisj i (by simp [hi])))
      (fun i hi => ⟨ih₁ hφ.2.2.1 (fun k hk => single_of_ne (by rintro rfl; exact hi hk) true),
        ih₁ hφ.2.2.1 (fun k hk => single_of_ne (by rintro rfl; exact hi hk) false)⟩)
      (fun i hi => ⟨ih₂ hφ.2.2.2.1 (fun k hk => single_of_ne (by rintro rfl; exact hi hk) true),
        ih₂ hφ.2.2.2.1 (fun k hk => single_of_ne (by rintro rfl; exact hi hk) false)⟩)
  | or φ₁ φ₂ ih₁ ih₂ =>
    rw [simplifyRestrict_or_eq_dual]
    have hdual : (DMFormula.and φ₁.dual φ₂.dual).IsReduced := by
      simpa using hφ.dual
    have hdisj' : ∀ i ∈ (DMFormula.and φ₁.dual φ₂.dual).vars, ρ i = none := by
      simpa [DMFormula.vars_and] using hdisj
    have e₁ : simplifyRestrict ρ φ₁.dual = φ₁.dual := by
      rw [simplifyRestrict_dual, ih₁ hφ.2.2.1 (fun i hi => hdisj i (by simp [hi]))]
    have e₂ : simplifyRestrict ρ φ₂.dual = φ₂.dual := by
      rw [simplifyRestrict_dual, ih₂ hφ.2.2.2.1 (fun i hi => hdisj i (by simp [hi]))]
    have heq := isReduced_and_simplifyRestrict_eq_self hdual hdisj' e₁ e₂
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
  | const b₁ => cases b₁ <;> cases h2 : simplifyRestrict ρ φ₂ with
    | const b₂ => cases b₂ <;> simp
    | lit _ _ | and _ _ | or _ _ => simp
  | lit i neg₁ => cases h2 : simplifyRestrict ρ φ₂ with
    | const b₂ => cases b₂ <;> simp
    | lit j neg₂ =>
      by_cases hij : i = j
      · subst hij
        cases neg₁ <;> cases neg₂ <;> simp [single]
      · simp [single, hij, Ne.symm hij]
    | and _ _ | or _ _ =>
      dsimp only [combineAnd]
      rw [← h2]
      cases h3 : simplifyRestrict (single i (!neg₁)) (simplifyRestrict ρ φ₂) with
      | const b => cases b <;> simp
      | lit _ _ | and _ _ | or _ _ => simp [Nat.add_comm]
  | and _ _ | or _ _ => cases h2 : simplifyRestrict ρ φ₂ with
    | const b₂ => cases b₂ <;> simp
    | lit j neg₂ =>
      dsimp only [combineAnd]
      rw [← h1]
      cases h3 : simplifyRestrict (single j (!neg₂)) (simplifyRestrict ρ φ₁) with
      | const b => cases b <;> simp
      | lit _ _ | and _ _ | or _ _ => simp [Nat.add_comm]
    | and _ _ | or _ _ => simp [Nat.add_comm]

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
      | some b₁ =>
        cases h2 : ρ₂ i with
        | none => simp [h1, h2]
        | some b₂ =>
          have hb := hcomp i b₁ b₂ h1 h2
          subst hb
          simp [h1]
    | or φ₁ φ₂ =>
      have hand := ih _ (DMFormula.rank_and_dual_lt_or φ₁ φ₂) hcomp (.and φ₁.dual φ₂.dual) rfl
      rw [simplifyRestrict_or_eq_dual, simplifyRestrict_dual, hand, simplifyRestrict_or_eq_dual]
    | and φ₁ φ₂ =>
      set ρ := union ρ₁ ρ₂
      have ih₁ : simplifyRestrict ρ₂ (simplifyRestrict ρ₁ φ₁) = simplifyRestrict ρ φ₁ :=
        ih _ (DMFormula.rank_lt_of_size_lt (by
          have := φ₂.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)) hcomp φ₁ rfl
      have ih₂ : simplifyRestrict ρ₂ (simplifyRestrict ρ₁ φ₂) = simplifyRestrict ρ φ₂ :=
        ih _ (DMFormula.rank_lt_of_size_lt (by
          have := φ₁.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)) hcomp φ₂ rfl
      have hψ₁_sz : (simplifyRestrict ρ₁ φ₁).rank < (DMFormula.and φ₁ φ₂).rank :=
        DMFormula.rank_lt_of_size_lt (by
          have := leafSize_simplifyRestrict_le ρ₁ φ₁
          have := nodeSize_simplifyRestrict_le ρ₁ φ₁
          have := φ₂.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)
      have hψ₂_sz : (simplifyRestrict ρ₁ φ₂).rank < (DMFormula.and φ₁ φ₂).rank :=
        DMFormula.rank_lt_of_size_lt (by
          have := leafSize_simplifyRestrict_le ρ₁ φ₂
          have := nodeSize_simplifyRestrict_le ρ₁ φ₂
          have := φ₁.one_le_nodeSize
          simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega)
      set ψ₁ := simplifyRestrict ρ₁ φ₁
      set ψ₂ := simplifyRestrict ρ₁ φ₂
      cases hψ₁ : ψ₁ with
      | const b₁ => cases b₁ with
        | false =>
          rw [simplifyRestrict_and, show simplifyRestrict ρ₁ φ₁ = .const false from hψ₁]
          conv_rhs => rw [simplifyRestrict_and, ← ih₁, show ψ₁ = .const false from hψ₁]
          simp [simplifyRestrict_const]
        | true =>
          rw [simplifyRestrict_and, show simplifyRestrict ρ₁ φ₁ = .const true from hψ₁]
          conv_rhs => rw [simplifyRestrict_and, ← ih₁, show ψ₁ = .const true from hψ₁]
          simp only [simplifyRestrict_const]
          exact ih₂
      | lit i neg₁ => cases hψ₂ : ψ₂ with
        | const b₂ => cases b₂ with
          | false =>
            rw [simplifyRestrict_and, show simplifyRestrict ρ₁ φ₁ = .lit i neg₁ from hψ₁,
              show simplifyRestrict ρ₁ φ₂ = .const false from hψ₂]
            conv_rhs => rw [simplifyRestrict_and, ← ih₂, show ψ₂ = .const false from hψ₂]
            simp only [simplifyRestrict_const]
            cases simplifyRestrict ρ φ₁ with
            | const b => cases b <;> rfl
            | lit _ _ | and _ _ | or _ _ => rfl
          | true =>
            rw [simplifyRestrict_and, show simplifyRestrict ρ₁ φ₁ = .lit i neg₁ from hψ₁,
              show simplifyRestrict ρ₁ φ₂ = .const true from hψ₂]
            conv_rhs => rw [simplifyRestrict_and, ← ih₂, show ψ₂ = .const true from hψ₂]
            simp only [simplifyRestrict_const, ← ih₁, show ψ₁ = .lit i neg₁ from hψ₁]
            cases simplifyRestrict ρ₂ (.lit i neg₁) with
            | const b => cases b <;> rfl
            | lit _ _ | and _ _ | or _ _ => rfl
        | lit _ _ | and _ _ | or _ _ =>
          have hne₂ : ∀ b, simplifyRestrict ρ₁ φ₂ ≠ .const b :=
            fun b hb => by cases (hψ₂.symm.trans hb)
          cases hρ₂i : ρ₂ i with
          | some b₂ =>
            rw [simplifyRestrict_and_lit_nonconst hψ₁ hne₂]
            conv_rhs => rw [simplifyRestrict_and]
            have hleft : simplifyRestrict ρ φ₁ = simplifyRestrict ρ₂ (.lit i neg₁) := by
              rw [← ih₁, hψ₁]
            rw [hleft]
            by_cases hb : b₂ = neg₁
            · rw [hb] at hρ₂i
              cases neg₁ <;>
                simp only [simplifyRestrict_lit, hρ₂i] <;>
                split <;>
                simp [simplifyRestrict_and, simplifyRestrict_lit, hρ₂i]
            · have hb' : b₂ = !neg₁ := by cases b₂ <;> cases neg₁ <;> simp_all
              rw [hb'] at hρ₂i
              have hc : Compatible (single i (!neg₁)) ρ₂ := compatible_single_of_eq_some hρ₂i
              have heq := ih _ hψ₂_sz hc (simplifyRestrict ρ₁ φ₂) rfl
              rw [union_single_of_eq_some hρ₂i, ih₂] at heq
              cases h2' : simplifyRestrict (single i (!neg₁)) ψ₂ with
              | const b => cases b with
                | false =>
                  rw [h2', simplifyRestrict_const] at heq
                  rw [← heq]
                  cases neg₁ <;> simp [simplifyRestrict_lit, hρ₂i]
                | true =>
                  rw [h2', simplifyRestrict_const] at heq
                  rw [← heq]
                  cases neg₁ <;> simp [simplifyRestrict_lit, hρ₂i]
              | lit _ _ | and _ _ | or _ _ =>
                rw [h2'] at heq
                rw [simplifyRestrict_and, simplifyRestrict_lit, hρ₂i]
                cases neg₁ <;> simp [heq]
          | none =>
            have hc : Compatible (single i (!neg₁)) ρ₂ := compatible_single_of_eq_none hρ₂i
            have heq := ih _ hψ₂_sz hc (simplifyRestrict ρ₁ φ₂) rfl
            have heq2 : simplifyRestrict (single i (!neg₁)) (simplifyRestrict ρ φ₂) =
                simplifyRestrict ρ₂
                  (simplifyRestrict (single i (!neg₁)) (simplifyRestrict ρ₁ φ₂)) := by
              rw [← ih₂, ih _ hψ₂_sz hc.symm (simplifyRestrict ρ₁ φ₂) rfl,
                hc.symm.union_comm, ← heq]
            have hnotin : i ∉ (simplifyRestrict ρ₂
                (simplifyRestrict (single i (!neg₁)) (simplifyRestrict ρ₁ φ₂))).vars := by
              rw [heq]
              exact not_mem_vars_simplifyRestrict_of_eq_some
                (by simp [union, hρ₂i] : union (single i (!neg₁)) ρ₂ i = some (!neg₁)) _
            have hinv : simplifyRestrict (single i (!neg₁))
                (simplifyRestrict ρ₂
                  (simplifyRestrict (single i (!neg₁)) (simplifyRestrict ρ₁ φ₂))) =
                simplifyRestrict ρ₂
                  (simplifyRestrict (single i (!neg₁)) (simplifyRestrict ρ₁ φ₂)) :=
              simplifyRestrict_single_of_not_mem_vars (!neg₁) hnotin
            set X := simplifyRestrict (single i (!neg₁)) ψ₂
            have hleft : simplifyRestrict ρ φ₁ = .lit i neg₁ := by
              rw [← ih₁, hψ₁]; simp [hρ₂i]
            by_cases hXf : X = .const false
            · rw [simplifyRestrict_and_lit_nonconst_of_eq_false hψ₁ hne₂ hXf]
              rw [hXf, simplifyRestrict_const] at heq2
              simp only [simplifyRestrict_const]
              cases hθ₂ : simplifyRestrict ρ φ₂ with
              | const b => cases b with
                | false => exact (simplifyRestrict_and_of_right_eq_false hθ₂).symm
                | true => rw [hθ₂, simplifyRestrict_const] at heq2; cases heq2
              | lit _ _ | and _ _ | or _ _ =>
                have hneθ : ∀ b, simplifyRestrict ρ φ₂ ≠ .const b := by
                  intro b hb; cases (hθ₂.symm.trans hb)
                exact (simplifyRestrict_and_lit_nonconst_of_eq_false hleft hneθ heq2).symm
            · by_cases hXt : X = .const true
              · rw [simplifyRestrict_and_lit_nonconst_of_eq_true hψ₁ hne₂ hXt]
                rw [hXt, simplifyRestrict_const] at heq2
                simp only [simplifyRestrict_lit, hρ₂i]
                cases hθ₂ : simplifyRestrict ρ φ₂ with
                | const b => cases b with
                  | false => rw [hθ₂, simplifyRestrict_const] at heq2; cases heq2
                  | true =>
                    exact ((simplifyRestrict_and_of_right_eq_true hθ₂).trans hleft).symm
                | lit _ _ | and _ _ | or _ _ =>
                  have hneθ : ∀ b, simplifyRestrict ρ φ₂ ≠ .const b := by
                    intro b hb; cases (hθ₂.symm.trans hb)
                  exact (simplifyRestrict_and_lit_nonconst_of_eq_true hleft hneθ heq2).symm
              · have hneX : ∀ b, X ≠ .const b := fun b hb => by cases b <;> contradiction
                rw [simplifyRestrict_and_lit_nonconst_of_ne_const hψ₁ hne₂ hneX]
                rw [simplifyRestrict_and]
                simp only [simplifyRestrict_lit, hρ₂i]
                conv_rhs => rw [simplifyRestrict_and, hleft]
                cases hξ : simplifyRestrict ρ₂ X with
                | const b => cases b with
                  | false =>
                    rw [hξ] at heq2
                    cases hθ₂ : simplifyRestrict ρ φ₂ with
                    | const b₂ => cases b₂ <;> (try (rw [hθ₂] at heq2; simp at heq2)); rfl
                    | lit _ _ | and _ _ | or _ _ => rw [hθ₂] at heq2; simp [heq2]
                  | true =>
                    rw [hξ] at heq2
                    cases hθ₂ : simplifyRestrict ρ φ₂ with
                    | const b₂ =>
                      cases b₂ <;> (try (rw [hθ₂] at heq2; simp at heq2))
                      simp
                    | lit k negk =>
                      rw [hθ₂] at heq2
                      by_cases hki : k = i
                      · subst hki
                        cases negk <;> cases neg₁ <;> simp at heq2 <;> simp
                      · simp [hki] at heq2
                    | and _ _ | or _ _ => rw [hθ₂] at heq2; simp [heq2]
                | lit j neg₂ =>
                  rw [hξ] at heq2 hnotin
                  have hji : j ≠ i := fun h => hnotin (h ▸ by simp)
                  cases hθ₂ : simplifyRestrict ρ φ₂ with
                  | const b₂ => cases b₂ <;> (rw [hθ₂] at heq2; simp at heq2)
                  | lit k negk =>
                    rw [hθ₂] at heq2
                    by_cases hki : k = i
                    · subst hki; cases negk <;> cases neg₁ <;> simp at heq2
                    · simp only [simplifyRestrict_lit, single_of_ne hki,
                      DMFormula.lit.injEq] at heq2
                      rcases heq2 with ⟨rfl, rfl⟩
                      simp [hji]
                  | and _ _ | or _ _ =>
                    rw [hθ₂] at heq2
                    simp [hji, heq2]
                | and _ _ | or _ _ =>
                  rw [hξ] at hinv heq2
                  cases hθ₂ : simplifyRestrict ρ φ₂ with
                  | const b₂ => cases b₂ <;> (rw [hθ₂] at heq2; simp at heq2)
                  | lit j neg₂ =>
                    rw [hθ₂] at heq2
                    by_cases hji : j = i <;> simp [hji] at heq2
                  | and _ _ | or _ _ =>
                    rw [hθ₂] at heq2
                    simp [hinv, heq2]
      | and _ _ | or _ _ => cases hψ₂ : ψ₂ with
        | const b₂ => cases b₂ with
          | false =>
            rw [simplifyRestrict_and, show simplifyRestrict ρ₁ φ₁ = ψ₁ from rfl, hψ₁,
              show simplifyRestrict ρ₁ φ₂ = .const false from hψ₂]
            conv_rhs => rw [simplifyRestrict_and, ← ih₂, show ψ₂ = .const false from hψ₂]
            simp only [simplifyRestrict_const]
            cases simplifyRestrict ρ φ₁ with
            | const b => cases b <;> rfl
            | lit _ _ | and _ _ | or _ _ => rfl
          | true =>
            rw [simplifyRestrict_and, show simplifyRestrict ρ₁ φ₁ = ψ₁ from rfl, hψ₁,
              show simplifyRestrict ρ₁ φ₂ = .const true from hψ₂]
            dsimp only
            rw [← hψ₁, ih₁]
            conv_rhs => rw [simplifyRestrict_and, ← ih₂, show ψ₂ = .const true from hψ₂]
            simp only [simplifyRestrict_const]
            cases simplifyRestrict ρ φ₁ with
            | const b => cases b <;> rfl
            | lit _ _ => simp
            | and _ _ | or _ _ => rfl
        | lit j neg₂ =>
          have hne₁ : ∀ b, simplifyRestrict ρ₁ φ₁ ≠ .const b :=
            fun b hb => by cases (hψ₁.symm.trans hb)
          have hnl₁ : ∀ i n₁, simplifyRestrict ρ₁ φ₁ ≠ .lit i n₁ :=
            fun i n₁ hb => by cases (hψ₁.symm.trans hb)
          have hright : simplifyRestrict ρ φ₂ = simplifyRestrict ρ₂ (.lit j neg₂) := by
            rw [← ih₂, hψ₂]
          cases hρ₂j : ρ₂ j with
          | some b₂ =>
            by_cases hb : b₂ = neg₂
            · rw [hb] at hρ₂j
              have hρ₂lit : simplifyRestrict ρ φ₂ = .const false := by
                rw [hright]; cases neg₂ <;> simp [hρ₂j]
              rw [simplifyRestrict_and_of_right_eq_false hρ₂lit]
              rw [simplifyRestrict_and_nonconst_lit hne₁ hnl₁ hψ₂]
              split
              · simp
              · cases neg₂ <;> simp [hρ₂j]
              · exact simplifyRestrict_and_of_right_eq_false (by cases neg₂ <;> simp [hρ₂j])
            · have hb' : b₂ = !neg₂ := by cases b₂ <;> cases neg₂ <;> simp_all
              rw [hb'] at hρ₂j
              have hρ₂lit : simplifyRestrict ρ φ₂ = .const true := by
                rw [hright]; cases neg₂ <;> simp [hρ₂j]
              rw [simplifyRestrict_and_of_right_eq_true hρ₂lit]
              have hc : Compatible (single j (!neg₂)) ρ₂ := compatible_single_of_eq_some hρ₂j
              have heq := ih _ hψ₁_sz hc (simplifyRestrict ρ₁ φ₁) rfl
              rw [union_single_of_eq_some hρ₂j, ih₁] at heq
              set Y := simplifyRestrict (single j (!neg₂)) ψ₁
              by_cases hYf : Y = .const false
              · rw [simplifyRestrict_and_nonconst_lit_of_eq_false hne₁ hnl₁ hψ₂ hYf]
                rw [hYf, simplifyRestrict_const] at heq
                simp [← heq]
              · by_cases hXt : Y = .const true
                · rw [simplifyRestrict_and_nonconst_lit_of_eq_true hne₁ hnl₁ hψ₂ hXt]
                  rw [hXt, simplifyRestrict_const] at heq
                  rw [← heq]
                  cases neg₂ <;> simp [hρ₂j]
                · have hneY : ∀ b, Y ≠ .const b := fun b hb => by cases b <;> contradiction
                  rw [simplifyRestrict_and_nonconst_lit_of_ne_const hne₁ hnl₁ hψ₂ hneY]
                  rw [simplifyRestrict_and_of_right_eq_true (by cases neg₂ <;> simp [hρ₂j])]
                  exact heq
          | none =>
            have hc : Compatible (single j (!neg₂)) ρ₂ := compatible_single_of_eq_none hρ₂j
            have heq := ih _ hψ₁_sz hc (simplifyRestrict ρ₁ φ₁) rfl
            have heq1 : simplifyRestrict (single j (!neg₂)) (simplifyRestrict ρ φ₁) =
                simplifyRestrict ρ₂
                  (simplifyRestrict (single j (!neg₂)) (simplifyRestrict ρ₁ φ₁)) := by
              rw [← ih₁, ih _ hψ₁_sz hc.symm (simplifyRestrict ρ₁ φ₁) rfl,
                hc.symm.union_comm, ← heq]
            have hnotin : j ∉ (simplifyRestrict ρ₂
                (simplifyRestrict (single j (!neg₂)) (simplifyRestrict ρ₁ φ₁))).vars := by
              rw [heq]
              exact not_mem_vars_simplifyRestrict_of_eq_some
                (by simp [union, hρ₂j] : union (single j (!neg₂)) ρ₂ j = some (!neg₂)) _
            have hinv : simplifyRestrict (single j (!neg₂))
                (simplifyRestrict ρ₂
                  (simplifyRestrict (single j (!neg₂)) (simplifyRestrict ρ₁ φ₁))) =
                simplifyRestrict ρ₂
                  (simplifyRestrict (single j (!neg₂)) (simplifyRestrict ρ₁ φ₁)) :=
              simplifyRestrict_single_of_not_mem_vars (!neg₂) hnotin
            set X := simplifyRestrict (single j (!neg₂)) ψ₁
            have hright' : simplifyRestrict ρ φ₂ = .lit j neg₂ := by
              rw [hright]; simp [hρ₂j]
            by_cases hXf : X = .const false
            · rw [simplifyRestrict_and_nonconst_lit_of_eq_false hne₁ hnl₁ hψ₂ hXf]
              rw [hXf, simplifyRestrict_const] at heq1
              simp only [simplifyRestrict_const]
              cases hθ₁ : simplifyRestrict ρ φ₁ with
              | const b => cases b with
                | false => simp [simplifyRestrict_and, hθ₁]
                | true => rw [hθ₁, simplifyRestrict_const] at heq1; cases heq1
              | lit i neg₁ =>
                rw [hθ₁] at heq1
                by_cases hij : i = j
                · subst hij
                  rw [simplifyRestrict_and, hθ₁, hright']
                  cases neg₁ <;> cases neg₂ <;> simp at heq1 <;> simp [single_self]
                · simp [hij] at heq1
              | and _ _ | or _ _ =>
                have hneθ : ∀ b, simplifyRestrict ρ φ₁ ≠ .const b :=
                  fun b hb => by cases (hθ₁.symm.trans hb)
                have hnlθ : ∀ i n₁, simplifyRestrict ρ φ₁ ≠ .lit i n₁ :=
                  fun i n₁ hb => by cases (hθ₁.symm.trans hb)
                exact (simplifyRestrict_and_nonconst_lit_of_eq_false hneθ hnlθ hright' heq1).symm
            · by_cases hXt : X = .const true
              · rw [simplifyRestrict_and_nonconst_lit_of_eq_true hne₁ hnl₁ hψ₂ hXt]
                rw [hXt, simplifyRestrict_const] at heq1
                simp only [simplifyRestrict_lit, hρ₂j]
                cases hθ₁ : simplifyRestrict ρ φ₁ with
                | const b => cases b with
                  | false => rw [hθ₁, simplifyRestrict_const] at heq1; cases heq1
                  | true => simp [simplifyRestrict_and, hθ₁, hright']
                | lit i neg₁ =>
                  rw [hθ₁] at heq1
                  by_cases hij : i = j
                  · subst hij
                    rw [simplifyRestrict_and, hθ₁, hright']
                    cases neg₁ <;> cases neg₂ <;> simp at heq1 <;> simp [single_self]
                  · simp [hij] at heq1
                | and _ _ | or _ _ =>
                  have hneθ : ∀ b, simplifyRestrict ρ φ₁ ≠ .const b :=
                    fun b hb => by cases (hθ₁.symm.trans hb)
                  have hnlθ : ∀ i n₁, simplifyRestrict ρ φ₁ ≠ .lit i n₁ :=
                    fun i n₁ hb => by cases (hθ₁.symm.trans hb)
                  exact (simplifyRestrict_and_nonconst_lit_of_eq_true hneθ hnlθ hright' heq1).symm
              · have hneX : ∀ b, X ≠ .const b := fun b hb => by cases b <;> contradiction
                rw [simplifyRestrict_and_nonconst_lit_of_ne_const hne₁ hnl₁ hψ₂ hneX]
                rw [simplifyRestrict_and]
                conv_rhs => rw [simplifyRestrict_and, hright']
                simp only [simplifyRestrict_lit, hρ₂j]
                cases hξ : simplifyRestrict ρ₂ X with
                | const b => cases b with
                  | false =>
                    rw [hξ] at heq1
                    cases hθ₁ : simplifyRestrict ρ φ₁ with
                    | const b₁ => cases b₁ <;> (try (rw [hθ₁] at heq1; simp at heq1)); rfl
                    | lit i neg₁ =>
                      rw [hθ₁] at heq1
                      by_cases hij : i = j
                      · subst hij
                        cases neg₁ <;> cases neg₂ <;> simp at heq1 <;> simp [single_self]
                      · simp [hij] at heq1
                    | and _ _ | or _ _ => rw [hθ₁] at heq1; simp [heq1]
                  | true =>
                    rw [hξ] at heq1
                    cases hθ₁ : simplifyRestrict ρ φ₁ with
                    | const b₁ => cases b₁ <;> (try (rw [hθ₁] at heq1; simp at heq1)); simp
                    | lit i neg₁ =>
                      rw [hθ₁] at heq1
                      by_cases hij : i = j
                      · subst hij
                        cases neg₁ <;> cases neg₂ <;> simp at heq1 <;> simp [single_self]
                      · simp [hij] at heq1
                    | and _ _ | or _ _ => rw [hθ₁] at heq1; simp [heq1]
                | lit i neg₁ =>
                  rw [hξ] at hnotin heq1
                  have hij : i ≠ j := fun h => hnotin (h ▸ by simp)
                  cases hθ₁ : simplifyRestrict ρ φ₁ with
                  | const b₁ => cases b₁ <;> (rw [hθ₁] at heq1; simp at heq1)
                  | lit k negk =>
                    rw [hθ₁] at heq1
                    by_cases hkj : k = j
                    · subst hkj; cases negk <;> cases neg₂ <;> simp at heq1
                    · simp only [simplifyRestrict_lit, single_of_ne hkj,
                      DMFormula.lit.injEq] at heq1
                      rcases heq1 with ⟨rfl, rfl⟩
                      simp [single_of_ne hij.symm]
                  | and _ _ | or _ _ =>
                    rw [hθ₁] at heq1
                    simp [single_of_ne hij.symm, heq1]
                | and _ _ | or _ _ =>
                  rw [hξ] at hinv heq1
                  cases hθ₁ : simplifyRestrict ρ φ₁ with
                  | const b₁ => cases b₁ <;> (rw [hθ₁] at heq1; simp at heq1)
                  | lit i neg₁ =>
                    rw [hθ₁] at heq1
                    by_cases hij : i = j <;> simp [hij] at heq1
                  | and _ _ | or _ _ =>
                    rw [hθ₁] at heq1
                    simp [hinv, heq1]
        | and _ _ | or _ _ =>
          rw [simplifyRestrict_and_of_nonconst_nonlit
            (fun b hb => by cases (hψ₁.symm.trans hb))
            (fun i n hb => by cases (hψ₁.symm.trans hb))
            (fun b hb => by cases (hψ₂.symm.trans hb))
            (fun j n hb => by cases (hψ₂.symm.trans hb))]
          rw [simplifyRestrict_and, ih₁, ih₂]
          conv_rhs => rw [simplifyRestrict_and]

/-- Leaf-size subadditivity for conjunction under `simplifyRestrict`. -/
theorem leafSize_simplifyRestrict_and_le (ρ : PartialAssignment (Fin n)) (φ₁ φ₂ : DMFormula n) :
    (simplifyRestrict ρ (.and φ₁ φ₂)).leafSize ≤
      (simplifyRestrict ρ φ₁).leafSize + (simplifyRestrict ρ φ₂).leafSize := by
  rw [simplifyRestrict_and]
  cases h1 : simplifyRestrict ρ φ₁ with
  | const b₁ => cases b₁ <;> simp
  | lit i neg =>
    have hb := leafSize_simplifyRestrict_le (single i (!neg)) (simplifyRestrict ρ φ₂)
    cases h2 : simplifyRestrict ρ φ₂ with
    | const b₂ => cases b₂ <;> simp
    | lit _ _ | and _ _ | or _ _ =>
      dsimp only
      rw [← h2]
      cases h3 : simplifyRestrict (single i (!neg)) (simplifyRestrict ρ φ₂) with
      | const b => cases b <;> simp
      | lit _ _ | and _ _ | or _ _ =>
        rw [h3] at hb
        simp only [DMFormula.leafSize_lit, DMFormula.leafSize_and, DMFormula.leafSize_or] at hb ⊢
        omega
  | and _ _ | or _ _ =>
    cases h2 : simplifyRestrict ρ φ₂ with
    | const b₂ => cases b₂ <;> simp
    | lit j neg =>
      have hb := leafSize_simplifyRestrict_le (single j (!neg)) (simplifyRestrict ρ φ₁)
      dsimp only
      rw [← h1]
      cases h3 : simplifyRestrict (single j (!neg)) (simplifyRestrict ρ φ₁) with
      | const b => cases b <;> simp
      | lit _ _ | and _ _ | or _ _ =>
        rw [h3] at hb
        simp only [DMFormula.leafSize_lit, DMFormula.leafSize_and, DMFormula.leafSize_or] at hb ⊢
        omega
    | and _ _ | or _ _ => simp

/-- Leaf-size subadditivity for disjunction under `simplifyRestrict`. -/
theorem leafSize_simplifyRestrict_or_le (ρ : PartialAssignment (Fin n)) (φ₁ φ₂ : DMFormula n) :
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
    subst hki
    simp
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

/-- Number of distinct variables in a formula is at most its leaf size. -/
theorem card_vars_le_leafSize (φ : DMFormula n) : φ.vars.card ≤ φ.leafSize := by
  induction φ with
  | const _ => simp
  | lit _ _ => simp
  | and a b iha ihb =>
    have := card_union_le a.vars b.vars
    simp only [DMFormula.vars_and, DMFormula.leafSize_and]
    omega
  | or a b iha ihb =>
    have := card_union_le a.vars b.vars
    simp only [DMFormula.vars_or, DMFormula.leafSize_or]
    omega

/-- `simplifyRestrict ρ φ` depends only on the restriction values at variables in `φ.vars`. -/
theorem simplifyRestrict_eq_of_vars_eq {ρ₁ ρ₂ : PartialAssignment (Fin n)} {φ : DMFormula n}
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
