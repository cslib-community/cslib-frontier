/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.DecomposableFormula
import Mathlib.Tactic.FinCases

/-!
# Syntactically Multilinear Arithmetic Formulas

This module defines structural input support (`Formula.varSupport`), syntactic multilinearity
(`Formula.IsSyntacticallyMultilinear`, via `Formula.DecomposesOver`), and the basic arithmetic
formula constructors (`Formula.mkAdd`, `Formula.mkMul`, `Formula.mkZero`) with their
variable-support and syntactic-multilinearity lemmas. Keeping the public import cone minimal lets
formula transformations such as `FormulaHierarchy.BrentBalance` state syntactic-multilinearity
preservation without pulling in circuit-level or determinant/permanent modules.

## Main definitions

* `Cslib.Circuits.Formula.varSupport`: finset of input indices appearing at the leaves of a
  formula, computed via `supportInterpretation`.
* `Cslib.Circuits.Formula.IsSyntacticallyMultilinear`: syntactic multilinearity of an arithmetic
  formula (`Formula.DecomposesOver (fun op => op = .mul) fun i => {i}`).
* `Cslib.Circuits.Formula.mkAdd`, `Cslib.Circuits.Formula.mkMul`, `Cslib.Circuits.Formula.mkZero`:
  addition, multiplication, and zero-constant constructors for arithmetic formulas.

## Main results

* `Cslib.Circuits.Formula.varSupport_gate₂`, `Cslib.Circuits.Formula.varSupport_mkAdd`,
  `Cslib.Circuits.Formula.varSupport_mkMul`, `Cslib.Circuits.Formula.varSupport_mkZero`:
  variable-support equations for binary and arithmetic formula constructors.
* `Cslib.Circuits.Formula.isSM_mkAdd`, `Cslib.Circuits.Formula.isSM_mkMul`,
  `Cslib.Circuits.Formula.isSM_mkZero`: preservation of syntactic multilinearity under arithmetic
  formula constructors.
-/

public section

namespace Cslib.Circuits

section FormulaSupport

universe v

variable {σ : Signature.{v}} {n N : ℕ}

/-- Structural input support of a formula: the finset of input indices appearing at its leaves,
computed via `supportInterpretation`. -/
abbrev Formula.varSupport (F : Formula σ n) : Finset (Fin n) :=
  F.eval (supportInterpretation σ n) fun i => {i}

/-- The structural input support of a binary gate is the union of its children's supports. -/
theorem Formula.varSupport_gate₂ (op : σ.Op) (hop : σ.Arity op = 2) (F₁ F₂ : Formula σ n) :
    (Formula.gate₂ op hop F₁ F₂).varSupport = F₁.varSupport ∪ F₂.varSupport := by
  have h : ∀ {k : ℕ} (hk : k = 2),
      (Finset.univ.biUnion fun a : Fin k => ![F₁.varSupport, F₂.varSupport] (a.cast hk)) =
        F₁.varSupport ∪ F₂.varSupport := by
    intro k hk
    subst hk
    ext i
    simp [Fin.exists_fin_two]
  simpa only [Formula.varSupport, Formula.eval_gate₂, supportInterpretation] using h hop

/-- An arithmetic formula is *syntactically multilinear* when the two children of every
multiplication gate have disjoint structural input supports. -/
abbrev Formula.IsSyntacticallyMultilinear {K : Type*}
    (F : Formula (arithSignature K) N) : Prop :=
  F.DecomposesOver (fun op : ArithOp K => op = .mul) fun i => {i}

/-- Binary addition gate constructor for arithmetic formulas. -/
@[expose] def Formula.mkAdd {C : Type v} (F G : Formula (arithSignature C) n) :
    Formula (arithSignature C) n :=
  Formula.gate₂ (σ := arithSignature C) .add rfl F G

/-- Binary multiplication gate constructor for arithmetic formulas. -/
@[expose] def Formula.mkMul {C : Type v} (F G : Formula (arithSignature C) n) :
    Formula (arithSignature C) n :=
  Formula.gate₂ (σ := arithSignature C) .mul rfl F G

/-- Nullary zero-constant gate constructor for arithmetic formulas. -/
@[expose] def Formula.mkZero {C : Type v} [Zero C] : Formula (arithSignature C) n :=
  .gate (.const 0) Fin.elim0

/-- The variable support of `Formula.mkAdd F G` is the union of the child variable supports. -/
theorem Formula.varSupport_mkAdd {C : Type v} (F G : Formula (arithSignature C) n) :
    (Formula.mkAdd F G).varSupport = F.varSupport ∪ G.varSupport :=
  Formula.varSupport_gate₂ (σ := arithSignature C) .add rfl F G

/-- The variable support of `Formula.mkMul F G` is the union of the child variable supports. -/
theorem Formula.varSupport_mkMul {C : Type v} (F G : Formula (arithSignature C) n) :
    (Formula.mkMul F G).varSupport = F.varSupport ∪ G.varSupport :=
  Formula.varSupport_gate₂ (σ := arithSignature C) .mul rfl F G

/-- The zero constant formula has empty variable support. -/
theorem Formula.varSupport_mkZero {C : Type v} [Zero C] :
    (Formula.mkZero : Formula (arithSignature C) n).varSupport = ∅ := by
  simp [Formula.mkZero, Formula.varSupport, supportInterpretation]

/-- Addition preserves syntactic multilinearity of arithmetic formulas. -/
theorem Formula.isSM_mkAdd {C : Type v} {F G : Formula (arithSignature C) n}
    (hF : F.IsSyntacticallyMultilinear) (hG : G.IsSyntacticallyMultilinear) :
    (Formula.mkAdd F G).IsSyntacticallyMultilinear := by
  dsimp only [Formula.mkAdd, Formula.gate₂, Formula.IsSyntacticallyMultilinear,
    Formula.DecomposesOver]
  refine ⟨fun h => (by cases h), fun a => ?_⟩
  fin_cases a
  · exact hF
  · exact hG

/-- Multiplication of variable-disjoint syntactically multilinear formulas is syntactically
multilinear. -/
theorem Formula.isSM_mkMul {C : Type v} {F G : Formula (arithSignature C) n}
    (hF : F.IsSyntacticallyMultilinear) (hG : G.IsSyntacticallyMultilinear)
    (hdisj : Disjoint F.varSupport G.varSupport) :
    (Formula.mkMul F G).IsSyntacticallyMultilinear := by
  dsimp only [Formula.mkMul, Formula.gate₂, Formula.IsSyntacticallyMultilinear,
    Formula.DecomposesOver]
  refine ⟨fun _ a b hab => ?_, fun a => ?_⟩
  · fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hab
  · fin_cases a
    · exact hF
    · exact hG

/-- The zero constant formula is syntactically multilinear. -/
theorem Formula.isSM_mkZero {C : Type v} [Zero C] :
    (Formula.mkZero : Formula (arithSignature C) n).IsSyntacticallyMultilinear := by
  dsimp only [Formula.mkZero, Formula.IsSyntacticallyMultilinear, Formula.DecomposesOver]
  exact ⟨fun h => (by cases h), fun a => a.elim0⟩

end FormulaSupport

end Cslib.Circuits
