/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBeta

/-!
# Fixed-point combinators

This module defines Turing's fixed-point combinator `Θ` (`turing`) and Curry's fixed-point
combinator `Y` (`curry`) in the locally nameless untyped lambda calculus. Free variables of an
argument `f` remain free: local closure excludes dangling bound indices, not free variables.

* Turing's combinator is `A A`, where `A = λx. λf. f (x x f)` ([Selinger2013], Theorem 3.1, printed
  page 17; the source uses named terms modulo alpha equivalence, while here binding uses the
  locally nameless representation). For every locally closed `f`, `turing.app f` forward
  beta-reduces to `f.app (turing.app f)`.
* Curry's combinator is `λf. (λx. f (x x)) (λx. f (x x))`. Unlike `turing`, its fixed-point law is
  joinability rather than one-way reduction: `curry.app f` and `f.app (curry.app f)` share a common
  beta-reduct (and are therefore beta-convertible).

## Main definitions

* `turing`: Turing's fixed-point combinator `Θ`.
* `curry`: Curry's fixed-point combinator `Y`.

## Main results

* `turing_unfold`: `turing.app f` reduces to `f.app (turing.app f)`.
* `curry_join`: `curry.app f` and `f.app (curry.app f)` are joinable under multi-step full beta
  reduction.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

universe u

variable {Var : Type u}

private def turingAux : Term Var :=
  (app (bvar 0) (app (app (bvar 1) (bvar 1)) (bvar 0))).abs.abs

/-- Turing's fixed-point combinator `Θ = A A`, for `A = λx. λf. f (x x f)`. -/
def turing : Term Var := app turingAux turingAux

private theorem turingAux_lc : (turingAux : Term Var).LC :=
  .abs ∅ _ fun x _ => .abs ∅ _ fun f _ =>
    .app (.fvar f) (.app (.app (.fvar x) (.fvar x)) (.fvar f))

/-- Turing's combinator has no dangling bound indices. -/
theorem turing_lc : (turing : Term Var).LC :=
  .app turingAux_lc turingAux_lc

/-- Turing's combinator has no free variables. -/
@[simp] theorem turing_fv [DecidableEq Var] : (turing : Term Var).fv = ∅ := by
  simp [turing, turingAux]

/-- Applying Turing's combinator to any locally closed function unfolds its fixed point. -/
theorem turing_unfold (f : Term Var) (hf : f.LC) :
    Relation.ReflTransGen FullBeta (turing.app f) (f.app (turing.app f)) := by
  let middle : Term Var := (app (bvar 0) (app (app turingAux turingAux) (bvar 0))).abs
  have hmiddle : middle.LC :=
    .abs ∅ _ fun x _ =>
      .app (.fvar x) (.app (.app turingAux_lc turingAux_lc) (.fvar x))
  have first : FullBeta turing middle := by
    simpa [turing, turingAux, middle, open', openRec] using
      Xi.base (Beta.beta (turingAux_lc (Var := Var)) (turingAux_lc (Var := Var)))
  have second : FullBeta (middle.app f) (f.app (turing.app f)) := by
    simpa [middle, turing, turingAux, open', openRec] using
      Xi.base (Beta.beta hmiddle hf)
  exact (Relation.ReflTransGen.single (.appR hf first)).tail second

private def curryAux : Term Var :=
  (app (bvar 1) (app (bvar 0) (bvar 0))).abs

/-- Curry's fixed-point combinator `Y = λf. (λx. f (x x)) (λx. f (x x))`. -/
def curry : Term Var := (app curryAux curryAux).abs

/-- Curry's combinator has no dangling bound indices. -/
theorem curry_lc : (curry : Term Var).LC :=
  .abs ∅ _ fun f _ =>
    let hw : ((app (fvar f) (app (bvar 0) (bvar 0))).abs : Term Var).LC :=
      .abs ∅ _ fun x _ => .app (.fvar f) (.app (.fvar x) (.fvar x))
    .app hw hw

/-- Curry's combinator has no free variables. -/
@[simp] theorem curry_fv [DecidableEq Var] : (curry : Term Var).fv = ∅ := by
  simp [curry, curryAux]

/-- Applying Curry's combinator to any locally closed term `f` yields a term joinable with
`f.app (curry.app f)` under multi-step full beta reduction. -/
theorem curry_join [HasFresh Var] (f : Term Var) (hf : f.LC) :
    Relation.Join (Relation.ReflTransGen FullBeta) (curry.app f) (f.app (curry.app f)) := by
  let w : Term Var := (app f (app (bvar 0) (bvar 0))).abs
  have hw : w.LC := by
    refine .abs ∅ _ fun x _ => ?_
    simpa [open', openRec, open_lc 0 (fvar x) f hf] using
      LC.app hf (.app (.fvar x) (.fvar x))
  have first : FullBeta (curry.app f) (w.app w) := by
    simpa [curry, curryAux, w, open', openRec] using
      Xi.base (Beta.beta (curry_lc (Var := Var)) hf)
  have second : FullBeta (w.app w) (f.app (w.app w)) := by
    simpa [w, open', openRec, open_lc 0 w f hf] using
      Xi.base (Beta.beta hw hw)
  exact ⟨f.app (w.app w), .head first (.single second), .single (.appL hf first)⟩

end Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
