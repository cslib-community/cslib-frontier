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
# Turing's fixed-point combinator

For every locally closed term `f`, the explicit term `turing.app f` reduces to
`f.app (turing.app f)`. Thus recursion can be expressed within the existing untyped lambda
calculus, without adding a recursion primitive. Free variables of `f` remain free: local
closure excludes dangling bound indices, not free variables.

The construction is `A A`, where `A = λx. λf. f (x x f)`. This is the construction in
[Selinger2013], Theorem 3.1, printed page 17. The source uses named terms modulo alpha
equivalence; here binding uses the existing locally nameless representation.

## Main results

* `turing_unfold`: the fixed-point equation is witnessed by forward beta reduction.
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

end Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
