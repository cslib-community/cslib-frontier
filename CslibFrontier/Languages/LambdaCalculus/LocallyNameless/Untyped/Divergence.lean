/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Relation.Defs
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Basic
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBeta
import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.StrongNorm

/-!
# Divergence and the distinction between normalization notions

The explicit closed term `omega = (λx. x x) (λx. x x)` reduces to itself. It is therefore not
strongly normalizing, and the existing strong normalization theorem excludes a simple typing
for it in every context.

Erasing this divergent argument with a constant function yields a weakly normalizing term
which still admits an infinite reduction. This witnesses the strict distinction between weak
and strong normalization using the library's full beta-reduction relation.

## Main definitions

* `omega`: the self-application loop `(λx. x x) (λx. x x)`.

## Main results

* `not_sn_omega`: self-application has an infinite beta-reduction.
* `not_typing_omega`: no simple type can be assigned to `omega`, even in an open context.
* `exists_normalizable_not_sn`: weak normalization does not imply strong normalization.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

universe u v

variable {Var : Type u}

/-- The looping term `(λx. x x) (λx. x x)`. -/
@[expose] def omega : Term Var :=
  let selfApp : Term Var := (app (bvar 0) (bvar 0)).abs
  app selfApp selfApp

private theorem selfApp_lc : ((app (bvar 0) (bvar 0)).abs : Term Var).LC :=
  .abs ∅ _ fun x _ => .app (.fvar x) (.fvar x)

/-- The looping term has no dangling bound indices. -/
theorem omega_lc : (omega : Term Var).LC := .app selfApp_lc selfApp_lc

/-- A beta contraction of `omega` returns exactly the same term. -/
theorem omega_step : FullBeta (omega : Term Var) omega := by
  simpa [omega, open', openRec] using
    Xi.base (Beta.beta (selfApp_lc (Var := Var)) (selfApp_lc (Var := Var)))

/-- The explicit self-application loop is not strongly normalizing. -/
theorem not_sn_omega : ¬ Relation.SN FullBeta (omega : Term Var) :=
  fun h => (Relation.SN.iff_isEmpty_chain.mp h).false ⟨fun _ => omega, rfl, fun _ => omega_step⟩

/-- The looping term has no simple typing in any context. -/
theorem not_typing_omega [HasFresh Var] {Base : Type v}
    (Γ : Context Var (Stlc.Ty Base)) (τ : Stlc.Ty Base) : ¬ Stlc.Typing Γ omega τ := by
  classical
  intro h
  exact not_sn_omega (Stlc.strong_norm h)

/-- A term can have a beta-normal form while admitting infinite beta reductions. -/
theorem exists_normalizable_not_sn [Nonempty Var] :
    ∃ t : Term Var, Relation.Normalizable FullBeta t ∧ ¬ Relation.SN FullBeta t := by
  obtain ⟨x⟩ := ‹Nonempty Var›
  have hconst : ((fvar x).abs : Term Var).LC := .abs ∅ _ fun _ _ => .fvar x
  have hnormal : Relation.Normal FullBeta (fvar x) := by
    rintro ⟨_, h⟩; cases h with | base h => cases h
  refine ⟨(fvar x).abs.app omega, ⟨fvar x, ?_, hnormal⟩, ?_⟩
  · simpa [open', openRec] using
      Relation.ReflTransGen.single (Xi.base (Beta.beta hconst omega_lc))
  · exact fun h => not_sn_omega (sn_app_right (fvar x).abs omega hconst h)

end Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
