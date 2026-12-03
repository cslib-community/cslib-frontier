/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Vector

/-!
# Small-Arity `OracleComp.pi` Unfoldings

Explicitly unrolled `ProbComp.eval (OracleComp.pi programs)` laws for arities `2` and `3`, kept in a
leaf sibling module of `CslibFrontier/Languages/Probabilistic/Vector.lean` to avoid modifying the
high-fan-in hub.
-/

public section

namespace Cslib

namespace ProbComp

open Probability

/-- Evaluating a 2-tuple of probabilistic programs sequences coordinate `0` and prepends its sample
to coordinate `1`. -/
theorem eval_pi_two {α : Fin 2 → Type} (programs : (i : Fin 2) → ProbComp (α i)) :
    eval (OracleComp.pi programs) =
      (eval (programs 0)).bind fun x₀ => (eval (programs 1)).map fun x₁ =>
        Fin.cons x₀ (Fin.cons x₁ (fun i : Fin 0 => i.elim0)) := by
  rw [OracleComp.pi_succ]
  simp only [eval_bind, eval_map]
  refine congrArg ((eval (programs 0)).bind) (funext fun x₀ => ?_)
  rw [OracleComp.pi_succ, OracleComp.pi_zero]
  simp only [eval_bind, eval_map, eval_pure, PMF.map_bind, PMF.map_comp]
  change (eval (programs 1)).bind (fun a => (PMF.pure fun i : Fin 0 => i.elim0).bind
      (PMF.pure ∘ (Fin.cons x₀ ∘ Fin.cons a))) =
    (eval (programs 1)).bind
      (fun x₁ => PMF.pure (Fin.cons x₀ (Fin.cons x₁ fun i => i.elim0)))
  simp only [PMF.pure_bind]
  rfl

/-- Evaluating a 3-tuple of probabilistic programs sequences coordinates `0`, `1`, and `2`. -/
theorem eval_pi_three {α : Fin 3 → Type} (programs : (i : Fin 3) → ProbComp (α i)) :
    eval (OracleComp.pi programs) =
      (eval (programs 0)).bind fun x₀ => (eval (programs 1)).bind fun x₁ =>
        (eval (programs 2)).map fun x₂ =>
          Fin.cons x₀ (Fin.cons x₁ (Fin.cons x₂ (fun i : Fin 0 => i.elim0))) := by
  rw [OracleComp.pi_succ]
  simp only [eval_bind, eval_map]
  refine congrArg ((eval (programs 0)).bind) (funext fun x₀ => ?_)
  rw [OracleComp.pi_succ]
  simp only [eval_bind, eval_map, PMF.map_bind]
  refine congrArg ((eval (programs 1)).bind) (funext fun x₁ => ?_)
  rw [OracleComp.pi_succ, OracleComp.pi_zero]
  simp only [eval_bind, eval_map, eval_pure, PMF.map_bind, PMF.map_comp]
  change (eval (programs 2)).bind (fun a => (PMF.pure fun i : Fin 0 => i.elim0).bind
      (PMF.pure ∘ (Fin.cons x₀ ∘ Fin.cons x₁ ∘ Fin.cons a))) =
    (eval (programs 2)).bind
      (fun x₂ => PMF.pure (Fin.cons x₀ (Fin.cons x₁ (Fin.cons x₂ fun i => i.elim0))))
  simp only [PMF.pure_bind]
  rfl

end ProbComp

end Cslib
