/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Semantics
import Mathlib.Tactic.Ring

/-!
# Commuting Uniform Draws with `ProbComp` Evaluation

Pointwise expansion lemmas for `ProbComp.eval` on uniform finite queries and for commuting an
independent uniform draw past a `ProbComp` computation.

## Main results

* `Cslib.ProbComp.eval_bind_unifFin`: pointwise expansion of `OracleComp.query m >>= f`.
* `Cslib.ProbComp.eval_bind_uniform_comm`: commutes `ProbComp.uniform CV` past `p : ProbComp alpha`.
-/

public section

namespace Cslib.ProbComp

open Cslib.Probability

variable {α β CV : Type} [Fintype CV] [Nonempty CV]

/-- Expand a `ProbComp` uniform query step in `PMF.bind` form. -/
theorem eval_bind_unifFin (m : ℕ) (f : Fin (m + 1) → ProbComp β) (x : β) :
    ProbComp.eval (OracleComp.query m >>= f) x =
      ∑ c : Fin (m + 1), (PMF.uniformOfFintype (Fin (m + 1))) c * ProbComp.eval (f c) x := by
  change ProbComp.eval (ProbComp.unifFin m >>= f) x = _
  rw [ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.bind_apply, tsum_fintype]

/-- Commute a uniform `CV` draw past an independent `ProbComp` computation. -/
theorem eval_bind_uniform_comm (p : ProbComp α) (f : α → CV → ProbComp Bool) (b : Bool) :
    ProbComp.eval (p >>= fun x => ProbComp.uniform CV >>= fun v => f x v) b =
      ∑ v : CV, (PMF.uniformOfFintype CV) v * ProbComp.eval (p >>= fun x => f x v) b := by
  induction p using OracleComp.induction with
  | pure x =>
    simp [ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply, tsum_fintype]
  | query_bind m cont ih =>
    change ProbComp.eval ((OracleComp.query m >>= cont) >>= fun x =>
      ProbComp.uniform CV >>= fun v => f x v) b =
      ∑ v : CV, (PMF.uniformOfFintype CV) v *
        ProbComp.eval ((OracleComp.query m >>= cont) >>= fun x => f x v) b
    rw [bind_assoc, eval_bind_unifFin]
    simp_rw [ih, bind_assoc, eval_bind_unifFin, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Cslib.ProbComp
