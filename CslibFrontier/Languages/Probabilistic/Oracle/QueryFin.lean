/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Vector

/-!
# Index-checked tuples of oracle queries

`ProbOracleComp.queryFin f` queries an oracle on `f 0, ..., f (m - 1)` in order and returns the
answers as a function `Fin m → R`. Unlike `OracleComp.pi`, it assembles the answer tuple with a
direct index check instead of nested `Fin.cons`, so evaluating one coordinate of the result does
not force the strict `Fin.induction` recursion through all earlier coordinates in compiled code.

## Main definitions

* `Cslib.ProbOracleComp.queryFin`: index-checked tuple of `m` oracle queries.

## Main results

* `Cslib.ProbOracleComp.queryFin_eq_pi`: `queryFin f` is `OracleComp.pi` of the single queries
  `f i`, so all `OracleComp.pi` lemmas apply.
* `Cslib.ProbOracleComp.run_queryFin`: running `queryFin f` against a deterministic oracle `H`
  returns `fun i => H (f i)`.
* `Cslib.ProbOracleComp.isQueryBounded_queryFin`: `queryFin f` makes at most `m` queries.
-/

public section

namespace Cslib.ProbOracleComp

variable {D R : Type}

/-- Sequentially query an oracle on `f 0, ..., f (m - 1)`, returning the answers indexed by
`Fin m` via a direct index check (no nested `Fin.cons`). -/
@[expose] def queryFin : {m : ℕ} → (Fin m → D) → ProbOracleComp (fun _ : D => R) (Fin m → R)
  | 0, _ => pure Fin.elim0
  | _ + 1, f => do
    let r0 ← ProbOracleComp.query (f 0)
    let rs ← queryFin fun i => f i.succ
    pure fun i => if h : (i : ℕ) = 0 then r0 else rs (i.pred fun hi => h (by simp [hi]))

/-- `queryFin f` is the `OracleComp.pi` tuple of the single queries `f i`. -/
theorem queryFin_eq_pi : ∀ {m : ℕ} (f : Fin m → D),
    queryFin (R := R) f = OracleComp.pi fun i => ProbOracleComp.query (spec := fun _ : D => R) (f i)
  | 0, _ => rfl
  | m + 1, f => by
    rw [queryFin, OracleComp.pi_succ, queryFin_eq_pi fun i : Fin m => f i.succ]
    refine congrArg _ (funext fun r0 => ?_)
    rw [map_eq_bind_pure_comp]
    refine congrArg _ (funext fun rs => congrArg pure (funext fun i => ?_))
    cases i using Fin.cases <;> simp

/-- Running `queryFin f` against a deterministic oracle `H` returns `fun i => H (f i)`. -/
@[simp] theorem run_queryFin {m : ℕ} (H : D → R) (f : Fin m → D) :
    (queryFin f).run (fun d => pure (H d)) = pure fun i => H (f i) := by
  rw [queryFin_eq_pi]
  exact run_pi_query f H

/-- `queryFin f` makes at most `m` oracle queries. -/
theorem isQueryBounded_queryFin {m : ℕ} (f : Fin m → D) :
    (queryFin (R := R) f).IsQueryBounded m := by
  rw [queryFin_eq_pi]
  exact isQueryBounded_pi_query f

end Cslib.ProbOracleComp
