/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Retry
public import CslibFrontier.Languages.Probabilistic.SupportEval
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.PMF.Option

/-!
# Tests for Option-Mapping, Support Inclusion, and Support-Guarded Partial Sequencing

Exercises `Cslib.Probability.PMF.map_optionMap_apply_none`,
`Cslib.OracleComp.mem_support_of_mem_support_evalWith`,
`Cslib.OracleComp.evalWith_map_option_none`, and the support-guarded
`Cslib.OracleComp.evalWith_bind_elim_none_le` via plain `public import`, including independent
output universes (`Type 1` outputs over a `Type 0` oracle) and a non-vacuous boundary case where
the continuation fails with probability `1` outside `(evalWith h program).support`.
-/

open Cslib Cslib.OracleComp
open scoped ENNReal unitInterval

public section

namespace CslibFrontierTests.Languages.Probabilistic.SupportEval

/-- Single-bit oracle interface in `Type 0` used to test `Type 1`-valued oracle programs. -/
abbrev bitSpec : OracleSpec.{0, 0} Unit := fun _ => Bool

/-- Deterministic oracle handler always answering `false`. -/
@[expose] noncomputable def falseOracle : (q : Unit) → PMF (bitSpec q) :=
  fun _ => PMF.pure false

/-- `map_optionMap_apply_none` preserves the `none` mass of a mixed `Option` distribution. -/
theorem map_optionMap_apply_none_mixed (q : I) :
    let p : PMF (Option Bool) :=
      (Cslib.Probability.PMF.coin q).map fun b => if b then some b else none
    p.map (Option.map not) none = p none :=
  Cslib.Probability.PMF.map_optionMap_apply_none _ not

/-- `mem_support_of_mem_support_evalWith` transfers `evalWith`-support to `OracleComp.support`
across an independent output universe (`Type 1` over a `Type 0` oracle). -/
theorem mem_support_of_mem_support_evalWith_ulift :
    let prog : OracleComp bitSpec (ULift.{1} Bool) :=
      PFunctor.FreeM.bind (OracleComp.query ()) fun b => pure (ULift.up b)
    ULift.up false ∈ prog.support := by
  intro prog
  have hev : evalWith falseOracle prog = PMF.pure (ULift.up false) := by
    simp [prog, falseOracle]
  refine OracleComp.mem_support_of_mem_support_evalWith (h := falseOracle) ?_
  rw [hev]
  exact (PMF.mem_support_pure_iff _ _).mpr rfl

/-- `evalWith_map_option_none` holds across an independent output universe (`Type 1`). -/
theorem evalWith_map_option_none_ulift :
    let prog : OracleComp bitSpec (Option (ULift.{1} Bool)) :=
      PFunctor.FreeM.bind (OracleComp.query ()) fun b =>
        pure (if b then some (ULift.up b) else none)
    evalWith falseOracle (Option.map (fun x => ULift.up (!x.down)) <$> prog) none = 1 := by
  intro prog
  rw [OracleComp.evalWith_map_option_none]
  have hev : evalWith falseOracle prog = PMF.pure none := by
    simp [prog, falseOracle]
  rw [hev, PMF.pure_apply_self]

/-- Non-vacuous support-guard boundary test for `evalWith_bind_elim_none_le` in an independent
output universe (`Type 1`): `prog` only returns `some (ULift.up false)` with positive probability
under `falseOracle`, while `next (ULift.up true)` fails with probability `1`. -/
theorem evalWith_bind_elim_none_le_support_boundary :
    let prog : OracleComp bitSpec (Option (ULift.{1} Bool)) :=
      PFunctor.FreeM.bind (OracleComp.query ()) fun b => pure (some (ULift.up b))
    let next : ULift.{1} Bool → OracleComp bitSpec (Option (ULift.{1} Unit)) :=
      fun b => if b.down then pure none else pure (some (ULift.up ()))
    evalWith falseOracle (next (ULift.up true)) none = 1 ∧
      evalWith falseOracle (prog >>= fun o => o.elim (pure none) next) none ≤ 0 := by
  intro prog next
  refine ⟨by simp [next], ?_⟩
  have hev : evalWith falseOracle prog = PMF.pure (some (ULift.up false)) := by
    simp [prog, falseOracle]
  have hle := OracleComp.evalWith_bind_elim_none_le falseOracle prog next (c := 0) fun a ha => by
    rw [hev, PMF.mem_support_pure_iff, Option.some.injEq] at ha
    subst ha
    simp [next]
  simpa only [hev, PMF.pure_apply, reduceCtorEq, ↓reduceIte, zero_add] using hle

end CslibFrontierTests.Languages.Probabilistic.SupportEval
