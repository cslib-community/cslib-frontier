/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Semantics

/-!
# Evaluation Support Inclusion

Connects positive-probability outcomes under `OracleComp.evalWith` to `OracleComp.support`
across independent query, reply, and output universes.

## Main results

* `Cslib.OracleComp.mem_support_of_mem_support_evalWith`: every outcome with positive probability
  under `OracleComp.evalWith h p` belongs to `p.support`.
-/

public section

namespace Cslib.OracleComp

universe u v w

/-- Every outcome with positive probability under `evalWith h` lies in `p.support`. -/
theorem mem_support_of_mem_support_evalWith {ι : Type u} {spec : OracleSpec.{u, v} ι}
    {α : Type w} {h : (q : ι) → PMF (spec q)} {p : OracleComp spec α} {a : α}
    (ha : a ∈ (evalWith h p).support) : a ∈ p.support :=
  supportWith_mono (fun _ => Set.subset_univ _) p (support_evalWith h p ▸ ha)

end Cslib.OracleComp
