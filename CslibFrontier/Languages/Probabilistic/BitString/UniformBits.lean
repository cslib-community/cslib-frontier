/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Probability.BitString

/-!
# Single-draw uniform bit-string sampler

`BitString.uniformBits n` draws an `n`-bit word uniformly in a single `ProbComp.uniform` call
over `Fin n → Bool`, matching `BitString.uniformList n` in distribution while costing `1`
oracle query for every `n`.

## Main definitions

* `Cslib.BitString.uniformBits`: single-draw uniform `List Bool` sampler.

## Main results

* `Cslib.BitString.eval_uniformBits`: exact agreement with `BitString.uniformList n`.
* `Cslib.BitString.uniformBits_isQueryBounded`: unit oracle-query budget for every `n`.
-/

public section

namespace Cslib.BitString

open Cslib.Probability

/-- Single-draw uniform `n`-bit word sampler: evaluates to `BitString.uniformList n` in one
`ProbComp.unifFin` call for every `n`. -/
@[expose] noncomputable def uniformBits (n : ℕ) : ProbComp (List Bool) :=
  List.ofFn <$> ProbComp.uniform (Fin n → Bool)

/-- `uniformBits n` has exact distribution `BitString.uniformList n`. -/
@[simp] theorem eval_uniformBits (n : ℕ) : (uniformBits n).eval = uniformList n := by
  simp only [uniformBits, ProbComp.eval_map, ProbComp.eval_uniform, uniformList]

/-- `uniformBits n` makes at most `1` uniform draw for every `n`. -/
theorem uniformBits_isQueryBounded (n : ℕ) : (uniformBits n).IsQueryBounded 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (spec := unifSpec) (cost := fun _ => 1) _))

end Cslib.BitString
