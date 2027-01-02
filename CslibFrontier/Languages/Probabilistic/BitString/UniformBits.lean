/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Probability.BitString
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.UniformRelabel

/-!
# Single-draw uniform bit-string sampler

`BitString.uniformBits n` draws an `n`-bit word uniformly in a single `ProbComp.unifFin` call
via `BitString.lowBits`, matching `BitString.uniformList n` in distribution while costing `1`
oracle query for every `n`.

## Main definitions

* `Cslib.BitString.uniformBits`: computable single-draw uniform `List Bool` sampler.

## Main results

* `Cslib.BitString.eval_uniformBits`: exact agreement with `BitString.uniformList n`.
* `Cslib.BitString.eval_uniformBits_le`: point-mass upper bound `((2 : ℝ≥0) ^ n)⁻¹`.
* `Cslib.BitString.uniformBits_isQueryBounded`: unit oracle-query budget for every `n`.
-/

public section

namespace Cslib.BitString

open Cslib.Probability
open scoped NNReal

/-- Single-draw uniform `n`-bit word sampler: computes `lowBits n` on one `ProbComp.unifFin`
draw and evaluates to `BitString.uniformList n` for every `n`. -/
@[expose] def uniformBits (n : ℕ) : ProbComp (List Bool) :=
  (fun k : Fin (2 ^ n - 1 + 1) => lowBits n k.val) <$> ProbComp.unifFin (2 ^ n - 1)

/-- `uniformBits n` has exact distribution `BitString.uniformList n`. -/
@[simp] theorem eval_uniformBits (n : ℕ) : (uniformBits n).eval = uniformList n := by
  have hcard : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel Nat.one_le_two_pow
  let e : Fin (2 ^ n - 1 + 1) ≃ (Fin n → Bool) := (finCongr hcard).trans (equivFin n).symm
  rw [uniformBits, ProbComp.eval_map, ProbComp.eval_unifFin, uniformList]
  relabel_uniform e with k
  exact lowBits_eq_ofFn_equivFin_symm n (finCongr hcard k)

/-- Every bit string has probability at most `((2 : ℝ≥0) ^ n)⁻¹` under `uniformBits n`. -/
theorem eval_uniformBits_le (n : ℕ) (w : List Bool) :
    (uniformBits n).eval w ≤ ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [eval_uniformBits]
  have h := uniformList_apply_le n w
  simpa only [ENNReal.coe_inv (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat,
    one_div] using h

/-- `uniformBits n` makes at most `1` uniform draw for every `n`. -/
theorem uniformBits_isQueryBounded (n : ℕ) : (uniformBits n).IsQueryBounded 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

end Cslib.BitString
