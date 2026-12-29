/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Influence
import Mathlib.Tactic.Ring

/-!
# Basic coordinate and total influence identities for constants and negation

This lightweight module provides the constant-function and sign-negation invariance lemmas for
coordinate influence `BitString.influence` and total influence `BitString.totalInfluence`,
separated from graph-boundary and worked-example developments so circuit and analysis clients can
import them directly.

## Main results

* `Cslib.BitString.influence_const`, `Cslib.BitString.totalInfluence_const`: constant functions
  have zero influence.
* `Cslib.BitString.influence_neg`, `Cslib.BitString.totalInfluence_neg`: negating a real function
  preserves coordinate and total influence.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §§2.2–2.3, Examples 2.15 and 2.30,
  pp. 46–47 and 50.
-/

public section

namespace Cslib.BitString

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Constant functions have zero coordinate influence
[O'Donnell, Example 2.15][ODonnell2014]. -/
@[simp] theorem influence_const (i : ι) (c : ℝ) : influence i (fun _ => c) = 0 := by
  simp [influence, derivative]

/-- Constant functions have zero total influence
[O'Donnell, Example 2.30][ODonnell2014]. -/
@[simp] theorem totalInfluence_const (c : ℝ) :
    totalInfluence (fun _ : ι → Bool => c) = 0 := by
  simp [totalInfluence]

/-- Negating a function preserves every coordinate influence
[O'Donnell, Example 2.15][ODonnell2014]. -/
@[simp] theorem influence_neg (i : ι) (f : (ι → Bool) → ℝ) :
    influence i (-f) = influence i f := by
  simp only [influence, derivative, Pi.neg_apply]
  refine expect_congr rfl fun x _ => ?_
  ring

/-- Negating a function preserves total influence
[O'Donnell, Example 2.30][ODonnell2014]. -/
@[simp] theorem totalInfluence_neg (f : (ι → Bool) → ℝ) :
    totalInfluence (-f) = totalInfluence f := by
  simp [totalInfluence]

end Cslib.BitString
