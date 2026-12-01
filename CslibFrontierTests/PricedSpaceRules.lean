/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Placed

/-! Tests for the sum rule of priced spaces, through an ordinary import, at its two boundaries:
one summand costs nothing extra, and zero summands need no price bound but still count. -/

namespace CslibFrontierTests.PricedSpaceRules

open Cslib Cslib.PartyTensor

variable {K : Type} [Field K] {X : Type} [PseudoMetricSpace X] (P : PricedSpace K X)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

-- One summand: the charge `D_z log 1` vanishes.
example (z : I → X) {s : PartyTensor K I} {b : Fin 1 → PartyTensor K I} (hs : s.CoveredBy b)
    {y : ∀ p, s.Index p} (hy : s.entry y ≠ 0) {c : ℝ} (hb : P.price z (b 0) ≤ c) :
    P.price z s ≤ c := by
  simpa using P.price_le_of_coveredBy z hs hy fun k => .inr (Subsingleton.elim k 0 ▸ hb)

-- A zero summand needs no price bound, but it counts in `L`.
example (z : I → X) {s t u : PartyTensor K I} (hs : s.CoveredBy ![t, u]) (hu : ∀ x, u.entry x = 0)
    {y : ∀ p, s.Index p} (hy : s.entry y ≠ 0) {c : ℝ} (ht : P.price z t ≤ c) :
    P.price z s ≤ c + P.scale z * Real.log 2 := by
  have h := P.price_le_of_coveredBy z hs hy fun k => by
    fin_cases k
    · exact .inr ht
    · exact .inl hu
  simpa using h

end CslibFrontierTests.PricedSpaceRules
