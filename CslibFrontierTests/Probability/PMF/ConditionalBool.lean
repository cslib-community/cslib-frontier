/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.ConditionalBool
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Probability.PMF.ConditionalBool` and `pi_iid_freq_hoeffding_union`

Concrete witnesses exercising:
* `Cslib.Probability.PMF.small_conditionalSnd_bool_le` on a biased correlated distribution over
  `Bool × Bool` and over an infinite observation type `ℕ × Bool`;
* `Cslib.Probability.PMF.pi_iid_freq_hoeffding_union` at `m = 0` (both empty and nonempty index
  types) and at `m = 4` on a two-coordinate biased Boolean family.
-/

namespace CslibFrontierTests.Probability.PMF.ConditionalBool

open Cslib.Probability.PMF
open scoped BigOperators

/-- Concrete witnesses for `small_conditionalSnd_bool_le` (both finite and infinite observation
types) and `pi_iid_freq_hoeffding_union` (empty index, `m = 0`, and nontrivial `m = 4`). -/
example :
    let coin34 : PMF Bool := coin ⟨3 / 4, by norm_num, by norm_num⟩
    let coin14 : PMF Bool := coin ⟨1 / 4, by norm_num, by norm_num⟩
    let Sbool : PMF (Bool × Bool) :=
      (coin ⟨1 / 2, by norm_num, by norm_num⟩).bind fun p =>
        (if p then coin34 else coin14).map (p, ·)
    let Snat : PMF (ℕ × Bool) := coin34.map (0, ·)
    let q : Fin 2 → PMF Bool := fun i => if i = 0 then coin34 else coin14
    (Sbool.toOuterMeasure {pa | (conditionalSnd Sbool pa.1 pa.2).toReal < 1 / 3}).toReal ≤ 1 / 3 ∧
    (Snat.toOuterMeasure {pa | (conditionalSnd Snat pa.1 pa.2).toReal < 1 / 3}).toReal ≤ 1 / 3 ∧
    ((pi fun _ : Empty => pi fun _ : Fin 0 => coin34).toOuterMeasure
      {ω | ∃ i : Empty, (1 / 4 : ℝ) ≤
        |(∑ j : Fin 0, if ω i j = true then (1 : ℝ) else 0) / ((0 : ℕ) : ℝ) -
          (coin34 true).toReal|}).toReal ≤ 0 ∧
    ((pi fun i : Fin 2 => pi fun _ : Fin 0 => q i).toOuterMeasure
      {ω | ∃ i : Fin 2, (1 / 4 : ℝ) ≤
        |(∑ j : Fin 0, if ω i j = true then (1 : ℝ) else 0) / ((0 : ℕ) : ℝ) -
          (q i true).toReal|}).toReal ≤ 4 ∧
    ((pi fun i : Fin 2 => pi fun _ : Fin 4 => q i).toOuterMeasure
      {ω | ∃ i : Fin 2, (1 / 4 : ℝ) ≤
        |(∑ j : Fin 4, if ω i j = true then (1 : ℝ) else 0) / ((4 : ℕ) : ℝ) -
          (q i true).toReal|}).toReal ≤
      2 * (2 : ℝ) * Real.exp (-2 * (4 : ℝ) * (1 / 4 : ℝ) ^ 2) := by
  intro coin34 coin14 Sbool Snat q
  refine ⟨small_conditionalSnd_bool_le Sbool (by norm_num) (by norm_num),
    small_conditionalSnd_bool_le Snat (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · simpa only [Fintype.card_empty, Nat.cast_zero, mul_zero, zero_mul] using
      pi_iid_freq_hoeffding_union (m := 0) (fun _ : Empty => coin34) (fun _ => true)
        (γ := 1 / 4) (by norm_num)
  · refine (pi_iid_freq_hoeffding_union (m := 0) q (fun _ => true) (γ := 1 / 4)
      (by norm_num)).trans_eq ?_
    simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero,
      mul_one]
    norm_num
  · simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      pi_iid_freq_hoeffding_union (m := 4) q (fun _ => true) (γ := 1 / 4) (by norm_num)

end CslibFrontierTests.Probability.PMF.ConditionalBool
