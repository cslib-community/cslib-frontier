/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Computability.DecisionTree.IndependentRestriction
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for decision trees under restrictions of bounded independence

A non-vacuous instance of Lemma 56
(`Cslib.DecisionTree.toReal_toOuterMeasure_lt_complexity_comp_fill_le`): the parity of `32` bits,
read by `32` trees of depth `1`, under the restriction which leaves each bit free independently with
probability `1 / 32`. Its decision tree complexity exceeds `15` with probability below `1 / 2`.
-/

namespace Cslib.DecisionTree.Tests.IndependentRestriction

open Cslib.BitString Cslib.Probability Finset
open scoped BigOperators

/-- A word of `Fin 32` leaves a bit free if it is `0`, and otherwise fixes it to its parity. -/
private def decode (w : Fin 32) : Option Bool := if w = 0 then none else some (w.val.testBit 0)

/-- The restriction decoding `32` independent uniform words. -/
private noncomputable def law : _root_.PMF (PartialAssignment (Fin 32)) :=
  (PMF.uniformOfFintype (Fin 32 → Fin 32)).map fun w i => decode (w i)

private theorem law_independent (k : ℕ) : PMF.IsKWiseIndependentCoords k law :=
  (isKWiseIndependentHash_id k).isKWiseIndependentCoords_map fun _ w => decode w

private theorem law_free (i : Fin 32) :
    (law.toOuterMeasure {ρ | ρ i = none}).toReal = (32 : ℝ)⁻¹ := by
  classical
  have h := (isKWiseIndependentHash_id (X := Fin 32) (Y := Fin 32) 1).expect_prod (𝕜 := ℝ)
    (T := {i}) le_rfl fun _ y => if decode y = none then 1 else 0
  simp only [prod_singleton, id_eq, Fintype.expect_boole] at h
  have hzero : ({y | decode y = none} : Finset (Fin 32)) = {0} := by decide
  rw [law, _root_.PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_toReal,
    ← nnratCast_dens]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [h, hzero, dens_singleton, Fintype.card_fin]
  norm_num

example :
    (law.toOuterMeasure {ρ | 15 < complexity fun x : Fin 32 → Bool =>
        decide (Odd #{j | (node j (leaf false) (leaf true)).eval (ρ.fill x) = true})}).toReal <
      1 / 2 := by
  refine (toReal_toOuterMeasure_lt_complexity_comp_fill_le (k := 1) (s := 15) Nat.one_pos
    (law_independent _) (fun j => node j (leaf false) (leaf true)) (fun _ => by simp)
    (fun b => decide (Odd #{j | b j = true})) fun i => by rw [law_free]; norm_num).trans_lt ?_
  have h : 2 * Real.exp 1 ^ 2 / ((1 : ℕ) * ((15 : ℕ) + 1)) ≤ 0.924 := by
    have he := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le two_ne_zero
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  exact (pow_le_pow_left₀ (by positivity) h _).trans_lt (by norm_num)

-- Boundary witness at `T = 0, k = 1`: `hfree` holds vacuously while the denominator
-- `k * (s + 1) = 1` remains strictly positive (not relying on `div_zero`).
example :
    (law.toOuterMeasure {ρ | 0 < complexity fun x : Fin 32 → Bool =>
        (fun _ : Fin 0 → Bool => false) fun j =>
          (Fin.elim0 j : DecisionTree (Fin 32) Bool).eval (ρ.fill x)}).toReal ≤
      (2 * Real.exp 1 ^ 2 / ((1 : ℕ) * ((0 : ℕ) + 1))) ^ (0 + 1) :=
  toReal_toOuterMeasure_lt_complexity_comp_fill_le (β := Bool) (T := 0) (k := 1) (s := 0)
    Nat.one_pos (law_independent _) Fin.elim0 (fun j => j.elim0) (fun _ => false) fun _ => by simp

end Cslib.DecisionTree.Tests.IndependentRestriction
