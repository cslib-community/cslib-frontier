/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Hastad.AverageCase
public import CslibFrontier.Computability.Circuit.Boolean.Hastad.ParityCorrelation
import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Computability.Circuit.CompositionDepth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for average-case Håstad parity correlation and AC⁰ Nisan–Wigderson bounds

Ordinary-import client checks and non-vacuity witnesses for
`Cslib.Circuits.Boolean.Hastad.abs_parity_agree_sub_half_le`,
`Cslib.Circuits.Boolean.Hastad.nw_unbounded_advantage_le`,
`Cslib.two_pow_mul_parity_bias_le_size`, and
`Cslib.cai_parity_circuit_error_lower_bound`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.HastadAverageCase

open Filter Finset
open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded Cslib.Circuits.Boolean.Hastad
open Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson
open scoped Topology

/-! ### Finite parity bounds with free negations (`depthWith andOrCost < depth`) -/

/-- A circuit with a negated constant gate has `depth = 2` yet `depthWith andOrCost = 1`. -/
private def negatedFalseCircuit (n : ℕ) : Circuit Unbounded.signature n 1 :=
  notCircuit (.id _) (constCircuit (.id _) false)

private theorem depthWith_negatedFalseCircuit (n : ℕ) :
    (negatedFalseCircuit n).depthWith Unbounded.andOrCost ≤ 1 := by
  dsimp [negatedFalseCircuit, notCircuit, constCircuit]
  refine (Circuit.depthWith_comp_le (σ := Unbounded.signature) andOrCost _ _).trans ?_
  simp only [Circuit.mapOp_id, Circuit.depthWith_oneGate, andOrCost_not, andOrCost_or, zero_add,
    le_refl]

private theorem size_negatedFalseCircuit (n : ℕ) :
    (negatedFalseCircuit n).size = 2 := by
  simp [negatedFalseCircuit]

/-- Non-vacuous witness for `abs_parity_agree_sub_half_le` at `n = 34`, `s = 2`, `e = 0`,
exercising free negations (`depthWith andOrCost ≤ 1` with `size = 2`, giving a nontrivial bound
`2 / 8 = 1 / 4 < 1 / 2`). -/
example :
    |(#{x : BitString 34 |
        (negatedFalseCircuit 34).eval Unbounded.interpretation x 0 = parity 34 x} : ℝ) /
        (2 : ℝ) ^ 34 - 1 / 2| ≤ (2 : ℝ) / (2 : ℝ) ^ 3 := by
  simpa only [size_negatedFalseCircuit, Nat.cast_ofNat] using
    abs_parity_agree_sub_half_le (n := 34) (s := 2) (e := 0) (negatedFalseCircuit 34)
      (by decide) (depthWith_negatedFalseCircuit 34) (by decide)

/-- Non-vacuous witness for `two_pow_mul_parity_bias_le_size` at `N = 34`, `s = 2`, `d = 1`. -/
example :
    2 ^ 2 * 2 ^ 34 ≤
      2 ^ 2 * (2 * #{x : BitString 34 |
        (negatedFalseCircuit 34).eval Unbounded.interpretation x 0 ≠ parity 34 x}) +
        2 * 2 ^ 34 := by
  simpa only [size_negatedFalseCircuit] using
    two_pow_mul_parity_bias_le_size (N := 34) (s := 2) (d := 1) (negatedFalseCircuit 34)
      (by decide) (depthWith_negatedFalseCircuit 34) (by decide) (by decide)

/-! ### Cai's asymptotic bound on general widths, `C.depth ≤ k`, and base-2 thresholds -/

/-- `cai_parity_circuit_error_lower_bound` applies to arbitrary input widths (not only powers of
two) and directly implies the specialization to `C.depth ≤ k` and base-2 size thresholds. -/
theorem cai_depth_baseTwo_of_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ α : ℕ → ℝ, Tendsto α atTop (𝓝 (1 / 2 : ℝ)) ∧
      ∀ (n : ℕ) (C : Circuit Unbounded.signature n 1),
        C.depth ≤ k →
        (C.size : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / (4 * (k + 1 : ℝ)))) →
        α n * (2 : ℝ) ^ n <
          (#{x : BitString n |
            C.eval Unbounded.interpretation x 0 ≠ parity n x} : ℝ) := by
  obtain ⟨α, hα, hbound⟩ := cai_parity_circuit_error_lower_bound k hk
  refine ⟨α, hα, fun n C hd hsz => hbound n C
    ((C.depthWith_le_depth Unbounded.andOrCost_le_one).trans hd) ?_⟩
  refine hsz.trans ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hy : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (4 * (k + 1 : ℝ))) := by positivity
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Non-vacuous instantiation of `cai_parity_circuit_error_lower_bound` at an odd width `n = 3`
and at a power-of-two width `n = 2 ^ 3`. -/
example :
    ∃ α : ℕ → ℝ, Tendsto α atTop (𝓝 (1 / 2 : ℝ)) ∧
      α 3 * (2 : ℝ) ^ 3 <
        (#{x : BitString 3 |
          (constCircuit (.id _) false).eval Unbounded.interpretation x 0 ≠ parity 3 x} : ℝ) ∧
      α (2 ^ 3) * (2 : ℝ) ^ (2 ^ 3) <
        (#{x : BitString (2 ^ 3) |
          (constCircuit (.id _) false).eval Unbounded.interpretation x 0 ≠
            parity (2 ^ 3) x} : ℝ) := by
  obtain ⟨α, hα, hbound⟩ := cai_parity_circuit_error_lower_bound 2 (by decide)
  have hdw (n : ℕ) : (constCircuit (n := n) (.id _) false).depthWith Unbounded.andOrCost ≤ 2 := by
    simp [constCircuit]
  have hsz (n : ℕ) :
      ((constCircuit (n := n) (.id _) false).size : ℝ) ≤
        Real.exp ((n : ℝ) ^ ((1 : ℝ) / (4 * ((2 : ℕ) + 1 : ℝ)))) := by
    simp only [size_constCircuit, Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  exact ⟨α, hα, hbound 3 _ (hdw 3) (hsz 3), hbound (2 ^ 3) _ (hdw (2 ^ 3)) (hsz (2 ^ 3))⟩

/-! ### Non-vacuous witness for `nw_unbounded_advantage_le` -/

/-- A trivial 1-block design on `q` bits (`M = 1`, `a = 0`, `L = q`). -/
private def singleBlockDesign (q : ℕ) : Design q q 0 1 where
  block _ := Finset.univ
  card_block _ := by simp
  card_inter_le {i j} hij := (hij (Subsingleton.elim i j)).elim

/-- Non-vacuous witness for `nw_unbounded_advantage_le` at `q = 1122`, `M = 1`, `a = 0`, `s = 2`,
`d = 0`, with a negated projection distinguisher (`depthWith andOrCost = 0`, `depth = 1`). -/
example :
    let G : Circuit Unbounded.signature 1 1 :=
      notCircuit (.id _) (Circuit.wiring Unbounded.signature fun _ => 0)
    |((generator (singleBlockDesign 1122) (parity 1122)).realExperiment
        (fun y => _root_.PMF.pure (G.eval Unbounded.interpretation y 0)) true).toReal -
      (Generator.idealExperiment
        (fun y => _root_.PMF.pure (G.eval Unbounded.interpretation y 0)) true).toReal| ≤
      (1 : ℝ) * ((G.size + 1 * (2 ^ 0 * (0 + 1) + 1) + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (2 + 1) := by
  intro G
  have hdw : G.depthWith Unbounded.andOrCost ≤ 0 := by
    dsimp [G, notCircuit]
    refine (Circuit.depthWith_comp_le (σ := Unbounded.signature) andOrCost _ _).trans ?_
    simp [Circuit.depthWith_wiring]
  simpa only [Nat.cast_one] using
    nw_unbounded_advantage_le (s := 2) (d := 0) (singleBlockDesign 1122) (by decide) G
      (by decide) hdw (by decide)

end CslibFrontierTests.Computability.Circuit.Boolean.HastadAverageCase
