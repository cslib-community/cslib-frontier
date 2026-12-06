/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.PCP.Approximation.MaxThreeSAT
import CslibFrontier.Foundations.Data.Nat.LogRpow

/-!
# Fixed-power lower bounds for gap Max-3SAT

Under deterministic or randomized SH, the encoded arithmetic PCP reduction rules out time
with exponent power below a fixed positive threshold in the output clause count. The
reduction preserves the promise and incurs polynomial clause growth. The time bounds allow
a polynomial factor in the actual encoding length. A reduction with nearly linear clause
growth would give the lower bound at every positive exponent power below one.

## Main results

* `Cslib.Complexity.exists_gapThreeSAT_power_lower_bounds`: fixed-power bounds for zero-error
  and bounded-error solvers under the corresponding satisfiability hypotheses.
* `Cslib.Complexity.gapThreeSAT_power_lower_bounds_of_nearLinear_reduction`: the transfer
  for all subunit powers given a nearly linear clause bound.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL PromiseProblem Turing.MultiTapeTM

private theorem gapThreeSAT_power_lower_bounds_of_clause_power_bound
    {f : CNF ℕ → CNF ℕ} {gap b p : ℝ} {K : ℕ}
    (hf : ComputableInPolyTime f encCNF encCNF)
    (hyes : Set.MapsTo f (ofSet SAT).yes (GapThreeSAT gap).yes)
    (hno : Set.MapsTo f (ofSet SAT).no (GapThreeSAT gap).no)
    (hsize : ∀ φ, let s : ℕ := φ.numVars + φ.length + φ.vars.length
      ((f φ).length + 1 : ℝ) ≤ (K + 1 : ℝ) * (s + 1 : ℝ) ^ b)
    (hb : 0 < b) (hp : 0 < p) (hsmall : b * p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapThreeSAT gap)
      encCNF ErrorModel.deterministic List.length p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapThreeSAT gap)
      encCNF ErrorModel.bounded List.length p) := by
  refine ⟨?_, ?_⟩
  · intro hSH h
    exact hSH _ (mul_pos hb hp) hsmall (solvesWithErrorInPowerExpTime_deterministic_iff.mp
      (h.of_polyTime_promiseReduction (A := ofSet SAT) hf hyes hno hsize hb.le hp.le))
  · intro hSH h
    exact hSH _ (mul_pos hb hp) hsmall
      (h.of_polyTime_promiseReduction (A := ofSet SAT) hf hyes hno hsize hb.le hp.le)

/-- There is a positive integer `d` such that SH excludes zero-error solvers of the fixed
Max-3SAT gap at every positive power `p < 1 / d` of the clause count. Randomized SH excludes
two-sided bounded-error solvers at the same powers. The threshold comes from the polynomial
clause growth of the encoded arithmetic PCP reduction. -/
theorem exists_gapThreeSAT_power_lower_bounds :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      (SH → ¬SolvesWithErrorInPowerExpTime (GapThreeSAT (1 - 1 / (3 * 2 ^ 77)))
        encCNF ErrorModel.deterministic List.length p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (GapThreeSAT (1 - 1 / (3 * 2 ^ 77)))
        encCNF ErrorModel.bounded List.length p) := by
  obtain ⟨f, C, d, hf, hyes, hno, hlen⟩ := exists_polynomial_clause_reduction_SAT_GapThreeSAT
  let μ (φ : CNF ℕ) := φ.numVars + φ.length + φ.vars.length
  have hsize (φ : CNF ℕ) :
      ((f φ).length + 1 : ℝ) ≤ (C + 1 : ℝ) * (μ φ + 1 : ℝ) ^ ((d + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    have hbase : φ.to3CNF.length + 1 ≤ μ φ + 1 := by
      dsimp only [μ]
      have := φ.length_to3CNF_le
      omega
    have hpow : (φ.to3CNF.length + 1) ^ d ≤ (μ φ + 1) ^ (d + 1) :=
      (Nat.pow_le_pow_left hbase d).trans (Nat.pow_le_pow_right (Nat.le_add_left _ _) (by omega))
    have hpos : 1 ≤ (μ φ + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
    have hnat : (f φ).length + 1 ≤ (C + 1) * (μ φ + 1) ^ (d + 1) := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add ((hlen φ).trans (Nat.mul_le_mul_left C hpow)) hpos
    exact_mod_cast hnat
  exact ⟨d + 1, Nat.succ_pos _, fun p hp hp' =>
    gapThreeSAT_power_lower_bounds_of_clause_power_bound hf hyes hno hsize (by positivity) hp hp'⟩

/-- A conditional exponent-transfer step toward [MITHardnessGroup2026SH, v2, Corollary 5.1].
Given a polynomial-time SAT reduction to gap Max-3SAT whose output clause count grows
by at most a polylogarithmic factor, every power strictly below one transfers to a
power strictly below one on SAT. The construction of that reduction is supplied by
the caller. The result applies to deterministic SH and bounded-error randomized SH. -/
theorem gapThreeSAT_power_lower_bounds_of_nearLinear_reduction
    {f : CNF ℕ → CNF ℕ} {C d : ℕ} {gap : ℝ}
    (hf : ComputableInPolyTime f encCNF encCNF)
    (hyes : Set.MapsTo f (ofSet SAT).yes (GapThreeSAT gap).yes)
    (hno : Set.MapsTo f (ofSet SAT).no (GapThreeSAT gap).no)
    (hlen : ∀ φ, let s : ℕ := φ.numVars + φ.length + φ.vars.length
      (f φ).length ≤ C * (s + 1) * (s.size + 1) ^ d)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapThreeSAT gap)
      encCNF ErrorModel.deterministic List.length p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapThreeSAT gap)
      encCNF ErrorModel.bounded List.length p) := by
  let μ (φ : CNF ℕ) := φ.numVars + φ.length + φ.vars.length
  let δ := (1 - p) / (2 * p)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hp') (by positivity)
  have hpower : (1 + δ) * p = (1 + p) / 2 := by
    dsimp only [δ]
    field_simp [hp.ne']
    ring
  have hsmall : (1 + δ) * p < 1 := by
    rw [hpower]
    linarith
  obtain ⟨D, -, hlog⟩ := Nat.exists_size_add_one_pow_le_mul_rpow d hδ
  obtain ⟨K, hK⟩ := exists_nat_ge ((C + 1 : ℝ) * D)
  have hsize (φ : CNF ℕ) :
      ((f φ).length + 1 : ℝ) ≤ (K + 1 : ℝ) * (μ φ + 1 : ℝ) ^ (1 + δ) := by
    let s := μ φ
    have hnat : (f φ).length + 1 ≤ (C + 1) * (s + 1) * (s.size + 1) ^ d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
      exact Nat.add_le_add (hlen φ) (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
    calc ((f φ).length + 1 : ℝ) ≤ (C + 1) * (s + 1) * ((s.size + 1 : ℕ) : ℝ) ^ d := by
           exact_mod_cast hnat
      _ ≤ (C + 1) * (s + 1) * (D * (s + 1 : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left (hlog s) (by positivity)
      _ = ((C + 1) * D) * (s + 1 : ℝ) ^ (1 + δ) := by
        rw [Real.rpow_add (by positivity), Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hK.trans (by linarith)) (by positivity)
  exact gapThreeSAT_power_lower_bounds_of_clause_power_bound hf hyes hno hsize
    (by positivity) hp hsmall

end Cslib.Complexity
