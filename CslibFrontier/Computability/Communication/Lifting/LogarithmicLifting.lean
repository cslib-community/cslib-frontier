/-
Copyright (c) 2026 Sam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.GeneralDiscrepancyLifting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.RealLog

/-!
# Deterministic lifting for arbitrary positive discrepancy exponents and logarithmic bounds

For every fixed `η > 0`, choose an integer `k ≤ 1 / (2 * η) + 1` with `2 * k * η ≥ 1`. Taking a
real root of the alphabet size supplies the base used by the polynomial parameter certificate
without restricting the alphabet size to a perfect power. Every alphabet size
`m ≥ n ^ (2048 * k ^ 2)` and gadget of uniform discrepancy at most `m ^ (-η)` then admits a
correct decision-tree simulation satisfying `m ^ queryDepth ≤ 8 ^ (256 * k * communicationDepth)`.
Taking logarithms yields the deterministic query-to-communication lower bound
`queryDepth * log m ≤ 768 * k * communicationDepth * log 2` and the equivalent bit-length form.

This is the deterministic part of CFKMP, arXiv:1904.13056v4, Theorem 1.2, with conservative
constants and an arbitrary finite alphabet represented by `Fin m`. Randomized lifting and
round-sensitive refinements are not claimed. The proof uses the elementary fourth-power XOR
estimate already documented in this development, rather than the paper's sharper cited result.
-/

public section

namespace Cslib.Communication.Lifting

open Probability

/-! ### Real-root parameters for arbitrary positive discrepancy exponents -/

/-- Choose a reciprocal-integer exponent with an explicit bound on the integer parameter. -/
theorem exists_density_exponent_le {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, 1 ≤ k ∧ 1 ≤ 2 * (k : ℝ) * η ∧ (k : ℝ) ≤ 1 / (2 * η) + 1 := by
  let k := ⌊1 / (2 * η)⌋₊ + 1
  have hlo : 1 / (2 * η) < (k : ℝ) := by
    simpa only [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / (2 * η))
  have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * η)).mp hlo
  have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 / (2 * η))
  refine ⟨k, Nat.le_add_left 1 _, by nlinarith, ?_⟩
  push_cast [k]
  linarith

/-- Every positive discrepancy exponent admits a reciprocal-integer lower bound. -/
theorem exists_density_exponent {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, 1 ≤ k ∧ 1 ≤ 2 * (k : ℝ) * η := by
  obtain ⟨k, hk, hηk, _⟩ := exists_density_exponent_le hη
  exact ⟨k, hk, hηk⟩

/-- Taking a real root supplies the polynomial base for any sufficiently large alphabet.
The hypothesis on `η` transfers the original discrepancy bound to the integer-parameter one. -/
theorem density_root_parameters {M N D η : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hη : 1 ≤ 2 * (k : ℝ) * η)
    (hN : 2 ≤ N) (hM : N ^ (2048 * k ^ 2) ≤ M) (hD : D ≤ M ^ (-η)) :
    let B := M ^ (((2048 * k ^ 2 : ℕ) : ℝ)⁻¹)
    2 ≤ B ∧ N ≤ B ∧ M = B ^ (2048 * k ^ 2) ∧ D ≤ (B ^ (1024 * k))⁻¹ := by
  let K := 2048 * k ^ 2
  have hKpos : (0 : ℝ) < K := by positivity
  have hMone : 1 ≤ M := (one_le_pow₀ (by linarith : 1 ≤ N)).trans hM
  let B := M ^ ((K : ℝ)⁻¹)
  have hMB : M = B ^ K := by real_log [B]
  have hNB : N ≤ B := by
    have : N ^ K ≤ B ^ K := hMB ▸ hM
    real_log [this]
  have hBtwo : 2 ≤ B := hN.trans hNB
  refine ⟨hBtwo, hNB, hMB, hD.trans ?_⟩
  change M ^ (-η) ≤ (B ^ (1024 * k))⁻¹
  rw [hMB]
  have hη' : (1024 * k : ℝ) ≤ 2048 * (k : ℝ) ^ 2 * η := by
    nlinarith [mul_le_mul_of_nonneg_left hη (by positivity : (0 : ℝ) ≤ 1024 * (k : ℝ))]
  real_log [K, hη', Real.log_nonneg (by linarith : (1 : ℝ) ≤ B)]

/-! ### Exponent lifting -/

/-- General discrepancy-exponent lifting with an explicit integer parameter. -/
theorem exists_decisionTree_of_discrepancy_exponent {n m k : ℕ} [NeZero m] {η : ℝ} {O : Type*}
    (hk : 1 ≤ k) (hη : 1 ≤ 2 * (k : ℝ) * η)
    (hn : 2 ≤ n) (hm : n ^ (2048 * k ^ 2) ≤ m)
    (g : Fin m → Fin m → Bool)
    (hdisc : discrepancy (PMF.uniformOfFintype (Fin m × Fin m)) g ≤ (m : ℝ) ^ (-η))
    (R : (Fin n → Bool) → O → Prop)
    (p : Protocol (Fin n → Fin m) (Fin n → Fin m) O)
    (hp : ∀ x y, R (fun i => g (x i) (y i)) (p.run x y)) :
    ∃ t : DecisionTree (Fin n) O, (∀ z, R z (t.eval z)) ∧
      (m : ℝ) ^ t.depth ≤ 8 ^ (256 * k * p.depth) := by
  obtain ⟨hB, hnB, hMB, hd⟩ := density_root_parameters hk hη
    (show (2 : ℝ) ≤ n by exact_mod_cast hn)
    (show (n : ℝ) ^ (2048 * k ^ 2) ≤ m by exact_mod_cast hm) hdisc
  exact exists_decisionTree_of_parameter_discrepancy_alphabet g hk hB hn hnB hMB hd R p hp

/-- For every positive discrepancy exponent, one parameter works uniformly for every outer
relation, every sufficiently large alphabet, and every protocol solving its gadget composition. -/
theorem exists_general_lifting_parameter {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ 1 / (2 * η) + 1 ∧
      ∀ (n m : ℕ) [NeZero m], 2 ≤ n → n ^ (2048 * k ^ 2) ≤ m →
      ∀ (g : Fin m → Fin m → Bool),
      discrepancy (PMF.uniformOfFintype (Fin m × Fin m)) g ≤ (m : ℝ) ^ (-η) →
      ∀ (O : Type*) (R : (Fin n → Bool) → O → Prop)
        (p : Protocol (Fin n → Fin m) (Fin n → Fin m) O),
      (∀ x y, R (fun i => g (x i) (y i)) (p.run x y)) →
      ∃ t : DecisionTree (Fin n) O, (∀ z, R z (t.eval z)) ∧
        (m : ℝ) ^ t.depth ≤ 8 ^ (256 * k * p.depth) := by
  obtain ⟨k, hk, hηk, hupper⟩ := exists_density_exponent_le hη
  refine ⟨k, hk, hupper, ?_⟩
  intro n m _ hn hm g hd O R p hp
  exact exists_decisionTree_of_discrepancy_exponent hk hηk hn hm g hd R p hp

/-! ### Logarithmic query bounds -/

/-- Taking logarithms of the simulator's power estimate. -/
theorem queryDepth_mul_log_le {m : ℝ} {d k c : ℕ} (hm : 0 < m)
    (h : m ^ d ≤ (8 : ℝ) ^ (256 * k * c)) :
    (d : ℝ) * Real.log m ≤ 768 * k * c * Real.log 2 := by
  real_log [h]

/-- A polynomial alphabet threshold is equivalent to a linear lower bound on bit length. -/
theorem polynomial_le_two_pow_iff {n C b : ℕ} (hn : 0 < n) :
    n ^ C ≤ 2 ^ b ↔ (C : ℝ) * Real.log n ≤ (b : ℝ) * Real.log 2 := by
  have hlog := Real.log_le_log_iff
    (by positivity : 0 < (n : ℝ) ^ C) (by positivity : 0 < (2 : ℝ) ^ b)
  rw [Real.log_pow, Real.log_pow] at hlog
  exact (by exact_mod_cast hlog.symm)

/-- On a binary alphabet of `b` bits, the power estimate bounds query depth times `b`. -/
theorem queryDepth_mul_bits_le {b d k c : ℕ}
    (h : ((2 : ℝ) ^ b) ^ d ≤ (8 : ℝ) ^ (256 * k * c)) :
    d * b ≤ 768 * k * c := by
  have hlog : (d : ℝ) * b * Real.log 2 ≤ 768 * k * c * Real.log 2 := by
    rw [mul_assoc, ← Real.log_pow]
    exact queryDepth_mul_log_le (by positivity) h
  exact_mod_cast le_of_mul_le_mul_right hlog (Real.log_pos one_lt_two)

/-- Deterministic discrepancy lifting in logarithmic query-cost form. -/
theorem exists_decisionTree_logarithmic {n m k : ℕ} [NeZero m] {η : ℝ} {O : Type*}
    (hk : 1 ≤ k) (hη : 1 ≤ 2 * (k : ℝ) * η)
    (hn : 2 ≤ n) (hm : n ^ (2048 * k ^ 2) ≤ m)
    (g : Fin m → Fin m → Bool)
    (hdisc : discrepancy (PMF.uniformOfFintype (Fin m × Fin m)) g ≤ (m : ℝ) ^ (-η))
    (R : (Fin n → Bool) → O → Prop)
    (p : Protocol (Fin n → Fin m) (Fin n → Fin m) O)
    (hp : ∀ x y, R (fun i => g (x i) (y i)) (p.run x y)) :
    ∃ t : DecisionTree (Fin n) O, (∀ z, R z (t.eval z)) ∧
      (t.depth : ℝ) * Real.log m ≤ 768 * k * p.depth * Real.log 2 := by
  obtain ⟨t, ht, hd⟩ := exists_decisionTree_of_discrepancy_exponent hk hη hn hm g hdisc R p hp
  exact ⟨t, ht, queryDepth_mul_log_le (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)) hd⟩

end Cslib.Communication.Lifting
