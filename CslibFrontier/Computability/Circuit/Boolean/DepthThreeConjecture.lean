/-
Copyright (c) 2026 Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import Cslib.Computability.Languages.Slice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.Nat.Asymptotics

/-!
# Strongly exponential depth-three circuit lower bound conjecture for `P`

Valiant [Valiant1977] and Paturi–Saks–Zane [PaturiSaksZane2000] highlighted the problem of proving
a strongly exponential (`2 ^ (c * n)` for some constant `c > 0`) size lower bound against
unrestricted depth-three unbounded-fan-in Boolean circuits (`AC⁰` of AND/OR-depth at most 3) for an
explicit language in `P`. (The best known explicit lower bounds against general depth-3 circuits
remain `2 ^ Ω(√n)`.)

This module states the conjecture (`Cslib.Circuits.Boolean.DepthThreeStronglyExpForP`) directly on
the library's unbounded-fan-in basis `Cslib.Circuits.Boolean.Unbounded` (`andOrCost`-depth at most
3, negations free) and proves that any witness language lies outside polynomial-size depth-3
circuits (`Cslib.Circuits.Boolean.DepthThreeStronglyExpForP.exists_not_polySizeDepthThree`).

## Main definitions

* `Cslib.Circuits.Boolean.DepthThreeStronglyExpForP`: existence of a language in `P` whose `n`-bit
  slices require strictly more than `2 ^ (c * n)` gates in every depth-3 unbounded-fan-in circuit
  for all sufficiently large `n` [Valiant1977], [PaturiSaksZane2000].

## Main results

* `Cslib.Circuits.Boolean.DepthThreeStronglyExpForP.exists_not_polySizeDepthThree`: any language
  witnessing the conjecture cannot be computed by polynomial-size depth-3 unbounded-fan-in
  circuits.

## References

* [R. Paturi, M. E. Saks, F. Zane, *Exponential lower bounds for depth 3 Boolean
  circuits*][PaturiSaksZane2000]
* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM Filter

/-- **Strongly exponential depth-three circuit lower bound for `P`**, as a hypothesis
[Valiant1977], [PaturiSaksZane2000]: there exist a language `L ∈ P encBits`, a constant `c > 0`,
and a threshold `N` such that for every `n ≥ N`, every unbounded-fan-in Boolean circuit of
AND/OR-depth at most `3` computing `L.slice n` has strictly more than `2 ^ (c * n)` gates. -/
@[expose] def DepthThreeStronglyExpForP : Prop :=
  ∃ (L : Language Bool) (c : ℝ) (N : ℕ),
    0 < c ∧
    (L : Set (List Bool)) ∈ P encBits ∧
    ∀ n ≥ N, ∀ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single (L.slice n)) →
      C.depthWith Unbounded.andOrCost ≤ 3 →
      (2 : ℝ) ^ (c * (n : ℝ)) < (C.size : ℝ)

/-- Any witness to `DepthThreeStronglyExpForP` lies outside polynomial-size depth-3 circuits. -/
theorem DepthThreeStronglyExpForP.exists_not_polySizeDepthThree
    (h : DepthThreeStronglyExpForP) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧
      ¬∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
        ∃ C : Circuit Unbounded.signature n 1,
          C.Computes Unbounded.interpretation (single (L.slice n)) ∧
          C.depthWith Unbounded.andOrCost ≤ 3 ∧
          C.size ≤ s n := by
  obtain ⟨L, c, N, hc, hLP, hlb⟩ := h
  refine ⟨L, hLP, ?_⟩
  rintro ⟨s, hs, hC⟩
  obtain ⟨K, d, hsd⟩ := polynomiallyBounded_iff_le.1 hs
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc
  have hev := Nat.eventually_mul_add_one_pow_le_pow_div K d (m + 1) one_lt_two (Nat.succ_pos m)
  obtain ⟨n, hnN, hpow⟩ := (eventually_ge_atTop N |>.and hev).exists
  obtain ⟨C, hComp, hDepth, hSize⟩ := hC n
  have hgt := hlb n hnN C hComp hDepth
  have hle : (C.size : ℝ) ≤ (2 : ℝ) ^ (n / (m + 1) : ℕ) := by
    exact_mod_cast (hSize.trans (hsd n)).trans hpow
  have hexp : ((n / (m + 1) : ℕ) : ℝ) ≤ c * (n : ℝ) := by
    have hdiv : ((n / (m + 1) : ℕ) : ℝ) * (m + 1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n (m + 1)
    have hpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    calc ((n / (m + 1) : ℕ) : ℝ)
        ≤ (n : ℝ) / (m + 1 : ℝ) := (le_div_iff₀ hpos).2 hdiv
      _ = (1 / ((m : ℝ) + 1)) * (n : ℝ) := by ring
      _ ≤ c * (n : ℝ) := mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg n)
  have hmono : (2 : ℝ) ^ (n / (m + 1) : ℕ) ≤ (2 : ℝ) ^ (c * (n : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  linarith

end Cslib.Circuits.Boolean
