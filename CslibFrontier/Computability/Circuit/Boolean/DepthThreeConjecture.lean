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
public import Cslib.Computability.Languages.Slice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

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
  have hexp : Tendsto (fun n : ℕ => ((K * (n + 1) ^ d : ℕ) : ℝ) / (2 : ℝ) ^ (c * (n : ℝ)))
      atTop (nhds 0) := by
    have hbase : (1 : ℝ) < (2 : ℝ) ^ c := Real.one_lt_rpow (by norm_num) hc
    have h1 := isLittleO_pow_exp_pos_mul_atTop (k := d) (Real.log_pos hbase)
    have h2 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ d / ((2 : ℝ) ^ c) ^ n) atTop (nhds 0) := by
      have hshift : Tendsto (fun n : ℕ => ((n : ℝ) ^ d) / Real.exp (Real.log ((2 : ℝ) ^ c) * n))
          atTop (nhds 0) := h1.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
      have hcomp := (hshift.comp (tendsto_add_atTop_nat 1)).const_mul ((2 : ℝ) ^ c)
      simp only [mul_zero] at hcomp
      refine hcomp.congr fun n => ?_
      have hpos : (0 : ℝ) < (2 : ℝ) ^ c := Real.rpow_pos_of_pos (by norm_num) c
      simp only [Function.comp_apply]
      rw [Real.exp_mul, Real.exp_log hpos, Real.rpow_natCast, pow_succ]
      field_simp
    have hmul := h2.const_mul (K : ℝ)
    simp only [mul_zero] at hmul
    refine hmul.congr fun n => ?_
    have hpow : ((2 : ℝ) ^ c) ^ n = (2 : ℝ) ^ (c * (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [hpow]
    push_cast
    ring
  have hev : ∀ᶠ n : ℕ in atTop,
      ((K * (n + 1) ^ d : ℕ) : ℝ) / (2 : ℝ) ^ (c * (n : ℝ)) < 1 :=
    hexp.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨n, hnN, hlt⟩ := (eventually_ge_atTop N |>.and hev).exists
  obtain ⟨C, hComp, hDepth, hSize⟩ := hC n
  have hgt := hlb n hnN C hComp hDepth
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (c * (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hle : (C.size : ℝ) ≤ ((K * (n + 1) ^ d : ℕ) : ℝ) := by
    exact_mod_cast hSize.trans (hsd n)
  have hlt' : ((K * (n + 1) ^ d : ℕ) : ℝ) < (2 : ℝ) ^ (c * (n : ℝ)) :=
    (div_lt_one hpos).1 hlt
  linarith

end Cslib.Circuits.Boolean
