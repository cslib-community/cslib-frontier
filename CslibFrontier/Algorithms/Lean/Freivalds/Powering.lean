/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Freivalds.SmallBias
public import CslibFrontier.Computability.PolyTime.BitString.SmallBias

/-!
# Seeded Freivalds verification with the executable powering generator

`poweringProbes k n h` expands two `w`-bit strings into `k` probes of width `n`, where
`w = smallBiasDegree (k*n) h = floor(log₂(max 1 (k*n*h))) + 1`. Thus its seed consists of `2*w`
bits, rather than `k*n` independent bits. The expansion calls the existing executable
`poweringWord` with `fieldTable w`; it does not enumerate all seeds.

For positive `h`, the entire probe block is `1/h`-biased. Substituting this into the
rank-sensitive verification theorem gives error at most
`2^(-k*r) + (1 - 2^(-k*r))/h`, where `r = rank (A*B-C)` over `ZMod 2`.
The bias floor is essential: the probes share a seed and are not independent.

The powering construction is due to [AlonGoldreichHastadPeralta1992], Section 5, Construction 3
and Proposition 3, printed p. 10 of the June 14, 1992 version. This module supplies its matrix
verification application, rather than a new construction of small-bias spaces.

Resource scope: `poweringProbes` and `checkBlock` are executable Lean functions; `verifySeeded`
uses the abstract finite-uniform sampler of `ProbComp`. The existing field constructor includes
exhaustive irreducible-modulus search, and the available uniform polynomial-time certificate
for the family is in the **unary** reciprocal-bias parameter `h`. The seed-size formula is not
a running-time bound polynomial in `log h`, nor a quadratic-time theorem for this verifier.

## Main definitions

* `poweringProbes`: executable expansion of one pair of short bit strings into all probes.

## Main results

* `eval_verifySeeded_poweringProbes_true_le`: a concrete seeded verifier with the rank-sensitive
  `1/h` soundness bound, without a caller-supplied pseudorandomness hypothesis.
-/

public section

namespace Cslib.Algorithms.Lean.Freivalds

open Cslib.BitString Cslib.BinaryField Cslib.Probability

/-- Expand a pair of short seeds into a block of probes, using the existing executable
powering evaluator and its explicit binary field. The probe at `(t,j)` uses coordinate
`finProdFinEquiv (t,j)` of the generated word. -/
@[expose]
def poweringProbes (k n h : ℕ)
    (seed : BitString (smallBiasDegree (k * n) h) ×
      BitString (smallBiasDegree (k * n) h)) : Fin k × Fin n → Bool :=
  let w := smallBiasDegree (k * n) h
  let word := ofList (k * n)
    (poweringWord (fieldTable w) (k * n) (List.ofFn seed.1) (List.ofFn seed.2))
  fun p => word (finProdFinEquiv p)

/-- The entire expanded block, including correlations between different probes, is `1/h`-biased.
Repeated output blocks retain their seed multiplicities. -/
theorem isSmallBias_poweringProbes (k n : ℕ) {h : ℕ} (hh : 0 < h) :
    IsSmallBias (1 / (h : ℝ))
      ((PMF.uniformOfFintype _).map (poweringProbes k n h)) := by
  intro S hS
  have hb := isSmallBias_poweringWord (k * n) hh
    (S.map finProdFinEquiv.toEmbedding) hS.map
  simpa only [poweringProbes, bias_uniformOfFintype_map, chi_eq_prod_signVal,
    Finset.prod_map, Equiv.coe_toEmbedding] using hb

/-- Soundness for the explicit short-seed verifier, including the generator's bias floor.
The constructor is part of the algorithm; no small-bias hypothesis is supplied by the caller.
This is a probability bound, not a running-time claim in the bit length of `h`. -/
theorem eval_verifySeeded_poweringProbes_true_le (k : ℕ) {h : ℕ} (hh : 0 < h)
    {l m n : ℕ} (A : Matrix (Fin l) (Fin m) (ZMod 2))
    (B : Matrix (Fin m) (Fin n) (ZMod 2)) (C : Matrix (Fin l) (Fin n) (ZMod 2)) :
    (ProbComp.eval (verifySeeded (poweringProbes k n h) A B C) true).toReal ≤
      (1 + (2 ^ (k * (A * B - C).rank) - 1) / (h : ℝ)) /
        (2 : ℝ) ^ (k * (A * B - C).rank) := by
  simpa only [mul_one_div] using eval_verifySeeded_true_le (poweringProbes k n h)
    (isSmallBias_poweringProbes k n hh) A B C

end Cslib.Algorithms.Lean.Freivalds
