/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.SylvesterSchurLucasKummerAndCyclotomicPrimes.DirichletSmallModuli
public import CslibFrontier.Foundations.NumberTheory.SylvesterSchurLucasKummerAndCyclotomicPrimes.JacobsthalKazandzidis
public import CslibFrontier.Foundations.NumberTheory.SylvesterSchurLucasKummerAndCyclotomicPrimes.KummerAndAnton
public import CslibFrontier.Foundations.NumberTheory.SylvesterSchurLucasKummerAndCyclotomicPrimes.PrimorialAndBertrand
public import CslibFrontier.Foundations.NumberTheory.SylvesterSchurLucasKummerAndCyclotomicPrimes.SylvesterSchur

/-!
# Kummer–Anton–Jacobsthal Binomials, Sylvester–Schur, and Elementary Dirichlet Progressions

Strictly computable (`0` `noncomputable` public declarations), strictly zero-`Real` and
zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`) formalization of three
pillars of elementary and `p`-adic number theory, organized into five cohesive sub-modules:

* `SylvesterSchurLucasKummerAndCyclotomicPrimes.KummerAndAnton`: base-`p` ripple-carry counting
  (`kummerCarryAux`, `kummerCarryCount`), Kummer's binomial and multinomial valuation theorems,
  Glaisher's odd-binomial count, and Stickelberger–Anton carry-unit congruences.
* `SylvesterSchurLucasKummerAndCyclotomicPrimes.JacobsthalKazandzidis`: Jacobsthal–Kazandzidis
  unbounded valuation-boosted binomial supercongruence for `p ≥ 5` and `p = 3` with sharpness.
* `SylvesterSchurLucasKummerAndCyclotomicPrimes.PrimorialAndBertrand`: three-term Hanson-style
  primorial bounds (`primorial n ^ 5 < 432 ^ n` and `primorial n < 4 ^ n`), zero-`Real`
  Bertrand–Chebyshev, and Ramanujan's two-primes-in-`(n, 2 n]` equivalence.
* `SylvesterSchurLucasKummerAndCyclotomicPrimes.SylvesterSchur`: Sylvester–Schur theorem via
  Erdős's binomial method.
* `SylvesterSchurLucasKummerAndCyclotomicPrimes.DirichletSmallModuli`: elementary quadratic
  supplements and complete small-moduli (`m ∈ {1, 2, 3, 4, 6, 8, 12}`) Dirichlet progressions.

## Main definitions

* `Cslib.NumberTheory.SylvesterSchurAndKummer.kummerCarryAux`: fuel-recursive base-`p`
  ripple-carry adder counter.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.kummerCarryCount`: computable carry count when adding
  `m` and `n` in base `p`.

## Main results

* `Cslib.NumberTheory.SylvesterSchurAndKummer.kummer_choose_padicVal_eq_carries`,
  `Cslib.NumberTheory.SylvesterSchurAndKummer.kummer_multinomial_padicVal`: Kummer's binomial
  carry and multinomial `p`-adic valuation theorems.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.odd_choose_iff_and_glaisher_count`: bitwise parity
  criterion and Glaisher's `2 ^ (Nat.digits 2 n).sum` odd-binomial count.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.stickelberger_and_anton_unit_modEq`: Stickelberger
  factorial unit and Anton–Granville binomial carry-unit congruences mod `p`.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.jacobsthal_kazandzidis_choose_dvd`: valuation-boosted
  Jacobsthal–Kazandzidis supercongruence for `p ≥ 5` and `p = 3` with sharpness.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.primorial_pow_five_lt_and_lt_four_pow`:
  three-term Hanson-style `primorial n ^ 5 < 432 ^ n` and strict `primorial n < 4 ^ n` bounds.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.bertrand_chebyshev_exists_prime`,
  `Cslib.NumberTheory.SylvesterSchurAndKummer.ramanujan_two_primes_Ioc_iff`: zero-`Real`
  Bertrand–Chebyshev and Ramanujan's two-primes `iff`.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.sylvester_schur_theorem`: Sylvester–Schur prime
  divisor `> k` of `k` consecutive integers exceeding `k`.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.exists_prime_gt_quadratic_progressions`,
  `Cslib.NumberTheory.SylvesterSchurAndKummer.dirichlet_small_moduli`: elementary quadratic and
  complete small-moduli (`m ∈ {1, 2, 3, 4, 6, 8, 12}`) Dirichlet progressions.

## Implementation notes

This file is a thin umbrella re-export module preserving all original public declarations under
`Cslib.NumberTheory.SylvesterSchurAndKummer` while allowing downstream files to import individual
sub-modules with minimal transitive dependencies.
-/

public section

assert_not_exists Real
assert_not_exists Complex
