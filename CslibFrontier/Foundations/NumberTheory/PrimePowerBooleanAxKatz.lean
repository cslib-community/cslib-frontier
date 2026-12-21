/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.Basic
public import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.DegreePincer
public import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.FleckWeisman
public import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.SignedAxKatz
public import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.TwoPowExactness
public import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.TwoPowWalsh

/-!
# Prime-Power Boolean Ax–Katz, Fleck–Weisman, McEliece Walsh Divisibility, and `MOD_{p^e}` Pincer

Root umbrella module re-exporting sharp `p`-adic divisibility theorems on the Boolean cube
`{0, 1}ⁿ` for systems of multivariate polynomials over mixed prime-power rings `ZMod (p ^ e i)`,
paired with unit-exact extremal constructions and Boolean polynomial degree bounds, strictly
without `Real` or analytic imports:

1. **Core definitions** (`Basic`): `boolPoint`, `evalOnBool`, `boolCubeWeight`,
   `signedBoolZeroSum`, `charBoolZeroSum`, `polyWalshSum`, and `fleckSum`.
2. **Signed Boolean Ax–Katz and Fleck–Weisman divisibility** (`SignedAxKatz`):
   `prime_pow_dvd_signedBoolZeroSum` and `prime_pow_dvd_fleckSum`.
3. **Fleck–Weisman unit-exactness and block-`OR` optimality** (`FleckWeisman`):
   `exists_fleckSum_not_prime_pow_succ_dvd` and `exists_signedBoolZeroSum_exact_valuation`.
4. **Marshall–Ramage and McEliece all-character Walsh `2`-adic divisibility** (`TwoPowWalsh`):
   `two_pow_dvd_charBoolZeroSum`, `two_pow_dvd_card_bool_common_zeros`,
   `two_pow_dvd_polyWalshSum`, and `exists_polyWalshSum_abs_eq_two_pow`.
5. **Unit-exact block-`AND` optimality over `ZMod (2 ^ e)`** (`TwoPowExactness`):
   `exists_bool_zeros_two_pow_exact_valuation`.
6. **Sharp `MOD_{p^e}` Boolean polynomial degree pincer** (`DegreePincer`):
   `le_mul_totalDegree_of_bool_zero_iff`, `le_mul_totalDegree_of_bool_zero_iff_two_pow`,
   `exists_weak_bool_or_prime_pow_iff`, `le_mul_totalDegree_of_threshold`,
   `le_mul_totalDegree_of_majority`, `prime_pow_le_mul_totalDegree_of_majority_odd_prime`,
   `two_pow_add_one_le_mul_totalDegree_of_majority`, `le_mul_totalDegree_of_parity_odd_prime`, and
   `le_mul_totalDegree_of_mod_three_two_pow`.

## Main definitions

* `Cslib.NumberTheory.BooleanAxKatz.boolPoint`
* `Cslib.NumberTheory.BooleanAxKatz.evalOnBool`
* `Cslib.NumberTheory.BooleanAxKatz.boolCubeWeight`
* `Cslib.NumberTheory.BooleanAxKatz.signedBoolZeroSum`
* `Cslib.NumberTheory.BooleanAxKatz.charBoolZeroSum`
* `Cslib.NumberTheory.BooleanAxKatz.polyWalshSum`
* `Cslib.NumberTheory.BooleanAxKatz.fleckSum`

## Main results

* `Cslib.NumberTheory.BooleanAxKatz.prime_pow_dvd_signedBoolZeroSum`
* `Cslib.NumberTheory.BooleanAxKatz.prime_pow_dvd_fleckSum`
* `Cslib.NumberTheory.BooleanAxKatz.exists_fleckSum_not_prime_pow_succ_dvd`
* `Cslib.NumberTheory.BooleanAxKatz.exists_signedBoolZeroSum_exact_valuation`
* `Cslib.NumberTheory.BooleanAxKatz.two_pow_dvd_charBoolZeroSum`
* `Cslib.NumberTheory.BooleanAxKatz.two_pow_dvd_card_bool_common_zeros`
* `Cslib.NumberTheory.BooleanAxKatz.exists_bool_zeros_two_pow_exact_valuation`
* `Cslib.NumberTheory.BooleanAxKatz.two_pow_dvd_polyWalshSum`
* `Cslib.NumberTheory.BooleanAxKatz.exists_polyWalshSum_abs_eq_two_pow`
* `Cslib.NumberTheory.BooleanAxKatz.le_mul_totalDegree_of_bool_zero_iff`
* `Cslib.NumberTheory.BooleanAxKatz.le_mul_totalDegree_of_bool_zero_iff_two_pow`
* `Cslib.NumberTheory.BooleanAxKatz.exists_weak_bool_or_prime_pow_iff`
* `Cslib.NumberTheory.BooleanAxKatz.le_mul_totalDegree_of_threshold`
* `Cslib.NumberTheory.BooleanAxKatz.le_mul_totalDegree_of_majority`
* `Cslib.NumberTheory.BooleanAxKatz.prime_pow_le_mul_totalDegree_of_majority_odd_prime`
* `Cslib.NumberTheory.BooleanAxKatz.two_pow_add_one_le_mul_totalDegree_of_majority`
* `Cslib.NumberTheory.BooleanAxKatz.le_mul_totalDegree_of_parity_odd_prime`
* `Cslib.NumberTheory.BooleanAxKatz.le_mul_totalDegree_of_mod_three_two_pow`

## Implementation notes

Internal support modules (`LucasCarry` for Boolean monomials, Lucas carry reduction, and disjoint
block partitions; `CyclotomicQuotient` for the integral quotient ring `ℤ[T] / (Φ_{p^e}(T))`) are
imported privately by the proof modules and are intentionally omitted from the umbrella re-exports.

## References

* A. Fleck, *Sitzungsber. Berliner Math. Ges.* **13** (1913), 2–6 (see L. E. Dickson, *History of
  the Theory of Numbers*, Vol. I, p. 274; Z.-W. Sun and D. Wan, 2007).
* C. S. Weisman, *Some congruences for binomial coefficients*, *Michigan Math. J.* **24**(2) (1977),
  141–151.
* Z.-W. Sun and D. Wan, *On Fleck quotients*, *Acta Arith.* **127**(4) (2007), 337–363
  (DOI `10.4064/aa127-4-3`).
* M. Marshall and G. Ramage, *Zeros of polynomials over finite principal ideal rings*, *Proc. Amer.
  Math. Soc.* **49** (1975), 35–38.
* R. J. McEliece, *Weight congruences for `p`-ary cyclic codes*, *Discrete Math.* **3** (1972),
  177–192.
* S.-C. Tsai, *Lower bounds on representing Boolean functions as polynomials in `ℤ_m`*, *SIAM J.
  Discrete Math.* **9**(1) (1996), 55–62 (DOI `10.1137/S0895480193251763`).
* F. Green, *A complex-number Fourier technique for lower bounds on the `MOD_m`-degree*, *Comput.
  Complexity* **9** (2000), 16–38.
-/

assert_not_exists Real
