/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The component of an indicator polynomial at its number of ones

The indicator polynomial `∏ i, (X i or 1 - X i)` of a point `a` of the cube
(`Cslib.BitString.indicatorPoly`) is the product of the variables where `a` is one, a
homogeneous polynomial of degree `#{i | a i}`, times `∏ (1 - X i)` over the others, whose constant
term is `1`. So its homogeneous component of degree `#{i | a i}` is the product of the variables
where `a` is one (`Cslib.BitString.homogeneousComponent_indicatorPoly`). The proof of Corollary 6
of the manuscript of #8623 [Anonymous, Section 11][Anonymous2026MonotoneCNF] reads the Hamiltonian
cycle polynomial off the multilinear representative of the single-cycle predicate this way.

## Main results

* `Cslib.BitString.homogeneousComponent_indicatorPoly`: the component at the number of ones.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 11][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib.BitString

open MvPolynomial Finset

/-- The component of degree `d` of `p * q`, for `p` homogeneous of degree `d`, is `p` times the
constant term of `q`. -/
private theorem homogeneousComponent_mul_of_isHomogeneous {ι R : Type*} [CommRing R]
    {p : MvPolynomial ι R} {d : ℕ} (hp : p.IsHomogeneous d) (q : MvPolynomial ι R) :
    homogeneousComponent d (p * q) = p * C (constantCoeff q) := by
  conv_lhs => rw [← sum_homogeneousComponent q, Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single 0]
  · rw [homogeneousComponent_of_mem (hp.mul (homogeneousComponent_isHomogeneous 0 q)),
      homogeneousComponent_zero, constantCoeff_eq]
    simp
  · intro j _ hj
    rw [homogeneousComponent_of_mem (hp.mul (homogeneousComponent_isHomogeneous j q))]
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

/-- **The component of an indicator polynomial at its number of ones.** The component of degree
`#{i | a i}` of the indicator polynomial of a point `a` of the cube is the product of the variables
where `a` is one. -/
theorem homogeneousComponent_indicatorPoly {ι R : Type*} [Fintype ι] [CommRing R]
    (a : ι → Bool) :
    homogeneousComponent #{i | a i = true} (indicatorPoly a : MvPolynomial ι R) =
      ∏ i, if a i then X i else 1 := by
  have hsplit : (indicatorPoly a : MvPolynomial ι R) =
      (∏ i, if a i then X i else 1) * ∏ i, if a i then 1 else 1 - X i := by
    rw [indicatorPoly, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases a i <;> simp
  have hp : (∏ i, if a i then X i else 1 : MvPolynomial ι R).IsHomogeneous
      #{i | a i = true} := by
    rw [Finset.card_filter]
    refine IsHomogeneous.prod _ _ _ fun i _ => ?_
    cases a i
    · exact isHomogeneous_one ι R
    · exact isHomogeneous_X R i
  rw [hsplit, homogeneousComponent_mul_of_isHomogeneous hp, map_prod]
  have : ∏ i, constantCoeff (if a i then 1 else 1 - X i : MvPolynomial ι R) = 1 :=
    Finset.prod_eq_one fun i _ => by cases a i <;> simp
  rw [this, C_1, mul_one]

end Cslib.BitString
