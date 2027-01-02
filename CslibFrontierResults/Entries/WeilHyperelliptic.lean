/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.WeilHyperelliptic.WeilCharSum

/-!
# Collected results: Weil bound for quadratic character sums and hyperelliptic curves
-/

register_result "weil-quadratic-char-sum-hyperelliptic" where
  title := "Weil bound for quadratic character sums (odd characteristic) and affine \
    hyperelliptic curve point counts over finite fields"
  topic := "number theory"
  original := true
  sources := []
  theorems := [
    Cslib.NumberTheory.WeilHyperelliptic.weil_quadratic_char_sum_bound
  ]
  corollaries := [
    Cslib.NumberTheory.WeilHyperelliptic.weil_hyperelliptic_point_count_bound
  ]
  review := .recorded
  reviewNote := "Self-contained registry entry (original := true, sources := []; makes no claim \
    of historical novelty) for an unconditional elementary Stepanov + Carlitz–Frobenius + \
    pole-blowup proof covering arbitrary squarefree polynomials over any finite field of odd \
    characteristic and char-unconditional affine y^2 = f(x) point counts. Classical attribution \
    is to Weil (1948), Bombieri (1973), and Lidl & Niederreiter (1997, 2nd ed., Ch. 5, §4; TOC \
    starts p. 217, §5 starts p. 226; Ch. 5 body text is paywalled on Cambridge Core \
    10.1017/CBO9780511525926 and borrow-restricted on Internet Archive, so no external source \
    correspondence item is claimed)."
  scope := "Proves |∑ x : F, quadraticChar F (f.eval x)| ≤ (f.natDegree - 1) * √|F| for every \
    finite field F of odd characteristic (ringChar F ≠ 2, prime or proper extension 𝔽_{p^m}) \
    and every squarefree polynomial f : F[X] (monic or non-monic) with 1 ≤ f.natDegree, \
    together with the affine hyperelliptic point-count bound \
    |#{(x, y) ∈ F × F : y^2 = f(x)} - |F|| ≤ (f.natDegree - 1) * √|F| over any finite field F \
    (in characteristic 2, frobenius F 2 is bijective so the equation y^2 = f(x) has exactly |F| \
    solutions and trivially satisfies the bound). Classical attribution is to Weil (1948), \
    Bombieri (1973), and Lidl & Niederreiter (1997, Ch. 5, §4; TOC starts p. 217, §5 starts \
    p. 226; body text paywalled, so sources is empty under original := true). Relative to the \
    general polynomial-argument Weil bound (which applies to any nontrivial multiplicative \
    character of order m and any polynomial f not of the form c * g^m with bound (d - 1) * √|F| \
    where d is the number of distinct roots of f in an algebraic closure), this entry specializes \
    to the order-2 quadratic character (m = 2) and the strictly stronger hypothesis Squarefree f \
    (for which d = f.natDegree). Non-squarefree non-square polynomials such as X^2 * (X - 1), \
    general order-m characters (m > 2), and smooth characteristic-2 Artin–Schreier curves \
    y^2 + h(x) y = f(x) remain outside scope. Concrete non-vacuity witnesses (monic cubic \
    X^3 + 1 over ZMod 5, non-monic cubic 2*X^3 + 2*X + 2 over ZMod 7, quantitatively \
    non-vacuous genus-2 quintic X^5 - X over ZMod 17 with 4*√17 < 17, X^3 + X + 1 over \
    GaloisField 3 2, and characteristic-2 witness X^2 + X + 1 over ZMod 2) and the boundary \
    counterexample X^2 over ZMod 7 (failing without Squarefree) are checked inline in section \
    NonVacuity of WeilCharSum.lean."
