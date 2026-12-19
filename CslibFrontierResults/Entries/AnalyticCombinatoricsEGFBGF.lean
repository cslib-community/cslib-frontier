/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Analytic.EGF
import CslibFrontier.Foundations.Combinatorics.Analytic.BGF

/-!
# Collected results: labelled EGFs and bivariate generating function moments
-/

register_result "flajolet-sedgewick-labelled-admissibility" where
  title := "Flajolet-Sedgewick Theorem II.1: basic admissibility of labelled EGF constructions"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009,
      theorem := "Theorem II.1 (Basic admissibility, labelled universe) and Example II.2 \
        (permutations EGF)",
      locator := "Section II.2, printed pp. 103–104 (Theorem II.1); Section II.1, printed \
        pp. 98–99 (Example II.2); Section II.3, Eq. (15) and Figure II.3, printed pp. 107, 109; \
        Section II.4, Eq. (36), printed p. 120" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.LabelledClass.egf_sum,
    Cslib.Combinatorics.Analytic.LabelledClass.egf_lprod,
    Cslib.Combinatorics.Analytic.LabelledClass.one_sub_mul_egf_lseq,
    Cslib.Combinatorics.Analytic.LabelledClass.egf_lset,
    Cslib.Combinatorics.Analytic.LabelledClass.egf_lcyc
  ]
  corollaries := [
    Cslib.Combinatorics.Analytic.LabelledClass.count_perms,
    Cslib.Combinatorics.Analytic.LabelledClass.one_sub_X_mul_egf_perms,
    Cslib.Combinatorics.Analytic.LabelledClass.egf_lseq_atom,
    Cslib.Combinatorics.Analytic.LabelledClass.egf_lset_lcyc_atom,
    Cslib.Combinatorics.Analytic.LabelledClass.count_setPartitions,
    Cslib.Combinatorics.Analytic.LabelledClass.egf_setPartitions,
    Cslib.Combinatorics.Analytic.LabelledClass.count_surjections,
    Cslib.Combinatorics.Analytic.LabelledClass.two_sub_exp_mul_egf_surjections
  ]
  review := .recorded
  scope := "Over any commutative Q-algebra R, formalizes the five unrestricted admissible \
    constructions of Theorem II.1 on LabelledClass: disjoint union (egf_sum), labelled product \
    (egf_lprod), labelled sequence under A.count 0 = 0 (one_sub_mul_egf_lseq), labelled set \
    under A.count 0 = 0 (egf_lset), and labelled cycle under A.count 0 = 0 (egf_lcyc, written \
    as -((PowerSeries.log R).subst (-A.egf R)) using Mathlib's log(1 + X)). Fixed-component \
    restrictions SEQ_k, SET_k, and CYC_k in Theorem II.1 (p. 104) are not formalized. Counting \
    recurrences and differential equations (count_lprod, count_lset_succ, derivative_egf_lset, \
    count_lseq_succ, count_lcyc_succ, derivative_egf_lcyc, one_sub_mul_derivative_egf_lcyc) \
    supply supporting API. Corollaries record the Chapter II counting and EGF applications to \
    permutations (Example II.2, pp. 98–99; Section II.4, Eq. (36), p. 120), set partitions \
    (Section II.3, Eq. (15) and Figure II.3, pp. 107, 109), and surjections (Section II.3, \
    Eq. (15) and Figure II.3, pp. 107, 109)."

register_result "flajolet-sedgewick-labelled-pointing-and-boxed-product" where
  title := "Flajolet-Sedgewick Theorems II.3 (pointing) and II.5 (boxed product) for labelled EGFs"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009,
      theorem := "Theorem II.3 (pointing clause) and Theorem II.5 (boxed product)",
      locator := "Section II.6.1, printed p. 137 (Theorem II.3); Section II.6.3, Eq. (60), \
        printed p. 139 (Theorem II.5)" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.LabelledClass.egf_lpoint,
    Cslib.Combinatorics.Analytic.LabelledClass.derivative_egf_boxedProd
  ]
  corollaries := [
    Cslib.Combinatorics.Analytic.LabelledClass.count_lpoint,
    Cslib.Combinatorics.Analytic.LabelledClass.count_boxedProd_zero,
    Cslib.Combinatorics.Analytic.LabelledClass.count_boxedProd_succ
  ]
  review := .recorded
  scope := "Over any commutative Q-algebra R, egf_lpoint formalizes the pointing clause \
    A = Theta B => A(z) = z * d/dz B(z) of Theorem II.3 (p. 137); the substitution clause \
    A = B o C of Theorem II.3 is not formalized here. derivative_egf_boxedProd formalizes the \
    differentiated form d/dz ((A□ * B)(z)) = (d/dz A(z)) * B(z) of Theorem II.5, Eq. (60) \
    (p. 139), which together with count_boxedProd_zero uniquely determines the boxed-product \
    formal power series (BoxedProdElem enforces 0 < n and 0 in labels, so size-0 elements of A \
    do not contribute)."

register_result "flajolet-sedgewick-cayley-trees-and-derangements-egf" where
  title := "Cayley labelled rooted trees (Proposition II.5, unconstrained) and derangements EGF"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009,
      theorem := "Proposition II.5 (unconstrained Omega = Z_{>=0} case) and Example II.14 (r = 1)",
      locator := "Section II.5, Eqs. (44)–(46), printed pp. 127–128 (Cayley trees); Section II.4, \
        Eq. (42) and Figure II.8, printed pp. 122–123 (derangements)" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.LabelledClass.count_cayleyTrees,
    Cslib.Combinatorics.Analytic.LabelledClass.egf_cayleyTrees,
    Cslib.Combinatorics.Analytic.LabelledClass.count_derangements,
    Cslib.Combinatorics.Analytic.LabelledClass.egf_derangements_mul_one_sub
  ]
  review := .recorded
  scope := "Formalizes the unconstrained (Omega = Z_{>=0}) Cayley labelled rooted tree count \
    T_n = n^(n-1) for n >= 1 (via Prufer's bijection, Note II.17) and EGF functional equation \
    T(z) = z * exp(T(z)) over any commutative Q-algebra R (Section II.5, pp. 127–128), plus the \
    r = 1 derangement count (numDerangements n) and EGF relation D(z) * (1 - z) = exp(-z) \
    (Example II.14, pp. 122–123). General degree-restricted simple varieties T^(Omega) in \
    Proposition II.5, generalized r-derangements (r > 1), and asymptotic estimates are not \
    formalized here. abel_binomial_poly supplies supporting API."

register_result "flajolet-sedgewick-bgf-moments" where
  title := "Flajolet-Sedgewick Proposition III.2: factorial moments, mean, and variance from BGFs"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009,
      theorem := "Proposition III.2 (Moments from BGFs)",
      locator := "Section III.2.1, printed pp. 158–159" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.ParamClass.factorialMomentParam_eq_bgf,
    Cslib.Combinatorics.Analytic.ParamClass.factorialMomentParam_eq_ebgf,
    Cslib.Combinatorics.Analytic.ParamClass.meanParam_eq_bgf,
    Cslib.Combinatorics.Analytic.ParamClass.varianceParam_eq_bgf
  ]
  corollaries := [
    Cslib.Combinatorics.Analytic.ParamClass.eval_one_iterate_derivative_horizPoly,
    Cslib.Combinatorics.Analytic.ParamClass.eval_one_derivative_horizPoly,
    Cslib.Combinatorics.Analytic.ParamClass.eval_one_second_derivative_horizPoly,
    Cslib.Combinatorics.Analytic.ParamClass.horizPoly_eval_one,
    Cslib.Combinatorics.Analytic.ParamClass.map_eval_one_bgf,
    Cslib.Combinatorics.Analytic.ParamClass.map_eval_one_ebgf
  ]
  review := .recorded
  scope := "Formalizes Proposition III.2's normalized r-th falling factorial moment extraction \
    from both ordinary BGFs (factorialMomentParam_eq_bgf over any Field R) and exponential BGFs \
    (factorialMomentParam_eq_ebgf over any Field R with Algebra Q R, hence CharZero R, where \
    the scaling factor omega_n = n! cancels), together with exact mean and variance extraction \
    (meanParam_eq_bgf, varianceParam_eq_bgf over any Field R), all under the explicit nonzero \
    cast-cardinality guard (C.count n : R) != 0 (equivalent to nonemptiness when [CharZero R]). \
    The unnormalized r-th factorial moment sum (eval_one_iterate_derivative_horizPoly over any \
    Semiring R, plus r = 1, 2 specializations) and u = 1 specializations supply corollaries. \
    Power-moment expansions (Note III.9) and concentration inequalities (Section III.2.2) are \
    not formalized here."

register_result "flajolet-sedgewick-bgf-inherited-parameters" where
  title := "Flajolet-Sedgewick Theorems III.1–III.2 (bivariate subset): inherited parameters"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009,
      theorem := "Theorem III.1 (union, product, sequence, markers) and Theorem III.2 (labelled \
        union and product)",
      locator := "Section III.3, printed pp. 165–167 (Theorem III.1, Markers, and Example III.5, \
        Eq. (21)); Section III.4, printed p. 175 (Theorem III.2)" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.ParamClass.bgf_sum,
    Cslib.Combinatorics.Analytic.ParamClass.bgf_prod,
    Cslib.Combinatorics.Analytic.ParamClass.one_sub_mul_bgf_seq,
    Cslib.Combinatorics.Analytic.ParamClass.bgf_mark,
    Cslib.Combinatorics.Analytic.ParamClass.ebgf_sum,
    Cslib.Combinatorics.Analytic.ParamClass.ebgf_lprod
  ]
  corollaries := [
    Cslib.Combinatorics.Analytic.ParamClass.bgf_markedAtom,
    Cslib.Combinatorics.Analytic.ParamClass.bgf_pos,
    Cslib.Combinatorics.Analytic.ParamClass.bgf_seq_atom_sum_markedAtom,
    Cslib.Combinatorics.Analytic.ParamClass.bgf_seq_mark_pos_seq_atom
  ]
  review := .recorded
  scope := "Formalizes the scalar (d = 1) bivariate transfer rules for disjoint union (bgf_sum, \
    Semiring R), additive-parameter Cartesian product (bgf_prod, Semiring R), unlabelled \
    sequence under A.count 0 = 0 (one_sub_mul_bgf_seq, Ring R), marking (bgf_mark, Semiring R), \
    and labelled disjoint union and additive-parameter labelled product on exponential BGFs \
    (ebgf_sum, ebgf_lprod, commutative Q-algebra R), together with symbolic-method BGF \
    agreements for binary strings and integer compositions (Example III.5, Eq. (21), pp. \
    166–167). Unlabelled PSET, MSET, and CYC rules of Theorem III.1 (p. 166), labelled SEQ, \
    CYC, and SET rules of Theorem III.2 (p. 175), and d-dimensional MGFs (d > 1) are not \
    formalized here."

register_result "flajolet-sedgewick-bgf-classical-moments" where
  title := "Exact BGF moments: binary strings, permutation cycles, and integer compositions"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009,
      theorem := "Examples III.1–III.4, Example III.6, and Proposition III.4 (total-summands \
        mean clause)",
      locator := "Sections III.1–III.2.1, printed pp. 154–156 and 159–160 (Examples III.1–III.4); \
        Section III.3, printed pp. 167–169, specifically p. 168 (Example III.6 and Proposition \
        III.4)" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.ParamClass.meanParam_binaryStrings,
    Cslib.Combinatorics.Analytic.ParamClass.varianceParam_binaryStrings,
    Cslib.Combinatorics.Analytic.ParamClass.meanParam_permCycles,
    Cslib.Combinatorics.Analytic.ParamClass.varianceParam_permCycles,
    Cslib.Combinatorics.Analytic.ParamClass.meanParam_compositions,
    Cslib.Combinatorics.Analytic.ParamClass.varianceParam_compositions
  ]
  corollaries := [
    Cslib.Combinatorics.Analytic.ParamClass.horizPoly_binaryStrings,
    Cslib.Combinatorics.Analytic.ParamClass.one_sub_mul_bgf_binaryStrings,
    Cslib.Combinatorics.Analytic.ParamClass.horizPoly_permCycles,
    Cslib.Combinatorics.Analytic.ParamClass.horizPoly_compositions
  ]
  review := .recorded
  scope := "Formalizes exact finite-n horizontal polynomials, means, and variances via \
    Proposition III.2 for 1-bits in binary strings (n/2 and n/4 over Field R with NeZero (2 : R), \
    Examples III.1 and III.3, pp. 154, 159–160), disjoint cycles in permutations — with \
    ParamClass.permCycles publicly exposed via Equiv.Perm.SameCycle.setoid (harmonic n and \
    harmonic n - sum_{k=1}^n 1/k^2 over Field R with CharZero R, Examples III.2 and III.4, \
    pp. 155–156, 160), and total summands in integer compositions for n >= 1 (mean (n+1)/2 in \
    Example III.6 and Proposition III.4, p. 168, and exact variance (n-1)/4 — matching exact \
    standard deviation (1/2)*sqrt(n-1) — in Example III.6, pp. 167–169, specifically p. 168, \
    over Field R with NeZero (2 : R)). The fixed-value r-summand mean (n / 2^(r+1) + O(1)), \
    Chebyshev concentration clauses of Proposition III.4, and asymptotic/Gaussian limit theorems \
    of Examples III.3–III.4 are not formalized here."
