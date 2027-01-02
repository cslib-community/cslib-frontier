/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.DepthReduction.FieldDescent
import CslibFrontier.Computability.Circuit.Arithmetic.DepthReduction.GKKSDepthThree

/-!
# Collected results: GKKS field descent, depth-three chasm, and depth-five converse

Registers the claimed endpoints and partial-coverage steps in `FieldDescent.lean` and
`GKKSDepthThree.lean` against `GuptaKamathKayalSaptharishi2013` (ECCC TR13-026 Revision 1) and
`Tavenas2015` (arXiv:1304.5777v2) with `review := .recorded` pending independent primary-source
verification.
-/

register_result "gkks-depth-three-field-descent" where
  title := "GKKS Lemma 4.9: field descent for depth-three arithmetic circuits over finite \
    separable extensions"
  topic := "algebraic complexity"
  sources := [
    { paper := GuptaKamathKayalSaptharishi2013,
      theorem := "Lemma 4.9",
      locator := "ECCC TR13-026 Revision 1, Section 4.3.1, printed p. 12 (PDF p. 13)" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.DepthReduction.exists_depthThreeCircuit_descent,
    Cslib.Circuits.Arithmetic.DepthReduction.exists_depthThreeCircuit_descent_of_injective
  ]
  corollaries := [
    Cslib.Circuits.Arithmetic.DepthReduction.exists_depthThreeCircuit_of_depthFive_base
  ]
  review := .recorded
  scope := "Formalizes GKKS Section 4.3.1 Lemma 4.9 (ECCC TR13-026 Revision 1, printed p. 12 / \
    PDF p. 13; Section 4.3.1 opens on printed p. 11 / PDF p. 12). Field variant: the paper states \
    Lemma 4.9 for a finite extension K/Q and f in Q[x]; exists_depthThreeCircuit_descent \
    generalizes this to any infinite base field [Field K] [Infinite K] and any finite separable \
    extension L/K ([FiniteDimensional K L] [Algebra.IsSeparable K L], covering every [Field K] \
    [CharZero K] including Q), while exists_depthThreeCircuit_descent_of_injective works over any \
    field K (including finite fields) given an explicit injective map of (m - 1) * D + 1 \
    base-field points, where m = Module.finrank K L. Size-bound variant: the paper claims size \
    poly(s_3, D, [K : Q]) and proves top fan-in O(s_3 * m^2 * D^2) and formal degree D; both \
    theorems sharpen this to exact C'.topFanIn = C.topFanIn * ((m - 1) * D + 1), product fan-in \
    <= D (including D = 0), and C'.totalSize <= C.topFanIn * ((m - 1) * D + 1) * (D + 1), where \
    DepthThreeCircuit.totalSize = terms.length + (terms.map DepthThreeTerm.fanIn).sum counts \
    product terms plus product fan-ins (each affine form counts as one input rather than counting \
    variable wires; DepthThreeCircuit.size_toSPCircuit gives SPCircuit gate count totalSize + 2). \
    Corollary exists_depthThreeCircuit_of_depthFive_base composes GKKS Lemma 4.8 and Lemma 4.9 \
    for uniform unit-sign DepthFivePoweringCircuit over any [Field K] [CharZero K] (all a, b)."

register_result "tavenas-gkks-depth-three-circuit-chasm" where
  title := "Tavenas Corollary 1 and sharpened GKKS Theorem 1.1 (circuit part): \
    characteristic-zero depth-three chasm"
  topic := "algebraic complexity"
  sources := [
    { paper := Tavenas2015,
      theorem := "Corollary 1",
      locator := "arXiv:1304.5777v2, Section 3, PDF p. 6 (using Theorem 1, PDF p. 5; see also \
        Abstract, PDF p. 1)" },
    { paper := GuptaKamathKayalSaptharishi2013,
      theorem := "Theorem 1.1 (arithmetic-circuit part, sharpened) and Section 1 determinant \
        upper bound",
      locator := "ECCC TR13-026 Revision 1, Section 1, printed pp. 3-4 (PDF pp. 4-5), and \
        Section 4.3.1, printed pp. 11-12 (PDF pp. 12-13)" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.DepthReduction.exists_depthThreeCircuit_of_circuit,
    Cslib.Circuits.Arithmetic.DepthReduction.exists_depthThreeCircuit_of_mem_VP,
    Cslib.Circuits.Arithmetic.DepthReduction.exists_depthThreeCircuit_det,
    Cslib.Circuits.Arithmetic.DepthReduction.circuit_size_gt_of_depthThree_lower_bound,
    Cslib.Circuits.Arithmetic.DepthReduction.not_mem_VP_of_depthThree_lower_bound
  ]
  review := .recorded
  scope := "Field variant: Tavenas Corollary 1 (arXiv:1304.5777v2, Section 3, PDF p. 6) and GKKS \
    Theorem 1.1 (ECCC TR13-026 Revision 1, Section 1, printed p. 4 / PDF p. 5) are stated over Q; \
    all five theorems generalize Q to any characteristic-zero field [Field K] [CharZero K] \
    (including Q, with no algebraic-closure requirement). Input model: \
    exists_depthThreeCircuit_of_circuit takes any fan-in-two arithmetic circuit \
    c : Circuit (arithSignature K) n 1 (binary +, *, and field constants in K; c.size counts \
    internal gates including constant gates, excluding variable inputs) computing a formal \
    polynomial of totalDegree <= d for any n : Nat and 1 <= d, without requiring d = n^{O(1)} \
    (the degenerate d = 0 case is excluded from exists_depthThreeCircuit_of_circuit, \
    exists_depthThreeCircuit_det, and circuit_size_gt_of_depthThree_lower_bound, while \
    exists_depthThreeCircuit_of_mem_VP and not_mem_VP_of_depthThree_lower_bound quantify over all \
    n : Nat via max 1 totalDegree). Size-bound variant: proves D.totalSize <= 2 ^ (1450 * R) and \
    D.toSPCircuit.size <= 2 ^ (1452 * R) (with D.toSPCircuit.productDepth <= 1) for \
    R = sqrt(d * log2((d + 2) * (c.size + 2)) * log2(n + 2)). This unconditionally sharpens GKKS \
    Theorem 1.1's 2 ^ O(sqrt(d * log n * log s * log d)) circuit bound (since \
    log2((d + 2) * (s + 2)) <= 2 * log2(d + 2) * log2(s + 2)) and matches Tavenas's Abstract \
    (PDF p. 1) and Theorem 1 (PDF p. 5) 2 ^ O(sqrt(d * log(ds) * log n)) exponent. Tavenas \
    Corollary 1 (PDF p. 6) states 2 ^ O(sqrt(d * log n * log s)) for d = n^{O(1)}, which agrees \
    whenever d <= poly(s) (in particular in VP K via exists_depthThreeCircuit_of_mem_VP, giving \
    2 ^ O(sqrt(max 1 deg) * log2(n + 2)), or when circuit size counts all n inputs), whereas for \
    sub-polynomial s << d the log((d + 2) * (s + 2)) factor is larger than log s. Output size \
    counts product terms plus product fan-ins (DepthThreeCircuit.totalSize; SPCircuit.size = \
    totalSize + 2 with one weighted SigmaPiOp.add gate per affine form), whereas GKKS Section 3 \
    (printed p. 6 / PDF p. 7, footnote 11) counts wires (at most O(n + 1) wires per affine form, \
    absorbed into 2 ^ O(R)). exists_depthThreeCircuit_det yields 2 ^ (O(sqrt(d) * log2(d + 2))) \
    non-homogeneous depth-three circuits for detFamily K (d >= 1, GKKS Section 1, printed p. 3 / \
    PDF p. 4); circuit_size_gt_of_depthThree_lower_bound and not_mem_VP_of_depthThree_lower_bound \
    give the non-uniform contrapositive transfers. Open items: the full non-homogeneous ABP \
    clause of GKKS Theorem 1.1 remains open (only the homogeneous-ABP step is registered in \
    gkks-depth-three-homog-abp-step), and machine-uniform black-box PIT lifting (GKKS Section 5.1 \
    Theorem 5.3 and Corollary 5.4, printed pp. 13-14 / PDF pp. 14-15) is outside this non-uniform \
    formalization and remains open."

register_result "gkks-depth-three-homog-abp-step" where
  title := "Homogeneous-ABP step of GKKS Theorem 1.1 (ABP part): depth-three chasm for \
    homogeneous linear ABPs"
  topic := "algebraic complexity"
  sources := [
    { paper := GuptaKamathKayalSaptharishi2013,
      theorem := "Theorem 1.1 (ABP part; homogeneous-ABP step only)",
      locator := "ECCC TR13-026 Revision 1, Section 1, printed p. 4 (PDF p. 5), and Section 4 \
        restated Theorem 1.1 & Sections 4.1-4.3.1, printed pp. 7-12 (PDF pp. 8-13)" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.DepthReduction.exists_depthThreeCircuit_of_homogMatrixABP
  ]
  review := .recorded
  scope := "Partial coverage (step only; full non-homogeneous ABP objective of GKKS Theorem 1.1 \
    remains open). Homogeneous-ABP input restriction: takes P : MatrixABP K n m satisfying \
    IsHomogLinearABP P (every edge label is a homogeneous linear form with constant term 0) and \
    P.poly.IsHomogeneous d (homogeneous output of degree d). GKKS Theorem 1.1 (ABP part, printed \
    p. 4 / PDF p. 5; restated Section 4, printed p. 7 / PDF p. 8) applies to arbitrary (possibly \
    non-homogeneous) ABPs computing degree-d polynomials via folklore ABP homogenization of size \
    s * d^2 (Section 3, printed p. 7 / PDF p. 8), which is not formalized here; full \
    non-homogeneous ABP coverage remains open. Field variant: generalizes GKKS's Q to any \
    [Field K] [CharZero K] (including Q, without algebraic closure). Size-bound variant: proves \
    D.totalSize <= 2 ^ (85 * sqrt(d * log2(m + 2) * log2(n + 2))) for all n, m, d : Nat \
    (including d = 0 and d > m, with no d = n^{O(1)} restriction), where m + 1 is the vertex \
    count of MatrixABP K n m (versus edge count <= (m + 1)^2) and DepthThreeCircuit.totalSize \
    counts product terms plus product fan-ins rather than GKKS's wire count (differing by at most \
    O(n + 1) wires per affine form, absorbed into 2 ^ O(sqrt(d * log m * log n)))."

register_result "gkks-ellison-powering-variant" where
  title := "Universal-basis (d + 1)^m variant of GKKS Lemma 5.7 (Ellison powering lemma)"
  topic := "algebraic complexity"
  sources := [
    { paper := GuptaKamathKayalSaptharishi2013,
      theorem := "Lemma 5.7 (universal-basis (d + 1)^m bound variant)",
      locator := "ECCC TR13-026 Revision 1, Section 5.2, printed p. 15 (PDF p. 16)" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.DepthReduction.exists_ellison_powering,
    Cslib.Circuits.Arithmetic.DepthReduction.span_linearForm_pow_eq_top
  ]
  review := .recorded
  scope := "Partial/relaxed-exponent variant of GKKS Section 5.2 Lemma 5.7 (ECCC TR13-026 \
    Revision 1, printed p. 15 / PDF p. 16; historical credit: paywalled Ellison 1969, \
    Ellison1969, not directly inspected). Over any [Field K] [CharZero K] (matching GKKS), \
    span_linearForm_pow_eq_top shows d-th powers of m-variate linear forms span \
    MvPolynomial.homogeneousSubmodule (Fin m) K d, and exists_ellison_powering extracts a single \
    universal family of r <= (d + 1) ^ m linear forms whose d-th powers span all degree-d \
    homogeneous m-variate polynomials over K. Size-bound variant: GKKS Lemma 5.7 states the \
    tighter bound (d + 1) ^ (m - 1) for m >= 1 (= 2 ^ O(m * log d)); this formalization proves \
    the weaker (d + 1) ^ m bound (still 2 ^ O(m * log d), uniform at m = 0, and with a universal \
    basis independent of P), leaving the tightened (d + 1) ^ (m - 1) exponent for m >= 1 open."

register_result "gkks-depth-three-to-depth-five-converse" where
  title := "GKKS Lemma 5.6: characteristic-zero reduction from depth-three circuits to \
    depth-five powering circuits"
  topic := "algebraic complexity"
  sources := [
    { paper := GuptaKamathKayalSaptharishi2013,
      theorem := "Lemma 5.6 (with Section 5.2 Eq. (3) shifted-term expansion)",
      locator := "ECCC TR13-026 Revision 1, Section 5.2, printed pp. 14-16 (PDF pp. 15-17)" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.DepthReduction.exists_depthFivePoweringCircuit_of_depthThree,
    Cslib.Circuits.Arithmetic.DepthReduction.exists_depthFivePoweringCircuit_of_depthThree_rpow
  ]
  corollaries := [
    Cslib.Circuits.Arithmetic.DepthReduction.homogeneousComponent_shift_depthThreeTerm
  ]
  review := .recorded
  scope := "Formalizes GKKS Section 5.2 Lemma 5.6 (ECCC TR13-026 Revision 1, printed p. 14 / \
    PDF p. 15; proof printed pp. 14-16 / PDF pp. 15-17). Field and parameters: holds over any \
    [Field K] [CharZero K] (matching GKKS) for any D : DepthThreeCircuit K (Fin n) with \
    D.polynomial.totalDegree <= d (renaming GKKS's (N, n) to (n, d)), yielding an equivalent \
    C : DepthFivePoweringCircuit K n with C.outerDeg <= d and C.innerDeg <= d. Size-bound and \
    model variant: GKKS Lemma 5.6 states wire-count size poly(N, d_fanin, s) * 2 ^ O(sqrt(n) * \
    log n) for top fan-in s and product fan-in <= d_fanin; \
    exists_depthFivePoweringCircuit_of_depthThree eliminates any separate fan-in parameter and \
    proves C.size <= 2 * (D.totalSize + 1) * (d + 1) ^ (3 * Nat.sqrt (2 * d) + 2) (linear in \
    D.totalSize + 1), and exists_depthFivePoweringCircuit_of_depthThree_rpow proves \
    (C.size : Real) <= (D.totalSize + 1) * 2 ^ (9 * sqrt(max 1 d) * log2(d + 2)). Here \
    C.size = 1 + 2 * C.outerFanIn + 2 * C.numInner counts internal gates (matching \
    C.toPoweringCircuit.internalGateCount), rather than C.toPoweringCircuit.wireCount (explicit \
    wire-count bounds on the output powering circuit are not part of the statement). Corollary \
    homogeneousComponent_shift_depthThreeTerm formalizes the shifted-term partition expansion \
    used in the proof (GKKS Section 5.2 Eq. (3), printed p. 15 / PDF p. 16, via \
    DepthThree.multiset_esymm_eq_sum_partition) rather than the Toeplitz determinant identity of \
    GKKS Lemma 5.5 (printed p. 14 / PDF p. 15), which remains unformalized here."
