/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.DepthReduction.Balanced
import CslibFrontier.Computability.Circuit.Arithmetic.DepthReduction.DepthFivePowering
import CslibFrontier.Computability.Circuit.Arithmetic.DepthReduction.SaxenaDuality
import CslibFrontier.Computability.Circuit.Arithmetic.DepthReduction.TavenasDepthFour

/-!
# Collected results: algebraic depth-four and depth-five/three reduction stages

Registers the Track A arithmetic depth-reduction stages in `Balanced.lean`, `TavenasDepthFour.lean`,
`DepthFivePowering.lean`, and `SaxenaDuality.lean` from [Tavenas2015] and
[GuptaKamathKayalSaptharishi2013] (citing `bib/algebraic-depth-chasms.bib` and `references.bib`),
building on `VSBR.lean` and `SPCircuit.lean` (Karn Seth), `RankSplitting.lean` (Karn Seth, Sam
Schlesinger), `Waring/ApolarityAndBorder.lean` (Swarat Chaudhuri, Samuel Schlesinger), and
`Determinant.lean` (Paul Cadman, Samuel Schlesinger, Aviv Bar Natan).

Companion results already registered elsewhere on `main` are omitted here to avoid duplicates:
`TavenasDepthFour.det_depthFour_tight` (Tavenas Corollary 3) is registered in
`CslibFrontierResults/Entries/TavenasDepthFour.lean`, and the `FieldDescent.lean` and
`GKKSDepthThree.lean` endpoints (field descent, characteristic-zero depth-three chasm,
homogeneous-ABP step, Ellison powering variant, and depth-five converse) are registered in
`CslibFrontierResults/Entries/GKKSDepthThree.lean`.
-/

register_result "tavenas-multiplication-balanced-circuits" where
  title := "Tavenas multiplication-balanced compilation and degree-cut bound"
  topic := "algebraic complexity"
  sources := [
    { paper := Tavenas2015,
      theorem := "Section 4 Proposition 3 and Section 6 Lemma 3 (degree-cut bound)",
      locator := "arXiv:1304.5777v2, Section 4 Def. 4 p. 6, Prop. 3 p. 7, Section 5 pp. 7-9, \
        Section 6 pp. 10-12" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.DepthReduction.exists_mulBalancedCircuit_of_homogCircuit,
    Cslib.Circuits.Arithmetic.DepthReduction.MulBalancedCircuit.mul_cutDeg_add_three_mul_le,
    Cslib.Circuits.Arithmetic.DepthReduction.MulBalancedCircuit.cutDeg_le_eight_mul
  ]
  review := .recorded
  reviewNote := "Recorded from arXiv:1304.5777v2 locators (SHA-256 \
    5ed0c2391e76566f5fae57fb93c6dbdd5e2ec0083fb737e1c01cc2acb1fc2621); awaits independent \
    six-point primary-source check (not human-reviewed)."
  scope := "Over any commutative semiring K, compiles every homogeneous fan-in-two HomogCircuit of \
    size S into an equivalent multiplication-balanced MulBalancedCircuit (mul fan-in <= 5, child \
    degrees <= deg / 2) of size <= (S + n + 1) ^ 4, strengthening Tavenas Prop. 3's \
    s ^ 6 + s ^ 4 + 1 bound and AgrawalVinay2008 (paywalled/uninspected) directly atop VSBR.lean \
    without parse trees, and proves t * cutDeg t w + 3 * t <= 8 * deg w yielding cutDeg <= 8 * a \
    (strengthening Tavenas Lemma 3's 15 * a). Journal/MFCS pagination is paywalled/uninspected."

register_result "tavenas-depth-four-chasm" where
  title := "Tavenas homogeneous depth-four chasm, permanent corollary, and determinant upper bound"
  topic := "algebraic complexity"
  sources := [
    { paper := Tavenas2015,
      theorem := "Section 6 Lemma 3 and Section 3 Theorems 1 and 2",
      locator := "arXiv:1304.5777v2, Section 2 pp. 3-5 (Defs. 1-2), Section 3 p. 5, \
        Section 6 pp. 10-12" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.DepthReduction.exists_homogDepthFourCircuit_of_mulBalancedCircuit,
    Cslib.Circuits.Arithmetic.DepthReduction.exists_homogDepthFourCircuit_component,
    Cslib.Circuits.Arithmetic.DepthReduction.exists_homogDepthFourCircuit_of_circuit,
    Cslib.Circuits.Arithmetic.DepthReduction.exists_homogDepthFourCircuit_perm_of_mem_VP,
    Cslib.Circuits.Arithmetic.DepthReduction.exists_homogDepthFourCircuit_det
  ]
  review := .recorded
  reviewNote := "Recorded from arXiv:1304.5777v2 locators (SHA-256 \
    5ed0c2391e76566f5fae57fb93c6dbdd5e2ec0083fb737e1c01cc2acb1fc2621); awaits independent \
    six-point primary-source check (not human-reviewed)."
  scope := "Over any commutative semiring K (and commutative ring K for det). Circuit model vs \
    Tavenas v2 Definitions 1-2 and Theorem 1: Lean starts from fan-in-two arithmetic circuits \
    c : Circuit (arithSignature K) n 1 (binary +, *, and constants in K; c.size counts \
    internal/constant gates excluding the n variable leaves, whereas Tavenas allows unbounded \
    fan-in and counts input leaves), and output size D.size = 1 + D.topFanIn + D.numBottomSum + \
    D.numBottomProd (= D.toSPCircuit.size) counts output/internal gates excluding the n variable \
    leaves (adding n recovers Tavenas Definition 2's node count). Lemma 3 \
    (exists_homogDepthFourCircuit_of_mulBalancedCircuit) cuts a MulBalancedCircuit of size S and \
    degree d (1 <= a <= d) into a homogeneous depth-four circuit with topProdFanIn <= 8 * a \
    (tightening 15 * a), bottomDeg <= d / a, topFanIn <= choose (S + n + 8 * a) (8 * a), \
    numBottomSum = S + n, and shared numBottomProd = choose (n + d / a) (d / a). For Theorem 1 \
    with 1 <= d, Lean uses normalized base-2 logarithms L_s = Real.logb 2 ((d + 2) * (c.size + \
    2)) and L_n = Real.logb 2 (n + 2) (replacing Tavenas's log(ds) and log n to stay >= 1 at \
    small parameters), alpha = sqrt(d * L_n / L_s), beta = sqrt(d * L_s / L_n), and R = sqrt(d * \
    L_s * L_n): exists_homogDepthFourCircuit_component (k <= d) and \
    exists_homogDepthFourCircuit_of_circuit (totalDegree <= d) prove D.topProdFanIn <= 8 * alpha \
    + 1, D.bottomDeg <= 2 * beta + 1 (relaxing Tavenas Theorem 1's bottomDeg <= beta to O(beta) \
    with + 1 slack), and D.size <= 2 ^ (290 * R) (component) or 2 ^ (292 * R) (full polynomial). \
    Homogeneity preservation in exists_homogDepthFourCircuit_of_circuit is guaranteed \
    specifically when c.polynomial 0 is homogeneous of degree d (IsHomogeneous d -> \
    D.IsHomogeneous d; lower-degree homogeneous polynomials use d := deg or the component \
    theorem). Theorem 2 (permFamily K in VP K) and exists_homogDepthFourCircuit_det give \
    homogeneous degree-n depth-four circuits for n >= 1 with topProdFanIn, bottomDeg <= C * sqrt \
    n and D.size <= 2 ^ (C * sqrt n * Real.logb 2 (n + 2)). Historical predecessors \
    AgrawalVinay2008 and Koiran2012 are background; journal/MFCS editions are \
    paywalled/uninspected."

register_result "tavenas-depth-four-monomial-lower-bounds" where
  title := "Tavenas monomial-counting depth-four lower bounds"
  topic := "algebraic complexity"
  sources := [
    { paper := Tavenas2015,
      theorem := "Section 7 Lemma 6 and Theorem 3",
      locator := "arXiv:1304.5777v2, Section 7 pp. 12-13" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.DepthReduction.size_lower_bound_of_topProdFanIn_le,
    Cslib.Circuits.Arithmetic.DepthReduction.size_lower_bound_of_bottomFanIn_ge
  ]
  review := .recorded
  reviewNote := "Recorded from arXiv:1304.5777v2 locators (SHA-256 \
    5ed0c2391e76566f5fae57fb93c6dbdd5e2ec0083fb737e1c01cc2acb1fc2621); awaits independent \
    six-point primary-source check (not human-reviewed)."
  scope := "Over any commutative semiring K, any HomogDepthFourCircuit with >= n! monomials \
    satisfies n! <= (numBottomProd + 1) ^ v and (for 4 <= n, 1 <= v) size >= 2 ^ ((n / (3 * v)) * \
    log2(n / 3)) when topProdFanIn <= v (Lemma 6), and n! <= (numBottomProd + 1) ^ (n / t) and \
    (for 4 <= n) size >= 2 ^ ((t / 3) * log2(n / 3)) whenever output totalDegree <= n and every \
    bottom product has fan-in >= t >= 1 (strengthening Theorem 3 by dropping syntactic \
    homogeneity). Tavenas Corollary 3 (det_depthFour_tight) is registered in \
    CslibFrontierResults/Entries/TavenasDepthFour.lean."

register_result "gkks-depth-five-powering-and-abp-chasm" where
  title := "GKKS Fischer powering, depth-five compilation, and homogeneous ABP block splitting"
  topic := "algebraic complexity"
  sources := [
    { paper := GuptaKamathKayalSaptharishi2013,
      theorem := "Section 4.1 Theorem 4.1 and Corollary 4.2, Section 4.2 Lemmas 4.3-4.4 and \
        Corollary 4.5",
      locator := "ECCC TR13-026 Revision 1, Sections 4.1-4.2, printed pp. 8-9 (PDF pp. 9-10)" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.DepthReduction.exists_fischer_powering,
    Cslib.Circuits.Arithmetic.DepthReduction.exists_depthFivePoweringCircuit_of_homogDepthFour,
    Cslib.Circuits.Arithmetic.DepthReduction.exists_homogDepthFourCircuit_of_homogMatrixABP,
    Cslib.Circuits.Arithmetic.DepthReduction.exists_homogDepthFourCircuit_sqrt_of_homogMatrixABP,
    Cslib.Circuits.Arithmetic.DepthReduction.exists_depthFivePoweringCircuit_of_homogMatrixABP
  ]
  review := .recorded
  reviewNote := "Recorded from ECCC TR13-026 Revision 1 locators (SHA-256 \
    f11544084f1f39276b3fbc23d81f85dd5f9f29eb97dc6640a9aed56fda36a0cd); awaits independent \
    six-point primary-source check (not human-reviewed)."
  scope := "Proves algebra-element Fischer powering over [Field K] [CharZero K] via \
    Waring.exists_waring_prod_X_two_pow (paywalled Fischer1994 credited in scope), GKKS Lemma 4.4 \
    compiling any HomogDepthFourCircuit into a uniform unit-sign DepthFivePoweringCircuit of \
    size <= 5 * s1 ^ 2 * 2 ^ (a + b) (all a, b : Nat including b = 0), and homogeneous MatrixABP \
    block splitting into depth-4 (CommRing R, Thm. 4.1 and Cor. 4.2) and depth-5 powering \
    (CharZero K, Cor. 4.5; non-homogeneous ABP homogenization remains open). FOCS 2013 and \
    SICOMP 2016 editions are paywalled/uninspected."

register_result "gkks-saxena-duality-and-splitting-extension" where
  title := "GKKS Saxena duality, algebraically closed depth-three compilation, and splitting field"
  topic := "algebraic complexity"
  sources := [
    { paper := GuptaKamathKayalSaptharishi2013,
      theorem := "Section 4.3 Lemmas 4.6-4.7 and Section 4.3.1 Lemma 4.8",
      locator := "ECCC TR13-026 Revision 1, Sections 4.3-4.3.1, printed pp. 9-11 (PDF pp. 10-12)" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.DepthReduction.saxena_duality,
    Cslib.Circuits.Arithmetic.DepthReduction.exists_depthThreeCircuit_of_depthFivePowering,
    Cslib.Circuits.Arithmetic.DepthReduction.exists_splittingField_truncExpPoly_pow,
    Cslib.Circuits.Arithmetic.DepthReduction.exists_finite_extension_depthThreeCircuit_of_depthFive
  ]
  review := .recorded
  reviewNote := "Recorded from ECCC TR13-026 Revision 1 locators (SHA-256 \
    f11544084f1f39276b3fbc23d81f85dd5f9f29eb97dc6640a9aed56fda36a0cd); awaits independent \
    six-point primary-source check (not human-reviewed)."
  scope := "Over any [Field K] [CharZero K], proves Saxena's duality identity in any commutative \
    K-algebra at any m * d + 1 distinct points (paywalled Saxena2008 credited in scope), GKKS \
    Lemma 4.7 compiling any DepthFivePoweringCircuit (uniformly across all exponents, including \
    degenerate zero exponents) into DepthThreeCircuit over any algebraically closed extension \
    L / K, and Lemma 4.8 constructing a single finite intermediate field L <= AlgebraicClosure K \
    of degree <= (a * b) ^ a * b (all a : Nat, b >= 1) splitting all \
    E_a(s * (i + 1) ^ b * t ^ b) for s in {1, -1} and compiling uniform unit-sign depth-5 \
    circuits over L. Field descent (Lemma 4.9), the base-field depth-3 chasm, and the depth-5 \
    converse are registered in CslibFrontierResults/Entries/GKKSDepthThree.lean."
