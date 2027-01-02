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
      locator := "arXiv:1304.5777v2, Section 2 pp. 3-5, Section 4 Def. 4 p. 6, Prop. 3 p. 7, \
        Section 5 pp. 7-9, Section 6 pp. 10-12" }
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
  scope := "Over any commutative semiring K, compiles every syntactically homogeneous fan-in-two \
    HomogCircuit H (binary +, *, and constants in K; size S = H.circuit.size counts \
    internal/constant gates excluding the n variable leaves) into an equivalent homogeneous \
    MulBalancedCircuit B over SPCircuit K n (weighted arbitrary-fan-in sum gates SigmaPiOp.add \
    with scalar weights on incoming wires, and multiplication gates of fan-in <= 5 with child \
    degrees <= deg / 2; B.circuit.size counts internal/constant gates excluding variable leaves \
    and folds scalar weights into sums). Proves B.circuit.size <= (S + n + 1) ^ 4 directly atop \
    VSBR.lean without parse trees; because Tavenas v2 Proposition 3 admits unbounded fan-in sums \
    at input and counts all nodes including input leaves and explicit scalar-product gates, this \
    quartic bound is scoped to Lean's internal gate count with weighted sums from a fan-in-two \
    HomogCircuit rather than claimed as an unqualified numerical strengthening over Tavenas's \
    s ^ 6 + s ^ 4 + 1 bound. Also proves t * B.cutDeg t w + 3 * t <= 8 * B.deg w under the \
    hypothesis t <= B.deg w (required since a degree-0 constant wire with t = 1 would otherwise \
    give 3 <= 0; MulBalancedCircuit.mul_cutDeg_add_three_mul_le), yielding B.cutDeg t w <= 8 * a \
    for every wire w at t = ceil(B.deg w / a) = (B.deg w + a - 1) / a with 1 <= a \
    (MulBalancedCircuit.cutDeg_le_eight_mul, tightening Tavenas Lemma 3's 15 * a). \
    AgrawalVinay2008 and journal/MFCS editions are paywalled/uninspected."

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
      theorem := "Section 4.1 Theorem 4.1 and Section 4.2 Lemmas 4.3-4.4 (plus sqrt-block and \
        parameterized ABP-to-depth-five variants; asymptotic Corollaries 4.2 and 4.5 omitted)",
      locator := "ECCC TR13-026 Revision 1, Section 3 pp. 6-7 (PDF pp. 7-8) and Sections 4.1-4.2, \
        printed pp. 8-9 (PDF pp. 9-10)" }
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
    Waring.exists_waring_prod_X_two_pow using 2 ^ d powers for d + 1 factors (matching GKKS \
    Lemma 4.3's 2 ^ (d - 1) for d factors; paywalled Fischer1994 is background). Circuit models \
    and parameters vs GKKS Section 3: DepthFivePoweringCircuit uses bottom affine linear forms \
    (padding short products with constant 1 to maintain uniform exponents (a, b)), \
    HomogDepthFourCircuit.size = 1 + topFanIn + numBottomSum + numBottomProd and \
    DepthFivePoweringCircuit.size = 1 + 2 * outerFanIn + 2 * numInner (= \
    toPoweringCircuit.internalGateCount) count shared internal gates rather than GKKS Section 3's \
    wire count (printed p. 6 / PDF p. 7, footnote 11), and MatrixABP K n m is parameterized by \
    m + 1 vertices rather than ABP wire/edge count s. For GKKS Lemma 4.4, \
    exists_depthFivePoweringCircuit_of_homogDepthFour requires D.topProdFanIn <= a and \
    D.bottomDeg <= b (all a, b : Nat including b = 0) and compiles D into a uniform unit-sign \
    DepthFivePoweringCircuit with outerFanIn <= D.size * 2 ^ a, numInner <= D.size ^ 2 * 2 ^ b, \
    innerFanIn <= a * D.size * 2 ^ b, and size <= 5 * D.size ^ 2 * 2 ^ (a + b). The three ABP \
    theorems require homogeneous linear edge labels (IsHomogLinearABP P, zero constant term) and \
    homogeneous degree-d output (P.poly.IsHomogeneous d; non-homogeneous ABP homogenization \
    remains open): exists_homogDepthFourCircuit_of_homogMatrixABP (CommRing R, GKKS Theorem 4.1) \
    and exists_depthFivePoweringCircuit_of_homogMatrixABP (CharZero K) are parameterized by \
    arbitrary block size t >= 1 with a = ceil(d / t) = (d + t - 1) / t, and \
    exists_homogDepthFourCircuit_sqrt_of_homogMatrixABP sets the square-root block choice \
    t = Nat.sqrt d + 1. GKKS Corollaries 4.2 and 4.5 choose a = sqrt(d log n / log s) and state \
    asymptotic exp(O(sqrt(d log n log s))) wire size; those asymptotic Corollaries 4.2 and 4.5 \
    are explicitly left without coverage here (the asymptotic homogeneous-ABP depth-three step is \
    registered in gkks-depth-three-homog-abp-step). FOCS 2013 and SICOMP 2016 editions are \
    paywalled/uninspected."

register_result "gkks-saxena-duality-and-splitting-extension" where
  title := "GKKS Saxena duality, algebraically closed depth-three compilation, and splitting field"
  topic := "algebraic complexity"
  sources := [
    { paper := GuptaKamathKayalSaptharishi2013,
      theorem := "Section 4.3 Lemmas 4.6-4.7 and Section 4.3.1 Lemma 4.8",
      locator := "ECCC TR13-026 Revision 1, Section 3 pp. 6-7 (PDF pp. 7-8) and Sections \
        4.3-4.3.1, printed pp. 9-11 (PDF pp. 10-12)" }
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
    K-algebra at any m * d + 1 distinct points (paywalled Saxena2008 is background). For GKKS \
    Lemma 4.7, the paper states homogeneous depth-five input over Q, depth-three output over C, \
    and a Section 3 wire-size bound; exists_depthThreeCircuit_of_depthFivePowering generalizes \
    to arbitrary characteristic-zero base fields K, any algebraically closed extension L / K, \
    and possibly non-homogeneous affine-form circuits with varying exponents (including zero \
    exponents), proving exact bounds D.topFanIn <= s_2 * (s_2 * a + 1) and T.fanIn <= max 1 \
    (s_2 * a * b) for every T in D.terms, where s_2 = C.size counts shared internal gates and \
    a = C.outerDeg, b = C.innerDeg are maximum exponents (comparable to GKKS wire size via the \
    extra affine input wires per bottom linear form). For GKKS Lemma 4.8, \
    exists_splittingField_truncExpPoly_pow constructs a single finite intermediate field \
    L <= AlgebraicClosure K of degree <= (a * b) ^ a * b (all a : Nat, b >= 1) splitting every \
    E_a(s * ((i + 1 : Nat) : K) ^ b * t ^ b) for i : Nat and s in {1, -1}: this signed \
    (i + 1) ^ b family is Lean's deterministic interpolation specialization of Lemma 4.8 \
    matching the unit-sign middle weights from Lemma 4.4 (its unsigned s = 1 part recovers all \
    nonzero b-th powers c ^ b in K by rescaling the variable t |-> c * t in the i = 0 split \
    polynomial E_a(t ^ b)), and exists_finite_extension_depthThreeCircuit_of_depthFive compiles \
    uniform unit-sign depth-5 circuits over L with topFanIn <= C.outerFanIn * (C.innerFanIn * a \
    + 1) and product fan-in <= max 1 (C.innerFanIn * a * b). Field descent (Lemma 4.9), the \
    base-field depth-3 chasm, and the depth-5 converse are registered in \
    CslibFrontierResults/Entries/GKKSDepthThree.lean."
