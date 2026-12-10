/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.BranchingProgram.ReadOnceExtractorLowerBound
import CslibFrontier.Computability.Circuit.Quantum.BGKShallowAdvantage
import CslibFrontier.Foundations.Combinatorics.Additive.DiasDaSilvaHamidouneAndRestrictedSumsets
import CslibFrontier.Foundations.Combinatorics.Additive.EllenbergGijswijtCapSetAndNaslundSawin
import CslibFrontier.Foundations.Combinatorics.Convexity.OrderedFieldTverbergAndZonotopeEhrhart
import CslibFrontier.Foundations.Combinatorics.FiniteField.MultiplicityKakeyaMerger
import CslibFrontier.Foundations.Combinatorics.GaussianMatchingCover
import CslibFrontier.Foundations.Data.Code.Krawtchouk
import CslibFrontier.Foundations.Data.Code.MRRW
import CslibFrontier.Foundations.Probability.Gaussian.Poincare

/-! # Collected results: shallow quantum advantage, additive and convex combinatorics, and codes -/

register_result "bgk-1d-magic-square-shallow-advantage" where
  title := "Unconditional constant-depth quantum advantage via the 1D magic-square relation"
  topic := "quantum complexity"
  sources := [
    { paper := BravyiGossetKonigTomamichel2020, theorem := unverified, locator := unverified },
    { paper := BravyiGossetKonig2018, theorem := unverified, locator := unverified },
    { paper := Mermin1990, theorem := unverified, locator := unverified },
    { paper := Peres1990, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Quantum.bgkCircuit_measure_accepts_eq_one,
    Cslib.Quantum.bgkCoherentCircuit_measure_accepts_eq_one,
    Cslib.Quantum.bgk_booleanCircuit_depth_lower_bound,
    Cslib.Quantum.bgk_booleanCircuit_avg_win_le,
    Cslib.Quantum.bgk_randomizedBooleanCircuit_avg_win_le
  ]
  corollaries := [
    Cslib.Quantum.bgk_lightCone_avg_win_le,
    Cslib.Quantum.bgk_lightCone_not_exact,
    Cslib.Quantum.bgk_lightCone_mixture_avg_win_le
  ]
  review := .recorded
  scope := "Noiseless 1D two-track Magic Square relation on N >= 2 sites (4N - 2 qubits). A \
    depth-4 nearest-neighbor quantum circuit with site-local final measurement and a coherent \
    input-independent depth-6 arity-5 circuit solve the relation with probability 1, whereas \
    any fan-in-2 De Morgan Boolean circuit (or randomized distribution thereof) of depth d has \
    uniform average win probability at most 8/9 + 4 * (2^d)^2 / (9 * (N - 1)), forcing \
    N <= 4 * 4^d + 1 for exact solution."

register_result "dias-da-silva-hamidoune-restricted-sumsets" where
  title := "Alon-Nathanson-Ruzsa and Dias da Silva-Hamidoune restricted sumset lower bounds"
  topic := "combinatorics"
  sources := [
    { paper := DiasDaSilvaHamidoune1994, theorem := unverified, locator := unverified },
    { paper := AlonNathansonRuzsa1995, theorem := unverified, locator := unverified },
    { paper := AlonNathansonRuzsa1996, theorem := unverified, locator := unverified },
    { paper := ErdosHeilbronn1964, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.Additive.card_weightedPolyRestrictedSumset_ge,
    Cslib.Combinatorics.Additive.card_polyRestrictedSumset_ge,
    Cslib.Combinatorics.Additive.card_restrictedKSumset_ge_charP,
    Cslib.Combinatorics.Additive.card_restrictedKSumset_ge_charZero,
    Cslib.Combinatorics.Additive.card_restrictedSumset_self_ge_charP,
    Cslib.Combinatorics.Additive.card_restrictedSumset_self_ge_charZero,
    Cslib.Combinatorics.Additive.card_restrictedSumset_ge_of_card_ne_charP,
    Cslib.Combinatorics.Additive.card_restrictedSumset_ge_of_card_ne_charZero
  ]
  corollaries := [
    Cslib.Combinatorics.Additive.card_weightedRestrictedKSumset_ge_charP,
    Cslib.Combinatorics.Additive.card_weightedRestrictedKSumset_ge_charZero,
    Cslib.Combinatorics.Additive.card_binaryWeightedRestrictedSumset_ge_charP,
    Cslib.Combinatorics.Additive.asymErdosHeilbronn_zmod_iff_prime,
    Cslib.Combinatorics.Additive.diasDaSilvaHamidoune_zmod_iff,
    Cslib.Combinatorics.Additive.erdosHeilbronn_self_zmod_iff
  ]
  review := .recorded
  scope := "Over any field of prime characteristic p or characteristic 0, proves the general \
    Alon-Nathanson-Ruzsa polynomial-restricted sumset bound via Combinatorial Nullstellensatz \
    and deduces the Erdős-Heilbronn and k-fold Dias da Silva-Hamidoune lower bounds \
    min(p, k * |A| - k^2 + 1) together with weighted variants and exact composite ZMod n \
    characterizations."

register_result "alon-list-snevily-latin-transversals" where
  title := "Alon list-Snevily additive Latin transversal theorem"
  topic := "combinatorics"
  sources := [
    { paper := Alon2000, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.Additive.alon_list_snevily,
    Cslib.Combinatorics.Additive.snevily_zmod_odd_prime,
    Cslib.Combinatorics.Additive.not_snevily_zmod_even
  ]
  review := .recorded
  scope := "In a field of prime characteristic p, for any k-subset A (k < p) and lists of \
    size k of distinct elements per row, proves existence of distinct a_i + b_i via Dyson's \
    squared Vandermonde constant-term coefficient, yielding Snevily's conjecture in ZMod p \
    for odd primes p and its failure in even cyclic groups ZMod (2m)."

register_result "olson-erdos-heilbronn-subset-sums" where
  title := "Erdős-Heilbronn subset-sum lower bound and Olson's all-residue theorem"
  topic := "combinatorics"
  sources := [
    { paper := Olson1968, theorem := unverified, locator := unverified },
    { paper := DiasDaSilvaHamidoune1994, theorem := unverified, locator := unverified },
    { paper := ErdosHeilbronn1964, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.Additive.card_finsetSubsetSums_ge_charP,
    Cslib.Combinatorics.Additive.olson_forall_exists_nonempty_subset_sum_eq
  ]
  corollaries := [
    Cslib.Combinatorics.Additive.exists_finsetSubsetSums_card_eq_zmod,
    Cslib.Combinatorics.Additive.exists_zero_sum_free_subset_zmod
  ]
  review := .recorded
  scope := "Over any field of prime characteristic p, any finite subset A satisfies \
    |Σ(A)| >= min(p, floor((|A| + 1)^2 / 4) + 1) when 0 is excluded, and if 4p <= |A|^2 + 6 \
    then every element of ZMod p is a nonempty subset sum of A, matched by unit-exact extremal \
    subset constructions."

register_result "tao-diagonal-slice-rank" where
  title := "Tao's diagonal tensor slice-rank theorem over arbitrary fields"
  topic := "combinatorics"
  sources := [
    { paper := Tao2016SliceRank, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.SliceRankMethod.hasOrderSliceRankLe_diagonal_iff,
    Cslib.Combinatorics.SliceRankMethod.exists_ortho_card_support_ge
  ]
  review := .recorded
  scope := "For every field F, finite type A, and arity k >= 2, a diagonal k-tensor with \
    nonzero diagonal entries has order-k slice rank at most r if and only if |A| <= r, proved \
    via a support-maximizing kernel vector lemma."

register_result "ellenberg-gijswijt-cap-set-bound" where
  title := "Ellenberg-Gijswijt cap-set and tri-colored sum-free exponential upper bounds"
  topic := "combinatorics"
  sources := [
    { paper := EllenbergGijswijt2017, theorem := unverified, locator := unverified },
    { paper := BlasiakChurchCohnGrochowNaslundSawinUmans2017,
      theorem := unverified, locator := unverified },
    { paper := Pellegrino1970, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.SliceRankMethod.card_tricoloredSumFree_le_lowDeg,
    Cslib.Combinatorics.SliceRankMethod.tricoloredSumFree_pow_mul_le_all_prime,
    Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_le_lowDeg,
    Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_zmod3_cube_le,
    Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_all_odd_prime_le
  ]
  corollaries := [
    Cslib.Combinatorics.SliceRankMethod.threeAPFree_and_card_pellegrinoCap4,
    Cslib.Combinatorics.SliceRankMethod.exists_threeAPFree_zmod3_twenty_pow
  ]
  review := .recorded
  scope := "Specialized to prime fields ZMod p (rather than general prime-power fields F_q). \
    Bounds tri-colored sum-free sets for every prime p >= 2 and ThreeAPFree subsets of \
    (ZMod p)^n for every odd prime p by 3 * lowDegMonomialCount p n, giving division-free \
    5625^n * |A|^3 <= 27 * 117649^n on (ZMod 3)^n and 25^n * |A| <= 3 * (23p)^n universally, \
    paired with Pellegrino's 20-cap in (ZMod 3)^4 and 20^m product-cap lower bounds."

register_result "croot-lev-pach-zmod4-three-ap-free" where
  title := "Croot-Lev-Pach exponential 3-AP-free bound in (Z/4Z)^n"
  topic := "combinatorics"
  sources := [
    { paper := CrootLevPach2017, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.SliceRankMethod.card_zmodFour_threeAPFree_le,
    Cslib.Combinatorics.SliceRankMethod.card_zmodFour_threeAPFree_cube_le
  ]
  corollaries := [
    Cslib.Combinatorics.SliceRankMethod.exists_zmodFour_threeAPFree_six_pow
  ]
  review := .recorded
  scope := "For subsets A of (ZMod 4)^n with no distinct triple satisfying x + y = 2z \
    (IsZModFourThreeAPFree), proves |A| <= 3 * 2^n * sum_{j <= n/3} choose(n, j) and \
    |A|^3 <= 27 * 54^n (base 54^(1/3) ~ 3.7798 via rational-free degree split k = floor(2n/3), \
    compared with the paper's real-optimized 4^0.926), paired with explicit 6^m constructions \
    in (ZMod 4)^(2m)."

register_result "naslund-sawin-three-sunflower-free" where
  title := "Naslund-Sawin exponential upper bound for 3-sunflower-free set families"
  topic := "combinatorics"
  sources := [
    { paper := NaslundSawin2017, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.SliceRankMethod.card_uniform_threeSunflowerFree_le,
    Cslib.Combinatorics.SliceRankMethod.card_uniform_threeSunflowerFree_cube_le,
    Cslib.Combinatorics.SliceRankMethod.card_threeSunflowerFree_cube_le
  ]
  corollaries := [
    Cslib.Combinatorics.SliceRankMethod.exists_uniform_threeSunflowerFree_pow,
    Cslib.Combinatorics.SliceRankMethod.exists_threeSunflowerFree_three_pow
  ]
  review := .recorded
  scope := "Stated directly on ¬ Cslib.ContainsSunflower 3 F for families of subsets of Fin n: \
    gives 4^n * |F|^3 <= 27 * 27^n on uniform families and \
    4^n * |F|^3 <= 27 * (n + 1)^3 * 27^n on arbitrary families (base 3 / 2^(2/3) ~ 1.8899), \
    paired with explicit 3^m lower-bound families on Fin (3m)."

register_result "ordered-field-tverberg-barany-rado-kirchberger" where
  title := "Ordered-field Wolfe, Kirchberger, Colorful Carathéodory, Tverberg, and Rado theorems"
  topic := "combinatorics"
  sources := [
    { paper := Tverberg1966, theorem := unverified, locator := unverified },
    { paper := Tverberg1981, theorem := unverified, locator := unverified },
    { paper := Sarkaria1992, theorem := unverified, locator := unverified },
    { paper := Barany1982, theorem := unverified, locator := unverified },
    { paper := BaranyOnn1997, theorem := unverified, locator := unverified },
    { paper := Rado1946, theorem := unverified, locator := unverified },
    { paper := Kirchberger1903, theorem := unverified, locator := unverified },
    { paper := Wolfe1976, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.OrderedFieldConvexity.exists_simplex_min_sqDist,
    Cslib.Combinatorics.OrderedFieldConvexity.kirchberger_separation,
    Cslib.Combinatorics.OrderedFieldConvexity.colorful_caratheodory,
    Cslib.Combinatorics.OrderedFieldConvexity.tverberg_partition,
    Cslib.Combinatorics.OrderedFieldConvexity.exists_rado_centerpoint
  ]
  corollaries := [
    Cslib.Combinatorics.OrderedFieldConvexity.exists_not_strictlySeparated_with_all_sub_d_add_one,
    Cslib.Combinatorics.OrderedFieldConvexity.exists_injective_no_tverberg_partition
  ]
  review := .recorded
  scope := "Purely algebraic over every ordered field K (without Real, compactness, or square \
    roots): proves Wolfe's minimum-squared-distance simplex theorem, Kirchberger's strict \
    hyperplane separation theorem (with d + 1 sharpness), Bárány's Colorful Carathéodory \
    theorem, Tverberg's theorem for every r >= 1 and d >= 0 via Sarkaria-Bárány-Onn (with \
    strictly injective (r - 1)(d + 1) sharpness), and Rado's centerpoint theorem."

register_result "shephard-stanley-zonotope-ehrhart-reciprocity-pick" where
  title := "Shephard-Stanley zonotope Ehrhart polynomial, Ehrhart-Macdonald reciprocity, and Pick"
  topic := "combinatorics"
  sources := [
    { paper := Shephard1974, theorem := unverified, locator := unverified },
    { paper := Stanley1991, theorem := unverified, locator := unverified },
    { paper := Macdonald1971, theorem := unverified, locator := unverified },
    { paper := Pick1899, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.OrderedFieldConvexity.card_zonotopeLatticePts_eq_eval,
    Cslib.Combinatorics.OrderedFieldConvexity.card_zonotopeLatticePts_of_isUnimodular,
    Cslib.Combinatorics.OrderedFieldConvexity.card_zonotopeRelIntLatticePts_reciprocity,
    Cslib.Combinatorics.OrderedFieldConvexity.pick_zonogon,
    Cslib.Combinatorics.OrderedFieldConvexity.pick_lattice_triangle
  ]
  review := .recorded
  scope := "For any integer generator family V : Fin m -> Fin d -> Int (including non-unimodular, \
    parallel, zero, and low-rank families), proves |(t * Z(V)) ∩ Z^d| = L_Z(t) for all t : Nat \
    with minor-gcd coefficients, relative-interior reciprocity \
    |(t * Z(V)°) ∩ Z^d| = (-1)^(rank V) L_Z(-t) for all t >= 1, unimodular specialization, and \
    2D Pick's theorem for full-rank integer zonogons and arbitrary nondegenerate lattice \
    triangles."

register_result "dkss-lagrange-curve-merger-and-extractors" where
  title := "DKSS Lagrange curve-tube incidence, somewhere-source merger, and extractor composition"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := DvirKoppartySarafSudan2013, theorem := unverified, locator := unverified },
    { paper := HILL1999, theorem := unverified, locator := unverified },
    { paper := Vadhan2012, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.FiniteField.curveTubeIncidenceBound_of_le,
    Cslib.Combinatorics.FiniteField.isSource_curveMerger,
    Cslib.Combinatorics.FiniteField.dist_curveMergerTwoUniversal_le
  ]
  corollaries := [
    Cslib.Combinatorics.FiniteField.toOuterMeasure_seedMajority_ne_le_of_curveMergerExtractor,
    Cslib.Combinatorics.FiniteField.exists_seedMajority_eq_of_curveMergerExtractor
  ]
  review := .recorded
  scope := "Over a finite field F using the multiplicity method from \
    Kakeya.MultiplicityMethod, proves heavy-tube incidence bounds for degree-(Lambda - 1) \
    Lagrange curves, deduces an exact-min-entropy somewhere-k-source curve merger into \
    PMF.IsSource (with zero log2(1 - eps) loss), composes with strong extractors and \
    two-universal hashing, and bounds weak-source seed-majority simulation error."

register_result "strong-extractor-read-once-width-lower-bound" where
  title := "Read-once branching-program width lower bound for strong extractors"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := NisanZuckerman1996, theorem := unverified, locator := unverified },
    { paper := HatamiHoza2024, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.BranchingPrograms.rpow_lt_card_state_of_isStrongExtractor_readOnce
  ]
  review := .recorded
  scope := "Any source-first ReadOnceProgram over a finite state space computing a strong \
    (k, eps)-extractor on N-bit sources with eps < 1/2 has strictly more than 2^(N - k) states."

register_result "gaussian-poincare-and-smooth-max-bounds" where
  title := "Gaussian Poincaré inequality and smooth-max Gaussian bounds"
  topic := "probability"
  sources := [
    { paper := Pisier1986, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Probability.Gaussian.integral_sub_mean_sq_le_of_hasFDerivAt_stdGaussian,
    Cslib.Probability.Gaussian.integral_sub_mean_sq_sup'_inner_le,
    Cslib.Probability.Gaussian.integral_sup'_inner_stdGaussian_le
  ]
  review := .recorded
  scope := "Under the standard d-dimensional Gaussian measure stdGaussian, proves the \
    bounded-gradient Gaussian Poincaré inequality Var f <= L^2 via Ornstein-Uhlenbeck \
    interpolation, its log-sum-exp smooth-max corollary Var(max_{w in S} <v_w, g>) <= L^2, \
    and the finite-maximum expectation bound E[max_{w in S} <v_w, g>] <= sqrt(2 R log |S|)."

register_result "arv-lee-gaussian-matching-cover-bound" where
  title := "Arora-Rao-Vazirani / Lee l2^2 Gaussian-width matching-cover lower bound"
  topic := "combinatorics"
  sources := [
    { paper := AroraRaoVazirani2009, theorem := unverified, locator := unverified },
    { paper := Lee2005, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.GaussianMatchingCover.gaussian_matching_cover_sq_dist_ge,
    Cslib.GaussianMatchingCover.card_ge_exp_of_gaussian_matching_cover
  ]
  review := .recorded
  scope := "Using the Gaussian Poincaré and finite-maximum bounds from \
    Foundations.Probability.Gaussian.Poincare, proves the Arora-Rao-Vazirani / Lee l2^2 \
    matching-cover lower bound \
    eta * sqrt(eta) * sigma^2 / (8 * sqrt(2 * log |V|)) <= Delta and its exponential \
    cardinality corollary exp(eta^3 * sigma^4 / (128 * Delta^2)) <= |V| for |V| >= 3 \
    (deriving eta <= 1/2 and 0 < Delta internally)."

register_result "delsarte-binary-krawtchouk-lp-bound" where
  title := "Binary Krawtchouk polynomials, MacWilliams-Delsarte inequalities, and Delsarte LP bound"
  topic := "coding theory"
  sources := [
    { paper := Delsarte1972, theorem := unverified, locator := unverified },
    { paper := Delsarte1973, theorem := unverified, locator := unverified },
    { paper := MacWilliamsSloane1977, theorem := unverified, locator := unverified },
    { paper := McElieceRodemichRumseyWelch1977, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Code.delsarte_lp_bound,
    Cslib.Code.delsarte_lp_bound_of_coeffs,
    Cslib.Code.sum_distanceDistribution_mul_krawtchouk_nonneg,
    Cslib.Code.krawtchouk_christoffel_darboux
  ]
  review := .recorded
  scope := "Unrestricted binary codes C in (iota -> Bool): establishes Krawtchouk orthogonality, \
    symmetry, nonnegative linearization, the Christoffel-Darboux identity, MacWilliams-Delsarte \
    inequalities sum_j A_j(C) K_k(j; n) >= 0, and Delsarte's LP bound |C| <= f(0) / f_0 for \
    polynomials with nonnegative Krawtchouk coefficients (f_0 > 0) nonpositive on {d, ..., n}."

register_result "mrrw1-binary-code-rate-bound" where
  title := "First McEliece-Rodemich-Rumsey-Welch (MRRW1) finite and asymptotic code rate bound"
  topic := "coding theory"
  sources := [
    { paper := McElieceRodemichRumseyWelch1977, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Code.mrrw1_card_le,
    Cslib.Code.mrrw1_rate_le,
    Cslib.Code.eventually_rate_le_mrrw1
  ]
  corollaries := [
    Cslib.Code.krawtchouk_rayleigh_bound,
    Cslib.Code.krawtchoukSmallestRoot_le_window
  ]
  review := .recorded
  scope := "Unrestricted binary codes via Delsarte's LP bound and Jacobi Rayleigh-quotient bounds \
    on the smallest root of K_t(x; n): proves finite bounds |C| <= 2(t + 1) choose(n, t + 1) and \
    rate(C) <= H_2((t + 1)/n) + log2(n)/n whenever r_1(n, t) <= d, and the asymptotic first \
    MRRW bound rate(C_s) <= H_2(1/2 - sqrt(delta (1 - delta))) + eps eventually for families \
    with block length -> infty and relative minimum distance >= delta in [0, 1/2]."
