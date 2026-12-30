/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.TwoPartyInnerProduct

/-!
# Collected results: two-party differential privacy for the inner product
-/

register_result "vadhan2016-two-party-inner-product" where
  title := "Two-party differential privacy upper and lower bounds for the inner product"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 9.3, Theorem 9.4",
      locator := "August 9, 2016 tutorial manuscript, §9.3, printed pp. 75–76 \
        (PDF pp. 76–77)" }
  ]
  theorems := [
    Cslib.Privacy.multipartyDifferentiallyPrivate_twoPartyInnerProductProtocol,
    Cslib.Privacy.twoPartyInnerProductProtocol_outputLaw_error_gt_le,
    Cslib.Privacy.twoPartyInnerProductProtocol_outputLaw_error_gt_le_sqrt,
    Cslib.Privacy.innerProduct_charFun_sq_le,
    Cslib.Privacy.MultipartyDifferentiallyPrivate.exists_twoParty_innerProduct_error_le,
    Cslib.Privacy.MultipartyDifferentiallyPrivate.exists_twoParty_innerProduct_error_gt_one
  ]
  corollaries := [
    Cslib.Privacy.twoPartyInnerProductProtocol_outputLaw,
    Cslib.Privacy.randomizedResponseSurveyLaw_innerProduct_error_ge_le,
    Cslib.Privacy.norm_innerProduct_charFun_le,
    Cslib.Privacy.innerProduct_mod_dist_le,
    Cslib.Privacy.innerProduct_eq_le,
    Cslib.Privacy.innerProduct_abs_sub_le,
    Cslib.Privacy.BroadcastProtocol.conditionalSnd_uniformInput_eq_pi,
    Cslib.Privacy.MultipartyDifferentiallyPrivate.posteriorInput_hammingRatioBounded,
    Cslib.Privacy.MultipartyDifferentiallyPrivate.twoPartyUniformJoint_innerProduct_error_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author agent 6-point primary-source check (0 human \
    reviews) by tholop-source-two-party-inner-product on 2026-12-30 at commit \
    a3c0711a8ecf7849320f329f146fc6df4a40b6df (PR \
    https://github.com/cslib-community/cslib-frontier/pull/24513) against Vadhan2016 \
    (August 9, 2016 tutorial manuscript, SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692, §9.3, Theorem 9.4, \
    printed pp. 75–76 / PDF pp. 76–77): verified source locators, opened definitions \
    (boolInnerProduct, normalizedInnerProduct, twoPartyInput, twoPartyInnerProductProtocol, \
    HammingRatioBounded, and uniformInputTranscriptJoint, inputConsistencyMass, \
    posteriorInput in Multiparty), all 6 primary theorems and 9 corollaries (including \
    randomizedResponseSurveyLaw_innerProduct_error_ge_le for any p ≠ 1 / 2 and \
    innerProduct_mod_dist_le without redundant hk), deviation disclosures, formulas, and \
    4 non-vacuous concrete witnesses; McGregor–Mironov–Pitassi–Reingold–Talwar–Vadhan \
    (2010) and Vazirani (1987) were not inspected directly and are omitted from sources; \
    agent review is not human review."
  scope := "Synchronous finite-round interactive two-party broadcast protocols \
    (BroadcastProtocol (Fin 2) (Fin m → Bool) Rand Msg Out r) estimating the normalized \
    inner product IP(x, y) = ⟨x, y⟩ / m on {0, 1}^m × {0, 1}^m (where each party holds \
    m = n / 2 rows of an n-row Boolean dataset) under HammingAdjacent. Part 1 (upper \
    bound) constructs the 2-round protocol twoPartyInnerProductProtocol m ε hε in which \
    party 0 broadcasts bit-wise randomized response x̂ at localRandomizedResponseProb ε = \
    exp ε / (exp ε + 1) and party 1 broadcasts noisy counts (⟨x̂, y⟩ + Z₁, |y| + Z₂) \
    with independent discreteLaplace (2 / ε) noise, proving exact (ε, 0)-multiparty DP \
    for all m : ℕ and ε > 0 \
    (multipartyDifferentiallyPrivate_twoPartyInnerProductProtocol), Hoeffding \
    concentration 2 exp(-2 m (2 p - 1)² α²) of the debiased randomized-response \
    inner-product estimator for any coin bias p ≠ 1 / 2 \
    (randomizedResponseSurveyLaw_innerProduct_error_ge_le), \
    explicit non-asymptotic exponential-tail accuracy \
    ((exp ε + 1) / (exp ε - 1)) · (√(log (4 / β) / (2 m)) + 4 log (8 / β) / (ε m)) for \
    all m ≠ 0, ε > 0, β > 0 (twoPartyInnerProductProtocol_outputLaw_error_gt_le), and \
    explicit (8 / ε) · √(log (8 / β) / m) accuracy on 0 < ε ≤ 1 whenever \
    16 log (8 / β) / ε ^ 2 ≤ m (twoPartyInnerProductProtocol_outputLaw_error_gt_le_sqrt). \
    Part 2 (lower bound) proves for arbitrary r-round interactive (ε, 0)-multiparty DP \
    protocols on uniform inputs (X, Y): conditional independence (X, Y) | T = t \
    (conditionalSnd_uniformInput_eq_pi), posterior 1-bit likelihood-ratio \
    boundedness HammingRatioBounded ε (posteriorInput_hammingRatioBounded), inductive \
    L² characteristic-function contraction \
    𝔼_Y |𝔼_X[exp(i θ ⟨X, Y⟩)]|² ≤ (1 - (exp ε / (exp ε + 1)³)(1 - cos θ))^m \
    (innerProduct_charFun_sq_le) and exponential decay (norm_innerProduct_charFun_le), \
    modular uniformity \
    |Pr[⟨X, Y⟩ mod k = s] - 1 / k| ≤ exp(-4 m (exp ε / (exp ε + 1)³) / k²) \
    (innerProduct_mod_dist_le), log-free point-mass and interval anticoncentration \
    (innerProduct_eq_le, innerProduct_abs_sub_le), existence of inputs x, y with \
    Pr[|out - IP(x, y)| ≤ α] ≤ (2 α m + 1) · 2 √((exp ε + 1)³ / (exp ε · m)) for \
    m ≠ 0, α ≥ 0 (exists_twoParty_innerProduct_error_le), and literal (1, 0)-DP \
    high-probability lower bound Pr[β / (32 √(2 m)) < |out - IP(x, y)|] ≥ 1 - β \
    whenever β > 0 and 512 / β ^ 2 ≤ m (exists_twoParty_innerProduct_error_gt_one). \
    Deviations from Vadhan2016 §9.3 Theorem 9.4: (1) protocols have a fixed finite round \
    count r : ℕ with \
    discrete PMF randomness rather than data-dependent stopping times (bounded-round \
    protocols embed by padding); (2) Part 1 adds independent discreteLaplace (2 / ε) \
    noises on ℤ to the integer statistics ⟨x̂, y⟩ and |y| rather than continuous \
    Lap(O(1 / (ε² n))) noise on ℝ (achieving the same O(1 / (ε √m)) rate with an explicit \
    regime 0 < ε ≤ 1, 16 log (8 / β) / ε ^ 2 ≤ m); (3) Part 2 proves the non-asymptotic \
    lower bound directly from HammingRatioBounded ε via L² characteristic-function \
    contraction and Fourier inversion rather than via Chor–Goldreich two-source \
    extraction, yielding both ⟨X, Y⟩ mod k uniformity at k = Õ(√m) and a log-free \
    Ω(1 / √m) lower bound (explicitly requiring m ≠ 0 and, at ε = 1 with failure \
    probability β > 0, 512 / β ^ 2 ≤ m); (4) Vadhan2016 attributes Theorem 9.4 to \
    McGregor–Mironov–Pitassi–Reingold–Talwar–Vadhan (2010) and the mod-2 \
    Santha–Vazirani extractor to Vazirani (1987), neither of which was inspected \
    directly here."
