/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.Approximation.SetCover.AgreementGame
import CslibFrontier.Computability.PCP.Approximation.SetCover.AgreementSamplers

/-!
# Collected results: agreement samplers, projection-game agreement boosting, and list agreement
-/

register_result "agreement-sampler-partition-collision" where
  title := "Partition-collision bound for abstract agreement samplers"
  topic := "hardness of approximation"
  original := true
  sources := [
    { paper := Moshkovitz2015,
      theorem := "Lemma 4.3 (abstract sampler collision bound)",
      locator := "ToC 11(7), §4.1, p. 226" }
  ]
  theorems := [
    Cslib.PCP.AgreementSampler.countP_colliding_le
  ]
  corollaries := [
    Cslib.PCP.affineLineSamplerField_tuples_length,
    Cslib.PCP.length_affineLineTuples,
    Cslib.PCP.affineLineTuplesCapped_eq_uncapped,
    Cslib.PCP.length_injTuples,
    Cslib.PCP.countP_mem_injTuples,
    Cslib.PCP.countP_pair_injTuples
  ]
  review := .recorded
  scope := "Independent abstract formulation supporting the combinatorial partition-collision step \
    of Moshkovitz (2015, §4.1, Lemma 4.3, p. 226) used inside Lemma 4.4. For any \
    H : AgreementSampler n D (a nonempty list of length-D duplicate-free tuples in [0, n) with \
    uniform single-element degree H.leftDeg and pair-collision degree H.pairDeg satisfying \
    H.pairDeg * n * (n - 1) ≤ D * (D - 1) * H.tuples.length), any coloring lbl : ℕ → α \
    ([DecidableEq α]) whose color fibers in [0, n) each have cardinality at most ε * n, and any \
    ε : ℝ, at most (ε * D * (D - 1) / 2) * H.tuples.length tuples in H.tuples contain two distinct \
    coordinates of the same color. Deviations from Lemma 4.3: (1) abstracts the graph into the \
    AgreementSampler n D interface for arbitrary n, D : ℕ (including n = 0 and D < 2) and \
    arbitrary ε : ℝ rather than restricting to 0 < ε < 1, prime power D, and n = D^m; (2) proves \
    the sharper fraction ε * D * (D - 1) / 2 in cleared-denominator form (implying Lemma 4.3's \
    ε * D^2); (3) concrete instantiations live separately in AgreementSamplers.lean: \
    affineLineSamplerField F m hm (noncomputable, arbitrary finite field F of order D = |F|, \
    m ≥ 1, n = D^m, enumerating all n * (n - 1) parameterized ordered affine lines rather than \
    C(n, 2) / C(D, 2) unordered geometric lines, so each line has multiplicity D * (D - 1) while \
    keeping |V| = n * (n - 1) ≤ n^2 and exact pair-collision density), executable prime-field \
    affineLineSampler p m hp hm over (ZMod p)^m (with fuel-capped affineLineTuplesCapped), and \
    unrestricted executable injectiveTupleSampler n D hDn (for arbitrary D ≤ n of size \
    Nat.descFactorial n D, matching the p. 226 remark on the ≈ |U|^D full construction). Open: no \
    single existential theorem bundles affineLineSamplerField with countP_colliding_le and \
    |V| ≤ n^{O(1)}, and no multi-tape ComputableInPolyTime certificate for the affine-line \
    construction is proved in this module."

register_result "projection-game-agreement-boosting" where
  title := "Parameterized projection-game agreement boosting via abstract tuple samplers"
  topic := "hardness of approximation"
  original := true
  sources := [
    { paper := Moshkovitz2015,
      theorem := "Lemma 4.4 (parameterized sampler-abstracted variant)",
      locator := "ToC 11(7), §4.1, pp. 226–227" }
  ]
  theorems := [
    Cslib.PCP.boostProjGame_agreementSoundness
  ]
  corollaries := [
    Cslib.PCP.boostProjGame_wellFormed,
    Cslib.PCP.boostProjGame_isRightRegular,
    Cslib.PCP.boostProjGame_isBiRegular,
    Cslib.PCP.boostProjGame_isSimple,
    Cslib.PCP.boostProjGame_satisfiable
  ]
  review := .recorded
  scope := "Independent parameterized formulation supporting the soundness-to-agreement-soundness \
    transformation of Moshkovitz (2015, §4.1, Lemma 4.4, pp. 226–227). Given a well-formed, \
    n-right-regular (1 ≤ n) variable-alphabet projection game G : ProjGameInstance with standard \
    soundness G.ValueLe η, any caller-supplied H : AgreementSampler n D, and any ε > 0, \
    boostProjGame G H satisfies AgreementSoundness (η / ε + ε * D * (D - 1) / 2). Deviations from \
    Lemma 4.4: (1) abstracts the prime-power affine-line graph into an arbitrary caller-supplied \
    AgreementSampler n D, dropping prime-power restrictions on D and n = D^m; (2) parameterizes \
    input soundness η : ℝ and threshold ε > 0 independently, yielding η / ε + ε * D * (D - 1) / 2 \
    (specializing η = ε^2 * D^2 gives ε * D^2 + ε * D * (D - 1) / 2 ≤ 2 * ε * D^2, strictly \
    sharpening Lemma 4.4's 2 * ε * D^2); (3) requires only WellFormed and IsRightRegular n (1 ≤ n) \
    for agreement soundness, without requiring IsBiRegular (assumed WLOG in Moshkovitz §3) or \
    IsSimple (TotallyDisagrees checks e₁.left ≠ e₂.left on incEdges b, matching distinct \
    A-neighbors on simple bipartite graphs); (4) structural preservation and completeness are \
    proved as separate companion theorems (boostProjGame_wellFormed, boostProjGame_isRightRegular \
    giving B-degree D unconditionally, boostProjGame_isBiRegular giving (dL * H.leftDeg, D), \
    boostProjGame_isSimple, and boostProjGame_satisfiable for perfect completeness c = 1; the \
    p. 227 proof remark preserving arbitrary satisfied fraction c < 1 is not formalized), while \
    alphabet sizes (leftAlphabet, rightAlphabet), numLeft, and numRight = G.numRight * \
    H.tuples.length hold definitionally on boostProjGameByTuples. Open: Lemma 4.4's constant-power \
    instance-size blow-up requires instantiating H with a polynomial-size sampler (such as \
    affineLineSamplerField or affineLineSampler) and is not bundled here, nor is a multi-tape \
    ComputableInPolyTime reduction certificate proved in this module."

register_result "list-agreement-soundness-of-agreement-soundness" where
  title := "Agreement soundness implies list-agreement soundness with quadratic list-size loss"
  topic := "hardness of approximation"
  sources := [
    { paper := Moshkovitz2015,
      theorem := "Lemma 4.7",
      locator := "ToC 11(7), §4.1, pp. 227–228" }
  ]
  theorems := [
    Cslib.PCP.listAgreementSoundness_of_agreementSoundness
  ]
  review := .recorded
  scope := "Direct formalization of Moshkovitz (2015, §4.1, Lemma 4.7, pp. 227–228; Definitions \
    4.1–4.2 and 4.5–4.6, pp. 225, 227). For every well-formed variable-alphabet bipartite \
    projection game G : ProjGameInstance (G.WellFormed: positive alphabets 0 < G.leftAlphabet and \
    0 < G.rightAlphabet, in-bounds edge endpoints, and in-bounds projection targets), every δ : ℝ, \
    and every ℓ : ℕ, G.AgreementSoundness δ implies G.ListAgreementSoundness ℓ ((ℓ : ℝ) ^ 2 * δ). \
    Formal-setting details and generalizations over the printed statement: (1) stated at the \
    single-instance level on ProjGameInstance (matching the proof of Lemma 4.7 on pp. 227–228 and \
    applying pointwise to any formula-to-Label-Cover reduction in Definitions 4.2 and 4.6); (2) \
    holds for all ℓ : ℕ (including ℓ = 0, where empty lists vacuously totally disagree) and all \
    δ : ℝ rather than restricting to ℓ ≥ 1 and 0 < ε' < 1; (3) ListAgreementSoundness quantifies \
    over all list assignments L : ℕ → Finset ℕ with (L a).card ≤ ℓ and entries below \
    G.leftAlphabet (strictly strengthening exact-cardinality ℓ-subsets in Definitions 4.5–4.6 \
    without requiring ℓ ≤ |Σ_A|; shorter lists are padded to Fin ℓ → ℕ using 0 < G.leftAlphabet); \
    (4) uses cleared-denominator bounds |{b < numRight | ¬ TotallyDisagrees}| ≤ δ * numRight \
    (equivalent to ≥ 1 - δ fraction when 0 < G.numRight and trivial 0 ≤ 0 when G.numRight = 0) and \
    tests e₁.left ≠ e₂.left over incEdges b (matching distinct A-neighbors on simple bipartite \
    graphs while remaining well-defined on multigraph edge lists)."
