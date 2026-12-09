/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Pebbling.PaulTarjanCeloni
import CslibFrontier.Computability.PropertyTesting.Algebraic.KaufmanRonFlatsAndLowerBound
import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.DualComposition
import CslibFrontier.Computability.QueryComplexity.DirectSum
import CslibFrontier.Computability.QueryComplexity.PointerFunction
import CslibFrontier.Computability.QueryComplexity.Randomized.Promise
import CslibFrontier.Crypto.Computational.Pairing.CBDH
import CslibFrontier.Crypto.Primitives.PRG.BRRY
import CslibFrontier.Crypto.Primitives.PRG.RegularWidth4INW.PermutationAllWidth

/-!
# Result registry entries for pebbling, property testing, query complexity, PRG, and CBDH reductions
-/

register_result "paul-tarjan-celoni-black-pebbling-lower-bound" where
  title := "Paul–Tarjan–Celoni Ω(N / log₂ N) black-pebbling lower bound for fan-in-2 DAGs"
  topic := "space complexity"
  sources := [
    { paper := Nordstrom2015Survey,
      theorem := "Theorem 7.1 and Section 7.1 (black-pebbling lower bound of Paul–Tarjan–Celoni)",
      locator := "Section 7, Theorem 7.1 & Definition 7.2, pp. 51–53 (25 March 2015 manuscript, \
        PebblingSurveyTMP.pdf)" }
  ]
  theorems := [
    Cslib.Pebbling.ptcSink_blackPebblingPrice_gt,
    Cslib.Pebbling.exists_ptcSink_blackPebblingPrice_gt
  ]
  review := .recorded
  scope := "Constructs arbitrarily large finite acyclic directed graphs of in-degree at most 2 \
    with a distinguished target vertex whose no-sliding black-pebbling price exceeds \
    N / (124928 * log₂ N), matching the Hopcroft–Paul–Valiant O(N / log₂ N) upper bound up to a \
    constant factor. Uses non-explicit probabilistic Pinsker concentrators (all superconcentrator \
    helpers are private) and Nordström's no-sliding BlackStep model (differs by at most 1 from \
    sliding). Original historical reference PaulTarjanCeloni1977 (Math. Systems Theory 10(1), \
    239–251) is paywalled; verified against Nordstrom2015Survey."

register_result "kaufman-ron-reed-muller-flat-characterization" where
  title := "Jutla–Patthak–Rudra–Zuckerman weighted pseudoflat characterization of Reed–Muller \
    codes over 𝔽_p"
  topic := "property testing"
  sources := [
    { paper := JutlaPatthakRudraZuckerman2004,
      theorem := "Section 3, Theorem 3.11 and equations (9)–(10)",
      locator := "Section 3, Theorem 3.11 and equations (9)–(10) (authors' manuscript \
        low_deg_test.pdf)" },
    { paper := HaramatyShpilkaSudan2013,
      theorem := "Definition 1.1 and Proposition 1.2 (prime-field testing dimension t = d/(p-1)+1)",
      locator := "ECCC TR11-059, Section 1.1 (p. 2) and Section 4.3 (p. 16)" },
    { paper := KaufmanRon2006,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.PropertyTesting.ReedMuller.jutlaPatthakRudraZuckerman_mem_reedMuller_iff
  ]
  review := .recorded
  scope := "Characterizes membership in the n-variate degree-d Reed–Muller code over ZMod p for \
    every prime p and all n, d : ℕ via vanishing of the single weighted pseudoflat sum of \
    JutlaPatthakRudraZuckerman2004 (§3, Theorem 3.11 and equations (9)–(10)): writing \
    d = (p - 1)k + R with k = d / (p - 1) and R = d % (p - 1), takes t = k + 1 directions and \
    weights the distinguished coordinate (placed last in Lean) by exponent p - 2 - R. \
    HaramatyShpilkaSudan2013 Proposition 1.2 confirms the testing dimension t = d / (p - 1) + 1 \
    (without stating this weighted criterion); KaufmanRon2006 (SIAM J. Comput. 36(3), 779–802, \
    paywalled) provides the general-field affine-flat background."

register_result "kaufman-ron-reed-muller-adaptive-query-lower-bound" where
  title := "Scoped degree-dependent Ω(2^(d+1)) adaptive query lower bounds for binary Reed–Muller \
    testing"
  topic := "property testing"
  sources := [
    { paper := AlonKaufmanKrivelevichLitsynRon2005,
      theorem := "Theorem 2 and Corollary 8",
      locator := "Section 4.1, printed p. 9 (author manuscript lowdeg13.pdf)" }
  ]
  theorems := [
    Cslib.PropertyTesting.ReedMuller.rm_adaptive_query_lower
  ]
  review := .recorded
  scope := "Scoped formalization of the degree-dependent 2^(d+1) part on full truth tables \
    (RandomizedDecisionTree on Fin n → Bool) for RM(n, d) over ZMod 2; does not include the \
    shortened-code model or the 1/ε factor in Corollary 8 of AlonKaufmanKrivelevichLitsynRon2005 \
    (printed p. 9). States three exact full-table bounds: (1) for d + 1 ≤ n, one-sided testers \
    rejecting at relative distance ≥ 2^(-(d+1)) satisfy 2^(d+1) ≤ μ.depth; (2) for d + 1 ≤ n, \
    two-sided (≤ 1/3 error) testers at proximity 2^(-(d+1)) satisfy 2^(d+1) ≤ 3 * μ.depth; \
    (3) for 2 * d + 1 ≤ n and 6 ≤ n, two-sided (≤ 1/3 error) testers at constant proximity 1/10 \
    satisfy 2^(d+1) ≤ μ.depth."

register_result "sherstov-bun-thaler-dual-composition-and-or" where
  title := "One-sided dual block composition and tight Ω(√(m·n)) approximate degree of AND_m ∘ OR_n"
  topic := "query complexity"
  sources := [
    { paper := Sherstov2013AndOr,
      theorem := "Theorem 1.1 and Theorem 3.1",
      locator := "Theory of Computing 9(20), pp. 654 and 657" },
    { paper := BunThaler2015,
      theorem := "Theorem 1 and Theorem 2",
      locator := "arXiv:1302.6191v3, Section 2 Theorem 1 (p. 3) and Section 3 Theorem 2 & §3.2 \
        (pp. 4–7)" },
    { paper := Spalek2008,
      theorem := "Theorem 1, Corollary 2, Theorem 6, and Theorem 7",
      locator := "arXiv:0803.4516v1, Sections 2–3, pp. 2–4" }
  ]
  theorems := [
    Cslib.QueryComplexity.isDualPoly_dualComp_and,
    Cslib.QueryComplexity.isDualPoly_dualComp_or,
    Cslib.QueryComplexity.isDualPoly_orDualPoly,
    Cslib.QueryComplexity.isDualPoly_andDualPoly,
    Cslib.QueryComplexity.isDualPoly_dualComp_andOfOr_explicit,
    Cslib.QueryComplexity.isDualPoly_dualComp_tribes_explicit,
    Cslib.QueryComplexity.mul_le_two_hundred_mul_approxDegree_andOfOr_sq,
    Cslib.QueryComplexity.mul_le_two_hundred_mul_approxDegree_tribes_sq
  ]
  review := .recorded
  scope := "Formalizes Sherstov–Bun–Thaler one-sided dual-polynomial block composition, explicit \
    closed-form barycentric dual witnesses for OR_n, AND_n, AND_m ∘ OR_n, and canonical Tribes, \
    and the unconditional bounds m * n ≤ 200 * approxDegree (1 / 3) (AND_m ∘ OR_n) ^ 2 and \
    s * w ≤ 200 * approxDegree (1 / 3) (tribes w s) ^ 2 for all m, n, w, s : ℕ."

register_result "jain-klauck-santha-decision-tree-direct-sum" where
  title := "Optimal direct-sum theorems for deterministic and randomized decision tree complexity"
  topic := "query complexity"
  sources := [
    { paper := JainKlauckSantha2010,
      theorem := "Theorem 1 (coordinate-independent lower bound), Corollary 1 \
        (exact tensor equality), and Theorem 2 (randomized direct sum)",
      locator := "arXiv:1004.0105v1, Section 3 Theorem 1 (p. 3), Corollary 1 (p. 5), \
        and Section 4 Theorem 2 (p. 5)" }
  ]
  theorems := [
    Cslib.QueryComplexity.relComplexity_tensorRel,
    Cslib.DecisionTree.complexity_tensor,
    Cslib.QueryComplexity.le_relRandComplexity_tensorRel,
    Cslib.QueryComplexity.le_randomizedComplexity_tensor,
    Cslib.QueryComplexity.le_randomizedComplexityOn_tensor
  ]
  review := .recorded
  scope := "Proves exact additivity D(R^{⊗ J}) = |J| · D(R) of deterministic query complexity on \
    finite nonempty tensor products of relations and functions, and the randomized direct-sum \
    lower bound δ² · |J| · R_{ε/(1-δ)+δ}(R) ≤ R_ε(R^{⊗ J}) for all 0 < δ < 1 on relations, \
    total functions, and promise problems via Yao's minimax and adaptive conditioning."

register_result "gpw-abblss-pointer-function-certificate-separation" where
  title := "Quadratic deterministic-vs-certificate separation via the GPW/ABBLSS pointer function"
  topic := "query complexity"
  sources := [
    { paper := GoosPitassiWatson2018,
      theorem := "Theorem 5 (Section 2.1 pointer function)",
      locator := "ECCC TR15-050, Theorem 5 (p. 3) and Section 2.1 (pp. 4–5)" },
    { paper := AmbainisBalodisBelovsLeeSanthaSmotrovs2017,
      theorem := "Section 1.2 (Göös–Pitassi–Watson pointer function)",
      locator := "arXiv:1506.04719v3, Section 1.2, pp. 4–5" }
  ]
  theorems := [
    Cslib.QueryComplexity.le_complexity_pointerFn,
    Cslib.QueryComplexity.certificateComplexity_pointerFn_le,
    Cslib.QueryComplexity.exists_certificateComplexity_lt_complexity_rpow
  ]
  review := .recorded
  scope := "Defines the Boolean-encoded m × (m + 1) grid pointer function pointerFn m, proves \
    m * (m + 3) / 2 ≤ DecisionTree.complexity (pointerFn m) (asymptotically ≥ m² / 2) via an \
    explicit adversary strategy and certificateComplexity (pointerFn m) ≤ 2 * (m + 1) * cellBits m \
    (O(m log m)), yielding ∀ α > 1/2, ∃ m, C(pointerFn m) < D(pointerFn m)^α."

register_result "promise-query-polynomial-degree-bounds" where
  title := "Unconstrained off-promise polynomial degree bounds and symmetrization on promise \
    domains"
  topic := "query complexity"
  sources := [
    { paper := BealsBuhrmanCleveMoscaDeWolf2001,
      theorem := "Section 3, Lemma 3.2 (Minsky–Papert symmetrization background for \
        layer-alternation degree lower bounds)",
      locator := "arXiv:quant-ph/9802049, Section 3 Lemma 3.2 (p. 3)" }
  ]
  theorems := [
    Cslib.DecisionTree.degreeOn_le_complexityOn,
    Cslib.DecisionTree.approxDegreeOn_le_complexityOn,
    Cslib.QueryComplexity.le_approxDegreeOn_of_layer_alt,
    Cslib.QueryComplexity.two_le_degreeOn_deutschJozsa
  ]
  review := .recorded
  scope := "Formalizes unconstrained off-promise promise-domain exact and approximate polynomial \
    degree (constraining p on x ∈ P with no boundedness requirement for x ∉ P, unlike BBCMW's \
    bounded partial-function approximate degree), proves degreeOn P f ≤ complexityOn P f and \
    approxDegreeOn ε P f ≤ complexityOn P f for deterministic promise decision trees, proves \
    the Hamming-layer alternation lower bound via Minsky–Papert symmetrization (with \
    BealsBuhrmanCleveMoscaDeWolf2001 Section 3 Lemma 3.2 as symmetrization background), and \
    derives 2 ≤ degreeOn for the Deutsch–Jozsa promise. Historical references NisanSzegedy1994 \
    and DeutschJozsa1992 are paywalled and not locally consulted; no quantum query bound \
    (Theorems 4.3, 4.8) or decision-tree upper bound (Corollary 5.5) is formalized here."

register_result "cbdh-hardness-reductions" where
  title := "Computational Bilinear Diffie–Hellman reductions to DBDH, Co-CDH, CDH, and DLog"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Attack Game 15.8 and Definition 15.12 (computational counterpart)",
      locator := "Section 15.6.3.2, pp. 649–650 (Version 0.6)" },
    { paper := BonehFranklin2003,
      theorem := "Section 3.1 (Bilinear Diffie–Hellman Problem and Assumption)",
      locator := "Section 3.1, pp. 8–9 (author full version bfibe.pdf)" }
  ]
  theorems := [
    Cslib.Crypto.PairingGroupFamily.DecisionBDH.cbdh,
    Cslib.Crypto.PairingGroupFamily.CBDH.coCdh,
    Cslib.Crypto.PairingGroupFamily.CBDH.cdh,
    Cslib.Crypto.PairingGroupFamily.CBDH.discreteLog,
    Cslib.Crypto.PairingGroupFamily.CBDH.discreteLog_target,
    Cslib.Crypto.PairingGroupFamily.CBDH.cdh_sourceOne,
    Cslib.Crypto.PairingGroupFamily.CBDH.discreteLog_sourceOne
  ]
  review := .recorded
  scope := "Defines the asymmetric Computational Bilinear Diffie–Hellman (CBDH) game and \
    assumption over PairingGroupFamily (arbitrary caller setup law and uniform ZMod q exponents \
    including 0, matching Pairing/Assumptions.lean) and proves uniform strict PPT reductions \
    showing DecisionBDH implies CBDH (when supported group orders satisfy m n ≤ q with 1 / m n \
    negligible) and CBDH implies Co-CDH, source-group CDH, and source/target DiscreteLog."

register_result "brry-knp-regular-permutation-prg" where
  title := "BRRY/KNP pseudorandom generator for regular and permutation ROBPs"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := BRRY2014,
      theorem := "Lemma 4, Theorem 5, and Theorem 6",
      locator := "ECCC TR10-035, Section 4, Lemma 4 (p. 6), Theorem 5 (p. 7), and Theorem 6 \
        (p. 9)" },
    { paper := KNP2011,
      theorem := "Sections 1.1 and 1.3 (regular and permutation ROBPs)",
      locator := "ECCC TR10-113, Sections 1.1 and 1.3, pp. 3 and 5" }
  ]
  theorems := [
    Cslib.Crypto.PRG.BRRY.seedLen_brryParam_le,
    Cslib.Crypto.PRG.BRRY.secure_brryGenerator_regular,
    Cslib.Crypto.PRG.BRRY.secure_brryGenerator_regular_of_brryParam,
    Cslib.Crypto.PRG.BRRY.secure_brryGenerator_permutation_of_brryParam
  ]
  review := .recorded
  scope := "Constructs the computable recursive small-bias Cayley-step PRG brryGenerator of \
    Braverman–Rao–Raz–Yehudayoff using AGHP powering, bounds its seed length by \
    1 + k * (8 * d + 24 * ⌈log₂(w + 1)⌉ + 14 * ⌈log₂(k + 2)⌉ + 10) (seedLen_brryParam_le), and \
    proves its distributional security (Generator.Secure) at error (2 ^ d)⁻¹ against ordered \
    regular and permutation read-once branching programs of width w and length 2 ^ k. Scope is \
    distributional PRG security (no uniform logspace or polynomial-time Turing-machine evaluation \
    certificate for brryMap is proved here, matching PRG/INW.lean)."

register_result "inw-all-width-permutation-robp" where
  title := "All-width binary INW generator fools ordered permutation ROBPs with length-free error"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := KNP2011,
      theorem := "Theorem 8 (Main Theorem) and Section 1.3 (permutation ROBPs)",
      locator := "ECCC TR10-113, Section 1.3 (p. 5) and Section 3 Theorem 8 (pp. 11–13)" }
  ]
  theorems := [
    Cslib.Crypto.PRG.RegularWidth4INW.spineReplacement_perm,
    Cslib.Crypto.PRG.RegularWidth4INW.inw_fools_permutation_robp,
    Cslib.Crypto.PRG.RegularWidth4INW.inw_fools_permutation_robp_bool
  ]
  review := .recorded
  scope := "Proves via a representation-theory-free orbit co-rank induction that the classical \
    binary INW generator (over any INW.Tower with spectral expansion λ ≤ permLambdaMax W) fools \
    ordered width-W permutation ROBPs of any length n ≤ 2^r with length-free error \
    |A|(W - |A|) C_perm(W) λ. Scope is distributional fooling against ReadOnceProgram (2^r) \
    (Fin W) Bool (no uniform logspace or Turing-machine evaluation certificate is proved here, \
    matching PRG/INW.lean). Original INW generator reference ImpagliazzoNisanWigderson1994 (STOC \
    1994, pp. 356–364) is paywalled; permutation ROBP result verified against KNP2011 (ECCC \
    TR10-113)."
