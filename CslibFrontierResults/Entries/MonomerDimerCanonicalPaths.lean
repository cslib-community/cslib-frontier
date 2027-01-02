/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.MarkovChain.Matching.CanonicalPaths

/-!
# Collected results: Jerrum-Sinclair monomer-dimer canonical paths and rapid mixing
-/

register_result "monomer-dimer-canonical-paths-mixing" where
  title := "Jerrum-Sinclair canonical paths, conductance, spectral gap, and mixing time for the \
    monomer-dimer chain"
  topic := "probability"
  sources := [
    { paper := JerrumSinclair1989,
      theorem := "Section 4 Eq. (13) and Theorem 4.2",
      locator := "SIAM J. Comput. 18(6):1149--1178, 1989 (DOI 10.1137/0218077; author scan \
        https://people.eecs.berkeley.edu/~sinclair/perm.pdf, 30 pp., SHA-256 \
        607ee31f4dbea8dd7cc3f59ca27915252334671268c6b4251069a23cd8ada3e9): Section 4 \
        pp. 1164--1166, Eq. (13) p. 1165, Theorem 4.2 pp. 1164--1166" },
    { paper := Sinclair1992,
      theorem := "Section 2, Theorem 5 and Corollary 6",
      locator := "Section 2, Theorem 5 and Corollary 6, author copy (23 pp., SHA-256 \
        b922fc595fba756a6626a28d75744d61620fd69304df16dd73330db2a8827944), PDF pp. 8-9 \
        (https://people.eecs.berkeley.edu/~sinclair/flow.pdf#page=8)" },
    { paper := LevinPeres2017,
      theorem := "Theorem 12.4 and Corollary 13.21",
      locator := "2nd ed., Section 12.2 Theorem 12.4 printed p. 163 / PDF p. 179; Section 13.4 \
        Corollary 13.21 printed p. 188 / PDF p. 204" }
  ]
  theorems := [
    Cslib.Probability.MarkovChain.monomerDimerCanonicalPaths_weight_le,
    Cslib.Probability.MarkovChain.conductance_monomerDimerChain_ge,
    Cslib.Probability.MarkovChain.spectralGap_monomerDimerChain_ge,
    Cslib.Probability.MarkovChain.mixingTime_monomerDimerChain_le
  ]
  corollaries := [
    Cslib.Probability.MarkovChain.injOn_monomerDimerCanonicalEncoding,
    Cslib.Probability.MarkovChain.conductance_monomerDimerBaseChain_ge,
    Cslib.Probability.MarkovChain.spectralGap_monomerDimerBaseChain_ge
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit 0346160afdc968574c32009e9465a7d6a839d3d6 \
    on https://github.com/cslib-community/cslib-frontier/pull/26048."
  scope := "Any finite simple graph G = (V, E) with positive real edge weights c : Sym2 V → ℝ \
    (∀ e ∈ G.edgeFinset, 0 < c e), extremal weights C_max = maxEdgeWeight G c = max(1, max_{e ∈ E} \
    c e) and c_min = minEdgeWeight G c = min(1, min_{e ∈ E} c e), Gibbs distribution \
    monomerDimerGibbs G c hc, non-lazy base chain monomerDimerBaseChain G c, and lazy chain \
    monomerDimerChain G c = (monomerDimerBaseChain G c).lazy. \
    monomerDimerCanonicalPaths_weight_le formalizes Jerrum-Sinclair (1989) Section 4 Eq. (13) in \
    terms of the non-lazy base-chain ergodic flow Q_0(t) = π(t.1) P_0(t.1, t.2) (which is twice \
    the lazy chain's off-diagonal ergodic flow, accounting for the factor 2 |E| C_max^2 here \
    versus 4 |E| C_max^2 for the lazy chain), paired with the injective complementary matching \
    encoding monomerDimerCanonicalEncoding (injOn_monomerDimerCanonicalEncoding). \
    conductance_monomerDimerChain_ge formalizes Jerrum-Sinclair (1989) Theorem 4.2, proving \
    1 / (8 |E| C_max^2) ≤ (monomerDimerChain G c).conductance (monomerDimerGibbs G c hc) whenever \
    G.edgeFinset.Nonempty (guarding against the 1-state empty-edge boundary), eliminating the \
    auxiliary LinearOrder V via Fintype.equivFin V; conductance_monomerDimerBaseChain_ge is the \
    non-lazy base-chain variant giving 1 / (4 |E| C_max^2). spectralGap_monomerDimerChain_ge \
    (1 / (4 |E| min(|V|, |E|) C_max^2)) and its non-lazy base-chain variant \
    spectralGap_monomerDimerBaseChain_ge (1 / (2 |E| min(|V|, |E|) C_max^2)) combine the \
    canonical-paths weight bound and length bound ≤ min(|V|, |E|) via \
    inv_congestion_le_spectralGap (Sinclair 1992; Levin-Peres 2017 Corollary 13.21). \
    mixingTime_monomerDimerChain_le combines the canonical-paths spectral-gap bound with \
    Levin-Peres (2017) Theorem 12.4 and Corollary 13.21 unconditionally for all 0 < ε (including \
    Fin 0), proving mixingTime ≤ ⌈(4 |E| min(|V|, |E|) C_max^2) ((1 / 2) |E| log((1 + C_max) / \
    c_min) + log(1 / (2 ε)))⌉₊. This bound is polynomial in |V|, |E|, numeric C_max = \
    maxEdgeWeight G c, log((1 + C_max) / c_min), and log(1 / ε): polynomial dependence on numeric \
    C_max alone does not yield bit-polynomial runtime for arbitrary binary-encoded edge weights. \
    This entry does not formalize the unary-weighted or unweighted FPRAS reductions (Corollaries \
    4.3--4.5 of Jerrum-Sinclair 1989)."
