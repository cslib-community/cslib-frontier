/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.Protocol.Balancing

/-!
# Deterministic two-party communication protocol balancing and depth-vs-leaf-count bound
-/

register_result "protocol-tree-balancing-and-depth-leaf-bound" where
  title := "Deterministic two-party communication protocol balancing and depth-vs-leaf-count bound"
  topic := "communication complexity"
  sources := [
    { paper := BonetBuss1994,
      theorem := "Section 2, Lemma 3 and Theorem 4 (size-depth balancing tradeoff adapted from \
        Boolean formulas to communication protocol trees)",
      locator := "Author copy paper.pdf (2002-07-03, SHA-256 0be04568), §2 Lemma 3 p. 5, \
        Theorem 4 pp. 5–7" },
    { paper := Jukna2012,
      theorem := "Section 3.2, Lemma 3.5 (Balancing Protocols: c(f) ≤ 2 log_{3/2} L(f) for \
        arbitrary relations)",
      locator := "bool-V7.pdf (SHA-256 c8eef126), §3.2 Lemma 3.5 printed p. 83 (PDF p. 90); \
        §1.1 Lemma 1.3 printed p. 11 (PDF p. 18)" }
  ]
  theorems := [
    Cslib.Communication.Protocol.exists_balanced,
    Cslib.Communication.Protocol.ecomplexity_toNat_le_two_add_six_mul_log_minLeafCount
  ]
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-shard3 on 2026-12-11 \
    (not human review) against BonetBuss1994 author copy \
    (https://mathweb.ucsd.edu/~sbuss/ResearchWeb/fmlarestructure/paper.pdf, 2002-07-03, 9 pp., \
    SHA-256 0be04568, §2 Lemma 3 p. 5 & Theorem 4 pp. 5–7) and Jukna2012 bool-V7.pdf \
    (https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf, SHA-256 c8eef126, §3.2 Lemma 3.5 \
    printed p. 83 / PDF p. 90 [noting printed typo log_{2/3} for log_{3/2}] and §1.1 Lemma 1.3 \
    printed p. 11 / PDF p. 18). Checked exists_balanced, \
    ecomplexity_toNat_le_two_add_six_mul_log_minLeafCount, and ℕ∞-valued minLeafCount / \
    ecomplexity; paywalled IPL 1994 pagination of BonetBuss1994 and historical credits Spira1971 \
    and KushilevitzNisan1997 were not inspected."
  scope := "For arbitrary deterministic two-party communication protocols Protocol X Y Z on \
    arbitrary search relations R : X → Y → Z → Prop over A × B, proves simultaneous \
    (1 + ε)-leaf and O_ε(log L)-depth balancing (leafCount ≤ L ^ (1 + ε) and \
    depth ≤ K + 3 * K * Real.log L for every K ≥ 2 and real ε with 2 * (1 / K) ^ ε ≤ 1, \
    adapting Bonet–Buss's Boolean-formula restructuring technique to protocol trees) and \
    derives the converse bound CC(R, A, B) ≤ 2 + 6 * Real.log PL(R, A, B) under \
    minLeafCount R A B ≠ ⊤. Paywalled historical credits Spira1971 and KushilevitzNisan1997 \
    were not inspected locally."
