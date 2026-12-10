/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTellBootstrapping

/-!
# Collected results: unweighted-threshold finite-group depth–wire bootstrapping
-/

register_result "chen-tell-bootstrapping" where
  title := "Unweighted-threshold geometric depth–wire bootstrapping for 1-bit finite-group word \
    languages and TC0Wires vs. NC¹ separation"
  topic := "circuit complexity"
  sources := [
    { paper := ChenTell2019,
      theorem := "Unweighted-threshold, 1-bit finite-group specialization of Theorem 19, \
        Corollary 21, Theorem 2, and Corollary 3 (general finite monoids and weighted LTFs not \
        formalized)",
      locator := "ECCC TR18-199 (2018-11-24), Section 1.1.1, Theorem 2 & Corollary 3, p. 3; \
        Section 2.1, pp. 7–8; Section 4.1, Theorem 19 & Corollary 21, pp. 16–18" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.exists_depth_wire_tradeoff_groupWordLanguage,
    Cslib.Circuits.Boolean.exists_depth_wire_tradeoff_s5WordLanguage,
    Cslib.Circuits.Boolean.exists_depth_wire_tradeoff_s5WordLanguage_of_mem_TC0Wires,
    Cslib.Circuits.Boolean.TC0Wires_ssubset_NC_one_of_s5WordLanguage_wire_lower_bound
  ]
  corollaries := [
    Cslib.Circuits.Boolean.Threshold.exists_parity_depth_wire_tradeoff,
    Cslib.Circuits.Boolean.Threshold.totalFanIn_parityCircuit_le
  ]
  review := .recorded
  scope := "Unweighted-threshold, 1-bit finite-group specialization after [ChenTell2019] \
    (sharpening the self-reducibility amplification of [AllenderKoucky2010]). Does not formalize \
    [ChenTell2019]'s multi-bit functional word problem over general finite monoids (Theorem 19, \
    Corollary 21) or arbitrary-weight LTF circuits (Theorem 2, Corollary 3). Unconditional and \
    nonuniform over unweighted threshold gates plus negation (Threshold.signature, with \
    totalFanIn measuring wire count and depth counting all gates including negations): any group \
    G with an injective w-bit block encoding (w ≥ 1, forcing G finite) whose 1-bit \
    identity-product language groupWordLanguage enc has depth-d₀ circuits of O(m^k) wires \
    (k ≥ 2) admits, for every d ≥ 1, depth-(d*(d₀+2)+2) circuits with \
    O(d * n^(1 + 1/((k/(k-1))^d - 1))) wires (matching the exact unapproximated solution to \
    Chen–Tell's Section 2.1 tree recursion, sharper per level than e^(1/k)). Instantiating at \
    Equiv.Perm (Fin 5) with 15-bit encPermFive shows that if s5WordLanguage ∈ TC0Wires then \
    s5WordLanguage has depth-(a*d+a) unweighted threshold circuits of \
    O(d * n^(1 + 1/(β^d - 1))) wires; contrapositively, wire lower bounds > C * n^(1 + γ^(-D)) \
    on s5WordLanguage for all γ > 1 at infinitely many depths D (∃ᶠ D in atTop, matching \
    Corollary 3's depth quantifier) separate TC0Wires ⊂ NC 1. Instantiating at \
    Multiplicative (ZMod 2) (k = 2) gives an unconditional O(d * n^(1 + 1/(2^d - 1))) wire bound \
    for parity in depth ≤ 6*d + 3. Also not covered: BFE, W5-STCONN, growing monoids / BIMM / \
    MAJ in ACC⁰ (Theorem 6), AND in CC⁰ (Theorem 7), fixed-(d₀, k) polynomial lower-bound form, \
    or quantified derandomization / extractors / balanced codes (Theorems 4, 8, 10)."
