/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTellBootstrapping

/-!
# Collected results: Chen–Tell depth–wire bootstrapping
-/

register_result "chen-tell-bootstrapping" where
  title := "Chen–Tell: geometric depth–wire bootstrapping for finite-group word problems and \
    TC⁰ vs. NC¹ separation"
  topic := "circuit complexity"
  sources := [
    { paper := ChenTell2019,
      theorem := "Theorem 19, Corollary 21, Theorem 2, Corollary 3",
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
  review := .agentReviewed
  reviewNote := "Independent non-author agent primary-source check by up-srccheck-ct against ECCC \
    TR18-199 (2018-11-24, SHA-256 \
    98c6b40e94c0dc8c3d28780009ba06c712f09aaa9023258dbee7ce6917d60eaa); not human review."
  scope := "Unconditional and nonuniform (sharpening the self-reducibility amplification of \
    AllenderKoucky2010). Over unweighted threshold gates plus negation (Threshold.signature, with \
    totalFanIn measuring wire count and depth counting all gates including negations), any group \
    G with an injective w-bit block encoding (w ≥ 1, forcing G finite) whose 1-bit \
    identity-product language groupWordLanguage enc has depth-d₀ circuits of O(m^k) wires \
    (k ≥ 2) admits, for every d ≥ 1, depth-(d*(d₀+2)+2) circuits with \
    O(d * n^(1 + 1/((k/(k-1))^d - 1))) wires (matching the exact unapproximated solution to \
    Chen–Tell's Theorem 19 / Section 2.1 tree recursion, sharper per level than e^(1/k)). \
    Instantiating at Equiv.Perm (Fin 5) with 15-bit encPermFive shows that if \
    s5WordLanguage ∈ TC0Wires then s5WordLanguage has depth-(a*d+a) threshold circuits of \
    O(d * n^(1 + 1/(β^d - 1))) wires; contrapositively, wire lower bounds > C * n^(1 + γ^(-D)) \
    on s5WordLanguage for all γ > 1 and all sufficiently large depths D separate \
    TC0Wires ⊂ NC 1. Differences from Chen–Tell TR18-199: (1) Chen–Tell Corollary 3 assumes \
    infinitely many depths d (∃ᶠ d), whereas the Lean separation assumes all sufficiently large \
    depths D (∀ᶠ D in atTop, because the arithmetic-progression depths a*d+a are not padded to \
    every D); (2) Lean treats the 1-bit total identity-product language over groups rather than \
    the ⌈log₂|Σ|⌉-bit functional monoid problem over general finite monoids (Theorem 19, \
    Corollary 21); (3) Lean's wire bounds use unweighted Threshold.signature gates rather than \
    arbitrary-weight LTFs. Instantiating at Multiplicative (ZMod 2) (k = 2) gives an \
    unconditional O(d * n^(1 + 1/(2^d - 1))) wire bound for parity in depth ≤ 6*d + 3. Not \
    covered: BFE, W5-STCONN, growing monoids / BIMM / MAJ in ACC⁰ (Theorem 6), AND in CC⁰ \
    (Theorem 7), fixed-(d₀, k) polynomial lower-bound form, or quantified derandomization / \
    extractors / balanced codes (Theorems 4, 8, 10)."
