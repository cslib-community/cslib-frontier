/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.MarkovChain.Conductance

/-!
# Collected results: conductance and Cheeger's inequality for finite reversible Markov chains
-/

register_result "reversible-markov-cheeger-inequality" where
  title := "Lawler–Sokal / Sinclair–Jerrum Cheeger inequality and lazy mixing-time bound for \
    finite reversible Markov chains"
  topic := "probability"
  sources := [
    { paper := LevinPeres2017, theorem := "Theorem 13.10",
      locator := "2nd ed., Section 7.2 (7.5)/(7.7), p. 89; Section 12.2 Theorem 12.4 (12.10), \
        p. 163; Section 13.2.2 (13.6), pp. 183–185" }
  ]
  theorems := [
    Cslib.Probability.MarkovChain.IsReversible.spectralGap_le_two_mul_conductance,
    Cslib.Probability.MarkovChain.IsReversible.conductance_sq_div_two_le_spectralGap,
    Cslib.Probability.MarkovChain.IsReversible.one_sub_sqrt_one_sub_conductance_sq_le_spectralGap,
    Cslib.Probability.MarkovChain.IsReversible.mixingTime_lazy_le_of_conductance_pos
  ]
  corollaries := [
    Cslib.Probability.MarkovChain.IsReversible.exists_sweep_cut_le,
    Cslib.Probability.MarkovChain.IsReversible.conductance_sq_div_two_lt_spectralGap
  ]
  review := .agentReviewed
  reviewNote := "Independent agent reviewer-neon-6a8b-pr9597 completed the six-point source check \
    on PR #9597 at 760b428cc6 (2026-12-01), verifying Levin–Peres (2nd ed., markovmixing.pdf, \
    SHA-256 9ef39f9467d9647ff3f5e8747b9ce24b7a90d13be2f8156fbd827b95b661a772, also confirmed by \
    reviewer-gen7567-cheeger at d8ca21c795) Section 7.2 (7.5)/(7.7) p. 89, Section 12.2 Theorem \
    12.4 (12.10) p. 163, and Section 13.2.2 Theorem 13.10 (13.6) pp. 183–185 against edgeFlow, \
    conductance, dirichletForm, spectralGap, lazy, mixingTime, and all four registered theorems."
  scope := "Any finite discrete-time Markov chain P : MarkovChain S with a distribution π : PMF S \
    satisfying detailed balance P.IsReversible π. Drops irreducibility and strict positivity of π \
    by restricting the conductance infimum to cuts 0 < π(A) ≤ 1 / 2 and spectralGap to nonzero \
    L²(π) variance (both 0 when π.support.Subsingleton), strictly generalizing Levin–Peres \
    Theorem 13.10 and agreeing with it whenever π > 0 and Nontrivial S. Proves Φ_*² / 2 ≤ \
    1 - √(1 - Φ_*²) ≤ γ ≤ 2 Φ_* (strengthened quadratic bound as in the proof of Theorem 13.10, \
    p. 185, and Chung1997 Theorem 2.3; Levin–Peres attributes Theorem 13.10 to LawlerSokal1988 \
    and SinclairJerrum1989) together with explicit threshold sweep-cut rounding \
    (exists_sweep_cut_le) and the lazy mixing-time upper bound ⌈(4 / Φ_*²) ((1 / 2) log(1 / π_min) \
    + log(1 / (2 ε)))⌉₊ when 0 < Φ_* and 0 < π_min ≤ π(x)."
