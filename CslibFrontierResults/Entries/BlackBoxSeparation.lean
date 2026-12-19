/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Impossibilities.BlackBoxSeparation

/-!
# Collected results: RTV black-box separation engine and Simon's OWF-to-CRHF separation
-/

register_result "rtv-black-box-reduction-hierarchy" where
  title := "Reingold–Trevisan–Vadhan black-box reduction taxonomy, oracle-separation refutation \
    theorems, and adaptive heavy-query learner template"
  topic := "cryptography"
  sources := [
    { paper := ReingoldTrevisanVadhan2004, theorem := unverified, locator := unverified },
    { paper := ImpagliazzoRudich1989, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.BlackBoxSeparation.nonempty_semiBlackBox_of_fullyBlackBox,
    Cslib.Crypto.BlackBoxSeparation.nonempty_relativizing_of_semiBlackBox,
    Cslib.Crypto.BlackBoxSeparation.not_relativizingReduction_of_separating_oracle,
    Cslib.Crypto.BlackBoxSeparation.not_fullyBlackBoxReduction_of_separating_distribution,
    Cslib.Crypto.BlackBoxSeparation.not_asymptoticRelativizingReduction_of_separating_oracle,
    Cslib.Crypto.BlackBoxSeparation.not_asymptoticFullyBlackBoxReduction_of_separating_distribution
  ]
  corollaries := [
    Cslib.Crypto.BlackBoxSeparation.HeavyQuerySpec.adaptiveQueryLearner_expected_queries_le,
    Cslib.Crypto.BlackBoxSeparation.HeavyQuerySpec.adaptiveQueryLearner_markov_tail,
    Cslib.Crypto.BlackBoxSeparation.HeavyQuerySpec.adaptiveQueryLearner_truncation_loss_le,
    Cslib.Crypto.BlackBoxSeparation.HeavyQuerySpec.adaptiveQueryLearner_no_heavy_after_phase
  ]
  review := .recorded
  scope := "Unconditional abstract black-box separation engine over finite-oracle probability \
    experiments (Game := PMF Bool, advantages in ℝ≥0 via Game.advantage). Adversary class: \
    abstract resource-indexed or asymptotic admissible adversary families specified per primitive \
    via OraclePrimitive.Admissible and AsymptoticOraclePrimitive.Admissible. Randomness sampling: \
    games are Mathlib PMF Bool distributions, and oracle-distribution averaging (avg) samples an \
    oracle realization from μ : PMF Oracle before running the underlying game. Object proved: \
    inclusion hierarchy FullyBlackBoxReduction → SemiBlackBoxReduction → \
    RelativizingReduction (both concrete and asymptotic; forward inclusions only, without \
    strictness separations), master oracle-separation refutation \
    theorems for fixed oracles and oracle distributions (via linearity of expectation for \
    one-sided affine / polynomial-loss FBB reductions), and a reusable deterministic adaptive \
    heavy-query learner template (HeavyQuerySpec) achieving expected query complexity at most \
    totalBudget / δ, Markov truncation tails, and a round-halting no-heavy-query invariant. \
    Quantifiers and parameters: universally quantified over arbitrary oracle universes, \
    primitives, resource maps, and affine/polynomial advantage-loss bounds. Assumptions: \
    unconditional (standard Lean axioms only). Accepted deviations relative to RTV (TCC 2004): \
    security is abstracted over Game.advantage / Negligible without baking in a fixed Turing \
    machine runtime model, and weakly black-box / non-relativizing notions beyond the FBB / SBB / \
    relativizing hierarchy are outside this module."

register_result "simon-owf-not-to-crhf" where
  title := "Simon's oracle separation of collision-resistant hash functions from one-way functions \
    and random-oracle seminormal key-exchange RTV bridge"
  topic := "cryptography"
  sources := [
    { paper := Simon1998, theorem := unverified, locator := unverified },
    { paper := ReingoldTrevisanVadhan2004, theorem := unverified, locator := unverified },
    { paper := BarakMahmoody2009, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.BlackBoxSeparation.not_exists_fullyBlackBox_owf_to_crhf_asymptotic,
    Cslib.Crypto.BlackBoxSeparation.not_exists_relativizing_owf_to_crhf_asymptotic,
    Cslib.Crypto.BlackBoxSeparation.not_exists_semiBlackBox_owf_to_crhf_asymptotic,
    Cslib.Crypto.BlackBoxSeparation.not_exists_fullyBlackBox_owf_to_crhf,
    Cslib.Crypto.BlackBoxSeparation.not_exists_relativizing_owf_to_crhf
  ]
  corollaries := [
    Cslib.Crypto.BlackBoxSeparation.simon_coll_exact_prob,
    Cslib.Crypto.BlackBoxSeparation.simon_coll_breaks_crhf,
    Cslib.Crypto.BlackBoxSeparation.simon_coll_breaks_crhf_half,
    Cslib.Crypto.BlackBoxSeparation.simon_owf_exact_secure_against_coll,
    Cslib.Crypto.BlackBoxSeparation.simon_owf_secure_against_coll,
    Cslib.Crypto.BlackBoxSeparation.rom_owf_secure_of_simon,
    Cslib.Crypto.BlackBoxSeparation.not_exists_relativizing_owf_to_seminormal_ke_rom,
    Cslib.Crypto.BlackBoxSeparation.not_exists_fullyBlackBox_owf_to_seminormal_ke_rom,
    Cslib.Crypto.BlackBoxSeparation.constOWF_broken_succProbability_one,
    Cslib.Crypto.BlackBoxSeparation.modTwoCircuit_broken_half,
    Cslib.Crypto.BlackBoxSeparation.oracleModTwoCircuit_broken_half,
    Cslib.Crypto.BlackBoxSeparation.publicTranscriptROMKA_broken_zero_queries
  ]
  review := .recorded
  scope := "Unconditional oracle separation of 2:1-shrinking collision-resistant hash functions \
    from one-way functions relative to Simon's collision-finding oracle (f, Coll), plus an RTV \
    bridge ruling out relativizing and fully black-box reductions from a random-oracle OWF to \
    seminormal key agreement. Adversary class: arbitrary adaptive probabilistic oracle programs \
    ProbOracleComp (SimonSpec N M_out) bounded by query counts (q_f direct f-queries and q_C \
    Coll-queries on deterministic f-oracle circuits of depth ≤ d, or total simonWeight W, and \
    polynomially bounded weight families asymptotically); for the ROM key-exchange bridge, \
    q-query ROM adversaries and truncated Barak–Mahmoody eavesdroppers. Randomness sampling: \
    uniform random length-doubling functions f : Fin N → Fin (N * N) (and general f : Fin N → \
    Fin M_out for exact-preimage inversion), uniform challenge x* : Fin N, and Simon's Coll(C) \
    sampling uniform x and uniform x' from the fiber (C^f)⁻¹(C^f(x)). Object proved: (1) a \
    1-query Coll attacker breaks any shrinking circuit C^f : Fin D → Fin R with exact probability \
    1 - |image(C^f)| / D ≥ 1 - R / D (≥ 1/2 when 2R ≤ D); (2) relative to (f, Coll), any \
    (q_f, q_C, d)-bounded inverter succeeds with probability at most (q_f + 3·q_C·d + 1) / N for \
    exact-preimage inversion and (q_f + 3·q_C·d + 2) / N for length-doubling any-preimage \
    inversion; (3) no concrete or asymptotic relativizing, semi-black-box, or single-oracle \
    fully black-box reduction builds an unkeyed deterministic f-oracle 2:1-shrinking CRHF from \
    an OWF; (4) no relativizing or fully black-box reduction builds α-agreeing seminormal ROM \
    key agreement from a ROM OWF when loss(⌈48 q_honest² / ε²⌉, (mapBudget(...) + 2) / N) < \
    α - ε. Quantifiers and parameters: universally quantified over all N > 0, query budgets, \
    unkeyed deterministic f-oracle circuits C, and polynomial-query/affine-loss reductions. \
    Assumptions: unconditional (standard Lean axioms only). Accepted deviations relative to \
    Simon (EUROCRYPT 1998) and Barak–Mahmoody (CRYPTO 2009): (i) candidate CRHFs are modeled as \
    unkeyed deterministic f-oracle circuits (not keyed CRHF families {H_k^f} and not (f, Coll)-\
    oracle constructions); (ii) AsymptoticFullyBlackBoxReduction models linear/affine polynomial \
    advantage loss loss n * adv_P + err n (with polynomially bounded loss and negligible err), \
    and the asymptotic separation averages over the uniform oracle family f_n : Fin (2^n) → \
    Fin (2^n · 2^n) (ruling out single-oracle FBB reductions via linearity of expectation and \
    distribution-world relativizing/SBB reductions); (iii) any-preimage OWF security uses a \
    length-doubling random function f : Fin N → Fin (N * N) (avoiding O(1) random-function \
    collision multiplicity) while exact-preimage security holds for arbitrary codomain size \
    M_out; (iv) the ROM key-exchange bridge lives in the averaged uniform-ROM world Unit, uses \
    unbounded offline posterior sampling (alicePosteriorKeyProb), and inherits \
    BarakMahmoody.lean's seminormal intermediate-step restriction (tracked in #13735)."
