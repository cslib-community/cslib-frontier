/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.CKConsistency

/-!
# Collected results: Explicit-rejection consistency-hop necessity in `CK`
-/

register_result "hybrid-kem-ck-consistency-hop" where
  title := "Explicit-rejection IND-CCA consistency-hop necessity and fixed-key oracle discrepancy \
    in the CK hybrid KEM combiner"
  topic := "cryptography"
  original := true
  sources := [
    { paper := ConnollyBarnesGrubbs2026,
      theorem := "CK expanded-key IND-CCA consistency hop and explicit-rejection error handling \
        (background specification)",
      locator := "Sections 5.6, 6.2.1, and PR #130 Sections 5.7 and 6.4.1 \
        (commits 7f5e2c605c22 and f66e61012992)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.KEM.HybridCombiner.ckDecapsExpanded_explicitReject_ne_substituted,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.ckDecapsExpanded_ne_substituted_of_pq_failure,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.eval_ckConsistencyIndCCA_eq_of_correct,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.advantage_ckConsistencyIndCCA_explicitReject,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.advantage_ckOracleDiscrepancy_eq_fixedKeyFailure
  ]
  corollaries := [
    Cslib.Crypto.Protocols.KEM.HybridCombiner.isQueryBounded_one_ckExplicitRejectDistinguisher,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.succProbability_pqExplicitReject_toComponentKEM_le
  ]
  review := .recorded
  scope := "Library-original consistency-hop analysis in \
    CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.CKConsistency directly over \
    Frameworks.ckDecapsExpanded, SharedSeed.ComponentKEM, and KEM.decapsFailExperiment, separating \
    two regimes of real vs. ss_PQ*-substituted CK decapsulation. (1) Keygen-averaged 1-query \
    explicit-rejection IND-CCA distinguisher: eval_ckConsistencyIndCCA_eq_of_correct \
    shows exact distributional equality for every deterministic adaptive oracle distinguisher \
    under exact kemPQ.Correct, whereas advantage_ckConsistencyIndCCA_explicitReject proves that \
    the 1-query distinguisher ckExplicitRejectDistinguisher (IsQueryBounded 1, receiving only \
    (ekPQ, ctPQ*) with zero ssPQ* access and zero injectivity on kdf ∘ fmt, querying ⟨ctPQ*, ctT⟩ \
    for ctT ≠ ctT* with kemTrad.decaps dkT ctT = some ssT and testing .isNone) achieves exact \
    distinguishing advantage equal to the keygen-averaged explicit-rejection probability \
    Experiment.succProbability (pqExplicitRejectExperiment kemPQ) (bounded above by \
    KEM.decapsFailExperiment via succProbability_pqExplicitReject_toComponentKEM_le), \
    alongside deterministic unconditional .isNone separation \
    (ckDecapsExpanded_explicitReject_ne_substituted). (2) Fixed-key, ssPQ*-aware \
    oracle-consistency discrepancy: advantage_ckOracleDiscrepancy_eq_fixedKeyFailure covers \
    wrong-key mismatches some ssWrong ≠ some ssPQ* at a fixed hybrid secret key sk (not an \
    IND-CCA adversary and not keygen-averaged δ_PQ), requiring Function.Injective in ssPQ on \
    kdf ∘ fmt. Inline section NonVacuity witnesses confirm 1 / 2 keygen-averaged IND-CCA \
    advantage under constant kdf, challenge-exclusion necessity (ctT = ctT* gives 0), and strict \
    necessity of injectivity for wrong-key mismatch (0 under constant kdf vs. 1 / 2 for explicit \
    rejection under the same constant kdf)."
