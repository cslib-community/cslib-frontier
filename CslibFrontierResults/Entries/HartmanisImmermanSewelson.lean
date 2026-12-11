/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Padding.HartmanisImmermanSewelson

/-!
# Hartmanis–Immerman–Sewelson sparse equivalence (`E = NE ↔ SPARSE ∩ NP ⊆ P`)

Result registry entry for `HartmanisImmermanSewelson.lean`.
-/

register_result "his-sparse-np-e-ne" where
  title := "E = NE if and only if every sparse language in NP is in P"
  topic := "complexity classes"
  sources := [
    { paper := ArvindKoblerMundhenk1992,
      theorem := "Lemma 3.2",
      locator := "UIB Technical Report 92-01, §3, Lemma 3.2 \
        (HartmanisImmermanSewelson1985 paywalled/unverified)" }
  ]
  theorems := [
    Cslib.Complexity.E_eq_NE_iff_sparse_inter_NP_subset_P,
    Cslib.Complexity.sparse_inter_NP_subset_P_of_E_eq_NE_of_decoder
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-b against \
    Arvind–Köbler–Mundhenk UIB 92-01 (SHA-256 08ca8efc, §3 Lemma 3.2); \
    HartmanisImmermanSewelson1985 paywalled/unverified; not human review."
  scope := "Unrelativized sparse-set collapse on binary words after Hartmanis, Immerman, and \
    Sewelson [HartmanisImmermanSewelson1985] (paywalled, credited historically and omitted from \
    verified sources): E encBits = NE encBits iff every sparse language in NP encBits lies in \
    P encBits (E_eq_NE_iff_sparse_inter_NP_subset_P), together with its extension to arbitrary \
    encodings equipped with a total polynomial-time decoder \
    (sparse_inter_NP_subset_P_of_E_eq_NE_of_decoder). Combines the tally/unary equivalence from \
    Padding/TallyEquiv.lean with the conjunctive truth-table reduction of sparse sets to \
    Tally.fingerprints (Arvind–Köbler–Mundhenk UIB 92-01, §3, Lemma 3.2). Unrelativized only \
    (no oracle relativization)."
