/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.IdealCipher.PGV64

/-! # Collected results: BRS '02 64-scheme PGV ideal-cipher classification -/

register_result "pgv64-group1-compression-security" where
  title := "Group-1 PGV compression functions are collision and inversion resistant in the \
    ideal-cipher model"
  topic := "cryptography"
  sources := [
    { paper := BlackRogawayShrimpton2002,
      theorem := "Lemma 3.3, Lemma 6.3, and Section 2 fixed-target preimage discussion",
      locator := "Full version (May 31, 2002): Section 2 (p. 8), Section 3 Lemma 3.3 (p. 9), \
        Section 6 Lemma 6.3 (p. 12), and Figures 1–3 (pp. 3–5)" }
  ]
  theorems := [
    Cslib.IdealCipher.pgvGroup1_collision_le,
    Cslib.IdealCipher.pgvGroup1_preimage_le,
    Cslib.IdealCipher.pgvGroup1_inversion_le
  ]
  review := .recorded
  reviewNote := "Statements compared against the May 31, 2002 BRS full version by the author; \
    independent non-author verification pending."
  scope := "Over any finite additive commutative group B of exponent 2 (∀ x : B, x + x = 0). \
    Models randomized adaptive adversaries (ProbOracleComp) making at most Q forward and inverse \
    ideal-cipher queries (IsQueryBounded Q). Deviations from BlackRogawayShrimpton2002: (1) \
    pgvGroup1_collision_le bounds free-start collisions ((h, m) ≠ (h', m') ∧ f(h, m) = f(h', m')) \
    without BRS Definition 2.2's single-input f^E(h, m) = h₀ disjunct; (2) evaluation queries on \
    candidate outputs are charged explicitly on top of Q rather than inside q via BRS Section 2's \
    pre-evaluation convention, giving 2·C(Q + 2, 2)/|B| for collision and 2(Q + 1)/|B| for \
    fixed-target preimage and random-target inversion (Adv^inv); (3) proves compression-function \
    security (Lemma 3.3 and Lemma 6.3) and not the iterated Group-1 bounds Theorems 3.1 and 6.1 \
    for all 12 schemes (f₁–f₄ with keyArg = .h have no pgvMD theorems here; PGV64.Iterated covers \
    f₅–f₁₂ with quadratic bounds)."

register_result "pgv64-group2-fixed-iv-security" where
  title := "Group-2 PGV iterated hashes are collision and inversion resistant from a fixed initial \
    value in the ideal-cipher model"
  topic := "cryptography"
  sources := [
    { paper := BlackRogawayShrimpton2002,
      theorem := "Theorems 4.1 and 6.4",
      locator := "Full version (May 31, 2002): Section 4 Theorem 4.1 (p. 10), Section 6 Theorem \
        6.4 (p. 12), Definitions 2.1 and 2.3 (p. 7), and Figures 1–3 (pp. 3–5)" }
  ]
  theorems := [
    Cslib.IdealCipher.pgvMD_collision_le_of_keyArg,
    Cslib.IdealCipher.pgvMD_preimage_le_of_keyArg,
    Cslib.IdealCipher.pgvGroup2_fixedIV_collision_le,
    Cslib.IdealCipher.pgvGroup2_fixedIV_preimage_le,
    Cslib.IdealCipher.pgvGroup2_fixedIV_inversion_le
  ]
  review := .recorded
  reviewNote := "Statements compared against the May 31, 2002 BRS full version by the author; \
    independent non-author verification pending."
  scope := "Over any finite additive commutative group B (no exponent-2 assumption needed here), \
    for randomized adaptive adversaries (ProbOracleComp) making at most Q ideal-cipher queries and \
    outputting messages of at most L blocks under unpadded fixed-IV Merkle–Damgård iteration \
    pgvMD. Explicit evaluation queries are counted on top of Q: n = Q + 2L gives \
    (C(n, 2) + 2n(n + 1))/|B| for collision vs BRS's 3q(q + 1)/2^n, and n = Q + L gives \
    (C(n, 2) + n(2n + 3))/|B| for fixed-target preimage and random-target inversion vs BRS's \
    9(q + 3)^2/2^n. Model boundary: pgvMDPreimageGame and pgvMDInversionGame restrict outputs to \
    nonempty messages M ≠ [], whereas BRS Definition 2.3 permits the empty string ε with \
    H^E(ε) = h₀. The general keyArg ≠ .h parent theorems pgvMD_collision_le_of_keyArg and \
    pgvMD_preimage_le_of_keyArg cover all 16 decodable schemes with keyArg ≠ .h (the 8 group-2 \
    schemes plus the 8 group-1 schemes f₅–f₁₂), from which the pgvGroup2_fixedIV_* bounds follow."

register_result "pgv64-broken-and-freestart-attacks" where
  title := "All 44 broken PGV iterated hashes fall to 2-query collision attacks, and all 8 \
    group-2 compression functions have 2-query free-start collisions"
  topic := "cryptography"
  sources := [
    { paper := BlackRogawayShrimpton2002,
      theorem := "Section 1 classification attacks, Section 4 free-start attacks, and Appendix A",
      locator := "Full version (May 31, 2002): Section 1 (p. 2), Figures 1–2 (pp. 3–4), Section 4 \
        (p. 9), Figure 6 and Appendix A (p. 14)" }
  ]
  theorems := [
    Cslib.IdealCipher.pgvBroken_all44_attacked,
    Cslib.IdealCipher.pgvGroup2_freeStart_broken
  ]
  corollaries := [
    Cslib.IdealCipher.card_pgvBroken_families,
    Cslib.IdealCipher.mem_pgvBroken_iff
  ]
  review := .recorded
  reviewNote := "Statements compared against the May 31, 2002 BRS full version by the author; \
    independent non-author verification pending."
  scope := "Over any nontrivial ([Nontrivial B]) finite additive commutative group B (exponent 2 \
    ∀ x : B, x + x = 0 for pgvBroken_all44_attacked; arbitrary finite nontrivial AddCommGroup for \
    pgvGroup2_freeStart_broken). Each of the 44 schemes in pgvBroken (partitioned into 7 \
    structural families of sizes 8, 8, 8, 5, 5, 5, 5) has an explicit ProbOracleComp adversary \
    making at most 2 ideal-cipher queries that wins pgvMDCollisionGame for every block cap L ≥ 2 \
    with probability 1; each of the 8 group-2 compression functions has a 2-query inverse-query \
    adversary winning free-start collisionGame with probability 1. PreneelGovaertsVandewalle1993 \
    is referenced only as historical background."

register_result "pgv64-ideal-cipher-classification" where
  title := "Combined 12 + 8 + 44 ideal-cipher classification of the 64 PGV block-cipher hash \
    functions"
  topic := "cryptography"
  sources := [
    { paper := BlackRogawayShrimpton2002,
      theorem := "Figures 1–3, Lemma 3.3, Section 4 (Theorem 4.1), Section 6 (Lemma 6.3 and \
        Theorem 6.4), Figure 6, and Appendix A",
      locator := "Full version (May 31, 2002): Figures 1–3 (pp. 3–5), Section 3 Lemma 3.3 (p. 9), \
        Section 4 (pp. 9–10), Section 6 (p. 12), Figure 6 and Appendix A (p. 14)" }
  ]
  theorems := [
    Cslib.IdealCipher.pgv_brs_classification
  ]
  corollaries := [
    Cslib.IdealCipher.card_pgvScheme_eq_64,
    Cslib.IdealCipher.card_pgvGroup1_eq_12,
    Cslib.IdealCipher.card_pgvGroup2_eq_8,
    Cslib.IdealCipher.card_pgvBroken_eq_44,
    Cslib.IdealCipher.pgv_partition_complete
  ]
  review := .recorded
  reviewNote := "Combined classification entry checked against the May 31, 2002 BRS full version \
    by the author; independent non-author verification pending."
  scope := "Packages the 6-clause ideal-cipher classification over any nontrivial ([Nontrivial B]) \
    finite additive commutative group B of exponent 2: group-1 free-start compression collision \
    and inversion resistance (Lemma 3.3 without f^E(h,m)=h₀ and Lemma 6.3), group-2 2-query \
    free-start collision breaks, group-2 fixed-IV collision and nonempty-message (M ≠ []) \
    inversion bounds (Theorems 4.1 and 6.4 with explicit evaluation queries and quadratic \
    constants), and 2-query iterated-hash breaks for all 44 remaining schemes. Does not include \
    BRS Theorems 3.1 and 6.1 for iterated Group 1 or the collision and inversion lower bounds \
    (Section 5 Theorems 5.1 and 5.3; Section 6 Theorems 6.6–6.8)."
