/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.MalBindAttacks

/-!
# Collected results: Hybrid KEM `MAL-BIND-K-PK` separations and cached-`pkPQ` consistency hazards
-/

register_result "hybrid-kem-malbind-kpk-separations" where
  title := "Key-bound MALSEED-BIND-K-PK and MAL-BIND-K-PK separations for hybrid PQ/T KEM combiners"
  topic := "cryptography"
  original := true
  sources := [
    { paper := ConnollyBarnesGrubbs2026,
      theorem := "Hybrid PQ/T combiner key-binding and expanded-key formats (background \
        specification)",
      locator := "Sections 5.1–5.6 (commit 7f5e2c605c22) and PR #130 Section 5.7 (commit \
        f66e61012992)" },
    { paper := NISTFIPS203,
      theorem := "Algorithm 18 (ML-KEM.Decaps_internal, background specification)",
      locator := "Section 6, Algorithm 18" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.KEM.HybridCombiner.SeededMLKEMConfig.toComponentKEM_correct,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.ugSharedSeed_not_malSeedBindKPKWin_of_injective,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.ugExpanded_not_expandedMalBindKPKWin_of_injective,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.qsfHybridKEM_not_expandedMalBindKPKWin_of_injective,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.advantage_prgDaggerGen_le,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.cgSharedSeed_splitSeedPRG_malBindKPK_break,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.ckSharedSeed_splitSeedPRG_malBindKPK_break,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.cgExpanded_sharedZ_malBindKPK_break,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.ckExpanded_sharedZ_malBindKPK_break,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.ugExpanded_mismatchedCachedPK_collision,
    Cslib.Crypto.Protocols.KEM.HybridCombiner.qsfHybridKEM_mismatchedCachedPK_collision
  ]
  review := .recorded
  scope := "Library-original formalization directly over MLKEMTransform.{DecapsKey,decapsWith}, \
    Frameworks.{ugDecapsExpanded,ugDecapsSharedSeed,cgDecapsExpanded,cgDecapsSharedSeed,\
    ckDecapsExpanded,ckDecapsSharedSeed}, Core.qsfHybridKEM, and PRG.Generator. Packages a seeded \
    (d, z) FO implicit-rejection adapter (SeededMLKEMConfig.toComponentKEM) with exact \
    DeriveKeyPairDistEq and ComponentKEM.Correct proofs, defines strictly key-bound \
    isMalSeedBindKPKWin (via decapsToEncaps) and isExpandedMalBindKPKWin (via sk.publicKey), and \
    establishes: (1) unconditional impossibility of winning either predicate on seeded/expanded UG \
    and expanded UK under an injective combiner; (2) a concrete finite-type 2-step hybrid \
    advantage bound for split-seed prgDaggerGen against unrestricted PMF-kernel adversaries \
    (without a running-time or admissibility certificate) alongside seeded CG/CK \
    MALSEED-BIND-K-PK breaks for every fmt/kdf; \
    (3) expanded CG/CK shared-z MAL-BIND-K-PK breaks on internally consistent 4-tuple \
    HybridSecretKeys (ekT = groupT.publicKey dkT for CG, expandDecapsKeyK-derived keys for CK); \
    and (4) expanded UG/UK unchecked cached-pkPQ consistency hazards showing genuinely distinct \
    sk₀ ≠ sk₁ colliding when sk₁.skPQ.pk = ek₁.pq, sk₁.pkPQ = ek₀.pq, and sk₁.publicKey ≠ ek₁ \
    (which do not satisfy isExpandedMalBindKPKWin). Inline NonVacuity examples exercise all \
    theorems on concrete finite instances."
