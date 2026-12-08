/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.InformationBounds

/-! # Collected results: Information-theoretic secret-sharing bounds and Csirmaz barrier -/

open Cslib.Crypto.Protocols.SecretSharing in
register_result "csirmaz-secret-sharing-lower-bound" where
  title := "Information-theoretic secret-sharing share-size bounds: Brickell–Davenport ideal \
    unit-share characterization, Csirmaz Ω(n / log n) lower bound, and universal Shannon ceiling"
  topic := "cryptography"
  sources := [
    { paper := CsirmazMatusPadro2024,
      theorem := "Section 1 polymatroidal secret-sharing framework, essential-participant bound \
        h(i) ≥ h(0), ideal scheme characterization (citing Brickell–Davenport 1991), and Csirmaz \
        bounds κ(Γ) ≤ n and κ(Γ) ≥ Ω(n / log n) (citing Csirmaz 1997)",
      locator := "arXiv:2103.04904v2 (SHA-256 df81820a), §1 p. 2" },
    { paper := Csirmaz1997, theorem := unverified, locator := unverified },
    { paper := BrickellDavenport1991, theorem := unverified, locator := unverified }
  ]
  theorems := [
    AccessScheme.entVec_isSecretSharingPolymatroid,
    brickell_davenport_ideal_unit_shares,
    csirmaz_shareRatio_lower_bound,
    AccessScheme.csirmaz_exists_large_share,
    csirmaz_shannon_upper_bound
  ]
  corollaries := [
    AccessScheme.entVec_mem_entropicRegion,
    AccessScheme.maxShare_le_max_log_card,
    secret_le_share_of_relevant,
    shareRatio_ge_one_of_relevant,
    pairSumVec_mem_subspaceRankCone,
    boVec_isSecretSharingPolymatroid,
    boVec_shareRatio_le
  ]
  scope := "Finite-alphabet perfect secret-sharing schemes (AccessScheme Secret Key (Fin n) Share) \
    bridged into Cslib.Probability.PMF.EntropicRegion (n + 1) and Shannon polymatroids \
    IsSecretSharingPolymatroid over Finset (Fin (n + 1)). Proves the Brickell–Davenport ideal \
    unit-share characterization (shareRatio = 1 implies h {i.castSucc} = h {secretIdx n} for all \
    relevant i), Csirmaz's explicit access structure csirmazAccess d on n = d + 2 ^ d participants \
    with shareRatio ≥ (2 ^ d - 1) / d (both for arbitrary Shannon polymatroids and concretely for \
    finite-alphabet AccessSchemes via Real.logb 2 (Fintype.card (Share i))), and Csirmaz's \
    universal Shannon ceiling shareRatio ≤ n realized by boVec 1 Γ for every nontrivial access \
    structure on Fin n. Non-Shannon Vámos lower bounds and the Beimel–Orlov 4-variable / Kinser₅ \
    ceiling are deferred to follow-up PRs under #12161."
