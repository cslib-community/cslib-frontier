/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Crypto.Protocols.FRI.ProximityWitness
import CslibFrontier.Crypto.Protocols.LogUp.LassoAndBatch
import CslibFrontier.Crypto.Protocols.Plonk.PermutationArgument
import CslibFrontier.Crypto.Protocols.Plookup.FiatShamir
import CslibFrontierResults.Registry

/-!
# Collected results: FRI Proximity, PLONK Permutation, LogUp / Lasso, and Fiat–Shamir Plookup
-/

register_result "fri-folding-proximity-game-and-forged-degree" where
  title := "Single-step FRI folding proximity-gap soundness games and forged-degree \
    soundness-failure witnesses"
  topic := "cryptography"
  sources := [
    { paper := BenSassonCarmonIshaiKoppartySaraf2020,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.FRI.friFoldStepGame_advantage_pure_true_of_mem,
    Cslib.Crypto.Protocols.FRI.friFoldStepGame_advantage_le_unique,
    Cslib.Crypto.Protocols.FRI.friFoldWeightedStepGame_advantage_le_johnson,
    Cslib.Crypto.Protocols.FRI.not_foldWord_mem_reedSolomon_of_natDegree_eq_mul,
    Cslib.Crypto.Protocols.FRI.friFoldStepGameWith_forgedFoldWord_advantage_eq_one,
    Cslib.Crypto.Protocols.FRI.friFoldStepGame_forgedFoldWord_advantage_eq_inv_card
  ]
  review := .recorded
  scope := "Single-step Reed–Solomon FRI folding games (friFoldStepGame, friFoldStepGameWith, \
    friFoldWeightedStepGame) expressed in canonical Game.advantage (ℝ≥0) over any finite field F \
    with coset evaluation domain cosetPoint g ω (a * N), g ≠ 0, (a : F) ≠ 0, and primitive \
    (a * N)-th root of unity ω. Completeness gives exact Game.advantage = 0 for codewords; \
    unique-decoding soundness bridges toOuterMeasure_foldWord_reedSolomon_close_le_unique to give \
    Game.advantage ≤ (a - 1) * N / |F| for 2 * (e / a) + k ≤ N; Johnson-regime weighted agreement \
    bridges toOuterMeasure_foldWord_reedSolomon_weighted_agree_le_johnson_exact to give \
    Game.advantage ≤ (a - 1) * max(k, 2 * m + 1) * (m + 1/2)^7 / (3 * ρ^(3/2) * |F|). Also proves \
    the sharp minimal forged-degree barrier (no degree-(a * k) polynomial folds into RS(L', k) for \
    any z) and an explicit degree-(a * k + 1) forged word forgedFoldWord that achieves exact \
    Game.advantage = 1 under adversarial challenge z* and exact |F|⁻¹ under uniform challenge."

register_result "plonk-multi-column-permutation-argument" where
  title := "General m-column PLONK grand-product permutation argument: equivalence, completeness, \
    adaptive soundness, and soundness-failure witnesses"
  topic := "cryptography"
  sources := [
    { paper := GabizonWilliamsonCiobotaru2019,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.Plonk.permArg_copySat_iff_prod_eq,
    Cslib.Crypto.Protocols.Plonk.permArg_complete,
    Cslib.Crypto.Protocols.Plonk.permArg_complete_advantage_le,
    Cslib.Crypto.Protocols.Plonk.permArg_sound_advantage_le,
    Cslib.Crypto.Protocols.Plonk.permArg_forged_collidingShifts_advantage_eq_one,
    Cslib.Crypto.Protocols.Plonk.permArg_forged_zeroAcc_advantage_eq_one
  ]
  review := .recorded
  scope := "Standalone general m-column PLONK permutation argument over an arbitrary \
    multiplicative subgroup {1, ω, …, ω^(n-1)} and m pairwise-disjoint coset shifts k : Fin m → F \
    (DisjointCosetShifts). Proves copy-constraint satisfaction iff bivariate polynomial product \
    equality over any integral domain; grand-product accumulator completeness (exact whenever \
    denominators are nonzero, and Game.advantage ≤ m * n / |F| against PMF.pure true over \
    uniform (β, γ)); and adaptive soundness Game.advantage ≤ m * n / |F| against any prover \
    strategy ZStrat : F → F → (Fin n → F) choosing Z after seeing (β, γ). Also proves two \
    Game.advantage = 1 soundness-failure witnesses: colliding coset shifts (k i₁ = k i₂ for \
    i₁ ≠ i₂) and dropping the boundary check Z 0 = 1 (forged via Z ≡ 0). Information-theoretic \
    polynomial/vector check over subgroup evaluations without polynomial commitment compilation."

register_result "logup-batched-and-lasso-subtable-lookup" where
  title := "Multi-column Batched LogUp, Lasso subtable-decomposed sparse lookup, and \
    forged-multiplicity soundness-failure witnesses"
  topic := "cryptography"
  sources := [
    { paper := Habock2022,
      theorem := unverified,
      locator := unverified },
    { paper := SettyThalerWahby2023,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.LogUp.batchLogUp_complete_ratFunc,
    Cslib.Crypto.Protocols.LogUp.batchLogUp_sound_zmod,
    Cslib.Crypto.Protocols.LogUp.batchLogUpGame_sound_advantage_le,
    Cslib.Crypto.Protocols.LogUp.batchLogUpEvalGame_sound_advantage_le,
    Cslib.Crypto.Protocols.LogUp.lasso_sound_ratFunc_zmod,
    Cslib.Crypto.Protocols.LogUp.lassoLookupGame_complete_advantage_le,
    Cslib.Crypto.Protocols.LogUp.lassoLookupGame_sound_advantage_le,
    Cslib.Crypto.Protocols.LogUp.batchLogUp_forgedMult_wraparound_advantage_eq_one,
    Cslib.Crypto.Protocols.LogUp.batchLogUp_forgedOutOfTable_wraparound_advantage_eq_one,
    Cslib.Crypto.Protocols.LogUp.batchLogUp_forgedMult_dupTable_advantage_eq_one,
    Cslib.Crypto.Protocols.LogUp.batchLogUp_dupTable_forgedMult_guardSafe_advantage_eq_one
  ]
  review := .recorded
  scope := "Information-theoretic rational-function and random-challenge (ZMod q, prime q) games \
    built directly over CslibFrontier.Crypto.Protocols.LogUp. Multi-column Batched LogUp handles \
    M witness columns against one duplicate-free table t under characteristic guards \
    (∑ i, (f i).length) < q and ∀ j, m j < q, with Game.advantage ≤ (|S| - 1) / q (pole-avoiding) \
    and ≤ (2 * |S| - 1) / q (direct evaluation). Lasso subtable-decomposed lookup (LassoTableSpec) \
    reduces virtual table membership in T : Fin N → ZMod q via a combining function g to c \
    duplicate-free subtable LogUp checks under L < q and mults k j < q, with Game.advantage ≤ \
    (max_k |S_k| - 1) / q. Includes Game.advantage = 1 forged-multiplicity witnesses for \
    characteristic wraparound (+ q and q copies of an out-of-table value) and non-Nodup duplicate \
    tables. Does not formalize Spark/Surge sparse polynomial commitments."

register_result "plookup-kzg-fiat-shamir-rom" where
  title := "Fiat–Shamir ROM compilation of KZG-Plookup: completeness, Q-query algebraic ROM \
    soundness, and weak Fiat–Shamir attack"
  topic := "cryptography"
  sources := [
    { paper := GabizonWilliamson2020,
      theorem := unverified,
      locator := unverified },
    { paper := KateZaveruchaGoldberg2010,
      theorem := unverified,
      locator := unverified },
    { paper := FiatShamir1986,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.Plookup.fsPlookupKZG_complete_rom_of_cache,
    Cslib.Crypto.Protocols.Plookup.fsPlookupKZG_complete_rom_advantage_le,
    Cslib.Crypto.Protocols.Plookup.fsPlookupAlgHandler_strip_eq_memoize,
    Cslib.Crypto.Protocols.Plookup.exists_kzgCommit_collision_of_hasProofCommitCollision,
    Cslib.Crypto.Protocols.Plookup.fsPlookupKZGEscapeGame_advantage_le,
    Cslib.Crypto.Protocols.Plookup.fsPlookupKZGCheatGame_advantage_le,
    Cslib.Crypto.Protocols.Plookup.weakFSPlookupKZG_forge_advantage_eq_one
  ]
  review := .recorded
  scope := "Non-interactive domain-separated sequential random-oracle compilation of KZG-Plookup \
    over any PairingGroupFamily P with prime order q = P.G₀.order desc, primitive (d + 2)-th root \
    of unity ω, and SRS bound tSrs. Proves zero-error completeness on denominator-valid cached \
    (β, γ) and statistical empty-cache completeness ≤ (2 * (d + 1) + 1) / q for 2 * d + 2 ≤ tSrs. \
    Soundness is proved in the algebraic / known-polynomial Q-query ROM model (prover outputs and \
    queries carry explicit polynomials while fsPlookupAlgHandler keys lookups strictly on KZG \
    commitments, proven distribution-identical to raw commitment-keyed memoize via \
    fsPlookupAlgHandler_strip_eq_memoize): escape Game.advantage ≤ \
    (Q + 3) * max (4 * d + 4) (3 * tSrs + 1) / q for d + 1 ≤ tSrs, and cheating advantage splits \
    into this bound plus trapdoor-extraction or commitment-collision probability. Also proves an \
    explicit 3-query weak Fiat–Shamir attack (omitting prover commitments from the RO hash) with \
    exact Game.advantage = 1. Does not derive the algebraic polynomial representation from a \
    generic black-box group adversary without the AGM."
