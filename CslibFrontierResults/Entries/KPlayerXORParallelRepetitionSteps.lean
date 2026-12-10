/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.KPlayerXOR.CommutingEmbedding
import CslibFrontier.Computability.PCP.KPlayerXOR.Gluing

/-!
# Collected results: Intermediate commuting-embedding and gluing steps for `k`-player XOR games
-/

register_result "kplayer-xor-commuting-embedding-step" where
  title := "Braverman–Minzer intermediate step: BLR-trick, absence of commuting embeddings, and \
    existence of free-group ordered contradictions for k-player XOR games"
  topic := "nonlocal games"
  sources := [
    { paper := BravermanMinzer2026, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.PCP.GeneralizedXORGame.powValue_le_powValue_blr,
    Cslib.PCP.GeneralizedXORGame.no_commutingEmbedding_blr_of_value_lt_one,
    Cslib.PCP.GeneralizedXORGame.exists_orderedContradiction_of_no_commutingEmbedding
  ]
  review := .recorded
  scope := "Intermediate step toward parallel repetition for k-player XOR games over prime fields \
    𝔽_p (BravermanMinzer2026), not yet the assembled parallel-repetition decay theorem. Formalizes \
    the k → 2k BLR-trick game transformation Φ ↦ Φ.blr, repetition monotonicity \
    Φ.powValue n ≤ Φ.blr.powValue n, the absence of complex commuting-operator embeddings for \
    Φ.blr whenever Φ.value < 1, and the passage from no commuting embedding to a finite-length \
    free-group OrderedContradiction via an induced monomial representation."

register_result "kplayer-xor-gluing-decay-step" where
  title := "Braverman–Minzer intermediate step: game gluing, tensorized Cauchy–Schwarz, and \
    exponential tensor-bias decay from ordered contradictions"
  topic := "nonlocal games"
  sources := [
    { paper := BravermanMinzer2026, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.PCP.GeneralizedXORGame.norm_tensorBias_sq_le_glue,
    Cslib.PCP.GeneralizedXORGame.exists_tensorBias_decay_of_orderedContradiction
  ]
  corollaries := [
    Cslib.PCP.GeneralizedXORGame.mem_support_glue_iff,
    Cslib.PCP.GeneralizedXORGame.norm_tensorBias_le_of_isEmpty
  ]
  review := .recorded
  scope := "Intermediate step toward parallel repetition for k-player XOR games over prime fields \
    𝔽_p (BravermanMinzer2026), not yet the assembled parallel-repetition decay theorem. Defines \
    the gluing operation Φ ↦ Φ.glue I on 2(k - |I|) players, proves the tensorized Cauchy–Schwarz \
    inequality ‖Φ.tensorBias a F‖ ^ 2 ≤ ‖(Φ.glue I).tensorBias a (glueStrat I F)‖, and proves via \
    well-founded induction on lexicographic reading sequences that every OrderedContradiction for \
    Φ on a nonempty player set yields ρ ∈ [0, 1) with ‖Φ.tensorBias a F‖ ≤ ρ ^ Fintype.card α \
    for every finite index set α, nonzero character vector a : α → ZMod p, and 1-bounded F."
