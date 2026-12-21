/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.OnlineLearning.SequentialShattering

/-!
# Collected results: Rakhlin–Sridharan–Tewari sequential Sauer–Shelah tree-covering bound
-/

register_result "rakhlin-sridharan-tewari-sequential-sauer-shelah" where
  title :=
    "Sequential Sauer–Shelah zero-covering bound in terms of scale-1 sequential fat-shattering"
  topic := "online learning"
  sources := [
    { paper := RakhlinSridharanTewari2015,
      theorem := "Theorem 5",
      locator := "§6, p. 122" }
  ]
  theorems := [
    Cslib.MachineLearning.OnlineLearning.exists_seqTree_cover_of_seqFatDim_le,
    Cslib.MachineLearning.OnlineLearning.exists_seqTree_cover_le_exp_pow,
    Cslib.MachineLearning.OnlineLearning.seqCoverSum_eq_add_one_pow_of_le,
    Cslib.MachineLearning.OnlineLearning.exists_bool_seqTree_cover_of_littlestoneDim_le,
    Cslib.MachineLearning.OnlineLearning.exists_bool_seqTree_cover_le_exp_pow
  ]
  scope := "Arbitrary domain α, discrete {0, …, K}-valued class H : Set (α → Fin (K + 1)) with \
    scale-1 sequential fat-shattering dimension seqFatDim (finClassToReal H) 1 ≤ d (generalizing \
    fat₁(F, Z) = d to an upper bound; SeqFatShatters uses Definition 7 margin γ / 2), and any \
    depth-n complete binary instance tree x : SeqTree α n. Constructs a finite exact sequential \
    cover V : Finset (SeqTree (Fin (K + 1)) n) with V.card ≤ ∑_{i ≤ d} C(n, i) K^i for all \
    n, d ≥ 0 (per-tree form bounding N(0, F, n) = sup_z N(0, F, z)), giving \
    (V.card : ℝ) ≤ (e K n / d)^d for d ≤ n and 1 ≤ K, collapsing to (K + 1)^n for n ≤ d \
    (seqCoverSum_eq_add_one_pow_of_le), and specializing at K = 1 via \
    seqFatDim_bool_one_eq_littlestoneDim to Boolean classes with littlestoneDim H ≤ d."
