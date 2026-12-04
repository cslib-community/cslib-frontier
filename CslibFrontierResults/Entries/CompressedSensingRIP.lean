/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.CompressedSensing.RIP

/-!
# Collected results: Restricted Isometry Property and sparse recovery
-/

register_result "compressed-sensing-rip-l0-recovery" where
  title := "Exact `ℓ₀` sparse recovery under the Restricted Isometry Property"
  topic := "statistical learning"
  sources := [
    { paper := ShalevShwartzBenDavid2014, theorem := "Theorem 23.6",
      locator := "§23.3, p. 331" }
  ]
  theorems := [
    Cslib.MachineLearning.CompressedSensing.eq_of_isRIP_l0
  ]
  scope := "Finite-dimensional real vector spaces (`ι → ℝ`, `κ → ℝ` with \
    `[Fintype ι] [Fintype κ]`). Proves that `(ε, 2 * s)`-RIP with `ε < 1` forces uniqueness of \
    `s`-sparse preimages under `W *ᵥ ·`."
  review := .recorded

register_result "compressed-sensing-rip-disjoint-orthogonality" where
  title := "Near-orthogonality of disjoint sparse supports under RIP"
  topic := "statistical learning"
  sources := [
    { paper := ShalevShwartzBenDavid2014, theorem := "Lemma 23.10",
      locator := "§23.3.1, p. 333" }
  ]
  theorems := [
    Cslib.MachineLearning.CompressedSensing.abs_inner_le_of_isRIP_disjoint
  ]
  scope := "Finite-dimensional real vector spaces (`ι → ℝ`, `κ → ℝ` with \
    `[Fintype ι] [Fintype κ]`). Proves `|(W *ᵥ restrict I u) ⬝ᵥ (W *ᵥ restrict J v)| ≤ \
    ε * l2Norm (restrict I u) * l2Norm (restrict J v)` for disjoint supports `I, J` of size at \
    most `s` under `(ε, 2 * s)`-RIP."
  review := .recorded

register_result "compressed-sensing-rip-l1-stable-recovery" where
  title := "Stable `ℓ₁` sparse recovery in `ℓ₁` and `ℓ₂` under RIP"
  topic := "statistical learning"
  sources := [
    { paper := ShalevShwartzBenDavid2014, theorem := "Theorem 23.8",
      locator := "§23.3, p. 332" }
  ]
  theorems := [
    Cslib.MachineLearning.CompressedSensing.l2Norm_sub_le_of_isRIP_l1,
    Cslib.MachineLearning.CompressedSensing.l1Norm_sub_le_of_isRIP_l1
  ]
  scope := "Finite-dimensional real vector spaces (`ι → ℝ`, `κ → ℝ` with \
    `[Fintype ι] [Fintype κ]`). Proves both `l1Norm (x' - x) ≤ C(ε) * l1Norm (x - z)` and (for \
    `0 < s`) `l2Norm (x' - x) ≤ C(ε) * (l1Norm (x - z) / Real.sqrt s)` with \
    `C(ε) = 2 * (1 + (Real.sqrt 2 - 1) * ε) / (1 - (1 + Real.sqrt 2) * ε)` whenever \
    `0 ≤ ε < 1 / (1 + Real.sqrt 2)`, `W` is `(ε, 2 * s)`-RIP, `W *ᵥ x' = W *ᵥ x`, \
    `l1Norm x' ≤ l1Norm x`, and `supportCard z ≤ s` (strictly generalizing the best `s`-sparse \
    approximation `x_s ∈ argmin` in the source)."
  review := .recorded

register_result "compressed-sensing-rip-l1-exact-recovery" where
  title := "Exact `ℓ₁` sparse recovery (basis pursuit) under RIP"
  topic := "statistical learning"
  sources := [
    { paper := ShalevShwartzBenDavid2014, theorem := "Theorem 23.7",
      locator := "§23.3, p. 332" }
  ]
  theorems := [
    Cslib.MachineLearning.CompressedSensing.eq_of_isRIP_l1
  ]
  scope := "Finite-dimensional real vector spaces (`ι → ℝ`, `κ → ℝ` with \
    `[Fintype ι] [Fintype κ]`). Proves exact recovery `x' = x` of every `s`-sparse vector `x` \
    under `(ε, 2 * s)`-RIP with `ε < 1 / (1 + Real.sqrt 2)` whenever `W *ᵥ x' = W *ᵥ x` and \
    `l1Norm x' ≤ l1Norm x`."
  review := .recorded
