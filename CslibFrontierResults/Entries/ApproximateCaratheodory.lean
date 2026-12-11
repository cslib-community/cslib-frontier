/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Convex.ApproximateCaratheodory

/-!
# `ℓ_∞` approximate Carathéodory theorem
-/

register_result "approx-caratheodory-linf" where
  title := "ℓ_∞ approximate Carathéodory theorem with logarithmic ambient-dimension sparsity"
  topic := "combinatorics"
  sources := [
    { paper := Barman2015,
      theorem := "Theorem 3",
      locator := "arXiv:1406.2296v3, Section 3, p. 10" }
  ]
  theorems := [
    Cslib.Convex.approx_caratheodory_linf,
    Cslib.Convex.approx_caratheodory_linf_uniform
  ]
  review := .recorded
  scope := "For any finite index type ι, any set S ⊆ (ι → ℝ) in the unit ℓ_∞ ball (∀ y ∈ S, \
    ‖y‖ ≤ 1, not required to be finite), any x ∈ convexHull ℝ S, and any δ > 0, \
    approx_caratheodory_linf_uniform gives a k-tuple in S whose uniform average lies in \
    convexHull ℝ S within ℓ_∞ distance δ of x whenever k > 0 satisfies \
    2 * |ι| * exp (-(k * δ²) / 2) < 1, and approx_caratheodory_linf instantiates this at \
    k = ⌊2 * log (2 * max |ι| 1) / δ²⌋₊ + 1. Barman2015 (arXiv:1406.2296v3, Section 3, \
    Theorem 3, p. 10) literally states O(log n / ε²) with n = |X| rather than ambient dimension \
    d = |ι|, whereas its componentwise Hoeffding-plus-union-bound proof yields O(log d / ε²); \
    companion lower bounds Cslib.Convex.signCube_approx_caratheodory_lower_bound (refuting the \
    literal log |S| dependence on {-1, 1}^(2^m)) and \
    Cslib.Convex.walsh_approx_caratheodory_lower_bound (Ω(1 / δ²) via the Hadamard transform) \
    witness tightness of both parameters."
