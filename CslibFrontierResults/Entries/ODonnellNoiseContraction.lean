/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.NoiseContraction

/-!
# Pointwise bounds, single-coordinate noise operators, and `L^p` contraction
-/

register_result "odonnell-noise-op-lp-contraction" where
  title := "The noise operator T_ρ is a contraction on L^p for p ≥ 1"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.33",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 63" }
  ]
  theorems := [Cslib.BitString.lpNorm_noiseOp_le]
  scope := "For every real function f on a finite cube, ρ ∈ [−1, 1], and p ≥ 1, \
    ‖T_ρ f‖_p ≤ ‖f‖_p. Derived as the constant-vector specialization of the multi-parameter \
    contraction bound (Exercise 2.35(d))."

register_result "odonnell-noise-op-abs-bound" where
  title := "Pointwise bound |T_ρ f| ≤ T_ρ |f| and its constant-sign equality case"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.34",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 63" }
  ]
  theorems := [
    Cslib.BitString.abs_noiseOp_le,
    Cslib.BitString.abs_noiseOp_eq_iff
  ]
  scope := "For every real function f on a finite cube and ρ ∈ [−1, 1], |T_ρ f(x)| ≤ T_ρ |f|(x) \
    pointwise (requiring |ρ| ≤ 1 so the noise weights are nonnegative). When −1 < ρ < 1, equality \
    at any point x holds if and only if f is everywhere nonnegative or everywhere nonpositive."

register_result "odonnell-coord-noise-op" where
  title := "Single-coordinate and multi-parameter noise operators"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.35",
      locator := "arXiv:2105.10386v1, §2.6, printed pp. 63–64" }
  ]
  theorems := [
    Cslib.BitString.coordNoiseOp_eq_coordExpect_add_coordLaplacian,
    Cslib.BitString.coordNoiseOp_eq_flip_average,
    Cslib.BitString.coordNoiseOp_comp,
    Cslib.BitString.coordNoiseOp_comm,
    Cslib.BitString.multiNoiseOp_const,
    Cslib.BitString.multiNoiseOp_update_one,
    Cslib.BitString.lpNorm_coordNoiseOp_le,
    Cslib.BitString.lpNorm_multiNoiseOp_le
  ]
  scope := "Defines T_ρ^i f = ρ f + (1 − ρ) E_i f = E_i f + ρ L_i f and proves: (a) the algebraic \
    flip-average formula (1+ρ)/2 · f(x) + (1−ρ)/2 · f(x^{⊕i}), which for ρ ∈ [−1, 1] is the \
    expectation over a ρ-correlated replacement of coordinate i; (b) semigroup law \
    T_{ρ₁}^i ∘ T_{ρ₂}^i = T_{ρ₁ ρ₂}^i and commutativity across coordinates (for all real \
    parameters); (c) multi-parameter composition ∏_i T_{ρ_i}^i over any finite coordinate type \
    (for all real parameters), specializing to T_ρ at constant ρ and to T_ρ^i at \
    update (fun _ => 1) i ρ; and (d) L^p contraction of the multi-parameter noise operator for \
    ρ_i ∈ [−1, 1] and p ≥ 1."
