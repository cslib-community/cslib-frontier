/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierDilate
import CslibFrontier.Foundations.Analysis.Convex.RightDerivIntegral

/-!
# Recovering the value from threshold ranks

**[OpenAI2026HamiltonianPermanent, Equation (10.1)].** Let `L` be a spanning list in `E`,
`e = dim E`, and `r_s = r_E(L - s)` its threshold rank after lowering every bias by `s`. If the
rooted value approaches `s e` at high root bias and `λ(L)` at low root bias, then
`λ(L) = ∫_0^∞ r_s ds - ∫_{-∞}^0 (e - r_s) ds`, as the limit of the integrals over `[-T, T]`
(`Cslib.SubspaceExpr.SupplierValue.tendsto_recovery`). The right derivative of the convex rooted
value is `e - r_s`, and a convex function is the integral of its right derivative. The two
asymptotic hypotheses are the transport and entropy estimates proved in
[OpenAI2026HamiltonianPermanent, Section 10.1] for the exterior value.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 10.1
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Set Filter Topology Module

namespace Cslib.SubspaceExpr

universe u v

variable {K : Type*} [Field K]

namespace SupplierValue

variable {Y : Type*} [TopologicalSpace Y] {C : SiteCone Y} (V : SupplierValue.{u, v, _, _} K C)
variable {E : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {σ : Type v} [Fintype σ] (A : σ → Submodule K E) (lab : σ → Y × ℝ)

/-- **Recovering the value from threshold ranks** [OpenAI2026HamiltonianPermanent,
Equation (10.1)]. -/
theorem tendsto_recovery
    (hhi : Tendsto (fun s => V.rootVal A lab s - s * finrank K E) atTop (𝓝 0))
    (hlo : Tendsto (V.rootVal A lab) atBot (𝓝 (V.val A lab))) :
    Tendsto (fun T => (∫ s in (0 : ℝ)..T, V.rank A (lower lab s)) -
      ∫ s in (-T)..0, ((finrank K E : ℝ) - V.rank A (lower lab s))) atTop
        (𝓝 (V.val A lab)) := by
  have hlim := hhi.neg.add (hlo.comp tendsto_neg_atTop_atBot)
  rw [neg_zero, zero_add] at hlim
  refine hlim.congr fun T => ?_
  simp only [V.rank_lower, sub_sub_cancel, Function.comp_apply, neg_sub,
    (V.convexOn_rootVal A lab).integral_sub_rightDeriv]
  rw [mul_comm T]

end SupplierValue

end Cslib.SubspaceExpr
