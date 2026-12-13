/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Ops
public import CslibFrontier.Foundations.Order.TwoChains

/-!
# Evaluation of staircase sums

`stairExpr` combines pairs of subspace expressions by summing their intersections.
The evaluation identity `eval_stairExpr` computes this expression as `Cslib.Order.stair`
on the underlying subspaces, without assuming either sequence is a chain.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 9.3][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.SubspaceExpr

variable {K : Type*} {J : Type*} [Field K]

open PPExpr

/-- The staircase expression `∑_{a < n} F a ∩ g a`. -/
@[expose] def stairExpr (F g : ℕ → PPExpr K J Unit) : ℕ → PPExpr K J Unit
  | 0 => PPExpr.zero Unit
  | n + 1 => ((F 0).inf (g 0)).add (stairExpr (fun a => F (a + 1)) (fun a => g (a + 1)) n)

variable {M : Type*} [AddCommGroup M] [Module K M]

theorem eval_stairExpr (S : J → Submodule K M) :
    ∀ (F g : ℕ → PPExpr K J Unit) (n : ℕ),
      (stairExpr F g n).eval S = Cslib.Order.stair (fun a => (F a).eval S) (fun a => (g a).eval S) n
  | _, _, 0 => by simp [stairExpr, Cslib.Order.stair, eval_zero]
  | F, g, n + 1 => by
    rw [stairExpr, eval_add, eval_inf, eval_stairExpr S _ _ n, Cslib.Order.stair_succ]

end Cslib.SubspaceExpr
