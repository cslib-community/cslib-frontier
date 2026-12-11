/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.CollisionResistant
import CslibFrontier.Probability.PMF.Bind

/-!
# Shared test fixtures for `AnonymousToken` polytime and ROM bridge suites

Provides the shared collision-resistant identity word hash (`idHash`,
`computableInPolyTime_idHash`, and `collisionResistant_idHash`) consumed across
`CslibFrontierTests/Crypto/AnonymousToken*` regression modules.
-/

public section

namespace CslibFrontierTests.Crypto.AnonymousTokenTestSupport

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- Identity keyed word hash mapping every `(k, m)` to `m`, which is trivially
collision-resistant. -/
@[expose] def idHash (_ m : List Bool) : List Bool := m

/-- `idHash` is computable in polynomial time. -/
theorem computableInPolyTime_idHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => idHash p.1 p.2)
      (encProd encBits encBits) encBits :=
  ComputableInPolyTime.snd _ _

/-- `idHash` is collision-resistant (`m₁ ≠ m₂` contradicts `idHash k m₁ = idHash k m₂`). -/
theorem collisionResistant_idHash : CollisionResistant idHash := by
  refine CollisionResistantOn.of_negligible fun adv _ => ?_
  have hfalse : ∀ n k m₁ m₂, isCollision idHash (fun _ _ => true) n k m₁ m₂ = false := by
    intro n k m₁ m₂
    by_contra h
    rw [Bool.not_eq_false, isCollision_eq_true_iff] at h
    exact h.2.2.1 h.2.2.2
  have hzero : (fun n => Game.succProbability
      (ProbComp.eval (collisionGame idHash (fun _ _ => true) adv n))) = fun _ => 0 := by
    funext n
    simp only [Game.succProbability, collisionGame, hfalse, ProbComp.eval_bind, ProbComp.eval_pure]
    rw [Cslib.Probability.PMF.bind_apply_of_forall _ fun _ =>
      Cslib.Probability.PMF.bind_apply_of_forall _ fun _ => rfl]
    simp
  simpa only [hzero] using negligible_zero

end CslibFrontierTests.Crypto.AnonymousTokenTestSupport
