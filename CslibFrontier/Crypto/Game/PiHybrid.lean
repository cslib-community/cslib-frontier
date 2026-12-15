/-
Copyright (c) 2026 Abdulrahman Diaa, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Parallel `OracleComp.pi` Hybrid Steps and Uniform Game Averaging

Shared concrete-security helpers for multi-coordinate (`OracleComp.pi`) hybrid arguments and
uniform-key averaging of `Game.advantage`:

* `Cslib.Crypto.Game.piSlotDistinguisher`: single-slot distinguisher embedding a challenge draw at
  coordinate `j : Fin m` inside `Game.hybridFamily real ideal j.val`.
* `Cslib.Crypto.Game.advantage_pi_le_sum`: concrete `m`-slot parallel hybrid inequality bounding
  `Game.advantage` between `OracleComp.pi real >>= D` and `OracleComp.pi ideal >>= D` by the sum
  of single-slot advantages against `piSlotDistinguisher`.
* `Cslib.Crypto.Game.advantage_bind_uniformOfFintype_le_avg`: averaging bound for `Game.advantage`
  over `PMF.uniformOfFintype α`, specializing `Game.coe_advantage_bind_le_tsum` from
  `CslibFrontier/Crypto/Game/Mixture.lean`.
-/

public section

namespace Cslib.Crypto.Game

open Cslib Probability
open scoped BigOperators ENNReal NNReal

/-- Single-slot distinguisher for coordinate `j : Fin m`: samples the `j`-th hybrid tuple via
`Game.hybridFamily real ideal j.val`, replaces coordinate `j` with `x`, and runs `D`. -/
@[expose] def piSlotDistinguisher {m : ℕ} {α : Fin m → Type}
    (real ideal : (j : Fin m) → ProbComp (α j))
    (D : ((j : Fin m) → α j) → ProbComp Bool) (j : Fin m) (x : α j) : ProbComp Bool := do
  let xs ← OracleComp.pi (Game.hybridFamily real ideal j.val)
  D (Function.update xs j x)

/-- Feeding a coordinate program `p'` into `piSlotDistinguisher` evaluates identically to updating
slot `j` of `OracleComp.pi (Game.hybridFamily real ideal j.val)` to `p'` before running `D`. -/
private theorem eval_piSlotDistinguisher {m : ℕ} {α : Fin m → Type}
    (real ideal : (j : Fin m) → ProbComp (α j))
    (D : ((j : Fin m) → α j) → ProbComp Bool) (j : Fin m) (p' : ProbComp (α j)) :
    ProbComp.eval (p' >>= piSlotDistinguisher real ideal D j) =
      ProbComp.eval (OracleComp.pi
        (Function.update (Game.hybridFamily real ideal j.val) j p') >>= D) := by
  rw [ProbComp.eval_bind, ProbComp.eval_bind, ← ProbComp.eval_bind_pi_update_of]
  simp only [piSlotDistinguisher, pmf_norm]

/-- **Parallel `OracleComp.pi` hybrid inequality:** the distinguishing advantage between
`OracleComp.pi real >>= D` and `OracleComp.pi ideal >>= D` is at most the sum over `j : Fin m` of
the single-slot advantages against `piSlotDistinguisher real ideal D j`. -/
theorem advantage_pi_le_sum {m : ℕ} {α : Fin m → Type}
    (real ideal : (j : Fin m) → ProbComp (α j))
    (D : ((j : Fin m) → α j) → ProbComp Bool) :
    Game.advantage (ProbComp.eval (OracleComp.pi real >>= D))
        (ProbComp.eval (OracleComp.pi ideal >>= D)) ≤
      ∑ j : Fin m,
        Game.advantage
          (ProbComp.eval (real j >>= piSlotDistinguisher real ideal D j))
          (ProbComp.eval (ideal j >>= piSlotDistinguisher real ideal D j)) := by
  let games : ℕ → Game := fun k =>
    ProbComp.eval (OracleComp.pi (Game.hybridFamily real ideal k) >>= D)
  have h0 : games 0 = ProbComp.eval (OracleComp.pi real >>= D) := by
    simp only [games, Game.hybridFamily_zero]
  have hm : games m = ProbComp.eval (OracleComp.pi ideal >>= D) := by
    simp only [games, Game.hybridFamily_self]
  rw [← h0, ← hm]
  refine (Game.advantage_hybrid_le_sum games m).trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_piSlotDistinguisher, eval_piSlotDistinguisher,
    Game.update_hybridFamily_real real ideal j, Game.update_hybridFamily_ideal real ideal j]

/-- Averaging bound for `Game.advantage` over a uniform finite draw: the distinguishing advantage
between `(PMF.uniformOfFintype α).bind f` and `(PMF.uniformOfFintype α).bind g` is at most the
average of the pointwise advantages `Game.advantage (f a) (g a)` (specializing
`Game.coe_advantage_bind_le_tsum`). -/
theorem advantage_bind_uniformOfFintype_le_avg {α : Type*} [Fintype α] [Nonempty α]
    (f g : α → Game) :
    Game.advantage ((PMF.uniformOfFintype α).bind f) ((PMF.uniformOfFintype α).bind g) ≤
      (∑ a : α, Game.advantage (f a) (g a)) / Fintype.card α := by
  rw [← ENNReal.coe_le_coe]
  refine (Game.coe_advantage_bind_le_tsum (PMF.uniformOfFintype α) f g).trans_eq ?_
  rw [tsum_fintype, ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), div_eq_mul_inv,
    mul_comm]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [PMF.uniformOfFintype_apply]

end Cslib.Crypto.Game
