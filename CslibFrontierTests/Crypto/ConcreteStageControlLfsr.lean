/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Computational.PseudorandomGenerator.LFSR
import CslibFrontier.Crypto.Game.StageControl
import CslibFrontier.Crypto.Game.TwoStageControl
import CslibFrontier.Crypto.Negligible.Dyadic
import Mathlib.Tactic.NormNum

/-!
# Checked tests for `StageControl`, shared `StageControlBudget`, and LFSR finite-control attacks

Standalone private tests exercising:

1. Shared `StageControlBudget.IsPolynomial` and `StageControlWithin` alignment between
   `CslibFrontier.Crypto.Game.StageControl` and `CslibFrontier.Crypto.Game.TwoStageControl`.
2. Non-vacuity and monotonicity: `Game.not_withinControlTimeUpTo_zero_states`,
   `Game.exists_polyControlSchedule_of_isPPT`, and `Game.WithinControlTimeUpTo.mono`.
3. Non-trivial concrete-to-asymptotic recovery (`Game.indistinguishable_of_withinControlTimeUpTo`)
   across two syntactically distinct games (`xorLeftGame` vs. `xorRightGame`) under a
   budget-dependent description-size and step-proxy bound `ε n b`.
4. Exact LFSR distinguishing advantage (`1 / 2`) and concrete `Game.WithinControlTimeUpTo`
   refutation (`LFSR.not_indistinguishableWithin_wordGenerator`) on `[true, false, true]` with
   `n ↦ n + 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteStageControlLfsr

open Cslib Cslib.Crypto Cslib.Crypto.PRG Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

private def tapsConst (_ : ℕ) : List Bool := [true, false, true]

private def lenPlus1 (n : ℕ) : ℕ := n + 1

private theorem hlenPlus1_poly : PolynomiallyBounded lenPlus1 := by
  unfold lenPlus1
  exact PolynomiallyBounded.id.add (.const 1)

private theorem hg_tapsConst :
    ComputableInPolyTime (LFSR.wordGenerator tapsConst lenPlus1) encBits encBits := by
  have htaps : ComputableInPolyTime tapsConst encUnary encBits := by
    unfold tapsConst
    exact ComputableInPolyTime.const [true, false, true]
  have hlen : ComputableInPolyTime lenPlus1 encUnary encUnary := by
    unfold lenPlus1
    fun_prop
  exact LFSR.computableInPolyTime_wordGenerator htaps hlen

example :
    ¬ Game.WithinControlTimeUpTo encBool lenPlus1 0 ⟨1, 0, 10⟩
      (LFSR.rerunDistinguisher tapsConst lenPlus1) :=
  Game.not_withinControlTimeUpTo_zero_states

example :
    ∃ budget : ℕ → StageControlBudget,
      StageControlBudget.IsPolynomial budget ∧
      ∀ n, Game.WithinControlTimeUpTo encBool lenPlus1 n
        ⟨(budget n).tapes + 1, (budget n).states + 1, (budget n).steps + 1⟩
        (LFSR.rerunDistinguisher tapsConst lenPlus1) := by
  obtain ⟨budget, hpoly, hw⟩ := Game.exists_polyControlSchedule_of_isPPT
    (LFSR.isPPT_rerunDistinguisher hg_tapsConst) hlenPlus1_poly
  exact ⟨budget, hpoly, fun n => (hw n).mono ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩⟩

example (budget : ℕ → TwoStageControlBudget)
    (hpoly : TwoStageControlBudget.IsPolynomial budget) :
    StageControlBudget.IsPolynomial fun k => (budget k).choose :=
  hpoly.choose_poly

private noncomputable def xorLeftGame (A : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let x ← $ᵗ Bool
    let y ← $ᵗ Bool
    A n [x, y]

private noncomputable def xorRightGame (A : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let x ← $ᵗ Bool
    let y ← $ᵗ Bool
    A n [x, xor x y]

private theorem xorLeftGame_eq_xorRightGame (A : ℕ → List Bool → ProbComp Bool) (n : ℕ) :
    xorLeftGame A n = xorRightGame A n := by
  simp only [xorLeftGame, xorRightGame, ProbComp.eval_bind, ProbComp.eval_uniform]
  congr 1
  funext x
  ext r
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    tsum_bool]
  cases x <;> simp [add_comm]

example :
    Game.Indistinguishable xorLeftGame xorRightGame (IsPPT encBool) := by
  refine Game.indistinguishable_of_withinControlTimeUpTo hlenPlus1_poly
    (ε := fun n b => ((b.states * 3 ^ b.tapes + b.steps : ℕ) : ℝ≥0) / 2 ^ n)
    (fun n b A _ => by
      rw [xorLeftGame_eq_xorRightGame A n, Game.advantage_self]
      positivity)
    fun budget hpoly => ?_
  have hpb : PolynomiallyBounded fun n =>
      (budget n).states * 3 ^ (budget n).tapes + (budget n).steps := by
    rw [show (fun n => (budget n).states * 3 ^ (budget n).tapes + (budget n).steps) =
        (fun n => (budget 0).states * 3 ^ (budget 0).tapes + (budget n).steps) from
      funext fun n => by rw [hpoly.states_const n, hpoly.tapes_const n]]
    exact (PolynomiallyBounded.const _).add hpoly.steps_poly
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    hpb.negligible_div_two_pow

example :
    Game.advantage
      (ProbComp.eval
        (prgRealGame (LFSR.wordGenerator tapsConst lenPlus1)
          (LFSR.rerunDistinguisher tapsConst lenPlus1) 2))
      (ProbComp.eval
        (prgIdealGame lenPlus1 (LFSR.rerunDistinguisher tapsConst lenPlus1) 2)) = 1 / 2 :=
  LFSR.advantage_prg_rerunDistinguisher tapsConst (n := 2) (by decide)

example :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (prgRealGame (LFSR.wordGenerator tapsConst lenPlus1) A m))
        (fun A m => ProbComp.eval (prgIdealGame lenPlus1 A m))
        (Game.WithinControlTimeUpTo encBool lenPlus1)
        (fun n b => ((b.states * 3 ^ b.tapes + b.steps : ℕ) : ℝ≥0) / 2 ^ n) := by
  refine LFSR.not_indistinguishableWithin_wordGenerator hg_tapsConst
    fun tapes states T hT => ?_
  have hbound : PolynomiallyBounded (fun n => states * 3 ^ tapes + T n) :=
    (PolynomiallyBounded.const (states * 3 ^ tapes)).add hT
  have hneg :
      Filter.Tendsto (fun n => (((states * 3 ^ tapes + T n : ℕ) : ℝ≥0) / 2 ^ n : ℝ))
        Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_ofNat, zero_mul] using
      (negligible_iff_coe.mp hbound.negligible_div_two_pow 0)
  obtain ⟨n, hn⟩ := (hneg.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).exists
  refine ⟨n, Nat.lt_succ_self n, ?_⟩
  exact_mod_cast hn

end CslibFrontierTests.Crypto.ConcreteStageControlLfsr
