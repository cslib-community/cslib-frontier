/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Probabilistic.ExpectReal
import CslibFrontier.Languages.Probabilistic.Oracle
import CslibFrontier.Probability.PMF.TwoBranch
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-! The shared PMF success rule applies directly to probabilistic-program clients, without a
graph-algorithm import or a second ProbComp-specific probability API. -/


namespace CslibFrontierTests.ProbCompEvent

open Cslib
open scoped ENNReal

/-- A uniform Boolean program succeeds with probability one half. -/
theorem coin_hit :
    (1 : ℝ≥0∞) / 2 ≤ (ProbComp.uniform Bool).eval.toOuterMeasure {true} := by
  rw [ProbComp.eval_uniform, PMF.toOuterMeasure_apply_singleton,
    Probability.PMF.uniformOfFintype_apply]
  norm_num

-- The first success skips the second draw; a fresh coin recovers after failure. The
-- continuation depends on the first result, and the shared bound gives at least `2 / 3`.
example : (2 : ℝ≥0∞) / 3 ≤ (do
    let a ← ProbComp.uniform Bool
    let b ← (if a then pure false else ProbComp.uniform Bool)
    pure (a || b)).eval.toOuterMeasure {true} := by
  have h := Probability.PMF.two_branch_hit_prob_ge (ProbComp.uniform Bool).eval
    (fun a => (if a then pure false else ProbComp.uniform Bool).eval) (fun a b => a || b)
    {true} {true} (s := 2) (by decide) coin_hit (by
      intro a _ ha b _
      change a = true at ha
      subst a
      simp) (by
      intro a _ ha
      have hfalse : a = false := by cases a <;> simp_all
      subst a
      change (1 : ℝ≥0∞) / 2 ≤ ((ProbComp.uniform Bool).eval.map id).toOuterMeasure {true}
      rw [PMF.map_id]
      exact coin_hit)
  simpa only [ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp,
    Function.comp_def, Nat.reduceAdd, Nat.cast_ofNat] using h

-- At `s = 1`, a certain first success is retained through any later program. The later
-- program need not succeed when given the unsupported first result `false`.
example (later : Bool → ProbComp Bool) :
    (1 : ℝ≥0∞) ≤ (do
      let a ← (pure true : ProbComp Bool)
      let b ← later a
      pure (a || b)).eval.toOuterMeasure {true} := by
  have h := Probability.PMF.two_branch_hit_prob_ge (PMF.pure true)
    (fun a => (later a).eval) (fun a b => a || b)
    {true} {true} (s := 1) (by decide) (by simp) (by
      intro a _ ha b _
      change a = true at ha
      subst a
      simp) (by
      intro a ha hmiss
      have ha' : a = true := (PMF.mem_support_pure_iff _ _).mp ha
      exact False.elim (hmiss ha'))
  have htwo : (2 : ℝ≥0∞) / 2 = 1 := ENNReal.div_self (by norm_num) (by norm_num)
  simpa only [show ((1 + 1 : ℕ) : ℝ≥0∞) = 2 by norm_num, htwo,
    ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp, Function.comp_def] using h

end CslibFrontierTests.ProbCompEvent

namespace CslibFrontierTests.ProbCompExpectReal

open Cslib

/-- A fair two-point draw gives scores `-3` and `1` after the continuation. -/
example :
    ProbComp.expectReal
      (do
        let i ← ProbComp.unifFin 1
        pure (i == 0))
      (fun b => if b then -3 else 1) = -1 := by
  rw [ProbComp.expectReal_bind]
  simp only [ProbComp.expectReal_pure]
  rw [ProbComp.expectReal_eq_tsum, tsum_fintype, Fin.sum_univ_two, ProbComp.eval_unifFin]
  norm_num [Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv]

/-- The selected coordinate can have a different type from the other coordinate. -/
example :
    let programs : (i : Fin 2) → ProbComp (Fin.cases Bool (fun _ => ℕ) i) :=
      Fin.cons (pure true) (fun _ => pure (7 : ℕ))
    ProbComp.expectReal (OracleComp.pi programs)
      (fun v => -((show ℕ from v (0 : Fin 1).succ) : ℝ)) = -7 := by
  intro programs
  exact (ProbComp.expectReal_pi_coord programs (0 : Fin 1).succ
    (fun n => -((show ℕ from n) : ℝ))).trans (ProbComp.expectReal_pure (7 : ℕ) _)

end CslibFrontierTests.ProbCompExpectReal
