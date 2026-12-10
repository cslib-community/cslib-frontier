/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.WPluck
import Mathlib.Tactic.NormNum

/-!
# Tests for `RealWPluck.WPluck`

Concrete non-vacuous checks for `exists_wpluck_trace` and `lemma2_wpluck` on a width-`1` weighted
family on `Fin 2`.
-/

public section

namespace CslibFrontierTests.RealWPluckWPluck

open Cslib.Circuits.Monotone.RealWPluck Cslib.Combinatorics.BernoulliSubset

/-- `exists_wpluck_trace` and `lemma2_wpluck` produce a bounded-step trace (`steps ≤ 2`) into a
`2`-unspread family with zero downward error and the factored `Ber(1/2)` upward-error bound. -/
example :
    let F : WeightedFamily (Fin 2) :=
      { dom := {∅, {0}, {1}}
        empty_mem := by simp
        weight := fun T => if T = ∅ then 0 else 1 }
    ∃ tr : WPluckTrace 1 (2 : ℝ) F,
      tr.steps ≤ 2 ∧
      (∀ x : Finset (Fin 2), F.eval x ≤ (tr.seq ⟨tr.steps, Nat.lt_succ_self _⟩).eval x) ∧
      bernProb Finset.univ (1 / 2 : ℝ)
          (fun Y => F.eval Y < (tr.seq ⟨tr.steps, Nat.lt_succ_self _⟩).eval Y) ≤
        ∑ j : Fin tr.steps,
          (1 / 2 : ℝ) ^ (tr.core j).card *
            bernProb Finset.univ (1 / 2 : ℝ) (fun Y => ∀ A ∈ tr.link j, ¬ A ⊆ Y) := by
  intro F
  have hwidth : ∀ T ∈ F.dom, T.card ≤ 1 := by
    intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hT'
    · simp
    · rcases Finset.mem_insert.mp hT' with rfl | hT''
      · simp
      · rw [Finset.mem_singleton.mp hT'']; simp
  obtain ⟨tr, hmono, hprob⟩ := lemma2_wpluck (by norm_num : (0 : ℝ) < 2) F hwidth
  have hpot : familyPotential F.dom = 2 := by decide
  exact ⟨tr, tr.steps_le.trans_eq hpot, hmono, hprob (1 / 2) (by norm_num) (by norm_num)⟩

end CslibFrontierTests.RealWPluckWPluck
