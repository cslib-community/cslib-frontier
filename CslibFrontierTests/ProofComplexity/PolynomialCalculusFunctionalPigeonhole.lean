/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole
import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.Degree
import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.SizeDegree
import Mathlib.Data.ZMod.Basic

/-!
# Tests: polynomial calculus lower bounds for the algebraic functional pigeonhole principle

The degree lower bound `⌈n/2⌉ + 1` on concrete parameters, over a ring that is not a domain and
uniformly in the number of pigeons, and its boundaries: with one hole the bound is `2`, which the
refutation of `algFPHP 2 1` in `CslibFrontierTests.ProofComplexity.AlgebraicFunctionalPigeonhole`
attains, and without holes there is a refutation of degree `0`. The size lower bound for a thousand
holes, where a refutation exists, its linear exponent `n / 128`, and the bound `2 ^ Ω(n)` along a
family of refutations with `n ^ 3` pigeons, which exists from two holes on.
-/

namespace CslibFrontierTests.ProofComplexity.PolynomialCalculusFunctionalPigeonhole

open Cslib.Logic.PL Cslib.Logic.PL.Algebraic MvPolynomial Filter Asymptotics

/-! ### Degree -/

/-- Six pigeons in five holes: there is a refutation, and each has degree at least `4`. -/
example : (∃ d, PC.RefutableInDegree (algFPHP 6 5 ℚ) d) ∧
    ∀ d, PC.RefutableInDegree (algFPHP 6 5 ℚ) d → 4 ≤ d :=
  ⟨exists_pc_refutableInDegree_algFPHP_iff.2 (by norm_num),
    fun _ h => le_of_pc_refutableInDegree_algFPHP (by norm_num) h⟩

/-- The bound holds for any number of pigeons, over `ZMod 4`. -/
example (m d : ℕ) (h : PC.RefutableInDegree (algFPHP m 5 (ZMod 4)) d) : 4 ≤ d := by
  have : Fact (1 < 4) := ⟨by norm_num⟩
  exact le_of_pc_refutableInDegree_algFPHP (by norm_num) h

/-- With one hole every refutation has degree at least `2`. -/
example (d : ℕ) (h : PC.RefutableInDegree (algFPHP 2 1 ℚ) d) : 2 ≤ d :=
  le_of_pc_refutableInDegree_algFPHP le_rfl h

/-- Without holes a pigeon axiom is `1`, so the hypothesis `1 ≤ n` of the degree lower bound is
needed. -/
example : PC.RefutableInDegree (algFPHP 1 0 ℚ) 0 :=
  pc_refutableInDegree_algFPHP_zero one_pos ℚ

/-! ### Size -/

/-- A thousand holes: with `1001` pigeons there is a refutation, and with any number of pigeons
every refutation has size at least `e ^ 31`. -/
example : (∃ d, PC.RefutableInDegree (algFPHP 1001 1000 ℚ) d) ∧
    ∀ m ls, PC.IsProof (algFPHP m 1000 ℚ) ls → 1 ∈ ls → Real.exp 31 ≤ PC.size ls := by
  refine ⟨exists_pc_refutableInDegree_algFPHP_iff.2 (by norm_num), fun m ls h h1 => ?_⟩
  refine le_trans ?_ (exp_sq_div_le_size_of_isProof_algFPHP (by norm_num) h h1)
  rw [Real.exp_le_exp]
  norm_num

/-- The exponent is at least `n / 128` from four holes on. -/
example {m n : ℕ} {ls : List (MvPolynomial (Fin m × Fin n) ℚ)} (hn : 4 ≤ n)
    (h : PC.IsProof (algFPHP m n ℚ) ls) (h1 : 1 ∈ ls) : Real.exp (n / 128) ≤ PC.size ls := by
  refine le_trans (Real.exp_le_exp.2 ?_)
    (exp_sq_div_le_size_of_isProof_algFPHP (by omega) h h1)
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ (n : ℝ) / 2)
    (by linarith : (n : ℝ) / 2 ≤ (n : ℝ) - 2)]

/-- The bound `2 ^ Ω(n)` for `n ^ 3` pigeons and `n` holes: there is a family that refutes the
principle from two holes on, and its sizes satisfy `n = O(ln S)`. -/
example : ∃ ls : ∀ n : ℕ, List (MvPolynomial (Fin (n ^ 3) × Fin n) ℚ),
    (∀ᶠ n in atTop, PC.IsProof (algFPHP (n ^ 3) n ℚ) (ls n) ∧ 1 ∈ ls n) ∧
      (fun n : ℕ => (n : ℝ)) =O[atTop] fun n => Real.log (PC.size (ls n)) := by
  have hex (n : ℕ) : ∃ ls : List (MvPolynomial (Fin (n ^ 3) × Fin n) ℚ),
      2 ≤ n → PC.IsProof (algFPHP (n ^ 3) n ℚ) ls ∧ 1 ∈ ls := by
    by_cases hn : 2 ≤ n
    · have hlt : n < n ^ 3 := lt_self_pow₀ (by omega) (by norm_num)
      obtain ⟨_, ls, h, h1, _⟩ := exists_pc_refutableInDegree_algFPHP_iff (K := ℚ).2 hlt
      exact ⟨ls, fun _ => ⟨h, h1⟩⟩
    · exact ⟨[], fun h => absurd h hn⟩
  choose ls hls using hex
  have h := (eventually_ge_atTop 2).mono hls
  exact ⟨ls, h, isBigO_natCast_log_size_of_isProof_algFPHP (m := fun n => n ^ 3) (n := fun n => n)
    (R := fun _ => ℚ) (h.mono fun _ h => h.1) (h.mono fun _ h => h.2) tendsto_id⟩

end CslibFrontierTests.ProofComplexity.PolynomialCalculusFunctionalPigeonhole
