/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SizeDegree
import CslibFrontier.Logics.Propositional.Algebraic.SubsetSum
import Mathlib.Tactic.Linarith

/-!
# Tests: the size–degree tradeoff of polynomial calculus

The tradeoff applied to the unsatisfiable subset-sum system `x₁ + ⋯ + xₙ = n + 1` over `ℚ`: with
the degree lower bound `PC.not_refutableInDegree_subsetSumPoly` it gives an explicit size lower
bound for a thousand variables, where a refutation exists, and the bound `2 ^ Ω(n)` of
Corollary 5.4 of the ECCC preprint TR97-042 of Impagliazzo, Pudlák and Sgall for this system.
A client of the PCR instance: the squarefree encoding of a CNF formula of bounded
width satisfies the hypotheses, with twice as many variables.
-/

namespace CslibFrontierTests.ProofComplexity.PolynomialCalculusSizeDegree

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.Algebraic MvPolynomial Filter Asymptotics

/-! ### Subset sum -/

/-- The subset-sum system `x₁ + ⋯ + xₙ = n + 1` over `ℚ`, with the Boolean axioms. -/
private noncomputable abbrev tooLarge (n : ℕ) : List (MvPolynomial (Fin n) ℚ) :=
  [subsetSumPoly (fun _ => (1 : ℚ)) ((n : ℚ) + 1)] ++ boolAxioms (Fin n) ℚ

private theorem exists_refutation (n : ℕ) : ∃ ls, PC.IsProof (tooLarge n) ls ∧ 1 ∈ ls := by
  obtain ⟨ls, h, h1, -⟩ :=
    (PC.refutableInDegree_subsetSumPoly_iff (fun _ : Fin n => (1 : ℚ)) ((n : ℚ) + 1)).2
      fun x hx => by
      have : ∑ i : Fin n, 1 * bitVal ℚ (x i) ≤ n := by
        refine (Finset.sum_le_sum (g := fun _ => (1 : ℚ)) fun i _ => ?_).trans (by simp)
        cases x i <;> simp [bitVal]
      linarith
  exact ⟨ls, h, h1⟩

private theorem boolAxiom_mem (n : ℕ) (i : Fin n) : boolAxiom i ∈ tooLarge n :=
  List.mem_append_right _ (boolAxiom_mem_boolAxioms i)

private theorem totalDegree_le (n : ℕ) : ∀ f ∈ tooLarge n, f.totalDegree ≤ 2 := by
  intro f hf
  rcases List.mem_append.1 hf with hf | hf
  · rw [List.mem_singleton.1 hf]
    exact (totalDegree_subsetSumPoly_le _ _).trans one_le_two
  · obtain ⟨i, rfl⟩ := mem_boolAxioms.1 hf
    exact totalDegree_boolAxiom_le i

/-- Every refutation has degree above `⌈n/2⌉`, by the subset-sum degree lower bound. -/
private theorem le_of_refutableInDegree (n : ℕ) [NeZero n] (e : ℕ)
    (h : PC.RefutableInDegree (tooLarge n) e) : (n + 1) / 2 + 1 ≤ e :=
  Nat.succ_le_of_lt <| lt_of_not_ge fun he =>
    PC.not_refutableInDegree_subsetSumPoly (c := fun _ : Fin n => (1 : ℚ)) (fun _ => one_ne_zero)
      ((n : ℚ) + 1) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) (by simpa using he) h

/-- There is a refutation of `x₁ + ⋯ + x₁₀₀₀ = 1001`, and every refutation has size at least
`e ^ 61`. -/
example : (∃ ls, PC.IsProof (tooLarge 1000) ls ∧ 1 ∈ ls) ∧
    ∀ ls, PC.IsProof (tooLarge 1000) ls → 1 ∈ ls → Real.exp 61 ≤ PC.size ls := by
  refine ⟨exists_refutation _, fun ls h h1 => ?_⟩
  refine le_trans ?_ (h.exp_sq_div_le_size h1 (boolAxiom_mem _) (totalDegree_le _) (D := 501)
    (le_of_refutableInDegree 1000) (by norm_num))
  rw [Real.exp_le_exp, Fintype.card_fin]
  norm_num

/-- The logarithm of the size of any family of refutations is `Ω(n)`. -/
example (ls : ∀ n : ℕ, List (MvPolynomial (Fin (n + 1)) ℚ))
    (h : ∀ n, PC.IsProof (tooLarge (n + 1)) (ls n)) (h1 : ∀ n, 1 ∈ ls n) :
    (fun n : ℕ => (n : ℝ)) =O[atTop] fun n => Real.log (PC.size (ls n)) := by
  have hgap : Tendsto (fun n : ℕ => (n + 1 + 1) / 2 + 1 - 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun a ha => by omega⟩
  refine IsBigO.trans ?_ (PC.isBigO_sq_sub_div_card_log_size (σ := fun n => Fin (n + 1))
    (R := fun _ => ℚ) (d₀ := fun _ => 2) (D := fun n => (n + 1 + 1) / 2 + 1) h h1
    (fun n => boolAxiom_mem _) (fun n => totalDegree_le _)
    (fun n => le_of_refutableInDegree (n + 1)) hgap)
  refine IsBigO.of_bound 18 ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  obtain ⟨m, hm⟩ : ∃ m, (n + 1 + 1) / 2 = m := ⟨_, rfl⟩
  have hq : (n : ℝ) + 1 ≤ 2 * m := by exact_mod_cast (show n + 1 ≤ 2 * m by omega)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [hm, Real.norm_of_nonneg (Nat.cast_nonneg n), Real.norm_of_nonneg (by positivity),
    Fintype.card_fin]
  push_cast
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  have : ((n : ℝ) - 1) / 2 ≤ m + 1 - 2 := by linarith
  nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ ((n : ℝ) - 1) / 2) this]

/-! ### Polynomial calculus resolution -/

/-- A PCR refutation of a CNF formula of width at most `w` is a polynomial calculus refutation in
twice as many variables, so the tradeoff applies with `N = 2 n`. -/
example {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] (φ : CNF V) {w : ℕ}
    (hw : ∀ c ∈ φ, c.width ≤ w) {ls : List (MvPolynomial (Literal V) R)}
    (h : PC.IsProof (φ.toPCRPolys R) ls) (h1 : 1 ∈ ls) :
    PC.RefutableInDegree (φ.toPCRPolys R)
      (max w 2 + 2 * ⌊√(((2 * Fintype.card V : ℕ) : ℝ) * Real.log (PC.size ls))⌋₊ + 2) := by
  have hcard : Fintype.card (Literal V) = 2 * Fintype.card V := by
    rw [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]
  rw [← hcard]
  refine h.refutableInDegree_add_sqrt_log_size h1
    (fun l => φ.axioms_subset_toPCRPolys (PCR.boolAxiom_mem_axioms l)) fun f hf => ?_
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    exact (c.totalDegree_toPCRPoly_le.trans (hw c hc)).trans (le_max_left _ _)
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hf
    exact (PCR.totalDegree_complementAxiom_le v).trans (one_le_two.trans (le_max_right _ _))
  · obtain ⟨l, rfl⟩ := mem_boolAxioms.1 hf
    exact (totalDegree_boolAxiom_le l).trans (le_max_right _ _)

end CslibFrontierTests.ProofComplexity.PolynomialCalculusSizeDegree
