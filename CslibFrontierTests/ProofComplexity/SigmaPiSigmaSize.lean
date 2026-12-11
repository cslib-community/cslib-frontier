/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaRestriction
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaBitPigeonhole
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaSize
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Tests: the size of semantic `ΣΠΣ` refutations

The axioms `x = 0` and `x + 1 = 0` have a three-line semantic `ΣΠΣ` refutation with two distinct
product terms. Two product terms computing one function count once. The annihilator lemma applies
to any term of rank at least `1` on two variables with the identity on the affine functions, whose
rank `3` exceeds the cost `2` of one such term. Its second form applies to a term of rank at least
`3` on six variables, where the rank `7` exceeds `2 C(3, 1) = 6`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ProofComplexity.SigmaPiSigmaSize

open Finset Module Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.SemanticPC

/-- The product term `x`, on one variable. -/
private def x : PiSigma (Fin 1) := [⟨{0}, 0⟩]

/-- The lines `x`, `x + 1` and `1`; the empty product is the term `1`. -/
private def lines : Fin 3 → SigmaPiSigma (Fin 1) := ![[x], [x, []], [[]]]

private theorem eval_x (a : Fin 1 → Bool) : x.eval a = bitVal (ZMod 2) (a 0) := by
  simp [x, PiSigma.eval, AffineForm.eval]

private theorem eval_nil (a : Fin 1 → Bool) : PiSigma.eval ([] : PiSigma (Fin 1)) a = 1 := by
  simp [PiSigma.eval]

/-- A semantic refutation of the axioms `x` and `x + 1`. -/
example : IsSemanticRefutation
    ((fun g => {a | g a = 0}) '' {x.eval, x.eval + 1}) fun j => {a | (lines j).eval a = 0} := by
  have h₀ : (lines 0).eval = x.eval := funext fun a => by simp [lines, SigmaPiSigma.eval]
  have h₁ : (lines 1).eval = x.eval + 1 := funext fun a => by
    simp [lines, SigmaPiSigma.eval, eval_nil]
  have h₂ : (lines 2).eval = 1 := funext fun a => by simp [lines, SigmaPiSigma.eval, eval_nil]
  have hne : ∀ b : ZMod 2, b = 0 → b + 1 = 0 → False := by decide
  refine ⟨fun j => ?_, 2, Set.eq_empty_iff_forall_notMem.2 fun a ha => ?_⟩
  · fin_cases j
    · exact Or.inl ⟨_, Or.inl rfl, by simp only [Fin.zero_eta, h₀]⟩
    · exact Or.inl ⟨_, Or.inr rfl, by simp only [Fin.mk_one, h₁]⟩
    · refine Or.inr (Or.inr ⟨0, 1, by decide, by decide, fun a ha => ?_⟩)
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, h₀, h₁] at ha
      exact (hne _ ha.1 ha.2).elim
  · simp only [Set.mem_ofPred_eq, h₂, Pi.one_apply] at ha
    exact one_ne_zero ha

private theorem eval_x_ne_zero : x.eval ≠ 0 := fun h => by
  simpa [eval_x, bitVal] using congrFun h fun _ => true

/-- The refutation has two distinct product terms, `x` and `1`. -/
example : (productTerms lines).ncard = 2 := by
  have h1 : PiSigma.eval ([] : PiSigma (Fin 1)) ≠ 0 := fun h => by
    simpa [eval_nil] using congrFun h fun _ => true
  have hne : x.eval ≠ PiSigma.eval ([] : PiSigma (Fin 1)) := fun h => by
    simpa [eval_x, eval_nil, bitVal] using congrFun h fun _ => false
  have : productTerms lines = {x.eval, PiSigma.eval ([] : PiSigma (Fin 1))} := by
    ext g
    simp only [productTerms, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Fin.exists_fin_succ, lines, Matrix.cons_val_zero, Matrix.cons_val_succ, List.mem_cons,
      List.not_mem_nil, or_false, IsEmpty.exists_iff, exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro ⟨-, h | (h | h) | h⟩ <;> simp [← h]
    · rintro (rfl | rfl)
      · exact ⟨eval_x_ne_zero, Or.inl rfl⟩
      · exact ⟨h1, Or.inr (Or.inr rfl)⟩
  rw [this, Set.ncard_pair hne]

/-- The terms `x` and `x · x` compute one function, so they count once. -/
example : (productTerms fun _ : Fin 1 => [x, x ++ x]).ncard = 1 := by
  have hxx : PiSigma.eval (x ++ x) = x.eval := funext fun a => by
    have h : ∀ b : ZMod 2, b * b = b := by decide
    rw [PiSigma.eval, List.map_append, List.prod_append]
    exact h _
  have : productTerms (fun _ : Fin 1 => [x, x ++ x]) = {x.eval} := by
    ext g
    simp only [productTerms, Set.mem_ofPred_eq, Set.mem_singleton_iff, List.mem_cons,
      List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, hxx, or_self, exists_const]
    exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ eval_x_ne_zero, h.symm⟩⟩
  rw [this, Set.ncard_singleton]

/-- The annihilator lemma for a product term of rank at least `1` on two variables: the affine
functions have dimension `3`, and the term costs `2`, so some nonzero affine function annihilates
it. -/
example (T : PiSigma (Fin 2)) (hT : 1 ≤ T.rank) :
    ∃ f : lowDegree (ZMod 2) (Fin 2) 1, f ≠ 0 ∧ T.eval * (f : (Fin 2 → Bool) → ZMod 2) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrank : finrank (ZMod 2) (LinearMap.range
      (LinearMap.id : lowDegree (ZMod 2) (Fin 2) 1 →ₗ[ZMod 2] _)) = 3 := by
    rw [LinearMap.range_id, finrank_top]
    exact (finrank_lowDegree (K := ZMod 2) 1).trans (by decide)
  have hcost : #{U : Finset (Fin (Fintype.card (Fin 2) - 1)) | #U ≤ 1} = 2 := by decide
  obtain ⟨f, hf, hann⟩ := exists_annihilator_of_le_rank (r := 1) {T.eval}
    (fun g hg => ⟨T, (mem_singleton.1 hg).symm, hT⟩) le_rfl LinearMap.id
    (by rw [card_singleton, hcost, hrank]; decide)
  exact ⟨f, hf, hann _ (mem_singleton_self _)⟩

/-- The second form of the annihilator lemma: on six variables the affine functions have dimension
`7`, more than twice `C(6 - 3, 1)`. -/
example (T : PiSigma (Fin 6)) (hT : 3 ≤ T.rank) :
    ∃ f : lowDegree (ZMod 2) (Fin 6) 1, f ≠ 0 ∧ T.eval * (f : (Fin 6 → Bool) → ZMod 2) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrank : finrank (ZMod 2) (LinearMap.range
      (LinearMap.id : lowDegree (ZMod 2) (Fin 6) 1 →ₗ[ZMod 2] _)) = 7 := by
    rw [LinearMap.range_id, finrank_top]
    exact (finrank_lowDegree (K := ZMod 2) 1).trans (by decide)
  obtain ⟨f, hf, hann⟩ := exists_annihilator_of_two_mul_choose_lt (r := 3) (k := 1) (by decide)
    {T.eval} (fun g hg => ⟨T, (mem_singleton.1 hg).symm, hT⟩) le_rfl LinearMap.id
    (by rw [card_singleton, hrank]; decide)
  exact ⟨f, hf, hann _ (mem_singleton_self _)⟩

/-- At `ℓ = 28` and `m = 2 ^ 28 + 1`, the size bound is stronger than `2`. -/
example {len : ℕ} (π : Fin len → SigmaPiSigma (Fin (2 ^ 28 + 1) × Fin 28))
    (hπ : IsSemanticRefutation
      ((fun g => {x | g x = 0}) ''
        (evalCubeHom (Fin (2 ^ 28 + 1) × Fin 28) (ZMod 2) ''
          {p | p ∈ (CNF.bitPigeonhole (2 ^ 28 + 1) 28).toBoolPolys (ZMod 2)}))
      (fun j => {x | (π j).eval x = 0})) :
    2 < (productTerms π).ncard := by
  have h := exp_div_four_lt_ncard_productTerms_bitPigeonhole (m := 2 ^ 28 + 1) (ℓ := 28)
    (by norm_num) hπ
  set x : ℝ := ((2 ^ 28 / (192 * 28) : ℕ) : ℝ) ^ 2 / ((2 ^ 28 + 1 : ℕ) : ℝ)
  have hx : (9 : ℝ) < x := by norm_num
  have hexp : (10 : ℝ) < Real.exp x := by
    linarith [Real.add_one_le_exp x]
  have hdiv : (2 : ℝ) < Real.exp x / 4 := by
    have h10 : (10 : ℝ) / 4 < Real.exp x / 4 := by
      exact div_lt_div_of_pos_right hexp (by norm_num)
    linarith
  have hreal : (2 : ℝ) < (productTerms π).ncard := hdiv.trans h
  exact_mod_cast hreal

end CslibFrontierTests.ProofComplexity.SigmaPiSigmaSize
