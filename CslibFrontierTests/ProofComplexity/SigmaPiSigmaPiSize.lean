/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaPiSize
import Mathlib.Algebra.Field.ZMod

/-!
# Tests: the size of semantic `ΣΠΣΠ[w]` refutations

On one part of two variables, the product of the two variables is a top product term in the
`n`-division ideal, so it is not counted, while it is a non-zero function on the cube. A semantic
refutation on the whole cube restricts to the points of the division, so Theorem 4.5 applies to the
refutations of the report, which work on the whole cube. Corollary 4.6 gives the report's form
`S(π) ≥ rank (R_k) / (2 C(n, k) exp (-(r / 4) (k / (2 n))^w))`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ProofComplexity.SigmaPiSigmaPiSize

open Module Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC Cslib.Logic.PL.SemanticPC

/-- The variable at `p`, on the cube of one part of two variables. -/
private def v (p : Fin 1 × Fin 2) (x : Fin 1 × Fin 2 → Bool) : ZMod 2 :=
  bitVal (ZMod 2) (x p)

/-- A line with two top product terms: the product of the two variables, and the first variable. -/
private def lines : Fin 1 → SigmaPiSigmaPi (Fin 1 × Fin 2) :=
  ![[[v (0, 0), v (0, 1)], [v (0, 0)]]]

/-- The product of the two variables of the part lies in the `n`-division ideal. -/
private theorem eval_pair_mem :
    PiSigmaPi.eval [v (0, 0), v (0, 1)] ∈ nDivisionIdeal (Fin 1) (Fin 2) := by
  rw [mem_nDivisionIdeal_iff]
  intro x hx
  have h := hx 0 0 1
  simp only [PiSigmaPi.eval, List.prod_cons, List.prod_nil, mul_one, Pi.mul_apply, v]
  cases h0 : x (0, 0) <;> cases h1 : x (0, 1) <;> simp_all

/-- The first variable does not lie in the `n`-division ideal: it is `1` at the point where only
it is true. -/
private theorem eval_single_notMem :
    PiSigmaPi.eval [v (0, 0)] ∉ nDivisionIdeal (Fin 1) (Fin 2) := by
  rw [mem_nDivisionIdeal_iff]
  intro h
  have hx : (fun p => decide (p = ((0, 0) : Fin 1 × Fin 2))) ∈ nDivisionPoints (Fin 1) (Fin 2) := by
    intro i t t' ht ht'
    simp only [decide_eq_true_eq, Prod.mk.injEq] at ht ht'
    rw [ht.2, ht'.2]
  have := h _ hx
  simp [PiSigmaPi.eval, v] at this

/-- Modulo the `n`-division ideal, the line has one class of top product terms: the product of the
two variables is `0` there. -/
example : (topProductClasses (nDivisionIdeal (Fin 1) (Fin 2)) lines).ncard = 1 := by
  have : topProductClasses (nDivisionIdeal (Fin 1) (Fin 2)) lines =
      {Ideal.Quotient.mk _ (PiSigmaPi.eval [v (0, 0)])} := by
    ext c
    simp only [topProductClasses, lines, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Fin.exists_fin_one, Matrix.cons_val_fin_one, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro ⟨hc, h | h⟩
      · exact (hc (h ▸ Ideal.Quotient.eq_zero_iff_mem.2 eval_pair_mem)).elim
      · exact h.symm
    · rintro rfl
      exact ⟨fun h => eval_single_notMem (Ideal.Quotient.eq_zero_iff_mem.1 h), Or.inr rfl⟩
  rw [this, Set.ncard_singleton]

/-- **Theorem 4.5 for refutations on the whole cube**, the form of the report: a semantic
refutation of `F` on the cube restricts to the points of the division. -/
example {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {F : Set ((ι × κ → Bool) → ZMod 2)} {d₀ w k r B t : ℕ}
    (hF : ∀ g ∈ F, ∃ g' ∈ lowDegree (ZMod 2) (ι × κ) d₀, g' - g ∈ nDivisionIdeal ι κ)
    (hwk : 2 * w ≤ k) (hkn : 3 * k ≤ Fintype.card ι) (hκ : 0 < Fintype.card κ)
    (hB : 3 * (k + max d₀ (r * w)) ≤ B) {R : lowDegree (ZMod 2) (ι × κ) B →ₗ[ZMod 2] W}
    (hR : IsPseudoReduction (nDivisionIdeal ι κ) F R) {π : Fin t → SigmaPiSigmaPi (ι × κ)}
    (hw : ∀ j, ∀ T ∈ π j, ∀ p ∈ T, p ∈ lowDegree (ZMod 2) (ι × κ) w)
    (hπ : IsSemanticRefutation ((fun g => {x | g x = 0}) '' F) fun j => {x | (π j).eval x = 0}) :
    (finrank (ZMod 2) (LinearMap.range
        (R ∘ₗ Submodule.inclusion (lowDegree_mono (show k ≤ B by omega)))) : ℝ) ≤
      2 * (Fintype.card ι).choose k * Fintype.card κ ^ k *
        Real.exp (-(r / 4 * (k / (2 * (Fintype.card ι * Fintype.card κ))) ^ w)) *
        (topProductClasses (nDivisionIdeal ι κ) π).ncard := by
  have h := hπ.preimage (Subtype.val : nDivisionPoints ι κ → ι × κ → Bool)
  rw [Set.image_image] at h
  exact finrank_range_le_exp_mul_ncard_topProductClasses hF hwk hkn hκ hB hR hw h

/-- **Corollary 4.6** in the form of the report: the size is at least the rank divided by
`2 C(n, k) exp (-(r / 4) (k / (2 n))^w)`. -/
example {V W : Type*} [Fintype V] [AddCommGroup W] [Module (ZMod 2) W]
    {F : Set ((V → Bool) → ZMod 2)} {d₀ w k r B t : ℕ}
    (hF : ∀ g ∈ F, g ∈ lowDegree (ZMod 2) V d₀) (hwk : 2 * w ≤ k)
    (hkn : 3 * k ≤ Fintype.card V) (hB : 3 * (k + max d₀ (r * w)) ≤ B)
    {R : lowDegree (ZMod 2) V B →ₗ[ZMod 2] W} (hR : IsPseudoReduction ⊥ F R)
    {π : Fin t → SigmaPiSigmaPi V} (hw : ∀ j, ∀ T ∈ π j, ∀ p ∈ T, p ∈ lowDegree (ZMod 2) V w)
    (hπ : IsSemanticRefutation ((fun g => {x | g x = 0}) '' F) fun j => {x | (π j).eval x = 0}) :
    (finrank (ZMod 2) (LinearMap.range
        (R ∘ₗ Submodule.inclusion (lowDegree_mono (show k ≤ B by omega)))) : ℝ) /
      (2 * (Fintype.card V).choose k * Real.exp (-(r / 4 * (k / (2 * Fintype.card V)) ^ w))) ≤
      (topProductTerms π).ncard := by
  have hC : (0 : ℝ) < (Fintype.card V).choose k := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [div_le_iff₀ (by positivity), mul_comm ((topProductTerms π).ncard : ℝ)]
  exact finrank_range_le_exp_mul_ncard_topProductTerms hF hwk hkn hB hR hw hπ

end CslibFrontierTests.ProofComplexity.SigmaPiSigmaPiSize
