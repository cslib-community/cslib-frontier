/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Quantum.DensityMatrix.SubsetQRAC

set_option linter.privateModule false

/-!
# Checked non-vacuity and boundary witnesses for `SubsetQRAC`

Strict `module` client (ordinary `import`, zero exported declarations, no `import all`) exercising:
1. A general-`p` (`p ∈ [1 / 2, 1]`) 1-qubit mixed-state subset QRAC witness (`ι = Bool`, `a = 1`,
   `E = {00, 11}`, `|E| = 2`) achieving exact per-bit recovery probability `p` on every `x ∈ E`,
   verifying joint satisfiability of all hypotheses of
   `entropy_sub_sum_binEntropy_le_holevoInformation`, `card_subset_le_logb_card_of_qrac_avg`,
   `card_subset_le_of_qrac_avg`, and `card_subset_le_of_qrac_pinsker`.
2. A sharp `p = 1` pure-state subset boundary witness (`N = 2`, `a = 1`, `|E| = 2`) attaining
   equality `log₂ |E| = a + N · h₂(1) = 1` in `card_subset_le_of_qrac_avg`.
3. An empty-subset `E = ∅` boundary witness for `card_subset_le_of_qrac_pinsker`.
-/

namespace CslibFrontierTests.SubsetQRAC

open Matrix Finset
open Cslib.Quantum Cslib.Probability
open scoped ComplexOrder

/-- Computational-basis `Z` POVM on 1 qubit (`Fin 1 → Bool`). -/
private noncomputable def zPOVM : POVM Bool (Fin 1 → Bool) where
  effect b := Matrix.diagonal fun y : Fin 1 → Bool => if y 0 = b then (1 : ℂ) else 0
  posSemidef b := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro y
    by_cases h : y 0 = b
    · simp only [h, ↓reduceIte]
      exact zero_le_one
    · simp only [h, ↓reduceIte]
      exact le_rfl
  sum_effect := by
    ext y₁ y₂
    simp only [Fintype.sum_bool, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : y₁ = y₂
    · subst h
      cases y₁ 0 <;> simp
    · simp [h]

/-- Mixed 1-qubit state encoding bit `b` with computational-basis fidelity `q ∈ [0, 1]`. -/
private noncomputable def noisyBitState (q : ℝ) (b : Bool) :
    Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.diagonal fun y : Fin 1 → Bool => if y 0 = b then (q : ℂ) else ((1 - q : ℝ) : ℂ)

private theorem isDensityMatrix_noisyBitState {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    IsDensityMatrix (noisyBitState q b) where
  posSemidef := by
    rw [noisyBitState, Matrix.posSemidef_diagonal_iff]
    intro y
    by_cases h : y 0 = b
    · simp only [h, ↓reduceIte, Complex.zero_le_real]
      exact hq0
    · simp only [h, ↓reduceIte, Complex.zero_le_real]
      linarith
  trace_eq_one := by
    rw [noisyBitState, Matrix.trace_diagonal]
    have hsum : (∑ y : Fin 1 → Bool, if y 0 = b then (q : ℂ) else ((1 - q : ℝ) : ℂ)) =
        (∑ c : Bool, if c = b then (q : ℂ) else ((1 - q : ℝ) : ℂ)) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ => rfl
    rw [hsum, Fintype.sum_bool]
    cases b <;> simp [Complex.ofReal_sub]

private theorem densityProb_zPOVM_noisyBitState (q : ℝ) (b : Bool) :
    zPOVM.densityProb (noisyBitState q b) b = q := by
  rw [POVM.densityProb, zPOVM, noisyBitState, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have hsum : (∑ y : Fin 1 → Bool,
      (if y 0 = b then (1 : ℂ) else 0) * (if y 0 = b then (q : ℂ) else ((1 - q : ℝ) : ℂ))) =
      (∑ c : Bool,
        (if c = b then (1 : ℂ) else 0) * (if c = b then (q : ℂ) else ((1 - q : ℝ) : ℂ))) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ => rfl
  rw [hsum, Fintype.sum_bool]
  cases b <;> simp

/-- General-`p` non-vacuity witness (`ι = Bool`, `a = 1`, `E = {00, 11}`, any `p ∈ [1 / 2, 1]`):
exercises `qracProb`, `entropy_sub_sum_binEntropy_le_holevoInformation`,
`card_subset_le_logb_card_of_qrac_avg`, `card_subset_le_of_qrac_avg`, and
`card_subset_le_of_qrac_pinsker`. -/
example (p : ℝ) (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    let E : Finset (Bool → Bool) := {fun _ => false, fun _ => true}
    let hE : E.Nonempty := ⟨fun _ => false, by simp [E]⟩
    let μ : PMF (Bool → Bool) := PMF.uniformOfFinset E hE
    let ρ : (Bool → Bool) → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
      fun x => noisyBitState p (x false)
    let M : Bool → POVM Bool (Fin 1 → Bool) := fun _ => zPOVM
    (∀ i : Bool, qracProb μ ρ M i = p) ∧
    (0 ≤ qracProb μ ρ M false ∧ qracProb μ ρ M false ≤ 1) ∧
    (PMF.entropy μ - ∑ i : Bool, Real.binEntropy (qracProb μ ρ M i) / Real.log 2 ≤
      holevoInformation μ ρ) ∧
    (Real.logb 2 (E.card : ℝ) ≤
      Real.logb 2 (Fintype.card (Fin 1 → Bool)) +
        (Fintype.card Bool : ℝ) * (Real.binEntropy p / Real.log 2)) ∧
    (Real.logb 2 (E.card : ℝ) ≤
      (1 : ℝ) + (Fintype.card Bool : ℝ) * (Real.binEntropy p / Real.log 2)) ∧
    ((E.card : ℝ) ≤
      (Fintype.card (Fin 1 → Bool) : ℝ) * (2 : ℝ) ^ (Fintype.card Bool) *
        Real.exp (-2 * (p - 1 / 2) ^ 2 * Fintype.card Bool)) := by
  intro E hE μ ρ M
  have hp0 : 0 ≤ p := by linarith
  have hρ : ∀ x : Bool → Bool, IsDensityMatrix (ρ x) :=
    fun x => isDensityMatrix_noisyBitState hp0 hp1 (x false)
  have hrec : ∀ x ∈ E, ∀ i : Bool, (M i).densityProb (ρ x) (x i) = p := by
    intro x hx i
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact densityProb_zPOVM_noisyBitState p _
  have havg : ∀ x ∈ E,
      p ≤ (Fintype.card Bool : ℝ)⁻¹ * ∑ i : Bool, (M i).densityProb (ρ x) (x i) := by
    intro x hx
    rw [Fintype.sum_bool, hrec x hx true, hrec x hx false, Fintype.card_bool, Nat.cast_ofNat]
    linarith
  have hqprob : ∀ i : Bool, qracProb μ ρ M i = p := by
    intro i
    rw [qracProb]
    have hterm (x : Bool → Bool) :
        (μ x).toReal * (M i).densityProb (ρ x) (x i) = (μ x).toReal * p := by
      by_cases hx : x ∈ E
      · rw [hrec x hx i]
      · simp only [μ, PMF.uniformOfFinset_apply, hx, ↓reduceIte, ENNReal.toReal_zero, zero_mul]
    simp_rw [hterm]
    rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
  have hdim : Fintype.card (Fin 1 → Bool) ≤ 2 ^ 1 := by simp
  exact ⟨hqprob,
    ⟨qracProb_nonneg μ hρ M false, qracProb_le_one μ hρ M false⟩,
    entropy_sub_sum_binEntropy_le_holevoInformation μ hρ M,
    card_subset_le_logb_card_of_qrac_avg hE (fun x _ => hρ x) M hp havg,
    by
      simpa only [Nat.cast_one] using
        card_subset_le_of_qrac_avg hdim hE (fun x _ => hρ x) M hp havg,
    card_subset_le_of_qrac_pinsker (fun x _ => hρ x) M hp havg⟩

/-- Sharp boundary witness at `p = 1` (`N = 2`, `a = 1`, `E = {00, 11}`, `|E| = 2`):
`card_subset_le_of_qrac_avg` yields the tight bound `log₂ 2 ≤ 1 + 2 · h₂(1) = 1`. -/
example :
    let E : Finset (Fin 2 → Bool) := {fun _ => false, fun _ => true}
    E.card = 2 ∧
    Real.logb 2 (E.card : ℝ) ≤ (1 : ℝ) + (2 : ℝ) * (Real.binEntropy 1 / Real.log 2) := by
  intro E
  have hE : E.Nonempty := ⟨fun _ => false, by simp [E]⟩
  let ρ : (Fin 2 → Bool) → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
    fun x => noisyBitState 1 (x 0)
  let M : Fin 2 → POVM Bool (Fin 1 → Bool) := fun _ => zPOVM
  have hne : (fun _ : Fin 2 => false) ≠ (fun _ : Fin 2 => true) := fun h => by
    have := congrFun h 0
    simp at this
  have hcard : E.card = 2 := by
    simp only [E, Finset.card_pair hne]
  have hρ : ∀ x ∈ E, IsDensityMatrix (ρ x) :=
    fun x _ => isDensityMatrix_noisyBitState zero_le_one le_rfl (x 0)
  have havg : ∀ x ∈ E,
      (1 : ℝ) ≤ (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ i : Fin 2, (M i).densityProb (ρ x) (x i) := by
    intro x hx
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;>
      simp only [M, ρ, Fintype.card_fin, Fin.sum_univ_two, densityProb_zPOVM_noisyBitState] <;>
      norm_num
  have hdim : Fintype.card (Fin 1 → Bool) ≤ 2 ^ 1 := by simp
  exact ⟨hcard, by
    simpa only [Nat.cast_one, Fintype.card_fin, Nat.cast_ofNat] using
      card_subset_le_of_qrac_avg hdim hE hρ M (by norm_num) havg⟩

/-- Empty-subset boundary witness for `card_subset_le_of_qrac_pinsker`. -/
example :
    ((∅ : Finset (Bool → Bool)).card : ℝ) ≤
      (Fintype.card (Fin 1 → Bool) : ℝ) * (2 : ℝ) ^ (Fintype.card Bool) *
        Real.exp (-2 * ((3 / 4 : ℝ) - 1 / 2) ^ 2 * Fintype.card Bool) :=
  card_subset_le_of_qrac_pinsker (E := (∅ : Finset (Bool → Bool)))
    (ρ := fun _ => noisyBitState 1 false) (fun _ h => absurd h (notMem_empty _))
    (fun _ => zPOVM) (p := 3 / 4) (by norm_num) (fun _ h => absurd h (notMem_empty _))

end CslibFrontierTests.SubsetQRAC
