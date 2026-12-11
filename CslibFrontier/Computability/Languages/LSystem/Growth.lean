/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.LSystem.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Parikh vectors, growth matrices, and decidability of D0L growth equivalence

For a D0L system `G` over a finite alphabet `α`, the Parikh vector `parikh w : α → ℕ` counts the
occurrences of each letter in `w`, and the growth matrix `G.growthMatrix : Matrix α α ℕ` has
`(a, b)`-entry `(G.morphism [a]).count b` [KariRozenbergSalomaa1997, §3]. Applying the morphism
multiplies Parikh vectors on the right by `G.growthMatrix`, so `G.growth n` equals the matrix
product `π(ω) · M^n · η`, where `η` is the all-ones vector.

By the Cayley–Hamilton theorem (`Matrix.aeval_self_charpoly`), `G.growth` satisfies the monic
integer linear recurrence of order `Fintype.card α` determined by the characteristic polynomial
of `G.growthMatrix` over `ℤ`. Applying the product of the characteristic polynomials of two D0L
systems yields the Paz–Salomaa decision bound: two D0L systems over finite alphabets `α₁` and `α₂`
have the same growth function if and only if they agree on the first
`Fintype.card α₁ + Fintype.card α₂` steps, giving a computable `Decidable` instance for growth
equivalence.

## Main definitions

* `Cslib.Language.parikh`: the Parikh (letter-count) vector of a word.
* `Cslib.Language.D0LSystem.growthMatrix`: the `ℕ`-valued growth (incidence) matrix of a D0L system.
* `Cslib.Language.D0LSystem.growthMatrixInt`: the `ℤ`-valued growth matrix of a D0L system.

## Main results

* `Cslib.Language.parikh_hom_eq_vecMul`, `Cslib.Language.D0LSystem.parikh_word_eq_vecMul_pow`:
  Parikh vectors transform by right-multiplication with the growth matrix.
* `Cslib.Language.D0LSystem.growth_eq_dotProduct`: matrix formula `G.growth n = π(ω) · M^n · η`.
* `Cslib.Language.D0LSystem.growth_le_mul_pow`: exponential upper bound on D0L growth functions.
* `Cslib.Language.D0LSystem.growth_charpoly_recurrence`,
  `Cslib.Language.D0LSystem.growth_add_card`: every D0L growth function satisfies the monic linear
  recurrence of its characteristic polynomial over `ℤ`.
* `Cslib.Language.D0LSystem.growth_eq_iff_forall_lt`,
  `Cslib.Language.D0LSystem.decidableEqGrowth`: two D0L systems have identical growth functions
  iff they agree for all `n < Fintype.card α₁ + Fintype.card α₂`, making D0L growth equivalence
  computably decidable.

## References

* [L. Kari, G. Rozenberg and A. Salomaa, *L Systems*][KariRozenbergSalomaa1997]
-/

public section

namespace Cslib.Language

open _root_.Language Matrix

section Parikh

variable {α β : Type*}

/-- The Parikh vector of a word `w`, recording the multiplicity of each letter. -/
@[expose] def parikh [DecidableEq α] (w : List α) (a : α) : ℕ := w.count a

@[simp] theorem parikh_nil [DecidableEq α] (a : α) : parikh ([] : List α) a = 0 := rfl

@[simp] theorem parikh_append [DecidableEq α] (u v : List α) (a : α) :
    parikh (u ++ v) a = parikh u a + parikh v a :=
  List.count_append

theorem parikh_cons [DecidableEq α] (c : α) (u : List α) (a : α) :
    parikh (c :: u) a = (if c = a then 1 else 0) + parikh u a := by
  simp only [parikh, List.count_cons, beq_iff_eq]
  split_ifs with h <;> omega

/-- The sum of the entries of the Parikh vector equals the word length. -/
theorem sum_parikh_eq_length [Fintype α] [DecidableEq α] (w : List α) :
    ∑ a : α, parikh w a = w.length := by
  induction w with
  | nil => simp
  | cons c u ih =>
    simp only [parikh_cons, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ih, List.length_cons]
    omega

/-- The incidence matrix of a word morphism `h : Hom α β`, with `(a, b)`-entry `(h [a]).count b`.
-/
@[expose] def homGrowthMatrix [DecidableEq β] (h : Hom α β) : Matrix α β ℕ :=
  Matrix.of fun a b => (h [a]).count b

/-- Applying a word morphism multiplies the Parikh vector on the right by `homGrowthMatrix h`. -/
theorem parikh_hom_eq_vecMul [Fintype α] [DecidableEq α] [DecidableEq β]
    (h : Hom α β) (w : List α) :
    parikh (h w) = Matrix.vecMul (parikh w) (homGrowthMatrix h) := by
  funext b
  induction w with
  | nil => simp [Matrix.vecMul, dotProduct]
  | cons c u ih =>
    rw [h.map_cons, parikh_append, ih]
    simp only [Matrix.vecMul, dotProduct, parikh_cons, add_mul, Finset.sum_add_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      homGrowthMatrix, Matrix.of_apply]
    rfl

end Parikh

namespace D0LSystem

section MatrixFormula

variable {α : Type*} [Fintype α] [DecidableEq α] (G : D0LSystem α)

/-- The `ℕ`-valued growth (incidence) matrix of a D0L system. -/
@[expose] def growthMatrix : Matrix α α ℕ := homGrowthMatrix G.morphism

/-- The `ℤ`-valued growth matrix of a D0L system. -/
@[expose] def growthMatrixInt : Matrix α α ℤ := G.growthMatrix.map (Nat.cast : ℕ → ℤ)

/-- The Parikh vector of `G.word n` is `parikh G.axiomWord` multiplied on the right by
`G.growthMatrix ^ n`. -/
theorem parikh_word_eq_vecMul_pow (n : ℕ) :
    parikh (G.word n) = Matrix.vecMul (parikh G.axiomWord) (G.growthMatrix ^ n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [G.word_succ, parikh_hom_eq_vecMul, ih, pow_succ, Matrix.vecMul_vecMul]
    rfl

/-- Matrix formula for the growth function: `G.growth n = π(ω) · M^n · η`. -/
theorem growth_eq_dotProduct (n : ℕ) :
    G.growth n = dotProduct (Matrix.vecMul (parikh G.axiomWord) (G.growthMatrix ^ n))
      (fun _ => 1) := by
  rw [growth, ← sum_parikh_eq_length, G.parikh_word_eq_vecMul_pow]
  simp [dotProduct]

private theorem growth_cast_int (n : ℕ) :
    (G.growth n : ℤ) =
      dotProduct (Matrix.vecMul (fun a => (parikh G.axiomWord a : ℤ)) (G.growthMatrixInt ^ n))
        (fun _ => 1) := by
  rw [G.growth_eq_dotProduct]
  have hpow : G.growthMatrixInt ^ n = (G.growthMatrix ^ n).map (Nat.cast : ℕ → ℤ) := by
    change G.growthMatrix.map (Nat.castRingHom ℤ) ^ n = (G.growthMatrix ^ n).map (Nat.castRingHom ℤ)
    exact (RingHom.mapMatrix (Nat.castRingHom ℤ)).map_pow G.growthMatrix n |>.symm
  rw [hpow]
  simp [dotProduct, Matrix.vecMul, Nat.cast_sum]

/-- Any integer polynomial `q` annihilating `G.growthMatrixInt` gives a linear recurrence for
`G.growth` over `ℤ`. -/
private theorem growth_sum_coeff_eq_zero_of_aeval_eq_zero {q : Polynomial ℤ}
    (hq : Polynomial.aeval G.growthMatrixInt q = 0) (n : ℕ) :
    ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (G.growth (n + i) : ℤ) = 0 := by
  have hsum : ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • G.growthMatrixInt ^ i = 0 := by
    simpa only [Polynomial.aeval_eq_sum_range, Algebra.smul_def, Matrix.algebraMap_eq_diagonal,
      Matrix.diagonal_mul, smul_eq_mul, Pi.smul_def] using hq
  have hmul :
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • G.growthMatrixInt ^ (n + i) = 0 := by
    have h0 := congrArg (G.growthMatrixInt ^ n * ·) hsum
    simp only [Matrix.mul_zero, Finset.mul_sum, Matrix.mul_smul, ← pow_add] at h0
    exact h0
  let π : α → ℤ := fun a => (parikh G.axiomWord a : ℤ)
  have hdot :
      dotProduct (Matrix.vecMul π (∑ i ∈ Finset.range (q.natDegree + 1),
        q.coeff i • G.growthMatrixInt ^ (n + i))) (fun _ => 1) = 0 := by
    rw [hmul, Matrix.vecMul_zero, zero_dotProduct]
  have hlin :
      dotProduct (Matrix.vecMul π (∑ i ∈ Finset.range (q.natDegree + 1),
        q.coeff i • G.growthMatrixInt ^ (n + i))) (fun _ => 1) =
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (G.growth (n + i) : ℤ) := by
    simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      mul_one, G.growth_cast_int]
    calc
      ∑ b : α, ∑ a : α, π a * ∑ i ∈ Finset.range (q.natDegree + 1),
          q.coeff i * (G.growthMatrixInt ^ (n + i)) a b
        = ∑ b : α, ∑ a : α, ∑ i ∈ Finset.range (q.natDegree + 1),
            π a * (q.coeff i * (G.growthMatrixInt ^ (n + i)) a b) := by
          simp_rw [Finset.mul_sum]
      _ = ∑ b : α, ∑ i ∈ Finset.range (q.natDegree + 1), ∑ a : α,
            π a * (q.coeff i * (G.growthMatrixInt ^ (n + i)) a b) := by
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i ∈ Finset.range (q.natDegree + 1), ∑ b : α, ∑ a : α,
            π a * (q.coeff i * (G.growthMatrixInt ^ (n + i)) a b) := Finset.sum_comm
      _ = ∑ i ∈ Finset.range (q.natDegree + 1),
            q.coeff i * ∑ b : α, ∑ a : α, π a * (G.growthMatrixInt ^ (n + i)) a b := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
  rw [← hlin, hdot]

private theorem growth_add_natDegree_of_monic_aeval_eq_zero {q : Polynomial ℤ}
    (hmon : q.Monic) (hq : Polynomial.aeval G.growthMatrixInt q = 0) (m : ℕ) :
    (G.growth (m + q.natDegree) : ℤ) =
      - ∑ i ∈ Finset.range q.natDegree, q.coeff i * (G.growth (m + i) : ℤ) := by
  have hrec := G.growth_sum_coeff_eq_zero_of_aeval_eq_zero hq m
  rw [Finset.sum_range_succ, Polynomial.coeff_natDegree, hmon.leadingCoeff, one_mul] at hrec
  omega

/-- **Cayley–Hamilton recurrence for D0L growth functions**: `G.growth` satisfies the homogeneous
linear recurrence of order `Fintype.card α` given by the characteristic polynomial of
`G.growthMatrixInt`. -/
theorem growth_charpoly_recurrence (n : ℕ) :
    ∑ i ∈ Finset.range (Fintype.card α + 1),
      G.growthMatrixInt.charpoly.coeff i * (G.growth (n + i) : ℤ) = 0 := by
  have hdeg : G.growthMatrixInt.charpoly.natDegree = Fintype.card α :=
    G.growthMatrixInt.charpoly_natDegree_eq_dim
  rw [← hdeg]
  exact G.growth_sum_coeff_eq_zero_of_aeval_eq_zero G.growthMatrixInt.aeval_self_charpoly n

/-- Explicit monic recurrence expressing `G.growth (n + Fintype.card α)` in terms of the preceding
`Fintype.card α` values. -/
theorem growth_add_card (n : ℕ) :
    (G.growth (n + Fintype.card α) : ℤ) =
      - ∑ i ∈ Finset.range (Fintype.card α),
        G.growthMatrixInt.charpoly.coeff i * (G.growth (n + i) : ℤ) := by
  have hrec := G.growth_charpoly_recurrence n
  rw [Finset.sum_range_succ] at hrec
  have hlead : G.growthMatrixInt.charpoly.coeff (Fintype.card α) = 1 := by
    rw [← G.growthMatrixInt.charpoly_natDegree_eq_dim]
    exact G.growthMatrixInt.charpoly_monic.leadingCoeff
  rw [hlead, one_mul] at hrec
  omega

end MatrixFormula

/-! ### Exponential upper bound and decidability of D0L growth equivalence -/

/-- Exponential upper bound on D0L growth: if every letter image has length at most `K`, then
`G.growth n ≤ G.axiomWord.length * K ^ n`. -/
theorem growth_le_mul_pow {α : Type*} (G : D0LSystem α) {K : ℕ}
    (hK : ∀ a, (G.morphism [a]).length ≤ K) (n : ℕ) :
    G.growth n ≤ G.axiomWord.length * K ^ n :=
  G.morphism.length_iterate_le_mul_pow hK G.axiomWord n

/-- **Paz–Salomaa growth-equivalence bound**: two D0L systems over finite alphabets `α₁` and `α₂`
have identical growth functions if and only if their growth functions agree on all
`n < Fintype.card α₁ + Fintype.card α₂`. -/
theorem growth_eq_iff_forall_lt {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    (G₁ : D0LSystem α₁) (G₂ : D0LSystem α₂) :
    G₁.growth = G₂.growth ↔ ∀ n < Fintype.card α₁ + Fintype.card α₂, G₁.growth n = G₂.growth n := by
  classical
  refine ⟨fun h n _ => congrFun h n, fun hlt => funext fun n => ?_⟩
  let p₁ := G₁.growthMatrixInt.charpoly
  let p₂ := G₂.growthMatrixInt.charpoly
  let q := p₁ * p₂
  have hmon₁ : p₁.Monic := G₁.growthMatrixInt.charpoly_monic
  have hmon₂ : p₂.Monic := G₂.growthMatrixInt.charpoly_monic
  have hmon : q.Monic := hmon₁.mul hmon₂
  have hdeg : q.natDegree = Fintype.card α₁ + Fintype.card α₂ := by
    rw [hmon₁.natDegree_mul hmon₂, G₁.growthMatrixInt.charpoly_natDegree_eq_dim,
      G₂.growthMatrixInt.charpoly_natDegree_eq_dim]
  have ha₁ : Polynomial.aeval G₁.growthMatrixInt q = 0 := by
    simp [q, p₁, Matrix.aeval_self_charpoly]
  have ha₂ : Polynomial.aeval G₂.growthMatrixInt q = 0 := by
    simp [q, p₂, Matrix.aeval_self_charpoly]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsmall : n < Fintype.card α₁ + Fintype.card α₂
    · exact hlt n hsmall
    · have hge : q.natDegree ≤ n := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
      have hcast : (G₁.growth (m + q.natDegree) : ℤ) = (G₂.growth (m + q.natDegree) : ℤ) := by
        rw [G₁.growth_add_natDegree_of_monic_aeval_eq_zero hmon ha₁ m,
          G₂.growth_add_natDegree_of_monic_aeval_eq_zero hmon ha₂ m]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : m + i < m + q.natDegree := by
          have := Finset.mem_range.mp hi
          omega
        rw [ih (m + i) hi']
      exact Int.ofNat.inj hcast

/-- Growth equivalence of D0L systems over finite alphabets is computably decidable. -/
instance decidableEqGrowth {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    (G₁ : D0LSystem α₁) (G₂ : D0LSystem α₂) : Decidable (G₁.growth = G₂.growth) :=
  decidable_of_iff (∀ n < Fintype.card α₁ + Fintype.card α₂, G₁.growth n = G₂.growth n)
    (growth_eq_iff_forall_lt G₁ G₂).symm

/-! ### Checked examples -/

/-- The Fibonacci D0L system `false ↦ [true]`, `true ↦ [false, true]` with axiom `[false]`
satisfies `f(n + 2) = f(n + 1) + f(n)` and has growth different from the doubling system. -/
private example :
    let fib : D0LSystem Bool := ⟨Hom.lift fun b => if b then [false, true] else [true], [false]⟩
    let dbl : D0LSystem Unit := ⟨Hom.lift fun _ => [(), ()], [()]⟩
    fib.growth 0 = 1 ∧ fib.growth 1 = 1 ∧ fib.growth 2 = 2 ∧ fib.growth 3 = 3 ∧
      fib.growth 4 = 5 ∧ fib.growth ≠ dbl.growth := by
  decide

end D0LSystem

end Cslib.Language
