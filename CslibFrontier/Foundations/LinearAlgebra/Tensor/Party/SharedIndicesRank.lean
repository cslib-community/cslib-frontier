/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.RobustCutRank

/-!
# Flattening rank of a product of shared indices

Let `Y = ⊗_l D_{J l}(d l)` be a product of shared indices (`Cslib.PartyTensor.sharedIndices`) with
positive sizes, and let `c : I → Fin 2` be a cut. The flattening of `Y` across `c` has rank exactly
the product of the sizes of the crossing indices, those with legs on both sides
[OpenAI2026ArithmeticTensorGeometry, §2].

The proof evaluates the matrix-rank spectral point pulled back along `c`. It is multiplicative, so
it splits over the indices. At one index it is `d l` to the unit exponent of the legs, which is the
wire exponent `1` if the legs reach both sides and `0` if they lie on one side or there are none.

Hence the two definitions of `r` in Theorem 2.1 of the source agree: the rank of the flattening of
`Y`, and the product of the crossing sizes used by `Cslib.PartyTensor.rank_bound_sharedIndices`.
`rank_bound_sharedIndices_rank` restates that theorem with `r` the rank.

## Main results

* `Cslib.PartyTensor.rank_toMatrix_push_sharedIndices`: the flattening rank of `Y` is the product
  of the crossing sizes, over any field.
* `Cslib.PartyTensor.rank_bound_sharedIndices_rank`: Theorem 2.1 with `r` the flattening rank
  of `Y`.

## References

* [OpenAI2026ArithmeticTensorGeometry], §2 and Theorem 2.1.
-/

public section

namespace Cslib.PartyTensor

open Finset SpectralPoint

variable {I : Type} [Fintype I] [DecidableEq I] {L : Type} [Fintype L] [DecidableEq L]
  {J : L → Type} [∀ l, Fintype (J l)] [∀ l, DecidableEq (J l)]

/-- The matrix-rank point across `c` at one shared index of positive size: the size if its legs
reach both sides of the cut, and `1` otherwise. -/
private theorem matrixRank_push_push_unit {K : Type*} [Field K] (c : I → Fin 2) {A : Type}
    [Fintype A] [DecidableEq A] (π : A → I) {n : ℕ} (hn : 0 < n) :
    matrixRank K (push c (push π (unit K A n))) =
      if (∃ j, c (π j) = 0) ∧ ∃ j, c (π j) = 1 then (n : ℝ) else 1 := by
  rw [(matrixRank K).congr (antisymmRel_push_push c π _)]
  split_ifs with h
  · obtain ⟨⟨j₀, h₀⟩, j₁, h₁⟩ := h
    have hr : Set.range (c ∘ π) = Set.range ![(0 : Fin 2), 1] := by
      refine (Set.eq_univ_of_forall fun s => ?_).trans (Set.eq_univ_of_forall fun s => ?_).symm
      · fin_cases s
        exacts [⟨j₀, h₀⟩, ⟨j₁, h₁⟩]
      · fin_cases s
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    rw [(matrixRank K).congr (antisymmRel_push_unit_congr _ _ hr n),
      show push ![(0 : Fin 2), 1] (unit K (Fin 2) n) = wire K n 0 1 from rfl,
      apply_wire _ _ _ hn, matrixRank_wireExponent]
    simp
  · obtain ⟨s, hs⟩ : ∃ s : Fin 2, ∀ j, c (π j) = s := by
      by_cases h₀ : ∃ j, c (π j) = 0
      · exact ⟨0, fun j => by_contra fun hj => h ⟨h₀, j, Fin.eq_one_of_ne_zero _ hj⟩⟩
      · exact ⟨1, fun j => Fin.eq_one_of_ne_zero _ fun hj => h₀ ⟨j, hj⟩⟩
    rw [apply_push_unit _ _ hn, show c ∘ π = fun _ => s from funext hs, unitExponent_const,
      Real.rpow_zero]

/-- **Flattening rank of a product of shared indices** [OpenAI2026ArithmeticTensorGeometry, §2].
Across a cut `c`, the flattening of a product of shared indices with positive sizes has rank the
product of the sizes of the indices with legs on both sides. -/
theorem rank_toMatrix_push_sharedIndices (K : Type*) [Field K] {π : ∀ l, J l → I} {d : L → ℕ}
    (hd : ∀ l, 0 < d l) (c : I → Fin 2) :
    (push c (sharedIndices K π d)).toMatrix.rank =
      ∏ l with (∃ j, c (π l j) = 0) ∧ ∃ j, c (π l j) = 1, d l := by
  have h := ((matrixRank K).pull c).map_prod fun l => push (π l) (unit K (J l) (d l))
  simp only [pull_apply, matrixRank_push_push_unit c _ (hd _), matrixRank_apply] at h
  rw [← prod_filter] at h
  exact_mod_cast h

/-- **Rank under a norm error and a divisible error** for a product of shared indices
[OpenAI2026ArithmeticTensorGeometry, Theorem 2.1], with `r` the rank of the flattening of `Y` across
the cut `c`, as in the source. If `Y = 2 ^ (-b) z + 2 ^ q g + e` entrywise with integer arrays `z`
and `g` and `‖e‖ ≤ ε ‖Y‖` with `0 ≤ ε < 1`, then every `R` at least the rank of the flattening of
`z` satisfies `(1 - ε ^ 2) r (q - log₂ (1 + ε / √(1 - ε ^ 2))) ≤ (q + b) R`. -/
theorem rank_bound_sharedIndices_rank {π : ∀ l, J l → I} {d : L → ℕ} (hd : ∀ l, 0 < d l)
    (c : I → Fin 2) {z g : (∀ p, (sharedIndices ℝ π d).Index p) → ℤ}
    {e : (∀ p, (sharedIndices ℝ π d).Index p) → ℝ} {b q R : ℕ} {ε : ℝ}
    (hY : ∀ x, (sharedIndices ℝ π d).entry x = ((2 : ℝ) ^ b)⁻¹ * z x + (2 : ℝ) ^ q * g x + e x)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (he : ∑ x, e x ^ 2 ≤ ε ^ 2 * ∑ x, (sharedIndices ℝ π d).entry x ^ 2)
    (hR : (push c ((sharedIndices ℝ π d).withEntry fun x => (z x : ℝ))).toMatrix.rank ≤ R) :
    (1 - ε ^ 2) * ((push c (sharedIndices ℝ π d)).toMatrix.rank : ℝ) *
      (q - Real.logb 2 (1 + ε / √(1 - ε ^ 2))) ≤ (q + b) * R := by
  rw [rank_toMatrix_push_sharedIndices ℝ hd c]
  exact rank_bound_sharedIndices hd c hY hε0 hε1 he hR

/-- A product of two shared indices of sizes `n₁` and `n₂`, each with one leg at each of the two
parties, and one index of size `m` with both legs at party `0`: the flattening has rank `n₁ n₂`. -/
private example (n₁ n₂ m : ℕ) (h₁ : 0 < n₁) (h₂ : 0 < n₂) (hm : 0 < m) :
    (push id (sharedIndices ℝ (J := fun _ : Fin 3 => Fin 2)
      ![![0, 1], ![0, 1], ![0, 0]] ![n₁, n₂, m])).toMatrix.rank = n₁ * n₂ := by
  rw [rank_toMatrix_push_sharedIndices ℝ (fun l => by fin_cases l <;> assumption)]
  simp [prod_filter, Fin.prod_univ_three, Fin.exists_fin_two]

end Cslib.PartyTensor
