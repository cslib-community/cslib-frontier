/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import Mathlib.Computability.NFA
public import Mathlib.Data.Matrix.Mul
public import CslibFrontier.Init

/-!
# Matrix representation of NFA

Yu [Yu1997, §2.2, Theorem 2.5], after Schützenberger, represents an NFA with a set `S` of start
states (an NNFA; Mathlib's `NFA`) by the transition matrices `h(a)` with entry `(i, j)` equal to
`1` iff `j ∈ δ(i, a)`, extended to words by `h(λ) = I` and `h(w a) = h(w) h(a)`, the start
vector `π` and the final vector `ζ`. Then `w ∈ L(A)` iff `π h(w) ζ = 1` over the Boolean
semiring.

Here the matrices have entries in `ℕ`; a product of `0/1` matrices over `ℕ` is nonzero exactly
where the Boolean product is `1` (its entries count paths), so the criterion reads
`π h(w) ζ ≠ 0`.

## Main definitions

* `NFA.transMatrix M a`, `NFA.wordMatrix M w`, `NFA.startVec M`, `NFA.acceptVec M`.

## Main results

* `NFA.wordMatrix_ne_zero_iff`: the entry `(i, j)` of `h(w)` is nonzero iff `j ∈ δ*({i}, w)`.
* `NFA.mem_accepts_iff_matrix` [Yu1997, §2.2, Theorem 2.5].

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §2.2][Yu1997]
-/

@[expose] public section

open Matrix

namespace NFA

variable {α : Type*} {σ : Type*} [Fintype σ] [DecidableEq σ] (M : NFA α σ)

open Classical in
/-- The transition matrix `h(a)`: entry `(i, j)` is `1` iff `j ∈ δ(i, a)`. -/
noncomputable def transMatrix (a : α) : Matrix σ σ ℕ :=
  fun i j => if j ∈ M.step i a then 1 else 0

/-- The matrix `h(w) = h(a₁) ⋯ h(aₙ)` of a word. -/
noncomputable def wordMatrix (w : List α) : Matrix σ σ ℕ :=
  (w.map M.transMatrix).prod

open Classical in
/-- The start vector `π`. -/
noncomputable def startVec : σ → ℕ :=
  fun i => if i ∈ M.start then 1 else 0

open Classical in
/-- The final vector `ζ`. -/
noncomputable def acceptVec : σ → ℕ :=
  fun i => if i ∈ M.accept then 1 else 0

theorem wordMatrix_ne_zero_iff (w : List α) (i j : σ) :
    M.wordMatrix w i j ≠ 0 ↔ j ∈ M.evalFrom {i} w := by
  induction w using List.reverseRecOn generalizing j with
  | nil =>
    rw [wordMatrix, List.map_nil, List.prod_nil, Matrix.one_apply, evalFrom_nil,
      Set.mem_singleton_iff]
    simp [eq_comm]
  | append_singleton w a ih =>
    rw [wordMatrix, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      ← wordMatrix, Matrix.mul_apply, evalFrom_append, evalFrom_singleton, mem_stepSet, Ne,
      Finset.sum_eq_zero_iff]
    push Not
    simp only [Finset.mem_univ, true_and, mul_ne_zero_iff, ih, transMatrix]
    simp

/-- **Matrix representation** [Yu1997, §2.2, Theorem 2.5]: `w ∈ L(A)` iff `π h(w) ζ ≠ 0`. -/
theorem mem_accepts_iff_matrix (w : List α) :
    w ∈ M.accepts ↔ M.startVec ᵥ* M.wordMatrix w ⬝ᵥ M.acceptVec ≠ 0 := by
  have key : ∀ j, (M.startVec ᵥ* M.wordMatrix w) j ≠ 0 ↔ ∃ i ∈ M.start, j ∈ M.evalFrom {i} w := by
    intro j
    rw [vecMul, dotProduct, Ne, Finset.sum_eq_zero_iff]
    push Not
    simp only [Finset.mem_univ, true_and, mul_ne_zero_iff, wordMatrix_ne_zero_iff, startVec]
    simp
  rw [mem_accepts, evalFrom_eq_biUnion_singleton, dotProduct, Ne, Finset.sum_eq_zero_iff]
  push Not
  simp only [Finset.mem_univ, true_and, mul_ne_zero_iff, key, acceptVec, Set.mem_iUnion]
  simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not, exists_prop]
  tauto

end NFA

end
