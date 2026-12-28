/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.QuasiInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The generalized Gauss–Seidel iteration

For the row system `z = z A + b` over a canonically ordered semiring, a Gauss–Seidel sweep
updates the components one at a time, in a given order, each time using the newest values:
`z j ↦ b j + (z A) j`. Gondran and Minoux ([GondranMinoux2008], Chapter 4, §4.2, Algorithm 2 and
Theorem 5 (i)) show that, started from `0`, the sweeps dominate the Jacobi iterates started from
`0` and never exceed the least solution, so Gauss–Seidel reaches `b A*` no later than Jacobi
does. Over `(min, +)` the sweep is Ford's algorithm.

The book splits `A = L + U` and assumes a zero diagonal; here each update uses the current value
of every component, including its own, and the sweep order is any list of indices that visits
every index (repetitions allowed). This needs no assumption on the diagonal. The book's variant
for a quasi-invertible diagonal (the remark after Theorem 5) and the topological case
(Theorem 5 (ii)) are not treated.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.gaussSeidelSweep`: one sweep in the order `l`.
* `Cslib.Algorithms.ShortestPaths.gaussSeidelIter`: the sweeps started from `0`.
* `Cslib.Algorithms.ShortestPaths.jacobiFromZero`: the Jacobi iterates `0, b, b A + b, …`.

## Main results

* `Cslib.Algorithms.ShortestPaths.jacobiFromZero_succ`: the Jacobi iterate `t + 1` is `b A⁽ᵗ⁾`.
* `Cslib.Algorithms.ShortestPaths.jacobiFromZero_le_gaussSeidelIter`: the Gauss–Seidel iterates
  dominate the Jacobi iterates (proof of Theorem 5 (i)).
* `Cslib.Algorithms.ShortestPaths.gaussSeidelIter_le`: they stay below every `z` with
  `z A + b ≤ z`, in particular below `b A*`.
* `Cslib.Algorithms.ShortestPaths.gaussSeidelIter_eq_of_ge` ([GondranMinoux2008], Chapter 4,
  Theorem 5 (i)): if `A⁽ᴷ⁺¹⁾ = A⁽ᴷ⁾`, then from sweep `K + 1` on the iterates equal `b A*`.

## References

* [M. Gondran, M. Minoux, *Graphs, Dioids and Semirings*][GondranMinoux2008]
-/

public section

open Finset Matrix

namespace Cslib.Algorithms.ShortestPaths

variable {V S : Type*} [Fintype V] [DecidableEq V] [Semiring S] [PartialOrder S]
  [CanonicallyOrderedAdd S]

/-- One generalized Gauss–Seidel sweep for `z = z A + b`: for `j` in the order `l`, replace
`z j` by `b j + (z A) j`, using the current values ([GondranMinoux2008], Chapter 4,
Algorithm 2). -/
@[expose] def gaussSeidelSweep (A : Matrix V V S) (b : V → S) (l : List V) (y : V → S) : V → S :=
  l.foldl (fun w j => Function.update w j (b j + (w ᵥ* A) j)) y

omit [PartialOrder S] [CanonicallyOrderedAdd S] in
@[simp] theorem gaussSeidelSweep_nil (A : Matrix V V S) (b y : V → S) :
    gaussSeidelSweep A b [] y = y := rfl

omit [PartialOrder S] [CanonicallyOrderedAdd S] in
theorem gaussSeidelSweep_cons (A : Matrix V V S) (b y : V → S) (j : V) (l : List V) :
    gaussSeidelSweep A b (j :: l) y =
      gaussSeidelSweep A b l (Function.update y j (b j + (y ᵥ* A) j)) := rfl

/-- The generalized Gauss–Seidel iterates, started from `0`. -/
def gaussSeidelIter (A : Matrix V V S) (b : V → S) (l : List V) : ℕ → V → S
  | 0 => 0
  | t + 1 => gaussSeidelSweep A b l (gaussSeidelIter A b l t)

/-- The Jacobi iterates `y₀ = 0`, `y_{t+1} = y_t A + b`. -/
def jacobiFromZero (A : Matrix V V S) (b : V → S) : ℕ → V → S
  | 0 => 0
  | t + 1 => jacobiFromZero A b t ᵥ* A + b

omit [PartialOrder S] [CanonicallyOrderedAdd S] in
/-- The Jacobi iterate `t + 1` from `0` is `b A⁽ᵗ⁾`. -/
theorem jacobiFromZero_succ (A : Matrix V V S) (b : V → S) (t : ℕ) :
    jacobiFromZero A b (t + 1) = b ᵥ* partialStar A t := by
  induction t with
  | zero => simp [jacobiFromZero]
  | succ t ih =>
    rw [jacobiFromZero, ih, partialStar_succ', vecMul_add, vecMul_one, vecMul_vecMul, add_comm]

omit [DecidableEq V] in
/-- The Jacobi iterates from `0` increase. -/
theorem jacobiFromZero_le_succ (A : Matrix V V S) (b : V → S) (t : ℕ) (i : V) :
    jacobiFromZero A b t i ≤ jacobiFromZero A b (t + 1) i := by
  classical
  cases t with
  | zero => exact zero_le
  | succ t =>
    rw [jacobiFromZero_succ, jacobiFromZero_succ, partialStar_succ_eq_add_pow, vecMul_add,
      Pi.add_apply]
    exact le_self_add

/-- A sweep keeps every component below a pre-fixed point `z` (`z A + b ≤ z`). -/
theorem gaussSeidelSweep_le {A : Matrix V V S} {b z : V → S}
    (hz : ∀ j, (z ᵥ* A) j + b j ≤ z j) :
    ∀ (l : List V) (y : V → S), (∀ i, y i ≤ z i) → ∀ i, gaussSeidelSweep A b l y i ≤ z i
  | [], _, hy => hy
  | j :: l, y, hy => by
    rw [gaussSeidelSweep_cons]
    refine gaussSeidelSweep_le hz l _ fun i => ?_
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self, add_comm]
      exact (add_le_add_left (vecMul_apply_mono A hy i) _).trans (hz i)
    · rw [Function.update_of_ne hij]
      exact hy i

/-- A sweep from above `ŷ` stays above `ŷ`, and every index it visits, or that was already above
the Jacobi step `ŷ A + b`, ends above `ŷ A + b`. -/
private theorem le_gaussSeidelSweep {A : Matrix V V S} {b ŷ : V → S}
    (hmono : ∀ i, ŷ i ≤ (ŷ ᵥ* A) i + b i) :
    ∀ (l : List V) (y : V → S), (∀ i, ŷ i ≤ y i) →
      (∀ i, ŷ i ≤ gaussSeidelSweep A b l y i) ∧
      ∀ i, (i ∈ l ∨ (ŷ ᵥ* A) i + b i ≤ y i) → (ŷ ᵥ* A) i + b i ≤ gaussSeidelSweep A b l y i
  | [], _, hy => ⟨hy, fun i hi => by simpa using hi⟩
  | j :: l, y, hy => by
    rw [gaussSeidelSweep_cons]
    set y₁ := Function.update y j (b j + (y ᵥ* A) j)
    have hj : (ŷ ᵥ* A) j + b j ≤ y₁ j := by
      simp only [y₁, Function.update_self]
      rw [add_comm]
      exact add_le_add_right (vecMul_apply_mono A hy j) _
    have hy₁ : ∀ i, ŷ i ≤ y₁ i := fun i => by
      rcases eq_or_ne i j with rfl | hij
      · exact (hmono i).trans hj
      · simp only [y₁, Function.update_of_ne hij]; exact hy i
    obtain ⟨h1, h2⟩ := le_gaussSeidelSweep hmono l y₁ hy₁
    refine ⟨h1, fun i hi => h2 i ?_⟩
    rcases eq_or_ne i j with rfl | hij
    · exact Or.inr hj
    · rcases hi with hi | hi
      · exact Or.inl ((List.mem_cons.mp hi).resolve_left hij)
      · right; simp only [y₁, Function.update_of_ne hij]; exact hi

/-- **Gauss–Seidel dominates Jacobi** (proof of [GondranMinoux2008], Chapter 4, Theorem 5 (i)):
if the sweep order visits every index, the Gauss–Seidel iterates from `0` lie above the Jacobi
iterates from `0`. -/
theorem jacobiFromZero_le_gaussSeidelIter (A : Matrix V V S) (b : V → S) {l : List V}
    (hl : ∀ j, j ∈ l) (t : ℕ) (i : V) : jacobiFromZero A b t i ≤ gaussSeidelIter A b l t i := by
  induction t generalizing i with
  | zero => exact le_rfl
  | succ t ih =>
    have hmono : ∀ i, jacobiFromZero A b t i ≤ (jacobiFromZero A b t ᵥ* A) i + b i :=
      jacobiFromZero_le_succ A b t
    exact (le_gaussSeidelSweep hmono l _ ih).2 i (Or.inl (hl i))

/-- The Gauss–Seidel iterates stay below every pre-fixed point `z`, in particular below `b A*`
(`Cslib.Algorithms.ShortestPaths.mul_partialStar_isLeast`). -/
theorem gaussSeidelIter_le {A : Matrix V V S} {b z : V → S} (hz : ∀ j, (z ᵥ* A) j + b j ≤ z j)
    (l : List V) (t : ℕ) (i : V) : gaussSeidelIter A b l t i ≤ z i := by
  induction t generalizing i with
  | zero => exact zero_le
  | succ t ih => exact gaussSeidelSweep_le hz l _ ih i

/-- **Finite convergence of Gauss–Seidel** ([GondranMinoux2008], Chapter 4, Theorem 5 (i)): if
`A⁽ᴷ⁺¹⁾ = A⁽ᴷ⁾` and the sweep order visits every index, then every Gauss–Seidel iterate from sweep
`K + 1` on equals `b A*`, the value the Jacobi iterates from `0` reach at the same step. -/
theorem gaussSeidelIter_eq_of_ge {A : Matrix V V S} {K : ℕ}
    (h : partialStar A (K + 1) = partialStar A K) (b : V → S) {l : List V} (hl : ∀ j, j ∈ l)
    {t : ℕ} (ht : K + 1 ≤ t) : gaussSeidelIter A b l t = b ᵥ* partialStar A K := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hstar : partialStar A (K + s) = partialStar A K := partialStar_eq_of_succ_eq h le_self_add
  have hfix : b ᵥ* partialStar A K = (b ᵥ* partialStar A K) ᵥ* A + b := by
    conv_lhs => rw [← h, partialStar_succ']
    rw [vecMul_add, vecMul_one, vecMul_vecMul, add_comm]
  funext i
  refine le_antisymm (gaussSeidelIter_le (fun j => (congrFun hfix j).ge) l _ i) ?_
  have := jacobiFromZero_le_gaussSeidelIter A b hl (K + s + 1) i
  rw [jacobiFromZero_succ, hstar] at this
  rwa [show K + 1 + s = K + s + 1 by omega]

/-! ### A witness

Over `ℕ` with the arc `0 → 1`, one sweep in the order `[0, 1]` already gives `b A* = (1, 1)`,
while the Jacobi iterates from `0` need two steps. -/

private example :
    gaussSeidelIter (Matrix.of ![![0, 1], ![0, 0]]) ![1, 0] [0, 1] 1 = ![(1 : ℕ), 1] ∧
      jacobiFromZero (Matrix.of ![![0, 1], ![0, 0]]) ![1, 0] 1 = ![(1 : ℕ), 0] := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [gaussSeidelIter, gaussSeidelSweep, jacobiFromZero, vecMul, dotProduct,
      Fin.sum_univ_two, Function.update]

end Cslib.Algorithms.ShortestPaths
