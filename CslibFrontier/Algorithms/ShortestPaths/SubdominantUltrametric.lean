/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.Semiring
public import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# The bottleneck semiring and the subdominant ultrametric

For a linear order `α` with a least and a greatest element, `Bottleneck α` is `α` with addition
`min`, multiplication `max`, zero `⊤` and one `⊥`. Gondran and Minoux ([GondranMinoux2008],
Chapter 4, §6.14) work in `(ℝ₊, min, max)`; a top element is added here so that `min` has a
neutral element (for instance `ℝ≥0∞`, or any finite linear order). A matrix product in it is
the min-max product `(A B) i j = min_k max (A i k) (B k j)`, and the entries of matrix powers
are bottleneck path values.

A dissimilarity matrix `D` with `⊥` on the diagonal is an ultrametric when
`D i j ≤ max (D i k) (D k j)`; equivalently `D² = D` in the bottleneck semiring
(Proposition 6.14.1). Among the ultrametrics below `D` there is a largest one, the
*subdominant ultrametric*, and it is `Dⁿ⁻¹ = Dⁿ = ⋯` (Proposition 6.14.2).

The book's dissimilarities are symmetric with `d i j = 0` exactly when `i = j`. Here the
diagonal is still `⊥`, but symmetry and the converse (`d i j = ⊥ → i = j`) are not assumed:
`IsUltrametricMatrix` asks only for `⊥` on the diagonal and the ultrametric inequality, so it
also covers asymmetric matrices and pseudo-ultrametrics. Symmetry passes to the
subdominant ultrametric (`Cslib.Algorithms.ShortestPaths.isSymm_subdominant`). The book's
link with indexed hierarchical classifications (which it cites from Benzécri) is not
formalized here.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.Bottleneck`: the semiring `(α, min, max, ⊤, ⊥)`.
* `Cslib.Algorithms.ShortestPaths.IsUltrametricMatrix`: zero diagonal and the ultrametric
  triangle inequality.
* `Cslib.Algorithms.ShortestPaths.subdominant`: `Dⁿ⁻¹` computed in the bottleneck semiring.

## Main results

* `Cslib.Algorithms.ShortestPaths.isUltrametricMatrix_iff_sq`: with `⊥` on the diagonal, `D` is
  ultrametric iff `D² = D` (Proposition 6.14.1).
* `Cslib.Algorithms.ShortestPaths.toBottleneck_pow_eq_subdominant`: the powers `Dᵏ` are constant
  from `k = n - 1` on (Proposition 6.14.2, through Theorem 1 of the same chapter).
* `Cslib.Algorithms.ShortestPaths.isUltrametricMatrix_subdominant`,
  `Cslib.Algorithms.ShortestPaths.subdominant_le`, and
  `Cslib.Algorithms.ShortestPaths.le_subdominant`: `Dⁿ⁻¹` is an ultrametric below `D` and lies
  above every ultrametric below `D` (Proposition 6.14.2).
* `Cslib.Algorithms.ShortestPaths.isSymm_subdominant`: a symmetric `D` has a symmetric
  subdominant ultrametric.

## References

* [M. Gondran, M. Minoux, *Graphs, Dioids and Semirings*][GondranMinoux2008]
-/

public section

open Finset

namespace Cslib.Algorithms.ShortestPaths

/-- The bottleneck semiring on `α`: addition `min`, multiplication `max`, zero `⊤`, one `⊥`
([GondranMinoux2008], Chapter 4, §6.14, there on `ℝ₊`). -/
@[expose] def Bottleneck (α : Type*) : Type _ := α

namespace Bottleneck

variable {α : Type*}

/-- The identity map from `α` to `Bottleneck α`. -/
@[expose] def of : α ≃ Bottleneck α := Equiv.refl _

/-- The identity map from `Bottleneck α` to `α`. -/
@[expose] def down : Bottleneck α ≃ α := Equiv.refl _

@[simp] theorem down_of (a : α) : down (of a) = a := rfl

@[simp] theorem of_down (a : Bottleneck α) : of (down a) = a := rfl

theorem ext {a b : Bottleneck α} (h : down a = down b) : a = b := h

variable [LinearOrder α] [BoundedOrder α]

instance : Add (Bottleneck α) := ⟨fun a b => of (min (down a) (down b))⟩
instance : Mul (Bottleneck α) := ⟨fun a b => of (max (down a) (down b))⟩
instance : Zero (Bottleneck α) := ⟨of ⊤⟩
instance : One (Bottleneck α) := ⟨of ⊥⟩

omit [BoundedOrder α] in
@[simp] theorem down_add (a b : Bottleneck α) : down (a + b) = min (down a) (down b) := rfl
omit [BoundedOrder α] in
@[simp] theorem down_mul (a b : Bottleneck α) : down (a * b) = max (down a) (down b) := rfl
@[simp] theorem down_zero : down (0 : Bottleneck α) = ⊤ := rfl
@[simp] theorem down_one : down (1 : Bottleneck α) = ⊥ := rfl

instance : CommSemiring (Bottleneck α) where
  add_assoc _ _ _ := ext (by simp [min_assoc])
  zero_add _ := ext (by simp)
  add_zero _ := ext (by simp)
  add_comm _ _ := ext (by simp [min_comm])
  mul_assoc _ _ _ := ext (by simp [max_assoc])
  one_mul _ := ext (by simp)
  mul_one _ := ext (by simp)
  zero_mul _ := ext (by simp)
  mul_zero _ := ext (by simp)
  left_distrib _ _ _ := ext (by simp [max_min_distrib_left])
  right_distrib _ _ _ := ext (by simp [max_min_distrib_right])
  mul_comm _ _ := ext (by simp [max_comm])
  nsmul := nsmulRec
  natCast n := if n = 0 then 0 else 1
  natCast_zero := rfl
  natCast_succ n := ext (by cases n <;> simp)

instance : IsAddIdempotent (Bottleneck α) := ⟨fun _ => ext (by simp)⟩

/-- A finite sum in the bottleneck semiring is the infimum of the values. -/
theorem down_sum {ι : Type*} (s : Finset ι) (f : ι → Bottleneck α) :
    down (∑ i ∈ s, f i) = s.inf fun i => down (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, inf_insert, down_add, ih]

end Bottleneck

open Bottleneck

variable {V α : Type*} [Fintype V] [DecidableEq V] [LinearOrder α] [BoundedOrder α]

/-- `D` read in the bottleneck semiring. -/
@[expose] def toBottleneck (D : Matrix V V α) : Matrix V V (Bottleneck α) := D.map of

omit [Fintype V] [DecidableEq V] [LinearOrder α] [BoundedOrder α] in
@[simp] theorem toBottleneck_apply (D : Matrix V V α) (i j : V) :
    toBottleneck D i j = of (D i j) := rfl

/-- A matrix is *ultrametric* if its diagonal is `⊥` and `D i j ≤ max (D i k) (D k j)`
([GondranMinoux2008], Chapter 4, §6.14). Symmetry and `D i j = ⊥ → i = j`, which the book also
asks of a dissimilarity, are not required. -/
def IsUltrametricMatrix {β : Type*} [LinearOrder β] [OrderBot β] (D : Matrix V V β) : Prop :=
  (∀ i, D i i = ⊥) ∧ ∀ i j k, D i j ≤ max (D i k) (D k j)

omit [DecidableEq V] in
private theorem down_mul_apply (A B : Matrix V V (Bottleneck α)) (i j : V) :
    down ((A * B) i j) = univ.inf fun k => max (down (A i k)) (down (B k j)) := by
  rw [Matrix.mul_apply, down_sum]
  rfl

/-- **Ultrametric matrices are the idempotents** ([GondranMinoux2008], Chapter 4,
Proposition 6.14.1): with `⊥` on the diagonal, `D` is ultrametric iff `D² = D` in the
bottleneck semiring. -/
theorem isUltrametricMatrix_iff_sq {D : Matrix V V α} (hD : ∀ i, D i i = ⊥) :
    IsUltrametricMatrix D ↔ toBottleneck D ^ 2 = toBottleneck D := by
  have hinf : ∀ i j, (univ.inf fun k => max (D i k) (D k j)) ≤ D i j := fun i j =>
    (inf_le (mem_univ i)).trans (by simp [hD i])
  constructor
  · rintro ⟨-, htri⟩
    ext i j
    refine ext ?_
    rw [sq, down_mul_apply]
    exact le_antisymm (hinf i j) (Finset.le_inf fun k _ => htri i j k)
  · intro h
    refine ⟨hD, fun i j k => ?_⟩
    have := congrArg down (congrFun (congrFun h i) j)
    rw [sq, down_mul_apply] at this
    simp only [toBottleneck_apply, down_of] at this
    rw [← this]
    exact inf_le (mem_univ k)

omit [DecidableEq V] in
/-- The bottleneck min-max product is monotone in the order of `α`. -/
private theorem down_mul_apply_mono {A A' B B' : Matrix V V (Bottleneck α)}
    (hA : ∀ i j, down (A i j) ≤ down (A' i j)) (hB : ∀ i j, down (B i j) ≤ down (B' i j))
    (i j : V) :
    down ((A * B) i j) ≤ down ((A' * B') i j) := by
  rw [down_mul_apply, down_mul_apply]
  exact inf_mono_fun fun k _ => max_le_max (hA i k) (hB k j)

private theorem down_pow_apply_mono {A B : Matrix V V (Bottleneck α)}
    (h : ∀ i j, down (A i j) ≤ down (B i j)) (k : ℕ) (i j : V) :
    down ((A ^ k) i j) ≤ down ((B ^ k) i j) := by
  induction k generalizing i j with
  | zero => exact le_rfl
  | succ k ih => rw [pow_succ, pow_succ]; exact down_mul_apply_mono ih h i j

omit [Fintype V] in
private theorem one_add_toBottleneck {D : Matrix V V α} (hD : ∀ i, D i i = ⊥) :
    1 + toBottleneck D = toBottleneck D := by
  ext i j
  refine ext ?_
  by_cases h : i = j
  · subst h; simp [hD]
  · simp [Matrix.one_apply_ne h]

omit [Fintype V] [DecidableEq V] in
private theorem cycleAbsorbed_bottleneck (W : Matrix V V (Bottleneck α)) : CycleAbsorbed W :=
  fun _ _ _ => ext (by simp)

/-- The subdominant ultrametric of `D`: `Dⁿ⁻¹` in the bottleneck semiring, where `n = card V`. -/
@[expose] noncomputable def subdominant (D : Matrix V V α) : Matrix V V α :=
  (toBottleneck D ^ (Fintype.card V - 1)).map down

/-- **Stabilization** ([GondranMinoux2008], Chapter 4, Proposition 6.14.2 and Theorem 1): with
`⊥` on the diagonal, `Dᵏ = Dⁿ⁻¹` for all `k ≥ n - 1`. -/
theorem toBottleneck_pow_eq_subdominant {D : Matrix V V α} (hD : ∀ i, D i i = ⊥) {k : ℕ}
    (hk : Fintype.card V - 1 ≤ k) : (toBottleneck D ^ k).map down = subdominant D := by
  have h := one_add_pow_eq_of_cycleAbsorbed (cycleAbsorbed_bottleneck (toBottleneck D)) hk
  rw [one_add_toBottleneck hD] at h
  rw [subdominant, h]

private theorem pow_diag {D : Matrix V V α} (hD : ∀ i, D i i = ⊥) (k : ℕ) (i : V) :
    down ((toBottleneck D ^ k) i i) = ⊥ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, down_mul_apply]
    exact le_bot_iff.mp ((inf_le (mem_univ i)).trans (by simp [ih, hD]))

/-- **The subdominant ultrametric is ultrametric** ([GondranMinoux2008], Chapter 4,
Proposition 6.14.2). -/
theorem isUltrametricMatrix_subdominant {D : Matrix V V α} (hD : ∀ i, D i i = ⊥) :
    IsUltrametricMatrix (subdominant D) := by
  have hdiag : ∀ i, subdominant D i i = ⊥ := fun i => pow_diag hD _ i
  refine (isUltrametricMatrix_iff_sq hdiag).2 ?_
  have hsd : toBottleneck (subdominant D) = toBottleneck D ^ (Fintype.card V - 1) := by
    ext i j; rfl
  rw [hsd, ← pow_mul]
  have h1 := toBottleneck_pow_eq_subdominant hD
    (k := (Fintype.card V - 1) * 2) (by omega)
  ext i j
  exact congrFun (congrFun h1 i) j

/-- **The subdominant ultrametric lies below `D`** ([GondranMinoux2008], Chapter 4,
Proposition 6.14.2). -/
theorem subdominant_le {D : Matrix V V α} (hD : ∀ i, D i i = ⊥) (i j : V) :
    subdominant D i j ≤ D i j := by
  have hcard : Fintype.card V - 1 ≤ Fintype.card V := Nat.sub_le _ _
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [← toBottleneck_pow_eq_subdominant hD hcard]
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  change down ((toBottleneck D ^ Fintype.card V) i j) ≤ D i j
  rw [hm, pow_succ, down_mul_apply]
  exact (inf_le (mem_univ i)).trans (by simp [pow_diag hD m i])

/-- An ultrametric lies below each of its bottleneck powers: `A⁰ = 1` has `⊥` on the diagonal
and `⊤` elsewhere, and `Aᵏ⁺¹ = A`. -/
private theorem le_down_pow {A : Matrix V V α} (hA : IsUltrametricMatrix A) (k : ℕ) (i j : V) :
    A i j ≤ down ((toBottleneck A ^ k) i j) := by
  cases k with
  | zero =>
    by_cases h : i = j
    · subst h; simp [hA.1]
    · simp [Matrix.one_apply_ne h]
  | succ k =>
    have hsq := (isUltrametricMatrix_iff_sq hA.1).1 hA
    have hpow : toBottleneck A ^ (k + 1) = toBottleneck A := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, ← sq, hsq]
    rw [hpow]
    rfl

/-- **Every ultrametric below `D` lies below the subdominant ultrametric**
([GondranMinoux2008], Chapter 4, Proposition 6.14.2). -/
theorem le_subdominant {D A : Matrix V V α} (hA : IsUltrametricMatrix A)
    (hAD : ∀ i j, A i j ≤ D i j) (i j : V) : A i j ≤ subdominant D i j :=
  (le_down_pow hA _ i j).trans (down_pow_apply_mono (fun i j => hAD i j) _ i j)

omit [Fintype V] [DecidableEq V] [LinearOrder α] [BoundedOrder α] in
private theorem transpose_toBottleneck (D : Matrix V V α) :
    (toBottleneck D).transpose = toBottleneck D.transpose := rfl

/-- A symmetric dissimilarity has a symmetric subdominant ultrametric. -/
theorem isSymm_subdominant {D : Matrix V V α} (hD : D.IsSymm) : (subdominant D).IsSymm := by
  have h : (toBottleneck D).IsSymm := by
    rw [Matrix.IsSymm, transpose_toBottleneck, hD.eq]
  have hp := (h.pow (Fintype.card V - 1)).eq
  ext i j
  exact congrArg down (congrFun (congrFun hp i) j)

/-! ### Witnesses -/

/-- A non-constant ultrametric on three points. -/
private example :
    IsUltrametricMatrix (V := Fin 3) (β := Fin 3) ![![0, 1, 2], ![1, 0, 2], ![2, 2, 0]] := by
  unfold IsUltrametricMatrix; decide

/-- A dissimilarity with `⊥` diagonal that is not ultrametric, so its subdominant ultrametric
differs from it. -/
private example :
    let D : Matrix (Fin 3) (Fin 3) (Fin 3) := ![![0, 2, 1], ![2, 0, 1], ![1, 1, 0]]
    ¬ IsUltrametricMatrix D ∧ subdominant D ≠ D := by
  intro D
  have hD : ¬ IsUltrametricMatrix D := by unfold IsUltrametricMatrix D; decide
  refine ⟨hD, fun h => hD ?_⟩
  rw [← h]
  exact isUltrametricMatrix_subdominant (by unfold D; decide)

end Cslib.Algorithms.ShortestPaths
