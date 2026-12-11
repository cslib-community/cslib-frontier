/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic
public import CslibFrontier.Computability.Circuit.Quantum.QueryEnergy
import CslibFrontier.Foundations.Quantum.Measurement.Restrict

/-!
# The XOR oracle gate and the energy of changing it

A coherent query to a function `f : {0,1}^a → {0,1}^b` is the classical reversible gate
`|x, y⟩ ↦ |x, y ⊕ f x⟩` on `a + b` wires (`Cslib.Quantum.xorGate`): the first `a` wires hold the
query `x`, the last `b` wires the response `y`, and `⊕` is the bitwise XOR (the addition of
`Fin b → Bool`). Placed on the wires `A` of a register it is the gate of
`Cslib.Quantum.xorQuery` (`Cslib.Quantum.xorQuery_matrix`).

This module proves the disjoint-query-slice estimate used in the query-magnitude argument
of [Bennett et al., Theorem 3.3][BBBV1997]. The gate is defined in `Oracle.Basic`.
`Quantum.QueryEnergy` supplies the operator bound for lifting the estimate to a larger register.

## Main definitions

* `Cslib.Quantum.inSlice` projects onto basis states whose address lies in the given set.

## Main results

* `Cslib.Quantum.unitaryEquiv_xorGate_ket` gives the action on a basis state.
* `Cslib.Quantum.xorGate_sub_apply_inSlice` factors the gate difference through the address
  slice. `Cslib.Quantum.norm_xorGate_sub_apply_le` bounds its norm by twice the slice norm.
* `Cslib.Quantum.sum_norm_sq_xorGate_sub_le` bounds the total squared change on disjoint
  address sets by `4 ‖v‖²`. `Cslib.Quantum.sum_norm_sq_xorGate_update_sub_le` specializes
  this to single-point changes.
* `Cslib.Quantum.sum_norm_sq_place_xorGate_sub_kronecker_le` gives the same bound after
  placing the gates on selected wires in the presence of a reference system.

The circuit-level disturbance bound in `Oracle.QueryDisturbance` compares density matrices.
`ValueQueryUpdate` treats a single updated value. The bounds here act on vectors and sum
over a disjoint family of changes, as needed by the adaptive query hybrid.

## References

* [C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, *Strengths and Weaknesses of Quantum
  Computing*][BBBV1997]
-/

public section

namespace Cslib.Quantum

open Matrix Finset Function
open scoped Kronecker

variable {a b : ℕ}

/-- The matrices of operators on `n` qubits. -/
local notation "Op " n:max => Matrix (Fin n → Bool) (Fin n → Bool) ℂ

/-! ### The gate -/

/-- The XOR oracle gate maps the basis state `|z⟩` to `|xorPerm f z⟩`. -/
theorem unitaryEquiv_xorGate_ket (f : (Fin a → Bool) → Fin b → Bool) (z : Fin (a + b) → Bool) :
    unitaryEquiv (xorGate f) (ket z) = ket (xorPerm f z) := by
  ext y
  simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true, xorGate_apply]

/-- The XOR oracle gate on basis strings: `|x, y⟩ ↦ |x, y ⊕ f x⟩`. -/
theorem unitaryEquiv_xorGate_ket_append (f : (Fin a → Bool) → Fin b → Bool)
    (x : Fin a → Bool) (y : Fin b → Bool) :
    unitaryEquiv (xorGate f) (ket (Fin.append x y)) = ket (Fin.append x (y + f x)) := by
  rw [unitaryEquiv_xorGate_ket, xorPerm_apply, BitString.fstBits_append, BitString.sndBits_append]

/-- The XOR oracle gate reads each amplitude at the permuted basis string. -/
theorem xorGate_toEuclideanLin_apply (f : (Fin a → Bool) → Fin b → Bool)
    (v : EuclideanSpace ℂ (Fin (a + b) → Bool)) (z : Fin (a + b) → Bool) :
    ((xorGate f : Op (a + b)).toEuclideanLin v).ofLp z = v.ofLp (xorPerm f z) := by
  have hrow (y : Fin (a + b) → Bool) :
      (xorGate f : Op (a + b)) z y = if y = xorPerm f z then 1 else 0 := by
    rw [xorGate_apply]
    exact if_congr ((xorPerm_involutive f).eq_iff.symm.trans eq_comm) rfl rfl
  simp only [Matrix.ofLp_toLpLin, mulVec, dotProduct, hrow, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, ite_true]

/-! ### Query slices -/

/-- The **query slice** of a set `D` of queries: the orthogonal projection onto the basis states
`|x, y⟩` with `x ∈ D`. -/
noncomputable def inSlice (D : Set (Fin a → Bool)) [DecidablePred (· ∈ D)] :
    EuclideanSpace ℂ (Fin (a + b) → Bool) →ₗ[ℂ] EuclideanSpace ℂ (Fin (a + b) → Bool) :=
  projOutcomes fun z => BitString.fstBits z ∈ D

@[simp] theorem inSlice_apply (D : Set (Fin a → Bool)) [DecidablePred (· ∈ D)]
    (v : EuclideanSpace ℂ (Fin (a + b) → Bool)) (z : Fin (a + b) → Bool) :
    (inSlice D v).ofLp z = if BitString.fstBits z ∈ D then v.ofLp z else 0 := by
  unfold inSlice
  rfl

/-- The squared norm of a query slice. -/
theorem norm_inSlice_sq (D : Set (Fin a → Bool)) [DecidablePred (· ∈ D)]
    (v : EuclideanSpace ℂ (Fin (a + b) → Bool)) :
    ‖inSlice D v‖ ^ 2 = ∑ z, if BitString.fstBits z ∈ D then ‖v.ofLp z‖ ^ 2 else 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun z _ => ?_
  rw [inSlice_apply]
  split_ifs <;> simp

/-- Query slices of pairwise disjoint sets are orthogonal, so their squared norms sum to at most
`‖v‖²`. -/
theorem sum_norm_inSlice_sq_le {N : Type*} [Fintype N] (D : N → Set (Fin a → Bool))
    [∀ n, DecidablePred (· ∈ D n)] (hD : Pairwise (Disjoint on D))
    (v : EuclideanSpace ℂ (Fin (a + b) → Bool)) :
    ∑ n, ‖inSlice (b := b) (D n) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  simp only [norm_inSlice_sq]
  rw [sum_comm, EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun z _ => ?_
  by_cases h : ∃ n, BitString.fstBits z ∈ D n
  · obtain ⟨n, hn⟩ := h
    rw [sum_eq_single n]
    · simp [hn]
    · intro n' _ hn'
      have hn' : BitString.fstBits z ∉ D n' := fun h' => Set.disjoint_left.mp (hD hn') h' hn
      simp [hn']
    · simp
  · rw [sum_eq_zero fun n _ => by simp [not_exists.mp h n]]
    positivity

variable {f g : (Fin a → Bool) → Fin b → Bool}

/-- If `f` and `g` agree off `D`, the difference of their gates factors through the query slice of
`D`. -/
theorem xorGate_sub_apply_inSlice {D : Set (Fin a → Bool)} [DecidablePred (· ∈ D)]
    (hD : ∀ x ∉ D, f x = g x) (v : EuclideanSpace ℂ (Fin (a + b) → Bool)) :
    ((xorGate f : Op (a + b)) - (xorGate g : Op (a + b))).toEuclideanLin (inSlice D v) =
      ((xorGate f : Op (a + b)) - (xorGate g : Op (a + b))).toEuclideanLin v := by
  ext z
  simp only [map_sub, LinearMap.sub_apply, WithLp.ofLp_sub, Pi.sub_apply,
    xorGate_toEuclideanLin_apply, inSlice_apply, fstBits_xorPerm]
  split_ifs with h
  · rfl
  · rw [xorPerm_eq_of_eq (hD _ h), sub_self, sub_self]

/-- If `f` and `g` agree off `D`, their gates differ on `v` by at most twice the query slice of
`D`. -/
theorem norm_xorGate_sub_apply_le {D : Set (Fin a → Bool)} [DecidablePred (· ∈ D)]
    (hD : ∀ x ∉ D, f x = g x) (v : EuclideanSpace ℂ (Fin (a + b) → Bool)) :
    ‖((xorGate f : Op (a + b)) - (xorGate g : Op (a + b))).toEuclideanLin v‖ ≤
      2 * ‖inSlice D v‖ := by
  rw [← xorGate_sub_apply_inSlice hD, map_sub, LinearMap.sub_apply, two_mul]
  refine (norm_sub_le _ _).trans_eq ?_
  exact congrArg₂ (· + ·) ((unitaryEquiv (xorGate f)).norm_map _)
    ((unitaryEquiv (xorGate g)).norm_map _)

/-! ### Families of operators with bounded total energy -/

/-- **The energy of a disjoint family of changes**: if `g n` differs from `f` only on `D n`, and
the sets `D n` are pairwise disjoint, then `∑ n, ‖(O_{g n} - O_f) v‖² ≤ 4 ‖v‖²`. -/
theorem sum_norm_sq_xorGate_sub_le {N : Type*} [Fintype N] (f : (Fin a → Bool) → Fin b → Bool)
    (g : N → (Fin a → Bool) → Fin b → Bool) (D : N → Set (Fin a → Bool))
    (hD : Pairwise (Disjoint on D)) (hg : ∀ n, ∀ x ∉ D n, g n x = f x) :
    SumSqBound (fun n => (xorGate (g n) : Op (a + b)) - (xorGate f : Op (a + b))) 2 := by
  classical
  intro v
  calc
    _ ≤ ∑ n, (2 * ‖inSlice (b := b) (D n) v‖) ^ 2 :=
      sum_le_sum fun n _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_xorGate_sub_apply_le (hg n) v) 2
    _ = 2 ^ 2 * ∑ n, ‖inSlice (b := b) (D n) v‖ ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun n _ => mul_pow _ _ _
    _ ≤ 2 ^ 2 * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_norm_inSlice_sq_le D hD v) (by positivity)

/-- **Single-point changes**: changing `f` at one point `x` to `w x`, for each `x` in turn, gives
`∑ x, ‖(O_{f[x ↦ w x]} - O_f) v‖² ≤ 4 ‖v‖²`. -/
theorem sum_norm_sq_xorGate_update_sub_le (f w : (Fin a → Bool) → Fin b → Bool) :
    SumSqBound
      (fun x => (xorGate (update f x (w x)) : Op (a + b)) -
        (xorGate f : Op (a + b))) 2 :=
  sum_norm_sq_xorGate_sub_le f _ (fun x => {x})
    (fun _ _ h => Set.disjoint_singleton.mpr h)
    (fun _ _ hx => Function.update_of_ne hx _ _)

/-- **The placed XOR oracle**: if `g n` differs from `f` only on `D n`, and the sets `D n` are
pairwise disjoint, then placing the gates on the wires `e`, next to a reference system, gives
`∑ n, ‖(O_{g n}[e] - O_f[e]) ⊗ 1) φ‖² ≤ 2² ‖φ‖²`. -/
theorem sum_norm_sq_place_xorGate_sub_kronecker_le {N : Type*} [Fintype N] {m : ℕ}
    (f : (Fin a → Bool) → Fin b → Bool) (g : N → (Fin a → Bool) → Fin b → Bool)
    (D : N → Set (Fin a → Bool)) (hD : Pairwise (Disjoint on D))
    (hg : ∀ n, ∀ x ∉ D n, g n x = f x) (e : Fin (a + b) ↪ Fin m) (Ref : Type*) [Fintype Ref]
    [DecidableEq Ref] :
    ∀ φ : EuclideanSpace ℂ ((Fin m → Bool) × Ref),
      ∑ n, ‖(((place e (xorGate (g n)) : Op m) -
        (place e (xorGate f) : Op m)) ⊗ₖ (1 : Matrix Ref Ref ℂ)).toEuclideanLin φ‖ ^ 2 ≤
        2 ^ 2 * ‖φ‖ ^ 2 :=
  sum_norm_sq_place_sub_kronecker_le (sum_norm_sq_xorGate_sub_le f g D hD hg) e Ref

end Cslib.Quantum
