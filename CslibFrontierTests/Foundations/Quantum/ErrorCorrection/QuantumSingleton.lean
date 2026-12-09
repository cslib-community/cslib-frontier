/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.ErrorCorrection.QuantumSingleton
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Client Witnesses for `QuantumSingleton`

Concrete finite-dimensional witnesses exercising `weylHeisenberg`, `card_errorWeight_le`,
`quantum_singleton_bound`, `quantum_singleton_bound_lt`, and `erasureKraus_isCPTP`.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.ErrorCorrection.QuantumSingleton

open Cslib.Quantum.ErrorCorrection Matrix

/-- Concrete qubit Weyl-Heisenberg operators `X` and `Z` are unitary, match Pauli entries, and
satisfy `X Z = - Z X` (`weylHeisenberg_q2_*`). -/
theorem weylHeisenberg_qubit_witness :
    weylHeisenberg 2 0 0 ∈ unitaryGroup (Fin 2) ℂ ∧
      weylHeisenberg 2 1 0 0 1 = 1 ∧
      weylHeisenberg 2 0 1 1 1 = -1 ∧
      weylHeisenberg 2 1 0 * weylHeisenberg 2 0 1 =
        -(weylHeisenberg 2 0 1 * weylHeisenberg 2 1 0) := by
  refine ⟨weylHeisenberg_mem_unitaryGroup 2 0 0, ?_, ?_, ?_⟩
  · simp [weylHeisenberg_q2_one_zero]
  · simp [weylHeisenberg_q2_zero_one]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weylHeisenberg_q2_one_zero, weylHeisenberg_q2_zero_one, Matrix.mul_apply]

/-- Concrete Hamming-ball volume on `n = 5` qubits of radius `t = 1`: `1 + 3 * 5 = 16`. -/
theorem card_errorWeight_le_five_qubit :
    (Finset.univ.filter fun σ : Fin 5 → Fin 2 × Fin 2 => errorWeight σ ≤ 1).card = 16 := by
  rw [card_errorWeight_le 5 2 1]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- Non-trivial Quantum Singleton obstruction: no `2`-qubit code of distance `3` can encode more
than a `1`-dimensional subspace (`2 < 2 * (3 - 1)` forces `codeDim P ≤ 1`), while the trivial
`[[1, 2, 1]]` code satisfies `codeDim 1 = 2 ≤ 2 ^ (1 - 2 * (1 - 1))`. -/
theorem quantum_singleton_concrete_witnesses :
    (∀ P : QuditOp 2 2, IsCodeProjector P → HasDistance P 3 → codeDim P ≤ 1) ∧
      codeDim (1 : QuditOp 1 2) ≤ 2 ^ (1 - 2 * (1 - 1)) := by
  refine ⟨fun P hP hd => quantum_singleton_bound_lt hP hd (by norm_num) (by norm_num), ?_⟩
  have hP : IsCodeProjector (1 : QuditOp 1 2) := ⟨isHermitian_one, Matrix.one_mul 1⟩
  have hd : HasDistance (1 : QuditOp 1 2) 1 := by
    intro S hS E hE
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rcases hE with ⟨A, rfl⟩
    subst hS0
    refine ⟨A (fun i => False.elim (Finset.notMem_empty i.val i.property))
      (fun i => False.elim (Finset.notMem_empty i.val i.property)), ?_⟩
    ext x y
    simp only [Matrix.one_mul, Matrix.mul_one, liftOp_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Finset.notMem_empty, not_false_eq_true, forall_true_left]
    by_cases hxy : x = y
    · subst hxy
      simp [Subsingleton.elim (fun i : (∅ : Finset (Fin 1)) => x i.val)
        (fun i => False.elim (Finset.notMem_empty i.val i.property))]
    · have hne : ¬ ∀ i : Fin 1, x i = y i := fun h => hxy (funext h)
      simp [hxy, hne]
  exact quantum_singleton_bound hP hd (by norm_num)

/-- The single-qubit erasure channel on wire `0` of a `2`-qubit register is CPTP. -/
theorem erasureKraus_two_qubit_isCPTP :
    IsCPTP (erasureKraus (n := 2) (q := 2) {0}) :=
  erasureKraus_isCPTP (by norm_num) {0}

end CslibFrontierTests.Foundations.Quantum.ErrorCorrection.QuantumSingleton
