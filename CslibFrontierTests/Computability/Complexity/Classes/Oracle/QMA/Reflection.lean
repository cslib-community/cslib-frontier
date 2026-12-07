/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Reflection

/-!
# Tests for `Reflection`

Concrete checks for `reflectGate`, `phaseState`, `plantReflection`, `IsReflectionOracle`,
`unitaryMarkedLanguage`, `registerSlice`, `queryWeight`, and
`exists_querySteps_sq_acceptProb_plantReflection_sub_le`.
-/

public section

namespace CslibFrontierTests.OracleQMAReflection

open Cslib.Quantum

/-- Constant `0` 1-qubit phase state `|+⟩`. -/
@[expose] noncomputable def constPhase : Qubits 1 := phaseState (fun _ => false)

/-- Parity 1-qubit phase state `|-⟩`. -/
@[expose] noncomputable def parityPhase : Qubits 1 := phaseState (fun x => x 0)

private theorem inner_constPhase_parityPhase : inner ℂ constPhase parityPhase = 0 := by
  simp only [constPhase, parityPhase, PiLp.inner_apply, RCLike.inner_apply', phaseState_apply,
    Bool.false_eq_true, ↓reduceIte, mul_one]
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, funext_iff,
      Fin.forall_fin_one, true_iff]
    cases f 0 <;> simp
  rw [huniv, Finset.sum_pair (by decide)]
  simp only [↓reduceIte, Bool.false_eq_true, mul_neg, mul_one]
  ring

example : ‖constPhase‖ = 1 := norm_phaseState _

example : (reflectGate constPhase (norm_phaseState _))⁻¹ =
    reflectGate constPhase (norm_phaseState _) :=
  reflectGate_inv _ _

example : reflectGate constPhase (norm_phaseState _) ≠ 1 :=
  reflectGate_ne_one _ _

example : unitaryEquiv (reflectGate constPhase (norm_phaseState _)) constPhase = -constPhase :=
  unitaryEquiv_reflectGate_self _ _

example : unitaryEquiv (reflectGate constPhase (norm_phaseState _)) parityPhase = parityPhase :=
  unitaryEquiv_reflectGate_of_inner_eq_zero (norm_phaseState _) inner_constPhase_parityPhase

example : IsReflectionOracle (plantReflection (fun _ => 1) 1 constPhase (norm_phaseState _)) := by
  intro n
  by_cases hn : n = 1
  · subst hn
    exact Or.inr ⟨constPhase, norm_phaseState _, plantReflection_self _ _ _ _⟩
  · exact Or.inl (plantReflection_ne _ _ _ hn)

example : [true] ∈
    unitaryMarkedLanguage (plantReflection (fun _ => 1) 1 constPhase (norm_phaseState _)) :=
  ⟨1, le_rfl, rfl, by
    rw [plantReflection_self (fun _ => 1) 1 constPhase (norm_phaseState _)]
    exact reflectGate_ne_one _ _⟩

example : [true, true] ∉
    unitaryMarkedLanguage (plantReflection (fun _ => 1) 1 constPhase (norm_phaseState _)) := by
  rintro ⟨n, _, hx, hne⟩
  have hn : n = 2 := by simpa using (congrArg List.length hx).symm
  subst hn
  exact hne (plantReflection_ne _ _ _ (by decide))

example (A : Fin 1 ↪ Fin 2) (φ : Qubits 2) :
    ∑ r : {j // ¬∃ i, A i = j} → Bool, ‖registerSlice A φ r‖ ^ 2 = ‖φ‖ ^ 2 :=
  sum_norm_sq_registerSlice A φ

example (φ₀ : Qubits 1) (hφ₀ : ‖φ₀‖ = 1) :
    let qCircuit : UnitaryOracleCircuit := [.query ⟨false, none, [0]⟩]
    ∃ (A : Fin (UnitaryOracleCircuit.queryCountAt 1 qCircuit) → (Fin 1 ↪ Fin 1))
      (φ : Fin (UnitaryOracleCircuit.queryCountAt 1 qCircuit) → Qubits 1),
      (∀ t, ‖φ t‖ = 1) ∧
      ∀ (ψ : Qubits 1) (hψ : ‖ψ‖ = 1),
        (measureProb
            ((UnitaryOracleCircuit.toCircuit 1 (plantReflection (fun _ => 1) 1 ψ hψ) qCircuit).eval
              φ₀) (accepting 1) -
          measureProb ((UnitaryOracleCircuit.toCircuit 1 (fun _ => 1) qCircuit).eval φ₀)
            (accepting 1)) ^ 2 ≤
          4 * (UnitaryOracleCircuit.queryCountAt 1 qCircuit : ℝ) *
            ∑ t : Fin (UnitaryOracleCircuit.queryCountAt 1 qCircuit), queryWeight (A t) ψ (φ t) :=
  exists_querySteps_sq_acceptProb_plantReflection_sub_le (V := fun _ => 1) rfl
    [.query ⟨false, none, [0]⟩]
    (fun g hg => by
      rw [List.mem_singleton.mp hg]
      exact ⟨by decide, by decide, fun _ h => by cases h⟩)
    φ₀ hφ₀

end CslibFrontierTests.OracleQMAReflection
