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

Concrete orthogonality and boundary checks for `reflectGate`, `phaseState`, `plantReflection`,
`IsReflectionOracle`, and `unitaryMarkedLanguage`.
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

end CslibFrontierTests.OracleQMAReflection
