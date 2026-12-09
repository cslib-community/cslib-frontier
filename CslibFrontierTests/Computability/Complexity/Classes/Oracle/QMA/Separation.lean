/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Separation

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Separation`

Concrete non-vacuous checks for a planted rank-1 reflection oracle (membership and non-membership in
`unitaryMarkedLanguage`, `IsReflectionOracle`, and `QMA^U` membership) together with the
Aaronson–Kuperberg separating witness `∃ U L, L ∈ QMA^U ∧ L ∉ QCMA^U`.
-/

public section

namespace CslibTests.Complexity.QMA.Separation

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

/-- Concrete reflection oracle planting a single rank-1 phase-state reflection at arity `1`. -/
noncomputable def plantedOracle : UnitaryOracle :=
  plantReflection (fun _ => 1) 1 (phaseState fun _ => false) (norm_phaseState _)

private theorem isReflectionOracle_plantedOracle : IsReflectionOracle plantedOracle := by
  intro n
  by_cases h : n = 1
  · subst h
    exact Or.inr ⟨phaseState fun _ => false, norm_phaseState _, plantReflection_self ..⟩
  · exact Or.inl (plantReflection_ne (fun _ => 1) _ _ h)

example : [true] ∈ unitaryMarkedLanguage plantedOracle :=
  ⟨1, le_rfl, rfl, by
    rw [plantedOracle, plantReflection_self]
    exact reflectGate_ne_one _ _⟩

example : [false] ∉ unitaryMarkedLanguage plantedOracle := by
  rintro ⟨n, hn, hxeq, _⟩
  cases n with
  | zero => omega
  | succ k =>
    rw [List.replicate_succ] at hxeq
    exact Bool.false_ne_true (List.cons.inj hxeq).1

example : [] ∉ unitaryMarkedLanguage plantedOracle := by
  rintro ⟨n, hn, hxeq, _⟩
  have hlen := congrArg List.length hxeq
  simp only [List.length_nil, List.length_replicate] at hlen
  omega

example : [true, true] ∉ unitaryMarkedLanguage plantedOracle := by
  rintro ⟨n, _, hxeq, hne⟩
  have hlen := congrArg List.length hxeq
  simp only [List.length_cons, List.length_nil, List.length_replicate] at hlen
  subst hlen
  exact hne (plantReflection_ne (fun _ => 1) _ _ (by omega))

example : unitaryMarkedLanguage plantedOracle ∈ QMAWithUnitaryOracle plantedOracle encBits :=
  unitaryMarkedLanguage_mem_QMAWithUnitaryOracle isReflectionOracle_plantedOracle

example : ∃ (U : UnitaryOracle) (L : Set (List Bool)),
    L ∈ QMAWithUnitaryOracle U encBits ∧ L ∉ QCMAWithUnitaryOracle U encBits := by
  obtain ⟨U, hU, hnot⟩ :=
    exists_isReflectionOracle_unitaryMarkedLanguage_notMem_QCMAWithUnitaryOracle
  exact ⟨U, unitaryMarkedLanguage U, unitaryMarkedLanguage_mem_QMAWithUnitaryOracle hU, hnot⟩

end CslibTests.Complexity.QMA.Separation
