/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Oracle.AlgebrizationNonUniform
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure

/-!
# Tests for non-uniform `NP` and `NEXP` algebrization barriers

Checks `ExtensionOracle.PPolyOracle_subset_language`,
`ExtensionOracle.NEXPWithOracle_subset_language`,
`exists_NPWithOracle_extension_subset_PPolyOracle`,
`exists_NEXPWithOracle_extension_singleQuery_circuits`, and
`exists_NEXPWithOracle_extension_subset_PPolyOracle`, including concrete non-vacuous witnesses.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.AlgebrizationNonUniform

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity _root_.Turing.MultiTapeTM

/-- Non-vacuity of the `NP^{Ã} ⊆ P^A/poly` collapse: the extension language itself satisfies the
premise and collapses into both `PPolyOracle A` and `PPolyOracle (E.language ν)`. -/
example : ∃ (A : Language Bool) (E : ExtensionOracle A 1), ∀ ν : FieldNaming,
    (E.language ν : Language Bool) ∈ PPolyOracle A ∧
      (E.language ν : Language Bool) ∈ PPolyOracle (E.language ν) := by
  obtain ⟨A, E, h⟩ := exists_NPWithOracle_extension_subset_PPolyOracle
  exact ⟨A, E, fun ν =>
    h ν (E.language ν) (PWithOracle_subset_NPWithOracle _ _ (mem_PWithOracle_self _))⟩

/-- `exists_NEXPWithOracle_extension_subset_PPolyOracle` specializes immediately to `EXP` and `E`
relative to `E.language ν`. -/
example : ∃ (A : Language Bool) (E : ExtensionOracle A 2), ∀ ν : FieldNaming,
    ∀ L : Language Bool, (L : Set (List Bool)) ∈ EXPWithOracle (E.language ν) encBits →
      L ∈ PPolyOracle A ∧ L ∈ PPolyOracle (E.language ν) := by
  obtain ⟨A, E, h⟩ := exists_NEXPWithOracle_extension_subset_PPolyOracle
  exact ⟨A, E, fun ν L hL => h ν L (EXPWithOracle_subset_NEXPWithOracle _ _ hL)⟩

/-- Non-vacuity of the `NEXP^{Ã} ⊆ P^A/poly` collapse on `E.language ν` and `A` itself. -/
example : ∃ (A : Language Bool) (E : ExtensionOracle A 2), ∀ ν : FieldNaming,
    A ∈ PPolyOracle A ∧ (E.language ν : Language Bool) ∈ PPolyOracle A := by
  obtain ⟨A, E, h⟩ := exists_NEXPWithOracle_extension_subset_PPolyOracle
  refine ⟨A, E, fun ν => ⟨?_, ?_⟩⟩
  · have hA_nexp : (A : Set (List Bool)) ∈ NEXPWithOracle (E.language ν) encBits :=
      E.NEXPWithOracle_subset_language ν encBits
        (NPWithOracle_subset_NEXPWithOracle _ _
          (PWithOracle_subset_NPWithOracle _ _ (mem_PWithOracle_self _)))
    exact (h ν A hA_nexp).1
  · exact (h ν (E.language ν)
      (NPWithOracle_subset_NEXPWithOracle _ _
        (PWithOracle_subset_NPWithOracle _ _ (mem_PWithOracle_self _)))).1

/-- Single-query-layer circuit witness compiles directly on `E.language ν`. -/
example : ∃ (A : Language Bool) (E : ExtensionOracle A 2), ∀ ν : FieldNaming,
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
      ∀ n : ℕ, ∃ (q : ℕ) (src : Fin 1 → Fin q → Source n), q ≤ s n ∧
        ((queryLayer src).comp (constLayer n)).Computes (oracleInterpretation A)
          (single (Language.slice (E.language ν) n)) := by
  obtain ⟨A, E, h⟩ := exists_NEXPWithOracle_extension_singleQuery_circuits
  exact ⟨A, E, fun ν =>
    h ν (E.language ν)
      (NPWithOracle_subset_NEXPWithOracle _ _
        (PWithOracle_subset_NPWithOracle _ _ (mem_PWithOracle_self _)))⟩

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.AlgebrizationNonUniform
