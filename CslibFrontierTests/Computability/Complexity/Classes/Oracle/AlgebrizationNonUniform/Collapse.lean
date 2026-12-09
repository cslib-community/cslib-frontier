/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.AlgebrizationNonUniform.Collapse
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure

/-!
# Tests for `Oracle.AlgebrizationNonUniform.Collapse`

Strict `module` tests exercising `exists_NEXPWithOracle_extension_singleQuery_circuits` and
`exists_NEXPWithOracle_extension_subset_PPolyOracle` (together with `EXP` and `E` inclusions)
on concrete languages and field namings.
-/

public section

namespace CslibFrontierTests.AlgebrizationNonUniform.Collapse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Probability
  _root_.Turing.MultiTapeTM

/-- Concrete instantiation of the single-query-layer circuit witness on `E.language ν` (which lies
in `NEXP^{E.language ν}`) for every field naming `ν`. -/
example :
    ∃ (A : Language Bool) (E : ExtensionOracle A 2), ∀ ν : FieldNaming,
      ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
        ∀ n : ℕ, ∃ (q : ℕ) (src : Fin 1 → Fin q → Source n),
          q ≤ s n ∧
          ((queryLayer src).comp (constLayer n)).Computes
            (oracleInterpretation A) (single (Language.slice (E.language ν) n)) := by
  obtain ⟨A, E, h⟩ := exists_NEXPWithOracle_extension_singleQuery_circuits
  refine ⟨A, E, fun ν => h ν (E.language ν) ?_⟩
  exact NPWithOracle_subset_NEXPWithOracle (E.language ν) encBits
    (PWithOracle_subset_NPWithOracle (E.language ν) encBits (mem_PWithOracle_self (E.language ν)))

/-- Applying `exists_NEXPWithOracle_extension_subset_PPolyOracle` directly to the oracle language
`E.language ν` itself shows `(E.language ν) ∈ PPolyOracle A` under every naming `ν`. -/
example :
    ∃ (A : Language Bool) (E : ExtensionOracle A 2), ∀ ν : FieldNaming,
      (E.language ν : Language Bool) ∈ PPolyOracle A ∧
      (E.language ν : Language Bool) ∈ PPolyOracle (E.language ν) := by
  obtain ⟨A, E, h⟩ := exists_NEXPWithOracle_extension_subset_PPolyOracle
  refine ⟨A, E, fun ν => h ν (E.language ν) ?_⟩
  exact NPWithOracle_subset_NEXPWithOracle (E.language ν) encBits
    (PWithOracle_subset_NPWithOracle (E.language ν) encBits (mem_PWithOracle_self (E.language ν)))

/-- Concrete instantiations of `exists_NEXPWithOracle_extension_subset_PPolyOracle` via `EXP` and
`E` inclusions on `∅` and `Set.univ`. -/
example :
    ∃ (A : Language Bool) (E : ExtensionOracle A 2), ∀ ν : FieldNaming,
      (0 : Language Bool) ∈ PPolyOracle A ∧
      (0 : Language Bool) ∈ PPolyOracle (E.language ν) ∧
      (Set.univ : Language Bool) ∈ PPolyOracle A ∧
      (Set.univ : Language Bool) ∈ PPolyOracle (E.language ν) := by
  obtain ⟨A, E, h⟩ := exists_NEXPWithOracle_extension_subset_PPolyOracle
  refine ⟨A, E, fun ν => ?_⟩
  have h0 := h ν 0 (EXPWithOracle_subset_NEXPWithOracle (E.language ν) encBits
    (EXP_subset_EXPWithOracle (E.language ν) encBits (P_subset_EXP empty_mem_P)))
  have h1 := h ν (Set.univ : Language Bool)
    (EXPWithOracle_subset_NEXPWithOracle (E.language ν) encBits
      (EWithOracle_subset_EXPWithOracle (E.language ν) encBits
        (E_subset_EWithOracle (E.language ν) encBits (P_subset_E univ_mem_P))))
  exact ⟨h0.1, h0.2, h1.1, h1.2⟩

end CslibFrontierTests.AlgebrizationNonUniform.Collapse
