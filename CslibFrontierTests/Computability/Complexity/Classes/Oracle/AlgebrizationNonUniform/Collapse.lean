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

/-- Combining `exists_NEXPWithOracle_extension_subset_PPolyOracle` with the `E^O ⊆ EXP^O ⊆ NEXP^O`
inclusions collapses `E^{E.language ν}` and `EXP^{E.language ν}` into `PPolyOracle A`. -/
example :
    ∃ (A : Language Bool) (E : ExtensionOracle A 2), ∀ ν : FieldNaming,
      ∀ L : Language Bool,
        ((L : Set (List Bool)) ∈ EWithOracle (E.language ν) encBits ∨
          (L : Set (List Bool)) ∈ EXPWithOracle (E.language ν) encBits) →
        L ∈ PPolyOracle A ∧ L ∈ PPolyOracle (E.language ν) := by
  obtain ⟨A, E, h⟩ := exists_NEXPWithOracle_extension_subset_PPolyOracle
  refine ⟨A, E, fun ν L hL => h ν L ?_⟩
  rcases hL with hE | hEXP
  · exact EXPWithOracle_subset_NEXPWithOracle _ _ (EWithOracle_subset_EXPWithOracle _ _ hE)
  · exact EXPWithOracle_subset_NEXPWithOracle _ _ hEXP

end CslibFrontierTests.AlgebrizationNonUniform.Collapse
