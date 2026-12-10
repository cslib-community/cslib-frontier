/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.AlgebrizationNonUniform.ExpClass

/-!
# Tests for `Oracle.AlgebrizationNonUniform.ExpClass`

Strict `module` tests exercising `IsOraclePolyExpTimeOn`, `EXPWithOracle`, `IsExpVerifier`,
`NEXPWithOracle`, and their inclusions on concrete instances and extension oracles.
-/

public section

namespace CslibFrontierTests.AlgebrizationNonUniform.ExpClass

open Cslib.Complexity Cslib.Probability _root_.Turing.MultiTapeTM

/-- Concrete non-vacuity of `IsExpVerifier`: the constant verifier `true` accepts `Set.univ` with
exponential certificates of length `2 ^ 0 = 1`, while `false` accepts `∅`. -/
example : IsExpVerifier encBits 0 (fun _ => true) Set.univ ∧
    IsExpVerifier encBits 0 (fun _ => false) ∅ := by
  refine ⟨fun _ => ⟨fun _ => ⟨[false], by simp, rfl⟩, fun _ => Set.mem_univ _⟩,
    fun _ => ⟨fun h => h.elim, fun ⟨_, _, h⟩ => Bool.false_ne_true h⟩⟩

/-- Concrete non-vacuity of `EXPWithOracle` and `NEXPWithOracle` via the `P → EXP → EXP^A → NEXP^A`
chain on `∅`. -/
example (A : Set (List Bool)) :
    (∅ : Set (List Bool)) ∈ EXPWithOracle A encBits ∧
    (∅ : Set (List Bool)) ∈ NEXPWithOracle A encBits := by
  have hEXP : (∅ : Set (List Bool)) ∈ EXP encBits := P_subset_EXP empty_mem_P
  have hEXPA : (∅ : Set (List Bool)) ∈ EXPWithOracle A encBits :=
    EXP_subset_EXPWithOracle A encBits hEXP
  exact ⟨hEXPA, EXPWithOracle_subset_NEXPWithOracle A encBits hEXPA⟩

/-- `E^A ⊆ EXP^A`, `NP^A ⊆ NEXP^A`, and `NEXP ⊆ NEXP^A` on concrete languages. -/
example (A : Set (List Bool)) :
    (Set.univ : Set (List Bool)) ∈ EXPWithOracle A encBits ∧
    (∅ : Set (List Bool)) ∈ NEXPWithOracle A encBits := by
  have hunivE : (Set.univ : Set (List Bool)) ∈ EWithOracle A encBits :=
    E_subset_EWithOracle A encBits (P_subset_E univ_mem_P)
  have hemptyNEXP : (∅ : Set (List Bool)) ∈ NEXP encBits :=
    NP_subset_NEXP (P_subset_NP empty_mem_P)
  exact ⟨EWithOracle_subset_EXPWithOracle A encBits hunivE,
    NEXP_subset_NEXPWithOracle A encBits hemptyNEXP⟩

/-- Concrete oracle substitution and extension-oracle lifting for `NEXPWithOracle` using the
multilinear extension `ExtensionOracle.multilinear A`. -/
example (A : Set (List Bool)) (ν : FieldNaming) :
    (∅ : Set (List Bool)) ∈
      NEXPWithOracle ((ExtensionOracle.multilinear A).language ν) encBits := by
  have hNP : (∅ : Set (List Bool)) ∈ NPWithOracle A encBits :=
    NP_subset_NPWithOracle A encBits (P_subset_NP empty_mem_P)
  exact (ExtensionOracle.multilinear A).NEXPWithOracle_subset_language ν encBits
    (NPWithOracle_subset_NEXPWithOracle A encBits hNP)

/-- Concrete `NEXPWithOracle_subset_of_mem_PWithOracle` lifting from `∅ ∈ P^A`. -/
example (A : Set (List Bool)) :
    (∅ : Set (List Bool)) ∈ NEXPWithOracle A encBits :=
  NEXPWithOracle_subset_of_mem_PWithOracle (P_subset_PWithOracle A encBits empty_mem_P) encBits
    (NEXP_subset_NEXPWithOracle ∅ encBits (EXP_subset_NEXP (P_subset_EXP empty_mem_P)))

end CslibFrontierTests.AlgebrizationNonUniform.ExpClass
