/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.PermutationOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Tests for `PermutationOracle`

Concrete strict-`module` boundary checks for in-place permutation oracles (`IsPermutationOracle`,
`plantPerm`), forward-only query predicates (`UnitaryOracleCircuit.IsForwardOnly`,
`UniformUnitaryOracleVerifierFamily.isForwardOnly_decohereWitness`), and distributional
permutation oracle planting (`DistPermOracle.plant`, `expectedAcceptProb_plant_of_gt`).
-/

namespace CslibFrontierTests.OracleQMAPermutationOracle

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

/-- Concrete positive and negative checks for `UnitaryOracleCircuit.IsForwardOnly`. -/
example : UnitaryOracleCircuit.IsForwardOnly [.query ⟨false, some 0, [1, 2]⟩] := by
  intro q hq
  simp only [List.mem_singleton, UnitaryOracleGateCode.query.injEq] at hq
  rw [hq]

example : ¬UnitaryOracleCircuit.IsForwardOnly [.query ⟨true, none, [0]⟩] := by
  intro h
  have := h ⟨true, none, [0]⟩ (List.mem_singleton_self _)
  simp at this

/-- Minimal forward-only verifier that performs no queries and measures qubit `0`. -/
public def trivialForwardVerifier : UniformUnitaryOracleVerifierFamily where
  description ℓ := ⟨ℓ + 1, 0, []⟩
  computableInPolyTime_description := by
    open scoped UnitaryOracleCircuitDescription in
    fun_prop
  wellFormed ℓ := ⟨Nat.succ_pos ℓ, Nat.le_succ ℓ, fun _ h => by simp at h⟩

/-- Concrete forward-only check and preservation under `decohereWitness`. -/
example : trivialForwardVerifier.IsForwardOnly ∧
    trivialForwardVerifier.decohereWitness.IsForwardOnly := by
  have hfwd : trivialForwardVerifier.IsForwardOnly := fun _ _ hq => by
    simp [trivialForwardVerifier] at hq
  exact ⟨hfwd, trivialForwardVerifier.isForwardOnly_decohereWitness hfwd⟩

/-- Concrete `DistPermOracle.plant` off-arity invariance and singleton realization on
`trivialForwardVerifier`. -/
example (σ : (k : ℕ) → Equiv.Perm (Fin k → Bool))
    (S : Finset (Equiv.Perm (Fin 1 → Bool))) (hS : S.Nonempty) (x : List Bool) :
    trivialForwardVerifier.expectedAcceptProb ((DistPermOracle.singleton σ).plant 1 S hS) x
        (ket fun _ => false) =
      trivialForwardVerifier.acceptProb (ofPermFamily σ) x (ket fun _ => false) := by
  rw [trivialForwardVerifier.expectedAcceptProb_plant_of_gt (DistPermOracle.singleton σ) x
      (by simp [trivialForwardVerifier, UnitaryOracleCircuit.maxQueryArity]) S hS,
    trivialForwardVerifier.expectedAcceptProb_singleton]

/-- Concrete chaining of forward-only inclusions and involutive collapse on a classical language
oracle. -/
example (A : Set (List Bool)) :
    ForwardBQPWithUnitaryOracle (languageUnitaryOracle A) encBits ⊆
      QMAWithUnitaryOracle (languageUnitaryOracle A) encBits := by
  rw [← ForwardQMAWithUnitaryOracle_eq_QMAWithUnitaryOracle_of_involutive
    (languageUnitaryOracle_inv A) encBits]
  exact (ForwardBQPWithUnitaryOracle_subset_ForwardQCMAWithUnitaryOracle _ _).trans
    (ForwardQCMAWithUnitaryOracle_subset_ForwardQMAWithUnitaryOracle _ _)

end CslibFrontierTests.OracleQMAPermutationOracle
