/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Run

/-!
# Measuring a routed quantum query

The caller prepares address one and answer zero. It queries coherently with address zero
masked, measures the answer wire, and compares the measurement with a classical read at one.
-/

public section

namespace CslibFrontierTests.Crypto.UCQuantumRoutedOracle

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
  Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle Cslib.Quantum.CompressedOracle

/-- Decode the one-bit address. -/
def addr (c : Fin 1 → Bool) : Option Bool := some (c 0)

/-- Encode each Boolean table entry in one bit. -/
def enc (_ : Bool) : Bool ↪ (Fin 1 → Bool) :=
  ⟨fun v _ => v, fun _ _ h => congrFun h 0⟩

/-- Both addresses carry a Boolean value. -/
abbrev Values (_ : Bool) := Bool

/-- A query borrows the two wires for the address and answer. -/
abbrev Ports := QPorts (Fin 2) (Port.Lend (X := Bool) 1 1) (Port.Reply Values)

/-- The answer wire of the caller. -/
def response : Fin 1 ↪ Fin 2 := ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Compare the answer wire of a coherent query with a classical read at one. -/
noncomputable def probe : ProbOracleComp Ports Bool := do
  let _ ← ProbOracleComp.query (spec := Ports)
    (.inr ⟨.query (!·), Function.Embedding.refl _⟩)
  let x ← ProbOracleComp.query (spec := Ports)
    (.inl ⟨1, response, .measure⟩)
  let a ← ProbOracleComp.query (spec := Ports) (.inr ⟨.read true, Function.Embedding.ofIsEmpty⟩)
  return x 0 == a

/-- The masked query preserves the address and adds the entry at one on the active branch. -/
def answer (T : Bool → Bool) (c : Fin 1 → Bool) : Fin 1 → Bool :=
  fun _ => c 0 && T true

private theorem tableResponse (T : Bool → Bool) :
    ((TableRO Values addr enc).host (Fin 2)).runFrom probe T = (do
      let _ ← ProbOracleComp.query (spec := ClosedPorts (Fin 2 ⊕ Empty))
        (.inl ⟨2, Function.Embedding.inl, .unitary (xorGate (answer T))⟩)
      let x ← ProbOracleComp.query (spec := ClosedPorts (Fin 2 ⊕ Empty))
        (.inl ⟨1, response.trans Function.Embedding.inl, .measure⟩)
      return (x 0 == T true, T)) := by
  have h : typedTableAnswer enc (routedAddr addr (!·)) T = answer T := by
    funext c j
    rw [typedTableAnswer_routedAddr]
    change _ = (c 0 && T true)
    cases hc : c 0 <;> simp [addr, hc]
    rfl
  rw [← h]
  rfl

/-- From address one and answer zero, the measured answer agrees with the read with certainty. -/
theorem compressedResponse :
    (CompressedRO Values addr enc).run probe (basis ![true, false]) = PMF.pure true := by
  rw [run_compressed_eq_table, QMachine.run_eq_bind]
  suffices ∀ T : Bool → Bool, (ProbOracleComp.runWith (closedHandler (Fin 2 ⊕ Empty))
      (Prod.fst <$> ((TableRO Values addr enc).host (Fin 2)).runFrom probe T)
      (zeroExtend (basis ![true, false]) (Wires.card Empty))).map Prod.fst = PMF.pure true by
    simp_rw [this]
    simp
  intro T
  rw [tableResponse, zeroExtend_basis]
  simp only [map_bind, map_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, closedHandler_unitary, closedHandler_measure, PMF.pure_bind]
  let w := Function.Embedding.inl.trans (Wires.equiv (W := Fin 2 ⊕ Empty)).toEmbedding
  have gate : (basis (zeroIndex 0 ![true, false])).evolve (place w (xorGate (answer T))) =
      basis ![true, T true] := by
    have hg : xorGate (answer T) = Gate.ofPerm (xorPerm (answer T)) := by
      apply Subtype.ext
      ext y z
      exact (xorGate_apply _ _ _).trans (Gate.ofPerm_apply _ _ _).symm
    rw [hg]
    apply evolve_basis_ofPerm w (xorPerm (answer T))
    · intro i
      rw [xorPerm_apply]
      fin_cases i
      · rfl
      · change T true = false + (true && T true)
        cases T true <;> rfl
    · intro j hj
      fin_cases j
      · exact (hj ⟨0, rfl⟩).elim
      · exact (hj ⟨1, rfl⟩).elim
  erw [gate, measure_basis]
  simp only [PMF.pure_bind, PMF.pure_map]
  change PMF.pure (T true == T true) = _
  simp

end CslibFrontierTests.Crypto.UCQuantumRoutedOracle
