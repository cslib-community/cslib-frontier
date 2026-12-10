/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Run

/-!
# A routed query followed by two reads

The client excludes address zero from a one-bit XOR query, then reads address one twice.
For every table, the only device operation is the XOR of its value at one on the unmasked
branch. Both read replies equal that table entry.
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

/-- Exclude zero, then read one twice. -/
noncomputable def probe : ProbOracleComp Ports (Bool × Bool) := do
  let _ ← ProbOracleComp.query (spec := Ports)
    (.inr ⟨.query (!·), Function.Embedding.refl _⟩)
  let a ← ProbOracleComp.query (spec := Ports) (.inr ⟨.read true, Function.Embedding.ofIsEmpty⟩)
  let b ← ProbOracleComp.query (spec := Ports) (.inr ⟨.read true, Function.Embedding.ofIsEmpty⟩)
  return (a, b)

/-- The XOR contribution at an address when zero is excluded. -/
def answer (T : Bool → Bool) (c : Fin 1 → Bool) : Fin 1 → Bool :=
  fun _ => c 0 && T true

/-- The hosted client sends exactly the prescribed gate to its device and receives the
same value from both reads. -/
theorem tableResponse (T : Bool → Bool) :
    ((TableRO Values addr enc).host (Fin 2)).runFrom probe T =
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨2, Function.Embedding.inl,
        .unitary (xorGate (answer T))⟩)) fun _ => pure ((T true, T true), T) := by
  have h : typedTableAnswer enc (routedAddr addr (!·)) T = answer T := by
    funext c j
    rw [typedTableAnswer_routedAddr]
    change _ = (c 0 && T true)
    cases hc : c 0 <;> simp [addr, hc]
    rfl
  rw [← h]
  rfl

/-- The same query and repeated reads have the same output law on the compressed machine,
including from an input entangled with a reference. -/
theorem compressedResponse {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : DeviceState (Wires.card (Fin 2)) Ref Unit) :
    (CompressedRO Values addr enc).run probe ρ = (TableRO Values addr enc).run probe ρ :=
  run_compressed_eq_table addr enc probe ρ

end CslibFrontierTests.Crypto.UCQuantumRoutedOracle
