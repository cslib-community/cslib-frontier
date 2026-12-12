/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Execution

/-!
# Shared helpers for the quantum UC tests

The protocol `echo` and the classical reversible gates used by several quantum UC tests: `setGate a`
flips a wire when `a` is set, and `oracleGate H` is the oracle unitary `|x, y⟩ ↦ |x, y ⊕ H x⟩` of a
table `H : Bool → Bool`. On basis states they are computed by `evolve_basis_ofPerm`
(`evolve_setGate`, `evolve_oracleGate`).
-/

public section

namespace CslibFrontierTests.Crypto.UCQuantumCommon

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

/-! ### A classical protocol -/

/-- One party that answers every input, and a network port that answers every query. -/
abbrev echo : Protocol 1 Unit Unit Unit Unit := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl _ => fun s => pure (some (), s)
      | .inr _ => fun s => pure ((), s) }

/-- `echo` as a quantum protocol: no register, and its ports lend nothing. -/
abbrev echoQ : QProtocol 1 Unit Unit Unit Unit (fun _ => Empty) (fun _ _ => Empty)
    (fun _ _ => Empty) :=
  echo.toQ

/-! ### Classical reversible gates -/

/-- Flip a bit when `a` is set. -/
@[expose] def flipIf (a : Bool) (x : Fin 1 → Bool) : Fin 1 → Bool := fun _ => x 0 ^^ a

theorem flipIf_involutive (a : Bool) : Function.Involutive (flipIf a) := fun x => by
  funext i
  fin_cases i
  simp [flipIf]

/-- XOR `a` into one wire. -/
@[expose] noncomputable def setGate (a : Bool) : Gate 1 :=
  Gate.ofInvolutive (flipIf a) (flipIf_involutive a)

/-- XOR-ing `a` into the wire `w 0` of a basis state. -/
theorem evolve_setGate {N : ℕ} (w : Fin 1 ↪ Fin N) (x : Fin N → Bool) (a : Bool) :
    (basis x).evolve (place w (setGate a)) = basis (Function.update x (w 0) (x (w 0) ^^ a)) := by
  apply evolve_basis_ofPerm
  · intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [flipIf]
  · intro j hj
    have : j ≠ w 0 := fun h => hj ⟨0, h.symm⟩
    simp [Function.update_of_ne this]

/-- The oracle permutation `|x, y⟩ ↦ |x, y ⊕ H x⟩` on two bits. -/
@[expose] def xorBits (H : Bool → Bool) (x : Fin 2 → Bool) : Fin 2 → Bool := ![x 0, x 1 ^^ H (x 0)]

theorem xorBits_involutive (H : Bool → Bool) : Function.Involutive (xorBits H) := fun x => by
  funext i
  fin_cases i <;> simp [xorBits]

/-- The oracle unitary of the table `H`. -/
@[expose] noncomputable def oracleGate (H : Bool → Bool) : Gate 2 :=
  Gate.ofInvolutive (xorBits H) (xorBits_involutive H)

/-- The oracle unitary on two wires of a basis state XORs `H` of the first into the second. -/
theorem evolve_oracleGate {N : ℕ} (w : Fin 2 ↪ Fin N) (x : Fin N → Bool) (H : Bool → Bool) :
    (basis x).evolve (place w (oracleGate H)) =
      basis (Function.update x (w 1) (x (w 1) ^^ H (x (w 0)))) := by
  apply evolve_basis_ofPerm
  · intro i
    fin_cases i <;> simp [xorBits]
  · intro j hj
    have : j ≠ w 1 := fun h => hj ⟨1, h.symm⟩
    simp [Function.update_of_ne this]

end CslibFrontierTests.Crypto.UCQuantumCommon
