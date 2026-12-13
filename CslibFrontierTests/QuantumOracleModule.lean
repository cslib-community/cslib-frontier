/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Circuit.Quantum.Oracle.Code
import CslibFrontier.Computability.Circuit.Quantum.Oracle.ValueQuery
import CslibFrontier.Computability.QueryComplexity.Quantum.XorOracle

/-! Clients of the public oracle-circuit API under module encapsulation. -/

set_option linter.privateModule false

open Cslib.Quantum

-- One mixed program exercises ordinary gates, phase gates and oracle queries.
example (H : (Fin 1 → Bool) → Fin 1 → Bool) :
    let A : Fin 1 ↪ Fin 2 := ⟨![0], fun i j _ => Subsingleton.elim i j⟩
    OracleCircuit.toCircuit 2 H
      [.gate ⟨false, ⟨true, 0, []⟩⟩, .gate ⟨true, ⟨false, 0, []⟩⟩, .query] =
      [⟨1, Gate.hadamard, A⟩, PlacedGate.ctrlPhase false A,
        xorQuery H (Fin.castLEEmb (by decide))] := by
  simp only [OracleCircuit.toCircuit, List.filterMap_cons, OracleGateCode.toPlacedGate?,
    PhaseGateCode.toPlacedGate?, GateCode.toPlacedGate?, show 0 < 2 by decide,
    show 1 + 1 ≤ 2 by decide, ↓reduceDIte, List.filterMap_nil]
  rfl

-- The forward equation lets a client use an arbitrary basis string directly.
example {a b m : ℕ} (H : (Fin a → Bool) → Fin b → Bool)
    (A : Fin (a + b) ↪ Fin m) (z : Fin m → Bool) :
    (xorQuery H A).eval (ket z) = ket ((queryRegisters A).symm
      (fun i => z (A (Fin.castAdd b i)),
        (fun i => z (A (Fin.natAdd a i))) + H (fun i => z (A (Fin.castAdd b i))),
        fun j => z j.val)) := by
  simpa only [← queryRegisters_apply A z, Equiv.symm_apply_apply] using
    xorQuery_eval_ket H A (fun i => z (A (Fin.castAdd b i)))
      (fun i => z (A (Fin.natAdd a i))) (fun j => z j.val)

-- The same API transports a concrete query into the existing value-query interface.
example :
    let A := Function.Embedding.refl (Fin (1 + 1))
    let reindex := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (queryRegisters (a := 1) (b := 1) A)
    reindex ((xorQuery (id : (Fin 1 → Bool) → Fin 1 → Bool) A).eval (ket ![true, false])) =
      valueOracle addStep id (reindex (ket ![true, false])) :=
  xorQuery_eq_valueOracle (a := 1) (b := 1) (m := 2) id
    (Function.Embedding.refl _) (ket ![true, false])

/-- A one-bit table `H` as a function `{0,1}¹ → {0,1}¹`. -/
private def liftTable (H : Bool → Bool) : (Fin 1 → Bool) → Fin 1 → Bool := fun x _ => H (x 0)

/-- On a two-bit basis state the gate preserves the query and XORs its answer into the response. -/
private theorem xorGate_one_one (H : Bool → Bool) (z : Fin 2 → Bool) :
    unitaryEquiv (xorGate (liftTable H)) (ket z) = ket ![z 0, z 1 ^^ H (z 0)] := by
  rw [unitaryEquiv_xorGate_ket, xorPerm_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- On the marked address, flipping the answer reverses the antisymmetric answer state. -/
example :
    let ψ := ket (![true, false] : Fin 2 → Bool) - ket ![true, true]
    unitaryEquiv (xorGate (liftTable id)) ψ - unitaryEquiv (xorGate (liftTable fun _ => false)) ψ =
      -(ψ + ψ) := by
  dsimp only
  rw [map_sub, map_sub, xorGate_one_one, xorGate_one_one, xorGate_one_one, xorGate_one_one]
  change (ket (![true, true] : Fin 2 → Bool) - ket ![true, false]) -
    (ket ![true, false] - ket ![true, true]) = _
  abel

/-- The query on wires `2, 0` of a three-wire register. -/
private def wires : Fin (1 + 1) ↪ Fin 3 := ⟨![2, 0], by decide⟩

/-- A query on wires two and zero flips wire zero and preserves the workspace bit. -/
example :
    (xorQuery (liftTable id) wires).eval (ket ![false, true, true]) =
      ket ![true, true, true] := by
  have coords (v : Bool) : queryRegisters wires ![v, true, true] =
      (fun _ => true, fun _ => v, fun _ => true) := by
    rw [queryRegisters_apply]
    apply Prod.ext
    · funext i; fin_cases i; rfl
    · apply Prod.ext
      · funext i; fin_cases i; rfl
      · funext ⟨j, hj⟩
        fin_cases j
        · exact (hj ⟨1, rfl⟩).elim
        · rfl
        · rfl
  rw [← (queryRegisters wires).symm_apply_apply ![false, true, true], coords, xorQuery_eval_ket]
  congr 1
  apply (queryRegisters wires).injective
  rw [Equiv.apply_symm_apply, coords]
  rfl
