/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
-- upstream: local-only (tests)
module

import CslibFrontier.Init
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWCompose

/-!
# Checked External-Module Tests for `AuthGMWCompose`

Verifies from an external `module` consumer that `AuthGMWCompose` exports clean typed interfaces
for `multiHComProtocolOfFot`, `authGMWProtocolOfFot`, `maliciousGMWProtocolOfHComMul`, and
`maliciousGMWProtocolOfFot`, exercising `n = 0, 1, 2, 3`, zero and polynomial capacity bounds,
concrete 2-party and 3-party Boolean circuits, and non-trivial circuit evaluation.
-/

set_option linter.privateModule false

namespace Cslib.Crypto.Protocols.UC.Tests

section UCAuthGMWCompose

private def capZero : ℕ → ℕ := fun _ => 0

private def capPoly : ℕ → ℕ := fun κ => κ ^ 2 + 3 * κ + 1

private theorem capZero_polynomiallyBounded : Cslib.PolynomiallyBounded capZero :=
  ⟨0, Filter.Eventually.of_forall fun _ => by simp [capZero]⟩

private theorem capPoly_polynomiallyBounded : Cslib.PolynomiallyBounded capPoly := by
  refine ⟨3, Filter.eventually_atTop.2 ⟨3, fun κ hκ => ?_⟩⟩
  have hk2 : 3 * κ ≤ κ * κ := Nat.mul_le_mul_right κ hκ
  have h1 : 1 ≤ κ * κ :=
    le_trans (by decide : 1 ≤ 3) (hκ.trans (Nat.le_mul_of_pos_right κ (by omega)))
  have hk3 : κ * κ + 3 * κ + 1 ≤ κ * κ + κ * κ + κ * κ := by omega
  have h3 : 3 * (κ * κ) ≤ κ * (κ * κ) := Nat.mul_le_mul_right _ hκ
  calc
    capPoly κ = κ * κ + 3 * κ + 1 := by simp [capPoly, sq]
    _ ≤ κ * κ + κ * κ + κ * κ := hk3
    _ = 3 * (κ * κ) := by ring
    _ ≤ κ * (κ * κ) := h3
    _ = κ ^ 3 := by ring

private noncomputable def capPolyPol : Polynomial ℕ :=
  Polynomial.X ^ 2 + 3 * Polynomial.X + 1

private theorem capPoly_le_poly : ∀ κ, capPoly κ ≤ capPolyPol.eval κ := by
  intro κ
  simp [capPoly, capPolyPol]

private def emptyCircuit0 :
    Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (0 * 0) (0 * 0) where
  size := 0
  program := .empty
  outputs i := Fin.elim0 i

private def notCircuit1 :
    Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (1 * 1) (1 * 1) where
  size := 1
  program := .gate .empty ⟨.not, fun _ => .input 0⟩
  outputs _ := .gate 0

private def andCircuit2 :
    Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (2 * 1) (2 * 1) where
  size := 1
  program := .gate .empty
    ⟨.and, fun k => match k with
      | ⟨0, _⟩ => .input ⟨0, by decide⟩
      | ⟨1, _⟩ => .input ⟨1, by decide⟩⟩
  outputs _ := .gate 0

private def andOrCircuit3 :
    Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (3 * 1) (3 * 1) where
  size := 3
  program :=
    let p1 : Cslib.Circuits.Program Cslib.Circuits.Boolean.signature 3 1 :=
      Cslib.Circuits.Program.gate .empty
        ⟨Cslib.Circuits.Boolean.Op.and, fun k => match k with
          | ⟨0, _⟩ => .input ⟨0, by decide⟩
          | ⟨1, _⟩ => .input ⟨1, by decide⟩⟩
    let p2 : Cslib.Circuits.Program Cslib.Circuits.Boolean.signature 3 2 :=
      Cslib.Circuits.Program.gate p1 ⟨Cslib.Circuits.Boolean.Op.not, fun _ => .input ⟨2, by decide⟩⟩
    Cslib.Circuits.Program.gate p2
      ⟨Cslib.Circuits.Boolean.Op.or, fun k => match k with
        | ⟨0, _⟩ => .gate ⟨0, by decide⟩
        | ⟨1, _⟩ => .gate ⟨1, by decide⟩⟩
  outputs _ := .gate ⟨2, by decide⟩

/-! ### `multiHComProtocolOfFot` and `authGMWProtocolOfFot` across `n = 0, 1, 2, 3` -/

private theorem multiHCom_fot_poly_cases :
    (∃ p : Polynomial ℕ, (multiHComProtocolOfFot 0 capZero).PolyBounded p) ∧
      (∃ p : Polynomial ℕ, (multiHComProtocolOfFot 1 capZero).PolyBounded p) ∧
      (∃ p : Polynomial ℕ, (multiHComProtocolOfFot 2 capPoly).PolyBounded p) ∧
      (∃ p : Polynomial ℕ, (multiHComProtocolOfFot 3 capPoly).PolyBounded p) :=
  ⟨⟨_, multiHComProtocolOfFot_polyBounded (pCap := 0) (fun _ => by simp [capZero]) 0⟩,
    ⟨_, multiHComProtocolOfFot_polyBounded (pCap := 0) (fun _ => by simp [capZero]) 1⟩,
    ⟨_, multiHComProtocolOfFot_polyBounded capPoly_le_poly 2⟩,
    ⟨_, multiHComProtocolOfFot_polyBounded capPoly_le_poly 3⟩⟩

private theorem multiHCom_fot_realizes_cases :
    Realizes (multiHComProtocolOfFot 0 capZero) (fMultiHCom 0 capZero) ∧
      Realizes (multiHComProtocolOfFot 1 capZero) (fMultiHCom 1 capZero) ∧
      Realizes (multiHComProtocolOfFot 2 capPoly) (fMultiHCom 2 capPoly) ∧
      Realizes (multiHComProtocolOfFot 3 capPoly) (fMultiHCom 3 capPoly) :=
  ⟨realizes_multiHCom_of_fot capZero_polynomiallyBounded,
    realizes_multiHCom_of_fot capZero_polynomiallyBounded,
    realizes_multiHCom_of_fot capPoly_polynomiallyBounded,
    realizes_multiHCom_of_fot capPoly_polynomiallyBounded⟩

private theorem authGMW_fot_poly_cases :
    (∃ p : Polynomial ℕ, (authGMWProtocolOfFot 0 capZero).PolyBounded p) ∧
      (∃ p : Polynomial ℕ, (authGMWProtocolOfFot 1 capZero).PolyBounded p) ∧
      (∃ p : Polynomial ℕ, (authGMWProtocolOfFot 2 capPoly).PolyBounded p) ∧
      (∃ p : Polynomial ℕ, (authGMWProtocolOfFot 3 capPoly).PolyBounded p) :=
  ⟨⟨_, authGMWProtocolOfFot_polyBounded (pCap := 0) (fun _ => by simp [capZero]) 0⟩,
    ⟨_, authGMWProtocolOfFot_polyBounded (pCap := 0) (fun _ => by simp [capZero]) 1⟩,
    ⟨_, authGMWProtocolOfFot_polyBounded capPoly_le_poly 2⟩,
    ⟨_, authGMWProtocolOfFot_polyBounded capPoly_le_poly 3⟩⟩

private theorem authGMW_fot_realizes_cases :
    Realizes (authGMWProtocolOfFot 0 capZero) (fAuthGMW 0 capZero) ∧
      Realizes (authGMWProtocolOfFot 1 capZero) (fAuthGMW 1 capZero) ∧
      Realizes (authGMWProtocolOfFot 2 capPoly) (fAuthGMW 2 capPoly) ∧
      Realizes (authGMWProtocolOfFot 3 capPoly) (fAuthGMW 3 capPoly) :=
  ⟨realizes_authGMW_of_fot_syncBarrier capZero_polynomiallyBounded,
    realizes_authGMW_of_fot_syncBarrier capZero_polynomiallyBounded,
    realizes_authGMW_of_fot_syncBarrier capPoly_polynomiallyBounded,
    realizes_authGMW_of_fot_syncBarrier capPoly_polynomiallyBounded⟩

/-! ### `maliciousGMWProtocolOfHComMul` and `maliciousGMWProtocolOfFot` across `n = 0, 1, 2, 3` -/

private theorem maliciousGMW_hComMul_poly_cases :
    (∃ p : Polynomial ℕ, (maliciousGMWProtocolOfHComMul 0 0 0 emptyCircuit0).PolyBounded p) ∧
      (∃ p : Polynomial ℕ, (maliciousGMWProtocolOfHComMul 1 1 1 notCircuit1).PolyBounded p) ∧
      (∃ p : Polynomial ℕ, (maliciousGMWProtocolOfHComMul 2 1 1 andCircuit2).PolyBounded p) ∧
      (∃ p : Polynomial ℕ, (maliciousGMWProtocolOfHComMul 3 1 1 andOrCircuit3).PolyBounded p) :=
  ⟨⟨_, maliciousGMWProtocolOfHComMul_polyBounded 0 0 0 emptyCircuit0⟩,
    ⟨_, maliciousGMWProtocolOfHComMul_polyBounded 1 1 1 notCircuit1⟩,
    ⟨_, maliciousGMWProtocolOfHComMul_polyBounded 2 1 1 andCircuit2⟩,
    ⟨_, maliciousGMWProtocolOfHComMul_polyBounded 3 1 1 andOrCircuit3⟩⟩

private theorem maliciousGMW_hComMul_realizes_cases :
    Realizes (maliciousGMWProtocolOfHComMul 0 0 0 emptyCircuit0)
        (fsfe (MPC.circuitFunctionality 0 0 0 emptyCircuit0)) ∧
      Realizes (maliciousGMWProtocolOfHComMul 1 1 1 notCircuit1)
        (fsfe (MPC.circuitFunctionality 1 1 1 notCircuit1)) ∧
      Realizes (maliciousGMWProtocolOfHComMul 2 1 1 andCircuit2)
        (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit2)) ∧
      Realizes (maliciousGMWProtocolOfHComMul 3 1 1 andOrCircuit3)
        (fsfe (MPC.circuitFunctionality 3 1 1 andOrCircuit3)) :=
  ⟨realizes_maliciousGMW_of_hComMul_syncBarrier 0 0 0 emptyCircuit0,
    realizes_maliciousGMW_of_hComMul_syncBarrier 1 1 1 notCircuit1,
    realizes_maliciousGMW_of_hComMul_syncBarrier 2 1 1 andCircuit2,
    realizes_maliciousGMW_of_hComMul_syncBarrier 3 1 1 andOrCircuit3⟩

private theorem maliciousGMW_fot_poly_cases :
    (∃ p : Polynomial ℕ, (maliciousGMWProtocolOfFot 0 0 0 emptyCircuit0).PolyBounded p) ∧
      (∃ p : Polynomial ℕ, (maliciousGMWProtocolOfFot 1 1 1 notCircuit1).PolyBounded p) ∧
      (∃ p : Polynomial ℕ, (maliciousGMWProtocolOfFot 2 1 1 andCircuit2).PolyBounded p) ∧
      (∃ p : Polynomial ℕ, (maliciousGMWProtocolOfFot 3 1 1 andOrCircuit3).PolyBounded p) :=
  ⟨⟨_, maliciousGMWProtocolOfFot_polyBounded 0 0 0 emptyCircuit0⟩,
    ⟨_, maliciousGMWProtocolOfFot_polyBounded 1 1 1 notCircuit1⟩,
    ⟨_, maliciousGMWProtocolOfFot_polyBounded 2 1 1 andCircuit2⟩,
    ⟨_, maliciousGMWProtocolOfFot_polyBounded 3 1 1 andOrCircuit3⟩⟩

private theorem maliciousGMW_fot_realizes_cases :
    Realizes (maliciousGMWProtocolOfFot 0 0 0 emptyCircuit0)
        (fsfe (MPC.circuitFunctionality 0 0 0 emptyCircuit0)) ∧
      Realizes (maliciousGMWProtocolOfFot 1 1 1 notCircuit1)
        (fsfe (MPC.circuitFunctionality 1 1 1 notCircuit1)) ∧
      Realizes (maliciousGMWProtocolOfFot 2 1 1 andCircuit2)
        (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit2)) ∧
      Realizes (maliciousGMWProtocolOfFot 3 1 1 andOrCircuit3)
        (fsfe (MPC.circuitFunctionality 3 1 1 andOrCircuit3)) :=
  ⟨realizes_maliciousGMW_of_fot_syncBarrier 0 0 0 emptyCircuit0,
    realizes_maliciousGMW_of_fot_syncBarrier 1 1 1 notCircuit1,
    realizes_maliciousGMW_of_fot_syncBarrier 2 1 1 andCircuit2,
    realizes_maliciousGMW_of_fot_syncBarrier 3 1 1 andOrCircuit3⟩

/-! ### Non-trivial circuit evaluation, ideal SFE, and dummy-adversary simulator extraction -/

private def bitVec2 (b0 b1 : Bool) : Fin 2 → Cslib.BitString 1
  | ⟨0, _⟩ => fun _ => b0
  | ⟨1, _⟩ => fun _ => b1

private def bitVec3 (b0 b1 b2 : Bool) : Fin 3 → Cslib.BitString 1
  | ⟨0, _⟩ => fun _ => b0
  | ⟨1, _⟩ => fun _ => b1
  | ⟨2, _⟩ => fun _ => b2

private theorem notCircuit1_eval_t :
    MPC.circuitFunctionality 1 1 1 notCircuit1 (fun _ _ => true) 0 0 = false := by
  decide

private theorem andCircuit2_eval_tt :
    MPC.circuitFunctionality 2 1 1 andCircuit2 (bitVec2 true true) 0 0 = true := by
  decide

private theorem andCircuit2_eval_tf :
    MPC.circuitFunctionality 2 1 1 andCircuit2 (bitVec2 true false) 1 0 = false := by
  decide

private theorem andOrCircuit3_eval_ttt :
    MPC.circuitFunctionality 3 1 1 andOrCircuit3 (bitVec3 true true true) 0 0 = true := by
  decide

private theorem andOrCircuit3_eval_tft :
    MPC.circuitFunctionality 3 1 1 andOrCircuit3 (bitVec3 true false true) 1 0 = false := by
  decide

private theorem andOrCircuit3_eval_ftf :
    MPC.circuitFunctionality 3 1 1 andOrCircuit3 (bitVec3 false true false) 2 0 = true := by
  decide

private theorem andOrCircuit3_honest_ideal_eq
    (κ : ℕ) (z : List Bool) (target : Fin 3) :
    (exec (fsfe (MPC.circuitFunctionality 3 1 1 andOrCircuit3)).toProtocol
          (dummyAdversary 3
            (RoutedNetQ 3 (SFEInput (Cslib.BitString 1)) (SFEBackdoor 3))
            (RoutedNetR (SFEOutput (Cslib.BitString 1)) (SFEBackdoorReply 3)))
          ∅
          (honestSFEEnv (MPC.circuitFunctionality 3 1 1 andOrCircuit3)
            (bitVec3 true false true) target)
          κ z).eval = PMF.pure true :=
  eval_exec_honestSFEEnv
    (MPC.circuitFunctionality 3 1 1 andOrCircuit3) (bitVec3 true false true) target κ z

private theorem maliciousGMW_fot_andOr3_dummy_simulator :
    let π := maliciousGMWProtocolOfFot 3 1 1 andOrCircuit3
    let f := MPC.circuitFunctionality 3 1 1 andOrCircuit3
    let AdvQ := RoutedNetQ 3 (SFEInput (Cslib.BitString 1))
      (Unit ⊕ RoutedNetQ 3 (AuthGMWInput 3)
        (HetMultiNetQ (pairCount 3 + 1) (AuthGMWNetQ 3)
          fun j => RoutedNetQ 3 (AuthGMWSubIn 3 j) (AuthGMWFotNQ 3 j)))
    let AdvR := RoutedNetR (SFEOutput (Cslib.BitString 1))
      (Unit ⊕ RoutedNetR AuthGMWOutput
        (AuthGMWNetR ⊕ (j : Fin (pairCount 3 + 1)) ×
          RoutedNetR (AuthGMWSubOut 3 j) (AuthGMWFotNR 3 j)))
    let A := dummyAdversary 3 AdvQ AdvR
    ∃ S pS, Adversary.PolyBounded S pS ∧
      ∀ pZ : Polynomial ℕ, ∃ ν, Cslib.Crypto.Negligible ν ∧
        ∀ (C : Finset (Fin 3))
          (Z : Environment 3 (SFEInput (Cslib.BitString 1)) (SFEOutput (Cslib.BitString 1))
            AdvQ AdvR),
          Z.PolyBounded pZ → ∀ κ z, advantage π (fsfe f).toProtocol A S C Z κ z ≤ ν κ := by
  intro π f AdvQ AdvR A
  exact realizes_maliciousGMW_of_fot_syncBarrier 3 1 1 andOrCircuit3
    AdvQ AdvR A 1 (dummyAdversary_polyBounded 3 AdvQ AdvR)

end UCAuthGMWCompose

end Cslib.Crypto.Protocols.UC.Tests
