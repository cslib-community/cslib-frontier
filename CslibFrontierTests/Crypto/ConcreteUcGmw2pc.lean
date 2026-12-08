/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.ActiveSeparation
import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.Concrete

/-!
# Concrete UC and Wire-Invariant Tests for `GMW2PC`

Standalone private `module` tests for
`CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.Concrete`:
1. Active-OT separation witness call budget (`maliciousAndEnv_withinCalls` at `13` queries) and
   exact advantage `1` separation (`advantage_gmwFot_andCircuit_eq_one` at `C = {0}`).
2. Inductive additive wire-sharing invariant (`GMWState.WireInv`, `wireInv_stepFinishMulGate`,
   `wireInv_stepLocalGate`, `gmwState_reconstructOutput_eq`) on `andCircuit` and a concrete
   `2`-gate `.and` + `.not` circuit (`nandCircuit`).
3. Concrete `0`-error honest/passive-OT UC realization across `gmwFotProtocol` at `C = ∅`
   (`gmwFotProtocol_honest_indistinguishableWithin`, `exec_gmwFotProtocol_empty_eq`) and
   `gmwPassiveProtocol` across every `C : Finset (Fin 2)` (`gmwPassiveSim_isBounded`,
   `exec_gmwPassiveProtocol_eq`, `gmwPassiveProtocol_indistinguishableWithin`,
   `gmwPassiveProtocol_emulatesDummyWithin`, `gmwPassiveProtocol_realizes`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcGmw2pc

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.MPC
  Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.GMW2PC Cslib.Probability
open scoped NNReal

/-! ### 1. Active-OT separation call budget and advantage `1` witness -/

private theorem maliciousAndEnv_call_budget (κ : ℕ) (aux : List Bool) :
    ucWithinCalls κ 13 ⟨{0}, maliciousAndEnv, aux⟩ :=
  maliciousAndEnv_withinCalls κ 13 (le_refl 13) aux

private theorem maliciousAndEnv_call_budget_monotone (κ q : ℕ) (hq : 13 ≤ q) :
    ucWithinCalls κ q ⟨{0}, maliciousAndEnv, [true, false]⟩ :=
  maliciousAndEnv_withinCalls κ q hq [true, false]

private theorem active_ot_advantage_one
    (S : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 2) (SFEBackdoorReply 2) ActiveNetQ ActiveNetR)
    (κ : ℕ) (z : List Bool) :
    advantage (gmwFotProtocol andCircuit)
      (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol
      (dummyAdversary 2 _ _) S {0} maliciousAndEnv κ z = 1 :=
  advantage_gmwFot_andCircuit_eq_one S κ z

/-! ### 2. Full-circuit `GMWState.WireInv` on `andCircuit` and `nandCircuit` -/

private def nandCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 2
  program :=
    ((Program.empty : Program Boolean.signature (2 * 1) 0).gate
      ⟨.and, fun j => if j = 0 then .input (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)))
        else .input (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)))⟩).gate
      ⟨.not, fun _ => .gate ⟨0, Nat.zero_lt_one⟩⟩
  outputs := fun _ => .gate ⟨1, by decide⟩

private theorem sharedInputState_wireInv {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (x : Fin 2 → BitString n) (m₀ m₁ : BitString n) (r sc : Bool) :
    GMWState.WireInv C_circ x
      { ctrl := { inMask := fun i => if i = 0 then some m₀ else some m₁ }
        inputs := fun i => some (x i)
        gateMasks := fun _ => some ⟨r, sc⟩ } where
  input0 := rfl
  input1 := rfl
  mask0 := rfl
  mask1 := rfl
  gateDone_le := Nat.zero_le _
  gate_xor_eq := fun _ hlt => nomatch hlt

private theorem nandCircuit_wireInv_reconstruct (x : Fin 2 → BitString 1)
    (m₀ m₁ : BitString 1) (r sc : Bool) (i : Fin 2) :
    let s0 : GMWState 1 nandCircuit.size :=
      { ctrl := { inMask := fun j => if j = 0 then some m₀ else some m₁ }
        inputs := fun j => some (x j)
        gateMasks := fun _ => some ⟨r, sc⟩ }
    let w₀ : Wire (2 * 1) nandCircuit.size := .input (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)))
    let w₁ : Wire (2 * 1) nandCircuit.size := .input (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)))
    let t₀ := xor r (s0.wireShare0 w₀ && s0.wireShare1 w₁)
    let t₁ := xor sc (s0.wireShare1 w₀ && s0.wireShare0 w₁)
    let s1 := stepFinishMulGate s0 ⟨0, by dsimp only [nandCircuit]; exact Nat.zero_lt_two⟩
      .and w₀ w₁ (some (.delivered t₀)) (some (.delivered t₁))
    let s2 := stepLocalGate nandCircuit s1
      (by dsimp only [nandCircuit, stepFinishMulGate]; exact Nat.one_lt_two)
    s2.reconstructOutput nandCircuit i = circuitFunctionality 2 1 1 nandCircuit x i := by
  intro s0 w₀ w₁ t₀ t₁ s1 s2
  have h0 : s0.WireInv nandCircuit x := sharedInputState_wireInv nandCircuit x m₀ m₁ r sc
  have h1 : s1.WireInv nandCircuit x :=
    wireInv_stepFinishMulGate nandCircuit h0
      (by dsimp only [s0, nandCircuit]; exact Nat.zero_lt_two)
      (op := .and) (w₀ := w₀) (w₁ := w₁) rfl
  have h2 : s2.WireInv nandCircuit x :=
    wireInv_stepLocalGate nandCircuit h1
      (by dsimp only [s1, s0, stepFinishMulGate, nandCircuit]; exact Nat.one_lt_two)
  exact gmwState_reconstructOutput_eq h2 (by dsimp only [s2, nandCircuit]; rfl) i

private theorem andCircuit_reconstruct_eval (x : Fin 2 → BitString 1)
    (m₀ m₁ : BitString 1) (r sc : Bool) (i : Fin 2) :
    let s0 : GMWState 1 andCircuit.size :=
      { ctrl := { inMask := fun j => if j = 0 then some m₀ else some m₁ }
        inputs := fun j => some (x j)
        gateMasks := fun _ => some ⟨r, sc⟩ }
    let w₀ : Wire (2 * 1) andCircuit.size := .input (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)))
    let w₁ : Wire (2 * 1) andCircuit.size := .input (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)))
    let t₀ := xor r (s0.wireShare0 w₀ && s0.wireShare1 w₁)
    let t₁ := xor sc (s0.wireShare1 w₀ && s0.wireShare0 w₁)
    let s1 := stepFinishMulGate s0 andGate0 .and w₀ w₁
      (some (.delivered t₀)) (some (.delivered t₁))
    s1.reconstructOutput andCircuit i 0 = (x 0 0 && x 1 0) := by
  intro s0 w₀ w₁ t₀ t₁ s1
  have h0 : s0.WireInv andCircuit x := sharedInputState_wireInv andCircuit x m₀ m₁ r sc
  have h1 : s1.WireInv andCircuit x :=
    wireInv_stepFinishMulGate andCircuit h0 (by dsimp only [s0, andCircuit]; exact Nat.zero_lt_one)
      (op := .and) (w₀ := w₀) (w₁ := w₁) rfl
  rw [gmwState_reconstructOutput_eq h1 rfl i]
  fin_cases i <;> rfl

/-! ### 3. Concrete `0`-error honest/passive-OT UC realization -/

private theorem gmwPassive_empty_defeq {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) :
    gmwPassiveProtocol C_circ κ ∅ = gmwFotProtocol C_circ κ ∅ :=
  gmwPassiveProtocol_empty C_circ κ

private theorem gmwPassiveSim_bounded_all_corruptions (κ : ℕ) (C : Finset (Fin 2)) :
    (gmwPassiveSim nandCircuit κ C).IsBounded 2 :=
  gmwPassiveSim_isBounded nandCircuit κ C

private theorem gmwFot_honest_concrete_zero (κ : ℕ) :
    Game.IndistinguishableWithin (ucDummyGame (gmwFotProtocol nandCircuit))
      (ucGame (fsfe (circuitFunctionality 2 1 1 nandCircuit)).toProtocol
        (gmwPassiveSim nandCircuit))
      (fun κ q test => ucWithinCalls κ q test ∧ test.corrupted = ∅) (fun _ _ => 0) ∧
      (gmwPassiveSim nandCircuit κ ∅).IsBounded 2 :=
  ⟨gmwFotProtocol_honest_indistinguishableWithin nandCircuit,
    gmwPassiveSim_isBounded nandCircuit κ ∅⟩

private theorem gmwFot_empty_exec_zero_advantage
    (Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (RoutedNetQ 2 (SFEInput (BitString 1))
        (MultiNetQ (2 * nandCircuit.size) GMWNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))
      (RoutedNetR (SFEOutput (BitString 1))
        (GMWNetR 1 1 nandCircuit.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)))
    (κ : ℕ) (z : List Bool) :
    advantage (gmwFotProtocol nandCircuit)
      (fsfe (circuitFunctionality 2 1 1 nandCircuit)).toProtocol
      (dummyAdversary 2 _ _) (gmwPassiveSim nandCircuit) ∅ Z κ z = 0 := by
  rw [advantage, exec_gmwFotProtocol_empty_eq]
  exact nnDist_self _

private theorem gmwPassive_all_corruptions_zero_advantage
    (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (RoutedNetQ 2 (SFEInput (BitString 1))
        (MultiNetQ (2 * andCircuit.size) GMWNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))
      (RoutedNetR (SFEOutput (BitString 1))
        (GMWNetR 1 1 andCircuit.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)))
    (κ : ℕ) (z : List Bool) :
    advantage (gmwPassiveProtocol andCircuit)
      (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol
      (dummyAdversary 2 _ _) (gmwPassiveSim andCircuit) C Z κ z = 0 := by
  rw [advantage, exec_gmwPassiveProtocol_eq]
  exact nnDist_self _

private theorem gmwPassive_and_nand_uc_realizes :
    Game.IndistinguishableWithin (ucDummyGame (gmwPassiveProtocol andCircuit))
      (ucGame (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol
        (gmwPassiveSim andCircuit))
      ucWithinCalls (fun _ _ => 0) ∧
      EmulatesDummyWithin (gmwPassiveProtocol andCircuit)
        (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol
        (Polynomial.C 2) (fun _ _ => 0) ∧
      Realizes (gmwPassiveProtocol andCircuit)
        (fsfe (circuitFunctionality 2 1 1 andCircuit)) ∧
      Realizes (gmwPassiveProtocol nandCircuit)
        (fsfe (circuitFunctionality 2 1 1 nandCircuit)) :=
  ⟨gmwPassiveProtocol_indistinguishableWithin andCircuit,
    gmwPassiveProtocol_emulatesDummyWithin andCircuit,
    gmwPassiveProtocol_realizes andCircuit,
    gmwPassiveProtocol_realizes nandCircuit⟩

end CslibFrontierTests.Crypto.ConcreteUcGmw2pc
