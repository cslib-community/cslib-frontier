/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Linear.ToeplitzLowerBound
import CslibFrontier.Computability.Circuit.FanIn
meta import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable

/-!
# Boundary tests for the binary Toeplitz lower bound

Two interleaved copies of an oriented kernel distinguish the sign of a cyclic difference,
the residue-class test, and the extension of a diagonal into the padding. The smallest
nontrivial field tests the module-encapsulated executable trace through `binaryToeplitz`.
Two identical XOR outputs check that `Cslib.Circuits.linearComplexity` charges a shared
fan-in-two gate once.
-/

set_option linter.privateModule false

open Cslib.Circuits Cslib.Circuits.ToeplitzPacking Cslib.Circuits.ToeplitzLowerBound
open scoped Matrix

private def orientedKernel (p : ZMod 3 × ZMod 5) : ZMod 2 := if p = (1, 2) then 1 else 0

example : let A := interleave orientedKernel 2 32
    A 14 0 = 1 ∧ A 0 14 = 0 ∧ A 15 0 = 0 ∧ A 30 16 = 1 := by decide

example : binaryToeplitz 6 4 2 = 1 ∧ binaryToeplitz 6 4 1 = 0 ∧ binaryToeplitz 6 0 0 = 0 := by
  decide

-- The root of X^4 + X^3 + X^2 + X + 1 has order five in the supplied table.
set_option linter.hashCommand false in
#guard
  let table := Cslib.BinaryField.powerMulTable [true, true, true, true, true]
  Cslib.BinaryField.exactOrder 4 table 5 [false, true] &&
    !Cslib.BinaryField.exactOrder 4 table 15 [false, true]

private def twoParities : Matrix (Fin 2) (Fin 2) (ZMod 2) := fun _ _ => 1

/-- Two copies of the same two-input XOR cost exactly one multiary gate with free reuse. -/
example : linearComplexity twoParities = 1 := by
  apply Nat.le_antisymm
  · let gate : Circuit Additive.signature 2 1 := Circuit.oneGate Additive.Op.add id
    let c : Circuit Additive.signature 2 2 := gate.comapOutputs fun _ => 0
    have hcomp : c.Computes (Additive.interpretation (ZMod 2)) (fun x => twoParities *ᵥ x) := by
      intro x
      funext o
      simp only [c, gate, Circuit.eval_comapOutputs, Function.comp_apply, Circuit.eval_oneGate,
        Additive.interpretation_add, id_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        twoParities, one_mul]
    exact (linearComplexity_le_additive_innerSize c hcomp).trans (c.innerSize_le_size.trans_eq rfl)
  · by_contra! h
    obtain ⟨c, _, hcomp, hmult⟩ := (linearComplexity_le_iff twoParities 0).mp (by omega)
    have hfan1 : c.FanInAtMost 1 := by
      rw [Circuit.FanInAtMost, Program.fanInAtMost_iff]
      intro k
      have hnot : k ∉ c.program.multiaryGates := by
        rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hmult)]
        exact Finset.notMem_empty k
      have := mt Program.mem_multiaryGates.mpr hnot
      omega
    let c₀ : Circuit (affineSignature (ZMod 2)) 2 1 := c.comapOutputs fun _ => 0
    have hc₀ : c₀.Computes (affineInterpretation (ZMod 2)) (fun x _ => (twoParities *ᵥ x) 0) :=
      fun x => funext fun _ => congrFun (hcomp x) 0
    have hess : ∀ k ∈ (Finset.univ : Finset (Fin 2)),
        EssentialAt (fun x (_ : Fin 1) => (twoParities *ᵥ x) 0) k := by
      intro k _
      refine ⟨0, Pi.single k 1, fun j hj => by simp [hj], fun heq => ?_⟩
      have h0 := congrFun heq 0
      simp [Matrix.mulVec_zero, twoParities] at h0
    have hcard := c₀.essential_le_size hc₀ hess hfan1
    simp at hcard
