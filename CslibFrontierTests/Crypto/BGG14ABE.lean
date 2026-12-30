/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.AdvancedEnc.ABE.BGG14.EvalHom

/-!
# Concrete Witnesses and Unit Tests for BGG+14 Homomorphic Evaluation

Exercises `CslibFrontier/Crypto/Computational/AdvancedEnc/ABE/BGG14/EvalHom.lean` on concrete
De Morgan Boolean circuits (`depth2Circuit` and `notCircuit`) over modulus `q = 5, w = 3`:
* Exact circuit depth (`depth = 2`), Boolean evaluation on both satisfying (`true`) and
  unsatisfying (`false`) inputs,
* Homomorphic public-matrix / simulation-trapdoor identity (`evalPk_eq_evalSim`) and depth-2
  entry bound `(n * w + 1) ^ 2 = 16`,
* Homomorphic ciphertext / error identity (`evalCt_eq_evalErr`) and depth-2 noise bound `32`,
* Executable decoding bridges (`decodeModMatrix_evalPkExec`, `decodeModVec_evalCtExec`,
  `decodeIntMatrix_evalSimExec`) and polynomial-time certificates.
-/

public section

namespace CslibFrontierTests.Crypto.BGG14ABE

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.LinearAlgebra
open Cslib.Crypto.LWE.Trapdoor Cslib.Crypto.AdvancedEnc.BGG14 Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix

/-- Concrete 3-input depth-2 De Morgan circuit `C(x₀, x₁, x₂) = (x₀ && x₁) || !x₂`. -/
@[expose] def depth2Circuit : Circuit Boolean.signature 3 1 where
  size := 3
  program := (Program.empty : Program Boolean.signature 3 0)
    |>.gate ⟨Boolean.Op.and, ![Wire.input 0, Wire.input 1]⟩
    |>.gate ⟨Boolean.Op.not, ![Wire.input 2]⟩
    |>.gate ⟨Boolean.Op.or, ![Wire.gate 0, Wire.gate 1]⟩
  outputs := fun _ => Wire.gate 2

/-- Concrete 1-input depth-1 negation circuit `C(x₀) = !x₀`. -/
@[expose] def notCircuit : Circuit Boolean.signature 1 1 where
  size := 1
  program := (Program.empty : Program Boolean.signature 1 0)
    |>.gate ⟨Boolean.Op.not, ![Wire.input 0]⟩
  outputs := fun _ => Wire.gate 0

example (A : _root_.Matrix (Fin 1) (Fin 4) (ZMod 5))
    (B : Fin 3 → _root_.Matrix (Fin 1) (Fin 3) (ZMod 5))
    (R : Fin 3 → _root_.Matrix (Fin 4) (Fin 3) ℤ)
    (s : Fin 1 → ZMod 5) (e : Fin 3 → Fin 3 → ℤ)
    (hB : ∀ i, B i = A * (R i).map (Int.cast : ℤ → ZMod 5) -
      if (![true, false, true] : Fin 3 → Bool) i then flatGadget 1 5 3 else 0)
    (hR : ∀ i r j, (R i r j).natAbs ≤ 1)
    (he : ∀ i j, (e i j).natAbs ≤ 2) :
    depth2Circuit.depth = 2 ∧
      depth2Circuit.eval Boolean.interpretation ![true, false, true] 0 = false ∧
      depth2Circuit.eval Boolean.interpretation ![true, true, true] 0 = true ∧
      notCircuit.eval Boolean.interpretation ![false] 0 = true ∧
      notCircuit.eval Boolean.interpretation ![true] 0 = false ∧
      evalPk 5 3 B depth2Circuit =
        A * (evalSim 5 3 B depth2Circuit ![true, false, true] R).map (Int.cast : ℤ → ZMod 5) ∧
      (∀ r j, (evalSim 5 3 B depth2Circuit ![true, false, true] R r j).natAbs ≤ 16) ∧
      evalCt 5 3 B depth2Circuit ![true, true, true]
          (fun i => s ᵥ* (B i + if (![true, true, true] : Fin 3 → Bool) i then flatGadget 1 5 3
            else 0) + fun j => (e i j : ZMod 5)) =
        s ᵥ* (evalPk 5 3 B depth2Circuit + flatGadget 1 5 3) +
          (fun j => (evalErr 5 3 B depth2Circuit ![true, true, true] e j : ZMod 5)) ∧
      (∀ j, (evalErr 5 3 B depth2Circuit ![true, true, true] e j).natAbs ≤ 32) ∧
      decodeModMatrix 5 (evalPkExec ⟨5, 1, 3, List.ofFn fun i => encodeModMatrix (B i),
          ⟨3, depth2Circuit⟩⟩) = evalPk 5 3 B depth2Circuit ∧
      decodeIntMatrix (evalSimExec ⟨5, 1, 3, 4, List.ofFn fun i => encodeModMatrix (B i),
          List.ofFn ![true, false, true], List.ofFn fun i => RowTable.ofMatrix (R i),
          ⟨3, depth2Circuit⟩⟩) = evalSim 5 3 B depth2Circuit ![true, false, true] R := by
  have hd : depth2Circuit.depth = 2 := by decide
  have hf : depth2Circuit.eval Boolean.interpretation ![true, false, true] 0 = false := by decide
  have ht : depth2Circuit.eval Boolean.interpretation ![true, true, true] 0 = true := by decide
  have hpk := evalPk_eq_evalSim (by omega : 1 ≤ 5) (by norm_num : 5 ≤ 2 ^ 3) A B depth2Circuit
    ![true, false, true] R hB
  rw [hf] at hpk; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hpk
  have hct := evalCt_eq_evalErr (by omega : 1 ≤ 5) (by norm_num : 5 ≤ 2 ^ 3) s B depth2Circuit
    ![true, true, true] _ e (fun _ => rfl)
  rw [ht] at hct; simp only [↓reduceIte] at hct
  refine ⟨hd, hf, ht, by decide, by decide, hpk, fun r j => ?_, hct, fun j => ?_,
    decodeModMatrix_evalPkExec (ℓ := 3) (n := 1) (q := 5) (w := 3) (by omega) B depth2Circuit,
    decodeIntMatrix_evalSimExec (ℓ := 3) (mA := 4) (n := 1) (q := 5) (w := 3) (by omega) B
      depth2Circuit ![true, false, true] R⟩
  · have hle := natAbs_evalSim_le B depth2Circuit ![true, false, true] R hR r j
    rw [hd] at hle; exact hle.trans (by norm_num)
  · have hle := natAbs_evalErr_le B depth2Circuit ![true, true, true] e he j
    rw [hd] at hle; exact hle.trans (by norm_num)

example :
    ComputableInPolyTime evalPkExec EvalPkInput.enc IntTable.enc ∧
      ComputableInPolyTime evalCtExec EvalCtInput.enc (encList encNat) ∧
      ComputableInPolyTime evalSimExec EvalSimInput.enc IntTable.enc :=
  ⟨computableInPolyTime_evalPkExec, computableInPolyTime_evalCtExec,
    computableInPolyTime_evalSimExec⟩

end CslibFrontierTests.Crypto.BGG14ABE
