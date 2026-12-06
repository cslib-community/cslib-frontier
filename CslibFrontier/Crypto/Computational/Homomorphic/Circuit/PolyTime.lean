/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Circuit
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time generation of NAND-augmented circuits

The concrete augmentation transformer duplicates the encoded circuit, relocates its two input
blocks, and connects their outputs to the fixed two-gate NAND circuit. Existing code composition
certificates account for every binary wire lookup and relocation and the complete emitted code.
The circuit encoding records its input count in unary and its wire indices in binary.

## Main results

* `Cslib.Crypto.Homomorphic.computableInPolyTime_augmentNand`: uniform polynomial-time
  construction of the actual NAND augmentation.

## References

* [C. Gentry, *Fully Homomorphic Encryption Using Ideal Lattices*, Section 2][Gentry2009]
-/

@[expose] public section

namespace Cslib.Crypto.Homomorphic

open Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

private def augmentCode (n : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    List (Op × List ℕ) × List ℕ :=
  compCode (n + n) nandCircuit.code (appendCode (n + n)
    (compCode (n + n) code ([], List.range n))
    (compCode (n + n) code ([], (List.range n).map (fun i => n + i))))

private theorem code_augmentNand {n : ℕ} (D : Circuit signature n 1) :
    (augmentNand D).code = augmentCode n D.code := by
  unfold augmentNand Circuit.parallel
  rw [← compCode_code, ← appendCode_code, ← compCode_code, ← compCode_code,
    Circuit.code_wiring_castAdd,
    Circuit.code_wiring_eq_map (f := (Fin.natAdd n : Fin n → Fin (n + n))) fun _ => rfl]
  rfl

/-- Generate the concrete NAND augmentation in uniform polynomial time. The input arity and
all gates, wire indices and output references are read and written through `encCircuit 1`. -/
@[fun_prop] theorem computableInPolyTime_augmentNand :
    ComputableInPolyTime
      (fun D : Σ n, Circuit signature n 1 => ⟨D.1 + D.1, augmentNand D.2⟩)
      (encCircuit 1) (encCircuit 1) := by
  have haug : ComputableInPolyTime
      (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => (p.1 + p.1, augmentCode p.1 p.2))
      (encProd encUnary encCode) (encProd encUnary encCode) := by
    have hidx : ComputableInPolyTime
        (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => List.range p.1)
        (encProd encUnary encCode) (encList encNat) := range_binary.comp (fst _ _)
    have _ : ComputableInPolyTime
        (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => ([], List.range p.1))
        (encProd encUnary encCode) encCode := (const []).prod hidx
    have _ : ComputableInPolyTime
        (fun p : ℕ × (List (Op × List ℕ) × List ℕ) =>
          ([], (List.range p.1).map (fun i => p.1 + i)))
        (encProd encUnary encCode) encCode :=
      (const []).prod (mapWithInput (range.comp (fst _ _)) (unary_to_binary.comp (by fun_prop)))
    unfold augmentCode
    fun_prop
  exact (haug.comp (Boolean.computableInPolyTime_arity_code 1)).of_enc_eq fun D => by
    simp only [encCircuit_apply, code_augmentNand, Function.comp_apply]

end Cslib.Crypto.Homomorphic
