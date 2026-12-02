/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.GSW.DecryptionCircuit
import all CslibFrontier.Crypto.Computational.Homomorphic.GSW.DecryptionCircuit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Circuit.Boolean.Modular.InnerProduct.PolyTime
public import CslibFrontier.Computability.Circuit.Boolean.Modular.Subtract.PolyTime
public import CslibFrontier.Computability.Circuit.Boolean.Layered.Compile.PolyTime
public import CslibFrontier.Crypto.Computational.Homomorphic.Circuit.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Tactic.PolyTime

/-!
# Native generation of complete GSW decryption circuits

Unary dimension and word width generate the full code of the actual raw-input decryptor, without
an assumed generator or runtime certificate. All matrix selectors and arithmetic circuits are
charged, even on inputs outside key-generation or encryption support.

The code equation is proved stage by stage against the private row selectors and decoder
(`selectedRow`, `rowInputs`, `productInputs`, `decodeWord`) of `GSW.DecryptionCircuit`, which this
module reads through `import all`.

## Main results

* `Cslib.Crypto.Homomorphic.GSW.DecryptionCircuit.code_eq_code`: exact generated code.
* `Cslib.Crypto.Homomorphic.GSW.DecryptionCircuit.computableInPolyTime_code`: public generator.
-/

public section

namespace Cslib.Crypto.Homomorphic.GSW.DecryptionCircuit

open Circuits Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

local notation "Code" => List (Op × List ℕ) × List ℕ

private def rowCode (n w : ℕ) : Code :=
  ([], (List.range w).map fun i => n * w + (w - 1) * ((n + 1) * w) + i)

private theorem rowCode_eq (n w : ℕ) (hw : 0 < w) :
    rowCode n w = (Circuit.wiring signature (rowInputs n w hw 0)).code := by
  symm
  exact Circuit.code_wiring_eq_map fun i => by
    simp [rowInputs, selectedRow, finProdFinEquiv, Nat.mul_comm, Nat.add_comm,
      Nat.add_left_comm]

private def productInputsCode (n w : ℕ) : Code :=
  ([], List.range (n * w) ++ (List.range (n * w)).map
    (fun i => n * w + (w - 1) * ((n + 1) * w) + (w + i)))

private theorem tail_val (n w : ℕ) (hw : 0 < w) (i : Fin (n * w)) :
    (rowInputs n w hw (finProdFinEquiv.symm i).1.succ
      (finProdFinEquiv.symm i).2).val =
      n * w + (w - 1) * ((n + 1) * w) + (w + i.val) := by
  have he := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at he
  simp only [rowInputs, selectedRow, Fin.val_natAdd, finProdFinEquiv, Equiv.coe_fn_mk,
    Fin.val_zero, Fin.val_succ]
  nlinarith [he]

private theorem productInputsCode_eq (n w : ℕ) (hw : 0 < w) :
    productInputsCode n w = (Circuit.wiring signature (productInputs n w hw)).code := by
  refine Prod.ext rfl ?_
  change List.range (n * w) ++ _ = List.ofFn (fun i => (productInputs n w hw i).val)
  rw [List.ofFn_add]
  change _ ++ _ = List.ofFn (fun i : Fin (n * w) =>
      (productInputs n w hw (Fin.castAdd (n * w) i)).val) ++ _
  congr 1
  · refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp [productInputs]
  · refine List.ext_getElem (by simp) fun i _ hi' => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, productInputs,
      Fin.append_right]
    exact (tail_val n w hw ⟨i, by simpa using hi'⟩).symm

private def decoderCode (w : ℕ) : Code :=
  if w = 0 then ([(.const false, [])], [w])
  else if w = 1 then ([], [0])
  else formulaCode w ((Formula.input (n := 2) 0).xor (.input 1)) ![w - 1, w - 2]

private theorem decoderCode_eq : ∀ w, decoderCode w = (decodeWord w).code
  | 0 => rfl
  | 1 => rfl
  | w + 2 => by
    let wires : Fin 2 → Fin (w + 2) := ![⟨w + 1, by omega⟩, ⟨w, by omega⟩]
    have he : (fun i => (wires i).val) = ![w + 1, w] := funext fun i => by fin_cases i <;> rfl
    have ht := formulaCode_eq_code ((Formula.input (n := 2) 0).xor (.input 1)) wires
    rw [he] at ht
    have hf : (((Formula.input (n := 2) 0).xor (.input 1)).rename wires) =
        (Formula.input ⟨w + 1, by omega⟩).xor (.input ⟨w, by omega⟩) := by
      simp only [Formula.rename, Formula.xor, Formula.and, Formula.or, Formula.not,
        Formula.gate_bind]
      refine congrArg (Formula.gate _) (funext fun i => ?_)
      fin_cases i <;> refine congrArg (Formula.gate _) (funext fun j => ?_) <;> fin_cases j
      · rfl
      · exact congrArg (Formula.gate _) (funext (Fin.cases rfl fun k => k.elim0))
      · exact congrArg (Formula.gate _) (funext (Fin.cases rfl fun k => k.elim0))
      · rfl
    rw [hf] at ht
    simpa [decoderCode, decodeWord] using ht

/-- Generate the full selected-row GSW decryptor, including width-zero fallback behavior. -/
def code (n w : ℕ) : Code :=
  private_decl% (if w = 0 then ([(.const false, [])], [inputWidth n w])
  else compCode (inputWidth n w) (decoderCode w)
    (compCode (inputWidth n w) (Modular.subtract w).code
      (appendCode (inputWidth n w) (rowCode n w)
        (compCode (inputWidth n w) (Modular.innerProduct n w).code
          (productInputsCode n w)))))

/-- The native constructor returns every gate and designated output of the actual circuit. -/
theorem code_eq_code (n w : ℕ) : code n w = (circuit n w).code := by
  rcases eq_or_ne w 0 with rfl | hw
  · rfl
  · have hw' : 0 < w := Nat.pos_of_ne_zero hw
    change (if w = 0 then _ else _) = _
    rw [ite_eq_right hw, decoderCode_eq, rowCode_eq n w hw', productInputsCode_eq n w hw',
      compCode_code, appendCode_code, compCode_code, compCode_code, circuit, dite_eq_left hw']
    rfl

/-- One native polynomial-time algorithm generates the full decryptor from unary parameters. -/
theorem computableInPolyTime_code :
    ComputableInPolyTime (fun p : ℕ × ℕ => code p.1 p.2)
      (encProd encUnary encUnary) encCode := by
  have _ := Modular.computableInPolyTime_innerProduct
  have _ := Modular.computableInPolyTime_subtract
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => rowCode p.1 p.2)
      (encProd encUnary encUnary) encCode :=
    (const []).prod (mapWithInput (range.comp (snd _ _)) (unary_to_binary.comp (by fun_prop)))
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => productInputsCode p.1 p.2)
      (encProd encUnary encUnary) encCode :=
    (const []).prod (listAppend' (range_binary.comp (by fun_prop))
      (mapWithInput (range.comp (by fun_prop)) (unary_to_binary.comp (by fun_prop))))
  have _ : ComputableInPolyTime decoderCode encUnary encCode := by
    have _ : ComputableInPolyTime (fun w : ℕ =>
        formulaCode w ((Formula.input (n := 2) 0).xor (.input 1)) ![w - 1, w - 2])
        encUnary encCode := by
      refine computableInPolyTime_formulaCode _ unary_to_binary fun i => ?_
      fin_cases i
      · exact unary_to_binary.comp (g := fun w => w - 1) (by fun_prop)
      · exact unary_to_binary.comp (g := fun w => w - 2) (by fun_prop)
    polytime [decoderCode]
  polytime [code]

/-- Generate the actual circuit together with its unary input arity in native polynomial time. -/
theorem computableInPolyTime_circuit :
    ComputableInPolyTime (fun p : ℕ × ℕ =>
      (⟨inputWidth p.1 p.2, circuit p.1 p.2⟩ : Σ m, Circuit signature m 1))
      (encProd encUnary encUnary) (encCircuit 1) :=
  ((by fun_prop : ComputableInPolyTime (fun p : ℕ × ℕ => inputWidth p.1 p.2)
      (encProd encUnary encUnary) encUnary).prod computableInPolyTime_code).of_enc_eq fun p => by
    simp only [encCircuit_apply, code_eq_code]

/-- Generate the complete layered NAND augmentation, including its schedule and selectors. -/
theorem computableInPolyTime_layeredAugment :
    ComputableInPolyTime (fun p : ℕ × ℕ =>
      Layered.compile (inputWidth p.1 p.2 + inputWidth p.1 p.2)
        (augmentNand (circuit p.1 p.2)).code)
      (encProd encUnary encUnary) Layered.encCompiled := by
  have hv := (Boolean.computableInPolyTime_arity_code 1).comp
    (computableInPolyTime_augmentNand.comp computableInPolyTime_circuit)
  exact Layered.computableInPolyTime_compile hv.fst' hv.snd'

end Cslib.Crypto.Homomorphic.GSW.DecryptionCircuit
