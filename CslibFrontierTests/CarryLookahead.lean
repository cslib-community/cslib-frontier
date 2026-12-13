/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- module: exempt (reduces non-exposed balancedCode and carryLookahead circuit builders)
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.BalancedCode
import CslibFrontier.Computability.Circuit.Boolean.CarryLookahead.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.CarrySave.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Carry-lookahead, carry-save, and balanced circuit-code tests

Consolidated executable and polynomial-time circuit-generation tests for carry-lookahead
adders, carry-save reducers, and balanced code folds.
-/

namespace CslibFrontierTests.CarryLookahead

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

-- At width zero the carry is the sole output, whereas the modular output is empty.
example (c : Bool) :
    (carryLookahead 0).eval interpretation (fun _ => c) = fun _ => c := by
  funext i
  fin_cases i
  cases c <;> rfl

example : (carryLookaheadAdd 0).eval interpretation Fin.elim0 = Fin.elim0 := by
  funext i
  exact i.elim0

-- Low generate/high kill and low kill/high generate must not be interchanged.
example : (carryLookahead 2).eval interpretation
    (Fin.append (Fin.append ![true, false] ![true, false]) (fun _ => false)) =
      ![false, true, false] := by
  apply (BitString.equivFin 3).injective
  apply Fin.ext
  rw [val_eval_carryLookahead]
  decide

example : (carryLookahead 2).eval interpretation
    (Fin.append (Fin.append ![false, true] ![false, true]) (fun _ => false)) =
      ![false, false, true] := by
  apply (BitString.equivFin 3).injective
  apply Fin.ext
  rw [val_eval_carryLookahead]
  decide

-- Five is not a power of two: carry-in crosses all five positions and becomes the output carry.
example : (carryLookahead 5).eval interpretation
    (Fin.append (Fin.append (fun _ => true) (fun _ => false)) (fun _ => true)) =
      ![false, false, false, false, false, true] := by
  apply (BitString.equivFin 6).injective
  apply Fin.ext
  rw [val_eval_carryLookahead]
  decide

-- The same overflow is discarded by the modular interface.
example : (BitString.equivFin 5 ((carryLookaheadAdd 5).eval interpretation
    (Fin.append (fun _ => true) ![true, false, false, false, false])) : ℕ) = 0 := by
  rw [val_eval_carryLookaheadAdd]
  decide

-- An inactive round retains every summary even at a large binary-encoded distance.
example : (Cslib.Circuits.Boolean.CarryLookahead.step 3 (2 ^ 100)).eval interpretation
    ![true, false, true, false, true, false] = ![true, false, true, false, true, false] := by
  funext i
  fin_cases i <;>
    simp only [Cslib.Circuits.Boolean.CarryLookahead.step,
      Circuit.eval_append, Circuit.eval_pi, Formula.eval_toCircuit,
      Formula.eval_or, Formula.eval_and, Formula.eval_input,
      Cslib.Circuits.Boolean.CarryLookahead.generateFormula,
      Cslib.Circuits.Boolean.CarryLookahead.propagateFormula,
      Cslib.Circuits.Boolean.CarryLookahead.neighbour,
      Formula.eval_or, Formula.eval_and, Formula.eval_input] <;> decide

-- The replacement finishes an existing 4-to-2 carry-save circuit, with every input arbitrary.
example (w : ℕ) (p q : BitString (w + w)) :
    pairVal (((carryLookaheadFinish w).comp (csa4to2 w)).eval interpretation
      (Fin.append p q)) % 2 ^ w = (pairVal p + pairVal q) % 2 ^ w ∧
    BitString.sndBits (((carryLookaheadFinish w).comp (csa4to2 w)).eval interpretation
      (Fin.append p q)) = (fun _ => false) := by
  exact ⟨pairVal_eval_carryLookaheadFinish_csa4to2_mod p q,
    by rw [Circuit.eval_comp]; exact sndBits_eval_carryLookaheadFinish _⟩

example (w : ℕ) : (carryLookaheadAdd w).depth ≤ 8 * (Nat.clog 2 (w + 1) + 1) ∧
    (carryLookaheadAdd w).size ≤ 21 * (w + 1) ^ 2 :=
  ⟨depth_carryLookaheadAdd_le_log w, size_carryLookaheadAdd_le w⟩

-- The actual generated code is accepted by the ordinary checked circuit decoder and has
-- `w + 1` outputs.
example (w : ℕ) :
    Circuit.ofCode (σ := signature) (w + w + 1) (w + 1) (carryLookahead w).code =
      some (carryLookahead w) ∧
    (carryLookahead w).code.2.length = w + 1 :=
  ⟨Circuit.ofCode_code _, by simp [Circuit.code]⟩

/-- A single native algorithm generates full adder codes at an unbounded computed width. -/
theorem growingWidth_polynomialTime :
    ComputableInPolyTime (fun k : ℕ => (carryLookahead (2 * k + 1)).code)
      encUnary encCode :=
  computableInPolyTime_carryLookahead.comp (by fun_prop)

/-- The modular and carry-save finishing generators are also uniform in the unary width. -/
theorem modularAndFinish_polynomialTime :
    ComputableInPolyTime (fun w => ((carryLookaheadAdd w).code,
      (carryLookaheadFinish w).code)) encUnary (encProd encCode encCode) :=
  computableInPolyTime_carryLookaheadAdd.prod
    computableInPolyTime_carryLookaheadFinish

/-- Distances are binary and need not be polynomially bounded as natural numbers. -/
theorem arbitraryDistance_polynomialTime :
    ComputableInPolyTime
      (fun p : ℕ × ℕ => Cslib.Circuits.Boolean.CarryLookahead.stepCode p.1 p.2)
      (encProd encUnary encNat) encCode :=
  Cslib.Circuits.Boolean.CarryLookahead.computableInPolyTime_stepCode
    (fst _ _) (snd _ _)

end CslibFrontierTests.CarryLookahead

namespace CslibFrontierTests.CarrySaveNative

open Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

example : csa3to2Code 0 = ([], []) := by decide
example : csa4to2Code 0 = ([], []) := by decide

-- Three one-bit ones produce a sum bit of one; the carry leaves the one-bit word.
example : (csa3to2Code 1).2.map (evalOutput [true, true, true] (csa3to2Code 1).1) =
    [true, false] := by decide

-- 3+2+1 modulo 4 is represented as the pair (0,2), with the sum word first.
example : (csa3to2Code 2).2.map
    (evalOutput [true, true, false, true, true, false] (csa3to2Code 2).1) =
      [false, false, false, true] := by decide

-- Four two-bit words 1,2,3,1 produce the pair (3,0), whose sum is 7 modulo 4.
example : (csa4to2Code 2).2.map
    (evalOutput [true, false, false, true, true, true, true, false] (csa4to2Code 2).1) =
      [true, true, false, false] := by decide

-- The constant lowest carry saves four gates compared with a padded majority block.
example : (csa3to2Code 3).1.length = 56 ∧ (csa3to2Code 3).2.length = 6 := by decide

private def twice3to2 (w : ℕ) : Circuit signature (w + (w + w)) ((w + w) + (w + w)) :=
  (csa3to2 w).append (csa3to2 w)

/-- A client generates both reducers and feeds their shared-input outputs to a four-to-two
reducer. The full resulting code, not just a size bound, is uniformly native polynomial-time. -/
theorem composed_generator : ComputableInPolyTime
    (fun w => ((csa4to2 w).comp (twice3to2 w)).code) encUnary encCode := by
  have hw := unary_to_binary
  have hn : ComputableInPolyTime (fun w : ℕ => w + (w + w)) encUnary encNat := by fun_prop
  have h := computableInPolyTime_compCode hn computableInPolyTime_csa4to2
    (computableInPolyTime_appendCode hn computableInPolyTime_csa3to2
      computableInPolyTime_csa3to2)
  simpa only [appendCode_code, compCode_code, twice3to2] using h

end CslibFrontierTests.CarrySaveNative

namespace CslibFrontierTests.BalancedCode

open Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

local notation "Code" => List (Op × List ℕ) × List ℕ

private def opCode : Code := ([(Op.and, [0, 1])], [2])
private def unitCode : Code := ([(Op.const false, []), (Op.const true, [])], [1])
private def a : Code := ([(Op.const true, [])], [1])
private def b : Code := ([(Op.const false, []), (Op.not, [1])], [2])
private def c : Code := ([], [0])
private def combine := fun x y => compCode 1 opCode (appendCode 1 x y)

example : balancedCode 1 opCode unitCode [] = unitCode := by decide
-- Neither the expensive unused operator nor the fallback is copied for a singleton.
example : balancedCode 1 (appendCode 2 opCode opCode) unitCode [b] = b := by decide
example : balancedCode 1 opCode unitCode [a, b, c] = combine a (combine b c) := by decide
-- Five leaves have the existing (ab)(c(de)) tree, including unequal and repeated blocks.
example : balancedCode 1 opCode unitCode [a, b, c, b, a] =
    combine (combine a b) (combine c (combine b a)) := by decide
example : balancedCode 1 opCode unitCode [a, b, c, b, a] ≠
    combine (combine (combine a b) (combine c b)) a := by decide

-- Zero-output programs retain dead gates, including the nonempty empty-list fallback.
example : balancedCode 0 ([(Op.const true, [])], [])
    ([(Op.const false, [])], []) [] = ([(Op.const false, [])], []) := by decide
example : (balancedCode 0 ([(Op.const true, [])], [])
    ([(Op.const false, [])], []) (List.replicate 5 ([(Op.const false, [])], []))).1.length = 9 :=
  by decide
-- A huge unused binary arity does not become a loop count.
example : balancedCode (2 ^ 128) opCode unitCode [] = unitCode := by decide

/-- Binary arity stays binary even when it is far larger than all supplied programs. -/
theorem binary_arity_generator : ComputableInPolyTime
    (fun n : ℕ => balancedCode n opCode unitCode [a, b, c]) encNat encCode := by
  fun_prop

private def largerLeaf (w : ℕ) :=
  (csa4to2 w).comp ((csa3to2 w).append (csa3to2 w))

private theorem largerLeaf_native : ComputableInPolyTime
    (fun w => (largerLeaf w).code) encUnary encCode := by
  have hn : ComputableInPolyTime (fun w : ℕ => w + (w + w)) encUnary encNat := by
    have hw := unary_to_binary
    fun_prop
  simpa only [largerLeaf, appendCode_code, compCode_code] using
    computableInPolyTime_compCode hn computableInPolyTime_csa4to2
      (computableInPolyTime_appendCode hn computableInPolyTime_csa3to2
        computableInPolyTime_csa3to2)

private def growingLeaves (p : ℕ × ℕ) :=
  List.replicate p.1 (csa3to2 p.2) ++ [largerLeaf p.2]

example : (growingLeaves (4, 2)).length = 5 ∧
    (largerLeaf 2).size > (csa3to2 2).size := by decide

/-- Both the width and the complete leaf count grow; leaf programs have unequal sizes.
The result is the existing typed carry-save tree, not a separately chosen balanced layout. -/
theorem growing_generator : ComputableInPolyTime
    (fun p : ℕ × ℕ => (Circuit.balanced (csa4to2 p.2) (csa3to2 p.2) (growingLeaves p)).code)
      (encProd encUnary encUnary) encCode := by
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + (p.2 + p.2))
      (encProd encUnary encUnary) encNat := by
    have hw := unary_to_binary.comp (snd encUnary encUnary)
    fun_prop
  have hl : ComputableInPolyTime
      (fun p : ℕ × ℕ => (growingLeaves p).map Circuit.code)
      (encProd encUnary encUnary) (encList encCode) := by
    simp only [growingLeaves, List.map_append, List.map_replicate, List.map_cons, List.map_nil]
    have hlarge : ComputableInPolyTime (fun p : ℕ × ℕ => (largerLeaf p.2).code)
        (encProd encUnary encUnary) encCode :=
      largerLeaf_native.comp (snd encUnary encUnary)
    have hrep : ComputableInPolyTime
        (fun p : ℕ × ℕ => List.replicate p.1 (csa3to2 p.2).code)
        (encProd encUnary encUnary) (encList encCode) := by
      simpa only [Function.comp_def, List.map_const', List.length_range] using
        mapWithInput (f := fun (p : ℕ × ℕ) (_ : ℕ) => (csa3to2 p.2).code)
          (range.comp (fst _ _))
          (computableInPolyTime_csa3to2.comp ((snd _ _).comp (fst _ _)))
    exact listAppend' hrep (cons' hlarge (const []))
  simpa only [Function.comp_def, balancedCode_eq_code] using
    computableInPolyTime_balancedCode hn
      (computableInPolyTime_csa4to2.comp (snd _ _))
      (computableInPolyTime_csa3to2.comp (snd _ _)) hl

example (w count : ℕ) :
    Circuit.ofCode (σ := signature) (w + (w + w)) (w + w)
      (balancedCode (w + (w + w)) (csa4to2 w).code (csa3to2 w).code
        ((growingLeaves (count, w)).map Circuit.code)) =
      some (Circuit.balanced (csa4to2 w) (csa3to2 w) (growingLeaves (count, w))) := by
  rw [balancedCode_eq_code, Circuit.ofCode_code]

example : balancedCode 0 (csa4to2 0).code (zeroPairCircuit 0 0).code [] =
    (zeroPairCircuit 0 0).code := by decide
example : (balancedCode 0 (csa4to2 0).code (zeroPairCircuit 0 0).code []).1.length = 1 := by decide

end CslibFrontierTests.BalancedCode
