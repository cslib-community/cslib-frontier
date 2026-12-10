/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Arithmetic.EvaluationTime
import CslibFrontier.Computability.Circuit.Boolean.Comparison.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Layered.Compile.Correctness
import CslibFrontier.Computability.Circuit.Boolean.Layered.Compile.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Layered.Compile.Size
import CslibFrontier.Computability.Circuit.Boolean.Layered.Padding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Modular.InnerProduct.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Modular.Subtract.PolyTime
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Encoding.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.ZMod.Basic

/-!
Consolidated tests for layered Boolean circuit compilation, layered padding (including the
restricted-axiom guard for `WellFormed.padTo`), and signature-generic circuit codes / typed
`@[fun_prop]` rules.
-/

namespace CslibFrontierTests.CircuitLayering

open Cslib.Circuits Boolean Boolean.Layered Turing.MultiTapeTM
open Cslib.BitString (readPositions)

private def deadWiring : Circuit signature 2 3 :=
  (Circuit.ofCode (σ := signature) 2 3
    ([(.not, [0]), (.not, [2]), (.not, [3]), (.not, [4])], [1, 0, 1])).get (by decide)

-- Kernel reduction checks the concrete compiler output without trusting native evaluation.
-- Deeper unused gates do not spend a key transition. Ordering and repetitions remain free.
example : deadWiring.program.depth = 4 ∧ deadWiring.depth = 0 := by decide +kernel
example : compile 2 deadWiring.code = ([], [1, 0, 1]) := by decide +kernel
example : readPositions (compile 2 deadWiring.code).2
    (eval [false, true] (compile 2 deadWiring.code).1) = [true, false, true] := by decide +kernel

private def noOutputs : Circuit signature 2 0 := ⟨deadWiring.program, Fin.elim0⟩

example : noOutputs.size = 4 ∧ noOutputs.depth = 0 := by decide +kernel
example : compile 2 noOutputs.code = ([], []) := by decide +kernel

private def constants : Circuit signature 0 2 :=
  (Circuit.ofCode (σ := signature) 0 2
    ([(.const true, []), (.const false, [])], [1, 0])).get (by decide)

-- The first layer creates working slots from no inputs; no initialization level is added.
example : WellFormed 0 (compile 0 constants.code).1 ∧
    (compile 0 constants.code).1.length = 2 :=
  ⟨wellFormed_compile constants, by decide +kernel⟩
example : readPositions (compile 0 constants.code).2 (eval [] (compile 0 constants.code).1) =
    [false, true] := by decide +kernel

private def disjunction : Circuit signature 2 1 :=
  (Circuit.ofCode (σ := signature) 2 1 ([(.or, [0, 1])], [2])).get (by decide)

-- OR needs both scratch slots and both microlevels. Check all four assignments.
example : ∀ a b : Bool,
    readPositions (compile 2 disjunction.code).2 (eval [a, b] (compile 2 disjunction.code).1) =
      [a || b] := by decide +kernel

private def shared : Circuit signature 2 4 :=
  (Circuit.ofCode (σ := signature) 2 4
    ([(.or, [0, 1]), (.and, [2, 0]), (.not, [2]), (.or, [3, 4]), (.and, [5, 0])],
      [5, 2, 5, 6])).get (by decide)

-- A shared diamond, an edge skipping several depths, and a repeated output retain their DAG
-- semantics. Every original gate has a single persistent value slot.
example : shared.depth = 4 ∧ (compile 2 shared.code).1.length = 8 := by decide +kernel
example : ∀ a b : Bool,
    readPositions (compile 2 shared.code).2 (eval [a, b] (compile 2 shared.code).1) =
      let t := a || b
      let u := (t && a) || !t
      [u, t, u, u && a] := by decide +kernel

example (x : Fin 2 → Bool) :
    readPositions (compile 2 shared.code).2 (eval (List.ofFn x) (compile 2 shared.code).1) =
      List.ofFn (shared.eval interpretation x) ∧
    ∀ i ∈ (compile 2 shared.code).2,
      i < (eval (List.ofFn x) (compile 2 shared.code).1).length :=
  ⟨readPositions_eval_compile shared x,
    by simpa only [length_eval, List.length_ofFn] using outputs_valid_compile shared⟩

-- The size bound includes the complete encoded result, including binary repeated selectors.
example :
    shared.size = 5 ∧ shared.depth = 4 ∧
    (encCompiled (compile 2 shared.code)).length ≤ 28249 := by
  have hsize : shared.size = 5 := by decide +kernel
  have hdepth : shared.depth = 4 := by decide +kernel
  refine ⟨hsize, hdepth, (length_encCompiled_compile_le shared).trans ?_⟩
  rw [hsize, hdepth]
  decide +kernel

-- Malformed huge binary references do not turn into huge unary clocks.
example : depthCode 0 ([(.or, [2 ^ 100, 2 ^ 101])], [0]) = 1 := by decide +kernel
example : (compile 0 ([(.or, [2 ^ 100, 2 ^ 101])], [0])).1.length = 2 := by decide +kernel

-- The original raw interpreter defaults a missing argument to false; the compiler's raw
-- fallback uses wire 0. Correctness is therefore intentionally stated for typed codes.
example : evalCode interpretation false [true] [(.not, [])] = [true, true] := by decide +kernel
example : readPositions (compile 1 ([(.not, [])], [1])).2
    (eval [true] (compile 1 ([(.not, [])], [1])).1) = [false] := by decide +kernel

-- One actual native compiler handles varying input and output counts, including invalid code.
example : ComputableInPolyTime
    (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => compile p.1 p.2)
    (encProd encUnary encCode) encCompiled := by fun_prop

end CslibFrontierTests.CircuitLayering

namespace CslibFrontierTests.CircuitLayerPadding

open Cslib.Circuits.Boolean.Layered Turing.MultiTapeTM
open Cslib.BitString (readPositions)

private def shared : List (List Node) :=
  [[.nand 0 1], [.copy 0, .nand 0 0, .copy 0]]

-- Padding preserves sharing and repeated output positions while reaching the target count.
example : WellFormed 2 shared := by simp [shared, WellFormed, Node.Valid]
example : WellFormed 2 (padTo 2 5 shared) :=
  (show WellFormed 2 shared by simp [shared, WellFormed, Node.Valid]).padTo 5
example : (padTo 2 5 shared).length = 5 ∧ outputWidth 2 (padTo 2 5 shared) = 3 := by
  decide +kernel
example : ∀ a b : Bool, eval [a, b] (padTo 2 5 shared) =
    [!(a && b), a && b, !(a && b)] := by decide +kernel

-- With no original layers, padding carries the original row and free output permutation.
example : readPositions [1, 0, 1] (eval [false, true] (padTo 2 3 [])) =
    [true, false, true] := by decide +kernel
example (inputs : List Bool) (target : ℕ) :
    eval inputs (padTo inputs.length target []) = inputs := by simp

-- Constants create a nonempty row from no inputs. Empty rows also remain valid through copies.
example : WellFormed 0 (padTo 0 4 [[.const true, .const false]]) :=
  (show WellFormed 0 [[.const true, .const false]] by simp [WellFormed, Node.Valid]).padTo 4
example : eval [] (padTo 0 4 [[.const true, .const false]]) = [true, false] := by
  decide +kernel
example : WellFormed 0 (padTo 0 3 []) ∧ (padTo 0 3 []).length = 3 ∧
    eval [] (padTo 0 3 []) = [] := by
  exact ⟨(wellFormed_nil 0).padTo 3, by decide +kernel⟩
example : outputWidth 1 (padTo 1 4 [[]]) = 0 ∧
    eval [true] (padTo 1 4 [[]]) = [] := by decide +kernel

-- Padding does not truncate a schedule whose length already exceeds the requested budget.
example : padTo 2 1 shared = shared := by decide +kernel
example : padTo 2 0 shared = shared := by decide +kernel

-- Huge invalid binary references retain their existing false fallback through padding.
example : eval [] (padTo 0 3 [[.copy (2 ^ 100)]]) = [false] := by decide +kernel

-- The certificate is uniform in both unary parameters and the complete raw schedule.
example : ComputableInPolyTime
    (fun p : ℕ × ℕ × List (List Node) => padTo p.1 p.2.1 p.2.2)
    (encProd encUnary (encProd encUnary (encList (encList encNode))))
    (encList (encList encNode)) := by fun_prop

/--
info: 'Cslib.Circuits.Boolean.Layered.WellFormed.padTo' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WellFormed.padTo

end CslibFrontierTests.CircuitLayerPadding

namespace CslibFrontierTests.CircuitGenericCodes

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Gate replacement with an unused zero-gate implementation -/

private abbrev unarySignature : Signature where
  Op := Bool
  Arity _ := 1

private def unaryGate : Circuit unarySignature 1 1 := Circuit.oneGate true id

private def replaceUnary : Bool → Circuit unarySignature 1 1
  | true => unaryGate.comp unaryGate
  | false => Circuit.wiring unarySignature id

-- Two source gates expand to four. The second block starts by reading the first block's output.
example : ((unaryGate.comp unaryGate).simulate replaceUnary).code =
    ([(true, [0]), (true, [1]), (true, [2]), (true, [3])], [4]) := by
  rw [Circuit.code_simulate_uniform (unaryGate.comp unaryGate) (τ := unarySignature)
    replaceUnary (B := 2) (by decide) (by decide)]
  decide

/-! ### 1. Arithmetic circuits over `ZMod 5`: `code`, `ofCode`, `compCode`, `evalOutputs` -/

/-- `x₀ + 2` and `x₀ * x₁` in parallel over `ZMod 5`: `(x₀, x₁) ↦ (x₀ + 2, x₀ * x₁)`. -/
private def zmodPairCircuit : Circuit (arithSignature (ZMod 5)) 2 2 :=
  let c2 : Circuit (arithSignature (ZMod 5)) 2 1 :=
    Circuit.oneGate (ArithOp.const 2) Fin.elim0
  let sum : Circuit (arithSignature (ZMod 5)) 2 1 :=
    (Circuit.oneGate ArithOp.add id).comp
      ((Circuit.wiring (arithSignature (ZMod 5)) fun _ => 0).append c2)
  let prod : Circuit (arithSignature (ZMod 5)) 2 1 :=
    Circuit.oneGate ArithOp.mul ![0, 1]
  sum.append prod

/-- Add two inputs `(y₀, y₁) ↦ y₀ + y₁` over `ZMod 5`. -/
private def zmodAddCircuit : Circuit (arithSignature (ZMod 5)) 2 1 :=
  Circuit.oneGate ArithOp.add ![0, 1]

/-- `evalOutputs` on `arithSignature (ZMod 5)` evaluates `(3 + 2) + (3 * 4) = 0 + 2 = 2 (mod 5)`. -/
example :
    let composed := zmodAddCircuit.comp zmodPairCircuit
    evalOutputs (arithInterpretation (ZMod 5)) 0 composed.code [3, 4] = [2] := by
  decide

/-! ### 2. Infinite operation signature `arithSignature ℚ`: `balancedCode` & typed `@[fun_prop]` -/

/-- Binary encoding of `ArithOp ℚ` via `encRat`. -/
private abbrev encRatOp : ArithOp ℚ ↪ List Bool :=
  ArithOp.encoding encRat

/-- Single rational addition gate `(x, y) ↦ x + y`. -/
private def ratAddGate : Circuit (arithSignature ℚ) 2 1 :=
  Circuit.oneGate ArithOp.add ![0, 1]

/-- Single rational multiplication gate `(x, y) ↦ x * y`. -/
private def ratMulGate : Circuit (arithSignature ℚ) 2 1 :=
  Circuit.oneGate ArithOp.mul ![0, 1]

/-- Constant rational circuit on `n` inputs emitting `q : ℚ`. -/
private def ratConst (n : ℕ) (q : ℚ) : Circuit (arithSignature ℚ) n 1 :=
  Circuit.oneGate (ArithOp.const q) Fin.elim0

/-- `Circuit.balancedCode` is polynomial-time even over the infinite operation type `ArithOp ℚ`
(no `[Finite σ.Op]` assumption). -/
example :
    ComputableInPolyTime
      (fun p : ℕ × List (List (ArithOp ℚ × List ℕ) × List ℕ) =>
        Circuit.balancedCode p.1 ratAddGate.code (ratConst p.1 0).code p.2)
      (encProd encNat (encList (Circuit.encCode encRatOp)))
      (Circuit.encCode encRatOp) := by
  have hn : ComputableInPolyTime
      (fun p : ℕ × List (List (ArithOp ℚ × List ℕ) × List ℕ) => p.1)
      (encProd encNat (encList (Circuit.encCode encRatOp))) encNat :=
    fst encNat _
  have hzero : ComputableInPolyTime
      (fun p : ℕ × List (List (ArithOp ℚ × List ℕ) × List ℕ) => (ratConst p.1 0).code)
      (encProd encNat (encList (Circuit.encCode encRatOp))) (Circuit.encCode encRatOp) := by
    unfold ratConst
    exact Circuit.computableInPolyTime_code_oneGate (σ := arithSignature ℚ) (encOp := encRatOp)
      (ArithOp.const 0) hn fun j => Fin.elim0 j
  exact Circuit.computableInPolyTime_balancedCode hn (const ratAddGate.code) hzero (snd encNat _)

/-- Typed `@[fun_prop]` proves polynomial-time code generation for a composed family of rational
arithmetic circuits directly from `(·.code)`, with no shadow `*Code` definitions. -/
private theorem computableInPolyTime_ratAffineProd :
    ComputableInPolyTime
      (fun n : ℕ =>
        (ratMulGate.comp
          ((Circuit.wiring (arithSignature ℚ) fun _ : Fin 1 => (0 : Fin (n + 1))).append
            (ratConst (n + 1) 1))).code)
      encUnary (Circuit.encCode encRatOp) := by
  have hnb : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat := unary_to_binary
  have hn1 : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encNat := by fun_prop
  have hw0 : Circuit.ComputableCircuitCode
      (fun n => Circuit.wiring (arithSignature ℚ) fun _ : Fin 1 => (0 : Fin (n + 1)))
      encUnary encRatOp :=
    Circuit.computableCircuitCode_wiring (const 1) (const 0)
  have hc1 : Circuit.ComputableCircuitCode
      (fun n => ratConst (n + 1) 1) encUnary encRatOp :=
    Circuit.computableCircuitCode_of_computableInPolyTime
      (Circuit.computableInPolyTime_code_oneGate (σ := arithSignature ℚ) (encOp := encRatOp)
        (ArithOp.const 1) hn1 fun j => Fin.elim0 j)
  fun_prop

/-! ### 3. Non-Boolean ternary threshold gate: generic `computableInPolyTime_evalOutputs` -/

/-- A single ternary majority gate signature (fan-in 3, neither De Morgan nor binary arithmetic). -/
private abbrev maj3Signature : Signature where
  Op := Unit
  Arity _ := 3

private def maj3Interp : Interpretation maj3Signature Bool :=
  fun _ args =>
    (args 0 && args 1) || (args 0 && args 2) || (args 1 && args 2)

private def encUnit : Unit ↪ List Bool :=
  ⟨fun _ => [], fun _ _ _ => rfl⟩

/-- Generic `computableInPolyTime_evalOutputs` certifies polynomial-time evaluation of runtime
ternary-majority codes without any signature-specific casework. -/
example :
    ComputableInPolyTime
      (fun p : (List (Unit × List ℕ) × List ℕ) × List Bool =>
        evalOutputs maj3Interp false p.1 p.2)
      (encProd (Circuit.encCode encUnit) (encList encBool))
      (encList encBool) := by
  have hc := fst (Circuit.encCode encUnit) (encList encBool)
  have hx := snd (Circuit.encCode encUnit) (encList encBool)
  exact Circuits.computableInPolyTime_evalOutputs maj3Interp false hc hx

/-! ### 4. Signature-polymorphic & Boolean shadow-free typed `@[fun_prop]` compositions -/

/-- Over any `Signature` and explicit `encOp`, `fun_prop` certifies
`((d x).comp ((c x).append (Circuit.id σ (n x)))).code` directly from plain
`ComputableInPolyTime` hypotheses on `(d x).code` and `(c x).code`. -/
private theorem computableInPolyTime_genericComp {σ : Signature} {encOp : σ.Op ↪ List Bool}
    {α : Type} {enc : α ↪ List Bool} {n m p : α → ℕ}
    {d : (a : α) → Circuit σ (m a + n a) (p a)} {c : (a : α) → Circuit σ (n a) (m a)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime (fun a => (d a).code) enc (Circuit.encCode encOp))
    (hc : ComputableInPolyTime (fun a => (c a).code) enc (Circuit.encCode encOp)) :
    ComputableInPolyTime
      (fun a => ((d a).comp ((c a).append (Circuit.id σ (n a)))).code)
      enc (Circuit.encCode encOp) := by
  have hnb : ComputableInPolyTime n enc encNat := unary_to_binary.comp hn
  fun_prop

/-- Inline composition of `Modular.subtract`, `Modular.multiply`, and `minCircuit` certified
directly by `fun_prop` without any shadow `*Code` definitions. -/
private theorem computableInPolyTime_subtract_multiply_min :
    ComputableInPolyTime
      (fun w : ℕ =>
        ((Modular.subtract w).comp ((Modular.multiply w).append (minCircuit w))).code)
      encUnary Boolean.encCode := by
  have hwb : ComputableInPolyTime (fun w : ℕ => w) encUnary encNat := unary_to_binary
  fun_prop

/-- Inline composition of `Modular.subtract` over `Modular.innerProduct`, `replicate`, and
`keyedMinCircuit` certified directly by `fun_prop` without shadow `*Code` definitions. -/
private theorem computableInPolyTime_composedInnerProduct :
    ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (((Modular.subtract p.2).comp
          ((Modular.innerProduct p.1 p.2).append (Modular.innerProduct p.1 p.2))).replicate
            p.1).code)
      (encProd encUnary encUnary) Boolean.encCode := by
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encProd encUnary encUnary) encNat :=
    unary_to_binary.comp (fst encUnary encUnary)
  have hw : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encProd encUnary encUnary) encNat :=
    unary_to_binary.comp (snd encUnary encUnary)
  fun_prop

example :
    ComputableInPolyTime
      (fun p : ℕ × ℕ => (keyedMinCircuit p.1 p.2).code)
      (encProd encUnary encUnary) Boolean.encCode := by
  fun_prop

end CslibFrontierTests.CircuitGenericCodes
