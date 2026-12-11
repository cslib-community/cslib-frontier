/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Circuit.Balanced
import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Circuit.Boolean.DepthTime
import CslibFrontier.Computability.Circuit.Boolean.DepthTime.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Encoding.PartialDecoder
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Logarithmic-depth fan-in-2 De Morgan verification of arbitrary De Morgan circuits

This module formalizes the fan-in-2 (`NC¹`) De Morgan analogue of Williams's Lemma 3.1
gate-consistency verifier ([Williams2014], Lemma 3.1): given an arbitrary single-output De Morgan
circuit `B : Circuit Boolean.signature q 1` (of arbitrary polynomial depth) and a candidate
multi-output De Morgan wire-evaluator `E : Circuit Boolean.signature q B.size`, we verify every
gate equation of `B` in parallel with constant-depth (`≤ 4`) fan-in-2 mismatch formulas and combine
them via `Circuit.balanced` using a binary `OR` tree of depth `⌈log₂ B.size⌉`:

* `verifyDeMorganBM B E`: fan-in-2 De Morgan circuit of size `≤ E.size + 8 * B.size + 1` and depth
  `≤ E.depth + ⌈log₂ B.size⌉ + 4` evaluating to `false` on `idx` iff `E` computes the exact gate
  trace `B.program.eval` on `idx` (`eval_verifyDeMorganBM_eq_false_iff`).
* `extractOutput0BM B E`: zero-overhead output projection from `E` matching `B.outputs 0`,
  yielding the pointwise acceptance-count sandwich
  `(extractOutput0BM B E).satCount ≤ B.satCount + (verifyDeMorganBM B E).satCount`
  (`satCount_extractOutput0BM_le_add_verifyDeMorganBM`).
* `verifyAndOutputBM B E`: binary `OR` of `verifyDeMorganBM B E` and `extractOutput0BM B E`,
  unsatisfiable iff `E` computes `B.program.eval` AND `B` is unsatisfiable
  (`not_mem_CircuitSAT_verifyAndOutputBM_iff`), with size `≤ 2 * E.size + 8 * B.size + 2` and
  depth `≤ E.depth + ⌈log₂ B.size⌉ + 5`.
* `exists_wireEvaluatorBM_of_evalCircuits`: universal wire-evaluator simulation via
  `circuitEvalLanguage` ([Williams2014], Lemma 5.1) over the De Morgan basis, producing a valid
  `E` of size `B.size * (sE N + 2)` and depth `dE N + 1` with polynomial binary code length
  (`length_encCode_boolean_le`).
* `decodeWireEvalBM`, `verifyCircuitBM`, `outputCircuitBM`, `verifyAndOutputCertBM`: total
  size- and depth-guarded certificate decoders and native `MultiTapeTM` polynomial-time circuit
  compilers (`computableInPolyTime_verifyCircuitBM`, `computableInPolyTime_outputCircuitBM`,
  `computableInPolyTime_verifyAndOutputCertBM`), checking exact circuit depth via
  `Boolean.computableInPolyTime_depthCode`.

## Main definitions

* `Cslib.Complexity.AlgorithmsToLowerBounds.verifyDeMorganBM`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.extractOutput0BM`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.verifyAndOutputBM`: log-depth fan-in-2 De Morgan
  gate-consistency verifier and combined UNSAT verifier.
* `Cslib.Complexity.AlgorithmsToLowerBounds.decodeWireEvalBM`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.verifyCircuitBM`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.outputCircuitBM`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.verifyAndOutputCertBM`: size/depth-guarded certificate
  decoders and total query compilers.

## Main results

* `Cslib.Complexity.AlgorithmsToLowerBounds.size_verifyDeMorganBM_le`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.depth_verifyDeMorganBM_le`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.eval_verifyDeMorganBM_eq_false_iff`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.satCount_extractOutput0BM_le_add_verifyDeMorganBM`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.not_mem_CircuitSAT_verifyAndOutputBM_iff`.
* `Cslib.Complexity.AlgorithmsToLowerBounds.length_encCode_boolean_le`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.exists_wireEvaluatorBM_of_evalCircuits`.
* `Cslib.Complexity.AlgorithmsToLowerBounds.computableInPolyTime_verifyCircuitBM`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.computableInPolyTime_outputCircuitBM`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.computableInPolyTime_verifyAndOutputCertBM`.

## References

* [R. Williams, *Improving Exhaustive Search Implies Superpolynomial Lower Bounds*][Williams2010]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*, Lemma 3.1 and Lemma 5.1][Williams2014]
-/

public section

namespace Cslib.Complexity.AlgorithmsToLowerBounds

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean

/-! ### 1. Constant-depth fan-in-2 De Morgan mismatch gadgets and log-depth verifier -/

section VerifyDeMorganBM

private def bmMismatchConstFalse : Formula Boolean.signature 1 :=
  Formula.input 0

private def bmMismatchConstTrue : Formula Boolean.signature 1 :=
  (Formula.input (σ := Boolean.signature) (n := 1) 0).not

private def bmMismatchNot : Formula Boolean.signature 2 :=
  let v0 : Formula Boolean.signature 2 := Formula.input 0
  let v1 : Formula Boolean.signature 2 := Formula.input 1
  (v0.and v1).or (v0.not.and v1.not)

private def bmMismatchAnd : Formula Boolean.signature 3 :=
  let v0 : Formula Boolean.signature 3 := Formula.input 0
  let v1 : Formula Boolean.signature 3 := Formula.input 1
  let v2 : Formula Boolean.signature 3 := Formula.input 2
  (v0.and (v1.and v2).not).or (v0.not.and (v1.and v2))

private def bmMismatchOr : Formula Boolean.signature 3 :=
  let v0 : Formula Boolean.signature 3 := Formula.input 0
  let v1 : Formula Boolean.signature 3 := Formula.input 1
  let v2 : Formula Boolean.signature 3 := Formula.input 2
  (v0.and (v1.or v2).not).or (v0.not.and (v1.or v2))

private theorem eval_bmMismatchConstFalse (v : BitString 1) :
    bmMismatchConstFalse.eval Boolean.interpretation v = (v 0 != false) := by
  simp only [bmMismatchConstFalse, Formula.eval]
  cases v 0 <;> rfl

private theorem eval_bmMismatchConstTrue (v : BitString 1) :
    bmMismatchConstTrue.eval Boolean.interpretation v = (v 0 != true) := by
  simp only [bmMismatchConstTrue, Formula.eval_not, Formula.eval_input]
  cases v 0 <;> rfl

private theorem eval_bmMismatchNot (v : BitString 2) :
    bmMismatchNot.eval Boolean.interpretation v = (v 0 != !v 1) := by
  simp only [bmMismatchNot, Formula.eval_or, Formula.eval_and, Formula.eval_not, Formula.eval_input]
  cases v 0 <;> cases v 1 <;> rfl

private theorem eval_bmMismatchAnd (v : BitString 3) :
    bmMismatchAnd.eval Boolean.interpretation v = (v 0 != (v 1 && v 2)) := by
  simp only [bmMismatchAnd, Formula.eval_or, Formula.eval_and, Formula.eval_not, Formula.eval_input]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl

private theorem eval_bmMismatchOr (v : BitString 3) :
    bmMismatchOr.eval Boolean.interpretation v = (v 0 != (v 1 || v 2)) := by
  simp only [bmMismatchOr, Formula.eval_or, Formula.eval_and, Formula.eval_not, Formula.eval_input]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl

private theorem size_bmMismatchConstFalse : bmMismatchConstFalse.size ≤ 7 := by
  simp only [bmMismatchConstFalse, Formula.size_input]; omega

private theorem size_bmMismatchConstTrue : bmMismatchConstTrue.size ≤ 7 := by
  simp only [bmMismatchConstTrue, Formula.size_not, Formula.size_input]; omega

private theorem size_bmMismatchNot : bmMismatchNot.size ≤ 7 := by
  simp only [bmMismatchNot, Formula.size_or, Formula.size_and, Formula.size_not,
    Formula.size_input]
  omega

private theorem size_bmMismatchAnd : bmMismatchAnd.size ≤ 7 := by
  simp only [bmMismatchAnd, Formula.size_or, Formula.size_and, Formula.size_not,
    Formula.size_input]
  omega

private theorem size_bmMismatchOr : bmMismatchOr.size ≤ 7 := by
  simp only [bmMismatchOr, Formula.size_or, Formula.size_and, Formula.size_not,
    Formula.size_input]
  omega

private theorem depth_bmMismatchConstFalse : bmMismatchConstFalse.depth ≤ 4 := by
  simp only [bmMismatchConstFalse, Formula.depth_input]; omega

private theorem depth_bmMismatchConstTrue : bmMismatchConstTrue.depth ≤ 4 := by
  simp only [bmMismatchConstTrue, Formula.depth_not, Formula.depth_input]; omega

private theorem depth_bmMismatchNot : bmMismatchNot.depth ≤ 4 := by
  simp only [bmMismatchNot, Formula.depth_or, Formula.depth_and, Formula.depth_not,
    Formula.depth_input]
  omega

private theorem depth_bmMismatchAnd : bmMismatchAnd.depth ≤ 4 := by
  simp only [bmMismatchAnd, Formula.depth_or, Formula.depth_and, Formula.depth_not,
    Formula.depth_input]
  omega

private theorem depth_bmMismatchOr : bmMismatchOr.depth ≤ 4 := by
  simp only [bmMismatchOr, Formula.depth_or, Formula.depth_and, Formula.depth_not,
    Formula.depth_input]
  omega

private theorem size_formula_rename {σ : Signature} {n m : ℕ} (f : Fin n → Fin m)
    (F : Formula σ n) : (F.rename f).size = F.size := by
  induction F with
  | input _ => rfl
  | gate _ _ ih =>
    simp only [Formula.rename, Formula.gate_bind, Formula.size]
    congr 1
    exact Finset.sum_congr rfl fun a _ => ih a

private theorem depth_formula_rename {σ : Signature} {n m : ℕ} (f : Fin n → Fin m)
    (F : Formula σ n) : (F.rename f).depth = F.depth := by
  induction F with
  | input _ => rfl
  | gate _ _ ih =>
    simp only [Formula.rename, Formula.gate_bind, Formula.depth]
    congr 1
    exact Finset.sup_congr rfl fun a _ => ih a

private def wireFin {q s : ℕ} (w : Wire q s) : Fin (q + s) :=
  ⟨w.toNat, Wire.toNat_lt w⟩

private theorem finAppend_wireFin {q s : ℕ} (x : BitString q) (e : Fin s → Bool) (w : Wire q s) :
    Fin.append x e (wireFin w) = Wire.elim x e w := by
  cases w with
  | input i =>
    have h : wireFin (Wire.input (gateCount := s) i) = Fin.castAdd s i := Fin.ext rfl
    rw [h, Fin.append_left]
    rfl
  | gate k =>
    have h : wireFin (Wire.gate (inputCount := q) k) = Fin.natAdd q k := Fin.ext rfl
    rw [h, Fin.append_right]
    rfl

private def gateMismatchBM {q m_out : ℕ} (D : Circuit Boolean.signature q m_out) (k : Fin D.size) :
    Circuit Boolean.signature (q + D.size) 1 :=
  let outFin : Fin (q + D.size) := ⟨q + k.val, by omega⟩
  match D.program.lines k with
  | ⟨.const false, _⟩ => (bmMismatchConstFalse.rename fun _ => outFin).toCircuit
  | ⟨.const true, _⟩ => (bmMismatchConstTrue.rename fun _ => outFin).toCircuit
  | ⟨.not, ws⟩ => (bmMismatchNot.rename ![outFin, wireFin (ws 0)]).toCircuit
  | ⟨.and, ws⟩ => (bmMismatchAnd.rename ![outFin, wireFin (ws 0), wireFin (ws 1)]).toCircuit
  | ⟨.or, ws⟩ => (bmMismatchOr.rename ![outFin, wireFin (ws 0), wireFin (ws 1)]).toCircuit

private theorem size_gateMismatchBM_le {q m_out : ℕ} (D : Circuit Boolean.signature q m_out)
    (k : Fin D.size) : (gateMismatchBM D k).size ≤ 7 := by
  unfold gateMismatchBM
  rcases D.program.lines k with ⟨op, ws⟩
  cases op with
  | const b =>
    cases b
    · rw [Formula.size_toCircuit, size_formula_rename]; exact size_bmMismatchConstFalse
    · rw [Formula.size_toCircuit, size_formula_rename]; exact size_bmMismatchConstTrue
  | not => rw [Formula.size_toCircuit, size_formula_rename]; exact size_bmMismatchNot
  | and => rw [Formula.size_toCircuit, size_formula_rename]; exact size_bmMismatchAnd
  | or => rw [Formula.size_toCircuit, size_formula_rename]; exact size_bmMismatchOr

private theorem depth_gateMismatchBM_le {q m_out : ℕ} (D : Circuit Boolean.signature q m_out)
    (k : Fin D.size) : (gateMismatchBM D k).depth ≤ 4 := by
  unfold gateMismatchBM
  rcases D.program.lines k with ⟨op, ws⟩
  cases op with
  | const b =>
    cases b
    · exact (Formula.depth_toCircuit_le _).trans
        (by rw [depth_formula_rename]; exact depth_bmMismatchConstFalse)
    · exact (Formula.depth_toCircuit_le _).trans
        (by rw [depth_formula_rename]; exact depth_bmMismatchConstTrue)
  | not =>
    exact (Formula.depth_toCircuit_le _).trans
      (by rw [depth_formula_rename]; exact depth_bmMismatchNot)
  | and =>
    exact (Formula.depth_toCircuit_le _).trans
      (by rw [depth_formula_rename]; exact depth_bmMismatchAnd)
  | or =>
    exact (Formula.depth_toCircuit_le _).trans
      (by rw [depth_formula_rename]; exact depth_bmMismatchOr)

private theorem eval_gateMismatchBM {q m_out : ℕ} (D : Circuit Boolean.signature q m_out)
    (k : Fin D.size) (x : BitString q) (e : Fin D.size → Bool) :
    (gateMismatchBM D k).eval Boolean.interpretation (Fin.append x e) 0 =
      (e k != Boolean.interpretation (D.program.lines k).op
        fun a => Wire.elim x e ((D.program.lines k).wires a)) := by
  have hout : Fin.append x e ⟨q + k.val, by omega⟩ = e k :=
    finAppend_wireFin x e (.gate k)
  unfold gateMismatchBM
  rcases hline : D.program.lines k with ⟨op, ws⟩
  cases op with
  | const b =>
    cases b
    · simp only [Formula.eval_toCircuit, Formula.eval_rename, eval_bmMismatchConstFalse,
        Function.comp_apply, hout, Boolean.interpretation]
    · simp only [Formula.eval_toCircuit, Formula.eval_rename, eval_bmMismatchConstTrue,
        Function.comp_apply, hout, Boolean.interpretation]
  | not =>
    simp only [Formula.eval_toCircuit, Formula.eval_rename, eval_bmMismatchNot,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hout, finAppend_wireFin, Boolean.interpretation]
  | and =>
    simp only [Formula.eval_toCircuit, Formula.eval_rename, eval_bmMismatchAnd,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hout, finAppend_wireFin, Boolean.interpretation]
  | or =>
    simp only [Formula.eval_toCircuit, Formula.eval_rename, eval_bmMismatchOr,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hout, finAppend_wireFin, Boolean.interpretation]

private def orGateBM : Circuit Boolean.signature (1 + 1) 1 :=
  Circuit.oneGate (σ := Boolean.signature) .or id

private def constFalseBM (n : ℕ) : Circuit Boolean.signature n 1 :=
  Circuit.oneGate (σ := Boolean.signature) (.const false) Fin.elim0

private def constTrueBM (n : ℕ) : Circuit Boolean.signature n 1 :=
  Circuit.oneGate (σ := Boolean.signature) (.const true) Fin.elim0

private def allWiresBM {q s : ℕ} (E : Circuit Boolean.signature q s) :
    Circuit Boolean.signature q (q + s) :=
  (Circuit.wiring Boolean.signature id).append E

private theorem size_orGateBM : orGateBM.size = 1 := rfl
private theorem depth_orGateBM : orGateBM.depth = 1 := by
  simp only [orGateBM, Circuit.depth_oneGate]
private theorem size_constFalseBM (n : ℕ) : (constFalseBM n).size = 1 := rfl
private theorem depth_constFalseBM (n : ℕ) : (constFalseBM n).depth = 1 := by
  simp only [constFalseBM, Circuit.depth_oneGate]
private theorem size_constTrueBM (n : ℕ) : (constTrueBM n).size = 1 := rfl
private theorem depth_constTrueBM (n : ℕ) : (constTrueBM n).depth = 1 := by
  simp only [constTrueBM, Circuit.depth_oneGate]

private theorem eval_orGateBM (u v : BitString 1) :
    orGateBM.eval Boolean.interpretation (Fin.append u v) 0 = (u 0 || v 0) := by
  simp only [orGateBM, Circuit.eval_oneGate, Boolean.interpretation, id_eq]
  have h0 : Fin.append u v (0 : Fin 2) = u 0 := Fin.append_left u v 0
  have h1 : Fin.append u v (1 : Fin 2) = v 0 := Fin.append_right u v 0
  rw [h0, h1]

private theorem eval_constFalseBM (n : ℕ) (x : BitString n) :
    (constFalseBM n).eval Boolean.interpretation x 0 = false := rfl

private theorem eval_constTrueBM (n : ℕ) (x : BitString n) :
    (constTrueBM n).eval Boolean.interpretation x 0 = true := rfl

private theorem satCount_constFalseBM (n : ℕ) :
    (constFalseBM n).satCount Boolean.interpretation = 0 := by
  simp only [Circuit.satCount, eval_constFalseBM, Bool.false_eq_true, Finset.filter_false,
    Finset.card_empty]

private theorem eval_balanced_orGateBM_eq_false_iff {n : ℕ}
    (l : List (Circuit Boolean.signature n 1)) (x : BitString n) :
    (Circuit.balanced orGateBM (constFalseBM n) l).eval Boolean.interpretation x 0 = false ↔
      ∀ C ∈ l, C.eval Boolean.interpretation x 0 = false := by
  rw [Circuit.eval_balanced]
  have hhom := List.balancedFold_hom (f := fun C : Circuit Boolean.signature n 1 =>
      C.eval Boolean.interpretation x)
    (op := fun u v : BitString 1 => orGateBM.eval Boolean.interpretation (Fin.append u v))
    (e := (constFalseBM n).eval Boolean.interpretation x)
    (g := fun u : BitString 1 => u 0)
    (op' := (· || ·))
    (fun u v => eval_orGateBM u v) l
  rw [hhom, eval_constFalseBM, List.balancedFold_eq_foldr]
  clear hhom
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, List.not_mem_nil, false_implies, implies_true]
  | cons C rest ih =>
    simp only [List.map_cons, Function.comp_apply, List.foldr_cons, Bool.or_eq_false_iff,
      List.mem_cons, forall_eq_or_imp, ih]

/-- **Log-depth fan-in-2 De Morgan gate-consistency verifier** (fan-in-2 `NC¹` analogue of
[Williams2014], Lemma 3.1): checks all `D.size` De Morgan gate equations of `D` in parallel against
a candidate wire-evaluator `E` and combines them using a balanced binary `OR` tree. -/
def verifyDeMorganBM {q m_out : ℕ} (D : Circuit Boolean.signature q m_out)
    (E : Circuit Boolean.signature q D.size) : Circuit Boolean.signature q 1 :=
  (Circuit.balanced orGateBM (constFalseBM (q + D.size))
    (List.ofFn (gateMismatchBM D))).comp (allWiresBM E)

/-- Extract the designated single output wire `B.outputs 0` from a candidate wire-evaluator `E`
with zero added gates and zero added depth. -/
def extractOutput0BM {q : ℕ} (B : Circuit Boolean.signature q 1)
    (E : Circuit Boolean.signature q B.size) : Circuit Boolean.signature q 1 :=
  (Circuit.wiring Boolean.signature fun _ => wireFin (B.outputs 0)).comp (allWiresBM E)

/-- **Combined log-depth De Morgan trace + output UNSAT verifier**: binary `OR` of
`verifyDeMorganBM B E` and `extractOutput0BM B E`. Unsatisfiable iff `E` computes every gate wire
of `B` and `B` itself is unsatisfiable. -/
def verifyAndOutputBM {q : ℕ} (B : Circuit Boolean.signature q 1)
    (E : Circuit Boolean.signature q B.size) : Circuit Boolean.signature q 1 :=
  orGateBM.comp ((verifyDeMorganBM B E).append (extractOutput0BM B E))

/-- Size bound for `verifyDeMorganBM D E`: at most `E.size + 8 * D.size + 1`. -/
theorem size_verifyDeMorganBM_le {q m_out : ℕ} (D : Circuit Boolean.signature q m_out)
    (E : Circuit Boolean.signature q D.size) :
    (verifyDeMorganBM D E).size ≤ E.size + 8 * D.size + 1 := by
  unfold verifyDeMorganBM allWiresBM
  rw [Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, zero_add]
  have hbal := Circuit.size_balanced_le orGateBM (constFalseBM (q + D.size))
    (List.ofFn (gateMismatchBM D))
  have hsum : ((List.ofFn (gateMismatchBM D)).map Circuit.size).sum ≤ 7 * D.size := by
    calc ((List.ofFn (gateMismatchBM D)).map Circuit.size).sum
        ≤ ((List.ofFn (gateMismatchBM D)).map fun _ => 7).sum := by
          refine List.sum_le_sum fun C hC => ?_
          obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hC
          exact size_gateMismatchBM_le D k
      _ = D.size * 7 := by
          simp only [List.map_const', List.length_ofFn, List.sum_replicate, smul_eq_mul]
      _ = 7 * D.size := Nat.mul_comm _ _
  simp only [size_constFalseBM, size_orGateBM, List.length_ofFn, mul_one] at hbal
  omega

/-- Logarithmic additive depth bound for `verifyDeMorganBM D E`: at most
`E.depth + ⌈log₂ D.size⌉ + 4`. -/
theorem depth_verifyDeMorganBM_le {q m_out : ℕ} (D : Circuit Boolean.signature q m_out)
    (E : Circuit Boolean.signature q D.size) :
    (verifyDeMorganBM D E).depth ≤ E.depth + Nat.clog 2 D.size + 4 := by
  unfold verifyDeMorganBM allWiresBM
  have hbal : (Circuit.balanced orGateBM (constFalseBM (q + D.size))
      (List.ofFn (gateMismatchBM D))).depth ≤ 4 + Nat.clog 2 D.size := by
    have h := Circuit.depth_balanced_le_max orGateBM (constFalseBM (q + D.size)) (D := 4)
      (l := List.ofFn (gateMismatchBM D)) fun C hC => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hC
        exact depth_gateMismatchBM_le D k
    simp only [depth_constFalseBM, depth_orGateBM, one_mul, List.length_ofFn] at h
    exact h.trans (by omega)
  have hall :
      ((Circuit.wiring Boolean.signature (id : Fin q → Fin q)).append E).depth ≤ E.depth := by
    have h := Circuit.depth_append_le (Circuit.wiring Boolean.signature (id : Fin q → Fin q)) E
    simp only [Circuit.depth_wiring, Nat.zero_max] at h
    exact h
  have hcomp := Circuit.depth_comp_le
    (Circuit.balanced orGateBM (constFalseBM (q + D.size)) (List.ofFn (gateMismatchBM D)))
    ((Circuit.wiring Boolean.signature id).append E)
  omega

/-- `extractOutput0BM B E` has exact gate count `E.size`. -/
@[simp] theorem size_extractOutput0BM {q : ℕ} (B : Circuit Boolean.signature q 1)
    (E : Circuit Boolean.signature q B.size) :
    (extractOutput0BM B E).size = E.size := by
  simp only [extractOutput0BM, allWiresBM, Circuit.size_comp, Circuit.size_wiring,
    Circuit.size_append, zero_add, add_zero]

/-- `extractOutput0BM B E` adds zero depth to `E`. -/
theorem depth_extractOutput0BM_le {q : ℕ} (B : Circuit Boolean.signature q 1)
    (E : Circuit Boolean.signature q B.size) :
    (extractOutput0BM B E).depth ≤ E.depth := by
  unfold extractOutput0BM allWiresBM
  have hall :
      ((Circuit.wiring Boolean.signature (id : Fin q → Fin q)).append E).depth ≤ E.depth := by
    have h := Circuit.depth_append_le (Circuit.wiring Boolean.signature (id : Fin q → Fin q)) E
    simp only [Circuit.depth_wiring, Nat.zero_max] at h
    exact h
  have hcomp := Circuit.depth_comp_le
    (Circuit.wiring Boolean.signature fun _ : Fin 1 => wireFin (B.outputs 0))
    ((Circuit.wiring Boolean.signature id).append E)
  simp only [Circuit.depth_wiring, zero_add] at hcomp
  exact hcomp.trans hall

/-- Size bound for `verifyAndOutputBM B E`: at most `2 * E.size + 8 * B.size + 2`. -/
theorem size_verifyAndOutputBM_le {q : ℕ} (B : Circuit Boolean.signature q 1)
    (E : Circuit Boolean.signature q B.size) :
    (verifyAndOutputBM B E).size ≤ 2 * E.size + 8 * B.size + 2 := by
  unfold verifyAndOutputBM
  rw [Circuit.size_comp, Circuit.size_append, size_orGateBM, size_extractOutput0BM]
  have h := size_verifyDeMorganBM_le B E
  omega

/-- Logarithmic additive depth bound for `verifyAndOutputBM B E`: at most
`E.depth + ⌈log₂ B.size⌉ + 5`. -/
theorem depth_verifyAndOutputBM_le {q : ℕ} (B : Circuit Boolean.signature q 1)
    (E : Circuit Boolean.signature q B.size) :
    (verifyAndOutputBM B E).depth ≤ E.depth + Nat.clog 2 B.size + 5 := by
  unfold verifyAndOutputBM
  have h1 := depth_verifyDeMorganBM_le B E
  have h2 := depth_extractOutput0BM_le B E
  have happ := Circuit.depth_append_le (verifyDeMorganBM B E) (extractOutput0BM B E)
  have hcomp :=
    Circuit.depth_comp_le orGateBM ((verifyDeMorganBM B E).append (extractOutput0BM B E))
  rw [depth_orGateBM] at hcomp
  omega

/-- **Pointwise trace characterization of `verifyDeMorganBM`**: evaluates to `false` on `idx` iff
`E` computes every gate wire of `D` on `idx`. -/
theorem eval_verifyDeMorganBM_eq_false_iff {q m_out : ℕ} (D : Circuit Boolean.signature q m_out)
    (E : Circuit Boolean.signature q D.size) (idx : BitString q) :
    (verifyDeMorganBM D E).eval Boolean.interpretation idx 0 = false ↔
      E.eval Boolean.interpretation idx = D.program.eval Boolean.interpretation idx := by
  unfold verifyDeMorganBM allWiresBM
  rw [Circuit.eval_comp, eval_balanced_orGateBM_eq_false_iff]
  simp only [Circuit.eval_append, Circuit.eval_wiring, Function.comp_id, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, eval_gateMismatchBM, bne_eq_false_iff_eq]
  constructor
  · intro hall
    have htr := D.program.eq_trace_of_forall_gate (I := Boolean.interpretation)
      (v := Wire.elim idx (E.eval Boolean.interpretation idx)) (x := idx) (fun _ => rfl) hall
    funext k
    exact congrFun htr (.gate k)
  · intro heq k
    rw [heq]
    exact D.program.trace_gate Boolean.interpretation idx k

/-- Pointwise output agreement: whenever `E` matches `B.program.eval` on `idx`,
`extractOutput0BM B E` agrees with `B` on `idx`. -/
theorem eval_extractOutput0BM_of_eq {q : ℕ} (B : Circuit Boolean.signature q 1)
    (E : Circuit Boolean.signature q B.size) {idx : BitString q}
    (heq : E.eval Boolean.interpretation idx = B.program.eval Boolean.interpretation idx) :
    (extractOutput0BM B E).eval Boolean.interpretation idx 0 =
      B.eval Boolean.interpretation idx 0 := by
  simp only [extractOutput0BM, allWiresBM, Circuit.eval_comp, Circuit.eval_wiring,
    Circuit.eval_append, Function.comp_id, Function.comp_apply, finAppend_wireFin, heq]
  rfl

/-- **Pointwise acceptance-count union bound** (powers PCP-free `NC^k`-`CAPP` verification):
every input accepted by `extractOutput0BM B E` is either accepted by `B` or flagged as a gate
mismatch by `verifyDeMorganBM B E`. -/
theorem satCount_extractOutput0BM_le_add_verifyDeMorganBM {q : ℕ}
    (B : Circuit Boolean.signature q 1) (E : Circuit Boolean.signature q B.size) :
    (extractOutput0BM B E).satCount Boolean.interpretation ≤
      B.satCount Boolean.interpretation +
        (verifyDeMorganBM B E).satCount Boolean.interpretation := by
  classical
  unfold Circuit.satCount
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro idx hidx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hidx ⊢
  cases hv : (verifyDeMorganBM B E).eval Boolean.interpretation idx 0 with
  | true => exact Or.inr rfl
  | false =>
    left
    have heq := (eval_verifyDeMorganBM_eq_false_iff B E idx).mp hv
    rw [← eval_extractOutput0BM_of_eq B E heq]
    exact hidx

/-- **Exact UNSAT characterization of `verifyAndOutputBM`**: unsatisfiable iff `E` computes all
gate wires of `B` AND `B` is unsatisfiable. -/
theorem not_mem_CircuitSAT_verifyAndOutputBM_iff {q : ℕ}
    (B : Circuit Boolean.signature q 1) (E : Circuit Boolean.signature q B.size) :
    (⟨q, verifyAndOutputBM B E⟩ ∉ Cslib.Complexity.CircuitSAT) ↔
      E.eval Boolean.interpretation = B.program.eval Boolean.interpretation ∧
      (⟨q, B⟩ ∉ Cslib.Complexity.CircuitSAT) := by
  have hev (idx : BitString q) :
      (verifyAndOutputBM B E).eval Boolean.interpretation idx 0 =
        ((verifyDeMorganBM B E).eval Boolean.interpretation idx 0 ||
          (extractOutput0BM B E).eval Boolean.interpretation idx 0) := by
    unfold verifyAndOutputBM
    rw [Circuit.eval_comp, Circuit.eval_append, eval_orGateBM]
  simp only [Cslib.Complexity.mem_CircuitSAT, not_exists, Bool.not_eq_true, hev,
    Bool.or_eq_false_iff, forall_and]
  constructor
  · rintro ⟨hver, hout⟩
    have hE : E.eval Boolean.interpretation = B.program.eval Boolean.interpretation :=
      funext fun idx => (eval_verifyDeMorganBM_eq_false_iff B E idx).mp (hver idx)
    refine ⟨hE, fun idx => ?_⟩
    rw [← eval_extractOutput0BM_of_eq B E (congrFun hE idx)]
    exact hout idx
  · rintro ⟨hE, hB⟩
    refine ⟨fun idx => (eval_verifyDeMorganBM_eq_false_iff B E idx).mpr (congrFun hE idx),
      fun idx => ?_⟩
    rw [eval_extractOutput0BM_of_eq B E (congrFun hE idx)]
    exact hB idx

end VerifyDeMorganBM

/-! ### 2. Multi-output De Morgan binary code-length bound and universal wire evaluator -/

section WireEvaluatorBM

/-- Multi-output `Boolean.encCode` bit-length bound for any De Morgan circuit `C` on `n` inputs
with `m` outputs. -/
theorem length_encCode_boolean_le {n m : ℕ} (C : Circuit Boolean.signature n m) :
    (Boolean.encCode C.code).length ≤
      (C.size + m + 1) * (48 + 22 * (n + C.size + 1)) :=
  (Boolean.length_encCode_le C).trans (by nlinarith)

/-- **Universal De Morgan wire-evaluator simulation** ([Williams2014], Lemma 5.1): if
`circuitEvalLanguage` has De Morgan circuits of monotone size bound `sE` and monotone depth bound
`dE`, then any De Morgan circuit `B` on `q` inputs has a multi-output De Morgan wire-evaluator
`E : Circuit Boolean.signature q B.size` computing `B.program.eval`, with size at most
`B.size * (sE N_max + 2)` and depth at most `dE N_max + 1`, where
`N_max = q + 124 * (B.size + 1) * (q + B.size + 2)`. -/
theorem exists_wireEvaluatorBM_of_evalCircuits {sE dE : ℕ → ℕ}
    (hsE : Monotone sE) (hdE : Monotone dE)
    (hEval : ∀ N, ∃ U : Circuit Boolean.signature N 1,
      U.Computes Boolean.interpretation (single (circuitEvalLanguage.slice N)) ∧
      U.size ≤ sE N ∧ U.depth ≤ dE N)
    {q m_out : ℕ} (B : Circuit Boolean.signature q m_out) :
    let N_max := q + 124 * (B.size + 1) * (q + B.size + 2)
    let S_E := B.size * (sE N_max + 2)
    ∃ E : Circuit Boolean.signature q B.size,
      E.eval Boolean.interpretation = B.program.eval Boolean.interpretation ∧
      E.size ≤ S_E ∧
      E.depth ≤ dE N_max + 1 ∧
      (Boolean.encCode E.code).length ≤ (S_E + B.size + 1) * (48 + 22 * (q + S_E + 1)) := by
  classical
  intro N_max S_E
  have hgate (k : Fin B.size) : ∃ Ek : Circuit Boolean.signature q 1,
      (∀ idx, Ek.eval Boolean.interpretation idx 0 =
        B.program.eval Boolean.interpretation idx k) ∧
      Ek.size ≤ sE N_max + 2 ∧ Ek.depth ≤ dE N_max + 1 := by
    let Bk : Circuit Boolean.signature q 1 := ⟨B.program, fun _ => Wire.gate k⟩
    let pref := evalPrefix Bk
    have hpref : pref.length ≤ 124 * (B.size + 1) * (q + B.size + 2) := by
      have h1 := length_evalPrefix_le Bk
      have hlog : Nat.log 2 (q + B.size + 1) + 1 ≤ q + B.size + 2 :=
        Nat.add_le_add_right ((Nat.log_le_self 2 _).trans (by omega)) 1
      exact h1.trans (Nat.mul_le_mul_left _ hlog)
    have hN : pref.length + q ≤ N_max := by dsimp only [N_max]; omega
    obtain ⟨U, hUc, hUs, hUd⟩ := hEval (pref.length + q)
    let Ek := prefixCircuit pref U
    refine ⟨Ek, fun idx => ?_, ?_, ?_⟩
    · rw [eval_prefixCircuit, Circuit.computes_single_iff.mp hUc, Bool.eq_iff_iff,
        Language.slice_eq_true_iff, List.ofFn_fin_append, List.ofFn_getElem,
        mem_circuitEvalLanguage_evalPrefix]
      rfl
    · rw [size_prefixCircuit]
      have := hUs.trans (hsE hN)
      omega
    · have h1 := Circuit.depth_comp_le U (substituteCircuit (prefixInputs pref q))
      have h2 := depth_substituteCircuit_le (prefixInputs pref q)
      have h3 := hUd.trans (hdE hN)
      change (U.comp (substituteCircuit (prefixInputs pref q))).depth ≤ _
      omega
  choose Ek hEk_eval hEk_size hEk_depth using hgate
  let E : Circuit Boolean.signature q B.size := Circuit.pi Ek
  have hE_size : E.size ≤ S_E := by
    rw [Circuit.size_pi]
    simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ (fun k => (Ek k).size)
        (sE N_max + 2) (fun k _ => hEk_size k)
  refine ⟨E, funext fun idx => funext fun k => by rw [Circuit.eval_pi]; exact hEk_eval k idx,
    hE_size, Circuit.depth_pi_le Ek hEk_depth, (length_encCode_boolean_le E).trans (by gcongr)⟩

end WireEvaluatorBM

/-! ### 3. Size/depth-guarded certificate decoders and native `MultiTapeTM` compilers -/

section CertCompileBM

/-- Decode a framed certificate bit string `w` into a valid De Morgan circuit
`E : Circuit Boolean.signature q sOut` obeying `E.size ≤ sE` and `E.depth ≤ dE`. -/
noncomputable def decodeWireEvalBM (q sOut sE dE : ℕ) (w : List Bool) :
    Option (Circuit Boolean.signature q sOut) :=
  match Boolean.partialDecoderCode.decode (undelimit w) with
  | none => none
  | some code =>
    match Circuit.ofCode (σ := Boolean.signature) q sOut code with
    | none => none
    | some E => if E.size ≤ sE ∧ E.depth ≤ dE then some E else none

/-- Decoding a framed canonical code of a valid within-budget circuit `E` recovers `E`. -/
theorem decodeWireEvalBM_frame_append {q sOut sE dE : ℕ}
    (E : Circuit Boolean.signature q sOut) (hsz : E.size ≤ sE) (hd : E.depth ≤ dE)
    (pad : List Bool) :
    decodeWireEvalBM q sOut sE dE (delimit (Boolean.encCode E.code) ++ pad) = some E := by
  simp only [decodeWireEvalBM, undelimit_delimit_append, PartialDecoder.decode_enc,
    Circuit.ofCode_code, hsz, hd, and_self, ↓reduceIte]

/-- Every circuit accepted by `decodeWireEvalBM` satisfies `E.size ≤ sE`, `E.depth ≤ dE`, and
`2 * (Boolean.encCode E.code).length ≤ w.length`. -/
theorem spec_of_decodeWireEvalBM_eq_some {q sOut sE dE : ℕ} {w : List Bool}
    {E : Circuit Boolean.signature q sOut} (h : decodeWireEvalBM q sOut sE dE w = some E) :
    E.size ≤ sE ∧ E.depth ≤ dE ∧ 2 * (Boolean.encCode E.code).length ≤ w.length := by
  unfold decodeWireEvalBM at h
  rcases hdec : Boolean.partialDecoderCode.decode (undelimit w) with _ | code
  · simp only [hdec] at h; cases h
  · simp only [hdec] at h
    rcases hof : Circuit.ofCode (σ := Boolean.signature) q sOut code with _ | E'
    · simp only [hof] at h; cases h
    · simp only [hof] at h
      split_ifs at h with hbd
      obtain rfl := Option.some.inj h
      have hcan := (Boolean.partialDecoderCode.decode_eq_some_iff (undelimit w) code).mp hdec
      rw [Circuit.code_of_ofCode_eq_some hof, hcan]
      have := length_undelimit_add_dropDelimited_le w
      exact ⟨hbd.1, hbd.2, by omega⟩

/-- Total size- and depth-guarded gate-consistency circuit: emits `verifyDeMorganBM B E` on valid
within-budget wire-evaluator certificates and `constTrueBM q` otherwise. -/
noncomputable def verifyCircuitBM {q : ℕ} (B : Circuit Boolean.signature q 1) (sE dE : ℕ)
    (w : List Bool) : Circuit Boolean.signature q 1 :=
  match decodeWireEvalBM q B.size sE dE w with
  | some E => verifyDeMorganBM B E
  | none => constTrueBM q

/-- Total size- and depth-guarded extracted-output circuit: emits `extractOutput0BM B E` on valid
within-budget wire-evaluator certificates and `constFalseBM q` otherwise. -/
noncomputable def outputCircuitBM {q : ℕ} (B : Circuit Boolean.signature q 1) (sE dE : ℕ)
    (w : List Bool) : Circuit Boolean.signature q 1 :=
  match decodeWireEvalBM q B.size sE dE w with
  | some E => extractOutput0BM B E
  | none => constFalseBM q

/-- Total size- and depth-guarded combined UNSAT verifier circuit: emits `verifyAndOutputBM B E` on
valid within-budget wire-evaluator certificates and `constTrueBM q` otherwise. -/
noncomputable def verifyAndOutputCertBM {q : ℕ} (B : Circuit Boolean.signature q 1) (sE dE : ℕ)
    (w : List Bool) : Circuit Boolean.signature q 1 :=
  match decodeWireEvalBM q B.size sE dE w with
  | some E => verifyAndOutputBM B E
  | none => constTrueBM q

/-- When `decodeWireEvalBM` succeeds, `verifyCircuitBM` reduces to `verifyDeMorganBM`. -/
theorem verifyCircuitBM_eq_of_decode_eq_some {q : ℕ} (B : Circuit Boolean.signature q 1)
    {sE dE : ℕ} {w : List Bool} {E : Circuit Boolean.signature q B.size}
    (h : decodeWireEvalBM q B.size sE dE w = some E) :
    verifyCircuitBM B sE dE w = verifyDeMorganBM B E := by
  simp only [verifyCircuitBM, h]

/-- When `decodeWireEvalBM` succeeds, `outputCircuitBM` reduces to `extractOutput0BM`. -/
theorem outputCircuitBM_eq_of_decode_eq_some {q : ℕ} (B : Circuit Boolean.signature q 1)
    {sE dE : ℕ} {w : List Bool} {E : Circuit Boolean.signature q B.size}
    (h : decodeWireEvalBM q B.size sE dE w = some E) :
    outputCircuitBM B sE dE w = extractOutput0BM B E := by
  simp only [outputCircuitBM, h]

theorem size_verifyCircuitBM_le {q : ℕ} (B : Circuit Boolean.signature q 1) (sE dE : ℕ)
    (w : List Bool) : (verifyCircuitBM B sE dE w).size ≤ sE + 8 * B.size + 1 := by
  rcases h : decodeWireEvalBM q B.size sE dE w with _ | E
  · simp only [verifyCircuitBM, h, size_constTrueBM]; omega
  · simp only [verifyCircuitBM, h]
    have hsz := (spec_of_decodeWireEvalBM_eq_some h).1
    have h1 := size_verifyDeMorganBM_le B E
    omega

theorem depth_verifyCircuitBM_le {q : ℕ} (B : Circuit Boolean.signature q 1) (sE dE : ℕ)
    (w : List Bool) : (verifyCircuitBM B sE dE w).depth ≤ dE + Nat.clog 2 B.size + 4 := by
  rcases h : decodeWireEvalBM q B.size sE dE w with _ | E
  · simp only [verifyCircuitBM, h, depth_constTrueBM]; omega
  · simp only [verifyCircuitBM, h]
    have hd := (spec_of_decodeWireEvalBM_eq_some h).2.1
    have h1 := depth_verifyDeMorganBM_le B E
    omega

theorem size_outputCircuitBM_le {q : ℕ} (B : Circuit Boolean.signature q 1) (sE dE : ℕ)
    (w : List Bool) : (outputCircuitBM B sE dE w).size ≤ sE + 1 := by
  rcases h : decodeWireEvalBM q B.size sE dE w with _ | E
  · simp only [outputCircuitBM, h, size_constFalseBM]; omega
  · simp only [outputCircuitBM, h, size_extractOutput0BM]
    have := (spec_of_decodeWireEvalBM_eq_some h).1
    omega

theorem depth_outputCircuitBM_le {q : ℕ} (B : Circuit Boolean.signature q 1) (sE dE : ℕ)
    (w : List Bool) : (outputCircuitBM B sE dE w).depth ≤ dE + 1 := by
  rcases h : decodeWireEvalBM q B.size sE dE w with _ | E
  · simp only [outputCircuitBM, h, depth_constFalseBM]; omega
  · simp only [outputCircuitBM, h]
    have hd := (spec_of_decodeWireEvalBM_eq_some h).2.1
    have h1 := depth_extractOutput0BM_le B E
    omega

theorem size_verifyAndOutputCertBM_le {q : ℕ} (B : Circuit Boolean.signature q 1) (sE dE : ℕ)
    (w : List Bool) : (verifyAndOutputCertBM B sE dE w).size ≤ 2 * sE + 8 * B.size + 2 := by
  rcases h : decodeWireEvalBM q B.size sE dE w with _ | E
  · simp only [verifyAndOutputCertBM, h, size_constTrueBM]; omega
  · simp only [verifyAndOutputCertBM, h]
    have hsz := (spec_of_decodeWireEvalBM_eq_some h).1
    have h1 := size_verifyAndOutputBM_le B E
    omega

theorem depth_verifyAndOutputCertBM_le {q : ℕ} (B : Circuit Boolean.signature q 1) (sE dE : ℕ)
    (w : List Bool) : (verifyAndOutputCertBM B sE dE w).depth ≤ dE + Nat.clog 2 B.size + 5 := by
  rcases h : decodeWireEvalBM q B.size sE dE w with _ | E
  · simp only [verifyAndOutputCertBM, h, depth_constTrueBM]; omega
  · simp only [verifyAndOutputCertBM, h]
    have hd := (spec_of_decodeWireEvalBM_eq_some h).2.1
    have h1 := depth_verifyAndOutputBM_le B E
    omega

/-- Pointwise acceptance-count union bound for the total guarded circuits `outputCircuitBM` and
`verifyCircuitBM` (valid on every certificate `w`, including malformed ones). -/
theorem satCount_outputCircuitBM_le_add_verifyCircuitBM {q : ℕ}
    (B : Circuit Boolean.signature q 1) (sE dE : ℕ) (w : List Bool) :
    (outputCircuitBM B sE dE w).satCount Boolean.interpretation ≤
      B.satCount Boolean.interpretation +
        (verifyCircuitBM B sE dE w).satCount Boolean.interpretation := by
  rcases h : decodeWireEvalBM q B.size sE dE w with _ | E
  · simp only [outputCircuitBM, h, satCount_constFalseBM]
    exact Nat.zero_le _
  · simp only [outputCircuitBM, verifyCircuitBM, h]
    exact satCount_extractOutput0BM_le_add_verifyDeMorganBM B E

/-- Exact UNSAT characterization for `verifyAndOutputCertBM`. -/
theorem not_mem_CircuitSAT_verifyAndOutputCertBM_iff {q : ℕ}
    (B : Circuit Boolean.signature q 1) (sE dE : ℕ) (w : List Bool) :
    (⟨q, verifyAndOutputCertBM B sE dE w⟩ ∉ Cslib.Complexity.CircuitSAT) ↔
      ∃ E : Circuit Boolean.signature q B.size,
        decodeWireEvalBM q B.size sE dE w = some E ∧
        E.eval Boolean.interpretation = B.program.eval Boolean.interpretation ∧
        (⟨q, B⟩ ∉ Cslib.Complexity.CircuitSAT) := by
  rcases h : decodeWireEvalBM q B.size sE dE w with _ | E
  · simp only [verifyAndOutputCertBM, h]
    have hsat : ⟨q, constTrueBM q⟩ ∈ Cslib.Complexity.CircuitSAT :=
      Cslib.Complexity.mem_CircuitSAT.mpr ⟨fun _ => false, eval_constTrueBM q _⟩
    simp only [hsat, not_true_eq_false, reduceCtorEq, false_and, exists_false]
  · simp only [verifyAndOutputCertBM, h, Option.some.injEq, exists_eq_left']
    exact not_mem_CircuitSAT_verifyAndOutputBM_iff B E

/-! #### Raw code compilation and native `ComputableInPolyTime` certificates -/

private def bmGateMismatchCode (nW q k : ℕ) (g : Boolean.Op × List ℕ) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  match g.1 with
  | .const false => Circuit.formulaCode nW bmMismatchConstFalse fun _ => q + k
  | .const true => Circuit.formulaCode nW bmMismatchConstTrue fun _ => q + k
  | .not => Circuit.formulaCode nW bmMismatchNot ![q + k, g.2.getD 0 0]
  | .and => Circuit.formulaCode nW bmMismatchAnd ![q + k, g.2.getD 0 0, g.2.getD 1 0]
  | .or => Circuit.formulaCode nW bmMismatchOr ![q + k, g.2.getD 0 0, g.2.getD 1 0]

private theorem code_gateMismatchBM {q m_out : ℕ} (D : Circuit Boolean.signature q m_out)
    (k : Fin D.size) :
    (gateMismatchBM D k).code =
      bmGateMismatchCode (q + D.size) q k.val (D.program.lines k).code := by
  unfold gateMismatchBM bmGateMismatchCode
  rcases D.program.lines k with ⟨op, ws⟩
  cases op with
  | const b =>
    cases b
    · rw [← Circuit.formulaCode_eq_code]; rfl
    · rw [← Circuit.formulaCode_eq_code]; rfl
  | not =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1; funext i; fin_cases i
    · rfl
    · simp [Line.code, List.ofFn_succ, wireFin]
  | and =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1; funext i; fin_cases i
    · rfl
    · simp [Line.code, List.ofFn_succ, wireFin]
    · simp [Line.code, List.ofFn_succ, wireFin]
  | or =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1; funext i; fin_cases i
    · rfl
    · simp [Line.code, List.ofFn_succ, wireFin]
    · simp [Line.code, List.ofFn_succ, wireFin]

private def allWiresBMCode (q : ℕ) (Ecode : List (Boolean.Op × List ℕ) × List ℕ) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  Circuit.appendCode q ([], List.range q) Ecode

private theorem code_allWiresBM {q s : ℕ} (E : Circuit Boolean.signature q s) :
    (allWiresBM E).code = allWiresBMCode q E.code := by
  unfold allWiresBM allWiresBMCode
  rw [Circuit.code_append,
    Circuit.code_wiring_eq_map (f := (id : Fin q → Fin q)) (g := id) (fun _ => rfl), List.map_id]

private theorem code_orGateBM : orGateBM.code = ([(.or, [0, 1])], [2]) := by
  rw [orGateBM, Circuit.code_oneGate]
  simp only [List.ofFn_succ, List.ofFn_zero, id_eq, Fin.val_zero, Fin.succ_zero_eq_one,
    Fin.val_one]

private theorem code_constFalseBM (n : ℕ) :
    (constFalseBM n).code = ([(.const false, [])], [n]) := by
  rw [constFalseBM, Circuit.code_oneGate]
  simp only [List.ofFn_zero]

private theorem code_constTrueBM (n : ℕ) :
    (constTrueBM n).code = ([(.const true, [])], [n]) := by
  rw [constTrueBM, Circuit.code_oneGate]
  simp only [List.ofFn_zero]

private def verifyDeMorganBMCode (q : ℕ)
    (Bcode Ecode : List (Boolean.Op × List ℕ) × List ℕ) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  let s := Bcode.1.length
  let nW := q + s
  let checks := Bcode.1.zipIdx.map fun gk => bmGateMismatchCode nW q gk.2 gk.1
  let balCode :=
    Circuit.balancedCode nW ([(.or, [0, 1])], [2]) ([(.const false, [])], [nW]) checks
  Circuit.compCode q balCode (allWiresBMCode q Ecode)

private theorem code_verifyDeMorganBM {q m_out : ℕ} (B : Circuit Boolean.signature q m_out)
    (E : Circuit Boolean.signature q B.size) :
    (verifyDeMorganBM B E).code = verifyDeMorganBMCode q B.code E.code := by
  have hchecks : B.code.1.zipIdx.map (fun gk => bmGateMismatchCode (q + B.size) q gk.2 gk.1) =
      (List.ofFn (gateMismatchBM B)).map Circuit.code := by
    have hlen : B.code.1.length = B.size := Circuit.length_code_fst B
    refine List.ext_getElem (by simp only [List.length_map, List.length_zipIdx, List.length_ofFn,
      hlen]) fun i hi₁ hi₂ => ?_
    have hi : i < B.size := by simpa only [List.length_map, List.length_ofFn] using hi₂
    have hcode_eq := Program.code_eq_ofFn_lines B.program
    have hget : B.code.1[i]'(hlen ▸ hi) = (B.program.lines ⟨i, hi⟩).code := by
      change B.program.code[i]'(by rw [Program.length_code]; exact hi) = _
      simp only [hcode_eq, List.getElem_ofFn]
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, zero_add, hget,
      code_gateMismatchBM]
  unfold verifyDeMorganBM verifyDeMorganBMCode
  dsimp only
  rw [Circuit.code_comp, Circuit.code_balanced, code_orGateBM, code_constFalseBM, code_allWiresBM,
    Circuit.length_code_fst, hchecks]

private def extractOutput0BMCode (q : ℕ)
    (Bcode Ecode : List (Boolean.Op × List ℕ) × List ℕ) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  Circuit.compCode q ([], [Bcode.2.getD 0 0]) (allWiresBMCode q Ecode)

private theorem code_extractOutput0BM {q : ℕ} (B : Circuit Boolean.signature q 1)
    (E : Circuit Boolean.signature q B.size) :
    (extractOutput0BM B E).code = extractOutput0BMCode q B.code E.code := by
  unfold extractOutput0BM extractOutput0BMCode
  rw [Circuit.code_comp, Circuit.code_wiring, code_allWiresBM]
  simp only [List.ofFn_succ, List.ofFn_zero, wireFin, Circuit.code, List.getD_cons_zero]

private def verifyAndOutputBMCode (q : ℕ)
    (Bcode Ecode : List (Boolean.Op × List ℕ) × List ℕ) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  Circuit.compCode q ([(.or, [0, 1])], [2])
    (Circuit.appendCode q (verifyDeMorganBMCode q Bcode Ecode)
      (extractOutput0BMCode q Bcode Ecode))

private theorem code_verifyAndOutputBM {q : ℕ} (B : Circuit Boolean.signature q 1)
    (E : Circuit Boolean.signature q B.size) :
    (verifyAndOutputBM B E).code = verifyAndOutputBMCode q B.code E.code := by
  unfold verifyAndOutputBM verifyAndOutputBMCode
  rw [Circuit.code_comp, Circuit.code_append, code_orGateBM, code_verifyDeMorganBM,
    code_extractOutput0BM]

private theorem computableInPolyTime_bmGateMismatchCode :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ((Boolean.Op × List ℕ) × ℕ) =>
        bmGateMismatchCode p.1.1 p.1.2 p.2.2 p.2.1)
      (encProd (encProd encNat encNat) (encProd Boolean.encGate encUnary))
      Boolean.encCode := by
  open ComputableInPolyTime in
  let In := (ℕ × ℕ) × ((Boolean.Op × List ℕ) × ℕ)
  let encIn := encProd (encProd encNat encNat) (encProd Boolean.encGate encUnary)
  have hnW : ComputableInPolyTime (fun p : In => p.1.1) encIn encNat := (fst _ _).fst'
  have hq : ComputableInPolyTime (fun p : In => p.1.2) encIn encNat := (fst _ _).snd'
  have hk : ComputableInPolyTime (fun p : In => p.2.2) encIn encNat :=
    unary_to_binary.comp (snd _ _).snd'
  have hout : ComputableInPolyTime (fun p : In => p.1.2 + p.2.2) encIn encNat :=
    binary_add' hq hk
  have hop : ComputableInPolyTime (fun p : In => p.2.1.1) encIn Boolean.encOp :=
    (snd _ _).fst'.fst'
  have hws : ComputableInPolyTime (fun p : In => p.2.1.2) encIn (encList encNat) :=
    (snd _ _).fst'.snd'
  have hw0 : ComputableInPolyTime (fun p : In => p.2.1.2.getD 0 0) encIn encNat :=
    ((headD (encA := encNat) (encL := encList encNat) 0).comp hws).of_enc_eq fun p =>
      congrArg encNat (by dsimp only [Function.comp_apply]; cases p.2.1.2 <;> rfl)
  have hw1 : ComputableInPolyTime (fun p : In => p.2.1.2.getD 1 0) encIn encNat :=
    ((headD (encA := encNat) (encL := encList encNat) 0).comp
      ((tail (encA := encNat) (encL := encList encNat)).comp hws)).of_enc_eq fun p =>
      congrArg encNat (by
        dsimp only [Function.comp_apply]
        rcases p.2.1.2 with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl)
  have hfFalse := Circuit.computableInPolyTime_formulaCode (encOp := Boolean.encOp)
    bmMismatchConstFalse hnW (fun _ => hout)
  have hfTrue := Circuit.computableInPolyTime_formulaCode (encOp := Boolean.encOp)
    bmMismatchConstTrue hnW (fun _ => hout)
  have hfNot := Circuit.computableInPolyTime_formulaCode (encOp := Boolean.encOp)
    (wires := fun p : In => ![p.1.2 + p.2.2, p.2.1.2.getD 0 0]) bmMismatchNot hnW fun i => by
      fin_cases i
      · exact hout
      · exact hw0
  have hfAnd := Circuit.computableInPolyTime_formulaCode (encOp := Boolean.encOp)
    (wires := fun p : In => ![p.1.2 + p.2.2, p.2.1.2.getD 0 0, p.2.1.2.getD 1 0])
    bmMismatchAnd hnW fun i => by
      fin_cases i
      · exact hout
      · exact hw0
      · exact hw1
  have hfOr := Circuit.computableInPolyTime_formulaCode (encOp := Boolean.encOp)
    (wires := fun p : In => ![p.1.2 + p.2.2, p.2.1.2.getD 0 0, p.2.1.2.getD 1 0])
    bmMismatchOr hnW fun i => by
      fin_cases i
      · exact hout
      · exact hw0
      · exact hw1
  have isOp (target : Boolean.Op) :
      ComputableInPolyTime (fun p : In => decide (p.2.1.1 = target)) encIn encBool :=
    (of_finite (encIn := Boolean.encOp) (encOut := encBool) fun op => decide (op = target)).comp hop
  exact ((isOp (.const false)).ite hfFalse
    ((isOp (.const true)).ite hfTrue
      ((isOp .not).ite hfNot
        ((isOp .and).ite hfAnd hfOr)))).of_enc_eq fun p => congrArg Boolean.encCode <| by
    dsimp only [bmGateMismatchCode]
    cases p.2.1.1 with
    | const b => cases b <;> rfl
    | not => rfl
    | and => rfl
    | or => rfl

private theorem computableInPolyTime_allWiresBMCode {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {Ecode : γ → List (Boolean.Op × List ℕ) × List ℕ}
    (hq : ComputableInPolyTime q encIn encUnary)
    (hE : ComputableInPolyTime Ecode encIn Boolean.encCode) :
    ComputableInPolyTime (fun a => allWiresBMCode (q a) (Ecode a)) encIn Boolean.encCode := by
  open ComputableInPolyTime in
  have hqBin := unary_to_binary.comp hq
  have hrange : ComputableInPolyTime
      (fun a => (([] : List (Boolean.Op × List ℕ)), List.range (q a))) encIn Boolean.encCode :=
    (const []).prod
      ((unary_to_binary.map.comp (range.comp hq)).of_enc_eq fun _ =>
        congrArg (encList encNat) (by simp only [Function.comp_apply, List.map_id']))
  exact Circuit.computableInPolyTime_appendCode hqBin hrange hE

private theorem computableInPolyTime_verifyDeMorganBMCode {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {Bcode Ecode : γ → List (Boolean.Op × List ℕ) × List ℕ}
    (hq : ComputableInPolyTime q encIn encUnary)
    (hB : ComputableInPolyTime Bcode encIn Boolean.encCode)
    (hE : ComputableInPolyTime Ecode encIn Boolean.encCode) :
    ComputableInPolyTime (fun a => verifyDeMorganBMCode (q a) (Bcode a) (Ecode a))
      encIn Boolean.encCode := by
  open ComputableInPolyTime in
  have hs : ComputableInPolyTime (fun a => (Bcode a).1.length) encIn encUnary :=
    (length Boolean.encGate).comp hB.fst'
  have hqBin : ComputableInPolyTime q encIn encNat := unary_to_binary.comp hq
  have hnW : ComputableInPolyTime (fun a => q a + (Bcode a).1.length) encIn encNat :=
    unary_to_binary.comp (unary_add' hq hs)
  have hzip : ComputableInPolyTime (fun a => (Bcode a).1.zipIdx)
      encIn (encList (encProd Boolean.encGate encUnary)) :=
    (zipIdx Boolean.encGate).comp hB.fst'
  have hchecks : ComputableInPolyTime
      (fun a => (Bcode a).1.zipIdx.map fun gk =>
        bmGateMismatchCode (q a + (Bcode a).1.length) (q a) gk.2 gk.1)
      encIn (encList Boolean.encCode) :=
    mapWith computableInPolyTime_bmGateMismatchCode (hnW.prod hqBin) hzip
  have hunit : ComputableInPolyTime
      (fun a => ([(Boolean.Op.const false, ([] : List ℕ))], [q a + (Bcode a).1.length]))
      encIn Boolean.encCode :=
    (const [(Boolean.Op.const false, ([] : List ℕ))]).prod (hnW.cons' (const []))
  have hbal := Circuit.computableInPolyTime_balancedCode hnW
    (const ([(Boolean.Op.or, [0, 1])], [2])) hunit hchecks
  exact Circuit.computableInPolyTime_compCode hqBin hbal (computableInPolyTime_allWiresBMCode hq hE)

private theorem computableInPolyTime_extractOutput0BMCode {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {Bcode Ecode : γ → List (Boolean.Op × List ℕ) × List ℕ}
    (hq : ComputableInPolyTime q encIn encUnary)
    (hB : ComputableInPolyTime Bcode encIn Boolean.encCode)
    (hE : ComputableInPolyTime Ecode encIn Boolean.encCode) :
    ComputableInPolyTime (fun a => extractOutput0BMCode (q a) (Bcode a) (Ecode a))
      encIn Boolean.encCode := by
  open ComputableInPolyTime in
  have hqBin := unary_to_binary.comp hq
  have hout : ComputableInPolyTime (fun a => (Bcode a).2.getD 0 0) encIn encNat :=
    listGetD_binary 0 hB.snd' (const 0)
  have hwire : ComputableInPolyTime
      (fun a => (([] : List (Boolean.Op × List ℕ)), [(Bcode a).2.getD 0 0]))
      encIn Boolean.encCode :=
    (const []).prod (hout.cons' (const []))
  exact Circuit.computableInPolyTime_compCode hqBin hwire
    (computableInPolyTime_allWiresBMCode hq hE)

private theorem validRawMultiBM_iff (q sOut : ℕ) (code : List (Boolean.Op × List ℕ) × List ℕ) :
    (codeCheck Boolean.signature q code.1 && decide (code.2.length = sOut) &&
      code.2.all fun i => decide (i < q + code.1.length)) = true ↔
      (Circuit.ofCode (σ := Boolean.signature) q sOut code).isSome := by
  rw [Circuit.isSome_ofCode_iff, Bool.and_eq_true, Bool.and_eq_true, codeCheck_eq_true_iff,
    decide_eq_true_eq, List.all_eq_true]
  simp only [decide_eq_true_eq]
  exact and_assoc

private theorem computableInPolyTime_decodeWireEvalBMCode {α : Type} {enc : α ↪ List Bool}
    {q sE dE : α → ℕ} (B : ∀ a, Circuit Boolean.signature (q a) 1)
    (hq : ComputableInPolyTime q enc encUnary)
    (hB : ComputableInPolyTime (fun a => (B a).code) enc Boolean.encCode)
    (hsE : ComputableInPolyTime sE enc encUnary)
    (hdE : ComputableInPolyTime dE enc encUnary) :
    ComputableInPolyTime
      (fun p : α × List Bool =>
        (decodeWireEvalBM (q p.1) (B p.1).size (sE p.1) (dE p.1) p.2).map Circuit.code)
      (encProd enc encBits) (encOption Boolean.encCode) := by
  open ComputableInPolyTime in
  let P := α × List Bool
  let Code := List (Boolean.Op × List ℕ) × List ℕ
  let encQ := encProd (encProd enc encBits) Boolean.encCode
  have hqP : ComputableInPolyTime (fun p : P => q p.1) (encProd enc encBits) encUnary :=
    hq.comp (fst enc encBits)
  have hsOutP : ComputableInPolyTime (fun p : P => (B p.1).size) (encProd enc encBits) encUnary :=
    ((length Boolean.encGate).comp (hB.comp (fst enc encBits)).fst').of_enc_eq fun p =>
      congrArg encUnary (Circuit.length_code_fst (B p.1)).symm
  have hsEP : ComputableInPolyTime (fun p : P => sE p.1) (encProd enc encBits) encUnary :=
    hsE.comp (fst enc encBits)
  have hdEP : ComputableInPolyTime (fun p : P => dE p.1) (encProd enc encBits) encUnary :=
    hdE.comp (fst enc encBits)
  have hu : ComputableInPolyTime (fun p : P => undelimit p.2) (encProd enc encBits) encBits :=
    Internal.DecoderWords.undelimit_degree.computableInPolyTime.comp (snd enc encBits)
  have hdecOpt : ComputableInPolyTime
      (fun p : P => Boolean.partialDecoderCode.decode (undelimit p.2))
      (encProd enc encBits) (encOption Boolean.encCode) :=
    Boolean.partialDecoderCode.computable.comp hu
  have hqQ : ComputableInPolyTime (fun t : P × Code => q t.1.1) encQ encUnary :=
    hqP.comp (fst (encProd enc encBits) Boolean.encCode)
  have hsOutQ : ComputableInPolyTime (fun t : P × Code => (B t.1.1).size) encQ encUnary :=
    hsOutP.comp (fst (encProd enc encBits) Boolean.encCode)
  have hsEQ : ComputableInPolyTime (fun t : P × Code => sE t.1.1) encQ encUnary :=
    hsEP.comp (fst (encProd enc encBits) Boolean.encCode)
  have hdEQ : ComputableInPolyTime (fun t : P × Code => dE t.1.1) encQ encUnary :=
    hdEP.comp (fst (encProd enc encBits) Boolean.encCode)
  have hcodeQ : ComputableInPolyTime (fun t : P × Code => t.2) encQ Boolean.encCode :=
    snd (encProd enc encBits) Boolean.encCode
  have harity : ComputableInPolyTime Boolean.signature.Arity Boolean.encOp encNat :=
    of_finite Boolean.signature.Arity
  have hck := Circuits.computableInPolyTime_codeCheck harity hqQ hcodeQ.fst'
  have hlenOut : ComputableInPolyTime (fun t : P × Code => decide (t.2.2.length = (B t.1.1).size))
      encQ encBool :=
    decide_eq' ((length encNat).comp hcodeQ.snd') hsOutQ
  have htotW : ComputableInPolyTime (fun t : P × Code => q t.1.1 + t.2.1.length) encQ encNat :=
    unary_to_binary.comp (unary_add' hqQ ((length Boolean.encGate).comp hcodeQ.fst'))
  have hltTest : ComputableInPolyTime
      (fun s : (P × Code) × ℕ => decide (s.2 < q s.1.1.1 + s.1.2.1.length))
      (encProd encQ encNat) encBool :=
    binary_lt' (snd encQ encNat) (htotW.comp (fst encQ encNat))
  have hallLt : ComputableInPolyTime
      (fun t : P × Code => t.2.2.all fun i => decide (i < q t.1.1 + t.2.1.length))
      encQ encBool :=
    allWithInput hcodeQ.snd' hltTest
  have hszOk : ComputableInPolyTime (fun t : P × Code => decide (t.2.1.length ≤ sE t.1.1))
      encQ encBool :=
    unary_le' ((length Boolean.encGate).comp hcodeQ.fst') hsEQ
  have hdOk : ComputableInPolyTime (fun t : P × Code => decide (depthCode (q t.1.1) t.2 ≤ dE t.1.1))
      encQ encBool :=
    unary_le' (computableInPolyTime_depthCode hqQ hcodeQ) hdEQ
  have hokQ := bool_and' (bool_and' (bool_and' hck hlenOut) hallLt) (bool_and' hszOk hdOk)
  let bodyFn (p : P) (code : Code) : Option Code :=
    if (codeCheck Boolean.signature (q p.1) code.1 &&
          decide (code.2.length = (B p.1).size) &&
          code.2.all fun i => decide (i < q p.1 + code.1.length)) &&
        (decide (code.1.length ≤ sE p.1) && decide (depthCode (q p.1) code ≤ dE p.1)) then
      some code
    else none
  have hbody : ComputableInPolyTime (fun t : P × Code => bodyFn t.1 t.2)
      encQ (encOption Boolean.encCode) :=
    hokQ.ite ((optionSome Boolean.encCode).comp hcodeQ) (const none)
  refine (hdecOpt.optionElimWithInput (body := bodyFn) (const none) hbody).of_enc_eq fun p =>
    congrArg (encOption Boolean.encCode) ?_
  unfold decodeWireEvalBM
  rcases hdec : Boolean.partialDecoderCode.decode (undelimit p.2) with _ | code
  · rfl
  · simp only [Option.elim_some, bodyFn]
    have hval : (codeCheck Boolean.signature (q p.1) code.1 &&
        decide (code.2.length = (B p.1).size) &&
        code.2.all fun i => decide (i < q p.1 + code.1.length)) =
        (Circuit.ofCode (σ := Boolean.signature) (q p.1) (B p.1).size code).isSome :=
      Bool.eq_iff_iff.mpr (validRawMultiBM_iff (q p.1) (B p.1).size code)
    rw [hval]
    rcases hof : Circuit.ofCode (σ := Boolean.signature) (q p.1) (B p.1).size code with _ | E
    · simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Option.map_none]
    · have hEcode : E.code = code := Circuit.code_of_ofCode_eq_some hof
      have hEsz : code.1.length = E.size := hEcode ▸ Circuit.length_code_fst E
      have hEd : depthCode (q p.1) code = E.depth := hEcode ▸ depthCode_code E
      simp only [Option.isSome_some, Bool.true_and, hEsz, hEd, Bool.and_eq_true,
        decide_eq_true_eq]
      split_ifs <;> simp only [Option.map_some, Option.map_none, hEcode]

/-- Native `MultiTapeTM` polynomial-time compiler for `verifyCircuitBM`. -/
theorem computableInPolyTime_verifyCircuitBM {α : Type} {enc : α ↪ List Bool}
    {q sE dE : α → ℕ} (B : ∀ a, Circuit Boolean.signature (q a) 1)
    (hq : ComputableInPolyTime q enc encUnary)
    (hB : ComputableInPolyTime (fun a => (B a).code) enc Boolean.encCode)
    (hsE : ComputableInPolyTime sE enc encUnary)
    (hdE : ComputableInPolyTime dE enc encUnary) :
    ComputableInPolyTime
      (fun p : α × List Bool =>
        (⟨q p.1, verifyCircuitBM (B p.1) (sE p.1) (dE p.1) p.2⟩ :
          Σ n, Circuit Boolean.signature n 1))
      (encProd enc encBits) (Boolean.encCircuit 1) := by
  open ComputableInPolyTime in
  let P := α × List Bool
  let Code := List (Boolean.Op × List ℕ) × List ℕ
  let encRaw := encProd encUnary Boolean.encCode
  have hdec := computableInPolyTime_decodeWireEvalBMCode B hq hB hsE hdE
  have hqP : ComputableInPolyTime (fun p : P => q p.1) (encProd enc encBits) encUnary :=
    hq.comp (fst enc encBits)
  have hBP : ComputableInPolyTime (fun p : P => (B p.1).code)
      (encProd enc encBits) Boolean.encCode :=
    hB.comp (fst enc encBits)
  have hconstCode : ComputableInPolyTime (fun p : P => (constTrueBM (q p.1)).code)
      (encProd enc encBits) Boolean.encCode :=
    ((const [(Boolean.Op.const true, ([] : List ℕ))]).prod
      ((unary_to_binary.comp hqP).cons' (const []))).of_enc_eq fun p =>
        congrArg Boolean.encCode (code_constTrueBM (q p.1))
  have hconst : ComputableInPolyTime (fun p : P => (q p.1, (constTrueBM (q p.1)).code))
      (encProd enc encBits) encRaw := hqP.prod hconstCode
  let someFn (p : P) (code : Code) : ℕ × Code :=
    (q p.1, verifyDeMorganBMCode (q p.1) (B p.1).code code)
  have hsome : ComputableInPolyTime (fun t : P × Code => someFn t.1 t.2)
      (encProd (encProd enc encBits) Boolean.encCode) encRaw := by
    have hqT := hqP.comp (fst (encProd enc encBits) Boolean.encCode)
    have hBT := hBP.comp (fst (encProd enc encBits) Boolean.encCode)
    exact hqT.prod (computableInPolyTime_verifyDeMorganBMCode hqT hBT
      (snd (encProd enc encBits) Boolean.encCode))
  refine (hdec.optionElimWithInput (body := someFn) hconst hsome).of_enc_eq fun p => ?_
  unfold verifyCircuitBM
  cases decodeWireEvalBM (q p.1) (B p.1).size (sE p.1) (dE p.1) p.2 with
  | none => simp only [Option.map_none, Option.elim_none, Boolean.encCircuit_apply, encRaw]
  | some E =>
    simp only [Option.map_some, Option.elim_some, someFn, Boolean.encCircuit_apply,
      code_verifyDeMorganBM, encRaw]

/-- Native `MultiTapeTM` polynomial-time compiler for `outputCircuitBM`. -/
theorem computableInPolyTime_outputCircuitBM {α : Type} {enc : α ↪ List Bool}
    {q sE dE : α → ℕ} (B : ∀ a, Circuit Boolean.signature (q a) 1)
    (hq : ComputableInPolyTime q enc encUnary)
    (hB : ComputableInPolyTime (fun a => (B a).code) enc Boolean.encCode)
    (hsE : ComputableInPolyTime sE enc encUnary)
    (hdE : ComputableInPolyTime dE enc encUnary) :
    ComputableInPolyTime
      (fun p : α × List Bool =>
        (⟨q p.1, outputCircuitBM (B p.1) (sE p.1) (dE p.1) p.2⟩ :
          Σ n, Circuit Boolean.signature n 1))
      (encProd enc encBits) (Boolean.encCircuit 1) := by
  open ComputableInPolyTime in
  let P := α × List Bool
  let Code := List (Boolean.Op × List ℕ) × List ℕ
  let encRaw := encProd encUnary Boolean.encCode
  have hdec := computableInPolyTime_decodeWireEvalBMCode B hq hB hsE hdE
  have hqP : ComputableInPolyTime (fun p : P => q p.1) (encProd enc encBits) encUnary :=
    hq.comp (fst enc encBits)
  have hBP : ComputableInPolyTime (fun p : P => (B p.1).code)
      (encProd enc encBits) Boolean.encCode :=
    hB.comp (fst enc encBits)
  have hconstCode : ComputableInPolyTime (fun p : P => (constFalseBM (q p.1)).code)
      (encProd enc encBits) Boolean.encCode :=
    ((const [(Boolean.Op.const false, ([] : List ℕ))]).prod
      ((unary_to_binary.comp hqP).cons' (const []))).of_enc_eq fun p =>
        congrArg Boolean.encCode (code_constFalseBM (q p.1))
  have hconst : ComputableInPolyTime (fun p : P => (q p.1, (constFalseBM (q p.1)).code))
      (encProd enc encBits) encRaw := hqP.prod hconstCode
  let someFn (p : P) (code : Code) : ℕ × Code :=
    (q p.1, extractOutput0BMCode (q p.1) (B p.1).code code)
  have hsome : ComputableInPolyTime (fun t : P × Code => someFn t.1 t.2)
      (encProd (encProd enc encBits) Boolean.encCode) encRaw := by
    have hqT := hqP.comp (fst (encProd enc encBits) Boolean.encCode)
    have hBT := hBP.comp (fst (encProd enc encBits) Boolean.encCode)
    exact hqT.prod (computableInPolyTime_extractOutput0BMCode hqT hBT
      (snd (encProd enc encBits) Boolean.encCode))
  refine (hdec.optionElimWithInput (body := someFn) hconst hsome).of_enc_eq fun p => ?_
  unfold outputCircuitBM
  cases decodeWireEvalBM (q p.1) (B p.1).size (sE p.1) (dE p.1) p.2 with
  | none => simp only [Option.map_none, Option.elim_none, Boolean.encCircuit_apply, encRaw]
  | some E =>
    simp only [Option.map_some, Option.elim_some, someFn, Boolean.encCircuit_apply,
      code_extractOutput0BM, encRaw]

/-- Native `MultiTapeTM` polynomial-time compiler for `verifyAndOutputCertBM`. -/
theorem computableInPolyTime_verifyAndOutputCertBM {α : Type} {enc : α ↪ List Bool}
    {q sE dE : α → ℕ} (B : ∀ a, Circuit Boolean.signature (q a) 1)
    (hq : ComputableInPolyTime q enc encUnary)
    (hB : ComputableInPolyTime (fun a => (B a).code) enc Boolean.encCode)
    (hsE : ComputableInPolyTime sE enc encUnary)
    (hdE : ComputableInPolyTime dE enc encUnary) :
    ComputableInPolyTime
      (fun p : α × List Bool =>
        (⟨q p.1, verifyAndOutputCertBM (B p.1) (sE p.1) (dE p.1) p.2⟩ :
          Σ n, Circuit Boolean.signature n 1))
      (encProd enc encBits) (Boolean.encCircuit 1) := by
  open ComputableInPolyTime in
  let P := α × List Bool
  let Code := List (Boolean.Op × List ℕ) × List ℕ
  let encRaw := encProd encUnary Boolean.encCode
  have hdec := computableInPolyTime_decodeWireEvalBMCode B hq hB hsE hdE
  have hqP : ComputableInPolyTime (fun p : P => q p.1) (encProd enc encBits) encUnary :=
    hq.comp (fst enc encBits)
  have hBP : ComputableInPolyTime (fun p : P => (B p.1).code)
      (encProd enc encBits) Boolean.encCode :=
    hB.comp (fst enc encBits)
  have hconstCode : ComputableInPolyTime (fun p : P => (constTrueBM (q p.1)).code)
      (encProd enc encBits) Boolean.encCode :=
    ((const [(Boolean.Op.const true, ([] : List ℕ))]).prod
      ((unary_to_binary.comp hqP).cons' (const []))).of_enc_eq fun p =>
        congrArg Boolean.encCode (code_constTrueBM (q p.1))
  have hconst : ComputableInPolyTime (fun p : P => (q p.1, (constTrueBM (q p.1)).code))
      (encProd enc encBits) encRaw := hqP.prod hconstCode
  let someFn (p : P) (code : Code) : ℕ × Code :=
    (q p.1, verifyAndOutputBMCode (q p.1) (B p.1).code code)
  have hsome : ComputableInPolyTime (fun t : P × Code => someFn t.1 t.2)
      (encProd (encProd enc encBits) Boolean.encCode) encRaw := by
    have hqT := hqP.comp (fst (encProd enc encBits) Boolean.encCode)
    have hqTBin := unary_to_binary.comp hqT
    have hBT := hBP.comp (fst (encProd enc encBits) Boolean.encCode)
    have hET := snd (encProd enc encBits) Boolean.encCode
    have hV := computableInPolyTime_verifyDeMorganBMCode hqT hBT hET
    have hO := computableInPolyTime_extractOutput0BMCode hqT hBT hET
    exact hqT.prod (Circuit.computableInPolyTime_compCode hqTBin
      (const ([(Boolean.Op.or, [0, 1])], [2]))
      (Circuit.computableInPolyTime_appendCode hqTBin hV hO))
  refine (hdec.optionElimWithInput (body := someFn) hconst hsome).of_enc_eq fun p => ?_
  unfold verifyAndOutputCertBM
  cases decodeWireEvalBM (q p.1) (B p.1).size (sE p.1) (dE p.1) p.2 with
  | none => simp only [Option.map_none, Option.elim_none, Boolean.encCircuit_apply, encRaw]
  | some E =>
    simp only [Option.map_some, Option.elim_some, someFn, Boolean.encCircuit_apply,
      code_verifyAndOutputBM, encRaw]

end CertCompileBM

end Cslib.Complexity.AlgorithmsToLowerBounds
