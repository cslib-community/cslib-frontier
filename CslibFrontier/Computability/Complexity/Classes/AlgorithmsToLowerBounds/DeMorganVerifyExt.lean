/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.TC0Wires
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-Depth `Unbounded.extSignature` Verification of De Morgan Circuits

This module provides the shared constant-depth unbounded-fan-in (`TC⁰` / `Unbounded.extSignature`)
analogue of `DeMorganVerify` for Williams's Lemma 3.1 gate-consistency verification
([Williams2014], Lemma 3.1 and Lemma 5.1; [Williams2016]): given an arbitrary De Morgan circuit
`Q : Circuit Boolean.signature q m_out` and a candidate multi-output wire-evaluator
`E : Circuit Unbounded.extSignature q Q.size`, every gate equation of `Q` is checked in parallel
by depth-`≤ 3`, size-`≤ 8`, fan-in-`≤ 3` mismatch formulas combined via a single unbounded-fan-in
`OR` gate:

* `verifyDeMorganExt Q E`: constant-depth (`≤ E.depth + 4`), size-`≤ E.size + 8 * Q.size + 1`,
  total-fan-in-`≤ E.totalFanIn + 17 * Q.size`, fan-in-`≤ max K (max Q.size 3)` circuit over
  `Unbounded.extSignature` evaluating to `false` on `idx` iff `E` computes the exact gate trace
  `Q.program.eval Boolean.interpretation idx` (`eval_verifyDeMorganExt_eq_false_iff`).
* `extractOutput0Ext Q E`: zero-overhead projection of `Q.outputs 0` from `E`, satisfying
  `(extractOutput0Ext Q E).satCount I ≤ Q.satCount Boolean.interpretation +
  (verifyDeMorganExt Q E).satCount I` (`satCount_extractOutput0Ext_le_add_verifyDeMorganExt`).
* `verifyDeMorganExtCode`, `extractOutput0ExtCode`: code-level compilers matching `.code`
  (`code_verifyDeMorganExt`, `code_extractOutput0Ext`) and computable in polynomial time on
  multi-tape Turing machines (`computableInPolyTime_verifyDeMorganExtCode`,
  `computableInPolyTime_extractOutput0ExtCode`).
* `exists_wireEvaluatorExt_of_circuitEval_mem_TC0`: extracts a constant-depth polynomial-size,
  polynomial-total-fan-in, polynomial-code-length `TC⁰` wire-evaluator `E` for every De Morgan
  circuit `Q` whenever `circuitEvalLanguage ∈ TC0`.

## Main definitions

* `Cslib.Complexity.AlgorithmsToLowerBounds.verifyDeMorganExt`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.extractOutput0Ext`: constant-depth `extSignature`
  gate-consistency verifier and output wire extractor.
* `Cslib.Complexity.AlgorithmsToLowerBounds.verifyDeMorganExtCode`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.extractOutput0ExtCode`: code-level compilers.

## Main results

* `Cslib.Complexity.AlgorithmsToLowerBounds.depth_verifyDeMorganExt_le`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.size_verifyDeMorganExt_le`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.totalFanIn_verifyDeMorganExt_le`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.fanInAtMost_verifyDeMorganExt`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.eval_verifyDeMorganExt_eq_false_iff`.
* `Cslib.Complexity.AlgorithmsToLowerBounds.size_extractOutput0Ext`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.depth_extractOutput0Ext_le`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.fanInAtMost_extractOutput0Ext`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.eval_extractOutput0Ext`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.satCount_extractOutput0Ext_le_add_verifyDeMorganExt`.
* `Cslib.Complexity.AlgorithmsToLowerBounds.code_verifyDeMorganExt`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.computableInPolyTime_verifyDeMorganExtCode`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.code_extractOutput0Ext`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.computableInPolyTime_extractOutput0ExtCode`.
* `Cslib.Complexity.AlgorithmsToLowerBounds.exists_wireEvaluatorExt_of_circuitEval_mem_TC0`.

## References

* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*, Lemma 3.1 and Lemma 5.1][Williams2014]
* [R. R. Williams, *Natural proofs versus derandomization*][Williams2016]
-/

public section

namespace Cslib.Complexity.AlgorithmsToLowerBounds

open Finset Turing.MultiTapeTM Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded

/-! ### 1. Constant-depth gate-mismatch gadgets -/

section GateMismatchHelpers

private def fNot {k : ℕ} (a : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac .not) fun _ => a

private def fAnd2 {k : ℕ} (a b : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac (.and 2)) ![a, b]

private def fAnd3 {k : ℕ} (a b c : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac (.and 3)) ![a, b, c]

private def fOr2 {k : ℕ} (a b : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac (.or 2)) ![a, b]

private def fOr3 {k : ℕ} (a b c : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac (.or 3)) ![a, b, c]

private def mismatchConstFalse : Formula extSignature 1 := .input 0

private def mismatchConstTrue : Formula extSignature 1 := fNot (.input 0)

private def mismatchNot : Formula extSignature 2 :=
  fOr2 (fAnd2 (.input 0) (.input 1)) (fAnd2 (fNot (.input 0)) (fNot (.input 1)))

private def mismatchAnd : Formula extSignature 3 :=
  fOr3 (fAnd2 (.input 0) (fNot (.input 1)))
    (fAnd2 (.input 0) (fNot (.input 2)))
    (fAnd3 (fNot (.input 0)) (.input 1) (.input 2))

private def mismatchOr : Formula extSignature 3 :=
  fOr3 (fAnd2 (fNot (.input 0)) (.input 1))
    (fAnd2 (fNot (.input 0)) (.input 2))
    (fAnd3 (.input 0) (fNot (.input 1)) (fNot (.input 2)))

private theorem eval_mismatchConstFalse (g : ∀ m, BooleanFunction m) (v : BitString 1) :
    mismatchConstFalse.eval (extInterpretation g) v = (v 0 != false) := by
  simp only [mismatchConstFalse, Formula.eval_input]
  cases v 0 <;> rfl

private theorem eval_mismatchConstTrue (g : ∀ m, BooleanFunction m) (v : BitString 1) :
    mismatchConstTrue.eval (extInterpretation g) v = (v 0 != true) := by
  simp only [mismatchConstTrue, fNot, Formula.eval_gate, Formula.eval_input,
    extInterpretation_ac, Unbounded.interpretation_not]
  cases v 0 <;> rfl

private theorem eval_mismatchNot (g : ∀ m, BooleanFunction m) (v : BitString 2) :
    mismatchNot.eval (extInterpretation g) v = (v 0 != !v 1) := by
  simp only [mismatchNot, fOr2, fAnd2, fNot, Formula.eval_gate, Formula.eval_input,
    extInterpretation_ac, interpretation_or, interpretation_and, Unbounded.interpretation_not,
    Fin.exists_fin_two, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases v 0 <;> cases v 1 <;> decide

private theorem eval_mismatchAnd (g : ∀ m, BooleanFunction m) (v : BitString 3) :
    mismatchAnd.eval (extInterpretation g) v = (v 0 != (v 1 && v 2)) := by
  simp only [mismatchAnd, fOr3, fAnd3, fAnd2, fNot, Formula.eval_gate, Formula.eval_input,
    extInterpretation_ac, interpretation_or, interpretation_and, Unbounded.interpretation_not,
    Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Fin.forall_fin_succ, Fin.forall_fin_zero,
    and_true, Matrix.cons_val_zero, Matrix.cons_val_succ]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> decide

private theorem eval_mismatchOr (g : ∀ m, BooleanFunction m) (v : BitString 3) :
    mismatchOr.eval (extInterpretation g) v = (v 0 != (v 1 || v 2)) := by
  simp only [mismatchOr, fOr3, fAnd3, fAnd2, fNot, Formula.eval_gate, Formula.eval_input,
    extInterpretation_ac, interpretation_or, interpretation_and, Unbounded.interpretation_not,
    Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Fin.forall_fin_succ, Fin.forall_fin_zero,
    and_true, Matrix.cons_val_zero, Matrix.cons_val_succ]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> decide

private theorem finAppend_equivFin {q s : ℕ} (x : BitString q) (e : Fin s → Bool) (w : Wire q s) :
    Fin.append x e (Wire.equivFin q s w) = Wire.elim x e w := by
  cases w with
  | input i => simp only [Wire.equivFin_input, Fin.append_left, Wire.elim_input]
  | gate k => simp only [Wire.equivFin_gate, Fin.append_right, Wire.elim_gate]

private def gateMismatch {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out) (k : Fin Q.size) :
    Circuit extSignature (q + Q.size) 1 :=
  let outFin : Fin (q + Q.size) := ⟨q + k.val, by omega⟩
  match Q.program.lines k with
  | ⟨.const false, _⟩ => (mismatchConstFalse.rename fun _ => outFin).toCircuit
  | ⟨.const true, _⟩ => (mismatchConstTrue.rename fun _ => outFin).toCircuit
  | ⟨.not, ws⟩ => (mismatchNot.rename ![outFin, Wire.equivFin q Q.size (ws 0)]).toCircuit
  | ⟨.and, ws⟩ =>
    (mismatchAnd.rename
      ![outFin, Wire.equivFin q Q.size (ws 0), Wire.equivFin q Q.size (ws 1)]).toCircuit
  | ⟨.or, ws⟩ =>
    (mismatchOr.rename
      ![outFin, Wire.equivFin q Q.size (ws 0), Wire.equivFin q Q.size (ws 1)]).toCircuit

private theorem depth_rename_toCircuit_le {σ : Signature} {n m d : ℕ} (f : Fin n → Fin m)
    (F : Formula σ n) (hd : F.depth ≤ d) : (F.rename f).toCircuit.depth ≤ d := by
  circuit_bound [Formula.rename]

private theorem fanInAtMost_rename_toCircuit {σ : Signature} {n m K : ℕ} (f : Fin n → Fin m)
    (F : Formula σ n) (hF : F.FanInAtMost K) : (F.rename f).toCircuit.FanInAtMost K := by
  induction F with
  | input _ => exact Circuit.fanInAtMost_wiring _ _
  | gate op sub ih =>
    have h1 : (Circuit.oneGate (σ := σ) op id).FanInAtMost K :=
      Program.fanInAtMost_iff.2 fun k => by rw [Fin.eq_zero k]; exact hF.1
    exact h1.comp (Circuit.fanInAtMost_pi fun i => ih i (hF.2 i))

private theorem depth_gateMismatch_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) : (gateMismatch Q k).depth ≤ 3 := by
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b => cases b <;> exact depth_rename_toCircuit_le _ _ (by decide)
  | not => exact depth_rename_toCircuit_le _ _ (by decide)
  | and => exact depth_rename_toCircuit_le _ _ (by decide)
  | or => exact depth_rename_toCircuit_le _ _ (by decide)

private theorem size_gateMismatch_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) : (gateMismatch Q k).size ≤ 8 := by
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b =>
    cases b <;> (rw [Formula.size_toCircuit, ← Formula.cost_one, Formula.cost_rename]; decide)
  | not => rw [Formula.size_toCircuit, ← Formula.cost_one, Formula.cost_rename]; decide
  | and => rw [Formula.size_toCircuit, ← Formula.cost_one, Formula.cost_rename]; decide
  | or => rw [Formula.size_toCircuit, ← Formula.cost_one, Formula.cost_rename]; decide

private theorem cost_program_gateMismatch_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) : (gateMismatch Q k).program.cost extSignature.Arity ≤ 16 := by
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b =>
    cases b <;> (rw [Formula.cost_toCircuit, Formula.cost_rename]; decide)
  | not => rw [Formula.cost_toCircuit, Formula.cost_rename]; decide
  | and => rw [Formula.cost_toCircuit, Formula.cost_rename]; decide
  | or => rw [Formula.cost_toCircuit, Formula.cost_rename]; decide

private theorem fanInAtMost_gateMismatch {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) : (gateMismatch Q k).FanInAtMost 3 := by
  have hnot {n} {a : Formula extSignature n} (h : a.FanInAtMost 3) : (fNot a).FanInAtMost 3 :=
    ⟨by decide, fun _ => h⟩
  have hand2 {n} {a b : Formula extSignature n} (ha : a.FanInAtMost 3) (hb : b.FanInAtMost 3) :
      (fAnd2 a b).FanInAtMost 3 := ⟨by decide, fun i => by fin_cases i <;> assumption⟩
  have hand3 {n} {a b c : Formula extSignature n} (ha : a.FanInAtMost 3) (hb : b.FanInAtMost 3)
      (hc : c.FanInAtMost 3) : (fAnd3 a b c).FanInAtMost 3 :=
    ⟨by decide, fun i => by fin_cases i <;> assumption⟩
  have hor2 {n} {a b : Formula extSignature n} (ha : a.FanInAtMost 3) (hb : b.FanInAtMost 3) :
      (fOr2 a b).FanInAtMost 3 := ⟨by decide, fun i => by fin_cases i <;> assumption⟩
  have hor3 {n} {a b c : Formula extSignature n} (ha : a.FanInAtMost 3) (hb : b.FanInAtMost 3)
      (hc : c.FanInAtMost 3) : (fOr3 a b c).FanInAtMost 3 :=
    ⟨by decide, fun i => by fin_cases i <;> assumption⟩
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, _⟩
  cases op with
  | const b =>
    cases b
    · exact fanInAtMost_rename_toCircuit _ mismatchConstFalse trivial
    · exact fanInAtMost_rename_toCircuit _ mismatchConstTrue (hnot trivial)
  | not =>
    exact fanInAtMost_rename_toCircuit _ mismatchNot
      (hor2 (hand2 trivial trivial) (hand2 (hnot trivial) (hnot trivial)))
  | and =>
    exact fanInAtMost_rename_toCircuit _ mismatchAnd
      (hor3 (hand2 trivial (hnot trivial)) (hand2 trivial (hnot trivial))
        (hand3 (hnot trivial) trivial trivial))
  | or =>
    exact fanInAtMost_rename_toCircuit _ mismatchOr
      (hor3 (hand2 (hnot trivial) trivial) (hand2 (hnot trivial) trivial)
        (hand3 trivial (hnot trivial) (hnot trivial)))

private theorem eval_gateMismatch (g : ∀ m, BooleanFunction m) {q m_out : ℕ}
    (Q : Circuit Boolean.signature q m_out) (k : Fin Q.size)
    (x : BitString q) (e : Fin Q.size → Bool) :
    (gateMismatch Q k).eval (extInterpretation g) (Fin.append x e) 0 =
      (e k != Boolean.interpretation (Q.program.lines k).op
        fun a => Wire.elim x e ((Q.program.lines k).wires a)) := by
  have hout : Fin.append x e ⟨q + k.val, by omega⟩ = e k := by
    change Fin.append x e (Fin.natAdd q k) = e k
    exact Fin.append_right x e k
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b =>
    cases b <;> simp only [Formula.eval_toCircuit, Formula.eval_rename, eval_mismatchConstFalse,
      eval_mismatchConstTrue, Function.comp_apply, hout, Boolean.interpretation]
  | not =>
    simp only [Formula.eval_toCircuit, Formula.eval_rename, eval_mismatchNot,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hout, finAppend_equivFin, Boolean.interpretation]
  | and =>
    simp only [Formula.eval_toCircuit, Formula.eval_rename, eval_mismatchAnd,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hout, finAppend_equivFin, Boolean.interpretation]
  | or =>
    simp only [Formula.eval_toCircuit, Formula.eval_rename, eval_mismatchOr,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hout, finAppend_equivFin, Boolean.interpretation]

private def gateMismatchCode (nW q k : ℕ) (g : Boolean.Op × List ℕ) :
    List (ExtOp × List ℕ) × List ℕ :=
  match g.1 with
  | .const false => Circuit.formulaCode nW mismatchConstFalse fun _ => q + k
  | .const true => Circuit.formulaCode nW mismatchConstTrue fun _ => q + k
  | .not => Circuit.formulaCode nW mismatchNot ![q + k, g.2.getD 0 0]
  | .and => Circuit.formulaCode nW mismatchAnd ![q + k, g.2.getD 0 0, g.2.getD 1 0]
  | .or => Circuit.formulaCode nW mismatchOr ![q + k, g.2.getD 0 0, g.2.getD 1 0]

private theorem code_gateMismatch {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) :
    (gateMismatch Q k).code =
      gateMismatchCode (q + Q.size) q k.val (Q.program.lines k).code := by
  unfold gateMismatch gateMismatchCode
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b => cases b <;> (rw [← Circuit.formulaCode_eq_code]; rfl)
  | not =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1; funext i; fin_cases i
    · rfl
    · simp only [Line.code, List.ofFn_succ, List.getD_cons_zero, Wire.toNat]; rfl
  | and =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1; funext i; fin_cases i
    · rfl
    · simp only [Line.code, List.ofFn_succ, List.getD_cons_zero, Wire.toNat]; rfl
    · simp only [Line.code, List.ofFn_succ, List.getD_cons_succ, List.getD_cons_zero, Wire.toNat]
      rfl
  | or =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1; funext i; fin_cases i
    · rfl
    · simp only [Line.code, List.ofFn_succ, List.getD_cons_zero, Wire.toNat]; rfl
    · simp only [Line.code, List.ofFn_succ, List.getD_cons_succ, List.getD_cons_zero, Wire.toNat]
      rfl

private theorem map_zipIdx_gateMismatchCode {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out) :
    Q.code.1.zipIdx.map (fun gk => gateMismatchCode (q + Q.size) q gk.2 gk.1) =
      List.ofFn fun k : Fin Q.size => (gateMismatch Q k).code := by
  have hlen : Q.code.1.length = Q.size := Circuit.length_code_fst Q
  refine List.ext_getElem (by simp only [List.length_map, List.length_zipIdx, List.length_ofFn,
    hlen]) fun i hi₁ hi₂ => ?_
  have hi : i < Q.size := by simpa only [List.length_ofFn] using hi₂
  have hcode_eq := Program.code_eq_ofFn_lines Q.program
  have hget : Q.code.1[i]'(hlen ▸ hi) = (Q.program.lines ⟨i, hi⟩).code := by
    change Q.program.code[i]'(by rw [Program.length_code]; exact hi) = _
    simp only [hcode_eq, List.getElem_ofFn]
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, zero_add, hget,
    code_gateMismatch]

private theorem computableInPolyTime_gateMismatchCode :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ((Boolean.Op × List ℕ) × ℕ) =>
        gateMismatchCode p.1.1 p.1.2 p.2.2 p.2.1)
      (encProd (encProd encNat encNat) (encProd Boolean.encGate encUnary))
      (Circuit.encCode encExtOp) := by
  let In := (ℕ × ℕ) × ((Boolean.Op × List ℕ) × ℕ)
  let encIn := encProd (encProd encNat encNat) (encProd Boolean.encGate encUnary)
  have hout : ComputableInPolyTime (fun p : In => p.1.2 + p.2.2) encIn encNat := by polytime
  have hw (j : ℕ) : ComputableInPolyTime (fun p : In => p.2.1.2.getD j 0) encIn encNat :=
    ComputableInPolyTime.listGetD_binary 0 (by polytime) (by polytime)
  have hf {m : ℕ} (F : Formula extSignature m) (w : In → Fin m → ℕ)
      (hw' : ∀ i, ComputableInPolyTime (fun p => w p i) encIn encNat) :
      ComputableInPolyTime (fun p => Circuit.formulaCode p.1.1 F (w p)) encIn
        (Circuit.encCode encExtOp) :=
    Circuit.computableInPolyTime_formulaCode F (by polytime) hw'
  have _ := hf mismatchConstFalse (fun p _ => p.1.2 + p.2.2) fun _ => hout
  have _ := hf mismatchConstTrue (fun p _ => p.1.2 + p.2.2) fun _ => hout
  have _ := hf mismatchNot (fun p => ![p.1.2 + p.2.2, p.2.1.2.getD 0 0])
    fun i => by fin_cases i; exacts [hout, hw 0]
  have _ := hf mismatchAnd (fun p => ![p.1.2 + p.2.2, p.2.1.2.getD 0 0, p.2.1.2.getD 1 0])
    fun i => by fin_cases i; exacts [hout, hw 0, hw 1]
  have _ := hf mismatchOr (fun p => ![p.1.2 + p.2.2, p.2.1.2.getD 0 0, p.2.1.2.getD 1 0])
    fun i => by fin_cases i; exacts [hout, hw 0, hw 1]
  have isOp (target : Boolean.Op) :
      ComputableInPolyTime (fun p : In => decide (p.2.1.1 = target)) encIn encBool :=
    (ComputableInPolyTime.of_finite fun op => decide (op = target)).comp (by polytime)
  have _ := isOp (.const false)
  have _ := isOp (.const true)
  have _ := isOp .not
  have _ := isOp .and
  refine (show ComputableInPolyTime (fun p : In =>
      if decide (p.2.1.1 = .const false) then
        Circuit.formulaCode p.1.1 mismatchConstFalse fun _ => p.1.2 + p.2.2
      else if decide (p.2.1.1 = .const true) then
        Circuit.formulaCode p.1.1 mismatchConstTrue fun _ => p.1.2 + p.2.2
      else if decide (p.2.1.1 = .not) then
        Circuit.formulaCode p.1.1 mismatchNot ![p.1.2 + p.2.2, p.2.1.2.getD 0 0]
      else if decide (p.2.1.1 = .and) then
        Circuit.formulaCode p.1.1 mismatchAnd
          ![p.1.2 + p.2.2, p.2.1.2.getD 0 0, p.2.1.2.getD 1 0]
      else
        Circuit.formulaCode p.1.1 mismatchOr
          ![p.1.2 + p.2.2, p.2.1.2.getD 0 0, p.2.1.2.getD 1 0])
      encIn (Circuit.encCode encExtOp) by polytime).of_enc_eq fun p => congrArg _ <| by
    dsimp only [gateMismatchCode]
    cases p.2.1.1 with
    | const b => cases b <;> rfl
    | _ => rfl

private def allWiresExt {q s : ℕ} (E : Circuit extSignature q s) :
    Circuit extSignature q (q + s) :=
  (Circuit.wiring extSignature id).append E

private theorem code_allWiresExt {q s : ℕ} (E : Circuit extSignature q s) :
    (allWiresExt E).code = Circuit.appendCode q ([], List.range q) E.code := by
  unfold allWiresExt
  rw [Circuit.code_append,
    Circuit.code_wiring_eq_map (f := (id : Fin q → Fin q)) (g := id) (fun _ => rfl), List.map_id]

end GateMismatchHelpers

/-! ### 2. Constant-depth `extSignature` verifier and output extractor -/

section VerifyAndExtractExt

/-- Constant-depth `Unbounded.extSignature` gate-consistency verifier for a De Morgan circuit `Q`
against a candidate multi-output wire-evaluator `E`. Evaluates to `false` on `idx` iff `E` computes
the exact gate trace `Q.program.eval Boolean.interpretation idx`. -/
def verifyDeMorganExt {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (E : Circuit extSignature q Q.size) : Circuit extSignature q 1 :=
  ((Circuit.oneGate (σ := extSignature) (.ac (.or Q.size)) id).comp
    (Circuit.pi (gateMismatch Q))).comp (allWiresExt E)

/-- Depth bound for `verifyDeMorganExt`: adds at most 4 layers over `E`. -/
theorem depth_verifyDeMorganExt_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (E : Circuit extSignature q Q.size) :
    (verifyDeMorganExt Q E).depth ≤ E.depth + 4 := by
  have := depth_gateMismatch_le Q
  circuit_bound [verifyDeMorganExt, allWiresExt]

/-- Size bound for `verifyDeMorganExt`. -/
theorem size_verifyDeMorganExt_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (E : Circuit extSignature q Q.size) :
    (verifyDeMorganExt Q E).size ≤ E.size + 8 * Q.size + 1 := by
  unfold verifyDeMorganExt allWiresExt
  rw [Circuit.size_comp, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    Circuit.size_oneGate, Circuit.size_pi]
  have hsum : (∑ k : Fin Q.size, (gateMismatch Q k).size) ≤ 8 * Q.size :=
    (Finset.sum_le_card_nsmul Finset.univ (fun k => (gateMismatch Q k).size) 8
      fun k _ => size_gateMismatch_le Q k).trans
      (by simp [Finset.card_univ, Fintype.card_fin, Nat.mul_comm])
  change 0 + E.size + (∑ k : Fin Q.size, (gateMismatch Q k).size + 1) ≤ _
  omega

/-- Total incoming wire bound for `verifyDeMorganExt`. -/
theorem totalFanIn_verifyDeMorganExt_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (E : Circuit extSignature q Q.size) :
    (verifyDeMorganExt Q E).totalFanIn ≤ E.totalFanIn + 17 * Q.size := by
  simp only [verifyDeMorganExt, allWiresExt, Circuit.totalFanIn_comp,
    Circuit.totalFanIn_append, Circuit.totalFanIn_wiring, Circuit.totalFanIn_pi,
    Circuit.totalFanIn_oneGate, zero_add]
  have hsum : (∑ k : Fin Q.size, (gateMismatch Q k).totalFanIn) ≤ 16 * Q.size :=
    (Finset.sum_le_card_nsmul Finset.univ _ 16
      fun k _ => cost_program_gateMismatch_le Q k).trans
      (by simp [Finset.card_univ, Fintype.card_fin, Nat.mul_comm])
  have har : extSignature.Arity (.ac (.or Q.size)) = Q.size := rfl
  linarith

/-- Per-gate fan-in bound for `verifyDeMorganExt`. -/
theorem fanInAtMost_verifyDeMorganExt {q m_out K : ℕ} (Q : Circuit Boolean.signature q m_out)
    (E : Circuit extSignature q Q.size) (hE : E.FanInAtMost K) :
    (verifyDeMorganExt Q E).FanInAtMost (max K (max Q.size 3)) := by
  unfold verifyDeMorganExt allWiresExt
  have h1 : (Circuit.oneGate (σ := extSignature) (.ac (.or Q.size)) id).FanInAtMost
      (max K (max Q.size 3)) :=
    Program.fanInAtMost_iff.2 fun k => by
      rw [Fin.eq_zero k]
      exact (le_max_left Q.size 3).trans (le_max_right _ _)
  exact (h1.comp (Circuit.fanInAtMost_pi fun k =>
    (fanInAtMost_gateMismatch Q k).mono ((le_max_right Q.size 3).trans (le_max_right _ _)))).comp
    ((Circuit.fanInAtMost_wiring _ _).append (hE.mono (le_max_left _ _)))

/-- Exact pointwise characterization of `verifyDeMorganExt`: evaluates to `false` on `idx` iff `E`
matches every gate value of `Q` on `idx`, under any extended gate interpretation `g`. -/
theorem eval_verifyDeMorganExt_eq_false_iff (g : ∀ k, BooleanFunction k) {q m_out : ℕ}
    (Q : Circuit Boolean.signature q m_out) (E : Circuit extSignature q Q.size)
    (idx : BitString q) :
    (verifyDeMorganExt Q E).eval (extInterpretation g) idx 0 = false ↔
      E.eval (extInterpretation g) idx = Q.program.eval Boolean.interpretation idx := by
  set I := extInterpretation g
  have hval : (verifyDeMorganExt Q E).eval I idx 0 =
      decide (∃ k : Fin Q.size,
        (E.eval I idx k != Boolean.interpretation (Q.program.lines k).op
          fun a => Wire.elim idx (E.eval I idx) ((Q.program.lines k).wires a)) = true) := by
    simp only [I, verifyDeMorganExt, allWiresExt, Circuit.eval_comp, Circuit.eval_oneGate,
      Circuit.eval_pi, Circuit.eval_append, Circuit.eval_wiring, Function.comp_id, id_eq,
      extInterpretation_ac, interpretation_or, eval_gateMismatch]
  rw [hval, decide_eq_false_iff_not, not_exists]
  simp only [bne_iff_ne, ne_eq, not_not]
  constructor
  · intro hall
    have htr := Q.program.eq_trace_of_forall_gate (I := Boolean.interpretation)
      (v := Wire.elim idx (E.eval I idx)) (x := idx) (fun _ => rfl) hall
    funext k
    exact congrFun htr (.gate k)
  · intro heq k
    rw [heq]
    exact Q.program.trace_gate Boolean.interpretation idx k

/-- Code-level compiler matching `(verifyDeMorganExt Q E).code`. -/
def verifyDeMorganExtCode (q : ℕ) (qGates : List (Boolean.Op × List ℕ))
    (eCode : List (ExtOp × List ℕ) × List ℕ) : List (ExtOp × List ℕ) × List ℕ :=
  let s := qGates.length
  let nW := q + s
  let checks := qGates.zipIdx.map fun gk => gateMismatchCode nW q gk.2 gk.1
  let piCode := Circuit.appendCodes nW checks
  let orCode : List (ExtOp × List ℕ) × List ℕ := ([(.ac (.or s), List.range s)], [s])
  let allW := Circuit.appendCode q ([], List.range q) eCode
  Circuit.compCode q (Circuit.compCode nW orCode piCode) allW

/-- `(verifyDeMorganExt Q E).code` agrees with `verifyDeMorganExtCode`. -/
theorem code_verifyDeMorganExt {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (E : Circuit extSignature q Q.size) :
    (verifyDeMorganExt Q E).code = verifyDeMorganExtCode q Q.code.1 E.code := by
  have horS : (Circuit.oneGate (σ := extSignature) (.ac (.or Q.size)) id).code =
      ([(.ac (.or Q.size), List.range Q.size)], [Q.size]) := by
    rw [Circuit.code_oneGate]
    congr 1
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    exact List.ext_getElem (by simp) fun i _ _ => by simp
  unfold verifyDeMorganExt verifyDeMorganExtCode
  dsimp only
  rw [Circuit.code_comp, Circuit.code_comp, Circuit.code_pi, code_allWiresExt, horS,
    Circuit.length_code_fst, map_zipIdx_gateMismatchCode]

/-- `verifyDeMorganExtCode` is computable in polynomial time. -/
theorem computableInPolyTime_verifyDeMorganExtCode :
    ComputableInPolyTime
      (fun p : ℕ × (List (Boolean.Op × List ℕ) × (List (ExtOp × List ℕ) × List ℕ)) =>
        verifyDeMorganExtCode p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList Boolean.encGate) (Circuit.encCode encExtOp)))
      (Circuit.encCode encExtOp) := by
  let encE := Circuit.encCode encExtOp
  let In := ℕ × (List (Boolean.Op × List ℕ) × (List (ExtOp × List ℕ) × List ℕ))
  let encIn := encProd encUnary (encProd (encList Boolean.encGate) encE)
  have hqU : ComputableInPolyTime (fun p : In => p.1) encIn encUnary := by polytime
  have hqB : ComputableInPolyTime (fun p : In => p.1) encIn encNat := by polytime
  have hsU : ComputableInPolyTime (fun p : In => p.2.1.length) encIn encUnary := by polytime
  have hnWB : ComputableInPolyTime (fun p : In => p.1 + p.2.1.length) encIn encNat := by polytime
  have hE : ComputableInPolyTime (fun p : In => p.2.2) encIn encE := by polytime
  have hzip : ComputableInPolyTime (fun p : In => p.2.1.zipIdx) encIn
      (encList (encProd Boolean.encGate encUnary)) :=
    (ComputableInPolyTime.zipIdx Boolean.encGate).comp (by polytime)
  have hchecks : ComputableInPolyTime
      (fun p : In => p.2.1.zipIdx.map fun gk =>
        gateMismatchCode (p.1 + p.2.1.length) p.1 gk.2 gk.1)
      encIn (encList encE) :=
    ComputableInPolyTime.mapWithInput hzip
      (computableInPolyTime_gateMismatchCode.comp
        (((hnWB.prod hqB).comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
  have hpi := Circuit.computableInPolyTime_appendCodes hnWB hchecks
  have _ : ComputableInPolyTime (fun p : In => List.range p.2.1.length) encIn (encList encNat) :=
    ComputableInPolyTime.range_binary.comp hsU
  have _ : ComputableInPolyTime (fun p : In => ExtOp.ac (.or p.2.1.length)) encIn encExtOp :=
    computableInPolyTime_extOr.comp hsU
  have horCode : ComputableInPolyTime
      (fun p : In => ([((ExtOp.ac (.or p.2.1.length)), List.range p.2.1.length)],
        [p.2.1.length])) encIn encE := by polytime
  have _ : ComputableInPolyTime (fun p : In => List.range p.1) encIn (encList encNat) :=
    ComputableInPolyTime.range_binary.comp hqU
  have hrangeQ : ComputableInPolyTime (fun p : In => (([] : List (ExtOp × List ℕ)),
      List.range p.1)) encIn encE := by polytime
  have hallW := Circuit.computableInPolyTime_appendCode hqB hrangeQ hE
  exact Circuit.computableInPolyTime_compCode hqB
    (Circuit.computableInPolyTime_compCode hnWB horCode hpi) hallW

/-- Zero-overhead projection of the output wire `Q.outputs 0` from a candidate wire-evaluator
`E`. -/
def extractOutput0Ext {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit extSignature q Q.size) : Circuit extSignature q 1 :=
  (Circuit.wiring extSignature fun _ : Fin 1 => Wire.equivFin q Q.size (Q.outputs 0)).comp
    (allWiresExt E)

/-- `extractOutput0Ext` adds no gates to `E`. -/
@[simp] theorem size_extractOutput0Ext {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit extSignature q Q.size) : (extractOutput0Ext Q E).size = E.size := by
  simp only [extractOutput0Ext, allWiresExt, Circuit.size_comp, Circuit.size_wiring,
    Circuit.size_append, zero_add, add_zero]

/-- `extractOutput0Ext` adds no depth to `E`. -/
theorem depth_extractOutput0Ext_le {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit extSignature q Q.size) : (extractOutput0Ext Q E).depth ≤ E.depth := by
  circuit_bound [extractOutput0Ext, allWiresExt]

/-- `extractOutput0Ext` preserves any per-gate fan-in bound of `E`. -/
theorem fanInAtMost_extractOutput0Ext {q K : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit extSignature q Q.size) (hE : E.FanInAtMost K) :
    (extractOutput0Ext Q E).FanInAtMost K :=
  (Circuit.fanInAtMost_wiring _ _).comp ((Circuit.fanInAtMost_wiring _ _).append hE)

/-- Pointwise evaluation of `extractOutput0Ext`. -/
theorem eval_extractOutput0Ext (g : ∀ k, BooleanFunction k) {q : ℕ}
    (Q : Circuit Boolean.signature q 1) (E : Circuit extSignature q Q.size) (idx : BitString q) :
    (extractOutput0Ext Q E).eval (extInterpretation g) idx 0 =
      Wire.elim idx (E.eval (extInterpretation g) idx) (Q.outputs 0) := by
  simp only [extractOutput0Ext, allWiresExt, Circuit.eval_comp, Circuit.eval_wiring,
    Circuit.eval_append, Function.comp_apply, Function.comp_id, finAppend_equivFin]

/-- Acceptance-count sandwich between `extractOutput0Ext`, `Q`, and `verifyDeMorganExt`. -/
theorem satCount_extractOutput0Ext_le_add_verifyDeMorganExt (g : ∀ k, BooleanFunction k) {q : ℕ}
    (Q : Circuit Boolean.signature q 1) (E : Circuit extSignature q Q.size) :
    (extractOutput0Ext Q E).satCount (extInterpretation g) ≤
      Q.satCount Boolean.interpretation +
        (verifyDeMorganExt Q E).satCount (extInterpretation g) := by
  set I := extInterpretation g
  refine (card_le_card fun idx hidx => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union] at hidx ⊢
  by_cases hv : (verifyDeMorganExt Q E).eval I idx 0 = true
  · exact Or.inr hv
  · left
    rw [eval_extractOutput0Ext,
      (eval_verifyDeMorganExt_eq_false_iff g Q E idx).1 (Bool.eq_false_iff.2 hv)] at hidx
    exact hidx

/-- Code-level compiler matching `(extractOutput0Ext Q E).code`. -/
def extractOutput0ExtCode (q : ℕ) (qOutputs : List ℕ)
    (eCode : List (ExtOp × List ℕ) × List ℕ) : List (ExtOp × List ℕ) × List ℕ :=
  Circuit.compCode q ([], qOutputs) (Circuit.appendCode q ([], List.range q) eCode)

/-- `(extractOutput0Ext Q E).code` agrees with `extractOutput0ExtCode`. -/
theorem code_extractOutput0Ext {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit extSignature q Q.size) :
    (extractOutput0Ext Q E).code = extractOutput0ExtCode q Q.code.2 E.code := by
  have houtW : (Circuit.wiring extSignature fun _ : Fin 1 =>
      Wire.equivFin q Q.size (Q.outputs 0)).code = ([], Q.code.2) := by
    simp only [List.ofFn_succ, List.ofFn_zero, Circuit.code]
    cases Q.outputs 0 <;> rfl
  unfold extractOutput0Ext extractOutput0ExtCode
  rw [Circuit.code_comp, code_allWiresExt, houtW]

/-- `extractOutput0ExtCode` is computable in polynomial time. -/
theorem computableInPolyTime_extractOutput0ExtCode :
    ComputableInPolyTime
      (fun p : ℕ × (List ℕ × (List (ExtOp × List ℕ) × List ℕ)) =>
        extractOutput0ExtCode p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList encNat) (Circuit.encCode encExtOp)))
      (Circuit.encCode encExtOp) := by
  let encE := Circuit.encCode encExtOp
  let In := ℕ × (List ℕ × (List (ExtOp × List ℕ) × List ℕ))
  let encIn := encProd encUnary (encProd (encList encNat) encE)
  have hqB : ComputableInPolyTime (fun p : In => p.1) encIn encNat := by polytime
  have _ : ComputableInPolyTime (fun p : In => List.range p.1) encIn (encList encNat) :=
    ComputableInPolyTime.range_binary.comp (by polytime)
  have hrangeQ : ComputableInPolyTime (fun p : In => (([] : List (ExtOp × List ℕ)),
      List.range p.1)) encIn encE := by polytime
  have hE : ComputableInPolyTime (fun p : In => p.2.2) encIn encE := by polytime
  have hallW := Circuit.computableInPolyTime_appendCode hqB hrangeQ hE
  exact Circuit.computableInPolyTime_compCode hqB (by polytime) hallW

end VerifyAndExtractExt

/-! ### 3. Universal `TC⁰` wire-evaluator extraction -/

section WireEvaluatorTC0

private theorem exists_gateEvaluator_of_TC0Wires {d₀ Cs ds : ℕ}
    {s : ℕ → ℕ} (hs_le : ∀ n, s n ≤ Cs * (n + 1) ^ ds)
    (hU : ∀ n, ∃ C : Circuit extSignature n 1,
      C.Computes (extInterpretation majority) (single (circuitEvalLanguage.slice n)) ∧
      C.depth ≤ d₀ ∧ C.size ≤ s n ∧ C.totalFanIn ≤ s n)
    {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out) (k : Fin Q.size) :
    let prefCap := 124 * (Q.size + 1) * (q + Q.size + 2)
    let bCap := Cs * (q + prefCap + 1) ^ ds + 2
    ∃ Ek : Circuit extSignature q 1,
      (∀ idx, Ek.eval (extInterpretation majority) idx 0 =
        Q.program.eval Boolean.interpretation idx k) ∧
      Ek.depth ≤ d₀ + 1 ∧ Ek.size ≤ bCap ∧ Ek.totalFanIn ≤ bCap := by
  classical
  intro prefCap bCap
  let Qk : Circuit Boolean.signature q 1 := ⟨Q.program, fun _ => .gate k⟩
  obtain ⟨U, hUc, hUd, hUs, hUw⟩ := hU ((evalPrefix Qk).length + q)
  have hpref : (evalPrefix Qk).length ≤ prefCap :=
    length_evalPrefix_le_of_le le_rfl Qk le_rfl
  have hs_bound : s ((evalPrefix Qk).length + q) ≤ Cs * (q + prefCap + 1) ^ ds :=
    (hs_le _).trans (Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left (by omega) ds))
  refine ⟨hardwirePrefix toExt (evalPrefix Qk) U, fun idx => ?_,
    (depth_hardwirePrefix_le toExt _ U).trans (Nat.add_le_add_right hUd 1),
    (size_hardwirePrefix toExt _ U).trans_le (Nat.add_le_add_right (hUs.trans hs_bound) 2),
    (totalFanIn_hardwirePrefix toExt _ U).trans_le
      ((hUw.trans hs_bound).trans (Nat.le_add_right _ 2))⟩
  rw [congrFun (eval_hardwirePrefix (evalPrefix Qk) U idx) 0,
    congrFun (hUc (BitString.ofList _ (evalPrefix Qk ++ List.ofFn idx))) 0]
  simp only [single, Language.slice]
  rw [BitString.ofFn_ofList (by simp), Bool.eq_iff_iff, decide_eq_true_iff,
    mem_circuitEvalLanguage_evalPrefix]
  rfl

/-- **Universal `TC⁰` wire-evaluator extraction** ([Williams2014], Lemma 5.1): if
`circuitEvalLanguage ∈ TC0`, then there exist `d₀, cE, kE` such that every De Morgan circuit `Q`
on `q` inputs has a depth-`≤ d₀ + 1` `Unbounded.extSignature` (`majority`) multi-output circuit
computing `Q.program.eval Boolean.interpretation` whose size, total fan-in, and binary code length
are all bounded by `cE * (q + Q.size + 1) ^ kE`. -/
theorem exists_wireEvaluatorExt_of_circuitEval_mem_TC0
    (hEval : circuitEvalLanguage ∈ TC0) :
    ∃ d₀ cE kE : ℕ, ∀ {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out),
      ∃ E : Circuit extSignature q Q.size,
        E.eval (extInterpretation majority) = Q.program.eval Boolean.interpretation ∧
        E.depth ≤ d₀ + 1 ∧
        E.size ≤ cE * (q + Q.size + 1) ^ kE ∧
        E.totalFanIn ≤ cE * (q + Q.size + 1) ^ kE ∧
        (Circuit.encCode encExtOp E.code).length ≤ cE * (q + Q.size + 1) ^ kE := by
  classical
  obtain ⟨d₀, s, hs_poly, hU⟩ : circuitEvalLanguage ∈ TC0Wires := TC0_eq_TC0Wires ▸ hEval
  obtain ⟨Cs, ds, hs_le⟩ := polynomiallyBounded_iff_le.1 hs_poly
  let bigB := fun n => Cs * (n + 124 * (n + 2) ^ 2 + 1) ^ ds + 2
  obtain ⟨Cb, db, hbigB_le⟩ := polynomiallyBounded_iff_le.1 (by dsimp [bigB]; fun_prop :
    PolynomiallyBounded bigB)
  let K : ℕ := 32 * (Cb + 2) * (Cb + 1) * (Cb + 2)
  refine ⟨d₀, K, (db + 2) * 3, fun {q m_out} Q => ?_⟩
  have hpref_le : 124 * (Q.size + 1) * (q + Q.size + 2) ≤ 124 * (q + Q.size + 2) ^ 2 := by
    calc 124 * (Q.size + 1) * (q + Q.size + 2)
        ≤ 124 * (q + Q.size + 2) * (q + Q.size + 2) := Nat.mul_le_mul_right _ (by omega)
      _ = 124 * (q + Q.size + 2) ^ 2 := by ring
  have hb_le : Cs * (q + 124 * (Q.size + 1) * (q + Q.size + 2) + 1) ^ ds + 2 ≤
      Cb * (q + Q.size + 1) ^ db := by
    refine le_trans ?_ (hbigB_le (q + Q.size))
    dsimp only [bigB]
    have hq1 : q ≤ q + Q.size := Nat.le_add_right q Q.size
    have hq2 : q + Q.size + 2 = (q + Q.size) + 2 := by omega
    rw [← hq2]
    gcongr
  choose Ek hEk_eval hEk_depth hEk_size hEk_wires using
    fun k : Fin Q.size => exists_gateEvaluator_of_TC0Wires hs_le hU Q k
  let E : Circuit extSignature q Q.size := Circuit.pi Ek
  have hsum_le (f : Fin Q.size → ℕ) (hf : ∀ k, f k ≤ Cb * (q + Q.size + 1) ^ db) :
      ∑ k : Fin Q.size, f k ≤ Cb * (q + Q.size + 1) ^ (db + 1) := by
    calc ∑ k : Fin Q.size, f k
        ≤ Q.size * (Cb * (q + Q.size + 1) ^ db) :=
          (Finset.sum_le_card_nsmul Finset.univ f _ fun k _ => hf k).trans (by simp)
      _ ≤ (q + Q.size + 1) * (Cb * (q + Q.size + 1) ^ db) := Nat.mul_le_mul_right _ (by omega)
      _ = Cb * (q + Q.size + 1) ^ (db + 1) := by ring
  have hE_size : E.size ≤ Cb * (q + Q.size + 1) ^ (db + 1) :=
    (Circuit.size_pi Ek).le.trans (hsum_le _ fun k => (hEk_size k).trans hb_le)
  have hE_wires : E.totalFanIn ≤ Cb * (q + Q.size + 1) ^ (db + 1) := by
    rw [Circuit.totalFanIn, Circuit.cost_program_pi]
    exact hsum_le (fun k => (Ek k).totalFanIn) fun k => (hEk_wires k).trans hb_le
  have hCb_le_K : Cb * (q + Q.size + 1) ^ (db + 1) ≤ K * (q + Q.size + 1) ^ ((db + 2) * 3) :=
    Nat.mul_le_mul (by
      have h1 : 1 ≤ (Cb + 1) * (Cb + 2) := Nat.mul_pos (by omega) (by omega)
      dsimp only [K]; nlinarith)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  refine ⟨E, funext fun idx => funext fun k =>
    (congrFun (Circuit.eval_pi Ek idx) k).trans (hEk_eval k idx),
    Circuit.depth_pi_le Ek hEk_depth, hE_size.trans hCb_le_K, hE_wires.trans hCb_le_K, ?_⟩
  have hpow1 : 1 ≤ (q + Q.size + 1) ^ (db + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hqsz1 : q + Q.size + 1 ≤ (q + Q.size + 1) ^ (db + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero db) _
  have hP1 : E.size + Q.size + 1 ≤ (Cb + 2) * (q + Q.size + 1) ^ (db + 1) := by nlinarith
  have hP2 : E.totalFanIn + 1 ≤ (Cb + 1) * (q + Q.size + 1) ^ (db + 1) := by nlinarith
  have hP3 : q + E.size + 2 ≤ (Cb + 2) * (q + Q.size + 1) ^ (db + 1) := by nlinarith
  calc (Circuit.encCode encExtOp E.code).length
      ≤ 32 * (E.size + Q.size + 1) * (E.totalFanIn + 1) * (q + E.size + 2) :=
        length_encCode_le_of_totalFanIn E
    _ ≤ 32 * ((Cb + 2) * (q + Q.size + 1) ^ (db + 1)) *
          ((Cb + 1) * (q + Q.size + 1) ^ (db + 1)) *
          ((Cb + 2) * (q + Q.size + 1) ^ (db + 1)) := by gcongr
    _ = K * (q + Q.size + 1) ^ ((db + 1) * 3) := by dsimp only [K]; ring
    _ ≤ K * (q + Q.size + 1) ^ ((db + 2) * 3) :=
        Nat.mul_le_mul_left K (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))

end WireEvaluatorTC0

end Cslib.Complexity.AlgorithmsToLowerBounds
