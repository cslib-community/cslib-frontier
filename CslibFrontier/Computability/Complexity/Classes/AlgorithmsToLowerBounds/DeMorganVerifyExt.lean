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

private theorem finAppend_equivFin {q s : ℕ} (x : BitString q) (e : Fin s → Bool) (w : Wire q s) :
    Fin.append x e (Wire.equivFin q s w) = Wire.elim x e w := by
  cases w <;> simp [circuit_simps]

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

private theorem fanInAtMost_rename_toCircuit {σ : Signature} {n m K : ℕ} (f : Fin n → Fin m)
    (F : Formula σ n) (hF : F.FanInAtMost K) : (F.rename f).toCircuit.FanInAtMost K := by
  induction F with
  | input _ => exact Circuit.fanInAtMost_wiring _ _
  | gate op sub ih =>
    have h1 : (Circuit.oneGate (σ := σ) op id).FanInAtMost K :=
      Program.fanInAtMost_iff.2 fun k => by
        rw [Fin.eq_zero k]
        exact hF.1
    exact h1.comp (Circuit.fanInAtMost_pi fun i => ih i (hF.2 i))

private theorem depth_gateMismatch_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) : (gateMismatch Q k).depth ≤ 3 := by
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, _⟩
  cases op <;> try cases ‹Bool›
  all_goals refine (Formula.depth_toCircuit_le _).trans ?_
  all_goals simpa [Formula.rename] using
    (Formula.depth_bind_le (c := 0) (fun _ => by simp) _).trans (by decide)

private theorem size_gateMismatch_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) : (gateMismatch Q k).size ≤ 8 := by
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, _⟩
  cases op <;> try cases ‹Bool›
  all_goals rw [Formula.size_toCircuit, ← Formula.cost_one, Formula.cost_rename]
  all_goals decide

private theorem cost_program_gateMismatch_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) : (gateMismatch Q k).program.cost extSignature.Arity ≤ 16 := by
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, _⟩
  cases op <;> try cases ‹Bool›
  all_goals rw [Formula.cost_toCircuit, Formula.cost_rename]
  all_goals decide

private theorem fanInAtMost_gateMismatch {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) : (gateMismatch Q k).FanInAtMost 3 := by
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, _⟩
  cases op <;> try cases ‹Bool›
  all_goals exact fanInAtMost_rename_toCircuit _ _ (by
    simp [Formula.FanInAtMost, mismatchConstFalse, mismatchConstTrue, mismatchNot, mismatchAnd,
      mismatchOr, fOr2, fOr3, fAnd2, fAnd3, fNot, Fin.forall_fin_succ, extSignature,
      ExtOp.arity, Unbounded.Op.arity])

private theorem eval_gateMismatch (g : ∀ m, BooleanFunction m) {q m_out : ℕ}
    (Q : Circuit Boolean.signature q m_out) (k : Fin Q.size)
    (x : BitString q) (e : Fin Q.size → Bool) :
    (gateMismatch Q k).eval (extInterpretation g) (Fin.append x e) 0 =
      (e k != Boolean.interpretation (Q.program.lines k).op
        fun a => Wire.elim x e ((Q.program.lines k).wires a)) := by
  have hout : Fin.append x e ⟨q + k.val, by omega⟩ = e k := Fin.append_right x e k
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op <;> try cases ‹Bool›
  all_goals simp [mismatchConstFalse, mismatchConstTrue, mismatchNot, mismatchAnd, mismatchOr,
    fOr2, fOr3, fAnd2, fAnd3, fNot, hout, finAppend_equivFin, Boolean.interpretation,
    Fin.exists_fin_succ, Fin.forall_fin_succ]
  all_goals grind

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
  | const b => cases b <;> exact (Circuit.formulaCode_eq_code _ _).symm
  | not | and | or =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1
    funext i
    fin_cases i <;> simp [Line.code, List.ofFn_succ, Wire.toNat]

private theorem map_zipIdx_gateMismatchCode {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out) :
    Q.code.1.zipIdx.map (fun gk => gateMismatchCode (q + Q.size) q gk.2 gk.1) =
      List.ofFn fun k : Fin Q.size => (gateMismatch Q k).code := by
  rw [show Q.code.1 = Q.program.code from rfl]
  refine List.ext_getElem
    (by rw [List.length_map, List.length_zipIdx, Program.length_code, List.length_ofFn])
    fun i _ _ => ?_
  simp [Program.code_eq_ofFn_lines, code_gateMismatch]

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
  refine ComputableInPolyTime.finite_cases (tag := fun p : In => p.2.1.1)
    (branch := fun op p => gateMismatchCode p.1.1 p.1.2 p.2.2 (op, p.2.1.2))
    (by polytime) fun op => ?_
  cases op <;> try cases ‹Bool›
  all_goals refine Circuit.computableInPolyTime_formulaCode _ (by polytime) fun i => ?_
  all_goals fin_cases i <;> first | exact hout | exact hw 0 | exact hw 1

private def allWiresExt {q s : ℕ} (E : Circuit extSignature q s) :
    Circuit extSignature q (q + s) :=
  (Circuit.wiring extSignature id).append E

private theorem code_allWiresExt {q s : ℕ} (E : Circuit extSignature q s) :
    (allWiresExt E).code = Circuit.appendCode q ([], List.range q) E.code := by
  rw [allWiresExt, Circuit.code_append,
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
  have := size_gateMismatch_le Q
  circuit_bound [verifyDeMorganExt, allWiresExt]

/-- Total incoming wire bound for `verifyDeMorganExt`. -/
theorem totalFanIn_verifyDeMorganExt_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (E : Circuit extSignature q Q.size) :
    (verifyDeMorganExt Q E).totalFanIn ≤ E.totalFanIn + 17 * Q.size := by
  have hsum : (∑ k : Fin Q.size, (gateMismatch Q k).totalFanIn) ≤ 16 * Q.size := by
    simpa [Circuit.totalFanIn, Nat.mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ 16
      fun k _ => cost_program_gateMismatch_le Q k
  simp [verifyDeMorganExt, allWiresExt, Circuit.totalFanIn_comp, Circuit.totalFanIn_append,
    Circuit.totalFanIn_wiring, Circuit.totalFanIn_pi, Circuit.totalFanIn_oneGate, extSignature,
    ExtOp.arity, Unbounded.Op.arity]
  omega

/-- Per-gate fan-in bound for `verifyDeMorganExt`. -/
theorem fanInAtMost_verifyDeMorganExt {q m_out K : ℕ} (Q : Circuit Boolean.signature q m_out)
    (E : Circuit extSignature q Q.size) (hE : E.FanInAtMost K) :
    (verifyDeMorganExt Q E).FanInAtMost (max K (max Q.size 3)) := by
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
  simp only [verifyDeMorganExt, allWiresExt, circuit_simps, Function.comp_id, id_eq,
    extInterpretation_ac, interpretation_or, eval_gateMismatch, decide_eq_false_iff_not,
    not_exists, bne_iff_ne, ne_eq, not_not]
  refine ⟨fun hall => funext fun k =>
      congrFun (Q.program.eq_trace_of_forall_gate (I := Boolean.interpretation)
        (v := Wire.elim idx (E.eval (extInterpretation g) idx)) (fun _ => rfl) hall) (.gate k),
    fun heq k => heq ▸ Q.program.trace_gate Boolean.interpretation idx k⟩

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
  have _ : ComputableInPolyTime
      (fun p : In => p.2.1.zipIdx.map fun gk =>
        gateMismatchCode (p.1 + p.2.1.length) p.1 gk.2 gk.1)
      encIn (encList encE) :=
    ComputableInPolyTime.mapWith computableInPolyTime_gateMismatchCode
      (show ComputableInPolyTime (fun p : In => (p.1 + p.2.1.length, p.1)) encIn
        (encProd encNat encNat) by polytime)
      ((ComputableInPolyTime.zipIdx Boolean.encGate).comp
        (show ComputableInPolyTime (fun p : In => p.2.1) encIn (encList Boolean.encGate) by
          polytime))
  have _ : ComputableInPolyTime (fun p : In => List.range p.2.1.length) encIn (encList encNat) :=
    ComputableInPolyTime.range_binary.comp (by polytime)
  have _ : ComputableInPolyTime (fun p : In => ExtOp.ac (.or p.2.1.length)) encIn encExtOp :=
    computableInPolyTime_extOr.comp (by polytime)
  have _ : ComputableInPolyTime (fun p : In => List.range p.1) encIn (encList encNat) :=
    ComputableInPolyTime.range_binary.comp (by polytime)
  polytime [verifyDeMorganExtCode]

/-- Zero-overhead projection of the output wire `Q.outputs 0` from a candidate wire-evaluator
`E`. -/
def extractOutput0Ext {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit extSignature q Q.size) : Circuit extSignature q 1 :=
  (Circuit.wiring extSignature fun _ : Fin 1 => Wire.equivFin q Q.size (Q.outputs 0)).comp
    (allWiresExt E)

/-- `extractOutput0Ext` adds no gates to `E`. -/
@[simp] theorem size_extractOutput0Ext {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit extSignature q Q.size) : (extractOutput0Ext Q E).size = E.size := by
  simp [extractOutput0Ext, allWiresExt]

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
  simp [extractOutput0Ext, allWiresExt, circuit_simps, finAppend_equivFin]

/-- Acceptance-count sandwich between `extractOutput0Ext`, `Q`, and `verifyDeMorganExt`. -/
theorem satCount_extractOutput0Ext_le_add_verifyDeMorganExt (g : ∀ k, BooleanFunction k) {q : ℕ}
    (Q : Circuit Boolean.signature q 1) (E : Circuit extSignature q Q.size) :
    (extractOutput0Ext Q E).satCount (extInterpretation g) ≤
      Q.satCount Boolean.interpretation +
        (verifyDeMorganExt Q E).satCount (extInterpretation g) := by
  refine (card_le_card fun idx hidx => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union] at hidx ⊢
  cases hv : (verifyDeMorganExt Q E).eval (extInterpretation g) idx 0 with
  | true => exact Or.inr rfl
  | false =>
    left
    rwa [eval_extractOutput0Ext, (eval_verifyDeMorganExt_eq_false_iff g Q E idx).1 hv] at hidx

/-- Code-level compiler matching `(extractOutput0Ext Q E).code`. -/
def extractOutput0ExtCode (q : ℕ) (qOutputs : List ℕ)
    (eCode : List (ExtOp × List ℕ) × List ℕ) : List (ExtOp × List ℕ) × List ℕ :=
  Circuit.compCode q ([], qOutputs) (Circuit.appendCode q ([], List.range q) eCode)

/-- `(extractOutput0Ext Q E).code` agrees with `extractOutput0ExtCode`. -/
theorem code_extractOutput0Ext {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit extSignature q Q.size) :
    (extractOutput0Ext Q E).code = extractOutput0ExtCode q Q.code.2 E.code := by
  rw [extractOutput0Ext, extractOutput0ExtCode, Circuit.code_comp, code_allWiresExt]
  congr 1

/-- `extractOutput0ExtCode` is computable in polynomial time. -/
theorem computableInPolyTime_extractOutput0ExtCode :
    ComputableInPolyTime
      (fun p : ℕ × (List ℕ × (List (ExtOp × List ℕ) × List ℕ)) =>
        extractOutput0ExtCode p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList encNat) (Circuit.encCode encExtOp)))
      (Circuit.encCode encExtOp) := by
  have _ : ComputableInPolyTime
      (fun p : ℕ × (List ℕ × (List (ExtOp × List ℕ) × List ℕ)) => List.range p.1)
      (encProd encUnary (encProd (encList encNat) (Circuit.encCode encExtOp))) (encList encNat) :=
    ComputableInPolyTime.range_binary.comp (by polytime)
  polytime [extractOutput0ExtCode]

end VerifyAndExtractExt

/-! ### 3. Universal `TC⁰` wire-evaluator extraction -/

section WireEvaluatorTC0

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
  obtain ⟨Cb, db, hbigB_le⟩ := polynomiallyBounded_iff_le.1 (show PolynomiallyBounded
    (fun n => Cs * (n + 124 * (n + 2) ^ 2 + 1) ^ ds + 2) by fun_prop)
  let K : ℕ := 32 * (Cb + 2) * (Cb + 1) * (Cb + 2)
  refine ⟨d₀, K, (db + 1) * 3, fun {q m_out} Q => ?_⟩
  have hgate (k : Fin Q.size) : ∃ Ek : Circuit extSignature q 1,
      (∀ idx, Ek.eval (extInterpretation majority) idx 0 =
        Q.program.eval Boolean.interpretation idx k) ∧
      Ek.depth ≤ d₀ + 1 ∧ Ek.size ≤ Cb * (q + Q.size + 1) ^ db ∧
      Ek.totalFanIn ≤ Cb * (q + Q.size + 1) ^ db := by
    let Qk : Circuit Boolean.signature q 1 := ⟨Q.program, fun _ => .gate k⟩
    obtain ⟨U, hUc, hUd, hUs, hUw⟩ := hU ((evalPrefix Qk).length + q)
    have hlen : (evalPrefix Qk).length + q + 1 ≤
        (q + Q.size) + 124 * ((q + Q.size) + 2) ^ 2 + 1 := by
      nlinarith [length_evalPrefix_le_of_le (le_refl q) Qk (le_refl Q.size)]
    have hs_b : s ((evalPrefix Qk).length + q) + 2 ≤ Cb * (q + Q.size + 1) ^ db :=
      (Nat.add_le_add_right ((hs_le _).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen _))) 2).trans (hbigB_le (q + Q.size))
    refine ⟨hardwirePrefix toExt (evalPrefix Qk) U, fun idx => ?_,
      (depth_hardwirePrefix_le toExt _ U).trans (Nat.add_le_add_right hUd 1),
      (size_hardwirePrefix toExt _ U).trans_le ((Nat.add_le_add_right hUs 2).trans hs_b),
      (totalFanIn_hardwirePrefix toExt _ U).trans_le
        ((hUw.trans (Nat.le_add_right _ 2)).trans hs_b)⟩
    rw [congrFun (eval_hardwirePrefix _ U idx) 0, Circuit.computes_single_iff.mp hUc,
      Bool.eq_iff_iff, Language.slice_eq_true_iff, BitString.ofFn_ofList (by simp),
      mem_circuitEvalLanguage_evalPrefix]
    rfl
  choose Ek hEk_eval hEk_depth hEk_size hEk_wires using hgate
  let E : Circuit extSignature q Q.size := Circuit.pi Ek
  let M : ℕ := (q + Q.size + 1) ^ (db + 1)
  have hsum_le (f : Fin Q.size → ℕ) (hf : ∀ k, f k ≤ Cb * (q + Q.size + 1) ^ db) :
      ∑ k : Fin Q.size, f k ≤ Cb * M :=
    ((Finset.sum_le_card_nsmul Finset.univ f _ fun k _ => hf k).trans_eq
      (by simp : _ = Q.size * (Cb * (q + Q.size + 1) ^ db))).trans
      ((Nat.mul_le_mul_right _ (by omega : Q.size ≤ q + Q.size + 1)).trans_eq
        (by rw [mul_left_comm, ← pow_succ']))
  have hE_size : E.size ≤ Cb * M := (Circuit.size_pi Ek).le.trans (hsum_le _ hEk_size)
  have hE_wires : E.totalFanIn ≤ Cb * M := by
    simpa [E, Circuit.totalFanIn, Circuit.cost_program_pi] using hsum_le _ hEk_wires
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hMq : q + Q.size + 1 ≤ M := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hCb_le_K : Cb * M ≤ K * (q + Q.size + 1) ^ ((db + 1) * 3) :=
    Nat.mul_le_mul
      (show Cb ≤ 32 * (Cb + 2) * (Cb + 1) * (Cb + 2) by
        nlinarith [Nat.mul_pos (Nat.succ_pos Cb) (Nat.succ_pos (Cb + 1))])
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  refine ⟨E, funext fun idx => funext fun k =>
    (congrFun (Circuit.eval_pi Ek idx) k).trans (hEk_eval k idx),
    Circuit.depth_pi_le Ek hEk_depth, hE_size.trans hCb_le_K, hE_wires.trans hCb_le_K,
    (length_encCode_le_of_totalFanIn E).trans ?_⟩
  calc _ ≤ 32 * ((Cb + 2) * M) * ((Cb + 1) * M) * ((Cb + 2) * M) := by gcongr <;> nlinarith
    _ = (32 * (Cb + 2) * (Cb + 1) * (Cb + 2)) * M ^ 3 := by ring
    _ = K * (q + Q.size + 1) ^ ((db + 1) * 3) := congrArg (K * ·) (pow_mul _ _ _).symm

end WireEvaluatorTC0

end Cslib.Complexity.AlgorithmsToLowerBounds
