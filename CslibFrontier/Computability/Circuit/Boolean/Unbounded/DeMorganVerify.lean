/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Constant-depth gate-consistency verifier over `Unbounded.extSignature`

Given a fan-in-2 De Morgan circuit `Q` on `q` inputs and a candidate multi-output wire-evaluator
circuit `E` over `Cslib.Circuits.Boolean.Unbounded.extSignature` on `q` inputs with `Q.size`
outputs, `verifyDeMorganExt Q E` builds a single-output `Unbounded.extSignature` circuit on `q`
inputs that outputs `false` on input `x` if and only if `E` computes the exact gate trace
`Q.program.eval Boolean.interpretation x` at `x` (`eval_verifyDeMorganExt_eq_false_iff`),
polymorphically in the extra-gate interpretation `g : ∀ k, BooleanFunction k`.

Each gate `k` of `Q` is checked by a constant-depth (`≤ 3`) formula gadget over `NOT`, `AND`, and
`OR` (`gateMismatch Q k`), and all `Q.size` mismatch flags are combined by a single unbounded
`OR` gate, yielding depth `≤ E.depth + 4` (`depth_verifyDeMorganExt_le`), size
`≤ E.size + 8 * Q.size + 1` (`size_verifyDeMorganExt_le`), total fan-in
`≤ E.totalFanIn + 17 * Q.size` (`totalFanIn_verifyDeMorganExt_le`), and a polynomial-time raw code
builder `verifyDeMorganExtCode` (`code_verifyDeMorganExt`,
`computableInPolyTime_verifyDeMorganExtCode`).

## Main definitions

* `Cslib.Circuits.Boolean.Unbounded.verifyDeMorganExt`: constant-depth gate-consistency verifier
  circuit over `Unbounded.extSignature`.
* `Cslib.Circuits.Boolean.Unbounded.verifyDeMorganExtCode`: raw circuit code builder matching
  `(verifyDeMorganExt Q E).code`.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.depth_verifyDeMorganExt_le`,
  `Cslib.Circuits.Boolean.Unbounded.size_verifyDeMorganExt_le`,
  `Cslib.Circuits.Boolean.Unbounded.totalFanIn_verifyDeMorganExt_le`: depth, size, and wire bounds.
* `Cslib.Circuits.Boolean.Unbounded.eval_verifyDeMorganExt_eq_false_iff`: `verifyDeMorganExt Q E`
  outputs `false` on `x` iff `E` evaluates every gate of `Q` faithfully on `x`.
* `Cslib.Circuits.Boolean.Unbounded.code_verifyDeMorganExt`,
  `Cslib.Circuits.Boolean.Unbounded.computableInPolyTime_verifyDeMorganExtCode`: code equality and
  polynomial-time compilation of `verifyDeMorganExt`.
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean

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
    extInterpretation_ac, interpretation_not]
  cases v 0 <;> rfl

private theorem eval_mismatchNot (g : ∀ m, BooleanFunction m) (v : BitString 2) :
    mismatchNot.eval (extInterpretation g) v = (v 0 != !v 1) := by
  simp only [mismatchNot, fOr2, fAnd2, fNot, Formula.eval_gate, Formula.eval_input,
    extInterpretation_ac, interpretation_or, interpretation_and, interpretation_not,
    Fin.exists_fin_two, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases v 0 <;> cases v 1 <;> decide

private theorem eval_mismatchAnd (g : ∀ m, BooleanFunction m) (v : BitString 3) :
    mismatchAnd.eval (extInterpretation g) v = (v 0 != (v 1 && v 2)) := by
  simp only [mismatchAnd, fOr3, fAnd3, fAnd2, fNot, Formula.eval_gate, Formula.eval_input,
    extInterpretation_ac, interpretation_or, interpretation_and, interpretation_not,
    Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Fin.forall_fin_succ, Fin.forall_fin_zero,
    and_true, Matrix.cons_val_zero, Matrix.cons_val_succ]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> decide

private theorem eval_mismatchOr (g : ∀ m, BooleanFunction m) (v : BitString 3) :
    mismatchOr.eval (extInterpretation g) v = (v 0 != (v 1 || v 2)) := by
  simp only [mismatchOr, fOr3, fAnd3, fAnd2, fNot, Formula.eval_gate, Formula.eval_input,
    extInterpretation_ac, interpretation_or, interpretation_and, interpretation_not,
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

private theorem depth_gateMismatch_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) : (gateMismatch Q k).depth ≤ 3 := by
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b => cases b <;> exact depth_rename_toCircuit_le _ _ (by decide)
  | not | and | or => exact depth_rename_toCircuit_le _ _ (by decide)

private theorem size_gateMismatch_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) : (gateMismatch Q k).size ≤ 8 := by
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b =>
    cases b <;> (rw [Formula.size_toCircuit, ← Formula.cost_one, Formula.cost_rename]; decide)
  | not | and | or => rw [Formula.size_toCircuit, ← Formula.cost_one, Formula.cost_rename]; decide

private theorem cost_program_gateMismatch_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) : (gateMismatch Q k).program.cost extSignature.Arity ≤ 16 := by
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b => cases b <;> (rw [Formula.cost_toCircuit, Formula.cost_rename]; decide)
  | not | and | or => rw [Formula.cost_toCircuit, Formula.cost_rename]; decide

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
    congr 1; funext i
    match i with
    | 0 => rfl
    | 1 => simp only [Line.code, List.ofFn_succ, List.getD_cons_zero, Wire.toNat]; rfl
  | and | or =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1; funext i
    match i with
    | 0 => rfl
    | 1 => simp only [Line.code, List.ofFn_succ, List.getD_cons_zero, Wire.toNat]; rfl
    | 2 =>
      simp only [Line.code, List.ofFn_succ, List.getD_cons_succ, List.getD_cons_zero, Wire.toNat]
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
  have hnW : ComputableInPolyTime (fun p : In => p.1.1) encIn encNat := by polytime
  have hout : ComputableInPolyTime (fun p : In => p.1.2 + p.2.2) encIn encNat := by polytime
  have hop : ComputableInPolyTime (fun p : In => p.2.1.1) encIn Boolean.encOp := by polytime
  have hws : ComputableInPolyTime (fun p : In => p.2.1.2) encIn (encList encNat) := by polytime
  have hw0 := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hws (.const 0)
  have hw1 := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hws (.const 1)
  have hfFalse := Circuit.computableInPolyTime_formulaCode (encOp := encExtOp)
    mismatchConstFalse hnW (fun _ => hout)
  have hfTrue := Circuit.computableInPolyTime_formulaCode (encOp := encExtOp)
    mismatchConstTrue hnW (fun _ => hout)
  have hfNot := Circuit.computableInPolyTime_formulaCode (encOp := encExtOp)
    (wires := fun p : In => ![p.1.2 + p.2.2, p.2.1.2.getD 0 0]) mismatchNot hnW fun i => by
      fin_cases i <;> [exact hout; exact hw0]
  have hfAnd := Circuit.computableInPolyTime_formulaCode (encOp := encExtOp)
    (wires := fun p : In => ![p.1.2 + p.2.2, p.2.1.2.getD 0 0, p.2.1.2.getD 1 0])
    mismatchAnd hnW fun i => by fin_cases i <;> [exact hout; exact hw0; exact hw1]
  have hfOr := Circuit.computableInPolyTime_formulaCode (encOp := encExtOp)
    (wires := fun p : In => ![p.1.2 + p.2.2, p.2.1.2.getD 0 0, p.2.1.2.getD 1 0])
    mismatchOr hnW fun i => by fin_cases i <;> [exact hout; exact hw0; exact hw1]
  have isOp (target : Boolean.Op) :
      ComputableInPolyTime (fun p : In => decide (p.2.1.1 = target)) encIn encBool :=
    (ComputableInPolyTime.of_finite (encIn := Boolean.encOp) (encOut := encBool) fun op =>
      decide (op = target)).comp hop
  exact ((isOp (.const false)).ite hfFalse
    ((isOp (.const true)).ite hfTrue
      ((isOp .not).ite hfNot
        ((isOp .and).ite hfAnd hfOr)))).of_enc_eq fun p => congrArg _ <| by
    dsimp only [gateMismatchCode]
    cases p.2.1.1 with
    | const b => cases b <;> rfl
    | not | and | or => rfl

private def allWiresExt {q s : ℕ} (E : Circuit extSignature q s) :
    Circuit extSignature q (q + s) :=
  (Circuit.wiring extSignature id).append E

/-- **Constant-depth De Morgan gate-consistency verifier**: given a De Morgan circuit `Q` on `q`
inputs and a candidate wire-evaluator circuit `E` over `Unbounded.extSignature` with `Q.size`
outputs, outputs `true` on input `x` iff at least one gate of `Q` is evaluated inconsistently by
`E` on `x`. -/
def verifyDeMorganExt {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (E : Circuit extSignature q Q.size) : Circuit extSignature q 1 :=
  ((Circuit.oneGate (σ := extSignature) (.ac (.or Q.size)) id).comp
    (Circuit.pi (gateMismatch Q))).comp (allWiresExt E)

/-- `verifyDeMorganExt Q E` has depth at most `E.depth + 4`. -/
theorem depth_verifyDeMorganExt_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (E : Circuit extSignature q Q.size) :
    (verifyDeMorganExt Q E).depth ≤ E.depth + 4 := by
  have := depth_gateMismatch_le Q
  circuit_bound [verifyDeMorganExt, allWiresExt]

/-- `verifyDeMorganExt Q E` has at most `E.size + 8 * Q.size + 1` gates. -/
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

/-- `verifyDeMorganExt Q E` has total incoming wire count at most `E.totalFanIn + 17 * Q.size`. -/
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

/-- `verifyDeMorganExt Q E` outputs `false` on input `x` if and only if `E` agrees with the exact
gate trace `Q.program.eval Boolean.interpretation x` on `x` (for any extra-gate interpretation
`g`). -/
theorem eval_verifyDeMorganExt_eq_false_iff (g : ∀ k, BooleanFunction k) {q m_out : ℕ}
    (Q : Circuit Boolean.signature q m_out) (E : Circuit extSignature q Q.size)
    (x : BitString q) :
    (verifyDeMorganExt Q E).eval (extInterpretation g) x 0 = false ↔
      E.eval (extInterpretation g) x = Q.program.eval Boolean.interpretation x := by
  set I := extInterpretation g
  have hval : (verifyDeMorganExt Q E).eval I x 0 =
      decide (∃ k : Fin Q.size,
        (E.eval I x k != Boolean.interpretation (Q.program.lines k).op
          fun a => Wire.elim x (E.eval I x) ((Q.program.lines k).wires a)) = true) := by
    simp only [I, verifyDeMorganExt, allWiresExt, Circuit.eval_comp, Circuit.eval_oneGate,
      Circuit.eval_pi, Circuit.eval_append, Circuit.eval_wiring, Function.comp_id, id_eq,
      extInterpretation_ac, interpretation_or, eval_gateMismatch]
  rw [hval, decide_eq_false_iff_not, not_exists]
  simp only [bne_iff_ne, ne_eq, not_not]
  constructor
  · intro hall
    have htr := Q.program.eq_trace_of_forall_gate (I := Boolean.interpretation)
      (v := Wire.elim x (E.eval I x)) (x := x) (fun _ => rfl) hall
    funext k
    exact congrFun htr (.gate k)
  · intro heq k
    rw [heq]
    exact Q.program.trace_gate Boolean.interpretation x k

/-- Raw circuit code builder matching `(verifyDeMorganExt Q E).code`. -/
def verifyDeMorganExtCode (q : ℕ) (qGates : List (Boolean.Op × List ℕ))
    (eCode : List (ExtOp × List ℕ) × List ℕ) : List (ExtOp × List ℕ) × List ℕ :=
  let s := qGates.length
  let nW := q + s
  let checks := qGates.zipIdx.map fun gk => gateMismatchCode nW q gk.2 gk.1
  let piCode := Circuit.appendCodes nW checks
  let orCode : List (ExtOp × List ℕ) × List ℕ := ([(.ac (.or s), List.range s)], [s])
  let allW := Circuit.appendCode q ([], List.range q) eCode
  Circuit.compCode q (Circuit.compCode nW orCode piCode) allW

/-- `(verifyDeMorganExt Q E).code` equals `verifyDeMorganExtCode q Q.code.1 E.code`. -/
theorem code_verifyDeMorganExt {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (E : Circuit extSignature q Q.size) :
    (verifyDeMorganExt Q E).code = verifyDeMorganExtCode q Q.code.1 E.code := by
  have horS : (Circuit.oneGate (σ := extSignature) (.ac (.or Q.size)) id).code =
      ([(.ac (.or Q.size), List.range Q.size)], [Q.size]) := by
    rw [Circuit.code_oneGate]
    congr 1
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    exact List.ext_getElem (by simp) fun i _ _ => by simp
  unfold verifyDeMorganExt allWiresExt verifyDeMorganExtCode
  dsimp only
  rw [Circuit.code_comp, Circuit.code_comp, Circuit.code_pi, Circuit.code_append,
    Circuit.code_wiring_id, horS, Circuit.length_code_fst, map_zipIdx_gateMismatchCode]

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
  have hrangeS : ComputableInPolyTime (fun p : In => List.range p.2.1.length)
      encIn (encList encNat) :=
    ComputableInPolyTime.range_binary.comp hsU
  have horOp : ComputableInPolyTime (fun p : In => ExtOp.ac (.or p.2.1.length))
      encIn encExtOp :=
    computableInPolyTime_extOr.comp hsU
  have horCode : ComputableInPolyTime
      (fun p : In => ([(ExtOp.ac (.or p.2.1.length), List.range p.2.1.length)], [p.2.1.length]))
      encIn encE := by
    polytime
  have hrangeQList : ComputableInPolyTime (fun p : In => List.range p.1) encIn (encList encNat) :=
    ComputableInPolyTime.range_binary.comp hqU
  have hrangeQ : ComputableInPolyTime
      (fun p : In => (([] : List (ExtOp × List ℕ)), List.range p.1)) encIn encE := by
    polytime
  have hallW := Circuit.computableInPolyTime_appendCode hqB hrangeQ hE
  exact Circuit.computableInPolyTime_compCode hqB
    (Circuit.computableInPolyTime_compCode hnWB horCode hpi) hallW

end Cslib.Circuits.Boolean.Unbounded
