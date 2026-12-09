/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate
-- AdmissionTier: FOUNDATIONAL_PRELIMINARY
-- AI-agent assisted formalization, NOT human peer review.

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Constant-depth De Morgan gate-mismatch formulas and polynomial-time code builder

This module provides the shared constant-depth (`≤ 3`) `AC⁰` formula gadgets over
`Unbounded.extSignature` and the native `MultiTapeTM` polynomial-time raw circuit code compiler
used across Williams's Lemma 3.1 De Morgan gate-consistency verifiers ([Williams2014], Section 3,
Lemma 3.1) for `ACC⁰`, `ACC⁰ ∘ THR`, and `TC⁰`.

For each gate `k` of a De Morgan circuit `Q : Circuit Boolean.signature q m_out`,
`gateMismatch Q k` is a depth-`≤ 3`, size-`≤ 8`, wire-count-`≤ 16` single-output circuit over
`Unbounded.extSignature` on the `q + Q.size` combined input-and-gate wires that evaluates to
`true` under `Unbounded.extInterpretation g` (for any extra gate family `g`) if and only if the
candidate gate-wire value `e k` disagrees with `Q`'s gate equation at line `k`.

## Main definitions

* `Cslib.Circuits.Boolean.Unbounded.fNot`,
  `Cslib.Circuits.Boolean.Unbounded.fAnd2`,
  `Cslib.Circuits.Boolean.Unbounded.fAnd3`,
  `Cslib.Circuits.Boolean.Unbounded.fOr2`,
  `Cslib.Circuits.Boolean.Unbounded.fOr3`: small-arity `AC⁰` formula combinators over
  `Unbounded.extSignature`.
* `Cslib.Circuits.Boolean.Unbounded.mismatchConstFalse`,
  `Cslib.Circuits.Boolean.Unbounded.mismatchConstTrue`,
  `Cslib.Circuits.Boolean.Unbounded.mismatchNot`,
  `Cslib.Circuits.Boolean.Unbounded.mismatchAnd`,
  `Cslib.Circuits.Boolean.Unbounded.mismatchOr`: depth-`≤ 3` gate-equation mismatch formulas for
  each `Boolean.Op` constructor.
* `Cslib.Circuits.Boolean.Unbounded.gateMismatch`: single-gate De Morgan mismatch circuit on
  `q + Q.size` wires.
* `Cslib.Circuits.Boolean.Unbounded.gateMismatchCode`: raw circuit code builder matching
  `(gateMismatch Q k).code`.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.finAppend_equivFin`: indexing `Fin.append x e` by
  `Wire.equivFin q s w` agrees with `Wire.elim x e w`.
* `Cslib.Circuits.Boolean.Unbounded.depth_gateMismatch_le`,
  `Cslib.Circuits.Boolean.Unbounded.size_gateMismatch_le`,
  `Cslib.Circuits.Boolean.Unbounded.cost_program_gateMismatch_le`,
  `Cslib.Circuits.Boolean.Unbounded.eval_gateMismatch`: depth (`≤ 3`), gate-count (`≤ 8`),
  wire-count (`≤ 16`), and basis-parametric semantic characterization of `gateMismatch`.
* `Cslib.Circuits.Boolean.Unbounded.code_gateMismatch`,
  `Cslib.Circuits.Boolean.Unbounded.map_zipIdx_gateMismatchCode`,
  `Cslib.Circuits.Boolean.Unbounded.computableInPolyTime_gateMismatchCode`: exact raw-code
  correspondence and native `MultiTapeTM` polynomial-time compilation of `gateMismatchCode`.

## References

* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*, Lemma 3.1][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Turing.MultiTapeTM Cslib.Circuits

/-- Unary negation formula over `Unbounded.extSignature`. -/
def fNot {k : ℕ} (a : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac .not) fun _ => a

/-- Binary conjunction formula over `Unbounded.extSignature`. -/
def fAnd2 {k : ℕ} (a b : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac (.and 2)) ![a, b]

/-- Ternary conjunction formula over `Unbounded.extSignature`. -/
def fAnd3 {k : ℕ} (a b c : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac (.and 3)) ![a, b, c]

/-- Binary disjunction formula over `Unbounded.extSignature`. -/
def fOr2 {k : ℕ} (a b : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac (.or 2)) ![a, b]

/-- Ternary disjunction formula over `Unbounded.extSignature`. -/
def fOr3 {k : ℕ} (a b c : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac (.or 3)) ![a, b, c]

/-- Mismatch formula for `.const false`: outputs `v 0 != false`. -/
def mismatchConstFalse : Formula extSignature 1 :=
  .input 0

/-- Mismatch formula for `.const true`: outputs `v 0 != true`. -/
def mismatchConstTrue : Formula extSignature 1 :=
  fNot (.input 0)

/-- Depth-`≤ 3` mismatch formula for `.not`: outputs `v 0 != !v 1`. -/
def mismatchNot : Formula extSignature 2 :=
  fOr2 (fAnd2 (.input 0) (.input 1)) (fAnd2 (fNot (.input 0)) (fNot (.input 1)))

/-- Depth-`≤ 3` mismatch formula for `.and`: outputs `v 0 != (v 1 && v 2)`. -/
def mismatchAnd : Formula extSignature 3 :=
  fOr3 (fAnd2 (.input 0) (fNot (.input 1)))
    (fAnd2 (.input 0) (fNot (.input 2)))
    (fAnd3 (fNot (.input 0)) (.input 1) (.input 2))

/-- Depth-`≤ 3` mismatch formula for `.or`: outputs `v 0 != (v 1 || v 2)`. -/
def mismatchOr : Formula extSignature 3 :=
  fOr3 (fAnd2 (fNot (.input 0)) (.input 1))
    (fAnd2 (fNot (.input 0)) (.input 2))
    (fAnd3 (.input 0) (fNot (.input 1)) (fNot (.input 2)))

/-- `fNot` negates its subformula under `extInterpretation g` for every extra gate family `g`. -/
@[simp] theorem eval_fNot (g : ∀ m, BooleanFunction m) {k : ℕ}
    (a : Formula extSignature k) (v : BitString k) :
    (fNot a).eval (extInterpretation g) v = !(a.eval (extInterpretation g) v) := by
  simp only [fNot, Formula.eval_gate, extInterpretation_ac, interpretation_not]

/-- `fAnd2` computes binary conjunction under `extInterpretation g`. -/
@[simp] theorem eval_fAnd2 (g : ∀ m, BooleanFunction m) {k : ℕ}
    (a b : Formula extSignature k) (v : BitString k) :
    (fAnd2 a b).eval (extInterpretation g) v =
      (a.eval (extInterpretation g) v && b.eval (extInterpretation g) v) := by
  simp only [fAnd2, Formula.eval_gate, extInterpretation_ac, interpretation_and,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases a.eval (extInterpretation g) v <;> cases b.eval (extInterpretation g) v <;> rfl

/-- `fAnd3` computes ternary conjunction under `extInterpretation g`. -/
@[simp] theorem eval_fAnd3 (g : ∀ m, BooleanFunction m) {k : ℕ}
    (a b c : Formula extSignature k) (v : BitString k) :
    (fAnd3 a b c).eval (extInterpretation g) v =
      (a.eval (extInterpretation g) v &&
        b.eval (extInterpretation g) v &&
        c.eval (extInterpretation g) v) := by
  simp only [fAnd3, Formula.eval_gate, extInterpretation_ac, interpretation_and,
    Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Matrix.cons_val_zero]
  change decide (a.eval (extInterpretation g) v = true ∧
      b.eval (extInterpretation g) v = true ∧
      c.eval (extInterpretation g) v = true) = _
  cases a.eval (extInterpretation g) v <;>
    cases b.eval (extInterpretation g) v <;>
    cases c.eval (extInterpretation g) v <;> rfl

/-- `fOr2` computes binary disjunction under `extInterpretation g`. -/
@[simp] theorem eval_fOr2 (g : ∀ m, BooleanFunction m) {k : ℕ}
    (a b : Formula extSignature k) (v : BitString k) :
    (fOr2 a b).eval (extInterpretation g) v =
      (a.eval (extInterpretation g) v || b.eval (extInterpretation g) v) := by
  simp only [fOr2, Formula.eval_gate, extInterpretation_ac, interpretation_or,
    Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases a.eval (extInterpretation g) v <;> cases b.eval (extInterpretation g) v <;> rfl

/-- `fOr3` computes ternary disjunction under `extInterpretation g`. -/
@[simp] theorem eval_fOr3 (g : ∀ m, BooleanFunction m) {k : ℕ}
    (a b c : Formula extSignature k) (v : BitString k) :
    (fOr3 a b c).eval (extInterpretation g) v =
      (a.eval (extInterpretation g) v ||
        b.eval (extInterpretation g) v ||
        c.eval (extInterpretation g) v) := by
  simp only [fOr3, Formula.eval_gate, extInterpretation_ac, interpretation_or,
    Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Matrix.cons_val_zero]
  change decide (a.eval (extInterpretation g) v = true ∨
      b.eval (extInterpretation g) v = true ∨
      c.eval (extInterpretation g) v = true) = _
  cases a.eval (extInterpretation g) v <;>
    cases b.eval (extInterpretation g) v <;>
    cases c.eval (extInterpretation g) v <;> rfl

/-- `mismatchConstFalse` evaluates to `v 0 != false`. -/
@[simp] theorem eval_mismatchConstFalse (g : ∀ m, BooleanFunction m) (v : BitString 1) :
    mismatchConstFalse.eval (extInterpretation g) v = (v 0 != false) := by
  simp only [mismatchConstFalse, Formula.eval_input]
  cases v 0 <;> rfl

/-- `mismatchConstTrue` evaluates to `v 0 != true`. -/
@[simp] theorem eval_mismatchConstTrue (g : ∀ m, BooleanFunction m) (v : BitString 1) :
    mismatchConstTrue.eval (extInterpretation g) v = (v 0 != true) := by
  simp only [mismatchConstTrue, eval_fNot, Formula.eval_input]
  cases v 0 <;> rfl

/-- `mismatchNot` evaluates to `v 0 != !v 1`. -/
@[simp] theorem eval_mismatchNot (g : ∀ m, BooleanFunction m) (v : BitString 2) :
    mismatchNot.eval (extInterpretation g) v = (v 0 != !v 1) := by
  simp only [mismatchNot, eval_fOr2, eval_fAnd2, eval_fNot, Formula.eval_input]
  cases v 0 <;> cases v 1 <;> rfl

/-- `mismatchAnd` evaluates to `v 0 != (v 1 && v 2)`. -/
@[simp] theorem eval_mismatchAnd (g : ∀ m, BooleanFunction m) (v : BitString 3) :
    mismatchAnd.eval (extInterpretation g) v = (v 0 != (v 1 && v 2)) := by
  simp only [mismatchAnd, eval_fOr3, eval_fAnd3, eval_fAnd2, eval_fNot, Formula.eval_input]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl

/-- `mismatchOr` evaluates to `v 0 != (v 1 || v 2)`. -/
@[simp] theorem eval_mismatchOr (g : ∀ m, BooleanFunction m) (v : BitString 3) :
    mismatchOr.eval (extInterpretation g) v = (v 0 != (v 1 || v 2)) := by
  simp only [mismatchOr, eval_fOr3, eval_fAnd3, eval_fAnd2, eval_fNot, Formula.eval_input]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl

/-- Indexing `Fin.append x e` by `Wire.equivFin q s w` recovers `Wire.elim x e w`. -/
theorem finAppend_equivFin {q s : ℕ} (x : BitString q) (e : Fin s → Bool) (w : Wire q s) :
    Fin.append x e (Wire.equivFin q s w) = Wire.elim x e w := by
  cases w with
  | input i => simp only [Wire.equivFin_input, Fin.append_left, Wire.elim_input]
  | gate k => simp only [Wire.equivFin_gate, Fin.append_right, Wire.elim_gate]

/-- Constant-depth (`≤ 3`) mismatch circuit on `q + Q.size` wires checking whether gate `k` of a
De Morgan circuit `Q` violates its gate equation. -/
def gateMismatch {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out) (k : Fin Q.size) :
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
    (F : Formula σ n) (hd : F.depth ≤ d) : (F.rename f).toCircuit.depth ≤ d :=
  (Formula.depth_toCircuit_le _).trans
    ((Formula.depth_bind_le (c := 0) (fun _ => le_rfl) F).trans hd)

/-- Every single-gate mismatch circuit `gateMismatch Q k` has depth at most `3`. -/
theorem depth_gateMismatch_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) : (gateMismatch Q k).depth ≤ 3 := by
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b => cases b <;> exact depth_rename_toCircuit_le _ _ (by decide)
  | not => exact depth_rename_toCircuit_le _ _ (by decide)
  | and => exact depth_rename_toCircuit_le _ _ (by decide)
  | or => exact depth_rename_toCircuit_le _ _ (by decide)

/-- Every single-gate mismatch circuit `gateMismatch Q k` has at most `8` gates. -/
theorem size_gateMismatch_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) : (gateMismatch Q k).size ≤ 8 := by
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b =>
    cases b <;> (rw [Formula.size_toCircuit, ← Formula.cost_one, Formula.cost_rename]; decide)
  | not => rw [Formula.size_toCircuit, ← Formula.cost_one, Formula.cost_rename]; decide
  | and => rw [Formula.size_toCircuit, ← Formula.cost_one, Formula.cost_rename]; decide
  | or => rw [Formula.size_toCircuit, ← Formula.cost_one, Formula.cost_rename]; decide

/-- Every single-gate mismatch circuit `gateMismatch Q k` has total wire fan-in at most `16`. -/
theorem cost_program_gateMismatch_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) : (gateMismatch Q k).program.cost extSignature.Arity ≤ 16 := by
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b =>
    cases b <;> (rw [Formula.cost_toCircuit, Formula.cost_rename]; decide)
  | not => rw [Formula.cost_toCircuit, Formula.cost_rename]; decide
  | and => rw [Formula.cost_toCircuit, Formula.cost_rename]; decide
  | or => rw [Formula.cost_toCircuit, Formula.cost_rename]; decide

/-- Under `extInterpretation g` (for any extra gate family `g`), `gateMismatch Q k` evaluates to
`true` on `Fin.append x e` iff `e k` disagrees with `Q`'s gate equation at line `k`. -/
theorem eval_gateMismatch (g : ∀ m, BooleanFunction m) {q m_out : ℕ}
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

/-- Raw circuit code builder over `Unbounded.ExtOp` matching `(gateMismatch Q k).code` for total
wire count `nW`, input count `q`, gate index `k`, and raw De Morgan gate `g`. -/
def gateMismatchCode (nW q k : ℕ) (g : Boolean.Op × List ℕ) :
    List (ExtOp × List ℕ) × List ℕ :=
  match g.1 with
  | .const false => Circuit.formulaCode nW mismatchConstFalse fun _ => q + k
  | .const true => Circuit.formulaCode nW mismatchConstTrue fun _ => q + k
  | .not => Circuit.formulaCode nW mismatchNot ![q + k, g.2.getD 0 0]
  | .and => Circuit.formulaCode nW mismatchAnd ![q + k, g.2.getD 0 0, g.2.getD 1 0]
  | .or => Circuit.formulaCode nW mismatchOr ![q + k, g.2.getD 0 0, g.2.getD 1 0]

/-- `(gateMismatch Q k).code` equals `gateMismatchCode` applied to `(Q.program.lines k).code`. -/
theorem code_gateMismatch {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) :
    (gateMismatch Q k).code =
      gateMismatchCode (q + Q.size) q k.val (Q.program.lines k).code := by
  unfold gateMismatch gateMismatchCode
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b =>
    cases b <;> (rw [← Circuit.formulaCode_eq_code]; rfl)
  | not =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1; funext i
    match i with
    | 0 => rfl
    | 1 => simp only [Line.code, List.ofFn_succ, List.getD_cons_zero, Wire.toNat]; rfl
  | and =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1; funext i
    match i with
    | 0 => rfl
    | 1 => simp only [Line.code, List.ofFn_succ, List.getD_cons_zero, Wire.toNat]; rfl
    | 2 =>
      simp only [Line.code, List.ofFn_succ, List.getD_cons_succ, List.getD_cons_zero, Wire.toNat]
      rfl
  | or =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1; funext i
    match i with
    | 0 => rfl
    | 1 => simp only [Line.code, List.ofFn_succ, List.getD_cons_zero, Wire.toNat]; rfl
    | 2 =>
      simp only [Line.code, List.ofFn_succ, List.getD_cons_succ, List.getD_cons_zero, Wire.toNat]
      rfl

/-- Mapping `gateMismatchCode` across `Q.code.1.zipIdx` produces the list of codes of all
single-gate mismatch circuits `gateMismatch Q k`. -/
theorem map_zipIdx_gateMismatchCode {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out) :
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

/-- Compiling `(nW, q, g, k)` to `gateMismatchCode nW q k g` is computable in polynomial time on a
multi-tape Turing machine. -/
theorem computableInPolyTime_gateMismatchCode :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ((Boolean.Op × List ℕ) × ℕ) =>
        gateMismatchCode p.1.1 p.1.2 p.2.2 p.2.1)
      (encProd (encProd encNat encNat) (encProd Boolean.encGate encUnary))
      (Circuit.encCode encExtOp) := by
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
  have hfFalse := Circuit.computableInPolyTime_formulaCode (encOp := encExtOp)
    mismatchConstFalse hnW (fun _ => hout)
  have hfTrue := Circuit.computableInPolyTime_formulaCode (encOp := encExtOp)
    mismatchConstTrue hnW (fun _ => hout)
  have hfNot := Circuit.computableInPolyTime_formulaCode (encOp := encExtOp)
    (wires := fun p : In => ![p.1.2 + p.2.2, p.2.1.2.getD 0 0]) mismatchNot hnW fun i => by
      fin_cases i
      · exact hout
      · exact hw0
  have hfAnd := Circuit.computableInPolyTime_formulaCode (encOp := encExtOp)
    (wires := fun p : In => ![p.1.2 + p.2.2, p.2.1.2.getD 0 0, p.2.1.2.getD 1 0])
    mismatchAnd hnW fun i => by
      fin_cases i
      · exact hout
      · exact hw0
      · exact hw1
  have hfOr := Circuit.computableInPolyTime_formulaCode (encOp := encExtOp)
    (wires := fun p : In => ![p.1.2 + p.2.2, p.2.1.2.getD 0 0, p.2.1.2.getD 1 0])
    mismatchOr hnW fun i => by
      fin_cases i
      · exact hout
      · exact hw0
      · exact hw1
  have isOp (target : Boolean.Op) :
      ComputableInPolyTime (fun p : In => decide (p.2.1.1 = target)) encIn encBool :=
    (of_finite (encIn := Boolean.encOp) (encOut := encBool) fun op =>
      decide (op = target)).comp hop
  exact ((isOp (.const false)).ite hfFalse
    ((isOp (.const true)).ite hfTrue
      ((isOp .not).ite hfNot
        ((isOp .and).ite hfAnd hfOr)))).of_enc_eq fun p => congrArg _ <| by
    dsimp only [gateMismatchCode]
    cases p.2.1.1 with
    | const b => cases b <;> rfl
    | not => rfl
    | and => rfl
    | or => rfl

end Cslib.Circuits.Boolean.Unbounded
