/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
public import CslibFrontier.Computability.Circuit.Boolean.ACC0Thr.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Decoding
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Substitution
public import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Decoding
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier.Encoding
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.Compile
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.Padding.NondeterministicPolynomial
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.ClauseBits
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Reduction
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialPadding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Whole-query Lemma 3.1 verifier and exact-SAT-to-`NEXP ⊄ ACC⁰ ∘ THR` bridge

This module implements the single-bottom-threshold-layer witness-verification pipeline and
algorithm-to-lower-bound transfer for `ACC⁰ ∘ THR` [Williams2014Thr] (STOC 2014 / Theory of
Computing 2018), keeping strictly one bottom layer of linear threshold gates throughout:

1. **Whole-query Lemma 3.1 verifier (`AccThrCircuit.verifyQuery`)**:
   given any De Morgan query circuit `Q : Circuit Boolean.signature q 1` and a candidate
   `AccThrCircuit q Q.size` wire-evaluator `E`, checks every gate equation of `Q` and `Q`'s output
   bit in parallel above `E.top`, preserving `thr = E.thr` (`thr_verifyQuery`), adding at most `5`
   to top-circuit depth (`depth_verifyQuery_le`), and being unsatisfiable iff `E` evaluates all
   gate wires of `Q` and `Q` outputs `false` everywhere (`not_exists_eval_verifyQuery_iff`).
2. **Depth-guarded certificate compiler (`AccThrCircuit.queryCertificate`)**:
   given a De Morgan succinct 3-CNF decoder `D : Circuit Boolean.signature q (3 * (r + 1))`,
   decodes a framed certificate `w` into `(W, E)` where `W : Circuit Boolean.signature r 1` is a
   candidate De Morgan witness and `E : AccThrCircuit q (badClause D W).size` is a single-layer
   wire evaluator for the whole bad-clause query `Q = badClause D W`, verifies
   `(verifyQuery Q E).top.depth ≤ d_tot`, and falls back to the always-satisfiable dummy
   `constTrueAccThr q` on malformed or over-depth inputs, with a native `MultiTapeTM`
   `ComputableInPolyTime` certificate (`computableInPolyTime_queryCertificate`).
3. **Subexponential-savings `NTIME` simulation & padding transfer**:
   - `mem_NTIME_of_accThrSAT_verifier`: converts any bare `MultiTapeTM` `ComputableInO`
     `2^{n - c₀ n^δ}` exact `AccThrCircuit`-SAT decider into an `NTIME(⌊2^{n - (c₀/2) n^δ}⌋₊)`
     simulation for languages decided by polynomial-time `AccThrCircuit` UNSAT verifiers.
   - `NEXP_subset_ACC0Thr_of_NTIME_two_pow_nthRoot_subset_ACC0Thr`: unconditional polynomial
     padding preserving the single real-weight bottom threshold layer.
4. **Exact-SAT-to-`NEXP ⊄ ACC⁰ ∘ THR` transfer theorems**:
   - `exists_hard_deMorgan_witness_of_P_subset_ACC0Thr_of_accThrSAT`
   - `exists_mem_NEXP_notMem_ACC0Thr_of_accThrSAT`
   - `exists_mem_NTIME_two_pow_nthRoot_notMem_ACC0Thr_of_accThrSAT`
   - `exists_mem_NE_notMem_ACC0Thr_of_accThrSAT`

## Scope note

This module proves the verifier, certificate compiler, padding transfer, and exact-SAT-to-lower-
bound reduction unconditionally. It does not construct the deterministic `2^{n - c₀ n^δ}`
`AccThrCircuit` SAT algorithm (which consumes rectangular matrix multiplication in a separate
slice), so the `NEXP ⊄ ACC⁰ ∘ THR` theorems here are explicitly conditional on a bare
`ComputableInO` `AccThrCircuit`-SAT decider (`…_of_accThrSAT`).

## Main definitions

* `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.verifyQuery`: whole-query single-bottom-`THR`-layer
  Lemma 3.1 verifier (`thr = E.thr`).
* `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.encThrTopCode`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.wireEvaluatorEncBound`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.constTrueAccThr`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.decodeQueryPair`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.queryCertificate`: certificate encoding and
  depth-guarded certificate compiler.

## Main results

* `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.thr_verifyQuery`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.depth_verifyQuery_le`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.not_exists_eval_verifyQuery_iff`: single-layer,
  depth, and exact UNSAT characterization of `verifyQuery`.
* `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.depth_queryCertificate_le`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.exists_cert_not_exists_eval_queryCertificate_iff`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.computableInPolyTime_queryCertificate`: depth cap,
  exact witness equivalence, and native `MultiTapeTM` polynomial-time compilation.
* `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.exists_cert_not_exists_eval_padQueryCertificate_iff`
  (padded-input witness equivalence for `queryCertificate`).
* `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.mem_NTIME_of_accThrSAT_verifier`: `NTIME`
  simulation from any bare `ComputableInO` `AccThrCircuit`-SAT decider.
* `Cslib.Circuits.Boolean.NEXP_subset_ACC0Thr_of_NTIME_two_pow_nthRoot_subset_ACC0Thr`:
  unconditional polynomial padding for `ACC⁰ ∘ THR`.
* `Cslib.Circuits.Boolean.exists_hard_deMorgan_witness_of_evalAccThr_family_of_accThrSAT`,
  `Cslib.Circuits.Boolean.exists_hard_deMorgan_witness_of_P_subset_ACC0Thr_of_accThrSAT`,
  `Cslib.Circuits.Boolean.exists_mem_NEXP_notMem_ACC0Thr_of_accThrSAT`,
  `Cslib.Circuits.Boolean.exists_mem_NTIME_two_pow_nthRoot_notMem_ACC0Thr_of_accThrSAT`,
  `Cslib.Circuits.Boolean.exists_mem_NE_notMem_ACC0Thr_of_accThrSAT`:
  exact-SAT-to-`NEXP ⊄ ACC⁰ ∘ THR` transfer theorems.

## References

* [R. R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold Gates*]
  [Williams2014Thr]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*, Lemma 3.1, Theorem 1.2, Corollary 1.1]
  [Williams2014]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In Search of an Easy Witness*]
  [ImpagliazzoKabanetsWigderson2002]
* [S. Žák, *A Turing Machine Time Hierarchy*][Zak1983]
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Cslib.Circuits Cslib.Complexity Filter

namespace ACC0Thr

namespace AccThrCircuit

/-! ### 1. Whole-query single-bottom-`THR`-layer Lemma 3.1 verifier -/

section VerifyQuery

private def fNot {k : ℕ} (a : Formula Unbounded.extSignature k) :
    Formula Unbounded.extSignature k :=
  .gate (.ac .not) fun _ => a

private def fAnd2 {k : ℕ} (a b : Formula Unbounded.extSignature k) :
    Formula Unbounded.extSignature k :=
  .gate (.ac (.and 2)) ![a, b]

private def fAnd3 {k : ℕ} (a b c : Formula Unbounded.extSignature k) :
    Formula Unbounded.extSignature k :=
  .gate (.ac (.and 3)) ![a, b, c]

private def fOr2 {k : ℕ} (a b : Formula Unbounded.extSignature k) :
    Formula Unbounded.extSignature k :=
  .gate (.ac (.or 2)) ![a, b]

private def fOr3 {k : ℕ} (a b c : Formula Unbounded.extSignature k) :
    Formula Unbounded.extSignature k :=
  .gate (.ac (.or 3)) ![a, b, c]

private def mismatchConstFalse : Formula Unbounded.extSignature 1 :=
  .input 0

private def mismatchConstTrue : Formula Unbounded.extSignature 1 :=
  fNot (.input 0)

private def mismatchNot : Formula Unbounded.extSignature 2 :=
  fOr2 (fAnd2 (.input 0) (.input 1)) (fAnd2 (fNot (.input 0)) (fNot (.input 1)))

private def mismatchAnd : Formula Unbounded.extSignature 3 :=
  fOr3 (fAnd2 (.input 0) (fNot (.input 1)))
    (fAnd2 (.input 0) (fNot (.input 2)))
    (fAnd3 (fNot (.input 0)) (.input 1) (.input 2))

private def mismatchOr : Formula Unbounded.extSignature 3 :=
  fOr3 (fAnd2 (fNot (.input 0)) (.input 1))
    (fAnd2 (fNot (.input 0)) (.input 2))
    (fAnd3 (.input 0) (fNot (.input 1)) (fNot (.input 2)))

private theorem eval_fNot (g : ∀ m, BooleanFunction m) {k : ℕ}
    (a : Formula Unbounded.extSignature k) (v : BitString k) :
    (fNot a).eval (Unbounded.extInterpretation g) v =
      !(a.eval (Unbounded.extInterpretation g) v) := by
  simp only [fNot, Formula.eval_gate, Unbounded.extInterpretation_ac, Unbounded.interpretation_not]

private theorem eval_fAnd2 (g : ∀ m, BooleanFunction m) {k : ℕ}
    (a b : Formula Unbounded.extSignature k) (v : BitString k) :
    (fAnd2 a b).eval (Unbounded.extInterpretation g) v =
      (a.eval (Unbounded.extInterpretation g) v && b.eval (Unbounded.extInterpretation g) v) := by
  simp only [fAnd2, Formula.eval_gate, Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases a.eval (Unbounded.extInterpretation g) v <;>
    cases b.eval (Unbounded.extInterpretation g) v <;> rfl

private theorem eval_fAnd3 (g : ∀ m, BooleanFunction m) {k : ℕ}
    (a b c : Formula Unbounded.extSignature k) (v : BitString k) :
    (fAnd3 a b c).eval (Unbounded.extInterpretation g) v =
      (a.eval (Unbounded.extInterpretation g) v &&
        b.eval (Unbounded.extInterpretation g) v &&
        c.eval (Unbounded.extInterpretation g) v) := by
  simp only [fAnd3, Formula.eval_gate, Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
    Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Matrix.cons_val_zero]
  change decide (a.eval (Unbounded.extInterpretation g) v = true ∧
      b.eval (Unbounded.extInterpretation g) v = true ∧
      c.eval (Unbounded.extInterpretation g) v = true) = _
  cases a.eval (Unbounded.extInterpretation g) v <;>
    cases b.eval (Unbounded.extInterpretation g) v <;>
    cases c.eval (Unbounded.extInterpretation g) v <;> rfl

private theorem eval_fOr2 (g : ∀ m, BooleanFunction m) {k : ℕ}
    (a b : Formula Unbounded.extSignature k) (v : BitString k) :
    (fOr2 a b).eval (Unbounded.extInterpretation g) v =
      (a.eval (Unbounded.extInterpretation g) v || b.eval (Unbounded.extInterpretation g) v) := by
  simp only [fOr2, Formula.eval_gate, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
    Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases a.eval (Unbounded.extInterpretation g) v <;>
    cases b.eval (Unbounded.extInterpretation g) v <;> rfl

private theorem eval_fOr3 (g : ∀ m, BooleanFunction m) {k : ℕ}
    (a b c : Formula Unbounded.extSignature k) (v : BitString k) :
    (fOr3 a b c).eval (Unbounded.extInterpretation g) v =
      (a.eval (Unbounded.extInterpretation g) v ||
        b.eval (Unbounded.extInterpretation g) v ||
        c.eval (Unbounded.extInterpretation g) v) := by
  simp only [fOr3, Formula.eval_gate, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
    Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Matrix.cons_val_zero]
  change decide (a.eval (Unbounded.extInterpretation g) v = true ∨
      b.eval (Unbounded.extInterpretation g) v = true ∨
      c.eval (Unbounded.extInterpretation g) v = true) = _
  cases a.eval (Unbounded.extInterpretation g) v <;>
    cases b.eval (Unbounded.extInterpretation g) v <;>
    cases c.eval (Unbounded.extInterpretation g) v <;> rfl

private theorem eval_mismatchConstFalse (g : ∀ m, BooleanFunction m) (v : BitString 1) :
    mismatchConstFalse.eval (Unbounded.extInterpretation g) v = (v 0 != false) := by
  simp only [mismatchConstFalse, Formula.eval_input]
  cases v 0 <;> rfl

private theorem eval_mismatchConstTrue (g : ∀ m, BooleanFunction m) (v : BitString 1) :
    mismatchConstTrue.eval (Unbounded.extInterpretation g) v = (v 0 != true) := by
  simp only [mismatchConstTrue, eval_fNot, Formula.eval_input]
  cases v 0 <;> rfl

private theorem eval_mismatchNot (g : ∀ m, BooleanFunction m) (v : BitString 2) :
    mismatchNot.eval (Unbounded.extInterpretation g) v = (v 0 != !v 1) := by
  simp only [mismatchNot, eval_fOr2, eval_fAnd2, eval_fNot, Formula.eval_input]
  cases v 0 <;> cases v 1 <;> rfl

private theorem eval_mismatchAnd (g : ∀ m, BooleanFunction m) (v : BitString 3) :
    mismatchAnd.eval (Unbounded.extInterpretation g) v = (v 0 != (v 1 && v 2)) := by
  simp only [mismatchAnd, eval_fOr3, eval_fAnd3, eval_fAnd2, eval_fNot, Formula.eval_input]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl

private theorem eval_mismatchOr (g : ∀ m, BooleanFunction m) (v : BitString 3) :
    mismatchOr.eval (Unbounded.extInterpretation g) v = (v 0 != (v 1 || v 2)) := by
  simp only [mismatchOr, eval_fOr3, eval_fAnd3, eval_fAnd2, eval_fNot, Formula.eval_input]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl

private theorem finAppend_equivFin {q s : ℕ} (x : BitString q) (e : Fin s → Bool) (w : Wire q s) :
    Fin.append x e (Wire.equivFin q s w) = Wire.elim x e w := by
  cases w with
  | input i => simp only [Wire.equivFin_input, Fin.append_left, Wire.elim_input]
  | gate k => simp only [Wire.equivFin_gate, Fin.append_right, Wire.elim_gate]

private def gateMismatch {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out) (k : Fin Q.size) :
    Circuit Unbounded.extSignature (q + Q.size) 1 :=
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

private theorem depth_gateMismatch_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) : (gateMismatch Q k).depth ≤ 3 := by
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b => cases b <;> exact depth_rename_toCircuit_le _ _ (by decide)
  | not => exact depth_rename_toCircuit_le _ _ (by decide)
  | and => exact depth_rename_toCircuit_le _ _ (by decide)
  | or => exact depth_rename_toCircuit_le _ _ (by decide)

private theorem eval_gateMismatch (g : ∀ m, BooleanFunction m) {q m_out : ℕ}
    (Q : Circuit Boolean.signature q m_out) (k : Fin Q.size)
    (x : BitString q) (e : Fin Q.size → Bool) :
    (gateMismatch Q k).eval (Unbounded.extInterpretation g) (Fin.append x e) 0 =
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
    List (Unbounded.ExtOp × List ℕ) × List ℕ :=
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
  | const b =>
    cases b <;> (
      rw [← Circuit.formulaCode_eq_code]
      rfl)
  | not =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1
    funext i
    match i with
    | 0 => rfl
    | 1 =>
      simp only [Line.code, List.ofFn_succ, List.getD_cons_zero, Wire.toNat]
      rfl
  | and =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1
    funext i
    match i with
    | 0 => rfl
    | 1 =>
      simp only [Line.code, List.ofFn_succ, List.getD_cons_zero, Wire.toNat]
      rfl
    | 2 =>
      simp only [Line.code, List.ofFn_succ, List.getD_cons_succ, List.getD_cons_zero, Wire.toNat]
      rfl
  | or =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1
    funext i
    match i with
    | 0 => rfl
    | 1 =>
      simp only [Line.code, List.ofFn_succ, List.getD_cons_zero, Wire.toNat]
      rfl
    | 2 =>
      simp only [Line.code, List.ofFn_succ, List.getD_cons_succ, List.getD_cons_zero, Wire.toNat]
      rfl

private theorem map_zipIdx_gateMismatchCode {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out) :
    Q.code.1.zipIdx.map (fun gk => gateMismatchCode (q + Q.size) q gk.2 gk.1) =
      List.ofFn fun k : Fin Q.size => (gateMismatch Q k).code := by
  have hlen : Q.code.1.length = Q.size := Circuit.length_code_fst Q
  refine List.ext_getElem (by
    simp only [List.length_map, List.length_zipIdx, List.length_ofFn, hlen]) fun i hi₁ hi₂ => ?_
  have hi : i < Q.size := by simpa only [List.length_ofFn] using hi₂
  have hcode_eq := Program.code_eq_ofFn_lines Q.program
  have hget : Q.code.1[i]'(hlen ▸ hi) = (Q.program.lines ⟨i, hi⟩).code := by
    change Q.program.code[i]'(by rw [Program.length_code]; exact hi) = _
    simp only [hcode_eq, List.getElem_ofFn]
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, zero_add, hget,
    code_gateMismatch]

private theorem computableInPolyTime_getD_zero {α : Type} {enc : α ↪ List Bool}
    {f : α → List ℕ} (hf : ComputableInPolyTime f enc (encList encNat)) :
    ComputableInPolyTime (fun a => (f a).getD 0 0) enc encNat :=
  ((ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hf).of_enc_eq
    fun a => congrArg encNat <| by
      dsimp only [Function.comp_apply]
      cases f a <;> rfl

private theorem computableInPolyTime_gateMismatchCode :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ((Boolean.Op × List ℕ) × ℕ) =>
        gateMismatchCode p.1.1 p.1.2 p.2.2 p.2.1)
      (encProd (encProd encNat encNat) (encProd Boolean.encGate encUnary))
      (Circuit.encCode Unbounded.encExtOp) := by
  open ComputableInPolyTime in
  let In := (ℕ × ℕ) × ((Boolean.Op × List ℕ) × ℕ)
  let encIn := encProd (encProd encNat encNat) (encProd Boolean.encGate encUnary)
  have hnW : ComputableInPolyTime (fun p : In => p.1.1) encIn encNat := by polytime
  have hout : ComputableInPolyTime (fun p : In => p.1.2 + p.2.2) encIn encNat := by polytime
  have hws : ComputableInPolyTime (fun p : In => p.2.1.2) encIn (encList encNat) := by polytime
  have hw0 := computableInPolyTime_getD_zero hws
  have hw1 : ComputableInPolyTime (fun p : In => p.2.1.2.getD 1 0) encIn encNat :=
    (computableInPolyTime_getD_zero
      ((tail (encA := encNat) (encL := encList encNat)).comp hws)).of_enc_eq fun p =>
        congrArg encNat <| by
          dsimp only [Function.comp_apply]
          rcases p.2.1.2 with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  have hf (f : Formula Unbounded.extSignature 3) :
      ComputableInPolyTime
        (fun p : In => Circuit.formulaCode p.1.1 f
          ![p.1.2 + p.2.2, p.2.1.2.getD 0 0, p.2.1.2.getD 1 0])
        encIn (Circuit.encCode Unbounded.encExtOp) :=
    Circuit.computableInPolyTime_formulaCode f hnW fun i => by
      fin_cases i
      · exact hout
      · exact hw0
      · exact hw1
  have hfNot := Circuit.computableInPolyTime_formulaCode (encOp := Unbounded.encExtOp)
    (wires := fun p : In => ![p.1.2 + p.2.2, p.2.1.2.getD 0 0]) mismatchNot hnW fun i => by
      fin_cases i
      · exact hout
      · exact hw0
  have isOp (target : Boolean.Op) :
      ComputableInPolyTime (fun p : In => decide (p.2.1.1 = target)) encIn encBool :=
    (of_finite (encIn := Boolean.encOp) (encOut := encBool) fun op =>
      decide (op = target)).comp (by polytime)
  exact ((isOp (.const false)).ite (Circuit.computableInPolyTime_formulaCode mismatchConstFalse
      hnW fun _ => hout)
    ((isOp (.const true)).ite (Circuit.computableInPolyTime_formulaCode mismatchConstTrue
      hnW fun _ => hout)
      ((isOp .not).ite hfNot ((isOp .and).ite (hf mismatchAnd) (hf mismatchOr))))).of_enc_eq
    fun p => congrArg _ <| by
      dsimp only [gateMismatchCode]
      cases p.2.1.1 with
      | const b => cases b <;> rfl
      | _ => rfl

/-- **Whole-query Lemma 3.1 verifier for `ACC⁰ ∘ THR`**: given any De Morgan query circuit
`Q : Circuit Boolean.signature q 1` and candidate wire-evaluator `E : AccThrCircuit q Q.size`,
preserves the single bottom threshold layer (`thr = E.thr`) and checks in constant depth above
`E.top` that every gate equation of `Q` holds and `Q`'s output wire evaluates to `false`. -/
def verifyQuery {q : ℕ} (Q : Circuit Boolean.signature q 1) (E : AccThrCircuit q Q.size) :
    AccThrCircuit q 1 where
  thr := E.thr
  top :=
    let allW : Circuit Unbounded.extSignature (q + E.thr.length) (q + Q.size) :=
      (Circuit.wiring Unbounded.extSignature (Fin.castAdd E.thr.length)).append E.top
    let vGate : Circuit Unbounded.extSignature (q + Q.size) 1 :=
      (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).comp
        (Circuit.pi (gateMismatch Q))
    let outW : Circuit Unbounded.extSignature (q + Q.size) 1 :=
      Circuit.wiring Unbounded.extSignature fun _ => Wire.equivFin q Q.size (Q.outputs 0)
    ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 2)) id).comp
      (vGate.append outW)).comp allW

/-- `verifyQuery` preserves the exact single bottom threshold layer of `E`. -/
@[simp] theorem thr_verifyQuery {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : AccThrCircuit q Q.size) :
    (verifyQuery Q E).thr = E.thr := by
  rfl

/-- `verifyQuery` increases top-circuit depth by at most `5`, independent of `Q.depth`. -/
theorem depth_verifyQuery_le {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : AccThrCircuit q Q.size) :
    (verifyQuery Q E).top.depth ≤ E.top.depth + 5 := by
  dsimp only [verifyQuery]
  set allW : Circuit Unbounded.extSignature (q + E.thr.length) (q + Q.size) :=
    (Circuit.wiring Unbounded.extSignature (Fin.castAdd E.thr.length)).append E.top
  set vGate : Circuit Unbounded.extSignature (q + Q.size) 1 :=
    (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).comp
      (Circuit.pi (gateMismatch Q))
  set outW : Circuit Unbounded.extSignature (q + Q.size) 1 :=
    Circuit.wiring Unbounded.extSignature fun _ => Wire.equivFin q Q.size (Q.outputs 0)
  have hall : allW.depth ≤ E.top.depth := by
    have h := Circuit.depth_append_le
      (Circuit.wiring Unbounded.extSignature (Fin.castAdd E.thr.length)) E.top
    simpa only [Circuit.depth_wiring, Nat.zero_max] using h
  have hpi : (Circuit.pi (gateMismatch Q)).depth ≤ 3 :=
    Circuit.depth_pi_le _ fun k => depth_gateMismatch_le Q k
  have hv : vGate.depth ≤ 4 := by
    dsimp only [vGate]
    have h := Circuit.depth_comp_le
      (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id)
      (Circuit.pi (gateMismatch Q))
    simp only [Circuit.depth_oneGate] at h
    omega
  have happ : (vGate.append outW).depth ≤ 4 := by
    have h := Circuit.depth_append_le vGate outW
    have hout : outW.depth = 0 := Circuit.depth_wiring _
    omega
  have hor2 : ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 2)) id).comp
      (vGate.append outW)).depth ≤ 5 := by
    have h := Circuit.depth_comp_le
      (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 2)) id)
      (vGate.append outW)
    simp only [Circuit.depth_oneGate] at h
    omega
  have hcomp := Circuit.depth_comp_le
    ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 2)) id).comp
      (vGate.append outW)) allW
  omega

/-- Pointwise characterization: `verifyQuery Q E` outputs `false` on `z` iff `E` evaluates all
gate wires of `Q` on `z` and `Q` outputs `false` on `z`. -/
theorem eval_verifyQuery_eq_false_iff (m : ℕ) {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : AccThrCircuit q Q.size) (z : BitString q) :
    (verifyQuery Q E).eval m z 0 = false ↔
      E.eval m z = Q.program.eval Boolean.interpretation z ∧
      Q.eval Boolean.interpretation z 0 = false := by
  set I := Unbounded.extInterpretation (modGate m)
  have hallW :
      ((Circuit.wiring Unbounded.extSignature (Fin.castAdd E.thr.length)).append E.top).eval I
        (Fin.append z (E.thrValues z)) = Fin.append z (E.eval m z) := by
    rw [Circuit.eval_append]
    congr 1
    funext i
    rw [Circuit.eval_wiring]
    simp only [Function.comp_apply, Fin.append_left]
  change (verifyQuery Q E).top.eval I (Fin.append z (E.thrValues z)) 0 = false ↔ _
  dsimp only [verifyQuery]
  rw [Circuit.eval_comp, hallW, Circuit.eval_comp, Circuit.eval_oneGate]
  dsimp only [I]
  rw [Unbounded.extInterpretation_ac, Unbounded.interpretation_or, decide_eq_false_iff_not,
    Fin.exists_fin_two, not_or]
  have hleft :
      (((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).comp
          (Circuit.pi (gateMismatch Q))).append
        (Circuit.wiring Unbounded.extSignature fun _ : Fin 1 =>
          Wire.equivFin q Q.size (Q.outputs 0))).eval (Unbounded.extInterpretation (modGate m))
        (Fin.append z (E.eval m z)) 0 =
      decide (∃ k : Fin Q.size,
        (E.eval m z k != Boolean.interpretation (Q.program.lines k).op
          fun a => Wire.elim z (E.eval m z) ((Q.program.lines k).wires a)) = true) := by
    rw [Circuit.eval_append]
    have h0 : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := rfl
    rw [h0, Fin.append_left, Circuit.eval_comp, Circuit.eval_oneGate,
      Unbounded.extInterpretation_ac, Unbounded.interpretation_or, decide_eq_decide]
    refine exists_congr fun k => ?_
    simp only [id_eq, Circuit.eval_pi, eval_gateMismatch]
  have hright :
      (((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).comp
          (Circuit.pi (gateMismatch Q))).append
        (Circuit.wiring Unbounded.extSignature fun _ : Fin 1 =>
          Wire.equivFin q Q.size (Q.outputs 0))).eval (Unbounded.extInterpretation (modGate m))
        (Fin.append z (E.eval m z)) 1 =
      Wire.elim z (E.eval m z) (Q.outputs 0) := by
    rw [Circuit.eval_append]
    have h1 : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := rfl
    rw [h1, Fin.append_right, Circuit.eval_wiring]
    exact finAppend_equivFin z (E.eval m z) (Q.outputs 0)
  simp only [id_eq]
  rw [hleft, hright, decide_eq_true_iff, not_exists, Bool.not_eq_true]
  simp only [bne_iff_ne, ne_eq, not_not]
  constructor
  · rintro ⟨hall, hout⟩
    have htr := Q.program.eq_trace_of_forall_gate (I := Boolean.interpretation)
      (v := Wire.elim z (E.eval m z)) (x := z) (fun _ => rfl) hall
    have heq : E.eval m z = Q.program.eval Boolean.interpretation z :=
      funext fun k => congrFun htr (.gate k)
    refine ⟨heq, (congrFun htr (Q.outputs 0)).symm.trans hout⟩
  · rintro ⟨heq, hout⟩
    refine ⟨fun k => ?_, ?_⟩
    · rw [heq]
      exact Q.program.trace_gate Boolean.interpretation z k
    · rw [heq]
      exact hout

/-- **Exact UNSAT characterization of `verifyQuery`**: `verifyQuery Q E` is unsatisfiable iff `E`
evaluates all gate wires of `Q` on every input and `Q` outputs `false` on every input. -/
theorem not_exists_eval_verifyQuery_iff (m : ℕ) {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : AccThrCircuit q Q.size) :
    (¬ ∃ z : BitString q, (verifyQuery Q E).eval m z 0 = true) ↔
      (∀ z : BitString q, E.eval m z = Q.program.eval Boolean.interpretation z) ∧
      (∀ z : BitString q, Q.eval Boolean.interpretation z 0 = false) := by
  simp only [not_exists, Bool.not_eq_true, eval_verifyQuery_eq_false_iff, forall_and]

end VerifyQuery

/-! ### 2. Total decoders, `queryCertificate`, and native polynomial-time compilation -/

section CertCompile

/-- Framed pair encoding of the bottom LTF list (`encList encIntLTFCode`) and top
`Unbounded.extSignature` circuit code (`Circuit.encCode Unbounded.encExtOp`) of an `AccThrCircuit`
used inside whole-query verifier certificates. -/
abbrev encThrTopCode :
    List IntLTFCode × (List (Unbounded.ExtOp × List ℕ) × List ℕ) ↪ List Bool :=
  encProd (encList encIntLTFCode) (Circuit.encCode Unbounded.encExtOp)

/-- Total polynomial-time decoder for `encThrTopCode`. -/
@[expose] def decThrTop : Decoder encThrTopCode :=
  Decoder.pair (Decoder.list decIntLTFCode) Unbounded.decExtCode

private def decBoolCode : Decoder Boolean.encCode :=
  Decoder.pair (Decoder.list (Decoder.pair Boolean.decOp (Decoder.list Decoder.nat)))
    (Decoder.list Decoder.nat)

/-- Always-satisfiable constant-`true` `AccThrCircuit` on `q` inputs (empty bottom layer, one
nullary `AND` top gate of depth `1`). -/
@[expose] def constTrueAccThr (q : ℕ) : AccThrCircuit q 1 where
  thr := []
  top := Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 0)) Fin.elim0

/-- `constTrueAccThr q` has top depth at most `1`. -/
theorem depth_constTrueAccThr_le (q : ℕ) : (constTrueAccThr q).top.depth ≤ 1 := by
  dsimp only [constTrueAccThr]
  exact (Circuit.depth_oneGate _ _).le

/-- `constTrueAccThr q` is always satisfiable. -/
theorem exists_eval_constTrueAccThr (m q : ℕ) :
    ∃ z : BitString q, (constTrueAccThr q).eval m z 0 = true := by
  refine ⟨fun _ => false, ?_⟩
  dsimp only [eval, constTrueAccThr]
  rw [Circuit.eval_oneGate, Unbounded.extInterpretation_ac, Unbounded.interpretation_and]
  exact decide_eq_true fun j => j.elim0

/-- Decode a framed certificate `w` into a De Morgan witness `W : Circuit Boolean.signature r 1`
and a matching single-bottom-`THR`-layer wire evaluator
`E : AccThrCircuit q (SuccinctVerifier.badClause D W).size`. -/
def decodeQueryPair {q r : ℕ} (D : Circuit Boolean.signature q (3 * (r + 1))) (w : List Bool) :
    Option (Σ W : Circuit Boolean.signature r 1,
      AccThrCircuit q (SuccinctVerifier.badClause D W).size) :=
  let uW := undelimit w
  let rest := dropDelimited w
  let uE := undelimit rest
  let codeW := decBoolCode.decode uW
  let ⟨thr, codeTop⟩ := decThrTop.decode uE
  if delimit uW ++ rest = w ∧ delimit uE ++ dropDelimited rest = rest ∧
      Boolean.encCode codeW = uW ∧
      encThrTopCode (thr, codeTop) = uE then
    match Circuit.ofCode (σ := Boolean.signature) r 1 codeW with
    | some W =>
      match Circuit.ofCode (σ := Unbounded.extSignature) (q + thr.length)
          (SuccinctVerifier.badClause D W).size codeTop with
      | some top => some ⟨W, ⟨thr, top⟩⟩
      | none => none
    | none => none
  else none

private theorem decodeQueryPair_of_decoded {q r : ℕ}
    (D : Circuit Boolean.signature q (3 * (r + 1))) (w : List Bool)
    (W : Circuit Boolean.signature r 1)
    (E : AccThrCircuit q (SuccinctVerifier.badClause D W).size)
    (huW : undelimit w = Boolean.encCode W.code)
    (hfrW : delimit (undelimit w) ++ dropDelimited w = w)
    (huE : undelimit (dropDelimited w) = encThrTopCode (E.thr, E.top.code))
    (hfrE : delimit (undelimit (dropDelimited w)) ++
      dropDelimited (dropDelimited w) = dropDelimited w) :
    decodeQueryPair D w = some ⟨W, E⟩ := by
  have hW : decBoolCode.decode (undelimit w) = W.code := by rw [huW, decBoolCode.decode_enc]
  have hE : decThrTop.decode (undelimit (dropDelimited w)) = (E.thr, E.top.code) := by
    rw [huE]; exact decThrTop.decode_enc _
  unfold decodeQueryPair
  simp only [hE]
  simp only [hW, hfrW, hfrE]
  simp only [huW, huE, and_self, ↓reduceIte, Circuit.ofCode_code]
  have hthr : (decThrTop.decode (undelimit (dropDelimited w))).1 = E.thr := congrArg Prod.fst hE
  cases h : Circuit.ofCode (σ := Unbounded.extSignature)
      (q + (decThrTop.decode (undelimit (dropDelimited w))).1.length)
      (SuccinctVerifier.badClause D W).size E.top.code with
  | none =>
    exfalso
    have haux (t : List IntLTFCode) (ht : t = E.thr)
        (hn : Circuit.ofCode (σ := Unbounded.extSignature) (q + t.length)
          (SuccinctVerifier.badClause D W).size E.top.code = none) : False := by
      subst ht
      simp [Circuit.ofCode_code] at hn
    exact haux _ hthr h
  | some top =>
    dsimp only
    congr 1
    refine Sigma.ext rfl ?_
    have haux (t : List IntLTFCode) (ht : t = E.thr)
        (top' : Circuit Unbounded.extSignature (q + t.length)
          (SuccinctVerifier.badClause D W).size)
        (hs : Circuit.ofCode (σ := Unbounded.extSignature) (q + t.length)
          (SuccinctVerifier.badClause D W).size E.top.code = some top') :
        HEq (⟨t, top'⟩ : AccThrCircuit q (SuccinctVerifier.badClause D W).size) E := by
      subst ht
      rw [Circuit.ofCode_code, Option.some.injEq] at hs
      subst hs
      rfl
    exact haux _ hthr top h

/-- Decoding a canonical framed pair `frame (enc W) ++ frame (encThrTopCode (E.thr, E.top.code)) ++
pad` recovers `⟨W, E⟩`. -/
theorem decodeQueryPair_frame_append {q r : ℕ} (D : Circuit Boolean.signature q (3 * (r + 1)))
    (W : Circuit Boolean.signature r 1)
    (E : AccThrCircuit q (SuccinctVerifier.badClause D W).size) (pad : List Bool) :
    decodeQueryPair D
      (delimit (Boolean.encCode W.code) ++
        delimit (encThrTopCode (E.thr, E.top.code)) ++ pad) = some ⟨W, E⟩ := by
  set w := delimit (Boolean.encCode W.code) ++
    delimit (encThrTopCode (E.thr, E.top.code)) ++ pad
  have huW : undelimit w = Boolean.encCode W.code := by
    dsimp only [w]
    rw [List.append_assoc, undelimit_delimit_append]
  have hrest : dropDelimited w = delimit (encThrTopCode (E.thr, E.top.code)) ++ pad := by
    dsimp only [w]
    rw [List.append_assoc, dropDelimited_delimit_append]
  have hfrW : delimit (undelimit w) ++ dropDelimited w = w := by
    rw [huW, hrest, ← List.append_assoc]
  have huE : undelimit (dropDelimited w) = encThrTopCode (E.thr, E.top.code) := by
    rw [hrest, undelimit_delimit_append]
  have hfrE : delimit (undelimit (dropDelimited w)) ++
      dropDelimited (dropDelimited w) = dropDelimited w := by
    rw [hrest, undelimit_delimit_append, dropDelimited_delimit_append]
  exact decodeQueryPair_of_decoded D w W E huW hfrW huE hfrE

/-- Any pair decoded by `decodeQueryPair` satisfies
`2 * (|enc W| + |encThrTopCode (E.thr, E.top.code)|) + 2 ≤ w.length`. -/
theorem codeLength_of_decodeQueryPair_eq_some {q r : ℕ}
    {D : Circuit Boolean.signature q (3 * (r + 1))} {w : List Bool}
    {W : Circuit Boolean.signature r 1}
    {E : AccThrCircuit q (SuccinctVerifier.badClause D W).size}
    (h : decodeQueryPair D w = some ⟨W, E⟩) :
    2 * ((Boolean.encCode W.code).length + (encThrTopCode (E.thr, E.top.code)).length) + 2 ≤
      w.length := by
  unfold decodeQueryPair at h
  dsimp only at h
  split_ifs at h with hcond
  rcases hcond with ⟨hfrW, hfrE, hcanW, hcanE⟩
  rcases hW : Circuit.ofCode (σ := Boolean.signature) r 1 (decBoolCode.decode (undelimit w))
    with _ | W'
  · simp [hW] at h
  · simp only [hW] at h
    rcases hT : Circuit.ofCode (σ := Unbounded.extSignature)
        (q + (decThrTop.decode (undelimit (dropDelimited w))).1.length)
        (SuccinctVerifier.badClause D W').size
        (decThrTop.decode (undelimit (dropDelimited w))).2 with _ | top'
    · simp [hT] at h
    · simp only [hT, Option.some.injEq] at h
      obtain ⟨hWeq, hEeq⟩ := Sigma.mk.inj_iff.1 h
      subst hWeq
      have hEeq' : (⟨(decThrTop.decode (undelimit (dropDelimited w))).1, top'⟩ :
          AccThrCircuit q (SuccinctVerifier.badClause D W').size) = E := eq_of_heq hEeq
      cases hEeq'
      rw [Circuit.code_of_ofCode_eq_some hW, hcanW, Circuit.code_of_ofCode_eq_some hT, hcanE]
      have h1 := congrArg List.length hfrW
      have h2 := congrArg List.length hfrE
      simp only [List.length_append, length_delimit] at h1 h2
      omega

/-- **Depth-guarded whole-query certificate compiler**: decodes `w` as `(W, E)`, forms
`V := verifyQuery (SuccinctVerifier.badClause D W) E`, and emits `V` iff `V.top.depth ≤ d_tot`
(otherwise emits the always-satisfiable `constTrueAccThr q`). -/
def queryCertificate {q r : ℕ} (D : Circuit Boolean.signature q (3 * (r + 1))) (d_tot : ℕ)
    (w : List Bool) : AccThrCircuit q 1 :=
  match decodeQueryPair D w with
  | some ⟨W, E⟩ =>
    let V := verifyQuery (SuccinctVerifier.badClause D W) E
    if V.top.depth ≤ d_tot then V else constTrueAccThr q
  | none => constTrueAccThr q

/-- `queryCertificate D d_tot w` always has top depth at most `d_tot` whenever `1 ≤ d_tot`. -/
theorem depth_queryCertificate_le {q r : ℕ} (D : Circuit Boolean.signature q (3 * (r + 1)))
    {d_tot : ℕ} (hd : 1 ≤ d_tot) (w : List Bool) :
    (queryCertificate D d_tot w).top.depth ≤ d_tot := by
  unfold queryCertificate
  cases decodeQueryPair D w with
  | none => exact (depth_constTrueAccThr_le q).trans hd
  | some p =>
    rcases p with ⟨W, E⟩
    have hite : ∀ (P : Prop) [Decidable P] (A B : AccThrCircuit q 1),
        (P → A.top.depth ≤ d_tot) → (¬ P → B.top.depth ≤ d_tot) →
        (if P then A else B).top.depth ≤ d_tot :=
      fun _ inst _ _ hA hB => by
        cases inst with
        | isTrue h => exact hA h
        | isFalse h => exact hB h
    exact hite _ _ _ (fun h => h) (fun _ => (depth_constTrueAccThr_le q).trans hd)

/-- Exact UNSAT characterization of `queryCertificate D d_tot w`. -/
theorem not_exists_eval_queryCertificate_iff (m : ℕ) {q r : ℕ}
    (D : Circuit Boolean.signature q (3 * (r + 1))) (d_tot : ℕ) (w : List Bool) :
    (¬ ∃ z : BitString q, (queryCertificate D d_tot w).eval m z 0 = true) ↔
      ∃ (W : Circuit Boolean.signature r 1)
        (E : AccThrCircuit q (SuccinctVerifier.badClause D W).size),
        decodeQueryPair D w = some ⟨W, E⟩ ∧
        (verifyQuery (SuccinctVerifier.badClause D W) E).top.depth ≤ d_tot ∧
        (∀ z, E.eval m z = (SuccinctVerifier.badClause D W).program.eval Boolean.interpretation z) ∧
        (SuccinctVerifier.toCNF D).eval (fun y => W.eval Boolean.interpretation y 0) = true := by
  unfold queryCertificate
  cases h : decodeQueryPair D w with
  | none =>
    simp only [exists_eval_constTrueAccThr, not_true_eq_false, false_iff, not_exists, not_and]
    intro _ _ hEq
    exact absurd hEq (by simp)
  | some p =>
    rcases p with ⟨W, E⟩
    dsimp only
    split_ifs with hd
    · rw [not_exists_eval_verifyQuery_iff]
      have hbad : (∀ z : BitString q,
          (SuccinctVerifier.badClause D W).eval Boolean.interpretation z 0 = false) ↔
          (SuccinctVerifier.toCNF D).eval (fun y => W.eval Boolean.interpretation y 0) = true := by
        have hsat := SuccinctVerifier.not_mem_CircuitSAT_badClause_iff D W
        simpa only [mem_CircuitSAT, not_exists, Bool.not_eq_true] using hsat
      rw [hbad]
      constructor
      · rintro ⟨hE, hsat⟩
        exact ⟨W, E, rfl, hd, hE, hsat⟩
      · rintro ⟨W', E', hEq, _, hE, hsat⟩
        obtain ⟨rfl, hEeq⟩ := Sigma.mk.inj_iff.1 (Option.some.inj hEq)
        have hEeq' : E' = E := (eq_of_heq hEeq).symm
        subst hEeq'
        exact ⟨hE, hsat⟩
    · simp only [exists_eval_constTrueAccThr, not_true_eq_false, false_iff, not_exists, not_and]
      intro W' E' hEq hle _ _
      obtain ⟨rfl, hEeq⟩ := Sigma.mk.inj_iff.1 (Option.some.inj hEq)
      have hEeq' : E' = E := (eq_of_heq hEeq).symm
      subst hEeq'
      exact hd hle

/-- **Certificate-length equivalence for `queryCertificate`**: a certificate `w` of exact length
`2 * L + 2` makes `queryCertificate D d_tot w` unsatisfiable iff there exist a De Morgan witness
`W` satisfying `SuccinctVerifier.toCNF D` and a wire evaluator `E` for `badClause D W` with total
code length `≤ L` and verifier top depth `≤ d_tot`. -/
theorem exists_cert_not_exists_eval_queryCertificate_iff (m : ℕ) {q r : ℕ}
    (D : Circuit Boolean.signature q (3 * (r + 1))) (d_tot L : ℕ) :
    (∃ w : List Bool, w.length = 2 * L + 2 ∧
      ¬ ∃ z : BitString q, (queryCertificate D d_tot w).eval m z 0 = true) ↔
    ∃ (W : Circuit Boolean.signature r 1)
      (E : AccThrCircuit q (SuccinctVerifier.badClause D W).size),
      (verifyQuery (SuccinctVerifier.badClause D W) E).top.depth ≤ d_tot ∧
      (Boolean.encCode W.code).length + (encThrTopCode (E.thr, E.top.code)).length ≤ L ∧
      (∀ z, E.eval m z = (SuccinctVerifier.badClause D W).program.eval Boolean.interpretation z) ∧
      (SuccinctVerifier.toCNF D).eval (fun y => W.eval Boolean.interpretation y 0) = true := by
  constructor
  · rintro ⟨w, hwlen, hunsat⟩
    obtain ⟨W, E, hdec, hd, hE, hsat⟩ :=
      (not_exists_eval_queryCertificate_iff m D d_tot w).1 hunsat
    have hlen := codeLength_of_decodeQueryPair_eq_some hdec
    exact ⟨W, E, hd, by omega, hE, hsat⟩
  · rintro ⟨W, E, hd, hlen, hE, hsat⟩
    set uW := Boolean.encCode W.code
    set uE := encThrTopCode (E.thr, E.top.code)
    set pref := delimit uW ++ delimit uE
    have hplen : pref.length ≤ 2 * L + 2 := by
      simp only [pref, List.length_append, length_delimit]
      omega
    set w := pref ++ List.replicate (2 * L + 2 - pref.length) false
    refine ⟨w, by simp only [w, List.length_append, List.length_replicate]; omega, ?_⟩
    exact (not_exists_eval_queryCertificate_iff m D d_tot w).2
      ⟨W, E, decodeQueryPair_frame_append D W E _, hd, hE, hsat⟩

/-! #### Raw code compilation for `verifyQuery`, `queryCertificate`, and `padInputs` -/

private def verifyQueryTopCode (q k : ℕ)
    (Qcode : List (Boolean.Op × List ℕ) × List ℕ)
    (EtopCode : List (Unbounded.ExtOp × List ℕ) × List ℕ) :
    List (Unbounded.ExtOp × List ℕ) × List ℕ :=
  let nIn := q + k
  let s := Qcode.1.length
  let nW := q + s
  let allWCode := Circuit.appendCode nIn ([], List.range q) EtopCode
  let checks := Qcode.1.zipIdx.map fun gk => gateMismatchCode nW q gk.2 gk.1
  let piCode := Circuit.appendCodes nW checks
  let orSCode : List (Unbounded.ExtOp × List ℕ) × List ℕ :=
    ([(.ac (.or s), List.range s)], [s])
  let vGateCode := Circuit.compCode nW orSCode piCode
  let outWCode : List (Unbounded.ExtOp × List ℕ) × List ℕ := ([], [Qcode.2.getD 0 0])
  let or2Code : List (Unbounded.ExtOp × List ℕ) × List ℕ := ([(.ac (.or 2), [0, 1])], [2])
  Circuit.compCode nIn (Circuit.compCode nW or2Code (Circuit.appendCode nW vGateCode outWCode))
    allWCode

private theorem code_verifyQuery_top {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : AccThrCircuit q Q.size) :
    (verifyQuery Q E).top.code = verifyQueryTopCode q E.thr.length Q.code E.top.code := by
  have hcastW : (Circuit.wiring Unbounded.extSignature (@Fin.castAdd q E.thr.length)).code =
      ([], List.range q) := by
    simpa only [List.map_id] using
      Circuit.code_wiring_eq_map (σ := Unbounded.extSignature)
        (f := @Fin.castAdd q E.thr.length) (g := id) fun _ => rfl
  have hchecks := map_zipIdx_gateMismatchCode Q
  have horS : (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).code =
      ([(.ac (.or Q.size), List.range Q.size)], [Q.size]) := by
    rw [Circuit.code_oneGate]
    congr 1
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    exact List.ext_getElem (by simp) fun i hi₁ _ => by simp
  have hor2 : (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 2)) id).code =
      ([(.ac (.or 2), [0, 1])], [2]) := by
    rw [Circuit.code_oneGate]
    simp [List.ofFn_succ]
  have houtW : (Circuit.wiring Unbounded.extSignature fun _ : Fin 1 =>
      Wire.equivFin q Q.size (Q.outputs 0)).code = ([], [Q.code.2.getD 0 0]) := by
    rw [Circuit.code_wiring]
    simp only [Circuit.code, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero, Wire.toNat]
  unfold verifyQuery verifyQueryTopCode
  dsimp only
  rw [Circuit.code_comp, Circuit.code_comp, Circuit.code_append, Circuit.code_append,
    Circuit.code_comp, Circuit.code_pi, hcastW, horS, hor2, houtW, Circuit.length_code_fst,
    hchecks]

private theorem computableInPolyTime_verifyQueryTopCode :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ((List (Boolean.Op × List ℕ) × List ℕ) ×
          (List (Unbounded.ExtOp × List ℕ) × List ℕ)) =>
        verifyQueryTopCode p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encUnary)
        (encProd Boolean.encCode (Circuit.encCode Unbounded.encExtOp)))
      (Circuit.encCode Unbounded.encExtOp) := by
  open ComputableInPolyTime in
  let encE := Circuit.encCode Unbounded.encExtOp
  let In := (ℕ × ℕ) × ((List (Boolean.Op × List ℕ) × List ℕ) ×
    (List (Unbounded.ExtOp × List ℕ) × List ℕ))
  let encIn := encProd (encProd encUnary encUnary) (encProd Boolean.encCode encE)
  have hqU : ComputableInPolyTime (fun p : In => p.1.1) encIn encUnary := by polytime
  have hqB : ComputableInPolyTime (fun p : In => p.1.1) encIn encNat := by polytime
  have hnInB : ComputableInPolyTime (fun p : In => p.1.1 + p.1.2) encIn encNat := by polytime
  have hQgates : ComputableInPolyTime (fun p : In => p.2.1.1) encIn (encList Boolean.encGate) := by
    polytime
  have hsU : ComputableInPolyTime (fun p : In => p.2.1.1.length) encIn encUnary := by polytime
  have hsB : ComputableInPolyTime (fun p : In => p.2.1.1.length) encIn encNat := by polytime
  have hnWB : ComputableInPolyTime (fun p : In => p.1.1 + p.2.1.1.length) encIn encNat := by
    polytime
  have hrange (f : In → ℕ) (hf : ComputableInPolyTime f encIn encUnary) :
      ComputableInPolyTime (fun p : In => List.range (f p)) encIn (encList encNat) :=
    (unary_to_binary.map.comp (range.comp hf)).of_enc_eq fun _ =>
      congrArg (encList encNat) (by simp only [Function.comp_apply, List.map_id'])
  have hEtop : ComputableInPolyTime (fun p : In => p.2.2) encIn encE := by polytime
  have hallW := Circuit.computableInPolyTime_appendCode hnInB ((const []).prod (hrange _ hqU)) hEtop
  have hchecks := mapWithInput (f := fun (p : In) (gk : (Boolean.Op × List ℕ) × ℕ) =>
      gateMismatchCode (p.1.1 + p.2.1.1.length) p.1.1 gk.2 gk.1)
    ((zipIdx Boolean.encGate).comp hQgates)
    (show ComputableInPolyTime
        (fun q : In × ((Boolean.Op × List ℕ) × ℕ) =>
          gateMismatchCode (q.1.1.1 + q.1.2.1.1.length) q.1.1.1 q.2.2 q.2.1)
        (encProd encIn (encProd Boolean.encGate encUnary)) encE from
      computableInPolyTime_gateMismatchCode.comp
        (((hnWB.prod hqB).comp (fst _ _)).prod (snd _ _)))
  have horS : ComputableInPolyTime
      (fun p : In => ([((Unbounded.ExtOp.ac (.or p.2.1.1.length)),
          List.range p.2.1.1.length)], [p.2.1.1.length])) encIn encE :=
    (((Unbounded.computableInPolyTime_extOr.comp hsU).prod (hrange _ hsU)).cons' (const [])).prod
      (hsB.cons' (const []))
  have hvGate := Circuit.computableInPolyTime_compCode hnWB horS
    (Circuit.computableInPolyTime_appendCodes hnWB hchecks)
  have hQouts : ComputableInPolyTime (fun p : In => p.2.1.2) encIn (encList encNat) := by polytime
  have houtW : ComputableInPolyTime
      (fun p : In => (([] : List (Unbounded.ExtOp × List ℕ)), [p.2.1.2.getD 0 0])) encIn encE :=
    (const []).prod ((computableInPolyTime_getD_zero hQouts).cons' (const []))
  exact Circuit.computableInPolyTime_compCode hnInB
    (Circuit.computableInPolyTime_compCode hnWB
      (const ([((Unbounded.ExtOp.ac (.or 2)), [0, 1])], [2]))
      (Circuit.computableInPolyTime_appendCode hnWB hvGate houtW)) hallW

private theorem validCode_iff {σ : Signature} {n m : ℕ} (code : List (σ.Op × List ℕ) × List ℕ) :
    (codeCheck σ n code.1 && decide (code.2.length = m) &&
        code.2.all (· < n + code.1.length)) = true ↔
      (Circuit.ofCode (σ := σ) n m code).isSome := by
  rw [Circuit.isSome_ofCode_iff, Bool.and_eq_true, Bool.and_eq_true, codeCheck_eq_true_iff,
    decide_eq_true_eq, List.all_eq_true]
  simp only [decide_eq_true_eq, and_assoc]

private theorem encAccThr_verifyQuery {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : AccThrCircuit q Q.size) :
    encAccThr 1 ⟨q, verifyQuery Q E⟩ =
      encProd encUnary
        (encProd (encList encIntLTFCode) (encProd encUnary (Circuit.encCode Unbounded.encExtOp)))
        (q, (E.thr, (q + E.thr.length, verifyQueryTopCode q E.thr.length Q.code E.top.code))) := by
  rw [encAccThr_apply]
  change encProd encUnary
      (encProd (encList encIntLTFCode) (encProd encUnary (Circuit.encCode Unbounded.encExtOp)))
    (q, (E.thr, (q + E.thr.length, (verifyQuery Q E).top.code))) = _
  rw [code_verifyQuery_top]

private theorem extArity_eq (op : Unbounded.ExtOp) :
    Unbounded.extSignature.Arity op = if op.toNat = 0 then 1 else (op.toNat - 1) / 3 := by
  rcases op with (_ | m | m) | m
  · rfl
  · simp [Unbounded.ExtOp.arity, Unbounded.Op.arity, Unbounded.ExtOp.toNat]
  · simp [Unbounded.ExtOp.arity, Unbounded.Op.arity, Unbounded.ExtOp.toNat]
    omega
  · simp [Unbounded.ExtOp.arity, Unbounded.ExtOp.toNat]
    omega

private theorem computableInPolyTime_extArity :
    ComputableInPolyTime Unbounded.extSignature.Arity Unbounded.encExtOp encNat := by
  have h1 : ComputableInPolyTime (fun op : Unbounded.ExtOp =>
      if op.toNat = 0 then 1 else (op.toNat - 1) / 3) Unbounded.encExtOp encNat := by
    realize_ppt
  exact h1.of_enc_eq fun op => congrArg encNat (extArity_eq op)

/-- **Native polynomial-time compilation of `queryCertificate`**: given any polynomial-time uniform
De Morgan succinct 3-CNF decoder `D` and depth cap `d_tot`, compiling `(x, w)` to
`⟨q x, queryCertificate (D x) d_tot w⟩` is computable in polynomial time under `encAccThr 1`. -/
theorem computableInPolyTime_queryCertificate
    {q r : List Bool → ℕ}
    (D : (x : List Bool) → Circuit Boolean.signature (q x) (3 * (r x + 1)))
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode)
    (d_tot : ℕ) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (⟨q p.1, queryCertificate (D p.1) d_tot p.2⟩ : Σ n, AccThrCircuit n 1))
      (encProd encBits encBits) (encAccThr 1) := by
  open ComputableInPolyTime in
  let P := List Bool × List Bool
  let encP := encProd encBits encBits
  let encE := Circuit.encCode Unbounded.encExtOp
  let encThrTop := encProd (encList encIntLTFCode) encE
  have hqP : ComputableInPolyTime (fun p : P => q p.1) encP encUnary := by polytime
  have hqPB : ComputableInPolyTime (fun p : P => q p.1) encP encNat := by polytime
  have hrP : ComputableInPolyTime (fun p : P => r p.1) encP encUnary := by polytime
  have hDP : ComputableInPolyTime (fun p : P => (D p.1).code) encP Boolean.encCode := by polytime
  have huW : ComputableInPolyTime (fun p : P => undelimit p.2) encP encBits := by polytime
  have hrest : ComputableInPolyTime (fun p : P => dropDelimited p.2) encP encBits := by polytime
  have huE : ComputableInPolyTime (fun p : P => undelimit (dropDelimited p.2)) encP encBits := by
    polytime
  let codeW (p : P) := decBoolCode.decode (undelimit p.2)
  let pairE (p : P) := decThrTop.decode (undelimit (dropDelimited p.2))
  have hcW := decBoolCode.computableInPolyTime.comp huW
  have hpE := decThrTop.computableInPolyTime.comp huE
  have hfr (f : P → List Bool) (hf : ComputableInPolyTime f encP encBits) :
      ComputableInPolyTime
        (fun p : P => decide (delimit (undelimit (f p)) ++ dropDelimited (f p) = f p))
        encP encBool :=
    decide_eq' ((((by polytime : ComputableInPolyTime (fun p => undelimit (f p)) encP encBits).prod
      (by polytime : ComputableInPolyTime (fun p => dropDelimited (f p)) encP encBits)).of_enc_eq
      (encD := encBits) fun _ => rfl)) hf
  have hcan {α : Type} {enc : α ↪ List Bool} {f : P → α} {g : P → List Bool}
      (hf : ComputableInPolyTime f encP enc) (hg : ComputableInPolyTime g encP encBits) :
      ComputableInPolyTime (fun p : P => decide (enc (f p) = g p)) encP encBool :=
    decide_eq' (hf.of_enc_eq (encD := encBits) fun _ => rfl) hg
  have hvalW : ComputableInPolyTime
      (fun p : P => codeCheck Boolean.signature (r p.1) (codeW p).1 &&
        decide ((codeW p).2.length = 1) &&
        (codeW p).2.all (· < r p.1 + (codeW p).1.length)) encP encBool :=
    bool_and' (bool_and' (Boolean.computableInPolyTime_codeCheck hrP hcW.fst') (by polytime))
      (allWithInput hcW.snd' (binary_lt' (snd _ _) ((by polytime : ComputableInPolyTime
        (fun p : P => r p.1 + (codeW p).1.length) encP encNat).comp (fst _ _))))
  let Qcode (p : P) := SuccinctVerifier.badClauseCode (q p.1) (r p.1) (D p.1).code (codeW p)
  have hQcode := SuccinctVerifier.computableInPolyTime_badClauseCode hqPB hrP hDP hcW
  have hkP := (length encIntLTFCode).comp hpE.fst'
  have hqkP : ComputableInPolyTime (fun p : P => q p.1 + (pairE p).1.length) encP encUnary := by
    polytime
  have hvalTop : ComputableInPolyTime
      (fun p : P => codeCheck Unbounded.extSignature (q p.1 + (pairE p).1.length) (pairE p).2.1 &&
        decide ((pairE p).2.2.length = (Qcode p).1.length) &&
        (pairE p).2.2.all (· < q p.1 + (pairE p).1.length + (pairE p).2.1.length))
      encP encBool :=
    bool_and'
      (bool_and' (Circuits.computableInPolyTime_codeCheck computableInPolyTime_extArity
        hqkP hpE.snd'.fst')
        (decide_eq' ((length encNat).comp hpE.snd'.snd')
          ((length Boolean.encGate).comp hQcode.fst')))
      (allWithInput hpE.snd'.snd' (binary_lt' (snd _ _)
        ((unary_to_binary.comp (unary_add' hqkP
          ((length (Circuit.encGate Unbounded.encExtOp)).comp hpE.snd'.fst'))).comp (fst _ _))))
  have hvalid := bool_and'
    (bool_and' (bool_and' (hfr (fun p => p.2) (snd _ _)) (hfr _ hrest))
      (bool_and' (hcan hcW huW) (hcan hpE huE)))
    (bool_and' hvalW hvalTop)
  have hvTopCode := computableInPolyTime_verifyQueryTopCode.comp
    ((hqP.prod hkP).prod (hQcode.prod hpE.snd'))
  let rawV (p : P) : Option (Σ n, AccThrCircuit n 1) :=
    (decodeQueryPair (D p.1) p.2).map fun we =>
      ⟨q p.1, verifyQuery (SuccinctVerifier.badClause (D p.1) we.1) we.2⟩
  have hrawV : ComputableInPolyTime rawV encP (encOption (encAccThr 1)) := by
    refine (hvalid.ite ((optionSome _).comp (hqP.prod (hpE.fst'.prod (hqkP.prod hvTopCode))))
      (const none)).of_enc_eq fun p => ?_
    dsimp only [rawV, decodeQueryPair, Function.comp_apply, codeW, pairE, Qcode, encThrTop, encE]
    by_cases hc : delimit (undelimit p.2) ++ dropDelimited p.2 = p.2 ∧
        delimit (undelimit (dropDelimited p.2)) ++ dropDelimited (dropDelimited p.2) =
          dropDelimited p.2 ∧
        Boolean.encCode (decBoolCode.decode (undelimit p.2)) = undelimit p.2 ∧
        encProd (encList encIntLTFCode) (Circuit.encCode Unbounded.encExtOp)
          (decThrTop.decode (undelimit (dropDelimited p.2))) = undelimit (dropDelimited p.2)
    · simp only [hc, and_self, decide_true, Bool.true_and, ↓reduceIte]
      rw [Bool.eq_iff_iff.mpr (validCode_iff (σ := Boolean.signature) (n := r p.1) (m := 1) _)]
      rcases hW : Circuit.ofCode (σ := Boolean.signature) (r p.1) 1
          (decBoolCode.decode (undelimit p.2)) with _ | W
      · simp
      · have hQeq : SuccinctVerifier.badClauseCode (q p.1) (r p.1) (D p.1).code
            (decBoolCode.decode (undelimit p.2)) = (SuccinctVerifier.badClause (D p.1) W).code := by
          rw [← Circuit.code_of_ofCode_eq_some hW, SuccinctVerifier.badClauseCode_code]
        simp only [Option.isSome_some, Bool.true_and, hQeq]
        rw [Circuit.length_code_fst (SuccinctVerifier.badClause (D p.1) W),
          Bool.eq_iff_iff.mpr (validCode_iff (σ := Unbounded.extSignature)
            (n := q p.1 + (decThrTop.decode (undelimit (dropDelimited p.2))).1.length)
            (m := (SuccinctVerifier.badClause (D p.1) W).size) _)]
        rcases hTop : Circuit.ofCode (σ := Unbounded.extSignature)
            (q p.1 + (decThrTop.decode (undelimit (dropDelimited p.2))).1.length)
            (SuccinctVerifier.badClause (D p.1) W).size
            (decThrTop.decode (undelimit (dropDelimited p.2))).2 with _ | top
        · simp
        · simp only [Option.isSome_some, ↓reduceIte, Option.map_some, encOption_some]
          rw [encAccThr_verifyQuery, Circuit.code_of_ofCode_eq_some hTop]
    · have hcond_f : ((decide (delimit (undelimit p.2) ++ dropDelimited p.2 = p.2) &&
          decide (delimit (undelimit (dropDelimited p.2)) ++
            dropDelimited (dropDelimited p.2) = dropDelimited p.2)) &&
          (decide (Boolean.encCode (decBoolCode.decode (undelimit p.2)) = undelimit p.2) &&
          decide (encProd (encList encIntLTFCode) (Circuit.encCode Unbounded.encExtOp)
            (decThrTop.decode (undelimit (dropDelimited p.2))) =
            undelimit (dropDelimited p.2)))) = false :=
        Bool.eq_false_iff.mpr fun ht => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
          exact hc ⟨ht.1.1, ht.1.2, ht.2.1, ht.2.2⟩
      simp only [hc, ↓reduceIte, hcond_f, Bool.false_and, Bool.false_eq_true]
      rfl
  have hconstC : ComputableInPolyTime
      (fun p : P => (⟨q p.1, constTrueAccThr (q p.1)⟩ : Σ n, AccThrCircuit n 1))
      encP (encAccThr 1) :=
    (hqP.prod ((const ([] : List IntLTFCode)).prod (hqP.prod
      ((const [(Unbounded.ExtOp.ac (.and 0), ([] : List ℕ))]).prod
        (hqPB.cons' (const [])))))).of_enc_eq fun p => by
          simp only [encAccThr_apply, constTrueAccThr, List.length_nil, Nat.add_zero,
            Unbounded.encExtCircuit]
          rfl
  have htopExt : ComputableInPolyTime
      (fun c : Σ n, AccThrCircuit n 1 =>
        (⟨c.1 + c.2.thr.length, c.2.top⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      (encAccThr 1) (Unbounded.encExtCircuit 1) :=
    (snd _ _).snd'.comp ((id' (encIn := encAccThr 1)).of_enc_eq fun _ => rfl)
  refine (hrawV.optionElimWithInput
      (body := fun p c =>
        if decide (c.2.top.depth ≤ d_tot) then c else ⟨q p.1, constTrueAccThr (q p.1)⟩)
      hconstC ((unary_le' (SymAnd.computableInPolyTime_extCircuit_depth.comp
        (htopExt.comp (snd _ _))) (const d_tot)).ite (snd _ _) (hconstC.comp (fst _ _)))).of_enc_eq
      fun p => congrArg (encAccThr 1) ?_
  dsimp only [rawV, queryCertificate]
  cases decodeQueryPair (D p.1) p.2 with
  | none => rfl
  | some we =>
    simp only [Option.map_some, Option.elim_some, decide_eq_true_eq]
    split_ifs <;> rfl

/-- Padding an `AccThrCircuit` to `max q n` inputs preserves satisfiability. -/
theorem padInputs_exists_eval_iff (m : ℕ) {q : ℕ} (C : AccThrCircuit q 1) (n : ℕ) :
    (∃ x : BitString (max q n), (C.padInputs n).eval m x 0 = true) ↔
      ∃ z : BitString q, C.eval m z 0 = true := by
  constructor
  · rintro ⟨x, hx⟩
    rw [eval_padInputs] at hx
    exact ⟨fun i => x ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left q n)⟩, hx⟩
  · rintro ⟨z, hz⟩
    refine ⟨fun i => if hi : i.val < q then z ⟨i.val, hi⟩ else false, ?_⟩
    rw [eval_padInputs]
    have hfun : (fun i : Fin q =>
        if hi : (⟨i.val, lt_of_lt_of_le i.isLt (le_max_left q n)⟩ : Fin (max q n)).val < q then
          z ⟨i.val, hi⟩
        else false) = z := by
      funext i
      simp only [i.isLt, ↓reduceDIte, Fin.eta]
    simpa only [hfun] using hz

private theorem code_top_padInputs {q : ℕ} (C : AccThrCircuit q 1) (n : ℕ) :
    (C.padInputs n).top.code =
      Circuit.compCode (max q n + C.thr.length) C.top.code
        ([], List.range q ++ (List.range C.thr.length).map (max q n + ·)) := by
  dsimp only [padInputs]
  rw [Circuit.code_comp, Circuit.code_wiring]
  set k := (C.thr.map fun g : IntLTFCode =>
    ({ weights := g.weights.take q, threshold := g.threshold } : IntLTFCode)).length
  have hk : k = C.thr.length := List.length_map _
  have hwires : List.ofFn (fun i : Fin (q + C.thr.length) =>
      ((Fin.addCases
        (fun i : Fin q => Fin.castAdd k ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left q n)⟩)
        (fun j : Fin C.thr.length => Fin.natAdd (max q n)
          ⟨j.val, by simp only [k, List.length_map]; exact j.isLt⟩) :
        Fin (q + C.thr.length) → Fin (max q n + k)) i).val) =
      List.range q ++ (List.range C.thr.length).map (max q n + ·) := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    have hi : i < q + C.thr.length := by simpa using hi₁
    rw [List.getElem_ofFn]
    by_cases hq : i < q
    · rw [List.getElem_append_left (by simp [hq]), List.getElem_range]
      have hcast : (⟨i, hi⟩ : Fin (q + C.thr.length)) = Fin.castAdd C.thr.length ⟨i, hq⟩ :=
        Fin.ext rfl
      dsimp only
      rw [hcast, Fin.addCases_left]
      rfl
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_range, List.getElem_map, List.getElem_range]
      have hcast : (⟨i, hi⟩ : Fin (q + C.thr.length)) =
          Fin.natAdd q ⟨i - q, by omega⟩ := Fin.ext (by dsimp only [Fin.val_natAdd]; omega)
      rw [hcast, Fin.addCases_right]
      rfl
  rw [hwires, List.length_map]

/-- Native `MultiTapeTM` polynomial-time compilation of padded depth-guarded whole-query
certificates. -/
theorem computableInPolyTime_padQueryCertificate
    {q r : List Bool → ℕ}
    (D : (x : List Bool) → Circuit Boolean.signature (q x) (3 * (r x + 1)))
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode)
    (d_tot : ℕ) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (⟨max (q p.1) p.1.length, (queryCertificate (D p.1) d_tot p.2).padInputs p.1.length⟩ :
          Σ n, AccThrCircuit n 1))
      (encProd encBits encBits) (encAccThr 1) := by
  open ComputableInPolyTime in
  let P := List Bool × List Bool
  let encP := encProd encBits encBits
  let encE := Circuit.encCode Unbounded.encExtOp
  have hcert := computableInPolyTime_queryCertificate D hq hr hD d_tot
  have hthr : ComputableInPolyTime (fun p : P => (queryCertificate (D p.1) d_tot p.2).thr)
      encP (encList encIntLTFCode) :=
    ((fst _ _).comp ((snd encUnary _).comp (hcert.of_enc_eq fun _ => rfl)))
  have htopCode : ComputableInPolyTime
      (fun p : P => (queryCertificate (D p.1) d_tot p.2).top.code) encP encE :=
    (Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature)
      Unbounded.encExtOp 1).snd'.comp
      ((snd _ _).comp ((snd encUnary _).comp (hcert.of_enc_eq fun _ => rfl)))
  have hqP : ComputableInPolyTime (fun p : P => q p.1) encP encUnary := by polytime
  have hmax : ComputableInPolyTime (fun p : P => max (q p.1) p.1.length) encP encUnary := by
    polytime
  have hkP : ComputableInPolyTime
      (fun p : P => (queryCertificate (D p.1) d_tot p.2).thr.length) encP encUnary :=
    (length encIntLTFCode).comp hthr
  have hthrPad : ComputableInPolyTime
      (fun p : P => (queryCertificate (D p.1) d_tot p.2).thr.map fun g : IntLTFCode =>
        ({ weights := g.weights.take (q p.1), threshold := g.threshold } : IntLTFCode))
      encP (encList encIntLTFCode) :=
    mapWithInput hthr <| by
      have hunpackG : ComputableInPolyTime (fun g : IntLTFCode => (g.weights, g.threshold))
          encIntLTFCode (encProd (encList encIntBin) encIntBin) :=
        (id' (encIn := encIntLTFCode)).of_enc_eq fun _ => rfl
      have htake := (takeUnary encIntBin).comp
        (((fst _ _).comp (hunpackG.comp (snd _ _))).prod (hqP.comp (fst _ _)))
      exact (htake.prod ((snd _ _).comp (hunpackG.comp (snd _ _)))).of_enc_eq fun _ => rfl
  have hnTopU : ComputableInPolyTime
      (fun p : P => max (q p.1) p.1.length + (queryCertificate (D p.1) d_tot p.2).thr.length)
      encP encUnary := by polytime
  have hrangeQ : ComputableInPolyTime (fun p : P => List.range (q p.1)) encP (encList encNat) :=
    (unary_to_binary.map.comp (range.comp hqP)).of_enc_eq fun _ =>
      congrArg (encList encNat) (by simp only [Function.comp_apply, List.map_id'])
  have hshiftK := mapWithInput (f := fun (p : P) (i : ℕ) => max (q p.1) p.1.length + i)
    (range.comp hkP)
    (show ComputableInPolyTime (fun x : P × ℕ => max (q x.1.1) x.1.1.length + x.2)
        (encProd encP encUnary) encNat from
      unary_to_binary.comp (unary_add' (hmax.comp (fst _ _)) (snd _ _)))
  have hwireCode : ComputableInPolyTime
      (fun p : P => (([] : List (Unbounded.ExtOp × List ℕ)),
        List.range (q p.1) ++
          (List.range (queryCertificate (D p.1) d_tot p.2).thr.length).map
            (max (q p.1) p.1.length + ·)))
      encP encE :=
    (const []).prod (listAppend' hrangeQ hshiftK)
  have hcomp := Circuit.computableInPolyTime_compCode (unary_to_binary.comp hnTopU) htopCode
    hwireCode
  exact (hmax.prod (hthrPad.prod (hnTopU.prod hcomp))).of_enc_eq fun _ => by
    rw [encAccThr_apply]
    simp only [encProd_apply, Unbounded.encExtCircuit, Circuit.encCircuit_apply,
      thr_length_padInputs, code_top_padInputs]
    rfl

end CertCompile

/-! ### 3. Subexponential-savings `NTIME` simulation from any bare `AccThrCircuit`-SAT decider -/

section NTIMESimulation

private theorem pair_enc_length_add_one_le_of_two_mul_two_pow_nthRoot {r_w k_off : ℕ}
    (x w : List Bool) (hw : w.length = 2 * 2 ^ Nat.nthRoot r_w x.length + k_off) :
    (encProd encBits encBits (x, w)).length + 1 ≤
      (k_off + 6) * (x.length + 1) * 2 ^ Nat.nthRoot r_w x.length := by
  rw [length_encProd, encBits_apply, encBits_apply, hw]
  dsimp only
  set P := 2 ^ Nat.nthRoot r_w x.length
  have hP : 1 ≤ P := Nat.one_le_two_pow
  have hxP : x.length ≤ x.length * P := Nat.le_mul_of_pos_right _ hP
  have hkP : k_off ≤ k_off * ((x.length + 1) * P) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) hP)
  have h6 : 6 * (x.length + 1) * P = 6 * (x.length * P) + 6 * P := by ring
  have htot : (k_off + 6) * (x.length + 1) * P =
      k_off * ((x.length + 1) * P) + 6 * (x.length * P) + 6 * P := by ring
  omega

private theorem eventually_poly_mul_two_pow_nthRoot_two_mul_le {r₀ : ℕ} (hr₀ : 0 < r₀)
    {ε : ℝ} (hr₀_lt : (r₀ : ℝ)⁻¹ < ε) (C d : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((C * (n + 1) ^ d * 2 ^ (d * Nat.nthRoot (2 * r₀) n) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
  filter_upwards [Nat.eventually_mul_pow_mul_two_pow_le_two_pow_nthRoot hr₀ C d d,
    eventually_ge_atTop 1] with n hnat hn1
  have hcast : ((C * (n + 1) ^ d * 2 ^ (d * Nat.nthRoot (2 * r₀) n) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (Nat.nthRoot r₀ n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hnat
  refine hcast.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hpow : (Nat.nthRoot r₀ n : ℝ) ^ r₀ ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_nthRoot_le (n := r₀) (a := n) (Or.inl hr₀.ne')
  have hnr_le : (Nat.nthRoot r₀ n : ℝ) ≤ (n : ℝ) ^ ((r₀ : ℝ)⁻¹) :=
    (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr hr₀)).2 (by rwa [Real.rpow_natCast])
  exact hnr_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hr₀_lt.le)

private theorem eventually_subexp_budget {ε δ c₀ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hδ1 : δ < 1)
    (hc₀ : 0 < c₀) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ε ≤ (n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ ∧
      (c : ℝ) * ((Nat.log 2 (n + 2) : ℝ) + 1) ≤ (c₀ / 2) * (n : ℝ) ^ δ ∧
      (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ) := by
  have hδ : 0 < δ := lt_trans hε hεδ
  filter_upwards [
    Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 2 1 1
      (K := (2 * (c : ℝ)) / c₀ + 1) (by positivity) hδ,
    Cslib.eventually_mul_rpow_le_rpow (lt_trans hεδ hδ1) (2 : ℝ),
    Cslib.eventually_mul_rpow_le_rpow hδ1 (c₀ + 1)] with n hln h1 h2
  rw [Real.rpow_one] at h1 h2
  rw [pow_one] at hln
  have hdn : (0 : ℝ) ≤ (n : ℝ) ^ δ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpart1 : (n : ℝ) ^ ε ≤ (n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ := by nlinarith
  have hpart2 : (c : ℝ) * ((Nat.log 2 (n + 2) : ℝ) + 1) ≤ (c₀ / 2) * (n : ℝ) ^ δ := by
    have hmul := mul_le_mul_of_nonneg_left hln (show (0 : ℝ) ≤ c₀ / 2 by positivity)
    have hcoeff : (c : ℝ) ≤ (c₀ / 2) * ((2 * (c : ℝ)) / c₀ + 1) := by
      field_simp
      linarith
    nlinarith [show (0 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) + 1 by positivity]
  exact ⟨hpart1, hpart2,
    Real.one_le_rpow (by norm_num) (by linarith [Real.rpow_nonneg (Nat.cast_nonneg n) ε])⟩

/-- **Subexponential-savings `NTIME` simulation from any bare `MultiTapeTM` `AccThrCircuit`-SAT
decider** ([Williams2014Thr]; cf. [Williams2014], Theorem 3.2): given a `ComputableInO` SAT
decider for depth-`≤ d_tot` `AccThrCircuit`s of encoding length `≤ 2 ^ (n ^ ε)` running in
`O(2 ^ (n - c₀ * n ^ δ))`, any language eventually decided by a polynomial-time `AccThrCircuit`
UNSAT verifier lies in `NTIME(⌊2 ^ (n - (c₀ / 2) * n ^ δ)⌋₊)`. -/
theorem mem_NTIME_of_accThrSAT_verifier (d_tot m : ℕ)
    {ε δ c₀ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hδ1 : δ < 1) (hc₀ : 0 < c₀)
    {decideSAT : (Σ n, AccThrCircuit n 1) → Bool} {T_sat : (Σ n, AccThrCircuit n 1) → ℕ}
    (hSAT_O : ComputableInO decideSAT (encAccThr 1) encBool T_sat T_sat)
    (hSAT_corr : ∀ c : Σ n, AccThrCircuit n 1,
      c.2.top.depth ≤ d_tot →
      ((encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
      (decideSAT c = true ↔ ∃ z : BitString c.1, c.2.eval m z 0 = true))
    {M_sat : ℕ}
    (hSAT_time : ∀ c : Σ n, AccThrCircuit n 1,
      c.2.top.depth ≤ d_tot →
      ((encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
      (T_sat c : ℝ) ≤ M_sat * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M_sat) :
    ∃ r_w : ℕ, 0 < r_w ∧
      ∀ {H : Set (List Bool)}
        (padCert : List Bool × List Bool → Σ n, AccThrCircuit n 1)
        (c k_off M_ew : ℕ),
        ComputableInPolyTime padCert (encProd encBits encBits) (encAccThr 1) →
        (∀ x w, (padCert (x, w)).2.top.depth ≤ d_tot) →
        (∀ x w, x.length ≤ (padCert (x, w)).1 ∧
          (padCert (x, w)).1 ≤ x.length + c * Nat.log 2 (x.length + 2) + c) →
        (∀ x, M_ew ≤ x.length →
          (x ∈ H ↔ ∃ w : List Bool, w.length = 2 * 2 ^ Nat.nthRoot r_w x.length + k_off ∧
            ¬ ∃ z : BitString (padCert (x, w)).1, (padCert (x, w)).2.eval m z 0 = true)) →
        H ∈ NTIME encBits fun n => ⌊(2 : ℝ) ^ ((n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ)⌋₊ := by
  classical
  set r₀ : ℕ := Nat.ceil (2 / ε) + 1
  have hr₀_pos : 0 < r₀ := Nat.succ_pos _
  have hr₀_lt : (r₀ : ℝ)⁻¹ < ε := by
    rw [inv_lt_comm₀ (by positivity) hε]
    have h1 : 1 / ε < 2 / ε := div_lt_div_of_pos_right (by norm_num) hε
    have h2 : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
    dsimp only [r₀]
    cast_linarith [one_div ε]
  set r_w : ℕ := 2 * r₀
  have hrw_pos : 0 < r_w := by omega
  refine ⟨r_w, hrw_pos, fun {H} padCert c k_off M_ew hpad_poly hdepth hwidth hequiv => ?_⟩
  obtain ⟨Tc, _, hTc, _, hpadO⟩ := hpad_poly.exists_computableInO
  obtain ⟨_, d_out, _, C_out, hC_out⟩ := hpad_poly.exists_degree
  obtain ⟨Ct, dt, hTc_le⟩ := hTc.exists_le
  let ℓ : List Bool → ℕ := fun x => 2 * 2 ^ Nat.nthRoot r_w x.length + k_off
  have hroot : ComputableInPolyTime (fun x : List Bool => Nat.nthRoot r_w x.length)
      encBits encUnary := (ComputableInPolyTime.unary_nthRoot r_w).comp (by polytime)
  obtain ⟨Tr, _, hTr, _, hrootO⟩ := hroot.exists_computableInO
  obtain ⟨Cr, dr, hTr_le⟩ := hTr.exists_le
  obtain ⟨Tm, _, hTm, _, hmO⟩ := (by polytime : ComputableInPolyTime
    (fun k : ℕ => 2 * k + k_off) encUnary encUnary).exists_computableInO
  obtain ⟨Cm, dm, hTm_le⟩ := hTm.exists_le
  have hℓO : ComputableInO ℓ encBits encUnary _ _ :=
    hmO.comp (ComputableInO.unary_two_pow.comp hrootO)
  let K_pair : ℕ := k_off + 6
  let C_enc : ℕ := (C_out + 1) * K_pair ^ d_out
  obtain ⟨M_enc, hM_enc⟩ := eventually_atTop.mp
    (eventually_poly_mul_two_pow_nthRoot_two_mul_le hr₀_pos hr₀_lt C_enc d_out)
  set M₀ := max M_enc M_ew
  have hpad_guarded (x w : List Bool) (hx : M₀ ≤ x.length) (hw : w.length = ℓ x) :
      (padCert (x, w)).2.top.depth ≤ d_tot ∧
        ((encAccThr 1 (padCert (x, w))).length : ℝ) ≤ (2 : ℝ) ^ (((padCert (x, w)).1 : ℝ) ^ ε) := by
    refine ⟨hdepth x w, ?_⟩
    have hlen : (encAccThr 1 (padCert (x, w))).length ≤
        C_enc * (x.length + 1) ^ d_out * 2 ^ (d_out * Nat.nthRoot r_w x.length) := by
      have h1 := (hC_out (x, w)).trans (Nat.mul_le_mul (Nat.le_succ _)
        (Nat.pow_le_pow_left (pair_enc_length_add_one_le_of_two_mul_two_pow_nthRoot x w hw) d_out))
      refine h1.trans_eq ?_
      rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, mul_comm (Nat.nthRoot r_w x.length)]
      dsimp only [C_enc, K_pair]
      rw [Nat.succ_eq_add_one]
      ring
    exact ((by exact_mod_cast hlen : ((encAccThr 1 (padCert (x, w))).length : ℝ) ≤ _).trans
      (hM_enc x.length ((le_max_left _ _).trans hx))).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (hwidth x w).1) hε.le))
  let S_fin : List (List Bool) :=
    ((List.range M₀).flatMap BitString.enumList).filter fun x => decide (x ∈ H)
  let V : List Bool × List Bool → Bool := fun p =>
    if p.1.length < M₀ then decide (p.1 ∈ S_fin) else !decideSAT (padCert p)
  obtain ⟨Tg, _, hTg, _, hguardO⟩ := (by polytime : ComputableInPolyTime
    (fun p : List Bool × List Bool => decide (p.1.length < M₀))
    (encProd encBits encBits) encBool).exists_computableInO
  obtain ⟨Cg, dg, hTg_le⟩ := hTg.exists_le
  obtain ⟨Tf, _, hTf, _, hfinO⟩ := (by polytime : ComputableInPolyTime
    (fun p : List Bool × List Bool => decide (p.1 ∈ S_fin))
    (encProd encBits encBits) encBool).exists_computableInO
  obtain ⟨Cf, df, hTf_le⟩ := hTf.exists_le
  have hVO := (hguardO.ite hfinO ((ComputableInDegree.of_finite (encIn := encBool)
    (encMid := encBool) fun b : Bool => !b).inO_one.comp (hSAT_O.comp hpadO))).of_enc_eq
      (g := V) fun p => congrArg encBool (by simp only [V, decide_eq_true_eq, Function.comp_apply])
  have hlang : {x | ∃ w : List Bool, w.length = ℓ x ∧ V (x, w) = true} = H := by
    ext x
    simp only [Set.mem_ofPred_eq]
    by_cases hx : x.length < M₀
    · have hSf : x ∈ S_fin ↔ x ∈ H := by
        simp only [S_fin, List.mem_filter, List.mem_flatMap, List.mem_range, BitString.mem_enumList,
          decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨⟨x.length, hx, rfl⟩, h⟩⟩
      simp only [V, hx, ↓reduceIte, decide_eq_true_eq, hSf]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨List.replicate (ℓ x) false, by simp, h⟩⟩
    · have hge0 : M₀ ≤ x.length := Nat.le_of_not_lt hx
      simp only [V, hx, ↓reduceIte, Bool.not_eq_true', ← Bool.not_eq_true]
      refine (exists_congr fun w => and_congr_right fun hw => ?_).trans
        (hequiv x ((le_max_right _ _).trans hge0)).symm
      obtain ⟨hd, hl⟩ := hpad_guarded x w hge0 hw
      exact not_congr (hSAT_corr _ hd hl)
  let D_all : ℕ := dr + dm + dg + df + dt + 2
  let C_poly : ℕ :=
    (10 + Cr + Cm * 2 ^ dm + Cg * K_pair ^ dg + Cf * K_pair ^ df + Ct * K_pair ^ dt) * 4
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    ((eventually_poly_mul_two_pow_nthRoot_two_mul_le hr₀_pos hr₀_lt C_poly D_all).and
      (eventually_subexp_budget hε hεδ hδ1 hc₀ c))
  set M_cut := max M₀ M₁
  let tBound (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ)⌋₊
  let polyEnv (n : ℕ) : ℕ := C_poly * (n + 1) ^ D_all * 2 ^ (D_all * Nat.nthRoot r_w n)
  let satEnv (n : ℕ) : ℕ := (M_sat + 1) * 2 ^ (n + c * Nat.log 2 (n + 2) + c) + M_sat + 1
  let B_fin : ℕ := (Finset.range M_cut).sup fun n => polyEnv n + satEnv n + 4
  let C_total : ℕ := max (2 * M_sat + 4) (B_fin + M_sat + 4)
  change H ∈ NTIME encBits tBound
  rw [← hlang]
  refine setOf_exists_mem_NTIME hℓO hVO (C := C_total) fun x w hw => ?_
  set n := x.length with hn
  set P := 2 ^ Nat.nthRoot r_w n with hP
  set E_base := (n + 1) ^ D_all * 2 ^ (D_all * Nat.nthRoot r_w n)
  have hpow_le (k : ℕ) (hk : k ≤ D_all) : (n + 1) ^ k * P ^ k ≤ E_base :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos _) hk) (by
      dsimp only [P]
      rw [← pow_mul, mul_comm]
      exact Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.mul_le_mul_right _ hk))
  have hPairB {T : List Bool × List Bool → ℕ} {C d : ℕ}
      (hT : ∀ p, T p ≤ C * ((encProd encBits encBits p).length + 1) ^ d) (hd : d ≤ D_all) :
      T (x, w) ≤ C * K_pair ^ d * E_base :=
    ((hT (x, w)).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_left (pair_enc_length_add_one_le_of_two_mul_two_pow_nthRoot x w hw) d))).trans
      (by
        rw [Nat.mul_pow, Nat.mul_pow, show C * (K_pair ^ d * (n + 1) ^ d * P ^ d) =
          C * K_pair ^ d * ((n + 1) ^ d * P ^ d) by ring]
        exact Nat.mul_le_mul_left _ (hpow_le d hd))
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have hnr_le : Nat.nthRoot r_w n ≤ n :=
    (Nat.le_self_pow hrw_pos.ne' _).trans
      (Nat.pow_nthRoot_le (n := r_w) (a := n) (Or.inl hrw_pos.ne'))
  have h1_b : (n + 1) * P ≤ E_base := by simpa using hpow_le 1 (by dsimp only [D_all]; omega)
  have hTr_b : Tr x ≤ Cr * E_base := (hTr_le x).trans <| Nat.mul_le_mul_left Cr <|
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos hP1)).trans (hpow_le dr (by dsimp only [D_all]; omega))
  have hTm_b : Tm P ≤ Cm * 2 ^ dm * E_base := by
    have h1 : Tm P ≤ Cm * (2 * P) ^ dm := by
      have := hTm_le P
      simp only [encUnary_apply, List.length_replicate] at this
      exact this.trans (Nat.mul_le_mul_left Cm (Nat.pow_le_pow_left (by omega) dm))
    rw [Nat.mul_pow, ← Nat.mul_assoc] at h1
    exact h1.trans (Nat.mul_le_mul_left _
      ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos n))).trans
        (hpow_le dm (by dsimp only [D_all]; omega))))
  have hTg_b := hPairB hTg_le (by dsimp only [D_all]; omega)
  have hTf_b := hPairB hTf_le (by dsimp only [D_all]; omega)
  have hTc_b := hPairB hTc_le (by dsimp only [D_all]; omega)
  have hpoly_sum : n + (Tr x + (Nat.nthRoot r_w n + 1) * P + Tm P) +
      (Tg (x, w) + max (Tf (x, w)) (Tc (x, w) + 2)) ≤ polyEnv n := by
    have hE1 : 1 ≤ E_base := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) Nat.one_le_two_pow
    have hExp_b : (Nat.nthRoot r_w n + 1) * P ≤ E_base :=
      (Nat.mul_le_mul_right P (by omega)).trans h1_b
    have hn_b : n ≤ E_base := ((Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ hP1)).trans h1_b
    have heq : polyEnv n =
        4 * (10 * E_base + Cr * E_base + Cm * 2 ^ dm * E_base + Cg * K_pair ^ dg * E_base +
          Cf * K_pair ^ df * E_base + Ct * K_pair ^ dt * E_base) := by
      dsimp only [polyEnv, C_poly, E_base]
      ring
    omega
  simp only [encBits_apply, encBool_apply, List.length_singleton]
  rw [← hn]
  by_cases hsmall : n < M_cut
  · have hB : polyEnv n + satEnv n + 4 ≤ B_fin :=
      Finset.le_sup (f := fun k => polyEnv k + satEnv k + 4) (Finset.mem_range.mpr hsmall)
    have hCge : B_fin ≤ C_total :=
      (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (le_max_right _ _))
    by_cases hlt0 : n < M₀
    · simp only [hlt0, decide_true, ↓reduceIte]
      omega
    · simp only [hlt0, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hd, hl⟩ := hpad_guarded x w (Nat.le_of_not_lt hlt0) hw
      have hpowR : (2 : ℝ) ^ (((padCert (x, w)).1 : ℝ) - c₀ * ((padCert (x, w)).1 : ℝ) ^ δ) ≤
          (2 : ℝ) ^ (n + c * Nat.log 2 (n + 2) + c) := by
        rw [← Real.rpow_natCast]
        have hq' : ((padCert (x, w)).1 : ℝ) ≤ ((n + c * Nat.log 2 (n + 2) + c : ℕ) : ℝ) := by
          exact_mod_cast (by simpa only [← hn] using (hwidth x w).2)
        have hnn := mul_nonneg hc₀.le (Real.rpow_nonneg (Nat.cast_nonneg (padCert (x, w)).1) δ)
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hTsat_nat : T_sat (padCert (x, w)) ≤ satEnv n := by
        exact_mod_cast (show (T_sat (padCert (x, w)) : ℝ) ≤ (satEnv n : ℝ) by
          have := hSAT_time (padCert (x, w)) hd hl
          have := mul_le_mul_of_nonneg_left hpowR (Nat.cast_nonneg (α := ℝ) M_sat)
          dsimp only [satEnv]
          cast_linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (n + c * Nat.log 2 (n + 2) + c) by positivity])
      omega
  · have hge0 : M₀ ≤ n := (le_max_left M₀ M₁).trans (Nat.le_of_not_lt hsmall)
    simp only [Nat.not_lt.mpr hge0, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hpolyR, hε_le, hlog_le, htarget_ge1⟩ :=
      hM₁ n ((le_max_right M₀ M₁).trans (Nat.le_of_not_lt hsmall))
    set target : ℝ := (2 : ℝ) ^ ((n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ)
    have htarget_le_floor : target ≤ 2 * (tBound n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (tBound n : ℝ) := by
        exact_mod_cast Nat.le_floor (by simpa only [Nat.cast_one] using htarget_ge1)
      linarith [Nat.lt_floor_add_one target]
    have hpoly_le_target : (polyEnv n : ℝ) ≤ target :=
      hpolyR.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hε_le)
    obtain ⟨hd, hl⟩ := hpad_guarded x w hge0 hw
    have hsat_le_target : (T_sat (padCert (x, w)) : ℝ) ≤ (M_sat : ℝ) * target + (M_sat : ℝ) := by
      have h1 : ((padCert (x, w)).1 : ℝ) ≤ ((n + c * Nat.log 2 (n + 2) + c : ℕ) : ℝ) := by
        exact_mod_cast (by simpa only [← hn] using (hwidth x w).2)
      have h3 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (by simpa only [← hn] using (hwidth x w).1)) (lt_trans hε hεδ).le) hc₀.le
      have h2 : (2 : ℝ) ^ (((padCert (x, w)).1 : ℝ) - c₀ * ((padCert (x, w)).1 : ℝ) ^ δ) ≤
          target := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by cast_linarith)
      have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) M_sat)
      linarith [hSAT_time _ hd hl]
    have hsum_nat : polyEnv n + T_sat (padCert (x, w)) + 2 ≤
        (2 * M_sat + 4) * tBound n + (M_sat + 4) := by
      exact_mod_cast (show ((polyEnv n + T_sat (padCert (x, w)) + 2 : ℕ) : ℝ) ≤
          (((2 * M_sat + 4) * tBound n + (M_sat + 4) : ℕ) : ℝ) by
        push_cast
        nlinarith only [hpoly_le_target, hsat_le_target, htarget_le_floor,
          Nat.cast_nonneg (α := ℝ) M_sat, Nat.cast_nonneg (α := ℝ) (tBound n)])
    have hmul : (2 * M_sat + 4) * tBound n ≤ C_total * tBound n :=
      Nat.mul_le_mul_right _ (le_max_left _ _)
    have hC2 : M_sat + 4 ≤ C_total :=
      (by omega : M_sat + 4 ≤ B_fin + M_sat + 4).trans (le_max_right _ _)
    omega

end NTIMESimulation

end AccThrCircuit

end ACC0Thr

/-! ### 4. Muroga wire-evaluator synthesis and `NEXP ⊄ ACC⁰ ∘ THR` transfer theorems -/

section TransferTheorems

open ACC0Thr

private def modZeroToAC : Unbounded.extSignature.Hom Unbounded.signature where
  toFun
    | .ac op => op
    | .gate r => .or r
  arity_eq
    | .ac _ => rfl
    | .gate _ => rfl

private theorem preserves_modZeroToAC :
    modZeroToAC.Preserves (Unbounded.extInterpretation (modGate 0)) Unbounded.interpretation :=
  ⟨fun op x => by
    cases op with
    | ac _ => rfl
    | gate r => exact (modGate_zero r x).symm⟩

private def normalizeExtMod : (m : ℕ) → {n k : ℕ} →
    Circuit Unbounded.extSignature n k → Circuit Unbounded.extSignature n k
  | 0, _, _, C => ((C.mapOp modZeroToAC).mapLines Unbounded.dedupLine).mapOp Unbounded.toExt
  | m + 1, _, _, C => Unbounded.modCircuit (m + 1) C

private theorem eval_normalizeExtMod (m : ℕ) {n k : ℕ} (C : Circuit Unbounded.extSignature n k) :
    (normalizeExtMod m C).eval (Unbounded.extInterpretation (modGate m)) =
      C.eval (Unbounded.extInterpretation (modGate m)) := by
  cases m with
  | zero =>
    have := Unbounded.preserves_toExt (modGate 0)
    have := preserves_modZeroToAC
    funext x
    dsimp only [normalizeExtMod]
    rw [Circuit.eval_mapOp (φ := Unbounded.toExt) (I := Unbounded.interpretation),
      congrFun (Circuit.eval_mapLines Unbounded.eval_dedupLine _) x,
      Circuit.eval_mapOp (φ := modZeroToAC) (I := Unbounded.extInterpretation (modGate 0))]
  | succ m => exact Unbounded.eval_modCircuit (m + 1) C

private theorem depth_normalizeExtMod_le (m : ℕ) {n k : ℕ}
    (C : Circuit Unbounded.extSignature n k) :
    (normalizeExtMod m C).depth ≤ C.depth := by
  cases m with
  | zero =>
    dsimp only [normalizeExtMod]
    rw [Circuit.depth_mapOp]
    exact (Circuit.depth_mapLines_le Unbounded.depth_dedupLine_le _).trans (by
      rw [Circuit.depth_mapOp])
  | succ m => exact Unbounded.depth_modCircuit_le (m + 1) C

private theorem length_encCode_normalizeExtMod_le (m : ℕ) {n k : ℕ}
    (C : Circuit Unbounded.extSignature n k) :
    (Circuit.encCode Unbounded.encExtOp (normalizeExtMod m C).code).length ≤
      32 * (max m 1 + 1) * (C.size + k + 1) * (n + C.size + 2) ^ 2 := by
  have hsz : (normalizeExtMod m C).size = C.size := by
    cases m <;> simp [normalizeExtMod, Circuit.size_mapOp, Circuit.size_mapLines]
  have harity : ∀ j : Fin (normalizeExtMod m C).size,
      Unbounded.extSignature.Arity ((normalizeExtMod m C).program.lines j).op ≤
        max m 1 * (n + C.size) := by
    cases m with
    | zero =>
      intro j
      let p0 := (C.mapOp modZeroToAC).program
      let p1 := p0.mapLines Unbounded.dedupLine
      let j' : Fin C.size := j
      have h1 : Unbounded.signature.Arity (p1.lines j').op ≤ n + C.size :=
        Program.arity_lines_mapLines_le (B := id) (fun _ _ h => h)
          Unbounded.arity_dedupLine_le p0 j'
      have h2 := Program.lines_mapOp (φ := Unbounded.toExt) p1 j'
      have h3 : Unbounded.extSignature.Arity (Unbounded.toExt (p1.lines j').op) =
          Unbounded.signature.Arity (p1.lines j').op :=
        Unbounded.toExt.arity_eq (p1.lines j').op
      change Unbounded.extSignature.Arity ((p1.mapOp Unbounded.toExt).lines j').op ≤ _
      rw [h2, Line.mapOp_op, h3, max_eq_right zero_le_one, one_mul]
      exact h1
    | succ m =>
      intro j
      have h1 := Unbounded.arity_lines_modCircuit_le (Nat.succ_pos m) C j
      simpa only [normalizeExtMod, max_eq_left (Nat.succ_le_succ (Nat.zero_le m))] using h1
  have hlen := Unbounded.length_encCode_le_of_arity_le (normalizeExtMod m C) harity
  rw [hsz] at hlen
  have hF : max m 1 * (n + C.size) + 1 ≤ (max m 1 + 1) * (n + C.size + 2) := by
    have heq : (max m 1 + 1) * (n + C.size + 2) =
        max m 1 * (n + C.size) + 2 * max m 1 + (n + C.size) + 2 := by ring
    omega
  have h1 : n + C.size + 1 ≤ n + C.size + 2 := by omega
  calc (Circuit.encCode Unbounded.encExtOp (normalizeExtMod m C).code).length
      ≤ 32 * (max m 1 * (n + C.size) + 1) * (n + C.size + 1) * (C.size + k + 1) := hlen
    _ ≤ 32 * ((max m 1 + 1) * (n + C.size + 2)) * (n + C.size + 2) * (C.size + k + 1) := by
        gcongr
    _ = 32 * (max m 1 + 1) * (C.size + k + 1) * (n + C.size + 2) ^ 2 := by ring

/-- Sign-magnitude binary encoding length of an integer bounded by `2 ^ B`. -/
theorem length_encIntBin_le_of_natAbs_le_two_pow {z : ℤ} {B : ℕ}
    (hz : z.natAbs ≤ 2 ^ B) : (encIntBin z).length ≤ B + 2 := by
  rw [length_encIntBin]
  have hlt : z.natAbs < 2 ^ (B + 1) :=
    hz.trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self B))
  have hsz : z.natAbs.size ≤ B + 1 := Nat.size_le.2 hlt
  omega

/-- Encoding length bound for a prefix-restricted `IntLTFCode` whose weights and threshold have
absolute value at most `2 ^ B`. -/
theorem length_encIntLTFCode_restrictPrefix_le {N B : ℕ} {pref : List Bool}
    (hpref : pref.length ≤ N) {g : IntLTFCode}
    (hlen : g.weights.length = N)
    (hw : ∀ w ∈ g.weights, w.natAbs ≤ 2 ^ B)
    (ht : g.threshold.natAbs ≤ 2 ^ B) :
    (encIntLTFCode (g.restrictPrefix pref)).length ≤
      2 * (N * (2 * (B + 2) + 1)) + 1 + (N + B + 2) := by
  change (encProd (encList encIntBin) encIntBin
    ((g.restrictPrefix pref).weights, (g.restrictPrefix pref).threshold)).length ≤ _
  rw [length_encProd]
  have hw_len : (encList encIntBin (g.restrictPrefix pref).weights).length ≤
      N * (2 * (B + 2) + 1) := by
    rw [length_encList]
    have hsum : ((g.restrictPrefix pref).weights.map fun w => 2 * (encIntBin w).length + 1).sum ≤
        ((g.restrictPrefix pref).weights.map fun _ => 2 * (B + 2) + 1).sum :=
      List.sum_le_sum fun w hmem => by
        have := length_encIntBin_le_of_natAbs_le_two_pow (hw w (List.mem_of_mem_drop hmem))
        omega
    refine hsum.trans ?_
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    have hdrop : (g.restrictPrefix pref).weights.length ≤ N := by
      dsimp only [IntLTFCode.restrictPrefix]
      rw [List.length_drop, hlen]
      omega
    exact Nat.mul_le_mul_right _ hdrop
  have ht_abs : (g.restrictPrefix pref).threshold.natAbs ≤ 2 ^ (N + B) := by
    dsimp only [IntLTFCode.restrictPrefix]
    have htri (s : Finset (Fin pref.length)) (f : Fin pref.length → ℤ) :
        (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
    have hsum_abs :
        (∑ i : Fin pref.length, g.weights.getD i.val 0 * ((pref[i.val]'i.isLt).toNat : ℤ)).natAbs ≤
          pref.length * 2 ^ B := by
      refine (htri Finset.univ _).trans ?_
      calc ∑ i : Fin pref.length,
              (g.weights.getD i.val 0 * ((pref[i.val]'i.isLt).toNat : ℤ)).natAbs
          ≤ ∑ _i : Fin pref.length, 2 ^ B := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Int.natAbs_mul, Int.natAbs_natCast]
            have hbi : (pref[i.val]'i.isLt).toNat ≤ 1 := by cases pref[i.val]'i.isLt <;> decide
            have hwi : (g.weights.getD i.val 0).natAbs ≤ 2 ^ B := by
              by_cases hi : i.val < g.weights.length
              · rw [List.getD_eq_getElem _ _ hi]; exact hw _ (List.getElem_mem hi)
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; exact Nat.zero_le _
            exact (Nat.mul_le_mul hwi hbi).trans_eq (Nat.mul_one _)
        _ = pref.length * 2 ^ B := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hsub : (g.threshold -
        ∑ i : Fin pref.length, g.weights.getD i.val 0 * ((pref[i.val]'i.isLt).toNat : ℤ)).natAbs ≤
        g.threshold.natAbs +
          (∑ i : Fin pref.length,
              g.weights.getD i.val 0 * ((pref[i.val]'i.isLt).toNat : ℤ)).natAbs := by
      simpa only [sub_eq_add_neg, Int.natAbs_neg] using
        Int.natAbs_add_le g.threshold
          (-(∑ i : Fin pref.length, g.weights.getD i.val 0 * ((pref[i.val]'i.isLt).toNat : ℤ)))
    calc (g.threshold -
            ∑ i : Fin pref.length, g.weights.getD i.val 0 * ((pref[i.val]'i.isLt).toNat : ℤ)).natAbs
        ≤ 2 ^ B + N * 2 ^ B := by
          have := Nat.mul_le_mul_right (2 ^ B) hpref
          omega
      _ = (N + 1) * 2 ^ B := by ring
      _ ≤ 2 ^ N * 2 ^ B := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt N.lt_two_pow_self)
      _ = 2 ^ (N + B) := (pow_add 2 N B).symm
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hw_len) 1)
    (length_encIntBin_le_of_natAbs_le_two_pow ht_abs)

/-- Monotone-bound whole-query `AccThrCircuit` wire-evaluator synthesis for an arbitrary De Morgan
query circuit `Q`: works for any monotone size bound `sE` (polynomial or quasipolynomial). -/
theorem ACC0Thr.AccThrCircuit.exists_wireEvaluatorAccThr_of_mono_eval {m d : ℕ} {sE : ℕ → ℕ}
    (hsE_mono : Monotone sE)
    (hEval : ∀ N, ∃ U : AccThrCircuit N 1,
      (∀ z, U.eval m z 0 = circuitEvalLanguage.slice N z) ∧
      U.top.depth ≤ d ∧ U.size ≤ sE N ∧
      ∀ g ∈ U.thr, g.weights.length = N ∧
        (∀ w ∈ g.weights, w.natAbs ≤ 2 ^ ACC0Thr.weightBitWidth N) ∧
        g.threshold.natAbs ≤ 2 ^ ACC0Thr.weightBitWidth N)
    {q : ℕ} (Q : Circuit Boolean.signature q 1) :
    let N_max := q + 124 * (Q.size + 1) * (q + Q.size + 2)
    let S_one := sE N_max
    let B_max := N_max * (N_max + 2)
    let L_gate := 2 * (N_max * (2 * (B_max + 2) + 1)) + 1 + (N_max + B_max + 2)
    let S_top := Q.size * (S_one + N_max)
    ∃ E : AccThrCircuit q Q.size,
      (∀ z, E.eval m z = Q.program.eval Boolean.interpretation z) ∧
      E.top.depth ≤ d + 1 ∧
      (AccThrCircuit.encThrTopCode (E.thr, E.top.code)).length ≤
        2 * (Q.size * S_one * (2 * L_gate + 1)) + 1 +
          32 * (max m 1 + 1) * (S_top + Q.size + 1) * (q + Q.size * S_one + S_top + 2) ^ 2 := by
  classical
  intro N_max S_one B_max L_gate S_top
  have hgate (k : Fin Q.size) : ∃ Ek : AccThrCircuit q 1,
      (∀ z, Ek.eval m z 0 = Q.program.eval Boolean.interpretation z k) ∧
      Ek.top.depth ≤ d + 1 ∧ Ek.thr.length ≤ S_one ∧ Ek.top.size ≤ S_one + N_max ∧
      ∀ g ∈ Ek.thr, (encIntLTFCode g).length ≤ L_gate := by
    let Qk : Circuit Boolean.signature q 1 := ⟨Q.program, fun _ => Wire.gate k⟩
    let pref := evalPrefix Qk
    have hpref_le : pref.length ≤ 124 * (Q.size + 1) * (q + Q.size + 2) :=
      (length_evalPrefix_le Qk).trans (Nat.mul_le_mul_left _
        (Nat.add_le_add_right
          ((Nat.log_le_self 2 _).trans (by dsimp only [Qk, Circuit.size]; omega)) 1))
    have hN_le : pref.length + q ≤ N_max := by
      dsimp only [N_max]
      omega
    obtain ⟨U, hUe, hUd, hUs, hUmur⟩ := hEval (pref.length + q)
    let Ek := U.restrictPrefix pref
    have hUsize_le : U.thr.length + U.top.size ≤ S_one := hUs.trans (hsE_mono hN_le)
    refine ⟨Ek, fun z => ?_, (AccThrCircuit.depth_restrictPrefix_le pref U).trans (by omega),
      ?_, ?_, fun g hg => ?_⟩
    · rw [AccThrCircuit.eval_restrictPrefix, hUe, Bool.eq_iff_iff, Language.slice_eq_true_iff,
        List.ofFn_fin_append, List.ofFn_getElem, mem_circuitEvalLanguage_evalPrefix]
      rfl
    · rw [AccThrCircuit.thr_length_restrictPrefix]
      omega
    · exact (AccThrCircuit.size_restrictPrefix_le pref U).trans (by omega)
    · rw [AccThrCircuit.thr_restrictPrefix, List.mem_map] at hg
      obtain ⟨g₀, hg₀, rfl⟩ := hg
      obtain ⟨hglen, hgw, hgt⟩ := hUmur g₀ hg₀
      have hB_le : ACC0Thr.weightBitWidth (pref.length + q) ≤ B_max :=
        Nat.mul_le_mul hN_le (Nat.add_le_add_right ((Nat.log_le_self 2 _).trans (by omega)) 1)
      have h1 := length_encIntLTFCode_restrictPrefix_le (N := pref.length + q) (B := B_max)
        (Nat.le_add_right _ _) hglen
        (fun w hw => (hgw w hw).trans (Nat.pow_le_pow_right Nat.one_lt_two.le hB_le))
        (hgt.trans (Nat.pow_le_pow_right Nat.one_lt_two.le hB_le))
      dsimp only [L_gate]
      exact h1.trans (by gcongr)
  choose Ek hEk_eval hEk_depth hEk_thr hEk_top hEk_len using hgate
  let E_pi : AccThrCircuit q (∑ _ : Fin Q.size, 1) := AccThrCircuit.pi Ek
  have hsum_eq : (∑ _ : Fin Q.size, 1) = Q.size := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  let E_raw : AccThrCircuit q Q.size := E_pi.castOut hsum_eq
  let E : AccThrCircuit q Q.size := ⟨E_raw.thr, normalizeExtMod m E_raw.top⟩
  have hE_thr_len : E.thr.length ≤ Q.size * S_one := by
    change E_pi.thr.length ≤ _
    rw [AccThrCircuit.thr_length_pi]
    simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ (fun k => (Ek k).thr.length) S_one (fun k _ => hEk_thr k)
  have hE_top_size : E_raw.top.size ≤ S_top := by
    change ((Circuit.wiring Unbounded.extSignature (Fin.cast hsum_eq.symm)).comp E_pi.top).size ≤ _
    rw [Circuit.size_comp, Circuit.size_wiring, add_zero, AccThrCircuit.top_size_pi]
    simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ (fun k => (Ek k).top.size) (S_one + N_max)
        (fun k _ => hEk_top k)
  have hE_thr_enc : (encList encIntLTFCode E.thr).length ≤ Q.size * S_one * (2 * L_gate + 1) := by
    rw [length_encList]
    have hsum : (E.thr.map fun g => 2 * (encIntLTFCode g).length + 1).sum ≤
        (E.thr.map fun _ => 2 * L_gate + 1).sum :=
      List.sum_le_sum fun g hg => by
        obtain ⟨k, hk⟩ := (AccThrCircuit.mem_thr_pi_iff Ek g).1 hg
        have := hEk_len k g hk
        omega
    refine hsum.trans ?_
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hE_thr_len
  have hE_top_enc : (Circuit.encCode Unbounded.encExtOp E.top.code).length ≤
      32 * (max m 1 + 1) * (S_top + Q.size + 1) * (q + Q.size * S_one + S_top + 2) ^ 2 := by
    refine (length_encCode_normalizeExtMod_le m E_raw.top).trans ?_
    have : E_raw.thr.length ≤ Q.size * S_one := hE_thr_len
    gcongr
  refine ⟨E, fun z => funext fun k => ?_,
    (depth_normalizeExtMod_le m E_raw.top).trans
      ((AccThrCircuit.depth_castOut_le hsum_eq E_pi).trans
        (AccThrCircuit.depth_pi_le Ek hEk_depth)),
    ?_,⟩
  · dsimp only [E, AccThrCircuit.eval]
    rw [eval_normalizeExtMod]
    change E_raw.eval m z k = _
    rw [AccThrCircuit.eval_castOut]
    exact (AccThrCircuit.eval_pi_single m Ek z k).trans (hEk_eval k z)
  · rw [length_encProd]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hE_thr_enc) 1) hE_top_enc

/-- Encoding-length upper bound produced by
`ACC0Thr.AccThrCircuit.exists_wireEvaluatorAccThr_of_mono_eval` for a `q`-input, `S_Q`-gate
De Morgan query circuit and monotone evaluator size bound `sE`. -/
@[expose] def ACC0Thr.AccThrCircuit.wireEvaluatorEncBound (m : ℕ) (sE : ℕ → ℕ) (q S_Q : ℕ) : ℕ :=
  let N_max := q + 124 * (S_Q + 1) * (q + S_Q + 2)
  let S_one := sE N_max
  let B_max := N_max * (N_max + 2)
  let L_gate := 2 * (N_max * (2 * (B_max + 2) + 1)) + 1 + (N_max + B_max + 2)
  let S_top := S_Q * (S_one + N_max)
  2 * (S_Q * S_one * (2 * L_gate + 1)) + 1 +
    32 * (max m 1 + 1) * (S_top + S_Q + 1) * (q + S_Q * S_one + S_top + 2) ^ 2

/-- Monotonicity of `ACC0Thr.AccThrCircuit.wireEvaluatorEncBound` in input count and query size
when `sE` is monotone. -/
theorem ACC0Thr.AccThrCircuit.wireEvaluatorEncBound_mono {m : ℕ} {sE : ℕ → ℕ}
    (hsE_mono : Monotone sE) {q₁ q₂ S₁ S₂ : ℕ} (hq : q₁ ≤ q₂) (hS : S₁ ≤ S₂) :
    AccThrCircuit.wireEvaluatorEncBound m sE q₁ S₁ ≤
      AccThrCircuit.wireEvaluatorEncBound m sE q₂ S₂ := by
  dsimp only [AccThrCircuit.wireEvaluatorEncBound]
  have hN : q₁ + 124 * (S₁ + 1) * (q₁ + S₁ + 2) ≤ q₂ + 124 * (S₂ + 1) * (q₂ + S₂ + 2) := by
    gcongr
  have hS1 : sE (q₁ + 124 * (S₁ + 1) * (q₁ + S₁ + 2)) ≤
      sE (q₂ + 124 * (S₂ + 1) * (q₂ + S₂ + 2)) := hsE_mono hN
  gcongr

/-- Padded-input companion of `exists_cert_not_exists_eval_queryCertificate_iff`: a length-`L`
whole-query `AccThrCircuit` certificate exists iff `(queryCertificate D d_tot w).padInputs m_pad`
is unsatisfiable for some certificate word `w` of length `2 * L + 2`. -/
theorem ACC0Thr.AccThrCircuit.exists_cert_not_exists_eval_padQueryCertificate_iff (m : ℕ) {q r : ℕ}
    (D : Circuit Boolean.signature q (3 * (r + 1))) (d_tot L m_pad : ℕ) :
    (∃ w : List Bool, w.length = 2 * L + 2 ∧
      ¬ ∃ z : BitString (max q m_pad),
        ((AccThrCircuit.queryCertificate D d_tot w).padInputs m_pad).eval m z 0 = true) ↔
    ∃ (W : Circuit Boolean.signature r 1)
      (E : AccThrCircuit q (SuccinctVerifier.badClause D W).size),
      (AccThrCircuit.verifyQuery (SuccinctVerifier.badClause D W) E).top.depth ≤ d_tot ∧
      (Boolean.encCode W.code).length +
        (AccThrCircuit.encThrTopCode (E.thr, E.top.code)).length ≤ L ∧
      (∀ z, E.eval m z =
        (SuccinctVerifier.badClause D W).program.eval Boolean.interpretation z) ∧
      (SuccinctVerifier.toCNF D).eval (fun y => W.eval Boolean.interpretation y 0) = true := by
  rw [← AccThrCircuit.exists_cert_not_exists_eval_queryCertificate_iff m D d_tot L]
  exact exists_congr fun w => and_congr_right fun _ =>
    not_congr (AccThrCircuit.padInputs_exists_eval_iff m _ _)

/-- Zero-extension of a `BitString r₀` to `BitString r` when `r₀ ≤ r`. -/
private def padBitString {r₀ r : ℕ} (y : BitString r₀) : BitString r :=
  fun i => if hi : i.val < r₀ then y ⟨i.val, hi⟩ else false

/-- One-gate output-padding adapter taking a `3 * (r₀ + 1)`-bit clause output vector to a
`3 * (r + 1)`-bit clause output vector by padding each literal's variable address with `r - r₀`
trailing `false` bits. -/
private def padClauseOut (r₀ r : ℕ) :
    Circuit Boolean.signature (3 * (r₀ + 1)) (3 * (r + 1)) where
  size := 1
  program := Program.gate Program.empty ⟨.const false, Fin.elim0⟩
  outputs := fun k =>
    let j := k.val / (r + 1)
    let i := k.val % (r + 1)
    if hi : i < r₀ then
      Wire.input ⟨j * (r₀ + 1) + i, by
        have hj : j < 3 := Nat.div_lt_of_lt_mul (by omega)
        have := Nat.mul_le_mul_right (r₀ + 1) hj
        rw [Nat.succ_mul] at this
        omega⟩
    else if i = r then
      Wire.input ⟨j * (r₀ + 1) + r₀, by
        have hj : j < 3 := Nat.div_lt_of_lt_mul (by omega)
        have := Nat.mul_le_mul_right (r₀ + 1) hj
        rw [Nat.succ_mul] at this
        omega⟩
    else
      Wire.gate ⟨0, Nat.zero_lt_one⟩

/-- Raw wire-index block for literal `j` in `padClauseOut r₀ r`. -/
private def padClauseBlock (r₀ r j : ℕ) : List ℕ :=
  ((List.range r₀).map fun i => j * (r₀ + 1) + i) ++
    List.replicate (r - r₀) (3 * (r₀ + 1)) ++
    [j * (r₀ + 1) + r₀]

private theorem length_padClauseBlock {r₀ r : ℕ} (hr : r₀ ≤ r) (j : ℕ) :
    (padClauseBlock r₀ r j).length = r + 1 := by
  simp only [padClauseBlock, List.length_append, List.length_map, List.length_range,
    List.length_replicate, List.length_singleton]
  omega

private theorem getElem_padClauseBlock {r₀ r : ℕ} (hr : r₀ ≤ r) (j i : ℕ)
    (hi : i < (padClauseBlock r₀ r j).length) :
    (padClauseBlock r₀ r j)[i] =
      if i < r₀ then j * (r₀ + 1) + i else if i = r then j * (r₀ + 1) + r₀ else 3 * (r₀ + 1) := by
  have hir : i < r + 1 := by rwa [length_padClauseBlock hr] at hi
  simp only [padClauseBlock]
  by_cases h1 : i < r₀
  · have ha : i < (((List.range r₀).map fun i => j * (r₀ + 1) + i) ++
        List.replicate (r - r₀) (3 * (r₀ + 1))).length := by
      simp only [List.length_append, List.length_map, List.length_range, List.length_replicate]
      omega
    rw [List.getElem_append_left ha,
      List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact h1)]
    simp only [List.getElem_map, List.getElem_range, h1, ↓reduceIte]
  · by_cases h2 : i = r
    · have ha : (((List.range r₀).map fun i => j * (r₀ + 1) + i) ++
          List.replicate (r - r₀) (3 * (r₀ + 1))).length = r := by
        simp only [List.length_append, List.length_map, List.length_range, List.length_replicate]
        omega
      have h1' : ¬ r < r₀ := by omega
      rw [List.getElem_append_right (by omega)]
      simp only [ha, h2, Nat.sub_self, List.getElem_singleton, h1', ↓reduceIte]
    · have ha : i < (((List.range r₀).map fun i => j * (r₀ + 1) + i) ++
          List.replicate (r - r₀) (3 * (r₀ + 1))).length := by
        simp only [List.length_append, List.length_map, List.length_range, List.length_replicate]
        omega
      rw [List.getElem_append_left ha,
        List.getElem_append_right (by simp only [List.length_map, List.length_range]; omega)]
      simp only [List.getElem_replicate, h1, h2, ↓reduceIte]

private theorem code_padClauseOut (r₀ r : ℕ) (hr : r₀ ≤ r) :
    (padClauseOut r₀ r).code =
      ([(.const false, [])],
        padClauseBlock r₀ r 0 ++ padClauseBlock r₀ r 1 ++ padClauseBlock r₀ r 2) := by
  refine Prod.ext rfl ?_
  have hl0 := length_padClauseBlock hr 0
  have hl1 := length_padClauseBlock hr 1
  have hl2 := length_padClauseBlock hr 2
  have hl01 : (padClauseBlock r₀ r 0 ++ padClauseBlock r₀ r 1).length = 2 * (r + 1) := by
    rw [List.length_append, hl0, hl1]
    omega
  have hlen : (padClauseBlock r₀ r 0 ++ padClauseBlock r₀ r 1 ++ padClauseBlock r₀ r 2).length =
      3 * (r + 1) := by
    rw [List.length_append, hl01, hl2]
    omega
  refine List.ext_getElem (by simp only [Circuit.code, List.length_ofFn, hlen]) fun k hk₁ hk₂ => ?_
  simp only [Circuit.code, List.getElem_ofFn, padClauseOut]
  have hk3 : k < 3 * (r + 1) := by simpa only [Circuit.code, List.length_ofFn] using hk₁
  have hdm (j i : ℕ) (hi : i < r + 1) (hk : k = (r + 1) * j + i) :
      k / (r + 1) = j ∧ k % (r + 1) = i :=
    ⟨by rw [hk, Nat.mul_add_div (Nat.succ_pos r), Nat.div_eq_of_lt hi, add_zero],
      by rw [hk, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]⟩
  by_cases h0 : k < r + 1
  · obtain ⟨hd, hm⟩ := hdm 0 k h0 (by omega)
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      getElem_padClauseBlock hr 0 k (by omega)]
    simp only [hd, hm]
    split_ifs <;> rfl
  · by_cases h1 : k < 2 * (r + 1)
    · obtain ⟨hd, hm⟩ := hdm 1 (k - (r + 1)) (by omega) (by omega)
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp only [hl0]
      rw [getElem_padClauseBlock hr 1 (k - (r + 1)) (by omega)]
      simp only [hd, hm]
      split_ifs <;> rfl
    · obtain ⟨hd, hm⟩ := hdm 2 (k - 2 * (r + 1)) (by omega) (by omega)
      rw [List.getElem_append_right (by omega)]
      simp only [hl01]
      rw [getElem_padClauseBlock hr 2 (k - 2 * (r + 1)) (by omega)]
      simp only [hd, hm]
      split_ifs <;> rfl

/-- Pad the variable-address width of a De Morgan clause decoder `D₀` from `r₀` to `r ≥ r₀` at a
cost of one constant-`false` gate. -/
private def padClauseDecoder {q r₀ : ℕ} (D₀ : Circuit Boolean.signature q (3 * (r₀ + 1)))
    (r : ℕ) : Circuit Boolean.signature q (3 * (r + 1)) :=
  (padClauseOut r₀ r).comp D₀

private theorem eval_padClauseOut (r₀ r : ℕ) (x : BitString (3 * (r₀ + 1)))
    (k : Fin (3 * (r + 1))) :
    (padClauseOut r₀ r).eval Boolean.interpretation x k =
      if hi : k.val % (r + 1) < r₀ then
        x ⟨k.val / (r + 1) * (r₀ + 1) + k.val % (r + 1), by
          have hj : k.val / (r + 1) < 3 := Nat.div_lt_of_lt_mul (by omega)
          have := Nat.mul_le_mul_right (r₀ + 1) hj
          rw [Nat.succ_mul] at this
          omega⟩
      else if k.val % (r + 1) = r then
        x ⟨k.val / (r + 1) * (r₀ + 1) + r₀, by
          have hj : k.val / (r + 1) < 3 := Nat.div_lt_of_lt_mul (by omega)
          have := Nat.mul_le_mul_right (r₀ + 1) hj
          rw [Nat.succ_mul] at this
          omega⟩
      else false := by
  dsimp only [Circuit.eval, padClauseOut, Function.comp_apply]
  split_ifs <;> rfl

private theorem eval_toCNF_padClauseDecoder {q r₀ r : ℕ} (hr : r₀ ≤ r)
    (D₀ : Circuit Boolean.signature q (3 * (r₀ + 1))) (a : BitString r → Bool) :
    (SuccinctVerifier.toCNF (padClauseDecoder D₀ r)).eval a =
      (SuccinctVerifier.toCNF D₀).eval (fun y => a (padBitString y)) := by
  rw [Bool.eq_iff_iff, SuccinctVerifier.eval_toCNF_eq_true_iff,
    SuccinctVerifier.eval_toCNF_eq_true_iff]
  refine forall_congr' fun b => ?_
  rw [SuccinctVerifier.eval_clause_eq_true_iff, SuccinctVerifier.eval_clause_eq_true_iff]
  refine exists_congr fun j => ?_
  have haddr : (fun i : Fin r =>
      (padClauseDecoder D₀ r).eval Boolean.interpretation b
        (SuccinctVerifier.addressWire r j i)) =
      padBitString (fun i : Fin r₀ =>
        D₀.eval Boolean.interpretation b (SuccinctVerifier.addressWire r₀ j i)) := by
    funext i
    rw [padClauseDecoder, Circuit.eval_comp, eval_padClauseOut]
    have hd : (SuccinctVerifier.addressWire r j i).val / (r + 1) = j.val := by
      dsimp only [SuccinctVerifier.addressWire]
      rw [Nat.mul_comm j.val (r + 1), Nat.mul_add_div (Nat.succ_pos r),
        Nat.div_eq_of_lt (by omega), add_zero]
    have hm : (SuccinctVerifier.addressWire r j i).val % (r + 1) = i.val := by
      dsimp only [SuccinctVerifier.addressWire]
      rw [Nat.mul_comm j.val (r + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    dsimp only [padBitString]
    split_ifs with h1 h2 h3 h4
    · congr 1
      apply Fin.ext
      dsimp only
      rw [hd, hm]
      rfl
    · omega
    · omega
    · omega
    · omega
    · rfl
  have hsign : (padClauseDecoder D₀ r).eval Boolean.interpretation b
        (SuccinctVerifier.signWire r j) =
      D₀.eval Boolean.interpretation b (SuccinctVerifier.signWire r₀ j) := by
    rw [padClauseDecoder, Circuit.eval_comp, eval_padClauseOut]
    have hd : (SuccinctVerifier.signWire r j).val / (r + 1) = j.val := by
      dsimp only [SuccinctVerifier.signWire]
      rw [Nat.mul_comm j.val (r + 1), Nat.mul_add_div (Nat.succ_pos r),
        Nat.div_eq_of_lt (Nat.lt_succ_self r), add_zero]
    have hm : (SuccinctVerifier.signWire r j).val % (r + 1) = r := by
      dsimp only [SuccinctVerifier.signWire]
      rw [Nat.mul_comm j.val (r + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self r)]
    split_ifs with h1
    · omega
    · congr 1
      apply Fin.ext
      dsimp only
      rw [hd]
      rfl
  rw [haddr, hsign]

private theorem satisfiable_toCNF_padClauseDecoder {q r₀ r : ℕ} (hr : r₀ ≤ r)
    (D₀ : Circuit Boolean.signature q (3 * (r₀ + 1))) :
    (SuccinctVerifier.toCNF (padClauseDecoder D₀ r)).Satisfiable ↔
      (SuccinctVerifier.toCNF D₀).Satisfiable := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨fun y => a (padBitString y), by rwa [← eval_toCNF_padClauseDecoder hr D₀ a]⟩
  · rintro ⟨a₀, ha₀⟩
    refine ⟨fun y => a₀ (fun i => y (Fin.castLE hr i)), ?_⟩
    rw [eval_toCNF_padClauseDecoder hr D₀]
    have heq : (fun y : BitString r₀ => a₀ fun i => padBitString (r := r) y (Fin.castLE hr i)) =
        a₀ := by
      funext y
      congr 1
      funext i
      simp only [padBitString, Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta]
    rwa [heq]

private theorem computableInPolyTime_padClauseBlock {r₀ r : List Bool → ℕ}
    (hr₀ : ComputableInPolyTime r₀ encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary) (j : ℕ) :
    ComputableInPolyTime (fun x => padClauseBlock (r₀ x) (r x) j) encBits (encList encNat) := by
  have h1 : ComputableInPolyTime
      (fun x => (List.range (r₀ x)).map fun i => j * (r₀ x + 1) + i) encBits (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hr₀) ?_
    polytime
  have h2 : ComputableInPolyTime (fun x => List.replicate (r x - r₀ x) (3 * (r₀ x + 1)))
      encBits (encList encNat) := by
    have hsub : ComputableInPolyTime (fun x => r x - r₀ x) encBits encUnary := by fun_prop
    have hval : ComputableInPolyTime (fun x => 3 * (r₀ x + 1)) encBits encNat := by
      have := ComputableInPolyTime.unary_to_binary.comp hr₀
      polytime
    exact ComputableInPolyTime.replicate hsub hval
  have h3 : ComputableInPolyTime (fun x => [j * (r₀ x + 1) + r₀ x]) encBits (encList encNat) := by
    have := ComputableInPolyTime.unary_to_binary.comp hr₀
    polytime
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' h1 h2) h3

/-- Shared reduction-level hard De Morgan witness theorem from a monotone `ACC0Thr.AccThrCircuit`
evaluator family and an exact `ACC0Thr.AccThrCircuit`-SAT decider, retaining the witness-lifting
map from `R.formula x` to `SuccinctVerifier.toCNF (D x)` for easy-witness applications. -/
private theorem exists_hard_deMorgan_witness_for_reduction
    (hSAT : ∀ (d_tot m : ℕ), 0 < m →
      ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∃ (decideSAT : (Σ n, ACC0Thr.AccThrCircuit n 1) → Bool)
          (T : (Σ n, ACC0Thr.AccThrCircuit n 1) → ℕ),
          ComputableInO decideSAT (ACC0Thr.AccThrCircuit.encAccThr 1) encBool T T ∧
          (∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d_tot →
            ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            (decideSAT c = true ↔ ∃ z : BitString c.1, c.2.eval m z 0 = true)) ∧
          ∃ M : ℕ, ∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d_tot →
            ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M)
    {m d : ℕ} (hm2 : 2 ≤ m) {sE : ℕ → ℕ} (hsE_mono : Monotone sE)
    (hEval : ∀ N, ∃ U : ACC0Thr.AccThrCircuit N 1,
      (∀ z, U.eval m z 0 = circuitEvalLanguage.slice N z) ∧
      U.top.depth ≤ d ∧ U.size ≤ sE N ∧
      ∀ g ∈ U.thr, g.weights.length = N ∧
        (∀ w ∈ g.weights, w.natAbs ≤ 2 ^ ACC0Thr.weightBitWidth N) ∧
        g.threshold.natAbs ≤ 2 ^ ACC0Thr.weightBitWidth N)
    {e₀ : ℕ} {H : Set (List Bool)}
    (hH_not_div : H ∉ NTIME encBits fun n => 2 ^ n / (n + 1) ^ (e₀ + 1))
    (R : CookLevin.Quasilinear.PolySuccinctReduction H) :
    ∃ (q r : List Bool → ℕ)
      (D : ∀ x : List Bool, Circuit Boolean.signature (q x) (3 * (r x + 1))) (c r_w : ℕ),
      1 ≤ r_w ∧
      ComputableInPolyTime q encBits encUnary ∧
      ComputableInPolyTime r encBits encUnary ∧
      ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode ∧
      (∀ x, q x ≤ r x) ∧
      (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) ∧
      (∀ x, r x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) ∧
      (∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) ∧
      (∀ x (C : Circuit Boolean.signature (R.variableBits x) 1),
        (R.formula x).eval (fun v => C.eval Boolean.interpretation
          (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) = true →
        ∃ f : BitString (r x) → Bool,
          (SuccinctVerifier.toCNF (D x)).eval f = true ∧
          complexity Boolean.interpretation (single f) ≤ C.size) ∧
      ∀ P_W : ℕ → ℕ,
        let N_qr (n : ℕ) : ℕ := (c + 1) * n + (3 * c + 1)
        let S_D (n : ℕ) : ℕ := c * (n + 1) ^ c + c + 1
        let S_Q (n : ℕ) : ℕ := S_D n + 3 * P_W n + 17
        let L_W (n : ℕ) : ℕ := 70 * (P_W n + 2) * (N_qr n + P_W n + 2)
        let L_E (n : ℕ) : ℕ := ACC0Thr.AccThrCircuit.wireEvaluatorEncBound m sE (N_qr n) (S_Q n)
        (∃ M_bound : ℕ, ∀ n ≥ M_bound, L_W n + L_E n ≤ 2 ^ Nat.nthRoot r_w n) →
        ∀ M : ℕ, ∃ x ∈ H, M ≤ x.length ∧
          ∀ f : BitString (r x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
            P_W x.length < complexity Boolean.interpretation (single f) := by
  set d_tot := d + 6
  obtain ⟨ε, δ, c₀, hε, hεδ, hδ1, hc₀, decideSAT, T_sat, hSAT_O, hSAT_corr, M_sat, hSAT_time⟩ :=
    hSAT d_tot m (by omega)
  obtain ⟨r_w, hrw_pos, hsim⟩ :=
    ACC0Thr.AccThrCircuit.mem_NTIME_of_accThrSAT_verifier d_tot m hε hεδ hδ1 hc₀
      hSAT_O hSAT_corr hSAT_time
  obtain ⟨D₀, hD₀_code, hD₀_eval⟩ := CircuitValue.exists_uniformCircuitFamily
    R.addressBits_polyTime R.clauseBitsWidth_polyTime R.clauseOutputBits_polyTime
  have hD₀_size_pt : ComputableInPolyTime (fun x => (D₀ x).size) encBits encUnary := by
    convert (ComputableInPolyTime.length_list Boolean.encGate).comp hD₀_code.fst' using 1
    exact funext fun x => (Circuit.length_code_fst (D₀ x)).symm
  obtain ⟨cD, kD, hD₀_size⟩ := hD₀_size_pt.polyBounded_length.exists_le
  let q : List Bool → ℕ := R.addressBits
  let r : List Bool → ℕ := fun x => max (R.addressBits x) (R.variableBits x)
  let D : ∀ x : List Bool, Circuit Boolean.signature (q x) (3 * (r x + 1)) :=
    fun x => padClauseDecoder (D₀ x) (r x)
  let c : ℕ := max (5 + R.slack) (max cD kD)
  have hq_pt : ComputableInPolyTime q encBits encUnary := R.addressBits_polyTime
  have hr_pt : ComputableInPolyTime r encBits encUnary := by
    have h1 := R.addressBits_polyTime
    have h2 := R.variableBits_polyTime
    have hle : ComputableInPolyTime (fun x => decide (R.addressBits x ≤ R.variableBits x))
        encBits encBool := ComputableInPolyTime.unary_le.comp (h1.prod h2)
    exact (ComputableInPolyTime.ite_decide hle h2 h1).of_enc_eq fun x => congrArg encUnary <| by
      dsimp only [r]
      by_cases h : R.addressBits x ≤ R.variableBits x
      · simp only [h, ↓reduceIte, max_eq_right h]
      · simp only [h, ↓reduceIte, max_eq_left (Nat.le_of_not_le h)]
  have hD_pt : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode := by
    have hblk0 := computableInPolyTime_padClauseBlock R.variableBits_polyTime hr_pt 0
    have hblk1 := computableInPolyTime_padClauseBlock R.variableBits_polyTime hr_pt 1
    have hblk2 := computableInPolyTime_padClauseBlock R.variableBits_polyTime hr_pt 2
    have hout : ComputableInPolyTime (fun x => (padClauseOut (R.variableBits x) (r x)).code)
        encBits Boolean.encCode := by
      have hg : ComputableInPolyTime
          (fun _ : List Bool => [((Boolean.Op.const false), ([] : List ℕ))])
          encBits (encList Boolean.encGate) := ComputableInPolyTime.const _
      have ho : ComputableInPolyTime
          (fun x => padClauseBlock (R.variableBits x) (r x) 0 ++
            padClauseBlock (R.variableBits x) (r x) 1 ++
            padClauseBlock (R.variableBits x) (r x) 2) encBits (encList encNat) :=
        ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend' hblk0 hblk1) hblk2
      exact (hg.prod ho).of_enc_eq (encD := Boolean.encCode) fun x =>
        congrArg Boolean.encCode (code_padClauseOut (R.variableBits x) (r x) (le_max_right _ _))
    have hcomp := Boolean.computableInPolyTime_compCode
      (ComputableInPolyTime.unary_to_binary.comp hq_pt) hout hD₀_code
    exact hcomp.of_enc_eq fun x => congrArg Boolean.encCode (Boolean.compCode_code _ _).symm
  have hq_le (x : List Bool) : q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c := by
    have := R.addressBits_le x
    have := Nat.mul_le_mul_right (Nat.log 2 (x.length + 2)) (show 5 ≤ c by omega)
    dsimp only [q]
    omega
  have hr_le (x : List Bool) : r x ≤ x.length + c * Nat.log 2 (x.length + 2) + c :=
    max_le (hq_le x) (by
      have := R.variableBits_le x
      have := Nat.mul_le_mul_right (Nat.log 2 (x.length + 2)) (show 5 ≤ c by omega)
      omega)
  have hD_size (x : List Bool) : (D x).size ≤ c * (x.length + 1) ^ c + c + 1 := by
    have hsz : (D x).size = (D₀ x).size + 1 := by
      simp only [D, padClauseDecoder, Circuit.size_comp, padClauseOut]
    have hle : (D₀ x).size ≤ cD * (x.length + 1) ^ kD := by
      simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hD₀_size x
    have hck : cD * (x.length + 1) ^ kD ≤ c * (x.length + 1) ^ c :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    omega
  have hred (x : List Bool) : x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable := by
    dsimp only [D]
    rw [satisfiable_toCNF_padClauseDecoder (le_max_right _ _),
      CookLevin.Quasilinear.satisfiable_toCNF_iff_formula R (hD₀_eval x)]
    exact R.mem_iff x
  have hlift (x : List Bool) (C : Circuit Boolean.signature (R.variableBits x) 1)
      (hC : (R.formula x).eval (fun v => C.eval Boolean.interpretation
        (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) = true) :
      ∃ f : BitString (r x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true ∧
        complexity Boolean.interpretation (single f) ≤ C.size := by
    let C' : Circuit Boolean.signature (r x) 1 :=
      C.comp (Circuit.wiring Boolean.signature (Fin.castLE (le_max_right _ _)))
    refine ⟨fun y => C'.eval Boolean.interpretation y 0, ?_, ?_⟩
    · dsimp only [D]
      rw [eval_toCNF_padClauseDecoder (le_max_right _ _), SuccinctVerifier.eval_toCNF_eq_true_iff]
      refine (CookLevin.Quasilinear.forall_eval_decodeClause_iff R
        (fun b => (D₀ x).eval Boolean.interpretation b) (hD₀_eval x) _).2 ?_
      have heq (y : BitString (R.variableBits x)) :
          C'.eval Boolean.interpretation (padBitString y) 0 =
            C.eval Boolean.interpretation y 0 := by
        simp only [C', Circuit.eval_comp, Circuit.eval_wiring]
        have hsub : (padBitString y ∘
            Fin.castLE (le_max_right (R.addressBits x) (R.variableBits x))) = y := by
          funext i
          simp only [Function.comp_apply, padBitString, Fin.val_castLE, i.isLt,
            ↓reduceDIte, Fin.eta]
        rw [hsub]
      simpa only [heq] using hC
    · refine (complexity_le_of_computes C' fun y => funext fun o => ?_).trans ?_
      · rw [Subsingleton.elim o 0, single_apply]
      · rw [Circuit.size_comp, Circuit.size_wiring, zero_add]
  have hH_not : H ∉ NTIME encBits fun n => ⌊(2 : ℝ) ^ ((n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ)⌋₊ :=
    fun hmem => hH_not_div (NTIME_mono_of_eventually_le
      (eventually_floor_two_pow_sub_rpow_le (lt_trans hε hεδ) (by positivity) (e₀ + 1)) hmem)
  refine ⟨q, r, D, c, r_w, hrw_pos, hq_pt, hr_pt, hD_pt, fun x => le_max_left _ _,
    hq_le, hr_le, hred, hlift, fun P_W hbound M => ?_⟩
  by_contra! hsmall
  let N_qr (n : ℕ) : ℕ := (c + 1) * n + (3 * c + 1)
  let S_D (n : ℕ) : ℕ := c * (n + 1) ^ c + c + 1
  let S_Q (n : ℕ) : ℕ := S_D n + 3 * P_W n + 17
  let L_W (n : ℕ) : ℕ := 70 * (P_W n + 2) * (N_qr n + P_W n + 2)
  let L_E (n : ℕ) : ℕ := ACC0Thr.AccThrCircuit.wireEvaluatorEncBound m sE (N_qr n) (S_Q n)
  obtain ⟨M_bound, hM_bound⟩ := hbound
  refine hH_not (hsim (fun p =>
      ⟨max (q p.1) p.1.length,
        (ACC0Thr.AccThrCircuit.queryCertificate (D p.1) d_tot p.2).padInputs p.1.length⟩)
    c 2 (max M M_bound)
    (ACC0Thr.AccThrCircuit.computableInPolyTime_padQueryCertificate D hq_pt hr_pt hD_pt d_tot)
    (fun x w => (ACC0Thr.AccThrCircuit.depth_padInputs_le _ _).trans
      (ACC0Thr.AccThrCircuit.depth_queryCertificate_le (D x) (by dsimp only [d_tot]; omega) w))
    (fun x _ => ⟨le_max_right _ _, max_le (hq_le x) (by dsimp only; omega)⟩)
    fun x hxM => ?_)
  dsimp only
  rw [ACC0Thr.AccThrCircuit.exists_cert_not_exists_eval_padQueryCertificate_iff]
  refine ⟨fun hxH => ?_, fun ⟨W, _, _, _, _, hsat⟩ => (hred x).2 ⟨_, hsat⟩⟩
  set n := x.length
  have hlog_le : Nat.log 2 (n + 2) ≤ n + 2 := Nat.log_le_self 2 (n + 2)
  have hqx : q x ≤ N_qr n := by
    have h1 := hq_le x
    have h2 := Nat.mul_le_mul_left c hlog_le
    dsimp only [N_qr, n]
    nlinarith
  have hrx : r x ≤ N_qr n := by
    have h1 := hr_le x
    have h2 := Nat.mul_le_mul_left c hlog_le
    dsimp only [N_qr, n]
    nlinarith
  obtain ⟨f, hf_sat, hf_comp⟩ := hsmall x hxH ((le_max_left M M_bound).trans hxM)
  obtain ⟨W, hW_comp, hW_size⟩ := complexity_le_iff.1 hf_comp
  have hW_sat :
      (SuccinctVerifier.toCNF (D x)).eval (fun y => W.eval Boolean.interpretation y 0) = true := by
    have hfun : (fun y : BitString (r x) => W.eval Boolean.interpretation y 0) = f :=
      funext fun y => Circuit.computes_single_iff.mp hW_comp y
    rwa [hfun]
  have hW_len : (Boolean.encCode W.code).length ≤ L_W n := by
    have h1 := Boolean.length_encCode_le W
    have hWle : W.size ≤ P_W n := hW_size
    dsimp only [L_W]
    nlinarith
  set Q := SuccinctVerifier.badClause (D x) W
  have hQ_size : Q.size ≤ S_Q n := by
    have h1 := SuccinctVerifier.size_badClause (D x) W
    have h2 := hD_size x
    have hWle : W.size ≤ P_W x.length := hW_size
    dsimp only [Q, S_Q, S_D, n]
    omega
  obtain ⟨E, hE_eval, hE_depth, hE_len⟩ :=
    ACC0Thr.AccThrCircuit.exists_wireEvaluatorAccThr_of_mono_eval hsE_mono hEval Q
  exact ⟨W, E,
    (ACC0Thr.AccThrCircuit.depth_verifyQuery_le Q E).trans (by dsimp only [d_tot]; omega),
    (Nat.add_le_add hW_len (hE_len.trans
      (ACC0Thr.AccThrCircuit.wireEvaluatorEncBound_mono hsE_mono hqx hQ_size))).trans
      (hM_bound n ((le_max_right M M_bound).trans hxM)),
    hE_eval, hW_sat⟩

/-- **Parameterized De Morgan witness lower bound from a monotone `ACC0Thr.AccThrCircuit`
evaluator family and an exact `ACC0Thr.AccThrCircuit`-SAT decider** ([Williams2014Thr]; cf.
[Williams2014], Theorem 1.2 and Section 5): given a fixed modulus `m ≥ 2`, top depth `d`, and
monotone size bound `sE` for a `weightBitWidth`-bounded `ACC0Thr.AccThrCircuit` family deciding
`circuitEvalLanguage`, together with any bare `MultiTapeTM` `ComputableInO` `2 ^ (n - c₀ * n ^ δ)`
exact `ACC0Thr.AccThrCircuit`-SAT decider, there exist `H ∈ NTIME encBits (2 ^ ·)`, a
polynomial-time uniform quasilinear De Morgan succinct 3-CNF decoder `(q, r, D)` satisfying
`q x ≤ r x`, and an integer root `r_w ≥ 1` such that for every witness-size bound `P_W : ℕ → ℕ`
whose induced certificate encoding length `L_W n + L_E n` is eventually at most
`2 ^ Nat.nthRoot r_w n`, arbitrarily long `x ∈ H` require De Morgan witness circuits of size
strictly greater than `P_W x.length`. -/
theorem exists_hard_deMorgan_witness_of_evalAccThr_family_of_accThrSAT
    (hSAT : ∀ (d_tot m : ℕ), 0 < m →
      ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∃ (decideSAT : (Σ n, ACC0Thr.AccThrCircuit n 1) → Bool)
          (T : (Σ n, ACC0Thr.AccThrCircuit n 1) → ℕ),
          ComputableInO decideSAT (ACC0Thr.AccThrCircuit.encAccThr 1) encBool T T ∧
          (∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d_tot →
            ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            (decideSAT c = true ↔ ∃ z : BitString c.1, c.2.eval m z 0 = true)) ∧
          ∃ M : ℕ, ∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d_tot →
            ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M)
    {m d : ℕ} (hm2 : 2 ≤ m) {sE : ℕ → ℕ} (hsE_mono : Monotone sE)
    (hEval : ∀ N, ∃ U : ACC0Thr.AccThrCircuit N 1,
      (∀ z, U.eval m z 0 = circuitEvalLanguage.slice N z) ∧
      U.top.depth ≤ d ∧ U.size ≤ sE N ∧
      ∀ g ∈ U.thr, g.weights.length = N ∧
        (∀ w ∈ g.weights, w.natAbs ≤ 2 ^ ACC0Thr.weightBitWidth N) ∧
        g.threshold.natAbs ≤ 2 ^ ACC0Thr.weightBitWidth N) :
    ∃ (H : Set (List Bool)) (q r : List Bool → ℕ)
      (D : ∀ x : List Bool, Circuit Boolean.signature (q x) (3 * (r x + 1))) (c r_w : ℕ),
      1 ≤ r_w ∧
      H ∈ NTIME encBits (fun n => 2 ^ n) ∧
      ComputableInPolyTime q encBits encUnary ∧
      ComputableInPolyTime r encBits encUnary ∧
      ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode ∧
      (∀ x, q x ≤ r x) ∧
      (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) ∧
      (∀ x, r x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) ∧
      (∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) ∧
      ∀ P_W : ℕ → ℕ,
        let N_qr (n : ℕ) : ℕ := (c + 1) * n + (3 * c + 1)
        let S_D (n : ℕ) : ℕ := c * (n + 1) ^ c + c + 1
        let S_Q (n : ℕ) : ℕ := S_D n + 3 * P_W n + 17
        let L_W (n : ℕ) : ℕ := 70 * (P_W n + 2) * (N_qr n + P_W n + 2)
        let L_E (n : ℕ) : ℕ := ACC0Thr.AccThrCircuit.wireEvaluatorEncBound m sE (N_qr n) (S_Q n)
        (∃ M_bound : ℕ, ∀ n ≥ M_bound, L_W n + L_E n ≤ 2 ^ Nat.nthRoot r_w n) →
        ∀ M : ℕ, ∃ x ∈ H, M ≤ x.length ∧
          ∀ f : BitString (r x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
            P_W x.length < complexity Boolean.interpretation (single f) := by
  obtain ⟨e₀, he₀⟩ := exists_fineExpLazyDiagonal_mem_NTIME
  obtain ⟨c_diag, hc_diag⟩ := he₀ e₀ le_rfl
  let H := fineExpLazyDiagonal e₀ c_diag
  have hH_mem : H ∈ NTIME encBits (fun n => 2 ^ n) := hc_diag c_diag le_rfl
  obtain ⟨R⟩ := CookLevin.Quasilinear.exists_polySuccinctReduction hH_mem
  obtain ⟨q, r, D, c, r_w, hrw_pos, hq, hr, hD, hqr, hq_le, hr_le, hred, _, hhard⟩ :=
    exists_hard_deMorgan_witness_for_reduction hSAT hm2 hsE_mono hEval
      (fineExpLazyDiagonal_notMem_NTIME e₀ c_diag) R
  exact ⟨H, q, r, D, c, r_w, hrw_pos, hH_mem, hq, hr, hD, hqr, hq_le, hr_le, hred, hhard⟩

/-- Extract a monotone polynomial-size `weightBitWidth`-bounded `ACC0Thr.AccThrCircuit` family for
`circuitEvalLanguage` from `P ⊆ ACC⁰ ∘ THR`. -/
private theorem exists_mono_evalAccThr_of_P_subset_ACC0Thr
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ ACC0Thr) :
    ∃ (m d : ℕ) (sE : ℕ → ℕ), 2 ≤ m ∧ PolynomiallyBounded sE ∧ Monotone sE ∧
      ∀ N, ∃ U : ACC0Thr.AccThrCircuit N 1,
        (∀ z, U.eval m z 0 = circuitEvalLanguage.slice N z) ∧
        U.top.depth ≤ d ∧ U.size ≤ sE N ∧
        ∀ g ∈ U.thr, g.weights.length = N ∧
          (∀ w ∈ g.weights, w.natAbs ≤ 2 ^ ACC0Thr.weightBitWidth N) ∧
          g.threshold.natAbs ≤ 2 ^ ACC0Thr.weightBitWidth N := by
  obtain ⟨m, hm2, hEval_mod⟩ := mem_ACC0Thr_iff.1 (hP circuitEvalLanguage circuitEvalLanguage_mem_P)
  obtain ⟨d, sE_raw, hsE_poly, hU_raw⟩ := mem_AC0ModThr_iff_exists_accThr.1 hEval_mod
  obtain ⟨cE, kE, hsE_le⟩ := polynomiallyBounded_iff_le.1 hsE_poly
  refine ⟨m, d, fun N => cE * (N + 1) ^ kE, hm2, by fun_prop,
    fun _ _ hab => Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) kE),
    fun N => ?_⟩
  obtain ⟨U, hUe, hUd, hUs, hUm⟩ := hU_raw N
  exact ⟨U, hUe, hUd, hUs.trans (hsE_le N), hUm⟩

/-- **Williams's Theorem 1.2 witness-circuit lower bound under `P ⊆ ACC⁰ ∘ THR` and an exact
`ACC0Thr.AccThrCircuit`-SAT decider** ([Williams2014Thr]): if `P ⊆ ACC⁰ ∘ THR` and every constant
top-depth `d_tot` and modulus `m ≥ 2` admits a bare `MultiTapeTM` `ComputableInO`
`2 ^ (n - c₀ * n ^ δ)` exact `ACC0Thr.AccThrCircuit`-SAT decider, then some
`H ∈ NTIME encBits (2 ^ ·)` has a polynomial-time uniform quasilinear De Morgan succinct 3-CNF
decoder `(q, r, D)` with `q x ≤ r x` whose satisfying assignments require superpolynomial De Morgan
circuit complexity. -/
theorem exists_hard_deMorgan_witness_of_P_subset_ACC0Thr_of_accThrSAT
    (hSAT : ∀ (d_tot m : ℕ), 0 < m →
      ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∃ (decideSAT : (Σ n, ACC0Thr.AccThrCircuit n 1) → Bool)
          (T : (Σ n, ACC0Thr.AccThrCircuit n 1) → ℕ),
          ComputableInO decideSAT (ACC0Thr.AccThrCircuit.encAccThr 1) encBool T T ∧
          (∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d_tot →
            ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            (decideSAT c = true ↔ ∃ z : BitString c.1, c.2.eval m z 0 = true)) ∧
          ∃ M : ℕ, ∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d_tot →
            ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M)
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ ACC0Thr) :
    ∃ (H : Set (List Bool)) (q r : List Bool → ℕ)
      (D : ∀ x : List Bool, Circuit Boolean.signature (q x) (3 * (r x + 1))) (c : ℕ),
      H ∈ NTIME encBits (fun n => 2 ^ n) ∧
      ComputableInPolyTime q encBits encUnary ∧
      ComputableInPolyTime r encBits encUnary ∧
      ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode ∧
      (∀ x, q x ≤ r x) ∧
      (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) ∧
      (∀ x, r x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) ∧
      (∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) ∧
      ∀ s : Polynomial ℕ, ∃ x ∈ H,
        ∀ f : BitString (r x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
          s.eval x.length < complexity Boolean.interpretation (single f) := by
  obtain ⟨m, d, sE, hm2, hsE_poly, hsE_mono, hEval⟩ := exists_mono_evalAccThr_of_P_subset_ACC0Thr hP
  obtain ⟨H, q, r, D, c, r_w, hrw_pos, hH_mem, hq, hr, hD, hqr, hq_le, hr_le, hred, hhard⟩ :=
    exists_hard_deMorgan_witness_of_evalAccThr_family_of_accThrSAT hSAT hm2 hsE_mono hEval
  refine ⟨H, q, r, D, c, hH_mem, hq, hr, hD, hqr, hq_le, hr_le, hred, fun s => ?_⟩
  let N_qr (n : ℕ) : ℕ := (c + 1) * n + (3 * c + 1)
  let S_D (n : ℕ) : ℕ := c * (n + 1) ^ c + c + 1
  let P_W (n : ℕ) : ℕ := s.eval n
  let S_Q (n : ℕ) : ℕ := S_D n + 3 * P_W n + 17
  let L_W (n : ℕ) : ℕ := 70 * (P_W n + 2) * (N_qr n + P_W n + 2)
  let L_E (n : ℕ) : ℕ := ACC0Thr.AccThrCircuit.wireEvaluatorEncBound m sE (N_qr n) (S_Q n)
  have hpoly_tot : PolynomiallyBounded (fun n => L_W n + L_E n) := by
    have hps : PolynomiallyBounded P_W := by
      refine polynomiallyBounded_iff_le.2 ⟨s.sum fun _ a => a, s.natDegree, fun n => ?_⟩
      dsimp only [P_W]
      rw [Polynomial.eval_eq_sum]
      calc ∑ e ∈ s.support, s.coeff e * n ^ e
          ≤ ∑ e ∈ s.support, s.coeff e * (n + 1) ^ s.natDegree :=
            Finset.sum_le_sum fun e he => Nat.mul_le_mul_left _
              ((Nat.pow_le_pow_left (Nat.le_succ n) e).trans
                (Nat.pow_le_pow_right (Nat.succ_pos n) (Polynomial.le_natDegree_of_mem_supp e he)))
        _ = (s.sum fun _ a => a) * (n + 1) ^ s.natDegree := by
            rw [← Finset.sum_mul, Polynomial.sum]
    dsimp only [L_W, L_E, ACC0Thr.AccThrCircuit.wireEvaluatorEncBound, S_Q, S_D, N_qr]
    fun_prop
  obtain ⟨C_ew, d_ew, hLEW_le⟩ := polynomiallyBounded_iff_le.1 hpoly_tot
  obtain ⟨M_ew, hM_ew⟩ :=
    eventually_atTop.mp (Nat.eventually_mul_pow_le_two_pow_nthRoot hrw_pos C_ew d_ew)
  obtain ⟨x, hxH, _, hgt⟩ :=
    hhard P_W ⟨M_ew, fun n hn => (hLEW_le n).trans (hM_ew n hn)⟩ 0
  exact ⟨x, hxH, hgt⟩

/-- Pullback of a real-weight linear threshold gate along a literal substitution
`ρ : Fin M → Fin n ⊕ Bool`. -/
theorem ltfEval_substitute {n M : ℕ} (ρ : Fin M → Fin n ⊕ Bool)
    (w : Fin M → ℝ) (θ : ℝ) (x : BitString n) :
    WeightedThreshold.ltfEval w θ (substitute ρ x) =
      WeightedThreshold.ltfEval
        (fun i : Fin n => ∑ j : Fin M, if ρ j = .inl i then w j else 0)
        (θ - ∑ j : Fin M, if ρ j = .inr true then w j else 0) x := by
  dsimp only [WeightedThreshold.ltfEval]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  have hsplit :
      (∑ j : Fin M, w j * ((substitute ρ x j).toNat : ℝ)) =
        (∑ i : Fin n, (∑ j : Fin M, if ρ j = .inl i then w j else 0) * ((x i).toNat : ℝ)) +
          ∑ j : Fin M, if ρ j = .inr true then w j else 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [substitute]
    rcases hρ : ρ j with i | b
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Sum.elim_inl, reduceCtorEq, add_zero]
      · intro i' _ hne
        simp only [Sum.inl.injEq, hne.symm, ↓reduceIte, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i) h
    · cases b <;> simp [Finset.sum_const_zero]
  rw [hsplit]
  constructor <;> intro h <;> linarith

/-- Polynomial padding into subexponential nondeterministic time `NTIME(2 ^ Nat.nthRoot t n)`:
if `A ∈ NTIME(2 ^ n ^ k)` with `1 ≤ k` and `1 ≤ t`, then `polynomialPadded A (t * (k + 1))` lies
in `NTIME(2 ^ Nat.nthRoot t n)`. -/
private theorem polynomialPadded_mem_NTIME_two_pow_nthRoot {A : Set (List Bool)} {t k : ℕ}
    (ht : 1 ≤ t) (hk : 1 ≤ k) (hA : A ∈ NTIME encBits (fun n => 2 ^ n ^ k)) :
    polynomialPadded A (t * (k + 1)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) := by
  classical
  obtain ⟨V, c, hV, hc⟩ := exists_verifier_of_mem_NTIME hA
  let p_exp : ℕ := t * (k + 1) - 1
  have hp_eq : t * (k + 1) = p_exp + 1 := by
    have : 1 ≤ t * (k + 1) := Nat.mul_pos (by omega) (by omega)
    dsimp only [p_exp]
    omega
  let exp (x : List Bool) : ℕ := (undelimit x).length ^ k + (c + 1)
  let guard (x : List Bool) : Bool := decide (((undelimit x).length + 1) ^ (p_exp + 1) ≤ x.length)
  let ℓ (x : List Bool) : ℕ := if guard x then 2 ^ exp x else 0
  let V' (p : List Bool × List Bool) : Bool := if guard p.1 then V (undelimit p.1, p.2) else false
  have hL (m : ℕ) : c * 2 ^ m ^ k + c ≤ 2 ^ (m ^ k + (c + 1)) := by
    have h1 : c * (2 ^ m ^ k + 1) ≤ 2 ^ c * (2 * 2 ^ m ^ k) :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (by have := @Nat.one_le_two_pow (m ^ k); omega)
    have h2 : 2 ^ c * (2 * 2 ^ m ^ k) = 2 ^ (m ^ k + (c + 1)) := by ring
    linarith
  rw [hp_eq, polynomialPadded_eq_setOf_exists (t := fun n => 2 ^ n ^ k)
    (Lc := fun m => 2 ^ (m ^ k + (c + 1))) hc hL]
  have hepoly : ComputableInPolyTime exp encBits encUnary := by
    simp only [exp]
    fun_prop
  obtain ⟨Te, _, hTe, _, heO⟩ := hepoly.exists_computableInO
  obtain ⟨Ce, de, hTe_le⟩ := hTe.exists_le
  have hexp := ComputableInO.unary_two_pow.comp heO
  have hguard := computableInO_polynomialPaddingGuard (p_exp + 1)
  have hℓ := hguard.ite hexp (ComputableInO.const (encIn := encBits) (encMid := encUnary) 0)
  have hpair := (ComputableInO.undelimit.comp (ComputableInO.fst encBits encBits)).prod
    (ComputableInO.snd encBits encBits)
  have hV' := (hguard.comp (ComputableInO.fst encBits encBits)).ite (hV.comp hpair)
    (ComputableInO.const (encIn := encProd encBits encBits) (encMid := encBool) false)
  let Dq : ℕ := de + 2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (Nat.eventually_mul_pow_le_two_pow_nthRoot (by omega : 0 < t) (14 + Ce) Dq)
  let CQ : ℕ := (14 + Ce) * (N₀ + 1) ^ Dq + 1
  have hCQ (n : ℕ) : (14 + Ce) * (n + 1) ^ Dq ≤ CQ * 2 ^ Nat.nthRoot t n := by
    by_cases hn : N₀ ≤ n
    · exact (hN₀ n hn).trans (Nat.le_mul_of_pos_left _ (by dsimp only [CQ]; omega))
    · have h1 : (14 + Ce) * (n + 1) ^ Dq ≤ CQ := by
        have : (n + 1) ^ Dq ≤ (N₀ + 1) ^ Dq := Nat.pow_le_pow_left (by omega) Dq
        dsimp only [CQ]
        nlinarith
      exact h1.trans (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
  refine setOf_exists_mem_NTIME (ℓ := ℓ) (V := V') hℓ hV'
    (C := CQ + 4 ^ (c + 1) + 4 * 2 ^ (c + 1)) fun x w hw => ?_
  simp only [Function.comp_apply, encBits_apply, length_encProd] at hw ⊢
  set n := x.length with hn
  set m := (undelimit x).length with hm
  have hmn : m ≤ n := length_undelimit_le x
  have hQ : (14 + Ce) * (n + 1) ^ Dq ≤ CQ * 2 ^ Nat.nthRoot t n := hCQ n
  have hsq : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hsqD : (n + 1) ^ 2 ≤ (n + 1) ^ Dq :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [Dq]; omega)
  have hTe_b : Te x ≤ Ce * (n + 1) ^ Dq :=
    (hTe_le x).trans (Nat.mul_le_mul_left Ce
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [Dq]; omega)))
  by_cases hg : (m + 1) ^ (p_exp + 1) ≤ n
  · simp only [ℓ, guard, ← hn, ← hm, decide_eq_true_eq, hg, ↓reduceIte] at hw ⊢
    have hroot : (m + 1) ^ (k + 1) ≤ Nat.nthRoot t n := by
      refine (Nat.le_nthRoot_iff (by omega)).2 ?_
      rw [← pow_mul, mul_comm (k + 1) t, hp_eq]
      exact hg
    have hmk : 2 * m ^ k ≤ Nat.nthRoot t n := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · simp [h0, Nat.zero_pow (by omega : 0 < k)]
      · calc 2 * m ^ k ≤ (m + 1) * (m + 1) ^ k :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) k)
          _ = (m + 1) ^ (k + 1) := (pow_succ' _ _).symm
          _ ≤ Nat.nthRoot t n := hroot
    have h2e : 2 ^ exp x ≤ 2 ^ (c + 1) * 2 ^ Nat.nthRoot t n := by
      change 2 ^ (m ^ k + (c + 1)) ≤ _
      rw [pow_add, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h4e : (exp x + 1) * 2 ^ exp x ≤ 4 ^ (c + 1) * 2 ^ Nat.nthRoot t n := by
      have h1 : (exp x + 1) * 2 ^ exp x ≤ 4 ^ exp x := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]
        exact Nat.mul_le_mul_right _ (exp x).lt_two_pow_self
      refine h1.trans ?_
      change 4 ^ (m ^ k + (c + 1)) ≤ _
      rw [pow_add, Nat.mul_comm]
      refine Nat.mul_le_mul_left _ ?_
      calc 4 ^ m ^ k = 2 ^ (2 * m ^ k) := by rw [pow_mul]; norm_num
        _ ≤ 2 ^ Nat.nthRoot t n := Nat.pow_le_pow_right (by norm_num) hmk
    nlinarith [Nat.zero_le (CQ + 4 ^ (c + 1) + 4 * 2 ^ (c + 1))]
  · simp only [ℓ, guard, ← hn, ← hm, decide_eq_true_eq, hg, ↓reduceIte] at hw ⊢
    rw [hw]
    nlinarith [Nat.zero_le ((4 ^ (c + 1) + 4 * 2 ^ (c + 1)) * 2 ^ Nat.nthRoot t n),
      Nat.zero_le (CQ + 4 ^ (c + 1) + 4 * 2 ^ (c + 1))]

/-- **Unconditional polynomial padding transfer for `ACC⁰ ∘ THR`** ([Williams2014Thr]; cf.
[Williams2014], Corollary 1.1): for every `t ≥ 1`, if
`NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) ⊆ ACC⁰ ∘ THR`, then `NEXP encBits ⊆ ACC⁰ ∘ THR`. -/
theorem NEXP_subset_ACC0Thr_of_NTIME_two_pow_nthRoot_subset_ACC0Thr {t : ℕ} (ht : 1 ≤ t)
    (h : ∀ L : Language Bool,
      (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) → L ∈ ACC0Thr) :
    ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ ACC0Thr := by
  intro L hL
  obtain ⟨k, hk⟩ := mem_NEXP_iff.1 hL
  have hk' : (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ n ^ (k + 1)) :=
    NTIME_mono_of_le_mul_add (C := 2) (fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : 2 ^ 0 ^ k ≤ 2 := by
          rcases Nat.eq_zero_or_pos k with rfl | hk0 <;> simp [*]
        omega
      · have : 2 ^ n ^ k ≤ 2 ^ n ^ (k + 1) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hn (by omega))
        omega) hk
  let L_pad : Language Bool := polynomialPadded (L : Set (List Bool)) (t * (k + 2))
  have hLpad_mem : (L_pad : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) :=
    polynomialPadded_mem_NTIME_two_pow_nthRoot ht (by omega) hk'
  let P_pad (n : ℕ) : ℕ := (n + 1) ^ (t * (k + 2))
  let M (n : ℕ) : ℕ := 2 * n + 1 + P_pad n
  let ρ (n : ℕ) : Fin (M n) → Fin n ⊕ Bool := fun j =>
    (frameWiring n (P_pad n) j).elim (appendInputs fun _ => true) .inr
  have hM_poly : PolynomiallyBounded M := by
    dsimp only [M, P_pad]
    fun_prop
  have hslice (n : ℕ) (x : BitString n) : L.slice n x = L_pad.slice (M n) (substitute (ρ n) x) := by
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff]
    have hof : List.ofFn (substitute (ρ n) x) =
        delimit (List.ofFn x) ++ List.replicate (P_pad n) true := by
      dsimp only [ρ]
      rw [substitute_bind, substitute_appendInputs, ofFn_substitute_frameWiring, List.ofFn_const]
    rw [hof]
    exact (delimit_append_replicate_mem_polynomialPadded_iff (by simp [P_pad])).symm
  obtain ⟨m, hm2, d, s, hs, hC⟩ := mem_ACC0Thr_iff.1 (h L_pad hLpad_mem)
  refine mem_ACC0Thr_iff.2 ⟨m, hm2, d + 1, fun n => s (M n) + 2, by fun_prop, fun n => ?_⟩
  obtain ⟨kt, w, θ, U, hUsize, hUdepth, hUeval⟩ := hC (M n)
  let φ : Boolean.signature.Hom Unbounded.extSignature :=
    Unbounded.toExt.comp Unbounded.deMorganToUnbounded
  have hφ : φ.Preserves Boolean.interpretation (Unbounded.extInterpretation (modGate m)) :=
    Signature.Hom.Preserves.comp (Unbounded.preserves_toExt (modGate m))
      Unbounded.preserves_deMorganToUnbounded
  let subC : Circuit Unbounded.extSignature (n + kt) (M n) :=
    ((substituteCircuit (ρ n)).mapOp φ).comp
      (Circuit.wiring Unbounded.extSignature (Fin.castAdd kt))
  let idT : Circuit Unbounded.extSignature (n + kt) kt :=
    Circuit.wiring Unbounded.extSignature (Fin.natAdd n)
  let U' : Circuit Unbounded.extSignature (n + kt) 1 := U.comp (subC.append idT)
  refine ⟨kt, fun j i => ∑ idx : Fin (M n), if ρ n idx = .inl i then w j idx else 0,
    fun j => θ j - ∑ idx : Fin (M n), if ρ n idx = .inr true then w j idx else 0, U', ?_, ?_,
    fun x => ?_⟩
  · dsimp only [U', subC, idT]
    rw [Circuit.size_comp, Circuit.size_append, Circuit.size_comp, Circuit.size_mapOp,
      size_substituteCircuit, Circuit.size_wiring, Circuit.size_wiring]
    omega
  · dsimp only [U']
    have hd_sub : subC.depth ≤ 1 := (Circuit.depth_comp_le _ _).trans (by
      simpa only [Circuit.depth_mapOp, Circuit.depth_wiring, add_zero] using
        depth_substituteCircuit_le (ρ n))
    have hd_app : (subC.append idT).depth ≤ 1 :=
      (Circuit.depth_append_le _ _).trans
        (max_le hd_sub (by simp only [idT, Circuit.depth_wiring, zero_le_one]))
    have hcomp := Circuit.depth_comp_le U (subC.append idT)
    omega
  · dsimp only [U']
    rw [Circuit.eval_comp]
    have hfeed :
        (subC.append idT).eval (Unbounded.extInterpretation (modGate m))
          (Fin.append x fun j =>
            WeightedThreshold.ltfEval
              (fun i => ∑ idx : Fin (M n), if ρ n idx = .inl i then w j idx else 0)
              (θ j - ∑ idx : Fin (M n), if ρ n idx = .inr true then w j idx else 0) x) =
        Fin.append (substitute (ρ n) x) (fun j => WeightedThreshold.ltfEval (w j) (θ j)
          (substitute (ρ n) x)) := by
      rw [Circuit.eval_append]
      congr 1
      · dsimp only [subC]
        rw [Circuit.eval_comp, Circuit.eval_wiring]
        have hcomp (b : Fin kt → Bool) : (Fin.append x b ∘ Fin.castAdd kt) = x :=
          funext fun i => by simp only [Function.comp_apply, Fin.append_left]
        rw [hcomp, Circuit.eval_mapOp (φ := φ) (I := Boolean.interpretation),
          eval_substituteCircuit]
      · dsimp only [idT]
        rw [Circuit.eval_wiring]
        funext j
        simp only [Function.comp_apply, Fin.append_right]
        exact (ltfEval_substitute (ρ n) (w j) (θ j) x).symm
    rw [hfeed, hUeval (substitute (ρ n) x), hslice n x]

/-- **Exact-SAT-to-`NEXP ⊄ ACC⁰ ∘ THR` transfer** ([Williams2014Thr]): given any bare
`MultiTapeTM` `ComputableInO` `2 ^ (n - c₀ * n ^ δ)` exact `ACC0Thr.AccThrCircuit`-SAT decider
for every top depth `d_tot` and modulus `m > 0`, there exists a language in `NEXP encBits` outside
`ACC⁰ ∘ THR`. -/
theorem exists_mem_NEXP_notMem_ACC0Thr_of_accThrSAT
    (hSAT : ∀ (d_tot m : ℕ), 0 < m →
      ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∃ (decideSAT : (Σ n, ACC0Thr.AccThrCircuit n 1) → Bool)
          (T : (Σ n, ACC0Thr.AccThrCircuit n 1) → ℕ),
          ComputableInO decideSAT (ACC0Thr.AccThrCircuit.encAccThr 1) encBool T T ∧
          (∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d_tot →
            ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            (decideSAT c = true ↔ ∃ z : BitString c.1, c.2.eval m z 0 = true)) ∧
          ∃ M : ℕ, ∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d_tot →
            ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ ACC0Thr := by
  by_contra hAll
  push Not at hAll
  have hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ ACC0Thr := fun L hL =>
    hAll L (EXP_subset_NEXP (E_subset_EXP (P_subset_E hL)))
  have hNEXP_PPoly : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly :=
    fun L hL => ACC0Thr_subset_PPoly (hAll L hL)
  obtain ⟨m, d, sE, hm2, hsE_poly, hsE_mono, hEval⟩ := exists_mono_evalAccThr_of_P_subset_ACC0Thr hP
  obtain ⟨e₀, he₀⟩ := exists_fineExpLazyDiagonal_mem_NTIME
  obtain ⟨c_diag, hc_diag⟩ := he₀ e₀ le_rfl
  let H := fineExpLazyDiagonal e₀ c_diag
  obtain ⟨R⟩ := CookLevin.Quasilinear.exists_polySuccinctReduction (hc_diag c_diag le_rfl)
  obtain ⟨q, r, D, c, r_w, hrw_pos, _, _, _, _, _, _, _, hlift, hhard⟩ :=
    exists_hard_deMorgan_witness_for_reduction hSAT hm2 hsE_mono hEval
      (fineExpLazyDiagonal_notMem_NTIME e₀ c_diag) R
  obtain ⟨c_ew, hc_ew⟩ := EasyWitness.succinctWitness_of_NEXP_subset_PPoly hNEXP_PPoly R
  let N_qr (n : ℕ) : ℕ := (c + 1) * n + (3 * c + 1)
  let S_D (n : ℕ) : ℕ := c * (n + 1) ^ c + c + 1
  let P_W (n : ℕ) : ℕ := c_ew * (n + 1) ^ c_ew
  let S_Q (n : ℕ) : ℕ := S_D n + 3 * P_W n + 17
  let L_W (n : ℕ) : ℕ := 70 * (P_W n + 2) * (N_qr n + P_W n + 2)
  let L_E (n : ℕ) : ℕ := ACC0Thr.AccThrCircuit.wireEvaluatorEncBound m sE (N_qr n) (S_Q n)
  have hpoly_tot : PolynomiallyBounded (fun n => L_W n + L_E n) := by
    dsimp only [L_W, L_E, ACC0Thr.AccThrCircuit.wireEvaluatorEncBound, S_Q, S_D, P_W, N_qr]
    fun_prop
  obtain ⟨C_ew, d_ew, hLEW_le⟩ := polynomiallyBounded_iff_le.1 hpoly_tot
  obtain ⟨M_ew, hM_ew⟩ :=
    eventually_atTop.mp (Nat.eventually_mul_pow_le_two_pow_nthRoot hrw_pos C_ew d_ew)
  obtain ⟨x, hxH, _, hgt⟩ := hhard P_W ⟨M_ew, fun n hn => (hLEW_le n).trans (hM_ew n hn)⟩ 0
  obtain ⟨C, hC_size, hC_sat⟩ := hc_ew x hxH
  obtain ⟨f, hf_sat, hf_comp⟩ := hlift x C hC_sat
  exact (not_lt_of_ge (hf_comp.trans hC_size)) (hgt f hf_sat)

/-- **Exact-SAT-to-`NTIME(2 ^ Nat.nthRoot t n) ⊄ ACC⁰ ∘ THR` transfer** ([Williams2014Thr]). -/
theorem exists_mem_NTIME_two_pow_nthRoot_notMem_ACC0Thr_of_accThrSAT {t : ℕ} (ht : 1 ≤ t)
    (hSAT : ∀ (d_tot m : ℕ), 0 < m →
      ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∃ (decideSAT : (Σ n, ACC0Thr.AccThrCircuit n 1) → Bool)
          (T : (Σ n, ACC0Thr.AccThrCircuit n 1) → ℕ),
          ComputableInO decideSAT (ACC0Thr.AccThrCircuit.encAccThr 1) encBool T T ∧
          (∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d_tot →
            ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            (decideSAT c = true ↔ ∃ z : BitString c.1, c.2.eval m z 0 = true)) ∧
          ∃ M : ℕ, ∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d_tot →
            ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M) :
    ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) ∧ L ∉ ACC0Thr := by
  by_contra hAll
  push Not at hAll
  obtain ⟨L, hL_NEXP, hL_not⟩ := exists_mem_NEXP_notMem_ACC0Thr_of_accThrSAT hSAT
  exact hL_not (NEXP_subset_ACC0Thr_of_NTIME_two_pow_nthRoot_subset_ACC0Thr ht hAll L hL_NEXP)

/-- **Exact-SAT-to-`NE ⊄ ACC⁰ ∘ THR` transfer** ([Williams2014Thr]). -/
theorem exists_mem_NE_notMem_ACC0Thr_of_accThrSAT
    (hSAT : ∀ (d_tot m : ℕ), 0 < m →
      ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∃ (decideSAT : (Σ n, ACC0Thr.AccThrCircuit n 1) → Bool)
          (T : (Σ n, ACC0Thr.AccThrCircuit n 1) → ℕ),
          ComputableInO decideSAT (ACC0Thr.AccThrCircuit.encAccThr 1) encBool T T ∧
          (∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d_tot →
            ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            (decideSAT c = true ↔ ∃ z : BitString c.1, c.2.eval m z 0 = true)) ∧
          ∃ M : ℕ, ∀ c : Σ n, ACC0Thr.AccThrCircuit n 1, c.2.top.depth ≤ d_tot →
            ((ACC0Thr.AccThrCircuit.encAccThr 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
            (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NE encBits ∧ L ∉ ACC0Thr := by
  have h1 (n : ℕ) : Nat.nthRoot 1 n = n := by
    have hle : (Nat.nthRoot 1 n) ^ 1 ≤ n := Nat.pow_nthRoot_le (Or.inl (by decide))
    have hlt : n < (Nat.nthRoot 1 n + 1) ^ 1 := Nat.lt_pow_nthRoot_add_one (by decide) n
    rw [pow_one] at hle hlt
    omega
  obtain ⟨L, hL, hnot⟩ := exists_mem_NTIME_two_pow_nthRoot_notMem_ACC0Thr_of_accThrSAT le_rfl hSAT
  have hL1 : (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ (1 * n)) := by
    simpa only [h1, one_mul] using hL
  exact ⟨L, Set.mem_iUnion.2 ⟨1, hL1⟩, hnot⟩

end TransferTheorems

end Cslib.Circuits.Boolean
