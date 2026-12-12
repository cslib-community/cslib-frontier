/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.HofmeisterCompiler
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.WitnessVerifier
import CslibFrontier.Computability.Circuit.Boolean.TC0Wires
import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.ClauseBits
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Reduction
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.WitnessLanguage
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conditional Wire-Evaluator SAT-to-Lower-Bound Bridge for `TC⁰`

This module implements intermediate conditional wire-evaluator SAT-to-lower-bound bridges
(after [Williams2014], July 31, 2012 full version, Section 3, Theorem 3.2, pp. 8, 13, and
Section 5) for constant-depth majority (`Unbounded.extSignature` under `majority`) and
binary-encoded integer-weight threshold (`IntThreshold.signature`) circuits. Discharging the
assumed superpolynomial-savings `TC⁰`-SAT hypotheses remains open; no unconditional `TC⁰` lower
bound or `register_result` entry is claimed.

1. **Gate-consistency + UNSAT verifier (`verifyUnsatDeMorganExt`)**: given a De Morgan verifier
   circuit `Q` and a candidate `TC⁰` wire-evaluator circuit `E` on `q` inputs with `Q.size`
   outputs, builds an `Unbounded.extSignature` circuit of depth `≤ E.depth + 5` that is
   unsatisfiable iff `E` evaluates every gate of `Q` faithfully and `Q` is unsatisfiable.
2. **Conditional `TC⁰`-SAT to `NEXP ⊄ TC⁰` and `E^NP ⊄ TC⁰`**: combines
   `TC0_eq_TC0Wires` (wire-bounded `TC⁰` circuit evaluation), `SymAnd.decodeExtCircuit` and
   `SymAnd.padTo`, `exists_NTIME_two_pow_div_pow_ssubset`, and `EasyWitness` / `E^NP` witness
   circuits (`exists_mem_NEXP_notMem_TC0_of_extMajSAT`, `exists_mem_ENP_notMem_TC0_of_extMajSAT`).
3. **Pullback from constant-depth `IntThreshold`-SAT**: pulls back directly through the
   depth-preserving gate embedding `extToIntThresholdSigma` (`Hofmeister.Encoding`) via
   `lift_superpoly_savings_via_polytime` (without invoking Hofmeister weight reduction), yielding
   `exists_mem_NEXP_notMem_TC0_of_superpoly_intThrSAT` and
   `exists_mem_ENP_notMem_TC0_of_superpoly_intThrSAT`.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.HasSuperpolyExtMajSAT`: constant-depth
  superpolynomial-savings SAT hypothesis for `Unbounded.extSignature` (`majority`) circuits.
* `Cslib.Circuits.Boolean.WeightedThreshold.HasSuperpolyConstDepthIntThrSATDecider`:
  constant-depth superpolynomial-savings SAT hypothesis for binary-encoded `IntThreshold` circuits
  across all constant depths `d : ℕ`.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.exists_mem_NEXP_notMem_TC0_of_extMajSAT`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_mem_ENP_notMem_TC0_of_extMajSAT`:
  conditional wire-evaluator bridges from superpolynomial-savings constant-depth majority-circuit
  SAT to `NEXP ⊄ TC⁰` and `E^NP ⊄ TC⁰`.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_mem_NEXP_notMem_TC0_of_superpoly_intThrSAT`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_mem_ENP_notMem_TC0_of_superpoly_intThrSAT`:
  conditional pullback corollaries from superpolynomial-savings constant-depth `IntThreshold`-SAT
  to `NEXP ⊄ TC⁰` and `E^NP ⊄ TC⁰`.

## References

* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, July 31, 2012 full version, Section 3,
  Theorem 3.2 (pp. 8, 13) and Section 5][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL

/-! ### 1. Constant-depth SAT hypotheses -/

/-- Superpolynomial-savings exact SAT hypothesis across all constant raw depths `d : ℕ` for
`Unbounded.extSignature` circuits under `majority`. -/
@[expose] def HasSuperpolyExtMajSAT : Prop :=
  ∀ d a k : ℕ, ∃ (n₀ : ℕ)
    (decideSAT : (Σ n, Circuit Unbounded.extSignature n 1) → Bool)
    (T S : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ),
    ComputableInO decideSAT (Unbounded.encExtCircuit 1) encBool T S ∧
    (∀ c, n₀ ≤ c.fst → c.snd.depth ≤ d → (Unbounded.encExtCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      (decideSAT c = true ↔ c ∈ SignatureCircuitSAT (Unbounded.extInterpretation majority))) ∧
    ∃ M : ℕ, ∀ c, n₀ ≤ c.fst → c.snd.depth ≤ d →
      (Unbounded.encExtCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      T c ≤ M * (2 ^ c.fst / (c.fst + 1) ^ k) + M

/-- Constant-depth superpolynomial-savings exact SAT hypothesis for binary-encoded `IntThreshold`
circuits across all constant depths `d : ℕ`. -/
@[expose] def HasSuperpolyConstDepthIntThrSATDecider : Prop :=
  ∀ d : ℕ, HasSuperpolyIntThrDepthSATDecider d

/-! ### 2. Gate-consistency + UNSAT verifier over `Unbounded.extSignature` -/

private def extWire3 (i : Fin 3) : Circuit Unbounded.extSignature 3 1 :=
  Circuit.wiring Unbounded.extSignature fun _ => i

private def extNot3 (i : Fin 3) : Circuit Unbounded.extSignature 3 1 :=
  Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) fun _ => i

private def extAnd2 (c₀ c₁ : Circuit Unbounded.extSignature 3 1) :
    Circuit Unbounded.extSignature 3 1 :=
  (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 2)) id).comp (c₀.append c₁)

private def extAnd3 (c₀ c₁ c₂ : Circuit Unbounded.extSignature 3 1) :
    Circuit Unbounded.extSignature 3 1 :=
  (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 3)) id).comp
    ((c₀.append c₁).append c₂)

private def extOr2 (c₀ c₁ : Circuit Unbounded.extSignature 3 1) :
    Circuit Unbounded.extSignature 3 1 :=
  (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 2)) id).comp (c₀.append c₁)

private def extOr3 (c₀ c₁ c₂ : Circuit Unbounded.extSignature 3 1) :
    Circuit Unbounded.extSignature 3 1 :=
  (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 3)) id).comp
    ((c₀.append c₁).append c₂)

private def mismatchGadget : Boolean.Op → Circuit Unbounded.extSignature 3 1
  | .const false => extWire3 0
  | .const true => extNot3 0
  | .not => extOr2 (extAnd2 (extWire3 0) (extWire3 1)) (extAnd2 (extNot3 0) (extNot3 1))
  | .and => extOr3 (extAnd2 (extWire3 0) (extNot3 1)) (extAnd2 (extWire3 0) (extNot3 2))
      (extAnd3 (extNot3 0) (extWire3 1) (extWire3 2))
  | .or => extOr3 (extAnd2 (extNot3 0) (extWire3 1)) (extAnd2 (extNot3 0) (extWire3 2))
      (extAnd3 (extWire3 0) (extNot3 1) (extNot3 2))

private theorem eval_mismatchGadget (g : ∀ k, BooleanFunction k) (op : Boolean.Op)
    (v : BitString 3) :
    (mismatchGadget op).eval (Unbounded.extInterpretation g) v 0 =
      match op with
      | .const b => v 0 != b
      | .not => v 0 != !v 1
      | .and => v 0 != (v 1 && v 2)
      | .or => v 0 != (v 1 || v 2) := by
  have hv : ∃ z a b : Bool, v 0 = z ∧ v 1 = a ∧ v 2 = b := ⟨v 0, v 1, v 2, rfl, rfl, rfl⟩
  obtain ⟨z, a, b, h0, h1, h2⟩ := hv
  cases op with
  | const c =>
    cases c <;> cases z <;> simp [mismatchGadget, extWire3, extNot3, h0]
  | not =>
    cases z <;> cases a <;>
      simp [mismatchGadget, extOr2, extAnd2, extWire3, extNot3, Fin.exists_fin_two,
        Fin.forall_fin_two, Fin.append, Fin.addCases, h0, h1]
  | and =>
    cases z <;> cases a <;> cases b <;>
      simp [mismatchGadget, extOr3, extAnd2, extAnd3, extWire3, extNot3, Fin.exists_fin_succ,
        Fin.forall_fin_succ, Fin.append, Fin.addCases, h0, h1, h2]
  | or =>
    cases z <;> cases a <;> cases b <;>
      simp [mismatchGadget, extOr3, extAnd2, extAnd3, extWire3, extNot3, Fin.exists_fin_succ,
        Fin.forall_fin_succ, Fin.append, Fin.addCases, h0, h1, h2]

private theorem depth_mismatchGadget_le (op : Boolean.Op) : (mismatchGadget op).depth ≤ 3 := by
  rcases op with ⟨_ | _⟩ | _ | _ | _ <;>
    circuit_bound [mismatchGadget, extOr2, extOr3, extAnd2, extAnd3, extWire3, extNot3]

private def wireToFin {n s : ℕ} (w : Wire n s) : Fin (n + s) :=
  ⟨w.toNat, Wire.toNat_lt w⟩

private theorem finAppend_wireToFin {n s : ℕ} (x : BitString n) (e : BitString s) (w : Wire n s) :
    Fin.append x e (wireToFin w) = Wire.elim x e w := by
  cases w with
  | input i =>
    change Fin.append x e (Fin.castAdd s i) = x i
    exact Fin.append_left x e i
  | gate j =>
    change Fin.append x e (Fin.natAdd n j) = e j
    exact Fin.append_right x e j

private def gateMismatchExt {q m : ℕ} (Q : Circuit Boolean.signature q m) (k : Fin Q.size) :
    Circuit Unbounded.extSignature (q + Q.size) 1 :=
  let line := Q.program.lines k
  let w0 : Fin (q + Q.size) :=
    if h : 0 < Boolean.signature.Arity line.op then wireToFin (line.wires ⟨0, h⟩)
    else ⟨0, by have := k.isLt; omega⟩
  let w1 : Fin (q + Q.size) :=
    if h : 1 < Boolean.signature.Arity line.op then wireToFin (line.wires ⟨1, h⟩)
    else ⟨0, by have := k.isLt; omega⟩
  (mismatchGadget line.op).comp
    (Circuit.wiring Unbounded.extSignature fun idx : Fin 3 =>
      match idx.val with
      | 0 => ⟨q + k.val, by omega⟩
      | 1 => w0
      | _ => w1)

private theorem eval_gateMismatchExt (g : ∀ k, BooleanFunction k) {q m : ℕ}
    (Q : Circuit Boolean.signature q m) (k : Fin Q.size) (x : BitString q)
    (e : BitString Q.size) :
    (gateMismatchExt Q k).eval (Unbounded.extInterpretation g) (Fin.append x e) 0 =
      (e k != Boolean.interpretation (Q.program.lines k).op
        fun a => Wire.elim x e ((Q.program.lines k).wires a)) := by
  unfold gateMismatchExt
  rw [Circuit.eval_comp, eval_mismatchGadget]
  simp only [Circuit.eval_wiring, Function.comp_apply]
  have hzk : Fin.append x e ⟨q + k.val, by omega⟩ = e k := by
    simpa [wireToFin, Wire.toNat] using finAppend_wireToFin x e (.gate k)
  cases hline : Q.program.lines k with
  | mk op ws =>
    cases op with
    | const b =>
      simp only [Fin.val_zero, hzk]
      rfl
    | not =>
      have h0 : 0 < Boolean.signature.Arity Boolean.Op.not := by decide
      simp only [Fin.val_zero, Fin.val_one, h0, ↓reduceDIte, hzk, finAppend_wireToFin]
      rfl
    | and =>
      have h0 : 0 < Boolean.signature.Arity Boolean.Op.and := by decide
      have h1 : 1 < Boolean.signature.Arity Boolean.Op.and := by decide
      simp only [Fin.val_zero, Fin.val_one, h0, h1, ↓reduceDIte, hzk, finAppend_wireToFin]
      rfl
    | or =>
      have h0 : 0 < Boolean.signature.Arity Boolean.Op.or := by decide
      have h1 : 1 < Boolean.signature.Arity Boolean.Op.or := by decide
      simp only [Fin.val_zero, Fin.val_one, h0, h1, ↓reduceDIte, hzk, finAppend_wireToFin]
      rfl

private theorem depth_gateMismatchExt_le {q m : ℕ} (Q : Circuit Boolean.signature q m)
    (k : Fin Q.size) : (gateMismatchExt Q k).depth ≤ 3 := by
  have := depth_mismatchGadget_le (Q.program.lines k).op
  circuit_bound [gateMismatchExt]

private def verifyUnsatDeMorganExt {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit Unbounded.extSignature q Q.size) :
    Circuit Unbounded.extSignature q 1 :=
  let allWires : Circuit Unbounded.extSignature q (q + Q.size) :=
    (Circuit.wiring Unbounded.extSignature (id : Fin q → Fin q)).append E
  let mis : Circuit Unbounded.extSignature (q + Q.size) 1 :=
    (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).comp
      (Circuit.pi fun k => gateMismatchExt Q k)
  let out : Circuit Unbounded.extSignature (q + Q.size) 1 :=
    Circuit.wiring Unbounded.extSignature fun _ : Fin 1 => wireToFin (Q.outputs 0)
  (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 2)) id).comp
    ((mis.append out).comp allWires)

private theorem depth_verifyUnsatDeMorganExt_le {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit Unbounded.extSignature q Q.size) :
    (verifyUnsatDeMorganExt Q E).depth ≤ E.depth + 5 := by
  have := depth_gateMismatchExt_le Q
  circuit_bound [verifyUnsatDeMorganExt]

private theorem not_mem_SignatureCircuitSAT_verifyUnsatDeMorganExt_iff (g : ∀ k, BooleanFunction k)
    {q : ℕ} (Q : Circuit Boolean.signature q 1) (E : Circuit Unbounded.extSignature q Q.size) :
    (⟨q, verifyUnsatDeMorganExt Q E⟩ ∉ SignatureCircuitSAT (Unbounded.extInterpretation g)) ↔
      E.eval (Unbounded.extInterpretation g) = Q.program.eval Boolean.interpretation ∧
      ⟨q, Q⟩ ∉ CircuitSAT := by
  set I := Unbounded.extInterpretation g
  have heval (x : BitString q) :
      (verifyUnsatDeMorganExt Q E).eval I x 0 =
        (decide (∃ k : Fin Q.size,
          (E.eval I x k != Boolean.interpretation (Q.program.lines k).op
            fun a => Wire.elim x (E.eval I x) ((Q.program.lines k).wires a)) = true) ||
          Wire.elim x (E.eval I x) (Q.outputs 0)) := by
    set anyMis : BitString 1 :=
      (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).eval I fun j =>
        E.eval I x j != Boolean.interpretation (Q.program.lines j).op
          fun a => Wire.elim x (E.eval I x) ((Q.program.lines j).wires a)
    set outBit : BitString 1 :=
      Fin.append x (E.eval I x) ∘ fun _ : Fin 1 => wireToFin (Q.outputs 0)
    have h0 : Fin.append anyMis outBit 0 =
        decide (∃ k : Fin Q.size,
          (E.eval I x k != Boolean.interpretation (Q.program.lines k).op
            fun a => Wire.elim x (E.eval I x) ((Q.program.lines k).wires a)) = true) := by
      rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl, Fin.append_left]
      simp only [anyMis, I, Circuit.eval_oneGate, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_or, id_eq]
    have h1 : Fin.append anyMis outBit 1 = Wire.elim x (E.eval I x) (Q.outputs 0) := by
      rw [show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl, Fin.append_right]
      exact finAppend_wireToFin _ _ _
    simp only [verifyUnsatDeMorganExt, Circuit.eval_comp, Circuit.eval_append,
      Circuit.eval_pi, Circuit.eval_wiring, Function.comp_id, id_eq, I,
      Circuit.eval_oneGate, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
      eval_gateMismatchExt, Fin.exists_fin_two]
    change decide (Fin.append anyMis outBit 0 = true ∨ Fin.append anyMis outBit 1 = true) = _
    rw [h0, h1]
    cases decide (∃ k : Fin Q.size,
      (E.eval I x k != Boolean.interpretation (Q.program.lines k).op
        fun a => Wire.elim x (E.eval I x) ((Q.program.lines k).wires a)) = true) <;>
      cases Wire.elim x (E.eval I x) (Q.outputs 0) <;> decide
  have h1 : (⟨q, verifyUnsatDeMorganExt Q E⟩ ∉ SignatureCircuitSAT I) ↔
      (∀ x : BitString q, ∀ k : Fin Q.size,
        E.eval I x k = Boolean.interpretation (Q.program.lines k).op
          fun a => Wire.elim x (E.eval I x) ((Q.program.lines k).wires a)) ∧
      (∀ x : BitString q, Wire.elim x (E.eval I x) (Q.outputs 0) = false) := by
    simp only [mem_SignatureCircuitSAT, not_exists, Bool.not_eq_true, heval, Bool.or_eq_false_iff,
      decide_eq_false_iff_not, bne_iff_ne, ne_eq, not_not, forall_and]
  have h2 : (∀ x : BitString q, ∀ k : Fin Q.size,
        E.eval I x k = Boolean.interpretation (Q.program.lines k).op
          fun a => Wire.elim x (E.eval I x) ((Q.program.lines k).wires a)) ↔
      E.eval I = Q.program.eval Boolean.interpretation := by
    refine ⟨fun hall => funext fun x => funext fun k => ?_, fun heq x k => ?_⟩
    · exact congrFun (Q.program.eq_trace_of_forall_gate (I := Boolean.interpretation)
        (v := Wire.elim x (E.eval I x)) (x := x) (fun _ => rfl) (hall x)) (.gate k)
    · rw [heq]
      exact Q.program.trace_gate Boolean.interpretation x k
  rw [h1, h2]
  refine and_congr_right fun heq => ?_
  simp only [mem_CircuitSAT, not_exists, Bool.not_eq_true]
  refine forall_congr' fun x => ?_
  have htr : Wire.elim x (E.eval I x) (Q.outputs 0) = Q.eval Boolean.interpretation x 0 := by
    rw [heq]; rfl
  rw [htr]

/-! ### 3. Raw code builder and `ComputableInPolyTime` for `verifyUnsatDeMorganExt` -/

private def gateMismatchExtCode (q s : ℕ) (g : Boolean.Op × List ℕ) (k : ℕ) :
    List (Unbounded.ExtOp × List ℕ) × List ℕ :=
  Circuit.compCode (q + s) (mismatchGadget g.1).code
    ([], [q + k, g.2.getD 0 0, g.2.getD 1 0])

private theorem code_gateMismatchExt {q m : ℕ}
    (Q : Circuit Boolean.signature q m) (k : Fin Q.size) :
    (gateMismatchExt Q k).code = gateMismatchExtCode q Q.size (Q.program.lines k).code k.val := by
  unfold gateMismatchExt gateMismatchExtCode
  rw [Circuit.code_comp]
  congr 1
  refine Prod.ext rfl ?_
  simp only [Circuit.code, Circuit.wiring, List.ofFn_succ, List.ofFn_zero, Function.comp_apply,
    Wire.toNat_input, Fin.val_zero, Fin.val_succ, Line.code]
  have hw (j : ℕ) : ((if h : j < Boolean.signature.Arity (Q.program.lines k).op then
        wireToFin ((Q.program.lines k).wires ⟨j, h⟩)
        else ⟨0, by have := k.isLt; omega⟩) : Fin (q + Q.size)).val =
      (List.ofFn fun a => ((Q.program.lines k).wires a).toNat).getD j 0 := by
    simp only [wireToFin, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    split_ifs <;> rfl
  exact congrArg (fun a => (q + k.val) :: a)
    (congrArg₂ List.cons (hw 0) (congrArg (fun b => [b]) (hw 1)))

private def verifyUnsatDeMorganExtCode (q : ℕ) (Qcode : List (Boolean.Op × List ℕ) × List ℕ)
    (Ecode : List (Unbounded.ExtOp × List ℕ) × List ℕ) :
    List (Unbounded.ExtOp × List ℕ) × List ℕ :=
  let s := Qcode.1.length
  let allWires := Circuit.appendCode q ([], List.range q) Ecode
  let misBlocks := Qcode.1.zipIdx.map fun p => gateMismatchExtCode q s p.1 p.2
  let mis := Circuit.compCode (q + s) ([(.ac (.or s), List.range s)], [s])
    (Circuit.appendCodes (q + s) misBlocks)
  let out := ([], [Qcode.2.getD 0 0])
  Circuit.compCode q ([(.ac (.or 2), [0, 1])], [2])
    (Circuit.compCode q (Circuit.appendCode (q + s) mis out) allWires)

private theorem code_verifyUnsatDeMorganExt {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit Unbounded.extSignature q Q.size) :
    (verifyUnsatDeMorganExt Q E).code = verifyUnsatDeMorganExtCode q Q.code E.code := by
  unfold verifyUnsatDeMorganExt verifyUnsatDeMorganExtCode
  have hs : Q.code.1.length = Q.size := Circuit.length_code_fst Q
  have hor2 : (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 2)) id).code =
      ([(.ac (.or 2), [0, 1])], [2]) := by
    rw [Circuit.code_oneGate]
    simp [List.ofFn_succ]
  have hors : (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).code =
      ([(.ac (.or Q.size), List.range Q.size)], [Q.size]) := by
    rw [Circuit.code_oneGate]
    refine Prod.ext (congrArg (fun l => [(Unbounded.ExtOp.ac (.or Q.size), l)]) ?_) rfl
    exact List.ext_getElem (by simp) fun i _ _ => by simp
  have hout :
      (Circuit.wiring Unbounded.extSignature fun _ : Fin 1 => wireToFin (Q.outputs 0)).code =
      ([], [Q.code.2.getD 0 0]) := by
    simp [Circuit.code, Circuit.wiring, wireToFin, List.ofFn_succ]
  have hmisBlocks :
      (List.ofFn fun k : Fin Q.size => (gateMismatchExt Q k).code) =
        Q.code.1.zipIdx.map fun p => gateMismatchExtCode q Q.code.1.length p.1 p.2 := by
    refine List.ext_getElem (by simp [hs]) fun i h₁ _ => ?_
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_zipIdx, hs, zero_add]
    rw [code_gateMismatchExt]
    congr 1
    have hget := Q.program.getD_code ⟨i, by simpa using h₁⟩ (.const false, [])
    change _ = (Q.code.1[i]'(by simpa [hs] using h₁))
    rw [← List.getD_eq_getElem _ (.const false, _)]
    exact hget.symm
  rw [Circuit.code_comp, Circuit.code_comp, Circuit.code_append, Circuit.code_append,
    Circuit.code_comp, Circuit.code_pi, Circuit.code_wiring_id, hor2, hors, hout, hmisBlocks, hs]

private theorem cpt_mismatchGadgetCode :
    ComputableInPolyTime (fun op : Boolean.Op => (mismatchGadget op).code)
      Boolean.encOp (Circuit.encCode Unbounded.encExtOp) := by
  have hto : ComputableInPolyTime Boolean.Op.toNat Boolean.encOp encUnary :=
    ComputableInPolyTime.of_eq fun _ => rfl
  let f : ℕ → List (Unbounded.ExtOp × List ℕ) × List ℕ := fun k =>
    if k = 0 then (mismatchGadget (.const false)).code
    else if k = 1 then (mismatchGadget (.const true)).code
    else if k = 2 then (mismatchGadget .not).code
    else if k = 3 then (mismatchGadget .and).code
    else (mismatchGadget .or).code
  have hf : ComputableInPolyTime f encUnary (Circuit.encCode Unbounded.encExtOp) := by
    dsimp only [f]
    polytime
  refine (hf.comp hto).of_enc_eq fun op => congrArg _ ?_
  cases op with
  | const b => cases b <;> rfl
  | not => rfl
  | and => rfl
  | or => rfl

private theorem cpt_verifyUnsatDeMorganExtCode {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {Qcode : α → List (Boolean.Op × List ℕ) × List ℕ}
    {Ecode : α → List (Unbounded.ExtOp × List ℕ) × List ℕ}
    (hq : ComputableInPolyTime q enc encUnary)
    (hQ : ComputableInPolyTime Qcode enc Boolean.encCode)
    (hE : ComputableInPolyTime Ecode enc (Circuit.encCode Unbounded.encExtOp)) :
    ComputableInPolyTime (fun a => verifyUnsatDeMorganExtCode (q a) (Qcode a) (Ecode a))
      enc (Circuit.encCode Unbounded.encExtOp) := by
  open ComputableInPolyTime in
  have hs : ComputableInPolyTime (fun a => (Qcode a).1.length) enc encUnary := by polytime
  have hqs_bin : ComputableInPolyTime (fun a => q a + (Qcode a).1.length) enc encNat := by polytime
  have hq_bin : ComputableInPolyTime q enc encNat := by polytime
  have hrange_q : ComputableInPolyTime (fun a => List.range (q a)) enc (encList encNat) :=
    (range.comp hq).reencodeList unary_to_binary
  have hrange_s : ComputableInPolyTime (fun a => List.range (Qcode a).1.length) enc
      (encList encNat) :=
    (range.comp hs).reencodeList unary_to_binary
  have hallWires := Circuit.computableInPolyTime_appendCode hq_bin
    ((const ([] : List (Unbounded.ExtOp × List ℕ))).prod hrange_q) hE
  have hblk_step : ComputableInPolyTime
      (fun p : α × ((Boolean.Op × List ℕ) × ℕ) =>
        gateMismatchExtCode (q p.1) (Qcode p.1).1.length p.2.1 p.2.2)
      (encProd enc (encProd Boolean.encGate encUnary)) (Circuit.encCode Unbounded.encExtOp) := by
    have hp1 := fst enc (encProd Boolean.encGate encUnary)
    have hp2 := snd enc (encProd Boolean.encGate encUnary)
    have hargs := hp2.fst'.snd'
    have hw_k := unary_to_binary.comp (unary_add' (hq.comp hp1) hp2.snd')
    have hwires :=
      (const (encOut := encList (Circuit.encGate Unbounded.encExtOp))
        ([] : List (Unbounded.ExtOp × List ℕ))).prod
      (hw_k.cons' ((listGetD_binary 0 hargs (const 0)).cons'
        ((listGetD_binary 0 hargs (const 1)).cons' (const []))))
    exact Circuit.computableInPolyTime_compCode (hqs_bin.comp hp1)
      (cpt_mismatchGadgetCode.comp hp2.fst'.fst') hwires
  have hmisBlocks := mapWith hblk_step id' ((zipIdx Boolean.encGate).comp hQ.fst')
  have hor_s := (((Unbounded.computableInPolyTime_extOr.comp hs).prod hrange_s).cons'
    (const [])).prod ((unary_to_binary.comp hs).cons' (const []))
  have hmis := Circuit.computableInPolyTime_compCode hqs_bin hor_s
    (Circuit.computableInPolyTime_appendCodes hqs_bin hmisBlocks)
  have hout :=
    (const (encOut := encList (Circuit.encGate Unbounded.encExtOp))
      ([] : List (Unbounded.ExtOp × List ℕ))).prod
    ((listGetD_binary (encA := encNat) 0 hQ.snd' (const 0)).cons' (const []))
  exact Circuit.computableInPolyTime_compCode hq_bin
    (const ([(Unbounded.ExtOp.ac (.or 2), [0, 1])], [2]))
    (Circuit.computableInPolyTime_compCode hq_bin
      (Circuit.computableInPolyTime_appendCode hqs_bin hmis hout) hallWires)

private def tc0VerifyCircuit (dE : ℕ) {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (s : List Bool → ℕ)
    (p : List Bool × List Bool) : Σ n, Circuit Unbounded.extSignature n 1 :=
  let wW := p.2.take (Boolean.certLength (r p.1) (s p.1))
  let wE := p.2.drop (Boolean.certLength (r p.1) (s p.1))
  let Q := SuccinctVerifier.certificateCircuit (D p.1) (s p.1) wW
  ⟨q p.1,
    match SymAnd.decodeExtCircuit dE (q p.1) Q.size wE with
    | some E => verifyUnsatDeMorganExt Q E
    | none => Unbounded.constCircuit Unbounded.toExt true⟩

private theorem depth_tc0VerifyCircuit_le (dE : ℕ) {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (s : List Bool → ℕ)
    (p : List Bool × List Bool) :
    (tc0VerifyCircuit dE D s p).snd.depth ≤ dE + 5 := by
  unfold tc0VerifyCircuit
  dsimp only
  cases h : SymAnd.decodeExtCircuit dE (q p.1) _ _ with
  | none => exact (Unbounded.depth_constCircuit_le true).trans (by omega)
  | some E =>
    exact (depth_verifyUnsatDeMorganExt_le _ E).trans
      (Nat.add_le_add_right (SymAnd.depth_and_codeLength_of_decodeExtCircuit_eq_some h).1 5)

private theorem computableInPolyTime_tc0VerifyCircuit (dE : ℕ) {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (s : List Bool → ℕ)
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hs : ComputableInPolyTime s encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode) :
    ComputableInPolyTime (tc0VerifyCircuit dE D s)
      (encProd encBits encBits) (Unbounded.encExtCircuit 1) := by
  open ComputableInPolyTime in
  let wW (p : List Bool × List Bool) := p.2.take (Boolean.certLength (r p.1) (s p.1))
  let wE (p : List Bool × List Bool) := p.2.drop (Boolean.certLength (r p.1) (s p.1))
  let Q (p : List Bool × List Bool) := SuccinctVerifier.certificateCircuit (D p.1) (s p.1) (wW p)
  have hcl : ComputableInPolyTime (fun p : List Bool × List Bool =>
      Boolean.certLength (r p.1) (s p.1)) (encProd encBits encBits) encUnary :=
    (show ComputableInPolyTime (fun x => Boolean.certLength (r x) (s x)) encBits encUnary by
      unfold Boolean.certLength; fun_prop).comp (fst encBits encBits)
  have hwW : ComputableInPolyTime wW (encProd encBits encBits) encBits :=
    bitsTakeWithInput (snd encBits encBits) hcl
  have hwE : ComputableInPolyTime wE (encProd encBits encBits) encBits :=
    bitsDropWithInput (snd encBits encBits) hcl
  have hQcode : ComputableInPolyTime (fun p => (Q p).code)
      (encProd encBits encBits) Boolean.encCode :=
    (snd encUnary Boolean.encCode).comp
      (((AlgorithmsToLowerBounds.computableInPolyTime_certificateQuery hq hr hs hD).comp
        ((fst encBits encBits).prod hwW)).of_enc_eq (encD := encProd encUnary Boolean.encCode)
          (g := fun p => (q p.1, (Q p).code)) fun _ => rfl)
  have hq_p := hq.comp (fst encBits encBits)
  have hQsz : ComputableInPolyTime (fun p => (Q p).size) (encProd encBits encBits) encUnary :=
    ((length (enc := Boolean.encGate)).comp hQcode.fst').of_enc_eq fun p =>
      congrArg encUnary (Circuit.length_code_fst (Q p)).symm
  have hEopt := SymAnd.computableInPolyTime_decodeExtCircuitCode hq_p hQsz hwE dE
  have hbadCode : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (Unbounded.constCircuit (n := q p.1) Unbounded.toExt true).code)
      (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp) :=
    (show ComputableInPolyTime (fun p : List Bool × List Bool =>
        ([(Unbounded.ExtOp.ac (.and 0), ([] : List ℕ))], [q p.1]))
        (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp) by
      polytime).of_enc_eq fun p =>
      congrArg _ (by rw [Unbounded.constCircuit, Circuit.code_mapOp, Circuit.code_oneGate]; rfl)
  have hstep := cpt_verifyUnsatDeMorganExtCode
    (hq_p.comp (fst (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp)))
    (hQcode.comp (fst (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp)))
    (snd (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp))
  have hcode : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        ((SymAnd.decodeExtCircuit dE (q p.1) (Q p).size (wE p)).map Circuit.code).elim
          (Unbounded.constCircuit (n := q p.1) Unbounded.toExt true).code
          (fun c => verifyUnsatDeMorganExtCode (q p.1) (Q p).code c))
      (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp) :=
    optionElimWithInput hEopt hbadCode hstep
  refine (hq_p.prod hcode).of_enc_eq fun p => ?_
  rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply]
  congr 1
  refine Prod.ext rfl ?_
  dsimp only [tc0VerifyCircuit]
  cases SymAnd.decodeExtCircuit dE (q p.1) (Q p).size (wE p) with
  | none => rfl
  | some E => exact code_verifyUnsatDeMorganExt (Q p) E

private def padTc0VerifyCircuit (dE : ℕ) {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (s : List Bool → ℕ)
    (p : List Bool × List Bool) : Σ n, Circuit Unbounded.extSignature n 1 :=
  ⟨max p.1.length (q p.1),
    SymAnd.padTo (tc0VerifyCircuit dE D s p).snd (max p.1.length (q p.1))
      (le_max_right p.1.length (q p.1))⟩

private theorem computableInPolyTime_padTc0VerifyCircuit (dE : ℕ) {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (s : List Bool → ℕ)
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hs : ComputableInPolyTime s encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode) :
    ComputableInPolyTime (padTc0VerifyCircuit dE D s)
      (encProd encBits encBits) (Unbounded.encExtCircuit 1) :=
  SymAnd.computableInPolyTime_padTo (fun p => le_max_right p.1.length (q p.1))
    (computableInPolyTime_tc0VerifyCircuit dE D s hq hr hs hD) (by polytime)

/-! ### 4. Wire evaluators and `NTIME(2^n / (n + 1)^k)` simulation -/

private theorem exists_wireEvaluator_and_codeLen {d cE kE : ℕ}
    (hEval : ∀ N, ∃ U : Circuit Unbounded.extSignature N 1,
      U.Computes (Unbounded.extInterpretation majority) (single (circuitEvalLanguage.slice N)) ∧
      U.depth ≤ d ∧ U.size ≤ cE * (N + 1) ^ kE ∧ U.totalFanIn ≤ cE * (N + 1) ^ kE)
    {q : ℕ} (Q : Circuit Boolean.signature q 1) :
    ∃ E : Circuit Unbounded.extSignature q Q.size,
      E.eval (Unbounded.extInterpretation majority) = Q.program.eval Boolean.interpretation ∧
      E.depth ≤ d + 1 ∧
      (Circuit.encCode Unbounded.encExtOp E.code).length ≤
        let S_raw := cE * (q + 124 * (Q.size + 1) * (q + Q.size + 2) + 1) ^ kE + 2
        32 * (Q.size * S_raw + 1) * (q + Q.size * S_raw + 1) * (Q.size * S_raw + Q.size + 1) := by
  set S_raw := cE * (q + 124 * (Q.size + 1) * (q + Q.size + 2) + 1) ^ kE + 2
  have hgate (k : Fin Q.size) :
      ∃ Ek : Circuit Unbounded.extSignature q 1,
        (∀ x, Ek.eval (Unbounded.extInterpretation majority) x 0 =
          Q.program.eval Boolean.interpretation x k) ∧
        Ek.depth ≤ d + 1 ∧ Ek.size ≤ S_raw ∧ Ek.totalFanIn ≤ S_raw := by
    let Qk : Circuit Boolean.signature q 1 := ⟨Q.program, fun _ => .gate k⟩
    have hpre : (evalPrefix Qk).length + q ≤ q + 124 * (Q.size + 1) * (q + Q.size + 2) := by
      have h1 := length_evalPrefix_le_of_le (m := q) (M := q) (R := Q.size) le_rfl Qk le_rfl
      omega
    obtain ⟨U, hUc, hUd, hUs, hUw⟩ := hEval ((evalPrefix Qk).length + q)
    let Hk := hardwirePrefix Unbounded.toExt (evalPrefix Qk) U
    have hUle : cE * ((evalPrefix Qk).length + q + 1) ^ kE ≤
        cE * (q + 124 * (Q.size + 1) * (q + Q.size + 2) + 1) ^ kE := by gcongr
    refine ⟨Hk, fun x => ?_,
      (depth_hardwirePrefix_le Unbounded.toExt (evalPrefix Qk) U).trans (by omega),
      (size_hardwirePrefix Unbounded.toExt (evalPrefix Qk) U).trans_le
        (by dsimp only [S_raw]; omega),
      (totalFanIn_hardwirePrefix Unbounded.toExt (evalPrefix Qk) U).trans_le
        (by dsimp only [S_raw]; omega)⟩
    have hlen_app : (evalPrefix Qk ++ List.ofFn x).length = (evalPrefix Qk).length + q := by
      simp [List.length_append, List.length_ofFn]
    have h2 := congrFun (eval_hardwirePrefix (φ := Unbounded.toExt)
      (I := Unbounded.extInterpretation majority) (evalPrefix Qk) U x) 0
    rw [h2, congrFun (hUc _) 0]
    simp only [single_apply, Language.slice]
    classical
    rw [Bool.eq_iff_iff, decide_eq_true_eq, BitString.ofFn_ofList hlen_app,
      mem_circuitEvalLanguage_evalPrefix]
    rfl
  choose Ek hEk_eval hEk_depth hEk_size hEk_wires using hgate
  let E : Circuit Unbounded.extSignature q Q.size := Circuit.pi Ek
  have hE_size : E.size ≤ Q.size * S_raw := by
    rw [Circuit.size_pi]
    simpa [smul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ (fun k => (Ek k).size) S_raw
      fun k _ => hEk_size k
  have hE_wires : E.totalFanIn ≤ Q.size * S_raw := by
    rw [Circuit.totalFanIn, Circuit.cost_program_pi]
    change ∑ k : Fin Q.size, (Ek k).totalFanIn ≤ Q.size * S_raw
    simpa [smul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ (fun k => (Ek k).totalFanIn)
      S_raw fun k _ => hEk_wires k
  have harity (k : Fin E.size) :
      Unbounded.extSignature.Arity (E.program.lines k).op ≤ E.totalFanIn := by
    rw [Circuit.totalFanIn, Program.cost_eq_sum]
    exact Finset.single_le_sum (f := fun j : Fin E.size =>
      Unbounded.extSignature.Arity (E.program.lines j).op)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  refine ⟨E, funext fun x => funext fun k => ?_, Circuit.depth_pi_le Ek hEk_depth, ?_⟩
  · rw [Circuit.eval_pi]
    exact hEk_eval k x
  refine (Unbounded.length_encCode_le_of_arity_le E (fun k => (harity k).trans hE_wires)).trans ?_
  dsimp only
  gcongr

private theorem two_pow_div_quasilinear_le (c s k_t : ℕ) :
    ∃ (N₀ C : ℕ), ∀ n ≥ N₀, ∀ m : ℕ, m ≤ n + c * Nat.log 2 (n + 2) + s →
      2 ^ m / (m + 1) ^ (k_t + c) ≤ C * (2 ^ n / (n + 1) ^ k_t) + C := by
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (Nat.eventually_mul_add_one_pow_le_pow_div 1 k_t 2 one_lt_two (by norm_num))
  refine ⟨N₁, 2 ^ s * 3 ^ c * 2 ^ k_t + 1, fun n hn m hm => ?_⟩
  by_cases hhalf : m ≤ n / 2
  · have hpow : (n + 1) ^ k_t ≤ 2 ^ (n / 2) := by simpa only [one_mul] using hN₁ n hn
    have hle1 : 2 ^ m ≤ 2 ^ n / (n + 1) ^ k_t := by
      refine (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos n))).2 ?_
      calc 2 ^ m * (n + 1) ^ k_t ≤ 2 ^ (n / 2) * 2 ^ (n / 2) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hhalf) hpow
        _ = 2 ^ (n / 2 + n / 2) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle3 : 2 ^ n / (n + 1) ^ k_t ≤
        (2 ^ s * 3 ^ c * 2 ^ k_t + 1) * (2 ^ n / (n + 1) ^ k_t) +
          (2 ^ s * 3 ^ c * 2 ^ k_t + 1) := by
      rw [add_mul, one_mul]
      omega
    exact ((Nat.div_le_self _ _).trans hle1).trans hle3
  · have hlog : 2 ^ Nat.log 2 (n + 2) ≤ 3 * (m + 1) :=
      (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
    have h2m : 2 ^ m ≤ (m + 1) ^ c * ((2 ^ s * 3 ^ c) * 2 ^ n) := by
      calc 2 ^ m ≤ 2 ^ (n + c * Nat.log 2 (n + 2) + s) := Nat.pow_le_pow_right (by norm_num) hm
        _ = 2 ^ s * (2 ^ Nat.log 2 (n + 2)) ^ c * 2 ^ n := by
            rw [pow_add, pow_add, pow_mul]
            ring
        _ ≤ 2 ^ s * (3 * (m + 1)) ^ c * 2 ^ n := by gcongr
        _ = (m + 1) ^ c * ((2 ^ s * 3 ^ c) * 2 ^ n) := by
            rw [mul_pow]
            ring
    have hstep1 : 2 ^ m / (m + 1) ^ (k_t + c) ≤ ((2 ^ s * 3 ^ c) * 2 ^ n) / (m + 1) ^ k_t := by
      rw [pow_add, mul_comm ((m + 1) ^ k_t), ← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right ((Nat.div_le_iff_le_mul_add_pred
        (Nat.pow_pos (Nat.succ_pos m))).2 (h2m.trans (Nat.le_add_right _ _)))
    have hdiv_le : ((2 ^ s * 3 ^ c) * 2 ^ n) / (m + 1) ^ k_t ≤
        (2 ^ s * 3 ^ c * 2 ^ k_t) * (2 ^ n / (n + 1) ^ k_t) + (2 ^ s * 3 ^ c * 2 ^ k_t) := by
      have hdm : 2 ^ n ≤ (n + 1) ^ k_t * (2 ^ n / (n + 1) ^ k_t) + (n + 1) ^ k_t := by
        have := Nat.div_add_mod (2 ^ n) ((n + 1) ^ k_t)
        have := Nat.mod_lt (2 ^ n) (show 0 < (n + 1) ^ k_t from Nat.pow_pos (Nat.succ_pos n))
        omega
      have hnk : (n + 1) ^ k_t ≤ 2 ^ k_t * (m + 1) ^ k_t := by
        simpa only [mul_pow] using Nat.pow_le_pow_left (show n + 1 ≤ 2 * (m + 1) by omega) k_t
      have hnum : (2 ^ s * 3 ^ c) * 2 ^ n ≤
          (m + 1) ^ k_t * ((2 ^ s * 3 ^ c * 2 ^ k_t) * (2 ^ n / (n + 1) ^ k_t) +
            (2 ^ s * 3 ^ c * 2 ^ k_t)) := by
        calc (2 ^ s * 3 ^ c) * 2 ^ n
            ≤ (2 ^ s * 3 ^ c) * ((n + 1) ^ k_t * (2 ^ n / (n + 1) ^ k_t) + (n + 1) ^ k_t) :=
              Nat.mul_le_mul_left _ hdm
          _ = (2 ^ s * 3 ^ c) * (n + 1) ^ k_t * (2 ^ n / (n + 1) ^ k_t + 1) := by ring
          _ ≤ (2 ^ s * 3 ^ c) * (2 ^ k_t * (m + 1) ^ k_t) * (2 ^ n / (n + 1) ^ k_t + 1) := by gcongr
          _ = (m + 1) ^ k_t * ((2 ^ s * 3 ^ c * 2 ^ k_t) * (2 ^ n / (n + 1) ^ k_t) +
                (2 ^ s * 3 ^ c * 2 ^ k_t)) := by ring
      exact (Nat.div_le_iff_le_mul_add_pred (Nat.pow_pos (Nat.succ_pos m))).2
        (hnum.trans (Nat.le_add_right _ _))
    refine (hstep1.trans hdiv_le).trans ?_
    rw [add_mul, one_mul]
    exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_succ _)

private theorem exists_pair_encLen_bound {ℓ : List Bool → ℕ}
    (hℓ_pt : ComputableInPolyTime ℓ encBits encUnary) :
    ∃ cP eP : ℕ, ∀ x w : List Bool, w.length = ℓ x →
      (encProd encBits encBits (x, w)).length + 1 ≤ cP * (x.length + 1) ^ eP := by
  obtain ⟨cℓ, eℓ, hℓ_le⟩ := hℓ_pt.polyBounded_length.exists_le
  refine ⟨2 + cℓ + 2, eℓ + 1, fun x w hw => ?_⟩
  have hℓn : ℓ x ≤ cℓ * (x.length + 1) ^ (eℓ + 1) :=
    (by simpa [encUnary_apply] using hℓ_le x : ℓ x ≤ cℓ * (x.length + 1) ^ eℓ).trans
      (Nat.mul_le_mul_left cℓ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ eℓ)))
  have hpow2 : x.length + 1 ≤ (x.length + 1) ^ (eℓ + 1) := by
    simpa [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.succ_pos eℓ)
  have h1 : (encProd encBits encBits (x, w)).length = 2 * x.length + 1 + ℓ x := by
    simp [encProd_apply, length_delimit, hw]
  nlinarith

private theorem poly_le_of_pair_encLen {ℓ : List Bool → ℕ} {cP eP cT eT : ℕ}
    (hpair : ∀ x w : List Bool, w.length = ℓ x →
      (encProd encBits encBits (x, w)).length + 1 ≤ cP * (x.length + 1) ^ eP)
    {T' : List Bool × List Bool → ℕ}
    (hT : ∀ p, T' p ≤ cT * ((encProd encBits encBits p).length + 1) ^ eT)
    {x w : List Bool} (hw : w.length = ℓ x) :
    T' (x, w) ≤ (cT * cP ^ eT) * (x.length + 1) ^ (eT * eP) := by
  have h1 := (hT (x, w)).trans <|
    Nat.mul_le_mul_left cT (Nat.pow_le_pow_left (hpair x w hw) eT)
  rwa [mul_pow, ← pow_mul, ← mul_assoc, mul_comm eP eT] at h1

private theorem exists_verif_time_const_bound {k_t N₀ M_sat C_ql cP eP cTℓ eTℓ cTc eTc cTB eTB : ℕ}
    {ℓ Tℓ : List Bool → ℕ} {Tc Tsh TB T_sat_g : List Bool × List Bool → ℕ}
    (hpair : ∀ x w : List Bool, w.length = ℓ x →
      (encProd encBits encBits (x, w)).length + 1 ≤ cP * (x.length + 1) ^ eP)
    (hTℓ : ∀ x : List Bool, Tℓ x ≤ cTℓ * (x.length + 1) ^ eTℓ)
    (hTc : ∀ p, Tc p ≤ cTc * ((encProd encBits encBits p).length + 1) ^ eTc)
    (hTB : ∀ p, TB p ≤ cTB * ((encProd encBits encBits p).length + 1) ^ eTB)
    (hsat : ∀ x w, w.length = ℓ x → N₀ ≤ x.length →
      T_sat_g (x, w) ≤ M_sat * (C_ql * (2 ^ x.length / (x.length + 1) ^ k_t) + C_ql) + M_sat) :
    ∃ C_tot : ℕ, ∀ x w, w.length = ℓ x →
      x.length + Tℓ x +
        (Tc (x, w) + if decide (x.length < N₀) = true then Tsh (x, w)
          else TB (x, w) + T_sat_g (x, w)) ≤
      C_tot * (2 ^ x.length / (x.length + 1) ^ k_t) + C_tot := by
  classical
  let e_ov : ℕ := max 1 (max eTℓ (max (eTc * eP) (eTB * eP)))
  let c_ov : ℕ := 1 + cTℓ + cTc * cP ^ eTc + cTB * cP ^ eTB
  obtain ⟨N_ov, hNov⟩ := Filter.eventually_atTop.mp
    (Nat.eventually_mul_add_one_pow_le_pow c_ov (e_ov + k_t) one_lt_two)
  let N_big : ℕ := max N₀ N_ov
  let vTime (p : List Bool × List Bool) : ℕ :=
    Tc p + if decide (p.1.length < N₀) = true then Tsh p else TB p + T_sat_g p
  let B_fin : ℕ := (List.finite_length_lt Bool N_big).toFinset.sup fun x =>
    (List.finite_length_eq Bool (ℓ x)).toFinset.sup fun w => x.length + Tℓ x + vTime (x, w)
  let C_tot : ℕ := max (1 + M_sat * C_ql) (max B_fin (M_sat * C_ql + M_sat))
  refine ⟨C_tot, fun x w hw => ?_⟩
  change x.length + Tℓ x + vTime (x, w) ≤ C_tot * (2 ^ x.length / (x.length + 1) ^ k_t) + C_tot
  by_cases hltB : x.length < N_big
  · exact (((Finset.le_sup (f := fun w' => x.length + Tℓ x + vTime (x, w'))
      (by simpa using hw)).trans (Finset.le_sup (f := fun y =>
        (List.finite_length_eq Bool (ℓ y)).toFinset.sup fun w' =>
          y.length + Tℓ y + vTime (y, w')) (by simpa using hltB))).trans
      ((le_max_left _ _).trans (le_max_right _ _))).trans (Nat.le_add_left _ _)
  · have hgeB : N_big ≤ x.length := Nat.le_of_not_lt hltB
    have hge0 : N₀ ≤ x.length := (le_max_left _ _).trans hgeB
    have hp (e : ℕ) (he : e ≤ e_ov) : (x.length + 1) ^ e ≤ (x.length + 1) ^ e_ov :=
      Nat.pow_le_pow_right (Nat.succ_pos _) he
    have h0 : x.length ≤ (x.length + 1) ^ e_ov :=
      (Nat.le_succ _).trans (by simpa [pow_one] using hp 1 (by omega))
    have h1 := (hTℓ x).trans (Nat.mul_le_mul_left cTℓ (hp eTℓ (by omega)))
    have h2 := (poly_le_of_pair_encLen hpair hTc hw).trans (Nat.mul_le_mul_left _ (hp _ (by omega)))
    have h3 := (poly_le_of_pair_encLen hpair hTB hw).trans (Nat.mul_le_mul_left _ (hp _ (by omega)))
    have hov : x.length + Tℓ x + (Tc (x, w) + TB (x, w)) ≤ c_ov * (x.length + 1) ^ e_ov := by
      dsimp only [c_ov]
      nlinarith
    have hdom : c_ov * (x.length + 1) ^ e_ov ≤ 2 ^ x.length / (x.length + 1) ^ k_t :=
      (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos _))).2
        (by rw [mul_assoc, ← pow_add]; exact hNov x.length ((le_max_right _ _).trans hgeB))
    have hts := hsat x w hw hge0
    simp only [vTime, decide_eq_false (Nat.not_lt.mpr hge0), Bool.false_eq_true, ↓reduceIte]
    have hC1 : 1 + M_sat * C_ql ≤ C_tot := le_max_left _ _
    have hC2 : M_sat * C_ql + M_sat ≤ C_tot := (le_max_right _ _).trans (le_max_right _ _)
    nlinarith only [hov.trans hdom, hts, hC1, hC2]

private theorem mem_NTIME_two_pow_div_pow_of_unsat
    (hSAT : HasSuperpolyExtMajSAT) (k_t d_max c_ql s_ql : ℕ)
    {H : Set (List Bool)} {ℓ : List Bool → ℕ}
    {g : List Bool × List Bool → Σ n, Circuit Unbounded.extSignature n 1}
    (hℓ_pt : ComputableInPolyTime ℓ encBits encUnary)
    (hg_pt : ComputableInPolyTime g (encProd encBits encBits) (Unbounded.encExtCircuit 1))
    (hdepth : ∀ p, (g p).snd.depth ≤ d_max)
    (hn_le : ∀ p, p.1.length ≤ (g p).fst)
    (hql_vars : ∀ p, (g p).fst ≤ p.1.length + c_ql * Nat.log 2 (p.1.length + 2) + s_ql)
    (hH : ∀ x, x ∈ H ↔ ∃ w : List Bool, w.length = ℓ x ∧
      g (x, w) ∉ SignatureCircuitSAT (Unbounded.extInterpretation majority)) :
    H ∈ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ k_t) := by
  classical
  obtain ⟨Tℓ, _, hTℓ_poly, _, hℓO⟩ := hℓ_pt.exists_computableInO
  obtain ⟨TB, _, hTB_poly, _, hBO⟩ := hg_pt.exists_computableInO
  obtain ⟨cL, eL, hlen_out⟩ := hg_pt.polyBounded_length.exists_le
  obtain ⟨cTℓ, eTℓ, hTℓ_le⟩ := hTℓ_poly.exists_le
  obtain ⟨cTB, eTB, hTB_le⟩ := hTB_poly.exists_le
  obtain ⟨cP, eP, hpair_len⟩ := exists_pair_encLen_bound hℓ_pt
  let a_enc : ℕ := eL * eP + 1
  let n_enc : ℕ := max 1 (cL * cP ^ eL)
  have hlen_g_pow (x w : List Bool) (hw : w.length = ℓ x) (hx : n_enc ≤ x.length) :
      (Unbounded.encExtCircuit 1 (g (x, w))).length ≤ ((g (x, w)).fst + 1) ^ a_enc :=
    (poly_le_of_pair_encLen hpair_len hlen_out hw).trans <|
      (Nat.mul_le_mul_right _ (by omega : cL * cP ^ eL ≤ x.length + 1)).trans <|
        (pow_succ' _ _).symm.trans_le
          (Nat.pow_le_pow_left (Nat.add_le_add_right (hn_le (x, w)) 1) _)
  obtain ⟨n_sat, decideSAT, T_sat, _, hSATO, hSAT_spec, M_sat, hSAT_time⟩ :=
    hSAT d_max a_enc (k_t + c_ql)
  obtain ⟨N_ql, C_ql, hql⟩ := two_pow_div_quasilinear_le c_ql s_ql k_t
  let N₀ : ℕ := max n_enc (max n_sat N_ql)
  obtain ⟨decShort, hdecShort_pt, hdecShort_spec⟩ := Cslib.Complexity.mem_P.mp
    (((List.finite_length_lt Bool N₀).inter_of_left H).mem_P (enc := encBits))
  obtain ⟨Tsh, _, _, _, hshO⟩ :=
    (hdecShort_pt.comp (ComputableInPolyTime.fst encBits encBits)).exists_computableInO
  obtain ⟨Tc, _, hTc_poly, _, hcO⟩ := (show ComputableInPolyTime
    (fun p : List Bool × List Bool => decide (p.1.length < N₀))
    (encProd encBits encBits) encBool by polytime).exists_computableInO
  obtain ⟨cTc, eTc, hTc_le⟩ := hTc_poly.exists_le
  let V : List Bool × List Bool → Bool := fun p =>
    if decide (p.1.length < N₀) then decShort p.1 else !decideSAT (g p)
  rw [show H = {x : List Bool | ∃ w : List Bool, w.length = ℓ x ∧ V (x, w) = true} by
    ext x
    by_cases hlt : x.length < N₀
    · simp only [Set.mem_ofPred_eq, V, decide_eq_true hlt, ↓reduceIte, ← hdecShort_spec,
        Set.mem_inter_iff]
      exact ⟨fun hx => ⟨List.replicate (ℓ x) false, List.length_replicate, hlt, hx⟩,
        fun ⟨_, _, _, h⟩ => h⟩
    · have hge : N₀ ≤ x.length := Nat.le_of_not_lt hlt
      simp only [Set.mem_ofPred_eq, V, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte,
        Bool.not_eq_true', hH x]
      refine exists_congr fun w => and_congr_right fun hw => ?_
      have hxn : x.length ≤ (g (x, w)).fst := hn_le (x, w)
      rw [Bool.eq_false_iff, ne_eq, hSAT_spec (g (x, w)) (by omega)
        (hdepth (x, w)) (hlen_g_pow x w hw (by omega))]]
  simp only [encBits_apply] at hTℓ_le
  obtain ⟨C_tot, hC_tot⟩ := exists_verif_time_const_bound (k_t := k_t) (N₀ := N₀) (Tsh := Tsh)
    (T_sat_g := fun p => T_sat (g p)) hpair_len hTℓ_le hTc_le hTB_le
    (fun x w hw hge0 =>
      have hxn : x.length ≤ (g (x, w)).fst := hn_le (x, w)
      (hSAT_time (g (x, w)) (by omega) (hdepth (x, w))
        (hlen_g_pow x w hw (by omega))).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left M_sat
          (hql x.length (by omega) _ (hql_vars (x, w)))) M_sat))
  exact setOf_exists_mem_NTIME (C := C_tot) hℓO (hcO.ite hshO (hSATO.comp hBO).not') hC_tot

private def wireEvalNq (slack n : ℕ) : ℕ :=
  (6 + slack) * (n + 1) + 10

private def wireEvalSQ (cD kD cW kW n : ℕ) : ℕ :=
  cD * (n + 1) ^ kD + 3 * (cW * (n + 1) ^ kW) + 17

private def wireEvalSraw (slack cD kD cW kW cE kE n : ℕ) : ℕ :=
  let N_q := wireEvalNq slack n
  let S_Q := wireEvalSQ cD kD cW kW n
  cE * (N_q + 124 * (S_Q + 1) * (N_q + S_Q + 2) + 1) ^ kE + 2

private def wireEvalCodeBound (slack cD kD cW kW cE kE n : ℕ) : ℕ :=
  let N_q := wireEvalNq slack n
  let S_Q := wireEvalSQ cD kD cW kW n
  let S_raw := wireEvalSraw slack cD kD cW kW cE kE n
  32 * (S_Q * S_raw + 1) * (N_q + S_Q * S_raw + 1) * (S_Q * S_raw + S_Q + 1)

private theorem cpt_wireEvalCodeBound (slack cD kD cW kW cE kE : ℕ) :
    ComputableInPolyTime (wireEvalCodeBound slack cD kD cW kW cE kE) encUnary encUnary := by
  have hNq : ComputableInPolyTime (wireEvalNq slack) encUnary encUnary := by
    unfold wireEvalNq
    polytime
  have hSQ : ComputableInPolyTime (wireEvalSQ cD kD cW kW) encUnary encUnary := by
    unfold wireEvalSQ
    polytime
  have hSraw : ComputableInPolyTime (wireEvalSraw slack cD kD cW kW cE kE) encUnary encUnary := by
    unfold wireEvalSraw
    polytime
  unfold wireEvalCodeBound
  polytime

private theorem mem_iff_exists_padTc0VerifyCircuit_unsat
    {dE cE kE cD kD cW kW : ℕ} {H : Set (List Bool)}
    (R : CookLevin.Quasilinear.PolySuccinctReduction H)
    (D : ∀ x, Circuit Boolean.signature (R.addressBits x) (3 * (R.variableBits x + 1)))
    (hD_eval : ∀ x (b : BitString (R.addressBits x)) (w : Fin (3 * (R.variableBits x + 1))),
      (D x).eval Boolean.interpretation b w =
        (CookLevin.Quasilinear.clauseOutputBits (R.variableBits x)
          (R.clause (x, Cslib.BitString.binaryValue (List.ofFn b)))).getD w false)
    (hDsize_le : ∀ x, (D x).size ≤ cD * (x.length + 1) ^ kD)
    (hEval : ∀ N, ∃ U : Circuit Unbounded.extSignature N 1,
      U.Computes (Unbounded.extInterpretation majority) (single (circuitEvalLanguage.slice N)) ∧
      U.depth ≤ dE ∧ U.size ≤ cE * (N + 1) ^ kE ∧ U.totalFanIn ≤ cE * (N + 1) ^ kE)
    (hW_poly : ∀ x ∈ H, ∃ W : Circuit Boolean.signature (R.variableBits x) 1,
      W.size ≤ cW * (x.length + 1) ^ kW ∧
      (R.formula x).eval (fun v => W.eval Boolean.interpretation
        (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) = true)
    (x : List Bool) :
    let s_cap : List Bool → ℕ := fun y => cW * (y.length + 1) ^ kW
    let L_E := wireEvalCodeBound R.slack cD kD cW kW cE kE x.length
    x ∈ H ↔ ∃ w : List Bool,
      w.length = Boolean.certLength (R.variableBits x) (s_cap x) + (2 * L_E + 1) ∧
      padTc0VerifyCircuit (dE + 1) D s_cap (x, w) ∉
        SignatureCircuitSAT (Unbounded.extInterpretation majority) := by
  dsimp only
  set s_cap : List Bool → ℕ := fun y => cW * (y.length + 1) ^ kW
  set L_E := wireEvalCodeBound R.slack cD kD cW kW cE kE x.length
  have hpad_iff (w : List Bool) := SymAnd.padTo_mem_SignatureCircuitSAT_iff majority
    (tc0VerifyCircuit (dE + 1) D s_cap (x, w)).snd (max x.length (R.addressBits x))
    (le_max_right x.length (R.addressBits x))
  constructor
  · intro hx
    obtain ⟨W, hW_sz, hW_sat⟩ := hW_poly x hx
    let wW := Boolean.certificate (R.variableBits x) (s_cap x) W.code.1 (W.outputs 0).toNat
    have hwW_len : wW.length = Boolean.certLength (R.variableBits x) (s_cap x) :=
      Boolean.length_certificate_code W hW_sz
    set Q := SuccinctVerifier.certificateCircuit (D x) (s_cap x) wW with hQ_def
    have hQ_unsat : (⟨R.addressBits x, Q⟩ : Σ n, Circuit Boolean.signature n 1) ∉ CircuitSAT :=
      (SuccinctVerifier.not_mem_CircuitSAT_certificateCircuit_iff (D x) (s_cap x) wW).2
        ⟨W, by simpa using SuccinctVerifier.decodeCertificate_certificate_append W hW_sz [],
          (SuccinctVerifier.eval_toCNF_eq_true_iff (D x) _).2 <|
            (CookLevin.Quasilinear.forall_eval_decodeClause_iff R
              (fun b => (D x).eval Boolean.interpretation b) (hD_eval x) _).2 hW_sat⟩
    have hQ_sz : Q.size ≤ wireEvalSQ cD kD cW kW x.length := by
      have := SuccinctVerifier.size_certificateCircuit_le (D x) (s_cap x) wW
      have := hDsize_le x
      dsimp only [Q, wireEvalSQ, s_cap] at *
      omega
    obtain ⟨E, hE_eval, hE_depth, hE_len⟩ := exists_wireEvaluator_and_codeLen hEval Q
    have hE_len_le : (Circuit.encCode Unbounded.encExtOp E.code).length ≤ L_E := by
      have hq_le : R.addressBits x ≤ wireEvalNq R.slack x.length := by
        have := Nat.log_le_self 2 (x.length + 2)
        have := R.addressBits_le x
        dsimp only [wireEvalNq]
        nlinarith
      refine hE_len.trans ?_
      dsimp only [L_E, wireEvalCodeBound, wireEvalSraw]
      gcongr
    let wE_core := delimit (Circuit.encCode Unbounded.encExtOp E.code)
    have hwE_core_le : wE_core.length ≤ 2 * L_E + 1 := by enc_len [wE_core] at hE_len_le ⊢
    let pad := List.replicate (2 * L_E + 1 - wE_core.length) false
    have hw_len : (wW ++ (wE_core ++ pad)).length =
        Boolean.certLength (R.variableBits x) (s_cap x) + (2 * L_E + 1) := by
      simp only [List.length_append, List.length_replicate, hwW_len, pad]
      omega
    refine ⟨wW ++ (wE_core ++ pad), hw_len, ?_⟩
    rw [padTc0VerifyCircuit, hpad_iff]
    dsimp only [tc0VerifyCircuit]
    rw [← hwW_len, List.take_left, List.drop_left, ← hQ_def,
      SymAnd.decodeExtCircuit_delimit_append E hE_depth pad]
    exact (not_mem_SignatureCircuitSAT_verifyUnsatDeMorganExt_iff majority Q E).2
      ⟨hE_eval, hQ_unsat⟩
  · rintro ⟨w, -, hunsat⟩
    rw [padTc0VerifyCircuit, hpad_iff w] at hunsat
    simp only [tc0VerifyCircuit] at hunsat
    set wW := w.take (Boolean.certLength (R.variableBits x) (s_cap x))
    set Q := SuccinctVerifier.certificateCircuit (D x) (s_cap x) wW
    cases hdecE : SymAnd.decodeExtCircuit (dE + 1) (R.addressBits x) Q.size
        (w.drop (Boolean.certLength (R.variableBits x) (s_cap x))) with
    | none =>
      rw [hdecE] at hunsat
      exact False.elim (hunsat ⟨fun _ => false, by simp⟩)
    | some E =>
      rw [hdecE] at hunsat
      obtain ⟨W, -, hW_cnf⟩ := (SuccinctVerifier.not_mem_CircuitSAT_certificateCircuit_iff
        (D x) (s_cap x) wW).1
        ((not_mem_SignatureCircuitSAT_verifyUnsatDeMorganExt_iff majority Q E).1 hunsat).2
      exact (R.mem_iff x).2
        ((CookLevin.Quasilinear.satisfiable_toCNF_iff_formula R (hD_eval x)).1 ⟨_, hW_cnf⟩)

private theorem mem_NTIME_two_pow_div_pow_of_polyWitness
    (hSAT : HasSuperpolyExtMajSAT) (k_t : ℕ)
    (hEval_tc0 : circuitEvalLanguage ∈ TC0)
    {H : Set (List Bool)} (R : CookLevin.Quasilinear.PolySuccinctReduction H)
    {cW kW : ℕ}
    (hW_poly : ∀ x ∈ H, ∃ W : Circuit Boolean.signature (R.variableBits x) 1,
      W.size ≤ cW * (x.length + 1) ^ kW ∧
      (R.formula x).eval (fun v => W.eval Boolean.interpretation
        (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) = true) :
    H ∈ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ k_t) := by
  classical
  obtain ⟨dE, sE, hsE, hU_raw⟩ := TC0_eq_TC0Wires ▸ hEval_tc0
  obtain ⟨cE, kE, hsE_le⟩ := polynomiallyBounded_iff_le.1 hsE
  obtain ⟨D, hD_pt, hD_eval⟩ := CircuitValue.exists_uniformCircuitFamily
    R.addressBits_polyTime R.clauseBitsWidth_polyTime R.clauseOutputBits_polyTime
  obtain ⟨cD, kD, hDsize_le⟩ :=
    (((ComputableInPolyTime.length (enc := Boolean.encGate)).comp hD_pt.fst').of_enc_eq fun x =>
      congrArg encUnary (Circuit.length_code_fst (D x)).symm).polyBounded_length.exists_le
  let s_cap : List Bool → ℕ := fun x => cW * (x.length + 1) ^ kW
  have hs_cap_pt : ComputableInPolyTime s_cap encBits encUnary := by
    dsimp only [s_cap]
    polytime
  let ℓ : List Bool → ℕ := fun x =>
    Boolean.certLength (R.variableBits x) (s_cap x) +
      (2 * wireEvalCodeBound R.slack cD kD cW kW cE kE x.length + 1)
  have hℓ_pt : ComputableInPolyTime ℓ encBits encUnary := by
    have _ := R.variableBits_polyTime
    have _ := cpt_wireEvalCodeBound R.slack cD kD cW kW cE kE
    dsimp only [ℓ, Boolean.certLength]
    polytime
  exact mem_NTIME_two_pow_div_pow_of_unsat hSAT k_t (dE + 1 + 5) 5 R.slack hℓ_pt
    (computableInPolyTime_padTc0VerifyCircuit (dE + 1) D s_cap
      R.addressBits_polyTime R.variableBits_polyTime hs_cap_pt hD_pt)
    (fun p => (SymAnd.depth_padTo_le _ _ _).trans (depth_tc0VerifyCircuit_le (dE + 1) D s_cap p))
    (fun p => le_max_left _ _)
    (fun p => max_le (by omega) (R.addressBits_le p.1))
    (mem_iff_exists_padTc0VerifyCircuit_unsat R D hD_eval
      (fun x => by simpa [encUnary_apply] using hDsize_le x)
      (fun N => let ⟨U, h1, h2, h3, h4⟩ := hU_raw N
        ⟨U, h1, h2, h3.trans (hsE_le N), h4.trans (hsE_le N)⟩)
      hW_poly)

/-! ### 5. `NEXP ⊄ TC⁰` and `E^NP ⊄ TC⁰` from constant-depth `majority` / `IntThreshold`-SAT -/

/-- **Conditional `TC⁰` lower-bound transfer for `NEXP`** (wire-evaluator SAT-to-lower-bound step
after [Williams2014], July 31, 2012 full version, Section 3, Theorem 3.2, pp. 8, 13): assuming a
superpolynomial-savings exact SAT algorithm across constant-depth `Unbounded.extSignature`
(`majority`) circuits (`HasSuperpolyExtMajSAT`, which remains open), `NEXP ⊄ TC⁰`. No
unconditional `TC⁰` separation is claimed. -/
theorem exists_mem_NEXP_notMem_TC0_of_extMajSAT (hSAT : HasSuperpolyExtMajSAT) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ TC0 := by
  by_contra h
  push Not at h
  have hPPoly : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly :=
    fun L hL => NC_subset_PPoly 1 (TC0_subset_NC_one (h L hL))
  have hEval_tc0 : circuitEvalLanguage ∈ TC0 :=
    h circuitEvalLanguage (EXP_subset_NEXP (P_subset_EXP circuitEvalLanguage_mem_P))
  obtain ⟨k_t, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  obtain ⟨H, hH_in, hH_out⟩ := Set.exists_of_ssubset hss
  obtain ⟨R⟩ := CookLevin.Quasilinear.exists_polySuccinctReduction hH_in
  obtain ⟨cW, hW⟩ := EasyWitness.succinctWitness_of_NEXP_subset_PPoly hPPoly R
  exact hH_out (mem_NTIME_two_pow_div_pow_of_polyWitness hSAT k_t hEval_tc0 R hW)

/-- **Conditional `TC⁰` lower-bound transfer for `E^NP`** (wire-evaluator SAT-to-lower-bound step
after [Williams2014], July 31, 2012 full version, Section 3, Theorem 3.2, pp. 8, 13, and Section 5):
assuming `HasSuperpolyExtMajSAT` (which remains open), `E^NP ⊄ TC⁰`. No unconditional `TC⁰`
separation is claimed. -/
theorem exists_mem_ENP_notMem_TC0_of_extMajSAT (hSAT : HasSuperpolyExtMajSAT) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧ L ∉ TC0 := by
  classical
  by_contra h
  push Not at h
  have hEval_tc0 : circuitEvalLanguage ∈ TC0 :=
    h circuitEvalLanguage (NP_subset_ENP (P_subset_NP circuitEvalLanguage_mem_P))
  obtain ⟨k_t, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  obtain ⟨H, hH_in, hH_out⟩ := Set.exists_of_ssubset hss
  obtain ⟨R⟩ := CookLevin.Quasilinear.exists_polySuccinctReduction hH_in
  have hW_PPoly : R.witnessLanguage ∈ PPoly :=
    NC_subset_PPoly 1 (TC0_subset_NC_one (h R.witnessLanguage R.witnessLanguage_mem_ENP))
  obtain ⟨C, p, hp, hC⟩ := mem_PPoly_iff_exists_circuits.1 hW_PPoly
  obtain ⟨cp, kp, hp_le⟩ := polynomiallyBounded_iff_le.1 hp
  let M_len : ℕ := 8 + R.slack + 12
  refine hH_out (mem_NTIME_two_pow_div_pow_of_polyWitness hSAT k_t hEval_tc0 R
    (cW := 2 + cp * M_len ^ kp) (kW := kp) fun x hx => ?_)
  let W : Circuit Boolean.signature (R.variableBits x) 1 :=
    Boolean.prefixCircuit (delimit x) (C ((delimit x).length + R.variableBits x))
  have hlen_sum : (delimit x).length + R.variableBits x + 1 ≤ M_len * (x.length + 1) := by
    have := Nat.log_le_self 2 (x.length + 2)
    have := R.variableBits_le x
    rw [length_delimit]
    dsimp only [M_len]
    nlinarith
  have hW_sz : W.size ≤ (2 + cp * M_len ^ kp) * (x.length + 1) ^ kp := by
    have hpos : 1 ≤ (x.length + 1) ^ kp := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc W.size = 2 + (C ((delimit x).length + R.variableBits x)).size :=
          Boolean.size_prefixCircuit _ _
      _ ≤ 2 + p ((delimit x).length + R.variableBits x) := Nat.add_le_add_left (hC _).1 2
      _ ≤ 2 + cp * ((delimit x).length + R.variableBits x + 1) ^ kp :=
          Nat.add_le_add_left (hp_le _) 2
      _ ≤ 2 + cp * (M_len * (x.length + 1)) ^ kp :=
          Nat.add_le_add_left (Nat.mul_le_mul_left cp (Nat.pow_le_pow_left hlen_sum kp)) 2
      _ = 2 + (cp * M_len ^ kp) * (x.length + 1) ^ kp := by rw [mul_pow, mul_assoc]
      _ ≤ (2 + cp * M_len ^ kp) * (x.length + 1) ^ kp := by rw [add_mul]; nlinarith
  refine ⟨W, hW_sz, R.eval_formula_of_agree_witnessBit hx
    (f := fun bv => W.eval Boolean.interpretation bv 0) fun bv => ?_⟩
  have happ : List.ofFn (Fin.append (fun i : Fin (delimit x).length => (delimit x)[i.val]) bv) =
      delimit x ++ List.ofFn bv := by
    rw [List.ofFn_fin_append, List.ofFn_getElem]
  dsimp only [W]
  rw [Boolean.eval_prefixCircuit, congrFun ((hC _).2 _) 0]
  simp only [single_apply, Language.slice, happ, decide_eq_true_eq]
  exact R.delimit_append_mem_witnessLanguage_iff x bv

private theorem hasSuperpolyExtMajSAT_of_intThr
    (hSAT : HasSuperpolyConstDepthIntThrSATDecider) :
    HasSuperpolyExtMajSAT := fun d =>
  lift_superpoly_savings_via_polytime
    (encG := encBool) (sizeA := Sigma.fst) (sizeB := Sigma.fst)
    (P := fun c : Σ n, Circuit Unbounded.extSignature n 1 => c.snd.depth ≤ d)
    (Q := fun b : Σ n, Circuit IntThreshold.signature n 1 => b.snd.depth ≤ d)
    (SpecA := fun c res =>
      res = true ↔ c ∈ SignatureCircuitSAT (Unbounded.extInterpretation majority))
    (SpecB := fun b res => res = true ↔ b ∈ SignatureCircuitSAT IntThreshold.interpretation)
    computableInPolyTime_extToIntThresholdSigma (fun _ => rfl)
    (fun c hd => by simpa only [extToIntThresholdSigma, depth_extToIntThresholdCircuit] using hd)
    (fun c res _ hiff => by
      rw [hiff]
      simp only [mem_SignatureCircuitSAT, extToIntThresholdSigma, eval_extToIntThresholdCircuit])
    (hSAT d)

/-- **Conditional `TC⁰` lower-bound transfer for `NEXP` from `IntThreshold`-SAT** (pullback
corollary of `exists_mem_NEXP_notMem_TC0_of_extMajSAT` via the depth-preserving gate embedding
`extToIntThresholdSigma` and `lift_superpoly_savings_via_polytime`, without invoking Hofmeister
weight reduction; after [Williams2014], July 31, 2012 full version, Section 3, Theorem 3.2,
pp. 8, 13): assuming `HasSuperpolyConstDepthIntThrSATDecider` (which remains open), `NEXP ⊄ TC⁰`.
No unconditional `TC⁰` separation is claimed. -/
theorem exists_mem_NEXP_notMem_TC0_of_superpoly_intThrSAT
    (hSAT : HasSuperpolyConstDepthIntThrSATDecider) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ TC0 :=
  exists_mem_NEXP_notMem_TC0_of_extMajSAT (hasSuperpolyExtMajSAT_of_intThr hSAT)

/-- **Conditional `TC⁰` lower-bound transfer for `E^NP` from `IntThreshold`-SAT** (pullback
corollary of `exists_mem_ENP_notMem_TC0_of_extMajSAT` via the depth-preserving gate embedding
`extToIntThresholdSigma` and `lift_superpoly_savings_via_polytime`, without invoking Hofmeister
weight reduction; after [Williams2014], July 31, 2012 full version, Section 3, Theorem 3.2,
pp. 8, 13, and Section 5): assuming `HasSuperpolyConstDepthIntThrSATDecider` (which remains open),
`E^NP ⊄ TC⁰`. No unconditional `TC⁰` separation is claimed. -/
theorem exists_mem_ENP_notMem_TC0_of_superpoly_intThrSAT
    (hSAT : HasSuperpolyConstDepthIntThrSATDecider) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧ L ∉ TC0 :=
  exists_mem_ENP_notMem_TC0_of_extMajSAT (hasSuperpolyExtMajSAT_of_intThr hSAT)

/-! ### 6. Inline boundary witnesses for `verifyUnsatDeMorganExt` -/

-- Concrete UNSAT witness (faithful evaluator on `x ∧ ¬x`) and SAT rejection witnesses
-- (lying wire evaluator on UNSAT `x ∧ ¬x`, and faithful evaluator on SAT `¬x`).
private example :
    let qUnsat : Circuit Boolean.signature 1 1 :=
      (Circuit.oneGate (σ := Boolean.signature) .and id).comp
        ((Circuit.wiring Boolean.signature (fun _ : Fin 1 => (0 : Fin 1))).append
          (Circuit.oneGate (σ := Boolean.signature) .not (fun _ => 0)))
    let eFaithful : Circuit Unbounded.extSignature 1 qUnsat.size :=
      (Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) (fun _ => 0)).append
        (Unbounded.constCircuit Unbounded.toExt false)
    let eLying : Circuit Unbounded.extSignature 1 qUnsat.size :=
      (Unbounded.constCircuit Unbounded.toExt false).append
        (Unbounded.constCircuit Unbounded.toExt false)
    let qSat : Circuit Boolean.signature 1 1 :=
      Circuit.oneGate (σ := Boolean.signature) .not (fun _ => 0)
    let eSatFaithful : Circuit Unbounded.extSignature 1 qSat.size :=
      Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) (fun _ => 0)
    (⟨1, verifyUnsatDeMorganExt qUnsat eFaithful⟩ ∉
      SignatureCircuitSAT (Unbounded.extInterpretation majority)) ∧
    (⟨1, verifyUnsatDeMorganExt qUnsat eLying⟩ ∈
      SignatureCircuitSAT (Unbounded.extInterpretation majority)) ∧
    (⟨1, verifyUnsatDeMorganExt qSat eSatFaithful⟩ ∈
      SignatureCircuitSAT (Unbounded.extInterpretation majority)) := by
  dsimp only
  set qUnsat : Circuit Boolean.signature 1 1 :=
    (Circuit.oneGate (σ := Boolean.signature) .and id).comp
      ((Circuit.wiring Boolean.signature (fun _ : Fin 1 => (0 : Fin 1))).append
        (Circuit.oneGate (σ := Boolean.signature) .not (fun _ => 0)))
  set eFaithful : Circuit Unbounded.extSignature 1 qUnsat.size :=
    (Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) (fun _ => 0)).append
      (Unbounded.constCircuit Unbounded.toExt false)
  set eLying : Circuit Unbounded.extSignature 1 qUnsat.size :=
    (Unbounded.constCircuit Unbounded.toExt false).append
      (Unbounded.constCircuit Unbounded.toExt false)
  set qSat : Circuit Boolean.signature 1 1 :=
    Circuit.oneGate (σ := Boolean.signature) .not (fun _ => 0)
  set eSatFaithful : Circuit Unbounded.extSignature 1 qSat.size :=
    Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) (fun _ => 0)
  refine ⟨?_, ?_, ?_⟩
  · rw [not_mem_SignatureCircuitSAT_verifyUnsatDeMorganExt_iff]
    refine ⟨funext fun x => funext fun k => ?_, ?_⟩
    · have hxeq : x = fun _ => x 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hxeq]
      cases x 0 <;> fin_cases k <;> decide
    · rw [mem_CircuitSAT]
      rintro ⟨x, hx⟩
      have hxeq : x = fun _ => x 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hxeq] at hx
      cases hb : x 0 <;> (rw [hb] at hx; revert hx; decide)
  · by_contra hnot
    have heq := (not_mem_SignatureCircuitSAT_verifyUnsatDeMorganExt_iff majority qUnsat eLying).1
      hnot |>.1
    have h0 := congrFun (congrFun heq (fun _ => false)) ⟨0, by decide⟩
    revert h0
    decide
  · by_contra hnot
    have hunsat :=
      ((not_mem_SignatureCircuitSAT_verifyUnsatDeMorganExt_iff majority qSat eSatFaithful).1 hnot).2
    exact hunsat ⟨fun _ => false, by decide⟩

end Cslib.Circuits.Boolean.WeightedThreshold
