/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Circuit.Boolean.OpValue
public import CslibFrontier.Computability.Circuit.Encoding.Check
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.Classes.EXP.Decidable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# The succinct circuit value problem (`SuccinctCVP`)

An instance of the *succinct circuit value problem* (`Cslib.Complexity.SuccinctCVPInstance`)
describes an acyclic De Morgan Boolean circuit on `2 ^ numBits` gates (numbered
`0, …, 2 ^ numBits - 1`) via a compact De Morgan circuit code with `numBits` input wires and
`3 + 2 * numBits` output wires. On the `numBits`-bit low-bit-first encoding of a gate index
`i < 2 ^ numBits`, the succinct circuit outputs a 3-bit low-bit-first operation tag decoded via
`Cslib.Complexity.SuccinctCVPInstance.decodeOp` (`0` = `false`, `1` = `true`, `2` = `not`,
`3` = `and`, `4` = `or`, matching `Cslib.Circuits.Boolean.Op.toNat`), followed by two
`numBits`-bit low-bit-first predecessor gate indices `pred1` and `pred2`.

An instance is well formed (`Cslib.Complexity.SuccinctCVPInstance.WellFormed`) when `code` is a
valid De Morgan circuit code with arity `numBits` and `3 + 2 * numBits` outputs (`codeValid`) and
every gate `i < 2 ^ numBits` has a valid tag `< 5` and active predecessor indices `< i`
(`gateValid`). Well-formed instances expand to a zero-input single-output De Morgan circuit
(`Cslib.Complexity.SuccinctCVPInstance.toCircuit`) agreeing with bottom-up recursion (`evalGate`).

`Cslib.Complexity.SuccinctCVP` lies in `E` (`Cslib.Complexity.SuccinctCVP.mem_E`), and hence in
`EXP` (`Cslib.Complexity.SuccinctCVP.mem_EXP`), by unary padding to `2 ^ numBits` and bottom-up
evaluation. `EXP`-hardness and `EXP`-completeness are proved in
`CslibFrontier/Computability/Complexity/Problems/SuccinctCircuitValue/Completeness.lean`.

Background on succinct circuit representations and their complexity is given in
[GalperinWigderson1983], [PapadimitriouYannakakis1986], and [BalcazarLozanoToran1992]
(bibliographic context only; primary texts were not inspected locally, so no theorem locators are
attributed).

## Main definitions

* `Cslib.Complexity.SuccinctCVPInstance`, `Cslib.Complexity.encSuccinctCVP`: succinct circuit value
  instances and their binary encoding (`numBits` in unary, `code` via `Boolean.encCode`).
* `Cslib.Complexity.SuccinctCVPInstance.decodeOp`, `.gateBits`, `.gateOpTag`, `.gatePred1`,
  `.gatePred2`, `.gateOp`, `.gateArgs`, `.gateValid`: per-gate decoding and local acyclicity check.
* `Cslib.Complexity.SuccinctCVPInstance.codeValid`, `.WellFormed`, `.wellFormed`: syntactic
  circuit check and full DAG well-formedness.
* `Cslib.Complexity.SuccinctCVPInstance.expandGates`, `.toCircuit`, `.evalGate`: explicit expansion
  to a zero-input De Morgan circuit and recursive gate evaluation.
* `Cslib.Complexity.SuccinctCVP`: the succinct circuit value decision problem.

## Main results

* `Cslib.Complexity.SuccinctCVPInstance.codeValid_eq_true_iff`: syntactic check matches typed
  circuit existence.
* `Cslib.Complexity.SuccinctCVPInstance.evalGate_eq_getD_evalCode`,
  `Cslib.Complexity.SuccinctCVPInstance.toCircuit_eval_eq_evalGate`: recursive gate evaluation
  agrees with `Cslib.Circuits.Circuit.eval` on the expanded circuit.
* `Cslib.Complexity.SuccinctCVP.mem_E`, `Cslib.Complexity.SuccinctCVP.mem_EXP`,
  `Cslib.Complexity.SuccinctCVP.isDecidable`: membership in `E` and `EXP`, and decidability.

## References

* [H. Galperin, A. Wigderson, *Succinct Representations of Graphs*][GalperinWigderson1983]
* [C. H. Papadimitriou and M. Yannakakis, *A Note on Succinct Representations of
  Graphs*][PapadimitriouYannakakis1986]
* [J. L. Balcázar, A. Lozano, and J. Torán, *The Complexity of Algorithmic Problems on Succinct
  Instances*][BalcazarLozanoToran1992]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### 1. Instances, encoding, and gate decoding -/

/-- An instance of the succinct circuit value problem: a gate-index bit-width `numBits` (so the
expanded circuit has `2 ^ numBits` gates) and a raw De Morgan circuit code taking a `numBits`-bit
gate index and emitting `3 + 2 * numBits` bits describing the gate operation and two predecessor
wire indices. -/
@[ext]
structure SuccinctCVPInstance where
  /-- Bit-width of gate indices; the expanded circuit has `2 ^ numBits` gates. -/
  numBits : ℕ
  /-- Raw De Morgan circuit code describing each gate from its `numBits`-bit index. -/
  code : List (Boolean.Op × List ℕ) × List ℕ
  deriving DecidableEq

/-- Canonical binary encoding of `SuccinctCVPInstance`: `numBits` in unary (`encUnary`) followed by
`code` via `Boolean.encCode`. -/
enc_structure encSuccinctCVP : SuccinctCVPInstance where
  numBits : encUnary,
  code : Boolean.encCode

attribute [fun_prop] encSuccinctCVP_numBits_polyTime
  encSuccinctCVP_code_polyTime
  encSuccinctCVP_mk_polyTime

namespace SuccinctCVPInstance

/-- Decode a 3-bit operation tag into a De Morgan gate operation, inverting `Boolean.Op.toNat`. -/
@[expose] def decodeOp : ℕ → Option Boolean.Op
  | 0 => some (.const false)
  | 1 => some (.const true)
  | 2 => some .not
  | 3 => some .and
  | 4 => some .or
  | _ => none

/-- Decoding `op.toNat` recovers `op`. -/
@[simp] theorem decodeOp_toNat (op : Boolean.Op) : decodeOp op.toNat = some op := by
  cases op with
  | const v => cases v <;> rfl
  | not | and | or => rfl

/-- Raw output bits produced by the succinct circuit on the `numBits`-bit gate index `i`. -/
@[expose] def gateBits (x : SuccinctCVPInstance) (i : ℕ) : List Bool :=
  evalCircuitOutputs x.code (BitString.lowBits x.numBits i)

/-- The 3-bit operation tag emitted for gate `i`. -/
@[expose] def gateOpTag (x : SuccinctCVPInstance) (i : ℕ) : ℕ :=
  ofBits ((x.gateBits i).take 3)

/-- The first `numBits`-bit predecessor index emitted for gate `i`. -/
@[expose] def gatePred1 (x : SuccinctCVPInstance) (i : ℕ) : ℕ :=
  ofBits (((x.gateBits i).drop 3).take x.numBits)

/-- The second `numBits`-bit predecessor index emitted for gate `i`. -/
@[expose] def gatePred2 (x : SuccinctCVPInstance) (i : ℕ) : ℕ :=
  ofBits (((x.gateBits i).drop (3 + x.numBits)).take x.numBits)

/-- The De Morgan operation of gate `i`, defaulting to `.const false` on invalid tags. -/
@[expose] def gateOp (x : SuccinctCVPInstance) (i : ℕ) : Boolean.Op :=
  (decodeOp (x.gateOpTag i)).getD (.const false)

/-- The argument wire list of gate `i`, matching the arity of `x.gateOp i`. -/
@[expose] def gateArgs (x : SuccinctCVPInstance) (i : ℕ) : List ℕ :=
  match x.gateOp i with
  | .const _ => []
  | .not => [x.gatePred1 i]
  | .and | .or => [x.gatePred1 i, x.gatePred2 i]

/-- Local validity of gate `i`: the operation tag is valid (`< 5`) and every active predecessor
index is strictly smaller than `i`. -/
@[expose] def gateValid (x : SuccinctCVPInstance) (i : ℕ) : Bool :=
  match decodeOp (x.gateOpTag i) with
  | none => false
  | some (.const _) => true
  | some .not => decide (x.gatePred1 i < i)
  | some .and | some .or => decide (x.gatePred1 i < i) && decide (x.gatePred2 i < i)

/-- Length of `gateArgs` always equals the arity of `gateOp`. -/
theorem length_gateArgs (x : SuccinctCVPInstance) (i : ℕ) :
    (x.gateArgs i).length = Boolean.signature.Arity (x.gateOp i) := by
  unfold gateArgs
  cases x.gateOp i <;> rfl

/-- When `gateValid x i = true`, every argument wire of gate `i` is strictly less than `i`. -/
theorem lt_of_mem_gateArgs {x : SuccinctCVPInstance} {i w : ℕ}
    (hv : x.gateValid i = true) (hw : w ∈ x.gateArgs i) : w < i := by
  unfold gateValid at hv
  unfold gateArgs gateOp at hw
  cases h : decodeOp (x.gateOpTag i) with
  | none => simp [h] at hv
  | some op =>
    cases op with
    | const _ => simp [h] at hw
    | not =>
      simp only [h, Option.getD_some, List.mem_singleton, decide_eq_true_eq] at hv hw
      exact hw ▸ hv
    | and | or =>
      simp only [h, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false, Bool.and_eq_true,
        decide_eq_true_eq] at hv hw
      exact hw.elim (· ▸ hv.1) (· ▸ hv.2)

/-- Syntactic validity of the succinct circuit code: it decodes to a typed De Morgan circuit with
`x.numBits` inputs and `3 + 2 * x.numBits` outputs. -/
@[expose] def codeValid (x : SuccinctCVPInstance) : Bool :=
  codeCheck Boolean.signature x.numBits x.code.1 &&
    decide (x.code.2.length = 3 + 2 * x.numBits) &&
    x.code.2.all (· < x.numBits + x.code.1.length)

/-- `codeValid` holds iff `x.code` is the serialized code of a typed succinct description
circuit. -/
theorem codeValid_eq_true_iff (x : SuccinctCVPInstance) :
    x.codeValid = true ↔
      ∃ c : Circuit Boolean.signature x.numBits (3 + 2 * x.numBits), c.code = x.code := by
  rw [show (∃ c : Circuit Boolean.signature x.numBits (3 + 2 * x.numBits), c.code = x.code) ↔
      (Circuit.ofCode x.numBits (3 + 2 * x.numBits) x.code :
        Option (Circuit Boolean.signature _ _)).isSome from ?_, Circuit.isSome_ofCode_iff]
  · simp [codeValid, codeCheck_eq_true_iff, and_assoc]
  · constructor
    · rintro ⟨c, hc⟩
      rw [← hc, Circuit.ofCode_code]
      rfl
    · intro h
      exact ⟨_, Circuit.code_of_ofCode_eq_some (Option.some_get h).symm⟩

/-- Full DAG well-formedness: the succinct circuit is syntactically valid and every gate
`i < 2 ^ x.numBits` has a valid operation tag and strictly earlier predecessor wires. -/
@[expose] def WellFormed (x : SuccinctCVPInstance) : Prop :=
  x.codeValid = true ∧ ∀ i < 2 ^ x.numBits, x.gateValid i = true

/-- Boolean decision procedure for `WellFormed`. -/
@[expose] def wellFormed (x : SuccinctCVPInstance) : Bool :=
  x.codeValid && (List.range (2 ^ x.numBits)).all x.gateValid

/-- `wellFormed` decides `WellFormed`. -/
theorem wellFormed_eq_true_iff (x : SuccinctCVPInstance) :
    x.wellFormed = true ↔ x.WellFormed := by
  simp [wellFormed, WellFormed]

instance (x : SuccinctCVPInstance) : Decidable x.WellFormed :=
  decidable_of_iff (x.wellFormed = true) x.wellFormed_eq_true_iff

/-! ### 2. Explicit circuit expansion and recursive gate semantics -/

/-- The expanded list of `2 ^ x.numBits` De Morgan gates described by `x`. -/
@[expose] def expandGates (x : SuccinctCVPInstance) : List (Boolean.Op × List ℕ) :=
  (List.range (2 ^ x.numBits)).map fun i => (x.gateOp i, x.gateArgs i)

/-- The expanded gate list of a well-formed instance is a valid zero-input De Morgan program. -/
theorem isCodeFrom_expandGates {x : SuccinctCVPInstance}
    (hv : ∀ i < 2 ^ x.numBits, x.gateValid i = true) :
    Program.IsCodeFrom Boolean.signature 0 0 x.expandGates := by
  refine Program.isCodeFrom_of_getElem fun i hi => ?_
  simp only [expandGates, List.length_map, List.length_range, List.getElem_map,
    List.getElem_range, Nat.zero_add] at hi ⊢
  exact ⟨x.length_gateArgs i, fun w hw => lt_of_mem_gateArgs (hv i hi) hw⟩

/-- A well-formed instance expands to a valid zero-input single-output De Morgan circuit whose
output wire is the final gate `2 ^ x.numBits - 1`. -/
theorem isSome_ofCode_expandGates {x : SuccinctCVPInstance} (hx : x.WellFormed) :
    (Circuit.ofCode (σ := Boolean.signature) 0 1
      (x.expandGates, [2 ^ x.numBits - 1])).isSome = true := by
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨isCodeFrom_expandGates hx.2, rfl, ?_⟩
  simp only [expandGates, List.mem_singleton, List.length_map, List.length_range, Nat.zero_add,
    forall_eq]
  exact Nat.sub_lt (Nat.two_pow_pos x.numBits) (by decide)

/-- The exponentially sized zero-input De Morgan circuit expanded from a well-formed succinct
instance, with output wire `2 ^ x.numBits - 1`. -/
@[expose] def toCircuit (x : SuccinctCVPInstance) (hx : x.WellFormed) :
    Circuit Boolean.signature 0 1 :=
  (Circuit.ofCode 0 1 (x.expandGates, [2 ^ x.numBits - 1])).get (x.isSome_ofCode_expandGates hx)

/-- The serialized code of `x.toCircuit hx` is `(x.expandGates, [2 ^ x.numBits - 1])`. -/
theorem code_toCircuit (x : SuccinctCVPInstance) (hx : x.WellFormed) :
    (x.toCircuit hx).code = (x.expandGates, [2 ^ x.numBits - 1]) :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

/-- Fuel-indexed structurally recursive helper for `evalGate`, enabling kernel `decide`
reduction. -/
@[expose] def evalGateAux (x : SuccinctCVPInstance) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, i =>
    (x.gateOp i).value
      (if x.gatePred1 i < i then x.evalGateAux fuel (x.gatePred1 i) else false)
      (if x.gatePred2 i < i then x.evalGateAux fuel (x.gatePred2 i) else false)

/-- Bottom-up recursive evaluation of gate `i`, reading strictly earlier predecessors and
defaulting non-DAG references to `false`. -/
@[expose] def evalGate (x : SuccinctCVPInstance) (i : ℕ) : Bool :=
  x.evalGateAux (i + 1) i

private theorem evalGateAux_eq_of_lt (x : SuccinctCVPInstance) :
    ∀ {i fuel₁ fuel₂ : ℕ}, i < fuel₁ → i < fuel₂ →
      x.evalGateAux fuel₁ i = x.evalGateAux fuel₂ i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rintro (_ | f₁) (_ | f₂) h₁ h₂ <;> try omega
    simp only [evalGateAux]
    congr 1 <;> (split_ifs with hp; exact ih _ hp (by omega) (by omega); rfl)

/-- Unfolding equation for `evalGate`. -/
theorem evalGate_eq (x : SuccinctCVPInstance) (i : ℕ) :
    x.evalGate i =
      (x.gateOp i).value
        (if x.gatePred1 i < i then x.evalGate (x.gatePred1 i) else false)
        (if x.gatePred2 i < i then x.evalGate (x.gatePred2 i) else false) := by
  conv_lhs => rw [evalGate, evalGateAux]
  congr 1 <;> (split_ifs with hp; exact x.evalGateAux_eq_of_lt hp (Nat.lt_succ_self _); rfl)

/-- On a locally valid instance, `evalGate` agrees with `evalCode` on `expandGates`. -/
theorem evalGate_eq_getD_evalCode {x : SuccinctCVPInstance}
    (hv : ∀ i < 2 ^ x.numBits, x.gateValid i = true) {i : ℕ} (hi : i < 2 ^ x.numBits) :
    x.evalGate i = (evalCode Boolean.interpretation false [] x.expandGates).getD i false := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hcode := isCodeFrom_expandGates hv
    have hget := getD_evalCode Boolean.interpretation false [] hcode (j := i)
      (gate := (x.gateOp i, x.gateArgs i)) (by simp [expandGates, hi])
    simp only [List.length_nil, Nat.zero_add] at hget
    rw [hget, Op.interpretation_eq_value _ (fun a =>
      (x.gateArgs i)[a]?.elim false
        ((evalCode Boolean.interpretation false [] x.expandGates).getD · false)), evalGate_eq]
    have hgi := hv i hi
    unfold gateValid at hgi
    unfold gateArgs gateOp at *
    cases h : decodeOp (x.gateOpTag i) with
    | none => simp [h] at hgi
    | some op =>
      cases op with
      | const _ => simp only [Option.getD_some, Op.value]
      | not =>
        simp only [h, Option.getD_some, Op.value, decide_eq_true_eq] at hgi ⊢
        simp [hgi, ih _ hgi (hgi.trans hi)]
      | and | or =>
        simp only [h, Option.getD_some, Op.value, Bool.and_eq_true, decide_eq_true_eq] at hgi ⊢
        simp [hgi.1, hgi.2, ih _ hgi.1 (hgi.1.trans hi), ih _ hgi.2 (hgi.2.trans hi)]

/-- Evaluating the expanded circuit `x.toCircuit hx` agrees with
`x.evalGate (2 ^ x.numBits - 1)`. -/
theorem toCircuit_eval_eq_evalGate (x : SuccinctCVPInstance) (hx : x.WellFormed) :
    (x.toCircuit hx).eval Boolean.interpretation Fin.elim0 0 =
      x.evalGate (2 ^ x.numBits - 1) := by
  rw [Circuit.eval_eq_evalOutput]
  have hout : ((x.toCircuit hx).outputs 0).toNat = 2 ^ x.numBits - 1 := by
    simpa [Circuit.code] using congrArg (fun p => p.2.headD 0) (x.code_toCircuit hx)
  rw [hout, x.code_toCircuit hx, evalOutput, List.ofFn_zero]
  exact (evalGate_eq_getD_evalCode hx.2 (Nat.sub_lt (Nat.two_pow_pos x.numBits) (by decide))).symm

end SuccinctCVPInstance

/-- **The succinct circuit value problem (`SuccinctCVP`)**: well-formed succinct descriptions of
acyclic De Morgan circuits on `2 ^ numBits` gates whose output gate `2 ^ numBits - 1` evaluates to
`true`. -/
@[expose] def SuccinctCVP : Set SuccinctCVPInstance :=
  {x | x.WellFormed ∧ x.evalGate (2 ^ x.numBits - 1) = true}

/-- Membership in `SuccinctCVP` is equivalent to well-formedness together with the expanded circuit
evaluating to `true`. -/
theorem mem_SuccinctCVP_iff_toCircuit {x : SuccinctCVPInstance} :
    x ∈ SuccinctCVP ↔
      ∃ hx : x.WellFormed, (x.toCircuit hx).eval Boolean.interpretation Fin.elim0 0 = true := by
  simp only [SuccinctCVP, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hx, he⟩ => ⟨hx, (x.toCircuit_eval_eq_evalGate hx).trans he⟩,
    fun ⟨hx, he⟩ => ⟨hx, (x.toCircuit_eval_eq_evalGate hx).symm.trans he⟩⟩

instance (x : SuccinctCVPInstance) : Decidable (x ∈ SuccinctCVP) :=
  inferInstanceAs (Decidable (x.WellFormed ∧ x.evalGate (2 ^ x.numBits - 1) = true))

/-! ### 3. Membership in `E` and `EXP` via bottom-up evaluation -/

namespace SuccinctCVP

open ComputableInPolyTime

private def evalStep (x : SuccinctCVPInstance) (vals : List Bool) (i : ℕ) : List Bool :=
  let p₁ := x.gatePred1 i
  let p₂ := x.gatePred2 i
  let v₁ := if p₁ < i then vals.getD (min i p₁) false else false
  let v₂ := if p₂ < i then vals.getD (min i p₂) false else false
  vals ++ [(x.gateOp i).value v₁ v₂]

private theorem foldl_evalStep (x : SuccinctCVPInstance) (n : ℕ) :
    (List.range n).foldl (evalStep x) [] = List.ofFn (fun i : Fin n => x.evalGate i.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    dsimp only [evalStep]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.length_append, List.length_ofFn, List.length_singleton] at hj
    by_cases hjn : j < n
    · rw [List.getElem_append_left (by simp [hjn])]
      simp only [List.getElem_ofFn]
    · have hjeq : j = n := by omega
      subst hjeq
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton, List.getElem_ofFn]
      rw [SuccinctCVPInstance.evalGate_eq]
      have harg (p : ℕ) :
          (if p < j then (List.ofFn (fun i : Fin j => x.evalGate i.val)).getD (min j p) false
            else false) =
            if p < j then x.evalGate p else false := by
        split_ifs with hp
        · rw [Nat.min_eq_right hp.le, List.getD_eq_getElem _ _ (by simp [hp]), List.getElem_ofFn]
        · rfl
      rw [harg, harg]

private def decidePadded (p : SuccinctCVPInstance × ℕ) : Bool :=
  p.1.codeValid && (List.range p.2).all p.1.gateValid &&
    ((List.range p.2).foldl (evalStep p.1) []).getD (p.2 - 1) false

private theorem decidePadded_two_pow_eq_true_iff (x : SuccinctCVPInstance) :
    decidePadded (x, 2 ^ x.numBits) = true ↔ x ∈ SuccinctCVP := by
  have hlt : 2 ^ x.numBits - 1 < 2 ^ x.numBits :=
    Nat.sub_lt (Nat.two_pow_pos x.numBits) (by decide)
  have hget : ((List.range (2 ^ x.numBits)).foldl (evalStep x) []).getD (2 ^ x.numBits - 1) false =
      x.evalGate (2 ^ x.numBits - 1) := by
    rw [foldl_evalStep, List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn]
  simp only [decidePadded, hget, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    SuccinctCVP, SuccinctCVPInstance.WellFormed, Set.mem_ofPred_eq, and_assoc]

@[fun_prop]
private theorem computableInPolyTime_gateBits :
    ComputableInPolyTime (fun p : SuccinctCVPInstance × ℕ => p.1.gateBits p.2)
      (encProd encSuccinctCVP encUnary) encBits :=
  computableInPolyTime_evalCircuitOutputs (by polytime) (by polytime)

@[fun_prop]
private theorem computableInPolyTime_gateOpTag :
    ComputableInPolyTime (fun p : SuccinctCVPInstance × ℕ => p.1.gateOpTag p.2)
      (encProd encSuccinctCVP encUnary) encNat :=
  Decoder.nat.computableInPolyTime.comp
    (bitsTakeWithInput computableInPolyTime_gateBits (by polytime))

@[fun_prop]
private theorem computableInPolyTime_gatePred1 :
    ComputableInPolyTime (fun p : SuccinctCVPInstance × ℕ => p.1.gatePred1 p.2)
      (encProd encSuccinctCVP encUnary) encNat :=
  Decoder.nat.computableInPolyTime.comp
    (bitsTakeWithInput (bitsDropWithInput computableInPolyTime_gateBits (by polytime))
      (by polytime))

@[fun_prop]
private theorem computableInPolyTime_gatePred2 :
    ComputableInPolyTime (fun p : SuccinctCVPInstance × ℕ => p.1.gatePred2 p.2)
      (encProd encSuccinctCVP encUnary) encNat :=
  Decoder.nat.computableInPolyTime.comp
    (bitsTakeWithInput (bitsDropWithInput computableInPolyTime_gateBits (by polytime))
      (by polytime))

@[fun_prop]
private theorem computableInPolyTime_gateValid :
    ComputableInPolyTime (fun p : SuccinctCVPInstance × ℕ => p.1.gateValid p.2)
      (encProd encSuccinctCVP encUnary) encBool := by
  have hi : ComputableInPolyTime (fun p : SuccinctCVPInstance × ℕ => p.2)
      (encProd encSuccinctCVP encUnary) encNat := unary_to_binary.comp (by polytime)
  have h : ComputableInPolyTime (fun p : SuccinctCVPInstance × ℕ =>
      if p.1.gateOpTag p.2 < 2 then true
      else if p.1.gateOpTag p.2 = 2 then decide (p.1.gatePred1 p.2 < p.2)
      else if p.1.gateOpTag p.2 < 5 then
        decide (p.1.gatePred1 p.2 < p.2) && decide (p.1.gatePred2 p.2 < p.2)
      else false) (encProd encSuccinctCVP encUnary) encBool := by polytime
  refine h.of_enc_eq fun p => congrArg encBool ?_
  unfold SuccinctCVPInstance.gateValid
  rcases p.1.gateOpTag p.2 with _ | _ | _ | _ | _ | n <;> simp [SuccinctCVPInstance.decodeOp]

private abbrev EvalStepIn : Type := (SuccinctCVPInstance × List Bool) × ℕ
private abbrev encEvalStepIn : EvalStepIn ↪ List Bool :=
  encProd (encProd encSuccinctCVP encBits) encUnary

private theorem computableInPolyTime_readPrev {f : SuccinctCVPInstance × ℕ → ℕ}
    (hf : ComputableInPolyTime f (encProd encSuccinctCVP encUnary) encNat) :
    ComputableInPolyTime (fun q : EvalStepIn =>
      if f (q.1.1, q.2) < q.2 then q.1.2.getD (min q.2 (f (q.1.1, q.2))) false else false)
      encEvalStepIn encBool := by
  have hi : ComputableInPolyTime (fun q : EvalStepIn => q.2) encEvalStepIn encNat :=
    unary_to_binary.comp (by polytime)
  have hp : ComputableInPolyTime (fun q : EvalStepIn => f (q.1.1, q.2)) encEvalStepIn encNat :=
    hf.comp (by polytime)
  have hget : ComputableInPolyTime
      (fun q : EvalStepIn => q.1.2.getD (min q.2 (f (q.1.1, q.2))) false) encEvalStepIn encBool :=
    bitsGetDWithInput (by polytime) (binary_min_unary' (by polytime) hp) false
  polytime

private theorem computableInPolyTime_evalStep :
    ComputableInPolyTime (fun q : EvalStepIn => evalStep q.1.1 q.1.2 q.2)
      encEvalStepIn encBits := by
  have hv1 := computableInPolyTime_readPrev computableInPolyTime_gatePred1
  have hv2 := computableInPolyTime_readPrev computableInPolyTime_gatePred2
  have hbit : ComputableInPolyTime (fun q : EvalStepIn =>
      (q.1.1.gateOp q.2).value
        (if q.1.1.gatePred1 q.2 < q.2 then
          q.1.2.getD (min q.2 (q.1.1.gatePred1 q.2)) false else false)
        (if q.1.1.gatePred2 q.2 < q.2 then
          q.1.2.getD (min q.2 (q.1.1.gatePred2 q.2)) false else false))
      encEvalStepIn encBool := by
    have h : ComputableInPolyTime (fun q : EvalStepIn =>
        let t := q.1.1.gateOpTag q.2
        let v1 := if q.1.1.gatePred1 q.2 < q.2 then
          q.1.2.getD (min q.2 (q.1.1.gatePred1 q.2)) false else false
        let v2 := if q.1.1.gatePred2 q.2 < q.2 then
          q.1.2.getD (min q.2 (q.1.1.gatePred2 q.2)) false else false
        if t = 1 then true else if t = 2 then !v1 else if t = 3 then v1 && v2
        else if t = 4 then v1 || v2 else false) encEvalStepIn encBool := by polytime
    refine h.of_enc_eq fun q => congrArg encBool ?_
    unfold SuccinctCVPInstance.gateOp
    generalize q.1.1.gateOpTag q.2 = t
    rcases t with _ | _ | _ | _ | _ | n <;> simp [SuccinctCVPInstance.decodeOp, Op.value]
  exact (by polytime : ComputableInPolyTime (fun q : EvalStepIn => q.1.2)
    encEvalStepIn encBits).bitsAppend (hbit.of_enc_eq fun _ => rfl)

@[fun_prop]
private theorem computableInPolyTime_codeValid :
    ComputableInPolyTime SuccinctCVPInstance.codeValid encSuccinctCVP encBool := by
  have hck := Circuits.computableInPolyTime_codeCheck
    (of_finite (encIn := Boolean.encOp) (encOut := encNat) Boolean.signature.Arity)
    (by polytime : ComputableInPolyTime SuccinctCVPInstance.numBits encSuccinctCVP encUnary)
    (by polytime : ComputableInPolyTime (fun x : SuccinctCVPInstance => x.code.1)
      encSuccinctCVP (encList Boolean.encGate))
  have hbound : ComputableInPolyTime
      (fun x : SuccinctCVPInstance => x.numBits + x.code.1.length) encSuccinctCVP encNat :=
    unary_to_binary.comp (unary_add' (by polytime)
      ((length (enc := Boolean.encGate)).comp (by polytime)))
  have hall : ComputableInPolyTime
      (fun x : SuccinctCVPInstance => x.code.2.all (· < x.numBits + x.code.1.length))
      encSuccinctCVP encBool :=
    allWithInput (by polytime) (binary_lt' (by polytime) (hbound.comp (by polytime)))
  polytime [SuccinctCVPInstance.codeValid]

private theorem computableInPolyTime_decidePadded :
    ComputableInPolyTime decidePadded (encProd encSuccinctCVP encUnary) encBool := by
  have hfold := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encBits) (encP := encSuccinctCVP) (by polytime : ComputableInPolyTime Prod.fst
      (encProd encSuccinctCVP encUnary) encSuccinctCVP)
    (by polytime : ComputableInPolyTime (fun p : SuccinctCVPInstance × ℕ => List.range p.2)
      (encProd encSuccinctCVP encUnary) (encList encUnary))
    (by polytime : ComputableInPolyTime (fun _ : SuccinctCVPInstance × ℕ => ([] : List Bool))
      (encProd encSuccinctCVP encUnary) encBits)
    computableInPolyTime_evalStep (growth := fun _ => 1) (.const 1)
    fun _ s _ _ => by simp [evalStep, encBits_apply]
  have hout := bitsGetDWithInput hfold (by polytime : ComputableInPolyTime
    (fun p : SuccinctCVPInstance × ℕ => p.2 - 1) (encProd encSuccinctCVP encUnary) encUnary) false
  polytime [decidePadded]

/-- **`SuccinctCVP` belongs to `E`**: padding with `2 ^ numBits` in unary and evaluating all
`2 ^ numBits` gates bottom-up runs in time `2 ^ O(|encSuccinctCVP x|)`. -/
theorem mem_E : SuccinctCVP ∈ E encSuccinctCVP := by
  obtain ⟨C, D, h⟩ := computableInPolyTime_decidePadded.exists_computableInO_pad
    (encSuccinctCVP_numBits_polyTime id')
  have hset : SuccinctCVP = {x | decidePadded (x, 2 ^ x.numBits) = true} :=
    Set.ext fun x => (decidePadded_two_pow_eq_true_iff x).symm
  rw [hset]
  refine mem_E_iff.2 ⟨2 * D, DTIME_mono_of_le_mul_add (C := C) (fun _ => le_rfl)
    (setOf_mem_DTIME_of_computableInO (t := fun n => C * 2 ^ (2 * D * n) + C) h fun x => ?_)⟩
  have hnum : x.numBits ≤ (encSuccinctCVP x).length := by
    have h1 := length_le_encProd_left encUnary Boolean.encCode (x.numBits, x.code)
    exact (by simpa only [encUnary_apply, List.length_replicate] using h1 :
      x.numBits ≤ (encProd encUnary Boolean.encCode (x.numBits, x.code)).length)
  calc C * 2 ^ (D * x.numBits) * ((encSuccinctCVP x).length + 1) ^ D
      ≤ C * 2 ^ (D * (encSuccinctCVP x).length) * (2 ^ (encSuccinctCVP x).length) ^ D := by
        gcongr
        exact Nat.lt_two_pow_self
    _ = C * 2 ^ (2 * D * (encSuccinctCVP x).length) := by ring
    _ ≤ _ := Nat.le_add_right _ _

/-- **`SuccinctCVP` belongs to `EXP`**, as `E ⊆ EXP`. -/
theorem mem_EXP : SuccinctCVP ∈ EXP encSuccinctCVP :=
  E_subset_EXP mem_E

/-- **`SuccinctCVP` is decidable**, since it belongs to `E`. -/
theorem isDecidable : IsDecidable SuccinctCVP encSuccinctCVP :=
  isDecidable_of_mem_E mem_E

end SuccinctCVP

end Cslib.Complexity
