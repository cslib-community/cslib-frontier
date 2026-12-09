/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.SemiCircuit.Gate
public import CslibFrontier.Computability.Circuit.InnerSize
public import Mathlib.Data.Fin.Tuple.Basic
import CslibFrontier.Computability.Circuit.WireNumber
import Mathlib.Data.Fin.VecNotation

/-!
# Forward-Topological Full-Basis `B₂` List Circuits

Straight-line list-backed Boolean circuits over the full 16-function binary basis `B₂`, providing:

1. **Gate representation and classification:** `B2Gate`, bijective `Fin 16` truth-table codec
   (`encodeB2Op`, `decodeB2Op`), decidable operation classifiers (`isConstOp`, `isLeftUnary`,
   `isRightUnary`, `isXorOp`, `isAndOp`, `isAffineOp`, `flipInputsOp`, `B2Gate.isProper`), and
   equivalence with `SemiCircuit.IsAffineOp` (`isAffineOp_iff_semiCircuit`).
2. **Acyclicity and wire-level evaluation:** `B2GatesWf`, `initBoolWireVal`, `evalB2GatesFrom`,
   and the output-less forward-topological DAG `B2ListCircuit n` supporting gate append (`snoc`,
   `append`), degree/type counting (`andGateCount`, `xorGateCount`, `wireDeg`), and exact/literal
   computation (`computesExact`, `computesLit`).
3. **Constant/unary/same-wire folding and dead-gate deletion:** symbolic wire values (`WireVal`),
   single-pass circuit folder (`B2ListCircuit.fold`), proper simplification
   (`B2ListCircuit.simplify`), input restriction (`B2ListCircuit.restrictInput`), and zero-fanout
   dead-gate deletion (`B2ListCircuit.dropDeadGate`).
4. **Canonical `Circuit (fullSignature 2 Bool) n m` bridge:** multi-output `B2MultiCircuit n m`
   extending `B2ListCircuit n` with proved two-way simulation bridges (`B2MultiCircuit.toCanonical`,
   `B2MultiCircuit.ofCanonical`) preserving size, inner size, non-affine counts, and evaluation.

## Main definitions

* `Cslib.Circuits.Boolean.B2Gate`, `Cslib.Circuits.Boolean.encodeB2Op`,
  `Cslib.Circuits.Boolean.decodeB2Op`: binary `B₂` gate and `Fin 16` truth-table codec.
* `Cslib.Circuits.Boolean.isConstOp`, `Cslib.Circuits.Boolean.isLeftUnary`,
  `Cslib.Circuits.Boolean.isRightUnary`, `Cslib.Circuits.Boolean.isXorOp`,
  `Cslib.Circuits.Boolean.isAndOp`, `Cslib.Circuits.Boolean.isAffineOp`,
  `Cslib.Circuits.Boolean.flipInputsOp`, `Cslib.Circuits.Boolean.B2Gate.isProper`: decidable
  gate classifiers and input sign-flipping.
* `Cslib.Circuits.Boolean.B2GatesWf`, `Cslib.Circuits.Boolean.initBoolWireVal`,
  `Cslib.Circuits.Boolean.evalB2GatesFrom`, `Cslib.Circuits.Boolean.b2AffCount`,
  `Cslib.Circuits.Boolean.b2NonAffCount`: sequential acyclicity, wire evaluation, and gate counts.
* `Cslib.Circuits.Boolean.B2ListCircuit`, `Cslib.Circuits.Boolean.WireVal`,
  `Cslib.Circuits.Boolean.foldUnary`, `Cslib.Circuits.Boolean.foldGateStep`,
  `Cslib.Circuits.Boolean.B2ListCircuit.fold`, `Cslib.Circuits.Boolean.B2ListCircuit.simplify`,
  `Cslib.Circuits.Boolean.B2ListCircuit.restrictInput`,
  `Cslib.Circuits.Boolean.B2ListCircuit.dropDeadGate`: output-less `B₂` DAGs, gate folding,
  restriction, and dead-gate deletion.
* `Cslib.Circuits.Boolean.B2MultiCircuit`, `Cslib.Circuits.Boolean.B2MultiCircuit.toCanonical`,
  `Cslib.Circuits.Boolean.B2MultiCircuit.ofCanonical`: multi-output `B₂` circuits and canonical
  `Circuit (fullSignature 2 Bool) n m` bridges.

## Main results

* `Cslib.Circuits.Boolean.decode_encodeB2Op`, `Cslib.Circuits.Boolean.encode_decodeB2Op`:
  bijection between binary Boolean operations and `Fin 16`.
* `Cslib.Circuits.Boolean.isAffineOp_iff_semiCircuit`: equivalence with `SemiCircuit.IsAffineOp`.
* `Cslib.Circuits.Boolean.b2GatesWf_iff_forall`, `Cslib.Circuits.Boolean.b2GatesWf_append`,
  `Cslib.Circuits.Boolean.evalB2GatesFrom_append`, `Cslib.Circuits.Boolean.evalB2GatesFrom_lt`,
  `Cslib.Circuits.Boolean.B2ListCircuit.evalWire_input`,
  `Cslib.Circuits.Boolean.B2ListCircuit.evalWire_gate`: structural and wire-evaluation laws.
* `Cslib.Circuits.Boolean.B2ListCircuit.fold_spec`,
  `Cslib.Circuits.Boolean.B2ListCircuit.fold_size_add_wireDeg_le`,
  `Cslib.Circuits.Boolean.B2ListCircuit.fold_size_add_override_le`,
  `Cslib.Circuits.Boolean.B2ListCircuit.simplify_spec`,
  `Cslib.Circuits.Boolean.B2ListCircuit.restrictInput_spec`,
  `Cslib.Circuits.Boolean.B2ListCircuit.dropDeadGate_spec`: correctness, properness, and size
  bounds for folding, simplification, input restriction, and dead-gate deletion.
* `Cslib.Circuits.Boolean.B2MultiCircuit.eval_toCanonical`,
  `Cslib.Circuits.Boolean.B2MultiCircuit.size_toCanonical`,
  `Cslib.Circuits.Boolean.B2MultiCircuit.innerSize_toCanonical`,
  `Cslib.Circuits.Boolean.B2MultiCircuit.eval_ofCanonical`,
  `Cslib.Circuits.Boolean.B2MultiCircuit.counts_ofCanonical`,
  `Cslib.Circuits.Boolean.B2MultiCircuit.nonAffCount_ofCanonical_le_innerSize`: canonical
  simulation bridges preserving evaluation and gate counts.
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Circuits

/-! ### Section 1: `B₂` Gates, `Fin 16` Codec, and Operation Classification -/

/-- A binary gate over the full 16-function basis `B₂` with natural-number wire indices. -/
structure B2Gate where
  /-- Binary Boolean truth table of the gate. -/
  op : Bool → Bool → Bool
  /-- Left operand wire index. -/
  left : ℕ
  /-- Right operand wire index. -/
  right : ℕ

/-- Encode a binary Boolean operation as its 4-bit truth-table index in `Fin 16`
(bit `2 * a + b` stores `op a b`). -/
@[expose] def encodeB2Op (op : Bool → Bool → Bool) : Fin 16 :=
  ⟨(if op false false then 1 else 0) + (if op false true then 2 else 0) +
    (if op true false then 4 else 0) + (if op true true then 8 else 0), by
    cases op false false <;> cases op false true <;>
      cases op true false <;> cases op true true <;> decide⟩

/-- Decode a 4-bit truth-table index in `Fin 16` into its binary Boolean operation. -/
@[expose] def decodeB2Op (code : Fin 16) (a b : Bool) : Bool :=
  code.val.testBit ((if a then 2 else 0) + (if b then 1 else 0))

/-- Decoding an encoded binary Boolean operation recovers the operation pointwise. -/
@[simp] theorem decode_encodeB2Op (op : Bool → Bool → Bool) (a b : Bool) :
    decodeB2Op (encodeB2Op op) a b = op a b := by
  simp only [decodeB2Op, encodeB2Op]
  cases a <;> cases b <;>
    cases op false false <;> cases op false true <;>
      cases op true false <;> cases op true true <;> rfl

/-- Encoding a decoded truth-table index recovers the `Fin 16` code. -/
@[simp] theorem encode_decodeB2Op (code : Fin 16) :
    encodeB2Op (decodeB2Op code) = code := by
  revert code
  decide

/-- Reduce any property of binary Boolean operations to the 16 decoded truth tables. -/
private theorem forall_b2Op {P : (Bool → Bool → Bool) → Prop}
    (h : ∀ code : Fin 16, P (decodeB2Op code)) (op : Bool → Bool → Bool) : P op := by
  have heq : decodeB2Op (encodeB2Op op) = op := funext₂ (decode_encodeB2Op op)
  rw [← heq]
  exact h (encodeB2Op op)

/-- Decidable check that a binary Boolean operation is constant. -/
@[expose] def isConstOp (op : Bool → Bool → Bool) : Bool :=
  (op false false == op false true) &&
  (op false false == op true false) &&
  (op false false == op true true)

/-- Decidable check that a binary Boolean operation depends solely on its left input. -/
@[expose] def isLeftUnary (op : Bool → Bool → Bool) : Bool :=
  (op false false == op false true) &&
  (op true false == op true true) &&
  (op false false != op true false)

/-- Decidable check that a binary Boolean operation depends solely on its right input. -/
@[expose] def isRightUnary (op : Bool → Bool → Bool) : Bool :=
  (op false false == op true false) &&
  (op false true == op true true) &&
  (op false false != op false true)

/-- Decidable check that a binary Boolean operation is `XOR` or `XNOR`. -/
@[expose] def isXorOp (op : Bool → Bool → Bool) : Bool :=
  (op false false == op true true) &&
  (op false true == op true false) &&
  (op false false != op false true)

/-- Decidable check that a binary Boolean operation is affine over `𝔽₂`. -/
@[expose] def isAffineOp (op : Bool → Bool → Bool) : Bool :=
  isConstOp op || isLeftUnary op || isRightUnary op || isXorOp op

/-- Decidable check that a binary Boolean operation is one of the 8 `AND`-type (non-affine)
operations. -/
@[expose] def isAndOp (op : Bool → Bool → Bool) : Bool :=
  !isAffineOp op

/-- Flip the input polarities of a binary Boolean operation by `(s1, s2)`. -/
@[expose] def flipInputsOp (op : Bool → Bool → Bool) (s1 s2 : Bool) : Bool → Bool → Bool :=
  fun a b => op (a ^^ s1) (b ^^ s2)

/-- A `B2Gate` is proper when its inputs are distinct and its operation is `XOR`-type or
`AND`-type. -/
@[expose] def B2Gate.isProper (g : B2Gate) : Bool :=
  (g.left != g.right) && (isXorOp g.op || isAndOp g.op)

/-- `isAffineOp` agrees with `SemiCircuit.IsAffineOp`. -/
theorem isAffineOp_iff_semiCircuit (op : Bool → Bool → Bool) :
    isAffineOp op = true ↔ SemiCircuit.IsAffineOp op := by
  revert op; exact forall_b2Op (by decide)

/-- Characterization of `isAffineOp` as an explicit affine form `c ⊕ a u ⊕ b v`. -/
theorem isAffineOp_iff_exists_linear (op : Bool → Bool → Bool) :
    isAffineOp op = true ↔
      ∃ c a b : Bool, ∀ u v : Bool, op u v = xor c (xor (a && u) (b && v)) := by
  revert op; exact forall_b2Op (by decide)

/-- Characterization of `isConstOp`. -/
theorem isConstOp_iff (op : Bool → Bool → Bool) :
    isConstOp op = true ↔ ∀ a b : Bool, op a b = op false false := by
  revert op; exact forall_b2Op (by decide)

/-- Characterization of `isLeftUnary`. -/
theorem isLeftUnary_iff (op : Bool → Bool → Bool) :
    isLeftUnary op = true ↔ ∀ a b : Bool, op a b = (a ^^ op false false) := by
  revert op; exact forall_b2Op (by decide)

/-- Characterization of `isRightUnary`. -/
theorem isRightUnary_iff (op : Bool → Bool → Bool) :
    isRightUnary op = true ↔ ∀ a b : Bool, op a b = (b ^^ op false false) := by
  revert op; exact forall_b2Op (by decide)

/-- Characterization of `isXorOp`. -/
theorem isXorOp_iff (op : Bool → Bool → Bool) :
    isXorOp op = true ↔ ∃ c : Bool, ∀ a b : Bool, op a b = (a ^^ b ^^ c) := by
  revert op; exact forall_b2Op (by decide)

/-- Characterization of `isAndOp` as a shifted `AND` gate `((a ⊕ α) ∧ (b ⊕ β)) ⊕ γ`. -/
theorem isAndOp_iff (op : Bool → Bool → Bool) :
    isAndOp op = true ↔ ∃ α β γ : Bool, ∀ a b : Bool, op a b = xor ((xor a α) && (xor b β)) γ := by
  revert op; exact forall_b2Op (by decide)

/-- Flipping input signs preserves `isAndOp`. -/
@[simp] theorem isAndOp_flipInputsOp (op : Bool → Bool → Bool) (s1 s2 : Bool) :
    isAndOp (flipInputsOp op s1 s2) = isAndOp op :=
  forall_b2Op (P := fun f => isAndOp (flipInputsOp f s1 s2) = isAndOp f)
    (by revert s1 s2; decide) op

/-- Flipping input signs preserves `isXorOp`. -/
@[simp] theorem isXorOp_flipInputsOp (op : Bool → Bool → Bool) (s1 s2 : Bool) :
    isXorOp (flipInputsOp op s1 s2) = isXorOp op :=
  forall_b2Op (P := fun f => isXorOp (flipInputsOp f s1 s2) = isXorOp f)
    (by revert s1 s2; decide) op

private theorem isXorOp_and_isAndOp_false (op : Bool → Bool → Bool) :
    (isXorOp op && isAndOp op) = false := by
  revert op; exact forall_b2Op (by decide)

/-! ### Section 2: Acyclicity, Straight-Line Wire Evaluation, and Gate Counts -/

/-- Sequential acyclicity invariant starting at wire offset `base`: gate `k` reads only wires
strictly below `base + k`. -/
@[expose] def B2GatesWf : ℕ → List B2Gate → Prop
  | _, [] => True
  | base, g :: gs => g.left < base ∧ g.right < base ∧ B2GatesWf (base + 1) gs

/-- Indexed characterization of `B2GatesWf`. -/
theorem b2GatesWf_iff_forall {base : ℕ} {gs : List B2Gate} :
    B2GatesWf base gs ↔
      ∀ (j : ℕ) (hj : j < gs.length), gs[j].left < base + j ∧ gs[j].right < base + j := by
  induction gs generalizing base with
  | nil => simp [B2GatesWf]
  | cons g gs ih =>
    simp only [B2GatesWf, ih, List.length_cons]
    constructor
    · rintro ⟨hl, hr, hrest⟩ j hj
      cases j with
      | zero => exact ⟨hl, hr⟩
      | succ k =>
        have hk := hrest k (by omega)
        simpa only [List.getElem_cons_succ, show base + 1 + k = base + (k + 1) by omega] using hk
    · intro h
      refine ⟨(h 0 (Nat.zero_lt_succ _)).1, (h 0 (Nat.zero_lt_succ _)).2, fun k hk => ?_⟩
      have hk' := h (k + 1) (by omega)
      simpa only [List.getElem_cons_succ, show base + (k + 1) = base + 1 + k by omega] using hk'

/-- Append characterization of `B2GatesWf`. -/
theorem b2GatesWf_append {base : ℕ} {gs₁ gs₂ : List B2Gate} :
    B2GatesWf base (gs₁ ++ gs₂) ↔ B2GatesWf base gs₁ ∧ B2GatesWf (base + gs₁.length) gs₂ := by
  induction gs₁ generalizing base with
  | nil => simp [B2GatesWf]
  | cons g gs ih =>
    simp only [List.cons_append, List.length_cons, B2GatesWf, ih,
      show base + (gs.length + 1) = base + 1 + gs.length by omega]
    tauto

/-- Initial wire valuation for an `n`-input Boolean circuit: wire `w < n` carries `x ⟨w, hw⟩`,
and wires `w ≥ n` default to `false`. -/
@[expose] def initBoolWireVal {n : ℕ} (x : Fin n → Bool) : ℕ → Bool :=
  fun w => if h : w < n then x ⟨w, h⟩ else false

/-- Public wire-level straight-line evaluator starting at wire offset `base`. -/
@[expose] def evalB2GatesFrom : List B2Gate → ℕ → (ℕ → Bool) → ℕ → Bool
  | [], _, val => val
  | g :: gs, base, val =>
      let y := g.op (val g.left) (val g.right)
      evalB2GatesFrom gs (base + 1) (fun w => if w = base then y else val w)

/-- Sequential composition of `evalB2GatesFrom` across list concatenation. -/
theorem evalB2GatesFrom_append (gs₁ gs₂ : List B2Gate) (base : ℕ) (val : ℕ → Bool) :
    evalB2GatesFrom (gs₁ ++ gs₂) base val =
      evalB2GatesFrom gs₂ (base + gs₁.length) (evalB2GatesFrom gs₁ base val) := by
  induction gs₁ generalizing base val with
  | nil => simp only [List.nil_append, List.length_nil, Nat.add_zero, evalB2GatesFrom]
  | cons g gs ih =>
    simp only [List.cons_append, List.length_cons, evalB2GatesFrom]
    rw [ih, show base + 1 + gs.length = base + (gs.length + 1) by omega]

/-- Lower-wire preservation: evaluating gates starting at `base` leaves every wire `< base`
unchanged. -/
theorem evalB2GatesFrom_lt (gs : List B2Gate) (base : ℕ) (val : ℕ → Bool) {w : ℕ}
    (hw : w < base) : evalB2GatesFrom gs base val w = val w := by
  induction gs generalizing base val with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalB2GatesFrom]
    rw [ih (base + 1) _ (by omega)]
    simp only [Nat.ne_of_lt hw, ↓reduceIte]

/-- Prefix evaluation: wire `w < base + k` depends only on the first `k` gates. -/
theorem evalB2GatesFrom_take (gs : List B2Gate) (base : ℕ) (val : ℕ → Bool)
    {k w : ℕ} (hw : w < base + k) :
    evalB2GatesFrom gs base val w = evalB2GatesFrom (gs.take k) base val w := by
  by_cases hk : k ≤ gs.length
  · conv_lhs => rw [← List.take_append_drop k gs]
    rw [evalB2GatesFrom_append, List.length_take_of_le hk]
    exact evalB2GatesFrom_lt (gs.drop k) (base + k) _ hw
  · rw [List.take_of_length_le (by omega)]

/-- Number of affine gates in a `B₂` gate list. -/
@[expose] def b2AffCount : List B2Gate → ℕ
  | [] => 0
  | g :: gs => (if isAffineOp g.op then 1 else 0) + b2AffCount gs

/-- Number of non-affine (`AND`-type) gates in a `B₂` gate list. -/
@[expose] def b2NonAffCount : List B2Gate → ℕ
  | [] => 0
  | g :: gs => (if isAffineOp g.op then 0 else 1) + b2NonAffCount gs

/-- `b2AffCount` distributes over list concatenation. -/
@[simp] theorem b2AffCount_append (gs₁ gs₂ : List B2Gate) :
    b2AffCount (gs₁ ++ gs₂) = b2AffCount gs₁ + b2AffCount gs₂ := by
  induction gs₁ with
  | nil => simp [b2AffCount]
  | cons g gs ih => simp only [List.cons_append, b2AffCount, ih, Nat.add_assoc]

/-- `b2NonAffCount` distributes over list concatenation. -/
@[simp] theorem b2NonAffCount_append (gs₁ gs₂ : List B2Gate) :
    b2NonAffCount (gs₁ ++ gs₂) = b2NonAffCount gs₁ + b2NonAffCount gs₂ := by
  induction gs₁ with
  | nil => simp [b2NonAffCount]
  | cons g gs ih => simp only [List.cons_append, b2NonAffCount, ih, Nat.add_assoc]

/-- Every gate is either affine or non-affine. -/
theorem b2AffCount_add_b2NonAffCount (gs : List B2Gate) :
    b2AffCount gs + b2NonAffCount gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [b2AffCount, b2NonAffCount, List.length_cons]
    split_ifs <;> omega

/-- `b2NonAffCount` coincides with filtering by `isAndOp`. -/
theorem b2NonAffCount_eq_filter_isAndOp (gs : List B2Gate) :
    b2NonAffCount gs = (gs.filter fun g => isAndOp g.op).length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [b2NonAffCount, List.filter_cons]
    cases h : isAffineOp g.op
    · have hand : isAndOp g.op = true := by simp [isAndOp, h]
      simp only [Bool.false_eq_true, ↓reduceIte, hand, List.length_cons, ih]; omega
    · have hand : isAndOp g.op = false := by simp [isAndOp, h]
      simp only [↓reduceIte, hand, Bool.false_eq_true, zero_add, ih]

/-! ### Section 3: Output-less Forward-Topological `B2ListCircuit` -/

/-- Output-less forward-topological `B₂` DAG on `n` Boolean inputs. -/
structure B2ListCircuit (n : ℕ) where
  /-- Gates in forward topological order. -/
  gates : List B2Gate
  /-- Sequential acyclicity invariant starting at wire index `n`. -/
  wf : B2GatesWf n gates

namespace B2ListCircuit

/-- Number of binary gates in `C`. -/
@[expose] def size {n : ℕ} (C : B2ListCircuit n) : ℕ := C.gates.length

/-- Evaluate wire `w` of `C` on input `x : Fin n → Bool`. -/
@[expose] def evalWire {n : ℕ} (C : B2ListCircuit n) (x : Fin n → Bool) (w : ℕ) : Bool :=
  evalB2GatesFrom C.gates n (initBoolWireVal x) w

/-- Input wire evaluation: wire `w < n` evaluates to `x ⟨w, hw⟩`. -/
@[simp] theorem evalWire_input {n : ℕ} (C : B2ListCircuit n) (x : Fin n → Bool)
    {w : ℕ} (hw : w < n) : C.evalWire x w = x ⟨w, hw⟩ := by
  unfold evalWire
  rw [evalB2GatesFrom_lt C.gates n (initBoolWireVal x) hw]
  simp only [initBoolWireVal, hw, ↓reduceDIte]

/-- Gate wire evaluation: gate wire `n + j` applies `C.gates[j].op` to its operand wires. -/
theorem evalWire_gate {n : ℕ} (C : B2ListCircuit n) (x : Fin n → Bool)
    {j : ℕ} (hj : j < C.gates.length) :
    C.evalWire x (n + j) =
      C.gates[j].op (C.evalWire x C.gates[j].left) (C.evalWire x C.gates[j].right) := by
  have hwf := (b2GatesWf_iff_forall.mp C.wf) j hj
  have htake : C.gates.take (j + 1) = C.gates.take j ++ [C.gates[j]] :=
    List.take_succ_eq_append_getElem hj
  have hlen : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  unfold evalWire
  rw [evalB2GatesFrom_take C.gates n _ (k := j + 1) (by omega), htake,
    evalB2GatesFrom_append, hlen]
  simp only [evalB2GatesFrom, ↓reduceIte]
  rw [← evalB2GatesFrom_take C.gates n _ hwf.1, ← evalB2GatesFrom_take C.gates n _ hwf.2]

/-- Append one well-formed gate to `C`. -/
@[expose] def snoc {n : ℕ} (C : B2ListCircuit n) (g : B2Gate)
    (hl : g.left < n + C.size) (hr : g.right < n + C.size) : B2ListCircuit n where
  gates := C.gates ++ [g]
  wf := b2GatesWf_append.mpr ⟨C.wf, hl, hr, trivial⟩

/-- Append a well-formed suffix of gates to `C`. -/
@[expose] def append {n : ℕ} (C : B2ListCircuit n) (ext : List B2Gate)
    (hext : B2GatesWf (n + C.size) ext) : B2ListCircuit n where
  gates := C.gates ++ ext
  wf := b2GatesWf_append.mpr ⟨C.wf, hext⟩

/-- Appending gates preserves all previously defined wires `< n + C.size`. -/
theorem evalWire_append_lt {n : ℕ} (C : B2ListCircuit n) (ext : List B2Gate)
    (hext : B2GatesWf (n + C.size) ext) (x : Fin n → Bool) {w : ℕ} (hw : w < n + C.size) :
    (C.append ext hext).evalWire x w = C.evalWire x w := by
  simp only [evalWire, append, evalB2GatesFrom_append]
  exact evalB2GatesFrom_lt ext (n + C.gates.length) _ hw

/-- The gate appended by `snoc` evaluates to `g.op` applied to its operand wires in `C`. -/
theorem evalWire_snoc_last {n : ℕ} (C : B2ListCircuit n) (g : B2Gate)
    (hl : g.left < n + C.size) (hr : g.right < n + C.size) (x : Fin n → Bool) :
    (C.snoc g hl hr).evalWire x (n + C.size) =
      g.op (C.evalWire x g.left) (C.evalWire x g.right) := by
  simp only [evalWire, snoc, size, evalB2GatesFrom_append, evalB2GatesFrom, ↓reduceIte]

/-- `C` is proper when every gate has distinct inputs and is `XOR`-type or `AND`-type. -/
@[expose] def isProper {n : ℕ} (C : B2ListCircuit n) : Prop :=
  ∀ (j : ℕ) (hj : j < C.gates.length), C.gates[j].isProper = true

/-- Number of `AND`-type (non-affine) gates in `C`. -/
@[expose] def andGateCount {n : ℕ} (C : B2ListCircuit n) : ℕ :=
  (C.gates.filter fun g => isAndOp g.op).length

/-- Number of `XOR`-type gates in `C`. -/
@[expose] def xorGateCount {n : ℕ} (C : B2ListCircuit n) : ℕ :=
  (C.gates.filter fun g => isXorOp g.op).length

/-- In a proper circuit, every gate is either `AND`-type or `XOR`-type. -/
theorem and_add_xor_eq_size {n : ℕ} (C : B2ListCircuit n) (hp : C.isProper) :
    C.andGateCount + C.xorGateCount = C.size := by
  unfold andGateCount xorGateCount size
  suffices ∀ gs : List B2Gate, (∀ (j : ℕ) (hj : j < gs.length), gs[j].isProper = true) →
      (gs.filter fun g => isAndOp g.op).length +
        (gs.filter fun g => isXorOp g.op).length = gs.length from this C.gates hp
  intro gs hgs
  induction gs with
  | nil => rfl
  | cons g tl ih =>
    have hg := hgs 0 (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero, B2Gate.isProper, Bool.and_eq_true, Bool.or_eq_true] at hg
    have hrec := ih fun j hj => hgs (j + 1) (Nat.succ_lt_succ hj)
    have hdisj := isXorOp_and_isAndOp_false g.op
    cases ha : isAndOp g.op <;> cases hx : isXorOp g.op <;> simp_all <;> omega

/-- Number of gates in `C` reading wire `w` (as `left`, `right`, or both, counted once per gate). -/
@[expose] def wireDeg {n : ℕ} (C : B2ListCircuit n) (w : ℕ) : ℕ :=
  (C.gates.filter fun g => (g.left == w) || (g.right == w)).length

/-- Exact computation: some wire `< n + C.size` agrees with `f` on all inputs. -/
@[expose] def computesExact {n : ℕ} (C : B2ListCircuit n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ w < n + C.size, ∀ x, C.evalWire x w = f x

/-- Literal computation: `f` is constant, or some wire `< n + C.size` computes `f` up to
negation. -/
@[expose] def computesLit {n : ℕ} (C : B2ListCircuit n) (f : (Fin n → Bool) → Bool) : Prop :=
  (∃ c : Bool, ∀ x, f x = c) ∨
    ∃ w < n + C.size, ∃ neg : Bool, ∀ x, (C.evalWire x w ^^ neg) = f x

/-- Exact computation implies literal computation. -/
theorem computesExact.toLit {n : ℕ} {C : B2ListCircuit n} {f : (Fin n → Bool) → Bool}
    (h : C.computesExact f) : C.computesLit f := by
  rcases h with ⟨w, hw, hfx⟩
  exact Or.inr ⟨w, hw, false, fun x => by simp [hfx x]⟩

end B2ListCircuit

/-! ### Section 4: Constant/Unary/Same-Wire Folding and Dead-Gate Deletion -/

/-- Symbolic wire value produced by constant/unary/same-wire gate folding. -/
inductive WireVal where
  /-- Wire folded to a Boolean constant `b`. -/
  | const (b : Bool)
  /-- Wire mapped to a new wire index `wire` with optional negation `neg`. -/
  | lit (wire : ℕ) (neg : Bool)
  deriving DecidableEq

/-- Well-formedness bound for a `WireVal` relative to `bound` available wires. -/
@[expose] def WireVal.wf (bound : ℕ) : WireVal → Prop
  | .const _ => True
  | .lit w _ => w < bound

/-- Evaluate a `WireVal` under a wire valuation `val : ℕ → Bool`. -/
@[expose] def WireVal.eval (val : ℕ → Bool) : WireVal → Bool
  | .const b => b
  | .lit w neg => val w ^^ neg

private theorem WireVal.wf_mono {b₁ b₂ : ℕ} {v : WireVal} (hb : b₁ ≤ b₂) (hv : v.wf b₁) :
    v.wf b₂ := by
  cases v with
  | const _ => trivial
  | lit w _ => exact Nat.lt_of_lt_of_le hv hb

private theorem WireVal.eval_congr {bound : ℕ} {val₁ val₂ : ℕ → Bool} {v : WireVal}
    (hv : v.wf bound) (h : ∀ w < bound, val₁ w = val₂ w) :
    v.eval val₁ = v.eval val₂ := by
  cases v with
  | const _ => rfl
  | lit w neg => simp only [WireVal.eval, h w hv]

private def WireVal.sanitize (bound : ℕ) : WireVal → WireVal
  | .const b => .const b
  | .lit w neg => if w < bound then .lit w neg else .const false

private theorem WireVal.wf_sanitize (bound : ℕ) (v : WireVal) :
    (v.sanitize bound).wf bound := by
  cases v with
  | const _ => trivial
  | lit w neg =>
    dsimp only [sanitize]
    split_ifs with h <;> simp [WireVal.wf, h]

private theorem WireVal.sanitize_eq_self {bound : ℕ} {v : WireVal} (hv : v.wf bound) :
    v.sanitize bound = v := by
  cases v with
  | const _ => rfl
  | lit w neg =>
    have hw : w < bound := hv
    simp only [sanitize, hw, ↓reduceIte]

private theorem map_sanitize_eq_self {bound : ℕ} {env : List WireVal}
    (hwf : ∀ v ∈ env, v.wf bound) : env.map (WireVal.sanitize bound) = env := by
  induction env with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, WireVal.sanitize_eq_self (hwf v (List.mem_cons_self ..)),
      ih fun u hu => hwf u (List.mem_cons_of_mem _ hu)]

/-- Fold a unary Boolean function `u` of a wire `w` into a constant or literal. -/
@[expose] def foldUnary (u : Bool → Bool) (w : ℕ) : WireVal :=
  let f0 := u false
  let f1 := u true
  if f0 == f1 then .const f0 else .lit w f0

/-- Evaluating `foldUnary u w` under `val` equals `u (val w)`. -/
@[simp] theorem eval_foldUnary (val : ℕ → Bool) (u : Bool → Bool) (w : ℕ) :
    (foldUnary u w).eval val = u (val w) := by
  unfold foldUnary
  cases h0 : u false <;> cases h1 : u true <;> cases hv : val w <;>
    simp [WireVal.eval, h0, h1, hv]

private theorem wf_foldUnary {bound : ℕ} (u : Bool → Bool) {w : ℕ} (hw : w < bound) :
    (foldUnary u w).wf bound := by
  unfold foldUnary
  dsimp only
  split_ifs <;> simp [WireVal.wf, hw]

/-- One step of constant/unary/same-wire folding for a gate `op` with folded operands `v1`, `v2`. -/
@[expose] def foldGateStep (n' : ℕ) (out : List B2Gate) (op : Bool → Bool → Bool)
    (v1 v2 : WireVal) : List B2Gate × WireVal :=
  match v1, v2 with
  | .const c1, .const c2 => (out, .const (op c1 c2))
  | .const c1, .lit w2 s2 => (out, foldUnary (fun b => op c1 (b ^^ s2)) w2)
  | .lit w1 s1, .const c2 => (out, foldUnary (fun a => op (a ^^ s1) c2) w1)
  | .lit w1 s1, .lit w2 s2 =>
    if w1 == w2 then
      (out, foldUnary (fun a => op (a ^^ s1) (a ^^ s2)) w1)
    else
      let op' := flipInputsOp op s1 s2
      if isConstOp op' then (out, .const (op' false false))
      else if isLeftUnary op' then (out, .lit w1 (op' false false))
      else if isRightUnary op' then (out, .lit w2 (op' false false))
      else (out ++ [⟨op', w1, w2⟩], .lit (n' + out.length) false)

private theorem foldGateStep_lit_spec (n' : ℕ) (out : List B2Gate) (val₀ : ℕ → Bool)
    (op : Bool → Bool → Bool) (w1 w2 : ℕ) (s1 s2 : Bool)
    (h1 : w1 < n' + out.length) (h2 : w2 < n' + out.length) :
    let res := foldGateStep n' out op (.lit w1 s1) (.lit w2 s2)
    res.2.eval (evalB2GatesFrom res.1 n' val₀) =
      op (evalB2GatesFrom out n' val₀ w1 ^^ s1) (evalB2GatesFrom out n' val₀ w2 ^^ s2) ∧
    res.2.wf (n' + res.1.length) ∧
    (res.1 = out ∨ ∃ g' : B2Gate, res.1 = out ++ [g'] ∧
      g'.left < n' + out.length ∧ g'.right < n' + out.length ∧
      g'.isProper = true ∧ isAndOp g'.op = isAndOp op ∧ isXorOp g'.op = isXorOp op) := by
  by_cases heq : (w1 == w2) = true
  · obtain rfl : w1 = w2 := beq_iff_eq.mp heq
    have hstep : foldGateStep n' out op (.lit w1 s1) (.lit w1 s2) =
        (out, foldUnary (fun a => op (a ^^ s1) (a ^^ s2)) w1) := by
      simp only [foldGateStep, beq_self_eq_true, ↓reduceIte]
    rw [hstep]
    dsimp only
    exact ⟨eval_foldUnary _ _ w1, wf_foldUnary _ h1, Or.inl rfl⟩
  · have hne : w1 ≠ w2 := fun h => heq (beq_iff_eq.mpr h)
    have hbeq : (w1 == w2) = false := Bool.eq_false_iff.mpr heq
    by_cases hc : isConstOp (flipInputsOp op s1 s2) = true
    · have hstep : foldGateStep n' out op (.lit w1 s1) (.lit w2 s2) =
          (out, .const (flipInputsOp op s1 s2 false false)) := by
        simp only [foldGateStep, hbeq, Bool.false_eq_true, ↓reduceIte, hc]
      rw [hstep]
      exact ⟨((isConstOp_iff (flipInputsOp op s1 s2)).mp hc _ _).symm, trivial, Or.inl rfl⟩
    · by_cases hl : isLeftUnary (flipInputsOp op s1 s2) = true
      · have hstep : foldGateStep n' out op (.lit w1 s1) (.lit w2 s2) =
            (out, .lit w1 (flipInputsOp op s1 s2 false false)) := by
          simp only [foldGateStep, hbeq, Bool.false_eq_true, ↓reduceIte, hc, hl]
        rw [hstep]
        exact ⟨((isLeftUnary_iff (flipInputsOp op s1 s2)).mp hl _ _).symm, h1, Or.inl rfl⟩
      · by_cases hr : isRightUnary (flipInputsOp op s1 s2) = true
        · have hstep : foldGateStep n' out op (.lit w1 s1) (.lit w2 s2) =
              (out, .lit w2 (flipInputsOp op s1 s2 false false)) := by
            simp only [foldGateStep, hbeq, Bool.false_eq_true, ↓reduceIte, hc, hl, hr]
          rw [hstep]
          exact ⟨((isRightUnary_iff (flipInputsOp op s1 s2)).mp hr _ _).symm, h2, Or.inl rfl⟩
        · let op' := flipInputsOp op s1 s2
          have hstep : foldGateStep n' out op (.lit w1 s1) (.lit w2 s2) =
              (out ++ [⟨op', w1, w2⟩], .lit (n' + out.length) false) := by
            simp only [foldGateStep, hbeq, Bool.false_eq_true, ↓reduceIte, hc, hl, hr, op']
          have hprop : (⟨op', w1, w2⟩ : B2Gate).isProper = true := by
            simp only [B2Gate.isProper, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true]
            refine ⟨hne, ?_⟩
            by_cases hx : isXorOp op' = true
            · exact Or.inl hx
            · right
              simp only [isAndOp, isAffineOp, Bool.not_eq_true', Bool.or_eq_false_iff]
              exact ⟨⟨⟨Bool.eq_false_iff.mpr hc, Bool.eq_false_iff.mpr hl⟩,
                Bool.eq_false_iff.mpr hr⟩, Bool.eq_false_iff.mpr hx⟩
          rw [hstep]
          refine ⟨?_, by simp [WireVal.wf],
            Or.inr ⟨⟨op', w1, w2⟩, rfl, h1, h2, hprop, isAndOp_flipInputsOp op s1 s2,
              isXorOp_flipInputsOp op s1 s2⟩⟩
          simp only [WireVal.eval, Bool.xor_false, evalB2GatesFrom_append, evalB2GatesFrom,
            ↓reduceIte, op', flipInputsOp]

/-- Semantic and structural specification of `foldGateStep`. -/
theorem foldGateStep_spec (n' : ℕ) (out : List B2Gate) (val₀ : ℕ → Bool)
    (op : Bool → Bool → Bool) (v1 v2 : WireVal)
    (h1 : v1.wf (n' + out.length)) (h2 : v2.wf (n' + out.length)) :
    let res := foldGateStep n' out op v1 v2
    res.2.eval (evalB2GatesFrom res.1 n' val₀) =
      op (v1.eval (evalB2GatesFrom out n' val₀)) (v2.eval (evalB2GatesFrom out n' val₀)) ∧
    res.2.wf (n' + res.1.length) ∧
    (res.1 = out ∨ ∃ g' : B2Gate, res.1 = out ++ [g'] ∧
      g'.left < n' + out.length ∧ g'.right < n' + out.length ∧
      g'.isProper = true ∧ isAndOp g'.op = isAndOp op ∧ isXorOp g'.op = isXorOp op) := by
  cases v1 with
  | const c1 =>
    cases v2 with
    | const c2 => exact ⟨rfl, trivial, Or.inl rfl⟩
    | lit w2 s2 =>
      dsimp only [foldGateStep, WireVal.eval]
      exact ⟨eval_foldUnary _ _ w2, wf_foldUnary _ h2, Or.inl rfl⟩
  | lit w1 s1 =>
    cases v2 with
    | const c2 =>
      dsimp only [foldGateStep, WireVal.eval]
      exact ⟨eval_foldUnary _ _ w1, wf_foldUnary _ h1, Or.inl rfl⟩
    | lit w2 s2 => exact foldGateStep_lit_spec n' out val₀ op w1 w2 s1 s2 h1 h2

private structure FoldAcc (n' : ℕ) where
  out : List B2Gate
  env : List WireVal
  kept : List Bool

private def foldOneStep (n' : ℕ) (override : ℕ → Option Bool) (j : ℕ) (g : B2Gate)
    (st : FoldAcc n') : FoldAcc n' :=
  match override j with
  | some c => ⟨st.out, st.env ++ [.const c], st.kept ++ [false]⟩
  | none =>
    let v1 := st.env.getD g.left (.const false)
    let v2 := st.env.getD g.right (.const false)
    let res := foldGateStep n' st.out g.op v1 v2
    let wasKept := decide (res.1.length ≠ st.out.length)
    ⟨res.1, st.env ++ [res.2], st.kept ++ [wasKept]⟩

private def foldGatesLoop (n' : ℕ) (override : ℕ → Option Bool) :
    ℕ → List B2Gate → FoldAcc n' → FoldAcc n'
  | _, [], st => st
  | j, g :: rest, st =>
    foldGatesLoop n' override (j + 1) rest (foldOneStep n' override j g st)

private structure FoldStructInv {n' : ℕ} (st : FoldAcc n') : Prop where
  wf : B2GatesWf n' st.out
  proper : ∀ (k : ℕ) (hk : k < st.out.length), st.out[k].isProper = true
  envWf : ∀ v ∈ st.env, v.wf (n' + st.out.length)
  outLen : st.out.length = (st.kept.filter id).length

private theorem getD_wf_of_envWf {bound : ℕ} {env : List WireVal}
    (henv : ∀ v ∈ env, v.wf bound) (i : ℕ) : (env.getD i (.const false)).wf bound := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < env.length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]
    exact henv _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
    trivial

private theorem envWf_append_singleton {bound : ℕ} {env : List WireVal} {v : WireVal}
    (henv : ∀ u ∈ env, u.wf bound) (hv : v.wf bound) :
    ∀ u ∈ env ++ [v], u.wf bound := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact henv u hu
  · rwa [List.mem_singleton.mp hu]

private theorem foldOneStep_struct {n' : ℕ} (override : ℕ → Option Bool) (j : ℕ) (g : B2Gate)
    (st : FoldAcc n') (hinv : FoldStructInv st) :
    let st' := foldOneStep n' override j g st
    FoldStructInv st' ∧
      (∃ v, st'.env = st.env ++ [v]) ∧
      (∃ b, st'.kept = st.kept ++ [b]) ∧
      st'.out.length ≤ st.out.length + 1 ∧
      (st'.out.filter fun h => isAndOp h.op).length ≤
        (st.out.filter fun h => isAndOp h.op).length + (if isAndOp g.op then 1 else 0) ∧
      (st'.out.filter fun h => isXorOp h.op).length ≤
        (st.out.filter fun h => isXorOp h.op).length + (if isXorOp g.op then 1 else 0) := by
  unfold foldOneStep
  cases override j with
  | some c =>
    dsimp only
    exact ⟨⟨hinv.wf, hinv.proper, envWf_append_singleton hinv.envWf trivial,
        by simpa using hinv.outLen⟩,
      ⟨.const c, rfl⟩, ⟨false, rfl⟩, Nat.le_succ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | none =>
    dsimp only
    set v1 := st.env.getD g.left (.const false)
    set v2 := st.env.getD g.right (.const false)
    have hsp := foldGateStep_spec n' st.out (fun _ => false) g.op v1 v2
      (getD_wf_of_envWf hinv.envWf g.left) (getD_wf_of_envWf hinv.envWf g.right)
    rcases hres : foldGateStep n' st.out g.op v1 v2 with ⟨out', v'⟩
    simp only [hres] at hsp
    rcases hsp with ⟨_, hres_wf, hcase⟩
    rcases hcase with hout | ⟨g', hout, hgl, hgr, hgprop, hand_eq, hxor_eq⟩
    · subst hout
      exact ⟨⟨hinv.wf, hinv.proper, envWf_append_singleton hinv.envWf hres_wf,
          by simpa using hinv.outLen⟩,
        ⟨v', rfl⟩, ⟨_, rfl⟩, Nat.le_succ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    · subst hout
      have hwf' : B2GatesWf n' (st.out ++ [g']) :=
        b2GatesWf_append.mpr ⟨hinv.wf, hgl, hgr, trivial⟩
      have hprop' : ∀ (k : ℕ) (hk : k < (st.out ++ [g']).length),
          (st.out ++ [g'])[k].isProper = true := by
        intro k hk
        by_cases hlt : k < st.out.length
        · rw [List.getElem_append_left hlt]
          exact hinv.proper k hlt
        · have hkeq : k = st.out.length := by simp at hk; omega
          subst hkeq
          simpa using hgprop
      have henv' := envWf_append_singleton
        (fun u hu => WireVal.wf_mono (by simp) (hinv.envWf u hu)) hres_wf
      refine ⟨⟨hwf', hprop', henv', by simp [hinv.outLen]⟩,
        ⟨v', rfl⟩, ⟨_, rfl⟩, by simp, ?_, ?_⟩
      · simp only [List.filter_append, List.length_append, List.filter_cons, hand_eq,
          List.filter_nil]
        cases isAndOp g.op <;> simp
      · simp only [List.filter_append, List.length_append, List.filter_cons, hxor_eq,
          List.filter_nil]
        cases isXorOp g.op <;> simp

private theorem foldGatesLoop_struct {n' : ℕ} (override : ℕ → Option Bool) (j : ℕ)
    (gs : List B2Gate) (st : FoldAcc n') (hinv : FoldStructInv st) :
    let st' := foldGatesLoop n' override j gs st
    FoldStructInv st' ∧
      st'.env.length = st.env.length + gs.length ∧
      st'.kept.length = st.kept.length + gs.length ∧
      st'.out.length ≤ st.out.length + gs.length ∧
      (st'.out.filter fun h => isAndOp h.op).length ≤
        (st.out.filter fun h => isAndOp h.op).length +
          (gs.filter fun h => isAndOp h.op).length ∧
      (st'.out.filter fun h => isXorOp h.op).length ≤
        (st.out.filter fun h => isXorOp h.op).length +
          (gs.filter fun h => isXorOp h.op).length := by
  induction gs generalizing j st with
  | nil => exact ⟨hinv, by simp [foldGatesLoop], by simp [foldGatesLoop], by simp [foldGatesLoop],
      by simp [foldGatesLoop], by simp [foldGatesLoop]⟩
  | cons g rest ih =>
    rcases foldOneStep_struct override j g st hinv with
      ⟨hinv1, ⟨v, henv1⟩, ⟨b, hkept1⟩, hout1, hand1, hxor1⟩
    rcases ih (j + 1) _ hinv1 with ⟨hinv2, henv2, hkept2, hout2, hand2, hxor2⟩
    have henv1_len : (foldOneStep n' override j g st).env.length = st.env.length + 1 := by
      simp [henv1]
    have hkept1_len : (foldOneStep n' override j g st).kept.length = st.kept.length + 1 := by
      simp [hkept1]
    refine ⟨hinv2, by simp only [foldGatesLoop, List.length_cons]; omega,
      by simp only [foldGatesLoop, List.length_cons]; omega,
      by simp only [foldGatesLoop, List.length_cons]; omega, ?_, ?_⟩
    · simp only [foldGatesLoop, List.filter_cons]
      cases h : isAndOp g.op <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hand1 ⊢ <;> omega
    · simp only [foldGatesLoop, List.filter_cons]
      cases h : isXorOp g.op <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hxor1 ⊢ <;> omega

private theorem foldOneStep_eval {n' : ℕ} (override : ℕ → Option Bool)
    (base j : ℕ) (g : B2Gate) (st : FoldAcc n') (hinv : FoldStructInv st)
    (hgl : g.left < base) (hgr : g.right < base) (henv_len : st.env.length = base)
    (val₀ bval : ℕ → Bool)
    (hagree : ∀ w (hw : w < base),
      (st.env[w]'(by omega)).eval (evalB2GatesFrom st.out n' val₀) = bval w)
    (hov0 : ∀ c : Bool, override j = some c → g.op (bval g.left) (bval g.right) = c) :
    let st1 := foldOneStep n' override j g st
    ∀ w (hw : w < st1.env.length),
      st1.env[w].eval (evalB2GatesFrom st1.out n' val₀) =
        if w = base then g.op (bval g.left) (bval g.right) else bval w := by
  rcases foldOneStep_struct override j g st hinv with ⟨_, ⟨vNew, henv1⟩, _⟩
  have hlen1 : (foldOneStep n' override j g st).env.length = base + 1 := by simp [henv1, henv_len]
  dsimp only
  intro w hw
  by_cases hlt : w < base
  · simp only [Nat.ne_of_lt hlt, ↓reduceIte]
    have hget : (foldOneStep n' override j g st).env[w]'hw = st.env[w]'(by omega) := by
      simp only [henv1, List.getElem_append_left (by omega : w < st.env.length)]
    rw [hget, ← hagree w hlt]
    have hvwf := hinv.envWf _ (List.getElem_mem (by omega : w < st.env.length))
    unfold foldOneStep
    cases override j with
    | some _ => rfl
    | none =>
      dsimp only
      have hsp := foldGateStep_spec n' st.out val₀ g.op
        (st.env.getD g.left (.const false)) (st.env.getD g.right (.const false))
        (getD_wf_of_envWf hinv.envWf g.left) (getD_wf_of_envWf hinv.envWf g.right)
      rcases hsp.2.2 with heq | ⟨g', heq, _⟩
      · rw [heq]
      · refine WireVal.eval_congr hvwf fun u hu => ?_
        rw [heq, evalB2GatesFrom_append, evalB2GatesFrom_lt [g'] _ _ hu]
  · have hweq : w = base := by omega
    subst hweq
    simp only [↓reduceIte]
    rcases Option.eq_none_or_eq_some (override j) with hcj | ⟨c, hcj⟩
    · set v1 := st.env.getD g.left (.const false)
      set v2 := st.env.getD g.right (.const false)
      have hsp := foldGateStep_spec n' st.out val₀ g.op v1 v2
        (getD_wf_of_envWf hinv.envWf g.left) (getD_wf_of_envWf hinv.envWf g.right)
      simp only [foldOneStep, hcj]
      have hidx : (st.env ++ [(foldGateStep n' st.out g.op v1 v2).2])[w]'(by simp [henv_len]) =
          (foldGateStep n' st.out g.op v1 v2).2 := by simp [henv_len]
      rw [hidx, hsp.1]
      simp only [v1, v2, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : g.left < st.env.length),
        List.getElem?_eq_getElem (by omega : g.right < st.env.length), Option.getD_some,
        hagree g.left hgl, hagree g.right hgr]
    · simp only [foldOneStep, hcj]
      have hidx : (st.env ++ [WireVal.const c])[w]'(by simp [henv_len]) = .const c := by
        simp [henv_len]
      rw [hidx]; exact (hov0 c hcj).symm

private theorem foldGatesLoop_eval {n' : ℕ} (override : ℕ → Option Bool)
    (base j : ℕ) (gs : List B2Gate) (st : FoldAcc n') (hinv : FoldStructInv st)
    (hwf : B2GatesWf base gs) (henv_len : st.env.length = base)
    (val₀ bval : ℕ → Bool)
    (hagree : ∀ w (hw : w < base),
      (st.env[w]'(by omega)).eval (evalB2GatesFrom st.out n' val₀) = bval w)
    (hov : ∀ m, m < gs.length → ∀ (c : Bool),
      override (j + m) = some c → evalB2GatesFrom gs base bval (base + m) = c) :
    let st' := foldGatesLoop n' override j gs st
    ∀ w (hw : w < st'.env.length),
      st'.env[w].eval (evalB2GatesFrom st'.out n' val₀) = evalB2GatesFrom gs base bval w := by
  induction gs generalizing base j st bval with
  | nil =>
    dsimp only
    intro w hw
    exact hagree w (by simpa [foldGatesLoop, henv_len] using hw)
  | cons g rest ih =>
    rcases hwf with ⟨hgl, hgr, hrest⟩
    rcases foldOneStep_struct override j g st hinv with ⟨hinv1, ⟨vNew, henv1⟩, _⟩
    have henv1_len : (foldOneStep n' override j g st).env.length = base + 1 := by
      simp [henv1, henv_len]
    have hov0 : ∀ c : Bool, override j = some c → g.op (bval g.left) (bval g.right) = c := by
      intro c hc
      have h0 := hov 0 (Nat.zero_lt_succ _) c (by simpa using hc)
      simp only [Nat.add_zero, evalB2GatesFrom] at h0
      rw [evalB2GatesFrom_lt rest (base + 1) _ (Nat.lt_succ_self base)] at h0
      simpa only [↓reduceIte] using h0
    have hagree1 := foldOneStep_eval override base j g st hinv hgl hgr henv_len val₀ bval hagree
      hov0
    exact ih (base + 1) (j + 1) _ hinv1 hrest henv1_len _ (fun w hw => hagree1 w (by omega))
      fun m hm c hc => by
        simpa only [evalB2GatesFrom, show base + 1 + m = base + (m + 1) by omega] using
          hov (m + 1) (Nat.succ_lt_succ hm) c (by rwa [show j + (m + 1) = j + 1 + m by omega])

private theorem foldGatesLoop_prefix {n' : ℕ} (override : ℕ → Option Bool) (j : ℕ)
    (gs : List B2Gate) (st : FoldAcc n') (hinv : FoldStructInv st) :
    let st' := foldGatesLoop n' override j gs st
    (∃ e, st'.env = st.env ++ e) ∧ (∃ k, st'.kept = st.kept ++ k) := by
  induction gs generalizing j st with
  | nil => exact ⟨⟨[], by simp [foldGatesLoop]⟩, ⟨[], by simp [foldGatesLoop]⟩⟩
  | cons g rest ih =>
    rcases foldOneStep_struct override j g st hinv with ⟨hinv1, ⟨v, henv1⟩, ⟨b, hkept1⟩, _⟩
    rcases ih (j + 1) _ hinv1 with ⟨⟨e, he⟩, ⟨k, hk⟩⟩
    exact ⟨⟨v :: e, by
        simp only [foldGatesLoop, he, henv1, List.append_assoc, List.singleton_append]⟩,
      ⟨b :: k, by
        simp only [foldGatesLoop, hk, hkept1, List.append_assoc, List.singleton_append]⟩⟩

private theorem foldGatesLoop_override_spec {n' : ℕ} (override : ℕ → Option Bool) (j : ℕ)
    (gs : List B2Gate) (st : FoldAcc n') (hinv : FoldStructInv st)
    (m : ℕ) (hm : m < gs.length) (c : Bool) (hov : override (j + m) = some c) :
    let st' := foldGatesLoop n' override j gs st
    st'.kept[st.kept.length + m]? = some false ∧
      st'.env[st.env.length + m]? = some (.const c) := by
  induction gs generalizing j st m with
  | nil => cases hm
  | cons g rest ih =>
    rcases foldOneStep_struct override j g st hinv with ⟨hinv1, ⟨v, henv1⟩, ⟨b, hkept1⟩, _⟩
    cases m with
    | zero =>
      simp only [Nat.add_zero] at hov ⊢
      have hst1 : foldOneStep n' override j g st =
          ⟨st.out, st.env ++ [.const c], st.kept ++ [false]⟩ := by
        simp only [foldOneStep, hov]
      rcases foldGatesLoop_prefix override (j + 1) rest _ hinv1 with ⟨⟨e, he⟩, ⟨k, hk⟩⟩
      simp only [foldGatesLoop]
      rw [he, hk, hst1]
      rw [List.getElem?_append_left (by simp), List.getElem?_append_right le_rfl,
        List.getElem?_append_left (by simp), List.getElem?_append_right le_rfl]
      simp
    | succ m' =>
      have hrec := ih (j + 1) _ hinv1 m' (Nat.lt_of_succ_lt_succ hm)
        (by rwa [show j + 1 + m' = j + (m' + 1) by omega])
      have hkl : (foldOneStep n' override j g st).kept.length = st.kept.length + 1 := by
        simp [hkept1]
      have hel : (foldOneStep n' override j g st).env.length = st.env.length + 1 := by simp [henv1]
      rw [hkl, hel, show st.kept.length + 1 + m' = st.kept.length + (m' + 1) by omega,
        show st.env.length + 1 + m' = st.env.length + (m' + 1) by omega] at hrec
      exact hrec

private theorem foldGatesLoop_size_add_constDeg_le {n' : ℕ} (override : ℕ → Option Bool) (j : ℕ)
    (gs : List B2Gate) (st : FoldAcc n') (hinv : FoldStructInv st) (w₀ : ℕ) (b : Bool)
    (hw₀ : st.env[w₀]? = some (.const b)) :
    (foldGatesLoop n' override j gs st).out.length +
      (gs.filter fun g => (g.left == w₀) || (g.right == w₀)).length ≤
        st.out.length + gs.length := by
  induction gs generalizing j st with
  | nil => simp [foldGatesLoop]
  | cons g rest ih =>
    rcases foldOneStep_struct override j g st hinv with ⟨hinv1, ⟨vNew, henv1⟩, _, hout1, _⟩
    have hlt : w₀ < st.env.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hw₀
      cases hw₀
    have hw₀' : (foldOneStep n' override j g st).env[w₀]? = some (.const b) := by
      rw [henv1, List.getElem?_append_left hlt]
      exact hw₀
    have hih := ih (j + 1) _ hinv1 hw₀'
    simp only [foldGatesLoop, List.filter_cons, List.length_cons]
    by_cases hread : ((g.left == w₀) || (g.right == w₀)) = true
    · simp only [hread, ↓reduceIte, List.length_cons]
      have hout_eq : (foldOneStep n' override j g st).out.length = st.out.length := by
        rcases Option.eq_none_or_eq_some (override j) with hcj | ⟨c, hcj⟩
        · simp only [Bool.or_eq_true, beq_iff_eq] at hread
          have hgetD : st.env.getD w₀ (.const false) = .const b := by
            simp only [List.getD_eq_getElem?_getD, hw₀, Option.getD_some]
          rcases hread with hl | hr
          · simp only [foldOneStep, hcj, hl, hgetD]
            cases st.env.getD g.right (.const false) <;> rfl
          · simp only [foldOneStep, hcj, hr, hgetD]
            cases st.env.getD g.left (.const false) <;> rfl
        · simp only [foldOneStep, hcj]
      omega
    · have hfalse : ((g.left == w₀) || (g.right == w₀)) = false := Bool.eq_false_iff.mpr hread
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      omega

private theorem foldGatesLoop_size_add_override_le {n' : ℕ} (override : ℕ → Option Bool)
    (base j : ℕ) (gs : List B2Gate) (st : FoldAcc n') (hinv : FoldStructInv st)
    (hwf : B2GatesWf base gs) (henv_len : st.env.length = base)
    (j₀ : ℕ) (hj₀ : j₀ < gs.length) (b : Bool) (hov : override (j + j₀) = some b) :
    (foldGatesLoop n' override j gs st).out.length + 1 +
      (gs.filter fun g => (g.left == base + j₀) || (g.right == base + j₀)).length ≤
        st.out.length + gs.length := by
  induction gs generalizing base j st j₀ with
  | nil => cases hj₀
  | cons g rest ih =>
    rcases hwf with ⟨hgl, hgr, hrest⟩
    rcases foldOneStep_struct override j g st hinv with ⟨hinv1, ⟨vNew, henv1⟩, _, hout1, _⟩
    have hnot_read : ((g.left == base + j₀) || (g.right == base + j₀)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨by omega, by omega⟩
    simp only [foldGatesLoop, List.filter_cons, hnot_read, Bool.false_eq_true, ↓reduceIte,
      List.length_cons]
    cases j₀ with
    | zero =>
      simp only [Nat.add_zero] at hov ⊢
      have hst1 : foldOneStep n' override j g st =
          ⟨st.out, st.env ++ [.const b], st.kept ++ [false]⟩ := by
        simp only [foldOneStep, hov]
      have hconst : (foldOneStep n' override j g st).env[base]? = some (.const b) := by
        rw [hst1, List.getElem?_append_right (by omega)]
        simp [henv_len]
      have hdeg := foldGatesLoop_size_add_constDeg_le override (j + 1) rest _ hinv1 base b hconst
      have hout_eq : (foldOneStep n' override j g st).out.length = st.out.length := by rw [hst1]
      omega
    | succ k =>
      have hel1 : (foldOneStep n' override j g st).env.length = base + 1 := by
        simp [henv1, henv_len]
      have hrec := ih (base + 1) (j + 1) _ hinv1 hrest hel1 k (Nat.lt_of_succ_lt_succ hj₀)
        (by rwa [show j + 1 + k = j + (k + 1) by omega])
      rw [show base + 1 + k = base + (k + 1) by omega] at hrec
      omega

namespace B2ListCircuit

/-- Single-pass constant/unary/same-wire folder returning `(foldedCircuit, wireEnv, keptFlags)`.
Out-of-range `.lit` entries in `initEnv` are sanitized to `.const false` so the returned circuit
is always well-formed and proper. -/
def fold {n : ℕ} (C : B2ListCircuit n) (n' : ℕ) (initEnv : List WireVal)
    (override : ℕ → Option Bool := fun _ => none) :
    B2ListCircuit n' × List WireVal × List Bool :=
  let init' := initEnv.map (WireVal.sanitize n')
  let st0 : FoldAcc n' := ⟨[], init', []⟩
  have hinv0 : FoldStructInv st0 :=
    ⟨trivial, fun _ hk => by simp [st0] at hk,
      fun v hv => by
        rcases List.mem_map.mp hv with ⟨u, _, rfl⟩
        simpa [st0] using WireVal.wf_sanitize n' u,
      rfl⟩
  let st := foldGatesLoop n' override 0 C.gates st0
  (⟨st.out, (foldGatesLoop_struct override 0 C.gates st0 hinv0).1.wf⟩, st.env, st.kept)

/-- Structural and semantic specification of `B2ListCircuit.fold`. -/
theorem fold_spec {n : ℕ} (C : B2ListCircuit n) (n' : ℕ) (initEnv : List WireVal)
    (override : ℕ → Option Bool := fun _ => none)
    (hlen : initEnv.length = n) (hwf : ∀ v ∈ initEnv, v.wf n') :
    let (C', env, kept) := C.fold n' initEnv override
    C'.isProper ∧
      C'.size ≤ C.size ∧
      C'.size = (kept.filter id).length ∧
      C'.andGateCount ≤ C.andGateCount ∧
      C'.xorGateCount ≤ C.xorGateCount ∧
      env.length = n + C.size ∧
      kept.length = C.size ∧
      (∀ v ∈ env, v.wf (n' + C'.size)) ∧
      (∀ (j : ℕ), j < C.size → ∀ (c : Bool),
        override j = some c → kept[j]? = some false ∧ env[n + j]? = some (.const c)) ∧
      ∀ (x : Fin n → Bool) (y : Fin n' → Bool),
        (∀ (i : ℕ) (hi : i < n),
          (initEnv[i]'(by omega)).eval (initBoolWireVal y) = x ⟨i, hi⟩) →
        (∀ (m : ℕ), m < C.gates.length → ∀ c : Bool,
          override m = some c → C.evalWire x (n + m) = c) →
        ∀ (w : ℕ) (hw : w < env.length),
          env[w].eval (C'.evalWire y) = C.evalWire x w := by
  have hsan : initEnv.map (WireVal.sanitize n') = initEnv := map_sanitize_eq_self hwf
  let st0 : FoldAcc n' := ⟨[], initEnv, []⟩
  have hinv0 : FoldStructInv st0 :=
    ⟨trivial, fun _ hk => by simp [st0] at hk, fun v hv => by simpa [st0] using hwf v hv, rfl⟩
  have hstr := foldGatesLoop_struct override 0 C.gates st0 hinv0
  rcases hstr with ⟨hinvF, henvF, hkeptF, houtF, handF, hxorF⟩
  simp only [fold, hsan]
  refine ⟨hinvF.proper, by simpa [size, st0] using houtF, hinvF.outLen,
    by simpa [andGateCount, st0] using handF, by simpa [xorGateCount, st0] using hxorF,
    by simpa [size, st0, hlen] using henvF, by simpa [size, st0] using hkeptF,
    hinvF.envWf, fun j hj c hc => ?_, fun x y hxy hov w hw => ?_⟩
  · simpa only [st0, hlen, List.length_nil, Nat.zero_add] using
      foldGatesLoop_override_spec override 0 C.gates st0 hinv0 j hj c (by simpa using hc)
  · exact foldGatesLoop_eval override n 0 C.gates st0 hinv0 C.wf (by simpa [st0] using hlen)
      (initBoolWireVal y) (initBoolWireVal x)
      (fun i hi => by
        simp only [st0, evalB2GatesFrom, initBoolWireVal, hi, ↓reduceDIte]
        exact hxy i hi)
      (fun m hm c hc => by
        simpa only [evalWire, Nat.zero_add] using hov m hm c (by simpa using hc))
      w hw

/-- Folding with a constant entry `initEnv[w₀]? = some (.const b)` eliminates at least
`C.wireDeg w₀` gates (for any gate override). -/
theorem fold_size_add_wireDeg_le {n : ℕ} (C : B2ListCircuit n) (n' : ℕ) (initEnv : List WireVal)
    (override : ℕ → Option Bool := fun _ => none)
    (hwf : ∀ v ∈ initEnv, v.wf n') {w₀ : ℕ} {b : Bool} (hw₀ : initEnv[w₀]? = some (.const b)) :
    (C.fold n' initEnv override).1.size + C.wireDeg w₀ ≤ C.size := by
  have hsan : initEnv.map (WireVal.sanitize n') = initEnv := map_sanitize_eq_self hwf
  let st0 : FoldAcc n' := ⟨[], initEnv, []⟩
  have hinv0 : FoldStructInv st0 :=
    ⟨trivial, fun _ hk => by simp [st0] at hk, fun v hv => by simpa [st0] using hwf v hv, rfl⟩
  simpa only [fold, hsan, size, wireDeg, st0, List.length_nil, Nat.zero_add] using
    foldGatesLoop_size_add_constDeg_le override 0 C.gates st0 hinv0 w₀ b hw₀

/-- Folding with an overridden gate `j₀ < C.size` (`override j₀ = some b`) eliminates at least
`1 + C.wireDeg (n + j₀)` gates (gate `j₀` itself and every downstream gate reading it). -/
theorem fold_size_add_override_le {n : ℕ} (C : B2ListCircuit n) (n' : ℕ) (initEnv : List WireVal)
    (override : ℕ → Option Bool) (hlen : initEnv.length = n) (hwf : ∀ v ∈ initEnv, v.wf n')
    {j₀ : ℕ} (hj₀ : j₀ < C.size) {b : Bool} (hov : override j₀ = some b) :
    (C.fold n' initEnv override).1.size + 1 + C.wireDeg (n + j₀) ≤ C.size := by
  have hsan : initEnv.map (WireVal.sanitize n') = initEnv := map_sanitize_eq_self hwf
  let st0 : FoldAcc n' := ⟨[], initEnv, []⟩
  have hinv0 : FoldStructInv st0 :=
    ⟨trivial, fun _ hk => by simp [st0] at hk, fun v hv => by simpa [st0] using hwf v hv, rfl⟩
  simpa only [fold, hsan, size, wireDeg, st0, List.length_nil, Nat.zero_add] using
    foldGatesLoop_size_add_override_le override n 0 C.gates st0 hinv0 C.wf
      (by simpa [st0] using hlen) j₀ hj₀ b (by simpa using hov)

private theorem computesLit_of_fold_eval {n n' : ℕ} {C : B2ListCircuit n} {C' : B2ListCircuit n'}
    {env : List WireVal} (henv_len : env.length = n + C.size)
    (henv_wf : ∀ v ∈ env, v.wf (n' + C'.size))
    {g : (Fin n' → Bool) → Fin n → Bool}
    (heval : ∀ (y : Fin n' → Bool) (w : ℕ) (hw : w < env.length),
      env[w].eval (C'.evalWire y) = C.evalWire (g y) w)
    {f : (Fin n → Bool) → Bool} (hf : C.computesLit f) :
    C'.computesLit (fun y => f (g y)) := by
  rcases hf with ⟨c, hc⟩ | ⟨w, hw, neg, hwx⟩
  · exact Or.inl ⟨c, fun y => hc (g y)⟩
  · have hw' : w < env.length := by omega
    have hvwf := henv_wf _ (List.getElem_mem hw')
    cases hv : env[w]'hw' with
    | const c =>
      refine Or.inl ⟨c ^^ neg, fun y => ?_⟩
      dsimp only
      have hy := heval y w hw'
      rw [hv] at hy
      rw [← hwx (g y), ← hy]; rfl
    | lit u s =>
      rw [hv] at hvwf
      refine Or.inr ⟨u, hvwf, s ^^ neg, fun y => ?_⟩
      dsimp only
      have hy := heval y w hw'
      rw [hv] at hy
      simp only [WireVal.eval] at hy
      rw [← hwx (g y), ← hy]
      cases C'.evalWire y u <;> cases s <;> cases neg <;> rfl

/-- Simplify `C` into a proper circuit with no more gates and no more `AND` gates, preserving all
computed literals. -/
def simplify {n : ℕ} (C : B2ListCircuit n) : B2ListCircuit n :=
  (C.fold n (List.ofFn fun i : Fin n => WireVal.lit i.val false)).1

/-- Full specification of `B2ListCircuit.simplify`. -/
theorem simplify_spec {n : ℕ} (C : B2ListCircuit n) :
    C.simplify.isProper ∧
      C.simplify.size ≤ C.size ∧
      C.simplify.andGateCount ≤ C.andGateCount ∧
      ∀ f : (Fin n → Bool) → Bool, C.computesLit f → C.simplify.computesLit f := by
  let init := List.ofFn fun i : Fin n => WireVal.lit i.val false
  have hwf : ∀ v ∈ init, v.wf n := by
    intro v hv
    rcases List.mem_ofFn.mp hv with ⟨i, rfl⟩
    exact i.isLt
  rcases C.fold_spec n init (fun _ => none) (by simp [init]) hwf with
    ⟨hprop, hsz, _, hand, _, henv_len, _, henv_wf, _, hev⟩
  refine ⟨hprop, hsz, hand, fun f hf => ?_⟩
  exact computesLit_of_fold_eval henv_len henv_wf (g := id)
    (fun y w hw => hev y y
      (fun i hi => by
        simp only [init, List.getElem_ofFn, WireVal.eval, Bool.xor_false, initBoolWireVal, hi,
          ↓reduceDIte])
      (fun _ _ _ h => by cases h) w hw)
    hf

/-- `B2ListCircuit.simplify` does not increase the number of `XOR`-type gates. -/
theorem xorGateCount_simplify_le {n : ℕ} (C : B2ListCircuit n) :
    C.simplify.xorGateCount ≤ C.xorGateCount := by
  let init := List.ofFn fun i : Fin n => WireVal.lit i.val false
  have hwf : ∀ v ∈ init, v.wf n := fun v hv => by
    rcases List.mem_ofFn.mp hv with ⟨i, rfl⟩
    exact i.isLt
  rcases C.fold_spec n init (fun _ => none) (by simp [init]) hwf with ⟨_, _, _, _, hxor, _⟩
  exact hxor

private def restrictInitEnv {n : ℕ} (i : Fin (n + 1)) (b : Bool) : List WireVal :=
  List.ofFn fun k : Fin (n + 1) =>
    if k.val < i.val then .lit k.val false
    else if k.val = i.val then .const b
    else .lit (k.val - 1) false

private theorem restrictInitEnv_wf {n : ℕ} (i : Fin (n + 1)) (b : Bool) :
    ∀ v ∈ restrictInitEnv i b, v.wf n := by
  intro v hv
  rcases List.mem_ofFn.mp hv with ⟨k, rfl⟩
  split_ifs with hlt heq
  · simp only [WireVal.wf]; omega
  · trivial
  · simp only [WireVal.wf]; omega

private theorem eval_restrictInitEnv {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool)
    (k : ℕ) (hk : k < n + 1) :
    ((restrictInitEnv i b)[k]'(by simp [restrictInitEnv, hk])).eval (initBoolWireVal y) =
      Fin.insertNth (α := fun _ => Bool) i b y ⟨k, hk⟩ := by
  simp only [restrictInitEnv, List.getElem_ofFn]
  split_ifs with hlt heq
  · have hfi : (⟨k, hk⟩ : Fin (n + 1)) = i.succAbove ⟨k, by omega⟩ := by
      ext; simp [Fin.succAbove, Fin.lt_def, hlt]
    rw [hfi, Fin.insertNth_apply_succAbove (α := fun _ => Bool)]
    simp only [WireVal.eval, Bool.xor_false, initBoolWireVal, show k < n by omega, ↓reduceDIte]
  · have hfi : (⟨k, hk⟩ : Fin (n + 1)) = i := Fin.ext heq
    rw [hfi, Fin.insertNth_apply_same (α := fun _ => Bool)]; rfl
  · have hfi : (⟨k, hk⟩ : Fin (n + 1)) = i.succAbove ⟨k - 1, by omega⟩ := by
      ext
      have hle : i ≤ (⟨k - 1, by omega⟩ : Fin n).castSucc := by
        simp only [Fin.le_def, Fin.val_castSucc]; omega
      rw [Fin.succAbove_of_le_castSucc i ⟨k - 1, by omega⟩ hle]
      simp only [Fin.val_succ]; omega
    rw [hfi, Fin.insertNth_apply_succAbove (α := fun _ => Bool)]
    simp only [WireVal.eval, Bool.xor_false, initBoolWireVal, show k - 1 < n by omega, ↓reduceDIte]

/-- Restrict input `i : Fin (n + 1)` of `C` to Boolean constant `b`, folding all constant and
unary gates that arise. -/
def restrictInput {n : ℕ} (C : B2ListCircuit (n + 1)) (i : Fin (n + 1)) (b : Bool) :
    B2ListCircuit n :=
  (C.fold n (restrictInitEnv i b)).1

/-- Full specification of `B2ListCircuit.restrictInput`: produces a proper circuit, eliminates at
least `C.wireDeg i.val` gates, never increases `andGateCount`, and computes every restricted
literal `fun y => f (Fin.insertNth i b y)`. -/
theorem restrictInput_spec {n : ℕ} (C : B2ListCircuit (n + 1)) (i : Fin (n + 1)) (b : Bool) :
    (C.restrictInput i b).isProper ∧
      (C.restrictInput i b).size + C.wireDeg i.val ≤ C.size ∧
      (C.restrictInput i b).andGateCount ≤ C.andGateCount ∧
      ∀ f : (Fin (n + 1) → Bool) → Bool,
        C.computesLit f →
        (C.restrictInput i b).computesLit
          (fun y => f (Fin.insertNth (α := fun _ => Bool) i b y)) := by
  have hwf := restrictInitEnv_wf i b
  have hlen : (restrictInitEnv i b).length = n + 1 := by simp [restrictInitEnv]
  rcases C.fold_spec n (restrictInitEnv i b) (fun _ => none) hlen hwf with
    ⟨hprop, _, _, hand, _, henv_len, _, henv_wf, _, hev⟩
  have hi_const : (restrictInitEnv i b)[i.val]? = some (.const b) := by
    rw [List.getElem?_eq_getElem (by simpa [hlen] using i.isLt)]
    simp only [restrictInitEnv, List.getElem_ofFn, Nat.lt_irrefl, ↓reduceIte]
  have hdeg : (C.restrictInput i b).size + C.wireDeg i.val ≤ C.size :=
    C.fold_size_add_wireDeg_le n (restrictInitEnv i b) (fun _ => none) hwf hi_const
  refine ⟨hprop, hdeg, hand, fun f hf => ?_⟩
  exact computesLit_of_fold_eval henv_len henv_wf (g := Fin.insertNth (α := fun _ => Bool) i b)
    (fun y w hw => hev (Fin.insertNth (α := fun _ => Bool) i b y) y (eval_restrictInitEnv i b y)
      (fun _ _ _ h => by cases h) w hw)
    hf

private theorem no_gate_reads_of_wireDeg_zero {n : ℕ} (C : B2ListCircuit n) {d : ℕ}
    (hdead : C.wireDeg d = 0) {m : ℕ} (hm : m < C.gates.length) :
    C.gates[m].left ≠ d ∧ C.gates[m].right ≠ d := by
  have hmem := List.getElem_mem hm
  have hempty : C.gates.filter (fun g => (g.left == d) || (g.right == d)) = [] :=
    List.eq_nil_of_length_eq_zero hdead
  have hfalse : ((C.gates[m].left == d) || (C.gates[m].right == d)) = false := by
    by_contra hne
    have htrue : ((C.gates[m].left == d) || (C.gates[m].right == d)) = true :=
      Bool.eq_true_of_not_eq_false hne
    have : C.gates[m] ∈ C.gates.filter (fun g => (g.left == d) || (g.right == d)) :=
      List.mem_filter.mpr ⟨hmem, htrue⟩
    rw [hempty] at this; cases this
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfalse
  exact hfalse

private def shiftDown (d w : ℕ) : ℕ :=
  if w < d then w else w - 1

private theorem eraseIdx_getElem_case {α : Type*} (l : List α) {j k : ℕ}
    (hj : j < l.length) (hk : k < (l.eraseIdx j).length) :
    (l.eraseIdx j)[k] =
      if h : k < j then l[k]'(by rw [List.length_eraseIdx_of_lt hj] at hk; omega)
      else l[k + 1]'(by rw [List.length_eraseIdx_of_lt hj] at hk; omega) := by
  split_ifs with h
  · exact List.getElem_eraseIdx_of_lt hk h
  · exact List.getElem_eraseIdx_of_ge hk (Nat.le_of_not_lt h)

/-- Delete a dead gate `j : Fin C.size` (with `C.wireDeg (n + j.val) = 0`), shifting all wire
indices above `n + j.val` down by `1`. -/
def dropDeadGate {n : ℕ} (C : B2ListCircuit n) (j : Fin C.size)
    (hdead : C.wireDeg (n + j.val) = 0) : B2ListCircuit n where
  gates := (C.gates.eraseIdx j.val).map fun g =>
    ⟨g.op, shiftDown (n + j.val) g.left, shiftDown (n + j.val) g.right⟩
  wf := by
    rw [b2GatesWf_iff_forall]
    intro k hk
    rw [List.length_map] at hk
    rw [List.getElem_map, eraseIdx_getElem_case C.gates j.isLt hk]
    have hwfAll := b2GatesWf_iff_forall.mp C.wf
    split_ifs with hlt
    · have hwf := hwfAll k (by rw [List.length_eraseIdx_of_lt j.isLt] at hk; omega)
      simp only [shiftDown]; split_ifs <;> omega
    · have hm : k + 1 < C.gates.length := by rw [List.length_eraseIdx_of_lt j.isLt] at hk; omega
      have hwf := hwfAll (k + 1) hm
      have hne := no_gate_reads_of_wireDeg_zero C hdead hm
      simp only [shiftDown]; split_ifs <;> omega

private theorem dropDeadGate_isProper {n : ℕ} (C : B2ListCircuit n) (j : Fin C.size)
    (hdead : C.wireDeg (n + j.val) = 0) (hp : C.isProper) :
    (C.dropDeadGate j hdead).isProper := by
  intro k hk
  simp only [dropDeadGate, List.length_map] at hk
  simp only [dropDeadGate, List.getElem_map, eraseIdx_getElem_case C.gates j.isLt hk]
  have hsh_inj : ∀ a b, a ≠ n + j.val → b ≠ n + j.val → a ≠ b →
      shiftDown (n + j.val) a ≠ shiftDown (n + j.val) b := by
    intro a b ha hb hab
    unfold shiftDown
    split_ifs <;> omega
  have hstep : ∀ (m : ℕ) (hm : m < C.gates.length),
      (B2Gate.mk C.gates[m].op (shiftDown (n + j.val) C.gates[m].left)
        (shiftDown (n + j.val) C.gates[m].right)).isProper = true := by
    intro m hm
    have hpm := hp m hm
    have hne := no_gate_reads_of_wireDeg_zero C hdead hm
    simp only [B2Gate.isProper, Bool.and_eq_true, bne_iff_ne] at hpm ⊢
    exact ⟨hsh_inj _ _ hne.1 hne.2 hpm.1, hpm.2⟩
  split_ifs with hlt
  · exact hstep k (by rw [List.length_eraseIdx_of_lt j.isLt] at hk; omega)
  · exact hstep (k + 1) (by rw [List.length_eraseIdx_of_lt j.isLt] at hk; omega)

private theorem length_filter_eraseIdx_le {α : Type*} (l : List α) (i : ℕ) (p : α → Bool) :
    ((l.eraseIdx i).filter p).length ≤ (l.filter p).length := by
  induction l generalizing i with
  | nil => simp
  | cons a tl ih =>
    cases i with
    | zero =>
      simp only [List.eraseIdx_zero, List.tail_cons, List.filter_cons]
      cases p a <;> simp
    | succ k =>
      simp only [List.eraseIdx_cons_succ, List.filter_cons]
      have h := ih k
      cases p a <;> simp <;> omega

private theorem dropDeadGate_evalWire {n : ℕ} (C : B2ListCircuit n) (j : Fin C.size)
    (hdead : C.wireDeg (n + j.val) = 0) (x : Fin n → Bool) :
    ∀ w < n + C.size, w ≠ n + j.val →
      (C.dropDeadGate j hdead).evalWire x (shiftDown (n + j.val) w) = C.evalWire x w := by
  have hjlt : j.val < C.gates.length := j.isLt
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hne
    by_cases hin : w < n
    · have hsh : shiftDown (n + j.val) w = w := ite_eq_left (by omega)
      rw [hsh, (C.dropDeadGate j hdead).evalWire_input x hin, C.evalWire_input x hin]
    · have hm : w - n < C.gates.length := by
        unfold size at hw
        omega
      have hwf := (b2GatesWf_iff_forall.mp C.wf) (w - n) hm
      have hner := no_gate_reads_of_wireDeg_zero C hdead hm
      let k := if w < n + j.val then w - n else w - n - 1
      have hk : k < (C.gates.eraseIdx j.val).length := by
        rw [List.length_eraseIdx_of_lt hjlt]
        dsimp only [k]
        split_ifs <;> omega
      have hsh : shiftDown (n + j.val) w = n + k := by
        unfold shiftDown
        dsimp only [k]
        split_ifs <;> omega
      have hgate : (C.dropDeadGate j hdead).gates[k]'(by simp [dropDeadGate, hk]) =
          ⟨C.gates[w - n].op, shiftDown (n + j.val) C.gates[w - n].left,
            shiftDown (n + j.val) C.gates[w - n].right⟩ := by
        simp only [dropDeadGate, List.getElem_map, eraseIdx_getElem_case C.gates hjlt hk]
        split_ifs with hlt
        · have hidx : k = w - n := by
            dsimp only [k] at hlt ⊢
            split_ifs at hlt ⊢ <;> omega
          simp only [hidx]
        · have hidx : k + 1 = w - n := by
            dsimp only [k] at hlt ⊢
            split_ifs at hlt ⊢ <;> omega
          simp only [hidx]
      rw [hsh, (C.dropDeadGate j hdead).evalWire_gate x (by simp [dropDeadGate, hk]), hgate]
      conv_rhs => rw [show w = n + (w - n) by omega]
      rw [C.evalWire_gate x hm]
      dsimp only
      have hsz : C.size = C.gates.length := rfl
      rw [ih _ (by omega) (by omega) hner.1, ih _ (by omega) (by omega) hner.2]

/-- Full specification of `B2ListCircuit.dropDeadGate`: shrinks size by `1`, preserves properness,
never increases `andGateCount`, and preserves evaluation of every wire `w ≠ n + j.val`. -/
theorem dropDeadGate_spec {n : ℕ} (C : B2ListCircuit n) (j : Fin C.size)
    (hdead : C.wireDeg (n + j.val) = 0) :
    (C.dropDeadGate j hdead).size = C.size - 1 ∧
      (C.isProper → (C.dropDeadGate j hdead).isProper) ∧
      (C.dropDeadGate j hdead).andGateCount ≤ C.andGateCount ∧
      ∀ (x : Fin n → Bool) (w : ℕ), w < n + C.size → w ≠ n + j.val →
        (C.dropDeadGate j hdead).evalWire x (if w < n + j.val then w else w - 1) =
          C.evalWire x w := by
  refine ⟨by simp [size, dropDeadGate, List.length_eraseIdx_of_lt j.isLt],
    dropDeadGate_isProper C j hdead, ?_,
    fun x w hw hne => dropDeadGate_evalWire C j hdead x w hw hne⟩
  simp only [andGateCount, dropDeadGate, List.filter_map, List.length_map]
  exact length_filter_eraseIdx_le C.gates j.val fun g => isAndOp g.op

end B2ListCircuit

/-! ### Section 5: Multi-Output `B2MultiCircuit` and Canonical `fullSignature 2 Bool` Bridge -/

/-- Multi-output `B₂` list circuit extending `B2ListCircuit n` with `m` output wire pointers. -/
structure B2MultiCircuit (n m : ℕ) extends B2ListCircuit n where
  /-- Output wire pointers. -/
  outputs : Fin m → Fin (n + gates.length)

namespace B2MultiCircuit

/-- Evaluate a `B2MultiCircuit` on input `x : Fin n → Bool`. -/
@[expose] def eval {n m : ℕ} (C : B2MultiCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun i => C.evalWire x (C.outputs i).val

/-- Number of affine gates in `C`. -/
@[expose] def affCount {n m : ℕ} (C : B2MultiCircuit n m) : ℕ :=
  b2AffCount C.gates

/-- Number of non-affine (`AND`-type) gates in `C`. -/
@[expose] def nonAffCount {n m : ℕ} (C : B2MultiCircuit n m) : ℕ :=
  b2NonAffCount C.gates

private theorem innerGates_eq_multiaryGates {n g : ℕ} (p : Program (fullSignature 2 Bool) n g) :
    p.innerGates = p.multiaryGates := by
  ext k
  simp only [Program.mem_innerGates, Program.mem_multiaryGates]
  cases (p.lines k).op <;> simp [fullSignature]

private def buildFullB2Program {n : ℕ} :
    (gs : List B2Gate) → ∀ {g : ℕ}, Program (fullSignature 2 Bool) n g →
      B2GatesWf (n + g) gs → Σ s : ℕ, Program (fullSignature 2 Bool) n s
  | [], g, p, _ => ⟨g, p⟩
  | gate :: gs, g, p, ⟨hl, hr, hrest⟩ =>
    let line : Line (fullSignature 2 Bool) n g :=
      ⟨.fn fun t => gate.op (t 0) (t 1), ![Wire.ofNat gate.left hl, Wire.ofNat gate.right hr]⟩
    buildFullB2Program gs (p.gate line) (by rw [← Nat.add_assoc]; exact hrest)

private theorem buildFullB2Program_size {n : ℕ} (gs : List B2Gate) {g : ℕ}
    (p : Program (fullSignature 2 Bool) n g) (hwf : B2GatesWf (n + g) gs) :
    (buildFullB2Program gs p hwf).1 = g + gs.length := by
  induction gs generalizing g with
  | nil => simp only [buildFullB2Program, List.length_nil, Nat.add_zero]
  | cons gate gs ih =>
    rcases hwf with ⟨hl, hr, hrest⟩
    simp only [buildFullB2Program, List.length_cons]
    rw [ih]; omega

private theorem buildFullB2Program_inner {n : ℕ} (gs : List B2Gate) {g : ℕ}
    (p : Program (fullSignature 2 Bool) n g) (hwf : B2GatesWf (n + g) gs) :
    (buildFullB2Program gs p hwf).2.innerGates.card = p.innerGates.card + gs.length := by
  induction gs generalizing g with
  | nil => simp only [buildFullB2Program, List.length_nil, Nat.add_zero]
  | cons gate gs ih =>
    rcases hwf with ⟨hl, hr, hrest⟩
    dsimp only [buildFullB2Program]
    rw [List.length_cons, ih, innerGates_eq_multiaryGates,
      Program.card_multiaryGates_gate_of_le _ _ (by simp [fullSignature]),
      ← innerGates_eq_multiaryGates]
    omega

private theorem buildFullB2Program_trace {n : ℕ} (gs : List B2Gate) {g : ℕ}
    (p : Program (fullSignature 2 Bool) n g) (hwf : B2GatesWf (n + g) gs)
    (x : Fin n → Bool) (val : ℕ → Bool)
    (hagree : ∀ w (hw : w < n + g), p.trace fullInterpretation x (Wire.ofNat w hw) = val w)
    (w : ℕ) (hw : w < n + (buildFullB2Program gs p hwf).1) :
    (buildFullB2Program gs p hwf).2.trace fullInterpretation x (Wire.ofNat w hw) =
      evalB2GatesFrom gs (n + g) val w := by
  induction gs generalizing g val with
  | nil => exact hagree w hw
  | cons gate gs ih =>
    rcases hwf with ⟨hl, hr, hrest⟩
    dsimp only [buildFullB2Program, evalB2GatesFrom]
    let line : Line (fullSignature 2 Bool) n g :=
      ⟨.fn fun t => gate.op (t 0) (t 1), ![Wire.ofNat gate.left hl, Wire.ofNat gate.right hr]⟩
    have hstep : ∀ u (hu : u < n + (g + 1)),
        (p.gate line).trace fullInterpretation x (Wire.ofNat u hu) =
          if u = n + g then gate.op (val gate.left) (val gate.right) else val u :=
      fun u hu => by
        by_cases he : u = n + g
        · subst he
          have hlast : (Wire.ofNat (n + g) hu : Wire n (g + 1)) = Wire.gate (Fin.last g) :=
            Wire.toNat_injective (by simp only [Wire.toNat_ofNat, Wire.toNat_gate, Fin.val_last])
          rw [hlast]
          simp only [↓reduceIte]
          change (p.gate line).eval fullInterpretation x (Fin.last g) = _
          rw [Program.eval_gate_last]
          change gate.op (p.trace fullInterpretation x (Wire.ofNat gate.left hl))
            (p.trace fullInterpretation x (Wire.ofNat gate.right hr)) = _
          rw [hagree _ hl, hagree _ hr]
        · have hlt : u < n + g := by omega
          have hcast : (Wire.ofNat u hu : Wire n (g + 1)) = (Wire.ofNat u hlt).castSucc :=
            Wire.toNat_injective (by simp only [Wire.toNat_ofNat, Wire.toNat_castSucc])
          rw [hcast, ite_eq_right (fun h => absurd h he), Program.trace_gate_castSucc, hagree u hlt]
    simpa only [Nat.add_assoc] using ih (p.gate line) _ _ hstep hw

/-- Forward canonical bridge embedding `B2MultiCircuit n m` 1-to-1 into
`Circuit (fullSignature 2 Bool) n m`. -/
def toCanonical {n m : ℕ} (C : B2MultiCircuit n m) : Circuit (fullSignature 2 Bool) n m :=
  let built := buildFullB2Program C.gates (Program.empty : Program (fullSignature 2 Bool) n 0) C.wf
  have hsize : built.1 = C.gates.length := by
    simpa only [Nat.zero_add] using buildFullB2Program_size C.gates Program.empty C.wf
  ⟨built.2, fun i =>
    Wire.ofNat (C.outputs i).val (by rw [hsize]; exact (C.outputs i).isLt)⟩

/-- `B2MultiCircuit.toCanonical` preserves total gate count. -/
@[simp] theorem size_toCanonical {n m : ℕ} (C : B2MultiCircuit n m) :
    C.toCanonical.size = C.gates.length := by
  simpa only [toCanonical, Nat.zero_add] using
    buildFullB2Program_size C.gates (Program.empty : Program (fullSignature 2 Bool) n 0) C.wf

/-- `B2MultiCircuit.toCanonical` has inner size equal to `C.gates.length`. -/
@[simp] theorem innerSize_toCanonical {n m : ℕ} (C : B2MultiCircuit n m) :
    C.toCanonical.innerSize = C.gates.length := by
  have hempty : (Program.empty : Program (fullSignature 2 Bool) n 0).innerGates.card = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun k => Fin.elim0 k)
  simpa only [toCanonical, Circuit.innerSize, hempty, Nat.zero_add] using
    buildFullB2Program_inner C.gates (Program.empty : Program (fullSignature 2 Bool) n 0) C.wf

/-- `B2MultiCircuit.toCanonical` preserves evaluation under `fullInterpretation`. -/
theorem eval_toCanonical {n m : ℕ} (C : B2MultiCircuit n m) (x : Fin n → Bool) :
    C.toCanonical.eval fullInterpretation x = C.eval x := by
  funext i
  dsimp only [Circuit.eval, toCanonical, Function.comp_apply]
  exact buildFullB2Program_trace C.gates (Program.empty : Program (fullSignature 2 Bool) n 0)
    C.wf x (initBoolWireVal x)
    (fun w hw => by
      have hwn : w < n := by omega
      have hinp : (Wire.ofNat w hw : Wire n 0) = Wire.input ⟨w, hwn⟩ :=
        Wire.toNat_injective (by simp only [Wire.toNat_ofNat, Wire.toNat_input])
      simp only [hinp, initBoolWireVal, hwn, ↓reduceDIte, Program.trace_input])
    (C.outputs i).val
      (by rw [buildFullB2Program_size, Nat.zero_add]; exact (C.outputs i).isLt)

private def b2GatesOfProgram {n : ℕ} :
    ∀ {g : ℕ}, Program (fullSignature 2 Bool) n g → List B2Gate
  | _, .empty => []
  | _, .gate q line =>
    let g1 : B2Gate := match line.op, line.wires with
      | .con b, _ => ⟨fun _ _ => b, 0, 0⟩
      | .fn f, w =>
        ⟨fun u v => f ![u, v], Wire.toNat (w (0 : Fin 2)), Wire.toNat (w (1 : Fin 2))⟩
    b2GatesOfProgram q ++ [g1]

private theorem b2GatesOfProgram_length {n g : ℕ} (p : Program (fullSignature 2 Bool) n g) :
    (b2GatesOfProgram p).length = g := by
  induction p with
  | empty => rfl
  | gate q line ih => simp only [b2GatesOfProgram, List.length_append, List.length_singleton, ih]

private theorem b2GatesOfProgram_wf {n g : ℕ} (hn : 0 < n)
    (p : Program (fullSignature 2 Bool) n g) : B2GatesWf n (b2GatesOfProgram p) := by
  induction p with
  | empty => trivial
  | @gate g q line ih =>
    refine b2GatesWf_append.mpr ⟨ih, ?_⟩
    rw [b2GatesOfProgram_length]
    rcases line with ⟨op, w⟩
    cases op with
    | con b => exact ⟨by dsimp only; omega, by dsimp only; omega, trivial⟩
    | fn f => exact ⟨Wire.toNat_lt (w (0 : Fin 2)), Wire.toNat_lt (w (1 : Fin 2)), trivial⟩

private theorem evalB2GatesFrom_ofProgram {n g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (x : Fin n → Bool) (w : Wire n g) :
    evalB2GatesFrom (b2GatesOfProgram p) n (initBoolWireVal x) (Wire.toNat w) =
      p.trace fullInterpretation x w := by
  induction p with
  | empty =>
    cases w with
    | input i =>
      simp only [b2GatesOfProgram, evalB2GatesFrom, initBoolWireVal, Wire.toNat_input, i.isLt,
        ↓reduceDIte, Program.trace_input]
    | gate k => exact k.elim0
  | @gate g q line ih =>
    refine Wire.lastCases ?_ (fun w' => ?_) w
    · simp only [b2GatesOfProgram, evalB2GatesFrom_append, b2GatesOfProgram_length,
        Wire.toNat_gate, Fin.val_last]
      change _ = (q.gate line).eval fullInterpretation x (Fin.last g)
      rw [Program.eval_gate_last]
      rcases line with ⟨op, ws⟩
      cases op with
      | con b => simp only [evalB2GatesFrom, ↓reduceIte]; rfl
      | fn f =>
        simp only [evalB2GatesFrom, ↓reduceIte, ih]
        change f _ = f _
        congr 1
        funext j
        rcases j with ⟨_ | _ | _, hj⟩
        · rfl
        · rfl
        · omega
    · rw [Wire.toNat_castSucc, Program.trace_gate_castSucc, b2GatesOfProgram,
        evalB2GatesFrom_append, b2GatesOfProgram_length,
        evalB2GatesFrom_lt _ _ _ (Wire.toNat_lt w'), ih w']

/-- Reverse canonical bridge converting any `Circuit (fullSignature 2 Bool) n m` (`0 < n`) 1-to-1
into `B2MultiCircuit n m` (turning nullary constants into affine gates). -/
def ofCanonical {n m : ℕ} (hn : 0 < n) (c : Circuit (fullSignature 2 Bool) n m) :
    B2MultiCircuit n m where
  gates := b2GatesOfProgram c.program
  wf := b2GatesOfProgram_wf hn c.program
  outputs i := ⟨Wire.toNat (c.outputs i), by
    rw [b2GatesOfProgram_length]; exact Wire.toNat_lt _⟩

/-- `B2MultiCircuit.ofCanonical` preserves total gate count. -/
@[simp] theorem size_ofCanonical {n m : ℕ} (hn : 0 < n)
    (c : Circuit (fullSignature 2 Bool) n m) :
    (ofCanonical hn c).size = c.size :=
  b2GatesOfProgram_length c.program

/-- `B2MultiCircuit.ofCanonical` preserves total gate count (`affCount + nonAffCount = c.size`). -/
theorem counts_ofCanonical {n m : ℕ} (hn : 0 < n)
    (c : Circuit (fullSignature 2 Bool) n m) :
    (ofCanonical hn c).affCount + (ofCanonical hn c).nonAffCount = c.size :=
  (b2AffCount_add_b2NonAffCount _).trans (b2GatesOfProgram_length c.program)

/-- Every non-affine gate counted by `B2MultiCircuit.ofCanonical` comes from a binary inner gate
(constants are affine), so `nonAffCount ≤ c.innerSize`. -/
theorem nonAffCount_ofCanonical_le_innerSize {n m : ℕ} (hn : 0 < n)
    (c : Circuit (fullSignature 2 Bool) n m) :
    (ofCanonical hn c).nonAffCount ≤ c.innerSize := by
  rcases c with ⟨p, outs⟩
  change b2NonAffCount (b2GatesOfProgram p) ≤ p.innerGates.card
  clear outs
  induction p with
  | empty => exact Nat.zero_le _
  | @gate g q line ih =>
    simp only [b2GatesOfProgram, b2NonAffCount_append]
    rw [innerGates_eq_multiaryGates]
    rcases line with ⟨op, ws⟩
    cases op with
    | con b =>
      rw [Program.card_multiaryGates_gate_of_lt _ _ (by simp [fullSignature]),
        ← innerGates_eq_multiaryGates]
      have haff : isAffineOp (fun _ _ => b) = true := by cases b <;> decide
      simp only [b2NonAffCount, haff, ↓reduceIte, add_zero]
      exact ih
    | fn f =>
      rw [Program.card_multiaryGates_gate_of_le _ _ (by simp [fullSignature]),
        ← innerGates_eq_multiaryGates]
      simp only [b2NonAffCount, add_zero]
      split_ifs <;> omega

/-- `B2MultiCircuit.ofCanonical` preserves evaluation under `fullInterpretation`. -/
theorem eval_ofCanonical {n m : ℕ} (hn : 0 < n)
    (c : Circuit (fullSignature 2 Bool) n m) (x : Fin n → Bool) :
    (ofCanonical hn c).eval x = c.eval fullInterpretation x := by
  funext i
  exact evalB2GatesFrom_ofProgram c.program x (c.outputs i)

end B2MultiCircuit

end Cslib.Circuits.Boolean
