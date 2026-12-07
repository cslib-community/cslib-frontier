/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
public import CslibFrontier.Computability.TreeEval.Ary.Basic
public import CslibFrontier.Computability.TreeEval.Ary.Packed.Executable
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Binary Tree-Evaluation reduction for unbounded-fan-in `{NOT, AND, OR, XOR}` circuits

This module provides the binary Tree Evaluation reduction layer following
[SibgatullinWilliams2026] and [Shalunov2025]. It defines
the canonical unbounded-fan-in `{NOT, AND, OR, XOR}` circuit value problem
(`UnboundedXorCircuitValue`, using `Unbounded.extSignature`,
`Unbounded.extInterpretation (modGate 2)`, and `Unbounded.encExtCircuit 1`) and reduces evaluating
any `g`-gate circuit on `n` inputs with block width `b ≥ 1` to a height-`≤ g / b` **binary
(`d = 2`)** Tree Evaluation instance of value width `b` (`circuitSubtree`).

## Source → Lean mapping

* **Circuit value problem & encoding**: `UnboundedXorCircuitValue` and
  `encUnboundedXorCircuitValue` formalize single-output unbounded-fan-in `{NOT, AND, OR, XOR}`
  circuits (`Unbounded.extSignature` under `Unbounded.extInterpretation (modGate 2)`, where
  `modGate 2` is parity and arity-0 `AND`/`OR` encode constants `true`/`false`), paired with an
  input `BitString n`.
* **De Morgan embedding**: `deMorganToUnboundedXor` and `embedDeMorganInstance` embed canonical
  fan-in-2 De Morgan `CircuitValue` instances into `UnboundedXorCircuitValue` while preserving
  gate count and output bit (`embedDeMorganInstance_eval`).
* **Binary Tree Evaluation reduction**: `circuitSubtree`, `evalBlockStep`, and `nodeCoords`
  realize the `b`-gate block-partition reduction to height-`≤ g / b` binary `TreeEval.Ary.Tree`
  without any fan-in or wire-count bound (`eval_circuitSubtree_output`, `nodeAt_circuitSubtree`),
  together with the packed `QueryGate` counter-assignment unpacking bridge
  (`unpackBits_counterAssignment_eq_testBit`).
* **Scope**: the explicit 4-operation streaming interface (`opKindOfNat`,
  `opInit`, `opStep`) and binary-tree indexing are formalization choices supporting the reduction.

## Mathematical construction

Partition the gates `0, …, g - 1` into contiguous blocks `B_j = {j * b, …, j * b + b - 1}`.
Because `AND`, `OR`, and `XOR` (`modGate 2`) are associative and commutative on `Bool` (and `NOT`
reads a single wire), the contribution of inputs and earlier blocks `B_0, …, B_{i-1}` to every gate
in `B_j` compresses to a single bit per gate (`b` bits per block). Define the height-`i` binary
subtree `circuitSubtree n gates x b j i` (`0 ≤ i ≤ j`):
* at `i = 0` (leaf): folds input wires `< n` into each gate of `B_j`, and when `j = 0` completes
  intra-block wires of `B_0`;
* at `i > 0` (internal binary gate): child `0` is `(j, i - 1)` (accumulator `acc_{j, i - 1}`) and
  child `1` is `(i - 1, i - 1)` (completed block values `V_{i - 1}`). The local gate folds all
  wires from `B_{i - 1}` into `acc_{j, i - 1}`, and when `i = j` finishes intra-block wires of
  `B_j` in program order to produce `V_j`.

Consequently, rooting the binary tree at `(g_out / b, g_out / b)` yields a perfect binary tree of
height `g_out / b ≤ g / b` and value length `b` whose root bit `g_out % b` equals the circuit's
output (`eval_circuitSubtree_output`), regardless of gate fan-ins or wire count.

## Main definitions

* `Cslib.Complexity.UnboundedCircuitSpace.UnboundedXorCircuitValue`,
  `encUnboundedXorCircuitValue`: the unbounded-fan-in `{NOT, AND, OR, XOR}` circuit value problem
  and its binary encoding.
* `Cslib.Complexity.UnboundedCircuitSpace.opKindOfNat`, `opInit`, `opStep`: uniform 4-operation
  streaming accumulator interface for `{NOT, AND, OR, XOR}`.
* `Cslib.Complexity.UnboundedCircuitSpace.evalBlockStepList`, `evalBlockStep`: unified one-pass
  local block transition covering both leaf and internal nodes.
* `Cslib.Complexity.UnboundedCircuitSpace.circuitSubtree`, `nodeCoords`: binary Tree Evaluation
  instance and root-to-node coordinate walk.

## Main results

* `Cslib.Complexity.UnboundedCircuitSpace.eval_circuitSubtree_output`: exact root-bit agreement
  with `Circuit.eval (Unbounded.extInterpretation (modGate 2))`.
* `Cslib.Complexity.UnboundedCircuitSpace.nodeAt_circuitSubtree`: exact correspondence between
  `Tree.nodeAt` along a binary path and `nodeCoords`.
* `Cslib.Complexity.UnboundedCircuitSpace.unpackBits_counterAssignment_eq_testBit`: packed
  base-`2 ^ m` grid digits unpack directly via `Nat.testBit`.

## References

* [D. Sibgatullin and R. Williams, *Space-Efficient Simulations Beyond Multitape Turing Machines*,
  ECCC TR26-223, 2026][SibgatullinWilliams2026]
* [Y. Shalunov, *Improved Bounds on the Space Complexity of Circuit Evaluation*,
  arXiv:2504.20950, 2025][Shalunov2025]
-/

public section

namespace Cslib.Complexity.UnboundedCircuitSpace

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString
open Cslib.TreeEval.Ary Cslib.TreeEval.Ary.Packed
open Turing.MultiTapeTM

/-! ### 1. Canonical `{NOT, AND, OR, XOR}` Circuit Value Problem -/

/-- **Unbounded-fan-in `{NOT, AND, OR, XOR}` circuit value problem**: single-output circuits over
`Unbounded.extSignature` evaluated with `modGate 2` (unbounded-fan-in XOR / parity) paired with an
input of their arity whose output is `true`. -/
@[expose] def UnboundedXorCircuitValue :
    Set (Σ n, Circuit Unbounded.extSignature n 1 × BitString n) :=
  {p | let ⟨_, c, x⟩ := p; c.eval (Unbounded.extInterpretation (modGate 2)) x 0 = true}

theorem mem_UnboundedXorCircuitValue {n : ℕ} {c : Circuit Unbounded.extSignature n 1}
    {x : BitString n} :
    (⟨n, c, x⟩ : Σ n, Circuit Unbounded.extSignature n 1 × BitString n) ∈
      UnboundedXorCircuitValue ↔
      c.eval (Unbounded.extInterpretation (modGate 2)) x 0 = true :=
  Iff.rfl

/-- Canonical binary encoding of `UnboundedXorCircuitValue` instances: the framed binary circuit
encoding `Unbounded.encExtCircuit 1` followed by the raw input bit string. -/
@[expose] def encUnboundedXorCircuitValue :
    (Σ n, Circuit Unbounded.extSignature n 1 × BitString n) ↪ List Bool :=
  ⟨fun ⟨n, c, x⟩ => encProd (Unbounded.encExtCircuit 1) encBits (⟨n, c⟩, List.ofFn x), by
    rintro ⟨n, c, x⟩ ⟨n', c', x'⟩ h
    obtain ⟨hc, hx⟩ := Prod.ext_iff.1 ((encProd (Unbounded.encExtCircuit 1) encBits).injective h)
    obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.1 hc
    obtain rfl := eq_of_heq hc
    obtain rfl := List.ofFn_injective hx
    rfl⟩

theorem encUnboundedXorCircuitValue_apply {n : ℕ}
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n) :
    encUnboundedXorCircuitValue ⟨n, c, x⟩ =
      encProd (Unbounded.encExtCircuit 1) encBits (⟨n, c⟩, List.ofFn x) :=
  rfl

/-- Embedding of fan-in-2 De Morgan circuits (`Boolean.signature`) into unbounded-fan-in
`{NOT, AND, OR, XOR}` circuits (`Unbounded.extSignature`), preserving exact gate count. -/
@[expose] def deMorganToUnboundedXor : Boolean.signature.Hom Unbounded.extSignature :=
  Unbounded.toExt.comp Unbounded.deMorganToUnbounded

instance preserves_deMorganToUnboundedXor :
    deMorganToUnboundedXor.Preserves Boolean.interpretation
      (Unbounded.extInterpretation (modGate 2)) :=
  ⟨fun op x => Unbounded.preserves_deMorganToUnbounded.interpret_eq op x⟩

/-- Mapping a De Morgan circuit instance into `UnboundedXorCircuitValue` preserves output and
exact gate count. -/
@[expose] def embedDeMorganInstance :
    (Σ n, Circuit Boolean.signature n 1 × BitString n) →
    Σ n, Circuit Unbounded.extSignature n 1 × BitString n
  | ⟨n, c, x⟩ => ⟨n, c.mapOp deMorganToUnboundedXor, x⟩

theorem embedDeMorganInstance_eval {n : ℕ}
    (c : Circuit Boolean.signature n 1) (x : BitString n) :
    (c.mapOp deMorganToUnboundedXor).eval (Unbounded.extInterpretation (modGate 2)) x 0 =
      c.eval Boolean.interpretation x 0 :=
  congrFun (Circuit.eval_mapOp (φ := deMorganToUnboundedXor)
    (I := Boolean.interpretation) (J := Unbounded.extInterpretation (modGate 2)) c x) 0

/-! ### 2. Streaming accumulator semantics for `{NOT, AND, OR, XOR}` -/

/-- Classify an `Unbounded.ExtOp.toNat` code into `0 = NOT`, `1 = AND`, `2 = OR`, `3 = XOR`. -/
@[expose] def opKindOfNat (code : ℕ) : ℕ :=
  if code = 0 then 0 else (code - 1) % 3 + 1

/-- Initial accumulator bit for operation kind `k`: `true` for `AND` (`k = 1`), `false` for
`NOT` (`k = 0`), `OR` (`k = 2`), and `XOR` (`k = 3`). -/
@[expose] def opInit (k : ℕ) : Bool :=
  decide (k = 1)

/-- One streaming fold step combining accumulator `acc` with wire value `bit` under kind `k`. -/
@[expose] def opStep (k : ℕ) (acc bit : Bool) : Bool :=
  if k = 0 then !bit
  else if k = 1 then acc && bit
  else if k = 2 then acc || bit
  else xor acc bit

@[simp] theorem opKindOfNat_not : opKindOfNat (Unbounded.ExtOp.ac .not).toNat = 0 := rfl

@[simp] theorem opKindOfNat_and (m : ℕ) :
    opKindOfNat (Unbounded.ExtOp.ac (.and m)).toNat = 1 := by
  dsimp only [opKindOfNat, Unbounded.ExtOp.toNat]
  split_ifs <;> omega

@[simp] theorem opKindOfNat_or (m : ℕ) :
    opKindOfNat (Unbounded.ExtOp.ac (.or m)).toNat = 2 := by
  dsimp only [opKindOfNat, Unbounded.ExtOp.toNat]
  split_ifs <;> omega

@[simp] theorem opKindOfNat_gate (m : ℕ) :
    opKindOfNat (Unbounded.ExtOp.gate m).toNat = 3 := by
  dsimp only [opKindOfNat, Unbounded.ExtOp.toNat]
  split_ifs <;> omega

private theorem opStep_comm {k : ℕ} (hk : k ≠ 0) (a b₁ b₂ : Bool) :
    opStep k (opStep k a b₁) b₂ = opStep k (opStep k a b₂) b₁ := by
  simp only [opStep, hk, ↓reduceIte]
  split_ifs <;> cases a <;> cases b₁ <;> cases b₂ <;> rfl

/-- Fold a gate's wire list over wires satisfying predicate `pred`. -/
private def evalGateRegion (k : ℕ) (ws : List ℕ) (init : Bool)
    (pred : ℕ → Bool) (val : ℕ → Bool) : Bool :=
  ws.foldl (fun acc w => if pred w then opStep k acc (val w) else acc) init

private theorem evalGateRegion_opStep_comm {k : ℕ} (hk : k ≠ 0) (ws : List ℕ)
    (init b : Bool) (pred : ℕ → Bool) (val : ℕ → Bool) :
    evalGateRegion k ws (opStep k init b) pred val =
      opStep k (evalGateRegion k ws init pred val) b := by
  induction ws generalizing init with
  | nil => rfl
  | cons w rest ih =>
    simp only [evalGateRegion, List.foldl_cons] at ih ⊢
    cases pred w
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih init
    · simp only [↓reduceIte]
      rw [opStep_comm hk]
      exact ih (opStep k init (val w))

private theorem evalGateRegion_union_of_ne_zero {k : ℕ} (hk : k ≠ 0) (ws : List ℕ)
    (init : Bool) (p₁ p₂ : ℕ → Bool) (val : ℕ → Bool)
    (hdisj : ∀ w ∈ ws, ¬ (p₁ w = true ∧ p₂ w = true)) :
    evalGateRegion k ws (evalGateRegion k ws init p₁ val) p₂ val =
      evalGateRegion k ws init (fun w => p₁ w || p₂ w) val := by
  induction ws generalizing init with
  | nil => rfl
  | cons w rest ih =>
    have hw := hdisj w List.mem_cons_self
    have hrest : ∀ u ∈ rest, ¬ (p₁ u = true ∧ p₂ u = true) :=
      fun u hu => hdisj u (List.mem_cons_of_mem w hu)
    simp only [evalGateRegion, List.foldl_cons] at ih ⊢
    by_cases h1 : p₁ w = true <;> by_cases h2 : p₂ w = true
    · exact absurd ⟨h1, h2⟩ hw
    · have h2f : p₂ w = false := Bool.eq_false_iff.mpr h2
      simp only [h1, h2f, ↓reduceIte, Bool.false_eq_true, Bool.true_or]
      exact ih (opStep k init (val w)) hrest
    · have h1f : p₁ w = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, h2, ↓reduceIte, Bool.false_eq_true, Bool.false_or]
      change evalGateRegion k rest (opStep k (evalGateRegion k rest init p₁ val) (val w)) p₂ val =
        evalGateRegion k rest (opStep k init (val w)) (fun u => p₁ u || p₂ u) val
      rw [← evalGateRegion_opStep_comm hk rest init (val w) p₁ val]
      exact ih (opStep k init (val w)) hrest
    · have h1f : p₁ w = false := Bool.eq_false_iff.mpr h1
      have h2f : p₂ w = false := Bool.eq_false_iff.mpr h2
      simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      exact ih init hrest

/-- Disjoint regions combine cleanly for every `{NOT, AND, OR, XOR}` gate: folding `p₁` then `p₂`
equals a single pass over `p₁ || p₂`. -/
private theorem evalGateRegion_union (op : Unbounded.ExtOp) (ws : List ℕ)
    (har : ws.length = op.arity) (init : Bool) (p₁ p₂ : ℕ → Bool) (val : ℕ → Bool)
    (hdisj : ∀ w ∈ ws, ¬ (p₁ w = true ∧ p₂ w = true)) :
    evalGateRegion (opKindOfNat op.toNat) ws
      (evalGateRegion (opKindOfNat op.toNat) ws init p₁ val) p₂ val =
      evalGateRegion (opKindOfNat op.toNat) ws init (fun w => p₁ w || p₂ w) val := by
  cases op with
  | ac op' =>
    cases op' with
    | not =>
      rcases ws with _ | ⟨w₀, _ | ⟨_, _⟩⟩
      · simp at har
      · have hd := hdisj w₀ List.mem_cons_self
        simp only [evalGateRegion, List.foldl_cons, List.foldl_nil]
        by_cases h1 : p₁ w₀ = true <;> by_cases h2 : p₂ w₀ = true
        · exact absurd ⟨h1, h2⟩ hd
        · have h2f : p₂ w₀ = false := Bool.eq_false_iff.mpr h2
          simp [h1, h2f]
        · have h1f : p₁ w₀ = false := Bool.eq_false_iff.mpr h1
          simp [h1f, h2]
        · have h1f : p₁ w₀ = false := Bool.eq_false_iff.mpr h1
          have h2f : p₂ w₀ = false := Bool.eq_false_iff.mpr h2
          simp [h1f, h2f]
      · simp at har
    | and m => exact evalGateRegion_union_of_ne_zero (by simp) ws init p₁ p₂ val hdisj
    | or m => exact evalGateRegion_union_of_ne_zero (by simp) ws init p₁ p₂ val hdisj
  | gate m => exact evalGateRegion_union_of_ne_zero (by simp) ws init p₁ p₂ val hdisj

private theorem evalGateRegion_congr {k : ℕ} {ws : List ℕ} {init : Bool}
    {p₁ p₂ : ℕ → Bool} {v₁ v₂ : ℕ → Bool}
    (hp : ∀ w ∈ ws, p₁ w = p₂ w)
    (hv : ∀ w ∈ ws, p₁ w = true → v₁ w = v₂ w) :
    evalGateRegion k ws init p₁ v₁ = evalGateRegion k ws init p₂ v₂ := by
  induction ws generalizing init with
  | nil => rfl
  | cons w rest ih =>
    simp only [evalGateRegion, List.foldl_cons]
    have hpw := hp w List.mem_cons_self
    rw [hpw]
    cases h2 : p₂ w
    · exact ih (fun u hu => hp u (List.mem_cons_of_mem w hu))
        (fun u hu => hv u (List.mem_cons_of_mem w hu))
    · have hvw := hv w List.mem_cons_self (hpw.trans h2)
      rw [hvw]
      exact ih (fun u hu => hp u (List.mem_cons_of_mem w hu))
        (fun u hu => hv u (List.mem_cons_of_mem w hu))

private theorem foldl_and_eq_decide (ws : List ℕ) (val : ℕ → Bool) :
    ws.foldl (fun acc w => acc && val w) true = decide (∀ w ∈ ws, val w = true) := by
  have aux : ∀ (l : List ℕ) (a : Bool),
      l.foldl (fun acc w => acc && val w) a = (a && decide (∀ w ∈ l, val w = true)) := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons w rest ih =>
      intro a
      simp only [List.foldl_cons, ih]
      cases a <;> cases h : val w <;> simp [h]
  simpa using aux ws true

private theorem foldl_or_eq_decide (ws : List ℕ) (val : ℕ → Bool) :
    ws.foldl (fun acc w => acc || val w) false = decide (∃ w ∈ ws, val w = true) := by
  have aux : ∀ (l : List ℕ) (a : Bool),
      l.foldl (fun acc w => acc || val w) a = (a || decide (∃ w ∈ l, val w = true)) := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons w rest ih =>
      intro a
      simp only [List.foldl_cons, ih]
      cases a <;> cases h : val w <;> simp [h]
  simpa using aux ws false

private theorem foldl_xor_eq_countP (ws : List ℕ) (val : ℕ → Bool) :
    ws.foldl (fun acc w => xor acc (val w)) false = decide (ws.countP val % 2 ≠ 0) := by
  have aux : ∀ (l : List ℕ) (a : Bool),
      l.foldl (fun acc w => xor acc (val w)) a = xor a (decide (l.countP val % 2 ≠ 0)) := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons w rest ih =>
      intro a
      simp only [List.foldl_cons, ih, List.countP_cons]
      cases a <;> cases val w <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        rcases Nat.mod_two_eq_zero_or_one (rest.countP val) with h | h <;>
        simp [Nat.add_mod, h]
  simpa using aux ws false

private theorem countP_eq_card_fin (ws : List ℕ) (val : ℕ → Bool) :
    ws.countP val = (Finset.univ.filter fun a : Fin ws.length => val ws[a.val] = true).card := by
  have hmap : ws = List.ofFn fun a : Fin ws.length => ws[a.val] :=
    List.ext_getElem (by simp) fun i hi₁ hi₂ => by simp
  conv_lhs => rw [hmap]
  rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange ws.length).filter _)]
  congr 1
  ext a
  simp

/-- Folding over all wires of a valid `{NOT, AND, OR, XOR}` gate agrees with
`Unbounded.extInterpretation (modGate 2)`. -/
private theorem evalGateRegion_all_eq_interpretation (op : Unbounded.ExtOp) (ws : List ℕ)
    (har : ws.length = op.arity) (val : ℕ → Bool) :
    evalGateRegion (opKindOfNat op.toNat) ws (opInit (opKindOfNat op.toNat))
      (fun _ => true) val =
      Unbounded.extInterpretation (modGate 2) op
        (fun a => ws[a.val]?.elim false val) := by
  cases op with
  | ac op' =>
    cases op' with
    | not =>
      rcases ws with _ | ⟨w₀, _ | ⟨_, _⟩⟩
      · simp at har
      · simp [evalGateRegion, opInit, opStep]
      · simp at har
    | and m =>
      have hbody : evalGateRegion (opKindOfNat (Unbounded.ExtOp.ac (.and m)).toNat) ws
          (opInit (opKindOfNat (Unbounded.ExtOp.ac (.and m)).toNat)) (fun _ => true) val =
          ws.foldl (fun acc w => acc && val w) true := by
        simp [evalGateRegion, opInit, opStep]
      rw [hbody, foldl_and_eq_decide, Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
        Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · intro h a
        have ha : a.val < ws.length := lt_of_lt_of_eq a.isLt har.symm
        rw [List.getElem?_eq_getElem ha]
        exact h ws[a.val] (List.getElem_mem ha)
      · intro h w hw
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hw
        have ha := h ⟨idx, lt_of_lt_of_eq hidx har⟩
        rw [List.getElem?_eq_getElem hidx] at ha
        exact ha
    | or m =>
      have hbody : evalGateRegion (opKindOfNat (Unbounded.ExtOp.ac (.or m)).toNat) ws
          (opInit (opKindOfNat (Unbounded.ExtOp.ac (.or m)).toNat)) (fun _ => true) val =
          ws.foldl (fun acc w => acc || val w) false := by
        simp [evalGateRegion, opInit, opStep]
      rw [hbody, foldl_or_eq_decide, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
        Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · rintro ⟨w, hw, hvw⟩
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hw
        refine ⟨⟨idx, lt_of_lt_of_eq hidx har⟩, ?_⟩
        rw [List.getElem?_eq_getElem hidx]
        exact hvw
      · rintro ⟨a, ha⟩
        have hlt : a.val < ws.length := lt_of_lt_of_eq a.isLt har.symm
        rw [List.getElem?_eq_getElem hlt] at ha
        exact ⟨ws[a.val], List.getElem_mem hlt, ha⟩
  | gate m =>
    have hbody : evalGateRegion (opKindOfNat (Unbounded.ExtOp.gate m).toNat) ws
        (opInit (opKindOfNat (Unbounded.ExtOp.gate m).toNat)) (fun _ => true) val =
        ws.foldl (fun acc w => xor acc (val w)) false := by
      simp [evalGateRegion, opInit, opStep]
    rw [hbody, foldl_xor_eq_countP, countP_eq_card_fin, Unbounded.extInterpretation_gate, modGate]
    have hcard : (Finset.univ.filter fun a : Fin ws.length => val ws[a.val] = true).card =
        (Finset.univ.filter fun a : Fin m => ws[a.val]?.elim false val = true).card := by
      refine Finset.card_bij
        (fun (a : Fin ws.length) _ => (⟨a.val, lt_of_lt_of_eq a.isLt har⟩ : Fin m)) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rw [List.getElem?_eq_getElem a.isLt]
        exact ha
      · intro _ _ _ _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro a ha
        have hlt : a.val < ws.length := lt_of_lt_of_eq a.isLt har.symm
        refine ⟨⟨a.val, hlt⟩, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rw [List.getElem?_eq_getElem hlt] at ha
        exact ha
    rw [hcard]

/-! ### 3. Unified one-pass block transition and binary `TreeEval` instance -/

/-- Unified one-pass evaluation of gate `j * b + t` within block transition `(j, i)`. -/
@[expose] def evalBlockGate (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) (out : List Bool) (t : ℕ) : Bool :=
  if h : j * b + t < gates.length then
    let g := gates[j * b + t]
    let k := opKindOfNat g.1.toNat
    let init := if i = 0 then opInit k else acc t
    g.2.foldl (fun cur w =>
      if i = 0 ∧ w < n then
        opStep k cur (x.getD w false)
      else if 0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b then
        opStep k cur (V (w - (n + (i - 1) * b)))
      else if i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t then
        opStep k cur (out.getD (w - (n + j * b)) false)
      else
        cur) init
  else
    false

/-- Prefix of the block output list after computing the first `len` gates of block `j`. -/
@[expose] def evalBlockPrefix (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) (len : ℕ) : List Bool :=
  (List.range len).foldl (fun out t => out ++ [evalBlockGate n gates x b j i acc V out t]) []

theorem evalBlockPrefix_succ (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) (len : ℕ) :
    evalBlockPrefix n gates x b j i acc V (len + 1) =
      evalBlockPrefix n gates x b j i acc V len ++
        [evalBlockGate n gates x b j i acc V (evalBlockPrefix n gates x b j i acc V len) len] := by
  simp only [evalBlockPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_evalBlockPrefix (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) (len : ℕ) :
    (evalBlockPrefix n gates x b j i acc V len).length = len := by
  induction len with
  | zero => rfl
  | succ len ih => simp [evalBlockPrefix_succ, ih]

private theorem getD_evalBlockPrefix_of_lt (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) {t len : ℕ} (ht : t < len) :
    (evalBlockPrefix n gates x b j i acc V len).getD t false =
      evalBlockGate n gates x b j i acc V (evalBlockPrefix n gates x b j i acc V t) t := by
  induction len with
  | zero => omega
  | succ len ih =>
    rw [evalBlockPrefix_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with hlt | rfl
    · rw [List.getD_append _ _ _ _ (by rw [length_evalBlockPrefix]; exact hlt)]
      exact ih hlt
    · rw [List.getD_append_right _ _ _ _ (by rw [length_evalBlockPrefix])]
      simp [length_evalBlockPrefix]

/-- Full `b`-bit list produced by unified block transition `(j, i)`. -/
@[expose] def evalBlockStepList (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) : List Bool :=
  evalBlockPrefix n gates x b j i acc V b

/-- Unified `b`-bit block transition function. -/
@[expose] def evalBlockStep (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) : Fin b → Bool :=
  fun t => (evalBlockStepList n gates x b j i acc V).getD t.val false

/-- Binary (`d = 2`) gate function at internal node `(j, i)` (`i ≥ 1`). -/
@[expose] def circuitGate (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) : Cslib.TreeEval.Ary.Gate 2 b :=
  fun children =>
    evalBlockStep n gates x b j i
      (fun t => if h : t < b then children 0 ⟨t, h⟩ else false)
      (fun t => if h : t < b then children 1 ⟨t, h⟩ else false)

/-- Height-`i` binary Tree Evaluation subtree rooted at coordinates `(j, i)` (`i ≤ j`). -/
@[expose] def circuitSubtree (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b : ℕ) : (j i : ℕ) → i ≤ j → Tree 2 b i
  | j, 0, _ =>
    .leaf (evalBlockStep n gates x b j 0 (fun _ => false) (fun _ => false))
  | j, i' + 1, hij =>
    .node (circuitGate n gates x b j (i' + 1)) fun a =>
      if a.val = 0 then circuitSubtree n gates x b j i' (by omega)
      else circuitSubtree n gates x b i' i' le_rfl

/-- Walk a binary path from root `(j_out, j_out)`: child `0` keeps `j` and decrements `i`,
child `1` jumps to `(i - 1, i - 1)`. -/
@[expose] def nodeCoords (j_out : ℕ) (path : List ℕ) : ℕ × ℕ :=
  path.foldl (fun ji c => (if c = 0 then ji.1 else ji.2 - 1, ji.2 - 1)) (j_out, j_out)

/-- Along any valid binary path `path` of length `≤ j_out`, `nodeAt` of the root subtree lands on
the exact leaf or internal gate indexed by `nodeCoords j_out (path.map Fin.val)`. -/
private theorem nodeAt_circuitSubtree_gen (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b : ℕ) :
    ∀ {j i : ℕ} (hij : i ≤ j) (path : List (Fin 2)),
      let ji := (path.map Fin.val).foldl
        (fun p c => (if c = 0 then p.1 else p.2 - 1, p.2 - 1)) (j, i)
      (circuitSubtree n gates x b j i hij).nodeAt path =
        if path.length < i then
          .gate (circuitGate n gates x b ji.1 ji.2)
        else if path.length = i then
          .leaf (evalBlockStep n gates x b ji.1 0 (fun _ => false) (fun _ => false))
        else
          .none := by
  intro j i
  induction i generalizing j with
  | zero =>
    intro hij path
    cases path with
    | nil => simp [circuitSubtree]
    | cons a rest => simp [circuitSubtree, Tree.nodeAt]
  | succ i' ih =>
    intro hij path
    cases path with
    | nil => simp [circuitSubtree]
    | cons a rest =>
      simp only [circuitSubtree, Tree.nodeAt_node_cons, List.map_cons, List.foldl_cons,
        List.length_cons]
      have hsub : i' + 1 - 1 = i' := by omega
      rw [hsub]
      by_cases ha : a.val = 0
      · simp only [ha, ↓reduceIte]
        have hih := ih (j := j) (by omega) rest
        simpa only [Nat.succ_lt_succ_iff, Nat.succ.injEq] using hih
      · simp only [ha, ↓reduceIte]
        have hih := ih (j := i') le_rfl rest
        simpa only [Nat.succ_lt_succ_iff, Nat.succ.injEq] using hih

theorem nodeAt_circuitSubtree (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j_out : ℕ) (path : List (Fin 2)) :
    let ji := nodeCoords j_out (path.map Fin.val)
    (circuitSubtree n gates x b j_out j_out le_rfl).nodeAt path =
      if path.length < j_out then
        .gate (circuitGate n gates x b ji.1 ji.2)
      else if path.length = j_out then
        .leaf (evalBlockStep n gates x b ji.1 0 (fun _ => false) (fun _ => false))
      else
        .none :=
  nodeAt_circuitSubtree_gen n gates x b le_rfl path

/-- Coordinate invariant along any path of length `≤ j_out`: `ji.2 = j_out - path.length` and
`ji.2 ≤ ji.1 ≤ j_out`. -/
theorem nodeCoords_bounds (j_out : ℕ) (path : List ℕ) (hlen : path.length ≤ j_out) :
    (nodeCoords j_out path).2 = j_out - path.length ∧
      (nodeCoords j_out path).2 ≤ (nodeCoords j_out path).1 ∧
      (nodeCoords j_out path).1 ≤ j_out := by
  have aux : ∀ (l : List ℕ) (j i : ℕ), l.length ≤ i → i ≤ j → j ≤ j_out →
      let p := l.foldl (fun ji c => (if c = 0 then ji.1 else ji.2 - 1, ji.2 - 1)) (j, i)
      p.2 = i - l.length ∧ p.2 ≤ p.1 ∧ p.1 ≤ j_out := by
    intro l
    induction l with
    | nil => intro j i _ hij hj; exact ⟨by simp, hij, hj⟩
    | cons c rest ih =>
      intro j i hlen hij hj
      simp only [List.length_cons, List.foldl_cons] at hlen ⊢
      have hrec := ih (if c = 0 then j else i - 1) (i - 1) (by omega)
        (by split_ifs <;> omega) (by split_ifs <;> omega)
      refine ⟨?_, hrec.2.1, hrec.2.2⟩
      omega
  exact aux path j_out j_out hlen le_rfl le_rfl

/-! ### 4. Exact correctness of the binary Tree-Evaluation reduction -/

private theorem evalBlockGate_eq_evalGateRegion (n : ℕ)
    (gates : List (Unbounded.ExtOp × List ℕ)) (x : List Bool) (b j i : ℕ)
    (acc V : ℕ → Bool) (out : List Bool) (t : ℕ) (val : ℕ → Bool)
    (hv : j * b + t < gates.length)
    (hval : ∀ w ∈ gates[j * b + t].2,
      (i = 0 ∧ w < n → x.getD w false = val w) ∧
      (0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b → V (w - (n + (i - 1) * b)) = val w) ∧
      (i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t → out.getD (w - (n + j * b)) false = val w)) :
    evalBlockGate n gates x b j i acc V out t =
      evalGateRegion (opKindOfNat gates[j * b + t].1.toNat) gates[j * b + t].2
        (if i = 0 then opInit (opKindOfNat gates[j * b + t].1.toNat) else acc t)
        (fun w =>
          decide ((i = 0 ∧ w < n) ∨
            (0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b) ∨
            (i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t)))
        val := by
  simp only [evalBlockGate, hv, ↓reduceDIte, evalGateRegion]
  set k := opKindOfNat gates[j * b + t].1.toNat
  set init := if i = 0 then opInit k else acc t
  have aux : ∀ (l : List ℕ) (a : Bool),
      (∀ w ∈ l,
        (i = 0 ∧ w < n → x.getD w false = val w) ∧
        (0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b → V (w - (n + (i - 1) * b)) = val w) ∧
        (i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t → out.getD (w - (n + j * b)) false = val w)) →
      l.foldl (fun cur w =>
        if i = 0 ∧ w < n then opStep k cur (x.getD w false)
        else if 0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b then
          opStep k cur (V (w - (n + (i - 1) * b)))
        else if i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t then
          opStep k cur (out.getD (w - (n + j * b)) false)
        else cur) a =
      l.foldl (fun cur w =>
        if decide ((i = 0 ∧ w < n) ∨
          (0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b) ∨
          (i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t)) then opStep k cur (val w) else cur) a := by
    intro l
    induction l with
    | nil => intro a _; rfl
    | cons w rest ih =>
      intro a h
      have hw := h w List.mem_cons_self
      have hrest := fun u hu => h u (List.mem_cons_of_mem w hu)
      simp only [List.foldl_cons]
      have hite3 : ∀ {P₁ P₂ P₃ : Prop} [Decidable P₁] [Decidable P₂] [Decidable P₃]
          {v₁ v₂ v₃ v d : Bool}, (P₁ → v₁ = v) → (P₂ → v₂ = v) → (P₃ → v₃ = v) →
          (if P₁ then v₁ else if P₂ then v₂ else if P₃ then v₃ else d) =
            (if decide (P₁ ∨ P₂ ∨ P₃) then v else d) := by
        intro P₁ P₂ P₃ _ _ _ v₁ v₂ v₃ v d h₁ h₂ h₃
        by_cases hp1 : P₁
        · simp [hp1, h₁ hp1]
        · by_cases hp2 : P₂
          · simp [hp1, hp2, h₂ hp2]
          · by_cases hp3 : P₃
            · simp [hp1, hp2, hp3, h₃ hp3]
            · simp [hp1, hp2, hp3]
      rw [hite3 (fun h1 => congrArg (opStep k a) (hw.1 h1))
        (fun h2 => congrArg (opStep k a) (hw.2.1 h2))
        (fun h3 => congrArg (opStep k a) (hw.2.2 h3))]
      exact ih _ hrest
  exact aux gates[j * b + t].2 init hval

/-- **Main algebraic correctness of the binary Tree Evaluation reduction**:
for any well-formed `{NOT, AND, OR, XOR}` gate list `gates` on `x.length` inputs and positive
block width `b`, every subtree `(j, i)` (`i ≤ j`) evaluates to:
* for `i < j`: the partial fold `acc_{j, i}` over wires `< x.length + i * b`;
* for `i = j`: the exact `evalCode` gate values of block `j`. -/
private theorem eval_circuitSubtree {gates : List (Unbounded.ExtOp × List ℕ)}
    {x : List Bool} {b : ℕ} (hb : 0 < b)
    (hwf : Program.IsCodeFrom Unbounded.extSignature x.length 0 gates) :
    let trace := evalCode (Unbounded.extInterpretation (modGate 2)) false x gates
    ∀ (j i : ℕ) (hij : i ≤ j) (t : Fin b),
      (circuitSubtree x.length gates x b j i hij).eval t =
        if hv : j * b + t.val < gates.length then
          if i < j then
            evalGateRegion (opKindOfNat gates[j * b + t.val].1.toNat) gates[j * b + t.val].2
              (opInit (opKindOfNat gates[j * b + t.val].1.toNat))
              (fun w => decide (w < x.length + i * b))
              (fun w => trace.getD w false)
          else
            trace.getD (x.length + (j * b + t.val)) false
        else false := by
  intro trace j i
  induction i generalizing j with
  | zero =>
    intro hij
    -- Prove by strong induction on `t.val < b`
    have hpref : ∀ (len : ℕ), len ≤ b → ∀ t < len,
        (evalBlockPrefix x.length gates x b j 0 (fun _ => false)
          (fun _ => false) len).getD t false =
          if hv : j * b + t < gates.length then
            if 0 < j then
              evalGateRegion (opKindOfNat gates[j * b + t].1.toNat) gates[j * b + t].2
                (opInit (opKindOfNat gates[j * b + t].1.toNat))
                (fun w => decide (w < x.length))
                (fun w => trace.getD w false)
            else
              trace.getD (x.length + (j * b + t)) false
          else false := by
      intro len hlen
      induction len with
      | zero => intro t ht; omega
      | succ len ih =>
        intro t ht
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with hlt | heq
        · rw [evalBlockPrefix_succ,
            List.getD_append _ _ _ _ (by rw [length_evalBlockPrefix]; exact hlt)]
          exact ih (by omega) t hlt
        · subst t
          rw [getD_evalBlockPrefix_of_lt _ _ _ _ _ _ _ _ (Nat.lt_succ_self len)]
          by_cases hv : j * b + len < gates.length
          · simp only [hv, ↓reduceDIte]
            have hval : ∀ w ∈ gates[j * b + len].2,
                (0 = 0 ∧ w < x.length → x.getD w false = trace.getD w false) ∧
                (0 < 0 ∧ x.length + (0 - 1) * b ≤ w ∧ w < x.length + 0 * b →
                  false = trace.getD w false) ∧
                (0 = j ∧ x.length + j * b ≤ w ∧ w < x.length + j * b + len →
                  (evalBlockPrefix x.length gates x b j 0 (fun _ => false)
                    (fun _ => false) len).getD
                    (w - (x.length + j * b)) false = trace.getD w false) := by
              intro w _
              refine ⟨fun h => (getD_evalCode_of_lt _ _ _ _ h.2).symm,
                fun h => by omega, fun h => ?_⟩
              have hj0 : j = 0 := h.1.symm
              subst hj0
              have hu : w - (x.length + 0 * b) < len := by omega
              rw [ih (by omega) (w - (x.length + 0 * b)) hu]
              have hvu : 0 * b + (w - (x.length + 0 * b)) < gates.length := by omega
              simp only [hvu, ↓reduceDIte, lt_self_iff_false, ↓reduceIte]
              congr 1; omega
            rw [evalBlockGate_eq_evalGateRegion x.length gates x b j 0 _ _ _ len
              (fun w => trace.getD w false) hv hval]
            simp only [↓reduceIte]
            by_cases hj : 0 < j
            · simp only [hj, ↓reduceIte]
              refine evalGateRegion_congr (fun w _ => ?_) (fun _ _ _ => rfl)
              have hjne : ¬ (0 = j) := by omega
              simp [hjne]
            · have hj0 : j = 0 := by omega
              subst hj0
              simp only [lt_self_iff_false, ↓reduceIte]
              have hgate_wf := hwf.getElem (0 * b + len) hv
              refine (evalGateRegion_congr (p₂ := fun _ => true)
                (fun w hw => ?_) (fun _ _ _ => rfl)).trans ?_
              · have hwlt := hgate_wf.2 w hw
                simp only [Nat.zero_mul, Nat.add_zero, true_and, false_and, false_or] at hwlt ⊢
                rw [decide_eq_true_iff]
                omega
              · rw [evalGateRegion_all_eq_interpretation _ _ hgate_wf.1]
                rw [getD_evalCode _ _ _ hwf (List.getElem?_eq_getElem hv)]
          · simp only [evalBlockGate, hv, ↓reduceDIte]
    intro t
    simpa only [circuitSubtree, Tree.eval_leaf, evalBlockStep, evalBlockStepList, Nat.zero_mul,
      Nat.add_zero] using hpref b le_rfl t.val t.isLt
  | succ i' ih =>
    intro hij
    let accFn : ℕ → Bool := fun t =>
      if h : t < b then (circuitSubtree x.length gates x b j i' (by omega)).eval ⟨t, h⟩ else false
    let vFn : ℕ → Bool := fun t =>
      if h : t < b then (circuitSubtree x.length gates x b i' i' le_rfl).eval ⟨t, h⟩ else false
    have hacc_eq : ∀ t < b, accFn t =
        if hv : j * b + t < gates.length then
          evalGateRegion (opKindOfNat gates[j * b + t].1.toNat) gates[j * b + t].2
            (opInit (opKindOfNat gates[j * b + t].1.toNat))
            (fun w => decide (w < x.length + i' * b))
            (fun w => trace.getD w false)
        else false := by
      intro t ht
      have h1 := ih j (by omega) ⟨t, ht⟩
      have hlt_ij : i' < j := by omega
      simp only [accFn, ht, ↓reduceDIte, h1, hlt_ij, ↓reduceIte]
    have hv_eq : ∀ t < b, vFn t =
        if i' * b + t < gates.length then trace.getD (x.length + (i' * b + t)) false
        else false := by
      intro t ht
      have h1 := ih i' le_rfl ⟨t, ht⟩
      simp only [vFn, ht, ↓reduceDIte, h1, lt_self_iff_false, ↓reduceIte]
      split_ifs <;> rfl
    have hpref : ∀ (len : ℕ), len ≤ b → ∀ t < len,
        (evalBlockPrefix x.length gates x b j (i' + 1) accFn vFn len).getD t false =
          if hv : j * b + t < gates.length then
            if i' + 1 < j then
              evalGateRegion (opKindOfNat gates[j * b + t].1.toNat) gates[j * b + t].2
                (opInit (opKindOfNat gates[j * b + t].1.toNat))
                (fun w => decide (w < x.length + (i' + 1) * b))
                (fun w => trace.getD w false)
            else
              trace.getD (x.length + (j * b + t)) false
          else false := by
      intro len hlen
      induction len with
      | zero => intro t ht; omega
      | succ len ih_len =>
        intro t ht
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with hlt | heq
        · rw [evalBlockPrefix_succ,
            List.getD_append _ _ _ _ (by rw [length_evalBlockPrefix]; exact hlt)]
          exact ih_len (by omega) t hlt
        · subst t
          rw [getD_evalBlockPrefix_of_lt _ _ _ _ _ _ _ _ (Nat.lt_succ_self len)]
          by_cases hv : j * b + len < gates.length
          · simp only [hv, ↓reduceDIte]
            have hgate_wf := hwf.getElem (j * b + len) hv
            have hlen_lt_b : len < b := by omega
            have hval : ∀ w ∈ gates[j * b + len].2,
                (i' + 1 = 0 ∧ w < x.length → x.getD w false = trace.getD w false) ∧
                (0 < i' + 1 ∧ x.length + (i' + 1 - 1) * b ≤ w ∧ w < x.length + (i' + 1) * b →
                  vFn (w - (x.length + (i' + 1 - 1) * b)) = trace.getD w false) ∧
                (i' + 1 = j ∧ x.length + j * b ≤ w ∧ w < x.length + j * b + len →
                  (evalBlockPrefix x.length gates x b j (i' + 1) accFn vFn len).getD
                    (w - (x.length + j * b)) false = trace.getD w false) := by
              intro w _
              refine ⟨fun h => by omega, fun h => ?_, fun h => ?_⟩
              · have hsub : i' + 1 - 1 = i' := by omega
                rw [hsub] at h ⊢
                have hmul : (i' + 1) * b = i' * b + b := by ring
                have hu : w - (x.length + i' * b) < b := by omega
                rw [hv_eq _ hu]
                have hvi : i' * b + (w - (x.length + i' * b)) < gates.length := by
                  have hmul2 : (i' + 1) * b ≤ j * b := Nat.mul_le_mul_right b hij
                  omega
                simp only [hvi, ↓reduceIte]
                congr 1; omega
              · have hu : w - (x.length + j * b) < len := by omega
                rw [ih_len (by omega) _ hu]
                have hvu : j * b + (w - (x.length + j * b)) < gates.length := by omega
                have hnotlt : ¬ (i' + 1 < j) := by omega
                simp only [hvu, ↓reduceDIte, hnotlt, ↓reduceIte]
                congr 1; omega
            rw [evalBlockGate_eq_evalGateRegion x.length gates x b j (i' + 1) accFn vFn _ len
              (fun w => trace.getD w false) hv hval]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            rw [hacc_eq len hlen_lt_b]
            simp only [hv, ↓reduceDIte]
            rw [evalGateRegion_union gates[j * b + len].1 gates[j * b + len].2 hgate_wf.1]
            · by_cases hlt_j : i' + 1 < j
              · simp only [hlt_j, ↓reduceIte]
                refine evalGateRegion_congr (fun w _ => ?_) (fun _ _ _ => rfl)
                have hne : ¬ (i' + 1 = j) := by omega
                have hsub : i' + 1 - 1 = i' := by omega
                have hmul : (i' + 1) * b = i' * b + b := by ring
                rw [Bool.eq_iff_iff]
                simp only [hne, hsub, false_and, or_false, false_or, Nat.succ_pos, true_and,
                  Bool.or_eq_true, decide_eq_true_eq]
                omega
              · have heq_j : j = i' + 1 := by omega
                simp only [hlt_j, ↓reduceIte]
                refine (evalGateRegion_congr (p₂ := fun _ => true)
                  (fun w hw => ?_) (fun _ _ _ => rfl)).trans ?_
                · have hwlt := hgate_wf.2 w hw
                  have hsub : i' + 1 - 1 = i' := by omega
                  have hmul : (i' + 1) * b = i' * b + b := by ring
                  have hjeq : i' + 1 = j := heq_j.symm
                  rw [hsub, hjeq]
                  simp only [Bool.or_eq_true, decide_eq_true_eq, false_and, false_or, true_and]
                  rw [heq_j] at hwlt ⊢
                  omega
                · rw [evalGateRegion_all_eq_interpretation _ _ hgate_wf.1]
                  rw [getD_evalCode _ _ _ hwf (List.getElem?_eq_getElem hv)]
            · intro w _ hboth
              simp only [decide_eq_true_eq, false_and, false_or] at hboth
              have hsub : i' + 1 - 1 = i' := by omega
              rw [hsub] at hboth
              have hmul : (i' + 1) * b ≤ j * b := Nat.mul_le_mul_right b hij
              have hmul' : (i' + 1) * b = i' * b + b := by ring
              omega
          · simp only [evalBlockGate, hv, ↓reduceDIte]
    intro t
    have hstep : (circuitSubtree x.length gates x b j (i' + 1) hij).eval t =
        (evalBlockPrefix x.length gates x b j (i' + 1) accFn vFn b).getD t.val false := by
      simp only [circuitSubtree, Tree.eval_node, circuitGate, evalBlockStep, evalBlockStepList,
        accFn, vFn]
      rfl
    rw [hstep]
    exact hpref b le_rfl t.val t.isLt

/-- **Exact circuit evaluation via binary Tree Evaluation**: whenever the output wire of `c` is a
gate wire `n + g_out`, evaluating the height-`(g_out / b)` binary tree `circuitSubtree` at bit
`g_out % b` equals `c.eval (Unbounded.extInterpretation (modGate 2)) x 0`. -/
theorem eval_circuitSubtree_output {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) {b : ℕ} (hb : 0 < b) {g_out : ℕ}
    (hout : (c.outputs 0).toNat = n + g_out) :
    (circuitSubtree n c.code.1 (List.ofFn x) b (g_out / b) (g_out / b) le_rfl).eval
      ⟨g_out % b, Nat.mod_lt _ hb⟩ =
      c.eval (Unbounded.extInterpretation (modGate 2)) x 0 := by
  have hwf : Program.IsCodeFrom Unbounded.extSignature (List.ofFn x).length 0 c.code.1 := by
    rw [List.length_ofFn, ← Program.isSome_ofCode_iff, Circuit.code, Program.ofCode_code]
    rfl
  have hlen_x : (List.ofFn x).length = n := List.length_ofFn
  have hg_lt : g_out < c.code.1.length := by
    have hlt := (c.outputs 0).toNat_lt
    rw [Circuit.code, Program.length_code]
    omega
  have hdiv_mod : g_out / b * b + g_out % b = g_out := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod g_out b
  have hev := eval_circuitSubtree hb hwf (g_out / b) (g_out / b) le_rfl ⟨g_out % b, Nat.mod_lt _ hb⟩
  simp only [hlen_x, hdiv_mod, hg_lt, ↓reduceDIte, lt_self_iff_false, ↓reduceIte] at hev
  rw [hev, Circuit.eval_eq_getD, hout]

/-! ### 5. Bit-packed counter assignment lemma for `QueryGate` -/

/-- Unpacking child `c ∈ Fin 2` from the packed `QueryGate` counter assignment `k` reads bit
`c * r * m + t` of `k` directly, with no intermediate list materialization. -/
theorem unpackBits_counterAssignment_eq_testBit {b r m : ℕ}
    (hb : b ≤ r * m) (hm : 0 < m) (k : ℕ) (c : Fin 2) (t : Fin b) :
    unpackBits hb (blocksEquiv (fun q : Fin (2 * r) =>
        (⟨gridDigit (2 ^ m) k q, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ : Fin (2 ^ m))) c) t =
      k.testBit (c.val * r * m + t.val) := by
  have ht_lt : t.val < r * m := t.isLt.trans_le hb
  have hdiv_lt : t.val / m < r := (Nat.div_lt_iff_lt_mul hm).mpr ht_lt
  have hmod_lt : t.val % m < m := Nat.mod_lt _ hm
  have hsymm : finProdFinEquiv.symm (Fin.castLE hb t) =
      (⟨t.val / m, hdiv_lt⟩, ⟨t.val % m, hmod_lt⟩) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp only [Fin.val_castLE, finProdFinEquiv, Equiv.coe_fn_mk]
    have hdm := Nat.div_add_mod t.val m
    omega
  change (BitString.equivFin m).symm
    (blocksEquiv (fun q : Fin (2 * r) =>
      (⟨gridDigit (2 ^ m) k q, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ : Fin (2 ^ m))) c
      (finProdFinEquiv.symm (Fin.castLE hb t)).1)
    (finProdFinEquiv.symm (Fin.castLE hb t)).2 = _
  rw [hsymm, blocksEquiv_apply, block_apply, BitString.equivFin_symm_apply]
  dsimp only [gridDigit]
  have hfin : (finProdFinEquiv (c, ⟨t.val / m, hdiv_lt⟩) : Fin (2 * r)).val =
      c.val * r + t.val / m := by
    simp only [finProdFinEquiv, Equiv.coe_fn_mk]
    ring
  rw [hfin, ← pow_mul, Nat.testBit_mod_two_pow, decide_eq_true hmod_lt, Bool.true_and,
    Nat.testBit_div_two_pow]
  congr 1
  have hdm : t.val / m * m + t.val % m = t.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod t.val m
  have hexp : t.val % m + m * (c.val * r + t.val / m) =
      c.val * r * m + (t.val / m * m + t.val % m) := by ring
  rw [hexp, hdm]

/-- Setting bit `len` of a natural number `< 2 ^ len` sets precisely bit `len` and preserves all
lower bits. -/
theorem testBit_add_two_pow_of_lt {prev len j : ℕ} (hlt : prev < 2 ^ len) :
    (prev + 2 ^ len).testBit j = (prev.testBit j || decide (j = len)) := by
  by_cases hj : j < len
  · have hne : j ≠ len := by omega
    simp only [hne, decide_false, Bool.or_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ len = 2 ^ j * (2 * 2 ^ (len - j - 1)) := by
      have : len = j + (1 + (len - j - 1)) := by omega
      conv_lhs => rw [this]
      rw [pow_add, pow_add, pow_one]
    rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), Nat.add_mul_mod_self_left]
  · by_cases heq : j = len
    · subst heq
      simp only [decide_true, Bool.or_true]
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
      have hdiv : (prev + 2 ^ j) / 2 ^ j = 1 := by
        rw [Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt]
      rw [hdiv]
    · have hgt : len + 1 ≤ j := by omega
      have hpow : 2 ^ (len + 1) ≤ 2 ^ j := Nat.pow_le_pow_right Nat.one_lt_two.le hgt
      have hsum : prev + 2 ^ len < 2 ^ j := by rw [pow_succ'] at hpow; omega
      have hprev : prev < 2 ^ j := by omega
      simp [heq, Nat.testBit_lt_two_pow hsum, Nat.testBit_lt_two_pow hprev]

end Cslib.Complexity.UnboundedCircuitSpace
