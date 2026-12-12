/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Catalytic.ThresholdLayer.Circuit
public import CslibFrontier.Computability.Catalytic.ThresholdLayer.LayerExec
public import CslibFrontier.Computability.Catalytic.ThresholdLayer.BitTape
public import CslibFrontier.Computability.Catalytic.ThresholdLayer.StackMachine
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Foundations.Data.BitString.Threshold

/-!
# Prime-free 4-call catalytic symmetric/threshold layer algebra and stack machine

This module re-exports the self-contained algebraic and iterative stack-machine core (Slice 3A of
tracked issue `#473`) for catalytically evaluating depth-`d`, unbounded-fan-in **symmetric-gate
circuits**—covering `majority`, `threshold`, `modGate q`, `AND`, `OR`, and `NOT` simultaneously—and
provides the accepting-set characterizations and canonical `Circuit Unbounded.extSignature n 1`
conversion (`SymLayerCircuit.ofExtCircuit`).

The core algebraic, bank-execution, flat bit-tape, and iterative stack-machine layers live in:
* `CslibFrontier.Computability.Catalytic.ThresholdLayer.Circuit`
* `CslibFrontier.Computability.Catalytic.ThresholdLayer.LayerExec`
* `CslibFrontier.Computability.Catalytic.ThresholdLayer.BitTape`
* `CslibFrontier.Computability.Catalytic.ThresholdLayer.StackMachine`

Scope: this module establishes only functional-correctness and catalytic-tape restoration identities
for the abstract executor (`evalTopBank`, `evalTopBitTape`) together with the iterative stack
machine (`symLayerIterStep`) and canonical `Circuit` conversion (`SymLayerCircuit.ofExtCircuit`).
It proves **no** `CL` / catalytic-space, time, or uniformity bound; compiling the iterative stack
machine into a native `MultiTapeTM` / `CatalyticCounterProgram` to prove `LUniformTC 1 ⊆ CL` and
`LUniformACMod q 1 ⊆ CL` is tracked downstream in `#473`.

## Main definitions

* `Cslib.Catalytic.thresholdAcceptSet`, `Cslib.Catalytic.majorityAcceptSet`,
  `Cslib.Catalytic.modAcceptSet`, `Cslib.Catalytic.andAcceptSet`, `Cslib.Catalytic.orAcceptSet`,
  `Cslib.Catalytic.notAcceptSet`, `Cslib.Catalytic.unboundedOpAcceptSet`,
  `Cslib.Catalytic.extOpAcceptSet`: canonical Hamming-weight accepting sets for unbounded Boolean,
  threshold, majority, and modular gates.
* `Cslib.Catalytic.SymLayerCircuit.wireToGate`, `Cslib.Catalytic.SymLayerCircuit.ofExtCircuit`:
  exact conversion from canonical `Cslib.Circuits.Circuit Unbounded.extSignature n 1`.

## Main results

* `Cslib.Catalytic.eval_threshold_eq_decide_mem`, `Cslib.Catalytic.eval_majority_eq_decide_mem`,
  `Cslib.Catalytic.eval_modGate_eq_decide_mem`, `Cslib.Catalytic.eval_unbounded_eq_decide_mem`,
  `Cslib.Catalytic.eval_extInterpretation_eq_decide_mem`,
  `Cslib.Catalytic.exists_acceptSet_of_isSymmetric`: symmetric-gate Hamming-weight
  characterizations.
* `Cslib.Catalytic.SymLayerCircuit.evalGate_ofExtCircuit`,
  `Cslib.Catalytic.evalTopBitTape_ofExtCircuit`: semantic preservation and abstract-executor
  functional-correctness/restoration identity on canonical `Circuit Unbounded.extSignature n 1`
  circuits (not a `CL` / catalytic-space bound; tracked in `#473`).

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.Catalytic

/-! ### Symmetric-gate accepting sets for `Unbounded.extSignature` -/

/-- Accepting Hamming-weight set `{a ≤ m | t ≤ a}` for `Cslib.threshold m t`. -/
@[expose] def thresholdAcceptSet (m t : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter (t ≤ ·)

/-- Accepting Hamming-weight set `{a ≤ m | (m + 1) / 2 ≤ a}` for `Cslib.majority m`. -/
@[expose] def majorityAcceptSet (m : ℕ) : Finset ℕ :=
  thresholdAcceptSet m ((m + 1) / 2)

/-- Accepting Hamming-weight set `{a ≤ m | a % q ≠ 0}` for `Cslib.Circuits.Boolean.modGate q m`. -/
@[expose] def modAcceptSet (q m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter (fun a => a % q ≠ 0)

/-- Accepting Hamming-weight set `{m}` for unbounded `AND_m`. -/
@[expose] def andAcceptSet (m : ℕ) : Finset ℕ :=
  {m}

/-- Accepting Hamming-weight set `{a ≤ m | 1 ≤ a}` for unbounded `OR_m`. -/
@[expose] def orAcceptSet (m : ℕ) : Finset ℕ :=
  thresholdAcceptSet m 1

/-- Accepting Hamming-weight set `{0}` for unary `NOT`. -/
@[expose] def notAcceptSet : Finset ℕ :=
  {0}

/-- Accepting Hamming-weight set for every operation of `Unbounded.Op`. -/
@[expose] def unboundedOpAcceptSet : Cslib.Circuits.Boolean.Unbounded.Op → Finset ℕ
  | .not => notAcceptSet
  | .and m => andAcceptSet m
  | .or m => orAcceptSet m

/-- Accepting Hamming-weight set for every operation of `Unbounded.ExtOp`, given accepting sets
`extraF m` for the extra gate `.gate m`. -/
@[expose] def extOpAcceptSet (extraF : ℕ → Finset ℕ) :
    Cslib.Circuits.Boolean.Unbounded.ExtOp → Finset ℕ
  | .ac op => unboundedOpAcceptSet op
  | .gate m => extraF m

theorem thresholdAcceptSet_le (m t : ℕ) : ∀ a ∈ thresholdAcceptSet m t, a ≤ m := by
  intro a ha
  simp only [thresholdAcceptSet, Finset.mem_filter, Finset.mem_range] at ha
  omega

theorem majorityAcceptSet_le (m : ℕ) : ∀ a ∈ majorityAcceptSet m, a ≤ m :=
  thresholdAcceptSet_le m ((m + 1) / 2)

theorem modAcceptSet_le (q m : ℕ) : ∀ a ∈ modAcceptSet q m, a ≤ m := by
  intro a ha
  simp only [modAcceptSet, Finset.mem_filter, Finset.mem_range] at ha
  omega

theorem unboundedOpAcceptSet_le (op : Cslib.Circuits.Boolean.Unbounded.Op) :
    ∀ a ∈ unboundedOpAcceptSet op, a ≤ op.arity := by
  cases op with
  | not =>
    intro a ha
    simp only [unboundedOpAcceptSet, notAcceptSet, Finset.mem_singleton] at ha
    omega
  | and m =>
    intro a ha
    simp only [unboundedOpAcceptSet, andAcceptSet, Finset.mem_singleton] at ha
    subst ha
    exact le_rfl
  | or m => exact thresholdAcceptSet_le m 1

theorem extOpAcceptSet_le {extraF : ℕ → Finset ℕ} (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m)
    (op : Cslib.Circuits.Boolean.Unbounded.ExtOp) :
    ∀ a ∈ extOpAcceptSet extraF op, a ≤ op.arity := by
  cases op with
  | ac op => exact unboundedOpAcceptSet_le op
  | gate m => exact hF m

theorem eval_threshold_eq_decide_mem (m t : ℕ) (v : Cslib.BitString m) :
    Cslib.threshold m t v = decide (Cslib.BitString.weight v ∈ thresholdAcceptSet m t) := by
  have hw := Cslib.BitString.weight_le_length v
  rw [Bool.eq_iff_iff, Cslib.threshold_eq_true_iff, decide_eq_true_iff]
  simp only [thresholdAcceptSet, Finset.mem_filter, Finset.mem_range]
  omega

theorem eval_majority_eq_decide_mem (m : ℕ) (v : Cslib.BitString m) :
    Cslib.majority m v = decide (Cslib.BitString.weight v ∈ majorityAcceptSet m) :=
  eval_threshold_eq_decide_mem m ((m + 1) / 2) v

theorem eval_modGate_eq_decide_mem (q m : ℕ) (v : Cslib.BitString m) :
    Cslib.Circuits.Boolean.modGate q m v =
      decide (Cslib.BitString.weight v ∈ modAcceptSet q m) := by
  have hw := Cslib.BitString.weight_le_length v
  rw [Bool.eq_iff_iff, Cslib.Circuits.Boolean.modGate, decide_eq_true_iff, decide_eq_true_iff]
  change Cslib.BitString.weight v % q ≠ 0 ↔ _
  simp only [modAcceptSet, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

theorem eval_unbounded_eq_decide_mem (op : Cslib.Circuits.Boolean.Unbounded.Op)
    (v : Cslib.BitString op.arity) :
    Cslib.Circuits.Boolean.Unbounded.interpretation op v =
      decide (Cslib.BitString.weight v ∈ unboundedOpAcceptSet op) := by
  cases op with
  | not =>
    rw [Cslib.Circuits.Boolean.Unbounded.interpretation_not, unboundedOpAcceptSet, notAcceptSet]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Finset.mem_singleton, Cslib.BitString.weight,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    cases hv : v 0 with
    | false =>
      simp only [Bool.not_false, true_iff]
      intro j _
      rw [Subsingleton.elim j 0, hv]
      decide
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_forall]
      exact ⟨0, Finset.mem_univ 0, by simp [hv]⟩
  | and m =>
    have hw := Cslib.BitString.weight_le_length v
    rw [Cslib.Circuits.Boolean.Unbounded.interpretation_and, ← Cslib.threshold_self,
      eval_threshold_eq_decide_mem]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    simp only [thresholdAcceptSet, unboundedOpAcceptSet, andAcceptSet, Finset.mem_filter,
      Finset.mem_range, Finset.mem_singleton]
    omega
  | or m =>
    rw [Cslib.Circuits.Boolean.Unbounded.interpretation_or, ← Cslib.threshold_one_right,
      eval_threshold_eq_decide_mem]
    rfl

theorem eval_extInterpretation_eq_decide_mem {g : ∀ m, Cslib.BooleanFunction m}
    {extraF : ℕ → Finset ℕ}
    (hg : ∀ m (v : Cslib.BitString m), g m v = decide (Cslib.BitString.weight v ∈ extraF m))
    (op : Cslib.Circuits.Boolean.Unbounded.ExtOp) (v : Cslib.BitString op.arity) :
    Cslib.Circuits.Boolean.Unbounded.extInterpretation g op v =
      decide (Cslib.BitString.weight v ∈ extOpAcceptSet extraF op) := by
  cases op with
  | ac op => exact eval_unbounded_eq_decide_mem op v
  | gate m => exact hg m v

/-- Every symmetric Boolean function `f : BooleanFunction m` admits an accepting Hamming-weight
set `F ⊆ {0, …, m}`. -/
theorem exists_acceptSet_of_isSymmetric {m : ℕ} {f : Cslib.BooleanFunction m}
    (hf : f.IsSymmetric) :
    ∃ F : Finset ℕ, (∀ a ∈ F, a ≤ m) ∧
      ∀ v : Cslib.BitString m, f v = decide (Cslib.BitString.weight v ∈ F) := by
  obtain ⟨a, ha⟩ := hf.exists_eq_comp_weight
  refine ⟨(Finset.range (m + 1)).filter (fun w => a w = true), ?_, fun v => ?_⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_range] at hw
    omega
  · have hw := Cslib.BitString.weight_le_length v
    rw [← ha v, Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

/-! ### Bridge from canonical `Cslib.Circuits.Circuit Unbounded.extSignature n 1` -/

namespace SymLayerCircuit

open Cslib.Circuits Cslib.Circuits.Boolean

/-- Map a circuit wire `w : Wire n s` into the unified gate index `Fin (n + s)`:
inputs occupy `0..n-1` and program gates occupy `n..n+s-1`. -/
@[expose] def wireToGate {n s : ℕ} : Wire n s → Fin (n + s)
  | .input i => ⟨i.val, by omega⟩
  | .gate j => ⟨n + j.val, by omega⟩

@[simp] theorem wireToGate_input {n s : ℕ} (i : Fin n) :
    wireToGate (s := s) (.input i) = ⟨i.val, by omega⟩ :=
  rfl

@[simp] theorem wireToGate_gate {n s : ℕ} (j : Fin s) :
    wireToGate (n := n) (.gate j) = ⟨n + j.val, by omega⟩ :=
  rfl

/-- Convert any canonical `Circuit Unbounded.extSignature n 1` (with symmetric extra-gate accepting
sets `extraF`) into a `SymLayerCircuit` preserving exact `C.depth`, gate count `n + C.size`, and
exact Boolean semantics on every wire of depth `≤ C.depth` (including `C.outputs 0`).
Gates deeper than `C.depth` (unreachable from `C.outputs 0`) are clamped to dummy depth-0 leaves. -/
@[expose] def ofExtCircuit {n : ℕ} (C : Circuit Unbounded.extSignature n 1)
    (extraF : ℕ → Finset ℕ) (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m) : SymLayerCircuit where
  numInputs := n
  numGates := n + C.size
  maxDepth := C.depth
  maxFanIn := Finset.univ.sup fun j : Fin C.size => (C.program.lines j).op.arity
  gateDepth g :=
    if h : g.val < n then 0
    else
      let d := C.program.depths ⟨g.val - n, by omega⟩
      if d ≤ C.depth then d else 0
  leafSpec g :=
    if h : g.val < n then .input ⟨g.val, h⟩ else .const false
  children g :=
    if h : g.val < n then []
    else
      let line := C.program.lines ⟨g.val - n, by omega⟩
      (List.finRange line.op.arity).map fun a => wireToGate (line.wires a)
  acceptSet g :=
    if h : g.val < n then ∅
    else extOpAcceptSet extraF (C.program.lines ⟨g.val - n, by omega⟩).op
  gateDepth_le g := by
    dsimp only
    split_ifs with h1 h2
    · exact Nat.zero_le _
    · exact h2
    · exact Nat.zero_le _
  child_depth_lt g hg h hh := by
    by_cases hgn : g.val < n
    · simp only [hgn, ↓reduceDIte] at hg
      omega
    · simp only [hgn, ↓reduceDIte] at hg hh ⊢
      split_ifs at hg with hle
      · rw [List.mem_map] at hh
        obtain ⟨a, _, rfl⟩ := hh
        have hlt := C.program.wireDepths_lines_lt ⟨g.val - n, by omega⟩ a
        generalize hw : (C.program.lines ⟨g.val - n, by omega⟩).wires a = w at hlt ⊢
        cases w with
        | input i =>
          have hi : (wireToGate (n := n) (s := C.size) (.input i)).val < n := i.isLt
          have hpos := C.program.depths_pos ⟨g.val - n, by omega⟩
          simp only [hi, ↓reduceDIte, hle, ↓reduceIte]
          omega
        | gate k =>
          have hkn : ¬ (wireToGate (n := n) (s := C.size) (.gate k)).val < n := by
            simp only [wireToGate]
            omega
          have hsub : (wireToGate (n := n) (s := C.size) (.gate k)).val - n = k.val := by
            simp only [wireToGate]
            omega
          rw [Program.wireDepths_gateWire] at hlt
          simp only [hkn, ↓reduceDIte, hsub, hle, ↓reduceIte]
          simp only [show C.program.depths k ≤ C.depth by omega, ↓reduceIte]
          exact hlt
      · omega
  children_length_le g hg := by
    dsimp only at hg ⊢
    by_cases hgn : g.val < n
    · simp only [hgn, ↓reduceDIte] at hg
      omega
    · simp only [hgn, ↓reduceDIte, List.length_map, List.length_finRange]
      exact Finset.le_sup (f := fun j : Fin C.size => (C.program.lines j).op.arity)
        (Finset.mem_univ (⟨g.val - n, by omega⟩ : Fin C.size))
  acceptSet_le g hg a ha := by
    dsimp only at hg ha ⊢
    by_cases hgn : g.val < n
    · simp only [hgn, ↓reduceDIte] at hg
      omega
    · simp only [hgn, ↓reduceDIte] at ha ⊢
      rw [List.length_map, List.length_finRange]
      exact extOpAcceptSet_le hF _ a ha

private theorem list_sum_bool_finRange {m : ℕ} (v : Fin m → Bool) :
    ((List.finRange m).map fun a => if v a then (1 : ℕ) else 0).sum =
      Cslib.BitString.weight v := by
  rw [← Fin.sum_univ_def, Cslib.BitString.weight, Finset.card_filter]

/-- Shared gate-evaluation step for any `SymLayerCircuit` whose positive-depth gate `G` simulates
gate `j` of an `Unbounded.extSignature` circuit `C` via child-index map `childGate`. -/
theorem evalGate_extGate_eq_trace (S : SymLayerCircuit)
    (C : Circuit Unbounded.extSignature S.numInputs 1)
    {g : ∀ m, Cslib.BooleanFunction m} {extraF : ℕ → Finset ℕ}
    (hg : ∀ m (v : Cslib.BitString m), g m v = decide (Cslib.BitString.weight v ∈ extraF m))
    (x : Fin S.numInputs → Bool) {G : Fin S.numGates} (hpos : 1 ≤ S.gateDepth G) (j : Fin C.size)
    (childGate : Wire S.numInputs C.size → Fin S.numGates)
    (hacc : S.acceptSet G = extOpAcceptSet extraF (C.program.lines j).op)
    (hch : S.children G =
      (List.finRange (C.program.lines j).op.arity).map fun a =>
        childGate ((C.program.lines j).wires a))
    (hih : ∀ a : Fin (C.program.lines j).op.arity,
      S.evalGate x (childGate ((C.program.lines j).wires a)) =
        C.program.trace (Unbounded.extInterpretation g) x ((C.program.lines j).wires a)) :
    S.evalGate x G = C.program.trace (Unbounded.extInterpretation g) x (.gate j) := by
  rw [evalGate_of_depth_pos S x hpos, Program.trace_gateWire, Program.gateFunction_apply,
    ← Program.lines_eval]
  unfold Line.eval
  rw [eval_extInterpretation_eq_decide_mem hg, hacc]
  congr 2
  unfold childWeight
  rw [hch, List.map_map]
  calc
    ((List.finRange (C.program.lines j).op.arity).map
        ((fun h => if S.evalGate x h then (1 : ℕ) else 0) ∘
          fun a => childGate ((C.program.lines j).wires a))).sum
        = ((List.finRange (C.program.lines j).op.arity).map fun a =>
            if Wire.elim x (C.program.eval (Unbounded.extInterpretation g) x)
                ((C.program.lines j).wires a) then (1 : ℕ) else 0).sum := by
          congr 1
          refine List.map_congr_left fun a _ => ?_
          simp only [Function.comp_apply, hih a, Program.trace]
    _ = Cslib.BitString.weight
          (Wire.elim x (C.program.eval (Unbounded.extInterpretation g) x) ∘
            (C.program.lines j).wires) := list_sum_bool_finRange _

/-- Semantic preservation on every wire of depth `≤ C.depth`. -/
theorem evalGate_ofExtCircuit_wire {n : ℕ} (C : Circuit Unbounded.extSignature n 1)
    {g : ∀ m, Cslib.BooleanFunction m} {extraF : ℕ → Finset ℕ}
    (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m)
    (hg : ∀ m (v : Cslib.BitString m), g m v = decide (Cslib.BitString.weight v ∈ extraF m))
    (x : Fin n → Bool) :
    ∀ (d : ℕ) (w : Wire n C.size),
      C.program.wireDepths w ≤ d → C.program.wireDepths w ≤ C.depth →
      (ofExtCircuit C extraF hF).evalGate x (wireToGate w) =
        C.program.trace (Unbounded.extInterpretation g) x w
  | _, .input i, _, _ => by
    have hdg : (ofExtCircuit C extraF hF).gateDepth (wireToGate (.input i)) = 0 := by
      simp [ofExtCircuit, wireToGate, i.isLt]
    have hev : (ofExtCircuit C extraF hF).evalGate x (wireToGate (.input i)) =
        ((ofExtCircuit C extraF hF).leafSpec (wireToGate (.input i))).eval x :=
      evalGate_of_depth_zero (ofExtCircuit C extraF hF) x hdg
    rw [hev]
    simp [ofExtCircuit, wireToGate, i.isLt, LeafSource.eval, Program.trace]
  | 0, .gate j, hd, _ => by
    have hpos := C.program.depths_pos j
    rw [Program.wireDepths_gateWire] at hd
    omega
  | d + 1, .gate j, hd, hle => by
    rw [Program.wireDepths_gateWire] at hd hle
    have hpos := C.program.depths_pos j
    have hkn : ¬ n + j.val < n := by omega
    have hdg :
        (ofExtCircuit C extraF hF).gateDepth (wireToGate (.gate j)) = C.program.depths j := by
      simp [ofExtCircuit, wireToGate, hkn, hle]
    have hacc : (ofExtCircuit C extraF hF).acceptSet (wireToGate (.gate j)) =
        extOpAcceptSet extraF (C.program.lines j).op := by
      simp [ofExtCircuit, wireToGate, hkn]
    have hch : (ofExtCircuit C extraF hF).children (wireToGate (.gate j)) =
        (List.finRange (C.program.lines j).op.arity).map fun a =>
          wireToGate ((C.program.lines j).wires a) := by
      simp only [ofExtCircuit, wireToGate, hkn, ↓reduceDIte]
      exact congrArg
        (fun k : Fin C.size =>
          (List.finRange (C.program.lines k).op.arity).map fun a =>
            wireToGate ((C.program.lines k).wires a))
        (Fin.ext (Nat.add_sub_cancel_left n j.val))
    exact evalGate_extGate_eq_trace (ofExtCircuit C extraF hF) C hg x (by omega) j wireToGate
      hacc hch fun a => by
        have hlt := C.program.wireDepths_lines_lt j a
        exact evalGate_ofExtCircuit_wire C hF hg x d ((C.program.lines j).wires a)
          (by omega) (by omega)

/-- Exact output agreement between `SymLayerCircuit.ofExtCircuit` and `Circuit.eval`. -/
theorem evalGate_ofExtCircuit {n : ℕ} (C : Circuit Unbounded.extSignature n 1)
    {g : ∀ m, Cslib.BooleanFunction m} {extraF : ℕ → Finset ℕ}
    (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m)
    (hg : ∀ m (v : Cslib.BitString m), g m v = decide (Cslib.BitString.weight v ∈ extraF m))
    (x : Fin n → Bool) :
    (ofExtCircuit C extraF hF).evalGate x (wireToGate (C.outputs 0)) =
      C.eval (Unbounded.extInterpretation g) x 0 :=
  evalGate_ofExtCircuit_wire C hF hg x C.depth (C.outputs 0)
    (C.outputDepths_le_depth 0) (C.outputDepths_le_depth 0)

end SymLayerCircuit

/-- Functional-correctness and catalytic-tape restoration identity for the abstract executor
`evalTopBitTape` on canonical `Circuit Unbounded.extSignature n 1` (covering `TC`, `AC[q]`, and
`AC` gate interpretations): for `k = minBitWidth S.maxFanIn` and any binary catalytic tape `cat` of
length `≥ flatBitCount C.depth (n + C.size) k`, `evalTopBitTape` computes
`C.eval (Unbounded.extInterpretation g) x 0` and restores `cat` bit-for-bit. Not a `CL` /
catalytic-space, time, or uniformity bound; compilation to a space-bounded machine is tracked in
`#473`. For the semantics-derived iterative stack-machine per-pass step count
(`matPowIterSteps C.depth = 4 ^ (C.depth + 1) - 3`) and stack-height bound (`≤ C.depth + 1`) on
`S`, see `symLayerIterStep_run_level`, `symLayerIterStep_spec`, and `symLayerIterStep_stack_le`. -/
theorem evalTopBitTape_ofExtCircuit {n : ℕ}
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.extSignature n 1)
    {g : ∀ m, Cslib.BooleanFunction m} {extraF : ℕ → Finset ℕ}
    (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m)
    (hg : ∀ m (v : Cslib.BitString m), g m v = decide (Cslib.BitString.weight v ∈ extraF m))
    (x : Fin n → Bool) (cat : List Bool)
    (hcat : flatBitCount C.depth (n + C.size)
        (minBitWidth (SymLayerCircuit.ofExtCircuit C extraF hF).maxFanIn) ≤ cat.length) :
    let S := SymLayerCircuit.ofExtCircuit C extraF hF
    evalTopBitTape S (minBitWidth S.maxFanIn) x (SymLayerCircuit.wireToGate (C.outputs 0)) cat =
      (C.eval (Cslib.Circuits.Boolean.Unbounded.extInterpretation g) x 0, cat) := by
  intro S
  rw [evalTopBitTape_eq S (one_le_minBitWidth S.maxFanIn) (lt_two_pow_minBitWidth S.maxFanIn)
    x (SymLayerCircuit.wireToGate (C.outputs 0)) cat hcat,
    SymLayerCircuit.evalGate_ofExtCircuit C hF hg x]

end Cslib.Catalytic
