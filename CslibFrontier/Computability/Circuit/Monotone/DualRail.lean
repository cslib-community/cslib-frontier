/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Encoding.Layer
import Mathlib.Data.List.GetD

/-!
# The dual-rail translation of De Morgan circuits

A De Morgan circuit becomes a monotone circuit by computing, for every wire, both its value and
its negation [Goldschlager1977]. The monotone circuit (`Cslib.Circuits.Monotone.dualRail`) has
`2 n + 1` inputs: input `0` is the constant `true`, and the input `i` of the De Morgan circuit is
carried positively by input `2 i + 1` and negatively by input `2 i + 2` (`railBits`). Each gate is
replaced by two gates, carrying it positively and negatively: an AND gate by the AND of the
positive rails and the OR of the negative rails, an OR gate dually, a negation by copies of the
crossed rails (idempotent disjunctions), and a constant by the constant and its
negation (`dualGates`). Every wire `w` of the De Morgan circuit is then carried by the wires
`2 w + 1` and `2 w + 2` (`railWire`), uniformly for inputs and gates, so the translation of a gate
depends on the gate alone, not on its position.

The translation works on gate lists (`dualCode`): it keeps well-formedness
(`isCodeFrom_dualCode`), and evaluating the translated list on the dual-rail inputs gives the
dual-rail values (`evalCode_dualCode`). The translated circuit computes the same function on the
dual-rail inputs (`eval_dualRail`), has twice the size (`size_dualRail`), and has the exact same
depth (`depth_dualRail`). Each original AND or OR gate contributes exactly one AND gate, while
negations and constants contribute none, so the translated AND cost is exactly the original
binary-gate cost (`cost_dualRail`).

## Main definitions

* `Cslib.Circuits.Monotone.railWire`, `Cslib.Circuits.Monotone.railBits`,
  `Cslib.Circuits.Monotone.railBitString`: the dual-rail wires and inputs.
* `Cslib.Circuits.Monotone.dualGates`, `Cslib.Circuits.Monotone.dualCode`: the translation of
  gates and gate lists.
* `Cslib.Circuits.Monotone.dualRail`: the dual-rail translation of a De Morgan circuit.

## Main results

* `Cslib.Circuits.Monotone.evalCode_dualCode`: the translated gate list computes the dual-rail
  values.
* `Cslib.Circuits.Monotone.eval_dualRail`: the translated circuit computes the same function.
* `Cslib.Circuits.Monotone.size_dualRail`: the translated circuit has twice the size.
* `Cslib.Circuits.Monotone.cost_dualRail`: the translated AND cost is the original binary-gate
  cost.
* `Cslib.Circuits.Monotone.depth_dualRail`: the translated circuit has the exact same depth as the
  original.

## References

* [L. M. Goldschlager, *The monotone and planar circuit value problems are log space complete
  for P*][Goldschlager1977]
-/

@[expose] public section

namespace Cslib.Circuits.Monotone

/-! ### Dual-rail wires and inputs -/

/-- The wire carrying wire `w` positively (`b = true`), `2 w + 1`, or negatively, `2 w + 2`.
Wire `0` is the constant `true`. -/
def railWire (b : Bool) (w : ℕ) : ℕ := 2 * w + if b then 1 else 2

/-- The dual-rail values: the constant `true`, then each value followed by its negation. -/
def railBits (x : List Bool) : List Bool := true :: x.flatMap fun b => [b, !b]

/-- The dual-rail list `railBits x` has length `2 * x.length + 1`. -/
@[simp] theorem length_railBits (x : List Bool) : (railBits x).length = 2 * x.length + 1 := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [railBits] at ih ⊢; omega

theorem railBits_append (x : List Bool) (v : Bool) :
    railBits (x ++ [v]) = railBits x ++ [v, !v] := by
  simp [railBits]

/-- Wire `0` of `railBits x` carries the constant `true`. -/
@[simp] theorem getD_railBits_zero (x : List Bool) : (railBits x).getD 0 false = true := rfl

/-- Entry `0` of `railBits x` is `true`. -/
@[simp] theorem getElem_railBits_zero (x : List Bool) (h : 0 < (railBits x).length) :
    (railBits x)[0] = true := rfl

private theorem getD_flatMap_pair {α : Type*} (f g : α → α) (d : α) (x : List α)
    {w : ℕ} (hw : w < x.length) :
    (x.flatMap fun a => [f a, g a]).getD (2 * w) d = f (x.getD w d) ∧
      (x.flatMap fun a => [f a, g a]).getD (2 * w + 1) d = g (x.getD w d) := by
  induction x generalizing w with
  | nil => simp at hw
  | cons a x ih =>
    rcases w with _ | w
    · simp
    · have hmul : 2 * (w + 1) = 2 * w + 1 + 1 := by omega
      rw [List.flatMap_cons, hmul]
      simpa [List.getD_cons_succ] using ih (by simpa using hw)

/-- The positive rail of a value. -/
theorem getD_railBits_true (x : List Bool) {w : ℕ} (hw : w < x.length) :
    (railBits x).getD (railWire true w) false = x.getD w false :=
  (getD_flatMap_pair id (!·) false x hw).1

/-- The negative rail of a value. -/
theorem getD_railBits_false (x : List Bool) {w : ℕ} (hw : w < x.length) :
    (railBits x).getD (railWire false w) false = !x.getD w false :=
  (getD_flatMap_pair id (!·) false x hw).2

/-! ### Gates -/

/-- **The two monotone gates computing a De Morgan gate positively and negatively**, from its
operation and its wires `g.2`: an AND gate by the AND of the positive rails and the OR of the
negative rails, an OR gate dually, a negation by the crossed rails (each in an idempotent
disjunction), a constant by the constant and its negation. -/
def dualGates (g : Boolean.Op × List ℕ) : List (Op × List ℕ) :=
  match g.1 with
  | .const b => [(.const b, []), (.const (!b), [])]
  | .not => [(.or, [railWire false (g.2.getD 0 0), railWire false (g.2.getD 0 0)]),
      (.or, [railWire true (g.2.getD 0 0), railWire true (g.2.getD 0 0)])]
  | .and => [(.and, [railWire true (g.2.getD 0 0), railWire true (g.2.getD 1 0)]),
      (.or, [railWire false (g.2.getD 0 0), railWire false (g.2.getD 1 0)])]
  | .or => [(.or, [railWire true (g.2.getD 0 0), railWire true (g.2.getD 1 0)]),
      (.and, [railWire false (g.2.getD 0 0), railWire false (g.2.getD 1 0)])]

/-- Each De Morgan gate translates to exactly two monotone gates. -/
@[simp] theorem length_dualGates (g : Boolean.Op × List ℕ) : (dualGates g).length = 2 := by
  rcases g with ⟨_ | _ | _ | _, _⟩ <;> rfl

/-- **The dual-rail translation of a gate list**: each gate by its two monotone gates. -/
def dualCode (gates : List (Boolean.Op × List ℕ)) : List (Op × List ℕ) := gates.flatMap dualGates

/-- The translated gate list `dualCode gates` has twice the length of `gates`. -/
@[simp] theorem length_dualCode (gates : List (Boolean.Op × List ℕ)) :
    (dualCode gates).length = 2 * gates.length := by
  induction gates with
  | nil => rfl
  | cons g gates ih => simp only [dualCode, List.flatMap_cons, List.length_append,
      length_dualGates, List.length_cons] at ih ⊢; omega

theorem dualCode_append (gates gates' : List (Boolean.Op × List ℕ)) :
    dualCode (gates ++ gates') = dualCode gates ++ dualCode gates' :=
  List.flatMap_append

private theorem sum_andCost_dualCode (gates : List (Boolean.Op × List ℕ)) :
    ((dualCode gates).map fun g => andCost g.1).sum =
      (gates.map fun g => Boolean.binaryCost g.1).sum := by
  induction gates with
  | nil => rfl
  | cons g gates ih =>
    rcases g with ⟨_ | _ | _ | _, _⟩ <;>
      simpa [dualCode, dualGates, andCost, Boolean.binaryCost] using ih

private theorem getD_lt_of_isCode {l : List ℕ} {B j : ℕ} (hj : j < l.length) (h : ∀ i ∈ l, i < B) :
    l.getD j 0 < B :=
  List.getD_eq_getElem _ _ hj ▸ h _ (List.getElem_mem hj)

private theorem isCodeFrom_pair {N K : ℕ} {o₁ o₂ : Op} {l₁ l₂ : List ℕ}
    (h₁ : l₁.length = signature.Arity o₁) (h₂ : l₂.length = signature.Arity o₂)
    (hl₁ : ∀ i ∈ l₁, i < N + K) (hl₂ : ∀ i ∈ l₂, i < N + K) :
    Program.IsCodeFrom signature N K [(o₁, l₁), (o₂, l₂)] :=
  ⟨⟨h₁, hl₁⟩, ⟨h₂, fun i hi => (hl₂ i hi).trans_le (by omega)⟩, trivial⟩

/-- **The translation keeps well-formedness**: the gates of a De Morgan gate list reading the
first `n + k` wires become gates reading the first `2 n + 1 + 2 k` wires. -/
theorem isCodeFrom_dualCode {n : ℕ} :
    ∀ {k : ℕ} {gates : List (Boolean.Op × List ℕ)},
      Program.IsCodeFrom Boolean.signature n k gates →
        Program.IsCodeFrom signature (2 * n + 1) (2 * k) (dualCode gates)
  | _, [], _ => trivial
  | k, g :: gates, h => by
    obtain ⟨⟨hlen, hlt⟩, hrest⟩ := h
    rw [show dualCode (g :: gates) = dualGates g ++ dualCode gates from rfl,
      Program.isCodeFrom_append, length_dualGates]
    refine ⟨?_, by simpa [Nat.mul_add] using isCodeFrom_dualCode hrest⟩
    have hw (j : ℕ) (hj : j < g.2.length) : g.2.getD j 0 < n + k := getD_lt_of_isCode hj hlt
    rcases g with ⟨_ | _ | _ | _, args⟩ <;> simp only at hlen hw
    · exact isCodeFrom_pair rfl rfl (by simp) (by simp)
    all_goals
      have h₀ := hw 0 (by omega)
      try have h₁ := hw 1 (by omega)
      refine isCodeFrom_pair rfl rfl ?_ ?_ <;>
        simp only [railWire, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq] <;>
        omega

/-- Evaluating two gates, the second reading only wires computed before the first. -/
private theorem evalCode_pair {σ : Signature} {U : Type*} (I : Interpretation σ U)
    (d : U) (vs : List U)
    (g₁ g₂ : σ.Op × List ℕ) (h₂ : ∀ i ∈ g₂.2, i < vs.length) :
    evalCode I d vs [g₁, g₂] = vs ++ [I g₁.1 fun a => g₁.2[a.val]?.elim d (vs.getD · d),
      I g₂.1 fun a => g₂.2[a.val]?.elim d (vs.getD · d)] := by
  rw [show [g₁, g₂] = [g₁] ++ [g₂] from rfl, evalCode_append_singleton,
    show [g₁] = [] ++ [g₁] from rfl, evalCode_append_singleton, evalCode_nil]
  have hv : (fun a : Fin (σ.Arity g₂.1) => g₂.2[a.val]?.elim d
      ((vs ++ [I g₁.1 fun a => g₁.2[a.val]?.elim d (vs.getD · d)]).getD · d)) =
      fun a => g₂.2[a.val]?.elim d (vs.getD · d) := by
    funext a
    rcases ha : g₂.2[a.val]? with _ | i
    · rfl
    · simp only [Option.elim]
      rw [List.getD_append _ _ _ _ (h₂ i (List.mem_of_getElem? ha))]
  rw [hv]
  simp

/-- Evaluating the dual-rail translation of a single binary gate (`and` or `or`) appends the gate's
value and its negation to `railBits vs`. -/
private theorem evalCode_dualGates_binary (vs : List Bool) {a b : ℕ} (ha : a < vs.length)
    (hb : b < vs.length) :
    evalCode interpretation false (railBits vs) (dualGates (.and, [a, b])) =
      railBits (vs ++
        [Boolean.interpretation .and fun k => [a, b][k.val]?.elim false (vs.getD · false)]) ∧
    evalCode interpretation false (railBits vs) (dualGates (.or, [a, b])) =
      railBits (vs ++
        [Boolean.interpretation .or fun k => [a, b][k.val]?.elim false (vs.getD · false)]) := by
  have hlr : (railBits vs).length = 2 * vs.length + 1 := length_railBits vs
  have hTa := getD_railBits_true vs ha
  have hFa := getD_railBits_false vs ha
  have hTb := getD_railBits_true vs hb
  have hFb := getD_railBits_false vs hb
  simp only [List.getD_eq_getElem?_getD] at hTa hFa hTb hFb
  rw [railBits_append, railBits_append]
  constructor <;>
    (simp only [dualGates, List.getD_cons_zero, List.getD_cons_succ]
     rw [evalCode_pair _ _ _ _ _ (by simp [railWire]; omega)]
     simp [interpretation, Boolean.interpretation, hTa, hFa, hTb, hFb])

private theorem evalCode_dualCode_of_step {U : Type*}
    (I : Interpretation signature U) (IB : Interpretation Boolean.signature U) (d : U)
    (lift : List U → List U)
    (hstep : ∀ (vs : List U) (g : Boolean.Op × List ℕ),
      g.2.length = Boolean.signature.Arity g.1 → (∀ i ∈ g.2, i < vs.length) →
      evalCode I d (lift vs) (dualGates g) =
        lift (vs ++ [IB g.1 fun a => g.2[a.val]?.elim d (vs.getD · d)]))
    (x : List U) {gates : List (Boolean.Op × List ℕ)}
    (h : Program.IsCodeFrom Boolean.signature x.length 0 gates) :
    evalCode I d (lift x) (dualCode gates) = lift (evalCode IB d x gates) := by
  induction gates using List.reverseRecOn with
  | nil => rfl
  | append_singleton gates g ih =>
    rw [Program.isCodeFrom_append] at h
    obtain ⟨hgates, ⟨⟨hlen, hlt⟩, -⟩⟩ := h
    rw [dualCode_append, evalCode_append, ih hgates, evalCode_append_singleton,
      show dualCode [g] = dualGates g by simp [dualCode]]
    exact hstep _ g hlen fun i hi => by
      have := hlt i hi
      rw [length_evalCode]
      omega

/-- **The translated gate list computes the dual-rail values**: on the dual-rail inputs, the
gates translating gate `j` carry the value of gate `j` and its negation. -/
theorem evalCode_dualCode (x : List Bool) {gates : List (Boolean.Op × List ℕ)}
    (h : Program.IsCodeFrom Boolean.signature x.length 0 gates) :
    evalCode interpretation false (railBits x) (dualCode gates) =
      railBits (evalCode Boolean.interpretation false x gates) :=
  evalCode_dualCode_of_step interpretation Boolean.interpretation false railBits
    (fun vs g hlen hlt => by
    have hw (j : ℕ) (hj : j < g.2.length) : g.2.getD j 0 < vs.length := getD_lt_of_isCode hj hlt
    have hlr : (railBits vs).length = 2 * vs.length + 1 := length_railBits vs
    rcases g with ⟨_ | _ | _ | _, args⟩ <;> simp only at hlen hw
    · obtain rfl : args = [] := List.length_eq_zero_iff.1 hlen
      rw [railBits_append]
      simp only [dualGates]
      rw [evalCode_pair _ _ _ _ _ (by simp)]
      simp [interpretation, Boolean.interpretation]
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
      have ha : a < vs.length := by simpa using hw 0 (by simp)
      have hTa := getD_railBits_true vs ha
      have hFa := getD_railBits_false vs ha
      simp only [List.getD_eq_getElem?_getD] at hTa hFa
      rw [railBits_append]
      simp only [dualGates, List.getD_cons_zero]
      rw [evalCode_pair _ _ _ _ _ (by simp [railWire]; omega)]
      simp [interpretation, Boolean.interpretation, hTa, hFa]
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
      exact (evalCode_dualGates_binary vs (by simpa using hw 0 (by simp))
        (by simpa using hw 1 (by simp))).1
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
      exact (evalCode_dualGates_binary vs (by simpa using hw 0 (by simp))
        (by simpa using hw 1 (by simp))).2) x h

/-! ### Circuits -/

section Circuit

variable {n m : ℕ}

/-- The dual-rail inputs of an input of a De Morgan circuit (`railBits`). -/
def railBitString (x : BitString n) : BitString (2 * n + 1) :=
  fun i => (railBits (List.ofFn x)).getD i false

/-- Listing the bits of `railBitString x` gives `railBits (List.ofFn x)`. -/
theorem ofFn_railBitString (x : BitString n) :
    List.ofFn (railBitString x) = railBits (List.ofFn x) :=
  List.ext_getElem (by simp) fun _ _ h₂ =>
    (List.getElem_ofFn _).trans (List.getD_eq_getElem _ _ h₂)

/-- The dual-rail code of a De Morgan circuit `c` is a valid monotone circuit code. -/
theorem isSome_ofCode_dualRail (c : Circuit Boolean.signature n m) :
    (Circuit.ofCode (2 * n + 1) m (dualCode c.code.1, c.code.2.map (railWire true)) :
      Option (Circuit signature (2 * n + 1) m)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨isCodeFrom_dualCode c.isCodeFrom_code, by simp [Circuit.code], fun i hi => ?_⟩
  simp only [Circuit.code, List.mem_map, List.mem_ofFn] at hi
  obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hi
  have := (c.outputs j).toNat_lt
  have hl := Circuit.length_code_fst c
  simp only [length_dualCode, railWire, ↓reduceIte]
  omega

/-- **The dual-rail translation of a De Morgan circuit**: a monotone circuit on the `2 n + 1`
dual-rail inputs with two gates for every gate. -/
def dualRail (c : Circuit Boolean.signature n m) : Circuit signature (2 * n + 1) m :=
  (Circuit.ofCode (2 * n + 1) m (dualCode c.code.1, c.code.2.map (railWire true))).get
    (isSome_ofCode_dualRail c)

/-- The code of `dualRail c` consists of `dualCode c.code.1` and the positive output rails. -/
theorem code_dualRail (c : Circuit Boolean.signature n m) :
    (dualRail c).code = (dualCode c.code.1, c.code.2.map (railWire true)) :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

/-- The dual-rail translation has twice the size. -/
theorem size_dualRail (c : Circuit Boolean.signature n m) : (dualRail c).size = 2 * c.size := by
  rw [← Circuit.length_code_fst, code_dualRail, length_dualCode, Circuit.length_code_fst]

/-- The dual-rail translation has exactly one AND gate per original binary AND or OR gate.
Negations become idempotent OR gates and therefore have no AND cost. -/
theorem cost_dualRail (c : Circuit Boolean.signature n m) :
    (dualRail c).program.cost andCost = c.program.cost Boolean.binaryCost := by
  have h := congrArg (fun code => (code.1.map fun g => andCost g.1).sum) (code_dualRail c)
  rw [sum_andCost_dualCode] at h
  simpa only [Circuit.code, Program.code_eq_ofFn_lines, List.map_ofFn, Function.comp_apply,
    Line.code_fst, List.sum_ofFn, ← Program.cost_eq_sum] using h

private theorem toNat_outputs_dualRail (c : Circuit Boolean.signature n m) (j : Fin m) :
    ((dualRail c).outputs j).toNat = railWire true (c.outputs j).toNat := by
  simpa [Circuit.code] using congrArg (fun code => code.2[j.val]?) (code_dualRail c)

/-- **The dual-rail translation computes the same function** on the dual-rail inputs. -/
theorem eval_dualRail (c : Circuit Boolean.signature n m) (x : BitString n) (j : Fin m) :
    (dualRail c).eval interpretation (railBitString x) j = c.eval Boolean.interpretation x j := by
  rw [Circuit.eval_eq_getD _ _ false, Circuit.eval_eq_getD _ _ false, code_dualRail,
    toNat_outputs_dualRail, ofFn_railBitString,
    evalCode_dualCode _ (by simpa using c.isCodeFrom_code)]
  have := (c.outputs j).toNat_lt
  have hl := Circuit.length_code_fst c
  exact getD_railBits_true _ (by simp only [length_evalCode, List.length_ofFn]; omega)

private def railDepths (ds : List ℕ) : List ℕ :=
  0 :: ds.flatMap fun d => [d, d]

private theorem length_railDepths (ds : List ℕ) :
    (railDepths ds).length = 2 * ds.length + 1 := by
  simp [railDepths, List.length_flatMap, Nat.mul_comm]

private theorem railDepths_append (ds : List ℕ) (v : ℕ) :
    railDepths (ds ++ [v]) = railDepths ds ++ [v, v] := by
  simp [railDepths]

private theorem railDepths_replicate_zero (n : ℕ) :
    railDepths (List.replicate n 0) = List.replicate (2 * n + 1) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    simpa [railDepths, List.replicate_succ, hstep] using congrArg (0 :: 0 :: ·) ih

private theorem getD_railDepths (ds : List ℕ) (b : Bool) {w : ℕ} (hw : w < ds.length) :
    (railDepths ds).getD (railWire b w) 0 = ds.getD w 0 := by
  cases b
  · exact (getD_flatMap_pair id id 0 ds hw).2
  · exact (getD_flatMap_pair id id 0 ds hw).1

private theorem evalCode_depth_dualCode (ds : List ℕ) {gates : List (Boolean.Op × List ℕ)}
    (h : Program.IsCodeFrom Boolean.signature ds.length 0 gates) :
    evalCode (depthInterpretation (σ := signature) fun _ => 1) 0
      (railDepths ds) (dualCode gates) =
    railDepths (evalCode (depthInterpretation (σ := Boolean.signature) fun _ => 1) 0 ds gates) :=
  evalCode_dualCode_of_step _ _ 0 railDepths (fun vs g hlen hlt => by
    have hlr : (railDepths vs).length = 2 * vs.length + 1 := length_railDepths vs
    rcases g with ⟨op, args⟩
    cases op with
    | const _ =>
      obtain rfl : args = [] := List.length_eq_zero_iff.1 hlen
      rw [railDepths_append]
      simp only [dualGates]
      rw [evalCode_pair _ _ _ _ _ (by simp)]
      simp [depthInterpretation]
    | not =>
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
      have ha : a < vs.length := hlt a (List.mem_singleton_self a)
      have hTa := getD_railDepths vs true ha
      have hFa := getD_railDepths vs false ha
      simp only [List.getD_eq_getElem?_getD] at hTa hFa
      rw [railDepths_append]
      simp only [dualGates, List.getD_cons_zero]
      rw [evalCode_pair _ _ _ _ _ (by simp [railWire]; omega)]
      simp [depthInterpretation, Fin.foldl_succ, hTa, hFa]
    | and | or =>
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
      have ha : a < vs.length := hlt a (by simp)
      have hb : b < vs.length := hlt b (by simp)
      have hTa := getD_railDepths vs true ha
      have hFa := getD_railDepths vs false ha
      have hTb := getD_railDepths vs true hb
      have hFb := getD_railDepths vs false hb
      simp only [List.getD_eq_getElem?_getD] at hTa hFa hTb hFb
      rw [railDepths_append]
      simp only [dualGates, List.getD_cons_zero, List.getD_cons_succ]
      rw [evalCode_pair _ _ _ _ _ (by simp [railWire]; omega)]
      simp [depthInterpretation, Fin.foldl_succ, hTa, hFa, hTb, hFb]) ds h

/-- **The dual-rail translation preserves circuit depth**: every gate translates to two parallel
monotone gates reading the positive and negative rails of its original arguments, so every output
wire—and hence the circuit—has the exact same depth as in `c`. -/
theorem depth_dualRail (c : Circuit Boolean.signature n m) :
    (dualRail c).depth = c.depth := by
  rw [← Circuit.depthWith_one, ← Circuit.depthWith_one,
    Circuit.depthWith_eq_sup, Circuit.depthWith_eq_sup]
  refine Finset.sup_congr rfl fun j _ => ?_
  change (dualRail c).program.wireDepthsWith (fun _ => 1) ((dualRail c).outputs j) =
    c.program.wireDepthsWith (fun _ => 1) (c.outputs j)
  rw [← (dualRail c).getD_evalCode_depthInterpretation (fun _ => 1) j,
    code_dualRail, ← railDepths_replicate_zero n,
    evalCode_depth_dualCode _ (by simpa only [List.length_replicate] using c.isCodeFrom_code),
    toNat_outputs_dualRail, getD_railDepths _ true (by
      rw [length_evalCode, List.length_replicate]
      exact c.toNat_outputs_lt j),
    c.getD_evalCode_depthInterpretation (fun _ => 1) j]

end Circuit

end Cslib.Circuits.Monotone
