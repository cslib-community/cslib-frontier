/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Languages.Slice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Foundations.Combinatorics.DepthReduction
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.CircuitBound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Valiant's (1977) Boolean Circuit Depth Reduction and Linear-Size Log-Depth `B₂` Transfer

This file formalizes **Valiant's depth reduction for fan-in-`≤ 2` Boolean circuits** [Valiant1977],
[Jukna, Lemma 1.4 & Section 1.4][Jukna2012], applying `Cslib.IsGrading.exists_sdiff`
(`CslibFrontier.Foundations.Combinatorics.DepthReduction`) to reduce any fan-in-`≤ 2` circuit
over an arbitrary signature `σ` (covering both the full binary basis `B₂` = `fullSignature 2 Bool`
and the De Morgan basis `Boolean.signature`) to a depth-3 `OR ∘ AND ∘ OR` alternating formula
(`AltFormula n 3`) of bounded bottom clause width:

1. **Concrete fan-in-`≤ 2` depth reduction (`exists_depthThree_valiant_of_fanIn_le_two`):** for any
   `C : Circuit σ n 1` with `C.depth < 2 ^ k`, `r ≤ k`, and `0 < k`, setting
   `K := 2 ^ (2 ^ (k - r) - 1)`, there exist `B ≤ (2 * r * C.size) / k` and `F : AltFormula n 3`
   computing `C.eval I · 0` with bottom clause width at most `K` and size
   `F.size ≤ 1 + 2 ^ B * (1 + (B + 1) * 2 ^ K)`.
2. **Asymptotic `O(n)`-size `O(log n)`-depth reduction (`valiant_depth_reduction_linear_log`):**
   every language with `O(n)`-size, `O(log n)`-depth fan-in-`≤ 2` circuits admits, for every
   `ε > 0`, a constant `K` such that for all sufficiently large `n`, `L.slice n` is computed by a
   depth-3 `AltFormula n 3` with bottom fan-in `≤ ⌊n ^ ε⌋₊` and size
   `≤ 2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1))`.
3. **Linear-size log-depth `B₂` & De Morgan transfer criteria
   (`not_linear_size_log_depth_b2_of_depthThree_lb`,
   `not_linear_size_log_depth_deMorgan_of_depthThree_lb`):** contrapositive transfer showing that
   proving strong depth-3 `AltFormula n 3` lower bounds with bottom fan-in `n ^ ε` rules out
   simultaneous `O(n)`-size, `O(log n)`-depth (`SIZE-DEPTH(O(n), O(log n))`) circuit families over
   the full binary basis `B₂` or De Morgan basis.

## Scope

* Applies to fan-in-`≤ 2` Boolean circuits of simultaneous linear size `O(n)` and logarithmic depth
  `O(log n)` (`SIZE-DEPTH(O(n), O(log n))`). Unrestricted-depth superlinear `B₂` lower bounds are
  outside the scope of Valiant's depth-reduction transfer.

## Main definitions

* `Cslib.Circuits.Boolean.AltFormula.BottomWidthAtMost`: bottom-clause width bound for a depth-3
  `OR ∘ AND ∘ OR` alternating formula `F : AltFormula n 3`.

## Main results

* `Cslib.Circuits.Boolean.exists_depthThree_valiant_of_fanIn_le_two`: finite Valiant (1977)
  fan-in-`≤ 2` circuit-to-depth-3 reduction.
* `Cslib.Circuits.Boolean.valiant_depth_reduction_linear_log`: asymptotic `2 ^ O(n / log log n)`
  depth-3 reduction for `O(n)`-size, `O(log n)`-depth circuits.
* `Cslib.Circuits.Boolean.not_linear_size_log_depth_b2_of_depthThree_lb`,
  `Cslib.Circuits.Boolean.not_linear_size_log_depth_deMorgan_of_depthThree_lb`: linear-size
  log-depth (`SIZE-DEPTH(O(n), O(log n))`) `B₂` and De Morgan lower-bound transfer criteria.

## References

* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.Circuits Cslib.Logic.PL Filter Finset

/-! ### Section 1: Bottom-width predicate and restricted `K`-CNF builder -/

/-- A depth-3 alternating formula (`OR` of `AND`s of `OR`-clauses) has **bottom width at most `w`**
when every bottom `OR`-clause contains at most `w` literals. -/
@[expose] def AltFormula.BottomWidthAtMost {n : ℕ} (F : AltFormula n 3) (w : ℕ) : Prop :=
  ∀ andBranch ∈ F, ∀ orClause ∈ andBranch, orClause.length ≤ w

section RestrictedCNF

variable {n : ℕ}

/-- Clause over the coordinates in `S` that evaluates to `false` precisely on assignments agreeing
with `a` on `S`. -/
private noncomputable def restrictedClause (S : Finset (Fin n)) (a : S → Bool) :
    AltFormula n 1 :=
  S.attach.toList.map fun i => (i.val, !a i)

private theorem length_restrictedClause (S : Finset (Fin n)) (a : S → Bool) :
    (restrictedClause S a).length = S.card := by
  simp [restrictedClause]

private theorem size_restrictedClause (S : Finset (Fin n)) (a : S → Bool) :
    AltFormula.size (restrictedClause S a) = 1 := by
  simp [restrictedClause, AltFormula.size]

private theorem eval_restrictedClause (S : Finset (Fin n)) (a : S → Bool) (x : BitString n) :
    AltFormula.eval .or (restrictedClause S a) x = true ↔ ∃ i : S, x i.val ≠ a i := by
  simp only [restrictedClause, AltFormula.eval, List.any_map, List.any_eq_true, Finset.mem_toList,
    Finset.mem_attach, true_and, Function.comp_apply, Literal.eval, beq_iff_eq, Bool.eq_not_iff,
    ne_eq]

/-- Extend a partial assignment `a : S → U` by a default symbol `u₀` outside `S`. -/
@[expose] def extendWith {U : Type*} (u₀ : U) (S : Finset (Fin n)) (a : S → U) : Fin n → U :=
  fun i => if hi : i ∈ S then a ⟨i, hi⟩ else u₀

/-- `extendWith u₀ S a` agrees with `a` on every coordinate of `S`. -/
theorem extendWith_mem {U : Type*} (u₀ : U) (S : Finset (Fin n)) (a : S → U) (i : S) :
    extendWith u₀ S a i.val = a i := by
  simp [extendWith, i.property]

/-- Extend a partial assignment `a : S → Bool` by `false` outside `S`. -/
@[expose] def extendOn (S : Finset (Fin n)) (a : S → Bool) : BitString n :=
  extendWith false S a

/-- `extendOn S a` agrees with `a` on every coordinate of `S`. -/
theorem extendOn_mem (S : Finset (Fin n)) (a : S → Bool)
    (i : S) : extendOn S a i.val = a i :=
  extendWith_mem false S a i

/-- `K`-CNF over the coordinates in `S` computing a Boolean function `h` that depends only on `S`.
It emits one clause of width `#S` for each falsifying assignment on `S`. -/
private noncomputable def restrictedCNF (S : Finset (Fin n)) (h : BitString n → Bool) :
    AltFormula n 2 :=
  ((Finset.univ : Finset (S → Bool)).toList.filter fun a =>
    decide (h (extendOn S a) = false)).map (restrictedClause S)

private theorem length_mem_restrictedCNF (S : Finset (Fin n)) (h : BitString n → Bool)
    {c : AltFormula n 1} (hc : c ∈ restrictedCNF S h) : c.length = S.card := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hc
  exact length_restrictedClause S a

private theorem length_restrictedCNF_le (S : Finset (Fin n)) (h : BitString n → Bool) :
    (restrictedCNF S h).length ≤ 2 ^ S.card := by
  rw [restrictedCNF, List.length_map]
  have h1 := List.length_filter_le (fun a : S → Bool => decide (h (extendOn S a) = false))
    (Finset.univ : Finset (S → Bool)).toList
  have h2 : (Finset.univ : Finset (S → Bool)).toList.length = 2 ^ S.card := by
    simp [Finset.length_toList]
  exact h1.trans_eq h2

private theorem sum_size_restrictedCNF (S : Finset (Fin n)) (h : BitString n → Bool) :
    ((restrictedCNF S h).map AltFormula.size).sum = (restrictedCNF S h).length := by
  rw [restrictedCNF, List.map_map]
  have hconst : ∀ a ∈ ((Finset.univ : Finset (S → Bool)).toList.filter fun a =>
      decide (h (extendOn S a) = false)),
      (AltFormula.size ∘ restrictedClause S) a = 1 := fun a _ => size_restrictedClause S a
  rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, smul_eq_mul, mul_one,
    List.length_map]

private theorem eval_restrictedCNF (S : Finset (Fin n)) (h : BitString n → Bool)
    (hdep : ∀ x x' : BitString n, (∀ i ∈ S, x i = x' i) → h x = h x') (x : BitString n) :
    AltFormula.eval .and (restrictedCNF S h) x = h x := by
  rw [Bool.eq_iff_iff, restrictedCNF, AltFormula.eval, List.all_map, List.all_eq_true]
  simp only [List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq,
    Function.comp_apply, eval_restrictedClause]
  have hagree : h x = h (extendOn S fun i : S => x i.val) :=
    hdep x _ fun i hi => (extendOn_mem S (fun j : S => x j.val) ⟨i, hi⟩).symm
  constructor
  · intro hall
    cases hx : h x with
    | true => rfl
    | false =>
      rw [hagree] at hx
      obtain ⟨i, hi⟩ := hall (fun j : S => x j.val) hx
      exact absurd rfl hi
  · intro hx a ha
    by_contra hnot
    push Not at hnot
    have heq : h x = h (extendOn S a) :=
      hdep x _ fun i hi => (hnot ⟨i, hi⟩).trans (extendOn_mem S a ⟨i, hi⟩).symm
    rw [hx, ha] at heq
    cases heq

private theorem eval_and_append (F G : AltFormula n 2) (x : BitString n) :
    AltFormula.eval .and (F ++ G) x = (AltFormula.eval .and F x && AltFormula.eval .and G x) :=
  List.all_append

private theorem eval_and_flatMap {α : Type*} (l : List α) (f : α → AltFormula n 2)
    (x : BitString n) :
    AltFormula.eval (d := 2) .and (l.flatMap f) x =
      l.all fun a => AltFormula.eval .and (f a) x :=
  List.all_flatMap

end RestrictedCNF

/-! ### Section 2: Concrete Valiant (1977) fan-in-`≤ 2` depth reduction -/

section ConcreteReduction

variable {σ : Signature} {U : Type*} {n g : ℕ}

/-- Topological key on `Wire n g`: inputs map to `0`, gate `j` maps to `j.val + 1`. -/
@[expose] def wireRank : Wire n g → ℕ
  | .input _ => 0
  | .gate j => j.val + 1

/-- Every input wire of gate `j` has strictly smaller `wireRank` than `.gate j`. -/
theorem wireRank_lines_lt (p : Program σ n g) (j : Fin g)
    (a : Fin (σ.Arity (p.lines j).op)) :
    wireRank ((p.lines j).wires a) < wireRank (n := n) (.gate j) := by
  cases hw : (p.lines j).wires a with
  | input _ => exact Nat.succ_pos _
  | gate j' => exact Nat.succ_lt_succ (p.lt_of_lines_wires_eq_gate j a j' hw)

/-- Residual wire evaluation given fixed values `y` on cut wires `T`: reading a wire in `T`
returns its guessed value immediately without descending further. -/
def residualEval (p : Program σ n g) (I : Interpretation σ U)
    (T : Finset (Wire n g)) (y : T → U) (x : Fin n → U) (w : Wire n g) : U :=
  if h : w ∈ T then y ⟨w, h⟩
  else
    match w with
    | .input i => x i
    | .gate j => I (p.lines j).op fun a => residualEval p I T y x ((p.lines j).wires a)
termination_by wireRank w
decreasing_by exact wireRank_lines_lt p j a

/-- Local gate consistency value at wire `w`: evaluates `w` from its children under `residualEval`
without short-circuiting at `w` itself. -/
@[expose] def gateCheck (p : Program σ n g) (I : Interpretation σ U)
    (T : Finset (Wire n g)) (y : T → U) (x : Fin n → U) : Wire n g → U
  | .input i => x i
  | .gate j => I (p.lines j).op fun a => residualEval p I T y x ((p.lines j).wires a)

/-- Reading a cut wire `w ∈ T` under `residualEval` returns its guessed value `y ⟨w, hw⟩`. -/
theorem residualEval_of_mem (p : Program σ n g) (I : Interpretation σ U)
    (T : Finset (Wire n g)) (y : T → U) (x : Fin n → U) {w : Wire n g} (hw : w ∈ T) :
    residualEval p I T y x w = y ⟨w, hw⟩ := by
  rw [residualEval, dite_eq_left hw]

/-- Reading an uncut input wire under `residualEval` returns `x i`. -/
theorem residualEval_of_notMem_input (p : Program σ n g) (I : Interpretation σ U)
    (T : Finset (Wire n g)) (y : T → U) (x : Fin n → U) {i : Fin n}
    (hw : Wire.input i ∉ T) :
    residualEval p I T y x (.input i) = x i := by
  rw [residualEval, dite_eq_right hw]

/-- Reading an uncut gate wire under `residualEval` evaluates the gate on its children. -/
theorem residualEval_of_notMem_gate (p : Program σ n g) (I : Interpretation σ U)
    (T : Finset (Wire n g)) (y : T → U) (x : Fin n → U) {j : Fin g}
    (hw : Wire.gate j ∉ T) :
    residualEval p I T y x (.gate j) =
      I (p.lines j).op fun a => residualEval p I T y x ((p.lines j).wires a) := by
  rw [residualEval, dite_eq_right hw]

/-- Evaluating `residualEval` with the true circuit trace on the cut wires recovers `p.trace`
at every wire. -/
theorem residualEval_trace (p : Program σ n g) (I : Interpretation σ U)
    (T : Finset (Wire n g)) (x : Fin n → U) (u : Wire n g) :
    residualEval p I T (fun t => p.trace I x t.val) x u = p.trace I x u := by
  refine p.wire_induction
    (P := fun u => residualEval p I T (fun t => p.trace I x t.val) x u = p.trace I x u)
    (fun i => ?_) (fun j ih => ?_) u
  · by_cases h : Wire.input i ∈ T
    · rw [residualEval_of_mem _ _ _ _ _ h]
    · rw [residualEval_of_notMem_input _ _ _ _ _ h]; rfl
  · by_cases h : Wire.gate j ∈ T
    · rw [residualEval_of_mem _ _ _ _ _ h]
    · rw [residualEval_of_notMem_gate _ _ _ _ _ h, p.trace_gate]
      exact congrArg (I (p.lines j).op) (funext ih)

/-- Evaluating `gateCheck` with the true circuit trace on the cut wires recovers `p.trace` at
every wire. -/
theorem gateCheck_trace (p : Program σ n g) (I : Interpretation σ U)
    (T : Finset (Wire n g)) (x : Fin n → U) (w : Wire n g) :
    gateCheck p I T (fun t => p.trace I x t.val) x w = p.trace I x w := by
  cases w with
  | input i => rfl
  | gate j =>
    change I (p.lines j).op
        (fun a => residualEval p I T (fun t => p.trace I x t.val) x ((p.lines j).wires a)) =
      p.trace I x (.gate j)
    rw [p.trace_gate]
    exact congrArg (I (p.lines j).op) (funext fun a => residualEval_trace p I T x _)

/-- Any cut-wire assignment `y : T → U` passing all local `gateCheck` equations agrees with the
circuit trace `p.trace I x` on every wire (hence uniquely equals `fun t => p.trace I x t.val`). -/
theorem residualEval_eq_trace_of_gateCheck (p : Program σ n g) (I : Interpretation σ U)
    (T : Finset (Wire n g)) (y : T → U) (x : Fin n → U)
    (hcons : ∀ t : T, gateCheck p I T y x t.val = y t) (u : Wire n g) :
    residualEval p I T y x u = p.trace I x u := by
  refine p.wire_induction (P := fun u => residualEval p I T y x u = p.trace I x u)
    (fun i => ?_) (fun j ih => ?_) u
  · by_cases h : Wire.input i ∈ T
    · rw [residualEval_of_mem _ _ _ _ _ h, ← hcons ⟨.input i, h⟩]; rfl
    · rw [residualEval_of_notMem_input _ _ _ _ _ h]; rfl
  · by_cases h : Wire.gate j ∈ T
    · rw [residualEval_of_mem _ _ _ _ _ h, ← hcons ⟨.gate j, h⟩, gateCheck, p.trace_gate]
      exact congrArg (I (p.lines j).op) (funext ih)
    · rw [residualEval_of_notMem_gate _ _ _ _ _ h, p.trace_gate]
      exact congrArg (I (p.lines j).op) (funext ih)

/-- **Fixed-point characterization of cut-wire guessing**: `p.trace I x w = true` iff there exists
an assignment `y : T → Bool` to the cut wires making `residualEval p I T y x w = true` and
consistent with `gateCheck` at every `t ∈ T`. -/
private theorem trace_eq_true_iff_exists_cutAssign (p : Program σ n g) (I : Interpretation σ Bool)
    (T : Finset (Wire n g)) (x : BitString n) (w : Wire n g) :
    p.trace I x w = true ↔
      ∃ y : T → Bool,
        residualEval p I T y x w = true ∧
        ∀ t : T, gateCheck p I T y x t.val = y t := by
  constructor
  · intro hw
    exact ⟨fun t => p.trace I x t.val, (residualEval_trace p I T x w).trans hw,
      fun t => gateCheck_trace p I T x t.val⟩
  · rintro ⟨y, hw, hcons⟩
    rw [← residualEval_eq_trace_of_gateCheck p I T y x hcons w]
    exact hw

/-- Cone of input coordinates influencing `residualEval p I T y · w`: stops at cut wires in `T`. -/
def residualDep (p : Program σ n g) (T : Finset (Wire n g)) (w : Wire n g) :
    Finset (Fin n) :=
  if w ∈ T then ∅
  else
    match w with
    | .input i => {i}
    | .gate j => Finset.univ.biUnion fun a => residualDep p T ((p.lines j).wires a)
termination_by wireRank w
decreasing_by exact wireRank_lines_lt p j a

/-- A cut wire `w ∈ T` has empty residual input dependency cone. -/
theorem residualDep_of_mem (p : Program σ n g) (T : Finset (Wire n g)) {w : Wire n g}
    (hw : w ∈ T) : residualDep p T w = ∅ := by
  unfold residualDep
  exact ite_eq_left hw

/-- An uncut input wire `.input i ∉ T` has singleton residual input dependency `{i}`. -/
theorem residualDep_of_notMem_input (p : Program σ n g) (T : Finset (Wire n g))
    {i : Fin n} (hw : Wire.input i ∉ T) : residualDep p T (.input i) = {i} := by
  unfold residualDep
  exact ite_eq_right hw

/-- An uncut gate wire `.gate j ∉ T` has residual dependency equal to the union of its inputs. -/
theorem residualDep_of_notMem_gate (p : Program σ n g) (T : Finset (Wire n g))
    {j : Fin g} (hw : Wire.gate j ∉ T) :
    residualDep p T (.gate j) =
      Finset.univ.biUnion fun a => residualDep p T ((p.lines j).wires a) := by
  conv_lhs => unfold residualDep
  exact ite_eq_right hw

/-- Cone of input coordinates influencing `gateCheck p I T y · w`. -/
@[expose] def gateCheckDep (p : Program σ n g) (T : Finset (Wire n g)) :
    Wire n g → Finset (Fin n)
  | .input i => {i}
  | .gate j => Finset.univ.biUnion fun a => residualDep p T ((p.lines j).wires a)

/-- Defining equation for `gateCheckDep` on a gate wire `.gate j`. -/
theorem gateCheckDep_gate (p : Program σ n g) (T : Finset (Wire n g)) (j : Fin g) :
    gateCheckDep p T (.gate j) =
      Finset.univ.biUnion fun a => residualDep p T ((p.lines j).wires a) := by
  rfl

/-- `residualEval` depends on `x` only through the input cone `residualDep p T w`. -/
theorem residualEval_congr_on_dep (p : Program σ n g) (I : Interpretation σ U)
    (T : Finset (Wire n g)) (y : T → U) (x x' : Fin n → U) (w : Wire n g)
    (h : ∀ i ∈ residualDep p T w, x i = x' i) :
    residualEval p I T y x w = residualEval p I T y x' w := by
  refine p.wire_induction (P := fun u =>
      (∀ i ∈ residualDep p T u, x i = x' i) →
        residualEval p I T y x u = residualEval p I T y x' u)
    (fun i hi => ?_) (fun j ih hj => ?_) w h
  · by_cases hm : Wire.input i ∈ T
    · rw [residualEval_of_mem _ _ _ _ _ hm, residualEval_of_mem _ _ _ _ _ hm]
    · rw [residualEval_of_notMem_input _ _ _ _ _ hm, residualEval_of_notMem_input _ _ _ _ _ hm]
      apply hi i
      rw [residualDep_of_notMem_input _ _ hm]
      exact Finset.mem_singleton_self i
  · by_cases hm : Wire.gate j ∈ T
    · rw [residualEval_of_mem _ _ _ _ _ hm, residualEval_of_mem _ _ _ _ _ hm]
    · rw [residualEval_of_notMem_gate _ _ _ _ _ hm, residualEval_of_notMem_gate _ _ _ _ _ hm]
      refine congrArg (I (p.lines j).op) (funext fun a => ih a fun i hi => hj i ?_)
      rw [residualDep_of_notMem_gate _ _ hm]
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hi⟩

/-- `gateCheck` depends on `x` only through the input cone `gateCheckDep p T w`. -/
theorem gateCheck_congr_on_dep (p : Program σ n g) (I : Interpretation σ U)
    (T : Finset (Wire n g)) (y : T → U) (x x' : Fin n → U) (w : Wire n g)
    (h : ∀ i ∈ gateCheckDep p T w, x i = x' i) :
    gateCheck p I T y x w = gateCheck p I T y x' w := by
  cases w with
  | input i => exact h i (Finset.mem_singleton_self i)
  | gate j =>
    refine congrArg (I (p.lines j).op) (funext fun a =>
      residualEval_congr_on_dep p I T y x x' _ fun i hi =>
        h i (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hi⟩))

/-- Active edge set of `C`: all edges `(line.wires a, .gate j)` entering gates of depth at most
`C.depth`. Restricting to active gates avoids dead high-depth gates while containing every wire
reachable from `C.outputs 0`. -/
private def activeEdges (C : Circuit σ n 1) : Finset (Wire n C.size × Wire n C.size) :=
  (Finset.univ.filter fun j : Fin C.size => C.program.depths j ≤ C.depth).biUnion fun j =>
    Finset.univ.image fun a : Fin (σ.Arity (C.program.lines j).op) =>
      ((C.program.lines j).wires a, Wire.gate j)

private theorem card_activeEdges_le (hσ : ∀ op : σ.Op, σ.Arity op ≤ 2) (C : Circuit σ n 1) :
    (activeEdges C).card ≤ 2 * C.size := by
  calc (activeEdges C).card
      ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin C.size => C.program.depths j ≤ C.depth),
          (Finset.univ.image fun a : Fin (σ.Arity (C.program.lines j).op) =>
            ((C.program.lines j).wires a, Wire.gate j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin C.size => C.program.depths j ≤ C.depth), 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have har : σ.Arity (C.program.lines j).op ≤ 2 := hσ (C.program.lines j).op
        exact Finset.card_image_le.trans (by simpa only [Finset.card_univ, Fintype.card_fin] using
          har)
    _ ≤ ∑ _ : Fin C.size, 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = 2 * C.size := by simp [mul_comm]

private theorem isGrading_activeEdges (C : Circuit σ n 1) {k : ℕ} (hk : C.depth < 2 ^ k) :
    IsGrading (activeEdges C) (2 ^ k)
      (fun w => if C.program.wireDepths w ≤ C.depth then C.program.wireDepths w else 0) := by
  refine ⟨fun w => ?_, fun e he => ?_⟩
  · dsimp only
    split_ifs with h
    · exact lt_of_le_of_lt h hk
    · exact Nat.pow_pos (by decide)
  · simp only [activeEdges, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image] at he
    obtain ⟨j, hj, a, rfl⟩ := he
    have hlt : C.program.wireDepths ((C.program.lines j).wires a) < C.program.depths j :=
      C.program.wireDepths_lines_lt j a
    have hu : C.program.wireDepths ((C.program.lines j).wires a) ≤ C.depth :=
      (Nat.le_of_lt hlt).trans hj
    simp only [Program.wireDepths_gateWire, hu, hj, ↓reduceIte]
    exact hlt

private theorem card_dep_le_two_pow_grading (hσ : ∀ op : σ.Op, σ.Arity op ≤ 2)
    (C : Circuit σ n 1) {F : Finset (Wire n C.size × Wire n C.size)} {D : ℕ}
    {g' : Wire n C.size → ℕ} (hg' : IsGrading (activeEdges C \ F) D g') :
    ∀ w : Wire n C.size, C.program.wireDepths w ≤ C.depth →
      (residualDep C.program (F.image Prod.fst) w).card ≤ 2 ^ g' w ∧
      (gateCheckDep C.program (F.image Prod.fst) w).card ≤ 2 ^ g' w := by
  intro w
  refine C.program.wire_induction
    (P := fun u => C.program.wireDepths u ≤ C.depth →
      (residualDep C.program (F.image Prod.fst) u).card ≤ 2 ^ g' u ∧
      (gateCheckDep C.program (F.image Prod.fst) u).card ≤ 2 ^ g' u)
    (fun i _ => ?_) (fun j ih hj => ?_) w
  · have hpos : 1 ≤ 2 ^ g' (.input i) := Nat.one_le_pow _ _ (by decide)
    refine ⟨?_, ?_⟩
    · by_cases hm : Wire.input i ∈ F.image Prod.fst
      · rw [residualDep_of_mem _ _ hm]; simp
      · rw [residualDep_of_notMem_input _ _ hm]; simpa using hpos
    · simpa [gateCheckDep] using hpos
  · have hj' : C.program.depths j ≤ C.depth := hj
    have hchild : (Finset.univ.biUnion fun a : Fin (σ.Arity (C.program.lines j).op) =>
        residualDep C.program (F.image Prod.fst) ((C.program.lines j).wires a)).card ≤
        2 ^ g' (.gate j) := by
      by_cases hg0 : g' (.gate j) = 0
      · have hempty : ∀ a : Fin (σ.Arity (C.program.lines j).op),
            residualDep C.program (F.image Prod.fst) ((C.program.lines j).wires a) = ∅ := by
          intro a
          by_cases hmem : (C.program.lines j).wires a ∈ F.image Prod.fst
          · exact residualDep_of_mem _ _ hmem
          · have hedge : ((C.program.lines j).wires a, Wire.gate j) ∈ activeEdges C := by
              simp only [activeEdges, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_image]
              exact ⟨j, hj', a, rfl⟩
            have hnotF : ((C.program.lines j).wires a, Wire.gate j) ∉ F := fun hF =>
              hmem (Finset.mem_image.mpr ⟨_, hF, rfl⟩)
            have hlt : g' ((C.program.lines j).wires a) < g' (.gate j) :=
              hg'.2 _ (Finset.mem_sdiff.mpr ⟨hedge, hnotF⟩)
            omega
        have hzero : (Finset.univ.biUnion fun a : Fin (σ.Arity (C.program.lines j).op) =>
            residualDep C.program (F.image Prod.fst) ((C.program.lines j).wires a)) = ∅ := by
          ext v
          simp [hempty]
        rw [hzero]
        simp
      · have hgpos : 1 ≤ g' (.gate j) := Nat.pos_of_ne_zero hg0
        have hper : ∀ a : Fin (σ.Arity (C.program.lines j).op),
            (residualDep C.program (F.image Prod.fst) ((C.program.lines j).wires a)).card ≤
              2 ^ (g' (.gate j) - 1) := by
          intro a
          by_cases hmem : (C.program.lines j).wires a ∈ F.image Prod.fst
          · rw [residualDep_of_mem _ _ hmem]; simp
          · have hedge : ((C.program.lines j).wires a, Wire.gate j) ∈ activeEdges C := by
              simp only [activeEdges, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_image]
              exact ⟨j, hj', a, rfl⟩
            have hnotF : ((C.program.lines j).wires a, Wire.gate j) ∉ F := fun hF =>
              hmem (Finset.mem_image.mpr ⟨_, hF, rfl⟩)
            have hlt : g' ((C.program.lines j).wires a) < g' (.gate j) :=
              hg'.2 _ (Finset.mem_sdiff.mpr ⟨hedge, hnotF⟩)
            have hwa : C.program.wireDepths ((C.program.lines j).wires a) ≤ C.depth :=
              (Nat.le_of_lt (C.program.wireDepths_lines_lt j a)).trans hj'
            exact (ih a hwa).1.trans (Nat.pow_le_pow_right (by decide) (by omega))
        calc (Finset.univ.biUnion fun a : Fin (σ.Arity (C.program.lines j).op) =>
                residualDep C.program (F.image Prod.fst) ((C.program.lines j).wires a)).card
            ≤ ∑ a : Fin (σ.Arity (C.program.lines j).op),
                (residualDep C.program (F.image Prod.fst) ((C.program.lines j).wires a)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _ : Fin (σ.Arity (C.program.lines j).op), 2 ^ (g' (.gate j) - 1) :=
              Finset.sum_le_sum fun a _ => hper a
          _ = σ.Arity (C.program.lines j).op * 2 ^ (g' (.gate j) - 1) := by simp
          _ ≤ 2 * 2 ^ (g' (.gate j) - 1) := Nat.mul_le_mul_right _ (hσ _)
          _ = 2 ^ g' (.gate j) := by
              rw [← pow_succ', Nat.sub_add_cancel hgpos]
    refine ⟨?_, hchild⟩
    by_cases hm : Wire.gate j ∈ F.image Prod.fst
    · rw [residualDep_of_mem _ _ hm]; simp
    · rw [residualDep_of_notMem_gate _ _ hm]; exact hchild

/-- **Valiant cut-wire extraction**: for any fan-in-`≤ 2` circuit `C : Circuit σ n 1` with
`C.depth < 2 ^ k`, `r ≤ k`, and `0 < k`, there exists a cut set `T : Finset (Wire n C.size)` of
cardinality at most `(2 * r * C.size) / k` consisting of active wires such that every active wire
has residual and gate-check input cones of cardinality at most `2 ^ (2 ^ (k - r) - 1)`
[Valiant1977], [Jukna, Lemma 1.4][Jukna2012]. -/
theorem exists_cutWires_of_fanIn_le_two (hσ : ∀ op : σ.Op, σ.Arity op ≤ 2)
    (C : Circuit σ n 1) {k r : ℕ} (hk : C.depth < 2 ^ k) (hr : r ≤ k) (hk_pos : 0 < k) :
    ∃ T : Finset (Wire n C.size),
      T.card ≤ (2 * r * C.size) / k ∧
      (∀ t ∈ T, C.program.wireDepths t ≤ C.depth) ∧
      ∀ w : Wire n C.size, C.program.wireDepths w ≤ C.depth →
        (residualDep C.program T w).card ≤ 2 ^ (2 ^ (k - r) - 1) ∧
        (gateCheckDep C.program T w).card ≤ 2 ^ (2 ^ (k - r) - 1) := by
  obtain ⟨F_cut, hF_sub, hF_card, g', hg'⟩ :=
    (isGrading_activeEdges C hk).exists_sdiff hr
  let T : Finset (Wire n C.size) := F_cut.image Prod.fst
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [Nat.le_div_iff_mul_le hk_pos]
    calc T.card * k = k * T.card := mul_comm _ _
      _ ≤ k * F_cut.card := Nat.mul_le_mul_left k Finset.card_image_le
      _ ≤ r * (activeEdges C).card := hF_card
      _ ≤ r * (2 * C.size) := Nat.mul_le_mul_left r (card_activeEdges_le hσ C)
      _ = 2 * r * C.size := by ring
  · intro t ht
    obtain ⟨e, heF, het⟩ := Finset.mem_image.mp ht
    have heE : e ∈ activeEdges C := hF_sub heF
    simp only [activeEdges, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image] at heE
    obtain ⟨j, hj, a, rfl⟩ := heE
    dsimp only at het
    rw [← het]
    exact (Nat.le_of_lt (C.program.wireDepths_lines_lt j a)).trans hj
  · intro w hw
    have hlt : g' w < 2 ^ (k - r) := hg'.1 w
    have hpow : 2 ^ g' w ≤ 2 ^ (2 ^ (k - r) - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨h1, h2⟩ := card_dep_le_two_pow_grading hσ C hg' w hw
    exact ⟨h1.trans hpow, h2.trans hpow⟩

/-- **Cut-wire to depth-3 reduction:** given any cut set `T : Finset (Wire n C.size)` whose output
residual dependency and cut-wire gate-check dependencies each have cardinality at most `K`,
`C.eval I · 0` is computed by a depth-3 `OR ∘ AND ∘ OR` formula `F : AltFormula n 3` with bottom
clause width at most `K` and size at most `1 + 2 ^ T.card * (1 + (T.card + 1) * 2 ^ K)`. -/
theorem exists_depthThree_of_cutWires {I : Interpretation σ Bool}
    (C : Circuit σ n 1) (T : Finset (Wire n C.size)) {K : ℕ}
    (hout : (residualDep C.program T (C.outputs 0)).card ≤ K)
    (hT : ∀ t : T, (gateCheckDep C.program T t.val).card ≤ K) :
    ∃ F : AltFormula n 3,
      F.BottomWidthAtMost K ∧
      AltFormula.size F ≤ 1 + 2 ^ T.card * (1 + (T.card + 1) * 2 ^ K) ∧
      (∀ x : BitString n, AltFormula.eval .or F x = C.eval I x 0) := by
  let branch (y : T → Bool) : AltFormula n 2 :=
    restrictedCNF (residualDep C.program T (C.outputs 0))
      (fun x => residualEval C.program I T y x (C.outputs 0)) ++
    T.attach.toList.flatMap fun t =>
      restrictedCNF (gateCheckDep C.program T t.val)
        (fun x => gateCheck C.program I T y x t.val == y t)
  let F : AltFormula n 3 := (Finset.univ : Finset (T → Bool)).toList.map branch
  refine ⟨F, ?_, ?_, ?_⟩
  · -- Bottom width bound
    intro andBranch hand orClause hor
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hand
    rw [List.mem_append] at hor
    rcases hor with hor | hor
    · rw [length_mem_restrictedCNF _ _ hor]
      exact hout
    · rw [List.mem_flatMap] at hor
      obtain ⟨t, -, hor'⟩ := hor
      rw [length_mem_restrictedCNF _ _ hor']
      exact hT t
  · -- Size bound
    have hbranch_size (y : T → Bool) :
        AltFormula.size (branch y) ≤ 1 + (T.card + 1) * 2 ^ K := by
      have hflat : ∀ (l : List T),
          ((l.flatMap fun t =>
            restrictedCNF (gateCheckDep C.program T t.val)
              (fun x => gateCheck C.program I T y x t.val == y t)).map AltFormula.size).sum ≤
          l.length * 2 ^ K := by
        intro l
        induction l with
        | nil => simp
        | cons t ts ih =>
          rw [List.flatMap_cons, List.map_append, List.sum_append, sum_size_restrictedCNF,
            List.length_cons, Nat.add_mul, one_mul]
          have htl : (restrictedCNF (gateCheckDep C.program T t.val)
              (fun x => gateCheck C.program I T y x t.val == y t)).length ≤ 2 ^ K :=
            (length_restrictedCNF_le _ _).trans (Nat.pow_le_pow_right (by decide) (hT t))
          omega
      have hout_len : (restrictedCNF (residualDep C.program T (C.outputs 0))
          (fun x => residualEval C.program I T y x (C.outputs 0))).length ≤ 2 ^ K :=
        (length_restrictedCNF_le _ _).trans (Nat.pow_le_pow_right (by decide) hout)
      have hTlen : T.attach.toList.length = T.card := by simp
      have hfl := hflat T.attach.toList
      rw [hTlen] at hfl
      change 1 + ((branch y).map AltFormula.size).sum ≤ _
      rw [show branch y = _ from rfl, List.map_append, List.sum_append, sum_size_restrictedCNF]
      calc 1 + ((restrictedCNF _ _).length + _)
          ≤ 1 + (2 ^ K + T.card * 2 ^ K) := Nat.add_le_add_left (Nat.add_le_add hout_len hfl) 1
        _ = 1 + (T.card + 1) * 2 ^ K := by ring
    have hcard_fn : (Finset.univ : Finset (T → Bool)).toList.length = 2 ^ T.card := by
      simp [Finset.length_toList]
    change 1 + (F.map AltFormula.size).sum ≤ _
    rw [show F = (Finset.univ : Finset (T → Bool)).toList.map branch from rfl, List.map_map]
    have hsum : ((Finset.univ : Finset (T → Bool)).toList.map
        (AltFormula.size ∘ branch)).sum ≤
        (Finset.univ : Finset (T → Bool)).toList.length * (1 + (T.card + 1) * 2 ^ K) :=
      Cslib.Tactic.CircuitBound.sum_map_le_length_mul fun y _ => hbranch_size y
    rw [hcard_fn] at hsum
    exact Nat.add_le_add_left hsum 1
  · -- Evaluation equivalence
    intro x
    rw [Bool.eq_iff_iff]
    change AltFormula.eval .or F x = true ↔ C.program.trace I x (C.outputs 0) = true
    rw [trace_eq_true_iff_exists_cutAssign C.program I T x (C.outputs 0)]
    simp only [F, AltFormula.eval, List.any_map, List.any_eq_true, Finset.mem_toList,
      Finset.mem_univ, true_and, Function.comp_apply]
    refine exists_congr fun y => ?_
    change AltFormula.eval .and (branch y) x = true ↔ _
    rw [show branch y = _ from rfl, eval_and_append, Bool.and_eq_true, eval_and_flatMap,
      List.all_eq_true]
    have hout_ev : AltFormula.eval .and
        (restrictedCNF (residualDep C.program T (C.outputs 0))
          (fun z => residualEval C.program I T y z (C.outputs 0))) x =
        residualEval C.program I T y x (C.outputs 0) :=
      eval_restrictedCNF _ _ (fun z z' hz => residualEval_congr_on_dep _ _ _ _ z z' _ hz) x
    have ht_ev (t : T) : AltFormula.eval .and
        (restrictedCNF (gateCheckDep C.program T t.val)
          (fun z => gateCheck C.program I T y z t.val == y t)) x =
        (gateCheck C.program I T y x t.val == y t) :=
      eval_restrictedCNF _ _ (fun z z' hz => by
        rw [gateCheck_congr_on_dep _ _ _ _ z z' _ hz]) x
    rw [hout_ev]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun t => ?_⟩
      have ht := h2 t (Finset.mem_toList.mpr (Finset.mem_attach T t))
      rw [ht_ev t, beq_iff_eq] at ht
      exact ht
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun t _ => ?_⟩
      rw [ht_ev t, beq_iff_eq]
      exact h2 t

/-- **Valiant (1977) finite circuit-to-depth-3 reduction** over any fan-in-`≤ 2` Boolean signature
`σ` (covering both `fullSignature 2 Bool` = `B₂` and `Boolean.signature` = De Morgan)
[Valiant1977], [Jukna, Section 1.4][Jukna2012]. For any `C : Circuit σ n 1` with
`C.depth < 2 ^ k`, `r ≤ k`, and `0 < k`, setting `K := 2 ^ (2 ^ (k - r) - 1)`, there exist
`B ≤ (2 * r * C.size) / k` and a depth-3 `OR ∘ AND ∘ OR` formula `F : AltFormula n 3` computing
`C.eval I · 0` with bottom clause width at most `K` and
`F.size ≤ 1 + 2 ^ B * (1 + (B + 1) * 2 ^ K)`. -/
theorem exists_depthThree_valiant_of_fanIn_le_two
    {I : Interpretation σ Bool} (hσ : ∀ op : σ.Op, σ.Arity op ≤ 2)
    (C : Circuit σ n 1) {k r : ℕ} (hk : C.depth < 2 ^ k) (hr : r ≤ k) (hk_pos : 0 < k) :
    ∃ (B : ℕ) (F : AltFormula n 3),
      B ≤ (2 * r * C.size) / k ∧
      F.BottomWidthAtMost (2 ^ (2 ^ (k - r) - 1)) ∧
      AltFormula.size F ≤ 1 + 2 ^ B * (1 + (B + 1) * 2 ^ (2 ^ (2 ^ (k - r) - 1))) ∧
      (∀ x : BitString n, AltFormula.eval .or F x = C.eval I x 0) := by
  obtain ⟨T, hB, hT_active', hK_active⟩ := exists_cutWires_of_fanIn_le_two hσ C hk hr hk_pos
  obtain ⟨F, hFw, hFsz, hFev⟩ := exists_depthThree_of_cutWires (I := I) C T
    (hK_active (C.outputs 0) (C.outputDepths_le_depth 0)).1
    (fun t => (hK_active t.val (hT_active' t.val t.property)).2)
  exact ⟨T.card, F, hB, hFw, hFsz, hFev⟩

end ConcreteReduction

/-! ### Section 3: Asymptotic `O(n)`-size `O(log n)`-depth reduction and `B₂` transfer -/

private theorem le_two_pow_of_mul_log_le {n m q : ℕ} (hq : 4 ≤ q) (hm : max 5 (3 * q) ≤ m)
    (hlog : q * m ≤ Nat.log 2 n) (hlt : Nat.log 2 n < q * (m + 1)) :
    (2 ^ m + 2) * (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1) ≤ n := by
  have hm5 : 5 ≤ m := (le_max_left 5 (3 * q)).trans hm
  have hm3q : 3 * q ≤ m := (le_max_right 5 (3 * q)).trans hm
  have hn_pos : 1 ≤ n := by
    have : 2 ^ (q * m) ≤ n := by
      have hn0 : n ≠ 0 := by
        intro h0
        subst h0
        simp at hlog
        omega
      exact (Nat.pow_le_pow_right (by decide) hlog).trans (Nat.pow_log_le_self 2 hn0)
    exact (Nat.one_le_pow _ _ (by decide)).trans this
  have hlog2 : Nat.log 2 (n + 2) ≤ Nat.log 2 n + 2 := by
    have hle : n + 2 ≤ 4 * n := by omega
    calc Nat.log 2 (n + 2) ≤ Nat.log 2 (4 * n) := Nat.log_mono_right hle
      _ = Nat.log 2 (2 ^ 2 * n) := rfl
      _ ≤ Nat.log 2 n + 2 := by
          have : 2 ^ 2 * n < 2 ^ (Nat.log 2 n + 3) := by
            have h1 := Nat.lt_pow_succ_log_self one_lt_two n
            rw [show Nat.log 2 n + 3 = 2 + (Nat.log 2 n + 1) by omega, pow_add]
            exact Nat.mul_lt_mul_of_pos_left h1 (by decide)
          have hlt' := Nat.log_lt_of_lt_pow (by omega) this
          omega
  have hL2_le : Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1 ≤ 3 * q * m := by
    have h1 : Nat.log 2 (Nat.log 2 (n + 2) + 2) ≤ Nat.log 2 (n + 2) + 2 :=
      Nat.log_le_self 2 _
    have h2 : Nat.log 2 (n + 2) + 2 + 1 ≤ q * (m + 1) + 4 := by omega
    have h3 : q * (m + 1) + 4 ≤ 3 * q * m := by nlinarith
    omega
  have h3qm : 3 * q * m ≤ 2 ^ m :=
    (Nat.mul_le_mul_right m hm3q).trans (sq m ▸ Nat.sq_le_two_pow (by omega))
  have h2m : 2 ^ m + 2 ≤ 2 * 2 ^ m := by
    have : 2 ≤ 2 ^ m := (by decide : 2 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by decide) hm5)
    omega
  have hn_ge : 2 ^ (4 * m) ≤ n := by
    have hn0 : n ≠ 0 := by omega
    calc 2 ^ (4 * m) ≤ 2 ^ (q * m) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right m hq)
      _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) hlog
      _ ≤ n := Nat.pow_log_le_self 2 hn0
  calc (2 ^ m + 2) * (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1)
      ≤ (2 * 2 ^ m) * (2 ^ m) := Nat.mul_le_mul h2m (hL2_le.trans h3qm)
    _ = 2 ^ (2 * m + 1) := by rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
    _ ≤ 2 ^ (4 * m) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ n := hn_ge

/-- Elementary upper bound `1 + 2 ^ B * (1 + (B + 1) * 2 ^ K_w) ≤ 2 ^ (2 * B + K_w + 2)` on
Valiant depth-3 formula size. -/
theorem valiant_size_pow_bound (B K_w : ℕ) :
    1 + 2 ^ B * (1 + (B + 1) * 2 ^ K_w) ≤ 2 ^ (2 * B + K_w + 2) := by
  have hB1 : B + 1 ≤ 2 ^ B := Nat.lt_two_pow_self
  have h1 : 1 + (B + 1) * 2 ^ K_w ≤ 2 ^ (B + K_w + 1) := by
    have hpos : 1 ≤ (B + 1) * 2 ^ K_w := Nat.mul_pos (Nat.succ_pos B) (Nat.pow_pos (by decide))
    calc 1 + (B + 1) * 2 ^ K_w
        ≤ 2 * ((B + 1) * 2 ^ K_w) := by omega
      _ ≤ 2 * (2 ^ B * 2 ^ K_w) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hB1)
      _ = 2 ^ (B + K_w + 1) := by rw [← pow_add, ← pow_succ']
  have hpos2 : 1 ≤ 2 ^ B * (1 + (B + 1) * 2 ^ K_w) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.zero_lt_one.trans_le (Nat.le_add_right 1 _))
  calc 1 + 2 ^ B * (1 + (B + 1) * 2 ^ K_w)
      ≤ 2 * (2 ^ B * (1 + (B + 1) * 2 ^ K_w)) := by omega
    _ ≤ 2 * (2 ^ B * 2 ^ (B + K_w + 1)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ h1)
    _ = 2 ^ (2 * B + K_w + 2) := by rw [← pow_add, ← pow_succ']; congr 1; omega

/-- **Valiant (1977) asymptotic depth reduction for `O(n)`-size, `O(log n)`-depth circuits:**
over any fan-in-`≤ 2` Boolean signature `σ` (`B₂` or De Morgan), every language with linear-size,
logarithmic-depth circuits admits, for every `ε > 0`, a constant `K` such that for all sufficiently
large `n`, `L.slice n` is computed by a depth-3 `OR ∘ AND ∘ OR` formula `F : AltFormula n 3` with
bottom fan-in `≤ ⌊n ^ ε⌋₊` and size `≤ 2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1))`
[Valiant1977], [Jukna, Section 1.4][Jukna2012]. -/
theorem valiant_depth_reduction_linear_log
    {σ : Signature} {I : Interpretation σ Bool} (hσ : ∀ op : σ.Op, σ.Arity op ≤ 2)
    (L : Language Bool) {c_s c_d : ℕ}
    (hC : ∀ n, ∃ C : Circuit σ n 1,
      C.Computes I (single (L.slice n)) ∧ C.size ≤ c_s * (n + 1) ∧
      C.depth ≤ c_d * (Nat.log 2 (n + 1) + 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ), ∀ᶠ n : ℕ in atTop,
      ∃ F : AltFormula n 3,
        F.BottomWidthAtMost ⌊(n : ℝ) ^ ε⌋₊ ∧
        AltFormula.size F ≤ 2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1)) ∧
        (∀ x : BitString n, AltFormula.eval .or F x = L.slice n x) := by
  let c_d' : ℕ := max 1 c_d
  have hc_d : 1 ≤ c_d' := le_max_left 1 c_d
  let q : ℕ := max 4 ⌈(1 : ℝ) / ε⌉₊
  have hq4 : 4 ≤ q := le_max_left 4 _
  have hq_inv : ((q : ℝ)⁻¹) ≤ ε := by
    have hq_ge : (1 : ℝ) / ε ≤ (q : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 ⌈(1 : ℝ) / ε⌉₊)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    rw [one_div] at hq_ge
    exact (inv_le_comm₀ hq_pos hε).mpr hq_ge
  let r : ℕ := Nat.clog 2 (6 * c_d' * q) + 1
  have hr_pow : 6 * c_d' * q ≤ 2 ^ r :=
    (Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  let m₀ : ℕ := max 5 (3 * q)
  let N₀ : ℕ := max (2 ^ (q * m₀)) (2 ^ (2 ^ r))
  refine ⟨16 * r * c_s + 2, Filter.eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩⟩
  have hn_qm : 2 ^ (q * m₀) ≤ n := (le_max_left _ _).trans hn
  have hn_r : 2 ^ (2 ^ r) ≤ n := (le_max_right _ _).trans hn
  have hn4 : 4 ≤ n :=
    (by decide : 4 ≤ 2 ^ 20).trans
      ((Nat.pow_le_pow_right (by decide) (by have : 5 ≤ m₀ := le_max_left _ _; nlinarith)).trans
        hn_qm)
  have hlog_qm : q * m₀ ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hn_qm
  have hlog_r : 2 ^ r ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hn_r
  obtain ⟨C, hcomp, hsz, hdep₀⟩ := hC n
  have hdep : C.depth ≤ c_d' * (Nat.log 2 (n + 1) + 1) :=
    hdep₀.trans (Nat.mul_le_mul_right _ (le_max_right 1 c_d))
  let D : ℕ := c_d' * (Nat.log 2 (n + 1) + 1)
  let k : ℕ := Nat.log 2 (D + 1) + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hk_gt : C.depth < 2 ^ k :=
    lt_of_le_of_lt hdep ((Nat.lt_succ_self D).trans (Nat.lt_pow_succ_log_self one_lt_two (D + 1)))
  have hD_ge : 2 ^ r ≤ D + 1 := by
    have h1 : Nat.log 2 n ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (Nat.le_succ n)
    have h2 : Nat.log 2 (n + 1) + 1 ≤ D := Nat.le_mul_of_pos_left _ hc_d
    omega
  have hr_le_k : r ≤ k := by
    have h1 : r ≤ Nat.log 2 (D + 1) := Nat.le_log_of_pow_le one_lt_two hD_ge
    omega
  obtain ⟨B, F, hB_le, hF_w, hF_sz, hF_ev⟩ :=
    exists_depthThree_valiant_of_fanIn_le_two hσ C hk_gt hr_le_k hk_pos
  -- Bound `2 ^ (k - r) ≤ m := Nat.log 2 n / q`
  let m : ℕ := Nat.log 2 n / q
  have hm_ge : m₀ ≤ m := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
    simpa [mul_comm] using hlog_qm
  have hlog_n1 : Nat.log 2 (n + 1) ≤ Nat.log 2 n + 1 := by
    have h1 : n + 1 < 2 ^ (Nat.log 2 n + 2) := by
      have := Nat.lt_pow_succ_log_self one_lt_two n
      have h2 : 2 ^ (Nat.log 2 n + 1) ≥ 2 := by
        have := Nat.log_pos one_lt_two (by omega : 1 < n)
        exact (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
      rw [pow_succ]
      omega
    have := Nat.log_lt_of_lt_pow (by omega) h1
    omega
  have hlog_pos : 1 ≤ Nat.log 2 n := Nat.log_pos one_lt_two (by omega)
  have h2k_le : 2 ^ k ≤ 6 * c_d' * Nat.log 2 n := by
    have h1 : 2 ^ Nat.log 2 (D + 1) ≤ D + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero D)
    have h2 : 2 ^ k ≤ 2 * (D + 1) := by
      rw [show k = Nat.log 2 (D + 1) + 1 from rfl, pow_succ']
      exact Nat.mul_le_mul_left 2 h1
    have h3 : D + 1 ≤ 3 * c_d' * Nat.log 2 n := by
      dsimp only [D]
      nlinarith
    calc 2 ^ k ≤ 2 * (D + 1) := h2
      _ ≤ 2 * (3 * c_d' * Nat.log 2 n) := Nat.mul_le_mul_left 2 h3
      _ = 6 * c_d' * Nat.log 2 n := by ring
  have hkr_le_m : 2 ^ (k - r) ≤ m := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
    have hmul : (6 * c_d') * (2 ^ (k - r) * q) ≤ (6 * c_d') * Nat.log 2 n := by
      calc (6 * c_d') * (2 ^ (k - r) * q)
          = (6 * c_d' * q) * 2 ^ (k - r) := by ring
        _ ≤ 2 ^ r * 2 ^ (k - r) := Nat.mul_le_mul_right _ hr_pow
        _ = 2 ^ k := by rw [← pow_add, Nat.add_sub_cancel' hr_le_k]
        _ ≤ 6 * c_d' * Nat.log 2 n := h2k_le
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  let K_w : ℕ := 2 ^ (2 ^ (k - r) - 1)
  have hKw_le_2m : K_w ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  -- Bottom width `K_w ≤ ⌊n ^ ε⌋₊` via `K_w ^ q ≤ n`
  have hKw_pow_le : K_w ^ q ≤ n := by
    calc K_w ^ q ≤ (2 ^ m) ^ q := Nat.pow_le_pow_left hKw_le_2m q
      _ = 2 ^ (m * q) := (pow_mul 2 m q).symm
      _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hKw_width : K_w ≤ ⌊(n : ℝ) ^ ε⌋₊ := by
    refine Nat.le_floor ?_
    have hreal : ((K_w : ℝ) ^ (q : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hKw_pow_le
    have hroot : (K_w : ℝ) ≤ (n : ℝ) ^ ((q : ℝ)⁻¹) := by
      have hpow := Real.rpow_le_rpow (by positivity) hreal (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
      rwa [Real.pow_rpow_inv_natCast (Nat.cast_nonneg K_w) (by omega : q ≠ 0)] at hpow
    exact hroot.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
      hq_inv)
  -- Exponent size bound `2 * B + K_w + 2 ≤ (16 * r * c_s + 2) * n / L2`
  let L2 : ℕ := Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1
  have hL2_pos : 0 < L2 := Nat.succ_pos _
  have hL2_le_2k : L2 ≤ 2 * k := by
    have hlog2 : Nat.log 2 (n + 2) ≤ Nat.log 2 (n + 1) + 1 := by
      have h1 : n + 2 ≤ (n + 1) * 2 := by omega
      calc Nat.log 2 (n + 2) ≤ Nat.log 2 ((n + 1) * 2) := Nat.log_mono_right h1
        _ = Nat.log 2 (n + 1) + 1 := Nat.log_mul_base one_lt_two (Nat.succ_ne_zero n)
    have h2 : Nat.log 2 (n + 2) + 2 ≤ (D + 1) * 2 := by
      have : Nat.log 2 (n + 1) + 1 ≤ D := Nat.le_mul_of_pos_left _ hc_d
      omega
    have h3 : Nat.log 2 (Nat.log 2 (n + 2) + 2) ≤ Nat.log 2 (D + 1) + 1 := by
      calc Nat.log 2 (Nat.log 2 (n + 2) + 2)
          ≤ Nat.log 2 ((D + 1) * 2) := Nat.log_mono_right h2
        _ = Nat.log 2 (D + 1) + 1 := Nat.log_mul_base one_lt_two (Nat.succ_ne_zero D)
    dsimp only [L2, k]
    omega
  have hB_mul : B * L2 ≤ 8 * r * c_s * n := by
    have hBk : B * k ≤ 2 * r * C.size := (Nat.le_div_iff_mul_le hk_pos).mp hB_le
    calc B * L2 ≤ B * (2 * k) := Nat.mul_le_mul_left B hL2_le_2k
      _ = 2 * (B * k) := by ring
      _ ≤ 2 * (2 * r * C.size) := Nat.mul_le_mul_left 2 hBk
      _ ≤ 2 * (2 * r * (c_s * (n + 1))) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hsz)
      _ ≤ 2 * (2 * r * (c_s * (2 * n))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
      _ = 8 * r * c_s * n := by ring
  have hKw2_mul : (K_w + 2) * L2 ≤ n := by
    have hq_mul_lt : Nat.log 2 n < q * (m + 1) := by
      have hdiv := Nat.div_add_mod (Nat.log 2 n) q
      have hmod := Nat.mod_lt (Nat.log 2 n) (by omega : 0 < q)
      dsimp only [m]
      nlinarith
    have hq_mul_le : q * m ≤ Nat.log 2 n := by
      simpa [mul_comm] using Nat.div_mul_le_self (Nat.log 2 n) q
    exact (Nat.mul_le_mul_right L2 (Nat.add_le_add_right hKw_le_2m 2)).trans
      (le_two_pow_of_mul_log_le hq4 hm_ge hq_mul_le hq_mul_lt)
  have hF_sz_pow : AltFormula.size F ≤ 2 ^ (2 * B + K_w + 2) :=
    hF_sz.trans (valiant_size_pow_bound B K_w)
  have hexp_le : 2 * B + K_w + 2 ≤ (16 * r * c_s + 2) * n / L2 := by
    rw [Nat.le_div_iff_mul_le hL2_pos]
    calc (2 * B + K_w + 2) * L2
        = 2 * (B * L2) + (K_w + 2) * L2 := by ring
      _ ≤ 2 * (8 * r * c_s * n) + n := Nat.add_le_add (Nat.mul_le_mul_left 2 hB_mul) hKw2_mul
      _ = (16 * r * c_s + 1) * n := by ring
      _ ≤ (16 * r * c_s + 2) * n := Nat.mul_le_mul_right n (by omega)
  refine ⟨F, fun a ha c hc => (hF_w a ha c hc).trans hKw_width,
    hF_sz_pow.trans (Nat.pow_le_pow_right (by decide) hexp_le), fun x => ?_⟩
  rw [hF_ev x]
  exact congrFun (hcomp x) 0

private theorem not_linear_size_log_depth_of_depthThree_lb
    {σ : Signature} {I : Interpretation σ Bool} (hσ : ∀ op : σ.Op, σ.Arity op ≤ 2)
    (L : Language Bool) {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ K : ℕ, ∃ᶠ n : ℕ in atTop, ∀ F : AltFormula n 3,
      F.BottomWidthAtMost ⌊(n : ℝ) ^ ε⌋₊ →
      (∀ x : BitString n, AltFormula.eval .or F x = L.slice n x) →
      2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1)) < AltFormula.size F) :
    ¬ ∃ (c_s c_d : ℕ), ∀ n, ∃ C : Circuit σ n 1,
      C.Computes I (single (L.slice n)) ∧
      C.size ≤ c_s * (n + 1) ∧ C.depth ≤ c_d * (Nat.log 2 (n + 1) + 1) := by
  rintro ⟨c_s, c_d, hC⟩
  obtain ⟨K, hEv⟩ := valiant_depth_reduction_linear_log hσ L hC hε
  obtain ⟨n, hEx, hAll⟩ := ((hlb K).and_eventually hEv).exists
  obtain ⟨F, hFw, hFsz, hFev⟩ := hAll
  have hlt := hEx F hFw hFev
  omega

/-- **Linear-size log-depth `B₂` lower-bound transfer criterion (Valiant's program):** if for some
`ε > 0` and every constant `K`, infinitely many slices `L.slice n` cannot be computed by any
depth-3 `AltFormula n 3` with bottom fan-in `≤ ⌊n ^ ε⌋₊` and size
`≤ 2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1))`, then `L` has no `O(n)`-size,
`O(log n)`-depth (`SIZE-DEPTH(O(n), O(log n))`) circuit family over the full binary basis `B₂`
[Valiant1977]. -/
theorem not_linear_size_log_depth_b2_of_depthThree_lb (L : Language Bool)
    {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ K : ℕ, ∃ᶠ n : ℕ in atTop, ∀ F : AltFormula n 3,
      F.BottomWidthAtMost ⌊(n : ℝ) ^ ε⌋₊ →
      (∀ x : BitString n, AltFormula.eval .or F x = L.slice n x) →
      2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1)) < AltFormula.size F) :
    ¬ ∃ (c_s c_d : ℕ), ∀ n, ∃ C : Circuit (fullSignature 2 Bool) n 1,
      C.Computes fullInterpretation (single (L.slice n)) ∧
      C.size ≤ c_s * (n + 1) ∧ C.depth ≤ c_d * (Nat.log 2 (n + 1) + 1) :=
  not_linear_size_log_depth_of_depthThree_lb
    (fun op => by cases op <;> simp [fullSignature]) L hε hlb

/-- **Linear-size log-depth De Morgan lower-bound transfer criterion:** the same depth-3
lower-bound criterion rules out simultaneous `O(n)`-size, `O(log n)`-depth De Morgan circuit
families. -/
theorem not_linear_size_log_depth_deMorgan_of_depthThree_lb (L : Language Bool)
    {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ K : ℕ, ∃ᶠ n : ℕ in atTop, ∀ F : AltFormula n 3,
      F.BottomWidthAtMost ⌊(n : ℝ) ^ ε⌋₊ →
      (∀ x : BitString n, AltFormula.eval .or F x = L.slice n x) →
      2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1)) < AltFormula.size F) :
    ¬ ∃ (c_s c_d : ℕ), ∀ n, ∃ C : Circuit Boolean.signature n 1,
      C.Computes Boolean.interpretation (single (L.slice n)) ∧
      C.size ≤ c_s * (n + 1) ∧ C.depth ≤ c_d * (Nat.log 2 (n + 1) + 1) :=
  not_linear_size_log_depth_of_depthThree_lb Boolean.arity_le_two L hε hlb

end Cslib.Circuits.Boolean
