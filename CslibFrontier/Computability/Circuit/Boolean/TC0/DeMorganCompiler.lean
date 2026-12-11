/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Majority
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time `TC⁰ → De Morgan` Circuit Compiler

This module provides a deterministic polynomial-time (`ComputableInPolyTime`) code- and
circuit-level compiler from majority-extended unbounded-fan-in (`Unbounded.extSignature`,
interpreted via `Unbounded.extInterpretation majority`) circuits to standard fan-in-2 De Morgan
circuits (`Boolean.signature`).

Each `Unbounded.ExtOp` gate of fan-in `k` is expanded in closed form without recursion or
state-carrying folds:
* `.ac .not` emits 1 De Morgan negation gate;
* `.ac (.and k)` and `.ac (.or k)` emit `k + 1` chained binary gates;
* `.gate k` (`majority` of `k ≥ 1` inputs, threshold `θ = (k + 1) / 2`) emits a `k × θ` dynamic-
  programming grid of `2 + 2 * k * θ` gates (`≤ k² + k + 2`).

## Main definitions

* `Cslib.Circuits.Boolean.compileExtCodeToDM`: closed-form code-level compiler from
  `Unbounded.extSignature` codes to De Morgan (`Boolean.signature`) codes.
* `Cslib.Circuits.Boolean.compileMajorityToDeMorganCircuit`,
  `Cslib.Circuits.Boolean.compileMajorityToDeMorgan`: total arity-preserving circuit-level
  compilers wrapping `compileExtCodeToDM` on single-output `Unbounded.extSignature` circuits.

## Main results

* `Cslib.Circuits.Boolean.computableInPolyTime_compileExtCodeToDM`: `compileExtCodeToDM` is
  computable in polynomial time (`encProd encUnary (Circuit.encCode Unbounded.encExtOp) → encCode`).
* `Cslib.Circuits.Boolean.compileMajorityToDeMorganCircuit_spec`,
  `Cslib.Circuits.Boolean.compileMajorityToDeMorgan_spec`: circuit-level preservation of arity,
  code, size bound (`≤ c.size * (K ^ 2 + K + 2)` under `c.FanInAtMost K`), pointwise evaluation,
  and `satCount`.
* `Cslib.Circuits.Boolean.computableInPolyTime_compileMajorityToDeMorgan`:
  `compileMajorityToDeMorgan` is computable in polynomial time
  (`Unbounded.encExtCircuit 1 → Boolean.encCircuit 1`).
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Cslib Cslib.BitString Cslib.Circuits
open Turing Turing.MultiTapeTM

/-! ### 1. Per-gate De Morgan expansions and closed-form wire mapping -/

/-- Number of De Morgan gates emitted for one `Unbounded.ExtOp` gate (always `≥ 1`). -/
private def extGateDMSize (g : Unbounded.ExtOp × List ℕ) : ℕ :=
  let tag := g.1.toNat
  if tag = 0 then 1
  else if tag % 3 = 1 then g.2.length + 1
  else if tag % 3 = 2 then g.2.length + 1
  else if g.2.length = 0 then 1
  else 2 + 2 * g.2.length * ((g.2.length + 1) / 2)

private theorem extGateDMSize_pos (g : Unbounded.ExtOp × List ℕ) : 1 ≤ extGateDMSize g := by
  unfold extGateDMSize
  dsimp only
  split_ifs <;> omega

private theorem extGateDMSize_le (g : Unbounded.ExtOp × List ℕ) :
    extGateDMSize g ≤ g.2.length ^ 2 + g.2.length + 2 := by
  unfold extGateDMSize
  dsimp only
  split_ifs
  · omega
  · have : 0 ≤ g.2.length ^ 2 := Nat.zero_le _
    omega
  · have : 0 ≤ g.2.length ^ 2 := Nat.zero_le _
    omega
  · omega
  · have hθ : 2 * ((g.2.length + 1) / 2) ≤ g.2.length + 1 := by omega
    have hmul : 2 * g.2.length * ((g.2.length + 1) / 2) ≤ g.2.length * (g.2.length + 1) := by
      calc 2 * g.2.length * ((g.2.length + 1) / 2)
          = g.2.length * (2 * ((g.2.length + 1) / 2)) := by ring
        _ ≤ g.2.length * (g.2.length + 1) := Nat.mul_le_mul_left _ hθ
    nlinarith only [hmul]

/-- Emit `k + 1` chained De Morgan gates computing the conjunction (`isAnd = true`) or disjunction
(`isAnd = false`) of wires `ws` starting at wire `base` (final output at `base + ws.length`). -/
private def dmBinChain (isAnd : Bool) (base : ℕ) (ws : List ℕ) : List (Boolean.Op × List ℕ) :=
  (.const isAnd, []) ::
    (List.range ws.length).map fun i => (if isAnd then .and else .or, [base + i, ws.getD i 0])

/-- Previous-row wire carrying `count(ws.take i) ≥ j` for cell `(i, j)` of `dmMajGrid`. -/
private def dmMajGridPrevJ (base θ i j : ℕ) : ℕ :=
  if j = 0 then base
  else if i = 0 then base + 1
  else base + 2 + 2 * ((i - 1) * θ + (j - 1)) + 1

/-- Previous-row wire carrying `count(ws.take i) ≥ j + 1` for cell `(i, j)` of `dmMajGrid`. -/
private def dmMajGridPrevJ1 (base θ i j : ℕ) : ℕ :=
  if i = 0 then base + 1
  else base + 2 + 2 * ((i - 1) * θ + j) + 1

/-- Two-gate DP cell `(i, j)` of `dmMajGrid`: `AND(ws[i], prevJ)` followed by `OR(prevJ1, curAnd)`.
-/
private def dmMajGridCell (base θ : ℕ) (ws : List ℕ) (i j : ℕ) : List (Boolean.Op × List ℕ) :=
  [(.and, [ws.getD i 0, dmMajGridPrevJ base θ i j]),
   (.or, [dmMajGridPrevJ1 base θ i j, base + 2 + 2 * (i * θ + j)])]

/-- One row `i` (all `θ` columns) of the DP majority grid. -/
private def dmMajGridRow (base θ : ℕ) (ws : List ℕ) (i : ℕ) : List (Boolean.Op × List ℕ) :=
  (List.range θ).flatMap (dmMajGridCell base θ ws i)

/-- Closed-form DP De Morgan grid computing `majority` on `ws` (`ws.length ≥ 1`), emitting
`2 + 2 * k * θ` gates starting at `base` with final output at `base + 1 + 2 * k * θ`. -/
private def dmMajGrid (base : ℕ) (ws : List ℕ) : List (Boolean.Op × List ℕ) :=
  (.const true, []) :: (.const false, []) ::
    (List.range ws.length).flatMap (dmMajGridRow base ((ws.length + 1) / 2) ws)

/-- Emit the De Morgan block for one `Unbounded.ExtOp` gate starting at wire `base`, using mapped
input wires `ws`. Its length is always `extGateDMSize g` and its result sits at its last wire. -/
private def compileOneExtGate (base : ℕ) (wmap : List ℕ) (g : Unbounded.ExtOp × List ℕ) :
    List (Boolean.Op × List ℕ) :=
  let ws := g.2.map fun w => wmap.getD w 0
  let tag := g.1.toNat
  if tag = 0 then
    [(.not, [ws.headD 0])]
  else if tag % 3 = 1 then
    dmBinChain true base ws
  else if tag % 3 = 2 then
    dmBinChain false base ws
  else if ws.length = 0 then
    [(.const true, [])]
  else
    dmMajGrid base ws

/-- Closed-form wire-index table mapping every `Unbounded.extSignature` wire to its De Morgan
wire index. -/
private def extWireMap (m : ℕ) (gs : List (Unbounded.ExtOp × List ℕ)) : List ℕ :=
  let sizes := gs.map extGateDMSize
  List.range m ++ (List.range gs.length).map fun t => m + (sizes.take (t + 1)).sum - 1

/-- Closed-form polynomial-time compiler translating an `Unbounded.extSignature` (`majority`)
circuit code on `m` inputs into an equivalent De Morgan (`Boolean.signature`) circuit code. -/
def compileExtCodeToDM (m : ℕ) (code : List (Unbounded.ExtOp × List ℕ) × List ℕ) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  let gs := code.1
  let sizes := gs.map extGateDMSize
  let wmap := extWireMap m gs
  let dm := (List.range gs.length).flatMap fun t =>
    compileOneExtGate (m + (sizes.take t).sum) wmap (gs.getD t (.ac .not, []))
  (dm, code.2.map fun w => wmap.getD w 0)

/-! ### 2. Binary chain well-formedness and evaluation -/

private theorem isCodeFrom_dmBinChain (isAnd : Bool) {m k : ℕ} (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < m + k) :
    Program.IsCodeFrom Boolean.signature m k (dmBinChain isAnd (m + k) ws) := by
  rw [dmBinChain, Program.isCodeFrom_cons]
  refine ⟨⟨rfl, fun _ h => by simp at h⟩, ?_⟩
  suffices ∀ (t : ℕ), t ≤ ws.length →
      Program.IsCodeFrom Boolean.signature m (k + 1)
        ((List.range t).map fun i => (if isAnd then .and else .or, [m + k + i, ws.getD i 0])) from
    this ws.length le_rfl
  intro t ht
  induction t with
  | zero => exact Program.isCodeFrom_nil _
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, Program.isCodeFrom_append]
    refine ⟨ih (by omega), ?_⟩
    simp only [List.length_map, List.length_range]
    rw [Program.isCodeFrom_cons]
    refine ⟨⟨by cases isAnd <;> rfl, fun w hw => ?_⟩, Program.isCodeFrom_nil _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · omega
    · have ht' : t < ws.length := by omega
      rw [List.getD_eq_getElem ws 0 ht']
      have := hws ws[t] (List.getElem_mem ht')
      omega

private theorem evalCode_dmBinChain (isAnd : Bool) {vals : List Bool} (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < vals.length) :
    (evalCode Boolean.interpretation false vals (dmBinChain isAnd vals.length ws)).getD
        (vals.length + ws.length) false =
      if isAnd then ws.all fun w => vals.getD w false
      else ws.any fun w => vals.getD w false := by
  rw [dmBinChain]
  change (evalCode Boolean.interpretation false (vals ++ [isAnd])
      ((List.range ws.length).map fun i =>
        (if isAnd then .and else .or, [vals.length + i, ws.getD i 0]))).getD
        (vals.length + ws.length) false = _
  suffices ∀ (t : ℕ), t ≤ ws.length →
      (evalCode Boolean.interpretation false (vals ++ [isAnd])
        ((List.range t).map fun i =>
          (if isAnd then .and else .or, [vals.length + i, ws.getD i 0]))).getD
          (vals.length + t) false =
        if isAnd then (ws.take t).all fun w => vals.getD w false
        else (ws.take t).any fun w => vals.getD w false by
    simpa only [List.take_length] using this ws.length le_rfl
  intro t ht
  induction t with
  | zero =>
    simp only [List.range_zero, List.map_nil, evalCode, List.foldl_nil, add_zero, List.take_zero,
      List.all_nil, List.any_nil]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
    cases isAnd <;> simp
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, evalCode_append]
    set cur := evalCode Boolean.interpretation false (vals ++ [isAnd])
      ((List.range t).map fun i =>
        (if isAnd then .and else .or, [vals.length + i, ws.getD i 0]))
    have hcur_len : cur.length = vals.length + t + 1 := by
      simp only [cur, length_evalCode, List.length_append, List.length_singleton, List.length_map,
        List.length_range]
      omega
    have hstep :
        evalCode Boolean.interpretation false cur
          [(if isAnd then .and else .or, [vals.length + t, ws.getD t 0])] =
        cur ++ [if isAnd then cur.getD (vals.length + t) false && cur.getD (ws.getD t 0) false
          else cur.getD (vals.length + t) false || cur.getD (ws.getD t 0) false] := by
      cases isAnd <;> simp [evalCode, evalCodeStep, Boolean.interpretation]
    rw [hstep, List.getD_eq_getElem _ _ (by simp [hcur_len]; omega),
      List.getElem_append_right (by omega)]
    simp only [hcur_len, show vals.length + (t + 1) - (vals.length + t + 1) = 0 by omega,
      List.getElem_singleton]
    have hprev := ih (by omega)
    have ht_lt : t < ws.length := by omega
    have hwt : ws.getD t 0 < vals.length := by
      rw [List.getD_eq_getElem ws 0 ht_lt]
      exact hws ws[t] (List.getElem_mem ht_lt)
    have hcur_wt : cur.getD (ws.getD t 0) false = vals.getD (ws.getD t 0) false := by
      dsimp only [cur]
      have hwt' : ws.getD t 0 < (vals ++ [isAnd]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [getD_evalCode_of_lt _ _ _ _ hwt', List.getD_eq_getElem _ _ hwt',
        List.getD_eq_getElem _ _ hwt, List.getElem_append_left hwt]
    cases isAnd
    · simp only [Bool.false_eq_true, ↓reduceIte] at hprev ⊢
      rw [hprev, hcur_wt, List.take_succ_eq_append_getElem ht_lt, List.any_append, List.any_cons,
        List.any_nil, Bool.or_false, List.getD_eq_getElem ws 0 ht_lt]
    · simp only [↓reduceIte] at hprev ⊢
      rw [hprev, hcur_wt, List.take_succ_eq_append_getElem ht_lt, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, List.getD_eq_getElem ws 0 ht_lt]

/-! ### 3. DP majority grid well-formedness and evaluation -/

private theorem dmMajGrid_cellIdx_lt {i r θ j : ℕ} (hi : i < r) (hj : j < θ) :
    2 * (i * θ + j) + 1 < 2 * r * θ := by
  have hmul : i * θ + j < r * θ := by
    calc i * θ + j < i * θ + θ := by omega
      _ = (i + 1) * θ := by ring
      _ ≤ r * θ := Nat.mul_le_mul_right θ hi
  have := Nat.mul_le_mul_left 2 hmul
  linarith

private theorem dmMajGridRow_prefix_length (base θ : ℕ) (ws : List ℕ) (i t : ℕ) :
    ((List.range t).flatMap (dmMajGridCell base θ ws i)).length = 2 * t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton]
    simp [dmMajGridCell]
    omega

private theorem dmMajGrid_rows_length (base θ : ℕ) (ws : List ℕ) (r : ℕ) :
    ((List.range r).flatMap (dmMajGridRow base θ ws)).length = 2 * r * θ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
      dmMajGridRow, dmMajGridRow_prefix_length]
    ring

private theorem length_dmMajGrid (base : ℕ) (ws : List ℕ) :
    (dmMajGrid base ws).length = 2 + 2 * ws.length * ((ws.length + 1) / 2) := by
  simp only [dmMajGrid, List.length_cons, dmMajGrid_rows_length]
  omega

private theorem dmMajGridPrevJ_lt {base θ r j : ℕ} (hj : j < θ) :
    dmMajGridPrevJ base θ r j < base + 2 + 2 * r * θ := by
  unfold dmMajGridPrevJ
  split_ifs with hj0 hr0
  · omega
  · omega
  · have := dmMajGrid_cellIdx_lt (i := r - 1) (r := r) (θ := θ) (j := j - 1) (by omega) (by omega)
    omega

private theorem dmMajGridPrevJ1_lt {base θ r j : ℕ} (hj : j < θ) :
    dmMajGridPrevJ1 base θ r j < base + 2 + 2 * r * θ := by
  unfold dmMajGridPrevJ1
  split_ifs with hr0
  · omega
  · have := dmMajGrid_cellIdx_lt (i := r - 1) (r := r) (θ := θ) (j := j) (by omega) hj
    omega

private theorem isCodeFrom_dmMajGridCell {m k θ r t : ℕ} {ws : List ℕ}
    (hws : ∀ w ∈ ws, w < m + k) (hr : r < ws.length) (ht : t < θ) :
    Program.IsCodeFrom Boolean.signature m (k + 2 + 2 * r * θ + 2 * t)
      (dmMajGridCell (m + k) θ ws r t) := by
  rw [dmMajGridCell, Program.isCodeFrom_cons]
  refine ⟨⟨rfl, fun u hu => ?_⟩,
    (Program.isCodeFrom_cons _ _ _).2 ⟨⟨rfl, fun u hu => ?_⟩, Program.isCodeFrom_nil _⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · rw [List.getD_eq_getElem ws 0 hr]
      have := hws ws[r] (List.getElem_mem hr)
      omega
    · have := dmMajGridPrevJ_lt (base := m + k) (r := r) ht
      omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · have := dmMajGridPrevJ1_lt (base := m + k) (r := r) ht
      omega
    · have hring : 2 * (r * θ + t) = 2 * r * θ + 2 * t := by ring
      omega

private theorem isCodeFrom_dmMajGrid {m k : ℕ} (ws : List ℕ) (hws : ∀ w ∈ ws, w < m + k) :
    Program.IsCodeFrom Boolean.signature m k (dmMajGrid (m + k) ws) := by
  set θ := (ws.length + 1) / 2
  rw [dmMajGrid, Program.isCodeFrom_cons]
  refine ⟨⟨rfl, fun _ h => by simp at h⟩,
    (Program.isCodeFrom_cons _ _ _).2 ⟨⟨rfl, fun _ h => by simp at h⟩, ?_⟩⟩
  suffices ∀ (r : ℕ), r ≤ ws.length →
      Program.IsCodeFrom Boolean.signature m (k + 2)
        ((List.range r).flatMap (dmMajGridRow (m + k) θ ws)) from this ws.length le_rfl
  intro r hr
  induction r with
  | zero => exact Program.isCodeFrom_nil _
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Program.isCodeFrom_append]
    refine ⟨ih (by omega), ?_⟩
    rw [dmMajGrid_rows_length, dmMajGridRow]
    suffices ∀ (t : ℕ), t ≤ θ →
        Program.IsCodeFrom Boolean.signature m (k + 2 + 2 * r * θ)
          ((List.range t).flatMap (dmMajGridCell (m + k) θ ws r)) from this θ le_rfl
    intro t ht
    induction t with
    | zero => exact Program.isCodeFrom_nil _
    | succ t iht =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Program.isCodeFrom_append]
      refine ⟨iht (by omega), ?_⟩
      rw [dmMajGridRow_prefix_length]
      exact isCodeFrom_dmMajGridCell hws (by omega) (by omega)

private theorem evalCode_dmMajGridCell_step {base θ r t : ℕ} {ws : List ℕ} {cur : List Bool}
    (hcur_len : cur.length = base + 2 + 2 * (r * θ + t)) (ht : t < θ) :
    evalCode Boolean.interpretation false cur (dmMajGridCell base θ ws r t) =
      (cur ++ [cur.getD (ws.getD r 0) false && cur.getD (dmMajGridPrevJ base θ r t) false]) ++
        [cur.getD (dmMajGridPrevJ1 base θ r t) false ||
          (cur.getD (ws.getD r 0) false && cur.getD (dmMajGridPrevJ base θ r t) false)] := by
  set w := ws.getD r 0
  set pJ := dmMajGridPrevJ base θ r t
  set pJ1 := dmMajGridPrevJ1 base θ r t
  set andVal := cur.getD w false && cur.getD pJ false
  have hlt1 : pJ1 < cur.length := by
    have := dmMajGridPrevJ1_lt (base := base) (r := r) ht
    have hring : 2 * (r * θ + t) = 2 * r * θ + 2 * t := by ring
    omega
  have h1 : (cur ++ [andVal]).getD pJ1 false = cur.getD pJ1 false := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hlt1,
      List.getElem_append_left hlt1]
  have h2 : (cur ++ [andVal]).getD (base + 2 + 2 * (r * θ + t)) false = andVal := by
    rw [List.getD_eq_getElem _ _ (by simp [hcur_len]), List.getElem_append_right (by omega)]
    simp [hcur_len]
  have hst1 : evalCodeStep Boolean.interpretation false (cur, (Boolean.Op.and, [w, pJ])) =
      cur ++ [andVal] := by
    simp [evalCodeStep, Boolean.interpretation, andVal]
  have hst2 : evalCodeStep Boolean.interpretation false
      (cur ++ [andVal], (Boolean.Op.or, [pJ1, base + 2 + 2 * (r * θ + t)])) =
      (cur ++ [andVal]) ++ [cur.getD pJ1 false || andVal] := by
    have hraw : evalCodeStep Boolean.interpretation false
        (cur ++ [andVal], (Boolean.Op.or, [pJ1, base + 2 + 2 * (r * θ + t)])) =
        (cur ++ [andVal]) ++ [(cur ++ [andVal]).getD pJ1 false ||
          (cur ++ [andVal]).getD (base + 2 + 2 * (r * θ + t)) false] := by
      simp [evalCodeStep, Boolean.interpretation]
    rw [hraw, h1, h2]
  change evalCodeStep Boolean.interpretation false
    (evalCodeStep Boolean.interpretation false (cur, (Boolean.Op.and, [w, pJ])),
      (Boolean.Op.or, [pJ1, base + 2 + 2 * (r * θ + t)])) = _
  rw [hst1, hst2]

private theorem evalCode_dmMajGridRow {vals : List Bool} {ws : List ℕ} {θ r : ℕ}
    (hws : ∀ w ∈ ws, w < vals.length) (hr : r < ws.length)
    (hprev_len : (evalCode Boolean.interpretation false (vals ++ [true, false])
      ((List.range r).flatMap (dmMajGridRow vals.length θ ws))).length =
      vals.length + 2 + 2 * r * θ)
    (hprev_val : ∀ i < r, ∀ j < θ,
      (evalCode Boolean.interpretation false (vals ++ [true, false])
        ((List.range r).flatMap (dmMajGridRow vals.length θ ws))).getD
          (vals.length + 2 + 2 * (i * θ + j) + 1) false =
        decide (j + 1 ≤ (ws.take (i + 1)).countP fun w => vals.getD w false)) :
    let prev := evalCode Boolean.interpretation false (vals ++ [true, false])
      ((List.range r).flatMap (dmMajGridRow vals.length θ ws))
    ∀ t ≤ θ,
      let cur := evalCode Boolean.interpretation false prev
        ((List.range t).flatMap (dmMajGridCell vals.length θ ws r))
      cur.length = vals.length + 2 + 2 * (r * θ + t) ∧
      ∀ j < t, cur.getD (vals.length + 2 + 2 * (r * θ + j) + 1) false =
        decide (j + 1 ≤ (ws.take (r + 1)).countP fun w => vals.getD w false) := by
  intro prev t ht
  induction t with
  | zero =>
    refine ⟨?_, fun _ hj => by omega⟩
    simp only [List.range_zero, List.flatMap_nil, evalCode, List.foldl_nil]
    rw [show prev.length = vals.length + 2 + 2 * r * θ from hprev_len]
    ring
  | succ t iht =>
    obtain ⟨hcur_len, hcur_val⟩ := iht (by omega)
    set cur := evalCode Boolean.interpretation false prev
      ((List.range t).flatMap (dmMajGridCell vals.length θ ws r))
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalCode_append]
    have hstep := evalCode_dmMajGridCell_step (ws := ws) (cur := cur) hcur_len (by omega)
    have hnew_len : (evalCode Boolean.interpretation false cur
        (dmMajGridCell vals.length θ ws r t)).length = vals.length + 2 + 2 * (r * θ + (t + 1)) := by
      rw [hstep]
      simp [hcur_len]
      ring
    refine ⟨hnew_len, fun j hj => ?_⟩
    by_cases hjt : j < t
    · rw [getD_evalCode_of_lt _ _ _ _ (by rw [hcur_len]; omega)]
      exact hcur_val j hjt
    · obtain rfl : j = t := by omega
      rw [hstep, List.getD_eq_getElem _ _ (by simp [hcur_len]),
        List.getElem_append_right (by simp [hcur_len])]
      simp only [List.length_append, hcur_len, List.length_singleton, Nat.sub_self,
        List.getElem_singleton]
      have hw_lt : ws.getD r 0 < vals.length := by
        rw [List.getD_eq_getElem ws 0 hr]
        exact hws ws[r] (List.getElem_mem hr)
      have hcur_init : ∀ u < vals.length + 2,
          cur.getD u false = (vals ++ [true, false]).getD u false := by
        intro u hu
        have hu_prev : u < prev.length := by
          rw [show prev.length = vals.length + 2 + 2 * r * θ from hprev_len]
          omega
        have hu_cur : u < (vals ++ [true, false]).length := by simp; omega
        dsimp only [cur, prev]
        rw [getD_evalCode_of_lt _ _ _ _ hu_prev, getD_evalCode_of_lt _ _ _ _ hu_cur]
      have hcur_w : cur.getD (ws.getD r 0) false = vals.getD (ws.getD r 0) false := by
        have hw_lt2 : ws.getD r 0 < (vals ++ [true, false]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        rw [hcur_init _ (by omega), List.getD_eq_getElem _ _ hw_lt2,
          List.getD_eq_getElem _ _ hw_lt, List.getElem_append_left hw_lt]
      have hcur_base : cur.getD vals.length false = true := by
        rw [hcur_init _ (by omega), List.getD_eq_getElem _ _ (by simp),
          List.getElem_append_right le_rfl]
        simp
      have hcur_base1 : cur.getD (vals.length + 1) false = false := by
        rw [hcur_init _ (by omega), List.getD_eq_getElem _ _ (by simp),
          List.getElem_append_right (by omega)]
        simp
      have hval_prevJ : cur.getD (dmMajGridPrevJ vals.length θ r j) false =
          decide (j ≤ (ws.take r).countP fun u => vals.getD u false) := by
        unfold dmMajGridPrevJ
        split_ifs with hj0 hr0
        · subst hj0
          rw [hcur_base]
          simp
        · subst hr0
          rw [hcur_base1]
          simp [hj0]
        · have hlt := dmMajGrid_cellIdx_lt (i := r - 1) (r := r) (θ := θ) (j := j - 1)
            (by omega) (by omega)
          rw [getD_evalCode_of_lt _ _ _ _ (by rw [hprev_len]; omega),
            hprev_val (r - 1) (by omega) (j - 1) (by omega),
            show j - 1 + 1 = j by omega, show r - 1 + 1 = r by omega]
      have hval_prevJ1 : cur.getD (dmMajGridPrevJ1 vals.length θ r j) false =
          decide (j + 1 ≤ (ws.take r).countP fun u => vals.getD u false) := by
        unfold dmMajGridPrevJ1
        split_ifs with hr0
        · subst hr0
          rw [hcur_base1]
          simp
        · have hlt := dmMajGrid_cellIdx_lt (i := r - 1) (r := r) (θ := θ) (j := j)
            (by omega) (by omega)
          rw [getD_evalCode_of_lt _ _ _ _ (by rw [hprev_len]; omega),
            hprev_val (r - 1) (by omega) j (by omega), show r - 1 + 1 = r by omega]
      rw [hcur_w, hval_prevJ, hval_prevJ1, List.take_succ_eq_append_getElem hr,
        List.countP_append, List.countP_cons, List.countP_nil,
        ← List.getD_eq_getElem ws 0 hr, Bool.eq_iff_iff]
      cases vals.getD (ws.getD r 0) false
      · simp
      · simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, ↓reduceIte]
        omega

private theorem evalCode_dmMajGrid {vals : List Bool} (ws : List ℕ) (hws_pos : 1 ≤ ws.length)
    (hws : ∀ w ∈ ws, w < vals.length) :
    let θ := (ws.length + 1) / 2
    (evalCode Boolean.interpretation false vals (dmMajGrid vals.length ws)).getD
        (vals.length + 1 + 2 * ws.length * θ) false =
      decide (θ ≤ ws.countP fun w => vals.getD w false) := by
  intro θ
  have hθ1 : 1 ≤ θ := by dsimp only [θ]; omega
  have hdm_eq : evalCode Boolean.interpretation false vals (dmMajGrid vals.length ws) =
      evalCode Boolean.interpretation false (vals ++ [true, false])
        ((List.range ws.length).flatMap (dmMajGridRow vals.length θ ws)) := by
    simp only [dmMajGrid, evalCode, List.foldl_cons, evalCodeStep, Boolean.interpretation,
      List.append_assoc, List.cons_append, List.nil_append]
    rfl
  have hinv : ∀ (r : ℕ), r ≤ ws.length →
      let tr := evalCode Boolean.interpretation false (vals ++ [true, false])
        ((List.range r).flatMap (dmMajGridRow vals.length θ ws))
      tr.length = vals.length + 2 + 2 * r * θ ∧
      ∀ i < r, ∀ j < θ,
        tr.getD (vals.length + 2 + 2 * (i * θ + j) + 1) false =
          decide (j + 1 ≤ (ws.take (i + 1)).countP fun w => vals.getD w false) := by
    intro r hr
    induction r with
    | zero => refine ⟨by simp [evalCode], fun _ hi => by omega⟩
    | succ r ih =>
      obtain ⟨hprev_len, hprev_val⟩ := ih (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalCode_append,
        dmMajGridRow]
      obtain ⟨hfin_len, hfin_val⟩ :=
        evalCode_dmMajGridRow hws (by omega) hprev_len hprev_val θ le_rfl
      refine ⟨by rw [hfin_len]; ring, fun i hi j hj => ?_⟩
      by_cases hir : i < r
      · have hlt := dmMajGrid_cellIdx_lt hir hj
        rw [getD_evalCode_of_lt _ _ _ _ (by rw [hprev_len]; omega)]
        exact hprev_val i hir j hj
      · obtain rfl : i = r := by omega
        exact hfin_val j hj
  rw [hdm_eq]
  obtain ⟨_, hval⟩ := hinv ws.length le_rfl
  have hidx : vals.length + 1 + 2 * ws.length * θ =
      vals.length + 2 + 2 * ((ws.length - 1) * θ + (θ - 1)) + 1 := by
    have h1 : (ws.length - 1) * θ + (θ - 1) + 1 = ws.length * θ := by
      have h2 : (ws.length - 1) + 1 = ws.length := by omega
      calc (ws.length - 1) * θ + (θ - 1) + 1 = (ws.length - 1) * θ + θ := by omega
        _ = ((ws.length - 1) + 1) * θ := by ring
        _ = ws.length * θ := by rw [h2]
    have h2 : 2 * ((ws.length - 1) * θ + (θ - 1)) + 2 = 2 * ws.length * θ := by
      calc _ = 2 * ((ws.length - 1) * θ + (θ - 1) + 1) := by ring
        _ = 2 * (ws.length * θ) := by rw [h1]
        _ = _ := by ring
    omega
  rw [hidx, hval (ws.length - 1) (by omega) (θ - 1) (by omega),
    show θ - 1 + 1 = θ by omega, show ws.length - 1 + 1 = ws.length by omega, List.take_length]

/-! ### 4. Wire-map and per-gate compiler invariants -/

private theorem length_compileOneExtGate (base : ℕ) (wmap : List ℕ)
    (g : Unbounded.ExtOp × List ℕ) :
    (compileOneExtGate base wmap g).length = extGateDMSize g := by
  unfold compileOneExtGate extGateDMSize
  simp only [List.length_map]
  split_ifs <;> simp [dmBinChain, length_dmMajGrid]

private theorem extWireMap_sum_succ {gs : List (Unbounded.ExtOp × List ℕ)} {t : ℕ}
    (ht : t < gs.length) :
    ((gs.map extGateDMSize).take (t + 1)).sum =
      ((gs.map extGateDMSize).take t).sum + extGateDMSize gs[t] := by
  have ht' : t < (gs.map extGateDMSize).length := by simp [ht]
  rw [List.take_succ_eq_append_getElem ht', List.sum_append, List.sum_singleton]
  simp

private theorem getD_extWireMap_input (m : ℕ) (gs : List (Unbounded.ExtOp × List ℕ))
    {i : ℕ} (hi : i < m) : (extWireMap m gs).getD i 0 = i := by
  dsimp only [extWireMap]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp [hi]),
    List.getElem_range]

private theorem getD_extWireMap_gate (m : ℕ) (gs : List (Unbounded.ExtOp × List ℕ))
    {t : ℕ} (ht : t < gs.length) :
    (extWireMap m gs).getD (m + t) 0 = m + ((gs.map extGateDMSize).take (t + 1)).sum - 1 := by
  dsimp only [extWireMap]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp)]
  simp only [List.length_range, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range]

private theorem getD_extWireMap_lt_pref (m : ℕ) (gs : List (Unbounded.ExtOp × List ℕ))
    {r idx : ℕ} (hr : r ≤ gs.length) (hidx : idx < m + r) :
    (extWireMap m gs).getD idx 0 < m + ((gs.map extGateDMSize).take r).sum := by
  by_cases him : idx < m
  · rw [getD_extWireMap_input m gs him]
    omega
  · set t := idx - m
    have ht_g : t < gs.length := by omega
    rw [show idx = m + t by omega, getD_extWireMap_gate m gs ht_g]
    have hmono : ((gs.map extGateDMSize).take (t + 1)).sum ≤
        ((gs.map extGateDMSize).take r).sum := by
      have h1 : (gs.map extGateDMSize).take (t + 1) =
          ((gs.map extGateDMSize).take r).take (t + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [h1]
      have h3 := congrArg List.sum (List.take_append_drop (t + 1) ((gs.map extGateDMSize).take r))
      rw [List.sum_append] at h3
      omega
    have hpos : 1 ≤ ((gs.map extGateDMSize).take (t + 1)).sum := by
      rw [extWireMap_sum_succ ht_g]
      have := extGateDMSize_pos gs[t]
      omega
    omega

private theorem isCodeFrom_compileOneExtGate {m k : ℕ} {wmap : List ℕ}
    {g : Unbounded.ExtOp × List ℕ} (hg_ar : g.2.length = Unbounded.extSignature.Arity g.1)
    (hws_lt : ∀ u ∈ g.2.map fun w => wmap.getD w 0, u < m + k) :
    Program.IsCodeFrom Boolean.signature m k (compileOneExtGate (m + k) wmap g) := by
  set ws := g.2.map fun w => wmap.getD w 0
  unfold compileOneExtGate
  change Program.IsCodeFrom Boolean.signature m k
    (if g.1.toNat = 0 then [(.not, [ws.headD 0])]
     else if g.1.toNat % 3 = 1 then dmBinChain true (m + k) ws
     else if g.1.toNat % 3 = 2 then dmBinChain false (m + k) ws
     else if ws.length = 0 then [(.const true, [])]
     else dmMajGrid (m + k) ws)
  split_ifs with h0 h1 h2 h3
  · refine (Program.isCodeFrom_cons _ _ _).2 ⟨⟨rfl, fun u hu => ?_⟩, Program.isCodeFrom_nil _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    subst hu
    have h1' : ws.length = 1 := by
      have hnot : g.1 = .ac .not := by
        rcases hgop : g.1 with (_ | k | k) | k
        · rfl
        · simp [hgop, Unbounded.ExtOp.toNat] at h0
        · simp [hgop, Unbounded.ExtOp.toNat] at h0
        · simp [hgop, Unbounded.ExtOp.toNat] at h0
      simp only [ws, List.length_map, hg_ar, hnot]
    rcases hws_nil : ws with _ | ⟨u0, _⟩
    · simp [hws_nil] at h1'
    · exact hws_lt u0 (by rw [hws_nil]; simp)
  · exact isCodeFrom_dmBinChain true ws hws_lt
  · exact isCodeFrom_dmBinChain false ws hws_lt
  · exact (Program.isCodeFrom_cons _ _ _).2 ⟨⟨rfl, fun _ h => by simp at h⟩,
      Program.isCodeFrom_nil _⟩
  · exact isCodeFrom_dmMajGrid ws hws_lt

private theorem evalCode_compileOneExtGate_gate {vals extVals : List Bool} {wmap : List ℕ}
    {gws : List ℕ} {k : ℕ}
    (hg_ar : gws.length = Unbounded.extSignature.Arity (.gate k))
    (hws_lt : ∀ u ∈ gws.map fun w => wmap.getD w 0, u < vals.length)
    (hws_val : ∀ i < gws.length,
      vals.getD ((gws.map fun w => wmap.getD w 0).getD i 0) false =
        extVals.getD (gws.getD i 0) false) :
    (evalCode Boolean.interpretation false vals
        (compileOneExtGate vals.length wmap (.gate k, gws))).getD
        (vals.length + extGateDMSize (.gate k, gws) - 1) false =
      Unbounded.extInterpretation majority (.gate k)
        (fun a => gws[a.val]?.elim false fun w => extVals.getD w false) := by
  set ws := gws.map fun w => wmap.getD w 0
  have htag0 : (Unbounded.ExtOp.gate k).toNat ≠ 0 := by simp [Unbounded.ExtOp.toNat]
  have hmod1 : (Unbounded.ExtOp.gate k).toNat % 3 ≠ 1 := by simp [Unbounded.ExtOp.toNat]
  have hmod2 : (Unbounded.ExtOp.gate k).toNat % 3 ≠ 2 := by simp [Unbounded.ExtOp.toNat]
  have hws_len : ws.length = gws.length := List.length_map _
  have hk_eq : gws.length = k := hg_ar
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hsz1 : extGateDMSize (.gate 0, gws) = 1 := by
      unfold extGateDMSize
      rw [ite_eq_right htag0, ite_eq_right hmod1, ite_eq_right hmod2, ite_eq_left hk_eq]
    have hblk1 : compileOneExtGate vals.length wmap (.gate 0, gws) = [(.const true, [])] := by
      unfold compileOneExtGate
      rw [ite_eq_right htag0, ite_eq_right hmod1, ite_eq_right hmod2,
        ite_eq_left (hws_len.trans hk_eq)]
    rw [hsz1, hblk1, Nat.add_sub_cancel]
    change (vals ++ [true]).getD vals.length false = _
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
    simp [Unbounded.extInterpretation_gate, majority, threshold_apply]
  · have hlen_ne : gws.length ≠ 0 := by omega
    have hws_ne : ws.length ≠ 0 := by omega
    have hsz1 : extGateDMSize (.gate k, gws) = 2 + 2 * gws.length * ((gws.length + 1) / 2) := by
      unfold extGateDMSize
      rw [ite_eq_right htag0, ite_eq_right hmod1, ite_eq_right hmod2, ite_eq_right hlen_ne]
    have hblk1 : compileOneExtGate vals.length wmap (.gate k, gws) = dmMajGrid vals.length ws := by
      unfold compileOneExtGate
      rw [ite_eq_right htag0, ite_eq_right hmod1, ite_eq_right hmod2, ite_eq_right hws_ne]
    rw [hsz1, hblk1,
      show vals.length + (2 + 2 * gws.length * ((gws.length + 1) / 2)) - 1 =
        vals.length + 1 + 2 * ws.length * ((ws.length + 1) / 2) by rw [hws_len]; omega,
      evalCode_dmMajGrid ws (by omega) hws_lt]
    simp only [Unbounded.extInterpretation_gate, majority, threshold_apply, hws_len, hk_eq]
    have hcnt_eq : (ws.countP fun u => vals.getD u false) =
        BitString.weight (fun a : Fin k => gws[a.val]?.elim false fun w =>
          extVals.getD w false) := by
      have hl : ws = (List.finRange k).map fun a : Fin k =>
          ws[a.val]'(by rw [hws_len, hk_eq]; exact a.isLt) :=
        List.ext_getElem (by simp [hws_len, hk_eq]) fun _ _ _ => by simp
      conv_lhs => rw [hl]
      rw [List.countP_map, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _), BitString.weight]
      apply congrArg Finset.card
      ext a
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Function.comp_apply, mem_filter, mem_univ]
      have ha : a.val < gws.length := by rw [hk_eq]; exact a.isLt
      rw [List.getElem?_eq_getElem ha, Option.elim_some, ← List.getD_eq_getElem gws 0 ha,
        ← hws_val a.val ha, List.getD_eq_getElem ws 0 (by rw [hws_len]; exact ha)]
    rw [hcnt_eq]

private theorem evalCode_compileOneExtGate {vals extVals : List Bool} {wmap : List ℕ}
    {g : Unbounded.ExtOp × List ℕ} (hg_ar : g.2.length = Unbounded.extSignature.Arity g.1)
    (hws_lt : ∀ u ∈ g.2.map fun w => wmap.getD w 0, u < vals.length)
    (hws_val : ∀ i < g.2.length,
      vals.getD ((g.2.map fun w => wmap.getD w 0).getD i 0) false =
        extVals.getD (g.2.getD i 0) false) :
    (evalCode Boolean.interpretation false vals (compileOneExtGate vals.length wmap g)).getD
        (vals.length + extGateDMSize g - 1) false =
      Unbounded.extInterpretation majority g.1
        (fun a => g.2[a.val]?.elim false fun w => extVals.getD w false) := by
  rcases g with ⟨op, gws⟩
  set ws := gws.map fun w => wmap.getD w 0
  have hws_len : ws.length = gws.length := List.length_map _
  rcases op with (_ | k | k) | k
  · have hsz1 : extGateDMSize (.ac .not, gws) = 1 := by simp [extGateDMSize, Unbounded.ExtOp.toNat]
    have hblk1 : compileOneExtGate vals.length wmap (.ac .not, gws) = [(.not, [ws.headD 0])] := by
      simp [compileOneExtGate, Unbounded.ExtOp.toNat, ws]
    rw [hsz1, hblk1, Nat.add_sub_cancel]
    change (vals ++ [!vals.getD (ws.headD 0) false]).getD vals.length false = _
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_singleton, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_not, Fin.val_zero]
    have hg1 : gws.length = 1 := hg_ar
    have h0 := hws_val 0 (by rw [hg1]; exact Nat.zero_lt_one)
    rcases hgw : gws with _ | ⟨w0, rest⟩
    · simp [hgw] at hg1
    · simp only [hgw, ws, List.map_cons, List.headD_cons, List.getD_cons_zero,
        List.getElem?_cons_zero, Option.elim_some] at h0 ⊢
      rw [h0]
  · have htag0 : (Unbounded.ExtOp.ac (.and k)).toNat ≠ 0 := by simp [Unbounded.ExtOp.toNat]
    have hmod1 : (Unbounded.ExtOp.ac (.and k)).toNat % 3 = 1 := by simp [Unbounded.ExtOp.toNat]
    have hsz1 : extGateDMSize (.ac (.and k), gws) = gws.length + 1 := by
      unfold extGateDMSize
      rw [ite_eq_right htag0, ite_eq_left hmod1]
    have hblk1 : compileOneExtGate vals.length wmap (.ac (.and k), gws) =
        dmBinChain true vals.length ws := by
      unfold compileOneExtGate
      rw [ite_eq_right htag0, ite_eq_left hmod1]
    rw [hsz1, hblk1, show vals.length + (gws.length + 1) - 1 = vals.length + ws.length by omega,
      evalCode_dmBinChain true ws hws_lt]
    simp only [↓reduceIte, Unbounded.extInterpretation_ac, Unbounded.interpretation_and]
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h a
      have ha : a.val < gws.length := by
        rw [hg_ar]
        exact a.isLt
      have hwa : a.val < ws.length := by
        rw [hws_len]
        exact ha
      rw [List.getElem?_eq_getElem ha, Option.elim_some, ← List.getD_eq_getElem gws 0 ha,
        ← hws_val a.val ha, List.getD_eq_getElem ws 0 hwa]
      exact h ws[a.val] (List.getElem_mem _)
    · intro h u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      have hi' : i < gws.length := by rwa [← hws_len]
      rw [← List.getD_eq_getElem ws 0 hi, hws_val i hi', List.getD_eq_getElem gws 0 hi']
      have hik : i < k := by
        rw [hg_ar] at hi'
        exact hi'
      have ha := h ⟨i, hik⟩
      simpa only [List.getElem?_eq_getElem hi', Option.elim_some] using ha
  · have htag0 : (Unbounded.ExtOp.ac (.or k)).toNat ≠ 0 := by simp [Unbounded.ExtOp.toNat]
    have hmod1 : (Unbounded.ExtOp.ac (.or k)).toNat % 3 ≠ 1 := by simp [Unbounded.ExtOp.toNat]
    have hmod2 : (Unbounded.ExtOp.ac (.or k)).toNat % 3 = 2 := by simp [Unbounded.ExtOp.toNat]
    have hsz1 : extGateDMSize (.ac (.or k), gws) = gws.length + 1 := by
      unfold extGateDMSize
      rw [ite_eq_right htag0, ite_eq_right hmod1, ite_eq_left hmod2]
    have hblk1 : compileOneExtGate vals.length wmap (.ac (.or k), gws) =
        dmBinChain false vals.length ws := by
      unfold compileOneExtGate
      rw [ite_eq_right htag0, ite_eq_right hmod1, ite_eq_left hmod2]
    rw [hsz1, hblk1, show vals.length + (gws.length + 1) - 1 = vals.length + ws.length by omega,
      evalCode_dmBinChain false ws hws_lt]
    simp only [Bool.false_eq_true, ↓reduceIte, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_or]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨u, hu, htrue⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      have hi' : i < gws.length := by rwa [← hws_len]
      rw [← List.getD_eq_getElem ws 0 hi, hws_val i hi', List.getD_eq_getElem gws 0 hi'] at htrue
      have hik : i < k := by
        rw [hg_ar] at hi'
        exact hi'
      exact ⟨⟨i, hik⟩, by simpa only [List.getElem?_eq_getElem hi', Option.elim_some] using htrue⟩
    · rintro ⟨a, ha⟩
      have ha' : a.val < gws.length := by
        rw [hg_ar]
        exact a.isLt
      have hwa : a.val < ws.length := by
        rw [hws_len]
        exact ha'
      simp only [List.getElem?_eq_getElem ha', Option.elim_some] at ha
      refine ⟨ws[a.val]'hwa, List.getElem_mem _, ?_⟩
      rw [← List.getD_eq_getElem ws 0 hwa, hws_val a.val ha', List.getD_eq_getElem gws 0 ha']
      exact ha
  · exact evalCode_compileOneExtGate_gate hg_ar hws_lt hws_val

private theorem compileExtCodeToDM_prefix_spec {m : ℕ} {gs : List (Unbounded.ExtOp × List ℕ)}
    (hisCode : Program.IsCodeFrom Unbounded.extSignature m 0 gs) :
    let sizes := gs.map extGateDMSize
    let wmap := extWireMap m gs
    let blk := fun t => compileOneExtGate (m + (sizes.take t).sum) wmap (gs.getD t (.ac .not, []))
    ∀ r ≤ gs.length,
      ((List.range r).flatMap blk).length = (sizes.take r).sum ∧
      Program.IsCodeFrom Boolean.signature m 0 ((List.range r).flatMap blk) ∧
      ∀ (x : BitString m) (idx : ℕ), idx < m + r →
        (evalCode Boolean.interpretation false (List.ofFn x) ((List.range r).flatMap blk)).getD
            (wmap.getD idx 0) false =
          (evalCode (Unbounded.extInterpretation majority) false (List.ofFn x) (gs.take r)).getD
            idx false := by
  intro sizes wmap blk r hr
  induction r with
  | zero =>
    refine ⟨by simp, Program.isCodeFrom_nil _, fun x idx hidx => ?_⟩
    simp only [List.range_zero, List.flatMap_nil, List.take_zero, add_zero] at hidx ⊢
    rw [getD_extWireMap_input m gs hidx]
    rfl
  | succ r ih =>
    obtain ⟨hlen_r, hwf_r, hagr_r⟩ := ih (by omega)
    have hr_lt : r < gs.length := by omega
    obtain ⟨hg_ar, hg_lt⟩ := hisCode.getElem r hr_lt
    set g := gs[r]
    set base := m + (sizes.take r).sum
    have hflat : (List.range (r + 1)).flatMap blk = (List.range r).flatMap blk ++ blk r := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hblk_eq : blk r = compileOneExtGate base wmap g := by
      simp only [blk, base, g, List.getD_eq_getElem gs _ hr_lt]
    have hws_lt : ∀ u ∈ g.2.map fun w => wmap.getD w 0, u < base := by
      intro u hu
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
      exact getD_extWireMap_lt_pref m gs (by omega) (hg_lt w hw)
    have hlen_succ : ((List.range (r + 1)).flatMap blk).length = (sizes.take (r + 1)).sum := by
      rw [hflat, List.length_append, hlen_r, hblk_eq, length_compileOneExtGate,
        extWireMap_sum_succ hr_lt]
    have hwf_succ :
        Program.IsCodeFrom Boolean.signature m 0 ((List.range (r + 1)).flatMap blk) := by
      rw [hflat, Program.isCodeFrom_append]
      refine ⟨hwf_r, ?_⟩
      rw [zero_add, hlen_r, hblk_eq]
      exact isCodeFrom_compileOneExtGate hg_ar hws_lt
    refine ⟨hlen_succ, hwf_succ, fun x idx hidx => ?_⟩
    rw [hflat, List.take_succ_eq_append_getElem hr_lt, evalCode_append, evalCode_append]
    set vals := evalCode Boolean.interpretation false (List.ofFn x) ((List.range r).flatMap blk)
    set extVals := evalCode (Unbounded.extInterpretation majority) false (List.ofFn x) (gs.take r)
    have hvals_len : vals.length = base := by
      rw [length_evalCode, List.length_ofFn, hlen_r]
    have hext_len : extVals.length = m + r := by
      rw [length_evalCode, List.length_ofFn, List.length_take, Nat.min_eq_left (by omega)]
    by_cases hlt : idx < m + r
    · have hw_lt : wmap.getD idx 0 < vals.length := by
        rw [hvals_len]
        exact getD_extWireMap_lt_pref m gs (by omega) hlt
      have hidx_lt : idx < extVals.length := by omega
      rw [getD_evalCode_of_lt _ _ _ _ hw_lt, hagr_r x idx hlt,
        getD_evalCode_of_lt _ _ _ _ hidx_lt]
    · obtain rfl : idx = m + r := by omega
      rw [getD_extWireMap_gate m gs hr_lt, extWireMap_sum_succ hr_lt, hblk_eq]
      have hext_last : (evalCode (Unbounded.extInterpretation majority) false extVals [g]).getD
          (m + r) false =
          Unbounded.extInterpretation majority g.1 fun a =>
            g.2[a.val]?.elim false fun w => extVals.getD w false := by
        set v := Unbounded.extInterpretation majority g.1 fun a =>
          g.2[a.val]?.elim false fun w => extVals.getD w false
        change (extVals ++ [v]).getD (m + r) false = v
        rw [List.getD_eq_getElem _ _ (by simp [hext_len]), List.getElem_append_right (by omega)]
        simp [hext_len]
      rw [hext_last, show m + ((sizes.take r).sum + extGateDMSize g) - 1 =
          vals.length + extGateDMSize g - 1 by rw [hvals_len]; dsimp only [base]; omega,
        ← hvals_len]
      refine evalCode_compileOneExtGate hg_ar (by simpa only [hvals_len] using hws_lt)
        fun i hi => ?_
      have hi' : i < (g.2.map fun w => wmap.getD w 0).length := by simp [hi]
      rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem g.2 0 hi, List.getElem_map]
      exact hagr_r x g.2[i] (hg_lt g.2[i] (List.getElem_mem hi))

private theorem compileExtCodeToDM_spec {m K : ℕ} (c : Circuit Unbounded.extSignature m 1)
    (hfan : c.FanInAtMost K) :
    ∃ c' : Circuit Boolean.signature m 1,
      c'.code = compileExtCodeToDM m c.code ∧
      c'.size ≤ c.size * (K ^ 2 + K + 2) ∧
      ∀ x : BitString m, c'.eval Boolean.interpretation x 0 =
        c.eval (Unbounded.extInterpretation majority) x 0 := by
  have hwf : Program.IsCodeFrom Unbounded.extSignature m 0 c.code.1 ∧ c.code.2.length = 1 ∧
      ∀ i ∈ c.code.2, i < m + c.code.1.length :=
    Circuit.isSome_ofCode_iff.mp (by simp only [Circuit.ofCode_code, Option.isSome_some])
  rcases hwf with ⟨hisCode, hout_len, hout_lt⟩
  set gs := c.code.1
  set sizes := gs.map extGateDMSize
  obtain ⟨hlen_dm, hwf_dm, hagr_dm⟩ := compileExtCodeToDM_prefix_spec hisCode gs.length le_rfl
  have htake_sizes : sizes.take gs.length = sizes := List.take_of_length_le (by simp [sizes])
  have hlen_dm' : (compileExtCodeToDM m c.code).1.length = sizes.sum :=
    hlen_dm.trans (by rw [htake_sizes])
  have hsum_le : sizes.sum ≤ c.size * (K ^ 2 + K + 2) := by
    calc sizes.sum ≤ (gs.map fun _ => K ^ 2 + K + 2).sum := by
          refine List.sum_le_sum fun g hg => ?_
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
          have hj' : j < c.size := by rw [← Circuit.length_code_fst c]; exact hj
          have har := (hisCode.getElem j hj).1
          have hpr := Program.fanInAtMost_iff.1 hfan ⟨j, hj'⟩
          have heq : gs[j] = (c.program.lines ⟨j, hj'⟩).code := by
            change c.program.code[j]'(by rw [Program.length_code]; exact hj') = _
            simp only [Program.code_eq_ofFn_lines, List.getElem_ofFn]
          have h1 := extGateDMSize_le gs[j]
          have h2 : gs[j].2.length ≤ K := by rw [har, heq]; exact hpr
          have h3 := Nat.pow_le_pow_left h2 2
          omega
      _ = gs.length * (K ^ 2 + K + 2) := by
          simp only [List.map_const', List.sum_replicate, smul_eq_mul]
      _ = c.size * (K ^ 2 + K + 2) := by rw [Circuit.length_code_fst c]
  have hisSome :
      (Circuit.ofCode (σ := Boolean.signature) m 1 (compileExtCodeToDM m c.code)).isSome := by
    rw [Circuit.isSome_ofCode_iff]
    refine ⟨hwf_dm, by simp [compileExtCodeToDM, hout_len], fun i hi => ?_⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hi
    rw [hlen_dm', ← htake_sizes]
    exact getD_extWireMap_lt_pref m gs le_rfl (hout_lt w hw)
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hisSome
  have hc'_code : c'.code = compileExtCodeToDM m c.code := Circuit.code_of_ofCode_eq_some hc'
  refine ⟨c', hc'_code, by rw [← Circuit.length_code_fst c', hc'_code, hlen_dm']; exact hsum_le,
    fun x => ?_⟩
  rw [Circuit.eval_eq_getD c' Boolean.interpretation false x 0,
    Circuit.eval_eq_getD c (Unbounded.extInterpretation majority) false x 0,
    show (c'.outputs 0).toNat = c'.code.2.getD 0 0 by simp [Circuit.code],
    show (c.outputs 0).toNat = c.code.2.getD 0 0 by simp [Circuit.code], hc'_code]
  have h0 : 0 < c.code.2.length := by omega
  have hout_eq : (compileExtCodeToDM m c.code).2.getD 0 0 =
      (extWireMap m gs).getD (c.code.2.getD 0 0) 0 := by
    dsimp only [compileExtCodeToDM]
    rw [List.getD_eq_getElem _ _ (by simp [h0]), List.getD_eq_getElem _ _ h0, List.getElem_map]
  rw [hout_eq]
  have hlt0 : c.code.2.getD 0 0 < m + gs.length := by
    rw [List.getD_eq_getElem _ _ h0]
    exact hout_lt c.code.2[0] (List.getElem_mem h0)
  simpa only [compileExtCodeToDM, List.take_length] using hagr_dm x (c.code.2.getD 0 0) hlt0

/-! ### 5. Polynomial-time computability and circuit-level wrapper -/

private theorem computableInPolyTime_extGateDMSize :
    ComputableInPolyTime extGateDMSize (Circuit.encGate Unbounded.encExtOp) encUnary := by
  have _ := Unbounded.computableInPolyTime_extOp_toNat
  have _ := ComputableInPolyTime.unary_mod
  have _ := ComputableInPolyTime.unary_div_const 2
  polytime [extGateDMSize]

private theorem computableInPolyTime_listSumUnary :
    ComputableInPolyTime (fun l : List ℕ => l.sum) (encList encUnary) encUnary := by
  have _ := ComputableInPolyTime.encoding_length (encList encUnary)
  have htoNat : ComputableInPolyTime (fun l : List ℕ => l) (encList encUnary) (encList encNat) :=
    ComputableInPolyTime.unary_to_binary.map.of_enc_eq fun l =>
      congrArg (encList encNat) (by simp only [List.map_id'])
  refine ComputableInPolyTime.binary_to_unary_bounded (ComputableInPolyTime.binary_sum.comp htoNat)
    (by polytime : ComputableInPolyTime (fun l : List ℕ => (encList encUnary l).length)
      (encList encUnary) encUnary) fun l => by
    rw [length_encList]
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.sum_cons, List.map_cons] at ih ⊢
      enc_len at ih ⊢

private theorem computableInPolyTime_extWireMap :
    ComputableInPolyTime (fun p : ℕ × List (Unbounded.ExtOp × List ℕ) => extWireMap p.1 p.2)
      (encProd encUnary (encList (Circuit.encGate Unbounded.encExtOp))) (encList encNat) := by
  let P := ℕ × List (Unbounded.ExtOp × List ℕ)
  let encP := encProd encUnary (encList (Circuit.encGate Unbounded.encExtOp))
  have _ := computableInPolyTime_extGateDMSize
  have _ := computableInPolyTime_listSumUnary
  have _ : ComputableInPolyTime (fun p : P => p.2.map extGateDMSize) encP (encList encUnary) := by
    polytime
  have hpref : ComputableInPolyTime
      (fun q : P × ℕ => ((q.1.2.map extGateDMSize).take (q.2 + 1)).sum)
      (encProd encP encUnary) encUnary := by
    have htake : ComputableInPolyTime
        (fun q : P × ℕ => (q.1.2.map extGateDMSize).take (q.2 + 1))
        (encProd encP encUnary) (encList encUnary) :=
      ComputableInPolyTime.listTakeWithInput (by polytime) (by polytime)
    polytime
  have hgateW : ComputableInPolyTime
      (fun q : P × ℕ => q.1.1 + ((q.1.2.map extGateDMSize).take (q.2 + 1)).sum - 1)
      (encProd encP encUnary) encNat := by
    have hU : ComputableInPolyTime
        (fun q : P × ℕ => q.1.1 + ((q.1.2.map extGateDMSize).take (q.2 + 1)).sum - 1)
        (encProd encP encUnary) encUnary := by
      polytime
    exact ComputableInPolyTime.unary_to_binary.comp hU
  have hrangeM : ComputableInPolyTime (fun p : P => List.range p.1) encP (encList encNat) :=
    (ComputableInPolyTime.unary_to_binary.map.comp
      (by polytime : ComputableInPolyTime (fun p : P => List.range p.1) encP
        (encList encUnary))).of_enc_eq fun p =>
      congrArg (encList encNat) (by simp only [Function.comp_apply, List.map_id'])
  have hgates : ComputableInPolyTime
      (fun p : P => (List.range p.2.length).map fun t =>
        p.1 + ((p.2.map extGateDMSize).take (t + 1)).sum - 1)
      encP (encList encNat) :=
    ComputableInPolyTime.mapWithInput (by polytime) hgateW
  polytime [extWireMap]

private theorem computableInPolyTime_dmBinChain (isAnd : Bool) :
    ComputableInPolyTime (fun p : ℕ × List ℕ => dmBinChain isAnd p.1 p.2)
      (encProd encUnary (encList encNat)) (encList Boolean.encGate) := by
  let encS := encProd (encProd encUnary (encList encNat)) encUnary
  have _ : ComputableInPolyTime (fun s : (ℕ × List ℕ) × ℕ => s.1.1) encS encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have _ : ComputableInPolyTime (fun s : (ℕ × List ℕ) × ℕ => s.2) encS encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have _ : ComputableInPolyTime (fun s : (ℕ × List ℕ) × ℕ => s.1.2.getD s.2 0) encS encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (by polytime) (by polytime)
  have hmap : ComputableInPolyTime
      (fun p : ℕ × List ℕ => (List.range p.2.length).map fun i =>
        (if isAnd then Boolean.Op.and else Boolean.Op.or, [p.1 + i, p.2.getD i 0]))
      (encProd encUnary (encList encNat)) (encList Boolean.encGate) :=
    ComputableInPolyTime.mapWithInput (by polytime) (by polytime)
  polytime [dmBinChain]

private theorem computableInPolyTime_dmMajGridCell :
    ComputableInPolyTime
      (fun s : ((ℕ × List ℕ) × ℕ) × ℕ =>
        dmMajGridCell s.1.1.1 ((s.1.1.2.length + 1) / 2) s.1.1.2 s.1.2 s.2)
      (encProd (encProd (encProd encUnary (encList encNat)) encUnary) encUnary)
      (encList Boolean.encGate) := by
  let S := ((ℕ × List ℕ) × ℕ) × ℕ
  let encS := encProd (encProd (encProd encUnary (encList encNat)) encUnary) encUnary
  have _ := ComputableInPolyTime.unary_div_const 2
  have hbaseB : ComputableInPolyTime (fun s : S => s.1.1.1) encS encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hθB : ComputableInPolyTime (fun s : S => (s.1.1.2.length + 1) / 2) encS encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hiB : ComputableInPolyTime (fun s : S => s.1.2) encS encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hjB : ComputableInPolyTime (fun s : S => s.2) encS encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have him1B : ComputableInPolyTime (fun s : S => s.1.2 - 1) encS encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hjm1B : ComputableInPolyTime (fun s : S => s.2 - 1) encS encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hw : ComputableInPolyTime (fun s : S => s.1.1.2.getD s.1.2 0) encS encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (by polytime) hiB
  have _ : ComputableInPolyTime (fun s : S => decide (s.1.2 = 0)) encS encBool := by polytime
  have _ : ComputableInPolyTime (fun s : S => decide (s.2 = 0)) encS encBool := by polytime
  polytime [dmMajGridCell, dmMajGridPrevJ, dmMajGridPrevJ1]

private theorem computableInPolyTime_dmMajGrid :
    ComputableInPolyTime (fun p : ℕ × List ℕ => dmMajGrid p.1 p.2)
      (encProd encUnary (encList encNat)) (encList Boolean.encGate) := by
  have _ := ComputableInPolyTime.unary_div_const 2
  have _ := computableInPolyTime_dmMajGridCell
  have hrow : ComputableInPolyTime
      (fun s : (ℕ × List ℕ) × ℕ => dmMajGridRow s.1.1 ((s.1.2.length + 1) / 2) s.1.2 s.2)
      (encProd (encProd encUnary (encList encNat)) encUnary) (encList Boolean.encGate) := by
    unfold dmMajGridRow
    exact ComputableInPolyTime.flatMapWithInput (by polytime) computableInPolyTime_dmMajGridCell
  have hrows : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        (List.range p.2.length).flatMap (dmMajGridRow p.1 ((p.2.length + 1) / 2) p.2))
      (encProd encUnary (encList encNat)) (encList Boolean.encGate) :=
    ComputableInPolyTime.flatMapWithInput (by polytime) hrow
  polytime [dmMajGrid]

private theorem computableInPolyTime_compileOneExtGate :
    ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (Unbounded.ExtOp × List ℕ) =>
        compileOneExtGate q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encList encNat)) (Circuit.encGate Unbounded.encExtOp))
      (encList Boolean.encGate) := by
  let C1 := (ℕ × List ℕ) × (Unbounded.ExtOp × List ℕ)
  let encC1 := encProd (encProd encUnary (encList encNat)) (Circuit.encGate Unbounded.encExtOp)
  have _ := Unbounded.computableInPolyTime_extOp_toNat
  have _ := ComputableInPolyTime.unary_mod
  have _ := computableInPolyTime_dmBinChain true
  have _ := computableInPolyTime_dmBinChain false
  have _ := computableInPolyTime_dmMajGrid
  have hws : ComputableInPolyTime
      (fun q : C1 => q.2.2.map fun w => q.1.2.getD w 0) encC1 (encList encNat) :=
    ComputableInPolyTime.mapWithInput (by polytime)
      (ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (by polytime) (by polytime))
  have _ : ComputableInPolyTime
      (fun q : C1 => (q.2.2.map fun w => q.1.2.getD w 0).headD 0) encC1 encNat :=
    (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hws
  polytime [compileOneExtGate]

/-- `compileExtCodeToDM` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_compileExtCodeToDM :
    ComputableInPolyTime
      (fun p : ℕ × (List (Unbounded.ExtOp × List ℕ) × List ℕ) => compileExtCodeToDM p.1 p.2)
      (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) Boolean.encCode := by
  let P := ℕ × (List (Unbounded.ExtOp × List ℕ) × List ℕ)
  let encP := encProd encUnary (Circuit.encCode Unbounded.encExtOp)
  have _ := computableInPolyTime_extGateDMSize
  have _ := computableInPolyTime_listSumUnary
  have _ := computableInPolyTime_extWireMap
  have _ := computableInPolyTime_compileOneExtGate
  have htake : ComputableInPolyTime
      (fun q : P × ℕ => (q.1.2.1.map extGateDMSize).take q.2)
      (encProd encP encUnary) (encList encUnary) :=
    ComputableInPolyTime.listTakeWithInput (by polytime) (by polytime)
  have hgate : ComputableInPolyTime
      (fun q : P × ℕ => q.1.2.1.getD q.2 (.ac .not, []))
      (encProd encP encUnary) (Circuit.encGate Unbounded.encExtOp) :=
    ComputableInPolyTime.listGetD_binary (encA := Circuit.encGate Unbounded.encExtOp)
      (.ac .not, []) (by polytime) (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  have hdm : ComputableInPolyTime
      (fun p : P => (List.range p.2.1.length).flatMap fun t =>
        compileOneExtGate (p.1 + ((p.2.1.map extGateDMSize).take t).sum)
          (extWireMap p.1 p.2.1) (p.2.1.getD t (.ac .not, [])))
      encP (encList Boolean.encGate) :=
    ComputableInPolyTime.flatMapWithInput (by polytime) (by polytime)
  have hout : ComputableInPolyTime
      (fun p : P => p.2.2.map fun w => (extWireMap p.1 p.2.1).getD w 0) encP (encList encNat) :=
    ComputableInPolyTime.mapWithInput (by polytime)
      (ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (by polytime) (by polytime))
  polytime [compileExtCodeToDM]

/-- Total arity-preserving compiler sending an `m`-input `Unbounded.extSignature` circuit to an
equivalent `m`-input fan-in-2 De Morgan circuit (matching `compileExtCodeToDM`). -/
noncomputable def compileMajorityToDeMorganCircuit {m : ℕ}
    (c : Circuit Unbounded.extSignature m 1) : Circuit Boolean.signature m 1 :=
  (Circuit.ofCode (σ := Boolean.signature) m 1 (compileExtCodeToDM m c.code)).getD
    (Circuit.oneGate (σ := Boolean.signature) (.const false) Fin.elim0)

/-- Total polynomial-time compiler sending every single-output `Unbounded.extSignature` circuit to
an equivalent fan-in-2 De Morgan circuit (matching `compileExtCodeToDM`). -/
noncomputable def compileMajorityToDeMorgan
    (c : Σ n, Circuit Unbounded.extSignature n 1) : Σ n, Circuit Boolean.signature n 1 :=
  ⟨c.1, compileMajorityToDeMorganCircuit c.2⟩

/-- `compileMajorityToDeMorgan` packages `compileMajorityToDeMorganCircuit` at the same arity. -/
theorem compileMajorityToDeMorgan_eq {m : ℕ} (c : Circuit Unbounded.extSignature m 1) :
    compileMajorityToDeMorgan ⟨m, c⟩ = ⟨m, compileMajorityToDeMorganCircuit c⟩ := by rfl

/-- Specification of `compileMajorityToDeMorganCircuit`: matches `compileExtCodeToDM`, bounds gate
size by `c.size * (K ^ 2 + K + 2)` under `c.FanInAtMost K`, and preserves pointwise evaluation and
`satCount`. -/
theorem compileMajorityToDeMorganCircuit_spec {m K : ℕ} (c : Circuit Unbounded.extSignature m 1)
    (hfan : c.FanInAtMost K) :
    let c' := compileMajorityToDeMorganCircuit c
    c'.code = compileExtCodeToDM m c.code ∧
    c'.size ≤ c.size * (K ^ 2 + K + 2) ∧
    (∀ x : BitString m, c'.eval Boolean.interpretation x 0 =
      c.eval (Unbounded.extInterpretation majority) x 0) ∧
    c'.satCount Boolean.interpretation = c.satCount (Unbounded.extInterpretation majority) := by
  obtain ⟨c0, hc0_code, hc0_sz, hc0_eval⟩ := compileExtCodeToDM_spec c hfan
  have hof :
      Circuit.ofCode (σ := Boolean.signature) m 1 (compileExtCodeToDM m c.code) = some c0 := by
    rw [← hc0_code, Circuit.ofCode_code]
  have heq : compileMajorityToDeMorganCircuit c = c0 := by
    simp only [compileMajorityToDeMorganCircuit, hof, Option.getD_some]
  have hsat : c0.satCount Boolean.interpretation =
      c.satCount (Unbounded.extInterpretation majority) := by
    simp only [Circuit.satCount]
    refine congrArg Finset.card ?_
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc0_eval]
  refine ⟨by rw [heq]; exact hc0_code, by rw [heq]; exact hc0_sz,
    by rw [heq]; exact hc0_eval, ?_⟩
  rw [heq]
  exact hsat

/-- Specification of `compileMajorityToDeMorgan`: preserves input arity, matches
`compileExtCodeToDM`, bounds gate size by `c.size * (K ^ 2 + K + 2)` under `c.FanInAtMost K`, and
preserves `satCount`. -/
theorem compileMajorityToDeMorgan_spec {m K : ℕ} (c : Circuit Unbounded.extSignature m 1)
    (hfan : c.FanInAtMost K) :
    let c' := compileMajorityToDeMorgan ⟨m, c⟩
    c'.1 = m ∧
    c'.2.code = compileExtCodeToDM m c.code ∧
    c'.2.size ≤ c.size * (K ^ 2 + K + 2) ∧
    c'.2.satCount Boolean.interpretation = c.satCount (Unbounded.extInterpretation majority) := by
  obtain ⟨hcode, hsz, _, hsat⟩ := compileMajorityToDeMorganCircuit_spec c hfan
  exact ⟨rfl, hcode, hsz, hsat⟩

/-- `compileMajorityToDeMorgan` is computable in deterministic polynomial time
(`Unbounded.encExtCircuit 1 → Boolean.encCircuit 1`). -/
theorem computableInPolyTime_compileMajorityToDeMorgan :
    ComputableInPolyTime compileMajorityToDeMorgan
      (Unbounded.encExtCircuit 1) (Boolean.encCircuit 1) := by
  have hparts : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => (c.1, c.2.code))
      (Unbounded.encExtCircuit 1) (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) :=
    Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature) Unbounded.encExtOp 1
  have _ : ComputableInPolyTime (fun c : Σ n, Circuit Unbounded.extSignature n 1 => c.1)
      (Unbounded.encExtCircuit 1) encUnary := hparts.fst'
  have _ : ComputableInPolyTime (fun c : Σ n, Circuit Unbounded.extSignature n 1 => c.2.code)
      (Unbounded.encExtCircuit 1) (Circuit.encCode Unbounded.encExtOp) := hparts.snd'
  have _ := computableInPolyTime_compileExtCodeToDM
  exact (by polytime : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => (c.1, compileExtCodeToDM c.1 c.2.code))
      (Unbounded.encExtCircuit 1) (encProd encUnary Boolean.encCode)).of_enc_eq fun c => by
    obtain ⟨hc_code, _, _, _⟩ :=
      compileMajorityToDeMorganCircuit_spec c.2 c.2.fanInAtMost_totalFanIn
    rw [compileMajorityToDeMorgan_eq c.2, Boolean.encCircuit_apply, hc_code]

end Cslib.Circuits.Boolean
