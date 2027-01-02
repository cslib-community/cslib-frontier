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

import CslibFrontier.Computability.Circuit.Boolean.Tableau.Decoder.Fields
import CslibFrontier.Computability.Circuit.Encoding.ArgumentBounds
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Topology
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.Fin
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
* `.ac (.and k)` and `.ac (.or k)` emit a constant followed by `k` binary gates;
* `.gate 0` emits the constant `true`, since the threshold is zero;
* `.gate k` for `k ≥ 1` tests whether at least `θ = ⌈k / 2⌉` inputs are true. Two constants
  and two gates per cell of a `k × θ` table cost `2 + 2 * k * θ ≤ k² + k + 2` gates.

The last wire of each block represents the original gate. In any assignment consistent with
the compiled gates, these wires satisfy the original gate equations. The input values then
determine the entire original trace, even when one result feeds several later gates.

## Main definitions

* `Cslib.Circuits.Boolean.compileMajorityToDeMorganCircuit`,
  `Cslib.Circuits.Boolean.compileMajorityToDeMorgan`: total arity-preserving circuit-level
  compilers translating single-output `Unbounded.extSignature` circuits to fan-in-2 De Morgan
  circuits (`Boolean.signature`).

## Main results

* `Cslib.Circuits.Boolean.compileMajorityToDeMorganCircuit_spec`: circuit-level preservation of
  size bound (`≤ c.size * (K ^ 2 + K + 2)` under `c.FanInAtMost K`), pointwise evaluation, and
  `satCount`.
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
  grind [extGateDMSize]

private theorem extGateDMSize_le (g : Unbounded.ExtOp × List ℕ) :
    extGateDMSize g ≤ g.2.length ^ 2 + g.2.length + 2 := by
  have hmul : 2 * ((g.2.length + 1) / 2) * g.2.length ≤ (g.2.length + 1) * g.2.length :=
    Nat.mul_le_mul_right _ (by omega)
  unfold extGateDMSize
  dsimp only
  split_ifs <;> nlinarith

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
private def compileExtCodeToDM (m : ℕ) (code : List (Unbounded.ExtOp × List ℕ) × List ℕ) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  let gs := code.1
  let sizes := gs.map extGateDMSize
  let wmap := extWireMap m gs
  let dm := (List.range gs.length).flatMap fun t =>
    compileOneExtGate (m + (sizes.take t).sum) wmap (gs.getD t (.ac .not, []))
  (dm, code.2.map fun w => wmap.getD w 0)

/-! ### 2. Binary chains in a complete valuation -/

open Tableau.Decoder

private theorem dmBinChain_spec (isAnd : Bool) {b : ℕ} (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < b) :
    AllGates WellFormedAt b (dmBinChain isAnd b ws) ∧
    ∀ v, AllGates (ConsistentAt v) b (dmBinChain isAnd b ws) →
      v (b + ws.length) = if isAnd then ws.all v else ws.any v := by
  simp only [dmBinChain, allGates_cons, allGates_map_range, consistentAt_const, consistentAt_two]
  constructor
  · refine ⟨wellFormedAt_const _, fun i hi => ?_⟩
    rw [List.getD_eq_getElem _ _ hi]
    exact wellFormedAt_two (by cases isAnd <;> rfl) (by omega)
      ((hws _ (List.getElem_mem hi)).trans_le (by omega))
  rintro v ⟨hc, step⟩
  suffices ∀ i ≤ ws.length, v (b + i) =
      if isAnd then (ws.take i).all v else (ws.take i).any v by
    simpa using this ws.length le_rfl
  intro i hi
  induction i with
  | zero => cases isAnd <;> simp [hc]
  | succ i ih =>
    rw [show b + (i + 1) = b + 1 + i by omega, step i hi, ih (by omega),
      List.getD_eq_getElem _ _ hi, List.take_succ_eq_append_getElem hi]
    cases isAnd <;> simp only [Bool.false_eq_true, ↓reduceIte, Op.value, List.any_append,
      List.all_append, List.any_cons, List.any_nil, Bool.or_false, List.all_cons, List.all_nil,
      Bool.and_true]

/-! ### 3. Majority tables

`dmMajGridPrevJ b θ r j` carries the test for at least `j` true entries among the first `r`.
The two constants cover the boundary cases `j = 0` and `r = 0 < j`.
-/

private theorem length_dmMajGrid (base : ℕ) (ws : List ℕ) :
    (dmMajGrid base ws).length = 2 + 2 * ws.length * ((ws.length + 1) / 2) := by
  simp only [dmMajGrid, dmMajGridRow, dmMajGridCell, List.length_cons, List.length_flatMap,
    List.length_nil, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  ring

private theorem dmMajGridPrevJ_lt {b θ r j : ℕ} (hj : j ≤ θ) :
    dmMajGridPrevJ b θ r j < b + 2 + 2 * (r * θ) := by
  cases r with
  | zero =>
    simp only [dmMajGridPrevJ, ↓reduceIte, Nat.zero_mul]
    split <;> omega
  | succ r =>
    simp only [dmMajGridPrevJ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Nat.succ_mul]
    split <;> omega

private theorem dmMajGrid_spec {b : ℕ} (ws : List ℕ) (hpos : 0 < ws.length)
    (hws : ∀ w ∈ ws, w < b) :
    let θ := (ws.length + 1) / 2
    AllGates WellFormedAt b (dmMajGrid b ws) ∧
    ∀ v, AllGates (ConsistentAt v) b (dmMajGrid b ws) →
      v (b + 1 + 2 * ws.length * θ) = decide (θ ≤ ws.countP v) := by
  intro θ
  -- The same cell offsets serve both the wiring check and the value equations.
  have cells (p : ℕ → Op × List ℕ → Prop) :
      AllGates p b (dmMajGrid b ws) ↔ p b (.const true, []) ∧ p (b + 1) (.const false, []) ∧
        ∀ r < ws.length, ∀ j < θ,
          AllGates p (b + 2 + 2 * (r * θ + j)) (dmMajGridCell b θ ws r j) := by
    rw [dmMajGrid, allGates_cons, allGates_cons, allGates_flatMap_range]
    refine and_congr_right' (and_congr_right' (forall_congr' fun r => forall_congr' fun _ => ?_))
    rw [sum_range_map_const (len := θ * 2)
      (fun _ => by simp [dmMajGridRow, dmMajGridCell, List.length_flatMap, θ]),
      dmMajGridRow, allGates_flatMap_range]
    refine forall_congr' fun j => forall_congr' fun _ => ?_
    rw [sum_range_map_const (len := 2) (fun _ => rfl),
      show b + 1 + 1 + r * (θ * 2) + j * 2 = b + 2 + 2 * (r * θ + j) by ring]
  rw [cells]
  constructor
  · refine ⟨wellFormedAt_const _, wellFormedAt_const _, fun r hr j hj => ?_⟩
    have h₀ := dmMajGridPrevJ_lt (b := b) (r := r) hj.le
    have h₁ : dmMajGridPrevJ1 b θ r j < b + 2 + 2 * (r * θ) :=
      dmMajGridPrevJ_lt (j := j + 1) hj
    rw [dmMajGridCell, allGates_cons, allGates_cons, List.getD_eq_getElem _ _ hr]
    have := hws _ (List.getElem_mem hr)
    exact ⟨wellFormedAt_two rfl (by omega) (by omega),
      wellFormedAt_two rfl (by omega) (by omega), allGates_nil⟩
  intro v hv
  obtain ⟨ht, hf, step⟩ := (cells _).mp hv
  rw [consistentAt_const] at ht hf
  have count (r : ℕ) (hr : r ≤ ws.length) (j : ℕ) (hj : j ≤ θ) :
      v (dmMajGridPrevJ b θ r j) = decide (j ≤ (ws.take r).countP v) := by
    induction r generalizing j with
    | zero => cases j <;> simp [dmMajGridPrevJ, ht, hf]
    | succ r ih =>
      cases j with
      | zero => simp [dmMajGridPrevJ, ht]
      | succ j =>
        have h := step r hr j hj
        simp only [dmMajGridCell, allGates_cons, consistentAt_two, Op.value] at h
        change v (b + 2 + 2 * (r * θ + j) + 1) = _
        rw [h.2.1, h.1, ih (by omega) j (by omega),
          show dmMajGridPrevJ1 b θ r j = dmMajGridPrevJ b θ r (j + 1) from rfl,
          ih (by omega) (j + 1) hj, List.getD_eq_getElem _ _ hr,
          List.take_succ_eq_append_getElem hr, List.countP_append, Bool.eq_iff_iff]
        cases hbit : v ws[r] <;> simp [hbit]
        omega
  have hlast : dmMajGridPrevJ b θ ws.length θ = b + 1 + 2 * ws.length * θ := by
    have hθ : 0 < θ := by omega
    simp only [dmMajGridPrevJ, hθ.ne', hpos.ne', ↓reduceIte]
    have h : (ws.length - 1) * θ + θ = ws.length * θ := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hpos]
    rw [Nat.mul_assoc, ← h]
    omega
  simpa only [hlast, List.take_length] using count ws.length le_rfl θ le_rfl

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
  simp [List.take_succ_eq_append_getElem (by simp [ht] : t < (gs.map extGateDMSize).length)]

private theorem getD_extWireMap_input (m : ℕ) (gs : List (Unbounded.ExtOp × List ℕ))
    {i : ℕ} (hi : i < m) : (extWireMap m gs).getD i 0 = i := by
  rw [extWireMap, List.getD_append _ _ _ _ (by simp [hi])]
  simp [hi]

private theorem getD_extWireMap_gate (m : ℕ) (gs : List (Unbounded.ExtOp × List ℕ))
    {t : ℕ} (ht : t < gs.length) :
    (extWireMap m gs).getD (m + t) 0 = m + ((gs.map extGateDMSize).take (t + 1)).sum - 1 := by
  rw [extWireMap, List.getD_append_right _ _ _ _ (by simp)]
  simp [ht]

private theorem getD_extWireMap_lt_pref (m : ℕ) (gs : List (Unbounded.ExtOp × List ℕ))
    {r idx : ℕ} (hr : r ≤ gs.length) (hidx : idx < m + r) :
    (extWireMap m gs).getD idx 0 < m + ((gs.map extGateDMSize).take r).sum := by
  by_cases him : idx < m
  · rw [getD_extWireMap_input m gs him]
    omega
  · have ht_g : idx - m < gs.length := by omega
    rw [show idx = m + (idx - m) by omega, getD_extWireMap_gate m gs ht_g]
    have hsplit := congrArg List.sum
      (List.take_append_drop (idx - m + 1) ((gs.map extGateDMSize).take r))
    simp only [List.sum_append, List.take_take,
      Nat.min_eq_left (by omega : idx - m + 1 ≤ r)] at hsplit
    have := extGateDMSize_pos gs[idx - m]
    have := extWireMap_sum_succ ht_g
    omega

private theorem compileOneExtGate_spec {b : ℕ} (wmap : List ℕ) (op : Unbounded.ExtOp)
    (ws : Fin op.arity → ℕ) (hws : ∀ i, wmap.getD (ws i) 0 < b) :
    let g := (op, List.ofFn ws)
    let block := compileOneExtGate b wmap g
    AllGates WellFormedAt b block ∧
      ∀ v, AllGates (ConsistentAt v) b block →
        v (b + extGateDMSize g - 1) =
          Unbounded.extInterpretation majority op (fun i => v (wmap.getD (ws i) 0)) := by
  let u := fun i => wmap.getD (ws i) 0
  have h : ∀ w ∈ List.ofFn u, w < b := List.forall_mem_ofFn_iff.mpr hws
  rcases op with (_ | k | k) | k
  · simp only [compileOneExtGate, extGateDMSize, Unbounded.ExtOp.toNat, ↓reduceIte,
      Nat.add_sub_cancel, List.map_ofFn, allGates_cons, allGates_nil, and_true]
    exact ⟨wellFormedAt_not (hws 0), fun _ hv => hv⟩
  · simp only [compileOneExtGate, extGateDMSize, Unbounded.ExtOp.toNat, Nat.mul_add_mod,
      show 3 * k + 1 ≠ 0 by omega, ↓reduceIte, List.map_ofFn, ← Nat.add_assoc,
      Nat.add_sub_cancel]
    refine (dmBinChain_spec true _ h).imp_right fun he v hv => Bool.eq_iff_iff.mpr ?_
    simpa [u] using Bool.eq_iff_iff.mp (he v hv)
  · simp only [compileOneExtGate, extGateDMSize, Unbounded.ExtOp.toNat, Nat.mul_add_mod,
      show 3 * k + 2 ≠ 0 by omega, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, List.map_ofFn,
      ← Nat.add_assoc, Nat.add_sub_cancel]
    refine (dmBinChain_spec false _ h).imp_right fun he v hv => Bool.eq_iff_iff.mpr ?_
    simpa [u, List.mem_ofFn] using Bool.eq_iff_iff.mp (he v hv)
  · cases k with
    | zero =>
      simp [compileOneExtGate, extGateDMSize, Unbounded.ExtOp.toNat, majority, threshold,
        allGates_cons, wellFormedAt_const, consistentAt_const]
    | succ k =>
      have last (n : ℕ) : b + (2 + n) - 1 = b + 1 + n := by omega
      simpa only [compileOneExtGate, extGateDMSize, Unbounded.ExtOp.toNat, Nat.mul_add_mod,
        show 3 * (k + 1) + 3 ≠ 0 by omega, show (3 : ℕ) % 3 = 0 by decide, Nat.zero_ne_one,
        show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, List.map_ofFn, List.length_ofFn,
        Unbounded.ExtOp.arity, Nat.succ_ne_zero, Unbounded.extInterpretation_gate, majority,
        threshold, BitString.weight, List.countP_ofFn, last, u, Function.comp_def] using!
        dmMajGrid_spec _ (by simp) h

private theorem compileExtCodeToDM_spec {m K : ℕ} (c : Circuit Unbounded.extSignature m 1)
    (hfan : c.FanInAtMost K) :
    ∃ c' : Circuit Boolean.signature m 1,
      c'.code = compileExtCodeToDM m c.code ∧
      c'.size ≤ c.size * (K ^ 2 + K + 2) ∧
      ∀ x : BitString m, c'.eval Boolean.interpretation x 0 =
        c.eval (Unbounded.extInterpretation majority) x 0 := by
  let gs := c.code.1
  let sizes := gs.map extGateDMSize
  let wmap := extWireMap m gs
  let blk := fun t => compileOneExtGate (m + (sizes.take t).sum) wmap (gs.getD t (.ac .not, []))
  let dm := (List.range gs.length).flatMap blk
  have offsets (r : ℕ) (hr : r ≤ gs.length) :
      ((List.range r).map fun i => (blk i).length).sum = (sizes.take r).sum := by
    refine congrArg List.sum <| List.ext_getElem (by simp [sizes, min_eq_left hr]) fun i hi _ => ?_
    have hi' : i < gs.length := lt_of_lt_of_le (by simpa using hi) hr
    simp [blk, sizes, length_compileOneExtGate, List.getElem?_eq_getElem hi']
  have hlen : dm.length = (sizes.take gs.length).sum :=
    (List.length_flatMap ..).trans (offsets _ le_rfl)
  have block (i : Fin c.size) :
      let line := c.program.lines i
      let b := m + (sizes.take i).sum
      AllGates WellFormedAt b (blk i) ∧ ∀ v, AllGates (ConsistentAt v) b (blk i) →
        v (wmap.getD (m + i) 0) = Unbounded.extInterpretation majority line.op
          (fun a => v (wmap.getD (line.wires a).toNat 0)) := by
    have hi : i.val < gs.length := i.isLt.trans_eq c.length_code_fst.symm
    have hget : gs.getD i (.ac .not, []) = (c.program.lines i).code := c.program.getD_code i _
    have heq := (List.getD_eq_getElem gs (.ac .not, []) hi).symm.trans hget
    dsimp only [blk, wmap, sizes]
    rw [getD_extWireMap_gate m gs hi, extWireMap_sum_succ hi, hget, heq, ← Nat.add_assoc]
    refine compileOneExtGate_spec _ _ (fun a => ((c.program.lines i).wires a).toNat) fun a => ?_
    exact getD_extWireMap_lt_pref m gs hi.le (c.isOrdered_topology i a)
  have hwf : Program.IsCodeFrom Boolean.signature m 0 dm := by
    refine isCodeFrom_of_allGates (allGates_flatMap_range.mpr fun i hi => ?_)
    rw [offsets i hi.le]
    exact (block ⟨i, hi.trans_eq c.length_code_fst⟩).1
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 <|
    (Circuit.isSome_ofCode_iff (σ := Boolean.signature) (n := m) (m := 1)
      (code := compileExtCodeToDM m c.code)).2
      ⟨hwf, by simp [compileExtCodeToDM, Circuit.code], fun i hi => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hi
        obtain ⟨o, rfl⟩ := List.mem_ofFn.mp hw
        change wmap.getD (c.outputs o).toNat 0 < m + dm.length
        rw [hlen]
        exact getD_extWireMap_lt_pref m gs le_rfl
          ((c.outputs o).toNat_lt.trans_eq (congrArg (m + ·) c.length_code_fst.symm))⟩
  have hc'_code := Circuit.code_of_ofCode_eq_some hc'
  refine ⟨c', hc'_code, ?_, fun x => ?_⟩
  · rw [← Circuit.length_code_fst c', hc'_code]
    change dm.length ≤ _
    rw [hlen, List.take_of_length_le (by simp [sizes])]
    refine (List.sum_le_sum (g := fun _ => K ^ 2 + K + 2) fun g hg =>
      (extGateDMSize_le g).trans ?_).trans_eq (by simp [gs, c.length_code_fst])
    have hall := Program.fanInAtMost_iff_code_all.mp hfan
    have h := of_decide_eq_true (List.all_eq_true.mp hall g hg)
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.pow_le_pow_left h 2) h) 2
  let v := fun w => (evalCode Boolean.interpretation false (List.ofFn x) dm).getD w false
  have hv : AllGates (ConsistentAt v) m dm := by
    intro i hi
    simpa only [ConsistentAt, v, List.length_ofFn, interpretation_eq_value _ (hwf.getElem i hi).1]
      using getD_evalCode Boolean.interpretation false (List.ofFn x)
        (gates := dm) (by simpa only [List.length_ofFn] using hwf) (List.getElem?_eq_getElem hi)
  -- Pull the finished evaluation back along the wire map, not along successive prefixes.
  have trace : (fun w : Wire m c.size => v (wmap.getD w.toNat 0)) =
      c.program.trace (Unbounded.extInterpretation majority) x := by
    refine Program.eq_trace_of_forall_gate (fun i => ?_) fun i => ?_
    · dsimp only [Wire.toNat_input, wmap, v]
      rw [getD_extWireMap_input m gs i.isLt, getD_evalCode_of_lt _ _ _ _ (by simp)]
      simp
    · have hi : i.val < gs.length := i.isLt.trans_eq c.length_code_fst.symm
      have h := allGates_flatMap_range.mp hv i hi
      rw [offsets _ hi.le] at h
      exact (block i).2 v h
  have hout : (c'.outputs 0).toNat = wmap.getD (c.outputs 0).toNat 0 := by
    simpa [compileExtCodeToDM, Circuit.code, gs, wmap] using
      congrArg (fun cd => cd.2.getD 0 0) hc'_code
  rw [Circuit.eval_eq_getD c' Boolean.interpretation false x 0, hc'_code, hout]
  exact congrFun trace (c.outputs 0)

/-! ### 5. Polynomial-time computability and circuit-level wrapper -/

/-- Total arity-preserving compiler sending an `m`-input `Unbounded.extSignature` circuit to an
equivalent `m`-input fan-in-2 De Morgan circuit. -/
noncomputable def compileMajorityToDeMorganCircuit {m : ℕ}
    (c : Circuit Unbounded.extSignature m 1) : Circuit Boolean.signature m 1 :=
  (Circuit.ofCode (σ := Boolean.signature) m 1 (compileExtCodeToDM m c.code)).getD
    (Circuit.oneGate (σ := Boolean.signature) (.const false) Fin.elim0)

/-- Total polynomial-time compiler sending every single-output `Unbounded.extSignature` circuit to
an equivalent fan-in-2 De Morgan circuit. -/
noncomputable def compileMajorityToDeMorgan
    (c : Σ n, Circuit Unbounded.extSignature n 1) : Σ n, Circuit Boolean.signature n 1 :=
  ⟨c.1, compileMajorityToDeMorganCircuit c.2⟩

/-- `compileMajorityToDeMorgan` packages `compileMajorityToDeMorganCircuit` at the same arity. -/
theorem compileMajorityToDeMorgan_eq {m : ℕ} (c : Circuit Unbounded.extSignature m 1) :
    compileMajorityToDeMorgan ⟨m, c⟩ = ⟨m, compileMajorityToDeMorganCircuit c⟩ := by rfl

/-- Specification of `compileMajorityToDeMorganCircuit`: bounds gate size by
`c.size * (K ^ 2 + K + 2)` under `c.FanInAtMost K`, and preserves pointwise evaluation and
`satCount`. -/
theorem compileMajorityToDeMorganCircuit_spec {m K : ℕ} (c : Circuit Unbounded.extSignature m 1)
    (hfan : c.FanInAtMost K) :
    let c' := compileMajorityToDeMorganCircuit c
    c'.size ≤ c.size * (K ^ 2 + K + 2) ∧
    (∀ x : BitString m, c'.eval Boolean.interpretation x 0 =
      c.eval (Unbounded.extInterpretation majority) x 0) ∧
    c'.satCount Boolean.interpretation = c.satCount (Unbounded.extInterpretation majority) := by
  obtain ⟨c0, hc0_code, hc0_sz, hc0_eval⟩ := compileExtCodeToDM_spec c hfan
  have heq : compileMajorityToDeMorganCircuit c = c0 := by
    simp [compileMajorityToDeMorganCircuit, ← hc0_code]
  exact ⟨heq ▸ hc0_sz, heq ▸ hc0_eval, heq ▸ by simp [Circuit.satCount, hc0_eval]⟩

/-- `compileMajorityToDeMorgan` is computable in deterministic polynomial time
(`Unbounded.encExtCircuit 1 → Boolean.encCircuit 1`). -/
theorem computableInPolyTime_compileMajorityToDeMorgan :
    ComputableInPolyTime compileMajorityToDeMorgan
      (Unbounded.encExtCircuit 1) (Boolean.encCircuit 1) := by
  have _ := Unbounded.computableInPolyTime_extOp_toNat
  have _ := ComputableInPolyTime.unary_mod
  have _ := ComputableInPolyTime.unary_div_const 2
  have _ := ComputableInPolyTime.unary_to_binary
  have _ : ComputableInPolyTime extGateDMSize (Circuit.encGate Unbounded.encExtOp) encUnary := by
    polytime [extGateDMSize]
  have _ : ComputableInPolyTime (fun p : ℕ × List (Unbounded.ExtOp × List ℕ) => extWireMap p.1 p.2)
      (encProd encUnary (encList (Circuit.encGate Unbounded.encExtOp))) (encList encNat) := by
    have _ : ComputableInPolyTime (fun q : (ℕ × List (Unbounded.ExtOp × List ℕ)) × ℕ =>
        (q.1.2.map extGateDMSize).take (q.2 + 1))
        (encProd (encProd encUnary (encList (Circuit.encGate Unbounded.encExtOp))) encUnary)
        (encList encUnary) :=
      ComputableInPolyTime.listTakeWithInput (by polytime) (by polytime)
    have _ : ComputableInPolyTime (fun p : ℕ × List (Unbounded.ExtOp × List ℕ) => List.range p.1)
        (encProd encUnary (encList (Circuit.encGate Unbounded.encExtOp))) (encList encNat) :=
      (ComputableInPolyTime.unary_to_binary.map.comp
        (by polytime :
          ComputableInPolyTime (fun p : ℕ × List (Unbounded.ExtOp × List ℕ) => List.range p.1)
            (encProd encUnary (encList (Circuit.encGate Unbounded.encExtOp)))
            (encList encUnary))).of_enc_eq fun _ => by simp
    polytime [extWireMap]
  have hbin (isAnd : Bool) : ComputableInPolyTime (fun p : ℕ × List ℕ => dmBinChain isAnd p.1 p.2)
      (encProd encUnary (encList encNat)) (encList Boolean.encGate) := by
    have _ : ComputableInPolyTime (fun s : (ℕ × List ℕ) × ℕ => s.1.2.getD s.2 0)
        (encProd (encProd encUnary (encList encNat)) encUnary) encNat :=
      ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (by polytime) (by polytime)
    polytime [dmBinChain]
  have _ := hbin true
  have _ := hbin false
  have _ : ComputableInPolyTime (fun p : ℕ × List ℕ => dmMajGrid p.1 p.2)
      (encProd encUnary (encList encNat)) (encList Boolean.encGate) := by
    have _ : ComputableInPolyTime (fun s : ((ℕ × List ℕ) × ℕ) × ℕ => s.1.1.2.getD s.1.2 0)
        (encProd (encProd (encProd encUnary (encList encNat)) encUnary) encUnary) encNat :=
      ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (by polytime) (by polytime)
    polytime [dmMajGrid, dmMajGridRow, dmMajGridCell, dmMajGridPrevJ, dmMajGridPrevJ1]
  have _ : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (Unbounded.ExtOp × List ℕ) => compileOneExtGate q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encList encNat)) (Circuit.encGate Unbounded.encExtOp))
      (encList Boolean.encGate) := by
    have hws : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (Unbounded.ExtOp × List ℕ) =>
        q.2.2.map fun w => q.1.2.getD w 0)
        (encProd (encProd encUnary (encList encNat)) (Circuit.encGate Unbounded.encExtOp))
        (encList encNat) :=
      ComputableInPolyTime.mapWithInput (by polytime)
        (ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (by polytime) (by polytime))
    have _ := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hws
    polytime [compileOneExtGate]
  have _ : ComputableInPolyTime
      (fun p : ℕ × (List (Unbounded.ExtOp × List ℕ) × List ℕ) => compileExtCodeToDM p.1 p.2)
      (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) Boolean.encCode := by
    let P := ℕ × (List (Unbounded.ExtOp × List ℕ) × List ℕ)
    let encP := encProd encUnary (Circuit.encCode Unbounded.encExtOp)
    have _ : ComputableInPolyTime (fun q : P × ℕ => (q.1.2.1.map extGateDMSize).take q.2)
        (encProd encP encUnary) (encList encUnary) :=
      ComputableInPolyTime.listTakeWithInput (by polytime) (by polytime)
    have _ : ComputableInPolyTime (fun q : P × ℕ => q.1.2.1.getD q.2 (.ac .not, []))
        (encProd encP encUnary) (Circuit.encGate Unbounded.encExtOp) :=
      ComputableInPolyTime.listGetD_binary (encA := Circuit.encGate Unbounded.encExtOp)
        (.ac .not, []) (by polytime) (by polytime)
    have _ : ComputableInPolyTime
        (fun p : P => p.2.2.map fun w => (extWireMap p.1 p.2.1).getD w 0) encP (encList encNat) :=
      ComputableInPolyTime.mapWithInput (by polytime)
        (ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (by polytime) (by polytime))
    polytime [compileExtCodeToDM]
  have har :=
    Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature) Unbounded.encExtOp 1
  have _ := har.fst'
  have _ := har.snd'
  exact (by polytime : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => (c.1, compileExtCodeToDM c.1 c.2.code))
      (Unbounded.encExtCircuit 1) (encProd encUnary Boolean.encCode)).of_enc_eq fun c => by
    obtain ⟨c0, hc0, _, _⟩ := compileExtCodeToDM_spec c.2 c.2.fanInAtMost_totalFanIn
    simp [compileMajorityToDeMorgan, compileMajorityToDeMorganCircuit, Boolean.encCircuit_apply,
      ← hc0]

end Cslib.Circuits.Boolean
