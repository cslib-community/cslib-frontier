/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.IntThreshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Perm
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Depth-Two Sparse Threshold Normal Form and Deterministic Variable Partition

Implements the deterministic depth-two variable-partition reduction of
[ImpagliazzoPaturiSchneider2013] for sparse (`c * n`-wire) depth-two integer-weight threshold
circuits (`Circuit IntThreshold.signature n 1`), together with polynomial-time
`Turing.MultiTapeTM.ComputableInPolyTime` certificates for extraction and partitioning.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.BottomGate`,
  `SparseCircuitForm`, `SparsePartition`: flat normal form and `(L, R, F)` partition records.
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.sparseDepthTwoGuard`: depth `≤ 2` and
  arity wire-cost `≤ c * n` predicate.
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.extractSparseForm`: depth-2 normal form
  extraction from `Circuit IntThreshold.signature n 1`.
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.computePartition`: deterministic
  multi-scale pigeonhole and two-sort `(L, R)` variable partition.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.eval_extractSparseForm`: semantic
  equivalence of `extractSparseForm` on depth-`≤ 2` circuits.
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.partition_spec`: crossing-gate bound
  `36 * P.crossing.length ≤ P.scaleS` and structural partition guarantees.
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.computableInPolyTime_extractSparseForm`,
  `computableInPolyTime_computePartition`: native multi-tape TM polynomial-time certificates.

## References

* [R. Impagliazzo, R. Paturi, S. Schneider, *A Satisfiability Algorithm for Sparse Depth Two
  Threshold Circuits*][ImpagliazzoPaturiSchneider2013]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo

open Turing.MultiTapeTM Cslib.Circuits

/-- A bottom-layer integer-weight threshold gate together with its aggregated top-gate weight. -/
structure BottomGate where
  /-- Aggregated weight of this gate inside the top threshold gate. -/
  topW : ℤ
  /-- Dense length-`n` list of input-variable weights. -/
  weights : List ℤ
  /-- Strict integer threshold bias (`bias < ∑ w_i * x_i`). -/
  bias : ℤ
  deriving DecidableEq, Inhabited

/-- Multi-tape encoding of `BottomGate` (`topW`, `weights`, `bias`). -/
enc_structure encBottomGate : BottomGate where
  topW : encIntBin,
  weights : (encList encIntBin),
  bias : encIntBin

/-- Normal form of a depth-`≤ 2` single-output `IntThreshold` circuit over `n` Boolean inputs. -/
structure SparseCircuitForm where
  /-- Number of input variables. -/
  n : ℕ
  /-- Direct input-wire weights into the top threshold gate (length `n`). -/
  topDirect : List ℤ
  /-- Strict integer bias of the top threshold gate. -/
  topBias : ℤ
  /-- Deduplicated bottom-layer threshold gates reachable from the top gate. -/
  bottomGates : List BottomGate
  deriving DecidableEq, Inhabited

/-- Multi-tape encoding of `SparseCircuitForm` (`n`, `topDirect`, `topBias`, `bottomGates`). -/
enc_structure encSparseCircuitForm : SparseCircuitForm where
  n : encUnary,
  topDirect : (encList encIntBin),
  topBias : encIntBin,
  bottomGates : (encList encBottomGate)

/-- Deterministic `(L, R, F)` variable partition and `(crossing, leftOnly, rightOnly)` bottom-gate
decomposition produced by the multi-scale degree reduction. -/
structure SparsePartition where
  /-- Normal form of the circuit. -/
  form : SparseCircuitForm
  /-- Left-side variable indices (`< form.n`). -/
  leftVars : List ℕ
  /-- Right-side variable indices (`< form.n`), disjoint from `leftVars`. -/
  rightVars : List ℕ
  /-- Remaining variable indices (`< form.n`), disjoint from `leftVars` and `rightVars`. -/
  freeVars : List ℕ
  /-- Bottom gates touching both `leftVars` and `rightVars`. -/
  crossing : List BottomGate
  /-- Bottom gates touching `leftVars` and no variable in `rightVars`. -/
  leftOnly : List BottomGate
  /-- Bottom gates touching no variable in `leftVars`. -/
  rightOnly : List BottomGate
  /-- Partition block size `s = |L| = |R|`. -/
  scaleS : ℕ
  deriving DecidableEq, Inhabited

/-- Multi-tape encoding of `SparsePartition` (`form`, variable lists, gate lists, `scaleS`). -/
enc_structure encSparsePartition : SparsePartition where
  form : encSparseCircuitForm,
  leftVars : (encList encNat),
  rightVars : (encList encNat),
  freeVars : (encList encNat),
  crossing : (encList encBottomGate),
  leftOnly : (encList encBottomGate),
  rightOnly : (encList encBottomGate),
  scaleS : encUnary

/-- Wire-sparsity and depth-two promise on `Circuit IntThreshold.signature n 1`: depth at most `2`
and total gate arity (wire count) at most `c * n`. -/
@[expose] def sparseDepthTwoGuard (c : ℕ) (x : Σ n, Circuit IntThreshold.signature n 1) : Prop :=
  x.2.depth ≤ 2 ∧ x.2.program.cost IntThreshold.Op.arity ≤ c * x.1

/-- Decidable Boolean checker for `sparseDepthTwoGuard c x`. -/
@[expose] def sparseDepthTwoGuardBool (c : ℕ)
    (x : Σ n, Circuit IntThreshold.signature n 1) : Bool :=
  decide (x.2.depth ≤ 2) && decide ((x.2.code.1.map fun g => g.2.length).sum ≤ c * x.1)

private theorem sum_code_lengths_eq_cost {n m : ℕ} (C : Circuit IntThreshold.signature n m) :
    (C.code.1.map fun g => g.2.length).sum = C.program.cost IntThreshold.Op.arity := by
  change (C.program.code.map fun g => g.2.length).sum = C.program.cost IntThreshold.Op.arity
  rw [Program.code_eq_ofFn_lines, Program.cost_eq_sum, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_def, Line.length_code_snd]

/-- `sparseDepthTwoGuardBool c x` decides `sparseDepthTwoGuard c x`. -/
theorem sparseDepthTwoGuardBool_eq (c : ℕ) (x : Σ n, Circuit IntThreshold.signature n 1) :
    sparseDepthTwoGuardBool c x = true ↔ sparseDepthTwoGuard c x := by
  simp only [sparseDepthTwoGuardBool, Bool.and_eq_true, decide_eq_true_eq, sparseDepthTwoGuard]
  rw [sum_code_lengths_eq_cost]

/-- Polynomial-time computability of `sparseDepthTwoGuardBool c`. -/
theorem computableInPolyTime_sparseDepthTwoGuardBool (c : ℕ) :
    ComputableInPolyTime (sparseDepthTwoGuardBool c) (encIntThresholdCircuit 1) encBool := by
  open ComputableInPolyTime in
  have hdepth := Circuit.computableInPolyTime_circuitDepth (σ := IntThreshold.signature)
    encIntThresholdOp 1
  have hdepthLe : ComputableInPolyTime (fun x : Σ n, Circuit IntThreshold.signature n 1 =>
      decide (x.2.depth ≤ 2)) (encIntThresholdCircuit 1) encBool := by
    have hsub := unary_beq (unary_sub' hdepth (const 2)) (const 0)
    refine hsub.of_enc_eq fun x => ?_
    congr 1; rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq, Nat.sub_eq_zero_iff_le]
  have hac := Circuit.computableInPolyTime_arity_code (σ := IntThreshold.signature)
    encIntThresholdOp 1
  have hwireLen : ComputableInPolyTime (fun x : Σ n, Circuit IntThreshold.signature n 1 =>
      (x.2.code.1.map fun g => g.2.length).sum) (encIntThresholdCircuit 1) encNat :=
    binary_sum.comp (map (length_list_binary encNat |>.comp (snd _ _)) |>.comp hac.snd'.fst')
  have hbound : ComputableInPolyTime (fun x : Σ n, Circuit IntThreshold.signature n 1 =>
      c * x.1) (encIntThresholdCircuit 1) encNat :=
    binary_mul' (const c) (unary_to_binary.comp hac.fst')
  have hwireLe : ComputableInPolyTime (fun x : Σ n, Circuit IntThreshold.signature n 1 =>
      decide ((x.2.code.1.map fun g => g.2.length).sum ≤ c * x.1))
      (encIntThresholdCircuit 1) encBool := by
    have hlt := binary_lt' hwireLen (binary_add' hbound (const 1))
    refine hlt.of_enc_eq fun x => congrArg encBool (Bool.eq_iff_iff.mpr
      (by rw [decide_eq_true_eq, decide_eq_true_eq, Nat.lt_succ_iff]))
  exact bool_and' hdepthLe hwireLe

/-! ### 1. Depth-Two Normal Form Extraction -/

/-- Raw intermediate representation of a threshold gate before wire aggregation. -/
abbrev RawGate := (List ℤ × ℤ) × List ℕ

/-- Aggregate edge weights targeting each input wire `0 .. n - 1` into a dense length-`n` list. -/
@[expose] def aggWeightsForWire (n : ℕ) (pairs : List (ℤ × ℕ)) : List ℤ :=
  (List.range n).map fun v => ((pairs.filter fun p => p.2 == v).map Prod.fst).sum

/-- Convert a `RawGate` with top-gate weight `tw` into a `BottomGate`. -/
@[expose] def rawGateToBottom (n : ℕ) (tw : ℤ) : RawGate → BottomGate
  | ((weights, bias), inputs) => ⟨tw, aggWeightsForWire n (weights.zip inputs), bias⟩

/-- Normal-form extraction on raw decoded gates and output wire list. -/
@[expose] def extractSparseFormRaw (n : ℕ) (rawGates : List RawGate) (outputs : List ℕ) :
    SparseCircuitForm :=
  let outWire := outputs.getD 0 0
  let ((topWeights, topBias), topInputs) := rawGates.getD (outWire - n) default
  let topPairs := topWeights.zip topInputs
  let cands := rawGates.zipIdx.map fun (bg, idx) =>
    let tw := ((topPairs.filter fun q => q.2 == n + idx).map Prod.fst).sum
    rawGateToBottom n tw bg
  ⟨n,
    if outWire < n then (List.range n).map fun v => if v == outWire then (1 : ℤ) else 0
    else aggWeightsForWire n topPairs,
    if outWire < n then 0 else topBias,
    if outWire < n then [] else cands.filter fun g => decide (g.topW ≠ 0)⟩

/-- Extract `SparseCircuitForm` from any `Circuit IntThreshold.signature n 1`. -/
@[expose] def extractSparseForm (x : Σ n, Circuit IntThreshold.signature n 1) :
    SparseCircuitForm :=
  let rawGates : List RawGate := x.2.code.1.map fun g => ((List.ofFn g.1.weight, g.1.bias), g.2)
  extractSparseFormRaw x.1 rawGates x.2.code.2

/-- Evaluate a `BottomGate` on an assignment `x : Fin n → Bool`. -/
@[expose] def evalBottomGate {n : ℕ} (g : BottomGate) (x : Fin n → Bool) : Bool :=
  decide (g.bias < ∑ i : Fin n, g.weights.getD i.val 0 * ((x i).toNat : ℤ))

/-- Evaluate a `SparseCircuitForm` on an assignment `x : Fin F.n → Bool`. -/
@[expose] def evalSparseForm (F : SparseCircuitForm) (x : Fin F.n → Bool) : Bool :=
  decide (F.topBias <
    (∑ i : Fin F.n, F.topDirect.getD i.val 0 * ((x i).toNat : ℤ)) +
    (F.bottomGates.map fun g => if evalBottomGate g x then g.topW else 0).sum)

private theorem length_aggWeightsForWire (n : ℕ) (pairs : List (ℤ × ℕ)) :
    (aggWeightsForWire n pairs).length = n := by
  simp only [aggWeightsForWire, List.length_map, List.length_range]

private theorem getD_aggWeightsForWire {n : ℕ} (pairs : List (ℤ × ℕ)) {v : ℕ} (hv : v < n) :
    (aggWeightsForWire n pairs).getD v 0 =
      ((pairs.filter fun p => p.2 == v).map Prod.fst).sum := by
  simp only [aggWeightsForWire, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hv, Option.map_some, Option.getD_some]

private theorem aggWeightsForWire_eq_zero_of_not_mem (pairs : List (ℤ × ℕ))
    {v : ℕ} (hv : v ∉ pairs.map Prod.snd) :
    ((pairs.filter fun p => p.2 == v).map Prod.fst).sum = 0 := by
  have hnil : pairs.filter (fun p => p.2 == v) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp hbeq
    exact hv (List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp hbeq⟩)
  simp only [hnil, List.map_nil, List.sum_nil]

private theorem countP_aggWeights_le {n : ℕ} (w : List ℤ) (wires : List ℕ) :
    (aggWeightsForWire n (w.zip wires)).countP (· != 0) ≤ wires.length := by
  have h1 : (aggWeightsForWire n (w.zip wires)).countP (· != 0) =
      ((List.range n).filter fun v =>
        (((w.zip wires).filter fun p => p.2 == v).map Prod.fst).sum != 0).length := by
    rw [aggWeightsForWire, List.countP_map, List.countP_eq_length_filter]; rfl
  rw [h1]
  let sub := (List.range n).filter fun v =>
    (((w.zip wires).filter fun p => p.2 == v).map Prod.fst).sum != 0
  have hnodup : sub.Nodup := List.Nodup.filter _ List.nodup_range
  have hsub : ∀ v ∈ sub, v ∈ wires := by
    intro v hv
    have hv' := (List.mem_filter.mp hv).2
    by_contra hnot
    have hmem : v ∉ (w.zip wires).map Prod.snd := fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact hnot (List.of_mem_zip hp).2
    have h0 := aggWeightsForWire_eq_zero_of_not_mem (w.zip wires) hmem
    simp only [h0, bne_self_eq_false, Bool.false_eq_true] at hv'
  calc sub.length = sub.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ wires.toFinset.card := Finset.card_le_card fun v hv =>
        List.mem_toFinset.mpr (hsub v (List.mem_toFinset.mp hv))
    _ ≤ wires.length := List.toFinset_card_le wires

private theorem zip_eq_ofFn {α β : Type*} (a : List α) (b : List β) (da : α) (db : β)
    (hlen : a.length = b.length) :
    a.zip b = List.ofFn fun k : Fin b.length => (a.getD k.val da, b.getD k.val db) := by
  refine List.ext_getElem (by simp only [List.length_zip, List.length_ofFn, hlen, min_self])
    fun k hk _ => ?_
  simp only [List.length_zip, hlen, min_self] at hk
  simp only [List.getElem_zip, List.getElem_ofFn, List.getD_eq_getElem _ _ (hlen ▸ hk),
    List.getD_eq_getElem _ _ hk]

private theorem sum_ofFn_mul_eq_zip (w : List ℤ) (wires : List ℕ)
    (hlen : w.length = wires.length) (g : ℕ → ℤ) :
    (∑ k : Fin wires.length, w.getD k.val 0 * g (wires.getD k.val 0)) =
      ((w.zip wires).map fun p => p.1 * g p.2).sum := by
  rw [← List.sum_ofFn, zip_eq_ofFn w wires 0 0 hlen, List.map_ofFn]; rfl

private theorem sum_filter_key_mul {m : ℕ} (pairs : List (ℤ × ℕ)) (key : ℕ → ℕ)
    (hkey : Function.Injective key) (f g : ℕ → ℤ)
    (hfg : ∀ j < m, f (key j) = g j)
    (hp : ∀ p ∈ pairs, ∃ j < m, p.2 = key j) :
    (∑ j : Fin m, ((pairs.filter fun p => p.2 == key j.val).map Prod.fst).sum * g j.val) =
      (pairs.map fun p => p.1 * f p.2).sum := by
  have hperm := List.flatMap_filter_key_perm (xs := pairs) Prod.snd
    (keys := (List.range m).map key) (List.Nodup.map hkey List.nodup_range) fun p hmem => by
      obtain ⟨j, hj, hEq⟩ := hp p hmem
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, hEq.symm⟩
  rw [← (hperm.map _).sum_eq, List.map_flatMap, List.flatMap_def, List.sum_flatten,
    List.map_map, List.map_map, Function.comp_def, Function.comp_def, ← List.sum_ofFn]
  have hmap : ((List.range m).map fun j =>
      ((pairs.filter fun p => decide (p.2 = key j)).map fun p => p.1 * f p.2).sum) =
      List.ofFn fun j : Fin m =>
        ((pairs.filter fun p => p.2 == key j.val).map Prod.fst).sum * g j.val := by
    refine List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn])
      fun j hj _ => ?_
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hfilt : pairs.filter (fun p => decide (p.2 = key j)) =
        pairs.filter (fun p => p.2 == key j) :=
      List.filter_congr fun p _ => Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, beq_iff_eq])
    rw [← hfg j hj, ← hfilt, ← List.sum_map_mul_right]
    exact congrArg List.sum (List.map_congr_left fun p hmp => by
      rw [of_decide_eq_true (List.mem_filter.mp hmp).2])
  rw [hmap]

private theorem split_top_wire_sum {n m : ℕ} (w : List ℤ) (wires : List ℕ)
    (hlen : w.length = wires.length) (fIn : ℕ → ℤ) (fGate : ℕ → ℤ)
    (hw : ∀ u ∈ wires, u < n ∨ ∃ j < m, u = n + j) :
    (∑ k : Fin wires.length,
        w.getD k.val 0 * (if wires.getD k.val 0 < n then fIn (wires.getD k.val 0)
          else fGate (wires.getD k.val 0 - n))) =
      (∑ i : Fin n, ((aggWeightsForWire n (w.zip wires)).getD i.val 0) * fIn i.val) +
      (∑ j : Fin m, (((w.zip wires).filter fun p => p.2 == n + j.val).map Prod.fst).sum *
        fGate j.val) := by
  let f : ℕ → ℤ := fun u => if u < n then fIn u else fGate (u - n)
  let inPairs := (w.zip wires).filter fun p => decide (p.2 < n)
  let gatePairs := (w.zip wires).filter fun p => decide (n ≤ p.2)
  have hnot : (fun p : ℤ × ℕ => !decide (p.2 < n)) = fun p => decide (n ≤ p.2) := by
    funext p
    by_cases hp : p.2 < n
    · simp only [hp, decide_true, Bool.not_true, decide_eq_false (by omega : ¬ n ≤ p.2)]
    · simp only [hp, decide_false, Bool.not_false, decide_eq_true (by omega : n ≤ p.2)]
  have hpart : (w.zip wires).Perm (inPairs ++ gatePairs) := by
    have hp := (List.filter_append_perm (fun p : ℤ × ℕ => decide (p.2 < n)) (w.zip wires)).symm
    simpa only [inPairs, gatePairs, hnot] using hp
  have hIn : (∑ i : Fin n, (aggWeightsForWire n (w.zip wires)).getD i.val 0 * fIn i.val) =
      (inPairs.map fun p => p.1 * f p.2).sum := by
    rw [← sum_filter_key_mul inPairs id Function.injective_id f fIn
      (fun j hj => by dsimp only [f, id]; exact ite_eq_left hj)
      (fun p hp => ⟨p.2, of_decide_eq_true (List.mem_filter.mp hp).2, rfl⟩)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [getD_aggWeightsForWire _ i.isLt, List.filter_filter]
    dsimp only [id]
    congr 2; apply congrArg (List.map Prod.fst); refine List.filter_congr fun p _ => ?_
    cases h : p.2 == i.val
    · rw [Bool.false_and]
    · rw [Bool.true_and, decide_eq_true ((beq_iff_eq.mp h) ▸ i.isLt)]
  have hGate : (∑ j : Fin m,
      (((w.zip wires).filter fun p => p.2 == n + j.val).map Prod.fst).sum * fGate j.val) =
      (gatePairs.map fun p => p.1 * f p.2).sum := by
    rw [← sum_filter_key_mul gatePairs (n + ·) (fun _ _ => Nat.add_left_cancel) f fGate
      (fun j _ => by
        dsimp only [f]
        rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n j)), Nat.add_sub_cancel_left])
      (fun p hp => by
        rcases hw p.2 (List.of_mem_zip (List.mem_filter.mp hp).1).2 with hlt | hex
        · have := of_decide_eq_true (List.mem_filter.mp hp).2; omega
        · exact hex)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.filter_filter]
    congr 2; apply congrArg (List.map Prod.fst); refine List.filter_congr fun p _ => ?_
    cases h : p.2 == n + j.val
    · rw [Bool.false_and]
    · rw [Bool.true_and, decide_eq_true (by rw [beq_iff_eq.mp h]; exact Nat.le_add_right n j.val)]
  rw [sum_ofFn_mul_eq_zip w wires hlen f, (hpart.map _).sum_eq, List.map_append,
    List.sum_append, hIn, hGate]

private theorem eval_gate_code_eq {n : ℕ} (C : Circuit IntThreshold.signature n 1)
    (a : Fin n → Bool) {j : ℕ} (hj : j < C.size) :
    let trace := evalCode IntThreshold.interpretation false (List.ofFn a) C.code.1
    let g := C.code.1[j]'(by rw [Circuit.length_code_fst]; exact hj)
    trace.getD (n + j) false =
      decide (g.1.bias < ∑ k : Fin g.2.length,
        (List.ofFn g.1.weight).getD k.val 0 *
          ((trace.getD (g.2.getD k.val 0) false).toNat : ℤ)) := by
  intro trace g
  have hcLen : C.code.1.length = C.size := Circuit.length_code_fst C
  have hget := getD_evalCode (σ := IntThreshold.signature) IntThreshold.interpretation false
    (List.ofFn a) ((List.length_ofFn (f := a)).symm ▸ C.isCodeFrom_code)
    (List.getElem?_eq_getElem (hcLen.symm ▸ hj))
  rw [List.length_ofFn] at hget
  change trace.getD (n + j) false =
    decide (g.1.bias < ∑ k : Fin g.1.arity,
      g.1.weight k * (((g.2[k.val]?.elim false (trace.getD · false)).toNat : ℤ))) at hget
  have har : g.2.length = g.1.arity := (C.isCodeFrom_code.getElem j (hcLen.symm ▸ hj)).1
  rw [hget]
  congr 1; congr 1
  refine Fintype.sum_equiv (finCongr har).symm _ _ fun k => ?_
  have hk2 : k.val < g.2.length := k.isLt.trans_eq har.symm
  simp only [finCongr_symm_apply, Fin.val_cast, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, k.isLt, ↓reduceDIte, Option.getD_some,
    List.getElem?_eq_getElem hk2, Option.elim_some]

/-- Sum of a mapped function over a sublist is at most the sum over the ambient list. -/
theorem sum_sublist_le_sum {α : Type*} (l₁ l₂ : List α) (h : l₁.Sublist l₂) (f : α → ℕ) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | slnil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega

/-- Structural invariants of `extractSparseForm x` when `sparseDepthTwoGuard c x` holds. -/
theorem extractSparseForm_invariants {c : ℕ} (x : Σ n, Circuit IntThreshold.signature n 1)
    (hg : sparseDepthTwoGuard c x) :
    (extractSparseForm x).n = x.1 ∧
    (extractSparseForm x).topDirect.length = x.1 ∧
    (∀ g ∈ (extractSparseForm x).bottomGates, g.weights.length = x.1) ∧
    ((extractSparseForm x).bottomGates.map fun g => g.weights.countP (· != 0)).sum ≤
      c * x.1 := by
  dsimp only [extractSparseForm, extractSparseFormRaw]
  set rawGates : List RawGate := x.2.code.1.map fun g => ((List.ofFn g.1.weight, g.1.bias), g.2)
  set outWire := x.2.code.2.getD 0 0
  by_cases hout : outWire < x.1
  · simp only [hout, ↓reduceIte, List.length_map, List.length_range, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.map_nil, List.sum_nil, Nat.zero_le, and_self]
  · simp only [hout, ↓reduceIte]
    refine ⟨trivial, length_aggWeightsForWire _ _, ?_, ?_⟩
    · intro g hg'
      obtain ⟨⟨⟨⟨w, b⟩, ins⟩, idx⟩, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hg').1
      exact length_aggWeightsForWire _ _
    · refine (sum_sublist_le_sum _ _ List.filter_sublist
          fun g : BottomGate => g.weights.countP (· != 0)).trans ?_
      have hfst := congrArg (List.map fun bg : RawGate => bg.2.length)
        (List.zipIdx_map_fst 0 rawGates)
      rw [List.map_map] at hfst
      have hcost : (rawGates.map fun bg => bg.2.length).sum =
          x.2.program.cost IntThreshold.Op.arity := by
        simp only [rawGates, List.map_map, Function.comp_def]
        exact sum_code_lengths_eq_cost x.2
      refine le_trans ?_ (hcost ▸ hg.2)
      rw [← congrArg List.sum hfst, List.map_map]
      refine List.sum_le_sum fun p _ => ?_
      rcases p with ⟨⟨⟨w, b⟩, ins⟩, idx⟩
      simp only [Function.comp_apply, rawGateToBottom]
      exact countP_aggWeights_le _ _

private theorem eval_extractSparseForm_input (n : ℕ) (outWire : ℕ) (hlt : outWire < n)
    (a : Fin n → Bool) (trace : List Bool) (htr : trace.getD outWire false = a ⟨outWire, hlt⟩) :
    decide ((0 : ℤ) < ∑ i : Fin n,
      ((List.range n).map fun v => if v == outWire then (1 : ℤ) else 0).getD i.val 0 *
        ((a i).toNat : ℤ)) = trace.getD outWire false := by
  rw [htr]
  have hsum : (∑ i : Fin n, (if i.val == outWire then (1 : ℤ) else 0) * ((a i).toNat : ℤ)) =
      ((a ⟨outWire, hlt⟩).toNat : ℤ) := by
    rw [Finset.sum_eq_single ⟨outWire, hlt⟩]
    · simp
    · intro i _ hne
      have hne' : i.val ≠ outWire := fun h => hne (Fin.ext h)
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hmap : (∑ i : Fin n,
      ((List.range n).map fun v => if v == outWire then (1 : ℤ) else 0).getD i.val 0 *
        ((a i).toNat : ℤ)) = ((a ⟨outWire, hlt⟩).toNat : ℤ) := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [List.getD_eq_getElem?_getD, i.isLt]
  rw [hmap]
  cases a ⟨outWire, hlt⟩ <;> decide

private theorem bottom_gate_wires_lt_n {n : ℕ} (C : Circuit IntThreshold.signature n 1)
    (hd : C.depth ≤ 2) {outWire j : ℕ}
    (htopIdx : outWire - n < C.size) (hadd : n + (outWire - n) = outWire)
    (hout_mem : outWire ∈ C.code.2) (hj : j < C.size)
    (hjIn : n + j ∈ (C.code.1[outWire - n]'(by rw [Circuit.length_code_fst]; exact htopIdx)).2) :
    ∀ u ∈ (C.code.1[j]'(by rw [Circuit.length_code_fst]; exact hj)).2, u < n := by
  have hcLen : C.code.1.length = C.size := Circuit.length_code_fst C
  have hdepthTop : (Circuit.rawDepthTable n C.code.1).getD outWire 0 ≤ 2 := by
    have hle : (Circuit.rawDepthTable n C.code.1).getD outWire 0 ≤
        Circuit.rawDepthCode n C.code := by
      rw [Circuit.rawDepthCode, ← List.foldl_map]
      exact List.mem_le_foldl_max (List.mem_map_of_mem hout_mem)
    exact hle.trans ((Circuit.rawDepthCode_code_eq_depth C).symm ▸ hd)
  have hcodeFrom := C.isCodeFrom_code
  have hjLt : n + j < n + (outWire - n) :=
    (hcodeFrom.getElem (outWire - n) (hcLen.symm ▸ htopIdx)).2 _ hjIn
  have hd_j : (Circuit.rawDepthTable n C.code.1).getD (n + j) 0 ≤ 1 := by
    have := Circuit.getD_rawDepthTable_wire_lt n C.code.1
      (g := outWire - n) (hcLen.symm ▸ htopIdx) hjIn hjLt
    rw [hadd] at this; omega
  intro u hu
  have hu_lt := (hcodeFrom.getElem j (hcLen.symm ▸ hj)).2 u hu
  have hd_u := Circuit.getD_rawDepthTable_wire_lt n C.code.1
    (g := j) (hcLen.symm ▸ hj) hu hu_lt
  by_contra hge
  have h1 := Circuit.one_le_getD_rawDepthTable_gate n C.code.1 (g := u - n) (by rw [hcLen]; omega)
  rw [show n + (u - n) = u by omega] at h1; omega

private theorem eval_extractSparseForm_bottom {n : ℕ} (C : Circuit IntThreshold.signature n 1)
    (a : Fin n → Bool) (hd : C.depth ≤ 2) {outWire j : ℕ}
    (htopIdx : outWire - n < C.size) (hadd : n + (outWire - n) = outWire)
    (hout_mem : outWire ∈ C.code.2) (hj : j < C.size)
    (hjIn : n + j ∈ (C.code.1[outWire - n]'(by rw [Circuit.length_code_fst]; exact htopIdx)).2)
    (tw : ℤ) :
    let trace := evalCode IntThreshold.interpretation false (List.ofFn a) C.code.1
    let bg := C.code.1[j]'(by rw [Circuit.length_code_fst]; exact hj)
    evalBottomGate ⟨tw, aggWeightsForWire n ((List.ofFn bg.1.weight).zip bg.2), bg.1.bias⟩ a =
      trace.getD (n + j) false := by
  intro trace bg
  have hcLen : C.code.1.length = C.size := Circuit.length_code_fst C
  have hbg_in : ∀ u ∈ bg.2, u < n :=
    bottom_gate_wires_lt_n C hd htopIdx hadd hout_mem hj hjIn
  have har_bg : (List.ofFn bg.1.weight).length = bg.2.length :=
    (List.length_ofFn (f := bg.1.weight)).trans
      (C.isCodeFrom_code.getElem j (hcLen.symm ▸ hj)).1.symm
  have hsumEq :
      (∑ i : Fin n, (aggWeightsForWire n ((List.ofFn bg.1.weight).zip bg.2)).getD i.val 0 *
        ((a i).toNat : ℤ)) =
      ∑ k : Fin bg.2.length, (List.ofFn bg.1.weight).getD k.val 0 *
        ((trace.getD (bg.2.getD k.val 0) false).toNat : ℤ) := by
    let f : ℕ → ℤ := fun u => if h : u < n then ((a ⟨u, h⟩).toNat : ℤ) else 0
    have hkey := sum_filter_key_mul ((List.ofFn bg.1.weight).zip bg.2) id Function.injective_id
      f f (fun _ _ => rfl) fun p hp => ⟨p.2, hbg_in p.2 (List.of_mem_zip hp).2, rfl⟩
    calc (∑ i : Fin n, (aggWeightsForWire n ((List.ofFn bg.1.weight).zip bg.2)).getD i.val 0 *
          ((a i).toNat : ℤ))
        = ∑ i : Fin n, ((((List.ofFn bg.1.weight).zip bg.2).filter fun p => p.2 == i.val).map
            Prod.fst).sum * f i.val := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [f]
          rw [getD_aggWeightsForWire _ i.isLt, dite_eq_left i.isLt]
      _ = ∑ i : Fin n, ((((List.ofFn bg.1.weight).zip bg.2).filter fun p =>
            p.2 == id i.val).map Prod.fst).sum * f i.val := rfl
      _ = ∑ k : Fin bg.2.length, (List.ofFn bg.1.weight).getD k.val 0 * f (bg.2.getD k.val 0) :=
          hkey.trans (sum_ofFn_mul_eq_zip (List.ofFn bg.1.weight) bg.2 har_bg f).symm
      _ = ∑ k : Fin bg.2.length, (List.ofFn bg.1.weight).getD k.val 0 *
            ((trace.getD (bg.2.getD k.val 0) false).toNat : ℤ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hlt_k : bg.2.getD k.val 0 < n := hbg_in _ (List.getD_mem 0 k.isLt)
          have htr_in := getD_evalCode_of_lt IntThreshold.interpretation false (List.ofFn a)
            C.code.1 (i := bg.2.getD k.val 0) (by rw [List.length_ofFn]; exact hlt_k)
          have hrhs : (List.ofFn a).getD (bg.2.getD k.val 0) false =
              a ⟨bg.2.getD k.val 0, hlt_k⟩ := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hlt_k,
              Option.getD_some]
          change _ = _ * ((trace.getD (bg.2.getD k.val 0) false).toNat : ℤ)
          dsimp only [f]
          rw [dite_eq_left hlt_k, htr_in, hrhs]
  rw [eval_gate_code_eq C a hj, evalBottomGate, hsumEq]

private theorem sum_filter_nonzero_topW {n : ℕ} (cands : List BottomGate) (a : Fin n → Bool) :
    ((cands.filter fun g => decide (g.topW ≠ 0)).map
      fun g => if evalBottomGate g a then g.topW else 0).sum =
      (cands.map fun g => if evalBottomGate g a then g.topW else 0).sum := by
  induction cands with
  | nil => rfl
  | cons g gs ih =>
    by_cases h0 : g.topW = 0
    · rw [List.filter_cons, ite_eq_right (fun hd => absurd h0 (of_decide_eq_true hd)),
        List.map_cons, List.sum_cons, h0, ite_self, zero_add, ih]
    · have h0' : decide (g.topW ≠ 0) = true := decide_eq_true h0
      simp only [List.filter_cons, h0', ↓reduceIte, List.map_cons, List.sum_cons, ih]

private theorem eval_extractSparseForm_gate_top {n m : ℕ} (w : List ℤ) (wires : List ℕ)
    (hlen : w.length = wires.length) (a : Fin n → Bool) (trace : List Bool)
    (htr_in : ∀ u < n, trace.getD u false = if h : u < n then a ⟨u, h⟩ else false)
    (hw : ∀ u ∈ wires, u < n ∨ ∃ j < m, u = n + j) :
    (∑ k : Fin wires.length, w.getD k.val 0 * ((trace.getD (wires.getD k.val 0) false).toNat : ℤ)) =
      (∑ i : Fin n, (aggWeightsForWire n (w.zip wires)).getD i.val 0 * ((a i).toNat : ℤ)) +
      (∑ j : Fin m, (((w.zip wires).filter fun p => p.2 == n + j.val).map Prod.fst).sum *
        ((trace.getD (n + j.val) false).toNat : ℤ)) := by
  have hsplit := split_top_wire_sum (n := n) (m := m) w wires hlen
    (fun i => if h : i < n then ((a ⟨i, h⟩).toNat : ℤ) else 0)
    (fun j => ((trace.getD (n + j) false).toNat : ℤ)) hw
  have hleft : (∑ k : Fin wires.length,
      w.getD k.val 0 * ((trace.getD (wires.getD k.val 0) false).toNat : ℤ)) =
      ∑ k : Fin wires.length, w.getD k.val 0 *
        (if wires.getD k.val 0 < n then
          if h : wires.getD k.val 0 < n then ((a ⟨wires.getD k.val 0, h⟩).toNat : ℤ) else 0
        else ((trace.getD (n + (wires.getD k.val 0 - n)) false).toNat : ℤ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hlk
    · rw [htr_in _ hlk, dite_eq_left hlk]
    · rw [Nat.add_sub_of_le (by omega)]
  rw [hleft, hsplit]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dite_eq_left i.isLt]

private theorem eval_extractSparseForm_gate_top_in (x : Σ n, Circuit IntThreshold.signature n 1)
    {outWire : ℕ} (htopIdx : outWire - x.1 < x.2.size) :
    let topGate := x.2.code.1[outWire - x.1]'(by rw [Circuit.length_code_fst]; exact htopIdx)
    ∀ u ∈ topGate.2, u < x.1 ∨ ∃ j < x.2.size, u = x.1 + j := by
  intro topGate u hu
  have hcLen : x.2.code.1.length = x.2.size := Circuit.length_code_fst x.2
  have hu_lt := (x.2.isCodeFrom_code.getElem (outWire - x.1) (hcLen.symm ▸ htopIdx)).2 u hu
  by_cases hun : u < x.1
  · exact Or.inl hun
  · exact Or.inr ⟨u - x.1, by omega, by omega⟩

private theorem eval_extractSparseForm_gate_sum (x : Σ n, Circuit IntThreshold.signature n 1)
    (hd : x.2.depth ≤ 2) (a : Fin x.1 → Bool) {outWire : ℕ}
    (htopIdx : outWire - x.1 < x.2.size) (hadd : x.1 + (outWire - x.1) = outWire)
    (hout_mem : outWire ∈ x.2.code.2) :
    let trace := evalCode IntThreshold.interpretation false (List.ofFn a) x.2.code.1
    let hcLen : x.2.code.1.length = x.2.size := Circuit.length_code_fst x.2
    let topGate := x.2.code.1[outWire - x.1]'(hcLen.symm ▸ htopIdx)
    let rawGates : List RawGate := x.2.code.1.map fun g => ((List.ofFn g.1.weight, g.1.bias), g.2)
    let topPairs := (List.ofFn topGate.1.weight).zip topGate.2
    let cands := rawGates.zipIdx.map fun (bg, idx) =>
      let tw := ((topPairs.filter fun q => q.2 == x.1 + idx).map Prod.fst).sum
      rawGateToBottom x.1 tw bg
    ((cands.filter fun g => decide (g.topW ≠ 0)).map
        fun g => if evalBottomGate g (fun i => a ⟨i.val, i.isLt⟩) then g.topW else 0).sum =
      ∑ j : Fin x.2.size, ((topPairs.filter fun p => p.2 == x.1 + j.val).map Prod.fst).sum *
        ((trace.getD (x.1 + j.val) false).toNat : ℤ) := by
  intro trace hcLen topGate rawGates topPairs cands
  rw [sum_filter_nonzero_topW, ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by
      simp only [cands, rawGates, List.length_map, List.length_zipIdx, List.length_ofFn, hcLen])
    fun j hj _ => ?_
  simp only [cands, rawGates, List.length_map, List.length_zipIdx, hcLen] at hj
  simp only [cands, rawGates, List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn,
    Nat.zero_add, rawGateToBottom]
  set tw := ((topPairs.filter fun q => q.2 == x.1 + j).map Prod.fst).sum
  by_cases htw : tw = 0
  · simp only [htw, ite_self, zero_mul]
  · have hjIn : x.1 + j ∈ topGate.2 := by
      by_contra hnot
      exact htw (aggWeightsForWire_eq_zero_of_not_mem _ fun hm => by
        obtain ⟨p, hp, hpEq⟩ := List.mem_map.mp hm
        exact hnot (hpEq ▸ (List.of_mem_zip hp).2))
    have heval := eval_extractSparseForm_bottom x.2 (fun i : Fin x.1 => a ⟨i.val, i.isLt⟩)
      hd htopIdx hadd hout_mem hj hjIn tw
    have htrEq : evalCode IntThreshold.interpretation false
        (List.ofFn fun i : Fin x.1 => a ⟨i.val, i.isLt⟩) x.2.code.1 = trace := by
      congr 2
    rw [heval, htrEq]
    cases trace.getD (x.1 + j) false <;> simp only [Bool.false_eq_true, ↓reduceIte,
      Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one]

private theorem evalSparseForm_eq_mk {F : SparseCircuitForm} {n : ℕ} (hn : F.n = n)
    (a : Fin n → Bool) :
    evalSparseForm F (fun i => a ⟨i.val, hn ▸ i.isLt⟩) =
      decide (F.topBias <
        (∑ i : Fin n, F.topDirect.getD i.val 0 * ((a i).toNat : ℤ)) +
        (F.bottomGates.map fun g =>
          if evalBottomGate g (fun i : Fin n => a ⟨i.val, i.isLt⟩)
          then g.topW else 0).sum) := by
  subst hn; rfl

private theorem eval_extractSparseForm_gate (x : Σ n, Circuit IntThreshold.signature n 1)
    (hd : x.2.depth ≤ 2) (a : Fin x.1 → Bool)
    (hnle : ¬ x.2.code.2.getD 0 0 < x.1) :
    evalSparseForm (extractSparseForm x) (fun i => a ⟨i.val, i.isLt⟩) =
      x.2.eval IntThreshold.interpretation a 0 := by
  let trace := evalCode IntThreshold.interpretation false (List.ofFn a) x.2.code.1
  rw [Circuit.eval_eq_getD x.2 IntThreshold.interpretation false a 0]
  have houtEq : (x.2.outputs 0).toNat = x.2.code.2.getD 0 0 := by
    simp only [Circuit.code, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dite_eq_left (by decide : 0 < 1), Option.getD_some]
    rfl
  rw [houtEq]
  set outWire := x.2.code.2.getD 0 0
  have hbound : outWire < x.1 + x.2.size := by rw [← houtEq]; exact (x.2.outputs 0).toNat_lt
  have htopIdx : outWire - x.1 < x.2.size := by omega
  have hadd : x.1 + (outWire - x.1) = outWire := by omega
  have hcLen : x.2.code.1.length = x.2.size := Circuit.length_code_fst x.2
  have htr := eval_gate_code_eq x.2 a htopIdx
  rw [hadd] at htr; rw [htr]
  set topGate := x.2.code.1[outWire - x.1]'(hcLen.symm ▸ htopIdx)
  have hrawTop : (x.2.code.1.map fun g => ((List.ofFn g.1.weight, g.1.bias), g.2)).getD
      (outWire - x.1) default = ((List.ofFn topGate.1.weight, topGate.1.bias), topGate.2) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (hcLen.symm ▸ htopIdx)]
    rfl
  have har_top : (List.ofFn topGate.1.weight).length = topGate.2.length :=
    (List.length_ofFn (f := topGate.1.weight)).trans
      (x.2.isCodeFrom_code.getElem (outWire - x.1) (hcLen.symm ▸ htopIdx)).1.symm
  have hfinEq := eval_extractSparseForm_gate_top (List.ofFn topGate.1.weight) topGate.2
    har_top a trace (fun u hu => by
      have hget := getD_evalCode_of_lt IntThreshold.interpretation false (List.ofFn a)
        x.2.code.1 (i := u) (by rw [List.length_ofFn]; exact hu)
      change trace.getD u false = _ at hget
      rw [hget, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hu,
        dite_eq_left hu, Option.getD_some])
    (eval_extractSparseForm_gate_top_in x htopIdx)
  have hout_mem : outWire ∈ x.2.code.2 := by rw [← houtEq]; simp [Circuit.code]
  have hsumG := eval_extractSparseForm_gate_sum x hd a htopIdx hadd hout_mem
  have hnle' : ¬ x.2.code.2.getD 0 0 < x.1 := hnle
  rw [evalSparseForm_eq_mk (n := x.1) rfl a, Bool.eq_iff_iff, decide_eq_true_eq,
    decide_eq_true_eq]
  dsimp only [extractSparseForm, extractSparseFormRaw]
  rw [ite_eq_right hnle', ite_eq_right hnle', ite_eq_right hnle',
    show x.2.code.2.getD 0 0 = outWire from rfl, hrawTop]
  dsimp only
  rw [hfinEq, hsumG]

/-- Semantic equivalence of `extractSparseForm` on any `Circuit IntThreshold.signature n 1`
with depth at most `2`. -/
theorem eval_extractSparseForm (x : Σ n, Circuit IntThreshold.signature n 1)
    (hd : x.2.depth ≤ 2) (a : Fin x.1 → Bool) :
    evalSparseForm (extractSparseForm x) (fun i => a ⟨i.val, i.isLt⟩) =
      x.2.eval IntThreshold.interpretation a 0 := by
  by_cases hlt : x.2.code.2.getD 0 0 < x.1
  · rw [Circuit.eval_eq_getD x.2 IntThreshold.interpretation false a 0]
    have houtEq : (x.2.outputs 0).toNat = x.2.code.2.getD 0 0 := by
      simp only [Circuit.code, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        dite_eq_left (by decide : 0 < 1), Option.getD_some]
      rfl
    rw [houtEq]
    set trace := evalCode IntThreshold.interpretation false (List.ofFn a) x.2.code.1
    have htr : trace.getD (x.2.code.2.getD 0 0) false = a ⟨x.2.code.2.getD 0 0, hlt⟩ := by
      have hget := getD_evalCode_of_lt IntThreshold.interpretation false (List.ofFn a)
        x.2.code.1 (i := x.2.code.2.getD 0 0) (by rw [List.length_ofFn]; exact hlt)
      change trace.getD (x.2.code.2.getD 0 0) false = _ at hget
      rw [hget, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hlt,
        Option.getD_some]
    have hdir : (extractSparseForm x).topDirect =
        (List.range x.1).map fun v => if v == x.2.code.2.getD 0 0 then (1 : ℤ) else 0 := by
      dsimp only [extractSparseForm, extractSparseFormRaw]; exact ite_eq_left hlt
    have hbias : (extractSparseForm x).topBias = 0 := by
      dsimp only [extractSparseForm, extractSparseFormRaw]; exact ite_eq_left hlt
    have hgates : (extractSparseForm x).bottomGates = [] := by
      dsimp only [extractSparseForm, extractSparseFormRaw]; exact ite_eq_left hlt
    rw [evalSparseForm_eq_mk (n := x.1) rfl a,
      ← eval_extractSparseForm_input x.1 _ hlt a trace htr, Bool.eq_iff_iff,
      decide_eq_true_eq, decide_eq_true_eq, hdir, hbias, hgates, List.map_nil, List.sum_nil,
      add_zero]
  · exact eval_extractSparseForm_gate x hd a hlt

private theorem computableInPolyTime_aggWeightsForWire :
    ComputableInPolyTime (fun p : ℕ × List (ℤ × ℕ) => aggWeightsForWire p.1 p.2)
      (encProd encUnary (encList (encProd encIntBin encNat))) (encList encIntBin) := by
  open ComputableInPolyTime in
  let encIn := encProd encUnary (encList (encProd encIntBin encNat))
  let encPair := encProd encIntBin encNat
  have hrange : ComputableInPolyTime (fun p : ℕ × List (ℤ × ℕ) => List.range p.1)
      encIn (encList encNat) :=
    range_binary' (fst encUnary (encList encPair))
  have hfilt : ComputableInPolyTime
      (fun q : (ℕ × List (ℤ × ℕ)) × ℕ => q.1.2.filter fun r => r.2 == q.2)
      (encProd encIn encNat) (encList encPair) :=
    filterWithInput (test := fun (q : (ℕ × List (ℤ × ℕ)) × ℕ) (r : ℤ × ℕ) => r.2 == q.2)
      ((fst encIn encNat).snd')
      ((snd (encProd encIn encNat) encPair).snd'.beq
        (snd encIn encNat |>.comp (fst (encProd encIn encNat) encPair)))
  have hsum : ComputableInPolyTime
      (fun q : (ℕ × List (ℤ × ℕ)) × ℕ =>
        ((q.1.2.filter fun r => r.2 == q.2).map Prod.fst).sum)
      (encProd encIn encNat) encIntBin :=
    intBin_sum.comp ((map (fst encIntBin encNat)).comp hfilt)
  exact mapWithInput hrange hsum

/-- Polynomial-time extraction of raw gate tuples from a threshold circuit. -/
theorem computableInPolyTime_rawGateList :
    ComputableInPolyTime
      (fun x : Σ n, Circuit IntThreshold.signature n 1 =>
        x.2.code.1.map fun g => ((List.ofFn g.1.weight, g.1.bias), g.2))
      (encIntThresholdCircuit 1)
      (encList (encProd (encProd (encList encIntBin) encIntBin) (encList encNat))) := by
  open ComputableInPolyTime in
  have hop : ComputableInPolyTime
      (fun op : IntThreshold.Op => (List.ofFn op.weight, op.bias))
      encIntThresholdOp (encProd (encList encIntBin) encIntBin) :=
    of_eq fun op => (encIntThresholdOp_apply op).symm
  have hac := Circuit.computableInPolyTime_arity_code (σ := IntThreshold.signature)
    encIntThresholdOp 1
  exact (map ((hop.comp (fst _ _)).prod (snd _ _))).comp hac.snd'.fst'

private theorem computableInPolyTime_extractTopW :
    let encRaw := encProd (encProd (encList encIntBin) encIntBin) (encList encNat)
    let encState := encProd (encIntThresholdCircuit 1) (encProd encRaw encUnary)
    ComputableInPolyTime
      (fun q : (Σ n, Circuit IntThreshold.signature n 1) × (RawGate × ℕ) =>
        ((((q.1.2.code.1.map fun g => ((List.ofFn g.1.weight, g.1.bias), g.2)).getD
              (q.1.2.code.2.getD 0 0 - q.1.1) default).1.1.zip
            ((q.1.2.code.1.map fun g => ((List.ofFn g.1.weight, g.1.bias), g.2)).getD
              (q.1.2.code.2.getD 0 0 - q.1.1) default).2 |>.filter
            fun r => r.2 == q.1.1 + q.2.2).map Prod.fst).sum)
      encState encIntBin := by
  open ComputableInPolyTime in
  let encRaw := encProd (encProd (encList encIntBin) encIntBin) (encList encNat)
  let encState := encProd (encIntThresholdCircuit 1) (encProd encRaw encUnary)
  let encPair := encProd encIntBin encNat
  have hac := Circuit.computableInPolyTime_arity_code (σ := IntThreshold.signature)
    encIntThresholdOp 1
  have hout := listGetD_binary (encA := encNat) (0 : ℕ) hac.snd'.snd' (const (0 : ℕ))
  have hnNat := unary_to_binary.comp hac.fst'
  have htopGate := listGetD_binary (encA := encRaw) (default : RawGate)
    computableInPolyTime_rawGateList (binary_sub' hout hnNat)
  have htopPairs := (zip encIntBin encNat).comp (htopGate.fst'.fst'.prod htopGate.snd')
  have hidx := binary_add' (hnNat.comp (fst (encIntThresholdCircuit 1) (encProd encRaw encUnary)))
    (unary_to_binary.comp (snd (encIntThresholdCircuit 1) (encProd encRaw encUnary)).snd')
  have htwFilt := filterWithInput
    (test := fun q (r : ℤ × ℕ) => r.2 == q.1.1 + q.2.2)
    (htopPairs.comp (fst (encIntThresholdCircuit 1) (encProd encRaw encUnary)))
    ((snd encState encPair).snd'.beq (hidx.comp (fst encState encPair)))
  exact (intBin_sum.comp ((map (fst encIntBin encNat)).comp htwFilt)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_extractGateBranch :
    ComputableInPolyTime
      (fun x : Σ n, Circuit IntThreshold.signature n 1 =>
        let rawGates : List RawGate :=
          x.2.code.1.map fun g => ((List.ofFn g.1.weight, g.1.bias), g.2)
        let topGate := rawGates.getD (x.2.code.2.getD 0 0 - x.1) default
        let topPairs := topGate.1.1.zip topGate.2
        let cands := rawGates.zipIdx.map fun p =>
          rawGateToBottom x.1 ((topPairs.filter fun q => q.2 == x.1 + p.2).map Prod.fst).sum p.1
        SparseCircuitForm.mk x.1 (aggWeightsForWire x.1 topPairs) topGate.1.2
          (cands.filter fun g => decide (g.topW ≠ 0)))
      (encIntThresholdCircuit 1) encSparseCircuitForm := by
  open ComputableInPolyTime in
  let encRaw := encProd (encProd (encList encIntBin) encIntBin) (encList encNat)
  let encState := encProd (encIntThresholdCircuit 1) (encProd encRaw encUnary)
  have hac := Circuit.computableInPolyTime_arity_code (σ := IntThreshold.signature)
    encIntThresholdOp 1
  have hraw := computableInPolyTime_rawGateList
  have hout := listGetD_binary (encA := encNat) (0 : ℕ) hac.snd'.snd' (const (0 : ℕ))
  have htopGate := listGetD_binary (encA := encRaw) (default : RawGate) hraw
    (binary_sub' hout (unary_to_binary.comp hac.fst'))
  have htopPairs := (zip encIntBin encNat).comp (htopGate.fst'.fst'.prod htopGate.snd')
  have htopDir := computableInPolyTime_aggWeightsForWire.comp (hac.fst'.prod htopPairs)
  have hbg := (snd (encIntThresholdCircuit 1) (encProd encRaw encUnary)).fst'
  have hw_bg : ComputableInPolyTime
      (fun q : (Σ n, Circuit IntThreshold.signature n 1) × (RawGate × ℕ) =>
        aggWeightsForWire q.1.1 (q.2.1.1.1.zip q.2.1.2))
      encState (encList encIntBin) :=
    computableInPolyTime_aggWeightsForWire.comp
      ((hac.fst'.comp (fst (encIntThresholdCircuit 1) (encProd encRaw encUnary))).prod
        ((zip encIntBin encNat).comp (hbg.fst'.fst'.prod hbg.snd')))
  have hcands := mapWithInput
    (f := fun (x : Σ n, Circuit IntThreshold.signature n 1) (p : RawGate × ℕ) =>
      let topPairs := ((x.2.code.1.map fun g => ((List.ofFn g.1.weight, g.1.bias), g.2)).getD
        (x.2.code.2.getD 0 0 - x.1) default).1.1.zip
        ((x.2.code.1.map fun g => ((List.ofFn g.1.weight, g.1.bias), g.2)).getD
          (x.2.code.2.getD 0 0 - x.1) default).2
      rawGateToBottom x.1 ((topPairs.filter fun q => q.2 == x.1 + p.2).map Prod.fst).sum p.1)
    ((zipIdx encRaw).comp hraw)
    (encBottomGate_mk_polyTime computableInPolyTime_extractTopW hw_bg hbg.fst'.snd')
  have hfiltCands := filterWithInput
    (test := fun _ (g : BottomGate) => decide (g.topW ≠ 0)) hcands
    (decide_ne (encBottomGate_topW_polyTime (snd (encIntThresholdCircuit 1) encBottomGate))
      (const (0 : ℤ)))
  exact encSparseCircuitForm_mk_polyTime hac.fst' htopDir htopGate.fst'.snd' hfiltCands

/-- Polynomial-time computability of `extractSparseForm`. -/
theorem computableInPolyTime_extractSparseForm :
    ComputableInPolyTime extractSparseForm (encIntThresholdCircuit 1) encSparseCircuitForm := by
  open ComputableInPolyTime in
  have hac := Circuit.computableInPolyTime_arity_code (σ := IntThreshold.signature)
    encIntThresholdOp 1
  have hout := listGetD_binary (encA := encNat) (0 : ℕ) hac.snd'.snd' (const (0 : ℕ))
  have hnNat := unary_to_binary.comp hac.fst'
  have hcond := binary_lt' hout hnNat
  have hrangeNat := range_binary' hac.fst'
  have hdir1 := mapWithInput
    (f := fun (x : Σ n, Circuit IntThreshold.signature n 1) (v : ℕ) =>
      if v == x.2.code.2.getD 0 0 then (1 : ℤ) else 0)
    hrangeNat
    (ComputableInPolyTime.ite ((snd _ _).beq (hout.comp (fst _ _)))
      (const (encOut := encIntBin) (1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ)))
  have hbranch1 := encSparseCircuitForm_mk_polyTime hac.fst' hdir1 (const (0 : ℤ))
    (const ([] : List BottomGate))
  exact (ComputableInPolyTime.ite hcond hbranch1 computableInPolyTime_extractGateBranch).of_enc_eq
    fun x => by
      dsimp only [extractSparseForm, extractSparseFormRaw, Function.comp_apply]
      by_cases h : x.2.code.2.getD 0 0 < x.1
      · rw [ite_eq_left (decide_eq_true h), ite_eq_left h, ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right (mt of_decide_eq_true h), ite_eq_right h, ite_eq_right h, ite_eq_right h]

/-! ### 2. Multi-Scale Pigeonhole and Two-Sort Variable Partition -/

/-- Base constant `B = 192 * max c 1`. -/
@[expose] def scaleBase (c : ℕ) : ℕ := 192 * max c 1

/-- Number of scale buckets `M = B ^ 2`. -/
@[expose] def scaleCount (c : ℕ) : ℕ := (scaleBase c) ^ 2

/-- Scale chunk size `Q j = 4 * M ^ j`. -/
@[expose] def scaleQ (c j : ℕ) : ℕ := 4 * (scaleCount c) ^ j

/-- Minimum variable threshold `N₀ = 64 * Q (M - 1)` above which the partition beats brute force.
-/
@[expose] def sparseThresholdN0 (c : ℕ) : ℕ := 64 * scaleQ c (scaleCount c - 1)

/-- Number of nonzero input weights in a bottom gate. -/
@[expose] def gateDeg (g : BottomGate) : ℕ := g.weights.countP (· != 0)

/-- Medium-degree gates at scale `j`: `Q j ≤ B * deg g` and `deg g < B * Q j`. -/
@[expose] def mediumGates (c j : ℕ) (gs : List BottomGate) : List BottomGate :=
  gs.filter fun g => decide (scaleQ c j ≤ scaleBase c * gateDeg g ∧
    gateDeg g < scaleBase c * scaleQ c j)

/-- Heavy-degree gates at scale `j`: `B * Q j ≤ deg g`. -/
@[expose] def heavyGates (c j : ℕ) (gs : List BottomGate) : List BottomGate :=
  gs.filter fun g => decide (scaleBase c * scaleQ c j ≤ gateDeg g)

/-- Light-degree gates at scale `j`: `B * deg g < Q j`. -/
@[expose] def lightGates (c j : ℕ) (gs : List BottomGate) : List BottomGate :=
  gs.filter fun g => decide (scaleBase c * gateDeg g < scaleQ c j)

/-- Total nonzero degree of medium gates at scale `j`. -/
@[expose] def mediumWeight (c j : ℕ) (gs : List BottomGate) : ℕ :=
  ((mediumGates c j gs).map gateDeg).sum

/-- Scale index `j < scaleCount c` minimizing `mediumWeight c j gs`. -/
@[expose] def bestScale (c : ℕ) (gs : List BottomGate) : ℕ :=
  let weights := (List.range (scaleCount c)).map fun j => (j, mediumWeight c j gs)
  (weights.foldl (fun best p => if p.2 < best.2 then p else best) (0, mediumWeight c 0 gs)).1

/-- Deterministic IPS13 `(L, R, F)` variable partition and crossing-gate split. -/
@[expose] def computePartition (c : ℕ) (F : SparseCircuitForm) : SparsePartition :=
  let j := bestScale c F.bottomGates
  let s := F.n / scaleQ c j
  let light := lightGates c j F.bottomGates
  let costL (v : ℕ) : ℕ :=
    ((light.filter fun g => g.weights.getD v 0 != 0).map gateDeg).sum
  let sortedL := (List.range F.n).mergeSort fun a b => decide (costL a ≤ costL b)
  let leftVars := sortedL.take s
  let restVars := (List.range F.n).filter fun v => !(leftVars.contains v)
  let touchedL := light.filter fun g => leftVars.any fun v => g.weights.getD v 0 != 0
  let costR (v : ℕ) : ℕ := (touchedL.filter fun g => g.weights.getD v 0 != 0).length
  let sortedR := restVars.mergeSort fun a b => decide (costR a ≤ costR b)
  let rightVars := sortedR.take s
  let freeVars := (List.range F.n).filter fun v =>
    !(leftVars.contains v) && !(rightVars.contains v)
  let touchesL (g : BottomGate) : Bool := leftVars.any fun v => g.weights.getD v 0 != 0
  let touchesR (g : BottomGate) : Bool := rightVars.any fun v => g.weights.getD v 0 != 0
  let crossing := F.bottomGates.filter fun g => touchesL g && touchesR g
  let leftOnly := F.bottomGates.filter fun g => touchesL g && !touchesR g
  let rightOnly := F.bottomGates.filter fun g => !touchesL g
  ⟨F, leftVars, rightVars, freeVars, crossing, leftOnly, rightOnly, s⟩

private theorem one_le_scaleCount (c : ℕ) : 1 ≤ scaleCount c := by
  have hb : 192 ≤ scaleBase c := by dsimp only [scaleBase]; have := le_max_right c 1; omega
  dsimp only [scaleCount]; nlinarith

private theorem four_le_scaleQ (c j : ℕ) : 4 ≤ scaleQ c j := by
  have hm := one_le_scaleCount c
  have hp := Nat.one_le_pow j (scaleCount c) (by omega)
  dsimp only [scaleQ]; omega

private theorem scaleQ_mono {c j k : ℕ} (hjk : j ≤ k) : scaleQ c j ≤ scaleQ c k := by
  dsimp only [scaleQ]
  exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (one_le_scaleCount c) hjk)

private theorem sum_filter_swap {α : Type*} (js : List ℕ) (gs : List α)
    (P : ℕ → α → Bool) (w : α → ℕ) :
    (js.map fun j => ((gs.filter (P j)).map w).sum).sum =
      (gs.map fun g => w g * js.countP fun j => P j g).sum := by
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons, Nat.mul_add]
    rw [add_comm ((gs.filter (P j)).map w).sum, List.sum_map_add]
    congr 1; clear ih
    induction gs with
    | nil => simp
    | cons g gs ihg =>
      cases h : P j g
      · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, mul_zero,
          List.map_cons, List.sum_cons, zero_add, ihg]
      · simp only [List.filter_cons, h, ↓reduceIte, mul_one, List.map_cons, List.sum_cons, ihg]

private theorem medium_pred_disjoint (c : ℕ) (g : BottomGate) {j₁ j₂ : ℕ} (hlt : j₁ < j₂)
    (h1 : scaleQ c j₁ ≤ scaleBase c * gateDeg g ∧ gateDeg g < scaleBase c * scaleQ c j₁) :
    ¬ (scaleQ c j₂ ≤ scaleBase c * gateDeg g ∧ gateDeg g < scaleBase c * scaleQ c j₂) := by
  intro h2
  have hq : scaleBase c * scaleBase c * scaleQ c j₁ = scaleQ c (j₁ + 1) := by
    dsimp only [scaleQ, scaleCount]; rw [pow_succ]; ring
  have hlt' : scaleBase c * gateDeg g < scaleQ c (j₁ + 1) := by
    rw [← hq, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left h1.2 (by dsimp only [scaleBase]; omega)
  have hle : scaleQ c (j₁ + 1) ≤ scaleQ c j₂ := scaleQ_mono hlt
  omega

private theorem countP_pairwise_disjoint {α : Type*} (l : List α) (P : α → Bool)
    (hnd : l.Pairwise fun a b => P a = true → P b = false) :
    l.countP P ≤ 1 := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.pairwise_cons] at hnd
    cases ha : P a
    · simp only [List.countP_cons, ha, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih hnd.2
    · have hzero : xs.countP P = 0 := List.countP_eq_zero.mpr fun b hb => by
        simp only [hnd.1 b hb ha, Bool.false_eq_true, not_false_eq_true]
      simp only [List.countP_cons, ha, ↓reduceIte, hzero, zero_add, le_refl]

private theorem foldl_argmin_inv (w : ℕ → ℕ) (limit : ℕ) :
    ∀ (l : List ℕ) (init : ℕ × ℕ),
      (init.1 < limit ∧ init.2 = w init.1) →
      (∀ j ∈ l, j < limit) →
      let res := (l.map fun j => (j, w j)).foldl
        (fun best p => if p.2 < best.2 then p else best) init
      res.1 < limit ∧ res.2 = w res.1 ∧ res.2 ≤ init.2 ∧ ∀ j ∈ l, res.2 ≤ w j := by
  intro l
  induction l with
  | nil => intro init hi _; exact ⟨hi.1, hi.2, le_rfl, fun _ hp => by simp at hp⟩
  | cons q qs ih =>
    intro init hi hmem
    have hq : q < limit := hmem q (List.mem_cons_self ..)
    have hqs : ∀ j ∈ qs, j < limit := fun j hj => hmem j (List.mem_cons_of_mem _ hj)
    by_cases hlt : w q < init.2
    · have ih' := ih (q, w q) ⟨hq, rfl⟩ hqs
      simp only [List.map_cons, List.foldl_cons, hlt, ↓reduceIte]
      refine ⟨ih'.1, ih'.2.1, ih'.2.2.1.trans hlt.le, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact ih'.2.2.1
      · exact ih'.2.2.2 j hj'
    · have ih' := ih init hi hqs
      simp only [List.map_cons, List.foldl_cons, hlt, ↓reduceIte]
      refine ⟨ih'.1, ih'.2.1, ih'.2.2.1, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact ih'.2.2.1.trans (by omega)
      · exact ih'.2.2.2 j hj'

private theorem bestScale_spec (c : ℕ) (gs : List BottomGate) :
    bestScale c gs < scaleCount c ∧
    scaleCount c * mediumWeight c (bestScale c gs) gs ≤ (gs.map gateDeg).sum := by
  have hres := foldl_argmin_inv (fun j => mediumWeight c j gs) (scaleCount c)
    (List.range (scaleCount c)) (0, mediumWeight c 0 gs) ⟨one_le_scaleCount c, rfl⟩
    fun _ hj => List.mem_range.mp hj
  have hsum_le : scaleCount c * mediumWeight c (bestScale c gs) gs ≤
      ((List.range (scaleCount c)).map fun j => mediumWeight c j gs).sum := by
    have hconst : scaleCount c * mediumWeight c (bestScale c gs) gs =
        ((List.range (scaleCount c)).map fun _ => mediumWeight c (bestScale c gs) gs).sum := by
      simp [List.length_range]
    rw [hconst]
    refine List.sum_le_sum fun j hj => ?_
    dsimp only [bestScale]
    rw [← hres.2.1]
    exact hres.2.2.2 j hj
  have hswap : ((List.range (scaleCount c)).map fun j => mediumWeight c j gs).sum ≤
      (gs.map gateDeg).sum := by
    simp only [mediumWeight, mediumGates]
    rw [sum_filter_swap]
    refine List.sum_le_sum fun g _ => ?_
    have hpw : (List.range (scaleCount c)).Pairwise fun j₁ j₂ =>
        decide (scaleQ c j₁ ≤ scaleBase c * gateDeg g ∧
          gateDeg g < scaleBase c * scaleQ c j₁) = true →
        decide (scaleQ c j₂ ≤ scaleBase c * gateDeg g ∧
          gateDeg g < scaleBase c * scaleQ c j₂) = false :=
      List.pairwise_lt_range.imp fun hab ha =>
        decide_eq_false (medium_pred_disjoint c g hab (of_decide_eq_true ha))
    have hle := countP_pairwise_disjoint _ _ hpw
    exact (Nat.mul_le_mul_left (gateDeg g) hle).trans_eq (mul_one _)
  exact ⟨hres.1, hsum_le.trans hswap⟩

private theorem sum_take_mul_length_aux {α : Type*} (f : α → ℕ) (l₁ l₂ : List α)
    (hle : ∀ a ∈ l₁, ∀ b ∈ l₂, f a ≤ f b) :
    (l₁.map f).sum * l₂.length ≤ l₁.length * (l₂.map f).sum := by
  induction l₁ with
  | nil => simp
  | cons a xs ih =>
    have hxs := ih fun x hx b hb => hle x (List.mem_cons_of_mem _ hx) b hb
    have ha : f a * l₂.length ≤ (l₂.map f).sum :=
      (by simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm] :
        f a * l₂.length = (l₂.map fun _ => f a).sum).trans_le
        (List.sum_le_sum fun b hb => hle a (List.mem_cons_self ..) b hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

private theorem sum_take_mul_length_le {α : Type*} (f : α → ℕ) {xs : List α}
    (hpw : xs.Pairwise fun a b => f a ≤ f b) (s : ℕ) (hs : s ≤ xs.length) :
    ((xs.take s).map f).sum * xs.length ≤ s * (xs.map f).sum := by
  have hsplit : xs.take s ++ xs.drop s = xs := List.take_append_drop s xs
  have hpw' := hpw
  rw [← hsplit, List.pairwise_append] at hpw'
  have haux := sum_take_mul_length_aux f (xs.take s) (xs.drop s) hpw'.2.2
  have hlen_t : (xs.take s).length = s := List.length_take_of_le hs
  have hlen_sum : xs.length = s + (xs.drop s).length := by
    conv_lhs => rw [← hsplit]
    rw [List.length_append, hlen_t]
  have hsum_xs : (xs.map f).sum = ((xs.take s).map f).sum + ((xs.drop s).map f).sum := by
    conv_lhs => rw [← hsplit]
    rw [List.map_append, List.sum_append]
  rw [hlen_t] at haux
  rw [hlen_sum, hsum_xs]
  nlinarith

private theorem countP_range_getD_ne (n : ℕ) (g : BottomGate) (hw : g.weights.length = n) :
    (List.range n).countP (fun v => g.weights.getD v 0 != 0) = gateDeg g := by
  change (List.range n).countP ((· != 0) ∘ fun v => g.weights.getD v 0) = gateDeg g
  rw [gateDeg, ← List.countP_map]
  congr 1
  refine List.ext_getElem (by simp [hw]) fun i hi _ => ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ (by omega : i < g.weights.length)

private theorem sum_costL_all (n : ℕ) (gs : List BottomGate) (hw : ∀ g ∈ gs, g.weights.length = n) :
    ((List.range n).map fun v =>
      ((gs.filter fun g => g.weights.getD v 0 != 0).map gateDeg).sum).sum =
      (gs.map fun g => gateDeg g * gateDeg g).sum := by
  rw [sum_filter_swap]
  refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
  rw [countP_range_getD_ne n g (hw g hg)]

private theorem sum_costR_all (n : ℕ) (gs : List BottomGate) (hw : ∀ g ∈ gs, g.weights.length = n) :
    ((List.range n).map fun v => (gs.filter fun g => g.weights.getD v 0 != 0).length).sum =
      (gs.map gateDeg).sum := by
  have h := sum_filter_swap (List.range n) gs (fun v g => g.weights.getD v 0 != 0) (fun _ => 1)
  have h1 : ∀ l : List BottomGate, (l.map fun _ => 1).sum = l.length := fun l => by simp
  simp only [h1] at h
  rw [h]
  refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
  rw [one_mul, countP_range_getD_ne n g (hw g hg)]

private theorem pairwise_mergeSort_le {α : Type*} (f : α → ℕ) (xs : List α) :
    (xs.mergeSort fun a b => decide (f a ≤ f b)).Pairwise fun a b => f a ≤ f b := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (f a ≤ f b))
    (fun a b c hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab)
      (of_decide_eq_true hbc)))
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Nat.le_total _ _) xs
  simpa only [decide_eq_true_eq] using h

private theorem scale_s_bounds (c : ℕ) (F : SparseCircuitForm) (hn0 : sparseThresholdN0 c ≤ F.n) :
    let j := bestScale c F.bottomGates
    let s := F.n / scaleQ c j
    64 ≤ s ∧ 4 * s ≤ F.n ∧ scaleQ c j * s ≤ F.n ∧ F.n < scaleQ c j * (s + 1) := by
  intro j s
  have hj_lt := (bestScale_spec c F.bottomGates).1
  have hqj_le : scaleQ c j ≤ scaleQ c (scaleCount c - 1) := scaleQ_mono (by omega)
  have hq_pos : 0 < scaleQ c j := by have := four_le_scaleQ c j; omega
  have hns_le : scaleQ c j * s ≤ F.n := Nat.mul_div_le F.n (scaleQ c j)
  have hns_lt : F.n < scaleQ c j * (s + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have hdiv : scaleQ c j * s + F.n % scaleQ c j = F.n := Nat.div_add_mod F.n (scaleQ c j)
    have hmod := Nat.mod_lt F.n hq_pos
    omega
  have hs64 : 64 ≤ s := by
    have h1 : 64 * scaleQ c j ≤ F.n :=
      (Nat.mul_le_mul_left 64 hqj_le).trans (by dsimp only [sparseThresholdN0] at hn0; exact hn0)
    exact (Nat.le_div_iff_mul_le hq_pos).mpr h1
  have h4s : 4 * s ≤ F.n := (Nat.mul_le_mul_right s (four_le_scaleQ c j)).trans hns_le
  exact ⟨hs64, h4s, hns_le, hns_lt⟩

private theorem heavy_gates_bound (c : ℕ) (F : SparseCircuitForm)
    (htot : (F.bottomGates.map gateDeg).sum ≤ c * F.n)
    (hn0 : sparseThresholdN0 c ≤ F.n) :
    96 * (heavyGates c (bestScale c F.bottomGates) F.bottomGates).length ≤
      F.n / scaleQ c (bestScale c F.bottomGates) := by
  set j := bestScale c F.bottomGates
  set s := F.n / scaleQ c j
  obtain ⟨hs64, _, _, hns_lt⟩ := scale_s_bounds c F hn0
  have hs64' : 64 ≤ s := hs64
  have hns_lt' : F.n < scaleQ c j * (s + 1) := hns_lt
  have htot' : (F.bottomGates.map gateDeg).sum ≤ max c 1 * F.n :=
    htot.trans (Nat.mul_le_mul_right F.n (le_max_left c 1))
  have hmaxPos : 0 < max c 1 := lt_of_lt_of_le (by decide) (le_max_right c 1)
  have hq_pos : 0 < scaleQ c j := by have := four_le_scaleQ c j; omega
  have hmul : scaleBase c * scaleQ c j * (heavyGates c j F.bottomGates).length ≤
      ((heavyGates c j F.bottomGates).map gateDeg).sum := by
    have : scaleBase c * scaleQ c j * (heavyGates c j F.bottomGates).length =
        ((heavyGates c j F.bottomGates).map fun _ => scaleBase c * scaleQ c j).sum := by
      simp [mul_comm]
    rw [this]
    exact List.sum_le_sum fun g hg => of_decide_eq_true (List.mem_filter.mp hg).2
  have hsub := sum_sublist_le_sum (heavyGates c j F.bottomGates) F.bottomGates
    List.filter_sublist gateDeg
  have h1 : max c 1 * (192 * scaleQ c j * (heavyGates c j F.bottomGates).length) ≤
      max c 1 * F.n := by
    have := hmul.trans (hsub.trans htot')
    dsimp only [scaleBase] at this; linarith
  have h2 : 192 * scaleQ c j * (heavyGates c j F.bottomGates).length ≤ F.n :=
    Nat.le_of_mul_le_mul_left h1 hmaxPos
  have h96 : 96 * (heavyGates c j F.bottomGates).length * (2 * scaleQ c j) <
      s * (2 * scaleQ c j) := by
    have : s + 1 ≤ 2 * s := by omega
    nlinarith
  exact (Nat.lt_of_mul_lt_mul_right h96).le

private theorem medium_gates_bound (c : ℕ) (F : SparseCircuitForm)
    (htot : (F.bottomGates.map gateDeg).sum ≤ c * F.n)
    (hn0 : sparseThresholdN0 c ≤ F.n) :
    96 * (mediumGates c (bestScale c F.bottomGates) F.bottomGates).length ≤
      F.n / scaleQ c (bestScale c F.bottomGates) := by
  set j := bestScale c F.bottomGates
  set s := F.n / scaleQ c j
  obtain ⟨hs64, _, _, hns_lt⟩ := scale_s_bounds c F hn0
  have hs64' : 64 ≤ s := hs64
  have hns_lt' : F.n < scaleQ c j * (s + 1) := hns_lt
  have hmed_sum := (bestScale_spec c F.bottomGates).2
  have htot' : (F.bottomGates.map gateDeg).sum ≤ max c 1 * F.n :=
    htot.trans (Nat.mul_le_mul_right F.n (le_max_left c 1))
  have hmaxPos : 0 < max c 1 := lt_of_lt_of_le (by decide) (le_max_right c 1)
  have hq_pos : 0 < scaleQ c j := by have := four_le_scaleQ c j; omega
  have hmul : scaleQ c j * (mediumGates c j F.bottomGates).length ≤
      scaleBase c * mediumWeight c j F.bottomGates := by
    have : scaleQ c j * (mediumGates c j F.bottomGates).length =
        ((mediumGates c j F.bottomGates).map fun _ => scaleQ c j).sum := by
      simp [mul_comm]
    rw [this, mediumWeight, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun g hg => (of_decide_eq_true (List.mem_filter.mp hg).2).1
  have h1 : max c 1 * (192 * scaleQ c j * (mediumGates c j F.bottomGates).length) ≤
      max c 1 * F.n := by
    have hsq : scaleBase c * scaleQ c j * (mediumGates c j F.bottomGates).length ≤
        scaleCount c * mediumWeight c j F.bottomGates := by
      dsimp only [scaleCount]; rw [sq, mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left _ hmul
    have htot'' := hsq.trans (hmed_sum.trans htot')
    dsimp only [scaleBase] at htot''; linarith
  have h2 : 192 * scaleQ c j * (mediumGates c j F.bottomGates).length ≤ F.n :=
    Nat.le_of_mul_le_mul_left h1 hmaxPos
  have h96 : 96 * (mediumGates c j F.bottomGates).length * (2 * scaleQ c j) <
      s * (2 * scaleQ c j) := by
    have : s + 1 ≤ 2 * s := by omega
    nlinarith
  exact (Nat.lt_of_mul_lt_mul_right h96).le

private theorem heavy_and_medium_bounds (c : ℕ) (F : SparseCircuitForm)
    (htot : (F.bottomGates.map gateDeg).sum ≤ c * F.n)
    (hn0 : sparseThresholdN0 c ≤ F.n) :
    let j := bestScale c F.bottomGates
    let s := F.n / scaleQ c j
    96 * (heavyGates c j F.bottomGates).length ≤ s ∧
    96 * (mediumGates c j F.bottomGates).length ≤ s :=
  ⟨heavy_gates_bound c F htot hn0, medium_gates_bound c F htot hn0⟩

private theorem filter_any_sum_le (vars : List ℕ) (gs : List BottomGate) (w : BottomGate → ℕ) :
    ((gs.filter fun g => vars.any fun v => g.weights.getD v 0 != 0).map w).sum ≤
      (gs.map fun g => w g * vars.countP fun v => g.weights.getD v 0 != 0).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    by_cases ha : vars.any fun v => g.weights.getD v 0 != 0
    · have hpos : 1 ≤ vars.countP fun v => g.weights.getD v 0 != 0 :=
        Nat.pos_of_ne_zero fun hz => by
          have hcp := List.countP_eq_zero.mp hz
          obtain ⟨v, hv, hnz⟩ := List.any_eq_true.mp ha
          exact absurd hnz (hcp v hv)
      simp only [List.filter_cons, ha, ↓reduceIte, List.map_cons, List.sum_cons]
      nlinarith
    · simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons]
      omega

private theorem light_costL_all (c : ℕ) (F : SparseCircuitForm)
    (hw : ∀ g ∈ F.bottomGates, g.weights.length = F.n)
    (htot : (F.bottomGates.map gateDeg).sum ≤ c * F.n) :
    let j := bestScale c F.bottomGates
    let light := lightGates c j F.bottomGates
    let costL (v : ℕ) := ((light.filter fun g => g.weights.getD v 0 != 0).map gateDeg).sum
    192 * ((List.range F.n).map costL).sum ≤ scaleQ c j * F.n := by
  intro j light costL
  rw [sum_costL_all F.n light fun g hg => hw g (List.mem_filter.mp hg).1]
  have hmul : scaleBase c * (light.map fun g => gateDeg g * gateDeg g).sum ≤
      scaleQ c j * (light.map gateDeg).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun g hg => ?_
    have hlt : scaleBase c * gateDeg g < scaleQ c j :=
      of_decide_eq_true (List.mem_filter.mp hg).2
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right (gateDeg g) hlt.le
  have hsub : (light.map gateDeg).sum ≤ (F.bottomGates.map gateDeg).sum :=
    sum_sublist_le_sum _ _ List.filter_sublist gateDeg
  have htot' : (F.bottomGates.map gateDeg).sum ≤ max c 1 * F.n :=
    htot.trans (Nat.mul_le_mul_right F.n (le_max_left c 1))
  have hmax : max c 1 * (192 * (light.map fun g => gateDeg g * gateDeg g).sum) ≤
      max c 1 * (scaleQ c j * F.n) := by
    have hmul' : 192 * max c 1 * (light.map fun g => gateDeg g * gateDeg g).sum ≤
        scaleQ c j * (light.map gateDeg).sum := hmul
    have h1 := hmul'.trans (Nat.mul_le_mul_left _ (hsub.trans htot'))
    nlinarith
  exact Nat.le_of_mul_le_mul_left hmax (lt_of_lt_of_le (by decide) (le_max_right c 1))

private theorem light_left_bound (c : ℕ) (F : SparseCircuitForm)
    (hw : ∀ g ∈ F.bottomGates, g.weights.length = F.n)
    (htot : (F.bottomGates.map gateDeg).sum ≤ c * F.n)
    (hn0 : sparseThresholdN0 c ≤ F.n) :
    let P := computePartition c F
    let light := lightGates c (bestScale c F.bottomGates) F.bottomGates
    let touchedL := light.filter fun g => P.leftVars.any fun v => g.weights.getD v 0 != 0
    192 * (touchedL.map gateDeg).sum ≤ F.n := by
  intro P light touchedL
  set j := bestScale c F.bottomGates
  set s := F.n / scaleQ c j
  obtain ⟨hs64, h4s, hns_le, _⟩ := scale_s_bounds c F hn0
  have hns_le' : scaleQ c j * s ≤ F.n := hns_le
  have hn_pos : 0 < F.n := by omega
  have hs_le_n : s ≤ F.n := Nat.div_le_self F.n _
  let costL (v : ℕ) : ℕ :=
    ((light.filter fun g => g.weights.getD v 0 != 0).map gateDeg).sum
  have hcostL_all := light_costL_all c F hw htot
  let sortedL := (List.range F.n).mergeSort fun a b => decide (costL a ≤ costL b)
  have hpermL : sortedL.Perm (List.range F.n) := List.mergeSort_perm (List.range F.n) _
  have hlenL : sortedL.length = F.n := by rw [hpermL.length_eq, List.length_range]
  have havgL := sum_take_mul_length_le costL (pairwise_mergeSort_le costL (List.range F.n))
    s (hlenL.symm ▸ hs_le_n)
  rw [hlenL] at havgL
  have hL_sum : 192 * ((sortedL.take s).map costL).sum ≤ F.n := by
    have hmul : 192 * ((sortedL.take s).map costL).sum * F.n ≤ F.n * F.n := by
      calc 192 * ((sortedL.take s).map costL).sum * F.n
          = 192 * (((sortedL.take s).map costL).sum * F.n) := by ring
        _ ≤ 192 * (s * ((List.range F.n).map costL).sum) := by
            rw [← (hpermL.map costL).sum_eq]
            exact Nat.mul_le_mul_left 192 havgL
        _ = s * (192 * ((List.range F.n).map costL).sum) := by ring
        _ ≤ s * (scaleQ c j * F.n) := Nat.mul_le_mul_left s hcostL_all
        _ = (scaleQ c j * s) * F.n := by ring
        _ ≤ F.n * F.n := Nat.mul_le_mul_right F.n hns_le'
    exact Nat.le_of_mul_le_mul_right hmul hn_pos
  have hle : (touchedL.map gateDeg).sum ≤ (P.leftVars.map costL).sum := by
    have hswap := sum_filter_swap P.leftVars light (fun v g => g.weights.getD v 0 != 0) gateDeg
    dsimp only [costL]; rw [hswap]
    exact filter_any_sum_le P.leftVars light gateDeg
  exact (Nat.mul_le_mul_left 192 hle).trans hL_sum

private theorem perm_left_rest (n : ℕ) (L : List ℕ) (hndL : L.Nodup)
    (hsubL : ∀ v ∈ L, v ∈ List.range n) :
    (L ++ (List.range n).filter fun v => !(L.contains v)).Perm (List.range n) := by
  have hpart := List.filter_append_perm (fun v => L.contains v) (List.range n)
  have hlf : ((List.range n).filter fun v => L.contains v).Perm L := by
    refine List.perm_of_nodup_nodup_toFinset_eq (List.Nodup.filter _ List.nodup_range) hndL ?_
    ext v; simp only [List.mem_toFinset, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsubL v h, h⟩⟩
  exact (hlf.symm.append_right _).trans hpart

private theorem partition_vars_perm (c : ℕ) (F : SparseCircuitForm)
    (h4s : 4 * (F.n / scaleQ c (bestScale c F.bottomGates)) ≤ F.n) :
    let P := computePartition c F
    P.leftVars.Nodup ∧ P.rightVars.Nodup ∧ P.freeVars.Nodup ∧
    P.leftVars.length = P.scaleS ∧ P.rightVars.length = P.scaleS ∧
    P.freeVars.length = F.n - 2 * P.scaleS ∧
    (P.leftVars ++ P.rightVars ++ P.freeVars).Perm (List.range F.n) := by
  intro P
  set s := F.n / scaleQ c (bestScale c F.bottomGates)
  have hs_le : s ≤ F.n := by omega
  let light := lightGates c (bestScale c F.bottomGates) F.bottomGates
  let costL (v : ℕ) := ((light.filter fun g => g.weights.getD v 0 != 0).map gateDeg).sum
  have hpermL : ((List.range F.n).mergeSort fun a b => decide (costL a ≤ costL b)).Perm
      (List.range F.n) := List.mergeSort_perm (List.range F.n) _
  have hndL : P.leftVars.Nodup := (hpermL.nodup_iff.mpr List.nodup_range).take
  have hlenL : P.leftVars.length = s :=
    List.length_take_of_le (by rw [hpermL.length_eq, List.length_range]; exact hs_le)
  have hsubL : ∀ v ∈ P.leftVars, v ∈ List.range F.n := fun v hv =>
    hpermL.subset (List.take_subset s _ hv)
  let restVars := (List.range F.n).filter fun v => !(P.leftVars.contains v)
  have hrest_perm := perm_left_rest F.n P.leftVars hndL hsubL
  let touchedL := light.filter fun g => P.leftVars.any fun v => g.weights.getD v 0 != 0
  let costR (v : ℕ) := (touchedL.filter fun g => g.weights.getD v 0 != 0).length
  have hpermR : (restVars.mergeSort fun a b => decide (costR a ≤ costR b)).Perm restVars :=
    List.mergeSort_perm restVars _
  have hndR : P.rightVars.Nodup :=
    (hpermR.nodup_iff.mpr (List.Nodup.filter _ List.nodup_range)).take
  have hlen_rest : restVars.length = F.n - s := Nat.eq_sub_of_add_eq'
    (by rw [← hlenL, ← List.length_append, hrest_perm.length_eq, List.length_range])
  have hlenR : P.rightVars.length = s := by
    change ((restVars.mergeSort fun a b => decide (costR a ≤ costR b)).take s).length = s
    exact List.length_take_of_le (by rw [hpermR.length_eq, hlen_rest]; omega)
  have hsubR : ∀ v ∈ P.rightVars, v ∈ restVars := fun v hv =>
    hpermR.subset (List.take_subset s _ hv)
  have hdisjLR : ∀ v ∈ P.leftVars, v ∉ P.rightVars := fun v hvL hvR => by
    have hmem := (List.mem_filter.mp (hsubR v hvR)).2
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hmem
    exact hmem hvL
  have hpermF : (P.leftVars ++ P.rightVars ++ P.freeVars).Perm (List.range F.n) := by
    have hpart := List.filter_append_perm
      (fun v => P.leftVars.contains v || P.rightVars.contains v) (List.range F.n)
    have hlr : ((List.range F.n).filter
        fun v => P.leftVars.contains v || P.rightVars.contains v).Perm
        (P.leftVars ++ P.rightVars) := by
      refine List.perm_of_nodup_nodup_toFinset_eq (List.Nodup.filter _ List.nodup_range)
        (List.nodup_append.mpr ⟨hndL, hndR, fun a ha b hb hab => hdisjLR a ha (hab ▸ hb)⟩) ?_
      ext v; simp only [List.mem_toFinset, List.mem_filter, List.mem_append, Bool.or_eq_true,
        List.contains_eq_mem, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => h.elim (fun hL => ⟨hsubL v hL, Or.inl hL⟩)
        fun hR => ⟨(List.mem_filter.mp (hsubR v hR)).1, Or.inr hR⟩⟩
    have hfilt_eq : (List.range F.n).filter
        (fun v => !(P.leftVars.contains v || P.rightVars.contains v)) = P.freeVars :=
      List.filter_congr fun v _ => Bool.not_or _ _
    exact hfilt_eq ▸ (hlr.symm.append_right _).trans hpart
  have hlenF : P.freeVars.length = F.n - 2 * s := by
    have := hpermF.length_eq
    rw [List.length_append, List.length_append, hlenL, hlenR, List.length_range] at this; omega
  exact ⟨hndL, hndR, List.Nodup.filter _ List.nodup_range, hlenL, hlenR, hlenF, hpermF⟩

private theorem light_cross_sum_le_R (c : ℕ) (F : SparseCircuitForm)
    (hw : ∀ g ∈ F.bottomGates, g.weights.length = F.n)
    (htot : (F.bottomGates.map gateDeg).sum ≤ c * F.n)
    (hn0 : sparseThresholdN0 c ≤ F.n) :
    let P := computePartition c F
    let touchedL := (lightGates c (bestScale c F.bottomGates) F.bottomGates).filter
      fun g => P.leftVars.any fun v => g.weights.getD v 0 != 0
    144 * (P.rightVars.map fun v => (touchedL.filter fun g => g.weights.getD v 0 != 0).length).sum ≤
      P.scaleS := by
  intro P touchedL
  set s := F.n / scaleQ c (bestScale c F.bottomGates)
  obtain ⟨hs64, h4s, _, _⟩ := scale_s_bounds c F hn0
  have htouched_sum := light_left_bound c F hw htot hn0
  have hvp := partition_vars_perm c F h4s
  have hn_pos : 0 < F.n := by omega
  let restVars := (List.range F.n).filter fun v => !(P.leftVars.contains v)
  have hsubL : ∀ v ∈ P.leftVars, v ∈ List.range F.n := fun v hv =>
    hvp.2.2.2.2.2.2.subset (List.mem_append_left _ (List.mem_append_left _ hv))
  have hrest_perm := perm_left_rest F.n P.leftVars hvp.1 hsubL
  have hlenL : P.leftVars.length = s := hvp.2.2.2.1
  have hrest_len : restVars.length = F.n - s := Nat.eq_sub_of_add_eq'
    (by rw [← hlenL, ← List.length_append, hrest_perm.length_eq, List.length_range])
  let costR (v : ℕ) : ℕ := (touchedL.filter fun g => g.weights.getD v 0 != 0).length
  have hcostR_all : 192 * (restVars.map costR).sum ≤ F.n := by
    have hsub : (restVars.map costR).sum ≤ ((List.range F.n).map costR).sum := by
      have h1 : (restVars.map costR).sum ≤
          (P.leftVars.map costR).sum + (restVars.map costR).sum := Nat.le_add_left _ _
      rw [← List.sum_append, ← List.map_append] at h1
      exact h1.trans_eq (hrest_perm.map costR).sum_eq
    rw [sum_costR_all F.n touchedL fun g hg =>
      hw g (List.mem_filter.mp (List.mem_filter.mp hg).1).1] at hsub
    exact (Nat.mul_le_mul_left 192 hsub).trans htouched_sum
  let sortedR := restVars.mergeSort fun a b => decide (costR a ≤ costR b)
  have hpermR : sortedR.Perm restVars := List.mergeSort_perm restVars _
  have hs_le_rest : s ≤ restVars.length := by rw [hrest_len]; omega
  have havgR := sum_take_mul_length_le costR (pairwise_mergeSort_le costR restVars)
    s (hpermR.length_eq.symm ▸ hs_le_rest)
  rw [hpermR.length_eq] at havgR
  have hR_sum : 144 * ((sortedR.take s).map costR).sum ≤ s := by
    have h4s' : 4 * s ≤ F.n := h4s
    have h3n : 3 * F.n ≤ 4 * restVars.length := by rw [hrest_len]; omega
    have h1 : 4 * (144 * ((sortedR.take s).map costR).sum) * F.n ≤ 4 * s * F.n := by
      calc 4 * (144 * ((sortedR.take s).map costR).sum) * F.n
          = 192 * (3 * F.n) * ((sortedR.take s).map costR).sum := by ring
        _ ≤ 192 * (4 * restVars.length) * ((sortedR.take s).map costR).sum :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 192 h3n)
        _ = 4 * 192 * (((sortedR.take s).map costR).sum * restVars.length) := by ring
        _ ≤ 4 * 192 * (s * (restVars.map costR).sum) := by
            rw [← (hpermR.map costR).sum_eq]
            exact Nat.mul_le_mul_left _ havgR
        _ = s * (4 * (192 * (restVars.map costR).sum)) := by ring
        _ ≤ s * (4 * F.n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hcostR_all)
        _ = 4 * s * F.n := by ring
    exact Nat.le_of_mul_le_mul_right (by nlinarith) (by omega : 0 < 4 * F.n)
  exact hR_sum

private theorem light_crossing_bound (c : ℕ) (F : SparseCircuitForm)
    (hw : ∀ g ∈ F.bottomGates, g.weights.length = F.n)
    (htot : (F.bottomGates.map gateDeg).sum ≤ c * F.n)
    (hn0 : sparseThresholdN0 c ≤ F.n) :
    let P := computePartition c F
    144 * (lightGates c (bestScale c F.bottomGates) F.bottomGates |>.filter fun g =>
      (P.leftVars.any fun v => g.weights.getD v 0 != 0) &&
      (P.rightVars.any fun v => g.weights.getD v 0 != 0)).length ≤ P.scaleS := by
  intro P
  set light := lightGates c (bestScale c F.bottomGates) F.bottomGates
  set touchedL := light.filter fun g => P.leftVars.any fun v => g.weights.getD v 0 != 0
  have hflt : (light.filter fun g =>
      (P.leftVars.any fun v => g.weights.getD v 0 != 0) &&
      (P.rightVars.any fun v => g.weights.getD v 0 != 0)) =
      touchedL.filter fun g => P.rightVars.any fun v => g.weights.getD v 0 != 0 := by
    dsimp only [touchedL]; rw [List.filter_filter]
    exact List.filter_congr fun g _ => Bool.and_comm _ _
  have h1 : ∀ l : List BottomGate, l.length = (l.map fun _ => 1).sum := fun l => by simp
  have hswap := sum_filter_swap P.rightVars touchedL
    (fun v g => g.weights.getD v 0 != 0) (fun _ => 1)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at hswap
  have hcross_le : (light.filter fun g =>
      (P.leftVars.any fun v => g.weights.getD v 0 != 0) &&
      (P.rightVars.any fun v => g.weights.getD v 0 != 0)).length ≤
      (P.rightVars.map fun v => (touchedL.filter fun g => g.weights.getD v 0 != 0).length).sum := by
    rw [hflt, h1 _, hswap]
    simpa only [one_mul] using filter_any_sum_le P.rightVars touchedL (fun _ => 1)
  exact (Nat.mul_le_mul_left 144 hcross_le).trans (light_cross_sum_le_R c F hw htot hn0)

private theorem length_filter_le_sum_three {α : Type*} (gs : List α) (p q₁ q₂ q₃ : α → Bool)
    (hcover : ∀ g ∈ gs, p g = true → q₁ g = true ∨ q₂ g = true ∨ q₃ g = true) :
    (gs.filter p).length ≤
      (gs.filter q₁).length + (gs.filter q₂).length + (gs.filter q₃).length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have ih' := ih fun x hx => hcover x (List.mem_cons_of_mem _ hx)
    by_cases hp : p g
    · rcases hcover g (List.mem_cons_self ..) hp with h1 | h2 | h3
      · simp only [List.filter_cons, hp, h1, ↓reduceIte, List.length_cons]
        cases q₂ g <;> cases q₃ g <;> simp <;> omega
      · simp only [List.filter_cons, hp, h2, ↓reduceIte, List.length_cons]
        cases q₁ g <;> cases q₃ g <;> simp <;> omega
      · simp only [List.filter_cons, hp, h3, ↓reduceIte, List.length_cons]
        cases q₁ g <;> cases q₂ g <;> simp <;> omega
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      cases q₁ g <;> cases q₂ g <;> cases q₃ g <;> simp <;> omega

private theorem partition_gates_perm (c : ℕ) (F : SparseCircuitForm) :
    let P := computePartition c F
    (P.crossing ++ P.leftOnly ++ P.rightOnly).Perm F.bottomGates ∧
    (∀ g ∈ P.leftOnly, ∀ v ∈ P.rightVars, g.weights.getD v 0 = 0) ∧
    (∀ g ∈ P.rightOnly, ∀ v ∈ P.leftVars, g.weights.getD v 0 = 0) := by
  intro P
  let tL (g : BottomGate) := P.leftVars.any fun v => g.weights.getD v 0 != 0
  let tR (g : BottomGate) := P.rightVars.any fun v => g.weights.getD v 0 != 0
  have hperm_g : (P.crossing ++ P.leftOnly ++ P.rightOnly).Perm F.bottomGates := by
    have hp1 := List.filter_append_perm tL F.bottomGates
    have hp2 := List.filter_append_perm tR (F.bottomGates.filter tL)
    have heq1 : (F.bottomGates.filter tL).filter tR = P.crossing := by
      dsimp only [P, computePartition]; rw [List.filter_filter]
      exact List.filter_congr fun g _ => Bool.and_comm (tR g) (tL g)
    have heq2 : (F.bottomGates.filter tL).filter (fun g => !tR g) = P.leftOnly := by
      dsimp only [P, computePartition]; rw [List.filter_filter]
      exact List.filter_congr fun g _ => Bool.and_comm (!tR g) (tL g)
    rw [heq1, heq2] at hp2
    exact (hp2.append_right _).trans hp1
  refine ⟨hperm_g, fun g hg v hv => ?_, fun g hg v hv => ?_⟩
  · have hnotR := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hg).2).2
    have hnotR' : tR g = false := by rw [← Bool.not_eq_true']; exact hnotR
    by_contra hnz
    have hmemR : tR g = true := List.any_eq_true.mpr ⟨v, hv, bne_iff_ne.mpr hnz⟩
    exact Bool.false_ne_true (hnotR'.symm.trans hmemR)
  · have hnotL := (List.mem_filter.mp hg).2
    have hnotL' : tL g = false := by rw [← Bool.not_eq_true']; exact hnotL
    by_contra hnz
    have hmemL : tL g = true := List.any_eq_true.mpr ⟨v, hv, bne_iff_ne.mpr hnz⟩
    exact Bool.false_ne_true (hnotL'.symm.trans hmemL)

private theorem partition_gates_spec (c : ℕ) (F : SparseCircuitForm)
    (htot : (F.bottomGates.map gateDeg).sum ≤ c * F.n)
    (hn0 : sparseThresholdN0 c ≤ F.n)
    (hw : ∀ g ∈ F.bottomGates, g.weights.length = F.n) :
    let P := computePartition c F
    (P.crossing ++ P.leftOnly ++ P.rightOnly).Perm F.bottomGates ∧
    (∀ g ∈ P.leftOnly, ∀ v ∈ P.rightVars, g.weights.getD v 0 = 0) ∧
    (∀ g ∈ P.rightOnly, ∀ v ∈ P.leftVars, g.weights.getD v 0 = 0) ∧
    36 * P.crossing.length ≤ P.scaleS := by
  intro P
  set j := bestScale c F.bottomGates
  have ⟨hheavy, hmed⟩ := heavy_and_medium_bounds c F htot hn0
  have hlight := light_crossing_bound c F hw htot hn0
  let tL (g : BottomGate) := P.leftVars.any fun v => g.weights.getD v 0 != 0
  let tR (g : BottomGate) := P.rightVars.any fun v => g.weights.getD v 0 != 0
  have hcross_split : P.crossing.length ≤
      (heavyGates c j F.bottomGates).length + (mediumGates c j F.bottomGates).length +
      (lightGates c j F.bottomGates |>.filter fun g => tL g && tR g).length := by
    have hflt : (lightGates c j F.bottomGates |>.filter fun g => tL g && tR g) =
        F.bottomGates.filter fun g =>
          decide (scaleBase c * gateDeg g < scaleQ c j) && (tL g && tR g) := by
      dsimp only [lightGates]; rw [List.filter_filter]
      exact List.filter_congr fun g _ => Bool.and_comm _ _
    rw [hflt]
    refine length_filter_le_sum_three F.bottomGates _ _ _ _ fun g _ hg => ?_
    by_cases h1 : scaleBase c * scaleQ c j ≤ gateDeg g
    · exact Or.inl (decide_eq_true h1)
    · by_cases h2 : scaleQ c j ≤ scaleBase c * gateDeg g
      · exact Or.inr (Or.inl (decide_eq_true ⟨h2, by omega⟩))
      · exact Or.inr (Or.inr ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true (by omega), hg⟩))
  have h36 : 288 * P.crossing.length ≤ 8 * P.scaleS := by
    have hheavy' : 96 * (heavyGates c j F.bottomGates).length ≤ P.scaleS := hheavy
    have hmed' : 96 * (mediumGates c j F.bottomGates).length ≤ P.scaleS := hmed
    have hlight' : 144 * (lightGates c j F.bottomGates |>.filter fun g => tL g && tR g).length ≤
        P.scaleS := hlight
    have h288 : 288 * ((heavyGates c j F.bottomGates).length +
        (mediumGates c j F.bottomGates).length +
        (lightGates c j F.bottomGates |>.filter fun g => tL g && tR g).length) ≤ 8 * P.scaleS := by
      calc _ = 3 * (96 * (heavyGates c j F.bottomGates).length) +
            3 * (96 * (mediumGates c j F.bottomGates).length) +
            2 * (144 * (lightGates c j F.bottomGates |>.filter fun g => tL g && tR g).length) := by
              ring
        _ ≤ 3 * P.scaleS + 3 * P.scaleS + 2 * P.scaleS := by nlinarith [hheavy', hmed', hlight']
        _ = 8 * P.scaleS := by ring
    exact (Nat.mul_le_mul_left 288 hcross_split).trans h288
  obtain ⟨hp, hl, hr⟩ := partition_gates_perm c F
  exact ⟨hp, hl, hr, by omega⟩

/-- Complete structural and quantitative specification of `computePartition c F`. -/
theorem partition_spec (c : ℕ) (F : SparseCircuitForm)
    (htot : (F.bottomGates.map gateDeg).sum ≤ c * F.n)
    (hn0 : sparseThresholdN0 c ≤ F.n)
    (hw : ∀ g ∈ F.bottomGates, g.weights.length = F.n) :
    let P := computePartition c F
    P.form = F ∧
    P.leftVars.Nodup ∧ P.rightVars.Nodup ∧ P.freeVars.Nodup ∧
    P.leftVars.length = P.scaleS ∧ P.rightVars.length = P.scaleS ∧
    P.freeVars.length = F.n - 2 * P.scaleS ∧
    (P.leftVars ++ P.rightVars ++ P.freeVars).Perm (List.range F.n) ∧
    64 ≤ P.scaleS ∧ 4 * P.scaleS ≤ F.n ∧
    F.n < scaleQ c (scaleCount c - 1) * (P.scaleS + 1) ∧
    (P.crossing ++ P.leftOnly ++ P.rightOnly).Perm F.bottomGates ∧
    (∀ g ∈ P.leftOnly, ∀ v ∈ P.rightVars, g.weights.getD v 0 = 0) ∧
    (∀ g ∈ P.rightOnly, ∀ v ∈ P.leftVars, g.weights.getD v 0 = 0) ∧
    36 * P.crossing.length ≤ P.scaleS := by
  intro P
  obtain ⟨hs64, h4s, _, hns_lt⟩ := scale_s_bounds c F hn0
  have hvp := partition_vars_perm c F h4s
  have hgp := partition_gates_spec c F htot hn0 hw
  have hqj_le : scaleQ c (bestScale c F.bottomGates) ≤ scaleQ c (scaleCount c - 1) :=
    scaleQ_mono (by have := (bestScale_spec c F.bottomGates).1; omega)
  have hbound_n : F.n < scaleQ c (scaleCount c - 1) * (P.scaleS + 1) :=
    hns_lt.trans_le (Nat.mul_le_mul_right _ hqj_le)
  exact ⟨rfl, hvp.1, hvp.2.1, hvp.2.2.1, hvp.2.2.2.1, hvp.2.2.2.2.1, hvp.2.2.2.2.2.1,
    hvp.2.2.2.2.2.2, hs64, h4s, hbound_n, hgp.1, hgp.2.1, hgp.2.2.1, hgp.2.2.2⟩

private theorem computableInPolyTime_gateDeg :
    ComputableInPolyTime gateDeg encBottomGate encNat := by
  open ComputableInPolyTime in
  exact unary_to_binary.comp
    (countPWithInput (test := fun _ (z : ℤ) => z != 0)
      (encBottomGate_weights_polyTime id')
      (bne (snd encBottomGate encIntBin) (const (0 : ℤ))))

private theorem computableInPolyTime_mediumWeight (c j : ℕ) :
    ComputableInPolyTime (mediumWeight c j) (encList encBottomGate) encNat := by
  open ComputableInPolyTime in
  have hdeg := computableInPolyTime_gateDeg
  have htest : ComputableInPolyTime
      (fun p : List BottomGate × BottomGate =>
        decide (scaleQ c j ≤ scaleBase c * gateDeg p.2 ∧
          gateDeg p.2 < scaleBase c * scaleQ c j))
      (encProd (encList encBottomGate) encBottomGate) encBool := by
    have hd := hdeg.comp (snd (encList encBottomGate) encBottomGate)
    have hmul := binary_mul' (const (scaleBase c)) hd
    have h1 := binary_lt' (const (scaleQ c j)) (binary_add' hmul (const 1))
    have h1' : ComputableInPolyTime
        (fun p : List BottomGate × BottomGate => decide (scaleQ c j ≤ scaleBase c * gateDeg p.2))
        (encProd (encList encBottomGate) encBottomGate) encBool :=
      h1.of_enc_eq fun _ => congrArg encBool (Bool.eq_iff_iff.mpr
        (by simp only [Function.comp_apply, decide_eq_true_eq, Nat.lt_succ_iff]))
    have h2 := binary_lt' hd (const (scaleBase c * scaleQ c j))
    exact bool_and' h1' h2
  exact binary_sum.comp ((map hdeg).comp
    (filterWithInput (test := fun _ (g : BottomGate) =>
      decide (scaleQ c j ≤ scaleBase c * gateDeg g ∧ gateDeg g < scaleBase c * scaleQ c j))
      (id' (encIn := encList encBottomGate)) htest))

private theorem computableInPolyTime_bestScale (c : ℕ) :
    ComputableInPolyTime (bestScale c) (encList encBottomGate) encNat := by
  open ComputableInPolyTime in
  let step : (ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) := fun best p => if p.2 < best.2 then p else best
  have hweights : ComputableInPolyTime
      (fun gs : List BottomGate =>
        (List.range (scaleCount c)).map fun j => (j, mediumWeight c j gs))
      (encList encBottomGate) (encList (encProd encNat encNat)) :=
    mapConst (List.range (scaleCount c)) fun j _ =>
      (const j).prod (computableInPolyTime_mediumWeight c j)
  have hinit := (const (encIn := encList encBottomGate) (encOut := encNat) (0 : ℕ)).prod
    (computableInPolyTime_mediumWeight c 0)
  let encNN := encProd encNat encNat
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => step q.1 q.2)
      (encProd encNN encNN) encNN :=
    (ComputableInPolyTime.ite (binary_lt' (snd encNN encNN).snd' (fst encNN encNN).snd')
      (snd encNN encNN) (fst encNN encNN)).of_enc_eq fun _ => by
      simp only [step, decide_eq_true_eq]
  have hbound : ComputableInPolyTime
      (fun gs : List BottomGate => scaleCount c + (gs.map gateDeg).sum)
      (encList encBottomGate) encNat :=
    binary_add' (const (scaleCount c)) (binary_sum.comp (map computableInPolyTime_gateDeg))
  have hinv_init : ∀ gs : List BottomGate,
      (0 ≤ scaleCount c + (gs.map gateDeg).sum ∧
        mediumWeight c 0 gs ≤ scaleCount c + (gs.map gateDeg).sum) := fun gs =>
    ⟨Nat.zero_le _, (sum_sublist_le_sum _ _ List.filter_sublist gateDeg).trans
      (Nat.le_add_left _ _)⟩
  have hinv_step : ∀ gs acc a,
      a ∈ (List.range (scaleCount c)).map (fun j => (j, mediumWeight c j gs)) →
      (acc.1 ≤ scaleCount c + (gs.map gateDeg).sum ∧
        acc.2 ≤ scaleCount c + (gs.map gateDeg).sum) →
      (step acc a).1 ≤ scaleCount c + (gs.map gateDeg).sum ∧
        (step acc a).2 ≤ scaleCount c + (gs.map gateDeg).sum := by
    intro gs acc a ha hacc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    have hj_lt : j < scaleCount c := List.mem_range.mp hj
    have hw : mediumWeight c j gs ≤ (gs.map gateDeg).sum :=
      sum_sublist_le_sum _ _ List.filter_sublist gateDeg
    dsimp only [step]
    split_ifs <;> omega
  have hfold := foldl_inv hweights hinit hstep
    (fun gs acc => acc.1 ≤ scaleCount c + (gs.map gateDeg).sum ∧
      acc.2 ≤ scaleCount c + (gs.map gateDeg).sum)
    hinv_init hinv_step
    (hsize := ((PolyBounded.const 3).mul hbound.polyBounded_length).add (.const 10))
    fun gs acc hacc => by
      have h1 : (encNat acc.1).length ≤ (encNat (scaleCount c + (gs.map gateDeg).sum)).length := by
        rw [length_encNat_eq_size, length_encNat_eq_size]
        exact Nat.size_le_size hacc.1
      have h2 : (encNat acc.2).length ≤ (encNat (scaleCount c + (gs.map gateDeg).sum)).length := by
        rw [length_encNat_eq_size, length_encNat_eq_size]
        exact Nat.size_le_size hacc.2
      enc_len
  exact hfold.fst'

private theorem scaleQ_eq_getD (c j : ℕ) (hj : j < scaleCount c) :
    scaleQ c j = ((List.range (scaleCount c)).map (scaleQ c)).getD j 0 := by
  simp [List.getD_eq_getElem?_getD, hj]

private theorem computableInPolyTime_scaleS (c : ℕ) :
    ComputableInPolyTime (fun F : SparseCircuitForm => F.n / scaleQ c (bestScale c F.bottomGates))
      encSparseCircuitForm encUnary := by
  open ComputableInPolyTime in
  have hbest :=
    (computableInPolyTime_bestScale c).comp (encSparseCircuitForm_bottomGates_polyTime id')
  have htable := const (encIn := encSparseCircuitForm) (encOut := encList encUnary)
    ((List.range (scaleCount c)).map (scaleQ c))
  have hq : ComputableInPolyTime (fun F : SparseCircuitForm => scaleQ c (bestScale c F.bottomGates))
      encSparseCircuitForm encUnary :=
    (listGetD_binary (encA := encUnary) (0 : ℕ) htable hbest).of_enc_eq fun F =>
      congrArg encUnary (scaleQ_eq_getD c _ (bestScale_spec c F.bottomGates).1)
  exact unary_div' (encSparseCircuitForm_n_polyTime id') hq

private theorem computableInPolyTime_lightGates (c : ℕ) :
    ComputableInPolyTime (fun F : SparseCircuitForm =>
        lightGates c (bestScale c F.bottomGates) F.bottomGates)
      encSparseCircuitForm (encList encBottomGate) := by
  open ComputableInPolyTime in
  have hbest :=
    (computableInPolyTime_bestScale c).comp (encSparseCircuitForm_bottomGates_polyTime id')
  have htable := const (encIn := encSparseCircuitForm) (encOut := encList encNat)
    ((List.range (scaleCount c)).map (scaleQ c))
  have hq : ComputableInPolyTime (fun F : SparseCircuitForm => scaleQ c (bestScale c F.bottomGates))
      encSparseCircuitForm encNat :=
    (listGetD_binary (encA := encNat) (0 : ℕ) htable hbest).of_enc_eq fun F =>
      congrArg encNat (scaleQ_eq_getD c _ (bestScale_spec c F.bottomGates).1)
  have htest : ComputableInPolyTime
      (fun p : SparseCircuitForm × BottomGate =>
        decide (scaleBase c * gateDeg p.2 < scaleQ c (bestScale c p.1.bottomGates)))
      (encProd encSparseCircuitForm encBottomGate) encBool :=
    (binary_lt'
      (binary_mul' (const (scaleBase c))
        (computableInPolyTime_gateDeg.comp (snd encSparseCircuitForm encBottomGate)))
      (hq.comp (fst encSparseCircuitForm encBottomGate))).of_enc_eq fun _ => by
        simp only [Function.comp_apply]
  have hbg : ComputableInPolyTime (fun F : SparseCircuitForm => F.bottomGates)
      encSparseCircuitForm (encList encBottomGate) :=
    (encSparseCircuitForm_bottomGates_polyTime (id' (encIn := encSparseCircuitForm))).of_enc_eq
      fun _ => rfl
  have hfilt : ComputableInPolyTime
      (fun F : SparseCircuitForm => F.bottomGates.filter fun g =>
        decide (scaleBase c * gateDeg g < scaleQ c (bestScale c F.bottomGates)))
      encSparseCircuitForm (encList encBottomGate) :=
    filterWithInput (γ := SparseCircuitForm) (α := BottomGate)
      (encIn := encSparseCircuitForm) (encA := encBottomGate)
      (test := fun F g => decide (scaleBase c * gateDeg g < scaleQ c (bestScale c F.bottomGates)))
      (list := fun F => F.bottomGates) hbg htest
  exact hfilt.of_enc_eq fun _ => congrArg (encList encBottomGate) (by
    dsimp only [lightGates])

private theorem computableInPolyTime_leftVars (c : ℕ) :
    ComputableInPolyTime (fun F : SparseCircuitForm => (computePartition c F).leftVars)
      encSparseCircuitForm (encList encNat) := by
  open ComputableInPolyTime in
  have hrange := range_binary' (encSparseCircuitForm_n_polyTime id')
  have hlight := computableInPolyTime_lightGates c
  have hcostL : ComputableInPolyTime
      (fun p : SparseCircuitForm × ℕ =>
        ((lightGates c (bestScale c p.1.bottomGates) p.1.bottomGates |>.filter
          fun g => g.weights.getD p.2 0 != 0).map gateDeg).sum)
      (encProd encSparseCircuitForm encNat) encNat :=
    binary_sum.comp ((map computableInPolyTime_gateDeg).comp (filterWithInput
      (test := fun p (g : BottomGate) => g.weights.getD p.2 0 != 0)
      (hlight.comp (fst encSparseCircuitForm encNat))
      (bne (listGetD_binary (encA := encIntBin) (0 : ℤ)
        (encBottomGate_weights_polyTime (snd (encProd encSparseCircuitForm encNat) encBottomGate))
        ((snd encSparseCircuitForm encNat).comp
          (fst (encProd encSparseCircuitForm encNat) encBottomGate)))
        (const (0 : ℤ)))))
  let rL : SparseCircuitForm → ℕ → ℕ → Prop := fun F a b =>
    ((lightGates c (bestScale c F.bottomGates) F.bottomGates |>.filter
      fun g => g.weights.getD a 0 != 0).map gateDeg).sum ≤
    ((lightGates c (bestScale c F.bottomGates) F.bottomGates |>.filter
      fun g => g.weights.getD b 0 != 0).map gateDeg).sum
  have hcmp : ComputableInPolyTime
      (fun p : (SparseCircuitForm × ℕ) × ℕ => decide (rL p.1.1 p.1.2 p.2))
      (encCapturedComparison encSparseCircuitForm encNat) encBool :=
    (binary_lt' (hcostL.comp (fst (encProd encSparseCircuitForm encNat) encNat))
      (binary_add' (hcostL.comp
        ((fst (encProd encSparseCircuitForm encNat) encNat).fst'.prod
          (snd (encProd encSparseCircuitForm encNat) encNat))) (const 1))).of_enc_eq
      fun _ => congrArg encBool (Bool.eq_iff_iff.mpr
        (by simp only [rL, Function.comp_apply, decide_eq_true_eq, Nat.lt_succ_iff]))
  have hsort := mergeSortWithInput (r := rL) hrange hcmp
    (fun _ _ _ _ => Nat.le_trans) (fun _ _ _ => Nat.le_total _ _)
  exact (listTakeWithInput hsort (computableInPolyTime_scaleS c)).of_enc_eq fun _ =>
    congrArg (encList encNat) (by dsimp only [computePartition, rL])

private theorem computableInPolyTime_gateWeightNeZero :
    ComputableInPolyTime
      (fun q : (SparseCircuitForm × BottomGate) × ℕ => q.1.2.weights.getD q.2 0 != 0)
      (encProd (encProd encSparseCircuitForm encBottomGate) encNat) encBool := by
  open ComputableInPolyTime in
  have hw : ComputableInPolyTime
      (fun q : (SparseCircuitForm × BottomGate) × ℕ => q.1.2.weights)
      (encProd (encProd encSparseCircuitForm encBottomGate) encNat) (encList encIntBin) :=
    encBottomGate_weights_polyTime ((snd encSparseCircuitForm encBottomGate).comp
      (fst (encProd encSparseCircuitForm encBottomGate) encNat))
  exact bne (listGetD_binary (encA := encIntBin) (0 : ℤ) hw
    (snd (encProd encSparseCircuitForm encBottomGate) encNat)) (const (0 : ℤ))

private theorem computableInPolyTime_touchedL (c : ℕ) :
    ComputableInPolyTime
      (fun F : SparseCircuitForm =>
        (lightGates c (bestScale c F.bottomGates) F.bottomGates).filter fun g =>
          (computePartition c F).leftVars.any fun v => g.weights.getD v 0 != 0)
      encSparseCircuitForm (encList encBottomGate) := by
  open ComputableInPolyTime in
  have hL' : ComputableInPolyTime
      (fun p : SparseCircuitForm × BottomGate => (computePartition c p.1).leftVars)
      (encProd encSparseCircuitForm encBottomGate) (encList encNat) :=
    (computableInPolyTime_leftVars c).comp (fst encSparseCircuitForm encBottomGate)
  exact filterWithInput
    (test := fun F (g : BottomGate) =>
      (computePartition c F).leftVars.any fun v => g.weights.getD v 0 != 0)
    (computableInPolyTime_lightGates c)
    (anyWithInput hL' computableInPolyTime_gateWeightNeZero)

private theorem computableInPolyTime_rightVars (c : ℕ) :
    ComputableInPolyTime (fun F : SparseCircuitForm => (computePartition c F).rightVars)
      encSparseCircuitForm (encList encNat) := by
  open ComputableInPolyTime in
  have hrange := range_binary' (encSparseCircuitForm_n_polyTime id')
  have hL := computableInPolyTime_leftVars c
  have hrest := filterWithInput
    (test := fun F (v : ℕ) => !((computePartition c F).leftVars.contains v))
    hrange
    (bool_not.comp (contains (hL.comp (fst encSparseCircuitForm encNat))
      (snd encSparseCircuitForm encNat)))
  have hcostR : ComputableInPolyTime
      (fun p : SparseCircuitForm × ℕ =>
        ((lightGates c (bestScale c p.1.bottomGates) p.1.bottomGates |>.filter fun g =>
          (computePartition c p.1).leftVars.any fun v => g.weights.getD v 0 != 0) |>.filter
          fun g => g.weights.getD p.2 0 != 0).length)
      (encProd encSparseCircuitForm encNat) encNat :=
    (length_list_binary encBottomGate).comp (filterWithInput
      (test := fun p (g : BottomGate) => g.weights.getD p.2 0 != 0)
      ((computableInPolyTime_touchedL c).comp (fst encSparseCircuitForm encNat))
      (bne (listGetD_binary (encA := encIntBin) (0 : ℤ)
        (encBottomGate_weights_polyTime
          (snd (encProd encSparseCircuitForm encNat) encBottomGate))
        ((snd encSparseCircuitForm encNat).comp
          (fst (encProd encSparseCircuitForm encNat) encBottomGate)))
        (const (0 : ℤ))))
  let rR : SparseCircuitForm → ℕ → ℕ → Prop := fun F a b =>
    ((lightGates c (bestScale c F.bottomGates) F.bottomGates |>.filter fun g =>
      (computePartition c F).leftVars.any fun v => g.weights.getD v 0 != 0) |>.filter
      fun g => g.weights.getD a 0 != 0).length ≤
    ((lightGates c (bestScale c F.bottomGates) F.bottomGates |>.filter fun g =>
      (computePartition c F).leftVars.any fun v => g.weights.getD v 0 != 0) |>.filter
      fun g => g.weights.getD b 0 != 0).length
  have hcmp : ComputableInPolyTime
      (fun p : (SparseCircuitForm × ℕ) × ℕ => decide (rR p.1.1 p.1.2 p.2))
      (encCapturedComparison encSparseCircuitForm encNat) encBool :=
    (binary_lt' (hcostR.comp (fst (encProd encSparseCircuitForm encNat) encNat))
      (binary_add' (hcostR.comp
        ((fst (encProd encSparseCircuitForm encNat) encNat).fst'.prod
          (snd (encProd encSparseCircuitForm encNat) encNat))) (const 1))).of_enc_eq
      fun _ => congrArg encBool (Bool.eq_iff_iff.mpr
        (by simp only [rR, Function.comp_apply, decide_eq_true_eq, Nat.lt_succ_iff]))
  have hsort := mergeSortWithInput (r := rR) hrest hcmp
    (fun _ _ _ _ => Nat.le_trans) (fun _ _ _ => Nat.le_total _ _)
  exact (listTakeWithInput hsort (computableInPolyTime_scaleS c)).of_enc_eq fun _ =>
    congrArg (encList encNat) (by dsimp only [computePartition, rR]; rfl)

/-- Polynomial-time computability of `computePartition c`. -/
theorem computableInPolyTime_computePartition (c : ℕ) :
    ComputableInPolyTime (computePartition c) encSparseCircuitForm encSparsePartition := by
  open ComputableInPolyTime in
  have hL := computableInPolyTime_leftVars c
  have hR := computableInPolyTime_rightVars c
  have hrange := range_binary' (encSparseCircuitForm_n_polyTime id')
  have hF := filterWithInput
    (test := fun F (v : ℕ) =>
      !((computePartition c F).leftVars.contains v) &&
      !((computePartition c F).rightVars.contains v))
    hrange (bool_and'
      (bool_not.comp (contains (hL.comp (fst encSparseCircuitForm encNat))
        (snd encSparseCircuitForm encNat)))
      (bool_not.comp (contains (hR.comp (fst encSparseCircuitForm encNat))
        (snd encSparseCircuitForm encNat))))
  have hL' : ComputableInPolyTime
      (fun p : SparseCircuitForm × BottomGate => (computePartition c p.1).leftVars)
      (encProd encSparseCircuitForm encBottomGate) (encList encNat) :=
    hL.comp (fst encSparseCircuitForm encBottomGate)
  have hR' : ComputableInPolyTime
      (fun p : SparseCircuitForm × BottomGate => (computePartition c p.1).rightVars)
      (encProd encSparseCircuitForm encBottomGate) (encList encNat) :=
    hR.comp (fst encSparseCircuitForm encBottomGate)
  have htL : ComputableInPolyTime
      (fun p : SparseCircuitForm × BottomGate =>
        (computePartition c p.1).leftVars.any fun v => p.2.weights.getD v 0 != 0)
      (encProd encSparseCircuitForm encBottomGate) encBool :=
    anyWithInput hL' computableInPolyTime_gateWeightNeZero
  have htR : ComputableInPolyTime
      (fun p : SparseCircuitForm × BottomGate =>
        (computePartition c p.1).rightVars.any fun v => p.2.weights.getD v 0 != 0)
      (encProd encSparseCircuitForm encBottomGate) encBool :=
    anyWithInput hR' computableInPolyTime_gateWeightNeZero
  have hbg := encSparseCircuitForm_bottomGates_polyTime id'
  have hcross := filterWithInput
    (test := fun F (g : BottomGate) =>
      ((computePartition c F).leftVars.any fun v => g.weights.getD v 0 != 0) &&
      ((computePartition c F).rightVars.any fun v => g.weights.getD v 0 != 0))
    hbg (bool_and' htL htR)
  have hleft := filterWithInput
    (test := fun F (g : BottomGate) =>
      ((computePartition c F).leftVars.any fun v => g.weights.getD v 0 != 0) &&
      !((computePartition c F).rightVars.any fun v => g.weights.getD v 0 != 0))
    hbg (bool_and' htL (bool_not.comp htR))
  have hright := filterWithInput
    (test := fun F (g : BottomGate) =>
      !((computePartition c F).leftVars.any fun v => g.weights.getD v 0 != 0))
    hbg (bool_not.comp htL)
  have hsUnary := computableInPolyTime_scaleS c
  let P := computePartition c
  have hform : ∀ F : SparseCircuitForm, (P F).form = F := fun _ => rfl
  have heta : ∀ q : SparsePartition,
      SparsePartition.mk q.form q.leftVars q.rightVars q.freeVars q.crossing q.leftOnly
        q.rightOnly q.scaleS = q := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl
  exact (encSparsePartition_mk_polyTime (id' (encIn := encSparseCircuitForm))
    hL hR hF hcross hleft hright hsUnary).of_enc_eq fun F => congrArg encSparsePartition
      ((congrArg (fun x => SparsePartition.mk x (P F).leftVars (P F).rightVars (P F).freeVars
        (P F).crossing (P F).leftOnly (P F).rightOnly (P F).scaleS) (hform F).symm).trans
        (heta (P F)))

end Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo
