/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Depth
public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# Signature-parametric polynomial-time circuit depth

Computes the depth of any multi-output circuit `c : Σ n, Circuit σ n m` in unary (`encUnary`)
from `Circuit.encCircuit encOp m c` in polynomial time for *any* circuit signature `σ` and
operation encoding `encOp : σ.Op ↪ List Bool`, with no finiteness or fan-in restriction on `σ`.

Unlike `Cslib.Circuits.Boolean.wireDepthsCode`
(`CslibFrontier/Computability/Circuit/Boolean/DepthTime.lean`), which specializes
`evalCode (depthInterpretation 1)` to fixed-arity `Boolean.signature` gates and ignores surplus
wires on malformed codes, `rawDepthTable` folds `max` over each gate's listed input wires without
inspecting `g.1` or assuming `σ.Arity` is fixed or polynomial-time computable from `encOp`. On
every well-formed circuit (`Program.IsCodeFrom`), `rawDepthTable` agrees with
`evalCode (depthInterpretation 1)` and `rawDepthCode` computes `Circuit.depth`.

## Main definitions

* `Cslib.Circuits.Circuit.rawDepthTable`: signature-parametric wire-depth table on raw gate lists.
* `Cslib.Circuits.Circuit.rawDepthCode`: maximum wire depth over designated output indices.

## Main results

* `Cslib.Circuits.Circuit.length_rawDepthTable`,
  `Cslib.Circuits.Circuit.le_of_mem_rawDepthTable`,
  `Cslib.Circuits.Circuit.getD_rawDepthTable_input`,
  `Cslib.Circuits.Circuit.one_le_getD_rawDepthTable_gate`,
  `Cslib.Circuits.Circuit.getD_rawDepthTable_wire_lt`,
  `Cslib.Circuits.Circuit.rawDepthCode_code_eq_depth`: wire-depth table invariants and
  multi-output depth characterization.
* `Cslib.Circuits.Circuit.computableInPolyTime_rawDepthTable`: polynomial-time computation of
  `rawDepthTable` over an arbitrary signature `(σ, encOp)`.
* `Cslib.Circuits.Circuit.computableInPolyTime_rawDepthCode`: polynomial-time computation of
  `rawDepthCode` over an arbitrary signature `(σ, encOp)`.
* `Cslib.Circuits.Circuit.computableInPolyTime_circuitDepth`: polynomial-time circuit depth
  computation over an arbitrary signature `(σ, encOp)` and output arity `m`.
-/

public section

namespace Cslib.Circuits.Circuit

open Turing.MultiTapeTM ComputableInPolyTime

/-- Signature-parametric wire-depth table on raw gate lists: inputs start at depth `0`, and each
gate receives `1` plus the maximum depth of its listed input wires. -/
@[expose] def rawDepthTable {σ : Signature} (n : ℕ) (gates : List (σ.Op × List ℕ)) : List ℕ :=
  gates.foldl (fun table g =>
    table ++ [g.2.foldl (fun acc w => max acc (table.getD w 0)) 0 + 1])
    (List.replicate n 0)

/-- Maximum wire depth over the designated output list `code.2`, with `0` for no outputs. -/
@[expose] def rawDepthCode {σ : Signature} (n : ℕ) (code : List (σ.Op × List ℕ) × List ℕ) : ℕ :=
  code.2.foldl (fun acc w => max acc ((rawDepthTable n code.1).getD w 0)) 0

private theorem rawDepthTable_append_singleton {σ : Signature} (n : ℕ)
    (gates : List (σ.Op × List ℕ)) (g : σ.Op × List ℕ) :
    rawDepthTable n (gates ++ [g]) =
      rawDepthTable n gates ++
        [g.2.foldl (fun acc w => max acc ((rawDepthTable n gates).getD w 0)) 0 + 1] := by
  simp only [rawDepthTable, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem prefix_rawDepthTable_append {σ : Signature} (n : ℕ)
    (gates rest : List (σ.Op × List ℕ)) :
    rawDepthTable n gates <+: rawDepthTable n (gates ++ rest) := by
  induction rest using List.reverseRecOn with
  | nil => simp
  | append_singleton rest g ih =>
    rw [← List.append_assoc, rawDepthTable_append_singleton]
    exact ih.trans (List.prefix_append _ _)

/-- The wire-depth table has length `n + gates.length`. -/
@[simp] theorem length_rawDepthTable {σ : Signature} (n : ℕ) (gates : List (σ.Op × List ℕ)) :
    (rawDepthTable n gates).length = n + gates.length := by
  induction gates using List.reverseRecOn with
  | nil => simp [rawDepthTable]
  | append_singleton gates g ih =>
    simp [rawDepthTable_append_singleton, ih, Nat.add_assoc]

/-- Every entry of `rawDepthTable n gates` is bounded by `gates.length`. -/
theorem le_of_mem_rawDepthTable {σ : Signature} (n : ℕ) (gates : List (σ.Op × List ℕ)) :
    ∀ v ∈ rawDepthTable n gates, v ≤ gates.length := by
  induction gates using List.reverseRecOn with
  | nil => simp [rawDepthTable]
  | append_singleton gates g ih =>
    intro v hv
    rw [rawDepthTable_append_singleton, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact (ih v hv).trans (by simp)
    · rw [List.length_append, List.length_singleton, ← List.foldl_map]
      exact Nat.add_le_add_right (List.foldl_max_le (Nat.zero_le _)
        (List.forall_mem_map.mpr fun w _ => List.getD_le_of_forall_le ih w)) 1

private theorem getD_rawDepthTable_gate {σ : Signature} (n : ℕ) (gates : List (σ.Op × List ℕ))
    {g : ℕ} (hg : g < gates.length) :
    (rawDepthTable n gates).getD (n + g) 0 =
      gates[g].2.foldl
        (fun acc w => max acc ((rawDepthTable n (gates.take g)).getD w 0)) 0 + 1 := by
  have hsplit : gates.take g ++ [gates[g]] ++ gates.drop (g + 1) = gates := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hg,
      List.take_append_drop]
  have hpre := prefix_rawDepthTable_append n (gates.take g ++ [gates[g]]) (gates.drop (g + 1))
  rw [hsplit, rawDepthTable_append_singleton] at hpre
  obtain ⟨rest, hrest⟩ := hpre
  have hlen : (rawDepthTable n (gates.take g)).length = n + g := by
    simp [Nat.min_eq_left hg.le]
  rw [← hrest, List.append_assoc, List.singleton_append, ← hlen]
  exact List.getD_append_cons_length _ _ _ _

/-- Every input wire `u < n` has depth `0` in `rawDepthTable n gates`. -/
theorem getD_rawDepthTable_input {σ : Signature} (n : ℕ) (gates : List (σ.Op × List ℕ)) {u : ℕ}
    (hu : u < n) : (rawDepthTable n gates).getD u 0 = 0 := by
  obtain ⟨t, ht⟩ := prefix_rawDepthTable_append n [] gates
  rw [List.nil_append] at ht
  rw [← ht, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [rawDepthTable, hu])]
  simp [rawDepthTable, hu]

/-- Every gate wire `n + g` (`g < gates.length`) has depth at least `1` in
`rawDepthTable n gates`. -/
theorem one_le_getD_rawDepthTable_gate {σ : Signature} (n : ℕ) (gates : List (σ.Op × List ℕ))
    {g : ℕ} (hg : g < gates.length) : 1 ≤ (rawDepthTable n gates).getD (n + g) 0 := by
  rw [getD_rawDepthTable_gate n gates hg]
  exact Nat.le_add_left _ _

/-- Every backward-referencing wire `u < n + g` feeding gate `g` has depth strictly smaller than
gate `n + g` in `rawDepthTable n gates`. -/
theorem getD_rawDepthTable_wire_lt {σ : Signature} (n : ℕ) (gates : List (σ.Op × List ℕ))
    {g : ℕ} (hg : g < gates.length) {u : ℕ} (hu : u ∈ gates[g].2) (hu_lt : u < n + g) :
    (rawDepthTable n gates).getD u 0 + 1 ≤ (rawDepthTable n gates).getD (n + g) 0 := by
  rw [getD_rawDepthTable_gate n gates hg, ← List.foldl_map]
  have hpre := prefix_rawDepthTable_append n (gates.take g) (gates.drop g)
  rw [List.take_append_drop] at hpre
  obtain ⟨rest, hrest⟩ := hpre
  have hget : (rawDepthTable n gates).getD u 0 = (rawDepthTable n (gates.take g)).getD u 0 := by
    rw [← hrest, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [Nat.min_eq_left hg.le, hu_lt])]
  rw [hget]
  refine Nat.add_le_add_right (List.mem_le_foldl_max ?_) 1
  exact List.mem_map_of_mem hu

private theorem rawDepthTable_eq_evalCode {σ : Signature} (n : ℕ)
    (gates : List (σ.Op × List ℕ)) (h : ∀ g ∈ gates, g.2.length = σ.Arity g.1) :
    rawDepthTable n gates =
      evalCode (depthInterpretation (σ := σ) 1) 0 (List.replicate n 0) gates := by
  induction gates using List.reverseRecOn with
  | nil => rfl
  | append_singleton gates g ih =>
    rw [rawDepthTable_append_singleton, evalCode_append_singleton,
      ih fun g' hg' => h g' (List.mem_append_left _ hg')]
    set t := evalCode (depthInterpretation (σ := σ) 1) 0 (List.replicate n 0) gates
    have har : g.2.length = σ.Arity g.1 :=
      h g (List.mem_append_right _ (List.mem_singleton_self g))
    have hmap : (List.finRange (σ.Arity g.1)).map (fun a => g.2[a.val]?.elim 0 (t.getD · 0)) =
        g.2.map (t.getD · 0) :=
      List.ext_getElem (by simp [har]) fun _ _ hi' => by
        simp [List.getElem?_eq_getElem (by simpa using hi')]
    simp only [depthInterpretation, Pi.one_apply, Fin.foldl_eq_finRange_foldl, ← List.foldl_map,
      hmap]

/-- Taking the maximum over the designated output wires of `rawDepthTable n c.code.1` computes
`c.depth` for any output arity `m`. -/
theorem rawDepthCode_code_eq_depth {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    rawDepthCode n c.code = c.depth := by
  have hout (j : Fin m) :
      (rawDepthTable n c.program.code).getD (c.outputs j).toNat 0 =
        c.program.wireDepths (c.outputs j) := by
    change (rawDepthTable n c.code.1).getD (c.outputs j).toNat 0 = _
    rw [rawDepthTable_eq_evalCode n c.code.1 fun g hg => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
          exact (c.isCodeFrom_code.getElem j hj).1,
      c.getD_evalCode_depthInterpretation 1 j, Program.wireDepthsWith_one]
  simp only [rawDepthCode, Circuit.code, List.ofFn_eq_map, List.foldl_map, hout]
  rw [Circuit.depth, Fin.foldl_eq_finRange_foldl]
  rfl

private theorem computableInPolyTime_rawDepthStep {σ : Signature} (encOp : σ.Op ↪ List Bool) :
    ComputableInPolyTime
      (fun p : List ℕ × (σ.Op × List ℕ) =>
        p.1 ++ [p.2.2.foldl (fun acc w => max acc (p.1.getD w 0)) 0 + 1])
      (encProd (encList encUnary) (Circuit.encGate encOp)) (encList encUnary) := by
  have hvals := mapWithInput (f := fun p w => p.1.getD w 0)
    (by polytime : ComputableInPolyTime (fun p : List ℕ × (σ.Op × List ℕ) => p.2.2)
      (encProd (encList encUnary) (Circuit.encGate encOp)) (encList encNat))
    (listGetD_binary (encA := encUnary) (encL := encList encUnary) 0 (by polytime) (by polytime))
  have _ : ComputableInPolyTime
      (fun p : List ℕ × (σ.Op × List ℕ) =>
        p.2.2.foldl (fun acc w => max acc (p.1.getD w 0)) 0)
      (encProd (encList encUnary) (Circuit.encGate encOp)) encUnary := by
    simpa only [Function.comp_def, List.foldl_map] using (unary_foldl_max 0).comp hvals
  polytime

/-- **Signature-parametric polynomial-time wire-depth table:** for any signature `σ` and operation
encoding `encOp : σ.Op ↪ List Bool`, computing `rawDepthTable n gates` from `(n, gates)` runs in
polynomial time (producing `encList encUnary`). -/
theorem computableInPolyTime_rawDepthTable {σ : Signature} (encOp : σ.Op ↪ List Bool) :
    ComputableInPolyTime (fun p : ℕ × List (σ.Op × List ℕ) => rawDepthTable p.1 p.2)
      (encProd encUnary (encList (Circuit.encGate encOp))) (encList encUnary) := by
  let encG := Circuit.encGate encOp
  have _ : ComputableInPolyTime (fun p : ℕ × List (σ.Op × List ℕ) => p.2.length)
      (encProd encUnary (encList encG)) encUnary := by polytime
  have _ : ComputableInPolyTime (fun p : ℕ × List (σ.Op × List ℕ) => p.1)
      (encProd encUnary (encList encG)) encUnary := by polytime
  refine foldl' (by polytime) (by polytime) (computableInPolyTime_rawDepthStep encOp)
    (B := fun p => (p.1 + p.2.length) * (2 * p.2.length + 1)) (by growth_poly)
    fun p i hi => ?_
  change (encList encUnary (rawDepthTable p.1 (p.2.take i))).length ≤ _
  exact length_encList_unary_le
    (by rw [length_rawDepthTable]; exact Nat.add_le_add_left ((List.length_take_le _ _).trans hi) _)
    fun v hv => (le_of_mem_rawDepthTable _ _ v hv).trans ((List.length_take_le _ _).trans hi)

/-- **Signature-parametric polynomial-time code depth:** for any signature `σ` and operation
encoding `encOp : σ.Op ↪ List Bool`, computing `rawDepthCode n code` runs in polynomial time. -/
theorem computableInPolyTime_rawDepthCode {σ : Signature} (encOp : σ.Op ↪ List Bool) :
    ComputableInPolyTime (fun p : ℕ × (List (σ.Op × List ℕ) × List ℕ) => rawDepthCode p.1 p.2)
      (encProd encUnary (Circuit.encCode encOp)) encUnary := by
  have _ := computableInPolyTime_rawDepthTable encOp
  have hvals := mapWithInput (f := fun p w => (rawDepthTable p.1 p.2.1).getD w 0)
    (by polytime : ComputableInPolyTime
      (fun p : ℕ × (List (σ.Op × List ℕ) × List ℕ) => p.2.2)
      (encProd encUnary (Circuit.encCode encOp)) (encList encNat))
    (listGetD_binary (encA := encUnary) (encL := encList encUnary) 0 (by polytime) (by polytime))
  simpa only [rawDepthCode, Function.comp_def, List.foldl_map] using (unary_foldl_max 0).comp hvals

/-- **Signature-parametric polynomial-time circuit depth:** for any signature `σ`, operation
encoding `encOp : σ.Op ↪ List Bool`, and output arity `m`, computing `c.2.depth` from
`Circuit.encCircuit encOp m c` runs in polynomial time (producing `encUnary`), with no finiteness
or fan-in assumption on `σ`. -/
theorem computableInPolyTime_circuitDepth {σ : Signature} (encOp : σ.Op ↪ List Bool) (m : ℕ) :
    ComputableInPolyTime (fun c : Σ n, Circuit σ n m => c.2.depth)
      (Circuit.encCircuit encOp m) encUnary := by
  have _ := Circuit.computableInPolyTime_arity_code (σ := σ) encOp m
  have _ := computableInPolyTime_rawDepthCode encOp
  exact (by polytime : ComputableInPolyTime
      (fun c : Σ n, Circuit σ n m => rawDepthCode c.1 c.2.code)
      (Circuit.encCircuit encOp m) encUnary).of_enc_eq fun c =>
    congrArg encUnary (rawDepthCode_code_eq_depth c.2).symm

end Cslib.Circuits.Circuit
