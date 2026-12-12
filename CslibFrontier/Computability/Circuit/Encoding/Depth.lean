/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Polynomial-time circuit depth computation from raw and encoded codes

Given an input count `n` and a raw circuit code `(gates, outputs)` over an arbitrary operation type
`Op`, `Cslib.Circuits.Circuit.codeDepth` folds a single-gate accumulation step across `gates`
starting from `List.replicate n 0` (assigning depth `0` to input wires and `max(input depths) + 1`
to each gate), then takes the maximum depth across `outputs`. On valid circuits `c : Circuit σ n m`,
`Circuit.codeDepth n c.code = c.depth` (`Cslib.Circuits.Circuit.codeDepth_eq_depth`).

Unlike `Cslib.Circuits.Boolean.depthCode` (`CslibFrontier.Computability.Circuit.Boolean.DepthTime`),
which computes De Morgan raw circuit depth via `evalCode (depthInterpretation 1)` over the fixed
signature `Boolean.signature` (reading only the first `signature.Arity op` wires of each gate and
ignoring trailing malformed arguments), `Circuit.codeDepth` is signature-agnostic over any
`{Op : Type}` without requiring `ComputableInPolyTime σ.Arity`, folding across all listed wire
indices of each gate. On well-formed typed circuits both agree with `Circuit.depth`, while
`Circuit.codeDepth` applies uniformly to `Unbounded.extSignature` and arbitrary signatures.

Both `codeDepth` on arbitrary `(n, code)` pairs (`computableInPolyTime_codeDepth`) and `c.2.depth`
on encoded `m`-output circuits (`computableInPolyTime_depth`) are computable in polynomial time
into unary `encUnary`, over any explicit operation encoding `encOp : Op ↪ List Bool`.

## Main definitions

* `Cslib.Circuits.Circuit.codeDepth`: depth of a raw circuit code on `n` inputs.

## Main results

* `Cslib.Circuits.Circuit.codeDepth_eq_depth`: `codeDepth n c.code = c.depth` on valid circuits.
* `Cslib.Circuits.Circuit.computableInPolyTime_codeDepth`: polynomial-time depth of raw
  `(n, code)` pairs.
* `Cslib.Circuits.Circuit.computableInPolyTime_depth`: polynomial-time depth of encoded
  `m`-output circuits.
-/

public section

namespace Cslib.Circuits.Circuit

open Turing.MultiTapeTM

/-- Single-gate depth accumulation step: appends `1 + max {depths[w] | w ∈ gate.2}` to `depths`. -/
private def codeDepthStep {Op : Type} (depths : List ℕ) (gate : Op × List ℕ) : List ℕ :=
  let d := (gate.2.map fun w => depths.getD w 0).foldl max 0 + 1
  depths ++ [d]

/-- Depth computed directly from a raw `(gates, outputs)` circuit code on `n` inputs. -/
def codeDepth {Op : Type} (n : ℕ) (code : List (Op × List ℕ) × List ℕ) : ℕ :=
  let ds := code.1.foldl codeDepthStep (List.replicate n 0)
  (code.2.map fun w => ds.getD w 0).foldl max 0

private theorem foldl_codeDepthStep_program {σ : Signature} {n g : ℕ} (P : Program σ n g) :
    P.code.foldl codeDepthStep (List.replicate n 0) =
      List.ofFn (fun i : Fin (n + g) => P.wireDepths (Wire.ofNat i.val i.isLt)) := by
  induction P with
  | empty =>
    refine List.ext_getElem (by simp) fun i _ hi2 => ?_
    simp only [List.getElem_ofFn]
    cases (Wire.ofNat i (by simpa using hi2) : Wire n 0) with
    | input _ => simp [Program.wireDepths]
    | gate k => exact k.elim0
  | @gate g P line ih =>
    rw [Program.code_gate, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, codeDepthStep]
    have hmap : (line.code.2.map fun w =>
        (List.ofFn fun i : Fin (n + g) => P.wireDepths (Wire.ofNat i.val i.isLt)).getD w 0) =
        List.ofFn fun a => P.wireDepths (line.wires a) := by
      simp only [Line.code, List.map_ofFn, Function.comp_def]
      refine List.ext_getElem (by simp) fun a ha1 _ => ?_
      simp only [List.getElem_ofFn]
      have hlt : (line.wires ⟨a, by simpa using ha1⟩).toNat < n + g := Wire.toNat_lt _
      rw [List.getD_eq_getElem _ 0 (by simpa using hlt), List.getElem_ofFn, Wire.ofNat_toNat]
    have hd : (line.code.2.map fun w =>
        (List.ofFn fun i : Fin (n + g) => P.wireDepths (Wire.ofNat i.val i.isLt)).getD w 0).foldl
        max 0 + 1 = line.depth P.wireDepths := by
      rw [hmap, List.ofFn_eq_map, List.foldl_map, ← Fin.foldl_eq_finRange_foldl]
      rfl
    rw [hd]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.length_append, List.length_ofFn, List.length_singleton] at hi1
    simp only [List.getElem_ofFn]
    by_cases h : i < n + g
    · rw [List.getElem_append_left (by simp [h]), List.getElem_ofFn,
        show Wire.ofNat i (by omega : i < n + (g + 1)) = Wire.castSucc (Wire.ofNat i h) from
          Wire.toNat_injective (by simp [Wire.toNat_castSucc]), Program.wireDepths_gate_castSucc]
    · obtain rfl : i = n + g := by omega
      rw [List.getElem_append_right (by simp), List.getElem_singleton,
        show Wire.ofNat (n + g) (by omega : n + g < n + (g + 1)) = Wire.gate (Fin.last g) from
          Wire.toNat_injective (by simp [Wire.toNat_gate]),
        Program.wireDepths_gateWire, Program.depths_gate_last]

/-- On any valid circuit `c : Circuit σ n m`, `codeDepth n c.code = c.depth`. -/
theorem codeDepth_eq_depth {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    codeDepth n c.code = c.depth := by
  unfold codeDepth
  rw [Circuit.code, foldl_codeDepthStep_program]
  dsimp only
  have hmap : ((List.ofFn fun j : Fin m => (c.outputs j).toNat).map fun w =>
      (List.ofFn fun i : Fin (n + c.size) =>
        c.program.wireDepths (Wire.ofNat i.val i.isLt)).getD w 0) =
      List.ofFn c.outputDepths := by
    simp only [List.map_ofFn, Function.comp_def]
    refine List.ext_getElem (by simp) fun j hj1 _ => ?_
    simp only [List.getElem_ofFn, Circuit.outputDepths]
    have hlt : (c.outputs ⟨j, by simpa using hj1⟩).toNat < n + c.size := Wire.toNat_lt _
    rw [List.getD_eq_getElem _ 0 (by simpa using hlt), List.getElem_ofFn, Wire.ofNat_toNat]
    rfl
  rw [hmap, List.ofFn_eq_map, List.foldl_map, ← Fin.foldl_eq_finRange_foldl]
  rfl

private theorem computableInPolyTime_maxLookup {γ : Type} {encIn : γ ↪ List Bool}
    {ds ws : γ → List ℕ}
    (hds : ComputableInPolyTime ds encIn (encList encUnary))
    (hws : ComputableInPolyTime ws encIn (encList encNat)) :
    ComputableInPolyTime (fun x => ((ws x).map fun w => (ds x).getD w 0).foldl max 0)
      encIn encUnary := by
  have hget : ComputableInPolyTime (fun p : γ × ℕ => (ds p.1).getD p.2 0)
      (encProd encIn encNat) encUnary :=
    ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary) 0
      (hds.comp (by fun_prop)) (by fun_prop)
  have _ := ComputableInPolyTime.mapWithInput (f := fun x w => (ds x).getD w 0) hws hget
  have _ := ComputableInPolyTime.unary_foldl_max 0
  polytime

/-- Computing `codeDepth` in unary on raw `(n, code)` pairs is polynomial-time for any operation
encoding `encOp`. -/
theorem computableInPolyTime_codeDepth {Op : Type} (encOp : Op ↪ List Bool) :
    ComputableInPolyTime
      (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => codeDepth p.1 p.2)
      (encProd encUnary (encCode encOp)) encUnary := by
  let encIn := encProd encUnary (encCode encOp)
  have hstep : ComputableInPolyTime
      (fun p : List ℕ × (Op × List ℕ) => codeDepthStep p.1 p.2)
      (encProd (encList encUnary) (encGate encOp)) (encList encUnary) := by
    have _ := computableInPolyTime_maxLookup
      (encIn := encProd (encList encUnary) (encGate encOp))
      (ds := fun p : List ℕ × (Op × List ℕ) => p.1) (ws := fun p => p.2.2)
      (by fun_prop) (by fun_prop)
    polytime [codeDepthStep]
  have hfold : ComputableInPolyTime
      (fun p : ℕ × (List (Op × List ℕ) × List ℕ) =>
        p.2.1.foldl codeDepthStep (List.replicate p.1 0))
      encIn (encList encUnary) :=
    (ComputableInPolyTime.foldl_spec
      (by fun_prop : ComputableInPolyTime
        (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => p.2.1)
        encIn (encList (encGate encOp)))
      (by fun_prop : ComputableInPolyTime
        (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => List.replicate p.1 0)
        encIn (encList encUnary))
      hstep
      (fun p consumed st =>
        st.length = p.1 + consumed.length ∧ ∀ d ∈ st, d ≤ consumed.length)
      (fun _ => ⟨by simp, fun _ hd => by simp [List.mem_replicate.1 hd]⟩)
      (fun _ consumed st gate _ ⟨hlen, hle⟩ => by
        refine ⟨by simp [codeDepthStep, hlen, Nat.add_assoc], fun d hd => ?_⟩
        simp only [codeDepthStep, List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · have := hle d hd
          simp only [List.length_append, List.length_singleton]
          omega
        · have hmem : ∀ x ∈ gate.2.map fun w => st.getD w 0, x ≤ consumed.length := fun x hx => by
            obtain ⟨w, _, rfl⟩ := List.mem_map.1 hx
            by_cases hw : w < st.length
            · rw [List.getD_eq_getElem _ _ hw]
              exact hle _ (List.getElem_mem hw)
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hw)]
              exact Nat.zero_le _
          have hf := (gate.2.map fun w => st.getD w 0).foldlRecOn (op := max)
            (motive := (· ≤ consumed.length)) (Nat.zero_le _) fun _ ih x hx => max_le ih (hmem x hx)
          simp only [List.length_append, List.length_singleton]
          omega)
      (size := fun p => (p.1 + p.2.1.length) * (2 * p.2.1.length + 1))
      (by growth_poly)
      (fun p consumed st hpre ⟨hlen, hle⟩ =>
        length_encList_unary_le (by have := hpre.length_le; omega) fun d hd =>
          (hle d hd).trans hpre.length_le)).1
  exact computableInPolyTime_maxLookup hfold (by fun_prop)

/-- Computing `c.2.depth` in unary from an encoded `m`-output circuit over any signature `σ` is
polynomial-time. -/
theorem computableInPolyTime_depth {σ : Signature} (encOp : σ.Op ↪ List Bool) (m : ℕ) :
    ComputableInPolyTime (fun c : Σ n, Circuit σ n m => c.2.depth)
      (encCircuit encOp m) encUnary :=
  ((computableInPolyTime_codeDepth encOp).comp (computableInPolyTime_arity_code encOp m)).of_enc_eq
    fun c => congrArg encUnary (codeDepth_eq_depth c.2) |>.symm

end Cslib.Circuits.Circuit
