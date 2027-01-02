/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.CircuitFlip.NOR
import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Tactic.PolyTime

/-! Uniform circuit compilation and total-search completeness, including zero vertex width and
local-search costs whose bit-length exceeds the vertex width. -/

namespace CslibFrontierTests.TFNPCompleteness

open Cslib.Complexity Cslib.BitString Cslib.Circuits.Boolean
open Turing.MultiTapeTM

-- One uniform constructor handles every identity cube, including the zero-dimensional cube.
example : ∃ code : ℕ → CircuitCode,
    ComputableInPolyTime code encUnary encCode ∧
      ∀ n u, u.length = n → evalCircuitOutputs (code n) u = u :=
  exists_uniformCircuitCodes .id' .id' (.snd encUnary encBits) (fun _ _ h => h)

private def neighbor (_ : Bool × List Bool) : List Bool := [false]

private def cost (p : Bool × List Bool) : ℕ := if p.2.headD false then 17 else 3

private theorem neighbor_polytime :
    ComputableInPolyTime neighbor (encProd encBool encBits) encBits := .const _

private theorem cost_polytime :
    ComputableInPolyTime cost (encProd encBool encBits) encNat := by
  unfold cost
  fun_prop

private theorem neighbor_preservesWidth : PreservesWidth (fun _ : Bool => 1) neighbor := by
  simp [PreservesWidth, neighbor]

/-- A one-bit local-search family can have costs requiring five bits. -/
theorem wideCostFamily_mem_PLS : localOptRel (fun _ : Bool => 1) neighbor cost ∈ PLS encBool :=
  localOptRel_mem_PLS (.const 1) neighbor_polytime cost_polytime neighbor_preservesWidth

/-- The reduction preserves this family without restricting costs to the vertex width. -/
theorem wideCostFamily_reduces :
    SearchReducible encBool encLocalOpt (localOptRel (fun _ : Bool => 1) neighbor cost) LocalOpt :=
  localOptRel_searchReducible_LocalOpt (.const 1) neighbor_polytime cost_polytime
    neighbor_preservesWidth

-- Each canonical search problem reduces concrete 1-bit instances of its defining principle.
example : SearchReducible encBool encLocalOpt
    (localOptRel (fun _ : Bool => 1) neighbor (fun _ => 0)) LocalOpt :=
  LocalOpt_searchComplete.2 encBool _
    (localOptRel_mem_PLS (.const 1) neighbor_polytime (.const 0) neighbor_preservesWidth)

example : SearchReducible encBool encPigeon
    (pigeonRel (fun _ : Bool => 1) neighbor) Pigeon :=
  Pigeon_searchComplete.2 encBool _
    (pigeonRel_mem_PPP (.const 1) neighbor_polytime neighbor_preservesWidth)

example : SearchReducible encBool encEndOfLine
    (endOfLineRel (fun _ : Bool => 1) neighbor neighbor) EndOfLine :=
  EndOfLine_searchComplete.2 encBool _
    (endOfLineRel_mem_PPAD (.const 1) neighbor_polytime neighbor_polytime
      neighbor_preservesWidth neighbor_preservesWidth)

example : SearchReducible encBool encLeaf
    (leafRel (fun _ : Bool => 1) neighbor neighbor) Leaf :=
  Leaf_searchComplete.2 encBool _
    (leafRel_mem_PPA (.const 1) neighbor_polytime neighbor_polytime
      neighbor_preservesWidth neighbor_preservesWidth)

example : localOptRel (fun _ : Bool => 1) neighbor cost false [false] := by
  simp [localOptRel, neighbor, cost]
example : ¬localOptRel (fun _ : Bool => 1) neighbor cost false [true] := by
  simp [localOptRel, neighbor, cost]
example : binaryWord 5 17 = [true, false, false, false, true] := by decide
example : binaryValue [true, false, false, false, true] = 17 := by decide

-- The finite principles and compiled reductions include empty vertex strings.
example : pigeonRel (fun _ : Bool => 0) (fun p => p.2) false [] := by
  simp [pigeonRel, zeroVertex]
example : endOfLineRel (fun _ : Bool => 0) (fun p => p.2) (fun p => p.2) false [] := by
  simp [endOfLineRel, hasIn, hasOut, zeroVertex]
example : leafRel (fun _ : Bool => 0) (fun p => p.2) (fun p => p.2) false [] := by
  simp [leafRel, hasOddDegree, undirectedEdge, zeroVertex]

section CircuitFlip

open Cslib.Circuits

private def exampleCircuit : CircuitFlipInstance :=
  let x : Formula signature 2 := .input 0
  let y : Formula signature 2 := .input 1
  let disagree := x.xor y
  let bothFalse := x.not.and y.not
  ⟨2, 2, disagree.toCircuit.append bothFalse.toCircuit⟩

-- A one-bit neighbor has cost two; the cheaper input is two flips away.
example : CircuitFlip exampleCircuit [false, false] ∧
    CircuitFlip.cost exampleCircuit [true, true] <
      CircuitFlip.cost exampleCircuit [false, false] := by
  refine ⟨⟨rfl, fun i hi => ?_⟩, by decide⟩
  change i < 2 at hi
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl <;> decide

example : ¬ CircuitFlip exampleCircuit [true, false] := by
  intro h
  exact (by decide : ¬ CircuitFlip.cost exampleCircuit [true, false] ≤
    CircuitFlip.cost exampleCircuit (CircuitFlip.flipInput [true, false] 1)) (h.2 1 (by decide))

private def emptyCircuit : CircuitFlipInstance :=
  ⟨0, 0, Circuit.wiring signature Fin.elim0⟩

example : CircuitFlip emptyCircuit [] := by
  refine ⟨rfl, fun i hi => ?_⟩
  change i < 0 at hi
  omega

-- With zero native inputs and score bits, compilation still reads each dummy input once.
example :
    ∃ (rows : List (ℕ × ℕ)) (k : ℕ) (p : Program Boolean.FixedPortNOR.signature 4 k)
      (taps : List (Fin k)),
      p.code = rows.map (fun r => ((), [r.1, r.2])) ∧
      rows.flatMap (fun r => [r.1, r.2].filter (· < 2)) = [0, 1] ∧
      taps.map (p.eval Boolean.FixedPortNOR.interpretation
        (Boolean.FixedPortNOR.pin (fun i : Fin 2 => i == 1))) = [false, true, false, true] := by
  have hn := ComputableInPolyTime.unary_add'
    (encCircuitFlip_inputWidth_polyTime ComputableInPolyTime.id') (.const 2)
  have hs := encCircuitFlip_outputWidth_polyTime ComputableInPolyTime.id'
  obtain ⟨code, _, hnet⟩ := CircuitFlip.exists_uniformNOR hn hs (fun _ => le_rfl)
  obtain ⟨_, k, p, taps, hcode, _, hreads, _, hsem⟩ := hnet emptyCircuit
  obtain ⟨score, hlen, _, heval⟩ := hsem (fun i => i == 1)
  have hscore : score = [] := List.length_eq_zero_iff.mp hlen
  have hmove : CircuitFlip.improve (emptyCircuit, []) = [] :=
    List.length_eq_zero_iff.mp (CircuitFlip.length_improve _)
  have hraw := (Boolean.FixedPortNOR.primaryReads_eq_code p).symm
  rw [hcode, hreads, List.flatMap_map] at hraw
  refine ⟨(code emptyCircuit).1, k, p, taps, hcode, hraw, ?_⟩
  change taps.map (p.eval Boolean.FixedPortNOR.interpretation
    (Boolean.FixedPortNOR.pin (fun i : Fin 2 => i == 1))) =
      score.reverse ++ (score.map Bool.not).reverse ++
        (CircuitFlip.improve (emptyCircuit, []) ++ [false, true]) ++
        (CircuitFlip.improve (emptyCircuit, []) ++ [false, true]) at heval
  rw [hscore, hmove] at heval
  exact heval

private def oneBitCircuit : CircuitFlipInstance := ⟨1, 1, Circuit.wiring signature id⟩

-- A padded input with a cheaper original neighbor cannot be a fixed point.
example :
    CircuitFlip.improve (oneBitCircuit, [true]) ++
      ([true, true] : List Bool).drop oneBitCircuit.inputWidth ≠ [true, true] := by
  intro h
  have hopt := (CircuitFlip.paddedMove_fixed_iff oneBitCircuit [true, true] (by decide)).mp h
  exact (by decide : ¬ CircuitFlip.cost oneBitCircuit [true] ≤
    CircuitFlip.cost oneBitCircuit (CircuitFlip.flipInput [true] 0)) (hopt.2 0 (by decide))

end CircuitFlip

end CslibFrontierTests.TFNPCompleteness
